// depth3_scan.cpp -- the scan of moves/depth3.py ``Partition.greedy_rechoice``.
//
// ``depth3_compile(split_info)`` takes ``Depth3Model.split_info`` (per row, per split, the two
// ``_part_info`` records) and returns a capsule.  ``depth3_scan(capsule, o, pairs, big)``
// scores every split of row o exactly as the Python loop does (``_part_cost`` of each part
// against the dicts ``pairs`` and ``big``, which are only read) and returns
// ``(first, skipped, ties)``: the first split with the minimum score, the number of
// ``rng.random()`` draws the Python loop spends on ties with a running minimum above the final
// one (their values are discarded), and the later splits tying with the minimum, in scan
// order.  The caller replays the draws, so the RNG stream is unchanged.  Every mask a record
// reads gets a dense id at compile time (a Python dict, so there is no width dependence); a
// scan first stamps the ids of the keys of ``pairs`` and ``big`` (keys without an id are read
// by no record) and then scores from the stamps.
#define PY_SSIZE_T_CLEAN
#include <Python.h>

#include <algorithm>
#include <vector>

namespace xf {
namespace {

struct Rec {
    int kind = 0;               // 0 input, 1 pair, 3 weight-3 parent, 4 weight-4 parent
    int k[7] = {};              // ids: k[0] = m, then the pair keys of its pairings
};

struct Compiled {
    std::vector<std::vector<Rec>> rows;      // per row: 2 records per split (a, b)
    PyObject* ids = nullptr;                 // dict mask -> dense id
    std::vector<unsigned> in_pairs, in_big;  // stamps (== epoch: present)
    unsigned epoch = 0;
    ~Compiled() { Py_XDECREF(ids); }
};

const char* kCapsule = "xorflux9.depth3_scan";

void capsule_free(PyObject* cap) {
    delete static_cast<Compiled*>(PyCapsule_GetPointer(cap, kCapsule));
}

bool parse_rec(PyObject* t, Rec& r, PyObject* ids) {
    if (!PyTuple_Check(t) || PyTuple_GET_SIZE(t) < 2) {
        PyErr_SetString(PyExc_TypeError, "depth3_compile: bad part record");
        return false;
    }
    long kind = PyLong_AsLong(PyTuple_GET_ITEM(t, 0));
    Py_ssize_t want = kind == 0 || kind == 1 ? 2 : kind == 3 ? 5 : kind == 4 ? 8 : -1;
    if (want < 0 || PyTuple_GET_SIZE(t) != want) {
        if (!PyErr_Occurred()) PyErr_SetString(PyExc_ValueError, "depth3_compile: bad part kind");
        return false;
    }
    r.kind = static_cast<int>(kind);
    for (Py_ssize_t i = 1; i < want; ++i) {
        PyObject* o = PyTuple_GET_ITEM(t, i);
        PyObject* id = PyDict_GetItemWithError(ids, o);
        if (id == nullptr) {
            if (PyErr_Occurred()) return false;
            id = PyLong_FromSsize_t(PyDict_GET_SIZE(ids));
            if (id == nullptr || PyDict_SetItem(ids, o, id) < 0) { Py_XDECREF(id); return false; }
            Py_DECREF(id);
            id = PyDict_GetItemWithError(ids, o);
            if (id == nullptr) return false;
        }
        r.k[i - 1] = static_cast<int>(PyLong_AsLong(id));
    }
    return true;
}

PyObject* compile(PyObject*, PyObject* arg) {
    PyObject* seq = PySequence_Fast(arg, "depth3_compile: a list of rows");
    if (seq == nullptr) return nullptr;
    auto* c = new Compiled();
    c->ids = PyDict_New();
    if (c->ids == nullptr) { delete c; Py_DECREF(seq); return nullptr; }
    Py_ssize_t nrows = PySequence_Fast_GET_SIZE(seq);
    c->rows.resize(static_cast<size_t>(nrows));
    for (Py_ssize_t o = 0; o < nrows; ++o) {
        PyObject* row = PySequence_Fast(PySequence_Fast_GET_ITEM(seq, o), "depth3_compile: a row");
        if (row == nullptr) { delete c; Py_DECREF(seq); return nullptr; }
        Py_ssize_t ns = PySequence_Fast_GET_SIZE(row);
        auto& out = c->rows[static_cast<size_t>(o)];
        out.resize(static_cast<size_t>(2 * ns));
        for (Py_ssize_t i = 0; i < ns; ++i) {
            PyObject* ab = PySequence_Fast_GET_ITEM(row, i);
            if (!PyTuple_Check(ab) || PyTuple_GET_SIZE(ab) != 2
                    || !parse_rec(PyTuple_GET_ITEM(ab, 0), out[static_cast<size_t>(2 * i)], c->ids)
                    || !parse_rec(PyTuple_GET_ITEM(ab, 1), out[static_cast<size_t>(2 * i + 1)],
                                  c->ids)) {
                if (!PyErr_Occurred()) PyErr_SetString(PyExc_TypeError, "depth3_compile: bad split");
                delete c; Py_DECREF(row); Py_DECREF(seq);
                return nullptr;
            }
        }
        Py_DECREF(row);
    }
    Py_DECREF(seq);
    c->in_pairs.assign(static_cast<size_t>(PyDict_GET_SIZE(c->ids)), 0);
    c->in_big.assign(static_cast<size_t>(PyDict_GET_SIZE(c->ids)), 0);
    PyObject* cap = PyCapsule_New(c, kCapsule, capsule_free);
    if (cap == nullptr) delete c;
    return cap;
}

// ``_part_cost`` of moves/depth3.py on the stamps.
inline int part_cost(const Rec& e, const unsigned* P, const unsigned* B, unsigned ep) {
    switch (e.kind) {
        case 0: return 0;
        case 1: return P[e.k[0]] == ep ? 0 : 1;
        default: break;
    }
    if (B[e.k[0]] == ep) return 0;
    if (e.kind == 3)
        return (P[e.k[1]] == ep || P[e.k[2]] == ep || P[e.k[3]] == ep) ? 1 : 2;
    int c = (P[e.k[1]] != ep) + (P[e.k[2]] != ep);
    if (c) {
        int c2 = (P[e.k[3]] != ep) + (P[e.k[4]] != ep);
        if (c2 < c) c = c2;
        if (c) {
            int c3 = (P[e.k[5]] != ep) + (P[e.k[6]] != ep);
            if (c3 < c) c = c3;
        }
    }
    return 1 + c;
}

bool stamp(PyObject* d, PyObject* ids, std::vector<unsigned>& s, unsigned ep) {
    Py_ssize_t pos = 0;
    PyObject *key, *val;
    while (PyDict_Next(d, &pos, &key, &val)) {
        PyObject* id = PyDict_GetItemWithError(ids, key);
        if (id == nullptr) {
            if (PyErr_Occurred()) return false;
            continue;
        }
        s[static_cast<size_t>(PyLong_AsSsize_t(id))] = ep;
    }
    return true;
}

PyObject* scan(PyObject*, PyObject* args) {
    PyObject *cap, *pairs, *big;
    Py_ssize_t o;
    if (!PyArg_ParseTuple(args, "OnO!O!", &cap, &o, &PyDict_Type, &pairs, &PyDict_Type, &big))
        return nullptr;
    auto* c = static_cast<Compiled*>(PyCapsule_GetPointer(cap, kCapsule));
    if (c == nullptr) return nullptr;
    if (o < 0 || static_cast<size_t>(o) >= c->rows.size()) {
        PyErr_SetString(PyExc_IndexError, "depth3_scan: row out of range");
        return nullptr;
    }
    const auto& row = c->rows[static_cast<size_t>(o)];
    const Py_ssize_t ns = static_cast<Py_ssize_t>(row.size() / 2);
    if (++c->epoch == 0) {                   // wrapped: clear the stamps
        std::fill(c->in_pairs.begin(), c->in_pairs.end(), 0u);
        std::fill(c->in_big.begin(), c->in_big.end(), 0u);
        c->epoch = 1;
    }
    const unsigned ep = c->epoch;
    if (!stamp(pairs, c->ids, c->in_pairs, ep) || !stamp(big, c->ids, c->in_big, ep))
        return nullptr;
    const unsigned* P = c->in_pairs.data();
    const unsigned* B = c->in_big.data();
    int best = 1 << 30;
    Py_ssize_t first = -1, skipped = 0;
    std::vector<Py_ssize_t> ties;
    for (Py_ssize_t i = 0; i < ns; ++i) {
        int s = part_cost(row[static_cast<size_t>(2 * i)], P, B, ep);
        if (s > best) continue;
        s += part_cost(row[static_cast<size_t>(2 * i + 1)], P, B, ep);
        if (s < best) {
            best = s;
            first = i;
            skipped += static_cast<Py_ssize_t>(ties.size());
            ties.clear();
        } else if (s == best) {
            ties.push_back(i);
        }
    }
    PyObject* t = PyTuple_New(static_cast<Py_ssize_t>(ties.size()));
    if (t == nullptr) return nullptr;
    for (size_t i = 0; i < ties.size(); ++i)
        PyTuple_SET_ITEM(t, static_cast<Py_ssize_t>(i), PyLong_FromSsize_t(ties[i]));
    if (first < 0) return Py_BuildValue("(OnN)", Py_None, skipped, t);
    return Py_BuildValue("(nnN)", first, skipped, t);
}

}  // namespace

PyObject* depth3_compile(PyObject* self, PyObject* arg) { return compile(self, arg); }
PyObject* depth3_scan(PyObject* self, PyObject* args) { return scan(self, args); }

}  // namespace xf
