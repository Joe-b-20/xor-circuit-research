// module.cpp -- CPython binding of the native kernel (no pybind11).
//
// Built as _xfnative_w1 / _xfnative_w2 / _xfnative_w4 (XF_WORDS = 1, 2, 4).  Exposes
//   ValueSet   the native kernel with the Python ValueSet's methods (see core/valueset.py)
//   Journal    journal handle: .open, .state, .mark, .changes()
//   Undo       removal record: .removed (tuple), .stuck (set)
//   MoveHandle a configured native move: .name, .memory(), .load_memory(d)
//   configure(name, params) -> MoveHandle, move_names() -> list, has_move(name) -> bool
//   WORDS, MAX_BITS, SOURCE_HASH
// Masks cross the boundary as Python ints.  Methods taking a random.Random (extract, peel,
// propose) copy its state in (getstate), run natively and write the advanced state back
// (setstate).  Budgets (core.budget.Budget) are mirrored the same way.
#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include <structmember.h>

#include <climits>

#include <cstring>
#include <memory>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "kernel.hpp"
#include "moves.hpp"

#ifndef XF_SOURCE_HASH
#define XF_SOURCE_HASH "unknown"
#endif

#define XF_CAT2(a, b) a##b
#define XF_CAT(a, b) XF_CAT2(a, b)
#define XF_STR2(a) #a
#define XF_STR(a) XF_STR2(a)
#define XF_MODNAME XF_CAT(_xfnative_w, XF_WORDS)
#define XF_MODNAME_STR XF_STR(XF_MODNAME)

using namespace xf;

namespace xf {
PyObject* depth3_compile(PyObject*, PyObject*);   // depth3_scan.cpp
PyObject* depth3_scan(PyObject*, PyObject*);
}

namespace {

// Marker the build/loader find in the binary without importing it.
extern "C" const char xf_source_hash_marker[] = "XF_SOURCE_HASH=" XF_SOURCE_HASH ";";

// ============================================================================ int <-> Mask
// 1: ok; 0: an int not representable as a Mask (negative or too wide), no exception;
// -1: not an int (exception cleared unless ``strict``).
int to_mask(PyObject* o, Mask& m, bool strict = false) {
    if (!PyLong_Check(o)) {
        if (!strict) return -1;
        PyObject* idx = PyNumber_Index(o);
        if (idx == nullptr) return -1;
        int r = to_mask(idx, m, true);
        Py_DECREF(idx);
        return r;
    }
    int overflow = 0;
    long long sv = PyLong_AsLongLongAndOverflow(o, &overflow);
    if (overflow == 0) {
        if (sv == -1 && PyErr_Occurred()) return -1;
        if (sv < 0) return 0;
        m = Mask::from_u64(static_cast<uint64_t>(sv));
        return 1;
    }
    if (overflow < 0) return 0;
    size_t nb = _PyLong_NumBits(o);
    if (nb == static_cast<size_t>(-1)) {
        PyErr_Clear();
        return 0;
    }
    if (nb > static_cast<size_t>(kMaxBits)) return 0;
    unsigned char buf[8 * kWords];
#if PY_VERSION_HEX >= 0x030D0000
    if (_PyLong_AsByteArray(reinterpret_cast<PyLongObject*>(o), buf, sizeof(buf), 1, 0, 1) < 0) {
#else
    if (_PyLong_AsByteArray(reinterpret_cast<PyLongObject*>(o), buf, sizeof(buf), 1, 0) < 0) {
#endif
        PyErr_Clear();
        return 0;
    }
    for (int i = 0; i < kWords; ++i) {
        uint64_t w = 0;
        for (int b = 7; b >= 0; --b) w = (w << 8) | buf[8 * i + b];
        m.w[i] = w;
    }
    return 1;
}

PyObject* from_mask(const Mask& m) {
    bool small = true;
    for (int i = 1; i < kWords; ++i)
        if (m.w[i]) small = false;
    if (small) return PyLong_FromUnsignedLongLong(m.w[0]);
    unsigned char buf[8 * kWords];
    for (int i = 0; i < kWords; ++i)
        for (int b = 0; b < 8; ++b) buf[8 * i + b] = static_cast<unsigned char>(m.w[i] >> (8 * b));
    return _PyLong_FromByteArray(buf, sizeof(buf), 1, 0);
}

// Masks of an iterable's int members (others skipped: they cannot be members of U).
bool collect_masks(PyObject* iterable, std::vector<Mask>& out) {
    out.clear();
    if (iterable == Py_None) return true;
    PyObject* it = PyObject_GetIter(iterable);
    if (it == nullptr) return false;
    PyObject* item;
    while ((item = PyIter_Next(it)) != nullptr) {
        Mask m;
        int r = to_mask(item, m);
        Py_DECREF(item);
        if (r == 1) out.push_back(m);
        else if (r < 0 && PyErr_Occurred()) PyErr_Clear();
    }
    Py_DECREF(it);
    return !PyErr_Occurred();
}

PyObject* set_of_masks(const std::vector<Mask>& v, bool frozen = false) {
    PyObject* s = frozen ? PyFrozenSet_New(nullptr) : PySet_New(nullptr);
    if (s == nullptr) return nullptr;
    for (const Mask& m : v) {
        PyObject* o = from_mask(m);
        if (o == nullptr || PySet_Add(s, o) < 0) {
            Py_XDECREF(o);
            Py_DECREF(s);
            return nullptr;
        }
        Py_DECREF(o);
    }
    return s;
}

PyObject* list_of_masks(const std::vector<Mask>& v) {
    PyObject* l = PyList_New(static_cast<Py_ssize_t>(v.size()));
    if (l == nullptr) return nullptr;
    for (size_t i = 0; i < v.size(); ++i) {
        PyObject* o = from_mask(v[i]);
        if (o == nullptr) {
            Py_DECREF(l);
            return nullptr;
        }
        PyList_SET_ITEM(l, static_cast<Py_ssize_t>(i), o);
    }
    return l;
}

// Run a kernel call translating C++ exceptions to Python ones.
#define XF_TRY try {
#define XF_CATCH                                                  \
    }                                                             \
    catch (const std::invalid_argument& e) {                      \
        PyErr_SetString(PyExc_ValueError, e.what());              \
        return nullptr;                                           \
    }                                                             \
    catch (const std::out_of_range& e) {                          \
        PyErr_SetString(PyExc_IndexError, e.what());              \
        return nullptr;                                           \
    }                                                             \
    catch (const std::bad_alloc&) {                               \
        PyErr_NoMemory();                                         \
        return nullptr;                                           \
    }                                                             \
    catch (const std::exception& e) {                             \
        PyErr_SetString(PyExc_RuntimeError, e.what());            \
        return nullptr;                                           \
    }

// ============================================================================ Value <-> Python
// New reference to a Python str equal to ``s``.  Short strings (trace keys, component names,
// reasons) come from a bounded cache of interned str objects, so converting a trace builds no
// new key objects and dict insertion reuses their cached hashes.
PyObject* str_to_py(const std::string& s) {
    static std::unordered_map<std::string, PyObject*>* cache = new std::unordered_map<std::string, PyObject*>();
    if (s.size() <= 48) {
        auto it = cache->find(s);
        if (it != cache->end()) {
            Py_INCREF(it->second);
            return it->second;
        }
        if (cache->size() < 4096) {
            PyObject* o = PyUnicode_FromStringAndSize(s.data(), static_cast<Py_ssize_t>(s.size()));
            if (o == nullptr) return nullptr;
            PyUnicode_InternInPlace(&o);
            cache->emplace(s, o);  // the cache keeps one reference
            Py_INCREF(o);
            return o;
        }
    }
    return PyUnicode_FromStringAndSize(s.data(), static_cast<Py_ssize_t>(s.size()));
}

PyObject* value_to_py(const Value& v) {
    switch (v.kind()) {
        case Value::None:
            Py_RETURN_NONE;
        case Value::Bool:
            if (v.as_bool()) Py_RETURN_TRUE;
            Py_RETURN_FALSE;
        case Value::Int:
            return PyLong_FromLongLong(v.as_int());
        case Value::MaskInt:
            return from_mask(v.as_mask());
        case Value::Double:
            return PyFloat_FromDouble(v.as_double());
        case Value::Str:
            return str_to_py(v.as_str());
        case Value::List: {
            const auto& items = v.items();
            PyObject* l = PyList_New(static_cast<Py_ssize_t>(items.size()));
            if (l == nullptr) return nullptr;
            for (size_t i = 0; i < items.size(); ++i) {
                PyObject* o = value_to_py(items[i]);
                if (o == nullptr) {
                    Py_DECREF(l);
                    return nullptr;
                }
                PyList_SET_ITEM(l, static_cast<Py_ssize_t>(i), o);
            }
            return l;
        }
        case Value::Dict: {
            PyObject* d = PyDict_New();
            if (d == nullptr) return nullptr;
            const auto& ks = v.keys();
            const auto& vs = v.values();
            for (size_t i = 0; i < ks.size(); ++i) {
                PyObject* o = value_to_py(vs[i]);
                PyObject* k = o != nullptr ? str_to_py(ks[i]) : nullptr;
                if (k == nullptr || PyDict_SetItem(d, k, o) < 0) {
                    Py_XDECREF(k);
                    Py_XDECREF(o);
                    Py_DECREF(d);
                    return nullptr;
                }
                Py_DECREF(k);
                Py_DECREF(o);
            }
            return d;
        }
    }
    Py_RETURN_NONE;
}

// false with a Python exception on an unsupported object
bool py_to_value(PyObject* o, Value& out, int depth = 0) {
    if (depth > 64) {
        PyErr_SetString(PyExc_ValueError, "value nested too deeply");
        return false;
    }
    if (o == Py_None) {
        out = Value();
    } else if (PyBool_Check(o)) {
        out = Value(o == Py_True);
    } else if (PyLong_Check(o)) {
        int overflow = 0;
        long long x = PyLong_AsLongLongAndOverflow(o, &overflow);
        if (overflow == 0) {
            if (x == -1 && PyErr_Occurred()) return false;
            out = Value(static_cast<int64_t>(x));
        } else {
            Mask m;
            if (to_mask(o, m) != 1) {
                PyErr_SetString(PyExc_OverflowError, "int too large for a native value");
                return false;
            }
            out = Value(m);
        }
    } else if (PyFloat_Check(o)) {
        out = Value(PyFloat_AS_DOUBLE(o));
    } else if (PyUnicode_Check(o)) {
        Py_ssize_t n;
        const char* s = PyUnicode_AsUTF8AndSize(o, &n);
        if (s == nullptr) return false;
        out = Value(std::string(s, static_cast<size_t>(n)));
    } else if (PyList_Check(o) || PyTuple_Check(o)) {
        out = Value::list();
        PyObject* seq = PySequence_Fast(o, "sequence");
        if (seq == nullptr) return false;
        Py_ssize_t n = PySequence_Fast_GET_SIZE(seq);
        for (Py_ssize_t i = 0; i < n; ++i) {
            Value item;
            if (!py_to_value(PySequence_Fast_GET_ITEM(seq, i), item, depth + 1)) {
                Py_DECREF(seq);
                return false;
            }
            out.append(std::move(item));
        }
        Py_DECREF(seq);
    } else if (PyDict_Check(o)) {
        out = Value::dict();
        PyObject *k, *v;
        Py_ssize_t pos = 0;
        while (PyDict_Next(o, &pos, &k, &v)) {
            if (!PyUnicode_Check(k)) {
                PyErr_SetString(PyExc_TypeError, "native values need str dict keys");
                return false;
            }
            Value item;
            if (!py_to_value(v, item, depth + 1)) return false;
            out[PyUnicode_AsUTF8(k)] = std::move(item);
        }
    } else if (PyAnySet_Check(o)) {
        // sets become sorted lists of ints (JSON form of move memory)
        PyObject* lst = PySequence_List(o);
        if (lst == nullptr) return false;
        if (PyList_Sort(lst) < 0) {
            Py_DECREF(lst);
            return false;
        }
        bool okk = py_to_value(lst, out, depth + 1);
        Py_DECREF(lst);
        return okk;
    } else {
        PyErr_Format(PyExc_TypeError, "cannot pass %R to a native move", o);
        return false;
    }
    return true;
}

// ============================================================================ RNG transfer
// Fast path: random.Random's C base (_random.Random) is {PyObject_HEAD; int index;
// uint32_t state[624]} in CPython 3.x.  The layout is checked once at import against
// getstate() of a probe object; if it does not match, every transfer uses getstate/setstate.
struct RawRandom {
    PyObject_HEAD
    int index;
    uint32_t state[624];
};
PyTypeObject* g_random_type = nullptr;
bool g_raw_random = false;

void probe_random() {
    PyObject* mod = PyImport_ImportModule("_random");
    if (mod == nullptr) {
        PyErr_Clear();
        return;
    }
    PyObject* type = PyObject_GetAttrString(mod, "Random");
    Py_DECREF(mod);
    if (type == nullptr || !PyType_Check(type)) {
        Py_XDECREF(type);
        PyErr_Clear();
        return;
    }
    PyObject* inst = PyObject_CallFunction(type, "i", 20261212);
    PyObject* st = inst ? PyObject_CallMethod(inst, "getstate", nullptr) : nullptr;
    bool ok = st != nullptr && PyTuple_Check(st) && PyTuple_GET_SIZE(st) == 625 &&
              static_cast<size_t>(Py_TYPE(inst)->tp_basicsize) >= sizeof(RawRandom);
    if (ok) {
        // advance a little so the index is not the trivial 624
        PyObject* r = PyObject_CallMethod(inst, "getrandbits", "i", 32);
        Py_XDECREF(r);
        Py_DECREF(st);
        st = PyObject_CallMethod(inst, "getstate", nullptr);
        ok = st != nullptr && PyTuple_Check(st) && PyTuple_GET_SIZE(st) == 625;
    }
    if (ok) {
        const RawRandom* raw = reinterpret_cast<const RawRandom*>(inst);
        for (int i = 0; i < 624 && ok; ++i)
            ok = PyLong_AsUnsignedLong(PyTuple_GET_ITEM(st, i)) == raw->state[i];
        ok = ok && PyLong_AsLong(PyTuple_GET_ITEM(st, 624)) == raw->index;
    }
    if (PyErr_Occurred()) {
        PyErr_Clear();
        ok = false;
    }
    Py_XDECREF(st);
    Py_XDECREF(inst);
    if (ok) {
        g_random_type = reinterpret_cast<PyTypeObject*>(type);  // keeps the reference
        g_raw_random = true;
    } else {
        Py_DECREF(type);
    }
}

// rng.getstate() -> PyRandom; returns the (version, internal, gauss) tuple for set_rng
// (Py_None on the fast path).
PyObject* get_rng(PyObject* rng, PyRandom& r) {
    if (g_raw_random && PyObject_TypeCheck(rng, g_random_type)) {
        const RawRandom* raw = reinterpret_cast<const RawRandom*>(rng);
        try {
            r.setstate(raw->state, raw->index);
        } catch (const std::exception& e) {
            PyErr_SetString(PyExc_ValueError, e.what());
            return nullptr;
        }
        Py_RETURN_NONE;
    }
    PyObject* st = PyObject_CallMethod(rng, "getstate", nullptr);
    if (st == nullptr) return nullptr;
    if (!PyTuple_Check(st) || PyTuple_GET_SIZE(st) != 3) {
        Py_DECREF(st);
        PyErr_SetString(PyExc_TypeError, "rng.getstate() is not a random.Random state");
        return nullptr;
    }
    PyObject* internal = PyTuple_GET_ITEM(st, 1);
    if (!PyTuple_Check(internal) || PyTuple_GET_SIZE(internal) != 625) {
        Py_DECREF(st);
        PyErr_SetString(PyExc_TypeError, "rng.getstate() is not a random.Random state");
        return nullptr;
    }
    uint32_t mt[624];
    for (int i = 0; i < 624; ++i) {
        unsigned long x = PyLong_AsUnsignedLong(PyTuple_GET_ITEM(internal, i));
        if (x == static_cast<unsigned long>(-1) && PyErr_Occurred()) {
            Py_DECREF(st);
            return nullptr;
        }
        mt[i] = static_cast<uint32_t>(x);
    }
    long idx = PyLong_AsLong(PyTuple_GET_ITEM(internal, 624));
    if (idx == -1 && PyErr_Occurred()) {
        Py_DECREF(st);
        return nullptr;
    }
    try {
        r.setstate(mt, static_cast<int>(idx));
    } catch (const std::exception& e) {
        Py_DECREF(st);
        PyErr_SetString(PyExc_ValueError, e.what());
        return nullptr;
    }
    return st;
}

bool set_rng(PyObject* rng, const PyRandom& r, PyObject* old) {
    uint32_t mt[624];
    int idx;
    r.getstate(mt, idx);
    if (old == Py_None) {
        RawRandom* raw = reinterpret_cast<RawRandom*>(rng);
        std::memcpy(raw->state, mt, sizeof(mt));
        raw->index = idx;
        return true;
    }
    PyObject* internal = PyTuple_New(625);
    if (internal == nullptr) return false;
    for (int i = 0; i < 624; ++i) PyTuple_SET_ITEM(internal, i, PyLong_FromUnsignedLong(mt[i]));
    PyTuple_SET_ITEM(internal, 624, PyLong_FromLong(idx));
    PyObject* st = PyTuple_Pack(3, PyTuple_GET_ITEM(old, 0), internal, PyTuple_GET_ITEM(old, 2));
    Py_DECREF(internal);
    if (st == nullptr) return false;
    PyObject* res = PyObject_CallMethod(rng, "setstate", "(O)", st);
    Py_DECREF(st);
    if (res == nullptr) return false;
    Py_DECREF(res);
    return true;
}

// ============================================================================ Budget transfer
struct StopCtx {
    PyObject* stop;
    bool failed;
};

bool call_stop(void* p) {
    StopCtx* c = static_cast<StopCtx*>(p);
    if (c->failed) return true;
    PyObject* r = PyObject_CallNoArgs(c->stop);
    if (r == nullptr) {
        c->failed = true;
        return true;
    }
    int t = PyObject_IsTrue(r);
    Py_DECREF(r);
    if (t < 0) {
        c->failed = true;
        return true;
    }
    return t != 0;
}

// Interned attribute names of core.budget.Budget (created once).
struct BudgetNames {
    PyObject *limit, *used, *check_every, *next_check, *deadline, *expired, *stop;
    BudgetNames()
        : limit(PyUnicode_InternFromString("limit")),
          used(PyUnicode_InternFromString("used")),
          check_every(PyUnicode_InternFromString("check_every")),
          next_check(PyUnicode_InternFromString("_next_check")),
          deadline(PyUnicode_InternFromString("deadline")),
          expired(PyUnicode_InternFromString("_expired")),
          stop(PyUnicode_InternFromString("stop")) {}
    bool ok() const { return limit && used && check_every && next_check && deadline && expired && stop; }
};

const BudgetNames* budget_names() {
    static BudgetNames* names = nullptr;
    if (names == nullptr) {
        BudgetNames* n = new BudgetNames();
        if (!n->ok()) return nullptr;  // (leaks the partial object: only on out-of-memory)
        names = n;
    }
    return names;
}

bool get_i64(PyObject* o, PyObject* attr, int64_t& out, bool& is_none) {
    PyObject* v = PyObject_GetAttr(o, attr);
    if (v == nullptr) return false;
    is_none = v == Py_None;
    if (!is_none) {
        long long x = PyLong_AsLongLong(v);
        if (x == -1 && PyErr_Occurred()) {
            Py_DECREF(v);
            return false;
        }
        out = x;
    }
    Py_DECREF(v);
    return true;
}

bool get_budget(PyObject* b, Budget& out, StopCtx& stop) {
    const BudgetNames* nm = budget_names();
    if (nm == nullptr) return false;
    bool none;
    int64_t x = 0;
    if (!get_i64(b, nm->limit, x, none)) return false;
    out.has_limit = !none;
    out.limit = x;
    if (!get_i64(b, nm->used, out.used, none)) return false;
    if (!get_i64(b, nm->check_every, out.check_every, none)) return false;
    if (!get_i64(b, nm->next_check, out.next_check, none)) return false;
    PyObject* d = PyObject_GetAttr(b, nm->deadline);
    if (d == nullptr) return false;
    out.has_deadline = d != Py_None;
    if (out.has_deadline) {
        out.deadline = PyFloat_AsDouble(d);
        if (out.deadline == -1.0 && PyErr_Occurred()) {
            Py_DECREF(d);
            return false;
        }
    }
    Py_DECREF(d);
    PyObject* e = PyObject_GetAttr(b, nm->expired);
    if (e == nullptr) return false;
    out.expired = PyObject_IsTrue(e) == 1;
    Py_DECREF(e);
    PyObject* s = PyObject_GetAttr(b, nm->stop);
    if (s == nullptr) return false;
    if (s != Py_None) {
        stop.stop = s;  // borrowed for the call (the budget keeps it alive)
        stop.failed = false;
        out.stop_fn = &call_stop;
        out.stop_ctx = &stop;
    }
    Py_DECREF(s);
    return true;
}

bool put_budget(PyObject* b, const Budget& in) {
    const BudgetNames* nm = budget_names();
    if (nm == nullptr) return false;
    PyObject* u = PyLong_FromLongLong(in.used);
    PyObject* nc = PyLong_FromLongLong(in.next_check);
    bool okk = u && nc && PyObject_SetAttr(b, nm->used, u) == 0 &&
               PyObject_SetAttr(b, nm->next_check, nc) == 0 &&
               PyObject_SetAttr(b, nm->expired, in.expired ? Py_True : Py_False) == 0;
    Py_XDECREF(u);
    Py_XDECREF(nc);
    return okk;
}

// ============================================================================ objects
struct VSObject;

struct JournalObject {
    PyObject_HEAD
    VSObject* state;
    JournalRef ref;
};

struct UndoObject {
    PyObject_HEAD
    VSObject* state;
    PyObject* removed;  // tuple
    PyObject* stuck;    // set
    UndoRef ref;
    OwnedUndo* owned;   // removal made with no journal open (data copied out)
    bool spent;
};

struct VSObject {
    PyObject_HEAD
    xf::ValueSet* vs;
    int n;
    PyObject* inputs;   // tuple
    PyObject* iset;     // frozenset
    PyObject* rows;     // tuple
    PyObject* targets;  // tuple
    PyObject* tset;     // frozenset
    PyObject* cap;      // int or None
    PyObject* l1allow;  // frozenset or None
    // Python int of each slot's value, created on first use (values(), key(), ... return
    // the same int objects, as Python's dict keys do): entry valid while the slot's mask is.
    std::vector<PyObject*>* ints;
    std::vector<Mask>* int_masks;
};

// New reference to the Python int of slot s.
PyObject* slot_int(VSObject* self, Slot s) {
    const Mask& m = self->vs->mask(s);
    size_t i = static_cast<size_t>(s);
    std::vector<PyObject*>& c = *self->ints;
    if (i >= c.size()) {
        c.resize(std::max<size_t>(i + 1, 2 * c.size()), nullptr);
        self->int_masks->resize(c.size(), Mask::zero());
    }
    PyObject* o = c[i];
    if (o == nullptr || !((*self->int_masks)[i] == m)) {
        Py_XDECREF(o);
        o = from_mask(m);
        if (o == nullptr) {
            c[i] = nullptr;
            return nullptr;
        }
        c[i] = o;
        (*self->int_masks)[i] = m;
    }
    Py_INCREF(o);
    return o;
}

struct MoveHandleObject {
    PyObject_HEAD
    NativeMove* move;
    PyObject* name;
};

PyTypeObject VSType = {PyVarObject_HEAD_INIT(nullptr, 0)};
PyTypeObject JournalType = {PyVarObject_HEAD_INIT(nullptr, 0)};
PyTypeObject UndoType = {PyVarObject_HEAD_INIT(nullptr, 0)};
PyTypeObject MoveHandleType = {PyVarObject_HEAD_INIT(nullptr, 0)};

// ---------------------------------------------------------------------------- Journal
PyObject* journal_new(VSObject* st, JournalRef ref) {
    JournalObject* j = PyObject_New(JournalObject, &JournalType);
    if (j == nullptr) return nullptr;
    Py_INCREF(st);
    j->state = st;
    j->ref = ref;
    return reinterpret_cast<PyObject*>(j);
}

void journal_dealloc(JournalObject* j) {
    Py_XDECREF(j->state);
    PyObject_Free(j);
}

PyObject* journal_get_open(JournalObject* j, void*) {
    return PyBool_FromLong(j->state->vs->journal_open(j->ref));
}
PyObject* journal_get_state(JournalObject* j, void*) {
    Py_INCREF(j->state);
    return reinterpret_cast<PyObject*>(j->state);
}
PyObject* journal_get_mark(JournalObject* j, void*) { return PyLong_FromUnsignedLong(j->ref.mark); }

PyObject* journal_changes(JournalObject* j, PyObject*) {
    XF_TRY
    std::vector<Mask> added, removed;
    j->state->vs->journal_changes(j->ref, added, removed);
    PyObject* a = list_of_masks(added);
    PyObject* r = list_of_masks(removed);
    if (a == nullptr || r == nullptr) {
        Py_XDECREF(a);
        Py_XDECREF(r);
        return nullptr;
    }
    PyObject* t = PyTuple_Pack(2, a, r);
    Py_DECREF(a);
    Py_DECREF(r);
    return t;
    XF_CATCH
}

PyMethodDef journal_methods[] = {
    {"changes", reinterpret_cast<PyCFunction>(journal_changes), METH_NOARGS,
     "Net (added, removed) value lists (sorted) relative to the state at the mark."},
    {nullptr, nullptr, 0, nullptr}};

PyGetSetDef journal_getset[] = {
    {"open", reinterpret_cast<getter>(journal_get_open), nullptr, "True while the journal is open", nullptr},
    {"state", reinterpret_cast<getter>(journal_get_state), nullptr, "the ValueSet", nullptr},
    {"mark", reinterpret_cast<getter>(journal_get_mark), nullptr, "log index where it starts", nullptr},
    {nullptr, nullptr, nullptr, nullptr, nullptr}};

// ---------------------------------------------------------------------------- Undo
void undo_dealloc(UndoObject* u) {
    Py_XDECREF(u->state);
    Py_XDECREF(u->removed);
    Py_XDECREF(u->stuck);
    delete u->owned;
    PyObject_Free(u);
}

PyMemberDef undo_members[] = {
    {"removed", T_OBJECT_EX, offsetof(UndoObject, removed), READONLY, "values taken out of U (tuple)"},
    {"stuck", T_OBJECT_EX, offsetof(UndoObject, stuck), READONLY, "values left in U that became unrealizable (set)"},
    {nullptr, 0, 0, 0, nullptr}};

// Undo for the record just pushed by remove/retain.
PyObject* undo_new(VSObject* st, UndoRef ref) {
    xf::ValueSet* vs = st->vs;
    size_t nr = vs->undo_removed_count(ref);
    PyObject* removed = PyTuple_New(static_cast<Py_ssize_t>(nr));
    if (removed == nullptr) return nullptr;
    for (size_t i = 0; i < nr; ++i) {
        PyObject* o = from_mask(vs->undo_removed(ref, i));
        if (o == nullptr) {
            Py_DECREF(removed);
            return nullptr;
        }
        PyTuple_SET_ITEM(removed, static_cast<Py_ssize_t>(i), o);
    }
    std::vector<Mask> sm;
    size_t ns = vs->undo_stuck_count(ref);
    sm.reserve(ns);
    for (size_t i = 0; i < ns; ++i) sm.push_back(vs->mask(vs->undo_stuck(ref, i)));
    PyObject* stuck = set_of_masks(sm);
    if (stuck == nullptr) {
        Py_DECREF(removed);
        return nullptr;
    }
    UndoObject* u = PyObject_New(UndoObject, &UndoType);
    if (u == nullptr) {
        Py_DECREF(removed);
        Py_DECREF(stuck);
        return nullptr;
    }
    Py_INCREF(st);
    u->state = st;
    u->removed = removed;
    u->stuck = stuck;
    u->ref = ref;
    u->owned = nullptr;
    u->spent = false;
    if (!vs->journaling()) {
        // Python does not log removals made outside a journal: keep the record in the object.
        u->owned = new OwnedUndo();
        vs->detach_top(*u->owned);
    }
    return reinterpret_cast<PyObject*>(u);
}

// ---------------------------------------------------------------------------- ValueSet
void vs_dealloc(VSObject* self) {
    if (self->ints != nullptr)
        for (PyObject* o : *self->ints) Py_XDECREF(o);
    delete self->ints;
    delete self->int_masks;
    delete self->vs;
    Py_XDECREF(self->inputs);
    Py_XDECREF(self->iset);
    Py_XDECREF(self->rows);
    Py_XDECREF(self->targets);
    Py_XDECREF(self->tset);
    Py_XDECREF(self->cap);
    Py_XDECREF(self->l1allow);
    Py_TYPE(self)->tp_free(reinterpret_cast<PyObject*>(self));
}

PyObject* vs_new(PyTypeObject* type, PyObject*, PyObject*) {
    VSObject* self = reinterpret_cast<VSObject*>(type->tp_alloc(type, 0));
    if (self == nullptr) return nullptr;
    self->vs = nullptr;
    self->ints = new std::vector<PyObject*>();
    self->int_masks = new std::vector<Mask>();
    self->n = 0;
    self->inputs = self->iset = self->rows = self->targets = self->tset = nullptr;
    Py_INCREF(Py_None);
    self->cap = Py_None;
    Py_INCREF(Py_None);
    self->l1allow = Py_None;
    return reinterpret_cast<PyObject*>(self);
}

// int(item) as a Mask when 0 <= int(item) < 2**n; else ValueError(fmt % (int(item), n)).
bool checked_value(PyObject* item, int n, const char* fmt, Mask& m) {
    PyObject* v = PyNumber_Long(item);
    if (v == nullptr) return false;
    int r = to_mask(v, m);
    if (r < 0) {
        Py_DECREF(v);
        return false;
    }
    if (r == 0 || m.bit_length() > n) {
        PyErr_Format(PyExc_ValueError, fmt, v, n);
        Py_DECREF(v);
        return false;
    }
    Py_DECREF(v);
    return true;
}

int vs_init(VSObject* self, PyObject* args, PyObject* kwds) {
    static const char* kwlist[] = {"n", "targets", "values", "cap", "pairsums", nullptr};
    PyObject *on, *otargets, *ovalues = nullptr, *ocap = Py_None, *opairs = Py_False;
    if (!PyArg_ParseTupleAndKeywords(args, kwds, "OO|OOO", const_cast<char**>(kwlist), &on, &otargets, &ovalues,
                                     &ocap, &opairs))
        return -1;
    if (self->vs != nullptr) {
        PyErr_SetString(PyExc_RuntimeError, "ValueSet already initialised");
        return -1;
    }
    long n = -1;
    if (PyLong_CheckExact(on)) {
        int overflow = 0;
        n = PyLong_AsLongAndOverflow(on, &overflow);
        if (overflow > 0) n = LONG_MAX;
        if (overflow < 0) n = -1;
    }
    if (n <= 0) {
        PyErr_SetString(PyExc_ValueError, "n must be a positive int");
        return -1;
    }
    int cap = -1;
    if (ocap != Py_None) {
        long c = -1;
        if (PyLong_CheckExact(ocap)) {
            int overflow = 0;
            c = PyLong_AsLongAndOverflow(ocap, &overflow);
            if (overflow > 0) c = LONG_MAX;
            if (overflow < 0) c = -1;
        }
        if (c < 0) {
            PyErr_SetString(PyExc_ValueError, "cap must be a nonnegative int or None");
            return -1;
        }
        cap = static_cast<int>(c > (1L << 29) ? (1L << 29) : c);  // no level can get that high
    }
    if (n > kMaxBits) {
        PyErr_Format(PyExc_ValueError, "n = %ld exceeds this native module (%d bits)", n, kMaxBits);
        return -1;
    }
    int pairs = PyObject_IsTrue(opairs);
    if (pairs < 0) return -1;
    std::vector<Mask> rows, values;
    PyObject* seq = PySequence_List(otargets);
    if (seq == nullptr) return -1;
    Py_ssize_t k = PyList_GET_SIZE(seq);
    for (Py_ssize_t i = 0; i < k; ++i) {
        Mask m;
        if (!checked_value(PyList_GET_ITEM(seq, i), static_cast<int>(n), "target row %S outside %d inputs", m)) {
            Py_DECREF(seq);
            return -1;
        }
        rows.push_back(m);
    }
    Py_DECREF(seq);
    if (ovalues != nullptr && ovalues != Py_None) {
        PyObject* it = PyObject_GetIter(ovalues);
        if (it == nullptr) return -1;
        PyObject* item;
        while ((item = PyIter_Next(it)) != nullptr) {
            PyObject* v = PyNumber_Long(item);
            Py_DECREF(item);
            if (v == nullptr) break;
            Mask m;
            int r = to_mask(v, m);
            if (r < 0) {
                Py_DECREF(v);
                break;
            }
            bool skip = r == 1 && (m.is_zero() || (m.popcount() == 1 && m.lowest_bit() < n));
            if (!skip) {
                if (r == 0 || m.bit_length() > n) {
                    PyErr_Format(PyExc_ValueError, "value %S outside %d inputs", v, static_cast<int>(n));
                    Py_DECREF(v);
                    break;
                }
                values.push_back(m);
            }
            Py_DECREF(v);
        }
        Py_DECREF(it);
        if (PyErr_Occurred()) return -1;
    }
    try {
        self->vs = new xf::ValueSet(static_cast<int>(n), rows, values, cap, pairs != 0);
    } catch (const std::invalid_argument& e) {
        PyErr_SetString(PyExc_ValueError, e.what());
        return -1;
    } catch (const std::exception& e) {
        PyErr_SetString(PyExc_RuntimeError, e.what());
        return -1;
    }
    self->n = static_cast<int>(n);
    self->rows = PyTuple_New(static_cast<Py_ssize_t>(rows.size()));
    if (self->rows == nullptr) return -1;
    for (size_t i = 0; i < rows.size(); ++i) PyTuple_SET_ITEM(self->rows, static_cast<Py_ssize_t>(i), from_mask(rows[i]));
    const auto& tg = self->vs->targets();
    self->targets = PyTuple_New(static_cast<Py_ssize_t>(tg.size()));
    if (self->targets == nullptr) return -1;
    for (size_t i = 0; i < tg.size(); ++i) PyTuple_SET_ITEM(self->targets, static_cast<Py_ssize_t>(i), from_mask(tg[i]));
    self->tset = PyFrozenSet_New(self->targets);
    self->inputs = PyTuple_New(n);
    if (self->inputs == nullptr) return -1;
    for (long i = 0; i < n; ++i) PyTuple_SET_ITEM(self->inputs, i, from_mask(Mask::unit(static_cast<int>(i))));
    self->iset = PyFrozenSet_New(self->inputs);
    Py_DECREF(self->cap);
    Py_INCREF(ocap);
    self->cap = ocap;
    if (self->tset == nullptr || self->iset == nullptr) return -1;
    return 0;
}

#define VS_READY(self)                                                       \
    if ((self)->vs == nullptr) {                                             \
        PyErr_SetString(PyExc_RuntimeError, "ValueSet is not initialised"); \
        return nullptr;                                                      \
    }

// ---- attributes
PyObject* vs_get_n(VSObject* s, void*) { return PyLong_FromLong(s->n); }
#define VS_OBJ_GETTER(name)                         \
    PyObject* vs_get_##name(VSObject* s, void*) {   \
        if (s->name == nullptr) Py_RETURN_NONE;     \
        Py_INCREF(s->name);                         \
        return s->name;                             \
    }
VS_OBJ_GETTER(inputs)
VS_OBJ_GETTER(iset)
VS_OBJ_GETTER(rows)
VS_OBJ_GETTER(targets)
VS_OBJ_GETTER(tset)
VS_OBJ_GETTER(cap)
VS_OBJ_GETTER(l1allow)
PyObject* vs_get_pairsums(VSObject* s, void*) {
    VS_READY(s);
    return PyBool_FromLong(s->vs->pairsums());
}

PyObject* vs_level_dict(VSObject* self, PyObject* = nullptr) {
    VS_READY(self);
    xf::ValueSet* vs = self->vs;
    PyObject* d = PyDict_New();
    for (Slot s : vs->alive_slots()) {
        if (!vs->realized(s)) continue;
        PyObject* k = slot_int(self, s);
        PyObject* v = PyLong_FromLong(vs->level(s));
        PyDict_SetItem(d, k, v);
        Py_DECREF(k);
        Py_DECREF(v);
    }
    return d;
}
PyObject* vs_par_dict(VSObject* self, PyObject* = nullptr) {
    VS_READY(self);
    xf::ValueSet* vs = self->vs;
    PyObject* d = PyDict_New();
    for (Slot s : vs->alive_slots()) {
        if (vs->par(s) < 0) continue;
        PyObject* k = slot_int(self, s);
        PyObject* v = slot_int(self, vs->par(s));
        PyDict_SetItem(d, k, v);
        Py_DECREF(k);
        Py_DECREF(v);
    }
    return d;
}
PyObject* vs_kids_dict(VSObject* self, PyObject* = nullptr) {
    VS_READY(self);
    xf::ValueSet* vs = self->vs;
    PyObject* d = PyDict_New();
    std::vector<Mask> tmp;
    for (Slot s : vs->alive_slots()) {
        tmp.clear();
        for (Slot c : vs->kids(s)) tmp.push_back(vs->mask(c));
        PyObject* k = slot_int(self, s);
        PyObject* v = set_of_masks(tmp);
        PyDict_SetItem(d, k, v);
        Py_DECREF(k);
        Py_DECREF(v);
    }
    return d;
}
PyObject* vs_tri_dict(VSObject* self, PyObject* = nullptr) {
    VS_READY(self);
    xf::ValueSet* vs = self->vs;
    PyObject* d = PyDict_New();
    std::vector<Mask> tmp;
    for (Slot s : vs->alive_slots()) {
        tmp.clear();
        vs->for_each_recipe(s, [&](Slot x, Slot y) {
            tmp.push_back(vs->mask(x));
            tmp.push_back(vs->mask(y));
        });
        PyObject* k = slot_int(self, s);
        PyObject* v = set_of_masks(tmp);
        PyDict_SetItem(d, k, v);
        Py_DECREF(k);
        Py_DECREF(v);
    }
    return d;
}
PyObject* vs_get_level(VSObject* s, void*) { return vs_level_dict(s); }
PyObject* vs_get_par(VSObject* s, void*) { return vs_par_dict(s); }
PyObject* vs_get_kids(VSObject* s, void*) { return vs_kids_dict(s); }
PyObject* vs_get_tri(VSObject* s, void*) { return vs_tri_dict(s); }

// ---- mutations
PyObject* vs_add(VSObject* self, PyObject* args, PyObject* kwds) {
    VS_READY(self);
    static const char* kwlist[] = {"w", "partners", nullptr};
    PyObject *ow, *op = Py_None;
    if (!PyArg_ParseTupleAndKeywords(args, kwds, "O|O", const_cast<char**>(kwlist), &ow, &op)) return nullptr;
    Mask w;
    int r = to_mask(ow, w, true);
    if (r < 0) return nullptr;
    if (r == 0) {
        PyErr_Format(PyExc_ValueError, "value %R is not representable in this native module", ow);
        return nullptr;
    }
    XF_TRY
    bool done;
    if (op == Py_None) {
        done = self->vs->add(w);
    } else {
        std::vector<Mask> ps;
        if (!collect_masks(op, ps)) return nullptr;
        done = self->vs->add(w, ps.data(), ps.size());
    }
    return PyBool_FromLong(done);
    XF_CATCH
}

PyObject* vs_remove(VSObject* self, PyObject* values) {
    VS_READY(self);
    std::vector<Mask> ms;
    if (!collect_masks(values, ms)) return nullptr;
    XF_TRY
    UndoRef u = self->vs->remove(ms.data(), ms.size());
    return undo_new(self, u);
    XF_CATCH
}

PyObject* vs_restore(VSObject* self, PyObject* arg) {
    VS_READY(self);
    if (!PyObject_TypeCheck(arg, &UndoType)) {
        PyErr_SetString(PyExc_TypeError, "restore() needs an Undo returned by remove()");
        return nullptr;
    }
    UndoObject* u = reinterpret_cast<UndoObject*>(arg);
    if (u->state != self) {
        PyErr_SetString(PyExc_ValueError, "restore() got an Undo of another state");
        return nullptr;
    }
    xf::ValueSet* vs = self->vs;
    XF_TRY
    if (vs->journaling()) {
        if (u->owned != nullptr || u->spent || vs->top_serial() != u->ref.serial || !vs->top_is_remove()) {
            PyErr_SetString(PyExc_ValueError, "restore() must undo the most recent journaled remove()");
            return nullptr;
        }
        vs->restore(u->ref);
    } else {
        if (u->owned == nullptr || u->spent) {
            if (!u->spent && vs->top_serial() == u->ref.serial && vs->top_is_remove()) {
                vs->restore(u->ref);
            } else {
                PyErr_SetString(PyExc_ValueError,
                                "restore(): this removal record is no longer available (its journal was closed "
                                "or it was restored already)");
                return nullptr;
            }
        } else {
            UndoRef ref = vs->attach(*u->owned);
            vs->restore(ref);
            delete u->owned;
            u->owned = nullptr;
        }
    }
    u->spent = true;
    Py_RETURN_NONE;
    XF_CATCH
}

PyObject* vs_retain(VSObject* self, PyObject* keep) {
    VS_READY(self);
    std::vector<Mask> ms;
    if (!collect_masks(keep, ms)) return nullptr;
    XF_TRY
    TempMaskSet k;
    for (const Mask& m : ms) k.insert(m);
    UndoRef u = self->vs->retain(k);
    return undo_new(self, u);
    XF_CATCH
}

PyObject* vs_trim(VSObject* self, PyObject*) {
    VS_READY(self);
    XF_TRY
    self->vs->trim();
    Py_RETURN_NONE;
    XF_CATCH
}

PyObject* vs_apply_changes(VSObject* self, PyObject* args) {
    VS_READY(self);
    PyObject *oa, *orr;
    if (!PyArg_ParseTuple(args, "OO", &oa, &orr)) return nullptr;
    std::vector<Mask> a, r;
    if (!collect_masks(oa, a) || !collect_masks(orr, r)) return nullptr;
    XF_TRY
    self->vs->apply_changes(a, r);
    Py_RETURN_NONE;
    XF_CATCH
}

// ---- journals
PyObject* vs_journal(VSObject* self, PyObject*) {
    VS_READY(self);
    XF_TRY
    return journal_new(self, self->vs->journal());
    XF_CATCH
}

JournalObject* as_journal(VSObject* self, PyObject* arg) {
    if (!PyObject_TypeCheck(arg, &JournalType)) {
        PyErr_SetString(PyExc_TypeError, "expected a Journal");
        return nullptr;
    }
    JournalObject* j = reinterpret_cast<JournalObject*>(arg);
    if (j->state != self || !self->vs->journal_open(j->ref)) {
        PyErr_SetString(PyExc_ValueError, "journal is not open on this state");
        return nullptr;
    }
    return j;
}

PyObject* vs_commit(VSObject* self, PyObject* arg) {
    VS_READY(self);
    JournalObject* j = as_journal(self, arg);
    if (j == nullptr) return nullptr;
    XF_TRY
    self->vs->commit(j->ref);
    Py_RETURN_NONE;
    XF_CATCH
}

PyObject* vs_rollback(VSObject* self, PyObject* arg) {
    VS_READY(self);
    JournalObject* j = as_journal(self, arg);
    if (j == nullptr) return nullptr;
    XF_TRY
    self->vs->rollback(j->ref);
    Py_RETURN_NONE;
    XF_CATCH
}

// ---- queries
PyObject* vs_ok(VSObject* self, PyObject*) {
    VS_READY(self);
    return PyBool_FromLong(self->vs->ok());
}
PyObject* vs_depth(VSObject* self, PyObject*) {
    VS_READY(self);
    int d = self->vs->depth();
    if (d < 0) Py_RETURN_NONE;
    return PyLong_FromLong(d);
}
PyObject* vs_count(VSObject* self, PyObject*) {
    VS_READY(self);
    return PyLong_FromLongLong(self->vs->count());
}
PyObject* vs_size(VSObject* self, PyObject*) {
    VS_READY(self);
    return PyLong_FromLongLong(self->vs->size());
}
PyObject* vs_values(VSObject* self, PyObject*) {
    VS_READY(self);
    const auto& sv = self->vs->sorted_values();
    PyObject* l = PyList_New(static_cast<Py_ssize_t>(sv.size()));
    if (l == nullptr) return nullptr;
    for (size_t i = 0; i < sv.size(); ++i) PyList_SET_ITEM(l, static_cast<Py_ssize_t>(i), slot_int(self, sv[i]));
    return l;
}
PyObject* vs_key(VSObject* self, PyObject*) {
    VS_READY(self);
    xf::ValueSet* vs = self->vs;
    PyObject* f = PyFrozenSet_New(nullptr);
    if (f == nullptr) return nullptr;
    for (Slot s : vs->alive_slots()) {
        if (vs->is_input(s)) continue;
        PyObject* o = slot_int(self, s);
        if (o == nullptr || PySet_Add(f, o) < 0) {
            Py_XDECREF(o);
            Py_DECREF(f);
            return nullptr;
        }
        Py_DECREF(o);
    }
    return f;
}
PyObject* vs_digest(VSObject* self, PyObject*) {
    VS_READY(self);
    return PyLong_FromUnsignedLongLong(self->vs->digest());
}
PyObject* vs_live(VSObject* self, PyObject*) {
    VS_READY(self);
    std::vector<Slot> lv;
    self->vs->live(lv);
    std::vector<Mask> m;
    for (Slot s : lv) m.push_back(self->vs->mask(s));
    return set_of_masks(m);
}
PyObject* vs_gates(VSObject* self, PyObject*) {
    VS_READY(self);
    std::vector<std::pair<int32_t, int32_t>> g;
    std::vector<int32_t> outs;
    if (!self->vs->gates(g, outs)) {
        PyErr_SetString(PyExc_ValueError, "gates() needs every target realized (ok() is False)");
        return nullptr;
    }
    PyObject* gl = PyList_New(static_cast<Py_ssize_t>(g.size()));
    for (size_t i = 0; i < g.size(); ++i)
        PyList_SET_ITEM(gl, static_cast<Py_ssize_t>(i), Py_BuildValue("(ii)", g[i].first, g[i].second));
    PyObject* ol = PyList_New(static_cast<Py_ssize_t>(outs.size()));
    for (size_t i = 0; i < outs.size(); ++i) PyList_SET_ITEM(ol, static_cast<Py_ssize_t>(i), PyLong_FromLong(outs[i]));
    PyObject* t = PyTuple_Pack(2, gl, ol);
    Py_DECREF(gl);
    Py_DECREF(ol);
    return t;
}

// stuck iterable -> member slots (others dropped)
bool stuck_slots(xf::ValueSet* vs, PyObject* o, std::vector<Slot>& out) {
    std::vector<Mask> ms;
    if (!collect_masks(o, ms)) return false;
    out.clear();
    for (const Mask& m : ms) {
        Slot s = vs->slot_of(m);
        if (s >= 0) out.push_back(s);
    }
    return true;
}

PyObject* vs_repair_candidates(VSObject* self, PyObject* args, PyObject* kwds) {
    VS_READY(self);
    static const char* kwlist[] = {"stuck", "forbid", nullptr};
    PyObject *os, *of = Py_None;
    if (!PyArg_ParseTupleAndKeywords(args, kwds, "O|O", const_cast<char**>(kwlist), &os, &of)) return nullptr;
    std::vector<Slot> st;
    std::vector<Mask> forbid, out;
    if (!stuck_slots(self->vs, os, st) || !collect_masks(of, forbid)) return nullptr;
    XF_TRY
    self->vs->repair_candidates(st, forbid.data(), forbid.size(), out);
    return list_of_masks(out);
    XF_CATCH
}

PyObject* vs_valid_repairs(VSObject* self, PyObject* args, PyObject* kwds) {
    VS_READY(self);
    static const char* kwlist[] = {"stuck", "forbid", "partners", nullptr};
    PyObject *os, *of = Py_None, *op = Py_None;
    if (!PyArg_ParseTupleAndKeywords(args, kwds, "O|OO", const_cast<char**>(kwlist), &os, &of, &op)) return nullptr;
    std::vector<Slot> st;
    std::vector<Mask> forbid, out;
    if (!stuck_slots(self->vs, os, st) || !collect_masks(of, forbid)) return nullptr;
    XF_TRY
    xf::ValueSet::PartnerMap pm;
    pm.clear();
    self->vs->valid_repairs(st, forbid.data(), forbid.size(), out, op == Py_None ? nullptr : &pm);
    if (op != Py_None) {
        for (size_t i = 0; i < pm.keys.size(); ++i) {
            std::vector<Mask> ps(pm.data.begin() + pm.begin[i], pm.data.begin() + pm.begin[i + 1]);
            PyObject* k = from_mask(pm.keys[i]);
            PyObject* v = set_of_masks(ps);
            int rc = (k && v) ? PyObject_SetItem(op, k, v) : -1;
            Py_XDECREF(k);
            Py_XDECREF(v);
            if (rc < 0) return nullptr;
        }
    }
    return list_of_masks(out);
    XF_CATCH
}

PyObject* vs_unlocks(VSObject* self, PyObject* args) {
    VS_READY(self);
    PyObject *ow, *os;
    if (!PyArg_ParseTuple(args, "OO", &ow, &os)) return nullptr;
    Mask w;
    int r = to_mask(ow, w, true);
    if (r < 0) return nullptr;
    if (r == 0) Py_RETURN_FALSE;
    std::vector<Mask> ms;
    if (!collect_masks(os, ms)) return nullptr;
    xf::ValueSet* vs = self->vs;
    std::vector<Slot> st;
    for (const Mask& m : ms) {
        Slot s = vs->slot_of(m);
        if (s < 0) {
            // outside the documented precondition (stuck = unlevelled members of U): Python
            // raises KeyError at tri[s] when it reaches s, or answers if it never does
            PyObject* k = from_mask(m);
            PyErr_SetObject(PyExc_KeyError, k);
            Py_XDECREF(k);
            return nullptr;
        }
        st.push_back(s);
    }
    XF_TRY
    return PyBool_FromLong(vs->unlocks(w, st));
    XF_CATCH
}

PyObject* vs_strands(VSObject* self, PyObject* args, PyObject* kwds) {
    VS_READY(self);
    static const char* kwlist[] = {"v", "among", nullptr};
    PyObject *ov, *oa = Py_None;
    if (!PyArg_ParseTupleAndKeywords(args, kwds, "O|O", const_cast<char**>(kwlist), &ov, &oa)) return nullptr;
    xf::ValueSet* vs = self->vs;
    Mask v;
    int r = to_mask(ov, v);
    Slot s = r == 1 ? vs->slot_of(v) : -1;
    if (s < 0) {
        if (PyErr_Occurred()) PyErr_Clear();
        PyErr_SetObject(PyExc_KeyError, ov);
        return nullptr;
    }
    XF_TRY
    if (oa == Py_None) return PyBool_FromLong(vs->strands(s, 0, nullptr));
    if (oa == self->tset) return PyBool_FromLong(vs->strands(s, 1, nullptr));
    std::vector<Mask> ms;
    if (!collect_masks(oa, ms)) return nullptr;
    std::vector<Slot> am;
    for (const Mask& m : ms) {
        Slot x = vs->slot_of(m);
        if (x >= 0) am.push_back(x);
    }
    return PyBool_FromLong(vs->strands(s, 2, &am));
    XF_CATCH
}

PyObject* vs_extract(VSObject* self, PyObject* args, PyObject* kwds) {
    VS_READY(self);
    static const char* kwlist[] = {"cost", "rng", "noise", nullptr};
    PyObject *oc, *orng, *onoise = nullptr;
    if (!PyArg_ParseTupleAndKeywords(args, kwds, "OO|O", const_cast<char**>(kwlist), &oc, &orng, &onoise)) return nullptr;
    double noise = 0.0;
    if (onoise != nullptr) {
        noise = PyFloat_AsDouble(onoise);
        if (noise == -1.0 && PyErr_Occurred()) return nullptr;
    }
    xf::ValueSet* vs = self->vs;
    if (!vs->ok()) Py_RETURN_NONE;  // a stuck target: Python returns before any RNG draw
    // cost.get(v, 1) for the values of U
    std::vector<double> cost(vs->slot_capacity(), 1.0);
    if (PyDict_Check(oc)) {
        PyObject *k, *v;
        Py_ssize_t pos = 0;
        while (PyDict_Next(oc, &pos, &k, &v)) {
            Mask m;
            if (to_mask(k, m) != 1) {
                PyErr_Clear();
                continue;
            }
            Slot s = vs->slot_of(m);
            if (s < 0) continue;
            double c = PyFloat_AsDouble(v);
            if (c == -1.0 && PyErr_Occurred()) return nullptr;
            cost[static_cast<size_t>(s)] = c;
        }
    } else if (oc != Py_None) {
        PyObject* get = PyObject_GetAttrString(oc, "get");
        if (get == nullptr) return nullptr;
        PyObject* one = PyLong_FromLong(1);
        for (Slot s : vs->alive_slots()) {
            PyObject* k = slot_int(self, s);
            PyObject* v = PyObject_CallFunctionObjArgs(get, k, one, nullptr);
            Py_DECREF(k);
            if (v == nullptr) {
                Py_DECREF(get);
                Py_DECREF(one);
                return nullptr;
            }
            cost[static_cast<size_t>(s)] = PyFloat_AsDouble(v);
            Py_DECREF(v);
        }
        Py_DECREF(get);
        Py_DECREF(one);
        if (PyErr_Occurred()) return nullptr;
    }
    PyRandom rng;
    PyObject* old = get_rng(orng, rng);
    if (old == nullptr) return nullptr;
    std::vector<Slot> out;
    bool okk;
    try {
        okk = vs->extract([&](Slot s) { return cost[static_cast<size_t>(s)]; }, rng, noise, out);
    } catch (const std::exception& e) {
        Py_DECREF(old);
        PyErr_SetString(PyExc_RuntimeError, e.what());
        return nullptr;
    }
    bool done = set_rng(orng, rng, old);
    Py_DECREF(old);
    if (!done) return nullptr;
    if (!okk) Py_RETURN_NONE;
    std::vector<Mask> ms;
    for (Slot s : out) ms.push_back(vs->mask(s));
    return set_of_masks(ms);
}

PyObject* vs_peel(VSObject* self, PyObject* args, PyObject* kwds) {
    VS_READY(self);
    static const char* kwlist[] = {"rng", "budget", nullptr};
    PyObject *orng, *ob = Py_None;
    if (!PyArg_ParseTupleAndKeywords(args, kwds, "O|O", const_cast<char**>(kwlist), &orng, &ob)) return nullptr;
    Budget b;
    StopCtx stop{nullptr, false};
    if (ob != Py_None && !get_budget(ob, b, stop)) return nullptr;
    PyRandom rng;
    PyObject* old = get_rng(orng, rng);
    if (old == nullptr) return nullptr;
    int64_t removed;
    try {
        removed = self->vs->peel(rng, ob == Py_None ? nullptr : &b);
    } catch (const std::exception& e) {
        Py_DECREF(old);
        PyErr_SetString(PyExc_RuntimeError, e.what());
        return nullptr;
    }
    bool done = set_rng(orng, rng, old);
    Py_DECREF(old);
    if (!done) return nullptr;
    if (ob != Py_None && !put_budget(ob, b)) return nullptr;
    if (stop.failed) return nullptr;
    return PyLong_FromLongLong(removed);
}

PyObject* vs_check(VSObject* self, PyObject*) {
    VS_READY(self);
    XF_TRY
    std::string msg = self->vs->check();
    if (!msg.empty()) {
        PyErr_SetString(PyExc_AssertionError, msg.c_str());
        return nullptr;
    }
    Py_RETURN_TRUE;
    XF_CATCH
}

PyObject* vs_enable_pairsums(VSObject* self, PyObject*) {
    VS_READY(self);
    XF_TRY
    self->vs->enable_pairsums();
    Py_RETURN_NONE;
    XF_CATCH
}
PyObject* vs_disable_pairsums(VSObject* self, PyObject*) {
    VS_READY(self);
    XF_TRY
    self->vs->disable_pairsums();
    Py_RETURN_NONE;
    XF_CATCH
}
PyObject* vs_p2_sync(VSObject* self, PyObject*) {
    VS_READY(self);
    XF_TRY
    self->vs->p2_sync();
    Py_RETURN_NONE;
    XF_CATCH
}
PyObject* vs_p2_memory(VSObject* self, PyObject*) {
    VS_READY(self);
    return PyLong_FromSize_t(self->vs->p2_memory_bytes());
}

PyObject* vs_restrict_level1(VSObject* self, PyObject* allowed) {
    VS_READY(self);
    XF_TRY
    if (allowed == Py_None) {
        self->vs->restrict_level1(nullptr);
        Py_DECREF(self->l1allow);
        Py_INCREF(Py_None);
        self->l1allow = Py_None;
        Py_RETURN_NONE;
    }
    PyObject* fs = PyFrozenSet_New(allowed);
    if (fs == nullptr) return nullptr;
    std::vector<Mask> ms;
    if (!collect_masks(fs, ms)) {
        Py_DECREF(fs);
        return nullptr;
    }
    std::vector<Mask> bad = self->vs->restrict_level1(&ms);
    if (!bad.empty()) {
        Py_DECREF(fs);
        PyObject* l = list_of_masks(bad);
        if (l == nullptr) return nullptr;
        PyErr_Format(PyExc_ValueError, "level-1 values outside the allowed set: %R", l);
        Py_DECREF(l);
        return nullptr;
    }
    Py_DECREF(self->l1allow);
    self->l1allow = fs;
    Py_RETURN_NONE;
    XF_CATCH
}

// ---- native moves
PyObject* vs_propose(VSObject* self, PyObject* args, PyObject* kwds);

PyMethodDef vs_methods[] = {
    {"add", reinterpret_cast<PyCFunction>(vs_add), METH_VARARGS | METH_KEYWORDS, "add(w, partners=None) -> bool"},
    {"remove", reinterpret_cast<PyCFunction>(vs_remove), METH_O, "remove(values) -> Undo"},
    {"restore", reinterpret_cast<PyCFunction>(vs_restore), METH_O, "restore(undo)"},
    {"retain", reinterpret_cast<PyCFunction>(vs_retain), METH_O, "retain(keep) -> Undo"},
    {"trim", reinterpret_cast<PyCFunction>(vs_trim), METH_NOARGS, "trim()"},
    {"apply_changes", reinterpret_cast<PyCFunction>(vs_apply_changes), METH_VARARGS,
     "apply_changes(added, removed): remove then add (bridge)"},
    {"journal", reinterpret_cast<PyCFunction>(vs_journal), METH_NOARGS, "journal() -> Journal"},
    {"commit", reinterpret_cast<PyCFunction>(vs_commit), METH_O, "commit(journal)"},
    {"rollback", reinterpret_cast<PyCFunction>(vs_rollback), METH_O, "rollback(journal)"},
    {"ok", reinterpret_cast<PyCFunction>(vs_ok), METH_NOARGS, "every target realized"},
    {"depth", reinterpret_cast<PyCFunction>(vs_depth), METH_NOARGS, "max target level or None"},
    {"count", reinterpret_cast<PyCFunction>(vs_count), METH_NOARGS, "realized non-input values"},
    {"size", reinterpret_cast<PyCFunction>(vs_size), METH_NOARGS, "live gate count"},
    {"values", reinterpret_cast<PyCFunction>(vs_values), METH_NOARGS, "non-input values ascending"},
    {"key", reinterpret_cast<PyCFunction>(vs_key), METH_NOARGS, "frozenset of non-input values"},
    {"live", reinterpret_cast<PyCFunction>(vs_live), METH_NOARGS, "live values (set)"},
    {"digest", reinterpret_cast<PyCFunction>(vs_digest), METH_NOARGS,
     "order-free 64-bit digest of U (equal value sets, equal digests)"},
    {"gates", reinterpret_cast<PyCFunction>(vs_gates), METH_NOARGS, "(gates, outputs)"},
    {"repair_candidates", reinterpret_cast<PyCFunction>(vs_repair_candidates), METH_VARARGS | METH_KEYWORDS,
     "repair_candidates(stuck, forbid=()) -> sorted list"},
    {"valid_repairs", reinterpret_cast<PyCFunction>(vs_valid_repairs), METH_VARARGS | METH_KEYWORDS,
     "valid_repairs(stuck, forbid=(), partners=None) -> sorted list"},
    {"unlocks", reinterpret_cast<PyCFunction>(vs_unlocks), METH_VARARGS, "unlocks(w, stuck) -> bool"},
    {"strands", reinterpret_cast<PyCFunction>(vs_strands), METH_VARARGS | METH_KEYWORDS,
     "strands(v, among=None) -> bool"},
    {"extract", reinterpret_cast<PyCFunction>(vs_extract), METH_VARARGS | METH_KEYWORDS,
     "extract(cost, rng, noise=0.0) -> set or None"},
    {"peel", reinterpret_cast<PyCFunction>(vs_peel), METH_VARARGS | METH_KEYWORDS, "peel(rng, budget=None) -> int"},
    {"check", reinterpret_cast<PyCFunction>(vs_check), METH_NOARGS, "recompute every invariant (AssertionError)"},
    {"enable_pairsums", reinterpret_cast<PyCFunction>(vs_enable_pairsums), METH_NOARGS, "build the pair-sum index"},
    {"disable_pairsums", reinterpret_cast<PyCFunction>(vs_disable_pairsums), METH_NOARGS, "drop the pair-sum index"},
    {"p2_sync", reinterpret_cast<PyCFunction>(vs_p2_sync), METH_NOARGS, "fold pending index changes in"},
    {"p2_memory", reinterpret_cast<PyCFunction>(vs_p2_memory), METH_NOARGS, "bytes held by the pair index"},
    {"restrict_level1", reinterpret_cast<PyCFunction>(vs_restrict_level1), METH_O,
     "restrict_level1(allowed or None)"},
    {"level_dict", reinterpret_cast<PyCFunction>(vs_level_dict), METH_NOARGS, "{v: level} snapshot"},
    {"par_dict", reinterpret_cast<PyCFunction>(vs_par_dict), METH_NOARGS, "{v: witness operand} snapshot"},
    {"kids_dict", reinterpret_cast<PyCFunction>(vs_kids_dict), METH_NOARGS, "{v: set of witness children} snapshot"},
    {"tri_dict", reinterpret_cast<PyCFunction>(vs_tri_dict), METH_NOARGS, "{v: set of triple partners} snapshot"},
    {"propose", reinterpret_cast<PyCFunction>(vs_propose), METH_VARARGS | METH_KEYWORDS,
     "propose(handle, seed_or_rng, budget, phase='plateau', best_key=()) -> (journal, trace, work, "
     "deterministic) or None"},
    {nullptr, nullptr, 0, nullptr}};

PyGetSetDef vs_getset[] = {
    {"n", reinterpret_cast<getter>(vs_get_n), nullptr, "number of inputs", nullptr},
    {"inputs", reinterpret_cast<getter>(vs_get_inputs), nullptr, "tuple of input masks", nullptr},
    {"iset", reinterpret_cast<getter>(vs_get_iset), nullptr, "frozenset of input masks", nullptr},
    {"rows", reinterpret_cast<getter>(vs_get_rows), nullptr, "target rows in output order", nullptr},
    {"targets", reinterpret_cast<getter>(vs_get_targets), nullptr, "distinct nonzero rows", nullptr},
    {"tset", reinterpret_cast<getter>(vs_get_tset), nullptr, "frozenset of targets", nullptr},
    {"cap", reinterpret_cast<getter>(vs_get_cap), nullptr, "depth cap or None", nullptr},
    {"l1allow", reinterpret_cast<getter>(vs_get_l1allow), nullptr, "level-1 restriction or None", nullptr},
    {"pairsums", reinterpret_cast<getter>(vs_get_pairsums), nullptr, "pair-sum index on", nullptr},
    {"level", reinterpret_cast<getter>(vs_get_level), nullptr, "snapshot dict (slow; tests)", nullptr},
    {"par", reinterpret_cast<getter>(vs_get_par), nullptr, "snapshot dict (slow; tests)", nullptr},
    {"kids", reinterpret_cast<getter>(vs_get_kids), nullptr, "snapshot dict (slow; tests)", nullptr},
    {"tri", reinterpret_cast<getter>(vs_get_tri), nullptr, "snapshot dict (slow; tests)", nullptr},
    {nullptr, nullptr, nullptr, nullptr, nullptr}};

// ---------------------------------------------------------------------------- MoveHandle
void mh_dealloc(MoveHandleObject* h) {
    delete h->move;
    Py_XDECREF(h->name);
    PyObject_Free(h);
}

PyObject* mh_memory(MoveHandleObject* h, PyObject*) {
    XF_TRY
    return value_to_py(h->move->memory());
    XF_CATCH
}

PyObject* mh_load_memory(MoveHandleObject* h, PyObject* arg) {
    Value v;
    if (!py_to_value(arg == Py_None ? Py_None : arg, v)) return nullptr;
    if (v.is_none()) v = Value::dict();
    XF_TRY
    h->move->load_memory(v);
    Py_RETURN_NONE;
    XF_CATCH
}

PyMethodDef mh_methods[] = {
    {"memory", reinterpret_cast<PyCFunction>(mh_memory), METH_NOARGS, "the move memory (Python move.state())"},
    {"load_memory", reinterpret_cast<PyCFunction>(mh_load_memory), METH_O, "load move memory (load_state)"},
    {nullptr, nullptr, 0, nullptr}};

PyMemberDef mh_members[] = {{"name", T_OBJECT_EX, offsetof(MoveHandleObject, name), READONLY, "move name"},
                            {nullptr, 0, 0, 0, nullptr}};

PyObject* vs_propose(VSObject* self, PyObject* args, PyObject* kwds) {
    VS_READY(self);
    static const char* kwlist[] = {"handle", "rng", "budget", "phase", "best_key", nullptr};
    PyObject *oh, *orng, *ob, *ophase = nullptr, *okey = Py_None;
    if (!PyArg_ParseTupleAndKeywords(args, kwds, "OOO|OO", const_cast<char**>(kwlist), &oh, &orng, &ob, &ophase,
                                     &okey))
        return nullptr;
    if (!PyObject_TypeCheck(oh, &MoveHandleType)) {
        PyErr_SetString(PyExc_TypeError, "propose() needs a MoveHandle from configure()");
        return nullptr;
    }
    MoveHandleObject* h = reinterpret_cast<MoveHandleObject*>(oh);
    MoveContextN ctx;
    if (ophase != nullptr && ophase != Py_None) {
        const char* s = PyUnicode_AsUTF8(ophase);
        if (s == nullptr) return nullptr;
        ctx.phase = s;
    } else {
        ctx.phase = "plateau";
    }
    if (okey != Py_None) {
        if (!py_to_value(okey, ctx.best_key)) return nullptr;
    } else {
        ctx.best_key = Value::list();
    }
    Budget b;
    StopCtx stop{nullptr, false};
    if (!get_budget(ob, b, stop)) return nullptr;
    PyRandom rng;
    PyObject* old = nullptr;
    if (PyLong_Check(orng)) {
        unsigned long long seed = PyLong_AsUnsignedLongLong(orng);
        if (seed == static_cast<unsigned long long>(-1) && PyErr_Occurred()) return nullptr;
        rng.seed_u64(seed);
    } else {
        old = get_rng(orng, rng);
        if (old == nullptr) return nullptr;
    }
    xf::ValueSet* vs = self->vs;
    size_t depth0 = vs->journal_depth();
    MoveResult res;
    try {
        res = h->move->propose(*vs, rng, b, ctx);
    } catch (const std::exception& e) {
        Py_XDECREF(old);
        // undo whatever the move left open (rolling back the outermost one closes the rest)
        if (vs->journal_depth() > depth0) {
            try {
                vs->rollback(vs->journal_at(depth0));
            } catch (...) {
            }
        }
        PyErr_Format(PyExc_RuntimeError, "native move %S failed: %s", h->name, e.what());
        return nullptr;
    }
    if (old != nullptr) {
        bool done = set_rng(orng, rng, old);
        Py_DECREF(old);
        if (!done) return nullptr;
    }
    if (!put_budget(ob, b)) return nullptr;
    if (stop.failed) return nullptr;
    if (res.none) {
        if (vs->journal_depth() != depth0) {
            PyErr_Format(PyExc_RuntimeError, "native move %S returned None with a journal left open", h->name);
            return nullptr;
        }
        Py_RETURN_NONE;
    }
    PyObject* jo;
    if (res.has_journal) {
        if (!vs->journal_open(res.journal)) {
            PyErr_Format(PyExc_RuntimeError, "native move %S returned a closed journal", h->name);
            return nullptr;
        }
        jo = journal_new(self, res.journal);
        if (jo == nullptr) return nullptr;
    } else {
        if (vs->journal_depth() != depth0) {
            PyErr_Format(PyExc_RuntimeError, "native move %S left a journal open without returning it", h->name);
            return nullptr;
        }
        Py_INCREF(Py_None);
        jo = Py_None;
    }
    PyObject* tr = value_to_py(res.trace);
    if (tr == nullptr) {
        Py_DECREF(jo);
        return nullptr;
    }
    PyObject* out = Py_BuildValue("(NNLO)", jo, tr, static_cast<long long>(res.work), res.deterministic ? Py_True : Py_False);
    return out;
}

// ---------------------------------------------------------------------------- module functions
PyObject* mod_configure(PyObject*, PyObject* args) {
    const char* name;
    PyObject* params;
    if (!PyArg_ParseTuple(args, "sO", &name, &params)) return nullptr;
    const MoveRegistration* reg = nullptr;
    for (size_t i = 0; i < kMoveTableSize; ++i)
        if (std::strcmp(kMoveTable[i].name, name) == 0) reg = &kMoveTable[i];
    if (reg == nullptr) {
        PyErr_Format(PyExc_KeyError, "no native move named %s", name);
        return nullptr;
    }
    Value v;
    if (!py_to_value(params, v)) return nullptr;
    if (v.is_none()) v = Value::dict();
    MoveHandleObject* h = PyObject_New(MoveHandleObject, &MoveHandleType);
    if (h == nullptr) return nullptr;
    h->move = nullptr;
    h->name = PyUnicode_FromString(name);
    try {
        h->move = reg->make(Params(v)).release();
    } catch (const std::exception& e) {
        Py_DECREF(h);
        PyErr_Format(PyExc_ValueError, "configuring native move %s: %s", name, e.what());
        return nullptr;
    }
    return reinterpret_cast<PyObject*>(h);
}

PyObject* mod_move_names(PyObject*, PyObject*) {
    PyObject* l = PyList_New(0);
    for (size_t i = 0; i < kMoveTableSize; ++i) {
        PyObject* s = PyUnicode_FromString(kMoveTable[i].name);
        PyList_Append(l, s);
        Py_DECREF(s);
    }
    return l;
}

PyObject* mod_has_move(PyObject*, PyObject* arg) {
    const char* name = PyUnicode_AsUTF8(arg);
    if (name == nullptr) return nullptr;
    for (size_t i = 0; i < kMoveTableSize; ++i)
        if (std::strcmp(kMoveTable[i].name, name) == 0) Py_RETURN_TRUE;
    Py_RETURN_FALSE;
}

PyMethodDef mod_methods[] = {
    {"configure", mod_configure, METH_VARARGS, "configure(name, params) -> MoveHandle"},
    {"move_names", mod_move_names, METH_NOARGS, "names of the native move bodies"},
    {"has_move", mod_has_move, METH_O, "has_move(name) -> bool"},
    {"depth3_compile", xf::depth3_compile, METH_O, "depth3_compile(split_info) -> capsule"},
    {"depth3_scan", xf::depth3_scan, METH_VARARGS,
     "depth3_scan(capsule, row, pairs, big) -> (first, skipped, ties)"},
    {nullptr, nullptr, 0, nullptr}};

PyModuleDef moddef = {PyModuleDef_HEAD_INIT, XF_MODNAME_STR, "XORFlux native value-set kernel", -1, mod_methods,
                      nullptr, nullptr, nullptr, nullptr};

}  // namespace

PyMODINIT_FUNC XF_CAT(PyInit_, XF_MODNAME)(void) {
    VSType.tp_name = XF_MODNAME_STR ".ValueSet";
    VSType.tp_basicsize = sizeof(VSObject);
    VSType.tp_flags = Py_TPFLAGS_DEFAULT | Py_TPFLAGS_BASETYPE;
    VSType.tp_doc = "Native ValueSet(n, targets, values=(), cap=None, pairsums=False)";
    VSType.tp_new = vs_new;
    VSType.tp_init = reinterpret_cast<initproc>(vs_init);
    VSType.tp_dealloc = reinterpret_cast<destructor>(vs_dealloc);
    VSType.tp_methods = vs_methods;
    VSType.tp_getset = vs_getset;

    JournalType.tp_name = XF_MODNAME_STR ".Journal";
    JournalType.tp_basicsize = sizeof(JournalObject);
    JournalType.tp_flags = Py_TPFLAGS_DEFAULT;
    JournalType.tp_dealloc = reinterpret_cast<destructor>(journal_dealloc);
    JournalType.tp_methods = journal_methods;
    JournalType.tp_getset = journal_getset;

    UndoType.tp_name = XF_MODNAME_STR ".Undo";
    UndoType.tp_basicsize = sizeof(UndoObject);
    UndoType.tp_flags = Py_TPFLAGS_DEFAULT;
    UndoType.tp_dealloc = reinterpret_cast<destructor>(undo_dealloc);
    UndoType.tp_members = undo_members;

    MoveHandleType.tp_name = XF_MODNAME_STR ".MoveHandle";
    MoveHandleType.tp_basicsize = sizeof(MoveHandleObject);
    MoveHandleType.tp_flags = Py_TPFLAGS_DEFAULT;
    MoveHandleType.tp_dealloc = reinterpret_cast<destructor>(mh_dealloc);
    MoveHandleType.tp_methods = mh_methods;
    MoveHandleType.tp_members = mh_members;

    probe_random();
    if (PyType_Ready(&VSType) < 0 || PyType_Ready(&JournalType) < 0 || PyType_Ready(&UndoType) < 0 ||
        PyType_Ready(&MoveHandleType) < 0)
        return nullptr;
    PyObject* m = PyModule_Create(&moddef);
    if (m == nullptr) return nullptr;
    Py_INCREF(&VSType);
    PyModule_AddObject(m, "ValueSet", reinterpret_cast<PyObject*>(&VSType));
    Py_INCREF(&JournalType);
    PyModule_AddObject(m, "Journal", reinterpret_cast<PyObject*>(&JournalType));
    Py_INCREF(&UndoType);
    PyModule_AddObject(m, "Undo", reinterpret_cast<PyObject*>(&UndoType));
    Py_INCREF(&MoveHandleType);
    PyModule_AddObject(m, "MoveHandle", reinterpret_cast<PyObject*>(&MoveHandleType));
    PyModule_AddIntConstant(m, "WORDS", kWords);
    PyModule_AddIntConstant(m, "MAX_BITS", kMaxBits);
    PyModule_AddStringConstant(m, "SOURCE_HASH", XF_SOURCE_HASH);
    PyModule_AddIntConstant(m, "FAST_RNG", g_raw_random ? 1 : 0);
    (void)xf_source_hash_marker;
    return m;
}
