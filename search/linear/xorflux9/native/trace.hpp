// trace.hpp -- a small JSON-like value for move traces, parameters and move memory.
//
// Kinds: None, Bool, Int (int64), MaskInt (a Mask shown to Python as an int of any width),
// Double, Str, List, Dict.  Dict preserves insertion order and assignment to an existing key
// keeps its position, exactly like a Python dict, so a native move that builds its trace in the
// same order as the Python move produces the same key order.  module.cpp converts Value <-> Python
// objects (List <-> list, Dict <-> dict with str keys; tuples become lists on the way in).
//
//   Value t = Value::dict();
//   t["components"] = Value::list({Value::str("remove1")});
//   t["components"].append(Value::str("trim"));      // trace["components"] += ["trim"]
//   t["size_before"] = int64_t(91);
//   t["victims"] = Value::list({Value::mask(v)});
//   if (const Value* r = t.find("reason")) ...         // trace.get("reason")
#pragma once

#include <cstdint>
#include <initializer_list>
#include <memory>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include "mask.hpp"

namespace xf {

class Value {
public:
    enum Kind : uint8_t { None, Bool, Int, MaskInt, Double, Str, List, Dict };

    Value() : kind_(None) {}
    Value(bool b) : kind_(Bool) { u_.b = b; }
    Value(int i) : kind_(Int) { u_.i = i; }
    Value(int64_t i) : kind_(Int) { u_.i = i; }
    Value(long long i) : kind_(Int) { u_.i = static_cast<int64_t>(i); }
    Value(double d) : kind_(Double) { u_.d = d; }
    Value(const char* s) : kind_(Str), s_(s) {}
    Value(std::string s) : kind_(Str), s_(std::move(s)) {}
    Value(const Mask& m) : kind_(MaskInt), m_(m) {}

    static Value none() { return Value(); }
    static Value str(std::string s) { return Value(std::move(s)); }
    static Value mask(const Mask& m) { return Value(m); }
    static Value list() {
        Value v;
        v.kind_ = List;
        return v;
    }
    static Value list(std::initializer_list<Value> items) {
        Value v = list();
        v.items_.assign(items.begin(), items.end());
        return v;
    }
    static Value dict() {
        Value v;
        v.kind_ = Dict;
        return v;
    }

    Kind kind() const { return kind_; }
    bool is_none() const { return kind_ == None; }

    // ---- scalars (throw std::invalid_argument on a kind mismatch)
    bool as_bool() const {
        if (kind_ == Bool) return u_.b;
        if (kind_ == Int) return u_.i != 0;
        throw std::invalid_argument("Value: not a bool");
    }
    int64_t as_int() const {
        if (kind_ == Int) return u_.i;
        if (kind_ == Bool) return u_.b ? 1 : 0;
        if (kind_ == MaskInt && m_.bit_length() < 63) return static_cast<int64_t>(m_.w[0]);
        throw std::invalid_argument("Value: not an int");
    }
    double as_double() const {
        if (kind_ == Double) return u_.d;
        if (kind_ == Int) return static_cast<double>(u_.i);
        if (kind_ == Bool) return u_.b ? 1.0 : 0.0;
        throw std::invalid_argument("Value: not a number");
    }
    Mask as_mask() const {
        if (kind_ == MaskInt) return m_;
        if (kind_ == Int && u_.i >= 0) return Mask::from_u64(static_cast<uint64_t>(u_.i));
        throw std::invalid_argument("Value: not a mask");
    }
    const std::string& as_str() const {
        if (kind_ != Str) throw std::invalid_argument("Value: not a str");
        return s_;
    }

    // ---- list
    std::vector<Value>& items() {
        if (kind_ != List) throw std::invalid_argument("Value: not a list");
        return items_;
    }
    const std::vector<Value>& items() const {
        if (kind_ != List) throw std::invalid_argument("Value: not a list");
        return items_;
    }
    Value& append(Value v) {
        items().push_back(std::move(v));
        return items_.back();
    }
    // list += other list (Python ``l += [...]``)
    void extend(const Value& other) {
        const auto& o = other.items();
        items().insert(items_.end(), o.begin(), o.end());
    }
    size_t size() const { return kind_ == List ? items_.size() : kind_ == Dict ? keys_.size() : 0; }

    // ---- dict (insertion ordered)
    const std::vector<std::string>& keys() const {
        if (kind_ != Dict) throw std::invalid_argument("Value: not a dict");
        return keys_;
    }
    const std::vector<Value>& values() const {
        if (kind_ != Dict) throw std::invalid_argument("Value: not a dict");
        return items_;
    }
    // d[key] (inserted as None at the end when missing, like an assignment target).
    Value& operator[](const std::string& key) {
        if (kind_ != Dict) throw std::invalid_argument("Value: not a dict");
        for (size_t i = 0; i < keys_.size(); ++i)
            if (keys_[i] == key) return items_[i];
        keys_.push_back(key);
        items_.emplace_back();
        return items_.back();
    }
    const Value* find(const std::string& key) const {
        if (kind_ != Dict) return nullptr;
        for (size_t i = 0; i < keys_.size(); ++i)
            if (keys_[i] == key) return &items_[i];
        return nullptr;
    }
    Value* find(const std::string& key) {
        if (kind_ != Dict) return nullptr;
        for (size_t i = 0; i < keys_.size(); ++i)
            if (keys_[i] == key) return &items_[i];
        return nullptr;
    }
    bool contains(const std::string& key) const { return find(key) != nullptr; }
    // d.update(other): existing keys keep their position.
    void update(const Value& other) {
        const auto& ks = other.keys();
        for (size_t i = 0; i < ks.size(); ++i) (*this)[ks[i]] = other.items_[i];
    }
    // del d[key]; returns false when absent.
    bool erase(const std::string& key) {
        if (kind_ != Dict) return false;
        for (size_t i = 0; i < keys_.size(); ++i)
            if (keys_[i] == key) {
                keys_.erase(keys_.begin() + static_cast<long>(i));
                items_.erase(items_.begin() + static_cast<long>(i));
                return true;
            }
        return false;
    }

private:
    Kind kind_;
    union {
        bool b;
        int64_t i;
        double d;
    } u_{};
    Mask m_{};
    std::string s_;
    std::vector<Value> items_;       // List items or Dict values
    std::vector<std::string> keys_;  // Dict keys
};

}  // namespace xf
