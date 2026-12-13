// moves_registry.cpp -- the table of native move bodies (one line per move).
//
// The name is the Python move's registry name: on the native backend the engine runs this body
// instead of the Python propose() for that move (core/native_state.py).  Moves not listed run
// through the bridge (the Python move on a Python ValueSet rebuilt from the native state).
#include "moves.hpp"

namespace xf {

std::unique_ptr<NativeMove> make_example_drop(const Params& p);  // moves_example.cpp
std::unique_ptr<NativeMove> make_walk_remove1(const Params& p);  // moves_walk.cpp
std::unique_ptr<NativeMove> make_walk_expand(const Params& p);   // moves_walk.cpp
std::unique_ptr<NativeMove> make_lns_rebuild(const Params& p);   // moves_lns.cpp
std::unique_ptr<NativeMove> make_depth_repair(const Params& p);  // moves_depth.cpp
std::unique_ptr<NativeMove> make_depth_repair_to(const Params& p);  // moves_depth.cpp
std::unique_ptr<NativeMove> make_test_reconstruct(const Params& p);  // rebuild.cpp (test hook)
std::unique_ptr<NativeMove> make_test_greedy(const Params& p);       // rebuild.cpp (test hook)

const MoveRegistration kMoveTable[] = {
    {"native.example_drop", &make_example_drop},
    {"walk.remove1", &make_walk_remove1},
    {"walk.expand", &make_walk_expand},
    {"lns.rebuild", &make_lns_rebuild},
    {"depth.repair", &make_depth_repair},
    {"depth.repair.repair_to", &make_depth_repair_to},
    {"native.rebuild.reconstruct", &make_test_reconstruct},
    {"native.rebuild.greedy", &make_test_greedy},
};

const size_t kMoveTableSize = sizeof(kMoveTable) / sizeof(kMoveTable[0]);

}  // namespace xf
