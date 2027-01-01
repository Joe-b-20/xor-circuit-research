import ForestCertificate

namespace MC.Cut.Strip.Fold.Triad.Exterior.Palette
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports

/-- T records the current multiset of path signatures.
U records signatures that have already appeared. -/
inductive Reach : List Nib → List Nib → Prop where
  | start : Reach [1,1,2,2,4,4,8,8] [0,1,2,4,8]
  | perm {T U V} : Reach T U → T.Perm V → Reach V U
  | merge {a b : Nib} {T U} : Reach (a::b::T) U → Reach ((a ^^^ b)::T) ((a ^^^ b)::U)
  | drop {T U} : Reach (0::T) U → Reach T U
  | weaken {T U V} : Reach T U → V ⊆ U → Reach T V

end MC.Cut.Strip.Fold.Triad.Exterior.Palette
