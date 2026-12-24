module

public import Mathlib.Data.Finset.Card

@[expose] public section

namespace EFLF3.WeakCut

/-- Audited r=1 blocks. Like `R2Band`, one constructor supplies one local
    proof slot. The index is independent of the experimental r=1 matrix. -/
inductive R1Band where
  | h7k0 | h7k1
  deriving DecidableEq, Repr

def R1Band.all : List R1Band := [.h7k0, .h7k1]

structure R1Parameters where
  h : ℕ
  k : ℕ
  pureSum : ℕ
  allocations : List (ℕ × ℕ)
  emptyRows : ℕ
  rowProfiles : List (List ℕ)
  deriving Repr

def R1Band.parameters : R1Band → R1Parameters
  | .h7k0 => ⟨7, 0, 5, [(0,5),(1,4),(2,3),(3,2),(4,1),(5,0)], 0, [[1,1,1,1,1,1,1]]⟩
  | .h7k1 => ⟨7, 1, 5, [(0,5),(1,4),(2,3),(3,2),(4,1),(5,0)], 1, [[2,1,1,1,1,1,0]]⟩

end EFLF3.WeakCut
