module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace EFLF3.WeakCut

/-- The labelled ground set. It includes points in no triple. -/
abbrev Point := Fin 15

/-- A triple is represented by its point set; the Pack requires cardinality three. -/
abbrev Triple := Finset Point

/-- A 13-edge, 3-uniform linear hypergraph. Indexing by a finset rules out
    repeated triples. Distinct triples share at most one point. -/
structure Pack where
  triples : Finset Triple
  card_triples : triples.card = 13
  card_each : ∀ e : triples, e.val.card = 3
  linear : ∀ e f : triples, e ≠ f → (e.val ∩ f.val).card ≤ 1

/-- `A` is the seven-point side. `W` is its eight-point complement. -/
structure Cut where
  A : Finset Point
  card_A : A.card = 7

/-- The eight-point side of the cut, complementary to A. -/
def Cut.W (c : Cut) : Finset Point := Finset.univ \ c.A

/-- An AAW triple has exactly two points in A, and one point in W. -/
def Cut.IsAAW (c : Cut) (e : Triple) : Prop :=
  (e ∩ c.A).card = 2 ∧ (e ∩ c.W).card = 1

instance (c : Cut) (e : Triple) : Decidable (c.IsAAW e) :=
  inferInstanceAs (Decidable ((e ∩ c.A).card = 2 ∧ (e ∩ c.W).card = 1))

/-- The subfamily of triples that have exactly two points in A. -/
def Pack.aaw (P : Pack) (c : Cut) : Finset Triple :=
  P.triples.filter c.IsAAW

/-- The number of such triples. -/
def Pack.aawCount (P : Pack) (c : Cut) : ℕ := (P.aaw c).card

/-- Number of AAW triples for this pack and cut. -/
abbrev Pack.r (P : Pack) (c : Cut) := P.aawCount c

/-- Given a cut with no AAW triples, there exists a cut with one or two.
    No restriction on the distance between the two cuts is asserted. -/
theorem Pack.zeroToPositive_independentB0 (P : Pack) (c : Cut) (hr : P.r c = 0) :
    ∃ d : Cut, P.r d = 1 ∨ P.r d = 2 := by
  sorry

end EFLF3.WeakCut
