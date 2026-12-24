module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace EFLF3.WeakCut

/-- The labelled ground set. It includes points in no triple. -/
abbrev Point := Fin 15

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

def Cut.W (c : Cut) : Finset Point := Finset.univ \ c.A

/-- An AAW triple has exactly two points in A, and one point in W. -/
def Cut.IsAAW (c : Cut) (e : Triple) : Prop :=
  (e ∩ c.A).card = 2 ∧ (e ∩ c.W).card = 1

instance (c : Cut) (e : Triple) : Decidable (c.IsAAW e) :=
  inferInstanceAs (Decidable ((e ∩ c.A).card = 2 ∧ (e ∩ c.W).card = 1))

def Pack.aaw (P : Pack) (c : Cut) : Finset Triple :=
  P.triples.filter c.IsAAW

def Pack.aawCount (P : Pack) (c : Cut) : ℕ := (P.aaw c).card

def Pack.support (P : Pack) : Finset Point := P.triples.biUnion id

def Pack.isolated (P : Pack) : Finset Point := Finset.univ \ P.support

def Pack.z (P : Pack) : ℕ := P.isolated.card

def Pack.degree (P : Pack) (x : Point) : ℕ := (P.triples.filter (x ∈ ·)).card

def Pack.d (P : Pack) : ℕ := Finset.univ.sup P.degree

/-- The weak universal cut statement only. Naming the proposition supplies
    no proof, and asserts nothing about signed profiles or line colourings. -/
def WeakUniversalStatement : Prop := ∀ P : Pack, ∃ c : Cut, P.aawCount c ≤ 2

end EFLF3.WeakCut
