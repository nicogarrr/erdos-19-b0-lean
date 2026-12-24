module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace EFLF3

/-- The point set has exactly fifteen points, with arbitrary labels. -/
abbrev Point := Fin 15

/-- A line is identified by its point set, with no repeated points. -/
abbrev Line := Finset Point

/-- A linear space: every line has at least two points, and every pair of
    distinct points lies on exactly one line. -/
structure LinearSpace where
  lines : Finset Line
  line_card_min : ∀ {L : Line}, L ∈ lines → 2 ≤ L.card
  pair_exists : ∀ {p q : Point}, p ≠ q → ∃ L ∈ lines, p ∈ L ∧ q ∈ L
  pair_unique : ∀ {p q : Point} {L M : Line},
    p ≠ q → L ∈ lines → M ∈ lines → p ∈ L → q ∈ L → p ∈ M → q ∈ M → L = M

/-- The F3 triangle: exactly three quintets with distinct pairwise intersections,
    and every other line has cardinality at most four. -/
structure Triangle (S : LinearSpace) where
  A : Line
  B : Line
  C : Line
  ab : Point
  bc : Point
  ca : Point
  A_mem : A ∈ S.lines
  B_mem : B ∈ S.lines
  C_mem : C ∈ S.lines
  A_card : A.card = 5
  B_card : B.card = 5
  C_card : C.card = 5
  AB_inter : A ∩ B = {ab}
  BC_inter : B ∩ C = {bc}
  CA_inter : C ∩ A = {ca}
  ab_ne_bc : ab ≠ bc
  bc_ne_ca : bc ≠ ca
  ca_ne_ab : ca ≠ ab
  other_line_card_le_four : ∀ {L : Line},
    L ∈ S.lines → L ≠ A → L ≠ B → L ≠ C → L.card ≤ 4

namespace Triangle

variable {S : LinearSpace} (tr : Triangle S)

/-- The private points of the first quintet. -/
def privateA : Finset Point := tr.A \ (tr.B ∪ tr.C)

/-- The private points of the second quintet. -/
def privateB : Finset Point := tr.B \ (tr.C ∪ tr.A)

/-- The private points of the third quintet. -/
def privateC : Finset Point := tr.C \ (tr.A ∪ tr.B)

/-- Points on none of the three quintets. -/
def outside : Finset Point := Finset.univ \ (tr.A ∪ tr.B ∪ tr.C)

/-- Triples containing a private point of each quintet. -/
def privateTriples : Finset Line :=
  S.lines.filter fun L => L.card = 3 ∧
    (L ∩ tr.privateA).Nonempty ∧ (L ∩ tr.privateB).Nonempty ∧ (L ∩ tr.privateC).Nonempty

/-- Triples and quadruples meeting the complement of the quintets. -/
def exteriorLongLines : Finset Line :=
  S.lines.filter fun L => (L.card = 3 ∨ L.card = 4) ∧ (L ∩ tr.outside).Nonempty

/-- Number of private triples. -/
def T : Nat := tr.privateTriples.card

/-- Number of exterior triples and quadruples. -/
def e : Nat := tr.exteriorLongLines.card

end Triangle

/-- Properness is tested only on lines of the given space. -/
def ProperColouring (S : LinearSpace) (colour : Line → Fin 15) : Prop :=
  ∀ ⦃L M : Line⦄, L ∈ S.lines → M ∈ S.lines → L ≠ M →
    (L ∩ M).Nonempty → colour L ≠ colour M

/-- Existence of a proper line colouring using at most fifteen colours. -/
def Colourable15 (S : LinearSpace) : Prop :=
  ∃ colour : Line → Fin 15, ProperColouring S colour

/-- The proposition to be proved by the F3 triangle formalization. -/
def F3TriangleStatement : Prop :=
  ∀ (S : LinearSpace), Triangle S → Colourable15 S

end EFLF3
