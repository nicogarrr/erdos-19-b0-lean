module
public import EFLF3.WeakCut.B0H8RedData
public import Mathlib.Tactic.FinCases
@[expose] public section
namespace EFLF3.WeakCut
open Finset
set_option maxRecDepth 8192

set_option maxHeartbeats 1200000

theorem b0H8Row0 : ∀ e : Fin 28, B0H8Row 0 e := by decide
theorem b0H8Row1 : ∀ e : Fin 28, B0H8Row 1 e := by decide
theorem b0H8Row2 : ∀ e : Fin 28, B0H8Row 2 e := by decide
theorem b0H8Row3 : ∀ e : Fin 28, B0H8Row 3 e := by decide
theorem b0H8Row4 : ∀ e : Fin 28, B0H8Row 4 e := by decide
theorem b0H8Row5 : ∀ e : Fin 28, B0H8Row 5 e := by decide
theorem b0H8Row6 : ∀ e : Fin 28, B0H8Row 6 e := by decide
theorem b0H8Row7 : ∀ e : Fin 28, B0H8Row 7 e := by decide
theorem b0H8Row8 : ∀ e : Fin 28, B0H8Row 8 e := by decide
theorem b0H8Row9 : ∀ e : Fin 28, B0H8Row 9 e := by decide
theorem b0H8Row10 : ∀ e : Fin 28, B0H8Row 10 e := by decide
theorem b0H8Row11 : ∀ e : Fin 28, B0H8Row 11 e := by decide
theorem b0H8Row12 : ∀ e : Fin 28, B0H8Row 12 e := by decide
theorem b0H8Row13 : ∀ e : Fin 28, B0H8Row 13 e := by decide
theorem b0H8Row14 : ∀ e : Fin 28, B0H8Row 14 e := by decide
theorem b0H8Row15 : ∀ e : Fin 28, B0H8Row 15 e := by decide
theorem b0H8Row16 : ∀ e : Fin 28, B0H8Row 16 e := by decide
theorem b0H8Row17 : ∀ e : Fin 28, B0H8Row 17 e := by decide
theorem b0H8Row18 : ∀ e : Fin 28, B0H8Row 18 e := by decide
theorem b0H8Row19 : ∀ e : Fin 28, B0H8Row 19 e := by decide

theorem b0H8AllRows (s : Fin 20) (e : Fin 28) : B0H8Row s e := by
  fin_cases s
  · exact b0H8Row0 e
  · exact b0H8Row1 e
  · exact b0H8Row2 e
  · exact b0H8Row3 e
  · exact b0H8Row4 e
  · exact b0H8Row5 e
  · exact b0H8Row6 e
  · exact b0H8Row7 e
  · exact b0H8Row8 e
  · exact b0H8Row9 e
  · exact b0H8Row10 e
  · exact b0H8Row11 e
  · exact b0H8Row12 e
  · exact b0H8Row13 e
  · exact b0H8Row14 e
  · exact b0H8Row15 e
  · exact b0H8Row16 e
  · exact b0H8Row17 e
  · exact b0H8Row18 e
  · exact b0H8Row19 e

end EFLF3.WeakCut
