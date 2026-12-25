import Mathlib
import PvBQP.LocalLabels

/-! M7. Twenty vertices distinguishing the two graph equations from the
same equations with the reversal clauses. All vertex indices start at 0. -/
namespace PvBQP.Reversal
open LocalLabels
abbrev Vertex := Fin 20
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def a : Vertex → Vertex :=
  ![1, 0, 1, 2, 3, 0, 7, 6, 7, 8, 9, 6, 0, 1, 2, 3, 4, 5, 12, 15]
def b : Vertex → Vertex :=
  ![5, 2, 3, 4, 5, 4, 11, 8, 9, 10, 11, 10, 6, 7, 9, 8, 11, 10, 13, 16]
def c : Vertex → Vertex :=
  ![12, 13, 14, 15, 16, 17, 12, 13, 15, 14, 17, 16, 18, 18, 18, 19, 19, 19, 14, 17]

def p (i : Vertex) : ℕ := if i.val < 6 ∨ 18 ≤ i.val then 1 else 0
def q (i : Vertex) : ℕ := if (6 ≤ i.val ∧ i.val < 12) ∨ 18 ≤ i.val then 1 else 0

theorem simple : ∀ x, a x ≠ x ∧ b x ≠ x ∧ c x ≠ x ∧
    a x ≠ b x ∧ a x ≠ c x ∧ b x ≠ c x := by decide

theorem symmetric : ∀ x y, Near a b c x y → Near a b c y x := by
  have back : ∀ x, Near a b c (a x) x ∧ Near a b c (b x) x ∧ Near a b c (c x) x := by
    unfold Near
    decide
  intro x y e
  rcases e with rfl | rfl | rfl
  · exact (back x).1
  · exact (back x).2.1
  · exact (back x).2.2

theorem relaxed : Rule a b c p q ∧ Rule a b c q p := by
  unfold Rule
  decide

theorem unlinked : ¬ Link a b c p q := by
  intro h
  have bad := h 0 12 (Or.inr (Or.inr rfl)) rfl
  exact (by decide : ¬ (p 12 = 1 ∨ q 0 = 1)) bad

/-- The coefficients below give an integer certificate whose sum is one.
All columns cancel except columns 1 and 12. -/
theorem certificate (z : Vertex → ℕ) (h : Rule a b c z z) :
    4 * (z 1 : ℤ) + (z 12 : ℤ) = 2 := by
  have row (i : Vertex) :
      2 * (z i : ℤ) + z (a i) + z (b i) + z (c i) = 2 := by
    exact_mod_cast h i
  have r0 : 2 * (z 0 : ℤ) + z 1 + z 5 + z 12 = 2 := row 0
  have r1 : 2 * (z 1 : ℤ) + z 0 + z 2 + z 13 = 2 := row 1
  have r3 : 2 * (z 3 : ℤ) + z 2 + z 4 + z 15 = 2 := row 3
  have r4 : 2 * (z 4 : ℤ) + z 3 + z 5 + z 16 = 2 := row 4
  have r5 : 2 * (z 5 : ℤ) + z 0 + z 4 + z 17 = 2 := row 5
  have r6 : 2 * (z 6 : ℤ) + z 7 + z 11 + z 12 = 2 := row 6
  have r7 : 2 * (z 7 : ℤ) + z 6 + z 8 + z 13 = 2 := row 7
  have r8 : 2 * (z 8 : ℤ) + z 7 + z 9 + z 15 = 2 := row 8
  have r9 : 2 * (z 9 : ℤ) + z 8 + z 10 + z 14 = 2 := row 9
  have r12 : 2 * (z 12 : ℤ) + z 0 + z 6 + z 18 = 2 := row 12
  have r15 : 2 * (z 15 : ℤ) + z 3 + z 8 + z 19 = 2 := row 15
  have r16 : 2 * (z 16 : ℤ) + z 4 + z 11 + z 19 = 2 := row 16
  have r17 : 2 * (z 17 : ℤ) + z 5 + z 10 + z 19 = 2 := row 17
  have r18 : 2 * (z 18 : ℤ) + z 12 + z 13 + z 14 = 2 := row 18
  have r19 : 2 * (z 19 : ℤ) + z 15 + z 16 + z 17 = 2 := row 19
  linear_combination
    2 * r0 + r1 - r3 + 3 * r4 - 3 * r5 + 2 * r6 - 2 * r7 + 2 * r8 -
    r9 - 2 * r12 - r15 - 2 * r16 + r17 + r18 + r19

theorem no_common (z : Vertex → ℕ) : ¬ Rule a b c z z := by
  intro h
  have eq := certificate z h
  have bound : 2 * z 12 + z 0 + z 6 + z 18 = 2 := h 12
  omega

theorem no_linked (u v : Vertex → ℕ) :
    ¬ (Rule a b c u v ∧ Rule a b c v u ∧ Link a b c u v) := by
  rintro ⟨h,k,l⟩
  have same := LocalLabels.sync a b c symmetric h k l
  subst v
  exact no_common u h

theorem no_pattern (z : Vertex → ℕ) : ¬ Pattern a b c z := by
  intro pat
  exact no_linked z z ((characterize a b c symmetric z z).mpr ⟨rfl, pat⟩)

#print axioms relaxed
#print axioms no_linked
#print axioms no_pattern
end PvBQP.Reversal
