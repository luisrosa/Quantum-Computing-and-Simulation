import Mathlib
import PvBQP.LocalLabels

/-! M7. Why positive graph instances miss the promise.
Use the Fourier bound in squared form to avoid a square root. -/
namespace PvBQP.Promise
open LocalLabels Finset
variable {V : Type} [Fintype V] (a b c : V → V)

/-- Counting the very same incidences in either direction. -/
theorem count_neighbors (distinct : ∀ x, a x ≠ b x ∧ a x ≠ c x ∧ b x ≠ c x)
    (sym : ∀ x y, Near a b c x y → Near a b c y x) (z : V → ℕ) :
    ∑ x, (z (a x) + z (b x) + z (c x)) = 3 * ∑ x, z x := by
  classical
  have row (x : V) (f : V → ℕ) :
      (∑ y, if Near a b c x y then f y else 0) = f (a x) + f (b x) + f (c x) := by
    have sep := distinct x
    have split (y : V) :
        (if Near a b c x y then f y else 0) =
        (if a x = y then f y else 0) + (if b x = y then f y else 0) +
        (if c x = y then f y else 0) := by
      by_cases ha : a x = y
      · subst y
        simp [Near, sep.1.symm, sep.2.1.symm]
      by_cases hb : b x = y
      · subst y
        simp [Near, sep.1, sep.2.2.symm]
      simp [Near, ha, hb]
    simp only [split, sum_add_distrib]
    simp
  calc
    _ = ∑ x, ∑ y, if Near a b c x y then z y else 0 := by
      exact sum_congr rfl fun x _ => (row x z).symm
    _ = ∑ y, ∑ x, if Near a b c y x then z y else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
      have eq : Near a b c x y ↔ Near a b c y x := ⟨sym x y, sym y x⟩
      exact if_congr eq rfl rfl
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      exact (row y (fun _ => z y)).trans (by omega)

/-- A common labeling has density 2/5. The handshake equation forces
the order to be even. The final hypothesis is the squared Walsh bound
from the disjoint triples of the right cubic. -/
theorem misses_gap [Nonempty V]
    (distinct : ∀ x, a x ≠ b x ∧ a x ≠ c x ∧ b x ≠ c x)
    (sym : ∀ x y, Near a b c x y → Near a b c y x)
    (m : ℕ) (edges : 3 * Fintype.card V = 2*m)
    (p q : V → ℕ) (u : Rule a b c p q) (v : Rule a b c q p)
    (l : Link a b c p q) (Φ : ℝ) (fourier : Φ^2 ≤ (25/32 : ℝ) ^ Fintype.card V) :
    5 * (∑ x, p x) = 2 * Fintype.card V ∧ |Φ| < 1/3 := by
  have same := LocalLabels.sync a b c sym u v l
  subst q
  have eq : 2 * (∑ x, p x) + 3 * (∑ x, p x) = Fintype.card V * 2 := by
    rw [← count_neighbors a b c distinct sym, mul_sum, ← sum_add_distrib]
    have step (x : V) : 2*p x + (p (a x) + p (b x) + p (c x)) = 2 := by
      have h := u x
      omega
    simp only [step, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]
  have pos : 0 < Fintype.card V := Fintype.card_pos
  have size : 10 ≤ Fintype.card V := by omega
  have small : Φ^2 < (1/3 : ℝ)^2 := by
    apply lt_of_le_of_lt fourier
    exact lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 25/32)
      (by norm_num) size) (by norm_num)
  constructor
  · omega
  · rw [abs_lt]
    constructor <;> nlinarith

#print axioms count_neighbors
#print axioms misses_gap
end PvBQP.Promise
