import Mathlib

/-! M2. Explicit transition counts, the dyadic precision search and
the sum of all attempt costs. Polynomial overheads enter as parameters. -/
namespace PvBQP.TrellisBounds
open Finset

variable {I S : Type*} [Fintype I]

def attempts (states : I → Finset S) (bits : I → ℕ) :=
  ∑ i, ((states i) ×ˢ (univ : Finset (Fin (bits i) → Bool))).card

theorem transitions (states : I → Finset S) (bits width : I → ℕ)
    (cap : ∀ i, (states i).card ≤ 2^(width i)) :
    attempts states bits ≤ ∑ i, 2^(width i + bits i) := by
  unfold attempts
  apply sum_le_sum
  intro i _
  rw [card_product, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, pow_add]
  exact Nat.mul_le_mul_right _ (cap i)

/-- For the literal three-bit tables, every retained state tries eight
letters. An empty cut list incurs no transitions. -/
theorem literal (states : I → Finset S) (w : ℕ) (cap : ∀ i, (states i).card ≤ 2^w) :
    attempts states (fun _ => 3) ≤ Fintype.card I * (2^w * 8) := by
  refine (transitions states _ (fun _ => w) cap).trans_eq ?_
  simp [pow_add]

/-- The least acceptable positive precision never needs a logarithm
operation. The envelope P bounds both B and the inverse tolerance. -/
theorem precision (B ε : ℝ) (P : ℕ) (pos : 0 < ε) (one : 1 ≤ P)
    (mass : B ≤ P) (accuracy : 1 ≤ ε * P) :
    ∃ p : ℕ, 1 ≤ p ∧ B ≤ ε * 2^p ∧ (∀ i : ℕ, 1 ≤ i → i < p → ε * 2^i < B) ∧
      2^p ≤ 2 * P^2 := by
  have bound : B ≤ ε * (P:ℝ)^2 := by
    have hm := mul_le_mul_of_nonneg_right accuracy (Nat.cast_nonneg (α := ℝ) P)
    linarith
  have growth (n : ℕ) : n + 1 ≤ 2^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; omega
  have good : ∃ i : ℕ, 1 ≤ i ∧ B ≤ ε * 2^i := by
    refine ⟨P^2, one_le_pow₀ one, bound.trans (mul_le_mul_of_nonneg_left ?_ pos.le)⟩
    exact_mod_cast (Nat.le_succ (P^2)).trans (growth (P^2))
  let p := Nat.find good
  have ok : 1 ≤ p ∧ B ≤ ε * 2^p := Nat.find_spec good
  have earlier (i : ℕ) (hi : 1 ≤ i) (lt : i < p) : ε * 2^i < B := by
    by_contra! h
    exact Nat.find_min good lt ⟨hi,h⟩
  refine ⟨p,ok.1,ok.2,earlier,?_⟩
  by_cases h : p = 1
  · rw [h,pow_one]
    have hp : 1 ≤ P^2 := one_le_pow₀ one
    omega
  · have a := earlier (p-1) (by omega) (by omega)
    have b : (2:ℝ)^(p-1) ≤ (P:ℝ)^2 := le_of_mul_le_mul_left (a.le.trans bound) pos
    have c : (2:ℕ)^(p-1) ≤ P^2 := by exact_mod_cast b
    rw [show p = p-1+1 by omega,pow_succ]
    omega

/-- C is a fixed exponent from the suffix routine for fixed spread
and block size. P also bounds every charged polynomial factor. -/
theorem affordable (P C : ℕ) (size : Fintype.card I ≤ P)
    (paid rows scale overhead : I → ℕ)
    (prefixCost : ∀ i, paid i ≤ P) (stateCount : ∀ i, rows i ≤ P)
    (precisionCap : ∀ i, 2^(scale i) ≤ 2 * P^2) (suffixCost : ∀ i, overhead i ≤ P) :
    (∑ i, (paid i + rows i * 2^(C*(scale i+1)) * overhead i)) ≤
       P * (P + P * (4*P^2)^C * P) := by
  calc
    _ ≤ ∑ _i : I, (P + P * (4*P^2)^C * P) := by
      apply sum_le_sum
      intro i _
      refine Nat.add_le_add (prefixCost i)
        (Nat.mul_le_mul (Nat.mul_le_mul (stateCount i) ?_) (suffixCost i))
      rw [Nat.mul_comm C, pow_mul, pow_succ]
      apply pow_le_pow_left₀ (Nat.zero_le _)
      have h := precisionCap i
      omega
    _ = Fintype.card I * (P + P * (4*P^2)^C * P) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ size

end PvBQP.TrellisBounds
