import Mathlib

/-!
# M6. Elimination by sparse kernel vectors and averaging the cut bound

The input to the elimination theorem is a family of contractions supported
on K (the d+1 positions of a minor). Its Bessel inequality controls every
residual row. The cofactor construction and the singular-value estimate
for the target rows are separate inputs. No bound is imposed on the
individual norms of the two summands.
-/

namespace PvBQP.M6

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {K L : Type*} [Fintype K] [Fintype L]

/-- Homogenize the dictionary estimate, including a zero target coefficient. -/
theorem scaled_distance (D : Set E) (closed : ∀ a : ℂ, ∀ x ∈ D, a • x ∈ D)
    (c : E) (δ : ℝ)
    (gap : ∀ g : K → L → E, (∀ k l, g k l ∈ D) →
      δ ≤ ‖c - ∑ k, ∑ l, g k l‖^2)
    (a : ℂ) (g : K → L → E) (hg : ∀ k l, g k l ∈ D) :
    δ * ‖a‖^2 ≤ ‖a • c - ∑ k, ∑ l, g k l‖^2 := by
  by_cases ha : a = 0
  · simp [ha]
  have h := gap (fun k l => a⁻¹ • g k l)
    (fun k l => closed _ _ (hg k l))
  simp only [← Finset.smul_sum] at h
  have e : a • (c - a⁻¹ • (∑ k, ∑ l, g k l)) = a • c - ∑ k, ∑ l, g k l := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ ha, one_smul]
  rw [← e, norm_smul, mul_pow, mul_comm δ]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

variable {B I S : Type*} [Fintype B] [Fintype I] [Fintype S]

/-- A single sparse contraction kills the tensor-network part T.
Each of the K entries contributes a sum of L dictionary vectors. -/
theorem eliminate_row (D : Set E) (closed : ∀ a : ℂ, ∀ x ∈ D, a • x ∈ D)
    (c : E) (δ : ℝ)
    (gap : ∀ g : K → L → E, (∀ k l, g k l ∈ D) →
      δ ≤ ‖c - ∑ k, ∑ l, g k l‖^2)
    (W : K → ℂ) (G : K → L → E) (T R : K → E)
    (atoms : ∀ k l, G k l ∈ D)
    (split : ∀ k, W k • c = (∑ l, G k l) + T k + R k)
    (z : K → ℂ) (kills : ∑ k, z k • T k = 0) :
    δ * ‖∑ k, z k * W k‖^2 ≤ ‖∑ k, z k • R k‖^2 := by
  have e : (∑ k, z k * W k) • c =
      (∑ k, ∑ l, z k • G k l) + ∑ k, z k • R k := by
    simp only [Finset.sum_smul, mul_smul, split, smul_add, Finset.smul_sum,
      Finset.sum_add_distrib, kills, add_zero]
  have h := scaled_distance D closed c δ gap (∑ k, z k * W k)
    (fun k l => z k • G k l) (fun k l => closed _ _ (atoms k l))
  rw [e, add_sub_cancel_left] at h
  exact h

/-- The sparse-frame estimate for a full slice. For the manuscript's
cofactor vectors, τ can be taken to be the squared singular-value tail.
The indices I, B represent the target matrix's rows and columns. -/
theorem sparse_elimination (D : Set E) (closed : ∀ a : ℂ, ∀ x ∈ D, a • x ∈ D)
    (c : E) (δ τ : ℝ) (hδ : 0 ≤ δ)
    (gap : ∀ g : K → L → E, (∀ k l, g k l ∈ D) →
      δ ≤ ‖c - ∑ k, ∑ l, g k l‖^2)
    (W : I → B → ℂ) (G : I → B → L → E) (T R : I → B → E)
    (atoms : ∀ i j l, G i j l ∈ D)
    (split : ∀ i j, W i j • c = (∑ l, G i j l) + T i j + R i j)
    (pick : S → K → B) (z : S → K → ℂ)
    (kills : ∀ i s, ∑ k, z s k • T i (pick s k) = 0)
    (bessel : ∀ r : B → E, ∑ s, ‖∑ k, z s k • r (pick s k)‖^2 ≤ ∑ j, ‖r j‖^2)
    (tail : τ ≤ ∑ i, ∑ s, ‖∑ k, z s k * W i (pick s k)‖^2) :
    δ * τ ≤ ∑ i, ∑ j, ‖R i j‖^2 := by
  apply (mul_le_mul_of_nonneg_left tail hδ).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply le_trans _ (bessel (R i))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  exact eliminate_row D closed c δ gap (fun k => W i (pick s k))
    (fun k => G i (pick s k)) (fun k => T i (pick s k))
    (fun k => R i (pick s k)) (fun k => atoms i (pick s k))
    (fun k => split i (pick s k)) (z s) (kills i s)

/-- From a lower bound on every slice to the finite product bound.
Only the mean reciprocal rank must be controlled. The weights may be
nonuniform, and the individual cut ranks may be arbitrarily correlated. -/
theorem average_cut (weight reciprocal err : S → ℝ)
    (hw : ∀ s, 0 ≤ weight s) (total : ∑ s, weight s = 1)
    (δ D u : ℝ) (hδ : 0 ≤ δ) (hD : 0 ≤ D)
    (mean : ∑ s, weight s * reciprocal s ≤ u)
    (slice : ∀ s, δ * max (1 - D * reciprocal s) 0 ≤ err s) :
    δ * max (1 - D * u) 0 ≤ ∑ s, weight s * err s := by
  apply le_trans _ (Finset.sum_le_sum (s := Finset.univ)
    (fun s _ => mul_le_mul_of_nonneg_left (slice s) (hw s)))
  have w : (∑ s, weight s * (δ * max (1 - D * reciprocal s) 0)) =
      δ * ∑ s, weight s * max (1 - D * reciprocal s) 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun s _ => mul_left_comm _ _ _)
  rw [w]
  apply mul_le_mul_of_nonneg_left _ hδ
  apply max_le
  · calc
      1 - D * u ≤ 1 - D * (∑ s, weight s * reciprocal s) :=
        sub_le_sub_left (mul_le_mul_of_nonneg_left mean hD) _
      _ = ∑ s, weight s * (1 - D * reciprocal s) := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, total, Finset.mul_sum]
        exact congrArg (fun x : ℝ => 1 - x)
          (Finset.sum_congr rfl (fun s _ => mul_left_comm _ _ _))
      _ ≤ _ := Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (le_max_left _ _) (hw s)
  · exact Finset.sum_nonneg fun s _ => mul_nonneg (hw s) (le_max_right _ _)

#print axioms scaled_distance
#print axioms eliminate_row
#print axioms sparse_elimination
#print axioms average_cut
end PvBQP.M6
