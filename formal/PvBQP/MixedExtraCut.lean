import PvBQP.FrameBound

/-! M6. The cofactor bound, the flat cut spectrum, and averaging over
independent matching bits. The slice data are explicit. -/
namespace PvBQP.M6
open Finset
variable {B I : Type*} [Fintype B] [Fintype I] {d : ℕ}
variable (V : Matrix (Fin d) B ℂ)
variable (hv : ∀ i k, (∑ j, V i j * star (V k j)) = if i = k then 1 else 0)

include hv in
theorem row_energy (w : B → ℂ) :
    (∑ j, ‖residual V w j‖^2) + (∑ k, ‖coord V w k‖^2) = ∑ j, ‖w j‖^2 := by
  have base : (∑ j, residual V w j * star (w j)) =
      ∑ j, residual V w j * star (residual V w j) := by
    have zero : (∑ j, residual V w j * star (∑ i, coord V w i * V i j)) = 0 := by
      simp only [star_sum, star_mul, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, residual_orth V hv, zero_mul, Finset.sum_const_zero]
    calc
      _ = ∑ j, residual V w j * star (w j) -
          ∑ j, residual V w j * star (∑ i, coord V w i * V i j) :=
        by rw [zero, sub_zero]
      _ = _ := by
        rw [← sum_sub_distrib]
        simp only [← mul_sub, ← star_sub, residual]
  have diff : (∑ j, residual V w j * star (w j)) =
      (∑ j, w j * star (w j)) - ∑ k, coord V w k * star (coord V w k) := by
    have conj (k : Fin d) : star (coord V w k) = ∑ j, V k j * star (w j) := by
      simp only [coord, star_sum, star_mul, star_star]
    simp only [residual, sub_mul, sum_sub_distrib, sum_mul, mul_assoc]
    rw [sum_comm]
    simp only [conj, mul_sum]
  rw [base] at diff
  have eq := eq_sub_iff_add_eq.mp diff
  apply Complex.ofReal_injective
  simpa only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_add, Complex.ofReal_sum] using eq

include hv in
/-- Only the bound on the squared operator norm is used. The actual row
space is allowed to depend on the approximant. -/
theorem flat_tail (W : I → B → ℂ) (D r : ℝ)
    (cap : (d:ℝ) ≤ D) (pos : 0 ≤ r) (mass : ∑ i, ∑ j, ‖W i j‖^2 = 1)
    (spec : ∀ v : B → ℂ, (∑ j, ‖v j‖^2) = 1 →
      (∑ i, ‖∑ j, W i j * star (v j)‖^2) ≤ r) :
    max (1 - D*r) 0 ≤ ∑ i, ∑ j, ‖residual V (W i) j‖^2 := by
  have unit (k : Fin d) : (∑ j, ‖V k j‖^2) = 1 := by
    have h := hv k k
    rw [if_pos rfl] at h
    apply Complex.ofReal_injective
    simpa only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_sum, Complex.ofReal_one] using h
  have limit : (∑ i, ∑ k, ‖coord V (W i) k‖^2) ≤ D*r := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _k : Fin d, r := sum_le_sum fun k _ => spec (V k) (unit k)
      _ = d*r := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right cap pos
  have h : (∑ i, ((∑ j, ‖residual V (W i) j‖^2) + (∑ k, ‖coord V (W i) k‖^2))) =
      ∑ i, ∑ j, ‖W i j‖^2 := sum_congr rfl fun i _ => row_energy V hv (W i)
  rw [sum_add_distrib, mass] at h
  exact max_le (by linarith only [h, limit])
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {A : Type*} [Fintype A] (e : A → E →ₗ[ℂ] ℂ)
variable (parseval : ∀ v : E, ‖v‖^2 = ∑ a, ‖e a v‖^2)

include hv parseval in
theorem cut_slice {J : ℕ} (dict : Set E) (closed : ∀ a : ℂ, ∀ x ∈ dict, a • x ∈ dict)
    (c : E) (δ D r : ℝ) (hd : 0 ≤ δ)
    (gap : ∀ g : Fin (d+1) → Fin J → E, (∀ k l, g k l ∈ dict) →
      δ ≤ ‖c - ∑ k, ∑ l, g k l‖^2)
    (W : I → B → ℂ) (G : I → B → Fin J → E) (U : I → Fin d → E) (R : I → B → E)
    (atoms : ∀ i j l, G i j l ∈ dict)
    (split : ∀ i j, W i j • c = (∑ l, G i j l) + (∑ t, V t j • U i t) + R i j)
    (cap : (d:ℝ) ≤ D) (pos : 0 ≤ r) (mass : ∑ i, ∑ j, ‖W i j‖^2 = 1)
    (spec : ∀ v : B → ℂ, (∑ j, ‖v j‖^2) = 1 →
      (∑ i, ‖∑ j, W i j * star (v j)‖^2) ≤ r) :
    δ * max (1 - D*r) 0 ≤ ∑ i, ∑ j, ‖R i j‖^2 :=
  (mul_le_mul_of_nonneg_left (flat_tail V hv W D r cap pos mass spec) hd).trans
    (cofactor_bound V hv e parseval dict closed c δ gap W G U R atoms split)

noncomputable def bitFactor (b : Bool) : ℝ := if b then 1/2 else 1

theorem fair_bits (p : ℕ) :
    (∑ f : Fin p → Bool, ∏ i, bitFactor (f i)) = (3/2 : ℝ)^p := by
  have one : (∑ b : Bool, bitFactor b) = (3/2:ℝ) := by
    norm_num [Fintype.sum_bool, bitFactor]
  calc
    _ = ∏ _i : Fin p, ∑ b : Bool, bitFactor b := by
      simp only [prod_univ_sum, Fintype.piFinset_univ]
    _ = _ := by simp only [one, prod_const, card_univ, Fintype.card_fin]

/-- Other slice coordinates can be integrated out. The pushforward to
the p specified edge controls must be uniform. -/
theorem matching_bound {S : Type*} [Fintype S] (p : ℕ)
    (bits : S → Fin p → Bool) (weight reciprocal err : S → ℝ)
    (hw : ∀ s, 0 ≤ weight s) (total : ∑ s, weight s = 1)
    (fair : ∀ g : (Fin p → Bool) → ℝ,
      (∑ s, weight s * g (bits s)) = (∑ f, g f) / 2^p)
    (rank : ∀ s, reciprocal s ≤ ∏ i, bitFactor (bits s i))
    (δ D : ℝ) (hδ : 0 ≤ δ) (hD : 0 ≤ D)
    (slice : ∀ s, δ * max (1 - D * reciprocal s) 0 ≤ err s) :
    δ * max (1 - D*(3/4)^p) 0 ≤ ∑ s, weight s * err s := by
  apply average_cut weight reciprocal err hw total δ D _ hδ hD _ slice
  calc
    _ ≤ ∑ s, weight s * ∏ i, bitFactor (bits s i) :=
      sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (rank s) (hw s)
    _ = _ := by
      rw [fair (fun f => ∏ i, bitFactor (f i)), fair_bits, ← div_pow]
      norm_num

end PvBQP.M6
