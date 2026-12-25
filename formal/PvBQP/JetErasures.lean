import PvBQP.JetEnergy

/-! M3. Restricting a frame to the unerased rows and solving the resulting
normal equations. Rows can be indexed by nodes or by node-order pairs. -/
namespace PvBQP.JetErasures
open Finset

variable {J K : Type} [Fintype K]

noncomputable def dot (f c : K → ℂ) : ℂ := ∑ k, f k * c k

noncomputable def energy (c : K → ℂ) : ℝ := ∑ k, ‖c k‖^2

theorem energy_nonneg (c : K → ℂ) : 0 ≤ energy c :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem cauchy (f c : K → ℂ) : ‖dot f c‖^2 ≤ energy f * energy c := by
  have h : ‖dot f c‖ ≤ ∑ k, ‖f k‖ * ‖c k‖ := by
    simpa only [dot, norm_mul] using norm_sum_le univ (fun k => f k * c k)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (sum_mul_sq_le_sq_mul_sq univ (fun k => ‖f k‖) (fun k => ‖c k‖))

theorem retained [Fintype J] [DecidableEq J] (F : J → K → ℂ) (S : Finset J) (A B : ℝ)
    (lower : ∀ c, A * energy c ≤ ∑ j, ‖dot (F j) c‖^2)
    (rows : ∀ j, energy (F j) ≤ B) (c : K → ℂ) :
    (A - ((Sᶜ).card : ℝ) * B) * energy c ≤ ∑ j ∈ S, ‖dot (F j) c‖^2 := by
  have lost : (∑ j ∈ Sᶜ, ‖dot (F j) c‖^2) ≤ ((Sᶜ).card : ℝ) * B * energy c := by
    calc
      _ ≤ ∑ _j ∈ Sᶜ, B * energy c := sum_le_sum fun j _ =>
        (cauchy _ _).trans (mul_le_mul_of_nonneg_right (rows j) (energy_nonneg c))
      _ = _ := by simp [mul_assoc]
  have h := lower c
  rw [← sum_add_sum_compl S] at h
  rw [sub_mul]
  linarith

noncomputable def gram (F : J → K → ℂ) (S : Finset J) : (K → ℂ) →ₗ[ℂ] (K → ℂ) where
  toFun c k := ∑ j ∈ S, star (F j k) * dot (F j) c
  map_add' := by
    intro c d
    funext k
    simp [dot, mul_add, sum_add_distrib]
  map_smul' := by
    intro a c
    funext k
    simp only [dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    ring

theorem orthogonal (F : J → K → ℂ) (S : Finset J) (r : J → ℂ)
    (eqs : ∀ k, ∑ j ∈ S, star (F j k) * r j = 0) (c : K → ℂ) :
    ∑ j ∈ S, r j * star (dot (F j) c) = 0 := by
  calc
    _ = ∑ j ∈ S, ∑ k, star (c k) * (star (F j k) * r j) := by
      apply sum_congr rfl
      intro j _
      rw [dot, star_sum, mul_sum]
      exact sum_congr rfl fun k _ => by rw [star_mul]; ring
    _ = _ := by rw [sum_comm]; simp only [← mul_sum, eqs, mul_zero, sum_const_zero]

theorem solve (F : J → K → ℂ) (S : Finset J) (a : ℝ) (pos : 0 < a)
    (lower : ∀ c, a * energy c ≤ ∑ j ∈ S, ‖dot (F j) c‖^2) (y : J → ℂ) :
    ∃ b : K → ℂ, ∀ k, ∑ j ∈ S, star (F j k) * (dot (F j) b - y j) = 0 := by
  have ker : LinearMap.ker (gram F S) = ⊥ := by
    apply eq_bot_iff.mpr
    intro c hc
    rw [LinearMap.mem_ker] at hc
    have van := orthogonal F S (fun j => dot (F j) c) (fun k => congrFun hc k) c
    have eq : (∑ j ∈ S, ‖dot (F j) c‖^2) = 0 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_sum, Complex.ofReal_zero]
      simpa only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] using van
    have h := lower c
    rw [eq] at h
    change c = 0
    funext k
    have le : ‖c k‖^2 ≤ energy c :=
      single_le_sum (fun i _ => sq_nonneg ‖c i‖) (mem_univ k)
    have z : energy c ≤ 0 := le_of_not_gt fun hp => (mul_pos pos hp).not_ge h
    exact norm_eq_zero.mp (by nlinarith)
  have inj := LinearMap.ker_eq_bot.mp ker
  obtain ⟨b,hb⟩ := LinearMap.surjective_of_injective inj
    (fun k => ∑ j ∈ S, star (F j k) * y j)
  refine ⟨b, fun k => ?_⟩
  simp only [mul_sub, sum_sub_distrib]
  exact sub_eq_zero.mpr (congrFun hb k)

/-- Residual orthogonality recovers the sharp constant in the
least-squares estimate. -/
theorem projection (F : J → K → ℂ) (S : Finset J) (b c : K → ℂ) (y : J → ℂ)
    (eqs : ∀ k, ∑ j ∈ S, star (F j k) * (dot (F j) b - y j) = 0) :
    (∑ j ∈ S, ‖dot (F j) (b-c)‖^2) ≤ ∑ j ∈ S, ‖dot (F j) c - y j‖^2 := by
  let r := fun j => dot (F j) b - y j
  let v := fun j => dot (F j) (b-c)
  have zero : (∑ j ∈ S, (r j * star (v j)).re) = 0 := by
    change (∑ j ∈ S, Complex.reCLM (r j * star (v j))) = 0
    rw [← map_sum, show (∑ j ∈ S, r j * star (v j)) = 0 from
      orthogonal F S r eqs (b-c), map_zero]
  have e (j : J) : ‖dot (F j) c - y j‖^2 =
      ‖r j‖^2 + ‖v j‖^2 - 2 * (r j * star (v j)).re := by
    have h : dot (F j) c - y j = r j - v j := by
      unfold r v dot
      simp only [Pi.sub_apply, mul_sub, sum_sub_distrib]
      abel
    rw [h, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.star_def]
  simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, zero, mul_zero, sub_zero]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)

/-- Error and existence for any finite table with a positive lower frame
bound. The reconstruction b depends only on the rows and observations. -/
theorem estimate (F : J → K → ℂ) (S : Finset J) (a : ℝ) (pos : 0 < a)
    (lower : ∀ c, a * energy c ≤ ∑ j ∈ S, ‖dot (F j) c‖^2) (y : J → ℂ) :
    ∃ b : K → ℂ, ∀ c : K → ℂ,
      a * ‖(∑ k, b k) - ∑ k, c k‖^2 ≤
        (Fintype.card K : ℝ) * ∑ j ∈ S, ‖dot (F j) c - y j‖^2 := by
  obtain ⟨b,hb⟩ := solve F S a pos lower y
  refine ⟨b, fun c => ?_⟩
  have hc := cauchy (fun _ => 1) (b-c)
  have h : ‖(∑ k, b k) - ∑ k, c k‖^2 ≤ (Fintype.card K : ℝ) * energy (b-c) := by
    simpa [dot, energy, sum_sub_distrib] using hc
  calc
    _ ≤ a * ((Fintype.card K : ℝ) * energy (b-c)) := mul_le_mul_of_nonneg_left h pos.le
    _ = (Fintype.card K : ℝ) * (a * energy (b-c)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((lower (b-c)).trans (projection F S b c y hb)) (by positivity)

/-- The value-only case. No angular spacing calculation is needed once the
nonaliasing shift multipliers of the Fourier columns are known. -/
theorem stable [Fintype J] [AddCommGroup J] [DecidableEq J] (F : J → K → ℂ) (S : Finset J)
    (t : J) (z : K → ℂ) (step : ∀ j k, F (j+t) k = F j k * z k)
    (unit : ∀ j k, ‖F j k‖ = 1) (distinct : Function.Injective z)
    (few : ((Sᶜ).card : ℝ) * Fintype.card K ≤ (Fintype.card J : ℝ) / 2)
    (y : J → ℂ) :
    ∃ b : K → ℂ, ∀ (c : K → ℂ) (η : ℝ), 0 ≤ η →
      (∀ j ∈ S, ‖dot (F j) c - y j‖ ≤ η) →
      ‖(∑ k, b k) - ∑ k, c k‖ ≤ Real.sqrt (2 * Fintype.card K) * η := by
  let M : ℝ := Fintype.card J
  have pos : 0 < M := by unfold M; exact_mod_cast Fintype.card_pos
  have full (c : K → ℂ) : M * energy c ≤ ∑ j, ‖dot (F j) c‖^2 :=
    (JetEnergy.discrete_parseval F c t z step unit distinct).symm.le
  have rows (j : J) : energy (F j) ≤ (Fintype.card K : ℝ) := by simp [energy, unit]
  have lower (c : K → ℂ) : M / 2 * energy c ≤ ∑ j ∈ S, ‖dot (F j) c‖^2 := by
    apply le_trans _ (retained F S _ _ full rows c)
    exact mul_le_mul_of_nonneg_right (by unfold M; linarith) (energy_nonneg c)
  obtain ⟨b,hb⟩ := estimate F S (M/2) (by positivity) lower y
  refine ⟨b, fun c η hn noise => ?_⟩
  have bound : (∑ j ∈ S, ‖dot (F j) c - y j‖^2) ≤ M * η^2 := by
    calc
      _ ≤ ∑ _j ∈ S, η^2 := sum_le_sum fun j hj =>
        pow_le_pow_left₀ (norm_nonneg _) (noise j hj) 2
      _ = (S.card : ℝ) * η^2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by unfold M; exact_mod_cast card_le_univ S) (sq_nonneg _)
  have sq : ‖(∑ k, b k) - ∑ k, c k‖^2 ≤ (Real.sqrt (2 * Fintype.card K) * η)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < M / 2 by positivity)
    apply (hb c).trans
    apply (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℝ) (Fintype.card K))).trans
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact le_of_eq (by ring)
  nlinarith [show 0 ≤ Real.sqrt (2 * Fintype.card K) * η by positivity]

#print axioms estimate
#print axioms stable
end PvBQP.JetErasures
