import PvBQP.WQGauss

/-! M2. Full Fourier elimination, with the observation spaces combined.
Writing the return coefficient as a fiber sum also covers the zero
coefficient outside the report image. -/
namespace PvBQP.WQFourier
open Finset

variable {Z W : Type*} [AddCommGroup Z] [Fintype Z]

/-- The dual of the binary report space is identified with Z. -/
structure Pairing (χ : Z → Z → ℂ) : Prop where
  linear : ∀ x y z, χ (x+y) z = χ x z * χ y z
  sign : ∀ x z, χ x z * χ x z = 1
  separates : ∀ u v, u ≠ v → ∃ x, χ x u * χ x v ≠ 1

noncomputable def walsh (χ : Z → Z → ℂ) (g : Z → ℂ) (x : Z) : ℂ :=
  (∑ z, χ x z * g z) / Fintype.card Z

theorem ortho [DecidableEq Z] {χ : Z → Z → ℂ} (p : Pairing χ) (u v : Z) :
    (∑ x, χ x u * χ x v) = if u = v then (Fintype.card Z : ℂ) else 0 := by
  by_cases eq : u = v
  · subst v
    simp [p.sign]
  · rw [if_neg eq]
    obtain ⟨t,ht⟩ := p.separates u v eq
    refine WQGauss.character_sum _ t _ ?_ ht
    intro x
    rw [p.linear, p.linear]
    ring

theorem inversion {χ : Z → Z → ℂ} (p : Pairing χ) (g : Z → ℂ) (z : Z) :
    (∑ x, χ x z * walsh χ g x) = g z := by
  classical
  have nz : (Fintype.card Z : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold walsh
  simp only [← mul_div_assoc, ← sum_div, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, ortho p, ite_mul, zero_mul]
  simp [mul_comm, nz]

/-- On a product of report tables this is precisely a product of
individually normalized transforms, even when their dimensions differ. -/
theorem walsh_product {I : Type*} [Fintype I] [DecidableEq I]
    {R : I → Type*} [∀ i, AddCommGroup (R i)] [∀ i, Fintype (R i)]
    (χ : ∀ i, R i → R i → ℂ) (g : ∀ i, R i → ℂ) (x : ∀ i, R i) :
    walsh (fun x y : ∀ i, R i => ∏ i, χ i (x i) (y i))
      (fun y => ∏ i, g i (y i)) x = ∏ i, walsh (χ i) (g i) (x i) := by
  unfold walsh
  rw [prod_div_distrib, Fintype.prod_sum (fun i z => χ i (x i) z * g i z),
    Fintype.card_pi, Nat.cast_prod]
  simp only [prod_mul_distrib]

/-- The inverse transform uses the transposed pairing. -/
theorem twice {χ : Z → Z → ℂ} (p : Pairing χ) (g : Z → ℂ) (z : Z) :
    walsh (fun x y => χ y x) (walsh χ g) z = g z / Fintype.card Z := by
  unfold walsh
  exact congrArg (fun a : ℂ => a / Fintype.card Z) (inversion p g z)

variable [AddCommGroup W] [Fintype W]

/-- B y (lift x) = χ x (L y) spells out what it means for lift to
solve the polarization system. There is no transform in this hypothesis. -/
theorem translate (φ : W → ℂ) (B : W → W → ℂ)
    (polar : ∀ u v, φ (u+v) = φ u * φ v * B u v) (nz : ∀ y, φ y ≠ 0)
    (t : W) :
    (∑ y, φ y * B y t) = (∑ y, φ y) * (φ t)⁻¹ := by
  rw [← div_eq_mul_inv, eq_div_iff (nz t), sum_mul]
  calc
    _ = ∑ y, φ (y+t) := sum_congr rfl fun y _ => by rw [polar]; ring
    _ = _ := Equiv.sum_comp (Equiv.addRight t) φ

theorem dualize {χ : Z → Z → ℂ} (p : Pairing χ)
    (φ : W → ℂ) (B : W → W → ℂ)
    (polar : ∀ u v, φ (u+v) = φ u * φ v * B u v) (nz : ∀ y, φ y ≠ 0)
    (L : W → Z) (lift : Z → W) (solve : ∀ y x, B y (lift x) = χ x (L y))
    (g : Z → ℂ) :
    (∑ y, φ y * g (L y)) = (∑ y, φ y) * ∑ x, (φ (lift x))⁻¹ * walsh χ g x := by
  calc
    _ = ∑ y, ∑ x, φ y * B y (lift x) * walsh χ g x := by
      apply sum_congr rfl
      intro y _
      simp only [solve, mul_assoc, ← mul_sum, inversion p]
    _ = _ := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro x _
      rw [← sum_mul, translate φ B polar nz, mul_assoc]

theorem dualize_twice [DecidableEq Z] {χ : Z → Z → ℂ} (p : Pairing χ)
    (φ : W → ℂ) (B : W → W → ℂ)
    (polar : ∀ u v, φ (u+v) = φ u * φ v * B u v) (nz : ∀ y, φ y ≠ 0)
    (L : W → Z) (lift : Z → W) (solve : ∀ y x, B y (lift x) = χ x (L y))
    (z : Z) :
    (∑ y, φ y) * (∑ x, (φ (lift x))⁻¹ * χ x z) / Fintype.card Z =
      ∑ y, if L y = z then φ y else 0 := by
  let delta := fun u => if u = z then (1 : ℂ) else 0
  have e (x : Z) : walsh χ delta x = χ x z / Fintype.card Z := by
    simp [walsh, delta]
  have h := dualize p φ B polar nz L lift solve delta
  simp only [e, ← mul_div_assoc, ← sum_div, delta, mul_ite, mul_one, mul_zero] at h
  exact h.symm

omit [AddCommGroup Z] [Fintype Z] [AddCommGroup W] in
theorem return_fiber [DecidableEq Z] (L : W → Z) (inj : Function.Injective L)
    (φ : W → ℂ) (z : Z) :
    (∀ w, z = L w → (∑ y, if L y = z then φ y else 0) = φ w) ∧
      (z ∉ Set.range L → (∑ y, if L y = z then φ y else 0) = 0) := by
  classical
  constructor
  · rintro w rfl
    simp [inj.eq_iff]
  · intro h
    exact sum_eq_zero fun y _ => if_neg (fun eq => h ⟨y,eq⟩)

#print axioms dualize_twice
#print axioms twice
end PvBQP.WQFourier
