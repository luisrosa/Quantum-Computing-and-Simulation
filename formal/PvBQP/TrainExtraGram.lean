import Mathlib

/-! M5. Solve the normal equations by appending one supplied column at
a time. The coefficient space is an iterated product of real lines. -/
namespace PvBQP.Gram
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Coeff : List E → Type
  | [] => Unit
  | _ :: C => ℝ × Coeff C

def synth : (C : List E) → Coeff C → E
  | [], _ => 0
  | v :: C, b => b.1 • v + synth C b.2

def Normal (C : List E) (x : E) (b : Coeff C) :=
  ∀ a : Coeff C, inner ℝ (synth C a) (x - synth C b) = 0

theorem normal_iff (C : List E) (x : E) (b : Coeff C) :
    Normal C x b ↔ ∀ a, inner ℝ (synth C a) (synth C b) = inner ℝ (synth C a) x := by
  constructor
  · intro h a
    have e := h a
    rw [inner_sub_right] at e
    exact (sub_eq_zero.mp e).symm
  · intro h a
    rw [inner_sub_right,h a,sub_self]

theorem subtract (C : List E) (a b : Coeff C) (t : ℝ) :
    ∃ c, synth C c = synth C b - t • synth C a := by
  induction C with
  | nil => exact ⟨(), by simp [synth]⟩
  | cons v C ih =>
    obtain ⟨c,h⟩ := ih a.2 b.2
    refine ⟨(b.1-t*a.1,c),?_⟩
    simp only [synth,h]
    module

/-- A zero residual column is allowed, so C may be singular. -/
theorem solve (C : List E) (x : E) : ∃ b, Normal C x b := by
  induction C generalizing x with
  | nil => exact ⟨(),by intro; simp [synth]⟩
  | cons v C ih =>
    obtain ⟨a,ha⟩ := ih v
    obtain ⟨b,hb⟩ := ih x
    let d := v - synth C a
    let t := inner ℝ d (x - synth C b) / ‖d‖^2
    obtain ⟨c,hc⟩ := subtract C a b t
    have residual : x - synth (v::C) (t,c) = (x - synth C b) - t • d := by
      simp only [synth,hc,d]
      module
    have newDir : inner ℝ d ((x - synth C b) - t • d) = 0 := by
      by_cases h : d = 0
      · rw [h, inner_zero_left]
      · rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        exact sub_eq_zero.mpr (div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr h))).symm
    have old (z : Coeff C) : inner ℝ (synth C z) ((x - synth C b) - t • d) = 0 := by
      rw [inner_sub_right, real_inner_smul_right, hb z]
      have dz : inner ℝ (synth C z) d = 0 := ha z
      rw [dz, mul_zero, sub_zero]
    have added : inner ℝ v ((x - synth C b) - t • d) = 0 := by
      rw [show v = d + synth C a by unfold d; rw [sub_add_cancel]]
      rw [inner_add_left, newDir, old, add_zero]
    refine ⟨(t,c),?_⟩
    intro z
    rw [residual, synth, inner_add_left, real_inner_smul_left, added, old, mul_zero, add_zero]

theorem unique_projection (C : List E) (x : E) (a b : Coeff C)
    (ha : Normal C x a) (hb : Normal C x b) : synth C a = synth C b := by
  have h (z : Coeff C) : inner ℝ (synth C z) (synth C a - synth C b) = 0 := by
    rw [inner_sub_right, (normal_iff _ _ _).mp ha, (normal_iff _ _ _).mp hb, sub_self]
  have e : ‖synth C a - synth C b‖^2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, h, h, sub_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp e))

theorem residual_entry (C : List E) (x y : E) (a b : Coeff C) (hb : Normal C y b) :
    inner ℝ (x - synth C a) (y - synth C b) =
      inner ℝ x y - inner ℝ x (synth C b) := by
  rw [inner_sub_left, hb a, sub_zero, inner_sub_right]

/-- K − HᵀB is positive semidefinite for every solution B. -/
theorem residual_psd {I : Type*} [Fintype I] (C : List E) (x : I → E)
    (b : I → Coeff C) (hb : ∀ i, Normal C (x i) (b i)) (w : I → ℝ) :
    0 ≤ ∑ i, ∑ j, w i * w j *
      (inner ℝ (x i) (x j) - inner ℝ (x i) (synth C (b j))) := by
  have h := sq_nonneg ‖∑ i, w i • (x i - synth C (b i))‖
  rw [← real_inner_self_eq_norm_sq] at h
  simp only [sum_inner, real_inner_smul_left] at h
  simpa only [inner_sum, real_inner_smul_right,
    Finset.mul_sum, fun i j => residual_entry C (x i) (x j) (b i) (b j) (hb j),
    mul_assoc] using h

end
end PvBQP.Gram
