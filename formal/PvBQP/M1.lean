import Mathlib

/-! The balanced reduction in shear coordinates (a,b,z) ↦ (a+b,b,z).
    B is the image coordinate and Z the residual parameter. The proof
    works for any finite abelian B supporting the stated sign reversal. -/
namespace PvBQP.M1

variable {B Z : Type} [Fintype B] [AddCommGroup B] [Fintype Z]

def Reverses (F : Z → B → B → ℝ) : Prop :=
  ∀ z b a, b ≠ 0 → F z b (a + b) = -F z b a

noncomputable def corr (F : Z → B → B → ℝ) (s : Z → Z) (d : B) : ℝ :=
  ∑ z, ∑ b, ∑ a, F z b a * F (s z) b (a + d)

def Balanced (F : Z → B → B → ℝ) : Prop :=
  ∀ d : B, d ≠ 0 → corr F id d = 0

variable {F : Z → B → B → ℝ}

omit [Fintype Z] in
theorem off_fixed (rev : Reverses F) (z : Z) {b : B} (hb : b ≠ 0) :
    ∑ a, F z b a = 0 := by
  have e : (∑ a, F z b (a + b)) = ∑ a, F z b a :=
    Equiv.sum_comp (Equiv.addRight b) (F z b)
  simp only [fun a => rev z b a hb, Finset.sum_neg_distrib] at e
  linarith

/-- Sum over every displacement in B before using the balance equations. -/
theorem fixed_corr (rev : Reverses F) (s : Z → Z) :
    ∑ d, corr F s d =
      ∑ z, ∑ a, ∑ c, F z 0 a * F (s z) 0 c := by
  classical
  unfold corr
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem (0 : B) (Finset.mem_univ _)]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    exact Equiv.sum_comp (Equiv.addLeft a) (fun c => F z 0 a * F (s z) 0 c)
  · intro b _ hb
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro a _
    rw [← Finset.mul_sum]
    have e : (∑ d, F (s z) b (a + d)) = ∑ c, F (s z) b c :=
      Equiv.sum_comp (Equiv.addLeft a) (F (s z) b)
    rw [e, off_fixed rev _ hb, mul_zero]

private theorem tight {I : Type} [Fintype I] (f g : I → ℝ)
    (le : ∀ i, f i ≤ g i) (eq : ∑ i, f i = ∑ i, g i) (i : I) : f i = g i := by
  by_contra ne
  exact (Finset.sum_lt_sum (s := Finset.univ) (fun j _ => le j)
    ⟨i, Finset.mem_univ _, lt_of_le_of_ne (le i) ne⟩).ne eq

/-- Balance forces coherence on each fixed coset, without assuming it. -/
theorem coherent (sgn : ∀ z b a, F z b a = 1 ∨ F z b a = -1)
    (rev : Reverses F) (bal : Balanced F) (z : Z) (a : B) :
    F z 0 a = F z 0 0 := by
  classical
  have diag : ∀ z b a, F z b a * F z b a = 1 := by
    intro z b a
    rcases sgn z b a with h | h <;> rw [h] <;> norm_num
  have total : (∑ z, ∑ a, ∑ c, F z 0 a * F z 0 c) =
      ∑ _z : Z, ∑ _a : B, ∑ _c : B, (1 : ℝ) := by
    have e := fixed_corr rev id
    rw [Finset.sum_eq_single_of_mem (0 : B) (Finset.mem_univ _)
      (fun d _ hd => bal d hd)] at e
    simpa only [corr, id_eq, add_zero, diag] using e.symm
  have one (x : Z) (b c : B) : F x 0 b * F x 0 c ≤ 1 := by
    rcases sgn x 0 b with hb | hb <;> rcases sgn x 0 c with hc | hc <;>
      rw [hb, hc] <;> norm_num
  have row (x : Z) (b : B) := Finset.sum_le_sum (s := Finset.univ)
    (fun c _ => one x b c)
  have atZ := tight _ _ (fun x => Finset.sum_le_sum (s := Finset.univ)
    (fun b _ => row x b)) total z
  have atA := tight _ _ (row z) atZ a
  have eq := tight _ _ (one z a) atA 0
  rcases sgn z 0 a with h | h <;> rw [h] at eq ⊢ <;> linarith

/-- A nontrivial residual displacement s has zero correlation downstairs
    if each of its lifts, obtained by varying d, has zero correlation. -/
theorem quotient_balance (sgn : ∀ z b a, F z b a = 1 ∨ F z b a = -1)
    (rev : Reverses F) (bal : Balanced F) (s : Z → Z)
    (lift : ∀ d, corr F s d = 0) : ∑ z, F z 0 0 * F (s z) 0 0 = 0 := by
  have e := fixed_corr rev s
  have fiber (z : Z) : (∑ a, ∑ c, F z 0 a * F (s z) 0 c) =
      (Fintype.card B : ℝ)^2 * (F z 0 0 * F (s z) 0 0) := by
    calc
      _ = ∑ _a : B, ∑ _c : B, F z 0 0 * F (s z) 0 0 := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro c _
        rw [coherent sgn rev bal z a, coherent sgn rev bal (s z) c]
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  simp only [lift, Finset.sum_const_zero, fiber] at e
  simp only [← Finset.mul_sum] at e
  have pos : 0 < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos
  exact (mul_eq_zero.mp e.symm).resolve_left (by positivity)

/-- For an endpoint y use w z b = 1[π(z,b) = y]. The large normalizer
    is |B| times the quotient normalizer n, as the shear removes two copies
    of B. This identity holds for any endpoint test and normalizer. -/
theorem quotient_amplitude (sgn : ∀ z b a, F z b a = 1 ∨ F z b a = -1)
    (rev : Reverses F) (bal : Balanced F) (w : Z → B → ℝ) (n : ℝ) :
    (∑ z, ∑ b, w z b * ∑ a, F z b a) / ((Fintype.card B : ℝ) * n) =
    (∑ z, w z 0 * F z 0 0) / n := by
  classical
  have fiber (z : Z) : (∑ b, w z b * ∑ a, F z b a) =
      (Fintype.card B : ℝ) * (w z 0 * F z 0 0) := by
    rw [Finset.sum_eq_single_of_mem (0 : B) (Finset.mem_univ _)]
    · have e : (∑ a, F z 0 a) = ∑ _a : B, F z 0 0 :=
        Finset.sum_congr rfl (fun a _ => coherent sgn rev bal z a)
      rw [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    · intro b _ hb
      rw [off_fixed rev _ hb, mul_zero]
  have pos : 0 < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [fiber, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ pos.ne'

#print axioms coherent
#print axioms quotient_balance
#print axioms quotient_amplitude
end PvBQP.M1
