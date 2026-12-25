import Mathlib

/-!
# M6. The cofactor frame

Use ordered tuples of columns, allowing repetitions. Repetitions give zero
determinant, and each subset of distinct columns occurs once for each
permutation. The frame constant is therefore the number of permutations.
The target row is put first, changing at most a global sign.
-/

namespace PvBQP.Frame

open Matrix Finset Equiv
open scoped Matrix

variable {ι B : Type*} [Fintype ι] [DecidableEq ι] [Fintype B]

/-- Expand the columns of a product independently. -/
theorem expand_product (M : Matrix ι B ℂ) (N : Matrix B ι ℂ) :
    (M * N).det = ∑ p : ι → B, (M.submatrix id p).det * ∏ i, N (p i) i := by
  simp only [Matrix.det_apply', Matrix.mul_apply, prod_univ_sum, Finset.mul_sum,
    Fintype.piFinset_univ, Matrix.submatrix_apply, id_eq, Finset.sum_mul,
    Finset.prod_mul_distrib, mul_assoc]
  rw [Finset.sum_comm]

/-- Rectangular Cauchy–Binet with all orders of each column set. -/
theorem ordered_binet (M : Matrix ι B ℂ) (N : Matrix B ι ℂ) :
    (∑ p : ι → B, (M.submatrix id p).det * (N.submatrix p id).det) =
    (Fintype.card (Equiv.Perm ι) : ℂ) * (M * N).det := by
  have h (σ : Equiv.Perm ι) :
      (∑ p : ι → B, (M.submatrix id p).det *
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, N (p (σ i)) i)) = (M * N).det := by
    rw [expand_product]
    let e : (ι → B) ≃ (ι → B) :=
      { toFun := fun p => p ∘ σ
        invFun := fun p => p ∘ σ.symm
        left_inv := by intro p; funext i; simp
        right_inv := by intro p; funext i; simp }
    apply Fintype.sum_equiv e
    intro p
    have detp : (M.submatrix id (e p)).det =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (M.submatrix id p).det :=
      Matrix.det_permute' σ (M.submatrix id p)
    rw [detp, ← mul_assoc, mul_comm _ (((Equiv.Perm.sign σ : ℤ) : ℂ))]
    rfl
  have dN (p : ι → B) := Matrix.det_apply' (N.submatrix p id)
  simp only [dN, Matrix.submatrix_apply,
    id_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- A Gram determinant is the sum of squared ordered minors, up to multiplicity. -/
theorem gram_minors (A : Matrix ι B ℂ) :
    (∑ p : ι → B, ((‖(A.submatrix id p).det‖^2 : ℝ) : ℂ)) =
      (Fintype.card (Equiv.Perm ι) : ℂ) * (A * Aᴴ).det := by
  rw [← ordered_binet]
  apply Finset.sum_congr rfl
  intro p _
  have e : ((Aᴴ).submatrix p id).det = star (A.submatrix id p).det :=
    Matrix.det_conjTranspose (A.submatrix id p)
  rw [e, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

variable {d : ℕ}

def stack (V : Matrix (Fin d) B ℂ) (w : B → ℂ) : Matrix (Fin (d+1)) B ℂ :=
  Matrix.of fun i j => Fin.cases (w j) (fun k => V k j) i

noncomputable def cofactor (V : Matrix (Fin d) B ℂ) (p : Fin (d+1) → B)
    (j : Fin (d+1)) : ℂ :=
  (-1) ^ j.val * (V.submatrix id (p ∘ j.succAbove)).det

omit [Fintype B] in
theorem contract (V : Matrix (Fin d) B ℂ) (w : B → ℂ) (p : Fin (d+1) → B) :
    (∑ j, cofactor V p j * w (p j)) = ((stack V w).submatrix id p).det := by
  rw [Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro j _
  have h : ((stack V w).submatrix id p).submatrix Fin.succ j.succAbove =
      V.submatrix id (p ∘ j.succAbove) := by
    apply Matrix.ext
    intro i k
    simp [stack]
  rw [h]
  simp only [cofactor, Matrix.submatrix_apply, id_eq, stack, Matrix.of_apply,
    Fin.cases_zero]
  ring

omit [Fintype B] in
theorem kernel (V : Matrix (Fin d) B ℂ) (p : Fin (d+1) → B) (i : Fin d) :
    (∑ j, cofactor V p j * V i (p j)) = 0 := by
  rw [contract]
  apply Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i)
  funext j
  simp [stack]

omit [Fintype B] in
/-- Only the residual u contributes when w-u belongs to the row span. -/
theorem remove_rows (V : Matrix (Fin d) B ℂ) (w u : B → ℂ) (a : Fin d → ℂ)
    (hw : ∀ j, w j = u j + ∑ i, a i * V i j) (p : Fin (d+1) → B) :
    (∑ j, cofactor V p j * w (p j)) = ∑ j, cofactor V p j * u (p j) := by
  simp only [hw, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  have h (i : Fin d) : (∑ j, cofactor V p j * (a i * V i (p j))) = 0 := by
    calc
      _ = a i * ∑ j, cofactor V p j * V i (p j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
      _ = 0 := by rw [kernel, mul_zero]
  simp [h]

/-- Parseval identity on rows. Here u is the component of w perpendicular
to the orthonormal rows of V. Orthogonality is written in both orders. -/
theorem frame_energy (V : Matrix (Fin d) B ℂ) (w u : B → ℂ) (a : Fin d → ℂ)
    (hw : ∀ j, w j = u j + ∑ i, a i * V i j)
    (hv : ∀ i k, (∑ j, V i j * star (V k j)) = if i = k then 1 else 0)
    (hu : ∀ i, (∑ j, u j * star (V i j)) = 0)
    (hu' : ∀ i, (∑ j, V i j * star (u j)) = 0) :
    (∑ p : Fin (d+1) → B, ‖∑ j, cofactor V p j * w (p j)‖^2) =
      (Fintype.card (Equiv.Perm (Fin (d+1))) : ℝ) * ∑ j, ‖u j‖^2 := by
  let b : Fin (d+1) → ℂ := Fin.cases (∑ j, u j * star (u j)) (fun _ => 1)
  have g : stack V u * (stack V u)ᴴ = Matrix.diagonal b := by
    apply Matrix.ext
    intro i k
    cases i using Fin.cases <;> cases k using Fin.cases <;>
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, stack, Matrix.of_apply,
        Fin.cases_zero, Fin.cases_succ, Matrix.diagonal_apply, b, hv, hu, hu'] <;>
      simp
    intro eq
    exact (Fin.succ_ne_zero _ eq.symm).elim
  have t := gram_minors (stack V u)
  rw [g, Matrix.det_diagonal, Fin.prod_univ_succ] at t
  simp only [b, Fin.cases_zero, Fin.cases_succ, Finset.prod_const_one, mul_one,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at t
  simp only [remove_rows V w u a hw]
  simp only [contract]
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast] using t

#print axioms expand_product
#print axioms ordered_binet
#print axioms gram_minors
#print axioms contract
#print axioms kernel
#print axioms remove_rows
#print axioms frame_energy
end PvBQP.Frame
