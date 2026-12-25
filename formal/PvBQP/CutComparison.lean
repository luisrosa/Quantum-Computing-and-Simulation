import Mathlib

/-! M2. Across a cut the nonsymmetric interpolation already suffices.
The bound charges r for the interpolation and one per touched coordinate. -/
namespace PvBQP.CutComparison
open Matrix Finset Module
variable {K I J R : Type} [Field K] [Fintype I] [Fintype J] [Fintype R]

omit [Fintype I] in
theorem subadd (A B : Matrix I J K) : (A+B).rank ≤ A.rank + B.rank := by
  let U := LinearMap.range A.mulVecLin
  let W := LinearMap.range B.mulVecLin
  have sub : LinearMap.range (A+B).mulVecLin ≤ U ⊔ W := by
    rintro _ ⟨x,rfl⟩
    exact Submodule.mem_sup.mpr ⟨A.mulVecLin x,⟨x,rfl⟩,B.mulVecLin x,⟨x,rfl⟩,
      (Matrix.add_mulVec A B x).symm⟩
  have h := Submodule.finrank_mono sub
  have eq := Submodule.finrank_sup_add_finrank_inf_eq U W
  change finrank K (LinearMap.range (A+B).mulVecLin) ≤ finrank K U + finrank K W
  omega

theorem restore (D L : Matrix I J K) (X : Finset I) (Y : Finset J)
    (agree : ∀ i j, i ∉ X → j ∉ Y → D i j = L i j) :
    D.rank ≤ L.rank + (X.card + Y.card) := by
  classical
  let A : Matrix I J K := Matrix.of fun i j => if i ∈ X then D i j - L i j else 0
  let B : Matrix I J K := D - L - A
  have ra : A.rank ≤ X.card := by
    apply Matrix.rank_le_card_of_support_subset
    intro i h
    by_contra hi
    change i ∉ X at hi
    apply h
    funext j
    change A i j = 0
    simp [A,hi]
  have rb : B.rank ≤ Y.card := by
    rw [← Matrix.rank_transpose]
    apply Matrix.rank_le_card_of_support_subset
    intro j h
    by_contra hj
    apply h
    funext i
    change B i j = 0
    by_cases hi : i ∈ X
    · simp [A,B,hi]
    · simp [A,B,hi,agree i j hi hj]
  have e : D = L + (A+B) := by unfold B; abel
  rw [e]
  exact (subadd L (A+B)).trans (add_le_add le_rfl ((subadd A B).trans
    (Nat.add_le_add ra rb)))

theorem compare (D : Matrix I J K) (M : Matrix I R K) (N : Matrix R J K)
    (X : Finset I) (Y : Finset J) (k : ℕ)
    (used : X.card + Y.card ≤ 2 * k * Fintype.card R)
    (agree : ∀ i j, i ∉ X → j ∉ Y → D i j = (M*N) i j) :
    D.rank ≤ (2*k+1) * Fintype.card R := by
  have h := restore D (M*N) X Y agree
  have low := (Matrix.rank_mul_le_left M N).trans M.rank_le_card_width
  rw [add_mul,one_mul]
  omega

omit [Fintype I] in
theorem minor (D : Matrix I J K) (row : R → I) (col : R → J) [DecidableEq R]
    (unit : IsUnit (D.submatrix row col)) : Fintype.card R ≤ D.rank := by
  have h := Matrix.rank_submatrix_le D row col
  rwa [Matrix.rank_of_isUnit _ unit] at h

#print axioms compare
end PvBQP.CutComparison
