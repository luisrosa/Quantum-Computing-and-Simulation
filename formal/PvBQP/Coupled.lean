import Mathlib

/-! M2. Ordered commutation, endpoint polarization and reality of
admissible branch phases. -/
namespace PvBQP.Coupled
open Matrix
abbrev K := ZMod 2
variable {I J D : Type} [LinearOrder I]

def upper (G : Matrix I I K) : Matrix I I K :=
  Matrix.of fun i j => if i < j then G j i else 0

def comm (G : Matrix I I K) : Matrix I I K :=
  Matrix.of fun i j => if i < j then G i j + G j i else 0

theorem twice (t : K) : t+t = 0 := (by decide : ∀ x : K, x+x=0) t

theorem ordered (G : Matrix I I K) :
    comm G + G = upper G + (upper G)ᵀ + diagonal G.diag := by
  ext i j
  rcases lt_trichotomy i j with h|h|h
  · simp [comm, upper, h, h.ne, not_lt.mpr h.le, add_right_comm, twice]
  · subst j
    simp [comm, upper]
  · simp [comm, upper, h, h.ne.symm, not_lt.mpr h.le]

variable [Fintype I] [Fintype J]

theorem restrict (A Z : Matrix J I K) (N : Matrix I D K) (directions : A*N = 0) :
    Nᵀ * (1 + comm (Aᵀ*Z) + Aᵀ*Z) * N = Nᵀ * (1 + comm (Aᵀ*Z)) * N := by
  have kill : Nᵀ*Aᵀ = 0 := by rw [← transpose_mul, directions, transpose_zero]
  rw [Matrix.mul_add,← Matrix.mul_assoc Nᵀ Aᵀ,kill,Matrix.zero_mul,add_zero]

theorem pattern_square (G : Matrix I I K) (b : I → K) :
    b ⬝ᵥ ((comm G) *ᵥ b) + b ⬝ᵥ (G *ᵥ b) = G.diag ⬝ᵥ b := by
  rw [← dotProduct_add,← add_mulVec,ordered,add_mulVec,add_mulVec,
    dotProduct_add,dotProduct_add,mulVec_transpose,
    dotProduct_comm b (b ᵥ* upper G),← dotProduct_mulVec,twice,zero_add]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [mulVec_diagonal]
  exact (by decide : ∀ x y : K, x * (y*x) = y*x) _ _

theorem endpoint (A Z : Matrix J I K) (b : I → K) (u z : J → K) (ok : A *ᵥ b = u) :
    b ⬝ᵥ ((1 : I → K) + (Aᵀ *ᵥ z + Zᵀ *ᵥ u) + comm (Aᵀ*Z) *ᵥ b) =
      u ⬝ᵥ z + (1 + (Aᵀ*Z).diag) ⬝ᵥ b := by
  have h := pattern_square (Aᵀ*Z) b
  rw [← mulVec_mulVec, dotProduct_mulVec b Aᵀ,vecMul_transpose,ok,
    dotProduct_comm u (Z *ᵥ b)] at h
  rw [dotProduct_add,dotProduct_add,dotProduct_add,add_dotProduct,
    dotProduct_mulVec b Aᵀ,vecMul_transpose,ok,dotProduct_mulVec b Zᵀ,vecMul_transpose,
    dotProduct_comm b 1,← h]
  abel

#print axioms endpoint
end PvBQP.Coupled
