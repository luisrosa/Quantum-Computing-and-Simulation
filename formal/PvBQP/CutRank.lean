import Mathlib

/-! M2. Exact cut rank in syndrome and character coordinates. -/
namespace PvBQP.CutRank
open Finset
variable {K I S Y P : Type} [Field K] [CharZero K] [DecidableEq I]
  [Fintype I] [Fintype S] [Fintype Y] [AddCommGroup Y]

/-- A state specifies a syndrome and a sign character of the future kernel.
The common phase of the future word is included in its weight. -/
structure Chart (D : S → I) (χ : S → Y → K) : Prop where
  sign : ∀ s y, χ s y * χ s y = 1
  add : ∀ s y z, χ s (y+z) = χ s y * χ s z
  distinct : ∀ s t, s ≠ t → D s = D t → ∃ y, χ s y * χ t y = -1

variable {D : S → I} {χ : S → Y → K}

def row (D : S → I) (χ : S → Y → K) (s : S) (x : I × Y) : K :=
  if D s = x.1 then χ s x.2 else 0

omit [Fintype S] in
theorem orthogonal (c : Chart D χ) (s t : S) [DecidableEq S] :
    (∑ x, row D χ s x * row D χ t x) =
    (if s = t then (Fintype.card Y : K) else 0) := by
  rw [Fintype.sum_prod_type, sum_eq_single (D s)]
  · by_cases h : s = t
    · subst t
      simp [row, c.sign]
    rw [if_neg h]
    by_cases d : D s = D t
    · simp only [row, d, if_true]
      obtain ⟨z,hz⟩ := c.distinct s t h d
      have e : (∑ y, χ s y * χ t y) = (-1 : K) * ∑ y, χ s y * χ t y := by
        calc
          _ = ∑ y, χ s (z+y) * χ t (z+y) :=
            (Equiv.sum_comp (Equiv.addLeft z) (fun y => χ s y * χ t y)).symm
          _ = _ := by
            rw [mul_sum]
            refine sum_congr rfl fun y _ => ?_
            rw [c.add,c.add,← hz]
            ring
      linear_combination (1/2 : K)*e
    · simp [row, Ne.symm d]
  · intro i _ hi
    simp [row, Ne.symm hi]
  · simp

def tensor (D : S → I) (χ : S → Y → K) (state : P → S)
    (a : P → K) (b : I × Y → K) : Matrix P (I × Y) K :=
  Matrix.of fun p x => a p * row D χ (state p) x * b x

omit [CharZero K] [AddCommGroup Y] in
theorem upper (state : P → S) (a : P → K) (b : I × Y → K) :
    (tensor D χ state a b).rank ≤ Fintype.card S := by
  classical
  let A : Matrix P S K := Matrix.of fun p s => if state p = s then a p else 0
  let B : Matrix S (I × Y) K := Matrix.of fun s x => row D χ s x * b x
  have eq : tensor D χ state a b = A * B := by
    ext p x
    simp [tensor,Matrix.mul_apply,A,B,ite_mul,mul_assoc]
  rw [eq]
  exact (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width

/-- Pick one live prefix of each state. Dividing out both weights leaves
an orthogonal family, giving a right inverse of the selected rows. -/
theorem exact_rank (c : Chart D χ) (state : P → S) (a : P → K) (b : I × Y → K)
    (live : ∀ s, ∃ p, state p = s ∧ a p ≠ 0) (nz : ∀ x, b x ≠ 0) :
    (tensor D χ state a b).rank = Fintype.card S := by
  classical
  choose p hp ha using live
  let T : Matrix P (I × Y) K := tensor D χ state a b
  let A := T.submatrix p id
  let B : Matrix (I × Y) S K := Matrix.of fun x t =>
    row D χ t x / b x / a (p t) / (Fintype.card Y : K)
  have mul : A * B = 1 := by
    ext s t
    have entry (x : I × Y) : A s x * B x t =
        a (p s) * (row D χ s x * row D χ t x) / a (p t) / (Fintype.card Y : K) := by
      change a (p s) * row D χ (state (p s)) x * b x *
        (row D χ t x / b x / a (p t) / (Fintype.card Y : K)) = _
      rw [hp]
      have ne := nz x
      have ht := ha t
      have ny : (Fintype.card Y : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [entry, ← sum_div, ← mul_sum, orthogonal c]
    by_cases h : s = t
    · subst t
      rw [if_pos rfl,if_pos rfl]
      have hs := ha s
      have ny : (Fintype.card Y : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp
    · simp [h]
  refine le_antisymm (upper state a b) ?_
  have lower := Matrix.rank_mul_le_left A B
  rw [mul, Matrix.rank_one] at lower
  exact lower.trans (Matrix.rank_submatrix_le T p id)

theorem minimal {Z : Type} [Fintype Z] (c : Chart D χ) (state : P → S)
    (a : P → K) (b : I × Y → K) (live : ∀ s, ∃ p, state p = s ∧ a p ≠ 0)
    (nz : ∀ x, b x ≠ 0) (A : Matrix P Z K) (B : Matrix Z (I × Y) K)
    (factor : tensor D χ state a b = A * B) : Fintype.card S ≤ Fintype.card Z := by
  rw [← exact_rank c state a b live nz, factor]
  exact (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width

#print axioms exact_rank
#print axioms minimal
end PvBQP.CutRank
