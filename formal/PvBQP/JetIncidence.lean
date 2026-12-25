import Mathlib

/-! M3. Raw Clifford incidence by injectively labelling a hit by an integer
in a half-open interval. For a negative frequency we negate both terms of
the angle, which does not change integrality. -/
namespace PvBQP.JetIncidence
open Finset
variable {M : ℕ}

noncomputable def value (α : ℝ) (n : ℕ) (j : Fin M) :=
  α + n * ((j.val : ℝ) + 1/2) / M

def Hit (α : ℝ) (n : ℕ) (j : Fin M) := ∃ k : ℤ, value α n j = k

/-- n is eight times the absolute frequency. -/
theorem hit_count (α : ℝ) (n : ℕ) (off : ∀ k : ℤ, α ≠ k)
    (S : Finset (Fin M)) (hits : ∀ j ∈ S, Hit α n j) :
    S.card ≤ n := by
  by_cases z : n = 0
  · have empty : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨k,hk⟩ := hits j hj
      exact off k (by simpa [value, z] using hk)
    simp [empty]
  have pos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero z
  let A : ℤ := ⌈α⌉
  let f : Fin M → ℤ := fun j => ⌈value α n j⌉
  have eq (j : Fin M) (hj : j ∈ S) : (f j : ℝ) = value α n j := by
    obtain ⟨k,hk⟩ := hits j hj
    simp [f, hk]
  have inj : Set.InjOn f ↑S := by
    intro j hj k hk same
    have h : value α n j = value α n k := by rw [← eq j hj, ← eq k hk, same]
    have m : (0 : ℝ) < M := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
    unfold value at h
    have t := add_left_cancel h
    have u := congrArg (fun a : ℝ => a * (M : ℝ)) t
    rw [div_mul_cancel₀ _ m.ne', div_mul_cancel₀ _ m.ne'] at u
    have b := mul_left_cancel₀ pos.ne' u
    apply Fin.ext
    exact_mod_cast add_right_cancel b
  have limits (j : Fin M) (hj : j ∈ S) : f j ∈ Ico A (A + n) := by
    have m : (0 : ℝ) < M := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
    rw [mem_Ico]
    constructor
    · apply Int.ceil_le.mpr
      rw [eq j hj]
      unfold value
      exact le_add_of_nonneg_right (by positivity)
    · have a : α ≤ (A : ℝ) := Int.le_ceil _
      have bound : (j.val : ℝ) + 1 ≤ M := by exact_mod_cast (Nat.succ_le_of_lt j.isLt)
      have lt : (f j : ℝ) < (A : ℝ) + n := by
        rw [eq j hj]
        unfold value
        apply add_lt_add_of_le_of_lt a
        apply (div_lt_iff₀ m).mpr
        exact mul_lt_mul_of_pos_left (by linarith) pos
      exact_mod_cast lt
  have h := card_le_card_of_injOn f limits inj
  simpa using h

/-- Count surviving defects over a set of successful anchors, with no
assumption on which defects survive at different anchors. -/
theorem incidence {I : Type} [Fintype I] (angle : I → ℝ) (freq : I → ℕ)
    (off : ∀ i (k : ℤ), angle i ≠ k)
    (S : Finset (Fin M)) (k : ℕ)
    (H : Fin M → I → ℕ)
    (indicator : ∀ j i, H j i = 1 ↔ Hit (angle i) (8*freq i) j)
    (bits : ∀ j i, H j i = 0 ∨ H j i = 1)
    (success : ∀ j ∈ S, Fintype.card I ≤ k + ∑ i, H j i) :
    S.card * (Fintype.card I - k) ≤ 8 * ∑ i, freq i := by
  classical
  calc
    _ = ∑ _j ∈ S, (Fintype.card I - k) := by simp
    _ ≤ ∑ j ∈ S, ∑ i, H j i := by
      exact sum_le_sum fun j hj => by have h := success j hj; omega
    _ = ∑ i, ∑ j ∈ S, H j i := sum_comm
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      let T := S.filter (fun j => H j i = 1)
      have count : ∑ j ∈ S, H j i = T.card := by
        calc
          _ = ∑ j ∈ S, if H j i = 1 then 1 else 0 := by
            apply sum_congr rfl
            intro j _
            rcases bits j i with e | e <;> simp [e]
          _ = _ := by simp [T]
      rw [count]
      apply hit_count (angle i) _ (off i)
      intro j hj
      exact (indicator j i).mp (mem_filter.mp hj).2

theorem full_grid (m k D M r : ℕ)
    (cover : 2*D+1 ≤ M*(r+1)) (count : M*(m-k) ≤ 4*D) :
    m-k < 2*(r+1) := by
  by_contra! bad
  have h := Nat.mul_le_mul_left M bad
  nlinarith

#print axioms hit_count
#print axioms incidence
#print axioms full_grid
end PvBQP.JetIncidence
