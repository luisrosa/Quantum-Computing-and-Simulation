import Mathlib

/-! M7. Rational cuts of the cube, subproblem joins, and component costs. -/
namespace PvBQP.BooleanSearch
open Finset
variable {I : Type}

/-- A bit in a solution with a zero and a one fixes the position on
any rational line through the constant solution. -/
theorem line_unique (x y : I → ℚ) (bit : ∀ i, y i = 0 ∨ y i = 1)
    (i j : I) (hi : x i = 0) (hj : x j = 1)
    (t : ℚ) (along : ∀ k, y k = 2/5 + t * (x k - 2/5)) : x = y := by
  have a := along i
  have b := along j
  rw [hi] at a
  rw [hj] at b
  have ht : t = 1 := by
    rcases bit i with c|c <;> rcases bit j with d|d <;> linarith
  funext k
  rw [along, ht]
  ring

/-- An equation with total coefficient five forces both values,
even when the last three variables are not distinct. -/
theorem both_bits (x : I → ℚ) (bit : ∀ i, x i = 0 ∨ x i = 1)
    (i j k l : I) (eq : 2*x i + x j + x k + x l = 2) :
    (∃ u, x u = 0) ∧ (∃ v, x v = 1) := by
  constructor
  · by_contra! bad
    have allOne (v : I) := (bit v).resolve_left (bad v)
    norm_num [allOne] at eq
  · by_contra! bad
    have allZero (v : I) := (bit v).resolve_right (bad v)
    norm_num [allZero] at eq

/-- An injective restriction to the free coordinates bounds the total
number of solutions even if all clauses are imposed afterwards. -/
theorem certificate_count {n : ℕ} (S : Finset (I → Bool)) (free : Fin n → I)
    (unique : ∀ x ∈ S, ∀ y ∈ S, (∀ i, x (free i) = y (free i)) → x = y) :
    S.card ≤ 2^n := by
  classical
  let restrict (x : I → Bool) := fun i => x (free i)
  have h : Set.InjOn restrict (S : Set (I → Bool)) := by
    intro x hx y hy same
    exact unique x hx y hy (congrFun same)
  rw [← card_image_of_injOn h]
  simpa using (card_le_univ (S.image restrict))

def Depends (A : Set I) (P : (I → Bool) → Prop) : Prop :=
  ∀ x y, (∀ i ∈ A, x i = y i) → P x → P y

/-- Join two feasible subtrees exactly along the common separator.
The output retains the specified bits on each side. -/
theorem join (A B : Set I) (P Q : (I → Bool) → Prop)
    (pa : Depends A P) (qb : Depends B Q) (x y : I → Bool) (px : P x) (qy : Q y) :
    (∀ i ∈ A ∩ B, x i = y i) ↔
      ∃ z, P z ∧ Q z ∧ (∀ i ∈ A, z i = x i) ∧ (∀ i ∈ B, z i = y i) := by
  classical
  constructor
  · intro agree
    let z := fun i => if i ∈ A then x i else y i
    have xa : ∀ i ∈ A, z i = x i := fun i hi => if_pos hi
    have yb : ∀ i ∈ B, z i = y i := by
      intro i hi
      by_cases h : i ∈ A
      · exact (xa i h).trans (agree i ⟨h,hi⟩)
      · exact if_neg h
    exact ⟨z, pa x z (fun i h => (xa i h).symm) px,
      qb y z (fun i h => (yb i h).symm) qy, xa, yb⟩
  · rintro ⟨z,_,_,za,zb⟩ i hi
    exact (za i hi.1).symm.trans (zb i hi.2)

theorem components {C : Type} (part : I → C) (localTest : C → (I → Bool) → Prop)
    (support : ∀ c, Depends {i | part i = c} (localTest c)) :
    (∃ x, ∀ c, localTest c x) ↔ ∀ c, ∃ x, localTest c x := by
  constructor
  · rintro ⟨x,h⟩ c
    exact ⟨x,h c⟩
  · intro h
    choose x hx using h
    refine ⟨fun i => x (part i) i, fun c => support c (x c) _ ?_ (hx c)⟩
    intro i hi
    change part i = c at hi
    rw [hi]

/-- The two searches are interleaved within each component. -/
theorem racing_bound {C : Type} [Fintype C] (ν w left right : C → ℕ)
    (d b k : ℕ) (bound : ∀ c, min (ν c) (w c) ≤ d)
    (hl : ∀ c, left c ≤ b * 2^(k*ν c)) (hr : ∀ c, right c ≤ b * 2^(k*w c)) :
    ∑ c, 2 * min (left c) (right c) ≤ Fintype.card C * (2 * (b * 2^(k*d))) := by
  have each (c : C) : min (left c) (right c) ≤ b * 2^(k*d) := by
    have scale (n : ℕ) (h : n ≤ d) : b * 2^(k*n) ≤ b * 2^(k*d) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h))
    have h := bound c
    rcases le_total (ν c) (w c) with l|l
    · rw [min_eq_left l] at h
      exact (min_le_left _ _).trans ((hl c).trans (scale _ h))
    · rw [min_eq_right l] at h
      exact (min_le_right _ _).trans ((hr c).trans (scale _ h))
  calc
    _ ≤ ∑ _c : C, 2 * (b * 2^(k*d)) :=
      sum_le_sum fun c _ => Nat.mul_le_mul_left _ (each c)
    _ = _ := by simp

#print axioms components
#print axioms racing_bound
end PvBQP.BooleanSearch
