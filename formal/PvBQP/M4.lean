import Mathlib

/-! M4. Cancellation on a quadratic fiber and optimal dyadic ticket depth. -/
namespace PvBQP.M4
open Finset

variable {K : Type} [AddCommGroup K] [Fintype K]

theorem translate (f : K → ℤ) (h : K) : ∑ x, f (x + h) = ∑ x, f x := by
  exact Equiv.sum_comp (Equiv.addRight h) f

/-- Orthogonality of a nontrivial sign character by a single translation. -/
theorem cancel (f : K → ℤ) (h : K) (flip : ∀ x, f (x + h) = -f x) :
    ∑ x, f x = 0 := by
  have H := translate f h
  simp only [flip, sum_neg_distrib] at H
  omega

/-- q is the sign of the centered quadratic, B the sign of its polar form.
The right side is |K| times the cardinality of the radical, or zero.
The radical is enumerated by the last indicator sum. -/
theorem quadratic_fiber (q : K → ℤ) (B : K → K → ℤ)
    (sign : ∀ x, q x ^ 2 = 1)
    (polar : ∀ x h, q (x + h) = q x * q h * B x h)
    (charB : ∀ x y h, B (x + y) h = B x h * B y h)
    (unitB : ∀ x h, B x h = 1 ∨ B x h = -1)
    (rad : K → Prop) [DecidablePred rad] (defrad : ∀ h, rad h ↔ ∀ x, B x h = 1)
    (good : Prop) [Decidable good] (defgood : good ↔ ∀ h, rad h → q h = 1) :
    (∑ x, q x) ^ 2 =
      if good then (Fintype.card K : ℤ) * ∑ h, (if rad h then (1 : ℤ) else 0)
      else 0 := by
  classical
  by_cases hg : good
  · rw [if_pos hg]
    have inner (h : K) : ∑ x, q x * q (x+h) =
        (Fintype.card K : ℤ) * (if rad h then (1 : ℤ) else 0) := by
      by_cases rh : rad h
      · have hh (x : K) : q x * q (x+h) = 1 := by
          rw [polar, defgood.mp hg h rh, (defrad h).mp rh x, mul_one, mul_one, ← pow_two, sign]
        simp [rh, hh]
      · have bad : ¬ ∀ x, B x h = 1 := fun H => rh ((defrad h).mpr H)
        obtain ⟨y, hy⟩ := not_forall.mp bad
        have byh := (unitB y h).resolve_left hy
        have hz : ∑ x, B x h = 0 := by
          apply cancel (fun x => B x h) y
          intro x
          simp [charB x y h, byh]
        have hh (x : K) : q x * q (x+h) = q h * B x h := by
          rw [polar, ← mul_assoc, ← mul_assoc, ← pow_two, sign, one_mul]
        simp only [hh, ← mul_sum, hz, if_neg rh, mul_zero]
    calc
      _ = ∑ x, q x * (∑ h, q (x + h)) := by
        have reindex (x : K) : ∑ h, q (x+h) = ∑ h, q h := by
          rw [← translate q x]
          exact sum_congr rfl (fun h _ => congrArg q (add_comm x h))
        simp only [reindex, pow_two, ← sum_mul]
      _ = ∑ h, ∑ x, q x * q (x+h) := by
        simp only [mul_sum]
        exact Finset.sum_comm
      _ = _ := by simp only [inner, mul_sum]
  · rw [if_neg hg]
    have bad := mt defgood.mpr hg
    push Not at bad
    obtain ⟨h, rh, nh⟩ := bad
    have neg : q h = -1 := by
      have e : (q h - 1) * (q h + 1) = 0 := by nlinarith [sign h]
      rcases mul_eq_zero.mp e with e | e <;> omega
    have zero : ∑ x, q x = 0 := by
      apply cancel q h
      intro x
      simp [polar x h, neg, (defrad h).mp rh x]
    rw [zero]
    norm_num

/-- A b-bit sampler has counts n. If all counts share a power of two
and one count equals it, division gives the exact smallest ticket depth. -/
theorem ticket_depth {Z : Type} [Fintype Z] (n : Z → ℕ) (b t : ℕ)
    (ht : t ≤ b) (total : ∑ z, n z = 2 ^ b)
    (divides : ∀ z, 2 ^ t ∣ n z) (hit : ∃ z, n z = 2 ^ t) :
    (∃ m : Z → ℕ, (∑ z, m z = 2 ^ (b-t)) ∧ ∀ z, n z = 2 ^ t * m z) ∧
    ∀ (k : ℕ) (u : Z → ℕ), (∀ z, n z * 2 ^ k = u z * 2 ^ b) → b-t ≤ k := by
  constructor
  · choose m hm using divides
    refine ⟨m, ?_, hm⟩
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ t by positivity)
    rw [mul_sum, ← pow_add, Nat.add_sub_of_le ht, ← total]
    exact sum_congr rfl (fun z _ => (hm z).symm)
  · intro k u equal
    obtain ⟨z, hz⟩ := hit
    have eq := equal z
    rw [hz, ← pow_add] at eq
    have nz : u z ≠ 0 := by
      intro h
      rw [h, zero_mul] at eq
      exact (by positivity : (0 : ℕ) < 2 ^ (t+k)).ne' eq
    have le : (2 : ℕ) ^ b ≤ 2 ^ (t+k) := by
      rw [eq]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero nz)
    have hb : b ≤ t+k := by
      by_contra! h
      exact (not_lt_of_ge le) (pow_lt_pow_right₀ (by decide : (1 : ℕ) < 2) h)
    omega

/-- Expand the exceptional tests in characters while leaving every
boundary value fixed. No restriction is imposed on how the boundary
enters the phase, test vector or support. -/
theorem open_expansion {X U : Type} [Fintype X]
    (χ : K → K → ℤ) (zero : ∀ l, χ 0 l = 1)
    (add : ∀ t l m, χ t (l + m) = χ t l * χ t m)
    (detect : ∀ t, t ≠ 0 → ∃ m, χ t m = -1)
    (f : X → U → ℤ) (tests : X → U → K) (u : U) [DecidableEq K] :
    (Fintype.card K : ℤ) * (∑ x, if tests x u = 0 then f x u else 0) =
      ∑ l, ∑ x, f x u * χ (tests x u) l := by
  have orth (t : K) : (∑ l, χ t l) = if t = 0 then (Fintype.card K : ℤ) else 0 := by
    by_cases h : t = 0
    · simp [h, zero]
    · rw [if_neg h]
      obtain ⟨m, hm⟩ := detect t h
      apply cancel (χ t) m
      intro l
      rw [add, hm, mul_neg_one]
  rw [mul_sum, Finset.sum_comm]
  refine sum_congr rfl ?_
  intro x _
  rw [← mul_sum, orth]
  split <;> simp [mul_comm]

#print axioms open_expansion
#print axioms quadratic_fiber
#print axioms ticket_depth
end PvBQP.M4
