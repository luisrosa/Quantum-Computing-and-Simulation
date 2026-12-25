import Mathlib

/-! M1 and M4. The cube permutation, its component radicals, and
transport of a constrained sum to a single free image variable. -/
namespace PvBQP.OddField

open Finset
variable {F : Type} [Field F] [Fintype F] {m : ℕ}

theorem exponent (odd : Odd m) : ∃ d : ℕ, 3*d+1 = 2*2^m := by
  obtain ⟨k,rfl⟩ := odd
  induction k with
  | zero => exact ⟨1,rfl⟩
  | succ k ih =>
    obtain ⟨d,e⟩ := ih
    refine ⟨4*d+1,?_⟩
    calc
      _ = 4*(3*d+1) := by ring
      _ = 2*2^(2*(k+1)+1) := by
        rw [e,show 2*(k+1)+1 = 2*k+1+2 by omega,pow_add (2:ℕ) (2*k+1) 2]
        ring

theorem cube_bijective (card : Fintype.card F = 2^m) (odd : Odd m) :
    Function.Bijective (fun x : F => x^3) := by
  obtain ⟨d,ed⟩ := exponent odd
  have eq (x : F) : (x^3)^d = x := by
    by_cases h : x = 0
    · subst x
      have hn : d ≠ 0 := by omega
      simp [hn]
    apply mul_right_cancel₀ h
    rw [← pow_mul,← pow_succ,ed,mul_comm 2 (2^m),pow_mul,← card,FiniteField.pow_card,pow_two]
  refine ⟨fun x y e => (eq x).symm.trans ((congrArg (fun z : F => z^d) e).trans (eq y)), fun x => ⟨x^d,?_⟩⟩
  change (x^d)^3 = x
  rw [← pow_mul,mul_comm d 3,pow_mul]
  exact eq x

variable [CharP F 2]

omit [Fintype F] in
theorem cancel (x : F) : x+x = 0 := by
  rw [← two_mul,show (2:F) = 0 by simpa using (CharP.cast_eq_zero F 2),zero_mul]

omit [Fintype F] in
theorem square (x y : F) : (x+y)^2 = x^2+y^2 := by
  rw [add_sq,show (2:F) = 0 by simpa using (CharP.cast_eq_zero F 2),zero_mul,zero_mul,add_zero]

omit [Fintype F] in
theorem polar (x y : F) : (x+y)^3 = x^3+y^3+x^2*y+x*y^2 := by
  rw [pow_succ,square]
  ring

omit [Fintype F] in
theorem plane (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) (different : x ≠ y) :
    (x+y)^3 ≠ x^3+y^3 := by
  intro e
  have h : x*y*(x+y) = 0 := by linear_combination e - polar x y
  have z := (mul_eq_zero.mp h).resolve_left (mul_ne_zero hx hy)
  exact different (add_right_cancel (z.trans (cancel y).symm))

theorem radical (tr : F →+ ZMod 2) (sq : ∀ x, tr (x^2) = tr x)
    (nd : ∀ a, (∀ x, tr (a*x) = 0) → a = 0) (a : F) (ha : a ≠ 0) (y : F) :
    (∀ x, tr (a*(x^2*y + x*y^2)) = 0) ↔ y = 0 ∨ y^3 = a⁻¹ := by
  have reduce (x : F) : tr (a*(x^2*y + x*y^2)) = tr ((a*y*(1+a*y^3))*x^2) := by
    rw [mul_add,map_add,← sq (a*(x*y^2)),← map_add]
    congr 1
    ring
  have allsq : Function.Surjective (fun x : F => x^2) := by
    apply Finite.injective_iff_surjective.mp
    intro x z same
    have e : (x+z)^2 = 0 := by rw [square,show x^2 = z^2 from same,cancel]
    exact add_right_cancel ((sq_eq_zero_iff.mp e).trans (cancel z).symm)
  simp only [reduce]
  constructor
  · intro h
    have e : a*y*(1+a*y^3) = 0 := by
      apply nd
      intro u
      obtain ⟨x,rfl⟩ := allsq u
      exact h x
    rcases mul_eq_zero.mp e with z|z
    · exact .inl ((mul_eq_zero.mp z).resolve_left ha)
    · right
      have g : a*y^3 = 1 := add_left_cancel (z.trans (cancel 1).symm)
      exact mul_left_cancel₀ ha (g.trans (mul_inv_cancel₀ ha).symm)
  · rintro (rfl|h) x
    · simp
    · rw [h,mul_inv_cancel₀ ha,cancel,mul_zero,zero_mul,map_zero]

theorem transport [DecidableEq F] (G H : F → F) (g : Function.Bijective G)
    (h : Function.Bijective H) (a : F) (Q R : F → F → ℝ) (pass : F → F → Prop)
    [∀ x, DecidablePred (pass x)] (tests : ∀ x y, pass x y ↔ G x + H y + a = 0)
    (phase : ∀ x y, Q x y = R (G x) (H y)) :
    (∑ x, ∑ y, if pass x y then Q x y else 0) = ∑ u, R u (u+a) := by
  have valid (x y : F) : pass x y ↔ H y = G x + a := by
    rw [tests,add_right_comm]
    exact ⟨fun e => add_left_cancel (e.trans (cancel _).symm),fun e => by rw [e,cancel]⟩
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.ofBijective G g) (fun u => R u (u+a)))
  refine sum_congr rfl fun x _ => ?_
  simp only [valid,phase]
  refine Eq.trans (Equiv.sum_comp (Equiv.ofBijective H h)
    (fun v => if v = G x + a then R (G x) v else 0)) ?_
  simp

#print axioms cube_bijective
#print axioms radical
#print axioms transport
end PvBQP.OddField
