import PvBQP.QuadJoint

/-! M1. Exact coarse counting with only positive surviving histories.
Inputs are retained. Chronological gate equations are causal functions
of the preceding target records. -/
namespace PvBQP.AffPositive
open Finset PvBQP.AffRank PvBQP.QuadJoint PvBQP.QuadLaw

variable {n : ℕ}
abbrev Word (n : ℕ) := Fin n → Bit

def run (step : Word n → Word n) : ℕ → Word n
  | 0 => 0
  | k+1 => step (run step k)

/-- Synchronous evaluation fixes the first k chronological records
after k rounds, starting from any initial guesses. -/
theorem causal (step : Word n → Word n)
    (past : ∀ (i : Fin n) (u v : Word n), (∀ j : Fin n, j.val < i.val → u j = v j) → step u i = step v i) :
    ∀ s, s + step s = 0 ↔ s = run step n := by
  have stable (k l : ℕ) (le : k ≤ l) (i : Fin n) (hi : i.val < k) :
      run step k i = run step l i := by
    induction k generalizing l i with
    | zero => omega
    | succ k ih =>
      cases l with
      | zero => omega
      | succ l =>
        rw [run,run]
        exact past _ _ _ (fun j hj => ih l (by omega) j (by omega))
  intro s
  constructor
  · intro h
    have fixed : s = step s := by
      funext i
      have z : s i + step s i = 0 := congrFun h i
      exact add_right_cancel (z.trans (twice _).symm)
    have forced (k : ℕ) (i : Fin n) (hi : i.val < k) : s i = run step k i := by
      induction k generalizing i with
      | zero => omega
      | succ k ih =>
        rw [run]
        exact (congrFun fixed i).trans (past _ _ _ (fun j hj => ih j (by omega)))
    exact funext (fun i => forced n i i.isLt)
  · rintro rfl
    funext i
    change run step n i + run step (n+1) i = 0
    rw [← stable n (n+1) (by omega) i i.isLt,twice]

def bump (q : Word n) : Word n :=
  let S := univ.filter (fun i => q i ≠ 0)
  if h : S.Nonempty then fun j => if j = S.min' h then 1 else 0 else 0

theorem first (q : Word n) (bad : q ≠ 0) : dot q (bump q) = 1 := by
  let S := univ.filter (fun i => q i ≠ 0)
  have h : S.Nonempty := by
    by_contra hn
    apply bad
    funext i
    by_contra ne
    exact hn ⟨i,mem_filter.mpr ⟨mem_univ _,ne⟩⟩
  have unit : q (S.min' h) = 1 :=
    (dichotomy _).resolve_left (mem_filter.mp (min'_mem S h)).2
  have e : bump q = fun i => if i = S.min' h then 1 else 0 := dif_pos h
  simp [e,dot,mul_ite,unit]

theorem flip (q a : Word n) (bad : q ≠ 0) :
    sign (dot q (a + bump q)) = -sign (dot q a) := by
  have e : dot q (a + bump q) = dot q a + dot q (bump q) := by
    simp only [dot,Pi.add_apply,mul_add,sum_add_distrib]
  rw [e,first q bad,sign_add,show sign 1 = -1 by decide,mul_neg_one]

theorem involution (q : Word n) :
    Function.Involutive (fun a => a + bump q) ∧
    ∀ a, (a + bump q = a ↔ q = 0) ∧ (q = 0 → sign (dot q a) = 1) := by
  constructor
  · intro a
    funext i
    change a i + bump q i + bump q i = a i
    rw [add_assoc,twice,add_zero]
  · intro a
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro h
      by_contra ne
      have e := flip q a ne
      rw [h] at e
      rcases sign_unit (dot q a) with s|s <;> rw [s] at e <;> norm_num at e
    · rintro rfl
      simp [bump]
    · rintro rfl
      simp [dot,sign]

/-- On a retained input x, every readout weight is evaluated on its
unique consistent trace, with exactly 2^n free multiplier choices. -/
theorem weighted (step : Word n → Word n)
    (past : ∀ (i : Fin n) (u v : Word n), (∀ j : Fin n, j.val < i.val → u j = v j) → step u i = step v i)
    (w : Word n → ℤ) :
    (∑ a : Word n, ∑ s : Word n, w s * sign (dot (s + step s) a)) =
      2^n * w (run step n) := by
  have h := multiplier (fun s : Word n => s + step s) w
  simpa [causal step past] using h

/-- Unnormalized accepting mass. Its division by the history count
|X|·2^(2n) gives exactly the accepting fraction. -/
theorem accepting {X : Type} [Fintype X] (step : X → Word n → Word n)
    (past : ∀ (x : X) (i : Fin n) (u v : Word n), (∀ j : Fin n, j.val < i.val → u j = v j) → step x u i = step x v i)
    (readout : X → Word n → Bool) :
    (∑ x, (∑ a : Word n, ∑ s : Word n,
      (if readout x s then (1:ℤ) else 0) * sign (dot (s + step x s) a))^2) =
      2^(2*n) * ((univ.filter (fun x => readout x (run (step x) n))).card : ℤ) := by
  have sums (x : X) := weighted (step x) (past x) (fun s => if readout x s then 1 else 0)
  calc
    _ = ∑ x, if readout x (run (step x) n) then (2:ℤ)^(2*n) else 0 := by
      apply sum_congr rfl
      intro x _
      rw [sums]
      cases readout x (run (step x) n) <;> simp [← pow_mul, Nat.mul_comm]
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

#print axioms causal
#print axioms involution
#print axioms accepting
end PvBQP.AffPositive
