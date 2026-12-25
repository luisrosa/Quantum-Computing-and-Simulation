import Mathlib

/-! M2 and M3. Exact one-bit elimination of a fourth-root phase.
The trace records which free bit was eliminated at each step. -/
namespace PvBQP.Eliminate
open Complex Finset
noncomputable section

def axis (a : Fin 4) : ℂ := I ^ a.val

def multiplier (a : Fin 4) : ℂ := if a.val % 2 = 0 then 2 else 1 + axis a

def carry (a : Fin 4) (l : Bool) : ℂ :=
  if a.val % 2 = 0 then (if l = decide (a.val = 2) then 1 else 0)
  else if l then -axis a else 1

theorem single (a : Fin 4) (l : Bool) :
    1 + axis a * (if l then -1 else 1) = multiplier a * carry a l := by
  have cube : I ^ 3 = -I := by rw [show (3:ℕ) = 2+1 by decide,pow_succ,I_sq,neg_one_mul]
  fin_cases a <;> cases l <;>
    norm_num [multiplier,carry,axis,cube,Complex.I_sq] <;> ring_nf <;>
    norm_num [Complex.I_sq] <;> ring

variable {X : Type} [Fintype X]

def phase (a : Fin 4) (f : X → ℂ) (l : X → Bool) (p : Bool × X) :=
  if p.1 then f p.2 * (axis a * (if l p.2 then -1 else 1)) else f p.2

theorem eliminate (a : Fin 4) (f : X → ℂ) (l : X → Bool) :
    (∑ p, phase a f l p) = multiplier a * ∑ x, f x * carry a (l x) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [phase, Bool.false_eq_true,if_true,if_false]
  linear_combination f x * single a (l x)

/-- The remaining domain may shrink after an even step. Its enumeration
accounts for the affine restriction, with empty support giving zero. -/
inductive Trace : ℕ → ℂ → Prop where
  | zero (d : ℕ) : Trace d 0
  | terminal (a : Fin 4) : Trace 0 (axis a)
  | step {Y : Type} [Fintype Y] {d r : ℕ} (lt : r < d)
      (a : Fin 4) (f : Y → ℂ) (l : Y → Bool)
      (rest : Trace r (∑ x, f x * carry a (l x))) :
      Trace d (∑ p, phase a f l p)

theorem factors (a : Fin 4) :
    ∃ n j : ℕ, n ≤ 2 ∧ j ≤ 3 ∧ multiplier a = (1 + I)^n * I^j := by
  have cube : I ^ 3 = -I := by rw [show (3:ℕ) = 2+1 by decide,pow_succ,I_sq,neg_one_mul]
  have double : (2:ℂ) = (1+I)^2 * I^3 := by
    linear_combination (-I^3 - 2*I^2 + 2)*Complex.I_sq
  fin_cases a
  · refine ⟨2,3,by decide,by decide,?_⟩
    simpa [multiplier] using double
  · exact ⟨1,0,by decide,by decide,by norm_num [multiplier,axis]⟩
  · refine ⟨2,3,by decide,by decide,?_⟩
    simpa [multiplier] using double
  · refine ⟨1,3,by decide,by decide,?_⟩
    norm_num [multiplier,axis,cube]
    linear_combination Complex.I_sq

theorem normal {d : ℕ} {z : ℂ} (t : Trace d z) :
    z = 0 ∨ ∃ n j : ℕ, n ≤ 2*d ∧ j ≤ 3*d+3 ∧ z = (1+I)^n * I^j := by
  induction t with
  | zero => exact .inl rfl
  | terminal a =>
    exact .inr ⟨0,a.val,by omega,by omega,by simp [axis]⟩
  | step lt a f l _ ih =>
    rw [eliminate]
    rcases ih with e|⟨n,j,hn,hj,eq⟩
    · exact .inl (by rw [e,mul_zero])
    obtain ⟨u,v,hu,hv,prod⟩ := factors a
    right
    refine ⟨u+n,v+j,by omega,by omega,?_⟩
    rw [prod,eq,pow_add,pow_add]
    ring

#print axioms normal
end
end PvBQP.Eliminate
