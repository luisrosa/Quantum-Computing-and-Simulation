import Mathlib

/-! M1. Normalization, parity readout and nonemptiness of the fixed set. -/
namespace PvBQP.AffEndpoint
open Finset

variable {V Y : Type} [AddCommGroup V] [Fintype V] [AddCommGroup Y]
variable (A : V →+ Y) (F : V → ℤ)

def Balanced : Prop :=
  ∀ h, h ≠ 0 → A h = 0 → ∑ x, F x * F (x+h) = 0

variable [DecidableEq Y]

theorem paired (w : V → ℤ) :
    (∑ x, ∑ y, if A x = A y then w x * (F x * F y) else 0) =
      ∑ h, if A h = 0 then ∑ x, w x * (F x * F (x+h)) else 0 := by
  calc
    _ = ∑ x, ∑ h, if A h = 0 then w x * (F x * F (x+h)) else 0 := by
      apply sum_congr rfl
      intro x _
      have e : (∑ h, if A x = A (x+h) then w x * (F x * F (x+h)) else 0) =
          ∑ y, if A x = A y then w x * (F x * F y) else 0 :=
        Equiv.sum_comp (Equiv.addLeft x)
          (fun y => if A x = A y then w x * (F x * F y) else 0)
      rw [← e]
      apply sum_congr rfl
      intro h _
      by_cases hx : A h = 0 <;> simp [hx]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro h _
      by_cases hx : A h = 0 <;> simp [hx]

theorem unit_mass (sign : ∀ x, F x ^ 2 = 1) (bal : Balanced A F) :
    (∑ x, ∑ y, if A x = A y then F x * F y else 0) = (Fintype.card V : ℤ) := by
  classical
  have p := paired A F (fun _ => 1)
  simp only [one_mul] at p
  rw [p, sum_eq_single_of_mem (0:V) (mem_univ _)]
  · simp [← pow_two, sign]
  · intro h _ hh
    by_cases hx : A h = 0
    · rw [if_pos hx, bal h hh hx]
    · rw [if_neg hx]

omit [DecidableEq Y] in
theorem has_fixed (sign : ∀ x, F x ^ 2 = 1) (bal : Balanced A F)
    (t : V → V) (inv : Function.Involutive t)
    (endpoint : ∀ x, A (t x) = A x) (flip : ∀ x, t x ≠ x → F (t x) = -F x) :
    ∃ x, t x = x := by
  classical
  by_contra! none
  let e : V ≃ V := ⟨t,t,inv,inv⟩
  have cancel (x : V) : (∑ y, if A x = A y then F x * F y else 0) = 0 := by
    let g := fun y => if A x = A y then F x * F y else 0
    have change_sign (y : V) : g (e y) = -g y := by
      change (if A x = A (t y) then F x * F (t y) else 0) = -g y
      rw [endpoint, flip y (none y)]
      by_cases h : A x = A y <;> simp [g,h]
    change (∑ y, g y) = 0
    have reindex := Equiv.sum_comp e g
    simp only [change_sign, sum_neg_distrib] at reindex
    omega
  have total := unit_mass A F sign bal
  simp only [cancel, sum_const_zero] at total
  exact (by exact_mod_cast Fintype.card_pos : 0 < (Fintype.card V : ℤ)).ne total

omit [DecidableEq Y] in
theorem restrict_fixed (t : V → V) (inv : Function.Involutive t)
    (endpoint : ∀ x, A (t x) = A x) (flip : ∀ x, t x ≠ x → F (t x) = -F x)
    (w : Y → ℤ) [DecidableEq V] :
    (∑ x, w (A x) * F x) = ∑ x, if t x = x then w (A x) * F x else 0 := by
  let e : V ≃ V := ⟨t,t,inv,inv⟩
  let g := fun x => w (A x) * F x
  have pair (x : V) : g x + g (e x) = 2 * (if t x = x then g x else 0) := by
    change g x + w (A (t x)) * F (t x) = _
    by_cases hx : t x = x
    · rw [if_pos hx, hx]
      exact (two_mul _).symm
    · rw [if_neg hx, flip x hx, endpoint, mul_neg]
      simp [g]
  have eq : (∑ x, (g x + g (e x))) = ∑ x, 2 * (if t x = x then g x else 0) :=
    sum_congr rfl (fun x _ => pair x)
  rw [sum_add_distrib, Equiv.sum_comp e g, ← mul_sum] at eq
  change (∑ x, g x) = ∑ x, if t x = x then g x else 0
  omega

#print axioms paired
#print axioms has_fixed
#print axioms restrict_fixed
end PvBQP.AffEndpoint
