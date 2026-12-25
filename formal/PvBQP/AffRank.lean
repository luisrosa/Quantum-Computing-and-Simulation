import Mathlib

/-! M1, rank-one characterization. A selector is written as its value
at zero plus an additive function. A single nonzero hidden direction
v is fixed throughout. -/
namespace PvBQP.AffRank
open Finset

abbrev Bit := ZMod 2
def sign (u : Bit) : ℤ := if u = 0 then 1 else -1

theorem dichotomy (u : Bit) : u = 0 ∨ u = 1 := by
  exact (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) u

theorem twice (u : Bit) : u + u = 0 := by
  exact (by decide : ∀ u : ZMod 2, u + u = 0) u

variable {V : Type} [AddCommGroup V]

def delta (v : V) (f : V → Bit) (x : V) : Bit := f (x+v) + f x

def affine (g : V → Bit) : Prop := ∀ x y, g (x+y) + g 0 = g x + g y

def radical (f : V → Bit) (v : V) : Prop :=
  ∀ x y, delta x (delta y (delta v f)) 0 = 0

def move (v : V) (g : V → Bit) (x : V) : V := if g x = 0 then x else x + v

theorem radical_iff (f : V → Bit) (v : V) : radical f v ↔ affine (delta v f) := by
  have e (x y : V) :
      delta x (delta y (delta v f)) 0 =
        (delta v f (x+y) + delta v f 0) + (delta v f x + delta v f y) := by
    simp only [delta, zero_add]
    abel
  have cancel (u w : Bit) : u + w = 0 ↔ u = w := by
    constructor
    · intro h
      exact add_right_cancel (h.trans (twice w).symm)
    · rintro rfl
      exact twice _
  simp only [radical, e, cancel, affine]

theorem involution (v : V) (order : v+v = 0) (g : V → Bit)
    (stable : ∀ x, g (x+v) = g x) : Function.Involutive (move v g) := by
  intro x
  by_cases hx : g x = 0
  · simp [move, hx]
  · simp [move, hx, stable, add_assoc, order]

theorem preserves {Y : Type} (v : V) (g : V → Bit) (π : V → Y)
    (hidden : ∀ x, π (x+v) = π x) (x : V) : π (move v g x) = π x := by
  unfold move
  split <;> simp [hidden]

variable [Fintype V]

theorem zero_sum (g : V → Bit) (lin : affine g) (h : ∃ x, g x ≠ g 0) :
    ∑ x, sign (g x) = 0 := by
  obtain ⟨v,hv⟩ := h
  have flip (x : V) : sign (g (x+v)) = -sign (g x) := by
    have truth : ∀ a b c d : Bit, b ≠ c → d+c = a+b → sign d = -sign a := by decide
    exact truth _ _ _ _ hv (lin x v)
  have reindex : (∑ x, sign (g (x+v))) = ∑ x, sign (g x) :=
    Equiv.sum_comp (Equiv.addRight v) (fun x => sign (g x))
  simp only [flip, sum_neg_distrib] at reindex
  omega

theorem nonconstant (g : V → Bit) (bal : ∑ x, sign (g x) = 0) :
    ∃ x, g x ≠ g 0 := by
  by_contra! h
  have tall : (∑ x, sign (g x)) = ∑ _x : V, sign (g 0) :=
    sum_congr rfl (fun x _ => congrArg sign (h x))
  rw [tall, sum_const, card_univ, nsmul_eq_mul] at bal
  have pos : 0 < (Fintype.card V : ℤ) := by exact_mod_cast Fintype.card_pos
  have e := (mul_eq_zero.mp bal).resolve_left pos.ne'
  unfold sign at e
  split at e <;> norm_num at e

/-- Every productive selector has to coincide with the derivative.
This both proves necessity and gives the unique selector for direction v. -/
theorem forced (f : V → Bit) (v : V)
    (bal : ∑ x, sign (delta v f x) = 0)
    (g : V → Bit) (lin : affine g) (prod : ∃ x, g x ≠ g 0)
    (flip : ∀ x, g x = 1 → delta v f x = 1) : delta v f = g := by
  have hsign (x : V) : sign (delta v f x) ≤ sign (g x) := by
    rcases dichotomy (g x) with h | h
    · rw [h]
      exact (by decide : ∀ a : Bit, sign a ≤ sign 0) _
    · rw [flip x h, h]
  funext x
  have e : sign (delta v f x) = sign (g x) := by
    by_contra h
    have ne := sum_lt_sum (s := univ) (fun i _ => hsign i)
      ⟨x, mem_univ _, lt_of_le_of_ne (hsign x) h⟩
    exact ne.ne (bal.trans (zero_sum g lin prod).symm)
  have inj : ∀ a b : Bit, sign a = sign b → a = b := by decide
  exact inj _ _ e

/-- For a nonzero hidden direction in a binary space. The radical is
defined using the actual iterated third difference at zero. -/
theorem rank_one (f : V → Bit) (v : V) (order : v+v = 0)
    (bal : ∑ x, sign (delta v f x) = 0) :
    radical f v ↔ ∃ g : V → Bit, affine g ∧ (∃ x, g x ≠ g 0) ∧
      (∀ x, g (x+v) = g x) ∧ Function.Involutive (move v g) ∧
      (∀ x, g x = 1 → delta v f x = 1) := by
  rw [radical_iff]
  constructor
  · intro h
    have stable (x : V) : delta v f (x+v) = delta v f x := by
      rw [delta, add_assoc, order, add_zero, delta, add_comm (f x)]
    exact ⟨delta v f, h, nonconstant _ bal, stable, involution v order _ stable, fun _ e => e⟩
  · rintro ⟨g,h,k,_,_,flip⟩
    rw [forced f v bal g h k flip]
    exact h

#print axioms rank_one
end PvBQP.AffRank
