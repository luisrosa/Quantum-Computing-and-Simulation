import Mathlib

/-! The six-bit example of M1. The three coordinates are in low-to-high
order. The six tests used to detect the radical are basis pairs. -/
namespace PvBQP.AffExample

abbrev B := Bool × Bool × Bool
abbrev V := B × B
def o : B := (false, false, false)
def x : B := (true, false, false)
def y : B := (false, true, false)
def z : B := (false, false, true)

def plus (a b : B) : B :=
  (a.1 ^^ b.1, a.2.1 ^^ b.2.1, a.2.2 ^^ b.2.2)
def shift (a b : V) : V := (plus a.1 b.1, plus a.2 b.2)
def Q (a : B) : B :=
  (a.1 ^^ a.2.1 ^^ a.2.2 ^^ (a.2.1 && a.2.2),
   a.2.1 ^^ a.2.2 ^^ (a.1 && a.2.2), a.2.2 ^^ (a.1 && a.2.1))
def f (u : V) : Bool :=
  (u.2.1 && (Q u.1).1) ^^ (u.2.2.1 && (Q u.1).2.1) ^^ (u.2.2.2 && (Q u.1).2.2)
def s (a b : B) : ℤ := if f (a,b) then -1 else 1
def deriv (u : V) (g : V → Bool) (w : V) : Bool := g (shift w u) ^^ g w
def polar (u v w : V) : Bool := deriv u (deriv v (deriv w f)) (o,o)
def shear (u : V) : V := (plus u.1 u.2, u.2)

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem bits {P : B → Prop} (h : ∀ a b c : Bool, P (a,b,c)) : ∀ u, P u := by
  rintro ⟨a,b,c⟩
  exact h a b c

private theorem six {P : B → B → Prop}
    (h : ∀ a b c d e g : Bool, P (a,b,c) (d,e,g)) : ∀ u v, P u v := by
  rintro ⟨a,b,c⟩ ⟨d,e,g⟩
  exact h a b c d e g

private theorem pair {P : V → Prop}
    (h : ∀ a b c d e g : Bool, P ((a,b,c), (d,e,g))) : ∀ u, P u := by
  rintro ⟨⟨a,b,c⟩,d,e,g⟩
  exact h a b c d e g

theorem square : ∀ u, shear (shear u) = u ∧ (shear u).2 = u.2 := by apply pair; decide

theorem cancellation : ∀ a b, b ≠ o → s (plus a b) b = -s a b := by apply six; decide

theorem no_radical (u : V) (h : ∀ v w, polar u v w = false) : u = (o,o) := by
  have detect : ∀ r,
      (polar r (y,o) (z,o), polar r (x,o) (z,o), polar r (x,o) (y,o)) = r.2 ∧
      (polar r (o,y) (z,o), polar r (o,x) (z,o), polar r (o,x) (y,o)) = r.1 := by apply pair; decide
  obtain ⟨one,two⟩ := detect u
  simp only [h] at one two
  exact Prod.ext two.symm one.symm

def allBits (g : B → ℤ) :=
  (g (true,true,true) + g (true,true,false) +
    (g (true,false,true) + g (true,false,false))) +
  (g (false,true,true) + g (false,true,false) +
    (g (false,false,true) + g (false,false,false)))

theorem expand (g : B → ℤ) : ∑ b, g b = allBits g := by
  simp only [B, Fintype.sum_prod_type, Fintype.sum_bool, allBits]

theorem balanced (v : B) (hv : v ≠ o) :
    ∑ a, ∑ b, s a b * s (plus a v) b = 0 := by
  have rows : ∀ a h, h ≠ o → allBits (fun b => s a b * s (plus a h) b) = 0 := by apply six; decide
  apply Finset.sum_eq_zero
  intro a _
  rw [expand]
  exact rows a v hv

theorem amplitude (b : B) : ∑ a, s a b = if b = o then (8 : ℤ) else 0 := by
  have table : ∀ t, allBits (fun a => s a t) = if t = o then 8 else 0 := by apply bits; decide
  rw [expand]
  exact table b

#print axioms balanced
#print axioms no_radical
#print axioms amplitude
end PvBQP.AffExample
