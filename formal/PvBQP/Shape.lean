import PvBQP.Mixed
import PvBQP.Layout

/-! M7. Recover the lower-degree terms from the trilinear slot conditions,
in projection coordinates. No basis of a register is needed. -/
namespace PvBQP.Shape
open PvBQP.Mixed PvBQP.Layout

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
  {f : V → ZMod 2} {F : Form V} {P Q : Op V}

/-- Quadratic means that each second difference is independent of its basepoint. -/
def Quadratic (g : V → ZMod 2) := ∀ x y z, cross g x y z = cross g x y 0

theorem restrict (third : ∀ x y z, cross f x y z - cross f x y 0 = F x y z)
    (L : Op V) (zero : ∀ x y z, F (L x) (L y) (L z) = 0) :
    Quadratic (fun x => f (L x)) := by
  intro x y z
  have eq := sub_eq_zero.mp ((third (L x) (L y) (L z)).trans (zero x y z))
  simpa only [cross, map_add, map_zero] using eq

omit [Module (ZMod 2) V] in
theorem second (x y z h : V) :
    cross (fun t => cross f h t 0) x y z =
      cross f x y (z+h) - cross f x y z := by
  simp only [cross,add_assoc,add_comm,add_left_comm]
  abel

theorem coupling (third : ∀ x y z, cross f x y z - cross f x y 0 = F x y z)
    (Q : Op V) (h : V) : Quadratic (fun y => cross f h (Q y) 0) := by
  have eq (x y z : V) :
      cross (fun t => cross f h t 0) x y z = F x y h := by
    rw [second]
    have a := third x y (z+h)
    rw [map_add] at a
    linear_combination a - third x y z
  intro x y z
  have e := (eq (Q x) (Q y) (Q z)).trans (eq (Q x) (Q y) 0).symm
  simpa only [cross,map_add,map_zero] using e

theorem slot_add (third : ∀ x y z, cross f x y z - cross f x y 0 = F x y z)
    (even : EvenSlots F Q) (q : ∀ x, Q (Q x) = Q x)
    (H : Op V) (kill : ∀ x, Q (H x) = 0) (x y z : V) :
    cross f (H (x+y)) (Q z) 0 = cross f (H x) (Q z) 0 + cross f (H y) (Q z) 0 := by
  have van : F (H y) (Q z) (H x) = 0 := by
    rw [even]
    simp [q, kill]
  have eq := sub_eq_zero.mp ((third (H y) (Q z) (H x)).trans van)
  rw [← eq, map_add]
  simp only [cross,zero_add]
  abel

omit [Module (ZMod 2) V] in
theorem unpack (a b h : V) (clean : cross f a h b = 0) :
    f (a + b + h) = f a + f b + f h - f 0 - f 0 +
      cross f a b 0 + cross f h b 0 := by
  simp only [cross,zero_add,add_comm b a,add_comm b h] at clean ⊢
  linear_combination clean

/-- All the non-long terms of a rectangular layout. The long term is
the original cubic restricted to P. -/
theorem realize (third : ∀ x y z, cross f x y z - cross f x y 0 = F x y z)
    (even : EvenSlots F Q) (p : ∀ x, P (P x) = P x) (q : ∀ x, Q (Q x) = Q x)
    (mid : ∀ x y z, F (P x) y z = F x (P y) z)
    (pq : ∀ x, P (Q x) = 0) (qp : ∀ x, Q (P x) = 0)
    (no : ∀ x y z, P x = 0 → P y = 0 → P z = 0 →
      Q x = 0 → Q y = 0 → Q z = 0 → F x y z = 0)
    (clean : ∀ x y z, cross f (P x) ((1-P : Op V) ((1-Q : Op V) y)) z = 0) :
    let H : Op V := (1-P)*(1-Q)
    let L := fun x y => cross f (P x) (Q y) 0
    let R := fun x y => cross f (H x) (Q y) 0
    (∀ x, f x = f (P x) + f (Q x) + f (H x) - f 0 - f 0 + L x x + R x x) ∧
    Quadratic (fun x => f (Q x)) ∧ Quadratic (fun x => f (H x)) ∧
    (∀ x y z, L (x+y) z = L x z + L y z) ∧
    (∀ x y z, L x (y+z) = L x y + L x z) ∧
    (∀ x y z, R (x+y) z = R x z + R y z) ∧ (∀ x, Quadratic (R x)) := by
  let H : Op V := (1-P)*(1-Q)
  have ph (x : V) : P (H x) = 0 := by
    change P ((x - Q x) - P (x - Q x)) = 0
    rw [map_sub,p,sub_self]
  have qh (x : V) : Q (H x) = 0 := by
    change Q ((x - Q x) - P (x - Q x)) = 0
    rw [map_sub,qp,map_sub,q,sub_self,sub_zero]
  have ab : NoThird f P.toAddMonoidHom Q.toAddMonoidHom := by
    intro x y z
    change cross f (P x) (Q y) z - cross f (P x) (Q y) 0 = 0
    rw [third, mid, pq]
    simp
  refine ⟨?_, restrict third Q ?_, restrict third H ?_, add_left f _ _ ab,
    add_right f _ _ ab, slot_add third even q H qh, fun x => coupling third Q (H x)⟩
  · intro x
    have sum : P x + Q x + H x = x := by
      change P x + Q x + ((x - Q x) - P (x-Q x)) = x
      rw [map_sub,pq]
      abel
    exact (congrArg f sum.symm).trans (unpack _ _ _ (clean x x (Q x)))
  · intro x y z
    rw [even]
    simp [q]
  · exact fun x y z => no _ _ _ (ph x) (ph y) (ph z) (qh x) (qh y) (qh z)

#print axioms realize
end PvBQP.Shape
