import Mathlib

/-! M7. Mixed second differences on the long and switch registers. -/
namespace PvBQP.Mixed
variable {V A H : Type} [AddCommGroup V] [AddCommGroup A] [AddCommGroup H]
variable (f : V → ZMod 2) (a : A →+ V) (h : H →+ V)

noncomputable def cross (u v z : V) := f (z + u + v) - f (z + u) - f (z + v) + f z

def NoThird : Prop :=
  ∀ x y z, cross f (a x) (h y) z - cross f (a x) (h y) 0 = 0

theorem add_left (ht : NoThird f a h) (x x' : A) (y : H) :
    cross f (a (x+x')) (h y) 0 =
      cross f (a x) (h y) 0 + cross f (a x') (h y) 0 := by
  rw [← sub_eq_zero.mp (ht x' y (a x)), map_add]
  simp only [cross, zero_add]
  abel

theorem add_right (ht : NoThird f a h) (x : A) (y y' : H) :
    cross f (a x) (h (y+y')) 0 =
      cross f (a x) (h y) 0 + cross f (a x) (h y') 0 := by
  rw [← sub_eq_zero.mp (ht x y' (h y)), map_add]
  simp only [cross, zero_add, add_comm (h y) (a x), add_assoc]
  abel

/-- Every vector is a finite sum of generators, allowing the empty sum. -/
theorem test_iff (ht : NoThird f a h) (S : Set A) (T : Set H)
    (aspan : ∀ x, ∃ l : List A, (∀ u ∈ l, u ∈ S) ∧ l.sum = x)
    (hspan : ∀ y, ∃ l : List H, (∀ v ∈ l, v ∈ T) ∧ l.sum = y) :
    (∀ u ∈ S, ∀ v ∈ T, cross f (a u) (h v) 0 = 0) ↔
      ∀ x y z, cross f (a x) (h y) z = 0 := by
  constructor
  · intro tests x y z
    rw [sub_eq_zero.mp (ht x y z)]
    have one (u : A) (hu : u ∈ S) (l : List H) (hl : ∀ v ∈ l, v ∈ T) :
        cross f (a u) (h l.sum) 0 = 0 := by
      induction l with
      | nil => simp only [List.sum_nil, map_zero, cross, zero_add, add_zero]; abel
      | cons v vs ih =>
        rw [List.sum_cons, add_right f a h ht, tests u hu v (hl v (by simp)),
          ih (fun w hw => hl w (List.mem_cons_of_mem _ hw)), add_zero]
    obtain ⟨l,hl,rfl⟩ := aspan x
    obtain ⟨r,hr,rfl⟩ := hspan y
    induction l with
    | nil => simp only [List.sum_nil, map_zero, cross, zero_add, add_zero]; abel
    | cons u us ih =>
      rw [List.sum_cons, add_left f a h ht, one u (hl u (by simp)) r hr,
        ih (fun w hw => hl w (List.mem_cons_of_mem _ hw)), add_zero]
  · exact fun allTests u _ v _ => allTests u v 0

#print axioms test_iff
end PvBQP.Mixed
