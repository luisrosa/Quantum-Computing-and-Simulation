import PvBQP.Recognition
import PvBQP.Mixed

/-! M7. The remaining mixed quadratic conditions are ternary Boolean clauses. -/
namespace PvBQP.Clauses
open PvBQP.Layout PvBQP.Mixed PvBQP.Recognition Finset
variable {V I J : Type} [AddCommGroup V] [Module (ZMod 2) V]
variable {F : Form V} {P Q : Op V}

def Third (f : V → ZMod 2) (F : Form V) : Prop :=
  ∀ u v z, cross f u v z - cross f u v 0 = F u v z

def Clean (f : V → ZMod 2) (P Q : Op V) : Prop :=
  ∀ x y z, cross f (P x) ((1-P : Op V) ((1-Q : Op V) y)) z = 0

def Tests (f : V → ZMod 2) (A : I → Op V) (B : J → Op V) (p : I → ℕ) (q : J → ℕ) : Prop :=
  ∀ i j k u v, p i = 1 → p j = 0 → q k = 0 → cross f (A i u) (A j (B k v)) 0 = 0

variable [Fintype I] [Fintype J]
variable {A : I → Op V} {B : J → Op V} {p : I → ℕ} {q : J → ℕ}

theorem zero_sum (a : Blocks A) (g : V → ZMod 2) (add : ∀ x y, g (x+y) = g x + g y)
    (x : V) (test : ∀ i, g (A i x) = 0) : g x = 0 := by
  let h : V →+ ZMod 2 := AddMonoidHom.mk' g add
  change h x = 0
  rw [← a.total x, map_sum]
  exact sum_eq_zero (fun i _ => test i)

theorem clauses_iff (f : V → ZMod 2) (third : Third f F)
    (a : PrimitiveData F A) (b : Blocks B)
    (hp : Selects A p P) (hq : Selects B q Q)
    (bp : ∀ i, p i ≤ 1) (bq : ∀ j, q j ≤ 1)
    (comm : ∀ i x, Q (A i x) = A i (Q x)) :
    Tests f A B p q ↔ Clean f P Q := by
  let H : Op V := (1-P)*(1-Q)
  have proj (x : V) : P (H x) = 0 := by
    change P ((x-Q x) - P (x-Q x)) = 0
    rw [map_sub, idempotent a.toBlocks hp bp, sub_self]
  have no : NoThird f P.toAddMonoidHom H.toAddMonoidHom := by
    intro x y z
    change cross f (P x) (H y) z - cross f (P x) (H y) 0 = 0
    rw [third (P x) (H y) z, (chosen_moves a hp).mid, proj]
    simp
  have left (i : I) (x : V) : P (A i x) = (p i : ZMod 2) • A i x :=
    right_eigen a.toBlocks hp i x
  have right (i : I) (j : J) (x : V) :
      Q (A i (B j x)) = (q j : ZMod 2) • A i (B j x) := by
    rw [comm, right_eigen b hq, map_smul]
  have sw (i : I) (j : J) (x : V) (hi : p i = 0) (hj : q j = 0) :
      H (A i (B j x)) = A i (B j x) := by
    simp [H, right, left, hi, hj]
  constructor
  · intro tests x y z
    change cross f (P x) (H y) z = 0
    have shift : cross f (P x) (H y) z - cross f (P x) (H y) 0 = 0 := no x y z
    rw [sub_eq_zero.mp shift]
    apply zero_sum a.toBlocks (fun u => cross f (P u) (H y) 0)
      (fun u v => add_left f _ _ no u v y) x
    intro i
    apply zero_sum b (fun v => cross f (P (A i x)) (H v) 0)
      (fun u v => add_right f _ _ no (A i x) u v) y
    intro k
    apply zero_sum a.toBlocks (fun v => cross f (P (A i x)) (H v) 0)
      (fun u v => add_right f _ _ no (A i x) u v) (B k y)
    intro j
    by_cases pi : p i = 1
    · rw [left, pi, Nat.cast_one, one_smul]
      by_cases qk : q k = 0
      · by_cases pj : p j = 0
        · rw [sw j k y pj qk]
          exact tests i j k x y pi pj qk
        · have h : p j = 1 := by have := bp j; omega
          have vanish : H (A j (B k y)) = 0 := by simp [H,right,left,h,qk]
          rw [vanish]
          simp only [cross, zero_add, add_zero]
          abel
      · have h : q k = 1 := by have := bq k; omega
        have vanish : H (A j (B k y)) = 0 := by simp [H,right,h]
        rw [vanish]
        simp only [cross, zero_add, add_zero]
        abel
    · have h : p i = 0 := by have := bp i; omega
      rw [left,h,Nat.cast_zero,zero_smul]
      simp only [cross, zero_add, add_zero]
      abel
  · intro clean i j k x y pi pj qk
    have h : cross f (P (A i x)) (H (A j (B k y))) 0 = 0 :=
      clean (A i x) (A j (B k y)) 0
    rwa [left, pi, Nat.cast_one, one_smul, sw j k y pj qk] at h

theorem recognition (f : V → ZMod 2) (third : Third f F)
    (a : PrimitiveData F A) (b : Blocks B) (hp : Selects A p P) (hq : Selects B q Q)
    (bp : ∀ i, p i ≤ 1) (bq : ∀ j, q j ≤ 1) (qp : ∀ x, Q (P x) = 0) :
    Rows F A B p q ∧ Tests f A B p q ↔
      EvenSlots F Q ∧ NoSwitchTriple F P Q ∧ Clean f P Q := by
  have cubic := cubic_iff a b hp hq bp bq qp
  constructor
  · rintro ⟨rows, tests⟩
    have c := cubic.mp rows
    exact ⟨c.1,c.2,(clauses_iff f third a b hp hq bp bq
      ((rows_iff a b hq bq).mp rows).1).mp tests⟩
  · rintro ⟨even,none,clean⟩
    have rows := cubic.mpr ⟨even,none⟩
    exact ⟨rows,(clauses_iff f third a b hp hq bp bq
      ((rows_iff a b hq bq).mp rows).1).mpr clean⟩

#print axioms recognition
end PvBQP.Clauses
