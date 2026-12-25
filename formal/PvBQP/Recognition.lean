import PvBQP.Layout
import PvBQP.Centroid

/-! M7. Recognition of the cubic part relative to a pair of resolutions.
We characterize the allowed slots on all vectors, not just generators. -/
namespace PvBQP.Recognition
open PvBQP.Layout PvBQP.Centroid BlockCheck Finset
variable {V I J : Type} [AddCommGroup V] [Module (ZMod 2) V]
variable {P Q : Op V} {F : Form V}

def NoSwitchTriple (F : Form V) (P Q : Op V) : Prop :=
  ∀ x y z, P x = 0 → P y = 0 → P z = 0 → Q x = 0 → Q y = 0 → Q z = 0 → F x y z = 0

/-- The odd terms vanish by applying the derivation to three eigenvectors. -/
theorem even_of_derivation (d : Derives F Q) (idem : ∀ x, Q (Q x) = Q x) :
    EvenSlots F Q := by
  intro x y z
  have h (u : V) : Q (u - Q u) = 0 := by rw [map_sub, idem, sub_self]
  have ox := d (Q x) (y-Q y) (z-Q z)
  have oy := d (x-Q x) (Q y) (z-Q z)
  have oz := d (x-Q x) (y-Q y) (Q z)
  have allq := d (Q x) (Q y) (Q z)
  simp only [idem, h, map_zero, LinearMap.zero_apply, add_zero, zero_add] at ox oy oz allq
  have dbl (v : ZMod 2) : v+v = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  rw [dbl, zero_add] at allq
  conv => lhs; rw [← sub_add_cancel x (Q x), ← sub_add_cancel y (Q y),
    ← sub_add_cancel z (Q z)]
  simp only [map_add, LinearMap.add_apply, ox, oy, oz, allq]
  abel

variable [Fintype I] [Fintype J]
variable {A : I → Op V} {B : J → Op V} {p : I → ℕ} {q : J → ℕ}

theorem chosen_moves (a : PrimitiveData F A) (hp : Selects A p P) :
    Moves F P := by
  constructor
  · intro x y z
    rw [hp x, hp y]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, a.mid]
  · intro x y z
    rw [hp x, hp z]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, a.last]

/-- Minimal nonzero centroid idempotents have no proper sub-idempotents. -/
def Minimal (F : Form V) (E : Op V) : Prop :=
  ∀ C : Op V, Moves F C → C*C = C → E*C = C → C*E = C → C = 0 ∨ C = E

theorem select_whole_blocks (a : PrimitiveData F A) (minimal : ∀ i, Minimal F (A i))
    (move : Moves F P) (idem : P * P = P) :
    ∃ p : I → ℕ, (∀ i, p i ≤ 1) ∧ Selects A p P := by
  classical
  have rad (x : V) (z : ∀ y w, F x y w = 0) : x = 0 :=
    a.faithful x 0 (fun y w => by simp [z])
  have split (i : I) : P * A i = 0 ∨ P * A i = A i := by
    have m : Moves F (A i) := ⟨a.mid i, a.last i⟩
    have e : A i * A i = A i := LinearMap.ext (a.idem i)
    have c := commute F P (A i) rad move m
    apply minimal i _ (product F P (A i) rad move m)
    · rw [mul_assoc, ← mul_assoc (A i), ← c, mul_assoc P (A i), e, ← mul_assoc, idem]
    · rw [← mul_assoc, ← c, mul_assoc, e]
    · rw [mul_assoc, e]
  let r (i : I) : ℕ := if P * A i = 0 then 0 else 1
  refine ⟨r, fun i => by unfold r; split <;> omega, ?_⟩
  intro x
  conv => lhs; rw [← a.total x, map_sum]
  refine sum_congr rfl fun i _ => ?_
  change (P * A i) x = (r i : ZMod 2) • A i x
  by_cases h : P * A i = 0
  · simp [r,h]
  · have e := (split i).resolve_left h
    rw [e]
    simp [r,h]

theorem no_switch (a : PrimitiveData F A)
    (hp : Selects A p P)
    (comm : ∀ i x, Q (A i x) = A i (Q x))
    (slots : SlotCount F A Q p) : NoSwitchTriple F P Q := by
  intro x y z hx _ _ qx qy qz
  rw [← a.total x, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
  apply sum_eq_zero
  intro i _
  rw [← a.idem i x, a.mid i (A i x), ← a.idem i x, a.last i (A i x)]
  by_contra nz
  have t := slots i 0 0 0 (A i x) (A i y) (A i z) (by decide) (by decide) (by decide)
    (a.idem i x) (a.idem i y) (a.idem i z) (by simp [comm,qx]) (by simp [comm,qy])
    (by simp [comm,qz]) nz
  have one : p i = 1 := by omega
  have e := left_eigen a.toBlocks hp i x
  simp [hx,one] at e
  simp [← e] at nz

/-- The S1 equation is equivalent to the cubic shape once the two
coordinate projections are disjoint. -/
theorem cubic_iff (a : PrimitiveData F A) (b : Blocks B)
    (hp : Selects A p P) (hq : Selects B q Q)
    (bp : ∀ i, p i ≤ 1) (bq : ∀ j, q j ≤ 1) (qp : ∀ x, Q (P x) = 0) :
    Rows F A B p q ↔ EvenSlots F Q ∧ NoSwitchTriple F P Q := by
  have idem := idempotent b hq bq
  constructor
  · intro rows
    have h := (rows_iff a b hq bq).mp rows
    refine ⟨even_of_derivation ?_ idem, no_switch a hp h.1 h.2⟩
    have split (x y z : V) : F x y z = ∑ i, F (A i x) (A i y) (A i z) := by
      conv => lhs; rw [← a.total x, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
      apply sum_congr rfl
      intro i _
      rw [← a.mid i (A i x), a.idem, ← a.last i (A i x), a.idem]
    apply derive_of_support F A B Q (fun j => (q j : ZMod 2)) split b.total (right_eigen b hq)
    intro i j k l x y z h
    exact even_of_row _ _ _ _ (rows i j k l x y z h)
  · rintro ⟨even,none⟩
    have comm := preserves a even idem
    apply (rows_iff a b hq bq).mpr
    refine ⟨comm, ?_⟩
    intro i r s t x y z hr hs ht ix iy iz ex ey ez nz
    have deriv := derivation even idem x y z
    rw [ex,ey,ez] at deriv
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← add_mul] at deriv
    have parity := (mul_eq_zero.mp deriv).resolve_right nz
    have alt : r+s+t = 0 ∨ r+s+t = 2 := by
      have hn : ((r+s+t : ℕ) : ZMod 2) = 0 := by simpa only [Nat.cast_add] using parity
      have sm : r+s+t ≤ 3 := by omega
      generalize r+s+t = k at hn sm ⊢
      interval_cases k <;> revert hn <;> decide
    have pacts (u : V) (fix : A i u = u) : P u = (p i : ZMod 2) • u := by
      simpa only [fix] using right_eigen a.toBlocks hp i u
    rcases (show p i = 0 ∨ p i = 1 by have := bp i; omega) with lo|hi
    · have nonzero : r+s+t ≠ 0 := by
        intro all0
        apply nz
        exact none x y z (by simp [pacts x ix,lo]) (by simp [pacts y iy,lo])
          (by simp [pacts z iz,lo]) (by simp [ex,show r = 0 by omega])
          (by simp [ey,show s = 0 by omega]) (by simp [ez,show t = 0 by omega])
      omega
    · have zero (u : V) (fix : A i u = u) : Q u = 0 := by
        simpa [pacts u fix,hi] using qp u
      have rr : r ≠ 1 := by
        intro h
        have hx : x = 0 := by simpa [ex,h] using zero x ix
        simp [hx] at nz
      have ss : s ≠ 1 := by
        intro h
        have hy : y = 0 := by simpa [ey,h] using zero y iy
        simp [hy] at nz
      have tt : t ≠ 1 := by
        intro h
        have hz : z = 0 := by simpa [ez,h] using zero z iz
        simp [hz] at nz
      omega

#print axioms select_whole_blocks
#print axioms cubic_iff
end PvBQP.Recognition
