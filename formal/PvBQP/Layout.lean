import PvBQP.BlockCheck

/-! M7. For a fixed pair of resolutions, the integer rows characterize
the allowed cubic slots. Products of individual blocks need not commute. -/
namespace PvBQP.Layout

open Finset BlockCheck
variable {V I J : Type} [AddCommGroup V] [Module (ZMod 2) V]
variable [Fintype I] [Fintype J]

abbrev Op (V : Type) [AddCommGroup V] [Module (ZMod 2) V] := Module.End (ZMod 2) V
abbrev Form (V : Type) [AddCommGroup V] [Module (ZMod 2) V] :=
  V →ₗ[ZMod 2] V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2

structure Blocks (A : I → Op V) : Prop where
  total : ∀ x, ∑ i, A i x = x
  disjoint : ∀ i j x, i ≠ j → A i (A j x) = 0
  idem : ∀ i x, A i (A i x) = A i x

structure PrimitiveData (F : Form V) (A : I → Op V) : Prop extends Blocks A where
  mid : ∀ i x y z, F (A i x) y z = F x (A i y) z
  last : ∀ i x y z, F (A i x) y z = F x y (A i z)
  faithful : ∀ x w, (∀ y z, F x y z = F w y z) → x = w

def Selects (A : I → Op V) (p : I → ℕ) (P : Op V) : Prop :=
  ∀ x, P x = ∑ i, (p i : ZMod 2) • A i x

variable {A : I → Op V} {B : J → Op V} {P Q : Op V}
variable {p : I → ℕ} {q : J → ℕ} {F : Form V}

theorem left_eigen (a : Blocks A) (hp : Selects A p P) (i : I) (x : V) :
    A i (P x) = (p i : ZMod 2) • A i x := by
  classical
  rw [hp x, map_sum, sum_eq_single_of_mem i (mem_univ _), map_smul, a.idem]
  intro j _ ne
  rw [map_smul, a.disjoint i j x ne.symm, smul_zero]

theorem right_eigen (a : Blocks A) (hp : Selects A p P) (i : I) (x : V) :
    P (A i x) = (p i : ZMod 2) • A i x :=
  eig_of_sum A P (fun j => (p j : ZMod 2)) hp a.disjoint a.idem i x

theorem idempotent (a : Blocks A) (hp : Selects A p P) (bit : ∀ i, p i ≤ 1) (x : V) :
    P (P x) = P x := by
  conv => lhs; rw [hp (P x)]
  conv => rhs; rw [hp x]
  refine sum_congr rfl fun i _ => ?_
  rw [left_eigen a hp]
  rcases (show p i = 0 ∨ p i = 1 by have := bit i; omega) with h|h <;> simp [h]

/-- One order of the disjointness test. The reverse order follows by swapping
the two resolutions. -/
theorem product_zero_iff (a : Blocks A) (b : Blocks B)
    (hp : Selects A p P) (hq : Selects B q Q)
    (bp : ∀ i, p i ≤ 1) (bq : ∀ j, q j ≤ 1) :
    (∀ x, P (Q x) = 0) ↔ ∀ i j, p i = 1 → q j = 1 → ∀ x, A i (B j x) = 0 := by
  constructor
  · intro kill i j hi hj x
    have h := congrArg (A i) (kill (B j x))
    rw [left_eigen a hp, right_eigen b hq, hi, hj] at h
    simpa using h
  · intro test x
    rw [hp, hq]
    apply sum_eq_zero
    intro i _
    rcases (show p i = 0 ∨ p i = 1 by have := bp i; omega) with h|h
    · simp [h]
    rw [map_sum, sum_eq_zero]
    · simp
    intro j _
    rw [map_smul]
    rcases (show q j = 0 ∨ q j = 1 by have := bq j; omega) with k|k
    · simp [k]
    rw [test i j h k, smul_zero]

/-- The allowed slots are exactly the terms with zero or two Q inputs.
This is the weaker parity condition before imposing integer row counts. -/
def EvenSlots (F : Form V) (Q : Op V) : Prop := ∀ x y z,
  F x y z = F (x-Q x) (y-Q y) (z-Q z) + F (Q x) (Q y) (z-Q z) +
    F (Q x) (y-Q y) (Q z) + F (x-Q x) (Q y) (Q z)

theorem derivation (even : EvenSlots F Q) (idem : ∀ x, Q (Q x) = Q x) :
    Derives F Q := by
  intro x y z
  rw [even (Q x) y z, even x (Q y) z, even x y (Q z)]
  simp only [idem, sub_self, map_zero, LinearMap.zero_apply, zero_add, add_zero]
  have twice (u : ZMod 2) : u + u = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  generalize F (Q x) (Q y) (z - Q z) = r
  generalize F (Q x) (y - Q y) (Q z) = s
  generalize F (x - Q x) (Q y) (Q z) = t
  linear_combination twice r + twice s + twice t

/-- Block preservation from the slot expansion, without postulating the
derivation identity or commutation. -/
theorem preserves (a : PrimitiveData F A) (even : EvenSlots F Q)
    (idem : ∀ x, Q (Q x) = Q x) : ∀ i x, Q (A i x) = A i (Q x) :=
  commute_of_derive F A Q (derivation even idem) a.mid a.last a.total
    a.disjoint a.idem a.faithful

def Rows (F : Form V) (A : I → Op V) (B : J → Op V) (p : I → ℕ) (q : J → ℕ) : Prop :=
  ∀ i j k l x y z, F (A i (B j x)) (A i (B k y)) (A i (B l z)) ≠ 0 →
    2*p i + q j + q k + q l = 2

/-- Intrinsic block test. The predicate counts eigenvalues on arbitrary
vectors in the block rather than on the images of the opposite blocks. -/
def SlotCount (F : Form V) (A : I → Op V) (Q : Op V) (p : I → ℕ) : Prop :=
  ∀ (i : I) (r s t : ℕ) (x y z : V), r ≤ 1 → s ≤ 1 → t ≤ 1 →
    A i x = x → A i y = y → A i z = z →
    Q x = (r : ZMod 2) • x → Q y = (s : ZMod 2) • y → Q z = (t : ZMod 2) • z →
    F x y z ≠ 0 → 2*p i + r + s + t = 2

theorem eigen_filter (b : Blocks B) (hq : Selects B q Q) (bq : ∀ j, q j ≤ 1)
    (x : V) (r : ℕ) (hr : r ≤ 1) (e : Q x = (r : ZMod 2) • x)
    (j : J) (nz : B j x ≠ 0) : q j = r := by
  have h := left_eigen b hq j x
  rw [e, map_smul] at h
  have bj := bq j
  rcases (show r = 0 ∨ r = 1 by omega) with rr|rr <;>
    rcases (show q j = 0 ∨ q j = 1 by omega) with jj|jj <;> simp_all

theorem rows_iff (a : PrimitiveData F A) (b : Blocks B)
    (hq : Selects B q Q) (bq : ∀ j, q j ≤ 1) :
    Rows F A B p q ↔ (∀ i x, Q (A i x) = A i (Q x)) ∧ SlotCount F A Q p := by
  constructor
  · intro rows
    have comm := row_commutes F A B Q p q a.total b.total a.disjoint b.disjoint
      a.idem b.idem a.mid a.last a.faithful hq rows
    refine ⟨comm, ?_⟩
    intro i r s t x y z hr hs ht ix iy iz ex ey ez nz
    have expand (u : V) (hu : A i u = u) : (∑ j, A i (B j u)) = u := by
      rw [← map_sum, b.total, hu]
    rw [← expand x ix, ← expand y iy, ← expand z iz] at nz
    simp only [map_sum, LinearMap.sum_apply] at nz
    by_contra fail
    apply nz
    refine sum_eq_zero fun l _ => sum_eq_zero fun k _ => sum_eq_zero fun j _ => ?_
    by_contra h
    have xj : B j x ≠ 0 := by intro hj; simp [hj] at h
    have yk : B k y ≠ 0 := by intro hk; simp [hk] at h
    have zl : B l z ≠ 0 := by intro hl; simp [hl] at h
    have total := rows i j k l x y z h
    rw [eigen_filter b hq bq x r hr ex j xj, eigen_filter b hq bq y s hs ey k yk,
        eigen_filter b hq bq z t ht ez l zl] at total
    exact fail total
  · rintro ⟨comm, slots⟩ i j k l x y z nz
    have eig := product_eig A B Q (fun j => (q j : ZMod 2)) comm (right_eigen b hq)
    exact slots i (q j) (q k) (q l) _ _ _ (bq j) (bq k) (bq l)
      (a.idem i _) (a.idem i _) (a.idem i _) (eig i j x) (eig i k y) (eig i l z) nz

#print axioms rows_iff
#print axioms preserves
end PvBQP.Layout
