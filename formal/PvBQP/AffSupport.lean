import Mathlib

/-! M1, Proposition on the support bound. The orbit sum is unnormalised.
Write j for the inclusion of the displacement space. -/
namespace PvBQP.AffSupport
open Finset

variable {V L : Type} [AddCommGroup V] [AddCommGroup L] [Fintype V] [Fintype L]
variable (j : L →+ V) (F : V → ℤ)

omit [Fintype V] in
def orbit (x : V) : ℤ := ∑ l, F (x + j l)

def Balanced : Prop :=
  ∀ l : L, l ≠ 0 → ∑ x, F x * F (x + j l) = 0

theorem saturation (sign : ∀ x, F x = 1 ∨ F x = -1)
    (bal : Balanced j F) :
    ∑ x, F x * orbit j F x = (Fintype.card V : ℤ) := by
  classical
  simp only [orbit, mul_sum]
  rw [sum_comm, sum_eq_single_of_mem (0 : L) (mem_univ _) (fun l _ h => bal l h)]
  have diag (x : V) : F x * F x = 1 := by
    rcases sign x with h | h <;> rw [h] <;> norm_num
  simp [diag]

omit [Fintype V] in
theorem orbit_eq (x : V) (l : L) : orbit j F (x + j l) = orbit j F x := by
  have reindex : (∑ k, F (x + j (l+k))) = orbit j F x :=
    Equiv.sum_comp (Equiv.addLeft l) (fun k => F (x + j k))
  simpa only [orbit, map_add, add_assoc] using reindex

/-- Any set carrying the orbit sums meets the support bound. Its equality
case forces invariance even without an a priori invariance assumption on Z. -/
theorem support (sign : ∀ x, F x = 1 ∨ F x = -1)
    (bal : Balanced j F) (Z : Finset V)
    (vanish : ∀ x, x ∉ Z → orbit j F x = 0) :
    Fintype.card V ≤ Z.card * Fintype.card L ∧
    (Fintype.card V = Z.card * Fintype.card L →
      (∀ x ∈ Z, ∀ l : L, F (x + j l) = F x) ∧
      (∀ x ∈ Z, orbit j F x = (Fintype.card L : ℤ) * F x)) := by
  classical
  have bound (x : V) (l : L) : F x * F (x + j l) ≤ 1 := by
    rcases sign x with h | h <;> rcases sign (x + j l) with k | k <;>
      rw [h, k] <;> norm_num
  have le (x : V) : F x * orbit j F x ≤ ∑ _l : L, (1 : ℤ) := by
    rw [orbit, mul_sum]
    exact sum_le_sum fun l _ => bound x l
  have total : ∑ x ∈ Z, F x * orbit j F x = (Fintype.card V : ℤ) := by
    rw [← saturation j F sign bal]
    apply sum_subset (subset_univ Z)
    intro x _ hx
    rw [vanish x hx, mul_zero]
  have rhs : (∑ _x ∈ Z, ∑ _l : L, (1 : ℤ)) =
      (Z.card : ℤ) * Fintype.card L := by simp
  have all_le := sum_le_sum (s := Z) (fun x _ => le x)
  rw [total, rhs] at all_le
  constructor
  · exact_mod_cast all_le
  intro tight
  have inv : ∀ x ∈ Z, ∀ l : L, F (x + j l) = F x := by
    intro x hx l
    have row : F x * orbit j F x = ∑ _l : L, (1 : ℤ) := by
      by_contra ne
      have bad := sum_lt_sum (s := Z) (fun t _ => le t)
        ⟨x, hx, lt_of_le_of_ne (le x) ne⟩
      rw [total, rhs] at bad
      have bad' : Fintype.card V < Z.card * Fintype.card L := by exact_mod_cast bad
      exact bad'.ne tight
    rw [orbit, mul_sum] at row
    have e : F x * F (x + j l) = 1 := by
      by_contra ne
      exact (sum_lt_sum (s := univ) (fun k _ => bound x k)
        ⟨l, mem_univ _, lt_of_le_of_ne (bound x l) ne⟩).ne row
    rcases sign x with h | h <;> rw [h] at e ⊢ <;> linarith
  exact ⟨inv, fun x hx => by simp [orbit, inv x hx]⟩

/-- If h represents a nonzero kernel class modulo j, the balance
constraints for h+j(l) descend to the fixed locus itself. -/
theorem lifted_balance (sign : ∀ x, F x = 1 ∨ F x = -1)
    (bal : Balanced j F) (Z : Finset V)
    (vanish : ∀ x, x ∉ Z → orbit j F x = 0)
    (size : Fintype.card V = Z.card * Fintype.card L)
    (h : V) (stable : ∀ x, x + h ∈ Z ↔ x ∈ Z)
    (lift : ∀ l, ∑ x, F x * F (x + h + j l) = 0) :
    ∑ x ∈ Z, F x * F (x + h) = 0 := by
  have restricted : ∑ x ∈ Z, F x * orbit j F (x+h) = 0 := by
    calc
      _ = ∑ x, F x * orbit j F (x+h) := by
        apply sum_subset (subset_univ Z)
        intro x _ hx
        rw [vanish _ (mt (stable x).mp hx), mul_zero]
      _ = 0 := by
        simp only [orbit, mul_sum]
        rw [sum_comm]
        simp only [lift, sum_const_zero]
  have coh := ((support j F sign bal Z vanish).2 size).2
  have pos : 0 < (Fintype.card L : ℤ) := by exact_mod_cast Fintype.card_pos
  have zero : (Fintype.card L : ℤ) * (∑ x ∈ Z, F x * F (x+h)) = 0 := by
    rw [mul_sum, ← restricted]
    apply sum_congr rfl
    intro x hx
    rw [coh (x+h) ((stable x).mpr hx), mul_left_comm]
  exact (mul_eq_zero.mp zero).resolve_left pos.ne'

/-- The fixed locus of a surjective displacement pencil has density
1 / |L|. The statement uses no kernel basis or choice of coordinates. -/
theorem fiber_size [DecidableEq L] (M : V →+ L) (onto : Function.Surjective M) (b : L) :
    Fintype.card V = (univ.filter (fun x => M x = b)).card * Fintype.card L := by
  let c (y : L) := ∑ x, if M x = y then 1 else 0
  have uniform (y : L) : c y = c b := by
    obtain ⟨v,hv⟩ := onto (y-b)
    change (∑ x, if M x = y then 1 else 0) = _
    rw [← Equiv.sum_comp (Equiv.addRight v) (fun x => if M x = y then 1 else 0)]
    refine sum_congr rfl ?_
    intro x _
    have same : M (x+v) = y ↔ M x = b := by
      rw [map_add, hv]
      constructor
      · intro h
        calc
          M x = M x + (y-b) - (y-b) := by abel
          _ = b := by rw [h]; abel
      · intro h
        rw [h]
        abel
    change (if M (x+v) = y then 1 else 0) = (if M x = b then 1 else 0)
    exact if_congr same rfl rfl
  calc
    _ = ∑ y, c y := by
      unfold c
      rw [sum_comm]
      simp
    _ = _ := by
      rw [show (∑ y, c y) = ∑ _y : L, c b from sum_congr rfl fun y _ => uniform y]
      simp [c, mul_comm]

omit [Fintype V] in
/-- On a nonfixed coset, the single available reversal suffices. -/
theorem reversal (M : V →+ L) (b : L)
    (square : ∀ l, M (j l) = 0)
    (flip : ∀ x, M x ≠ b → F (x + j (M x - b)) = -F x)
    (x : V) (hx : M x ≠ b) : orbit j F x = 0 := by
  let v := M x - b
  have e : (∑ l, F (x + j (l + v))) = orbit j F x :=
    Equiv.sum_comp (Equiv.addRight v) (fun l => F (x + j l))
  have neg (l : L) : F (x + j (l+v)) = -F (x + j l) := by
    have hom : M (x+j l) = M x := by rw [map_add, square, add_zero]
    have r := flip (x+j l) (by rw [hom]; exact hx)
    rw [hom] at r
    rw [map_add, ← add_assoc]
    exact r
  simp only [neg, sum_neg_distrib, orbit] at e
  unfold orbit
  omega

theorem affine_reduction [DecidableEq L] (M : V →+ L) (b : L)
    (onto : Function.Surjective M) (square : ∀ l, M (j l) = 0)
    (sign : ∀ x, F x = 1 ∨ F x = -1) (bal : Balanced j F)
    (flip : ∀ x, M x ≠ b → F (x + j (M x - b)) = -F x) :
    let S := univ.filter fun x => M x = b
    (∃ x, x ∈ S) ∧
    (∀ x ∈ S, ∀ l, F (x+j l) = F x) ∧
    (∀ h, M h = 0 → (∀ l, ∑ x, F x * F (x + h + j l) = 0) →
       ∑ x ∈ S, F x * F (x+h) = 0) := by
  let S := univ.filter fun x => M x = b
  have size : Fintype.card V = S.card * Fintype.card L := fiber_size M onto b
  have van (x : V) (hx : x ∉ S) : orbit j F x = 0 :=
    reversal j F M b square flip x (fun he => hx (mem_filter.mpr ⟨mem_univ _,he⟩))
  obtain ⟨v,hv⟩ := onto b
  refine ⟨⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩,
    ((support j F sign bal S van).2 size).1, ?_⟩
  intro h hh lift
  apply lifted_balance j F sign bal S van size h _ lift
  intro x
  simp [S, hh]

#print axioms support
#print axioms lifted_balance
#print axioms affine_reduction
end PvBQP.AffSupport
