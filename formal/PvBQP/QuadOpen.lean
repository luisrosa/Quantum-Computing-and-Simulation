import PvBQP.QuadSlice
import PvBQP.QuadJoint
import PvBQP.AffCleanup

/-! M4. Pointwise contraction on a retained boundary under supplied
selectors and exceptional tests. The tests may be dependent. -/
namespace PvBQP.QuadOpen
open Finset PvBQP.AffRank PvBQP.AffDegree PvBQP.QuadLaw PvBQP.QuadSlice

variable {V I J W Y : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup Y]

theorem retained (binary : ∀ x : V, x+x = 0) (P : V →+ W) (π : V →+ Y)
    (q : I → V → Bit) (quad : ∀ i, quadratic (q i))
    (kills : ∀ i x y, P x = 0 → P y = 0 → pol (q i) x y = 0)
    (c : W) (u : Y) :
    AffineCell (fun x => P x = c ∧ π x = u ∧ ∀ i, q i x = 0) := by
  rintro x y z ⟨px,bx,hx⟩ ⟨py,by',hy⟩ ⟨pz,bz,hz⟩
  have a := affine_cell binary P q quad kills c x y z ⟨px,hx⟩ ⟨py,hy⟩ ⟨pz,hz⟩
  have uu : u+u = 0 := by rw [← bx,← map_add,binary,map_zero]
  exact ⟨a.1,by rw [map_add,map_add,bx,by',bz,uu,zero_add],a.2⟩

variable [Fintype J]

theorem updated_phase (F : V → Bit) (phase : degree 2 F) (s : V → J → Bit)
    (small : ∀ j, degree 2 (fun x => s x j)) (l : J → Bit) :
    degree 2 (fun x => F x + QuadJoint.dot (s x) l) := by
  have e := PvBQP.AffCleanup.contraction 0 2 (fun j (_ : V) => l j)
    (fun j x => s x j) (fun j => Expr.const 0 (l j)) small univ
  have h : degree 2 (fun x => QuadJoint.dot (s x) l) := by
    simpa only [QuadJoint.dot,mul_comm] using e
  exact addition _ _ _ phase h

variable [DecidableEq J] [Fintype W]

/-- For each fixed boundary value and each pair (l,c), the new sum
has a quadratic phase and an affine support by the two preceding lemmas. -/
theorem expand [Fintype I] [Fintype V] [DecidableEq W] [DecidableEq Y]
    (P : V →+ W) (π : V →+ Y) (u : Y)
    (q : I → V → Bit) (s : V → J → Bit) (F : V → Bit) :
    (2:ℤ)^Fintype.card J * (∑ x, if s x = 0 then
      (if π x = u ∧ ∀ i, q i x = 0 then sign (F x) else 0) else 0) =
      ∑ l : J → Bit, ∑ c, ∑ x,
        if P x = c ∧ π x = u ∧ ∀ i, q i x = 0 then
          sign (F x + QuadJoint.dot (s x) l) else 0 := by
  rw [← QuadJoint.multiplier s (fun x =>
    if π x = u ∧ ∀ i, q i x = 0 then sign (F x) else 0)]
  apply sum_congr rfl
  intro l _
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases h : π x = u ∧ ∀ i, q i x = 0
  · simp [h.1,h.2,sign_add]
  · rw [if_neg h,zero_mul]
    symm
    apply sum_eq_zero
    intro c _
    exact if_neg (fun e => h e.2)

omit [AddCommGroup W] in
theorem count (c h : ℕ) (exceptional : Fintype.card J ≤ c) (selectors : Fintype.card W ≤ 2^h) :
    Fintype.card ((J → Bit) × W) ≤ 2^(h+c) := by
  rw [Fintype.card_prod,Fintype.card_fun,show Fintype.card Bit = 2 from ZMod.card 2,
    Nat.mul_comm,pow_add]
  exact Nat.mul_le_mul selectors (pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) exceptional)

omit [AddCommGroup W] in
theorem near_core (c h : ℕ) (exceptional : Fintype.card J ≤ c)
    (base : Fintype.card W ≤ 2^h) :
    Fintype.card ((J → Bit) × (W × (Bit × Bit))) ≤ 4 * 2^(h+c) := by
  have cap : Fintype.card (W × (Bit × Bit)) ≤ 2^(h+2) := by
    rw [Fintype.card_prod,Fintype.card_prod,show Fintype.card Bit = 2 from ZMod.card 2,pow_add]
    exact Nat.mul_le_mul base le_rfl
  have bound := count c (h+2) exceptional cap
  rw [show h+2+c = 2+(h+c) by omega,pow_add] at bound
  exact bound

omit [Fintype W] in
/-- A supplied cover can overlap. A joint selector need only kill
every selector in the cover on its kernel. -/
theorem cover {T : Type} [Fintype T] (P : V →+ W) (D : T → V →+ Bit × Bit)
    (joint : ∀ x, P x = 0 → ∀ t, D t x = 0)
    (B : I → T → V → V → Bit) (q : I → V → Bit)
    (span : ∀ i x y, pol (q i) x y = ∑ t, B i t x y)
    (kill : ∀ i t x y, D t x = 0 → D t y = 0 → B i t x y = 0)
    (i : I) (x y : V) (hx : P x = 0) (hy : P y = 0) :
    pol (q i) x y = 0 := by
  rw [span]
  exact sum_eq_zero (fun t _ => kill i t x y (joint x hx t) (joint y hy t))

omit [DecidableEq J] in
/-- Affine multiplier coordinates preserve the degree-four bound
after all remaining quadratic tests have been expanded. -/
theorem bias_degree (F : V → Bit) (phase : degree 4 F)
    (s t : J → V → Bit) (quad : ∀ j, degree 2 (s j)) (lin : ∀ j, Expr 1 (t j)) :
    degree 4 (fun x => F x + ∑ j, t j x * s j x) := by
  have h := PvBQP.AffCleanup.contraction 1 2 t s lin quad univ
  exact addition _ _ _ phase (PvBQP.AffCleanup.weaken 1 3 _ h)

/-- The additive error of a deterministic signed-bias estimate scales
with the absolute normalization. The zero shortcut uses the same bound. -/
theorem additive (a p q ε η : ℝ) (unit : |p| ≤ 1) (accuracy : |q-p| ≤ η)
    (budget : |a| * η ≤ ε) :
    |a*q-a*p| ≤ ε ∧ (|a| ≤ ε → |0-a*p| ≤ ε) := by
  constructor
  · rw [← mul_sub,abs_mul]
    exact (mul_le_mul_of_nonneg_left accuracy (abs_nonneg a)).trans budget
  · intro h
    rw [zero_sub,abs_neg,abs_mul]
    exact (mul_le_mul_of_nonneg_left unit (abs_nonneg a)).trans (by simpa using h)

#print axioms expand
#print axioms near_core
#print axioms additive
end PvBQP.QuadOpen
