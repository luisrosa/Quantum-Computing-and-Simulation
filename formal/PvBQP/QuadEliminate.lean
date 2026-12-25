import PvBQP.QuadLaw
import PvBQP.AffCleanup

/-! M4. Lifting a sum of explicit cubic factors, and eliminating all
internal pairs and radical coordinates in a split Gaussian chart. -/
namespace PvBQP.QuadEliminate
open Finset PvBQP.AffRank PvBQP.AffDegree PvBQP.QuadLaw

variable {I J : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
/-- Exactly one product assignment satisfies the new equations. -/
theorem unique_products (a b y : I → Bit) :
    (∀ i, y i + a i * b i = 0) ↔ y = (fun i => a i * b i) := by
  constructor
  · intro h
    funext i
    exact add_right_cancel ((h i).trans (twice _).symm)
  · rintro rfl i
    exact twice _

/-- Arbitrary boundary u, internal x and original support weight.
No change to the scalar is needed. -/
theorem lift {U X : Type} [Fintype X] (u : U) (Q : X → U → Bit)
    (a b c : X → U → I → Bit) (w : X → U → ℤ) :
    (∑ x, w x u * sign (Q x u + ∑ i, a x u i * b x u i * c x u i)) =
      ∑ x, ∑ y : I → Bit, if (∀ i, y i + a x u i * b x u i = 0) then
        w x u * sign (Q x u + ∑ i, y i * c x u i) else 0 := by
  apply sum_congr rfl
  intro x _
  simp [unique_products]

variable {V : Type} [AddCommGroup V]

omit [DecidableEq I] in
/-- Applied on the enlarged variable space, each y is a projection. -/
theorem lift_degree (Q : V → Bit) (a b c y : I → V → Bit)
    (q : degree 2 Q) (ha : ∀ i, Expr 1 (a i)) (hb : ∀ i, Expr 1 (b i))
    (hc : ∀ i, Expr 1 (c i)) (hy : ∀ i, Expr 1 (y i)) :
    degree 2 (fun x => Q x + ∑ i, y i x * c i x) ∧
    ∀ i, degree 2 (fun x => y i x + a i x * b i x) := by
  refine ⟨addition _ _ _ q ?_, ?_⟩
  · exact PvBQP.AffCleanup.contraction 1 1 y c hy (fun i => expr_degree (hc i)) univ
  · intro i
    exact addition _ _ _ (PvBQP.AffCleanup.weaken 1 1 _ (expr_degree (hy i)))
      (PvBQP.AffCleanup.product (ha i) 1 _ (expr_degree (hb i)))

def bit (x : Bool) : Bit := if x then 1 else 0

def pair (a b : Bit) (x : Bool × Bool) : Bit :=
  bit x.1 * bit x.2 + bit x.1 * a + bit x.2 * b

theorem one_pair (a b : Bit) :
    ∑ x, sign (pair a b x) = 2 * sign (a*b) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  rcases dichotomy a with rfl|rfl <;> rcases dichotomy b with rfl|rfl <;> decide

theorem radical_bit (a : Bit) :
    (∑ x, sign (bit x * a)) = if a = 0 then 2 else 0 := by
  rw [Fintype.sum_bool]
  rcases dichotomy a with rfl|rfl <;> decide

omit [Fintype I] [DecidableEq I] in
theorem sign_sum (f : I → Bit) (s : Finset I) :
    sign (∑ i ∈ s, f i) = ∏ i ∈ s, sign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sign]
  | @insert i s h ih => rw [sum_insert h,prod_insert h,sign_add,ih]

variable [Fintype J] [DecidableEq J]

/-- In split coordinates |I| is half the internal rank and |J| is
the residual radical dimension. The identity holds for each exterior
value, even when the constant or coefficients depend on it. -/
theorem eliminate (P : Bit) (a b : I → Bit) (c : J → Bit) :
    (∑ x : I → Bool × Bool, ∑ y : J → Bool,
      sign (P + (∑ i, pair (a i) (b i) (x i)) + (∑ j, bit (y j) * c j))) =
      if ∀ j, c j = 0 then
        2^(Fintype.card I + Fintype.card J) * sign (P + ∑ i, a i * b i) else 0 := by
  have first : (∑ x : I → Bool × Bool, sign (∑ i, pair (a i) (b i) (x i))) =
      2^Fintype.card I * sign (∑ i, a i * b i) := by
    simp only [sign_sum]
    rw [← Fintype.prod_sum (fun i x => sign (pair (a i) (b i) x))]
    simp only [one_pair, prod_mul_distrib, prod_const, card_univ]
  have last : (∑ y : J → Bool, sign (∑ j, bit (y j) * c j)) =
      if ∀ j, c j = 0 then 2^Fintype.card J else 0 := by
    simp only [sign_sum]
    rw [← Fintype.prod_sum (fun j x => sign (bit x * c j))]
    by_cases h : ∀ j, c j = 0
    · rw [if_pos h]
      have each (j : J) : (∑ x, sign (bit x * c j)) = 2 := by rw [radical_bit,if_pos (h j)]
      simp only [each,prod_const,card_univ]
    · rw [if_neg h]
      push Not at h
      obtain ⟨j,hj⟩ := h
      exact prod_eq_zero (mem_univ j) (by rw [radical_bit,if_neg hj])
  simp only [sign_add, ← mul_sum, last, ← sum_mul, first]
  split <;> simp [pow_add]
  ring

omit [DecidableEq I] in
/-- A split quadratic shift has at most a quartic residual phase. -/
theorem residual (P : V → Bit) (a b : I → V → Bit)
    (p : degree 4 P) (ha : ∀ i, Expr 2 (a i)) (hb : ∀ i, degree 2 (b i)) :
    degree 4 (fun x => P x + ∑ i, a i x * b i x) :=
  addition _ _ _ p (PvBQP.AffCleanup.contraction 2 2 a b ha hb univ)

/-- Given h internal pairs and j unused radical coordinates, convert
the counting coefficient to the final uniform-average coefficient. -/
theorem normalization (n d b h j c : ℕ)
    (split : d = b + 2*h + j) (codim : c + d ≤ n) :
    (2:ℤ)^(h+j) = 2^(d-b-h) ∧ (2:ℤ)^(h+j) * 2^(n-d-c) = 2^(n-b-h-c) := by
  constructor
  · rw [show d-b-h = h+j by omega]
  · rw [← pow_add, show h+j+(n-d-c) = n-b-h-c by omega]

#print axioms lift
#print axioms eliminate
#print axioms residual
end PvBQP.QuadEliminate
