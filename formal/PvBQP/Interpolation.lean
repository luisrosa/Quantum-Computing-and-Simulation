import Mathlib

/-! M3. Arbitrary successful grid nodes. A finite set records the distinct
nodes. The polynomial p is the Laurent polynomial shifted by z^D. -/
noncomputable section
open Finset Polynomial
open scoped Classical
namespace PvBQP.M3

theorem unique_at_nodes (s : Finset ℂ) (p q : Polynomial ℂ)
    (hp : p.natDegree < s.card) (hq : q.natDegree < s.card)
    (h : ∀ z ∈ s, p.eval z = q.eval z) : p = q := by
  by_contra ne
  have sub : s ⊆ (p - q).roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (sub_ne_zero.mpr ne)]
    show (p - q).eval z = 0
    rw [eval_sub, h z hz, sub_self]
  have bound : s.card ≤ (p - q).natDegree :=
    (card_le_card sub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
  exact (not_lt_of_ge bound) ((natDegree_sub_le p q).trans_lt (max_lt hp hq))

def nodeProduct (x : ℂ) (s : Finset ℂ) : Polynomial ℂ :=
  ∏ y ∈ s, (X - C y) * C ((x-y)⁻¹)

theorem node_degree (x : ℂ) (s : Finset ℂ) :
    (nodeProduct x s).natDegree ≤ s.card := by
  unfold nodeProduct
  induction s using Finset.induction_on with
  | empty => simp
  | @insert y s hy ih =>
    rw [prod_insert hy, card_insert_of_notMem hy]
    have hl : (X - C y).natDegree ≤ 1 := by
      exact (natDegree_sub_le _ _).trans (by simp)
    have hf : ((X - C y) * C ((x-y)⁻¹)).natDegree ≤ 1 := by
      apply natDegree_mul_le.trans
      rw [natDegree_C, Nat.add_zero]
      exact hl
    apply natDegree_mul_le.trans
    exact (Nat.add_le_add hf ih).trans (by omega)

theorem node_value (x z : ℂ) (s : Finset ℂ) :
    (nodeProduct x s).eval z = ∏ y ∈ s, (z-y)/(x-y) := by
  change evalRingHom z (nodeProduct x s) = _
  rw [nodeProduct, map_prod]
  apply prod_congr rfl
  intro y _
  change eval z ((X - C y) * C ((x-y)⁻¹)) = _
  rw [eval_mul, eval_sub, eval_X, eval_C, eval_C, div_eq_mul_inv]

def interpolateNodes (s : Finset ℂ) (v : ℂ → ℂ) : Polynomial ℂ :=
  ∑ x ∈ s, C (v x) * nodeProduct x (s.erase x)

theorem interp_value (s : Finset ℂ) (v : ℂ → ℂ) (z : ℂ) :
    (interpolateNodes s v).eval z =
      ∑ x ∈ s, v x * ∏ y ∈ s.erase x, (z-y)/(x-y) := by
  change evalRingHom z (interpolateNodes s v) = _
  rw [interpolateNodes, map_sum]
  apply sum_congr rfl
  intro x _
  change eval z (C (v x) * nodeProduct x (s.erase x)) = _
  rw [eval_mul, eval_C, node_value]

theorem interpolates (s : Finset ℂ) (v : ℂ → ℂ) (z : ℂ) (hz : z ∈ s) :
    (interpolateNodes s v).eval z = v z := by
  rw [interp_value, sum_eq_single_of_mem z hz]
  · have one : (∏ y ∈ s.erase z, (z-y)/(z-y)) = 1 := by
      apply prod_eq_one
      intro y hy
      exact div_self (sub_ne_zero.mpr (mem_erase.mp hy).1.symm)
    rw [one, mul_one]
  · intro x _ hx
    have zero : (∏ y ∈ s.erase x, (z-y)/(x-y)) = 0 :=
      prod_eq_zero (mem_erase.mpr ⟨hx.symm, hz⟩) (by simp)
    rw [zero, mul_zero]

theorem recovers (s : Finset ℂ) (p : Polynomial ℂ)
    (hp : p.natDegree < s.card) : p = interpolateNodes s (fun x => p.eval x) := by
  apply unique_at_nodes s _ _ hp
  · let f := fun x : ℂ => C (p.eval x) * nodeProduct x (s.erase x)
    have hd (t : Finset ℂ) (ht : t ⊆ s) : (∑ x ∈ t, f x).natDegree < s.card := by
      induction t using Finset.induction_on with
      | empty => simpa using (Nat.zero_le _).trans_lt hp
      | @insert x t hx ih =>
        have xx := ht (mem_insert_self x t)
        have tt : t ⊆ s := fun _ hy => ht (mem_insert_of_mem hy)
        have hf : (f x).natDegree < s.card := by
          apply natDegree_mul_le.trans_lt
          rw [natDegree_C, zero_add]
          apply (node_degree x _).trans_lt
          rw [card_erase_of_mem xx]
          omega
        rw [sum_insert hx]
        exact (natDegree_add_le _ _).trans_lt (max_lt hf (ih tt))
    exact hd s (Subset.refl s)
  · intro z hz
    exact (interpolates s (fun x => p.eval x) z hz).symm

def gridWeight (s : Finset ℂ) (D : ℕ) (x : ℂ) : ℂ :=
  x^D * ∏ y ∈ s.erase x, (1-y)/(x-y)

theorem value_at_one (D : ℕ) (s : Finset ℂ) (size : s.card = 2*D+1)
    (p : Polynomial ℂ) (degree : p.natDegree ≤ 2*D) (v : ℂ → ℂ)
    (sample : ∀ x ∈ s, p.eval x = x^D * v x) :
    p.eval 1 = ∑ x ∈ s, gridWeight s D x * v x := by
  have h := congrArg (fun q : Polynomial ℂ => q.eval 1) (recovers s p (by omega))
  change p.eval 1 = (interpolateNodes s (fun x => p.eval x)).eval 1 at h
  rw [interp_value] at h
  refine h.trans (sum_congr rfl ?_)
  intro x hx
  rw [sample x hx, gridWeight]
  ring

theorem weight_bound (D : ℕ) (s : Finset ℂ) (x : ℂ) (hx : x ∈ s)
    (M : ℝ) (pos : 0 < M) (unit : ∀ z ∈ s, ‖z‖ = 1)
    (sep : ∀ y ∈ s, y ≠ x → 2/M ≤ ‖x-y‖) :
    ‖gridWeight s D x‖ ≤ M ^ (s.card - 1) := by
  rw [gridWeight, norm_mul, norm_pow, unit x hx, one_pow, one_mul, norm_prod]
  calc
    _ ≤ ∏ _y ∈ s.erase x, M := by
      refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) ?_
      intro y hy
      obtain ⟨ne, mem⟩ := mem_erase.mp hy
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr ne.symm))]
      have low := (div_le_iff₀ pos).mp (sep y mem ne)
      have high := norm_sub_le (1 : ℂ) y
      rw [norm_one, unit y mem] at high
      nlinarith
    _ = _ := by rw [prod_const, card_erase_of_mem hx]

#print axioms unique_at_nodes
#print axioms recovers
#print axioms value_at_one
#print axioms weight_bound
end PvBQP.M3

namespace PvBQP.M3

/-- The numerical conclusion of the arbitrary-erasure theorem. The grid
is used only through unit modulus and separation. The data y have already
been clipped, and v denotes the computed weights. -/
theorem erased_grid (D : ℕ) (s : Finset ℂ) (size : s.card = 2*D+1)
    (p : Polynomial ℂ) (degree : p.natDegree ≤ 2*D)
    (x y v : ℂ → ℂ) (M η α ζ : ℝ) (pos : 0 < M)
    (unit : ∀ z ∈ s, ‖z‖ = 1)
    (sep : ∀ z ∈ s, ∀ w ∈ s, w ≠ z → 2/M ≤ ‖z-w‖)
    (sample : ∀ z ∈ s, p.eval z = z^D * x z)
    (clip : ∀ z ∈ s, ‖y z‖ ≤ 1)
    (noise : ∀ z ∈ s, ‖y z - x z‖ ≤ η)
    (rounded : ∀ z ∈ s, ‖v z - gridWeight s D z‖ ≤ α)
    (budget : (s.card : ℝ) * α ≤ ζ) :
    |(∑ z ∈ s, v z * y z).re - (p.eval 1).re| ≤
      (s.card : ℝ) * M ^ (s.card-1) * η + ζ := by
  rw [← Complex.sub_re, value_at_one D s size p degree x sample, ← sum_sub_distrib]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  calc
    _ ≤ ∑ _z ∈ s, (M ^ (s.card-1) * η + α) := by
      apply sum_le_sum
      intro z hz
      let w := gridWeight s D z
      have b : ‖w‖ ≤ M ^ (s.card-1) := weight_bound D s z hz M pos unit (sep z hz)
      rw [show v z * y z - gridWeight s D z * x z =
        w * (y z - x z) + (v z - w) * y z by dsimp [w]; ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul b (noise z hz) (norm_nonneg _) (by positivity))
        ((mul_le_of_le_one_right (norm_nonneg _) (clip z hz)).trans (rounded z hz))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_add, ← mul_assoc]
      exact add_le_add le_rfl budget

#print axioms erased_grid
end PvBQP.M3
