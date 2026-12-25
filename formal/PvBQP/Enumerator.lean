import PvBQP.WQPacking

/-! M2. The weight enumerator in the image coordinates of a binary
linear map. Exact oracle values determine the polynomial. -/
namespace PvBQP.Enumerator
open Finset Polynomial WQPacking
noncomputable section
variable {W Z : Type} [AddCommGroup W] [Fintype W] [AddCommGroup Z] [Fintype Z]

def enumerator (w : Z → ℕ) : ℝ[X] := ∑ z, X ^ w z

omit [AddCommGroup Z] in
theorem eval_at (w : Z → ℕ) (a : ℝ) :
    (enumerator w).eval a = ∑ z, a ^ w z := by
  simp [enumerator, Polynomial.eval_finsetSum]

theorem image_average (M : W →+ Z) (onto : Function.Surjective M)
    (w : Z → ℕ) (a : ℝ) :
    avg (fun x => a ^ w (M x)) = (enumerator w).eval a / Fintype.card Z := by
  unfold avg
  rw [eval_at,div_eq_div_iff (by positivity) (by positivity),mul_comm,
    mul_comm _ (Fintype.card W : ℝ)]
  exact uniform M onto (fun z => a ^ w z)

def node {s : ℕ} (i : Fin (s+1)) : ℝ := (1/2:ℝ) ^ (i.val + 1)

theorem distinct {s : ℕ} : Function.Injective (@node s) := by
  have desc : StrictAnti (fun n : ℕ => (1/2:ℝ)^n) :=
    pow_right_strictAnti₀ (by norm_num) (by norm_num)
  intro i j h
  exact Fin.ext (Nat.add_right_cancel (desc.injective h))

theorem replicate (M : W →+ Z) (onto : Function.Surjective M)
    (w : Z → ℕ) (a : ℝ) (half : a^2 = 1/2) {s : ℕ} (i : Fin (s+1)) :
    (enumerator w).eval (node i) =
      Fintype.card Z * avg (fun x => a^(2*(i.val+1)*w (M x))) := by
  have h := image_average M onto w (node i)
  have e := (eq_div_iff (by positivity : (Fintype.card Z : ℝ) ≠ 0)).mp h
  rw [← e, mul_comm]
  simp only [node,← half, pow_mul]

theorem recover (M : W →+ Z) (onto : Function.Surjective M) (w : Z → ℕ)
    (a : ℝ) (half : a^2 = 1/2) (s : ℕ) (len : ∀ z, w z ≤ s) :
    enumerator w = Lagrange.interpolate (univ : Finset (Fin (s+1))) node
      (fun i => Fintype.card Z * avg (fun x => a^(2*(i.val+1)*w (M x)))) := by
  refine Lagrange.eq_interpolate_of_eval_eq _ distinct.injOn ?_
    (fun i _ => replicate M onto w a half i)
  rw [card_univ,Fintype.card_fin]
  have d : (enumerator w).degree ≤ (s : WithBot ℕ) := by
    unfold enumerator
    refine (degree_sum_le _ _).trans (Finset.sup_le fun z _ => ?_)
    rw [degree_X_pow]
    exact_mod_cast len z
  exact d.trans_lt (by exact_mod_cast Nat.lt_succ_self s)

def weight {I : Type} [Fintype I] (x : I → Bool) : ℕ := ∑ i, (x i).toNat

theorem cube (I : Type) [Fintype I] [DecidableEq I] (a : ℝ) :
    ∑ x : I → Bool, a ^ weight x = (1+a)^Fintype.card I := by
  have h : (∏ _i : I, ∑ b : Bool, a ^ b.toNat) = (1+a)^Fintype.card I := by
    simp [add_comm]
  rw [← h]
  simp only [weight, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_pow_eq_pow_sum]

theorem even_words (n : ℕ) (a : ℝ) :
    (∑ x : Fin n → Bool, if Even (weight x) then a ^ weight x else 0) =
      ((1+a)^n+(1-a)^n)/2 := by
  have single (w : ℕ) :
      (if Even w then a^w else 0) * 2 = a^w + (-a)^w := by
    rcases Nat.even_or_odd w with e|o
    · rw [if_pos e, e.neg_pow]
      ring
    · rw [if_neg (Nat.not_even_iff_odd.mpr o), o.neg_pow]
      ring
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
  simp only [sum_mul,single,sum_add_distrib,cube,Fintype.card_fin,sub_eq_add_neg]

#print axioms recover
#print axioms even_words
end
end PvBQP.Enumerator
