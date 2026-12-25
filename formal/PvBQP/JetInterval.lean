import Mathlib

/-! M3. Deterministic finite-dimensional interval relaxation. -/
namespace PvBQP.JetInterval
open Finset

variable {J K : Type} [Fintype J] [Fintype K]

noncomputable def row (a x : K → ℝ) : ℝ := ∑ k, a k * x k

def feasible (A : J → K → ℝ) (l u : J → ℝ) (t : ℝ) : Set (K → ℝ) :=
  {x | ∀ j, l j - t ≤ row (A j) x ∧ row (A j) x ≤ u j + t}

theorem perturb (a b x : K → ℝ) (δ B : ℝ) (nonneg : 0 ≤ δ)
    (close : ∀ k, |a k - b k| ≤ δ) (bounded : ∀ k, |x k| ≤ B) :
    |row a x - row b x| ≤ (Fintype.card K : ℝ) * δ * B := by
  unfold row
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _k : K, δ * B := by
      apply sum_le_sum
      intro k _
      rw [← sub_mul, abs_mul]
      exact mul_le_mul (close k) (bounded k) (abs_nonneg _) nonneg
    _ = _ := by simp [mul_assoc]

omit [Fintype J] in
theorem sound (A P : J → K → ℝ) (l u : J → ℝ) (δ : ℝ) (nonneg : 0 ≤ δ)
    (close : ∀ j k, |A j k - P j k| ≤ δ)
    (x : K → ℝ) (bounded : ∀ k, |x k| ≤ 2)
    (data : ∀ j, l j ≤ row (A j) x ∧ row (A j) x ≤ u j) :
    x ∈ feasible P l u (2 * Fintype.card K * δ) := by
  intro j
  have h := abs_le.mp (perturb _ _ _ δ 2 nonneg (close j) bounded)
  constructor <;> linarith [data j]

omit [Fintype J] in
theorem nested (P : J → K → ℝ) (l u l' u' : J → ℝ) (t : ℝ)
    (left : ∀ j, l j ≤ l' j) (right : ∀ j, u' j ≤ u j) :
    feasible P l' u' t ⊆ feasible P l u t := by
  intro x hx j
  constructor <;> linarith [hx j, left j, right j]

/-- Boundedness is a conclusion. The relaxed inequalities contain no
coefficient bounds. A coarse box suffices to establish compactness. -/
theorem bounded [Nonempty J] (A P : J → K → ℝ) (l u : J → ℝ)
    (δ : ℝ) (nonneg : 0 ≤ δ) (small : (Fintype.card K : ℝ) * δ ≤ 1/16)
    (close : ∀ j k, |A j k - P j k| ≤ δ)
    (frame : ∀ x, (Fintype.card J : ℝ) * (∑ k, (x k)^2) / 2 ≤ ∑ j, row (A j) x ^ 2)
    (range : ∀ j, -1 ≤ l j ∧ u j ≤ 1) :
    feasible P l u (2 * Fintype.card K * δ) ⊆
      Set.Icc (fun _ => (-4 : ℝ)) (fun _ => 4) := by
  intro x hx
  let R := Real.sqrt (∑ k, (x k)^2)
  have pos : 0 ≤ R := Real.sqrt_nonneg _
  have eq : R^2 = ∑ k, (x k)^2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have coeff (k : K) : |x k| ≤ R := by
    have h : (x k)^2 ≤ ∑ i, (x i)^2 :=
      single_le_sum (fun i _ => sq_nonneg (x i)) (mem_univ k)
    exact abs_le.mpr (by constructor <;> nlinarith)
  have rowbound (j : J) : row (A j) x ^ 2 ≤ (2 + R/16)^2 := by
    have h := abs_le.mp (perturb _ _ x δ R nonneg (close j) coeff)
    have s := mul_le_mul_of_nonneg_right small pos
    have aux : |row (A j) x| ≤ 2 + R/16 := by
      apply abs_le.mpr
      constructor <;> linarith [hx j, range j]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) aux 2
  have total : (∑ j, row (A j) x^2) ≤ (Fintype.card J : ℝ) * (2 + R/16)^2 := by
    simpa using sum_le_sum (s := univ) (fun j _ => rowbound j)
  have ratio : R^2 / 2 ≤ (2 + R/16)^2 := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < Fintype.card J by positivity)
    rw [eq, ← mul_div_assoc]
    exact (frame x).trans total
  have cap : R ≤ 4 := by nlinarith
  exact ⟨fun k => (abs_le.mp ((coeff k).trans cap)).1,
    fun k => (abs_le.mp ((coeff k).trans cap)).2⟩

omit [Fintype J] in
theorem closed (P : J → K → ℝ) (l u : J → ℝ) (t : ℝ) :
    IsClosed (feasible P l u t) := by
  unfold feasible
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro j
  have con : Continuous (fun x => row (P j) x) := by unfold row; fun_prop
  have lo : Continuous (fun _ : K → ℝ => l j - t) := continuous_const
  have hi : Continuous (fun _ : K → ℝ => u j + t) := continuous_const
  exact (isClosed_le lo con).inter (isClosed_le con hi)

theorem optimal [Nonempty J] (A P : J → K → ℝ) (l u : J → ℝ)
    (δ : ℝ) (nonneg : 0 ≤ δ) (small : (Fintype.card K : ℝ) * δ ≤ 1/16)
    (close : ∀ j k, |A j k - P j k| ≤ δ)
    (frame : ∀ x, (Fintype.card J : ℝ) * (∑ k, (x k)^2) / 2 ≤ ∑ j, row (A j) x ^ 2)
    (range : ∀ j, -1 ≤ l j ∧ u j ≤ 1)
    (x : K → ℝ) (coeff : ∀ k, |x k| ≤ 2)
    (data : ∀ j, l j ≤ row (A j) x ∧ row (A j) x ≤ u j)
    (a : K → ℝ) :
    let S := feasible P l u (2 * Fintype.card K * δ)
    ∃ p ∈ S, ∃ q ∈ S, row a p ≤ row a x ∧ row a x ≤ row a q ∧
      ∀ z ∈ S, row a p ≤ row a z ∧ row a z ≤ row a q := by
  let S := feasible P l u (2 * Fintype.card K * δ)
  have hx : x ∈ S := sound A P l u δ nonneg close x coeff data
  have compact : IsCompact S := isCompact_Icc.of_isClosed_subset
    (closed _ _ _ _) (bounded A P l u δ nonneg small close frame range)
  have con : Continuous (row a) := by unfold row; fun_prop
  obtain ⟨p,hp,hmin⟩ := compact.exists_isMinOn ⟨x,hx⟩ con.continuousOn
  obtain ⟨q,hq,hmax⟩ := compact.exists_isMaxOn ⟨x,hx⟩ con.continuousOn
  exact ⟨p,hp,q,hq,hmin hx,hmax hx, fun _ h => ⟨hmin h,hmax h⟩⟩

/-- The midpoint-radius form of an independently verifiable dual bound. -/
theorem certificate (P : J → K → ℝ) (l u : J → ℝ) (t : ℝ) (a : K → ℝ)
    (w : J → ℝ) (dual : ∀ k, ∑ j, w j * P j k = a k)
    (x : K → ℝ) (hx : x ∈ feasible P l u t) :
    |row a x - ∑ j, w j * ((l j + u j)/2)| ≤
      ∑ j, |w j| * ((u j - l j)/2 + t) := by
  have eq : row a x = ∑ j, w j * row (P j) x := by
    unfold row
    simp only [← dual, sum_mul, mul_sum, mul_assoc]
    exact sum_comm
  rw [eq, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  rw [← mul_sub, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply abs_le.mpr
  constructor <;> linarith [hx j]

#print axioms optimal
#print axioms certificate
end PvBQP.JetInterval
