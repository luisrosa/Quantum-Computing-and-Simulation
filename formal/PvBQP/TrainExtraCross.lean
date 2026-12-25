import PvBQP.M5

/-! M5. Exact cross substitution and the column search. The matrices
are allowed to have a different number of columns at every cut. -/
namespace PvBQP.Cross
open Finset

/-- A pivot set and inverse at each internal cut. The intermediate
vector is indexed by selected prefix addresses. -/
structure Data where
  rank : ℕ → ℕ
  rows : ∀ t, Fin (rank t) → List Bool
  cols : ∀ t, Fin (rank t) → List Bool
  coeff : ∀ t, Fin (rank t) → Fin (rank t) → ℝ
  length : ∀ t i, (rows t i).length = t

noncomputable def entry (C : Data) (v : List Bool → ℝ) (p : List Bool)
    (i : Fin (C.rank p.length)) : ℝ :=
  ∑ j, v (p ++ C.cols p.length j) * C.coeff p.length j i

/-- Running the train in expanded form. The final factor is a direct
point query. -/
noncomputable def train (C : Data) (v : List Bool → ℝ) (p : List Bool) :
    List Bool → ℝ
  | [] => v p
  | [x] => v (p ++ [x])
  | x :: y :: zs =>
    ∑ i, entry C v (p ++ [x]) i * train C v (C.rows (p ++ [x]).length i) (y :: zs)

theorem exact_cross (C : Data) (v : List Bool → ℝ) (n : ℕ)
    (cross : ∀ p s : List Bool, 0 < p.length → s ≠ [] → p.length + s.length = n →
      v (p ++ s) = ∑ i, entry C v p i * v (C.rows p.length i ++ s))
    (p s : List Bool) (len : p.length + s.length = n) :
    train C v p s = v (p ++ s) := by
  induction s generalizing p with
  | nil => simp [train]
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y zs =>
      have size : (p ++ [x]).length + (y :: zs).length = n := by
        simp only [List.length_append, List.length_cons, List.length_nil] at *
        omega
      rw [train]
      rw [show p ++ x :: y :: zs = (p ++ [x]) ++ (y :: zs) by simp,
        cross _ _ (by simp) (by simp) size]
      apply sum_congr rfl
      intro i _
      rw [ih _ (by rw [C.length]; exact size)]

/-- Empty leaves may occur in either branch of a prefix search. -/
inductive Search (X : Type*) where
  | leaf (x : X)
  | split (left right : Search X)

variable {X : Type*}

noncomputable def total (f : X → ℝ) : Search X → ℝ
  | .leaf x => f x
  | .split l r => total f l + total f r

theorem aggregate (m q : X → ℝ) (hm : ∀ x, 0 ≤ m x)
    (zero : ∀ x, m x = 0 → q x = 0) (t : Search X) :
    0 ≤ total m t ∧ (total m t = 0 → total q t = 0) := by
  induction t with
  | leaf x => exact ⟨hm x, zero x⟩
  | split l r il ir =>
    simp only [total]
    refine ⟨add_nonneg il.1 ir.1, ?_⟩
    intro h
    rw [il.2 (by linarith [il.1,ir.1]),ir.2 (by linarith [il.1,ir.1]),add_zero]

noncomputable def choose (m q : X → ℝ) (ratio : ℝ) : Search X → X
  | .leaf x => x
  | .split l r =>
      if 0 < total m l ∧ ratio * total m l ≤ total q l then choose m q ratio l
      else choose m q ratio r

theorem search (m q : X → ℝ) (hm : ∀ x, 0 ≤ m x)
    (zero : ∀ x, m x = 0 → q x = 0) (t : Search X) (ratio : ℝ)
    (positive : 0 < total m t) (test : ratio * total m t ≤ total q t) :
    0 < m (choose m q ratio t) ∧ ratio * m (choose m q ratio t) ≤ q (choose m q ratio t) := by
  induction t with
  | leaf x => exact ⟨positive, test⟩
  | split l r il ir =>
    have a := aggregate m q hm zero l
    have b := aggregate m q hm zero r
    have both := PvBQP.M5.choose_child (total m l) (total m r) (total q l) (total q r)
      ratio a.1 b.1 positive a.2 b.2 test
    by_cases yes : 0 < total m l ∧ ratio * total m l ≤ total q l
    · rw [choose, if_pos yes]
      exact il yes.1 yes.2
    · rw [choose, if_neg yes]
      have good := both.resolve_left yes
      exact ir good.1 good.2

theorem purity_search (m q : X → ℝ) (hm : ∀ x, 0 ≤ m x)
    (zero : ∀ x, m x = 0 → q x = 0) (t : Search X) (positive : 0 < total m t) :
    let i := choose m q (total q t / total m t) t
    0 < m i ∧ total q t / total m t ≤ q i / m i := by
  have h := search m q hm zero t (total q t / total m t) positive
    (div_mul_cancel₀ _ positive.ne').le
  exact ⟨h.1, (le_div_iff₀ h.1).mpr h.2⟩

end PvBQP.Cross
