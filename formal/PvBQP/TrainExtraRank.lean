import PvBQP.TrainExtraCross

/-! M5. A pivot search on a supplied tree of row/column addresses.
The stored witness at size s is an invertible minor of the original
matrix. Each residual is rebuilt from those original entries. -/
namespace PvBQP.RankSearch
open Finset Matrix
noncomputable section

variable {A B : Type*} {s R : ℕ} (V : Matrix A B ℝ)

structure Pivot (V : Matrix A B ℝ) (s : ℕ) where
  rows : Fin s → A
  cols : Fin s → B
  valid : (V.submatrix rows cols).det ≠ 0

def empty : Pivot V 0 :=
  ⟨Fin.elim0, Fin.elim0, by rw [Matrix.det_isEmpty]; exact one_ne_zero⟩

variable {V}

def cross (p : Pivot V s) : Matrix A B ℝ :=
  V.submatrix id p.cols * (V.submatrix p.rows p.cols)⁻¹ * V.submatrix p.rows id

/-- Add a single row and column. The bottom-right Schur complement is
the corresponding entry of the current implicit residual. -/
theorem border (p : Pivot V s) (x : A) (y : B) :
    (V.submatrix (Sum.elim p.rows (fun _ : Unit => x))
      (Sum.elim p.cols (fun _ : Unit => y))).det =
    (V.submatrix p.rows p.cols).det * (V x y - cross p x y) := by
  let M := V.submatrix p.rows p.cols
  let C := V.submatrix (fun _ : Unit => x) p.cols
  let D := V.submatrix p.rows (fun _ : Unit => y)
  let Z := V.submatrix (fun _ : Unit => x) (fun _ : Unit => y)
  have blocks : V.submatrix (Sum.elim p.rows (fun _ : Unit => x))
      (Sum.elim p.cols (fun _ : Unit => y)) = Matrix.fromBlocks M D C Z := by
    ext i j
    cases i <;> cases j <;> rfl
  let _ : Invertible M := Matrix.invertibleOfIsUnitDet M (isUnit_iff_ne_zero.mpr p.valid)
  rw [blocks, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv,
    Matrix.det_unique (Z - C * M⁻¹ * D)]
  simp only [Matrix.sub_apply, Matrix.mul_apply, M, C, D, Z, cross, Matrix.submatrix_apply, id_eq]

def enlarge (p : Pivot V s) (x : A) (y : B) (h : V x y ≠ cross p x y) :
    Pivot V (s + 1) := by
  let e : Fin (s + 1) ≃ Fin s ⊕ Unit := Fintype.equivOfCardEq (by simp)
  let r := Sum.elim p.rows (fun _ : Unit => x)
  let c := Sum.elim p.cols (fun _ : Unit => y)
  refine ⟨r ∘ e, c ∘ e, ?_⟩
  change ((V.submatrix r c).submatrix e e).det ≠ 0
  rw [Matrix.det_submatrix_equiv_self]
  unfold r c
  rw [border]
  exact mul_ne_zero p.valid (sub_ne_zero.mpr h)

theorem distinct (p : Pivot V s) : Function.Injective p.rows ∧ Function.Injective p.cols := by
  constructor
  · intro i j h
    by_contra ne
    exact p.valid (Matrix.det_zero_of_row_eq ne (by
      funext t
      simp only [Matrix.submatrix_apply,h]))
  · intro i j h
    by_contra ne
    exact p.valid (Matrix.det_zero_of_column_eq ne (by
      intro t
      simp only [Matrix.submatrix_apply,h]))

/-- These are the entries used at the next tensor-train cut. -/
theorem pointwise (p : Pivot V s) (h : V = cross p) (x : A) (y : B) :
    V x y = ∑ i, (∑ j, V x (p.cols j) * (V.submatrix p.rows p.cols)⁻¹ j i) *
      V (p.rows i) y := by
  calc
    _ = cross p x y := congrArg (fun W : Matrix A B ℝ => W x y) h
    _ = _ := by simp only [cross, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]

variable [Fintype B]

theorem lower (p : Pivot V s) : s ≤ V.rank := by
  have h := Matrix.rank_submatrix_le V p.rows p.cols
  rwa [Matrix.rank_of_det_ne_zero p.valid, Fintype.card_fin] at h

theorem exact_rank (p : Pivot V s) (h : V = cross p) : V.rank = s := by
  apply le_antisymm _ (lower p)
  calc
    _ = (cross p).rank := congrArg Matrix.rank h
    _ ≤ _ := by
      let U := V.submatrix id p.cols * (V.submatrix p.rows p.cols)⁻¹
      exact (Matrix.rank_mul_le_left U (V.submatrix p.rows id)).trans
        (U.rank_le_card_width.trans_eq (Fintype.card_fin s))

theorem rejected (p : Pivot V (R + 1)) : R < V.rank := lower p

variable [Fintype A]

/-- A complete tree of joint row/column addresses. -/
structure Addresses (A B : Type*) [Fintype A] [Fintype B] where
  tree : PvBQP.Cross.Search (A × B)
  complete : ∀ f : A × B → ℝ, PvBQP.Cross.total f tree = ∑ z, f z

def mass (p : Pivot V s) (z : A × B) := (V z.1 z.2 - cross p z.1 z.2)^2

theorem zero_iff (t : Addresses A B) (p : Pivot V s) :
    PvBQP.Cross.total (mass p) t.tree = 0 ↔ V = cross p := by
  rw [t.complete]
  unfold mass
  rw [sum_eq_zero_iff_of_nonneg (fun (z : A × B) _ => sq_nonneg (V z.1 z.2 - cross p z.1 z.2))]
  constructor
  · intro h
    ext x y
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h (x,y) (mem_univ _)))
  · intro h z _
    have point := congrArg (fun W : Matrix A B ℝ => W z.1 z.2) h
    exact sq_eq_zero_iff.mpr (sub_eq_zero.mpr point)

/-- At each binary branch choose the left child if it has positive
residual mass. The ratio test with identical weights is automatic. -/
def locate (t : Addresses A B) (p : Pivot V s) :=
  PvBQP.Cross.choose (mass p) (mass p) 1 t.tree

theorem locate_valid (t : Addresses A B) (p : Pivot V s)
    (h : PvBQP.Cross.total (mass p) t.tree ≠ 0) :
    V (locate t p).1 (locate t p).2 ≠ cross p (locate t p).1 (locate t p).2 := by
  have nz (z : A × B) : 0 ≤ mass p z := sq_nonneg _
  have pos : 0 < PvBQP.Cross.total (mass p) t.tree := by
    refine lt_of_le_of_ne ?_ (Ne.symm h)
    rw [t.complete]
    exact sum_nonneg fun z _ => nz z
  have hit := (PvBQP.Cross.search (mass p) (mass p) nz (fun _ hz => hz) t.tree 1 pos
    (one_mul _).le).1
  intro eq
  exact hit.ne' (sq_eq_zero_iff.mpr (sub_eq_zero.mpr eq))

inductive Output (V : Matrix A B ℝ) (R : ℕ) where
  | factors {s : ℕ} (p : Pivot V s) (cap : s ≤ R) (eq : V = cross p)
  | minor (p : Pivot V (R+1))

def test (t : Addresses A B) (p : Pivot V s) : Output V s :=
  if h : PvBQP.Cross.total (mass p) t.tree = 0 then
    .factors p le_rfl ((zero_iff t p).mp h)
  else
    .minor (enlarge p _ _ (locate_valid t p h))

/-- Raising the cap by one reuses the previous rejection minor. -/
def scan (V : Matrix A B ℝ) (t : Addresses A B) : (R : ℕ) → Output V R
  | 0 => test t (empty V)
  | n+1 =>
    match scan V t n with
    | .factors p cap eq => .factors p (cap.trans (Nat.le_succ n)) eq
    | .minor p => test t p

theorem factor_or_minor (V : Matrix A B ℝ) (t : Addresses A B) (R : ℕ) :
    (∃ s ≤ R, ∃ p : Pivot V s, V.rank = s ∧ V = cross p) ∨
    (R < V.rank ∧ ∃ r : Fin (R+1) → A, ∃ c : Fin (R+1) → B, (V.submatrix r c).det ≠ 0) := by
  cases scan V t R with
  | factors p cap eq => exact Or.inl ⟨_,cap,p,exact_rank p eq,eq⟩
  | minor p => exact Or.inr ⟨rejected p,p.rows,p.cols,p.valid⟩

theorem succeeds (t : Addresses A B) (h : V.rank ≤ R) :
    ∃ p : Pivot V V.rank, V = cross p := by
  rcases factor_or_minor V t R with ⟨s,_,p,e,eq⟩ | bad
  · subst s
    exact ⟨p,eq⟩
  · exact (not_lt_of_ge h bad.1).elim

omit [Fintype A] in
theorem excludes_train (p : Pivot V (R+1)) (u : Matrix A (Fin R) ℝ)
    (v : Matrix (Fin R) B ℝ) : V ≠ u * v := by
  intro eq
  have bound : V.rank ≤ R := by
    rw [eq]
    exact (Matrix.rank_mul_le_left u v).trans (u.rank_le_card_width.trans_eq (Fintype.card_fin R))
  exact (not_lt_of_ge bound) (rejected p)

/-- The list-indexed unfolding carries zeros at all addresses outside
the cut. Its finite minors therefore select only valid words. -/
def unfoldAt (v : List Bool → ℝ) (n t : ℕ) : Matrix (List Bool) (List Bool) ℝ :=
  Matrix.of fun a b => if a.length = t ∧ t + b.length = n then v (a ++ b) else 0

variable {v : List Bool → ℝ} {n t : ℕ} {r : ℕ → ℕ}

theorem row_size (p : Pivot (unfoldAt v n t) s) (i : Fin s) :
    (p.rows i).length = t := by
  by_contra bad
  apply p.valid
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  simp [unfoldAt, bad]

theorem col_size (p : Pivot (unfoldAt v n t) s) (j : Fin s) :
    t + (p.cols j).length = n := by
  by_contra bad
  apply p.valid
  apply Matrix.det_eq_zero_of_column_eq_zero j
  intro i
  simp [unfoldAt, bad]

def assemble (p : ∀ t, Pivot (unfoldAt v n t) (r t)) : PvBQP.Cross.Data where
  rank := r
  rows := fun t => (p t).rows
  cols := fun t => (p t).cols
  coeff := fun t i j =>
    (((unfoldAt v n t).submatrix (p t).rows (p t).cols)⁻¹ : Matrix (Fin (r t)) (Fin (r t)) ℝ) i j
  length := fun t i => row_size (p t) i

/-- Supply an exact pivot at each interior cut. Empty pivots suffice at
the other indices. This constructs the data for the recursive train. -/
theorem exact_train (p : ∀ t, Pivot (unfoldAt v n t) (r t))
    (ok : ∀ t, 0 < t → t < n → unfoldAt v n t = cross (p t))
    (x : List Bool) (len : x.length = n) :
    PvBQP.Cross.train (assemble p) v [] x = v x := by
  refine PvBQP.Cross.exact_cross (assemble p) v n ?_ [] x (by simpa using len)
  intro a b ha hb size
  have pos : 0 < b.length := by
    cases b with
    | nil => exact (hb rfl).elim
    | cons _ _ => simp
  have eq := pointwise (p a.length) (ok a.length ha (by omega)) a b
  have left (i) := row_size (p a.length) i
  have right (j) := col_size (p a.length) j
  simpa [PvBQP.Cross.entry, assemble, unfoldAt, size, left, right] using! eq

end
end PvBQP.RankSearch
