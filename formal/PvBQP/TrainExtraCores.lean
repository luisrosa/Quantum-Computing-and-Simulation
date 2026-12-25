import PvBQP.TrainBound

/-! M5. Adjacent overlaps evaluate the descending projection product
pointwise. Each prefix has its own set of addresses and bond dimension. -/
namespace PvBQP.Overlap
open Finset PvBQP.M5
noncomputable section

structure Basis where
  rank : ℕ
  rows : Finset (List Bool)
  col : Fin rank → List Bool → ℝ
  inv : Fin rank → Fin rank → ℝ

def coefficient (U : Basis) (i : Fin U.rank) (v : List Bool → ℝ) :=
  ∑ j, U.inv i j * ∑ p ∈ U.rows, U.col j p * v p

def project (U : Basis) (v : List Bool → ℝ) (p : List Bool) :=
  ∑ i, U.col i p * coefficient U i v

def middle (U V : Basis) (z : Bool) (i : Fin U.rank) (j : Fin V.rank) :=
  coefficient U i (fun p => V.col j (p ++ [z]))

/-- The final physical bit has already been fixed in v. -/
def chain (v : List Bool → ℝ) : List (Bool × Basis) → List Bool → ℝ
  | [], p => v p
  | (z,V) :: xs, p => project V (chain v xs) (p ++ [z])

def cores (v : List Bool → ℝ) (U : Basis) : List (Bool × Basis) → Fin U.rank → ℝ
  | [], i => coefficient U i v
  | (z,V) :: xs, i => ∑ j, middle U V z i j * cores v V xs j

theorem mixing (U V : Basis) (z : Bool) (i : Fin U.rank) (w : Fin V.rank → ℝ) :
    coefficient U i (fun p => ∑ j, V.col j (p ++ [z]) * w j) =
      ∑ j, middle U V z i j * w j := by
  simp only [middle, coefficient, mul_sum, sum_mul, mul_assoc]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem insert_kernel (U V : Basis) (z : Bool) (i : Fin U.rank) (v : List Bool → ℝ) :
    coefficient U i (fun p => project V v (p ++ [z])) =
      ∑ j, middle U V z i j * coefficient V j v :=
  mixing U V z i (fun j => coefficient V j v)

theorem core_product (U : Basis) (v : List Bool → ℝ) (xs : List (Bool × Basis))
    (i : Fin U.rank) : cores v U xs i = coefficient U i (chain v xs) := by
  induction xs generalizing U with
  | nil => rfl
  | cons pair xs ih =>
    obtain ⟨z,V⟩ := pair
    rw [cores]
    have step : chain v ((z,V)::xs) = fun p => project V (chain v xs) (p ++ [z]) := by
      funext p
      rfl
    rw [step, insert_kernel]
    exact sum_congr rfl fun j _ => by rw [ih]

/-- The empty middle chain gives the two-bit case. No nesting of the
column spaces is used. -/
theorem adjacent_cores (U : Basis) (z : Bool) (xs : List (Bool × Basis))
    (v : List Bool → ℝ) :
    (∑ i, U.col i [z] * cores v U xs i) = chain v ((z,U)::xs) [] := by
  rw [chain]
  simp only [core_product, project, List.nil_append]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem uniform (v : E) (xs : List (CutSearch v)) (ε : ℝ) (nonempty : 0 < xs.length)
    (alloc : ∀ x ∈ xs, x.e = ε / xs.length) :
    ‖v - run v (xs.map CutSearch.cut)‖^2 ≤ ε ∧ ‖run v (xs.map CutSearch.cut)‖ ≤ ‖v‖ := by
  have count (ys : List (CutSearch v)) (h : ∀ x ∈ ys, x.e = ε / xs.length) :
      (ys.map CutSearch.e).sum = (ys.length:ℝ) * (ε / xs.length) := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        h y (by simp), ih (fun x hx => h x (List.mem_cons_of_mem y hx))]
      ring
  have pos : (0:ℝ) < xs.length := by exact_mod_cast nonempty
  have size := (count xs alloc).trans (mul_div_cancel₀ _ pos.ne')
  exact ⟨(train_budget v xs).1.trans_eq size, (train_budget v xs).2.1⟩

end
end PvBQP.Overlap
