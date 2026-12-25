import Mathlib

/-! M5. Choosing the representation caps, charging all failed runs, and
deleting gates outside a backward observable cone. -/
namespace PvBQP.Adaptive
open Finset

variable {T : Type*}

/-- A profile records the actual gap and unfolding rank at each prefix. -/
def Cover (gap rank : T → ℕ) (k R : ℕ) : Prop :=
  ∀ t, gap t ≤ k ∨ rank t ≤ R

theorem monotone_cover {gap rank : T → ℕ} {k R j D : ℕ}
    (ok : Cover gap rank k R) (hk : k ≤ j) (hr : R ≤ D) :
    Cover gap rank j D := by
  intro t
  rcases ok t with h | h
  · exact Or.inl (h.trans hk)
  · exact Or.inr (h.trans hr)

theorem power_cover {gap rank : T → ℕ} {k R j : ℕ}
    (ok : Cover gap rank k R) (h : max (2^k) R ≤ 2^j) : Cover gap rank j (2^j) := by
  apply monotone_cover ok _ ((le_max_right _ _).trans h)
  by_contra! ne
  exact (not_lt_of_ge ((le_max_left _ _).trans h))
    (pow_lt_pow_right₀ (by decide : (1:ℕ) < 2) ne)

/-- If the tester at budget u costs at most work u, the total cost is
bounded by (2T+1) work(2T) for every attainable scale T. -/
theorem doubling {gap rank : T → ℕ} {k R : ℕ} (ok : Cover gap rank k R)
    (work actual : ℕ → ℕ) (mono : Monotone work) (charge : ∀ i, actual i ≤ work (2^i)) :
    let M := max (2^k) R
    ∃ j : ℕ, Cover gap rank j (2^j) ∧ (∀ i < j, ¬ Cover gap rank i (2^i)) ∧
      2^j ≤ 2*M ∧ (∑ i ∈ range (j+1), actual i) ≤ (2*M+1) * work (2*M) := by
  classical
  let M := max (2^k) R
  have grow (i : ℕ) : i+1 ≤ 2^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ]
      omega
  have existsGood : ∃ i, Cover gap rank i (2^i) :=
    ⟨M, power_cover ok ((Nat.le_succ M).trans (grow M))⟩
  let j := Nat.find existsGood
  have first : ∀ i < j, ¬ Cover gap rank i (2^i) := fun _ h => Nat.find_min existsGood h
  have limit : 2^j ≤ 2*M := by
    by_cases z : j = 0
    · have nz : 0 < M := lt_of_lt_of_le (by positivity : (0:ℕ) < 2^k) (le_max_left _ _)
      rw [z, pow_zero]
      omega
    · have below : 2^(j-1) < M := by
        by_contra! h
        exact first (j-1) (by omega) (power_cover ok h)
      rw [show j = (j-1)+1 by omega, pow_succ]
      omega
  refine ⟨j, Nat.find_spec existsGood, first, limit, ?_⟩
  calc
    _ ≤ ∑ _i ∈ range (j+1), work (2*M) := by
      apply sum_le_sum
      intro i hi
      have ij := Nat.le_of_lt_succ (mem_range.mp hi)
      exact (charge i).trans (mono ((Nat.pow_le_pow_right (by decide : 0 < 2) ij).trans limit))
    _ = (j+1)*work (2*M) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by have := grow j; omega)

variable {G X U : Type*} [DecidableEq U]

/-- Gates arrive in reverse chronological order. -/
def cone (support : G → Finset U) (S : Finset U) : List G → List G
  | [] => []
  | g :: gs =>
      if Disjoint S (support g) then cone support S gs
      else g :: cone support (S ∪ support g) gs

theorem cone_correct (support : G → Finset U) (localOn : X → Finset U → Prop)
    (back : X → G → X)
    (outside : ∀ x S g, localOn x S → Disjoint S (support g) → back x g = x)
    (inside : ∀ x S g, localOn x S → localOn (back x g) (S ∪ support g))
    (gs : List G) (x : X) (S : Finset U) (hx : localOn x S) :
    (cone support S gs).foldl back x = gs.foldl back x := by
  induction gs generalizing S x with
  | nil => rfl
  | cons g gs ih =>
    by_cases h : Disjoint S (support g)
    · rw [cone, if_pos h, List.foldl_cons, outside x S g hx h]
      exact ih _ _ hx
    · rw [cone, if_neg h, List.foldl_cons, List.foldl_cons]
      exact ih _ _ (inside x S g hx)

end PvBQP.Adaptive
