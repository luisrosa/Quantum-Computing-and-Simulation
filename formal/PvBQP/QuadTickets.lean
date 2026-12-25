import PvBQP.M4

/-! Exact sampling from integer endpoint counts. Each fork asks for the
left subtree's ticket count. Its sibling count is unnecessary. -/
namespace PvBQP.Tickets
open Finset

variable {Z : Type} [Fintype Z]

inductive Tree (A : Type) where
  | leaf (a : A) (weight : ℕ)
  | fork (left right : Tree A)

variable {A : Type}

def size : Tree A → ℕ
  | .leaf _ n => n
  | .fork l r => size l + size r

def select : Tree A → ℕ → A
  | .leaf z _, _ => z
  | .fork l r, i => if i < size l then select l i else select r (i - size l)

def height : Tree A → ℕ
  | .leaf _ _ => 0
  | .fork l r => max (height l) (height r) + 1

def queries : Tree A → ℕ → ℕ
  | .leaf _ _, _ => 0
  | .fork l r, i =>
      if i < size l then queries l i + 1 else queries r (i - size l) + 1

theorem query_bound (t : Tree A) (i : ℕ) : queries t i ≤ height t := by
  induction t generalizing i with
  | leaf => simp [queries, height]
  | fork l r left right =>
    rw [queries, height]
    split
    · exact Nat.add_le_add_right ((left _).trans (le_max_left _ _)) _
    · exact Nat.add_le_add_right ((right _).trans (le_max_right _ _)) _

def weight [DecidableEq A] : Tree A → A → ℕ
  | .leaf y n, z => if y = z then n else 0
  | .fork l r, z => weight l z + weight r z

/-- The decoder allocates exactly the sum of the weights at leaves
bearing the requested label. Duplicate output labels are allowed. -/
theorem exact_count [DecidableEq A] (t : Tree A) (z : A) :
    (∑ i ∈ range (size t), if select t i = z then 1 else 0) = weight t z := by
  induction t with
  | leaf y n =>
    by_cases h : y = z <;> simp [size, select, weight, h]
  | fork l r left right =>
    rw [size, weight, sum_range_add, ← left, ← right]
    apply congrArg₂ (· + ·)
    · refine sum_congr rfl ?_
      intro i hi
      rw [select, if_pos (mem_range.mp hi)]
    · refine sum_congr rfl ?_
      intro i _
      rw [select, if_neg (show ¬ (size l + i < size l) by omega), Nat.add_sub_cancel_left]

/-- Constrain all prefix counts to an event. This does not require
retrying a sampled endpoint when a rare event is imposed. -/
def restrict (E : A → Prop) [DecidablePred E] : Tree A → Tree A
  | .leaf z n => .leaf z (if E z then n else 0)
  | .fork l r => .fork (restrict E l) (restrict E r)

theorem conditional [DecidableEq A] (E : A → Prop) [DecidablePred E]
    (t : Tree A) (z : A) :
    weight (restrict E t) z = (if E z then weight t z else 0) ∧
    height (restrict E t) = height t := by
  induction t with
  | leaf y n =>
    by_cases h : y = z <;> simp [weight, height, restrict, h]
  | fork l r left right =>
    by_cases h : E z <;> simp [restrict, weight, height, left.1, left.2, right.1, right.2, h]

theorem total [DecidableEq Z] (t : Tree Z) : ∑ z, weight t z = size t := by
  induction t with
  | leaf y n => simp [weight, size]
  | fork l r left right => simp [weight, size, sum_add_distrib, left, right]

/-- Select the original labels by enumerating all binary strings once. -/
def binary : (b : ℕ) → ((Fin b → Bool) → A) → ((Fin b → Bool) → ℕ) → Tree A
  | 0, f, w => .leaf (f (fun _ => false)) (w (fun _ => false))
  | b+1, f, w =>
    .fork (binary b (fun x => f (Fin.cons false x)) (fun x => w (Fin.cons false x)))
          (binary b (fun x => f (Fin.cons true x)) (fun x => w (Fin.cons true x)))

theorem binary_height (b : ℕ) (f : (Fin b → Bool) → A) (w : (Fin b → Bool) → ℕ) :
    height (binary b f w) = b := by
  induction b with
  | zero => rfl
  | succ b ih => simp [binary, height, ih]

theorem binary_weight [DecidableEq A] (b : ℕ) (f : (Fin b → Bool) → A)
    (w : (Fin b → Bool) → ℕ) (hf : Function.Injective f) (z : Fin b → Bool) :
    weight (binary b f w) (f z) = w z ∧
    (∀ a, (∀ k, f k ≠ a) → weight (binary b f w) a = 0) := by
  induction b with
  | zero =>
    have eq : (fun _ : Fin 0 => false) = z := by funext i; exact Fin.elim0 i
    rw [binary, eq]
    exact ⟨by simp [weight], fun a h => by simp [weight, h z]⟩
  | succ b ih =>
    have inj (c : Bool) : Function.Injective (fun x : Fin b → Bool => f (Fin.cons c x)) := by
      intro x y e
      have h := hf e
      funext i
      simpa using congrFun h (Fin.succ i)
    let t := fun i : Fin b => z i.succ
    have left := ih (fun x => f (Fin.cons false x)) (fun x => w (Fin.cons false x)) (inj false) t
    have right := ih (fun x => f (Fin.cons true x)) (fun x => w (Fin.cons true x)) (inj true) t
    rw [binary]
    constructor
    · have hz : Fin.cons (z 0) t = z := by
        funext i
        cases i using Fin.cases <;> simp [t]
      rw [weight]
      cases h : z 0
      · rw [h] at hz
        rw [right.2 _ (by
          intro k e
          have hh := congrFun (hf e) 0
          simp [h] at hh), add_zero]
        simpa only [hz] using left.1
      · rw [h] at hz
        rw [left.2 _ (by
          intro k e
          have hh := congrFun (hf e) 0
          simp [h] at hh), zero_add]
        simpa only [hz] using right.1
    · intro a ha
      rw [weight, left.2 a (fun x => ha _), right.2 a (fun x => ha _), add_zero]

/-- With a prefix mass oracle, each valid ticket uses at most b queries.
The conclusion also gives the exact ticket count of every label. -/
theorem bounded_sampling [DecidableEq Z] (b : ℕ) (f : (Fin b → Bool) ≃ Z) (n : Z → ℕ)
    (norm : ∑ z, n z = 2^b) :
    ∃ t : Tree Z, size t = 2^b ∧ (∀ i, queries t i ≤ b) ∧
      ∀ z, (∑ i ∈ range (2^b), if select t i = z then 1 else 0) = n z := by
  let t := binary b f (n ∘ f)
  have hz (z : Z) : weight t z = n z := by
    obtain ⟨x,rfl⟩ := f.surjective z
    exact (binary_weight b f _ f.injective x).1
  have hs : size t = 2^b := by rw [← total]; simpa only [hz] using norm
  refine ⟨t, hs, fun i => (query_bound t i).trans (binary_height b f (n ∘ f)).le, ?_⟩
  intro z
  rw [← hs, exact_count, hz]

/-- A normalized quadratic-fiber law has a largest feasible rank, and
the counts automatically have the common factor and witness needed for
the sharp ticket-depth theorem. The equality for a competitor is the
cross-multiplied probability equality after padding paths to k bits. -/
theorem optimum (n rank : Z → ℕ) (b d : ℕ)
    (norm : ∑ z, n z = 2^b)
    (shape : ∀ z, n z ≠ 0 → n z = 2^(d-rank z) ∧ rank z ≤ d) :
    ∃ z, n z ≠ 0 ∧ (∀ y, n y ≠ 0 → rank y ≤ rank z) ∧
      d - rank z ≤ b ∧
      (∃ m : Z → ℕ, (∑ y, m y = 2^(b-(d-rank z))) ∧ ∀ y, n y = 2^(d-rank z) * m y) ∧
      ∀ (k : ℕ) (u : Z → ℕ), (∀ y, n y * 2^k = u y * 2^b) → b-(d-rank z) ≤ k := by
  classical
  let S := univ.filter (fun z => n z ≠ 0)
  have nonempty : S.Nonempty := by
    by_contra hn
    have zero (z : Z) : n z = 0 := by
      by_contra h
      exact hn ⟨z, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    simp only [zero, sum_const_zero] at norm
    exact (by positivity : (0 : ℕ) < 2^b).ne norm
  obtain ⟨z, hz, best⟩ := exists_max_image S rank nonempty
  have good := (mem_filter.mp hz).2
  have maxrank (y : Z) (hy : n y ≠ 0) := best y (mem_filter.mpr ⟨mem_univ _,hy⟩)
  have attain := (shape z good).1
  have le : 2^(d-rank z) ≤ (2:ℕ)^b := by
    rw [← attain, ← norm]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ z)
  have ht : d-rank z ≤ b := by
    by_contra! bad
    exact (not_lt_of_ge le) (pow_lt_pow_right₀ (by decide : (1:ℕ)<2) bad)
  have divides (y : Z) : 2^(d-rank z) ∣ n y := by
    by_cases h : n y = 0
    · rw [h]; exact dvd_zero _
    rw [(shape y h).1]
    exact pow_dvd_pow _ (Nat.sub_le_sub_left (maxrank y h) d)
  exact ⟨z,good,maxrank,ht,PvBQP.M4.ticket_depth n b _ ht norm divides ⟨z,attain⟩⟩

#print axioms exact_count
#print axioms conditional
#print axioms bounded_sampling
#print axioms optimum
end PvBQP.Tickets
