import PvBQP.Interpolation

/-! M3. Capped evaluation of a product of series of linear operators.
A label can encode a Clifford word. The local expansion is allowed to
depend on the current word and Taylor order, so later branch choices
need not be fixed before the traversal. -/
namespace PvBQP.JetTraversal
open Finset

variable {S A : Type} [AddCommGroup A] [Module ℂ A]

inductive Choice (S : Type)
  | one (a : ℂ) (s : S)
  | split (a : ℂ) (s : S) (b : ℂ) (t : S)

structure Result (A : Type) where
  ok : Bool
  value : A
  visits : ℕ

noncomputable def decode (label : S → A) : Choice S → A
  | .one a s => a • label s
  | .split a s b t => a • label s + b • label t

/-- Charge the inspection of the choice even when a split would exceed
the remaining budget. A legal split consumes one unit on each branch. -/
noncomputable def descend (child : S → ℕ → Result A) : Choice S → ℕ → Result A
  | .one a s, K =>
      let u := child s K
      ⟨u.ok, a • u.value, 1 + u.visits⟩
  | .split _ _ _ _, 0 => ⟨false, 0, 1⟩
  | .split a s b t, K+1 =>
      let u := child s K
      let v := child t K
      ⟨u.ok && v.ok, a • u.value + b • v.value, 1 + u.visits + v.visits⟩

/-- For target order q, allocate q-j to this position and j to its
continuation. All children are charged even if one reports failure. -/
noncomputable def run (label : S → A) (select : ℕ → S → ℕ → Choice S) :
    ℕ → S → ℕ → ℕ → Result A
  | 0, s, q, _ => ⟨true, if q = 0 then label s else 0, 1⟩
  | n+1, s, q, K =>
      let branch := fun j =>
        descend (fun t k => run label select n t j k) (select n s (q-j)) K
      ⟨(List.range (q+1)).all (fun j => (branch j).ok),
        ∑ j ∈ range (q+1), (branch j).value,
        1 + ∑ j ∈ range (q+1), (branch j).visits⟩

/-- The reference expression is the full, uncapped product. -/
noncomputable def series (T : ℕ → ℕ → Module.End ℂ A) :
    ℕ → PowerSeries (Module.End ℂ A)
  | 0 => 1
  | n+1 => series T n * PowerSeries.mk (T n)

theorem convolution (T : ℕ → ℕ → Module.End ℂ A) (n q : ℕ) (x : A) :
    PowerSeries.coeff q (series T (n+1)) x =
      ∑ j ∈ range (q+1), PowerSeries.coeff j (series T n) (T n (q-j) x) := by
  rw [series, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    LinearMap.sum_apply]
  apply sum_congr rfl
  intro j _
  simp only [PowerSeries.coeff_mk, Module.End.mul_apply]

theorem local_exact (label : S → A) (child : S → ℕ → Result A)
    (L : Module.End ℂ A)
    (ind : ∀ s k, (child s k).ok = true → (child s k).value = L (label s))
    (c : Choice S) (K : ℕ) (ok : (descend child c K).ok = true) :
    (descend child c K).value = L (decode label c) := by
  cases c with
  | one a s =>
    change (child s K).ok = true at ok
    change a • (child s K).value = L (a • label s)
    rw [ind s K ok, map_smul]
  | split a s b t =>
    cases K with
    | zero => simp [descend] at ok
    | succ k =>
      change ((child s k).ok && (child t k).ok) = true at ok
      have h : (child s k).ok = true ∧ (child t k).ok = true := by simpa using ok
      change a • (child s k).value + b • (child t k).value = L (a • label s + b • label t)
      rw [ind s k h.1, ind t k h.2, map_add, map_smul, map_smul]

/-- Only a single-position expansion law is required. The reference
product need not be truncated or evaluated as part of the algorithm. -/
theorem exact_coefficient (label : S → A) (select : ℕ → S → ℕ → Choice S)
    (T : ℕ → ℕ → Module.End ℂ A)
    (step : ∀ n s j, decode label (select n s j) = T n j (label s))
    (n : ℕ) (s : S) (q K : ℕ) (ok : (run label select n s q K).ok = true) :
    (run label select n s q K).value = PowerSeries.coeff q (series T n) (label s) := by
  induction n generalizing s q K with
  | zero =>
    rw [series, PowerSeries.coeff_one]
    by_cases h : q = 0 <;> simp [run,h]
  | succ n ih =>
    let branch := fun j => descend (fun t k => run label select n t j k) (select n s (q-j)) K
    change (List.range (q+1)).all (fun j => (branch j).ok) = true at ok
    have all : ∀ j ∈ range (q+1), (branch j).ok = true := by simpa using ok
    rw [convolution]
    change (∑ j ∈ range (q+1), (branch j).value) = _
    apply sum_congr rfl
    intro j hj
    rw [← step]
    exact local_exact label (fun t k => run label select n t j k)
      (PowerSeries.coeff j (series T n)) (fun t k => ih t j k) _ K (all j hj)

/-- The binomial counts all nonnegative allocations to n positions with
total order at most q. The remaining order is a slack coordinate. -/
def capacity (n q K : ℕ) := 2^K * (q+n).choose n

def bound (n q K : ℕ) := (2*n+1) * capacity n q K

theorem capacity_pos (n q K : ℕ) : 0 < capacity n q K :=
  Nat.mul_pos (by positivity) (Nat.choose_pos (by omega))

theorem allocations (n q K : ℕ) :
    (∑ j ∈ range (q+1), capacity n j K) = capacity (n+1) q K := by
  unfold capacity
  rw [← mul_sum, Nat.sum_range_add_choose, Nat.add_assoc]

theorem split_charge (n q K : ℕ) :
    bound n q (K+1) = bound n q K + bound n q K := by
  unfold bound capacity
  rw [pow_succ]
  ring

theorem local_visits (child : S → ℕ → Result A) (n q : ℕ)
    (ind : ∀ s k, (child s k).visits ≤ bound n q k) (c : Choice S) (K : ℕ) :
    (descend child c K).visits ≤ 1 + bound n q K := by
  cases c with
  | one a s => exact Nat.add_le_add (le_refl 1) (ind s K)
  | split a s b t =>
    cases K with
    | zero => exact Nat.le_add_right _ _
    | succ k =>
      change 1 + (child s k).visits + (child t k).visits ≤ _
      rw [split_charge]
      have hs := ind s k
      have ht := ind t k
      omega

/-- An unconditional bound on the number of calls and inspected choices.
This includes all failed branches, without using the expansion law. -/
theorem visits (label : S → A) (select : ℕ → S → ℕ → Choice S)
    (n : ℕ) (s : S) (q K : ℕ) :
    (run label select n s q K).visits ≤ bound n q K := by
  induction n generalizing s q K with
  | zero =>
    change 1 ≤ (2*0+1) * capacity 0 q K
    have h := capacity_pos 0 q K
    omega
  | succ n ih =>
    let branch := fun j => descend (fun t k => run label select n t j k) (select n s (q-j)) K
    have each (j : ℕ) : (branch j).visits ≤ (2*n+2) * capacity n j K := by
      refine (local_visits (fun t k => run label select n t j k) n j
        (fun t k => ih t j k) (select n s (q-j)) K).trans ?_
      unfold bound
      have h := capacity_pos n j K
      nlinarith
    change 1 + (∑ j ∈ range (q+1), (branch j).visits) ≤ _
    calc
      _ ≤ 1 + ∑ j ∈ range (q+1), (2*n+2) * capacity n j K :=
        Nat.add_le_add (le_refl 1) (sum_le_sum fun j _ => each j)
      _ = 1 + (2*n+2) * capacity (n+1) q K := by rw [← mul_sum, allocations]
      _ ≤ _ := by
        unfold bound
        rw [show 2*(n+1)+1 = (2*n+2)+1 by omega, Nat.add_mul (2*n+2), one_mul]
        have h := capacity_pos (n+1) q K
        omega

theorem monotone_order (n q r K : ℕ) (le : q ≤ r) : bound n q K ≤ bound n r K :=
  Nat.mul_le_mul_left (2*n+1) (Nat.mul_le_mul_left (2^K)
    (Nat.choose_le_choose n (show q+n ≤ r+n by omega)))

/-- All target coefficients at all attempted anchors. With n = 2m, the
extra factor (r+1)(4m+1) is polynomial. -/
theorem grid_visits {J : Type} [Fintype J]
    (label : S → A) (select : J → ℕ → S → ℕ → Choice S)
    (s : J → S) (m r K : ℕ) :
    (∑ a, ∑ q ∈ range (r+1), (run label (select a) (2*m) (s a) q K).visits) ≤
      Fintype.card J * (r+1) * (4*m+1) * 2^K * (2*m+r).choose r := by
  calc
    _ ≤ ∑ _a : J, ∑ _q ∈ range (r+1), bound (2*m) r K := by
      apply sum_le_sum
      intro a _
      apply sum_le_sum
      intro q hq
      exact (visits _ _ _ _ _ _).trans
        (monotone_order _ _ _ _ (Nat.le_of_lt_succ (mem_range.mp hq)))
    _ = _ := by
      simp only [sum_const, card_univ, card_range, nsmul_eq_mul, Nat.cast_id, bound, capacity]
      rw [Nat.add_comm r (2*m), Nat.choose_symm_add]
      ring

/-- Maximum number of binary decisions on any branch before capping. -/
def localDepth (cost : S → ℕ) : Choice S → ℕ
  | .one _ s => cost s
  | .split _ s _ t => max (cost s) (cost t) + 1

def depth (select : ℕ → S → ℕ → Choice S) : ℕ → S → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, s, q => (range (q+1)).sup (fun j =>
      localDepth (fun t => depth select n t j) (select n s (q-j)))

theorem local_cap (child : S → ℕ → Result A) (cost : S → ℕ)
    (ind : ∀ s k, (child s k).ok = true ↔ cost s ≤ k)
    (c : Choice S) (K : ℕ) :
    (descend child c K).ok = true ↔ localDepth cost c ≤ K := by
  cases c with
  | one _ s => exact ind s K
  | split _ s _ t =>
    cases K with
    | zero => simp [descend, localDepth]
    | succ k => simp [descend, localDepth, ind]

/-- Success is independent of the numerical labels. -/
theorem cap_iff (label : S → A) (select : ℕ → S → ℕ → Choice S)
    (n : ℕ) (s : S) (q K : ℕ) :
    (run label select n s q K).ok = true ↔ depth select n s q ≤ K := by
  induction n generalizing s q K with
  | zero => simp [run,depth]
  | succ n ih =>
    let branch := fun j => descend (fun t k => run label select n t j k) (select n s (q-j)) K
    rw [depth, Finset.sup_le_iff]
    change (List.range (q+1)).all (fun j => (branch j).ok) = true ↔ _
    have e (j : ℕ) : (branch j).ok = true ↔
        localDepth (fun t => depth select n t j) (select n s (q-j)) ≤ K :=
      local_cap (fun t k => run label select n t j k) (fun t => depth select n t j)
        (fun t k => ih t j k) (select n s (q-j)) K
    have all : (List.range (q+1)).all (fun j => (branch j).ok) = true ↔
        ∀ j ∈ range (q+1), (branch j).ok = true := by simp
    rw [all]
    exact ⟨fun ok j hj => (e j).mp (ok j hj), fun fits j hj => (e j).mpr (fits j hj)⟩

noncomputable def accuracy (d : ℕ) (M ε : ℝ) :=
  (ε/2) / ((d : ℝ) * M^(d-1))

/-- The structural order-zero coverage criterion and the arbitrary-node
reconstruction. Grid samples are indexed by their points on the circle.
The hypotheses describe the unexpanded observable, clipped samples, and
the accuracy of the weights used after the successful subset is chosen. -/
theorem covered (label : S → A) (select : ℂ → ℕ → S → ℕ → Choice S)
    (T : ℂ → ℕ → ℕ → Module.End ℂ A) (init : ℂ → S) (obs : A → ℂ)
    (step : ∀ z n s j, decode label (select z n s j) = T z n j (label s))
    (n K D : ℕ) (G : Finset ℂ) (M ε : ℝ) (pos : 0 < M)
    (unit : ∀ z ∈ G, ‖z‖ = 1)
    (sep : ∀ z ∈ G, ∀ w ∈ G, w ≠ z → 2/M ≤ ‖z-w‖)
    (p : Polynomial ℂ) (degree : p.natDegree ≤ 2*D)
    (sample : ∀ z ∈ G, p.eval z =
      z^D * obs (PowerSeries.coeff 0 (series (T z) n) (label (init z))))
    (enough : 2*D+1 ≤ (G.filter (fun z => depth (select z) n (init z) 0 ≤ K)).card)
    (y : ℂ → ℂ) (clip : ∀ z ∈ G, ‖y z‖ ≤ 1)
    (noise : ∀ z ∈ G, (run label (select z) n (init z) 0 K).ok = true →
      ‖y z - obs (run label (select z) n (init z) 0 K).value‖ ≤ accuracy (2*D+1) M ε) :
    ∃ U ⊆ G, U.card = 2*D+1 ∧
      (∀ z ∈ U, (run label (select z) n (init z) 0 K).ok = true) ∧
      ∀ v : ℂ → ℂ, (∀ z ∈ U, ‖v z - M3.gridWeight U D z‖ ≤ (ε/2) / (U.card : ℝ)) →
        |(∑ z ∈ U, v z * y z).re - (p.eval 1).re| ≤ ε := by
  obtain ⟨U,hU,size⟩ := exists_subset_card_eq enough
  have subset : U ⊆ G := fun _ h => (mem_filter.mp (hU h)).1
  have ok (z : ℂ) (hz : z ∈ U) : (run label (select z) n (init z) 0 K).ok = true :=
    (cap_iff _ _ _ _ _ _).mpr (mem_filter.mp (hU hz)).2
  refine ⟨U,subset,size,ok,fun v hv => ?_⟩
  let x := fun z => obs (run label (select z) n (init z) 0 K).value
  have exact_at (z : ℂ) (hz : z ∈ U) : p.eval z = z^D * x z := by
    unfold x
    rw [exact_coefficient label (select z) (T z) (step z) n (init z) 0 K (ok z hz)]
    exact sample z (subset hz)
  have d : 0 < (U.card : ℝ) := by rw [size]; positivity
  have budget : (U.card : ℝ) * ((ε/2)/(U.card : ℝ)) ≤ ε/2 := by
    rw [mul_div_cancel₀ _ d.ne']
  have h := M3.erased_grid D U size p degree x y v M (accuracy (2*D+1) M ε)
    ((ε/2)/(U.card : ℝ)) (ε/2) pos (fun z hz => unit z (subset hz))
    (fun z hz w hw => sep z (subset hz) w (subset hw)) exact_at
    (fun z hz => clip z (subset hz)) (fun z hz => noise z (subset hz) (ok z hz)) hv budget
  apply h.trans
  rw [← size, accuracy, mul_div_cancel₀ _ (show (U.card : ℝ) * M^(U.card-1) ≠ 0 by positivity)]
  linarith

#print axioms exact_coefficient
#print axioms grid_visits
#print axioms cap_iff
#print axioms covered
end PvBQP.JetTraversal
