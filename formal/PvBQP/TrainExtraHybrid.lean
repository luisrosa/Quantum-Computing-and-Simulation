import Mathlib

/-! M5. The two distinct counters in the adaptive compiler.
An observation consists of the gate class, the exact recognition
outcome on its output and the maximum rank on that same output.
The list-only test reads recognition results only after a CCZ. -/
namespace PvBQP.Hybrid

structure Observation where
  ccz : Bool
  gaussian : Bool
  rank : ℕ

def before (c : ℕ) (g : Observation) := c + g.ccz.toNat
def after (c : ℕ) (g : Observation) := if g.gaussian then 0 else before c g

/-- A non-CCZ gate cannot turn a non-Gaussian into a Gaussian. -/
def Stable (c : ℕ) : List Observation → Prop
  | [] => True
  | g::gs => (g.ccz = false → g.gaussian = true → c = 0) ∧ Stable (after c g) gs

def gap (c : ℕ) : List Observation → ℕ
  | [] => c
  | g::gs => max (before c g) (gap (after c g) gs)

def detect (c : ℕ) (g : Observation) :=
  if g.ccz && g.gaussian then 0 else before c g

theorem detected (c : ℕ) (g : Observation)
    (stable : g.ccz = false → g.gaussian = true → c = 0) :
    detect c g = after c g := by
  obtain ⟨b,r,t⟩ := g
  cases b <;> cases r <;> simp [detect,after,before] at stable ⊢
  exact stable

/-- Stop before the first temporary expansion over cap. A restoring
CCZ is charged before the reset. -/
def accepts (K c : ℕ) : List Observation → Bool
  | [] => decide (c ≤ K)
  | g::gs => decide (before c g ≤ K) && accepts K (detect c g) gs

theorem return_test (K c : ℕ) (xs : List Observation) (h : Stable c xs) :
    accepts K c xs = true ↔ gap c xs ≤ K := by
  induction xs generalizing c with
  | nil => simp [accepts,gap]
  | cons g gs ih =>
    rw [Stable] at h
    rw [accepts, gap, detected c g h.1]
    simp only [Bool.and_eq_true, decide_eq_true_eq, ih _ h.2, max_le_iff]

/-- Peak size counts the temporary list. Work charges one quadratic
test per gate and a final quadratic readout, in units of their common
polynomial overhead. -/
def peak (a : ℕ) : List Observation → ℕ
  | [] => a
  | g::gs =>
    let b := a * 2^g.ccz.toNat
    max b (peak (if g.ccz && g.gaussian then 1 else b) gs)

def work (a : ℕ) : List Observation → ℕ
  | [] => a^2
  | g::gs =>
    let b := a * 2^g.ccz.toNat
    b^2 + work (if g.ccz && g.gaussian then 1 else b) gs

theorem return_cost (K c : ℕ) (xs : List Observation) (ok : accepts K c xs = true) :
    peak (2^c) xs ≤ 2^K ∧ work (2^c) xs ≤ (xs.length+1) * 4^K := by
  have square : (2^K : ℕ)^2 = 4^K := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  induction xs generalizing c with
  | nil =>
    simp only [accepts,decide_eq_true_eq] at ok
    have size := Nat.pow_le_pow_right (by decide : 0 < 2) ok
    simp only [peak,work,List.length_nil,zero_add,one_mul]
    exact ⟨size,(pow_le_pow_left₀ (Nat.zero_le _) size 2).trans_eq square⟩
  | cons g gs ih =>
    simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at ok
    have size : (2:ℕ)^c * 2^g.ccz.toNat ≤ 2^K := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) ok.1
    have post : (if g.ccz && g.gaussian then 1 else (2:ℕ)^c * 2^g.ccz.toNat) =
        2^(detect c g) := by
      unfold detect before
      split <;> simp [pow_add]
    obtain ⟨p,w⟩ := ih _ ok.2
    simp only [peak,work,post,List.length_cons]
    refine ⟨max_le size p,?_⟩
    have charge := (pow_le_pow_left₀ (Nat.zero_le _) size 2).trans_eq square
    rw [Nat.add_mul (gs.length+1),Nat.one_mul,Nat.add_comm _ (4^K)]
    exact add_le_add charge w

/-- The two-format cover uses the post-recognition counter instead. -/
structure Modes where
  count : ℕ
  list : Bool
  train : Bool

def retained (k R c rank : ℕ) : Modes :=
  ⟨c,decide (c ≤ k),decide (rank ≤ R)⟩

def live (s : Modes) := s.list || s.train

def update (k R : ℕ) (s : Modes) (g : Observation) : Modes :=
  ⟨after s.count g, g.gaussian || (s.list && decide (before s.count g ≤ k)),
    decide (g.rank ≤ R)⟩

/-- A lost list can restart from train-only mode on a return. At
every other step its counter cannot decrease. -/
theorem recorded (k R c rank : ℕ) (g : Observation) :
    update k R (retained k R c rank) g = retained k R (after c g) g.rank := by
  obtain ⟨b,r,d⟩ := g
  cases r
  · by_cases prev : c ≤ k
    · simp [update, retained, after, prev]
    · have high : ¬c+b.toNat ≤ k := by omega
      simp [update, retained, after, before, prev, high]
  · simp [update, retained, after]

theorem live_iff (k R c rank : ℕ) :
    live (retained k R c rank) = true ↔ c ≤ k ∨ rank ≤ R := by
  simp [live,retained]

def Covered (k R c : ℕ) : List Observation → Prop
  | [] => True
  | g::gs => (after c g ≤ k ∨ g.rank ≤ R) ∧ Covered k R (after c g) gs

inductive First (k R : ℕ) : ℕ → List Observation → ℕ → Prop where
  | here {c g gs} (gapBad : k < after c g) (rankBad : R < g.rank) :
      First k R c (g::gs) 0
  | later {c g gs i} (ok : after c g ≤ k ∨ g.rank ≤ R)
      (fail : First k R (after c g) gs i) : First k R c (g::gs) (i+1)

/-- The result is the zero-based index of the first failed gate. -/
def run (k R : ℕ) (s : Modes) : List Observation → Option ℕ
  | [] => none
  | g::gs =>
    let cur := update k R s g
    if live cur then (run k R cur gs).map Nat.succ else some 0

theorem decision (k R c rank : ℕ) (gs : List Observation) :
    run k R (retained k R c rank) gs = none ↔ Covered k R c gs := by
  induction gs generalizing c rank with
  | nil => simp [run,Covered]
  | cons g gs ih =>
    simp only [run, recorded, Covered, live_iff]
    split
    · rename_i h
      simp [h, ih]
    · rename_i h
      simp [h]

theorem first_failure (k R c rank : ℕ) (gs : List Observation) (i : ℕ)
    (fail : run k R (retained k R c rank) gs = some i) : First k R c gs i := by
  induction gs generalizing c rank i with
  | nil => simp [run] at fail
  | cons g gs ih =>
    simp only [run, recorded, live_iff] at fail
    split at fail
    · rename_i h
      cases h' : run k R (retained k R (after c g) g.rank) gs with
      | none => simp [h'] at fail
      | some j =>
        simp only [h', Option.map_some, Option.some.injEq] at fail
        subst i
        exact First.later h (ih _ _ _ h')
    · rename_i h
      simp only [Option.some.injEq] at fail
      subst i
      exact First.here (by omega) (by omega)

end PvBQP.Hybrid
