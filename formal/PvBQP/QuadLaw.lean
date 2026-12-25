import PvBQP.AffRank
import PvBQP.AffSupport
import PvBQP.QuadTickets

/-! M1 and M4. The polarization is computed from the original Boolean
phase. Its rank witness consists of independent equations for its radical. -/
namespace PvBQP.QuadLaw
open Finset PvBQP.AffRank
variable {V : Type} [AddCommGroup V]

def pol (f : V → Bit) (x y : V) : Bit := f (x+y) + f x + f y + f 0

def rad (f : V → Bit) (h : V) : Prop := ∀ x, pol f x h = 0

def good (f : V → Bit) : Prop := ∀ h, rad f h → f h = f 0

def quadratic (f : V → Bit) : Prop :=
  ∀ x y h, pol f (x+y) h = pol f x h + pol f y h

theorem sign_add : ∀ a b : Bit, sign (a+b) = sign a * sign b := by decide

theorem sign_unit : ∀ a : Bit, sign a = 1 ∨ sign a = -1 := by decide

theorem sign_sq : ∀ a : Bit, sign a ^ 2 = 1 := by decide

theorem centered_add (f : V → Bit) (x h : V) (hh : rad f h) :
    f (x+h) + f 0 = (f x + f 0) + (f h + f 0) := by
  have e : ∀ a b c d : Bit, a+b+c+d = 0 → a+d = (b+d)+(c+d) := by decide
  exact e _ _ _ _ (hh x)

theorem centered_polar (f : V → Bit) (x h : V) :
    sign (f (x+h) + f 0) =
      sign (f x + f 0) * sign (f h + f 0) * sign (pol f x h) := by
  have eq : ∀ a b c d : Bit,
      sign (a+d) = sign (b+d) * sign (c+d) * sign (a+b+c+d) := by decide
  exact eq _ _ _ _

variable [Fintype V]

theorem gauss_square (f : V → Bit) (quad : quadratic f)
    [DecidablePred (rad f)] [Decidable (good f)] :
    (∑ x, sign (f x)) ^ 2 = if good f then
      (Fintype.card V : ℤ) * ∑ h, (if rad f h then (1:ℤ) else 0) else 0 := by
  have tr : ∀ a : Bit, sign a = 1 ↔ a = 0 := by decide
  have ctr : ∀ a b : Bit, sign (a+b) = 1 ↔ a = b := by decide
  have formula := PvBQP.M4.quadratic_fiber (fun x => sign (f x + f 0))
    (fun x h => sign (pol f x h)) (fun _ => sign_sq _) (centered_polar f)
    (fun x y h => by rw [quad x y h, sign_add]) (fun _ _ => sign_unit _)
    (rad f) (by intro h; simp only [rad, tr])
    (good f) (by simp only [good, ctr])
  rw [← formula]
  simp only [sign_add, ← sum_mul, mul_pow, sign_sq, mul_one]

/-- Rank r is given as a surjection onto r coordinates with the same
kernel as the polarization. Compute the radical size by double counting. -/
theorem kernel_size (f : V → Bit) (d r : ℕ)
    (card : Fintype.card V = 2^d) (M : V →+ (Fin r → Bit))
    (onto : Function.Surjective M) (ker : ∀ h, M h = 0 ↔ rad f h)
    [DecidablePred (rad f)] :
    r ≤ d ∧ (∑ h, if rad f h then (1:ℤ) else 0) = 2^(d-r) := by
  let S := univ.filter (fun x => M x = 0)
  have eq : 2^d = S.card * 2^r := by
    have bit : Fintype.card Bit = 2 := ZMod.card 2
    have c : Fintype.card (Fin r → Bit) = 2^r := by
      rw [Fintype.card_fun, Fintype.card_fin, bit]
    rw [← card, ← c]
    exact PvBQP.AffSupport.fiber_size M onto 0
  have le : 2^r ≤ (2:ℕ)^d := by
    rw [eq]
    apply Nat.le_mul_of_pos_left
    exact card_pos.mpr ⟨0,mem_filter.mpr ⟨mem_univ _,map_zero M⟩⟩
  have rank : r ≤ d := by
    by_contra! h
    exact (not_lt_of_ge le) (pow_lt_pow_right₀ (by decide : (1:ℕ)<2) h)
  have size : S.card = 2^(d-r) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^r by positivity)
    rw [← pow_add, Nat.add_sub_of_le rank, eq, Nat.mul_comm]
  refine ⟨rank, ?_⟩
  have ind (h : V) : (if rad f h then (1:ℤ) else 0) =
      (if M h = 0 then 1 else 0) := if_congr (ker h).symm rfl rfl
  simp only [ind, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast size

theorem point_mass (f : V → Bit) (quad : quadratic f) (d r : ℕ)
    (card : Fintype.card V = 2^d) (M : V →+ (Fin r → Bit))
    (onto : Function.Surjective M) (ker : ∀ h, M h = 0 ↔ rad f h)
    [Decidable (good f)] :
    (∑ x, sign (f x)) ^ 2 =
      (2:ℤ)^d * (if good f then 2^(d-r) else 0) := by
  classical
  have sz := (kernel_size f d r card M onto ker).2
  rw [gauss_square f quad, sz, card]
  split <;> simp

theorem magnitude (f : V → Bit) (quad : quadratic f) (d u : ℕ)
    (card : Fintype.card V = 2^d) (M : V →+ (Fin (2*u) → Bit))
    (onto : Function.Surjective M) (ker : ∀ h, M h = 0 ↔ rad f h) :
    let X := ∑ x, sign (f x)
    (good f → X = 2^(d-u) ∨ X = -(2^(d-u))) ∧ (¬ good f → X = 0) := by
  classical
  have sz := (kernel_size f d _ card M onto ker).1
  have e := point_mass f quad d _ card M onto ker
  constructor
  · intro hg
    rw [if_pos hg, ← pow_add, show d+(d-2*u) = (d-u)*2 by omega, pow_mul] at e
    exact sq_eq_sq_iff_eq_or_eq_neg.mp e
  · intro hg
    rw [if_neg hg, mul_zero] at e
    exact sq_eq_zero_iff.mp e

variable {Z : Type} [Fintype Z]

/-- Summing over all hidden displacements turns each autocorrelation
row into the square of a sum. -/
theorem balance_normalizes (f : Z → V → Bit)
    (bal : ∀ h : V, h ≠ 0 → ∑ z, ∑ k, sign (f z k) * sign (f z (k+h)) = 0) :
    (∑ z, (∑ k, sign (f z k)) ^ 2) = (Fintype.card Z : ℤ) * Fintype.card V := by
  classical
  have one (z : Z) (k : V) : sign (f z k) * sign (f z k) = 1 := by
    rw [← pow_two, sign_sq]
  calc
    _ = ∑ z, ∑ h, ∑ k, sign (f z k) * sign (f z (k+h)) := by
      apply sum_congr rfl
      intro z _
      rw [sum_comm, pow_two, sum_mul]
      apply sum_congr rfl
      intro k _
      rw [← mul_sum]
      have reindex : (∑ h, sign (f z (k+h))) = ∑ h, sign (f z h) :=
        Equiv.sum_comp (Equiv.addLeft k) (fun h => sign (f z h))
      rw [reindex]
    _ = _ := by
      rw [sum_comm, sum_eq_single_of_mem (0:V) (mem_univ _) (fun h _ hh => bal h hh)]
      simp [one]

/-- A direct derivation of the integer counts. This uses the unit mass
condition itself, which is weaker than balance. -/
theorem law (f : Z → V → Bit) (quad : ∀ z, quadratic (f z))
    (d b : ℕ) (rank : Z → ℕ)
    (card : Fintype.card V = 2^d)
    (M : ∀ z, V →+ (Fin (rank z) → Bit))
    (onto : ∀ z, Function.Surjective (M z))
    (ker : ∀ z h, M z h = 0 ↔ rad (f z) h)
    (unit : (∑ z, (∑ k, sign (f z k)) ^ 2) = (2:ℤ)^(d+b)) :
    ∃ n : Z → ℕ, (∑ z, n z = 2^b) ∧
      (∀ z, (∑ k, sign (f z k)) ^ 2 = (2:ℤ)^d * n z) ∧
      (∀ z, n z ≠ 0 → n z = 2^(d-rank z) ∧ rank z ≤ d) := by
  classical
  let n : Z → ℕ := fun z => if good (f z) then 2^(d-rank z) else 0
  have formula (z : Z) : (∑ k, sign (f z k)) ^ 2 = (2:ℤ)^d * n z := by
    rw [point_mass (f z) (quad z) d _ card (M z) (onto z) (ker z)]
    by_cases h : good (f z) <;> simp [n,h]
  refine ⟨n,?_,formula,?_⟩
  · simp only [formula, ← mul_sum, pow_add] at unit
    have eq := mul_left_cancel₀ (by positivity : (2:ℤ)^d ≠ 0) unit
    exact_mod_cast eq
  · intro z h
    have sz := (kernel_size (f z) d _ card (M z) (onto z) (ker z)).1
    by_cases t : good (f z)
    · exact ⟨if_pos t,sz⟩
    · exact (h (if_neg t)).elim

/-- Combine the quadratic sign proof, the prefix decoder, and the lower
bound for any rival ticket sampler of the raw endpoint law. -/
theorem law_sampler [DecidableEq Z] (f : Z → V → Bit) (quad : ∀ z, quadratic (f z))
    (d b : ℕ) (rank : Z → ℕ)
    (card : Fintype.card V = 2^d) (words : (Fin b → Bool) ≃ Z)
    (M : ∀ z, V →+ (Fin (rank z) → Bit))
    (onto : ∀ z, Function.Surjective (M z))
    (ker : ∀ z h, M z h = 0 ↔ rad (f z) h)
    (unit : (∑ z, (∑ k, sign (f z k)) ^ 2) = (2:ℤ)^(d+b)) :
    ∃ (n : Z → ℕ) (z : Z) (t : PvBQP.Tickets.Tree Z),
      n z ≠ 0 ∧ (∀ y, n y ≠ 0 → rank y ≤ rank z) ∧ d - rank z ≤ b ∧
      (∀ y, (∑ k, sign (f y k)) ^ 2 = (2:ℤ)^d * n y) ∧
      PvBQP.Tickets.size t = 2^(b-(d-rank z)) ∧
      (∀ i, PvBQP.Tickets.queries t i ≤ b) ∧
      (∀ y, n y = 2^(d-rank z) *
        ∑ i ∈ range (PvBQP.Tickets.size t), if PvBQP.Tickets.select t i = y then 1 else 0) ∧
      ∀ (k : ℕ) (u : Z → ℕ), (∀ y, n y * 2^k = u y * 2^b) → b-(d-rank z) ≤ k := by
  obtain ⟨n,norm,formula,shape⟩ := law f quad d b rank card M onto ker unit
  obtain ⟨z,nz,maximal,le,⟨m,total,factor⟩,minimal⟩ :=
    PvBQP.Tickets.optimum n rank b d norm shape
  let t := PvBQP.Tickets.binary b words (m ∘ words)
  have counts (y : Z) : PvBQP.Tickets.weight t y = m y := by
    obtain ⟨x,rfl⟩ := words.surjective y
    exact (PvBQP.Tickets.binary_weight b words (m ∘ words) words.injective x).1
  refine ⟨n,z,t,nz,maximal,le,formula,?_,?_,?_,minimal⟩
  · rw [← PvBQP.Tickets.total]
    simpa only [counts] using total
  · intro i
    exact (PvBQP.Tickets.query_bound t i).trans
      (PvBQP.Tickets.binary_height b words (m ∘ words)).le
  · intro y
    rw [PvBQP.Tickets.exact_count, counts, factor]

#print axioms gauss_square
#print axioms point_mass
#print axioms magnitude
#print axioms balance_normalizes
#print axioms law_sampler
end PvBQP.QuadLaw

