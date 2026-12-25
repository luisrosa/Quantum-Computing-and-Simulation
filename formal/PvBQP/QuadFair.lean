import PvBQP.QuadTickets

/-! M4. A fair-bit algorithm is a finite binary decision tree, with
early stopping allowed. Leaf labels give outputs, and each fork reads
one unbiased bit. No restrictions are placed on its deterministic work. -/
namespace PvBQP.QuadFair
open Finset PvBQP.Tickets

variable {Z : Type} [DecidableEq Z]

inductive Sampler (Z : Type) where
  | stop (z : Z)
  | readBit (l r : Sampler Z)

def bits : Sampler Z → ℕ
  | .stop _ => 0
  | .readBit l r => max (bits l) (bits r) + 1

def chance : Sampler Z → Z → ℚ
  | .stop y, z => if y = z then 1 else 0
  | .readBit l r, z => (chance l z + chance r z) / 2

/-- Padding shorter paths gives integral counts at any larger budget. -/
theorem padding (s : Sampler Z) (k : ℕ) (h : bits s ≤ k) :
    ∃ n : Z → ℕ, ∀ z, chance s z * 2^k = (n z : ℚ) := by
  induction s generalizing k with
  | stop y =>
    refine ⟨fun z => if y = z then 2^k else 0, ?_⟩
    intro z
    by_cases e : y = z <;> simp [chance,e]
  | readBit l r left right =>
    rw [bits] at h
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨u,hu⟩ := left k (by omega)
      obtain ⟨v,hv⟩ := right k (by omega)
      refine ⟨fun z => u z + v z, ?_⟩
      intro z
      rw [chance, pow_succ, Nat.cast_add, ← hu, ← hv]
      ring

/-- Realize a k-bit ticket indexed by consecutive integers. -/
theorem uniform (k : ℕ) (f : ℕ → Z) :
    ∃ s : Sampler Z, bits s = k ∧ ∀ z, chance s z * 2^k =
      ((∑ i ∈ range (2^k), if f i = z then 1 else 0 : ℕ) : ℚ) := by
  induction k generalizing f with
  | zero =>
    refine ⟨.stop (f 0),rfl,?_⟩
    intro z
    rw [show (2:ℕ)^0 = 1 by rfl, sum_range_one]
    by_cases e : f 0 = z <;> simp [chance,e]
  | succ k ih =>
    obtain ⟨l,hl,pl⟩ := ih f
    obtain ⟨r,hr,pr⟩ := ih (fun i => f (2^k + i))
    refine ⟨.readBit l r, by simp [bits,hl,hr], ?_⟩
    intro z
    rw [chance, pow_succ, show (2:ℕ)^(k+1) = 2^k + 2^k by rw [pow_succ, mul_two],
      sum_range_add, Nat.cast_add, ← pl, ← pr]
    ring

variable [Fintype Z]

/-- Exact optimality over all finite adaptive decision trees. The input
is precisely the integer law returned by QuadLaw.law. -/
theorem minimum (n rank : Z → ℕ) (b d : ℕ)
    (words : (Fin b → Bool) ≃ Z) (norm : ∑ z, n z = 2^b)
    (shape : ∀ z, n z ≠ 0 → n z = 2^(d-rank z) ∧ rank z ≤ d) :
    ∃ z, n z ≠ 0 ∧ (∀ y, n y ≠ 0 → rank y ≤ rank z) ∧ d - rank z ≤ b ∧
      (∃ s : Sampler Z, bits s = b - (d-rank z) ∧
        ∀ y, chance s y * 2^b = (n y : ℚ)) ∧
      ∀ s : Sampler Z, (∀ y, chance s y * 2^b = (n y : ℚ)) → b - (d-rank z) ≤ bits s := by
  obtain ⟨z,nz,best,le,⟨m,tot,factor⟩,low⟩ := optimum n rank b d norm shape
  refine ⟨z,nz,best,le,?_,?_⟩
  · let t := binary b words (m ∘ words)
    have count (y : Z) : weight t y = m y := by
      obtain ⟨x,rfl⟩ := words.surjective y
      exact (binary_weight b words (m ∘ words) words.injective x).1
    have size_eq : size t = 2^(b-(d-rank z)) := by
      rw [← total]
      simpa only [count] using tot
    obtain ⟨s,hs,law⟩ := uniform (b-(d-rank z)) (select t)
    refine ⟨s,hs,?_⟩
    intro y
    have h := law y
    rw [← size_eq, exact_count, count] at h
    rw [factor y, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← h, ← mul_assoc,
      mul_comm ((2:ℚ)^(d-rank z)), mul_assoc, ← pow_add, Nat.add_sub_of_le le]
  · intro s law
    obtain ⟨u,hu⟩ := padding s (bits s) le_rfl
    apply low _ u
    intro y
    have eq : (n y : ℚ) * 2^(bits s) = (u y : ℚ) * 2^b := by
      rw [← law, ← hu]
      ring
    exact_mod_cast eq

#print axioms padding
#print axioms uniform
#print axioms minimum
end PvBQP.QuadFair
