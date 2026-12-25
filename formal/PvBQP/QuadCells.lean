import PvBQP.QuadSlice
import PvBQP.QuadTests

/-! M4. Assemble the raw probability law on a constant-pencil slice
at zero defect. Every scalar below is the squared sum before division
by the common history count. -/
namespace PvBQP.QuadCells
open Finset PvBQP.AffRank PvBQP.QuadLaw PvBQP.QuadSlice

variable {V K I : Type} [AddCommGroup V] [AddCommGroup K] [Fintype K] [Fintype I]

theorem slice (binary : ∀ x : V, x+x = 0)
    (f : V → K → Bit) (quad : ∀ x, quadratic (f x))
    (d r : ℕ) (card : Fintype.card K = 2^d)
    (M : K →+ (Fin r → Bit)) (onto : Function.Surjective M)
    (ker : ∀ x h, M h = 0 ↔ rad (f x) h)
    (v : I → K) (inside : ∀ i, M (v i) = 0)
    (span : ∀ h, M h = 0 → ∃ s : Finset I, h = ∑ i ∈ s, v i)
    (q : I → V → Bit) (test : ∀ i x, q i x = f x (v i) + f x 0)
    (small : ∀ i, quadratic (q i)) (low : ∀ i, Low (pol (q i)))
    (pairs : ∀ i j, Low (fun x y => pol (q i) x y + pol (q j) x y)) :
    ∃ P : V →+ Bit × Bit, (∀ c, AffineCell (cell P q c)) ∧
      ∀ x, (∑ k, sign (f x k)) ^ 2 =
        ∑ c, if P x = c ∧ ∀ i, q i x = 0 then (2:ℤ)^d * 2^(d-r) else 0 := by
  classical
  obtain ⟨P,h⟩ := selector (fun i => pol (q i))
    (fun i => polarization binary _ (small i)) low pairs
  refine ⟨P, affine_cell binary P q small h, ?_⟩
  intro x
  have iff' : good (f x) ↔ ∀ i, q i x = 0 := by
    simp only [test]
    exact PvBQP.QuadTests.basis_test (f x) v
      (fun i => (ker x _).mp (inside i)) (fun u hu => span u ((ker x u).mpr hu))
  rw [point_mass _ (quad x) d r card M onto (ker x)]
  by_cases t : ∀ i, q i x = 0
  · rw [if_pos (iff'.mpr t)]
    simp [t]
  · rw [if_neg (mt iff'.mp t)]
    simp [t]

theorem labels {G : Type} [Fintype G] (s : ℕ) (size : Fintype.card G = 2^s) :
    Fintype.card (G × (Bit × Bit)) = 4 * 2^s := by
  rw [Fintype.card_prod,Fintype.card_prod,size,show Fintype.card Bit = 2 from ZMod.card 2,
    Nat.mul_comm (2^s)]

theorem total {X : Type} (C : Finset X) (e d r : ℕ) (size : C.card = 2^e) :
    (∑ _x ∈ C, (2:ℤ)^d * 2^(d-r)) = 2^d * 2^(e+(d-r)) := by
  rw [sum_const,nsmul_eq_mul,size,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  ring

#print axioms slice
end PvBQP.QuadCells
