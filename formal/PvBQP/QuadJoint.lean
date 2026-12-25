import PvBQP.QuadLaw

/-! M4. Closed elimination, open character expansion, and the graph
multiplier example. A finite carrier can also be an affine slice. -/
namespace PvBQP.QuadJoint
open Finset PvBQP.AffRank PvBQP.QuadLaw

variable {V W Y : Type} [AddCommGroup V] [AddCommGroup W] [Fintype V]

def coeff (L : V →+ W) (ℓ : V →+ Bit) (q : W) (Q : Bit)
    [DecidableEq W] (v : V) : ℤ :=
  if L v = q then sign (Q + ℓ v) else 0

theorem incompatible (L : V →+ W) (ℓ : V →+ Bit) [DecidableEq W]
    (v : V) (ker : L v = 0) (bad : ℓ v = 1) (q : W) (Q : Bit) :
    ∑ x, coeff L ℓ q Q x = 0 := by
  apply PvBQP.M4.cancel _ v
  intro x
  have flip : ∀ a b : Bit, sign (a+(b+1)) = -sign (a+b) := by decide
  by_cases t : L x = q <;> simp [coeff, ker, bad, t, flip]

/-- The compatible case. H may be any test recognizing the image
of L. Column reduction gives the parity checks of the paper. -/
theorem compatible (L : V →+ W) (ℓ : V →+ Bit) [DecidableEq W]
    (η : W → Bit) (factor : ∀ x, ℓ x = η (L x))
    (H : W → Prop) [DecidablePred H] (image : ∀ y, H y ↔ ∃ x, L x = y)
    (q : W) (Q : Bit) :
    (∑ x, coeff L ℓ q Q x) =
      ((univ.filter (fun v => L v = 0)).card : ℤ) * (if H q then sign (Q + η q) else (0:ℤ)) := by
  by_cases ok : H q
  · obtain ⟨v,hv⟩ := (image q).mp ok
    rw [if_pos ok, ← Equiv.sum_comp (Equiv.addRight v) (coeff L ℓ q Q)]
    have per (x : V) :
        coeff L ℓ q Q (Equiv.addRight v x) = if L x = 0 then sign (Q + η q) else 0 := by
      change coeff L ℓ q Q (x+v) = _
      simp only [coeff, factor, map_add, hv, add_eq_right]
      by_cases h : L x = 0 <;> simp [h]
    simp only [per, ← sum_filter, sum_const, nsmul_eq_mul]
  · rw [if_neg ok, mul_zero]
    apply sum_eq_zero
    intro x _
    exact if_neg (fun hx => ok ((image q).mpr ⟨x,hx⟩))

omit [Fintype V] in
/-- The translated expression is derived from vanishing polarization,
including the boundary value at the origin. -/
theorem radical_shift (f : V → Bit) (y v : V) (radical : rad f v) :
    f (y+v) = f y + (f v + f 0) := by
  have e : ∀ a b c d : Bit, a+b+c+d = 0 → a = b+(c+d) := by decide
  exact e _ _ _ _ (radical y)

/-- Linear equations on a joint radical can be removed without
increasing the unnormalized counting envelope. -/
theorem envelope (L : V →+ W) [DecidableEq W] (k : ℝ) (m : ℕ) :
    |k * (univ.filter (fun x => L x = 0)).card| * m ≤
      |k| * Fintype.card V * m := by
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤
    ((univ.filter (fun x => L x = 0)).card : ℝ))]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact_mod_cast card_le_univ (univ.filter (fun x => L x = 0))

variable {I : Type} [Fintype I]

def dot (v w : I → Bit) : Bit := ∑ i, v i * w i

theorem separate (v : I → Bit) (nz : v ≠ 0) :
    ∃ w, sign (dot v w) = -1 := by
  classical
  have h : ∃ i, v i ≠ 0 := by
    by_contra! all
    exact nz (funext all)
  obtain ⟨i,hi⟩ := h
  refine ⟨fun j => if i = j then 1 else 0, ?_⟩
  have eq : v i = 1 := (dichotomy _).resolve_left hi
  simp [dot, mul_ite, eq, sign]

/-- Sum over all multiplier labels, including the case of zero tests.
The sign weights may encode arbitrary event and boundary information. -/
theorem multiplier [Fintype Y] [DecidableEq I] (q : Y → I → Bit) (F : Y → ℤ) :
    (∑ l : I → Bit, ∑ y, F y * sign (dot (q y) l)) =
      (2:ℤ)^(Fintype.card I) * ∑ y, if q y = 0 then F y else 0 := by
  classical
  have h := PvBQP.M4.open_expansion (fun v w : I → Bit => sign (dot v w))
    (by intro l; simp [sign, dot])
    (by intro t l m; simp only [dot,Pi.add_apply,mul_add,sum_add_distrib,sign_add])
    (fun t ht => separate t ht) (fun y (_ : Unit) => F y) (fun y _ => q y) ()
  have bit : Fintype.card Bit = 2 := ZMod.card 2
  simpa only [Fintype.card_fun, bit, Nat.cast_pow, Nat.cast_ofNat] using h.symm

/-- Vertex sets are their binary indicators. The indices in I enumerate
edges. The graph may have isolated vertices. -/
theorem independent_sets [Fintype Y] [DecidableEq I] [DecidableEq Y] (src dst : I → Y) :
    (∑ l : I → Bit, ∑ u : Y → Bit, sign (dot (fun i => u (src i) * u (dst i)) l)) =
      (2:ℤ)^(Fintype.card I) *
        ∑ u : Y → Bit, if (∀ i, u (src i) = 0 ∨ u (dst i) = 0) then (1:ℤ) else 0 := by
  classical
  have h := multiplier (fun (u : Y → Bit) i => u (src i) * u (dst i)) (fun _ => 1)
  simp only [one_mul] at h
  rw [h]
  apply congrArg (fun t : ℤ => (2:ℤ)^(Fintype.card I) * t)
  apply sum_congr rfl
  intro u _
  apply if_congr _ rfl rfl
  simp only [funext_iff, Pi.zero_apply, mul_eq_zero]

/-- Signed observations only change the outer test. The same identity
also holds after an arbitrary noninjective change of labels. -/
theorem pullback [Fintype Y] [DecidableEq I]
    (p : Y → ℤ) (a : Y → I) (w : I → ℤ) :
    (∑ z, w z * ∑ y, if a y = z then p y else 0) = ∑ y, w (a y) * p y := by
  simp only [mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  simp

#print axioms compatible
#print axioms independent_sets
#print axioms pullback
end PvBQP.QuadJoint

