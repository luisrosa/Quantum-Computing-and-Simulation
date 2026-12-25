import Mathlib

/-! M2. Convolve independent block laws in reverse order. On adding a
block, every feasible value must land in one prescribed coset of the
span of all earlier reports. -/
namespace PvBQP.WQFiber
open Finset Module

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [Fintype V]

structure Block (K V W : Type) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Fintype V] where
  L : V →ₗ[K] W
  p : V → ℝ
  nonneg : ∀ v, 0 ≤ p v
  total : ∑ v, p v = 1

noncomputable def imageSpan : List (Block K V W) → Submodule K W
  | [] => ⊥
  | b :: bs => LinearMap.range b.L ⊔ imageSpan bs

noncomputable def mass [DecidableEq W] : List (Block K V W) → W → ℝ
  | [], y => if y = 0 then 1 else 0
  | b :: bs, y => ∑ v, b.p v * mass bs (y - b.L v)

/-- A common upper bound for every one-bit outcome of a nonzero form. -/
def Spread [DecidableEq K] (b : Block K V W) (a : ℝ) :=
  ∀ h : V →ₗ[K] K, h ≠ 0 → ∀ t : K, ∑ v, (if h v = t then b.p v else 0) ≤ a

theorem outside [DecidableEq W] (bs : List (Block K V W)) (y : W)
    (miss : y ∉ imageSpan bs) : mass bs y = 0 := by
  induction bs generalizing y with
  | nil =>
    have ne : y ≠ 0 := by simpa [imageSpan] using miss
    exact if_neg ne
  | cons b bs ih =>
    rw [mass]
    apply sum_eq_zero
    intro v _
    have bad : y - b.L v ∉ imageSpan bs := by
      intro h
      apply miss
      rw [imageSpan]
      exact Submodule.mem_sup.mpr ⟨b.L v, ⟨v,rfl⟩, y-b.L v, h, by abel⟩
    rw [ih _ bad, mul_zero]

theorem increment [FiniteDimensional K V] [FiniteDimensional K W]
    (b : Block K V W) (T : Submodule K W) :
    finrank K T ≤ finrank K (LinearMap.range b.L ⊔ T : Submodule K W) ∧
    finrank K (LinearMap.range b.L ⊔ T : Submodule K W) ≤ finrank K T + finrank K V := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range b.L) T
  have r := b.L.finrank_range_add_finrank_ker
  exact ⟨Submodule.finrank_mono le_sup_right, by omega⟩

variable [DecidableEq K] [DecidableEq W] [FiniteDimensional K V] [FiniteDimensional K W]

/-- For rank R the result is ρ^R. Taking ρ^k = 1-η gives the
minimum-parity-probability exponent R/k. -/
theorem concentration (bs : List (Block K V W)) (k : ℕ) (size : finrank K V ≤ k)
    (ρ : ℝ) (pos : 0 ≤ ρ) (unit : ρ ≤ 1)
    (spread : ∀ b ∈ bs, Spread b (ρ^k)) (y : W) :
    mass bs y ≤ ρ ^ finrank K (imageSpan bs) := by
  induction bs generalizing y with
  | nil =>
    have dim : finrank K (imageSpan ([] : List (Block K V W))) = 0 := finrank_bot K W
    rw [dim, pow_zero, mass]
    split_ifs <;> norm_num
  | cons b bs ih =>
    let T := imageSpan bs
    let U := LinearMap.range b.L
    let t := finrank K (U ⊔ T : Submodule K W) - finrank K T
    have sizes := increment b T
    have upper : t ≤ k := by unfold t U; omega
    have add : t + finrank K T = finrank K (U ⊔ T : Submodule K W) :=
      Nat.sub_add_cancel sizes.1
    have bound (x : W) : mass bs x ≤ ρ ^ finrank K T :=
      ih (fun c hc => spread c (List.mem_cons.mpr (Or.inr hc))) x
    have point (v : V) : b.p v * mass bs (y - b.L v) ≤
        b.p v * ρ ^ finrank K T := mul_le_mul_of_nonneg_left (bound _) (b.nonneg _)
    rw [mass,imageSpan]
    change _ ≤ ρ ^ finrank K (U ⊔ T : Submodule K W)
    by_cases sub : U ≤ T
    · rw [sup_eq_right.mpr sub]
      calc
        _ ≤ ∑ v, b.p v * ρ ^ finrank K T := sum_le_sum fun v _ => point v
        _ = _ := by rw [← sum_mul,b.total,one_mul]
    have ex : ∃ w, w ∈ U ∧ w ∉ T := by
      by_contra! h
      exact sub (fun {_} hw => h _ hw)
    obtain ⟨w,hw,miss⟩ := ex
    obtain ⟨v,hv⟩ := hw
    obtain ⟨f,hf,ker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem miss inferInstance
    have nonzero : f.comp b.L ≠ 0 := by
      intro eq
      have z : f (b.L v) = 0 := DFunLike.congr_fun eq v
      rw [hv] at z
      exact hf z
    have each (x : V) : b.p x * mass bs (y - b.L x) ≤
        (if (f.comp b.L) x = f y then b.p x else 0) * ρ ^ finrank K T := by
      split_ifs with h
      · exact point x
      · have bad : y - b.L x ∉ T := by
          intro hy
          have m : f (y - b.L x) ∈ T.map f := ⟨_,hy,rfl⟩
          rw [ker,Submodule.mem_bot,map_sub,sub_eq_zero] at m
          exact h m.symm
        rw [outside bs _ bad, mul_zero, zero_mul]
    have p := spread b (List.mem_cons.mpr (Or.inl rfl)) (f.comp b.L) nonzero (f y)
    calc
      _ ≤ ∑ x, (if (f.comp b.L) x = f y then b.p x else 0) * ρ ^ finrank K T :=
        sum_le_sum fun x _ => each x
      _ ≤ ρ^t * ρ ^ finrank K T := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (p.trans (pow_le_pow_of_le_one pos unit upper))
          (pow_nonneg pos _)
      _ = _ := by rw [← pow_add, add]

#print axioms concentration
end PvBQP.WQFiber
