import PvBQP.AffSupport
import PvBQP.AffEndpoint

/-! M1. If fixed histories agree at each endpoint, each nonempty
fixed fiber is a single displacement orbit. -/
namespace PvBQP.AffCoherent
open Finset

variable {V L Y : Type} [AddCommGroup V] [AddCommGroup L] [AddCommGroup Y]
variable [Fintype V] [Fintype L] [DecidableEq L]
variable (A : V →+ Y) (j : L →+ V) (M : V →+ L) (b : L) (F : V → ℤ)

theorem kernel (inj : Function.Injective j) (hidden : ∀ l, A (j l) = 0)
    (onto : Function.Surjective M) (square : ∀ l, M (j l) = 0)
    (sign : ∀ x, F x = 1 ∨ F x = -1) (bal : AffEndpoint.Balanced A F)
    (flip : ∀ x, M x ≠ b → F (x + j (M x - b)) = -F x)
    (same : ∀ x y, M x = b → M y = b → A x = A y → F x = F y)
    (h : V) (hm : M h = 0) (ha : A h = 0) : ∃ l, j l = h := by
  by_contra bad
  have balance : AffSupport.Balanced j F := by
    intro l hl
    exact bal _ (fun e => hl (inj (e.trans (map_zero j).symm))) (hidden l)
  have lift (l : L) : ∑ x, F x * F (x+h+j l) = 0 := by
    have ne : h+j l ≠ 0 := by
      intro he
      refine bad ⟨-l,?_⟩
      rw [map_neg]
      exact (eq_neg_of_add_eq_zero_left he).symm
    simp only [add_assoc]
    exact bal _ ne (by rw [map_add, ha, hidden, zero_add])
  let S := univ.filter (fun x => M x = b)
  obtain ⟨⟨x,hx⟩,_,reduce⟩ := AffSupport.affine_reduction j F M b onto square sign balance flip
  have pos : 0 < (S.card : ℤ) := by exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
  apply pos.ne'
  calc
    (S.card : ℤ) = ∑ _x ∈ S, (1:ℤ) := by simp
    _ = ∑ x ∈ S, F x * F (x+h) := by
      apply sum_congr rfl
      intro y hy
      have eq := (mem_filter.mp hy).2
      rw [← same y (y+h) eq (by rw [map_add,hm,add_zero,eq]) (by rw [map_add,ha,add_zero])]
      rcases sign y with t|t <;> rw [t] <;> norm_num
    _ = 0 := reduce h hm lift

variable [DecidableEq Y]

/-- Each represented endpoint has raw squared amplitude |L|². -/
theorem uniform (inj : Function.Injective j) (hidden : ∀ l, A (j l) = 0)
    (onto : Function.Surjective M) (square : ∀ l, M (j l) = 0)
    (sign : ∀ x, F x = 1 ∨ F x = -1) (bal : AffEndpoint.Balanced A F)
    (flip : ∀ x, M x ≠ b → F (x + j (M x - b)) = -F x)
    (same : ∀ x y, M x = b → M y = b → A x = A y → F x = F y) :
    let S := univ.filter (fun x => M x = b)
    (∀ y ∈ S.image A,
      (∑ x ∈ S, if A x = y then F x else 0)^2 = (Fintype.card L : ℤ)^2) ∧
    Fintype.card V = (S.image A).card * (Fintype.card L)^2 := by
  classical
  let S := univ.filter (fun x => M x = b)
  have size (y : Y) (hy : y ∈ S.image A) :
      (S.filter (fun x => A x = y)).card = Fintype.card L := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have mx := (mem_filter.mp hx).2
    rw [← card_univ]
    symm
    apply card_bij (fun l _ => x + j l)
    · intro l _
      simp [S, mx, square, hidden]
    · intro l _ k _ e
      exact inj (add_left_cancel e)
    · intro z hz
      obtain ⟨hz,az⟩ := mem_filter.mp hz
      have mz := (mem_filter.mp hz).2
      obtain ⟨l,hl⟩ := kernel A j M b F inj hidden onto square sign bal flip same (z-x)
        (by rw [map_sub, mz, mx, sub_self]) (by rw [map_sub, az, sub_self])
      exact ⟨l,mem_univ _,by rw [hl]; abel⟩
  constructor
  · intro y hy
    rw [← sum_filter]
    have c := size y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have const : (∑ z ∈ S.filter (fun z => A z = A x), F z) =
        ∑ _z ∈ S.filter (fun z => A z = A x), F x := by
      apply sum_congr rfl
      intro z hz
      obtain ⟨hz,az⟩ := mem_filter.mp hz
      exact same z x (mem_filter.mp hz).2 (mem_filter.mp hx).2 az
    rw [const,sum_const,c,nsmul_eq_mul]
    rcases sign x with h|h <;> simp [h]
  · have count : S.card = (S.image A).card * Fintype.card L := by
      calc
        _ = ∑ _x ∈ S, (1:ℕ) := by simp
        _ = ∑ x ∈ S, ∑ y ∈ S.image A, if A x = y then (1:ℕ) else 0 := by
          apply sum_congr rfl
          intro x hx
          simp [mem_image_of_mem A hx]
        _ = ∑ _y ∈ S.image A, Fintype.card L := by
          rw [sum_comm]
          apply sum_congr rfl
          intro y hy
          rw [← sum_filter]
          simpa using size y hy
        _ = _ := by simp
    have total : Fintype.card V = S.card * Fintype.card L := AffSupport.fiber_size M onto b
    rw [total, count, mul_assoc, pow_two]

theorem dimensions (t d r s : ℕ) (size : (2:ℕ)^t = 2^s * (2^r)^2)
    (endpoints : s + d ≤ t) :
    s + 2*r = t ∧ d ≤ 2*r ∧ (r ≤ 3 → d ≤ 6) := by
  rw [← pow_mul, ← pow_add] at size
  have e : t = s + r*2 := by
    rcases lt_trichotomy t (s+r*2) with h|h|h
    · exact ((pow_lt_pow_right₀ (by decide : (1:ℕ)<2) h).ne size).elim
    · exact h
    · exact ((pow_lt_pow_right₀ (by decide : (1:ℕ)<2) h).ne size.symm).elim
  omega

#print axioms uniform
#print axioms dimensions
end PvBQP.AffCoherent
