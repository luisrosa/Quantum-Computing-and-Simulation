import PvBQP.AffDegree
import PvBQP.ZeroSpace

/-! M1. The rank obstruction for a permutation phase. The pairing
is written explicitly, so the hidden and visible spaces can differ. -/
namespace PvBQP.AffPermutation
open Finset Module PvBQP.AffRank PvBQP.AffDegree PvBQP.QuadLaw

variable {V A W : Type} [AddCommGroup V] [AddCommGroup A] [AddCommGroup W]

/-- Evaluating a degree-d family of additive characters on a linear
choice of label raises the degree by at most one. -/
theorem evaluate (d : ℕ) (g : A → V → Bit) (T : V →+ A)
    (lin : ∀ a b x, g (a+b) x = g a x + g b x)
    (small : ∀ a, degree d (g a)) : degree (d+1) (fun x => g (T x) x) := by
  induction d generalizing g with
  | zero =>
    rw [degree]
    intro v
    have c (a : A) : ∀ x y, g a x = g a y := by
      have h := small a
      rw [degree] at h
      exact h
    have e : delta v (fun x => g (T x) x) = fun _ => g (T v) 0 := by
      funext x
      rw [delta,map_add,lin,c (T x) (x+v) x,c (T v) (x+v) 0,
        add_right_comm,twice,zero_add]
    rw [e]
    exact constant _ _
  | succ d ih =>
    rw [degree]
    intro v
    let h := fun a => delta v (g a)
    have lin' (a b : A) (x : V) : h (a+b) x = h a x + h b x := by
      simp only [h,delta,lin]
      abel
    have small' (a : A) : degree d (h a) := by
      have t := small a
      rw [degree] at t
      exact t v
    have e : delta v (fun x => g (T x) x) =
        fun x => h (T x) x + g (T v) (x+v) := by
      funext x
      simp only [h,delta,map_add,lin]
      abel
    rw [e]
    exact addition _ _ _ (ih h lin' small')
      (substitution _ _ (small (T v)) (AddMonoidHom.id V) v)

variable (p : A →+ W →+ Bit) (Q : V ≃ W)

/-- On the zero fiber every sign is positive. Hence the displacement
has no hidden linear part and no constant part. -/
theorem shear (zero : Q 0 = 0) (R : A →+ A) (T : V →+ A) (c : A)
    (flip : ∀ a b, R a + T b + c ≠ 0 → p (R a + T b + c) (Q b) = 1) :
    R = 0 ∧ c = 0 ∧ ∀ b, T b ≠ 0 → p (T b) (Q b) = 1 := by
  have fixed (a : A) : R a + T 0 + c = 0 := by
    by_contra h
    have t := flip a 0 h
    rw [zero,map_zero] at t
    exact zero_ne_one t
  have z := fixed 0
  simp only [map_zero,zero_add] at z
  refine ⟨?_,z,?_⟩
  · ext a
    simpa [z] using fixed a
  · intro b h
    simpa [z] using flip 0 b (by simpa [z] using h)

variable [Fintype V]

omit [AddCommGroup V] in
theorem component (nd : ∀ a, a ≠ 0 → ∃ t, p a t = 1)
    (a : A) (ne : a ≠ 0) : ∑ b, sign (p a (Q b)) = 0 := by
  obtain ⟨t,ht⟩ := nd a ne
  let e := (Q.trans (Equiv.addRight t)).trans Q.symm
  have eq := Equiv.sum_comp e (fun b => sign (p a (Q b)))
  have neg (b : V) : sign (p a (Q (e b))) = -sign (p a (Q b)) := by
    change sign (p a (Q (Q.symm (Q b + t)))) = _
    rw [Equiv.apply_symm_apply,map_add,ht,sign_add]
    rw [show sign 1 = -1 by decide,mul_neg_one]
  simp only [neg,sum_neg_distrib] at eq
  omega

omit [AddCommGroup V] in
theorem balance (nd : ∀ a, a ≠ 0 → ∃ t, p a t = 1)
    (a h : A) (ne : h ≠ 0) :
    ∑ b, sign (p (a+h) (Q b)) * sign (p a (Q b)) = 0 := by
  have e (b : V) : sign (p (a+h) (Q b)) * sign (p a (Q b)) = sign (p h (Q b)) := by
    rw [map_add,AddMonoidHom.add_apply,← sign_add,add_right_comm,twice,zero_add]
  simp only [e]
  exact component p Q nd h ne

omit [Fintype V] in
theorem amplitude [Fintype A] (zero : Q 0 = 0)
    (nd : ∀ t, t ≠ 0 → ∃ a, p a t = 1) (b : V) [DecidableEq V] :
    (∑ a, sign (p a (Q b))) = if b = 0 then (Fintype.card A : ℤ) else 0 := by
  by_cases h : b = 0
  · simp [h,zero,sign]
  rw [if_neg h]
  obtain ⟨v,hv⟩ := nd (Q b) (fun e => h (Q.injective (e.trans zero.symm)))
  apply PvBQP.M4.cancel _ v
  intro a
  rw [map_add, AddMonoidHom.add_apply,hv,sign_add,show sign 1 = -1 by decide,mul_neg_one]

/-- Double counting gives equality with the annihilator, with no
coordinate choice for the pairing. -/
theorem annihilator (nd : ∀ a, a ≠ 0 → ∃ t, p a t = 1)
    (T : V →+ A) (flip : ∀ b, T b ≠ 0 → p (T b) (Q b) = 1) (b : V) :
    T b = 0 ↔ ∀ x, p (T x) (Q b) = 0 := by
  classical
  let F := fun x y => sign (p (T x) (Q y))
  have col (x : V) : (∑ y, F x y) = if T x = 0 then (Fintype.card V : ℤ) else 0 := by
    by_cases t : T x = 0
    · simp [F,t,sign]
    · rw [if_neg t]
      exact component p Q nd _ t
  have off (y : V) (ne : T y ≠ 0) : (∑ x, F x y) = 0 := by
    apply PvBQP.M4.cancel _ y
    intro x
    unfold F
    rw [map_add, map_add, AddMonoidHom.add_apply, flip y ne, sign_add,
      show sign 1 = -1 by decide, mul_neg_one]
  have le (x y : V) : F x y ≤ 1 := by
    exact (by decide : ∀ a : Bit, sign a ≤ 1) (p (T x) (Q y))
  have bound (y : V) : (∑ x, F x y) ≤
      if T y = 0 then (Fintype.card V : ℤ) else 0 := by
    by_cases t : T y = 0
    · rw [if_pos t]
      simpa using sum_le_sum (s := univ) (fun x _ => le x y)
    · rw [if_neg t, off y t]
  have total : (∑ y, ∑ x, F x y) =
      ∑ y, if T y = 0 then (Fintype.card V : ℤ) else 0 := by
    rw [sum_comm]
    exact sum_congr rfl (fun x _ => col x)
  constructor
  · intro hb x
    have eq : (∑ y, F y b) = if T b = 0 then (Fintype.card V : ℤ) else 0 := by
      by_contra ne
      exact (sum_lt_sum (s := univ) (fun y _ => bound y)
        ⟨b,mem_univ _,lt_of_le_of_ne (bound b) ne⟩).ne total
    rw [if_pos hb] at eq
    have val : F x b = 1 := by
      by_contra ne
      have e := sum_lt_sum (s := univ) (fun y _ => le y b)
        ⟨x,mem_univ _,lt_of_le_of_ne (le x b) ne⟩
      rw [eq] at e
      simp at e
    exact (by decide : ∀ a : Bit, sign a = 1 → a = 0) _ val
  · intro h
    by_contra ne
    exact zero_ne_one ((h b).symm.trans (flip b ne))

variable [Module Bit V] [Module Bit A] [FiniteDimensional Bit V]

theorem component_rank (zero : Q 0 = 0)
    (nd : ∀ a, a ≠ 0 → ∃ t, p a t = 1)
    (T : V →ₗ[Bit] A) (flip : ∀ b, T b ≠ 0 → p (T b) (Q b) = 1)
    (a : A) (ha : a ∈ LinearMap.range T) (ne : a ≠ 0)
    (L : V →ₗ[Bit] Module.Dual Bit V)
    (polar : ∀ x y, pol (fun b => p a (Q b)) x y = L x y)
    (k : ℕ) (rank : finrank Bit (LinearMap.range L) = 2*k) :
    k + 1 ≤ finrank Bit (LinearMap.range T) := by
  have kill (b : V) (hb : b ∈ LinearMap.ker T) : p a (Q b) = 0 := by
    obtain ⟨x,hx⟩ := ha
    rw [← hx]
    exact (annihilator p Q nd T.toAddMonoidHom flip b).mp (LinearMap.mem_ker.mp hb) x
  have z := PvBQP.ZeroSpace.balanced (fun b => p a (Q b))
    (by rw [zero, map_zero]) (component p Q nd a ne) L polar k rank (LinearMap.ker T) kill
  have e := T.finrank_range_add_finrank_ker
  omega

omit [Fintype V] in
/-- The complement of a linear kernel has degree equal to its
codimension. Only the lower bound is needed here. -/
theorem kernel_degree (T : V →ₗ[Bit] A) (d : ℕ)
    (f : V → Bit) (small : degree d f)
    (zero : ∀ x, T x = 0 → f x = 0) (one : ∀ x, T x ≠ 0 → f x = 1) :
    finrank Bit (LinearMap.range T) ≤ d := by
  classical
  let r := finrank Bit (LinearMap.range T)
  let e := (Module.finBasis Bit (LinearMap.range T)).equivFun
  let M : V →+ Cube r := (e.toLinearMap.comp T.rangeRestrict).toAddMonoidHom
  have onto : Function.Surjective M := by
    intro y
    obtain ⟨v,hv⟩ := e.surjective y
    obtain ⟨x,hx⟩ := v.property
    have h : T.rangeRestrict x = v := Subtype.ext hx
    refine ⟨x,?_⟩
    change e (T.rangeRestrict x) = y
    rw [h,hv]
  have ker (x : V) : M x = 0 ↔ T x = 0 := by
    change e (T.rangeRestrict x) = 0 ↔ T x = 0
    constructor
    · intro h
      exact congrArg Subtype.val (e.injective (h.trans (map_zero e).symm))
    · intro h
      have z : T.rangeRestrict x = 0 := Subtype.ext h
      rw [z,map_zero]
  have eq : indicator M = fun x => f x + 1 := by
    funext x
    by_cases h : T x = 0
    · rw [indicator,if_pos ((ker x).mpr h),zero x h,zero_add]
    · rw [indicator,if_neg (mt (ker x).mp h),one x h,twice]
  apply indicator_bound r d M onto
  rw [eq]
  exact addition _ _ _ small (constant _ _)

omit [Fintype V] in
theorem upper (T : V →ₗ[Bit] A)
    (small : ∀ a, degree 2 (fun b => p a (Q b)))
    (flip : ∀ b, T b ≠ 0 → p (T b) (Q b) = 1) :
    finrank Bit (LinearMap.range T) ≤ 3 := by
  have e := evaluate 2 (fun a b => p a (Q b)) T.toAddMonoidHom
    (by intro a b x; rw [map_add,AddMonoidHom.add_apply]) small
  exact kernel_degree T 3 _ e (by intro x h; change p (T x) (Q x) = 0; simp [h]) flip

/-- Every nonzero label has polar rank at least six. Under this
hypothesis a sign-reversing displacement is necessarily trivial. -/
theorem obstruction (zero : Q 0 = 0)
    (nd : ∀ a, a ≠ 0 → ∃ t, p a t = 1)
    (small : ∀ a, degree 2 (fun b => p a (Q b)))
    (large : ∀ a, a ≠ 0 → ∃ (L : V →ₗ[Bit] Module.Dual Bit V) (k : ℕ),
      (∀ x y, pol (fun b => p a (Q b)) x y = L x y) ∧
      finrank Bit (LinearMap.range L) = 2*k ∧ 3 ≤ k)
    (T : V →ₗ[Bit] A) (flip : ∀ b, T b ≠ 0 → p (T b) (Q b) = 1) :
    T = 0 := by
  ext b
  change T b = 0
  by_contra ne
  obtain ⟨L,k,polar,rank,high⟩ := large (T b) ne
  have lo := component_rank p Q zero nd T flip (T b) ⟨b,rfl⟩ ne L polar k rank
  have hi := upper p Q T small flip
  omega

#print axioms annihilator
#print axioms component_rank
#print axioms obstruction
end PvBQP.AffPermutation
