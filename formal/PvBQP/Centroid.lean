import Mathlib

/-! M7. Idempotents of the centroid of a trilinear form. -/
namespace PvBQP.Centroid

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (T : V →ₗ[K] V →ₗ[K] V →ₗ[K] K)

structure Moves (C : Module.End K V) : Prop where
  mid : ∀ x y z, T (C x) y z = T x (C y) z
  last : ∀ x y z, T (C x) y z = T x y (C z)

variable (A B : Module.End K V)

/-- Moving the two maps into different slots compares their composites. -/
theorem commute (rad : ∀ x, (∀ y z, T x y z = 0) → x = 0)
    (a : Moves T A) (b : Moves T B) : A * B = B * A := by
  apply LinearMap.ext
  intro x
  apply sub_eq_zero.mp
  apply rad
  intro y z
  change T (A (B x) - B (A x)) y z = 0
  rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
      a.mid, b.last, b.last (A x), a.mid, sub_self]

theorem product (rad : ∀ x, (∀ y z, T x y z = 0) → x = 0)
    (a : Moves T A) (b : Moves T B) : Moves T (A * B) := by
  have comm (x : V) : B (A x) = A (B x) :=
    DFunLike.congr_fun (commute T A B rad a b).symm x
  constructor
  · intro x y z
    change T (A (B x)) y z = T x (A (B y)) z
    rw [a.mid, b.mid, comm]
  · intro x y z
    change T (A (B x)) y z = T x y (A (B z))
    rw [a.last, b.last, comm]

theorem separates (a : Moves T A) (idem : ∀ x, A (A x) = A x)
    (x y z : V) : T (A x) (y - A y) z = 0 := by
  rw [a.mid, map_sub, idem, sub_self]
  simp

theorem split (a : Moves T A) (idem : ∀ x, A (A x) = A x) (x y z : V) :
    T x y z = T (A x) (A y) (A z) + T (x - A x) (y - A y) (z - A z) := by
  have h₁ : T (A x) (A y) (A z) = T (A x) y z := by
    rw [← a.mid (A x), idem, ← a.last (A x), idem]
  have h₂ : T (x - A x) (A y) (z - A z) = 0 := by
    rw [← a.mid, map_sub A, idem, sub_self]
    simp
  have h₃ : T (x - A x) y (A z) = 0 := by
    rw [← a.last, map_sub A, idem, sub_self]
    simp
  rw [h₁, map_sub (T (x - A x)) y, LinearMap.sub_apply, h₂, sub_zero,
    map_sub (T (x - A x) y), h₃, sub_zero, map_sub, LinearMap.sub_apply,
    LinearMap.sub_apply]
  abel

#print axioms commute
#print axioms product
#print axioms separates
#print axioms split
end PvBQP.Centroid
