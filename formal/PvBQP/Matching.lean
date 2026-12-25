import Mathlib
import PvBQP.LocalLabels

/-! M7. Efficient edge domination, using a symmetric relation on
vertices to specify the chosen edges of the matching. -/
namespace PvBQP.Matching
open LocalLabels
variable {V : Type} (a b c : V → V)

def Covered (M : V → V → Prop) (x : V) := ∃ y, M x y

structure Efficient (M : V → V → Prop) : Prop where
  edge : ∀ x y, M x y → Near a b c x y
  flip : ∀ x y, M x y → M y x
  matching : ∀ x y z, M x y → M x z → y = z
  dominates : ∀ x y, Near a b c x y → Covered M x ∨ Covered M y
  induced : ∀ x y, Near a b c x y → Covered M x → Covered M y → M x y

/-- Each vertex in C has a unique neighbor in C. There are no
edges between vertices outside C. -/
def Partition (C : V → Prop) : Prop :=
  (∀ x y, Near a b c x y → C x ∨ C y) ∧
  ∀ x, C x → ∃! y, Near a b c x y ∧ C y

theorem efficient_partition (M : V → V → Prop) (m : Efficient a b c M) :
    Partition a b c (Covered M) := by
  refine ⟨m.dominates, ?_⟩
  intro x hx
  obtain ⟨y,xy⟩ := hx
  refine ⟨y, ⟨m.edge x y xy, x, m.flip x y xy⟩, ?_⟩
  rintro z ⟨xz, hz⟩
  exact m.matching x z y (m.induced x z xz ⟨y,xy⟩ hz) xy

theorem choose_matching (sym : ∀ x y, Near a b c x y → Near a b c y x)
    (C : V → Prop) (h : Partition a b c C) :
    Efficient a b c (fun x y => Near a b c x y ∧ C x ∧ C y) := by
  have cov (x : V) : C x → Covered (fun u v => Near a b c u v ∧ C u ∧ C v) x := by
    intro hx
    obtain ⟨y,⟨xy,hy⟩,_⟩ := h.2 x hx
    exact ⟨y,xy,hx,hy⟩
  refine ⟨fun _ _ t => t.1, fun x y t => ⟨sym x y t.1,t.2.2,t.2.1⟩, ?_, ?_, ?_⟩
  · intro x y z xy xz
    exact (h.2 x xy.2.1).unique ⟨xy.1,xy.2.2⟩ ⟨xz.1,xz.2.2⟩
  · intro x y xy
    exact (h.1 x y xy).imp (cov x) (cov y)
  · rintro x y xy ⟨u,_,hx,_⟩ ⟨v,_,hy,_⟩
    exact ⟨xy,hx,hy⟩

theorem pattern_partition (z : V → ℕ) (pat : Pattern a b c z) :
    Partition a b c (fun x => z x = 0) := by
  constructor
  · intro x y xy
    have h := pat x
    rcases xy with rfl|rfl|rfl <;> omega
  · intro x hx
    rcases pat x with h|⟨_,h|h|h⟩
    · omega
    · refine ⟨a x, ⟨.inl rfl,h.1⟩, ?_⟩
      rintro y ⟨rfl|rfl|rfl,e⟩
      · rfl
      · omega
      · omega
    · refine ⟨b x, ⟨.inr (.inl rfl),h.2.1⟩, ?_⟩
      rintro y ⟨rfl|rfl|rfl,e⟩
      · omega
      · rfl
      · omega
    · refine ⟨c x, ⟨.inr (.inr rfl),h.2.2⟩, ?_⟩
      rintro y ⟨rfl|rfl|rfl,e⟩
      · omega
      · omega
      · rfl

theorem partition_pattern (diff : ∀ x, a x ≠ b x ∧ a x ≠ c x ∧ b x ≠ c x)
    (C : V → Prop) [DecidablePred C] (h : Partition a b c C) :
    Pattern a b c (fun x => if C x then 0 else 1) := by
  intro x
  have aa : Near a b c x (a x) := .inl rfl
  have bb : Near a b c x (b x) := .inr (.inl rfl)
  have cc : Near a b c x (c x) := .inr (.inr rfl)
  obtain ⟨ab,ac,bc⟩ := diff x
  by_cases hx : C x
  · have uni := h.2 x hx
    obtain ⟨y,xy,hy⟩ := uni.exists
    right
    refine ⟨if_pos hx, ?_⟩
    rcases xy with rfl|rfl|rfl
    · have nb : ¬ C (b x) := fun t => ab (uni.unique ⟨aa,hy⟩ ⟨bb,t⟩)
      have nc : ¬ C (c x) := fun t => ac (uni.unique ⟨aa,hy⟩ ⟨cc,t⟩)
      exact .inl ⟨if_pos hy,if_neg nb,if_neg nc⟩
    · have na : ¬ C (a x) := fun t => ab (uni.unique ⟨aa,t⟩ ⟨bb,hy⟩)
      have nc : ¬ C (c x) := fun t => bc (uni.unique ⟨bb,hy⟩ ⟨cc,t⟩)
      exact .inr (.inl ⟨if_neg na,if_pos hy,if_neg nc⟩)
    · have na : ¬ C (a x) := fun t => ac (uni.unique ⟨aa,t⟩ ⟨cc,hy⟩)
      have nb : ¬ C (b x) := fun t => bc (uni.unique ⟨bb,t⟩ ⟨cc,hy⟩)
      exact .inr (.inr ⟨if_neg na,if_neg nb,if_pos hy⟩)
  · left
    exact ⟨if_neg hx, if_pos ((h.1 _ _ aa).resolve_left hx),
      if_pos ((h.1 _ _ bb).resolve_left hx), if_pos ((h.1 _ _ cc).resolve_left hx)⟩

theorem reduction (diff : ∀ x, a x ≠ b x ∧ a x ≠ c x ∧ b x ≠ c x)
    (sym : ∀ x y, Near a b c x y → Near a b c y x) :
    (∃ p q, Rule a b c p q ∧ Rule a b c q p ∧ Link a b c p q) ↔
      ∃ M, Efficient a b c M := by
  classical
  constructor
  · rintro ⟨p,q,h⟩
    exact ⟨_,choose_matching a b c sym _ (pattern_partition a b c p
      ((characterize a b c sym p q).mp h).2)⟩
  · rintro ⟨M,hm⟩
    have hz := partition_pattern a b c diff _ (efficient_partition a b c M hm)
    exact ⟨_,_,(characterize a b c sym _ _).mpr ⟨rfl,hz⟩⟩

#print axioms reduction
end PvBQP.Matching
