import PvBQP.AffExample

/-! M1. The co-occurrence graph of the separated rank-three core.
Indices 0,1,2 are its hidden bits, 3,4,5 its visible bits. -/
namespace PvBQP.AffRecognize
open PvBQP.AffExample

abbrev Coord := Fin 6

def terms : Finset (Finset Coord) :=
  {{3,0},{3,1},{3,2},{3,1,2},{4,1},{4,2},{4,0,2},{5,2},{5,0,1}}

def near (i j : Coord) : Prop := ∃ t ∈ terms, i ∈ t ∧ j ∈ t

instance (i j : Coord) : Decidable (near i j) := by unfold near; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem connected : ∀ i : Coord, near 0 i ∧ near i 0 := by decide

/-- Under a coordinate relabeling, no phase term meets both the core
and the rest of the chart. Its six labels are exactly one component. -/
theorem component {X : Type} (f : Coord ↪ X) (adjacent : X → X → Prop)
    (edges : ∀ i j, near i j → i ≠ j → adjacent (f i) (f j))
    (separated : ∀ i x, adjacent (f i) x → ∃ j, f j = x)
    (x : X) :
    Relation.ReflTransGen adjacent (f 0) x ↔ ∃ j, f j = x := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0,rfl⟩
    | tail _ e ih =>
      obtain ⟨i,rfl⟩ := ih
      exact separated i _ e
  · rintro ⟨j,rfl⟩
    by_cases h : 0 = j
    · rw [← h]
    exact Relation.ReflTransGen.single (edges 0 j (connected j).1 h)

/-- A match remains a valid cancellation in the presence of arbitrary
spectator weights and any endpoint independent of the hidden bits. -/
theorem spectator {X Y : Type} (E : B → X → Y) (g : X → ℤ) (u : V) (w : X) :
    E (shear u).2 w = E u.2 w ∧
    (u.2 ≠ o → s (shear u).1 (shear u).2 * g w = -(s u.1 u.2 * g w)) := by
  refine ⟨rfl,?_⟩
  intro h
  change s (plus u.1 u.2) u.2 * g w = _
  rw [cancellation _ _ h,neg_mul]

theorem remove (w : B → ℤ) :
    (∑ b, ∑ a, s a b * w b) = 8 * w o := by
  simp only [← Finset.sum_mul,amplitude,ite_mul,zero_mul]
  simp

#print axioms component
#print axioms remove
end PvBQP.AffRecognize
