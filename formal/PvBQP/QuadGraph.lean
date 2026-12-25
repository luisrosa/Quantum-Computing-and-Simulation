import PvBQP.AffRank

/-! M4. Support and independence assertions for the graph family. -/
namespace PvBQP.QuadGraph
open Finset PvBQP.AffRank

variable {I Y : Type} [DecidableEq I] [DecidableEq Y]
variable (src dst : I → Y)

/-- A left label denotes an edge bit. Right labels denote vertex bits. -/
def rows (i : I) : Finset (I ⊕ Y) :=
  {Sum.inl i, Sum.inr (src i), Sum.inr (dst i)}

theorem width (loopless : ∀ i, src i ≠ dst i) (i : I) :
    (rows src dst i).card = 3 := by
  simp [rows, loopless i]

theorem covers (incident : ∀ u, ∃ i, src i = u ∨ dst i = u) (x : I ⊕ Y) :
    ∃ i, x ∈ rows src dst i := by
  cases x with
  | inl i => exact ⟨i,by simp [rows]⟩
  | inr y =>
    obtain ⟨i,h⟩ := incident y
    exact ⟨i,by simpa [rows,eq_comm] using h⟩

theorem intersection
    (simple : ∀ i j, (src i = src j ∧ dst i = dst j) ∨ (src i = dst j ∧ dst i = src j) → i = j)
    (i j : I) (different : i ≠ j) :
    (rows src dst i ∩ rows src dst j).card ≤ 1 := by
  have common (x : I ⊕ Y) (h : x ∈ rows src dst i ∩ rows src dst j) :
      (x = Sum.inr (src i) ∨ x = Sum.inr (dst i)) ∧
      (x = Sum.inr (src j) ∨ x = Sum.inr (dst j)) := by
    cases x with
    | inl e =>
      simp [rows] at h
      exact (different (h.1.symm.trans h.2)).elim
    | inr y => simpa [rows] using h
  apply card_le_one.mpr
  intro x hx y hy
  have a := common x hx
  have b := common y hy
  by_contra ne
  apply different
  apply simple
  rcases a with ⟨h|h,k|k⟩ <;> rcases b with ⟨s|s,t|t⟩ <;> grind

omit [DecidableEq Y] in
/-- Independence as functions is stronger than formal monomial
independence. Evaluate on a single active multiplier. -/
theorem independent [Fintype I] (c : I → Bit)
    (zero : ∀ (u : Y → Bit) (l : I → Bit),
      ∑ i, c i * l i * u (src i) * u (dst i) = 0) : c = 0 := by
  funext i
  have h := zero (fun _ => 1) (fun j => if i = j then 1 else 0)
  simpa [mul_ite] using h

#print axioms intersection
#print axioms independent
end PvBQP.QuadGraph
