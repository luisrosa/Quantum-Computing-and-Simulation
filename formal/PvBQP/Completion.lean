import Mathlib

/-! M2. Symmetric completion without choosing a symplectic basis.
Project away the radical of the skew defect, block by block. Both
column spaces then lie in one explicit space of dimension at most 2r. -/
namespace PvBQP.Completion
open Matrix Finset
abbrev K := ZMod 2
variable {I R J : Type} [Fintype I] [Fintype R]

theorem inner_inverse (S : Matrix I I K) : ∃ H : Matrix I I K, S * H * S = S := by
  classical
  let f := Matrix.toLin' S
  let U := LinearMap.range f
  obtain ⟨p,hp⟩ := LinearMap.exists_leftInverse_of_injective U.subtype
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let b := Module.Basis.ofVectorSpace K U
  choose v hv using (fun i => (b i).property : ∀ i, ∃ v, f v = (b i).val)
  let g := b.constr K v
  have sg : f.comp g = U.subtype := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply]
    simpa [g] using hv i
  refine ⟨LinearMap.toMatrix' (g.comp p), ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro x
  funext i
  let y : U := ⟨f x,x,rfl⟩
  have py : p (f x) = y := DFunLike.congr_fun hp y
  change f (g (p (f x))) i = f x i
  rw [py]
  exact congrFun (DFunLike.congr_fun sg y) i

def Local (c : I → J) (A : Matrix I I K) := ∀ i j, c i ≠ c j → A i j = 0

noncomputable def diagPart (c : I → J) (A : Matrix I I K) : Matrix I I K := by
  classical
  exact Matrix.of fun i j => if c i = c j then A i j else 0

variable {c : I → J} {S A B : Matrix I I K}

omit [Fintype I] in
theorem local_diag (c : I → J) (A : Matrix I I K) : Local c (diagPart c A) := by
  intro i j h
  simp [diagPart,h]

theorem local_mul (ha : Local c A) (hb : Local c B) : Local c (A*B) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro k _
  by_cases e : c i = c k
  · rw [hb k j (fun t => h (e.trans t)),mul_zero]
  · rw [ha i k e,zero_mul]

omit [Fintype I] in
theorem local_transpose (ha : Local c A) : Local c Aᵀ :=
  fun i j h => ha j i (Ne.symm h)

theorem local_inverse (s : Local c S) : ∃ H, Local c H ∧ S * H * S = S := by
  obtain ⟨H,h⟩ := inner_inverse S
  refine ⟨diagPart c H,local_diag _ _,?_⟩
  ext i j
  by_cases e : c i = c j
  · have target := congrArg (fun M : Matrix I I K => M i j) h
    refine Eq.trans ?_ (show (S * H * S) i j = S i j from target)
    simp only [Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    by_cases kx : c k = c j
    · refine congrArg (· * S k j) (sum_congr rfl fun l _ => ?_)
      by_cases lx : c i = c l
      · have same := lx.symm.trans (e.trans kx.symm)
        simp [diagPart,same]
      · rw [s i l lx,zero_mul,zero_mul]
    · rw [s k j kx,mul_zero,mul_zero]
  · exact ((local_mul (local_mul s (local_diag c H)) s) i j e).trans (s i j e).symm

theorem doubled (x : K) : x + x = 0 := (by decide : ∀ t : K, t+t=0) x

theorem factor_rank {X Y U W : Type} [Fintype Y] [Fintype U] [Fintype W]
    (M : Matrix X U K) (N : Matrix U Y K) (P : Matrix X W K) (Q : Matrix W Y K) :
    (M*N+P*Q).rank ≤ Fintype.card U + Fintype.card W := by
  let A : Matrix X (U ⊕ W) K := Matrix.of fun i j => Sum.elim (M i) (P i) j
  let B : Matrix (U ⊕ W) Y K := Matrix.of (Sum.elim N Q)
  have e : M*N+P*Q = A*B := by
    ext i j
    simp only [A,B,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.of_apply]
    rfl
  rw [e,← Fintype.card_sum]
  exact (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width

theorem repair (c : I → J) (D : Matrix I I K) (s : Local c (D+Dᵀ)) :
    ∃ X, Local c ((D+Dᵀ)*X) ∧ (D+(D+Dᵀ)*X)ᵀ = D+(D+Dᵀ)*X := by
  let S := D + Dᵀ
  let U := diagPart c D
  have sym : Sᵀ = S := by simp [S,add_comm]
  have uu : U + Uᵀ = S := by
    ext i j
    by_cases e : c i = c j
    · simp [U,S,diagPart,e]
    · exact (show (U+Uᵀ) i j = 0 by
        simp [U,diagPart,e,Ne.symm e]).trans (s i j e).symm
  obtain ⟨H,hlocal,h⟩ := local_inverse (show Local c S from s)
  have ht : S * Hᵀ * S = S := by
    have eq := congrArg Matrix.transpose h
    simpa only [Matrix.transpose_mul, sym, Matrix.mul_assoc] using eq
  let X := Hᵀ * U * H * S
  refine ⟨X,local_mul s (local_mul (local_mul (local_mul
    (local_transpose hlocal) (local_diag c D)) hlocal) s),?_⟩
  have e : S*X + (S*X)ᵀ = S := by
    calc
      _ = S*Hᵀ*(U+Uᵀ)*H*S := by
        simp only [X, Matrix.transpose_mul, Matrix.transpose_transpose, sym]
        noncomm_ring
      _ = S := by rw [uu,ht,h]
  have tot : D+S*X + (D+S*X)ᵀ = 0 := by
    rw [Matrix.transpose_add,add_add_add_comm,e]
    change S+S = 0
    ext i j
    exact doubled _
  change (D+S*X)ᵀ = D+S*X
  have tw : D+S*X + (D+S*X) = 0 := by
    ext i j
    exact doubled _
  exact add_left_cancel (tot.trans tw.symm)

theorem complete (c : I → J) (M : Matrix I R K) (N : Matrix R I K) (D : Matrix I I K)
    (sym : Dᵀ = D) (agree : ∀ i j, c i ≠ c j → (M*N) i j = D i j) :
    ∃ L : Matrix I I K, Lᵀ = L ∧ L.rank ≤ 2 * Fintype.card R ∧
      ∀ i j, c i ≠ c j → L i j = D i j := by
  have skew : Local c (M*N+(M*N)ᵀ) := by
    intro i j e
    rw [Matrix.add_apply, Matrix.transpose_apply,agree i j e,agree j i e.symm,
      ← Matrix.transpose_apply D i j,sym,doubled]
  obtain ⟨X,hx,h⟩ := repair c (M*N) skew
  refine ⟨_, h, ?_, ?_⟩
  · have fac : M*N+(M*N+(M*N)ᵀ)*X = M*(N+N*X)+Nᵀ*(Mᵀ*X) := by
      simp only [Matrix.transpose_mul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc,add_assoc]
    rw [fac,two_mul]
    exact factor_rank _ _ _ _
  · intro i j e
    rw [Matrix.add_apply,hx i j e,add_zero,agree i j e]

#print axioms complete
end PvBQP.Completion
