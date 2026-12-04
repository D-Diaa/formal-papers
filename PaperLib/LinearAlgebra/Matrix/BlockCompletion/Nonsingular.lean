module

public import PaperLib.LinearAlgebra.Matrix.BlockCompletion.RankNormal

import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Nonsingular Block Matrix Completion and Simultaneous Full-Rank Affine Shifts

Reusable linear-algebraic theory of nonsingular $2 \times 2$ block matrix completions over
arbitrary and finite fields: rank necessity for block rows and columns of nonsingular $2 \times 2$
block matrices, single-step left and right $2 \times 2$ nonsingular block completion over any
field, simultaneous full-rank affine matrix shifts over finite fields, simultaneous $2$-pair and
$3$-step nonsingular $2 \times 2$ block completions, and the explicit $2 \times 2$ sharpness
witness over fields of order $2$.

## Main declarations

* Rank necessity: `Matrix.rank_fromRows_left_of_isUnit_det_fromBlocks`,
  `Matrix.rank_fromRows_right_of_isUnit_det_fromBlocks`,
  `Matrix.rank_fromCols_top_of_isUnit_det_fromBlocks`.
* Single-step completion: `Matrix.exists_isUnit_det_fromBlocks_left`,
  `Matrix.exists_isUnit_det_fromBlocks_right`.
* Simultaneous affine shift: `Matrix.exists_rank_add_mul_eq_and_rank_add_mul_eq`.
* Simultaneous $2$-pair and $3$-step completions:
  `Matrix.exists_det_ne_zero_fromBlocks_and_fromBlocks`,
  `Matrix.exists_det_ne_zero_fromBlocks_chain`.
* Order-$2$ sharpness witness: `Matrix.twoPairSharpnessTopLeft` (`_def`, `_apply`, `det_*`),
  `Matrix.twoPairSharpnessTopRight` (`_def`, `_apply`, `det_*`),
  `Matrix.twoPairSharpnessBotRight` (`_def`, `_apply`, `det_*`),
  `Matrix.rank_fromCols_twoPairSharpness`, `Matrix.rank_fromRows_twoPairSharpness_botRight`,
  `Matrix.rank_fromRows_twoPairSharpness_one`, `Matrix.det_fromBlocks_twoPairSharpness_botRight`,
  `Matrix.det_fromBlocks_twoPairSharpness_one`,
  `Matrix.not_exists_det_fromBlocks_ne_zero_twoPairSharpness_of_card_two`,
  `Matrix.not_exists_det_fromBlocks_ne_zero_twoPairSharpness_zmod_two`,
  `Matrix.exists_not_exists_det_fromBlocks_ne_zero_zmod_two`.
-/

@[expose] public section

namespace Matrix

section RankNecessity

variable {ι F : Type*} [CommRing F] [StrongRankCondition F] [Fintype ι] [DecidableEq ι]

/-- If a $2 \times 2$ block matrix $\begin{pmatrix} P & Q \\ R & S \end{pmatrix}$ over a
commutative ring with the strong rank condition has unit determinant, then its left column block
$\begin{pmatrix} P \\ R \end{pmatrix}$ has full rank $|\iota|$. -/
theorem rank_fromRows_left_of_isUnit_det_fromBlocks {P Q R S : Matrix ι ι F}
    (hdet : IsUnit (fromBlocks P Q R S).det) : (fromRows P R).rank = Fintype.card ι := by
  let E := fromRows (1 : Matrix ι ι F) (0 : Matrix ι ι F)
  rw [show fromRows P R = fromBlocks P Q R S * E by
      ext (i | i) j <;> simp [E, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply],
    rank_mul_eq_right_of_isUnit_det _ _ hdet]
  exact le_antisymm (rank_le_card_width _) (by
    simpa only [show E.submatrix Sum.inl id = 1 by ext i j; rfl, rank_one] using
      rank_submatrix_le E Sum.inl id)

/-- If a $2 \times 2$ block matrix $\begin{pmatrix} P & Q \\ R & S \end{pmatrix}$ over a
commutative ring with the strong rank condition has unit determinant, then its right column block
$\begin{pmatrix} Q \\ S \end{pmatrix}$ has full rank $|\iota|$. -/
theorem rank_fromRows_right_of_isUnit_det_fromBlocks {P Q R S : Matrix ι ι F}
    (hdet : IsUnit (fromBlocks P Q R S).det) : (fromRows Q S).rank = Fintype.card ι := by
  let E := fromRows (0 : Matrix ι ι F) (1 : Matrix ι ι F)
  rw [show fromRows Q S = fromBlocks P Q R S * E by
      ext (i | i) j <;> simp [E, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply],
    rank_mul_eq_right_of_isUnit_det _ _ hdet]
  exact le_antisymm (rank_le_card_width _) (by
    simpa only [show E.submatrix Sum.inr id = 1 by ext i j; rfl, rank_one] using
      rank_submatrix_le E Sum.inr id)

/-- If a $2 \times 2$ block matrix $\begin{pmatrix} P & Q \\ R & S \end{pmatrix}$ over a
commutative ring with the strong rank condition has unit determinant, then its top row block
$\begin{pmatrix} P & Q \end{pmatrix}$ has full rank $|\iota|$. -/
theorem rank_fromCols_top_of_isUnit_det_fromBlocks {P Q R S : Matrix ι ι F}
    (hdet : IsUnit (fromBlocks P Q R S).det) : (fromCols P Q).rank = Fintype.card ι := by
  let E := fromCols (1 : Matrix ι ι F) (0 : Matrix ι ι F)
  rw [show fromCols P Q = E * fromBlocks P Q R S by
      ext i (j | j) <;> simp [E, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply],
    rank_mul_eq_left_of_isUnit_det _ _ hdet]
  exact le_antisymm (rank_le_card_height _) (by
    simpa only [show E.submatrix id Sum.inl = 1 by ext i j; rfl, rank_one] using
      rank_submatrix_le E id Sum.inl)

end RankNecessity

section BlockReductionHelpers

open Module

private lemma det_ne_zero_iff_rank_eq_card {α F : Type*} [Field F] [Fintype α] [DecidableEq α]
    (M : Matrix α α F) : M.det ≠ 0 ↔ M.rank = Fintype.card α := by
  refine ⟨rank_of_det_ne_zero, fun hrank ↦ ?_⟩
  have hli : LinearIndependent F M.row :=
    (linearIndependent_iff_card_eq_finrank_span (R := F) (b := M.row)).mpr
      (by rw [Set.finrank, ← M.rank_eq_finrank_span_row, hrank])
  let b : Basis α F (α → F) := Basis.mk hli
    (Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hli, Module.finrank_fintype_fun_eq_card])).ge
  rw [← det_transpose, show M.transpose = (Pi.basisFun F α).toMatrix b by
    ext i j; simp [b, Basis.toMatrix_apply, Basis.coe_mk]]
  exact isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp
    (@isUnit_of_invertible _ _ _ ((Pi.basisFun F α).invertibleToMatrix b)))

private lemma det_submatrix_equiv_ne_zero_iff {α β F : Type*} [Field F]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix β β F) (e₁ e₂ : α ≃ β) : (M.submatrix e₁ e₂).det ≠ 0 ↔ M.det ≠ 0 := by
  rw [det_ne_zero_iff_rank_eq_card, det_ne_zero_iff_rank_eq_card, rank_submatrix,
    Fintype.card_congr e₁]

private lemma det_fromBlocks_comm_cols_ne_zero {ι F : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    {P Q R S : Matrix ι ι F} (h : (fromBlocks Q P S R).det ≠ 0) :
    (fromBlocks P Q R S).det ≠ 0 := by
  rw [← show (fromBlocks Q P S R).submatrix (Equiv.refl _) (Equiv.sumComm ι ι) =
      fromBlocks P Q R S by ext (_ | _) (_ | _) <;> rfl, det_submatrix_equiv_ne_zero_iff]
  exact h

private lemma isUnit_fromBlocks_diag {n₁ n₂ F : Type*} [CommRing F]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {A : Matrix n₁ n₁ F} {D : Matrix n₂ n₂ F} (hA : IsUnit A) (hD : IsUnit D) :
    IsUnit (fromBlocks A 0 0 D) := isUnit_fromBlocks_zero₂₁.mpr ⟨hA, hD⟩

private lemma row_add_rankNormalForm_mul {F : Type*} [Field F] {r n k : ℕ}
    (R Z : Matrix (Fin r) (Fin n) F) (i : Fin r) :
    (R + rankNormalForm F r r k * Z).row i = if i.1 < k then R i + Z i else R i := by
  ext c; change R i c + ∑ l : Fin r, rankNormalForm F r r k i l * Z l c = _
  by_cases hi : i.1 < k
  · simp only [hi, ↓reduceIte, Pi.add_apply]
    rw [Finset.sum_eq_single i
      (fun l _ hne ↦ by simp [rankNormalForm_apply, Fin.val_ne_of_ne hne.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [hi]
  · simp [hi]

private lemma linearIndependent_botRows_of_rankNormalForm {F : Type*} [Field F] {r n k : ℕ}
    (hk : k ≤ r) {R : Matrix (Fin r) (Fin n) F}
    (hfull : (fromCols R (rankNormalForm F r r k)).rank = r) :
    let e := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hk))
    LinearIndependent F (fun j : Fin (r - k) ↦ R (e (Sum.inr j))) := by
  intro e
  have hsub := ((linearIndependent_iff_card_eq_finrank_span (R := F)
    (b := (fromCols R (rankNormalForm F r r k)).row)).mpr (by
      rw [Fintype.card_fin, Set.finrank,
        ← (fromCols R (rankNormalForm F r r k)).rank_eq_finrank_span_row, hfull])).comp
    (fun j : Fin (r - k) ↦ e (Sum.inr j)) (e.injective.comp Sum.inr_injective)
  rw [Fintype.linearIndependent_iff] at hsub ⊢
  intro g hg; refine hsub g ?_; ext (c | c)
  · simpa [fromCols, Finset.sum_apply] using congrFun hg c
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, row_apply,
      fromCols_apply_inr, Pi.zero_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by
      simp [rankNormalForm_apply, show ¬ (e (Sum.inr j)).1 < k by simp [e]]

private lemma linearIndependent_of_split_mkQ {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {d k : ℕ} (f : Fin d → V) (e : Fin k ⊕ Fin (d - k) ≃ Fin d)
    (hbot : LinearIndependent F (fun j : Fin (d - k) ↦ f (e (Sum.inr j))))
    (htop : LinearIndependent F (fun i : Fin k ↦
      (Submodule.span F (Set.range fun j : Fin (d - k) ↦ f (e (Sum.inr j)))).mkQ
        (f (e (Sum.inl i))))) : LinearIndependent F f := by
  let W := Submodule.span F (Set.range fun j : Fin (d - k) ↦ f (e (Sum.inr j)))
  rw [Fintype.linearIndependent_iff]; intro g hg
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type] at hg
  have hq : ∑ i : Fin k, g (e (Sum.inl i)) • W.mkQ (f (e (Sum.inl i))) = 0 := by
    rw [show (∑ i : Fin k, g (e (Sum.inl i)) • W.mkQ (f (e (Sum.inl i)))) =
        W.mkQ (∑ i : Fin k, g (e (Sum.inl i)) • f (e (Sum.inl i))) by simp [map_sum, map_smul],
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, eq_neg_of_add_eq_zero_left hg]
    exact W.neg_mem (Submodule.sum_mem W fun j _ ↦ W.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩))
  have hleft := Fintype.linearIndependent_iff.mp htop (fun i ↦ g (e (Sum.inl i))) hq
  have hright := Fintype.linearIndependent_iff.mp hbot (fun j ↦ g (e (Sum.inr j)))
    (by simpa [hleft] using hg)
  intro x; rcases e.surjective x with ⟨i | j, rfl⟩
  · exact hleft i
  · exact hright j

private lemma finrank_sup_span_singleton_of_not_mem' {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {W : Submodule F V} {v : V} (hv : v ∉ W) :
    finrank F ↥(W ⊔ (F ∙ v)) = finrank F W + 1 := by
  have hdisj : Disjoint W (F ∙ v) := by
    rw [Submodule.disjoint_def]; intro x hxW hxs
    rcases Submodule.mem_span_singleton.mp hxs with ⟨a, rfl⟩
    by_cases ha : a = 0
    · simp [ha]
    · exact absurd (by simpa only [inv_smul_smul₀ ha] using W.smul_mem a⁻¹ hxW) hv
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W (F ∙ v)
  rwa [hdisj.eq_bot, finrank_bot, add_zero,
    finrank_span_singleton (fun h0 : v = 0 ↦ hv (h0 ▸ W.zero_mem))] at hsum

private lemma exists_completion_from_isCompl {F : Type*} [Field F] {n r : ℕ} (hr : r ≤ n)
    (C₁ : Matrix (Fin n) (Fin r) F) {U : Submodule F (Fin n → F)} (hdimU : finrank F U = n - r) :
    let e := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hr))
    ∃ C'' : Matrix (Fin n) (Fin n) F, C''.submatrix id (e ∘ Sum.inl) = C₁ ∧
      ∀ M : Matrix (Fin n) (Fin r) F, IsCompl (LinearMap.range M.mulVecLin) U →
        (fromCols (C''.submatrix id (e ∘ Sum.inr)) M).rank = n := by
  intro e
  let bU := (finBasis F U).reindex (finCongr hdimU)
  let C₂ : Matrix (Fin n) (Fin (n - r)) F := Matrix.of fun i j ↦ (bU j : Fin n → F) i
  refine ⟨(fromCols C₁ C₂).submatrix id e.symm, by ext i j; simp, fun M hcompl ↦ ?_⟩
  rw [show ((fromCols C₁ C₂).submatrix id e.symm).submatrix id (e ∘ Sum.inr) = C₂ by ext i j; simp]
  have hrange_C₂ : LinearMap.range C₂.mulVecLin = U := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      rw [mulVecLin_apply, show C₂ *ᵥ v = ∑ j : Fin (n - r), v j • (bU j : Fin n → F) by
        ext i; simp [C₂, Matrix.mulVec, dotProduct, mul_comm]]
      exact Submodule.sum_mem U fun j _ ↦ U.smul_mem (v j) (bU j).2
    · intro u hu; refine ⟨bU.repr ⟨u, hu⟩, ?_⟩; ext i
      have hsum := congrArg ((LinearMap.proj i).comp U.subtype) (bU.sum_repr ⟨u, hu⟩)
      rw [map_sum] at hsum; simpa [C₂, Matrix.mulVec, dotProduct, mul_comm] using hsum
  have htop : LinearMap.range (fromCols C₂ M).mulVecLin = ⊤ := by
    rw [eq_top_iff]; intro x _
    rcases Submodule.mem_sup.mp (show x ∈ LinearMap.range M.mulVecLin ⊔ U by
      rw [hcompl.codisjoint.eq_top]; trivial) with ⟨_, ⟨v, rfl⟩, u, hu, rfl⟩
    rw [← hrange_C₂] at hu; rcases hu with ⟨w, rfl⟩
    exact ⟨Sum.elim w v, by simp [add_comm]⟩
  change finrank F (LinearMap.range (fromCols C₂ M).mulVecLin) = n
  rw [htop, finrank_top, Module.finrank_fin_fun]

private lemma det_fromBlocks_rankNormalForm_iff {F : Type*} [Field F] {n r : ℕ} (hr : r ≤ n)
    {B D Z : Matrix (Fin n) (Fin n) F}
    {B₁ : Matrix (Fin r) (Fin r) F} {B₂ : Matrix (Fin r) (Fin (n - r)) F}
    {D₁ : Matrix (Fin n) (Fin r) F} {D₂ : Matrix (Fin n) (Fin (n - r)) F} (hZ : IsUnit Z)
    (hBZ : (B * Z).submatrix (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hr)))
      (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hr))) = fromBlocks B₁ B₂ 0 1)
    (hDZ : (D * Z).submatrix id (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hr))) =
      fromCols D₁ D₂) (C : Matrix (Fin n) (Fin n) F) :
    let e := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hr))
    (fromBlocks (rankNormalForm F n n r) B C D).det ≠ 0 ↔
      (fromCols (C.submatrix id (e ∘ Sum.inr))
        (D₁ - C.submatrix id (e ∘ Sum.inl) * B₁)).rank = n := by
  intro e
  let C₁ := C.submatrix id (e ∘ Sum.inl); let C₂ := C.submatrix id (e ∘ Sum.inr)
  have hdetZ : (fromBlocks (rankNormalForm F n n r) B C D).det ≠ 0 ↔
      (fromBlocks (rankNormalForm F n n r) (B * Z) C (D * Z)).det ≠ 0 := by
    rw [← show fromBlocks (rankNormalForm F n n r) B C D *
          fromBlocks (1 : Matrix (Fin n) (Fin n) F) 0 0 Z =
          fromBlocks (rankNormalForm F n n r) (B * Z) C (D * Z) by rw [fromBlocks_multiply]; simp,
      det_mul, det_fromBlocks_zero₂₁, det_one, one_mul,
      mul_ne_zero_iff_right (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det Z).mp hZ))]
  let fCol := finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hr))
  let eSwap : (Fin r ⊕ Fin (n - r)) ⊕ (Fin (n - r) ⊕ Fin r) ≃
      (Fin r ⊕ Fin (n - r)) ⊕ (Fin r ⊕ Fin (n - r)) :=
    { toFun := fun x ↦ match x with
        | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i) | Sum.inl (Sum.inr j) => Sum.inr (Sum.inr j)
        | Sum.inr (Sum.inl j) => Sum.inl (Sum.inr j) | Sum.inr (Sum.inr i) => Sum.inr (Sum.inl i),
      invFun := fun x ↦ match x with
        | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i) | Sum.inl (Sum.inr j) => Sum.inr (Sum.inl j)
        | Sum.inr (Sum.inl i) => Sum.inr (Sum.inr i) | Sum.inr (Sum.inr j) => Sum.inl (Sum.inr j),
      left_inv := fun x ↦ by rcases x with (i | j) | (j | i) <;> rfl,
      right_inv := fun x ↦ by rcases x with (i | j) | (i | j) <;> rfl }
  let : Invertible (1 : Matrix (Fin r) (Fin r) F) := invertibleOne
  let : Invertible (1 : Matrix (Fin (n - r)) (Fin (n - r)) F) := invertibleOne
  let Ublk : Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) F := fromBlocks 1 B₂ 0 1
  let : Invertible Ublk := fromBlocksZero₂₁Invertible 1 B₂ 1
  have hM : (fromBlocks (rankNormalForm F n n r) (B * Z) C (D * Z)).submatrix
      (Equiv.sumCongr e fCol) (eSwap.trans (Equiv.sumCongr e e)) =
      fromBlocks Ublk (fromBlocks 0 B₁ 0 0) ((fromCols C₁ D₂).submatrix fCol (Equiv.refl _))
        ((fromCols C₂ D₁).submatrix fCol (Equiv.refl _)) := by
    have hA := rankNormalForm_submatrix_finSumFinEquiv F hr hr
    ext ((i | i) | i) ((j | j) | (j | j))
    · exact congrFun (congrFun hA (Sum.inl i)) (Sum.inl j)
    · exact congrFun (congrFun hBZ (Sum.inl i)) (Sum.inr j)
    · exact congrFun (congrFun hA (Sum.inl i)) (Sum.inr j)
    · exact congrFun (congrFun hBZ (Sum.inl i)) (Sum.inl j)
    · exact congrFun (congrFun hA (Sum.inr i)) (Sum.inl j)
    · exact congrFun (congrFun hBZ (Sum.inr i)) (Sum.inr j)
    · exact congrFun (congrFun hA (Sum.inr i)) (Sum.inr j)
    · exact congrFun (congrFun hBZ (Sum.inr i)) (Sum.inl j)
    · rfl
    · exact congrFun (congrFun hDZ (fCol i)) (Sum.inr j)
    · rfl
    · exact congrFun (congrFun hDZ (fCol i)) (Sum.inl j)
  have hschur : (fromCols C₁ D₂).submatrix fCol (Equiv.refl _) * ⅟Ublk *
      fromBlocks (0 : Matrix (Fin r) (Fin (n - r)) F) B₁ 0 0 =
      (fromCols (0 : Matrix (Fin n) (Fin (n - r)) F) (C₁ * B₁)).submatrix fCol (Equiv.refl _) := by
    rw [Matrix.mul_assoc, show ⅟Ublk * fromBlocks (0 : Matrix (Fin r) (Fin (n - r)) F) B₁ 0 0 =
        fromBlocks 0 B₁ 0 0 by rw [invOf_fromBlocks_zero₂₁_eq, fromBlocks_multiply]; simp]
    ext i (j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]
  rw [hdetZ, ← det_submatrix_equiv_ne_zero_iff _ (Equiv.sumCongr e fCol)
      (eSwap.trans (Equiv.sumCongr e e)), hM, det_fromBlocks₁₁, det_fromBlocks_zero₂₁,
    det_one, det_one, one_mul, one_mul, hschur,
    show (fromCols C₂ D₁).submatrix fCol (Equiv.refl _) -
        (fromCols (0 : Matrix (Fin n) (Fin (n - r)) F) (C₁ * B₁)).submatrix fCol (Equiv.refl _) =
        (fromCols C₂ (D₁ - C₁ * B₁)).submatrix fCol (Equiv.refl _) by ext i (j | j) <;> simp,
    det_ne_zero_iff_rank_eq_card, rank_submatrix, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin, Nat.sub_add_cancel hr]

private lemma exists_reduced_block_pair {F : Type*} [Field F] {n r : ℕ} (hr : r ≤ n)
    (B D : Matrix (Fin n) (Fin n) F) (hrow : (fromCols (rankNormalForm F n n r) B).rank = n)
    (hcol : (fromRows B D).rank = n) :
    let e := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hr))
    ∃ (B₁ : Matrix (Fin r) (Fin r) F) (D₁ : Matrix (Fin n) (Fin r) F),
      (fromCols D₁ᵀ B₁ᵀ).rank = r ∧ (B.det ≠ 0 ↔ B₁.det ≠ 0) ∧
      ∀ C : Matrix (Fin n) (Fin n) F,
        (fromBlocks (rankNormalForm F n n r) B C D).det ≠ 0 ↔
          (fromCols (C.submatrix id (e ∘ Sum.inr))
            (D₁ - C.submatrix id (e ∘ Sum.inl) * B₁)).rank = n := by
  classical
  intro e
  let B_bot : Matrix (Fin (n - r)) (Fin n) F := B.submatrix (e ∘ Sum.inr) id
  have hrank_bot : B_bot.rank = n - r := by
    apply le_antisymm B_bot.rank_le_height
    let M := (fromCols (rankNormalForm F n n r) B).submatrix e (Equiv.refl _)
    let topS := Submodule.span F (Set.range fun i : Fin r ↦ M.row (Sum.inl i))
    let botS := Submodule.span F (Set.range fun j : Fin (n - r) ↦ M.row (Sum.inr j))
    have hsup : Submodule.span F (Set.range M.row) = topS ⊔ botS := by
      rw [← Submodule.span_union]; congr 1; ext v; simp [Set.mem_range, Sum.exists]
    have htop_le : finrank F topS ≤ r := (finrank_span_le_card _).trans (by
      simpa [Fintype.card_fin] using Finset.card_image_le (s := (Finset.univ : Finset (Fin r)))
        (f := fun i ↦ M.row (Sum.inl i)))
    have hbot_eq : finrank F botS = B_bot.rank := by
      let f : (Fin n → F) →ₗ[F] (Fin n ⊕ Fin n → F) :=
        { toFun := Sum.elim 0, map_add' := fun x y ↦ by ext (_ | _) <;> simp,
          map_smul' := fun c x ↦ by ext (_ | _) <;> simp }
      have hfinj : Function.Injective f := fun x y hxy ↦ by
        ext j; simpa [f] using congrFun hxy (Sum.inr j)
      have hrow_eq : ∀ j : Fin (n - r), f (B_bot.row j) = M.row (Sum.inr j) := fun j ↦ by
        ext (c | c)
        · simp [f, M, rankNormalForm_apply, show ¬ (e (Sum.inr j)).1 < r by simp [e]]
        · rfl
      have hmap : Submodule.map f (Submodule.span F (Set.range B_bot.row)) = botS := by
        rw [LinearMap.map_span, ← Set.range_comp]; congr 1; ext v; simp [hrow_eq]
      rw [← hmap, ← (Submodule.equivMapOfInjective f hfinj _).finrank_eq,
        ← B_bot.rank_eq_finrank_span_row]
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq topS botS
    rw [← hsup, ← M.rank_eq_finrank_span_row, show M.rank = n by rw [rank_submatrix, hrow],
      hbot_eq] at hsum; omega
  obtain ⟨U, V, ⟨uU, rfl⟩, hV, hUV⟩ := exists_isUnit_mul_mul_eq_rankNormalForm B_bot
  rw [hrank_bot] at hUV
  let fCol := finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hr))
  let Wblk : Matrix (Fin (n - r) ⊕ Fin r) (Fin r ⊕ Fin (n - r)) F := fromBlocks 0 uU.val 1 0
  let WinvBlk : Matrix (Fin r ⊕ Fin (n - r)) (Fin (n - r) ⊕ Fin r) F := fromBlocks 0 1 uU⁻¹.val 0
  let W := Wblk.submatrix fCol.symm e.symm; let Winv := WinvBlk.submatrix e.symm fCol.symm
  let Z := V * W
  have hZ : IsUnit Z := hV.mul ⟨⟨W, Winv,
    by ext i j; simpa [W, Winv, Matrix.mul_apply, Matrix.one_apply, ← Equiv.sum_comp e] using
      congrFun (congrFun (show Wblk * WinvBlk = 1 by rw [fromBlocks_multiply]; simp)
        (fCol.symm i)) (fCol.symm j),
    by ext i j; simpa [W, Winv, Matrix.mul_apply, Matrix.one_apply, ← Equiv.sum_comp fCol] using
      congrFun (congrFun (show WinvBlk * Wblk = 1 by rw [fromBlocks_multiply]; simp)
        (e.symm i)) (e.symm j)⟩, rfl⟩
  have hBbotZ : (B_bot * Z).submatrix id e = fromCols (0 : Matrix (Fin (n - r)) (Fin r) F) 1 := by
    have hBV : B_bot * V = uU⁻¹.val * rankNormalForm F (n - r) n (n - r) := by
      rw [← hUV, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    have hnf : (rankNormalForm F (n - r) n (n - r)).submatrix id fCol =
        fromCols (1 : Matrix (Fin (n - r)) (Fin (n - r)) F) 0 := by
      ext i (j | j)
      · simp [fCol, Matrix.one_apply, Fin.ext_iff, i.2]
      · simp [fCol, show ¬ i.1 = n - r + j.1 by omega]
    rw [show B_bot * Z = B_bot * V * W by simp [Z, Matrix.mul_assoc],
      show (B_bot * V * W).submatrix id e = (B_bot * V).submatrix id fCol * W.submatrix fCol e by
        ext i j; simp [Matrix.mul_apply, ← Equiv.sum_comp fCol],
      show (B_bot * V).submatrix id fCol = uU⁻¹.val * fromCols 1 0 by
        rw [hBV, ← hnf]; ext i j; simp [Matrix.mul_apply],
      show W.submatrix fCol e = Wblk by ext i j; simp [W]]
    ext i (j | j)
    · simp [Wblk, Matrix.mul_apply, Fintype.sum_sum_type]
    · have hu : (uU⁻¹.val * uU.val) i j = (1 : Matrix (Fin (n - r)) (Fin (n - r)) F) i j := by simp
      simpa [Wblk, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using hu
  let B₁ := (B * Z).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
  let B₂ := (B * Z).submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)
  let D₁ := (D * Z).submatrix id (e ∘ Sum.inl); let D₂ := (D * Z).submatrix id (e ∘ Sum.inr)
  have hBZ : (B * Z).submatrix e e = fromBlocks B₁ B₂ 0 1 := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · simpa [B_bot, Matrix.mul_apply] using congrFun (congrFun hBbotZ i) (Sum.inl j)
    · simpa [B_bot, Matrix.mul_apply] using congrFun (congrFun hBbotZ i) (Sum.inr j)
  have hDZ : (D * Z).submatrix id e = fromCols D₁ D₂ := by ext i (j | j) <;> rfl
  have hfullRS : (fromCols D₁ᵀ B₁ᵀ).rank = r := by
    rw [rank_fromCols_comm, ← transpose_fromRows, rank_transpose]
    have hBDZ : (fromRows (B * Z) (D * Z)).rank = n := by
      rw [← fromRows_mul, rank_mul_right_of_isUnit _ hZ, hcol]
    have hinj : Function.Injective (fromRows (B * Z) (D * Z)).mulVec :=
      Matrix.mulVec_injective_iff.mpr ((linearIndependent_iff_card_eq_finrank_span (R := F)
        (b := (fromRows (B * Z) (D * Z)).col)).mpr
        (by rw [Set.finrank, ← rank_eq_finrank_span_cols, hBDZ, Fintype.card_fin]))
    have hinj₁ : Function.Injective (fromRows B₁ D₁).mulVec := fun x y hxy ↦ by
      let liftV : (Fin r → F) → (Fin n → F) := fun v k ↦
        match e.symm k with | Sum.inl j => v j | Sum.inr _ => 0
      have hveq : fromRows (B * Z) (D * Z) *ᵥ liftV x = fromRows (B * Z) (D * Z) *ᵥ liftV y := by
        ext (i | i)
        · rcases e.surjective i with ⟨i' | i', rfl⟩
          · simpa [liftV, B₁, Matrix.mulVec, dotProduct, ← Equiv.sum_comp e,
              Fintype.sum_sum_type] using congrFun hxy (Sum.inl i')
          · have h0 : ∀ v : Fin r → F, ((B * Z) *ᵥ liftV v) (e (Sum.inr i')) = 0 := fun v ↦ by
              rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp e, Fintype.sum_sum_type]
              simp only [liftV, Equiv.symm_apply_apply, mul_zero, Finset.sum_const_zero, add_zero]
              exact Finset.sum_eq_zero fun j _ ↦ by
                have h := congrFun (congrFun hBZ (Sum.inr i')) (Sum.inl j)
                simp only [submatrix_apply, fromBlocks_apply₂₁] at h; simp [h]
            simp [h0]
        · simpa [liftV, D₁, Matrix.mulVec, dotProduct, ← Equiv.sum_comp e,
            Fintype.sum_sum_type] using congrFun hxy (Sum.inr i)
      ext j; simpa [liftV] using congrFun (hinj hveq) (e (Sum.inl j))
    rw [rank_eq_finrank_span_cols, ← Set.finrank,
      ← linearIndependent_iff_card_eq_finrank_span.mp (Matrix.mulVec_injective_iff.mp hinj₁),
      Fintype.card_fin]
  have hdetB : B.det ≠ 0 ↔ B₁.det ≠ 0 := by
    rw [← mul_ne_zero_iff_right (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det Z).mp hZ)),
      ← det_mul, ← det_submatrix_equiv_self e (B * Z), hBZ, det_fromBlocks_zero₂₁, det_one, mul_one]
  exact ⟨B₁, D₁, hfullRS, hdetB, fun C ↦ det_fromBlocks_rankNormalForm_iff hr hZ hBZ hDZ C⟩

section EquivReduction

variable {ι F : Type*} [Field F] [Fintype ι] {n : ℕ}

private lemma rank_fromCols_reduce_left (eι : Fin n ≃ ι) {A B : Matrix ι ι F}
    {X Y : Matrix (Fin n) (Fin n) F} (hX : IsUnit X) (hY : IsUnit Y)
    (hXY : X * A.submatrix eι eι * Y = rankNormalForm F n n (A.submatrix eι eι).rank)
    (hrow : (fromCols A B).rank = n) :
    (fromCols (rankNormalForm F n n (A.submatrix eι eι).rank) (X * B.submatrix eι eι)).rank =
      n := by
  rw [← hXY, ← show X * fromCols (A.submatrix eι eι) (B.submatrix eι eι) * fromBlocks Y 0 0 1 =
        fromCols (X * A.submatrix eι eι * Y) (X * B.submatrix eι eι) by
      ext i (j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply],
    rank_mul_right_of_isUnit _ (isUnit_fromBlocks_diag hY isUnit_one), rank_mul_left_of_isUnit hX,
    ← show (fromCols A B).submatrix eι (Equiv.sumCongr eι eι) =
      fromCols (A.submatrix eι eι) (B.submatrix eι eι) by ext i (j | j) <;> rfl,
    rank_submatrix, hrow]

private lemma rank_fromRows_reduce_left (eι : Fin n ≃ ι) {B D : Matrix ι ι F}
    {X : Matrix (Fin n) (Fin n) F} (hX : IsUnit X) (hcol : (fromRows B D).rank = n) :
    (fromRows (X * B.submatrix eι eι) (D.submatrix eι eι)).rank = n := by
  rw [← show fromBlocks X 0 0 1 * fromRows (B.submatrix eι eι) (D.submatrix eι eι) =
        fromRows (X * B.submatrix eι eι) (D.submatrix eι eι) by
      ext (i | i) j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply],
    rank_mul_left_of_isUnit (isUnit_fromBlocks_diag hX isUnit_one),
    ← show (fromRows B D).submatrix (Equiv.sumCongr eι eι) eι =
      fromRows (B.submatrix eι eι) (D.submatrix eι eι) by ext (i | i) j <;> rfl,
    rank_submatrix, hcol]

private lemma det_fromBlocks_lift [DecidableEq ι] (eι : Fin n ≃ ι) {A B D : Matrix ι ι F}
    {X C'' : Matrix (Fin n) (Fin n) F} {uY : (Matrix (Fin n) (Fin n) F)ˣ}
    (hXY : X * A.submatrix eι eι * uY.val = rankNormalForm F n n (A.submatrix eι eι).rank)
    (hdet : (fromBlocks (rankNormalForm F n n (A.submatrix eι eι).rank)
      (X * B.submatrix eι eι) C'' (D.submatrix eι eι)).det ≠ 0) :
    (fromBlocks A B ((C'' * uY⁻¹.val).submatrix eι.symm eι.symm) D).det ≠ 0 := by
  rw [← det_submatrix_equiv_ne_zero_iff _ (Equiv.sumCongr eι eι) (Equiv.sumCongr eι eι),
    show (fromBlocks A B ((C'' * uY⁻¹.val).submatrix eι.symm eι.symm) D).submatrix
        (Equiv.sumCongr eι eι) (Equiv.sumCongr eι eι) =
      fromBlocks (A.submatrix eι eι) (B.submatrix eι eι) (C'' * uY⁻¹.val) (D.submatrix eι eι) by
      ext (i | i) (j | j) <;> simp]
  have hprod : fromBlocks X 0 0 1 *
      fromBlocks (A.submatrix eι eι) (B.submatrix eι eι) (C'' * uY⁻¹.val) (D.submatrix eι eι) *
      fromBlocks uY.val 0 0 1 = fromBlocks (rankNormalForm F n n (A.submatrix eι eι).rank)
        (X * B.submatrix eι eι) C'' (D.submatrix eι eι) := by
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add]
    rw [hXY, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  intro hzero; exact hdet (by rw [← hprod, det_mul, det_mul, hzero, mul_zero, zero_mul])

end EquivReduction

end BlockReductionHelpers

section SingleStepCompletion

open Module

private lemma exists_rank_add_mul_eq_of_field {F : Type*} [Field F] {r n : ℕ} (hrn : r ≤ n)
    (R : Matrix (Fin r) (Fin n) F) (S : Matrix (Fin r) (Fin r) F)
    (hfull : (fromCols R S).rank = r) :
    ∃ Z : Matrix (Fin r) (Fin n) F, (R + S * Z).rank = r := by
  obtain ⟨X, Y, hX, ⟨uY, rfl⟩, hXY⟩ := exists_isUnit_mul_mul_eq_rankNormalForm S
  let k := S.rank; have hkr : k ≤ r := S.rank_le_height; let R' := X * R
  have hfull' : (fromCols R' (rankNormalForm F r r k)).rank = r := by
    rw [← hXY, ← show X * fromCols R S * fromBlocks (1 : Matrix (Fin n) (Fin n) F) 0 0 uY.val =
        fromCols R' (X * S * uY.val) by
      ext i (j | j) <;> simp [R', Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply],
      rank_mul_right_of_isUnit _ (isUnit_fromBlocks_diag isUnit_one uY.isUnit),
      rank_mul_left_of_isUnit hX, hfull]
  let e := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hkr))
  let botRows : Fin (r - k) → (Fin n → F) := fun j ↦ R' (e (Sum.inr j))
  have hli_bot : LinearIndependent F botRows :=
    linearIndependent_botRows_of_rankNormalForm hkr hfull'
  let W := Submodule.span F (Set.range botRows)
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl W
  have hdimU : k ≤ finrank F U := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hU
    rw [finrank_span_eq_card hli_bot, Fintype.card_fin, Module.finrank_fin_fun] at hsum; omega
  let bU := finBasis F U
  let Z' : Matrix (Fin r) (Fin n) F := Matrix.of fun i ↦ match e.symm i with
    | Sum.inl j => (bU (Fin.castLE hdimU j) : Fin n → F) - R' i | Sum.inr _ => 0
  refine ⟨uY.val * Z', ?_⟩
  rw [← rank_mul_left_of_isUnit hX, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hXY]
  have hbot_eq : (fun j : Fin (r - k) ↦ (R' + rankNormalForm F r r k * Z').row (e (Sum.inr j))) =
      botRows := by
    funext j; rw [row_add_rankNormalForm_mul]
    simp [botRows, show ¬ (e (Sum.inr j)).1 < k by simp [e]]
  have htop_eq : (fun j : Fin k ↦ (R' + rankNormalForm F r r k * Z').row (e (Sum.inl j))) =
      fun j ↦ (bU (Fin.castLE hdimU j) : Fin n → F) := by
    funext j; rw [row_add_rankNormalForm_mul]; ext c
    simp [Z', show (e (Sum.inl j)).1 < k by simp [e]]
  have hli : LinearIndependent F (R' + rankNormalForm F r r k * Z').row := by
    refine linearIndependent_of_split_mkQ _ e (by rwa [hbot_eq]) ?_
    rw [hbot_eq]
    have hker : LinearMap.ker (W.mkQ.comp U.subtype) = ⊥ := by
      rw [Submodule.eq_bot_iff]; rintro ⟨u, hu⟩ h
      exact Subtype.ext (Submodule.disjoint_def.mp hU.symm.disjoint u hu
        ((Submodule.Quotient.mk_eq_zero W).mp h))
    convert (bU.linearIndependent.comp (Fin.castLE hdimU) (Fin.castLE_injective hdimU)).map'
      (W.mkQ.comp U.subtype) hker using 1
    funext j; exact congrArg W.mkQ (congrFun htop_eq j)
  simpa [Fintype.card_fin] using hli.rank_matrix

/-- Over any field $F$, if $A_2, A_3, B_3 \in M_{\iota \times \iota}(F)$ satisfy
$\mathrm{rank}(A_2 \;\; A_3) = |\iota|$ and $\mathrm{rank}\binom{A_3}{B_3} = |\iota|$, then
there exists $B_2 \in M_{\iota \times \iota}(F)$ such that
$\begin{pmatrix} A_2 & A_3 \\ B_2 & B_3 \end{pmatrix}$ has unit determinant. -/
theorem exists_isUnit_det_fromBlocks_left {ι F : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (A₂ A₃ B₃ : Matrix ι ι F) (hrow : (fromCols A₂ A₃).rank = Fintype.card ι)
    (hcol : (fromRows A₃ B₃).rank = Fintype.card ι) :
    ∃ B₂ : Matrix ι ι F, IsUnit (fromBlocks A₂ A₃ B₂ B₃).det := by
  let eι := (Fintype.equivFin ι).symm; let A' := A₂.submatrix eι eι
  obtain ⟨X, Y, hX, ⟨uY, rfl⟩, hXY⟩ := exists_isUnit_mul_mul_eq_rankNormalForm A'
  have hr : A'.rank ≤ Fintype.card ι := A'.rank_le_height
  obtain ⟨B₁, D₁, hfullRS, _, hiff⟩ := exists_reduced_block_pair hr (X * A₃.submatrix eι eι)
    (B₃.submatrix eι eι) (rank_fromCols_reduce_left eι hX uY.isUnit hXY hrow)
    (rank_fromRows_reduce_left eι hX hcol)
  obtain ⟨Z₀, hZ₀⟩ := exists_rank_add_mul_eq_of_field hr D₁ᵀ B₁ᵀ hfullRS
  let C₁ : Matrix (Fin (Fintype.card ι)) (Fin A'.rank) F := -Z₀ᵀ
  let M₁ := D₁ - C₁ * B₁
  have hM₁ : M₁.rank = A'.rank := by
    rw [← rank_transpose, show M₁ᵀ = D₁ᵀ + B₁ᵀ * Z₀ by
      simp [M₁, C₁, transpose_mul, sub_eq_add_neg]]; exact hZ₀
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl (LinearMap.range M₁.mulVecLin)
  have hdimU : finrank F U = Fintype.card ι - A'.rank := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hU
    rw [show finrank F (LinearMap.range M₁.mulVecLin) = A'.rank from hM₁,
      Module.finrank_fin_fun] at hsum; omega
  obtain ⟨C'', hC₁, hrank⟩ := exists_completion_from_isCompl hr C₁ hdimU
  exact ⟨(C'' * uY⁻¹.val).submatrix eι.symm eι.symm, isUnit_iff_ne_zero.mpr
    (det_fromBlocks_lift eι hXY (by rw [hiff C'', hC₁]; exact hrank M₁ hU))⟩

/-- Over any field $F$, if $A_0, A_1, B_0 \in M_{\iota \times \iota}(F)$ satisfy
$\mathrm{rank}(A_0 \;\; A_1) = |\iota|$ and $\mathrm{rank}\binom{A_0}{B_0} = |\iota|$, then
there exists $B_1 \in M_{\iota \times \iota}(F)$ such that
$\begin{pmatrix} A_0 & A_1 \\ B_0 & B_1 \end{pmatrix}$ has unit determinant. -/
theorem exists_isUnit_det_fromBlocks_right {ι F : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (A₀ A₁ B₀ : Matrix ι ι F) (hrow : (fromCols A₀ A₁).rank = Fintype.card ι)
    (hcol : (fromRows A₀ B₀).rank = Fintype.card ι) :
    ∃ B₁ : Matrix ι ι F, IsUnit (fromBlocks A₀ A₁ B₀ B₁).det := by
  obtain ⟨B₁, hB₁⟩ := exists_isUnit_det_fromBlocks_left A₁ A₀ B₀
    (by rwa [rank_fromCols_comm]) hcol
  exact ⟨B₁, isUnit_iff_ne_zero.mpr (det_fromBlocks_comm_cols_ne_zero (isUnit_iff_ne_zero.mp hB₁))⟩

end SingleStepCompletion

section SimultaneousAffineShift

open Module

private lemma exists_shift_rankNormalForm_of_ne_one {F : Type*} [Field F] {d k : ℕ}
    (hk : k ≤ d) (hk1 : k ≠ 1) (R₁ R₂ : Matrix (Fin d) (Fin d) F)
    (hr₂ : (fromCols R₂ (rankNormalForm F d d k)).rank = d) :
    ∃ Z : Matrix (Fin d) (Fin d) F,
      (R₁ + Z).rank = d ∧ (R₂ + rankNormalForm F d d k * Z).rank = d := by
  let e := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hk))
  let botRows : Fin (d - k) → (Fin d → F) := fun j ↦ R₂ (e (Sum.inr j))
  have hbot := linearIndependent_botRows_of_rankNormalForm hk hr₂
  let W := Submodule.span F (Set.range botRows)
  have hdimQ : finrank F ((Fin d → F) ⧸ W) = k := by
    have hsum := Submodule.finrank_quotient_add_finrank W
    rw [finrank_span_eq_card hbot, Fintype.card_fin, Module.finrank_fin_fun] at hsum; omega
  let φ := ((finBasis F ((Fin d → F) ⧸ W)).reindex (finCongr hdimQ)).equivFun
  let v' : Fin k → (Fin k → F) := fun i ↦ φ (W.mkQ (R₁ (e (Sum.inl i))))
  let w' : Fin k → (Fin k → F) := fun i ↦ φ (W.mkQ (R₂ (e (Sum.inl i))))
  obtain ⟨z', b₁, b₂, hb₁, hb₂⟩ :=
    exists_basis_add_and_basis_add (Or.inr (by simpa using hk1)) v' w'
  choose zTop hzTop using fun i : Fin k ↦ Submodule.mkQ_surjective W (φ.symm (z' i))
  let Z : Matrix (Fin d) (Fin d) F := Matrix.of fun i ↦
    match e.symm i with | Sum.inl j => zTop j | Sum.inr _ => R₂ i - R₁ i
  refine ⟨Z, ?_, ?_⟩
  · have hbot₁ : (fun j : Fin (d - k) ↦ (R₁ + Z).row (e (Sum.inr j))) = botRows := by
      ext j c; simp [Z, botRows]
    have hli₁ : LinearIndependent F (R₁ + Z).row := by
      refine linearIndependent_of_split_mkQ (R₁ + Z).row e (by rwa [hbot₁]) ?_
      rw [hbot₁, show (fun i : Fin k ↦ W.mkQ ((R₁ + Z).row (e (Sum.inl i)))) =
          fun i ↦ φ.symm (b₁ i) by
        ext i; rw [show (R₁ + Z).row (e (Sum.inl i)) = R₁ (e (Sum.inl i)) + zTop i by
          ext c; simp [Z], map_add, hzTop i, hb₁, map_add]; simp [v']]
      exact b₁.linearIndependent.map' φ.symm.toLinearMap φ.symm.ker
    simpa [Fintype.card_fin] using hli₁.rank_matrix
  · have hbot₂ : (fun j : Fin (d - k) ↦ (R₂ + rankNormalForm F d d k * Z).row (e (Sum.inr j))) =
        botRows := by
      funext j; rw [row_add_rankNormalForm_mul]
      simp [botRows, show ¬ (e (Sum.inr j)).1 < k by simp [e]]
    have hli₂ : LinearIndependent F (R₂ + rankNormalForm F d d k * Z).row := by
      refine linearIndependent_of_split_mkQ _ e (by rwa [hbot₂]) ?_
      rw [hbot₂, show (fun i : Fin k ↦ W.mkQ ((R₂ + rankNormalForm F d d k * Z).row
          (e (Sum.inl i)))) = fun i ↦ φ.symm (b₂ i) by
        ext i; rw [row_add_rankNormalForm_mul, ite_eq_left (by simp [e]),
          show Z (e (Sum.inl i)) = zTop i by ext c; simp [Z], map_add, hzTop i, hb₂, map_add]
        simp [w']]
      exact b₂.linearIndependent.map' φ.symm.toLinearMap φ.symm.ker
    simpa [Fintype.card_fin] using hli₂.rank_matrix

private lemma linearIndependent_two_step {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {d : ℕ} (hd : 2 ≤ d) {tail : Fin (d - 2) → V} (htail : LinearIndependent F tail)
    {v0 v1 : V} (hv0 : v0 ∉ Submodule.span F (Set.range tail))
    (hv1 : v1 ∉ Submodule.span F (Set.range tail) ⊔ (F ∙ v0))
    (f : Fin d → V) (hf0 : f ⟨0, by omega⟩ = v0) (hf1 : f ⟨1, by omega⟩ = v1)
    (hft : ∀ j : Fin (d - 2),
      f ((finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hd))) (Sum.inr j)) = tail j) :
    LinearIndependent F f := by
  let e2 := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hd))
  let W := Submodule.span F (Set.range tail)
  let i0 : Fin d := ⟨0, by omega⟩; let i1 : Fin d := ⟨1, by omega⟩
  have he20 : e2 (Sum.inl 0) = i0 := by ext; simp [e2, i0]
  have he21 : e2 (Sum.inl 1) = i1 := by ext; simp [e2, i1]
  have hft' : ∀ j : Fin (d - 2), f (e2 (Sum.inr j)) = tail j := hft
  rw [Fintype.linearIndependent_iff]; intro g hg
  rw [← Equiv.sum_comp e2, Fintype.sum_sum_type, Fin.sum_univ_two, he20, he21, hf0, hf1] at hg
  have htm : (∑ j : Fin (d - 2), g (e2 (Sum.inr j)) • f (e2 (Sum.inr j))) ∈ W :=
    Submodule.sum_mem W fun j _ ↦ by
      rw [hft' j]; exact W.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
  have hg1 : g i1 = 0 := by
    by_contra hne
    have hmem : g i1 • v1 ∈ W ⊔ (F ∙ v0) := by
      rw [show g i1 • v1 = -(g i0 • v0 + ∑ j : Fin (d - 2), g (e2 (Sum.inr j)) • f (e2 (Sum.inr j)))
        from eq_neg_of_add_eq_zero_left (by simpa only [add_assoc, add_left_comm] using hg)]
      exact Submodule.neg_mem _ (Submodule.add_mem _
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v0)))
        (Submodule.mem_sup_left htm))
    exact hv1 (by simpa only [inv_smul_smul₀ hne] using (W ⊔ (F ∙ v0)).smul_mem (g i1)⁻¹ hmem)
  rw [hg1, zero_smul, add_zero] at hg
  have hg0 : g i0 = 0 := by
    by_contra hne
    have hmem : g i0 • v0 ∈ W := by rw [eq_neg_of_add_eq_zero_left hg]; exact W.neg_mem htm
    exact hv0 (by simpa only [inv_smul_smul₀ hne] using W.smul_mem (g i0)⁻¹ hmem)
  rw [hg0, zero_smul, zero_add] at hg
  have hgt := Fintype.linearIndependent_iff.mp htail _ (by simpa [hft'] using hg)
  intro x; rcases e2.surjective x with ⟨a | j, rfl⟩
  · fin_cases a
    · simpa [he20] using hg0
    · simpa [he21] using hg1
  · exact hgt j

private lemma exists_shift_rankNormalForm_one {F : Type*} [Field F] [Finite F] {d : ℕ}
    (hd : 2 ≤ d) (R₁ R₂ : Matrix (Fin d) (Fin d) F)
    (hr₂ : (fromCols R₂ (rankNormalForm F d d 1)).rank = d) :
    ∃ Z : Matrix (Fin d) (Fin d) F,
      (R₁ + Z).rank = d ∧ (R₂ + rankNormalForm F d d 1 * Z).rank = d := by
  classical
  have : Fintype F := Fintype.ofFinite F
  let e1 := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' (by omega : 1 ≤ d)))
  have hbot1 := linearIndependent_botRows_of_rankNormalForm (by omega : 1 ≤ d) hr₂
  let e2 := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hd))
  let tail : Fin (d - 2) → (Fin d → F) := fun j ↦ R₂ (e2 (Sum.inr j))
  let i0 : Fin d := ⟨0, by omega⟩; let i1 : Fin d := ⟨1, by omega⟩
  have htail_eq : ∀ j : Fin (d - 2), tail j = R₂ (e1 (Sum.inr ⟨j.1 + 1, by omega⟩)) := fun j ↦ by
    dsimp [tail]; congr 1; ext; simp [e1, e2]; omega
  have hw1_eq : R₂ i1 = R₂ (e1 (Sum.inr ⟨0, by omega⟩)) :=
    congrArg R₂ (Fin.ext (by simp [e1, i1]))
  have htail_li : LinearIndependent F tail := by
    convert hbot1.comp (fun j : Fin (d - 2) ↦ (⟨j.1 + 1, by omega⟩ : Fin (d - 1)))
      (fun a b hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)) using 1
    funext j; exact htail_eq j
  let W := Submodule.span F (Set.range tail)
  have hw1_not : R₂ i1 ∉ W := by
    let s : Set (Fin (d - 1)) := {k | k.1 ≠ 0}
    have hsub : Set.range tail ⊆ (fun j : Fin (d - 1) ↦ R₂ (e1 (Sum.inr j))) '' s := by
      rintro _ ⟨j, rfl⟩; exact ⟨⟨j.1 + 1, by omega⟩, by simp [s], (htail_eq j).symm⟩
    rw [hw1_eq]; exact fun h ↦ hbot1.notMem_span_image
      (show (⟨0, by omega⟩ : Fin (d - 1)) ∉ s by simp [s]) (Submodule.span_mono hsub h)
  let W' := W ⊔ (F ∙ R₂ i1)
  have hdimW : finrank F W = d - 2 := by rw [finrank_span_eq_card htail_li, Fintype.card_fin]
  have hdimW' : finrank F W' = d - 1 := by
    rw [finrank_sup_span_singleton_of_not_mem' hw1_not, hdimW]; omega
  have hcardSub : ∀ (S : Submodule F (Fin d → F)) (a : Fin d → F),
      (Finset.univ.filter fun z : Fin d → F ↦ a + z ∈ S).card = Fintype.card F ^ finrank F S :=
    fun S a ↦ by
      rw [show (Finset.univ.filter fun z : Fin d → F ↦ a + z ∈ S).card = Fintype.card S by
          rw [← Finset.card_univ]
          exact Finset.card_bij (fun z hz ↦ ⟨a + z, (Finset.mem_filter.mp hz).2⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ add_left_cancel (congrArg Subtype.val h))
            (fun ⟨s, hs⟩ _ ↦ ⟨s - a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa⟩,
              Subtype.ext (by abel_nf)⟩),
        Fintype.card_congr (finBasis F S).equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin]
  obtain ⟨z0, hz0W', hz0W⟩ : ∃ z0 : Fin d → F, R₂ i0 + z0 ∉ W' ∧ R₁ i0 + z0 ∉ W := by
    let bad₁ := Finset.univ.filter fun z : Fin d → F ↦ R₂ i0 + z ∈ W'
    let bad₂ := Finset.univ.filter fun z : Fin d → F ↦ R₁ i0 + z ∈ W
    have hlt : (bad₁ ∪ bad₂).card < (Finset.univ : Finset (Fin d → F)).card := by
      have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
      have hq_sq : Fintype.card F + 1 < Fintype.card F * Fintype.card F := by nlinarith
      calc (bad₁ ∪ bad₂).card ≤ bad₁.card + bad₂.card := Finset.card_union_le bad₁ bad₂
        _ = Fintype.card F ^ (d - 1) + Fintype.card F ^ (d - 2) := by
            rw [hcardSub W' (R₂ i0), hcardSub W (R₁ i0), hdimW', hdimW]
        _ < Fintype.card F ^ d := by
            rw [show Fintype.card F ^ (d - 1) = Fintype.card F ^ (d - 2) * Fintype.card F by
                rw [← pow_succ, show d - 2 + 1 = d - 1 by omega],
              show Fintype.card F ^ d = Fintype.card F ^ (d - 2) * (Fintype.card F * Fintype.card F)
                by rw [← pow_two, ← pow_add, show d - 2 + 2 = d by omega]]
            nlinarith [hq_sq, pow_pos (Fintype.card_pos (α := F)) (d - 2)]
        _ = (Finset.univ : Finset (Fin d → F)).card := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    obtain ⟨z0, _, hz0⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    rw [Finset.mem_union, not_or] at hz0
    exact ⟨z0, by simpa [bad₁] using hz0.1, by simpa [bad₂] using hz0.2⟩
  obtain ⟨u1, hu1⟩ : ∃ u1 : Fin d → F, u1 ∉ W ⊔ (F ∙ (R₁ i0 + z0)) := by
    by_contra h; push Not at h
    have hdimU' : finrank F ↥(W ⊔ (F ∙ (R₁ i0 + z0))) = d - 1 := by
      rw [finrank_sup_span_singleton_of_not_mem' hz0W, hdimW]; omega
    rw [Submodule.eq_top_iff'.mpr h, finrank_top, Module.finrank_fin_fun] at hdimU'; omega
  let Z : Matrix (Fin d) (Fin d) F := Matrix.of fun i ↦
    if i.1 = 0 then z0 else if i.1 = 1 then u1 - R₁ i1 else R₂ i - R₁ i
  refine ⟨Z, ?_, ?_⟩
  · simpa [Fintype.card_fin] using (linearIndependent_two_step hd htail_li hz0W hu1 (R₁ + Z).row
      (by ext c; simp [Z, i0]) (by ext c; simp [Z, i1])
      (fun j ↦ by ext c; simp [Z, tail, e2, show 2 + j.1 ≠ 1 by omega])).rank_matrix
  · have hli_swap := linearIndependent_two_step hd htail_li hw1_not hz0W'
      (fun k : Fin d ↦ (R₂ + rankNormalForm F d d 1 * Z).row (Equiv.swap i0 i1 k))
      (by rw [Equiv.swap_apply_left, row_add_rankNormalForm_mul]; simp [i1])
      (by rw [Equiv.swap_apply_right, row_add_rankNormalForm_mul]; ext c; simp [Z, i0])
      (fun j ↦ by
        have hne0 : e2 (Sum.inr j) ≠ i0 := fun h ↦ by
          have := congrArg Fin.val h; simp [e2, i0] at this
        have hne1 : e2 (Sum.inr j) ≠ i1 := fun h ↦ by
          have := congrArg Fin.val h; simp [e2, i1] at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1, row_add_rankNormalForm_mul,
          ite_eq_right (by simp [e2])])
    have hli₂ : LinearIndependent F (R₂ + rankNormalForm F d d 1 * Z).row := by
      convert hli_swap.comp (Equiv.swap i0 i1) (Equiv.swap i0 i1).injective using 1; funext k; simp
    simpa [Fintype.card_fin] using hli₂.rank_matrix

private lemma exists_rank_add_mul_eq_of_isUnit_left {F : Type*} [Field F] [Finite F] {d : ℕ}
    (hd : 2 ≤ d) (R₁ R₂ S₁ S₂ : Matrix (Fin d) (Fin d) F)
    (hr₂ : (fromCols R₂ S₂).rank = d) (hS₁ : IsUnit S₁.det) :
    ∃ Z : Matrix (Fin d) (Fin d) F, (R₁ + S₁ * Z).rank = d ∧ (R₂ + S₂ * Z).rank = d := by
  obtain ⟨X, Y, hX, hY, hXY⟩ := exists_isUnit_mul_mul_eq_rankNormalForm S₂
  obtain ⟨uSY, huSY⟩ := ((isUnit_iff_isUnit_det S₁).mpr hS₁).mul hY
  let R₁' := uSY⁻¹.val * R₁; let R₂' := X * R₂
  have hr₂' : (fromCols R₂' (rankNormalForm F d d S₂.rank)).rank = d := by
    rw [← hXY, ← show X * fromCols R₂ S₂ * fromBlocks (1 : Matrix (Fin d) (Fin d) F) 0 0 Y =
        fromCols R₂' (X * S₂ * Y) by
      ext i (j | j) <;> simp [R₂', Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply],
      rank_mul_right_of_isUnit _ (isUnit_fromBlocks_diag isUnit_one hY),
      rank_mul_left_of_isUnit hX, hr₂]
  obtain ⟨Z', h1', h2'⟩ : ∃ Z' : Matrix (Fin d) (Fin d) F,
      (R₁' + Z').rank = d ∧ (R₂' + rankNormalForm F d d S₂.rank * Z').rank = d := by
    by_cases hk1 : S₂.rank = 1
    · rw [hk1] at hr₂' ⊢; exact exists_shift_rankNormalForm_one hd R₁' R₂' hr₂'
    · exact exists_shift_rankNormalForm_of_ne_one S₂.rank_le_height hk1 R₁' R₂' hr₂'
  refine ⟨Y * Z', ?_, ?_⟩
  · rw [show R₁ + S₁ * (Y * Z') = uSY.val * (R₁' + Z') by
        rw [Matrix.mul_add, show uSY.val * R₁' = R₁ by simp [R₁', ← Matrix.mul_assoc],
          ← Matrix.mul_assoc, ← huSY], rank_mul_left_of_isUnit uSY.isUnit, h1']
  · rw [← rank_mul_left_of_isUnit hX, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hXY]
    exact h2'

/-- Simultaneous full-rank affine matrix shift over a finite field $F$: for $R_1, R_2 \in
M_{m \times n}(F)$ and $S_1, S_2 \in M_{m \times m}(F)$ with $|m| \le |n|$ and
$\mathrm{rank}(R_1 \;\; S_1) = \mathrm{rank}(R_2 \;\; S_2) = |m|$, if either $|F| > 2$,
$|m| < |n|$, or $|n| \ge 2$ with at least one of $S_1, S_2$ invertible, then there exists
$Z \in M_{m \times n}(F)$ such that $\mathrm{rank}(R_1 + S_1 Z) = |m|$ and
$\mathrm{rank}(R_2 + S_2 Z) = |m|$. -/
theorem exists_rank_add_mul_eq_and_rank_add_mul_eq {m n F : Type*} [Field F] [Fintype F]
    [Fintype m] [DecidableEq m] [Fintype n] (R₁ R₂ : Matrix m n F) (S₁ S₂ : Matrix m m F)
    (hmn : Fintype.card m ≤ Fintype.card n)
    (hr₁ : (fromCols R₁ S₁).rank = Fintype.card m) (hr₂ : (fromCols R₂ S₂).rank = Fintype.card m)
    (hcond : 2 < Fintype.card F ∨ Fintype.card m < Fintype.card n ∨
      (2 ≤ Fintype.card n ∧ (IsUnit S₁.det ∨ IsUnit S₂.det))) :
    ∃ Z : Matrix m n F,
      (R₁ + S₁ * Z).rank = Fintype.card m ∧ (R₂ + S₂ * Z).rank = Fintype.card m := by
  classical
  by_cases hprob : 2 < Fintype.card F ∨ Fintype.card m < Fintype.card n
  · exact exists_of_half_lt_affineRankProb
      (one_half_lt_affineRankProb R₁ S₁ hmn hr₁ hprob)
      (one_half_lt_affineRankProb R₂ S₂ hmn hr₂ hprob)
  · rcases hcond with hF | hlt | ⟨hd, hunit⟩
    · exact absurd (Or.inl hF) hprob
    · exact absurd (Or.inr hlt) hprob
    · have heq : Fintype.card m = Fintype.card n := by have := not_or.mp hprob; omega
      let d := Fintype.card n
      let em : Fin d ≃ m := (finCongr heq.symm).trans (Fintype.equivFin m).symm
      let en : Fin d ≃ n := (Fintype.equivFin n).symm
      let R₁' := R₁.submatrix em en; let R₂' := R₂.submatrix em en
      let S₁' := S₁.submatrix em em; let S₂' := S₂.submatrix em em
      have hfromCols : ∀ (R : Matrix m n F) (S : Matrix m m F), (fromCols R S).rank =
          Fintype.card m → (fromCols (R.submatrix em en) (S.submatrix em em)).rank = d :=
        fun R S hr ↦ by
          rw [← show (fromCols R S).submatrix em (Equiv.sumCongr en em) =
              fromCols (R.submatrix em en) (S.submatrix em em) by ext i (j | j) <;> rfl,
            rank_submatrix, hr, heq]
      obtain ⟨Z', hZ₁', hZ₂'⟩ : ∃ Z' : Matrix (Fin d) (Fin d) F,
          (R₁' + S₁' * Z').rank = d ∧ (R₂' + S₂' * Z').rank = d := by
        rcases hunit with hS₁ | hS₂
        · exact exists_rank_add_mul_eq_of_isUnit_left hd R₁' R₂' S₁' S₂'
            (hfromCols R₂ S₂ hr₂) (by simpa [S₁', det_submatrix_equiv_self] using hS₁)
        · obtain ⟨Z', h2, h1⟩ := exists_rank_add_mul_eq_of_isUnit_left hd R₂' R₁' S₂' S₁'
            (hfromCols R₁ S₁ hr₁) (by simpa [S₂', det_submatrix_equiv_self] using hS₂)
          exact ⟨Z', h1, h2⟩
      refine ⟨Z'.submatrix em.symm en.symm, ?_, ?_⟩
      · rw [← rank_submatrix _ em en,
          show (R₁ + S₁ * Z'.submatrix em.symm en.symm).submatrix em en = R₁' + S₁' * Z' by
            ext i j; simp [R₁', S₁', Matrix.mul_apply, ← Equiv.sum_comp em], hZ₁', heq]
      · rw [← rank_submatrix _ em en,
          show (R₂ + S₂ * Z'.submatrix em.symm en.symm).submatrix em en = R₂' + S₂' * Z' by
            ext i j; simp [R₂', S₂', Matrix.mul_apply, ← Equiv.sum_comp em], hZ₂', heq]

end SimultaneousAffineShift

section TwoPairAndChainCompletion

open Module

/-- Simultaneous $2$-pair nonsingular $2 \times 2$ block completion over a finite field $F$: if
$A, B_1, B_2, D_1, D_2 \in M_{\iota \times \iota}(F)$ satisfy
$\mathrm{rank}(A \;\; B_1) = \mathrm{rank}(A \;\; B_2) = |\iota|$,
$\mathrm{rank}\binom{B_1}{D_1} = \mathrm{rank}\binom{B_2}{D_2} = |\iota|$, and at least one of
$|F| > 2$, $\det A = 0$, or ($|\iota| \ge 2$ and $\det B_1 \ne 0 \lor \det B_2 \ne 0$) holds,
then there exists $C \in M_{\iota \times \iota}(F)$ such that both
$\begin{pmatrix} A & B_1 \\ C & D_1 \end{pmatrix}$ and
$\begin{pmatrix} A & B_2 \\ C & D_2 \end{pmatrix}$ have nonzero determinant. -/
theorem exists_det_ne_zero_fromBlocks_and_fromBlocks {ι F : Type*} [Field F] [Fintype F]
    [Fintype ι] [DecidableEq ι] (A B₁ B₂ D₁ D₂ : Matrix ι ι F)
    (hrow₁ : (fromCols A B₁).rank = Fintype.card ι)
    (hrow₂ : (fromCols A B₂).rank = Fintype.card ι)
    (hcol₁ : (fromRows B₁ D₁).rank = Fintype.card ι)
    (hcol₂ : (fromRows B₂ D₂).rank = Fintype.card ι)
    (hcond : 2 < Fintype.card F ∨ A.det = 0 ∨
      (2 ≤ Fintype.card ι ∧ (B₁.det ≠ 0 ∨ B₂.det ≠ 0))) :
    ∃ C : Matrix ι ι F, (fromBlocks A B₁ C D₁).det ≠ 0 ∧ (fromBlocks A B₂ C D₂).det ≠ 0 := by
  let eι := (Fintype.equivFin ι).symm; let A' := A.submatrix eι eι
  obtain ⟨X, Y, hX, ⟨uY, rfl⟩, hXY⟩ := exists_isUnit_mul_mul_eq_rankNormalForm A'
  have hr : A'.rank ≤ Fintype.card ι := A'.rank_le_height
  obtain ⟨B₁₁, D₁₁, hfull₁, hdetB₁, hiff₁⟩ := exists_reduced_block_pair hr (X * B₁.submatrix eι eι)
    (D₁.submatrix eι eι) (rank_fromCols_reduce_left eι hX uY.isUnit hXY hrow₁)
    (rank_fromRows_reduce_left eι hX hcol₁)
  obtain ⟨B₂₁, D₂₁, hfull₂, hdetB₂, hiff₂⟩ := exists_reduced_block_pair hr (X * B₂.submatrix eι eι)
    (D₂.submatrix eι eι) (rank_fromCols_reduce_left eι hX uY.isUnit hXY hrow₂)
    (rank_fromRows_reduce_left eι hX hcol₂)
  have hXdet : X.det ≠ 0 := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det X).mp hX)
  have hcond' : 2 < Fintype.card F ∨
      Fintype.card (Fin A'.rank) < Fintype.card (Fin (Fintype.card ι)) ∨
      (2 ≤ Fintype.card (Fin (Fintype.card ι)) ∧ (IsUnit B₁₁ᵀ.det ∨ IsUnit B₂₁ᵀ.det)) := by
    simp only [Fintype.card_fin, det_transpose, isUnit_iff_ne_zero]
    rcases hcond with hF | hAdet | ⟨hn2, hBdet⟩
    · exact Or.inl hF
    · refine Or.inr (Or.inl ?_)
      have hne : A'.rank ≠ Fintype.card ι := fun h ↦
        (det_ne_zero_iff_rank_eq_card A').mpr (by simpa using h)
          (by simpa [A', det_submatrix_equiv_self] using hAdet)
      omega
    · refine Or.inr (Or.inr ⟨hn2, hBdet.imp (fun h ↦ hdetB₁.mp ?_) (fun h ↦ hdetB₂.mp ?_)⟩)
      · rw [det_mul]; exact mul_ne_zero hXdet (by simpa [det_submatrix_equiv_self] using h)
      · rw [det_mul]; exact mul_ne_zero hXdet (by simpa [det_submatrix_equiv_self] using h)
  obtain ⟨Z₀, hZ₁, hZ₂⟩ := exists_rank_add_mul_eq_and_rank_add_mul_eq D₁₁ᵀ D₂₁ᵀ B₁₁ᵀ B₂₁ᵀ
    (by simpa using hr) (by simpa using hfull₁) (by simpa using hfull₂) hcond'
  let C₁ : Matrix (Fin (Fintype.card ι)) (Fin A'.rank) F := -Z₀ᵀ
  let M₁ := D₁₁ - C₁ * B₁₁; let M₂ := D₂₁ - C₁ * B₂₁
  have hM₁ : M₁.rank = A'.rank := by
    rw [← rank_transpose, show M₁ᵀ = D₁₁ᵀ + B₁₁ᵀ * Z₀ by
      simp [M₁, C₁, transpose_mul, sub_eq_add_neg]]; simpa using hZ₁
  have hM₂ : M₂.rank = A'.rank := by
    rw [← rank_transpose, show M₂ᵀ = D₂₁ᵀ + B₂₁ᵀ * Z₀ by
      simp [M₂, C₁, transpose_mul, sub_eq_add_neg]]; simpa using hZ₂
  obtain ⟨U, hU₁, hU₂⟩ := Submodule.exists_isCompl_and_isCompl
    (W₁ := LinearMap.range M₁.mulVecLin) (W₂ := LinearMap.range M₂.mulVecLin)
    (by change M₁.rank = M₂.rank; rw [hM₁, hM₂])
  have hdimU : finrank F U = Fintype.card ι - A'.rank := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hU₁
    rw [show finrank F (LinearMap.range M₁.mulVecLin) = A'.rank from hM₁,
      Module.finrank_fin_fun] at hsum; omega
  obtain ⟨C'', hC₁, hrank⟩ := exists_completion_from_isCompl hr C₁ hdimU
  exact ⟨(C'' * uY⁻¹.val).submatrix eι.symm eι.symm,
    det_fromBlocks_lift eι hXY (by rw [hiff₁ C'', hC₁]; exact hrank M₁ hU₁),
    det_fromBlocks_lift eι hXY (by rw [hiff₂ C'', hC₁]; exact hrank M₂ hU₂)⟩

/-- Simultaneous $3$-step nonsingular $2 \times 2$ block completion over a finite field $F$: if
$|\iota| \ge 2$ or $|F| > 2$, and $A_0, A_1, A_2, A_3, B_0, B_3 \in M_{\iota \times \iota}(F)$
satisfy $\mathrm{rank}(A_0 \;\; A_1) = \mathrm{rank}(A_1 \;\; A_2) =
\mathrm{rank}(A_2 \;\; A_3) = |\iota|$ and $\mathrm{rank}\binom{A_0}{B_0} =
\mathrm{rank}\binom{A_3}{B_3} = |\iota|$, then there exist $B_1, B_2 \in
M_{\iota \times \iota}(F)$ making all three $2 \times 2$ block matrices
$\begin{pmatrix} A_0 & A_1 \\ B_0 & B_1 \end{pmatrix}$,
$\begin{pmatrix} A_1 & A_2 \\ B_1 & B_2 \end{pmatrix}$, and
$\begin{pmatrix} A_2 & A_3 \\ B_2 & B_3 \end{pmatrix}$ nonsingular. -/
theorem exists_det_ne_zero_fromBlocks_chain {ι F : Type*} [Field F] [Fintype F]
    [Fintype ι] [DecidableEq ι] (A₀ A₁ A₂ A₃ B₀ B₃ : Matrix ι ι F)
    (hcard : 2 ≤ Fintype.card ι ∨ 2 < Fintype.card F)
    (hrow₀₁ : (fromCols A₀ A₁).rank = Fintype.card ι)
    (hrow₁₂ : (fromCols A₁ A₂).rank = Fintype.card ι)
    (hrow₂₃ : (fromCols A₂ A₃).rank = Fintype.card ι)
    (hcol₀ : (fromRows A₀ B₀).rank = Fintype.card ι)
    (hcol₃ : (fromRows A₃ B₃).rank = Fintype.card ι) :
    ∃ B₁ B₂ : Matrix ι ι F,
      (fromBlocks A₀ A₁ B₀ B₁).det ≠ 0 ∧ (fromBlocks A₁ A₂ B₁ B₂).det ≠ 0 ∧
      (fromBlocks A₂ A₃ B₂ B₃).det ≠ 0 := by
  by_cases hcase : 2 < Fintype.card F ∨ A₁.det = 0
  · obtain ⟨B₂, hB₂₃⟩ := exists_isUnit_det_fromBlocks_left A₂ A₃ B₃ hrow₂₃ hcol₃
    obtain ⟨B₁, hB₁₀, hB₁₂⟩ := exists_det_ne_zero_fromBlocks_and_fromBlocks A₁ A₀ A₂ B₀ B₂
      (by rwa [rank_fromCols_comm]) hrow₁₂ hcol₀
      (rank_fromRows_left_of_isUnit_det_fromBlocks hB₂₃) (hcase.imp id Or.inl)
    exact ⟨B₁, B₂, det_fromBlocks_comm_cols_ne_zero hB₁₀, hB₁₂, isUnit_iff_ne_zero.mp hB₂₃⟩
  · obtain ⟨hq_le, hA₁_ne⟩ := not_or.mp hcase
    obtain ⟨B₁, hB₀₁⟩ := exists_isUnit_det_fromBlocks_right A₀ A₁ B₀ hrow₀₁ hcol₀
    obtain ⟨B₂, hB₂₁, hB₂₃⟩ := exists_det_ne_zero_fromBlocks_and_fromBlocks A₂ A₁ A₃ B₁ B₃
      (by rwa [rank_fromCols_comm]) hrow₂₃ (rank_fromRows_right_of_isUnit_det_fromBlocks hB₀₁)
      hcol₃ (Or.inr (Or.inr ⟨hcard.resolve_right hq_le, Or.inl hA₁_ne⟩))
    exact ⟨B₁, B₂, isUnit_iff_ne_zero.mp hB₀₁, det_fromBlocks_comm_cols_ne_zero hB₂₁, hB₂₃⟩

end TwoPairAndChainCompletion

section TwoPairSharpness

/-- Top-left $2 \times 2$ block $\begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix}$ of the sharpness
witness for simultaneous $2$-pair block completion over fields of order $2$. -/
def twoPairSharpnessTopLeft (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 0 else 1

/-- Definitional unfolding of `Matrix.twoPairSharpnessTopLeft`. -/
theorem twoPairSharpnessTopLeft_def (R : Type*) [Zero R] [One R] :
    twoPairSharpnessTopLeft R = Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 0 else 1 := rfl

@[simp, grind =]
theorem twoPairSharpnessTopLeft_apply (R : Type*) [Zero R] [One R] (i j : Fin 2) :
    twoPairSharpnessTopLeft R i j = if i = 0 ∧ j = 0 then 0 else 1 := rfl

/-- Top-right $2 \times 2$ block $\begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}$ of the sharpness
witness for simultaneous $2$-pair block completion over fields of order $2$. -/
def twoPairSharpnessTopRight (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0

/-- Definitional unfolding of `Matrix.twoPairSharpnessTopRight`. -/
theorem twoPairSharpnessTopRight_def (R : Type*) [Zero R] [One R] :
    twoPairSharpnessTopRight R = Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0 := rfl

@[simp, grind =]
theorem twoPairSharpnessTopRight_apply (R : Type*) [Zero R] [One R] (i j : Fin 2) :
    twoPairSharpnessTopRight R i j = if i = 1 ∧ j = 0 then 1 else 0 := rfl

/-- Bottom-right $2 \times 2$ block $\begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix}$ of the sharpness
witness for simultaneous $2$-pair block completion over fields of order $2$. -/
def twoPairSharpnessBotRight (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0

/-- Definitional unfolding of `Matrix.twoPairSharpnessBotRight`. -/
theorem twoPairSharpnessBotRight_def (R : Type*) [Zero R] [One R] :
    twoPairSharpnessBotRight R = Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0 := rfl

@[simp, grind =]
theorem twoPairSharpnessBotRight_apply (R : Type*) [Zero R] [One R] (i j : Fin 2) :
    twoPairSharpnessBotRight R i j = if i = 1 ∧ j = 1 then 1 else 0 := rfl

/-- Over any commutative ring $R$, `Matrix.twoPairSharpnessTopLeft R` has determinant $-1$. -/
theorem det_twoPairSharpnessTopLeft (R : Type*) [CommRing R] :
    (twoPairSharpnessTopLeft R).det = -1 := by rw [det_fin_two]; simp

/-- Over any commutative ring $R$, `Matrix.twoPairSharpnessTopRight R` has determinant $0$. -/
theorem det_twoPairSharpnessTopRight (R : Type*) [CommRing R] :
    (twoPairSharpnessTopRight R).det = 0 := by rw [det_fin_two]; simp

/-- Over any commutative ring $R$, `Matrix.twoPairSharpnessBotRight R` has determinant $0$. -/
theorem det_twoPairSharpnessBotRight (R : Type*) [CommRing R] :
    (twoPairSharpnessBotRight R).det = 0 := by rw [det_fin_two]; simp

/-- Over any field $F$, `(twoPairSharpnessTopLeft F | twoPairSharpnessTopRight F)` has rank $2$. -/
theorem rank_fromCols_twoPairSharpness (F : Type*) [Field F] :
    (fromCols (twoPairSharpnessTopLeft F) (twoPairSharpnessTopRight F)).rank = 2 := by
  refine le_antisymm ((rank_le_card_height _).trans_eq (Fintype.card_fin 2)) ?_
  have hdet : (twoPairSharpnessTopLeft F).det ≠ 0 := by
    rw [det_twoPairSharpnessTopLeft]; exact neg_ne_zero.mpr one_ne_zero
  simpa [show (fromCols (twoPairSharpnessTopLeft F) (twoPairSharpnessTopRight F)).submatrix
      id Sum.inl = twoPairSharpnessTopLeft F by ext i j; rfl,
    rank_of_det_ne_zero hdet, Fintype.card_fin] using
    rank_submatrix_le (fromCols (twoPairSharpnessTopLeft F) (twoPairSharpnessTopRight F))
      id Sum.inl

/-- Over any field $F$, $\binom{\text{twoPairSharpnessTopRight } F}
{\text{twoPairSharpnessBotRight } F}$ has full rank $2$. -/
theorem rank_fromRows_twoPairSharpness_botRight (F : Type*) [Field F] :
    (fromRows (twoPairSharpnessTopRight F) (twoPairSharpnessBotRight F)).rank = 2 := by
  refine le_antisymm ((rank_le_card_width _).trans_eq (Fintype.card_fin 2)) ?_
  let rIdx : Fin 2 → Fin 2 ⊕ Fin 2 := fun i ↦ if i = 0 then Sum.inl 1 else Sum.inr 1
  have hsub : (fromRows (twoPairSharpnessTopRight F) (twoPairSharpnessBotRight F)).submatrix
      rIdx id = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [rIdx]
  simpa [hsub, rank_one, Fintype.card_fin] using
    rank_submatrix_le (fromRows (twoPairSharpnessTopRight F) (twoPairSharpnessBotRight F)) rIdx id

/-- Over any field $F$, $\binom{\text{twoPairSharpnessTopRight } F}{I_2}$ has full rank $2$. -/
theorem rank_fromRows_twoPairSharpness_one (F : Type*) [Field F] :
    (fromRows (twoPairSharpnessTopRight F) (1 : Matrix (Fin 2) (Fin 2) F)).rank = 2 := by
  refine le_antisymm ((rank_le_card_width _).trans_eq (Fintype.card_fin 2)) ?_
  simpa only [show (fromRows (twoPairSharpnessTopRight F) (1 : Matrix (Fin 2) (Fin 2) F)).submatrix
      Sum.inr id = 1 by ext i j; rfl, rank_one, Fintype.card_fin] using
    rank_submatrix_le (fromRows (twoPairSharpnessTopRight F) (1 : Matrix (Fin 2) (Fin 2) F))
      Sum.inr id

private def twoPairSharpnessTopLeftInv (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -1 else if i = 1 ∧ j = 1 then 0 else 1

@[instance_reducible]
private def twoPairSharpnessTopLeft_invertible (R : Type*) [CommRing R] :
    Invertible (twoPairSharpnessTopLeft R) :=
  invertibleOfRightInverse _ (twoPairSharpnessTopLeftInv R) (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [twoPairSharpnessTopLeftInv, Matrix.mul_apply, Fin.sum_univ_two])

/-- Over any commutative ring $R$, the first sharpness block determinant equals $C_{0,0}$. -/
theorem det_fromBlocks_twoPairSharpness_botRight {R : Type*} [CommRing R]
    (C : Matrix (Fin 2) (Fin 2) R) :
    (fromBlocks (twoPairSharpnessTopLeft R) (twoPairSharpnessTopRight R)
      C (twoPairSharpnessBotRight R)).det = C 0 0 := by
  let : Invertible (twoPairSharpnessTopLeft R) := twoPairSharpnessTopLeft_invertible R
  have hinv : ⅟(twoPairSharpnessTopLeft R) = twoPairSharpnessTopLeftInv R := rfl
  rw [det_fromBlocks₁₁, det_twoPairSharpnessTopLeft, hinv, det_fin_two]
  simp [twoPairSharpnessTopLeftInv, Matrix.mul_apply, Fin.sum_univ_two]

/-- Over any commutative ring $R$, the second sharpness block determinant equals $C_{0,0} - 1$. -/
theorem det_fromBlocks_twoPairSharpness_one {R : Type*} [CommRing R]
    (C : Matrix (Fin 2) (Fin 2) R) :
    (fromBlocks (twoPairSharpnessTopLeft R) (twoPairSharpnessTopRight R) C 1).det = C 0 0 - 1 := by
  let : Invertible (twoPairSharpnessTopLeft R) := twoPairSharpnessTopLeft_invertible R
  have hinv : ⅟(twoPairSharpnessTopLeft R) = twoPairSharpnessTopLeftInv R := rfl
  rw [det_fromBlocks₁₁, det_twoPairSharpnessTopLeft, hinv, det_fin_two]
  simp [twoPairSharpnessTopLeftInv, Matrix.mul_apply, Fin.sum_univ_two]

/-- Over any finite field $F$ of order $2$, no $2 \times 2$ matrix $C$ simultaneously makes both
sharpness block matrices $\begin{pmatrix} A & B \\ C & D_1 \end{pmatrix}$ and
$\begin{pmatrix} A & B \\ C & I_2 \end{pmatrix}$ nonsingular. -/
theorem not_exists_det_fromBlocks_ne_zero_twoPairSharpness_of_card_two {F : Type*} [Field F]
    [Fintype F] (hF : Fintype.card F = 2) :
    ¬ ∃ C : Matrix (Fin 2) (Fin 2) F,
      (fromBlocks (twoPairSharpnessTopLeft F) (twoPairSharpnessTopRight F)
        C (twoPairSharpnessBotRight F)).det ≠ 0 ∧
      (fromBlocks (twoPairSharpnessTopLeft F) (twoPairSharpnessTopRight F) C 1).det ≠ 0 := by
  classical
  rintro ⟨C, h1, h2⟩
  rw [det_fromBlocks_twoPairSharpness_botRight] at h1
  rw [det_fromBlocks_twoPairSharpness_one] at h2
  have huniv : ({(0 : F), 1} : Finset F) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair zero_ne_one, hF])
  rcases Finset.mem_insert.mp (show C 0 0 ∈ ({(0 : F), 1} : Finset F) by
    rw [huniv]; exact Finset.mem_univ _) with h0 | h1'
  · exact h1 h0
  · rw [Finset.mem_singleton.mp h1', sub_self] at h2; exact h2 rfl

/-- Specialization of `Matrix.not_exists_det_fromBlocks_ne_zero_twoPairSharpness_of_card_two` to
$\mathbb{Z}/2\mathbb{Z}$. -/
theorem not_exists_det_fromBlocks_ne_zero_twoPairSharpness_zmod_two :
    ¬ ∃ C : Matrix (Fin 2) (Fin 2) (ZMod 2),
      (fromBlocks (twoPairSharpnessTopLeft (ZMod 2)) (twoPairSharpnessTopRight (ZMod 2))
        C (twoPairSharpnessBotRight (ZMod 2))).det ≠ 0 ∧
      (fromBlocks (twoPairSharpnessTopLeft (ZMod 2)) (twoPairSharpnessTopRight (ZMod 2))
        C 1).det ≠ 0 :=
  not_exists_det_fromBlocks_ne_zero_twoPairSharpness_of_card_two (ZMod.card 2)

/-- Concrete `[Nontrivial]` sharpness witness over $\mathbb{Z}/2\mathbb{Z}$ for
`Matrix.exists_det_ne_zero_fromBlocks_and_fromBlocks`: when $|F| = 2$ and $\det A \ne 0$, the
hypothesis $\det B_1 \ne 0 \lor \det B_2 \ne 0$ cannot be dropped. -/
theorem exists_not_exists_det_fromBlocks_ne_zero_zmod_two :
    Nontrivial (ZMod 2) ∧
      ∃ A B₁ B₂ D₁ D₂ : Matrix (Fin 2) (Fin 2) (ZMod 2),
        (fromCols A B₁).rank = 2 ∧ (fromCols A B₂).rank = 2 ∧
        (fromRows B₁ D₁).rank = 2 ∧ (fromRows B₂ D₂).rank = 2 ∧
        A.det ≠ 0 ∧ B₁.det = 0 ∧ B₂.det = 0 ∧
        ¬ ∃ C : Matrix (Fin 2) (Fin 2) (ZMod 2),
          (fromBlocks A B₁ C D₁).det ≠ 0 ∧ (fromBlocks A B₂ C D₂).det ≠ 0 :=
  ⟨inferInstance, twoPairSharpnessTopLeft (ZMod 2), twoPairSharpnessTopRight (ZMod 2),
    twoPairSharpnessTopRight (ZMod 2), twoPairSharpnessBotRight (ZMod 2), 1,
    rank_fromCols_twoPairSharpness (ZMod 2), rank_fromCols_twoPairSharpness (ZMod 2),
    rank_fromRows_twoPairSharpness_botRight (ZMod 2), rank_fromRows_twoPairSharpness_one (ZMod 2),
    by rw [det_twoPairSharpnessTopLeft]; exact neg_ne_zero.mpr one_ne_zero,
    det_twoPairSharpnessTopRight (ZMod 2), det_twoPairSharpnessTopRight (ZMod 2),
    not_exists_det_fromBlocks_ne_zero_twoPairSharpness_zmod_two⟩

end TwoPairSharpness

end Matrix
