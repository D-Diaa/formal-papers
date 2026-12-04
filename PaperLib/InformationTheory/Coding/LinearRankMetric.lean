/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.Gabidulin

/-!
# Linear Rank-Metric Codes: Transposition Equivariance, Ravagnani's Lemma, and MRD Duality

This module extends `PaperLib.InformationTheory.Coding.Gabidulin` (`RankMetric.minRankDist`,
`RankMetric.IsMRD`, `RankMetric.delsarteDual`, `RankMetric.finrank_le_singleton_bound`) with
structural duality and column-subcode theory for linear rank-metric codes
$C \le M_{\alpha \times \beta}(F)$ over an arbitrary field $F$. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Matrix transposition equivariance (`RankMetric.transposeLinearEquiv`,
   `RankMetric.delsarteDual_map_transpose`, `RankMetric.minRankDist_map_transpose`,
   `RankMetric.isMRD_map_transpose_iff`)**: transposition as an $F$-linear equivalence commutes
   with Delsarte duality and preserves minimum rank distance and the MRD property.
2. **Column spaces, column-ambient subcodes, and Ravagnani's Lemma (`RankMetric.colSpace`,
   `RankMetric.colAmbient`, `RankMetric.colSubcode`,
   `RankMetric.finrank_colSubcode_euclideanDual`)**: the column-ambient submodule
   `{M | ∀ j, M.col j ∈ V}`, its linear equivalence with `β → V`, its dimension `|β| * dim V`,
   Delsarte duality `delsarteDual (colAmbient β V) = colAmbient β V^\perp`, and Ravagnani's
   dimension identity relating `colSubcode C V^\perp` and `colSubcode (delsarteDual C) V`.
3. **MRD duality and concrete witnesses (`RankMetric.IsMRD.minRankDist_delsarteDual`,
   `RankMetric.IsMRD.delsarteDual`, `RankMetric.isMRD_iff_isMRD_delsarteDual`)**: duality of
   proper nonzero MRD codes, together with concrete positive and negative witnesses.

## Main definitions

* `RankMetric.transposeLinearEquiv`: matrix transposition as an `F`-linear equivalence
  `Matrix α β F ≃ₗ[F] Matrix β α F`.
* `RankMetric.colSpace`: the column space of `M : Matrix α β F` as a submodule of `α → F`.
* `RankMetric.colAmbient`, `RankMetric.colAmbientEquiv`: the column-ambient submodule of
  matrices whose columns lie in `V` and its linear equivalence with `β → V`.
* `RankMetric.colSubcode`: the column subcode `C ⊓ colAmbient β V`.

## Main results

* `RankMetric.delsarteDual_map_transpose`, `RankMetric.minRankDist_map_transpose`,
  `RankMetric.isMRD_map_transpose_iff`: transposition equivariance for Delsarte duality, minimum
  rank distance, and MRD codes.
* `RankMetric.finrank_colAmbient`, `RankMetric.delsarteDual_colAmbient`,
  `RankMetric.colSubcode_eq_bot_of_finrank_lt_minRankDist`,
  `RankMetric.finrank_colSubcode_euclideanDual`: column-ambient dimension, duality, and
  Ravagnani's lemma.
* `RankMetric.IsMRD.minRankDist_delsarteDual`, `RankMetric.IsMRD.delsarteDual`,
  `RankMetric.isMRD_iff_isMRD_delsarteDual`: MRD duality.
* `RankMetric.minRankDist_top`, `RankMetric.isMRD_top`,
  `RankMetric.exists_proper_isMRD_fin_two_of_no_root`,
  `RankMetric.exists_proper_isMRD_fin_two_of_linearOrder`,
  `RankMetric.exists_ne_bot_and_ne_top_and_not_isMRD_fin_two`: concrete MRD and non-MRD witnesses.

## References

* Philippe Delsarte, *Bilinear forms over a finite field, with applications to coding theory*,
  Journal of Combinatorial Theory, Series A 25 (1978), 226–241,
  DOI `10.1016/0097-3165(78)90015-8`.
* Ernst M. Gabidulin, *Theory of codes with maximum rank distance*, Problems of Information
  Transmission 21 (1985), 1–12.
* Alberto Ravagnani, *Rank-metric codes and their duality theory*, Designs, Codes and
  Cryptography 80 (2016), 197–216, DOI `10.1007/s10623-015-0077-3`, Lemma 28.
* W. Cary Huffman and Vera Pless, *Fundamentals of Error-Correcting Codes*, Cambridge
  University Press, 2003, ISBN `978-0-521-78280-7`, Zbl `1099.94030`.

## Tags

coding theory, rank-metric code, MRD code, Delsarte duality, Ravagnani lemma
-/

public section

open scoped Matrix

namespace RankMetric

/-! ### Matrix transposition equivariance -/

section TransposeEquiv

/-- Matrix transposition as an `F`-linear equivalence `Matrix α β F ≃ₗ[F] Matrix β α F`. -/
@[expose] def transposeLinearEquiv (F α β : Type*) [Semiring F] :
    Matrix α β F ≃ₗ[F] Matrix β α F :=
  Matrix.transposeLinearEquiv α β F F

/-- Definitional unfolding of `RankMetric.transposeLinearEquiv`. -/
lemma transposeLinearEquiv_def (F α β : Type*) [Semiring F] :
    transposeLinearEquiv F α β = Matrix.transposeLinearEquiv α β F F := rfl

@[simp, grind =]
lemma transposeLinearEquiv_apply {F α β : Type*} [Semiring F] (M : Matrix α β F) :
    transposeLinearEquiv F α β M = Mᵀ := rfl

@[simp]
lemma transposeLinearEquiv_symm {F α β : Type*} [Semiring F] :
    (transposeLinearEquiv F α β).symm = transposeLinearEquiv F β α := rfl

/-- Inverse application of `RankMetric.transposeLinearEquiv` is matrix transposition. -/
lemma transposeLinearEquiv_symm_apply {F α β : Type*} [Semiring F] (M : Matrix β α F) :
    (transposeLinearEquiv F α β).symm M = Mᵀ := rfl

/-- Delsarte duality commutes with matrix transposition. -/
@[simp]
lemma delsarteDual_map_transpose {F α β : Type*} [Field F] [Fintype α] [Fintype β]
    (C : Submodule F (Matrix α β F)) :
    delsarteDual (C.map (transposeLinearEquiv F α β).toLinearMap) =
      (delsarteDual C).map (transposeLinearEquiv F α β).toLinearMap := by
  ext M
  rw [mem_delsarteDual_iff, Submodule.mem_map_equiv]
  simp only [transposeLinearEquiv_symm, transposeLinearEquiv_apply, mem_delsarteDual_iff,
    traceInner_def]
  constructor
  · intro h N hN
    have h1 : (Nᵀ * Mᵀ).trace = 0 := h Nᵀ ⟨N, hN, rfl⟩
    rw [Matrix.transpose_transpose, ← Matrix.trace_transpose (N * M), Matrix.transpose_mul,
      Matrix.trace_mul_comm]
    exact h1
  · rintro h _ ⟨N, hN, rfl⟩
    have hN0 : (N * Mᵀᵀ).trace = 0 := h N hN
    rw [Matrix.transpose_transpose] at hN0
    change (Nᵀ * Mᵀ).trace = 0
    rwa [← Matrix.trace_transpose (N * M), Matrix.transpose_mul, Matrix.trace_mul_comm] at hN0

/-- Minimum rank distance of a linear matrix code vanishes iff the code is `⊥`. -/
@[simp]
lemma minRankDist_submodule_eq_zero_iff {F α β : Type*} [Field F] [Fintype β]
    {C : Submodule F (Matrix α β F)} :
    minRankDist (C : Set (Matrix α β F)) = 0 ↔ C = ⊥ :=
  ⟨fun h ↦ by_contra fun hC ↦ by have hp := minRankDist_pos_of_ne_bot hC; omega,
    fun h ↦ h ▸ minRankDist_bot⟩

/-- Transposition preserves minimum rank distance of linear matrix codes. -/
lemma minRankDist_map_transpose {F α β : Type*} [Field F] [Fintype α] [Fintype β]
    (C : Submodule F (Matrix α β F)) :
    minRankDist ((C.map (transposeLinearEquiv F α β).toLinearMap : Submodule F (Matrix β α F)) :
        Set (Matrix β α F)) = minRankDist (C : Set (Matrix α β F)) := by
  rw [minRankDist_submodule_eq_sInf_rank, minRankDist_submodule_eq_sInf_rank]
  congr 1; ext k; constructor
  · rintro ⟨M, hM, hM0, rfl⟩
    obtain ⟨N, hNC, rfl⟩ := Submodule.mem_map.mp hM
    exact ⟨N, hNC, fun hN0 ↦ hM0 (by simp only [LinearEquiv.coe_coe, transposeLinearEquiv_apply,
      hN0, Matrix.transpose_zero]), by
      simp only [LinearEquiv.coe_coe, transposeLinearEquiv_apply, Matrix.rank_transpose]⟩
  · rintro ⟨N, hNC, hN0, rfl⟩
    refine ⟨Nᵀ, Submodule.mem_map.mpr ⟨N, hNC, rfl⟩, ?_, Matrix.rank_transpose N⟩
    intro hT0
    exact hN0 (Matrix.transpose_eq_zero.mp hT0)

end TransposeEquiv

/-! ### Column spaces, column-ambient subcodes, and Ravagnani's Lemma -/

section ColumnSpace

/-- The column space of `M : Matrix α β F` as a submodule of `α → F`. -/
@[expose] def colSpace {F α β : Type*} [Semiring F] (M : Matrix α β F) : Submodule F (α → F) :=
  Submodule.span F (Set.range M.col)

/-- Definitional unfolding of `RankMetric.colSpace`. -/
lemma colSpace_def {F α β : Type*} [Semiring F] (M : Matrix α β F) :
    colSpace M = Submodule.span F (Set.range M.col) := rfl

@[simp]
lemma finrank_colSpace {F α β : Type*} [CommSemiring F] [Fintype β] (M : Matrix α β F) :
    Module.finrank F (colSpace M) = M.rank := by
  rw [colSpace_def, ← Matrix.rank_eq_finrank_span_cols]

/-- The column space of `M` is contained in `V` iff every column of `M` lies in `V`. -/
lemma colSpace_le_iff {F α β : Type*} [Semiring F] {M : Matrix α β F}
    {V : Submodule F (α → F)} : colSpace M ≤ V ↔ ∀ j, M.col j ∈ V := by
  rw [colSpace_def, Submodule.span_le, Set.range_subset_iff]; rfl

/-- The column space of `Mᵀ` is the row space of `M`. -/
lemma colSpace_transpose {F α β : Type*} [Semiring F] (M : Matrix α β F) :
    colSpace Mᵀ = Submodule.span F (Set.range M.row) := by
  rw [colSpace_def, Matrix.col_transpose]

end ColumnSpace

section ColumnAmbient

/-- The *column-ambient submodule* `colAmbient β V ≤ Matrix α β F` of matrices whose columns lie
in `V : Submodule F (α → F)`. -/
@[expose] def colAmbient (β : Type*) {F α : Type*} [CommSemiring F] (V : Submodule F (α → F)) :
    Submodule F (Matrix α β F) where
  carrier := { M | ∀ j, M.col j ∈ V }
  zero_mem' _ := V.zero_mem
  add_mem' {_ _} hM hN j := V.add_mem (hM j) (hN j)
  smul_mem' c {_} hM j := V.smul_mem c (hM j)

/-- Definitional carrier of `RankMetric.colAmbient`. -/
lemma colAmbient_def (β : Type*) {F α : Type*} [CommSemiring F] (V : Submodule F (α → F)) :
    (colAmbient β V : Set (Matrix α β F)) = { M | ∀ j, M.col j ∈ V } := rfl

/-- A matrix lies in `colAmbient β V` iff every column lies in `V`. -/
lemma mem_colAmbient {β F α : Type*} [CommSemiring F] {V : Submodule F (α → F)}
    {M : Matrix α β F} : M ∈ colAmbient β V ↔ ∀ j, M.col j ∈ V := Iff.rfl

/-- Membership in `colAmbient β V` is equivalent to `colSpace M ≤ V`. -/
lemma mem_colAmbient_iff_colSpace_le {β F α : Type*} [CommSemiring F] {V : Submodule F (α → F)}
    {M : Matrix α β F} : M ∈ colAmbient β V ↔ colSpace M ≤ V := colSpace_le_iff.symm

/-- Inclusion of column subspaces induces inclusion of column-ambient submodules. -/
lemma colAmbient_mono (β : Type*) {F α : Type*} [CommSemiring F] :
    Monotone (colAmbient (F := F) (α := α) β) := fun _ _ h _ hM j ↦ h (hM j)

@[simp]
lemma colAmbient_bot (β : Type*) {F α : Type*} [CommSemiring F] :
    colAmbient β (⊥ : Submodule F (α → F)) = ⊥ := by
  ext M; simp only [mem_colAmbient, Submodule.mem_bot]
  exact ⟨fun h ↦ by ext i j; exact congrFun (h j) i, by rintro rfl j; ext i; rfl⟩

@[simp]
lemma colAmbient_top (β : Type*) {F α : Type*} [CommSemiring F] :
    colAmbient β (⊤ : Submodule F (α → F)) = ⊤ := by ext; simp [mem_colAmbient]

/-- Linear equivalence identifying `colAmbient β V` with `β → V`. -/
@[expose] def colAmbientEquiv (β : Type*) {F α : Type*} [CommSemiring F]
    (V : Submodule F (α → F)) : colAmbient β V ≃ₗ[F] (β → V) where
  toFun M j := ⟨(M : Matrix α β F).col j, M.2 j⟩
  invFun f := ⟨Matrix.of fun i j ↦ (f j : α → F) i, fun j ↦ (f j).2⟩
  left_inv _ := Subtype.ext (by ext i j; rfl)
  right_inv _ := funext fun _ ↦ Subtype.ext rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
lemma colAmbientEquiv_apply {β F α : Type*} [CommSemiring F] {V : Submodule F (α → F)}
    (M : colAmbient β V) (j : β) :
    (colAmbientEquiv β V M j : α → F) = (M : Matrix α β F).col j := rfl

@[simp, grind =]
lemma colAmbientEquiv_symm_apply {β F α : Type*} [CommSemiring F] {V : Submodule F (α → F)}
    (f : β → V) (i : α) (j : β) :
    ((colAmbientEquiv β V).symm f : Matrix α β F) i j = (f j : α → F) i := rfl

/-- Dimension of a column-ambient submodule: `finrank F (colAmbient β V) = |β| * finrank F V`. -/
lemma finrank_colAmbient {β F α : Type*} [Field F] [Fintype β] [Finite α]
    (V : Submodule F (α → F)) :
    Module.finrank F (colAmbient β V) = Fintype.card β * Module.finrank F V := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [(colAmbientEquiv β V).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]

private lemma traceInner_eq_sum_col_dotProduct {F α β : Type*} [CommSemiring F]
    [Fintype α] [Fintype β] (M N : Matrix α β F) :
    traceInner N M = ∑ j : β, N.col j ⬝ᵥ M.col j := by
  rw [traceInner_eq_sum]
  simp only [dotProduct, Matrix.col_apply]
  exact Finset.sum_comm

/-- The Delsarte dual of `colAmbient β V` is `colAmbient β V^\perp`. -/
theorem delsarteDual_colAmbient {F α β : Type*} [Field F] [Fintype α] [Fintype β]
    (V : Submodule F (α → F)) :
    delsarteDual (colAmbient β V) = colAmbient β (Submodule.euclideanDual V) := by
  classical
  ext M
  rw [mem_delsarteDual_iff, mem_colAmbient]
  constructor
  · intro h j
    rw [Submodule.mem_euclideanDual]
    intro v hv
    let N : Matrix α β F := Matrix.of fun i k ↦ if k = j then v i else 0
    have hjcol : N.col j = v := by ext i; simp [N]
    have hcol_ne {k : β} (hk : k ≠ j) : N.col k = 0 := by ext i; simp [N, hk]
    have hN : N ∈ colAmbient β V := fun k ↦ by
      by_cases hk : k = j
      · subst hk; exact hjcol ▸ hv
      · rw [hcol_ne hk]; exact V.zero_mem
    have h0 := h N hN
    rw [traceInner_eq_sum_col_dotProduct, Finset.sum_eq_single j
      (fun k _ hkj ↦ by simp only [hcol_ne hkj, zero_dotProduct])
      (fun hmem ↦ (hmem (Finset.mem_univ j)).elim), hjcol] at h0
    exact h0
  · intro h N hN
    rw [traceInner_eq_sum_col_dotProduct]
    exact Finset.sum_eq_zero fun j _ ↦
      Submodule.mem_euclideanDual.mp (h j) (N.col j) (hN j)

end ColumnAmbient

section ColumnSubcode

variable {F α β : Type*}

/-- The *column subcode* `colSubcode C V := C ⊓ colAmbient β V` of matrices in `C` with columns
in `V`. -/
@[expose] def colSubcode [CommSemiring F] (C : Submodule F (Matrix α β F))
    (V : Submodule F (α → F)) :
    Submodule F (Matrix α β F) := C ⊓ colAmbient β V

/-- Definitional unfolding of `RankMetric.colSubcode`. -/
lemma colSubcode_def [CommSemiring F] (C : Submodule F (Matrix α β F))
    (V : Submodule F (α → F)) : colSubcode C V = C ⊓ colAmbient β V := rfl

/-- A matrix lies in `colSubcode C V` iff it lies in `C` and every column lies in `V`. -/
lemma mem_colSubcode [CommSemiring F] {C : Submodule F (Matrix α β F)}
    {V : Submodule F (α → F)} {M : Matrix α β F} :
    M ∈ colSubcode C V ↔ M ∈ C ∧ ∀ j, M.col j ∈ V := Iff.rfl

/-- Membership in `colSubcode C V` in terms of `colSpace M ≤ V`. -/
lemma mem_colSubcode_iff_colSpace_le [CommSemiring F] {C : Submodule F (Matrix α β F)}
    {V : Submodule F (α → F)} {M : Matrix α β F} :
    M ∈ colSubcode C V ↔ M ∈ C ∧ colSpace M ≤ V := by rw [mem_colSubcode, colSpace_le_iff]

/-- The column subcode `colSubcode C V` is contained in `C`. -/
lemma colSubcode_le_left [CommSemiring F] (C : Submodule F (Matrix α β F))
    (V : Submodule F (α → F)) : colSubcode C V ≤ C := inf_le_left

/-- The column subcode `colSubcode C V` is contained in `colAmbient β V`. -/
lemma colSubcode_le_colAmbient [CommSemiring F] (C : Submodule F (Matrix α β F))
    (V : Submodule F (α → F)) : colSubcode C V ≤ colAmbient β V := inf_le_right

@[simp]
lemma colSubcode_bot_left [CommSemiring F] (V : Submodule F (α → F)) :
    colSubcode (⊥ : Submodule F (Matrix α β F)) V = ⊥ := by
  simp only [colSubcode_def, bot_inf_eq]

@[simp]
lemma colSubcode_top_right [CommSemiring F] (C : Submodule F (Matrix α β F)) :
    colSubcode C (⊤ : Submodule F (α → F)) = C := by
  simp only [colSubcode_def, colAmbient_top, inf_top_eq]

/-- If `dim V < minRankDist C`, then every matrix in `colSubcode C V` vanishes. -/
lemma colSubcode_eq_bot_of_finrank_lt_minRankDist [Field F] [Finite α] [Fintype β]
    {C : Submodule F (Matrix α β F)} {V : Submodule F (α → F)}
    (hV : Module.finrank F V < minRankDist (C : Set (Matrix α β F))) :
    colSubcode C V = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro M hM
  by_contra hM0
  have hM_le : M.rank ≤ Module.finrank F V := by
    rw [← finrank_colSpace]
    exact Submodule.finrank_mono (mem_colSubcode_iff_colSpace_le.mp hM).2
  have hM_ge := minRankDist_le_rank_of_mem (mem_colSubcode.mp hM).1 hM0
  omega

/-- **Ravagnani's Lemma** (addition form):
`dim (colSubcode C V^\perp) + |β| * dim V = dim C + dim (colSubcode (delsarteDual C) V)`. -/
theorem finrank_colSubcode_euclideanDual [Field F] [Fintype α] [Fintype β]
    (C : Submodule F (Matrix α β F)) (V : Submodule F (α → F)) :
    Module.finrank F (colSubcode C (Submodule.euclideanDual V)) +
        Fintype.card β * Module.finrank F V =
      Module.finrank F C + Module.finrank F (colSubcode (delsarteDual C) V) := by
  let W := colAmbient β V
  have hWdual : delsarteDual W = colAmbient β (Submodule.euclideanDual V) :=
    delsarteDual_colAmbient V
  have h1 := finrank_add_finrank_delsarteDual (C ⊔ delsarteDual W)
  rw [delsarteDual_sup, delsarteDual_delsarteDual] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq C (delsarteDual W)
  have h3 := finrank_add_finrank_delsarteDual W
  have hW : Module.finrank F W = Fintype.card β * Module.finrank F V := finrank_colAmbient V
  have hC1 : colSubcode C (Submodule.euclideanDual V) = C ⊓ delsarteDual W := by
    rw [colSubcode_def, hWdual]
  have hC2 : colSubcode (delsarteDual C) V = delsarteDual C ⊓ W := rfl
  rw [hC1, hC2, ← hW]
  omega

/-- **Ravagnani's Lemma** (difference form in `ℕ`, unconditional without truncation):
`dim (colSubcode C V^\perp) = dim C + dim (colSubcode (delsarteDual C) V) - |β| * dim V`. -/
theorem finrank_colSubcode_euclideanDual_eq_sub [Field F] [Fintype α] [Fintype β]
    (C : Submodule F (Matrix α β F)) (V : Submodule F (α → F)) :
    Module.finrank F (colSubcode C (Submodule.euclideanDual V)) =
      Module.finrank F C + Module.finrank F (colSubcode (delsarteDual C) V) -
        Fintype.card β * Module.finrank F V := by
  have h := finrank_colSubcode_euclideanDual C V; omega

/-- **Ravagnani's Lemma** (dual difference form):
`dim C - dim (colSubcode C V^\perp) = |β| * dim V - dim (colSubcode (delsarteDual C) V)`. -/
theorem finrank_sub_finrank_colSubcode_euclideanDual [Field F] [Fintype α] [Fintype β]
    (C : Submodule F (Matrix α β F)) (V : Submodule F (α → F)) :
    Module.finrank F C - Module.finrank F (colSubcode C (Submodule.euclideanDual V)) =
      Fintype.card β * Module.finrank F V - Module.finrank F (colSubcode (delsarteDual C) V) := by
  have h := finrank_colSubcode_euclideanDual C V
  have hle1 : Module.finrank F (colSubcode C (Submodule.euclideanDual V)) ≤ Module.finrank F C :=
    Submodule.finrank_mono (colSubcode_le_left _ _)
  omega

/-- Symmetric form of Ravagnani's Lemma with `V` and `V^\perp` swapped. -/
theorem finrank_colSubcode_add_card_mul_finrank_euclideanDual [Field F] [Fintype α] [Fintype β]
    (C : Submodule F (Matrix α β F)) (V : Submodule F (α → F)) :
    Module.finrank F (colSubcode C V) +
        Fintype.card β * Module.finrank F (Submodule.euclideanDual V) =
      Module.finrank F C +
        Module.finrank F (colSubcode (delsarteDual C) (Submodule.euclideanDual V)) := by
  have h := finrank_colSubcode_euclideanDual C (Submodule.euclideanDual V)
  rw [Submodule.euclideanDual_euclideanDual] at h
  exact h

end ColumnSubcode

/-! ### MRD duality and concrete witnesses -/

section MRDDuality

variable {F α β : Type*} [Field F] [Fintype α] [Fintype β]

/-- Equivalence for `IsMRD C` when `C ≠ ⊥`. -/
lemma isMRD_iff_of_ne_bot {C : Submodule F (Matrix α β F)} (hC : C ≠ ⊥) :
    IsMRD C ↔ Module.finrank F C =
      max (Fintype.card α) (Fintype.card β) *
        (min (Fintype.card α) (Fintype.card β) - minRankDist (C : Set (Matrix α β F)) + 1) :=
  and_iff_right hC

/-- The zero code is not MRD. -/
lemma not_isMRD_bot : ¬ IsMRD (⊥ : Submodule F (Matrix α β F)) := fun h ↦ h.1 rfl

/-- Transposition preserves the `IsMRD` property. -/
lemma isMRD_map_transpose_iff (C : Submodule F (Matrix α β F)) :
    IsMRD (C.map (transposeLinearEquiv F α β).toLinearMap) ↔ IsMRD C := by
  let e := transposeLinearEquiv F α β
  have hbot : C.map e.toLinearMap ≠ ⊥ ↔ C ≠ ⊥ := not_congr (Submodule.map_eq_bot_iff)
  rw [isMRD_iff, isMRD_iff, hbot, e.finrank_map_eq, minRankDist_map_transpose,
    max_comm (Fintype.card β) (Fintype.card α), min_comm (Fintype.card β) (Fintype.card α)]

/-- If `C` is MRD, then its transposed image `C.map (transposeLinearEquiv F α β).toLinearMap` is
MRD. -/
lemma IsMRD.map_transpose {C : Submodule F (Matrix α β F)} (h : IsMRD C) :
    IsMRD (C.map (transposeLinearEquiv F α β).toLinearMap) :=
  (isMRD_map_transpose_iff C).mpr h

private lemma exists_le_finrank_eq {E : Type*} [AddCommGroup E] [Module F E]
    [Module.Finite F E] (W : Submodule F E) {k : ℕ}
    (hW : Module.finrank F W ≤ k) (hk : k ≤ Module.finrank F E) :
    ∃ V : Submodule F E, W ≤ V ∧ Module.finrank F V = k := by
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W W'
  rw [hW'.sup_eq_top, hW'.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hsum
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (show k - Module.finrank F W ≤
    Module.finrank F W' by omega)
  let U : Submodule F E := (Submodule.span F (Set.range f)).map W'.subtype
  have hWU : W ⊓ U = ⊥ :=
    eq_bot_iff.mpr (le_trans (inf_le_inf_left W (by rintro _ ⟨x, _, rfl⟩; exact x.2))
      hW'.inf_eq_bot.le)
  have hUfin : Module.finrank F U = k - Module.finrank F W := by
    dsimp only [U]
    rw [Submodule.finrank_map_subtype_eq, finrank_span_eq_card hf, Fintype.card_fin]
  refine ⟨W ⊔ U, le_sup_left, ?_⟩
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq W U
  rw [hWU, finrank_bot, add_zero, hUfin] at hgrass; omega

private lemma delsarteDual_ne_bot_of_ne_top {C : Submodule F (Matrix α β F)} (htop : C ≠ ⊤) :
    delsarteDual C ≠ ⊥ := fun h ↦
  htop (by simpa only [delsarteDual_delsarteDual, delsarteDual_bot] using congrArg delsarteDual h)

private lemma two_le_minRankDist_of_isMRD_of_ne_top {C : Submodule F (Matrix α β F)}
    (hC : IsMRD C) (htop : C ≠ ⊤) : 2 ≤ minRankDist (C : Set (Matrix α β F)) := by
  have hd_le := minRankDist_le_min_card hC.ne_bot
  have hd_pos := minRankDist_pos_of_ne_bot hC.ne_bot
  have hfin_lt : Module.finrank F C < Fintype.card α * Fintype.card β := by
    have h := Submodule.finrank_strictMono (lt_top_iff_ne_top.mpr htop)
    dsimp only at h
    rwa [finrank_top, Module.finrank_matrix, Module.finrank_self, mul_one] at h
  rw [← max_mul_min (Fintype.card α) (Fintype.card β), hC.finrank_eq] at hfin_lt
  have hmin_lt : min (Fintype.card α) (Fintype.card β) - minRankDist (C : Set (Matrix α β F)) + 1 <
      min (Fintype.card α) (Fintype.card β) :=
    lt_of_not_ge fun hge ↦ hfin_lt.not_ge (Nat.mul_le_mul_left _ hge)
  omega

private lemma minRankDist_delsarteDual_of_isMRD_of_card_le {C : Submodule F (Matrix α β F)}
    (hC : IsMRD C) (htop : C ≠ ⊤) (hle : Fintype.card α ≤ Fintype.card β) :
    minRankDist (delsarteDual C : Set (Matrix α β F)) =
      Fintype.card α - minRankDist (C : Set (Matrix α β F)) + 2 := by
  have hdual_ne := delsarteDual_ne_bot_of_ne_top htop
  have hd2 := two_le_minRankDist_of_isMRD_of_ne_top hC htop
  have hd_le : minRankDist (C : Set (Matrix α β F)) ≤ Fintype.card α :=
    (minRankDist_le_min_card hC.ne_bot).trans (by rw [min_eq_left hle])
  have hC_fin : Module.finrank F C =
      Fintype.card β * (Fintype.card α - minRankDist (C : Set (Matrix α β F)) + 1) := by
    simpa only [max_eq_right hle, min_eq_left hle] using hC.finrank_eq
  have hdual_fin : Module.finrank F (delsarteDual C) =
      Fintype.card β * (minRankDist (C : Set (Matrix α β F)) - 1) := by
    have hsum := finrank_add_finrank_delsarteDual C
    rw [hC_fin] at hsum
    have hmul : Fintype.card β * (Fintype.card α - minRankDist (C : Set (Matrix α β F)) + 1) +
        Fintype.card β * (minRankDist (C : Set (Matrix α β F)) - 1) =
        Fintype.card α * Fintype.card β := by
      rw [← mul_add, show Fintype.card α - minRankDist (C : Set (Matrix α β F)) + 1 +
        (minRankDist (C : Set (Matrix α β F)) - 1) = Fintype.card α by omega, mul_comm]
    omega
  -- Step: Singleton bound on `delsarteDual C` gives the upper bound.
  have hub : minRankDist (delsarteDual C : Set (Matrix α β F)) ≤
      Fintype.card α - minRankDist (C : Set (Matrix α β F)) + 2 := by
    have hsb := finrank_le_singleton_bound hdual_ne
    have hd'_le : minRankDist (delsarteDual C : Set (Matrix α β F)) ≤ Fintype.card α :=
      (minRankDist_le_min_card hdual_ne).trans (by rw [min_eq_left hle])
    rw [max_eq_right hle, min_eq_left hle, hdual_fin] at hsb
    have hdiv := Nat.le_of_mul_le_mul_left hsb (by omega : 0 < Fintype.card β)
    omega
  -- Step: Enlarge `colSpace M` to dimension `|α| - d + 1` and apply Ravagnani's Lemma.
  have hlb : Fintype.card α - minRankDist (C : Set (Matrix α β F)) + 2 ≤
      minRankDist (delsarteDual C : Set (Matrix α β F)) := by
    rw [le_minRankDist_iff_forall_ne_zero hdual_ne]
    intro M hM hM0; by_contra hlt
    have hW_le : Module.finrank F (colSpace M) ≤
        Fintype.card α - minRankDist (C : Set (Matrix α β F)) + 1 := by
      rw [finrank_colSpace]; omega
    have hk_le : Fintype.card α - minRankDist (C : Set (Matrix α β F)) + 1 ≤
        Module.finrank F (α → F) := by
      rw [Module.finrank_fintype_fun_eq_card]; omega
    obtain ⟨V, hWV, hVfin⟩ := exists_le_finrank_eq (colSpace M) hW_le hk_le
    have hVdual_fin : Module.finrank F (Submodule.euclideanDual V) =
        minRankDist (C : Set (Matrix α β F)) - 1 := by
      have h := Submodule.finrank_add_finrank_euclideanDual V; rw [hVfin] at h; omega
    have hsub_bot : colSubcode C (Submodule.euclideanDual V) = ⊥ :=
      colSubcode_eq_bot_of_finrank_lt_minRankDist (by rw [hVdual_fin]; omega)
    have hrav := finrank_colSubcode_euclideanDual C V
    rw [hsub_bot, finrank_bot, zero_add, hVfin, hC_fin] at hrav
    have hdual_sub_bot : colSubcode (delsarteDual C) V = ⊥ :=
      Submodule.finrank_eq_zero.mp (by omega)
    have hMmem : M ∈ colSubcode (delsarteDual C) V := mem_colSubcode_iff_colSpace_le.mpr ⟨hM, hWV⟩
    rw [hdual_sub_bot, Submodule.mem_bot] at hMmem; exact hM0 hMmem
  exact le_antisymm hub hlb

/-- **MRD dual distance formula**: if `C` is a proper nonzero MRD code (`C ≠ ⊤`), then
`minRankDist (delsarteDual C) = min |α| |β| - minRankDist C + 2`. -/
theorem IsMRD.minRankDist_delsarteDual {C : Submodule F (Matrix α β F)} (hC : IsMRD C)
    (htop : C ≠ ⊤) :
    minRankDist (RankMetric.delsarteDual C : Set (Matrix α β F)) =
      min (Fintype.card α) (Fintype.card β) - minRankDist (C : Set (Matrix α β F)) + 2 := by
  rcases le_total (Fintype.card α) (Fintype.card β) with hle | hle
  · rw [min_eq_left hle]; exact minRankDist_delsarteDual_of_isMRD_of_card_le hC htop hle
  · rw [min_eq_right hle]
    let e := transposeLinearEquiv F α β
    have hCT_top : C.map e.toLinearMap ≠ ⊤ := fun h ↦ htop (Submodule.map_eq_top_iff.mp h)
    have hres := minRankDist_delsarteDual_of_isMRD_of_card_le hC.map_transpose hCT_top hle
    rwa [delsarteDual_map_transpose, minRankDist_map_transpose, minRankDist_map_transpose] at hres

/-- **MRD duality**: the Delsarte dual of a proper nonzero MRD code (`C ≠ ⊤`) is again MRD. -/
theorem IsMRD.delsarteDual {C : Submodule F (Matrix α β F)} (hC : IsMRD C) (htop : C ≠ ⊤) :
    IsMRD (RankMetric.delsarteDual C) := by
  have hdual_ne := delsarteDual_ne_bot_of_ne_top htop
  have hd2 := two_le_minRankDist_of_isMRD_of_ne_top hC htop
  have hd_le := minRankDist_le_min_card hC.ne_bot
  have hsum := finrank_add_finrank_delsarteDual C
  rw [← max_mul_min (Fintype.card α) (Fintype.card β), hC.finrank_eq] at hsum
  have hadd : max (Fintype.card α) (Fintype.card β) *
        (min (Fintype.card α) (Fintype.card β) - minRankDist (C : Set (Matrix α β F)) + 1) +
      max (Fintype.card α) (Fintype.card β) * (minRankDist (C : Set (Matrix α β F)) - 1) =
      max (Fintype.card α) (Fintype.card β) * min (Fintype.card α) (Fintype.card β) := by
    rw [← mul_add, show min (Fintype.card α) (Fintype.card β) -
      minRankDist (C : Set (Matrix α β F)) + 1 + (minRankDist (C : Set (Matrix α β F)) - 1) =
      min (Fintype.card α) (Fintype.card β) by omega]
  have hdual_fin : Module.finrank F (RankMetric.delsarteDual C) =
      max (Fintype.card α) (Fintype.card β) * (minRankDist (C : Set (Matrix α β F)) - 1) := by
    omega
  rw [isMRD_iff_of_ne_bot hdual_ne, hdual_fin, hC.minRankDist_delsarteDual htop]
  congr 1; omega

/-- Equivalence form of MRD duality: for `C ≠ ⊥` and `C ≠ ⊤`, `C` is MRD iff `delsarteDual C` is
MRD. -/
theorem isMRD_iff_isMRD_delsarteDual {C : Submodule F (Matrix α β F)}
    (hbot : C ≠ ⊥) (htop : C ≠ ⊤) : IsMRD C ↔ IsMRD (delsarteDual C) := by
  refine ⟨fun h ↦ h.delsarteDual htop, fun hdual ↦ ?_⟩
  have hdual_top : delsarteDual C ≠ ⊤ := fun h ↦
    hbot (by simpa only [delsarteDual_delsarteDual, delsarteDual_top] using congrArg delsarteDual h)
  simpa only [delsarteDual_delsarteDual] using hdual.delsarteDual hdual_top

end MRDDuality

/-! ### Concrete MRD and non-MRD witnesses -/

section ConcreteWitnesses

/-- Over nonempty finite index types, the full ambient space `⊤` has minimum rank distance `1`. -/
theorem minRankDist_top {F α β : Type*} [Field F] [Fintype β] [Nonempty α] [Nonempty β] :
    minRankDist ((⊤ : Submodule F (Matrix α β F)) : Set (Matrix α β F)) = 1 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty α›; obtain ⟨j₀⟩ := ‹Nonempty β›
  let E : Matrix α β F := Matrix.single i₀ j₀ (1 : F)
  have hE0 : E ≠ 0 := fun h ↦ by
    have h0 : E i₀ j₀ = 0 := by rw [h]; rfl
    simp [E] at h0
  have htop_ne : (⊤ : Submodule F (Matrix α β F)) ≠ ⊥ := fun h ↦ hE0 (by
    have hmem : E ∈ (⊥ : Submodule F (Matrix α β F)) := h ▸ Submodule.mem_top
    rwa [Submodule.mem_bot] at hmem)
  have hpos := minRankDist_pos_of_ne_bot htop_ne
  have hcol_sub : colSpace E ≤ Submodule.span F {Pi.single i₀ (1 : F)} := by
    rw [colSpace_le_iff]; intro j
    by_cases hj : j = j₀
    · subst hj
      rw [show E.col j = Pi.single i₀ (1 : F) by
        ext i; simp [E, Matrix.single, Pi.single_apply, eq_comm]]
      exact Submodule.subset_span (Set.mem_singleton _)
    · rw [show E.col j = 0 by ext i; simp [E, Matrix.single, Ne.symm hj]]
      exact Submodule.zero_mem _
  have hErk : E.rank ≤ 1 := by
    rw [← finrank_colSpace]
    exact (Submodule.finrank_mono hcol_sub).trans ((finrank_span_le_card _).trans (by simp))
  have hle : minRankDist ((⊤ : Submodule F (Matrix α β F)) : Set (Matrix α β F)) ≤ 1 :=
    (minRankDist_le_rank_of_mem Submodule.mem_top hE0).trans hErk
  omega

/-- Over nonempty finite index types, the full ambient space `⊤` is MRD. -/
theorem isMRD_top {F α β : Type*} [Field F] [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    IsMRD (⊤ : Submodule F (Matrix α β F)) := by
  have htop_ne : (⊤ : Submodule F (Matrix α β F)) ≠ ⊥ := fun h ↦ by
    have hr := congrArg (fun C : Submodule F (Matrix α β F) ↦
      minRankDist (C : Set (Matrix α β F))) h
    rw [minRankDist_top, minRankDist_bot] at hr
    exact one_ne_zero hr
  rw [isMRD_iff_of_ne_bot htop_ne, minRankDist_top, finrank_top, Module.finrank_matrix,
    Module.finrank_self, mul_one, ← max_mul_min]
  have hmin : 1 ≤ min (Fintype.card α) (Fintype.card β) :=
    le_min Fintype.card_pos Fintype.card_pos
  congr 1; omega

private def companionMatrix {F : Type*} [Zero F] [One F] (a b : F) :
    Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => a | 1, 1 => b

private lemma minRankDist_eq_of_forall_ne_zero {F α β : Type*} [Field F] [Fintype β]
    {C : Submodule F (Matrix α β F)} (hC : C ≠ ⊥) {d : ℕ}
    (hd : ∀ M ∈ C, M ≠ 0 → M.rank = d) : minRankDist (C : Set (Matrix α β F)) = d :=
  le_antisymm (by obtain ⟨M, hM, hM0, hMrk⟩ := exists_mem_ne_zero_rank_eq_minRankDist hC
                  exact hMrk ▸ (hd M hM hM0).le)
    ((le_minRankDist_iff_forall_ne_zero hC).mpr fun M hM hM0 ↦ (hd M hM hM0).ge)

/-- Positive witness of a proper nonzero MRD code on `Fin 2 × Fin 2`: whenever `X^2 + b X - a`
has no root in `F`, the `2`-dimensional companion span `{x • 1 + y • J}` is MRD with `C ≠ ⊥`,
`C ≠ ⊤`, `dim C = 2`, and `minRankDist C = 2`. -/
theorem exists_proper_isMRD_fin_two_of_no_root {F : Type*} [Field F] {a b : F}
    (hno : ∀ t : F, t ^ 2 + b * t - a ≠ 0) :
    ∃ C : Submodule F (Matrix (Fin 2) (Fin 2) F),
      C ≠ ⊥ ∧ C ≠ ⊤ ∧ Module.finrank F C = 2 ∧
        minRankDist (C : Set (Matrix (Fin 2) (Fin 2) F)) = 2 ∧ IsMRD C := by
  let J : Matrix (Fin 2) (Fin 2) F := companionMatrix a b
  let B : Fin 2 → Matrix (Fin 2) (Fin 2) F := fun k ↦ if k = 0 then 1 else J
  let C : Submodule F (Matrix (Fin 2) (Fin 2) F) := Submodule.span F (Set.range B)
  have hB_li : LinearIndependent F B := by
    rw [Fintype.linearIndependent_iff]; intro c hc k
    have h00 : (∑ i : Fin 2, c i • B i) 0 0 = 0 := by rw [hc]; rfl
    have h01 : (∑ i : Fin 2, c i • B i) 0 1 = 0 := by rw [hc]; rfl
    rw [Fin.sum_univ_two] at h00 h01
    have hc0 : c 0 = 0 := by simpa [B, J, companionMatrix] using h00
    have hc1 : c 1 = 0 := by simpa [B, J, companionMatrix] using h01
    fin_cases k <;> assumption
  have hfin : Module.finrank F C = 2 := by
    dsimp only [C]; rw [finrank_span_eq_card hB_li, Fintype.card_fin]
  have hC_bot : C ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hfin; omega
  have hC_top : C ≠ ⊤ := fun h ↦ by
    rw [h, finrank_top, Module.finrank_matrix, Module.finrank_self, Fintype.card_fin] at hfin
    omega
  have hrdist : minRankDist (C : Set (Matrix (Fin 2) (Fin 2) F)) = 2 := by
    refine minRankDist_eq_of_forall_ne_zero hC_bot fun M hM hM0 ↦ ?_
    dsimp only [C] at hM; rw [Submodule.mem_span_range_iff_exists_fun] at hM
    obtain ⟨c, rfl⟩ := hM; rw [Fin.sum_univ_two] at hM0 ⊢
    set x := c 0; set y := c 1
    have hxy : x ≠ 0 ∨ y ≠ 0 := by_contra fun h0 ↦ by
      push Not at h0; exact hM0 (by simp only [h0.1, h0.2, zero_smul, add_zero])
    have hdet : (x • B 0 + y • B 1).det ≠ 0 := by
      rw [Matrix.det_fin_two]
      have h00 : (x • B 0 + y • B 1) 0 0 = x := by simp [B, J, companionMatrix]
      have h01 : (x • B 0 + y • B 1) 0 1 = y := by simp [B, J, companionMatrix]
      have h10 : (x • B 0 + y • B 1) 1 0 = y * a := by simp [B, J, companionMatrix, smul_eq_mul]
      have h11 : (x • B 0 + y • B 1) 1 1 = x + y * b := by
        simp [B, J, companionMatrix, smul_eq_mul]
      rw [h00, h01, h10, h11]
      by_cases hy0 : y = 0
      · rw [hy0]; have hx0 := hxy.resolve_right (not_not.mpr hy0)
        simpa using mul_ne_zero hx0 hx0
      · intro heq; apply hno (x / y)
        have hmul : y ^ 2 * ((x / y) ^ 2 + b * (x / y) - a) =
            x * (x + y * b) - y * (y * a) := by field_simp [hy0]
        rw [heq] at hmul
        exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hy0)
    simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
  refine ⟨C, hC_bot, hC_top, hfin, hrdist, ?_⟩
  simp [hC_bot, hfin, hrdist]

/-- Concrete witness over any ordered field (such as `ℚ` or `ℝ`): there exists a proper nonzero
MRD code on `Fin 2 × Fin 2` of dimension `2` and minimum rank distance `2`. -/
theorem exists_proper_isMRD_fin_two_of_linearOrder (F : Type*) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] :
    ∃ C : Submodule F (Matrix (Fin 2) (Fin 2) F),
      C ≠ ⊥ ∧ C ≠ ⊤ ∧ Module.finrank F C = 2 ∧
        minRankDist (C : Set (Matrix (Fin 2) (Fin 2) F)) = 2 ∧ IsMRD C := by
  refine exists_proper_isMRD_fin_two_of_no_root (a := (-1 : F)) (b := (0 : F)) fun t ↦ ?_
  have hpos : 0 < t ^ 2 + 0 * t - (-1 : F) := by have hsq := sq_nonneg t; linarith
  exact hpos.ne'

/-- Negative witness over every field `F`: the `1`-dimensional scalar-diagonal code
`Submodule.span F {(1 : Matrix (Fin 2) (Fin 2) F)}` is nonzero, proper, has `minRankDist = 2`,
and is not MRD. -/
theorem exists_ne_bot_and_ne_top_and_not_isMRD_fin_two (F : Type*) [Field F] :
    ∃ C : Submodule F (Matrix (Fin 2) (Fin 2) F),
      C ≠ ⊥ ∧ C ≠ ⊤ ∧ minRankDist (C : Set (Matrix (Fin 2) (Fin 2) F)) = 2 ∧ ¬ IsMRD C := by
  let C : Submodule F (Matrix (Fin 2) (Fin 2) F) :=
    Submodule.span F {(1 : Matrix (Fin 2) (Fin 2) F)}
  have h10 : (1 : Matrix (Fin 2) (Fin 2) F) ≠ 0 := fun h ↦ by
    have h0 : (1 : Matrix (Fin 2) (Fin 2) F) 0 0 = 0 := by rw [h]; rfl
    simp at h0
  have hfin : Module.finrank F C = 1 := finrank_span_singleton h10
  have hC_bot : C ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hfin; omega
  have hC_top : C ≠ ⊤ := fun h ↦ by
    rw [h, finrank_top, Module.finrank_matrix, Module.finrank_self, Fintype.card_fin] at hfin
    omega
  have hrdist : minRankDist (C : Set (Matrix (Fin 2) (Fin 2) F)) = 2 := by
    refine minRankDist_eq_of_forall_ne_zero hC_bot fun M hM hM0 ↦ ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hM
    have hc0 : c ≠ 0 := fun hc ↦ hM0 (by simp [hc])
    simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero (by simp [hc0] :
      (c • (1 : Matrix (Fin 2) (Fin 2) F)).det ≠ 0)
  refine ⟨C, hC_bot, hC_top, hrdist, ?_⟩
  simp [hC_bot, hfin, hrdist]

end ConcreteWitnesses

end RankMetric
