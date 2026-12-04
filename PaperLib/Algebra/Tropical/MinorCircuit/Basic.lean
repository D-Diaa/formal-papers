/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Tropical.MinorCircuit.Defs
public import PaperLib.Algebra.Tropical.TaberaInduction.Codimension
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.Algebra.Tropical.TaberaInduction.Basic

/-!
# Maximal-Minor Circuit Characterization and Valued Kernel Tropicalization

Building on `PaperLib.Algebra.Tropical.MinorCircuit.Defs` and
`PaperLib.Algebra.Tropical.TaberaInduction`, this module establishes the maximal-minor circuit
characterization of full-row-rank matrix rowspans and the resulting maximal-minor bending
characterizations of kernel tropicalizations over rank-one valued fields, proved unconditionally
under standard Lean axioms:

1. **Maximal-Minor Circuit Characterization of Rowspans**
   (`PaperLib.Matrix.isSubspaceCircuit_minorCircuitVec`,
   `PaperLib.Matrix.isSubspaceCircuit_rowspanSubmodule_iff`):
   for $M \in K^{d \times \iota}$ of full row rank $\mathrm{rank}(M) = d$, a vector
   $c : \iota \to K$ is a subspace circuit of `M.rowspanSubmodule` if and only if
   $c = a \cdot r_J$ for some $J \subseteq \iota$ with $|J| + 1 = d$, $\mathrm{rank}(M_J) = |J|$,
   and $a \in K^\times$.
2. **Valued Kernel Tropicalization by Maximal Minors**
   (`PaperLib.Matrix.mem_valuedLinearBendingLocus_minorCircuitVec_iff`,
   `PaperLib.Matrix.mem_valuedIdealTropLocus_rowspan_iff_minors`,
   `PaperLib.Matrix.mem_tropValImage_ker_inter_cube_iff_minors`,
   `PaperLib.Matrix.mem_tropValClosure_ker_iff_minors`):
   characterizing $\mathcal{T}_v(I(\mathrm{rowspan}(M)))$,
   $\mathrm{trop}_v(\ker M) \cap \Gamma_v^\iota$ (over infinite residue field), and
   $\mathcal{T}_{\mathrm{val}}(\ker M)$ (over infinite residue field with dense real value group)
   by double-minimum attainment of $k \mapsto v(\det(M_{J \cup \{k\}})) + w_k$ ($k \notin J$) across
   all rank-$(d - 1)$ column subsets $J$.

## Main results

* `PaperLib.Matrix.isSubspaceCircuit_minorCircuitVec`,
  `PaperLib.Matrix.isSubspaceCircuit_rowspanSubmodule_iff`: maximal-minor characterization of
  subspace circuits of `M.rowspanSubmodule`.
* `PaperLib.Matrix.mem_valuedLinearBendingLocus_minorCircuitVec_iff`: bending-locus criterion for a
  single signed minor circuit vector.
* `PaperLib.Matrix.mem_valuedIdealTropLocus_rowspan_iff_minors`,
  `PaperLib.Matrix.mem_tropValImage_ker_inter_cube_iff_minors`,
  `PaperLib.Matrix.mem_tropValClosure_ker_iff_minors`: maximal-minor characterizations of rowspan
  ideal tropicalization, torus kernel tropicalization, and dense valuation-closure kernel
  tropicalization.

## References

* [J. Oxley, *Matroid Theory*][oxley2011] (2011), Oxford University Press, Ch. 1–2,
  doi:10.1093/acprof:oso/9780198566946.001.0001, ISBN 9780198566946.
* D. Maclagan and B. Sturmfels, *Introduction to Tropical Geometry* (2015), Graduate Studies in
  Mathematics 161, Ch. 3–4, ISBN 978-0-8218-5198-2.

## Tags

tropical geometry, linear space, matrix circuit, maximal minor, valued field, kernel tropicalization
-/

public section

namespace PaperLib.Matrix

section KernelDualityAndMinorCircuits

variable {K : Type*} [Field K] {ι : Type*} [LinearOrder ι] {d : ℕ}

private lemma eq_zero_on_J_iff_mem_ker_transpose (M : _root_.Matrix (Fin d) ι K)
    (J : Finset ι) {r : ι → K} (hr : r ∈ M.rowspanSubmodule) :
    (∀ j ∈ J, r j = 0) ↔
      ∃ y : Fin d → K,
        r = M.vecMul y ∧ (M.orderedColSubmatrix J).transpose.mulVec y = 0 := by
  rw [_root_.Matrix.rowspanSubmodule_eq_range_vecMulLinear, LinearMap.mem_range] at hr
  rcases hr with ⟨y₀, hy₀⟩
  constructor
  · intro hzero
    refine ⟨y₀, hy₀.symm, ?_⟩
    ext b
    simp only [_root_.Matrix.mulVec, dotProduct, _root_.Matrix.transpose_apply,
      _root_.Matrix.orderedColSubmatrix_apply, Pi.zero_apply]
    have hval := congr_fun hy₀.symm (J.orderEmbOfFin rfl b)
    rw [hzero _ (Finset.orderEmbOfFin_mem J rfl b)] at hval
    simpa [_root_.Matrix.vecMul, dotProduct, mul_comm] using hval.symm
  · rintro ⟨y, rfl, hker⟩ j hj
    have hj_range : j ∈ Set.range (J.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hj
    rcases hj_range with ⟨b, rfl⟩
    have hb := congr_fun hker b
    simpa [_root_.Matrix.mulVec, _root_.Matrix.vecMul, dotProduct, mul_comm] using hb

private lemma linearIndepOn_col_of_orderedColSubmatrix_rank (M : _root_.Matrix (Fin d) ι K)
    {J : Finset ι} (hrankJ : (M.orderedColSubmatrix J).rank = J.card) :
    LinearIndepOn K M.col (J : Set ι) := by
  have hli_cols : LinearIndependent K (M.orderedColSubmatrix J).col := by
    have hfin_col :
        Module.finrank K (Submodule.span K (Set.range (M.orderedColSubmatrix J).col)) =
          Fintype.card (Fin J.card) := by
      rw [← _root_.Matrix.rank_eq_finrank_span_cols, hrankJ, Fintype.card_fin]
    exact linearIndependent_iff_card_eq_finrank_span.mpr
      (by rw [Set.finrank, hfin_col, Fintype.card_fin])
  have hcol_eq : (fun x : J ↦ M.col x.1) =
      (M.orderedColSubmatrix J).col ∘ (J.orderIsoOfFin rfl).symm := by
    ext b a
    change M a b.1 = M a ((J.orderIsoOfFin rfl) ((J.orderIsoOfFin rfl).symm b)).1
    rw [OrderIso.apply_symm_apply]
  change LinearIndependent K (fun x : J ↦ M.col x.1)
  rw [hcol_eq]
  exact hli_cols.comp _ (J.orderIsoOfFin rfl).symm.injective

private lemma orderedMaxMinorDet_insert_ne_zero_of_notMem_span (M : _root_.Matrix (Fin d) ι K)
    {J : Finset ι} (hJ : J.card + 1 = d) (hrankJ : (M.orderedColSubmatrix J).rank = J.card)
    {k : ι} (hk_notJ : k ∉ J)
    (hk_not_span : M.col k ∉ Submodule.span K (Set.range (M.orderedColSubmatrix J).col)) :
    M.orderedMaxMinorDet (insert k J) ((Finset.card_insert_of_notMem hk_notJ).trans hJ) ≠ 0 := by
  have hli_J : LinearIndepOn K M.col (J : Set ι) :=
    linearIndepOn_col_of_orderedColSubmatrix_rank M hrankJ
  have hspan_J : Submodule.span K (M.col '' (J : Set ι)) =
      Submodule.span K (Set.range (M.orderedColSubmatrix J).col) := by
    congr 1
    ext v
    simp only [Set.mem_image, Finset.mem_coe, Set.mem_range]
    constructor
    · rintro ⟨j, hjJ, rfl⟩
      have hj_range : j ∈ Set.range (J.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact hjJ
      rcases hj_range with ⟨b, rfl⟩
      exact ⟨b, rfl⟩
    · rintro ⟨b, rfl⟩
      exact ⟨J.orderEmbOfFin rfl b, Finset.orderEmbOfFin_mem J rfl b, rfl⟩
  have hli_ins : LinearIndepOn K M.col ((insert k J : Finset ι) : Set ι) := by
    rw [Finset.coe_insert]
    exact hli_J.insert (hspan_J ▸ hk_not_span)
  have hcard_ins : (insert k J).card = d := (Finset.card_insert_of_notMem hk_notJ).trans hJ
  let B := (M.orderedColSubmatrix (insert k J)).submatrix id (finCongr hcard_ins.symm)
  have hli_B : LinearIndependent K B.col := by
    have hcol_eq : B.col = (fun x : (insert k J : Finset ι) ↦ M.col x.1) ∘
        ((insert k J).orderIsoOfFin hcard_ins) := by
      ext b a
      rfl
    rw [hcol_eq]
    exact hli_ins.linearIndependent.comp _ ((insert k J).orderIsoOfFin hcard_ins).injective
  rw [_root_.Matrix.orderedMaxMinorDet_def]
  exact ((_root_.Matrix.isUnit_iff_isUnit_det B).mp
    ((_root_.Matrix.linearIndependent_col_iff_isUnit (A := B)).mp hli_B)).ne_zero

private lemma exists_smul_eq_of_mem_finrank_eq_one {V : Type*} [AddCommGroup V] [Module K V]
    {W : Submodule K V} (hW : Module.finrank K W = 1) {u v : V} (hu : u ∈ W) (hv : v ∈ W)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ u = a • v := by
  obtain ⟨v₀, _, hv₀_span⟩ := (finrank_eq_one_iff' (K := K)).mp hW
  obtain ⟨cu, hcu⟩ := hv₀_span ⟨u, hu⟩
  obtain ⟨cv, hcv⟩ := hv₀_span ⟨v, hv⟩
  have hcu_ne : cu ≠ 0 := fun h0 ↦ hu0 (by
    have hval := congr_arg Subtype.val hcu.symm
    simpa [h0] using hval)
  have hcv_ne : cv ≠ 0 := fun h0 ↦ hv0 (by
    have hval := congr_arg Subtype.val hcv.symm
    simpa [h0] using hval)
  refine ⟨cu * cv⁻¹, mul_ne_zero hcu_ne (inv_ne_zero hcv_ne), ?_⟩
  have h1 : u = cu • v₀.1 := congr_arg Subtype.val hcu.symm
  have h2 : v = cv • v₀.1 := congr_arg Subtype.val hcv.symm
  rw [h1, h2, smul_smul, mul_assoc, inv_mul_cancel₀ hcv_ne, mul_one]

variable [Fintype ι]

/-- When $M \in K^{d \times \iota}$ has full row rank $\mathrm{rank}(M) = d$ and $J \subseteq \iota$
satisfies $|J| + 1 = d$ and $\mathrm{rank}(M_J) = |J|$, the signed minor vector
`M.minorCircuitVec J hJ` is a subspace circuit of `M.rowspanSubmodule`. -/
theorem isSubspaceCircuit_minorCircuitVec (M : _root_.Matrix (Fin d) ι K) (hrank : M.rank = d)
    (J : Finset ι) (hJ : J.card + 1 = d) (hrankJ : (M.orderedColSubmatrix J).rank = J.card) :
    M.rowspanSubmodule.IsSubspaceCircuit (M.minorCircuitVec J hJ) := by
  have hmem := M.minorCircuitVec_mem_rowspanSubmodule J hJ
  -- Step 1: Since `rank(M_J) = d - 1 < d = rank(M)`, some column outside `J` yields a nonzero
  -- maximal minor, so `M.minorCircuitVec J hJ ≠ 0`.
  have hspan_lt :
      Module.finrank K (Submodule.span K (Set.range (M.orderedColSubmatrix J).col)) <
        Module.finrank K (Submodule.span K (Set.range M.col)) := by
    rw [← _root_.Matrix.rank_eq_finrank_span_cols, ← _root_.Matrix.rank_eq_finrank_span_cols,
      hrankJ, hrank]
    omega
  have hnot_le : ¬ Submodule.span K (Set.range M.col) ≤
      Submodule.span K (Set.range (M.orderedColSubmatrix J).col) :=
    fun hle ↦ (not_le_of_gt hspan_lt) (Submodule.finrank_mono hle)
  rw [Submodule.span_le, Set.range_subset_iff] at hnot_le
  push Not at hnot_le
  rcases hnot_le with ⟨k₀, hk₀_not_span⟩
  have hk₀_notJ : k₀ ∉ J := by
    intro hkJ
    have hk_range : k₀ ∈ Set.range (J.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hkJ
    rcases hk_range with ⟨b, rfl⟩
    exact hk₀_not_span (Submodule.subset_span ⟨b, rfl⟩)
  have hk₀_ne : M.minorCircuitVec J hJ k₀ ≠ 0 := by
    rw [M.minorCircuitVec_apply_of_notMem J hJ hk₀_notJ]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (orderedMaxMinorDet_insert_ne_zero_of_notMem_span M hJ hrankJ hk₀_notJ hk₀_not_span)
  have hrJ_ne : M.minorCircuitVec J hJ ≠ 0 := fun h0 ↦ hk₀_ne (congr_fun h0 k₀)
  -- Step 2: Any nonzero `u ∈ rowspan(M)` supported inside `supp(r_J)` vanishes on `J`, so both
  -- `u` and `r_J` come from the `1`-dimensional kernel of `M_Jᵀ` and hence have equal support.
  refine ⟨hmem, hrJ_ne, fun u hu hu0 hsupp ↦ ?_⟩
  have hu_zero_J : ∀ j ∈ J, u j = 0 := fun j hj ↦ by
    by_contra huj
    exact (hsupp huj) (M.minorCircuitVec_apply_of_mem J hJ hj)
  have hrJ_zero_J : ∀ j ∈ J, M.minorCircuitVec J hJ j = 0 :=
    fun j hj ↦ M.minorCircuitVec_apply_of_mem J hJ hj
  obtain ⟨yu, rfl, hker_yu⟩ := (eq_zero_on_J_iff_mem_ker_transpose M J hu).mp hu_zero_J
  obtain ⟨yr, hr_eq, hker_yr⟩ := (eq_zero_on_J_iff_mem_ker_transpose M J hmem).mp hrJ_zero_J
  have hker_dim1 :
      Module.finrank K (LinearMap.ker (M.orderedColSubmatrix J).transpose.mulVecLin) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (M.orderedColSubmatrix J).transpose.mulVecLin
    have hrange_rk : Module.finrank K
        (LinearMap.range (M.orderedColSubmatrix J).transpose.mulVecLin) = J.card := by
      have h1 : (M.orderedColSubmatrix J).transpose.rank = J.card := by
        rw [_root_.Matrix.rank_transpose, hrankJ]
      rwa [_root_.Matrix.rank] at h1
    rw [hrange_rk, Module.finrank_fin_fun] at hrn
    omega
  have hyr_ne : yr ≠ 0 := fun h0 ↦ hrJ_ne (by rw [hr_eq, h0, _root_.Matrix.zero_vecMul])
  have hyu_ne : yu ≠ 0 := fun h0 ↦ hu0 (by rw [h0, _root_.Matrix.zero_vecMul])
  obtain ⟨a, ha, hyu_eq⟩ :=
    exists_smul_eq_of_mem_finrank_eq_one hker_dim1 hker_yu hker_yr hyu_ne hyr_ne
  have hu_smul : M.vecMul yu = a • M.minorCircuitVec J hJ := by
    rw [hr_eq, hyu_eq, _root_.Matrix.smul_vecMul]
  rw [hu_smul, Submodule.vecSupport_smul_of_ne_zero ha]

/-- **Maximal-Minor Characterization of Rowspan Circuits**: for any $M \in K^{d \times \iota}$ of
full row rank $\mathrm{rank}(M) = d$, a vector $c : \iota \to K$ is a subspace circuit of
`M.rowspanSubmodule` if and only if $c = a \cdot r_J$ for some $J \subseteq \iota$ with
$|J| + 1 = d$, $\mathrm{rank}(M_J) = |J|$, and $a \in K^\times$. -/
theorem isSubspaceCircuit_rowspanSubmodule_iff (M : _root_.Matrix (Fin d) ι K)
    (hrank : M.rank = d) (c : ι → K) :
    M.rowspanSubmodule.IsSubspaceCircuit c ↔
      ∃ (J : Finset ι) (hJ : J.card + 1 = d),
        (M.orderedColSubmatrix J).rank = J.card ∧
        ∃ a : K, a ≠ 0 ∧ c = a • M.minorCircuitVec J hJ := by
  classical
  constructor
  · intro hc
    -- Step 1: Nonzeroness of `c ∈ rowspan(M)` forces `1 ≤ d` and gives `c = y₀ᵀ M` with `y₀ ≠ 0`.
    have hd_pos : 1 ≤ d := by
      by_contra hd0
      have hd_eq0 : d = 0 := by omega
      subst hd_eq0
      have hbot : M.rowspanSubmodule = ⊥ := by
        rw [_root_.Matrix.rowspanSubmodule_def, eq_bot_iff, Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        exact Fin.elim0 a
      have hc_bot : c ∈ (⊥ : Submodule K (ι → K)) := hbot ▸ hc.1
      rw [Submodule.mem_bot] at hc_bot
      exact hc.2.1 hc_bot
    obtain ⟨y₀, hy₀_eq, _⟩ := (eq_zero_on_J_iff_mem_ker_transpose M ∅ hc.1).mp (by simp)
    have hy₀_ne : y₀ ≠ 0 := fun h0 ↦ hc.2.1 (by rw [hy₀_eq, h0, _root_.Matrix.zero_vecMul])
    -- Step 2: Choose a column basis `B₀` for the zero-locus `Z = {i | c i = 0}`; orthogonality
    -- to `y₀ ≠ 0` bounds `|B₀| ≤ d - 1`.
    let Z : Finset ι := Finset.univ.filter (fun i : ι ↦ c i = 0)
    obtain ⟨b₀, hb₀_Z, _, hb₀_span, hli_b₀⟩ :=
      exists_linearIndepOn_extension (linearIndepOn_empty K M.col) (Set.empty_subset (Z : Set ι))
    let B₀ : Finset ι := b₀.toFinset
    have hB₀_coe : (B₀ : Set ι) = b₀ := Set.coe_toFinset b₀
    have hB₀_Z : B₀ ⊆ Z := fun j hj ↦ hb₀_Z (hB₀_coe ▸ hj)
    have hli_B₀ : LinearIndepOn K M.col (B₀ : Set ι) := hB₀_coe ▸ hli_b₀
    have hspan_Z : Submodule.span K (M.col '' (Z : Set ι)) ≤
        Submodule.span K (M.col '' (B₀ : Set ι)) :=
      Submodule.span_le.mpr (hB₀_coe ▸ hb₀_span)
    have hspan_B₀_lt : B₀.card + 1 ≤ d := by
      have horth : ∀ j ∈ B₀, dotProduct y₀ (M.col j) = 0 := fun j hj ↦ by
        have hcj : c j = 0 := (Finset.mem_filter.mp (hB₀_Z hj)).2
        rw [hy₀_eq] at hcj
        exact hcj
      have hle_orth : Submodule.span K (Set.range fun x : B₀ ↦ M.col x.1) ≤
          (Submodule.span K ({y₀} : Set (Fin d → K))).dotOrthogonal := by
        rw [Submodule.span_le]
        rintro _ ⟨⟨j, hj⟩, rfl⟩ u hu
        rcases Submodule.mem_span_singleton.mp hu with ⟨a, rfl⟩
        rw [smul_dotProduct, horth j hj, smul_zero]
      have hcard_eq : Module.finrank K (Submodule.span K (Set.range fun x : B₀ ↦ M.col x.1)) =
          B₀.card := by
        simpa using finrank_span_eq_card hli_B₀.linearIndependent
      have hle_dim := Submodule.finrank_mono hle_orth
      have hsum_dim := Submodule.finrank_add_finrank_dotOrthogonal
        (Submodule.span K ({y₀} : Set (Fin d → K)))
      rw [finrank_span_singleton hy₀_ne, Fintype.card_fin] at hsum_dim
      rw [hcard_eq] at hle_dim
      omega
    -- Step 3: Extend `B₀` to a full column basis `F` of card `d` and drop one element outside `B₀`
    -- to obtain `J` with `B₀ ⊆ J`, `|J| + 1 = d`, and `rank(M_J) = |J|`.
    obtain ⟨bfull, _, hB₀_bfull, hbfull_span, hli_bfull⟩ :=
      exists_linearIndepOn_extension hli_B₀ (Set.subset_univ _)
    let F : Finset ι := bfull.toFinset
    have hF_coe : (F : Set ι) = bfull := Set.coe_toFinset bfull
    have hB₀_F : B₀ ⊆ F := fun j hj ↦ (hF_coe ▸ hB₀_bfull) hj
    have hli_F : LinearIndepOn K M.col (F : Set ι) := hF_coe ▸ hli_bfull
    have hF_card : F.card = d := by
      have hdimF : Module.finrank K (Submodule.span K (M.col '' (F : Set ι))) = F.card := by
        have himg : M.col '' (F : Set ι) = Set.range (fun x : F ↦ M.col x.1) := by ext; simp
        rw [himg]
        simpa using finrank_span_eq_card hli_F.linearIndependent
      have hspan_eq : Submodule.span K (M.col '' (F : Set ι)) =
          Submodule.span K (Set.range M.col) := by
        refine le_antisymm (Submodule.span_mono (Set.image_subset_range _ _))
          (Submodule.span_le.mpr ?_)
        rw [← Set.image_univ]
        exact hF_coe ▸ hbfull_span
      rw [← hdimF, hspan_eq, ← _root_.Matrix.rank_eq_finrank_span_cols, hrank]
    have hdiff_ne : (F \ B₀).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have := Finset.card_le_card hempty
      omega
    obtain ⟨k_drop, hk_drop⟩ := hdiff_ne
    rcases Finset.mem_sdiff.mp hk_drop with ⟨hk_F, hk_notB₀⟩
    let J : Finset ι := F.erase k_drop
    have hJ : J.card + 1 = d := by
      rw [Finset.card_erase_of_mem hk_F, hF_card]
      omega
    have hB₀_J : B₀ ⊆ J := Finset.subset_erase.mpr ⟨hB₀_F, hk_notB₀⟩
    have hliJ : LinearIndepOn K M.col (J : Set ι) := hli_F.mono (Finset.erase_subset k_drop F)
    have hrankJ : (M.orderedColSubmatrix J).rank = J.card := by
      rw [_root_.Matrix.rank_eq_finrank_span_cols]
      have hli_ord : LinearIndependent K (M.orderedColSubmatrix J).col := by
        have hcol_eq : (M.orderedColSubmatrix J).col =
            (fun x : J ↦ M.col x.1) ∘ (J.orderIsoOfFin rfl) := by
          ext b a
          rfl
        rw [hcol_eq]
        exact hliJ.linearIndependent.comp _ (J.orderIsoOfFin rfl).injective
      have h1 := finrank_span_eq_card hli_ord
      rwa [Fintype.card_fin] at h1
    -- Step 4: Since `r_J` vanishes on `B₀`, it vanishes on all of `Z`, so `supp(r_J) ⊆ supp(c)`
    -- and circuit minimality gives `c = a • r_J` for some `a ≠ 0`.
    have hcircJ := isSubspaceCircuit_minorCircuitVec M hrank J hJ hrankJ
    obtain ⟨yr, hr_eq, _⟩ :=
      (eq_zero_on_J_iff_mem_ker_transpose M J hcircJ.1).mp
        (fun j hj ↦ M.minorCircuitVec_apply_of_mem J hJ hj)
    have horth_B₀ : ∀ v ∈ Submodule.span K (M.col '' (B₀ : Set ι)), dotProduct yr v = 0 := by
      intro v hv
      refine Submodule.span_induction ?_ (dotProduct_zero yr)
        (fun u w _ _ hu hw ↦ by rw [dotProduct_add, hu, hw, add_zero])
        (fun a u _ hu ↦ by rw [dotProduct_smul, hu, smul_zero]) hv
      rintro _ ⟨j, hjB₀, rfl⟩
      have h0 := M.minorCircuitVec_apply_of_mem J hJ (hB₀_J hjB₀)
      rw [hr_eq] at h0
      exact h0
    have hsupp_sub : Submodule.vecSupport (M.minorCircuitVec J hJ) ⊆ Submodule.vecSupport c := by
      intro i hi
      by_contra hci
      rw [Submodule.mem_vecSupport_iff, not_not] at hci
      have hiZ : i ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩
      have hcol_mem : M.col i ∈ Submodule.span K (M.col '' (B₀ : Set ι)) :=
        hspan_Z (Submodule.subset_span ⟨i, hiZ, rfl⟩)
      have hri0 : M.minorCircuitVec J hJ i = 0 := by
        rw [hr_eq]
        exact horth_B₀ (M.col i) hcol_mem
      exact hi hri0
    have hsupp_eq := hc.2.2 hcircJ.1 hcircJ.2.1 hsupp_sub
    obtain ⟨a, ha, ha_eq⟩ :=
      Submodule.exists_smul_eq_of_isSubspaceCircuit_eq_support hc hcircJ hsupp_eq.symm
    exact ⟨J, hJ, hrankJ, a, ha, ha_eq⟩
  · rintro ⟨J, hJ, hrankJ, a, ha, rfl⟩
    have hcircJ := isSubspaceCircuit_minorCircuitVec M hrank J hJ hrankJ
    refine ⟨M.rowspanSubmodule.smul_mem a hcircJ.1,
      fun h0 ↦ hcircJ.2.1 ((smul_eq_zero.mp h0).resolve_left ha), fun u hu hu0 hsupp ↦ ?_⟩
    rw [Submodule.vecSupport_smul_of_ne_zero ha] at hsupp ⊢
    exact hcircJ.2.2 hu hu0 hsupp

end KernelDualityAndMinorCircuits

section ValuedKernelTropicalization

private lemma attainsMinTwice_const_add {ι : Type*} {f : ι → WithTop ℝ} (c : ℝ) :
    AddValuation.AttainsMinTwice (fun i ↦ (c : WithTop ℝ) + f i) ↔
      AddValuation.AttainsMinTwice f := by
  rw [AddValuation.attainsMinTwice_iff, AddValuation.attainsMinTwice_iff]
  refine exists_congr fun i₁ ↦ exists_congr fun i₂ ↦ and_congr_right fun _ ↦ ?_
  have htop : (c : WithTop ℝ) + f i₁ ≠ ⊤ ↔ f i₁ ≠ ⊤ :=
    ⟨fun h hf ↦ h (by rw [hf, WithTop.add_top]),
     fun h ↦ WithTop.add_ne_top.mpr ⟨WithTop.coe_ne_top, h⟩⟩
  have heq : (c : WithTop ℝ) + f i₁ = (c : WithTop ℝ) + f i₂ ↔ f i₁ = f i₂ :=
    WithTop.add_left_inj WithTop.coe_ne_top
  have hmin : (∀ i, (c : WithTop ℝ) + f i₁ ≤ (c : WithTop ℝ) + f i) ↔ ∀ i, f i₁ ≤ f i :=
    forall_congr' fun _ ↦ WithTop.add_le_add_iff_left WithTop.coe_ne_top
  exact and_congr htop (and_congr heq hmin)

variable {K : Type*} [Field K] {ι : Type*} [LinearOrder ι] {d : ℕ}
  (v : AddValuation K (WithTop ℝ))

/-- A weight vector $w : \iota \to \mathbb{R}$ lies in the valued linear bending locus of
`M.minorCircuitVec J hJ` iff $k \mapsto v(\det(M_{J \cup \{k\}})) + w_k$ ($k \notin J$) attains
its finite minimum at least twice. -/
lemma mem_valuedLinearBendingLocus_minorCircuitVec_iff (M : _root_.Matrix (Fin d) ι K)
    (J : Finset ι) (hJ : J.card + 1 = d) (w : ι → ℝ) :
    w ∈ v.valuedLinearBendingLocus (M.minorCircuitVec J hJ) ↔
      AddValuation.AttainsMinTwice (fun k : ι ↦
        if hk : k ∈ J then ⊤
        else v (M.orderedMaxMinorDet (insert k J)
          ((Finset.card_insert_of_notMem hk).trans hJ)) + (w k : WithTop ℝ)) := by
  have hfun : (fun k : ι ↦ v (M.minorCircuitVec J hJ k) + (w k : WithTop ℝ)) =
      fun k : ι ↦
        if hk : k ∈ J then ⊤
        else v (M.orderedMaxMinorDet (insert k J)
          ((Finset.card_insert_of_notMem hk).trans hJ)) + (w k : WithTop ℝ) := by
    ext k
    by_cases hk : k ∈ J
    · simp [hk]
    · simp only [hk, ↓reduceDIte, M.minorCircuitVec_apply_of_notMem J hJ hk, v.map_mul,
        v.map_pow, v.map_neg, v.map_one, nsmul_zero, zero_add]
  rw [AddValuation.mem_valuedLinearBendingLocus_iff, hfun]

variable [Fintype ι]

/-- **Maximal-Minor Characterization of Rowspan Ideal Tropicalization**: for $M \in K^{d \times
\iota}$ of full row rank $\mathrm{rank}(M) = d$, $w \in \mathcal{T}_v(I(\mathrm{rowspan}(M)))$ if
and only if for every $J \subseteq \iota$ with $|J| + 1 = d$ and $\mathrm{rank}(M_J) = |J|$,
$k \mapsto v(\det(M_{J \cup \{k\}})) + w_k$ ($k \notin J$) attains its finite minimum at least
twice. -/
theorem mem_valuedIdealTropLocus_rowspan_iff_minors (M : _root_.Matrix (Fin d) ι K)
    (hrank : M.rank = d) (w : ι → ℝ) :
    w ∈ v.valuedIdealTropLocus (Submodule.linearIdeal M.rowspanSubmodule) ↔
      ∀ (J : Finset ι) (hJ : J.card + 1 = d),
        (M.orderedColSubmatrix J).rank = J.card →
        AddValuation.AttainsMinTwice (fun k : ι ↦
          if hk : k ∈ J then ⊤
          else v (M.orderedMaxMinorDet (insert k J)
            ((Finset.card_insert_of_notMem hk).trans hJ)) + (w k : WithTop ℝ)) := by
  rw [v.valuedIdealTropLocus_linearIdeal_eq_iInter_circuits, Set.mem_iInter₂]
  constructor
  · intro hw J hJ hrankJ
    rw [← mem_valuedLinearBendingLocus_minorCircuitVec_iff v M J hJ w]
    exact hw _ (isSubspaceCircuit_minorCircuitVec M hrank J hJ hrankJ)
  · intro hw c hc
    rcases (isSubspaceCircuit_rowspanSubmodule_iff M hrank c).mp hc with
      ⟨J, hJ, hrankJ, a, ha, rfl⟩
    have hj := (mem_valuedLinearBendingLocus_minorCircuitVec_iff v M J hJ w).mpr (hw J hJ hrankJ)
    cases hva : v a with
    | top => exact (v.ne_top_iff.mpr ha hva).elim
    | coe va =>
      rw [AddValuation.mem_valuedLinearBendingLocus_iff] at hj ⊢
      have hterm : (fun i : ι ↦ v ((a • M.minorCircuitVec J hJ) i) + (w i : WithTop ℝ)) =
          fun i ↦ (va : WithTop ℝ) + (v (M.minorCircuitVec J hJ i) + (w i : WithTop ℝ)) :=
        funext fun i ↦ by rw [Pi.smul_apply, smul_eq_mul, v.map_mul, hva, add_assoc]
      rw [hterm, attainsMinTwice_const_add]
      exact hj

/-- **Kernel Torus Tropicalization by Maximal Minors** (infinite residue field): for
$M \in K^{d \times \iota}$ of full row rank $\mathrm{rank}(M) = d$ over a rank-one valued field
$(K, v)$ with infinite residue field, $w \in \mathrm{trop}_v(\ker M) \cap \Gamma_v^\iota$ if and
only if $w \in \Gamma_v^\iota$ and every rank-$(d - 1)$ $(d - 1)$-column minor bending locus
contains $w$. -/
theorem mem_tropValImage_ker_inter_cube_iff_minors
    [Infinite (IsLocalRing.ResidueField v.valuationSubring)]
    (M : _root_.Matrix (Fin d) ι K) (hrank : M.rank = d) (w : ι → ℝ) :
    w ∈ v.tropValImage (LinearMap.ker M.mulVecLin : Set (ι → K)) ∩ v.realValueGroupCube ↔
      w ∈ v.realValueGroupCube ∧
      ∀ (J : Finset ι) (hJ : J.card + 1 = d),
        (M.orderedColSubmatrix J).rank = J.card →
        AddValuation.AttainsMinTwice (fun k : ι ↦
          if hk : k ∈ J then ⊤
          else v (M.orderedMaxMinorDet (insert k J)
            ((Finset.card_insert_of_notMem hk).trans hJ)) + (w k : WithTop ℝ)) := by
  rw [v.tropValImage_inter_realValueGroupCube_eq_valuedIdealTropLocus (LinearMap.ker M.mulVecLin),
    M.dotOrthogonal_ker_mulVecLin, Set.mem_inter_iff, and_comm,
    mem_valuedIdealTropLocus_rowspan_iff_minors v M hrank]

/-- **Dense Kernel Valuation-Closure Tropicalization by Maximal Minors**: for $M \in K^{d \times
\iota}$ of full row rank $\mathrm{rank}(M) = d$ over a rank-one valued field $(K, v)$ with
infinite residue field and dense real value group $\Gamma_v \subseteq \mathbb{R}$,
$w \in \mathcal{T}_{\mathrm{val}}(\ker M)$ if and only if every rank-$(d - 1)$ $(d - 1)$-column
minor bending locus contains $w$. -/
theorem mem_tropValClosure_ker_iff_minors
    [Infinite (IsLocalRing.ResidueField v.valuationSubring)]
    (hdense : Dense (v.realValueGroup : Set ℝ))
    (M : _root_.Matrix (Fin d) ι K) (hrank : M.rank = d) (w : ι → ℝ) :
    w ∈ v.tropValClosure (LinearMap.ker M.mulVecLin : Set (ι → K)) ↔
      ∀ (J : Finset ι) (hJ : J.card + 1 = d),
        (M.orderedColSubmatrix J).rank = J.card →
        AddValuation.AttainsMinTwice (fun k : ι ↦
          if hk : k ∈ J then ⊤
          else v (M.orderedMaxMinorDet (insert k J)
            ((Finset.card_insert_of_notMem hk).trans hJ)) + (w k : WithTop ℝ)) := by
  rw [v.tropValClosure_eq_valuedIdealTropLocus hdense (LinearMap.ker M.mulVecLin),
    M.dotOrthogonal_ker_mulVecLin, mem_valuedIdealTropLocus_rowspan_iff_minors v M hrank]

end ValuedKernelTropicalization

end PaperLib.Matrix
