/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_5.DirectSum
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_5.StrictInductive
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_5.SchwartzLifting
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_5.LFFactorization
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_5.LimitSubspace
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_5.QuotientLifting

import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Inductive Limits, Strict LF-Spaces, and Detection of Limit Subspaces

This module exports the complete locally convex inductive-limit and strict LF-space infrastructure
over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, together with non-vacuity and sharpness witnesses
on the canonical non-first-countable strict nuclear LF-space $\bigoplus_{n \in \mathbb{N}}
\mathbb{C}$:

1. **Locally convex direct sums and quotients** (`DirectSum`):
   `LocallyConvexSpace.quotient`, `TauCeti.FinalLocallyConvexTopology.quotient_eq`,
   `LocallyConvexDirectSum`, `directSumDisk`, `hasBasis_nhds_zero_directSumDisk`,
   `directSumSeminorm`, the countable rescaled-intersection property
   `LocallyConvexDirectSum.exists_pos_iInter_smul_mem_nhds_zero`, and the finite-support
   characterization of bounded sets `LocallyConvexDirectSum.isVonNBounded_iff_exists_finset`.
2. **Strict inductive limits and LF-spaces** (`StrictInductive`):
   `IsInductiveLimitTopology`, `IsSequentialInductiveLimit`, `IsStrictInductiveLimit`,
   `IsLFSpacePresentation`, `IsStrictLFSpacePresentation`, `IsLFSpace`, `IsStrictLFSpace`,
   step-embedding and seminorm extension, Hausdorffness, regularity (`isVonNBounded_iff`),
   completeness (`completeSpace`), and Montel compactness on strict Schwartz/nuclear inductive
   limits (`isCompact_of_isClosed_isVonNBounded`).
3. **Bounded and compact lifting for Fréchet Schwartz and nuclear quotients** (`SchwartzLifting`):
   `IsSchwartzSpace.quotient`, `IsFrechetSpace.exists_isCompact_image_mkQ_eq`,
   `IsFrechetSpace.exists_isCompact_subset_image_mkQ_of_isVonNBounded`, and
   `IsNuclearSpace.exists_isCompact_subset_image_mkQ_of_isVonNBounded`.
4. **LF permanence, Grothendieck factorization, and LF closed-graph / open-mapping theorems**
   (`LFFactorization`):
   barrelledness, bornologicity, webbedness, quotient permanence (`IsLFSpace.quotient`),
   canonical strict LF presentations of countable direct sums
   (`LocallyConvexDirectSum.isStrictLFSpacePresentation_nat`), Grothendieck's factorization
   theorem (`IsLFSpacePresentation.exists_factor_continuousLinearMap`), and the LF closed-graph
   and open-mapping theorems (`LinearMap.continuous_of_isClosed_graph_of_isLFSpace`,
   `ContinuousLinearEquiv.ofBijectiveLF`,
   `ContinuousLinearMap.quotientKerEquivLF`).
5. **Limit subspaces and detection criteria** (`LimitSubspace`):
   `IsSchwartzSpace.submodule`, `IsLimitSubspace`, regularity/completeness/Montel compactness on
   closed limit subspaces, the equivalence `isLimitSubspace_tfae` (limit subspace $\iff$ strict
   LF-space $\iff$ LF-space $\iff$ bornological), closed LF-embedding detection, continuous
   retraction and idempotent projection detection, and finite-codimension detection.
6. **Closed-sum detection and strict Schwartz/nuclear LF quotient lifting** (`QuotientLifting`):
   `isEmbedding_mapQ_iff_isClosed_sup`, `isLimitSubspace_of_isClosed_sup_steps`,
   `isLimitSubspace_ker_of_isClosed_range_comp`, `isLimitSubspace_ker_of_range_comp_eq`, and
   compact/bounded-set lifting for surjections and quotients of strict Schwartz and nuclear
   LF-spaces (`IsStrictLFSpacePresentation.exists_isCompact_subset_image_of_surjective_isSchwartz`,
   `IsStrictLFSpacePresentation.exists_isCompact_subset_image_mkQ_of_isNuclear`).

## Main witnesses in this file

- `not_firstCountableTopology_directSum_nat`: $\bigoplus_{n \in \mathbb{N}} \mathbb{C}$ is not
  first-countable (hence non-metrizable and non-Fréchet).
- `directSumComplex_isStrictNuclearLF`: explicit strict nuclear LF-space presentation of
  $\bigoplus_{n \in \mathbb{N}} \mathbb{C}$.
- `evenProjectionDirectSum`, `evenSubspace_limitSubspace_witness`: the even-coordinate subspace
  of $\bigoplus_{n \in \mathbb{N}} \mathbb{C}$ is a closed, non-first-countable limit subspace
  satisfying all four equivalent conditions of `isLimitSubspace_tfae`.
- `evenQuotient_strictLF_compact_lifting_witness`: the quotient of $\bigoplus_{n \in \mathbb{N}}
  \mathbb{C}$ by its even-coordinate subspace is a non-first-countable strict LF-space whose
  quotient map lifts every bounded subset into the image of a compact subset.
-/

@[expose] public section

open Bornology Filter Function Set Topology
open scoped NNReal Pointwise

/-! ### Non-vacuity and sharpness witnesses on $\bigoplus_{n \in \mathbb{N}} \mathbb{C}$ -/

section DirectSumComplexWitness

/-- The countable locally convex direct sum $\bigoplus_{n \in \mathbb{N}} \mathbb{C}$, serving as
the canonical non-first-countable (hence non-Fréchet) strict nuclear LF-space witness. -/
abbrev DirectSumComplex : Type := LocallyConvexDirectSum ℂ (fun _ : ℕ ↦ ℂ)

private lemma directSumComplex_clm_ext {G : Type*} [AddCommGroup G] [Module ℂ G]
    [TopologicalSpace G] {T₁ T₂ : DirectSumComplex →L[ℂ] G}
    (h : ∀ n : ℕ, ∀ z : ℂ,
      T₁ (LocallyConvexDirectSum.lof ℂ (fun _ : ℕ ↦ ℂ) n z) =
        T₂ (LocallyConvexDirectSum.lof ℂ (fun _ : ℕ ↦ ℂ) n z)) :
    T₁ = T₂ := by
  ext x
  have hlin : T₁.toLinearMap.comp (LocallyConvexDirectSum.toDirectSumEquiv ℂ
      (fun _ : ℕ ↦ ℂ)).symm.toLinearMap =
      T₂.toLinearMap.comp (LocallyConvexDirectSum.toDirectSumEquiv ℂ
        (fun _ : ℕ ↦ ℂ)).symm.toLinearMap :=
    DirectSum.linearMap_ext ℂ fun n ↦ LinearMap.ext fun z ↦ h n z
  exact LinearMap.congr_fun hlin x.toDirectSum

/-- **Non-metrizability / non-Fréchet sharpness**: the countable locally convex direct sum
$\bigoplus_{n \in \mathbb{N}} \mathbb{C}$ is not first-countable, hence neither metrizable nor
Fréchet. -/
theorem not_firstCountableTopology_directSum_nat :
    ¬ FirstCountableTopology DirectSumComplex := by
  intro hfc
  have _ : FirstCountableTopology DirectSumComplex := hfc
  obtain ⟨U, hU⟩ := (𝓝 (0 : DirectSumComplex)).exists_antitone_basis
  have hrad : ∀ n : ℕ, ∃ r : ℝ, 0 < r ∧
      Metric.ball (0 : ℂ) r ⊆ (LocallyConvexDirectSum.lof ℂ (fun _ : ℕ ↦ ℂ) n) ⁻¹' U n := by
    intro n
    have hpre : (LocallyConvexDirectSum.lof ℂ (fun _ : ℕ ↦ ℂ) n) ⁻¹' U n ∈ 𝓝 (0 : ℂ) := by
      have hmem : U n ∈ 𝓝 (0 : DirectSumComplex) := hU.mem n
      have hcont := (LocallyConvexDirectSum.lof ℂ (fun _ : ℕ ↦ ℂ) n).continuous.continuousAt
        (x := (0 : ℂ))
      exact hcont.preimage_mem_nhds (by simpa only [map_zero] using hmem)
    exact Metric.mem_nhds_iff.mp hpre
  classical
  let r : ℕ → ℝ := fun n ↦ Classical.choose (hrad n)
  have hr_pos : ∀ n, 0 < r n := fun n ↦ (Classical.choose_spec (hrad n)).1
  have hr_sub : ∀ n,
      Metric.ball (0 : ℂ) (r n) ⊆ (LocallyConvexDirectSum.lof ℂ (fun _ : ℕ ↦ ℂ) n) ⁻¹' U n :=
    fun n ↦ (Classical.choose_spec (hrad n)).2
  let c : ℕ → ℝ≥0 := fun n ↦ ⟨4 / r n, div_nonneg (by norm_num) (hr_pos n).le⟩
  let q : Seminorm ℂ DirectSumComplex :=
    LocallyConvexDirectSum.directSumSeminorm (fun n ↦ c n • normSeminorm ℂ ℂ)
  have hq_cont : Continuous q := LocallyConvexDirectSum.continuous_directSumSeminorm fun n ↦ by
    have hns : Continuous (normSeminorm ℂ ℂ) := continuous_norm
    exact continuous_const.mul hns
  have hW : q.ball 0 1 ∈ 𝓝 (0 : DirectSumComplex) := q.ball_mem_nhds hq_cont zero_lt_one
  obtain ⟨n, -, hnW⟩ := hU.toHasBasis.mem_iff.mp hW
  let z : ℂ := ((r n / 2 : ℝ) : ℂ)
  have hz_ball : z ∈ Metric.ball (0 : ℂ) (r n) := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos (hr_pos n))]
    linarith [hr_pos n]
  have hxU : LocallyConvexDirectSum.lof ℂ (fun _ : ℕ ↦ ℂ) n z ∈ U n := hr_sub n hz_ball
  have hxW : LocallyConvexDirectSum.lof ℂ (fun _ : ℕ ↦ ℂ) n z ∈ q.ball 0 1 := hnW hxU
  rw [Seminorm.mem_ball_zero] at hxW
  have hq_val : q (LocallyConvexDirectSum.lof ℂ (fun _ : ℕ ↦ ℂ) n z) = 2 := by
    rw [LocallyConvexDirectSum.directSumSeminorm_lof]
    change (4 / r n) * ‖z‖ = 2
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos (hr_pos n))]
    have hrne : r n ≠ 0 := (hr_pos n).ne'
    field_simp [hrne]
    norm_num
  linarith

/-- **Strict nuclear LF-space presentation witness**: $\bigoplus_{n \in \mathbb{N}} \mathbb{C}$
admits a strict LF-space presentation with finite-dimensional nuclear Fréchet steps
`Fin (k + 1) → ℂ`, while failing to be first-countable. -/
theorem directSumComplex_isStrictNuclearLF :
    (∀ k : ℕ, IsNuclearSpace ℂ (∀ _ : Fin (k + 1), ℂ)) ∧
      IsStrictLFSpacePresentation ℂ
        (LocallyConvexDirectSum.natStepEmb ℂ (fun _ : ℕ ↦ ℂ))
        (LocallyConvexDirectSum.natStepIncl ℂ (fun _ : ℕ ↦ ℂ)) ∧
      IsStrictLFSpace ℂ DirectSumComplex ∧
      ¬ FirstCountableTopology DirectSumComplex :=
  have _ : IsFrechetSpace ℂ ℂ := IsFrechetSpace.of_normed
  ⟨fun _ ↦ IsNuclearSpace.of_finiteDimensional,
   LocallyConvexDirectSum.isStrictLFSpacePresentation_nat,
   LocallyConvexDirectSum.isStrictLFSpace_nat,
   not_firstCountableTopology_directSum_nat⟩

/-- The continuous linear projection on $\bigoplus_{n \in \mathbb{N}} \mathbb{C}$ retaining the
even-indexed coordinates and annihilating the odd-indexed coordinates. -/
noncomputable def evenProjectionDirectSum : DirectSumComplex →L[ℂ] DirectSumComplex :=
  LocallyConvexDirectSum.lift ℂ (fun _ : ℕ ↦ ℂ) fun n ↦
    if Even n then LocallyConvexDirectSum.lof ℂ (fun _ : ℕ ↦ ℂ) n else 0

@[simp] theorem evenProjectionDirectSum_lof_of_even {n : ℕ} (hn : Even n) (z : ℂ) :
    evenProjectionDirectSum (LocallyConvexDirectSum.lof ℂ (fun _ : ℕ ↦ ℂ) n z) =
      LocallyConvexDirectSum.lof ℂ (fun _ : ℕ ↦ ℂ) n z := by
  simp [evenProjectionDirectSum, hn]

@[simp] theorem evenProjectionDirectSum_lof_of_not_even {n : ℕ} (hn : ¬ Even n) (z : ℂ) :
    evenProjectionDirectSum (LocallyConvexDirectSum.lof ℂ (fun _ : ℕ ↦ ℂ) n z) = 0 := by
  simp [evenProjectionDirectSum, hn]

/-- `evenProjectionDirectSum` is idempotent. -/
theorem evenProjectionDirectSum_comp_self :
    evenProjectionDirectSum.comp evenProjectionDirectSum = evenProjectionDirectSum := by
  refine directSumComplex_clm_ext fun n z ↦ ?_
  change evenProjectionDirectSum
      (evenProjectionDirectSum (LocallyConvexDirectSum.lof ℂ (fun _ : ℕ ↦ ℂ) n z)) =
    evenProjectionDirectSum (LocallyConvexDirectSum.lof ℂ (fun _ : ℕ ↦ ℂ) n z)
  by_cases hn : Even n
  · rw [evenProjectionDirectSum_lof_of_even hn, evenProjectionDirectSum_lof_of_even hn]
  · rw [evenProjectionDirectSum_lof_of_not_even hn, map_zero]

/-- Continuous linear map embedding $\bigoplus_{n \in \mathbb{N}} \mathbb{C}$ onto the even
coordinates. -/
private noncomputable def evenShiftCLM : DirectSumComplex →L[ℂ] DirectSumComplex :=
  LocallyConvexDirectSum.lift ℂ (fun _ : ℕ ↦ ℂ) fun n ↦
    LocallyConvexDirectSum.lof ℂ (fun _ : ℕ ↦ ℂ) (2 * n)

/-- Continuous linear map extracting the even coordinates `(2 * n ↦ n)` and annihilating odd
coordinates. -/
private noncomputable def evenExtractCLM : DirectSumComplex →L[ℂ] DirectSumComplex :=
  LocallyConvexDirectSum.lift ℂ (fun _ : ℕ ↦ ℂ) fun n ↦
    if Even n then LocallyConvexDirectSum.lof ℂ (fun _ : ℕ ↦ ℂ) (n / 2) else 0

/-- Continuous linear map embedding $\bigoplus_{n \in \mathbb{N}} \mathbb{C}$ onto the odd
coordinates. -/
private noncomputable def oddShiftCLM : DirectSumComplex →L[ℂ] DirectSumComplex :=
  LocallyConvexDirectSum.lift ℂ (fun _ : ℕ ↦ ℂ) fun n ↦
    LocallyConvexDirectSum.lof ℂ (fun _ : ℕ ↦ ℂ) (2 * n + 1)

/-- Continuous linear map extracting the odd coordinates `(2 * n + 1 ↦ n)` and annihilating even
coordinates. -/
private noncomputable def oddExtractCLM : DirectSumComplex →L[ℂ] DirectSumComplex :=
  LocallyConvexDirectSum.lift ℂ (fun _ : ℕ ↦ ℂ) fun n ↦
    if Even n then 0 else LocallyConvexDirectSum.lof ℂ (fun _ : ℕ ↦ ℂ) (n / 2)

private lemma evenExtract_comp_evenShift :
    evenExtractCLM.comp evenShiftCLM = ContinuousLinearMap.id ℂ DirectSumComplex := by
  refine directSumComplex_clm_ext fun n z ↦ ?_
  have hev : Even (2 * n) := even_two_mul n
  simp [evenExtractCLM, evenShiftCLM, hev]

private lemma oddExtract_comp_oddShift :
    oddExtractCLM.comp oddShiftCLM = ContinuousLinearMap.id ℂ DirectSumComplex := by
  refine directSumComplex_clm_ext fun n z ↦ ?_
  have hodd : ¬ Even (2 * n + 1) := by rw [Nat.even_iff]; omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [oddExtractCLM, oddShiftCLM, hodd, hdiv]

private lemma oddShift_comp_oddExtract :
    oddShiftCLM.comp oddExtractCLM =
      ContinuousLinearMap.id ℂ DirectSumComplex - evenProjectionDirectSum := by
  refine directSumComplex_clm_ext fun n z ↦ ?_
  by_cases hn : Even n
  · simp [oddShiftCLM, oddExtractCLM, evenProjectionDirectSum, hn]
  · have hodd : 2 * (n / 2) + 1 = n := by rw [Nat.even_iff] at hn; omega
    simp [oddShiftCLM, oddExtractCLM, evenProjectionDirectSum, hn, hodd]

/-- **Non-Fréchet closed limit-subspace witness**: the even-coordinate subspace
`F = LinearMap.range evenProjectionDirectSum.toLinearMap` is a closed, non-first-countable limit
subspace of $\bigoplus_{n \in \mathbb{N}} \mathbb{C}$ satisfying all four equivalent conditions of
`isLimitSubspace_tfae`. -/
theorem evenSubspace_limitSubspace_witness :
    let F : Submodule ℂ DirectSumComplex := LinearMap.range evenProjectionDirectSum.toLinearMap
    IsClosed (F : Set DirectSumComplex) ∧
      IsLimitSubspace ℂ (LocallyConvexDirectSum.natStepIncl ℂ (fun _ : ℕ ↦ ℂ)) F ∧
      IsStrictLFSpace ℂ F ∧
      IsLFSpace ℂ F ∧
      BornologicalSpace ℂ F ∧
      ¬ FirstCountableTopology F := by
  dsimp only
  have _ : IsFrechetSpace ℂ ℂ := IsFrechetSpace.of_normed
  let F : Submodule ℂ DirectSumComplex := LinearMap.range evenProjectionDirectSum.toLinearMap
  have hpres := LocallyConvexDirectSum.isStrictLFSpacePresentation_nat (𝕜 := ℂ)
    (E := fun _ : ℕ ↦ ℂ)
  obtain ⟨hF_closed, hF_lim⟩ :=
    isLimitSubspace_range_of_isIdempotent hpres evenProjectionDirectSum_comp_self
  have hF_strict : IsStrictLFSpace ℂ F :=
    (isLimitSubspace_iff_isStrictLFSpace hpres hF_closed).mp hF_lim
  have hF_lf : IsLFSpace ℂ F := hF_strict.toIsLFSpace
  have hF_born : BornologicalSpace ℂ F :=
    (isLimitSubspace_iff_bornologicalSpace hpres hF_closed).mp hF_lim
  have hF_not_fc : ¬ FirstCountableTopology F := by
    intro hfcF
    have hmem : ∀ x : DirectSumComplex, evenShiftCLM x ∈ F := fun x ↦ by
      refine ⟨evenShiftCLM x, ?_⟩
      change evenProjectionDirectSum (evenShiftCLM x) = evenShiftCLM x
      have hcomp : evenProjectionDirectSum.comp evenShiftCLM = evenShiftCLM := by
        refine directSumComplex_clm_ext fun n z ↦ ?_
        simp [evenShiftCLM, even_two_mul n]
      exact DFunLike.congr_fun hcomp x
    let emb : DirectSumComplex →L[ℂ] F := evenShiftCLM.codRestrict F hmem
    let ret : F →L[ℂ] DirectSumComplex := evenExtractCLM.comp F.subtypeL
    have hEmb : Topology.IsEmbedding emb :=
      Function.LeftInverse.isEmbedding
        (fun x ↦ DFunLike.congr_fun evenExtract_comp_evenShift x)
        ret.continuous emb.continuous
    have _ : FirstCountableTopology F := hfcF
    exact not_firstCountableTopology_directSum_nat hEmb.isInducing.firstCountableTopology
  exact ⟨hF_closed, hF_lim, hF_strict, hF_lf, hF_born, hF_not_fc⟩

/-- **Non-Fréchet strict nuclear LF quotient lifting witness**: the quotient
`DirectSumComplex ⧸ LinearMap.range evenProjectionDirectSum.toLinearMap` is a non-first-countable
strict LF-space, and every von Neumann bounded subset of the quotient lifts into the image of a
compact subset of `DirectSumComplex`. -/
theorem evenQuotient_strictLF_compact_lifting_witness :
    let F : Submodule ℂ DirectSumComplex := LinearMap.range evenProjectionDirectSum.toLinearMap
    IsStrictLFSpace ℂ (DirectSumComplex ⧸ F) ∧
      ¬ FirstCountableTopology (DirectSumComplex ⧸ F) ∧
      ∀ B : Set (DirectSumComplex ⧸ F), IsVonNBounded ℂ B →
        ∃ K' : Set DirectSumComplex, IsCompact K' ∧ B ⊆ F.mkQ '' K' := by
  dsimp only
  have _ : IsFrechetSpace ℂ ℂ := IsFrechetSpace.of_normed
  let F : Submodule ℂ DirectSumComplex := LinearMap.range evenProjectionDirectSum.toLinearMap
  have hpres := LocallyConvexDirectSum.isStrictLFSpacePresentation_nat (𝕜 := ℂ)
    (E := fun _ : ℕ ↦ ℂ)
  have _ : ∀ k, IsNuclearSpace ℂ (∀ _ : Fin (k + 1), ℂ) :=
    fun _ ↦ IsNuclearSpace.of_finiteDimensional
  have _ : IsStrictLFSpace ℂ DirectSumComplex := LocallyConvexDirectSum.isStrictLFSpace_nat
  have _ : IsLFSpace ℂ DirectSumComplex := IsStrictLFSpace.toIsLFSpace
  have hker : LinearMap.ker oddExtractCLM.toLinearMap = F := by
    ext x
    constructor
    · intro hx
      have hx0 : oddExtractCLM x = 0 := hx
      have hdiff := DFunLike.congr_fun oddShift_comp_oddExtract x
      simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply, hx0,
        map_zero] at hdiff
      exact ⟨x, (sub_eq_zero.mp hdiff.symm).symm⟩
    · rintro ⟨y, rfl⟩
      change oddExtractCLM (evenProjectionDirectSum y) = 0
      have hcomp : oddExtractCLM.comp evenProjectionDirectSum = 0 := by
        refine directSumComplex_clm_ext fun n z ↦ ?_
        by_cases hn : Even n <;> simp [oddExtractCLM, evenProjectionDirectSum, hn]
      exact DFunLike.congr_fun hcomp y
  have hsurj : Surjective oddExtractCLM :=
    Function.RightInverse.surjective (fun x ↦ DFunLike.congr_fun oddExtract_comp_oddShift x)
  let eKer : (DirectSumComplex ⧸ LinearMap.ker oddExtractCLM.toLinearMap) ≃L[ℂ] DirectSumComplex :=
    oddExtractCLM.quotientKerEquivLF hsurj
  have hQ_strict : IsStrictLFSpace ℂ (DirectSumComplex ⧸ F) := by
    rw [← hker]
    exact IsStrictLFSpace.of_continuousLinearEquiv eKer.symm
  have hQ_not_fc : ¬ FirstCountableTopology (DirectSumComplex ⧸ F) := by
    rw [← hker]
    intro hfcQ
    have _ : FirstCountableTopology (DirectSumComplex ⧸ LinearMap.ker oddExtractCLM.toLinearMap) :=
      hfcQ
    exact not_firstCountableTopology_directSum_nat
      eKer.symm.toHomeomorph.isInducing.firstCountableTopology
  exact ⟨hQ_strict, hQ_not_fc, fun B hB ↦
    hpres.exists_isCompact_subset_image_mkQ_of_isNuclear F hB⟩

end DirectSumComplexWitness
