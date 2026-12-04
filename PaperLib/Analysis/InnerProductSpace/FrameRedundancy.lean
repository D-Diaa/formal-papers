/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.ExactSystem

/-!
# Frame Redundancy, Surjective Frame Images, and Optimal Frame Bounds

This module extends `PaperLib.Analysis.InnerProductSpace.ExactSystem`,
`PaperLib.Analysis.InnerProductSpace.MinimalFrame`, and
`PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame` with Christensen's theory of
redundant and essential frame vectors, sharp Riesz-basis bounds under continuous linear
equivalences on nontrivial spaces, surjective operator preservation of frames, and optimal frame
bounds over an arbitrary `RCLike` scalar field `𝕜`:

1. **Riesz bases and surjective operator images of frames**:
   - `ContinuousLinearEquiv.inv_norm_le_apply_le_norm` and
     `ContinuousLinearEquiv.inv_norm_le_adjoint_symm_apply_le_norm`: two-sided vector norm
     bounds for unit vectors under an invertible operator `T : H ≃L[𝕜] H'` and its inverse
     adjoint `(T⁻¹)†`.
   - `InnerProductSpace.IsRieszBasis.map_continuousLinearEquiv_of_nontrivial` and
     `InnerProductSpace.dualFamily_map_continuousLinearEquiv_hilbertBasis`: invertible operators map
     Riesz bases and Hilbert bases on nontrivial spaces to Riesz bases with sharp bounds and
     canonical dual `(T⁻¹)† e_i` (complementing `IsRieszBasis.isRieszBasis_dualFamily` from
     `ExactSystem`).
   - `InnerProductSpace.IsHilbertFrame.comp_surjective` and
     `InnerProductSpace.IsParsevalFrame.comp_coisometry`: bounded surjective operators preserve
     Hilbert frames and co-isometries preserve Parseval frames.
2. **Optimal frame bounds**:
   - `InnerProductSpace.IsHilbertFrame.isHilbertFrame_optimal`,
     `InnerProductSpace.IsHilbertFrame.optimal_bounds_sharp`, and
     `InnerProductSpace.IsHilbertFrame.norm_frameCLM_eq_sq_synthesisCLM`: optimal lower and upper
     frame bounds `‖S_v⁻¹‖⁻¹` and `‖S_v‖` expressed via the frame operator and canonical right
     inverse of synthesis.
3. **Christensen's frame redundancy and exactness criterion**:
   - `InnerProductSpace.IsRedundantVector` and `InnerProductSpace.IsEssentialVector`.
   - `InnerProductSpace.IsHilbertFrame.isRedundantVector_iff_inner_dualFamily_ne_one` and
     `InnerProductSpace.IsHilbertFrame.isEssentialVector_iff_inner_dualFamily_eq_one`: a vector
     `v k` in a frame is redundant iff `⟪v k, S_v⁻¹ (v k)⟫_𝕜 ≠ 1` and essential (incomplete upon
     removal) iff `⟪v k, S_v⁻¹ (v k)⟫_𝕜 = 1`.
   - `InnerProductSpace.IsParsevalFrame.isRedundantVector_iff_norm_ne_one`,
     `InnerProductSpace.IsParsevalFrame.isEssentialVector_iff_norm_eq_one`, and
     `InnerProductSpace.isRieszBasis_iff_isHilbertFrame_and_forall_isEssentialVector`:
     specialization to Parseval frames (`‖v k‖ ≠ 1` vs `‖v k‖ = 1`) and exact-frame equivalence
     for Riesz bases.
4. **Concrete witnesses on `EuclideanSpace ℂ (Fin 2)`**:
   - Redundancy in `mercedesBenzFrame`, redundancy of every vector in an explicit equilateral
     `(3 / 2)`-tight frame on `EuclideanSpace ℂ (Fin 2)` (where `S_v = (3 / 2) • 1` gives
     `⟪v k, S_v⁻¹ (v k)⟫ = 2 / 3 ≠ 1`), essentiality of the standard basis, and coexistence of
     essential and redundant vectors in `(e₀, e₁, 0)`.

## Main declarations

* `ContinuousLinearEquiv.inv_norm_le_apply_le_norm`,
  `ContinuousLinearEquiv.inv_norm_le_adjoint_symm_apply_le_norm`.
* `InnerProductSpace.IsRieszBasis.map_continuousLinearEquiv_of_nontrivial`,
  `InnerProductSpace.dualFamily_map_continuousLinearEquiv_hilbertBasis`,
  `InnerProductSpace.IsHilbertFrame.comp_surjective_of_rightInverse`,
  `InnerProductSpace.IsHilbertFrame.comp_surjective`,
  `InnerProductSpace.IsParsevalFrame.comp_coisometry`.
* `InnerProductSpace.IsHilbertFrame.isHilbertFrame_optimal`,
  `InnerProductSpace.IsHilbertFrame.optimal_bounds_sharp`,
  `InnerProductSpace.IsHilbertFrame.norm_frameCLM_eq_sq_synthesisCLM`,
  `InnerProductSpace.IsHilbertFrame.norm_canonicalRightInverse_sq`.
* `InnerProductSpace.IsRedundantVector`, `InnerProductSpace.IsEssentialVector`,
  `InnerProductSpace.IsEssentialVector.not_isRedundantVector`,
  `InnerProductSpace.IsHilbertFrame.isEssentialVector_iff_not_isRedundantVector`,
  `InnerProductSpace.IsHilbertFrame.re_inner_dualFamily_mem_Icc`,
  `InnerProductSpace.IsHilbertFrame.isHilbertFrame_subtype_ne_of_inner_ne_one`,
  `InnerProductSpace.IsHilbertFrame.isRedundantVector_iff_inner_dualFamily_ne_one`,
  `InnerProductSpace.IsHilbertFrame.isEssentialVector_iff_inner_dualFamily_eq_one`,
  `InnerProductSpace.IsParsevalFrame.isRedundantVector_iff_norm_ne_one`,
  `InnerProductSpace.IsParsevalFrame.isEssentialVector_iff_norm_eq_one`,
  `InnerProductSpace.isRieszBasis_iff_isHilbertFrame_and_forall_isEssentialVector`.
* `InnerProductSpace.exists_isRedundantVector_mercedesBenzFrame`,
  `InnerProductSpace.exists_forall_isRedundantVector_euclideanFinTwo`,
  `InnerProductSpace.isEssentialVector_euclideanBasisFinTwo`,
  `InnerProductSpace.exists_essential_and_redundant_euclideanFinTwo`.
-/

public section

noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

section CLEUnitBounds

/-- For any continuous linear equivalence `T : H ≃L[𝕜] H'` between normed spaces over a
nontrivially normed field and any unit vector `u : H`,
`‖(T.symm : H' →L[𝕜] H)‖⁻¹ ≤ ‖T u‖ ≤ ‖(T : H →L[𝕜] H')‖`. -/
theorem ContinuousLinearEquiv.inv_norm_le_apply_le_norm {𝕜 H H' : Type*}
    [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    [NormedAddCommGroup H'] [NormedSpace 𝕜 H']
    (T : H ≃L[𝕜] H') {u : H} (hu : ‖u‖ = 1) :
    ‖(T.symm : H' →L[𝕜] H)‖⁻¹ ≤ ‖T u‖ ∧ ‖T u‖ ≤ ‖(T : H →L[𝕜] H')‖ := by
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu
    exact zero_ne_one hu
  have hsymm_pos : 0 < ‖(T.symm : H' →L[𝕜] H)‖ := by
    rw [norm_pos_iff]
    intro h0
    have hx0 : T.symm (T u) = 0 := by
      simpa using DFunLike.congr_fun h0 (T u)
    rw [T.symm_apply_apply] at hx0
    exact hu_ne hx0
  refine ⟨?_, ?_⟩
  · have h1 : 1 ≤ ‖(T.symm : H' →L[𝕜] H)‖ * ‖T u‖ := by
      calc 1 = ‖u‖ := hu.symm
        _ = ‖(T.symm : H' →L[𝕜] H) (T u)‖ := by simp
        _ ≤ ‖(T.symm : H' →L[𝕜] H)‖ * ‖T u‖ := (T.symm : H' →L[𝕜] H).le_opNorm (T u)
    exact (inv_le_iff_one_le_mul₀' hsymm_pos).mpr h1
  · calc ‖T u‖ ≤ ‖(T : H →L[𝕜] H')‖ * ‖u‖ := (T : H →L[𝕜] H').le_opNorm u
      _ = ‖(T : H →L[𝕜] H')‖ := by rw [hu, mul_one]

variable {𝕜 H H' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']

/-- For any continuous linear equivalence `T : H ≃L[𝕜] H'` between complete inner product spaces
and any unit vector `u : H`,
`‖(T : H →L[𝕜] H')‖⁻¹ ≤ ‖(T.symm : H' →L[𝕜] H).adjoint u‖ ≤ ‖(T.symm : H' →L[𝕜] H)‖`. -/
theorem ContinuousLinearEquiv.inv_norm_le_adjoint_symm_apply_le_norm
    [CompleteSpace H] [CompleteSpace H'] (T : H ≃L[𝕜] H') {u : H} (hu : ‖u‖ = 1) :
    ‖(T : H →L[𝕜] H')‖⁻¹ ≤ ‖(T.symm : H' →L[𝕜] H).adjoint u‖ ∧
      ‖(T.symm : H' →L[𝕜] H).adjoint u‖ ≤ ‖(T.symm : H' →L[𝕜] H)‖ := by
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu
    exact zero_ne_one hu
  have hT_pos : 0 < ‖(T : H →L[𝕜] H')‖ := by
    rw [norm_pos_iff]
    intro h0
    have hTu : T u = 0 := by simpa using DFunLike.congr_fun h0 u
    exact hu_ne (T.injective (hTu.trans (map_zero T).symm))
  have hadj_comp : (T : H →L[𝕜] H').adjoint.comp (T.symm : H' →L[𝕜] H).adjoint =
      ContinuousLinearMap.id 𝕜 H := by
    rw [← ContinuousLinearMap.adjoint_comp]
    have hcomp : (T.symm : H' →L[𝕜] H).comp (T : H →L[𝕜] H') = ContinuousLinearMap.id 𝕜 H := by
      ext x
      simp
    rw [hcomp, ContinuousLinearMap.adjoint_id]
  refine ⟨?_, ?_⟩
  · have h1 : 1 ≤ ‖(T : H →L[𝕜] H')‖ * ‖(T.symm : H' →L[𝕜] H).adjoint u‖ := by
      calc 1 = ‖u‖ := hu.symm
        _ = ‖(T : H →L[𝕜] H').adjoint ((T.symm : H' →L[𝕜] H).adjoint u)‖ := by
            rw [← comp_apply, hadj_comp, id_apply]
        _ ≤ ‖(T : H →L[𝕜] H').adjoint‖ * ‖(T.symm : H' →L[𝕜] H).adjoint u‖ :=
            (T : H →L[𝕜] H').adjoint.le_opNorm _
        _ = ‖(T : H →L[𝕜] H')‖ * ‖(T.symm : H' →L[𝕜] H).adjoint u‖ := by
            rw [LinearIsometryEquiv.norm_map]
    exact (inv_le_iff_one_le_mul₀' hT_pos).mpr h1
  · calc ‖(T.symm : H' →L[𝕜] H).adjoint u‖
        ≤ ‖(T.symm : H' →L[𝕜] H).adjoint‖ * ‖u‖ :=
          (T.symm : H' →L[𝕜] H).adjoint.le_opNorm u
      _ = ‖(T.symm : H' →L[𝕜] H)‖ := by rw [LinearIsometryEquiv.norm_map, hu, mul_one]

end CLEUnitBounds

namespace InnerProductSpace

/-! ### Section 1: Riesz Bases and Surjective Frame Images -/

section SurjectiveImages

variable {𝕜 H H' ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']

/-- A continuous linear equivalence `T : H ≃L[𝕜] H'` on a nontrivial inner product space maps
any `(A, B)`-Riesz basis `v` to an
`(A * ‖(T.symm : H' →L[𝕜] H)‖⁻¹ ^ 2, B * ‖(T : H →L[𝕜] H')‖ ^ 2)`-Riesz basis. -/
theorem IsRieszBasis.map_continuousLinearEquiv_of_nontrivial [Nontrivial H] {v : ι → H} {A B : ℝ}
    (hb : IsRieszBasis 𝕜 v A B) (T : H ≃L[𝕜] H') :
    IsRieszBasis 𝕜 (fun i ↦ T (v i))
      (A * ‖(T.symm : H' →L[𝕜] H)‖⁻¹ ^ 2) (B * ‖(T : H →L[𝕜] H')‖ ^ 2) := by
  have hT_pos : 0 < ‖(T : H →L[𝕜] H')‖ := by
    rw [norm_pos_iff]
    intro h0
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have hTx : T x = 0 := by simpa using DFunLike.congr_fun h0 x
    exact hx (T.injective (hTx.trans (map_zero T).symm))
  have hTsymm_pos : 0 < ‖(T.symm : H' →L[𝕜] H)‖ := by
    rw [norm_pos_iff]
    intro h0
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have hTx : T.symm (T x) = 0 := by simpa using DFunLike.congr_fun h0 (T x)
    rw [T.symm_apply_apply] at hTx
    exact hx hTx
  have h1_le : (1 : ℝ) ≤ ‖(T.symm : H' →L[𝕜] H)‖ * ‖(T : H →L[𝕜] H')‖ := by
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hle : ‖x‖ ≤ ‖(T.symm : H' →L[𝕜] H)‖ * (‖(T : H →L[𝕜] H')‖ * ‖x‖) := by
      calc ‖x‖ = ‖(T.symm : H' →L[𝕜] H) (T x)‖ := by simp
        _ ≤ ‖(T.symm : H' →L[𝕜] H)‖ * ‖T x‖ := (T.symm : H' →L[𝕜] H).le_opNorm _
        _ ≤ ‖(T.symm : H' →L[𝕜] H)‖ * (‖(T : H →L[𝕜] H')‖ * ‖x‖) := by
            gcongr; exact (T : H →L[𝕜] H').le_opNorm x
    exact le_of_mul_le_mul_right (by linarith) hx_pos
  have hinv_le : ‖(T.symm : H' →L[𝕜] H)‖⁻¹ ≤ ‖(T : H →L[𝕜] H')‖ :=
    (inv_le_iff_one_le_mul₀' hTsymm_pos).mpr h1_le
  obtain ⟨hr, hd⟩ := isRieszBasis_iff.mp hb
  obtain ⟨hA, hAB, _⟩ := isRieszSequence_iff.mp hr
  have hB0 : 0 ≤ B := hA.le.trans hAB
  have hA' : 0 < A * ‖(T.symm : H' →L[𝕜] H)‖⁻¹ ^ 2 := by positivity
  have hAB' : A * ‖(T.symm : H' →L[𝕜] H)‖⁻¹ ^ 2 ≤ B * ‖(T : H →L[𝕜] H')‖ ^ 2 := by
    gcongr
  refine isRieszBasis_iff.mpr ⟨isRieszSequence_iff_finset.mpr ⟨hA', hAB', fun s c ↦ ?_⟩, ?_⟩
  · have hsum : ∑ i ∈ s, c i • T (v i) = T (∑ i ∈ s, c i • v i) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]
    rw [hsum]
    have hlow : A * ‖(T.symm : H' →L[𝕜] H)‖⁻¹ ^ 2 * ∑ i ∈ s, ‖c i‖ ^ 2 ≤
        ‖T (∑ i ∈ s, c i • v i)‖ ^ 2 := by
      have hsub : ‖∑ i ∈ s, c i • v i‖ ≤
          ‖(T.symm : H' →L[𝕜] H)‖ * ‖T (∑ i ∈ s, c i • v i)‖ := by
        calc ‖∑ i ∈ s, c i • v i‖ = ‖(T.symm : H' →L[𝕜] H) (T (∑ i ∈ s, c i • v i))‖ := by simp
          _ ≤ ‖(T.symm : H' →L[𝕜] H)‖ * ‖T (∑ i ∈ s, c i • v i)‖ :=
              (T.symm : H' →L[𝕜] H).le_opNorm _
      have hsq : ‖(T.symm : H' →L[𝕜] H)‖⁻¹ ^ 2 * ‖∑ i ∈ s, c i • v i‖ ^ 2 ≤
          ‖T (∑ i ∈ s, c i • v i)‖ ^ 2 := by
        have h1 : ‖(T.symm : H' →L[𝕜] H)‖⁻¹ * ‖∑ i ∈ s, c i • v i‖ ≤
            ‖T (∑ i ∈ s, c i • v i)‖ := (inv_mul_le_iff₀ hTsymm_pos).mpr hsub
        simpa [mul_pow] using pow_le_pow_left₀ (by positivity) h1 2
      calc A * ‖(T.symm : H' →L[𝕜] H)‖⁻¹ ^ 2 * ∑ i ∈ s, ‖c i‖ ^ 2
          = ‖(T.symm : H' →L[𝕜] H)‖⁻¹ ^ 2 * (A * ∑ i ∈ s, ‖c i‖ ^ 2) := by ring
        _ ≤ ‖(T.symm : H' →L[𝕜] H)‖⁻¹ ^ 2 * ‖∑ i ∈ s, c i • v i‖ ^ 2 := by
            gcongr; exact hr.le_norm_sum_sq s c
        _ ≤ ‖T (∑ i ∈ s, c i • v i)‖ ^ 2 := hsq
    have hhi : ‖T (∑ i ∈ s, c i • v i)‖ ^ 2 ≤
        B * ‖(T : H →L[𝕜] H')‖ ^ 2 * ∑ i ∈ s, ‖c i‖ ^ 2 := by
      have hnorm : ‖T (∑ i ∈ s, c i • v i)‖ ≤ ‖(T : H →L[𝕜] H')‖ * ‖∑ i ∈ s, c i • v i‖ :=
        (T : H →L[𝕜] H').le_opNorm _
      have hsq : ‖T (∑ i ∈ s, c i • v i)‖ ^ 2 ≤
          ‖(T : H →L[𝕜] H')‖ ^ 2 * ‖∑ i ∈ s, c i • v i‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      calc ‖T (∑ i ∈ s, c i • v i)‖ ^ 2
          ≤ ‖(T : H →L[𝕜] H')‖ ^ 2 * ‖∑ i ∈ s, c i • v i‖ ^ 2 := hsq
        _ ≤ ‖(T : H →L[𝕜] H')‖ ^ 2 * (B * ∑ i ∈ s, ‖c i‖ ^ 2) := by
            gcongr; exact hr.norm_sum_sq_le s c
        _ = B * ‖(T : H →L[𝕜] H')‖ ^ 2 * ∑ i ∈ s, ‖c i‖ ^ 2 := by ring
    exact ⟨hlow, hhi⟩
  · rw [Metric.dense_iff]
    intro y ε hε
    have hcont : ContinuousAt T (T.symm y) := T.continuous.continuousAt
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont ε hε
    obtain ⟨x, hx_dist, hx_span⟩ := Metric.dense_iff.mp hd (T.symm y) δ hδ
    refine ⟨T x, ?_, ?_⟩
    · simpa [T.apply_symm_apply] using hδ_ball hx_dist
    · refine Submodule.span_induction (fun z ⟨i, hz⟩ ↦ hz ▸ Submodule.subset_span ⟨i, rfl⟩)
        (by simp) (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun c a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hx_span

/-- For a `HilbertBasis` `b` and `T : H ≃L[𝕜] H'` on complete Hilbert spaces (`[Nontrivial H]`),
the canonical dual family of the Riesz basis `i ↦ T (b i)` is
`i ↦ (T.symm : H' →L[𝕜] H).adjoint (b i)`. -/
theorem dualFamily_map_continuousLinearEquiv_hilbertBasis [CompleteSpace H] [CompleteSpace H']
    [Nontrivial H] (b : HilbertBasis ι 𝕜 H) (T : H ≃L[𝕜] H') :
    (b.isRieszBasis.map_continuousLinearEquiv_of_nontrivial T).isHilbertFrame.dualFamily =
      fun i ↦ (T.symm : H' →L[𝕜] H).adjoint (b i) := by
  classical
  refine ((b.isRieszBasis.map_continuousLinearEquiv_of_nontrivial T).eq_dualFamily_of_biorthogonal
    fun i j ↦ ?_).symm
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪b i, T.symm (T (b j))⟫_𝕜 = if i = j then 1 else 0
  rw [T.symm_apply_apply]
  by_cases hij : i = j
  · subst hij; rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
  · rw [b.orthonormal.2 hij]; simp [hij]

/-- If `v` is an `(A, B)`-Hilbert frame and `T : H →L[𝕜] H'` admits a bounded right inverse
`R : H' →L[𝕜] H` (`T ∘L R = 1`) on `[Nontrivial H']`, then `i ↦ T (v i)` is an
`(A * ‖R‖⁻¹ ^ 2, B * ‖T‖ ^ 2)`-Hilbert frame. -/
theorem IsHilbertFrame.comp_surjective_of_rightInverse [CompleteSpace H] [CompleteSpace H']
    [Nontrivial H'] {v : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 v A B) (T : H →L[𝕜] H')
    (R : H' →L[𝕜] H) (hTR : T.comp R = ContinuousLinearMap.id 𝕜 H') :
    IsHilbertFrame 𝕜 (fun i ↦ T (v i)) (A * ‖R‖⁻¹ ^ 2) (B * ‖T‖ ^ 2) := by
  have hR_pos : 0 < ‖R‖ := by
    rw [norm_pos_iff]
    intro h0
    obtain ⟨y, hy⟩ := exists_ne (0 : H')
    have hRy : T (R y) = y := DFunLike.congr_fun hTR y
    rw [h0, zero_apply, map_zero] at hRy
    exact hy hRy.symm
  have hT_pos : 0 < ‖T‖ := by
    rw [norm_pos_iff]
    intro h0
    obtain ⟨y, hy⟩ := exists_ne (0 : H')
    have hRy : T (R y) = y := DFunLike.congr_fun hTR y
    rw [h0, zero_apply] at hRy
    exact hy hRy.symm
  have h1_le : (1 : ℝ) ≤ ‖R‖ * ‖T‖ := by
    obtain ⟨y, hy⟩ := exists_ne (0 : H')
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hle : ‖y‖ ≤ ‖T‖ * (‖R‖ * ‖y‖) := by
      calc ‖y‖ = ‖T (R y)‖ := by rw [← comp_apply, hTR, id_apply]
        _ ≤ ‖T‖ * ‖R y‖ := T.le_opNorm _
        _ ≤ ‖T‖ * (‖R‖ * ‖y‖) := by gcongr; exact R.le_opNorm y
    exact le_of_mul_le_mul_right (by linarith) hy_pos
  have hinv_le : ‖R‖⁻¹ ≤ ‖T‖ := (inv_le_iff_one_le_mul₀' hR_pos).mpr h1_le
  obtain ⟨hA, hAB, hframe⟩ := isHilbertFrame_iff.mp hf
  have hB0 : 0 ≤ B := hA.le.trans hAB
  have hA' : 0 < A * ‖R‖⁻¹ ^ 2 := by positivity
  have hAB' : A * ‖R‖⁻¹ ^ 2 ≤ B * ‖T‖ ^ 2 := by gcongr
  refine isHilbertFrame_iff.mpr ⟨hA', hAB', fun y ↦ ?_⟩
  have hinner : ∀ i : ι, ⟪T (v i), y⟫_𝕜 = ⟪v i, T.adjoint y⟫_𝕜 := fun i ↦
    (T.adjoint_inner_right (v i) y).symm
  simp_rw [hinner]
  refine ⟨(hframe (T.adjoint y)).1, ?_, ?_⟩
  · have hlow_R : ‖R‖⁻¹ * ‖y‖ ≤ ‖T.adjoint y‖ := by
      have hadj : R.adjoint.comp T.adjoint = ContinuousLinearMap.id 𝕜 H' := by
        rw [← ContinuousLinearMap.adjoint_comp, hTR, ContinuousLinearMap.adjoint_id]
      have hle : ‖y‖ ≤ ‖R‖ * ‖T.adjoint y‖ := by
        calc ‖y‖ = ‖R.adjoint (T.adjoint y)‖ := by
              rw [← comp_apply, hadj, id_apply]
          _ ≤ ‖R.adjoint‖ * ‖T.adjoint y‖ := R.adjoint.le_opNorm _
          _ = ‖R‖ * ‖T.adjoint y‖ := by rw [LinearIsometryEquiv.norm_map]
      exact (inv_mul_le_iff₀ hR_pos).mpr hle
    have hsq_R : ‖R‖⁻¹ ^ 2 * ‖y‖ ^ 2 ≤ ‖T.adjoint y‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hlow_R 2
    calc A * ‖R‖⁻¹ ^ 2 * ‖y‖ ^ 2 = A * (‖R‖⁻¹ ^ 2 * ‖y‖ ^ 2) := by ring
      _ ≤ A * ‖T.adjoint y‖ ^ 2 := by gcongr
      _ ≤ ∑' i, ‖⟪v i, T.adjoint y⟫_𝕜‖ ^ 2 := (hframe (T.adjoint y)).2.1
  · have hhi_T : ‖T.adjoint y‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖y‖ ^ 2 := by
      have hle : ‖T.adjoint y‖ ≤ ‖T‖ * ‖y‖ := by
        simpa [LinearIsometryEquiv.norm_map] using T.adjoint.le_opNorm y
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2
    calc ∑' i, ‖⟪v i, T.adjoint y⟫_𝕜‖ ^ 2 ≤ B * ‖T.adjoint y‖ ^ 2 := (hframe (T.adjoint y)).2.2
      _ ≤ B * (‖T‖ ^ 2 * ‖y‖ ^ 2) := by gcongr
      _ = B * ‖T‖ ^ 2 * ‖y‖ ^ 2 := by ring

/-- Every surjective bounded linear operator `T : H →L[𝕜] H'` between complete Hilbert spaces
admits a bounded right inverse `R : H' →L[𝕜] H` (`T ∘L R = 1`). -/
theorem exists_rightInverse_of_surjective [CompleteSpace H] [CompleteSpace H']
    {T : H →L[𝕜] H'} (hT : Function.Surjective T) :
    ∃ R : H' →L[𝕜] H, T.comp R = ContinuousLinearMap.id 𝕜 H' := by
  have : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  have : CompleteSpace T.kerᗮ := (Submodule.isClosed_orthogonal T.ker).completeSpace_coe
  let T₀ : T.kerᗮ →L[𝕜] H' := T.comp T.kerᗮ.subtypeL
  have hker0 : T₀.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨x, hx⟩ hTx
    have hxker : x ∈ T.ker := hTx
    exact Subtype.ext (inner_self_eq_zero.mp (hx x hxker))
  have hrange0 : T₀.range = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    obtain ⟨x, rfl⟩ := hT y
    let xperp : T.kerᗮ := ⟨T.kerᗮ.starProjection x, Submodule.starProjection_apply_mem _ _⟩
    refine ⟨xperp, ?_⟩
    have hdiff : x - (xperp : H) ∈ T.ker := by
      have heq : x - T.kerᗮ.starProjection x = T.ker.starProjection x := by
        rw [Submodule.starProjection_orthogonal, sub_apply, id_apply, sub_sub_cancel]
      change x - (T.kerᗮ.starProjection x : H) ∈ T.ker
      rw [heq]
      exact Submodule.starProjection_apply_mem _ _
    have hzero : T (x - (xperp : H)) = 0 := hdiff
    rw [map_sub, sub_eq_zero] at hzero
    exact hzero.symm
  let E : T.kerᗮ ≃L[𝕜] H' := ContinuousLinearEquiv.ofBijective T₀ hker0 hrange0
  refine ⟨T.kerᗮ.subtypeL.comp (E.symm : H' →L[𝕜] T.kerᗮ), ?_⟩
  ext y
  change T₀ (E.symm y) = y
  exact E.apply_symm_apply y

/-- Every surjective bounded linear operator `T : H →L[𝕜] H'` maps an `(A, B)`-Hilbert frame
to a Hilbert frame. -/
theorem IsHilbertFrame.comp_surjective [CompleteSpace H] [CompleteSpace H']
    {v : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 v A B) {T : H →L[𝕜] H'}
    (hT : Function.Surjective T) :
    ∃ A' B' : ℝ, IsHilbertFrame 𝕜 (fun i ↦ T (v i)) A' B' := by
  rcases subsingleton_or_nontrivial H' with _ | _
  · refine ⟨1, 1, isHilbertFrame_iff.mpr ⟨zero_lt_one, le_rfl, fun y ↦ ?_⟩⟩
    have hy : y = 0 := Subsingleton.elim y 0
    subst hy
    have hzero : (fun i : ι ↦ ‖⟪T (v i), (0 : H')⟫_𝕜‖ ^ 2) = 0 := by
      ext i
      simp
    refine ⟨?_, ?_, ?_⟩
    · rw [hzero]; exact summable_zero
    · simp
    · simp
  · obtain ⟨R, hTR⟩ := exists_rightInverse_of_surjective hT
    exact ⟨_, _, hf.comp_surjective_of_rightInverse T R hTR⟩

/-- Every co-isometry `T : H →L[𝕜] H'` (`T ∘L T† = 1`) maps a Parseval frame to a Parseval frame. -/
theorem IsParsevalFrame.comp_coisometry [CompleteSpace H] [CompleteSpace H']
    {v : ι → H} (hf : IsParsevalFrame 𝕜 v) {T : H →L[𝕜] H'}
    (hT : T.comp T.adjoint = ContinuousLinearMap.id 𝕜 H') :
    IsParsevalFrame 𝕜 (fun i ↦ T (v i)) := by
  refine isParsevalFrame_iff.mpr (isHilbertFrame_iff.mpr ⟨zero_lt_one, le_rfl, fun y ↦ ?_⟩)
  have hinner : ∀ i : ι, ⟪T (v i), y⟫_𝕜 = ⟪v i, T.adjoint y⟫_𝕜 := fun i ↦
    (T.adjoint_inner_right (v i) y).symm
  simp_rw [hinner]
  have hy_norm : ‖T.adjoint y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [← RCLike.ofReal_inj (K := 𝕜)]
    push_cast
    rw [← inner_self_eq_norm_sq_to_K, ← inner_self_eq_norm_sq_to_K,
      T.adjoint_inner_left, ← comp_apply, hT, id_apply]
  have hv := (isHilbertFrame_iff.mp (isParsevalFrame_iff.mp hf)).2.2 (T.adjoint y)
  rw [one_mul, hy_norm] at hv
  simpa [one_mul] using hv

end SurjectiveImages

/-! ### Section 2: Optimal Frame Bounds -/

section OptimalBounds

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private lemma isPositive_re_inner_cauchy_schwarz {P : H →L[𝕜] H}
    (hP : ContinuousLinearMap.IsPositive P) {C : ℝ} (hC : 0 ≤ C)
    (hre : ∀ z : H, RCLike.re ⟪P z, z⟫_𝕜 ≤ C * ‖z‖ ^ 2) (x y : H) :
    ‖⟪P x, y⟫_𝕜‖ ≤ C * ‖x‖ * ‖y‖ := by
  by_cases h0 : ‖⟪P x, y⟫_𝕜‖ = 0
  · rw [h0]; positivity
  have hpos : 0 < ‖⟪P x, y⟫_𝕜‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  have hx0 : 0 < ‖x‖ := by
    by_contra hx
    have hx' : x = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hx) (norm_nonneg x))
    subst hx'; simp at h0
  have hy0 : 0 < ‖y‖ := by
    by_contra hy
    have hy' : y = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hy) (norm_nonneg y))
    subst hy'; simp at h0
  let α : ℝ := ‖⟪P x, y⟫_𝕜‖
  let u : 𝕜 := (α : 𝕜)⁻¹ * starRingEnd 𝕜 ⟪P x, y⟫_𝕜
  have hu_mul : u * ⟪P x, y⟫_𝕜 = (α : 𝕜) := by
    dsimp only [u, α]
    rw [mul_assoc, RCLike.conj_mul, ← RCLike.ofReal_pow, sq, RCLike.ofReal_mul,
      inv_mul_cancel_left₀ (RCLike.ofReal_ne_zero.mpr hpos.ne')]
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u, α]
    rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos, RCLike.norm_conj,
      inv_mul_cancel₀ hpos.ne']
  let y' : H := u • y
  have hy'_norm : ‖y'‖ = ‖y‖ := by rw [norm_smul, hu_norm, one_mul]
  have hPxy' : ⟪P x, y'⟫_𝕜 = (α : 𝕜) := by
    rw [inner_smul_right, hu_mul]
  have hPy'x : ⟪P y', x⟫_𝕜 = (α : 𝕜) := by
    have hsym : ⟪x, P y'⟫_𝕜 = ⟪P x, y'⟫_𝕜 := (hP.isSelfAdjoint.isSymmetric x y').symm
    rw [← inner_conj_symm, hsym, hPxy', RCLike.conj_ofReal]
  let z : H := (‖y‖ : 𝕜) • x - (‖x‖ : 𝕜) • y'
  have hnonneg : 0 ≤ RCLike.re ⟪P z, z⟫_𝕜 := hP.re_inner_nonneg_left z
  have hupper_x : RCLike.re ⟪P x, x⟫_𝕜 ≤ C * ‖x‖ ^ 2 := hre x
  have hupper_y : RCLike.re ⟪P y', y'⟫_𝕜 ≤ C * ‖y‖ ^ 2 := by
    simpa [hy'_norm] using hre y'
  have hquad : RCLike.re ⟪P z, z⟫_𝕜 =
      ‖y‖ ^ 2 * RCLike.re ⟪P x, x⟫_𝕜 - 2 * ‖x‖ * ‖y‖ * α +
        ‖x‖ ^ 2 * RCLike.re ⟪P y', y'⟫_𝕜 := by
    simp only [z, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, RCLike.conj_ofReal, hPxy', hPy'x, RCLike.ofReal_re,
      RCLike.re_ofReal_mul]
    ring
  have hineq : 0 ≤ 2 * ‖x‖ * ‖y‖ * (C * ‖x‖ * ‖y‖ - α) := by
    have h1 : ‖y‖ ^ 2 * RCLike.re ⟪P x, x⟫_𝕜 ≤ ‖y‖ ^ 2 * (C * ‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hupper_x (sq_nonneg _)
    have h2 : ‖x‖ ^ 2 * RCLike.re ⟪P y', y'⟫_𝕜 ≤ ‖x‖ ^ 2 * (C * ‖y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hupper_y (sq_nonneg _)
    linarith
  have hdiv : 0 ≤ C * ‖x‖ * ‖y‖ - α :=
    nonneg_of_mul_nonneg_right hineq (by positivity)
  linarith

private lemma opNorm_le_of_isPositive_re_inner_le {P : H →L[𝕜] H}
    (hP : ContinuousLinearMap.IsPositive P) {C : ℝ} (hC : 0 ≤ C)
    (hre : ∀ x : H, RCLike.re ⟪P x, x⟫_𝕜 ≤ C * ‖x‖ ^ 2) : ‖P‖ ≤ C := by
  refine opNorm_le_bound P hC fun x ↦ ?_
  by_cases hPx : P x = 0
  · rw [hPx, norm_zero]; positivity
  have hcs := isPositive_re_inner_cauchy_schwarz hP hC hre x (P x)
  rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.norm_ofReal,
    abs_of_nonneg (sq_nonneg _), sq] at hcs
  exact le_of_mul_le_mul_right hcs (norm_pos_iff.mpr hPx)

private lemma eq_zero_of_isSelfAdjoint_forall_re_inner_zero {P : H →L[𝕜] H}
    (hP : IsSelfAdjoint P) (hre : ∀ x : H, RCLike.re ⟪P x, x⟫_𝕜 = 0) : P = 0 := by
  have hpos : ContinuousLinearMap.IsPositive P :=
    ContinuousLinearMap.isPositive_def'.mpr ⟨hP, fun x ↦ (hre x).ge⟩
  exact norm_eq_zero.mp (le_antisymm
    (opNorm_le_of_isPositive_re_inner_le hpos le_rfl fun x ↦ by simp [hre x]) (norm_nonneg P))

private lemma isPositive_norm_sq_le_opNorm_mul_re_inner {Q : H →L[𝕜] H}
    (hQ : ContinuousLinearMap.IsPositive Q) (y : H) :
    ‖Q y‖ ^ 2 ≤ ‖Q‖ * RCLike.re ⟪Q y, y⟫_𝕜 := by
  by_cases hQn : ‖Q‖ = 0
  · have hQ0 : Q = 0 := norm_eq_zero.mp hQn
    simp [hQ0]
  have hQ_pos : 0 < ‖Q‖ := lt_of_le_of_ne (norm_nonneg Q) (Ne.symm hQn)
  let r : ℝ := ‖Q‖⁻¹
  have hnonneg : 0 ≤ RCLike.re ⟪Q (y - (r : 𝕜) • Q y), y - (r : 𝕜) • Q y⟫_𝕜 :=
    hQ.re_inner_nonneg_left _
  have hsymm : RCLike.re ⟪Q (Q y), y⟫_𝕜 = ‖Q y‖ ^ 2 := by
    have hsym : ⟪y, Q (Q y)⟫_𝕜 = ⟪Q y, Q y⟫_𝕜 := (hQ.isSelfAdjoint.isSymmetric y (Q y)).symm
    rw [← inner_conj_symm, hsym, inner_self_eq_norm_sq_to_K]
    simp
  have hsymm2 : RCLike.re ⟪Q y, Q y⟫_𝕜 = ‖Q y‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  have hquad : RCLike.re ⟪Q (y - (r : 𝕜) • Q y), y - (r : 𝕜) • Q y⟫_𝕜 =
      RCLike.re ⟪Q y, y⟫_𝕜 - 2 * r * ‖Q y‖ ^ 2 + r ^ 2 * RCLike.re ⟪Q (Q y), Q y⟫_𝕜 := by
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, RCLike.conj_ofReal, mul_sub, RCLike.re_ofReal_mul, ← mul_assoc, ← sq]
    rw [← RCLike.ofReal_pow, RCLike.re_ofReal_mul, hsymm, hsymm2]
    ring
  have hupper : RCLike.re ⟪Q (Q y), Q y⟫_𝕜 ≤ ‖Q‖ * ‖Q y‖ ^ 2 := by
    refine (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    simpa [sq, mul_assoc] using mul_le_mul_of_nonneg_right (Q.le_opNorm (Q y)) (norm_nonneg (Q y))
  have hr2 : r ^ 2 * (‖Q‖ * ‖Q y‖ ^ 2) = r * ‖Q y‖ ^ 2 := by
    dsimp only [r]
    rw [sq, mul_assoc, inv_mul_cancel_left₀ hQ_pos.ne']
  have hstep : 0 ≤ RCLike.re ⟪Q y, y⟫_𝕜 - r * ‖Q y‖ ^ 2 := by
    nlinarith [sq_nonneg r]
  have hle : r * ‖Q y‖ ^ 2 ≤ RCLike.re ⟪Q y, y⟫_𝕜 := sub_nonneg.mp hstep
  exact (inv_mul_le_iff₀ hQ_pos).mp hle

/-- **Optimal frame bounds (Christensen Proposition 5.4.4).** For an `(A, B)`-Hilbert frame `v`
on a nontrivial complete Hilbert space `H`, `‖S_v⁻¹‖⁻¹` and `‖S_v‖` are valid frame bounds. -/
theorem IsHilbertFrame.isHilbertFrame_optimal [Nontrivial H] {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) :
    IsHilbertFrame 𝕜 v ‖(hf.frameEquiv.symm : H →L[𝕜] H)‖⁻¹ ‖hf.isBesselFamily.frameCLM‖ := by
  have hSinv_pos_norm : 0 < ‖(hf.frameEquiv.symm : H →L[𝕜] H)‖ := by
    rw [norm_pos_iff]
    intro h0
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have heq := hf.frameCLM_frameEquiv_symm x
    rw [show hf.frameEquiv.symm x = 0 from by simpa using DFunLike.congr_fun h0 x, map_zero] at heq
    exact hx heq.symm
  have h1_le : (1 : ℝ) ≤ ‖(hf.frameEquiv.symm : H →L[𝕜] H)‖ * ‖hf.isBesselFamily.frameCLM‖ := by
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hle : ‖x‖ ≤ ‖(hf.frameEquiv.symm : H →L[𝕜] H)‖ *
        (‖hf.isBesselFamily.frameCLM‖ * ‖x‖) := by
      calc ‖x‖ = ‖(hf.frameEquiv.symm : H →L[𝕜] H) (hf.isBesselFamily.frameCLM x)‖ := by
              rw [ContinuousLinearEquiv.coe_coe, hf.frameEquiv_symm_frameCLM]
        _ ≤ ‖(hf.frameEquiv.symm : H →L[𝕜] H)‖ * ‖hf.isBesselFamily.frameCLM x‖ :=
            (hf.frameEquiv.symm : H →L[𝕜] H).le_opNorm _
        _ ≤ ‖(hf.frameEquiv.symm : H →L[𝕜] H)‖ * (‖hf.isBesselFamily.frameCLM‖ * ‖x‖) := by
            gcongr; exact hf.isBesselFamily.frameCLM.le_opNorm x
    exact le_of_mul_le_mul_right (by linarith) hx_pos
  have hopt_le : ‖(hf.frameEquiv.symm : H →L[𝕜] H)‖⁻¹ ≤ ‖hf.isBesselFamily.frameCLM‖ :=
    (inv_le_iff_one_le_mul₀' hSinv_pos_norm).mpr h1_le
  refine isHilbertFrame_iff.mpr ⟨inv_pos.mpr hSinv_pos_norm, hopt_le, fun x ↦ ?_⟩
  refine ⟨hf.isBesselFamily.summable x, ?_, ?_⟩
  · have hcs := isPositive_norm_sq_le_opNorm_mul_re_inner hf.isPositive_frameEquiv_symm
      (hf.isBesselFamily.frameCLM x)
    rw [ContinuousLinearEquiv.coe_coe, hf.frameEquiv_symm_frameCLM, inner_re_symm,
      hf.isBesselFamily.re_inner_frameCLM_self] at hcs
    exact (inv_mul_le_iff₀ hSinv_pos_norm).mpr hcs
  · rw [← hf.isBesselFamily.re_inner_frameCLM_self x]
    calc RCLike.re ⟪hf.isBesselFamily.frameCLM x, x⟫_𝕜
        ≤ ‖⟪hf.isBesselFamily.frameCLM x, x⟫_𝕜‖ := RCLike.re_le_norm _
      _ ≤ ‖hf.isBesselFamily.frameCLM x‖ * ‖x‖ := norm_inner_le_norm _ _
      _ ≤ (‖hf.isBesselFamily.frameCLM‖ * ‖x‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (hf.isBesselFamily.frameCLM.le_opNorm x) (norm_nonneg x)
      _ = ‖hf.isBesselFamily.frameCLM‖ * ‖x‖ ^ 2 := by ring

/-- Sharpness of the optimal frame bounds: for any `(A', B')`-Hilbert frame realization of `v`,
`A' ≤ ‖S_v⁻¹‖⁻¹` and `‖S_v‖ ≤ B'`. -/
theorem IsHilbertFrame.optimal_bounds_sharp [Nontrivial H] {v : ι → H} {A B A' B' : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (hf' : IsHilbertFrame 𝕜 v A' B') :
    A' ≤ ‖(hf.frameEquiv.symm : H →L[𝕜] H)‖⁻¹ ∧ ‖hf.isBesselFamily.frameCLM‖ ≤ B' := by
  have hSinv_pos_norm : 0 < ‖(hf.frameEquiv.symm : H →L[𝕜] H)‖ := by
    rw [norm_pos_iff]
    intro h0
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have heq := hf.frameCLM_frameEquiv_symm x
    rw [show hf.frameEquiv.symm x = 0 from by simpa using DFunLike.congr_fun h0 x, map_zero] at heq
    exact hx heq.symm
  obtain ⟨hA', hAB', hframe'⟩ := isHilbertFrame_iff.mp hf'
  have hupper : ‖hf.isBesselFamily.frameCLM‖ ≤ B' := by
    refine opNorm_le_of_isPositive_re_inner_le hf.isBesselFamily.isPositive_frameCLM
      (hA'.le.trans hAB') fun x ↦ ?_
    rw [hf.isBesselFamily.re_inner_frameCLM_self x]
    exact (hframe' x).2.2
  have hSinv_le : ‖(hf.frameEquiv.symm : H →L[𝕜] H)‖ ≤ A'⁻¹ := by
    refine opNorm_le_of_isPositive_re_inner_le hf.isPositive_frameEquiv_symm
      (inv_nonneg.mpr hA'.le) fun x ↦ ?_
    have hy := (hframe' (hf.frameEquiv.symm x)).2.1
    have hre_y : (∑' i, ‖⟪v i, hf.frameEquiv.symm x⟫_𝕜‖ ^ 2) =
        RCLike.re ⟪hf.frameEquiv.symm x, x⟫_𝕜 := by
      rw [← hf.isBesselFamily.re_inner_frameCLM_self, hf.frameCLM_frameEquiv_symm, inner_re_symm]
    rw [hre_y] at hy
    have h1 : A' * ‖hf.frameEquiv.symm x‖ ^ 2 ≤ ‖x‖ * ‖hf.frameEquiv.symm x‖ :=
      hy.trans (((RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)).trans_eq (mul_comm _ _))
    have h2 : ‖hf.frameEquiv.symm x‖ ≤ A'⁻¹ * ‖x‖ := by
      by_cases hy0 : hf.frameEquiv.symm x = 0
      · rw [hy0, norm_zero]; positivity [hA']
      · have hmul : A' * ‖hf.frameEquiv.symm x‖ ≤ ‖x‖ :=
          le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using h1) (norm_pos_iff.mpr hy0)
        exact (le_inv_mul_iff₀ hA').mpr hmul
    calc RCLike.re ⟪hf.frameEquiv.symm x, x⟫_𝕜
        ≤ ‖hf.frameEquiv.symm x‖ * ‖x‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ (A'⁻¹ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg x)
      _ = A'⁻¹ * ‖x‖ ^ 2 := by ring
  refine ⟨?_, hupper⟩
  exact (le_inv_comm₀ hSinv_pos_norm hA').mp hSinv_le

/-- The norm of the frame operator `S_v` equals `‖T_v^*‖ ^ 2`. -/
theorem IsHilbertFrame.norm_frameCLM_eq_sq_synthesisCLM {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) :
    ‖hf.isBesselFamily.frameCLM‖ = ‖hf.isBesselFamily.synthesisCLM‖ ^ 2 := by
  rw [hf.isBesselFamily.frameCLM_def, hf.isBesselFamily.synthesisCLM_def,
    ContinuousLinearMap.norm_adjoint_comp_self, sq, LinearIsometryEquiv.norm_map]

/-- The norm squared of the canonical right inverse `T_v ∘ S_v⁻¹` of `T_v^*` equals `‖S_v⁻¹‖`. -/
theorem IsHilbertFrame.norm_canonicalRightInverse_sq {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) :
    ‖hf.isBesselFamily.analysisCLM.comp (hf.frameEquiv.symm : H →L[𝕜] H)‖ ^ 2 =
      ‖(hf.frameEquiv.symm : H →L[𝕜] H)‖ := by
  let R : H →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2 :=
    hf.isBesselFamily.analysisCLM.comp (hf.frameEquiv.symm : H →L[𝕜] H)
  have hRR : R.adjoint.comp R = (hf.frameEquiv.symm : H →L[𝕜] H) := by
    dsimp only [R]
    rw [ContinuousLinearMap.adjoint_comp,
      hf.isSelfAdjoint_frameEquiv_symm.adjoint_eq, ← IsBesselFamily.synthesisCLM_def,
      comp_assoc, ← comp_assoc hf.isBesselFamily.synthesisCLM,
      ← hf.isBesselFamily.frameCLM_def]
    ext x
    simp [hf.frameCLM_frameEquiv_symm]
  change ‖R‖ ^ 2 = _
  rw [← hRR, ContinuousLinearMap.norm_adjoint_comp_self, sq]

end OptimalBounds

/-! ### Section 3: Christensen's Frame Redundancy and Essentiality Criterion -/

section ChristensenRedundancy

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- A vector `v k` in an indexed family `v : ι → H` is **redundant** if removing index `k` still
yields a Hilbert frame (for some frame bounds `A, B > 0`). -/
def IsRedundantVector (v : ι → H) (k : ι) : Prop :=
  ∃ A B : ℝ, IsHilbertFrame 𝕜 (fun i : {i : ι // i ≠ k} ↦ v i.1) A B

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsRedundantVector`. -/
theorem isRedundantVector_def (v : ι → H) (k : ι) :
    IsRedundantVector 𝕜 v k =
      ∃ A B : ℝ, IsHilbertFrame 𝕜 (fun i : {i : ι // i ≠ k} ↦ v i.1) A B := by
  rfl

/-- Characterization of `InnerProductSpace.IsRedundantVector`. -/
@[simp, grind =]
theorem isRedundantVector_iff {v : ι → H} {k : ι} :
    IsRedundantVector 𝕜 v k ↔
      ∃ A B : ℝ, IsHilbertFrame 𝕜 (fun i : {i : ι // i ≠ k} ↦ v i.1) A B :=
  Iff.rfl

variable (𝕜) in
/-- A vector `v k` in an indexed family `v : ι → H` is **essential** if the span of
`{v i | i ≠ k}` fails to be dense in `H`. -/
def IsEssentialVector (v : ι → H) (k : ι) : Prop :=
  ¬ Dense (Submodule.span 𝕜 (v '' {i : ι | i ≠ k}) : Set H)

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsEssentialVector`. -/
theorem isEssentialVector_def (v : ι → H) (k : ι) :
    IsEssentialVector 𝕜 v k =
      ¬ Dense (Submodule.span 𝕜 (v '' {i : ι | i ≠ k}) : Set H) := by
  rfl

/-- Characterization of `InnerProductSpace.IsEssentialVector`. -/
@[simp, grind =]
theorem isEssentialVector_iff {v : ι → H} {k : ι} :
    IsEssentialVector 𝕜 v k ↔
      ¬ Dense (Submodule.span 𝕜 (v '' {i : ι | i ≠ k}) : Set H) :=
  Iff.rfl

/-- An essential vector cannot be redundant in a complete Hilbert space. -/
theorem IsEssentialVector.not_isRedundantVector [CompleteSpace H] {v : ι → H} {k : ι}
    (he : IsEssentialVector 𝕜 v k) : ¬ IsRedundantVector 𝕜 v k := by
  intro ⟨A, B, hrem⟩
  apply he
  have hrange : Set.range (fun i : {i : ι // i ≠ k} ↦ v i.1) = v '' {i : ι | i ≠ k} := by
    ext x; simp
  rw [← hrange]
  exact hrem.dense_span_range

section CompleteRedundancy

variable [CompleteSpace H] {v : ι → H} {A B : ℝ}

omit [CompleteSpace H] in
private lemma subtype_ne_summable_and_tsum {k : ι} (hf : IsHilbertFrame 𝕜 v A B) (x : H) :
    Summable (fun i : {i : ι // i ≠ k} ↦ ‖⟪v i.1, x⟫_𝕜‖ ^ 2) ∧
      ‖⟪v k, x⟫_𝕜‖ ^ 2 + (∑' i : {i : ι // i ≠ k}, ‖⟪v i.1, x⟫_𝕜‖ ^ 2) =
        ∑' i : ι, ‖⟪v i, x⟫_𝕜‖ ^ 2 := by
  classical
  have hs := hf.isBesselFamily.summable x
  let f : ι → ℝ := fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2
  have hs_sub : Summable (fun i : {i : ι // i ≠ k} ↦ f i.1) := hs.subtype (fun i : ι ↦ i ≠ k)
  have hsplit : f k + (∑' i : {i : ι // i ≠ k}, f i.1) = ∑' i : ι, f i := by
    have heq : (∑' i : {i : ι // i ≠ k}, f i.1) + f k = ∑' i : ι, f i := by
      have h1 := hs.tsum_subtype_add_tsum_subtype_compl (s := {i : ι | i ≠ k})
      change (∑' i : {i : ι // i ≠ k}, f i.1) +
          (∑' i : ↑({i : ι | i ≠ k}ᶜ), f i.1) = ∑' i : ι, f i at h1
      have hc : (∑' i : ↑({i : ι | i ≠ k}ᶜ), f i.1) = f k :=
        tsum_eq_single (⟨k, by simp⟩ : ↑({i : ι | i ≠ k}ᶜ)) fun ⟨i, hi⟩ hne ↦ by
          exfalso; apply hne; apply Subtype.ext
          simpa [Set.mem_compl_iff] using hi
      rw [hc] at h1
      exact h1
    linarith
  exact ⟨hs_sub, hsplit⟩

/-- For any `(A, B)`-Hilbert frame `v` and index `k`, the scalar `⟪v k, hf.dualFamily k⟫_𝕜`
is real and satisfies `∑' i : {i // i ≠ k}, ‖⟪v i.1, hf.dualFamily k⟫_𝕜‖ ^ 2 =
RCLike.re ⟪v k, hf.dualFamily k⟫_𝕜 * (1 - RCLike.re ⟪v k, hf.dualFamily k⟫_𝕜)`. -/
theorem IsHilbertFrame.tsum_subtype_ne_dualFamily_sq (hf : IsHilbertFrame 𝕜 v A B) (k : ι) :
    (RCLike.re ⟪v k, hf.dualFamily k⟫_𝕜 : 𝕜) = ⟪v k, hf.dualFamily k⟫_𝕜 ∧
      (∑' i : {i : ι // i ≠ k}, ‖⟪v i.1, hf.dualFamily k⟫_𝕜‖ ^ 2) =
        RCLike.re ⟪v k, hf.dualFamily k⟫_𝕜 * (1 - RCLike.re ⟪v k, hf.dualFamily k⟫_𝕜) := by
  have hreal : (RCLike.re ⟪v k, hf.dualFamily k⟫_𝕜 : 𝕜) = ⟪v k, hf.dualFamily k⟫_𝕜 := by
    rw [hf.dualFamily_apply, ← RCLike.conj_eq_iff_re, inner_conj_symm]
    exact hf.isSelfAdjoint_frameEquiv_symm.isSymmetric (v k) (v k)
  have hsum : (∑' i : ι, ‖⟪v i, hf.dualFamily k⟫_𝕜‖ ^ 2) =
      RCLike.re ⟪v k, hf.dualFamily k⟫_𝕜 := by
    rw [← hf.isBesselFamily.re_inner_frameCLM_self (hf.dualFamily k), hf.dualFamily_apply,
      hf.frameCLM_frameEquiv_symm]
  have hsplit := (subtype_ne_summable_and_tsum hf (hf.dualFamily k) (k := k)).2
  have hnorm_k : ‖⟪v k, hf.dualFamily k⟫_𝕜‖ ^ 2 = RCLike.re ⟪v k, hf.dualFamily k⟫_𝕜 ^ 2 := by
    conv_lhs => rw [← hreal]
    rw [RCLike.norm_ofReal, sq_abs]
  rw [hsum, hnorm_k] at hsplit
  exact ⟨hreal, by linarith⟩

/-- For any `(A, B)`-Hilbert frame `v` and index `k`, the scalar `⟪v k, hf.dualFamily k⟫_𝕜`
is real and lies in `[0, 1]`. -/
theorem IsHilbertFrame.re_inner_dualFamily_mem_Icc (hf : IsHilbertFrame 𝕜 v A B) (k : ι) :
    (RCLike.re ⟪v k, hf.dualFamily k⟫_𝕜 : 𝕜) = ⟪v k, hf.dualFamily k⟫_𝕜 ∧
      0 ≤ RCLike.re ⟪v k, hf.dualFamily k⟫_𝕜 ∧ RCLike.re ⟪v k, hf.dualFamily k⟫_𝕜 ≤ 1 := by
  obtain ⟨hreal, htsum⟩ := hf.tsum_subtype_ne_dualFamily_sq k
  have hnonneg : 0 ≤ RCLike.re ⟪v k, hf.dualFamily k⟫_𝕜 := by
    have hsum : (∑' i : ι, ‖⟪v i, hf.dualFamily k⟫_𝕜‖ ^ 2) =
        RCLike.re ⟪v k, hf.dualFamily k⟫_𝕜 := by
      rw [← hf.isBesselFamily.re_inner_frameCLM_self (hf.dualFamily k), hf.dualFamily_apply,
        hf.frameCLM_frameEquiv_symm]
    rw [← hsum]
    exact tsum_nonneg fun _ ↦ sq_nonneg _
  have hprod_nonneg : 0 ≤ RCLike.re ⟪v k, hf.dualFamily k⟫_𝕜 *
      (1 - RCLike.re ⟪v k, hf.dualFamily k⟫_𝕜) := by
    rw [← htsum]; exact tsum_nonneg fun _ ↦ sq_nonneg _
  have hle1 : RCLike.re ⟪v k, hf.dualFamily k⟫_𝕜 ≤ 1 := by
    by_contra hgt
    have h1 : 1 < RCLike.re ⟪v k, hf.dualFamily k⟫_𝕜 := lt_of_not_ge hgt
    nlinarith
  exact ⟨hreal, hnonneg, hle1⟩

/-- If `⟪v k, hf.dualFamily k⟫_𝕜 ≠ 1` in an `(A, B)`-Hilbert frame, then removing index `k` leaves
an `(A * (1 - RCLike.re ⟪v k, hf.dualFamily k⟫_𝕜), B)`-Hilbert frame. -/
theorem IsHilbertFrame.isHilbertFrame_subtype_ne_of_inner_ne_one (hf : IsHilbertFrame 𝕜 v A B)
    {k : ι} (hne : ⟪v k, hf.dualFamily k⟫_𝕜 ≠ 1) :
    IsHilbertFrame 𝕜 (fun i : {i : ι // i ≠ k} ↦ v i.1)
      (A * (1 - RCLike.re ⟪v k, hf.dualFamily k⟫_𝕜)) B := by
  classical
  obtain ⟨hreal, htsum_gk⟩ := hf.tsum_subtype_ne_dualFamily_sq k
  obtain ⟨_, hα0, hα1⟩ := hf.re_inner_dualFamily_mem_Icc k
  set α : ℝ := RCLike.re ⟪v k, hf.dualFamily k⟫_𝕜
  have hα_lt : α < 1 := lt_of_le_of_ne hα1 fun heq ↦ hne (by rw [← hreal, heq, RCLike.ofReal_one])
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt
  obtain ⟨hA, hAB, hframe⟩ := isHilbertFrame_iff.mp hf
  have hA' : 0 < A * (1 - α) := mul_pos hA h1α_pos
  have hA'B : A * (1 - α) ≤ B := by
    have hle1 : 1 - α ≤ 1 := by linarith
    exact (mul_le_of_le_one_right hA.le hle1).trans hAB
  refine isHilbertFrame_iff.mpr ⟨hA', hA'B, fun x ↦ ?_⟩
  obtain ⟨hs_x, hsplit_x⟩ := subtype_ne_summable_and_tsum hf x (k := k)
  refine ⟨hs_x, ?_, ?_⟩
  · have hinner_vk : HasSum (fun i : ι ↦ ⟪v i, hf.dualFamily k⟫_𝕜 * ⟪x, v i⟫_𝕜) ⟪x, v k⟫_𝕜 := by
      have hT := hf.isBesselFamily.hasSum_synthesisCLM
        (hf.isBesselFamily.analysisCLM (hf.dualFamily k))
      rw [← IsBesselFamily.frameCLM_apply, hf.dualFamily_apply, hf.frameCLM_frameEquiv_symm] at hT
      have h2 := (innerSL 𝕜 x).hasSum hT
      refine h2.congr_fun fun i ↦ ?_
      simp [IsBesselFamily.analysisCLM_apply]
    have hsub_vk : HasSum (fun i : {i : ι // i ≠ k} ↦ ⟪v i.1, hf.dualFamily k⟫_𝕜 * ⟪x, v i.1⟫_𝕜)
        (⟪x, v k⟫_𝕜 - ⟪v k, hf.dualFamily k⟫_𝕜 * ⟪x, v k⟫_𝕜) := by
      have hs := hinner_vk.summable
      have hsplit_in :
          (∑' i : {i : ι // i ≠ k}, ⟪v i.1, hf.dualFamily k⟫_𝕜 * ⟪x, v i.1⟫_𝕜) +
            ⟪v k, hf.dualFamily k⟫_𝕜 * ⟪x, v k⟫_𝕜 = ⟪x, v k⟫_𝕜 := by
        have h1 := hs.tsum_subtype_add_tsum_subtype_compl (s := {i : ι | i ≠ k})
        change (∑' i : {i : ι // i ≠ k}, ⟪v i.1, hf.dualFamily k⟫_𝕜 * ⟪x, v i.1⟫_𝕜) +
            (∑' i : ↑({i : ι | i ≠ k}ᶜ), ⟪v i.1, hf.dualFamily k⟫_𝕜 * ⟪x, v i.1⟫_𝕜) =
            ∑' i : ι, ⟪v i, hf.dualFamily k⟫_𝕜 * ⟪x, v i⟫_𝕜 at h1
        have hc : (∑' i : ↑({i : ι | i ≠ k}ᶜ),
            ⟪v i.1, hf.dualFamily k⟫_𝕜 * ⟪x, v i.1⟫_𝕜) =
            ⟪v k, hf.dualFamily k⟫_𝕜 * ⟪x, v k⟫_𝕜 :=
          tsum_eq_single (⟨k, by simp⟩ : ↑({i : ι | i ≠ k}ᶜ)) fun ⟨i, hi⟩ hne ↦ by
            exfalso; apply hne; apply Subtype.ext
            simpa [Set.mem_compl_iff] using hi
        rw [hc, hinner_vk.tsum_eq] at h1
        exact h1
      have hsum_sub : Summable (fun i : {i : ι // i ≠ k} ↦
          ⟪v i.1, hf.dualFamily k⟫_𝕜 * ⟪x, v i.1⟫_𝕜) := hs.subtype (fun i : ι ↦ i ≠ k)
      rw [← eq_sub_of_add_eq hsplit_in]
      exact hsum_sub.hasSum
    have hcs_tsum :
        ‖(1 - α) • ⟪x, v k⟫_𝕜‖ ^ 2 ≤
          (∑' i : {i : ι // i ≠ k}, ‖⟪v i.1, hf.dualFamily k⟫_𝕜‖ ^ 2) *
            (∑' i : {i : ι // i ≠ k}, ‖⟪v i.1, x⟫_𝕜‖ ^ 2) := by
      have hdiff_eq : ⟪x, v k⟫_𝕜 - ⟪v k, hf.dualFamily k⟫_𝕜 * ⟪x, v k⟫_𝕜 =
          ((1 - α : ℝ) : 𝕜) * ⟪x, v k⟫_𝕜 := by
        rw [← hreal]; push_cast; ring
      have hnorm_lhs : ‖(1 - α) • ⟪x, v k⟫_𝕜‖ ^ 2 =
          ‖((1 - α : ℝ) : 𝕜) * ⟪x, v k⟫_𝕜‖ ^ 2 := by
        rw [RCLike.real_smul_eq_coe_mul]
      rw [hnorm_lhs, ← hdiff_eq, ← hsub_vk.tsum_eq]
      let f : {i : ι // i ≠ k} → ℝ := fun i ↦ ‖⟪v i.1, hf.dualFamily k⟫_𝕜‖
      let g : {i : ι // i ≠ k} → ℝ := fun i ↦ ‖⟪v i.1, x⟫_𝕜‖
      have hf_sq : Summable (fun i ↦ f i ^ 2) :=
        (subtype_ne_summable_and_tsum hf (hf.dualFamily k) (k := k)).1
      have hg_sq : Summable (fun i ↦ g i ^ 2) := hs_x
      have hfg_sum : Summable (fun i ↦ f i * g i) :=
        Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (fun i ↦ by
            have h := two_mul_le_add_sq (f i) (g i)
            linarith)
          ((hf_sq.add hg_sq).mul_left (1 / 2))
      have hcs_fin : ∀ s : Finset {i : ι // i ≠ k},
          (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) := fun s ↦
        Finset.sum_mul_sq_le_sq_mul_sq s f g
      have hcs_real : (∑' i, f i * g i) ^ 2 ≤ (∑' i, f i ^ 2) * (∑' i, g i ^ 2) :=
        le_of_tendsto_of_tendsto (hfg_sum.hasSum.pow 2)
          (Tendsto.mul hf_sq.hasSum hg_sq.hasSum)
          (Eventually.of_forall hcs_fin)
      have hnorm_le : ‖∑' i : {i : ι // i ≠ k}, ⟪v i.1, hf.dualFamily k⟫_𝕜 * ⟪x, v i.1⟫_𝕜‖ ≤
          ∑' i : {i : ι // i ≠ k}, f i * g i := by
        have hsum_c : Summable (fun i : {i : ι // i ≠ k} ↦
            ‖⟪v i.1, hf.dualFamily k⟫_𝕜 * ⟪x, v i.1⟫_𝕜‖) := by
          refine hfg_sum.congr fun i ↦ ?_
          simp [f, g, norm_mul, norm_inner_symm]
        refine (norm_tsum_le_tsum_norm hsum_c).trans_eq ?_
        refine tsum_congr fun i ↦ ?_
        simp [f, g, norm_mul, norm_inner_symm]
      calc ‖∑' i : {i : ι // i ≠ k}, ⟪v i.1, hf.dualFamily k⟫_𝕜 * ⟪x, v i.1⟫_𝕜‖ ^ 2
          ≤ (∑' i, f i * g i) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        _ ≤ (∑' i, f i ^ 2) * (∑' i, g i ^ 2) := hcs_real
    rw [htsum_gk, show ‖(1 - α) • ⟪x, v k⟫_𝕜‖ ^ 2 = (1 - α) ^ 2 * ‖⟪v k, x⟫_𝕜‖ ^ 2 by
      rw [norm_smul, Real.norm_of_nonneg h1α_pos.le, norm_inner_symm, mul_pow]] at hcs_tsum
    have hvk_le : (1 - α) * ‖⟪v k, x⟫_𝕜‖ ^ 2 ≤
        α * ∑' i : {i : ι // i ≠ k}, ‖⟪v i.1, x⟫_𝕜‖ ^ 2 := by
      have hmul : (1 - α) * ((1 - α) * ‖⟪v k, x⟫_𝕜‖ ^ 2) ≤
          (1 - α) * (α * ∑' i : {i : ι // i ≠ k}, ‖⟪v i.1, x⟫_𝕜‖ ^ 2) := by
        linarith
      exact le_of_mul_le_mul_left hmul h1α_pos
    have hframe_low := (hframe x).2.1
    rw [← hsplit_x] at hframe_low
    calc A * (1 - α) * ‖x‖ ^ 2 = (1 - α) * (A * ‖x‖ ^ 2) := by ring
      _ ≤ (1 - α) * (‖⟪v k, x⟫_𝕜‖ ^ 2 + ∑' i : {i : ι // i ≠ k}, ‖⟪v i.1, x⟫_𝕜‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hframe_low h1α_pos.le
      _ = (1 - α) * ‖⟪v k, x⟫_𝕜‖ ^ 2 + (1 - α) * ∑' i : {i : ι // i ≠ k}, ‖⟪v i.1, x⟫_𝕜‖ ^ 2 := by
          ring
      _ ≤ α * ∑' i : {i : ι // i ≠ k}, ‖⟪v i.1, x⟫_𝕜‖ ^ 2 +
            (1 - α) * ∑' i : {i : ι // i ≠ k}, ‖⟪v i.1, x⟫_𝕜‖ ^ 2 := add_le_add hvk_le le_rfl
      _ = ∑' i : {i : ι // i ≠ k}, ‖⟪v i.1, x⟫_𝕜‖ ^ 2 := by ring
  · calc (∑' i : {i : ι // i ≠ k}, ‖⟪v i.1, x⟫_𝕜‖ ^ 2)
        ≤ ‖⟪v k, x⟫_𝕜‖ ^ 2 + ∑' i : {i : ι // i ≠ k}, ‖⟪v i.1, x⟫_𝕜‖ ^ 2 :=
          le_add_of_nonneg_left (sq_nonneg _)
      _ = ∑' i : ι, ‖⟪v i, x⟫_𝕜‖ ^ 2 := hsplit_x
      _ ≤ B * ‖x‖ ^ 2 := (hframe x).2.2

/-- **Christensen's frame redundancy criterion (Theorem 5.4.7, redundant case).** In a Hilbert
frame `v` on a complete Hilbert space `H`, `v k` is redundant iff `⟪v k, S_v⁻¹ (v k)⟫_𝕜 ≠ 1`. -/
theorem IsHilbertFrame.isRedundantVector_iff_inner_dualFamily_ne_one (hf : IsHilbertFrame 𝕜 v A B)
    (k : ι) :
    IsRedundantVector 𝕜 v k ↔ ⟪v k, hf.dualFamily k⟫_𝕜 ≠ 1 := by
  refine ⟨fun ⟨A', B', hrem⟩ heq1 ↦ ?_, fun hne ↦
    ⟨_, _, hf.isHilbertFrame_subtype_ne_of_inner_ne_one hne⟩⟩
  obtain ⟨_, htsum⟩ := hf.tsum_subtype_ne_dualFamily_sq k
  have hre1 : RCLike.re ⟪v k, hf.dualFamily k⟫_𝕜 = 1 := by
    rw [heq1, RCLike.one_re]
  rw [hre1, sub_self, mul_zero] at htsum
  have hs := (subtype_ne_summable_and_tsum hf (hf.dualFamily k) (k := k)).1
  have hzero : ∀ i : {i : ι // i ≠ k}, ⟪v i.1, hf.dualFamily k⟫_𝕜 = 0 := fun i ↦ by
    have hle : ‖⟪v i.1, hf.dualFamily k⟫_𝕜‖ ^ 2 ≤
        ∑' j : {j : ι // j ≠ k}, ‖⟪v j.1, hf.dualFamily k⟫_𝕜‖ ^ 2 :=
      hs.le_tsum i (fun _ _ ↦ sq_nonneg _)
    rw [htsum] at hle
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  have hgk0 : hf.dualFamily k = 0 := hrem.eq_zero_of_forall_inner_eq_zero hzero
  rw [hgk0, inner_zero_right] at heq1
  exact zero_ne_one heq1

/-- **Christensen's frame redundancy criterion (Theorem 5.4.7, essential case).** In a Hilbert
frame `v`, `v k` is essential if and only if `⟪v k, S_v⁻¹ (v k)⟫_𝕜 = 1`. -/
theorem IsHilbertFrame.isEssentialVector_iff_inner_dualFamily_eq_one (hf : IsHilbertFrame 𝕜 v A B)
    (k : ι) :
    IsEssentialVector 𝕜 v k ↔ ⟪v k, hf.dualFamily k⟫_𝕜 = 1 := by
  refine ⟨fun heq ↦ by_contra fun hne ↦
    heq.not_isRedundantVector ((hf.isRedundantVector_iff_inner_dualFamily_ne_one k).mpr hne),
    fun heq1 hd ↦ ?_⟩
  obtain ⟨_, htsum⟩ := hf.tsum_subtype_ne_dualFamily_sq k
  have hre1 : RCLike.re ⟪v k, hf.dualFamily k⟫_𝕜 = 1 := by
    rw [heq1, RCLike.one_re]
  rw [hre1, sub_self, mul_zero] at htsum
  have hs := (subtype_ne_summable_and_tsum hf (hf.dualFamily k) (k := k)).1
  have hzero : ∀ i : {i : ι // i ≠ k}, ⟪v i.1, hf.dualFamily k⟫_𝕜 = 0 := fun i ↦ by
    have hle : ‖⟪v i.1, hf.dualFamily k⟫_𝕜‖ ^ 2 ≤
        ∑' j : {j : ι // j ≠ k}, ‖⟪v j.1, hf.dualFamily k⟫_𝕜‖ ^ 2 :=
      hs.le_tsum i (fun _ _ ↦ sq_nonneg _)
    rw [htsum] at hle
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  have horth_span : ∀ x ∈ Submodule.span 𝕜 (v '' {i : ι | i ≠ k}), ⟪x, hf.dualFamily k⟫_𝕜 = 0 :=
    fun x hx ↦ Submodule.span_induction (fun _ ⟨i, hi, hix⟩ ↦ hix ▸ hzero ⟨i, hi⟩)
      (inner_zero_left _) (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hx
  have hclosed : IsClosed {x : H | ⟪x, hf.dualFamily k⟫_𝕜 = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hall : ∀ x : H, ⟪x, hf.dualFamily k⟫_𝕜 = 0 := fun x ↦
    hclosed.closure_subset_iff.mpr horth_span (hd.closure_eq ▸ Set.mem_univ x)
  have h1 := hall (v k)
  rw [heq1] at h1
  exact one_ne_zero h1

/-- Dichotomy for vectors in a Hilbert frame: `v k` is essential if and only if it is not
redundant. -/
theorem IsHilbertFrame.isEssentialVector_iff_not_isRedundantVector (hf : IsHilbertFrame 𝕜 v A B)
    (k : ι) :
    IsEssentialVector 𝕜 v k ↔ ¬ IsRedundantVector 𝕜 v k := by
  rw [hf.isEssentialVector_iff_inner_dualFamily_eq_one k,
    hf.isRedundantVector_iff_inner_dualFamily_ne_one k, not_not]

/-- In a Parseval frame (`S_v = 1`), `v k` is redundant if and only if `‖v k‖ ≠ 1`. -/
theorem IsParsevalFrame.isRedundantVector_iff_norm_ne_one {v : ι → H}
    (hp : IsParsevalFrame 𝕜 v) (k : ι) :
    IsRedundantVector 𝕜 v k ↔ ‖v k‖ ≠ 1 := by
  have hf := isParsevalFrame_iff.mp hp
  obtain ⟨_, _, hframe⟩ := isHilbertFrame_iff.mp hf
  have hS1 : hf.isBesselFamily.frameCLM = (1 : H →L[𝕜] H) := by
    have hre : ∀ y : H,
        RCLike.re ⟪(hf.isBesselFamily.frameCLM - (1 : H →L[𝕜] H)) y, y⟫_𝕜 = 0 := fun y ↦ by
      rw [sub_apply, one_apply_eq_self, inner_sub_left, map_sub,
        hf.isBesselFamily.re_inner_frameCLM_self, inner_self_eq_norm_sq_to_K,
        ← RCLike.ofReal_pow, RCLike.ofReal_re]
      have htsum : (∑' i, ‖⟪v i, y⟫_𝕜‖ ^ 2) = ‖y‖ ^ 2 := by
        have h := (hframe y).2
        linarith [h.1, h.2]
      linarith
    have hsymm : IsSelfAdjoint (hf.isBesselFamily.frameCLM - (1 : H →L[𝕜] H)) :=
      hf.isBesselFamily.isSelfAdjoint_frameCLM.sub
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun _ _ ↦ rfl)
    exact sub_eq_zero.mp (eq_zero_of_isSelfAdjoint_forall_re_inner_zero hsymm hre)
  have hSinv1 : (hf.frameEquiv.symm : H →L[𝕜] H) = (1 : H →L[𝕜] H) := by
    ext x
    have h1 := hf.frameCLM_frameEquiv_symm x
    rw [hS1, one_apply_eq_self] at h1
    exact h1
  have hdual : hf.dualFamily k = v k := by
    rw [hf.dualFamily_apply, ← ContinuousLinearEquiv.coe_coe, hSinv1, one_apply_eq_self]
  rw [hf.isRedundantVector_iff_inner_dualFamily_ne_one k, hdual, inner_self_eq_norm_sq_to_K]
  constructor
  · intro hne hn
    apply hne
    simp [hn]
  · intro hne heq
    apply hne
    have hsq : ‖v k‖ ^ 2 = 1 := by
      have hre := congrArg RCLike.re heq
      simpa using hre
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (v k)])

/-- In a Parseval frame (`S_v = 1`), `v k` is essential if and only if `‖v k‖ = 1`. -/
theorem IsParsevalFrame.isEssentialVector_iff_norm_eq_one {v : ι → H}
    (hp : IsParsevalFrame 𝕜 v) (k : ι) :
    IsEssentialVector 𝕜 v k ↔ ‖v k‖ = 1 := by
  have hf := isParsevalFrame_iff.mp hp
  rw [hf.isEssentialVector_iff_not_isRedundantVector k, hp.isRedundantVector_iff_norm_ne_one k,
    not_not]

/-- An `(A, B)`-Hilbert frame is an `(A, B)`-Riesz basis if and only if every vector is essential
(i.e. it is an exact frame). -/
theorem isRieszBasis_iff_isHilbertFrame_and_forall_isEssentialVector {v : ι → H} {A B : ℝ} :
    IsRieszBasis 𝕜 v A B ↔ IsHilbertFrame 𝕜 v A B ∧ ∀ k : ι, IsEssentialVector 𝕜 v k := by
  rw [isRieszBasis_iff_isHilbertFrame_and_isMinimalFamily, isMinimalFamily_iff]
  refine and_congr_right fun hf ↦ forall_congr' fun k ↦ ?_
  rw [isEssentialVector_iff]
  constructor
  · intro hmin hd
    exact hmin (Submodule.dense_iff_topologicalClosure_eq_top.mp hd ▸ Submodule.mem_top)
  · intro hnd hmem
    apply hnd
    have heq : Submodule.span 𝕜 (Set.range v) ≤
        (Submodule.span 𝕜 (v '' {j : ι | j ≠ k})).topologicalClosure := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hjk : j = k
      · subst hjk; exact hmem
      · exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, hjk, rfl⟩)
    have htop : (Submodule.span 𝕜 (v '' {j : ι | j ≠ k})).topologicalClosure = ⊤ := by
      rw [eq_top_iff, ← Submodule.dense_iff_topologicalClosure_eq_top.mp hf.dense_span_range]
      exact Submodule.topologicalClosure_minimal _ heq (Submodule.isClosed_topologicalClosure _)
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr htop

end CompleteRedundancy

end ChristensenRedundancy

/-! ### Section 4: Concrete Witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

/-- At least one vector of `mercedesBenzFrame` on `EuclideanSpace ℂ (Fin 2)` is redundant. -/
theorem exists_isRedundantVector_mercedesBenzFrame :
    ∃ k : Fin 3, IsRedundantVector ℂ mercedesBenzFrame k := by
  have hf := isTightFrame_iff.mp isTightFrame_mercedesBenzFrame
  by_contra hnone
  push Not at hnone
  have hess : ∀ k : Fin 3, IsEssentialVector ℂ mercedesBenzFrame k := fun k ↦
    (hf.isEssentialVector_iff_not_isRedundantVector k).mpr (hnone k)
  exact not_isRieszBasis_mercedesBenzFrame (3 / 2) (3 / 2)
    (isRieszBasis_iff_isHilbertFrame_and_forall_isEssentialVector.mpr ⟨hf, hess⟩)

/-- Explicit equilateral `(3 / 2)`-tight frame on `EuclideanSpace ℂ (Fin 2)` in which every vector
is redundant. -/
theorem exists_forall_isRedundantVector_euclideanFinTwo :
    ∃ v : Fin 3 → EuclideanSpace ℂ (Fin 2),
      IsTightFrame ℂ v (3 / 2) ∧ ∀ k : Fin 3, IsRedundantVector ℂ v k := by
  let v : Fin 3 → EuclideanSpace ℂ (Fin 2)
    | 0 => WithLp.toLp 2 ![1, 0]
    | 1 => WithLp.toLp 2 ![-1 / 2, (√3 : ℂ) / 2]
    | 2 => WithLp.toLp 2 ![-1 / 2, -(√3 : ℂ) / 2]
  have ht : IsTightFrame ℂ v (3 / 2) := by
    refine isTightFrame_iff.mpr (isHilbertFrame_iff.mpr ⟨by norm_num, le_rfl, fun x ↦ ?_⟩)
    have hsum : (∑' i : Fin 3, ‖⟪v i, x⟫_ℂ‖ ^ 2) = (3 / 2) * ‖x‖ ^ 2 := by
      rw [tsum_fintype, Fin.sum_univ_three, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : ⟪v 0, x⟫_ℂ = x 0 := by simp [v, PiLp.inner_apply, Fin.sum_univ_two]
      have h1 : ⟪v 1, x⟫_ℂ = -(1 / 2 : ℂ) * x 0 + ((√3 : ℂ) / 2) * x 1 := by
        simp [v, PiLp.inner_apply, Fin.sum_univ_two, map_ofNat]; ring
      have h2 : ⟪v 2, x⟫_ℂ = -(1 / 2 : ℂ) * x 0 - ((√3 : ℂ) / 2) * x 1 := by
        simp [v, PiLp.inner_apply, Fin.sum_univ_two, map_ofNat]; ring
      rw [h0, h1, h2]
      set a : ℂ := -(1 / 2 : ℂ) * x 0
      set b : ℂ := ((√3 : ℂ) / 2) * x 1
      have hpara : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_sub]; ring
      have ha : ‖a‖ ^ 2 = (1 / 4) * ‖x 0‖ ^ 2 := by
        simp only [a, norm_mul, norm_neg, norm_div, norm_one, RCLike.norm_ofNat, mul_pow]; ring
      have hs3 : ‖(√3 : ℂ)‖ = √3 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 3)]
      have hb : ‖b‖ ^ 2 = (3 / 4) * ‖x 1‖ ^ 2 := by
        simp only [b, norm_mul, norm_div, hs3, RCLike.norm_ofNat, mul_pow]
        rw [div_pow, Real.sq_sqrt (by positivity)]; ring
      linarith
    exact ⟨Summable.of_finite, hsum.ge, hsum.le⟩
  have hf := isTightFrame_iff.mp ht
  obtain ⟨_, _, hframe⟩ := isHilbertFrame_iff.mp hf
  have hS : hf.isBesselFamily.frameCLM =
      ((3 / 2 : ℝ) : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    have hre : ∀ y : EuclideanSpace ℂ (Fin 2),
        RCLike.re ⟪(hf.isBesselFamily.frameCLM - ((3 / 2 : ℝ) : ℂ) •
          (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) y, y⟫_ℂ = 0 := fun y ↦ by
      rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, map_sub,
        hf.isBesselFamily.re_inner_frameCLM_self, inner_smul_left,
        inner_self_eq_norm_sq_to_K, Complex.conj_ofReal,
        show ((3 / 2 : ℝ) : ℂ) = RCLike.ofReal (3 / 2) from rfl,
        ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]
      have hsum : (∑' i : Fin 3, ‖⟪v i, y⟫_ℂ‖ ^ 2) = (3 / 2) * ‖y‖ ^ 2 := by
        have h := (hframe y).2
        linarith [h.1, h.2]
      rw [hsum, sub_self]
    have hsymm : IsSelfAdjoint (hf.isBesselFamily.frameCLM -
        ((3 / 2 : ℝ) : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) :=
      hf.isBesselFamily.isSelfAdjoint_frameCLM.sub
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ by
          simp [inner_smul_left, inner_smul_right, map_div₀, map_ofNat])
    exact sub_eq_zero.mp (eq_zero_of_isSelfAdjoint_forall_re_inner_zero hsymm hre)
  have hSinv : (hf.frameEquiv.symm :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      ((2 / 3 : ℝ) : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have h1 := hf.frameCLM_frameEquiv_symm x
    rw [hS, smul_apply, one_apply_eq_self] at h1
    calc (hf.frameEquiv.symm : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) x
        = ((2 / 3 : ℝ) : ℂ) • (((3 / 2 : ℝ) : ℂ) • hf.frameEquiv.symm x) := by
          rw [smul_smul]; norm_num
      _ = (((2 / 3 : ℝ) : ℂ) •
          (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) x := by
          rw [h1, smul_apply, one_apply_eq_self]
  refine ⟨v, ht, fun k ↦ ?_⟩
  have hnorm_k : ‖v k‖ ^ 2 = 1 := by
    fin_cases k
    · simp [v, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    · simp only [v, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num [Complex.normSq_apply]
      rw [abs_of_nonneg (Real.sqrt_nonneg 3), div_pow, Real.sq_sqrt (by positivity)]
      norm_num
    · simp only [v, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num [Complex.normSq_apply]
      rw [abs_of_nonneg (Real.sqrt_nonneg 3), div_pow, Real.sq_sqrt (by positivity)]
      norm_num
  rw [hf.isRedundantVector_iff_inner_dualFamily_ne_one, hf.dualFamily_apply,
    ← ContinuousLinearEquiv.coe_coe, hSinv, smul_apply, one_apply_eq_self, inner_smul_right,
    inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, hnorm_k, RCLike.ofReal_one, mul_one]
  norm_num

/-- Every standard basis vector of `EuclideanSpace ℂ (Fin 2)` is essential. -/
theorem isEssentialVector_euclideanBasisFinTwo (k : Fin 2) :
    IsEssentialVector ℂ (EuclideanSpace.basisFun (Fin 2) ℂ) k := by
  have hp : IsParsevalFrame ℂ (EuclideanSpace.basisFun (Fin 2) ℂ) := by
    simpa [OrthonormalBasis.coe_toHilbertBasis] using
      (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis.isParsevalFrame
  rw [hp.isEssentialVector_iff_norm_eq_one]
  exact (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.1 k

/-- Concrete coexistence witness on `EuclideanSpace ℂ (Fin 2)` exhibiting a Parseval frame with
both an essential vector (`‖v 0‖ = 1`) and a redundant vector (`‖v 2‖ = 0 ≠ 1`). -/
theorem exists_essential_and_redundant_euclideanFinTwo :
    ∃ v : Fin 3 → EuclideanSpace ℂ (Fin 2),
      IsParsevalFrame ℂ v ∧ IsEssentialVector ℂ v 0 ∧ IsRedundantVector ℂ v 2 := by
  let v : Fin 3 → EuclideanSpace ℂ (Fin 2) := fun i ↦ match i with
    | 0 => WithLp.toLp 2 ![1, 0]
    | 1 => WithLp.toLp 2 ![0, 1]
    | 2 => 0
  have hp : IsParsevalFrame ℂ v := by
    refine isParsevalFrame_iff.mpr (isHilbertFrame_iff.mpr ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩)
    refine ⟨Summable.of_finite, ?_, ?_⟩
    · rw [tsum_fintype, Fin.sum_univ_three, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [v, PiLp.inner_apply, Fin.sum_univ_two]
    · rw [tsum_fintype, Fin.sum_univ_three, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [v, PiLp.inner_apply, Fin.sum_univ_two]
  refine ⟨v, hp, ?_, ?_⟩
  · rw [hp.isEssentialVector_iff_norm_eq_one]
    simp [v, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  · rw [hp.isRedundantVector_iff_norm_ne_one]
    simp [v]

end Witnesses

end InnerProductSpace
