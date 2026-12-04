/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import PaperLib.Probability.RandomMatrix.GordonEscape

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.Probability.Distributions.Gaussian.L2
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gordon's Escape Through a Mesh on the Projection Grassmannian

Grassmannian and rectangular standard Gaussian matrix formulations of Gordon's Escape Through a
Mesh theorem, deduced by orthogonal complementation (`MeasureTheory.orthComplProjEquiv`) and the
Gaussian column-span pushforward theorem (`MeasureTheory.rangeProjOrStd`) from
`ProbabilityTheory.gordon_escape_through_mesh_ker` and
`ProbabilityTheory.integral_norm_stdGaussian_fin_ge`.

## Main declarations

* `MeasureTheory.grassmannianMeasure_disjoint_range_ge_exp`:
  sharp exponential lower bound
  `1 - exp (-((m - n) / √(m - n + 1) - ω(M)) ^ 2 / 2) ≤`
  `(grassmannianMeasure m n hnm).real {P | Disjoint (range P) M}`
  for any subset `M ⊆ Metric.sphere 0 1` with `ω(M) ≤ (m - n) / √(m - n + 1)`.
* `MeasureTheory.grassmannianMeasure_disjoint_range_ge`:
  Gordon–Rudelson–Vershynin Grassmannian escape bound with constants `2.5` and `1 / 18`.
* `ProbabilityTheory.gordonEscape_stdGaussianMatrix_range_exp`,
  `ProbabilityTheory.gordonEscape_stdGaussianMatrix_range`:
  column-space escape bounds for `TauCeti.Probability.stdGaussianMatrix m n`.
* `MeasureTheory.exists_grassmannianMeasure_disjoint_witness_fin_two`:
  non-degenerate planar witness (`m = 2`, `n = 1`, `M = {e₀, (3/5, 4/5)}`) with positive Gaussian
  width and strictly positive escape probability bound.
* `ProbabilityTheory.gordonEscape_stdGaussianMatrix_range_singleton_fin_two`:
  planar singleton boundary witness (`m = 2`, `n = 1`, `M = {e₀}`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators Matrix NNReal RealInnerProductSpace

namespace MeasureTheory

section GrassmannianEscape

private lemma gaussianWidthSet_closure {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {U : Set E}
    (hUbdd : Bornology.IsBounded U) :
    gaussianWidthSet (closure U) = gaussianWidthSet U := by
  by_cases hUne : U.Nonempty
  · have hcl_bdd : Bornology.IsBounded (closure U) := hUbdd.closure
    refine le_antisymm ?_ (gaussianWidthSet_mono subset_closure hcl_bdd)
    refine integral_mono (integrable_sSup_inner_stdGaussian hcl_bdd)
      (integrable_sSup_inner_stdGaussian hUbdd) fun g ↦ ?_
    refine csSup_le (hUne.closure.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hbdd : BddAbove ((fun v ↦ ⟪g, v⟫) '' U) := by
      obtain ⟨R, hR⟩ := hUbdd.subset_closedBall (0 : E)
      refine ⟨‖g‖ * R, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      calc ⟪g, v⟫ ≤ ‖g‖ * ‖v‖ := real_inner_le_norm g v
        _ ≤ ‖g‖ * R :=
            mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hR hv)) (norm_nonneg g)
    have himg_sub : (fun v ↦ ⟪g, v⟫) '' U ⊆ Set.Iic (sSup ((fun v ↦ ⟪g, v⟫) '' U)) :=
      fun _ hv ↦ le_csSup hbdd hv
    have hcl_sub : closure ((fun v ↦ ⟪g, v⟫) '' U) ⊆
        Set.Iic (sSup ((fun v ↦ ⟪g, v⟫) '' U)) :=
      isClosed_Iic.closure_subset_iff.mpr himg_sub
    have hcont : Continuous (fun v : E ↦ ⟪g, v⟫) := continuous_const.inner continuous_id
    exact hcl_sub (image_closure_subset_closure_image hcont ⟨u, hu, rfl⟩)
  · simp [Set.not_nonempty_iff_eq_empty.mp hUne]

private lemma isOpen_disjoint_range_of_isCompact {m n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K) :
    IsOpen {P : projectionGrassmannian (EuclideanSpace ℝ (Fin m)) n |
      Disjoint (LinearMap.range P.1.toLinearMap : Set (EuclideanSpace ℝ (Fin m))) K} := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let Z : Set (projectionGrassmannian (EuclideanSpace ℝ (Fin m)) n × K) :=
    {p | p.1.1 p.2.1 = p.2.1}
  have hZ : IsClosed Z := by
    have hcont1 : Continuous (fun p : projectionGrassmannian (EuclideanSpace ℝ (Fin m)) n × K ↦
        p.1.1 p.2.1) :=
      (continuous_subtype_val.comp continuous_fst).clm_apply
        (continuous_subtype_val.comp continuous_snd)
    have hcont2 : Continuous (fun p : projectionGrassmannian (EuclideanSpace ℝ (Fin m)) n × K ↦
        p.2.1) := continuous_subtype_val.comp continuous_snd
    exact isClosed_eq hcont1 hcont2
  have hfst_closed : IsClosed (Prod.fst '' Z) := isClosedMap_fst_of_compactSpace Z hZ
  have hcompl : (Prod.fst '' Z)ᶜ =
      {P : projectionGrassmannian (EuclideanSpace ℝ (Fin m)) n |
        Disjoint (LinearMap.range P.1.toLinearMap : Set (EuclideanSpace ℝ (Fin m))) K} := by
    ext P
    constructor
    · intro h
      refine Set.disjoint_left.mpr fun u hu_range huK ↦ ?_
      rcases LinearMap.mem_range.mp hu_range with ⟨w, rfl⟩
      have hPP : P.1 (P.1 w) = P.1 w := congr($(P.2.2.1.eq) w)
      exact h ⟨⟨P, ⟨P.1 w, huK⟩⟩, hPP, rfl⟩
    · intro h
      rintro ⟨⟨Q, ⟨u, huK⟩⟩, hQu, rfl⟩
      change Q.1 u = u at hQu
      exact Set.disjoint_left.mp h ⟨u, hQu⟩ huK
  rw [← hcompl]
  exact hfst_closed.isOpen_compl

private lemma isOpen_forall_transpose_mulVec_ne_zero {m k : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K) :
    IsOpen {B : Matrix (Fin m) (Fin k) ℝ | ∀ u ∈ K, Bᵀ *ᵥ u.ofLp ≠ 0} := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let Z : Set (Matrix (Fin m) (Fin k) ℝ × K) := {p | p.1ᵀ *ᵥ p.2.1.ofLp = 0}
  have hZ : IsClosed Z := by
    have hcont : Continuous (fun p : Matrix (Fin m) (Fin k) ℝ × K ↦ p.1ᵀ *ᵥ p.2.1.ofLp) := by
      refine continuous_pi fun j ↦ ?_
      change Continuous fun p : Matrix (Fin m) (Fin k) ℝ × K ↦
        ∑ i : Fin m, p.1 i j * p.2.1.ofLp i
      refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
      exact ((continuous_apply_apply i j).comp continuous_fst).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp
          (continuous_subtype_val.comp continuous_snd))
    exact isClosed_eq hcont continuous_const
  have hfst_closed : IsClosed (Prod.fst '' Z) := isClosedMap_fst_of_compactSpace Z hZ
  have hcompl : (Prod.fst '' Z)ᶜ =
      {B : Matrix (Fin m) (Fin k) ℝ | ∀ u ∈ K, Bᵀ *ᵥ u.ofLp ≠ 0} := by
    ext B
    constructor
    · intro h u huK hBu
      exact h ⟨⟨B, ⟨u, huK⟩⟩, hBu, rfl⟩
    · rintro h ⟨⟨B', ⟨u, huK⟩⟩, hB'u, rfl⟩
      exact h u huK hB'u
  rw [← hcompl]
  exact hfst_closed.isOpen_compl

private lemma stdGaussianMatrixMeasure_eq_stdGaussianMatrix (m k : ℕ) :
    stdGaussianMatrixMeasure m k = TauCeti.Probability.stdGaussianMatrix m k := by
  rw [stdGaussianMatrixMeasure_def, (measurePreserving_of_pi_stdGaussianMatrix m k).map_eq]

/-- **Gordon's Escape Through a Mesh on the Grassmannian (sharp exponential form).**
For `n ≤ m` and any subset `M ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1` satisfying
`ω(M) ≤ (m - n) / √(m - n + 1)`, a uniformly random `n`-dimensional subspace drawn from
`grassmannianMeasure m n hnm` misses `M` with probability at least
`1 - exp (-((m - n) / √(m - n + 1) - ω(M)) ^ 2 / 2)`. -/
theorem grassmannianMeasure_disjoint_range_ge_exp {m n : ℕ} (hnm : n ≤ m)
    {M : Set (EuclideanSpace ℝ (Fin m))} (hM : M ⊆ Metric.sphere 0 1)
    (hw : ProbabilityTheory.gaussianWidthSet M ≤
      ((m - n : ℕ) : ℝ) / Real.sqrt (((m - n : ℕ) : ℝ) + 1)) :
    1 - Real.exp (-(((m - n : ℕ) : ℝ) / Real.sqrt (((m - n : ℕ) : ℝ) + 1) -
        ProbabilityTheory.gaussianWidthSet M) ^ 2 / 2) ≤
      (grassmannianMeasure m n hnm).real
        {P | Disjoint (LinearMap.range P.1.toLinearMap : Set (EuclideanSpace ℝ (Fin m))) M} := by
  rcases M.eq_empty_or_nonempty with rfl | hMne
  · have huniv : {P : projectionGrassmannian (EuclideanSpace ℝ (Fin m)) n |
        Disjoint (LinearMap.range P.1.toLinearMap : Set (EuclideanSpace ℝ (Fin m))) ∅} =
        Set.univ := by
      ext P; simp
    rw [huniv, probReal_univ]
    have hexp : 0 < Real.exp (-(((m - n : ℕ) : ℝ) / Real.sqrt (((m - n : ℕ) : ℝ) + 1) -
        ProbabilityTheory.gaussianWidthSet (∅ : Set (EuclideanSpace ℝ (Fin m)))) ^ 2 / 2) :=
      Real.exp_pos _
    linarith
  let K : Set (EuclideanSpace ℝ (Fin m)) := closure M
  have hK_sub : K ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 :=
    Metric.isClosed_sphere.closure_subset_iff.mpr hM
  have hK_ne : K.Nonempty := hMne.closure
  have hK_compact : IsCompact K := (isCompact_sphere 0 1).of_isClosed_subset isClosed_closure hK_sub
  have hMbdd : Bornology.IsBounded M := Metric.isBounded_sphere.subset hM
  have hwK : gaussianWidthSet K = gaussianWidthSet M := gaussianWidthSet_closure hMbdd
  have ha_ge : ((m - n : ℕ) : ℝ) / Real.sqrt (((m - n : ℕ) : ℝ) + 1) ≤
      ∫ g : EuclideanSpace ℝ (Fin (m - n)), ‖g‖ ∂stdGaussian _ :=
    integral_norm_stdGaussian_fin_ge (m - n)
  have hw_le_a : gaussianWidthSet K ≤
      ∫ g : EuclideanSpace ℝ (Fin (m - n)), ‖g‖ ∂stdGaussian _ := by
    linarith
  have hgordon := gordon_escape_through_mesh_ker hK_ne hK_sub hw_le_a
  let E_ker : Set (Matrix (Fin (m - n)) (Fin m) ℝ) :=
    {G | ∃ u ∈ K, G.toEuclideanLin u = 0}
  let E_trans : Set (Matrix (Fin m) (Fin (m - n)) ℝ) :=
    {B | ∃ u ∈ K, Bᵀ *ᵥ u.ofLp = 0}
  have h_trans_eq : E_trans = Matrix.transpose ⁻¹' E_ker := by
    ext B
    constructor
    · rintro ⟨u, hu, hBu⟩
      refine ⟨u, hu, ?_⟩
      apply WithLp.ofLp_injective
      dsimp only [Matrix.toEuclideanLin]
      rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_zero]
      exact hBu
    · rintro ⟨u, hu, hBu⟩
      refine ⟨u, hu, ?_⟩
      have h := congrArg WithLp.ofLp hBu
      dsimp only [Matrix.toEuclideanLin] at h
      rwa [Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_zero] at h
  have hE_ker_closed : IsClosed E_ker := by
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
    let Z : Set (Matrix (Fin (m - n)) (Fin m) ℝ × K) :=
      {p | p.1.toEuclideanLin p.2.1 = 0}
    have hZ : IsClosed Z := by
      have hcont : Continuous
          (fun p : Matrix (Fin (m - n)) (Fin m) ℝ × K ↦ p.1.toEuclideanLin p.2.1) := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin (m - n) ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
        change Continuous fun p : Matrix (Fin (m - n)) (Fin m) ℝ × K ↦
          ∑ j : Fin m, p.1 i j * p.2.1.ofLp j
        refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
        exact ((continuous_apply_apply i j).comp continuous_fst).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).comp
            (continuous_subtype_val.comp continuous_snd))
      exact isClosed_eq hcont continuous_const
    have hfst : Prod.fst '' Z = E_ker := by
      ext G
      constructor
      · rintro ⟨⟨G', ⟨u, huK⟩⟩, hGu, rfl⟩
        exact ⟨u, huK, hGu⟩
      · rintro ⟨u, huK, hGu⟩
        exact ⟨⟨G, ⟨u, huK⟩⟩, hGu, rfl⟩
    rw [← hfst]
    exact isClosedMap_fst_of_compactSpace Z hZ
  have hE_ker_meas : MeasurableSet E_ker := hE_ker_closed.measurableSet
  have h_trans_meas_val : (stdGaussianMatrix m (m - n)).real E_trans ≤
      Real.exp (-((∫ g : EuclideanSpace ℝ (Fin (m - n)), ‖g‖ ∂stdGaussian _) -
        gaussianWidthSet K) ^ 2 / 2) := by
    rw [h_trans_eq]
    have hm_trans : Measurable (Matrix.transpose :
        Matrix (Fin m) (Fin (m - n)) ℝ → Matrix (Fin (m - n)) (Fin m) ℝ) :=
      continuous_id.matrix_transpose.measurable
    have hmap : (stdGaussianMatrix m (m - n)) (Matrix.transpose ⁻¹' E_ker) =
        (stdGaussianMatrix (m - n) m) E_ker := by
      rw [← map_transpose_stdGaussianMatrix m (m - n), Measure.map_apply hm_trans hE_ker_meas]
    simp only [Measure.real, hmap]
    exact hgordon
  let S_good : Set (Matrix (Fin m) (Fin (m - n)) ℝ) := {B | ∀ u ∈ K, Bᵀ *ᵥ u.ofLp ≠ 0}
  have hS_good_compl : S_good = E_transᶜ := by
    ext B
    constructor
    · rintro hB ⟨u, huK, hBu⟩
      exact hB u huK hBu
    · intro hB u huK hBu
      exact hB ⟨u, huK, hBu⟩
  have hS_good_open : IsOpen S_good := isOpen_forall_transpose_mulVec_ne_zero hK_compact
  have hE_trans_meas : MeasurableSet E_trans := by
    rw [← compl_compl E_trans, ← hS_good_compl]
    exact hS_good_open.measurableSet.compl
  have hS_good_prob :
      1 - Real.exp (-((∫ g : EuclideanSpace ℝ (Fin (m - n)), ‖g‖ ∂stdGaussian _) -
          gaussianWidthSet K) ^ 2 / 2) ≤
        (stdGaussianMatrix m (m - n)).real S_good := by
    rw [hS_good_compl, measureReal_compl hE_trans_meas, probReal_univ]
    linarith
  have hexp_mono :
      1 - Real.exp (-(((m - n : ℕ) : ℝ) / Real.sqrt (((m - n : ℕ) : ℝ) + 1) -
          gaussianWidthSet M) ^ 2 / 2) ≤
        1 - Real.exp (-((∫ g : EuclideanSpace ℝ (Fin (m - n)), ‖g‖ ∂stdGaussian _) -
          gaussianWidthSet K) ^ 2 / 2) := by
    have hdiff_nn : 0 ≤ ((m - n : ℕ) : ℝ) / Real.sqrt (((m - n : ℕ) : ℝ) + 1) -
        gaussianWidthSet M := sub_nonneg.mpr hw
    have hdiff_le : ((m - n : ℕ) : ℝ) / Real.sqrt (((m - n : ℕ) : ℝ) + 1) -
        gaussianWidthSet M ≤
        (∫ g : EuclideanSpace ℝ (Fin (m - n)), ‖g‖ ∂stdGaussian _) - gaussianWidthSet K := by
      linarith
    have hsq_le : (((m - n : ℕ) : ℝ) / Real.sqrt (((m - n : ℕ) : ℝ) + 1) -
        gaussianWidthSet M) ^ 2 ≤
        ((∫ g : EuclideanSpace ℝ (Fin (m - n)), ‖g‖ ∂stdGaussian _) - gaussianWidthSet K) ^ 2 :=
      pow_le_pow_left₀ hdiff_nn hdiff_le 2
    have harg : -((∫ g : EuclideanSpace ℝ (Fin (m - n)), ‖g‖ ∂stdGaussian _) -
        gaussianWidthSet K) ^ 2 / 2 ≤
        -(((m - n : ℕ) : ℝ) / Real.sqrt (((m - n : ℕ) : ℝ) + 1) -
          gaussianWidthSet M) ^ 2 / 2 := by
      linarith
    linarith [Real.exp_le_exp.mpr harg]
  let S_grK : Set (projectionGrassmannian (EuclideanSpace ℝ (Fin m)) n) :=
    {P | Disjoint (LinearMap.range P.1.toLinearMap : Set (EuclideanSpace ℝ (Fin m))) K}
  have hS_grK_meas : MeasurableSet S_grK :=
    (isOpen_disjoint_range_of_isCompact hK_compact).measurableSet
  let e := orthComplProjEquiv m n hnm
  have he_mp : MeasurePreserving e (grassmannianMeasure m n hnm)
      (grassmannianMeasure m (m - n) (Nat.sub_le m n)) :=
    measurePreserving_orthComplProj m n hnm
  let S_grK_compl : Set (projectionGrassmannian (EuclideanSpace ℝ (Fin m)) (m - n)) :=
    e.symm ⁻¹' S_grK
  have hS_grK_compl_meas : MeasurableSet S_grK_compl :=
    hS_grK_meas.preimage e.symm.continuous.measurable
  have hS_grK_eq : (grassmannianMeasure m n hnm).real S_grK =
      (grassmannianMeasure m (m - n) (Nat.sub_le m n)).real S_grK_compl := by
    have hpre : e ⁻¹' S_grK_compl = S_grK := by
      ext P
      change e.symm (e P) ∈ S_grK ↔ P ∈ S_grK
      rw [e.symm_apply_apply]
    simp only [Measure.real]
    rw [← hpre, he_mp.measure_preimage hS_grK_compl_meas.nullMeasurableSet]
  let φ := rangeProjOrStd m (m - n) (Nat.sub_le m n)
  have hφ_meas : Measurable φ := measurable_rangeProjOrStd m (m - n) (Nat.sub_le m n)
  have hφ_map : (stdGaussianMatrix m (m - n)).map φ =
      grassmannianMeasure m (m - n) (Nat.sub_le m n) := by
    rw [← stdGaussianMatrixMeasure_eq_stdGaussianMatrix]
    exact map_rangeProjOrStd_stdGaussianMatrixMeasure_eq_grassmannianMeasure m (m - n)
      (Nat.sub_le m n)
  have hS_grK_pre : (grassmannianMeasure m (m - n) (Nat.sub_le m n)).real S_grK_compl =
      (stdGaussianMatrix m (m - n)).real (φ ⁻¹' S_grK_compl) := by
    simp only [Measure.real, ← hφ_map, Measure.map_apply hφ_meas hS_grK_compl_meas]
  let FullRank : Set (Matrix (Fin m) (Fin (m - n)) ℝ) :=
    {B | Module.finrank ℝ
      (LinearMap.range ((EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearMap ∘ₗ B.mulVecLin)) =
        m - n}
  have hae_full : ∀ᵐ B ∂stdGaussianMatrix m (m - n), B ∈ FullRank := by
    rw [← stdGaussianMatrixMeasure_eq_stdGaussianMatrix]
    exact ae_finrank_range_stdGaussianMatrixMeasure m (m - n) (Nat.sub_le m n)
  have hS_good_ae_eq : (stdGaussianMatrix m (m - n)).real S_good =
      (stdGaussianMatrix m (m - n)).real (S_good ∩ FullRank) := by
    have hae : S_good =ᵐ[stdGaussianMatrix m (m - n)] (S_good ∩ FullRank : Set _) := by
      filter_upwards [hae_full] with B hB
      exact ⟨fun h ↦ ⟨h, hB⟩, fun h ↦ h.1⟩
    simp only [Measure.real, measure_congr hae]
  have hS_sub : S_good ∩ FullRank ⊆ φ ⁻¹' S_grK_compl := by
    rintro B ⟨hB_good, hB_rank⟩
    refine Set.disjoint_left.mpr fun u hu_range huK ↦ ?_
    rcases LinearMap.mem_range.mp hu_range with ⟨w, rfl⟩
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
      LinearMap.range ((EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearMap ∘ₗ B.mulVecLin)
    have hP_coe : ((e.symm (φ B) : projectionGrassmannian (EuclideanSpace ℝ (Fin m)) n) :
        EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) = Wᗮ.starProjection := by
      change (φ B).1.orthCompl = _
      rw [coe_rangeProjOrStd_of_finrank_eq (Nat.sub_le m n) hB_rank,
        ContinuousLinearMap.starProjection_orthCompl]
    let z : EuclideanSpace ℝ (Fin m) := (e.symm (φ B)).1 w
    have hz_mem : z ∈ Wᗮ := by
      rw [show z = Wᗮ.starProjection w from congrFun (congrArg DFunLike.coe hP_coe) w]
      exact Wᗮ.starProjection_apply_mem w
    have hdot_zero : Bᵀ *ᵥ z.ofLp = 0 := by
      ext j
      have hcol : WithLp.toLp 2 (fun i ↦ B i j) ∈ W := by
        refine ⟨Pi.single j (1 : ℝ), ?_⟩
        change WithLp.toLp 2 (B *ᵥ Pi.single j (1 : ℝ)) = WithLp.toLp 2 (fun i ↦ B i j)
        congr 1
        ext i
        rw [Matrix.mulVec, dotProduct]
        simp [Pi.single_apply]
      have hinner0 := (Submodule.mem_orthogonal W z).mp hz_mem _ hcol
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hinner0
      change ∑ i : Fin m, Bᵀ j i * z.ofLp i = 0
      simpa [dotProduct, Matrix.transpose_apply, mul_comm] using hinner0
    exact hB_good z huK hdot_zero
  have hM_sub : S_grK ⊆
      {P | Disjoint (LinearMap.range P.1.toLinearMap : Set (EuclideanSpace ℝ (Fin m))) M} :=
    fun _ hP ↦ hP.mono_right subset_closure
  calc 1 - Real.exp (-(((m - n : ℕ) : ℝ) / Real.sqrt (((m - n : ℕ) : ℝ) + 1) -
          gaussianWidthSet M) ^ 2 / 2)
      ≤ 1 - Real.exp (-((∫ g : EuclideanSpace ℝ (Fin (m - n)), ‖g‖ ∂stdGaussian _) -
          gaussianWidthSet K) ^ 2 / 2) := hexp_mono
    _ ≤ (stdGaussianMatrix m (m - n)).real S_good := hS_good_prob
    _ = (stdGaussianMatrix m (m - n)).real (S_good ∩ FullRank) := hS_good_ae_eq
    _ ≤ (stdGaussianMatrix m (m - n)).real (φ ⁻¹' S_grK_compl) := measureReal_mono hS_sub
    _ = (grassmannianMeasure m (m - n) (Nat.sub_le m n)).real S_grK_compl := hS_grK_pre.symm
    _ = (grassmannianMeasure m n hnm).real S_grK := hS_grK_eq.symm
    _ ≤ (grassmannianMeasure m n hnm).real
          {P | Disjoint (LinearMap.range P.1.toLinearMap : Set (EuclideanSpace ℝ (Fin m))) M} :=
        measureReal_mono hM_sub

/-- **Gordon's Escape Through a Mesh on the Grassmannian (Gordon–Rudelson–Vershynin form).**
For `n ≤ m` and any `M ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1` with
`ω(M) ≤ (m - n) / √(m - n + 1)`,
`1 - 2.5 * exp (-(1 / 18) * ((m - n) / √(m - n + 1) - ω(M)) ^ 2) ≤`
`(grassmannianMeasure m n hnm).real {P | Disjoint (range P) M}`. -/
theorem grassmannianMeasure_disjoint_range_ge {m n : ℕ} (hnm : n ≤ m)
    {M : Set (EuclideanSpace ℝ (Fin m))} (hM : M ⊆ Metric.sphere 0 1)
    (hw : ProbabilityTheory.gaussianWidthSet M ≤
      ((m - n : ℕ) : ℝ) / Real.sqrt (((m - n : ℕ) : ℝ) + 1)) :
    1 - 2.5 * Real.exp (-(1 / 18 : ℝ) *
        (((m - n : ℕ) : ℝ) / Real.sqrt (((m - n : ℕ) : ℝ) + 1) -
          ProbabilityTheory.gaussianWidthSet M) ^ 2) ≤
      (grassmannianMeasure m n hnm).real
        {P | Disjoint (LinearMap.range P.1.toLinearMap : Set (EuclideanSpace ℝ (Fin m))) M} := by
  have hexp_base := grassmannianMeasure_disjoint_range_ge_exp hnm hM hw
  set d : ℝ := ((m - n : ℕ) : ℝ) / Real.sqrt (((m - n : ℕ) : ℝ) + 1) -
    ProbabilityTheory.gaussianWidthSet M
  have harg : -d ^ 2 / 2 ≤ -(1 / 18 : ℝ) * d ^ 2 := by
    have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
    linarith
  have hcmp : Real.exp (-d ^ 2 / 2) ≤ 2.5 * Real.exp (-(1 / 18 : ℝ) * d ^ 2) := by
    calc Real.exp (-d ^ 2 / 2)
      _ ≤ Real.exp (-(1 / 18 : ℝ) * d ^ 2) := Real.exp_le_exp.mpr harg
      _ = 1 * Real.exp (-(1 / 18 : ℝ) * d ^ 2) := (one_mul _).symm
      _ ≤ 2.5 * Real.exp (-(1 / 18 : ℝ) * d ^ 2) :=
          mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le
  linarith

end GrassmannianEscape

end MeasureTheory

namespace ProbabilityTheory

section GaussianMatrixEscape

/-- **Gordon's Escape Through a Mesh for standard Gaussian column spaces (sharp exponential form).**
If `n ≤ m`, `M ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1`, and
`ω(M) ≤ (m - n) / √(m - n + 1)`, then
`1 - exp (-((m - n) / √(m - n + 1) - ω(M)) ^ 2 / 2)` bounds below the `stdGaussianMatrix m n`
probability that the column span of `A` is disjoint from `M`. -/
theorem gordonEscape_stdGaussianMatrix_range_exp {m n : ℕ} (hnm : n ≤ m)
    {M : Set (EuclideanSpace ℝ (Fin m))} (hM : M ⊆ Metric.sphere 0 1)
    (hw : gaussianWidthSet M ≤ ((m - n : ℕ) : ℝ) / Real.sqrt (((m - n : ℕ) : ℝ) + 1)) :
    1 - Real.exp (-(((m - n : ℕ) : ℝ) / Real.sqrt (((m - n : ℕ) : ℝ) + 1) -
        gaussianWidthSet M) ^ 2 / 2) ≤
      (TauCeti.Probability.stdGaussianMatrix m n).real
        {A : Matrix (Fin m) (Fin n) ℝ |
          Disjoint (LinearMap.range ((EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearMap ∘ₗ
            A.mulVecLin) : Set (EuclideanSpace ℝ (Fin m))) M} := by
  rcases M.eq_empty_or_nonempty with rfl | hMne
  · have huniv : {A : Matrix (Fin m) (Fin n) ℝ |
        Disjoint (LinearMap.range ((EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearMap ∘ₗ
          A.mulVecLin) : Set (EuclideanSpace ℝ (Fin m))) ∅} = Set.univ := by
      ext A; simp
    rw [huniv, probReal_univ]
    have hexp : 0 < Real.exp (-(((m - n : ℕ) : ℝ) / Real.sqrt (((m - n : ℕ) : ℝ) + 1) -
        gaussianWidthSet (∅ : Set (EuclideanSpace ℝ (Fin m)))) ^ 2 / 2) := Real.exp_pos _
    linarith
  let K : Set (EuclideanSpace ℝ (Fin m)) := closure M
  have hK_sub : K ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 :=
    Metric.isClosed_sphere.closure_subset_iff.mpr hM
  have hK_compact : IsCompact K := (isCompact_sphere 0 1).of_isClosed_subset isClosed_closure hK_sub
  have hMbdd : Bornology.IsBounded M := Metric.isBounded_sphere.subset hM
  let S_grK : Set (MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin m)) n) :=
    {P | Disjoint (LinearMap.range P.1.toLinearMap : Set (EuclideanSpace ℝ (Fin m))) K}
  have hS_grK_meas : MeasurableSet S_grK :=
    (MeasureTheory.isOpen_disjoint_range_of_isCompact hK_compact).measurableSet
  have hM_le_K :
      1 - Real.exp (-(((m - n : ℕ) : ℝ) / Real.sqrt (((m - n : ℕ) : ℝ) + 1) -
          gaussianWidthSet M) ^ 2 / 2) ≤
        (grassmannianMeasure m n hnm).real S_grK := by
    have hcl_w : gaussianWidthSet K = gaussianWidthSet M :=
      MeasureTheory.gaussianWidthSet_closure hMbdd
    simpa only [hcl_w] using
      MeasureTheory.grassmannianMeasure_disjoint_range_ge_exp hnm hK_sub (by linarith)
  have hmap_eq : (stdGaussianMatrix m n).real (rangeProjOrStd m n hnm ⁻¹' S_grK) =
      (grassmannianMeasure m n hnm).real S_grK := by
    have hmeas : Measurable (rangeProjOrStd m n hnm) := measurable_rangeProjOrStd m n hnm
    have hpush : (stdGaussianMatrix m n).map (rangeProjOrStd m n hnm) =
        grassmannianMeasure m n hnm := by
      rw [← MeasureTheory.stdGaussianMatrixMeasure_eq_stdGaussianMatrix]
      exact map_rangeProjOrStd_stdGaussianMatrixMeasure_eq_grassmannianMeasure m n hnm
    simp only [Measure.real, ← hpush, Measure.map_apply hmeas hS_grK_meas]
  have hfull_ae :
      ∀ᵐ A ∂stdGaussianMatrix m n,
        Module.finrank ℝ (LinearMap.range ((EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearMap ∘ₗ
          A.mulVecLin)) = n := by
    rw [← MeasureTheory.stdGaussianMatrixMeasure_eq_stdGaussianMatrix]
    exact ae_finrank_range_stdGaussianMatrixMeasure m n hnm
  have hpre_ae : (rangeProjOrStd m n hnm ⁻¹' S_grK : Set _) =ᵐ[stdGaussianMatrix m n]
      ((rangeProjOrStd m n hnm ⁻¹' S_grK) ∩
        {A : Matrix (Fin m) (Fin n) ℝ |
          Module.finrank ℝ (LinearMap.range ((EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearMap ∘ₗ
            A.mulVecLin)) = n} : Set _) := by
    filter_upwards [hfull_ae] with A hA
    exact ⟨fun h ↦ ⟨h, hA⟩, fun h ↦ h.1⟩
  have hpre_sub : (rangeProjOrStd m n hnm ⁻¹' S_grK) ∩
      {A : Matrix (Fin m) (Fin n) ℝ |
        Module.finrank ℝ (LinearMap.range ((EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearMap ∘ₗ
          A.mulVecLin)) = n} ⊆
      {A : Matrix (Fin m) (Fin n) ℝ |
        Disjoint (LinearMap.range ((EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearMap ∘ₗ
          A.mulVecLin) : Set (EuclideanSpace ℝ (Fin m))) M} := by
    rintro A ⟨hAK, hArank⟩
    have hrange : LinearMap.range (rangeProjOrStd m n hnm A).1.toLinearMap =
        LinearMap.range ((EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearMap ∘ₗ A.mulVecLin) := by
      rw [coe_rangeProjOrStd_of_finrank_eq hnm hArank, Submodule.range_starProjection]
    have hK_disj : Disjoint (LinearMap.range ((EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearMap ∘ₗ
        A.mulVecLin) : Set (EuclideanSpace ℝ (Fin m))) K := by
      have hAK' : Disjoint (LinearMap.range (rangeProjOrStd m n hnm A).1.toLinearMap :
          Set (EuclideanSpace ℝ (Fin m))) K := hAK
      rwa [hrange] at hAK'
    exact hK_disj.mono_right subset_closure
  calc 1 - Real.exp (-(((m - n : ℕ) : ℝ) / Real.sqrt (((m - n : ℕ) : ℝ) + 1) -
          gaussianWidthSet M) ^ 2 / 2)
      ≤ (grassmannianMeasure m n hnm).real S_grK := hM_le_K
    _ = (stdGaussianMatrix m n).real (rangeProjOrStd m n hnm ⁻¹' S_grK) := hmap_eq.symm
    _ = (stdGaussianMatrix m n).real ((rangeProjOrStd m n hnm ⁻¹' S_grK) ∩
          {A : Matrix (Fin m) (Fin n) ℝ |
            Module.finrank ℝ (LinearMap.range
              ((EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearMap ∘ₗ A.mulVecLin)) = n}) := by
          simp only [Measure.real, measure_congr hpre_ae]
    _ ≤ (stdGaussianMatrix m n).real
          {A : Matrix (Fin m) (Fin n) ℝ |
            Disjoint (LinearMap.range ((EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearMap ∘ₗ
              A.mulVecLin) : Set (EuclideanSpace ℝ (Fin m))) M} :=
          measureReal_mono hpre_sub

/-- **Gordon's Escape Through a Mesh for standard Gaussian column spaces
(Gordon–Rudelson–Vershynin form).**
For `n ≤ m`, `M ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1`, and
`ω(M) ≤ (m - n) / √(m - n + 1)`,
`1 - 2.5 * exp (-(1 / 18) * ((m - n) / √(m - n + 1) - ω(M)) ^ 2)` bounds below the
`stdGaussianMatrix m n` probability that the column span of `A` is disjoint from `M`. -/
theorem gordonEscape_stdGaussianMatrix_range {m n : ℕ} (hnm : n ≤ m)
    {M : Set (EuclideanSpace ℝ (Fin m))} (hM : M ⊆ Metric.sphere 0 1)
    (hw : gaussianWidthSet M ≤ ((m - n : ℕ) : ℝ) / Real.sqrt (((m - n : ℕ) : ℝ) + 1)) :
    1 - 2.5 * Real.exp (-(1 / 18 : ℝ) *
        (((m - n : ℕ) : ℝ) / Real.sqrt (((m - n : ℕ) : ℝ) + 1) - gaussianWidthSet M) ^ 2) ≤
      (TauCeti.Probability.stdGaussianMatrix m n).real
        {A : Matrix (Fin m) (Fin n) ℝ |
          Disjoint (LinearMap.range ((EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearMap ∘ₗ
            A.mulVecLin) : Set (EuclideanSpace ℝ (Fin m))) M} := by
  have hexp_base := gordonEscape_stdGaussianMatrix_range_exp hnm hM hw
  set d : ℝ := ((m - n : ℕ) : ℝ) / Real.sqrt (((m - n : ℕ) : ℝ) + 1) - gaussianWidthSet M
  have harg : -d ^ 2 / 2 ≤ -(1 / 18 : ℝ) * d ^ 2 := by
    have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
    linarith
  have hcmp : Real.exp (-d ^ 2 / 2) ≤ 2.5 * Real.exp (-(1 / 18 : ℝ) * d ^ 2) := by
    calc Real.exp (-d ^ 2 / 2)
      _ ≤ Real.exp (-(1 / 18 : ℝ) * d ^ 2) := Real.exp_le_exp.mpr harg
      _ = 1 * Real.exp (-(1 / 18 : ℝ) * d ^ 2) := (one_mul _).symm
      _ ≤ 2.5 * Real.exp (-(1 / 18 : ℝ) * d ^ 2) :=
          mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le
  linarith

end GaussianMatrixEscape

end ProbabilityTheory

namespace MeasureTheory

section PlanarWitness

private lemma gaussianWidthSet_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (u v : E) :
    ProbabilityTheory.gaussianWidthSet ({u, v} : Set E) =
      ‖u - v‖ * Real.sqrt (2 / Real.pi) / 2 := by
  rw [ProbabilityTheory.gaussianWidthSet_def]
  have hpt : ∀ g : E, sSup ((fun w ↦ ⟪g, w⟫) '' ({u, v} : Set E)) =
      (⟪g, u⟫ + ⟪g, v⟫ + |⟪g, u - v⟫|) / 2 := fun g ↦ by
    have himg : (fun w ↦ ⟪g, w⟫) '' ({u, v} : Set E) = {⟪g, u⟫, ⟪g, v⟫} :=
      Set.image_pair _ _ _
    rw [himg, csSup_pair, inner_sub_right]
    rcases le_total ⟪g, u⟫ ⟪g, v⟫ with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  simp_rw [hpt]
  let μ := stdGaussian E
  have hInt1 : Integrable (fun g : E ↦ ⟪g, u⟫) μ := by
    have heq : (fun g : E ↦ ⟪g, u⟫) = fun g ↦ ⟪u, g⟫ := funext fun g ↦ real_inner_comm u g
    rw [heq]
    exact (memLp_inner_stdGaussian u 1 ENNReal.one_ne_top).integrable le_rfl
  have hInt2 : Integrable (fun g : E ↦ ⟪g, v⟫) μ := by
    have heq : (fun g : E ↦ ⟪g, v⟫) = fun g ↦ ⟪v, g⟫ := funext fun g ↦ real_inner_comm v g
    rw [heq]
    exact (memLp_inner_stdGaussian v 1 ENNReal.one_ne_top).integrable le_rfl
  have hInt3 : Integrable (fun g : E ↦ |⟪g, u - v⟫|) μ := by
    have heq : (fun g : E ↦ ⟪g, u - v⟫) = fun g ↦ ⟪u - v, g⟫ :=
      funext fun g ↦ real_inner_comm (u - v) g
    have h := ((memLp_inner_stdGaussian (u - v) 1 ENNReal.one_ne_top).integrable le_rfl).norm
    simp_rw [← heq, Real.norm_eq_abs] at h
    exact h
  have h01 : ∫ g : E, ⟪g, u⟫ ∂μ = 0 := by
    have heq : (fun g : E ↦ ⟪g, u⟫) = innerSL ℝ u := by
      funext g; rw [real_inner_comm, innerSL_apply_apply]
    rw [heq]
    exact integral_strongDual_stdGaussian (innerSL ℝ u)
  have h02 : ∫ g : E, ⟪g, v⟫ ∂μ = 0 := by
    have heq : (fun g : E ↦ ⟪g, v⟫) = innerSL ℝ v := by
      funext g; rw [real_inner_comm, innerSL_apply_apply]
    rw [heq]
    exact integral_strongDual_stdGaussian (innerSL ℝ v)
  have hL : μ.map (innerSL ℝ (u - v)) = gaussianReal 0 (‖u - v‖₊ ^ 2) := by
    have hmap := IsGaussian.map_eq_gaussianReal (μ := μ) (innerSL ℝ (u - v))
    have hm : μ[innerSL ℝ (u - v)] = 0 := integral_strongDual_stdGaussian (innerSL ℝ (u - v))
    have hv : Var[innerSL ℝ (u - v); μ] = ‖u - v‖ ^ 2 := by
      rw [variance_dual_stdGaussian (innerSL ℝ (u - v)), innerSL_apply_norm]
    rw [hmap, hm, hv]
    congr 1
    ext
    rw [Real.coe_toNNReal _ (sq_nonneg _), NNReal.coe_pow, coe_nnNorm]
  have h03 : ∫ g : E, |⟪g, u - v⟫| ∂μ = ‖u - v‖ * Real.sqrt (2 / Real.pi) := by
    have heq : (fun g : E ↦ |⟪g, u - v⟫|) = fun g ↦ |innerSL ℝ (u - v) g| := by
      funext g; rw [real_inner_comm, innerSL_apply_apply]
    rw [heq, ← integral_map (innerSL ℝ (u - v)).continuous.measurable.aemeasurable
      continuous_abs.aestronglyMeasurable, hL, integral_abs_gaussianReal]
    rw [NNReal.coe_pow, coe_nnNorm, show 2 * ‖u - v‖ ^ 2 / Real.pi =
        ‖u - v‖ ^ 2 * (2 / Real.pi) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  simp_rw [div_eq_mul_inv]
  have h12 : Integrable (fun g : E ↦ ⟪g, u⟫ + ⟪g, v⟫) μ := hInt1.add hInt2
  rw [integral_mul_const, integral_add h12 hInt3, integral_add hInt1 hInt2,
    h01, h02, zero_add, zero_add, h03]
  ring

/-- **Non-degenerate planar Grassmannian escape witness (`m = 2`, `n = 1`).**
The two-point unit-sphere subset `M = {e₀, (3/5, 4/5)} ⊆ S¹` satisfies
`0 < ω(M) < 1 / √2` and gives a strictly positive Grassmannian escape probability bound. -/
theorem exists_grassmannianMeasure_disjoint_witness_fin_two :
    ∃ M : Set (EuclideanSpace ℝ (Fin 2)),
      M.Nonempty ∧ M ⊆ Metric.sphere 0 1 ∧
        0 < ProbabilityTheory.gaussianWidthSet M ∧
        ProbabilityTheory.gaussianWidthSet M <
          ((2 - 1 : ℕ) : ℝ) / Real.sqrt (((2 - 1 : ℕ) : ℝ) + 1) ∧
        0 < 1 - Real.exp (-(((2 - 1 : ℕ) : ℝ) / Real.sqrt (((2 - 1 : ℕ) : ℝ) + 1) -
            ProbabilityTheory.gaussianWidthSet M) ^ 2 / 2) ∧
        1 - Real.exp (-(((2 - 1 : ℕ) : ℝ) / Real.sqrt (((2 - 1 : ℕ) : ℝ) + 1) -
            ProbabilityTheory.gaussianWidthSet M) ^ 2 / 2) ≤
          (grassmannianMeasure 2 1 (by decide)).real
            {P | Disjoint (LinearMap.range P.1.toLinearMap : Set (EuclideanSpace ℝ (Fin 2)))
              M} := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let u1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, 4 / 5]
  let M : Set (EuclideanSpace ℝ (Fin 2)) := {e0, u1}
  have he0_sph : e0 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    dsimp only [e0]
    rw [PiLp.norm_single, norm_one]
  have hu1_norm : ‖u1‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    dsimp only [u1]
    norm_num
  have hM_ne : M.Nonempty := ⟨e0, Set.mem_insert _ _⟩
  have hM_sub : M ⊆ Metric.sphere 0 1 := by
    rintro x (rfl | rfl)
    · exact he0_sph
    · rw [Metric.mem_sphere, dist_zero_right]
      exact hu1_norm
  have hdiff_sq : ‖e0 - u1‖ ^ 2 = (4 / 5 : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have h0 : (e0 - u1) 0 = 2 / 5 := by
      simp only [e0, u1, Fin.isValue, PiLp.sub_apply, PiLp.single_eq_same, Matrix.cons_val_zero]
      norm_num
    have h1 : (e0 - u1) 1 = -(4 / 5 : ℝ) := by
      simp only [e0, u1, Fin.isValue, PiLp.sub_apply, ne_eq, one_ne_zero, not_false_eq_true,
        PiLp.single_eq_of_ne, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_sub]
    rw [h0, h1]
    norm_num
  have hdiff_pos : 0 < ‖e0 - u1‖ := by
    have hnn : 0 ≤ ‖e0 - u1‖ := norm_nonneg _
    nlinarith
  have hw_eq : ProbabilityTheory.gaussianWidthSet M = ‖e0 - u1‖ * Real.sqrt (2 / Real.pi) / 2 :=
    gaussianWidthSet_pair e0 u1
  have hw_pos : 0 < ProbabilityTheory.gaussianWidthSet M := by
    rw [hw_eq]
    have hsqrt_pos : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.mpr (by positivity [Real.pi_pos])
    positivity
  have hw_sq_lt : (ProbabilityTheory.gaussianWidthSet M) ^ 2 < 1 / 2 := by
    rw [hw_eq, div_pow, mul_pow, hdiff_sq,
      Real.sq_sqrt (by positivity [Real.pi_pos])]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hnum : (4 / 5 : ℝ) * (2 / Real.pi) / 2 ^ 2 = 2 / (5 * Real.pi) := by ring
    rw [hnum]
    have hlt : 2 / (5 * Real.pi) < 2 / (5 * (3 : ℝ)) := by
      gcongr
    linarith
  have hw_lt : ProbabilityTheory.gaussianWidthSet M <
      ((2 - 1 : ℕ) : ℝ) / Real.sqrt (((2 - 1 : ℕ) : ℝ) + 1) := by
    have hrhs_sq : (((2 - 1 : ℕ) : ℝ) / Real.sqrt (((2 - 1 : ℕ) : ℝ) + 1)) ^ 2 = 1 / 2 := by
      have hs : Real.sqrt (((2 - 1 : ℕ) : ℝ) + 1) ^ 2 = 2 := by
        rw [Real.sq_sqrt (by norm_num)]
        norm_num
      rw [div_pow, hs]
      norm_num
    have hnn : 0 ≤ ProbabilityTheory.gaussianWidthSet M := hw_pos.le
    have hnn_r : 0 ≤ ((2 - 1 : ℕ) : ℝ) / Real.sqrt (((2 - 1 : ℕ) : ℝ) + 1) := by positivity
    nlinarith
  have hgap_pos : 0 < ((2 - 1 : ℕ) : ℝ) / Real.sqrt (((2 - 1 : ℕ) : ℝ) + 1) -
      ProbabilityTheory.gaussianWidthSet M := sub_pos.mpr hw_lt
  have hexp_lt : Real.exp (-(((2 - 1 : ℕ) : ℝ) / Real.sqrt (((2 - 1 : ℕ) : ℝ) + 1) -
      ProbabilityTheory.gaussianWidthSet M) ^ 2 / 2) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hsq_pos : 0 < (((2 - 1 : ℕ) : ℝ) / Real.sqrt (((2 - 1 : ℕ) : ℝ) + 1) -
        ProbabilityTheory.gaussianWidthSet M) ^ 2 := sq_pos_of_pos hgap_pos
    linarith
  refine ⟨M, hM_ne, hM_sub, hw_pos, hw_lt, sub_pos.mpr hexp_lt,
    grassmannianMeasure_disjoint_range_ge_exp (by decide) hM_sub hw_lt.le⟩

end PlanarWitness

end MeasureTheory

namespace ProbabilityTheory

section PlanarSingletonWitness

/-- **Planar singleton escape witness (`m = 2`, `n = 1`):** for `M = {e₀} ⊆ S¹`,
`ω(M) = 0` and `(stdGaussianMatrix 2 1).real {A | Disjoint (range A) {e₀}} ≥ 1 - exp (-1 / 4)`. -/
theorem gordonEscape_stdGaussianMatrix_range_singleton_fin_two :
    1 - Real.exp (-(1 : ℝ) / 4) ≤
      (TauCeti.Probability.stdGaussianMatrix 2 1).real
        {A : Matrix (Fin 2) (Fin 1) ℝ |
          Disjoint (LinearMap.range ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toLinearMap ∘ₗ
            A.mulVecLin) : Set (EuclideanSpace ℝ (Fin 2)))
            {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}} := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hM : ({e0} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.sphere 0 1 := by
    intro u hu
    rw [Set.mem_singleton_iff.mp hu, Metric.mem_sphere, dist_zero_right]
    dsimp only [e0]
    rw [PiLp.norm_single, norm_one]
  have hw_zero : gaussianWidthSet ({e0} : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
    gaussianWidthSet_singleton e0
  have hw_le : gaussianWidthSet ({e0} : Set (EuclideanSpace ℝ (Fin 2))) ≤
      ((2 - 1 : ℕ) : ℝ) / Real.sqrt (((2 - 1 : ℕ) : ℝ) + 1) := by
    rw [hw_zero]; positivity
  have h := gordonEscape_stdGaussianMatrix_range_exp (m := 2) (n := 1) (by decide) hM hw_le
  have hval : -(((2 - 1 : ℕ) : ℝ) / Real.sqrt (((2 - 1 : ℕ) : ℝ) + 1) -
      gaussianWidthSet ({e0} : Set (EuclideanSpace ℝ (Fin 2)))) ^ 2 / 2 = -(1 : ℝ) / 4 := by
    rw [hw_zero, sub_zero, div_pow,
      show Real.sqrt (((2 - 1 : ℕ) : ℝ) + 1) ^ 2 = 2 by
        rw [Real.sq_sqrt (by norm_num)]; norm_num]
    norm_num
  simpa only [hval] using h

end PlanarSingletonWitness

end ProbabilityTheory
