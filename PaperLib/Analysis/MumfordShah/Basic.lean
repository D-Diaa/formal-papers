module

public import PaperLib.Analysis.MumfordShah.Defs

import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Planar Mumford–Shah Functional: Minimizer Symmetries and Basic Properties

Symmetry and invariance properties of absolute global minimizers, topological and geometric
properties of normalized crack sets, almost-everywhere congruence for Dirichlet minimizers, and
nontrivial positive and negative witnesses for the planar Mumford–Shah problem.

## Main declarations

- `MeasureTheory.IsAbsoluteGlobalMinimizer.congr_ae`,
  `MeasureTheory.IsAbsoluteGlobalMinimizer.add_const`,
  `MeasureTheory.IsAbsoluteGlobalMinimizer.neg`,
  `MeasureTheory.IsAbsoluteGlobalMinimizer.smul_sign`,
  `MeasureTheory.IsAbsoluteGlobalMinimizer.comp_affineIsometryEquiv`,
  `MeasureTheory.IsAbsoluteGlobalMinimizer.comp_unitMul`,
  `MeasureTheory.IsAbsoluteGlobalMinimizer.rescale`: invariance of absolute global minimizers under
  a.e. modification, vertical shifts, sign flips, planar affine isometries, unit complex rotations,
  and Mumford–Shah blow-up rescalings.
- `MeasureTheory.IsNormalizedSet.closure_eq`, `MeasureTheory.IsNormalizedSet.accPt`,
  `MeasureTheory.IsNormalizedSet.comp_affineIsometryEquiv`,
  `MeasureTheory.IsNormalizedSet.rescale`: basic topological and geometric properties of normalized
  crack sets.
- `MeasureTheory.msDirichletEnergy_const_empty`, `MeasureTheory.msDirichletEnergy_congr_ae`,
  `MeasureTheory.IsMSDirichletAdmissible.volume_eq_zero`,
  `MeasureTheory.IsMSDirichletAdmissible.congr_ae`,
  `MeasureTheory.IsMSDirichletMinimizer.congr_ae`,
  `MeasureTheory.IsNormalizedMSDirichletMinimizer.congr_ae`: basic properties of the Dirichlet
  Mumford–Shah problem.
- `MeasureTheory.isNormalizedSet_unitSegment`, `MeasureTheory.not_isNormalizedSet_singleton`,
  `MeasureTheory.not_isAbsoluteGlobalMinimizer_zero_unitSegment`,
  `MeasureTheory.isNormalizedMSDirichletMinimizer_const_empty`,
  `MeasureTheory.not_isMSDirichletMinimizer_zero_unitSegment`: nontrivial positive and negative
  witnesses.
-/

public section

namespace MeasureTheory

open Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

/-! ### Symmetries of absolute global minimizers -/

section GlobalMinimizerSymmetries

variable {u v : ℂ → ℝ} {K : Set ℂ}

/-- Almost-everywhere modification on `Kᶜ` preserves absolute global minimizers. -/
theorem IsAbsoluteGlobalMinimizer.congr_ae (h : IsAbsoluteGlobalMinimizer u K)
    (huv : u =ᵐ[volume.restrict Kᶜ] v) : IsAbsoluteGlobalMinimizer v K := by
  refine isAbsoluteGlobalMinimizer_iff.2
    ⟨h.isMSAdmissible.congr_ae huv, fun B hBo hBb w J hwJ hagree ↦ ?_⟩
  rw [← mumfordShahEnergy_congr_ae h.isClosed huv]
  obtain ⟨C, hCc, hCB, hJK, hwv⟩ := agreesOutsideCompactIn_iff.1 hagree
  refine h.energy_le hBo hBb hwJ (agreesOutsideCompactIn_iff.2 ⟨C, hCc, hCB, hJK, hwv.trans ?_⟩)
  exact ae_mono (Measure.restrict_mono (sdiff_subset_compl Cᶜ K) le_rfl) huv.symm

/-- Adding a real constant preserves absolute global minimizers. -/
theorem IsAbsoluteGlobalMinimizer.add_const (h : IsAbsoluteGlobalMinimizer u K) (c : ℝ) :
    IsAbsoluteGlobalMinimizer (fun z ↦ u z + c) K := by
  refine isAbsoluteGlobalMinimizer_iff.2
    ⟨h.isMSAdmissible.add_const c, fun B hBo hBb v J hvJ hagree ↦ ?_⟩
  rw [mumfordShahEnergy_add_const h.isClosed c]
  obtain ⟨C, hCc, hCB, hJK, hvu⟩ := agreesOutsideCompactIn_iff.1 hagree
  have hagree' : AgreesOutsideCompactIn u K (fun z ↦ v z + (-c)) J B :=
    agreesOutsideCompactIn_iff.2 ⟨C, hCc, hCB, hJK, hvu.mono fun _ hz ↦ by linarith⟩
  have hle := h.energy_le hBo hBb (hvJ.add_const (-c)) hagree'
  rwa [mumfordShahEnergy_add_const hvJ.isClosed (-c)] at hle

/-- Negation preserves absolute global minimizers. -/
theorem IsAbsoluteGlobalMinimizer.neg (h : IsAbsoluteGlobalMinimizer u K) :
    IsAbsoluteGlobalMinimizer (-u) K := by
  refine isAbsoluteGlobalMinimizer_iff.2
    ⟨h.isMSAdmissible.neg, fun B hBo hBb v J hvJ hagree ↦ ?_⟩
  rw [mumfordShahEnergy_neg h.isClosed]
  obtain ⟨C, hCc, hCB, hJK, hvu⟩ := agreesOutsideCompactIn_iff.1 hagree
  have hagree' : AgreesOutsideCompactIn u K (-v) J B := agreesOutsideCompactIn_iff.2
    ⟨C, hCc, hCB, hJK, hvu.mono fun _ hz ↦ by simp only [Pi.neg_apply] at hz ⊢; linarith⟩
  have hle := h.energy_le hBo hBb hvJ.neg hagree'
  rwa [mumfordShahEnergy_neg hvJ.isClosed] at hle

/-- Multiplying by a sign `σ : ℝ` (`|σ| = 1`) preserves absolute global minimizers. -/
theorem IsAbsoluteGlobalMinimizer.smul_sign (h : IsAbsoluteGlobalMinimizer u K) {σ : ℝ}
    (hσ : |σ| = 1) : IsAbsoluteGlobalMinimizer (fun z ↦ σ * u z) K := by
  rcases eq_or_eq_neg_of_abs_eq hσ with rfl | rfl
  · simpa using h
  · have heq : (fun z ↦ (-1 : ℝ) * u z) = -u := funext fun z ↦ by simp
    rw [heq]; exact h.neg

private theorem affineIsometryEquiv_apply (e : ℂ ≃ᵃⁱ[ℝ] ℂ) (z : ℂ) :
    e z = e.linearIsometryEquiv.toContinuousLinearEquiv z + e 0 := by simpa using e.map_vadd 0 z

private theorem measurePreserving_affineIsometryEquiv (e : ℂ ≃ᵃⁱ[ℝ] ℂ) :
    MeasurePreserving e volume volume := by
  have heq : (e : ℂ → ℂ) = (fun w ↦ w + e 0) ∘ (e.linearIsometryEquiv : ℂ → ℂ) :=
    funext fun z ↦ affineIsometryEquiv_apply e z
  rw [heq]
  exact (measurePreserving_add_right volume (e 0)).comp e.linearIsometryEquiv.measurePreserving

private theorem AgreesOutsideCompactIn.comp_affineIsometryEquiv {J B : Set ℂ}
    (h : AgreesOutsideCompactIn u K v J B) (e : ℂ ≃ᵃⁱ[ℝ] ℂ) :
    AgreesOutsideCompactIn (u ∘ e) (e ⁻¹' K) (v ∘ e) (e ⁻¹' J) (e ⁻¹' B) := by
  obtain ⟨C, hCc, hCB, hJK, hvu⟩ := agreesOutsideCompactIn_iff.1 h
  refine agreesOutsideCompactIn_iff.2
    ⟨e ⁻¹' C, e.toHomeomorph.isCompact_preimage.2 hCc, preimage_mono hCB, ?_, ?_⟩
  · rw [← preimage_sdiff, ← preimage_sdiff, hJK]
  · have heq : (e ⁻¹' C)ᶜ \ (e ⁻¹' K) = e ⁻¹' (Cᶜ \ K) := by
      rw [← preimage_compl, ← preimage_sdiff]
    rw [heq]
    have hmp' := (measurePreserving_affineIsometryEquiv e).restrict_preimage_emb
      e.toHomeomorph.toMeasurableEquiv.measurableEmbedding (Cᶜ \ K)
    exact hmp'.quasiMeasurePreserving.ae_eq_comp hvu

/-- Precomposition with a planar affine isometry preserves absolute global minimizers. -/
theorem IsAbsoluteGlobalMinimizer.comp_affineIsometryEquiv (h : IsAbsoluteGlobalMinimizer u K)
    (e : ℂ ≃ᵃⁱ[ℝ] ℂ) : IsAbsoluteGlobalMinimizer (u ∘ e) (e ⁻¹' K) := by
  refine isAbsoluteGlobalMinimizer_iff.2
    ⟨h.isMSAdmissible.comp_affineIsometryEquiv e, fun B hBo hBb v J hvJ hagree ↦ ?_⟩
  have hpre : e.symm ⁻¹' B = e '' B := by
    ext w
    simp only [mem_preimage, mem_image]
    exact ⟨fun hw ↦ ⟨e.symm w, hw, e.apply_symm_apply w⟩, fun ⟨x, hx, hxw⟩ ↦ by
      rw [← hxw, e.symm_apply_apply]; exact hx⟩
  have hagree' : AgreesOutsideCompactIn u K (v ∘ e.symm) (e.symm ⁻¹' J) (e '' B) := by
    have h1 := hagree.comp_affineIsometryEquiv e.symm
    have he1 : (u ∘ e) ∘ e.symm = u := funext fun w ↦ by simp
    have he2 : e.symm ⁻¹' (e ⁻¹' K) = K := by ext w; simp
    rwa [he1, he2, hpre] at h1
  have hle := h.energy_le (e.toHomeomorph.isOpenMap B hBo)
    (e.isometry.lipschitzWith.isBounded_image hBb) (hvJ.comp_affineIsometryEquiv e.symm) hagree'
  have hLHS : mumfordShahEnergy (u ∘ e) (e ⁻¹' K) B = mumfordShahEnergy u K (e '' B) := by
    conv_lhs => rw [(e.injective.preimage_image B).symm]
    exact mumfordShahEnergy_comp_affineIsometryEquiv e h.isClosed
  have hRHS : mumfordShahEnergy (v ∘ e.symm) (e.symm ⁻¹' J) (e '' B) =
      mumfordShahEnergy v J B := by
    rw [← hpre, mumfordShahEnergy_comp_affineIsometryEquiv e.symm hvJ.isClosed]
  rw [hLHS, ← hRHS]
  exact hle

private noncomputable def unitMulAffineIsometryEquiv {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ℂ ≃ᵃⁱ[ℝ] ℂ :=
  LinearIsometryEquiv.toAffineIsometryEquiv
    { toFun := fun z ↦ ζ * z
      invFun := fun w ↦ ζ⁻¹ * w
      left_inv := fun z ↦ by
        have hζ0 : ζ ≠ 0 := fun h ↦ by simp [h] at hζ
        simp [← mul_assoc, inv_mul_cancel₀ hζ0]
      right_inv := fun w ↦ by
        have hζ0 : ζ ≠ 0 := fun h ↦ by simp [h] at hζ
        simp [← mul_assoc, mul_inv_cancel₀ hζ0]
      map_add' := fun z₁ z₂ ↦ mul_add ζ z₁ z₂
      map_smul' := fun r z ↦ by simp [Complex.real_smul, mul_left_comm]
      norm_map' := fun z ↦ by simp [hζ] }

/-- Rotation by a unit complex number `ζ` (`‖ζ‖ = 1`) preserves absolute global minimizers. -/
theorem IsAbsoluteGlobalMinimizer.comp_unitMul (h : IsAbsoluteGlobalMinimizer u K) {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) : IsAbsoluteGlobalMinimizer (fun z ↦ u (ζ * z)) {z | ζ * z ∈ K} :=
  h.comp_affineIsometryEquiv (unitMulAffineIsometryEquiv hζ)

private noncomputable def msRescaleHomeomorph (p : ℂ) {r : ℝ} (hr : r ≠ 0) :
    ℂ ≃ₜ ℂ where
  toFun z := p + (r : ℂ) * z
  invFun w := -((r⁻¹ : ℝ) * p) + (r⁻¹ : ℝ) * w
  left_inv z := by
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
    rw [Complex.ofReal_inv]; field_simp [hrC]; ring
  right_inv w := by
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
    rw [Complex.ofReal_inv]; field_simp [hrC]; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem measurePreserving_msRescale (p : ℂ) {r : ℝ} (hr : 0 < r) :
    MeasurePreserving (fun z : ℂ ↦ p + (r : ℂ) * z) volume
      (ENNReal.ofReal ((r ^ 2)⁻¹) • (volume : Measure ℂ)) := by
  refine ⟨by fun_prop, ?_⟩
  have hsmul : Measure.map (fun z : ℂ ↦ r • z) (volume : Measure ℂ) =
      ENNReal.ofReal ((r ^ 2)⁻¹) • (volume : Measure ℂ) := by
    rw [Measure.map_addHaar_smul (volume : Measure ℂ) hr.ne', Complex.finrank_real_complex,
      abs_of_pos (inv_pos.2 (sq_pos_of_pos hr))]
  have hcomp : (fun z : ℂ ↦ p + (r : ℂ) * z) =
      (fun w : ℂ ↦ p + w) ∘ (fun z : ℂ ↦ r • z) :=
    funext fun z ↦ by simp [Complex.real_smul]
  rw [hcomp, ← Measure.map_map (continuous_const_add p).measurable
    (continuous_const_smul r).measurable, hsmul, Measure.map_smul,
    (measurePreserving_add_left (volume : Measure ℂ) p).map_eq]
  fun_prop

private theorem AgreesOutsideCompactIn.rescale {J B : Set ℂ}
    (h : AgreesOutsideCompactIn u K v J B) (p : ℂ) {r : ℝ} (hr : 0 < r) :
    AgreesOutsideCompactIn (msRescaleFun p r u) (msRescaleSet p r K)
      (msRescaleFun p r v) (msRescaleSet p r J) (msRescaleSet p r B) := by
  obtain ⟨C, hCc, hCB, hJK, hvu⟩ := agreesOutsideCompactIn_iff.1 h
  set Φ := msRescaleHomeomorph p hr.ne'
  have hCc' : IsCompact (msRescaleSet p r C) := by
    rw [msRescaleSet_def]; exact Φ.isCompact_preimage.2 hCc
  have hCB' : msRescaleSet p r C ⊆ msRescaleSet p r B :=
    fun _ hz ↦ mem_msRescaleSet.2 (hCB (mem_msRescaleSet.1 hz))
  refine agreesOutsideCompactIn_iff.2 ⟨msRescaleSet p r C, hCc', hCB', ?_, ?_⟩
  · rw [← msRescaleSet_sdiff, ← msRescaleSet_sdiff, hJK]
  · have hqmp : QuasiMeasurePreserving (fun z : ℂ ↦ p + (r : ℂ) * z)
        (volume.restrict ((msRescaleSet p r C)ᶜ \ msRescaleSet p r K))
        (volume.restrict (Cᶜ \ K)) := by
      have heq : (msRescaleSet p r C)ᶜ \ msRescaleSet p r K =
          (fun z : ℂ ↦ p + (r : ℂ) * z) ⁻¹' (Cᶜ \ K) := by
        rw [← msRescaleSet_compl, ← msRescaleSet_sdiff, msRescaleSet_def]
      rw [heq]
      have hmp' := (measurePreserving_msRescale p hr).restrict_preimage_emb
        Φ.toMeasurableEquiv.measurableEmbedding (Cᶜ \ K)
      rw [Measure.restrict_smul] at hmp'
      refine ⟨hmp'.measurable.aemeasurable, ?_⟩
      rw [hmp'.map_eq]
      exact Measure.smul_absolutelyContinuous
    filter_upwards [hqmp.ae_eq_comp hvu] with z hz
    simp only [msRescaleFun_apply, Function.comp_apply] at hz ⊢
    rw [hz]

/-- Mumford–Shah blow-up rescaling at any center `p` and scale `r > 0` preserves absolute global
minimizers. -/
theorem IsAbsoluteGlobalMinimizer.rescale (h : IsAbsoluteGlobalMinimizer u K) (p : ℂ) {r : ℝ}
    (hr : 0 < r) : IsAbsoluteGlobalMinimizer (msRescaleFun p r u) (msRescaleSet p r K) := by
  refine isAbsoluteGlobalMinimizer_iff.2
    ⟨h.isMSAdmissible.rescale p hr, fun B hBo hBb v J hvJ hagree ↦ ?_⟩
  set p' : ℂ := -((r⁻¹ : ℝ) * p)
  have hr' : 0 < r⁻¹ := inv_pos.2 hr
  set B' : Set ℂ := msRescaleSet p' r⁻¹ B
  have hagree' :
      AgreesOutsideCompactIn u K (msRescaleFun p' r⁻¹ v) (msRescaleSet p' r⁻¹ J) B' := by
    have h1 := hagree.rescale p' hr'
    rwa [msRescaleFun_inv p hr u, msRescaleSet_inv p hr.ne' K] at h1
  have hB'o : IsOpen B' := by
    rw [show B' = msRescaleSet p' r⁻¹ B from rfl, msRescaleSet_def]
    exact hBo.preimage (by fun_prop)
  have hle := h.energy_le hB'o (isBounded_msRescaleSet p' hr'.ne' hBb) (hvJ.rescale p' hr') hagree'
  have hLHS : mumfordShahEnergy (msRescaleFun p r u) (msRescaleSet p r K) B =
      ENNReal.ofReal r⁻¹ * mumfordShahEnergy u K B' := by
    conv_lhs => rw [(msRescaleSet_inv_left p hr.ne' B).symm]
    exact mumfordShahEnergy_rescale p hr h.isClosed
  have hRHS : mumfordShahEnergy (msRescaleFun p' r⁻¹ v) (msRescaleSet p' r⁻¹ J) B' =
      ENNReal.ofReal r * mumfordShahEnergy v J B := by
    simpa [inv_inv] using mumfordShahEnergy_rescale p' hr' hvJ.isClosed (u := v) (O := B)
  rw [hLHS]
  calc ENNReal.ofReal r⁻¹ * mumfordShahEnergy u K B'
      ≤ ENNReal.ofReal r⁻¹ *
          mumfordShahEnergy (msRescaleFun p' r⁻¹ v) (msRescaleSet p' r⁻¹ J) B' :=
        mul_le_mul_right hle _
    _ = ENNReal.ofReal r⁻¹ * (ENNReal.ofReal r * mumfordShahEnergy v J B) := by rw [hRHS]
    _ = mumfordShahEnergy v J B := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hr.le),
          inv_mul_cancel₀ hr.ne', ENNReal.ofReal_one, one_mul]

end GlobalMinimizerSymmetries

/-! ### Normalized crack sets and Dirichlet minimizer helpers -/

section NormalizedAndDirichlet

variable {B K : Set ℂ} {g u v : ℂ → ℝ}

/-- Every normalized planar set equals its closure. -/
theorem IsNormalizedSet.closure_eq (hK : IsNormalizedSet K) : closure K = K :=
  hK.isClosed.closure_eq

/-- Every point of a normalized planar set is an accumulation point of the set (no isolated
points). -/
theorem IsNormalizedSet.accPt (hK : IsNormalizedSet K) {x : ℂ} (hx : x ∈ K) :
    AccPt x (Filter.principal K) := by
  rw [accPt_principal_iff_clusterPt, clusterPt_principal_iff]
  intro U hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hpos := hK.hausdorffMeasure_inter_ball_pos hx hr
  have hsing : μH[1] ({x} : Set ℂ) = 0 := by
    have := Measure.nullSingletonClass_hausdorff ℂ (d := 1) zero_lt_one
    exact measure_singleton x
  by_contra hnot
  have hsub : K ∩ Metric.ball x r ⊆ {x} := fun y ⟨hyK, hyb⟩ ↦ by
    by_contra hne
    exact hnot ⟨y, hball hyb, hyK, hne⟩
  exact hpos.not_ge ((measure_mono hsub).trans hsing.le)

/-- Planar affine isometries preserve normalized sets. -/
theorem IsNormalizedSet.comp_affineIsometryEquiv (hK : IsNormalizedSet K)
    (e : ℂ ≃ᵃⁱ[ℝ] ℂ) : IsNormalizedSet (e ⁻¹' K) := by
  refine isNormalizedSet_iff.2 ⟨hK.isClosed.preimage e.continuous, fun x hx r hr ↦ ?_⟩
  have hpre : e ⁻¹' K ∩ Metric.ball x r = e ⁻¹' (K ∩ Metric.ball (e x) r) := by
    ext z; simp [e.isometry.dist_eq]
  have hH : μH[1] (e ⁻¹' (K ∩ Metric.ball (e x) r)) = μH[1] (K ∩ Metric.ball (e x) r) :=
    e.toIsometryEquiv.hausdorffMeasure_preimage 1 (K ∩ Metric.ball (e x) r)
  rw [hpre, hH]
  exact hK.hausdorffMeasure_inter_ball_pos hx hr

/-- Positive Mumford–Shah rescaling preserves normalized sets. -/
theorem IsNormalizedSet.rescale (hK : IsNormalizedSet K) (p : ℂ) {r : ℝ} (hr : 0 < r) :
    IsNormalizedSet (msRescaleSet p r K) := by
  refine isNormalizedSet_iff.2 ⟨?_, fun x hx δ hδ ↦ ?_⟩
  · rw [msRescaleSet_def]; exact hK.isClosed.preimage (by fun_prop)
  · have hset : msRescaleSet p r K ∩ Metric.ball x δ =
        msRescaleSet p r (K ∩ Metric.ball (p + (r : ℂ) * x) (r * δ)) := by
      ext z
      simp only [mem_inter_iff, mem_msRescaleSet, Metric.mem_ball, Complex.dist_eq,
        add_sub_add_left_eq_sub, ← mul_sub, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le, mul_lt_mul_iff_right₀ hr]
    rw [hset, hausdorffMeasure_one_msRescaleSet p hr]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (inv_pos.2 hr)).ne'
      (hK.hausdorffMeasure_inter_ball_pos (mem_msRescaleSet.1 hx) (mul_pos hr hδ)).ne'

private theorem sdiff_subset_interior_compl_of_isClosed {K O : Set ℂ} (hK : IsClosed K) :
    O \ K ⊆ (Opens.interior Kᶜ : Set ℂ) := by
  change O \ K ⊆ interior Kᶜ; rw [hK.isOpen_compl.interior_eq]; exact sdiff_subset_compl O K

private theorem piecewise_ae_eq_of_ae_eq_sdiff [DecidablePred (· ∈ B)] (hK : IsClosed K)
    (huv : u =ᵐ[volume.restrict (B \ K)] v) :
    Set.piecewise B u g =ᵐ[volume.restrict Kᶜ] Set.piecewise B v g := by
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null huv
  rw [Measure.restrict_apply hNm] at hN0
  obtain ⟨M, hMsub, hMm, hM0⟩ := exists_measurable_superset_of_null hN0
  have hsub : {z | Set.piecewise B u g z ≠ Set.piecewise B v g z} ⊆ M ∪ K := by
    intro z hz
    by_cases hzK : z ∈ K
    · exact Or.inr hzK
    · by_cases hzB : z ∈ B
      · simp only [mem_ofPred_eq, Set.piecewise_eq_of_mem _ _ _ hzB] at hz
        exact Or.inl (hMsub ⟨hNsub hz, hzB, hzK⟩)
      · simp only [mem_ofPred_eq, Set.piecewise_eq_of_notMem _ _ _ hzB, ne_eq, not_true_eq_false]
          at hz
  refine measure_mono_null hsub ?_
  rw [Measure.restrict_apply (hMm.union hK.measurableSet)]
  exact measure_mono_null (fun z ⟨hz, hzK⟩ ↦ hz.resolve_right hzK) hM0

/-- A constant function matching a constant boundary datum with empty crack set has zero Dirichlet
Mumford–Shah energy. -/
@[simp]
theorem msDirichletEnergy_const_empty (B : Set ℂ) (c : ℝ) :
    msDirichletEnergy B (fun _ ↦ c) (fun _ ↦ c) ∅ = 0 := by
  classical
  have hpw : Set.piecewise B (fun _ ↦ c) (fun _ ↦ c) = fun _ ↦ c :=
    funext fun z ↦ by simp [Set.piecewise]
  rw [msDirichletEnergy_def, hpw,
    dirichletEnergyOn_const_eq_zero _ c (sdiff_subset_interior_compl_of_isClosed isClosed_empty)]
  simp

/-- For closed `K`, modifying `u` on a null set of `B \ K` preserves the Dirichlet Mumford–Shah
energy. -/
theorem msDirichletEnergy_congr_ae (hK : IsClosed K) (huv : u =ᵐ[volume.restrict (B \ K)] v) :
    msDirichletEnergy B g u K = msDirichletEnergy B g v K := by
  classical
  have hpw : Set.piecewise B u g =ᵐ[volume.restrict (Opens.interior Kᶜ : Set ℂ)]
      Set.piecewise B v g := by
    rw [show (Opens.interior Kᶜ : Set ℂ) = Kᶜ from hK.isOpen_compl.interior_eq]
    exact piecewise_ae_eq_of_ae_eq_sdiff hK huv
  rw [msDirichletEnergy_def, msDirichletEnergy_def,
    dirichletEnergyOn_congr_ae hpw (sdiff_subset_interior_compl_of_isClosed hK)]

/-- The crack set of any Dirichlet Mumford–Shah admissible pair has zero planar Lebesgue
measure. -/
theorem IsMSDirichletAdmissible.volume_eq_zero (h : IsMSDirichletAdmissible B g u K) :
    volume K = 0 :=
  volume_eq_zero_of_hausdorffMeasure_one_ne_top h.hausdorffMeasure_lt_top.ne

/-- Modifying `u` on a null set of `B \ K` preserves admissibility for the Dirichlet Mumford–Shah
problem. -/
theorem IsMSDirichletAdmissible.congr_ae (h : IsMSDirichletAdmissible B g u K)
    (huv : u =ᵐ[volume.restrict (B \ K)] v) : IsMSDirichletAdmissible B g v K := by
  classical
  refine isMSDirichletAdmissible_iff.2 ⟨h.isClosed, h.subset_closure,
    h.memWkpLoc.congr_ae (piecewise_ae_eq_of_ae_eq_sdiff h.isClosed huv), ?_⟩
  rw [← msDirichletEnergy_congr_ae h.isClosed huv]
  exact h.msDirichletEnergy_lt_top

/-- Modifying `u` on a null set of `B \ K` preserves Dirichlet Mumford–Shah minimizers. -/
theorem IsMSDirichletMinimizer.congr_ae (h : IsMSDirichletMinimizer B g u K)
    (huv : u =ᵐ[volume.restrict (B \ K)] v) : IsMSDirichletMinimizer B g v K :=
  isMSDirichletMinimizer_iff.2 ⟨h.isMSDirichletAdmissible.congr_ae huv, fun _ _ hwJ ↦ by
    rw [← msDirichletEnergy_congr_ae h.isMSDirichletAdmissible.isClosed huv]
    exact h.energy_le hwJ⟩

/-- Modifying `u` on a null set of `B \ K` preserves normalized Dirichlet Mumford–Shah
minimizers. -/
theorem IsNormalizedMSDirichletMinimizer.congr_ae (h : IsNormalizedMSDirichletMinimizer B g u K)
    (huv : u =ᵐ[volume.restrict (B \ K)] v) : IsNormalizedMSDirichletMinimizer B g v K :=
  isNormalizedMSDirichletMinimizer_iff.2
    ⟨h.isNormalizedSet, h.isMSDirichletMinimizer.congr_ae huv⟩

end NormalizedAndDirichlet

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

private theorem unitSegment_eq_segment :
    {z : ℂ | z.re ∈ Icc (0 : ℝ) 1 ∧ z.im = 0} = segment ℝ (0 : ℂ) 1 := by
  ext z
  simp only [mem_ofPred_eq, mem_Icc, segment_eq_image, mem_image]
  constructor
  · rintro ⟨⟨h0, h1⟩, him⟩
    exact ⟨z.re, ⟨h0, h1⟩,
      Complex.ext (by simp [Complex.real_smul]) (by simp [Complex.real_smul, him])⟩
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    simp [Complex.real_smul, h0, h1]

private theorem isCompact_unitSegment :
    IsCompact {z : ℂ | z.re ∈ Icc (0 : ℝ) 1 ∧ z.im = 0} := by
  have heq : {z : ℂ | z.re ∈ Icc (0 : ℝ) 1 ∧ z.im = 0} =
      Complex.ofReal '' Icc (0 : ℝ) 1 := by
    ext z
    simp only [mem_ofPred_eq, mem_Icc, mem_image]
    exact ⟨fun ⟨h, him⟩ ↦ ⟨z.re, h, Complex.ext rfl (by simp [him])⟩,
      fun ⟨t, ht, htz⟩ ↦ htz ▸ ⟨ht, rfl⟩⟩
  rw [heq]
  exact isCompact_Icc.image Complex.continuous_ofReal

/-- The zero function with the unit horizontal segment `[0, 1]` as crack set is not an absolute
global minimizer: removing the crack strictly reduces the Mumford–Shah energy in `B(0, 2)`. -/
theorem not_isAbsoluteGlobalMinimizer_zero_unitSegment :
    ¬ IsAbsoluteGlobalMinimizer (fun _ ↦ (0 : ℝ))
      {z : ℂ | z.re ∈ Icc (0 : ℝ) 1 ∧ z.im = 0} := by
  intro h
  set K : Set ℂ := {z : ℂ | z.re ∈ Icc (0 : ℝ) 1 ∧ z.im = 0}
  have hKB : K ⊆ Metric.ball (0 : ℂ) 2 := fun z ⟨⟨h0, h1⟩, him⟩ ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have hzeq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [hzeq, Complex.norm_real, Real.norm_of_nonneg h0]
    linarith
  have hagree : AgreesOutsideCompactIn (fun _ ↦ (0 : ℝ)) K (fun _ ↦ (0 : ℝ)) ∅
      (Metric.ball (0 : ℂ) 2) :=
    agreesOutsideCompactIn_iff.2 ⟨K, isCompact_unitSegment, hKB, by simp, EventuallyEq.rfl⟩
  have hle := h.energy_le Metric.isOpen_ball Metric.isBounded_ball
    (isMSAdmissible_const_empty 0) hagree
  have hKseg : K = segment ℝ (0 : ℂ) 1 := unitSegment_eq_segment
  rw [mumfordShahEnergy_const_empty, mumfordShahEnergy_def, inter_eq_left.2 hKB, hKseg,
    hausdorffMeasure_segment (0 : ℂ) 1, edist_dist, dist_zero_left, norm_one,
    ENNReal.ofReal_one] at hle
  exact one_ne_zero (le_antisymm (le_add_self.trans hle) zero_le)

/-- The unit horizontal segment `[0, 1]` in `ℂ` is a nontrivial normalized set. -/
theorem isNormalizedSet_unitSegment :
    IsNormalizedSet {z : ℂ | z.re ∈ Icc (0 : ℝ) 1 ∧ z.im = 0} := by
  refine isNormalizedSet_iff.2 ⟨isCompact_unitSegment.isClosed, fun x hx r hr ↦ ?_⟩
  obtain ⟨⟨h0, h1⟩, him⟩ := hx
  set δ : ℝ := min (r / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (half_pos hr) (by norm_num)
  have hδr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hδhalf : δ ≤ 1 / 2 := min_le_right _ _
  have hseg : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → |a - x.re| < r → |b - x.re| < r →
      0 < μH[1] ({z : ℂ | z.re ∈ Icc (0 : ℝ) 1 ∧ z.im = 0} ∩ Metric.ball x r) := by
    intro a b ha0 hab hb1 har hbr
    have hpos : 0 < μH[1] (segment ℝ (a : ℂ) (b : ℂ)) := by
      rw [hausdorffMeasure_segment, edist_dist, Complex.dist_eq, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_pos (sub_pos.2 hab)]
      exact ENNReal.ofReal_pos.2 (sub_pos.2 hab)
    refine hpos.trans_le (measure_mono fun z hz ↦ ?_)
    rw [segment_eq_image] at hz
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
    have hzeq : (1 - t) • (a : ℂ) + t • (b : ℂ) = (((1 - t) * a + t * b : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [Complex.real_smul]
    dsimp only; rw [hzeq]
    refine ⟨⟨⟨by rw [Complex.ofReal_re]; nlinarith, by rw [Complex.ofReal_re]; nlinarith⟩,
      Complex.ofReal_im _⟩, ?_⟩
    have hx_eq : x = (x.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [Metric.mem_ball, Complex.dist_eq, hx_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    have hrew : (1 - t) * a + t * b - x.re = (1 - t) * (a - x.re) + t * (b - x.re) := by ring
    rw [hrew]
    calc |(1 - t) * (a - x.re) + t * (b - x.re)|
        ≤ |(1 - t) * (a - x.re)| + |t * (b - x.re)| := abs_add_le _ _
      _ = (1 - t) * |a - x.re| + t * |b - x.re| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
      _ < (1 - t) * r + t * r := by
          rcases eq_or_lt_of_le ht0 with rfl | ht0'
          · linarith
          · rcases eq_or_lt_of_le ht1 with rfl | ht1'
            · linarith
            · nlinarith
      _ = r := by ring
  rcases le_or_gt x.re (1 / 2) with hxle | hxgt
  · exact hseg x.re (x.re + δ) h0 (by linarith) (by linarith)
      (by simpa using hr) (by simpa [abs_of_pos hδ] using hδr)
  · exact hseg (x.re - δ) x.re (by linarith) (by linarith) h1
      (by simpa [abs_of_pos hδ] using hδr) (by simpa using hr)

/-- No singleton in `ℂ` is a normalized set. -/
theorem not_isNormalizedSet_singleton (x : ℂ) : ¬ IsNormalizedSet ({x} : Set ℂ) := by
  intro h
  have hpos := h.hausdorffMeasure_inter_ball_pos (mem_singleton x) zero_lt_one
  have hsing : μH[1] ({x} : Set ℂ) = 0 := by
    have := Measure.nullSingletonClass_hausdorff ℂ (d := 1) zero_lt_one
    exact measure_singleton x
  exact hpos.not_ge ((measure_mono inter_subset_left).trans hsing.le)

/-- A constant function matching a constant boundary datum with empty crack set is a normalized
Dirichlet Mumford–Shah minimizer on every domain `B`. -/
theorem isNormalizedMSDirichletMinimizer_const_empty (B : Set ℂ) (c : ℝ) :
    IsNormalizedMSDirichletMinimizer B (fun _ ↦ c) (fun _ ↦ c) ∅ := by
  classical
  have hpw : Set.piecewise B (fun _ ↦ c) (fun _ ↦ c) = fun _ ↦ c :=
    funext fun z ↦ by simp [Set.piecewise]
  refine isNormalizedMSDirichletMinimizer_iff.2 ⟨isNormalizedSet_empty,
    isMSDirichletMinimizer_iff.2 ⟨isMSDirichletAdmissible_iff.2 ⟨isClosed_empty, empty_subset _,
      by rw [hpw]; exact TauCeti.memWkpLoc_const c,
      by rw [msDirichletEnergy_const_empty]; exact ENNReal.zero_lt_top⟩,
    fun _ _ _ ↦ by rw [msDirichletEnergy_const_empty]; exact zero_le⟩⟩

/-- The zero function on `B(0, 2)` with zero boundary datum and the unit segment as crack set is
not a Dirichlet Mumford–Shah minimizer. -/
theorem not_isMSDirichletMinimizer_zero_unitSegment :
    ¬ IsMSDirichletMinimizer (Metric.ball (0 : ℂ) 2) (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ))
      {z : ℂ | z.re ∈ Icc (0 : ℝ) 1 ∧ z.im = 0} := by
  classical
  intro h
  have hadm := (isNormalizedMSDirichletMinimizer_const_empty (Metric.ball (0 : ℂ) 2)
    (0 : ℝ)).isMSDirichletMinimizer.isMSDirichletAdmissible
  have hle := h.energy_le hadm
  rw [msDirichletEnergy_const_empty, msDirichletEnergy_def, unitSegment_eq_segment,
    hausdorffMeasure_segment (0 : ℂ) 1, edist_dist, dist_zero_left, norm_one,
    ENNReal.ofReal_one] at hle
  exact one_ne_zero (le_antisymm (le_add_self.trans hle) zero_le)

end Witnesses

end MeasureTheory
