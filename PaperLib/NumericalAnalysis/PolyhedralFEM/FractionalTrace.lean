/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteElement.PolynomialInverse
public import PaperLib.NumericalAnalysis.PolyhedralFEM.FractionalSobolev

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Fractional $H^\sigma$ ($\sigma \in (1/2, 1)$) Polyhedral Face Trace Approximation

Establishes the scale-invariant $L^\infty(\overline{B(x_K, h_K)})^2 \le C_{\mathrm{sup}} h_K^{-d}
\|q\|_{L^2(K)}^2$ polynomial inverse estimate, proves the dyadic homothetic ball-averaging
$H^\sigma(K)$ ($\sigma \in (1/2, 1)$) face trace approximation bound for `ballAvgTaylorPoly 0`, and
deduces the combined cell and face $H^\sigma(K)$ approximation bound for the cellwise $L^2(K)$
orthogonal polynomial projection `PolyhedralMesh.cellL2Proj` under standard Lean axioms.

## Main declarations

* `NumericalAnalysis.PolyhedralFEM.PolyhedralMesh.exists_polyFunSubmodule_supNormOn_sq_le`:
  scale-invariant $L^\infty$--$L^2(K)$ inverse inequality on `Module.polyFunSubmodule`.
* `NumericalAnalysis.PolyhedralFEM.PolyhedralMesh.ballAvgTaylorPoly_zero_face_trace_le`:
  dyadic ball-averaging $H^\sigma(K)$ ($\sigma \in (1/2, 1)$) face trace bound for
  `ballAvgTaylorPoly 0`.
* `NumericalAnalysis.PolyhedralFEM.PolyhedralMesh.exists_cellL2Proj_zero_frac_bound`:
  combined cell and face $H^\sigma(K)$ ($\sigma \in (1/2, 1)$) error bound for
  `PolyhedralMesh.cellL2Proj`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace NumericalAnalysis.PolyhedralFEM

namespace PolyhedralMesh

section FractionalTrace

private lemma integrableOn_ball_of_continuous {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    IntegrableOn f (Metric.ball x₀ r) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall x₀ r)).mono_set
    ball_subset_closedBall

private lemma integrable_prod_restrict_of_compact {α β : Type*}
    [MeasurableSpace α] [TopologicalSpace α] [T2Space α]
    [MeasurableSpace β] [TopologicalSpace β] [T2Space β]
    [OpensMeasurableSpace (α × β)]
    {μ : Measure α} {ν : Measure β} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    [SFinite μ] [SFinite ν]
    {A KA : Set α} {B KB : Set β} (hKA : IsCompact KA) (hKB : IsCompact KB)
    (hA : A ⊆ KA) (hB : B ⊆ KB) {g : α × β → ℝ} (hg : Continuous g) :
    Integrable g ((μ.restrict A).prod (ν.restrict B)) := by
  rw [Measure.prod_restrict]
  exact (hg.continuousOn.integrableOn_compact (hKA.prod hKB)).mono_set (Set.prod_mono hA hB)

private lemma sq_integral_le_measureReal_mul_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    (hf1 : Integrable f μ) (hf2 : Integrable (fun x ↦ (f x) ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ μ.real Set.univ * ∫ x, (f x) ^ 2 ∂μ := by
  by_cases hμ : μ.real Set.univ = 0
  · have hμ0 : μ Set.univ = 0 := by
      rw [Measure.real_def, ENNReal.toReal_eq_zero_iff] at hμ
      exact hμ.resolve_right (measure_ne_top μ Set.univ)
    simp [Measure.measure_univ_eq_zero.mp hμ0]
  · have hμ_pos : 0 < μ.real Set.univ := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hμ)
    let c : ℝ := (μ.real Set.univ)⁻¹ * ∫ x, f x ∂μ
    have hnonneg : 0 ≤ ∫ x, (f x - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun x ↦ (f x - c) ^ 2) = fun x ↦ (f x) ^ 2 - (2 * c) * f x + c ^ 2 := by
      ext x; ring
    have hsub_int : Integrable (fun x ↦ (f x) ^ 2 - (2 * c) * f x) μ :=
      hf2.sub (hf1.const_mul (2 * c))
    rw [hexp, integral_add hsub_int (integrable_const (c ^ 2)),
      integral_sub hf2 (hf1.const_mul (2 * c)), integral_const_mul, integral_const,
      smul_eq_mul] at hnonneg
    have hmul := mul_le_mul_of_nonneg_left hnonneg hμ_pos.le
    have hc_mul : μ.real Set.univ * c = ∫ x, f x ∂μ := by dsimp [c]; field_simp [hμ_pos.ne']
    nlinarith

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (MeasureTheory.integrable_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma exists_supNormOn_closedBall_one_le_closedBall_rho (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (m : ℕ) :
    ∃ C_rat ≥ 0, ∀ p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m,
      FiniteElement.supNormOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) p ≤
        C_rat * FiniteElement.supNormOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ) p := by
  let E := EuclideanSpace ℝ (Fin d)
  let B1 : Set E := Metric.closedBall 0 1
  let Bρ : Set E := Metric.closedBall 0 ρ
  have _ : CompactSpace B1 := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have _ : CompactSpace Bρ := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 ρ)
  have hBρ_int : (interior Bρ).Nonempty :=
    ⟨0, interior_mono ball_subset_closedBall
      ((isOpen_ball (x := (0 : E)) (ε := ρ)).interior_eq.symm ▸ Metric.mem_ball_self hρ)⟩
  let P := Module.polyFunSubmodule E m
  let e : (Fin (Module.finrank ℝ P) → ℝ) ≃ₗ[ℝ] P := (Module.finBasis ℝ P).equivFun.symm
  let ι1 : (Fin (Module.finrank ℝ P) → ℝ) →ₗ[ℝ] C(B1, ℝ) :=
    (FiniteElement.polyFunRestrictLM m B1).comp e.toLinearMap
  let ιρ : (Fin (Module.finrank ℝ P) → ℝ) →ₗ[ℝ] C(Bρ, ℝ) :=
    (FiniteElement.polyFunRestrictLM m Bρ).comp e.toLinearMap
  have hιρ_inj : Function.Injective ιρ := by
    intro v₁ v₂ hv
    apply e.injective
    have hsub : e v₁ - e v₂ = 0 := Subtype.ext <|
      FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero hBρ_int (e v₁ - e v₂).2 fun x hx ↦
        sub_eq_zero.mpr (DFunLike.congr_fun hv ⟨x, hx⟩)
    exact sub_eq_zero.mp hsub
  obtain ⟨c, _, hc_anti⟩ := ιρ.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hιρ_inj)
  obtain ⟨M₀, hM₀_pos, hM₀_bound⟩ := ι1.toContinuousLinearMap.bound
  refine ⟨M₀ * (c : ℝ), mul_nonneg hM₀_pos.le c.coe_nonneg, fun p hp ↦ ?_⟩
  let v := e.symm ⟨p, hp⟩
  have hev : e v = ⟨p, hp⟩ := e.apply_symm_apply ⟨p, hp⟩
  have h1 : FiniteElement.supNormOn B1 p = ‖ι1 v‖ := by
    have h := FiniteElement.supNormOn_eq_norm_continuousMap
      (FiniteElement.polyFunRestrictLM m B1 ⟨p, hp⟩) fun _ ↦ rfl
    simpa [ι1, hev] using h
  have hρ_eq : FiniteElement.supNormOn Bρ p = ‖ιρ v‖ := by
    have h := FiniteElement.supNormOn_eq_norm_continuousMap
      (FiniteElement.polyFunRestrictLM m Bρ ⟨p, hp⟩) fun _ ↦ rfl
    simpa [ιρ, hev] using h
  have hval_ge : ‖v‖ ≤ (c : ℝ) * ‖ιρ v‖ := by
    have h := hc_anti.le_mul_dist v 0
    simpa [dist_zero_right, map_zero] using h
  rw [h1, hρ_eq]
  calc ‖ι1 v‖
      ≤ M₀ * ‖v‖ := hM₀_bound v
    _ ≤ M₀ * ((c : ℝ) * ‖ιρ v‖) := mul_le_mul_of_nonneg_left hval_ge hM₀_pos.le
    _ = (M₀ * (c : ℝ)) * ‖ιρ v‖ := by ring

/-- Scale-invariant $L^\infty(\overline{B(x_K, h_K)})^2 \le C_{\mathrm{sup}} h_K^{-d}
\|q\|_{L^2(K)}^2$ polynomial inverse inequality on `Module.polyFunSubmodule`. -/
theorem exists_polyFunSubmodule_supNormOn_sq_le (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) :
    ∃ C_sup > 0, ∀ {Ω : Set (EuclideanSpace ℝ (Fin d))} (M : PolyhedralMesh d Ω)
      (K : M.Cell) (xK : EuclideanSpace ℝ (Fin d)),
      Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K →
      ∀ q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) m,
        FiniteElement.supNormOn (Metric.closedBall xK (M.cellDiam K)) q ^ 2 ≤
          C_sup * (M.cellDiam K)⁻¹ ^ d * ∫ x in M.cell K, (q x) ^ 2 := by
  let E := EuclideanSpace ℝ (Fin d)
  let Bρ : Set E := Metric.closedBall 0 ρ
  have hBρ_int : (interior Bρ).Nonempty :=
    ⟨0, interior_mono ball_subset_closedBall
      ((isOpen_ball (x := (0 : E)) (ε := ρ)).interior_eq.symm ▸ Metric.mem_ball_self hρ)⟩
  obtain ⟨C_rat, hCrat_nn, hCrat⟩ := exists_supNormOn_closedBall_one_le_closedBall_rho d hρ m
  obtain ⟨C_L1, hCL1_nn, hCL1⟩ :=
    FiniteElement.exists_supNormOn_le_integral_abs_polyFunSubmodule volume m
      measurableSet_closedBall (isCompact_closedBall 0 ρ) hBρ_int
  let ω := volume.real (Metric.ball (0 : E) 1)
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  let C_sup : ℝ := (C_rat * C_L1 + 1) ^ 2 * ω
  refine ⟨C_sup, by positivity, fun M K xK hball q hq ↦ ?_⟩
  let hK := M.cellDiam K
  have hhK : 0 < hK := M.cellDiam_pos K
  let A := FiniteElement.homothetyAffineEquiv xK hhK.ne'
  let p : E → ℝ := q ∘ A
  have hp : p ∈ Module.polyFunSubmodule E m :=
    FiniteElement.comp_affineEquiv_mem_polyFunSubmodule A hq
  have himg1 : A '' Metric.closedBall (0 : E) 1 = Metric.closedBall xK hK := by
    ext z
    simp only [mem_image, Metric.mem_closedBall, dist_zero_right]
    refine ⟨?_, fun hz ↦ ⟨hK⁻¹ • (z - xK), ?_, ?_⟩⟩
    · rintro ⟨u, hu, rfl⟩
      simp only [A, FiniteElement.homothetyAffineEquiv_apply, dist_eq_norm, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg hhK.le]
      nlinarith
    · rw [dist_eq_norm] at hz
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hhK.le)]
      have h1 := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hhK.le)
      rwa [inv_mul_cancel₀ hhK.ne'] at h1
    · simp [A, smul_smul, mul_inv_cancel₀ hhK.ne']
  have himgρ : A '' Bρ = Metric.closedBall xK (ρ * hK) := by
    ext z
    simp only [Bρ, mem_image, Metric.mem_closedBall, dist_zero_right]
    refine ⟨?_, fun hz ↦ ⟨hK⁻¹ • (z - xK), ?_, ?_⟩⟩
    · rintro ⟨u, hu, rfl⟩
      simp only [A, FiniteElement.homothetyAffineEquiv_apply, dist_eq_norm, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg hhK.le]
      calc hK * ‖u‖ ≤ hK * ρ := mul_le_mul_of_nonneg_left hu hhK.le
        _ = ρ * hK := mul_comm _ _
    · rw [dist_eq_norm] at hz
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hhK.le)]
      have h1 := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hhK.le)
      have h2 : hK⁻¹ * (ρ * hK) = ρ := by field_simp [hhK.ne']
      linarith
    · simp [A, smul_smul, mul_inv_cancel₀ hhK.ne']
  have hsup_eq : FiniteElement.supNormOn (Metric.closedBall xK hK) q =
      FiniteElement.supNormOn (Metric.closedBall (0 : E) 1) p := by
    rw [← himg1, FiniteElement.supNormOn_image_comp]
  have hsup_le : FiniteElement.supNormOn (Metric.closedBall xK hK) q ≤
      (C_rat * C_L1 + 1) * ∫ u in Bρ, |p u| := by
    rw [hsup_eq]
    have h1 := hCrat p hp
    have h2 := hCL1 p hp
    have hint_nn : 0 ≤ ∫ u in Bρ, |p u| := integral_nonneg fun _ ↦ abs_nonneg _
    calc FiniteElement.supNormOn (Metric.closedBall (0 : E) 1) p
        ≤ C_rat * FiniteElement.supNormOn Bρ p := h1
      _ ≤ C_rat * (C_L1 * ∫ u in Bρ, |p u|) := mul_le_mul_of_nonneg_left h2 hCrat_nn
      _ = (C_rat * C_L1) * ∫ u in Bρ, |p u| := by ring
      _ ≤ (C_rat * C_L1 + 1) * ∫ u in Bρ, |p u| := by nlinarith
  have hdet_eq : |LinearMap.det (A.linear : E →ₗ[ℝ] E)| = hK ^ d := by
    have hlin : (A.linear : E →ₗ[ℝ] E) = hK • LinearMap.id := by
      refine LinearMap.ext fun u ↦ ?_
      have hv := A.map_vadd (0 : E) u
      rw [vadd_eq_add, add_zero, vadd_eq_add, add_comm (A.linear u)] at hv
      have hA0 : A 0 = xK := by simp [A]
      have hAu : A u = xK + hK • u := by simp [A]
      rw [hAu, hA0] at hv
      exact add_left_cancel hv.symm
    rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
      abs_of_nonneg (pow_nonneg hhK.le d)]
  have hchg : ∫ u in Bρ, |p u| = hK⁻¹ ^ d * ∫ z in Metric.closedBall xK (ρ * hK), |q z| := by
    let Ac : E →ᴬ[ℝ] E := A.toContinuousAffineEquiv.toContinuousAffineMap
    have hf' : ∀ u ∈ Bρ, HasFDerivWithinAt (A : E → E) Ac.contLinear Bρ u := fun _ _ ↦
      Ac.hasFDerivWithinAt
    have hdet : Ac.contLinear.det = LinearMap.det (A.linear : E →ₗ[ℝ] E) := rfl
    rw [← himgρ, MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      measurableSet_closedBall hf' A.injective.injOn (fun z ↦ |q z|)]
    simp_rw [hdet, hdet_eq, smul_eq_mul]
    rw [integral_const_mul, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hhK.ne', one_pow, one_mul]
    rfl
  have hball_ae : ∫ z in Metric.closedBall xK (ρ * hK), |q z| ≤ ∫ z in M.cell K, |q z| := by
    have hq_cont : Continuous q :=
      (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hq).1.continuous
    have hint_cl : IntegrableOn (fun z ↦ |q z|) (closure (M.cell K)) :=
      (continuous_abs.comp hq_cont).continuousOn.integrableOn_compact (M.isCompact_closure_cell K)
    have hsub_cl : Metric.closedBall xK (ρ * hK) ⊆ closure (M.cell K) :=
      (closure_ball xK (mul_pos hρ hhK).ne').symm.trans_subset (closure_mono hball)
    calc ∫ z in Metric.closedBall xK (ρ * hK), |q z|
        ≤ ∫ z in closure (M.cell K), |q z| :=
          setIntegral_mono_set hint_cl (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            hsub_cl.eventuallySubset
      _ = ∫ z in M.cell K, |q z| := M.setIntegral_closure_cell_eq K _
  have hcs_sq : (∫ z in M.cell K, |q z|) ^ 2 ≤
      volume.real (M.cell K) * ∫ z in M.cell K, (q z) ^ 2 := by
    have hq_cont : Continuous q :=
      (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hq).1.continuous
    have hfin : volume (M.cell K) ≠ ⊤ :=
      ((M.isCompact_closure_cell K).measure_lt_top.trans_le' (measure_mono subset_closure)).ne
    have _ : IsFiniteMeasure (volume.restrict (M.cell K)) :=
      ⟨by simpa using lt_top_iff_ne_top.mpr hfin⟩
    have hq_abs : Integrable (fun z ↦ |q z|) (volume.restrict (M.cell K)) :=
      M.integrableOn_cell_of_continuous K (continuous_abs.comp hq_cont)
    have hq_sq : Integrable (fun z ↦ |q z| ^ 2) (volume.restrict (M.cell K)) :=
      M.integrableOn_cell_of_continuous K ((continuous_abs.comp hq_cont).pow 2)
    have h := sq_integral_le_measureReal_mul_integral_sq hq_abs hq_sq
    simpa [Measure.real_def, sq_abs] using h
  have hvol_le := M.cell_volume_real_le hρ hball
  have hsq1 : FiniteElement.supNormOn (Metric.closedBall xK hK) q ^ 2 ≤
      (C_rat * C_L1 + 1) ^ 2 * (hK⁻¹ ^ d) ^ 2 * (∫ z in M.cell K, |q z|) ^ 2 := by
    have h1 : FiniteElement.supNormOn (Metric.closedBall xK hK) q ≤
        (C_rat * C_L1 + 1) * hK⁻¹ ^ d * ∫ z in M.cell K, |q z| := by
      calc FiniteElement.supNormOn (Metric.closedBall xK hK) q
          ≤ (C_rat * C_L1 + 1) * ∫ u in Bρ, |p u| := hsup_le
        _ = (C_rat * C_L1 + 1) * (hK⁻¹ ^ d * ∫ z in Metric.closedBall xK (ρ * hK), |q z|) := by
            rw [hchg]
        _ ≤ (C_rat * C_L1 + 1) * (hK⁻¹ ^ d * ∫ z in M.cell K, |q z|) := by gcongr
        _ = (C_rat * C_L1 + 1) * hK⁻¹ ^ d * ∫ z in M.cell K, |q z| := by ring
    have hnonneg_lhs : 0 ≤ FiniteElement.supNormOn (Metric.closedBall xK hK) q :=
      FiniteElement.supNormOn_nonneg q
    nlinarith [sq_nonneg (FiniteElement.supNormOn (Metric.closedBall xK hK) q -
      (C_rat * C_L1 + 1) * hK⁻¹ ^ d * ∫ z in M.cell K, |q z|)]
  have hcancel : (hK⁻¹ ^ d) ^ 2 * (ω * hK ^ d) = ω * hK⁻¹ ^ d := by
    have hpow : hK⁻¹ ^ d * hK ^ d = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hhK.ne', one_pow]
    calc (hK⁻¹ ^ d) ^ 2 * (ω * hK ^ d)
        = ω * (hK⁻¹ ^ d * (hK⁻¹ ^ d * hK ^ d)) := by ring
      _ = ω * hK⁻¹ ^ d := by rw [hpow, mul_one]
  calc FiniteElement.supNormOn (Metric.closedBall xK hK) q ^ 2
      ≤ (C_rat * C_L1 + 1) ^ 2 * (hK⁻¹ ^ d) ^ 2 * (∫ z in M.cell K, |q z|) ^ 2 := hsq1
    _ ≤ (C_rat * C_L1 + 1) ^ 2 * (hK⁻¹ ^ d) ^ 2 *
          (volume.real (M.cell K) * ∫ z in M.cell K, (q z) ^ 2) := by
        gcongr
    _ ≤ (C_rat * C_L1 + 1) ^ 2 * (hK⁻¹ ^ d) ^ 2 *
          ((ω * hK ^ d) * ∫ z in M.cell K, (q z) ^ 2) := by
        gcongr
    _ = C_sup * hK⁻¹ ^ d * ∫ z in M.cell K, (q z) ^ 2 := by
        dsimp only [C_sup]
        calc (C_rat * C_L1 + 1) ^ 2 * (hK⁻¹ ^ d) ^ 2 * ((ω * hK ^ d) * ∫ z in M.cell K, (q z) ^ 2)
            = (C_rat * C_L1 + 1) ^ 2 * ((hK⁻¹ ^ d) ^ 2 * (ω * hK ^ d)) *
                ∫ z in M.cell K, (q z) ^ 2 := by ring
          _ = ((C_rat * C_L1 + 1) ^ 2 * ω) * hK⁻¹ ^ d * ∫ z in M.cell K, (q z) ^ 2 := by
              rw [hcancel]; ring

/-- Dyadic ball-averaging $H^\sigma(K)$ ($\sigma \in (1/2, 1)$) face trace approximation bound for
`ballAvgTaylorPoly 0`. -/
theorem ballAvgTaylorPoly_zero_face_trace_le
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (M : PolyhedralMesh 3 Ω)
    {ρ : ℝ} (hρ : 0 < ρ) {σ : ℝ} (hσ0 : 1 / 2 < σ) (hσ1 : σ < 1) :
    ∃ C_tr > 0, ∀ (K : M.Cell) (xK : EuclideanSpace ℝ (Fin 3)),
      Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K →
      ∀ e ∈ M.cellFaces K,
      ∀ u : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ 1 u →
        M.cellDiam K *
          ∫ z in M.face e, (u z - ballAvgTaylorPoly 0 xK (ρ * M.cellDiam K) u z) ^ 2 ∂μHE[2] ≤
        C_tr * M.cellDiam K ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u := by
  let E := EuclideanSpace ℝ (Fin 3)
  let ω₃ := volume.real (Metric.ball (0 : E) 1)
  let C_face := 4 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
  let δ : ℝ := (2 * σ - 1) / 4
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let q₁ : ℝ := (1 / 2 : ℝ) ^ (2 * δ)
  let q₂ : ℝ := (1 / 2 : ℝ) ^ (2 * σ - 1 - 2 * δ)
  have hq₁_lt : q₁ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hq₂_lt : q₂ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by dsimp [δ]; linarith)
  let C_geom : ℝ := (1 - q₁)⁻¹ * (1 - q₂)⁻¹
  let C_step : ℝ := 8 * ω₃⁻¹ ^ 2 * ρ⁻¹ ^ 6 * (2 * (ρ + 1)) ^ (3 + 2 * σ) * C_face * (ρ + 1) ^ 2
  let C_tr : ℝ := 2 * C_geom * C_step + 1
  have hω₃_pos : 0 < ω₃ :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hω₂_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  refine ⟨C_tr, by positivity, fun K xK hball e he u hu ↦ ?_⟩
  let hK := M.cellDiam K
  have hhK : 0 < hK := M.cellDiam_pos K
  let rB := ρ * hK
  have hrB : 0 < rB := mul_pos hρ hhK
  let c_ball : E → ℕ → E := fun z j ↦
    (1 - (1 / 2 : ℝ) ^ j) • z + (1 / 2 : ℝ) ^ j • xK
  let r_ball : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ j * rB
  let B_j : E → ℕ → Set E := fun z j ↦ Metric.ball (c_ball z j) (r_ball j)
  let m_j : E → ℕ → ℝ := fun z j ↦ (volume.real (B_j z j))⁻¹ * ∫ w in B_j z j, u w
  have hr_pos : ∀ j : ℕ, 0 < r_ball j := fun j ↦ by dsimp [r_ball]; positivity
  have hBj_vol : ∀ z j, volume.real (B_j z j) = ω₃ * ρ ^ 3 * hK ^ 3 * ((1 / 2 : ℝ) ^ j) ^ 3 := by
    intro z j
    dsimp [B_j]
    rw [Measure.real_def, Measure.addHaar_ball volume (c_ball z j) (hr_pos j).le,
      finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (hr_pos j).le 3), ← Measure.real_def, mul_comm]
    dsimp [ω₃, r_ball, rB]; ring
  have hBj_vol_pos : ∀ z j, 0 < volume.real (B_j z j) := fun z j ↦ by
    rw [hBj_vol]; positivity
  have hBj_sub : ∀ z ∈ M.face e, ∀ j : ℕ, B_j z j ⊆ M.cell K := by
    intro z hz j w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    let a : ℝ := (1 / 2 : ℝ) ^ j
    have ha_pos : 0 < a := by dsimp [a]; positivity
    have ha_le : a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    let y : E := xK + (2 : ℝ) ^ j • (w - c_ball z j)
    have hyB : y ∈ Metric.ball xK rB := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      have h1 : (2 : ℝ) ^ j * ‖w - c_ball z j‖ < (2 : ℝ) ^ j * ((1 / 2 : ℝ) ^ j * rB) :=
        mul_lt_mul_of_pos_left hw (by positivity)
      have h2 : (2 : ℝ) ^ j * ((1 / 2 : ℝ) ^ j * rB) = rB := by
        rw [← mul_assoc, ← mul_pow]; norm_num
      linarith
    have hw_combo : w = (1 - a) • z + a • y := by
      have hpow2 : (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ j = 1 := by
        rw [← mul_pow]; norm_num
      dsimp [a, y, c_ball]
      calc w = z + ((1 / 2 : ℝ) ^ j * (2 : ℝ) ^ j) • (w - ((1 - (1 / 2 : ℝ) ^ j) • z +
            (1 / 2 : ℝ) ^ j • xK)) - (1 / 2 : ℝ) ^ j • (z - xK) := by
            rw [hpow2, one_smul]; module
        _ = (1 - (1 / 2 : ℝ) ^ j) • z +
              (1 / 2 : ℝ) ^ j • (xK + (2 : ℝ) ^ j • (w - ((1 - (1 / 2 : ℝ) ^ j) • z +
                (1 / 2 : ℝ) ^ j • xK))) := by
            rw [mul_smul]; module
    rw [hw_combo, ← (M.isOpen_cell K).interior_eq]
    exact (M.convex_cell K).combo_closure_interior_mem_interior
      (M.face_subset_closure_cell he hz) ((M.isOpen_cell K).interior_eq.symm ▸ hball hyB)
      (by linarith) ha_pos (by ring)
  have hBj_dist : ∀ z ∈ M.face e, ∀ j : ℕ, ∀ w ∈ B_j z j,
      ‖w - z‖ ≤ (1 / 2 : ℝ) ^ j * (ρ + 1) * hK := by
    intro z hz j w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hxz : ‖xK - z‖ ≤ hK := by
      simpa [dist_eq_norm] using
        M.dist_le_cellDiam_of_mem_closure (subset_closure (hball (Metric.mem_ball_self hrB)))
          (M.face_subset_closure_cell he hz)
    have hcz : c_ball z j - z = (1 / 2 : ℝ) ^ j • (xK - z) := by dsimp [c_ball]; module
    calc ‖w - z‖ = ‖(w - c_ball z j) + (c_ball z j - z)‖ := by congr 1; abel
      _ ≤ ‖w - c_ball z j‖ + ‖c_ball z j - z‖ := norm_add_le _ _
      _ ≤ r_ball j + (1 / 2 : ℝ) ^ j * ‖xK - z‖ := by
          rw [hcz, norm_smul, Real.norm_of_nonneg (by positivity)]; gcongr
      _ ≤ (1 / 2 : ℝ) ^ j * (ρ * hK) + (1 / 2 : ℝ) ^ j * hK := by dsimp [r_ball, rB]; gcongr
      _ = (1 / 2 : ℝ) ^ j * (ρ + 1) * hK := by ring
  have hm0 : ∀ z : E, m_j z 0 = ballAvgTaylorPoly 0 xK rB u z := by
    intro z
    have hc0 : c_ball z 0 = xK := by simp [c_ball]
    have hr0 : r_ball 0 = rB := by simp [r_ball]
    dsimp [m_j, B_j]
    rw [hc0, hr0, ballAvgTaylorPoly_def]
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
      Nat.cast_one, inv_one, one_mul, iteratedFDeriv_zero_apply]
    dsimp only [E]
  have hu_meas : Measurable u := hu.continuous.measurable
  have hint_slob := M.integrable_slobodeckij_prod K (by linarith) hσ1 hu
  let Ker : E → E → ℝ := fun w₁ w₂ ↦ (u w₂ - u w₁) ^ 2 / ‖w₂ - w₁‖ ^ (3 + 2 * σ)
  have hKer_int : Integrable (fun q : E × E ↦ Ker q.1 q.2)
      ((volume.restrict (M.cell K)).prod (volume.restrict (M.cell K))) := by
    refine hint_slob.congr (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp [Ker]; rw [sub_sq (u q.1), sub_sq (u q.2), norm_sub_rev]; ring
  have hKer_eq_slob : ∫ q : E × E, Ker q.1 q.2
      ∂(volume.restrict (M.cell K)).prod (volume.restrict (M.cell K)) =
      sobolevSlobodeckijSq σ (M.cell K) u := by
    rw [MeasureTheory.integral_prod _ hKer_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w₁ ↦
      integral_congr_ae (Filter.Eventually.of_forall fun w₂ ↦ ?_))
    dsimp [Ker]; rw [sub_sq (u w₁), sub_sq (u w₂), norm_sub_rev]; ring
  have hstep_j : ∀ j : ℕ, ∀ z ∈ M.face e,
      (m_j z (j + 1) - m_j z j) ^ 2 ≤
        (8 * ω₃⁻¹ ^ 2 * ρ⁻¹ ^ 6 * (2 * (ρ + 1)) ^ (3 + 2 * σ)) *
          ((1 / 2 : ℝ) ^ j) ^ (2 * σ - 3) * hK ^ (2 * σ - 3) *
          ∫ q : E × E in (M.cell K) ×ˢ (M.cell K),
            (M.face e ∩ Metric.closedBall q.1 ((1 / 2 : ℝ) ^ j * (ρ + 1) * hK)).indicator
              (fun _ ↦ (1 : ℝ)) z * Ker q.1 q.2 := by
    intro j z hz
    let A₁ := B_j z j
    let A₂ := B_j z (j + 1)
    let μ₁₂ : Measure (E × E) := (volume.restrict A₁).prod (volume.restrict A₂)
    have hμ₁₂_eq : μ₁₂ = volume.restrict (A₁ ×ˢ A₂) := Measure.prod_restrict A₁ A₂
    have hfin₁ : IsFiniteMeasure (volume.restrict A₁) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hfin₂ : IsFiniteMeasure (volume.restrict A₂) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hμ₁₂_real : μ₁₂.real Set.univ = volume.real A₁ * volume.real A₂ := by
      dsimp [μ₁₂]
      rw [Measure.real_def, Measure.real_def, Measure.real_def, ← Set.univ_prod_univ,
        Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
        ENNReal.toReal_mul]
    have hA_int1 : Integrable (fun q : E × E ↦ u q.2 - u q.1) μ₁₂ :=
      integrable_prod_restrict_of_compact (isCompact_closedBall _ _) (isCompact_closedBall _ _)
        ball_subset_closedBall ball_subset_closedBall
        ((hu.continuous.comp continuous_snd).sub (hu.continuous.comp continuous_fst))
    have hA_int2 : Integrable (fun q : E × E ↦ (u q.2 - u q.1) ^ 2) μ₁₂ :=
      integrable_prod_restrict_of_compact (isCompact_closedBall _ _) (isCompact_closedBall _ _)
        ball_subset_closedBall ball_subset_closedBall
        (((hu.continuous.comp continuous_snd).sub (hu.continuous.comp continuous_fst)).pow 2)
    have hdiff_prod : m_j z (j + 1) - m_j z j =
        (volume.real A₁ * volume.real A₂)⁻¹ * ∫ q : E × E, (u q.2 - u q.1) ∂μ₁₂ := by
      rw [MeasureTheory.integral_prod _ hA_int1]
      have h1 : ∀ w₁ : E, ∫ w₂ in A₂, (u w₂ - u w₁) =
          (∫ w₂ in A₂, u w₂) - volume.real A₂ * u w₁ := fun w₁ ↦ by
        rw [integral_sub (integrableOn_ball_of_continuous _ _ hu.continuous)
          (integrableOn_const (hs := measure_ball_lt_top.ne)), setIntegral_const, smul_eq_mul]
      simp_rw [h1]
      rw [integral_sub (integrableOn_const (hs := measure_ball_lt_top.ne))
        ((integrableOn_ball_of_continuous _ _ hu.continuous).const_mul _),
        setIntegral_const, smul_eq_mul, integral_const_mul]
      dsimp [m_j, A₁, A₂]
      have hv1 := (hBj_vol_pos z j).ne'
      have hv2 := (hBj_vol_pos z (j + 1)).ne'
      field_simp [hv1, hv2]; ring
    have hcs := sq_integral_le_measureReal_mul_integral_sq hA_int1 hA_int2
    rw [hμ₁₂_real] at hcs
    let R_j : ℝ := (1 / 2 : ℝ) ^ j * (ρ + 1) * hK
    let D_j : ℝ := 2 * R_j
    have hRj_pos : 0 < R_j := by dsimp [R_j]; positivity
    have hDj_pos : 0 < D_j := by dsimp [D_j]; positivity
    have hKer_meas : Measurable (fun q : E × E ↦ Ker q.1 q.2) := by dsimp [Ker]; fun_prop
    have hint_A_le : ∫ q : E × E, (u q.2 - u q.1) ^ 2 ∂μ₁₂ ≤
        D_j ^ (3 + 2 * σ) * ∫ q : E × E in (M.cell K) ×ˢ (M.cell K),
          (M.face e ∩ Metric.closedBall q.1 R_j).indicator (fun _ ↦ (1 : ℝ)) z * Ker q.1 q.2 := by
      rw [hμ₁₂_eq, ← integral_const_mul]
      have hsub_KK : A₁ ×ˢ A₂ ⊆ (M.cell K) ×ˢ (M.cell K) :=
        Set.prod_mono (hBj_sub z hz j) (hBj_sub z hz (j + 1))
      let Sj_z : Set (E × E) := {q | z ∈ M.face e ∧ dist z q.1 ≤ R_j}
      have hSj_z_meas : MeasurableSet Sj_z :=
        (isClosed_const.and (isClosed_le (continuous_const.dist continuous_fst)
          continuous_const)).measurableSet
      have hind_eq : ∀ q : E × E,
          (M.face e ∩ Metric.closedBall q.1 R_j).indicator (fun _ ↦ (1 : ℝ)) z =
            Sj_z.indicator (fun _ ↦ (1 : ℝ)) q := fun q ↦ by
        by_cases hq : z ∈ M.face e ∩ Metric.closedBall q.1 R_j
        · have hq' : q ∈ Sj_z := ⟨hq.1, Metric.mem_closedBall.mp hq.2⟩
          simp [hq, hq']
        · have hq' : q ∉ Sj_z := fun h ↦ hq ⟨h.1, Metric.mem_closedBall.mpr h.2⟩
          simp [hq, hq']
      have hint_rhs_all : Integrable
          (fun q : E × E ↦ D_j ^ (3 + 2 * σ) *
            ((M.face e ∩ Metric.closedBall q.1 R_j).indicator (fun _ ↦ (1 : ℝ)) z * Ker q.1 q.2))
          ((volume.restrict (M.cell K)).prod (volume.restrict (M.cell K))) := by
        simp_rw [hind_eq]
        refine (hKer_int.const_mul (D_j ^ (3 + 2 * σ))).mono'
          ((measurable_const.mul ((measurable_const.indicator hSj_z_meas).mul
            hKer_meas)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun q ↦ ?_)
        have hKer_nn : 0 ≤ Ker q.1 q.2 :=
          div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
        have hind_nn : 0 ≤ Sj_z.indicator (fun _ ↦ (1 : ℝ)) q :=
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        have hind_le : Sj_z.indicator (fun _ ↦ (1 : ℝ)) q ≤ 1 :=
          Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hDj_pos.le _)
          (mul_nonneg hind_nn hKer_nn))]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hKer_nn hind_le)
          (Real.rpow_nonneg hDj_pos.le _)
      have hint_rhs : IntegrableOn
          (fun q : E × E ↦ D_j ^ (3 + 2 * σ) *
            ((M.face e ∩ Metric.closedBall q.1 R_j).indicator (fun _ ↦ (1 : ℝ)) z * Ker q.1 q.2))
          ((M.cell K) ×ˢ (M.cell K)) := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]; exact hint_rhs_all
      have hint_lhs_A : IntegrableOn (fun q : E × E ↦ (u q.2 - u q.1) ^ 2) (A₁ ×ˢ A₂) := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]; exact hA_int2
      calc ∫ q : E × E in A₁ ×ˢ A₂, (u q.2 - u q.1) ^ 2
          ≤ ∫ q : E × E in A₁ ×ˢ A₂, D_j ^ (3 + 2 * σ) *
              ((M.face e ∩ Metric.closedBall q.1 R_j).indicator (fun _ ↦ (1 : ℝ)) z *
                Ker q.1 q.2) := by
            refine setIntegral_mono_on hint_lhs_A
              (hint_rhs.mono_set hsub_KK) (measurableSet_ball.prod measurableSet_ball)
              fun q hq ↦ ?_
            have hq1_dist : dist z q.1 ≤ R_j := by
              rw [dist_eq_norm, norm_sub_rev]
              exact hBj_dist z hz j q.1 hq.1
            have hz_mem : z ∈ M.face e ∩ Metric.closedBall q.1 R_j :=
              ⟨hz, Metric.mem_closedBall.mpr hq1_dist⟩
            rw [Set.indicator_of_mem hz_mem, one_mul]
            by_cases hq12 : q.2 = q.1
            · simp [hq12, Ker]
            · have hpos : 0 < ‖q.2 - q.1‖ := norm_sub_pos_iff.mpr hq12
              have hq2_dist : ‖q.2 - z‖ ≤ R_j := by
                have h1 := hBj_dist z hz (j + 1) q.2 hq.2
                have h2 : (1 / 2 : ℝ) ^ (j + 1) * (ρ + 1) * hK ≤ R_j := by
                  dsimp [R_j]; rw [pow_succ]
                  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j]
                exact h1.trans h2
              have hq12_le : ‖q.2 - q.1‖ ≤ D_j := by
                calc ‖q.2 - q.1‖ = ‖(q.2 - z) + (z - q.1)‖ := by congr 1; abel
                  _ ≤ ‖q.2 - z‖ + ‖z - q.1‖ := norm_add_le _ _
                  _ ≤ R_j + R_j := by
                      rw [← dist_eq_norm]
                      exact add_le_add hq2_dist hq1_dist
                  _ = D_j := by dsimp [D_j]; ring
              have hrpow : ‖q.2 - q.1‖ ^ (3 + 2 * σ) ≤ D_j ^ (3 + 2 * σ) :=
                Real.rpow_le_rpow hpos.le hq12_le (by linarith)
              dsimp [Ker]
              calc (u q.2 - u q.1) ^ 2
                  = ‖q.2 - q.1‖ ^ (3 + 2 * σ) *
                      ((u q.2 - u q.1) ^ 2 / ‖q.2 - q.1‖ ^ (3 + 2 * σ)) := by
                    rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hpos _).ne']
                _ ≤ D_j ^ (3 + 2 * σ) * ((u q.2 - u q.1) ^ 2 / ‖q.2 - q.1‖ ^ (3 + 2 * σ)) :=
                    mul_le_mul_of_nonneg_right hrpow
                      (div_nonneg (sq_nonneg _) (Real.rpow_nonneg hpos.le _))
        _ ≤ ∫ q : E × E in (M.cell K) ×ˢ (M.cell K), D_j ^ (3 + 2 * σ) *
              ((M.face e ∩ Metric.closedBall q.1 R_j).indicator (fun _ ↦ (1 : ℝ)) z *
                Ker q.1 q.2) :=
            setIntegral_mono_set hint_rhs
              (Filter.Eventually.of_forall fun q ↦
                mul_nonneg (Real.rpow_nonneg hDj_pos.le _)
                  (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
                    (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))))
              hsub_KK.eventuallySubset
    have hmul := mul_le_mul_of_nonneg_left
      (hcs.trans (mul_le_mul_of_nonneg_left hint_A_le (mul_nonneg ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg)))
      (sq_nonneg ((volume.real A₁ * volume.real A₂)⁻¹))
    have hv1 : 0 < volume.real A₁ := hBj_vol_pos z j
    have hv2 : 0 < volume.real A₂ := hBj_vol_pos z (j + 1)
    have hcoeff_j : ((volume.real A₁ * volume.real A₂)⁻¹) ^ 2 *
        (volume.real A₁ * volume.real A₂ * D_j ^ (3 + 2 * σ)) =
        (8 * ω₃⁻¹ ^ 2 * ρ⁻¹ ^ 6 * (2 * (ρ + 1)) ^ (3 + 2 * σ)) *
          ((1 / 2 : ℝ) ^ j) ^ (2 * σ - 3) * hK ^ (2 * σ - 3) := by
      have hA1 : volume.real A₁ = ω₃ * ρ ^ 3 * hK ^ 3 * ((1 / 2 : ℝ) ^ j) ^ 3 := hBj_vol z j
      have hA2 : volume.real A₂ = ω₃ * ρ ^ 3 * hK ^ 3 * ((1 / 2 : ℝ) ^ (j + 1)) ^ 3 :=
        hBj_vol z (j + 1)
      have ha_pos : 0 < (1 / 2 : ℝ) ^ j := by positivity
      have hDj_pow : D_j ^ (3 + 2 * σ) =
          (2 * (ρ + 1)) ^ (3 + 2 * σ) * ((1 / 2 : ℝ) ^ j) ^ (3 + 2 * σ) * hK ^ (3 + 2 * σ) := by
        have h1 : D_j = (2 * (ρ + 1)) * ((1 / 2 : ℝ) ^ j * hK) := by dsimp [D_j, R_j]; ring
        rw [h1, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow ha_pos.le hhK.le, mul_assoc]
      have ha_sub : ((1 / 2 : ℝ) ^ j) ^ (3 + 2 * σ) * (((1 / 2 : ℝ) ^ j) ^ 3 *
          ((1 / 2 : ℝ) ^ j) ^ 3)⁻¹ = ((1 / 2 : ℝ) ^ j) ^ (2 * σ - 3) := by
        have h6 : ((1 / 2 : ℝ) ^ j) ^ 3 * ((1 / 2 : ℝ) ^ j) ^ 3 = ((1 / 2 : ℝ) ^ j) ^ (6 : ℝ) := by
          rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ j) 3, ← Real.rpow_add ha_pos]; norm_num
        rw [h6, ← Real.rpow_neg ha_pos.le, ← Real.rpow_add ha_pos]; congr 1; ring
      have hh_sub : hK ^ (3 + 2 * σ) * (hK ^ 3 * hK ^ 3)⁻¹ = hK ^ (2 * σ - 3) := by
        have h6 : hK ^ 3 * hK ^ 3 = hK ^ (6 : ℝ) := by
          rw [← Real.rpow_natCast hK 3, ← Real.rpow_add hhK]; norm_num
        rw [h6, ← Real.rpow_neg hhK.le, ← Real.rpow_add hhK]; congr 1; ring
      calc ((volume.real A₁ * volume.real A₂)⁻¹) ^ 2 *
            (volume.real A₁ * volume.real A₂ * D_j ^ (3 + 2 * σ))
          = (volume.real A₁ * volume.real A₂)⁻¹ * D_j ^ (3 + 2 * σ) := by
            field_simp [hv1.ne', hv2.ne']
        _ = (8 * ω₃⁻¹ ^ 2 * ρ⁻¹ ^ 6) *
              ((((1 / 2 : ℝ) ^ j) ^ 3 * ((1 / 2 : ℝ) ^ j) ^ 3)⁻¹ * (hK ^ 3 * hK ^ 3)⁻¹) *
              ((2 * (ρ + 1)) ^ (3 + 2 * σ) * ((1 / 2 : ℝ) ^ j) ^ (3 + 2 * σ) *
                hK ^ (3 + 2 * σ)) := by
            rw [hA1, hA2, hDj_pow, pow_succ (1 / 2 : ℝ) j]
            field_simp [hω₃_pos.ne', hρ.ne', hhK.ne', ha_pos.ne']; ring
        _ = (8 * ω₃⁻¹ ^ 2 * ρ⁻¹ ^ 6 * (2 * (ρ + 1)) ^ (3 + 2 * σ)) *
              (((1 / 2 : ℝ) ^ j) ^ (3 + 2 * σ) *
                (((1 / 2 : ℝ) ^ j) ^ 3 * ((1 / 2 : ℝ) ^ j) ^ 3)⁻¹) *
              (hK ^ (3 + 2 * σ) * (hK ^ 3 * hK ^ 3)⁻¹) := by ring
        _ = (8 * ω₃⁻¹ ^ 2 * ρ⁻¹ ^ 6 * (2 * (ρ + 1)) ^ (3 + 2 * σ)) *
              ((1 / 2 : ℝ) ^ j) ^ (2 * σ - 3) * hK ^ (2 * σ - 3) := by
            rw [ha_sub, hh_sub]
    calc (m_j z (j + 1) - m_j z j) ^ 2
        = ((volume.real A₁ * volume.real A₂)⁻¹) ^ 2 *
            (∫ q : E × E, (u q.2 - u q.1) ∂μ₁₂) ^ 2 := by rw [hdiff_prod, mul_pow]
      _ ≤ ((volume.real A₁ * volume.real A₂)⁻¹) ^ 2 *
            (volume.real A₁ * volume.real A₂ *
              (D_j ^ (3 + 2 * σ) * ∫ q : E × E in (M.cell K) ×ˢ (M.cell K),
                (M.face e ∩ Metric.closedBall q.1 R_j).indicator (fun _ ↦ (1 : ℝ)) z *
                  Ker q.1 q.2)) := hmul
      _ = (((volume.real A₁ * volume.real A₂)⁻¹) ^ 2 *
            (volume.real A₁ * volume.real A₂ * D_j ^ (3 + 2 * σ))) *
            ∫ q : E × E in (M.cell K) ×ˢ (M.cell K),
              (M.face e ∩ Metric.closedBall q.1 R_j).indicator (fun _ ↦ (1 : ℝ)) z *
                Ker q.1 q.2 := by ring
      _ = (8 * ω₃⁻¹ ^ 2 * ρ⁻¹ ^ 6 * (2 * (ρ + 1)) ^ (3 + 2 * σ)) *
            ((1 / 2 : ℝ) ^ j) ^ (2 * σ - 3) * hK ^ (2 * σ - 3) *
            ∫ q : E × E in (M.cell K) ×ˢ (M.cell K),
              (M.face e ∩ Metric.closedBall q.1 R_j).indicator (fun _ ↦ (1 : ℝ)) z *
                Ker q.1 q.2 := by rw [hcoeff_j]
  have hfin_e : IsFiniteMeasure (μHE[2].restrict (M.face e)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact M.euclideanHausdorffMeasure_face_lt_top e⟩
  have hm_j_contOn : ∀ n : ℕ, ContinuousOn (fun z : E ↦ m_j z n) (M.face e) := by
    intro n
    have hsub_e : M.face e ⊆ Metric.closedBall xK hK :=
      (M.face_subset_closure_cell he).trans (M.closure_cell_subset_closedBall hρ hball)
    suffices h_cb : ContinuousOn (fun z : E ↦ m_j z n) (Metric.closedBall xK hK) from
      h_cb.mono hsub_e
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Metric.closedBall xK hK).domRestrict (fun z : E ↦ m_j z n) =
        fun z : Metric.closedBall xK hK ↦
          (ω₃ * ρ ^ 3 * hK ^ 3 * ((1 / 2 : ℝ) ^ n) ^ 3)⁻¹ *
            ∫ w in Metric.ball (0 : E) (r_ball n), u (c_ball z.1 n + w) := by
      ext z
      change m_j z.1 n = _
      dsimp [m_j]
      rw [hBj_vol z.1 n]
      congr 1
      have hmp : MeasurePreserving (fun w : E ↦ c_ball z.1 n + w) volume volume :=
        measurePreserving_add_left volume (c_ball z.1 n)
      have hpre : (fun w : E ↦ c_ball z.1 n + w) ⁻¹' B_j z.1 n =
          Metric.ball (0 : E) (r_ball n) := by
        ext w; simp [B_j, Metric.mem_ball, dist_eq_norm]
      rw [← hpre, ← hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft _) _ _]
    rw [heq]
    have huc_cb : UniformContinuousOn u (Metric.closedBall xK (hK + rB)) :=
      (isCompact_closedBall xK (hK + rB)).uniformContinuousOn_of_continuous
        hu.continuous.continuousOn
    refine continuous_const.mul (Metric.continuous_iff.mpr fun z₀ ε hε ↦ ?_)
    let M_b : ℝ := volume.real (Metric.ball (0 : E) (r_ball n)) + 1
    have hMb_pos : 0 < M_b := by dsimp [M_b]; positivity
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.uniformContinuousOn_iff.mp huc_cb (ε / M_b) (div_pos hε hMb_pos)
    refine ⟨δ, hδ_pos, fun z hz ↦ ?_⟩
    have hmem_cb : ∀ (y : Metric.closedBall xK hK) (w : E), w ∈ Metric.ball (0 : E) (r_ball n) →
        c_ball y.1 n + w ∈ Metric.closedBall xK (hK + rB) := fun y w hw ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hy_le : ‖y.1 - xK‖ ≤ hK := by
        simpa [dist_eq_norm] using Metric.mem_closedBall.mp y.2
      have ha_nn : 0 ≤ 1 - (1 / 2 : ℝ) ^ n :=
        sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
      have ha_le : 1 - (1 / 2 : ℝ) ^ n ≤ 1 := by
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
      have hdiff : c_ball y.1 n + w - xK = (1 - (1 / 2 : ℝ) ^ n) • (y.1 - xK) + w := by
        dsimp [c_ball]; module
      rw [hdiff]
      calc ‖(1 - (1 / 2 : ℝ) ^ n) • (y.1 - xK) + w‖
          ≤ ‖(1 - (1 / 2 : ℝ) ^ n) • (y.1 - xK)‖ + ‖w‖ := norm_add_le _ _
        _ ≤ 1 * hK + r_ball n := by
            rw [norm_smul, Real.norm_of_nonneg ha_nn]
            have hw' : ‖w‖ ≤ r_ball n := by
              simpa [dist_zero_right] using (Metric.mem_ball.mp hw).le
            nlinarith
        _ ≤ hK + rB := by
            have hr_le : r_ball n ≤ rB := by
              dsimp [r_ball]
              nlinarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
                (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := n)]
            linarith
    have hint1 :
        IntegrableOn (fun w : E ↦ u (c_ball z.1 n + w)) (Metric.ball (0 : E) (r_ball n)) :=
      integrableOn_ball_of_continuous _ _ (hu.continuous.comp (continuous_const.add continuous_id))
    have hint2 :
        IntegrableOn (fun w : E ↦ u (c_ball z₀.1 n + w)) (Metric.ball (0 : E) (r_ball n)) :=
      integrableOn_ball_of_continuous _ _ (hu.continuous.comp (continuous_const.add continuous_id))
    rw [Real.dist_eq, ← integral_sub hint1 hint2]
    have habs_le : |∫ w in Metric.ball (0 : E) (r_ball n),
        (u (c_ball z.1 n + w) - u (c_ball z₀.1 n + w))| ≤
        volume.real (Metric.ball (0 : E) (r_ball n)) * (ε / M_b) := by
      calc |∫ w in Metric.ball (0 : E) (r_ball n), (u (c_ball z.1 n + w) - u (c_ball z₀.1 n + w))|
          = ‖∫ w in Metric.ball (0 : E) (r_ball n),
              (u (c_ball z.1 n + w) - u (c_ball z₀.1 n + w))‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∫ w in Metric.ball (0 : E) (r_ball n),
              ‖u (c_ball z.1 n + w) - u (c_ball z₀.1 n + w)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _w in Metric.ball (0 : E) (r_ball n), ε / M_b := by
            refine setIntegral_mono_on (hint1.sub hint2).norm
              (integrableOn_const (hs := measure_ball_lt_top.ne)) measurableSet_ball fun w hw ↦ ?_
            have hdist_pt : dist (c_ball z.1 n + w) (c_ball z₀.1 n + w) < δ := by
              have hdiff : (c_ball z.1 n + w) - (c_ball z₀.1 n + w) =
                  (1 - (1 / 2 : ℝ) ^ n) • (z.1 - z₀.1) := by dsimp [c_ball]; module
              rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg
                (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))]
              have ha_le : 1 - (1 / 2 : ℝ) ^ n ≤ 1 := by
                linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
              have hz_dist : ‖z.1 - z₀.1‖ < δ := by simpa [Subtype.dist_eq, dist_eq_norm] using hz
              nlinarith [norm_nonneg (z.1 - z₀.1)]
            exact (hδ _ (hmem_cb z w hw) _ (hmem_cb z₀ w hw) hdist_pt).le
        _ = volume.real (Metric.ball (0 : E) (r_ball n)) * (ε / M_b) := by
            rw [setIntegral_const, smul_eq_mul]
    calc |∫ w in Metric.ball (0 : E) (r_ball n), (u (c_ball z.1 n + w) - u (c_ball z₀.1 n + w))|
        ≤ volume.real (Metric.ball (0 : E) (r_ball n)) * (ε / M_b) := habs_le
      _ < M_b * (ε / M_b) := by
          gcongr; dsimp [M_b]; linarith
      _ = ε := mul_div_cancel₀ ε hMb_pos.ne'
  have hface_int : ∀ {f : E → ℝ}, ContinuousOn f (M.face e) →
      IntegrableOn f (M.face e) (μHE[2]) := fun {f} hf ↦
    let ⟨C, hC⟩ := (M.isCompact_face e).exists_bound_of_continuousOn hf
    Integrable.of_bound (hf.aestronglyMeasurable (M.measurableSet_face e)) C
      ((ae_restrict_mem (M.measurableSet_face e)).mono hC)
  have hm_j_int_e : ∀ n : ℕ,
      IntegrableOn (fun z : E ↦ (m_j z (n + 1) - m_j z n) ^ 2) (M.face e) (μHE[2]) := fun n ↦
    hface_int (((hm_j_contOn (n + 1)).sub (hm_j_contOn n)).pow 2)
  have hstep_int : ∀ j : ℕ,
      hK * ∫ z in M.face e, (m_j z (j + 1) - m_j z j) ^ 2 ∂μHE[2] ≤
        C_step * ((1 / 2 : ℝ) ^ j) ^ (2 * σ - 1) * hK ^ (2 * σ) *
          sobolevSlobodeckijSq σ (M.cell K) u := by
    intro j
    let R_j : ℝ := (1 / 2 : ℝ) ^ j * (ρ + 1) * hK
    have hRj_nn : 0 ≤ R_j := by dsimp [R_j]; positivity
    have hKer_meas : Measurable (fun q : E × E ↦ Ker q.1 q.2) := by dsimp [Ker]; fun_prop
    let Sj : Set (E × (E × E)) :=
      ((M.face e) ×ˢ Set.univ) ∩ {p | dist p.1 p.2.1 ≤ R_j}
    have hSj_meas : MeasurableSet Sj :=
      ((M.measurableSet_face e).prod MeasurableSet.univ).inter
        (isClosed_le (continuous_fst.dist (continuous_fst.comp continuous_snd))
          continuous_const).measurableSet
    have hind_joint : ∀ (z : E) (q : E × E),
        (M.face e ∩ Metric.closedBall q.1 R_j).indicator (fun _ ↦ (1 : ℝ)) z =
          Sj.indicator (fun _ ↦ (1 : ℝ)) (z, q) := fun z q ↦ by
      by_cases hzq : z ∈ M.face e ∩ Metric.closedBall q.1 R_j
      · have h' : (z, q) ∈ Sj := ⟨⟨hzq.1, trivial⟩, Metric.mem_closedBall.mp hzq.2⟩
        simp [hzq, h']
      · have h' : (z, q) ∉ Sj := fun h ↦ hzq ⟨h.1.1, Metric.mem_closedBall.mpr h.2⟩
        simp [hzq, h']
    have hjoint_int : Integrable
        (fun p : E × (E × E) ↦
          (M.face e ∩ Metric.closedBall p.2.1 R_j).indicator (fun _ ↦ (1 : ℝ)) p.1 *
            Ker p.2.1 p.2.2)
        ((μHE[2].restrict (M.face e)).prod
          ((volume.restrict (M.cell K)).prod (volume.restrict (M.cell K)))) := by
      simp_rw [hind_joint]
      refine (hKer_int.comp_snd (μ := μHE[2].restrict (M.face e))).mono'
        (((measurable_const.indicator hSj_meas).mul
          (hKer_meas.comp continuous_snd.measurable)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun p ↦ ?_)
      have hKer_nn : 0 ≤ Ker p.2.1 p.2.2 :=
        div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
      rw [Real.norm_of_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) hKer_nn)]
      exact mul_le_of_le_one_left hKer_nn
        (Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _)
    have hfub_eq : ∫ z in M.face e,
        (∫ q : E × E in (M.cell K) ×ˢ (M.cell K),
          (M.face e ∩ Metric.closedBall q.1 R_j).indicator (fun _ ↦ (1 : ℝ)) z *
            Ker q.1 q.2) ∂μHE[2] =
        ∫ q : E × E in (M.cell K) ×ˢ (M.cell K),
          (∫ z in M.face e,
            (M.face e ∩ Metric.closedBall q.1 R_j).indicator (fun _ ↦ (1 : ℝ)) z ∂μHE[2]) *
            Ker q.1 q.2 := by
      have h1 : ∀ z : EuclideanSpace ℝ (Fin 3),
          ∫ q : E × E in (M.cell K) ×ˢ (M.cell K),
            (M.face e ∩ Metric.closedBall q.1 R_j).indicator (fun _ ↦ (1 : ℝ)) z *
              Ker q.1 q.2 =
          ∫ q : E × E,
            (M.face e ∩ Metric.closedBall q.1 R_j).indicator (fun _ ↦ (1 : ℝ)) z *
              Ker q.1 q.2 ∂(volume.restrict (M.cell K)).prod (volume.restrict (M.cell K)) :=
        fun z ↦ by rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have h2 : ∀ q : E × E,
          ∫ z in M.face e,
            (M.face e ∩ Metric.closedBall q.1 R_j).indicator (fun _ ↦ (1 : ℝ)) z *
              Ker q.1 q.2 ∂μHE[2] =
          (∫ z in M.face e,
            (M.face e ∩ Metric.closedBall q.1 R_j).indicator (fun _ ↦ (1 : ℝ)) z ∂μHE[2]) *
            Ker q.1 q.2 := fun q ↦ integral_mul_const _ _
      calc ∫ z in M.face e,
            (∫ q : E × E in (M.cell K) ×ˢ (M.cell K),
              (M.face e ∩ Metric.closedBall q.1 R_j).indicator (fun _ ↦ (1 : ℝ)) z *
                Ker q.1 q.2) ∂μHE[2]
          = ∫ z in M.face e,
              (∫ q : E × E,
                (M.face e ∩ Metric.closedBall q.1 R_j).indicator (fun _ ↦ (1 : ℝ)) z *
                  Ker q.1 q.2 ∂(volume.restrict (M.cell K)).prod (volume.restrict (M.cell K)))
                  ∂μHE[2] :=
            integral_congr_ae (Filter.Eventually.of_forall h1)
        _ = ∫ q : E × E in (M.cell K) ×ˢ (M.cell K),
              (∫ z in M.face e,
                (M.face e ∩ Metric.closedBall q.1 R_j).indicator (fun _ ↦ (1 : ℝ)) z ∂μHE[2]) *
                Ker q.1 q.2 := by
            rw [MeasureTheory.integral_integral_swap hjoint_int, Measure.prod_restrict,
              ← Measure.volume_eq_prod]
            refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ h2 q)
    have hinner_le : ∫ q : E × E in (M.cell K) ×ˢ (M.cell K),
        (∫ z in M.face e,
          (M.face e ∩ Metric.closedBall q.1 R_j).indicator (fun _ ↦ (1 : ℝ)) z ∂μHE[2]) *
          Ker q.1 q.2 ≤
        C_face * R_j ^ 2 * sobolevSlobodeckijSq σ (M.cell K) u := by
      rw [← hKer_eq_slob, Measure.prod_restrict, ← Measure.volume_eq_prod, ← integral_const_mul]
      have hKer_mul_int : Integrable (fun q : E × E ↦ C_face * R_j ^ 2 * Ker q.1 q.2)
          (volume.restrict ((M.cell K) ×ˢ (M.cell K))) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]; exact hKer_int.const_mul _
      refine integral_mono_ae ?_ hKer_mul_int (Filter.Eventually.of_forall fun q ↦ ?_)
      · refine hKer_mul_int.mono' ?_ (Filter.Eventually.of_forall fun q ↦ ?_)
        · have hmeas_ind : Measurable fun q : E × E ↦
              ∫ z in M.face e,
                (M.face e ∩ Metric.closedBall q.1 R_j).indicator (fun _ ↦ (1 : ℝ)) z ∂μHE[2] := by
            have h_eq : (fun p : E × (E × E) ↦
                (M.face e ∩ Metric.closedBall p.2.1 R_j).indicator (fun _ ↦ (1 : ℝ)) p.1) =
                Sj.indicator (fun _ ↦ (1 : ℝ)) :=
              funext fun p ↦ hind_joint p.1 p.2
            exact (MeasureTheory.StronglyMeasurable.integral_prod_left'
              (μ := μHE[2].restrict (M.face e))
              (h_eq ▸ (measurable_const.indicator hSj_meas).stronglyMeasurable)).measurable
          exact (hmeas_ind.mul hKer_meas).aestronglyMeasurable
        · have hKer_nn : 0 ≤ Ker q.1 q.2 :=
            div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
          have hmeas_q : MeasurableSet (M.face e ∩ Metric.closedBall q.1 R_j) :=
            (M.measurableSet_face e).inter isClosed_closedBall.measurableSet
          have h_int_eq : ∫ z in M.face e,
              (M.face e ∩ Metric.closedBall q.1 R_j).indicator (fun _ ↦ (1 : ℝ)) z ∂μHE[2] =
              (μHE[2]).real (M.face e ∩ Metric.closedBall q.1 R_j) := by
            rw [integral_indicator hmeas_q, Measure.restrict_restrict hmeas_q,
              Set.inter_eq_left.mpr Set.inter_subset_left, setIntegral_const, smul_eq_mul,
              mul_one]
          rw [h_int_eq, Real.norm_of_nonneg (mul_nonneg measureReal_nonneg hKer_nn)]
          exact mul_le_mul_of_nonneg_right
            (M.hausdorffMeasure_face_inter_closedBall_le e q.1 hRj_nn) hKer_nn
      · dsimp only
        have hKer_nn : 0 ≤ Ker q.1 q.2 :=
          div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
        have hmeas_q : MeasurableSet (M.face e ∩ Metric.closedBall q.1 R_j) :=
          (M.measurableSet_face e).inter isClosed_closedBall.measurableSet
        have h_int_eq : ∫ z in M.face e,
            (M.face e ∩ Metric.closedBall q.1 R_j).indicator (fun _ ↦ (1 : ℝ)) z ∂μHE[2] =
            (μHE[2]).real (M.face e ∩ Metric.closedBall q.1 R_j) := by
          rw [integral_indicator hmeas_q, Measure.restrict_restrict hmeas_q,
            Set.inter_eq_left.mpr Set.inter_subset_left, setIntegral_const, smul_eq_mul,
            mul_one]
        rw [h_int_eq]
        exact mul_le_mul_of_nonneg_right
          (M.hausdorffMeasure_face_inter_closedBall_le e q.1 hRj_nn) hKer_nn
    have hint_z_le : ∫ z in M.face e, (m_j z (j + 1) - m_j z j) ^ 2 ∂μHE[2] ≤
        (8 * ω₃⁻¹ ^ 2 * ρ⁻¹ ^ 6 * (2 * (ρ + 1)) ^ (3 + 2 * σ)) *
          ((1 / 2 : ℝ) ^ j) ^ (2 * σ - 3) * hK ^ (2 * σ - 3) *
          (C_face * R_j ^ 2 * sobolevSlobodeckijSq σ (M.cell K) u) := by
      have hrhs_int : IntegrableOn
          (fun z : E ↦
            (8 * ω₃⁻¹ ^ 2 * ρ⁻¹ ^ 6 * (2 * (ρ + 1)) ^ (3 + 2 * σ)) *
              ((1 / 2 : ℝ) ^ j) ^ (2 * σ - 3) * hK ^ (2 * σ - 3) *
              ∫ q : E × E in (M.cell K) ×ˢ (M.cell K),
                (M.face e ∩ Metric.closedBall q.1 R_j).indicator (fun _ ↦ (1 : ℝ)) z *
                  Ker q.1 q.2)
          (M.face e) (μHE[2]) := by
        refine (Integrable.const_mul ?_ _)
        have heq_f : (fun z : E ↦
            ∫ q : E × E in (M.cell K) ×ˢ (M.cell K),
              (M.face e ∩ Metric.closedBall q.1 R_j).indicator (fun _ ↦ (1 : ℝ)) z *
                Ker q.1 q.2) = fun z : E ↦
            ∫ q : E × E,
              (M.face e ∩ Metric.closedBall q.1 R_j).indicator (fun _ ↦ (1 : ℝ)) z *
                Ker q.1 q.2 ∂(volume.restrict (M.cell K)).prod (volume.restrict (M.cell K)) :=
          funext fun z ↦ by rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        rw [heq_f]
        exact hjoint_int.integral_prod_left
      calc ∫ z in M.face e, (m_j z (j + 1) - m_j z j) ^ 2 ∂μHE[2]
          ≤ ∫ z in M.face e,
              ((8 * ω₃⁻¹ ^ 2 * ρ⁻¹ ^ 6 * (2 * (ρ + 1)) ^ (3 + 2 * σ)) *
                ((1 / 2 : ℝ) ^ j) ^ (2 * σ - 3) * hK ^ (2 * σ - 3) *
                ∫ q : E × E in (M.cell K) ×ˢ (M.cell K),
                  (M.face e ∩ Metric.closedBall q.1 R_j).indicator (fun _ ↦ (1 : ℝ)) z *
                    Ker q.1 q.2) ∂μHE[2] :=
            setIntegral_mono_on (hm_j_int_e j) hrhs_int (M.measurableSet_face e)
              fun z hz ↦ hstep_j j z hz
        _ = (8 * ω₃⁻¹ ^ 2 * ρ⁻¹ ^ 6 * (2 * (ρ + 1)) ^ (3 + 2 * σ)) *
              ((1 / 2 : ℝ) ^ j) ^ (2 * σ - 3) * hK ^ (2 * σ - 3) *
              ∫ z in M.face e,
                (∫ q : E × E in (M.cell K) ×ˢ (M.cell K),
                  (M.face e ∩ Metric.closedBall q.1 R_j).indicator (fun _ ↦ (1 : ℝ)) z *
                    Ker q.1 q.2) ∂μHE[2] :=
            integral_const_mul _ _
        _ ≤ (8 * ω₃⁻¹ ^ 2 * ρ⁻¹ ^ 6 * (2 * (ρ + 1)) ^ (3 + 2 * σ)) *
              ((1 / 2 : ℝ) ^ j) ^ (2 * σ - 3) * hK ^ (2 * σ - 3) *
              (C_face * R_j ^ 2 * sobolevSlobodeckijSq σ (M.cell K) u) := by
            rw [hfub_eq]
            exact mul_le_mul_of_nonneg_left hinner_le (by positivity)
    have hpow_j : ((1 / 2 : ℝ) ^ j) ^ (2 * σ - 3) * hK ^ (2 * σ - 3) * R_j ^ 2 * hK =
        (ρ + 1) ^ 2 * ((1 / 2 : ℝ) ^ j) ^ (2 * σ - 1) * hK ^ (2 * σ) := by
      have ha_pos : 0 < (1 / 2 : ℝ) ^ j := by positivity
      have ha_eq : ((1 / 2 : ℝ) ^ j) ^ (2 * σ - 3) * ((1 / 2 : ℝ) ^ j) ^ 2 =
          ((1 / 2 : ℝ) ^ j) ^ (2 * σ - 1) := by
        rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ j) 2, ← Real.rpow_add ha_pos]; congr 1; ring
      have hh_eq : hK ^ (2 * σ - 3) * hK ^ 2 * hK = hK ^ (2 * σ) := by
        rw [← Real.rpow_natCast hK 2]
        nth_rw 3 [← Real.rpow_one hK]
        rw [← Real.rpow_add hhK, ← Real.rpow_add hhK]; congr 1; ring
      calc ((1 / 2 : ℝ) ^ j) ^ (2 * σ - 3) * hK ^ (2 * σ - 3) * R_j ^ 2 * hK
          = (ρ + 1) ^ 2 * (((1 / 2 : ℝ) ^ j) ^ (2 * σ - 3) * ((1 / 2 : ℝ) ^ j) ^ 2) *
              (hK ^ (2 * σ - 3) * hK ^ 2 * hK) := by dsimp [R_j]; ring
        _ = (ρ + 1) ^ 2 * ((1 / 2 : ℝ) ^ j) ^ (2 * σ - 1) * hK ^ (2 * σ) := by
            rw [ha_eq, hh_eq]
    calc hK * ∫ z in M.face e, (m_j z (j + 1) - m_j z j) ^ 2 ∂μHE[2]
        ≤ hK * ((8 * ω₃⁻¹ ^ 2 * ρ⁻¹ ^ 6 * (2 * (ρ + 1)) ^ (3 + 2 * σ)) *
            ((1 / 2 : ℝ) ^ j) ^ (2 * σ - 3) * hK ^ (2 * σ - 3) *
            (C_face * R_j ^ 2 * sobolevSlobodeckijSq σ (M.cell K) u)) :=
          mul_le_mul_of_nonneg_left hint_z_le hhK.le
      _ = (8 * ω₃⁻¹ ^ 2 * ρ⁻¹ ^ 6 * (2 * (ρ + 1)) ^ (3 + 2 * σ) * C_face) *
            (((1 / 2 : ℝ) ^ j) ^ (2 * σ - 3) * hK ^ (2 * σ - 3) * R_j ^ 2 * hK) *
            sobolevSlobodeckijSq σ (M.cell K) u := by ring
      _ = C_step * ((1 / 2 : ℝ) ^ j) ^ (2 * σ - 1) * hK ^ (2 * σ) *
            sobolevSlobodeckijSq σ (M.cell K) u := by
          rw [hpow_j]; dsimp [C_step]; ring
  have hS_nn : 0 ≤ sobolevSlobodeckijSq σ (M.cell K) u :=
    setIntegral_nonneg (M.measurableSet_cell K) fun _ _ ↦
      setIntegral_nonneg (M.measurableSet_cell K) fun _ _ ↦
        div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have htel_N : ∀ N : ℕ,
      hK * ∫ z in M.face e, (m_j z N - m_j z 0) ^ 2 ∂μHE[2] ≤
        C_geom * C_step * hK ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u := by
    intro N
    have hpt_N : ∀ z : E,
        (m_j z N - m_j z 0) ^ 2 ≤
          (1 - q₁)⁻¹ * ∑ j ∈ Finset.range N,
            (((1 / 2 : ℝ) ^ j) ^ (-2 * δ)) * (m_j z (j + 1) - m_j z j) ^ 2 := by
      intro z
      have hsum_eq : m_j z N - m_j z 0 =
          ∑ j ∈ Finset.range N,
            (((1 / 2 : ℝ) ^ j) ^ δ) *
              (((1 / 2 : ℝ) ^ j) ^ (-δ) * (m_j z (j + 1) - m_j z j)) := by
        have h1 : ∀ j : ℕ,
            (((1 / 2 : ℝ) ^ j) ^ δ) *
              (((1 / 2 : ℝ) ^ j) ^ (-δ) * (m_j z (j + 1) - m_j z j)) =
              m_j z (j + 1) - m_j z j := fun j ↦ by
          have ha : 0 < (1 / 2 : ℝ) ^ j := by positivity
          rw [← mul_assoc, ← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero, one_mul]
        simp_rw [h1]
        exact (Finset.sum_range_sub (fun j ↦ m_j z j) N).symm
      rw [hsum_eq]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
        (fun j ↦ ((1 / 2 : ℝ) ^ j) ^ δ)
        (fun j ↦ ((1 / 2 : ℝ) ^ j) ^ (-δ) * (m_j z (j + 1) - m_j z j))
      have hq1_sum : ∑ j ∈ Finset.range N, (((1 / 2 : ℝ) ^ j) ^ δ) ^ 2 ≤ (1 - q₁)⁻¹ := by
        have hterm : ∀ j : ℕ, (((1 / 2 : ℝ) ^ j) ^ δ) ^ 2 = q₁ ^ j := fun j ↦ by
          have ha : 0 < (1 / 2 : ℝ) ^ j := by positivity
          rw [← Real.rpow_natCast (((1 / 2 : ℝ) ^ j) ^ δ) 2, ← Real.rpow_mul ha.le,
            ← Real.rpow_natCast (1 / 2 : ℝ) j, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast q₁ j]
          dsimp [q₁]
          rw [← Real.rpow_mul (by norm_num)]
          congr 1; ring
        simp_rw [hterm]
        have hq1_nn : 0 ≤ q₁ := by dsimp [q₁]; positivity
        rw [geom_sum_eq (ne_of_lt hq₁_lt), ← neg_div_neg_eq, neg_sub, neg_sub,
          div_eq_mul_inv]
        calc (1 - q₁ ^ N) * (1 - q₁)⁻¹ ≤ 1 * (1 - q₁)⁻¹ :=
              mul_le_mul_of_nonneg_right (sub_le_self 1 (pow_nonneg hq1_nn N))
                (inv_nonneg.mpr (sub_nonneg.mpr hq₁_lt.le))
          _ = (1 - q₁)⁻¹ := one_mul _
      have hterm2 : ∀ j : ℕ,
          (((1 / 2 : ℝ) ^ j) ^ (-δ) * (m_j z (j + 1) - m_j z j)) ^ 2 =
            (((1 / 2 : ℝ) ^ j) ^ (-2 * δ)) * (m_j z (j + 1) - m_j z j) ^ 2 := fun j ↦ by
        have ha : 0 < (1 / 2 : ℝ) ^ j := by positivity
        rw [mul_pow, ← Real.rpow_natCast (((1 / 2 : ℝ) ^ j) ^ (-δ)) 2,
          ← Real.rpow_mul ha.le]; congr 2; ring
      simp_rw [hterm2] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right hq1_sum
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)))
    have hint_lhs : IntegrableOn (fun z : E ↦ (m_j z N - m_j z 0) ^ 2) (M.face e) (μHE[2]) :=
      hface_int (((hm_j_contOn N).sub (hm_j_contOn 0)).pow 2)
    have hint_rhs : IntegrableOn
        (fun z : E ↦ (1 - q₁)⁻¹ * ∑ j ∈ Finset.range N,
          (((1 / 2 : ℝ) ^ j) ^ (-2 * δ)) * (m_j z (j + 1) - m_j z j) ^ 2)
        (M.face e) (μHE[2]) :=
      (MeasureTheory.integrable_finsetSum _ fun j _ ↦
        (hm_j_int_e j).const_mul _).const_mul _
    calc hK * ∫ z in M.face e, (m_j z N - m_j z 0) ^ 2 ∂μHE[2]
        ≤ hK * ∫ z in M.face e, (1 - q₁)⁻¹ * ∑ j ∈ Finset.range N,
            (((1 / 2 : ℝ) ^ j) ^ (-2 * δ)) * (m_j z (j + 1) - m_j z j) ^ 2 ∂μHE[2] :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_on hint_lhs hint_rhs (M.measurableSet_face e)
              fun z _ ↦ hpt_N z) hhK.le
      _ = (1 - q₁)⁻¹ * ∑ j ∈ Finset.range N,
            (((1 / 2 : ℝ) ^ j) ^ (-2 * δ)) *
              (hK * ∫ z in M.face e, (m_j z (j + 1) - m_j z j) ^ 2 ∂μHE[2]) := by
          rw [integral_const_mul, integral_finset_sum_real _ _ fun j _ ↦
            (hm_j_int_e j).const_mul _]
          simp_rw [integral_const_mul]
          rw [← mul_assoc, mul_comm hK (1 - q₁)⁻¹, mul_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [E]
          ring
      _ ≤ (1 - q₁)⁻¹ * ∑ j ∈ Finset.range N,
            (((1 / 2 : ℝ) ^ j) ^ (-2 * δ)) *
              (C_step * ((1 / 2 : ℝ) ^ j) ^ (2 * σ - 1) * hK ^ (2 * σ) *
                sobolevSlobodeckijSq σ (M.cell K) u) := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hstep_int j)
              (Real.rpow_nonneg (by positivity) _))
            (inv_nonneg.mpr (by linarith [hq₁_lt]))
      _ = ((1 - q₁)⁻¹ * C_step * hK ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u) *
            ∑ j ∈ Finset.range N, q₂ ^ j := by
          have hq2_term : ∀ j : ℕ,
              (((1 / 2 : ℝ) ^ j) ^ (-2 * δ)) *
                (C_step * ((1 / 2 : ℝ) ^ j) ^ (2 * σ - 1) * hK ^ (2 * σ) *
                  sobolevSlobodeckijSq σ (M.cell K) u) =
              (C_step * hK ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u) * q₂ ^ j := fun j ↦ by
            have ha : 0 < (1 / 2 : ℝ) ^ j := by positivity
            have hpow : ((1 / 2 : ℝ) ^ j) ^ (-2 * δ) * ((1 / 2 : ℝ) ^ j) ^ (2 * σ - 1) =
                q₂ ^ j := by
              rw [← Real.rpow_add ha, ← Real.rpow_natCast (1 / 2 : ℝ) j,
                ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast q₂ j]
              dsimp [q₂]
              rw [← Real.rpow_mul (by norm_num)]
              congr 1; ring
            calc (((1 / 2 : ℝ) ^ j) ^ (-2 * δ)) *
                  (C_step * ((1 / 2 : ℝ) ^ j) ^ (2 * σ - 1) * hK ^ (2 * σ) *
                    sobolevSlobodeckijSq σ (M.cell K) u)
                = (C_step * hK ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u) *
                    (((1 / 2 : ℝ) ^ j) ^ (-2 * δ) * ((1 / 2 : ℝ) ^ j) ^ (2 * σ - 1)) := by ring
              _ = (C_step * hK ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u) * q₂ ^ j := by
                  rw [hpow]
          simp_rw [hq2_term, ← Finset.mul_sum]; ring
      _ ≤ ((1 - q₁)⁻¹ * C_step * hK ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u) *
            (1 - q₂)⁻¹ := by
          have hq2_nn : 0 ≤ q₂ := by dsimp [q₂]; positivity
          have hq2_sum : ∑ j ∈ Finset.range N, q₂ ^ j ≤ (1 - q₂)⁻¹ := by
            rw [geom_sum_eq (ne_of_lt hq₂_lt), ← neg_div_neg_eq, neg_sub, neg_sub,
              div_eq_mul_inv]
            calc (1 - q₂ ^ N) * (1 - q₂)⁻¹ ≤ 1 * (1 - q₂)⁻¹ :=
                  mul_le_mul_of_nonneg_right (sub_le_self 1 (pow_nonneg hq2_nn N))
                    (inv_nonneg.mpr (sub_nonneg.mpr hq₂_lt.le))
              _ = (1 - q₂)⁻¹ := one_mul _
          exact mul_le_mul_of_nonneg_left hq2_sum (by positivity)
      _ = C_geom * C_step * hK ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u := by
          dsimp [C_geom]; ring
  have huc : UniformContinuousOn u (closure (M.cell K)) :=
    (M.isCompact_closure_cell K).uniformContinuousOn_of_continuous hu.continuous.continuousOn
  have hlimit : hK * ∫ z in M.face e, (u z - m_j z 0) ^ 2 ∂μHE[2] ≤
      2 * C_geom * C_step * hK ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u := by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    let M_e : ℝ := 2 * hK * (μHE[2]).real (M.face e) + 1
    have hMe_pos : 0 < M_e := by dsimp [M_e]; positivity
    let ε : ℝ := Real.sqrt (η / M_e)
    have hε_pos : 0 < ε := Real.sqrt_pos.mpr (div_pos hη hMe_pos)
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ_u, hδu_pos, hδu⟩ := huc ε hε_pos
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
      (div_pos hδu_pos (mul_pos (by positivity : (0 : ℝ) < ρ + 1) hhK))
      (by norm_num : (1 / 2 : ℝ) < 1)
    have hN_rad : (1 / 2 : ℝ) ^ N * (ρ + 1) * hK < δ_u := by
      rw [lt_div_iff₀ (mul_pos (by positivity : (0 : ℝ) < ρ + 1) hhK)] at hN
      linarith
    have hunif_N : ∀ z ∈ M.face e, |u z - m_j z N| ≤ ε := by
      intro z hz
      have hdiff_N : u z - m_j z N = (volume.real (B_j z N))⁻¹ * ∫ w in B_j z N, (u z - u w) := by
        rw [integral_sub (integrableOn_const (hs := measure_ball_lt_top.ne))
          (integrableOn_ball_of_continuous _ _ hu.continuous), setIntegral_const, smul_eq_mul]
        dsimp [m_j]
        have hvN : volume.real (B_j z N) ≠ 0 := (hBj_vol_pos z N).ne'
        calc u z - (volume.real (B_j z N))⁻¹ * ∫ w in B_j z N, u w
            = ((volume.real (B_j z N))⁻¹ * volume.real (B_j z N)) * u z -
                (volume.real (B_j z N))⁻¹ * ∫ w in B_j z N, u w := by
              rw [inv_mul_cancel₀ hvN, one_mul]
          _ = (volume.real (B_j z N))⁻¹ * (volume.real (B_j z N) * u z -
                ∫ w in B_j z N, u w) := by ring
      have hint_abs : |∫ w in B_j z N, (u z - u w)| ≤ volume.real (B_j z N) * ε := by
        calc |∫ w in B_j z N, (u z - u w)|
            = ‖∫ w in B_j z N, (u z - u w)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ w in B_j z N, ‖u z - u w‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ _w in B_j z N, ε := by
              refine setIntegral_mono_on
                (integrableOn_ball_of_continuous _ _ (continuous_const.sub hu.continuous).norm)
                (integrableOn_const (hs := measure_ball_lt_top.ne)) measurableSet_ball fun w hw ↦ ?_
              have hd_lt : dist z w < δ_u := by
                rw [dist_eq_norm, norm_sub_rev]
                exact (hBj_dist z hz N w hw).trans_lt hN_rad
              exact (hδu z (M.face_subset_closure_cell he hz) w
                (subset_closure (hBj_sub z hz N hw)) hd_lt).le
          _ = volume.real (B_j z N) * ε := by rw [setIntegral_const, smul_eq_mul]
      calc |u z - m_j z N|
          = (volume.real (B_j z N))⁻¹ * |∫ w in B_j z N, (u z - u w)| := by
            rw [hdiff_N, abs_mul, abs_of_pos (inv_pos.mpr (hBj_vol_pos z N))]
        _ ≤ (volume.real (B_j z N))⁻¹ * (volume.real (B_j z N) * ε) :=
            mul_le_mul_of_nonneg_left hint_abs (inv_nonneg.mpr (hBj_vol_pos z N).le)
        _ = ε := by
            rw [← mul_assoc, inv_mul_cancel₀ (hBj_vol_pos z N).ne', one_mul]
    have hint_u0 : IntegrableOn (fun z : E ↦ (u z - m_j z 0) ^ 2) (M.face e) (μHE[2]) :=
      hface_int ((hu.continuous.continuousOn.sub (hm_j_contOn 0)).pow 2)
    have hint_uN : IntegrableOn (fun z : E ↦ (u z - m_j z N) ^ 2) (M.face e) (μHE[2]) :=
      hface_int ((hu.continuous.continuousOn.sub (hm_j_contOn N)).pow 2)
    have hint_N0 : IntegrableOn (fun z : E ↦ (m_j z N - m_j z 0) ^ 2) (M.face e) (μHE[2]) :=
      hface_int (((hm_j_contOn N).sub (hm_j_contOn 0)).pow 2)
    have htri : ∫ z in M.face e, (u z - m_j z 0) ^ 2 ∂μHE[2] ≤
        2 * ∫ z in M.face e, (u z - m_j z N) ^ 2 ∂μHE[2] +
          2 * ∫ z in M.face e, (m_j z N - m_j z 0) ^ 2 ∂μHE[2] := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hint_uN.const_mul 2)
        (hint_N0.const_mul 2)]
      refine setIntegral_mono_on hint_u0
        ((hint_uN.const_mul 2).add (hint_N0.const_mul 2)) (M.measurableSet_face e) fun z _ ↦ ?_
      nlinarith [sq_nonneg ((u z - m_j z N) - (m_j z N - m_j z 0))]
    have huN_le : ∫ z in M.face e, (u z - m_j z N) ^ 2 ∂μHE[2] ≤
        (μHE[2]).real (M.face e) * ε ^ 2 := by
      calc ∫ z in M.face e, (u z - m_j z N) ^ 2 ∂μHE[2]
          ≤ ∫ _z in M.face e, ε ^ 2 ∂μHE[2] := by
            refine setIntegral_mono_on hint_uN
              (integrableOn_const (hs := (M.euclideanHausdorffMeasure_face_lt_top e).ne))
              (M.measurableSet_face e) fun z hz ↦ ?_
            have h1 := hunif_N z hz
            calc (u z - m_j z N) ^ 2 = |u z - m_j z N| ^ 2 := (sq_abs _).symm
              _ ≤ ε ^ 2 := by gcongr
        _ = (μHE[2]).real (M.face e) * ε ^ 2 := by rw [setIntegral_const, smul_eq_mul]
    have hη_le : 2 * hK * ((μHE[2]).real (M.face e) * ε ^ 2) ≤ η := by
      have hε_sq : ε ^ 2 = η / M_e := Real.sq_sqrt (div_nonneg hη.le hMe_pos.le)
      rw [hε_sq]
      calc 2 * hK * ((μHE[2]).real (M.face e) * (η / M_e))
          = (2 * hK * (μHE[2]).real (M.face e)) * (η / M_e) := by ring
        _ ≤ M_e * (η / M_e) := by
            gcongr; dsimp [M_e]; linarith
        _ = η := mul_div_cancel₀ η hMe_pos.ne'
    have htel := htel_N N
    calc hK * ∫ z in M.face e, (u z - m_j z 0) ^ 2 ∂μHE[2]
        ≤ hK * ((2 * ∫ z in M.face e, (u z - m_j z N) ^ 2 ∂μHE[2]) +
            (2 * ∫ z in M.face e, (m_j z N - m_j z 0) ^ 2 ∂μHE[2])) :=
          mul_le_mul_of_nonneg_left htri hhK.le
      _ = (2 * hK * ∫ z in M.face e, (u z - m_j z N) ^ 2 ∂μHE[2]) +
            (2 * (hK * ∫ z in M.face e, (m_j z N - m_j z 0) ^ 2 ∂μHE[2])) := by ring
      _ ≤ 2 * hK * ((μHE[2]).real (M.face e) * ε ^ 2) +
            2 * (C_geom * C_step * hK ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u) :=
          add_le_add (mul_le_mul_of_nonneg_left huN_le (by positivity))
            (mul_le_mul_of_nonneg_left htel (by norm_num))
      _ ≤ η + 2 * C_geom * C_step * hK ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u := by
          linarith
      _ = 2 * C_geom * C_step * hK ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u + η := by ring
  simp_rw [hm0] at hlimit
  have h1 : 0 ≤ M.cellDiam K ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u :=
    mul_nonneg (Real.rpow_nonneg hhK.le _) hS_nn
  calc M.cellDiam K *
        ∫ z in M.face e, (u z - ballAvgTaylorPoly 0 xK (ρ * M.cellDiam K) u z) ^ 2 ∂μHE[2]
      ≤ 2 * C_geom * C_step * M.cellDiam K ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u := hlimit
    _ ≤ C_tr * M.cellDiam K ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u := by
        dsimp only [C_tr]; linarith

/-- Combined cell and face $H^\sigma(K)$ ($\sigma \in (1/2, 1)$) approximation bound for
`PolyhedralMesh.cellL2Proj`. -/
theorem exists_cellL2Proj_zero_frac_bound
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (M : PolyhedralMesh 3 Ω)
    {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) {σ : ℝ} (hσ0 : 1 / 2 < σ) (hσ1 : σ < 1) :
    ∃ C_zero > 0, ∀ (K : M.Cell) (xK : EuclideanSpace ℝ (Fin 3)),
      Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K →
      ∀ e ∈ M.cellFaces K,
      ∀ u : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ 1 u →
        (∫ x in M.cell K, (u x - (M.cellL2Proj m K u).1 x) ^ 2) +
          M.cellDiam K *
            ∫ y in M.face e, (u y - (M.cellL2Proj m K u).1 y) ^ 2 ∂μHE[2] ≤
        C_zero * M.cellDiam K ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u := by
  let E := EuclideanSpace ℝ (Fin 3)
  let C_l2 := (volume.real (Metric.ball (0 : E) 1))⁻¹ * ρ⁻¹ ^ 3
  let C_face := 4 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
  obtain ⟨C_tr, hC_tr, htr_bound⟩ := M.ballAvgTaylorPoly_zero_face_trace_le hρ hσ0 hσ1
  obtain ⟨C_sup, hC_sup, hsup_bound⟩ := exists_polyFunSubmodule_supNormOn_sq_le 3 hρ m
  have hω₃_pos : 0 < volume.real (Metric.ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hω₂_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  let C_zero := C_l2 + 2 * C_tr + 8 * C_face * C_sup * C_l2
  refine ⟨C_zero, by positivity, fun K xK hball e he u hu ↦ ?_⟩
  let hK := M.cellDiam K
  have hhK : 0 < hK := M.cellDiam_pos K
  let P₀ := ballAvgTaylorPoly 0 xK (ρ * hK) u
  have hP₀_mem : P₀ ∈ Module.polyFunSubmodule E m :=
    Module.polyFunSubmodule_mono (Nat.zero_le m)
      (ballAvgTaylorPoly_mem_polyFunSubmodule 0 xK (ρ * hK) (hu.of_le (by norm_num)))
  have hmeas_K_lt : volume (M.cell K) < ⊤ :=
    (measure_mono subset_closure).trans_lt (M.isCompact_closure_cell K).measure_lt_top
  have hfin_K : IsFiniteMeasure (volume.restrict (M.cell K)) := ⟨by simpa using hmeas_K_lt⟩
  have hu_memLp : MemLp u 2 (volume.restrict (M.cell K)) := by
    obtain ⟨C, hC⟩ := (M.isCompact_closure_cell K).exists_bound_of_continuousOn
      hu.continuous.continuousOn
    exact MemLp.of_bound hu.continuous.aestronglyMeasurable (max C 0)
      ((ae_restrict_mem (M.measurableSet_cell K)).mono fun x hx ↦
        (hC x (subset_closure hx)).trans (le_max_left _ _))
  have hl2_P₀ : ∫ x in M.cell K, (u x - P₀ x) ^ 2 ≤
      C_l2 * hK ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u :=
    M.ballAvgTaylorPoly_zero_l2_le hρ K xK hball (by linarith) hσ1 hu
  have hl2_Q : ∫ x in M.cell K, (u x - (M.cellL2Proj m K u).1 x) ^ 2 ≤
      C_l2 * hK ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u :=
    (M.setIntegral_sub_cellL2Proj_sq_le_of_mem m K hu_memLp hP₀_mem).trans hl2_P₀
  let q := (M.cellL2Proj m K u).1 - P₀
  have hq_mem : q ∈ Module.polyFunSubmodule E m :=
    Submodule.sub_mem _ (M.cellL2Proj m K u).2 hP₀_mem
  have hq_cont : Continuous q :=
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hq_mem).1.continuous
  have hP₀_cont : Continuous P₀ :=
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      hP₀_mem).1.continuous
  have hQ_cont : Continuous (M.cellL2Proj m K u).1 :=
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (M.cellL2Proj m K u).2).1.continuous
  have hq_l2 : ∫ x in M.cell K, (q x) ^ 2 ≤
      4 * C_l2 * hK ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u := by
    have hint_q : IntegrableOn (fun x : E ↦ (q x) ^ 2) (M.cell K) :=
      M.integrableOn_cell_of_continuous K (hq_cont.pow 2)
    have hint_uQ : IntegrableOn (fun x : E ↦ (u x - (M.cellL2Proj m K u).1 x) ^ 2) (M.cell K) :=
      M.integrableOn_cell_of_continuous K ((hu.continuous.sub hQ_cont).pow 2)
    have hint_uP : IntegrableOn (fun x : E ↦ (u x - P₀ x) ^ 2) (M.cell K) :=
      M.integrableOn_cell_of_continuous K ((hu.continuous.sub hP₀_cont).pow 2)
    calc ∫ x in M.cell K, (q x) ^ 2
        ≤ ∫ x in M.cell K, (2 * (u x - (M.cellL2Proj m K u).1 x) ^ 2 + 2 * (u x - P₀ x) ^ 2) := by
          refine setIntegral_mono_on hint_q ((hint_uQ.const_mul 2).add (hint_uP.const_mul 2))
            (M.measurableSet_cell K) fun x _ ↦ ?_
          dsimp [q]; nlinarith [sq_nonneg ((u x - (M.cellL2Proj m K u).1 x) + (u x - P₀ x))]
      _ = (2 * ∫ x in M.cell K, (u x - (M.cellL2Proj m K u).1 x) ^ 2) +
            (2 * ∫ x in M.cell K, (u x - P₀ x) ^ 2) := by
          rw [integral_add (hint_uQ.const_mul 2) (hint_uP.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ 4 * C_l2 * hK ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u := by
          dsimp only [E] at *; linarith
  have he_sub_cb : M.face e ⊆ Metric.closedBall xK hK :=
    (M.face_subset_closure_cell he).trans (M.closure_cell_subset_closedBall hρ hball)
  have he_meas_le : (μHE[2]).real (M.face e) ≤ C_face * hK ^ 2 := by
    have heq : M.face e = M.face e ∩ Metric.closedBall xK hK :=
      (Set.inter_eq_left.mpr he_sub_cb).symm
    rw [heq]
    exact M.hausdorffMeasure_face_inter_closedBall_le e xK hhK.le
  have hface_int : ∀ {f : E → ℝ}, Continuous f →
      IntegrableOn f (M.face e) (μHE[2]) := fun {f} hf ↦
    let ⟨_, hC⟩ := (M.isCompact_face e).exists_bound_of_continuousOn hf.continuousOn
    Measure.integrableOn_of_bounded (M.euclideanHausdorffMeasure_face_lt_top e).ne
      hf.aestronglyMeasurable ((ae_restrict_mem (M.measurableSet_face e)).mono hC)
  have hint_qe : IntegrableOn (fun y : E ↦ (q y) ^ 2) (M.face e) (μHE[2]) :=
    hface_int (hq_cont.pow 2)
  have hq_trace : hK * ∫ y in M.face e, (q y) ^ 2 ∂μHE[2] ≤
      4 * C_face * C_sup * C_l2 * hK ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u := by
    have hq_sup := hsup_bound M K xK hball q hq_mem
    have hbdd : BddAbove ((fun x ↦ |q x|) '' Metric.closedBall xK hK) :=
      ((isCompact_closedBall xK hK).image (continuous_abs.comp hq_cont)).bddAbove
    have hpt_q : ∀ y ∈ M.face e, (q y) ^ 2 ≤
        C_sup * hK⁻¹ ^ 3 * ∫ x in M.cell K, (q x) ^ 2 := fun y hy ↦ by
      have hy_cb := he_sub_cb hy
      have h1 : |q y| ≤ FiniteElement.supNormOn (Metric.closedBall xK hK) q :=
        FiniteElement.abs_apply_le_supNormOn hbdd hy_cb
      calc (q y) ^ 2 = |q y| ^ 2 := (sq_abs _).symm
        _ ≤ (FiniteElement.supNormOn (Metric.closedBall xK hK) q) ^ 2 := by gcongr
        _ ≤ C_sup * hK⁻¹ ^ 3 * ∫ x in M.cell K, (q x) ^ 2 := hq_sup
    have hint_q_nn : 0 ≤ ∫ x in M.cell K, (q x) ^ 2 :=
      setIntegral_nonneg (M.measurableSet_cell K) fun _ _ ↦ sq_nonneg _
    have hcancel : hK * ((C_face * hK ^ 2) * (C_sup * hK⁻¹ ^ 3)) = C_face * C_sup := by
      field_simp [hhK.ne']
    calc hK * ∫ y in M.face e, (q y) ^ 2 ∂μHE[2]
        ≤ hK * ∫ _y in M.face e, (C_sup * hK⁻¹ ^ 3 * ∫ x in M.cell K, (q x) ^ 2) ∂μHE[2] :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_on hint_qe
              (integrableOn_const (hs := (M.euclideanHausdorffMeasure_face_lt_top e).ne))
              (M.measurableSet_face e) hpt_q) hhK.le
      _ = hK * ((μHE[2]).real (M.face e) * (C_sup * hK⁻¹ ^ 3 * ∫ x in M.cell K, (q x) ^ 2)) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ hK * ((C_face * hK ^ 2) * (C_sup * hK⁻¹ ^ 3 * ∫ x in M.cell K, (q x) ^ 2)) := by
          gcongr
      _ = (hK * ((C_face * hK ^ 2) * (C_sup * hK⁻¹ ^ 3))) * ∫ x in M.cell K, (q x) ^ 2 := by ring
      _ = (C_face * C_sup) * ∫ x in M.cell K, (q x) ^ 2 := by rw [hcancel]
      _ ≤ (C_face * C_sup) * (4 * C_l2 * hK ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u) := by
          gcongr
      _ = 4 * C_face * C_sup * C_l2 * hK ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u := by ring
  have hint_uQe : IntegrableOn (fun y : E ↦ (u y - (M.cellL2Proj m K u).1 y) ^ 2)
      (M.face e) (μHE[2]) :=
    hface_int ((hu.continuous.sub hQ_cont).pow 2)
  have hint_uPe : IntegrableOn (fun y : E ↦ (u y - P₀ y) ^ 2) (M.face e) (μHE[2]) :=
    hface_int ((hu.continuous.sub hP₀_cont).pow 2)
  have htr_Q : hK * ∫ y in M.face e, (u y - (M.cellL2Proj m K u).1 y) ^ 2 ∂μHE[2] ≤
      (2 * C_tr + 8 * C_face * C_sup * C_l2) * hK ^ (2 * σ) *
        sobolevSlobodeckijSq σ (M.cell K) u := by
    calc hK * ∫ y in M.face e, (u y - (M.cellL2Proj m K u).1 y) ^ 2 ∂μHE[2]
        ≤ hK * ∫ y in M.face e, (2 * (u y - P₀ y) ^ 2 + 2 * (q y) ^ 2) ∂μHE[2] := by
          refine mul_le_mul_of_nonneg_left
            (setIntegral_mono_on hint_uQe ((hint_uPe.const_mul 2).add (hint_qe.const_mul 2))
              (M.measurableSet_face e) fun y _ ↦ ?_) hhK.le
          dsimp [q]; nlinarith [sq_nonneg ((u y - P₀ y) + ((M.cellL2Proj m K u).1 y - P₀ y))]
      _ = 2 * (hK * ∫ y in M.face e, (u y - P₀ y) ^ 2 ∂μHE[2]) +
            2 * (hK * ∫ y in M.face e, (q y) ^ 2 ∂μHE[2]) := by
          rw [integral_add (hint_uPe.const_mul 2) (hint_qe.const_mul 2),
            integral_const_mul, integral_const_mul]; ring
      _ ≤ 2 * (C_tr * hK ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u) +
            2 * (4 * C_face * C_sup * C_l2 * hK ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u) :=
          add_le_add (mul_le_mul_of_nonneg_left (htr_bound K xK hball e he u hu) zero_le_two)
            (mul_le_mul_of_nonneg_left hq_trace zero_le_two)
      _ = (2 * C_tr + 8 * C_face * C_sup * C_l2) * hK ^ (2 * σ) *
            sobolevSlobodeckijSq σ (M.cell K) u := by ring
  dsimp [C_zero]
  nlinarith [hl2_Q, htr_Q]

end FractionalTrace

end PolyhedralMesh

end NumericalAnalysis.PolyhedralFEM

end
