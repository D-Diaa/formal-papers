/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.PolyhedralFEM.AveragedTaylor

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Three-Dimensional Fractional Sobolev Seminorms and $H^\sigma$ Ball-Average Estimates

Defines the three-dimensional Gagliardo--Slobodeckij seminorm square `sobolevSlobodeckijSq` and
arbitrary-order fractional Sobolev seminorm square `sobolevSeminormSq`, establishes product
integrability of difference-quotient kernels on polyhedral cells, proves directional derivative
monotonicity and spherical face-measure bounds, and derives the $H^\sigma(K)$ ($\sigma \in (0, 1)$)
$L^2(K)$ approximation bound for the constant ball-averaged Taylor polynomial under standard Lean
axioms.

## Main declarations

* `NumericalAnalysis.PolyhedralFEM.sobolevSlobodeckijSq`,
  `NumericalAnalysis.PolyhedralFEM.sobolevSlobodeckijSq_def`: three-dimensional
  Gagliardo--Slobodeckij seminorm square for $s \in (0, 1)$.
* `NumericalAnalysis.PolyhedralFEM.sobolevSeminormSq`,
  `NumericalAnalysis.PolyhedralFEM.sobolevSeminormSq_def`,
  `NumericalAnalysis.PolyhedralFEM.sobolevSeminormSq_of_nat`,
  `NumericalAnalysis.PolyhedralFEM.sobolevSeminormSq_eq_sobolevSlobodeckijSq_of_lt_one`:
  three-dimensional Sobolev seminorm square $|u|_{H^t(K)}^2$ for $t \ge 0$.
* `NumericalAnalysis.PolyhedralFEM.PolyhedralMesh.integrable_slobodeckij_prod`,
  `NumericalAnalysis.PolyhedralFEM.PolyhedralMesh.integrable_seminorm_prod`: product
  integrability of fractional difference-quotient kernels on `M.cell K ×ˢ M.cell K`.
* `NumericalAnalysis.PolyhedralFEM.PolyhedralMesh.sobolevSeminormSq_fderiv_apply_le`:
  directional derivative monotonicity $|D_v u|_{H^{r_0 + \sigma}(K)}^2 \le |u|_{H^{r_0 + 1 +
  \sigma}(K)}^2$ for unit vectors $v$.
* `NumericalAnalysis.PolyhedralFEM.PolyhedralMesh.hausdorffMeasure_face_inter_closedBall_le`:
  quadratic area bound $\mathcal{H}^2(e \cap \overline{B(z_0, R)}) \le 4\omega_2 R^2$ on
  polyhedral faces.
* `NumericalAnalysis.PolyhedralFEM.PolyhedralMesh.ballAvgTaylorPoly_zero_l2_le`: fractional
  $H^\sigma(K)$ ($\sigma \in (0, 1)$) $L^2(K)$ error bound for `ballAvgTaylorPoly 0`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace NumericalAnalysis.PolyhedralFEM

section FractionalSeminorms

private lemma integrableOn_ball_of_continuous {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    IntegrableOn f (Metric.ball x₀ r) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall x₀ r)).mono_set
    ball_subset_closedBall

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

/-- Three-dimensional Gagliardo--Slobodeckij seminorm square
`|v|_{H^s(K)}^2 = ∫ x in K, ∫ y in K, (v x - v y) ^ 2 / ‖x - y‖ ^ (3 + 2 * s)` for `s ∈ (0, 1)`
and `K ⊆ ℝ^3`. -/
@[expose] def sobolevSlobodeckijSq (s : ℝ) (K : Set (EuclideanSpace ℝ (Fin 3)))
    (v : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ x in K, ∫ y in K, (v x - v y) ^ 2 / ‖x - y‖ ^ (3 + 2 * s)

/-- Definitional unfolding of `sobolevSlobodeckijSq`. -/
theorem sobolevSlobodeckijSq_def (s : ℝ) (K : Set (EuclideanSpace ℝ (Fin 3)))
    (v : EuclideanSpace ℝ (Fin 3) → ℝ) :
    sobolevSlobodeckijSq s K v =
      ∫ x in K, ∫ y in K, (v x - v y) ^ 2 / ‖x - y‖ ^ (3 + 2 * s) := rfl

/-- Three-dimensional Sobolev seminorm square `|u|_{H^t(K)}^2` for `t ≥ 0` on `K ⊆ ℝ^3`, defined
with `r₀ = ⌊t⌋₊` and `σ = t - r₀` as `∫ x in K, ‖iteratedFDeriv ℝ r₀ u x‖ ^ 2` when `σ = 0` and
`∫ x in K, ∫ y in K, ‖iteratedFDeriv ℝ r₀ u x - iteratedFDeriv ℝ r₀ u y‖ ^ 2 /
  ‖x - y‖ ^ (3 + 2 * σ)` otherwise. -/
@[expose] def sobolevSeminormSq (t : ℝ) (K : Set (EuclideanSpace ℝ (Fin 3)))
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  let r₀ := Nat.floor t
  let σ := t - (r₀ : ℝ)
  if σ = 0 then
    ∫ x in K, ‖iteratedFDeriv ℝ r₀ u x‖ ^ 2
  else
    ∫ x in K, ∫ y in K,
      ‖iteratedFDeriv ℝ r₀ u x - iteratedFDeriv ℝ r₀ u y‖ ^ 2 / ‖x - y‖ ^ (3 + 2 * σ)

/-- Definitional unfolding of `sobolevSeminormSq`. -/
theorem sobolevSeminormSq_def (t : ℝ) (K : Set (EuclideanSpace ℝ (Fin 3)))
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) :
    sobolevSeminormSq t K u =
      let r₀ := Nat.floor t
      let σ := t - (r₀ : ℝ)
      if σ = 0 then
        ∫ x in K, ‖iteratedFDeriv ℝ r₀ u x‖ ^ 2
      else
        ∫ x in K, ∫ y in K,
          ‖iteratedFDeriv ℝ r₀ u x - iteratedFDeriv ℝ r₀ u y‖ ^ 2 /
            ‖x - y‖ ^ (3 + 2 * σ) := rfl

/-- Evaluation of `sobolevSeminormSq` at integer orders `r : ℕ`. -/
@[simp] theorem sobolevSeminormSq_of_nat (r : ℕ) (K : Set (EuclideanSpace ℝ (Fin 3)))
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) :
    sobolevSeminormSq (r : ℝ) K u = ∫ x in K, ‖iteratedFDeriv ℝ r u x‖ ^ 2 := by
  have hfl : Nat.floor (r : ℝ) = r := Nat.floor_natCast r
  simp only [sobolevSeminormSq]
  rw [hfl]
  simp only [sub_self, ↓reduceIte]

/-- For `s ∈ (0, 1)`, `sobolevSeminormSq s K u` coincides with `sobolevSlobodeckijSq s K u`. -/
theorem sobolevSeminormSq_eq_sobolevSlobodeckijSq_of_lt_one {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (K : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → ℝ) :
    sobolevSeminormSq s K u = sobolevSlobodeckijSq s K u := by
  have hfl : Nat.floor s = 0 := Nat.floor_eq_zero.mpr hs1
  simp only [sobolevSeminormSq, sobolevSlobodeckijSq, hfl, Nat.cast_zero, sub_zero,
    hs0.ne', ↓reduceIte]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_))
  have hnorm : ‖iteratedFDeriv ℝ 0 u x - iteratedFDeriv ℝ 0 u y‖ = |u x - u y| := by
    refine le_antisymm ?_ ?_
    · rw [ContinuousMultilinearMap.opNorm_le_iff (abs_nonneg _)]
      intro v
      simp [Real.norm_eq_abs, Finset.prod_empty]
    · have h1 := ContinuousMultilinearMap.le_opNorm
        (iteratedFDeriv ℝ 0 u x - iteratedFDeriv ℝ 0 u y)
        (fun _ : Fin 0 ↦ (0 : EuclideanSpace ℝ (Fin 3)))
      simpa [Real.norm_eq_abs] using h1
  dsimp only
  rw [hfl, show (‖iteratedFDeriv ℝ 0 u x - iteratedFDeriv ℝ 0 u y‖ : ℝ) = |u x - u y| from hnorm,
    sq_abs]

namespace PolyhedralMesh

/-- Product integrability of the Gagliardo--Slobodeckij difference quotient on
`M.cell K ×ˢ M.cell K` for `w ∈ C¹(ℝ^3)` and `σ ∈ (0, 1)`. -/
theorem integrable_slobodeckij_prod
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (M : PolyhedralMesh 3 Ω) (K : M.Cell)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {w : EuclideanSpace ℝ (Fin 3) → ℝ} (hw : ContDiff ℝ 1 w) :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        (w p.1 - w p.2) ^ 2 / ‖p.1 - p.2‖ ^ (3 + 2 * σ))
      ((volume.restrict (M.cell K)).prod (volume.restrict (M.cell K))) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let hK := M.cellDiam K
  have hhK : 0 < hK := M.cellDiam_pos K
  obtain ⟨L₀, hL₀⟩ := (M.isCompact_closure_cell K).exists_bound_of_continuousOn
    (hw.continuous_fderiv one_ne_zero).norm.continuousOn
  let L := max L₀ 0
  have hL_nn : 0 ≤ L := le_max_right _ _
  have hlip : ∀ x ∈ M.cell K, ∀ y ∈ M.cell K, |w x - w y| ≤ L * ‖x - y‖ := by
    intro x hx y hy
    have hL_bound : ∀ z ∈ M.cell K, ‖fderiv ℝ w z‖ ≤ L := fun z hz ↦ by
      have h : ‖‖fderiv ℝ w z‖‖ ≤ L := (hL₀ z (subset_closure hz)).trans (le_max_left L₀ 0)
      simpa only [norm_norm] using h
    have h1 := (M.convex_cell K).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hw.differentiable one_ne_zero z) hL_bound hy hx
    simpa only [Real.norm_eq_abs] using h1
  let s : ℝ := -(1 + 2 * σ)
  have hs_gt : -(Module.finrank ℝ E : ℝ) < s := by
    rw [finrank_euclideanSpace_fin]; dsimp [s]; norm_num; linarith
  let R₀ : ℝ := 2 * hK + 1
  have hR₀ : 0 < R₀ := by dsimp [R₀]; linarith
  let C_dom : ℝ := L ^ 2 * ((Module.finrank ℝ E : ℝ) *
    volume.real (Metric.ball (0 : E) 1) * (R₀ ^ ((Module.finrank ℝ E : ℝ) + s) /
      ((Module.finrank ℝ E : ℝ) + s)))
  have hw_meas : Measurable w := hw.continuous.measurable
  have hdom_prod : Integrable (fun p : E × E ↦ L ^ 2 * ‖p.1 - p.2‖ ^ s)
      ((volume.restrict (M.cell K)).prod (volume.restrict (M.cell K))) := by
    rw [MeasureTheory.integrable_prod_iff
      (by fun_prop : Measurable fun p : E × E ↦ L ^ 2 * ‖p.1 - p.2‖ ^ s).aestronglyMeasurable]
    have hK_fin : volume (M.cell K) < ⊤ :=
      (measure_mono subset_closure).trans_lt (M.isCompact_closure_cell K).measure_lt_top
    have _ : IsFiniteMeasure (volume.restrict (M.cell K)) := ⟨by simpa using hK_fin⟩
    have hx_int : ∀ x ∈ M.cell K,
        IntegrableOn (fun y : E ↦ L ^ 2 * ‖x - y‖ ^ s) (M.cell K) := by
      intro x hx
      have hsub : M.cell K ⊆ Metric.ball x R₀ := fun y hy ↦ by
        rw [Metric.mem_ball, dist_eq_norm]
        have hd := M.dist_le_cellDiam_of_mem_closure (subset_closure hy) (subset_closure hx)
        rw [dist_eq_norm] at hd
        have hhd : ‖y - x‖ ≤ hK := hd
        dsimp [R₀]; linarith
      exact ((TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) hs_gt x (R := R₀)).mono_set
        hsub).const_mul (L ^ 2)
    refine ⟨(ae_restrict_mem (M.measurableSet_cell K)).mono hx_int, ?_⟩
    refine Measure.integrableOn_of_bounded hK_fin.ne (M := C_dom) ?_ ?_
    · exact ((MeasureTheory.StronglyMeasurable.integral_prod_right'
        (by fun_prop : Measurable fun p : E × E ↦
          ‖L ^ 2 * ‖p.1 - p.2‖ ^ s‖).stronglyMeasurable)).aestronglyMeasurable
    · refine (ae_restrict_mem (M.measurableSet_cell K)).mono fun x hx ↦ ?_
      have hsub : M.cell K ⊆ Metric.ball x R₀ := fun y hy ↦ by
        rw [Metric.mem_ball, dist_eq_norm]
        have hd := M.dist_le_cellDiam_of_mem_closure (subset_closure hy) (subset_closure hx)
        rw [dist_eq_norm] at hd
        have hhd : ‖y - x‖ ≤ hK := hd
        dsimp [R₀]; linarith
      have hnn : ∀ y : E, ‖L ^ 2 * ‖x - y‖ ^ s‖ = L ^ 2 * ‖x - y‖ ^ s := fun y ↦
        Real.norm_of_nonneg (mul_nonneg (sq_nonneg L) (Real.rpow_nonneg (norm_nonneg _) _))
      simp_rw [hnn]
      rw [Real.norm_of_nonneg (setIntegral_nonneg (M.measurableSet_cell K) fun _ _ ↦
        mul_nonneg (sq_nonneg L) (Real.rpow_nonneg (norm_nonneg _) _))]
      calc ∫ y in M.cell K, L ^ 2 * ‖x - y‖ ^ s
          ≤ ∫ y in Metric.ball x R₀, L ^ 2 * ‖x - y‖ ^ s :=
            setIntegral_mono_set
              ((TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) hs_gt x
                (R := R₀)).const_mul _)
              (Filter.Eventually.of_forall fun _ ↦
                mul_nonneg (sq_nonneg L) (Real.rpow_nonneg (norm_nonneg _) _))
              hsub.eventuallySubset
        _ = C_dom := by
            rw [integral_const_mul,
              TauCeti.integral_norm_sub_rpow_ball (mu := volume) hs_gt hR₀.le x]
  refine hdom_prod.mono'
    (by fun_prop : Measurable fun p : E × E ↦
      (w p.1 - w p.2) ^ 2 / ‖p.1 - p.2‖ ^ (3 + 2 * σ)).aestronglyMeasurable ?_
  rw [Measure.prod_restrict]
  refine (ae_restrict_mem ((M.measurableSet_cell K).prod (M.measurableSet_cell K))).mono
    fun p hp ↦ ?_
  have hnonneg : 0 ≤ (w p.1 - w p.2) ^ 2 / ‖p.1 - p.2‖ ^ (3 + 2 * σ) :=
    div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  rw [Real.norm_of_nonneg hnonneg]
  by_cases heq : p.1 = p.2
  · simp [heq, Real.zero_rpow (show s ≠ 0 by dsimp [s]; linarith)]
  · have hpos : 0 < ‖p.1 - p.2‖ := norm_sub_pos_iff.mpr heq
    have hnum : (w p.1 - w p.2) ^ 2 ≤ L ^ 2 * ‖p.1 - p.2‖ ^ 2 := by
      have h1 := hlip p.1 hp.1 p.2 hp.2
      calc (w p.1 - w p.2) ^ 2 = |w p.1 - w p.2| ^ 2 := (sq_abs _).symm
        _ ≤ (L * ‖p.1 - p.2‖) ^ 2 := by gcongr
        _ = L ^ 2 * ‖p.1 - p.2‖ ^ 2 := by ring
    calc (w p.1 - w p.2) ^ 2 / ‖p.1 - p.2‖ ^ (3 + 2 * σ)
        ≤ (L ^ 2 * ‖p.1 - p.2‖ ^ 2) / ‖p.1 - p.2‖ ^ (3 + 2 * σ) :=
          div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hpos.le _)
      _ = L ^ 2 * (‖p.1 - p.2‖ ^ (2 : ℝ) / ‖p.1 - p.2‖ ^ (3 + 2 * σ)) := by
          rw [← Real.rpow_natCast ‖p.1 - p.2‖ 2]; norm_num; ring
      _ = L ^ 2 * ‖p.1 - p.2‖ ^ s := by
          rw [← Real.rpow_sub hpos]; congr 2; dsimp [s]; ring

/-- Product integrability of the `r₀`-th iterated derivative difference quotient on
`M.cell K ×ˢ M.cell K` for `u ∈ C^{r₀ + 1}(ℝ^3)` and `σ ∈ (0, 1)`. -/
theorem integrable_seminorm_prod
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (M : PolyhedralMesh 3 Ω) (K : M.Cell)
    (r₀ : ℕ) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiff ℝ (r₀ + 1) u) :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        ‖iteratedFDeriv ℝ r₀ u p.1 - iteratedFDeriv ℝ r₀ u p.2‖ ^ 2 /
          ‖p.1 - p.2‖ ^ (3 + 2 * σ))
      ((volume.restrict (M.cell K)).prod (volume.restrict (M.cell K))) := by
  classical
  let E := EuclideanSpace ℝ (Fin 3)
  let b := (stdOrthonormalBasis ℝ E).reindex (finCongr finrank_euclideanSpace_fin)
  let w : (Fin r₀ → Fin 3) → E → ℝ := fun α x ↦
    iteratedFDeriv ℝ r₀ u x (fun m : Fin r₀ ↦ b (α m))
  have hw_c1 : ∀ α : Fin r₀ → Fin 3, ContDiff ℝ 1 (w α) := by
    intro α
    have hu1 : ContDiff ℝ ((1 : ℕ) + r₀) u := by
      have hcast : ((1 : ℕ) + r₀ : WithTop ℕ∞) = (r₀ + 1 : ℕ) := by
        norm_cast; omega
      rw [hcast]; exact hu
    have h_it := hu1.iteratedFDeriv_right (m := 1) (i := r₀) le_rfl
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r₀ ↦ E) ℝ
      (fun m : Fin r₀ ↦ b (α m))).contDiff.comp h_it
  have hpt : ∀ p : E × E,
      ‖‖iteratedFDeriv ℝ r₀ u p.1 - iteratedFDeriv ℝ r₀ u p.2‖ ^ 2 / ‖p.1 - p.2‖ ^ (3 + 2 * σ)‖ ≤
        ∑ α : Fin r₀ → Fin 3, (w α p.1 - w α p.2) ^ 2 / ‖p.1 - p.2‖ ^ (3 + 2 * σ) := by
    intro p
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)),
      ← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
    let L := iteratedFDeriv ℝ r₀ u p.1 - iteratedFDeriv ℝ r₀ u p.2
    have hL_norm : ‖L‖ ≤ Real.sqrt (∑ α : Fin r₀ → Fin 3, (L (fun m ↦ b (α m))) ^ 2) := by
      rw [ContinuousMultilinearMap.opNorm_le_iff (Real.sqrt_nonneg _)]
      intro v
      have hLv : L v =
          ∑ α : Fin r₀ → Fin 3, (∏ m : Fin r₀, ⟪b (α m), v m⟫) * L (fun m ↦ b (α m)) := by
        have hv : v = fun m : Fin r₀ ↦ ∑ i : Fin 3, ⟪b i, v m⟫ • b i := by
          funext m
          have hrepr := (b.sum_repr (v m)).symm
          simpa only [b.repr_apply_apply] using hrepr
        conv_lhs => rw [hv]
        rw [ContinuousMultilinearMap.map_sum_finset]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
      rw [hLv, Real.norm_eq_abs]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r₀ → Fin 3))
        (fun α ↦ ∏ m : Fin r₀, ⟪b (α m), v m⟫) (fun α ↦ L (fun m ↦ b (α m)))
      have hprod_sum : (∑ α : Fin r₀ → Fin 3, (∏ m : Fin r₀, ⟪b (α m), v m⟫) ^ 2) =
          ∏ m : Fin r₀, ‖v m‖ ^ 2 := by
        have h1 : (fun α : Fin r₀ → Fin 3 ↦ (∏ m : Fin r₀, ⟪b (α m), v m⟫) ^ 2) =
            fun α ↦ ∏ m : Fin r₀, ⟪b (α m), v m⟫ ^ 2 :=
          funext fun α ↦ (Finset.prod_pow Finset.univ 2 (fun m ↦ ⟪b (α m), v m⟫)).symm
        rw [h1, ← Fintype.prod_sum (fun m i ↦ ⟪b i, v m⟫ ^ 2)]
        refine Finset.prod_congr rfl fun m _ ↦ ?_
        have hn := b.repr.norm_map (v m)
        rw [EuclideanSpace.norm_eq] at hn
        have hn2 := congrArg (fun t ↦ t ^ 2) hn
        dsimp only at hn2
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hn2
        simpa [b.repr_apply_apply, Real.norm_eq_abs, sq_abs] using hn2
      rw [hprod_sum, Finset.prod_pow Finset.univ 2 (fun m ↦ ‖v m‖)] at hcs
      have habs_sq : |∑ α : Fin r₀ → Fin 3,
          (∏ m : Fin r₀, ⟪b (α m), v m⟫) * L (fun m ↦ b (α m))| ^ 2 ≤
          (Real.sqrt (∑ α : Fin r₀ → Fin 3, (L (fun m ↦ b (α m))) ^ 2) *
            ∏ m : Fin r₀, ‖v m‖) ^ 2 := by
        rw [sq_abs, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_comm]
        exact hcs
      nlinarith [abs_nonneg (∑ α : Fin r₀ → Fin 3,
          (∏ m : Fin r₀, ⟪b (α m), v m⟫) * L (fun m ↦ b (α m))),
        mul_nonneg (Real.sqrt_nonneg (∑ α : Fin r₀ → Fin 3, (L (fun m ↦ b (α m))) ^ 2))
          (Finset.prod_nonneg (s := Finset.univ) fun m _ ↦ norm_nonneg (v m))]
    calc ‖L‖ ^ 2
        ≤ (Real.sqrt (∑ α : Fin r₀ → Fin 3, (L (fun m ↦ b (α m))) ^ 2)) ^ 2 := by gcongr
      _ = ∑ α : Fin r₀ → Fin 3, (L (fun m ↦ b (α m))) ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = ∑ α : Fin r₀ → Fin 3, (w α p.1 - w α p.2) ^ 2 := rfl
  have hcont_it : Continuous (iteratedFDeriv ℝ r₀ u) :=
    hu.continuous_iteratedFDeriv (by norm_cast; omega)
  have hmeas_q : Measurable fun p : E × E ↦
      ‖iteratedFDeriv ℝ r₀ u p.1 - iteratedFDeriv ℝ r₀ u p.2‖ ^ 2 /
        ‖p.1 - p.2‖ ^ (3 + 2 * σ) :=
    (((hcont_it.comp continuous_fst).sub (hcont_it.comp continuous_snd)).norm.pow 2).measurable.div
      ((continuous_fst.sub continuous_snd).norm.measurable.pow_const _)
  refine (MeasureTheory.integrable_finsetSum _ fun α _ ↦
    M.integrable_slobodeckij_prod K hσ0 hσ1 (hw_c1 α)).mono' hmeas_q.aestronglyMeasurable
    (Filter.Eventually.of_forall hpt)

/-- Directional derivative seminorm monotonicity: for a unit vector `v`,
`sobolevSeminormSq (r₀ + σ) (M.cell K) (fun z ↦ fderiv ℝ u z v) ≤
  sobolevSeminormSq (r₀ + 1 + σ) (M.cell K) u`. -/
theorem sobolevSeminormSq_fderiv_apply_le
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (M : PolyhedralMesh 3 Ω) (K : M.Cell)
    (r₀ : ℕ) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiff ℝ (r₀ + 2) u)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) :
    sobolevSeminormSq ((r₀ : ℝ) + σ) (M.cell K) (fun z ↦ fderiv ℝ u z v) ≤
      sobolevSeminormSq (((r₀ + 1 : ℕ) : ℝ) + σ) (M.cell K) u := by
  have hfl0 : Nat.floor ((r₀ : ℝ) + σ) = r₀ :=
    Nat.floor_eq_iff (by positivity) |>.mpr ⟨by linarith, by linarith⟩
  have hfl1 : Nat.floor (((r₀ + 1 : ℕ) : ℝ) + σ) = r₀ + 1 :=
    Nat.floor_eq_iff (by positivity) |>.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  simp only [sobolevSeminormSq, hfl0, hfl1, add_sub_cancel_left, hσ0.ne', ↓reduceIte]
  have hmin : minSmoothness ℝ (r₀ + 1) ≤ (r₀ + 1 : ℕ) := by
    simp [minSmoothness_of_isRCLikeNormedField]
  have hu_r0 : ContDiff ℝ (r₀ + 1) u := hu.of_le (by norm_cast; omega)
  have hu_v : ContDiff ℝ (r₀ + 1) (fun z ↦ fderiv ℝ u z v) :=
    (hu.fderiv_right (n := r₀ + 2) (m := r₀ + 1) (le_of_eq (by ring))).clm_apply contDiff_const
  have hint0 := M.integrable_seminorm_prod K r₀ hσ0 hσ1 hu_v
  have hu' : ContDiff ℝ (↑(r₀ + 1) + 1) u := by
    have hcast : (↑(r₀ + 1) + 1 : WithTop ℕ∞) = (r₀ + 2 : ℕ) := by norm_cast
    rw [hcast]; exact hu
  have hint1 := M.integrable_seminorm_prod K (r₀ + 1) hσ0 hσ1 hu'
  have heq0 : ∫ x in M.cell K, ∫ y in M.cell K,
      ‖iteratedFDeriv ℝ ⌊(r₀ : ℝ) + σ⌋₊ (fun z ↦ fderiv ℝ u z v) x -
        iteratedFDeriv ℝ ⌊(r₀ : ℝ) + σ⌋₊ (fun z ↦ fderiv ℝ u z v) y‖ ^ 2 /
        ‖x - y‖ ^ (3 + 2 * σ) =
      ∫ p, ‖iteratedFDeriv ℝ r₀ (fun z ↦ fderiv ℝ u z v) p.1 -
        iteratedFDeriv ℝ r₀ (fun z ↦ fderiv ℝ u z v) p.2‖ ^ 2 /
        ‖p.1 - p.2‖ ^ (3 + 2 * σ)
        ∂(volume.restrict (M.cell K)).prod (volume.restrict (M.cell K)) := by
    rw [hfl0, MeasureTheory.integral_prod _ hint0]
  have heq1 : ∫ x in M.cell K, ∫ y in M.cell K,
      ‖iteratedFDeriv ℝ ⌊((r₀ + 1 : ℕ) : ℝ) + σ⌋₊ u x -
        iteratedFDeriv ℝ ⌊((r₀ + 1 : ℕ) : ℝ) + σ⌋₊ u y‖ ^ 2 /
        ‖x - y‖ ^ (3 + 2 * σ) =
      ∫ p, ‖iteratedFDeriv ℝ (r₀ + 1) u p.1 - iteratedFDeriv ℝ (r₀ + 1) u p.2‖ ^ 2 /
        ‖p.1 - p.2‖ ^ (3 + 2 * σ)
        ∂(volume.restrict (M.cell K)).prod (volume.restrict (M.cell K)) := by
    rw [hfl1, MeasureTheory.integral_prod _ hint1]
  rw [heq0, heq1]
  refine integral_mono_ae hint0 hint1 (Filter.Eventually.of_forall fun p ↦ ?_)
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [ContinuousMultilinearMap.opNorm_le_iff (norm_nonneg _)]
  intro w
  rw [sub_apply, hu_r0.iteratedFDeriv_fderiv_apply hmin v p.1,
    hu_r0.iteratedFDeriv_fderiv_apply hmin v p.2]
  have h1 := ContinuousMultilinearMap.le_opNorm
    (iteratedFDeriv ℝ (r₀ + 1) u p.1 - iteratedFDeriv ℝ (r₀ + 1) u p.2) (Fin.cons v w)
  simp only [sub_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, hv, one_mul] at h1
  exact h1

/-- Quadratic area bound `(μHE[2]).real (M.face e ∩ Metric.closedBall z₀ R) ≤ 4 ω₂ R^2` for any
face `e` of a three-dimensional polyhedral mesh. -/
theorem hausdorffMeasure_face_inter_closedBall_le
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (M : PolyhedralMesh 3 Ω)
    (e : M.Face) (z₀ : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 ≤ R) :
    (μHE[2]).real (M.face e ∩ Metric.closedBall z₀ R) ≤
      (4 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) * R ^ 2 := by
  rcases (M.face e ∩ Metric.closedBall z₀ R).eq_empty_or_nonempty with hemp | ⟨w₀, hw₀⟩
  · simp only [hemp, measureReal_empty]; positivity
  · let E := EuclideanSpace ℝ (Fin 3)
    let ν := M.faceNormal e
    let c := M.faceOffset e
    have hν_norm : ‖ν‖ = 1 := M.faceNormal_norm e
    have hν0 : ν ≠ 0 := norm_ne_zero_iff.mp (by rw [hν_norm]; exact one_ne_zero)
    have hw₀_hp : ⟪w₀, ν⟫ = c := M.face_subset_hyperplane e hw₀.1
    let W := (ℝ ∙ ν)ᗮ
    have hW_fin : Module.finrank ℝ W = 2 := by
      have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ν)
      have h1 : Module.finrank ℝ (ℝ ∙ ν) = 1 := finrank_span_singleton hν0
      have h3 : Module.finrank ℝ E = 3 := finrank_euclideanSpace_fin
      change Module.finrank ℝ (ℝ ∙ ν) + Module.finrank ℝ W = Module.finrank ℝ E at h
      omega
    have hy₀_mem : w₀ - c • ν ∈ W := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm, hw₀_hp]; ring
    let y₀ : W := ⟨w₀ - c • ν, hy₀_mem⟩
    have hy₀_eq : c • ν + (y₀ : E) = w₀ := by simp [y₀]
    let ι : W → E := fun y ↦ c • ν + (y : E)
    have hw2 := Metric.mem_closedBall.mp hw₀.2
    have hsub : M.face e ∩ Metric.closedBall z₀ R ⊆
        {x | ⟪x, ν⟫ = c} ∩ Metric.closedBall w₀ (2 * R) := fun x hx ↦
      ⟨M.face_subset_hyperplane e hx.1, by
        have hx2 := Metric.mem_closedBall.mp hx.2
        rw [Metric.mem_closedBall]
        calc dist x w₀ ≤ dist x z₀ + dist w₀ z₀ := dist_triangle_right x w₀ z₀
          _ ≤ R + R := add_le_add hx2 hw2
          _ = 2 * R := by ring⟩
    have hpre : ι ⁻¹' Metric.closedBall w₀ (2 * R) = Metric.closedBall y₀ (2 * R) := by
      ext y; simp only [Set.mem_preimage, Metric.mem_closedBall, ← hy₀_eq]
      rw [(TauCeti.isometry_smul_add_coe (ν := ν) c).dist_eq y y₀]
    have hmeas_eq : μHE[2] ({x | ⟪x, ν⟫ = c} ∩ Metric.closedBall w₀ (2 * R)) =
        volume (Metric.closedBall y₀ (2 * R)) := by
      have hfin3 : Module.finrank ℝ E - 1 = 2 := by rw [finrank_euclideanSpace_fin]
      rw [inter_comm, ← Measure.restrict_apply measurableSet_closedBall, ← hfin3,
        TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hν_norm c,
        Measure.map_apply (TauCeti.isometry_smul_add_coe c).continuous.measurable
          measurableSet_closedBall, hpre]
    have hvol_W : volume.real (Metric.closedBall y₀ (2 * R)) =
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) * (2 * R) ^ 2 := by
      rw [Measure.real_def, Measure.addHaar_closedBall volume y₀ (by positivity), hW_fin,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_comm]
      congr 1
      let bW := (stdOrthonormalBasis ℝ W).reindex (finCongr hW_fin)
      have hmp := bW.repr.measurePreserving
      rw [Measure.real_def, ← hmp.measure_preimage measurableSet_ball.nullMeasurableSet]
      have hpre_b : bW.repr ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 =
          Metric.ball (0 : W) 1 := by
        ext y; simp [Metric.mem_ball, dist_zero_right]
      rw [hpre_b]
    calc (μHE[2]).real (M.face e ∩ Metric.closedBall z₀ R)
        ≤ (μHE[2]).real ({x | ⟪x, ν⟫ = c} ∩ Metric.closedBall w₀ (2 * R)) :=
          measureReal_mono hsub (by rw [hmeas_eq]; exact measure_closedBall_lt_top.ne)
      _ = volume.real (Metric.closedBall y₀ (2 * R)) := by
          rw [Measure.real_def, Measure.real_def, hmeas_eq]
      _ = (4 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) * R ^ 2 := by
          rw [hvol_W]; ring

/-- Fractional $H^\sigma(K)$ ($\sigma \in (0, 1)$) $L^2(K)$ error bound for the constant
ball-averaged Taylor polynomial `ballAvgTaylorPoly 0`. -/
theorem ballAvgTaylorPoly_zero_l2_le
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (M : PolyhedralMesh 3 Ω)
    {ρ : ℝ} (hρ : 0 < ρ) (K : M.Cell) (xK : EuclideanSpace ℝ (Fin 3))
    (hball : Metric.ball xK (ρ * M.cellDiam K) ⊆ M.cell K)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiff ℝ 1 u) :
    ∫ x in M.cell K, (u x - ballAvgTaylorPoly 0 xK (ρ * M.cellDiam K) u x) ^ 2 ≤
      (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))⁻¹ * ρ⁻¹ ^ 3 *
        M.cellDiam K ^ (2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u := by
  let E := EuclideanSpace ℝ (Fin 3)
  let hK := M.cellDiam K
  have hhK : 0 < hK := M.cellDiam_pos K
  let rB := ρ * hK
  have hrB : 0 < rB := mul_pos hρ hhK
  let B := Metric.ball xK rB
  have hB_pos : 0 < volume.real B :=
    ENNReal.toReal_pos (measure_ball_pos volume xK hrB).ne' measure_ball_lt_top.ne
  have hfin_B : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hB_real : (volume.restrict B).real Set.univ = volume.real B := by
    rw [Measure.real_def, Measure.restrict_apply_univ]; rfl
  have hint_slob := M.integrable_slobodeckij_prod K hσ0 hσ1 hu
  have hpt_ae : ∀ᵐ x ∂(volume.restrict (M.cell K)),
      (u x - ballAvgTaylorPoly 0 xK rB u x) ^ 2 ≤
        (volume.real B)⁻¹ * hK ^ (3 + 2 * σ) *
          ∫ y in M.cell K, (u x - u y) ^ 2 / ‖x - y‖ ^ (3 + 2 * σ) := by
    filter_upwards [ae_restrict_mem (M.measurableSet_cell K), hint_slob.prod_left_ae] with
      x hx hint_y
    have hdiff_eq : u x - ballAvgTaylorPoly 0 xK rB u x =
        (volume.real B)⁻¹ * ∫ y in B, (u x - u y) := by
      have h1 := sub_ballAvgTaylorPoly_eq_integral (k := 0) (xK := xK) hrB
        (hu.of_le (by norm_num)) x
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, pow_zero] at h1
      have hftc : ∀ y : E, ∫ τ in (0 : ℝ)..1, fderiv ℝ u (y + τ • (x - y)) (x - y) = u x - u y := by
        intro y
        have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ ↦ u (y + s • (x - y)))
              (fderiv ℝ u (y + τ • (x - y)) (x - y)) τ := fun τ _ ↦ by
          have hd1 :=
            ((hu.differentiable one_ne_zero (y + τ • (x - y))).hasFDerivAt).comp_hasDerivAt
              τ (((hasDerivAt_id τ).smul_const (x - y)).const_add y)
          convert hd1 using 1
          · rfl
          · simp only [one_smul]
        have hcont : Continuous fun τ : ℝ ↦ fderiv ℝ u (y + τ • (x - y)) (x - y) :=
          ((hu.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (Continuous.intervalIntegrable hcont 0 1)]
        simp only [one_smul, add_sub_cancel, zero_smul, add_zero]
      have h1' : u x - ballAvgTaylorPoly 0 xK rB u x =
          (volume.real B)⁻¹ *
            ∫ y in B, ∫ τ in (0 : ℝ)..1, fderiv ℝ u (y + τ • (x - y)) (x - y) := by
        refine h1.trans (congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)))
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        exact iteratedFDeriv_one_apply _
      simp_rw [hftc] at h1'
      exact h1'
    rw [hdiff_eq, mul_pow]
    have hB_int1 : Integrable (fun y : E ↦ u x - u y) (volume.restrict B) :=
      integrableOn_ball_of_continuous xK rB (continuous_const.sub hu.continuous)
    have hB_int2 : Integrable (fun y : E ↦ (u x - u y) ^ 2) (volume.restrict B) :=
      integrableOn_ball_of_continuous xK rB ((continuous_const.sub hu.continuous).pow 2)
    have hcs := sq_integral_le_measureReal_mul_integral_sq hB_int1 hB_int2
    rw [hB_real] at hcs
    have hpt_ball : ∀ y ∈ B,
        (u x - u y) ^ 2 ≤ hK ^ (3 + 2 * σ) * ((u x - u y) ^ 2 / ‖x - y‖ ^ (3 + 2 * σ)) := by
      intro y hy
      by_cases hxy : x = y
      · simp [hxy]
      · have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
        have hle : ‖x - y‖ ≤ hK := by
          simpa [dist_eq_norm] using
            M.dist_le_cellDiam_of_mem_closure (subset_closure hx) (subset_closure (hball hy))
        have hrpow : ‖x - y‖ ^ (3 + 2 * σ) ≤ hK ^ (3 + 2 * σ) :=
          Real.rpow_le_rpow hpos.le hle (by linarith)
        calc (u x - u y) ^ 2
            = ‖x - y‖ ^ (3 + 2 * σ) * ((u x - u y) ^ 2 / ‖x - y‖ ^ (3 + 2 * σ)) := by
              rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hpos _).ne']
          _ ≤ hK ^ (3 + 2 * σ) * ((u x - u y) ^ 2 / ‖x - y‖ ^ (3 + 2 * σ)) :=
              mul_le_mul_of_nonneg_right hrpow
                (div_nonneg (sq_nonneg _) (Real.rpow_nonneg hpos.le _))
    have hint_y_on : IntegrableOn (fun y : E ↦ (u x - u y) ^ 2 / ‖x - y‖ ^ (3 + 2 * σ))
        (M.cell K) := by
      refine (hint_y : Integrable (fun y : E ↦ (u y - u x) ^ 2 / ‖y - x‖ ^ (3 + 2 * σ))
        (volume.restrict (M.cell K))).congr (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [sub_sq (u y), sub_sq (u x), norm_sub_rev]; ring
    have hball_le : ∫ y in B, (u x - u y) ^ 2 ≤
        hK ^ (3 + 2 * σ) * ∫ y in M.cell K, (u x - u y) ^ 2 / ‖x - y‖ ^ (3 + 2 * σ) := by
      rw [← integral_const_mul]
      calc ∫ y in B, (u x - u y) ^ 2
          ≤ ∫ y in B, hK ^ (3 + 2 * σ) * ((u x - u y) ^ 2 / ‖x - y‖ ^ (3 + 2 * σ)) :=
            setIntegral_mono_on hB_int2 ((hint_y_on.mono_set hball).const_mul _)
              measurableSet_ball hpt_ball
        _ ≤ ∫ y in M.cell K, hK ^ (3 + 2 * σ) * ((u x - u y) ^ 2 / ‖x - y‖ ^ (3 + 2 * σ)) :=
            setIntegral_mono_set (hint_y_on.const_mul _)
              (Filter.Eventually.of_forall fun _ ↦
                mul_nonneg (Real.rpow_nonneg hhK.le _)
                  (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)))
              hball.eventuallySubset
    have hmul := mul_le_mul_of_nonneg_left
      (hcs.trans (mul_le_mul_of_nonneg_left hball_le ENNReal.toReal_nonneg))
      (sq_nonneg ((volume.real B)⁻¹))
    have hcancel : ((volume.real B)⁻¹) ^ 2 * (volume.real B * (hK ^ (3 + 2 * σ) *
        ∫ y in M.cell K, (u x - u y) ^ 2 / ‖x - y‖ ^ (3 + 2 * σ))) =
        (volume.real B)⁻¹ * hK ^ (3 + 2 * σ) *
          ∫ y in M.cell K, (u x - u y) ^ 2 / ‖x - y‖ ^ (3 + 2 * σ) := by
      field_simp [hB_pos.ne']
    linarith
  have hcont_P : Continuous (ballAvgTaylorPoly 0 xK rB u) :=
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (ballAvgTaylorPoly_mem_polyFunSubmodule 0 xK rB (hu.of_le (by norm_num)))).1.continuous
  have hint_lhs : Integrable (fun x : E ↦ (u x - ballAvgTaylorPoly 0 xK rB u x) ^ 2)
      (volume.restrict (M.cell K)) :=
    M.integrableOn_cell_of_continuous K ((hu.continuous.sub hcont_P).pow 2)
  have hB_eq : volume.real B = volume.real (Metric.ball (0 : E) 1) * rB ^ 3 := by
    dsimp only [B]
    rw [Measure.real, Measure.addHaar_ball volume xK hrB.le, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hrB.le 3), Measure.real, mul_comm]
  have hω_pos : 0 < volume.real (Metric.ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hcoeff : (volume.real B)⁻¹ * hK ^ (3 + 2 * σ) =
      (volume.real (Metric.ball (0 : E) 1))⁻¹ * ρ⁻¹ ^ 3 * hK ^ (2 * σ) := by
    rw [hB_eq]; dsimp [rB]
    have h3 : (ρ * hK) ^ 3 = ρ ^ 3 * hK ^ (3 : ℝ) := by
      rw [mul_pow]; congr 1; exact (Real.rpow_natCast hK 3).symm
    rw [h3, Real.rpow_add hhK]
    field_simp [hω_pos.ne', hρ.ne', (Real.rpow_pos_of_pos hhK 3).ne']
  have hswap_int : Integrable (fun x : E ↦
      (volume.real B)⁻¹ * hK ^ (3 + 2 * σ) *
        ∫ y in M.cell K, (u x - u y) ^ 2 / ‖x - y‖ ^ (3 + 2 * σ))
      (volume.restrict (M.cell K)) := by
    have hsw := hint_slob.swap
    have h_inner_eq : (fun x : E ↦
        (volume.real B)⁻¹ * hK ^ (3 + 2 * σ) *
          ∫ y in M.cell K, (u x - u y) ^ 2 / ‖x - y‖ ^ (3 + 2 * σ)) =
        fun x : E ↦ ((volume.real B)⁻¹ * hK ^ (3 + 2 * σ)) *
          ∫ y in M.cell K, (u y - u x) ^ 2 / ‖y - x‖ ^ (3 + 2 * σ) := by
      ext x; congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [sub_sq (u x), sub_sq (u y), norm_sub_rev]; ring
    rw [h_inner_eq]
    exact hsw.integral_prod_left.const_mul _
  calc ∫ x in M.cell K, (u x - ballAvgTaylorPoly 0 xK rB u x) ^ 2
      ≤ ∫ x in M.cell K, ((volume.real B)⁻¹ * hK ^ (3 + 2 * σ) *
          ∫ y in M.cell K, (u x - u y) ^ 2 / ‖x - y‖ ^ (3 + 2 * σ)) :=
        integral_mono_ae hint_lhs hswap_int hpt_ae
    _ = (volume.real B)⁻¹ * hK ^ (3 + 2 * σ) * sobolevSlobodeckijSq σ (M.cell K) u := by
        rw [integral_const_mul]; rfl
    _ = (volume.real (Metric.ball (0 : E) 1))⁻¹ * ρ⁻¹ ^ 3 * hK ^ (2 * σ) *
          sobolevSlobodeckijSq σ (M.cell K) u := by rw [hcoeff]

end PolyhedralMesh

end FractionalSeminorms

end NumericalAnalysis.PolyhedralFEM

end
