/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Diffusion.TubularProjection
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Multidimensional Canonical Wiener Measure, Path Gluing, and Clamped Gaussian Moments

Canonical $d$-dimensional Wiener measure `PaperLib.ProbabilityTheory.euclWienerMeasure`, Euclidean
path gluing invariance `PaperLib.ProbabilityTheory.map_euclGluePath_euclWienerMeasure`, stopped-path
Gaussian increment disintegration, and radially clamped Gaussian first, second, and fourth moment
identities on `EuclideanSpace ℝ (Fin d)`.

## Main definitions
* `PaperLib.ProbabilityTheory.euclWienerMeasure`, `PaperLib.ProbabilityTheory.euclGluePath`,
  `PaperLib.ProbabilityTheory.euclGaussianMeasure`.

## Main results
* `PaperLib.ProbabilityTheory.euclGluePath_apply`,
  `PaperLib.ProbabilityTheory.pathStop_euclGluePath`,
  `PaperLib.ProbabilityTheory.map_euclGluePath_euclWienerMeasure`.
* `PaperLib.ProbabilityTheory.map_sub_euclWienerMeasure`,
  `PaperLib.ProbabilityTheory.integral_euclWienerMeasure_pathStop_increment`.
* `PaperLib.ProbabilityTheory.integral_inner_clampIncrement_euclGaussian`,
  `PaperLib.ProbabilityTheory.integrable_and_integral_norm_sq_euclGaussian`,
  `PaperLib.ProbabilityTheory.integrable_and_integral_norm_pow_four_euclGaussian`,
  `PaperLib.ProbabilityTheory.abs_integral_cmlm_two_clampIncrement_sub_le`.
* `PaperLib.ProbabilityTheory.abs_taylor_two_sub_le`,
  `PaperLib.ProbabilityTheory.integral_stopped_inner_clampIncrement_eq_zero`,
  `PaperLib.ProbabilityTheory.integral_stopped_cmlm_two_clampIncrement_sub_ge`,
  `PaperLib.ProbabilityTheory.integral_wiener_increment_sq_four_le`.

## References
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), 3rd ed., Springer,
  doi:10.1007/978-3-030-61871-1.
* [D. W. Stroock and S. R. S. Varadhan, *Diffusion processes with boundary
  conditions*][stroockvaradhan1971] (1971), Comm. Pure Appl. Math. 24, 147–225.
* [Y. Saisho, *Stochastic differential equations for multi-dimensional domain with reflecting
  boundary*][saisho1987] (1987), Probab. Theory Related Fields 74 (3), 455–477.

## Tags
Wiener measure, Gaussian increments, path gluing, clamped increments, Laplacian
-/

public section
noncomputable section
open Filter MeasureTheory Metric Set
open _root_.ProbabilityTheory
open scoped ENNReal Gradient InnerProductSpace Laplacian NNReal Topology
namespace PaperLib.ProbabilityTheory

/-! ### 1. Multidimensional Wiener Measure and Euclidean Path Gluing -/
section EuclideanWienerAndGluing
variable {d : ℕ}

private lemma integrable_and_integral_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      (∫ ω, (∑ i ∈ s, f i ω) ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    obtain ⟨hint_s, hval_s⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfa := hf a (Finset.mem_insert_self a s')
    simp_rw [Finset.sum_insert ha]
    exact ⟨hfa.add hint_s, (integral_add hfa hint_s).trans (by rw [hval_s])⟩

private def euclOfCoords (w : Fin d → C(ℝ≥0, ℝ)) : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) :=
  ⟨fun t ↦ WithLp.toLp 2 (fun i ↦ w i t),
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (w i).continuous)⟩

private def coordsOfEucl (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (i : Fin d) : C(ℝ≥0, ℝ) :=
  ⟨fun t ↦ w t i, (EuclideanSpace.proj i).continuous.comp w.continuous⟩

private lemma measurable_euclOfCoords : Measurable (euclOfCoords (d := d)) :=
  (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦
    (PiLp.continuous_toLp 2 _).measurable.comp
      (Measurable.of_eval fun i ↦ (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i))

private lemma measurable_coordsOfEucl : Measurable (coordsOfEucl (d := d)) :=
  Measurable.of_eval fun i ↦ (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr
    fun t _ ↦ (EuclideanSpace.proj i).continuous.measurable.comp (ContinuousMap.measurable_eval t)

private lemma coordsOfEucl_euclOfCoords (w : Fin d → C(ℝ≥0, ℝ)) :
    coordsOfEucl (euclOfCoords w) = w := by
  ext i t; rfl

private lemma wienerPathLaw_zero_eq : wienerPathLaw 0 = canonicalWienerMeasure := by
  rw [wienerPathLaw_def]
  have hid : (fun ω : C(ℝ≥0, ℝ) ↦ ContinuousMap.const ℝ≥0 (0 : ℝ) + ω) = id := by ext ω t; simp
  rw [hid, Measure.map_id]

/-- Standard $d$-dimensional Wiener measure on `C(ℝ≥0, EuclideanSpace ℝ (Fin d))`. -/
@[expose] def euclWienerMeasure (d : ℕ) : Measure C(ℝ≥0, EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi (fun _ : Fin d ↦ wienerPathLaw 0)).map
    (fun w ↦ (⟨fun t ↦ WithLp.toLp 2 (fun i ↦ w i t),
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (w i).continuous)⟩ :
        C(ℝ≥0, EuclideanSpace ℝ (Fin d))))

private lemma euclWienerMeasure_eq_map_euclOfCoords (d : ℕ) :
    euclWienerMeasure d = (Measure.pi (fun _ : Fin d ↦ wienerPathLaw 0)).map euclOfCoords := rfl

/-- `euclWienerMeasure d` is a Borel probability measure on `C(ℝ≥0, ℝ^d)`. -/
instance instIsProbabilityMeasureEuclWienerMeasure (d : ℕ) :
    IsProbabilityMeasure (euclWienerMeasure d) := by
  rw [euclWienerMeasure_eq_map_euclOfCoords]
  exact ⟨by rw [Measure.map_apply measurable_euclOfCoords .univ, preimage_univ, measure_univ]⟩

/-- Sample paths under `euclWienerMeasure d` vanish at time `0` almost surely. -/
theorem ae_eval_zero_euclWienerMeasure (d : ℕ) :
    ∀ᵐ w ∂euclWienerMeasure d, w 0 = 0 := by
  have hm0 : MeasurableSet {w : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) | w 0 = 0} :=
    measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const
  rw [euclWienerMeasure_eq_map_euclOfCoords,
    ae_map_iff measurable_euclOfCoords.aemeasurable hm0]
  have hall : ∀ᵐ w ∂Measure.pi (fun _ : Fin d ↦ wienerPathLaw 0), ∀ i : Fin d, w i 0 = 0 := by
    rw [ae_all_iff]
    intro i
    have hmi : MeasurableSet {ω : C(ℝ≥0, ℝ) | ω 0 = 0} :=
      measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const
    have hmp : (Measure.pi (fun _ : Fin d ↦ wienerPathLaw 0)).map (fun f ↦ f i) =
        wienerPathLaw 0 :=
      (MeasureTheory.measurePreserving_eval (μ := fun _ : Fin d ↦ wienerPathLaw 0) i).map_eq
    have hae := isMarkovPathLawFamily_wienerPathLaw.ae_eval_zero_eq 0
    have hpr : Measurable (fun f : Fin d → C(ℝ≥0, ℝ) ↦ f i) := (continuous_apply i).measurable
    rw [← hmp, ae_map_iff hpr.aemeasurable hmi] at hae
    exact hae
  filter_upwards [hall] with w hw
  ext i; exact hw i

/-- Extracting coordinate trajectories pushes `euclWienerMeasure d` back to the $d$-fold product
of `wienerPathLaw 0`. -/
theorem map_coords_euclWienerMeasure (d : ℕ) :
    (euclWienerMeasure d).map
        (fun w (i : Fin d) ↦ (⟨fun t ↦ w t i,
          (EuclideanSpace.proj i).continuous.comp w.continuous⟩ : C(ℝ≥0, ℝ))) =
      Measure.pi (fun _ : Fin d ↦ wienerPathLaw 0) := by
  change (euclWienerMeasure d).map coordsOfEucl = _
  rw [euclWienerMeasure_eq_map_euclOfCoords,
    Measure.map_map measurable_coordsOfEucl measurable_euclOfCoords,
    show coordsOfEucl ∘ euclOfCoords = (id : (Fin d → C(ℝ≥0, ℝ)) → _) from
      funext coordsOfEucl_euclOfCoords,
    Measure.map_id]

/-- Euclidean path gluing at horizon `s`: follows `w₁` on `[0, s]` and appends
`r ↦ w₂ (r - s) - w₂ 0`. -/
@[expose] def euclGluePath {d : ℕ} (s : ℝ≥0)
    (w₁ w₂ : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) :=
  ⟨fun t ↦ w₁ (min t s) + (w₂ (t - s) - w₂ 0), by fun_prop⟩

/-- Pointwise evaluation of `euclGluePath`. -/
@[simp] theorem euclGluePath_apply {d : ℕ} (s : ℝ≥0)
    (w₁ w₂ : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (t : ℝ≥0) :
    euclGluePath s w₁ w₂ t = w₁ (min t s) + (w₂ (t - s) - w₂ 0) := rfl

/-- Stopping `euclGluePath s w₁ w₂` at horizon `s` recovers `pathStop s w₁`. -/
@[simp] theorem pathStop_euclGluePath {d : ℕ} (s : ℝ≥0)
    (w₁ w₂ : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    pathStop s (euclGluePath s w₁ w₂) = pathStop s w₁ := by
  ext t : 1
  simp only [pathStop_apply, euclGluePath_apply, min_assoc, min_self,
    tsub_eq_zero_of_le (min_le_right t s), sub_self, add_zero]

/-- Uncurried continuity of `(w₁, w₂) ↦ euclGluePath s w₁ w₂` on `C(ℝ≥0, ℝ^d) × C(ℝ≥0, ℝ^d)`. -/
theorem continuous_uncurry_euclGluePath {d : ℕ} (s : ℝ≥0) :
    Continuous (fun p : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ×
      C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ euclGluePath s p.1 p.2) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (by
    have h₁ : Continuous (fun q : (C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ×
        C(ℝ≥0, EuclideanSpace ℝ (Fin d))) × ℝ≥0 ↦ q.1.1 (min q.2 s)) :=
      continuous_eval.comp (continuous_fst.fst.prodMk (continuous_snd.min continuous_const))
    have h₂ : Continuous (fun q : (C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ×
        C(ℝ≥0, EuclideanSpace ℝ (Fin d))) × ℝ≥0 ↦ q.1.2 (q.2 - s)) :=
      continuous_eval.comp (continuous_fst.snd.prodMk (continuous_snd.sub continuous_const))
    have h₃ : Continuous (fun q : (C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ×
        C(ℝ≥0, EuclideanSpace ℝ (Fin d))) × ℝ≥0 ↦ q.1.2 0) :=
      continuous_eval.comp (continuous_fst.snd.prodMk continuous_const)
    exact h₁.add (h₂.sub h₃))

private lemma measurable_uncurry_euclGluePath (s : ℝ≥0) :
    Measurable (fun p : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ×
      C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ euclGluePath s p.1 p.2) :=
  (continuous_uncurry_euclGluePath s).measurable

/-- **Euclidean Wiener gluing invariance**: pushing `euclWienerMeasure d × euclWienerMeasure d`
forward along `(w₁, w₂) ↦ euclGluePath s w₁ w₂` recovers `euclWienerMeasure d`. -/
theorem map_euclGluePath_euclWienerMeasure (d : ℕ) (s : ℝ≥0) :
    ((euclWienerMeasure d).prod (euclWienerMeasure d)).map
      (fun p ↦ euclGluePath s p.1 p.2) = euclWienerMeasure d := by
  let μ₁ : Measure C(ℝ≥0, ℝ) := canonicalWienerMeasure
  let μPi : Measure (Fin d → C(ℝ≥0, ℝ)) := Measure.pi (fun _ : Fin d ↦ μ₁)
  have hμ_eq : euclWienerMeasure d = μPi.map euclOfCoords := by
    simp only [euclWienerMeasure_eq_map_euclOfCoords, μPi, μ₁, wienerPathLaw_zero_eq]
  have hmp_eucl : MeasurePreserving (euclOfCoords (d := d)) μPi (euclWienerMeasure d) :=
    ⟨measurable_euclOfCoords, hμ_eq.symm⟩
  have hprod_eq : (μPi.prod μPi).map (Prod.map euclOfCoords euclOfCoords) =
      (euclWienerMeasure d).prod (euclWienerMeasure d) := (hmp_eucl.prod hmp_eucl).map_eq
  let ev := MeasurableEquiv.arrowProdEquivProdArrow C(ℝ≥0, ℝ) C(ℝ≥0, ℝ) (Fin d)
  have hsw : (Measure.pi (fun _ : Fin d ↦ μ₁.prod μ₁)).map ev = μPi.prod μPi :=
    (MeasureTheory.measurePreserving_arrowProdEquivProdArrow C(ℝ≥0, ℝ) C(ℝ≥0, ℝ) (Fin d)
      (fun _ ↦ μ₁) (fun _ ↦ μ₁)).map_eq
  let g1 : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ) := fun q ↦ gluePath s q.1 q.2
  have hg1_meas : Measurable g1 := measurable_uncurry_gluePath s
  have hpi_glue : (Measure.pi (fun _ : Fin d ↦ μ₁.prod μ₁)).map (fun p i ↦ g1 (p i)) = μPi := by
    have hsigma : ∀ _ : Fin d, SigmaFinite ((μ₁.prod μ₁).map g1) := fun _ ↦ by
      rw [show (μ₁.prod μ₁).map g1 = μ₁ from map_gluePath_canonicalWienerMeasure s]
      infer_instance
    rw [Measure.pi_map_pi (fun _ ↦ hg1_meas.aemeasurable)]
    congr 1; funext i; exact map_gluePath_canonicalWienerMeasure s
  have hgl_meas := measurable_uncurry_euclGluePath (d := d) s
  have hpm_meas : Measurable (Prod.map (euclOfCoords (d := d)) (euclOfCoords (d := d))) :=
    (measurable_euclOfCoords (d := d)).prodMap (measurable_euclOfCoords (d := d))
  rw [← hprod_eq, ← hsw, Measure.map_map hgl_meas hpm_meas,
    Measure.map_map (hgl_meas.comp hpm_meas) ev.measurable]
  have hcomp : (((fun p : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ×
      C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ euclGluePath s p.1 p.2) ∘
      Prod.map euclOfCoords euclOfCoords) ∘ ev) =
      euclOfCoords ∘ fun (p : Fin d → C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) (i : Fin d) ↦ g1 (p i) := by
    ext p t i; rfl
  have hpig_meas :
      Measurable (fun (p : Fin d → C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) (i : Fin d) ↦ g1 (p i)) :=
    Measurable.of_eval fun i ↦ hg1_meas.comp (measurable_pi_apply i)
  rw [hcomp, ← Measure.map_map measurable_euclOfCoords hpig_meas, hpi_glue, hμ_eq]

end EuclideanWienerAndGluing

/-! ### 2. Isotropic Euclidean Gaussian Law and Clamped Increment Moments -/
section ClampedGaussianMoments
variable {d : ℕ}

/-- Isotropic $d$-dimensional centered Gaussian measure $\mathcal{N}(0, h I_d)$ on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] def euclGaussianMeasure (d : ℕ) (h : ℝ≥0) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi (fun _ : Fin d ↦ gaussianReal 0 h)).map (WithLp.toLp 2)

/-- `euclGaussianMeasure d h` is a Borel probability measure on `EuclideanSpace ℝ (Fin d)`. -/
instance instIsProbabilityMeasureEuclGaussianMeasure (d : ℕ) (h : ℝ≥0) :
    IsProbabilityMeasure (euclGaussianMeasure d h) := by
  dsimp only [euclGaussianMeasure]
  exact ⟨by rw [Measure.map_apply (PiLp.continuous_toLp 2 _).measurable .univ,
    preimage_univ, measure_univ]⟩

private lemma map_sub_zero_euclWienerMeasure (d : ℕ) (h : ℝ≥0) :
    (euclWienerMeasure d).map (fun w ↦ w h - w 0) = euclGaussianMeasure d h := by
  have hae : (fun w : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ w h - w 0) =ᵐ[euclWienerMeasure d]
      fun w ↦ w h := by
    filter_upwards [ae_eval_zero_euclWienerMeasure d] with w hw0; rw [hw0, sub_zero]
  rw [Measure.map_congr hae, euclWienerMeasure_eq_map_euclOfCoords,
    Measure.map_map (ContinuousMap.measurable_eval h) measurable_euclOfCoords]
  have hcomp : ((fun w : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ w h) ∘ euclOfCoords) =
      WithLp.toLp 2 ∘ fun (w : Fin d → C(ℝ≥0, ℝ)) (i : Fin d) ↦ w i h := rfl
  have hev : ∀ _ : Fin d, (wienerPathLaw 0).map (fun ω : C(ℝ≥0, ℝ) ↦ ω h) = gaussianReal 0 h :=
    fun _ ↦ (hasLaw_eval_wienerPathLaw 0 h).map_eq
  have hsigma : ∀ _ : Fin d, SigmaFinite ((wienerPathLaw 0).map (fun ω : C(ℝ≥0, ℝ) ↦ ω h)) :=
    fun i ↦ by rw [hev i]; infer_instance
  have hm_ev_pi : Measurable (fun (w : Fin d → C(ℝ≥0, ℝ)) (i : Fin d) ↦ w i h) :=
    Measurable.of_eval fun i ↦ (ContinuousMap.measurable_eval h).comp (measurable_pi_apply i)
  rw [hcomp, ← Measure.map_map (PiLp.continuous_toLp 2 _).measurable hm_ev_pi,
    Measure.pi_map_pi (fun _ ↦ (ContinuousMap.measurable_eval h).aemeasurable)]
  dsimp only [euclGaussianMeasure]; congr 2; funext i; exact hev i

/-- For `u ≤ v`, the increment `w ↦ w v - w u` under `euclWienerMeasure d` has law
`euclGaussianMeasure d (v - u)`. -/
theorem map_sub_euclWienerMeasure (d : ℕ) {u v : ℝ≥0} (huv : u ≤ v) :
    (euclWienerMeasure d).map (fun w ↦ w v - w u) = euclGaussianMeasure d (v - u) := by
  let μW := euclWienerMeasure d
  let gGlue := fun p : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ×
    C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ euclGluePath u p.1 p.2
  have hsub_meas : Measurable (fun w : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ w v - w u) :=
    ((continuous_eval_const v).sub (continuous_eval_const u)).measurable
  have hgGlue_meas : Measurable gGlue := measurable_uncurry_euclGluePath u
  conv_lhs => rw [← map_euclGluePath_euclWienerMeasure d u]
  rw [Measure.map_map hsub_meas hgGlue_meas]
  let inc0 : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun w₂ ↦ w₂ (v - u) - w₂ 0
  have hinc0_meas : Measurable inc0 :=
    ((continuous_eval_const (v - u)).sub (continuous_eval_const 0)).measurable
  have hcomp : ((fun w : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ w v - w u) ∘ gGlue) =
      inc0 ∘ Prod.snd := by
    ext p i
    simp only [Function.comp_apply, gGlue, inc0, euclGluePath_apply, min_eq_right huv, min_self,
      tsub_self, sub_self, add_zero, PiLp.add_apply, PiLp.sub_apply]
    ring
  have hsnd_eq : (μW.prod μW).map Prod.snd = μW := MeasureTheory.measurePreserving_snd.map_eq
  rw [hcomp, ← Measure.map_map hinc0_meas measurable_snd, hsnd_eq]
  exact map_sub_zero_euclWienerMeasure d (v - u)

/-- **Stopped-path Gaussian increment disintegration**: for `u ≤ v` and any bounded jointly
measurable `F` depending on `w` only through `pathStop u w`, integrating `F w (w v - w u)` against
`euclWienerMeasure d` decouples the increment under `euclGaussianMeasure d (v - u)`. -/
theorem integral_euclWienerMeasure_pathStop_increment {u v : ℝ≥0} (huv : u ≤ v)
    {F : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_meas : Measurable (Function.uncurry F)) {B : ℝ} (hF_bd : ∀ w ξ, |F w ξ| ≤ B)
    (hF_stop : ∀ w ξ, F (pathStop u w) ξ = F w ξ) :
    ∫ w, F w (w v - w u) ∂euclWienerMeasure d =
      ∫ w₁, (∫ ξ, F w₁ ξ ∂euclGaussianMeasure d (v - u)) ∂euclWienerMeasure d := by
  let μW := euclWienerMeasure d
  let G : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → ℝ := fun w ↦ F w (w v - w u)
  have hG_meas : Measurable G := hF_meas.comp
    (measurable_id.prodMk ((continuous_eval_const v).sub (continuous_eval_const u)).measurable)
  let gGlue := fun p : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ×
    C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ euclGluePath u p.1 p.2
  have hgGlue_meas : Measurable gGlue := measurable_uncurry_euclGluePath u
  have hGg_int : Integrable (G ∘ gGlue) (μW.prod μW) :=
    Integrable.of_bound ((hG_meas.comp hgGlue_meas).aestronglyMeasurable) (max B 0)
      (.of_forall fun p ↦ (Real.norm_eq_abs _).trans_le ((hF_bd _ _).trans (le_max_left _ _)))
  calc ∫ w, G w ∂μW
      = ∫ w, G w ∂((μW.prod μW).map gGlue) := by rw [map_euclGluePath_euclWienerMeasure d u]
    _ = ∫ p, G (gGlue p) ∂(μW.prod μW) :=
        integral_map hgGlue_meas.aemeasurable hG_meas.aestronglyMeasurable
    _ = ∫ w₁, (∫ w₂, G (euclGluePath u w₁ w₂) ∂μW) ∂μW := integral_prod _ hGg_int
    _ = ∫ w₁, (∫ ξ, F w₁ ξ ∂euclGaussianMeasure d (v - u)) ∂μW := by
        refine integral_congr_ae (.of_forall fun w₁ ↦ ?_)
        have hstep : ∀ w₂, G (euclGluePath u w₁ w₂) = F w₁ (w₂ (v - u) - w₂ 0) := fun w₂ ↦ by
          dsimp only [G]
          have h1 : F (euclGluePath u w₁ w₂) = F w₁ := funext fun ξ ↦ by
            rw [← hF_stop (euclGluePath u w₁ w₂), pathStop_euclGluePath, hF_stop]
          have h2 : euclGluePath u w₁ w₂ v - euclGluePath u w₁ w₂ u = w₂ (v - u) - w₂ 0 := by
            ext i
            simp only [euclGluePath_apply, min_eq_right huv, min_self, tsub_self, sub_self,
              add_zero, PiLp.add_apply, PiLp.sub_apply]
            ring
          rw [h1, h2]
        simp_rw [hstep]
        have hm_sub : Measurable
            (fun w₂ : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ w₂ (v - u) - w₂ 0) :=
          ((continuous_eval_const (v - u)).sub (continuous_eval_const 0)).measurable
        have hm_Fw₁ : Measurable (F w₁) := hF_meas.comp measurable_prodMk_left
        rw [← map_sub_zero_euclWienerMeasure d (v - u),
          integral_map hm_sub.aemeasurable hm_Fw₁.aestronglyMeasurable]

private lemma map_neg_euclGaussianMeasure (d : ℕ) (h : ℝ≥0) :
    (euclGaussianMeasure d h).map Neg.neg = euclGaussianMeasure d h := by
  dsimp only [euclGaussianMeasure]
  have hneg_meas : Measurable (Neg.neg : EuclideanSpace ℝ (Fin d) → _) := continuous_neg.measurable
  rw [Measure.map_map hneg_meas (PiLp.continuous_toLp 2 _).measurable]
  let negPi : (Fin d → ℝ) → (Fin d → ℝ) := fun y i ↦ -y i
  have hnegPi_meas : Measurable negPi :=
    Measurable.of_eval fun i ↦ measurable_neg.comp (measurable_pi_apply i)
  have hcomp : (Neg.neg : EuclideanSpace ℝ (Fin d) → _) ∘ WithLp.toLp 2 =
      WithLp.toLp 2 ∘ negPi := by ext y i; rfl
  have hneg_g : (gaussianReal 0 h).map (fun x : ℝ ↦ -x) = gaussianReal 0 h := by
    rw [gaussianReal_map_neg, neg_zero]
  have hsigma : ∀ _ : Fin d, SigmaFinite ((gaussianReal 0 h).map (fun x : ℝ ↦ -x)) :=
    fun _ ↦ by rw [hneg_g]; infer_instance
  rw [hcomp, ← Measure.map_map (PiLp.continuous_toLp 2 _).measurable hnegPi_meas]
  dsimp only [negPi]
  rw [Measure.pi_map_pi (fun _ ↦ measurable_neg.aemeasurable)]
  simp_rw [hneg_g]

/-- By odd symmetry of `clampIncrement ρ₀`, `∫ ξ, ⟪g, clampIncrement ρ₀ ξ⟫ ∂γ_h = 0`. -/
theorem integral_inner_clampIncrement_euclGaussian {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (g : EuclideanSpace ℝ (Fin d)) (h : ℝ≥0) :
    ∫ ξ, ⟪g, clampIncrement ρ₀ ξ⟫_ℝ ∂euclGaussianMeasure d h = 0 := by
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ ⟪g, clampIncrement ρ₀ ξ⟫_ℝ
  have hψ_cont : Continuous ψ := (innerSL ℝ g).continuous.comp (continuous_clampIncrement hρ₀)
  have hmap : ∫ ξ, ψ ξ ∂euclGaussianMeasure d h = ∫ ξ, ψ (-ξ) ∂euclGaussianMeasure d h := by
    conv_lhs => rw [← map_neg_euclGaussianMeasure d h]
    exact integral_map continuous_neg.measurable.aemeasurable
      hψ_cont.measurable.aestronglyMeasurable
  have hodd : ∀ ξ, ψ (-ξ) = -ψ ξ := fun ξ ↦ by
    dsimp only [ψ]; rw [clampIncrement_neg, inner_neg_right]
  simp_rw [hodd, integral_neg] at hmap
  linarith

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hid : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * (∑ i ∈ s, f i ^ 2) - (∑ i ∈ s, f i) ^ 2) := by
    have h1 : ∀ i, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * f i ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := fun i ↦ by
      have hexp : ∀ j, (f i - f j) ^ 2 = f i ^ 2 - 2 * f i * f j + f j ^ 2 := fun j ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
    have h2 : ∑ x ∈ s, 2 * f x * ∑ j ∈ s, f j = 2 * (∑ i ∈ s, f i) ^ 2 := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]; ring
    rw [h2]; ring
  linarith

private lemma integrable_pow_four_gaussianReal_one :
    Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (by norm_num)
  refine h.congr (.of_forall fun x ↦ ?_)
  dsimp only [id]; rw [Real.norm_eq_abs]
  calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
    _ = (x ^ 2) ^ 2 := by rw [sq_abs]
    _ = x ^ 4 := by ring

private lemma gaussianReal_zero_eq_map_sqrt (h : ℝ≥0) :
    gaussianReal 0 h = (gaussianReal 0 1).map (fun x : ℝ ↦ Real.sqrt (h : ℝ) * x) := by
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1; ext; push_cast; rw [mul_one, Real.sq_sqrt h.coe_nonneg]

/-- Fourth-moment integrability and $O(h^2)$ bound under `euclGaussianMeasure d h`. -/
theorem integrable_and_integral_norm_pow_four_euclGaussian (d : ℕ) (h : ℝ≥0) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖ ^ 4) (euclGaussianMeasure d h) ∧
      ∫ ξ, ‖ξ‖ ^ 4 ∂euclGaussianMeasure d h ≤
        ((d : ℝ) ^ 2 * ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1) * (h : ℝ) ^ 2 := by
  let m4 : ℝ := ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1
  let μPi := Measure.pi (fun _ : Fin d ↦ gaussianReal 0 h)
  have h1d_int : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 h) := by
    rw [gaussianReal_zero_eq_map_sqrt h,
      integrable_map_measure (continuous_pow 4).measurable.aestronglyMeasurable
        (measurable_const_mul _).aemeasurable]
    have heq : ((fun x : ℝ ↦ x ^ 4) ∘ fun x ↦ Real.sqrt (h : ℝ) * x) =
        fun x ↦ (Real.sqrt (h : ℝ)) ^ 4 * x ^ 4 := by ext x; dsimp; ring
    rw [heq]; exact integrable_pow_four_gaussianReal_one.const_mul _
  have h1d_val : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 h = (h : ℝ) ^ 2 * m4 := by
    rw [gaussianReal_zero_eq_map_sqrt h,
      integral_map (measurable_const_mul _).aemeasurable
        (continuous_pow 4).measurable.aestronglyMeasurable]
    have heq : ∀ x : ℝ, (Real.sqrt (h : ℝ) * x) ^ 4 = (h : ℝ) ^ 2 * x ^ 4 := fun x ↦ by
      calc (Real.sqrt (h : ℝ) * x) ^ 4 = ((Real.sqrt (h : ℝ)) ^ 2) ^ 2 * x ^ 4 := by ring
        _ = (h : ℝ) ^ 2 * x ^ 4 := by rw [Real.sq_sqrt h.coe_nonneg]
    simp_rw [heq, integral_const_mul]; rfl
  have hcoord : ∀ i : Fin d, Integrable (fun y : Fin d → ℝ ↦ (y i) ^ 4) μPi ∧
      ∫ y : Fin d → ℝ, (y i) ^ 4 ∂μPi = (h : ℝ) ^ 2 * m4 := fun i ↦ by
    have hpr : Measurable (fun f : Fin d → ℝ ↦ f i) := (continuous_apply i).measurable
    have hmp : μPi.map (fun f ↦ f i) = gaussianReal 0 h :=
      (MeasureTheory.measurePreserving_eval (μ := fun _ : Fin d ↦ gaussianReal 0 h) i).map_eq
    refine ⟨?_, ?_⟩
    · rw [show (fun y : Fin d → ℝ ↦ (y i) ^ 4) = (fun x : ℝ ↦ x ^ 4) ∘ fun f ↦ f i from rfl,
        ← integrable_map_measure (continuous_pow 4).measurable.aestronglyMeasurable
          hpr.aemeasurable, hmp]
      exact h1d_int
    · rw [← h1d_val, ← hmp, integral_map hpr.aemeasurable
        (continuous_pow 4).measurable.aestronglyMeasurable]
  obtain ⟨hsum_int, hsum_val⟩ := integrable_and_integral_sum (Finset.univ : Finset (Fin d))
    fun i _ ↦ (hcoord i).1
  have hdom_int : Integrable (fun y : Fin d → ℝ ↦ (d : ℝ) * ∑ i : Fin d, (y i) ^ 4) μPi :=
    hsum_int.const_mul _
  have hpt_le : ∀ y : Fin d → ℝ, ‖WithLp.toLp 2 y‖ ^ 4 ≤ (d : ℝ) * ∑ i : Fin d, (y i) ^ 4 :=
    fun y ↦ by
      have hsq : ‖WithLp.toLp 2 y‖ ^ 2 = ∑ i : Fin d, (y i) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
      have hcs := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin d)) (fun i ↦ (y i) ^ 2)
      calc ‖WithLp.toLp 2 y‖ ^ 4 = (∑ i : Fin d, (y i) ^ 2) ^ 2 := by rw [← hsq]; ring
        _ ≤ (d : ℝ) * ∑ i : Fin d, ((y i) ^ 2) ^ 2 := by simpa using hcs
        _ = (d : ℝ) * ∑ i : Fin d, (y i) ^ 4 := by
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hfn4_cont : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖ ^ 4) :=
    (continuous_pow 4).comp continuous_norm
  have hpi_int : Integrable (fun y : Fin d → ℝ ↦ ‖WithLp.toLp 2 y‖ ^ 4) μPi :=
    hdom_int.mono' ((hfn4_cont.comp (PiLp.continuous_toLp 2 _)).measurable.aestronglyMeasurable)
      (.of_forall fun y ↦ (Real.norm_of_nonneg (by positivity)).trans_le (hpt_le y))
  have hint_γ : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖ ^ 4) (euclGaussianMeasure d h) :=
    (integrable_map_measure hfn4_cont.measurable.aestronglyMeasurable
      (PiLp.continuous_toLp 2 _).measurable.aemeasurable).mpr hpi_int
  refine ⟨hint_γ, ?_⟩
  dsimp only [euclGaussianMeasure]
  rw [integral_map (PiLp.continuous_toLp 2 _).measurable.aemeasurable
    hfn4_cont.measurable.aestronglyMeasurable]
  calc ∫ y, ‖WithLp.toLp 2 y‖ ^ 4 ∂μPi
      ≤ ∫ y, (d : ℝ) * ∑ i : Fin d, (y i) ^ 4 ∂μPi := integral_mono hpi_int hdom_int hpt_le
    _ = ((d : ℝ) ^ 2 * m4) * (h : ℝ) ^ 2 := by
        rw [integral_const_mul, hsum_val]
        simp_rw [(hcoord _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private lemma integral_sq_gaussianReal_zero (h : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 h) ∧
      ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 h = (h : ℝ) := by
  have hint : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 h) := by
    have hm := (memLp_id_gaussianReal (μ := 0) (v := h) 2).integrable_norm_pow (by norm_num)
    exact hm.congr (.of_forall fun x ↦ by dsimp only [id]; rw [Real.norm_eq_abs]; exact sq_abs x)
  refine ⟨hint, ?_⟩
  have hvar := variance_eq_integral (X := id) (μ := gaussianReal 0 h) aemeasurable_id
  rw [variance_id_gaussianReal] at hvar
  dsimp only [id] at hvar
  rw [integral_id_gaussianReal] at hvar
  simpa only [sub_zero] using hvar.symm

/-- Second-moment integrability and exact trace `d * h` under `euclGaussianMeasure d h`. -/
theorem integrable_and_integral_norm_sq_euclGaussian (d : ℕ) (h : ℝ≥0) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖ ^ 2) (euclGaussianMeasure d h) ∧
      ∫ ξ, ‖ξ‖ ^ 2 ∂euclGaussianMeasure d h = (d : ℝ) * (h : ℝ) := by
  let μPi := Measure.pi (fun _ : Fin d ↦ gaussianReal 0 h)
  obtain ⟨h1_int, h1_val⟩ := integral_sq_gaussianReal_zero h
  have hcoord : ∀ i : Fin d, Integrable (fun y : Fin d → ℝ ↦ (y i) ^ 2) μPi ∧
      ∫ y : Fin d → ℝ, (y i) ^ 2 ∂μPi = (h : ℝ) := fun i ↦ by
    have hpr : Measurable (fun f : Fin d → ℝ ↦ f i) := (continuous_apply i).measurable
    have hmp : μPi.map (fun f ↦ f i) = gaussianReal 0 h :=
      (MeasureTheory.measurePreserving_eval (μ := fun _ : Fin d ↦ gaussianReal 0 h) i).map_eq
    refine ⟨?_, ?_⟩
    · rw [show (fun y : Fin d → ℝ ↦ (y i) ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ fun f ↦ f i from rfl,
        ← integrable_map_measure (continuous_pow 2).measurable.aestronglyMeasurable
          hpr.aemeasurable, hmp]
      exact h1_int
    · rw [← h1_val, ← hmp, integral_map hpr.aemeasurable
        (continuous_pow 2).measurable.aestronglyMeasurable]
  obtain ⟨hsum_int, hsum_val⟩ := integrable_and_integral_sum (Finset.univ : Finset (Fin d))
    fun i _ ↦ (hcoord i).1
  have hsq_eq : ∀ y : Fin d → ℝ, ‖WithLp.toLp 2 y‖ ^ 2 = ∑ i : Fin d, (y i) ^ 2 := fun y ↦ by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
  have hfn2_cont : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖ ^ 2) :=
    (continuous_pow 2).comp continuous_norm
  have hpi_int : Integrable (fun y : Fin d → ℝ ↦ ‖WithLp.toLp 2 y‖ ^ 2) μPi := by
    simpa only [hsq_eq] using hsum_int
  refine ⟨(integrable_map_measure hfn2_cont.measurable.aestronglyMeasurable
      (PiLp.continuous_toLp 2 _).measurable.aemeasurable).mpr hpi_int, ?_⟩
  dsimp only [euclGaussianMeasure]
  rw [integral_map (PiLp.continuous_toLp 2 _).measurable.aemeasurable
    hfn2_cont.measurable.aestronglyMeasurable]
  simp_rw [hsq_eq]
  rw [hsum_val]
  simp_rw [(hcoord _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma integral_cmlm_two_euclGaussian {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (x : EuclideanSpace ℝ (Fin d)) (h : ℝ≥0) :
    ∫ ξ, iteratedFDeriv ℝ 2 φ x (fun _ ↦ ξ) ∂euclGaussianMeasure d h = (h : ℝ) * Δ φ x := by
  let B := iteratedFDeriv ℝ 2 φ x
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let μPi := Measure.pi (fun _ : Fin d ↦ gaussianReal 0 h)
  obtain ⟨h1_int, h1_val⟩ := integral_sq_gaussianReal_zero h
  have hsq_int : ∀ i : Fin d, Integrable (fun y : Fin d → ℝ ↦ (y i) ^ 2) μPi := fun i ↦ by
    have hpr : Measurable (fun f : Fin d → ℝ ↦ f i) := (continuous_apply i).measurable
    have hmp : μPi.map (fun f ↦ f i) = gaussianReal 0 h :=
      (MeasureTheory.measurePreserving_eval (μ := fun _ : Fin d ↦ gaussianReal 0 h) i).map_eq
    rw [show (fun y : Fin d → ℝ ↦ (y i) ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ fun f ↦ f i from rfl,
      ← integrable_map_measure (continuous_pow 2).measurable.aestronglyMeasurable
        hpr.aemeasurable, hmp]
    exact h1_int
  have hprod_int : ∀ i j : Fin d, Integrable (fun y : Fin d → ℝ ↦ y i * y j) μPi := fun i j ↦
    ((hsq_int i).add (hsq_int j)).mono'
      (((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable)
      (.of_forall fun y ↦ by
        dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
        have h1 : 2 * |y i * y j| ≤ (y i) ^ 2 + (y j) ^ 2 := by
          have := sq_nonneg (|y i| - |y j|)
          rw [sub_sq, sq_abs, sq_abs, mul_assoc, ← abs_mul] at this; linarith
        linarith [abs_nonneg (y i * y j)])
  have hprod_zero : ∀ {i j : Fin d}, i ≠ j → ∫ y : Fin d → ℝ, y i * y j ∂μPi = 0 :=
    fun {i j} hij ↦ by
      classical
      let fFlip : (i' : Fin d) → ℝ → ℝ := fun k ↦ if k = i then Neg.neg else id
      have hf_meas : ∀ k : Fin d, Measurable (fFlip k) := fun k ↦ by
        dsimp only [fFlip]; split_ifs <;> fun_prop
      have hmap_k : ∀ k : Fin d, (gaussianReal 0 h).map (fFlip k) = gaussianReal 0 h := fun k ↦ by
        dsimp only [fFlip]; split_ifs
        · rw [gaussianReal_map_neg, neg_zero]
        · exact Measure.map_id
      have hsigma : ∀ k : Fin d, SigmaFinite ((gaussianReal 0 h).map (fFlip k)) :=
        fun k ↦ by rw [hmap_k k]; infer_instance
      have hmap_pi : μPi.map (fun y k ↦ fFlip k (y k)) = μPi := by
        dsimp only [μPi]; rw [Measure.pi_map_pi (fun k ↦ (hf_meas k).aemeasurable)]
        simp_rw [hmap_k]
      have hfl_meas : Measurable (fun (y : Fin d → ℝ) (k : Fin d) ↦ fFlip k (y k)) :=
        Measurable.of_eval fun k ↦ (hf_meas k).comp (measurable_pi_apply k)
      have heq : ∫ y : Fin d → ℝ, y i * y j ∂μPi =
          ∫ y : Fin d → ℝ, fFlip i (y i) * fFlip j (y j) ∂μPi := by
        conv_lhs => rw [← hmap_pi]
        exact integral_map hfl_meas.aemeasurable
          (((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable)
      have hneg_pt : ∀ y : Fin d → ℝ, fFlip i (y i) * fFlip j (y j) = -(y i * y j) := fun y ↦ by
        simp [fFlip, hij.symm]
      simp_rw [hneg_pt, integral_neg] at heq; linarith
  have hprod_diag : ∀ i : Fin d, ∫ y : Fin d → ℝ, y i * y i ∂μPi = (h : ℝ) := fun i ↦ by
    have hpr : Measurable (fun f : Fin d → ℝ ↦ f i) := (continuous_apply i).measurable
    have hmp : μPi.map (fun f ↦ f i) = gaussianReal 0 h :=
      (MeasureTheory.measurePreserving_eval (μ := fun _ : Fin d ↦ gaussianReal 0 h) i).map_eq
    have hsq_f : ∀ y : Fin d → ℝ, y i * y i = (y i) ^ 2 := fun y ↦ (sq (y i)).symm
    simp_rw [hsq_f]
    rw [← h1_val, ← hmp, integral_map hpr.aemeasurable
      (continuous_pow 2).measurable.aestronglyMeasurable]
  have hexp_B : ∀ y : Fin d → ℝ, B (fun _ ↦ WithLp.toLp 2 y) =
      ∑ i : Fin d, ∑ j : Fin d, (y i * y j) * B ![b i, b j] := fun y ↦ by
    have hy_sum : WithLp.toLp 2 y = ∑ i : Fin d, y i • b i := by
      have h := (b.sum_repr' (WithLp.toLp 2 y)).symm
      rw [h]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; simp [b, PiLp.inner_apply]
    have h2 : (fun _ : Fin 2 ↦ WithLp.toLp 2 y) = ![WithLp.toLp 2 y, WithLp.toLp 2 y] := by
      ext m; fin_cases m <;> rfl
    rw [h2, hy_sum]
    let vSum := ∑ j : Fin d, y j • b j
    let L0 := B.toContinuousLinearMap ![0, vSum] 0
    have hL0_app : ∀ v, L0 v = B ![v, vSum] := fun v ↦ by
      change B (Function.update ![0, vSum] 0 v) = B ![v, vSum]
      congr 1; ext m; fin_cases m <;> rfl
    have hmap0 := map_sum L0 (fun i : Fin d ↦ y i • b i) Finset.univ
    simp_rw [map_smul, smul_eq_mul, hL0_app] at hmap0
    rw [hmap0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let L1 := B.toContinuousLinearMap ![b i, 0] 1
    have hL1_app : ∀ v, L1 v = B ![b i, v] := fun v ↦ by
      change B (Function.update ![b i, 0] 1 v) = B ![b i, v]
      congr 1; ext m; fin_cases m <;> rfl
    have hmap1 := map_sum L1 (fun j : Fin d ↦ y j • b j) Finset.univ
    simp_rw [map_smul, smul_eq_mul, hL1_app] at hmap1
    change y i * B ![b i, vSum] = _
    rw [hmap1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hB_cont : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ B (fun _ ↦ ξ)) :=
    B.cont.comp (continuous_pi fun _ ↦ continuous_id)
  dsimp only [euclGaussianMeasure]
  rw [integral_map (PiLp.continuous_toLp 2 _).measurable.aemeasurable
    hB_cont.measurable.aestronglyMeasurable]
  simp_rw [hexp_B]
  have hinner_sum : ∀ i : Fin d,
      Integrable (fun y : Fin d → ℝ ↦ ∑ j : Fin d, (y i * y j) * B ![b i, b j]) μPi ∧
        ∫ y : Fin d → ℝ, (∑ j : Fin d, (y i * y j) * B ![b i, b j]) ∂μPi =
          (h : ℝ) * B ![b i, b i] := fun i ↦ by
    obtain ⟨hi_int, hi_val⟩ := integrable_and_integral_sum (Finset.univ : Finset (Fin d))
      fun j _ ↦ (hprod_int i j).mul_const (B ![b i, b j])
    refine ⟨hi_int, hi_val.trans ?_⟩
    rw [Finset.sum_eq_single i]
    · rw [integral_mul_const, hprod_diag i]
    · intro j _ hji; rw [integral_mul_const, hprod_zero hji.symm, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  obtain ⟨_, houter_val⟩ := integrable_and_integral_sum (Finset.univ : Finset (Fin d))
    fun i _ ↦ (hinner_sum i).1
  rw [houter_val]
  simp_rw [(hinner_sum _).2, ← Finset.mul_sum]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ b]

private lemma cmlm_two_clampIncrement_sub_le (B : EuclideanSpace ℝ (Fin d) [×2]→L[ℝ] ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (ξ : EuclideanSpace ℝ (Fin d)) :
    |B (fun _ ↦ clampIncrement ρ ξ) - B (fun _ ↦ ξ)| ≤ (2 * ‖B‖ / ρ ^ 2) * ‖ξ‖ ^ 4 := by
  by_cases hle : ‖ξ‖ ≤ ρ
  · rw [clampIncrement_eq_self hle, sub_self, abs_zero]; positivity
  · push Not at hle
    have hop : ∀ v, |B (fun _ ↦ v)| ≤ ‖B‖ * ‖v‖ ^ 2 := fun v ↦ by
      rw [← Real.norm_eq_abs]
      exact (B.le_opNorm (fun _ ↦ v)).trans_eq (by simp [sq])
    have hcl_sq : ‖clampIncrement ρ ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
        exact norm_clampIncrement_le_norm hρ.le ξ)
    have h1 : |B (fun _ ↦ clampIncrement ρ ξ) - B (fun _ ↦ ξ)| ≤ 2 * ‖B‖ * ‖ξ‖ ^ 2 := by
      have htri := abs_sub (B (fun _ ↦ clampIncrement ρ ξ)) (B (fun _ ↦ ξ))
      nlinarith [hop (clampIncrement ρ ξ), hop ξ, norm_nonneg B]
    have hρ2_pos : 0 < ρ ^ 2 := by positivity
    have hratio : 1 ≤ ‖ξ‖ ^ 2 / ρ ^ 2 := (one_le_div hρ2_pos).mpr
      (sq_le_sq.mpr (by rw [abs_of_pos hρ, abs_of_pos (hρ.trans hle)]; exact hle.le))
    have h2 : 2 * ‖B‖ * ‖ξ‖ ^ 2 ≤ (2 * ‖B‖ * ‖ξ‖ ^ 2) * (‖ξ‖ ^ 2 / ρ ^ 2) :=
      le_mul_of_one_le_right (by positivity) hratio
    exact h1.trans (h2.trans_eq (by field_simp [hρ2_pos.ne']))

/-- **Clamped Gaussian quadratic expectation and Laplacian trace**: comparing
`∫ ξ, iteratedFDeriv ℝ 2 φ x (fun _ ↦ clampIncrement ρ₀ ξ) ∂γ_h` against `h * Δ φ x` produces an
$O(h^2)$ clamping remainder controlled by the standard normal fourth moment. -/
theorem abs_integral_cmlm_two_clampIncrement_sub_le
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (x : EuclideanSpace ℝ (Fin d)) (h : ℝ≥0) :
    |(∫ ξ, iteratedFDeriv ℝ 2 φ x (fun _ ↦ clampIncrement ρ₀ ξ) ∂euclGaussianMeasure d h) -
        (h : ℝ) * Δ φ x| ≤
      (2 * ‖iteratedFDeriv ℝ 2 φ x‖ / ρ₀ ^ 2) *
        ((d : ℝ) ^ 2 * ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1) * (h : ℝ) ^ 2 := by
  let B := iteratedFDeriv ℝ 2 φ x
  let γ := euclGaussianMeasure d h
  have hB_cont : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ B (fun _ ↦ ξ)) :=
    B.cont.comp (continuous_pi fun _ ↦ continuous_id)
  have hcl_int : Integrable (fun ξ ↦ B (fun _ ↦ clampIncrement ρ₀ ξ)) γ :=
    Integrable.of_bound
      ((hB_cont.comp (continuous_clampIncrement hρ₀)).measurable.aestronglyMeasurable)
      (‖B‖ * ρ₀ ^ 2) (.of_forall fun ξ ↦
        (B.le_opNorm _).trans (by
          simpa [sq] using mul_le_mul_of_nonneg_left
            (sq_le_sq.mpr (by
              rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hρ₀]
              exact norm_clampIncrement_le hρ₀.le ξ)) (norm_nonneg B)))
  obtain ⟨hsq_int, _⟩ := integrable_and_integral_norm_sq_euclGaussian d h
  have hB_int : Integrable (fun ξ ↦ B (fun _ ↦ ξ)) γ :=
    (hsq_int.const_mul ‖B‖).mono' hB_cont.measurable.aestronglyMeasurable
      (.of_forall fun ξ ↦ (B.le_opNorm _).trans_eq (by simp [sq]))
  obtain ⟨h4_int, h4_le⟩ := integrable_and_integral_norm_pow_four_euclGaussian d h
  rw [← integral_cmlm_two_euclGaussian x h, ← integral_sub hcl_int hB_int, ← Real.norm_eq_abs]
  calc ‖∫ ξ, (B (fun _ ↦ clampIncrement ρ₀ ξ) - B (fun _ ↦ ξ)) ∂γ‖
      ≤ ∫ ξ, ‖B (fun _ ↦ clampIncrement ρ₀ ξ) - B (fun _ ↦ ξ)‖ ∂γ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ξ, (2 * ‖B‖ / ρ₀ ^ 2) * ‖ξ‖ ^ 4 ∂γ :=
        integral_mono (hcl_int.sub hB_int).norm (h4_int.const_mul _) fun ξ ↦ by
          rw [Real.norm_eq_abs]; exact cmlm_two_clampIncrement_sub_le B hρ₀ ξ
    _ = (2 * ‖B‖ / ρ₀ ^ 2) * ∫ ξ, ‖ξ‖ ^ 4 ∂γ := integral_const_mul _ _
    _ ≤ (2 * ‖B‖ / ρ₀ ^ 2) * (((d : ℝ) ^ 2 * ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1) * (h : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left h4_le (by positivity)
    _ = (2 * ‖B‖ / ρ₀ ^ 2) *
          ((d : ℝ) ^ 2 * ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1) * (h : ℝ) ^ 2 := by ring

end ClampedGaussianMoments

/-! ### 3. Second-Order Taylor Bounds and Stopped Clamped-Increment Expectations -/
section TaylorAndStoppedMoments
variable {d : ℕ}

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Perturbation bound `|B(u + v, u + v) - B(u, u)| ≤ ‖B‖ (2 ‖u‖ ‖v‖ + ‖v‖^2)` for continuous
bilinear forms on `EuclideanSpace ℝ (Fin d)`. -/
theorem cmlm_two_add_sub_le (B : EuclideanSpace ℝ (Fin d) [×2]→L[ℝ] ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    |B (fun _ ↦ u + v) - B (fun _ ↦ u)| ≤ ‖B‖ * (2 * ‖u‖ * ‖v‖ + ‖v‖ ^ 2) := by
  have hm0 : (fun _ : Fin 2 ↦ u + v) = Function.update ![u, u + v] 0 (u + v) := by
    ext m; fin_cases m <;> rfl
  have hm1 : Function.update ![u, u + v] 0 u = Function.update ![u, u] 1 (u + v) := by
    ext m; fin_cases m <;> rfl
  have hm2 : Function.update ![u, u + v] 0 v = Function.update ![v, u] 1 (u + v) := by
    ext m; fin_cases m <;> rfl
  have heq : B (fun _ ↦ u + v) - B (fun _ ↦ u) = B ![u, v] + B ![v, u] + B ![v, v] := by
    rw [hm0, B.map_update_add, hm1, hm2, B.map_update_add, B.map_update_add]
    have h00 : Function.update ![u, u] 1 u = fun _ ↦ u := by ext m; fin_cases m <;> rfl
    have h01 : Function.update ![u, u] 1 v = ![u, v] := by ext m; fin_cases m <;> rfl
    have h10 : Function.update ![v, u] 1 u = ![v, u] := by ext m; fin_cases m <;> rfl
    have h11 : Function.update ![v, u] 1 v = ![v, v] := by ext m; fin_cases m <;> rfl
    rw [h00, h01, h10, h11]; ring
  have hop : ∀ x y, |B ![x, y]| ≤ ‖B‖ * (‖x‖ * ‖y‖) := fun x y ↦ by
    rw [← Real.norm_eq_abs]
    exact (B.le_opNorm ![x, y]).trans_eq (by simp [Fin.prod_univ_two])
  rw [heq]
  linarith [abs_add_le (B ![u, v] + B ![v, u]) (B ![v, v]),
    abs_add_le (B ![u, v]) (B ![v, u]), hop u v, hop v u, hop v v]

/-- **Second-order Taylor remainder bound** on `EuclideanSpace ℝ (Fin d)` in terms of Hessian
oscillation along the segment `[x, x + h]`. -/
theorem abs_taylor_two_sub_le {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (x h : EuclideanSpace ℝ (Fin d)) {η : ℝ} (hosc : ∀ θ ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 2 φ (x + θ • h) - iteratedFDeriv ℝ 2 φ x‖ ≤ η) :
    |φ (x + h) - φ x - ⟪gradient φ x, h⟫_ℝ -
      (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 φ x (fun _ ↦ h)| ≤ η * ‖h‖ ^ 2 := by
  have hη : 0 ≤ η := (norm_nonneg _).trans (hosc 0 ⟨le_rfl, zero_le_one⟩)
  let B0 := iteratedFDeriv ℝ 2 φ x
  let G : ℝ → ℝ := fun θ ↦ fderiv ℝ φ (x + θ • h) h - fderiv ℝ φ x h - θ * B0 (fun _ ↦ h)
  let F : ℝ → ℝ := fun θ ↦ φ (x + θ • h) - θ * fderiv ℝ φ x h - (θ ^ 2 / 2) * B0 (fun _ ↦ h)
  have hdiff1 : Differentiable ℝ φ := (hφ.of_le one_le_two).differentiable one_ne_zero
  have hdiff2 : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hG_deriv : ∀ θ : ℝ, HasDerivAt G
      (iteratedFDeriv ℝ 2 φ (x + θ • h) (fun _ ↦ h) - B0 (fun _ ↦ h)) θ := fun θ ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ x + r • h) h θ := by
      simpa using ((hasDerivAt_id θ).smul_const h).const_add x
    have h1 : HasDerivAt (fun r : ℝ ↦ fderiv ℝ φ (x + r • h) h)
        (iteratedFDeriv ℝ 2 φ (x + θ • h) (fun _ ↦ h)) θ := by
      have hcomp := ((ContinuousLinearMap.apply ℝ ℝ h).hasFDerivAt.comp θ
        ((hdiff2 (x + θ • h)).hasFDerivAt.comp θ hlin)).hasDerivAt
      exact hcomp.congr_deriv (by simp [iteratedFDeriv_two_apply])
    have h2 : HasDerivAt (fun r : ℝ ↦ r * B0 (fun _ ↦ h)) (B0 (fun _ ↦ h)) θ := by
      simpa using (hasDerivAt_id θ).mul_const (B0 (fun _ ↦ h))
    exact (h1.sub_const (fderiv ℝ φ x h)).sub h2
  have hF_deriv : ∀ θ : ℝ, HasDerivAt F (G θ) θ := fun θ ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ x + r • h) h θ := by
      simpa using ((hasDerivAt_id θ).smul_const h).const_add x
    have h1 : HasDerivAt (fun r : ℝ ↦ φ (x + r • h)) (fderiv ℝ φ (x + θ • h) h) θ :=
      (hdiff1 (x + θ • h)).hasFDerivAt.comp_hasDerivAt θ hlin
    have h2 : HasDerivAt (fun r : ℝ ↦ r * fderiv ℝ φ x h) (fderiv ℝ φ x h) θ := by
      simpa using (hasDerivAt_id θ).mul_const (fderiv ℝ φ x h)
    have h3 : HasDerivAt (fun r : ℝ ↦ (r ^ 2 / 2) * B0 (fun _ ↦ h)) (θ * B0 (fun _ ↦ h)) θ :=
      (((by simpa using hasDerivAt_pow 2 θ : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * θ) θ).div_const
        2).mul_const (B0 (fun _ ↦ h))).congr_deriv (by ring)
    exact (h1.sub h2).sub h3
  have hG_bd : ∀ θ ∈ Icc (0 : ℝ) 1, ‖G θ‖ ≤ η * ‖h‖ ^ 2 := fun θ hθ ↦ by
    have hsub := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ ↦ (hG_deriv r).hasDerivWithinAt)
      (fun r hr ↦ by
        rw [show iteratedFDeriv ℝ 2 φ (x + r • h) (fun _ ↦ h) - B0 (fun _ ↦ h) =
          (iteratedFDeriv ℝ 2 φ (x + r • h) - B0) (fun _ ↦ h) from rfl]
        exact ((iteratedFDeriv ℝ 2 φ (x + r • h) - B0).le_opNorm (fun _ ↦ h)).trans
          (by simpa [sq] using mul_le_mul_of_nonneg_right (hosc r hr) (sq_nonneg ‖h‖)))
      ⟨le_rfl, zero_le_one⟩ hθ
    have hG0 : G 0 = 0 := by simp [G]
    rw [hG0, sub_zero, sub_zero, Real.norm_of_nonneg hθ.1, ← sq] at hsub
    exact hsub.trans (mul_le_of_le_one_right (by positivity) hθ.2)
  have hF_bd := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ ↦ (hF_deriv r).hasDerivWithinAt) hG_bd
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hF10 : F 1 - F 0 = φ (x + h) - φ x - ⟪gradient φ x, h⟫_ℝ - (1 / 2 : ℝ) * B0 (fun _ ↦ h) := by
    rw [inner_gradient_left]
    simp only [F, zero_smul, add_zero, zero_mul, sub_zero, zero_pow two_ne_zero, zero_div, one_smul,
      one_mul, one_pow]
    ring
  rw [hF10, Real.norm_eq_abs, sub_zero, Real.norm_of_nonneg zero_le_one, mul_one] at hF_bd
  exact hF_bd

/-- Mean-value Lipschitz estimate for `gradient φ` on `closedBall 0 R'`. -/
theorem norm_gradient_sub_le_of_closedBall {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 φ) {R' M_H : ℝ}
    (hMH : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R', ‖iteratedFDeriv ℝ 2 φ y‖ ≤ M_H)
    {u v : EuclideanSpace ℝ (Fin d)} (hu : u ∈ closedBall 0 R') (hv : v ∈ closedBall 0 R') :
    ‖gradient φ u - gradient φ v‖ ≤ M_H * ‖u - v‖ := by
  have hdiff2 : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hfd_norm : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R',
      ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ M_H := fun y hy ↦ by
    have hMH_nn : 0 ≤ M_H := (norm_nonneg _).trans (hMH y hy)
    refine ContinuousLinearMap.opNorm_le_bound _ hMH_nn fun v₁ ↦
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hMH_nn (norm_nonneg v₁)) fun v₂ ↦ ?_
    have heq : ((fderiv ℝ (fderiv ℝ φ) y) v₁) v₂ = iteratedFDeriv ℝ 2 φ y ![v₁, v₂] :=
      (iteratedFDeriv_two_apply φ y ![v₁, v₂]).symm
    rw [heq]
    exact ((iteratedFDeriv ℝ 2 φ y).le_opNorm ![v₁, v₂]).trans
      (by simpa [Fin.prod_univ_two, mul_assoc] using
        mul_le_mul_of_nonneg_right (hMH y hy) (mul_nonneg (norm_nonneg v₁) (norm_nonneg v₂)))
  have hsub :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) R').norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ hdiff2 y) hfd_norm hv hu
  have hgr : ‖gradient φ u - gradient φ v‖ = ‖fderiv ℝ φ u - fderiv ℝ φ v‖ := by
    change ‖(InnerProductSpace.toDual ℝ _).symm (fderiv ℝ φ u) -
      (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ φ v)‖ = _
    rw [← map_sub, LinearIsometryEquiv.norm_map]
  rwa [hgr]

/-- Continuity of the Laplacian `Δ φ` for `φ ∈ C^2(ℝ^d)`. -/
theorem continuous_laplacian_of_contDiff {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 φ) : Continuous (Δ φ) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ b]
  exact continuous_sum_finset _ fun i _ ↦
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin d)) ℝ
      ![b i, b i]).continuous.comp (hφ.continuous_iteratedFDeriv (by norm_num))

private lemma continuous_iteratedFDeriv_two_self {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 2 φ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      iteratedFDeriv ℝ 2 φ p.1 (fun _ ↦ p.2)) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hexp : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      iteratedFDeriv ℝ 2 φ p.1 (fun _ ↦ p.2) =
        ∑ i : Fin d, ∑ j : Fin d, (p.2 i * p.2 j) * iteratedFDeriv ℝ 2 φ p.1 ![b i, b j] :=
    fun ⟨x, v⟩ ↦ by
      let B := iteratedFDeriv ℝ 2 φ x
      let y : Fin d → ℝ := v.ofLp
      have hy_sum : WithLp.toLp 2 y = ∑ i : Fin d, y i • b i := by
        have h := (b.sum_repr' (WithLp.toLp 2 y)).symm
        rw [h]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1; simp [b, PiLp.inner_apply]
      have h2 : (fun _ : Fin 2 ↦ WithLp.toLp 2 y) = ![WithLp.toLp 2 y, WithLp.toLp 2 y] := by
        ext m; fin_cases m <;> rfl
      change B (fun _ ↦ WithLp.toLp 2 y) = ∑ i : Fin d, ∑ j : Fin d, (y i * y j) * B ![b i, b j]
      rw [h2, hy_sum]
      let vSum := ∑ j : Fin d, y j • b j
      let L0 := B.toContinuousLinearMap ![0, vSum] 0
      have hL0_app : ∀ u, L0 u = B ![u, vSum] := fun u ↦ by
        change B (Function.update ![0, vSum] 0 u) = B ![u, vSum]
        congr 1; ext m; fin_cases m <;> rfl
      have hmap0 := map_sum L0 (fun i : Fin d ↦ y i • b i) Finset.univ
      simp_rw [map_smul, smul_eq_mul, hL0_app] at hmap0
      rw [hmap0]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      let L1 := B.toContinuousLinearMap ![b i, 0] 1
      have hL1_app : ∀ u, L1 u = B ![b i, u] := fun u ↦ by
        change B (Function.update ![b i, 0] 1 u) = B ![b i, u]
        congr 1; ext m; fin_cases m <;> rfl
      have hmap1 := map_sum L1 (fun j : Fin d ↦ y j • b j) Finset.univ
      simp_rw [map_smul, smul_eq_mul, hL1_app] at hmap1
      change y i * B ![b i, vSum] = _
      rw [hmap1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [funext hexp]
  refine continuous_sum_finset _ fun i _ ↦ continuous_sum_finset _ fun j _ ↦ ?_
  exact ((((EuclideanSpace.proj i).continuous.comp continuous_snd).mul
    ((EuclideanSpace.proj j).continuous.comp continuous_snd)).mul
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin d)) ℝ
      ![b i, b j]).continuous.comp
      ((hφ.continuous_iteratedFDeriv (by norm_num)).comp continuous_fst)))

/-- Centered expectation of a `pathStop u`-measurable inner product against a clamped future
Wiener increment `clampIncrement ρ₀ (w v - w u)` vanishes. -/
theorem integral_stopped_inner_clampIncrement_eq_zero {ρ₀ B : ℝ} (hρ₀ : 0 < ρ₀) (hB : 0 ≤ B)
    {u v : ℝ≥0} (huv : u ≤ v)
    {Ind : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → ℝ} (hInd_meas : Measurable Ind)
    (hInd_stop : ∀ w, Ind (pathStop u w) = Ind w)
    {X : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)} (hX_cont : Continuous X)
    (hX_stop : ∀ w, X (pathStop u w) = X w)
    (hInd_val : ∀ w, Ind w = 0 ∨ (Ind w = 1 ∧ ‖X w‖ ≤ B)) :
    Integrable (fun w ↦ Ind w * ⟪X w, clampIncrement ρ₀ (w v - w u)⟫_ℝ) (euclWienerMeasure d) ∧
      ∫ w, Ind w * ⟪X w, clampIncrement ρ₀ (w v - w u)⟫_ℝ ∂euclWienerMeasure d = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let F1 : C(ℝ≥0, E) → E → ℝ := fun w ξ ↦ Ind w * ⟪X w, clampIncrement ρ₀ ξ⟫_ℝ
  have hF1_meas : Measurable (Function.uncurry F1) :=
    (hInd_meas.comp measurable_fst).mul
      (Continuous.inner (hX_cont.comp continuous_fst)
        ((continuous_clampIncrement hρ₀).comp continuous_snd)).measurable
  have hF1_bd : ∀ w ξ, |F1 w ξ| ≤ B * ρ₀ := fun w ξ ↦ by
    dsimp only [F1]
    rcases hInd_val w with h0 | ⟨h1, hX_le⟩
    · rw [h0, zero_mul, abs_zero]; positivity
    · rw [h1, one_mul]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hX_le (norm_clampIncrement_le hρ₀.le ξ) (norm_nonneg _) hB)
  have hF1_stop : ∀ w ξ, F1 (pathStop u w) ξ = F1 w ξ := fun w ξ ↦ by
    dsimp only [F1]; rw [hInd_stop w, hX_stop w]
  have hinc_m : Measurable (fun w : C(ℝ≥0, E) ↦ w v - w u) :=
    ((continuous_eval_const v).sub (continuous_eval_const u)).measurable
  have hT1_int : Integrable (fun w ↦ F1 w (w v - w u)) (euclWienerMeasure d) :=
    Integrable.of_bound (hF1_meas.comp (measurable_id.prodMk hinc_m)).aestronglyMeasurable
      (B * ρ₀) (.of_forall fun w ↦ (Real.norm_eq_abs _).trans_le (hF1_bd w _))
  refine ⟨hT1_int, ?_⟩
  rw [integral_euclWienerMeasure_pathStop_increment huv hF1_meas hF1_bd hF1_stop]
  refine integral_eq_zero_of_ae (.of_forall fun w₁ ↦ ?_)
  dsimp only [F1]
  rw [integral_const_mul, integral_inner_clampIncrement_euclGaussian hρ₀ _ (v - u), mul_zero]
  rfl

/-- Lower bound for the stopped expectation of the clamped Hessian increment minus `(v - u) Δφ`. -/
theorem integral_stopped_cmlm_two_clampIncrement_sub_ge
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 φ) {ρ₀ M_H M₂ : ℝ}
    (hρ₀ : 0 < ρ₀) (hMH_pos : 0 < M_H) (hM₂ : ∀ x, |Δ φ x| ≤ M₂)
    {u v : ℝ≥0} (huv : u ≤ v)
    {Ind : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → ℝ} (hInd_meas : Measurable Ind)
    (hInd_stop : ∀ w, Ind (pathStop u w) = Ind w)
    {X : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)} (hX_cont : Continuous X)
    (hX_stop : ∀ w, X (pathStop u w) = X w)
    (hInd_val : ∀ w, Ind w = 0 ∨ (Ind w = 1 ∧ ‖iteratedFDeriv ℝ 2 φ (X w)‖ ≤ M_H)) :
    Integrable (fun w ↦ (1 / 2 : ℝ) * Ind w *
        (iteratedFDeriv ℝ 2 φ (X w) (fun _ ↦ clampIncrement ρ₀ (w v - w u)) -
          ((v - u : ℝ≥0) : ℝ) * Δ φ (X w))) (euclWienerMeasure d) ∧
      -(M_H / ρ₀ ^ 2) * ((d : ℝ) ^ 2 * ∫ r : ℝ, r ^ 4 ∂gaussianReal 0 1) *
          ((v - u : ℝ≥0) : ℝ) ^ 2 ≤
        ∫ w, (1 / 2 : ℝ) * Ind w *
          (iteratedFDeriv ℝ 2 φ (X w) (fun _ ↦ clampIncrement ρ₀ (w v - w u)) -
            ((v - u : ℝ≥0) : ℝ) * Δ φ (X w)) ∂euclWienerMeasure d := by
  let E := EuclideanSpace ℝ (Fin d)
  let μW := euclWienerMeasure d
  let hn : ℝ≥0 := v - u
  let C4 : ℝ := (d : ℝ) ^ 2 * ∫ r : ℝ, r ^ 4 ∂gaussianReal 0 1
  have hC4_nn : 0 ≤ C4 := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0)
  have hΔ_cont := continuous_laplacian_of_contDiff hφ
  let F2 : C(ℝ≥0, E) → E → ℝ := fun w ξ ↦
    (1 / 2 : ℝ) * Ind w *
      (iteratedFDeriv ℝ 2 φ (X w) (fun _ ↦ clampIncrement ρ₀ ξ) - (hn : ℝ) * Δ φ (X w))
  have hF2_meas : Measurable (Function.uncurry F2) :=
    (measurable_const.mul (hInd_meas.comp measurable_fst)).mul
      (((continuous_iteratedFDeriv_two_self hφ).comp
        ((hX_cont.comp continuous_fst).prodMk
          ((continuous_clampIncrement hρ₀).comp continuous_snd))).measurable.sub
        (measurable_const.mul ((hΔ_cont.comp hX_cont).comp continuous_fst).measurable))
  let B2 : ℝ := (1 / 2 : ℝ) * (M_H * ρ₀ ^ 2 + (hn : ℝ) * M₂)
  have hF2_bd : ∀ w ξ, |F2 w ξ| ≤ B2 := fun w ξ ↦ by
    dsimp only [F2]
    rcases hInd_val w with h0 | ⟨h1, hMH_w⟩
    · rw [h0, mul_zero, zero_mul, abs_zero]; positivity
    · rw [h1, mul_one]
      have hq1 : |iteratedFDeriv ℝ 2 φ (X w) (fun _ ↦ clampIncrement ρ₀ ξ)| ≤ M_H * ρ₀ ^ 2 := by
        rw [← Real.norm_eq_abs]
        exact ((iteratedFDeriv ℝ 2 φ (X w)).le_opNorm _).trans (by
          simpa [sq] using mul_le_mul hMH_w
            (sq_le_sq.mpr (by
              rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hρ₀]
              exact norm_clampIncrement_le hρ₀.le ξ))
            (sq_nonneg _) hMH_pos.le)
      have hq2 : |(hn : ℝ) * Δ φ (X w)| ≤ (hn : ℝ) * M₂ := by
        rw [abs_mul, abs_of_nonneg hn.coe_nonneg]
        exact mul_le_mul_of_nonneg_left (hM₂ _) hn.coe_nonneg
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      dsimp only [B2]
      linarith [abs_sub (iteratedFDeriv ℝ 2 φ (X w) (fun _ ↦ clampIncrement ρ₀ ξ))
        ((hn : ℝ) * Δ φ (X w))]
  have hF2_stop : ∀ w ξ, F2 (pathStop u w) ξ = F2 w ξ := fun w ξ ↦ by
    dsimp only [F2]; rw [hInd_stop w, hX_stop w]
  have hinc_m : Measurable (fun w : C(ℝ≥0, E) ↦ w v - w u) :=
    ((continuous_eval_const v).sub (continuous_eval_const u)).measurable
  have hT2_int : Integrable (fun w ↦ F2 w (w v - w u)) μW :=
    Integrable.of_bound (hF2_meas.comp (measurable_id.prodMk hinc_m)).aestronglyMeasurable B2
      (.of_forall fun w ↦ (Real.norm_eq_abs _).trans_le (hF2_bd w _))
  refine ⟨hT2_int, ?_⟩
  change -(M_H / ρ₀ ^ 2) * C4 * (hn : ℝ) ^ 2 ≤ ∫ w, F2 w (w v - w u) ∂μW
  rw [integral_euclWienerMeasure_pathStop_increment huv hF2_meas hF2_bd hF2_stop]
  have hpt_w1 : ∀ w₁ : C(ℝ≥0, E),
      -(M_H / ρ₀ ^ 2) * C4 * (hn : ℝ) ^ 2 ≤ ∫ ξ, F2 w₁ ξ ∂euclGaussianMeasure d hn := fun w₁ ↦ by
    dsimp only [F2]; rw [integral_const_mul]
    rcases hInd_val w₁ with h0 | ⟨h1, hMH_w1⟩
    · rw [h0, mul_zero, zero_mul]
      have hnn : 0 ≤ (M_H / ρ₀ ^ 2) * C4 * (hn : ℝ) ^ 2 := by positivity
      linarith
    · rw [h1, mul_one]
      have hB_cont : Continuous (fun ξ : E ↦ iteratedFDeriv ℝ 2 φ (X w₁) (fun _ ↦ ξ)) :=
        (iteratedFDeriv ℝ 2 φ (X w₁)).cont.comp (continuous_pi fun _ ↦ continuous_id)
      have hcl_i : Integrable
          (fun ξ ↦ iteratedFDeriv ℝ 2 φ (X w₁) (fun _ ↦ clampIncrement ρ₀ ξ))
          (euclGaussianMeasure d hn) :=
        Integrable.of_bound
          ((hB_cont.comp (continuous_clampIncrement hρ₀)).measurable.aestronglyMeasurable)
          (M_H * ρ₀ ^ 2) (.of_forall fun ξ ↦
            ((iteratedFDeriv ℝ 2 φ (X w₁)).le_opNorm _).trans (by
              simpa [sq] using mul_le_mul hMH_w1
                (sq_le_sq.mpr (by
                  rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hρ₀]
                  exact norm_clampIncrement_le hρ₀.le ξ))
                (sq_nonneg _) hMH_pos.le))
      rw [integral_sub hcl_i (integrable_const _), integral_const, probReal_univ, one_smul]
      have herr' : |(∫ ξ, iteratedFDeriv ℝ 2 φ (X w₁) (fun _ ↦ clampIncrement ρ₀ ξ)
            ∂euclGaussianMeasure d hn) - (hn : ℝ) * Δ φ (X w₁)| ≤
          (2 * M_H / ρ₀ ^ 2) * C4 * (hn : ℝ) ^ 2 :=
        (abs_integral_cmlm_two_clampIncrement_sub_le φ hρ₀ (X w₁) hn).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by linarith) (by positivity)) hC4_nn)
            (sq_nonneg _))
      have halg : (2 * M_H / ρ₀ ^ 2) * C4 * (hn : ℝ) ^ 2 =
          2 * ((M_H / ρ₀ ^ 2) * C4 * (hn : ℝ) ^ 2) := by ring
      linarith [neg_le_of_abs_le herr', halg]
  have hint_rhs : Integrable (fun w₁ ↦ ∫ ξ, F2 w₁ ξ ∂euclGaussianMeasure d hn) μW := by
    let gGlue := fun p : C(ℝ≥0, E) × C(ℝ≥0, E) ↦ euclGluePath u p.1 p.2
    have hGg : Integrable (fun p : C(ℝ≥0, E) × C(ℝ≥0, E) ↦
        F2 (gGlue p) (gGlue p v - gGlue p u)) (μW.prod μW) :=
      Integrable.of_bound
        ((hF2_meas.comp (measurable_id.prodMk hinc_m)).comp
          (continuous_uncurry_euclGluePath u).measurable).aestronglyMeasurable B2
        (.of_forall fun p ↦ (Real.norm_eq_abs _).trans_le (hF2_bd _ _))
    refine hGg.integral_prod_left.congr (.of_forall fun w₁ ↦ ?_)
    have hstep : ∀ w₂, F2 (euclGluePath u w₁ w₂)
        (euclGluePath u w₁ w₂ v - euclGluePath u w₁ w₂ u) = F2 w₁ (w₂ hn - w₂ 0) := fun w₂ ↦ by
      have h1 : F2 (euclGluePath u w₁ w₂) = F2 w₁ := funext fun ξ ↦ by
        rw [← hF2_stop (euclGluePath u w₁ w₂), pathStop_euclGluePath, hF2_stop]
      have h2 : euclGluePath u w₁ w₂ v - euclGluePath u w₁ w₂ u = w₂ hn - w₂ 0 := by
        ext i; simp only [hn, euclGluePath_apply, min_eq_right huv, min_self,
          tsub_self, sub_self, add_zero, PiLp.add_apply, PiLp.sub_apply]; ring
      rw [h1, h2]
    dsimp only [gGlue]; simp_rw [hstep]
    have hm_sub : Measurable (fun w₂ : C(ℝ≥0, E) ↦ w₂ hn - w₂ 0) :=
      ((continuous_eval_const hn).sub (continuous_eval_const 0)).measurable
    have hm_Fw₁ : Measurable (F2 w₁) := hF2_meas.comp measurable_prodMk_left
    rw [← map_sub_zero_euclWienerMeasure d hn]
    exact (integral_map hm_sub.aemeasurable hm_Fw₁.aestronglyMeasurable).symm
  have hle_i := integral_mono
    (integrable_const (μ := μW) (-(M_H / ρ₀ ^ 2) * C4 * (hn : ℝ) ^ 2)) hint_rhs hpt_w1
  simpa [probReal_univ] using hle_i

/-- Combined second- and fourth-moment bound for Euclidean Wiener increments `w v - w u`. -/
theorem integral_wiener_increment_sq_four_le {a b : ℝ} (hb : 0 ≤ b) {u v : ℝ≥0} (huv : u ≤ v) :
    Integrable (fun w ↦ a * ‖w v - w u‖ ^ 2 + b * ‖w v - w u‖ ^ 4) (euclWienerMeasure d) ∧
      ∫ w, (a * ‖w v - w u‖ ^ 2 + b * ‖w v - w u‖ ^ 4) ∂euclWienerMeasure d ≤
        a * (d : ℝ) * ((v - u : ℝ≥0) : ℝ) +
          b * ((d : ℝ) ^ 2 * ∫ r : ℝ, r ^ 4 ∂gaussianReal 0 1) * ((v - u : ℝ≥0) : ℝ) ^ 2 := by
  let E := EuclideanSpace ℝ (Fin d)
  let μW := euclWienerMeasure d
  let hn : ℝ≥0 := v - u
  let inc := fun w : C(ℝ≥0, E) ↦ w v - w u
  have hinc_m : Measurable inc :=
    ((continuous_eval_const v).sub (continuous_eval_const u)).measurable
  have hmap_inc : μW.map inc = euclGaussianMeasure d hn := map_sub_euclWienerMeasure d huv
  obtain ⟨h2_γ, h2_val⟩ := integrable_and_integral_norm_sq_euclGaussian d hn
  obtain ⟨h4_γ, h4_le⟩ := integrable_and_integral_norm_pow_four_euclGaussian d hn
  have hc2 : Continuous (fun ξ : E ↦ ‖ξ‖ ^ 2) := (continuous_pow 2).comp continuous_norm
  have hc4 : Continuous (fun ξ : E ↦ ‖ξ‖ ^ 4) := (continuous_pow 4).comp continuous_norm
  have h2_μ : Integrable (fun w ↦ ‖inc w‖ ^ 2) μW := by
    rw [show (fun w ↦ ‖inc w‖ ^ 2) = (fun ξ : E ↦ ‖ξ‖ ^ 2) ∘ inc from rfl,
      ← integrable_map_measure hc2.measurable.aestronglyMeasurable hinc_m.aemeasurable, hmap_inc]
    exact h2_γ
  have h4_μ : Integrable (fun w ↦ ‖inc w‖ ^ 4) μW := by
    rw [show (fun w ↦ ‖inc w‖ ^ 4) = (fun ξ : E ↦ ‖ξ‖ ^ 4) ∘ inc from rfl,
      ← integrable_map_measure hc4.measurable.aestronglyMeasurable hinc_m.aemeasurable, hmap_inc]
    exact h4_γ
  have h2_int_eq : ∫ w, ‖inc w‖ ^ 2 ∂μW = (d : ℝ) * (hn : ℝ) := by
    rw [← h2_val, ← hmap_inc,
      integral_map hinc_m.aemeasurable hc2.measurable.aestronglyMeasurable]
  have h4_int_le : ∫ w, ‖inc w‖ ^ 4 ∂μW ≤
      ((d : ℝ) ^ 2 * ∫ r : ℝ, r ^ 4 ∂gaussianReal 0 1) * (hn : ℝ) ^ 2 := by
    have heq : ∫ w, ‖inc w‖ ^ 4 ∂μW = ∫ ξ, ‖ξ‖ ^ 4 ∂euclGaussianMeasure d hn := by
      rw [← hmap_inc, integral_map hinc_m.aemeasurable hc4.measurable.aestronglyMeasurable]
    rw [heq]; exact h4_le
  refine ⟨(h2_μ.const_mul a).add (h4_μ.const_mul b), ?_⟩
  rw [integral_add (h2_μ.const_mul a) (h4_μ.const_mul b), integral_const_mul, integral_const_mul,
    h2_int_eq]
  have hmul4 := mul_le_mul_of_nonneg_left h4_int_le hb
  linarith

end TaylorAndStoppedMoments
end PaperLib.ProbabilityTheory
