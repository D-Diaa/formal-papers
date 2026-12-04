/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.BrownianMotion.SuperBrownianMotion.StoppedPath
public import PaperLib.Probability.SuperBrownianMotion.EuclideanWiener
public import PaperLib.Probability.SuperBrownianMotion.LogLaplacePDE

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Historical Brownian Path Dynamics and Historical Mild Log-Laplace Equations

Develops the stopped Euclidean Brownian path dynamics (`appendContinuousPath`,
`historicalBrownianStoppedLaw`, `historicalBrownianExpect`, Chapman–Kolmogorov Markov semigroup
law `historicalBrownianExpect_semigroup`, ancestral invariance, and terminal heat-semigroup
bridge) and the historical mild log-Laplace equation (`IsHistoricalMildLogLaplaceSolOn`) with
global uniqueness (`eq_of_isHistoricalMildLogLaplaceSolOn`), global existence
(`exists_isHistoricalMildLogLaplaceSolOn`) via monotone shifted-Duhamel iteration, and exact
explicit solutions for ancestral and terminal functionals.
-/

public section

open Filter Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 2. Stopped Historical Brownian Path Dynamics and Historical Mild Log-Laplace Equation -/

section HistoricalBrownian

/-- Concatenating a càdlàg path $z$ stopped at time $\tau$ with the centered continuous increment
$s \mapsto w(s - \tau) - w(0)$ for $s \ge \tau$. -/
@[expose]
def appendContinuousPath {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] (τ : ℝ≥0) (z : SkorokhodSpace E) (w : C(ℝ≥0, E)) :
    SkorokhodSpace E :=
  stopAt τ z + SkorokhodSpace.ofContinuous ⟨fun s ↦ w (s - τ) - w 0, by fun_prop⟩

lemma appendContinuousPath_def {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] (τ : ℝ≥0) (z : SkorokhodSpace E) (w : C(ℝ≥0, E)) :
    appendContinuousPath τ z w =
      stopAt τ z + SkorokhodSpace.ofContinuous ⟨fun s ↦ w (s - τ) - w 0, by fun_prop⟩ := rfl

@[simp, grind =]
lemma appendContinuousPath_apply {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] (τ : ℝ≥0) (z : SkorokhodSpace E) (w : C(ℝ≥0, E)) (s : ℝ≥0) :
    appendContinuousPath τ z w s = z (min s τ) + (w (s - τ) - w 0) := rfl

lemma appendContinuousPath_apply_of_le {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {τ s : ℝ≥0} (hs : s ≤ τ) (z : SkorokhodSpace E) (w : C(ℝ≥0, E)) :
    appendContinuousPath τ z w s = z s := by
  simp [min_eq_left hs, tsub_eq_zero_of_le hs]

lemma appendContinuousPath_apply_of_ge {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {τ s : ℝ≥0} (hs : τ ≤ s) (z : SkorokhodSpace E) (w : C(ℝ≥0, E)) :
    appendContinuousPath τ z w s = z τ + (w (s - τ) - w 0) := by
  simp [min_eq_right hs]

/-- Stopping `appendContinuousPath τ z w` at any time $r \le \tau$ recovers `stopAt r z`. -/
lemma stopAt_appendContinuousPath_of_le {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {r τ : ℝ≥0} (h : r ≤ τ) (z : SkorokhodSpace E) (w : C(ℝ≥0, E)) :
    stopAt r (appendContinuousPath τ z w) = stopAt r z := by
  ext s
  rw [stopAt_apply, appendContinuousPath_apply_of_le ((min_le_right s r).trans h), stopAt_apply]

/-- Stopping `appendContinuousPath τ z w` at $t \ge \tau$ yields a path continuous on
$[\tau, \infty)$. -/
theorem continuousOn_Ici_stopAt_appendContinuousPath {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] {τ t : ℝ≥0} (hτt : τ ≤ t)
    (z : SkorokhodSpace E) (w : C(ℝ≥0, E)) :
    ContinuousOn (stopAt t (appendContinuousPath τ z w)) (Set.Ici τ) := by
  have hcont : Continuous (fun s : ℝ≥0 ↦ z τ + (w (min s t - τ) - w 0)) := by fun_prop
  refine hcont.continuousOn.congr fun s hs ↦ ?_
  rw [stopAt_apply, appendContinuousPath_apply_of_ge (le_min hs hτt)]

/-- Joint Borel measurability of `(t, τ, z, w) ↦ stopAt t (appendContinuousPath τ z w)` on
`ℝ≥0 × ℝ≥0 × SkorokhodSpace E × C(ℝ≥0, E)` for any separable normed space `E`. -/
@[fun_prop]
theorem measurable_stopAt_appendContinuousPath {E : Type*} [NormedAddCommGroup E]
    [SeparableSpace E] [MeasurableSpace E] [BorelSpace E] :
    Measurable (fun p : ℝ≥0 × ℝ≥0 × SkorokhodSpace E × C(ℝ≥0, E) ↦
      stopAt p.1 (appendContinuousPath p.2.1 p.2.2.1 p.2.2.2)) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap _ (inferInstance : MeasurableSpace (SkorokhodSpace E)) ≤ _
  rw [SkorokhodSpace.instMeasurableSpace_eq_cylindricalSigmaAlgebra,
    SkorokhodSpace.cylindricalSigmaAlgebra_def, MeasurableSpace.comap_iSup]
  refine iSup_le fun s ↦ ?_
  rw [MeasurableSpace.comap_comp]
  refine measurable_iff_comap_le.mp ?_
  change Measurable (fun p : ℝ≥0 × ℝ≥0 × SkorokhodSpace E × C(ℝ≥0, E) ↦
    p.2.2.1 (min (min s p.1) p.2.1) + (p.2.2.2 (min s p.1 - p.2.1) - p.2.2.2 0))
  have hm_min1 : Measurable (fun p : ℝ≥0 × ℝ≥0 × SkorokhodSpace E × C(ℝ≥0, E) ↦ min s p.1) :=
    measurable_const.min measurable_fst
  have hm_min2 : Measurable (fun p : ℝ≥0 × ℝ≥0 × SkorokhodSpace E × C(ℝ≥0, E) ↦
      min (min s p.1) p.2.1) := hm_min1.min (measurable_fst.comp measurable_snd)
  have hm_z : Measurable (fun p : ℝ≥0 × ℝ≥0 × SkorokhodSpace E × C(ℝ≥0, E) ↦
      p.2.2.1 (min (min s p.1) p.2.1)) :=
    measurable_uncurry_eval.comp
      (hm_min2.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have hm_sub : Measurable (fun p : ℝ≥0 × ℝ≥0 × SkorokhodSpace E × C(ℝ≥0, E) ↦
      min s p.1 - p.2.1) := hm_min1.sub (measurable_fst.comp measurable_snd)
  have hm_w : Measurable (fun p : ℝ≥0 × ℝ≥0 × SkorokhodSpace E × C(ℝ≥0, E) ↦
      p.2.2.2 (min s p.1 - p.2.1)) :=
    continuous_eval.measurable.comp
      ((measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk hm_sub)
  have hm_w0 : Measurable (fun p : ℝ≥0 × ℝ≥0 × SkorokhodSpace E × C(ℝ≥0, E) ↦ p.2.2.2 0) :=
    (ContinuousMap.measurable_eval 0).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
  exact hm_z.add (hm_w.sub hm_w0)

/-- The stopped historical Brownian transition law $\hat{\mathbb{P}}_{\tau, t, z}$ on
`SkorokhodSpace (EuclideanSpace ℝ (Fin d))`. -/
@[expose]
noncomputable def historicalBrownianStoppedLaw (d : ℕ) (τ t : ℝ≥0)
    (z : SkorokhodSpace (EuclideanSpace ℝ (Fin d))) :
    Measure (SkorokhodSpace (EuclideanSpace ℝ (Fin d))) :=
  (canonicalEuclideanWienerMeasure d).map (fun w ↦ stopAt t (appendContinuousPath τ z w))

lemma historicalBrownianStoppedLaw_def (d : ℕ) (τ t : ℝ≥0)
    (z : SkorokhodSpace (EuclideanSpace ℝ (Fin d))) :
    historicalBrownianStoppedLaw d τ t z =
      (canonicalEuclideanWienerMeasure d).map (fun w ↦ stopAt t (appendContinuousPath τ z w)) :=
  rfl

/-- `historicalBrownianStoppedLaw d τ t z` is a probability measure. -/
instance instIsProbabilityMeasureHistoricalBrownianStoppedLaw (d : ℕ) (τ t : ℝ≥0)
    (z : SkorokhodSpace (EuclideanSpace ℝ (Fin d))) :
    IsProbabilityMeasure (historicalBrownianStoppedLaw d τ t z) := by
  have hm : Measurable (fun w : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦
      stopAt t (appendContinuousPath τ z w)) :=
    measurable_stopAt_appendContinuousPath.comp
      (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-- Expectation operator $\hat{\mathbb{E}}_{\tau, z}[F(W^t)]$ of the stopped historical Brownian
motion on `SkorokhodSpace (EuclideanSpace ℝ (Fin d))`. -/
@[expose]
noncomputable def historicalBrownianExpect (d : ℕ) (τ t : ℝ≥0)
    (F : SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ)
    (z : SkorokhodSpace (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∫ w, F (stopAt t (appendContinuousPath τ z w)) ∂canonicalEuclideanWienerMeasure d

lemma historicalBrownianExpect_def (d : ℕ) (τ t : ℝ≥0)
    (F : SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ)
    (z : SkorokhodSpace (EuclideanSpace ℝ (Fin d))) :
    historicalBrownianExpect d τ t F z =
      ∫ w, F (stopAt t (appendContinuousPath τ z w)) ∂canonicalEuclideanWienerMeasure d := rfl

lemma historicalBrownianExpect_eq_integral_law (d : ℕ) (τ t : ℝ≥0)
    {F : SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ} (hF : Measurable F)
    (z : SkorokhodSpace (EuclideanSpace ℝ (Fin d))) :
    historicalBrownianExpect d τ t F z =
      ∫ y, F y ∂historicalBrownianStoppedLaw d τ t z := by
  have hm : Measurable (fun w : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦
      stopAt t (appendContinuousPath τ z w)) :=
    measurable_stopAt_appendContinuousPath.comp
      (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  rw [historicalBrownianStoppedLaw_def, integral_map hm.aemeasurable hF.aestronglyMeasurable,
    historicalBrownianExpect_def]

/-- At equal times $t = \tau$, `historicalBrownianExpect d τ τ F z = F (stopAt τ z)`. -/
@[simp]
theorem historicalBrownianExpect_self (d : ℕ) (τ : ℝ≥0)
    (F : SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ)
    (z : SkorokhodSpace (EuclideanSpace ℝ (Fin d))) :
    historicalBrownianExpect d τ τ F z = F (stopAt τ z) := by
  rw [historicalBrownianExpect_def]
  simp [stopAt_appendContinuousPath_of_le le_rfl]

/-- For $\tau_0 \le \tau \le t$, any $\tau_0$-ancestral functional $y \mapsto \phi(y^{\tau_0})$ is
invariant under `historicalBrownianExpect d τ t`. -/
theorem historicalBrownianExpect_ancestral (d : ℕ) {τ₀ τ t : ℝ≥0} (h0 : τ₀ ≤ τ) (hτt : τ ≤ t)
    (ϕ : SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ)
    (z : SkorokhodSpace (EuclideanSpace ℝ (Fin d))) :
    historicalBrownianExpect d τ t (fun y ↦ ϕ (stopAt τ₀ y)) z = ϕ (stopAt τ₀ z) := by
  rw [historicalBrownianExpect_def]
  have heq : (fun w : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦
      ϕ (stopAt τ₀ (stopAt t (appendContinuousPath τ z w)))) = fun _ ↦ ϕ (stopAt τ₀ z) := by
    funext w
    rw [stopAt_stopAt, min_eq_right (h0.trans hτt), stopAt_appendContinuousPath_of_le h0]
  rw [heq, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- For $\tau \le t$ and a measurable spatial function $\phi : \mathbb{R}^d \to \mathbb{R}$,
`historicalBrownianExpect d τ t (fun y ↦ ϕ (y t)) z` equals `sbmHeatSemigroup (t - τ) ϕ (z τ)`. -/
theorem historicalBrownianExpect_terminal (d : ℕ) {τ t : ℝ≥0} (hτt : τ ≤ t)
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ} (hϕ : Measurable ϕ)
    (z : SkorokhodSpace (EuclideanSpace ℝ (Fin d))) :
    historicalBrownianExpect d τ t (fun y ↦ ϕ (y t)) z =
      sbmHeatSemigroup ((t : ℝ) - (τ : ℝ)) ϕ (z τ) := by
  rw [historicalBrownianExpect_def]
  have hae0 : ∀ᵐ w ∂canonicalEuclideanWienerMeasure d, w 0 = 0 := by
    have h0 := (isMarkovPathLawFamily_euclideanWienerPathLaw d).ae_eval_zero_eq 0
    rwa [euclideanWienerPathLaw_zero] at h0
  have hcongr :
      ∫ w, ϕ (stopAt t (appendContinuousPath τ z w) t) ∂canonicalEuclideanWienerMeasure d =
        ∫ w, ϕ ((ContinuousMap.const ℝ≥0 (z τ) + w) (t - τ))
          ∂canonicalEuclideanWienerMeasure d := by
    refine integral_congr_ae ?_
    filter_upwards [hae0] with w hw
    simp [stopAt_apply, appendContinuousPath_apply_of_ge hτt, hw]
  rw [hcongr]
  have hadd_meas : Measurable
      (fun w : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ ContinuousMap.const ℝ≥0 (z τ) + w) :=
    (ContinuousMap.continuous_of_continuous_uncurry _
      (continuous_const.add continuous_eval)).measurable
  have hlaw :
      ∫ w, ϕ ((ContinuousMap.const ℝ≥0 (z τ) + w) (t - τ)) ∂canonicalEuclideanWienerMeasure d =
        ∫ ω, ϕ (ω (t - τ)) ∂euclideanWienerPathLaw d (z τ) := by
    rw [euclideanWienerPathLaw_apply,
      integral_map (f := fun ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ ϕ (ω (t - τ)))
        hadd_meas.aemeasurable
        (hϕ.comp (ContinuousMap.measurable_eval (t - τ))).aestronglyMeasurable]
  rw [hlaw]
  rcases eq_or_lt_of_le hτt with rfl | hlt
  · have h0 := (isMarkovPathLawFamily_euclideanWienerPathLaw d).ae_eval_zero_eq (z τ)
    have hcongr0 :
        ∫ ω, ϕ (ω (τ - τ)) ∂euclideanWienerPathLaw d (z τ) =
          ∫ _, ϕ (z τ) ∂euclideanWienerPathLaw d (z τ) := by
      refine integral_congr_ae ?_
      filter_upwards [h0] with ω hω
      simp [hω]
    rw [hcongr0, integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self,
      sbmHeatSemigroup_zero]
  · have hdt_pos : (0 : ℝ≥0) < t - τ := tsub_pos_of_lt hlt
    have hdt_real : (0 : ℝ) < (t : ℝ) - (τ : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt)
    rw [integral_eval_euclideanWienerPathLaw_eq_heatKernel_convolution hdt_pos hϕ (z τ),
      sbmHeatSemigroup_of_pos hdt_real, NNReal.coe_sub hτt, convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    exact (integral_sub_left_eq_self
      (fun y ↦ TauCeti.heatKernel (((t : ℝ) - (τ : ℝ)) / 2) y * ϕ (z τ - y))
      volume (z τ)).symm.trans (by simp [sub_sub_cancel])

private def gluePathEuclidean {d : ℕ} (s : ℝ≥0) (w₁ w₂ : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    C(ℝ≥0, EuclideanSpace ℝ (Fin d)) :=
  ⟨fun r ↦ w₁ (min r s) + (w₂ (r - s) - w₂ 0), by fun_prop⟩

private lemma measurable_uncurry_gluePathEuclidean {d : ℕ} (s : ℝ≥0) :
    Measurable (fun p : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦
      gluePathEuclidean s p.1 p.2) := by
  refine (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun r _ ↦ ?_
  exact ((ContinuousMap.measurable_eval (min r s)).comp measurable_fst).add
    (((ContinuousMap.measurable_eval (r - s)).comp measurable_snd).sub
      ((ContinuousMap.measurable_eval 0).comp measurable_snd))

private lemma map_gluePathEuclidean_canonicalEuclideanWienerMeasure (d : ℕ) (s : ℝ≥0) :
    ((canonicalEuclideanWienerMeasure d).prod (canonicalEuclideanWienerMeasure d)).map
      (fun p ↦ gluePathEuclidean s p.1 p.2) = canonicalEuclideanWienerMeasure d := by
  let μ := Measure.pi (fun _ : Fin d ↦ canonicalWienerMeasure)
  have hm_e : Measurable (euclideanPathOfCoords (d := d)) := measurable_euclideanPathOfCoords d
  have hm_g := measurable_uncurry_gluePathEuclidean (d := d) s
  rw [canonicalEuclideanWienerMeasure_def, Measure.map_prod_map μ μ hm_e hm_e,
    Measure.map_map hm_g (hm_e.prodMap hm_e)]
  let coordGlue : (Fin d → C(ℝ≥0, ℝ)) × (Fin d → C(ℝ≥0, ℝ)) → Fin d → C(ℝ≥0, ℝ) :=
    fun p i ↦ gluePath s (p.1 i) (p.2 i)
  have hcomp :
      (fun p : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦
          gluePathEuclidean s p.1 p.2) ∘
        Prod.map euclideanPathOfCoords euclideanPathOfCoords =
      euclideanPathOfCoords ∘ coordGlue := by ext ⟨f₁, f₂⟩ r i; rfl
  have hm_cg : Measurable coordGlue :=
    measurable_pi_iff.mpr fun i ↦ by
      have h1 : Measurable (fun x : (Fin d → C(ℝ≥0, ℝ)) × (Fin d → C(ℝ≥0, ℝ)) ↦
          (x.1 i, x.2 i)) :=
        ((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd)
      exact (measurable_uncurry_gluePath s).comp h1
  rw [hcomp, ← Measure.map_map hm_e hm_cg]
  congr 1
  refine (Measure.pi_eq fun S hS ↦ ?_).symm
  rw [Measure.map_apply hm_cg (MeasurableSet.univ_pi hS)]
  let swap : (Fin d → C(ℝ≥0, ℝ)) × (Fin d → C(ℝ≥0, ℝ)) → Fin d → C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) :=
    fun p i ↦ (p.1 i, p.2 i)
  have hm_swap : Measurable swap :=
    measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
  have hswap_map : (μ.prod μ).map swap =
      Measure.pi (fun _ : Fin d ↦ canonicalWienerMeasure.prod canonicalWienerMeasure) := by
    let C : Set (Set (Fin d → C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ))) :=
      Set.image2 (fun (A B : Fin d → Set C(ℝ≥0, ℝ)) ↦ Set.univ.pi fun i ↦ A i ×ˢ B i)
        {A | ∀ i, MeasurableSet (A i)} {B | ∀ i, MeasurableSet (B i)}
    have hgen : (inferInstance : MeasurableSpace (Fin d → C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ))) =
        MeasurableSpace.generateFrom C := by
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ ⟨A, hA, B, hB, h⟩ ↦
        h ▸ MeasurableSet.univ_pi fun i ↦ (hA i).prod (hB i))
      have hm_id : @Measurable (Fin d → C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) (Fin d → C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ))
          (MeasurableSpace.generateFrom C) inferInstance id := by
        refine (@measurable_pi_iff (Fin d → C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) _ _
          (MeasurableSpace.generateFrom C) _ _).mpr fun i ↦ ?_
        classical
        have hm1 : @Measurable (Fin d → C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) C(ℝ≥0, ℝ)
            (MeasurableSpace.generateFrom C) inferInstance (fun f ↦ (f i).1) := fun U hU ↦ by
          have heq : (fun f : Fin d → C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) ↦ (f i).1) ⁻¹' U =
              Set.univ.pi fun j ↦ (if j = i then U else Set.univ) ×ˢ Set.univ := by
            ext f; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies,
              Set.mem_prod, and_true]
            exact ⟨fun hf j ↦ by by_cases h : j = i <;> simp [h, hf],
              fun hf ↦ by simpa using hf i⟩
          rw [heq]
          exact MeasurableSpace.measurableSet_generateFrom
            ⟨fun j ↦ if j = i then U else Set.univ,
             fun j ↦ by by_cases h : j = i <;> simp [h, hU],
             fun _ ↦ Set.univ, fun _ ↦ MeasurableSet.univ, rfl⟩
        have hm2 : @Measurable (Fin d → C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) C(ℝ≥0, ℝ)
            (MeasurableSpace.generateFrom C) inferInstance (fun f ↦ (f i).2) := fun V hV ↦ by
          have heq : (fun f : Fin d → C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) ↦ (f i).2) ⁻¹' V =
              Set.univ.pi fun j ↦ Set.univ ×ˢ (if j = i then V else Set.univ) := by
            ext f; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies,
              Set.mem_prod, true_and]
            exact ⟨fun hf j ↦ by by_cases h : j = i <;> simp [h, hf],
              fun hf ↦ by simpa using hf i⟩
          rw [heq]
          exact MeasurableSpace.measurableSet_generateFrom
            ⟨fun _ ↦ Set.univ, fun _ ↦ MeasurableSet.univ,
             fun j ↦ if j = i then V else Set.univ,
             fun j ↦ by by_cases h : j = i <;> simp [h, hV], rfl⟩
        exact hm1.prodMk hm2
      exact fun s hs ↦ hm_id hs
    have hpi_C : IsPiSystem C := by
      rintro _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ _ ⟨A₂, hA₂, B₂, hB₂, rfl⟩ _
      refine ⟨fun i ↦ A₁ i ∩ A₂ i, fun i ↦ (hA₁ i).inter (hA₂ i),
        fun i ↦ B₁ i ∩ B₂ i, fun i ↦ (hB₁ i).inter (hB₂ i), ?_⟩
      ext f
      simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
      exact ⟨fun h ↦ ⟨fun i ↦ ⟨(h i).1.1, (h i).2.1⟩, fun i ↦ ⟨(h i).1.2, (h i).2.2⟩⟩,
        fun ⟨h1, h2⟩ i ↦ ⟨⟨(h1 i).1, (h2 i).1⟩, ⟨(h1 i).2, (h2 i).2⟩⟩⟩
    have hprob1 : IsProbabilityMeasure ((μ.prod μ).map swap) :=
      (Measure.isProbabilityMeasure_map_iff hm_swap.aemeasurable).mpr inferInstance
    refine Measure.ext_of_generateFrom_of_iUnion C (fun _ ↦ Set.univ) hgen hpi_C
      (Set.iUnion_const Set.univ) (fun _ ↦ ⟨fun _ ↦ Set.univ, fun _ ↦ MeasurableSet.univ,
        fun _ ↦ Set.univ, fun _ ↦ MeasurableSet.univ, by ext; simp⟩)
      (fun _ ↦ measure_ne_top _ _) (fun _ ⟨A, hA, B, hB, h⟩ ↦ ?_)
    subst h
    rw [Measure.map_apply hm_swap (MeasurableSet.univ_pi fun i ↦ (hA i).prod (hB i))]
    have hp : swap ⁻¹' (Set.univ.pi fun i ↦ A i ×ˢ B i) = Set.univ.pi A ×ˢ Set.univ.pi B := by
      ext ⟨f₁, f₂⟩; simp [swap, forall_and]
    rw [hp, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (Measure.prod_prod _ _).symm
  have hpre : coordGlue ⁻¹' Set.univ.pi S =
      swap ⁻¹' Set.univ.pi (fun i ↦
        (fun q : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) ↦ gluePath s q.1 q.2) ⁻¹' S i) := by
    ext ⟨f₁, f₂⟩; simp [coordGlue, swap]
  have hmeas_pre : ∀ i : Fin d,
      MeasurableSet ((fun q : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) ↦ gluePath s q.1 q.2) ⁻¹' S i) := fun i ↦
    measurable_uncurry_gluePath s (hS i)
  rw [hpre, ← Measure.map_apply hm_swap (MeasurableSet.univ_pi hmeas_pre), hswap_map,
    Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Measure.map_apply (measurable_uncurry_gluePath s) (hS i),
    map_gluePath_canonicalWienerMeasure s]

private lemma appendContinuousPath_gluePathEuclidean {d : ℕ} {τ r : ℝ≥0} (hτr : τ ≤ r)
    (z : SkorokhodSpace (EuclideanSpace ℝ (Fin d)))
    (w₁ w₂ : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    appendContinuousPath r (stopAt r (appendContinuousPath τ z w₁)) w₂ =
      appendContinuousPath τ z (gluePathEuclidean (r - τ) w₁ w₂) := by
  ext u
  rw [appendContinuousPath_apply, stopAt_apply, min_eq_left (min_le_right u r),
    appendContinuousPath_apply, appendContinuousPath_apply]
  have hmin1 : min (min u r) τ = min u τ := by rw [min_assoc, min_eq_right hτr]
  have hmin2 : min u r - τ = min (u - τ) (r - τ) := by
    rcases le_total u r with hur | hru
    · rw [min_eq_left hur, min_eq_left (tsub_le_tsub_right hur τ)]
    · rw [min_eq_right hru, min_eq_right (tsub_le_tsub_right hru τ)]
  have hsub : u - τ - (r - τ) = u - r := by
    rcases le_total u r with hur | hru
    · rw [tsub_eq_zero_of_le hur, tsub_eq_zero_of_le (tsub_le_tsub_right hur τ)]
    · apply NNReal.coe_injective
      rw [NNReal.coe_sub (tsub_le_tsub_right hru τ), NNReal.coe_sub (hτr.trans hru),
        NNReal.coe_sub hτr, NNReal.coe_sub hru]
      ring
  have h0m : min (0 : ℝ≥0) (r - τ) = 0 := min_eq_left (zero_le : (0 : ℝ≥0) ≤ _)
  have h0s : (0 : ℝ≥0) - (r - τ) = 0 := tsub_eq_zero_of_le (zero_le : (0 : ℝ≥0) ≤ _)
  simp only [gluePathEuclidean, ContinuousMap.coe_mk, hmin1, hmin2, hsub, h0m, h0s]
  abel_nf

/-- **Chapman–Kolmogorov Markov semigroup law** for `historicalBrownianExpect`: for $\tau \le r$,
any $t \in \mathbb{R}_{\ge 0}$, and bounded measurable $F : D(\mathbb{R}_+, \mathbb{R}^d) \to
\mathbb{R}$, $\hat{\mathbb{E}}_{\tau, z}[\hat{\mathbb{E}}_{r, W^r}[F(W^t)]] =
\hat{\mathbb{E}}_{\tau, z}[F(W^t)]$. -/
theorem historicalBrownianExpect_semigroup (d : ℕ) {τ r t : ℝ≥0} (hτr : τ ≤ r)
    {F : SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ} {M : ℝ}
    (hF : Measurable F) (hF_bdd : ∀ y, |F y| ≤ M)
    (z : SkorokhodSpace (EuclideanSpace ℝ (Fin d))) :
    historicalBrownianExpect d τ r (historicalBrownianExpect d r t F) z =
      historicalBrownianExpect d τ t F z := by
  let Φ : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun w ↦ F (stopAt t (appendContinuousPath τ z w))
  have hm_Φ : Measurable Φ :=
    hF.comp (measurable_stopAt_appendContinuousPath.comp
      (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id))))
  have hm_glue := measurable_uncurry_gluePathEuclidean (d := d) (r - τ)
  have hint_prod : Integrable (fun p : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ×
      C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ Φ (gluePathEuclidean (r - τ) p.1 p.2))
      ((canonicalEuclideanWienerMeasure d).prod (canonicalEuclideanWienerMeasure d)) :=
    Integrable.of_bound (hm_Φ.comp hm_glue).aestronglyMeasurable M
      (Eventually.of_forall fun _ ↦ hF_bdd _)
  calc historicalBrownianExpect d τ r (historicalBrownianExpect d r t F) z
      = ∫ w₁, (∫ w₂, Φ (gluePathEuclidean (r - τ) w₁ w₂) ∂canonicalEuclideanWienerMeasure d)
          ∂canonicalEuclideanWienerMeasure d := by
        simp only [historicalBrownianExpect_def, Φ,
          appendContinuousPath_gluePathEuclidean hτr z]
    _ = ∫ p, Φ (gluePathEuclidean (r - τ) p.1 p.2)
          ∂((canonicalEuclideanWienerMeasure d).prod (canonicalEuclideanWienerMeasure d)) :=
        (integral_prod _ hint_prod).symm
    _ = ∫ w, Φ w ∂(((canonicalEuclideanWienerMeasure d).prod
          (canonicalEuclideanWienerMeasure d)).map
            (fun p ↦ gluePathEuclidean (r - τ) p.1 p.2)) :=
        (integral_map hm_glue.aemeasurable hm_Φ.aestronglyMeasurable).symm
    _ = historicalBrownianExpect d τ t F z := by
        rw [map_gluePathEuclidean_canonicalEuclideanWienerMeasure d (r - τ)]; rfl

/-- Joint Borel measurability of `(τ, t, z) ↦ historicalBrownianExpect d τ t (G t) z` for a jointly
measurable parametric functional `G : ℝ≥0 → SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ`. -/
theorem measurable_historicalBrownianExpect_param (d : ℕ)
    {G : ℝ≥0 → SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hG : Measurable (Function.uncurry G)) :
    Measurable (fun p : (ℝ≥0 × ℝ≥0) × SkorokhodSpace (EuclideanSpace ℝ (Fin d)) ↦
      historicalBrownianExpect d p.1.1 p.1.2 (G p.1.2) p.2) := by
  have hcomp : Measurable (fun q : ((ℝ≥0 × ℝ≥0) × SkorokhodSpace (EuclideanSpace ℝ (Fin d))) ×
      C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦
      G q.1.1.2 (stopAt q.1.1.2 (appendContinuousPath q.1.1.1 q.1.2 q.2))) :=
    hG.comp ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_stopAt_appendContinuousPath.comp
        ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))))
  exact hcomp.stronglyMeasurable.integral_prod_right.measurable

private lemma integrable_historicalBrownian_comp {d : ℕ}
    {F : SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ} {B : ℝ}
    (hF : Measurable F) (hB : ∀ y, |F y| ≤ B) (r s : ℝ≥0)
    (z : SkorokhodSpace (EuclideanSpace ℝ (Fin d))) :
    Integrable (fun w ↦ F (stopAt s (appendContinuousPath r z w)))
      (canonicalEuclideanWienerMeasure d) :=
  Integrable.of_bound
    (hF.comp (measurable_stopAt_appendContinuousPath.comp
      (measurable_const.prodMk (measurable_const.prodMk
        (measurable_const.prodMk measurable_id))))).aestronglyMeasurable
    B (Eventually.of_forall fun _ ↦ hB _)

private lemma abs_historicalBrownianExpect_le {d : ℕ}
    {F : SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ} {B : ℝ}
    (hF_bdd : ∀ y, |F y| ≤ B) (r s : ℝ≥0)
    (z : SkorokhodSpace (EuclideanSpace ℝ (Fin d))) :
    |historicalBrownianExpect d r s F z| ≤ B := by
  rw [historicalBrownianExpect_def]
  calc |∫ w, F (stopAt s (appendContinuousPath r z w)) ∂canonicalEuclideanWienerMeasure d|
      ≤ ∫ w, |F (stopAt s (appendContinuousPath r z w))| ∂canonicalEuclideanWienerMeasure d :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _, B ∂canonicalEuclideanWienerMeasure d :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (integrable_const _) (Eventually.of_forall fun _ ↦ hF_bdd _)
    _ = B := by simp [probReal_univ]

private lemma intervalIntegrable_historicalBrownianExpect {d : ℕ}
    {G : ℝ≥0 → SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ} {a b B : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hG : Measurable (Function.uncurry G))
    (hG_bdd : ∀ s : ℝ≥0, a ≤ (s : ℝ) → (s : ℝ) ≤ b → ∀ y, |G s y| ≤ B)
    (r : ℝ≥0) (z : SkorokhodSpace (EuclideanSpace ℝ (Fin d))) :
    IntervalIntegrable (fun s : ℝ ↦
      historicalBrownianExpect d r (Real.toNNReal s) (G (Real.toNNReal s)) z) volume a b := by
  have hm : Measurable (fun s : ℝ ↦
      historicalBrownianExpect d r (Real.toNNReal s) (G (Real.toNNReal s)) z) :=
    (measurable_historicalBrownianExpect_param d hG).comp
      ((measurable_const.prodMk measurable_real_toNNReal).prodMk measurable_const)
  refine IntervalIntegrable.mono_fun (intervalIntegrable_const (c := B))
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
  rw [Set.uIoc_of_le hab] at hs
  have hcoe : ((Real.toNNReal s : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s (ha.trans hs.1.le)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hG_bdd (Real.toNNReal a)
    (by rw [Real.coe_toNNReal a ha]) (by rw [Real.coe_toNNReal a ha]; exact hab)
    (SkorokhodSpace.const 0))
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hB]
  exact abs_historicalBrownianExpect_le
    (fun y ↦ hG_bdd (Real.toNNReal s) (by linarith [hs.1]) (by linarith [hs.2]) y)
    r (Real.toNNReal s) z

/-- **Historical mild log-Laplace equation** on $[\tau_0, t] \times D(\mathbb{R}_+, \mathbb{R}^d)$
for critical binary branching ($\psi(u) = u^2$):
$$V(r, z) + \int_r^t \hat{\mathbb{E}}_{r, z}\bigl[V(s, W^s)^2\bigr]\,\mathrm{d}s
  = \hat{\mathbb{E}}_{r, z}\bigl[F(W^t)\bigr] \qquad (\tau_0 \le r \le t).$$ -/
@[expose]
def IsHistoricalMildLogLaplaceSolOn (d : ℕ) (τ₀ t : ℝ≥0)
    (F : SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ)
    (V : ℝ≥0 → SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ) : Prop :=
  Measurable (Function.uncurry V) ∧
  (∀ r : ℝ≥0, τ₀ ≤ r → r ≤ t → ∀ z, 0 ≤ V r z) ∧
  (∃ K : ℝ, ∀ r : ℝ≥0, τ₀ ≤ r → r ≤ t → ∀ z, V r z ≤ K) ∧
  ∀ r : ℝ≥0, τ₀ ≤ r → r ≤ t → ∀ z,
    V r z + ∫ s in (r : ℝ)..(t : ℝ),
      historicalBrownianExpect d r (Real.toNNReal s) (fun y ↦ V (Real.toNNReal s) y ^ 2) z =
      historicalBrownianExpect d r t F z

lemma isHistoricalMildLogLaplaceSolOn_iff (d : ℕ) (τ₀ t : ℝ≥0)
    (F : SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ)
    (V : ℝ≥0 → SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ) :
    IsHistoricalMildLogLaplaceSolOn d τ₀ t F V ↔
      Measurable (Function.uncurry V) ∧
      (∀ r : ℝ≥0, τ₀ ≤ r → r ≤ t → ∀ z, 0 ≤ V r z) ∧
      (∃ K : ℝ, ∀ r : ℝ≥0, τ₀ ≤ r → r ≤ t → ∀ z, V r z ≤ K) ∧
      ∀ r : ℝ≥0, τ₀ ≤ r → r ≤ t → ∀ z,
        V r z + ∫ s in (r : ℝ)..(t : ℝ),
          historicalBrownianExpect d r (Real.toNNReal s) (fun y ↦ V (Real.toNNReal s) y ^ 2) z =
          historicalBrownianExpect d r t F z := Iff.rfl

private lemma integral_exp_linear_sub (a r t : ℝ) :
    ∫ s in r..t, a * Real.exp (-a * (s - r)) = 1 - Real.exp (-a * (t - r)) := by
  have hderiv : ∀ s ∈ Set.uIcc r t,
      HasDerivAt (fun x ↦ -Real.exp (-a * (x - r))) (a * Real.exp (-a * (s - r))) s :=
    fun s _ ↦ by
      have h1 : HasDerivAt (fun x ↦ -a * (x - r)) (-a) s := by
        simpa using ((hasDerivAt_id s).sub (hasDerivAt_const s r)).const_mul (-a)
      convert h1.exp.neg using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [sub_self, mul_zero, Real.exp_zero]; ring

/-- **Uniqueness** for the historical mild log-Laplace equation on $[\tau_0, t]$. -/
theorem eq_of_isHistoricalMildLogLaplaceSolOn {d : ℕ} {τ₀ t : ℝ≥0}
    {F : SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ}
    {V₁ V₂ : ℝ≥0 → SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hV₁ : IsHistoricalMildLogLaplaceSolOn d τ₀ t F V₁)
    (hV₂ : IsHistoricalMildLogLaplaceSolOn d τ₀ t F V₂)
    {r : ℝ≥0} (hr0 : τ₀ ≤ r) (hrt : r ≤ t)
    (z : SkorokhodSpace (EuclideanSpace ℝ (Fin d))) :
    V₁ r z = V₂ r z := by
  obtain ⟨K₁, hK₁⟩ := hV₁.2.2.1
  obtain ⟨K₂, hK₂⟩ := hV₂.2.2.1
  let K : ℝ := max (max K₁ K₂) 0
  have hK_nn : 0 ≤ K := le_max_right _ _
  have hV₁_le : ∀ u, τ₀ ≤ u → u ≤ t → ∀ y, 0 ≤ V₁ u y ∧ V₁ u y ≤ K := fun u h1 h2 y ↦
    ⟨hV₁.2.1 u h1 h2 y, (hK₁ u h1 h2 y).trans ((le_max_left K₁ K₂).trans (le_max_left _ 0))⟩
  have hV₂_le : ∀ u, τ₀ ≤ u → u ≤ t → ∀ y, 0 ≤ V₂ u y ∧ V₂ u y ≤ K := fun u h1 h2 y ↦
    ⟨hV₂.2.1 u h1 h2 y, (hK₂ u h1 h2 y).trans ((le_max_right K₁ K₂).trans (le_max_left _ 0))⟩
  let lam : ℝ := 4 * K + 1
  have hlam : 0 < lam := by positivity
  let S : Set ℝ := {x | ∃ (u : ℝ≥0) (y : SkorokhodSpace (EuclideanSpace ℝ (Fin d))),
      τ₀ ≤ u ∧ u ≤ t ∧ x = Real.exp (-lam * ((t : ℝ) - (u : ℝ))) * |V₁ u y - V₂ u y|}
  have hS_ne : S.Nonempty := ⟨_, r, z, hr0, hrt, rfl⟩
  have hS_bdd : BddAbove S := ⟨2 * K, by
    rintro _ ⟨u, y, hu0, hut, rfl⟩
    have hexp : Real.exp (-lam * ((t : ℝ) - (u : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hut)))
    have hdiff : |V₁ u y - V₂ u y| ≤ 2 * K := by
      rw [abs_le]; constructor <;> linarith [hV₁_le u hu0 hut y, hV₂_le u hu0 hut y]
    exact (mul_le_mul hexp hdiff (abs_nonneg _) zero_le_one).trans_eq (one_mul _)⟩
  let D : ℝ := sSup S
  have hD_nn : 0 ≤ D := le_trans (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
    (le_csSup hS_bdd ⟨r, z, hr0, hrt, rfl⟩)
  have hD_le : D ≤ (1 / 2) * D := by
    refine csSup_le hS_ne ?_
    rintro _ ⟨u, y, hu0, hut, rfl⟩
    have hle_ut : (u : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hut
    have hi1 : IntervalIntegrable (fun s : ℝ ↦
        historicalBrownianExpect d u (Real.toNNReal s) (fun w ↦ V₁ (Real.toNNReal s) w ^ 2) y)
        volume (u : ℝ) (t : ℝ) :=
      intervalIntegrable_historicalBrownianExpect (G := fun s w ↦ V₁ s w ^ 2) (B := K ^ 2)
        (NNReal.coe_nonneg u) hle_ut (hV₁.1.pow_const 2) (fun s hs1 hs2 w ↦ by
          have hb := hV₁_le s (hu0.trans (NNReal.coe_le_coe.mp hs1)) (NNReal.coe_le_coe.mp hs2) w
          rw [abs_of_nonneg (sq_nonneg _)]; nlinarith) u y
    have hi2 : IntervalIntegrable (fun s : ℝ ↦
        historicalBrownianExpect d u (Real.toNNReal s) (fun w ↦ V₂ (Real.toNNReal s) w ^ 2) y)
        volume (u : ℝ) (t : ℝ) :=
      intervalIntegrable_historicalBrownianExpect (G := fun s w ↦ V₂ s w ^ 2) (B := K ^ 2)
        (NNReal.coe_nonneg u) hle_ut (hV₂.1.pow_const 2) (fun s hs1 hs2 w ↦ by
          have hb := hV₂_le s (hu0.trans (NNReal.coe_le_coe.mp hs1)) (NNReal.coe_le_coe.mp hs2) w
          rw [abs_of_nonneg (sq_nonneg _)]; nlinarith) u y
    have hsub : V₁ u y - V₂ u y = -(∫ s in (u : ℝ)..(t : ℝ),
        (historicalBrownianExpect d u (Real.toNNReal s) (fun w ↦ V₁ (Real.toNNReal s) w ^ 2) y -
         historicalBrownianExpect d u (Real.toNNReal s)
           (fun w ↦ V₂ (Real.toNNReal s) w ^ 2) y)) := by
      rw [intervalIntegral.integral_sub hi1 hi2]
      linarith [hV₁.2.2.2 u hu0 hut y, hV₂.2.2.2 u hu0 hut y]
    have habs : |V₁ u y - V₂ u y| ≤
        ∫ s in (u : ℝ)..(t : ℝ), 2 * K * D * Real.exp (lam * ((t : ℝ) - s)) := by
      rw [hsub, abs_neg]
      refine (intervalIntegral.abs_integral_le_integral_abs hle_ut).trans
        (intervalIntegral.integral_mono_on hle_ut (hi1.sub hi2).abs
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs ↦ ?_)
      have hcoe : ((Real.toNNReal s : ℝ≥0) : ℝ) = s :=
        Real.coe_toNNReal s ((NNReal.coe_nonneg u).trans hs.1)
      have hs0 : τ₀ ≤ Real.toNNReal s := hu0.trans (NNReal.coe_le_coe.mp (by linarith [hs.1]))
      have hst : Real.toNNReal s ≤ t := NNReal.coe_le_coe.mp (by linarith [hs.2])
      have hm1 : Measurable (V₁ (Real.toNNReal s)) :=
        hV₁.1.comp (measurable_const.prodMk measurable_id)
      have hm2 : Measurable (V₂ (Real.toNNReal s)) :=
        hV₂.1.comp (measurable_const.prodMk measurable_id)
      have hint1 := integrable_historicalBrownian_comp (d := d) (B := K ^ 2) (hm1.pow_const 2)
        (fun w ↦ by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [hV₁_le _ hs0 hst w])
        u (Real.toNNReal s) y
      have hint2 := integrable_historicalBrownian_comp (d := d) (B := K ^ 2) (hm2.pow_const 2)
        (fun w ↦ by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [hV₂_le _ hs0 hst w])
        u (Real.toNNReal s) y
      rw [historicalBrownianExpect_def, historicalBrownianExpect_def, ← integral_sub hint1 hint2]
      refine abs_integral_le_integral_abs.trans ?_
      calc ∫ w, |V₁ (Real.toNNReal s) (stopAt (Real.toNNReal s) (appendContinuousPath u y w)) ^ 2 -
            V₂ (Real.toNNReal s) (stopAt (Real.toNNReal s) (appendContinuousPath u y w)) ^ 2|
            ∂canonicalEuclideanWienerMeasure d
          ≤ ∫ _, 2 * K * D * Real.exp (lam * ((t : ℝ) - s)) ∂canonicalEuclideanWienerMeasure d := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (integrable_const _) (Eventually.of_forall fun w ↦ ?_)
            set p := stopAt (Real.toNNReal s) (appendContinuousPath u y w)
            have hsq : V₁ (Real.toNNReal s) p ^ 2 - V₂ (Real.toNNReal s) p ^ 2 =
                (V₁ (Real.toNNReal s) p + V₂ (Real.toNNReal s) p) *
                  (V₁ (Real.toNNReal s) p - V₂ (Real.toNNReal s) p) := by ring
            have hsum : |V₁ (Real.toNNReal s) p + V₂ (Real.toNNReal s) p| ≤ 2 * K := by
              rw [abs_of_nonneg (by linarith [hV₁_le _ hs0 hst p, hV₂_le _ hs0 hst p])]
              linarith [hV₁_le _ hs0 hst p, hV₂_le _ hs0 hst p]
            have hD_pt : |V₁ (Real.toNNReal s) p - V₂ (Real.toNNReal s) p| ≤
                D * Real.exp (lam * ((t : ℝ) - s)) := by
              have hmem : Real.exp (-lam * ((t : ℝ) - s)) *
                  |V₁ (Real.toNNReal s) p - V₂ (Real.toNNReal s) p| ≤ D := by
                simpa [hcoe] using le_csSup hS_bdd ⟨Real.toNNReal s, p, hs0, hst, rfl⟩
              have hmul := mul_le_mul_of_nonneg_right hmem (Real.exp_pos (lam * ((t : ℝ) - s))).le
              calc |V₁ (Real.toNNReal s) p - V₂ (Real.toNNReal s) p|
                  = (Real.exp (-lam * ((t : ℝ) - s)) *
                      |V₁ (Real.toNNReal s) p - V₂ (Real.toNNReal s) p|) *
                      Real.exp (lam * ((t : ℝ) - s)) := by
                    rw [mul_right_comm, ← Real.exp_add]; simp
                _ ≤ D * Real.exp (lam * ((t : ℝ) - s)) := hmul
            change |V₁ (Real.toNNReal s) p ^ 2 - V₂ (Real.toNNReal s) p ^ 2| ≤ _
            rw [hsq, abs_mul]
            exact (mul_le_mul hsum hD_pt (abs_nonneg _) (by positivity)).trans_eq (by ring)
        _ = 2 * K * D * Real.exp (lam * ((t : ℝ) - s)) := by simp [probReal_univ]
    have hmul_exp :
        Real.exp (-lam * ((t : ℝ) - (u : ℝ))) *
          ∫ s in (u : ℝ)..(t : ℝ), 2 * K * D * Real.exp (lam * ((t : ℝ) - s)) =
          (2 * K / lam) * D * (1 - Real.exp (-lam * ((t : ℝ) - (u : ℝ)))) := by
      rw [← intervalIntegral.integral_const_mul]
      have hcongr : EqOn (fun s ↦ Real.exp (-lam * ((t : ℝ) - (u : ℝ))) *
          (2 * K * D * Real.exp (lam * ((t : ℝ) - s))))
          (fun s ↦ (2 * K / lam) * D * (lam * Real.exp (-lam * (s - (u : ℝ)))))
          (Set.uIcc (u : ℝ) (t : ℝ)) := fun s _ ↦ by
        have hexp : Real.exp (-lam * ((t : ℝ) - (u : ℝ))) * Real.exp (lam * ((t : ℝ) - s)) =
            Real.exp (-lam * (s - (u : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (-lam * ((t : ℝ) - (u : ℝ))) * (2 * K * D * Real.exp (lam * ((t : ℝ) - s)))
            = (2 * K / lam) * D * (lam * (Real.exp (-lam * ((t : ℝ) - (u : ℝ))) *
                Real.exp (lam * ((t : ℝ) - s)))) := by
              field_simp [hlam.ne']
          _ = (2 * K / lam) * D * (lam * Real.exp (-lam * (s - (u : ℝ)))) := by rw [hexp]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
        integral_exp_linear_sub]
    calc Real.exp (-lam * ((t : ℝ) - (u : ℝ))) * |V₁ u y - V₂ u y|
        ≤ (2 * K / lam) * D * (1 - Real.exp (-lam * ((t : ℝ) - (u : ℝ)))) :=
          (mul_le_mul_of_nonneg_left habs (Real.exp_pos _).le).trans_eq hmul_exp
      _ ≤ (1 / 2) * D * 1 := by
          have hfrac : 2 * K / lam ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hlam zero_lt_two]; dsimp only [lam]; linarith
          have h1 : 1 - Real.exp (-lam * ((t : ℝ) - (u : ℝ))) ≤ 1 := by
            linarith [Real.exp_pos (-lam * ((t : ℝ) - (u : ℝ)))]
          have h2 : 0 ≤ 1 - Real.exp (-lam * ((t : ℝ) - (u : ℝ))) := by
            linarith [Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) (sub_nonneg.mpr hle_ut))]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hfrac hD_nn) h1 h2 (by positivity)
      _ = (1 / 2) * D := mul_one _
  have hD0 : D = 0 := le_antisymm (by linarith) hD_nn
  have hpt : Real.exp (-lam * ((t : ℝ) - (r : ℝ))) * |V₁ r z - V₂ r z| ≤ 0 :=
    hD0 ▸ le_csSup hS_bdd ⟨r, z, hr0, hrt, rfl⟩
  exact sub_eq_zero.mp (abs_nonpos_iff.mp
    (by nlinarith [Real.exp_pos (-lam * ((t : ℝ) - (r : ℝ)))]))

/-- **Exact explicit solution** of the historical mild log-Laplace equation for any
$\tau_0$-ancestral bounded nonnegative Borel functional $F(y) = \phi(y^{\tau_0})$. -/
theorem isHistoricalMildLogLaplaceSolOn_ancestral {d : ℕ} {τ₀ t : ℝ≥0}
    {M : ℝ} {ϕ : SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hϕ_m : Measurable ϕ) (hϕ_b : ∀ y, 0 ≤ ϕ y ∧ ϕ y ≤ M) :
    IsHistoricalMildLogLaplaceSolOn d τ₀ t (fun y ↦ ϕ (stopAt τ₀ y))
      (fun r z ↦ ϕ (stopAt τ₀ z) / (1 + ((t : ℝ) - (r : ℝ)) * ϕ (stopAt τ₀ z))) := by
  have hm_ϕ : Measurable (fun p : ℝ≥0 × SkorokhodSpace (EuclideanSpace ℝ (Fin d)) ↦
      ϕ (stopAt τ₀ p.2)) := (hϕ_m.comp (measurable_stopAt τ₀)).comp measurable_snd
  refine ⟨hm_ϕ.div (measurable_const.add
    ((measurable_const.sub (NNReal.continuous_coe.measurable.comp measurable_fst)).mul hm_ϕ)),
    fun r _ hrt z ↦ div_nonneg (hϕ_b (stopAt τ₀ z)).1
      (by nlinarith [sub_nonneg.mpr (NNReal.coe_le_coe.mpr hrt), (hϕ_b (stopAt τ₀ z)).1]),
    ⟨max M 0, fun r _ hrt z ↦ (div_le_self (hϕ_b (stopAt τ₀ z)).1
      (by nlinarith [sub_nonneg.mpr (NNReal.coe_le_coe.mpr hrt), (hϕ_b (stopAt τ₀ z)).1])).trans
      ((hϕ_b (stopAt τ₀ z)).2.trans (le_max_left M 0))⟩, ?_⟩
  · intro r hr0 hrt z
    rw [historicalBrownianExpect_ancestral d hr0 hrt ϕ z]
    set a : ℝ := ϕ (stopAt τ₀ z)
    have ha : 0 ≤ a := (hϕ_b (stopAt τ₀ z)).1
    have hcongr : EqOn (fun s : ℝ ↦
        historicalBrownianExpect d r (Real.toNNReal s)
          (fun y ↦ (ϕ (stopAt τ₀ y) / (1 + ((t : ℝ) - ((Real.toNNReal s : ℝ≥0) : ℝ)) *
            ϕ (stopAt τ₀ y))) ^ 2) z)
        (fun s : ℝ ↦ a ^ 2 / (1 + ((t : ℝ) - s) * a) ^ 2) (Set.uIcc (r : ℝ) (t : ℝ)) := by
      intro s hs
      rw [Set.uIcc_of_le (NNReal.coe_le_coe.mpr hrt)] at hs
      have hcoe : ((Real.toNNReal s : ℝ≥0) : ℝ) = s :=
        Real.coe_toNNReal s ((NNReal.coe_nonneg r).trans hs.1)
      have hrs : r ≤ Real.toNNReal s := NNReal.coe_le_coe.mp (by linarith [hs.1])
      have hexp := historicalBrownianExpect_ancestral d hr0 hrs
        (fun y ↦ (ϕ y / (1 + ((t : ℝ) - ((Real.toNNReal s : ℝ≥0) : ℝ)) * ϕ y)) ^ 2) z
      dsimp only
      rw [show (fun y ↦ (ϕ (stopAt τ₀ y) / (1 + ((t : ℝ) - ((Real.toNNReal s : ℝ≥0) : ℝ)) *
            ϕ (stopAt τ₀ y))) ^ 2) =
          fun y ↦ (fun w ↦ (ϕ w / (1 + ((t : ℝ) - ((Real.toNNReal s : ℝ≥0) : ℝ)) * ϕ w)) ^ 2)
            (stopAt τ₀ y) from rfl, hexp, hcoe, div_pow]
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ s ∈ Set.uIcc (r : ℝ) (t : ℝ),
        HasDerivAt (fun x ↦ a / (1 + ((t : ℝ) - x) * a))
          (a ^ 2 / (1 + ((t : ℝ) - s) * a) ^ 2) s := by
      intro s hs
      rw [Set.uIcc_of_le (NNReal.coe_le_coe.mpr hrt)] at hs
      have hden_pos : 0 < 1 + ((t : ℝ) - s) * a := by nlinarith [hs.2]
      have hd1 : HasDerivAt (fun x ↦ 1 + ((t : ℝ) - x) * a) (-a) s := by
        simpa using (((hasDerivAt_const s (t : ℝ)).sub (hasDerivAt_id s)).mul_const a).const_add 1
      convert (hasDerivAt_const s a).div hd1 hden_pos.ne' using 1
      field_simp [hden_pos.ne']; ring
    have hcont : ContinuousOn (fun s : ℝ ↦ a ^ 2 / (1 + ((t : ℝ) - s) * a) ^ 2)
        (Set.uIcc (r : ℝ) (t : ℝ)) :=
      ContinuousOn.div continuousOn_const
        ((continuousOn_const.add ((continuousOn_const.sub continuousOn_id).mul
          continuousOn_const)).pow 2) fun s hs ↦ by
        rw [Set.uIcc_of_le (NNReal.coe_le_coe.mpr hrt)] at hs
        exact pow_ne_zero 2 (by nlinarith [hs.2])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    simp only [sub_self, zero_mul, add_zero, div_one]; ring

/-- **Exact explicit solution** of the historical mild log-Laplace equation for any terminal spatial
bounded nonnegative Borel functional $F(y) = \phi(y(t))$. -/
theorem isHistoricalMildLogLaplaceSolOn_terminal {d : ℕ} {τ₀ t : ℝ≥0}
    {M : ℝ} {ϕ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hϕ_m : Measurable ϕ) (hϕ_b : ∀ x, 0 ≤ ϕ x ∧ ϕ x ≤ M) :
    IsHistoricalMildLogLaplaceSolOn d τ₀ t (fun y ↦ ϕ (y t))
      (fun r z ↦ logLaplaceSol ϕ ((t : ℝ) - (r : ℝ)) (z r)) := by
  have hϕ_nn : ∀ x, 0 ≤ ϕ x := fun x ↦ (hϕ_b x).1
  have hϕ_le : ∀ x, ϕ x ≤ M := fun x ↦ (hϕ_b x).2
  have hsol := isMildLogLaplaceSol_logLaplaceSol hϕ_m hϕ_nn hϕ_le
  refine ⟨hsol.1.comp ((measurable_const.sub
    (NNReal.continuous_coe.measurable.comp measurable_fst)).prodMk measurable_uncurry_eval),
    fun r _ hrt z ↦ logLaplaceSol_nonneg hϕ_m hϕ_nn hϕ_le
      (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hrt)) (z r),
    ⟨max M 0, fun r _ hrt z ↦ (logLaplaceSol_le hϕ_m hϕ_nn hϕ_le
      (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hrt)) (z r)).trans (le_max_left M 0)⟩,
    fun r _ hrt z ↦ ?_⟩
  have hdt : 0 ≤ (t : ℝ) - (r : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hrt)
  rw [historicalBrownianExpect_terminal d hrt hϕ_m z]
  have hcongr : EqOn (fun s : ℝ ↦
      historicalBrownianExpect d r (Real.toNNReal s)
        (fun y ↦ logLaplaceSol ϕ ((t : ℝ) - ((Real.toNNReal s : ℝ≥0) : ℝ))
          (y (Real.toNNReal s)) ^ 2) z)
      (fun s : ℝ ↦ sbmHeatSemigroup (s - (r : ℝ))
        (fun x ↦ logLaplaceSol ϕ ((t : ℝ) - s) x ^ 2) (z r)) (Set.uIcc (r : ℝ) (t : ℝ)) := by
    intro s hs
    rw [Set.uIcc_of_le (NNReal.coe_le_coe.mpr hrt)] at hs
    have hcoe : ((Real.toNNReal s : ℝ≥0) : ℝ) = s :=
      Real.coe_toNNReal s ((NNReal.coe_nonneg r).trans hs.1)
    have hrs : r ≤ Real.toNNReal s := NNReal.coe_le_coe.mp (by linarith [hs.1])
    have hm_s : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        logLaplaceSol ϕ ((t : ℝ) - ((Real.toNNReal s : ℝ≥0) : ℝ)) x ^ 2) :=
      (hsol.1.comp (measurable_const.prodMk measurable_id)).pow_const 2
    dsimp only; rw [historicalBrownianExpect_terminal d hrs hm_s z, hcoe]
  rw [intervalIntegral.integral_congr hcongr]
  have hchg :
      ∫ s in (r : ℝ)..(t : ℝ), sbmHeatSemigroup (s - (r : ℝ))
        (fun x ↦ logLaplaceSol ϕ ((t : ℝ) - s) x ^ 2) (z r) =
      ∫ u in (0 : ℝ)..((t : ℝ) - (r : ℝ)), sbmHeatSemigroup (((t : ℝ) - (r : ℝ)) - u)
        (fun x ↦ logLaplaceSol ϕ u x ^ 2) (z r) := by
    have h1 := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ sbmHeatSemigroup (((t : ℝ) - (r : ℝ)) - u)
        (fun x ↦ logLaplaceSol ϕ u x ^ 2) (z r)) (t : ℝ) (a := (r : ℝ)) (b := (t : ℝ))
    simp only [sub_self] at h1
    convert h1 using 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [show (t : ℝ) - (r : ℝ) - ((t : ℝ) - s) = s - (r : ℝ) by ring]
  rw [hchg]
  exact logLaplaceSol_eq hϕ_m hϕ_nn hϕ_le hdt (z r)

private noncomputable def historicalShiftedDuhamel (d : ℕ) (t : ℝ≥0) (α : ℝ)
    (F : SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ)
    (V : ℝ≥0 → SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ)
    (r : ℝ≥0) (z : SkorokhodSpace (EuclideanSpace ℝ (Fin d))) : ℝ :=
  Real.exp (-α * ((t : ℝ) - (r : ℝ))) * historicalBrownianExpect d r t F z +
    ∫ s in (r : ℝ)..(t : ℝ), Real.exp (-α * (s - (r : ℝ))) *
      historicalBrownianExpect d r (Real.toNNReal s)
        (fun y ↦ α * V (Real.toNNReal s) y - V (Real.toNNReal s) y ^ 2) z

private lemma measurable_intervalIntegral_nnreal {α : Type*} [MeasurableSpace α]
    (t : ℝ≥0) {K : α → ℝ → ℝ} (hK : Measurable (Function.uncurry K))
    {f : α → ℝ≥0} (hf : Measurable f) :
    Measurable (fun a ↦ ∫ s in (f a : ℝ)..(t : ℝ), K a s) := by
  have heq : (fun a ↦ ∫ s in (f a : ℝ)..(t : ℝ), K a s) = fun a ↦
      if f a ≤ t then ∫ u in (0 : ℝ)..max ((t : ℝ) - (f a : ℝ)) 0, K a ((f a : ℝ) + u)
      else -(∫ u in (0 : ℝ)..max ((f a : ℝ) - (t : ℝ)) 0, K a ((t : ℝ) + u)) := by
    ext a
    by_cases h : f a ≤ t
    · have hle : (f a : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr h
      simp only [h, ↓reduceIte, max_eq_left (sub_nonneg.mpr hle)]
      rw [intervalIntegral.integral_comp_add_left]
      simp
    · have hlt : (t : ℝ) < (f a : ℝ) := NNReal.coe_lt_coe.mpr (not_le.mp h)
      simp only [h, ↓reduceIte, max_eq_left (sub_nonneg.mpr hlt.le)]
      rw [intervalIntegral.integral_comp_add_left, add_zero, add_sub_cancel,
        intervalIntegral.integral_symm]
  rw [heq]
  have hfR : Measurable (fun a ↦ (f a : ℝ)) := NNReal.continuous_coe.measurable.comp hf
  refine Measurable.ite (measurableSet_le hf measurable_const) ?_ ?_
  · refine measurable_intervalIntegral_zero ((measurable_const.sub hfR).max measurable_const)
      (fun _ ↦ le_max_right _ _) ?_
    exact hK.comp (measurable_fst.prodMk ((hfR.comp measurable_fst).add measurable_snd))
  · refine (measurable_intervalIntegral_zero ((hfR.sub measurable_const).max measurable_const)
      (fun _ ↦ le_max_right _ _) ?_).neg
    exact hK.comp (measurable_fst.prodMk (measurable_const.add measurable_snd))

private lemma integral_triangle_exp_fubini {a b α B : ℝ} (hab : a ≤ b) (hα : 0 < α) (hB : 0 ≤ B)
    {q : ℝ → ℝ} (hq_m : Measurable q) (hq_b : ∀ u ∈ Set.Icc a b, |q u| ≤ B) :
    (∫ s in a..b, α * Real.exp (-α * (s - a)) * ∫ u in s..b, q u) =
      ∫ u in a..b, (1 - Real.exp (-α * (u - a))) * q u := by
  let g : ℝ × ℝ → ℝ := fun p ↦
    if p.1 < p.2 then α * Real.exp (-α * (p.1 - a)) * q p.2 else 0
  have hg_m : Measurable g :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (((measurable_const.mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_fst.sub measurable_const))))).mul
        (hq_m.comp measurable_snd)) measurable_const
  have hg_int : Integrable g
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc a b))) := by
    refine Integrable.of_bound hg_m.aestronglyMeasurable (α * B) ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)]
      with ⟨s, u⟩ ⟨hs, hu⟩
    dsimp only [g]
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hα, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-α * (s - a)) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hs.1.le))
      calc α * Real.exp (-α * (s - a)) * |q u|
          ≤ α * 1 * B := mul_le_mul (mul_le_mul_of_nonneg_left hexp hα.le)
            (hq_b u ⟨hu.1.le, hu.2⟩) (abs_nonneg _) (by positivity)
        _ = α * B := by ring
    · rw [norm_zero]; positivity
  have hLHS : (∫ s in a..b, α * Real.exp (-α * (s - a)) * ∫ u in s..b, q u) =
      ∫ s in Set.Ioc a b, ∫ u in Set.Ioc a b, g (s, u) := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [intervalIntegral.integral_of_le hs.2, ← integral_const_mul,
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    congr 1; ext u
    dsimp only [g]
    by_cases h1 : u ∈ Set.Ioc s b
    · have h2 : u ∈ Set.Ioc a b := ⟨hs.1.trans h1.1, h1.2⟩
      simp [h1, h2, h1.1]
    · by_cases h2 : u ∈ Set.Ioc a b
      · have hnot : ¬ s < u := fun hsu ↦ h1 ⟨hsu, h2.2⟩
        simp [h1, h2, hnot]
      · simp [h1, h2]
  have hRHS : (∫ u in a..b, (1 - Real.exp (-α * (u - a))) * q u) =
      ∫ u in Set.Ioc a b, ∫ s in Set.Ioc a b, g (s, u) := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [← integral_exp_linear_sub α a u, intervalIntegral.integral_of_le hu.1.le,
      ← integral_mul_const, ← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioc]
    have hae : (Set.Ioc a u).indicator (fun s ↦ α * Real.exp (-α * (s - a)) * q u) =ᵐ[volume]
        (Set.Ioc a b).indicator (fun s ↦ g (s, u)) := by
      have hne : ∀ᵐ s ∂volume, s ≠ u := by
        rw [ae_iff]; simp
      filter_upwards [hne] with s hsu
      dsimp only [g]
      by_cases h1 : s ∈ Set.Ioc a u
      · have h2 : s ∈ Set.Ioc a b := ⟨h1.1, h1.2.trans hu.2⟩
        have hlt : s < u := lt_of_le_of_ne h1.2 hsu
        simp [h1, h2, hlt]
      · by_cases h2 : s ∈ Set.Ioc a b
        · have hnot : ¬ s < u := fun hlt ↦ h1 ⟨h2.1, hlt.le⟩
          simp [h1, h2, hnot]
        · simp [h1, h2]
    exact integral_congr_ae hae
  rw [hLHS, hRHS]
  exact integral_integral_swap hg_int

private noncomputable def historicalDuhamelSeq (d : ℕ) (t : ℝ≥0) (α : ℝ)
    (F : SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ) :
    ℕ → ℝ≥0 → SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ
  | 0, _, _ => 0
  | n + 1, r, z => historicalShiftedDuhamel d t α F (historicalDuhamelSeq d t α F n) r z

private lemma historicalDuhamelSeq_zero (d : ℕ) (t : ℝ≥0) (α : ℝ)
    (F : SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ) (r : ℝ≥0)
    (z : SkorokhodSpace (EuclideanSpace ℝ (Fin d))) :
    historicalDuhamelSeq d t α F 0 r z = 0 := rfl

private lemma historicalDuhamelSeq_succ (d : ℕ) (t : ℝ≥0) (α : ℝ)
    (F : SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ) (n : ℕ) (r : ℝ≥0)
    (z : SkorokhodSpace (EuclideanSpace ℝ (Fin d))) :
    historicalDuhamelSeq d t α F (n + 1) r z =
      historicalShiftedDuhamel d t α F (historicalDuhamelSeq d t α F n) r z := rfl

/-- **Global existence** of a solution to the historical mild log-Laplace equation on $[\tau_0, t]$
for every bounded nonnegative Borel functional $F : D(\mathbb{R}_+, \mathbb{R}^d) \to [0, M]$. -/
theorem exists_isHistoricalMildLogLaplaceSolOn {d : ℕ} (τ₀ t : ℝ≥0)
    {M : ℝ} {F : SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hF_m : Measurable F) (hF_b : ∀ y, 0 ≤ F y ∧ F y ≤ M) :
    ∃ V : ℝ≥0 → SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ,
      IsHistoricalMildLogLaplaceSolOn d τ₀ t F V := by
  let M' : ℝ := max M 0
  have hM' : 0 ≤ M' := le_max_right M 0
  let α : ℝ := 2 * M' + 1
  have hα : 0 < α := by positivity
  have hF_nn : ∀ y, 0 ≤ F y := fun y ↦ (hF_b y).1
  have hF_le : ∀ y, F y ≤ M' := fun y ↦ (hF_b y).2.trans (le_max_left M 0)
  have hF_abs : ∀ y, |F y| ≤ M' := fun y ↦ by rw [abs_of_nonneg (hF_nn y)]; exact hF_le y
  let seq := historicalDuhamelSeq d t α F
  have h_step_meas : ∀ V : ℝ≥0 → SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ,
      Measurable (Function.uncurry V) →
      Measurable (Function.uncurry (historicalShiftedDuhamel d t α F V)) := fun V hV ↦ by
    have hm1 : Measurable (fun p : ℝ≥0 × SkorokhodSpace (EuclideanSpace ℝ (Fin d)) ↦
        Real.exp (-α * ((t : ℝ) - (p.1 : ℝ))) * historicalBrownianExpect d p.1 t F p.2) :=
      (Real.continuous_exp.measurable.comp (measurable_const.mul
        (measurable_const.sub (NNReal.continuous_coe.measurable.comp measurable_fst)))).mul
        ((measurable_historicalBrownianExpect_param d (G := fun _ y ↦ F y)
          (hF_m.comp measurable_snd)).comp
            ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
    have hG_m : Measurable (Function.uncurry (fun s y ↦ α * V s y - V s y ^ 2)) :=
      (measurable_const.mul hV).sub (hV.pow_const 2)
    have hK_m : Measurable (Function.uncurry
        (fun (p : ℝ≥0 × SkorokhodSpace (EuclideanSpace ℝ (Fin d))) (s : ℝ) ↦
          Real.exp (-α * (s - (p.1 : ℝ))) *
            historicalBrownianExpect d p.1 (Real.toNNReal s)
              (fun y ↦ α * V (Real.toNNReal s) y - V (Real.toNNReal s) y ^ 2) p.2)) :=
      (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_snd.sub
        (NNReal.continuous_coe.measurable.comp (measurable_fst.comp measurable_fst))))).mul
        ((measurable_historicalBrownianExpect_param d
            (G := fun s y ↦ α * V s y - V s y ^ 2) hG_m).comp
          (((measurable_fst.comp measurable_fst).prodMk
            (measurable_real_toNNReal.comp measurable_snd)).prodMk
            (measurable_snd.comp measurable_fst)))
    exact hm1.add (measurable_intervalIntegral_nnreal t hK_m measurable_fst)
  have hseq_m : ∀ n : ℕ, Measurable (Function.uncurry (seq n)) := fun n ↦ by
    induction n with
    | zero => exact measurable_const
    | succ n ih => exact h_step_meas (seq n) ih
  have hseq_b : ∀ n : ℕ, ∀ r ≤ t, ∀ z, 0 ≤ seq n r z ∧ seq n r z ≤ M' := by
    intro n
    induction n with
    | zero => intro _ _ _; exact ⟨le_rfl, hM'⟩
    | succ n ih =>
      intro r hrt z
      have hle_rt : (r : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hrt
      have hE_nn : 0 ≤ historicalBrownianExpect d r t F z :=
        integral_nonneg fun _ ↦ hF_nn _
      have hE_le : historicalBrownianExpect d r t F z ≤ M' :=
        (le_abs_self _).trans (abs_historicalBrownianExpect_le hF_abs r t z)
      have hG_m : Measurable (Function.uncurry (fun s y ↦ α * seq n s y - seq n s y ^ 2)) :=
        (measurable_const.mul (hseq_m n)).sub ((hseq_m n).pow_const 2)
      have hint_G : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-α * (s - (r : ℝ))) *
          historicalBrownianExpect d r (Real.toNNReal s)
            (fun y ↦ α * seq n (Real.toNNReal s) y - seq n (Real.toNNReal s) y ^ 2) z)
          volume (r : ℝ) (t : ℝ) := by
        have hi := intervalIntegrable_historicalBrownianExpect
          (G := fun s y ↦ α * seq n s y - seq n s y ^ 2) (B := α * M')
          (NNReal.coe_nonneg r) hle_rt hG_m (fun s _ hs2 y ↦ by
            have hb := ih s (NNReal.coe_le_coe.mp hs2) y
            rw [abs_of_nonneg (by nlinarith)]; nlinarith) r z
        exact hi.continuousOn_mul (Continuous.continuousOn (by fun_prop))
      have hint_nn : 0 ≤ ∫ s in (r : ℝ)..(t : ℝ), Real.exp (-α * (s - (r : ℝ))) *
          historicalBrownianExpect d r (Real.toNNReal s)
            (fun y ↦ α * seq n (Real.toNNReal s) y - seq n (Real.toNNReal s) y ^ 2) z :=
        intervalIntegral.integral_nonneg hle_rt fun s hs ↦
          mul_nonneg (Real.exp_pos _).le (integral_nonneg fun w ↦ by
            have hs_le : Real.toNNReal s ≤ t :=
              NNReal.coe_le_coe.mp
                (by rw [Real.coe_toNNReal s ((NNReal.coe_nonneg r).trans hs.1)]; exact hs.2)
            have hb := ih (Real.toNNReal s) hs_le
              (stopAt (Real.toNNReal s) (appendContinuousPath r z w))
            change 0 ≤ α * seq n (Real.toNNReal s) _ - seq n (Real.toNNReal s) _ ^ 2
            nlinarith)
      have hint_le : (∫ s in (r : ℝ)..(t : ℝ), Real.exp (-α * (s - (r : ℝ))) *
          historicalBrownianExpect d r (Real.toNNReal s)
            (fun y ↦ α * seq n (Real.toNNReal s) y - seq n (Real.toNNReal s) y ^ 2) z) ≤
          M' * (1 - Real.exp (-α * ((t : ℝ) - (r : ℝ)))) := by
        rw [← integral_exp_linear_sub α (r : ℝ) (t : ℝ), ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hle_rt hint_G
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs ↦ ?_
        have hs_le : Real.toNNReal s ≤ t :=
          NNReal.coe_le_coe.mp
            (by rw [Real.coe_toNNReal s ((NNReal.coe_nonneg r).trans hs.1)]; exact hs.2)
        have hE_s : historicalBrownianExpect d r (Real.toNNReal s)
            (fun y ↦ α * seq n (Real.toNNReal s) y - seq n (Real.toNNReal s) y ^ 2) z ≤
            α * M' :=
          (le_abs_self _).trans (abs_historicalBrownianExpect_le (B := α * M')
            (fun y ↦ by
              have hb := ih (Real.toNNReal s) hs_le y
              rw [abs_of_nonneg (by nlinarith)]; nlinarith) _ _ _)
        calc Real.exp (-α * (s - (r : ℝ))) * _
            ≤ Real.exp (-α * (s - (r : ℝ))) * (α * M') :=
              mul_le_mul_of_nonneg_left hE_s (Real.exp_pos _).le
          _ = M' * (α * Real.exp (-α * (s - (r : ℝ)))) := by ring
      refine ⟨add_nonneg (mul_nonneg (Real.exp_pos _).le hE_nn) hint_nn, ?_⟩
      change historicalShiftedDuhamel d t α F (seq n) r z ≤ M'
      dsimp only [historicalShiftedDuhamel]
      have h1 := mul_le_mul_of_nonneg_left hE_le (Real.exp_pos (-α * ((t : ℝ) - (r : ℝ)))).le
      linarith
  have hseq_mono : ∀ n : ℕ, ∀ r ≤ t, ∀ z, seq n r z ≤ seq (n + 1) r z := by
    intro n
    induction n with
    | zero => intro r hrt z; exact (hseq_b 1 r hrt z).1
    | succ n ih =>
      intro r hrt z
      have hle_rt : (r : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hrt
      change historicalShiftedDuhamel d t α F (seq n) r z ≤
        historicalShiftedDuhamel d t α F (seq (n + 1)) r z
      dsimp only [historicalShiftedDuhamel]
      have hG1 : Measurable (Function.uncurry (fun s y ↦ α * seq n s y - seq n s y ^ 2)) :=
        (measurable_const.mul (hseq_m n)).sub ((hseq_m n).pow_const 2)
      have hG2 : Measurable (Function.uncurry
          (fun s y ↦ α * seq (n + 1) s y - seq (n + 1) s y ^ 2)) :=
        (measurable_const.mul (hseq_m (n + 1))).sub ((hseq_m (n + 1)).pow_const 2)
      refine add_le_add le_rfl (intervalIntegral.integral_mono_on hle_rt ?_ ?_ fun s hs ↦ ?_)
      · exact (intervalIntegrable_historicalBrownianExpect
          (G := fun s y ↦ α * seq n s y - seq n s y ^ 2) (B := α * M')
          (NNReal.coe_nonneg r) hle_rt hG1
          (fun s _ hs2 y ↦ by
            have hb := hseq_b n s (NNReal.coe_le_coe.mp hs2) y
            rw [abs_of_nonneg (by nlinarith)]; nlinarith) r z).continuousOn_mul
          (Continuous.continuousOn (by fun_prop))
      · exact (intervalIntegrable_historicalBrownianExpect
          (G := fun s y ↦ α * seq (n + 1) s y - seq (n + 1) s y ^ 2) (B := α * M')
          (NNReal.coe_nonneg r) hle_rt hG2
          (fun s _ hs2 y ↦ by
            have hb := hseq_b (n + 1) s (NNReal.coe_le_coe.mp hs2) y
            rw [abs_of_nonneg (by nlinarith)]; nlinarith) r z).continuousOn_mul
          (Continuous.continuousOn (by fun_prop))
      · refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hs_le : Real.toNNReal s ≤ t :=
          NNReal.coe_le_coe.mp
            (by rw [Real.coe_toNNReal s ((NNReal.coe_nonneg r).trans hs.1)]; exact hs.2)
        have hm_s1 : Measurable (seq n (Real.toNNReal s)) :=
          (hseq_m n).comp (measurable_const.prodMk measurable_id)
        have hm_s2 : Measurable (seq (n + 1) (Real.toNNReal s)) :=
          (hseq_m (n + 1)).comp (measurable_const.prodMk measurable_id)
        refine integral_mono
          (integrable_historicalBrownian_comp (B := α * M')
            ((measurable_const.mul hm_s1).sub (hm_s1.pow_const 2))
            (fun y ↦ by
              have hb := hseq_b n _ hs_le y
              change |α * seq n (Real.toNNReal s) y - seq n (Real.toNNReal s) y ^ 2| ≤ α * M'
              rw [abs_of_nonneg (by nlinarith)]; nlinarith) _ _ _)
          (integrable_historicalBrownian_comp (B := α * M')
            ((measurable_const.mul hm_s2).sub (hm_s2.pow_const 2))
            (fun y ↦ by
              have hb := hseq_b (n + 1) _ hs_le y
              change |α * seq (n + 1) (Real.toNNReal s) y - seq (n + 1) (Real.toNNReal s) y ^ 2| ≤
                α * M'
              rw [abs_of_nonneg (by nlinarith)]; nlinarith) _ _ _)
          fun w ↦ ?_
        have h1 := hseq_b n (Real.toNNReal s) hs_le
          (stopAt (Real.toNNReal s) (appendContinuousPath r z w))
        have h2 := hseq_b (n + 1) (Real.toNNReal s) hs_le
          (stopAt (Real.toNNReal s) (appendContinuousPath r z w))
        have h3 := ih (Real.toNNReal s) hs_le
          (stopAt (Real.toNNReal s) (appendContinuousPath r z w))
        nlinarith
  let V : ℝ≥0 → SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ := fun r z ↦ ⨆ n : ℕ, seq n r z
  have hV_m : Measurable (Function.uncurry V) :=
    Measurable.iSup fun n ↦ hseq_m n
  have hV_lim : ∀ r ≤ t, ∀ z, Tendsto (fun n : ℕ ↦ seq n r z) atTop (𝓝 (V r z)) := fun r hrt z ↦
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n ↦ hseq_mono n r hrt z)
      ⟨M', by rintro _ ⟨n, rfl⟩; exact (hseq_b n r hrt z).2⟩
  have hV_b : ∀ r ≤ t, ∀ z, 0 ≤ V r z ∧ V r z ≤ M' := fun r hrt z ↦
    ⟨ge_of_tendsto (hV_lim r hrt z) (Eventually.of_forall fun n ↦ (hseq_b n r hrt z).1),
     le_of_tendsto (hV_lim r hrt z) (Eventually.of_forall fun n ↦ (hseq_b n r hrt z).2)⟩
  have hV_fix : ∀ r ≤ t, ∀ z, V r z = historicalShiftedDuhamel d t α F V r z := by
    intro r hrt z
    have hle_rt : (r : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hrt
    have hlim_rhs : Tendsto (fun n : ℕ ↦ seq (n + 1) r z) atTop
        (𝓝 (historicalShiftedDuhamel d t α F V r z)) := by
      change Tendsto (fun n : ℕ ↦ historicalShiftedDuhamel d t α F (seq n) r z) atTop
        (𝓝 (historicalShiftedDuhamel d t α F V r z))
      refine tendsto_const_nhds.add ?_
      have hlim_s : ∀ s ∈ Set.Ioc (r : ℝ) (t : ℝ),
          Tendsto (fun n : ℕ ↦ Real.exp (-α * (s - (r : ℝ))) *
            historicalBrownianExpect d r (Real.toNNReal s)
              (fun y ↦ α * seq n (Real.toNNReal s) y - seq n (Real.toNNReal s) y ^ 2) z)
            atTop (𝓝 (Real.exp (-α * (s - (r : ℝ))) *
              historicalBrownianExpect d r (Real.toNNReal s)
                (fun y ↦ α * V (Real.toNNReal s) y - V (Real.toNNReal s) y ^ 2) z)) := by
        intro s hs
        have hs_le : Real.toNNReal s ≤ t :=
          NNReal.coe_le_coe.mp
            (by rw [Real.coe_toNNReal s ((NNReal.coe_nonneg r).trans hs.1.le)]; exact hs.2)
        refine tendsto_const_nhds.mul ?_
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ α * M') (fun n ↦ ?_)
          (integrable_const _) (fun n ↦ Eventually.of_forall fun w ↦ ?_)
          (Eventually.of_forall fun w ↦ ?_)
        · have hm_s : Measurable (seq n (Real.toNNReal s)) :=
            (hseq_m n).comp (measurable_const.prodMk measurable_id)
          exact (((measurable_const.mul hm_s).sub (hm_s.pow_const 2)).comp
            (measurable_stopAt_appendContinuousPath.comp
              (measurable_const.prodMk (measurable_const.prodMk
                (measurable_const.prodMk measurable_id))))).aestronglyMeasurable
        · have hb := hseq_b n (Real.toNNReal s) hs_le
            (stopAt (Real.toNNReal s) (appendContinuousPath r z w))
          rw [Real.norm_eq_abs, abs_of_nonneg (by nlinarith)]; nlinarith
        · exact (tendsto_const_nhds.mul (hV_lim _ hs_le _)).sub ((hV_lim _ hs_le _).pow 2)
      simp only [intervalIntegral.integral_of_le hle_rt]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ α * M') (fun n ↦ ?_)
        (integrable_const _) (fun n ↦ ?_) ?_
      · have hG_n : Measurable (Function.uncurry
            (fun s y ↦ α * seq n s y - seq n s y ^ 2)) :=
          (measurable_const.mul (hseq_m n)).sub ((hseq_m n).pow_const 2)
        exact ((Real.continuous_exp.measurable.comp (measurable_const.mul
          (measurable_id.sub measurable_const))).mul
          ((measurable_historicalBrownianExpect_param d
            (G := fun s y ↦ α * seq n s y - seq n s y ^ 2) hG_n).comp
            ((measurable_const.prodMk measurable_real_toNNReal).prodMk
              measurable_const))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hs_le : Real.toNNReal s ≤ t :=
          NNReal.coe_le_coe.mp
            (by rw [Real.coe_toNNReal s ((NNReal.coe_nonneg r).trans hs.1.le)]; exact hs.2)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (-α * (s - (r : ℝ))) ≤ 1 :=
          Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hs.1.le))
        have hE := abs_historicalBrownianExpect_le
          (F := fun y ↦ α * seq n (Real.toNNReal s) y - seq n (Real.toNNReal s) y ^ 2)
          (B := α * M') (fun y ↦ by
            have hb := hseq_b n (Real.toNNReal s) hs_le y
            rw [abs_of_nonneg (by nlinarith)]; nlinarith) r (Real.toNNReal s) z
        exact (mul_le_mul hexp hE (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact hlim_s s hs
    exact tendsto_nhds_unique ((hV_lim r hrt z).comp (tendsto_add_atTop_nat 1)) hlim_rhs
  -- Show any bounded measurable fixed point of `historicalShiftedDuhamel` solves the mild equation.
  let D : ℝ≥0 → SkorokhodSpace (EuclideanSpace ℝ (Fin d)) → ℝ := fun r z ↦
    (V r z + ∫ s in (r : ℝ)..(t : ℝ),
      historicalBrownianExpect d r (Real.toNNReal s) (fun y ↦ V (Real.toNNReal s) y ^ 2) z) -
    historicalBrownianExpect d r t F z
  have hD_bdd : ∀ r ≤ t, ∀ z, |D r z| ≤ 2 * M' + (t : ℝ) * M' ^ 2 := fun r hrt z ↦ by
    have hle_rt : (r : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hrt
    have h1 : |V r z| ≤ M' := by rw [abs_of_nonneg (hV_b r hrt z).1]; exact (hV_b r hrt z).2
    have h2 : |historicalBrownianExpect d r t F z| ≤ M' :=
      abs_historicalBrownianExpect_le hF_abs r t z
    have h3 : |∫ s in (r : ℝ)..(t : ℝ),
        historicalBrownianExpect d r (Real.toNNReal s) (fun y ↦ V (Real.toNNReal s) y ^ 2) z| ≤
        (t : ℝ) * M' ^ 2 := by
      refine (intervalIntegral.abs_integral_le_integral_abs hle_rt).trans ?_
      calc ∫ s in (r : ℝ)..(t : ℝ), |historicalBrownianExpect d r (Real.toNNReal s)
              (fun y ↦ V (Real.toNNReal s) y ^ 2) z|
          ≤ ∫ _ in (r : ℝ)..(t : ℝ), M' ^ 2 :=
            intervalIntegral.integral_mono_on hle_rt
              (intervalIntegrable_historicalBrownianExpect (G := fun s y ↦ V s y ^ 2) (B := M' ^ 2)
                (NNReal.coe_nonneg r) hle_rt (hV_m.pow_const 2) (fun s _ hs2 y ↦ by
                  have hb := hV_b s (NNReal.coe_le_coe.mp hs2) y
                  rw [abs_of_nonneg (sq_nonneg _)]; nlinarith) r z).abs
              intervalIntegrable_const fun s hs ↦
              abs_historicalBrownianExpect_le (B := M' ^ 2) (fun y ↦ by
                have hs_le : Real.toNNReal s ≤ t := NNReal.coe_le_coe.mp
                  (by rw [Real.coe_toNNReal s ((NNReal.coe_nonneg r).trans hs.1)]; exact hs.2)
                have hb := hV_b (Real.toNNReal s) hs_le y
                rw [abs_of_nonneg (sq_nonneg _)]; nlinarith) _ _ _
        _ = ((t : ℝ) - (r : ℝ)) * M' ^ 2 := by simp
        _ ≤ (t : ℝ) * M' ^ 2 := by nlinarith [NNReal.coe_nonneg r, sq_nonneg M']
    dsimp only [D]
    have h12 := abs_add_le (V r z) (∫ s in (r : ℝ)..(t : ℝ),
      historicalBrownianExpect d r (Real.toNNReal s) (fun y ↦ V (Real.toNNReal s) y ^ 2) z)
    exact (abs_sub _ _).trans (by linarith)
  have hD_eq : ∀ r ≤ t, ∀ z,
      D r z = ∫ s in (r : ℝ)..(t : ℝ), α * Real.exp (-α * (s - (r : ℝ))) *
        historicalBrownianExpect d r (Real.toNNReal s) (D (Real.toNNReal s)) z := by
    intro r hrt z
    have hle_rt : (r : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hrt
    have hD_exp : ∀ s ∈ Set.uIcc (r : ℝ) (t : ℝ),
        historicalBrownianExpect d r (Real.toNNReal s) (D (Real.toNNReal s)) z =
          historicalBrownianExpect d r (Real.toNNReal s) (V (Real.toNNReal s)) z +
          (∫ u in s..(t : ℝ), historicalBrownianExpect d r (Real.toNNReal u)
            (fun y ↦ V (Real.toNNReal u) y ^ 2) z) -
          historicalBrownianExpect d r t F z := by
      intro s hs
      rw [Set.uIcc_of_le hle_rt] at hs
      have hcoe : ((Real.toNNReal s : ℝ≥0) : ℝ) = s :=
        Real.coe_toNNReal s ((NNReal.coe_nonneg r).trans hs.1)
      have hrs : r ≤ Real.toNNReal s := NNReal.coe_le_coe.mp (by linarith [hs.1])
      have hm_V : Measurable (V (Real.toNNReal s)) :=
        hV_m.comp (measurable_const.prodMk measurable_id)
      have hm_E : Measurable (historicalBrownianExpect d (Real.toNNReal s) t F) :=
        (measurable_historicalBrownianExpect_param d (G := fun _ y ↦ F y)
          (hF_m.comp measurable_snd)).comp
          ((measurable_const.prodMk measurable_const).prodMk measurable_id)
      have hm_int : Measurable (fun y : SkorokhodSpace (EuclideanSpace ℝ (Fin d)) ↦
          ∫ u in s..(t : ℝ), historicalBrownianExpect d (Real.toNNReal s) (Real.toNNReal u)
            (fun w ↦ V (Real.toNNReal u) w ^ 2) y) := by
        have hK_m : Measurable (Function.uncurry
            (fun (y : SkorokhodSpace (EuclideanSpace ℝ (Fin d))) (u : ℝ) ↦
              historicalBrownianExpect d (Real.toNNReal s) (Real.toNNReal u)
                (fun w ↦ V (Real.toNNReal u) w ^ 2) y)) :=
          (measurable_historicalBrownianExpect_param d
            (G := fun u w ↦ V u w ^ 2) (hV_m.pow_const 2)).comp
            ((measurable_const.prodMk (measurable_real_toNNReal.comp measurable_snd)).prodMk
              measurable_fst)
        simpa [hcoe] using measurable_intervalIntegral_nnreal t hK_m
          (f := fun _ ↦ Real.toNNReal s) measurable_const
      have hst : Real.toNNReal s ≤ t := NNReal.coe_le_coe.mp (by linarith [hs.2])
      have hi1 := integrable_historicalBrownian_comp hm_V (B := M') (fun y ↦ by
        rw [abs_of_nonneg (hV_b _ hst y).1]; exact (hV_b _ hst y).2) r (Real.toNNReal s) z
      have hi2 := integrable_historicalBrownian_comp hm_int (B := (t : ℝ) * M' ^ 2) (fun y ↦ by
        refine (intervalIntegral.abs_integral_le_integral_abs hs.2).trans ?_
        calc ∫ u in s..(t : ℝ), |historicalBrownianExpect d (Real.toNNReal s) (Real.toNNReal u)
                (fun w ↦ V (Real.toNNReal u) w ^ 2) y|
            ≤ ∫ _ in s..(t : ℝ), M' ^ 2 :=
              intervalIntegral.integral_mono_on hs.2
                (intervalIntegrable_historicalBrownianExpect (G := fun u w ↦ V u w ^ 2)
                  (B := M' ^ 2) ((NNReal.coe_nonneg r).trans hs.1) hs.2
                  (hV_m.pow_const 2) (fun u _ hu2 w ↦ by
                    have hb := hV_b u (NNReal.coe_le_coe.mp hu2) w
                    rw [abs_of_nonneg (sq_nonneg _)]; nlinarith) _ y).abs
                intervalIntegrable_const fun u hu ↦
                abs_historicalBrownianExpect_le (B := M' ^ 2) (fun w ↦ by
                  have hu_le : Real.toNNReal u ≤ t :=
                    NNReal.coe_le_coe.mp
                      (by rw [Real.coe_toNNReal u ((NNReal.coe_nonneg r).trans (hs.1.trans hu.1))]
                          exact hu.2)
                  have hb := hV_b _ hu_le w; rw [abs_of_nonneg (sq_nonneg _)]; nlinarith) _ _ _
          _ = ((t : ℝ) - s) * M' ^ 2 := by simp
          _ ≤ (t : ℝ) * M' ^ 2 := by nlinarith [(NNReal.coe_nonneg r).trans hs.1, sq_nonneg M'])
        r (Real.toNNReal s) z
      have hi3 := integrable_historicalBrownian_comp hm_E (B := M')
        (fun y ↦ abs_historicalBrownianExpect_le hF_abs _ _ y) r (Real.toNNReal s) z
      have hterm2 :
          historicalBrownianExpect d r (Real.toNNReal s) (fun y ↦
            ∫ u in s..(t : ℝ), historicalBrownianExpect d (Real.toNNReal s) (Real.toNNReal u)
              (fun w ↦ V (Real.toNNReal u) w ^ 2) y) z =
          ∫ u in s..(t : ℝ), historicalBrownianExpect d r (Real.toNNReal u)
            (fun y ↦ V (Real.toNNReal u) y ^ 2) z := by
        rw [historicalBrownianExpect_def, intervalIntegral.integral_of_le hs.2]
        simp_rw [intervalIntegral.integral_of_le hs.2]
        have hfub : Integrable (fun p : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) × ℝ ↦
            historicalBrownianExpect d (Real.toNNReal s) (Real.toNNReal p.2)
              (fun w ↦ V (Real.toNNReal p.2) w ^ 2)
              (stopAt (Real.toNNReal s) (appendContinuousPath r z p.1)))
            ((canonicalEuclideanWienerMeasure d).prod (volume.restrict (Set.Ioc s (t : ℝ)))) := by
          refine Integrable.of_bound ?_ (M' ^ 2) ?_
          · exact ((measurable_historicalBrownianExpect_param d
              (G := fun u w ↦ V u w ^ 2) (hV_m.pow_const 2)).comp
              ((measurable_const.prodMk (measurable_real_toNNReal.comp measurable_snd)).prodMk
                (measurable_stopAt_appendContinuousPath.comp
                  (measurable_const.prodMk (measurable_const.prodMk
                    (measurable_const.prodMk measurable_fst)))))).aestronglyMeasurable
          · rw [← Measure.restrict_univ (μ := canonicalEuclideanWienerMeasure d),
              Measure.prod_restrict]
            filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioc)]
              with ⟨w, u⟩ ⟨_, hu⟩
            rw [Real.norm_eq_abs]
            exact abs_historicalBrownianExpect_le (B := M' ^ 2) (fun y ↦ by
              have hu_le : Real.toNNReal u ≤ t :=
                NNReal.coe_le_coe.mp
                  (by rw [Real.coe_toNNReal u ((NNReal.coe_nonneg r).trans (hs.1.trans hu.1.le))]
                      exact hu.2)
              have hb := hV_b _ hu_le y; rw [abs_of_nonneg (sq_nonneg _)]; nlinarith) _ _ _
        rw [integral_integral_swap hfub]
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
        have hu_le : Real.toNNReal u ≤ t :=
          NNReal.coe_le_coe.mp
            (by rw [Real.coe_toNNReal u ((NNReal.coe_nonneg r).trans (hs.1.trans hu.1.le))]
                exact hu.2)
        have hm_Vu : Measurable (V (Real.toNNReal u)) :=
          hV_m.comp (measurable_const.prodMk measurable_id)
        exact historicalBrownianExpect_semigroup d hrs (hm_Vu.pow_const 2) (M := M' ^ 2)
          (fun y ↦ by have hb := hV_b _ hu_le y; rw [abs_of_nonneg (sq_nonneg _)]; nlinarith) z
      rw [historicalBrownianExpect_def]
      let p : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → SkorokhodSpace (EuclideanSpace ℝ (Fin d)) :=
        fun w ↦ stopAt (Real.toNNReal s) (appendContinuousPath r z w)
      have hD_pt : (fun w ↦ D (Real.toNNReal s) (p w)) =
          (fun w ↦ (V (Real.toNNReal s) (p w) + ∫ u in s..(t : ℝ),
            historicalBrownianExpect d (Real.toNNReal s) (Real.toNNReal u)
              (fun y ↦ V (Real.toNNReal u) y ^ 2) (p w)) -
            historicalBrownianExpect d (Real.toNNReal s) t F (p w)) := by
        funext w; dsimp only [D]; rw [hcoe]
      have hf12 : Integrable (fun w ↦ V (Real.toNNReal s) (p w) + ∫ u in s..(t : ℝ),
          historicalBrownianExpect d (Real.toNNReal s) (Real.toNNReal u)
            (fun y ↦ V (Real.toNNReal u) y ^ 2) (p w)) (canonicalEuclideanWienerMeasure d) :=
        hi1.add hi2
      rw [hD_pt, integral_sub hf12 hi3, integral_add hi1 hi2]
      change historicalBrownianExpect d r (Real.toNNReal s) (V (Real.toNNReal s)) z +
        historicalBrownianExpect d r (Real.toNNReal s) (fun y ↦ ∫ u in s..(t : ℝ),
          historicalBrownianExpect d (Real.toNNReal s) (Real.toNNReal u)
            (fun w ↦ V (Real.toNNReal u) w ^ 2) y) z -
        historicalBrownianExpect d r (Real.toNNReal s)
          (historicalBrownianExpect d (Real.toNNReal s) t F) z = _
      rw [hterm2, historicalBrownianExpect_semigroup d hrs hF_m hF_abs z]
    have hcongr_D : EqOn (fun s ↦ α * Real.exp (-α * (s - (r : ℝ))) *
        historicalBrownianExpect d r (Real.toNNReal s) (D (Real.toNNReal s)) z)
        (fun s ↦ α * Real.exp (-α * (s - (r : ℝ))) *
          historicalBrownianExpect d r (Real.toNNReal s) (V (Real.toNNReal s)) z +
          α * Real.exp (-α * (s - (r : ℝ))) *
            (∫ u in s..(t : ℝ), historicalBrownianExpect d r (Real.toNNReal u)
              (fun y ↦ V (Real.toNNReal u) y ^ 2) z) -
          α * Real.exp (-α * (s - (r : ℝ))) * historicalBrownianExpect d r t F z)
        (Set.uIcc (r : ℝ) (t : ℝ)) := fun s hs ↦ by
      dsimp only; rw [hD_exp s hs]; ring
    rw [intervalIntegral.integral_congr hcongr_D]
    have hi_V : IntervalIntegrable (fun s : ℝ ↦ α * Real.exp (-α * (s - (r : ℝ))) *
        historicalBrownianExpect d r (Real.toNNReal s) (V (Real.toNNReal s)) z)
        volume (r : ℝ) (t : ℝ) :=
      (intervalIntegrable_historicalBrownianExpect (B := M') (NNReal.coe_nonneg r) hle_rt hV_m
        (fun s _ hs2 y ↦ by
          rw [abs_of_nonneg (hV_b s (NNReal.coe_le_coe.mp hs2) y).1]
          exact (hV_b s (NNReal.coe_le_coe.mp hs2) y).2)
        r z).continuousOn_mul (Continuous.continuousOn (by fun_prop))
    have hq_m : Measurable (fun u : ℝ ↦ historicalBrownianExpect d r (Real.toNNReal u)
        (fun y ↦ V (Real.toNNReal u) y ^ 2) z) :=
      (measurable_historicalBrownianExpect_param d
        (G := fun u y ↦ V u y ^ 2) (hV_m.pow_const 2)).comp
        ((measurable_const.prodMk measurable_real_toNNReal).prodMk measurable_const)
    have hq_b : ∀ u ∈ Set.Icc (r : ℝ) (t : ℝ),
        |historicalBrownianExpect d r (Real.toNNReal u)
          (fun y ↦ V (Real.toNNReal u) y ^ 2) z| ≤ M' ^ 2 :=
      fun u hu ↦ abs_historicalBrownianExpect_le (B := M' ^ 2) (fun y ↦ by
        have hu_le : Real.toNNReal u ≤ t :=
          NNReal.coe_le_coe.mp
            (by rw [Real.coe_toNNReal u ((NNReal.coe_nonneg r).trans hu.1)]; exact hu.2)
        have hb := hV_b _ hu_le y; rw [abs_of_nonneg (sq_nonneg _)]; nlinarith) _ _ _
    have hi_tri : IntervalIntegrable (fun s : ℝ ↦ α * Real.exp (-α * (s - (r : ℝ))) *
        ∫ u in s..(t : ℝ), historicalBrownianExpect d r (Real.toNNReal u)
          (fun y ↦ V (Real.toNNReal u) y ^ 2) z) volume (r : ℝ) (t : ℝ) := by
      let qFn : ℝ → ℝ := fun u ↦
        historicalBrownianExpect d r (Real.toNNReal u) (fun y ↦ V (Real.toNNReal u) y ^ 2) z
      have hqFn_m : Measurable qFn := hq_m
      have hm_in : Measurable (fun s : ℝ ↦ ∫ u in s..(t : ℝ), qFn u) := by
        have h1 : (fun s : ℝ ↦ ∫ u in s..(t : ℝ), qFn u) =
            fun s ↦ if s ≤ (t : ℝ) then ∫ u in (0 : ℝ)..max ((t : ℝ) - s) 0, qFn (s + u)
            else -(∫ u in (0 : ℝ)..max (s - (t : ℝ)) 0, qFn ((t : ℝ) + u)) := by
          ext s; by_cases h : s ≤ (t : ℝ)
          · simp only [h, ↓reduceIte, max_eq_left (sub_nonneg.mpr h)]
            rw [intervalIntegral.integral_comp_add_left qFn]
            simp
          · simp only [h, ↓reduceIte, max_eq_left (sub_nonneg.mpr (not_le.mp h).le)]
            rw [intervalIntegral.integral_comp_add_left qFn, add_zero, add_sub_cancel,
              intervalIntegral.integral_symm]
        rw [h1]
        have hm_add1 : Measurable (Function.uncurry fun a u : ℝ ↦ qFn (a + u)) :=
          hqFn_m.comp (measurable_fst.add measurable_snd)
        have hm_add2 : Measurable (Function.uncurry fun (_ : ℝ) (u : ℝ) ↦ qFn ((t : ℝ) + u)) :=
          hqFn_m.comp ((measurable_const (a := (t : ℝ))).add measurable_snd)
        refine Measurable.ite (measurableSet_le measurable_id measurable_const) ?_ ?_
        · exact measurable_intervalIntegral_zero
            ((measurable_const.sub measurable_id).max measurable_const)
            (fun _ ↦ le_max_right _ _) hm_add1
        · exact (measurable_intervalIntegral_zero
            ((measurable_id.sub measurable_const).max measurable_const)
            (fun _ ↦ le_max_right _ _) hm_add2).neg
      refine IntervalIntegrable.mono_fun (intervalIntegrable_const (c := α * ((t : ℝ) * M' ^ 2)))
        (((measurable_const.mul (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_id.sub measurable_const)))).mul
            hm_in).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      rw [Set.uIoc_of_le hle_rt] at hs
      rw [Real.norm_eq_abs,
        Real.norm_of_nonneg (mul_nonneg hα.le (mul_nonneg (NNReal.coe_nonneg t) (sq_nonneg M'))),
        abs_mul, abs_mul, abs_of_pos hα, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-α * (s - (r : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hs.1.le))
      have hint_b : |∫ u in s..(t : ℝ), historicalBrownianExpect d r (Real.toNNReal u)
          (fun y ↦ V (Real.toNNReal u) y ^ 2) z| ≤ (t : ℝ) * M' ^ 2 := by
        refine (intervalIntegral.abs_integral_le_integral_abs hs.2).trans ?_
        calc ∫ u in s..(t : ℝ), |historicalBrownianExpect d r (Real.toNNReal u)
                (fun y ↦ V (Real.toNNReal u) y ^ 2) z|
            ≤ ∫ _ in s..(t : ℝ), M' ^ 2 :=
              intervalIntegral.integral_mono_on hs.2
                (intervalIntegrable_historicalBrownianExpect (G := fun u y ↦ V u y ^ 2)
                  (B := M' ^ 2) ((NNReal.coe_nonneg r).trans hs.1.le) hs.2
                  (hV_m.pow_const 2) (fun u _ hu2 y ↦ by
                    have hb := hV_b u (NNReal.coe_le_coe.mp hu2) y
                    rw [abs_of_nonneg (sq_nonneg _)]; nlinarith) r z).abs
                intervalIntegrable_const fun u hu ↦ hq_b u ⟨hs.1.le.trans hu.1, hu.2⟩
          _ = ((t : ℝ) - s) * M' ^ 2 := by simp
          _ ≤ (t : ℝ) * M' ^ 2 := by nlinarith [(NNReal.coe_nonneg r).trans hs.1.le, sq_nonneg M']
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hexp hα.le)
        hint_b (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hi_F : IntervalIntegrable (fun s : ℝ ↦ α * Real.exp (-α * (s - (r : ℝ))) *
        historicalBrownianExpect d r t F z) volume (r : ℝ) (t : ℝ) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_sub (hi_V.add hi_tri) hi_F,
      intervalIntegral.integral_add hi_V hi_tri,
      integral_triangle_exp_fubini hle_rt hα (sq_nonneg M') hq_m hq_b,
      intervalIntegral.integral_mul_const, integral_exp_linear_sub]
    have hq_ii : IntervalIntegrable (fun u : ℝ ↦
        historicalBrownianExpect d r (Real.toNNReal u) (fun y ↦ V (Real.toNNReal u) y ^ 2) z)
        volume (r : ℝ) (t : ℝ) :=
      intervalIntegrable_historicalBrownianExpect (G := fun u y ↦ V u y ^ 2) (B := M' ^ 2)
        (NNReal.coe_nonneg r) hle_rt (hV_m.pow_const 2) (fun u _ hu2 y ↦ by
          have hb := hV_b u (NNReal.coe_le_coe.mp hu2) y
          rw [abs_of_nonneg (sq_nonneg _)]; nlinarith) r z
    have hsplit : (∫ u in (r : ℝ)..(t : ℝ), (1 - Real.exp (-α * (u - (r : ℝ)))) *
        historicalBrownianExpect d r (Real.toNNReal u) (fun y ↦ V (Real.toNNReal u) y ^ 2) z) =
        (∫ u in (r : ℝ)..(t : ℝ),
          historicalBrownianExpect d r (Real.toNNReal u)
            (fun y ↦ V (Real.toNNReal u) y ^ 2) z) -
        (∫ u in (r : ℝ)..(t : ℝ), Real.exp (-α * (u - (r : ℝ))) *
          historicalBrownianExpect d r (Real.toNNReal u)
            (fun y ↦ V (Real.toNNReal u) y ^ 2) z) := by
      rw [← intervalIntegral.integral_sub hq_ii
        (hq_ii.continuousOn_mul (Continuous.continuousOn (by fun_prop)))]
      exact intervalIntegral.integral_congr fun u _ ↦ by ring
    have hduhamel : (∫ s in (r : ℝ)..(t : ℝ), α * Real.exp (-α * (s - (r : ℝ))) *
          historicalBrownianExpect d r (Real.toNNReal s) (V (Real.toNNReal s)) z) -
        (∫ s in (r : ℝ)..(t : ℝ), Real.exp (-α * (s - (r : ℝ))) *
          historicalBrownianExpect d r (Real.toNNReal s) (fun y ↦ V (Real.toNNReal s) y ^ 2) z) =
        ∫ s in (r : ℝ)..(t : ℝ), Real.exp (-α * (s - (r : ℝ))) *
          historicalBrownianExpect d r (Real.toNNReal s)
            (fun y ↦ α * V (Real.toNNReal s) y - V (Real.toNNReal s) y ^ 2) z := by
      rw [← intervalIntegral.integral_sub hi_V
        (hq_ii.continuousOn_mul (Continuous.continuousOn (by fun_prop)))]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hle_rt] at hs
      have hs_le : Real.toNNReal s ≤ t :=
        NNReal.coe_le_coe.mp
          (by rw [Real.coe_toNNReal s ((NNReal.coe_nonneg r).trans hs.1)]; exact hs.2)
      have hm_Vs : Measurable (V (Real.toNNReal s)) :=
        hV_m.comp (measurable_const.prodMk measurable_id)
      have hi_1 := integrable_historicalBrownian_comp hm_Vs (B := M')
        (fun y ↦ by rw [abs_of_nonneg (hV_b _ hs_le y).1]; exact (hV_b _ hs_le y).2)
        r (Real.toNNReal s) z
      have hi_2 := integrable_historicalBrownian_comp (hm_Vs.pow_const 2) (B := M' ^ 2)
        (fun y ↦ by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [hV_b _ hs_le y])
        r (Real.toNNReal s) z
      rw [historicalBrownianExpect_def, historicalBrownianExpect_def, historicalBrownianExpect_def,
        integral_sub (hi_1.const_mul α) hi_2, integral_const_mul]
      ring
    have hfix := hV_fix r hrt z
    dsimp only [historicalShiftedDuhamel] at hfix; dsimp only [D]; linarith [hsplit, hduhamel]
  let S : Set ℝ := {x | ∃ (r : ℝ≥0) (z : SkorokhodSpace (EuclideanSpace ℝ (Fin d))),
      r ≤ t ∧ x = |D r z|}
  have hS_ne : S.Nonempty :=
    ⟨|D t (SkorokhodSpace.const 0)|, t, SkorokhodSpace.const 0, le_rfl, rfl⟩
  have hS_bdd : BddAbove S :=
    ⟨2 * M' + (t : ℝ) * M' ^ 2, by rintro _ ⟨r, z, hrt, rfl⟩; exact hD_bdd r hrt z⟩
  let supD : ℝ := sSup S
  have hsupD_nn : 0 ≤ supD :=
    le_trans (abs_nonneg _) (le_csSup hS_bdd ⟨t, SkorokhodSpace.const 0, le_rfl, rfl⟩)
  have hsupD_le : supD ≤ supD * (1 - Real.exp (-α * (t : ℝ))) := by
    refine csSup_le hS_ne ?_
    rintro _ ⟨r, z, hrt, rfl⟩
    have hle_rt : (r : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hrt
    rw [hD_eq r hrt z]
    refine (intervalIntegral.abs_integral_le_integral_abs hle_rt).trans ?_
    calc ∫ s in (r : ℝ)..(t : ℝ), |α * Real.exp (-α * (s - (r : ℝ))) *
            historicalBrownianExpect d r (Real.toNNReal s) (D (Real.toNNReal s)) z|
        ≤ ∫ s in (r : ℝ)..(t : ℝ), supD * (α * Real.exp (-α * (s - (r : ℝ)))) := by
          refine intervalIntegral.integral_mono_on hle_rt ?_
            (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs ↦ ?_
          · have hD_m : Measurable (Function.uncurry D) := by
              have hK_int : Measurable (Function.uncurry
                  (fun (p : ℝ≥0 × SkorokhodSpace (EuclideanSpace ℝ (Fin d))) (s : ℝ) ↦
                    historicalBrownianExpect d p.1 (Real.toNNReal s)
                      (fun y ↦ V (Real.toNNReal s) y ^ 2) p.2)) :=
                (measurable_historicalBrownianExpect_param d
                  (G := fun s y ↦ V s y ^ 2) (hV_m.pow_const 2)).comp
                  (((measurable_fst.comp measurable_fst).prodMk
                    (measurable_real_toNNReal.comp measurable_snd)).prodMk
                    (measurable_snd.comp measurable_fst))
              have hm_E : Measurable (fun p : ℝ≥0 × SkorokhodSpace (EuclideanSpace ℝ (Fin d)) ↦
                  historicalBrownianExpect d p.1 t F p.2) :=
                (measurable_historicalBrownianExpect_param d (G := fun _ y ↦ F y)
                  (hF_m.comp measurable_snd)).comp
                  ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
              exact (hV_m.add (measurable_intervalIntegral_nnreal t hK_int measurable_fst)).sub hm_E
            exact ((intervalIntegrable_historicalBrownianExpect (NNReal.coe_nonneg r) hle_rt
              (B := 2 * M' + (t : ℝ) * M' ^ 2)
              hD_m (fun s _ hs2 y ↦ hD_bdd s (NNReal.coe_le_coe.mp hs2) y)
              r z).continuousOn_mul (Continuous.continuousOn (by fun_prop))).abs
          · have hs_le : Real.toNNReal s ≤ t := NNReal.coe_le_coe.mp
              (by rw [Real.coe_toNNReal s ((NNReal.coe_nonneg r).trans hs.1)]; exact hs.2)
            rw [abs_mul, abs_of_pos (mul_pos hα (Real.exp_pos _))]
            have hE := abs_historicalBrownianExpect_le (B := supD)
              (fun y ↦ le_csSup hS_bdd ⟨Real.toNNReal s, y, hs_le, rfl⟩) r (Real.toNNReal s) z
            exact (mul_le_mul_of_nonneg_left hE
              (mul_pos hα (Real.exp_pos _)).le).trans_eq (mul_comm _ _)
      _ = supD * (1 - Real.exp (-α * ((t : ℝ) - (r : ℝ)))) := by
          rw [intervalIntegral.integral_const_mul, integral_exp_linear_sub]
      _ ≤ supD * (1 - Real.exp (-α * (t : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ hsupD_nn
          have : -α * (t : ℝ) ≤ -α * ((t : ℝ) - (r : ℝ)) := by nlinarith [NNReal.coe_nonneg r]
          linarith [Real.exp_le_exp.mpr this]
  have hsupD_zero : supD = 0 := by nlinarith [Real.exp_pos (-α * (t : ℝ))]
  refine ⟨V, hV_m, fun r _ hrt z ↦ (hV_b r hrt z).1, ⟨M', fun r _ hrt z ↦ (hV_b r hrt z).2⟩,
    fun r _ hrt z ↦ ?_⟩
  have hD0 : |D r z| = 0 :=
    le_antisymm (hsupD_zero ▸ le_csSup hS_bdd ⟨r, z, hrt, rfl⟩) (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hD0)
end HistoricalBrownian
end PaperLib.ProbabilityTheory
