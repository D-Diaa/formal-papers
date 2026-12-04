module

public import PaperLib.Probability.EmpiricalProcess.ExpPowerOrlicz
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Probability.Concentration.GaussianQuadraticForm
import PaperLib.Probability.LogSobolev.Gaussian
import PaperLib.Statistics.HighDimensional.SubgaussianMatrixRIP
import TauCeti.Analysis.Normed.Group.Cover
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Spherical and Scaled-Gaussian Lipschitz Concentration and Isotropic Covariance

This module develops dimension-normalized $\psi_2$-Orlicz Lipschitz concentration for standard and
rescaled Gaussian measures and for the uniform probability measure on the Euclidean unit sphere in
dimension $d \ge 2$, together with isotropic spherical sample covariance bounds and subspace
projection inequalities:

1. **Lipschitz concentration interface**: `ProbabilityTheory.IsLipschitzConcentrated` packages the
   dimension-normalized $\psi_2$-Orlicz concentration inequality
   $\|f - \mathbb{E}_\mu[f]\|_{\psi_2, \mu} \le \kappa L' / \sqrt{d}$ for measurable bounded
   functions that are $L'$-Lipschitz on $\mathrm{supp}(\mu)$, together with its API
   `ProbabilityTheory.isLipschitzConcentrated_def`, `ProbabilityTheory.isLipschitzConcentrated_iff`,
   `ProbabilityTheory.IsLipschitzConcentrated.mono`, and
   `ProbabilityTheory.IsLipschitzConcentrated.orliczPsiNorm_le`.
2. **Gaussian and scaled-Gaussian concentration**: $\psi_2$-Orlicz Lipschitz concentration
   `ProbabilityTheory.orliczPsiNorm_stdGaussian_sub_integral_le_of_lipschitzWith` with constant
   $\sqrt{6}$, the isotropic rescaled Gaussian measure
   `ProbabilityTheory.scaledGaussianMeasure` ($\mathcal{N}(0, I_d / d)$) with
   `ProbabilityTheory.isLipschitzConcentrated_scaledGaussianMeasure`, and the quadratic-form
   Euclidean radius tail bound `ProbabilityTheory.measureReal_scaledGaussianMeasure_norm_gt_two_le`.
3. **Spherical Lipschitz concentration ($d \ge 2$)**: radial cutoff extension of spherical
   Lipschitz functions to Gaussian space via polar factorization, proving the sub-Gaussian tail
   inequality `ProbabilityTheory.measureReal_uniformSphereMeasure_abs_sub_integral_ge_le` and
   `ProbabilityTheory.isLipschitzConcentrated_uniformSphereMeasure` with constant $\kappa = 80$.
4. **Isotropic spherical sample covariance and subspace projections**: for $n \ge 1$ i.i.d. uniform
   unit vectors in $\mathbb{R}^d$ ($d \ge 2$), a $(1/4)$-net Bernstein union bound establishes
   `ProbabilityTheory.measureReal_pi_uniformSphereMeasure_exists_unit_sum_inner_sq_gt_le` with
   explicit constant `ProbabilityTheory.sphericalCovarianceConst`, alongside the deterministic
   orthogonal-projection trace inequality
   `ProbabilityTheory.sum_norm_starProjection_le_of_forall_inner_sq_le`.
5. **Constructive witness**: `ProbabilityTheory.exists_nontrivial_spherical_lipschitz_concentration`
   instantiates coordinate projection on the unit sphere in $\mathbb{R}^3$.

## Main declarations

* `ProbabilityTheory.IsLipschitzConcentrated`,
  `ProbabilityTheory.isLipschitzConcentrated_def`,
  `ProbabilityTheory.isLipschitzConcentrated_iff`,
  `ProbabilityTheory.IsLipschitzConcentrated.mono`,
  `ProbabilityTheory.IsLipschitzConcentrated.orliczPsiNorm_le`
* `ProbabilityTheory.orliczPsiNorm_stdGaussian_sub_integral_le_of_lipschitzWith`,
  `ProbabilityTheory.scaledGaussianMeasure`,
  `ProbabilityTheory.scaledGaussianMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_scaledGaussianMeasure`,
  `ProbabilityTheory.support_scaledGaussianMeasure`,
  `ProbabilityTheory.isLipschitzConcentrated_scaledGaussianMeasure`,
  `ProbabilityTheory.measureReal_scaledGaussianMeasure_norm_gt_two_le`
* `ProbabilityTheory.measureReal_uniformSphereMeasure_abs_sub_integral_ge_le`,
  `ProbabilityTheory.isLipschitzConcentrated_uniformSphereMeasure`
* `ProbabilityTheory.sphericalCovarianceConst`,
  `ProbabilityTheory.sphericalCovarianceConst_def`,
  `ProbabilityTheory.measureReal_pi_uniformSphereMeasure_exists_unit_sum_inner_sq_gt_le`,
  `ProbabilityTheory.sum_norm_starProjection_le_of_forall_inner_sq_le`
* `ProbabilityTheory.exists_nontrivial_spherical_lipschitz_concentration`
-/

@[expose] public section

noncomputable section

namespace ProbabilityTheory

open MeasureTheory Metric Module Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Lipschitz Concentration Interface -/

section Interface

/-- A measure `μ` on a pseudometric measurable space `X` satisfies **dimension-`d` Lipschitz
concentration with constant `κ`** if every measurable bounded function `f : X → ℝ` that is
`L'`-Lipschitz on `μ.support` has centered $\psi_2$-Orlicz norm at most `κ * L' / √d`. -/
def IsLipschitzConcentrated {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (d : ℕ) (κ : ℝ) : Prop :=
  ∀ ⦃L' : ℝ≥0⦄ ⦃f : X → ℝ⦄,
    Measurable f →
    BddAbove (Set.range fun x ↦ |f x|) →
    LipschitzOnWith L' f μ.support →
    orliczPsiNorm 2 (fun x ↦ f x - ∫ y, f y ∂μ) μ ≤ κ * (L' : ℝ) / Real.sqrt d

/-- Definitional unfolding of `IsLipschitzConcentrated`. -/
lemma isLipschitzConcentrated_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (d : ℕ) (κ : ℝ) :
    IsLipschitzConcentrated μ d κ ↔
      ∀ ⦃L' : ℝ≥0⦄ ⦃f : X → ℝ⦄,
        Measurable f →
        BddAbove (Set.range fun x ↦ |f x|) →
        LipschitzOnWith L' f μ.support →
        orliczPsiNorm 2 (fun x ↦ f x - ∫ y, f y ∂μ) μ ≤ κ * (L' : ℝ) / Real.sqrt d :=
  Iff.rfl

/-- Equivalence characterization of `IsLipschitzConcentrated`. -/
@[grind =]
lemma isLipschitzConcentrated_iff {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {d : ℕ} {κ : ℝ} :
    IsLipschitzConcentrated μ d κ ↔
      ∀ ⦃L' : ℝ≥0⦄ ⦃f : X → ℝ⦄,
        Measurable f →
        BddAbove (Set.range fun x ↦ |f x|) →
        LipschitzOnWith L' f μ.support →
        orliczPsiNorm 2 (fun x ↦ f x - ∫ y, f y ∂μ) μ ≤ κ * (L' : ℝ) / Real.sqrt d :=
  Iff.rfl

/-- Monotonicity of `IsLipschitzConcentrated` in the concentration constant `κ`. -/
theorem IsLipschitzConcentrated.mono {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {d : ℕ} {κ₁ κ₂ : ℝ}
    (h : IsLipschitzConcentrated μ d κ₁) (hκ : κ₁ ≤ κ₂) :
    IsLipschitzConcentrated μ d κ₂ := fun _ _ hf hbdd hLip ↦
  (h hf hbdd hLip).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hκ (NNReal.coe_nonneg _))
      (Real.sqrt_nonneg d))

/-- Elimination rule for `IsLipschitzConcentrated`. -/
theorem IsLipschitzConcentrated.orliczPsiNorm_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} {d : ℕ} {κ : ℝ}
    (h : IsLipschitzConcentrated μ d κ) {L' : ℝ≥0} {f : X → ℝ}
    (hf : Measurable f) (hbdd : BddAbove (Set.range fun x ↦ |f x|))
    (hLip : LipschitzOnWith L' f μ.support) :
    orliczPsiNorm 2 (fun x ↦ f x - ∫ y, f y ∂μ) μ ≤ κ * (L' : ℝ) / Real.sqrt d :=
  h hf hbdd hLip

end Interface

/-! ### 2. Gaussian and Scaled-Gaussian Concentration -/

section GaussianConcentration

private lemma orliczPsiNorm_map {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ : Measure Ω₁} {φ : Ω₁ → Ω₂} (hφ : Measurable φ) (p : ℝ) {Y : Ω₂ → ℝ}
    (hY : Measurable Y) :
    orliczPsiNorm p Y (μ.map φ) = orliczPsiNorm p (fun x ↦ Y (φ x)) μ := by
  simp only [orliczPsiNorm_eq_sInf, Real.norm_eq_abs]
  congr 1
  ext c
  refine and_congr_right fun _ ↦ ?_
  have hm : Measurable fun y : Ω₂ ↦ ENNReal.ofReal (Real.exp ((|Y y| / c) ^ p) - 1) :=
    ENNReal.measurable_ofReal.comp
      ((Real.measurable_exp.comp (((continuous_abs.measurable.comp hY).div_const c).pow_const
        p)).sub_const 1)
  rw [lintegral_map hm hφ]

private lemma eLuxemburgNorm_expPowerYoung_map {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ : Measure Ω₁} {φ : Ω₁ → Ω₂} (hφ : Measurable φ) {p : ℝ}
    (hp : 1 ≤ p) {Y : Ω₂ → ℝ} (hY : Measurable Y) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung p) Y (μ.map φ) =
      MeasureTheory.eLuxemburgNorm (expPowerYoung p) (fun x ↦ Y (φ x)) μ := by
  simp only [MeasureTheory.eLuxemburgNorm_def]
  refine iInf_congr fun c ↦ iInf_congr fun _ ↦ ?_
  have hm : Measurable fun y : Ω₂ ↦ expPowerYoung p (‖Y y‖₊ / c) :=
    (isYoungFunction_expPowerYoung hp).measurable.comp (hY.nnNorm.div_const c)
  rw [lintegral_map hm hφ]

private lemma orliczPsiNorm_sub_integral_eq_zero_of_lipschitz_zero {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (x₀ : X) {f : X → ℝ} (hf : LipschitzWith 0 f) :
    orliczPsiNorm 2 (fun x ↦ f x - ∫ y, f y ∂μ) μ = 0 := by
  have hconst : ∀ x : X, f x = f x₀ := fun x ↦ by
    have hd := hf.dist_le_mul x x₀
    simp only [NNReal.coe_zero, zero_mul, dist_le_zero] at hd
    exact hd
  have hint : ∫ y, f y ∂μ = f x₀ := by
    simp_rw [hconst]
    simp
  have hzero : (fun x ↦ f x - ∫ y, f y ∂μ) = (0 : X → ℝ) := by
    ext x
    simp [hconst x, hint]
  rw [hzero, orliczPsiNorm_zero zero_lt_two]

/-- **Gaussian $\psi_2$-Orlicz Lipschitz concentration**: on any finite-dimensional real inner
product space `E`, every `K`-Lipschitz function `f : E → ℝ` satisfies
`‖f - ∫ f ∂stdGaussian E‖_{ψ₂} ≤ √6 * K`. -/
theorem orliczPsiNorm_stdGaussian_sub_integral_le_of_lipschitzWith
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith K f) :
    orliczPsiNorm 2 (fun x ↦ f x - ∫ y, f y ∂stdGaussian E) (stdGaussian E) ≤
      Real.sqrt 6 * (K : ℝ) := by
  rcases eq_or_ne K 0 with rfl | hK0
  · rw [NNReal.coe_zero, mul_zero]
    exact (orliczPsiNorm_sub_integral_eq_zero_of_lipschitz_zero (0 : E) hf).le
  · have hK : 0 < (K : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK0)
    have hs : 0 < Real.sqrt 2 * (K : ℝ) := by positivity
    have hg : AEStronglyMeasurable (fun x ↦ f x - ∫ y, f y ∂stdGaussian E) (stdGaussian E) :=
      (hf.continuous.sub continuous_const).aestronglyMeasurable
    have htail : ∀ t : ℝ, 0 ≤ t →
        (stdGaussian E) {x | t ≤ ‖f x - ∫ y, f y ∂stdGaussian E‖} ≤
          ENNReal.ofReal (2 * Real.exp (-((t / (Real.sqrt 2 * (K : ℝ))) ^ 2))) := by
      intro t ht
      rw [← ENNReal.ofReal_toReal (measure_ne_top (stdGaussian E) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      change (stdGaussian E).real {x | t ≤ ‖f x - ∫ y, f y ∂stdGaussian E‖} ≤ _
      have hexp : -((t / (Real.sqrt 2 * (K : ℝ))) ^ 2) = -t ^ 2 / (2 * (K : ℝ) ^ 2) := by
        rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
        ring
      rw [hexp]
      simpa only [Real.norm_eq_abs] using
        measureReal_stdGaussian_abs_sub_integral_ge_le_of_lipschitzWith hf ht
    refine (orliczPsiNorm_two_le_of_tail hg (by norm_num : (0 : ℝ) < 2) hs htail).trans_eq ?_
    rw [show (1 : ℝ) + 2 = 3 by norm_num, ← mul_assoc, ← Real.sqrt_mul (by norm_num),
      show (3 : ℝ) * 2 = 6 by norm_num]

/-- The **isotropic rescaled Gaussian measure** $\mathcal{N}(0, I_d / d)$ on a finite-dimensional
real inner product space `E` of dimension `d = Module.finrank ℝ E`, obtained as the pushforward
of `stdGaussian E` under `x ↦ (1 / √d) • x`. -/
def scaledGaussianMeasure (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] : Measure E :=
  (stdGaussian E).map (fun x : E ↦ (1 / Real.sqrt (Module.finrank ℝ E)) • x)

/-- Definitional unfolding of `scaledGaussianMeasure`. -/
lemma scaledGaussianMeasure_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] :
    scaledGaussianMeasure E =
      (stdGaussian E).map (fun x : E ↦ (1 / Real.sqrt (Module.finrank ℝ E)) • x) :=
  rfl

/-- `scaledGaussianMeasure E` is a probability measure in every dimension. -/
instance isProbabilityMeasure_scaledGaussianMeasure (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    IsProbabilityMeasure (scaledGaussianMeasure E) := by
  refine ⟨?_⟩
  rw [scaledGaussianMeasure_def, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- The topological support of `scaledGaussianMeasure E` is all of `E`. -/
@[simp]
theorem support_scaledGaussianMeasure (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (scaledGaussianMeasure E).support = Set.univ := by
  rcases eq_or_ne (Module.finrank ℝ E) 0 with hd0 | hd0
  · have hsub : Subsingleton E := Module.finrank_zero_iff.mp hd0
    ext x
    simp only [Set.mem_univ, iff_true, Measure.mem_support_iff]
    intro U
    rw [Filter.eventually_smallSets] at U
    obtain ⟨V, hVx, hV⟩ := U
    have hVuniv : V = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun y ↦ Subsingleton.elim y x ▸ mem_of_mem_nhds hVx
    refine hV V Subset.rfl ?_
    dsimp only
    rw [hVuniv, measure_univ]
    exact zero_lt_one
  · have hc_ne : (1 / Real.sqrt (Module.finrank ℝ E) : ℝ) ≠ 0 := by
      have hd_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
      positivity
    let hHomeo : E ≃ₜ E := Homeomorph.smulOfNeZero (1 / Real.sqrt (Module.finrank ℝ E)) hc_ne
    rw [scaledGaussianMeasure_def]
    change ((stdGaussian E).map hHomeo).support = Set.univ
    rw [(stdGaussian E).support_map_homeomorph hHomeo, support_stdGaussian]
    exact Set.image_univ_of_surjective hHomeo.surjective

/-- **Dimension-normalized Lipschitz concentration for `scaledGaussianMeasure E`**:
`IsLipschitzConcentrated (scaledGaussianMeasure E) (Module.finrank ℝ E) (Real.sqrt 6)`. -/
theorem isLipschitzConcentrated_scaledGaussianMeasure (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    IsLipschitzConcentrated (scaledGaussianMeasure E) (Module.finrank ℝ E) (Real.sqrt 6) := by
  rw [isLipschitzConcentrated_def]
  intro L' f hf _ hLip
  rcases eq_or_ne (Module.finrank ℝ E) 0 with hd0 | hd0
  · have hsub : Subsingleton E := Module.finrank_zero_iff.mp hd0
    have hconst : ∀ x : E, f x = f 0 := fun x ↦ congrArg f (Subsingleton.elim x 0)
    have hint : ∫ y, f y ∂scaledGaussianMeasure E = f 0 := by
      simp_rw [hconst]
      simp
    have hzero : (fun x ↦ f x - ∫ y, f y ∂scaledGaussianMeasure E) = (0 : E → ℝ) := by
      ext x
      simp [hconst x, hint]
    rw [hzero, orliczPsiNorm_zero zero_lt_two, hd0, Nat.cast_zero, Real.sqrt_zero, div_zero]
  · have hLip_univ : LipschitzWith L' f :=
      lipschitzOnWith_univ.mp (support_scaledGaussianMeasure E ▸ hLip)
    set c : ℝ := 1 / Real.sqrt (Module.finrank ℝ E)
    have hc_nonneg : 0 ≤ c := by positivity
    let cNN : ℝ≥0 := ⟨c, hc_nonneg⟩
    have hcNN : (cNN : ℝ) = c := rfl
    let φ : E → E := fun x ↦ c • x
    have hφ_meas : Measurable φ := by fun_prop
    have hg_lip : LipschitzWith (cNN * L') (fun x ↦ f (φ x)) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      calc
        dist (f (φ x)) (f (φ y)) ≤ (L' : ℝ) * dist (φ x) (φ y) := hLip_univ.dist_le_mul _ _
        _ = (L' : ℝ) * (c * dist x y) := by
          simp only [φ, dist_smul₀, Real.norm_of_nonneg hc_nonneg]
        _ = ((cNN * L' : ℝ≥0) : ℝ) * dist x y := by
          rw [NNReal.coe_mul, hcNN]
          ring
    have hmean : ∫ y, f y ∂scaledGaussianMeasure E = ∫ x, f (φ x) ∂stdGaussian E := by
      rw [scaledGaussianMeasure_def,
        integral_map hφ_meas.aemeasurable hLip_univ.continuous.aestronglyMeasurable]
    have horlicz : orliczPsiNorm 2 (fun y ↦ f y - ∫ z, f z ∂scaledGaussianMeasure E)
        (scaledGaussianMeasure E) =
        orliczPsiNorm 2 (fun x ↦ f (φ x) - ∫ z, f (φ z) ∂stdGaussian E) (stdGaussian E) := by
      have hmap := orliczPsiNorm_map (μ := stdGaussian E) hφ_meas 2
        (Y := fun y : E ↦ f y - ∫ z, f z ∂scaledGaussianMeasure E) (hf.sub measurable_const)
      change orliczPsiNorm 2 (fun y ↦ f y - ∫ z, f z ∂scaledGaussianMeasure E)
        (scaledGaussianMeasure E) = _ at hmap
      rw [hmap, hmean]
    rw [horlicz]
    refine (orliczPsiNorm_stdGaussian_sub_integral_le_of_lipschitzWith hg_lip).trans_eq ?_
    rw [NNReal.coe_mul, hcNN]
    dsimp only [c]
    ring

/-- **Euclidean radius tail bound for `scaledGaussianMeasure E`**: when `1 ≤ Module.finrank ℝ E`,
`(scaledGaussianMeasure E).real {x : E | 2 < ‖x‖} ≤ Real.exp (-(Module.finrank ℝ E : ℝ) / 2)`. -/
theorem measureReal_scaledGaussianMeasure_norm_gt_two_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 1 ≤ Module.finrank ℝ E) :
    (scaledGaussianMeasure E).real {x : E | 2 < ‖x‖} ≤
      Real.exp (-(Module.finrank ℝ E : ℝ) / 2) := by
  open scoped Matrix.Norms.L2Operator in
  set d : ℕ := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  let b : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ E).repr
  have hb_law : HasLaw b (stdGaussian (EuclideanSpace ℝ (Fin d))) (stdGaussian E) :=
    ⟨b.continuous.measurable.aemeasurable, stdGaussian_map b⟩
  let S : Matrix (Fin d) (Fin d) ℝ := 1
  have hS_psd : S.PosSemidef := Matrix.PosSemidef.one
  set t : ℝ := (d : ℝ) / 2
  have ht : 0 ≤ t := by positivity
  have htail := hb_law.measureReal_inner_toEuclideanLin_gt_stdGaussian_le hS_psd ht
  have hmeas_gt : MeasurableSet {x : E | 2 < ‖x‖} :=
    measurableSet_lt measurable_const measurable_norm
  rw [scaledGaussianMeasure_def, map_measureReal_apply (by fun_prop) hmeas_gt]
  have hsub : (fun x : E ↦ (1 / Real.sqrt d) • x) ⁻¹' {x : E | 2 < ‖x‖} ⊆
      {x : E | S.trace + 2 * Real.sqrt ((S * S).trace * t) + 2 * ‖S‖ * t <
        ⟪b x, S.toEuclideanLin (b x)⟫} := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
    have hnorm_x : 2 * Real.sqrt d < ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div,
        lt_div_iff₀ hsqrt_pos] at hx
      exact hx
    have hsq_x : 4 * (d : ℝ) < ‖x‖ ^ 2 := by
      have hpow := pow_lt_pow_left₀ hnorm_x (by positivity) (by decide : 2 ≠ 0)
      rwa [mul_pow, Real.sq_sqrt hd_pos.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at hpow
    have h1_lin : S.toEuclideanLin (b x) = b x := by
      ext i
      simp [S, Matrix.toEuclideanLin]
    have hinner_eq : ⟪b x, S.toEuclideanLin (b x)⟫ = ‖x‖ ^ 2 := by
      rw [h1_lin, real_inner_self_eq_norm_sq, b.norm_map]
    have htr1 : S.trace = (d : ℝ) := by simp [S]
    have htr2 : (S * S).trace = (d : ℝ) := by simp [S]
    have hsqrt_term : 2 * Real.sqrt ((S * S).trace * t) = Real.sqrt 2 * (d : ℝ) := by
      rw [htr2]
      dsimp only [t]
      have hdiv2 : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
        rw [div_eq_iff (Real.sqrt_ne_zero'.mpr zero_lt_two), Real.mul_self_sqrt zero_le_two]
      rw [show (d : ℝ) * ((d : ℝ) / 2) = ((d : ℝ) / Real.sqrt 2) ^ 2 by
        rw [div_pow, Real.sq_sqrt zero_le_two]
        ring,
        Real.sqrt_sq (by positivity), ← mul_div_assoc, mul_comm (2 : ℝ) (d : ℝ), mul_div_assoc,
        hdiv2, mul_comm]
    have h1_clm : Matrix.toEuclideanCLM (𝕜 := ℝ) S =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
      ext v i
      simp [S]
    have hnorm_S : ‖S‖ ≤ 1 := by
      change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S‖ ≤ 1
      rw [h1_clm]
      exact ContinuousLinearMap.norm_id_le
    have hthresh : S.trace + 2 * Real.sqrt ((S * S).trace * t) + 2 * ‖S‖ * t < 4 * (d : ℝ) := by
      have hsqrt2_lt : Real.sqrt 2 < 2 := (Real.sqrt_lt' zero_lt_two).mpr (by norm_num)
      have h1 : 2 * ‖S‖ * t ≤ (d : ℝ) := by
        dsimp only [t]
        nlinarith
      nlinarith
    linarith
  refine (measureReal_mono (μ := stdGaussian E) hsub).trans (htail.trans_eq ?_)
  congr 1
  dsimp only [t]
  ring

end GaussianConcentration

/-! ### 3. Spherical Lipschitz Concentration (`d ≥ 2`) -/

section SphericalConcentration

private lemma sphere_oscillation_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {L' : ℝ≥0} {f : sphere (0 : E) 1 → ℝ} (hf : LipschitzWith L' f) (u : sphere (0 : E) 1) :
    |f u - ∫ y, f y ∂uniformSphereMeasure E| ≤ 2 * (L' : ℝ) := by
  have hf_int : Integrable f (uniformSphereMeasure E) :=
    hf.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hsub : f u - ∫ y, f y ∂uniformSphereMeasure E =
      ∫ y, (f u - f y) ∂uniformSphereMeasure E := by
    rw [integral_sub (integrable_const _) hf_int, integral_const, probReal_univ, one_smul]
  rw [hsub]
  refine (norm_integral_le_integral_norm fun y ↦ f u - f y).trans ?_
  have hpt : ∀ y : sphere (0 : E) 1, ‖f u - f y‖ ≤ 2 * (L' : ℝ) := fun y ↦ by
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    refine (hf.dist_le_mul u y).trans ?_
    have hdist : dist u y ≤ 2 := by
      rw [Subtype.dist_eq, dist_eq_norm]
      calc
        ‖(u : E) - (y : E)‖ ≤ ‖(u : E)‖ + ‖(y : E)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere y]
        _ = 2 := by norm_num
    exact (mul_le_mul_of_nonneg_left hdist (NNReal.coe_nonneg L')).trans_eq (mul_comm _ _)
  exact (integral_mono ((integrable_const (f u)).sub hf_int).norm (integrable_const _) hpt).trans_eq
    (by simp)

private lemma norm_normalize_sub_normalize_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℝ} (hr : 0 < r) {x y : E} (hx : r < ‖x‖) (hy : r < ‖y‖) :
    ‖NormedSpace.normalize x - NormedSpace.normalize y‖ ≤ (2 / r) * ‖x - y‖ := by
  have hx0 : ‖x‖ ≠ 0 := (hr.trans hx).ne'
  have hy0 : ‖y‖ ≠ 0 := (hr.trans hy).ne'
  have hdecomp : NormedSpace.normalize x - NormedSpace.normalize y =
      ‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y := by
    simp only [NormedSpace.normalize, smul_sub, sub_smul]
    abel
  rw [hdecomp]
  have h1 : ‖‖x‖⁻¹ • (x - y)‖ ≤ (1 / r) * ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), one_div]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hr hx.le) (norm_nonneg _)
  have h2 : ‖(‖x‖⁻¹ - ‖y‖⁻¹) • y‖ ≤ (1 / r) * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, inv_sub_inv hx0 hy0, abs_div,
      abs_of_pos (mul_pos (hr.trans hx) (hr.trans hy))]
    have hfrac : |‖y‖ - ‖x‖| / (‖x‖ * ‖y‖) * ‖y‖ = ‖x‖⁻¹ * |‖x‖ - ‖y‖| := by
      rw [abs_sub_comm]
      field_simp [hx0, hy0]
    rw [hfrac, one_div]
    exact mul_le_mul (inv_anti₀ hr hx.le) (abs_norm_sub_norm_le x y) (abs_nonneg _)
      (by positivity)
  calc
    ‖‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y‖
        ≤ ‖‖x‖⁻¹ • (x - y)‖ + ‖(‖x‖⁻¹ - ‖y‖⁻¹) • y‖ := norm_add_le _ _
    _ ≤ (1 / r) * ‖x - y‖ + (1 / r) * ‖x - y‖ := add_le_add h1 h2
    _ = (2 / r) * ‖x - y‖ := by ring

private def radialCutoff (d : ℕ) (r : ℝ) : ℝ :=
  max 0 (min 1 (4 * r / Real.sqrt d - 1))

private lemma radialCutoff_nonneg (d : ℕ) (r : ℝ) : 0 ≤ radialCutoff d r :=
  le_max_left _ _

private lemma radialCutoff_le_one (d : ℕ) (r : ℝ) : radialCutoff d r ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma radialCutoff_eq_zero_of_le {d : ℕ} (hd : 0 < Real.sqrt d) {r : ℝ}
    (hr : r ≤ Real.sqrt d / 4) : radialCutoff d r = 0 := by
  rw [radialCutoff, max_eq_left_iff]
  refine (min_le_right _ _).trans ?_
  rw [sub_nonpos, div_le_one hd]
  linarith

private lemma radialCutoff_eq_one_of_le {d : ℕ} (hd : 0 < Real.sqrt d) {r : ℝ}
    (hr : Real.sqrt d / 2 ≤ r) : radialCutoff d r = 1 := by
  rw [radialCutoff]
  have hge : 1 ≤ 4 * r / Real.sqrt d - 1 := by
    rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hd]
    linarith
  rw [min_eq_left hge, max_eq_right zero_le_one]

private lemma abs_radialCutoff_sub_le (d : ℕ) (r₁ r₂ : ℝ) :
    |radialCutoff d r₁ - radialCutoff d r₂| ≤ (4 / Real.sqrt d) * |r₁ - r₂| := by
  have h1 : LipschitzWith 1 (fun z : ℝ ↦ max (0 : ℝ) (min 1 z)) := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [NNReal.coe_one, one_mul]
    have ha := (LipschitzWith.id.const_max (0 : ℝ)).dist_le_mul (min 1 a) (min 1 b)
    have hb := (LipschitzWith.id.const_min (1 : ℝ)).dist_le_mul a b
    simp only [NNReal.coe_one, one_mul, id_eq] at ha hb
    exact ha.trans hb
  have hdist := h1.dist_le_mul (4 * r₁ / Real.sqrt d - 1) (4 * r₂ / Real.sqrt d - 1)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, radialCutoff] at hdist ⊢
  refine hdist.trans_eq ?_
  rw [show (4 * r₁ / Real.sqrt d - 1) - (4 * r₂ / Real.sqrt d - 1) =
      (4 / Real.sqrt d) * (r₁ - r₂) by ring,
    abs_mul, abs_of_nonneg (by positivity)]

private lemma radialExtension_lipschitzWith {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] (e : sphere (0 : E) 1) {L' : ℝ≥0} {f : sphere (0 : E) 1 → ℝ}
    (hf : LipschitzWith L' f) :
    let d : ℕ := Module.finrank ℝ E
    let m : ℝ := ∫ y, f y ∂uniformSphereMeasure E
    let F : E → ℝ := fun x ↦ radialCutoff d ‖x‖ * (f (sphereDirection e x) - m)
    LipschitzWith (⟨16 * (L' : ℝ) / Real.sqrt d, by positivity⟩ : ℝ≥0) F := by
  intro d m F
  let KF : ℝ≥0 := ⟨16 * (L' : ℝ) / Real.sqrt d, by positivity⟩
  have hKF : (KF : ℝ) = 16 * (L' : ℝ) / Real.sqrt d := rfl
  change LipschitzWith KF F
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  set r₀ : ℝ := Real.sqrt d / 4
  have hr₀_pos : 0 < r₀ := by positivity
  have hχ_lip : ∀ x y : E, |radialCutoff d ‖x‖ - radialCutoff d ‖y‖| ≤
      (4 / Real.sqrt d) * ‖x - y‖ := fun x y ↦
    (abs_radialCutoff_sub_le d ‖x‖ ‖y‖).trans
      (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (by positivity))
  have hosc : ∀ u : sphere (0 : E) 1, |f u - m| ≤ 2 * (L' : ℝ) := sphere_oscillation_le hf
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, hKF, dist_eq_norm]
  rcases le_or_gt ‖x‖ r₀ with hx | hx <;> rcases le_or_gt ‖y‖ r₀ with hy | hy
  · have hFx : F x = 0 := by simp [F, radialCutoff_eq_zero_of_le hsqrt_pos hx]
    have hFy : F y = 0 := by simp [F, radialCutoff_eq_zero_of_le hsqrt_pos hy]
    rw [hFx, hFy, sub_zero, abs_zero]
    positivity
  · have hFx : F x = 0 := by simp [F, radialCutoff_eq_zero_of_le hsqrt_pos hx]
    have hχx : radialCutoff d ‖x‖ = 0 := radialCutoff_eq_zero_of_le hsqrt_pos hx
    rw [hFx, zero_sub, abs_neg]
    dsimp only [F]
    rw [abs_mul, ← sub_zero (radialCutoff d ‖y‖), ← hχx]
    calc
      |radialCutoff d ‖y‖ - radialCutoff d ‖x‖| * |f (sphereDirection e y) - m|
          ≤ ((4 / Real.sqrt d) * ‖y - x‖) * (2 * (L' : ℝ)) :=
            mul_le_mul (hχ_lip y x) (hosc _) (abs_nonneg _) (by positivity)
      _ = (8 * (L' : ℝ) / Real.sqrt d) * ‖x - y‖ := by
            rw [norm_sub_rev]
            ring
      _ ≤ (16 * (L' : ℝ) / Real.sqrt d) * ‖x - y‖ := by
            gcongr
            norm_num
  · have hFy : F y = 0 := by simp [F, radialCutoff_eq_zero_of_le hsqrt_pos hy]
    have hχy : radialCutoff d ‖y‖ = 0 := radialCutoff_eq_zero_of_le hsqrt_pos hy
    rw [hFy, sub_zero]
    dsimp only [F]
    rw [abs_mul, ← sub_zero (radialCutoff d ‖x‖), ← hχy]
    calc
      |radialCutoff d ‖x‖ - radialCutoff d ‖y‖| * |f (sphereDirection e x) - m|
          ≤ ((4 / Real.sqrt d) * ‖x - y‖) * (2 * (L' : ℝ)) :=
            mul_le_mul (hχ_lip x y) (hosc _) (abs_nonneg _) (by positivity)
      _ = (8 * (L' : ℝ) / Real.sqrt d) * ‖x - y‖ := by ring
      _ ≤ (16 * (L' : ℝ) / Real.sqrt d) * ‖x - y‖ := by
            gcongr
            norm_num
  · have hx0 : x ≠ 0 := norm_pos_iff.mp (hr₀_pos.trans hx)
    have hy0 : y ≠ 0 := norm_pos_iff.mp (hr₀_pos.trans hy)
    have hdecomp : F x - F y =
        (radialCutoff d ‖x‖ - radialCutoff d ‖y‖) * (f (sphereDirection e x) - m) +
          radialCutoff d ‖y‖ * (f (sphereDirection e x) - f (sphereDirection e y)) := by
      dsimp only [F]
      ring
    rw [hdecomp]
    have hterm1 : |(radialCutoff d ‖x‖ - radialCutoff d ‖y‖) * (f (sphereDirection e x) - m)| ≤
        (8 * (L' : ℝ) / Real.sqrt d) * ‖x - y‖ := by
      rw [abs_mul]
      calc
        |radialCutoff d ‖x‖ - radialCutoff d ‖y‖| * |f (sphereDirection e x) - m|
            ≤ ((4 / Real.sqrt d) * ‖x - y‖) * (2 * (L' : ℝ)) :=
              mul_le_mul (hχ_lip x y) (hosc _) (abs_nonneg _) (by positivity)
        _ = (8 * (L' : ℝ) / Real.sqrt d) * ‖x - y‖ := by ring
    have hdir_dist : dist (sphereDirection e x) (sphereDirection e y) ≤
        (8 / Real.sqrt d) * ‖x - y‖ := by
      rw [Subtype.dist_eq, dist_eq_norm, coe_sphereDirection_of_ne_zero e hx0,
        coe_sphereDirection_of_ne_zero e hy0]
      refine (norm_normalize_sub_normalize_le hr₀_pos hx hy).trans_eq ?_
      dsimp only [r₀]
      ring
    have hterm2 : |radialCutoff d ‖y‖ * (f (sphereDirection e x) - f (sphereDirection e y))| ≤
        (8 * (L' : ℝ) / Real.sqrt d) * ‖x - y‖ := by
      rw [abs_mul, abs_of_nonneg (radialCutoff_nonneg d ‖y‖), ← Real.dist_eq]
      calc
        radialCutoff d ‖y‖ * dist (f (sphereDirection e x)) (f (sphereDirection e y))
            ≤ 1 * ((L' : ℝ) * dist (sphereDirection e x) (sphereDirection e y)) :=
              mul_le_mul (radialCutoff_le_one d ‖y‖) (hf.dist_le_mul _ _) dist_nonneg zero_le_one
        _ ≤ (L' : ℝ) * ((8 / Real.sqrt d) * ‖x - y‖) := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_left hdir_dist (NNReal.coe_nonneg L')
        _ = (8 * (L' : ℝ) / Real.sqrt d) * ‖x - y‖ := by ring
    calc
      |(radialCutoff d ‖x‖ - radialCutoff d ‖y‖) * (f (sphereDirection e x) - m) +
          radialCutoff d ‖y‖ * (f (sphereDirection e x) - f (sphereDirection e y))|
          ≤ |(radialCutoff d ‖x‖ - radialCutoff d ‖y‖) * (f (sphereDirection e x) - m)| +
              |radialCutoff d ‖y‖ * (f (sphereDirection e x) - f (sphereDirection e y))| :=
            abs_add_le _ _
      _ ≤ (8 * (L' : ℝ) / Real.sqrt d) * ‖x - y‖ +
            (8 * (L' : ℝ) / Real.sqrt d) * ‖x - y‖ :=
          add_le_add hterm1 hterm2
      _ = (16 * (L' : ℝ) / Real.sqrt d) * ‖x - y‖ := by ring

private lemma chiMeasure_Ici_half_sqrt_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 2 ≤ Module.finrank ℝ E) :
    (1 / 5 : ℝ) ≤
      (chiMeasure (Module.finrank ℝ E) 1).real (Ici (Real.sqrt (Module.finrank ℝ E) / 2)) := by
  set d : ℕ := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hd)
  have instProbChi : IsProbabilityMeasure (chiMeasure d 1) :=
    isProbabilityMeasure_chiMeasure (Nat.cast_nonneg d) zero_lt_one
  have hmeas_lt : MeasurableSet (Iio (Real.sqrt d / 2)) := measurableSet_Iio
  have hcompl : Ici (Real.sqrt d / 2) = (Iio (Real.sqrt d / 2))ᶜ := by
    ext r
    simp
  rw [hcompl, probReal_compl_eq_one_sub hmeas_lt]
  let b : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ E).repr
  have hb_law : HasLaw b (stdGaussian (EuclideanSpace ℝ (Fin d))) (stdGaussian E) :=
    ⟨b.continuous.measurable.aemeasurable, stdGaussian_map b⟩
  let S : Matrix (Fin d) (Fin d) ℝ := 1
  have hS_psd : S.PosSemidef := Matrix.PosSemidef.one
  set t₀ : ℝ := 9 * (d : ℝ) / 64
  have ht₀ : 0 ≤ t₀ := by positivity
  have htail := hb_law.measureReal_inner_toEuclideanLin_lt_stdGaussian_le hS_psd ht₀
  have hchi_eq : (chiMeasure d 1).real (Iio (Real.sqrt d / 2)) =
      (stdGaussian E).real {x : E | ‖x‖ < Real.sqrt d / 2} := by
    rw [← stdGaussian_map_norm E, map_measureReal_apply measurable_norm hmeas_lt]
    rfl
  have hsub : {x : E | ‖x‖ < Real.sqrt d / 2} ⊆
      {x : E | ⟪b x, S.toEuclideanLin (b x)⟫ <
        S.trace - 2 * Real.sqrt ((S * S).trace * t₀)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have hsq : ‖x‖ ^ 2 < (Real.sqrt d / 2) ^ 2 :=
      pow_lt_pow_left₀ hx (norm_nonneg x) (by decide : 2 ≠ 0)
    rw [div_pow, Real.sq_sqrt hd_pos.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
    have h1_lin : S.toEuclideanLin (b x) = b x := by
      ext i
      simp [S, Matrix.toEuclideanLin]
    have hinner_eq : ⟪b x, S.toEuclideanLin (b x)⟫ = ‖x‖ ^ 2 := by
      rw [h1_lin, real_inner_self_eq_norm_sq, b.norm_map]
    have htr1 : S.trace = (d : ℝ) := by simp [S]
    have htr2 : (S * S).trace = (d : ℝ) := by simp [S]
    have hsqrt_term : 2 * Real.sqrt ((S * S).trace * t₀) = 3 * (d : ℝ) / 4 := by
      rw [htr2]
      dsimp only [t₀]
      rw [show (d : ℝ) * (9 * (d : ℝ) / 64) = (3 * (d : ℝ) / 8) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
      ring
    rw [hinner_eq, htr1, hsqrt_term]
    linarith
  have hle_exp : (chiMeasure d 1).real (Iio (Real.sqrt d / 2)) ≤ Real.exp (-9 / 32) := by
    rw [hchi_eq]
    refine (measureReal_mono (μ := stdGaussian E) hsub).trans (htail.trans ?_)
    refine Real.exp_le_exp.mpr ?_
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp only [t₀]
    linarith
  have hexp_bound : Real.exp (-9 / 32 : ℝ) ≤ 32 / 41 := by
    have h1 : (41 / 32 : ℝ) ≤ Real.exp (9 / 32) := by
      linarith [Real.add_one_le_exp (9 / 32 : ℝ)]
    rw [show (-9 / 32 : ℝ) = -(9 / 32) by ring, Real.exp_neg, ← one_div]
    exact (one_div_le_one_div_of_le (by norm_num) h1).trans_eq (by norm_num)
  linarith

/-- **Spherical Lipschitz concentration (`d ≥ 2`)**: for any finite-dimensional real inner product
space `E` of dimension `d ≥ 2`, any `L'`-Lipschitz function `f : sphere (0 : E) 1 → ℝ` (`L' > 0`),
and any `t ≥ 0`,
`(uniformSphereMeasure E).real {u | t ≤ |f u - ∫ y, f y ∂uniformSphereMeasure E|} ≤
  10 * exp (-t ^ 2 * d / (512 * L' ^ 2))`. -/
theorem measureReal_uniformSphereMeasure_abs_sub_integral_ge_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {L' : ℝ≥0} {f : sphere (0 : E) 1 → ℝ}
    (hd : 2 ≤ Module.finrank ℝ E) (hf : LipschitzWith L' f) (hL' : 0 < (L' : ℝ))
    {t : ℝ} (ht : 0 ≤ t) :
    (uniformSphereMeasure E).real {u | t ≤ |f u - ∫ y, f y ∂uniformSphereMeasure E|} ≤
      10 * Real.exp (-t ^ 2 * (Module.finrank ℝ E : ℝ) / (512 * (L' : ℝ) ^ 2)) := by
  have instNontriv : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (lt_of_lt_of_le (by norm_num) hd)
  set d : ℕ := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hd)
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let e : sphere (0 : E) 1 :=
    ⟨NormedSpace.normalize v₀, mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hv₀)⟩
  set m : ℝ := ∫ y, f y ∂uniformSphereMeasure E
  let F : E → ℝ := fun x ↦ radialCutoff d ‖x‖ * (f (sphereDirection e x) - m)
  let KF : ℝ≥0 := ⟨16 * (L' : ℝ) / Real.sqrt d, by positivity⟩
  have hKF : (KF : ℝ) = 16 * (L' : ℝ) / Real.sqrt d := rfl
  have hF_lip : LipschitzWith KF F := radialExtension_lipschitzWith e hf
  let Φ : E → sphere (0 : E) 1 × ℝ := fun x ↦ (sphereDirection e x, ‖x‖)
  have hΦ : Measurable Φ := (measurable_sphereDirection e).prodMk measurable_norm
  have instProbChi : IsProbabilityMeasure (chiMeasure d 1) :=
    isProbabilityMeasure_chiMeasure (Nat.cast_nonneg d) zero_lt_one
  have hf_int : Integrable (fun u : sphere (0 : E) 1 ↦ f u - m) (uniformSphereMeasure E) :=
    (hf.continuous.sub continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hχ_cont : Continuous (radialCutoff d) :=
    continuous_const.max (continuous_const.min
      (((continuous_const.mul continuous_id).div_const (Real.sqrt d)).sub continuous_const))
  have hχ_int : Integrable (radialCutoff d) (chiMeasure d 1) :=
    Integrable.of_bound hχ_cont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun r ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (radialCutoff_nonneg d r)]
      exact radialCutoff_le_one d r)
  have hmean_F : ∫ x, F x ∂stdGaussian E = 0 := by
    let G : sphere (0 : E) 1 × ℝ → ℝ := fun p ↦ (f p.1 - m) * radialCutoff d p.2
    have hF_eq : F = fun x ↦ G (Φ x) := by
      ext x
      dsimp only [F, G, Φ]
      ring
    have hG_int : Integrable G ((uniformSphereMeasure E).prod (chiMeasure d 1)) :=
      hf_int.mul_prod hχ_int
    have hG_map : AEStronglyMeasurable G ((stdGaussian E).map Φ) := by
      rw [stdGaussian_map_sphereDirection_prod_norm e]
      exact hG_int.aestronglyMeasurable
    rw [hF_eq, ← integral_map hΦ.aemeasurable hG_map,
      stdGaussian_map_sphereDirection_prod_norm e]
    change ∫ p : sphere (0 : E) 1 × ℝ, (fun u ↦ f u - m) p.1 * (radialCutoff d) p.2
      ∂((uniformSphereMeasure E).prod (chiMeasure d 1)) = 0
    rw [integral_prod_mul (f := fun u ↦ f u - m) (g := radialCutoff d)]
    have hmean_sph : ∫ u, (f u - m) ∂uniformSphereMeasure E = 0 := by
      rw [integral_sub
        (hf.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (integrable_const m), integral_const, probReal_univ, one_smul, sub_self]
    rw [hmean_sph, zero_mul]
  let A : Set (sphere (0 : E) 1) := {u | t ≤ |f u - m|}
  let B : Set ℝ := Ici (Real.sqrt d / 2)
  have hsub_prod : A ×ˢ B ⊆
      {p : sphere (0 : E) 1 × ℝ | t ≤ |radialCutoff d p.2 * (f p.1 - m)|} := by
    rintro ⟨u, r⟩ ⟨hu, hr⟩
    simp only [A, B, Set.mem_ofPred_eq, Set.mem_Ici] at hu hr ⊢
    rw [radialCutoff_eq_one_of_le hsqrt_pos hr, one_mul]
    exact hu
  have hprod_le : (uniformSphereMeasure E).real A * (chiMeasure d 1).real B ≤
      2 * Real.exp (-t ^ 2 * (d : ℝ) / (512 * (L' : ℝ) ^ 2)) := by
    have hprod_eq : (uniformSphereMeasure E).real A * (chiMeasure d 1).real B =
        ((uniformSphereMeasure E).prod (chiMeasure d 1)).real (A ×ˢ B) := by
      simp only [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
    rw [hprod_eq]
    have hmono := measureReal_mono (μ := (uniformSphereMeasure E).prod (chiMeasure d 1)) hsub_prod
    have hG_meas : MeasurableSet
        {p : sphere (0 : E) 1 × ℝ | t ≤ |radialCutoff d p.2 * (f p.1 - m)|} :=
      measurableSet_le measurable_const
        (continuous_abs.measurable.comp
          ((hχ_cont.measurable.comp measurable_snd).mul
            ((hf.continuous.measurable.comp measurable_fst).sub measurable_const)))
    have hmap_eq : ((uniformSphereMeasure E).prod (chiMeasure d 1)).real
        {p : sphere (0 : E) 1 × ℝ | t ≤ |radialCutoff d p.2 * (f p.1 - m)|} =
        (stdGaussian E).real {x : E | t ≤ |F x - ∫ y, F y ∂stdGaussian E|} := by
      rw [← stdGaussian_map_sphereDirection_prod_norm e, map_measureReal_apply hΦ hG_meas]
      congr 1
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hmean_F, sub_zero, F, Φ]
    rw [hmap_eq] at hmono
    refine hmono.trans ?_
    have hgauss := measureReal_stdGaussian_abs_sub_integral_ge_le_of_lipschitzWith hF_lip ht
    refine hgauss.trans_eq ?_
    congr 2
    rw [hKF, div_pow, mul_pow, Real.sq_sqrt hd_pos.le]
    field_simp [hL'.ne', hd_pos.ne']
    ring
  have hB_ge : (1 / 5 : ℝ) ≤ (chiMeasure d 1).real B := chiMeasure_Ici_half_sqrt_ge hd
  have hmul5 : (1 / 5 : ℝ) * (uniformSphereMeasure E).real A ≤
      2 * Real.exp (-t ^ 2 * (d : ℝ) / (512 * (L' : ℝ) ^ 2)) := by
    calc
      (1 / 5 : ℝ) * (uniformSphereMeasure E).real A
          ≤ (chiMeasure d 1).real B * (uniformSphereMeasure E).real A :=
            mul_le_mul_of_nonneg_right hB_ge measureReal_nonneg
      _ = (uniformSphereMeasure E).real A * (chiMeasure d 1).real B := mul_comm _ _
      _ ≤ 2 * Real.exp (-t ^ 2 * (d : ℝ) / (512 * (L' : ℝ) ^ 2)) := hprod_le
  linarith

private lemma eLuxemburgNorm_uniformSphereMeasure_sub_integral_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hd : 2 ≤ Module.finrank ℝ E)
    {L' : ℝ≥0} {f : sphere (0 : E) 1 → ℝ} (hf : LipschitzWith L' f) :
    MeasureTheory.eLuxemburgNorm (expPowerYoung 2)
        (fun u ↦ f u - ∫ y, f y ∂uniformSphereMeasure E) (uniformSphereMeasure E) ≤
      ENNReal.ofReal (80 * (L' : ℝ) / Real.sqrt (Module.finrank ℝ E)) := by
  have instNontriv : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (lt_of_lt_of_le (by norm_num) hd)
  set d : ℕ := Module.finrank ℝ E
  rcases eq_or_ne L' 0 with rfl | hL'0
  · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
    let u₀ : sphere (0 : E) 1 :=
      ⟨NormedSpace.normalize v₀, mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hv₀)⟩
    have hconst : ∀ u : sphere (0 : E) 1, f u = f u₀ := fun u ↦ by
      have hdist := hf.dist_le_mul u u₀
      simp only [NNReal.coe_zero, zero_mul, dist_le_zero] at hdist
      exact hdist
    have hint : ∫ y, f y ∂uniformSphereMeasure E = f u₀ := by
      simp_rw [hconst]
      simp
    have hzero : (fun u ↦ f u - ∫ y, f y ∂uniformSphereMeasure E) =
        (0 : sphere (0 : E) 1 → ℝ) := by
      ext u
      simp [hconst u, hint]
    rw [hzero, MeasureTheory.eLuxemburgNorm_zero_of_map_zero (expPowerYoung_zero zero_lt_two)]
    exact zero_le
  · have hL' : 0 < (L' : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hL'0)
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hd)
    have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
    set s : ℝ := 16 * Real.sqrt 2 * (L' : ℝ) / Real.sqrt d
    have hs : 0 < s := by positivity
    have hg : AEStronglyMeasurable
        (fun u ↦ f u - ∫ y, f y ∂uniformSphereMeasure E) (uniformSphereMeasure E) :=
      (hf.continuous.sub continuous_const).aestronglyMeasurable
    have htail : ∀ t : ℝ, 0 ≤ t →
        (uniformSphereMeasure E) {u | t ≤ ‖f u - ∫ y, f y ∂uniformSphereMeasure E‖} ≤
          ENNReal.ofReal (10 * Real.exp (-((t / s) ^ 2))) := by
      intro t ht
      rw [← ENNReal.ofReal_toReal (measure_ne_top (uniformSphereMeasure E) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      change (uniformSphereMeasure E).real {u | t ≤ ‖f u - ∫ y, f y ∂uniformSphereMeasure E‖} ≤ _
      have hexp : -((t / s) ^ 2) = -t ^ 2 * (d : ℝ) / (512 * (L' : ℝ) ^ 2) := by
        dsimp only [s]
        rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two,
          Real.sq_sqrt hd_pos.le]
        field_simp [hL'.ne', hd_pos.ne']
        ring
      rw [hexp]
      simpa only [Real.norm_eq_abs] using
        measureReal_uniformSphereMeasure_abs_sub_integral_ge_le hd hf hL' ht
    refine (eLuxemburgNorm_expPowerYoung_two_le_of_tail hg (by norm_num : (0 : ℝ) < 10)
      hs htail).trans (ENNReal.ofReal_le_ofReal ?_)
    have h22 : Real.sqrt 11 * Real.sqrt 2 ≤ 5 := by
      rw [← Real.sqrt_mul (by norm_num), show (11 : ℝ) * 2 = 22 by norm_num,
        ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hconst_le : Real.sqrt (1 + 10) * (16 * Real.sqrt 2) ≤ 80 := by
      rw [show (1 : ℝ) + 10 = 11 by norm_num]
      calc
        Real.sqrt 11 * (16 * Real.sqrt 2) = 16 * (Real.sqrt 11 * Real.sqrt 2) := by ring
        _ ≤ 16 * 5 := mul_le_mul_of_nonneg_left h22 (by norm_num)
        _ = 80 := by norm_num
    rw [show Real.sqrt (1 + 10) * s =
        (Real.sqrt (1 + 10) * (16 * Real.sqrt 2)) * (L' : ℝ) / Real.sqrt d by
      dsimp only [s]
      ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hconst_le (NNReal.coe_nonneg L')) hsqrt_pos.le

/-- **Dimension-normalized spherical Lipschitz concentration (`d ≥ 2`)**: for every
finite-dimensional real inner product space `E` with `2 ≤ Module.finrank ℝ E`,
`IsLipschitzConcentrated (uniformSphereMeasure E) (Module.finrank ℝ E) 80`. -/
theorem isLipschitzConcentrated_uniformSphereMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 2 ≤ Module.finrank ℝ E) :
    IsLipschitzConcentrated (uniformSphereMeasure E) (Module.finrank ℝ E) 80 := by
  rw [isLipschitzConcentrated_def]
  intro L' f _ _ hLip
  have hf_lip : LipschitzWith L' f :=
    lipschitzOnWith_univ.mp (support_uniformSphereMeasure (E := E) ▸ hLip)
  rw [orliczPsiNorm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLuxemburgNorm_uniformSphereMeasure_sub_integral_le hd hf_lip)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end SphericalConcentration

/-! ### 4. Isotropic Spherical Sample Covariance and Subspace Projection Bound -/

section IsotropicCovariance

/-- Explicit constant `700000` in the isotropic spherical sample covariance tail bound. -/
def sphericalCovarianceConst : ℝ := 700000

/-- Definitional unfolding of `sphericalCovarianceConst`. -/
lemma sphericalCovarianceConst_def : sphericalCovarianceConst = 700000 := rfl

private lemma one_div_log_two_le_two : 1 / Real.log 2 ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hexp : Real.exp (1 / 2) ≤ 2 := by
    rw [show (1 / 2 : ℝ) = -(-1 / 2) by ring, Real.exp_neg, ← one_div]
    exact (one_div_le_one_div_of_le (by norm_num) h1).trans_eq (by norm_num)
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (1 / 2)) hexp
  rw [div_le_iff₀ (Real.log_pos one_lt_two)]
  linarith

private lemma nine_pow_le_exp_three_mul (d : ℕ) : (9 : ℝ) ^ d ≤ Real.exp (3 * (d : ℝ)) := by
  have h1 : (7 / 4 : ℝ) ≤ Real.exp (3 / 4) := by
    linarith [Real.add_one_le_exp (3 / 4 : ℝ)]
  have h9 : (9 : ℝ) ≤ Real.exp 3 := by
    have hpow : (7 / 4 : ℝ) ^ 4 ≤ (Real.exp (3 / 4)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) h1 4
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow ⊢
    exact (by norm_num : (9 : ℝ) ≤ 2401 / 256).trans hpow
  calc
    (9 : ℝ) ^ d ≤ (Real.exp 3) ^ d := pow_le_pow_left₀ (by norm_num) h9 d
    _ = Real.exp (3 * (d : ℝ)) := by
      rw [← Real.exp_nat_mul, mul_comm]

private lemma spherical_net_algebra_bound {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    (16 / 9 : ℝ) * (((n : ℝ) / (d : ℝ)) *
      (1 + 12 * 6402 * (Real.sqrt (((n : ℝ) + 4 * (d : ℝ)) / (n : ℝ)) +
        ((n : ℝ) + 4 * (d : ℝ)) / (n : ℝ)))) ≤
      sphericalCovarianceConst * (1 + (n : ℝ) / (d : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set u : ℝ := (n : ℝ) / (d : ℝ)
  have hu : 0 < u := div_pos hn_pos hd_pos
  have hrad_eq : u * Real.sqrt (((n : ℝ) + 4 * (d : ℝ)) / (n : ℝ)) =
      Real.sqrt (u ^ 2 + 4 * u) := by
    nth_rw 1 [← Real.sqrt_sq hu.le]
    rw [← Real.sqrt_mul (sq_nonneg u)]
    congr 1
    dsimp only [u]
    field_simp [hn_pos.ne', hd_pos.ne']
  have hsqrt_le : Real.sqrt (u ^ 2 + 4 * u) ≤ (3 / 2) * u + 1 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (3 / 2) * u + 1)]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [sq_nonneg (2 * u - 1), sq_nonneg u]
  have hlin_eq : u * (((n : ℝ) + 4 * (d : ℝ)) / (n : ℝ)) = u + 4 := by
    dsimp only [u]
    field_simp [hn_pos.ne', hd_pos.ne']
  have hsum_le : u * (Real.sqrt (((n : ℝ) + 4 * (d : ℝ)) / (n : ℝ)) +
      ((n : ℝ) + 4 * (d : ℝ)) / (n : ℝ)) ≤ 5 * (1 + u) := by
    rw [mul_add, hrad_eq, hlin_eq]
    linarith
  have hnet_le : u * (1 + 12 * 6402 * (Real.sqrt (((n : ℝ) + 4 * (d : ℝ)) / (n : ℝ)) +
      ((n : ℝ) + 4 * (d : ℝ)) / (n : ℝ))) ≤ 384121 * (1 + u) := by
    rw [mul_add, mul_one]
    nlinarith
  rw [sphericalCovarianceConst_def]
  nlinarith

private lemma single_dir_bernstein_tail_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hd : 2 ≤ Module.finrank ℝ E) (hn : 1 ≤ n) {v₀ : E} (hv₀ : ‖v₀‖ = 1) :
    let d : ℕ := Module.finrank ℝ E
    let P : Measure (Fin n → sphere (0 : E) 1) :=
      Measure.pi (fun _ : Fin n ↦ uniformSphereMeasure E)
    let x₀ : ℝ := (n : ℝ) + 4 * (d : ℝ)
    let τ : ℝ := 12 * 6402 * (Real.sqrt (x₀ / (n : ℝ)) + x₀ / (n : ℝ))
    P.real {x : Fin n → sphere (0 : E) 1 |
      τ ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, ((d : ℝ) * ⟪(x i : E), v₀⟫ ^ 2 - 1)|} ≤
      2 * Real.exp (-((n : ℝ) + 4 * (d : ℝ))) := by
  intro d P x₀ τ
  have instNontriv : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (lt_of_lt_of_le (by norm_num) hd)
  have instProbSph : IsProbabilityMeasure (uniformSphereMeasure E) :=
    isProbabilityMeasure_uniformSphereMeasure
  have instProbP : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure _
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hd)
  let f₀ : sphere (0 : E) 1 → ℝ := fun u ↦ Real.sqrt d * ⟪(u : E), v₀⟫
  have hf₀_meas : Measurable f₀ := by fun_prop
  let Kf₀ : ℝ≥0 := ⟨Real.sqrt d, Real.sqrt_nonneg d⟩
  have hKf₀ : (Kf₀ : ℝ) = Real.sqrt d := rfl
  have hf₀_lip : LipschitzWith Kf₀ f₀ := by
    refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
    rw [Real.dist_eq, hKf₀]
    dsimp only [f₀]
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg d), ← inner_sub_left]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg d)
    calc
      |⟪(u₁ : E) - (u₂ : E), v₀⟫| ≤ ‖(u₁ : E) - (u₂ : E)‖ * ‖v₀‖ :=
        abs_real_inner_le_norm _ _
      _ = dist u₁ u₂ := by rw [hv₀, mul_one, Subtype.dist_eq, dist_eq_norm]
  have hf₀_mean : ∫ u, f₀ u ∂uniformSphereMeasure E = 0 := by
    have hinner_mean : ∫ u : sphere (0 : E) 1, ⟪(u : E), v₀⟫ ∂uniformSphereMeasure E = 0 := by
      have hcomm : (fun u : sphere (0 : E) 1 ↦ ⟪(u : E), v₀⟫) =
          fun u : sphere (0 : E) 1 ↦ ⟪v₀, (u : E)⟫ :=
        funext fun u ↦ real_inner_comm v₀ (u : E)
      rw [hcomm, integral_inner ((memLp_coe_uniformSphereMeasure 1).integrable le_rfl),
        integral_coe_uniformSphereMeasure, inner_zero_right]
    simp_rw [f₀, integral_const_mul, hinner_mean, mul_zero]
  have hf₀_norm : MeasureTheory.eLuxemburgNorm (expPowerYoung 2) f₀ (uniformSphereMeasure E) ≤
      ENNReal.ofReal 80 := by
    have hle := eLuxemburgNorm_uniformSphereMeasure_sub_integral_le (E := E) hd hf₀_lip
    simp only [hf₀_mean, sub_zero] at hle
    rw [hKf₀, mul_div_cancel_right₀ (80 : ℝ) (Real.sqrt_ne_zero'.mpr hd_pos)] at hle
    exact hle
  let ξ : Fin n → (Fin n → sphere (0 : E) 1) → ℝ :=
    fun i x ↦ (d : ℝ) * ⟪(x i : E), v₀⟫ ^ 2 - 1
  have hξ_indep : iIndepFun ξ P := by
    have hid : iIndepFun (fun (i : Fin n) (x : Fin n → sphere (0 : E) 1) ↦ x i) P :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    exact hid.comp (fun _ u ↦ (d : ℝ) * ⟪(u : E), v₀⟫ ^ 2 - 1) (fun _ ↦ by fun_prop)
  have hξ_meas : ∀ i : Fin n, AEStronglyMeasurable (ξ i) P := fun i ↦ by fun_prop
  have hξ_mean : ∀ i : Fin n, ∫ x, ξ i x ∂P = 0 := fun i ↦ by
    have hmp := (measurePreserving_eval (fun _ : Fin n ↦ uniformSphereMeasure E) i).map_eq
    have hmap_int : ∫ x, ξ i x ∂P =
        ∫ u : sphere (0 : E) 1, ((d : ℝ) * ⟪(u : E), v₀⟫ ^ 2 - 1) ∂uniformSphereMeasure E := by
      rw [← hmp, integral_map (measurable_pi_apply i).aemeasurable
        ((continuous_const.mul ((continuous_subtype_val.inner continuous_const).pow 2)).sub
          continuous_const).aestronglyMeasurable]
    rw [hmap_int]
    have hint_sq : Integrable (fun u : sphere (0 : E) 1 ↦ (d : ℝ) * ⟪(u : E), v₀⟫ ^ 2)
        (uniformSphereMeasure E) := by
      have hmem2 := (memLp_coe_uniformSphereMeasure (E := E) 2).const_inner (𝕜 := ℝ) v₀
      have hsq : Integrable (fun u : sphere (0 : E) 1 ↦ ⟪(u : E), v₀⟫ ^ 2)
          (uniformSphereMeasure E) := by
        refine (hmem2.integrable_mul hmem2).congr (Filter.Eventually.of_forall fun u ↦ ?_)
        simp only [Pi.mul_apply, sq, real_inner_comm v₀ (u : E)]
      exact hsq.const_mul (d : ℝ)
    rw [integral_sub hint_sq (integrable_const 1), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    have hmom : ∫ u : sphere (0 : E) 1, ⟪(u : E), v₀⟫ ^ 2 ∂uniformSphereMeasure E =
        1 / (d : ℝ) := by
      have h := integral_inner_mul_inner_uniformSphereMeasure (E := E) v₀ v₀
      have hsq_comm : (fun u : sphere (0 : E) 1 ↦ ⟪(u : E), v₀⟫ ^ 2) =
          fun u : sphere (0 : E) 1 ↦ ⟪v₀, (u : E)⟫ * ⟪v₀, (u : E)⟫ :=
        funext fun u ↦ by rw [real_inner_comm v₀ (u : E), sq]
      rw [hsq_comm, h, real_inner_self_eq_norm_sq, hv₀, one_pow]
    rw [hmom, mul_one_div_cancel hd_pos.ne', sub_self]
  have hξ_norm : ∀ i : Fin n,
      MeasureTheory.eLuxemburgNorm (expPowerYoung 1) (ξ i) P ≤ ENNReal.ofReal 6402 := fun i ↦ by
    have hmp := (measurePreserving_eval (fun _ : Fin n ↦ uniformSphereMeasure E) i).map_eq
    let Z : (Fin n → sphere (0 : E) 1) → ℝ := fun x ↦ f₀ (x i)
    have hZ_norm : MeasureTheory.eLuxemburgNorm (expPowerYoung 2) Z P ≤ ENNReal.ofReal 80 := by
      have heq := eLuxemburgNorm_expPowerYoung_map (μ := P)
        (measurable_pi_apply i) one_le_two hf₀_meas
      rw [hmp] at heq
      exact heq.symm.trans_le hf₀_norm
    have hZ_sq : (fun x ↦ Z x * Z x) = fun x ↦ (d : ℝ) * ⟪(x i : E), v₀⟫ ^ 2 := by
      ext x
      dsimp only [Z, f₀]
      rw [show Real.sqrt d * ⟪(x i : E), v₀⟫ * (Real.sqrt d * ⟪(x i : E), v₀⟫) =
          (Real.sqrt d) ^ 2 * ⟪(x i : E), v₀⟫ ^ 2 by ring,
        Real.sq_sqrt hd_pos.le]
    have hmul := eLuxemburgNorm_expPowerYoung_one_mul_le (U := Z) (V := Z) (μ := P)
      (by fun_prop) (by fun_prop)
    have hprod_le : MeasureTheory.eLuxemburgNorm (expPowerYoung 1)
        (fun x ↦ (d : ℝ) * ⟪(x i : E), v₀⟫ ^ 2) P ≤ ENNReal.ofReal (80 ^ 2) := by
      rw [← hZ_sq]
      refine hmul.trans ?_
      exact (mul_le_mul' hZ_norm hZ_norm).trans_eq
        (by rw [← ENNReal.ofReal_mul (by norm_num), sq])
    have hconst_le : MeasureTheory.eLuxemburgNorm (expPowerYoung 1)
        (fun _ : Fin n → sphere (0 : E) 1 ↦ (-1 : ℝ)) P ≤ ENNReal.ofReal 2 := by
      refine (eLuxemburgNorm_expPowerYoung_one_const (μ := P) (-1 : ℝ)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      simp only [abs_neg, abs_one]
      exact one_div_log_two_le_two
    have hterm1_meas : AEStronglyMeasurable
        (fun x : Fin n → sphere (0 : E) 1 ↦ (d : ℝ) * ⟪(x i : E), v₀⟫ ^ 2) P :=
      (continuous_const.mul
        (((continuous_subtype_val.comp (continuous_apply i)).inner continuous_const).pow
          2)).aestronglyMeasurable
    have hadd := eLuxemburgNorm_add_le (isYoungFunction_expPowerYoung le_rfl) (μ := P)
      (f := fun x : Fin n → sphere (0 : E) 1 ↦ (d : ℝ) * ⟪(x i : E), v₀⟫ ^ 2)
      (g := fun _ : Fin n → sphere (0 : E) 1 ↦ (-1 : ℝ)) hterm1_meas aestronglyMeasurable_const
    have hξ_eq : ξ i = (fun x : Fin n → sphere (0 : E) 1 ↦ (d : ℝ) * ⟪(x i : E), v₀⟫ ^ 2) +
        (fun _ : Fin n → sphere (0 : E) 1 ↦ (-1 : ℝ)) := by
      ext x
      simp [ξ, sub_eq_add_neg]
    rw [hξ_eq]
    refine hadd.trans ((add_le_add hprod_le hconst_le).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num
  exact bernstein_orliczPsi1_tail_le hn (by norm_num : (0 : ℝ) < 6402)
    (by positivity : 0 < x₀) hξ_indep hξ_meas hξ_mean hξ_norm

/-- **Isotropic spherical sample covariance upper tail bound**: for $n \ge 1$ i.i.d. uniform
unit vectors $x_1, \dots, x_n$ in a $d$-dimensional real inner product space $E$ with $d \ge 2$,
$$\mathbb{P}\Bigl(\exists v \in E,\, \|v\| = 1 \text{ and }
  \sum_{i=1}^n \langle x_i, v \rangle^2 > C_{\mathrm{cov}} (1 + n / d)\Bigr)
  \le 2 \exp(-(n + d)),$$
where `C_cov = sphericalCovarianceConst`. -/
theorem measureReal_pi_uniformSphereMeasure_exists_unit_sum_inner_sq_gt_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} (hd : 2 ≤ Module.finrank ℝ E) (hn : 1 ≤ n) :
    (Measure.pi (fun _ : Fin n ↦ uniformSphereMeasure E)).real
        {x : Fin n → sphere (0 : E) 1 |
          ∃ v : E, ‖v‖ = 1 ∧
            sphericalCovarianceConst * (1 + (n : ℝ) / (Module.finrank ℝ E : ℝ)) <
              ∑ i : Fin n, ⟪(x i : E), v⟫ ^ 2} ≤
      2 * Real.exp (-((n : ℝ) + (Module.finrank ℝ E : ℝ))) := by
  classical
  set d : ℕ := Module.finrank ℝ E
  set P : Measure (Fin n → sphere (0 : E) 1) :=
    Measure.pi (fun _ : Fin n ↦ uniformSphereMeasure E)
  have instNontriv : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (lt_of_lt_of_le (by norm_num) hd)
  have instProbSph : IsProbabilityMeasure (uniformSphereMeasure E) :=
    isProbabilityMeasure_uniformSphereMeasure
  have instProbP : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure _
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hd)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨N₀, hN₀_sub, hN₀_cov, hN₀_card⟩ :=
    exists_finset_isCover_sphere_euclideanSpace d (by norm_num : (1 / 4 : ℝ≥0) ≠ 0)
  let e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] E := (stdOrthonormalBasis ℝ E).repr.symm
  let N : Finset E := N₀.image e
  have hN_card : (N.card : ℝ) ≤ 9 ^ d := by
    have h1 : (N.card : ℝ) ≤ (N₀.card : ℝ) := Nat.cast_le.mpr Finset.card_image_le
    refine h1.trans (hN₀_card.trans_eq ?_)
    norm_num
  have hN_unit : ∀ v₀ ∈ N, ‖v₀‖ = 1 := by
    intro v₀ hv₀
    rcases Finset.mem_image.mp hv₀ with ⟨w, hw, rfl⟩
    rw [e.norm_map]
    exact mem_sphere_zero_iff_norm.mp (hN₀_sub hw)
  have hN_cov : ∀ v : E, ‖v‖ = 1 → ∃ v₀ ∈ N, ‖v - v₀‖ ≤ 1 / 4 := by
    intro v hv
    have hv' : e.symm v ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [mem_sphere_zero_iff_norm, e.symm.norm_map]
      exact hv
    obtain ⟨w, hw, hvw⟩ := hN₀_cov.exists_norm_sub_le hv'
    refine ⟨e w, Finset.mem_image_of_mem e hw, ?_⟩
    have heq : v - e w = e (e.symm v - w) := by simp
    rw [heq, e.norm_map]
    exact hvw
  set x₀ : ℝ := (n : ℝ) + 4 * (d : ℝ)
  set τ : ℝ := 12 * 6402 * (Real.sqrt (x₀ / (n : ℝ)) + x₀ / (n : ℝ))
  let Ebad : E → Set (Fin n → sphere (0 : E) 1) := fun v₀ ↦
    {x : Fin n → sphere (0 : E) 1 |
      τ ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, ((d : ℝ) * ⟪(x i : E), v₀⟫ ^ 2 - 1)|}
  have hsub_union :
      {x : Fin n → sphere (0 : E) 1 |
        ∃ v : E, ‖v‖ = 1 ∧
          sphericalCovarianceConst * (1 + (n : ℝ) / (d : ℝ)) <
            ∑ i : Fin n, ⟪(x i : E), v⟫ ^ 2} ⊆
        ⋃ v₀ ∈ N, Ebad v₀ := by
    intro x hx
    by_contra hx_not
    simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at hx_not
    set M_net : ℝ :=
      Real.sqrt (((n : ℝ) / (d : ℝ)) * (1 + τ))
    let T : E →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      { toFun := fun v ↦ WithLp.toLp 2 (fun i : Fin n ↦ ⟪(x i : E), v⟫)
        map_add' := fun u v ↦ by
          ext i
          simp [inner_add_right]
        map_smul' := fun c v ↦ by
          ext i
          simp [inner_smul_right] }
    let CLM : E →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      ⟨T, T.continuous_of_finiteDimensional⟩
    have hCLM_norm_sq : ∀ v : E, ‖CLM v‖ ^ 2 = ∑ i : Fin n, ⟪(x i : E), v⟫ ^ 2 := fun v ↦ by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [CLM, T, Real.norm_eq_abs, sq_abs]
    have hCLM_net : ∀ v₀ ∈ N, ‖CLM v₀‖ ≤ M_net := fun v₀ hv₀ ↦ by
      have hnot := hx_not v₀ hv₀
      simp only [Ebad, Set.mem_ofPred_eq, not_le] at hnot
      have havg : (n : ℝ)⁻¹ * ∑ i : Fin n, ((d : ℝ) * ⟪(x i : E), v₀⟫ ^ 2 - 1) =
          ((d : ℝ) / (n : ℝ)) * ‖CLM v₀‖ ^ 2 - 1 := by
        rw [hCLM_norm_sq v₀, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        field_simp [hn_pos.ne']
      have hle_tau : ((d : ℝ) / (n : ℝ)) * ‖CLM v₀‖ ^ 2 - 1 ≤ τ :=
        havg ▸ (le_abs_self _).trans hnot.le
      have hsq_le : ‖CLM v₀‖ ^ 2 ≤ ((n : ℝ) / (d : ℝ)) * (1 + τ) := by
        rw [mul_comm, ← mul_div_assoc, le_div_iff₀ hd_pos]
        have hmul := mul_le_mul_of_nonneg_left (by linarith : ((d : ℝ) / (n : ℝ)) * ‖CLM v₀‖ ^ 2 ≤
          1 + τ) hn_pos.le
        calc
          ‖CLM v₀‖ ^ 2 * (d : ℝ) = (n : ℝ) * (((d : ℝ) / (n : ℝ)) * ‖CLM v₀‖ ^ 2) := by
            field_simp [hn_pos.ne']
          _ ≤ (n : ℝ) * (1 + τ) := hmul
          _ = (1 + τ) * (n : ℝ) := mul_comm _ _
      rw [← Real.sqrt_sq (norm_nonneg (CLM v₀))]
      exact Real.sqrt_le_sqrt hsq_le
    have hCLM_op : ‖CLM‖ ≤ (4 / 3 : ℝ) * M_net := by
      have hunit : ∀ v : E, ‖v‖ = 1 → ‖CLM v‖ ≤ M_net + (1 / 4 : ℝ) * ‖CLM‖ := by
        intro v hv
        obtain ⟨v₀, hv₀N, hvv₀⟩ := hN_cov v hv
        have htri : ‖CLM v‖ ≤ ‖CLM v₀‖ + ‖CLM (v - v₀)‖ := by
          calc
            ‖CLM v‖ = ‖CLM v₀ + CLM (v - v₀)‖ := by rw [← map_add, add_sub_cancel]
            _ ≤ ‖CLM v₀‖ + ‖CLM (v - v₀)‖ := norm_add_le _ _
        have hdiff : ‖CLM (v - v₀)‖ ≤ (1 / 4 : ℝ) * ‖CLM‖ := by
          refine (CLM.le_opNorm (v - v₀)).trans ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hvv₀ (norm_nonneg CLM)
        linarith [hCLM_net v₀ hv₀N]
      have hop := ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) hunit
      linarith
    rcases hx with ⟨v, hv, hv_gt⟩
    have hv_norm : ‖CLM v‖ ≤ (4 / 3 : ℝ) * M_net := by
      refine (CLM.le_opNorm v).trans ?_
      rw [hv, mul_one]
      exact hCLM_op
    have hv_sq : ∑ i : Fin n, ⟪(x i : E), v⟫ ^ 2 ≤
        sphericalCovarianceConst * (1 + (n : ℝ) / (d : ℝ)) := by
      rw [← hCLM_norm_sq v]
      have hpow : ‖CLM v‖ ^ 2 ≤ ((4 / 3 : ℝ) * M_net) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg (CLM v)) hv_norm 2
      have hM_sq : ((4 / 3 : ℝ) * M_net) ^ 2 =
          (16 / 9 : ℝ) * (((n : ℝ) / (d : ℝ)) * (1 + τ)) := by
        dsimp only [M_net]
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        norm_num
      exact (hpow.trans_eq hM_sq).trans (spherical_net_algebra_bound hn (by omega))
    exact hv_gt.not_ge hv_sq
  refine (measureReal_mono (μ := P) (h₂ := measure_ne_top P _) hsub_union).trans ?_
  refine (measureReal_biUnion_finset_le N Ebad).trans ?_
  have hterm : ∀ v₀ ∈ N, P.real (Ebad v₀) ≤ 2 * Real.exp (-((n : ℝ) + 4 * (d : ℝ))) :=
    fun v₀ hv₀ ↦ single_dir_bernstein_tail_le hd hn (hN_unit v₀ hv₀)
  calc
    ∑ v₀ ∈ N, P.real (Ebad v₀)
        ≤ ∑ _v₀ ∈ N, (2 * Real.exp (-((n : ℝ) + 4 * (d : ℝ)))) :=
          Finset.sum_le_sum hterm
    _ = (N.card : ℝ) * (2 * Real.exp (-((n : ℝ) + 4 * (d : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (9 : ℝ) ^ d * (2 * Real.exp (-((n : ℝ) + 4 * (d : ℝ)))) :=
          mul_le_mul_of_nonneg_right hN_card (by positivity)
    _ ≤ Real.exp (3 * (d : ℝ)) * (2 * Real.exp (-((n : ℝ) + 4 * (d : ℝ)))) :=
          mul_le_mul_of_nonneg_right (nine_pow_le_exp_three_mul d) (by positivity)
    _ = 2 * Real.exp (-((n : ℝ) + (d : ℝ))) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring

/-- **Deterministic subspace projection trace bound**: if `V` is a submodule of a
finite-dimensional real inner product space `E` and `x : ι → E` satisfies
`∑ i, ⟪x i, v⟫ ^ 2 ≤ C` for every unit vector `v : E` (`0 ≤ C`), then
`∑ i, ‖V.starProjection (x i)‖ ^ 2 ≤ (Module.finrank ℝ V : ℝ) * C`. -/
theorem sum_norm_starProjection_le_of_forall_inner_sq_le
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] (V : Submodule ℝ E) (x : ι → E) {C : ℝ} (hC : 0 ≤ C)
    (hx : ∀ v : E, ‖v‖ = 1 → ∑ i : ι, ⟪x i, v⟫ ^ 2 ≤ C) :
    ∑ i : ι, ‖V.starProjection (x i)‖ ^ 2 ≤ (Module.finrank ℝ V : ℝ) * C := by
  rcases eq_or_ne (Module.finrank ℝ V) 0 with hV | hV
  · have hbot : V = ⊥ := Submodule.finrank_eq_zero.mp hV
    simp only [hbot, Submodule.starProjection_bot, zero_apply, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hC
  · let b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V := stdOrthonormalBasis ℝ V
    have hproj_sq : ∀ i : ι, ‖V.starProjection (x i)‖ ^ 2 =
        ∑ j : Fin (Module.finrank ℝ V), ⟪x i, (b j : E)⟫ ^ 2 := fun i ↦ by
      rw [Submodule.starProjection_apply]
      change ‖V.orthogonalProjectionOnto (x i)‖ ^ 2 = _
      rw [← b.sum_sq_inner_right (V.orthogonalProjectionOnto (x i))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub : ⟪x i - V.starProjection (x i), (b j : E)⟫ = 0 :=
        Submodule.starProjection_inner_eq_zero (x i) (b j : E) (b j).2
      rw [inner_sub_left, sub_eq_zero] at hsub
      change ⟪(b j : E), V.starProjection (x i)⟫ ^ 2 = ⟪x i, (b j : E)⟫ ^ 2
      rw [real_inner_comm _ (b j : E), hsub]
    simp_rw [hproj_sq]
    rw [Finset.sum_comm]
    calc
      ∑ j : Fin (Module.finrank ℝ V), ∑ i : ι, ⟪x i, (b j : E)⟫ ^ 2
          ≤ ∑ _j : Fin (Module.finrank ℝ V), C :=
            Finset.sum_le_sum fun j _ ↦ hx (b j : E) (b.orthonormal.1 j)
      _ = (Module.finrank ℝ V : ℝ) * C := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end IsotropicCovariance

/-! ### 5. Constructive Nontrivial Witness -/

section Witnesses

/-- **Nontrivial spherical Lipschitz concentration witness on `EuclideanSpace ℝ (Fin 3)`**:
under `uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))`, the first coordinate projection
`u ↦ (u : EuclideanSpace ℝ (Fin 3)) 0` is `1`-Lipschitz, centered, non-constant, and satisfies
`IsLipschitzConcentrated (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) 3 80` with
`orliczPsiNorm 2 f μ ≤ 80 / √3`. -/
theorem exists_nontrivial_spherical_lipschitz_concentration :
    let E := EuclideanSpace ℝ (Fin 3)
    let μ := uniformSphereMeasure E
    let f : sphere (0 : E) 1 → ℝ := fun u ↦ (u : E) 0
    IsProbabilityMeasure μ ∧
      IsLipschitzConcentrated μ 3 80 ∧
      LipschitzWith 1 f ∧
      (∫ u, f u ∂μ = 0) ∧
      (∃ u₁ u₂ : sphere (0 : E) 1, f u₁ ≠ f u₂) ∧
      orliczPsiNorm 2 f μ ≤ 80 / Real.sqrt 3 := by
  intro E μ f
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hconc : IsLipschitzConcentrated μ 3 80 := by
    have hd : 2 ≤ Module.finrank ℝ E := by
      rw [finrank_euclideanSpace_fin]
      decide
    simpa [E, μ] using isLipschitzConcentrated_uniformSphereMeasure (E := E) hd
  have hLip : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, dist_eq_norm]
    dsimp only [f]
    rw [← PiLp.sub_apply]
    exact PiLp.norm_apply_le ((u₁ : E) - (u₂ : E)) 0
  have hmean : ∫ u, f u ∂μ = 0 := by
    have hf_eq : f = fun u : sphere (0 : E) 1 ↦ ⟪EuclideanSpace.basisFun (Fin 3) ℝ 0, (u : E)⟫ := by
      ext u
      simp [f, PiLp.inner_apply]
    rw [hf_eq, integral_inner ((memLp_coe_uniformSphereMeasure 1).integrable le_rfl),
      integral_coe_uniformSphereMeasure, inner_zero_right]
  have hnonconst : ∃ u₁ u₂ : sphere (0 : E) 1, f u₁ ≠ f u₂ := by
    let u₁ : sphere (0 : E) 1 := ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0,
      mem_sphere_zero_iff_norm.mpr ((EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0)⟩
    let u₂ : sphere (0 : E) 1 := ⟨EuclideanSpace.basisFun (Fin 3) ℝ 1,
      mem_sphere_zero_iff_norm.mpr ((EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 1)⟩
    refine ⟨u₁, u₂, ?_⟩
    simp [f, u₁, u₂]
  have hnorm : orliczPsiNorm 2 f μ ≤ 80 / Real.sqrt 3 := by
    have hbdd : BddAbove (Set.range fun u ↦ |f u|) := ⟨1, by
      rintro _ ⟨u, rfl⟩
      have hu_le : |((u : E) : EuclideanSpace ℝ (Fin 3)) 0| ≤
          ‖((u : E) : EuclideanSpace ℝ (Fin 3))‖ :=
        PiLp.norm_apply_le ((u : E) : EuclideanSpace ℝ (Fin 3)) (0 : Fin 3)
      exact hu_le.trans_eq (norm_eq_of_mem_sphere u)⟩
    have hsub : (fun u ↦ f u - ∫ y, f y ∂μ) = f :=
      funext fun u ↦ by rw [hmean, sub_zero]
    have hle := hconc.orliczPsiNorm_le hLip.continuous.measurable hbdd hLip.lipschitzOnWith
    rw [hsub, NNReal.coe_one, mul_one] at hle
    norm_num at hle
    exact hle
  exact ⟨hprob, hconc, hLip, hmean, hnonconst, hnorm⟩

end Witnesses

end ProbabilityTheory

end
