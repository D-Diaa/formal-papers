module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic

public section

namespace PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.GaussianSurfaceArea

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Real InnerProductSpace ENNReal NNReal

/-!
# Gaussian Surface Area Foundations in `ℝ^d`

This module develops foundational tools for studying Gaussian surface area and Minkowski
boundary thickenings in `EuclideanSpace ℝ (Fin d)` under the standard Gaussian measure
`stdGaussian`:

- **Inner shrinking and upper Gaussian Minkowski perimeter**: `innerShrinking` and the
  `ℝ≥0∞`-valued `gaussianPerimeter`, together with basic empty/univ/zero API lemmas.
- **One-dimensional standard Gaussian tail and Mills-ratio bounds**:
  `gaussianPDFReal_le_tail_of_le` and `neg_mul_gaussianPDFReal_le_tail`.
- **Orthogonal decomposition and radial scaling of `stdGaussian`**: the measure-preserving
  orthogonal splitting `orthSplit` along a unit vector, hyperplane null-set lemmas
  (`stdGaussian_hyperplane_eq_zero`, `stdGaussian_orth_hyperplane_eq_zero`), radial dilation
  formulas (`stdGaussian_smul_eq_lintegral`, `stdGaussian_real_smul_eq_integral`), the radial
  derivative at scale `1` (`hasDerivAt_stdGaussian_smul`), and the `L¹` norm-squared deviation
  bound `integral_abs_sub_norm_sq_stdGaussian_le`.
- **Half-space polytope facets, normal tubes, and 1D interval-ratio limits**: definitions
  `halfspacePolytope`, `polytopeFacet`, `polytopeOpenFacet`, `polytopeNormalTube`,
  `polytopeFacetArea`, `polytopeSurfaceArea`, pairwise disjointness and Gaussian measure of
  outer normal tubes, facet/open-facet measure equality, and right/left Gaussian interval
  density limits.
-/

/-- The inner `ε`-shrinking of a set `A`: all points `x ∈ A` whose closed `ε`-ball lies in `A`. -/
@[expose] def innerShrinking {E : Type*} [PseudoMetricSpace E] (A : Set E) (ε : ℝ) : Set E :=
  {x ∈ A | Metric.closedBall x ε ⊆ A}

/-- The inner `ε`-shrinking of the empty set is empty. -/
@[simp] lemma innerShrinking_empty {E : Type*} [PseudoMetricSpace E] (ε : ℝ) :
    innerShrinking (∅ : Set E) ε = ∅ := by
  ext x
  simp [innerShrinking]

/-- The inner `ε`-shrinking of `Set.univ` is `Set.univ`. -/
@[simp] lemma innerShrinking_univ {E : Type*} [PseudoMetricSpace E] (ε : ℝ) :
    innerShrinking (Set.univ : Set E) ε = Set.univ := by
  ext x
  simp [innerShrinking]

/-- In a metric space, the `0`-shrinking of any set `A` is `A` itself. -/
@[simp] lemma innerShrinking_zero {E : Type*} [MetricSpace E] (A : Set E) :
    innerShrinking A 0 = A := by
  ext x
  simp [innerShrinking]

/-- The upper Gaussian Minkowski perimeter of a set `A ⊆ EuclideanSpace ℝ (Fin d)`,
defined in `ℝ≥0∞` as `limsup_{ε → 0⁺} γ_d((∂A)^ε) / (2ε)`. -/
@[expose] noncomputable def gaussianPerimeter {d : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  limsup (fun ε : ℝ =>
    stdGaussian (EuclideanSpace ℝ (Fin d)) (Metric.thickening ε (frontier A)) /
      ENNReal.ofReal (2 * ε))
    (𝓝[>] 0)

/-- Definitional unfolding of `gaussianPerimeter`. -/
lemma gaussianPerimeter_def {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) :
    gaussianPerimeter A =
      limsup (fun ε : ℝ =>
        stdGaussian (EuclideanSpace ℝ (Fin d)) (Metric.thickening ε (frontier A)) /
          ENNReal.ofReal (2 * ε))
        (𝓝[>] 0) :=
  rfl

/-- The empty set has zero upper Gaussian Minkowski perimeter. -/
@[simp] lemma gaussianPerimeter_empty (d : ℕ) :
    gaussianPerimeter (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  simp [gaussianPerimeter]

/-- The whole space `Set.univ` has zero upper Gaussian Minkowski perimeter. -/
@[simp] lemma gaussianPerimeter_univ (d : ℕ) :
    gaussianPerimeter (Set.univ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  simp [gaussianPerimeter]

/-! ### Section 1: One-dimensional standard Gaussian tail and Mills ratio bounds -/

/-- One-dimensional standard Gaussian Mills-ratio upper bound: for any `M ≥ 0` and `t ≤ M`,
the standard normal density satisfies `φ(t) ≤ (M + 1) * γ₁((t, ∞))`. -/
lemma gaussianPDFReal_le_tail_of_le {t M : ℝ} (hM : 0 ≤ M) (ht : t ≤ M) :
    gaussianPDFReal 0 1 t ≤ (M + 1) * (gaussianReal 0 1).real (Set.Ioi t) := by
  have hφ_cont : Continuous (gaussianPDFReal 0 1) := by
    unfold gaussianPDFReal
    fun_prop
  have hφ_nonneg : ∀ u : ℝ, 0 ≤ gaussianPDFReal 0 1 u := gaussianPDFReal_nonneg 0 1
  have hφ_int : Integrable (gaussianPDFReal 0 1) volume := integrable_gaussianPDFReal 0 1
  have hφ_le_zero : ∀ u : ℝ, gaussianPDFReal 0 1 u ≤ gaussianPDFReal 0 1 0 := fun u => by
    simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith [sq_nonneg u]
  have hmeas : ∀ s : ℝ, (gaussianReal 0 1).real (Set.Ioi s) =
      ∫ u in Set.Ioi s, gaussianPDFReal 0 1 u := fun s => by
    rw [Measure.real, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      withDensity_apply _ measurableSet_Ioi]
    symm
    exact integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall hφ_nonneg) hφ_cont.aestronglyMeasurable
  by_cases ht0 : 0 ≤ t
  · -- Case t ≥ 0: prove φ(t) ≤ (t + 1) * γ₁(Ioi t) ≤ (M + 1) * γ₁(Ioi t)
    have hstep : gaussianPDFReal 0 1 t ≤ (t + 1) * (gaussianReal 0 1).real (Set.Ioi t) := by
      rw [hmeas t, mul_comm (t + 1), ← div_le_iff₀ (by linarith : (0 : ℝ) < t + 1)]
      let φ : ℝ → ℝ := gaussianPDFReal 0 1
      let F : ℝ → ℝ := fun u => -φ u / (u + 1)
      let f : ℝ → ℝ := fun u => φ u * (u ^ 2 + u + 1) / (u + 1) ^ 2
      have hφ_eq : ∀ u : ℝ, φ u = (√(2 * π))⁻¹ * Real.exp (-u ^ 2 / 2) := fun u => by
        simp [φ, gaussianPDFReal_def]
      have hφ_deriv : ∀ u : ℝ, HasDerivAt φ (-u * φ u) u := fun u => by
        have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-u) u := by
          have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
            simpa using hasDerivAt_pow 2 u
          convert (hsq.neg).div_const (2 : ℝ) using 1
          ring
        have h2 := (h1.exp).const_mul (√(2 * π))⁻¹
        have hfun : (fun x => (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2)) = φ :=
          funext fun x => (hφ_eq x).symm
        rw [hfun] at h2
        convert h2 using 1
        rw [hφ_eq u]
        ring
      have hF_deriv : ∀ u : ℝ, u + 1 ≠ 0 → HasDerivAt F (f u) u := fun u hu => by
        have h1 : HasDerivAt (fun x => -φ x) (-(-u * φ u)) u := (hφ_deriv u).neg
        have h2 : HasDerivAt (fun x => x + 1) 1 u := (hasDerivAt_id u).add_const 1
        convert h1.div h2 hu using 1
        simp only [f]
        ring
      have hR_bound : ∀ R : ℝ, t ≤ R →
          φ t / (t + 1) - φ R / (R + 1) ≤ ∫ u in Set.Ioi t, φ u := fun R htR => by
        have hsub : F R - F t = φ t / (t + 1) - φ R / (R + 1) := by
          simp only [F]; ring
        rw [← hsub]
        have hf_cont : ContinuousOn f (Set.uIcc t R) := by
          rw [Set.uIcc_of_le htR]
          refine ContinuousOn.div ?_ ?_ (fun u hu => pow_ne_zero 2 (by linarith [hu.1]))
          · exact hφ_cont.continuousOn.mul (by fun_prop)
          · fun_prop
        have hFTC : ∫ u in t..R, f u = F R - F t :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun u hu => hF_deriv u (by rw [Set.uIcc_of_le htR] at hu; linarith [hu.1]))
            hf_cont.intervalIntegrable
        rw [← hFTC]
        have hmono1 : ∫ u in t..R, f u ≤ ∫ u in t..R, φ u := by
          apply intervalIntegral.integral_mono_on htR hf_cont.intervalIntegrable
            hφ_cont.continuousOn.intervalIntegrable
          intro u hu
          have hu0 : 0 ≤ u := le_trans ht0 hu.1
          have hden : 0 < (u + 1) ^ 2 := by positivity
          rw [show f u = φ u * (u ^ 2 + u + 1) / (u + 1) ^ 2 from rfl, div_le_iff₀ hden]
          have hpoly : u ^ 2 + u + 1 ≤ (u + 1) ^ 2 := by nlinarith
          nlinarith [hφ_nonneg u]
        have hmono2 : ∫ u in t..R, φ u ≤ ∫ u in Set.Ioi t, φ u := by
          rw [intervalIntegral.integral_of_le htR]
          exact setIntegral_mono_set hφ_int.integrableOn
            (Filter.Eventually.of_forall hφ_nonneg)
            (Filter.Eventually.of_forall fun u hu => hu.1)
        exact le_trans hmono1 hmono2
      refine le_of_forall_pos_le_add fun ε hε => ?_
      set R := max t (φ 0 / ε)
      have htR : t ≤ R := le_max_left _ _
      have hR1 : 0 < R + 1 := by linarith
      have hR_tail : φ R / (R + 1) ≤ ε := by
        rw [div_le_iff₀ hR1]
        have h1 : φ R ≤ φ 0 := hφ_le_zero R
        have h2 : φ 0 / ε ≤ R := le_max_right _ _
        have h3 : φ 0 ≤ ε * R := by rwa [div_le_iff₀ hε, mul_comm] at h2
        nlinarith
      linarith [hR_bound R htR]
    have htail_nonneg : 0 ≤ (gaussianReal 0 1).real (Set.Ioi t) := by positivity
    nlinarith
  · -- Case t < 0: φ(t) ≤ 1/√(2π) ≤ 1/2 = γ₁(Ioi 0) ≤ (M + 1) * γ₁(Ioi t)
    push Not at ht0
    have hhalf : (gaussianReal 0 1).real (Set.Ioi (0 : ℝ)) = 1 / 2 := by
      rw [hmeas 0]
      have htotal : ∫ u, gaussianPDFReal 0 1 u = 1 :=
        integral_gaussianPDFReal_eq_one 0 one_ne_zero
      have hsplit : ∫ u, gaussianPDFReal 0 1 u =
          (∫ u in Set.Iic (0 : ℝ), gaussianPDFReal 0 1 u) +
          (∫ u in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 u) := by
        rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          hφ_int.integrableOn hφ_int.integrableOn, Set.Iic_union_Ioi, Measure.restrict_univ]
      have hsymm : ∫ u in Set.Iic (0 : ℝ), gaussianPDFReal 0 1 u =
          ∫ u in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 u := by
        have heven : ∀ u : ℝ, gaussianPDFReal 0 1 (-u) = gaussianPDFReal 0 1 u := fun u => by
          simp [gaussianPDFReal_def]
        have hcomp := integral_comp_neg_Ioi (c := (0 : ℝ)) (f := gaussianPDFReal 0 1)
        simp only [neg_zero, heven] at hcomp
        exact hcomp.symm
      linarith
    have hφ0_le : gaussianPDFReal 0 1 0 ≤ 1 / 2 := by
      rw [gaussianPDFReal_def]
      simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
        zero_div, Real.exp_zero, mul_one, NNReal.coe_one]
      rw [inv_eq_one_div, one_div_le_one_div (Real.sqrt_pos.mpr (by positivity)) (by norm_num)]
      have hpi : (2 : ℝ) ≤ π := Real.two_le_pi
      calc (2 : ℝ) = √4 := by norm_num
        _ ≤ √(2 * π) := Real.sqrt_le_sqrt (by linarith)
    have hmono : (gaussianReal 0 1).real (Set.Ioi (0 : ℝ)) ≤
        (gaussianReal 0 1).real (Set.Ioi t) := by
      rw [hmeas 0, hmeas t]
      exact setIntegral_mono_set hφ_int.integrableOn
        (Filter.Eventually.of_forall hφ_nonneg)
        (Filter.Eventually.of_forall fun u hu => lt_trans ht0 hu)
    have htail_ge : (1 / 2 : ℝ) ≤ (gaussianReal 0 1).real (Set.Ioi t) := by linarith
    have h1 : gaussianPDFReal 0 1 t ≤ 1 / 2 := le_trans (hφ_le_zero t) hφ0_le
    nlinarith

/-- For `t ≤ 0`, the product `(-t) * φ(t)` is bounded above by the upper standard Gaussian tail
`γ₁((t, ∞))`. -/
lemma neg_mul_gaussianPDFReal_le_tail {t : ℝ} (ht : t ≤ 0) :
    (-t) * gaussianPDFReal 0 1 t ≤ (gaussianReal 0 1).real (Set.Ioi t) := by
  have h1 : (-t) * gaussianPDFReal 0 1 t ≤ (√(2 * π))⁻¹ := by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have h_exp : -t ≤ Real.exp (t ^ 2 / 2) := by
      have := Real.add_one_le_exp (t ^ 2 / 2)
      nlinarith [sq_nonneg (t + 1)]
    calc (-t) * ((√(2 * π))⁻¹ * Real.exp (-t ^ 2 / 2))
        = (√(2 * π))⁻¹ * ((-t) * Real.exp (-(t ^ 2 / 2))) := by rw [neg_div]; ring
      _ ≤ (√(2 * π))⁻¹ * (Real.exp (t ^ 2 / 2) * Real.exp (-(t ^ 2 / 2))) := by gcongr
      _ = (√(2 * π))⁻¹ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have h2 : (√(2 * π))⁻¹ ≤ 1 / 2 := by
    have h2pi : (2 : ℝ) ≤ √(2 * π) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith [Real.two_le_pi]
    calc (√(2 * π))⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2pi
      _ = 1 / 2 := by norm_num
  have hsymm : (gaussianReal 0 1) (Set.Ioi 0) = (gaussianReal 0 1) (Set.Iio 0) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      withDensity_apply _ measurableSet_Ioi, withDensity_apply _ measurableSet_Iio]
    conv_lhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    rw [setLIntegral_map measurableSet_Ioi (by measurability) measurable_neg]
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi 0 = Set.Iio 0 := by
      ext x; simp
    rw [hpre]
    refine setLIntegral_congr_fun measurableSet_Iio (fun x _ => ?_)
    simp [gaussianPDF, gaussianPDFReal]
  have hhalf : (gaussianReal 0 1).real (Set.Ioi 0) = 1 / 2 := by
    have hdisj : Disjoint (Set.Ioi (0 : ℝ)) (Set.Iio 0) :=
      Set.disjoint_left.2 fun x hx1 hx2 => lt_asymm hx1 hx2
    have hunion : Set.Ioi (0 : ℝ) ∪ Set.Iio 0 = ({0} : Set ℝ)ᶜ := by
      ext x
      simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iio, Set.mem_compl_iff, Set.mem_singleton_iff]
      constructor
      · rintro (h | h) <;> linarith
      · intro h; exact (lt_or_gt_of_ne h).symm
    have hzero : (gaussianReal 0 1).real ({0} : Set ℝ) = 0 := by
      rw [measureReal_def, gaussianReal_of_var_ne_zero 0 one_ne_zero,
        withDensity_apply _ (measurableSet_singleton 0),
        Measure.restrict_singleton, Real.volume_singleton]
      simp
    have hadd := measureReal_union hdisj measurableSet_Iio (μ := gaussianReal 0 1)
    rw [hunion] at hadd
    have hcompl :
        (gaussianReal 0 1).real ({0} : Set ℝ)ᶜ + (gaussianReal 0 1).real ({0} : Set ℝ) = 1 := by
      rw [← measureReal_union disjoint_compl_left (measurableSet_singleton 0),
        Set.compl_union_self]
      simp [measureReal_def]
    have hsymm_real : (gaussianReal 0 1).real (Set.Ioi 0) = (gaussianReal 0 1).real (Set.Iio 0)
        := by
      simp [measureReal_def, hsymm]
    linarith
  exact le_trans h1 (le_trans h2 (hhalf ▸ measureReal_mono (Set.Ioi_subset_Ioi ht)))

/-! ### Section 2: Orthogonal decomposition and radial derivative of `stdGaussian` -/

/-- Orthogonal splitting of `EuclideanSpace ℝ (Fin d)` along a vector `u` into
`ℝ × (ℝ ∙ u)ᗮ`. -/
@[expose] noncomputable def orthSplit {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) → ℝ × (ℝ ∙ u)ᗮ :=
  fun x => (⟪x, u⟫_ℝ, (ℝ ∙ u)ᗮ.orthogonalProjectionOnto x)

/-- For a unit vector `u ∈ ℝ^d`, `orthSplit u` pushes `stdGaussian` forward to the product
`(gaussianReal 0 1).prod (stdGaussian (ℝ ∙ u)ᗮ)`. -/
lemma measurePreserving_orthSplit {d : ℕ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) :
    MeasurePreserving (orthSplit u)
      (stdGaussian (EuclideanSpace ℝ (Fin d)))
      ((gaussianReal 0 1).prod (stdGaussian (ℝ ∙ u)ᗮ)) := by
  have hmeas : Measurable (orthSplit u) :=
    (Continuous.prodMk (continuous_id.inner continuous_const)
      (ℝ ∙ u)ᗮ.orthogonalProjectionOnto.continuous).measurable
  refine ⟨hmeas, ?_⟩
  have : IsProbabilityMeasure
      (Measure.map (orthSplit u) (stdGaussian (EuclideanSpace ℝ (Fin d)))) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  apply Measure.ext_of_charFunDual
  ext L
  let s₀ : ℝ := L (1, 0)
  let v₀ : (ℝ ∙ u)ᗮ :=
    (InnerProductSpace.toDual ℝ (ℝ ∙ u)ᗮ).symm (L.comp (ContinuousLinearMap.inr ℝ ℝ (ℝ ∙ u)ᗮ))
  have hL : ∀ (s : ℝ) (v : (ℝ ∙ u)ᗮ), L (s, v) = s * s₀ + ⟪v, v₀⟫_ℝ := by
    intro s v
    have h1 : (s, v) = s • ((1 : ℝ), (0 : (ℝ ∙ u)ᗮ)) + ((0 : ℝ), v) := by
      apply Prod.ext <;> simp
    rw [h1, map_add, map_smul, smul_eq_mul, real_inner_comm v₀ v]
    congr 1
    change L.comp (ContinuousLinearMap.inr ℝ ℝ (ℝ ∙ u)ᗮ) v = ⟪v₀, v⟫_ℝ
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ)]
    simp [v₀]
  have hLx : ∀ x : EuclideanSpace ℝ (Fin d),
      L (orthSplit u x) = ⟪x, s₀ • u + (v₀ : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
    intro x
    rw [orthSplit, hL, inner_add_right, inner_smul_right, mul_comm s₀]
    congr 1
    have hv₀ : ((ℝ ∙ u)ᗮ.starProjection (v₀ : EuclideanSpace ℝ (Fin d))) = v₀ :=
      congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v₀)
    change ⟪(ℝ ∙ u)ᗮ.starProjection x, (v₀ : EuclideanSpace ℝ (Fin d))⟫_ℝ = _
    rw [Submodule.inner_starProjection_left_eq_right, hv₀]
  have horth : ⟪s₀ • u, (v₀ : EuclideanSpace ℝ (Fin d))⟫_ℝ = 0 := by
    rw [inner_smul_left, conj_trivial,
      Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self u) v₀.2, mul_zero]
  have hpyth : ‖s₀ • u + (v₀ : EuclideanSpace ℝ (Fin d))‖ ^ 2 = s₀ ^ 2 + ‖v₀‖ ^ 2 := by
    rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, hu, mul_one,
      sq_abs]
    rfl
  have hcont : Continuous (fun p : ℝ × (ℝ ∙ u)ᗮ => Complex.exp ((L p : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)
  have hint : Integrable (fun p : ℝ × (ℝ ∙ u)ᗮ => Complex.exp ((L p : ℂ) * Complex.I))
      ((gaussianReal 0 1).prod (stdGaussian (ℝ ∙ u)ᗮ)) :=
    Integrable.of_bound hcont.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => by simp [Complex.norm_exp_ofReal_mul_I])
  rw [charFunDual_apply, integral_map hmeas.aemeasurable hcont.aestronglyMeasurable,
    charFunDual_apply, integral_prod _ hint]
  have hLHS : ∫ x, Complex.exp ((L (orthSplit u x) : ℂ) * Complex.I)
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      charFun (stdGaussian (EuclideanSpace ℝ (Fin d)))
        (s₀ • u + (v₀ : EuclideanSpace ℝ (Fin d))) := by
    rw [charFun_apply]
    congr 1 with x
    rw [hLx]
  have hRHS : ∫ s, (∫ v, Complex.exp ((L (s, v) : ℂ) * Complex.I) ∂stdGaussian (ℝ ∙ u)ᗮ)
      ∂gaussianReal 0 1 =
      charFun (gaussianReal 0 1) s₀ * charFun (stdGaussian (ℝ ∙ u)ᗮ) v₀ := by
    have hinner : ∀ s : ℝ,
        ∫ v, Complex.exp ((L (s, v) : ℂ) * Complex.I) ∂stdGaussian (ℝ ∙ u)ᗮ =
          Complex.exp ((s₀ : ℂ) * (s : ℂ) * Complex.I) * charFun (stdGaussian (ℝ ∙ u)ᗮ) v₀ := by
      intro s
      rw [charFun_apply, ← integral_const_mul]
      congr 1 with v
      rw [hL, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [hinner]
    rw [integral_mul_const, charFun_apply_real]
  rw [hLHS, hRHS, charFun_stdGaussian, charFun_gaussianReal, charFun_stdGaussian,
    ← Complex.exp_add]
  congr 1
  have hpythC : (‖s₀ • u + (v₀ : EuclideanSpace ℝ (Fin d))‖ : ℂ) ^ 2 =
      (s₀ : ℂ) ^ 2 + (‖v₀‖ : ℂ) ^ 2 := by
    exact_mod_cast hpyth
  rw [hpythC]
  push_cast
  ring

/-- Every affine hyperplane `{x | ⟪x, u⟫_ℝ = t}` with unit normal `u` has standard Gaussian
measure zero. -/
lemma stdGaussian_hyperplane_eq_zero {d : ℕ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (t : ℝ) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) {x | ⟪x, u⟫_ℝ = t} = 0 := by
  have hmp := measurePreserving_orthSplit hu
  have hpre : {x : EuclideanSpace ℝ (Fin d) | ⟪x, u⟫_ℝ = t} =
      orthSplit u ⁻¹' ({t} ×ˢ Set.univ) := by
    ext x
    simp [orthSplit]
  rw [hpre,
    hmp.measure_preimage ((measurableSet_singleton t).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.prod_prod, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    withDensity_apply _ (measurableSet_singleton t),
    setLIntegral_measure_zero _ _ (by simp), zero_mul]

private lemma stdGaussian_real_eq_integral_orthSplit {d : ℕ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real S =
      ∫ y : (ℝ ∙ u)ᗮ,
        (∫ τ : ℝ, Set.indicator S (fun _ => gaussianPDFReal 0 1 τ) (τ • u + (y : _)))
          ∂stdGaussian (ℝ ∙ u)ᗮ := by
  have hinv : ∀ x : EuclideanSpace ℝ (Fin d),
      ⟪x, u⟫_ℝ • u + ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin d)) = x := by
    intro x
    have hmem : x - ⟪x, u⟫_ℝ • u ∈ (ℝ ∙ u)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      rw [Submodule.mem_span_singleton] at hw
      rcases hw with ⟨c, rfl⟩
      rw [inner_smul_left, inner_sub_right, inner_smul_right, real_inner_comm,
        real_inner_self_eq_norm_sq, hu]
      simp
    have h1 : (ℝ ∙ u)ᗮ.orthogonalProjectionOnto (⟪x, u⟫_ℝ • u) = 0 := by
      rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
    have h2 : ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto (x - ⟪x, u⟫_ℝ • u) : EuclideanSpace ℝ (Fin d)) =
        x - ⟪x, u⟫_ℝ • u :=
      congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hmem⟩)
    have h3 : ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin d)) =
        x - ⟪x, u⟫_ℝ • u := by
      have hx : x = ⟪x, u⟫_ℝ • u + (x - ⟪x, u⟫_ℝ • u) := by abel
      conv_lhs => rw [hx, map_add, h1, zero_add]
      exact h2
    rw [h3]
    abel
  have hcont : Continuous (fun p : ℝ × (ℝ ∙ u)ᗮ => p.1 • u + (p.2 : EuclideanSpace ℝ (Fin d))) :=
    (continuous_fst.smul continuous_const).add (continuous_subtype_val.comp continuous_snd)
  have hmeas : Measurable (fun p : ℝ × (ℝ ∙ u)ᗮ =>
      S.indicator (fun _ => (1 : ℝ)) (p.1 • u + (p.2 : EuclideanSpace ℝ (Fin d)))) :=
    (measurable_const.indicator hS).comp hcont.measurable
  have hmp := measurePreserving_orthSplit hu
  have h_eq : (stdGaussian (EuclideanSpace ℝ (Fin d))).real S =
      ∫ p : ℝ × (ℝ ∙ u)ᗮ, S.indicator (fun _ => (1 : ℝ)) (p.1 • u + (p.2 : _))
        ∂((gaussianReal 0 1).prod (stdGaussian (ℝ ∙ u)ᗮ)) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas.aestronglyMeasurable]
    simp only [orthSplit, hinv, integral_indicator_const (1 : ℝ) hS, smul_eq_mul, mul_one]
  have hint : Integrable (fun p : ℝ × (ℝ ∙ u)ᗮ =>
      S.indicator (fun _ => (1 : ℝ)) (p.1 • u + (p.2 : EuclideanSpace ℝ (Fin d))))
      ((gaussianReal 0 1).prod (stdGaussian (ℝ ∙ u)ᗮ)) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
    by_cases hp : p.1 • u + (p.2 : EuclideanSpace ℝ (Fin d)) ∈ S <;> simp [hp]
  rw [h_eq, integral_prod_symm _ hint]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => by simp [gaussianPDF])]
  congr 1
  ext τ
  rw [smul_eq_mul]
  by_cases hτ : τ • u + (y : EuclideanSpace ℝ (Fin d)) ∈ S <;>
    simp [hτ, gaussianPDF, gaussianPDFReal_nonneg]

/-- For non-collinear unit vectors `u, v ∈ ℝ^d`, the slice of the hyperplane `{x | ⟪x, v⟫_ℝ = t_v}`
inside `t_u • u + (ℝ ∙ u)ᗮ` has standard Gaussian measure zero in `(ℝ ∙ u)ᗮ`. -/
lemma stdGaussian_orth_hyperplane_eq_zero {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hne : v ≠ u) (hneg : v ≠ -u) (t_u t_v : ℝ) :
    stdGaussian (ℝ ∙ u)ᗮ {y : (ℝ ∙ u)ᗮ | ⟪t_u • u + (y : _), v⟫_ℝ = t_v} = 0 := by
  let w : EuclideanSpace ℝ (Fin d) := ↑((ℝ ∙ u)ᗮ.orthogonalProjectionOnto v)
  have hw : w ≠ 0 := by
    intro hw0
    have hproj0 : (ℝ ∙ u)ᗮ.orthogonalProjectionOnto v = 0 := Subtype.ext hw0
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal] at hproj0
    rcases Submodule.mem_span_singleton.mp hproj0 with ⟨c, hc⟩
    have hc_abs : |c| = 1 := by
      have h1 : ‖c • u‖ = 1 := by rw [hc, hv]
      simpa [norm_smul, hu] using h1
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hc_abs with rfl | rfl
    · exact hne (by simpa using hc.symm)
    · exact hneg (by simpa using hc.symm)
  have hw_norm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  let w' : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
  have hw' : ‖w'‖ = 1 := by
    simp [w', norm_smul, inv_mul_cancel₀ hw_norm]
  let S : Set (ℝ ∙ u)ᗮ := {y : (ℝ ∙ u)ᗮ | ⟪t_u • u + (y : _), v⟫_ℝ = t_v}
  have hS_meas : MeasurableSet S :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  have hpre : orthSplit u ⁻¹' (Set.univ ×ˢ S) =
      {x : EuclideanSpace ℝ (Fin d) | ⟪x, w'⟫_ℝ = ‖w‖⁻¹ * (t_v - t_u * ⟪u, v⟫_ℝ)} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, S, Set.mem_ofPred_eq,
      orthSplit, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    have hproj : ⟪((ℝ ∙ u)ᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin d)), v⟫_ℝ = ⟪x, w⟫_ℝ
        := by
      have h1 : ⟪((ℝ ∙ u)ᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin d)), v - w⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal
          ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto x).2 (Submodule.sub_starProjection_mem_orthogonal v)
      have h2 : ⟪x - ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin d)), w⟫_ℝ = 0 :=
        Submodule.inner_left_of_mem_orthogonal
          ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto v).2 (Submodule.sub_starProjection_mem_orthogonal x)
      rw [inner_sub_right] at h1
      rw [inner_sub_left] at h2
      linarith
    rw [hproj, show ⟪x, w'⟫_ℝ = ‖w‖⁻¹ * ⟪x, w⟫_ℝ by simp [w', inner_smul_right]]
    constructor
    · intro h
      rw [show ⟪x, w⟫_ℝ = t_v - t_u * ⟪u, v⟫_ℝ by linarith]
    · intro h
      have h1 : ⟪x, w⟫_ℝ = t_v - t_u * ⟪u, v⟫_ℝ := by
        have := congr_arg (‖w‖ * ·) h
        simp only [mul_inv_cancel_left₀ hw_norm] at this
        exact this
      linarith
  have hmp := (measurePreserving_orthSplit hu).measure_preimage
    (MeasurableSet.univ.prod hS_meas).nullMeasurableSet
  rw [hpre, stdGaussian_hyperplane_eq_zero hw', Measure.prod_prod, measure_univ, one_mul] at hmp
  exact hmp.symm


/-- Radon–Nikodym density of the scaled 1D standard Gaussian `(r⁻¹ * ·)_* γ₁` (`r > 0`) with
respect to `γ₁`. -/
lemma gaussianReal_map_inv_mul_eq_withDensity {r : ℝ} (hr : 0 < r) :
    (gaussianReal 0 1).map (r⁻¹ * ·) =
      (gaussianReal 0 1).withDensity
        (fun t => ENNReal.ofReal (r * Real.exp ((1 - r ^ 2) * t ^ 2 / 2))) := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hv : NNReal.mk (r⁻¹ ^ 2) (sq_nonneg _) ≠ 0 := by
    intro h
    have : r⁻¹ ^ 2 = 0 := congrArg NNReal.toReal h
    exact hr0 (inv_eq_zero.mp (sq_eq_zero_iff.mp this))
  rw [gaussianReal_map_const_mul, mul_zero, mul_one,
    gaussianReal_of_var_ne_zero 0 hv, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  congr 1
  ext t
  simp only [Pi.mul_apply, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 t)]
  congr 1
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, NNReal.coe_mk]
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π),
    Real.sqrt_sq (inv_nonneg.mpr hr.le), mul_inv, inv_inv]
  have hexp :
      Real.exp (-t ^ 2 / 2) * Real.exp ((1 - r ^ 2) * t ^ 2 / 2) =
        Real.exp (-t ^ 2 / (2 * r⁻¹ ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  calc
    (√(2 * π))⁻¹ * r * Real.exp (-t ^ 2 / (2 * r⁻¹ ^ 2))
      = (√(2 * π))⁻¹ * r * (Real.exp (-t ^ 2 / 2) * Real.exp ((1 - r ^ 2) * t ^ 2 / 2)) := by
          rw [hexp]
    _ = (√(2 * π))⁻¹ * Real.exp (-t ^ 2 / 2) * (r * Real.exp ((1 - r ^ 2) * t ^ 2 / 2)) := by
          ring

/-- Radial dilation formula for `stdGaussian` in `ℝ^d`: for measurable `P` and `r > 0`,
`γ_d(r • P) = ∫⁻ x in P, r^d * exp((1 - r²) * ‖x‖² / 2) ∂γ_d`. -/
lemma stdGaussian_smul_eq_lintegral {d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : MeasurableSet P) {r : ℝ} (hr : 0 < r) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) {x | r⁻¹ • x ∈ P} =
      ∫⁻ x in P, ENNReal.ofReal (r ^ d * Real.exp ((1 - r ^ 2) * ‖x‖ ^ 2 / 2))
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  let g : ℝ → ℝ := fun t => r * Real.exp ((1 - r ^ 2) * t ^ 2 / 2)
  have hg_nonneg : ∀ t, 0 ≤ g t := fun t => by positivity
  have hg_meas : Measurable g := by fun_prop
  have hg_int : Integrable g (gaussianReal 0 1) := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg_nonneg)]
    have h1 := congrArg (fun μ : Measure ℝ => μ Set.univ)
      (gaussianReal_map_inv_mul_eq_withDensity hr)
    simp only [Measure.map_apply (measurable_const_mul r⁻¹) MeasurableSet.univ, Set.preimage_univ,
      measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    rw [← h1]
    exact ENNReal.one_lt_top
  have hpi_wd :
      Measure.pi (fun _ : Fin d => (gaussianReal 0 1).withDensity (fun t => ENNReal.ofReal (g t))) =
        (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).withDensity
          (fun y => ENNReal.ofReal (∏ i : Fin d, g (y i))) := by
    refine Measure.pi_eq fun s hs => ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
      ← lintegral_indicator (MeasurableSet.univ_pi hs)]
    have hind : ∀ y : Fin d → ℝ,
        (Set.univ.pi s).indicator (fun y => ENNReal.ofReal (∏ i : Fin d, g (y i))) y =
          ENNReal.ofReal (∏ i : Fin d, (s i).indicator g (y i)) := by
      intro y
      by_cases hy : y ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem hy]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Set.indicator_of_mem (hy i (Set.mem_univ i))]
      · rw [Set.indicator_of_notMem hy]
        simp only [Set.mem_univ_pi, not_forall] at hy
        rcases hy with ⟨i, hi⟩
        have hzero : ∏ j : Fin d, (s j).indicator g (y j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
        rw [hzero, ENNReal.ofReal_zero]
    simp_rw [hind]
    have hind_int : ∀ i : Fin d, Integrable ((s i).indicator g) (gaussianReal 0 1) :=
      fun i => hg_int.indicator (hs i)
    have hprod_int : Integrable (fun y : Fin d → ℝ => ∏ i : Fin d, (s i).indicator g (y i))
        (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) :=
      Integrable.fintype_prod hind_int
    have hprod_nonneg : ∀ y : Fin d → ℝ, 0 ≤ ∏ i : Fin d, (s i).indicator g (y i) :=
      fun y => Finset.prod_nonneg fun i _ => Set.indicator_nonneg (fun t _ => hg_nonneg t) _
    rw [← ofReal_integral_eq_lintegral_ofReal hprod_int (Eventually.of_forall hprod_nonneg),
      integral_fintype_prod_eq_prod,
      ENNReal.ofReal_prod_of_nonneg (fun i _ =>
        integral_nonneg fun t => Set.indicator_nonneg (fun _ _ => hg_nonneg _) _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ofReal_integral_eq_lintegral_ofReal (hind_int i)
      (Eventually.of_forall fun t => Set.indicator_nonneg (fun _ _ => hg_nonneg _) _)]
    rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
    congr 1
    ext t
    by_cases ht : t ∈ s i <;> simp [ht]
  let φ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := WithLp.toLp 2
  have hprod_eq : ∀ y : Fin d → ℝ,
      ∏ i : Fin d, g (y i) = r ^ d * Real.exp ((1 - r ^ 2) * ‖φ y‖ ^ 2 / 2) := by
    intro y
    simp only [g, φ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    congr 2
    rw [Finset.mul_sum, Finset.sum_div]
  have hφ_meas : Measurable φ := (WithLp.measurable_toLp 2 (Fin d → ℝ))
  have hsmul_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) => r⁻¹ • x) :=
    continuous_const_smul r⁻¹ |>.measurable
  have hmap :
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map (r⁻¹ • ·) =
        ((Measure.pi (fun _ : Fin d => gaussianReal 0 1)).withDensity
          (fun y => ENNReal.ofReal (r ^ d * Real.exp ((1 - r ^ 2) * ‖φ y‖ ^ 2 / 2)))).map φ := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map hsmul_meas hφ_meas]
    have hcomp : (fun x : EuclideanSpace ℝ (Fin d) => r⁻¹ • x) ∘ φ =
        φ ∘ (fun (y : Fin d → ℝ) (i : Fin d) => r⁻¹ * y i) := by
      ext y i
      rfl
    rw [hcomp, ← Measure.map_map hφ_meas (by fun_prop),
      Measure.pi_map_pi (fun _ => (measurable_const_mul r⁻¹).aemeasurable)]
    simp_rw [gaussianReal_map_inv_mul_eq_withDensity hr]
    rw [hpi_wd]
    simp_rw [hprod_eq]
  have hpre : {x : EuclideanSpace ℝ (Fin d) | r⁻¹ • x ∈ P} = (r⁻¹ • ·) ⁻¹' P := rfl
  rw [hpre, ← Measure.map_apply hsmul_meas hP, hmap, Measure.map_apply hφ_meas hP,
    withDensity_apply _ (hφ_meas hP), ← lintegral_indicator (hφ_meas hP),
    ← lintegral_indicator hP, ← map_pi_eq_stdGaussian,
    lintegral_map (Measurable.indicator (by fun_prop) hP) hφ_meas]
  rfl

/-- For `r > 0`, the radial Gaussian scaling density `x ↦ r^d * exp((1 - r²) * ‖x‖² / 2)` is
integrable with respect to `stdGaussian`. -/
lemma integrable_stdGaussian_scaling {d : ℕ} {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      r ^ d * Real.exp ((1 - r ^ 2) * ‖x‖ ^ 2 / 2))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨(by fun_prop : Continuous _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => by positivity)]
  have h := stdGaussian_smul_eq_lintegral (d := d) MeasurableSet.univ hr
  simp only [Set.mem_univ, Set.ofPred_true, measure_univ, Measure.restrict_univ] at h
  rw [← h]
  exact ENNReal.one_lt_top

/-- Real-valued radial dilation formula for `stdGaussian` in `ℝ^d`: for measurable `P` and `r > 0`,
`γ_d.real {x | r⁻¹ • x ∈ P} = ∫ x in P, r^d * exp((1 - r²) * ‖x‖² / 2) ∂γ_d`. -/
lemma stdGaussian_real_smul_eq_integral {d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : MeasurableSet P) {r : ℝ} (hr : 0 < r) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real {x | r⁻¹ • x ∈ P} =
      ∫ x in P, r ^ d * Real.exp ((1 - r ^ 2) * ‖x‖ ^ 2 / 2)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  rw [measureReal_def, stdGaussian_smul_eq_lintegral hP hr]
  have hint := (integrable_stdGaussian_scaling (d := d) hr).restrict (s := P)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => by positivity),
    ENNReal.toReal_ofReal (integral_nonneg fun x => by positivity)]

/-- Radial derivative of `stdGaussian` at scale `r = 1`: for any measurable `P ⊆ ℝ^d`,
`(d/dr)|_{r=1} γ_d.real {x | r⁻¹ • x ∈ P} = ∫ x in P, (d - ‖x‖²) ∂γ_d`. -/
lemma hasDerivAt_stdGaussian_smul {d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : MeasurableSet P) :
    HasDerivAt
      (fun r : ℝ => (stdGaussian (EuclideanSpace ℝ (Fin d))).real {x | r⁻¹ • x ∈ P})
      (∫ x in P, ((d : ℝ) - ‖x‖ ^ 2) ∂stdGaussian (EuclideanSpace ℝ (Fin d))) 1 := by
  let γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun r x => r ^ d * Real.exp ((1 - r ^ 2) * ‖x‖ ^ 2 / 2)
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun r x => r ^ d * ((d : ℝ) / r - r * ‖x‖ ^ 2) * Real.exp ((1 - r ^ 2) * ‖x‖ ^ 2 / 2)
  have hF_eq : (fun r => γ.real {x | r⁻¹ • x ∈ P}) =ᶠ[𝓝 (1 : ℝ)] (fun r => ∫ x in P, F r x ∂γ) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with r hr
    exact stdGaussian_real_smul_eq_integral hP hr
  refine HasDerivAt.congr_of_eventuallyEq ?_ hF_eq
  have hF'1 : ∀ x : EuclideanSpace ℝ (Fin d), F' 1 x = (d : ℝ) - ‖x‖ ^ 2 := by
    intro x
    simp [F']
  simp_rw [← hF'1]
  rw [hasDerivAt_iff_tendsto_slope]
  have hderiv : ∀ x : EuclideanSpace ℝ (Fin d), ∀ r : ℝ, 0 < r →
      HasDerivAt (fun t => F t x) (F' r x) r := by
    intro x r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    have hpow : HasDerivAt (fun t : ℝ => t ^ d) ((d : ℝ) * r ^ d / r) r := by
      convert hasDerivAt_pow d r using 1
      cases d with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel, pow_succ]
        field_simp
    have hexp_arg : HasDerivAt (fun t : ℝ => (1 - t ^ 2) * ‖x‖ ^ 2 / 2) (-r * ‖x‖ ^ 2) r := by
      have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * r)) r := by
        have hsub := (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_pow 2 r)
        convert hsub using 1
        ring
      convert (h1.mul_const (‖x‖ ^ 2)).div_const 2 using 1
      ring
    have hexp : HasDerivAt (fun t : ℝ => Real.exp ((1 - t ^ 2) * ‖x‖ ^ 2 / 2))
        (Real.exp ((1 - r ^ 2) * ‖x‖ ^ 2 / 2) * (-r * ‖x‖ ^ 2)) r :=
      hexp_arg.exp
    convert hpow.mul hexp using 1
    simp only [F']
    field_simp
    ring
  let bound : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x => (2 : ℝ) ^ d * (2 * (d : ℝ) + 16) * Real.exp (3 / 8 * ‖x‖ ^ 2)
  have hbound_int : Integrable bound (γ.restrict P) := by
    have hhalf := integrable_stdGaussian_scaling (d := d) (r := (1 / 2 : ℝ)) (by norm_num)
    have hhalf' : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
        Real.exp (3 / 8 * ‖x‖ ^ 2)) γ := by
      have hmul : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
          ((1 / 2 : ℝ) ^ d)⁻¹ *
            ((1 / 2 : ℝ) ^ d * Real.exp ((1 - (1 / 2 : ℝ) ^ 2) * ‖x‖ ^ 2 / 2))) γ :=
        hhalf.const_mul _
      refine hmul.congr (Eventually.of_forall fun x => ?_)
      dsimp only
      have hpos : (1 / 2 : ℝ) ^ d ≠ 0 := by positivity
      rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
      congr 1
      ring
    exact (hhalf'.const_mul ((2 : ℝ) ^ d * (2 * (d : ℝ) + 16))).restrict
  have hIoo_mem : Set.Ioo (3 / 4 : ℝ) (5 / 4) ∈ 𝓝[≠] (1 : ℝ) :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hslope_eq :
      slope (fun r => ∫ x in P, F r x ∂γ) 1 =ᶠ[𝓝[≠] (1 : ℝ)]
        (fun r => ∫ x in P, slope (fun t => F t x) 1 r ∂γ) := by
    filter_upwards [hIoo_mem] with r hr
    have hr_pos : 0 < r := by linarith [hr.1]
    simp only [slope_def_field, div_eq_inv_mul]
    rw [← integral_sub ((integrable_stdGaussian_scaling hr_pos).restrict)
      ((integrable_stdGaussian_scaling zero_lt_one).restrict),
      ← integral_const_mul]
  refine (tendsto_congr' hslope_eq.symm).mp ?_
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · filter_upwards [hIoo_mem] with r _
    simp_rw [slope_def_field]
    exact (by fun_prop : Continuous fun x => (F r x - F 1 x) / (r - 1)).aestronglyMeasurable
  · filter_upwards [hIoo_mem] with r hr
    refine Eventually.of_forall fun x => ?_
    have hdiff : ∀ t ∈ Set.Ioo (3 / 4 : ℝ) (5 / 4), DifferentiableAt ℝ (fun s => F s x) t :=
      fun t ht => (hderiv x t (by linarith [ht.1])).differentiableAt
    have hderiv_le : ∀ t ∈ Set.Ioo (3 / 4 : ℝ) (5 / 4), ‖deriv (fun s => F s x) t‖ ≤ bound x := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      rw [(hderiv x t ht_pos).deriv, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (pow_nonneg ht_pos.le d), abs_of_pos (Real.exp_pos _)]
      have hpow_le : t ^ d ≤ (2 : ℝ) ^ d := by
        gcongr
        linarith [ht.2]
      have hmid_le : |(d : ℝ) / t - t * ‖x‖ ^ 2| ≤ 2 * (d : ℝ) + 2 * ‖x‖ ^ 2 := by
        calc
          |(d : ℝ) / t - t * ‖x‖ ^ 2|
            ≤ |(d : ℝ) / t| + |t * ‖x‖ ^ 2| := abs_sub _ _
          _ = (d : ℝ) / t + t * ‖x‖ ^ 2 := by
                rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          _ ≤ 2 * (d : ℝ) + 2 * ‖x‖ ^ 2 := by
                have h1 : (d : ℝ) / t ≤ 2 * (d : ℝ) := by
                  rw [div_le_iff₀ ht_pos]
                  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
                  nlinarith [ht.1]
                have h2 : t * ‖x‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by
                  have hx0 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
                  nlinarith [ht.2]
                linarith
      have hexp1 : Real.exp ((1 - t ^ 2) * ‖x‖ ^ 2 / 2) ≤ Real.exp (1 / 4 * ‖x‖ ^ 2) := by
        apply Real.exp_le_exp.mpr
        have hx0 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
        have ht2 : (1 - t ^ 2) / 2 ≤ 1 / 4 := by nlinarith [ht.1]
        nlinarith
      have hexp2 : 2 * (d : ℝ) + 2 * ‖x‖ ^ 2 ≤
          (2 * (d : ℝ) + 16) * Real.exp (1 / 8 * ‖x‖ ^ 2) := by
        have h1 : 1 ≤ Real.exp (1 / 8 * ‖x‖ ^ 2) := Real.one_le_exp (by positivity)
        have h2 : 1 / 8 * ‖x‖ ^ 2 + 1 ≤ Real.exp (1 / 8 * ‖x‖ ^ 2) :=
          Real.add_one_le_exp (1 / 8 * ‖x‖ ^ 2)
        have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        nlinarith
      calc
        t ^ d * |(d : ℝ) / t - t * ‖x‖ ^ 2| * Real.exp ((1 - t ^ 2) * ‖x‖ ^ 2 / 2)
          ≤ (2 : ℝ) ^ d * (2 * (d : ℝ) + 2 * ‖x‖ ^ 2) * Real.exp (1 / 4 * ‖x‖ ^ 2) := by
              gcongr
        _ ≤ (2 : ℝ) ^ d * ((2 * (d : ℝ) + 16) * Real.exp (1 / 8 * ‖x‖ ^ 2)) *
              Real.exp (1 / 4 * ‖x‖ ^ 2) := by
              gcongr
        _ = (2 : ℝ) ^ d * (2 * (d : ℝ) + 16) *
              (Real.exp (1 / 8 * ‖x‖ ^ 2) * Real.exp (1 / 4 * ‖x‖ ^ 2)) := by
              ring
        _ = bound x := by
              simp only [bound]
              rw [← Real.exp_add]
              congr 2
              ring
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hderiv_le
      (convex_Ioo (3 / 4 : ℝ) (5 / 4))
      (by constructor <;> norm_num : (1 : ℝ) ∈ Set.Ioo (3 / 4) (5 / 4)) hr
    simp only [slope_def_field, norm_div]
    by_cases hr1 : r = 1
    · subst hr1
      simp only [sub_self, norm_zero, div_zero]
      positivity
    · rw [div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hr1))]
      exact hmvt
  · refine Eventually.of_forall fun x => ?_
    exact hasDerivAt_iff_tendsto_slope.mp (hderiv x 1 zero_lt_one)

/-- `L¹` deviation bound for the squared Euclidean norm under `stdGaussian`:
`∫ |d - ‖x‖²| ∂γ_d ≤ √(2d)`. -/
lemma integral_abs_sub_norm_sq_stdGaussian_le (d : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin d), |(d : ℝ) - ‖x‖ ^ 2|
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤ Real.sqrt (2 * d) := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hpow_int : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) γ := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp
    · have h : Integrable (fun x : ℝ => ‖x‖ ^ k) γ :=
        (memLp_id_gaussianReal (μ := 0) (v := 1) (k : ℝ≥0)).integrable_norm_pow hk
      refine h.mono' (continuous_pow k).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      simp [norm_pow]
  have hpdf_int : ∀ {g : ℝ → ℝ}, Integrable g γ →
      Integrable (fun x : ℝ => g x * gaussianPDFReal 0 1 x) volume := by
    intro g hg
    have hg' : Integrable g (volume.withDensity (gaussianPDF 0 1)) := by
      simpa [γ, gaussianReal_of_var_ne_zero 0 one_ne_zero] using hg
    rw [integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hg'
    simpa [toReal_gaussianPDF] using hg'
  have hpdf_deriv : ∀ x : ℝ,
      HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => (√(2 * π * (1 : ℝ≥0)))⁻¹ *
        Real.exp (-(t - 0) ^ 2 / (2 * (1 : ℝ≥0))))
        ((√(2 * π * (1 : ℝ≥0)))⁻¹ * (Real.exp (-(x - 0) ^ 2 / (2 * (1 : ℝ≥0))) *
        (-(2 * (x - 0) ^ (2 - 1) * 1) / (2 * (1 : ℝ≥0))))) x :=
      ((((hasDerivAt_id x).sub_const 0).pow 2).neg.div_const _).exp.const_mul _
    rw [gaussianPDFReal_def]
    convert h1 using 1
    simp only [NNReal.coe_one, sub_zero, mul_one]
    ring
  have h1 : ∫ x : ℝ, (1 - x ^ 2) ∂γ = 0 := by
    have hd : ∀ x : ℝ, HasDerivAt (fun t => -t * gaussianPDFReal 0 1 t)
        ((x ^ 2 - 1) * gaussianPDFReal 0 1 x) x := by
      intro x
      convert ((hasDerivAt_id' x).neg).mul (hpdf_deriv x) using 1
      simp only [Pi.neg_apply]
      ring
    have hf : Integrable (fun x => -x * gaussianPDFReal 0 1 x) volume := by
      have hneg : Integrable (fun x : ℝ => -x) γ := by
        simpa [pow_one] using (hpow_int 1).fun_neg
      exact hpdf_int hneg
    have hf' : Integrable (fun x => (x ^ 2 - 1) * gaussianPDFReal 0 1 x) volume :=
      hpdf_int ((hpow_int 2).sub (integrable_const 1))
    have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hd hf' hf
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hEq : (fun x => gaussianPDFReal 0 1 x • (1 - x ^ 2)) =
        fun x => -((x ^ 2 - 1) * gaussianPDFReal 0 1 x) := by
      ext x; simp only [smul_eq_mul]; ring
    rw [hEq, integral_neg, h0, neg_zero]
  have h2 : ∫ x : ℝ, (1 - x ^ 2) ^ 2 ∂γ = 2 := by
    have hd : ∀ x : ℝ, HasDerivAt (fun t => -(t ^ 3 + t) * gaussianPDFReal 0 1 t)
        (((1 - x ^ 2) ^ 2 - 2) * gaussianPDFReal 0 1 x) x := by
      intro x
      convert ((((hasDerivAt_id' x).pow 3).add (hasDerivAt_id' x)).neg).mul (hpdf_deriv x) using 1
      simp only [Pi.neg_apply, Pi.add_apply, Pi.pow_apply]
      ring
    have hf : Integrable (fun x => -(x ^ 3 + x) * gaussianPDFReal 0 1 x) volume := by
      have hneg : Integrable (fun x : ℝ => -(x ^ 3 + x)) γ := by
        simpa [pow_one] using ((hpow_int 3).add (hpow_int 1)).fun_neg
      exact hpdf_int hneg
    have hsq_int : Integrable (fun x : ℝ => (1 - x ^ 2) ^ 2) γ := by
      have hEq : (fun x : ℝ => (1 - x ^ 2) ^ 2) = fun x => 1 - 2 * x ^ 2 + x ^ 4 := by
        ext x; ring
      rw [hEq]
      exact ((integrable_const 1).sub ((hpow_int 2).const_mul 2)).add (hpow_int 4)
    have hf' : Integrable (fun x => ((1 - x ^ 2) ^ 2 - 2) * gaussianPDFReal 0 1 x) volume :=
      hpdf_int (hsq_int.sub (integrable_const 2))
    have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hd hf' hf
    have hsub : ∫ x : ℝ, ((1 - x ^ 2) ^ 2 - 2) ∂γ = 0 := by
      rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
      have hEq : (fun x => gaussianPDFReal 0 1 x • ((1 - x ^ 2) ^ 2 - 2)) =
          fun x => ((1 - x ^ 2) ^ 2 - 2) * gaussianPDFReal 0 1 x := by
        ext x; simp only [smul_eq_mul]; ring
      rw [hEq, h0]
    rw [integral_sub hsq_int (integrable_const 2), integral_const] at hsub
    simp only [probReal_univ, one_smul] at hsub
    linarith
  let ν : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d => γ)
  let φ : ℝ → ℝ := fun t => 1 - t ^ 2
  have hφ_mem : MemLp φ 2 γ := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    have hEq : (fun x : ℝ => φ x ^ 2) = fun x => 1 - 2 * x ^ 2 + x ^ 4 := by
      ext x; simp only [φ]; ring
    rw [hEq]
    exact ((integrable_const 1).sub ((hpow_int 2).const_mul 2)).add (hpow_int 4)
  have hφ_coord : ∀ i : Fin d, MemLp (fun y : Fin d → ℝ => φ (y i)) 2 ν := fun i =>
    hφ_mem.comp_measurePreserving (measurePreserving_eval (fun _ : Fin d => γ) i)
  have hsum_mem : MemLp (fun y : Fin d → ℝ => ∑ i : Fin d, φ (y i)) 2 ν := by
    have haux : ∀ s : Finset (Fin d), MemLp (fun y : Fin d → ℝ => ∑ i ∈ s, φ (y i)) 2 ν := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        have hadd := (hφ_coord a).add ih
        simpa only [Finset.sum_cons, Pi.add_def] using hadd
    exact haux Finset.univ
  have hprod_int : ∀ i j : Fin d, Integrable (fun y : Fin d → ℝ => φ (y i) * φ (y j)) ν :=
    fun i j => (hφ_coord i).integrable_mul (hφ_coord j)
  have hpair : ∀ i j : Fin d,
      ∫ y : Fin d → ℝ, φ (y i) * φ (y j) ∂ν = if j = i then 2 else 0 := by
    intro i j
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte]
      let f : Fin d → ℝ → ℝ := fun k t => if k = j then φ t ^ 2 else 1
      have hEq : (fun y : Fin d → ℝ => φ (y j) * φ (y j)) = fun y => ∏ k : Fin d, f k (y k) := by
        ext y
        simp only [f, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte, sq]
      rw [hEq, integral_fintype_prod_eq_prod]
      have hfac : ∀ k : Fin d, ∫ t : ℝ, f k t ∂γ = if k = j then 2 else 1 := by
        intro k
        by_cases hkj : k = j
        · subst hkj; simpa [f, φ] using h2
        · simp [f, hkj]
      simp [hfac]
    · simp only [hji, ↓reduceIte]
      let f : Fin d → ℝ → ℝ := fun k t => if k = i then φ t else if k = j then φ t else 1
      have hEq : (fun y : Fin d → ℝ => φ (y i) * φ (y j)) = fun y => ∏ k : Fin d, f k (y k) := by
        ext y
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hi : f i (y i) = φ (y i) := by simp [f]
        rw [hi]
        congr 1
        have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase _ _ hmem]
        have hj : f j (y j) = φ (y j) := by simp [f, hji]
        rw [hj]
        have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, f k (y k) = 1 := by
          apply Finset.prod_eq_one
          intro k hk
          have hk1 : k ≠ j := (Finset.mem_erase.mp hk).1
          have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [f, hk1, hk2]
        rw [hrest, mul_one]
      rw [hEq, integral_fintype_prod_eq_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simpa [f, φ] using h1
  have hint_sum : ∀ (s : Finset (Fin d)) (f : Fin d → (Fin d → ℝ) → ℝ),
      (∀ i ∈ s, Integrable (f i) ν) → Integrable (fun y => ∑ i ∈ s, f i y) ν := by
    intro s f hf
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      simp only [Finset.sum_cons]
      exact (hf a (Finset.mem_cons_self a s)).add
        (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))
  have hintegral_sum : ∀ (s : Finset (Fin d)) (f : Fin d → (Fin d → ℝ) → ℝ),
      (∀ i ∈ s, Integrable (f i) ν) →
      ∫ y, (∑ i ∈ s, f i y) ∂ν = ∑ i ∈ s, ∫ y, f i y ∂ν := by
    intro s f hf
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      have hrest : ∀ i ∈ s, Integrable (f i) ν := fun i hi => hf i (Finset.mem_cons_of_mem hi)
      have ha_int : Integrable (f a) ν := hf a (Finset.mem_cons_self a s)
      have hs_int : Integrable (fun y => ∑ i ∈ s, f i y) ν := hint_sum s f hrest
      simp only [Finset.sum_cons]
      rw [integral_add ha_int hs_int, ih hrest]
  let S : (Fin d → ℝ) → ℝ := fun y => ∑ i : Fin d, φ (y i)
  have hS_sq : ∫ y : Fin d → ℝ, S y ^ 2 ∂ν = 2 * (d : ℝ) := by
    have hEq : (fun y : Fin d → ℝ => S y ^ 2) =
        fun y => ∑ i : Fin d, ∑ j : Fin d, φ (y i) * φ (y j) := by
      ext y; simp only [S, sq, Finset.sum_mul_sum]
    rw [hEq, hintegral_sum _ _ (fun i _ => hint_sum _ _ fun j _ => hprod_int i j)]
    simp_rw [hintegral_sum _ _ (fun j _ => hprod_int _ j), hpair]
    simp [mul_comm]
  let c : ℝ := ∫ y : Fin d → ℝ, |S y| ∂ν
  have hc_le : c ≤ Real.sqrt (2 * d) := by
    have hS_abs_int : Integrable (fun y => |S y|) ν := (hsum_mem.integrable one_le_two).abs
    have hS_sq_int : Integrable (fun y => S y ^ 2) ν := hsum_mem.integrable_sq
    have hsub_int : Integrable (fun y => S y ^ 2 - (2 * c) * |S y|) ν :=
      hS_sq_int.sub (hS_abs_int.const_mul (2 * c))
    have hnn : 0 ≤ ∫ y : Fin d → ℝ, (|S y| - c) ^ 2 ∂ν :=
      integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun y : Fin d → ℝ => (|S y| - c) ^ 2) =
        fun y => S y ^ 2 - (2 * c) * |S y| + c ^ 2 := by
      ext y; rw [sub_sq, sq_abs]; ring
    rw [hexp, integral_add hsub_int (integrable_const _),
      integral_sub hS_sq_int (hS_abs_int.const_mul (2 * c)), integral_const_mul, integral_const]
      at hnn
    simp only [probReal_univ, one_smul] at hnn
    have hsq : c ^ 2 ≤ 2 * (d : ℝ) := by
      change 0 ≤ (∫ y, S y ^ 2 ∂ν) - 2 * c * c + c ^ 2 at hnn
      rw [hS_sq] at hnn
      linarith
    exact Real.le_sqrt_of_sq_le hsq
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hLHS : ∫ x : EuclideanSpace ℝ (Fin d), |(d : ℝ) - ‖x‖ ^ 2|
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = c := by
    rw [stdGaussian_eq_map_pi_orthonormalBasis b]
    have hcont : Continuous (fun y : Fin d → ℝ => ∑ i : Fin d, y i • b i) := by fun_prop
    rw [integral_map hcont.aemeasurable (by fun_prop)]
    congr 1
    ext y
    have hnorm : ‖∑ i : Fin d, y i • b i‖ ^ 2 = ∑ i : Fin d, y i ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      simp [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, sq]
    rw [hnorm]
    congr 1
    simp only [S, φ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  rw [hLHS]
  exact hc_le

/-! ### Section 3: Half-space polytope facets, normal tubes, and Gaussian interval limits -/

/-- A closed half-space polytope defined by normals `u` and signed distances `t`. -/
@[expose] def halfspacePolytope {d m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin d)) (t : Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, ⟪x, u i⟫_ℝ ≤ t i}

/-- Membership characterization of `halfspacePolytope`. -/
lemma mem_halfspacePolytope {d m : ℕ} {u : Fin m → EuclideanSpace ℝ (Fin d)} {t : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ halfspacePolytope u t ↔ ∀ i, ⟪x, u i⟫_ℝ ≤ t i :=
  Iff.rfl

/-- Intersection representation of `halfspacePolytope` as a finite intersection of closed
half-spaces. -/
lemma halfspacePolytope_eq_iInter {d m : ℕ}
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (t : Fin m → ℝ) :
    halfspacePolytope u t = ⋂ i : Fin m, {x | ⟪x, u i⟫_ℝ ≤ t i} := by
  ext x
  simp [halfspacePolytope]

/-- The `i`-th facet of `halfspacePolytope u t`, viewed inside `(ℝ ∙ u i)ᗮ`. -/
@[expose] def polytopeFacet {d m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin d)) (t : Fin m → ℝ)
    (i : Fin m) : Set (ℝ ∙ u i)ᗮ :=
  {y : (ℝ ∙ u i)ᗮ | t i • u i + (y : _) ∈ halfspacePolytope u t}

/-- The relative interior of the `i`-th facet of `halfspacePolytope u t` inside `(ℝ ∙ u i)ᗮ`. -/
@[expose] def polytopeOpenFacet {d m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin d)) (t : Fin m → ℝ)
    (i : Fin m) : Set (ℝ ∙ u i)ᗮ :=
  {y : (ℝ ∙ u i)ᗮ | ∀ j, j ≠ i → ⟪t i • u i + (y : _), u j⟫_ℝ < t j}

/-- The outer normal tube over the `i`-th open facet of `halfspacePolytope u t`. -/
@[expose] def polytopeNormalTube {d m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin d)) (t : Fin m → ℝ)
    (i : Fin m) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | t i < ⟪x, u i⟫_ℝ ∧ (ℝ ∙ u i)ᗮ.orthogonalProjectionOnto x ∈ polytopeOpenFacet u t i}

/-- The Gaussian surface area of the `i`-th facet of `halfspacePolytope u t`. -/
@[expose] noncomputable def polytopeFacetArea {d m : ℕ}
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (t : Fin m → ℝ) (i : Fin m) : ℝ :=
  gaussianPDFReal 0 1 (t i) * (stdGaussian (ℝ ∙ u i)ᗮ).real (polytopeFacet u t i)

/-- The total Gaussian surface area of `halfspacePolytope u t`. -/
@[expose] noncomputable def polytopeSurfaceArea {d m : ℕ}
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (t : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, polytopeFacetArea u t i

/-- For unit outward normals `u`, the outer normal tubes `polytopeNormalTube u t i` over distinct
open facets of `halfspacePolytope u t` are pairwise disjoint. -/
lemma pairwise_disjoint_polytopeNormalTube {d m : ℕ}
    {u : Fin m → EuclideanSpace ℝ (Fin d)} {t : Fin m → ℝ}
    (hu : ∀ i, ‖u i‖ = 1) :
    Pairwise (fun i j => Disjoint (polytopeNormalTube u t i) (polytopeNormalTube u t j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hproj : ∀ k, (((ℝ ∙ u k)ᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin d))) =
      x - ⟪x, u k⟫_ℝ • u k := by
    intro k
    have horth : x - ⟪x, u k⟫_ℝ • u k ∈ (ℝ ∙ u k)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
      rw [inner_sub_right, inner_smul_right, inner_smul_left, inner_smul_left,
        real_inner_self_eq_norm_sq, hu k, real_inner_comm (u k) x]
      simp only [conj_trivial, one_pow, mul_one]
      ring
    have hspan : ⟪x, u k⟫_ℝ • u k ∈ (ℝ ∙ u k)ᗮᗮ :=
      Submodule.le_orthogonal_orthogonal _
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    have hsplit : x = ⟪x, u k⟫_ℝ • u k + (x - ⟪x, u k⟫_ℝ • u k) := by abel
    have hself : (ℝ ∙ u k)ᗮ.orthogonalProjectionOnto (x - ⟪x, u k⟫_ℝ • u k) =
        ⟨x - ⟪x, u k⟫_ℝ • u k, horth⟩ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x - ⟪x, u k⟫_ℝ • u k, horth⟩
    conv_lhs => rw [hsplit]
    rw [map_add,
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hspan,
      hself]
    simp
  set p_i : EuclideanSpace ℝ (Fin d) := t i • u i + ((ℝ ∙ u i)ᗮ.orthogonalProjectionOnto x : _)
  set p_j : EuclideanSpace ℝ (Fin d) := t j • u j + ((ℝ ∙ u j)ᗮ.orthogonalProjectionOnto x : _)
  have hpi_eq : x - p_i = (⟪x, u i⟫_ℝ - t i) • u i := by
    simp only [p_i, hproj i, sub_smul]
    abel
  have hpj_eq : x - p_j = (⟪x, u j⟫_ℝ - t j) • u j := by
    simp only [p_j, hproj j, sub_smul]
    abel
  have hpi_ui : ⟪p_i, u i⟫_ℝ = t i := by
    simp only [p_i, hproj i, inner_add_left, inner_sub_left, inner_smul_left, conj_trivial,
      real_inner_self_eq_norm_sq, hu i, one_pow, mul_one]
    ring
  have hpj_uj : ⟪p_j, u j⟫_ℝ = t j := by
    simp only [p_j, hproj j, inner_add_left, inner_sub_left, inner_smul_left, conj_trivial,
      real_inner_self_eq_norm_sq, hu j, one_pow, mul_one]
    ring
  have h1 : ⟪x - p_i, p_j - p_i⟫_ℝ < 0 := by
    rw [hpi_eq, inner_smul_left, conj_trivial, inner_sub_right,
      real_inner_comm p_j (u i), real_inner_comm p_i (u i), hpi_ui]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hxi.1) (sub_neg.mpr (hxj.2 i hij))
  have h2 : ⟪x - p_j, p_i - p_j⟫_ℝ < 0 := by
    rw [hpj_eq, inner_smul_left, conj_trivial, inner_sub_right,
      real_inner_comm p_i (u j), real_inner_comm p_j (u j), hpj_uj]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hxj.1) (sub_neg.mpr (hxi.2 j hij.symm))
  have hsum : ⟪x - p_i, p_j - p_i⟫_ℝ + ⟪x - p_j, p_i - p_j⟫_ℝ = ⟪p_j - p_i, p_j - p_i⟫_ℝ := by
    have hneg : p_i - p_j = -(p_j - p_i) := by abel
    rw [hneg, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]
    congr 1
    abel
  have hnonneg : 0 ≤ ⟪p_j - p_i, p_j - p_i⟫_ℝ := real_inner_self_nonneg
  linarith

/-- Product formula for the standard Gaussian measure of the `i`-th outer normal tube:
`γ_d(T_i) = γ₁((t_i, ∞)) * γ_{(ℝ ∙ u_i)ᗮ}(F_i°)`. -/
lemma stdGaussian_real_polytopeNormalTube {d m : ℕ}
    {u : Fin m → EuclideanSpace ℝ (Fin d)} {t : Fin m → ℝ}
    (hu : ∀ i, ‖u i‖ = 1) (i : Fin m) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real (polytopeNormalTube u t i) =
      (gaussianReal 0 1).real (Set.Ioi (t i)) *
        (stdGaussian (ℝ ∙ u i)ᗮ).real (polytopeOpenFacet u t i) := by
  have hF : MeasurableSet (polytopeOpenFacet u t i) := by
    have : polytopeOpenFacet u t i = ⋂ j : Fin m, ⋂ (_ : j ≠ i),
        {y : (ℝ ∙ u i)ᗮ | ⟪t i • u i + (y : _), u j⟫_ℝ < t j} := by
      ext y; simp [polytopeOpenFacet]
    rw [this]
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
    exact (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hpre : polytopeNormalTube u t i =
      orthSplit (u i) ⁻¹' (Set.Ioi (t i) ×ˢ polytopeOpenFacet u t i) := rfl
  rw [hpre, Measure.real, Measure.real, Measure.real,
    (measurePreserving_orthSplit (hu i)).measure_preimage
      (measurableSet_Ioi.prod hF).nullMeasurableSet,
    Measure.prod_prod, ENNReal.toReal_mul]

/-- When the unit normals `u` are injective and no antipodal pair satisfies `t_i + t_j = 0`,
the closed facet and open facet have equal standard Gaussian measure in `(ℝ ∙ u_i)ᗮ`. -/
lemma stdGaussian_real_polytopeFacet_eq_openFacet {d m : ℕ}
    {u : Fin m → EuclideanSpace ℝ (Fin d)} {t : Fin m → ℝ}
    (hu : ∀ i, ‖u i‖ = 1) (hinj : Function.Injective u)
    (hnondeg : ∀ i j, u j = -u i → t i + t j ≠ 0) (i : Fin m) :
    (stdGaussian (ℝ ∙ u i)ᗮ).real (polytopeFacet u t i) =
      (stdGaussian (ℝ ∙ u i)ᗮ).real (polytopeOpenFacet u t i) := by
  have hy_orth : ∀ y : (ℝ ∙ u i)ᗮ, ⟪(y : EuclideanSpace ℝ (Fin d)), u i⟫_ℝ = 0 := fun y => by
    rw [real_inner_comm]
    exact y.2 (u i) (Submodule.mem_span_singleton_self (u i))
  have hsub : polytopeOpenFacet u t i ⊆ polytopeFacet u t i := by
    intro y hy j
    by_cases hji : j = i
    · subst hji
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu j, hy_orth y]
      simp
    · exact le_of_lt (hy j hji)
  have hnull : stdGaussian (ℝ ∙ u i)ᗮ (polytopeFacet u t i \ polytopeOpenFacet u t i) = 0 := by
    refine measure_mono_null (t := ⋃ j : {j : Fin m // j ≠ i},
      {y : (ℝ ∙ u i)ᗮ | ⟪t i • u i + (y : _), u j.1⟫_ℝ = t j.1}) ?_ ?_
    · intro y ⟨hyF, hyO⟩
      simp only [polytopeOpenFacet, Set.mem_ofPred_eq, not_forall, not_lt] at hyO
      rcases hyO with ⟨j, hji, hge⟩
      refine Set.mem_iUnion.mpr ⟨⟨j, hji⟩, ?_⟩
      exact le_antisymm (hyF j) hge
    · refine measure_iUnion_null fun ⟨j, hji⟩ => ?_
      by_cases hneg : u j = -u i
      · have hempty : {y : (ℝ ∙ u i)ᗮ | ⟪t i • u i + (y : _), u j⟫_ℝ = t j} = ∅ := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rw [hneg, inner_neg_right, inner_add_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq, hu i, hy_orth y]
          simp only [one_pow, mul_one, add_zero]
          intro h
          exact hnondeg i j hneg (by linarith)
        rw [hempty, measure_empty]
      · exact stdGaussian_orth_hyperplane_eq_zero (hu i) (hu j)
          (fun h => hji (hinj h)) hneg (t i) (t j)
  have hEq : stdGaussian (ℝ ∙ u i)ᗮ (polytopeFacet u t i) =
      stdGaussian (ℝ ∙ u i)ᗮ (polytopeOpenFacet u t i) := by
    refine le_antisymm ?_ (measure_mono hsub)
    calc stdGaussian (ℝ ∙ u i)ᗮ (polytopeFacet u t i)
        ≤ stdGaussian (ℝ ∙ u i)ᗮ
            (polytopeOpenFacet u t i ∪ (polytopeFacet u t i \ polytopeOpenFacet u t i)) :=
          measure_mono (fun y hy => by
            by_cases h : y ∈ polytopeOpenFacet u t i
            · exact Or.inl h
            · exact Or.inr ⟨hy, h⟩)
      _ ≤ stdGaussian (ℝ ∙ u i)ᗮ (polytopeOpenFacet u t i) +
            stdGaussian (ℝ ∙ u i)ᗮ (polytopeFacet u t i \ polytopeOpenFacet u t i) :=
          measure_union_le _ _
      _ = stdGaussian (ℝ ∙ u i)ᗮ (polytopeOpenFacet u t i) := by rw [hnull, add_zero]
  simp only [Measure.real, hEq]

/-- Orthogonal decomposition identity in `EuclideanSpace ℝ (Fin d)`: for a unit vector `u`,
every `x` equals `⟪x, u⟫_ℝ • u + (ℝ ∙ u)ᗮ.orthogonalProjectionOnto x`. -/
lemma eq_inner_smul_add_orthProj {d : ℕ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (x : EuclideanSpace ℝ (Fin d)) :
    x = ⟪x, u⟫_ℝ • u + ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin d)) := by
  have hmem : x - ⟪x, u⟫_ℝ • u ∈ (ℝ ∙ u)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu,
      one_pow, mul_one, sub_self]
  have hproj : ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin d)) =
      x - ⟪x, u⟫_ℝ • u := by
    have hsub : x = ⟪x, u⟫_ℝ • u + (x - ⟪x, u⟫_ℝ • u) := by abel
    conv_lhs => rw [hsub]
    rw [map_add, Submodule.coe_add]
    have h1 : ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto (⟪x, u⟫_ℝ • u) : EuclideanSpace ℝ (Fin d)) =
        0 := by
      rw [Submodule.coe_eq_zero, Submodule.orthogonalProjectionOnto_eq_zero_iff]
      rw [Submodule.orthogonal_orthogonal]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
    have h2 : ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto (x - ⟪x, u⟫_ℝ • u) : EuclideanSpace ℝ (Fin d)) =
        x - ⟪x, u⟫_ℝ • u :=
      congrArg Subtype.val
        (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x - ⟪x, u⟫_ℝ • u, hmem⟩)
    rw [h1, h2, zero_add]
  rw [hproj]
  abel

/-- For `a ≤ b`, the 1D standard Gaussian measure of `(a, b]` equals the interval integral
`∫ τ in a..b, gaussianPDFReal 0 1 τ`. -/
lemma gaussianReal_real_Ioc (a b : ℝ) (hab : a ≤ b) :
    (gaussianReal 0 1).real (Set.Ioc a b) = ∫ τ in a..b, gaussianPDFReal 0 1 τ := by
  rw [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun x _ =>
      gaussianPDFReal_nonneg 0 1 x),
    intervalIntegral.integral_of_le hab]

/-- Right-hand density limit for the 1D standard Gaussian measure: for `c > 0`,
`γ₁((a, a + c * h]) / h → c * φ(a)` as `h → 0⁺`. -/
lemma tendsto_gaussianReal_Ioc_right_div (a c : ℝ) (hc : 0 < c) :
    Tendsto (fun h : ℝ => (gaussianReal 0 1).real (Set.Ioc a (a + c * h)) / h)
      (𝓝[>] 0) (𝓝 (c * gaussianPDFReal 0 1 a)) := by
  have hcont : Continuous (gaussianPDFReal 0 1) := by
    unfold gaussianPDFReal; fun_prop
  have hderiv : HasDerivAt (fun x : ℝ => ∫ τ in a..x, gaussianPDFReal 0 1 τ)
      (gaussianPDFReal 0 1 a) (a + c * 0) := by
    simpa using intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable a a)
      hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have hlin : HasDerivAt (fun h : ℝ => a + c * h) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_add a
  have hcomp : HasDerivAt (fun h : ℝ => ∫ τ in a..(a + c * h), gaussianPDFReal 0 1 τ)
      (c * gaussianPDFReal 0 1 a) 0 := by
    rw [mul_comm]; exact hderiv.comp 0 hlin
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hcomp
  have hsub := hslope.mono_left
    (nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ hx => ne_of_gt hx))
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [gaussianReal_real_Ioc a (a + c * h) (by nlinarith)]
  simp [smul_eq_mul, div_eq_inv_mul]

/-- Left-hand density limit for the 1D standard Gaussian measure: for `c > 0`,
`γ₁((a - c * h, a]) / h → c * φ(a)` as `h → 0⁺`. -/
lemma tendsto_gaussianReal_Ioc_left_div (a c : ℝ) (hc : 0 < c) :
    Tendsto (fun h : ℝ => (gaussianReal 0 1).real (Set.Ioc (a - c * h) a) / h)
      (𝓝[>] 0) (𝓝 (c * gaussianPDFReal 0 1 a)) := by
  have hcont : Continuous (gaussianPDFReal 0 1) := by
    unfold gaussianPDFReal; fun_prop
  have hderiv : HasDerivAt (fun x : ℝ => ∫ τ in a..x, gaussianPDFReal 0 1 τ)
      (gaussianPDFReal 0 1 a) (a - c * 0) := by
    simpa using intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable a a)
      hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have hlin : HasDerivAt (fun h : ℝ => a - c * h) (-c) 0 := by
    simpa [sub_eq_add_neg] using (((hasDerivAt_id (0 : ℝ)).const_mul c).neg).const_add a
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp (hderiv.comp 0 hlin).neg
  rw [show -(gaussianPDFReal 0 1 a * -c) = c * gaussianPDFReal 0 1 a by ring] at hslope
  have hsub := hslope.mono_left
    (nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ hx => ne_of_gt hx))
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [gaussianReal_real_Ioc (a - c * h) a (by nlinarith),
    intervalIntegral.integral_symm a (a - c * h)]
  simp [smul_eq_mul, div_eq_inv_mul]

end PaperLib.Probability.CentralLimitTheorem.BentkusConvexFdn.GaussianSurfaceArea
