module

public import PaperLib.Analysis.Sobolev.LegendreSpace.Basic
public import PaperLib.Analysis.Sobolev.LegendreSpace.Orthogonal
public import PaperLib.Analysis.Sobolev.LegendreSpace.Representatives
public import Mathlib.Analysis.InnerProductSpace.l2Space

import PaperLib.Analysis.Approximation.LegendreProjection
import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Spectral Theory, Polynomial Density, and Differential Operator on `LegendreH k`

Establishes the spectral expansion and differential-operator structure on the weighted
Legendre–Sobolev Hilbert spaces `LegendreSobolev.LegendreH k`:

1. **Weak-spectral integration by parts**: `inner ℝ (legendreNormed k n) u =
   legendreSobolevWeight k n * legendreCoeff u n` for all `u : LegendreH k` and `n : ℕ`.
2. **Polynomial density and Hilbert basis**: density of `ofPoly k`, the orthonormal Hilbert
   basis `legendreHilbertBasis k`, Parseval's identity, and the spectral norm equivalence and
   characterization `exists_legendreH_of_summable`.
3. **Legendre differential operator**: `legendreOp k : LegendreH (k + 2) →L[ℝ] LegendreH k`,
   its polynomial and a.e. pointwise formulas, uniqueness by polynomial density, and the
   spectral isomorphisms `legendreOpSubSMulEquiv k r hr : LegendreH (k + 2) ≃L[ℝ] LegendreH k`
   for every `r` outside `{n * (n + 1) | n : ℕ}`.

## Main declarations

* `LegendreSobolev.legendreCoeff`, `LegendreSobolev.legendreCoeff_def`,
  `LegendreSobolev.legendreCoeff_eq_inner`, `LegendreSobolev.abs_legendreCoeff_le`,
  `LegendreSobolev.legendreCoeff_zero`, `LegendreSobolev.legendreCoeff_add`,
  `LegendreSobolev.legendreCoeff_neg`, `LegendreSobolev.legendreCoeff_sub`,
  `LegendreSobolev.legendreCoeff_smul`, `LegendreSobolev.legendreCoeff_toLowerCLM`,
  `LegendreSobolev.legendreCoeff_legendreNormed`, `LegendreSobolev.inner_legendreNormed_left`,
  `LegendreSobolev.inner_legendreNormed_right`.
* `LegendreSobolev.legendreBasisElem`, `LegendreSobolev.legendreBasisElem_def`,
  `LegendreSobolev.orthonormal_legendreBasisElem`,
  `LegendreSobolev.orthogonal_span_legendreBasisElem_eq_bot`,
  `LegendreSobolev.legendreHilbertBasis`, `LegendreSobolev.coe_legendreHilbertBasis`,
  `LegendreSobolev.legendreHilbertBasis_apply`, `LegendreSobolev.topologicalClosure_range_ofPoly`,
  `LegendreSobolev.dense_range_ofPoly`.
* `LegendreSobolev.inner_legendreHilbertBasis_eq`,
  `LegendreSobolev.repr_legendreHilbertBasis_apply`,
  `LegendreSobolev.summable_legendreSobolevWeight_mul_sq`,
  `LegendreSobolev.norm_sq_eq_tsum_legendreSobolevWeight`,
  `LegendreSobolev.inner_eq_tsum_legendreSobolevWeight`,
  `LegendreSobolev.summable_pow_mul_legendreCoeff_sq`,
  `LegendreSobolev.exists_norm_sq_equiv_tsum_pow`, `LegendreSobolev.exists_legendreH_of_summable`.
* `LegendreSobolev.legendreOp`, `LegendreSobolev.legendreOp_legendreNormed`,
  `LegendreSobolev.legendreCoeff_legendreOp`, `LegendreSobolev.legendreOp_ofPoly`,
  `LegendreSobolev.legendreOp_unique_of_ofPoly`, `LegendreSobolev.value_legendreOp_ae`,
  `LegendreSobolev.legendreOpSubSMulEquiv`, `LegendreSobolev.legendreOpSubSMulEquiv_apply`.
-/

public section

noncomputable section

namespace LegendreSobolev

open Filter MeasureTheory Polynomial Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ENNReal InnerProductSpace lp Topology

/-! ### Legendre coefficients and weak-spectral integration by parts -/

section LegendreCoeff

/-- The `n`-th $L^2((-1, 1))$-normalized Legendre expansion coefficient of `u : LegendreH k`. -/
def legendreCoeff {k : ℕ} (u : LegendreH k) (n : ℕ) : ℝ :=
  ∫ ζ in Ioo (-1 : ℝ) 1, value u ζ * (legendreNormedPoly n).eval ζ

/-- Definitional unfolding of `LegendreSobolev.legendreCoeff`. -/
theorem legendreCoeff_def {k : ℕ} (u : LegendreH k) (n : ℕ) :
    legendreCoeff u n = ∫ ζ in Ioo (-1 : ℝ) 1, value u ζ * (legendreNormedPoly n).eval ζ := by
  rfl

private lemma value_legendreNormed_ae (k n : ℕ) :
    ⇑(value (legendreNormed k n)) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      fun ζ ↦ (legendreNormedPoly n).eval ζ := by
  rw [legendreNormed_def]; exact value_ofPoly_ae k (legendreNormedPoly n)

/-- Expression of `legendreCoeff u n` as an $L^2((-1, 1))$ inner product. -/
theorem legendreCoeff_eq_inner {k : ℕ} (u : LegendreH k) (n : ℕ) :
    legendreCoeff u n = inner ℝ (value (legendreNormed 0 n)) (value u) := by
  rw [legendreCoeff_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [value_legendreNormed_ae 0 n] with ζ hζ
  rw [RCLike.inner_apply, hζ, conj_trivial, mul_comm]

private lemma norm_value_legendreNormed_zero (n : ℕ) :
    ‖value (legendreNormed 0 n)‖ = 1 := by
  have hsq : ‖value (legendreNormed 0 n)‖ ^ 2 = 1 := by
    rw [← toZeroEquiv_apply, toZeroEquiv.norm_map, ← real_inner_self_eq_norm_sq,
      inner_legendreNormed]
    simp [legendreSobolevWeight_def]
  nlinarith [norm_nonneg (value (legendreNormed 0 n)), hsq]

/-- Cauchy–Schwarz bound `|legendreCoeff u n| ≤ ‖u‖`. -/
theorem abs_legendreCoeff_le {k : ℕ} (u : LegendreH k) (n : ℕ) : |legendreCoeff u n| ≤ ‖u‖ := by
  rw [legendreCoeff_eq_inner]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_value_legendreNormed_zero, one_mul]
  exact norm_value_le u

/-- Legendre coefficients vanish at `0`. -/
@[simp, grind =] theorem legendreCoeff_zero {k : ℕ} (n : ℕ) :
    legendreCoeff (0 : LegendreH k) n = 0 := by simp [legendreCoeff_eq_inner]

/-- Additivity of `LegendreSobolev.legendreCoeff`. -/
@[simp, grind =] theorem legendreCoeff_add {k : ℕ} (u v : LegendreH k) (n : ℕ) :
    legendreCoeff (u + v) n = legendreCoeff u n + legendreCoeff v n := by
  simp [legendreCoeff_eq_inner, inner_add_right]

/-- Negation of `LegendreSobolev.legendreCoeff`. -/
@[simp, grind =] theorem legendreCoeff_neg {k : ℕ} (u : LegendreH k) (n : ℕ) :
    legendreCoeff (-u) n = -legendreCoeff u n := by simp [legendreCoeff_eq_inner]

/-- Subtraction of `LegendreSobolev.legendreCoeff`. -/
@[simp, grind =] theorem legendreCoeff_sub {k : ℕ} (u v : LegendreH k) (n : ℕ) :
    legendreCoeff (u - v) n = legendreCoeff u n - legendreCoeff v n := by
  simp [legendreCoeff_eq_inner, inner_sub_right]

/-- Scalar homogeneity of `LegendreSobolev.legendreCoeff`. -/
@[simp, grind =] theorem legendreCoeff_smul {k : ℕ} (c : ℝ) (u : LegendreH k) (n : ℕ) :
    legendreCoeff (c • u) n = c * legendreCoeff u n := by
  simp [legendreCoeff_eq_inner, inner_smul_right]

/-- Restriction via `toLowerCLM` preserves all Legendre coefficients. -/
@[simp, grind =] theorem legendreCoeff_toLowerCLM {k m : ℕ} (hkm : k ≤ m) (u : LegendreH m)
    (n : ℕ) : legendreCoeff (toLowerCLM hkm u) n = legendreCoeff u n := by
  simp [legendreCoeff_eq_inner]

/-- Legendre coefficients of normalized Legendre polynomials satisfy the Kronecker delta. -/
@[simp] theorem legendreCoeff_legendreNormed (k m n : ℕ) :
    legendreCoeff (legendreNormed k m) n = if m = n then 1 else 0 := by
  have hval : value (legendreNormed k m) = value (legendreNormed 0 m) :=
    Lp.ext ((value_legendreNormed_ae k m).trans (value_legendreNormed_ae 0 m).symm)
  rw [legendreCoeff_eq_inner, hval, ← toZeroEquiv_apply, ← toZeroEquiv_apply,
    toZeroEquiv.inner_map_map, inner_legendreNormed, legendreSobolevWeight_def]
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
    Finset.prod_empty]
  by_cases h : m = n
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma coe_deriv_congr {k : ℕ} {j₁ j₂ : Fin (k + 1)} (hj : j₁ = j₂)
    (u : LegendreH k) : (deriv j₁ u : ℝ → ℝ) = deriv j₂ u := by subst hj; rfl

private lemma integrableOn_of_integrable_legendreMeasure {j : ℕ} {F : ℝ → ℝ}
    (hF : Integrable F (legendreMeasure j)) :
    IntegrableOn (fun ζ ↦ (1 - ζ ^ 2) ^ j * F ζ) (Ioo (-1 : ℝ) 1) volume := by
  rw [legendreMeasure_def, weightedLebesgue_def, restrict_withDensity' (Ioo (-1 : ℝ) 1),
    integrable_withDensity_iff_integrable_smul₀'
      (continuous_legendreWeight j).measurable.aemeasurable.ennreal_ofReal.restrict
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hF
  refine hF.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with ζ hζ
  rw [smul_eq_mul, ENNReal.toReal_ofReal
    (legendreWeight_nonneg_of_mem_Icc j (Ioo_subset_Icc_self hζ)), legendreWeight_apply]

private lemma integrableOn_legendreWeight_mul_poly {k : ℕ} (u : LegendreH k) {j : ℕ}
    (hj : j ≤ k) (q : ℝ[X]) :
    IntegrableOn (fun ζ ↦ (1 - ζ ^ 2) ^ j *
      (q.eval ζ * deriv ⟨j, Nat.lt_succ_of_le hj⟩ u ζ)) (Ioo (-1 : ℝ) 1) volume := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn q.continuous.continuousOn
  have hq : MemLp (fun ζ ↦ q.eval ζ) 2 (legendreMeasure j) :=
    memLp_legendreMeasure_of_bound j q.continuous.aestronglyMeasurable.restrict
      fun ζ hζ ↦ hM ζ (Ioo_subset_Icc_self hζ)
  refine integrableOn_of_integrable_legendreMeasure
    ((L2.integrable_inner (hq.toLp (fun ζ ↦ q.eval ζ))
      (deriv ⟨j, Nat.lt_succ_of_le hj⟩ u)).congr ?_)
  filter_upwards [hq.coeFn_toLp] with ζ hζ
  rw [RCLike.inner_apply, hζ, conj_trivial, mul_comm]

private lemma setIntegral_abs_le_sqrt_mul_sq {s : Set ℝ}
    [IsFiniteMeasure (volume.restrict s)] {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict s)) :
    ∫ t in s, |g t| ≤ Real.sqrt (volume.real s) * Real.sqrt (∫ t in s, (g t) ^ 2) := by
  let G : Lp ℝ 2 (volume.restrict s) := hg.toLp g
  have hG := hg.coeFn_toLp
  have hcs := Lp.integral_norm_le_mul_norm G
  have h1 : ∫ t in s, ‖G t‖ = ∫ t in s, |g t| :=
    integral_congr_ae (hG.mono fun _ ht ↦ by dsimp only; rw [ht, Real.norm_eq_abs])
  have h2 : ‖G‖ = Real.sqrt (∫ t in s, (g t) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg G), ← Lp.integral_norm_sq_eq_norm_sq G]
    exact congrArg Real.sqrt (integral_congr_ae (hG.mono fun _ ht ↦ by
      dsimp only; rw [ht, Real.norm_eq_abs, sq_abs]))
  have hv : ((volume.restrict s) univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal =
      Real.sqrt (volume.real s) := by
    rw [Measure.restrict_apply_univ, ENNReal.toReal_ofNat,
      show (1 - 1 / (2 : ℝ) : ℝ) = 1 / 2 by norm_num, ← ENNReal.toReal_rpow,
      Measure.real_def, Real.sqrt_eq_rpow]
  rwa [h1, h2, hv] at hcs

private lemma intervalIntegral_tendsto_Ioo {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo (-1 : ℝ) 1) volume) {a b : ℕ → ℝ}
    (hsub : ∀ N, Ioc (a N) (b N) ⊆ Ioo (-1 : ℝ) 1) (hle : ∀ N, a N ≤ b N)
    (ha : Tendsto a atTop (𝓝 (-1))) (hb : Tendsto b atTop (𝓝 1)) :
    Tendsto (fun N ↦ ∫ ζ in a N..b N, f ζ) atTop (𝓝 (∫ ζ in Ioo (-1 : ℝ) 1, f ζ)) := by
  have hbound : Integrable ((Ioo (-1 : ℝ) 1).indicator (fun ζ ↦ ‖f ζ‖)) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hf.norm
  have h_eq : (fun N ↦ ∫ ζ in a N..b N, f ζ) =
      fun N ↦ ∫ ζ, (Ioc (a N) (b N)).indicator f ζ :=
    funext fun N ↦ by
      rw [intervalIntegral.integral_of_le (hle N), integral_indicator measurableSet_Ioc]
  rw [h_eq, ← integral_indicator measurableSet_Ioo]
  refine tendsto_integral_of_dominated_convergence
    ((Ioo (-1 : ℝ) 1).indicator (fun ζ ↦ ‖f ζ‖))
    (fun N ↦ ((integrable_indicator_iff measurableSet_Ioc).mpr
      (hf.mono_set (hsub N))).aestronglyMeasurable) hbound
    (fun N ↦ Eventually.of_forall fun ζ ↦ by
      by_cases hζ : ζ ∈ Ioc (a N) (b N)
      · rw [indicator_of_mem hζ, indicator_of_mem (hsub N hζ)]
      · rw [indicator_of_notMem hζ, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ norm_nonneg _) ζ)
    (Eventually.of_forall fun ζ ↦ by
      by_cases hζ : ζ ∈ Ioo (-1 : ℝ) 1
      · rw [indicator_of_mem hζ]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [ha.eventually (eventually_lt_nhds hζ.1),
          hb.eventually (eventually_gt_nhds hζ.2)] with N hN1 hN2
        exact (Set.indicator_of_mem (⟨hN1, hN2.le⟩ : ζ ∈ Ioc (a N) (b N)) f).symm
      · rw [indicator_of_notMem hζ]
        refine tendsto_const_nhds.congr' (Eventually.of_forall fun N ↦ ?_)
        exact (Set.indicator_of_notMem (fun h ↦ hζ (hsub N h)) f).symm)

private lemma iterate_derivative_C_mul (c : ℝ) (p : ℝ[X]) :
    ∀ t : ℕ, Polynomial.derivative^[t] (Polynomial.C c * p) =
      Polynomial.C c * Polynomial.derivative^[t] p
  | 0 => by simp
  | t + 1 => by simp [Function.iterate_succ_apply', iterate_derivative_C_mul c p t]

private lemma legendreNormedPoly_iterate_ode (n m : ℕ) (ζ : ℝ) :
    (1 - ζ ^ 2) * (Polynomial.derivative^[m + 2] (legendreNormedPoly n)).eval ζ -
      2 * ((m : ℝ) + 1) * ζ * (Polynomial.derivative^[m + 1] (legendreNormedPoly n)).eval ζ +
      ((n : ℝ) - m) * (n + m + 1) * (Polynomial.derivative^[m] (legendreNormedPoly n)).eval ζ =
      0 := by
  have hode := Polynomial.iterate_derivative_legendre_eval_ode n m ζ
  rw [legendreNormedPoly_def, iterate_derivative_C_mul, iterate_derivative_C_mul,
    iterate_derivative_C_mul]
  simp only [eval_mul, eval_C]
  linear_combination Real.sqrt ((2 * (n : ℝ) + 1) / 2) * hode

private lemma exists_small_boundary_point {m n : ℕ} (f φ : ℝ → ℝ)
    (g : Lp ℝ 2 (legendreMeasure m)) (hf_ae : f =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] ⇑g)
    (hf_cont : ContinuousOn f (Ioo (-1 : ℝ) 1))
    (hφ : ∀ ζ, φ ζ = (1 - ζ ^ 2) ^ (m + 1) *
      ((Polynomial.derivative^[m + 1] (legendreNormedPoly n)).eval ζ))
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ ζ ∈ Icc (-1 : ℝ) 1,
      |(Polynomial.derivative^[m + 1] (legendreNormedPoly n)).eval ζ| ≤ M)
    {c d : ℝ} (hcd : c < d) (hsub : Icc c d ⊆ Ioo (-1 : ℝ) 1) {ε : ℝ} (hε : 0 < ε)
    (hcd_eq : d - c = ε) (hs_le : ∀ ζ ∈ Icc c d, 1 - ζ ^ 2 ≤ 4 * ε) :
    ∃ ξ ∈ Icc c d, |φ ξ * f ξ| ≤ (4 * M * ‖g‖ + 1) * Real.sqrt ε := by
  have hIoc_sub : Ioc c d ⊆ Ioo (-1 : ℝ) 1 := Ioc_subset_Icc_self.trans hsub
  let B : ℝ → ℝ := fun t ↦ Real.sqrt ((1 - t ^ 2) ^ m) * |f t|
  have hB2_ae : (fun t ↦ (B t) ^ 2) =ᵐ[volume.restrict (Ioc c d)]
      fun t ↦ (1 - t ^ 2) ^ m * (g t) ^ 2 := by
    filter_upwards [ae_mono (Measure.restrict_mono hIoc_sub le_rfl) hf_ae,
      ae_restrict_mem measurableSet_Ioc] with t ht hmem
    have hnn : 0 ≤ (1 - t ^ 2) ^ m :=
      pow_nonneg (by have h := hIoc_sub hmem; nlinarith [h.1, h.2]) m
    rw [show (B t) ^ 2 = (Real.sqrt ((1 - t ^ 2) ^ m)) ^ 2 * |f t| ^ 2 by dsimp [B]; ring,
      Real.sq_sqrt hnn, sq_abs, ht]
  have hg2_int : IntegrableOn (fun t ↦ (1 - t ^ 2) ^ m * (g t) ^ 2) (Ioo (-1 : ℝ) 1) volume :=
    integrableOn_of_integrable_legendreMeasure (Lp.memLp g).integrable_sq
  have hB_mem : MemLp B 2 (volume.restrict (Ioc c d)) := by
    have hB_meas : AEStronglyMeasurable B (volume.restrict (Ioc c d)) :=
      (((continuous_const.sub (continuous_id.pow 2)).pow m).sqrt.continuousOn.mul
        (hf_cont.mono hIoc_sub).abs).aestronglyMeasurable measurableSet_Ioc
    rw [memLp_two_iff_integrable_sq hB_meas]
    exact (hg2_int.mono_set hIoc_sub).congr_fun_ae hB2_ae.symm
  have : IsFiniteMeasure (volume.restrict (Ioc c d)) := ⟨by simp⟩
  have hB_int : ∫ t in c..d, |B t| ≤ Real.sqrt ε * ‖g‖ := by
    have hcs := setIntegral_abs_le_sqrt_mul_sq hB_mem
    rw [Real.volume_real_Ioc_of_le hcd.le, hcd_eq,
      ← intervalIntegral.integral_of_le hcd.le, ← intervalIntegral.integral_of_le hcd.le] at hcs
    have hB_sq : ∫ t in c..d, (B t) ^ 2 ≤ ‖g‖ ^ 2 := by
      have hcongr : ∫ ζ in Ioo (-1 : ℝ) 1, (1 - ζ ^ 2) ^ m * ‖g ζ‖ ^ 2 =
          ∫ ζ in Ioo (-1 : ℝ) 1, (1 - ζ ^ 2) ^ m * (g ζ) ^ 2 :=
        integral_congr_ae (Eventually.of_forall fun _ ↦ by
          dsimp only; rw [Real.norm_eq_abs, sq_abs])
      rw [intervalIntegral.integral_of_le hcd.le, integral_congr_ae hB2_ae,
        ← Lp.integral_norm_sq_eq_norm_sq g, integral_legendreMeasure_real, hcongr]
      exact setIntegral_mono_set hg2_int ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Eventually.of_forall fun t ht ↦
          mul_nonneg (pow_nonneg (by nlinarith [ht.1, ht.2]) m) (sq_nonneg _)))
        hIoc_sub.eventuallySubset
    have hsq_le : Real.sqrt (∫ t in c..d, (B t) ^ 2) ≤ ‖g‖ := by
      rw [← Real.sqrt_sq (norm_nonneg g)]; exact Real.sqrt_le_sqrt hB_sq
    exact hcs.trans (mul_le_mul_of_nonneg_left hsq_le (Real.sqrt_nonneg _))
  have hφf_pw : ∀ t ∈ Icc c d, |φ t * f t| ≤ (4 * M * ε) * |B t| := fun t ht ↦ by
    have htIoo := hsub ht
    have h1mt : 0 ≤ 1 - t ^ 2 := by nlinarith [htIoo.1, htIoo.2]
    have hsqrt_le1 : Real.sqrt ((1 - t ^ 2) ^ m) ≤ 1 :=
      Real.sqrt_le_one.mpr (pow_le_one₀ h1mt (by nlinarith))
    have hpow : (1 - t ^ 2) ^ (m + 1) =
        (1 - t ^ 2) * Real.sqrt ((1 - t ^ 2) ^ m) * Real.sqrt ((1 - t ^ 2) ^ m) := by
      rw [mul_assoc, Real.mul_self_sqrt (pow_nonneg h1mt m), pow_succ']
    calc |φ t * f t|
        = ((1 - t ^ 2) * Real.sqrt ((1 - t ^ 2) ^ m) *
            |(Polynomial.derivative^[m + 1] (legendreNormedPoly n)).eval t|) *
            (Real.sqrt ((1 - t ^ 2) ^ m) * |f t|) := by
          rw [hφ, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg h1mt _), hpow]; ring
      _ ≤ (4 * ε * 1 * M) * |B t| :=
          mul_le_mul (mul_le_mul (mul_le_mul (hs_le t ht) hsqrt_le1 (Real.sqrt_nonneg _)
            (by positivity)) (hM t (Ioo_subset_Icc_self htIoo)) (abs_nonneg _) (by positivity))
            (le_abs_self _) (by positivity) (by positivity)
      _ = (4 * M * ε) * |B t| := by ring
  have hφ_cont : Continuous φ := by
    have : φ = fun ζ ↦ (1 - ζ ^ 2) ^ (m + 1) *
        ((Polynomial.derivative^[m + 1] (legendreNormedPoly n)).eval ζ) := funext hφ
    rw [this]; fun_prop
  have hφf_int : IntervalIntegrable (fun t ↦ |φ t * f t|) volume c d :=
    ((hφ_cont.continuousOn.mul (hf_cont.mono fun _ hx ↦ hsub hx)).abs).intervalIntegrable_of_Icc
      hcd.le
  have hB_int_able : IntervalIntegrable (fun t ↦ (4 * M * ε) * |B t|) volume c d :=
    intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le |>.mpr
      ((hB_mem.integrable one_le_two).abs.const_mul _)
  have hle_int : ∫ t in c..d, |φ t * f t| ≤ (4 * M * ‖g‖) * ε * Real.sqrt ε := by
    calc ∫ t in c..d, |φ t * f t|
        ≤ ∫ t in c..d, (4 * M * ε) * |B t| :=
          intervalIntegral.integral_mono_on hcd.le hφf_int hB_int_able hφf_pw
      _ = (4 * M * ε) * ∫ t in c..d, |B t| := intervalIntegral.integral_const_mul _ _
      _ ≤ (4 * M * ε) * (Real.sqrt ε * ‖g‖) := mul_le_mul_of_nonneg_left hB_int (by positivity)
      _ = (4 * M * ‖g‖) * ε * Real.sqrt ε := by ring
  by_contra hno; push Not at hno
  have hlow : ((4 * M * ‖g‖ + 1) * Real.sqrt ε) * ε ≤ ∫ t in c..d, |φ t * f t| := by
    calc ((4 * M * ‖g‖ + 1) * Real.sqrt ε) * ε
        = ∫ _ in c..d, (4 * M * ‖g‖ + 1) * Real.sqrt ε := by
          rw [intervalIntegral.integral_const, hcd_eq, smul_eq_mul, mul_comm]
      _ ≤ ∫ t in c..d, |φ t * f t| :=
          intervalIntegral.integral_mono_on hcd.le intervalIntegrable_const hφf_int
            fun t ht ↦ (hno t ht).le
  have hpos : 0 < ε * Real.sqrt ε := mul_pos hε (Real.sqrt_pos.mpr hε)
  nlinarith

private lemma ibp_step_legendre {k : ℕ} (u : LegendreH k) (n m : ℕ) (hm : m + 1 ≤ k) :
    ∫ ζ in Ioo (-1 : ℝ) 1, (1 - ζ ^ 2) ^ (m + 1) *
      ((Polynomial.derivative^[m + 1] (legendreNormedPoly n)).eval ζ *
        deriv ⟨m + 1, Nat.lt_succ_of_le hm⟩ u ζ) =
    ((n : ℝ) - m) * (n + m + 1) *
      ∫ ζ in Ioo (-1 : ℝ) 1, (1 - ζ ^ 2) ^ m *
        ((Polynomial.derivative^[m] (legendreNormedPoly n)).eval ζ *
          deriv ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ u ζ) := by
  let v : LegendreH (m + 1) := toLowerCLM hm u
  let w : ℝ → ℝ := iteratedDeriv m (acRep v)
  let w' : ℝ → ℝ := iteratedDeriv (m + 1) (acRep v)
  let jm : Fin (k + 1) := ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩
  let jm1 : Fin (k + 1) := ⟨m + 1, Nat.lt_succ_of_le hm⟩
  have hw_ae : w =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] ⇑(deriv jm u) := by
    refine (iteratedDeriv_acRep_ae v ⟨m, by omega⟩).trans ?_
    rw [show (deriv (⟨m, by omega⟩ : Fin (m + 2)) v : ℝ → ℝ) = deriv jm u from by
      dsimp [v]; rw [deriv_toLowerCLM]; exact coe_deriv_congr (Fin.ext rfl) u]
  have hw'_ae : w' =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] ⇑(deriv jm1 u) := by
    refine (iteratedDeriv_acRep_ae v ⟨m + 1, by omega⟩).trans ?_
    rw [show (deriv (⟨m + 1, by omega⟩ : Fin (m + 2)) v : ℝ → ℝ) = deriv jm1 u from by
      dsimp [v]; rw [deriv_toLowerCLM]; exact coe_deriv_congr (Fin.ext rfl) u]
  have hw_locAC : LocallyACOn ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ w :=
    (iteratedLocallyAC_acRep v).locallyACOn_iteratedDeriv (le_refl m)
  have hw_cont : ContinuousOn w (Ioo (-1 : ℝ) 1) := continuousOn_iteratedDeriv_acRep v (le_refl m)
  let R : ℝ[X] := Polynomial.derivative^[m + 1] (legendreNormedPoly n)
  let R0 : ℝ[X] := Polynomial.derivative^[m] (legendreNormedPoly n)
  let φ : ℝ → ℝ := fun ζ ↦ (1 - ζ ^ 2) ^ (m + 1) * R.eval ζ
  let φ' : ℝ → ℝ := fun ζ ↦ -(((n : ℝ) - m) * (n + m + 1)) * ((1 - ζ ^ 2) ^ m * R0.eval ζ)
  have hφ_deriv : ∀ ζ : ℝ, HasDerivAt φ (φ' ζ) ζ := fun ζ ↦ by
    have hbase : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * ζ) ζ :=
      ((hasDerivAt_const ζ (1 : ℝ)).fun_sub (hasDerivAt_pow 2 ζ)).congr_deriv
        (show (0 : ℝ) - 2 * ζ ^ (2 - 1) = -2 * ζ by ring)
    have hw1 : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) ^ (m + 1))
        (((m : ℝ) + 1) * (1 - ζ ^ 2) ^ m * (-2 * ζ)) ζ := by
      convert hbase.pow (m + 1) using 1; push_cast; simp
    refine (hw1.fun_mul (R.hasDerivAt ζ)).congr_deriv ?_
    have hR' : Polynomial.derivative R = Polynomial.derivative^[m + 2] (legendreNormedPoly n) :=
      (Function.iterate_succ_apply' Polynomial.derivative (m + 1) (legendreNormedPoly n)).symm
    dsimp only [φ', R0]; rw [hR']
    linear_combination (1 - ζ ^ 2) ^ m * legendreNormedPoly_iterate_ode n m ζ
  have hibp_ab : ∀ {a b : ℝ}, a < b → Icc a b ⊆ Ioo (-1 : ℝ) 1 →
      ∫ ζ in a..b, (1 - ζ ^ 2) ^ (m + 1) * (R.eval ζ * deriv jm1 u ζ) =
        φ b * w b - φ a * w a + ((n : ℝ) - m) * (n + m + 1) *
          ∫ ζ in a..b, (1 - ζ ^ 2) ^ m * (R0.eval ζ * deriv jm u ζ) := by
    intro a b hab hsub
    have hφ'_cont : Continuous φ' :=
      continuous_const.mul
        (((continuous_const.sub (continuous_id.pow 2)).pow m).mul R0.continuous)
    have hφ_ac : AbsolutelyContinuousOnInterval φ a b :=
      (continuousOn_of_forall_continuousAt fun t _ ↦
        (hφ_deriv t).continuousAt).absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
        countable_empty (fun t _ ↦ hφ_deriv t) (hφ'_cont.intervalIntegrable a b)
    have hw_ac : AbsolutelyContinuousOnInterval w a b :=
      (locallyACOn_def _ _).mp hw_locAC a b hab hsub
    have hgg' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt w (w' t) t := by
      filter_upwards [hw_ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht hmem
      have hd := (ht (uIoc_subset_uIcc hmem)).hasDerivAt
      have heq : _root_.deriv w t = w' t := by
        dsimp only [w, w']; exact congrFun (iteratedDeriv_succ (n := m) (f := acRep v)).symm t
      rwa [heq] at hd
    have hparts := hφ_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hw_ac
      (Eventually.of_forall fun t _ ↦ hφ_deriv t) hgg'
    have hIoo_sub : Ioc a b ⊆ Ioo (-1 : ℝ) 1 := Ioc_subset_Icc_self.trans hsub
    have hcongrL : ∫ ζ in a..b, φ ζ * w' ζ =
        ∫ ζ in a..b, (1 - ζ ^ 2) ^ (m + 1) * (R.eval ζ * deriv jm1 u ζ) := by
      rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le]
      refine integral_congr_ae ?_
      filter_upwards [ae_mono (Measure.restrict_mono hIoo_sub le_rfl) hw'_ae] with ζ hζ
      dsimp only [φ]; rw [hζ]; ring
    have hcongrR : ∫ ζ in a..b, φ' ζ * w ζ = -(((n : ℝ) - m) * (n + m + 1)) *
        ∫ ζ in a..b, (1 - ζ ^ 2) ^ m * (R0.eval ζ * deriv jm u ζ) := by
      rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
        ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_mono (Measure.restrict_mono hIoo_sub le_rfl) hw_ae] with ζ hζ
      dsimp only [φ']; rw [hζ]; ring
    rw [hcongrL, hcongrR] at hparts; linarith
  obtain ⟨M, hM⟩ := isCompact_Icc (a := (-1 : ℝ)) (b := 1).exists_bound_of_continuousOn
    R.continuous.continuousOn
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨by norm_num, by norm_num⟩)
  let eps : ℕ → ℝ := fun N ↦ 1 / ((N : ℝ) + 5)
  have heps_pos : ∀ N : ℕ, 0 < eps N := fun N ↦ by dsimp [eps]; positivity
  have heps_le : ∀ N : ℕ, eps N ≤ 1 / 5 := fun N ↦ by
    dsimp [eps]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [N.cast_nonneg (α := ℝ)]
  have hex_a : ∀ N : ℕ, ∃ a ∈ Icc (-1 + eps N) (-1 + 2 * eps N),
      |φ a * w a| ≤ (4 * M * ‖deriv jm u‖ + 1) * Real.sqrt (eps N) := fun N ↦
    exists_small_boundary_point w φ (deriv jm u) hw_ae hw_cont (fun _ ↦ rfl) hM_nn
      (fun ζ hζ ↦ hM ζ hζ) (by linarith [heps_pos N])
      (fun ζ hζ ↦ ⟨by linarith [hζ.1, heps_pos N], by linarith [hζ.2, heps_le N]⟩)
      (heps_pos N) (by ring) fun ζ hζ ↦ by
        calc 1 - ζ ^ 2 = (1 + ζ) * (1 - ζ) := by ring
          _ ≤ (2 * eps N) * 2 := mul_le_mul (by linarith [hζ.2]) (by linarith [hζ.1, heps_pos N])
              (by linarith [hζ.2, heps_le N]) (by positivity)
          _ = 4 * eps N := by ring
  have hex_b : ∀ N : ℕ, ∃ b ∈ Icc (1 - 2 * eps N) (1 - eps N),
      |φ b * w b| ≤ (4 * M * ‖deriv jm u‖ + 1) * Real.sqrt (eps N) := fun N ↦
    exists_small_boundary_point w φ (deriv jm u) hw_ae hw_cont (fun _ ↦ rfl) hM_nn
      (fun ζ hζ ↦ hM ζ hζ) (by linarith [heps_pos N])
      (fun ζ hζ ↦ ⟨by linarith [hζ.1, heps_le N], by linarith [hζ.2, heps_pos N]⟩)
      (heps_pos N) (by ring) fun ζ hζ ↦ by
        calc 1 - ζ ^ 2 = (1 - ζ) * (1 + ζ) := by ring
          _ ≤ (2 * eps N) * 2 := mul_le_mul (by linarith [hζ.1]) (by linarith [hζ.2, heps_pos N])
              (by linarith [hζ.1, heps_le N]) (by positivity)
          _ = 4 * eps N := by ring
  let a : ℕ → ℝ := fun N ↦ (hex_a N).choose
  let b : ℕ → ℝ := fun N ↦ (hex_b N).choose
  have ha_mem : ∀ N, a N ∈ Icc (-1 + eps N) (-1 + 2 * eps N) := fun N ↦ (hex_a N).choose_spec.1
  have hb_mem : ∀ N, b N ∈ Icc (1 - 2 * eps N) (1 - eps N) := fun N ↦ (hex_b N).choose_spec.1
  have hab_lt : ∀ N, a N < b N := fun N ↦ by linarith [(ha_mem N).2, (hb_mem N).1, heps_le N]
  have hab_sub : ∀ N, Icc (a N) (b N) ⊆ Ioo (-1 : ℝ) 1 := fun N ζ hζ ↦
    ⟨by linarith [(ha_mem N).1, heps_pos N, hζ.1], by linarith [(hb_mem N).2, heps_pos N, hζ.2]⟩
  have heps_tend : Tendsto eps atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ha_tend : Tendsto a atTop (𝓝 (-1)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.add heps_tend)
      (by simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul heps_tend))
      (fun N ↦ (ha_mem N).1) (fun N ↦ (ha_mem N).2)
  have hb_tend : Tendsto b atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul heps_tend))
      (by simpa using tendsto_const_nhds.sub heps_tend)
      (fun N ↦ (hb_mem N).1) (fun N ↦ (hb_mem N).2)
  have hbd_tend : Tendsto (fun N ↦ φ (b N) * w (b N) - φ (a N) * w (a N)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ ?_) (by simpa using
        (tendsto_const_nhds (x := 2 * (4 * M * ‖deriv jm u‖ + 1))).mul heps_tend.sqrt))
    rw [Real.norm_eq_abs]
    calc |φ (b N) * w (b N) - φ (a N) * w (a N)|
        ≤ |φ (b N) * w (b N)| + |φ (a N) * w (a N)| := abs_sub _ _
      _ ≤ 2 * (4 * M * ‖deriv jm u‖ + 1) * Real.sqrt (eps N) := by
          linarith [(hex_a N).choose_spec.2, (hex_b N).choose_spec.2]
  have hL_tend := intervalIntegral_tendsto_Ioo (integrableOn_legendreWeight_mul_poly u hm R)
    (fun N ↦ Ioc_subset_Icc_self.trans (hab_sub N)) (fun N ↦ (hab_lt N).le) ha_tend hb_tend
  have hR_tend := (intervalIntegral_tendsto_Ioo
    (integrableOn_legendreWeight_mul_poly u (Nat.le_of_succ_le hm) R0)
    (fun N ↦ Ioc_subset_Icc_self.trans (hab_sub N)) (fun N ↦ (hab_lt N).le) ha_tend
      hb_tend).const_mul (((n : ℝ) - m) * (n + m + 1))
  have heq_fun : (fun N ↦ ∫ ζ in a N..b N,
      (1 - ζ ^ 2) ^ (m + 1) * (R.eval ζ * deriv jm1 u ζ)) =
      fun N ↦ φ (b N) * w (b N) - φ (a N) * w (a N) +
        ((n : ℝ) - m) * (n + m + 1) * ∫ ζ in a N..b N,
          (1 - ζ ^ 2) ^ m * (R0.eval ζ * deriv jm u ζ) :=
    funext fun N ↦ hibp_ab (hab_lt N) (hab_sub N)
  rw [heq_fun] at hL_tend
  have hlim := tendsto_nhds_unique hL_tend (hbd_tend.add hR_tend)
  simpa only [zero_add, R, R0] using hlim

private lemma integral_legendreWeight_deriv_eq {k : ℕ} (u : LegendreH k) (n : ℕ) :
    ∀ (j : ℕ) (hj : j ≤ k),
      ∫ ζ in Ioo (-1 : ℝ) 1, (1 - ζ ^ 2) ^ j *
        ((Polynomial.derivative^[j] (legendreNormedPoly n)).eval ζ *
          deriv ⟨j, Nat.lt_succ_of_le hj⟩ u ζ) =
      (∏ i ∈ Finset.range j, ((n : ℝ) - i) * (n + i + 1)) * legendreCoeff u n
  | 0, _ => by
      simp only [pow_zero, one_mul, Function.iterate_zero, id_eq, Finset.range_zero,
        Finset.prod_empty, legendreCoeff_def]
      have hd0 : (deriv ⟨0, Nat.lt_succ_of_le (Nat.zero_le k)⟩ u : ℝ → ℝ) = deriv 0 u :=
        coe_deriv_congr (Fin.ext rfl) u
      refine integral_congr_ae ?_
      filter_upwards [value_ae_eq_deriv_zero u] with ζ hζ
      rw [hd0, ← hζ, mul_comm]
  | m + 1, hm => by
      rw [ibp_step_legendre u n m hm,
        integral_legendreWeight_deriv_eq u n m (Nat.le_of_succ_le hm),
        Finset.prod_range_succ, mul_assoc]
      ring

/-- Weak-spectral integration-by-parts identity: for every `u : LegendreH k` and `n : ℕ`,
`inner ℝ (legendreNormed k n) u = legendreSobolevWeight k n * legendreCoeff u n`. -/
theorem inner_legendreNormed_left (k n : ℕ) (u : LegendreH k) :
    inner ℝ (legendreNormed k n) u = legendreSobolevWeight k n * legendreCoeff u n := by
  rw [inner_eq, legendreSobolevWeight_def, Finset.sum_mul,
    ← Fin.sum_univ_eq_sum_range (fun j ↦
      (∏ i ∈ Finset.range j, ((n : ℝ) - i) * (n + i + 1)) * legendreCoeff u n) (k + 1)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hjk : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
  have heq : (fun ζ ↦ (1 - ζ ^ 2) ^ j.val *
      (deriv j (legendreNormed k n) ζ * deriv j u ζ)) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      fun ζ ↦ (1 - ζ ^ 2) ^ j.val *
        ((Polynomial.derivative^[j.val] (legendreNormedPoly n)).eval ζ *
          deriv ⟨j.val, Nat.lt_succ_of_le hjk⟩ u ζ) := by
    filter_upwards [deriv_ofPoly_ae k (legendreNormedPoly n) j] with ζ hζ
    rw [legendreNormed_def, hζ]
  rw [integral_congr_ae heq, integral_legendreWeight_deriv_eq u n j.val hjk]

/-- Symmetric form of `LegendreSobolev.inner_legendreNormed_left`. -/
theorem inner_legendreNormed_right (k n : ℕ) (u : LegendreH k) :
    inner ℝ u (legendreNormed k n) = legendreSobolevWeight k n * legendreCoeff u n := by
  rw [real_inner_comm, inner_legendreNormed_left]

end LegendreCoeff

/-! ### Hilbert basis and polynomial density in `LegendreH k` -/

section HilbertBasisAndDensity

/-- Normalized Legendre basis element in `LegendreH k` of degree `n`. -/
def legendreBasisElem (k n : ℕ) : LegendreH k :=
  (Real.sqrt (legendreSobolevWeight k n))⁻¹ • legendreNormed k n

/-- Definitional unfolding of `LegendreSobolev.legendreBasisElem`. -/
theorem legendreBasisElem_def (k n : ℕ) :
    legendreBasisElem k n =
      (Real.sqrt (legendreSobolevWeight k n))⁻¹ • legendreNormed k n := by rfl

/-- Orthonormality of `LegendreSobolev.legendreBasisElem k` in `LegendreH k`. -/
theorem orthonormal_legendreBasisElem (k : ℕ) : Orthonormal ℝ (legendreBasisElem k) := by
  rw [orthonormal_iff_ite]; intro m n
  rw [legendreBasisElem_def, legendreBasisElem_def, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, inner_legendreNormed]
  split_ifs with hmn
  · subst hmn
    have hw : (0 : ℝ) < legendreSobolevWeight k m :=
      zero_lt_one.trans_le (one_le_legendreSobolevWeight k m)
    have hsq : 0 < Real.sqrt (legendreSobolevWeight k m) := Real.sqrt_pos.mpr hw
    calc (Real.sqrt (legendreSobolevWeight k m))⁻¹ *
          ((Real.sqrt (legendreSobolevWeight k m))⁻¹ * legendreSobolevWeight k m)
        = (Real.sqrt (legendreSobolevWeight k m))⁻¹ *
            ((Real.sqrt (legendreSobolevWeight k m))⁻¹ *
              (Real.sqrt (legendreSobolevWeight k m) *
                Real.sqrt (legendreSobolevWeight k m))) := by
          rw [Real.mul_self_sqrt hw.le]
      _ = 1 := by field_simp [hsq.ne']
  · simp

/-- The span of `legendreBasisElem k` has trivial orthogonal complement in `LegendreH k`. -/
theorem orthogonal_span_legendreBasisElem_eq_bot (k : ℕ) :
    (Submodule.span ℝ (Set.range (legendreBasisElem k)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro u hu
  have hcoeff : ∀ n : ℕ, legendreCoeff u n = 0 := fun n ↦ by
    have horth := (Submodule.mem_orthogonal _ _).mp hu _ (Submodule.subset_span ⟨n, rfl⟩)
    rw [legendreBasisElem_def, inner_smul_left, RCLike.conj_to_real,
      inner_legendreNormed_left] at horth
    have hsqrt_pos : 0 < Real.sqrt (legendreSobolevWeight k n) :=
      Real.sqrt_pos.mpr (zero_lt_one.trans_le (one_le_legendreSobolevWeight k n))
    have hw_ne : legendreSobolevWeight k n ≠ 0 :=
      (zero_lt_one.trans_le (one_le_legendreSobolevWeight k n)).ne'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp horth).resolve_left
      (inv_ne_zero hsqrt_pos.ne'))).resolve_left hw_ne
  have hpoly : ∀ p : ℝ[X], ∫ ζ in Ioo (-1 : ℝ) 1, value u ζ * p.eval ζ = 0 := fun p ↦ by
    have hp_deg : p.degree < ((p.natDegree + 1 : ℕ) : WithBot ℕ) := by
      by_cases hp0 : p = 0
      · simp [hp0]
      · rw [Polynomial.degree_eq_natDegree hp0]; exact Nat.cast_lt.mpr (Nat.lt_succ_self _)
    obtain ⟨c, hc⟩ := Polynomial.exists_eq_sum_legendre hp_deg
    have hcongr : (fun ζ ↦ value u ζ * p.eval ζ) =
        fun ζ ↦ ∑ j ∈ Finset.range (p.natDegree + 1),
          (c j * (Real.sqrt ((2 * (j : ℝ) + 1) / 2))⁻¹) *
            (value u ζ * (legendreNormedPoly j).eval ζ) := by
      ext ζ
      conv_lhs => rw [hc]
      have hev := map_sum (Polynomial.evalRingHom ζ)
        (fun j ↦ C (c j) * legendre j) (Finset.range (p.natDegree + 1))
      simp only [coe_evalRingHom, eval_mul, eval_C] at hev
      rw [hev, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpos : 0 < Real.sqrt ((2 * (j : ℝ) + 1) / 2) := Real.sqrt_pos.mpr (by positivity)
      rw [legendreNormedPoly_def, eval_mul, eval_C]
      field_simp [hpos.ne']
    rw [hcongr, integral_finsetSum]
    · exact Finset.sum_eq_zero fun j _ ↦ by
        rw [integral_const_mul, ← legendreCoeff_def, hcoeff j, mul_zero]
    · intro j _
      refine ((integrableOn_legendreWeight_mul_poly u (Nat.zero_le k)
        (legendreNormedPoly j)).congr_fun_ae ?_).const_mul _
      have hd0 : (deriv ⟨0, Nat.lt_succ_of_le (Nat.zero_le k)⟩ u : ℝ → ℝ) = deriv 0 u :=
        coe_deriv_congr (Fin.ext rfl) u
      filter_upwards [value_ae_eq_deriv_zero u] with ζ hζ
      rw [pow_zero, one_mul, hd0, ← hζ, mul_comm]
  let μ : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioo]⟩
  have hbcf : ∀ f : ℝ →ᵇ ℝ, inner ℝ (value u) (BoundedContinuousFunction.toLp 2 μ ℝ f) = 0 := by
    intro f
    have hinner : inner ℝ (value u) (BoundedContinuousFunction.toLp 2 μ ℝ f) =
        ∫ ζ in Ioo (-1 : ℝ) 1, value u ζ * f ζ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 μ ℝ f] with ζ hζ
      rw [RCLike.inner_apply, hζ, conj_trivial, mul_comm]
    rw [hinner]
    set I : ℝ := ∫ ζ in Ioo (-1 : ℝ) 1, value u ζ * f ζ
    by_contra hI
    have hI_pos : 0 < |I| := abs_pos.mpr hI
    have hu_int : IntegrableOn (fun ζ ↦ |value u ζ|) (Ioo (-1 : ℝ) 1) volume :=
      ((Lp.memLp (value u)).integrable one_le_two).abs
    set M : ℝ := (∫ ζ in Ioo (-1 : ℝ) 1, |value u ζ|) + 1
    have hM_pos : 0 < M := by
      have : 0 ≤ ∫ ζ in Ioo (-1 : ℝ) 1, |value u ζ| := integral_nonneg fun _ ↦ abs_nonneg _
      linarith
    set ε : ℝ := |I| / (2 * M)
    have hε_pos : 0 < ε := by positivity
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f
      f.continuous.continuousOn ε hε_pos
    have hint_f : IntegrableOn (fun ζ ↦ value u ζ * f ζ) (Ioo (-1 : ℝ) 1) volume :=
      (L2.integrable_inner (value u) (BoundedContinuousFunction.toLp 2 μ ℝ f)).congr (by
        filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 μ ℝ f] with ζ hζ
        rw [RCLike.inner_apply, hζ, conj_trivial, mul_comm])
    have hint_p : IntegrableOn (fun ζ ↦ value u ζ * p.eval ζ) (Ioo (-1 : ℝ) 1) volume :=
      (integrableOn_legendreWeight_mul_poly u (Nat.zero_le k) p).congr_fun_ae (by
        have hd0 : (deriv ⟨0, Nat.lt_succ_of_le (Nat.zero_le k)⟩ u : ℝ → ℝ) = deriv 0 u :=
          coe_deriv_congr (Fin.ext rfl) u
        filter_upwards [value_ae_eq_deriv_zero u] with ζ hζ
        rw [pow_zero, one_mul, hd0, ← hζ, mul_comm])
    have hI_eq : I = ∫ ζ in Ioo (-1 : ℝ) 1, value u ζ * (f ζ - p.eval ζ) := by
      calc I = (∫ ζ in Ioo (-1 : ℝ) 1, value u ζ * f ζ) -
            (∫ ζ in Ioo (-1 : ℝ) 1, value u ζ * p.eval ζ) := by rw [hpoly p, sub_zero]
        _ = ∫ ζ in Ioo (-1 : ℝ) 1, (value u ζ * f ζ - value u ζ * p.eval ζ) :=
            (integral_sub hint_f hint_p).symm
        _ = ∫ ζ in Ioo (-1 : ℝ) 1, value u ζ * (f ζ - p.eval ζ) :=
            integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    have hI_le : |I| ≤ ε * ∫ ζ in Ioo (-1 : ℝ) 1, |value u ζ| := by
      rw [hI_eq, ← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono_of_nonneg
          (Eventually.of_forall fun ζ ↦ norm_nonneg (value u ζ * (f ζ - p.eval ζ)))
          (hu_int.const_mul ε) ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ζ hζ
      rw [Real.norm_eq_abs, abs_mul, mul_comm ε]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_sub_comm]; exact (hp ζ (Ioo_subset_Icc_self hζ)).le
    have hlt : |I| ≤ |I| / 2 := hI_le.trans (by
      calc ε * ∫ ζ in Ioo (-1 : ℝ) 1, |value u ζ| ≤ ε * M :=
            mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
        _ = |I| / 2 := by dsimp [ε]; field_simp [hM_pos.ne'])
    linarith
  have hdense : Dense (Lp.boundedContinuousFunction ℝ 2 μ : Set (Lp ℝ 2 μ)) :=
    Lp.boundedContinuousFunction_dense ℝ μ (by norm_num)
  have hclosed : IsClosed {g : Lp ℝ 2 μ | inner ℝ (value u) g = 0} :=
    isClosed_eq (innerSL ℝ (value u)).continuous continuous_const
  have hsub_dense : (Lp.boundedContinuousFunction ℝ 2 μ : Set (Lp ℝ 2 μ)) ⊆
      {g : Lp ℝ 2 μ | inner ℝ (value u) g = 0} := by
    intro g hg
    rw [SetLike.mem_coe, ← BoundedContinuousFunction.range_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] at hg
    obtain ⟨f, rfl⟩ := hg
    exact hbcf f
  have hself : inner ℝ (value u) (value u) = 0 :=
    (hdense.closure_eq ▸ closure_minimal hsub_dense hclosed) (Set.mem_univ (value u))
  exact ext_value (by simpa [inner_self_eq_zero] using hself)

/-- The canonical Hilbert basis of `LegendreH k` formed by normalized Legendre polynomials. -/
def legendreHilbertBasis (k : ℕ) : HilbertBasis ℕ ℝ (LegendreH k) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_legendreBasisElem k)
    (orthogonal_span_legendreBasisElem_eq_bot k)

/-- The basis vectors of `legendreHilbertBasis k` coincide with `legendreBasisElem k`. -/
@[simp] theorem coe_legendreHilbertBasis (k : ℕ) :
    ⇑(legendreHilbertBasis k) = legendreBasisElem k :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- Pointwise evaluation of `LegendreSobolev.legendreHilbertBasis`. -/
theorem legendreHilbertBasis_apply (k n : ℕ) :
    legendreHilbertBasis k n = legendreBasisElem k n :=
  congrFun (coe_legendreHilbertBasis k) n

/-- The polynomial range `LinearMap.range (ofPoly k)` has dense closure `⊤` in `LegendreH k`. -/
theorem topologicalClosure_range_ofPoly (k : ℕ) :
    (LinearMap.range (ofPoly k)).topologicalClosure = ⊤ := by
  refine eq_top_iff.mpr ((legendreHilbertBasis k).dense_span.ge.trans ?_)
  refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨n, rfl⟩
  rw [legendreHilbertBasis_apply, legendreBasisElem_def, legendreNormed_def, ← map_smul]
  exact LinearMap.mem_range_self _ _

/-- Polynomials embedded via `ofPoly k` have dense range in `LegendreH k`. -/
theorem dense_range_ofPoly (k : ℕ) : DenseRange (ofPoly k) := by
  rw [DenseRange, ← LinearMap.coe_range, Submodule.dense_iff_topologicalClosure_eq_top]
  exact topologicalClosure_range_ofPoly k

end HilbertBasisAndDensity

/-! ### Spectral Parseval formula and spectral characterization -/

section SpectralCharacterization

/-- Inner product with `legendreHilbertBasis k n` equals `√(w_{k,n}) * legendreCoeff u n`. -/
theorem inner_legendreHilbertBasis_eq (k n : ℕ) (u : LegendreH k) :
    inner ℝ (legendreHilbertBasis k n) u =
      Real.sqrt (legendreSobolevWeight k n) * legendreCoeff u n := by
  rw [legendreHilbertBasis_apply, legendreBasisElem_def, inner_smul_left, RCLike.conj_to_real,
    inner_legendreNormed_left]
  have hw : 0 ≤ legendreSobolevWeight k n := legendreSobolevWeight_nonneg k n
  have hsqrt_pos : 0 < Real.sqrt (legendreSobolevWeight k n) :=
    Real.sqrt_pos.mpr (zero_lt_one.trans_le (one_le_legendreSobolevWeight k n))
  calc (Real.sqrt (legendreSobolevWeight k n))⁻¹ * (legendreSobolevWeight k n * legendreCoeff u n)
      = ((Real.sqrt (legendreSobolevWeight k n))⁻¹ *
          (Real.sqrt (legendreSobolevWeight k n) * Real.sqrt (legendreSobolevWeight k n))) *
          legendreCoeff u n := by rw [Real.mul_self_sqrt hw]; ring
    _ = Real.sqrt (legendreSobolevWeight k n) * legendreCoeff u n := by field_simp [hsqrt_pos.ne']

/-- Coordinate representation of `u : LegendreH k` in `legendreHilbertBasis k`. -/
theorem repr_legendreHilbertBasis_apply (k n : ℕ) (u : LegendreH k) :
    (legendreHilbertBasis k).repr u n =
      Real.sqrt (legendreSobolevWeight k n) * legendreCoeff u n := by
  rw [HilbertBasis.repr_apply_apply, inner_legendreHilbertBasis_eq]

private lemma inner_basis_mul_inner_basis (k n : ℕ) (u v : LegendreH k) :
    inner ℝ u (legendreHilbertBasis k n) * inner ℝ (legendreHilbertBasis k n) v =
      legendreSobolevWeight k n * (legendreCoeff u n * legendreCoeff v n) := by
  have h1 : inner ℝ u (legendreHilbertBasis k n) =
      Real.sqrt (legendreSobolevWeight k n) * legendreCoeff u n := by
    rw [real_inner_comm]; exact inner_legendreHilbertBasis_eq k n u
  rw [h1, inner_legendreHilbertBasis_eq k n v]
  calc Real.sqrt (legendreSobolevWeight k n) * legendreCoeff u n *
        (Real.sqrt (legendreSobolevWeight k n) * legendreCoeff v n)
      = (Real.sqrt (legendreSobolevWeight k n) * Real.sqrt (legendreSobolevWeight k n)) *
          (legendreCoeff u n * legendreCoeff v n) := by ring
    _ = legendreSobolevWeight k n * (legendreCoeff u n * legendreCoeff v n) := by
          rw [Real.mul_self_sqrt (legendreSobolevWeight_nonneg k n)]

/-- Summability of `legendreSobolevWeight k n * (legendreCoeff u n) ^ 2` for `u : LegendreH k`. -/
theorem summable_legendreSobolevWeight_mul_sq (k : ℕ) (u : LegendreH k) :
    Summable (fun n : ℕ ↦ legendreSobolevWeight k n * (legendreCoeff u n) ^ 2) :=
  ((legendreHilbertBasis k).summable_inner_mul_inner u u).congr fun n ↦ by
    rw [inner_basis_mul_inner_basis, sq]

/-- Exact spectral Parseval identity in `LegendreH k`. -/
theorem norm_sq_eq_tsum_legendreSobolevWeight (k : ℕ) (u : LegendreH k) :
    ‖u‖ ^ 2 = ∑' n : ℕ, legendreSobolevWeight k n * (legendreCoeff u n) ^ 2 := by
  have hp := (legendreHilbertBasis k).tsum_inner_mul_inner u u
  rw [real_inner_self_eq_norm_sq] at hp
  rw [← hp]
  exact tsum_congr fun n ↦ by rw [inner_basis_mul_inner_basis, sq]

/-- Exact spectral inner product formula in `LegendreH k`. -/
theorem inner_eq_tsum_legendreSobolevWeight (k : ℕ) (u v : LegendreH k) :
    inner ℝ u v =
      ∑' n : ℕ, legendreSobolevWeight k n * (legendreCoeff u n * legendreCoeff v n) := by
  rw [← (legendreHilbertBasis k).tsum_inner_mul_inner u v]
  exact tsum_congr fun n ↦ inner_basis_mul_inner_basis k n u v

/-- Summability of `((n * (n + 1) + λ) ^ k * (legendreCoeff u n) ^ 2)` for `u : LegendreH k`. -/
theorem summable_pow_mul_legendreCoeff_sq (k : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (u : LegendreH k) :
    Summable (fun n : ℕ ↦ ((n : ℝ) * (n + 1) + lam) ^ k * (legendreCoeff u n) ^ 2) := by
  obtain ⟨c, _, hc⟩ := pow_le_mul_legendreSobolevWeight k hlam
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_legendreSobolevWeight_mul_sq k u).mul_left c)
  calc ((n : ℝ) * (n + 1) + lam) ^ k * (legendreCoeff u n) ^ 2
      ≤ (c * legendreSobolevWeight k n) * (legendreCoeff u n) ^ 2 :=
        mul_le_mul_of_nonneg_right (hc n) (sq_nonneg _)
    _ = c * (legendreSobolevWeight k n * (legendreCoeff u n) ^ 2) := by ring

/-- Two-sided uniform equivalence between `‖u‖ ^ 2` and the spectral weight sum
`∑' n, (n * (n + 1) + λ) ^ k * (legendreCoeff u n) ^ 2` for any `λ > 0`. -/
theorem exists_norm_sq_equiv_tsum_pow (k : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ u : LegendreH k,
      c * (∑' n : ℕ, ((n : ℝ) * (n + 1) + lam) ^ k * (legendreCoeff u n) ^ 2) ≤ ‖u‖ ^ 2 ∧
      ‖u‖ ^ 2 ≤ C * (∑' n : ℕ, ((n : ℝ) * (n + 1) + lam) ^ k * (legendreCoeff u n) ^ 2) := by
  obtain ⟨C₁, hC₁, hle1⟩ := legendreSobolevWeight_le_mul_pow k hlam
  obtain ⟨C₂, hC₂, hle2⟩ := pow_le_mul_legendreSobolevWeight k hlam
  refine ⟨min C₂⁻¹ C₁, max C₂⁻¹ C₁, lt_min (inv_pos.mpr hC₂) hC₁, min_le_max, fun u ↦ ⟨?_, ?_⟩⟩
  · have hs0 := summable_pow_mul_legendreCoeff_sq k hlam u
    rw [norm_sq_eq_tsum_legendreSobolevWeight, ← hs0.tsum_mul_left]
    refine (hs0.mul_left _).tsum_le_tsum (fun n ↦ ?_) (summable_legendreSobolevWeight_mul_sq k u)
    have hc_le : min C₂⁻¹ C₁ * ((n : ℝ) * (n + 1) + lam) ^ k ≤ legendreSobolevWeight k n := by
      calc min C₂⁻¹ C₁ * ((n : ℝ) * (n + 1) + lam) ^ k
          ≤ C₂⁻¹ * ((n : ℝ) * (n + 1) + lam) ^ k :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ ≤ C₂⁻¹ * (C₂ * legendreSobolevWeight k n) :=
            mul_le_mul_of_nonneg_left (hle2 n) (inv_pos.mpr hC₂).le
        _ = legendreSobolevWeight k n := by field_simp [hC₂.ne']
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc_le (sq_nonneg _)
  · have hs0 := summable_pow_mul_legendreCoeff_sq k hlam u
    rw [norm_sq_eq_tsum_legendreSobolevWeight, ← hs0.tsum_mul_left]
    refine (summable_legendreSobolevWeight_mul_sq k u).tsum_le_tsum (fun n ↦ ?_) (hs0.mul_left _)
    have hC_ge : legendreSobolevWeight k n ≤ max C₂⁻¹ C₁ * ((n : ℝ) * (n + 1) + lam) ^ k :=
      (hle1 n).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hC_ge (sq_nonneg _)

/-- Spectral characterization of `LegendreH k`: every `f ∈ L²((-1, 1))` whose Legendre Fourier
coefficients decay with summable `(n * (n + 1) + λ) ^ k` moment arises as `value u` for some
`u : LegendreH k`. -/
theorem exists_legendreH_of_summable (k : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1)))
    (hf : Summable (fun n : ℕ ↦ ((n : ℝ) * (n + 1) + lam) ^ k *
      (inner ℝ f (value (legendreNormed 0 n))) ^ 2)) :
    ∃ u : LegendreH k, value u = f := by
  obtain ⟨C, _, hC⟩ := legendreSobolevWeight_le_mul_pow k hlam
  have hsum_w : Summable (fun n : ℕ ↦ legendreSobolevWeight k n *
      (inner ℝ f (value (legendreNormed 0 n))) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (legendreSobolevWeight_nonneg _ _) (sq_nonneg _))
      (fun n ↦ mul_le_mul_of_nonneg_right (hC n) (sq_nonneg _))
      (by simpa only [mul_assoc] using hf.mul_left C)
  let a : ℕ → ℝ := fun n ↦
    Real.sqrt (legendreSobolevWeight k n) * inner ℝ f (value (legendreNormed 0 n))
  have ha_mem : Memℓp a 2 := by
    rw [memℓp_gen_iff (by norm_num), ENNReal.toReal_ofNat]
    refine hsum_w.congr fun n ↦ ?_
    calc legendreSobolevWeight k n * (inner ℝ f (value (legendreNormed 0 n))) ^ 2
        = (Real.sqrt (legendreSobolevWeight k n) * Real.sqrt (legendreSobolevWeight k n)) *
            (inner ℝ f (value (legendreNormed 0 n))) ^ 2 := by
          rw [Real.mul_self_sqrt (legendreSobolevWeight_nonneg k n)]
      _ = ‖a n‖ ^ (2 : ℝ) := by rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]; dsimp [a]; ring
  let u : LegendreH k := (legendreHilbertBasis k).repr.symm ⟨a, ha_mem⟩
  refine ⟨u, ?_⟩
  have hcoeff_u : ∀ n : ℕ,
      legendreCoeff u n = inner ℝ f (value (legendreNormed 0 n)) := fun n ↦ by
    have h1 := repr_legendreHilbertBasis_apply k n u
    have h2 : (legendreHilbertBasis k).repr u n = a n := by
      dsimp [u]; rw [(legendreHilbertBasis k).repr.apply_symm_apply]
    rw [h1] at h2
    have hsqrt_pos : 0 < Real.sqrt (legendreSobolevWeight k n) :=
      Real.sqrt_pos.mpr (zero_lt_one.trans_le (one_le_legendreSobolevWeight k n))
    exact mul_left_cancel₀ hsqrt_pos.ne' h2
  let d : LegendreH 0 := toZeroEquiv.symm (value u - f)
  have hd_orth : d ∈ (Submodule.span ℝ (Set.range (legendreBasisElem 0)))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro x hx
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨n, rfl⟩ := h
      have h0 : legendreBasisElem 0 n = legendreNormed 0 n := by
        rw [legendreBasisElem_def, legendreSobolevWeight_def]; simp
      have hcomm : inner ℝ (value (legendreNormed 0 n)) f =
          inner ℝ f (value (legendreNormed 0 n)) := real_inner_comm _ _
      rw [h0, ← toZeroEquiv.inner_map_map, toZeroEquiv_apply, toZeroEquiv_apply,
        value_toZeroEquiv_symm, inner_sub_right, ← legendreCoeff_eq_inner, hcomm, hcoeff_u n,
        sub_self]
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [inner_add_left, ih1, ih2, add_zero]
    | smul _ _ _ ih => rw [inner_smul_left, ih, mul_zero]
  rw [orthogonal_span_legendreBasisElem_eq_bot 0, Submodule.mem_bot] at hd_orth
  have hd0 : value d = 0 := by rw [hd_orth, value_zero]
  dsimp [d] at hd0
  rwa [value_toZeroEquiv_symm, sub_eq_zero] at hd0

end SpectralCharacterization

/-! ### Legendre differential operator `legendreOp` and spectral isomorphisms -/

section LegendreDifferentialOperator

private lemma memℓp_mul {C : ℝ} (hC : 0 ≤ C) (m : ℕ → ℝ) (hm : ∀ n : ℕ, |m n| ≤ C)
    (ξ : ℓ²(ℕ, ℝ)) : Memℓp (fun n ↦ m n * ξ n) 2 := by
  refine ((lp.memℓp ξ).const_smul C).mono' fun n ↦ ?_
  change ‖m n * ξ n‖ ≤ ‖C * ξ n‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (hm n) (abs_nonneg _)

private def diagFun {C : ℝ} (hC : 0 ≤ C) (m : ℕ → ℝ) (hm : ∀ n : ℕ, |m n| ≤ C)
    (ξ : ℓ²(ℕ, ℝ)) : ℓ²(ℕ, ℝ) :=
  ⟨fun n ↦ m n * ξ n, memℓp_mul hC m hm ξ⟩

private lemma diagFun_apply {C : ℝ} (hC : 0 ≤ C) (m : ℕ → ℝ) (hm : ∀ n : ℕ, |m n| ≤ C)
    (ξ : ℓ²(ℕ, ℝ)) (n : ℕ) : diagFun hC m hm ξ n = m n * ξ n := rfl

private def diagLp {C : ℝ} (hC : 0 ≤ C) (m : ℕ → ℝ) (hm : ∀ n : ℕ, |m n| ≤ C) :
    ℓ²(ℕ, ℝ) →L[ℝ] ℓ²(ℕ, ℝ) :=
  LinearMap.mkContinuous
    { toFun := diagFun hC m hm
      map_add' ξ₁ ξ₂ := lp.ext (funext fun n ↦ by simp [diagFun_apply, mul_add])
      map_smul' c ξ := lp.ext (funext fun n ↦ by simp [diagFun_apply, mul_left_comm]) }
    C fun ξ ↦ by
      have hnorm : ‖diagFun hC m hm ξ‖ ≤ ‖C • ξ‖ := by
        refine lp.norm_mono two_ne_zero fun n ↦ ?_
        rw [diagFun_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hC]
        exact mul_le_mul_of_nonneg_right (hm n) (abs_nonneg _)
      exact hnorm.trans (by rw [norm_smul, Real.norm_of_nonneg hC])

private def diagHilbert (k₁ k₂ : ℕ) {C : ℝ} (hC : 0 ≤ C) (m : ℕ → ℝ) (hm : ∀ n : ℕ, |m n| ≤ C) :
    LegendreH k₁ →L[ℝ] LegendreH k₂ :=
  (legendreHilbertBasis k₂).repr.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((diagLp hC m hm).comp (legendreHilbertBasis k₁).repr.toLinearIsometry.toContinuousLinearMap)

private lemma diagHilbert_repr_apply (k₁ k₂ : ℕ) {C : ℝ} (hC : 0 ≤ C) (m : ℕ → ℝ)
    (hm : ∀ n : ℕ, |m n| ≤ C) (u : LegendreH k₁) (n : ℕ) :
    (legendreHilbertBasis k₂).repr (diagHilbert k₁ k₂ hC m hm u) n =
      m n * (legendreHilbertBasis k₁).repr u n := by
  rw [diagHilbert, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change (legendreHilbertBasis k₂).repr ((legendreHilbertBasis k₂).repr.symm
    (diagLp hC m hm ((legendreHilbertBasis k₁).repr u))) n = _
  rw [(legendreHilbertBasis k₂).repr.apply_symm_apply, diagLp, LinearMap.mkContinuous_apply]
  exact diagFun_apply hC m hm ((legendreHilbertBasis k₁).repr u) n

private lemma diagHilbert_basis (k₁ k₂ : ℕ) {C : ℝ} (hC : 0 ≤ C) (m : ℕ → ℝ)
    (hm : ∀ n : ℕ, |m n| ≤ C) (n : ℕ) :
    diagHilbert k₁ k₂ hC m hm (legendreHilbertBasis k₁ n) = m n • legendreHilbertBasis k₂ n := by
  apply (legendreHilbertBasis k₂).repr.injective
  refine lp.ext (funext fun j ↦ ?_)
  rw [diagHilbert_repr_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    HilbertBasis.repr_self, HilbertBasis.repr_self, lp.single_apply, Pi.single_apply]
  split_ifs with h <;> simp [h]

private lemma legendreCoeff_diagHilbert (k₁ k₂ : ℕ) {C : ℝ} (hC : 0 ≤ C) (r : ℕ → ℝ)
    (hm : ∀ n : ℕ,
      |r n * Real.sqrt (legendreSobolevWeight k₂ n / legendreSobolevWeight k₁ n)| ≤ C)
    (u : LegendreH k₁) (n : ℕ) :
    legendreCoeff (diagHilbert k₁ k₂ hC
      (fun m ↦ r m * Real.sqrt (legendreSobolevWeight k₂ m / legendreSobolevWeight k₁ m))
      hm u) n = r n * legendreCoeff u n := by
  have hw2 : 0 < legendreSobolevWeight k₂ n :=
    zero_lt_one.trans_le (one_le_legendreSobolevWeight k₂ n)
  have hw1 : 0 < legendreSobolevWeight k₁ n :=
    zero_lt_one.trans_le (one_le_legendreSobolevWeight k₁ n)
  have hsqrt_eq : Real.sqrt (legendreSobolevWeight k₂ n / legendreSobolevWeight k₁ n) *
      Real.sqrt (legendreSobolevWeight k₁ n) = Real.sqrt (legendreSobolevWeight k₂ n) := by
    rw [Real.sqrt_div hw2.le, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hw1).ne']
  have hrep := diagHilbert_repr_apply k₁ k₂ hC _ hm u n
  rw [repr_legendreHilbertBasis_apply, repr_legendreHilbertBasis_apply] at hrep
  refine mul_left_cancel₀ (Real.sqrt_pos.mpr hw2).ne' ?_
  rw [hrep]; linear_combination r n * legendreCoeff u n * hsqrt_eq

private lemma legendreOp_multiplier_bound (k : ℕ) :
    ∃ C ≥ 0, ∀ n : ℕ,
      |((n : ℝ) * (n + 1)) *
        Real.sqrt (legendreSobolevWeight k n / legendreSobolevWeight (k + 2) n)| ≤ C := by
  obtain ⟨C₁, hC₁, h1⟩ := legendreSobolevWeight_le_mul_pow k zero_lt_one
  obtain ⟨C₂, hC₂, h2⟩ := pow_le_mul_legendreSobolevWeight (k + 2) zero_lt_one
  refine ⟨Real.sqrt (C₁ * C₂), Real.sqrt_nonneg _, fun n ↦ ?_⟩
  have hw2 : 0 < legendreSobolevWeight (k + 2) n :=
    zero_lt_one.trans_le (one_le_legendreSobolevWeight (k + 2) n)
  have hw0 : 0 ≤ legendreSobolevWeight k n := legendreSobolevWeight_nonneg k n
  have hM : ((n : ℝ) * (n + 1)) ^ 2 * legendreSobolevWeight k n ≤
      (C₁ * C₂) * legendreSobolevWeight (k + 2) n := by
    calc ((n : ℝ) * (n + 1)) ^ 2 * legendreSobolevWeight k n
        ≤ ((n : ℝ) * (n + 1) + 1) ^ 2 * (C₁ * ((n : ℝ) * (n + 1) + 1) ^ k) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2) (h1 n) hw0 (by positivity)
      _ = C₁ * ((n : ℝ) * (n + 1) + 1) ^ (k + 2) := by rw [pow_add]; ring
      _ ≤ C₁ * (C₂ * legendreSobolevWeight (k + 2) n) := mul_le_mul_of_nonneg_left (h2 n) hC₁.le
      _ = (C₁ * C₂) * legendreSobolevWeight (k + 2) n := by ring
  have hsq : (((n : ℝ) * (n + 1)) *
      Real.sqrt (legendreSobolevWeight k n / legendreSobolevWeight (k + 2) n)) ^ 2 ≤ C₁ * C₂ := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hw0 hw2.le), mul_div_assoc', div_le_iff₀ hw2]
    exact hM
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq

/-- The Legendre Sturm–Liouville differential operator
$Lu(\zeta) = -(1 - \zeta^2) u''(\zeta) + 2\zeta u'(\zeta)$ as a bounded linear map
`LegendreH (k + 2) →L[ℝ] LegendreH k`. -/
def legendreOp (k : ℕ) : LegendreH (k + 2) →L[ℝ] LegendreH k :=
  diagHilbert (k + 2) k (legendreOp_multiplier_bound k).choose_spec.1
    (fun n ↦ ((n : ℝ) * (n + 1)) *
      Real.sqrt (legendreSobolevWeight k n / legendreSobolevWeight (k + 2) n))
    (legendreOp_multiplier_bound k).choose_spec.2

/-- Action of `legendreOp k` on normalized Legendre polynomials. -/
theorem legendreOp_legendreNormed (k n : ℕ) :
    legendreOp k (legendreNormed (k + 2) n) = ((n : ℝ) * (n + 1)) • legendreNormed k n := by
  have hbas : ∀ j : ℕ, legendreNormed j n =
      Real.sqrt (legendreSobolevWeight j n) • legendreHilbertBasis j n := fun j ↦ by
    have hw : (0 : ℝ) < Real.sqrt (legendreSobolevWeight j n) :=
      Real.sqrt_pos.mpr (zero_lt_one.trans_le (one_le_legendreSobolevWeight j n))
    rw [legendreHilbertBasis_apply, legendreBasisElem_def, smul_smul, mul_inv_cancel₀ hw.ne',
      one_smul]
  rw [hbas (k + 2), map_smul, legendreOp, diagHilbert_basis, smul_smul, hbas k, smul_smul]
  have hw2_pos : 0 < legendreSobolevWeight (k + 2) n :=
    zero_lt_one.trans_le (one_le_legendreSobolevWeight (k + 2) n)
  have hsqrt_eq : Real.sqrt (legendreSobolevWeight (k + 2) n) *
      Real.sqrt (legendreSobolevWeight k n / legendreSobolevWeight (k + 2) n) =
      Real.sqrt (legendreSobolevWeight k n) := by
    rw [Real.sqrt_div (legendreSobolevWeight_nonneg k n),
      mul_div_cancel₀ _ (Real.sqrt_pos.mpr hw2_pos).ne']
  congr 1; linear_combination ((n : ℝ) * (n + 1)) * hsqrt_eq

/-- Spectral multiplier formula for Legendre coefficients under `legendreOp k`. -/
theorem legendreCoeff_legendreOp (k : ℕ) (u : LegendreH (k + 2)) (n : ℕ) :
    legendreCoeff (legendreOp k u) n = ((n : ℝ) * (n + 1)) * legendreCoeff u n :=
  legendreCoeff_diagHilbert (k + 2) k _ (fun m ↦ (m : ℝ) * (m + 1)) _ u n

/-- Polynomial action of `legendreOp k`:
`L (ofPoly (k + 2) p) = ofPoly k (-(1 - X^2) p'' + 2 X p')`. -/
theorem legendreOp_ofPoly (k : ℕ) (p : ℝ[X]) :
    legendreOp k (ofPoly (k + 2) p) =
      ofPoly k (-(1 - X ^ 2) * derivative^[2] p + C (2 : ℝ) * X * derivative p) := by
  have hp_deg : p.degree < ((p.natDegree + 1 : ℕ) : WithBot ℕ) := by
    by_cases hp0 : p = 0
    · simp [hp0]
    · rw [Polynomial.degree_eq_natDegree hp0]; exact Nat.cast_lt.mpr (Nat.lt_succ_self _)
  obtain ⟨c, hc⟩ := Polynomial.exists_eq_sum_legendre hp_deg
  let d : ℕ → ℝ := fun j ↦ c j * (Real.sqrt ((2 * (j : ℝ) + 1) / 2))⁻¹
  have hp_sum : p = ∑ j ∈ Finset.range (p.natDegree + 1), d j • legendreNormedPoly j := by
    conv_lhs => rw [hc]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpos : 0 < Real.sqrt ((2 * (j : ℝ) + 1) / 2) := Real.sqrt_pos.mpr (by positivity)
    rw [smul_eq_C_mul, legendreNormedPoly_def, ← mul_assoc, ← C_mul]
    congr 1; dsimp [d]; rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
  have hsingle : ∀ j : ℕ, legendreOp k (ofPoly (k + 2) (legendreNormedPoly j)) =
      ofPoly k (-(1 - X ^ 2) * derivative^[2] (legendreNormedPoly j) +
        C (2 : ℝ) * X * derivative (legendreNormedPoly j)) := fun j ↦ by
    rw [← legendreNormed_def, legendreOp_legendreNormed, legendreNormed_def, ← map_smul,
      smul_eq_C_mul]
    congr 1; linear_combination legendreNormedPoly_ode j
  have hd1 : derivative p =
      ∑ j ∈ Finset.range (p.natDegree + 1), d j • derivative (legendreNormedPoly j) := by
    conv_lhs => rw [hp_sum]; simp
  have hd2 : derivative^[2] p =
      ∑ j ∈ Finset.range (p.natDegree + 1), d j • derivative^[2] (legendreNormedPoly j) := by
    change derivative (derivative p) = _
    rw [hd1]; simp [Function.iterate_succ_apply']
  have hdiff_sum :
      -(1 - X ^ 2) * derivative^[2] p + C (2 : ℝ) * X * derivative p =
      ∑ j ∈ Finset.range (p.natDegree + 1),
        d j • (-(1 - X ^ 2) * derivative^[2] (legendreNormedPoly j) +
          C (2 : ℝ) * X * derivative (legendreNormedPoly j)) := by
    rw [hd1, hd2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [smul_eq_C_mul]; ring
  conv_lhs => rw [hp_sum]
  rw [map_sum, map_sum, hdiff_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_smul, hsingle]

/-- Uniqueness of continuous linear extensions from polynomials agreeing with `legendreOp k`. -/
theorem legendreOp_unique_of_ofPoly {k : ℕ} {T : LegendreH (k + 2) →L[ℝ] LegendreH k}
    (hT : ∀ p : ℝ[X], T (ofPoly (k + 2) p) = legendreOp k (ofPoly (k + 2) p)) :
    T = legendreOp k := by
  let K : Submodule ℝ (LegendreH (k + 2)) := LinearMap.ker (T - legendreOp k).toLinearMap
  have hker_closed : IsClosed (K : Set (LegendreH (k + 2))) :=
    isClosed_eq (T - legendreOp k).continuous continuous_const
  have hrange_le : LinearMap.range (ofPoly (k + 2)) ≤ K := by
    rintro _ ⟨p, rfl⟩
    simp [K, LinearMap.mem_ker, hT p]
  have htop : K = ⊤ :=
    eq_top_iff.mpr ((topologicalClosure_range_ofPoly (k + 2)).symm.le.trans
      (Submodule.topologicalClosure_minimal (LinearMap.range (ofPoly (k + 2)))
        hrange_le hker_closed))
  refine ContinuousLinearMap.ext fun u ↦ ?_
  have hu : u ∈ K := htop ▸ Submodule.mem_top
  rw [LinearMap.mem_ker] at hu
  change (T - legendreOp k) u = 0 at hu
  rw [FunLike.coe_sub, Pi.sub_apply, sub_eq_zero] at hu
  exact hu

private lemma min_one_sub_sq_le {a b ζ : ℝ} (hζ : ζ ∈ Ioo a b) :
    min (1 - a ^ 2) (1 - b ^ 2) ≤ 1 - ζ ^ 2 := by
  have hζ_sq : ζ ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
    rcases le_total 0 ζ with h0 | h0
    · exact (sq_le_sq' (by linarith [hζ.2]) hζ.2.le).trans (le_max_right _ _)
    · have hneg : ζ ^ 2 ≤ (-a) ^ 2 := sq_le_sq' (by linarith [hζ.1]) (by linarith [hζ.1, h0])
      rw [neg_sq] at hneg; exact hneg.trans (le_max_left _ _)
  rcases le_max_iff.mp hζ_sq with h | h <;>
    [exact (min_le_left _ _).trans (by linarith); exact (min_le_right _ _).trans (by linarith)]

private lemma memLp_restrict_Ioo_deriv {k : ℕ} {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ Ioo (-1 : ℝ) 1) (j : Fin (k + 1)) (u : LegendreH k) :
    MemLp (deriv j u : ℝ → ℝ) 2 (volume.restrict (Ioo a b)) := by
  have hIoo : Ioo a b ⊆ Ioo (-1 : ℝ) 1 := Ioo_subset_Icc_self.trans hsub
  have ha := hsub (left_mem_Icc.mpr hab.le); have hb := hsub (right_mem_Icc.mpr hab.le)
  let c : ℝ := min (1 - a ^ 2) (1 - b ^ 2)
  have hc_pos : 0 < c := lt_min (by nlinarith [ha.1, ha.2]) (by nlinarith [hb.1, hb.2])
  have hmeas : AEStronglyMeasurable (deriv j u : ℝ → ℝ) (volume.restrict (Ioo a b)) :=
    ((Lp.aestronglyMeasurable (deriv j u)).mono_ac
      (volume_restrict_absolutelyContinuous_legendreMeasure j.val)).mono_measure
      (Measure.restrict_mono hIoo le_rfl)
  rw [memLp_two_iff_integrable_sq hmeas]
  have hg2_int : IntegrableOn (fun ζ ↦ (1 - ζ ^ 2) ^ j.val * (deriv j u ζ) ^ 2)
      (Ioo (-1 : ℝ) 1) volume :=
    integrableOn_of_integrable_legendreMeasure (Lp.memLp (deriv j u)).integrable_sq
  refine ((hg2_int.mono_set hIoo).const_mul (c ^ j.val)⁻¹).mono' (hmeas.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with ζ hζ
  have hpow : c ^ j.val ≤ (1 - ζ ^ 2) ^ j.val :=
    pow_le_pow_left₀ hc_pos.le (min_one_sub_sq_le hζ) j.val
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_assoc]
  calc (deriv j u ζ) ^ 2
      = ((c ^ j.val)⁻¹ * c ^ j.val) * (deriv j u ζ) ^ 2 := by
        rw [inv_mul_cancel₀ (pow_pos hc_pos j.val).ne', one_mul]
    _ ≤ ((c ^ j.val)⁻¹ * (1 - ζ ^ 2) ^ j.val) * (deriv j u ζ) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (pow_pos hc_pos j.val).le))
          (sq_nonneg _)

private lemma integral_abs_deriv_Ioo_le {k : ℕ} {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ Ioo (-1 : ℝ) 1) (j : Fin (k + 1)) (u : LegendreH k) :
    ∫ ζ in Ioo a b, |deriv j u ζ| ≤
      Real.sqrt (b - a) * Real.sqrt (min (1 - a ^ 2) (1 - b ^ 2) ^ j.val)⁻¹ * ‖u‖ := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp [Real.volume_Ioo]⟩
  have hIoo_sub : Ioo a b ⊆ Ioo (-1 : ℝ) 1 := Ioo_subset_Icc_self.trans hsub
  have ha := hsub (left_mem_Icc.mpr hab.le); have hb := hsub (right_mem_Icc.mpr hab.le)
  let c : ℝ := min (1 - a ^ 2) (1 - b ^ 2)
  have hc_pos : 0 < c := lt_min (by nlinarith [ha.1, ha.2]) (by nlinarith [hb.1, hb.2])
  have hcs := setIntegral_abs_le_sqrt_mul_sq (memLp_restrict_Ioo_deriv hab hsub j u)
  rw [Real.volume_real_Ioo_of_le hab.le] at hcs
  have hg2_int : IntegrableOn (fun ζ ↦ (1 - ζ ^ 2) ^ j.val * (deriv j u ζ) ^ 2)
      (Ioo (-1 : ℝ) 1) volume :=
    integrableOn_of_integrable_legendreMeasure (Lp.memLp (deriv j u)).integrable_sq
  have hsq_le : ∫ ζ in Ioo a b, (deriv j u ζ) ^ 2 ≤ (c ^ j.val)⁻¹ * ‖u‖ ^ 2 := by
    have h1 : ∫ ζ in Ioo a b, (deriv j u ζ) ^ 2 ≤
        (c ^ j.val)⁻¹ * ∫ ζ in Ioo a b, (1 - ζ ^ 2) ^ j.val * (deriv j u ζ) ^ 2 := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
        ((hg2_int.mono_set hIoo_sub).const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ζ hζ
      have hpow := pow_le_pow_left₀ hc_pos.le (min_one_sub_sq_le hζ) j.val
      calc (deriv j u ζ) ^ 2
          = (c ^ j.val)⁻¹ * (c ^ j.val * (deriv j u ζ) ^ 2) := by
            field_simp [(pow_pos hc_pos j.val).ne']
        _ ≤ (c ^ j.val)⁻¹ * ((1 - ζ ^ 2) ^ j.val * (deriv j u ζ) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (sq_nonneg _))
              (inv_nonneg.mpr (pow_pos hc_pos j.val).le)
    have h2 : ∫ ζ in Ioo a b, (1 - ζ ^ 2) ^ j.val * (deriv j u ζ) ^ 2 ≤ ‖deriv j u‖ ^ 2 := by
      have hcongr : ∫ ζ in Ioo (-1 : ℝ) 1, (1 - ζ ^ 2) ^ j.val * ‖deriv j u ζ‖ ^ 2 =
          ∫ ζ in Ioo (-1 : ℝ) 1, (1 - ζ ^ 2) ^ j.val * (deriv j u ζ) ^ 2 :=
        integral_congr_ae (Eventually.of_forall fun _ ↦ by
          dsimp only; rw [Real.norm_eq_abs, sq_abs])
      rw [← Lp.integral_norm_sq_eq_norm_sq (deriv j u), integral_legendreMeasure_real, hcongr]
      exact setIntegral_mono_set hg2_int ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Eventually.of_forall fun ζ hζ ↦
          mul_nonneg (pow_nonneg (by nlinarith [hζ.1, hζ.2]) _) (sq_nonneg _)))
        hIoo_sub.eventuallySubset
    calc ∫ ζ in Ioo a b, (deriv j u ζ) ^ 2
        ≤ (c ^ j.val)⁻¹ * ‖deriv j u‖ ^ 2 :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (pow_pos hc_pos _).le))
      _ ≤ (c ^ j.val)⁻¹ * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_deriv_le j u) 2)
            (inv_nonneg.mpr (pow_pos hc_pos _).le)
  calc ∫ ζ in Ioo a b, |deriv j u ζ|
      ≤ Real.sqrt (b - a) * Real.sqrt ((c ^ j.val)⁻¹ * ‖u‖ ^ 2) :=
        hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq_le) (Real.sqrt_nonneg _))
    _ = Real.sqrt (b - a) * Real.sqrt (c ^ j.val)⁻¹ * ‖u‖ := by
        rw [Real.sqrt_mul (inv_nonneg.mpr (pow_pos hc_pos _).le), Real.sqrt_sq (norm_nonneg u)]
        ring

private lemma value_legendreOp_ofPoly_ae (k : ℕ) (p : ℝ[X]) :
    ⇑(value (legendreOp k (ofPoly (k + 2) p))) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      fun ζ ↦ -(1 - ζ ^ 2) * deriv 2 (ofPoly (k + 2) p) ζ +
        2 * ζ * deriv 1 (ofPoly (k + 2) p) ζ := by
  have hL := (legendreOp_ofPoly k p) ▸
    (value_ofPoly_ae k (-(1 - X ^ 2) * derivative^[2] p + C (2 : ℝ) * X * derivative p))
  have hd1 := deriv_ofPoly_ae (k + 2) p ⟨1, by omega⟩
  have hd2 := deriv_ofPoly_ae (k + 2) p ⟨2, by omega⟩
  have hd1' : (deriv ⟨1, by omega⟩ (ofPoly (k + 2) p) : ℝ → ℝ) =
      deriv 1 (ofPoly (k + 2) p) := coe_deriv_congr (Fin.ext (by simp)) _
  have hd2' : (deriv ⟨2, by omega⟩ (ofPoly (k + 2) p) : ℝ → ℝ) =
      deriv 2 (ofPoly (k + 2) p) :=
    coe_deriv_congr (Fin.ext (Nat.mod_eq_of_lt (by omega)).symm) _
  filter_upwards [hL, hd1, hd2] with ζ hζ h1 h2
  rw [hd1'] at h1; rw [hd2'] at h2
  rw [hζ, h1, h2]; simp [Function.iterate_succ_apply']

private lemma integrableOn_legendreOp_parts {k : ℕ} {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ Ioo (-1 : ℝ) 1) (w : LegendreH (k + 2)) :
    IntegrableOn (value (legendreOp k w) : ℝ → ℝ) (Ioo a b) volume ∧
    IntegrableOn (fun ζ ↦ -(1 - ζ ^ 2) * deriv 2 w ζ) (Ioo a b) volume ∧
    IntegrableOn (fun ζ ↦ 2 * ζ * deriv 1 w ζ) (Ioo a b) volume := by
  have hIoo_sub : Ioo a b ⊆ Ioo (-1 : ℝ) 1 := Ioo_subset_Icc_self.trans hsub
  have h1 : IntegrableOn (value (legendreOp k w) : ℝ → ℝ) (Ioo a b) volume :=
    ((Lp.memLp (value (legendreOp k w))).integrable one_le_two).mono_measure
      (Measure.restrict_mono hIoo_sub le_rfl)
  have hm2 := (memLp_restrict_Ioo_deriv hab hsub 2 w).integrable one_le_two
  have hm1 := (memLp_restrict_Ioo_deriv hab hsub 1 w).integrable one_le_two
  have h2 : IntegrableOn (fun ζ ↦ -(1 - ζ ^ 2) * deriv 2 w ζ) (Ioo a b) volume := by
    have hcm : AEStronglyMeasurable (fun ζ : ℝ ↦ -(1 - ζ ^ 2)) (volume.restrict (Ioo a b)) :=
      (by fun_prop : Continuous fun ζ : ℝ ↦ -(1 - ζ ^ 2)).aestronglyMeasurable
    refine hm2.norm.mono' (hcm.mul hm2.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ζ hζ
    have hI := hIoo_sub hζ
    rw [Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_nonneg (by nlinarith [hI.1, hI.2] : 0 ≤ 1 - ζ ^ 2)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by nlinarith [hI.1, hI.2])
  have h3 : IntegrableOn (fun ζ ↦ 2 * ζ * deriv 1 w ζ) (Ioo a b) volume := by
    refine (hm1.norm.const_mul 2).mono'
      ((by fun_prop : Continuous fun ζ : ℝ ↦ 2 * ζ).aestronglyMeasurable.mul
        hm1.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ζ hζ
    have hI := hIoo_sub hζ
    rw [Real.norm_eq_abs, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hI.1.le, hI.2.le⟩) zero_le_two).trans_eq
        (mul_one _)) (abs_nonneg _)
  exact ⟨h1, h2, h3⟩

private lemma value_legendreOp_ae_Ioo {k : ℕ} {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ Ioo (-1 : ℝ) 1) (u : LegendreH (k + 2)) :
    ⇑(value (legendreOp k u)) =ᵐ[volume.restrict (Ioo a b)]
      fun ζ ↦ -(1 - ζ ^ 2) * deriv 2 u ζ + 2 * ζ * deriv 1 u ζ := by
  have hIoo_sub : Ioo a b ⊆ Ioo (-1 : ℝ) 1 := Ioo_subset_Icc_self.trans hsub
  have hfin_ab : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp [Real.volume_Ioo]⟩
  let c : ℝ := min (1 - a ^ 2) (1 - b ^ 2)
  let K : ℝ := Real.sqrt (b - a) * (‖legendreOp k‖ +
    Real.sqrt (c ^ (2 : Fin (k + 3)).val)⁻¹ + 2 * Real.sqrt (c ^ (1 : Fin (k + 3)).val)⁻¹) + 1
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let D : LegendreH (k + 2) → ℝ → ℝ := fun w ζ ↦
    value (legendreOp k w) ζ - (-(1 - ζ ^ 2) * deriv 2 w ζ + 2 * ζ * deriv 1 w ζ)
  have hint_D : ∀ w : LegendreH (k + 2), IntegrableOn (D w) (Ioo a b) volume := fun w ↦
    let hp := integrableOn_legendreOp_parts hab hsub w
    hp.1.sub (hp.2.1.add hp.2.2)
  have hD_bd : ∀ w : LegendreH (k + 2), ∫ ζ in Ioo a b, |D w ζ| ≤ K * ‖w‖ := fun w ↦ by
    have hp := integrableOn_legendreOp_parts hab hsub w
    have hI1 : ∫ ζ in Ioo a b, |value (legendreOp k w) ζ| ≤
        Real.sqrt (b - a) * ‖legendreOp k‖ * ‖w‖ := by
      have hcs := setIntegral_abs_le_sqrt_mul_sq
        ((Lp.memLp (value (legendreOp k w))).mono_measure
          (Measure.restrict_mono hIoo_sub le_rfl))
      rw [Real.volume_real_Ioo_of_le hab.le] at hcs
      have hsq : ∫ ζ in Ioo a b, (value (legendreOp k w) ζ) ^ 2 ≤
          (‖legendreOp k‖ * ‖w‖) ^ 2 := by
        have hcongr : ∫ ζ in Ioo (-1 : ℝ) 1, ‖value (legendreOp k w) ζ‖ ^ 2 =
            ∫ ζ in Ioo (-1 : ℝ) 1, (value (legendreOp k w) ζ) ^ 2 :=
          integral_congr_ae (Eventually.of_forall fun _ ↦ by
            dsimp only; rw [Real.norm_eq_abs, sq_abs])
        have h1 : ∫ ζ in Ioo a b, (value (legendreOp k w) ζ) ^ 2 ≤
            ‖value (legendreOp k w)‖ ^ 2 := by
          rw [← Lp.integral_norm_sq_eq_norm_sq, hcongr]
          exact setIntegral_mono_set
            ((Lp.memLp (value (legendreOp k w))).integrable_sq)
            (Eventually.of_forall fun _ ↦ sq_nonneg _) hIoo_sub.eventuallySubset
        have hn : ‖value (legendreOp k w)‖ ≤ ‖legendreOp k‖ * ‖w‖ :=
          (norm_value_le _).trans ((legendreOp k).le_opNorm w)
        exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) hn 2)
      calc ∫ ζ in Ioo a b, |value (legendreOp k w) ζ|
          ≤ Real.sqrt (b - a) * Real.sqrt ((‖legendreOp k‖ * ‖w‖) ^ 2) :=
            hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq) (Real.sqrt_nonneg _))
        _ = Real.sqrt (b - a) * ‖legendreOp k‖ * ‖w‖ := by
            rw [Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]; ring
    have hI2 : ∫ ζ in Ioo a b, |-(1 - ζ ^ 2) * deriv 2 w ζ| ≤
        Real.sqrt (b - a) * Real.sqrt (c ^ (2 : Fin (k + 3)).val)⁻¹ * ‖w‖ := by
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (memLp_restrict_Ioo_deriv hab hsub 2 w |>.integrable one_le_two).abs ?_).trans
        (integral_abs_deriv_Ioo_le hab hsub 2 w)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ζ hζ
      have hI := hIoo_sub hζ
      rw [abs_mul, abs_neg, abs_of_nonneg (by nlinarith [hI.1, hI.2] : 0 ≤ 1 - ζ ^ 2)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by nlinarith [hI.1, hI.2])
    have hI3 : ∫ ζ in Ioo a b, |2 * ζ * deriv 1 w ζ| ≤
        2 * (Real.sqrt (b - a) * Real.sqrt (c ^ (1 : Fin (k + 3)).val)⁻¹ * ‖w‖) := by
      calc ∫ ζ in Ioo a b, |2 * ζ * deriv 1 w ζ|
          ≤ ∫ ζ in Ioo a b, 2 * |deriv 1 w ζ| := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
              ((memLp_restrict_Ioo_deriv hab hsub 1 w |>.integrable one_le_two).abs.const_mul 2)
              ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with ζ hζ
            have hI := hIoo_sub hζ
            rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
            exact mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hI.1.le, hI.2.le⟩) zero_le_two).trans_eq
                (mul_one _)) (abs_nonneg _)
        _ = 2 * ∫ ζ in Ioo a b, |deriv 1 w ζ| := integral_const_mul _ _
        _ ≤ 2 * (Real.sqrt (b - a) * Real.sqrt (c ^ (1 : Fin (k + 3)).val)⁻¹ * ‖w‖) :=
            mul_le_mul_of_nonneg_left (integral_abs_deriv_Ioo_le hab hsub 1 w) zero_le_two
    have htri : ∫ ζ in Ioo a b, |D w ζ| ≤
        ∫ ζ in Ioo a b, |value (legendreOp k w) ζ| +
          (|-(1 - ζ ^ 2) * deriv 2 w ζ| + |2 * ζ * deriv 1 w ζ|) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (hp.1.abs.add (hp.2.1.abs.add hp.2.2.abs)) (Eventually.of_forall fun ζ ↦ ?_)
      exact (abs_sub _ _).trans (add_le_add le_rfl
        (abs_add_le (-(1 - ζ ^ 2) * deriv 2 w ζ) (2 * ζ * deriv 1 w ζ)))
    have hadd1 := integral_add hp.1.abs (hp.2.1.abs.add hp.2.2.abs)
    have hadd2 := integral_add hp.2.1.abs hp.2.2.abs
    dsimp only [Pi.add_apply] at hadd1 hadd2
    rw [hadd1, hadd2] at htri
    have hK_eq : K * ‖w‖ = Real.sqrt (b - a) * ‖legendreOp k‖ * ‖w‖ +
        (Real.sqrt (b - a) * Real.sqrt (c ^ (2 : Fin (k + 3)).val)⁻¹ * ‖w‖ +
          2 * (Real.sqrt (b - a) * Real.sqrt (c ^ (1 : Fin (k + 3)).val)⁻¹ * ‖w‖)) + ‖w‖ := by
      dsimp [K]; ring
    linarith [norm_nonneg w]
  have hD_int_zero : ∫ ζ in Ioo a b, |D u ζ| = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ ↦ abs_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨p, hp⟩ := Metric.denseRange_iff.mp (dense_range_ofPoly (k + 2)) u (ε / K)
      (div_pos hε hK_pos)
    set v := ofPoly (k + 2) p
    have hDu_ae : (fun ζ ↦ |D u ζ|) =ᵐ[volume.restrict (Ioo a b)] fun ζ ↦ |D (u - v) ζ| := by
      have hDv := ae_mono (Measure.restrict_mono hIoo_sub le_rfl) (value_legendreOp_ofPoly_ae k p)
      have hv_sub : ⇑(value (legendreOp k (u - v))) =ᵐ[volume.restrict (Ioo a b)]
          fun ζ ↦ value (legendreOp k u) ζ - value (legendreOp k v) ζ := by
        refine ae_mono (Measure.restrict_mono hIoo_sub le_rfl) ?_
        have h := Lp.coeFn_sub (value (legendreOp k u)) (value (legendreOp k v))
        rwa [← value_sub, ← map_sub] at h
      have hd2_sub : ⇑(deriv 2 (u - v)) =ᵐ[volume.restrict (Ioo a b)]
          fun ζ ↦ deriv 2 u ζ - deriv 2 v ζ := by
        refine ae_mono (Measure.restrict_mono hIoo_sub le_rfl) ((ae_legendreMeasure_iff 2).mp ?_)
        have h := Lp.coeFn_sub (deriv 2 u) (deriv 2 v)
        rwa [← deriv_sub] at h
      have hd1_sub : ⇑(deriv 1 (u - v)) =ᵐ[volume.restrict (Ioo a b)]
          fun ζ ↦ deriv 1 u ζ - deriv 1 v ζ := by
        refine ae_mono (Measure.restrict_mono hIoo_sub le_rfl) ((ae_legendreMeasure_iff 1).mp ?_)
        have h := Lp.coeFn_sub (deriv 1 u) (deriv 1 v)
        rwa [← deriv_sub] at h
      filter_upwards [hDv, hv_sub, hd2_sub, hd1_sub] with ζ hDvζ hvζ h2ζ h1ζ
      dsimp only [D]; rw [hvζ, h2ζ, h1ζ, hDvζ]; congr 1; ring
    rw [integral_congr_ae hDu_ae]
    calc ∫ ζ in Ioo a b, |D (u - v) ζ| ≤ K * ‖u - v‖ := hD_bd (u - v)
      _ ≤ K * (ε / K) := mul_le_mul_of_nonneg_left
          (by simpa only [dist_eq_norm, norm_sub_rev] using hp.le) hK_pos.le
      _ = ε := mul_div_cancel₀ _ hK_pos.ne'
  have hD_ae0 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
    (hint_D u).abs).mp hD_int_zero
  filter_upwards [hD_ae0] with ζ hζ
  exact sub_eq_zero.mp (abs_eq_zero.mp hζ)

/-- Almost-everywhere pointwise representation of `legendreOp k u` on `(-1, 1)`. -/
theorem value_legendreOp_ae (k : ℕ) (u : LegendreH (k + 2)) :
    ⇑(value (legendreOp k u)) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      fun ζ ↦ -(1 - ζ ^ 2) * deriv 2 u ζ + 2 * ζ * deriv 1 u ζ := by
  let aN : ℕ → ℝ := fun N ↦ -(1 - 1 / ((N : ℝ) + 2))
  let bN : ℕ → ℝ := fun N ↦ 1 - 1 / ((N : ℝ) + 2)
  have hiUnion : (⋃ N : ℕ, Ioo (aN N) (bN N)) = Ioo (-1 : ℝ) 1 := by
    refine Subset.antisymm (iUnion_subset fun N ζ hζ ↦ ?_) fun ζ hζ ↦ ?_
    · have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 2) := by positivity
      exact ⟨by dsimp [aN] at hζ; linarith [hζ.1], by dsimp [bN] at hζ; linarith [hζ.2]⟩
    · let idx : ℕ := Nat.floor (1 / (1 - |ζ|))
      have h1m : 0 < 1 - |ζ| := sub_pos.mpr (abs_lt.mpr hζ)
      have hlt : 1 / (1 - |ζ|) < (idx : ℝ) + 2 := by
        dsimp [idx]; linarith [Nat.lt_floor_add_one (1 / (1 - |ζ|))]
      have hinv : 1 / ((idx : ℝ) + 2) < 1 - |ζ| := by
        rw [one_div_lt (by positivity) h1m]; simpa only [one_div] using hlt
      exact mem_iUnion.mpr ⟨idx, abs_lt.mp (by linarith : |ζ| < 1 - 1 / ((idx : ℝ) + 2))⟩
  let P : ℝ → Prop := fun ζ ↦
    value (legendreOp k u) ζ = -(1 - ζ ^ 2) * deriv 2 u ζ + 2 * ζ * deriv 1 u ζ
  change ∀ᵐ ζ ∂volume.restrict (Ioo (-1 : ℝ) 1), P ζ
  rw [← hiUnion, ae_restrict_iUnion_iff]; intro N
  have h12 : 1 / ((N : ℝ) + 2) ≤ 1 / 2 := by
    rw [one_div, one_div]; exact inv_anti₀ (by positivity) (by linarith [N.cast_nonneg (α := ℝ)])
  exact value_legendreOp_ae_Ioo (by dsimp [aN, bN]; linarith) (fun _ hx ↦
    ⟨by dsimp [aN] at hx; linarith [hx.1, show (0 : ℝ) < 1 / ((N : ℝ) + 2) by positivity],
     by dsimp [bN] at hx; linarith [hx.2, show (0 : ℝ) < 1 / ((N : ℝ) + 2) by positivity]⟩) u

private lemma legendreOpSubSMul_inv_bound (k : ℕ) (r : ℝ) (hr : ∀ n : ℕ, (n : ℝ) * (n + 1) ≠ r) :
    ∃ C ≥ 0, ∀ n : ℕ,
      |((n : ℝ) * (n + 1) - r)⁻¹ *
        Real.sqrt (legendreSobolevWeight (k + 2) n / legendreSobolevWeight k n)| ≤ C := by
  obtain ⟨C₁, hC₁, h1⟩ := legendreSobolevWeight_le_mul_pow (k + 2) zero_lt_one
  obtain ⟨C₂, hC₂, h2⟩ := pow_le_mul_legendreSobolevWeight k zero_lt_one
  let m : ℕ → ℝ := fun n ↦ ((n : ℝ) * (n + 1) - r)⁻¹ *
    Real.sqrt (legendreSobolevWeight (k + 2) n / legendreSobolevWeight k n)
  let N₀ : ℕ := Nat.ceil (2 * |r| + 1) + 1
  refine ⟨2 * Real.sqrt (C₁ * C₂) + ∑ i ∈ Finset.range N₀, |m i|,
    add_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), fun n ↦ ?_⟩
  rcases lt_or_ge n N₀ with hn | hn
  · exact le_add_of_nonneg_of_le (by positivity)
      (Finset.single_le_sum (f := fun i ↦ |m i|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr hn))
  · have hsqrt_bd : Real.sqrt (legendreSobolevWeight (k + 2) n / legendreSobolevWeight k n) ≤
        Real.sqrt (C₁ * C₂) * ((n : ℝ) * (n + 1) + 1) := by
      have hw0 : 0 < legendreSobolevWeight k n :=
        zero_lt_one.trans_le (one_le_legendreSobolevWeight k n)
      have hfrac : legendreSobolevWeight (k + 2) n / legendreSobolevWeight k n ≤
          (C₁ * C₂) * ((n : ℝ) * (n + 1) + 1) ^ 2 := by
        rw [div_le_iff₀ hw0]
        calc legendreSobolevWeight (k + 2) n
            ≤ C₁ * ((n : ℝ) * (n + 1) + 1) ^ (k + 2) := h1 n
          _ = C₁ * ((n : ℝ) * (n + 1) + 1) ^ 2 * ((n : ℝ) * (n + 1) + 1) ^ k := by
              rw [pow_add]; ring
          _ ≤ C₁ * ((n : ℝ) * (n + 1) + 1) ^ 2 * (C₂ * legendreSobolevWeight k n) :=
              mul_le_mul_of_nonneg_left (h2 n) (by positivity)
          _ = (C₁ * C₂) * ((n : ℝ) * (n + 1) + 1) ^ 2 * legendreSobolevWeight k n := by ring
      calc Real.sqrt (legendreSobolevWeight (k + 2) n / legendreSobolevWeight k n)
          ≤ Real.sqrt ((C₁ * C₂) * ((n : ℝ) * (n + 1) + 1) ^ 2) := Real.sqrt_le_sqrt hfrac
        _ = Real.sqrt (C₁ * C₂) * ((n : ℝ) * (n + 1) + 1) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_ge_ceil : 2 * |r| + 1 ≤ n :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2 * |r| + 1) ≤ n))
    have hnn_ge : 2 * |r| + 1 ≤ (n : ℝ) * (n + 1) := by nlinarith
    have hden : (n : ℝ) * (n + 1) + 1 ≤ 2 * |(n : ℝ) * (n + 1) - r| := by
      have h1 : (n : ℝ) * (n + 1) - |r| ≤ |(n : ℝ) * (n + 1) - r| := by
        have := abs_sub_abs_le_abs_sub ((n : ℝ) * (n + 1)) r
        rwa [abs_of_nonneg (by positivity)] at this
      linarith
    have hden_pos : 0 < |(n : ℝ) * (n + 1) - r| := abs_pos.mpr (sub_ne_zero.mpr (hr n))
    have hmain : |m n| ≤ 2 * Real.sqrt (C₁ * C₂) := by
      dsimp [m]; rw [abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc |(n : ℝ) * (n + 1) - r|⁻¹ *
            Real.sqrt (legendreSobolevWeight (k + 2) n / legendreSobolevWeight k n)
          ≤ |(n : ℝ) * (n + 1) - r|⁻¹ * (Real.sqrt (C₁ * C₂) * ((n : ℝ) * (n + 1) + 1)) :=
            mul_le_mul_of_nonneg_left hsqrt_bd (inv_nonneg.mpr hden_pos.le)
        _ ≤ |(n : ℝ) * (n + 1) - r|⁻¹ * (Real.sqrt (C₁ * C₂) * (2 * |(n : ℝ) * (n + 1) - r|)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hden (Real.sqrt_nonneg _))
              (inv_nonneg.mpr hden_pos.le)
        _ = 2 * Real.sqrt (C₁ * C₂) := by field_simp [hden_pos.ne']
    exact hmain.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

/-- `legendreOp k - r • toLowerCLM` is a topological linear isomorphism
`LegendreH (k + 2) ≃L[ℝ] LegendreH k` whenever `r ∉ {n * (n + 1) | n : ℕ}`. -/
def legendreOpSubSMulEquiv (k : ℕ) (r : ℝ) (hr : ∀ n : ℕ, (n : ℝ) * (n + 1) ≠ r) :
    LegendreH (k + 2) ≃L[ℝ] LegendreH k :=
  let Lr : LegendreH (k + 2) →L[ℝ] LegendreH k :=
    legendreOp k - r • toLowerCLM (Nat.le_add_right k 2)
  let bnd := legendreOpSubSMul_inv_bound k r hr
  let Sr : LegendreH k →L[ℝ] LegendreH (k + 2) :=
    diagHilbert k (k + 2) bnd.choose_spec.1
      (fun n ↦ ((n : ℝ) * (n + 1) - r)⁻¹ *
        Real.sqrt (legendreSobolevWeight (k + 2) n / legendreSobolevWeight k n))
      bnd.choose_spec.2
  have hL_coeff : ∀ (u : LegendreH (k + 2)) (n : ℕ),
      legendreCoeff (Lr u) n = ((n : ℝ) * (n + 1) - r) * legendreCoeff u n := fun u n ↦ by
    simp only [Lr, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
      legendreCoeff_sub, legendreCoeff_smul, legendreCoeff_legendreOp, legendreCoeff_toLowerCLM]
    ring
  have hS_coeff : ∀ (v : LegendreH k) (n : ℕ),
      legendreCoeff (Sr v) n = ((n : ℝ) * (n + 1) - r)⁻¹ * legendreCoeff v n := fun v n ↦
    legendreCoeff_diagHilbert k (k + 2) bnd.choose_spec.1 (fun m ↦ ((m : ℝ) * (m + 1) - r)⁻¹)
      bnd.choose_spec.2 v n
  ContinuousLinearEquiv.equivOfInverse Lr Sr
    (fun u ↦ (legendreHilbertBasis (k + 2)).repr.injective <| lp.ext <| funext fun n ↦ by
      rw [repr_legendreHilbertBasis_apply, repr_legendreHilbertBasis_apply, hS_coeff, hL_coeff,
        ← mul_assoc _ ((n : ℝ) * (n + 1) - r), inv_mul_cancel₀ (sub_ne_zero.mpr (hr n)), one_mul])
    (fun v ↦ (legendreHilbertBasis k).repr.injective <| lp.ext <| funext fun n ↦ by
      rw [repr_legendreHilbertBasis_apply, repr_legendreHilbertBasis_apply, hL_coeff, hS_coeff,
        ← mul_assoc _ ((n : ℝ) * (n + 1) - r)⁻¹, mul_inv_cancel₀ (sub_ne_zero.mpr (hr n)),
        one_mul])

/-- Evaluation of `LegendreSobolev.legendreOpSubSMulEquiv`. -/
@[simp] theorem legendreOpSubSMulEquiv_apply (k : ℕ) (r : ℝ)
    (hr : ∀ n : ℕ, (n : ℝ) * (n + 1) ≠ r) (u : LegendreH (k + 2)) :
    legendreOpSubSMulEquiv k r hr u =
      legendreOp k u - r • toLowerCLM (Nat.le_add_right k 2) u := by
  rfl

end LegendreDifferentialOperator

end LegendreSobolev

end
