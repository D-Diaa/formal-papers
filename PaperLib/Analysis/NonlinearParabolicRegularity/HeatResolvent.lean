module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothResolventMaps

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Whole-Space Maximal `L^p` Parabolic Resolvent `(∂_t + λ - Δ)⁻¹`

Extends the whole-space parabolic resolvent maps from test functions `𝓓(ℝ^N × (0, T), ℝ)` to
continuous linear operators on `L^p(ℝ^N × (0, T))` (`1 < p < ∞`), proves sharp uniform-in-`(T, λ)`
maximal `L^p` regularity bounds, constructs the continuous initial trace operator
`bochnerW1pTraceZeroL : W^{1,p}(0, T; X) →L[ℝ] X`, establishes the exact strong parabolic PDE and
zero initial trace on all `L^p` data, and proves spatial orthogonal equivariance.
-/

public section
noncomputable section
open Filter MeasureTheory Metric Set TauCeti Real TopologicalSpace
open scoped ContDiff Distributions ENNReal Laplacian NNReal RealInnerProductSpace Topology

namespace TauCeti.PDE

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### Section 1: Continuous Initial Trace Operator `W^{1,p}(0, T; X) →L[ℝ] X` -/

section TraceOperator

private lemma isFiniteMeasure_Ioo_zero (T : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma integral_norm_lp_Ioo_le {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Type*} [NormedAddCommGroup X]
    (u : Lp X p (volume.restrict (Ioo (0 : ℝ) T))) :
    ∫ t in Ioo (0 : ℝ) T, ‖u t‖ ≤
      ((volume.restrict (Ioo (0 : ℝ) T) Set.univ) ^ (1 - 1 / p.toReal)).toReal * ‖u‖ := by
  have := isFiniteMeasure_Ioo_zero T
  have hu_int : Integrable u (volume.restrict (Ioo (0 : ℝ) T)) := (Lp.memLp u).integrable Fact.out
  have h1 : ∫ t in Ioo (0 : ℝ) T, ‖u t‖ =
      (eLpNorm u 1 (volume.restrict (Ioo (0 : ℝ) T))).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm, ← ofReal_integral_norm_eq_lintegral_eNorm hu_int,
      ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
    exact Lp.aestronglyMeasurable u
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := p) Fact.out
    (Lp.aestronglyMeasurable u)
  rw [ENNReal.toReal_one, div_one] at hle
  have hexp : 0 ≤ 1 - 1 / p.toReal := by
    rcases eq_or_ne p ⊤ with rfl | hpt
    · simp
    · have hp1 : (1 : ℝ) ≤ p.toReal := by
        simpa using ENNReal.toReal_mono hpt (Fact.out : (1 : ℝ≥0∞) ≤ p)
      have : 1 / p.toReal ≤ 1 := div_le_one_of_le₀ hp1 (by positivity)
      linarith
  have hne : (volume.restrict (Ioo (0 : ℝ) T) Set.univ) ^ (1 - 1 / p.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top _ _)
  rw [h1, Lp.norm_def, mul_comm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top u) hne) hle

theorem norm_bochnerW1pValue_le {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (U : BochnerW1p T p X) :
    ‖bochnerW1pValue U‖ ≤ ‖U‖ := by
  rw [bochnerW1pValue_def]
  exact TauCeti.WeakDerivStep.norm_prev_le _ U

theorem norm_bochnerW1pDeriv_le {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (U : BochnerW1p T p X) :
    ‖bochnerW1pDeriv U‖ ≤ ‖U‖ := by
  rw [bochnerW1pDeriv_def]
  have happ : ‖ContinuousLinearMap.apply ℝ X (1 : ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
      simpa using L.le_opNorm (1 : ℝ)
  calc ‖(ContinuousLinearMap.apply ℝ X (1 : ℝ)).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
          (TauCeti.WeakDerivStep.weakFDeriv _ U)‖
      ≤ ‖(ContinuousLinearMap.apply ℝ X (1 : ℝ)).compLpL p (volume.restrict (Ioo (0 : ℝ) T))‖ *
          ‖TauCeti.WeakDerivStep.weakFDeriv _ U‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖ContinuousLinearMap.apply ℝ X (1 : ℝ)‖ * ‖U‖ :=
        mul_le_mul (ContinuousLinearMap.norm_compLpL_le _)
          (TauCeti.WeakDerivStep.norm_weakFDeriv_le _ U) (norm_nonneg _) (norm_nonneg _)
    _ ≤ 1 * ‖U‖ := mul_le_mul_of_nonneg_right happ (norm_nonneg _)
    _ = ‖U‖ := one_mul _

private lemma norm_bochnerW1pHasTraceZero_le {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (U : BochnerW1p T p X) {x₀ : X} (htr : bochnerW1pHasTraceZero U x₀) :
    ‖x₀‖ ≤ (T⁻¹ + 1) *
      ((volume.restrict (Ioo (0 : ℝ) T) Set.univ) ^ (1 - 1 / p.toReal)).toReal * ‖U‖ := by
  have := isFiniteMeasure_Ioo_zero T
  obtain ⟨L, hLnorm, hLx₀⟩ := exists_dual_vector'' ℝ x₀
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hLx₀
  let φ : ℝ → ℝ := fun t => 1 - t / T
  have hφ : ContDiff ℝ 1 φ := contDiff_const.sub (contDiff_id.div_const T)
  have hφT : φ T = 0 := by simp [φ, div_self hT.ne']
  have hφ0 : φ 0 = 1 := by simp [φ]
  have hderiv : ∀ t : ℝ, deriv φ t = -(T⁻¹) := fun t => by
    have h1 : HasDerivAt φ (0 - 1 / T) t :=
      (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const T)
    simpa [one_div] using h1.deriv
  have hibp := bochnerW1p_ibp_clm L htr hφ hφT
  rw [hφ0] at hibp
  have hval_int : Integrable (fun t => L (bochnerW1pValue U t))
      (volume.restrict (Ioo (0 : ℝ) T)) :=
    L.integrable_comp ((Lp.memLp (bochnerW1pValue U)).integrable Fact.out)
  have hder_int : Integrable (fun t => L (bochnerW1pDeriv U t))
      (volume.restrict (Ioo (0 : ℝ) T)) :=
    L.integrable_comp ((Lp.memLp (bochnerW1pDeriv U)).integrable Fact.out)
  have hder_phi_int : Integrable (fun t => φ t * L (bochnerW1pDeriv U t))
      (volume.restrict (Ioo (0 : ℝ) T)) := by
    refine Integrable.mono' hder_int.norm
      ((hφ.continuous.aestronglyMeasurable).mul hder_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1 : 0 ≤ φ t := by
      have : t / T ≤ 1 := (div_le_one hT).2 ht.2.le
      simp only [φ]; linarith
    have h2 : φ t ≤ 1 := by
      have : 0 ≤ t / T := div_nonneg ht.1.le hT.le
      simp only [φ]; linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
    calc φ t * |L (bochnerW1pDeriv U t)|
        ≤ 1 * |L (bochnerW1pDeriv U t)| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
      _ = ‖L (bochnerW1pDeriv U t)‖ := by rw [one_mul, Real.norm_eq_abs]
  have hLHS : ∫ t in Ioo (0 : ℝ) T, deriv φ t * L (bochnerW1pValue U t) =
      -(T⁻¹ * ∫ t in Ioo (0 : ℝ) T, L (bochnerW1pValue U t)) := by
    simp_rw [hderiv, neg_mul]
    rw [integral_neg, integral_const_mul]
  rw [hLHS] at hibp
  have hEq : L x₀ = T⁻¹ * (∫ t in Ioo (0 : ℝ) T, L (bochnerW1pValue U t)) -
      ∫ t in Ioo (0 : ℝ) T, φ t * L (bochnerW1pDeriv U t) := by linarith
  have h1 : |∫ t in Ioo (0 : ℝ) T, L (bochnerW1pValue U t)| ≤
      ∫ t in Ioo (0 : ℝ) T, ‖bochnerW1pValue U t‖ := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono hval_int.norm
      (((Lp.memLp (bochnerW1pValue U)).integrable Fact.out).norm) fun t => ?_
    exact (L.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hLnorm (norm_nonneg _))
  have h2 : |∫ t in Ioo (0 : ℝ) T, φ t * L (bochnerW1pDeriv U t)| ≤
      ∫ t in Ioo (0 : ℝ) T, ‖bochnerW1pDeriv U t‖ := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_ae hder_phi_int.norm
      (((Lp.memLp (bochnerW1pDeriv U)).integrable Fact.out).norm) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hφ1 : 0 ≤ φ t := by
      have : t / T ≤ 1 := (div_le_one hT).2 ht.2.le
      simp only [φ]; linarith
    have hφ2 : φ t ≤ 1 := by
      have : 0 ≤ t / T := div_nonneg ht.1.le hT.le
      simp only [φ]; linarith
    rw [norm_mul, Real.norm_of_nonneg hφ1]
    calc φ t * ‖L (bochnerW1pDeriv U t)‖
        ≤ 1 * ‖L (bochnerW1pDeriv U t)‖ := mul_le_mul_of_nonneg_right hφ2 (norm_nonneg _)
      _ = ‖L (bochnerW1pDeriv U t)‖ := one_mul _
      _ ≤ ‖bochnerW1pDeriv U t‖ :=
        (L.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hLnorm (norm_nonneg _))
  have hC0 : 0 ≤ ((volume.restrict (Ioo (0 : ℝ) T) Set.univ) ^ (1 - 1 / p.toReal)).toReal :=
    ENNReal.toReal_nonneg
  have hI1 : ∫ t in Ioo (0 : ℝ) T, ‖bochnerW1pValue U t‖ ≤
      ((volume.restrict (Ioo (0 : ℝ) T) Set.univ) ^ (1 - 1 / p.toReal)).toReal * ‖U‖ :=
    (integral_norm_lp_Ioo_le (bochnerW1pValue U)).trans
      (mul_le_mul_of_nonneg_left (norm_bochnerW1pValue_le U) hC0)
  have hI2 : ∫ t in Ioo (0 : ℝ) T, ‖bochnerW1pDeriv U t‖ ≤
      ((volume.restrict (Ioo (0 : ℝ) T) Set.univ) ^ (1 - 1 / p.toReal)).toReal * ‖U‖ :=
    (integral_norm_lp_Ioo_le (bochnerW1pDeriv U)).trans
      (mul_le_mul_of_nonneg_left (norm_bochnerW1pDeriv_le U) hC0)
  have hLx_le : ‖x₀‖ ≤ T⁻¹ * |∫ t in Ioo (0 : ℝ) T, L (bochnerW1pValue U t)| +
      |∫ t in Ioo (0 : ℝ) T, φ t * L (bochnerW1pDeriv U t)| := by
    rw [← hLx₀, hEq]
    have hA : T⁻¹ * ∫ t in Ioo (0 : ℝ) T, L (bochnerW1pValue U t) ≤
        T⁻¹ * |∫ t in Ioo (0 : ℝ) T, L (bochnerW1pValue U t)| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (inv_nonneg.2 hT.le)
    have hB : -(∫ t in Ioo (0 : ℝ) T, φ t * L (bochnerW1pDeriv U t)) ≤
        |∫ t in Ioo (0 : ℝ) T, φ t * L (bochnerW1pDeriv U t)| := neg_le_abs _
    linarith
  calc ‖x₀‖
      ≤ T⁻¹ * |∫ t in Ioo (0 : ℝ) T, L (bochnerW1pValue U t)| +
          |∫ t in Ioo (0 : ℝ) T, φ t * L (bochnerW1pDeriv U t)| := hLx_le
    _ ≤ T⁻¹ * (((volume.restrict (Ioo (0 : ℝ) T) Set.univ) ^ (1 - 1 / p.toReal)).toReal * ‖U‖) +
          ((volume.restrict (Ioo (0 : ℝ) T) Set.univ) ^ (1 - 1 / p.toReal)).toReal * ‖U‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (h1.trans hI1) (inv_nonneg.2 hT.le)) (h2.trans hI2)
    _ = (T⁻¹ + 1) *
          ((volume.restrict (Ioo (0 : ℝ) T) Set.univ) ^ (1 - 1 / p.toReal)).toReal * ‖U‖ := by
        ring

/-- Continuous linear initial-trace operator `tr_0 : W^{1,p}(0, T; X) →L[ℝ] X` (`0 < T`). -/
def bochnerW1pTraceZeroL (T : ℝ) (hT : 0 < T) (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    BochnerW1p T p X →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := fun U => Classical.choose (exists_bochnerW1pHasTraceZero hT U)
      map_add' := fun U V => by
        have hU := Classical.choose_spec (exists_bochnerW1pHasTraceZero hT U)
        have hV := Classical.choose_spec (exists_bochnerW1pHasTraceZero hT V)
        have hUV := Classical.choose_spec (exists_bochnerW1pHasTraceZero hT (U + V))
        rcases bochnerW1pHasTraceZero_iff.1 hU with ⟨-, vU, hcU, haU, h0U⟩
        rcases bochnerW1pHasTraceZero_iff.1 hV with ⟨-, vV, hcV, haV, h0V⟩
        have hsum : bochnerW1pHasTraceZero (U + V)
            (Classical.choose (exists_bochnerW1pHasTraceZero hT U) +
              Classical.choose (exists_bochnerW1pHasTraceZero hT V)) := by
          refine bochnerW1pHasTraceZero_iff.2 ⟨hT, fun t => vU t + vV t, hcU.add hcV, ?_,
            by simp [h0U, h0V]⟩
          rw [bochnerW1pValue_add]
          filter_upwards [Lp.coeFn_add (bochnerW1pValue U) (bochnerW1pValue V), haU, haV] with
            t h1 h2 h3
          rw [h1, Pi.add_apply, h2, h3]
        exact bochnerW1pHasTraceZero_unique hUV hsum
      map_smul' := fun c U => by
        have hU := Classical.choose_spec (exists_bochnerW1pHasTraceZero hT U)
        have hcU := Classical.choose_spec (exists_bochnerW1pHasTraceZero hT (c • U))
        rcases bochnerW1pHasTraceZero_iff.1 hU with ⟨-, vU, hcU', haU, h0U⟩
        have hsm : bochnerW1pHasTraceZero (c • U)
            (c • Classical.choose (exists_bochnerW1pHasTraceZero hT U)) := by
          refine bochnerW1pHasTraceZero_iff.2 ⟨hT, fun t => c • vU t, hcU'.const_smul c, ?_,
            by simp [h0U]⟩
          rw [bochnerW1pValue_smul]
          filter_upwards [Lp.coeFn_smul c (bochnerW1pValue U), haU] with t h1 h2
          rw [h1, Pi.smul_apply, h2]
        exact bochnerW1pHasTraceZero_unique hcU hsm }
    ((T⁻¹ + 1) * ((volume.restrict (Ioo (0 : ℝ) T) Set.univ) ^ (1 - 1 / p.toReal)).toReal)
    (fun U => norm_bochnerW1pHasTraceZero_le hT U
      (Classical.choose_spec (exists_bochnerW1pHasTraceZero hT U)))

theorem bochnerW1pHasTraceZero_traceZeroL {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (U : BochnerW1p T p X) :
    bochnerW1pHasTraceZero U (bochnerW1pTraceZeroL T hT p X U) :=
  Classical.choose_spec (exists_bochnerW1pHasTraceZero hT U)

@[simp]
theorem bochnerW1pTraceZeroL_eq_iff {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {U : BochnerW1p T p X} {x₀ : X} :
    bochnerW1pTraceZeroL T hT p X U = x₀ ↔ bochnerW1pHasTraceZero U x₀ :=
  ⟨fun h => h ▸ bochnerW1pHasTraceZero_traceZeroL hT U,
   fun h => bochnerW1pHasTraceZero_unique (bochnerW1pHasTraceZero_traceZeroL hT U) h⟩

end TraceOperator

/-! ### Section 2: Uniform-in-`(T, λ)` Bounds on Test Functions -/

section TestBounds

private lemma exists_smoothResolventDtMap_bound (N : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hpt : p < ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T lam : ℝ} (hlam : 0 < lam) (φ : 𝓓(spaceTimeCylOpen N T, ℝ)),
      ‖smoothResolventDtMap N T lam hlam p hpt.ne φ‖ ≤
        C * ‖TestFunction.ambientToLp p
          (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T) φ‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_lpNorm_deriv_time_smoothHeatResolvent_le N hp1 hpt
  refine ⟨C, hC0, fun {T lam} hlam φ => ?_⟩
  calc ‖smoothResolventDtMap N T lam hlam p hpt.ne φ‖
      ≤ lpNorm (fun z => fderiv ℝ (smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ)) z (0, 1))
          p volume := norm_smoothResolventDtMap_le hlam hpt.ne φ
    _ ≤ C * lpNorm (φ : Euc N × ℝ → ℝ) p volume :=
        hC hlam (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
    _ = C * ‖TestFunction.ambientToLp p (parabolicCylinderMeasure Set.univ T) φ‖ := by
        rw [lpNorm_testFunction_eq_norm_ambientToLp]

private lemma exists_grad_smoothResolventSpMap_bound (N : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpt : p < ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T lam : ℝ} (hlam : 0 < lam) (φ : 𝓓(spaceTimeCylOpen N T, ℝ)),
      ‖(wkp2GradL (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p).compLpL p
          (volume.restrict (Ioo (0 : ℝ) T))
          (smoothResolventSpMap N T lam hlam p hpt.ne φ)‖ ≤
        C * lam ^ (-1 / 2 : ℝ) * ‖TestFunction.ambientToLp p
          (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) φ‖ := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_lpNorm_fderiv_smoothHeatResolvent_spatial_le N
  refine ⟨(N : ℝ) * C₁ + 1, by positivity, fun {T lam} hlam φ => ?_⟩
  have h1 := norm_grad_smoothResolventSpMap_le hlam (T := T) (p := p) hpt.ne φ
  have hsum : ∑ j : Fin N, lpNorm (fun z : Euc N × ℝ =>
        fderiv ℝ (smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ)) z
          (EuclideanSpace.single j 1, 0)) p volume ≤
      (N : ℝ) * C₁ * lam ^ (-1 / 2 : ℝ) * lpNorm (φ : Euc N × ℝ → ℝ) p volume := by
    calc ∑ j : Fin N, lpNorm (fun z : Euc N × ℝ =>
            fderiv ℝ (smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ)) z
              (EuclideanSpace.single j 1, 0)) p volume
        ≤ ∑ _j : Fin N, C₁ * lam ^ (-1 / 2 : ℝ) * lpNorm (φ : Euc N × ℝ → ℝ) p volume := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj := hC₁ hlam hpt.ne (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
            (EuclideanSpace.single j 1)
          simpa [PiLp.norm_single] using hj
      _ = (N : ℝ) * C₁ * lam ^ (-1 / 2 : ℝ) * lpNorm (φ : Euc N × ℝ → ℝ) p volume := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hlam_nn : 0 ≤ lam ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hlam.le _
  calc ‖(wkp2GradL (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p).compLpL p
          (volume.restrict (Ioo (0 : ℝ) T))
          (smoothResolventSpMap N T lam hlam p hpt.ne φ)‖
      ≤ (N : ℝ) * C₁ * lam ^ (-1 / 2 : ℝ) * lpNorm (φ : Euc N × ℝ → ℝ) p volume :=
        h1.trans hsum
    _ = (N : ℝ) * C₁ * lam ^ (-1 / 2 : ℝ) *
          ‖TestFunction.ambientToLp p (parabolicCylinderMeasure Set.univ T) φ‖ := by
        rw [lpNorm_testFunction_eq_norm_ambientToLp]
    _ ≤ ((N : ℝ) * C₁ + 1) * lam ^ (-1 / 2 : ℝ) *
          ‖TestFunction.ambientToLp p (parabolicCylinderMeasure Set.univ T) φ‖ := by
        gcongr; linarith

private lemma exists_hess_smoothResolventSpMap_bound (N : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hpt : p < ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T lam : ℝ} (hlam : 0 < lam) (φ : 𝓓(spaceTimeCylOpen N T, ℝ)),
      ‖(wkp2HessL (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p).compLpL p
          (volume.restrict (Ioo (0 : ℝ) T))
          (smoothResolventSpMap N T lam hlam p hpt.ne φ)‖ ≤
        C * ‖TestFunction.ambientToLp p
          (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) φ‖ := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_lpNorm_fderiv_fderiv_smoothHeatResolvent_spatial_le N hp1 hpt
  refine ⟨(N : ℝ) * (N : ℝ) * C₂ + 1, by positivity, fun {T lam} hlam φ => ?_⟩
  have h1 := norm_hess_smoothResolventSpMap_le hlam (T := T) (p := p) hpt.ne φ
  have hsum : ∑ j : Fin N, ∑ k : Fin N, lpNorm (fun z : Euc N × ℝ =>
        fderiv ℝ (fun z' => fderiv ℝ (smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ)) z'
          (EuclideanSpace.single k 1, 0)) z (EuclideanSpace.single j 1, 0)) p volume ≤
      (N : ℝ) * (N : ℝ) * C₂ * lpNorm (φ : Euc N × ℝ → ℝ) p volume := by
    calc ∑ j : Fin N, ∑ k : Fin N, lpNorm (fun z : Euc N × ℝ =>
            fderiv ℝ (fun z' => fderiv ℝ (smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ)) z'
              (EuclideanSpace.single k 1, 0)) z (EuclideanSpace.single j 1, 0)) p volume
        ≤ ∑ _j : Fin N, ∑ _k : Fin N, C₂ * lpNorm (φ : Euc N × ℝ → ℝ) p volume := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
          have hjk := hC₂ hlam (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
            (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
          simpa [PiLp.norm_single] using hjk
      _ = (N : ℝ) * (N : ℝ) * C₂ * lpNorm (φ : Euc N × ℝ → ℝ) p volume := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  calc ‖(wkp2HessL (⊤ : Opens (Euc N)) p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
          (smoothResolventSpMap N T lam hlam p hpt.ne φ)‖
      ≤ (N : ℝ) * (N : ℝ) * C₂ * lpNorm (φ : Euc N × ℝ → ℝ) p volume := h1.trans hsum
    _ = (N : ℝ) * (N : ℝ) * C₂ *
          ‖TestFunction.ambientToLp p (parabolicCylinderMeasure Set.univ T) φ‖ := by
        rw [lpNorm_testFunction_eq_norm_ambientToLp]
    _ ≤ ((N : ℝ) * (N : ℝ) * C₂ + 1) *
          ‖TestFunction.ambientToLp p (parabolicCylinderMeasure Set.univ T) φ‖ := by
        gcongr; linarith

private lemma exists_smoothResolventTmMap_bound_of {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) {Cdt : ℝ}
    (hCdt : ∀ φ : 𝓓(spaceTimeCylOpen N T, ℝ),
      ‖smoothResolventDtMap N T lam hlam p hpt φ‖ ≤
        Cdt * ‖TestFunction.ambientToLp p
          (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) φ‖) :
    ∃ C : ℝ, ∀ φ : 𝓓(spaceTimeCylOpen N T, ℝ),
      ‖smoothResolventTmMap N T lam hlam p hpt φ‖ ≤
        C * ‖TestFunction.ambientToLp p
          (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) φ‖ :=
  ⟨lam⁻¹ + Cdt, fun φ =>
    (norm_smoothResolventTmMap_le hlam (T := T) (p := p) hpt φ).trans <|
      (add_le_add
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (norm_wholeSpaceResolventCyl_le hlam hpt) (norm_nonneg _)))
        (hCdt φ)).trans_eq (add_mul lam⁻¹ Cdt _).symm⟩

private lemma exists_smoothResolventSpMap_bound {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤) :
    ∃ C : ℝ, ∀ φ : 𝓓(spaceTimeCylOpen N T, ℝ),
      ‖smoothResolventSpMap N T lam hlam p hpt.ne φ‖ ≤
        C * ‖TestFunction.ambientToLp p
          (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T) φ‖ := by
  obtain ⟨C1, -, hC1⟩ := exists_grad_smoothResolventSpMap_bound N hpt
  obtain ⟨C2, -, hC2⟩ := exists_hess_smoothResolventSpMap_bound N hp1 hpt
  refine ⟨lam⁻¹ + C1 * lam ^ (-1 / 2 : ℝ) + C2, fun φ => ?_⟩
  have h0 := norm_smoothResolventSpMap_le hlam (T := T) (p := p) hpt.ne φ
  have hv : ‖wholeSpaceResolventCyl N T lam p hpt.ne
      (TestFunction.ambientToLp p (parabolicCylinderMeasure Set.univ T) φ)‖ ≤
      lam⁻¹ * ‖TestFunction.ambientToLp p (parabolicCylinderMeasure Set.univ T) φ‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_wholeSpaceResolventCyl_le hlam hpt.ne) (norm_nonneg _))
  have hg := hC1 hlam φ
  have hh := hC2 hlam φ
  exact h0.trans ((add_le_add (add_le_add hv hg) hh).trans (le_of_eq (by ring)))

end TestBounds

/-! ### Section 3: Whole-Space Maximal `L^p` Resolvent Operators -/

section WholeSpaceOperators

private lemma norm_clm_le_of_testFunction {N : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpt : p ≠ ⊤) {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (L : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T) →L[ℝ] X) (C : ℝ)
    (hC : ∀ φ : 𝓓(spaceTimeCylOpen N T, ℝ),
      ‖L (TestFunction.ambientToLp p (parabolicCylinderMeasure Set.univ T) φ)‖ ≤
        C * ‖TestFunction.ambientToLp p (parabolicCylinderMeasure Set.univ T) φ‖)
    (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T)) :
    ‖L f‖ ≤ C * ‖f‖ :=
  DenseRange.induction_on (denseRange_ambientToLp_cyl N T hpt) f
    (isClosed_le L.continuous.norm (continuous_const.mul continuous_norm)) hC

private lemma clm_eq_of_testFunction {N : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpt : p ≠ ⊤) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L1 L2 : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T) →L[ℝ] X)
    (h : ∀ φ : 𝓓(spaceTimeCylOpen N T, ℝ),
      L1 (TestFunction.ambientToLp p (parabolicCylinderMeasure Set.univ T) φ) =
        L2 (TestFunction.ambientToLp p (parabolicCylinderMeasure Set.univ T) φ))
    (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T)) :
    L1 f = L2 f :=
  DenseRange.induction_on (denseRange_ambientToLp_cyl N T hpt) f
    (isClosed_eq L1.continuous L2.continuous) h

/-- Whole-space parabolic resolvent time-derivative operator
`∂_t (∂_t + λ - Δ)⁻¹ : L^p(ℝ^N × (0, T)) →L[ℝ] L^p(ℝ^N × (0, T))`. -/
def wholeSpaceResolventDt (N : ℕ) (T lam : ℝ) (hlam : 0 < lam) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hpt : p ≠ ⊤) :
    Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) →L[ℝ]
      Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) :=
  (smoothResolventDtMap N T lam hlam p hpt).extendOfNorm
    (TestFunction.ambientToLp p
      (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)).toLinearMap

/-- Whole-space parabolic resolvent Bochner `W^{1,p}` time-regularity operator
`(∂_t + λ - Δ)⁻¹ : L^p(ℝ^N × (0, T)) →L[ℝ] W^{1,p}(0, T; L^p(ℝ^N))`. -/
def wholeSpaceResolventTm (N : ℕ) (T lam : ℝ) (hlam : 0 < lam) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hpt : p ≠ ⊤) :
    Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) →L[ℝ]
      BochnerW1p T p
        (Lp ℝ p (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin N))))) :=
  (smoothResolventTmMap N T lam hlam p hpt).extendOfNorm
    (TestFunction.ambientToLp p
      (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)).toLinearMap

/-- Whole-space parabolic resolvent spatial `L^p(0, T; W^{2,p}(ℝ^N))` operator
`(∂_t + λ - Δ)⁻¹ : L^p(ℝ^N × (0, T)) →L[ℝ] L^p(0, T; W^{2,p}(ℝ^N))`. -/
def wholeSpaceResolventSp (N : ℕ) (T lam : ℝ) (hlam : 0 < lam) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hpt : p ≠ ⊤) :
    Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) →L[ℝ]
      Lp (TauCeti.Wkp volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p 2) p
        (volume.restrict (Ioo (0 : ℝ) T)) :=
  (smoothResolventSpMap N T lam hlam p hpt).extendOfNorm
    (TestFunction.ambientToLp p
      (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)).toLinearMap

@[simp]
theorem wholeSpaceResolventDt_testFunction {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤)
    (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) :
    wholeSpaceResolventDt N T lam hlam p hpt.ne
        (TestFunction.ambientToLp p
          (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) φ) =
      smoothResolventDtMap N T lam hlam p hpt.ne φ := by
  obtain ⟨C, -, hC⟩ := exists_smoothResolventDtMap_bound N hp1 hpt
  exact LinearMap.extendOfNorm_eq (denseRange_ambientToLp_cyl N T hpt.ne) ⟨C, hC hlam⟩ φ

private lemma wholeSpaceResolventTm_testFunction_of {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (hbd : ∃ C : ℝ, ∀ φ : 𝓓(spaceTimeCylOpen N T, ℝ),
      ‖smoothResolventTmMap N T lam hlam p hpt φ‖ ≤
        C * ‖TestFunction.ambientToLp p
          (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) φ‖)
    (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) :
    wholeSpaceResolventTm N T lam hlam p hpt
        (TestFunction.ambientToLp p
          (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) φ) =
      smoothResolventTmMap N T lam hlam p hpt φ :=
  LinearMap.extendOfNorm_eq (denseRange_ambientToLp_cyl N T hpt) hbd φ

private lemma exists_smoothResolventTmMap_bound {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤) :
    ∃ C : ℝ, ∀ φ : 𝓓(spaceTimeCylOpen N T, ℝ),
      ‖smoothResolventTmMap N T lam hlam p hpt.ne φ‖ ≤
        C * ‖TestFunction.ambientToLp p
          (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) φ‖ :=
  Exists.elim (exists_smoothResolventDtMap_bound N hp1 hpt) fun _ h =>
    exists_smoothResolventTmMap_bound_of hlam hpt.ne (h.2 hlam)

theorem wholeSpaceResolventTm_testFunction {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤)
    (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) :
    wholeSpaceResolventTm N T lam hlam p hpt.ne
        (TestFunction.ambientToLp p
          (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) φ) =
      smoothResolventTmMap N T lam hlam p hpt.ne φ :=
  wholeSpaceResolventTm_testFunction_of hlam hpt.ne
    (exists_smoothResolventTmMap_bound hlam hp1 hpt) φ

theorem wholeSpaceResolventSp_testFunction {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤)
    (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) :
    wholeSpaceResolventSp N T lam hlam p hpt.ne
        (TestFunction.ambientToLp p
          (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) φ) =
      smoothResolventSpMap N T lam hlam p hpt.ne φ :=
  LinearMap.extendOfNorm_eq (denseRange_ambientToLp_cyl N T hpt.ne)
    (exists_smoothResolventSpMap_bound hlam hp1 hpt) φ

/-- Uniform-in-`(T, λ)` maximal `L^p` bound on the time derivative `∂_t u`. -/
theorem exists_norm_wholeSpaceResolventDt_le (N : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hpt : p < ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T lam : ℝ} (hlam : 0 < lam)
      (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)),
      ‖wholeSpaceResolventDt N T lam hlam p hpt.ne f‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_smoothResolventDtMap_bound N hp1 hpt
  exact ⟨C, hC0, fun {T lam} hlam f =>
    LinearMap.norm_extendOfNorm_apply_le (denseRange_ambientToLp_cyl N T hpt.ne) C (hC hlam) f⟩

/-- Sharp uniform-in-`(T, λ)` first-order spatial bound `‖∇ u‖_p ≤ C λ^{-1/2} ‖f‖_p`. -/
theorem exists_norm_grad_wholeSpaceResolventSp_le (N : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hpt : p < ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T lam : ℝ} (hlam : 0 < lam)
      (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)),
      ‖(wkp2GradL (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p).compLpL p
          (volume.restrict (Ioo (0 : ℝ) T))
          (wholeSpaceResolventSp N T lam hlam p hpt.ne f)‖ ≤
        C * lam ^ (-1 / 2 : ℝ) * ‖f‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_grad_smoothResolventSpMap_bound N hpt
  refine ⟨C, hC0, fun {T lam} hlam f => norm_clm_le_of_testFunction hpt.ne
    (((wkp2GradL (⊤ : Opens (Euc N)) p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))).comp
      (wholeSpaceResolventSp N T lam hlam p hpt.ne))
    (C * lam ^ (-1 / 2 : ℝ)) (fun φ => ?_) f⟩
  exact (le_of_eq (congrArg (fun u =>
    ‖(wkp2GradL (⊤ : Opens (Euc N)) p).compLpL p (volume.restrict (Ioo (0 : ℝ) T)) u‖)
    (wholeSpaceResolventSp_testFunction hlam hp1 hpt φ))).trans (hC hlam φ)

/-- Sharp uniform-in-`(T, λ)` second-order spatial bound `‖D² u‖_p ≤ C ‖f‖_p`. -/
theorem exists_norm_hess_wholeSpaceResolventSp_le (N : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hpt : p < ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T lam : ℝ} (hlam : 0 < lam)
      (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)),
      ‖(wkp2HessL (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p).compLpL p
          (volume.restrict (Ioo (0 : ℝ) T))
          (wholeSpaceResolventSp N T lam hlam p hpt.ne f)‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_hess_smoothResolventSpMap_bound N hp1 hpt
  refine ⟨C, hC0, fun {T lam} hlam f => norm_clm_le_of_testFunction hpt.ne
    (((wkp2HessL (⊤ : Opens (Euc N)) p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))).comp
      (wholeSpaceResolventSp N T lam hlam p hpt.ne))
    C (fun φ => ?_) f⟩
  exact (le_of_eq (congrArg (fun u =>
    ‖(wkp2HessL (⊤ : Opens (Euc N)) p).compLpL p (volume.restrict (Ioo (0 : ℝ) T)) u‖)
    (wholeSpaceResolventSp_testFunction hlam hp1 hpt φ))).trans (hC hlam φ)

theorem bochnerW1pValue_wholeSpaceResolventTm {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)) :
    bochnerW1pValue (wholeSpaceResolventTm N T lam hlam p hpt.ne f) =
      curryCylL N T p (wholeSpaceResolventCyl N T lam p hpt.ne f) := by
  refine (bochnerW1pValueL_apply _).symm.trans (clm_eq_of_testFunction hpt.ne
    ((bochnerW1pValueL T p (Lp ℝ p (volume.restrict (Set.univ : Set (Euc N))))).comp
      (wholeSpaceResolventTm N T lam hlam p hpt.ne))
    ((curryCylL N T p).comp (wholeSpaceResolventCyl N T lam p hpt.ne)) (fun φ => ?_) f)
  exact (bochnerW1pValueL_apply _).trans
    ((congrArg bochnerW1pValue (wholeSpaceResolventTm_testFunction hlam hp1 hpt φ)).trans
      (bochnerW1pValue_smoothResolventTmMap hlam hpt.ne φ))

theorem bochnerW1pDeriv_wholeSpaceResolventTm {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)) :
    bochnerW1pDeriv (wholeSpaceResolventTm N T lam hlam p hpt.ne f) =
      curryCylL N T p (wholeSpaceResolventDt N T lam hlam p hpt.ne f) := by
  refine (bochnerW1pDerivL_apply _).symm.trans (clm_eq_of_testFunction hpt.ne
    ((bochnerW1pDerivL T p (Lp ℝ p (volume.restrict (Set.univ : Set (Euc N))))).comp
      (wholeSpaceResolventTm N T lam hlam p hpt.ne))
    ((curryCylL N T p).comp (wholeSpaceResolventDt N T lam hlam p hpt.ne)) (fun φ => ?_) f)
  exact (bochnerW1pDerivL_apply _).trans
    ((congrArg bochnerW1pDeriv (wholeSpaceResolventTm_testFunction hlam hp1 hpt φ)).trans
      ((bochnerW1pDeriv_smoothResolventTmMap hlam hpt.ne φ).trans
        (congrArg (curryCylL N T p) (wholeSpaceResolventDt_testFunction hlam hp1 hpt φ)).symm))

theorem valueL_compLpL_wholeSpaceResolventSp {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)) :
    (wkp2ValL (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p).compLpL p
        (volume.restrict (Ioo (0 : ℝ) T))
        (wholeSpaceResolventSp N T lam hlam p hpt.ne f) =
      curryCylL N T p (wholeSpaceResolventCyl N T lam p hpt.ne f) :=
  clm_eq_of_testFunction hpt.ne
    (((wkp2ValL (⊤ : Opens (Euc N)) p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))).comp
      (wholeSpaceResolventSp N T lam hlam p hpt.ne))
    ((curryCylL N T p).comp (wholeSpaceResolventCyl N T lam p hpt.ne))
    (fun φ => (congrArg
      ((wkp2ValL (⊤ : Opens (Euc N)) p).compLpL p (volume.restrict (Ioo (0 : ℝ) T)))
      (wholeSpaceResolventSp_testFunction hlam hp1 hpt φ)).trans
      (valueL_compLpL_smoothResolventSpMap hlam hpt.ne φ)) f

theorem bochnerW1pHasTraceZero_wholeSpaceResolventTm {N : ℕ} {T lam : ℝ} (hT : 0 < T)
    (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)) :
    bochnerW1pHasTraceZero (wholeSpaceResolventTm N T lam hlam p hpt.ne f) 0 :=
  (bochnerW1pTraceZeroL_eq_iff hT).1 <| clm_eq_of_testFunction hpt.ne
    ((bochnerW1pTraceZeroL T hT p (Lp ℝ p (volume.restrict (Set.univ : Set (Euc N))))).comp
      (wholeSpaceResolventTm N T lam hlam p hpt.ne))
    0
    (fun φ => (congrArg (bochnerW1pTraceZeroL T hT p _)
      (wholeSpaceResolventTm_testFunction hlam hp1 hpt φ)).trans
      ((bochnerW1pTraceZeroL_eq_iff hT).2
        (bochnerW1pHasTraceZero_smoothResolventTmMap hT hlam hpt.ne φ))) f

private lemma ae_slice_sub_add_smul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μX : Measure α} {μT : Measure β} {p : ℝ≥0∞} [Fact (1 ≤ p)] (lam : ℝ)
    (A B C : Lp (Lp ℝ p μX) p μT) (fA fB fC : β → α → ℝ)
    (hA : ∀ᵐ t ∂μT, (A t : α → ℝ) =ᵐ[μX] fA t)
    (hB : ∀ᵐ t ∂μT, (B t : α → ℝ) =ᵐ[μX] fB t)
    (hC : ∀ᵐ t ∂μT, (C t : α → ℝ) =ᵐ[μX] fC t) :
    ∀ᵐ t ∂μT, (((A + lam • B - C) t : Lp ℝ p μX) : α → ℝ) =ᵐ[μX]
      fun x => fA t x + lam * fB t x - fC t x := by
  filter_upwards [Lp.coeFn_sub (A + lam • B) C, Lp.coeFn_add A (lam • B), Lp.coeFn_smul lam B,
    hA, hB, hC] with t hsub hadd hsm htA htB htC
  rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, hsm, Pi.smul_apply]
  filter_upwards [Lp.coeFn_sub (A t + lam • B t) (C t), Lp.coeFn_add (A t) (lam • B t),
    Lp.coeFn_smul lam (B t), htA, htB, htC] with x hx1 hx2 hx3 hxa hxb hxc
  rw [hx1, Pi.sub_apply, hx2, Pi.add_apply, hx3, Pi.smul_apply, smul_eq_mul, hxa, hxb, hxc]

private lemma smoothResolvent_pde {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (φ : 𝓓(spaceTimeCylOpen N T, ℝ)) :
    bochnerW1pDeriv (smoothResolventTmMap N T lam hlam p hpt φ) +
        lam • bochnerW1pValue (smoothResolventTmMap N T lam hlam p hpt φ) -
        (wkpWeakLaplacianUnivL N p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
          (smoothResolventSpMap N T lam hlam p hpt φ) =
      curryCylL N T p (TestFunction.ambientToLp p
        (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) φ) := by
  let A := curryCylL N T p (smoothResolventDtMap N T lam hlam p hpt φ)
  let B := curryCylL N T p (wholeSpaceResolventCyl N T lam p hpt
    (TestFunction.ambientToLp p (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T) φ))
  let C := (wkpWeakLaplacianUnivL N p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
    (smoothResolventSpMap N T lam hlam p hpt φ)
  have h1 : bochnerW1pDeriv (smoothResolventTmMap N T lam hlam p hpt φ) = A :=
    bochnerW1pDeriv_smoothResolventTmMap hlam (T := T) (p := p) hpt φ
  have h2 : bochnerW1pValue (smoothResolventTmMap N T lam hlam p hpt φ) = B :=
    bochnerW1pValue_smoothResolventTmMap hlam (T := T) (p := p) hpt φ
  refine (congrArg (· - C) (congrArg₂ (· + ·) h1 (congrArg (lam • ·) h2))).trans ?_
  refine eq_curryCylL_of_ae_slice hpt ?_
  have hA : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (A t : Euc N → ℝ) =ᵐ[volume.restrict (Set.univ : Set (Euc N))]
        fun x => fderiv ℝ (smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ)) (x, t) (0, 1) := by
    filter_upwards [coeFn_curryCylL hpt (smoothResolventDtMap N T lam hlam p hpt φ),
      slice_ae_of_ae_eq_parabolicCylinderMeasure
        (coeFn_smoothResolventDtMap hlam (T := T) (p := p) hpt φ)] with t h1 h2
    exact h1.trans h2
  have hB : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (B t : Euc N → ℝ) =ᵐ[volume.restrict (Set.univ : Set (Euc N))]
        fun x => smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) (x, t) := by
    filter_upwards [coeFn_curryCylL hpt (wholeSpaceResolventCyl N T lam p hpt
        (TestFunction.ambientToLp p (parabolicCylinderMeasure Set.univ T) φ)),
      slice_ae_of_ae_eq_parabolicCylinderMeasure
        (coeFn_wholeSpaceResolventCyl_testFunction hlam hpt φ)] with t h1 h2
    exact h1.trans h2
  have hC : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (C t : Euc N → ℝ) =ᵐ[volume.restrict (Set.univ : Set (Euc N))]
        fun x => Δ (fun y => smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) (y, t)) x :=
    coeFn_wkpWeakLaplacianUnivL_smoothResolventSpMap hlam (T := T) (p := p) hpt φ
  have hcomb := ae_slice_sub_add_smul lam A B C
    (fun t x => fderiv ℝ (smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ)) (x, t) (0, 1))
    (fun t x => smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) (x, t))
    (fun t x => Δ (fun y => smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) (y, t)) x)
    hA hB hC
  have hφ_ae := slice_ae_of_ae_eq_parabolicCylinderMeasure (TestFunction.coeFn_ambientToLp (p := p)
    (ν := parabolicCylinderMeasure (Set.univ : Set (Euc N)) T) φ)
  filter_upwards [hcomb, hφ_ae] with t ht hφt
  filter_upwards [ht, hφt] with x hx hφx
  rw [hx, hφx]
  exact pde_smoothHeatResolvent hlam (φ.contDiff.of_le (by simp)) φ.hasCompactSupport x t

private lemma clm_pde_combo_apply {X B W Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup B] [NormedSpace ℝ B]
    [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D V : B →L[ℝ] Y) (L : W →L[ℝ] Y) (S1 : X →L[ℝ] B) (S2 : X →L[ℝ] W)
    (lam : ℝ) (g : X) :
    ((D.comp S1 + lam • V.comp S1) - L.comp S2) g = D (S1 g) + lam • V (S1 g) - L (S2 g) :=
  rfl

private lemma wholeSpaceResolvent_pde_eval {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (g : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)) :
    ((((bochnerW1pDerivL T p
            (Lp ℝ p (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin N)))))).comp
          (wholeSpaceResolventTm N T lam hlam p hpt) +
        lam • (bochnerW1pValueL T p
            (Lp ℝ p (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin N)))))).comp
          (wholeSpaceResolventTm N T lam hlam p hpt)) -
      ((wkpWeakLaplacianUnivL N p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))).comp
        (wholeSpaceResolventSp N T lam hlam p hpt)) g) =
    bochnerW1pDeriv (wholeSpaceResolventTm N T lam hlam p hpt g) +
      lam • bochnerW1pValue (wholeSpaceResolventTm N T lam hlam p hpt g) -
      (wkpWeakLaplacianUnivL N p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
        (wholeSpaceResolventSp N T lam hlam p hpt g) :=
  (clm_pde_combo_apply
    (bochnerW1pDerivL T p (Lp ℝ p (volume.restrict (Set.univ : Set (Euc N)))))
    (bochnerW1pValueL T p (Lp ℝ p (volume.restrict (Set.univ : Set (Euc N)))))
    ((wkpWeakLaplacianUnivL N p).compLpL p (volume.restrict (Ioo (0 : ℝ) T)))
    (wholeSpaceResolventTm N T lam hlam p hpt)
    (wholeSpaceResolventSp N T lam hlam p hpt) lam g).trans <|
  congrArg
    (· - (wkpWeakLaplacianUnivL N p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
      (wholeSpaceResolventSp N T lam hlam p hpt g))
    (congrArg₂ (· + ·) (bochnerW1pDerivL_apply _)
      (congrArg (lam • ·) (bochnerW1pValueL_apply _)))

/-- Exact parabolic PDE identity `∂_t U_tm + λ U_tm - Δ_w U_sp = f` for ALL `f ∈ L^p`. -/
theorem wholeSpaceResolvent_pde {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)) :
    bochnerW1pDeriv (wholeSpaceResolventTm N T lam hlam p hpt.ne f) +
        lam • bochnerW1pValue (wholeSpaceResolventTm N T lam hlam p hpt.ne f) -
        (wkpWeakLaplacianUnivL N p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
          (wholeSpaceResolventSp N T lam hlam p hpt.ne f) =
      curryCylL N T p f := by
  refine (wholeSpaceResolvent_pde_eval hlam hpt.ne f).symm.trans
    (clm_eq_of_testFunction hpt.ne _ (curryCylL N T p) (fun φ => ?_) f)
  refine (wholeSpaceResolvent_pde_eval hlam hpt.ne _).trans ?_
  exact (congrArg₂ (· - ·)
    (congrArg₂ (· + ·)
      (congrArg bochnerW1pDeriv (wholeSpaceResolventTm_testFunction hlam hp1 hpt φ))
      (congrArg (lam • ·)
        (congrArg bochnerW1pValue (wholeSpaceResolventTm_testFunction hlam hp1 hpt φ))))
    (congrArg ((wkpWeakLaplacianUnivL N p).compLpL p (volume.restrict (Ioo (0 : ℝ) T)))
      (wholeSpaceResolventSp_testFunction hlam hp1 hpt φ))).trans
    (smoothResolvent_pde hlam hpt.ne φ)

end WholeSpaceOperators

/-! ### Section 4: Spatial Orthogonal Equivariance -/

section OrthogonalEquivariance

private lemma measurePreserving_isoCyl {N : ℕ} (O : Euc N ≃ₗᵢ[ℝ] Euc N) (T : ℝ) :
    MeasurePreserving (fun z : Euc N × ℝ => (O z.1, z.2))
      (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T)
      (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T) := by
  rw [parabolicCylinderMeasure_def, Measure.restrict_univ]
  exact O.measurePreserving.prod (MeasurePreserving.id _)

/-- Pullback `f ↦ (x, t) ↦ f (O x, t)` on `L^p(ℝ^N × (0, T))` for an orthogonal map `O`. -/
def compIsoCylL {N : ℕ} (O : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) →L[ℝ]
      Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) :=
  (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := p) ℝ (fun z : Euc N × ℝ => (O z.1, z.2))
    (measurePreserving_isoCyl O T)).toContinuousLinearMap

theorem coeFn_compIsoCylL {N : ℕ}
    (O : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)) :
    (compIsoCylL O T p f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
      =ᵐ[parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T]
      fun z => (f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (O z.1, z.2) := by
  change ((Lp.compMeasurePreserving (fun z : Euc N × ℝ => (O z.1, z.2))
    (measurePreserving_isoCyl O T) f :
      Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T)) : Euc N × ℝ → ℝ)
    =ᵐ[parabolicCylinderMeasure (Set.univ : Set (Euc N)) T] _
  simpa only [Function.comp_def] using
    Lp.coeFn_compMeasurePreserving f (measurePreserving_isoCyl O T)

/-- Spatial orthogonal equivariance `R_λ (f ∘ (O × id)) = (R_λ f) ∘ (O × id)`. -/
theorem wholeSpaceResolventCyl_compIsoCylL {N : ℕ} {T lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (O : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)) :
    wholeSpaceResolventCyl N T lam p hpt (compIsoCylL O T p f) =
      compIsoCylL O T p (wholeSpaceResolventCyl N T lam p hpt f) := by
  refine clm_eq_of_testFunction hpt
    ((wholeSpaceResolventCyl N T lam p hpt).comp (compIsoCylL O T p))
    ((compIsoCylL O T p).comp (wholeSpaceResolventCyl N T lam p hpt)) (fun φ => ?_) f
  let gO : Euc N × ℝ → ℝ := fun z => (φ : Euc N × ℝ → ℝ) (O z.1, z.2)
  have hgO_cont : Continuous gO :=
    φ.continuous.comp ((O.continuous.comp continuous_fst).prodMk continuous_snd)
  have hgO_supp : HasCompactSupport gO :=
    φ.hasCompactSupport.comp_homeomorph (O.toHomeomorph.prodCongr (Homeomorph.refl ℝ))
  have hgO_mem : MemLp gO p (volume : Measure (Euc N × ℝ)) :=
    hgO_cont.memLp_of_hasCompactSupport hgO_supp
  have hext : extZeroCylL N T p (compIsoCylL O T p (TestFunction.ambientToLp p
      (parabolicCylinderMeasure Set.univ T) φ)) = hgO_mem.toLp gO := by
    refine Lp.ext ?_
    have h1 := coeFn_extZeroCylL N T p (compIsoCylL O T p (TestFunction.ambientToLp p
      (parabolicCylinderMeasure Set.univ T) φ))
    have h2 : ∀ᵐ z ∂(volume : Measure (Euc N × ℝ)).restrict (Set.univ ×ˢ Ioo 0 T),
        (compIsoCylL O T p (TestFunction.ambientToLp p
          (parabolicCylinderMeasure Set.univ T) φ) : Euc N × ℝ → ℝ) z = gO z := by
      rw [← parabolicCylinderMeasure_univ_eq_restrict]
      exact (coeFn_compIsoCylL O T p _).trans
        ((measurePreserving_isoCyl O T).quasiMeasurePreserving.ae_eq_comp
          (TestFunction.coeFn_ambientToLp (p := p) φ))
    have h3 : (Set.univ ×ˢ Ioo (0 : ℝ) T).indicator
        (compIsoCylL O T p (TestFunction.ambientToLp p
          (parabolicCylinderMeasure Set.univ T) φ) : Euc N × ℝ → ℝ)
        =ᵐ[volume] (Set.univ ×ˢ Ioo (0 : ℝ) T).indicator gO := by
      rw [ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioo)] at h2
      filter_upwards [h2] with z hz
      by_cases hmem : z ∈ Set.univ ×ˢ Ioo (0 : ℝ) T
      · simp [Set.indicator_of_mem hmem, hz hmem]
      · simp [Set.indicator_of_notMem hmem]
    have h4 : (Set.univ ×ˢ Ioo (0 : ℝ) T).indicator gO = gO := by
      ext ⟨x, t⟩
      by_cases hmem : (x, t) ∈ Set.univ ×ˢ Ioo (0 : ℝ) T
      · simp [Set.indicator_of_mem hmem]
      · simp only [Set.indicator_of_notMem hmem, gO]
        have hnot : (O x, t) ∉ (spaceTimeCylOpen N T : Set (Euc N × ℝ)) := by
          simpa [coe_spaceTimeCylOpen] using hmem
        exact Eq.symm (by_contra fun hne => hnot (φ.tsupport_subset (subset_tsupport _ hne)))
    exact h1.trans (h3.trans (by rw [h4]; exact hgO_mem.coeFn_toLp.symm))
  refine Lp.ext ?_
  have hLHS : (wholeSpaceResolventCyl N T lam p hpt (compIsoCylL O T p
      (TestFunction.ambientToLp p (parabolicCylinderMeasure Set.univ T) φ)) :
      Euc N × ℝ → ℝ) =ᵐ[parabolicCylinderMeasure Set.univ T] smoothHeatResolvent lam gO := by
    rw [wholeSpaceResolventCyl_apply, hext]
    have hc1 := coeFn_restrictCylL N T p
      (convolutionLp (F := ℝ) (p := p) hpt (heatResolventKernel lam) volume (hgO_mem.toLp gO))
    have hc2 := (smoothHeatResolvent_ae_eq_convolutionLp hlam hpt hgO_cont hgO_supp).symm
    have hc2' : (convolutionLp (F := ℝ) (p := p) hpt (heatResolventKernel lam) volume
        (hgO_mem.toLp gO) : Euc N × ℝ → ℝ)
      =ᵐ[parabolicCylinderMeasure Set.univ T] smoothHeatResolvent lam gO := by
      rw [parabolicCylinderMeasure_univ_eq_restrict]
      exact ae_restrict_of_ae hc2
    exact hc1.trans hc2'
  have hRHS : (compIsoCylL O T p (wholeSpaceResolventCyl N T lam p hpt
      (TestFunction.ambientToLp p (parabolicCylinderMeasure Set.univ T) φ)) :
      Euc N × ℝ → ℝ) =ᵐ[parabolicCylinderMeasure Set.univ T]
      fun z => smoothHeatResolvent lam (φ : Euc N × ℝ → ℝ) (O z.1, z.2) :=
    (coeFn_compIsoCylL O T p _).trans
      ((measurePreserving_isoCyl O T).quasiMeasurePreserving.ae_eq_comp
        (coeFn_wholeSpaceResolventCyl_testFunction hlam hpt φ))
  filter_upwards [hLHS, hRHS] with ⟨x, t⟩ h1 h2
  dsimp only [ContinuousLinearMap.comp_apply]
  rw [h1, h2]
  exact smoothHeatResolvent_comp_isometry lam O (φ : Euc N × ℝ → ℝ) x t

end OrthogonalEquivariance

end TauCeti.PDE
