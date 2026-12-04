module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Martingale.Basic

import PaperLib.Probability.Martingale.ConvexComposition
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.CondExp

/-!
# Conditional-Gaussian Walsh BDG and Minkowski `L^{2p}` Space-Time Inequalities

This module develops the conditional-Gaussian Burkholder–Davis–Gundy (BDG) moment inequality for
disjoint time-slab elementary predictable Walsh integrands and the Minkowski `L^{2p}` space-time
integral inequality on `posHalfLineSpaceTimeMeasure.prod μ`:

1. **Joint future independence via Cramér–Wold (`indep_future_vec`)**: for any `t ≥ 0` and
   finitely many future `L²` kernels supported on `{z.1 > t}`, the vector of measurable versions
   of `W (ψ j)` in `EuclideanSpace ℝ (Fin m)` is independent of `ℱ t`, proved via
   `Measure.ext_of_charFun`.
2. **Conditional Gaussian moments on a single time slab**: on `(a, b]` with `0 ≤ a ≤ b ≤ T`,
   for `ℱ a`-measurable bounded `Y j` and `φ j ∈ L²(ℝ)`, conditioning the increment
   `Δ = ∑ j, Y j * W (1_{(a,b]} φ j)` on `ℱ a` yields zero odd conditional moments, even
   conditional moments `(2r - 1)!! V^r`, and an exact binomial moment-increment formula for
   `(M_prev + Δ)^{2p}`.
3. **`K`-independent conditional-Gaussian Walsh BDG (`WalshSlabGrid`)**: telescoping along a grid
   `0 ≤ t_0 ≤ ... ≤ t_K ≤ T`, applying Doob's `L^{2p}` maximal inequality from
   `PaperLib.Probability.Martingale.ConvexComposition`, and absorbing the running maximum via
   Young's inequality gives `𝔼[(J H)^{2p}] ≤ walshBdgConst p * 𝔼[V^p]` with a `K`-independent
   constant `walshBdgConst p > 0`, in both Bochner and `ℝ≥0∞` forms.
4. **Minkowski `L^{2p}` space-time integral inequality**: via `TauCeti.lintegral_Lp_lintegral_le`,
   both `ℝ≥0∞` (`lintegral_spaceTime_sq_pow_le`) and Bochner (`integral_spaceTime_sq_pow_le`)
   forms, plus the combined `WalshSlabGrid.integral_pow_two_mul_le_minkowski`.

## Main declarations

* `ProbabilityTheory.SheCore.indep_future_vec`
* `ProbabilityTheory.SheCore.slabIntegrand`, `ProbabilityTheory.SheCore.slabIncrement`,
  `ProbabilityTheory.SheCore.slabQuadVar`
* `ProbabilityTheory.SheCore.condExp_slabIncrement_two_mul_add_one`,
  `ProbabilityTheory.SheCore.condExp_slabIncrement_two_mul`,
  `ProbabilityTheory.SheCore.integral_add_slabIncrement_pow_two_mul_sub`
* `ProbabilityTheory.SheCore.WalshSlabGrid`, `ProbabilityTheory.SheCore.walshBdgConst`,
  `ProbabilityTheory.SheCore.walshBdgConst_pos`,
  `ProbabilityTheory.SheCore.WalshSlabGrid.integral_pow_two_mul_le`,
  `ProbabilityTheory.SheCore.WalshSlabGrid.lintegral_enorm_pow_two_mul_le`
* `ProbabilityTheory.SheCore.lintegral_spaceTime_sq_pow_le`,
  `ProbabilityTheory.SheCore.integral_spaceTime_sq_pow_le`,
  `ProbabilityTheory.SheCore.WalshSlabGrid.integral_pow_two_mul_le_minkowski`
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal BigOperators RealInnerProductSpace

namespace ProbabilityTheory.SheCore

private lemma integrable_abs_pow_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} {k : ℕ} (hf : MemLp f (k : ℝ≥0∞) μ) :
    Integrable (fun ω ↦ |f ω| ^ k) μ := by
  by_cases hk : k = 0
  · simp [hk]
  · have hk_pos : (0 : ℝ≥0∞) < (k : ℝ≥0∞) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    simpa only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs] using
      (integrable_norm_rpow_iff hf.aestronglyMeasurable hk_pos.ne'
        (ENNReal.natCast_ne_top k)).mpr hf

private lemma integrable_pow_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} {k : ℕ} (hf : MemLp f (k : ℝ≥0∞) μ) :
    Integrable (fun ω ↦ f ω ^ k) μ :=
  (integrable_abs_pow_of_memLp hf).mono' (hf.aestronglyMeasurable.pow k)
    (.of_forall fun ω ↦ by simp [Real.norm_eq_abs])

/-! ### Part A: Joint Future Independence via Cramér–Wold / `Measure.ext_of_charFun` -/

section JointFutureIndep

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Measurable Euclidean vector representative of finitely many white-noise evaluations
`j ↦ W (ψ j)`. -/
noncomputable def futureNoiseVec {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) {m : ℕ} (ψ : Fin m → ℝ × ℝ → ℝ) (ω : Ω) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j ↦ (hW.memLp_two (ψ j)).aestronglyMeasurable.aemeasurable.mk (W (ψ j)) ω

/-- Definitional formula for `futureNoiseVec`. -/
lemma futureNoiseVec_def {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) {m : ℕ} (ψ : Fin m → ℝ × ℝ → ℝ) (ω : Ω) :
    futureNoiseVec hW ψ ω = WithLp.toLp 2 fun j ↦
      (hW.memLp_two (ψ j)).aestronglyMeasurable.aemeasurable.mk (W (ψ j)) ω := rfl

/-- Coordinate evaluation of `futureNoiseVec`. -/
@[simp, grind =] lemma futureNoiseVec_apply {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) {m : ℕ} (ψ : Fin m → ℝ × ℝ → ℝ) (ω : Ω) (j : Fin m) :
    futureNoiseVec hW ψ ω j =
      (hW.memLp_two (ψ j)).aestronglyMeasurable.aemeasurable.mk (W (ψ j)) ω := rfl

lemma measurable_futureNoiseVec {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) {m : ℕ} (ψ : Fin m → ℝ × ℝ → ℝ) :
    Measurable (futureNoiseVec hW ψ) :=
  (WithLp.measurable_toLp 2 (Fin m → ℝ)).comp (Measurable.of_eval fun j ↦
    (hW.memLp_two (ψ j)).aestronglyMeasurable.aemeasurable.measurable_mk)

lemma futureNoiseVec_ae_eq {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) {m : ℕ} (ψ : Fin m → ℝ × ℝ → ℝ) (j : Fin m) :
    (fun ω ↦ futureNoiseVec hW ψ ω j) =ᵐ[μ] W (ψ j) :=
  (hW.memLp_two (ψ j)).aestronglyMeasurable.aemeasurable.ae_eq_mk.symm

private lemma whiteNoise_linear_comb_ae_eq {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) {m : ℕ} (c : Fin m → ℝ) (ψ : Fin m → ℝ × ℝ → ℝ)
    (hψ : ∀ j, MemLp (ψ j) 2 posHalfLineSpaceTimeMeasure) :
    W (∑ j, c j • ψ j) =ᵐ[μ] fun ω ↦ ∑ j, c j * W (ψ j) ω := by
  induction m with
  | zero => simpa [Pi.zero_def] using hW.map_zero
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have h1 := (hψ 0).const_smul (c 0)
    have h2 : MemLp (∑ i : Fin m, c i.succ • ψ i.succ) 2 posHalfLineSpaceTimeMeasure :=
      memLp_finsetSum' Finset.univ fun i _ ↦ (hψ i.succ).const_smul (c i.succ)
    have hadd := hW.map_add (c 0 • ψ 0) (∑ i : Fin m, c i.succ • ψ i.succ) h1 h2
    have hsmul := hW.map_smul (c 0) (ψ 0) (hψ 0)
    have htail := ih (fun i ↦ c i.succ) (fun i ↦ ψ i.succ) (fun i ↦ hψ i.succ)
    filter_upwards [hadd, hsmul, htail] with ω hωadd hωsmul hωtail
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hωadd hωsmul
    rw [Fin.sum_univ_succ, hωadd, hωsmul, hωtail]

/-- **Joint future independence via Cramér–Wold**: for any `t ≥ 0` and finitely many future `L²`
kernels `ψ j` vanishing on `{z.1 ≤ t}`, the Euclidean vector `futureNoiseVec hJ.whiteNoise ψ` is
independent of `ℱ t`. -/
theorem indep_future_vec {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {t : ℝ} (ht : 0 ≤ t) {m : ℕ}
    (ψ : Fin m → ℝ × ℝ → ℝ) (hψ_mem : ∀ j, MemLp (ψ j) 2 posHalfLineSpaceTimeMeasure)
    (hψ_supp : ∀ j (z : ℝ × ℝ), z.1 ≤ t → ψ j z = 0) :
    Indep (MeasurableSpace.comap (futureNoiseVec hJ.whiteNoise ψ) inferInstance) (ℱ t) μ := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let Ξ := futureNoiseVec hJ.whiteNoise ψ
  have hΞ_meas : Measurable Ξ := measurable_futureNoiseVec hJ.whiteNoise ψ
  have h_restrict : ∀ A : Set Ω, MeasurableSet[ℱ t] A →
      (μ.restrict A).map Ξ = (μ A) • (μ.map Ξ) := by
    intro A hA
    have hAΩ : MeasurableSet A := ℱ.le t A hA
    have : IsFiniteMeasure ((μ.restrict A).map Ξ) := inferInstance
    have : IsFiniteMeasure ((μ A) • (μ.map Ξ)) := ⟨by simp [smul_apply]⟩
    refine Measure.ext_of_charFun (funext fun u ↦ ?_)
    have h_inner_ae : (fun ω ↦ ⟪Ξ ω, u⟫) =ᵐ[μ] W (∑ j, u j • ψ j) := by
      have hall := ae_all_iff.mpr fun j ↦ futureNoiseVec_ae_eq hJ.whiteNoise ψ j
      filter_upwards [hall, whiteNoise_linear_comb_ae_eq hJ.whiteNoise u ψ hψ_mem] with ω h1 h2
      rw [h2, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, h1 j]
    have hsum_mem : MemLp (∑ j, u j • ψ j) 2 posHalfLineSpaceTimeMeasure :=
      memLp_finsetSum' Finset.univ fun j _ ↦ (hψ_mem j).const_smul (u j)
    have hsum_supp : ∀ z : ℝ × ℝ, z.1 ≤ t → (∑ j, u j • ψ j) z = 0 := fun z hz ↦ by
      simp [hψ_supp _ z hz]
    have hind := hJ.indep_future t ht (∑ j, u j • ψ j) hsum_mem hsum_supp A hA
    have h_ind_int :
        ∫ ω, ((A.indicator (fun _ ↦ (1 : ℝ)) ω : ℝ) : ℂ) *
            Complex.exp (↑(W (∑ j, u j • ψ j) ω) * Complex.I) ∂μ =
          ((∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ : ℝ) : ℂ) *
            ∫ ω, Complex.exp (↑(W (∑ j, u j • ψ j) ω) * Complex.I) ∂μ := by
      have heq := hind.symm.integral_fun_comp_mul_comp
        (Measurable.indicator measurable_const hAΩ).aemeasurable
        (hJ.whiteNoise.memLp_two _).aestronglyMeasurable.aemeasurable
        Complex.continuous_ofReal.aestronglyMeasurable
        (by fun_prop : AEStronglyMeasurable (fun y : ℝ ↦ Complex.exp (↑y * Complex.I)) _)
      simpa only [integral_complex_ofReal] using heq
    have h_lhs : charFun ((μ.restrict A).map Ξ) u =
        ∫ ω, ((A.indicator (fun _ ↦ (1 : ℝ)) ω : ℝ) : ℂ) *
          Complex.exp (↑(W (∑ j, u j • ψ j) ω) * Complex.I) ∂μ := by
      rw [charFun_apply, integral_map hΞ_meas.aemeasurable (by fun_prop), ← integral_indicator hAΩ]
      refine integral_congr_ae ?_
      filter_upwards [h_inner_ae] with ω hω
      by_cases hωA : ω ∈ A <;> simp [hωA, hω]
    have h_rhs : charFun ((μ A) • (μ.map Ξ)) u =
        ((∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ : ℝ) : ℂ) *
          ∫ ω, Complex.exp (↑(W (∑ j, u j • ψ j) ω) * Complex.I) ∂μ := by
      rw [charFun_apply, integral_smul_measure, integral_map hΞ_meas.aemeasurable (by fun_prop),
        show A.indicator (fun _ ↦ (1 : ℝ)) = A.indicator 1 from rfl,
        integral_indicator_one hAΩ, measureReal_def, Complex.real_smul]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [h_inner_ae] with ω hω; simp [hω]
    rw [h_lhs, h_rhs, h_ind_int]
  rw [Indep_iff]
  rintro S A ⟨B, hB, rfl⟩ hA
  have h1 := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin m)) ↦ ν B) (h_restrict A hA)
  simp only [Measure.map_apply hΞ_meas hB, Measure.restrict_apply (hΞ_meas hB),
    smul_apply, smul_eq_mul, mul_comm (μ A)] at h1
  simpa only [Set.inter_comm] using h1

end JointFutureIndep

/-! ### Part B: Conditional Gaussian Moments on a Single Time Slab -/

section SingleSlabMoments

/-- Single-slab spatial kernel `(s, x) ↦ 1_{(a, b]}(s) φ(x)`. -/
noncomputable def slabKernel (a b : ℝ) (φ : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  if a < z.1 ∧ z.1 ≤ b then φ z.2 else 0

/-- Definitional formula for `slabKernel`. -/
lemma slabKernel_def (a b : ℝ) (φ : ℝ → ℝ) (z : ℝ × ℝ) :
    slabKernel a b φ z = if a < z.1 ∧ z.1 ≤ b then φ z.2 else 0 := rfl

/-- Evaluation of `slabKernel` inside `(a, b]`. -/
@[simp, grind =] lemma slabKernel_of_mem {a b : ℝ} (φ : ℝ → ℝ) {z : ℝ × ℝ}
    (hz : a < z.1 ∧ z.1 ≤ b) : slabKernel a b φ z = φ z.2 := ite_eq_left hz

/-- Vanishing of `slabKernel` outside `(a, b]`. -/
@[simp, grind =] lemma slabKernel_of_notMem {a b : ℝ} (φ : ℝ → ℝ) {z : ℝ × ℝ}
    (hz : ¬ (a < z.1 ∧ z.1 ≤ b)) : slabKernel a b φ z = 0 := ite_eq_right hz

/-- Elementary predictable single-slab Walsh integrand
`(s, x, ω) ↦ 1_{(a, b]}(s) ∑ j, φ_j(x) Y_j(ω)`. -/
noncomputable def slabIntegrand {Ω : Type*} (a b : ℝ) {m : ℕ} (φ : Fin m → ℝ → ℝ)
    (Y : Fin m → Ω → ℝ) (z : ℝ × ℝ) (ω : Ω) : ℝ :=
  if a < z.1 ∧ z.1 ≤ b then ∑ j : Fin m, φ j z.2 * Y j ω else 0

/-- Definitional formula for `slabIntegrand`. -/
lemma slabIntegrand_def {Ω : Type*} (a b : ℝ) {m : ℕ} (φ : Fin m → ℝ → ℝ)
    (Y : Fin m → Ω → ℝ) (z : ℝ × ℝ) (ω : Ω) :
    slabIntegrand a b φ Y z ω =
      if a < z.1 ∧ z.1 ≤ b then ∑ j : Fin m, φ j z.2 * Y j ω else 0 := rfl

/-- Single-slab stochastic increment `∑ j, Y_j(ω) W(1_{(a, b]} φ_j)(ω)`. -/
noncomputable def slabIncrement {Ω : Type*} (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (a b : ℝ) {m : ℕ}
    (φ : Fin m → ℝ → ℝ) (Y : Fin m → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ j : Fin m, Y j ω * W (slabKernel a b (φ j)) ω

/-- Definitional formula for `slabIncrement`. -/
lemma slabIncrement_def {Ω : Type*} (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (a b : ℝ) {m : ℕ}
    (φ : Fin m → ℝ → ℝ) (Y : Fin m → Ω → ℝ) (ω : Ω) :
    slabIncrement W a b φ Y ω = ∑ j : Fin m, Y j ω * W (slabKernel a b (φ j)) ω := rfl

/-- Single-slab conditional quadratic variation `(b - a) ∫_ℝ (∑ j, φ_j(x) Y_j(ω))^2 dx`. -/
noncomputable def slabQuadVar {Ω : Type*} (a b : ℝ) {m : ℕ} (φ : Fin m → ℝ → ℝ)
    (Y : Fin m → Ω → ℝ) (ω : Ω) : ℝ :=
  (b - a) * ∫ x : ℝ, (∑ j : Fin m, φ j x * Y j ω) ^ 2

/-- Definitional formula for `slabQuadVar`. -/
lemma slabQuadVar_def {Ω : Type*} (a b : ℝ) {m : ℕ} (φ : Fin m → ℝ → ℝ)
    (Y : Fin m → Ω → ℝ) (ω : Ω) :
    slabQuadVar a b φ Y ω = (b - a) * ∫ x : ℝ, (∑ j : Fin m, φ j x * Y j ω) ^ 2 := rfl

lemma slabQuadVar_nonneg {Ω : Type*} {a b : ℝ} (hab : a ≤ b) {m : ℕ} (φ : Fin m → ℝ → ℝ)
    (Y : Fin m → Ω → ℝ) (ω : Ω) : 0 ≤ slabQuadVar a b φ Y ω :=
  mul_nonneg (sub_nonneg.mpr hab) (integral_nonneg fun _ ↦ sq_nonneg _)

lemma memLp_slabKernel {a b : ℝ} (ha : 0 ≤ a) {φ : ℝ → ℝ}
    (hφ : MemLp φ 2 (volume : Measure ℝ)) :
    MemLp (slabKernel a b φ) 2 posHalfLineSpaceTimeMeasure := by
  let χ : ℝ → ℝ := (Ioc a b).indicator fun _ ↦ 1
  have hχ_meas : AEStronglyMeasurable χ (volume.restrict (Ioi 0)) :=
    aestronglyMeasurable_const.indicator measurableSet_Ioc
  have hsub : Ioc a b ⊆ Ioi 0 := fun _ hs ↦ ha.trans_lt hs.1
  have hχ_fin : (volume.restrict (Ioi 0)) (Ioc a b) < ∞ := by
    rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_self_of_subset_left hsub,
      Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hχ_two : MemLp χ 2 (volume.restrict (Ioi 0)) :=
    memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet 1 (Or.inr hχ_fin.ne)
  have hprod_meas : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ χ z.1 * φ z.2)
      ((volume.restrict (Ioi 0)).prod (volume : Measure ℝ)) :=
    hχ_meas.comp_fst.mul hφ.aestronglyMeasurable.comp_snd
  have hprod_mem : MemLp (fun z : ℝ × ℝ ↦ χ z.1 * φ z.2) 2 posHalfLineSpaceTimeMeasure := by
    rw [posHalfLineSpaceTimeMeasure_def, memLp_two_iff_integrable_sq hprod_meas]
    simpa [mul_pow] using ((memLp_two_iff_integrable_sq hχ_meas).mp hχ_two).mul_prod
      ((memLp_two_iff_integrable_sq hφ.aestronglyMeasurable).mp hφ)
  refine hprod_mem.ae_eq (.of_forall fun z ↦ ?_)
  by_cases hz : a < z.1 ∧ z.1 ≤ b <;> simp [χ, slabKernel, hz]

private lemma integral_slabKernel_mul {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {φ₁ φ₂ : ℝ → ℝ} :
    ∫ z, slabKernel a b φ₁ z * slabKernel a b φ₂ z ∂posHalfLineSpaceTimeMeasure =
      (b - a) * ∫ x : ℝ, φ₁ x * φ₂ x := by
  have hsub : Ioc a b ⊆ Ioi 0 := fun _ hs ↦ ha.trans_lt hs.1
  have hcongr : (fun z : ℝ × ℝ ↦ slabKernel a b φ₁ z * slabKernel a b φ₂ z) =
      fun z ↦ ((Ioc a b).indicator (fun _ ↦ (1 : ℝ)) z.1) * (φ₁ z.2 * φ₂ z.2) := by
    ext z; by_cases hz : a < z.1 ∧ z.1 ≤ b <;> simp [slabKernel, hz]
  have hprod := integral_prod_mul (μ := volume.restrict (Ioi 0)) (ν := (volume : Measure ℝ))
    ((Ioc a b).indicator fun _ ↦ (1 : ℝ)) (fun x ↦ φ₁ x * φ₂ x)
  rw [hcongr, posHalfLineSpaceTimeMeasure_def, hprod, integral_indicator measurableSet_Ioc,
    setIntegral_const, Measure.real_def, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left hsub, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul, mul_one]

lemma slabQuadVar_eq_integral_sq {Ω : Type*} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {m : ℕ}
    (φ : Fin m → ℝ → ℝ) (Y : Fin m → Ω → ℝ) (ω : Ω) :
    slabQuadVar a b φ Y ω =
      ∫ z, slabIntegrand a b φ Y z ω ^ 2 ∂posHalfLineSpaceTimeMeasure := by
  have hkern := integral_slabKernel_mul (φ₁ := fun x ↦ ∑ j : Fin m, Y j ω * φ j x)
    (φ₂ := fun x ↦ ∑ j : Fin m, Y j ω * φ j x) ha hab
  simp_rw [← sq] at hkern
  rw [slabQuadVar_def, show (fun x : ℝ ↦ (∑ j : Fin m, φ j x * Y j ω) ^ 2) =
      fun x ↦ (∑ j : Fin m, Y j ω * φ j x) ^ 2 from funext fun x ↦ by
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _, ← hkern]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  by_cases hz : a < z.1 ∧ z.1 ≤ b
  · simp only [slabKernel_of_mem _ hz, slabIntegrand_def, ite_eq_left hz]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  · simp [slabKernel_of_notMem _ hz, slabIntegrand_def, ite_eq_right hz]

lemma memLp_slabIntegrand {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {a b : ℝ} (ha : 0 ≤ a) {m : ℕ} (φ : Fin m → ℝ → ℝ)
    (hφ : ∀ j, MemLp (φ j) 2 (volume : Measure ℝ))
    (Y : Fin m → Ω → ℝ) (hY_top : ∀ j, MemLp (Y j) ⊤ μ) :
    MemLp (Function.uncurry (slabIntegrand a b φ Y)) 2 (posHalfLineSpaceTimeMeasure.prod μ) := by
  have hterm : ∀ j : Fin m, MemLp (fun zω : (ℝ × ℝ) × Ω ↦ slabKernel a b (φ j) zω.1 * Y j zω.2)
      2 (posHalfLineSpaceTimeMeasure.prod μ) := fun j ↦ by
    have h1 := (memLp_slabKernel (b := b) ha (hφ j)).comp_fst μ
    have hlt := eLpNormEssSup_le_eLpNorm_top.trans_lt (hY_top j).eLpNorm_lt_top
    have hbound : ∀ᵐ ω ∂μ, ‖Y j ω‖ ≤ (eLpNormEssSup (Y j) μ).toReal := by
      filter_upwards [ae_le_eLpNormEssSup (f := Y j) (μ := μ)] with ω hω
      have hle := (ENNReal.toReal_le_toReal ENNReal.ofReal_lt_top.ne hlt.ne).mpr
        (by simpa [Real.eNorm_eq_ofReal_abs] using hω)
      simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using hle
    exact h1.mul (memLp_top_of_bound (hY_top j).aestronglyMeasurable.comp_snd _
      (Measure.quasiMeasurePreserving_snd.ae hbound))
  refine (memLp_finsetSum Finset.univ fun j _ ↦ hterm j).ae_eq (.of_forall fun ⟨z, ω⟩ ↦ ?_)
  by_cases hz : a < z.1 ∧ z.1 ≤ b <;> simp [Function.uncurry_apply_pair, slabIntegrand_def, hz]

lemma memLp_slabIncrement {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsLineSpaceTimeWhiteNoise μ W) (a b : ℝ) {m : ℕ}
    (φ : Fin m → ℝ → ℝ) (Y : Fin m → Ω → ℝ) (hY : ∀ j, MemLp (Y j) ⊤ μ) (p : ℝ≥0∞)
    (hp : p ≠ ∞) :
    MemLp (slabIncrement W a b φ Y) p μ :=
  memLp_finsetSum Finset.univ fun j _ ↦
    (hY j).mul ((hW.isGaussianProcess.hasGaussianLaw_eval (slabKernel a b (φ j))).memLp hp)

private lemma slabQuadVar_eq_double_sum {Ω : Type*} (a b : ℝ) {m : ℕ} (φ : Fin m → ℝ → ℝ)
    (hφ : ∀ j, MemLp (φ j) 2 (volume : Measure ℝ)) (Y : Fin m → Ω → ℝ) :
    slabQuadVar a b φ Y = fun ω ↦ (b - a) * ∑ j₁ : Fin m, ∑ j₂ : Fin m,
      (Y j₁ ω * Y j₂ ω) * ∫ x : ℝ, φ j₁ x * φ j₂ x := by
  ext ω; rw [slabQuadVar_def]; congr 1
  have hprod : ∀ j₁ j₂ : Fin m, Integrable (fun x : ℝ ↦ φ j₁ x * φ j₂ x) :=
    fun j₁ j₂ ↦ (hφ j₁).integrable_mul (hφ j₂)
  have hpt : (fun x : ℝ ↦ (∑ j : Fin m, φ j x * Y j ω) ^ 2) =
      fun x ↦ ∑ j₁ : Fin m, ∑ j₂ : Fin m, (Y j₁ ω * Y j₂ ω) * (φ j₁ x * φ j₂ x) := by
    ext x; rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring
  rw [hpt, integral_finsetSum _ fun j₁ _ ↦
    integrable_finsetSum _ fun j₂ _ ↦ (hprod j₁ j₂).const_mul _]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [integral_finsetSum _ fun j₂ _ ↦ (hprod j₁ j₂).const_mul _]
  exact Finset.sum_congr rfl fun j₂ _ ↦ integral_const_mul _ _

lemma measurable_slabQuadVar {Ω : Type*} {mΩ₀ : MeasurableSpace Ω}
    (a b : ℝ) {m : ℕ} (φ : Fin m → ℝ → ℝ)
    (hφ : ∀ j, MemLp (φ j) 2 (volume : Measure ℝ))
    (Y : Fin m → Ω → ℝ) (hY : ∀ j, Measurable[mΩ₀] (Y j)) :
    Measurable[mΩ₀] (slabQuadVar a b φ Y) := by
  rw [slabQuadVar_eq_double_sum a b φ hφ Y]
  exact (Finset.measurable_sum Finset.univ fun j₁ _ ↦ Finset.measurable_sum Finset.univ
    fun j₂ _ ↦ ((hY j₁).mul (hY j₂)).mul_const _).const_mul (b - a)

private lemma hasGaussianLaw_linear_comb_slab {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {m : ℕ}
    (φ : Fin m → ℝ → ℝ) (hφ : ∀ j, MemLp (φ j) 2 (volume : Measure ℝ)) (y : Fin m → ℝ) :
    μ.map (fun ω ↦ ∑ j : Fin m, y j * futureNoiseVec hW (fun j ↦ slabKernel a b (φ j)) ω j) =
      gaussianReal 0 ⟨(b - a) * ∫ x : ℝ, (∑ j : Fin m, φ j x * y j) ^ 2,
        mul_nonneg (sub_nonneg.mpr hab) (integral_nonneg fun _ ↦ sq_nonneg _)⟩ := by
  let ψ : Fin m → ℝ × ℝ → ℝ := fun j ↦ slabKernel a b (φ j)
  let Ξ := futureNoiseVec hW ψ
  have hψ_mem : ∀ j, MemLp (ψ j) 2 posHalfLineSpaceTimeMeasure :=
    fun j ↦ memLp_slabKernel ha (hφ j)
  have hsum_mem : MemLp (∑ j, y j • ψ j) 2 posHalfLineSpaceTimeMeasure :=
    memLp_finsetSum' Finset.univ fun j _ ↦ (hψ_mem j).const_smul (y j)
  have hlin_ae : (fun ω ↦ ∑ j : Fin m, y j * Ξ ω j) =ᵐ[μ] W (∑ j, y j • ψ j) := by
    filter_upwards [ae_all_iff.mpr fun j ↦ futureNoiseVec_ae_eq hW ψ j,
      whiteNoise_linear_comb_ae_eq hW y ψ hψ_mem] with ω h1 h2
    rw [h2]; exact Finset.sum_congr rfl fun j _ ↦ by rw [h1 j]
  have hgauss : HasGaussianLaw (fun ω ↦ ∑ j : Fin m, y j * Ξ ω j) μ :=
    (hW.isGaussianProcess.hasGaussianLaw_eval (∑ j, y j • ψ j)).congr hlin_ae.symm
  have hmean : μ[fun ω ↦ ∑ j : Fin m, y j * Ξ ω j] = 0 :=
    (integral_congr_ae hlin_ae).trans (hW.integral_eq_zero _ hsum_mem)
  have hvar : Var[fun ω ↦ ∑ j : Fin m, y j * Ξ ω j; μ] =
      (b - a) * ∫ x : ℝ, (∑ j : Fin m, φ j x * y j) ^ 2 := by
    have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
    rw [variance_eq_sub hgauss.memLp_two, hmean, zero_pow two_ne_zero, sub_zero]
    have hsq_ae : (fun ω ↦ (∑ j : Fin m, y j * Ξ ω j) ^ 2) =ᵐ[μ]
        fun ω ↦ W (∑ j, y j • ψ j) ω * W (∑ j, y j • ψ j) ω := by
      filter_upwards [hlin_ae] with ω hω; rw [hω, sq]
    change (∫ ω, (∑ j : Fin m, y j * Ξ ω j) ^ 2 ∂μ) = _
    rw [integral_congr_ae hsq_ae,
      hW.integral_mul_eq (∑ j, y j • ψ j) (∑ j, y j • ψ j) hsum_mem hsum_mem]
    have hkern : (∑ j, y j • ψ j) = slabKernel a b (fun x ↦ ∑ j, y j * φ j x) := by
      ext z; by_cases hz : a < z.1 ∧ z.1 ≤ b <;> simp [ψ, slabKernel, hz]
    rw [hkern, integral_slabKernel_mul ha hab]
    congr 1; refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change (∑ j, y j * φ j x) * (∑ j, y j * φ j x) = (∑ j, φ j x * y j) ^ 2
    rw [← sq]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hgauss.map_eq_gaussianReal, hmean, hvar]
  congr 1
  rw [Real.toNNReal_of_nonneg
    (mul_nonneg (sub_nonneg.mpr hab) (integral_nonneg fun _ ↦ sq_nonneg _))]
  rfl

private lemma condExp_slabIncrement_pow {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {m : ℕ}
    (φ : Fin m → ℝ → ℝ) (hφ : ∀ j, MemLp (φ j) 2 (volume : Measure ℝ))
    (Y : Fin m → Ω → ℝ) (hY_meas : ∀ j, Measurable[ℱ a] (Y j))
    (hY_top : ∀ j, MemLp (Y j) ⊤ μ) (k : ℕ) :
    μ[fun ω ↦ slabIncrement W a b φ Y ω ^ k | ℱ a] =ᵐ[μ]
      fun ω ↦ ∫ x, x ^ k ∂gaussianReal 0 ⟨slabQuadVar a b φ Y ω,
        slabQuadVar_nonneg hab φ Y ω⟩ := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let ψ : Fin m → ℝ × ℝ → ℝ := fun j ↦ slabKernel a b (φ j)
  let Ξ := futureNoiseVec hJ.whiteNoise ψ
  have hΞ_meas : Measurable Ξ := measurable_futureNoiseVec hJ.whiteNoise ψ
  have hindep := indep_future_vec hJ ha ψ (fun j ↦ memLp_slabKernel ha (hφ j))
    fun j _ hz ↦ slabKernel_of_notMem (φ j) fun h ↦ absurd h.1 (not_lt.mpr hz)
  let X : Ω → (Fin m → ℝ) := fun ω j ↦ Y j ω
  have hX_meas : Measurable[ℱ a] X := @Measurable.of_eval Ω (Fin m) (fun _ ↦ ℝ) (ℱ a)
    (fun _ ↦ inferInstance) _ hY_meas
  let f : (Fin m → ℝ) × EuclideanSpace ℝ (Fin m) → ℝ := fun p ↦ (∑ j : Fin m, p.1 j * p.2 j) ^ k
  have hf_meas : StronglyMeasurable f :=
    (Continuous.pow (continuous_finsetSum Finset.univ fun j _ ↦
      ((continuous_apply j).comp continuous_fst).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).comp continuous_snd)) k).stronglyMeasurable
  have hinc_ae : (fun ω ↦ slabIncrement W a b φ Y ω ^ k) =ᵐ[μ] fun ω ↦ f (X ω, Ξ ω) := by
    filter_upwards [ae_all_iff.mpr fun j ↦ futureNoiseVec_ae_eq hJ.whiteNoise ψ j] with ω hω
    simp only [f, X, slabIncrement_def]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [hω j]
  have hint_inc := integrable_pow_of_memLp
    (memLp_slabIncrement hJ.whiteNoise a b φ Y hY_top k (ENNReal.natCast_ne_top k))
  have hfreeze := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (ℱ.le a) hX_meas hΞ_meas hindep hf_meas (hint_inc.congr hinc_ae)
  refine (condExp_congr_ae hinc_ae).trans (hfreeze.trans (.of_forall fun ω ↦ ?_))
  have hmap_law := hasGaussianLaw_linear_comb_slab hJ.whiteNoise ha hab φ hφ (X ω)
  have hmeas_lin : Measurable (fun v : EuclideanSpace ℝ (Fin m) ↦ ∑ j : Fin m, X ω j * v j) :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).measurable
  change (∫ v, (∑ j : Fin m, X ω j * v j) ^ k ∂(μ.map Ξ)) =
    ∫ x : ℝ, x ^ k ∂gaussianReal 0 ⟨slabQuadVar a b φ Y ω, slabQuadVar_nonneg hab φ Y ω⟩
  have h1 := integral_map (μ := μ) (φ := Ξ)
    (f := fun v : EuclideanSpace ℝ (Fin m) ↦ (∑ j : Fin m, X ω j * v j) ^ k)
    hΞ_meas.aemeasurable
    ((continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul
      (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j)).pow k).aestronglyMeasurable
  have h2 := integral_map (μ := μ) (φ := fun ω_1 ↦ ∑ j : Fin m, X ω j * Ξ ω_1 j)
    (f := fun x : ℝ ↦ x ^ k) (hmeas_lin.comp hΞ_meas).aemeasurable
    (measurable_id.pow_const k).aestronglyMeasurable
  rw [h1, ← h2, hmap_law]; rfl

/-- Odd conditional moments of a single-slab increment vanish a.e. given `ℱ a`. -/
theorem condExp_slabIncrement_two_mul_add_one {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {m : ℕ}
    (φ : Fin m → ℝ → ℝ) (hφ : ∀ j, MemLp (φ j) 2 (volume : Measure ℝ))
    (Y : Fin m → Ω → ℝ) (hY_meas : ∀ j, Measurable[ℱ a] (Y j))
    (hY_top : ∀ j, MemLp (Y j) ⊤ μ) (r : ℕ) :
    μ[fun ω ↦ slabIncrement W a b φ Y ω ^ (2 * r + 1) | ℱ a] =ᵐ[μ] 0 := by
  refine (condExp_slabIncrement_pow hJ ha hab φ hφ Y hY_meas hY_top (2 * r + 1)).trans ?_
  refine .of_forall fun ω ↦ ?_
  let v : ℝ≥0 := ⟨slabQuadVar a b φ Y ω, slabQuadVar_nonneg hab φ Y ω⟩
  have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 v r
  simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal,
    sub_zero] at h
  exact h

/-- Even conditional moments of a single-slab increment equal `(2r - 1)!! V^r` a.e. given `ℱ a`. -/
theorem condExp_slabIncrement_two_mul {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {m : ℕ}
    (φ : Fin m → ℝ → ℝ) (hφ : ∀ j, MemLp (φ j) 2 (volume : Measure ℝ))
    (Y : Fin m → Ω → ℝ) (hY_meas : ∀ j, Measurable[ℱ a] (Y j))
    (hY_top : ∀ j, MemLp (Y j) ⊤ μ) (r : ℕ) :
    μ[fun ω ↦ slabIncrement W a b φ Y ω ^ (2 * r) | ℱ a] =ᵐ[μ]
      fun ω ↦ (Nat.doubleFactorial (2 * r - 1) : ℝ) * slabQuadVar a b φ Y ω ^ r := by
  refine (condExp_slabIncrement_pow hJ ha hab φ hφ Y hY_meas hY_top (2 * r)).trans ?_
  refine .of_forall fun ω ↦ ?_
  have h := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0
    ⟨slabQuadVar a b φ Y ω, slabQuadVar_nonneg hab φ Y ω⟩ r
  simp only [sub_zero] at h
  change (∫ x : ℝ, x ^ (2 * r) ∂gaussianReal 0
    ⟨slabQuadVar a b φ Y ω, slabQuadVar_nonneg hab φ Y ω⟩) = _
  rw [h, mul_comm]; rfl

private lemma integrable_pow_mul_slabIncrement {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsLineSpaceTimeWhiteNoise μ W)
    (a b : ℝ) {m : ℕ} (φ : Fin m → ℝ → ℝ) (Y : Fin m → Ω → ℝ) (hY_top : ∀ j, MemLp (Y j) ⊤ μ)
    {M : Ω → ℝ} {p j k : ℕ} (hM : MemLp M ((2 * p : ℕ) : ℝ≥0∞) μ) (hjk : j + k = 2 * p) :
    Integrable (fun ω ↦ M ω ^ j * slabIncrement W a b φ Y ω ^ k) μ := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  have hΔ := memLp_slabIncrement hW a b φ Y hY_top (2 * p : ℕ) (ENNReal.natCast_ne_top _)
  refine ((integrable_abs_pow_of_memLp hM).add (integrable_abs_pow_of_memLp hΔ)).mono'
    ((hM.aestronglyMeasurable.pow j).mul (hΔ.aestronglyMeasurable.pow k)) (.of_forall fun ω ↦ ?_)
  let u := max |M ω| |slabIncrement W a b φ Y ω|
  have h1 : |M ω| ^ j * |slabIncrement W a b φ Y ω| ^ k ≤ u ^ (2 * p) :=
    (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _)
      (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _) (pow_nonneg (abs_nonneg _) _)
      (pow_nonneg (le_sup_of_le_left (abs_nonneg _)) _)).trans_eq
      (by rw [← pow_add, hjk])
  have h2 : u ^ (2 * p) ≤ |M ω| ^ (2 * p) + |slabIncrement W a b φ Y ω| ^ (2 * p) := by
    rcases le_total |M ω| |slabIncrement W a b φ Y ω| with h | h
    · rw [show u = |slabIncrement W a b φ Y ω| from max_eq_right h]
      exact le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) _)
    · rw [show u = |M ω| from max_eq_left h]
      exact le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _)
  simpa [Real.norm_eq_abs, abs_mul, abs_pow] using h1.trans h2

/-- Exact binomial moment-increment formula for `(M_prev + Δ)^{2p}` on a single time slab,
after conditioning the odd powers away and evaluating even conditional Gaussian moments. -/
theorem integral_add_slabIncrement_pow_two_mul_sub {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {m : ℕ}
    (φ : Fin m → ℝ → ℝ) (hφ : ∀ j, MemLp (φ j) 2 (volume : Measure ℝ))
    (Y : Fin m → Ω → ℝ) (hY_meas : ∀ j, Measurable[ℱ a] (Y j))
    (hY_top : ∀ j, MemLp (Y j) ⊤ μ) {M_prev : Ω → ℝ} (hM_meas : Measurable[ℱ a] M_prev)
    {p : ℕ} (hM_lp : MemLp M_prev ((2 * p : ℕ) : ℝ≥0∞) μ) :
    ∫ ω, (M_prev ω + slabIncrement W a b φ Y ω) ^ (2 * p) ∂μ -
        ∫ ω, M_prev ω ^ (2 * p) ∂μ =
      ∑ r ∈ Finset.Icc 1 p,
        (Nat.choose (2 * p) (2 * r) : ℝ) * (Nat.doubleFactorial (2 * r - 1) : ℝ) *
          ∫ ω, M_prev ω ^ (2 * (p - r)) * slabQuadVar a b φ Y ω ^ r ∂μ := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let Δ := slabIncrement W a b φ Y
  have hexp : (fun ω ↦ (M_prev ω + Δ ω) ^ (2 * p)) = fun ω ↦ ∑ l ∈ Finset.range (2 * p + 1),
      (Nat.choose (2 * p) l : ℝ) * (M_prev ω ^ (2 * p - l) * Δ ω ^ l) := by
    ext ω; rw [add_comm (M_prev ω) (Δ ω), add_pow]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hint_term : ∀ l ∈ Finset.range (2 * p + 1),
      Integrable (fun ω ↦ (Nat.choose (2 * p) l : ℝ) * (M_prev ω ^ (2 * p - l) * Δ ω ^ l)) μ :=
    fun l hl ↦ (integrable_pow_mul_slabIncrement hJ.whiteNoise a b φ Y hY_top hM_lp
      (Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)))).const_mul _
  rw [hexp, integral_finsetSum _ hint_term]
  have hterm_val : ∀ l ∈ Finset.range (2 * p + 1),
      ∫ ω, (Nat.choose (2 * p) l : ℝ) * (M_prev ω ^ (2 * p - l) * Δ ω ^ l) ∂μ =
        if Even l then
          (Nat.choose (2 * p) l : ℝ) * (Nat.doubleFactorial (l - 1) : ℝ) *
            ∫ ω, M_prev ω ^ (2 * p - l) * slabQuadVar a b φ Y ω ^ (l / 2) ∂μ
        else 0 := by
    intro l hl
    have hl_le : l ≤ 2 * p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hprod_int := integrable_pow_mul_slabIncrement hJ.whiteNoise a b φ Y hY_top hM_lp
      (Nat.sub_add_cancel hl_le)
    have hΔl_int := integrable_pow_of_memLp
      (memLp_slabIncrement hJ.whiteNoise a b φ Y hY_top l (ENNReal.natCast_ne_top l))
    have hpull : μ[fun ω ↦ M_prev ω ^ (2 * p - l) * Δ ω ^ l | ℱ a] =ᵐ[μ]
        fun ω ↦ M_prev ω ^ (2 * p - l) * μ[fun ω ↦ Δ ω ^ l | ℱ a] ω :=
      condExp_mul_of_stronglyMeasurable_left
        (hM_meas.pow_const (2 * p - l)).stronglyMeasurable hprod_int hΔl_int
    rw [integral_const_mul, ← integral_condExp (ℱ.le a), integral_congr_ae hpull]
    rcases Nat.even_or_odd l with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · simp only [even_two_mul, ↓reduceIte, show r + r = 2 * r by omega,
        Nat.mul_div_right _ two_pos]
      have hcongr : (fun ω ↦ M_prev ω ^ (2 * p - 2 * r) *
          μ[fun ω ↦ Δ ω ^ (2 * r) | ℱ a] ω) =ᵐ[μ]
          fun ω ↦ (Nat.doubleFactorial (2 * r - 1) : ℝ) *
            (M_prev ω ^ (2 * p - 2 * r) * slabQuadVar a b φ Y ω ^ r) := by
        filter_upwards [condExp_slabIncrement_two_mul hJ ha hab φ hφ Y hY_meas hY_top r] with ω hω
        rw [hω]; ring
      rw [integral_congr_ae hcongr, integral_const_mul, mul_assoc]
    · simp only [Nat.not_even_two_mul_add_one, ↓reduceIte]
      have hcongr : (fun ω ↦ M_prev ω ^ (2 * p - (2 * r + 1)) *
          μ[fun ω ↦ Δ ω ^ (2 * r + 1) | ℱ a] ω) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
        filter_upwards
          [condExp_slabIncrement_two_mul_add_one hJ ha hab φ hφ Y hY_meas hY_top r] with ω hω
        change M_prev ω ^ (2 * p - (2 * r + 1)) *
          μ[fun ω ↦ slabIncrement W a b φ Y ω ^ (2 * r + 1) | ℱ a] ω = 0
        rw [hω]; simp
      rw [integral_congr_ae hcongr, integral_zero, mul_zero]
  rw [Finset.sum_congr rfl hterm_val]
  have h0 : 0 ∈ Finset.range (2 * p + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ _)
  rw [← Finset.add_sum_erase _ _ h0, ite_eq_left Even.zero]
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.zero_sub, Nat.doubleFactorial,
    one_mul, Nat.sub_zero, Nat.zero_div, pow_zero, mul_one]
  have hreidx : ∑ l ∈ (Finset.range (2 * p + 1)).erase 0, (if Even l then
      (Nat.choose (2 * p) l : ℝ) * (Nat.doubleFactorial (l - 1) : ℝ) *
        ∫ ω, M_prev ω ^ (2 * p - l) * slabQuadVar a b φ Y ω ^ (l / 2) ∂μ else 0) =
      ∑ r ∈ Finset.Icc 1 p, (Nat.choose (2 * p) (2 * r) : ℝ) *
        (Nat.doubleFactorial (2 * r - 1) : ℝ) *
          ∫ ω, M_prev ω ^ (2 * (p - r)) * slabQuadVar a b φ Y ω ^ r ∂μ := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij' (fun l _ ↦ l / 2) (fun r _ ↦ 2 * r) ?_ ?_ ?_ ?_ ?_
    · intro l hl; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hl
      rcases hl.2 with ⟨k, rfl⟩; rw [Finset.mem_Icc]; omega
    · intro r hr; simp only [Finset.mem_Icc] at hr
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, even_two_mul r⟩
    · intro l hl; simp only [Finset.mem_filter] at hl; exact Nat.mul_div_cancel' hl.2.two_dvd
    · intro r _; exact Nat.mul_div_right r two_pos
    · intro l hl; simp only [Finset.mem_filter] at hl; rcases hl.2 with ⟨k, rfl⟩
      simp only [show k + k = 2 * k by omega, Nat.mul_div_right _ two_pos,
        show 2 * p - 2 * k = 2 * (p - k) by omega]
  rw [hreidx, add_sub_cancel_left]

end SingleSlabMoments

/-! ### Part C: `K`-Independent Conditional-Gaussian Walsh BDG on Disjoint Time-Slab Grids -/

section WalshSlabGridBdg

/-- Finite disjoint time-slab partition on `(0, T]` carrying `L²(ℝ)` spatial profiles `φ k j`
and bounded `ℱ (t_k)`-measurable coefficients `Y k j`. -/
@[ext]
structure WalshSlabGrid {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℝ mΩ) (μ : Measure Ω) (T : ℝ) where
  /-- Number of time slabs. -/
  K : ℕ
  /-- Monotone grid endpoints `0 ≤ t_0 ≤ ... ≤ t_K ≤ T`. -/
  t : Fin (K + 1) → ℝ
  /-- Initial grid time is nonnegative. -/
  t_nonneg : 0 ≤ t 0
  /-- Grid endpoints are monotone nondecreasing. -/
  t_mono : Monotone t
  /-- Terminal grid time does not exceed `T`. -/
  t_le : t (Fin.last K) ≤ T
  /-- Number of spatial modes on each slab `k`. -/
  m : Fin K → ℕ
  /-- Spatial `L²(ℝ)` profiles on slab `k`. -/
  φ : (k : Fin K) → Fin (m k) → ℝ → ℝ
  /-- Square-integrability of every spatial profile on `ℝ`. -/
  hφ : ∀ k j, MemLp (φ k j) 2 (volume : Measure ℝ)
  /-- `ℱ (t_k)`-adapted random weights on slab `k`. -/
  Y : (k : Fin K) → Fin (m k) → Ω → ℝ
  /-- Predictability measurability at the left endpoint `t_k`. -/
  hY_meas : ∀ k j, Measurable[ℱ (t k.castSucc)] (Y k j)
  /-- Essential boundedness of every random weight. -/
  hY_top : ∀ k j, MemLp (Y k j) ⊤ μ

namespace WalshSlabGrid

section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ mΩ} {μ : Measure Ω} {T : ℝ}

/-- Elementary predictable Walsh integrand represented by the slab grid `g`. -/
noncomputable def integrand (g : WalshSlabGrid ℱ μ T) (z : ℝ × ℝ) (ω : Ω) : ℝ :=
  ∑ k : Fin g.K, slabIntegrand (g.t k.castSucc) (g.t k.succ) (g.φ k) (g.Y k) z ω

/-- Definitional formula for `WalshSlabGrid.integrand`. -/
lemma integrand_def (g : WalshSlabGrid ℱ μ T) (z : ℝ × ℝ) (ω : Ω) :
    g.integrand z ω =
      ∑ k : Fin g.K, slabIntegrand (g.t k.castSucc) (g.t k.succ) (g.φ k) (g.Y k) z ω := rfl

/-- Stochastic increment across the `k`th slab of `g`. -/
noncomputable def increment (g : WalshSlabGrid ℱ μ T)
    (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (k : Fin g.K) (ω : Ω) : ℝ :=
  slabIncrement W (g.t k.castSucc) (g.t k.succ) (g.φ k) (g.Y k) ω

/-- Definitional formula for `WalshSlabGrid.increment`. -/
lemma increment_def (g : WalshSlabGrid ℱ μ T)
    (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (k : Fin g.K) (ω : Ω) :
    g.increment W k ω = slabIncrement W (g.t k.castSucc) (g.t k.succ) (g.φ k) (g.Y k) ω := rfl

/-- Partial sum of slab increments up to step `n` (clamped at `g.K`). -/
noncomputable def partialSum (g : WalshSlabGrid ℱ μ T)
    (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k : Fin g.K, if (k : ℕ) < n then g.increment W k ω else 0

/-- Definitional formula for `WalshSlabGrid.partialSum`. -/
lemma partialSum_def (g : WalshSlabGrid ℱ μ T)
    (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (n : ℕ) (ω : Ω) :
    g.partialSum W n ω = ∑ k : Fin g.K, if (k : ℕ) < n then g.increment W k ω else 0 := rfl

@[simp, grind =] lemma partialSum_zero (g : WalshSlabGrid ℱ μ T)
    (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (ω : Ω) : g.partialSum W 0 ω = 0 := by simp [partialSum]

lemma partialSum_succ_of_lt (g : WalshSlabGrid ℱ μ T)
    (W : (ℝ × ℝ → ℝ) → Ω → ℝ) {n : ℕ} (hn : n < g.K) (ω : Ω) :
    g.partialSum W (n + 1) ω = g.partialSum W n ω + g.increment W ⟨n, hn⟩ ω := by
  simp only [partialSum_def]
  have hinc : g.increment W ⟨n, hn⟩ ω =
      ∑ k : Fin g.K, if k = ⟨n, hn⟩ then g.increment W k ω else 0 := by simp
  rw [hinc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k = ⟨n, hn⟩
  · subst hk; simp
  · have hne : (k : ℕ) ≠ n := fun h ↦ hk (Fin.ext h)
    have hlt : (k : ℕ) < n + 1 ↔ (k : ℕ) < n := by omega
    simp [hk, hlt]

/-- Conditional quadratic variation on the `k`th slab. -/
noncomputable def slabVar (g : WalshSlabGrid ℱ μ T) (k : Fin g.K) (ω : Ω) : ℝ :=
  slabQuadVar (g.t k.castSucc) (g.t k.succ) (g.φ k) (g.Y k) ω

/-- Definitional formula for `WalshSlabGrid.slabVar`. -/
lemma slabVar_def (g : WalshSlabGrid ℱ μ T) (k : Fin g.K) (ω : Ω) :
    g.slabVar k ω = slabQuadVar (g.t k.castSucc) (g.t k.succ) (g.φ k) (g.Y k) ω := rfl

lemma slabVar_nonneg (g : WalshSlabGrid ℱ μ T) (k : Fin g.K) (ω : Ω) : 0 ≤ g.slabVar k ω :=
  slabQuadVar_nonneg (g.t_mono (Fin.castSucc_le_succ k)) (g.φ k) (g.Y k) ω

/-- Total conditional quadratic variation accumulated across all slabs of `g`. -/
noncomputable def quadVar (g : WalshSlabGrid ℱ μ T) (ω : Ω) : ℝ := ∑ k : Fin g.K, g.slabVar k ω

/-- Definitional formula for `WalshSlabGrid.quadVar`. -/
lemma quadVar_def (g : WalshSlabGrid ℱ μ T) (ω : Ω) :
    g.quadVar ω = ∑ k : Fin g.K, g.slabVar k ω := rfl

lemma quadVar_nonneg (g : WalshSlabGrid ℱ μ T) (ω : Ω) : 0 ≤ g.quadVar ω :=
  Finset.sum_nonneg fun k _ ↦ g.slabVar_nonneg k ω

lemma t_nonneg_of_fin (g : WalshSlabGrid ℱ μ T) (i : Fin (g.K + 1)) : 0 ≤ g.t i :=
  g.t_nonneg.trans (g.t_mono (Fin.zero_le i))

lemma t_le_T_of_fin (g : WalshSlabGrid ℱ μ T) (i : Fin (g.K + 1)) : g.t i ≤ T :=
  (g.t_mono (Fin.le_last i)).trans g.t_le

lemma quadVar_eq_integral_sq (g : WalshSlabGrid ℱ μ T) (ω : Ω) :
    g.quadVar ω = ∫ z, g.integrand z ω ^ 2 ∂posHalfLineSpaceTimeMeasure := by
  have hdisj : ∀ k₁ k₂ : Fin g.K, k₁ ≠ k₂ → ∀ z : ℝ × ℝ,
      slabIntegrand (g.t k₁.castSucc) (g.t k₁.succ) (g.φ k₁) (g.Y k₁) z ω *
        slabIntegrand (g.t k₂.castSucc) (g.t k₂.succ) (g.φ k₂) (g.Y k₂) z ω = 0 := by
    intro k₁ k₂ hne z
    by_cases h1 : g.t k₁.castSucc < z.1 ∧ z.1 ≤ g.t k₁.succ
    · have h2 : ¬ (g.t k₂.castSucc < z.1 ∧ z.1 ≤ g.t k₂.succ) := by
        intro h2; rcases lt_or_gt_of_ne hne with hlt | hlt
        · have := g.t_mono (Fin.succ_le_castSucc_iff.mpr hlt); linarith [h1.2, h2.1]
        · have := g.t_mono (Fin.succ_le_castSucc_iff.mpr hlt); linarith [h2.2, h1.1]
      simp [slabIntegrand_def, h1, h2]
    · simp [slabIntegrand_def, h1]
  have hsq : (fun z : ℝ × ℝ ↦ g.integrand z ω ^ 2) = fun z ↦
      ∑ k : Fin g.K, slabIntegrand (g.t k.castSucc) (g.t k.succ) (g.φ k) (g.Y k) z ω ^ 2 := by
    ext z; rw [integrand_def, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.sum_eq_single_of_mem k₁ (Finset.mem_univ k₁) fun k₂ _ hne ↦ hdisj k₁ k₂ hne.symm z,
      sq]
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin g.K)),
      Integrable (fun z ↦ slabIntegrand (g.t k.castSucc) (g.t k.succ) (g.φ k) (g.Y k) z ω ^ 2)
        posHalfLineSpaceTimeMeasure := fun k _ ↦ by
    have hspatial : MemLp (fun x ↦ ∑ j : Fin (g.m k), g.φ k j x * g.Y k j ω) 2 volume :=
      (memLp_finsetSum Finset.univ fun j _ ↦ (g.hφ k j).mul_const (g.Y k j ω)).ae_eq
        (.of_forall fun x ↦ by simp)
    have hf_mem := memLp_slabKernel (b := g.t k.succ) (g.t_nonneg_of_fin k.castSucc) hspatial
    refine ((memLp_two_iff_integrable_sq hf_mem.aestronglyMeasurable).mp hf_mem).congr
      (.of_forall fun z ↦ ?_)
    by_cases hz : g.t k.castSucc < z.1 ∧ z.1 ≤ g.t k.succ <;> simp [slabIntegrand_def, hz]
  rw [hsq, integral_finsetSum _ hint, quadVar_def]
  exact Finset.sum_congr rfl fun k _ ↦ slabQuadVar_eq_integral_sq (g.t_nonneg_of_fin k.castSucc)
    (g.t_mono (Fin.castSucc_le_succ k)) (g.φ k) (g.Y k) ω

private lemma memLp_slabIntegrand_term [IsFiniteMeasure μ] (g : WalshSlabGrid ℱ μ T)
    (k : Fin g.K) (j : Fin (g.m k)) :
    MemLp (fun p : (ℝ × ℝ) × Ω ↦
        if g.t k.castSucc < p.1.1 ∧ p.1.1 ≤ g.t k.succ then g.φ k j p.1.2 * g.Y k j p.2 else 0)
      2 (posHalfLineSpaceTimeMeasure.prod μ) :=
  (memLp_slabIntegrand (b := g.t k.succ) (g.t_nonneg_of_fin k.castSucc)
    (fun _ : Fin 1 ↦ g.φ k j) (fun _ ↦ g.hφ k j)
    (fun _ : Fin 1 ↦ g.Y k j) (fun _ ↦ g.hY_top k j) (μ := μ)).ae_eq
    (.of_forall fun ⟨z, ω⟩ ↦ by simp [Function.uncurry_apply_pair, slabIntegrand_def])

private lemma isPredictable_rect [IsFiniteMeasure μ] (g : WalshSlabGrid ℱ μ T)
    (k : Fin g.K) (j : Fin (g.m k)) :
    IsLinePredictableWalshIntegrand μ ℱ T
      (fun z ω ↦ if g.t k.castSucc < z.1 ∧ z.1 ≤ g.t k.succ then g.φ k j z.2 * g.Y k j ω else 0) :=
  ⟨g.memLp_slabIntegrand_term k j, by
    rw [lineWalshPredictableSubspace_def]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inr
      ⟨g.t k.castSucc, g.t k.succ, g.φ k j, g.Y k j, g.memLp_slabIntegrand_term k j,
        g.t_nonneg_of_fin k.castSucc, g.t_mono (Fin.castSucc_le_succ k), g.t_le_T_of_fin k.succ,
        g.hφ k j, g.hY_meas k j, g.hY_top k j, rfl⟩))⟩

private lemma walsh_integral_finsetSum_ae_eq {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ} (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {ι : Type*} (s : Finset ι) (H : ι → ℝ × ℝ → Ω → ℝ)
    (hH : ∀ i ∈ s, IsLinePredictableWalshIntegrand μ ℱ T (H i)) :
    IsLinePredictableWalshIntegrand μ ℱ T (∑ i ∈ s, H i) ∧
      J (∑ i ∈ s, H i) =ᵐ[μ] fun ω ↦ ∑ i ∈ s, J (H i) ω := by
  classical
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨by simpa using isLinePredictableWalshIntegrand_zero μ ℱ T, ?_⟩
    filter_upwards [hJ.map_zero_ae_eq] with ω hω; simpa using hω
  | cons a s _ ih =>
    rcases hH a (Finset.mem_cons_self a s) with ⟨h1, h1m⟩
    rcases ih (fun i hi ↦ hH i (Finset.mem_cons_of_mem hi)) with ⟨⟨h2, h2m⟩, hsum_ae⟩
    have hadd_lp : MemLp (Function.uncurry (H a + ∑ i ∈ s, H i)) 2
        (posHalfLineSpaceTimeMeasure.prod μ) := by
      have : Function.uncurry (H a + ∑ i ∈ s, H i) =
          Function.uncurry (H a) + Function.uncurry (∑ i ∈ s, H i) := by ext ⟨z, ω⟩; rfl
      rw [this]; exact h1.add h2
    have hadd_pred : IsLinePredictableWalshIntegrand μ ℱ T (H a + ∑ i ∈ s, H i) := by
      refine ⟨hadd_lp, ?_⟩
      have heq : hadd_lp.toLp (Function.uncurry (H a + ∑ i ∈ s, H i)) =
          h1.toLp (Function.uncurry (H a)) + h2.toLp (Function.uncurry (∑ i ∈ s, H i)) := by
        rw [← MemLp.toLp_add h1 h2, Lp.ext_iff]
        filter_upwards [hadd_lp.coeFn_toLp, (h1.add h2).coeFn_toLp] with p hp1 hp2
        exact hp1.trans hp2.symm
      rw [heq]; exact (lineWalshPredictableSubspace μ ℱ T).add_mem h1m h2m
    rw [Finset.sum_cons]
    refine ⟨hadd_pred, ?_⟩
    filter_upwards [hJ.map_add (H a) (∑ i ∈ s, H i) ⟨h1, h1m⟩ ⟨h2, h2m⟩, hsum_ae] with ω hω1 hω2
    simp only [Pi.add_apply] at hω1; rw [hω1, hω2, Finset.sum_cons]

/-- Every slab-grid integrand is a predictable whole-line Walsh integrand on `(0, T] × ℝ`. -/
lemma isPredictable [IsFiniteMeasure μ] (g : WalshSlabGrid ℱ μ T) :
    IsLinePredictableWalshIntegrand μ ℱ T g.integrand := by
  have h_tot_lp : MemLp (Function.uncurry g.integrand) 2 (posHalfLineSpaceTimeMeasure.prod μ) :=
    (memLp_finsetSum Finset.univ fun k _ ↦
      memLp_slabIntegrand (b := g.t k.succ) (g.t_nonneg_of_fin k.castSucc)
        (g.φ k) (g.hφ k) (g.Y k) (g.hY_top k)).ae_eq
      (.of_forall fun ⟨z, ω⟩ ↦ by simp [integrand_def])
  refine ⟨h_tot_lp, ?_⟩
  let innerLp : Fin g.K → Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ) :=
    fun k ↦ ∑ j : Fin (g.m k), (g.memLp_slabIntegrand_term k j).toLp _
  have h_eq : h_tot_lp.toLp (Function.uncurry g.integrand) = ∑ k : Fin g.K, innerLp k := by
    rw [Lp.ext_iff]
    have hcoe_sum : ∀ {ι : Type _} (S : Finset ι)
        (f : ι → Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)),
        (⇑(∑ k ∈ S, f k) : (ℝ × ℝ) × Ω → ℝ) =ᵐ[posHalfLineSpaceTimeMeasure.prod μ]
          fun p ↦ ∑ k ∈ S, f k p := by
      intro ι S f; classical
      induction S using Finset.cons_induction with
      | empty => filter_upwards [Lp.coeFn_zero ℝ 2 _] with p hp; simpa using hp
      | cons a s _ ih =>
        rw [Finset.sum_cons]
        filter_upwards [Lp.coeFn_add (f a) (∑ k ∈ s, f k), ih] with p hp1 hp2
        simp only [Pi.add_apply] at hp1; rw [hp1, hp2, Finset.sum_cons]
    have hall_k : ∀ᵐ p ∂(posHalfLineSpaceTimeMeasure.prod μ), ∀ k : Fin g.K,
        innerLp k p = slabIntegrand (g.t k.castSucc) (g.t k.succ) (g.φ k) (g.Y k) p.1 p.2 := by
      rw [ae_all_iff]; intro k
      filter_upwards
        [hcoe_sum Finset.univ (fun j : Fin (g.m k) ↦ (g.memLp_slabIntegrand_term k j).toLp _),
         ae_all_iff.mpr fun j : Fin (g.m k) ↦ (g.memLp_slabIntegrand_term k j).coeFn_toLp]
        with p hp1 hp2
      rw [hp1]
      by_cases hz : g.t k.castSucc < p.1.1 ∧ p.1.1 ≤ g.t k.succ
      · simp only [slabIntegrand_def, ite_eq_left hz]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hp2 j, ite_eq_left hz]
      · simp only [slabIntegrand_def, ite_eq_right hz]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [hp2 j, ite_eq_right hz]
    filter_upwards [h_tot_lp.coeFn_toLp, hcoe_sum Finset.univ innerLp, hall_k] with p hp1 hp2 hk
    rw [hp1, hp2, Function.uncurry_apply_pair, integrand_def]
    exact Finset.sum_congr rfl fun k _ ↦ (hk k).symm
  rw [h_eq]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.sum_mem _ fun j _ ↦
    (g.isPredictable_rect k j).2

/-- On any slab grid `g`, the Walsh stochastic integral `J g.integrand` equals the terminal
partial sum `g.partialSum W g.K` almost surely. -/
theorem walsh_ae_eq {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ} (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    (g : WalshSlabGrid ℱ μ T) :
    J g.integrand =ᵐ[μ] g.partialSum W g.K := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let Hk : Fin g.K → ℝ × ℝ → Ω → ℝ :=
    fun k ↦ slabIntegrand (g.t k.castSucc) (g.t k.succ) (g.φ k) (g.Y k)
  let Hkj : (k : Fin g.K) → Fin (g.m k) → ℝ × ℝ → Ω → ℝ := fun k j z ω ↦
    if g.t k.castSucc < z.1 ∧ z.1 ≤ g.t k.succ then g.φ k j z.2 * g.Y k j ω else 0
  have hHkj_eq : ∀ k : Fin g.K, Hk k = ∑ j : Fin (g.m k), Hkj k j := fun k ↦ by
    ext z ω; simp only [Hk, Hkj, slabIntegrand_def, Finset.sum_apply]
    by_cases hz : g.t k.castSucc < z.1 ∧ z.1 ≤ g.t k.succ <;> simp [hz]
  have hHk_pred : ∀ k : Fin g.K, IsLinePredictableWalshIntegrand μ ℱ T (Hk k) := fun k ↦ by
    rw [hHkj_eq k]
    exact (walsh_integral_finsetSum_ae_eq hJ Finset.univ (Hkj k)
      fun j _ ↦ g.isPredictable_rect k j).1
  have hHk_ae : ∀ k : Fin g.K, J (Hk k) =ᵐ[μ] g.increment W k := fun k ↦ by
    rw [hHkj_eq k]
    have hsum := (walsh_integral_finsetSum_ae_eq hJ Finset.univ (Hkj k)
      fun j _ ↦ g.isPredictable_rect k j).2
    have hrect := ae_all_iff.mpr fun j : Fin (g.m k) ↦
      hJ.rect_eq (g.t k.castSucc) (g.t k.succ) (g.t_nonneg_of_fin k.castSucc)
        (g.t_mono (Fin.castSucc_le_succ k)) (g.t_le_T_of_fin k.succ) (g.φ k j) (g.hφ k j)
        (g.Y k j) (g.hY_meas k j) (g.hY_top k j)
    filter_upwards [hsum, hrect] with ω hω1 hω2
    rw [hω1, increment_def, slabIncrement_def]
    exact Finset.sum_congr rfl fun j _ ↦ hω2 j
  have h_tot_eq : g.integrand = ∑ k : Fin g.K, Hk k := by ext z ω; simp [integrand_def, Hk]
  have h_tot := (walsh_integral_finsetSum_ae_eq hJ Finset.univ Hk fun k _ ↦ hHk_pred k).2
  filter_upwards [h_tot, ae_all_iff.mpr hHk_ae] with ω hω1 hω2
  rw [h_tot_eq, hω1, partialSum_def]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [k.isLt, hω2 k]

end

end WalshSlabGrid

section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ mΩ} {μ : Measure Ω} {T : ℝ}

/-- Discrete filtration indexed by `ℕ` obtained by clamping the slab-grid filtration at `g.K`. -/
noncomputable def WalshSlabGrid.discreteFiltration (g : WalshSlabGrid ℱ μ T) :
    Filtration ℕ mΩ where
  seq n := ℱ (g.t ⟨min n g.K, Nat.lt_succ_of_le (min_le_right n g.K)⟩)
  mono' _ _ hij := ℱ.mono (g.t_mono (Fin.mk_le_mk.mpr (min_le_min_right g.K hij)))
  le' _ := ℱ.le _

private noncomputable def WalshSlabGrid.measIncrement {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ} (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    (g : WalshSlabGrid ℱ μ T) (k : Fin g.K) (ω : Ω) : ℝ :=
  ∑ j : Fin (g.m k), g.Y k j ω *
    (hJ.causal_past (g.t k.succ) (g.t_nonneg_of_fin k.succ)
      (slabKernel (g.t k.castSucc) (g.t k.succ) (g.φ k j))
      (memLp_slabKernel (g.t_nonneg_of_fin k.castSucc) (g.hφ k j))
      (fun _ hz ↦ slabKernel_of_notMem _ fun h ↦ absurd h.2 (not_le.mpr hz))).choose ω

private lemma WalshSlabGrid.measIncrement_measurable {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ} (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    (g : WalshSlabGrid ℱ μ T) (k : Fin g.K) :
    Measurable[ℱ (g.t k.succ)] (g.measIncrement hJ k) :=
  Finset.measurable_sum Finset.univ fun j _ ↦
    ((g.hY_meas k j).mono (ℱ.mono (g.t_mono (Fin.castSucc_le_succ k))) le_rfl).mul
      (hJ.causal_past (g.t k.succ) (g.t_nonneg_of_fin k.succ)
        (slabKernel (g.t k.castSucc) (g.t k.succ) (g.φ k j))
        (memLp_slabKernel (g.t_nonneg_of_fin k.castSucc) (g.hφ k j))
        (fun _ hz ↦ slabKernel_of_notMem _ fun h ↦ absurd h.2 (not_le.mpr hz))).choose_spec.1

private lemma WalshSlabGrid.measIncrement_ae_eq {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ} (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    (g : WalshSlabGrid ℱ μ T) (k : Fin g.K) :
    g.measIncrement hJ k =ᵐ[μ] g.increment W k := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  filter_upwards [ae_all_iff.mpr fun j : Fin (g.m k) ↦
    (hJ.causal_past (g.t k.succ) (g.t_nonneg_of_fin k.succ)
      (slabKernel (g.t k.castSucc) (g.t k.succ) (g.φ k j))
      (memLp_slabKernel (g.t_nonneg_of_fin k.castSucc) (g.hφ k j))
      (fun _ hz ↦ slabKernel_of_notMem _ fun h ↦ absurd h.2 (not_le.mpr hz))).choose_spec.2.symm]
    with ω hω
  simp only [WalshSlabGrid.measIncrement, WalshSlabGrid.increment_def, slabIncrement_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hω j]

private noncomputable def WalshSlabGrid.measPartialSum {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ} (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    (g : WalshSlabGrid ℱ μ T) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k : Fin g.K, if (k : ℕ) < n then g.measIncrement hJ k ω else 0

private lemma WalshSlabGrid.measPartialSum_measurable {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ} (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    (g : WalshSlabGrid ℱ μ T) (n : ℕ) :
    Measurable[g.discreteFiltration n] (g.measPartialSum hJ n) := by
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  by_cases hk : (k : ℕ) < n
  · simp only [ite_eq_left hk]
    have hle : k.succ ≤ ⟨min n g.K, Nat.lt_succ_of_le (min_le_right n g.K)⟩ := by
      simp [Fin.le_def]; omega
    exact (g.measIncrement_measurable hJ k).mono (ℱ.mono (g.t_mono hle)) le_rfl
  · simp [hk]

private lemma WalshSlabGrid.measPartialSum_ae_eq {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ} (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    (g : WalshSlabGrid ℱ μ T) (n : ℕ) :
    g.measPartialSum hJ n =ᵐ[μ] g.partialSum W n := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  filter_upwards [ae_all_iff.mpr fun k ↦ g.measIncrement_ae_eq hJ k] with ω hω
  simp only [WalshSlabGrid.measPartialSum, WalshSlabGrid.partialSum_def]
  exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : (k : ℕ) < n <;> simp [hk, hω k]

private lemma WalshSlabGrid.measPartialSum_memLp {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ} (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    (g : WalshSlabGrid ℱ μ T) (n : ℕ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (g.measPartialSum hJ n) p μ := by
  have h1 : MemLp (g.partialSum W n) p μ := by
    refine memLp_finsetSum Finset.univ fun k _ ↦ ?_
    by_cases hk : (k : ℕ) < n
    · simp only [ite_eq_left hk, WalshSlabGrid.increment]
      exact memLp_slabIncrement hJ.whiteNoise _ _ _ _ (g.hY_top k) p hp
    · simp [hk]
  exact h1.ae_eq (g.measPartialSum_ae_eq hJ n).symm

private lemma WalshSlabGrid.martingale_measPartialSum {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ} (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    (g : WalshSlabGrid ℱ μ T) :
    Martingale (g.measPartialSum hJ) g.discreteFiltration μ := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  refine martingale_of_condExp_sub_eq_zero_nat
    (fun n ↦ (g.measPartialSum_measurable hJ n).stronglyMeasurable)
    (fun n ↦ (g.measPartialSum_memLp hJ n 1 ENNReal.one_ne_top).integrable le_rfl) fun n ↦ ?_
  by_cases hn : n < g.K
  · have hdiff : (fun ω ↦ g.measPartialSum hJ (n + 1) ω - g.measPartialSum hJ n ω) =ᵐ[μ]
        g.increment W ⟨n, hn⟩ := by
      filter_upwards [g.measPartialSum_ae_eq hJ (n + 1), g.measPartialSum_ae_eq hJ n] with ω h1 h2
      rw [h1, h2, g.partialSum_succ_of_lt W hn ω, add_sub_cancel_left]
    have hcond0 := condExp_slabIncrement_two_mul_add_one hJ
      (g.t_nonneg_of_fin ⟨n, Nat.lt_succ_of_lt hn⟩) (g.t_mono (Fin.castSucc_le_succ ⟨n, hn⟩))
      (g.φ ⟨n, hn⟩) (g.hφ ⟨n, hn⟩) (g.Y ⟨n, hn⟩) (g.hY_meas ⟨n, hn⟩) (g.hY_top ⟨n, hn⟩) 0
    simp only [mul_zero, zero_add, pow_one] at hcond0
    have hfilt : g.discreteFiltration n = ℱ (g.t (⟨n, hn⟩ : Fin g.K).castSucc) := by
      simp [WalshSlabGrid.discreteFiltration, Nat.min_eq_left hn.le]
    rw [hfilt]; exact (condExp_congr_ae hdiff).trans hcond0
  · have hzero : (fun ω ↦ g.measPartialSum hJ (n + 1) ω - g.measPartialSum hJ n ω) = 0 := by
      ext ω; simp only [WalshSlabGrid.measPartialSum, Pi.zero_apply, sub_eq_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h1 : (k : ℕ) < n + 1 := k.isLt.trans_le (Nat.le_succ_of_le (not_lt.mp hn))
      have h2 : (k : ℕ) < n := k.isLt.trans_le (not_lt.mp hn)
      simp [h1, h2]
    change μ[fun ω ↦ g.measPartialSum hJ (n + 1) ω - g.measPartialSum hJ n ω |
      g.discreteFiltration n] =ᵐ[μ] 0
    rw [hzero, condExp_zero]

end

private lemma sum_pow_le_pow_sum_of_nonneg {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) {r : ℕ} (hr : 1 ≤ r) :
    ∑ i ∈ s, a i ^ r ≤ (∑ i ∈ s, a i) ^ r := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [Nat.pos_iff_ne_zero.mp hr]
  | cons x s _ ih =>
    have hx_nn := ha x (Finset.mem_cons_self x s)
    have hs_nn : ∀ i ∈ s, 0 ≤ a i := fun i hi ↦ ha i (Finset.mem_cons_of_mem hi)
    rw [Finset.sum_cons, Finset.sum_cons, add_comm (a x)]
    have h1 := pow_add_pow_le (Finset.sum_nonneg hs_nn) hx_nn (Nat.pos_iff_ne_zero.mp hr)
    linarith [ih hs_nn]

/-- Per-order coefficient in `walshBdgConst`. -/
noncomputable def bdgTermCoeff (p r : ℕ) (D : ℝ) : ℝ :=
  let a : ℝ := (Nat.choose (2 * p) (2 * r) : ℝ) * (Nat.doubleFactorial (2 * r - 1) : ℝ)
  if r < p then
    a ^ ((p : ℝ) / (r : ℝ)) *
      ((2 * (p : ℝ) * D) ^ (((p : ℝ) - (r : ℝ)) / (r : ℝ))) * ((r : ℝ) / (p : ℝ))
  else a

/-- Explicit `K`-independent BDG constant for `L^{2p}` moments of Walsh slab integrals. -/
noncomputable def walshBdgConst (p : ℕ) : ℝ :=
  if p ≤ 1 then 1
  else 2 * ∑ r ∈ Finset.Icc 1 p,
    bdgTermCoeff p r (((2 * p : ℝ) / ((2 * p : ℝ) - 1)) ^ (2 * p : ℝ))

/-- Positivity of the `K`-independent Walsh BDG constant `walshBdgConst p`. -/
theorem walshBdgConst_pos (p : ℕ) : 0 < walshBdgConst p := by
  by_cases hp : p ≤ 1
  · simp [walshBdgConst, hp]
  · simp only [walshBdgConst, bdgTermCoeff, hp, ↓reduceIte]
    refine mul_pos two_pos
      (Finset.sum_pos (fun r hr ↦ ?_) ⟨p, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩)
    simp only [Finset.mem_Icc] at hr
    have ha_pos : 0 < (Nat.choose (2 * p) (2 * r) : ℝ) *
        (Nat.doubleFactorial (2 * r - 1) : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
        (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _))
    have hD_pos : 0 < ((2 * p : ℝ) / ((2 * p : ℝ) - 1)) ^ (2 * p : ℝ) := by
      have : (1 : ℝ) < 2 * p := by exact_mod_cast (by omega : 1 < 2 * p)
      exact Real.rpow_pos_of_pos (div_pos (by positivity) (sub_pos.mpr this)) _
    split_ifs with hlt
    · have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hr.1
      have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
      positivity
    · exact ha_pos

private lemma WalshSlabGrid.integrable_quadVar_pow {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ] {T : ℝ}
    (g : WalshSlabGrid ℱ μ T) (p : ℕ) :
    MemLp g.quadVar p μ ∧ Integrable (fun ω ↦ g.quadVar ω ^ p) μ := by
  have hslab : ∀ k : Fin g.K, MemLp (g.slabVar k) ⊤ μ := fun k ↦ by
    rw [show g.slabVar k = fun ω ↦ (g.t k.succ - g.t k.castSucc) *
        ∑ j₁ : Fin (g.m k), ∑ j₂ : Fin (g.m k),
          (g.Y k j₁ ω * g.Y k j₂ ω) * ∫ x : ℝ, g.φ k j₁ x * g.φ k j₂ x from
      slabQuadVar_eq_double_sum (g.t k.castSucc) (g.t k.succ) (g.φ k) (g.hφ k) (g.Y k)]
    exact (memLp_finsetSum Finset.univ fun j₁ _ ↦ memLp_finsetSum Finset.univ fun j₂ _ ↦
      ((g.hY_top k j₁).mul (g.hY_top k j₂)).mul_const _).const_mul _
  have hq_lp : MemLp g.quadVar (p : ℝ≥0∞) μ :=
    (memLp_finsetSum Finset.univ fun k _ ↦ hslab k).mono_exponent le_top
  refine ⟨hq_lp, (integrable_abs_pow_of_memLp hq_lp).congr (.of_forall fun ω ↦ ?_)⟩
  dsimp only; rw [abs_of_nonneg (g.quadVar_nonneg ω)]

private lemma young_bdg_pointwise {a D M V : ℝ} {p r : ℕ}
    (ha : 0 ≤ a) (hD : 0 < D) (hM : 0 ≤ M) (hV : 0 ≤ V) (hr1 : 1 ≤ r) (hlt : r < p) :
    a * (M ^ (2 * (p - r)) * V ^ r) ≤
      (1 / (2 * (p : ℝ) * D)) * M ^ (2 * p) +
        a ^ ((p : ℝ) / (r : ℝ)) * (2 * (p : ℝ) * D) ^ (((p : ℝ) - (r : ℝ)) / (r : ℝ)) *
          ((r : ℝ) / (p : ℝ)) * V ^ p := by
  let p1 : ℝ := (p : ℝ) / ((p : ℝ) - (r : ℝ))
  let q1 : ℝ := (p : ℝ) / (r : ℝ)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hpr_pos : (0 : ℝ) < (p : ℝ) - (r : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hlt)
  have hpq : p1.HolderConjugate q1 := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [one_lt_div hpr_pos]; linarith, ?_⟩
    dsimp [p1, q1]; field_simp [hp_pos.ne', hpr_pos.ne', hr_pos.ne']; ring
  let eps : ℝ := 1 / (2 * (p : ℝ) * D)
  have heps_pos : 0 < eps := by positivity
  let c : ℝ := (eps * p1) ^ (1 / p1)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (mul_pos heps_pos (one_pos.trans hpq.lt)) _
  have hAB : a * (M ^ (2 * (p - r)) * V ^ r) = (c * M ^ (2 * (p - r))) * ((a / c) * V ^ r) := by
    field_simp [hc_pos.ne']
  have hM_eq : M ^ (2 * (p - r)) = (M ^ (2 * p : ℝ)) ^ (((p : ℝ) - (r : ℝ)) / (p : ℝ)) := by
    rw [← Real.rpow_mul hM, ← Real.rpow_natCast]
    congr 1; rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hlt.le]; field_simp [hp_pos.ne']
  have hV_eq : V ^ r = (V ^ (p : ℝ)) ^ ((r : ℝ) / (p : ℝ)) := by
    rw [← Real.rpow_mul hV, ← Real.rpow_natCast]; congr 1; field_simp [hp_pos.ne']
  have hA_pow : (c * M ^ (2 * (p - r))) ^ p1 / p1 = eps * M ^ (2 * p) := by
    dsimp [c]
    rw [Real.mul_rpow hc_pos.le (pow_nonneg hM _),
      ← Real.rpow_mul (mul_pos heps_pos (one_pos.trans hpq.lt)).le,
      one_div_mul_cancel hpq.ne_zero, Real.rpow_one, hM_eq,
      ← Real.rpow_mul (Real.rpow_nonneg hM _)]
    have hexp : (((p : ℝ) - (r : ℝ)) / (p : ℝ)) * p1 = 1 := by
      dsimp [p1]; field_simp [hp_pos.ne', hpr_pos.ne']
    rw [hexp, Real.rpow_one, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hpq.ne_zero]
  have hB_pow : ((a / c) * V ^ r) ^ q1 / q1 ≤
      a ^ q1 * (2 * (p : ℝ) * D) ^ (((p : ℝ) - (r : ℝ)) / (r : ℝ)) * ((r : ℝ) / (p : ℝ)) *
        V ^ p := by
    dsimp [c]
    rw [Real.mul_rpow (div_nonneg ha hc_pos.le) (pow_nonneg hV _), Real.div_rpow ha hc_pos.le,
      ← Real.rpow_mul (mul_pos heps_pos (one_pos.trans hpq.lt)).le, hV_eq,
      ← Real.rpow_mul (Real.rpow_nonneg hV _)]
    have hexpV : ((r : ℝ) / (p : ℝ)) * q1 = 1 := by dsimp [q1]; field_simp [hp_pos.ne', hr_pos.ne']
    have hexp_eps : (1 / p1) * q1 = ((p : ℝ) - (r : ℝ)) / (r : ℝ) := by
      dsimp [p1, q1]; field_simp [hp_pos.ne', hpr_pos.ne', hr_pos.ne']
    have heps_p1 : (eps * p1)⁻¹ = 2 * (p : ℝ) * D * (((p : ℝ) - (r : ℝ)) / (p : ℝ)) := by
      dsimp [eps, p1]; field_simp [hp_pos.ne', hpr_pos.ne', hD.ne']
    have hinv_q1 : (q1)⁻¹ = (r : ℝ) / (p : ℝ) := by dsimp [q1]; field_simp
    rw [hexpV, Real.rpow_one, Real.rpow_natCast, hexp_eps, div_eq_mul_inv, div_eq_mul_inv,
      ← Real.inv_rpow (mul_pos heps_pos (one_pos.trans hpq.lt)).le, heps_p1, hinv_q1]
    have hle1 : (2 * (p : ℝ) * D * (((p : ℝ) - (r : ℝ)) / (p : ℝ))) ^
        (((p : ℝ) - (r : ℝ)) / (r : ℝ)) ≤
        (2 * (p : ℝ) * D) ^ (((p : ℝ) - (r : ℝ)) / (r : ℝ)) :=
      Real.rpow_le_rpow (by positivity)
        (mul_le_of_le_one_right (by positivity) (by rw [div_le_one hp_pos]; linarith))
        (div_nonneg hpr_pos.le hr_pos.le)
    calc (a ^ q1 * (2 * (p : ℝ) * D * (((p : ℝ) - (r : ℝ)) / (p : ℝ))) ^
            (((p : ℝ) - (r : ℝ)) / (r : ℝ))) * V ^ p * ((r : ℝ) / (p : ℝ))
        ≤ (a ^ q1 * (2 * (p : ℝ) * D) ^ (((p : ℝ) - (r : ℝ)) / (r : ℝ))) * V ^ p *
            ((r : ℝ) / (p : ℝ)) := by gcongr
      _ = a ^ q1 * (2 * (p : ℝ) * D) ^ (((p : ℝ) - (r : ℝ)) / (r : ℝ)) *
            ((r : ℝ) / (p : ℝ)) * V ^ p := by ring
  rw [hAB]
  exact (Real.young_inequality_of_nonneg (mul_nonneg hc_pos.le (pow_nonneg hM _))
    (mul_nonneg (div_nonneg ha hc_pos.le) (pow_nonneg hV _)) hpq).trans
    (add_le_add hA_pow.le hB_pow)

private lemma WalshSlabGrid.integral_partialSum_pow_telescope {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ mΩ} {μ : Measure Ω} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) (g : WalshSlabGrid ℱ μ T)
    {p : ℕ} (hp : 1 ≤ p) :
    ∫ ω, g.measPartialSum hJ g.K ω ^ (2 * p) ∂μ =
      ∑ r ∈ Finset.Icc 1 p,
        (Nat.choose (2 * p) (2 * r) : ℝ) * (Nat.doubleFactorial (2 * r - 1) : ℝ) *
          ∑ k : Fin g.K, ∫ ω, g.measPartialSum hJ k ω ^ (2 * (p - r)) * g.slabVar k ω ^ r ∂μ := by
  let M := g.measPartialSum hJ
  have hstep : ∀ k : ℕ, (hk : k < g.K) →
      ∫ ω, M (k + 1) ω ^ (2 * p) ∂μ - ∫ ω, M k ω ^ (2 * p) ∂μ =
        ∑ r ∈ Finset.Icc 1 p,
          (Nat.choose (2 * p) (2 * r) : ℝ) * (Nat.doubleFactorial (2 * r - 1) : ℝ) *
            ∫ ω, M k ω ^ (2 * (p - r)) * g.slabVar ⟨k, hk⟩ ω ^ r ∂μ := fun k hk ↦ by
    have h1 : (fun ω ↦ M (k + 1) ω ^ (2 * p)) =ᵐ[μ]
        fun ω ↦ (M k ω + g.increment W ⟨k, hk⟩ ω) ^ (2 * p) := by
      filter_upwards [g.measPartialSum_ae_eq hJ (k + 1), g.measPartialSum_ae_eq hJ k] with ω ha1 ha2
      rw [show M (k + 1) ω = g.measPartialSum hJ (k + 1) ω from rfl, ha1,
        show M k ω = g.measPartialSum hJ k ω from rfl, ha2, g.partialSum_succ_of_lt W hk ω]
    rw [integral_congr_ae h1]
    have hfilt : g.discreteFiltration k = ℱ (g.t (⟨k, hk⟩ : Fin g.K).castSucc) := by
      simp [WalshSlabGrid.discreteFiltration, Nat.min_eq_left hk.le]
    exact integral_add_slabIncrement_pow_two_mul_sub hJ
      (g.t_nonneg_of_fin ⟨k, Nat.lt_succ_of_lt hk⟩) (g.t_mono (Fin.castSucc_le_succ ⟨k, hk⟩))
      (g.φ ⟨k, hk⟩) (g.hφ ⟨k, hk⟩) (g.Y ⟨k, hk⟩) (g.hY_meas ⟨k, hk⟩) (g.hY_top ⟨k, hk⟩)
      (hfilt ▸ g.measPartialSum_measurable hJ k)
      (g.measPartialSum_memLp hJ k _ (ENNReal.natCast_ne_top _))
  have hsum_step := Finset.sum_range_sub (fun k ↦ ∫ ω, M k ω ^ (2 * p) ∂μ) g.K
  have hM0 : ∫ ω, M 0 ω ^ (2 * p) ∂μ = 0 := by
    have : (fun ω ↦ M 0 ω ^ (2 * p)) = fun _ ↦ (0 : ℝ) := by
      ext ω; simp [M, WalshSlabGrid.measPartialSum, show (2 * p) ≠ 0 by omega]
    rw [this, integral_zero]
  rw [hM0, sub_zero] at hsum_step
  rw [← hsum_step]
  have hcongr : ∑ k ∈ Finset.range g.K,
      (∫ ω, M (k + 1) ω ^ (2 * p) ∂μ - ∫ ω, M k ω ^ (2 * p) ∂μ) =
      ∑ k ∈ Finset.range g.K, if hk : k < g.K then
        ∑ r ∈ Finset.Icc 1 p,
          (Nat.choose (2 * p) (2 * r) : ℝ) * (Nat.doubleFactorial (2 * r - 1) : ℝ) *
            ∫ ω, M k ω ^ (2 * (p - r)) * g.slabVar ⟨k, hk⟩ ω ^ r ∂μ else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    rw [dite_eq_left hk', hstep k hk']
  rw [hcongr, ← Fin.sum_univ_eq_sum_range (fun k ↦ if hk : k < g.K then
    ∑ r ∈ Finset.Icc 1 p,
      (Nat.choose (2 * p) (2 * r) : ℝ) * (Nat.doubleFactorial (2 * r - 1) : ℝ) *
        ∫ ω, M k ω ^ (2 * (p - r)) * g.slabVar ⟨k, hk⟩ ω ^ r ∂μ else 0) g.K]
  have hfin : (∑ k : Fin g.K, if hk : (k : ℕ) < g.K then
      ∑ r ∈ Finset.Icc 1 p,
        (Nat.choose (2 * p) (2 * r) : ℝ) * (Nat.doubleFactorial (2 * r - 1) : ℝ) *
          ∫ ω, M k ω ^ (2 * (p - r)) * g.slabVar ⟨k, hk⟩ ω ^ r ∂μ else 0) =
      ∑ k : Fin g.K, ∑ r ∈ Finset.Icc 1 p,
        (Nat.choose (2 * p) (2 * r) : ℝ) * (Nat.doubleFactorial (2 * r - 1) : ℝ) *
          ∫ ω, M k ω ^ (2 * (p - r)) * g.slabVar k ω ^ r ∂μ :=
    Finset.sum_congr rfl fun k _ ↦ by rw [dite_eq_left k.isLt, Fin.eta]
  rw [hfin, Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm

/-- **`K`-independent conditional-Gaussian Walsh BDG inequality (`L^{2p}`, Bochner form)** on
arbitrary disjoint time-slab elementary predictable integrands `WalshSlabGrid`. -/
theorem WalshSlabGrid.integral_pow_two_mul_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ mΩ} {μ : Measure Ω} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) (g : WalshSlabGrid ℱ μ T)
    {p : ℕ} (hp : 1 ≤ p) :
    ∫ ω, (J g.integrand ω) ^ (2 * p) ∂μ ≤ walshBdgConst p * ∫ ω, g.quadVar ω ^ p ∂μ := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  by_cases hp1 : p = 1
  · subst hp1; simp only [walshBdgConst, le_rfl, ↓reduceIte, mul_one, pow_one, one_mul]
    rw [(hJ.isometry g.integrand g.isPredictable).2.2]
    rcases g.isPredictable with ⟨hlp, _⟩
    have hprod := integral_prod_symm (fun zω : (ℝ × ℝ) × Ω ↦ Function.uncurry g.integrand zω ^ 2)
      ((memLp_two_iff_integrable_sq hlp.aestronglyMeasurable).mp hlp)
    change (∫ zω : (ℝ × ℝ) × Ω, Function.uncurry g.integrand zω ^ 2
      ∂posHalfLineSpaceTimeMeasure.prod μ) ≤ ∫ ω, g.quadVar ω ∂μ
    rw [hprod]
    exact le_of_eq (integral_congr_ae (.of_forall fun ω ↦ (g.quadVar_eq_integral_sq ω).symm))
  have hnot_le1 : ¬ p ≤ 1 := by omega
  let M : ℕ → Ω → ℝ := g.measPartialSum hJ
  have hM_mart : Martingale M g.discreteFiltration μ := g.martingale_measPartialSum hJ
  let Mstar : Ω → ℝ := partialSups (fun k ω ↦ ‖M k ω‖) g.K
  have hMK_lp : MemLp (M g.K) (ENNReal.ofReal (2 * p : ℝ)) μ := by
    have heq : ENNReal.ofReal (2 * p : ℝ) = ((2 * p : ℕ) : ℝ≥0∞) := by norm_cast
    rw [heq]; exact g.measPartialSum_memLp hJ g.K _ (ENNReal.natCast_ne_top _)
  have hdoob := hM_mart.integral_rpow_partialSups_norm_le
    (by exact_mod_cast (by omega : 1 < 2 * p)) hMK_lp
  have hMstar_lp : MemLp Mstar ((2 * p : ℕ) : ℝ≥0∞) μ :=
    hM_mart.memLp_partialSups_norm (by exact_mod_cast (by omega : 1 ≤ 2 * p))
      (g.measPartialSum_memLp hJ g.K _ (ENNReal.natCast_ne_top _))
  have hMstar_nn : ∀ ω, 0 ≤ Mstar ω := fun ω ↦
    le_trans (norm_nonneg _) (le_partialSups_of_le (fun k ω ↦ ‖M k ω‖) (Nat.zero_le g.K) ω)
  have hMstar_int : Integrable (fun ω ↦ Mstar ω ^ (2 * p)) μ :=
    (integrable_abs_pow_of_memLp hMstar_lp).congr
      (.of_forall fun ω ↦ by dsimp only; rw [abs_of_nonneg (hMstar_nn ω)])
  obtain ⟨hquad_lp, hquad_int⟩ := g.integrable_quadVar_pow p
  let D : ℝ := ((2 * p : ℝ) / ((2 * p : ℝ) - 1)) ^ (2 * p : ℝ)
  have hD_pos : 0 < D := by
    have : (1 : ℝ) < 2 * p := by exact_mod_cast (by omega : 1 < 2 * p)
    exact Real.rpow_pos_of_pos (div_pos (by positivity) (sub_pos.mpr this)) _
  have hr_bound : ∀ r ∈ Finset.Icc 1 p,
      (Nat.choose (2 * p) (2 * r) : ℝ) * (Nat.doubleFactorial (2 * r - 1) : ℝ) *
        ∑ k : Fin g.K, ∫ ω, M k ω ^ (2 * (p - r)) * g.slabVar k ω ^ r ∂μ ≤
        (1 / (2 * (p : ℝ) * D)) * ∫ ω, Mstar ω ^ (2 * p) ∂μ +
          bdgTermCoeff p r D * ∫ ω, g.quadVar ω ^ p ∂μ := by
    intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨hr1, hrp⟩
    let a : ℝ := (Nat.choose (2 * p) (2 * r) : ℝ) * (Nat.doubleFactorial (2 * r - 1) : ℝ)
    have ha_nn : 0 ≤ a := by positivity
    have hdom_int : Integrable (fun ω ↦ Mstar ω ^ (2 * (p - r)) * g.quadVar ω ^ r) μ := by
      refine (hMstar_int.add hquad_int).mono'
        ((hMstar_lp.aestronglyMeasurable.pow _).mul (hquad_lp.aestronglyMeasurable.pow _))
        (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (hMstar_nn ω) _)
        (pow_nonneg (g.quadVar_nonneg ω) _))]
      let u := max (Mstar ω ^ 2) (g.quadVar ω)
      have h1 : Mstar ω ^ (2 * (p - r)) * g.quadVar ω ^ r ≤ u ^ p := by
        rw [pow_mul]
        exact (mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) (le_max_left _ _) _)
          (pow_le_pow_left₀ (g.quadVar_nonneg ω) (le_max_right _ _) _)
          (pow_nonneg (g.quadVar_nonneg ω) _)
          (pow_nonneg (le_sup_of_le_left (sq_nonneg _)) _)).trans_eq
          (by rw [← pow_add, Nat.sub_add_cancel hrp])
      refine h1.trans ?_
      rcases le_total (Mstar ω ^ 2) (g.quadVar ω) with h | h
      · rw [show u = g.quadVar ω from max_eq_right h]
        exact le_add_of_nonneg_left (pow_nonneg (hMstar_nn ω) _)
      · rw [show u = Mstar ω ^ 2 from max_eq_left h, ← pow_mul, mul_comm 2 p]
        exact le_add_of_nonneg_right (pow_nonneg (g.quadVar_nonneg ω) _)
    have hsum_int : ∑ k : Fin g.K, ∫ ω, M k ω ^ (2 * (p - r)) * g.slabVar k ω ^ r ∂μ ≤
        ∫ ω, Mstar ω ^ (2 * (p - r)) * g.quadVar ω ^ r ∂μ := by
      have hterm_int : ∀ k : Fin g.K,
          Integrable (fun ω ↦ M k ω ^ (2 * (p - r)) * g.slabVar k ω ^ r) μ := fun k ↦ by
        refine hdom_int.mono' ?_ (.of_forall fun ω ↦ ?_)
        · exact (((g.measPartialSum_measurable hJ k).mono (g.discreteFiltration.le k) le_rfl
              |>.pow_const _).mul ((measurable_slabQuadVar _ _ (g.φ k) (g.hφ k) (g.Y k)
              fun j ↦ (g.hY_meas k j).mono (ℱ.le _) le_rfl).pow_const _)).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, abs_of_nonneg (g.slabVar_nonneg k ω)]
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _)
              (le_partialSups_of_le (fun j ω ↦ ‖M j ω‖) (Nat.le_of_lt k.isLt) ω) _)
            (pow_le_pow_left₀ (g.slabVar_nonneg k ω)
              (Finset.single_le_sum (fun i _ ↦ g.slabVar_nonneg i ω) (Finset.mem_univ k)) _)
            (pow_nonneg (g.slabVar_nonneg k ω) _) (pow_nonneg (hMstar_nn ω) _)
      rw [← integral_finsetSum Finset.univ fun k _ ↦ hterm_int k]
      refine integral_mono (integrable_finsetSum Finset.univ fun k _ ↦ hterm_int k) hdom_int
        fun ω ↦ ?_
      calc ∑ k : Fin g.K, M k ω ^ (2 * (p - r)) * g.slabVar k ω ^ r
          ≤ ∑ k : Fin g.K, Mstar ω ^ (2 * (p - r)) * g.slabVar k ω ^ r :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
              (by rw [← (even_two_mul (p - r)).pow_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _)
                    (le_partialSups_of_le (fun j ω ↦ ‖M j ω‖) (Nat.le_of_lt k.isLt) ω) _)
              (pow_nonneg (g.slabVar_nonneg k ω) _)
        _ = Mstar ω ^ (2 * (p - r)) * ∑ k : Fin g.K, g.slabVar k ω ^ r :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ Mstar ω ^ (2 * (p - r)) * g.quadVar ω ^ r :=
            mul_le_mul_of_nonneg_left
              (sum_pow_le_pow_sum_of_nonneg Finset.univ (fun k ↦ g.slabVar k ω)
                (fun k _ ↦ g.slabVar_nonneg k ω) hr1)
              (pow_nonneg (hMstar_nn ω) _)
    by_cases hlt : r < p
    · simp only [bdgTermCoeff, hlt, ↓reduceIte]
      refine (mul_le_mul_of_nonneg_left hsum_int ha_nn).trans ?_
      rw [← integral_const_mul]
      refine (integral_mono (hdom_int.const_mul a)
        ((hMstar_int.const_mul _).add (hquad_int.const_mul _)) fun ω ↦
          young_bdg_pointwise ha_nn hD_pos (hMstar_nn ω) (g.quadVar_nonneg ω) hr1 hlt).trans_eq ?_
      change ∫ ω, (1 / (2 * (p : ℝ) * D) * Mstar ω ^ (2 * p) +
          a ^ ((p : ℝ) / (r : ℝ)) * (2 * (p : ℝ) * D) ^ (((p : ℝ) - (r : ℝ)) / (r : ℝ)) *
            ((r : ℝ) / (p : ℝ)) * g.quadVar ω ^ p) ∂μ = _
      rw [integral_add (hMstar_int.const_mul _) (hquad_int.const_mul _),
        integral_const_mul, integral_const_mul]
    · have hr_eq : r = p := by omega
      subst hr_eq
      simp only [bdgTermCoeff, lt_self_iff_false, ↓reduceIte, Nat.sub_self, mul_zero, pow_zero,
        one_mul] at hsum_int ⊢
      exact le_add_of_nonneg_of_le (mul_nonneg (by positivity)
        (integral_nonneg fun ω ↦ pow_nonneg (hMstar_nn ω) _))
        (mul_le_mul_of_nonneg_left hsum_int ha_nn)
  have hMK_eq : ∫ ω, M g.K ω ^ (2 * p) ∂μ = ∫ ω, ‖M g.K ω‖ ^ (2 * p : ℝ) ∂μ := by
    refine integral_congr_ae (.of_forall fun ω ↦ ?_); dsimp only
    rw [← (even_two_mul p).pow_abs, ← Real.norm_eq_abs, ← Real.rpow_natCast,
      Nat.cast_mul, Nat.cast_ofNat]
  have hM_le_const : ∫ ω, M g.K ω ^ (2 * p) ∂μ ≤
      (1 / 2 : ℝ) * ∫ ω, M g.K ω ^ (2 * p) ∂μ +
        (∑ r ∈ Finset.Icc 1 p, bdgTermCoeff p r D) * ∫ ω, g.quadVar ω ^ p ∂μ := by
    calc ∫ ω, M g.K ω ^ (2 * p) ∂μ
        = ∑ r ∈ Finset.Icc 1 p,
            (Nat.choose (2 * p) (2 * r) : ℝ) * (Nat.doubleFactorial (2 * r - 1) : ℝ) *
              ∑ k : Fin g.K, ∫ ω, M k ω ^ (2 * (p - r)) * g.slabVar k ω ^ r ∂μ :=
          g.integral_partialSum_pow_telescope hJ hp
      _ ≤ ∑ r ∈ Finset.Icc 1 p, ((1 / (2 * (p : ℝ) * D)) * ∫ ω, Mstar ω ^ (2 * p) ∂μ +
            bdgTermCoeff p r D * ∫ ω, g.quadVar ω ^ p ∂μ) := Finset.sum_le_sum hr_bound
      _ = (p : ℝ) * ((1 / (2 * (p : ℝ) * D)) * ∫ ω, Mstar ω ^ (2 * p) ∂μ) +
            (∑ r ∈ Finset.Icc 1 p, bdgTermCoeff p r D) * ∫ ω, g.quadVar ω ^ p ∂μ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
            show p + 1 - 1 = p by omega, nsmul_eq_mul, ← Finset.sum_mul]
      _ ≤ (1 / 2 : ℝ) * ∫ ω, M g.K ω ^ (2 * p) ∂μ + _ := by
          refine add_le_add ?_ le_rfl
          have hMstar_rpow : (fun ω ↦ Mstar ω ^ (2 * p)) = fun ω ↦ Mstar ω ^ (2 * p : ℝ) := by
            ext ω; rw [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
          rw [hMstar_rpow, hMK_eq]
          have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          calc (p : ℝ) * ((1 / (2 * (p : ℝ) * D)) * ∫ ω, Mstar ω ^ (2 * p : ℝ) ∂μ)
              = (1 / (2 * D)) * ∫ ω, Mstar ω ^ (2 * p : ℝ) ∂μ := by field_simp [hp0, hD_pos.ne']
            _ ≤ (1 / (2 * D)) * (D * ∫ ω, ‖M g.K ω‖ ^ (2 * p : ℝ) ∂μ) :=
                mul_le_mul_of_nonneg_left hdoob (by positivity)
            _ = (1 / 2 : ℝ) * ∫ ω, ‖M g.K ω‖ ^ (2 * p : ℝ) ∂μ := by field_simp [hD_pos.ne']
  have hJ_ae : (fun ω ↦ (J g.integrand ω) ^ (2 * p)) =ᵐ[μ] fun ω ↦ M g.K ω ^ (2 * p) := by
    filter_upwards [g.walsh_ae_eq hJ, g.measPartialSum_ae_eq hJ g.K] with ω h1 h2; rw [h1, ← h2]
  rw [integral_congr_ae hJ_ae]; simp only [walshBdgConst, hnot_le1, ↓reduceIte]; linarith

/-- **`K`-independent conditional-Gaussian Walsh BDG inequality (`L^{2p}`, `ℝ≥0∞` form)** on
arbitrary disjoint time-slab elementary predictable integrands `WalshSlabGrid`. -/
theorem WalshSlabGrid.lintegral_enorm_pow_two_mul_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ mΩ} {μ : Measure Ω} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) (g : WalshSlabGrid ℱ μ T)
    {p : ℕ} (hp : 1 ≤ p) :
    ∫⁻ ω, ‖J g.integrand ω‖ₑ ^ (2 * p) ∂μ ≤
      ENNReal.ofReal (walshBdgConst p) * ∫⁻ ω, ‖g.quadVar ω‖ₑ ^ p ∂μ := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  have hJ_mem : MemLp (J g.integrand) ((2 * p : ℕ) : ℝ≥0∞) μ :=
    (g.measPartialSum_memLp hJ g.K _ (ENNReal.natCast_ne_top _)).ae_eq (by
      filter_upwards [g.walsh_ae_eq hJ, g.measPartialSum_ae_eq hJ g.K] with ω h1 h2
      exact (h1.trans h2.symm).symm)
  have hJ_int : Integrable (fun ω ↦ (J g.integrand ω) ^ (2 * p)) μ :=
    (integrable_abs_pow_of_memLp hJ_mem).congr (.of_forall fun ω ↦ by
      dsimp only; rw [(even_two_mul p).pow_abs])
  have h1 := ofReal_integral_eq_lintegral_ofReal hJ_int
    (.of_forall fun ω ↦ (even_two_mul p).pow_nonneg _)
  have h2 := ofReal_integral_eq_lintegral_ofReal (g.integrable_quadVar_pow p).2
    (.of_forall fun ω ↦ pow_nonneg (g.quadVar_nonneg ω) _)
  have hlhs_eq : ∫⁻ ω, ‖J g.integrand ω‖ₑ ^ (2 * p) ∂μ =
      ENNReal.ofReal (∫ ω, (J g.integrand ω) ^ (2 * p) ∂μ) := by
    rw [h1]; refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), (even_two_mul p).pow_abs]
  have hrhs_eq : ∫⁻ ω, ‖g.quadVar ω‖ₑ ^ p ∂μ = ENNReal.ofReal (∫ ω, g.quadVar ω ^ p ∂μ) := by
    rw [h2]; refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (g.quadVar_nonneg ω),
      ← ENNReal.ofReal_pow (g.quadVar_nonneg ω)]
  rw [hlhs_eq, hrhs_eq, ← ENNReal.ofReal_mul (walshBdgConst_pos p).le]
  exact ENNReal.ofReal_le_ofReal (g.integral_pow_two_mul_le hJ hp)

end WalshSlabGridBdg

/-! ### Part D: Minkowski `L^{2p}` Space-Time Integral Inequality -/

section MinkowskiSpaceTime

/-- **`ℝ≥0∞` Minkowski `L^{2p}` space-time integral inequality**: for `1 ≤ p` and jointly
a.e.-measurable `H`, the `L^p(μ)` integral of `ω ↦ ∫⁻ z, ‖H z ω‖ₑ ^ 2` is bounded by the `p`-th
power of the space-time integral of `L^{2p}(μ)` norms `z ↦ (∫⁻ ω, ‖H z ω‖ₑ ^ (2p))^{1/(2p)}`. -/
theorem lintegral_spaceTime_sq_pow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SFinite μ] {H : ℝ × ℝ → Ω → ℝ}
    (hH : AEMeasurable (Function.uncurry H) (posHalfLineSpaceTimeMeasure.prod μ))
    {p : ℕ} (hp : 1 ≤ p) :
    ∫⁻ ω, (∫⁻ z, ‖H z ω‖ₑ ^ 2 ∂posHalfLineSpaceTimeMeasure) ^ p ∂μ ≤
      (∫⁻ z, (∫⁻ ω, ‖H z ω‖ₑ ^ (2 * p) ∂μ) ^ (1 / (p : ℝ)) ∂posHalfLineSpaceTimeMeasure) ^ p := by
  let f : Ω → ℝ × ℝ → ℝ≥0∞ := fun ω z ↦ ‖H z ω‖ₑ ^ 2
  have hf_meas : AEMeasurable (Function.uncurry f) (μ.prod posHalfLineSpaceTimeMeasure) := by
    have hswap : AEMeasurable (fun p : Ω × (ℝ × ℝ) ↦ Function.uncurry H p.swap)
        (μ.prod posHalfLineSpaceTimeMeasure) :=
      hH.comp_quasiMeasurePreserving (Measure.measurePreserving_swap).quasiMeasurePreserving
    exact (hswap.eNorm.pow_const 2).congr (.of_forall fun ⟨ω, z⟩ ↦ by simp [f])
  have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
  have hp_real : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hpow := ENNReal.rpow_le_rpow (TauCeti.lintegral_Lp_lintegral_le hf_meas hp_real) hp0.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
  simp only [f, ENNReal.rpow_natCast, ← pow_mul] at hpow
  simpa only [mul_comm p 2] using hpow

/-- **Bochner Minkowski `L^{2p}` space-time integral inequality** on
`posHalfLineSpaceTimeMeasure.prod μ`. -/
theorem integral_spaceTime_sq_pow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SFinite μ] {H : ℝ × ℝ → Ω → ℝ}
    (hH : AEMeasurable (Function.uncurry H) (posHalfLineSpaceTimeMeasure.prod μ))
    {p : ℕ} (hp : 1 ≤ p)
    (h_int_slice : ∀ᵐ ω ∂μ, Integrable (fun z ↦ H z ω ^ 2) posHalfLineSpaceTimeMeasure)
    (h_int_lhs : Integrable (fun ω ↦ (∫ z, H z ω ^ 2 ∂posHalfLineSpaceTimeMeasure) ^ p) μ)
    (h_int_omega : ∀ᵐ z ∂posHalfLineSpaceTimeMeasure, Integrable (fun ω ↦ |H z ω| ^ (2 * p)) μ)
    (h_int_rhs : Integrable (fun z ↦ (∫ ω, |H z ω| ^ (2 * p) ∂μ) ^ (1 / (p : ℝ)))
      posHalfLineSpaceTimeMeasure) :
    ∫ ω, (∫ z, H z ω ^ 2 ∂posHalfLineSpaceTimeMeasure) ^ p ∂μ ≤
      (∫ z, (∫ ω, |H z ω| ^ (2 * p) ∂μ) ^ (1 / (p : ℝ)) ∂posHalfLineSpaceTimeMeasure) ^ p := by
  have hlin := lintegral_spaceTime_sq_pow_le hH hp
  have hlhs_eq : ENNReal.ofReal (∫ ω, (∫ z, H z ω ^ 2 ∂posHalfLineSpaceTimeMeasure) ^ p ∂μ) =
      ∫⁻ ω, (∫⁻ z, ‖H z ω‖ₑ ^ 2 ∂posHalfLineSpaceTimeMeasure) ^ p ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal h_int_lhs
      (.of_forall fun ω ↦ pow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _)]
    refine lintegral_congr_ae (h_int_slice.mono fun ω hω ↦ ?_)
    have hslice := ofReal_integral_eq_lintegral_ofReal hω (.of_forall fun _ ↦ sq_nonneg _)
    dsimp only
    rw [ENNReal.ofReal_pow (integral_nonneg fun _ ↦ sq_nonneg _), hslice]
    congr 1; refine lintegral_congr fun z ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hrhs_eq : ENNReal.ofReal
      ((∫ z, (∫ ω, |H z ω| ^ (2 * p) ∂μ) ^ (1 / (p : ℝ)) ∂posHalfLineSpaceTimeMeasure) ^ p) =
      (∫⁻ z, (∫⁻ ω, ‖H z ω‖ₑ ^ (2 * p) ∂μ) ^ (1 / (p : ℝ)) ∂posHalfLineSpaceTimeMeasure) ^ p := by
    rw [ENNReal.ofReal_pow (integral_nonneg fun _ ↦ Real.rpow_nonneg
        (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _) _),
      ofReal_integral_eq_lintegral_ofReal h_int_rhs (.of_forall fun _ ↦
        Real.rpow_nonneg (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _) _)]
    congr 1; refine lintegral_congr_ae (h_int_omega.mono fun z hz ↦ ?_)
    have hinner := ofReal_integral_eq_lintegral_ofReal hz
      (.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) _)
    have hp0 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    dsimp only
    rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _) hp0,
      hinner]
    congr 1; refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
  rw [← hlhs_eq, ← hrhs_eq] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg (integral_nonneg fun _ ↦
    Real.rpow_nonneg (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _) _) _)).mp hlin

/-- Combined `K`-independent Walsh BDG + Minkowski `L^{2p}` space-time inequality on a
`WalshSlabGrid`. -/
theorem WalshSlabGrid.integral_pow_two_mul_le_minkowski {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ mΩ} {μ : Measure Ω} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) (g : WalshSlabGrid ℱ μ T)
    {p : ℕ} (hp : 1 ≤ p)
    (h_int_omega : ∀ᵐ z ∂posHalfLineSpaceTimeMeasure,
      Integrable (fun ω ↦ |g.integrand z ω| ^ (2 * p)) μ)
    (h_int_rhs : Integrable (fun z ↦ (∫ ω, |g.integrand z ω| ^ (2 * p) ∂μ) ^ (1 / (p : ℝ)))
      posHalfLineSpaceTimeMeasure) :
    ∫ ω, (J g.integrand ω) ^ (2 * p) ∂μ ≤
      walshBdgConst p *
        (∫ z, (∫ ω, |g.integrand z ω| ^ (2 * p) ∂μ) ^ (1 / (p : ℝ))
          ∂posHalfLineSpaceTimeMeasure) ^ p := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  refine (g.integral_pow_two_mul_le hJ hp).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (walshBdgConst_pos p).le
  have hqv : (fun ω ↦ g.quadVar ω ^ p) =
      fun ω ↦ (∫ z, g.integrand z ω ^ 2 ∂posHalfLineSpaceTimeMeasure) ^ p :=
    funext fun ω ↦ by rw [g.quadVar_eq_integral_sq ω]
  rw [hqv]
  rcases g.isPredictable with ⟨h_lp, _⟩
  have h_int_slice := ((memLp_two_iff_integrable_sq h_lp.aestronglyMeasurable).mp h_lp).prod_left_ae
  have h_int_lhs :
      Integrable (fun ω ↦ (∫ z, g.integrand z ω ^ 2 ∂posHalfLineSpaceTimeMeasure) ^ p) μ := by
    rw [← hqv]; exact (g.integrable_quadVar_pow p).2
  exact integral_spaceTime_sq_pow_le h_lp.aestronglyMeasurable.aemeasurable hp
    h_int_slice h_int_lhs h_int_omega h_int_rhs

end MinkowskiSpaceTime

end ProbabilityTheory.SheCore
