module

public import PaperLib.Analysis.LectureErgodicTransformations.Mixing
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Probability.Ergodic.StationaryProcess
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Moments.Covariance

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Constructions.CylinderApproximation
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Spectral Measures and Maruyama–Grenander–Rozanov Ergodicity Sufficiency

Develops Wiener's Cesàro Fourier atom characterization on `AddCircle T`
(`tendsto_cesaro_norm_integral_fourier_sq`,
`nullSingletonClass_iff_tendsto_cesaro_fourier_sq_zero`), spectral measures
(`IsStationaryGaussianProcess`, `HasScalarSpectralMeasure`, `HasSpectralMeasureFamily`,
`spectralMeasureOfDensity`, `hasSpectralMeasureFamily_spectralMeasureOfDensity`) for discrete-time
stationary Gaussian processes, and the sufficiency direction of the Maruyama–Grenander–Rozanov
theorem (`IsStationaryGaussianProcess.isWeaklyMixing_shift_of_forall_nullSingletonClass`,
`IsStationaryGaussianProcess.isErgodicProcess_of_forall_nullSingletonClass`): atomlessness of the
spectral measure family implies weak mixing of the one-sided shift and ergodicity of the process.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace Matrix ComplexOrder

namespace ProbabilityTheory

local instance instGaussianSpectralTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Wiener's Cesàro Fourier Atom Lemma on `AddCircle T` -/

section WienerAtomLemma

private noncomputable def cesaroFourierKernel {T : ℝ} (N : ℕ) (z : AddCircle T) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, fourier (n : ℤ) z

private lemma fourier_natCast_eq_pow {T : ℝ} (n : ℕ) (z : AddCircle T) :
    fourier (n : ℤ) z = (fourier 1 z) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ]

private lemma norm_fourier_apply {T : ℝ} (n : ℤ) (z : AddCircle T) : ‖fourier n z‖ = 1 := by
  rw [fourier_apply]; exact Circle.norm_coe _

private lemma norm_cesaroFourierKernel_le_one {T : ℝ} (N : ℕ) (z : AddCircle T) :
    ‖cesaroFourierKernel N z‖ ≤ 1 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [cesaroFourierKernel]
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [cesaroFourierKernel, norm_mul, norm_inv, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN_pos.le)).trans_eq
      (by simp [inv_mul_cancel₀ hN_pos.ne'])

private lemma fourier_one_eq_one_iff {T : ℝ} [hT : Fact (0 < T)] {z : AddCircle T} :
    fourier 1 z = 1 ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [fourier_coe_apply, Complex.exp_eq_one_iff] at h
  obtain ⟨m, hm⟩ := h
  have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hx : (x : ℂ) = (m : ℂ) * (T : ℂ) :=
    (div_eq_iff (Complex.ofReal_ne_zero.mpr hT.out.ne')).mp <| mul_left_cancel₀ hpiI <| by
      calc (2 * ↑Real.pi * Complex.I) * ((x : ℂ) / (T : ℂ))
          = 2 * ↑Real.pi * Complex.I * (1 : ℤ) * (x : ℂ) / (T : ℂ) := by ring
        _ = (2 * ↑Real.pi * Complex.I) * (m : ℂ) := by rw [hm, mul_comm]
  exact (AddCircle.coe_eq_zero_iff (p := T)).mpr ⟨m, by
    simpa [zsmul_eq_mul] using (congrArg Complex.re hx).symm⟩

private lemma tendsto_cesaroFourierKernel {T : ℝ} [Fact (0 < T)] (z : AddCircle T) :
    Tendsto (fun N : ℕ ↦ cesaroFourierKernel N z) atTop (𝓝 (if z = 0 then 1 else 0)) := by
  split_ifs with hz
  · subst hz; refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with N hN
    simp [cesaroFourierKernel, (Nat.cast_ne_zero.mpr hN : (N : ℂ) ≠ 0)]
  · have hw : fourier 1 z ≠ 1 := mt fourier_one_eq_one_iff.mp hz
    have hsub : 0 < ‖fourier 1 z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
    have hlim : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * (2 / ‖fourier 1 z - 1‖)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
        (2 / ‖fourier 1 z - 1‖)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hlim
    simp_rw [cesaroFourierKernel, fourier_natCast_eq_pow, geom_sum_eq hw]
    rw [norm_mul, norm_inv, Complex.norm_natCast, norm_div]
    refine mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right ((norm_sub_le ((fourier 1 z) ^ N) 1).trans_eq
        (by rw [norm_pow, norm_fourier_apply, one_pow, norm_one]; ring)) hsub.le)
      (by positivity)

private lemma fourier_sub_eq_mul_conj {T : ℝ} (n : ℤ) (x y : AddCircle T) :
    fourier n (x - y) = fourier n x * starRingEnd ℂ (fourier n y) := by
  rw [sub_eq_add_neg, TauCeti.fourier_apply_add, ← fourier_neg]; simp [fourier_apply]

private lemma integrable_fourier_measure {T : ℝ}
    (ν : Measure (AddCircle T)) [IsFiniteMeasure ν] (n : ℤ) :
    Integrable (fun θ : AddCircle T ↦ fourier n θ) ν :=
  Integrable.of_bound (fourier n).continuous.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun θ ↦ (norm_fourier_apply n θ).le)

private lemma cesaro_fourier_sq_eq_prod {T : ℝ}
    (ν : Measure (AddCircle T)) [IsFiniteMeasure ν] (N : ℕ) :
    (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖∫ θ : AddCircle T, fourier (n : ℤ) θ ∂ν‖ ^ 2 =
      ∫ p : AddCircle T × AddCircle T, (cesaroFourierKernel N (p.1 - p.2)).re ∂(ν.prod ν) := by
  have hsub_cont : Continuous (fun p : AddCircle T × AddCircle T ↦ p.1 - p.2) :=
    continuous_fst.sub continuous_snd
  have hint_c : ∀ n : ℤ,
      Integrable (fun p : AddCircle T × AddCircle T ↦ fourier n (p.1 - p.2)) (ν.prod ν) :=
    fun n ↦ Integrable.of_bound ((fourier n).continuous.comp hsub_cont).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ (norm_fourier_apply n _).le)
  have hterm : ∀ n : ℤ, ‖∫ θ : AddCircle T, fourier n θ ∂ν‖ ^ 2 =
      ∫ p : AddCircle T × AddCircle T, (fourier n (p.1 - p.2)).re ∂(ν.prod ν) := fun n ↦ by
    have hprod : ∫ p : AddCircle T × AddCircle T, fourier n (p.1 - p.2) ∂(ν.prod ν) =
        (∫ θ, fourier n θ ∂ν) * starRingEnd ℂ (∫ θ, fourier n θ ∂ν) := by
      simp_rw [fourier_sub_eq_mul_conj]
      rw [integral_prod_mul (f := fun θ ↦ fourier n θ)
        (g := fun φ ↦ starRingEnd ℂ (fourier n φ)), integral_conj]
    have hre := Complex.reCLM.integral_comp_comm (hint_c n)
    simp only [Complex.reCLM_apply, hprod, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hre
    exact hre.symm
  simp_rw [hterm]
  rw [← integral_finsetSum (Finset.range N) (f := fun (n : ℕ) (p : AddCircle T × AddCircle T) ↦
      (fourier (n : ℤ) (p.1 - p.2)).re)
      (fun n _ ↦ Complex.reCLM.integrable_comp (hint_c n)),
    ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
    simp [cesaroFourierKernel, Complex.re_sum])

private lemma diagonal_indicator_integral_prod {T : ℝ}
    (ν : Measure (AddCircle T)) [IsFiniteMeasure ν] :
    Integrable (fun θ : AddCircle T ↦ ν.real {θ}) ν ∧
      (∫ p : AddCircle T × AddCircle T, (if p.1 = p.2 then (1 : ℝ) else 0) ∂(ν.prod ν)) =
        ∫ θ : AddCircle T, ν.real {θ} ∂ν := by
  let f := (Set.diagonal (AddCircle T)).indicator (1 : AddCircle T × AddCircle T → ℝ)
  have hf_int : Integrable f (ν.prod ν) :=
    (integrable_indicator_iff isClosed_diagonal.measurableSet).mpr integrableOn_const
  have hslice : ∀ θ : AddCircle T, (∫ φ : AddCircle T, f (θ, φ) ∂ν) = ν.real {θ} := fun θ ↦ by
    rw [show (fun φ ↦ f (θ, φ)) = ({θ} : Set (AddCircle T)).indicator 1 from by
      ext φ; simp [f, Set.indicator_apply, eq_comm],
      integral_indicator_one (measurableSet_singleton θ)]
  refine ⟨by simpa only [hslice] using hf_int.integral_prod_left, ?_⟩
  simp_rw [show ∀ p : AddCircle T × AddCircle T, (if p.1 = p.2 then (1 : ℝ) else 0) = f p from
    fun p ↦ by simp [f, Set.indicator_apply, Set.mem_diagonal_iff], integral_prod f hf_int, hslice]

/-- **Wiener's Cesàro Fourier identity on `AddCircle T`.** For any period `T > 0` and any finite
Borel measure `ν` on `AddCircle T`, the Cesàro averages of `‖∫ θ, fourier n θ ∂ν‖ ^ 2` converge
to `∫ θ, ν.real {θ} ∂ν`. -/
theorem tendsto_cesaro_norm_integral_fourier_sq {T : ℝ} [Fact (0 < T)]
    (ν : Measure (AddCircle T)) [IsFiniteMeasure ν] :
    Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖∫ θ : AddCircle T, fourier (n : ℤ) θ ∂ν‖ ^ 2)
      atTop (𝓝 (∫ θ : AddCircle T, ν.real {θ} ∂ν)) := by
  simp_rw [cesaro_fourier_sq_eq_prod, ← (diagonal_indicator_integral_prod ν).2]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun N ↦ (by unfold cesaroFourierKernel; fun_prop :
      Continuous fun p : AddCircle T × AddCircle T ↦
        (cesaroFourierKernel N (p.1 - p.2)).re).aestronglyMeasurable)
    (integrable_const 1)
    (fun N ↦ Filter.Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (norm_cesaroFourierKernel_le_one N _))
    (Filter.Eventually.of_forall fun p ↦ ?_)
  have hlim := (Complex.continuous_re.tendsto _).comp (tendsto_cesaroFourierKernel (p.1 - p.2))
  have hcond : (if p.1 - p.2 = 0 then (1 : ℂ) else 0).re = if p.1 = p.2 then (1 : ℝ) else 0 := by
    by_cases hp : p.1 = p.2 <;> simp [hp, sub_eq_zero]
  simpa only [Function.comp_def, hcond] using hlim

/-- **Wiener's atom characterization on `AddCircle T`.** A finite Borel measure `ν` on
`AddCircle T` (`0 < T`) is atomless (`NullSingletonClass ν`) if and only if the Cesàro average of
`‖∫ θ, fourier n θ ∂ν‖ ^ 2` converges to `0`. -/
theorem nullSingletonClass_iff_tendsto_cesaro_fourier_sq_zero {T : ℝ} [Fact (0 < T)]
    (ν : Measure (AddCircle T)) [IsFiniteMeasure ν] :
    NullSingletonClass ν ↔
      Tendsto
        (fun N : ℕ ↦
          (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖∫ θ : AddCircle T, fourier (n : ℤ) θ ∂ν‖ ^ 2)
        atTop (𝓝 0) := by
  have hw := tendsto_cesaro_norm_integral_fourier_sq ν
  refine ⟨fun _ ↦ by simpa [measureReal_def] using hw, fun hzero ↦ ⟨fun θ₀ ↦ ?_⟩⟩
  have hae : (fun θ : AddCircle T ↦ ν.real {θ}) =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ measureReal_nonneg)
      (diagonal_indicator_integral_prod ν).1).mp (tendsto_nhds_unique hw hzero)
  by_contra hne
  exact hne (measure_mono_null (Set.singleton_subset_iff.mpr <| show ν.real {θ₀} ≠ 0 from by
    rw [measureReal_def, ENNReal.toReal_ne_zero]; exact ⟨hne, measure_ne_top ν {θ₀}⟩)
    (ae_iff.mp hae))

private lemma integral_fourier_haarAddCircle_eq {T : ℝ} [Fact (0 < T)] (m : ℤ) :
    (∫ θ : AddCircle T, fourier m θ ∂AddCircle.haarAddCircle) = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm; simp
  · have hshift := integral_add_right_eq_self
      (μ := (AddCircle.haarAddCircle : Measure (AddCircle T)))
      (fun θ : AddCircle T ↦ fourier m θ) ((T / 2 / m : ℝ) : AddCircle T)
    simp_rw [fourier_add_half_inv_index hm Fact.out, integral_neg] at hshift
    exact CharZero.eq_neg_self_iff.mp hshift.symm

/-- Normalized Haar probability measure `AddCircle.haarAddCircle` on `AddCircle T` (`0 < T`) is
atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_haarAddCircle {T : ℝ} [Fact (0 < T)] :
    NullSingletonClass (AddCircle.haarAddCircle : Measure (AddCircle T)) := by
  rw [nullSingletonClass_iff_tendsto_cesaro_fourier_sq_zero]
  refine squeeze_zero
    (fun N ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (fun N ↦ ?_) (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
    have htail : (∑ m ∈ Finset.range k,
        ‖∫ θ : AddCircle T, fourier ((m + 1 : ℕ) : ℤ) θ ∂AddCircle.haarAddCircle‖ ^ 2) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by
        rw [integral_fourier_haarAddCircle_eq, ite_eq_right_iff.mpr (by omega), norm_zero, sq,
          mul_zero]
    rw [Finset.sum_range_succ', htail, zero_add, Nat.cast_zero, integral_fourier_haarAddCircle_eq]
    simp

/-- Any measure on `AddCircle T` (`0 < T`) defined as `AddCircle.haarAddCircle.withDensity f` is
atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_withDensity_haarAddCircle {T : ℝ} [Fact (0 < T)]
    (f : AddCircle T → ℝ≥0∞) :
    NullSingletonClass ((AddCircle.haarAddCircle : Measure (AddCircle T)).withDensity f) := by
  have _ : NullSingletonClass (AddCircle.haarAddCircle : Measure (AddCircle T)) :=
    nullSingletonClass_haarAddCircle
  refine ⟨fun θ₀ ↦ ?_⟩
  rw [withDensity_apply _ (measurableSet_singleton θ₀), Measure.restrict_singleton',
    lintegral_zero_measure]

end WienerAtomLemma

/-! ### 2. Stationary Gaussian Processes and Spectral Measures -/

section StationaryGaussianDefs

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [TopologicalSpace E]
  [AddCommMonoid E] [Module ℝ E]

/-- A discrete-time stochastic process `Y : ℕ → Ω → E` is a *stationary Gaussian process* under `P`
if it is both a Gaussian process (`IsGaussianProcess Y P`) and strictly stationary
(`IsStationaryProcess Y P`). -/
def IsStationaryGaussianProcess (Y : ℕ → Ω → E) (P : Measure Ω := by volume_tac) : Prop :=
  IsGaussianProcess Y P ∧ IsStationaryProcess Y P

/-- Definitional expansion of `IsStationaryGaussianProcess`. -/
lemma isStationaryGaussianProcess_def (Y : ℕ → Ω → E) (P : Measure Ω) :
    IsStationaryGaussianProcess Y P = (IsGaussianProcess Y P ∧ IsStationaryProcess Y P) := by rfl

/-- Characterization of `IsStationaryGaussianProcess` as `IsGaussianProcess ∧ IsStationaryProcess`.
-/
@[simp, grind =]
lemma isStationaryGaussianProcess_iff {Y : ℕ → Ω → E} {P : Measure Ω} :
    IsStationaryGaussianProcess Y P ↔ IsGaussianProcess Y P ∧ IsStationaryProcess Y P := by rfl

/-- Every stationary Gaussian process is a Gaussian process. -/
lemma IsStationaryGaussianProcess.isGaussianProcess {Y : ℕ → Ω → E} {P : Measure Ω}
    (h : IsStationaryGaussianProcess Y P) : IsGaussianProcess Y P := h.1

/-- Every stationary Gaussian process is strictly stationary. -/
lemma IsStationaryGaussianProcess.isStationaryProcess {Y : ℕ → Ω → E} {P : Measure Ω}
    (h : IsStationaryGaussianProcess Y P) : IsStationaryProcess Y P := h.2

/-- The underlying measure `P` of a stationary Gaussian process is a probability measure. -/
lemma IsStationaryGaussianProcess.isProbabilityMeasure {Y : ℕ → Ω → E} {P : Measure Ω}
    (h : IsStationaryGaussianProcess Y P) : IsProbabilityMeasure P := h.1.isProbabilityMeasure

/-- Coordinatewise `P`-almost everywhere measurability of a stationary Gaussian process. -/
lemma IsStationaryGaussianProcess.aemeasurable {Y : ℕ → Ω → E} {P : Measure Ω}
    (h : IsStationaryGaussianProcess Y P) (n : ℕ) : AEMeasurable (Y n) P := h.2.aemeasurable n

end StationaryGaussianDefs

section SpectralMeasureDefs

/-- Finite-tuple pushforward characterization of `IsStationaryGaussianProcess` on second-countable
normed spaces. -/
theorem isStationaryGaussianProcess_iff_forall_isGaussian_map {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {Y : ℕ → Ω → E} {P : Measure Ω} :
    IsStationaryGaussianProcess Y P ↔
      IsProbabilityMeasure P ∧ IsStationaryProcess Y P ∧
        ∀ (k : ℕ) (t : Fin k → ℕ), IsGaussian (P.map (fun ω (j : Fin k) ↦ Y (t j) ω)) := by
  constructor
  · intro h; refine ⟨h.isProbabilityMeasure, h.isStationaryProcess, fun k t ↦ ?_⟩
    let L : (Finset.univ.image t → E) →L[ℝ] (Fin k → E) := ContinuousLinearMap.pi fun j ↦
      ContinuousLinearMap.proj ⟨t j, Finset.mem_image_of_mem t (Finset.mem_univ j)⟩
    exact ((h.isGaussianProcess.hasGaussianLaw _).map_fun L).isGaussian_map
  · rintro ⟨_, hstat, hgauss⟩; refine ⟨⟨fun I ↦ ?_⟩, hstat⟩
    let e : Fin I.card ≃ I := I.equivFin.symm
    have htuple : HasGaussianLaw (fun ω (j : Fin I.card) ↦ Y (e j).val ω) P :=
      ⟨AEMeasurable.of_eval fun j ↦ hstat.aemeasurable (e j).val,
        hgauss I.card (fun j ↦ (e j).val)⟩
    let L : (Fin I.card → E) →L[ℝ] (I → E) :=
      ContinuousLinearMap.pi fun i : I ↦ ContinuousLinearMap.proj (e.symm i)
    refine ⟨AEMeasurable.of_eval fun i ↦ hstat.aemeasurable i.val, ?_⟩
    convert (htuple.map_fun L).isGaussian_map using 2; ext ω i; simp [L, e]

/-- A finite Borel measure `ν` on `AddCircle (2 * Real.pi)` is a *scalar spectral measure* for a
real-valued process `X : ℕ → Ω → ℝ` under `P` if every coordinate `X n` belongs to `MemLp · 2 P`
and `cov[X k, X 0; P] = ∫ θ, (fourier (k : ℤ) θ).re ∂ν` for all lags `k : ℕ`. -/
def HasScalarSpectralMeasure {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (P : Measure Ω) (ν : Measure (AddCircle (2 * Real.pi))) : Prop :=
  IsFiniteMeasure ν ∧ (∀ n : ℕ, MemLp (X n) 2 P) ∧
    ∀ k : ℕ, cov[X k, X 0; P] = ∫ θ : AddCircle (2 * Real.pi), (fourier (k : ℤ) θ).re ∂ν

/-- Definitional expansion of `HasScalarSpectralMeasure`. -/
lemma hasScalarSpectralMeasure_def {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (P : Measure Ω) (ν : Measure (AddCircle (2 * Real.pi))) :
    HasScalarSpectralMeasure X P ν =
      (IsFiniteMeasure ν ∧ (∀ n : ℕ, MemLp (X n) 2 P) ∧
        ∀ k : ℕ, cov[X k, X 0; P] =
          ∫ θ : AddCircle (2 * Real.pi), (fourier (k : ℤ) θ).re ∂ν) := by rfl

/-- Characterization of `HasScalarSpectralMeasure`. -/
@[simp, grind =]
lemma hasScalarSpectralMeasure_iff {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {ν : Measure (AddCircle (2 * Real.pi))} :
    HasScalarSpectralMeasure X P ν ↔
      IsFiniteMeasure ν ∧ (∀ n : ℕ, MemLp (X n) 2 P) ∧
        ∀ k : ℕ, cov[X k, X 0; P] =
          ∫ θ : AddCircle (2 * Real.pi), (fourier (k : ℤ) θ).re ∂ν := by rfl

/-- Finiteness of a scalar spectral measure. -/
lemma HasScalarSpectralMeasure.isFiniteMeasure {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {ν : Measure (AddCircle (2 * Real.pi))}
    (h : HasScalarSpectralMeasure X P ν) : IsFiniteMeasure ν := h.1

/-- Square-integrability of every coordinate of a process admitting a scalar spectral measure. -/
lemma HasScalarSpectralMeasure.memLp {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {ν : Measure (AddCircle (2 * Real.pi))}
    (h : HasScalarSpectralMeasure X P ν) (n : ℕ) : MemLp (X n) 2 P := h.2.1 n

/-- Spectral integral representation of `cov[X k, X 0; P]`. -/
lemma HasScalarSpectralMeasure.cov_eq {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {ν : Measure (AddCircle (2 * Real.pi))}
    (h : HasScalarSpectralMeasure X P ν) (k : ℕ) :
    cov[X k, X 0; P] = ∫ θ : AddCircle (2 * Real.pi), (fourier (k : ℤ) θ).re ∂ν := h.2.2 k

/-- For a strictly stationary real process on a probability space, a scalar spectral measure
represents all lagged covariances `cov[X (m + k), X m; P]`. -/
theorem HasScalarSpectralMeasure.cov_add_eq {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure (AddCircle (2 * Real.pi))}
    (hstat : IsStationaryProcess X P) (h : HasScalarSpectralMeasure X P ν) (m k : ℕ) :
    cov[X (m + k), X m; P] = ∫ θ : AddCircle (2 * Real.pi), (fourier (k : ℤ) θ).re ∂ν := by
  have hmul : ∫ ω, (X (m + k) * X m) ω ∂P = ∫ ω, (X k * X 0) ω ∂P :=
    hstat.integral_mul_lag_eq m k
  rw [← h.cov_eq k, covariance_eq_sub (h.memLp (m + k)) (h.memLp m),
    covariance_eq_sub (h.memLp k) (h.memLp 0), hmul,
    hstat.integral_eq (m + k), hstat.integral_eq m, hstat.integral_eq k]

/-- A family of measures `ν : (ι → ℝ) → Measure (AddCircle (2 * Real.pi))` is a *spectral measure
family* for `Y : ℕ → Ω → ι → ℝ` under `P` if for every linear functional weight `v : ι → ℝ`,
`ν v` is a scalar spectral measure for `fun n ω ↦ ∑ i : ι, v i * Y n ω i`. -/
def HasSpectralMeasureFamily {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (Y : ℕ → Ω → ι → ℝ) (P : Measure Ω)
    (ν : (ι → ℝ) → Measure (AddCircle (2 * Real.pi))) : Prop :=
  ∀ v : ι → ℝ, HasScalarSpectralMeasure (fun n ω ↦ ∑ i : ι, v i * Y n ω i) P (ν v)

/-- Definitional expansion of `HasSpectralMeasureFamily`. -/
lemma hasSpectralMeasureFamily_def {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (Y : ℕ → Ω → ι → ℝ) (P : Measure Ω) (ν : (ι → ℝ) → Measure (AddCircle (2 * Real.pi))) :
    HasSpectralMeasureFamily Y P ν =
      ∀ v : ι → ℝ, HasScalarSpectralMeasure (fun n ω ↦ ∑ i : ι, v i * Y n ω i) P (ν v) := by rfl

/-- Characterization of `HasSpectralMeasureFamily`. -/
@[simp, grind =]
lemma hasSpectralMeasureFamily_iff {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {Y : ℕ → Ω → ι → ℝ} {P : Measure Ω} {ν : (ι → ℝ) → Measure (AddCircle (2 * Real.pi))} :
    HasSpectralMeasureFamily Y P ν ↔
      ∀ v : ι → ℝ, HasScalarSpectralMeasure (fun n ω ↦ ∑ i : ι, v i * Y n ω i) P (ν v) := by rfl

private noncomputable def symmetrizeAddCircle (ν : Measure (AddCircle (2 * Real.pi))) :
    Measure (AddCircle (2 * Real.pi)) :=
  (2 : ℝ≥0∞)⁻¹ • (ν + ν.map Neg.neg)

private lemma symmetrizeAddCircle_properties (ν : Measure (AddCircle (2 * Real.pi)))
    [IsFiniteMeasure ν] :
    IsFiniteMeasure (symmetrizeAddCircle ν) ∧
      (NullSingletonClass (symmetrizeAddCircle ν) ↔ NullSingletonClass ν) ∧
      ∀ m : ℤ,
        (∫ θ : AddCircle (2 * Real.pi), fourier m θ ∂symmetrizeAddCircle ν) =
          ((∫ θ : AddCircle (2 * Real.pi), (fourier m θ).re ∂ν : ℝ) : ℂ) := by
  have hneg_meas : Measurable (Neg.neg : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)) :=
    continuous_neg.measurable
  have _ : IsFiniteMeasure (ν.map Neg.neg) :=
    ⟨by rw [Measure.map_apply hneg_meas .univ, preimage_univ]; exact measure_lt_top ν _⟩
  have hfin_sym : IsFiniteMeasure (symmetrizeAddCircle ν) :=
    ⟨by rw [symmetrizeAddCircle, smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top (by norm_num) (measure_lt_top _ _)⟩
  have hsing : ∀ θ₀ : AddCircle (2 * Real.pi),
      symmetrizeAddCircle ν {θ₀} = (2 : ℝ≥0∞)⁻¹ * (ν {θ₀} + ν {-θ₀}) := fun θ₀ ↦ by
    simp only [symmetrizeAddCircle, smul_apply, add_apply, smul_eq_mul,
      Measure.map_apply hneg_meas (measurableSet_singleton θ₀)]
    congr 3; ext x; simp
  have hinv_ne : (2 : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top
  refine ⟨hfin_sym, ⟨fun _ ↦ ⟨fun θ₀ ↦ ?_⟩, fun _ ↦ ⟨fun θ₀ ↦ ?_⟩⟩, fun m ↦ ?_⟩
  · have h0 : symmetrizeAddCircle ν {θ₀} = 0 := measure_singleton θ₀
    rw [hsing, mul_eq_zero, or_iff_right hinv_ne, add_eq_zero] at h0; exact h0.1
  · rw [hsing, measure_singleton, measure_singleton, add_zero, mul_zero]
  · have hint1 := integrable_fourier_measure ν m
    have hint_neg : Integrable (fun θ : AddCircle (2 * Real.pi) ↦ fourier m (-θ)) ν :=
      Integrable.of_bound ((fourier m).continuous.comp continuous_neg).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun θ ↦ (norm_fourier_apply m (-θ)).le)
    rw [symmetrizeAddCircle, integral_smul_measure,
      integral_add_measure hint1 (integrable_fourier_measure (ν.map Neg.neg) m),
      integral_map hneg_meas.aemeasurable (fourier m).continuous.aestronglyMeasurable,
      ← integral_add hint1 hint_neg]
    have hconj : ∀ θ : AddCircle (2 * Real.pi),
        fourier m θ + fourier m (-θ) = (2 : ℂ) * ((fourier m θ).re : ℂ) := fun θ ↦ by
      have hn : fourier m (-θ) = starRingEnd ℂ (fourier m θ) := by
        rw [← fourier_neg]; simp [fourier_apply]
      rw [hn, Complex.add_conj]; push_cast; ring
    have hre : (∫ θ : AddCircle (2 * Real.pi), ((fourier m θ).re : ℂ) ∂ν) =
        ((∫ θ : AddCircle (2 * Real.pi), (fourier m θ).re ∂ν : ℝ) : ℂ) := integral_ofReal
    have htwo : ((2 : ℝ≥0∞)⁻¹).toReal = (2 : ℝ)⁻¹ := by norm_num
    simp_rw [hconj, integral_const_mul, hre]
    rw [htwo, Complex.real_smul]; push_cast; ring

/-- The spectral measure family induced by a matrix-valued spectral density
`Φ : AddCircle (2 * Real.pi) → Matrix ι ι ℂ` with respect to `AddCircle.haarAddCircle`. -/
noncomputable def spectralMeasureOfDensity {ι : Type*} [Fintype ι]
    (Φ : AddCircle (2 * Real.pi) → Matrix ι ι ℂ) (v : ι → ℝ) :
    Measure (AddCircle (2 * Real.pi)) :=
  AddCircle.haarAddCircle.withDensity fun θ ↦
    ENNReal.ofReal (∑ i : ι, ∑ j : ι, (v i : ℂ) * Φ θ i j * (v j : ℂ)).re

/-- Definitional expansion of `spectralMeasureOfDensity`. -/
lemma spectralMeasureOfDensity_def {ι : Type*} [Fintype ι]
    (Φ : AddCircle (2 * Real.pi) → Matrix ι ι ℂ) :
    spectralMeasureOfDensity Φ = fun v ↦
      AddCircle.haarAddCircle.withDensity fun θ ↦
        ENNReal.ofReal (∑ i : ι, ∑ j : ι, (v i : ℂ) * Φ θ i j * (v j : ℂ)).re := by rfl

/-- Evaluation of `spectralMeasureOfDensity Φ` on a weight vector `v : ι → ℝ`. -/
@[simp, grind =]
lemma spectralMeasureOfDensity_apply {ι : Type*} [Fintype ι]
    (Φ : AddCircle (2 * Real.pi) → Matrix ι ι ℂ) (v : ι → ℝ) :
    spectralMeasureOfDensity Φ v =
      AddCircle.haarAddCircle.withDensity fun θ ↦
        ENNReal.ofReal (∑ i : ι, ∑ j : ι, (v i : ℂ) * Φ θ i j * (v j : ℂ)).re := by rfl

/-- Every measure in `spectralMeasureOfDensity Φ` is atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_spectralMeasureOfDensity {ι : Type*} [Fintype ι]
    (Φ : AddCircle (2 * Real.pi) → Matrix ι ι ℂ) (v : ι → ℝ) :
    NullSingletonClass (spectralMeasureOfDensity Φ v) :=
  nullSingletonClass_withDensity_haarAddCircle (T := 2 * Real.pi) _

/-- If `Φ : AddCircle (2 * Real.pi) → Matrix ι ι ℂ` has `haarAddCircle`-integrable entries, is
pointwise positive semidefinite, and represents all cross-covariances `cov[Y k · i, Y 0 · j; P]`,
then `spectralMeasureOfDensity Φ` is a valid `HasSpectralMeasureFamily` for `Y`. -/
theorem hasSpectralMeasureFamily_spectralMeasureOfDensity {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {Y : ℕ → Ω → ι → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    {Φ : AddCircle (2 * Real.pi) → Matrix ι ι ℂ}
    (hY_lp : ∀ (n : ℕ) (i : ι), MemLp (fun ω ↦ Y n ω i) 2 P)
    (hΦ_int : ∀ i j : ι, Integrable (fun θ ↦ Φ θ i j) AddCircle.haarAddCircle)
    (hΦ_psd : ∀ θ : AddCircle (2 * Real.pi), (Φ θ).PosSemidef)
    (hcov : ∀ (k : ℕ) (i j : ι),
      cov[fun ω ↦ Y k ω i, fun ω ↦ Y 0 ω j; P] =
        ∫ θ : AddCircle (2 * Real.pi), (fourier (k : ℤ) θ * Φ θ i j).re ∂AddCircle.haarAddCircle) :
    HasSpectralMeasureFamily Y P (spectralMeasureOfDensity Φ) := by
  intro v
  let vc : ι → ℂ := fun i ↦ (v i : ℂ)
  let q : AddCircle (2 * Real.pi) → ℂ := fun θ ↦ ∑ i : ι, ∑ j : ι, vc i * Φ θ i j * vc j
  have hq_quad : ∀ θ, q θ = star vc ⬝ᵥ (Φ θ *ᵥ vc) := fun θ ↦ by
    simp only [q, vc, dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def,
      Complex.conj_ofReal, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hq_nn : ∀ θ, 0 ≤ (q θ).re ∧ (q θ).im = 0 := fun θ ↦ by
    have h0 : (0 : ℂ) ≤ q θ := hq_quad θ ▸ (hΦ_psd θ).dotProduct_mulVec_nonneg vc
    exact ⟨(Complex.nonneg_iff.mp h0).1, (Complex.nonneg_iff.mp h0).2.symm⟩
  have hq_re_int : Integrable (fun θ ↦ (q θ).re) AddCircle.haarAddCircle :=
    Complex.reCLM.integrable_comp <| integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ ((hΦ_int i j).const_mul (vc i)).mul_const (vc j)
  have hZ_lp : ∀ n : ℕ, MemLp (fun ω ↦ ∑ i : ι, v i * Y n ω i) 2 P := fun n ↦
    memLp_finsetSum _ fun i _ ↦ (hY_lp n i).const_mul (v i)
  refine ⟨by rw [spectralMeasureOfDensity_apply]
             exact isFiniteMeasure_withDensity_ofReal hq_re_int.hasFiniteIntegral,
    hZ_lp, fun k ↦ ?_⟩
  rw [covariance_fun_sum_fun_sum (fun i ↦ (hY_lp k i).const_mul (v i))
    (fun j ↦ (hY_lp 0 j).const_mul (v j))]
  have hcov_sum : (∑ i : ι, ∑ j : ι, cov[fun ω ↦ v i * Y k ω i, fun ω ↦ v j * Y 0 ω j; P]) =
      ∑ i : ι, ∑ j : ι, v i * v j * cov[fun ω ↦ Y k ω i, fun ω ↦ Y 0 ω j; P] :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [covariance_const_mul_left, covariance_const_mul_right]; ring
  rw [hcov_sum]; simp_rw [hcov, ← integral_const_mul]
  have hint_prod : ∀ i j : ι,
      Integrable (fun θ ↦ v i * v j * (fourier (k : ℤ) θ * Φ θ i j).re)
        AddCircle.haarAddCircle := fun i j ↦
    (Complex.reCLM.integrable_comp ((hΦ_int i j).bdd_mul
      (fourier (k : ℤ)).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ ↦ (norm_fourier_apply (k : ℤ) θ).le))).const_mul _
  have hLHS : (∑ i : ι, ∑ j : ι,
      ∫ θ : AddCircle (2 * Real.pi), v i * v j * (fourier (k : ℤ) θ * Φ θ i j).re
        ∂AddCircle.haarAddCircle) =
      ∫ θ : AddCircle (2 * Real.pi),
        (∑ i : ι, ∑ j : ι, v i * v j * (fourier (k : ℤ) θ * Φ θ i j).re)
        ∂AddCircle.haarAddCircle := by
    have hinner : ∀ i : ι,
        (∑ j : ι, ∫ θ, v i * v j * (fourier (k : ℤ) θ * Φ θ i j).re
          ∂AddCircle.haarAddCircle) =
        ∫ θ, (∑ j : ι, v i * v j * (fourier (k : ℤ) θ * Φ θ i j).re)
          ∂AddCircle.haarAddCircle := fun i ↦
      (integral_finsetSum Finset.univ fun j _ ↦ hint_prod i j).symm
    simp_rw [hinner]
    exact (integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_prod i j).symm
  rw [hLHS, spectralMeasureOfDensity_apply]
  have hwd : (∫ θ, (fourier (k : ℤ) θ).re
        ∂AddCircle.haarAddCircle.withDensity fun θ ↦ ENNReal.ofReal (q θ).re) =
      ∫ θ, (ENNReal.ofReal (q θ).re).toReal • (fourier (k : ℤ) θ).re
        ∂AddCircle.haarAddCircle :=
    integral_withDensity_eq_integral_toReal_smul₀
      (ENNReal.measurable_ofReal.comp_aemeasurable hq_re_int.aemeasurable)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)
      (fun θ ↦ (fourier (k : ℤ) θ).re)
  change _ = ∫ θ, (fourier (k : ℤ) θ).re
      ∂AddCircle.haarAddCircle.withDensity fun θ ↦ ENNReal.ofReal (q θ).re
  rw [hwd]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hq_nn θ).1, smul_eq_mul, ← mul_comm ((fourier (k : ℤ) θ).re),
    ← sub_zero ((fourier (k : ℤ) θ).re * (q θ).re), ← mul_zero ((fourier (k : ℤ) θ).im),
    ← (hq_nn θ).2, ← Complex.mul_re]
  simp only [q, vc, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have ht : fourier (k : ℤ) θ * ((v i : ℂ) * Φ θ i j * (v j : ℂ)) =
      ((v i * v j : ℝ) : ℂ) * (fourier (k : ℤ) θ * Φ θ i j) := by push_cast; ring
  rw [ht, Complex.re_ofReal_mul]

end SpectralMeasureDefs

/-! ### 3. Maruyama–Grenander–Rozanov Sufficiency for Weak Mixing and Ergodicity -/

section SufficiencyWeakMixing

private def natDist (i j : ℕ) : ℕ := if i ≤ j then j - i else i - j

private lemma tendsto_cesaro_abs_of_sq {a : ℕ → ℝ}
    (h : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |a n|) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at h ⊢; intro ε hε
  obtain ⟨N₀, hN₀⟩ := h (ε ^ 2 / 2) (by positivity)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr ((le_max_right N₀ 1).trans hN)
  have hsq : (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n ^ 2 < ε ^ 2 / 2 := by
    have hd := hN₀ N ((le_max_left N₀ 1).trans hN)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))] at hd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))]
  have hterm : ∀ n ∈ Finset.range N, |a n| ≤ ε / 2 + ε⁻¹ * a n ^ 2 := fun n _ ↦ by
    have h2 : ε * |a n| ≤ ε ^ 2 / 2 + a n ^ 2 := by
      nlinarith [sq_nonneg (|a n| - ε / 2), sq_abs (a n)]
    calc |a n| = (ε * |a n|) / ε := (mul_div_cancel_left₀ _ hε.ne').symm
      _ ≤ (ε ^ 2 / 2 + a n ^ 2) / ε := (div_le_div_iff_of_pos_right hε).mpr h2
      _ = ε / 2 + ε⁻¹ * a n ^ 2 := by field_simp [hε.ne']
  calc (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |a n|
      ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (ε / 2 + ε⁻¹ * a n ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = ε / 2 + ε⁻¹ * ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.mul_sum, mul_add, ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]; ring
    _ < ε / 2 + ε⁻¹ * (ε ^ 2 / 2) := by gcongr
    _ = ε := by field_simp [hε.ne']; ring

private lemma tendsto_cesaro_shift_zero {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (h : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n) atTop (𝓝 0)) (d : ℕ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a (n + d)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at h ⊢; intro ε hε
  obtain ⟨N₀, hN₀⟩ := h (ε / 2) (half_pos hε)
  refine ⟨max N₀ (max d 1), fun N hN ↦ ?_⟩
  have hNd : d ≤ N := (le_max_left d 1).trans ((le_max_right N₀ _).trans hN)
  have hN_pos : (0 : ℝ) < N :=
    Nat.cast_pos.mpr ((le_max_right d 1).trans ((le_max_right N₀ _).trans hN))
  have hNd_pos : (0 : ℝ) < (N + d : ℕ) := by exact_mod_cast (by omega : 0 < N + d)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun n _ ↦ ha (n + d)))]
  have hsub_sum : ∑ n ∈ Finset.range N, a (n + d) ≤ ∑ k ∈ Finset.range (N + d), a k := by
    let emb : ℕ ↪ ℕ := ⟨fun n ↦ n + d, fun _ _ hxy ↦ Nat.add_right_cancel hxy⟩
    rw [show ∑ n ∈ Finset.range N, a (n + d) = ∑ k ∈ (Finset.range N).map emb, a k by
      rw [Finset.sum_map]; rfl]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
      rcases Finset.mem_map.mp hk with ⟨n, hn, rfl⟩
      exact Finset.mem_range.mpr (Nat.add_lt_add_right (Finset.mem_range.mp hn) d))
      (fun k _ _ ↦ ha k)
  have htail : ((N + d : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (N + d), a k < ε / 2 := by
    have hd := hN₀ (N + d) (by have := (le_max_left N₀ _).trans hN; omega)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun k _ ↦ ha k))] at hd
  have hratio : (N : ℝ)⁻¹ ≤ 2 * ((N + d : ℕ) : ℝ)⁻¹ := by
    rw [inv_eq_one_div, show 2 * ((N + d : ℕ) : ℝ)⁻¹ = 2 / ((N + d : ℕ) : ℝ) by ring,
      div_le_div_iff₀ hN_pos hNd_pos]
    have hle : (d : ℝ) ≤ N := Nat.cast_le.mpr hNd; push_cast; linarith
  calc (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a (n + d)
      ≤ (2 * ((N + d : ℕ) : ℝ)⁻¹) * ∑ k ∈ Finset.range (N + d), a k :=
        mul_le_mul hratio hsub_sum (Finset.sum_nonneg fun _ _ ↦ ha _) (by positivity)
    _ = 2 * (((N + d : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (N + d), a k) := mul_assoc _ _ _
    _ < 2 * (ε / 2) := by gcongr
    _ = ε := mul_div_cancel₀ ε two_ne_zero

private lemma inner_iterate_isometry_eq_natDist {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (V : H →ₗᵢ[ℝ] H) (f : H) (i j : ℕ) :
    ⟪V^[i] f, V^[j] f⟫_ℝ = ⟪V^[natDist i j] f, f⟫_ℝ := by
  have hiter : ∀ (m : ℕ) (x y : H), ⟪V^[m] x, V^[m] y⟫_ℝ = ⟪x, y⟫_ℝ := fun m x y ↦ by
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', V.inner_map_map, ih]
  dsimp [natDist]; split_ifs with hij
  · rw [real_inner_comm]; conv_lhs => rw [← Nat.add_sub_of_le hij, Function.iterate_add_apply]
    exact hiter i (V^[j - i] f) f
  · conv_lhs => rw [← Nat.add_sub_of_le (le_of_not_ge hij), Function.iterate_add_apply]
    exact hiter j (V^[i - j] f) f

private lemma sum_range_sum_range_natDist_le {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) (N : ℕ) :
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, b (natDist i j)) ≤
      2 * (N : ℝ) * ∑ k ∈ Finset.range N, b k := by
  have hrow : ∀ i ∈ Finset.range N,
      (∑ j ∈ Finset.range N, b (natDist i j)) ≤ 2 * ∑ k ∈ Finset.range N, b k := fun i hi ↦ by
    have hi_lt : i < N := Finset.mem_range.mp hi
    rw [show (∑ j ∈ Finset.range N, b (natDist i j)) =
      (∑ j ∈ Finset.range (i + 1), b (natDist i j)) +
        ∑ m ∈ Finset.range (N - (i + 1)), b (natDist i (i + 1 + m)) from by
      conv_lhs => rw [show N = (i + 1) + (N - (i + 1)) from (Nat.add_sub_of_le hi_lt).symm,
        Finset.sum_range_add]]
    have h1 : (∑ j ∈ Finset.range (i + 1), b (natDist i j)) ≤ ∑ k ∈ Finset.range N, b k := by
      rw [show (∑ j ∈ Finset.range (i + 1), b (natDist i j)) =
        ∑ j ∈ Finset.range (i + 1), b ((i + 1) - 1 - j) from Finset.sum_congr rfl fun j hj ↦ by
          have hle : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          dsimp [natDist]; split_ifs with hij
          · have hij' : i = j := le_antisymm hij hle; subst hij'; simp
          · rfl, Finset.sum_range_reflect]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi_lt) (fun k _ _ ↦ hb k)
    have h2 : (∑ m ∈ Finset.range (N - (i + 1)), b (natDist i (i + 1 + m))) ≤
        ∑ k ∈ Finset.range N, b k := by
      let emb : ℕ ↪ ℕ := ⟨fun m ↦ m + 1, fun _ _ hxy ↦ Nat.add_right_cancel hxy⟩
      rw [show (∑ m ∈ Finset.range (N - (i + 1)), b (natDist i (i + 1 + m))) =
        ∑ m ∈ Finset.range (N - (i + 1)), b (m + 1) from Finset.sum_congr rfl fun m _ ↦ by
          dsimp [natDist]; rw [ite_eq_left_iff.mpr (by omega)]; congr 1; omega,
        show ∑ m ∈ Finset.range (N - (i + 1)), b (m + 1) =
          ∑ k ∈ (Finset.range (N - (i + 1))).map emb, b k from by rw [Finset.sum_map]; rfl]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
        rcases Finset.mem_map.mp hk with ⟨m, hm, rfl⟩
        exact Finset.mem_range.mpr <| Nat.lt_of_lt_of_le
          (Nat.add_lt_add_right (Finset.mem_range.mp hm) 1) (by omega)) (fun k _ _ ↦ hb k)
    linarith
  calc (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, b (natDist i j))
      ≤ ∑ _i ∈ Finset.range N, (2 * ∑ k ∈ Finset.range N, b k) := Finset.sum_le_sum hrow
    _ = 2 * (N : ℝ) * ∑ k ∈ Finset.range N, b k := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private lemma tendsto_cesaro_abs_inner_isometry {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (V : H →ₗᵢ[ℝ] H) {f : H}
    (hf : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |⟪V^[n] f, f⟫_ℝ|)
      atTop (𝓝 0)) (g : H) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |⟪V^[n] f, g⟫_ℝ|) atTop (𝓝 0) := by
  suffices hsq : Tendsto
      (fun N : ℕ ↦ ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |⟪V^[n] f, g⟫_ℝ|) ^ 2) atTop (𝓝 0) by
    have hrt := (Real.continuous_sqrt.tendsto 0).comp hsq; rw [Real.sqrt_zero] at hrt
    exact hrt.congr fun N ↦ Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun N ↦ ?_)
    (by simpa using (hf.const_mul 2).mul_const (‖g‖ ^ 2))
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    let c : ℕ → ℝ := fun n ↦ if 0 ≤ ⟪V^[n] f, g⟫_ℝ then 1 else -1
    have hc_abs : ∀ n, |c n| = 1 := fun n ↦ by dsimp [c]; split_ifs <;> norm_num
    have hc_mul : ∀ n, c n * ⟪V^[n] f, g⟫_ℝ = |⟪V^[n] f, g⟫_ℝ| := fun n ↦ by
      dsimp [c]; split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h0)]
    let S : H := (N : ℝ)⁻¹ • ∑ n ∈ Finset.range N, c n • V^[n] f
    have hlin : (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |⟪V^[n] f, g⟫_ℝ| = ⟪S, g⟫_ℝ := by
      simp only [S, real_inner_smul_left, sum_inner, hc_mul]
    have hcs : ⟪S, g⟫_ℝ ^ 2 ≤ ‖S‖ ^ 2 * ‖g‖ ^ 2 := by
      simpa only [sq, abs_mul_abs_self, mul_mul_mul_comm] using
        mul_self_le_mul_self (abs_nonneg _) (abs_real_inner_le_norm S g)
    have hS_norm : ‖S‖ ^ 2 ≤ 2 * ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, |⟪V^[k] f, f⟫_ℝ|) := by
      rw [← real_inner_self_eq_norm_sq]
      have hexp : ⟪S, S⟫_ℝ = (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ *
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, c i * (c j * ⟪V^[i] f, V^[j] f⟫_ℝ)) := by
        simp only [S, real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_comm (V^[i] f) (V^[j] f)]; ring
      rw [hexp]
      have hdouble : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          c i * (c j * ⟪V^[i] f, V^[j] f⟫_ℝ)) ≤
          2 * (N : ℝ) * ∑ k ∈ Finset.range N, |⟪V^[k] f, f⟫_ℝ| :=
        (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          (le_abs_self _).trans (by rw [abs_mul, abs_mul, hc_abs i, hc_abs j, one_mul, one_mul,
            inner_iterate_isometry_eq_natDist])).trans
          (sum_range_sum_range_natDist_le (fun _ ↦ abs_nonneg _) N)
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdouble (by positivity))
        (by positivity)).trans_eq (by field_simp [hN_pos.ne'])
    rw [hlin]; exact hcs.trans (mul_le_mul_of_nonneg_right hS_norm (sq_nonneg ‖g‖))

private lemma abs_exp_sub_one_le {t K : ℝ} (ht : |t| ≤ K) :
    |Real.exp t - 1| ≤ Real.exp K * |t| := by
  have hK : 0 ≤ K := (abs_nonneg t).trans ht
  rcases le_or_gt 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at ht ⊢
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp ht0))]
    rw [show Real.exp t - 1 = Real.exp t * (1 - Real.exp (-t)) by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]]
    exact mul_le_mul (Real.exp_le_exp.mpr ht) (by linarith [Real.add_one_le_exp (-t)])
      (by linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)]) (Real.exp_pos K).le
  · rw [abs_of_neg ht0] at ht ⊢
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr ht0.le))]
    exact (by linarith [Real.add_one_le_exp t] : -(Real.exp t - 1) ≤ -t).trans
      (le_mul_of_one_le_left (by linarith) (Real.one_le_exp hK))

private lemma tendsto_cesaro_exp_sub_one_real {a : ℕ → ℝ} {K : ℝ} (hbdd : ∀ n, |a n| ≤ K)
    (ha : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |a n|) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |Real.exp (a n) - 1|) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    (fun N ↦ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦
      abs_exp_sub_one_le (hbdd n)) (by positivity)).trans_eq
      (by rw [← Finset.mul_sum, mul_left_comm]))
    (by simpa using ha.const_mul (Real.exp K))

private lemma closed_submodule_tendsto_cesaro_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Φ : ℕ → E →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C) (hΦ : ∀ n x, |Φ n x| ≤ C * ‖x‖) :
    ∃ W : Submodule ℝ E, IsClosed (W : Set E) ∧
      ∀ x : E, x ∈ W ↔ Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |Φ n x|)
        atTop (𝓝 0) := by
  let F : E → ℕ → ℝ := fun x N ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |Φ n x|
  let W : Submodule ℝ E :=
    { carrier := {x | Tendsto (F x) atTop (𝓝 0)}
      zero_mem' := by simp [F]
      add_mem' := fun {x y} hx hy ↦
        squeeze_zero (fun N ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
          (fun N ↦ by
            change F (x + y) N ≤ F x N + F y N; dsimp [F]; rw [← mul_add, ← Finset.sum_add_distrib]
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun n _ ↦ by rw [map_add]; exact abs_add_le _ _) (by positivity))
          (by simpa using hx.add hy)
      smul_mem' := fun c {x} hx ↦
        Tendsto.congr (fun N ↦ by
          change |c| * ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |Φ n x|) =
            (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |Φ n (c • x)|
          simp only [map_smul, smul_eq_mul, abs_mul, ← Finset.mul_sum, mul_left_comm])
          (by simpa using hx.const_mul |c|) }
  refine ⟨W, ?_, fun _ ↦ Iff.rfl⟩
  rw [← closure_subset_iff_isClosed]; intro x hx; change Tendsto (F x) atTop (𝓝 0)
  rw [Metric.tendsto_atTop]; intro ε hε
  let K : ℝ := C + 1; have hK : 0 < K := by positivity
  obtain ⟨y, hy_mem, hdist⟩ := Metric.mem_closure_iff.mp hx ((ε / 2) / K) (div_pos (half_pos hε) hK)
  rw [dist_eq_norm] at hdist
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hy_mem (ε / 2) (half_pos hε)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr ((le_max_right N₀ 1).trans hN)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))]
  have hy_lt : F y N < ε / 2 := by
    have hd := hN₀ N ((le_max_left N₀ 1).trans hN)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))] at hd
  have hterm : ∀ n ∈ Finset.range N, |Φ n x| ≤ C * ‖x - y‖ + |Φ n y| := fun n _ ↦ by
    have hsub : Φ n x = Φ n (x - y) + Φ n y := by rw [← map_add, sub_add_cancel]
    exact (congrArg abs hsub).trans_le ((abs_add_le _ _).trans (add_le_add (hΦ n (x - y)) le_rfl))
  calc F x N ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (C * ‖x - y‖ + |Φ n y|) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = C * ‖x - y‖ + F y N := by
        dsimp [F]; rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_add, ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
    _ ≤ K * ‖x - y‖ + F y N :=
        add_le_add_left (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg _)) _
    _ < K * ((ε / 2) / K) + ε / 2 := by gcongr
    _ = ε := by rw [mul_div_cancel₀ _ hK.ne', add_halves]

private lemma abs_integral_Lp_le_norm_prob {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (f : Lp ℝ 2 μ) : |∫ x, f x ∂μ| ≤ ‖f‖ := by
  let oneLp : Lp ℝ 2 μ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℝ)
  have hone : ‖oneLp‖ = 1 := by rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top]; simp
  rw [show ∫ x, f x ∂μ = ⟪oneLp, f⟫_ℝ from by
    rw [L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top μ Set.univ) f,
      Measure.restrict_univ]]
  exact (abs_real_inner_le_norm oneLp f).trans_eq (by rw [hone, one_mul])

private lemma tendsto_weakMixing_Lp_of_dense {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (V : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ) {G : Set (Lp ℝ 2 μ)}
    (hdense : (Submodule.span ℝ G).topologicalClosure = ⊤)
    (hG : ∀ f ∈ G, ∀ g ∈ G,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        |⟪V^[n] f, g⟫_ℝ - (∫ x, f x ∂μ) * (∫ x, g x ∂μ)|) atTop (𝓝 0))
    (f g : Lp ℝ 2 μ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
      |⟪V^[n] f, g⟫_ℝ - (∫ x, f x ∂μ) * (∫ x, g x ∂μ)|) atTop (𝓝 0) := by
  let intLM : Lp ℝ 2 μ →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ ∫ x, u x ∂μ
      map_add' := fun u₁ u₂ ↦ (integral_congr_ae (Lp.coeFn_add u₁ u₂)).trans
        (integral_add ((Lp.memLp u₁).integrable one_le_two)
          ((Lp.memLp u₂).integrable one_le_two))
      map_smul' := fun c u ↦
        (integral_congr_ae (Lp.coeFn_smul c u)).trans (integral_const_mul c _) }
  let iterLM : ℕ → Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ := fun n ↦
    Nat.rec LinearIsometry.id (fun _ ih ↦ V.comp ih) n
  have hiter_eq : ∀ n u, iterLM n u = V^[n] u := fun n u ↦ by
    induction n with | zero => rfl | succ k ih => simp [iterLM, Function.iterate_succ_apply', ih]
  have hstep1 : ∀ u : Lp ℝ 2 μ, ∀ g₀ ∈ G,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        |⟪V^[n] u, g₀⟫_ℝ - (intLM u) * (intLM g₀)|) atTop (𝓝 0) := by
    intro u g₀ hg₀
    let Φ : ℕ → Lp ℝ 2 μ →ₗ[ℝ] ℝ := fun n ↦
      { toFun := fun w ↦ ⟪iterLM n w, g₀⟫_ℝ - (intLM w) * (intLM g₀)
        map_add' := fun w₁ w₂ ↦ by rw [map_add, inner_add_left, map_add]; ring
        map_smul' := fun c w ↦ by rw [map_smul, real_inner_smul_left, map_smul]; simp; ring }
    obtain ⟨W, hW_closed, hW_mem⟩ := closed_submodule_tendsto_cesaro_zero Φ (C := 2 * ‖g₀‖)
      (by positivity) fun n w ↦ (abs_sub _ _).trans <| by
        have h1 : |⟪iterLM n w, g₀⟫_ℝ| ≤ ‖w‖ * ‖g₀‖ :=
          (abs_real_inner_le_norm _ _).trans_eq (by rw [(iterLM n).norm_map])
        have h2 : |intLM w * intLM g₀| ≤ ‖w‖ * ‖g₀‖ := by
          rw [abs_mul]; exact mul_le_mul (abs_integral_Lp_le_norm_prob w)
            (abs_integral_Lp_le_norm_prob g₀) (abs_nonneg _) (norm_nonneg w)
        linarith
    have htop : W = ⊤ := top_unique <| hdense ▸ (Submodule.span ℝ G).topologicalClosure_minimal
      (Submodule.span_le.mpr fun w hw ↦ (hW_mem w).mpr ((hG w hw g₀ hg₀).congr fun N ↦ by
        congr 1; exact Finset.sum_congr rfl fun n _ ↦ by dsimp [Φ, intLM]; rw [hiter_eq])) hW_closed
    exact ((hW_mem u).mp (htop.symm ▸ Submodule.mem_top)).congr fun N ↦ by
      congr 1; exact Finset.sum_congr rfl fun n _ ↦ by dsimp [Φ]; rw [hiter_eq]
  let Ψ : ℕ → Lp ℝ 2 μ →ₗ[ℝ] ℝ := fun n ↦
    { toFun := fun w ↦ ⟪V^[n] f, w⟫_ℝ - (intLM f) * (intLM w)
      map_add' := fun w₁ w₂ ↦ by rw [inner_add_right, map_add]; ring
      map_smul' := fun c w ↦ by rw [real_inner_smul_right, map_smul]; simp; ring }
  obtain ⟨W₂, hW₂_closed, hW₂_mem⟩ := closed_submodule_tendsto_cesaro_zero Ψ (C := 2 * ‖f‖)
    (by positivity) fun n w ↦ (abs_sub _ _).trans <| by
      have h1 : |⟪V^[n] f, w⟫_ℝ| ≤ ‖f‖ * ‖w‖ :=
        (abs_real_inner_le_norm _ _).trans_eq (by rw [← hiter_eq, (iterLM n).norm_map])
      have h2 : |intLM f * intLM w| ≤ ‖f‖ * ‖w‖ := by
        rw [abs_mul]; exact mul_le_mul (abs_integral_Lp_le_norm_prob f)
          (abs_integral_Lp_le_norm_prob w) (abs_nonneg _) (norm_nonneg f)
      linarith
  have htop₂ : W₂ = ⊤ := top_unique <| hdense ▸ (Submodule.span ℝ G).topologicalClosure_minimal
    (Submodule.span_le.mpr fun w hw ↦ (hW₂_mem w).mpr (hstep1 f w hw)) hW₂_closed
  exact (hW₂_mem g).mp (htop₂.symm ▸ Submodule.mem_top)

private lemma memLp_cos_comp {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {g : X → ℝ} (hg : Measurable g) (α₀ : ℝ) : MemLp (fun x ↦ Real.cos (g x + α₀)) 2 μ :=
  MemLp.of_bound (Real.continuous_cos.measurable.comp (hg.add_const α₀)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

private lemma dense_span_cos_strongDual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] :
    (Submodule.span ℝ
      {u : Lp ℝ 2 ν | ∃ (L : StrongDual ℝ E) (α₀ : ℝ),
        u = (memLp_cos_comp ν L.continuous.measurable α₀).toLp
          (fun x ↦ Real.cos (L x + α₀))}).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]; intro h hh
  have horth : ∀ (L : StrongDual ℝ E) (α₀ : ℝ), ∫ x, h x * Real.cos (L x + α₀) ∂ν = 0 := by
    intro L α₀
    let u := (memLp_cos_comp ν L.continuous.measurable α₀).toLp (fun x ↦ Real.cos (L x + α₀))
    have h0 : ⟪u, h⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ h).mp hh u (Submodule.subset_span ⟨L, α₀, rfl⟩)
    rw [L2.inner_def] at h0; refine (integral_congr_ae ?_).trans h0
    filter_upwards [(memLp_cos_comp ν L.continuous.measurable α₀).coeFn_toLp] with x hx
    change h x * Real.cos (L x + α₀) = ⟪u x, h x⟫_ℝ
    rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]
  let h₀ : E → ℝ := (Lp.memLp h).aemeasurable.mk h
  have hh₀_meas : Measurable h₀ := (Lp.memLp h).aemeasurable.measurable_mk
  have hh₀_ae : h =ᵐ[ν] h₀ := (Lp.memLp h).aemeasurable.ae_eq_mk
  have hh₀_int : Integrable h₀ ν := ((Lp.memLp h).integrable one_le_two).congr hh₀_ae
  let hp : E → ℝ := fun x ↦ max (h₀ x) 0; let hm : E → ℝ := fun x ↦ max (-h₀ x) 0
  have hp_meas : Measurable hp := hh₀_meas.max measurable_const
  have hm_meas : Measurable hm := hh₀_meas.neg.max measurable_const
  have _ : IsFiniteMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (hp x)) :=
    isFiniteMeasure_withDensity_ofReal hh₀_int.pos_part.hasFiniteIntegral
  have _ : IsFiniteMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (hm x)) :=
    isFiniteMeasure_withDensity_ofReal hh₀_int.neg_part.hasFiniteIntegral
  have hchar_eq : charFunDual (ν.withDensity fun x ↦ ENNReal.ofReal (hp x)) =
      charFunDual (ν.withDensity fun x ↦ ENNReal.ofReal (hm x)) := by
    ext L
    have hdens : ∀ (q : E → ℝ), Measurable q → (∀ x, 0 ≤ q x) →
        charFunDual (ν.withDensity fun x ↦ ENNReal.ofReal (q x)) L =
          ∫ x, (q x : ℂ) * Complex.exp ((L x : ℂ) * Complex.I) ∂ν := fun q hq hnn ↦ by
      rw [charFunDual_apply, show (∫ v : E, Complex.exp ((L v : ℂ) * Complex.I)
          ∂ν.withDensity fun x ↦ ENNReal.ofReal (q x)) = ∫ x, (ENNReal.ofReal (q x)).toReal •
          Complex.exp ((L x : ℂ) * Complex.I) ∂ν from integral_withDensity_eq_integral_toReal_smul
          (ENNReal.measurable_ofReal.comp hq) (Filter.Eventually.of_forall fun _ ↦
            ENNReal.ofReal_lt_top) _]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        simp [ENNReal.toReal_ofReal (hnn x), Complex.real_smul])
    have hexp_meas : AEStronglyMeasurable (fun x : E ↦ Complex.exp ((L x : ℂ) * Complex.I)) ν :=
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)).aestronglyMeasurable
    have hint_pos : Integrable (fun x ↦ (hp x : ℂ) * Complex.exp ((L x : ℂ) * Complex.I)) ν :=
      (Complex.ofRealCLM.integrable_comp hh₀_int.pos_part).mul_bdd hexp_meas
        (Filter.Eventually.of_forall fun x ↦ (Complex.norm_exp_ofReal_mul_I _).le)
    have hint_neg : Integrable (fun x ↦ (hm x : ℂ) * Complex.exp ((L x : ℂ) * Complex.I)) ν :=
      (Complex.ofRealCLM.integrable_comp hh₀_int.neg_part).mul_bdd hexp_meas
        (Filter.Eventually.of_forall fun x ↦ (Complex.norm_exp_ofReal_mul_I _).le)
    rw [hdens hp hp_meas (fun _ ↦ le_max_right _ _),
      hdens hm hm_meas (fun _ ↦ le_max_right _ _), ← sub_eq_zero, ← integral_sub hint_pos hint_neg]
    simp_rw [show ∀ x : E, (hp x : ℂ) * Complex.exp ((L x : ℂ) * Complex.I) -
        (hm x : ℂ) * Complex.exp ((L x : ℂ) * Complex.I) =
      ((h₀ x * Real.cos (L x) : ℝ) : ℂ) +
        ((h₀ x * Real.sin (L x) : ℝ) : ℂ) * Complex.I from fun x ↦ by
        have h1 : (hp x : ℂ) - (hm x : ℂ) = (h₀ x : ℂ) := by
          exact_mod_cast max_zero_sub_max_neg_zero_eq_self (h₀ x)
        rw [← sub_mul, h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        push_cast; ring]
    have hc_int : Integrable (fun x ↦ ((h₀ x * Real.cos (L x) : ℝ) : ℂ)) ν :=
      Complex.ofRealCLM.integrable_comp <| hh₀_int.mul_bdd
        (Real.continuous_cos.comp L.continuous).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have hs_int : Integrable (fun x ↦ ((h₀ x * Real.sin (L x) : ℝ) : ℂ)) ν :=
      Complex.ofRealCLM.integrable_comp <| hh₀_int.mul_bdd
        (Real.continuous_sin.comp L.continuous).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
    rw [integral_add hc_int (hs_int.mul_const Complex.I), integral_mul_const Complex.I]
    have hc0_r : ∫ a : E, h₀ a * Real.cos (L a) ∂ν = 0 :=
      (integral_congr_ae (by
        filter_upwards [hh₀_ae] with x hx; rw [hx, add_zero])).trans (horth L 0)
    have hs0_r : ∫ a : E, h₀ a * Real.sin (L a) ∂ν = 0 :=
      (integral_congr_ae (by
        filter_upwards [hh₀_ae] with x hx
        rw [hx, ← Real.cos_sub_pi_div_two, sub_eq_add_neg])).trans (horth L (-(Real.pi / 2)))
    have hre_c : ∫ a : E, ((h₀ a * Real.cos (L a) : ℝ) : ℂ) ∂ν = 0 := by
      rw [integral_complex_ofReal, hc0_r, Complex.ofReal_zero]
    have hre_s : ∫ a : E, ((h₀ a * Real.sin (L a) : ℝ) : ℂ) ∂ν = 0 := by
      rw [integral_complex_ofReal, hs0_r, Complex.ofReal_zero]
    rw [hre_c, hre_s]; simp
  have hρ_eq := Measure.ext_of_charFunDual hchar_eq
  have hnull_half : ∀ (q₁ q₂ : E → ℝ), Measurable q₁ → Measurable q₂ →
      ν.withDensity (fun x ↦ ENNReal.ofReal (q₁ x)) =
        ν.withDensity (fun x ↦ ENNReal.ofReal (q₂ x)) →
      (∀ x, 0 < q₁ x → q₂ x = 0) → ν {x | 0 < q₁ x} = 0 := fun q₁ q₂ hq₁ hq₂ heq hdisj ↦ by
    let A : Set E := {x | 0 < q₁ x}
    have hA : MeasurableSet A := measurableSet_lt measurable_const hq₁
    have h1 : (ν.withDensity fun x ↦ ENNReal.ofReal (q₁ x)) A = 0 := heq ▸ by
      rw [withDensity_apply _ hA]
      exact (lintegral_eq_zero_iff' (ENNReal.measurable_ofReal.comp hq₂).aemeasurable.restrict).mpr
        (by filter_upwards [ae_restrict_mem hA] with x hx; simp [hdisj x hx])
    rw [withDensity_apply _ hA] at h1
    have hbot : ∀ᵐ x ∂(ν.restrict A), False := by
      filter_upwards [(lintegral_eq_zero_iff'
        (ENNReal.measurable_ofReal.comp hq₁).aemeasurable.restrict).mp h1,
        ae_restrict_mem hA] with x hx0 hxpos
      exact (ENNReal.ofReal_pos.mpr hxpos).ne' hx0
    rw [ae_iff] at hbot; simpa [Measure.restrict_apply_univ] using hbot
  have hpos0 : ν {x | 0 < hp x} = 0 := hnull_half hp hm hp_meas hm_meas hρ_eq fun x hx ↦ by
    have hx' : 0 < h₀ x := by contrapose! hx; simp [hp, hx]
    simp [hm, hx'.le]
  have hneg0 : ν {x | 0 < hm x} = 0 := hnull_half hm hp hm_meas hp_meas hρ_eq.symm fun x hx ↦ by
    have hx' : h₀ x < 0 := by contrapose! hx; simp [hm, hx]
    simp [hp, hx'.le]
  have hh₀_zero : h₀ =ᵐ[ν] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hpos0 hneg0)
    rcases lt_trichotomy (h₀ x) 0 with hlt | heq | hgt
    · exact Or.inr (by simp [hm, hlt])
    · exact False.elim (hx heq)
    · exact Or.inl (by simp [hp, hgt])
  exact Lp.ext_iff.mpr (hh₀_ae.trans (hh₀_zero.trans (Lp.coeFn_zero ℝ 2 ν).symm))

private def linCyl {ι : Type*} [Fintype ι] {M : ℕ} (u : Fin M → ι → ℝ) (y : ℕ → ι → ℝ) : ℝ :=
  ∑ s : Fin M, ∑ i : ι, u s i * y s.val i

private lemma measurable_linCyl {ι : Type*} [Fintype ι] {M : ℕ} (u : Fin M → ι → ℝ) :
    Measurable (linCyl u) :=
  Finset.measurable_sum Finset.univ fun s _ ↦ Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.mul ((measurable_pi_apply i).comp (measurable_pi_apply s.val))

private lemma dense_span_cos_linCyl {ι : Type*} [Fintype ι]
    (μ : Measure (ℕ → ι → ℝ)) [IsProbabilityMeasure μ] :
    (Submodule.span ℝ
      {f : Lp ℝ 2 μ | ∃ (M : ℕ) (u : Fin M → ι → ℝ) (α₀ : ℝ),
        f = (memLp_cos_comp μ (measurable_linCyl u) α₀).toLp
          (fun y ↦ Real.cos (linCyl u y + α₀))}).topologicalClosure = ⊤ := by
  let α := ι → ℝ
  set G_cyl : Set (Lp ℝ 2 μ) :=
    {f : Lp ℝ 2 μ | ∃ (M : ℕ) (u : Fin M → ι → ℝ) (α₀ : ℝ),
      f = (memLp_cos_comp μ (measurable_linCyl u) α₀).toLp (fun y ↦ Real.cos (linCyl u y + α₀))}
  let K : Submodule ℝ (Lp ℝ 2 μ) := (Submodule.span ℝ G_cyl).topologicalClosure
  have hK_closed : IsClosed (K : Set (Lp ℝ 2 μ)) := Submodule.isClosed_topologicalClosure _
  have hprefix_ind : ∀ (M : ℕ) {B : Set (Fin M → α)} (hB : MeasurableSet B),
      indicatorConstLp 2 ((TauCeti.Probability.measurable_prefixProj M) hB)
        (measure_ne_top μ _) (1 : ℝ) ∈ K := by
    intro M B hB; let π_M := TauCeti.Probability.prefixProj α M
    have hπ_mp : MeasurePreserving π_M μ (μ.map π_M) :=
      ⟨TauCeti.Probability.measurable_prefixProj M, rfl⟩
    have _ : IsProbabilityMeasure (μ.map π_M) :=
      (Measure.isProbabilityMeasure_map_iff hπ_mp.measurable.aemeasurable).mpr inferInstance
    let pull : Lp ℝ 2 (μ.map π_M) →ₗᵢ[ℝ] Lp ℝ 2 μ := Lp.compMeasurePreservingₗᵢ ℝ π_M hπ_mp
    set G_M : Set (Lp ℝ 2 (μ.map π_M)) :=
      {u | ∃ (L : StrongDual ℝ (Fin M → α)) (α₀ : ℝ),
        u = (memLp_cos_comp (μ.map π_M) L.continuous.measurable α₀).toLp
          (fun z ↦ Real.cos (L z + α₀))}
    have hmap_gen : ∀ u ∈ G_M, pull u ∈ K := by
      rintro _ ⟨L, α₀, rfl⟩; classical
      let u_wt : Fin M → ι → ℝ := fun s i ↦ L (Pi.single s (Pi.single i 1))
      have hL_eq : ∀ z : Fin M → α, L z = ∑ s : Fin M, ∑ i : ι, u_wt s i * z s i := fun z ↦ by
        conv_lhs => rw [← Finset.univ_sum_single z]
        rw [map_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hs_eq : (∑ i : ι, Pi.single (M := fun _ : Fin M ↦ ι → ℝ) s (Pi.single i (z s i))) =
            Pi.single (M := fun _ : Fin M ↦ ι → ℝ) s (z s) := by
          ext s' i'; simp only [Finset.sum_apply, Pi.single_apply]
          by_cases hs' : s' = s <;> [subst hs'; skip] <;> simp [*, -Finset.sum_apply]
          rfl
        rw [← hs_eq, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hs : Pi.single (M := fun _ : Fin M ↦ ι → ℝ) s (Pi.single i (z s i)) =
            z s i • Pi.single (M := fun _ : Fin M ↦ ι → ℝ) s (Pi.single i (1 : ℝ)) := by
          ext s' i'; by_cases hs' : s' = s <;> [subst hs'; skip]
          · by_cases hi' : i' = i <;> simp [hi']
          · simp [hs']
        rw [hs, map_smul, smul_eq_mul, mul_comm]
      have hp_eq : pull ((memLp_cos_comp (μ.map π_M) L.continuous.measurable α₀).toLp
          (fun z ↦ Real.cos (L z + α₀))) =
          (memLp_cos_comp μ (measurable_linCyl u_wt) α₀).toLp
            (fun y ↦ Real.cos (linCyl u_wt y + α₀)) := by
        rw [Lp.ext_iff, Lp.compMeasurePreservingₗᵢ_apply]
        refine (Lp.coeFn_compMeasurePreserving _ hπ_mp).trans <|
          (hπ_mp.quasiMeasurePreserving.ae_eq_comp
            (memLp_cos_comp (μ.map π_M) L.continuous.measurable α₀).coeFn_toLp).trans ?_
        filter_upwards [(memLp_cos_comp μ (measurable_linCyl u_wt) α₀).coeFn_toLp] with y hy
        dsimp only [Function.comp_apply] at hy ⊢; rw [hy, hL_eq]; rfl
      rw [hp_eq]; exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨M, u_wt, α₀, rfl⟩)
    let K_pre : Submodule ℝ (Lp ℝ 2 (μ.map π_M)) := K.comap pull.toLinearMap
    have htop : K_pre = ⊤ := top_unique <| dense_span_cos_strongDual (μ.map π_M) ▸
      (Submodule.span ℝ G_M).topologicalClosure_minimal
        (Submodule.span_le.mpr hmap_gen) (hK_closed.preimage pull.continuous)
    have hin : pull (indicatorConstLp 2 hB (measure_ne_top _ _) (1 : ℝ)) ∈ K := by
      change indicatorConstLp 2 hB (measure_ne_top _ _) (1 : ℝ) ∈ K_pre
      rw [htop]; exact Submodule.mem_top
    have hind_eq : pull (indicatorConstLp 2 hB (measure_ne_top _ _) (1 : ℝ)) =
        indicatorConstLp 2 (hπ_mp.measurable hB) (measure_ne_top μ _) (1 : ℝ) := by
      rw [Lp.compMeasurePreservingₗᵢ_apply, Lp.ext_iff]
      refine (Lp.coeFn_compMeasurePreserving _ hπ_mp).trans ?_
      filter_upwards [hπ_mp.quasiMeasurePreserving.ae_eq_comp
        (indicatorConstLp_coeFn (μ := μ.map π_M) (p := 2) (hs := hB)
          (hμs := measure_ne_top _ _) (c := (1 : ℝ))),
        indicatorConstLp_coeFn (μ := μ) (p := 2) (hs := hπ_mp.measurable hB)
          (hμs := measure_ne_top μ _) (c := (1 : ℝ))] with y h1 h2
      rw [h1, Function.comp_apply, h2]; rfl
    rwa [hind_eq] at hin
  have hind_all : ∀ {A : Set (ℕ → α)} (hA : MeasurableSet A),
      indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ) ∈ K := by
    intro A hA; rw [← SetLike.mem_coe, ← hK_closed.closure_eq, Metric.mem_closure_iff]; intro ε hε
    obtain ⟨F, S, hS, hdiff⟩ :=
      TauCeti.MeasureTheory.exists_cylinder_measure_symmDiff_lt (ρ := μ) hA.nullMeasurableSet
        (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (half_pos hε)))
    let M : ℕ := F.sup id + 1
    let res : (Fin M → α) → (∀ t : F, α) := fun z t ↦
      z ⟨t.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) t.prop)⟩
    have hres_meas : Measurable res := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    have hcyl_eq : MeasureTheory.cylinder (α := fun _ : ℕ ↦ α) F S =
        TauCeti.Probability.prefixProj α M ⁻¹' (res ⁻¹' S) := by ext y; rfl
    have hCyl_meas : MeasurableSet (MeasureTheory.cylinder (α := fun _ : ℕ ↦ α) F S) := by
      rw [hcyl_eq]; exact (TauCeti.Probability.measurable_prefixProj M) (hres_meas hS)
    let u_cyl := indicatorConstLp 2 hCyl_meas (measure_ne_top μ _) (1 : ℝ)
    have hu_mem : u_cyl ∈ K := by
      rw [show u_cyl = indicatorConstLp 2
          ((TauCeti.Probability.measurable_prefixProj M) (hres_meas hS))
          (measure_ne_top μ _) (1 : ℝ) from by
        rw [Lp.ext_iff]; refine indicatorConstLp_coeFn.trans ?_
        filter_upwards [indicatorConstLp_coeFn (μ := μ) (p := 2)
          (hs := (TauCeti.Probability.measurable_prefixProj M) (hres_meas hS))
          (hμs := measure_ne_top μ _) (c := (1 : ℝ))] with y hy; rw [hy, hcyl_eq]]
      exact hprefix_ind M (hres_meas hS)
    refine ⟨u_cyl, hu_mem, ?_⟩; rw [dist_comm, dist_eq_norm]
    have hlp_sq : ‖u_cyl - indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ)‖ ^ 2 =
        μ.real (symmDiff (MeasureTheory.cylinder (α := fun _ : ℕ ↦ α) F S) A) := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine (integral_congr_ae ?_).trans (integral_indicator_one (hCyl_meas.symmDiff hA))
      filter_upwards [Lp.coeFn_sub u_cyl (indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ)),
        indicatorConstLp_coeFn (μ := μ) (p := 2) (hs := hCyl_meas)
          (hμs := measure_ne_top μ _) (c := (1 : ℝ)),
        indicatorConstLp_coeFn (μ := μ) (p := 2) (hs := hA)
          (hμs := measure_ne_top μ A) (c := (1 : ℝ))] with y hy hcy hay
      dsimp only [Pi.sub_apply] at hy; rw [RCLike.inner_apply, conj_trivial, hy, hcy, hay]
      by_cases hc : y ∈ MeasureTheory.cylinder (α := fun _ : ℕ ↦ α) F S <;>
        by_cases ha : y ∈ A <;> simp [hc, ha, Set.mem_symmDiff]
    have hle := Real.sqrt_le_sqrt (hlp_sq ▸ ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) hdiff.le :
      ‖u_cyl - indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ)‖ ^ 2 ≤ (ε / 2) ^ 2)
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (half_pos hε).le] at hle
    exact hle.trans_lt (half_lt_self hε)
  change K = ⊤; rw [eq_top_iff]; intro w _
  exact Lp.induction ENNReal.ofNat_ne_top (motive := fun u ↦ u ∈ K)
    (fun c A hA hμA ↦ by
      rw [Lp.simpleFunc.coe_indicatorConst, show indicatorConstLp 2 hA hμA.ne c =
          c • indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ) from by
        rw [Lp.ext_iff]; refine indicatorConstLp_coeFn.trans ?_
        filter_upwards [Lp.coeFn_smul c (indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ)),
          indicatorConstLp_coeFn (μ := μ) (p := 2) (hs := hA)
            (hμs := measure_ne_top μ A) (c := (1 : ℝ))] with y h1 h2
        rw [h1, Pi.smul_apply, h2, smul_eq_mul]
        change A.indicator (fun _ ↦ c) y = c * A.indicator (fun _ ↦ (1 : ℝ)) y
        by_cases hy : y ∈ A <;> simp [hy]]
      exact K.smul_mem c (hind_all hA))
    (fun _ _ _ _ _ hu hv ↦ K.add_mem hu hv) hK_closed w

private lemma hasGaussianLaw_sum_pathLaw {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {Y : ℕ → Ω → ι → ℝ} {P : Measure Ω} (hY : IsStationaryGaussianProcess Y P)
    {K : ℕ} (τ : Fin K → ℕ) (c : Fin K → ι → ℝ) :
    HasGaussianLaw (fun y : ℕ → ι → ℝ ↦ ∑ k : Fin K, ∑ i : ι, c k i * y (τ k) i)
      (TauCeti.Probability.pathLaw P Y) := by
  let g : (ℕ → ι → ℝ) → ℝ := fun y ↦ ∑ k : Fin K, ∑ i : ι, c k i * y (τ k) i
  have hg_meas : Measurable g :=
    Finset.measurable_sum Finset.univ fun k _ ↦ Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul ((measurable_pi_apply i).comp (measurable_pi_apply (τ k)))
  let L : (Finset.univ.image τ → ι → ℝ) →L[ℝ] ℝ :=
    ∑ k : Fin K, ∑ i : ι, c k i •
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset.univ.image τ ↦ ι → ℝ)
          ⟨τ k, Finset.mem_image_of_mem τ (Finset.mem_univ k)⟩))
  refine ⟨hg_meas.aemeasurable, ?_⟩
  rw [TauCeti.Probability.pathLaw_def, AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable
    hY.isStationaryProcess.aemeasurable_path]
  convert ((hY.isGaussianProcess.hasGaussianLaw _).map_fun L).isGaussian_map using 2
  ext ω; simp [g, L]

private lemma integral_cos_add_hasGaussianLaw {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {Z : X → ℝ} (hZ : HasGaussianLaw Z μ) (γ : ℝ) :
    (∫ y, Real.cos (Z y + γ) ∂μ) = Real.exp (-Var[Z; μ] / 2) * Real.cos (μ[Z] + γ) := by
  have h1 := hZ.charFun_map_eq (1 : ℝ)
  have hcont : Continuous (fun x : ℝ ↦ Complex.exp ((1 : ℝ) * x * Complex.I)) := by fun_prop
  rw [charFun_apply_real, integral_map hZ.aemeasurable hcont.aestronglyMeasurable] at h1
  have hchar : (∫ y, Complex.exp ((Z y : ℂ) * Complex.I) ∂μ) =
      Complex.exp (((μ[Z] : ℝ) : ℂ) * Complex.I - (Var[Z; μ] : ℂ) / 2) := by
    simpa [RCLike.inner_apply, conj_trivial] using h1
  have hcont_c : Continuous fun x : ℝ ↦ Complex.exp (((x + γ : ℝ) : ℂ) * Complex.I) := by fun_prop
  have hint_exp : Integrable (fun y ↦ Complex.exp (((Z y + γ : ℝ) : ℂ) * Complex.I)) μ :=
    Integrable.of_bound
      (hcont_c.measurable.comp_aemeasurable hZ.aemeasurable).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have hlhs : Complex.reCLM (∫ y, Complex.exp (((Z y + γ : ℝ) : ℂ) * Complex.I) ∂μ) =
      (∫ y, Complex.exp ((γ : ℂ) * Complex.I) * Complex.exp ((Z y : ℂ) * Complex.I) ∂μ).re := by
    simp only [Complex.reCLM_apply]; congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hrhs : (Complex.exp ((γ : ℂ) * Complex.I) *
      Complex.exp (((μ[Z] : ℝ) : ℂ) * Complex.I - (Var[Z; μ] : ℂ) / 2)).re =
      Real.exp (-Var[Z; μ] / 2) * Real.cos (μ[Z] + γ) := by
    rw [← Complex.exp_add, show (γ : ℂ) * Complex.I + (((μ[Z] : ℝ) : ℂ) * Complex.I -
        (Var[Z; μ] : ℂ) / 2) = ((-Var[Z; μ] / 2 : ℝ) : ℂ) +
        ((μ[Z] + γ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  calc (∫ y, Real.cos (Z y + γ) ∂μ)
      = ∫ y, (Complex.reCLM (Complex.exp (((Z y + γ : ℝ) : ℂ) * Complex.I))) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
          dsimp only; rw [Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re])
    _ = Complex.reCLM (∫ y, Complex.exp (((Z y + γ : ℝ) : ℂ) * Complex.I) ∂μ) :=
        Complex.reCLM.integral_comp_comm hint_exp
    _ = _ := by rw [hlhs, integral_const_mul, hchar, hrhs]

private lemma abs_cos_cov_defect_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {A B : X → ℝ} (hAm : Measurable A) (hBm : Measurable B)
    (hA : HasGaussianLaw A μ) (hB : HasGaussianLaw B μ)
    (hAB_pos : HasGaussianLaw (fun y ↦ A y + B y) μ)
    (hAB_neg : HasGaussianLaw (fun y ↦ A y - B y) μ) (α₀ β₀ : ℝ) :
    2 * |(∫ y, Real.cos (A y + α₀) * Real.cos (B y + β₀) ∂μ) -
        (∫ y, Real.cos (A y + α₀) ∂μ) * (∫ y, Real.cos (B y + β₀) ∂μ)| ≤
      |Real.exp (-cov[A, B; μ]) - 1| + |Real.exp (cov[A, B; μ]) - 1| := by
  have hint_c : ∀ {Z : X → ℝ}, Measurable Z → Integrable (fun y ↦ Real.cos (Z y)) μ := fun hZ ↦
    Integrable.of_bound (Real.continuous_cos.measurable.comp hZ).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have htrig : ∀ a b c d : ℝ, 2 * (Real.cos (a + c) * Real.cos (b + d)) =
      Real.cos ((a + b) + (c + d)) + Real.cos ((a - b) + (c - d)) := fun a b c d ↦ by
    have hp := Real.cos_add (a + c) (b + d); have hm := Real.cos_sub (a + c) (b + d)
    rw [show a + c + (b + d) = (a + b) + (c + d) by ring] at hp
    rw [show a + c - (b + d) = (a - b) + (c - d) by ring] at hm; linarith
  have hint_lhs : (2 * ∫ y, Real.cos (A y + α₀) * Real.cos (B y + β₀) ∂μ) =
      (∫ y, Real.cos ((A y + B y) + (α₀ + β₀)) ∂μ) +
        (∫ y, Real.cos ((A y - B y) + (α₀ - β₀)) ∂μ) := by
    rw [← integral_const_mul]
    exact (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ htrig _ _ _ _)).trans
      (integral_add (hint_c ((hAm.add hBm).add_const _)) (hint_c ((hAm.sub hBm).add_const _)))
  have hdiff : 2 * ((∫ y, Real.cos (A y + α₀) * Real.cos (B y + β₀) ∂μ) -
      (∫ y, Real.cos (A y + α₀) ∂μ) * (∫ y, Real.cos (B y + β₀) ∂μ)) =
      Real.exp (-((Var[A; μ] + Var[B; μ]) / 2)) *
        ((Real.exp (-cov[A, B; μ]) - 1) * Real.cos ((μ[A] + μ[B]) + (α₀ + β₀)) +
          (Real.exp (cov[A, B; μ]) - 1) * Real.cos ((μ[A] - μ[B]) + (α₀ - β₀))) := by
    rw [mul_sub, hint_lhs, integral_cos_add_hasGaussianLaw hAB_pos,
      integral_cos_add_hasGaussianLaw hAB_neg, integral_cos_add_hasGaussianLaw hA,
      integral_cos_add_hasGaussianLaw hB, integral_add hA.integrable hB.integrable,
      integral_sub hA.integrable hB.integrable, variance_fun_add hA.memLp_two hB.memLp_two,
      variance_fun_sub hA.memLp_two hB.memLp_two]
    have he1 : Real.exp (-(Var[A; μ] + 2 * cov[A, B; μ] + Var[B; μ]) / 2) =
        Real.exp (-((Var[A; μ] + Var[B; μ]) / 2)) * Real.exp (-cov[A, B; μ]) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-(Var[A; μ] - 2 * cov[A, B; μ] + Var[B; μ]) / 2) =
        Real.exp (-((Var[A; μ] + Var[B; μ]) / 2)) * Real.exp (cov[A, B; μ]) := by
      rw [← Real.exp_add]; congr 1; ring
    have he3 : Real.exp (-Var[A; μ] / 2) * Real.exp (-Var[B; μ] / 2) =
        Real.exp (-((Var[A; μ] + Var[B; μ]) / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he1, he2, show 2 * (Real.exp (-Var[A; μ] / 2) * Real.cos (μ[A] + α₀) *
        (Real.exp (-Var[B; μ] / 2) * Real.cos (μ[B] + β₀))) =
        (Real.exp (-Var[A; μ] / 2) * Real.exp (-Var[B; μ] / 2)) *
          (2 * (Real.cos (μ[A] + α₀) * Real.cos (μ[B] + β₀))) by ring, he3, htrig]
    ring
  rw [← abs_of_pos (two_pos : (0 : ℝ) < 2), ← abs_mul, hdiff, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  have h1 : |(Real.exp (-cov[A, B; μ]) - 1) * Real.cos ((μ[A] + μ[B]) + (α₀ + β₀))| ≤
      |Real.exp (-cov[A, B; μ]) - 1| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have h2 : |(Real.exp (cov[A, B; μ]) - 1) * Real.cos ((μ[A] - μ[B]) + (α₀ - β₀))| ≤
      |Real.exp (cov[A, B; μ]) - 1| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2))
    (Real.exp_pos _).le).trans (mul_le_of_le_one_left (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (Real.exp_le_one_iff.mpr (by linarith [variance_nonneg A μ, variance_nonneg B μ])))

private lemma isometry_iterate_finset_sum {H ι : Type*} [NormedAddCommGroup H]
    [Module ℝ H] (V : H →ₗᵢ[ℝ] H) (n : ℕ) (s : Finset ι) (φ : ι → H) :
    V^[n] (∑ i ∈ s, φ i) = ∑ i ∈ s, V^[n] (φ i) := by
  let iterAdd : H →+ H := Nat.rec (AddMonoidHom.id H)
    (fun _ ih ↦ V.toLinearMap.toAddMonoidHom.comp ih) n
  have heq : ∀ x, iterAdd x = V^[n] x := fun x ↦ by
    induction n with | zero => rfl | succ k ih => simp [iterAdd, Function.iterate_succ_apply', ih]
  simpa only [heq] using map_sum iterAdd φ s

private lemma compMeasurePreserving_iterate_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X → X} (hT : MeasurePreserving T μ μ) (u : Lp ℝ 2 μ) (k : ℕ) :
    ⇑((Lp.compMeasurePreservingₗᵢ ℝ T hT)^[k] u) =ᵐ[μ] fun y ↦ u (T^[k] y) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Lp.compMeasurePreservingₗᵢ_apply]
    refine (Lp.coeFn_compMeasurePreserving _ hT).trans ?_
    filter_upwards [hT.quasiMeasurePreserving.ae_eq_comp ih] with y hy
    exact hy.trans (by dsimp only [Function.comp_apply]; rw [← Function.iterate_succ_apply T m y])

/-- **Maruyama–Grenander–Rozanov sufficiency (weak mixing).** If a stationary Gaussian process
`Y : ℕ → Ω → ι → ℝ` (`[Fintype ι]`) admits an atomless spectral measure family `ν`, then the
one-sided shift `TauCeti.Probability.shift (ι → ℝ)` is weakly mixing on `pathLaw P Y`. -/
theorem IsStationaryGaussianProcess.isWeaklyMixing_shift_of_forall_nullSingletonClass
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {Y : ℕ → Ω → ι → ℝ} {P : Measure Ω}
    {ν : (ι → ℝ) → Measure (AddCircle (2 * Real.pi))}
    (hY : IsStationaryGaussianProcess Y P) (hν : HasSpectralMeasureFamily Y P ν)
    (hatom : ∀ v : ι → ℝ, NullSingletonClass (ν v)) :
    MeasureTheory.IsWeaklyMixing (TauCeti.Probability.shift (ι → ℝ))
      (TauCeti.Probability.pathLaw P Y) := by
  let α := ι → ℝ; let T := TauCeti.Probability.shift α; let μ := TauCeti.Probability.pathLaw P Y
  have _ : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hY.isStationaryProcess.aemeasurable_path).mpr
      inferInstance
  have hT : MeasurePreserving T μ μ := hY.isStationaryProcess.measurePreserving_shift
  let V : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ := Lp.compMeasurePreservingₗᵢ ℝ T hT
  have hV_iter_ae : ∀ (u : Lp ℝ 2 μ) (k : ℕ), ⇑(V^[k] u) =ᵐ[μ] fun y ↦ u (T^[k] y) :=
    compMeasurePreserving_iterate_ae hT
  have hcoord_lp : ∀ u : ι → ℝ,
      MemLp (fun y : ℕ → α ↦ (∑ i : ι, u i * y 0 i) - ∫ y', (∑ i : ι, u i * y' 0 i) ∂μ) 2 μ := by
    intro u
    have hm : Measurable (fun y : ℕ → α ↦ ∑ i : ι, u i * y 0 i) :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul ((measurable_pi_apply i).comp (measurable_pi_apply 0))
    refine (MemLp.sub ?_ (memLp_const _))
    change MemLp _ 2 (TauCeti.Probability.pathLaw P Y)
    rw [TauCeti.Probability.pathLaw_def,
      memLp_map_measure_iff hm.aestronglyMeasurable hY.isStationaryProcess.aemeasurable_path]
    exact (hν u).memLp 0
  let f_coord : (ι → ℝ) → Lp ℝ 2 μ := fun u ↦
    (hcoord_lp u).toLp (fun y ↦ (∑ i : ι, u i * y 0 i) - ∫ y', (∑ i : ι, u i * y' 0 i) ∂μ)
  have hf_auto : ∀ (u : ι → ℝ) (g : Lp ℝ 2 μ),
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |⟪V^[n] (f_coord u), g⟫_ℝ|)
        atTop (𝓝 0) := by
    intro u g; refine tendsto_cesaro_abs_inner_isometry V (tendsto_cesaro_abs_of_sq ?_) g
    have _ : IsFiniteMeasure (ν u) := (hν u).isFiniteMeasure
    obtain ⟨hfin_sym, hno_iff, hfour_sym⟩ := symmetrizeAddCircle_properties (ν u)
    have _ : IsFiniteMeasure (symmetrizeAddCircle (ν u)) := hfin_sym
    refine ((nullSingletonClass_iff_tendsto_cesaro_fourier_sq_zero
      (symmetrizeAddCircle (ν u))).mp (hno_iff.mpr (hatom u))).congr fun N ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hinner_cov : ⟪V^[n] (f_coord u), f_coord u⟫_ℝ =
        cov[fun ω ↦ ∑ i : ι, u i * Y n ω i, fun ω ↦ ∑ i : ι, u i * Y 0 ω i; P] := by
      have hm : ∀ k, Measurable (fun y : ℕ → α ↦ ∑ i : ι, u i * y k i) := fun k ↦
        Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_const.mul ((measurable_pi_apply i).comp (measurable_pi_apply k))
      have hint_eq : (∫ y : ℕ → α, (∑ i : ι, u i * y 0 i) ∂μ) =
          ∫ ω, (∑ i : ι, u i * Y 0 ω i) ∂P :=
        integral_map hY.isStationaryProcess.aemeasurable_path (hm 0).aestronglyMeasurable
      have hint_n : ∫ ω, (∑ i : ι, u i * Y n ω i) ∂P = ∫ ω, (∑ i : ι, u i * Y 0 ω i) ∂P :=
        (hY.isStationaryProcess.comp_measurable (Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_const.mul (measurable_pi_apply i))).integral_eq n
      rw [L2.inner_def]
      rw [show (∫ y : ℕ → α, ⟪(V^[n] (f_coord u)) y, (f_coord u) y⟫_ℝ ∂μ) = ∫ y : ℕ → α,
          ((∑ i : ι, u i * y n i) - ∫ y', (∑ i : ι, u i * y' 0 i) ∂μ) *
            ((∑ i : ι, u i * y 0 i) - ∫ y', (∑ i : ι, u i * y' 0 i) ∂μ) ∂μ from
        integral_congr_ae <| by
          filter_upwards [(hV_iter_ae (f_coord u) n).trans
            ((hT.iterate n).quasiMeasurePreserving.ae_eq_comp (hcoord_lp u).coeFn_toLp),
            (hcoord_lp u).coeFn_toLp] with y hy1 hy2
          rw [RCLike.inner_apply, conj_trivial, hy1, hy2]
          dsimp only [Function.comp_apply, T]
          rw [TauCeti.Probability.shift_iterate_apply, zero_add, mul_comm]]
      have hint_map : (∫ y : ℕ → α,
          ((∑ i : ι, u i * y n i) - ∫ y' : ℕ → α, (∑ i : ι, u i * y' 0 i) ∂μ) *
            ((∑ i : ι, u i * y 0 i) - ∫ y' : ℕ → α, (∑ i : ι, u i * y' 0 i) ∂μ) ∂μ) =
          ∫ ω, ((∑ i : ι, u i * Y n ω i) - ∫ ω', (∑ i : ι, u i * Y 0 ω' i) ∂P) *
            ((∑ i : ι, u i * Y 0 ω i) - ∫ ω', (∑ i : ι, u i * Y 0 ω' i) ∂P) ∂P := by
        rw [hint_eq]
        exact integral_map hY.isStationaryProcess.aemeasurable_path
          (((hm n).sub_const _).mul ((hm 0).sub_const _)).aestronglyMeasurable
      rw [hint_map, covariance]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by rw [hint_n])
    rw [hfour_sym (n : ℤ), Complex.norm_real, Real.norm_eq_abs, sq_abs, ← (hν u).cov_eq n,
      hinner_cov]
  set G_cyl : Set (Lp ℝ 2 μ) :=
    {f : Lp ℝ 2 μ | ∃ (M : ℕ) (u : Fin M → ι → ℝ) (α₀ : ℝ),
      f = (memLp_cos_comp μ (measurable_linCyl u) α₀).toLp (fun y ↦ Real.cos (linCyl u y + α₀))}
  have hlin_centered : ∀ {M : ℕ} (u : Fin M → ι → ℝ) (n : ℕ),
      ⇑(V^[n] (∑ s : Fin M, V^[s.val] (f_coord (u s)))) =ᵐ[μ]
        fun y ↦ linCyl u (T^[n] y) - μ[linCyl u ∘ T^[n]] := by
    intro M u n; rw [isometry_iterate_finset_sum]
    have hall : ∀ s : Fin M, ⇑(V^[n] (V^[s.val] (f_coord (u s)))) =ᵐ[μ]
        fun y ↦ (∑ i : ι, u s i * y (s.val + n) i) - ∫ y', (∑ i : ι, u s i * y' 0 i) ∂μ := by
      intro s; rw [← Function.iterate_add_apply, add_comm n s.val]
      filter_upwards [(hV_iter_ae (f_coord (u s)) (s.val + n)).trans
        ((hT.iterate (s.val + n)).quasiMeasurePreserving.ae_eq_comp
          (hcoord_lp (u s)).coeFn_toLp)] with y hy
      rw [hy]; dsimp only [Function.comp_apply]
      rw [show T^[s.val + n] y 0 = y (s.val + n) from by
        rw [TauCeti.Probability.shift_iterate_apply]; simp]
    have hint_lin : μ[linCyl u ∘ T^[n]] = ∑ s : Fin M, ∫ y', (∑ i : ι, u s i * y' 0 i) ∂μ := by
      change ∫ x, linCyl u (T^[n] x) ∂μ = _
      rw [(integral_map (hT.iterate n).measurable.aemeasurable
        (measurable_linCyl u).aestronglyMeasurable).symm.trans (by rw [(hT.iterate n).map_eq])]
      unfold linCyl
      rw [integral_finsetSum Finset.univ fun s _ ↦
        ((hasGaussianLaw_sum_pathLaw hY (fun _ : Fin 1 ↦ s.val)
          (fun _ ↦ u s)).integrable).congr (Filter.Eventually.of_forall fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hm0 : Measurable (fun y : ℕ → α ↦ ∑ i : ι, u s i * y 0 i) :=
        Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_const.mul ((measurable_pi_apply i).comp (measurable_pi_apply 0))
      rw [show (∫ y, (∑ i : ι, u s i * y (s.val) i) ∂μ) =
        ∫ y, (∑ i : ι, u s i * (T^[s.val] y) 0 i) ∂μ from integral_congr_ae
        (Filter.Eventually.of_forall fun y ↦ by simp [T, TauCeti.Probability.shift_iterate_apply]),
        ← integral_map (hT.iterate s.val).measurable.aemeasurable hm0.aestronglyMeasurable,
        (hT.iterate s.val).map_eq]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        (fun s : Fin M ↦ V^[n] (V^[s.val] (f_coord (u s)))), ae_all_iff.mpr hall] with y hy1 hy2
    rw [hy1, hint_lin]; simp_rw [hy2, Finset.sum_sub_distrib]
    congr 1; simp [linCyl, T, TauCeti.Probability.shift_iterate_apply]
  have hG_mix : ∀ f ∈ G_cyl, ∀ g ∈ G_cyl,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        |⟪V^[n] f, g⟫_ℝ - (∫ y, f y ∂μ) * (∫ y, g y ∂μ)|) atTop (𝓝 0) := by
    rintro _ ⟨M₁, u, α₀, rfl⟩ _ ⟨M₂, w, β₀, rfl⟩
    let fA : Lp ℝ 2 μ := ∑ s : Fin M₁, V^[s.val] (f_coord (u s))
    let fB : Lp ℝ 2 μ := ∑ r : Fin M₂, V^[r.val] (f_coord (w r))
    have hcov_lin : ∀ n : ℕ, cov[linCyl u ∘ T^[n], linCyl w; μ] = ⟪V^[n] fA, fB⟫_ℝ := fun n ↦ by
      rw [L2.inner_def, covariance]; refine (integral_congr_ae ?_).symm
      filter_upwards [hlin_centered u n, hlin_centered w 0] with y hyA hyB
      have hfB : ⇑fB y = linCyl w y - μ[linCyl w] := by simpa [fB] using hyB
      rw [RCLike.inner_apply, conj_trivial, hyA, hfB]; dsimp only [Function.comp_apply]; ring
    have hcov_cesaro : Tendsto
        (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |cov[linCyl u ∘ T^[n], linCyl w; μ]|)
        atTop (𝓝 0) := by
      have hrhs : Tendsto (fun N : ℕ ↦ ∑ s : Fin M₁,
          ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |⟪V^[n + s.val] (f_coord (u s)), fB⟫_ℝ|))
          atTop (𝓝 0) := by
        have hsum_zero : ∀ S : Finset (Fin M₁), Tendsto (fun N : ℕ ↦ ∑ s ∈ S,
            ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |⟪V^[n + s.val] (f_coord (u s)), fB⟫_ℝ|))
            atTop (𝓝 0) := fun S ↦ by
          classical
          induction S using Finset.induction_on with
          | empty => simp
          | @insert s S hs ih =>
            simp_rw [Finset.sum_insert hs]
            simpa only [add_zero] using
              (tendsto_cesaro_shift_zero (fun _ ↦ abs_nonneg _) (hf_auto (u s) fB) s.val).add ih
        exact hsum_zero Finset.univ
      refine squeeze_zero (fun N ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) (fun N ↦ ?_) hrhs
      rw [← Finset.mul_sum, ← Finset.sum_comm]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_) (by positivity)
      rw [hcov_lin n, isometry_iterate_finset_sum, sum_inner]
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun s _ ↦ by rw [Function.iterate_add_apply])
    have hcov_bdd : ∀ n : ℕ, |cov[linCyl u ∘ T^[n], linCyl w; μ]| ≤ ‖fA‖ * ‖fB‖ := fun n ↦ by
      rw [hcov_lin n]
      have hnorm : ‖V^[n] fA‖ = ‖fA‖ := by
        induction n with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', V.norm_map, ih]
      exact (abs_real_inner_le_norm _ _).trans_eq (by rw [hnorm])
    have hexp_pos := tendsto_cesaro_exp_sub_one_real
      (a := fun n ↦ -cov[linCyl u ∘ T^[n], linCyl w; μ])
      (fun n ↦ by rw [abs_neg]; exact hcov_bdd n) (by simpa only [abs_neg] using hcov_cesaro)
    have hexp_neg := tendsto_cesaro_exp_sub_one_real hcov_bdd hcov_cesaro
    refine squeeze_zero
      (fun N ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      (fun N ↦ ?_) (by simpa using (hexp_pos.add hexp_neg).div_const 2)
    rw [← mul_add, ← Finset.sum_add_distrib, le_div_iff₀ two_pos, mul_comm _ (2 : ℝ),
      ← mul_assoc, mul_comm (2 : ℝ) (N : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_) (by positivity)
    let A : (ℕ → α) → ℝ := linCyl u ∘ T^[n]; let B : (ℕ → α) → ℝ := linCyl w
    have hlhs_eq :
        ⟪V^[n] ((memLp_cos_comp μ (measurable_linCyl u) α₀).toLp
            (fun y ↦ Real.cos (linCyl u y + α₀))),
          (memLp_cos_comp μ (measurable_linCyl w) β₀).toLp
            (fun y ↦ Real.cos (linCyl w y + β₀))⟫_ℝ -
        (∫ y, ((memLp_cos_comp μ (measurable_linCyl u) α₀).toLp
            (fun y ↦ Real.cos (linCyl u y + α₀))) y ∂μ) *
          (∫ y, ((memLp_cos_comp μ (measurable_linCyl w) β₀).toLp
            (fun y ↦ Real.cos (linCyl w y + β₀))) y ∂μ) =
        (∫ y, Real.cos (A y + α₀) * Real.cos (B y + β₀) ∂μ) -
          (∫ y, Real.cos (A y + α₀) ∂μ) * (∫ y, Real.cos (B y + β₀) ∂μ) := by
      have hi1 : ⟪V^[n] ((memLp_cos_comp μ (measurable_linCyl u) α₀).toLp
          (fun y ↦ Real.cos (linCyl u y + α₀))),
          (memLp_cos_comp μ (measurable_linCyl w) β₀).toLp
            (fun y ↦ Real.cos (linCyl w y + β₀))⟫_ℝ =
          ∫ y, Real.cos (A y + α₀) * Real.cos (B y + β₀) ∂μ := by
        rw [L2.inner_def]; refine (integral_congr_ae ?_).symm
        filter_upwards [(hV_iter_ae _ n).trans
          ((hT.iterate n).quasiMeasurePreserving.ae_eq_comp
            (memLp_cos_comp μ (measurable_linCyl u) α₀).coeFn_toLp),
          (memLp_cos_comp μ (measurable_linCyl w) β₀).coeFn_toLp] with y hyA hyB
        rw [RCLike.inner_apply, conj_trivial, hyA, hyB]
        dsimp only [A, B, Function.comp_apply]; ring
      have hiA : (∫ y, ((memLp_cos_comp μ (measurable_linCyl u) α₀).toLp
          (fun y ↦ Real.cos (linCyl u y + α₀))) y ∂μ) = ∫ y, Real.cos (A y + α₀) ∂μ := by
        refine (integral_congr_ae (memLp_cos_comp μ (measurable_linCyl u) α₀).coeFn_toLp).trans ?_
        have hmeas_cos : Measurable (fun y ↦ Real.cos (linCyl u y + α₀)) :=
          Real.continuous_cos.measurable.comp ((measurable_linCyl u).add_const α₀)
        calc (∫ y, Real.cos (linCyl u y + α₀) ∂μ)
            = ∫ y, Real.cos (linCyl u y + α₀) ∂(μ.map T^[n]) := by rw [(hT.iterate n).map_eq]
          _ = ∫ y, Real.cos (A y + α₀) ∂μ :=
              integral_map (hT.iterate n).measurable.aemeasurable hmeas_cos.aestronglyMeasurable
      rw [hi1, hiA, integral_congr_ae (memLp_cos_comp μ (measurable_linCyl w) β₀).coeFn_toLp]
    rw [hlhs_eq]
    have hA_g : HasGaussianLaw A μ := by
      convert hasGaussianLaw_sum_pathLaw hY (fun s : Fin M₁ ↦ s.val + n) u using 1
      ext y; simp [A, linCyl, T, TauCeti.Probability.shift_iterate_apply]
    have hAB_p : HasGaussianLaw (fun y ↦ A y + B y) μ := by
      convert hasGaussianLaw_sum_pathLaw hY
        (Fin.append (fun s : Fin M₁ ↦ s.val + n) Fin.val) (Fin.append u w) using 1
      ext y; rw [Fin.sum_univ_add]; simp [A, B, linCyl, T, TauCeti.Probability.shift_iterate_apply]
    have hAB_n : HasGaussianLaw (fun y ↦ A y - B y) μ := by
      convert hasGaussianLaw_sum_pathLaw hY
        (Fin.append (fun s : Fin M₁ ↦ s.val + n) Fin.val) (Fin.append u (-w)) using 1
      ext y; rw [Fin.sum_univ_add, sub_eq_add_neg]
      simp [A, B, linCyl, T, TauCeti.Probability.shift_iterate_apply, Finset.sum_neg_distrib]
    exact abs_cos_cov_defect_le
      ((measurable_linCyl u).comp (TauCeti.Probability.measurable_shift_iterate n))
      (measurable_linCyl w) hA_g (hasGaussianLaw_sum_pathLaw hY Fin.val w) hAB_p hAB_n α₀ β₀
  have hall_Lp := tendsto_weakMixing_Lp_of_dense V (dense_span_cos_linCyl μ) hG_mix
  rw [MeasureTheory.isWeaklyMixing_prob_iff]; refine ⟨hT, fun A B hA hB ↦ ?_⟩
  let uA := indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ)
  let uB := indicatorConstLp 2 hB (measure_ne_top μ B) (1 : ℝ)
  refine (hall_Lp uA uB).congr fun N ↦ ?_; congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hcomp : V^[n] uA =
      indicatorConstLp 2 ((hT.iterate n).measurable hA) (measure_ne_top μ _) (1 : ℝ) := by
    rw [Lp.ext_iff]; refine (hV_iter_ae uA n).trans ?_
    filter_upwards [(hT.iterate n).quasiMeasurePreserving.ae_eq_comp
      (indicatorConstLp_coeFn (μ := μ) (p := 2) (hs := hA)
        (hμs := measure_ne_top μ A) (c := (1 : ℝ))),
      indicatorConstLp_coeFn (μ := μ) (p := 2) (hs := (hT.iterate n).measurable hA)
        (hμs := measure_ne_top μ _) (c := (1 : ℝ))] with y h1 h2
    rw [show uA (T^[n] y) = (A.indicator fun _ ↦ (1 : ℝ)) (T^[n] y) from h1, h2]; rfl
  rw [hcomp, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
      ((hT.iterate n).measurable hA) hB,
    show (∫ y, uA y ∂μ) = μ.real A by simpa [uA] using integral_indicatorConstLp hA _ (1 : ℝ),
    show (∫ y, uB y ∂μ) = μ.real B by simpa [uB] using integral_indicatorConstLp hB _ (1 : ℝ)]

/-- **Maruyama–Grenander–Rozanov sufficiency (ergodicity).** If a stationary Gaussian process
`Y : ℕ → Ω → ι → ℝ` (`[Fintype ι]`) admits an atomless spectral measure family `ν`, then `Y` is
an ergodic process (`IsErgodicProcess Y P`). -/
theorem IsStationaryGaussianProcess.isErgodicProcess_of_forall_nullSingletonClass
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {Y : ℕ → Ω → ι → ℝ} {P : Measure Ω}
    {ν : (ι → ℝ) → Measure (AddCircle (2 * Real.pi))}
    (hY : IsStationaryGaussianProcess Y P) (hν : HasSpectralMeasureFamily Y P ν)
    (hatom : ∀ v : ι → ℝ, NullSingletonClass (ν v)) :
    IsErgodicProcess Y P :=
  ⟨hY.aemeasurable, (hY.isWeaklyMixing_shift_of_forall_nullSingletonClass hν hatom).ergodic⟩

end SufficiencyWeakMixing

end ProbabilityTheory
