module

public import PaperLib.Analysis.LectureErgodicTransformations.ProductMixing
public import PaperLib.Probability.Ergodic.GaussianSpectral

import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Maruyama–Grenander–Rozanov Equivalence and Additive Mixing of Stationary Processes

This module completes the necessity direction and full equivalence of the
Maruyama–Grenander–Rozanov spectral ergodicity theorem for discrete-time stationary Gaussian
processes, establishes a mean- and covariance-invariance characterization of
`IsStationaryGaussianProcess`, and proves that adding an independent i.i.d. disturbance to a weakly
mixing stationary process preserves weak mixing and ergodicity.

## Main declarations

- `ProbabilityTheory.IsStationaryGaussianProcess.forall_nullSingletonClass_of_isErgodicProcess`,
  `ProbabilityTheory.IsStationaryGaussianProcess.isErgodicProcess_iff_forall_nullSingletonClass`,
  `ProbabilityTheory.IsStationaryGaussianProcess.isWeaklyMixing_shift_iff_forall_nullSingletonClass`
  (necessity and full equivalence of atomless spectral measures, ergodicity, and weak mixing).
- `ProbabilityTheory.not_isErgodicProcess_constGaussianReal`: sharpness witness showing a constant
  non-degenerate Gaussian process has an atomic spectral measure at `0` and is not ergodic.
- `ProbabilityTheory.isStationaryGaussianProcess_of_cov_shift_invariant`: mean- and
  covariance-invariance criterion for `IsStationaryGaussianProcess`.
- `ProbabilityTheory.isWeaklyMixing_shift_add_of_indep_iIndepFun`,
  `ProbabilityTheory.isErgodicProcess_add_of_indep_iIndepFun`: preservation of weak mixing and
  ergodicity when adding an independent i.i.d. process.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology ComplexOrder Matrix InnerProductSpace

namespace ProbabilityTheory

local instance instGaussianSpectralEquivTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Maruyama–Grenander–Rozanov Necessity and Equivalence -/

section MGRNecessityAndEquivalence

private lemma sq_div_four_le_exp_add_exp_neg_sub_two {x : ℝ} (hx : |x| ≤ 2) :
    x ^ 2 / 4 ≤ Real.exp x + Real.exp (-x) - 2 := by
  set w : ℝ := |x| / 2
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 := by dsimp [w]; linarith
  have hexp_ge : 1 + w ≤ Real.exp w := by linarith [Real.add_one_le_exp w]
  have hexp_neg_le : Real.exp (-w) ≤ (1 + w)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) hexp_ge
  have hdiff_ge : w ≤ Real.exp w - Real.exp (-w) := by
    have hrat : w ≤ 1 + w - (1 + w)⁻¹ := by
      have hpos : 0 < 1 + w := by linarith
      have h1 : 1 ≤ 1 * (1 + w) := by linarith
      have h2 : (1 + w)⁻¹ ≤ 1 := (inv_le_iff_one_le_mul₀ hpos).mpr h1
      linarith
    linarith
  have hsq_le : w ^ 2 ≤ (Real.exp w - Real.exp (-w)) ^ 2 :=
    pow_le_pow_left₀ hw0 hdiff_ge 2
  have hident : (Real.exp w - Real.exp (-w)) ^ 2 = Real.exp (2 * w) + Real.exp (-(2 * w)) - 2 := by
    have hmul : Real.exp w * Real.exp (-w) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have he2 : Real.exp (2 * w) = Real.exp w * Real.exp w := by rw [two_mul, Real.exp_add]
    have hen2 : Real.exp (-(2 * w)) = Real.exp (-w) * Real.exp (-w) := by
      rw [show -(2 * w) = -w + -w by ring, Real.exp_add]
    rw [he2, hen2]; nlinarith
  have hsym : Real.exp (2 * w) + Real.exp (-(2 * w)) = Real.exp x + Real.exp (-x) := by
    have h2w : 2 * w = |x| := by dsimp [w]; ring
    rw [h2w]
    rcases le_or_gt 0 x with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_neg h0, neg_neg, add_comm]
  have hw_sq : w ^ 2 = x ^ 2 / 4 := by
    dsimp [w]; rw [div_pow, sq_abs]; norm_num
  linarith

private lemma symmetrize_nullSingleton_of_cesaro_cov_sq {T : ℝ} [Fact (0 < T)]
    (ν : Measure (AddCircle T)) [IsFiniteMeasure ν] {c : ℕ → ℝ}
    (hc : ∀ n : ℕ, c n = ∫ θ : AddCircle T, (fourier (n : ℤ) θ).re ∂ν)
    (hlim : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (c n) ^ 2) atTop (𝓝 0)) :
    NullSingletonClass ν := by
  let νs : Measure (AddCircle T) := (2 : ℝ≥0∞)⁻¹ • (ν + ν.map Neg.neg)
  have hneg_m : Measurable (Neg.neg : AddCircle T → AddCircle T) := continuous_neg.measurable
  have _ : IsFiniteMeasure (ν.map Neg.neg) :=
    ⟨by rw [Measure.map_apply hneg_m .univ, preimage_univ]; exact measure_lt_top ν _⟩
  have _ : IsFiniteMeasure νs :=
    ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (by norm_num) (measure_lt_top _ _)⟩
  have hfour : ∀ n : ℕ, (∫ θ : AddCircle T, fourier (n : ℤ) θ ∂νs) = (c n : ℂ) := fun n ↦ by
    have h1 : Integrable (fun θ : AddCircle T ↦ fourier (n : ℤ) θ) ν :=
      Integrable.of_bound (fourier (n : ℤ)).continuous.aestronglyMeasurable 1
        (Eventually.of_forall fun θ ↦ by rw [fourier_apply, Circle.norm_coe])
    have h2 : Integrable (fun θ : AddCircle T ↦ fourier (n : ℤ) θ) (ν.map Neg.neg) :=
      Integrable.of_bound (fourier (n : ℤ)).continuous.aestronglyMeasurable 1
        (Eventually.of_forall fun θ ↦ by rw [fourier_apply, Circle.norm_coe])
    have h3 : Integrable (fun θ : AddCircle T ↦ fourier (n : ℤ) (-θ)) ν :=
      Integrable.of_bound ((fourier (n : ℤ)).continuous.comp continuous_neg).aestronglyMeasurable 1
        (Eventually.of_forall fun θ ↦ by rw [fourier_apply, Circle.norm_coe])
    rw [show νs = (2 : ℝ≥0∞)⁻¹ • (ν + ν.map Neg.neg) from rfl,
      integral_smul_measure, integral_add_measure h1 h2,
      integral_map hneg_m.aemeasurable (fourier (n : ℤ)).continuous.aestronglyMeasurable,
      ← integral_add h1 h3]
    have hconj : ∀ θ : AddCircle T,
        fourier (n : ℤ) θ + fourier (n : ℤ) (-θ) = (2 : ℂ) * ((fourier (n : ℤ) θ).re : ℂ) :=
      fun θ ↦ by
        have hn : fourier (n : ℤ) (-θ) = starRingEnd ℂ (fourier (n : ℤ) θ) := by
          rw [← fourier_neg]; simp [fourier_apply]
        rw [hn, Complex.add_conj]; push_cast; ring
    have hre : (∫ θ : AddCircle T, ((fourier (n : ℤ) θ).re : ℂ) ∂ν) =
        ((∫ θ : AddCircle T, (fourier (n : ℤ) θ).re ∂ν : ℝ) : ℂ) := integral_ofReal
    simp_rw [hconj]
    rw [integral_const_mul, hre, ← hc n]
    have htwo : ((2 : ℝ≥0∞)⁻¹).toReal = (2 : ℝ)⁻¹ := by norm_num
    rw [htwo, Complex.real_smul]; push_cast; ring
  have hns : NullSingletonClass νs := by
    rw [nullSingletonClass_iff_tendsto_cesaro_fourier_sq_zero]
    refine hlim.congr' (Eventually.of_forall fun N ↦ ?_)
    congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hfour n, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine ⟨fun θ₀ ↦ ?_⟩
  have h0 : νs {θ₀} = 0 := measure_singleton θ₀
  simp only [νs, smul_apply, add_apply, smul_eq_mul,
    Measure.map_apply hneg_m (measurableSet_singleton θ₀)] at h0
  have hinv_ne : (2 : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top
  rw [mul_eq_zero, or_iff_right hinv_ne, add_eq_zero] at h0
  exact h0.1

private lemma hasGaussianLaw_linearPair_pathLaw {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {Y : ℕ → Ω → ι → ℝ} {P : Measure Ω} (hY : IsStationaryGaussianProcess Y P)
    (n : ℕ) (a b : ℝ) (u : ι → ℝ) :
    HasGaussianLaw
      (fun y : ℕ → ι → ℝ ↦ a * (∑ i : ι, u i * y n i) + b * (∑ i : ι, u i * y 0 i))
      (TauCeti.Probability.pathLaw P Y) := by
  classical
  let I : Finset ℕ := {0, n}
  let g : (ℕ → ι → ℝ) → ℝ :=
    fun y ↦ a * (∑ i : ι, u i * y n i) + b * (∑ i : ι, u i * y 0 i)
  have hg_meas : Measurable g :=
    (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul ((measurable_pi_apply i).comp (measurable_pi_apply n)))).add
    (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul ((measurable_pi_apply i).comp (measurable_pi_apply 0))))
  let L : (I → ι → ℝ) →L[ℝ] ℝ :=
    a • (∑ i : ι, u i •
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ι → ℝ)
          ⟨n, by simp [I]⟩))) +
    b • (∑ i : ι, u i •
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ι → ℝ)
          ⟨0, by simp [I]⟩)))
  refine ⟨hg_meas.aemeasurable, ?_⟩
  rw [TauCeti.Probability.pathLaw_def, AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable
    hY.isStationaryProcess.aemeasurable_path]
  convert ((hY.isGaussianProcess.hasGaussianLaw I).map_fun L).isGaussian_map using 2
  ext ω; simp [g, L, smul_eq_mul]

private lemma integral_cos_centered_hasGaussianLaw {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {Z : X → ℝ} (hZ : HasGaussianLaw Z μ) :
    (∫ y, Real.cos (Z y - μ[Z]) ∂μ) = Real.exp (-Var[Z; μ] / 2) := by
  have h1 := hZ.charFun_map_eq (1 : ℝ)
  have hcont : Continuous (fun x : ℝ ↦ Complex.exp ((1 : ℝ) * x * Complex.I)) := by fun_prop
  rw [charFun_apply_real, integral_map hZ.aemeasurable hcont.aestronglyMeasurable] at h1
  have hchar : (∫ y, Complex.exp ((Z y : ℂ) * Complex.I) ∂μ) =
      Complex.exp (((μ[Z] : ℝ) : ℂ) * Complex.I - (Var[Z; μ] : ℂ) / 2) := by
    simpa [RCLike.inner_apply, conj_trivial] using h1
  have hcont_c : Continuous fun x : ℝ ↦ Complex.exp (((x - μ[Z] : ℝ) : ℂ) * Complex.I) := by
    fun_prop
  have hint_exp : Integrable (fun y ↦ Complex.exp (((Z y - μ[Z] : ℝ) : ℂ) * Complex.I)) μ :=
    Integrable.of_bound
      (hcont_c.measurable.comp_aemeasurable hZ.aemeasurable).aestronglyMeasurable 1
      (Eventually.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have hlhs : Complex.reCLM (∫ y, Complex.exp (((Z y - μ[Z] : ℝ) : ℂ) * Complex.I) ∂μ) =
      (∫ y, Complex.exp (((-μ[Z] : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((Z y : ℂ) * Complex.I) ∂μ).re := by
    simp only [Complex.reCLM_apply]; congr 1
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hrhs : (Complex.exp (((-μ[Z] : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((μ[Z] : ℝ) : ℂ) * Complex.I - (Var[Z; μ] : ℂ) / 2)).re =
      Real.exp (-Var[Z; μ] / 2) := by
    rw [← Complex.exp_add, show ((-μ[Z] : ℝ) : ℂ) * Complex.I + (((μ[Z] : ℝ) : ℂ) * Complex.I -
        (Var[Z; μ] : ℂ) / 2) = ((-Var[Z; μ] / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  calc (∫ y, Real.cos (Z y - μ[Z]) ∂μ)
      = ∫ y, Complex.reCLM (Complex.exp (((Z y - μ[Z] : ℝ) : ℂ) * Complex.I)) ∂μ :=
        integral_congr_ae (Eventually.of_forall fun y ↦ by
          dsimp only; rw [Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re])
    _ = Complex.reCLM (∫ y, Complex.exp (((Z y - μ[Z] : ℝ) : ℂ) * Complex.I) ∂μ) :=
        Complex.reCLM.integral_comp_comm hint_exp
    _ = _ := by rw [hlhs, integral_const_mul, hchar, hrhs]

/-- **Maruyama–Grenander–Rozanov necessity.** If a discrete-time stationary Gaussian process
`Y : ℕ → Ω → ι → ℝ` (`[Fintype ι]`) is ergodic under `P` and admits a spectral measure family `ν`,
then `ν v` is atomless (`NullSingletonClass (ν v)`) for every linear functional weight `v : ι → ℝ`.
-/
theorem IsStationaryGaussianProcess.forall_nullSingletonClass_of_isErgodicProcess
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {Y : ℕ → Ω → ι → ℝ} {P : Measure Ω}
    {ν : (ι → ℝ) → Measure (AddCircle (2 * Real.pi))}
    (hY : IsStationaryGaussianProcess Y P) (hν : HasSpectralMeasureFamily Y P ν)
    (herg : IsErgodicProcess Y P) :
    ∀ v : ι → ℝ, NullSingletonClass (ν v) := by
  intro v
  have hνv := (hasSpectralMeasureFamily_iff.mp hν) v
  have _ : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have _ : IsFiniteMeasure (ν v) := hνv.isFiniteMeasure
  let μ := TauCeti.Probability.pathLaw P Y
  let T := TauCeti.Probability.shift (ι → ℝ)
  have _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hY.isStationaryProcess.aemeasurable_path).mpr
      inferInstance
  have hT_mp : MeasurePreserving T μ μ := hY.isStationaryProcess.measurePreserving_shift
  have hT_erg : Ergodic T μ := herg.ergodic_shift
  let c : ℕ → ℝ := fun n ↦
    cov[fun ω ↦ ∑ i : ι, v i * Y n ω i, fun ω ↦ ∑ i : ι, v i * Y 0 ω i; P]
  let s : ℝ := (1 + |c 0|)⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (by positivity)
  let u : ι → ℝ := fun i ↦ s * v i
  let Z₀ : (ℕ → ι → ℝ) → ℝ := fun y ↦ ∑ i : ι, u i * y 0 i
  have hZ₀_meas : Measurable Z₀ :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul ((measurable_pi_apply i).comp (measurable_pi_apply 0))
  have hZ₀_g : HasGaussianLaw Z₀ μ := by
    convert hasGaussianLaw_linearPair_pathLaw hY 0 0 1 u using 1
    ext y; simp [Z₀]
  let m₀ : ℝ := μ[Z₀]
  let g : (ℕ → ι → ℝ) → ℝ := fun y ↦ Real.cos (Z₀ y - m₀)
  have hg_meas : Measurable g := Real.continuous_cos.measurable.comp (hZ₀_meas.sub_const m₀)
  have hg_int : Integrable g μ :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hces_L1 := hT_erg.tendsto_integral_abs_birkhoffAverage_sub_average hg_int
  rw [average_eq_integral] at hces_L1
  let c_u : ℕ → ℝ := fun n ↦ cov[Z₀ ∘ T^[n], Z₀; μ]
  have hc_u_eq : ∀ n : ℕ, c_u n = s ^ 2 * c n := fun n ↦ by
    have hm_k : ∀ k : ℕ, Measurable (fun y : ℕ → ι → ℝ ↦ ∑ i : ι, u i * y k i) := fun k ↦
      Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul ((measurable_pi_apply i).comp (measurable_pi_apply k))
    have hcomp_n : Z₀ ∘ T^[n] = fun y : ℕ → ι → ℝ ↦ ∑ i : ι, u i * y n i := by
      ext y; simp [Z₀, T, TauCeti.Probability.shift_iterate_apply]
    change cov[Z₀ ∘ T^[n], Z₀; TauCeti.Probability.pathLaw P Y] = _
    rw [hcomp_n, show Z₀ = fun y : ℕ → ι → ℝ ↦ ∑ i : ι, u i * y 0 i from rfl,
      TauCeti.Probability.pathLaw_def,
      covariance_map (hm_k n).aestronglyMeasurable (hm_k 0).aestronglyMeasurable
        hY.isStationaryProcess.aemeasurable_path]
    have hpull : ∀ k : ℕ, (fun ω ↦ ∑ i : ι, u i * Y k ω i) =
        fun ω ↦ s * ∑ i : ι, v i * Y k ω i := fun k ↦ by
      ext ω; simp only [u, Finset.mul_sum]; congr 1; ext i; ring
    change cov[fun ω ↦ ∑ i : ι, u i * Y n ω i, fun ω ↦ ∑ i : ι, u i * Y 0 ω i; P] = _
    rw [hpull n, hpull 0, covariance_const_mul_left, covariance_const_mul_right]
    dsimp [c]; ring
  have hc_u_bdd : ∀ n : ℕ, |c_u n| ≤ 2 := fun n ↦ by
    have hZn_g : HasGaussianLaw (Z₀ ∘ T^[n]) μ := by
      convert hasGaussianLaw_linearPair_pathLaw hY n 1 0 u using 1
      ext y; simp [Z₀, T, TauCeti.Probability.shift_iterate_apply]
    have hvar_eq : Var[Z₀ ∘ T^[n]; μ] = Var[Z₀; μ] := by
      rw [← variance_id_map hZn_g.aemeasurable, ← variance_id_map hZ₀_g.aemeasurable,
        ← Measure.map_map hZ₀_meas (hT_mp.iterate n).measurable, (hT_mp.iterate n).map_eq]
    have hvp := variance_nonneg (fun y ↦ (Z₀ ∘ T^[n]) y + Z₀ y) μ
    have hvm := variance_nonneg (fun y ↦ (Z₀ ∘ T^[n]) y - Z₀ y) μ
    rw [variance_fun_add hZn_g.memLp_two hZ₀_g.memLp_two, hvar_eq] at hvp
    rw [variance_fun_sub hZn_g.memLp_two hZ₀_g.memLp_two, hvar_eq] at hvm
    have hcs : |c_u n| ≤ Var[Z₀; μ] :=
      abs_le.mpr ⟨by dsimp [c_u]; linarith, by dsimp [c_u]; linarith⟩
    have hv0 : Var[Z₀; μ] = c_u 0 := (covariance_self hZ₀_g.aemeasurable).symm
    rw [hv0, hc_u_eq 0] at hcs
    have hs_le : s ^ 2 * |c 0| ≤ 1 := by
      have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg (c 0)])
      have hs2 : s * |c 0| ≤ 1 := by
        dsimp [s]
        exact (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (c 0)] : |c 0| ≤ 1 + |c 0|)
          hs_pos.le).trans_eq (inv_mul_cancel₀ (by positivity))
      nlinarith [abs_nonneg (c 0)]
    have hc_le : s ^ 2 * c 0 ≤ s ^ 2 * |c 0| :=
      mul_le_mul_of_nonneg_left (le_abs_self (c 0)) (sq_nonneg s)
    linarith
  have hcos_id : ∀ n : ℕ,
      2 * ((∫ y, g (T^[n] y) * g y ∂μ) - (∫ z, g z ∂μ) ^ 2) =
        Real.exp (-Var[Z₀; μ]) * (Real.exp (c_u n) + Real.exp (-c_u n) - 2) := fun n ↦ by
    let Zn : (ℕ → ι → ℝ) → ℝ := Z₀ ∘ T^[n]
    have hZn_meas : Measurable Zn := hZ₀_meas.comp (hT_mp.iterate n).measurable
    have hZn_g : HasGaussianLaw Zn μ := by
      convert hasGaussianLaw_linearPair_pathLaw hY n 1 0 u using 1
      ext y; simp [Zn, Z₀, T, TauCeti.Probability.shift_iterate_apply]
    have hsum_g : HasGaussianLaw (fun y ↦ Zn y + Z₀ y) μ := by
      convert hasGaussianLaw_linearPair_pathLaw hY n 1 1 u using 1
      ext y; simp [Zn, Z₀, T, TauCeti.Probability.shift_iterate_apply]
    have hsub_g : HasGaussianLaw (fun y ↦ Zn y - Z₀ y) μ := by
      convert hasGaussianLaw_linearPair_pathLaw hY n 1 (-1) u using 1
      ext y; simp [Zn, Z₀, T, TauCeti.Probability.shift_iterate_apply, sub_eq_add_neg]
    have hmean_n : μ[Zn] = m₀ := by
      change ∫ y, Z₀ ((T^[n]) y) ∂μ = ∫ y, Z₀ y ∂μ
      rw [← integral_map (hT_mp.iterate n).measurable.aemeasurable hZ₀_meas.aestronglyMeasurable,
        (hT_mp.iterate n).map_eq]
    have hvar_n : Var[Zn; μ] = Var[Z₀; μ] := by
      rw [← variance_id_map hZn_g.aemeasurable, ← variance_id_map hZ₀_g.aemeasurable,
        ← Measure.map_map hZ₀_meas (hT_mp.iterate n).measurable, (hT_mp.iterate n).map_eq]
    have htrig : ∀ y, 2 * (g (T^[n] y) * g y) =
        Real.cos ((Zn y + Z₀ y) - μ[fun z ↦ Zn z + Z₀ z]) +
          Real.cos ((Zn y - Z₀ y) - μ[fun z ↦ Zn z - Z₀ z]) := fun y ↦ by
      rw [integral_add hZn_g.integrable hZ₀_g.integrable,
        integral_sub hZn_g.integrable hZ₀_g.integrable, hmean_n]
      dsimp [g, Zn, m₀]
      have hp := Real.cos_add (Z₀ (T^[n] y) - μ[Z₀]) (Z₀ y - μ[Z₀])
      have hm := Real.cos_sub (Z₀ (T^[n] y) - μ[Z₀]) (Z₀ y - μ[Z₀])
      rw [show (Z₀ (T^[n] y) - μ[Z₀]) + (Z₀ y - μ[Z₀]) =
        (Z₀ (T^[n] y) + Z₀ y) - (μ[Z₀] + μ[Z₀]) by ring] at hp
      rw [show (Z₀ (T^[n] y) - μ[Z₀]) - (Z₀ y - μ[Z₀]) =
        (Z₀ (T^[n] y) - Z₀ y) - (μ[Z₀] - μ[Z₀]) by ring] at hm
      linarith
    have hint1 : Integrable (fun y ↦ Real.cos ((Zn y + Z₀ y) - μ[fun z ↦ Zn z + Z₀ z])) μ :=
      Integrable.of_bound (Real.continuous_cos.measurable.comp
        ((hZn_meas.add hZ₀_meas).sub_const _)).aestronglyMeasurable 1
        (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have hint2 : Integrable (fun y ↦ Real.cos ((Zn y - Z₀ y) - μ[fun z ↦ Zn z - Z₀ z])) μ :=
      Integrable.of_bound (Real.continuous_cos.measurable.comp
        ((hZn_meas.sub hZ₀_meas).sub_const _)).aestronglyMeasurable 1
        (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have hlhs : 2 * ∫ y, g (T^[n] y) * g y ∂μ =
        Real.exp (-Var[fun z ↦ Zn z + Z₀ z; μ] / 2) +
          Real.exp (-Var[fun z ↦ Zn z - Z₀ z; μ] / 2) := by
      rw [← integral_const_mul]
      refine (integral_congr_ae (Eventually.of_forall htrig)).trans ?_
      rw [integral_add hint1 hint2, integral_cos_centered_hasGaussianLaw hsum_g,
        integral_cos_centered_hasGaussianLaw hsub_g]
    have hg0 : ∫ z, g z ∂μ = Real.exp (-Var[Z₀; μ] / 2) :=
      integral_cos_centered_hasGaussianLaw hZ₀_g
    rw [mul_sub, hlhs, hg0, variance_fun_add hZn_g.memLp_two hZ₀_g.memLp_two,
      variance_fun_sub hZn_g.memLp_two hZ₀_g.memLp_two, hvar_n]
    have he1 : Real.exp (-(Var[Z₀; μ] + 2 * c_u n + Var[Z₀; μ]) / 2) =
        Real.exp (-Var[Z₀; μ]) * Real.exp (-c_u n) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-(Var[Z₀; μ] - 2 * c_u n + Var[Z₀; μ]) / 2) =
        Real.exp (-Var[Z₀; μ]) * Real.exp (c_u n) := by
      rw [← Real.exp_add]; congr 1; ring
    have he3 : (Real.exp (-Var[Z₀; μ] / 2)) ^ 2 = Real.exp (-Var[Z₀; μ]) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    change Real.exp (-(Var[Z₀; μ] + 2 * c_u n + Var[Z₀; μ]) / 2) +
        Real.exp (-(Var[Z₀; μ] - 2 * c_u n + Var[Z₀; μ]) / 2) -
        2 * (Real.exp (-Var[Z₀; μ] / 2)) ^ 2 = _
    rw [he1, he2, he3]; ring
  have hces_rhs : Tendsto (fun N : ℕ ↦
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        2 * ((∫ y, g (T^[n] y) * g y ∂μ) - (∫ z, g z ∂μ) ^ 2)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [eventually_ne_atTop 0,
      (Metric.tendsto_nhds.mp hces_L1) (ε / 2) (half_pos hε)] with N hN hNL1
    rw [Real.dist_eq, sub_zero] at hNL1 ⊢
    rw [abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hNL1
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hsum_int : (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        ((∫ y, g (T^[n] y) * g y ∂μ) - (∫ z, g z ∂μ) ^ 2) =
        ∫ y, (birkhoffAverage ℝ T g N y - ∫ z, g z ∂μ) * g y ∂μ := by
      have hint_n : ∀ n : ℕ, Integrable (fun y ↦ g (T^[n] y) * g y) μ := fun n ↦
        Integrable.of_bound ((hg_meas.comp (hT_mp.iterate n).measurable).mul
          hg_meas).aestronglyMeasurable 1 (Eventually.of_forall fun y ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
              (Real.abs_cos_le_one _))
      have hba_int : Integrable (fun y ↦ birkhoffAverage ℝ T g N y * g y) μ := by
        have hfn : (fun y ↦ birkhoffAverage ℝ T g N y * g y) =
            fun y ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, g (T^[n] y) * g y := by
          ext y; simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, mul_assoc, Finset.sum_mul]
        rw [hfn]
        exact (integrable_finsetSum _ fun n _ ↦ hint_n n).const_mul _
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
        inv_mul_cancel_left₀ hN_ne]
      have h1 : (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ∫ y, g (T^[n] y) * g y ∂μ =
          ∫ y, birkhoffAverage ℝ T g N y * g y ∂μ := by
        rw [← integral_finsetSum _ fun n _ ↦ hint_n n, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun y ↦ by
          simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, mul_assoc, Finset.sum_mul])
      have h2 : (∫ z, g z ∂μ) ^ 2 = ∫ y, (∫ z, g z ∂μ) * g y ∂μ := by
        rw [integral_const_mul, sq]
      rw [h1, h2, ← integral_sub hba_int (hg_int.const_mul _)]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
    rw [← Finset.mul_sum, mul_left_comm, hsum_int, abs_mul, abs_of_pos two_pos]
    have hle : |∫ y, (birkhoffAverage ℝ T g N y - ∫ z, g z ∂μ) * g y ∂μ| ≤
        ∫ y, |birkhoffAverage ℝ T g N y - ∫ z, g z ∂μ| ∂μ := by
      have hba_sub_int : Integrable (fun y ↦ birkhoffAverage ℝ T g N y - ∫ z, g z ∂μ) μ := by
        have hfn : birkhoffAverage ℝ T g N =
            fun y ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, g (T^[n] y) := by
          ext y; simp [birkhoffAverage, birkhoffSum, smul_eq_mul]
        rw [hfn]
        exact ((integrable_finsetSum _ fun n _ ↦
          (hT_mp.iterate n).integrable_comp_of_integrable hg_int).const_mul _).sub
          (integrable_const _)
      refine (abs_integral_le_integral_abs).trans (integral_mono
        (hba_sub_int.mul_bdd hg_meas.aestronglyMeasurable
          (Eventually.of_forall fun y ↦ by
            rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)).abs
        hba_sub_int.abs fun y ↦ ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    linarith
  have hces_cu_sq : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (c_u n) ^ 2)
      atTop (𝓝 0) := by
    let α_pos : ℝ := Real.exp (-Var[Z₀; μ]) / 4
    have hα_pos : 0 < α_pos := by positivity
    refine squeeze_zero (fun N ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (fun N ↦ ?_)
      (by simpa using hces_rhs.const_mul α_pos⁻¹)
    rw [mul_left_comm α_pos⁻¹, Finset.mul_sum (Finset.range N) _ α_pos⁻¹]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N))
    rw [hcos_id n]
    have hpt := sq_div_four_le_exp_add_exp_neg_sub_two (hc_u_bdd n)
    have hexp_pos : 0 < Real.exp (-Var[Z₀; μ]) := Real.exp_pos _
    dsimp [α_pos]
    rw [inv_div]
    calc (c_u n) ^ 2
        = 4 / Real.exp (-Var[Z₀; μ]) * (Real.exp (-Var[Z₀; μ]) * ((c_u n) ^ 2 / 4)) := by
          field_simp [hexp_pos.ne']
      _ ≤ 4 / Real.exp (-Var[Z₀; μ]) *
          (Real.exp (-Var[Z₀; μ]) * (Real.exp (c_u n) + Real.exp (-c_u n) - 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpt hexp_pos.le) (by positivity)
  have hces_c_sq : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (c n) ^ 2)
      atTop (𝓝 0) := by
    have hs4 : s ^ 4 ≠ 0 := pow_ne_zero 4 hs_pos.ne'
    have hlim4 : Tendsto (fun N : ℕ ↦ (s ^ 4)⁻¹ * ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (c_u n) ^ 2))
        atTop (𝓝 0) := by simpa using hces_cu_sq.const_mul (s ^ 4)⁻¹
    refine hlim4.congr' (Eventually.of_forall fun N ↦ ?_)
    simp_rw [hc_u_eq, mul_pow, ← pow_mul, show 2 * 2 = 4 by rfl, ← Finset.mul_sum]
    field_simp [hs4]
  exact symmetrize_nullSingleton_of_cesaro_cov_sq (ν v) (fun n ↦ hνv.cov_eq n) hces_c_sq

/-- **Maruyama–Grenander–Rozanov equivalence (ergodicity).** For a discrete-time stationary
Gaussian process `Y : ℕ → Ω → ι → ℝ` (`[Fintype ι]`) admitting a spectral measure family `ν`, `Y`
is ergodic under `P` if and only if every measure `ν v` (`v : ι → ℝ`) is atomless. -/
theorem IsStationaryGaussianProcess.isErgodicProcess_iff_forall_nullSingletonClass
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {Y : ℕ → Ω → ι → ℝ} {P : Measure Ω}
    {ν : (ι → ℝ) → Measure (AddCircle (2 * Real.pi))}
    (hY : IsStationaryGaussianProcess Y P) (hν : HasSpectralMeasureFamily Y P ν) :
    IsErgodicProcess Y P ↔ ∀ v : ι → ℝ, NullSingletonClass (ν v) :=
  ⟨hY.forall_nullSingletonClass_of_isErgodicProcess hν,
   hY.isErgodicProcess_of_forall_nullSingletonClass hν⟩

/-- **Maruyama–Grenander–Rozanov equivalence (weak mixing).** For a discrete-time stationary
Gaussian process `Y : ℕ → Ω → ι → ℝ` (`[Fintype ι]`) admitting a spectral measure family `ν`, the
one-sided shift on `pathLaw P Y` is weakly mixing if and only if every `ν v` (`v : ι → ℝ`) is
atomless. -/
theorem IsStationaryGaussianProcess.isWeaklyMixing_shift_iff_forall_nullSingletonClass
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {Y : ℕ → Ω → ι → ℝ} {P : Measure Ω}
    {ν : (ι → ℝ) → Measure (AddCircle (2 * Real.pi))}
    (hY : IsStationaryGaussianProcess Y P) (hν : HasSpectralMeasureFamily Y P ν) :
    MeasureTheory.IsWeaklyMixing (TauCeti.Probability.shift (ι → ℝ))
        (TauCeti.Probability.pathLaw P Y) ↔
      ∀ v : ι → ℝ, NullSingletonClass (ν v) :=
  ⟨fun hwm ↦ hY.forall_nullSingletonClass_of_isErgodicProcess hν ⟨hY.aemeasurable, hwm.ergodic⟩,
   hY.isWeaklyMixing_shift_of_forall_nullSingletonClass hν⟩

/-- **Sharpness of Maruyama–Grenander–Rozanov:** the constant unit-variance Gaussian process
`Y n ω i = ω` under `gaussianReal 0 1` on `Fin 1 → ℝ` is a stationary Gaussian process with
atomic spectral measure `Measure.dirac 0` at `v = fun _ ↦ 1`, and is not ergodic. -/
theorem not_isErgodicProcess_constGaussianReal :
    let P := gaussianReal 0 1
    let Y : ℕ → ℝ → Fin 1 → ℝ := fun _ ω _ ↦ ω
    IsStationaryGaussianProcess Y P ∧
      HasScalarSpectralMeasure (fun _ ω ↦ ω) P (Measure.dirac 0) ∧
      ¬ NullSingletonClass (Measure.dirac (0 : AddCircle (2 * Real.pi))) ∧
      ¬ IsErgodicProcess Y P := by
  intro P Y
  have hstat : IsStationaryProcess Y P := by
    refine ⟨fun _ ↦ (Measurable.of_eval fun _ ↦ measurable_id).aemeasurable,
      ⟨TauCeti.Probability.measurable_shift, ?_⟩⟩
    have hmY : Measurable (fun ω n ↦ Y n ω) :=
      Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ measurable_id
    have hpath : (TauCeti.Probability.shift (Fin 1 → ℝ)) ∘ (fun ω n ↦ Y n ω) =
        fun ω n ↦ Y n ω := by ext ω n i; rfl
    rw [TauCeti.Probability.pathLaw_def,
      Measure.map_map TauCeti.Probability.measurable_shift hmY, hpath]
  have hid_g : HasGaussianLaw (id : ℝ → ℝ) P :=
    ⟨measurable_id.aemeasurable, by rw [Measure.map_id]; dsimp [P]; infer_instance⟩
  have hgauss : IsGaussianProcess Y P := by
    refine ⟨fun I ↦ ?_⟩
    let L : ℝ →L[ℝ] (I → Fin 1 → ℝ) :=
      ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    exact hid_g.map_fun L
  have hsg : IsStationaryGaussianProcess Y P := isStationaryGaussianProcess_iff.mpr ⟨hgauss, hstat⟩
  have hspec : HasScalarSpectralMeasure (fun _ ω ↦ ω) P (Measure.dirac 0) := by
    refine hasScalarSpectralMeasure_iff.mpr ⟨inferInstance, fun _ ↦ hid_g.memLp_two, fun k ↦ ?_⟩
    have hf0 : (fourier (k : ℤ) (0 : AddCircle (2 * Real.pi))).re = 1 := by simp
    rw [integral_dirac, hf0, covariance_self (X := fun ω : ℝ ↦ ω) measurable_id.aemeasurable]
    simp [P]
  have hno_atom : ¬ NullSingletonClass (Measure.dirac (0 : AddCircle (2 * Real.pi))) := by
    intro h
    have h0 : (Measure.dirac (0 : AddCircle (2 * Real.pi))) {0} = 0 :=
      @measure_singleton _ _ (Measure.dirac 0) h 0
    rw [Measure.dirac_apply' _ (measurableSet_singleton 0)] at h0
    simp at h0
  refine ⟨hsg, hspec, hno_atom, fun herg ↦ ?_⟩
  let ν : (Fin 1 → ℝ) → Measure (AddCircle (2 * Real.pi)) := fun v ↦
    ENNReal.ofReal ((v 0) ^ 2) • Measure.dirac 0
  have hν : HasSpectralMeasureFamily Y P ν := hasSpectralMeasureFamily_iff.mpr fun v ↦ by
    have _ : IsFiniteMeasure (ν v) := ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    have hYv : (fun ω : ℝ ↦ ∑ i : Fin 1, v i * ω) = fun ω ↦ v 0 * ω := by ext ω; simp
    refine hasScalarSpectralMeasure_iff.mpr
      ⟨inferInstance, fun n ↦ by dsimp only [Y]; rw [hYv]; exact (hspec.memLp 0).const_mul (v 0),
        fun k ↦ ?_⟩
    dsimp only [Y]
    rw [hYv, covariance_const_mul_left, covariance_const_mul_right, hspec.cov_eq k]
    simp only [ν, integral_smul_measure, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal (sq_nonneg (v 0))]
    ring
  have hatom1 := hsg.forall_nullSingletonClass_of_isErgodicProcess hν herg (fun _ ↦ 1)
  have h0 : ν (fun _ ↦ 1) {0} = 0 := @measure_singleton _ _ (ν (fun _ ↦ 1)) hatom1 0
  rw [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton 0)] at h0
  simp at h0

end MGRNecessityAndEquivalence

/-! ### 2. Covariance Stationarity and Mixing of Independent i.i.d. Sums -/

section StationarityAndAdditiveMixing

/-- **Mean- and covariance-invariance criterion for `IsStationaryGaussianProcess`.** A measurable
Gaussian process `Y : ℕ → Ω → ι → ℝ` (`[Finite ι]`) whose mean `∫ ω, Y n ω i ∂P` is constant in `n`
and whose lagged cross-covariances `cov[Y (s + k) · i, Y s · j; P]` are independent of `s` is
strictly stationary (`IsStationaryGaussianProcess Y P`). -/
theorem isStationaryGaussianProcess_of_cov_shift_invariant {Ω ι : Type*} [MeasurableSpace Ω]
    [Finite ι] {Y : ℕ → Ω → ι → ℝ} {P : Measure Ω}
    (hgauss : IsGaussianProcess Y P) (hmeas : ∀ n, Measurable (Y n))
    (hmean : ∀ (n : ℕ) (i : ι), ∫ ω, Y n ω i ∂P = ∫ ω, Y 0 ω i ∂P)
    (hcov : ∀ (s k : ℕ) (i j : ι),
      cov[fun ω ↦ Y (s + k) ω i, fun ω ↦ Y s ω j; P] =
        cov[fun ω ↦ Y k ω i, fun ω ↦ Y 0 ω j; P]) :
    IsStationaryGaussianProcess Y P := by
  cases nonempty_fintype ι
  have : IsProbabilityMeasure P := hgauss.isProbabilityMeasure
  refine isStationaryGaussianProcess_iff.mpr ⟨hgauss, ?_⟩
  rw [isStationaryProcess_iff_forall_blockLaw_eq_prefixLaw (fun n ↦ (hmeas n).aemeasurable)]
  intro M s
  let block_s : Ω → Fin M → ι → ℝ := fun ω r ↦ Y (s + r.val) ω
  let block_0 : Ω → Fin M → ι → ℝ := fun ω r ↦ Y r.val ω
  have hm_s : Measurable block_s := Measurable.of_eval fun r ↦ hmeas (s + r.val)
  have hm_0 : Measurable block_0 := Measurable.of_eval fun r ↦ hmeas r.val
  have hg_tuple : ∀ τ : Fin M → ℕ, IsGaussian (P.map (fun ω (r : Fin M) ↦ Y (τ r) ω)) := fun τ ↦ by
    classical
    let L : (Finset.univ.image τ → ι → ℝ) →L[ℝ] (Fin M → ι → ℝ) := ContinuousLinearMap.pi fun r ↦
      ContinuousLinearMap.proj ⟨τ r, Finset.mem_image_of_mem τ (Finset.mem_univ r)⟩
    exact ((hgauss.hasGaussianLaw _).map_fun L).isGaussian_map
  have : IsGaussian (P.map block_s) := hg_tuple (fun r ↦ s + r.val)
  have : IsGaussian (P.map block_0) := hg_tuple (fun r ↦ r.val)
  rw [TauCeti.Probability.blockLaw_def, TauCeti.Probability.prefixLaw_def,
    TauCeti.Probability.blockLaw_def]
  change P.map block_s = P.map block_0
  have hY_lp : ∀ (n : ℕ) (i : ι), MemLp (fun ω ↦ Y n ω i) 2 P := fun n i ↦ by
    let proj_i : (({n} : Finset ℕ) → ι → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({n} : Finset ℕ) ↦ ι → ℝ) ⟨n, by simp⟩)
    exact ((hgauss.hasGaussianLaw {n}).map_fun proj_i).memLp_two
  apply IsGaussian.ext_covarianceBilinDual
  · rw [integral_map hm_s.aemeasurable continuous_id.aestronglyMeasurable,
      integral_map hm_0.aemeasurable continuous_id.aestronglyMeasurable]
    ext r i
    dsimp only [id, block_s, block_0]
    have hint_row : ∀ (τ : Fin M → ℕ) (q : Fin M), Integrable (fun ω ↦ Y (τ q) ω) P := fun τ q ↦
      integrable_pi_iff.mpr fun j ↦ (hY_lp (τ q) j).integrable one_le_two
    rw [eval_integral (hint_row (fun q ↦ s + q.val)) r,
      eval_integral (fun j ↦ (hY_lp (s + r.val) j).integrable one_le_two) i,
      eval_integral (hint_row (fun q ↦ q.val)) r,
      eval_integral (fun j ↦ (hY_lp r.val j).integrable one_le_two) i,
      hmean (s + r.val) i, hmean r.val i]
  · ext L₁ L₂
    rw [covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id,
      covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id,
      covariance_map L₁.continuous.aestronglyMeasurable L₂.continuous.aestronglyMeasurable
        hm_s.aemeasurable,
      covariance_map L₁.continuous.aestronglyMeasurable L₂.continuous.aestronglyMeasurable
        hm_0.aemeasurable]
    classical
    let w₁ : Fin M → ι → ℝ := fun r i ↦ L₁ (Pi.single r (Pi.single i 1))
    let w₂ : Fin M → ι → ℝ := fun r i ↦ L₂ (Pi.single r (Pi.single i 1))
    have hL_decomp : ∀ (L : StrongDual ℝ (Fin M → ι → ℝ)) (z : Fin M → ι → ℝ),
        L z = ∑ r : Fin M, ∑ i : ι, L (Pi.single r (Pi.single i 1)) * z r i := fun L z ↦ by
      conv_lhs => rw [← Finset.univ_sum_single z]
      rw [map_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hr_eq : (∑ i : ι, Pi.single (M := fun _ : Fin M ↦ ι → ℝ) r (Pi.single i (z r i))) =
          Pi.single (M := fun _ : Fin M ↦ ι → ℝ) r (z r) := by
        ext r' i'; simp only [Finset.sum_apply, Pi.single_apply]
        by_cases hr' : r' = r <;> [subst hr'; skip] <;> simp [*, -Finset.sum_apply]
      rw [← hr_eq, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hs1 : Pi.single (M := fun _ : Fin M ↦ ι → ℝ) r (Pi.single i (z r i)) =
          z r i • Pi.single (M := fun _ : Fin M ↦ ι → ℝ) r (Pi.single i (1 : ℝ)) := by
        ext r' i'; by_cases hr' : r' = r <;> [subst hr'; skip]
        · by_cases hi' : i' = i <;> simp [hi']
        · simp [hr']
      rw [hs1, map_smul, smul_eq_mul, mul_comm]
    have hexpand : ∀ τ : Fin M → ℕ,
        cov[fun ω ↦ L₁ (fun r ↦ Y (τ r) ω), fun ω ↦ L₂ (fun r ↦ Y (τ r) ω); P] =
          ∑ r : Fin M, ∑ q : Fin M, ∑ i : ι, ∑ j : ι,
            w₁ r i * w₂ q j * cov[fun ω ↦ Y (τ r) ω i, fun ω ↦ Y (τ q) ω j; P] := fun τ ↦ by
      have h1 : (fun ω ↦ L₁ (fun r ↦ Y (τ r) ω)) =
          fun ω ↦ ∑ r : Fin M, ∑ i : ι, w₁ r i * Y (τ r) ω i :=
        funext fun ω ↦ hL_decomp L₁ _
      have h2 : (fun ω ↦ L₂ (fun r ↦ Y (τ r) ω)) =
          fun ω ↦ ∑ q : Fin M, ∑ j : ι, w₂ q j * Y (τ q) ω j :=
        funext fun ω ↦ hL_decomp L₂ _
      rw [h1, h2, covariance_fun_sum_fun_sum
        (fun r ↦ memLp_finsetSum _ fun i _ ↦ (hY_lp (τ r) i).const_mul (w₁ r i))
        (fun q ↦ memLp_finsetSum _ fun j _ ↦ (hY_lp (τ q) j).const_mul (w₂ q j))]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [covariance_fun_sum_fun_sum (fun i ↦ (hY_lp (τ r) i).const_mul (w₁ r i))
        (fun j ↦ (hY_lp (τ q) j).const_mul (w₂ q j))]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [covariance_const_mul_left, covariance_const_mul_right]; ring
    change cov[fun ω ↦ L₁ (fun r ↦ Y (s + r.val) ω), fun ω ↦ L₂ (fun r ↦ Y (s + r.val) ω); P] =
      cov[fun ω ↦ L₁ (fun r ↦ Y r.val ω), fun ω ↦ L₂ (fun r ↦ Y r.val ω); P]
    rw [hexpand (fun r ↦ s + r.val), hexpand (fun r ↦ r.val)]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rcases le_total q.val r.val with hqr | hrq
    · rw [show s + r.val = (s + q.val) + (r.val - q.val) by omega,
        hcov (s + q.val) (r.val - q.val) i j,
        ← hcov q.val (r.val - q.val) i j, Nat.add_sub_of_le hqr]
    · rw [covariance_comm, show s + q.val = (s + r.val) + (q.val - r.val) by omega,
        hcov (s + r.val) (q.val - r.val) j i,
        ← hcov r.val (q.val - r.val) j i, Nat.add_sub_of_le hrq, covariance_comm]

/-- **Weak mixing of a weakly mixing process plus an independent i.i.d. process.** If `Y` is
strictly stationary with weakly mixing path shift, and `D : ℕ → Ω → ι → ℝ` is a measurable i.i.d.
process independent of the full trajectory of `Y`, then the sum `Y + D` has a weakly mixing path
shift. -/
theorem isWeaklyMixing_shift_add_of_indep_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω]
    {Y D : ℕ → Ω → ι → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY_meas : ∀ t, Measurable (Y t)) (hD_meas : ∀ t, Measurable (D t))
    (hY_wm : MeasureTheory.IsWeaklyMixing (TauCeti.Probability.shift (ι → ℝ))
      (TauCeti.Probability.pathLaw P Y))
    (hind : (fun ω t ↦ Y t ω) ⟂ᵢ[P] (fun ω t ↦ D t ω))
    (hD_indep : iIndepFun D P) (hD_ident : ∀ t, IdentDistrib (D t) (D 0) P P) :
    MeasureTheory.IsWeaklyMixing (TauCeti.Probability.shift (ι → ℝ))
      (TauCeti.Probability.pathLaw P (fun t ω ↦ Y t ω + D t ω)) := by
  let α := ι → ℝ
  have hD_erg : IsErgodicProcess D P := isErgodicProcess_of_iIndepFun_identDistrib hD_indep hD_ident
  have hD_stat : IsStationaryProcess D P := hD_erg.isStationaryProcess
  have _ : IsProbabilityMeasure (TauCeti.Probability.pathLaw P D) :=
    (Measure.isProbabilityMeasure_map_iff (Measurable.of_eval hD_meas).aemeasurable).mpr
      inferInstance
  have hD_coord_indep : iIndepFun (fun n (x : ℕ → α) ↦ x n)
      (TauCeti.Probability.pathLaw P D) := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    rw [TauCeti.Probability.pathLaw_def,
      Measure.map_apply (Measurable.of_eval hD_meas)
        (Finset.measurableSet_biInter S fun i hi ↦ (measurable_pi_apply i) (hsets i hi))]
    have hpre : (fun ω n ↦ D n ω) ⁻¹' (⋂ i ∈ S, (fun x : ℕ → α ↦ x i) ⁻¹' sets i) =
        ⋂ i ∈ S, D i ⁻¹' sets i := by ext ω; simp
    rw [hpre, iIndepFun_iff_measure_inter_preimage_eq_mul.mp hD_indep S hsets]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Measure.map_apply (Measurable.of_eval hD_meas) ((measurable_pi_apply i) (hsets i hi))]
    rfl
  have hD_wm : MeasureTheory.IsWeaklyMixing (TauCeti.Probability.shift α)
      (TauCeti.Probability.pathLaw P D) :=
    (Measure.isStronglyMixing_shift_of_iIndepFun (TauCeti.Probability.pathLaw P D)
      hD_coord_indep hD_stat.measurePreserving_shift).isWeaklyMixing
  have hprod_wm := hY_wm.prod hD_wm
  let Φ : (ℕ → α) × (ℕ → α) → (ℕ → α) := fun p t ↦ p.1 t + p.2 t
  have hΦ_meas : Measurable Φ := Measurable.of_eval fun t ↦
    ((measurable_pi_apply t).comp measurable_fst).add ((measurable_pi_apply t).comp measurable_snd)
  have hprod_law : P.map (fun ω ↦ (fun t ↦ Y t ω, fun t ↦ D t ω)) =
      (TauCeti.Probability.pathLaw P Y).prod (TauCeti.Probability.pathLaw P D) := by
    rw [TauCeti.Probability.pathLaw_def, TauCeti.Probability.pathLaw_def]
    exact (indepFun_iff_map_prod_eq_prod_map_map (Measurable.of_eval hY_meas).aemeasurable
      (Measurable.of_eval hD_meas).aemeasurable).mp hind
  have hΦ_mp : MeasurePreserving Φ
      ((TauCeti.Probability.pathLaw P Y).prod (TauCeti.Probability.pathLaw P D))
      (TauCeti.Probability.pathLaw P (fun t ω ↦ Y t ω + D t ω)) := by
    refine ⟨hΦ_meas, ?_⟩
    rw [← hprod_law,
      Measure.map_map hΦ_meas ((Measurable.of_eval hY_meas).prodMk (Measurable.of_eval hD_meas)),
      TauCeti.Probability.pathLaw_def]
    rfl
  exact hΦ_mp.isWeaklyMixing_of_semiconj hprod_wm TauCeti.Probability.measurable_shift (fun _ ↦ rfl)

/-- **Ergodicity of a weakly mixing process plus an independent i.i.d. process.** Under the
hypotheses of `isWeaklyMixing_shift_add_of_indep_iIndepFun`, `fun t ω ↦ Y t ω + D t ω` is strictly
stationary and ergodic under `P`. -/
theorem isErgodicProcess_add_of_indep_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω]
    {Y D : ℕ → Ω → ι → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY_meas : ∀ t, Measurable (Y t)) (hD_meas : ∀ t, Measurable (D t))
    (hY_wm : MeasureTheory.IsWeaklyMixing (TauCeti.Probability.shift (ι → ℝ))
      (TauCeti.Probability.pathLaw P Y))
    (hind : (fun ω t ↦ Y t ω) ⟂ᵢ[P] (fun ω t ↦ D t ω))
    (hD_indep : iIndepFun D P) (hD_ident : ∀ t, IdentDistrib (D t) (D 0) P P) :
    IsErgodicProcess (fun t ω ↦ Y t ω + D t ω) P :=
  ⟨fun t ↦ ((hY_meas t).add (hD_meas t)).aemeasurable,
   (isWeaklyMixing_shift_add_of_indep_iIndepFun hY_meas hD_meas hY_wm hind hD_indep
     hD_ident).ergodic⟩

end StationarityAndAdditiveMixing

end ProbabilityTheory
