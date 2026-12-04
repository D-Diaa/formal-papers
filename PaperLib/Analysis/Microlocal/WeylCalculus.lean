module

public import PaperLib.Analysis.Microlocal.TauQuantization
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Pseudodifferential.AsymptoticSum
public import TauCeti.Analysis.Pseudodifferential.CalderonVaillancourt

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Fourier.Adjoint
import TauCeti.Analysis.Pseudodifferential.Adjoint.Basic
import TauCeti.Analysis.Pseudodifferential.SchwartzMapping
import TauCeti.Analysis.Pseudodifferential.Symbol.Frequency
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Weyl Calculus: Sobolev Boundedness, Asymptotic Expansion, and `L²` Adjoint Symmetry

Building on the left-symbol reduction `a.ofTau τ ha` and `a.ofWeyl ha`, this module establishes
`L²` Calderón–Vaillancourt boundedness and Bessel-potential Sobolev continuity `H^{s + m} → H^s`
for Weyl operators, the full Taylor–Fourier asymptotic expansion
`a.ofTau τ ha ~ ∑ k, (-i τ)^k / k! · (∂_x · ∂_ξ)^k a` with uniform remainders in `S^{m - N}_unif`,
and exact `L²` adjoint reflection `⟨Op_τ(a) u, v⟩ = ⟨u, Op_{1 - τ}(a†) v⟩` yielding formal `L²`
self-adjointness of Hermitian Weyl symbols alongside a concrete Kohn–Nirenberg asymmetry witness.

## Main declarations

* `TauCeti.Symbol.exists_weylQuantizeOrderZeroLp`, `TauCeti.Symbol.exists_weylQuantizeOrderZero`,
  `TauCeti.Symbol.exists_weylQuantizeSobolev`: `L²` Calderón–Vaillancourt and `H^{s + m} → H^s`
  boundedness of Weyl operators.
* `TauCeti.Symbol.tauTerm`, `TauCeti.Symbol.coefficient_tauTerm`, `TauCeti.Symbol.tauRemainder`,
  `TauCeti.Symbol.isUniform_tauRemainder`, `TauCeti.Symbol.ofTau_eq_sum_tauTerm_add_tauRemainder`,
  `TauCeti.Symbol.isAsymptoticSum_ofTau`, `TauCeti.Symbol.ofWeyl_eq_add_sub_add_tauRemainder_two`:
  recursive and closed word-sum asymptotic terms, uniform remainders, asymptotic sum in `S^m_{1,0}`,
  and second-order Weyl shift expansion.
* `TauCeti.Symbol.integral_inner_tauQuantizeValue_adjoint`,
  `TauCeti.Symbol.integral_inner_weylQuantizeValue_adjoint`,
  `TauCeti.Symbol.integral_inner_weylQuantizeValue_selfAdjoint`,
  `TauCeti.Symbol.im_integral_inner_weylQuantizeValue_selfAdjoint`,
  `TauCeti.Symbol.exists_im_integral_inner_quantizeSchwartzValue_ne_zero_and_weyl_eq_zero`:
  interpolated `L²` adjoint reflection, exact Weyl formal self-adjointness, and Kohn–Nirenberg
  asymmetry witness.
-/

public section

noncomputable section

open scoped FourierTransform SchwartzMap RealInnerProductSpace InnerProductSpace LineDeriv ContDiff
  BesselPotentialSpace ENNReal
open MeasureTheory Real FourierTransform Module Finset TemperedDistribution

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m : ℝ}

/-! ### Fourier-side kernel, Calderón–Vaillancourt, and Sobolev boundedness -/

section TauFourierSobolev

private def tauFreqKernel {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (a : Symbol n V W m) (τ : ℝ)
    (u : 𝓢(CoordinateSpace n, V)) (q : CoordinateSpace n × CoordinateSpace n) : W :=
  𝓕 (fun z ↦ a.coefficient (z, (2 * π) • ((1 - τ) • q.1 + τ • q.2))) (q.2 - q.1) (𝓕 u q.1)

private theorem rpow_mul_norm_tauKernel_apply_le {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {a : Symbol n V W m}
    {s τ C₀ : ℝ} {N : ℕ} (hC₀ : 0 ≤ C₀)
    (hdecay : ∀ η ξ : CoordinateSpace n,
      (1 + ‖η‖) ^ N * ‖𝓕 (fun x ↦ a.coefficient (x, ξ)) η‖ ≤ C₀ * (1 + ‖ξ‖ ^ 2) ^ (m / 2))
    (β α : CoordinateSpace n) (v : V) :
    (1 + ‖β‖ ^ 2) ^ (s / 2) *
        ‖𝓕 (fun z ↦ a.coefficient (z, (2 * π) • ((1 - τ) • α + τ • β))) (β - α) v‖ ≤
      (2 ^ (|s| / 2) * C₀ * (2 * π) ^ |m| * 2 ^ (|m| / 2) * max |τ| 1 ^ |m|) *
        (1 + ‖β - α‖) ^ (-((N : ℝ) - (|s| + |m|))) *
        ((1 + ‖α‖ ^ 2) ^ ((s + m) / 2) * ‖v‖) := by
  set A := 𝓕 (fun z ↦ a.coefficient (z, (2 * π) • ((1 - τ) • α + τ • β))) (β - α)
  set t := 1 + ‖β - α‖; have ht : 0 < t := by positivity
  have hA : ‖A‖ ≤ C₀ * (1 + ‖(2 * π) • ((1 - τ) • α + τ • β)‖ ^ 2) ^ (m / 2) * (t ^ N)⁻¹ := by
    rw [le_mul_inv_iff₀ (by positivity), mul_comm]; exact hdecay _ _
  have hchord : (1 - τ) • α + τ • β = α + τ • (β - α) := by module
  have hscale := one_add_norm_smul_sq_rpow_le (c := 2 * π) (by linarith [Real.two_le_pi]) m
    (α + τ • (β - α))
  have hpeetre_m := one_add_norm_add_sq_rpow_le_mul m α (τ • (β - α))
  have hr : 1 ≤ max |τ| 1 := le_max_right _ _
  have hshift_τ : (1 + ‖τ • (β - α)‖ ^ 2) ^ (|m| / 2) ≤
      max |τ| 1 ^ |m| * (1 + ‖β - α‖ ^ 2) ^ (|m| / 2) := by
    have h := one_add_norm_smul_sq_rpow_le hr |m| (β - α); rw [abs_abs] at h
    refine le_trans ?_ h; gcongr
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (zero_le_one.trans hr)]
    gcongr; exact le_max_left _ _
  have hpeetre_s := one_add_norm_sq_rpow_le_mul_sub s β α
  have hbr_s : (1 + ‖β - α‖ ^ 2) ^ (|s| / 2) ≤ t ^ |s| :=
    one_add_norm_sq_rpow_le_one_add_norm_rpow _ (abs_nonneg _)
  have hbr_m : (1 + ‖β - α‖ ^ 2) ^ (|m| / 2) ≤ t ^ |m| :=
    one_add_norm_sq_rpow_le_one_add_norm_rpow _ (abs_nonneg _)
  have hk : t ^ |s| * (t ^ |m| * (t ^ N)⁻¹) = t ^ (-((N : ℝ) - (|s| + |m|))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg ht.le, ← Real.rpow_add ht, ← Real.rpow_add ht]; ring_nf
  have hw : (1 + ‖α‖ ^ 2) ^ (s / 2) * (1 + ‖α‖ ^ 2) ^ (m / 2) =
      (1 + ‖α‖ ^ 2) ^ ((s + m) / 2) := by rw [← Real.rpow_add (by positivity)]; ring_nf
  have hA_bound : ‖A‖ ≤ C₀ * ((2 * π) ^ |m| * (2 ^ (|m| / 2) * (1 + ‖α‖ ^ 2) ^ (m / 2) *
      (max |τ| 1 ^ |m| * t ^ |m|))) * (t ^ N)⁻¹ := by
    refine hA.trans ?_; rw [hchord]; gcongr
    exact hscale.trans (by
      gcongr; exact hpeetre_m.trans (by gcongr; exact hshift_τ.trans (by gcongr)))
  calc (1 + ‖β‖ ^ 2) ^ (s / 2) * ‖A v‖
      ≤ (2 ^ (|s| / 2) * t ^ |s| * (1 + ‖α‖ ^ 2) ^ (s / 2)) *
          ((C₀ * ((2 * π) ^ |m| * (2 ^ (|m| / 2) * (1 + ‖α‖ ^ 2) ^ (m / 2) *
            (max |τ| 1 ^ |m| * t ^ |m|))) * (t ^ N)⁻¹) * ‖v‖) :=
        mul_le_mul (hpeetre_s.trans (by gcongr))
          ((A.le_opNorm v).trans (mul_le_mul_of_nonneg_right hA_bound (norm_nonneg v)))
          (norm_nonneg _) (by positivity)
    _ = (2 ^ (|s| / 2) * C₀ * (2 * π) ^ |m| * 2 ^ (|m| / 2) * max |τ| 1 ^ |m|) *
          (t ^ |s| * (t ^ |m| * (t ^ N)⁻¹)) *
          (((1 + ‖α‖ ^ 2) ^ (s / 2) * (1 + ‖α‖ ^ 2) ^ (m / 2)) * ‖v‖) := by ring
    _ = _ := by rw [hk, hw]

private theorem continuous_tauFreqKernel {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport)
    (τ : ℝ) (u : 𝓢(CoordinateSpace n, V)) : Continuous (tauFreqKernel a τ u) := by
  have h1 := ha.continuous_fourier_slice.comp (by fun_prop : Continuous
    fun q : CoordinateSpace n × CoordinateSpace n ↦
      ((q.2 - q.1, (2 * π) • ((1 - τ) • q.1 + τ • q.2)) : CoordinateSpace n × CoordinateSpace n))
  simp only [Function.comp_def] at h1
  exact h1.clm_apply ((𝓕 u).continuous.comp continuous_fst)

private theorem integrable_tauFreqKernel {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport)
    (τ : ℝ) (u : 𝓢(CoordinateSpace n, V)) :
    Integrable (tauFreqKernel a τ u) (volume.prod volume) := by
  set N : ℕ := ⌈|m|⌉₊ + n + 1
  obtain ⟨C₀, hC₀, hdecay⟩ := ha.exists_one_add_norm_pow_mul_norm_fourier_le N
  set D := 2 ^ (|(0 : ℝ)| / 2) * C₀ * (2 * π) ^ |m| * 2 ^ (|m| / 2) * max |τ| 1 ^ |m|
  have hk_int : Integrable fun η : CoordinateSpace n ↦
      (1 + ‖η‖) ^ (-((N : ℝ) - (|(0 : ℝ)| + |m|))) := integrable_one_add_norm (by
    rw [finrank_euclideanSpace, Fintype.card_fin]; have := Nat.le_ceil |m|
    simp only [abs_zero, zero_add]; push_cast [N]; linarith)
  have hu_int : Integrable fun α : CoordinateSpace n ↦
      (1 + ‖α‖ ^ 2) ^ (((0 : ℝ) + m) / 2) * ‖𝓕 u α‖ :=
    (𝓕 u).integrable_one_add_norm_sq_rpow_mul_norm ((0 + m) / 2)
  have hs₁ : MeasurePreserving
      (fun q : CoordinateSpace n × CoordinateSpace n ↦ (q.1, q.2 - q.1))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (measurable_snd.sub measurable_fst)
      (.of_forall fun α ↦ (measurePreserving_sub_right volume α).map_eq)
  refine (hs₁.integrable_comp_of_integrable ((hu_int.mul_prod hk_int).const_mul D)).mono'
    (continuous_tauFreqKernel ha τ u).aestronglyMeasurable (.of_forall fun ⟨α, β⟩ ↦ ?_)
  dsimp only [Function.comp_apply, tauFreqKernel]
  have hb := rpow_mul_norm_tauKernel_apply_le (s := 0) (τ := τ) hC₀ hdecay β α (𝓕 u α)
  rw [zero_div, Real.rpow_zero, one_mul] at hb; exact hb.trans_eq (by ring)

private theorem fourier_quantizeUniformCLM_ofTau {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport) (τ : ℝ)
    (u : 𝓢(CoordinateSpace n, V)) (β : CoordinateSpace n) :
    (𝓕 (quantizeUniformCLM (a.ofTau τ ha) (a.isUniform_ofTau τ ha) u) :
      𝓢(CoordinateSpace n, W)) β = ∫ α, tauFreqKernel a τ u (α, β) := by
  set U : 𝓢(CoordinateSpace n, W) := quantizeUniformCLM (a.ofTau τ ha) (a.isUniform_ofTau τ ha) u
  set G : CoordinateSpace n → W := fun η ↦ ∫ α, tauFreqKernel a τ u (α, η)
  set N : ℕ := ⌈|m|⌉₊
  obtain ⟨C₀, hC₀, hdecay⟩ := ha.exists_one_add_norm_pow_mul_norm_fourier_le N
  set D := 2 ^ (|(0 : ℝ)| / 2) * C₀ * (2 * π) ^ |m| * 2 ^ (|m| / 2) * max |τ| 1 ^ |m|
  have hcont := continuous_tauFreqKernel ha τ u
  have hG_cont : Continuous G := continuous_iff_continuousAt.2 fun β₀ ↦ continuousAt_of_dominated
    (.of_forall fun η ↦ (hcont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    (.of_forall fun η ↦ .of_forall fun α ↦ by
      have hb := rpow_mul_norm_tauKernel_apply_le (s := 0) (τ := τ) hC₀ hdecay η α (𝓕 u α)
      rw [zero_div, Real.rpow_zero, one_mul] at hb
      have ht1 : (1 + ‖η - α‖) ^ (-((N : ℝ) - (|(0 : ℝ)| + |m|))) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (norm_nonneg _))
          (by simp only [abs_zero, zero_add, N]; linarith [Nat.le_ceil |m|])
      exact hb.trans ((mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) ht1) (by positivity))))
    (((𝓕 u).integrable_one_add_norm_sq_rpow_mul_norm ((0 + m) / 2)).const_mul D)
    (.of_forall fun α ↦ (hcont.comp (continuous_const.prodMk continuous_id)).continuousAt)
  have hUG (x : CoordinateSpace n) : U x = 𝓕⁻ G x := by
    set Hx : CoordinateSpace n × CoordinateSpace n → W :=
      fun q ↦ (𝐞 ⟪q.2, x⟫ : ℂ) • tauFreqKernel a τ u q
    have hHx : Integrable Hx (volume.prod volume) :=
      (integrable_tauFreqKernel ha τ u).norm.mono'
        (((Real.continuous_fourierChar.comp
          (continuous_snd.inner continuous_const)).subtype_val).smul hcont).aestronglyMeasurable
        (.of_forall fun q ↦ by rw [norm_smul, Circle.norm_coe, one_mul])
    calc U x = ∫ α, ∫ η, Hx (α, η) := by
          rw [quantizeUniformCLM_apply, quantizeSchwartzValue_def]
          refine integral_congr_ae (.of_forall fun α ↦ ?_); dsimp only
          rw [coefficient_ofTau, ContinuousLinearMap.integral_apply
            (ha.integrable_fourierChar_smul_fourier_slice_add_smul (2 * π * τ) x ((2 * π) • α)),
            Circle.smul_def, ← integral_smul, ← integral_sub_right_eq_self _ α]
          refine integral_congr_ae (.of_forall fun η ↦ ?_); dsimp only [Hx, tauFreqKernel]
          have hfreq : (2 * π) • α + (2 * π * τ) • (η - α) = (2 * π) • ((1 - τ) • α + τ • η) := by
            module
          have hph : ⟪α, x⟫ + ⟪η - α, x⟫ = ⟪η, x⟫ := by rw [← inner_add_left, add_sub_cancel]
          simp only [hfreq, smul_apply, smul_smul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, hph]
      _ = ∫ η, ∫ α, Hx (α, η) := integral_integral_swap hHx
      _ = 𝓕⁻ G x := by
          rw [Real.fourierInv_eq]; exact integral_congr_ae (.of_forall fun η ↦ by
            dsimp only [Hx, G]; rw [Circle.smul_def, integral_smul])
  have hFG : 𝓕 G = fun x ↦ U (-x) := funext fun x ↦ by
    rw [hUG (-x), Real.fourier_eq, Real.fourierInv_eq]
    exact integral_congr_ae (.of_forall fun η ↦ by dsimp only; rw [inner_neg_right])
  have hFG_int : Integrable (𝓕 G) := by
    rw [hFG]
    exact (Measure.measurePreserving_neg volume).integrable_comp_of_integrable U.integrable
  rw [SchwartzMap.fourier_coe, funext hUG]
  exact congrFun
    (hG_cont.fourier_fourierInv_eq (integrable_tauFreqKernel ha τ u).integral_prod_right hFG_int) β

private theorem eLpNorm_smul_fourier_ofTau_le {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport) (τ s : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      eLpNorm (fun β ↦ (((1 + ‖β‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
          (𝓕 (quantizeUniformCLM (a.ofTau τ ha) (a.isUniform_ofTau τ ha) u) :
            𝓢(CoordinateSpace n, W)) β) 2 volume ≤
        ENNReal.ofReal C *
          eLpNorm (fun α ↦ (((1 + ‖α‖ ^ 2) ^ ((s + m) / 2) : ℝ) : ℂ) • 𝓕 u α) 2 volume := by
  set N : ℕ := ⌈|s| + |m|⌉₊ + n + 1
  obtain ⟨C₀, hC₀, hdecay⟩ := ha.exists_one_add_norm_pow_mul_norm_fourier_le N
  set k : CoordinateSpace n → ℝ := fun η ↦ (1 + ‖η‖) ^ (-((N : ℝ) - (|s| + |m|)))
  have hk_int : Integrable k := integrable_one_add_norm (by
    rw [finrank_euclideanSpace, Fintype.card_fin]; have := Nat.le_ceil (|s| + |m|)
    push_cast [N]; linarith)
  set B := 2 ^ (|s| / 2) * C₀ * (2 * π) ^ |m| * 2 ^ (|m| / 2) * max |τ| 1 ^ |m|
  have hB : 0 ≤ B := by positivity
  have hIk : 0 ≤ ∫ η, k η := integral_nonneg fun _ ↦ by positivity
  refine ⟨B * ∫ η, k η, mul_nonneg hB hIk, fun u ↦ ?_⟩
  set U := quantizeUniformCLM (a.ofTau τ ha) (a.isUniform_ofTau τ ha) u
  set A := ENNReal.ofReal (B * ∫ η, k η)
  have hpt (β : CoordinateSpace n) :
      ‖(((1 + ‖β‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • (𝓕 U : 𝓢(CoordinateSpace n, W)) β‖ₑ ≤
        ∫⁻ α, ENNReal.ofReal (B * k (β - α)) *
          ‖(((1 + ‖α‖ ^ 2) ^ ((s + m) / 2) : ℝ) : ℂ) • 𝓕 u α‖ₑ := by
    rw [fourier_quantizeUniformCLM_ofTau ha τ u β, eNorm_smul]
    calc ‖(((1 + ‖β‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)‖ₑ * ‖∫ α, tauFreqKernel a τ u (α, β)‖ₑ
        ≤ ‖(((1 + ‖β‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)‖ₑ * ∫⁻ α, ‖tauFreqKernel a τ u (α, β)‖ₑ := by
          gcongr; exact eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ α, ENNReal.ofReal ((1 + ‖β‖ ^ 2) ^ (s / 2) * ‖tauFreqKernel a τ u (α, β)‖) := by
          rw [← lintegral_const_mul' _ _ eNorm_ne_top]; refine lintegral_congr fun α ↦ ?_
          rw [ENNReal.ofReal_mul (by positivity), ofReal_norm, ← ofReal_norm, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
      _ ≤ _ := lintegral_mono fun α ↦ by
          rw [eNorm_smul, ← ofReal_norm, ← ofReal_norm, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (rpow_mul_norm_tauKernel_apply_le hC₀ hdecay β α (𝓕 u α))
  have hint : ∫⁻ η, ENNReal.ofReal (B * k η) = A := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hk_int.const_mul B)
      (.of_forall fun η ↦ mul_nonneg hB (Real.rpow_nonneg (by positivity) _)), integral_const_mul]
  have hkcont : Continuous k := (continuous_const.add continuous_norm).rpow_const fun x ↦
    Or.inl (add_pos_of_pos_of_nonneg one_pos (norm_nonneg x)).ne'
  have hkmeas : AEMeasurable (Function.uncurry fun x y : CoordinateSpace n ↦
      ENNReal.ofReal (B * k (x - y))) (volume.prod volume) :=
    (ENNReal.continuous_ofReal.comp (continuous_const.mul
      (hkcont.comp (continuous_fst.sub continuous_snd)))).measurable.aemeasurable
  have hw (r : ℝ) : Continuous fun x : CoordinateSpace n ↦ (((1 + ‖x‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) :=
    (by fun_prop : (fun x : CoordinateSpace n ↦
      (((1 + ‖x‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)).HasTemperateGrowth).1.continuous
  have hgmeas : AEStronglyMeasurable
      (fun α : CoordinateSpace n ↦ (((1 + ‖α‖ ^ 2) ^ ((s + m) / 2) : ℝ) : ℂ) • 𝓕 u α) :=
    ((hw (s + m)).smul (𝓕 u).continuous).aestronglyMeasurable
  calc _ ≤ eLpNorm (fun β ↦ ∫⁻ α, ENNReal.ofReal (B * k (β - α)) *
          ‖(((1 + ‖α‖ ^ 2) ^ ((s + m) / 2) : ℝ) : ℂ) • 𝓕 u α‖ₑ) 2 volume :=
        eLpNorm_mono_eNorm ((hw s).smul (𝓕 U).continuous).aestronglyMeasurable
          fun β ↦ by rw [eNorm_eq_self]; exact hpt β
    _ ≤ _ := TauCeti.eLpNorm_lintegral_mul_le hkmeas hgmeas.eNorm (p := 2) one_le_two
        (A := A) (B := A)
        (.of_forall fun x ↦ ((lintegral_sub_left_eq_self _ x).trans hint).le)
        (.of_forall fun y ↦ ((lintegral_sub_right_eq_self _ y).trans hint).le)
    _ = _ := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num), eLpNorm_eNorm _ hgmeas,
          sub_add_cancel, ENNReal.rpow_one]

/-- **`L²` Calderón–Vaillancourt boundedness for Weyl operators (Hilbert-space fibres).** -/
theorem exists_weylQuantizeOrderZeroLp {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (a : Symbol n V W 0) (ha : a.HasCompactSpatialSupport) :
    ∃ T : Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
        Lp W 2 (volume : Measure (CoordinateSpace n)),
      ∀ u : 𝓢(CoordinateSpace n, V),
        T (u.toLp 2) =ᵐ[volume] weylQuantizeValue a.coefficient u := by
  obtain ⟨T, hT⟩ := (a.ofWeyl ha).exists_quantizeUniformOrderZeroLp (a.isUniform_ofWeyl ha)
  exact ⟨T, fun u ↦ (hT u).trans (.of_forall fun x ↦ a.quantizeSchwartzValue_ofWeyl ha u x)⟩

/-- **`L²` Calderón–Vaillancourt boundedness for Weyl operators on `H⁰` (finite-dimensional
fibres).** -/
theorem exists_weylQuantizeOrderZero {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [CompleteSpace W] [FiniteDimensional ℂ W] (a : Symbol n V W 0)
    (ha : a.HasCompactSpatialSupport) :
    ∃ T : H^{0}(CoordinateSpace n, V) →L[ℂ] H^{0}(CoordinateSpace n, W),
      ∀ (u : 𝓢(CoordinateSpace n, V)) (φ : 𝓢(CoordinateSpace n, ℂ)),
        (T (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u)).toDistr φ =
          ∫ x, φ x • weylQuantizeValue a.coefficient u x := by
  obtain ⟨T, hT⟩ := (a.ofWeyl ha).exists_quantizeUniformOrderZero (a.isUniform_ofWeyl ha)
  refine ⟨T, fun u φ ↦ (hT u φ).trans ?_⟩; simp_rw [a.quantizeSchwartzValue_ofWeyl ha u]

/-- **Bessel-potential Sobolev boundedness of Weyl operators** from `H^{s + m}` to `H^s`. -/
theorem exists_weylQuantizeSobolev {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (a : Symbol n V W m) (ha : a.HasCompactSpatialSupport) (s : ℝ) :
    ∃ T : H^{s + m}(CoordinateSpace n, V) →L[ℂ] H^{s}(CoordinateSpace n, W),
      ∀ (u : 𝓢(CoordinateSpace n, V)) (φ : 𝓢(CoordinateSpace n, ℂ)),
        (T (SchwartzMap.toBesselPotentialSpaceCLM (s + m) 2 u)).toDistr φ =
          ∫ x, φ x • weylQuantizeValue a.coefficient u x := by
  let L_schwartz : 𝓢(CoordinateSpace n, V) →L[ℂ] H^{s}(CoordinateSpace n, W) :=
    SchwartzMap.toBesselPotentialSpaceCLM s 2 ∘L
      quantizeUniformCLM (a.ofTau (1 / 2) ha) (a.isUniform_ofTau (1 / 2) ha)
  obtain ⟨C, hC0, hC⟩ := eLpNorm_smul_fourier_ofTau_le ha (1 / 2) s
  have hnorm (u : 𝓢(CoordinateSpace n, V)) :
      ‖L_schwartz u‖ ≤ C * ‖SchwartzMap.toBesselPotentialSpaceCLM (s + m) 2 u‖ := by
    dsimp only [L_schwartz, ContinuousLinearMap.comp_apply]
    rw [SchwartzMap.norm_toBesselPotentialSpaceCLM, SchwartzMap.norm_toBesselPotentialSpaceCLM,
      ← ENNReal.toReal_ofReal hC0, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier (s + m) u 2).eLpNorm_ne_top) (hC u)
  let e := (SchwartzMap.toBesselPotentialSpaceCLM (E := CoordinateSpace n) (F := V)
    (s + m) 2).toLinearMap
  let T := L_schwartz.toLinearMap.extendOfNorm e
  refine ⟨T, fun u φ ↦ ?_⟩
  have h_ext := LinearMap.extendOfNorm_eq (f := L_schwartz.toLinearMap) (e := e)
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (s + m) ENNReal.ofNat_ne_top) ⟨C, hnorm⟩ u
  change (T (e u)).toDistr φ = _
  rw [show T (e u) = L_schwartz u from h_ext]
  dsimp only [L_schwartz, ContinuousLinearMap.comp_apply]
  rw [SchwartzMap.toDistr_toBesselPotentialSpaceCLM, SchwartzMap.coe_apply]
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [quantizeUniformCLM_apply, a.quantizeSchwartzValue_ofTau (1 / 2) ha u x,
      ← weylQuantizeValue_def])

end TauFourierSobolev

/-! ### Asymptotic expansion of the `τ`-quantized left symbol -/

section TauAsymptotic

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W]

/-- The `k`-th term `T_{τ, k}(a) ∈ S^{m - k}` in the asymptotic expansion of `a.ofTau τ ha`. -/
def tauTerm (τ : ℝ) : {m : ℝ} → Symbol n V W m → (k : ℕ) → Symbol n V W (m - k)
  | _, a, 0 => inclusion (by simp) a
  | _, a, k + 1 => inclusion (by push_cast; linarith)
      ((-Complex.I * τ / (k + 1)) • ∑ j, tauTerm τ (spatialDeriv j (frequencyDeriv j a)) k)

/-- Base case `k = 0` of `tauTerm`: `T_{τ, 0}(a)` is `a` viewed in `S^{m - 0}`. -/
theorem tauTerm_zero (τ : ℝ) (a : Symbol n V W m) :
    tauTerm τ a 0 = inclusion (by simp) a := by rw [tauTerm]

/-- Recursive step for `tauTerm` at order `k + 1`. -/
theorem tauTerm_succ (τ : ℝ) (a : Symbol n V W m) (k : ℕ) :
    tauTerm τ a (k + 1) = inclusion (by push_cast; linarith)
      ((-Complex.I * τ / (k + 1)) • ∑ j, tauTerm τ (spatialDeriv j (frequencyDeriv j a)) k) := by
  rw [tauTerm]

/-- Pointwise evaluation of the zeroth asymptotic term `tauTerm τ a 0`. -/
@[simp, grind =] theorem coefficient_tauTerm_zero (τ : ℝ) (a : Symbol n V W m)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (tauTerm τ a 0).coefficient p = a.coefficient p := by rw [tauTerm_zero, coefficient_inclusion]

/-- Pointwise recursive step for `(tauTerm τ a (k + 1)).coefficient`. -/
theorem coefficient_tauTerm_succ (τ : ℝ) (a : Symbol n V W m) (k : ℕ)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (tauTerm τ a (k + 1)).coefficient p = (-Complex.I * τ / (k + 1)) •
      ∑ j, (tauTerm τ (spatialDeriv j (frequencyDeriv j a)) k).coefficient p := by
  simp [tauTerm_succ]

/-- **Closed word-sum formula for `tauTerm`.** -/
theorem coefficient_tauTerm (τ : ℝ) (a : Symbol n V W m) (k : ℕ) (x ξ : CoordinateSpace n) :
    (tauTerm τ a k).coefficient (x, ξ) = ((-Complex.I * τ) ^ k / k.factorial) •
      ∑ w : Fin k → Fin n, mixedDeriv (List.ofFn w) (List.ofFn w) a.coefficient x ξ := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [coefficient_tauTerm_succ, ← (Fin.snocEquiv fun _ ↦ Fin n).sum_comp, Fintype.sum_prod_type]
    simp only [ih, mixedDeriv_frequencyDeriv, mixedDeriv_spatialDeriv, Finset.smul_sum, smul_smul,
      Fin.snocEquiv_apply, List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    congr 1; rw [Nat.factorial_succ]; push_cast; field_simp; ring

/-- Spatial differentiation commutes with the asymptotic term `tauTerm`. -/
@[simp] theorem spatialDeriv_tauTerm (τ : ℝ) (l : Fin n) (a : Symbol n V W m) (k : ℕ) :
    spatialDeriv l (tauTerm τ a k) = tauTerm τ (spatialDeriv l a) k := by
  induction k generalizing m with
  | zero => simp [tauTerm_zero]
  | succ k ih =>
    simp only [tauTerm_succ, spatialDeriv_inclusion, map_smul, map_sum, ih]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
      rw [spatialDeriv_comm l j, spatialDeriv_frequencyDeriv_comm l j])

/-- Frequency derivative of `tauTerm` on coefficients. -/
theorem coefficient_frequencyDeriv_tauTerm (τ : ℝ) (l : Fin n) (a : Symbol n V W m) (k : ℕ)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (frequencyDeriv l (tauTerm τ a k)).coefficient p =
      (tauTerm τ (frequencyDeriv l a) k).coefficient p := by
  induction k generalizing m with
  | zero => simp [tauTerm_zero]
  | succ k ih =>
    simp only [tauTerm_succ, frequencyDeriv_inclusion, map_smul, map_sum, coefficient_inclusion,
      coefficient_smul, coefficient_sum, Pi.smul_apply, Finset.sum_apply]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
      rw [ih, ← spatialDeriv_frequencyDeriv_comm j l, frequencyDeriv_comm l j])

private def tauShiftIntegrand (a : Symbol n V W m) (s : ℝ) (x ξ θ : CoordinateSpace n) :
    V →L[ℂ] W := (𝐞 ⟪θ, x⟫ : ℂ) • 𝓕 (fun z ↦ a.coefficient (z, ξ + s • θ)) θ

private theorem hasDerivAt_tauShiftIntegrand {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) (s : ℝ) (x ξ θ : CoordinateSpace n) :
    HasDerivAt (fun s ↦ tauShiftIntegrand a (2 * π * s) x ξ θ)
      (∑ j, (-Complex.I) •
        tauShiftIntegrand (spatialDeriv j (frequencyDeriv j a)) (2 * π * s) x ξ θ) s := by
  set ζ := ξ + (2 * π * s) • θ; have hF := ha.hasFDerivAt_fourier_slice θ ζ
  have hl : HasDerivAt (fun s : ℝ ↦ ξ + (2 * π * s) • θ) ((2 * π) • θ) s := by
    simpa [mul_comm (2 * π)] using (((hasDerivAt_id s).const_mul (2 * π)).smul_const θ).const_add ξ
  refine ((hF.comp_hasDerivAt s hl).const_smul (𝐞 ⟪θ, x⟫ : ℂ)).congr_deriv ?_
  have hD (j : Fin n) : (∫ y, (𝐞 (-⟪y, θ⟫) : ℂ) •
      fderiv ℝ (fun ζ ↦ a.coefficient (y, ζ)) ζ) (EuclideanSpace.single j 1) =
        𝓕 (fun y ↦ (frequencyDeriv j a).coefficient (y, ζ)) θ := by
    rw [← ha.coordinateDeriv_fourier_slice j θ ζ, coordinateDeriv_cons, coordinateDeriv_nil,
      hF.fderiv]
  rw [ContinuousLinearMap.apply_eq_sum_single, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [hD, tauShiftIntegrand, (ha.frequencyDeriv j).fourier_spatialDeriv_slice,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul, PiLp.smul_apply, smul_eq_mul,
    ← Complex.coe_smul, smul_smul]
  congr 1; push_cast; linear_combination ((↑(𝐞 ⟪θ, x⟫) * 2 * ↑π * ↑(θ.ofLp j)) : ℂ) * Complex.I_sq

private theorem hasDerivAt_coefficient_ofTau {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport)
    (s₀ : ℝ) (x ξ : CoordinateSpace n) :
    HasDerivAt (fun s ↦ (a.ofTau s ha).coefficient (x, ξ))
      ((-Complex.I) • ∑ j, ((spatialDeriv j (frequencyDeriv j a)).ofTau s₀
        ((ha.frequencyDeriv j).spatialDeriv j)).coefficient (x, ξ)) s₀ := by
  have hb (j : Fin n) := (ha.frequencyDeriv j).spatialDeriv j
  set R := 2 * π * (|s₀| + 1)
  choose C _ hC using fun j ↦ (hb j).exists_norm_fourier_slice_sub_smul_le R
  have hball : ∀ s ∈ Metric.ball s₀ 1, |-(2 * π * s)| ≤ R := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at hs; rw [abs_neg, abs_mul, abs_of_pos two_pi_pos]
    exact mul_le_mul_of_nonneg_left (by linarith [abs_sub_abs_le_abs_sub s s₀]) two_pi_pos.le
  set F' : ℝ → CoordinateSpace n → V →L[ℂ] W := fun s θ ↦
    ∑ j, (-Complex.I) • tauShiftIntegrand (spatialDeriv j (frequencyDeriv j a)) (2 * π * s) x ξ θ
  set bound : CoordinateSpace n → ℝ := fun θ ↦
    ∑ j, C j * ((1 + ‖θ‖) ^ (-((n : ℝ) + 1)) * (1 + ‖ξ‖ ^ 2) ^ ((m - 1) / 2))
  have hint (j : Fin n) : Integrable fun θ ↦ (-Complex.I) •
      tauShiftIntegrand (spatialDeriv j (frequencyDeriv j a)) (2 * π * s₀) x ξ θ :=
    ((hb j).integrable_fourierChar_smul_fourier_slice_add_smul (2 * π * s₀) x ξ).smul (-Complex.I)
  have hcont {μ : ℝ} {c : Symbol n V W μ} (hc : c.HasCompactSpatialSupport) (r : ℝ) :
      Continuous fun θ : CoordinateSpace n ↦ tauShiftIntegrand c r x ξ θ := by
    simpa only [tauShiftIntegrand, neg_smul, sub_neg_eq_add] using
      hc.continuous_fourierChar_smul_fourier_slice_sub_smul (-r) x ξ
  have hbound : ∀ᵐ θ ∂(volume : Measure (CoordinateSpace n)), ∀ s ∈ Metric.ball s₀ 1,
      ‖F' s θ‖ ≤ bound θ := .of_forall fun θ s hs ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      simpa only [tauShiftIntegrand, neg_smul, sub_neg_eq_add, norm_smul, norm_neg, Complex.norm_I,
        Circle.norm_coe, one_mul] using hC j _ (hball s hs) θ ξ)
  obtain ⟨-, h⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s θ ↦ tauShiftIntegrand a (2 * π * s) x ξ θ) (F' := F')
    (Metric.ball_mem_nhds s₀ one_pos)
    (.of_forall fun s ↦ (hcont ha (2 * π * s)).aestronglyMeasurable)
    (ha.integrable_fourierChar_smul_fourier_slice_add_smul (2 * π * s₀) x ξ)
    (continuous_finsetSum _ fun j _ ↦
      (hcont (hb j) (2 * π * s₀)).const_smul (-Complex.I)).aestronglyMeasurable
    hbound (integrable_finsetSum _ fun j _ ↦
      (integrable_one_add_norm_rpow_neg_add_one.mul_const _).const_mul _)
    (.of_forall fun θ s _ ↦ hasDerivAt_tauShiftIntegrand ha s x ξ θ)
  have heq : (fun s ↦ (a.ofTau s ha).coefficient (x, ξ)) =
      fun s ↦ ∫ θ, tauShiftIntegrand a (2 * π * s) x ξ θ :=
    funext fun s ↦ a.coefficient_ofTau s ha x ξ
  rw [heq]; refine h.congr_deriv ?_; dsimp only [F']
  rw [integral_finsetSum _ fun j _ ↦ hint j, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [integral_smul (-Complex.I) _, coefficient_ofTau]; rfl

private def tauRemainderSymbol (τ : ℝ) (a : Symbol n V W m) (ha : a.HasCompactSpatialSupport)
    (N : ℕ) : Symbol n V W m :=
  a.ofTau τ ha - ∑ k ∈ range N, inclusion (sub_le_self _ (Nat.cast_nonneg k)) (tauTerm τ a k)

private theorem coefficient_tauRemainderSymbol_eq (τ : ℝ) (a : Symbol n V W m)
    (ha : a.HasCompactSpatialSupport) (N : ℕ) (x ξ : CoordinateSpace n) :
    (tauRemainderSymbol τ a ha N).coefficient (x, ξ) =
      (a.ofTau τ ha).coefficient (x, ξ) -
        ∑ k ∈ range N, τ ^ k • (tauTerm 1 a k).coefficient (x, ξ) := by
  rw [tauRemainderSymbol, coefficient_sub, coefficient_sum, Pi.sub_apply, Finset.sum_apply]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coefficient_inclusion, coefficient_tauTerm, coefficient_tauTerm, ← Complex.coe_smul,
    smul_smul]; congr 1; push_cast; ring

private theorem hasDerivAt_tauRemainderSymbol {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport)
    (N : ℕ) (s : ℝ) (x ξ : CoordinateSpace n) :
    HasDerivAt (fun t ↦ (tauRemainderSymbol t a ha (N + 1)).coefficient (x, ξ))
      ((-Complex.I) • ∑ j, (tauRemainderSymbol s (spatialDeriv j (frequencyDeriv j a))
        ((ha.frequencyDeriv j).spatialDeriv j) N).coefficient (x, ξ)) s := by
  simp_rw [coefficient_tauRemainderSymbol_eq]
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ k ∈ range (N + 1),
      t ^ k • (tauTerm 1 a k).coefficient (x, ξ))
      (∑ k ∈ range N, s ^ k • ((-Complex.I) •
        ∑ j, (tauTerm 1 (spatialDeriv j (frequencyDeriv j a)) k).coefficient (x, ξ))) s := by
    refine (HasDerivAt.fun_sum (u := range (N + 1)) fun k _ ↦
      (hasDerivAt_pow k s).smul_const ((tauTerm 1 a k).coefficient (x, ξ))).congr_deriv ?_
    rw [Finset.sum_range_succ']; simp only [CharP.cast_eq_zero, zero_mul, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coefficient_tauTerm_succ, Nat.add_sub_cancel, mul_comm, mul_smul]; congr 1
    rw [← Complex.coe_smul, smul_smul]; congr 1; push_cast; field_simp
  refine ((hasDerivAt_coefficient_ofTau ha s x ξ).fun_sub hsum).congr_deriv ?_
  simp only [smul_sub, Finset.smul_sum, Finset.sum_sub_distrib, smul_comm (s ^ _)]
  rw [Finset.sum_comm]

section TauRemainderComplete

variable [CompleteSpace W]

private theorem exists_norm_tauRemainderSymbol_le (N : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    ∀ {m : ℝ} {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport),
      ∃ C, 0 ≤ C ∧ ∀ s : ℝ, |s| ≤ M → ∀ x ξ : CoordinateSpace n,
        ‖(tauRemainderSymbol s a ha N).coefficient (x, ξ)‖ ≤
          C * (1 + ‖ξ‖ ^ 2) ^ ((m - N) / 2) := by
  induction N with
  | zero =>
    intro m a ha
    obtain ⟨C, hC0, hC⟩ :=
      ha.exists_norm_integral_fourierChar_smul_fourier_slice_sub_smul_le (2 * π * M)
    refine ⟨C, hC0, fun s hs x ξ ↦ ?_⟩
    have hs' : |-(2 * π * s)| ≤ 2 * π * M := by
      rw [abs_neg, abs_mul, abs_of_pos two_pi_pos]
      exact mul_le_mul_of_nonneg_left hs two_pi_pos.le
    simpa [tauRemainderSymbol, coefficient_ofTau, neg_smul, sub_neg_eq_add] using
      hC (-(2 * π * s)) hs' x ξ
  | succ N ih =>
    intro m a ha
    choose C hC0 hC using fun j ↦ ih ((ha.frequencyDeriv j).spatialDeriv j)
    refine ⟨M * ∑ j, C j, mul_nonneg hM (Finset.sum_nonneg fun j _ ↦ hC0 j), fun s hs x ξ ↦ ?_⟩
    have hw : (1 + ‖ξ‖ ^ 2) ^ ((m - 1 - N) / 2) =
        (1 + ‖ξ‖ ^ 2) ^ ((m - ((N + 1 : ℕ) : ℝ)) / 2) := by congr 1; push_cast; ring
    set K := (∑ j, C j) * (1 + ‖ξ‖ ^ 2) ^ ((m - ((N + 1 : ℕ) : ℝ)) / 2)
    have hK0 : 0 ≤ K := mul_nonneg (Finset.sum_nonneg fun j _ ↦ hC0 j) (by positivity)
    have hmv := (convex_Icc (-M) M).norm_image_sub_le_of_norm_deriv_le (C := K)
      (f := fun t ↦ (tauRemainderSymbol t a ha (N + 1)).coefficient (x, ξ))
      (fun t _ ↦ (hasDerivAt_tauRemainderSymbol ha N t x ξ).differentiableAt)
      (fun t ht ↦ by
        rw [(hasDerivAt_tauRemainderSymbol ha N t x ξ).deriv, norm_smul, norm_neg, Complex.norm_I,
          one_mul]
        refine (norm_sum_le _ _).trans ?_; dsimp only [K]; rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ ↦ by rw [← hw]; exact hC j t (abs_le.2 ht) x ξ)
      ⟨by linarith, hM⟩ (abs_le.1 hs)
    have h0 : (tauRemainderSymbol 0 a ha (N + 1)).coefficient (x, ξ) = 0 := by
      rw [coefficient_tauRemainderSymbol_eq, a.ofTau_zero ha, Finset.sum_range_succ']; simp
    rw [h0, sub_zero, sub_zero, Real.norm_eq_abs] at hmv
    exact (hmv.trans (mul_le_mul_of_nonneg_left hs hK0)).trans_eq (by dsimp only [K]; ring)

private theorem exists_bound_tauRemainderSymbol (τ : ℝ) (N : ℕ) (α β : List (Fin n)) :
    ∀ {m : ℝ} {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport), ∃ C, 0 ≤ C ∧ ∀ x ξ,
      ‖mixedDeriv α β (tauRemainderSymbol τ a ha N).coefficient x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m - N - β.length) / 2) := by
  obtain ⟨D, hD⟩ : ∃ D, α.length + β.length = D := ⟨_, rfl⟩
  induction D generalizing α β with
  | zero =>
    obtain ⟨rfl, rfl⟩ : α = [] ∧ β = [] := by simpa [List.length_eq_zero_iff] using hD
    intro m a ha; obtain ⟨C, hC0, hC⟩ := exists_norm_tauRemainderSymbol_le N |τ| (abs_nonneg τ) ha
    exact ⟨C, hC0, fun x ξ ↦ by simpa using hC τ le_rfl x ξ⟩
  | succ D ih =>
    intro m a ha
    rcases List.eq_nil_or_concat' β with rfl | ⟨β', j, rfl⟩
    · rcases List.eq_nil_or_concat' α with rfl | ⟨α', j, rfl⟩
      · simp at hD
      · obtain ⟨C, hC0, hC⟩ := ih α' [] (by simpa using hD) (ha.spatialDeriv j)
        have hsd : spatialDeriv j (tauRemainderSymbol τ a ha N) =
            tauRemainderSymbol τ (spatialDeriv j a) (ha.spatialDeriv j) N := by
          simp [tauRemainderSymbol]
        exact ⟨C, hC0, fun x ξ ↦ by rw [← mixedDeriv_spatialDeriv, hsd]; exact hC x ξ⟩
    · have hlen : α.length + β'.length = D := by
        simp only [List.length_append, List.length_singleton] at hD; omega
      obtain ⟨C, hC0, hC⟩ := ih α β' hlen (ha.frequencyDeriv j)
      have hfd : frequencyDeriv j (tauRemainderSymbol τ a ha N) =
          tauRemainderSymbol τ (frequencyDeriv j a) (ha.frequencyDeriv j) N := by
        ext1; funext p; simp [tauRemainderSymbol, coefficient_frequencyDeriv_tauTerm]
      refine ⟨C, hC0, fun x ξ ↦ ?_⟩
      have e : (m - 1 - N - β'.length) / 2 = (m - N - (β' ++ [j]).length) / 2 := by
        simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]; ring
      rw [← mixedDeriv_frequencyDeriv, hfd, ← e]; exact hC x ξ

/-- The remainder `R_{τ, N}(a) ∈ S^{m - N}` after `N` terms of the expansion of `a.ofTau τ ha`. -/
def tauRemainder (τ : ℝ) (a : Symbol n V W m) (ha : a.HasCompactSpatialSupport) (N : ℕ) :
    Symbol n V W (m - N) where
  coefficient := (tauRemainderSymbol τ a ha N).coefficient
  contDiff_coefficient := (tauRemainderSymbol τ a ha N).contDiff_coefficient
  exists_bound _ _ α β := by
    obtain ⟨C, hC0, hC⟩ := exists_bound_tauRemainderSymbol τ N α β ha
    exact ⟨C, hC0, fun x _ ξ ↦ hC x ξ⟩

/-- Simp expansion of `(tauRemainder τ a ha N).coefficient`. -/
@[simp, grind =] theorem coefficient_tauRemainder (τ : ℝ) (a : Symbol n V W m)
    (ha : a.HasCompactSpatialSupport) (N : ℕ) :
    (tauRemainder τ a ha N).coefficient =
      (a.ofTau τ ha).coefficient - ∑ k ∈ range N, (tauTerm τ a k).coefficient := by
  simp [tauRemainder, tauRemainderSymbol]

/-- `tauRemainder τ a ha N` belongs to the uniform symbol class `S^{m - N}_unif`. -/
@[simp] theorem isUniform_tauRemainder (τ : ℝ) (a : Symbol n V W m)
    (ha : a.HasCompactSpatialSupport) (N : ℕ) : (tauRemainder τ a ha N).IsUniform :=
  isUniform_iff.2 fun α β ↦ exists_bound_tauRemainderSymbol τ N α β ha

/-- **Exact finite-order asymptotic expansion of `a.ofTau τ ha`.** -/
theorem ofTau_eq_sum_tauTerm_add_tauRemainder (τ : ℝ) (a : Symbol n V W m)
    (ha : a.HasCompactSpatialSupport) (N : ℕ) :
    a.ofTau τ ha =
      ∑ k ∈ range N, inclusion (sub_le_self _ (Nat.cast_nonneg k)) (tauTerm τ a k) +
        inclusion (sub_le_self _ (Nat.cast_nonneg N)) (tauRemainder τ a ha N) := by
  ext1; simp

/-- **Asymptotic sum of `a.ofTau τ ha`.** -/
theorem isAsymptoticSum_ofTau (τ : ℝ) (a : Symbol n V W m) (ha : a.HasCompactSpatialSupport) :
    IsAsymptoticSum (m := fun k : ℕ ↦ m - k) (inclusion (by simp) (a.ofTau τ ha))
      (tauTerm τ a) :=
  isAsymptoticSum_iff.2 fun N ↦ ⟨tauRemainder τ a ha N, by simp⟩

/-- **Second-order Weyl symbol expansion** at `τ = 1 / 2`. -/
theorem ofWeyl_eq_add_sub_add_tauRemainder_two (a : Symbol n V W m)
    (ha : a.HasCompactSpatialSupport) :
    a.ofWeyl ha =
      a - (Complex.I / 2) • ∑ j, inclusion (by linarith) (spatialDeriv j (frequencyDeriv j a)) +
        inclusion (by push_cast; linarith) (tauRemainder (1 / 2) a ha 2) := by
  ext1; funext p
  have hexp := congrFun (congrArg Symbol.coefficient
    (ofTau_eq_sum_tauTerm_add_tauRemainder (1 / 2) a ha 2)) p
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hexp
  simp only [ofWeyl_def, hexp, coefficient_add, coefficient_sub, coefficient_smul, coefficient_sum,
    coefficient_inclusion, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply,
    coefficient_tauTerm_zero, coefficient_tauTerm_succ]
  congr 1; set S : V →L[ℂ] W := ∑ x, (spatialDeriv x (frequencyDeriv x a)).coefficient p
  have hs : (-Complex.I * ((1 / 2 : ℝ) : ℂ) / ((0 : ℕ) + 1)) = -(Complex.I / 2) := by
    push_cast; ring
  change a.coefficient p + (-Complex.I * ((1 / 2 : ℝ) : ℂ) / ((0 : ℕ) + 1)) • S =
    a.coefficient p - (Complex.I / 2) • S
  rw [hs, neg_smul, ← sub_eq_add_neg]

end TauRemainderComplete

end TauAsymptotic

/-! ### Exact `L²` adjoint reflection, Weyl formal self-adjointness, and Kohn–Nirenberg witness -/

section WeylSelfAdjoint

open ContinuousLinearMap (adjointRealCLM adjointRealCLM_apply)

section AdjointReflection

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **Interpolated `L²` adjoint reflection:** `⟨Op_τ(a) u, v⟩ = ⟨u, Op_{1 - τ}(a†) v⟩`. -/
theorem integral_inner_tauQuantizeValue_adjoint (a : Symbol n V W m) (τ : ℝ)
    (ha : a.HasCompactSpatialSupport) (u : 𝓢(CoordinateSpace n, V))
    (v : 𝓢(CoordinateSpace n, W)) :
    ∫ x, ⟪tauQuantizeValue τ a.coefficient u x, v x⟫_ℂ =
      ∫ x, ⟪u x, tauQuantizeValue (1 - τ) (a.map adjointRealCLM).coefficient v x⟫_ℂ := by
  set U : 𝓢(CoordinateSpace n, W) := quantizeUniformCLM (a.ofTau τ ha) (a.isUniform_ofTau τ ha) u
  set a_adj : Symbol n W V m := a.map adjointRealCLM
  have ha_adj : a_adj.HasCompactSpatialSupport := ha.map adjointRealCLM
  set V_op : 𝓢(CoordinateSpace n, V) :=
    quantizeUniformCLM (a_adj.ofTau (1 - τ) ha_adj) (a_adj.isUniform_ofTau (1 - τ) ha_adj) v
  have hU_eq (x : CoordinateSpace n) : U x = tauQuantizeValue τ a.coefficient u x :=
    (quantizeUniformCLM_apply _ _ u x).trans (a.quantizeSchwartzValue_ofTau τ ha u x)
  have hV_eq (x : CoordinateSpace n) : V_op x = tauQuantizeValue (1 - τ) a_adj.coefficient v x :=
    (quantizeUniformCLM_apply _ _ v x).trans (a_adj.quantizeSchwartzValue_ofTau (1 - τ) ha_adj v x)
  simp_rw [← hU_eq, ← hV_eq]
  rw [← SchwartzMap.integral_inner_fourier_fourier U v,
    ← SchwartzMap.integral_inner_fourier_fourier u V_op]
  set I_pair : CoordinateSpace n × CoordinateSpace n → ℂ := fun q ↦
    ⟪tauFreqKernel a τ u q, (𝓕 v : 𝓢(CoordinateSpace n, W)) q.2⟫_ℂ
  have hK_int := integrable_tauFreqKernel ha τ u
  have hI_int : Integrable I_pair (volume.prod volume) :=
    (hK_int.norm.const_mul (SchwartzMap.seminorm ℂ 0 0 (𝓕 v))).mono'
      ((continuous_tauFreqKernel ha τ u).inner
        ((𝓕 v).continuous.comp continuous_snd)).aestronglyMeasurable
      (.of_forall fun ⟨α, β⟩ ↦ (norm_inner_le_norm _ _).trans (by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℂ (𝓕 v) β) (norm_nonneg _)))
  have hpoint (α β : CoordinateSpace n) :
      I_pair (α, β) = ⟪(𝓕 u : 𝓢(CoordinateSpace n, V)) α,
        tauFreqKernel a_adj (1 - τ) v (β, α)⟫_ℂ := by
    dsimp only [I_pair, tauFreqKernel]
    have hchord : (1 - (1 - τ)) • β + (1 - τ) • α = (1 - τ) • α + τ • β := by module
    have hadj : 𝓕 (fun z ↦ a_adj.coefficient
        (z, (2 * π) • ((1 - (1 - τ)) • β + (1 - τ) • α))) (α - β) =
        ContinuousLinearMap.adjoint
          (𝓕 (fun z ↦ a.coefficient (z, (2 * π) • ((1 - τ) • α + τ • β))) (β - α)) := by
      rw [hchord]
      simpa only [a_adj, coefficient_map, adjointRealCLM_apply, neg_sub] using
        Real.fourier_adjoint (fun z ↦ a.coefficient (z, (2 * π) • ((1 - τ) • α + τ • β))) (α - β)
    rw [hadj, ContinuousLinearMap.adjoint_inner_right]
  have hLHS : ∫ β, ⟪(𝓕 U : 𝓢(CoordinateSpace n, W)) β, (𝓕 v : 𝓢(CoordinateSpace n, W)) β⟫_ℂ =
      ∫ β, ∫ α, I_pair (α, β) :=
    integral_congr_ae (hK_int.prod_left_ae.mono fun β hβ ↦ by
      dsimp only; rw [fourier_quantizeUniformCLM_ofTau ha τ u β, ← integral_inner_left hβ])
  have hRHS : ∫ α, ⟪(𝓕 u : 𝓢(CoordinateSpace n, V)) α, (𝓕 V_op : 𝓢(CoordinateSpace n, V)) α⟫_ℂ =
      ∫ α, ∫ β, I_pair (α, β) :=
    integral_congr_ae ((integrable_tauFreqKernel ha_adj (1 - τ) v).prod_left_ae.mono fun α hα ↦ by
      dsimp only; rw [fourier_quantizeUniformCLM_ofTau ha_adj (1 - τ) v α, ← integral_inner hα]
      exact integral_congr_ae (.of_forall fun β ↦ (hpoint α β).symm))
  rw [hLHS, hRHS, (integral_integral_swap hI_int).symm]

/-- **Exact `L²` adjoint of Weyl operators** at `τ = 1 / 2`. -/
theorem integral_inner_weylQuantizeValue_adjoint (a : Symbol n V W m)
    (ha : a.HasCompactSpatialSupport) (u : 𝓢(CoordinateSpace n, V))
    (v : 𝓢(CoordinateSpace n, W)) :
    ∫ x, ⟪weylQuantizeValue a.coefficient u x, v x⟫_ℂ =
      ∫ x, ⟪u x, weylQuantizeValue (a.map adjointRealCLM).coefficient v x⟫_ℂ := by
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  simpa only [weylQuantizeValue_def, hhalf] using
    a.integral_inner_tauQuantizeValue_adjoint (1 / 2) ha u v

end AdjointReflection

section SelfAdjoint

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- **Formal `L²` symmetry of Weyl operators of pointwise self-adjoint symbols.** -/
theorem integral_inner_weylQuantizeValue_selfAdjoint (a : Symbol n V V m)
    (ha : a.HasCompactSpatialSupport)
    (hsa : ∀ z, ContinuousLinearMap.adjoint (a.coefficient z) = a.coefficient z)
    (u v : 𝓢(CoordinateSpace n, V)) :
    ∫ x, ⟪weylQuantizeValue a.coefficient u x, v x⟫_ℂ =
      ∫ x, ⟪u x, weylQuantizeValue a.coefficient v x⟫_ℂ := by
  have hmap : (a.map adjointRealCLM).coefficient = a.coefficient :=
    funext fun z ↦ by rw [coefficient_map, adjointRealCLM_apply, hsa z]
  rw [a.integral_inner_weylQuantizeValue_adjoint ha u v, hmap]

/-- **Real-valuedness of the Weyl quadratic form** for pointwise self-adjoint symbols. -/
theorem im_integral_inner_weylQuantizeValue_selfAdjoint (a : Symbol n V V m)
    (ha : a.HasCompactSpatialSupport)
    (hsa : ∀ z, ContinuousLinearMap.adjoint (a.coefficient z) = a.coefficient z)
    (u : 𝓢(CoordinateSpace n, V)) :
    (∫ x, ⟪weylQuantizeValue a.coefficient u x, u x⟫_ℂ).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  rw [← integral_conj]
  exact (integral_congr_ae (.of_forall fun x ↦
    inner_conj_symm (u x) (weylQuantizeValue a.coefficient u x))).trans
      (a.integral_inner_weylQuantizeValue_selfAdjoint ha hsa u u).symm

end SelfAdjoint

/-- **Kohn–Nirenberg asymmetry witness** on `CoordinateSpace 1` with fibre `ℂ`. -/
theorem exists_im_integral_inner_quantizeSchwartzValue_ne_zero_and_weyl_eq_zero :
    ∃ (a : Symbol 1 ℂ ℂ 1) (u : 𝓢(CoordinateSpace 1, ℂ)),
      a.HasCompactSpatialSupport ∧
      (∀ z, ContinuousLinearMap.adjoint (a.coefficient z) = a.coefficient z) ∧
      (∫ x, ⟪quantizeSchwartzValue a.coefficient u x, u x⟫_ℂ).im ≠ 0 ∧
      (∫ x, ⟪weylQuantizeValue a.coefficient u x, u x⟫_ℂ).im = 0 := by
  let f : ContDiffBump (0 : CoordinateSpace 1) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let F : 𝓢(CoordinateSpace 1, ℝ) := f.hasCompactSupport.toSchwartzMap f.contDiff
  have hF_coe : ⇑F = f := funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  let e₀ : CoordinateSpace 1 := EuclideanSpace.single 0 1
  let ψ : CoordinateSpace 1 → ℝ := fun x ↦ F x * (∂_{e₀} F) x
  have hψ_smooth : ContDiff ℝ ∞ ψ := (F.smooth ⊤).mul ((∂_{e₀} F).smooth ⊤)
  have hψ_supp : HasCompactSupport ψ :=
    (show HasCompactSupport (⇑F) from hF_coe.symm ▸ f.hasCompactSupport).mul_right
  let g : CoordinateSpace 1 → ℂ →L[ℂ] ℂ := fun x ↦ (ψ x : ℂ) • ContinuousLinearMap.id ℂ ℂ
  have hg_smooth : ContDiff ℝ ∞ g := (Complex.ofRealCLM.contDiff.comp hψ_smooth).smul contDiff_const
  have hg_supp : HasCompactSupport g := HasCompactSupport.intro hψ_supp fun x hx ↦ by
    dsimp only [g]; rw [image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero]
    exact zero_smul ℂ (ContinuousLinearMap.id ℂ ℂ)
  let s₀ : Symbol 1 ℂ ℂ 0 := ofSpatial g hg_smooth
  let a : Symbol 1 ℂ ℂ 1 := inclusion (by simp) (s₀.comp (ofInner e₀))
  have ha_supp : a.HasCompactSpatialSupport := by
    obtain ⟨K, hK, hKs⟩ := hasCompactSpatialSupport_iff.mp
      ((hasCompactSpatialSupport_ofSpatial_iff hg_smooth).mpr hg_supp)
    exact hasCompactSpatialSupport_iff.mpr ⟨K, hK, fun x hx ξ ↦ by
      simp only [a, s₀, coefficient_inclusion, coefficient_comp, hKs x hx ξ,
        ContinuousLinearMap.zero_comp]⟩
  have ha_sa : ∀ z, ContinuousLinearMap.adjoint (a.coefficient z) = a.coefficient z :=
    fun ⟨x, ξ⟩ ↦ by
      simp only [a, s₀, g, coefficient_inclusion, coefficient_comp, coefficient_ofSpatial,
        coefficient_ofInner, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, smul_smul,
        LinearIsometryEquiv.map_smulₛₗ, ContinuousLinearMap.adjoint_id, map_mul,
        Complex.conj_ofReal]
  let u : 𝓢(CoordinateSpace 1, ℂ) := F.postcompCLM Complex.ofRealCLM
  refine ⟨a, u, ha_supp, ha_sa, ?_,
    a.im_integral_inner_weylQuantizeValue_selfAdjoint ha_supp ha_sa u⟩
  have hq (x : CoordinateSpace 1) :
      quantizeSchwartzValue a.coefficient u x = (ψ x : ℂ) * (-Complex.I) * ((∂_{e₀} F) x : ℂ) := by
    have hcoeff : a.coefficient =
        fun p ↦ (ψ p.1 : ℂ) • ((⟪p.2, e₀⟫ : ℂ) • ContinuousLinearMap.id ℂ ℂ) := funext fun ⟨_, ξ⟩ ↦
      by simp only [a, s₀, g, coefficient_inclusion, coefficient_comp, coefficient_ofSpatial,
        coefficient_ofInner, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, smul_smul,
        mul_comm (⟪ξ, e₀⟫ : ℂ)]
    have hstep1 : quantizeSchwartzValue a.coefficient u x = (ψ x : ℂ) • quantizeSchwartzValue
        (fun p ↦ (⟪p.2, e₀⟫ : ℂ) • ContinuousLinearMap.id ℂ ℂ) u x := by
      rw [hcoeff, quantizeSchwartzValue_def, quantizeSchwartzValue_def, ← integral_smul]
      exact integral_congr_ae (.of_forall fun ζ ↦ by
        simp only [smul_apply, smul_comm (𝐞 _) (ψ x : ℂ)])
    rw [hstep1, quantizeSchwartzValue_inner_eq_lineDerivOp,
      lineDerivOp_postcompCLM e₀ Complex.ofRealCLM F, SchwartzMap.postcompCLM_apply,
      Complex.ofRealCLM_apply, smul_smul, smul_eq_mul]
  have hinner (x : CoordinateSpace 1) :
      ⟪quantizeSchwartzValue a.coefficient u x, u x⟫_ℂ = Complex.I * (((ψ x) ^ 2 : ℝ) : ℂ) := by
    rw [hq x, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, RCLike.inner_apply]
    simp only [ψ, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
  simp_rw [hinner]
  have hreal_int : ∫ x : CoordinateSpace 1, (((ψ x) ^ 2 : ℝ) : ℂ) =
      ((∫ x : CoordinateSpace 1, (ψ x) ^ 2 : ℝ) : ℂ) := integral_ofReal
  rw [integral_const_mul, hreal_int]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, zero_add]
  have hψ2_supp : HasCompactSupport fun x : CoordinateSpace 1 ↦ (ψ x) ^ 2 :=
    HasCompactSupport.intro hψ_supp fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport hx]; norm_num
  have hint_real : Integrable fun x : CoordinateSpace 1 ↦ (ψ x) ^ 2 :=
    (hψ_smooth.continuous.pow 2).integrable_of_hasCompactSupport hψ2_supp
  intro hzero
  have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (ψ x)) hint_real).mp hzero
  have hpt : ∀ x, ψ x = 0 := fun x ↦ sq_eq_zero_iff.mp
    (congrFun ((Continuous.ae_eq_iff_eq volume (hψ_smooth.continuous.pow 2) continuous_const).mp
      hae) x)
  have hderiv_zero : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ F (s • e₀) * F (s • e₀)) 0 t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ F (s • e₀)) ((∂_{e₀} F) (t • e₀)) t := by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      exact F.differentiableAt.hasFDerivAt.comp_hasDerivAt t
        (by simpa using (hasDerivAt_id t).smul_const e₀)
    refine (h1.mul h1).congr_deriv ?_; have hp := hpt (t • e₀); dsimp only [ψ] at hp; linarith
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hderiv_zero t).differentiableAt)
    (fun t ↦ (hderiv_zero t).deriv) 0 2
  have hF0 : F ((0 : ℝ) • e₀) = 1 := by
    rw [zero_smul, hF_coe]; exact f.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  have hF2 : F ((2 : ℝ) • e₀) = 0 := by
    rw [hF_coe]; refine f.zero_of_le_dist ?_
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg zero_le_two, PiLp.norm_single,
      norm_one, mul_one]
  rw [hF0, hF2] at hconst; norm_num at hconst

end WeylSelfAdjoint

end Symbol

end TauCeti
