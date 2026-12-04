module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_2P1.RhoFactor
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Real Archimedean Local Zeta Integrals, Functional Equation, and Residues

This module formalizes Tate's local zeta integrals at the real archimedean place $\mathbb{R}$ for
the even and odd quasi-characters $\lvert x \rvert^s$ and $\mathrm{sgn}(x)\,\lvert x \rvert^s$
acting on the Schwartz space $\mathcal{S}(\mathbb{R}, \mathbb{C})$, establishes their holomorphy
on $\mathrm{Re}(s) > 0$, proves Tate's local functional equation on $0 < \mathrm{Re}(s) < 1$ via
the bilinear Fubini method against the even and odd Gaussians, proves the moment–derivative
identities at positive integers, and computes the exact simple-pole residues at all nonpositive
integers as continuous linear operators on $\mathcal{S}(\mathbb{R}, \mathbb{C})$.

## Main declarations

* `TauCeti.IdelicZeta.realLocalZetaEven`, `TauCeti.IdelicZeta.realLocalZetaOdd`: real local
  zeta integrals for even and odd quasi-characters on $\mathcal{S}(\mathbb{R}, \mathbb{C})$.
* `TauCeti.IdelicZeta.realDiracDerivCLM`: the continuous linear functional
  $f \mapsto (2\pi i)^{-k} f^{(k)}(0)$ on $\mathcal{S}(\mathbb{R}, \mathbb{C})$.
* `TauCeti.IdelicZeta.realLocalZetaEvenMeromorphic`,
  `TauCeti.IdelicZeta.realLocalZetaOddMeromorphic`: meromorphic extensions to
  $\mathrm{Re}(s) < 1$ via the functional equation.
* `TauCeti.IdelicZeta.realLocalZetaEven_eq_mellin`,
  `TauCeti.IdelicZeta.realLocalZetaOdd_eq_mellin`,
  `TauCeti.IdelicZeta.integrable_realLocalZetaEven`,
  `TauCeti.IdelicZeta.integrable_realLocalZetaOdd`,
  `TauCeti.IdelicZeta.differentiableOn_realLocalZetaEven`,
  `TauCeti.IdelicZeta.differentiableOn_realLocalZetaOdd`,
  `TauCeti.IdelicZeta.analyticAt_realLocalZetaEven_one_sub`,
  `TauCeti.IdelicZeta.analyticAt_realLocalZetaOdd_one_sub`: Mellin representation, integrability,
  and holomorphy on $\mathrm{Re}(s) > 0$.
* `TauCeti.IdelicZeta.integral_pow_mul_fourier_real`,
  `TauCeti.IdelicZeta.integral_pow_mul_fourierInv_real`,
  `TauCeti.IdelicZeta.realLocalZetaEven_fourier_one_add_even`,
  `TauCeti.IdelicZeta.realLocalZetaEven_fourierInv_one_add_even`,
  `TauCeti.IdelicZeta.realLocalZetaOdd_fourier_two_add_even`,
  `TauCeti.IdelicZeta.realLocalZetaOdd_fourierInv_two_add_even`: moment–derivative identities.
* `TauCeti.IdelicZeta.realLocalZetaEven_eq_rhoRealEven_mul_fourier`,
  `TauCeti.IdelicZeta.realLocalZetaOdd_eq_rhoRealOddFourier_mul_fourier`,
  `TauCeti.IdelicZeta.realLocalZetaOdd_eq_rhoRealOdd_mul_fourierInv`: real local functional
  equations on $0 < \mathrm{Re}(s) < 1$.
* `TauCeti.IdelicZeta.meromorphicAt_realLocalZetaEvenMeromorphic`,
  `TauCeti.IdelicZeta.meromorphicAt_realLocalZetaOddMeromorphic`,
  `TauCeti.IdelicZeta.residue_realLocalZetaEvenMeromorphic_eq_mul`,
  `TauCeti.IdelicZeta.residue_realLocalZetaEvenMeromorphic`,
  `TauCeti.IdelicZeta.residue_realLocalZetaOddMeromorphic_eq_mul`,
  `TauCeti.IdelicZeta.residue_realLocalZetaOddMeromorphic`,
  `TauCeti.IdelicZeta.realLocalZetaEvenResCLM`,
  `TauCeti.IdelicZeta.realLocalZetaOddResCLM`: residue factorizations, explicit evaluations at
  all nonpositive integers, and continuous linear operator representations.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped FourierTransform Real SchwartzMap

namespace TauCeti.IdelicZeta

open PaperLib.IdelicZeta

/-! ### Core Definitions -/

/-- The real archimedean local zeta integral for the even quasi-character `|·|^s`:
`Z_+(f, s) = ∫ x : ℝ, f x * |x| ^ (s - 1)`. -/
def realLocalZetaEven (f : 𝓢(ℝ, ℂ)) (s : ℂ) : ℂ :=
  ∫ x : ℝ, f x * ((|x| : ℝ) : ℂ) ^ (s - 1)

/-- Defining formula for `realLocalZetaEven`. -/
theorem realLocalZetaEven_def (f : 𝓢(ℝ, ℂ)) (s : ℂ) :
    realLocalZetaEven f s = ∫ x : ℝ, f x * ((|x| : ℝ) : ℂ) ^ (s - 1) := rfl

/-- The real archimedean local zeta integral for the odd quasi-character `sgn · |·|^s`:
`Z_-(f, s) = ∫ x : ℝ, f x * (sgn x * |x| ^ (s - 1))`. -/
def realLocalZetaOdd (f : 𝓢(ℝ, ℂ)) (s : ℂ) : ℂ :=
  ∫ x : ℝ, f x * ((Real.sign x : ℂ) * ((|x| : ℝ) : ℂ) ^ (s - 1))

/-- Defining formula for `realLocalZetaOdd`. -/
theorem realLocalZetaOdd_def (f : 𝓢(ℝ, ℂ)) (s : ℂ) :
    realLocalZetaOdd f s =
      ∫ x : ℝ, f x * ((Real.sign x : ℂ) * ((|x| : ℝ) : ℂ) ^ (s - 1)) := rfl

/-- The continuous linear functional `f ↦ (2πi)⁻¹ ^ k * f^(k)(0)` on `𝓢(ℝ, ℂ)`. -/
def realDiracDerivCLM (k : ℕ) : 𝓢(ℝ, ℂ) →L[ℂ] ℂ :=
  SchwartzMap.mkCLMtoNormedSpace (𝕜 := ℂ) (σ := RingHom.id ℂ)
    (fun f : 𝓢(ℝ, ℂ) ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ ^ k * iteratedDeriv k f 0)
    (fun f g ↦ by
      have hf : ContDiffAt ℝ k (f : ℝ → ℂ) 0 := (f.smooth ⊤).contDiffAt.of_le (by simp)
      have hg : ContDiffAt ℝ k (g : ℝ → ℂ) 0 := (g.smooth ⊤).contDiffAt.of_le (by simp)
      change (2 * Real.pi * Complex.I : ℂ)⁻¹ ^ k * iteratedDeriv k (fun x ↦ f x + g x) 0 = _
      rw [iteratedDeriv_fun_add hf hg, mul_add])
    (fun a f ↦ by
      change (2 * Real.pi * Complex.I : ℂ)⁻¹ ^ k * iteratedDeriv k (a • (f : ℝ → ℂ)) 0 = _
      rw [iteratedDeriv_const_smul_field a, RingHom.id_apply, smul_eq_mul, smul_eq_mul]
      ring)
    ⟨{(0, k)}, ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ ^ k‖, norm_nonneg _, fun f ↦ by
      rw [norm_mul, Finset.sup_singleton]
      gcongr
      simpa only [schwartzSeminormFamily, Seminorm.comp_apply, pow_zero, one_mul,
        norm_iteratedFDeriv_eq_norm_iteratedDeriv] using f.le_seminorm' ℂ 0 k 0⟩

/-- Pointwise evaluation formula for `realDiracDerivCLM`. -/
@[simp]
theorem realDiracDerivCLM_apply (k : ℕ) (f : 𝓢(ℝ, ℂ)) :
    realDiracDerivCLM k f = (2 * Real.pi * Complex.I : ℂ)⁻¹ ^ k * iteratedDeriv k f 0 := rfl

/-- Meromorphic continuation of `realLocalZetaEven f` to `{s | s.re < 1}` via the real local
functional equation: `ρ_ℝ(|·|^s) * Z_+(𝓕 f, 1 - s)`. -/
def realLocalZetaEvenMeromorphic (f : 𝓢(ℝ, ℂ)) (s : ℂ) : ℂ :=
  rhoRealEven s * realLocalZetaEven (𝓕 f) (1 - s)

/-- Defining formula for `realLocalZetaEvenMeromorphic`. -/
theorem realLocalZetaEvenMeromorphic_def (f : 𝓢(ℝ, ℂ)) (s : ℂ) :
    realLocalZetaEvenMeromorphic f s = rhoRealEven s * realLocalZetaEven (𝓕 f) (1 - s) := rfl

/-- Meromorphic continuation of `realLocalZetaOdd f` to `{s | s.re < 1}` via the real local
functional equation: `ρ_ℝ^𝓕(sgn|·|^s) * Z_-(𝓕 f, 1 - s)`. -/
def realLocalZetaOddMeromorphic (f : 𝓢(ℝ, ℂ)) (s : ℂ) : ℂ :=
  rhoRealOddFourier s * realLocalZetaOdd (𝓕 f) (1 - s)

/-- Defining formula for `realLocalZetaOddMeromorphic`. -/
theorem realLocalZetaOddMeromorphic_def (f : 𝓢(ℝ, ℂ)) (s : ℂ) :
    realLocalZetaOddMeromorphic f s =
      rhoRealOddFourier s * realLocalZetaOdd (𝓕 f) (1 - s) := rfl

/-- Equivalence of `realLocalZetaEven` under `𝓕⁻` and `𝓕`. -/
theorem realLocalZetaEven_fourierInv (f : 𝓢(ℝ, ℂ)) (s : ℂ) :
    realLocalZetaEven (𝓕⁻ f) s = realLocalZetaEven (𝓕 f) s := by
  unfold realLocalZetaEven
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [SchwartzMap.fourierInv_apply_eq_fourier_neg, neg_neg, abs_neg]

/-- `realLocalZetaOdd` reverses sign under `𝓕⁻` vs `𝓕`. -/
theorem realLocalZetaOdd_fourierInv (f : 𝓢(ℝ, ℂ)) (s : ℂ) :
    realLocalZetaOdd (𝓕⁻ f) s = -realLocalZetaOdd (𝓕 f) s := by
  unfold realLocalZetaOdd
  rw [← integral_neg, ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [SchwartzMap.fourierInv_apply_eq_fourier_neg, neg_neg, Real.sign_neg, ofReal_neg, abs_neg]
  ring

/-- Expression of `realLocalZetaOddMeromorphic` using Tate's `𝓕⁻` convention. -/
theorem realLocalZetaOddMeromorphic_eq_fourierInv (f : 𝓢(ℝ, ℂ)) (s : ℂ) :
    realLocalZetaOddMeromorphic f s = rhoRealOdd s * realLocalZetaOdd (𝓕⁻ f) (1 - s) := by
  rw [realLocalZetaOddMeromorphic, realLocalZetaOdd_fourierInv, rhoRealOddFourier_eq_neg_rhoRealOdd]
  ring

/-! ### Mellin Representation, Integrability, and Holomorphy on `Re(s) > 0` -/

/-- A Schwartz function on `ℝ` is `O(t ^ (-a))` as `t → +∞` for every real `a`. -/
private lemma schwartz_isBigO_atTop_rpow (f : 𝓢(ℝ, ℂ)) (a : ℝ) :
    (fun t : ℝ ↦ f t) =O[atTop] (fun t : ℝ ↦ t ^ (-a)) := by
  set k : ℕ := ⌈max a 0⌉₊
  obtain ⟨C, hC, hdecay⟩ := f.decay k 0
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have h1 : t ^ k * ‖f t‖ ≤ C := by
    simpa [Real.norm_eq_abs, abs_of_pos ht0] using hdecay t
  have hka : a ≤ (k : ℝ) := (le_max_left a 0).trans (Nat.le_ceil _)
  have hpow : t ^ a ≤ t ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht hka
  have hnorm : ‖t ^ (-a)‖ = t ^ (-a) := Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)
  rw [hnorm, Real.rpow_neg ht0.le]
  calc
    ‖f t‖ = t ^ (-k : ℝ) * (t ^ k * ‖f t‖) := by
      rw [← mul_assoc, Real.rpow_neg ht0.le, Real.rpow_natCast,
        inv_mul_cancel₀ (pow_ne_zero k ht0.ne'), one_mul]
    _ ≤ t ^ (-k : ℝ) * C := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht0.le _)
    _ = C * (t ^ k)⁻¹ := by rw [Real.rpow_neg ht0.le, Real.rpow_natCast, mul_comm]
    _ ≤ C * (t ^ a)⁻¹ := by gcongr

/-- Reflected Schwartz function is `O(t ^ (-a))` as `t → +∞` for every real `a`. -/
private lemma schwartz_neg_isBigO_atTop_rpow (f : 𝓢(ℝ, ℂ)) (a : ℝ) :
    (fun t : ℝ ↦ f (-t)) =O[atTop] (fun t : ℝ ↦ t ^ (-a)) := by
  let g : 𝓢(ℝ, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := ℝ)) f
  exact schwartz_isBigO_atTop_rpow g a

/-- Any continuous function on `ℝ` is `O(t ^ 0)` as `t → 0⁺`. -/
private lemma continuous_isBigO_nhdsGT_zero_rpow_zero {g : ℝ → ℂ} (hg : Continuous g) :
    g =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ (-(0 : ℝ))) := by
  have hbdd : g =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound (‖g 0‖ + 1) ?_
    have hball : Metric.ball (g 0) 1 ∈ 𝓝 (g 0) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)
    filter_upwards [hg.continuousAt.preimage_mem_nhds hball] with t ht
    simp only [mem_preimage, Metric.mem_ball, dist_eq_norm] at ht
    simp only [norm_one, mul_one]
    have htri := norm_add_le (g t - g 0) (g 0)
    rw [sub_add_cancel] at htri
    linarith
  refine (hbdd.mono nhdsWithin_le_nhds).congr' EventuallyEq.rfl ?_
  filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
  simp [Real.rpow_zero]

/-- On `Re(s) > 0`, `t ↦ (t : ℂ) ^ (s - 1) * f t` is integrable on `Ioi 0`. -/
private lemma mellinConvergent_schwartz (f : 𝓢(ℝ, ℂ)) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun t : ℝ ↦ f t) s :=
  mellinConvergent_of_isBigO_rpow
    (f.continuous.continuousOn.locallyIntegrableOn measurableSet_Ioi)
    (schwartz_isBigO_atTop_rpow f (s.re + 1)) (lt_add_one s.re)
    (continuous_isBigO_nhdsGT_zero_rpow_zero f.continuous) hs

/-- On `Re(s) > 0`, `t ↦ (t : ℂ) ^ (s - 1) * f (-t)` is integrable on `Ioi 0`. -/
private lemma mellinConvergent_schwartz_neg (f : 𝓢(ℝ, ℂ)) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun t : ℝ ↦ f (-t)) s :=
  mellinConvergent_of_isBigO_rpow
    ((f.continuous.comp continuous_neg).continuousOn.locallyIntegrableOn measurableSet_Ioi)
    (schwartz_neg_isBigO_atTop_rpow f (s.re + 1)) (lt_add_one s.re)
    (continuous_isBigO_nhdsGT_zero_rpow_zero (f.continuous.comp continuous_neg)) hs

/-- Almost every real number is nonzero. -/
private lemma ae_ne_zero_real : ∀ᵐ x : ℝ, x ≠ 0 := by
  rw [ae_iff, show {a : ℝ | ¬a ≠ 0} = {0} by ext a; simp]
  exact Real.volume_singleton

/-- `Real.sign` is measurable. -/
private lemma measurable_real_sign : Measurable Real.sign :=
  Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

/-- Measurability of `x ↦ (|x| : ℂ) ^ w` on `ℝ` (as an `AEStronglyMeasurable` function). -/
private lemma aestronglyMeasurable_abs_cpow (w : ℂ) :
    AEStronglyMeasurable (fun x : ℝ ↦ ((|x| : ℝ) : ℂ) ^ w) volume := by
  have hcont : ContinuousOn (fun x : ℝ ↦ ((|x| : ℝ) : ℂ) ^ w) ({0}ᶜ : Set ℝ) :=
    continuousOn_of_forall_continuousAt fun x (hx : x ≠ 0) ↦
      ContinuousAt.cpow (continuous_ofReal.comp continuous_abs).continuousAt continuousAt_const
        (Or.inl (by simp [abs_pos.mpr hx]))
  have hae := hcont.aestronglyMeasurable (μ := volume) (measurableSet_singleton 0).compl
  rwa [Measure.restrict_eq_self_of_ae_mem ae_ne_zero_real] at hae

/-- Helper relating `IntegrableOn` on `Ioi 0` and `Iio 0` to global `Integrable` on `ℝ`. -/
private lemma integrable_of_integrableOn_Ioi_Iio {g : ℝ → ℂ}
    (hpos : IntegrableOn g (Ioi 0)) (hneg : IntegrableOn g (Iio 0)) :
    Integrable g := by
  rw [← integrableOn_univ]
  refine (hpos.union hneg).congr_set_ae (ae_eq_set.mpr ⟨?_, by simp⟩)
  rw [← compl_eq_univ_sdiff, show (Ioi (0 : ℝ) ∪ Iio 0)ᶜ = {0} by
    ext x
    simp only [mem_compl_iff, mem_union, mem_Ioi, mem_Iio, mem_singleton_iff, not_or, not_lt]
    exact ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩, Real.volume_singleton]

/-- Change of variables `x ↦ -x` between `Ioi 0` and `Iio 0` for `IntegrableOn`. -/
private lemma integrableOn_Iio_of_comp_neg_Ioi {g : ℝ → ℂ}
    (h : IntegrableOn (fun t : ℝ ↦ g (-t)) (Ioi 0)) : IntegrableOn g (Iio 0) := by
  have hiff := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Iio 0) (f := g)
  rw [show (fun t : ℝ ↦ -t) ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) by ext t; simp] at hiff
  exact hiff.mp h

/-- Change of variables `x ↦ -x` between `Iio 0` and `Ioi 0` for `setIntegral`. -/
private lemma setIntegral_Iio_zero (g : ℝ → ℂ) :
    ∫ x in Iio (0 : ℝ), g x = ∫ t in Ioi (0 : ℝ), g (-t) := by
  have heq := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding g (Iio 0)
  rw [show (fun t : ℝ ↦ -t) ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) by ext t; simp] at heq
  exact heq.symm

/-- Integrability of the even real local zeta integrand on `Re(s) > 0`. -/
theorem integrable_realLocalZetaEven {f : 𝓢(ℝ, ℂ)} {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun x : ℝ ↦ f x * ((|x| : ℝ) : ℂ) ^ (s - 1)) := by
  refine integrable_of_integrableOn_Ioi_Iio ?_ (integrableOn_Iio_of_comp_neg_Ioi ?_)
  · exact (mellinConvergent_schwartz f hs).congr_fun
      (fun t (ht : 0 < t) ↦ by simp only [smul_eq_mul, abs_of_pos ht, mul_comm]) measurableSet_Ioi
  · exact (mellinConvergent_schwartz_neg f hs).congr_fun
      (fun t (ht : 0 < t) ↦ by simp only [smul_eq_mul, abs_neg, abs_of_pos ht, mul_comm])
      measurableSet_Ioi

/-- Integrability of the odd real local zeta integrand on `Re(s) > 0`. -/
theorem integrable_realLocalZetaOdd {f : 𝓢(ℝ, ℂ)} {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun x : ℝ ↦ f x * ((Real.sign x : ℂ) * ((|x| : ℝ) : ℂ) ^ (s - 1))) := by
  refine (integrable_realLocalZetaEven (f := f) hs).norm.mono' ?_ (Eventually.of_forall fun x ↦ ?_)
  · exact f.continuous.aestronglyMeasurable.mul
      ((continuous_ofReal.measurable.comp measurable_real_sign).aestronglyMeasurable.mul
        (aestronglyMeasurable_abs_cpow (s - 1)))
  · rw [norm_mul, norm_mul, norm_mul, norm_real, Real.norm_eq_abs]
    have hsgn : |Real.sign x| ≤ 1 := by
      rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num
    calc
      ‖f x‖ * (|Real.sign x| * ‖((|x| : ℝ) : ℂ) ^ (s - 1)‖)
        ≤ ‖f x‖ * (1 * ‖((|x| : ℝ) : ℂ) ^ (s - 1)‖) := by gcongr
      _ = ‖f x‖ * ‖((|x| : ℝ) : ℂ) ^ (s - 1)‖ := by rw [one_mul]

/-- Splitting an integral over `ℝ` into integrals over `Ioi 0` and `Iio 0`. -/
private lemma integral_eq_setIntegral_Ioi_add_Iio {g : ℝ → ℂ} (hg : Integrable g) :
    ∫ x : ℝ, g x = (∫ x in Ioi (0 : ℝ), g x) + ∫ x in Iio (0 : ℝ), g x := by
  have hsplit := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hg
  rw [← hsplit, show (Ioi (0 : ℝ))ᶜ = Iic 0 from compl_Ioi, integral_Iic_eq_integral_Iio]

/-- `realLocalZetaEven` as a Mellin transform of `t ↦ f t + f (-t)`. -/
theorem realLocalZetaEven_eq_mellin (f : 𝓢(ℝ, ℂ)) {s : ℂ} (hs : 0 < s.re) :
    realLocalZetaEven f s = mellin (fun t : ℝ ↦ f t + f (-t)) s := by
  rw [realLocalZetaEven, integral_eq_setIntegral_Ioi_add_Iio (integrable_realLocalZetaEven hs)]
  have hpos : ∫ x in Ioi (0 : ℝ), f x * ((|x| : ℝ) : ℂ) ^ (s - 1) =
      mellin (fun t : ℝ ↦ f t) s := by
    rw [mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    simp only [smul_eq_mul, abs_of_pos ht, mul_comm]
  have hneg : ∫ x in Iio (0 : ℝ), f x * ((|x| : ℝ) : ℂ) ^ (s - 1) =
      mellin (fun t : ℝ ↦ f (-t)) s := by
    rw [setIntegral_Iio_zero, mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    simp only [smul_eq_mul, abs_neg, abs_of_pos ht, mul_comm]
  rw [hpos, hneg, ← (hasMellin_add (mellinConvergent_schwartz f hs)
    (mellinConvergent_schwartz_neg f hs)).2]

/-- `realLocalZetaOdd` as a Mellin transform of `t ↦ f t - f (-t)`. -/
theorem realLocalZetaOdd_eq_mellin (f : 𝓢(ℝ, ℂ)) {s : ℂ} (hs : 0 < s.re) :
    realLocalZetaOdd f s = mellin (fun t : ℝ ↦ f t - f (-t)) s := by
  rw [realLocalZetaOdd, integral_eq_setIntegral_Ioi_add_Iio (integrable_realLocalZetaOdd hs)]
  have hpos : ∫ x in Ioi (0 : ℝ), f x * ((Real.sign x : ℂ) * ((|x| : ℝ) : ℂ) ^ (s - 1)) =
      mellin (fun t : ℝ ↦ f t) s := by
    rw [mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    simp only [smul_eq_mul, Real.sign_of_pos ht, ofReal_one, one_mul, abs_of_pos ht, mul_comm]
  have hneg : ∫ x in Iio (0 : ℝ), f x * ((Real.sign x : ℂ) * ((|x| : ℝ) : ℂ) ^ (s - 1)) =
      -mellin (fun t : ℝ ↦ f (-t)) s := by
    rw [setIntegral_Iio_zero, mellin, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    simp only [smul_eq_mul, Real.sign_of_neg (neg_lt_zero.mpr ht), ofReal_neg, ofReal_one,
      abs_neg, abs_of_pos ht]
    ring
  rw [hpos, hneg, ← sub_eq_add_neg, ← (hasMellin_sub (mellinConvergent_schwartz f hs)
    (mellinConvergent_schwartz_neg f hs)).2]

/-- `realLocalZetaEven f` is holomorphic on `{s | 0 < s.re}`. -/
theorem differentiableOn_realLocalZetaEven (f : 𝓢(ℝ, ℂ)) :
    DifferentiableOn ℂ (realLocalZetaEven f) {s : ℂ | 0 < s.re} := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  intro s hs
  refine DifferentiableAt.differentiableWithinAt ?_
  have heq : realLocalZetaEven f =ᶠ[𝓝 s] mellin (fun t : ℝ ↦ f t + f (-t)) := by
    filter_upwards [hopen.mem_nhds hs] with z hz
    exact realLocalZetaEven_eq_mellin f hz
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  exact mellin_differentiableAt_of_isBigO_rpow
    ((f.continuous.add (f.continuous.comp continuous_neg)).continuousOn.locallyIntegrableOn
      measurableSet_Ioi)
    ((schwartz_isBigO_atTop_rpow f (s.re + 1)).add (schwartz_neg_isBigO_atTop_rpow f (s.re + 1)))
    (lt_add_one s.re)
    (continuous_isBigO_nhdsGT_zero_rpow_zero (f.continuous.add (f.continuous.comp continuous_neg)))
    hs

/-- `realLocalZetaOdd f` is holomorphic on `{s | 0 < s.re}`. -/
theorem differentiableOn_realLocalZetaOdd (f : 𝓢(ℝ, ℂ)) :
    DifferentiableOn ℂ (realLocalZetaOdd f) {s : ℂ | 0 < s.re} := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  intro s hs
  refine DifferentiableAt.differentiableWithinAt ?_
  have heq : realLocalZetaOdd f =ᶠ[𝓝 s] mellin (fun t : ℝ ↦ f t - f (-t)) := by
    filter_upwards [hopen.mem_nhds hs] with z hz
    exact realLocalZetaOdd_eq_mellin f hz
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  exact mellin_differentiableAt_of_isBigO_rpow
    ((f.continuous.sub (f.continuous.comp continuous_neg)).continuousOn.locallyIntegrableOn
      measurableSet_Ioi)
    ((schwartz_isBigO_atTop_rpow f (s.re + 1)).sub (schwartz_neg_isBigO_atTop_rpow f (s.re + 1)))
    (lt_add_one s.re)
    (continuous_isBigO_nhdsGT_zero_rpow_zero (f.continuous.sub (f.continuous.comp continuous_neg)))
    hs

/-- `s ↦ realLocalZetaEven f (1 - s)` is analytic at every `s` with `s.re < 1`. -/
theorem analyticAt_realLocalZetaEven_one_sub (f : 𝓢(ℝ, ℂ)) {s : ℂ} (hs : s.re < 1) :
    AnalyticAt ℂ (fun z : ℂ ↦ realLocalZetaEven f (1 - z)) s := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h1s : 0 < (1 - s).re := by simp [hs]
  have hana : AnalyticAt ℂ (realLocalZetaEven f) (1 - s) :=
    (differentiableOn_realLocalZetaEven f).analyticAt (hopen.mem_nhds h1s)
  exact hana.comp (analyticAt_const.sub analyticAt_id)

/-- `s ↦ realLocalZetaOdd f (1 - s)` is analytic at every `s` with `s.re < 1`. -/
theorem analyticAt_realLocalZetaOdd_one_sub (f : 𝓢(ℝ, ℂ)) {s : ℂ} (hs : s.re < 1) :
    AnalyticAt ℂ (fun z : ℂ ↦ realLocalZetaOdd f (1 - z)) s := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h1s : 0 < (1 - s).re := by simp [hs]
  have hana : AnalyticAt ℂ (realLocalZetaOdd f) (1 - s) :=
    (differentiableOn_realLocalZetaOdd f).analyticAt (hopen.mem_nhds h1s)
  exact hana.comp (analyticAt_const.sub analyticAt_id)

/-! ### Moment–Derivative Identities -/

/-- The `k`-th polynomial moment of `𝓕 f` equals `(2πi)⁻¹ ^ k * f^(k)(0)`. -/
theorem integral_pow_mul_fourier_real (f : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∫ x : ℝ, (x : ℂ) ^ k * 𝓕 f x =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ ^ k * iteratedDeriv k f 0 := by
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hint_deriv : ∀ n : ℕ, (n : ℕ∞) ≤ ⊤ → Integrable (iteratedDeriv n (f : ℝ → ℂ)) := by
    intro n _
    have hnorm : Integrable (fun x : ℝ ↦ ‖iteratedFDeriv ℝ n (f : ℝ → ℂ) x‖) := by
      simpa only [pow_zero, one_mul] using f.integrable_pow_mul_iteratedFDeriv volume 0 n
    refine hnorm.mono' ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact ((f.smooth ⊤).continuous_iteratedDeriv n (by simp)).aestronglyMeasurable
    · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hF := Real.fourier_iteratedDeriv (f.smooth ⊤) hint_deriv (le_top : (k : ℕ∞) ≤ ⊤)
  have hSch : Integrable (𝓕 (iteratedDeriv k (f : ℝ → ℂ))) := by
    rw [hF]
    have hmul : Integrable (fun x : ℝ ↦ (x : ℂ) ^ k * 𝓕 f x) := by
      have h1 : Integrable (fun x : ℝ ↦ ‖x‖ ^ k * ‖𝓕 f x‖) := (𝓕 f).integrable_pow_mul volume k
      refine h1.mono' ((continuous_ofReal.pow k).mul (𝓕 f).continuous).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      simp only [norm_mul, norm_pow, norm_real]
      exact le_rfl
    refine (hmul.const_mul ((2 * Real.pi * Complex.I : ℂ) ^ k)).congr
      (Eventually.of_forall fun x ↦ ?_)
    change (2 * Real.pi * Complex.I : ℂ) ^ k * ((x : ℂ) ^ k * 𝓕 (f : ℝ → ℂ) x) =
      (2 * Real.pi * Complex.I * (x : ℂ)) ^ k • 𝓕 (f : ℝ → ℂ) x
    rw [smul_eq_mul, mul_pow, mul_assoc]
    ring
  have hcont : Continuous (iteratedDeriv k (f : ℝ → ℂ)) :=
    (f.smooth ⊤).continuous_iteratedDeriv k (by simp)
  have hinv := hcont.fourierInv_fourier_eq (hint_deriv k le_top) hSch
  have h0 : 𝓕⁻ (𝓕 (iteratedDeriv k (f : ℝ → ℂ))) 0 = iteratedDeriv k f 0 :=
    congrFun hinv 0
  rw [Real.fourierInv_eq, hF] at h0
  have hchar0 : (𝐞 (0 : ℝ) : Circle) = 1 := Real.fourierChar.map_zero_eq_one
  simp only [inner_zero_right, hchar0, one_smul, smul_eq_mul] at h0
  have hpull : ∫ x : ℝ, (2 * Real.pi * Complex.I * (x : ℂ)) ^ k * 𝓕 (f : ℝ → ℂ) x =
      (2 * Real.pi * Complex.I : ℂ) ^ k * ∫ x : ℝ, (x : ℂ) ^ k * 𝓕 f x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change (2 * Real.pi * Complex.I * (x : ℂ)) ^ k * 𝓕 f x = _
    rw [mul_pow, mul_assoc]
  rw [hpull] at h0
  rw [← h0, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ h2piI, one_pow, one_mul]

/-- The `k`-th polynomial moment of `𝓕⁻ f` equals `(-(2πi))⁻¹ ^ k * f^(k)(0)`. -/
theorem integral_pow_mul_fourierInv_real (f : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∫ x : ℝ, (x : ℂ) ^ k * 𝓕⁻ f x =
      (-(2 * Real.pi * Complex.I : ℂ))⁻¹ ^ k * iteratedDeriv k f 0 := by
  have hsub : ∫ x : ℝ, (x : ℂ) ^ k * 𝓕⁻ f x = (-1 : ℂ) ^ k * ∫ x : ℝ, (x : ℂ) ^ k * 𝓕 f x := by
    rw [← integral_neg_eq_self, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [SchwartzMap.fourierInv_apply_eq_fourier_neg, neg_neg, ofReal_neg, neg_eq_neg_one_mul,
      mul_pow, mul_assoc]
  rw [hsub, integral_pow_mul_fourier_real, ← mul_assoc, ← mul_pow]
  congr 2
  rw [inv_neg, neg_one_mul]

/-- Evaluation of `realLocalZetaEven (𝓕 f)` at `1 + m` for even `m`. -/
theorem realLocalZetaEven_fourier_one_add_even (f : 𝓢(ℝ, ℂ)) {m : ℕ} (hm : Even m) :
    realLocalZetaEven (𝓕 f) (1 + m) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ ^ m * iteratedDeriv m f 0 := by
  rw [realLocalZetaEven, ← integral_pow_mul_fourier_real f m]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [add_sub_cancel_left, cpow_natCast, mul_comm]
  congr 1
  rw [← ofReal_pow, ← ofReal_pow, hm.pow_abs]

/-- Evaluation of `realLocalZetaEven (𝓕⁻ f)` at `1 + m` for even `m`. -/
theorem realLocalZetaEven_fourierInv_one_add_even (f : 𝓢(ℝ, ℂ)) {m : ℕ} (hm : Even m) :
    realLocalZetaEven (𝓕⁻ f) (1 + m) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ ^ m * iteratedDeriv m f 0 := by
  rw [realLocalZetaEven_fourierInv, realLocalZetaEven_fourier_one_add_even f hm]

/-- Evaluation of `realLocalZetaOdd (𝓕 f)` at `2 + m` for even `m`. -/
theorem realLocalZetaOdd_fourier_two_add_even (f : 𝓢(ℝ, ℂ)) {m : ℕ} (hm : Even m) :
    realLocalZetaOdd (𝓕 f) (2 + m) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ ^ (m + 1) * iteratedDeriv (m + 1) f 0 := by
  rw [realLocalZetaOdd, ← integral_pow_mul_fourier_real f (m + 1)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hexp : (2 : ℂ) + (m : ℂ) - 1 = ((m + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [hexp, cpow_natCast, mul_comm]
  congr 1
  have hsgn_abs : Real.sign x * |x| ^ (m + 1) = x ^ (m + 1) := by
    rw [pow_succ, hm.pow_abs]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [Real.sign_of_neg hx, abs_of_neg hx]; ring
    · simp
    · rw [Real.sign_of_pos hx, abs_of_pos hx]; ring
  rw [← ofReal_pow, ← ofReal_mul, hsgn_abs, ofReal_pow]

/-- Evaluation of `realLocalZetaOdd (𝓕⁻ f)` at `2 + m` for even `m`. -/
theorem realLocalZetaOdd_fourierInv_two_add_even (f : 𝓢(ℝ, ℂ)) {m : ℕ} (hm : Even m) :
    realLocalZetaOdd (𝓕⁻ f) (2 + m) =
      (-(2 * Real.pi * Complex.I : ℂ))⁻¹ ^ (m + 1) * iteratedDeriv (m + 1) f 0 := by
  rw [realLocalZetaOdd_fourierInv, realLocalZetaOdd_fourier_two_add_even f hm]
  have hpow : (-(2 * Real.pi * Complex.I : ℂ))⁻¹ ^ (m + 1) =
      -((2 * Real.pi * Complex.I : ℂ)⁻¹ ^ (m + 1)) := by
    rw [inv_neg, (hm.add_one).neg_pow]
  rw [hpow, neg_mul]

/-! ### Gaussian Test Functions and Real Local Functional Equation -/

/-- The standard real Gaussian `g₀(x) = exp(-π x²)` as a Schwartz function on `ℝ`. -/
private def stdGaussianEven : 𝓢(ℝ, ℂ) :=
  SchwartzMap.gaussian (V := ℝ) (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)

private lemma stdGaussianEven_apply (x : ℝ) :
    stdGaussianEven x = Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2) := by
  simp only [stdGaussianEven, SchwartzMap.gaussian_apply, Real.norm_eq_abs, ← ofReal_pow, sq_abs]

private lemma fourier_stdGaussianEven : 𝓕 stdGaussianEven = stdGaussianEven := by
  ext x
  rw [SchwartzMap.fourier_coe]
  have hfun : (stdGaussianEven : ℝ → ℂ) = fun t : ℝ ↦ Complex.exp (-Real.pi * (1 : ℂ) * t ^ 2) := by
    ext t; simp [stdGaussianEven_apply]
  rw [hfun, fourier_gaussian_pi (b := 1) (by simp)]
  simp

/-- The standard odd real Gaussian `g₁(x) = x * exp(-π x²)` as a Schwartz function on `ℝ`. -/
private def stdGaussianOdd : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) stdGaussianEven

private lemma stdGaussianOdd_apply (x : ℝ) :
    stdGaussianOdd x = (x : ℂ) * Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2) := by
  have htg : (fun x : ℝ ↦ (x : ℂ)).HasTemperateGrowth := by fun_prop
  simp [stdGaussianOdd, SchwartzMap.smulLeftCLM_apply_apply htg, stdGaussianEven_apply]

private lemma fourier_stdGaussianOdd : 𝓕 stdGaussianOdd = (-Complex.I) • stdGaussianOdd := by
  have hderiv : deriv (stdGaussianEven : ℝ → ℂ) =
      fun t : ℝ ↦ (-2 * Real.pi : ℂ) * stdGaussianOdd t := by
    ext t
    have hfun : (stdGaussianEven : ℝ → ℂ) =
        fun u : ℝ ↦ Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2) :=
      funext stdGaussianEven_apply
    rw [hfun]
    have hd1 : HasDerivAt (fun u : ℝ ↦ -(Real.pi : ℂ) * (u : ℂ) ^ 2)
        (-(Real.pi : ℂ) * (2 * (t : ℂ))) t := by
      have hu : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa [mul_one] using (hu.pow 2).const_mul (-(Real.pi : ℂ))
    have hd := hd1.cexp
    rw [hd.deriv, stdGaussianOdd_apply]
    ring
  have hFderiv := Real.fourier_deriv stdGaussianEven.integrable stdGaussianEven.differentiable
    (by
      rw [hderiv]
      exact stdGaussianOdd.integrable.const_mul _)
  ext x
  have hval := congrFun hFderiv x
  rw [hderiv] at hval
  have hpull : 𝓕 (fun t : ℝ ↦ (-2 * Real.pi : ℂ) * stdGaussianOdd t) x =
      (-2 * Real.pi : ℂ) * 𝓕 stdGaussianOdd x := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [Circle.smul_def, smul_eq_mul]
    ring
  rw [hpull] at hval
  have hg0 : 𝓕 (stdGaussianEven : ℝ → ℂ) x = stdGaussianEven x := by
    rw [← SchwartzMap.fourier_coe, fourier_stdGaussianEven]
  rw [hg0, smul_eq_mul] at hval
  have hne : (-2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr two_ne_zero) (ofReal_ne_zero.mpr Real.pi_ne_zero)
  apply mul_left_cancel₀ hne
  rw [hval, smul_apply, smul_eq_mul, stdGaussianOdd_apply, stdGaussianEven_apply]
  ring

/-- Evaluation of `realLocalZetaEven` on the standard even Gaussian: `Z_+(g₀, s) = Γ_ℝ(s)`. -/
private lemma realLocalZetaEven_stdGaussianEven {s : ℂ} (hs : 0 < s.re) :
    realLocalZetaEven stdGaussianEven s = Complex.Gammaℝ s := by
  rw [realLocalZetaEven_eq_mellin stdGaussianEven hs]
  have heven : (fun t : ℝ ↦ stdGaussianEven t + stdGaussianEven (-t)) =
      fun t : ℝ ↦ (2 : ℂ) • Complex.exp (-(Real.pi : ℂ) * ((t ^ 2 : ℝ) : ℂ)) := by
    ext t
    simp only [stdGaussianEven_apply, ofReal_neg, neg_sq, ofReal_pow, smul_eq_mul]
    ring
  rw [heven, mellin_const_smul (𝕜 := ℂ), smul_eq_mul]
  have hrpow := mellin_comp_rpow (fun u : ℝ ↦ Complex.exp (-(Real.pi : ℂ) * (u : ℂ))) s 2
  have hfun : (fun t : ℝ ↦ Complex.exp (-(Real.pi : ℂ) * ((t ^ (2 : ℝ) : ℝ) : ℂ))) =
      fun t : ℝ ↦ Complex.exp (-(Real.pi : ℂ) * ((t ^ 2 : ℝ) : ℂ)) := by
    ext t; simp
  rw [← hfun, hrpow]
  have hpi_int := Complex.integral_cpow_mul_exp_neg_mul_Ioi
    (a := s / 2) (r := Real.pi) (by simpa using div_pos hs two_pos) Real.pi_pos
  have hmellin_exp : mellin (fun u : ℝ ↦ Complex.exp (-(Real.pi : ℂ) * (u : ℂ))) (s / 2) =
      (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) := by
    rw [mellin]
    have hcongr2 :
        (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s / 2 - 1) • Complex.exp (-(Real.pi : ℂ) * t)) =
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s / 2 - 1) * Complex.exp (-((Real.pi : ℂ) * (t : ℂ))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp [smul_eq_mul, neg_mul]
    rw [hcongr2, hpi_int, one_div, inv_cpow_ofReal_nonneg Real.pi_pos.le, ← cpow_neg, neg_div]
  simp only [abs_of_pos (two_pos : (0 : ℝ) < 2), ofReal_ofNat, real_smul, ofReal_inv,
    hmellin_exp, Complex.Gammaℝ_def]
  ring

/-- Evaluation of `realLocalZetaOdd` on the standard odd Gaussian: `Z_-(g₁, s) = Γ_ℝ(s + 1)`. -/
private lemma realLocalZetaOdd_stdGaussianOdd {s : ℂ} (hs : 0 < s.re) :
    realLocalZetaOdd stdGaussianOdd s = Complex.Gammaℝ (s + 1) := by
  have hs1 : 0 < (s + 1).re := by simp only [add_re, one_re]; linarith
  rw [← realLocalZetaEven_stdGaussianEven hs1, realLocalZetaOdd_eq_mellin stdGaussianOdd hs,
    realLocalZetaEven_eq_mellin stdGaussianEven hs1]
  have hodd : (fun t : ℝ ↦ stdGaussianOdd t - stdGaussianOdd (-t)) =
      fun t : ℝ ↦ (t : ℂ) ^ (1 : ℂ) • (stdGaussianEven t + stdGaussianEven (-t)) := by
    ext t
    simp only [stdGaussianOdd_apply, stdGaussianEven_apply, ofReal_neg, neg_sq, cpow_one,
      smul_eq_mul]
    ring
  rw [hodd, mellin_cpow_smul]

/-- Joint Fubini integrability for Tate's bilinear pairing on `ℝ × ℝ`. -/
private lemma integrable_tate_kernel (u v : 𝓢(ℝ, ℂ)) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    Integrable (fun p : ℝ × ℝ ↦ ((|p.1| : ℝ) : ℂ) ^ (s - 1) * (u (p.1 * p.2) * 𝓕 v p.2))
      (volume.prod volume) := by
  have h1s : 0 < (1 - s).re := by simp [hs1]
  have hint_u : Integrable (fun y : ℝ ↦ u y * ((|y| : ℝ) : ℂ) ^ (s - 1)) :=
    integrable_realLocalZetaEven hs0
  have hint_v : Integrable (fun x : ℝ ↦ 𝓕 v x * ((|x| : ℝ) : ℂ) ^ ((1 - s) - 1)) :=
    integrable_realLocalZetaEven h1s
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ ((|p.1| : ℝ) : ℂ) ^ (s - 1) * (u (p.1 * p.2) * 𝓕 v p.2))
      (volume.prod volume) := by
    refine ((aestronglyMeasurable_abs_cpow (s - 1)).comp_fst).mul ?_
    exact ((u.continuous.comp continuous_mul).mul
      ((𝓕 v).continuous.comp continuous_snd)).aestronglyMeasurable
  rw [integrable_prod_iff' hmeas]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_ne_zero_real] with x hx0
    have hscaled : Integrable (fun t : ℝ ↦ u (t * x) * ((|t * x| : ℝ) : ℂ) ^ (s - 1)) :=
      hint_u.comp_mul_right' hx0
    refine (hscaled.const_mul (((|x| : ℝ) : ℂ) ^ (-(s - 1)) * 𝓕 v x)).congr
      (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [abs_mul, ofReal_mul, mul_cpow_ofReal_nonneg (abs_nonneg t) (abs_nonneg x), cpow_neg]
    have hxabs : ((|x| : ℝ) : ℂ) ^ (s - 1) ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff, not_and_or, ofReal_eq_zero, abs_eq_zero]
      exact Or.inl hx0
    field_simp [hxabs]
  · have hint_norm : Integrable (fun x : ℝ ↦
        (∫ y : ℝ, ‖u y * ((|y| : ℝ) : ℂ) ^ (s - 1)‖) *
          ‖𝓕 v x * ((|x| : ℝ) : ℂ) ^ ((1 - s) - 1)‖) :=
      hint_v.norm.const_mul _
    refine hint_norm.congr ?_
    filter_upwards [ae_ne_zero_real] with x hx0
    have hxpos : 0 < |x| := abs_pos.mpr hx0
    have hpt : ∀ t : ℝ, ‖((|t| : ℝ) : ℂ) ^ (s - 1) * (u (t * x) * 𝓕 v x)‖ =
        (|x| ^ (1 - s.re) * ‖𝓕 v x‖) * ‖u (t * x) * ((|t * x| : ℝ) : ℂ) ^ (s - 1)‖ := fun t ↦ by
      rw [norm_mul, norm_mul, norm_mul, abs_mul, ofReal_mul,
        mul_cpow_ofReal_nonneg (abs_nonneg t) (abs_nonneg x), norm_mul,
        norm_cpow_eq_rpow_re_of_pos hxpos, sub_re, one_re]
      have hrpow : |x| ^ (1 - s.re) * |x| ^ (s.re - 1) = 1 := by
        rw [← Real.rpow_add hxpos, show 1 - s.re + (s.re - 1) = 0 by ring, Real.rpow_zero]
      calc
        ‖((|t| : ℝ) : ℂ) ^ (s - 1)‖ * (‖u (t * x)‖ * ‖𝓕 v x‖)
          = (|x| ^ (1 - s.re) * |x| ^ (s.re - 1)) *
              (‖((|t| : ℝ) : ℂ) ^ (s - 1)‖ * (‖u (t * x)‖ * ‖𝓕 v x‖)) := by rw [hrpow, one_mul]
        _ = |x| ^ (1 - s.re) * ‖𝓕 v x‖ *
              (‖u (t * x)‖ * (‖((|t| : ℝ) : ℂ) ^ (s - 1)‖ * |x| ^ (s.re - 1))) := by ring
    simp_rw [hpt, integral_const_mul]
    rw [Measure.integral_comp_mul_right (fun y : ℝ ↦ ‖u y * ((|y| : ℝ) : ℂ) ^ (s - 1)‖) x,
      smul_eq_mul, abs_inv, norm_mul, norm_cpow_eq_rpow_re_of_pos hxpos, sub_re, one_re]
    have hpow2 : |x| ^ (1 - s.re) * |x|⁻¹ = |x| ^ (1 - s.re - 1) := by
      rw [← Real.rpow_neg_one |x|, ← Real.rpow_add hxpos, ← sub_eq_add_neg]
    calc
      (∫ y : ℝ, ‖u y * ((|y| : ℝ) : ℂ) ^ (s - 1)‖) * (‖𝓕 v x‖ * |x| ^ (1 - s.re - 1))
        = (|x| ^ (1 - s.re) * |x|⁻¹) * ‖𝓕 v x‖ * (∫ y : ℝ, ‖u y * ((|y| : ℝ) : ℂ) ^ (s - 1)‖) := by
            rw [hpow2]; ring
      _ = |x| ^ (1 - s.re) * ‖𝓕 v x‖ * (|x|⁻¹ * ∫ y : ℝ, ‖u y * ((|y| : ℝ) : ℂ) ^ (s - 1)‖) := by
            ring

/-- Fourier self-adjointness on the inner integral of Tate's bilinear pairing:
for `t ≠ 0`, `∫ x, u(t * x) * 𝓕 v x = ∫ x, v(t * x) * 𝓕 u x`. -/
private lemma integral_dilate_mul_fourier_symm (u v : 𝓢(ℝ, ℂ)) {t : ℝ} (ht : t ≠ 0) :
    ∫ x : ℝ, u (t * x) * 𝓕 v x = ∫ x : ℝ, v (t * x) * 𝓕 u x := by
  let ut : 𝓢(ℝ, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 t ht) : ℝ ≃L[ℝ] ℝ) u
  have hut : ∀ x : ℝ, ut x = u (t * x) := fun _ ↦ rfl
  have hF_ut : ∀ x : ℝ, 𝓕 ut x = ((|t| : ℝ) : ℂ)⁻¹ * 𝓕 u (t⁻¹ * x) := fun x ↦ by
    rw [SchwartzMap.fourier_coe]
    have hcoe : (ut : ℝ → ℂ) = fun y : ℝ ↦ (u : ℝ → ℂ) (t • y) := funext fun _ ↦ rfl
    rw [hcoe, TauCeti.fourier_comp_smul (u : ℝ → ℂ) t x]
    simp only [Module.finrank_self, pow_one, smul_eq_mul, real_smul, ofReal_inv,
      SchwartzMap.fourier_coe]
  have hcov := Measure.integral_comp_mul_left (fun y : ℝ ↦ v (t * y) * 𝓕 u y) t⁻¹
  have hEq : (fun x : ℝ ↦ v x * 𝓕 u (t⁻¹ * x)) =
      fun x : ℝ ↦ v (t * (t⁻¹ * x)) * 𝓕 u (t⁻¹ * x) := by
    ext x; rw [mul_inv_cancel_left₀ ht]
  calc
    ∫ x : ℝ, u (t * x) * 𝓕 v x
      = ∫ x : ℝ, ut x * 𝓕 v x := by simp_rw [hut]
    _ = ∫ x : ℝ, 𝓕 ut x * v x := (SchwartzMap.integral_fourier_mul_eq ut v).symm
    _ = ∫ x : ℝ, (((|t| : ℝ) : ℂ)⁻¹ * 𝓕 u (t⁻¹ * x)) * v x := by simp_rw [hF_ut]
    _ = ((|t| : ℝ) : ℂ)⁻¹ * ∫ x : ℝ, v x * 𝓕 u (t⁻¹ * x) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    _ = ((|t| : ℝ) : ℂ)⁻¹ * (((|t| : ℝ) : ℂ) * ∫ y : ℝ, v (t * y) * 𝓕 u y) := by
        rw [hEq, hcov, inv_inv, real_smul]
    _ = ∫ y : ℝ, v (t * y) * 𝓕 u y := by
        rw [← mul_assoc, inv_mul_cancel₀ (ofReal_ne_zero.mpr (abs_ne_zero.mpr ht)), one_mul]

/-- Multiplicativity of `Real.sign` on `ℝ`. -/
private lemma real_sign_mul (a b : ℝ) : Real.sign (a * b) = Real.sign a * Real.sign b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [Real.sign_of_pos (mul_pos_of_neg_of_neg ha hb), Real.sign_of_neg ha, Real.sign_of_neg hb]
    ring
  · simp
  · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb), Real.sign_of_neg ha, Real.sign_of_pos hb]
    ring
  · simp
  · simp
  · simp
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb), Real.sign_of_pos ha, Real.sign_of_neg hb]
    ring
  · simp
  · rw [Real.sign_of_pos (mul_pos ha hb), Real.sign_of_pos ha, Real.sign_of_pos hb]
    ring

/-- Unified bilinear Tate identity for any measurable sign character `χ : ℝ → ℂ` with
`χ(t * x) = χ t * χ x`, `χ x ^ 2 = 1` for `x ≠ 0`, and `‖χ t‖ ≤ 1`. -/
private lemma realLocalZeta_bilinear_of_char (χ : ℝ → ℂ)
    (hmeas : AEStronglyMeasurable χ volume) (hnorm : ∀ x : ℝ, ‖χ x‖ ≤ 1)
    (hmul : ∀ a b : ℝ, χ (a * b) = χ a * χ b) (hsq : ∀ x : ℝ, x ≠ 0 → χ x * χ x = 1)
    (f g : 𝓢(ℝ, ℂ)) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    (∫ x : ℝ, f x * (χ x * ((|x| : ℝ) : ℂ) ^ (s - 1))) *
        (∫ x : ℝ, 𝓕 g x * (χ x * ((|x| : ℝ) : ℂ) ^ ((1 - s) - 1))) =
      (∫ x : ℝ, 𝓕 f x * (χ x * ((|x| : ℝ) : ℂ) ^ ((1 - s) - 1))) *
        (∫ x : ℝ, g x * (χ x * ((|x| : ℝ) : ℂ) ^ (s - 1))) := by
  have hprod_eq (u v : 𝓢(ℝ, ℂ)) :
      ∫ t : ℝ, (χ t * ((|t| : ℝ) : ℂ) ^ (s - 1)) * (∫ x : ℝ, u (t * x) * 𝓕 v x) =
        (∫ x : ℝ, u x * (χ x * ((|x| : ℝ) : ℂ) ^ (s - 1))) *
          (∫ x : ℝ, 𝓕 v x * (χ x * ((|x| : ℝ) : ℂ) ^ ((1 - s) - 1))) := by
    have hFubini : Integrable (fun p : ℝ × ℝ ↦
        (χ p.1 * ((|p.1| : ℝ) : ℂ) ^ (s - 1)) * (u (p.1 * p.2) * 𝓕 v p.2))
        (volume.prod volume) := by
      refine (integrable_tate_kernel u v hs0 hs1).norm.mono' ?_ (Eventually.of_forall fun p ↦ ?_)
      · refine (hmeas.comp_fst.mul ((aestronglyMeasurable_abs_cpow (s - 1)).comp_fst)).mul ?_
        exact ((u.continuous.comp continuous_mul).mul
          ((𝓕 v).continuous.comp continuous_snd)).aestronglyMeasurable
      · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
        calc
          ‖χ p.1‖ * ‖((|p.1| : ℝ) : ℂ) ^ (s - 1)‖ * (‖u (p.1 * p.2)‖ * ‖𝓕 v p.2‖)
            ≤ 1 * ‖((|p.1| : ℝ) : ℂ) ^ (s - 1)‖ * (‖u (p.1 * p.2)‖ * ‖𝓕 v p.2‖) := by
                have := hnorm p.1; gcongr
          _ = ‖((|p.1| : ℝ) : ℂ) ^ (s - 1)‖ * (‖u (p.1 * p.2)‖ * ‖𝓕 v p.2‖) := by rw [one_mul]
    have h1 : ∫ t : ℝ, (χ t * ((|t| : ℝ) : ℂ) ^ (s - 1)) * (∫ x : ℝ, u (t * x) * 𝓕 v x) =
        ∫ t : ℝ, ∫ x : ℝ, (χ t * ((|t| : ℝ) : ℂ) ^ (s - 1)) * (u (t * x) * 𝓕 v x) :=
      integral_congr_ae (Eventually.of_forall fun t ↦ (integral_const_mul _ _).symm)
    rw [h1, ← integral_prod _ hFubini, integral_prod_symm _ hFubini]
    have hinner : ∀ᵐ x : ℝ,
        ∫ t : ℝ, (χ t * ((|t| : ℝ) : ℂ) ^ (s - 1)) * (u (t * x) * 𝓕 v x) =
          (∫ y : ℝ, u y * (χ y * ((|y| : ℝ) : ℂ) ^ (s - 1))) *
            (𝓕 v x * (χ x * ((|x| : ℝ) : ℂ) ^ ((1 - s) - 1))) := by
      filter_upwards [ae_ne_zero_real] with x hx0
      have hxne : ((|x| : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (abs_pos.mpr hx0).ne'
      have hfactor : ∀ t : ℝ, (χ t * ((|t| : ℝ) : ℂ) ^ (s - 1)) * (u (t * x) * 𝓕 v x) =
          (𝓕 v x * (χ x * ((|x| : ℝ) : ℂ) ^ (-(s - 1)))) *
            (u (t * x) * (χ (t * x) * ((|t * x| : ℝ) : ℂ) ^ (s - 1))) := fun t ↦ by
        rw [hmul, abs_mul, ofReal_mul,
          mul_cpow_ofReal_nonneg (abs_nonneg t) (abs_nonneg x), cpow_neg]
        have hpow_ne : ((|x| : ℝ) : ℂ) ^ (s - 1) ≠ 0 := by
          rw [Ne, cpow_eq_zero_iff, not_and_or]; exact Or.inl hxne
        calc
          χ t * ((|t| : ℝ) : ℂ) ^ (s - 1) * (u (t * x) * 𝓕 v x)
            = (χ x * χ x) * (((|x| : ℝ) : ℂ) ^ (s - 1))⁻¹ * ((|x| : ℝ) : ℂ) ^ (s - 1) *
                (χ t * ((|t| : ℝ) : ℂ) ^ (s - 1) * (u (t * x) * 𝓕 v x)) := by
                  rw [hsq x hx0, one_mul, inv_mul_cancel₀ hpow_ne, one_mul]
          _ = 𝓕 v x * (χ x * (((|x| : ℝ) : ℂ) ^ (s - 1))⁻¹) *
                (u (t * x) * (χ t * χ x *
                  (((|t| : ℝ) : ℂ) ^ (s - 1) * ((|x| : ℝ) : ℂ) ^ (s - 1)))) := by ring
      simp_rw [hfactor, integral_const_mul]
      rw [Measure.integral_comp_mul_right
        (fun y : ℝ ↦ u y * (χ y * ((|y| : ℝ) : ℂ) ^ (s - 1))) x, real_smul, abs_inv, ofReal_inv]
      have hpow : ((|x| : ℝ) : ℂ) ^ (-(s - 1)) * ((|x| : ℝ) : ℂ)⁻¹ =
          ((|x| : ℝ) : ℂ) ^ ((1 - s) - 1) := by
        rw [← cpow_neg_one ((|x| : ℝ) : ℂ), ← cpow_add _ _ hxne]
        congr 1; ring
      calc
        𝓕 v x * (χ x * ((|x| : ℝ) : ℂ) ^ (-(s - 1))) *
            (((|x| : ℝ) : ℂ)⁻¹ * ∫ y : ℝ, u y * (χ y * ((|y| : ℝ) : ℂ) ^ (s - 1)))
          = (∫ y : ℝ, u y * (χ y * ((|y| : ℝ) : ℂ) ^ (s - 1))) *
              (𝓕 v x * (χ x * (((|x| : ℝ) : ℂ) ^ (-(s - 1)) * ((|x| : ℝ) : ℂ)⁻¹))) := by ring
        _ = (∫ y : ℝ, u y * (χ y * ((|y| : ℝ) : ℂ) ^ (s - 1))) *
              (𝓕 v x * (χ x * ((|x| : ℝ) : ℂ) ^ ((1 - s) - 1))) := by rw [hpow]
    rw [integral_congr_ae hinner, integral_const_mul]
  rw [← hprod_eq f g, mul_comm, ← hprod_eq g f]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero_real] with t ht
  rw [integral_dilate_mul_fourier_symm f g ht]

/-- **Real local functional equation (even character)** on `0 < s.re < 1`:
`Z_+(f, s) = ρ_ℝ(|·|^s) * Z_+(𝓕 f, 1 - s)`. -/
theorem realLocalZetaEven_eq_rhoRealEven_mul_fourier (f : 𝓢(ℝ, ℂ)) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    realLocalZetaEven f s = rhoRealEven s * realLocalZetaEven (𝓕 f) (1 - s) := by
  have h1s : 0 < (1 - s).re := by simp [hs1]
  have hbilin := realLocalZeta_bilinear_of_char (fun _ ↦ 1) aestronglyMeasurable_const
    (fun _ ↦ by simp) (fun _ _ ↦ by ring) (fun _ _ ↦ by ring) f stdGaussianEven hs0 hs1
  simp only [one_mul] at hbilin
  change realLocalZetaEven f s * realLocalZetaEven (𝓕 stdGaussianEven) (1 - s) =
      realLocalZetaEven (𝓕 f) (1 - s) * realLocalZetaEven stdGaussianEven s at hbilin
  rw [fourier_stdGaussianEven, realLocalZetaEven_stdGaussianEven hs0,
    realLocalZetaEven_stdGaussianEven h1s] at hbilin
  have hne : Complex.Gammaℝ (1 - s) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos h1s
  rw [rhoRealEven_def, div_mul_eq_mul_div, eq_div_iff hne, mul_comm (Complex.Gammaℝ s)]
  exact hbilin

/-- **Real local functional equation (odd character, Mathlib `𝓕` convention)** on `0 < s.re < 1`:
`Z_-(f, s) = ρ_ℝ^𝓕(sgn|·|^s) * Z_-(𝓕 f, 1 - s)`. -/
theorem realLocalZetaOdd_eq_rhoRealOddFourier_mul_fourier (f : 𝓢(ℝ, ℂ)) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    realLocalZetaOdd f s = rhoRealOddFourier s * realLocalZetaOdd (𝓕 f) (1 - s) := by
  have h1s : 0 < (1 - s).re := by simp [hs1]
  have h2s : 0 < (2 - s).re := by simp only [sub_re, re_ofNat]; linarith
  have hbilin := realLocalZeta_bilinear_of_char (fun x : ℝ ↦ (Real.sign x : ℂ))
    (continuous_ofReal.measurable.comp measurable_real_sign).aestronglyMeasurable
    (fun x ↦ by
      rw [norm_real, Real.norm_eq_abs]
      rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num)
    (fun a b ↦ by rw [real_sign_mul, ofReal_mul])
    (fun x hx ↦ by rcases Real.sign_apply_eq_of_ne_zero x hx with h | h <;> rw [h] <;> norm_num)
    f stdGaussianOdd hs0 hs1
  change realLocalZetaOdd f s * realLocalZetaOdd (𝓕 stdGaussianOdd) (1 - s) =
      realLocalZetaOdd (𝓕 f) (1 - s) * realLocalZetaOdd stdGaussianOdd s at hbilin
  have hF_g1 : realLocalZetaOdd (𝓕 stdGaussianOdd) (1 - s) =
      (-Complex.I) * realLocalZetaOdd stdGaussianOdd (1 - s) := by
    rw [fourier_stdGaussianOdd, realLocalZetaOdd, realLocalZetaOdd, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [smul_apply, smul_eq_mul]
    ring
  rw [hF_g1, realLocalZetaOdd_stdGaussianOdd hs0, realLocalZetaOdd_stdGaussianOdd h1s,
    show 1 - s + 1 = 2 - s by ring] at hbilin
  have hne : Complex.Gammaℝ (2 - s) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos h2s
  have hI_ne : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  rw [rhoRealOddFourier_def, mul_div_assoc', div_mul_eq_mul_div, eq_div_iff hne]
  apply mul_left_cancel₀ hI_ne
  calc
    -Complex.I * (realLocalZetaOdd f s * Complex.Gammaℝ (2 - s))
      = realLocalZetaOdd f s * (-Complex.I * Complex.Gammaℝ (2 - s)) := by ring
    _ = realLocalZetaOdd (𝓕 f) (1 - s) * Complex.Gammaℝ (s + 1) := hbilin
    _ = -Complex.I * (Complex.I * Complex.Gammaℝ (s + 1) * realLocalZetaOdd (𝓕 f) (1 - s)) := by
        linear_combination
          (Complex.Gammaℝ (s + 1) * realLocalZetaOdd (𝓕 f) (1 - s)) * Complex.I_sq

/-- **Real local functional equation (odd character, Tate `𝓕⁻` convention)** on `0 < s.re < 1`:
`Z_-(f, s) = ρ_ℝ(sgn|·|^s) * Z_-(𝓕⁻ f, 1 - s)`. -/
theorem realLocalZetaOdd_eq_rhoRealOdd_mul_fourierInv (f : 𝓢(ℝ, ℂ)) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    realLocalZetaOdd f s = rhoRealOdd s * realLocalZetaOdd (𝓕⁻ f) (1 - s) := by
  rw [realLocalZetaOdd_eq_rhoRealOddFourier_mul_fourier f hs0 hs1,
    ← realLocalZetaOddMeromorphic, realLocalZetaOddMeromorphic_eq_fourierInv]

/-! ### Meromorphy, Residue Factorization, and Explicit Residue Evaluations -/

/-- `realLocalZetaEvenMeromorphic f` is meromorphic at every `s` with `s.re < 1`. -/
theorem meromorphicAt_realLocalZetaEvenMeromorphic (f : 𝓢(ℝ, ℂ)) {s : ℂ} (hs : s.re < 1) :
    MeromorphicAt (realLocalZetaEvenMeromorphic f) s :=
  (meromorphic_rhoRealEven s).mul (analyticAt_realLocalZetaEven_one_sub (𝓕 f) hs).meromorphicAt

/-- `realLocalZetaOddMeromorphic f` is meromorphic at every `s` with `s.re < 1`. -/
theorem meromorphicAt_realLocalZetaOddMeromorphic (f : 𝓢(ℝ, ℂ)) {s : ℂ} (hs : s.re < 1) :
    MeromorphicAt (realLocalZetaOddMeromorphic f) s :=
  (meromorphic_rhoRealOddFourier s).mul
    (analyticAt_realLocalZetaOdd_one_sub (𝓕 f) hs).meromorphicAt

/-- General simple-pole residue factorization: if `ρ` has a simple pole at `s₀` and `g` is
analytic at `s₀`, then `Res_{s₀}(ρ * g) = Res_{s₀}(ρ) * g(s₀)`. -/
private lemma residue_mul_analyticAt_of_order_eq_neg_one {ρ g : ℂ → ℂ} {s₀ : ℂ}
    (hord : meromorphicOrderAt ρ s₀ = -1) (hg : AnalyticAt ℂ g s₀) :
    TauCeti.Contour.residue (fun z ↦ ρ z * g z) s₀ =
      TauCeti.Contour.residue ρ s₀ * g s₀ := by
  have hρ : MeromorphicAt ρ s₀ :=
    meromorphicAt_of_meromorphicOrderAt_ne_zero (by rw [hord]; decide)
  have hlim1 : Tendsto (fun z ↦ (z - s₀) * ρ z) (𝓝[≠] s₀) (𝓝 (TauCeti.Contour.residue ρ s₀)) :=
    TauCeti.Contour.tendsto_sub_mul_nhds_residue_of_order_eq_neg_one hord
  have hlim2 : Tendsto g (𝓝[≠] s₀) (𝓝 (g s₀)) :=
    hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun z ↦ (z - s₀) * (ρ z * g z)) (𝓝[≠] s₀)
      (𝓝 (TauCeti.Contour.residue ρ s₀ * g s₀)) := by
    refine (hlim1.mul hlim2).congr fun z ↦ ?_
    ring
  exact TauCeti.Contour.residue_eq_of_tendsto_sub_mul (hρ.mul hg.meromorphicAt) hlim

/-- Residue factorization for `realLocalZetaEvenMeromorphic` at `-m` for even `m`. -/
theorem residue_realLocalZetaEvenMeromorphic_eq_mul (f : 𝓢(ℝ, ℂ)) {m : ℕ} (hm : Even m) :
    TauCeti.Contour.residue (realLocalZetaEvenMeromorphic f) (-(m : ℂ)) =
      TauCeti.Contour.residue rhoRealEven (-(m : ℂ)) * realLocalZetaEven (𝓕 f) (1 + m) := by
  obtain ⟨k, rfl⟩ := hm
  have hord : meromorphicOrderAt rhoRealEven (-((k + k : ℕ) : ℂ)) = -1 := by
    rw [show -((k + k : ℕ) : ℂ) = -(2 * (k : ℂ)) by push_cast; ring]
    exact meromorphicOrderAt_rhoRealEven_neg_two_mul k
  have hre : (-((k + k : ℕ) : ℂ)).re < 1 := by simp only [neg_re, natCast_re]; linarith
  have hfac := residue_mul_analyticAt_of_order_eq_neg_one hord
    (analyticAt_realLocalZetaEven_one_sub (𝓕 f) hre)
  change TauCeti.Contour.residue (fun z ↦ rhoRealEven z * realLocalZetaEven (𝓕 f) (1 - z)) _ = _
  rw [hfac, sub_neg_eq_add]

/-- Explicit residue of `realLocalZetaEvenMeromorphic` at `-m` for even `m`:
`Res_{s = -m} Z_+(f, s) = (2 / m!) * f^(m)(0)`. -/
theorem residue_realLocalZetaEvenMeromorphic (f : 𝓢(ℝ, ℂ)) {m : ℕ} (hm : Even m) :
    TauCeti.Contour.residue (realLocalZetaEvenMeromorphic f) (-(m : ℂ)) =
      (2 : ℂ) / (m.factorial : ℂ) * iteratedDeriv m f 0 := by
  rw [residue_realLocalZetaEvenMeromorphic_eq_mul f hm, residue_rhoRealEven_neg_even hm,
    realLocalZetaEven_fourier_one_add_even f hm]
  obtain ⟨k, rfl⟩ := hm
  have hm2 : k + k = 2 * k := by omega
  rw [hm2, Nat.mul_div_right k two_pos]
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hpowI : (2 * Real.pi * Complex.I : ℂ) ^ (2 * k) =
      (2 : ℂ) ^ (2 * k) * (Real.pi : ℂ) ^ (2 * k) * (-1 : ℂ) ^ k := by
    rw [mul_pow, mul_pow, show Complex.I ^ (2 * k) = (-1 : ℂ) ^ k by rw [pow_mul, Complex.I_sq]]
  have hcancel : (2 : ℂ) ^ (2 * k + 1) * (Real.pi : ℂ) ^ (2 * k) * (-1 : ℂ) ^ k *
      (2 * Real.pi * Complex.I : ℂ)⁻¹ ^ (2 * k) = 2 := by
    rw [inv_pow, hpowI, pow_succ']
    have hne : (2 : ℂ) ^ (2 * k) * (Real.pi : ℂ) ^ (2 * k) * (-1 : ℂ) ^ k ≠ 0 := by
      rw [← hpowI]; exact pow_ne_zero _ h2piI
    field_simp [hne]
  rw [div_mul_eq_mul_div, ← mul_assoc, hcancel, div_mul_eq_mul_div]

/-- Residue factorization for `realLocalZetaOddMeromorphic` at `-(m + 1)` for even `m`. -/
theorem residue_realLocalZetaOddMeromorphic_eq_mul (f : 𝓢(ℝ, ℂ)) {m : ℕ} (hm : Even m) :
    TauCeti.Contour.residue (realLocalZetaOddMeromorphic f) (-((m + 1 : ℕ) : ℂ)) =
      TauCeti.Contour.residue rhoRealOddFourier (-((m + 1 : ℕ) : ℂ)) *
        realLocalZetaOdd (𝓕 f) (2 + m) := by
  obtain ⟨k, rfl⟩ := hm
  have hm2 : k + k = 2 * k := by omega
  have hord : meromorphicOrderAt rhoRealOddFourier (-((k + k + 1 : ℕ) : ℂ)) = -1 := by
    have heq : rhoRealOddFourier = -rhoRealOdd := funext rhoRealOddFourier_eq_neg_rhoRealOdd
    rw [heq, hm2, ← meromorphicOrderAt_rhoRealOdd_neg_two_mul_add_one k]
    exact (meromorphicOrderAt_neg (f := rhoRealOdd) (x := -((2 * k + 1 : ℕ) : ℂ))).symm
  have hre : (-((k + k + 1 : ℕ) : ℂ)).re < 1 := by simp only [neg_re, natCast_re]; linarith
  have hfac := residue_mul_analyticAt_of_order_eq_neg_one hord
    (analyticAt_realLocalZetaOdd_one_sub (𝓕 f) hre)
  change TauCeti.Contour.residue
    (fun z ↦ rhoRealOddFourier z * realLocalZetaOdd (𝓕 f) (1 - z)) _ = _
  rw [hfac, show (1 : ℂ) - -((k + k + 1 : ℕ) : ℂ) = 2 + ((k + k : ℕ) : ℂ) by push_cast; ring]

/-- Explicit residue of `realLocalZetaOddMeromorphic` at `-(m + 1)` for even `m`:
`Res_{s = -(m+1)} Z_-(f, s) = (2 / (m + 1)!) * f^(m + 1)(0)`. -/
theorem residue_realLocalZetaOddMeromorphic (f : 𝓢(ℝ, ℂ)) {m : ℕ} (hm : Even m) :
    TauCeti.Contour.residue (realLocalZetaOddMeromorphic f) (-((m + 1 : ℕ) : ℂ)) =
      (2 : ℂ) / ((m + 1).factorial : ℂ) * iteratedDeriv (m + 1) f 0 := by
  rw [residue_realLocalZetaOddMeromorphic_eq_mul f hm,
    residue_rhoRealOddFourier_neg_even_add_one hm,
    realLocalZetaOdd_fourier_two_add_even f hm]
  obtain ⟨k, rfl⟩ := hm
  have hm2 : k + k = 2 * k := by omega
  rw [hm2, Nat.mul_div_right k two_pos]
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hpowI : (2 * Real.pi * Complex.I : ℂ) ^ (2 * k + 1) =
      Complex.I * ((2 : ℂ) ^ (2 * k + 1) * (Real.pi : ℂ) ^ (2 * k + 1) * (-1 : ℂ) ^ k) := by
    rw [mul_pow, mul_pow, show Complex.I ^ (2 * k + 1) = Complex.I * (-1 : ℂ) ^ k by
      rw [pow_succ, pow_mul, Complex.I_sq, mul_comm]]
    ring
  have hcancel : Complex.I * ((2 : ℂ) ^ (2 * k + 2) * (Real.pi : ℂ) ^ (2 * k + 1) * (-1 : ℂ) ^ k) *
      (2 * Real.pi * Complex.I : ℂ)⁻¹ ^ (2 * k + 1) = 2 := by
    rw [inv_pow, hpowI, show (2 : ℂ) ^ (2 * k + 2) = 2 * (2 : ℂ) ^ (2 * k + 1) by rw [pow_succ']]
    have hne : Complex.I * ((2 : ℂ) ^ (2 * k + 1) * (Real.pi : ℂ) ^ (2 * k + 1) *
        (-1 : ℂ) ^ k) ≠ 0 := by
      rw [← hpowI]; exact pow_ne_zero _ h2piI
    field_simp [hne]
  calc
    Complex.I * ((2 : ℂ) ^ (2 * k + 2) * (Real.pi : ℂ) ^ (2 * k + 1) * (-1 : ℂ) ^ k /
        ((2 * k + 1).factorial : ℂ)) *
        ((2 * Real.pi * Complex.I : ℂ)⁻¹ ^ (2 * k + 1) * iteratedDeriv (2 * k + 1) f 0)
      = (Complex.I * ((2 : ℂ) ^ (2 * k + 2) * (Real.pi : ℂ) ^ (2 * k + 1) * (-1 : ℂ) ^ k) *
          (2 * Real.pi * Complex.I : ℂ)⁻¹ ^ (2 * k + 1)) / ((2 * k + 1).factorial : ℂ) *
          iteratedDeriv (2 * k + 1) f 0 := by ring
    _ = 2 / ((2 * k + 1).factorial : ℂ) * iteratedDeriv (2 * k + 1) f 0 := by rw [hcancel]

/-- The residue functional at `-m` (for even `m`) on `𝓢(ℝ, ℂ)` as a continuous linear operator:
`f ↦ Res_{s = -m} Z_+(f, s) = (2 / m!) * f^(m)(0)`. -/
def realLocalZetaEvenResCLM (m : ℕ) : 𝓢(ℝ, ℂ) →L[ℂ] ℂ :=
  TauCeti.Contour.residue rhoRealEven (-(m : ℂ)) • realDiracDerivCLM m

/-- Evaluation of `realLocalZetaEvenResCLM m` agrees with `residue (realLocalZetaEvenMeromorphic f)`
for every even `m`. -/
theorem realLocalZetaEvenResCLM_apply {m : ℕ} (hm : Even m) (f : 𝓢(ℝ, ℂ)) :
    realLocalZetaEvenResCLM m f =
      TauCeti.Contour.residue (realLocalZetaEvenMeromorphic f) (-(m : ℂ)) := by
  rw [realLocalZetaEvenResCLM, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    realDiracDerivCLM_apply, residue_realLocalZetaEvenMeromorphic_eq_mul f hm,
    realLocalZetaEven_fourier_one_add_even f hm]

/-- Explicit derivative formula for `realLocalZetaEvenResCLM m` at even `m`. -/
theorem realLocalZetaEvenResCLM_eq_deriv {m : ℕ} (hm : Even m) (f : 𝓢(ℝ, ℂ)) :
    realLocalZetaEvenResCLM m f = (2 : ℂ) / (m.factorial : ℂ) * iteratedDeriv m f 0 := by
  rw [realLocalZetaEvenResCLM_apply hm, residue_realLocalZetaEvenMeromorphic f hm]

/-- The residue functional at `-(m + 1)` (for even `m`) on `𝓢(ℝ, ℂ)` as a continuous linear
operator: `f ↦ Res_{s = -(m + 1)} Z_-(f, s) = (2 / (m + 1)!) * f^(m + 1)(0)`. -/
def realLocalZetaOddResCLM (m : ℕ) : 𝓢(ℝ, ℂ) →L[ℂ] ℂ :=
  TauCeti.Contour.residue rhoRealOddFourier (-((m + 1 : ℕ) : ℂ)) • realDiracDerivCLM (m + 1)

/-- Evaluation of `realLocalZetaOddResCLM m` agrees with `residue (realLocalZetaOddMeromorphic f)`
for every even `m`. -/
theorem realLocalZetaOddResCLM_apply {m : ℕ} (hm : Even m) (f : 𝓢(ℝ, ℂ)) :
    realLocalZetaOddResCLM m f =
      TauCeti.Contour.residue (realLocalZetaOddMeromorphic f) (-((m + 1 : ℕ) : ℂ)) := by
  rw [realLocalZetaOddResCLM, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    realDiracDerivCLM_apply, residue_realLocalZetaOddMeromorphic_eq_mul f hm,
    realLocalZetaOdd_fourier_two_add_even f hm]

/-- Explicit derivative formula for `realLocalZetaOddResCLM m` at even `m`. -/
theorem realLocalZetaOddResCLM_eq_deriv {m : ℕ} (hm : Even m) (f : 𝓢(ℝ, ℂ)) :
    realLocalZetaOddResCLM m f =
      (2 : ℂ) / ((m + 1).factorial : ℂ) * iteratedDeriv (m + 1) f 0 := by
  rw [realLocalZetaOddResCLM_apply hm, residue_realLocalZetaOddMeromorphic f hm]

end TauCeti.IdelicZeta
