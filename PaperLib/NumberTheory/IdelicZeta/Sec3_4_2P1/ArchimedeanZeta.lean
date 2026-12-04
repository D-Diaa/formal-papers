/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_2P2.ComplexLocalZeta
public import PaperLib.NumberTheory.IdelicZeta.Sec3_4_2P1.RelativeOneLine
public import PaperLib.NumberTheory.IdelicZeta.Sec3_4_2P1.VerticalStripRegularization
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.MellinTransform
public import TauCeti.Analysis.SpecialFunctions.Complex.ArchimedeanCharacter
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.InfinityType

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Archimedean Local and Infinite-Adele Tate Zeta Integrals

For a number field `K`, this module constructs the local archimedean Tate zeta integrals at real
places (`realLocalZeta`) and complex places (`complexLocalZeta`), and assembles them into the
infinite-adele Tate zeta integral `archZetaIntegral` of an archimedean Schwartz pure tensor
`ArchimedeanSchwartzPureTensor K` against a Hecke character `χ`.

At a real place, `realLocalZeta f s ε` equals the multiplicative-Haar integral
`∫ x : ℝ, f x * (|x| ^ (s - 1) * sgn(x) ^ ε)` and reduces via even/odd reflection to the Mellin
transforms of `f` and `x ↦ f (-x)`. At a complex place, `complexLocalZeta f w k` equals
`∫ z : ℂ, f z * (‖z‖ ^ (w - 2) * (z / ‖z‖) ^ k)`, which via polar coordinates reduces to the Mellin
transform of the angular-average Schwartz function `complexRadialAvg f k : 𝓢(ℝ, ℂ)`.

As consequences, on the open right half-plane `Re s > 0` every archimedean Tate integral along
`componentParam χ s` (for unitary `χ`) is holomorphic, continuous (in particular on the relative
one-line `Re s = 1`), and rapidly decaying on every closed vertical strip `0 < a ≤ Re s ≤ b`,
uniformly across any Schwartz-bounded family of archimedean pure tensors.

## Main declarations

* `IdelicZeta.realLocalZeta`, `IdelicZeta.realLocalZeta_eq_mellin`,
  `IdelicZeta.realLocalZeta_kernel_eq_realUnitsCharacter`,
  `IdelicZeta.differentiableOn_realLocalZeta`,
  `IdelicZeta.isVerticalStripSchwartzOn_realLocalZeta`,
  `IdelicZeta.isUniformVerticalStripSchwartzOn_realLocalZeta`: real local Tate zeta integral,
  holomorphy, and uniform vertical-strip Schwartz decay.
* `IdelicZeta.complexRadialAvg`, `IdelicZeta.seminorm_complexRadialAvg_le`,
  `IdelicZeta.complexLocalZeta`, `IdelicZeta.complexLocalZeta_kernel_eq_complexUnitsCharacter`,
  `IdelicZeta.complexLocalZeta_eq_mellin`, `IdelicZeta.differentiableOn_complexLocalZeta`,
  `IdelicZeta.isVerticalStripSchwartzOn_complexLocalZeta`,
  `IdelicZeta.isUniformVerticalStripSchwartzOn_complexLocalZeta`: angular-average Schwartz map,
  complex local Tate zeta integral, holomorphy, and uniform vertical-strip Schwartz decay.
* `IdelicZeta.ArchimedeanSchwartzPureTensor`,
  `IdelicZeta.ArchimedeanSchwartzPureTensor.gaussian`,
  `IdelicZeta.IsArchimedeanSchwartzBounded`, `IdelicZeta.archZetaIntegral`,
  `IdelicZeta.archZetaIntegral_componentParam`,
  `IdelicZeta.differentiableOn_archZetaIntegral_componentParam`,
  `IdelicZeta.continuous_archZetaIntegral_componentParam_one_line`,
  `IdelicZeta.isVerticalStripSchwartzOn_archZetaIntegral_componentParam`,
  `IdelicZeta.isUniformVerticalStripSchwartzOn_archZetaIntegral_componentParam`: infinite-adele
  Schwartz pure tensors and uniform vertical-strip Schwartz decay of the archimedean zeta factor.
* `IdelicZeta.realLocalZeta_gaussian_one_zero`, `IdelicZeta.realLocalZeta_gaussian_odd`,
  `IdelicZeta.complexLocalZeta_gaussian_two_zero`, `IdelicZeta.archZetaIntegral_gaussian_rat_one`,
  `IdelicZeta.isVerticalStripSchwartzOn_archZetaIntegral_gaussian_rat`: concrete Gaussian
  evaluations and non-vacuity witnesses.
-/

public noncomputable section

open Complex Filter MeasureTheory NumberField NumberField.InfinitePlace Set TauCeti
  TauCeti.GlobalNumberFields Topology
open scoped BigOperators ContDiff NumberField Real SchwartzMap

attribute [local instance 10] Classical.propDecidable

namespace IdelicZeta

/-! ### Part 1: Vertical-Strip Schwartz Closure Lemmas -/

section StripSchwartzClosure

/-- Vertical translation `s ↦ s + I * t₀` preserves uniform vertical-strip Schwartz decay on
`a ≤ Re s ≤ b`. -/
theorem IsUniformVerticalStripSchwartzOn.comp_add_I_mul {ι : Type*} {F : ι → ℂ → ℂ} {B : Set ι}
    {a b : ℝ} (hF : IsUniformVerticalStripSchwartzOn F B a b) (t₀ : ℝ) :
    IsUniformVerticalStripSchwartzOn (fun i s ↦ F i (s + I * (t₀ : ℂ))) B a b := by
  intro m
  obtain ⟨C, hC, hbd⟩ := hF m
  let M : ℝ := 1 + |t₀|
  have hM : 1 ≤ M := le_add_of_nonneg_right (abs_nonneg t₀)
  refine ⟨M ^ m * C, mul_nonneg (by positivity) hC, fun i hi s ha hb ↦ ?_⟩
  have hre : (s + I * (t₀ : ℂ)).re = s.re := by simp
  have him : (s + I * (t₀ : ℂ)).im = s.im + t₀ := by simp
  have htri : 1 + |s.im| ≤ M * (1 + |s.im + t₀|) := by
    have h1 : |s.im| ≤ |s.im + t₀| + |t₀| := by
      have := abs_add_le (s.im + t₀) (-t₀)
      simpa [abs_neg] using this
    dsimp only [M]
    nlinarith [abs_nonneg (s.im + t₀), abs_nonneg t₀]
  have hpow : (1 + |s.im|) ^ m ≤ M ^ m * (1 + |(s + I * (t₀ : ℂ)).im|) ^ m := by
    rw [him, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) htri m
  calc (1 + |s.im|) ^ m * ‖F i (s + I * (t₀ : ℂ))‖
      ≤ M ^ m * (1 + |(s + I * (t₀ : ℂ)).im|) ^ m * ‖F i (s + I * (t₀ : ℂ))‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = M ^ m * ((1 + |(s + I * (t₀ : ℂ)).im|) ^ m * ‖F i (s + I * (t₀ : ℂ))‖) := by ring
    _ ≤ M ^ m * C := mul_le_mul_of_nonneg_left (hbd i hi _ (by rwa [hre]) (by rwa [hre]))
        (by positivity)

/-- Positive real scaling `s ↦ (c : ℂ) * s` (`c > 0`) transfers uniform vertical-strip Schwartz
decay from `c * a ≤ Re w ≤ c * b` to `a ≤ Re s ≤ b`. -/
theorem IsUniformVerticalStripSchwartzOn.comp_ofReal_mul {ι : Type*} {F : ι → ℂ → ℂ} {B : Set ι}
    {a b c : ℝ} (hc : 0 < c)
    (hF : IsUniformVerticalStripSchwartzOn F B (c * a) (c * b)) :
    IsUniformVerticalStripSchwartzOn (fun i s ↦ F i ((c : ℂ) * s)) B a b := by
  intro m
  obtain ⟨C, hC, hbd⟩ := hF m
  let M : ℝ := max 1 c⁻¹
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMc : c⁻¹ ≤ M := le_max_right _ _
  refine ⟨M ^ m * C, mul_nonneg (by positivity) hC, fun i hi s ha hb ↦ ?_⟩
  have hre : ((c : ℂ) * s).re = c * s.re := by simp
  have him : ((c : ℂ) * s).im = c * s.im := by simp
  have htri : 1 + |s.im| ≤ M * (1 + |c * s.im|) := by
    rw [abs_mul, abs_of_pos hc]
    have hcm : |s.im| ≤ M * (c * |s.im|) := by
      calc |s.im| = c⁻¹ * (c * |s.im|) := by field_simp [hc.ne']
        _ ≤ M * (c * |s.im|) := mul_le_mul_of_nonneg_right hMc (by positivity)
    nlinarith [abs_nonneg s.im]
  have hpow : (1 + |s.im|) ^ m ≤ M ^ m * (1 + |((c : ℂ) * s).im|) ^ m := by
    rw [him, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) htri m
  calc (1 + |s.im|) ^ m * ‖F i ((c : ℂ) * s)‖
      ≤ M ^ m * (1 + |((c : ℂ) * s).im|) ^ m * ‖F i ((c : ℂ) * s)‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = M ^ m * ((1 + |((c : ℂ) * s).im|) ^ m * ‖F i ((c : ℂ) * s)‖) := by ring
    _ ≤ M ^ m * C := mul_le_mul_of_nonneg_left
        (hbd i hi _ (by rw [hre]; exact mul_le_mul_of_nonneg_left ha hc.le)
          (by rw [hre]; exact mul_le_mul_of_nonneg_left hb hc.le))
        (by positivity)

/-- Pointwise addition of two uniformly vertical-strip Schwartz families is uniformly vertical-strip
Schwartz. -/
theorem IsUniformVerticalStripSchwartzOn.add {ι : Type*} {F G : ι → ℂ → ℂ} {B : Set ι}
    {a b : ℝ} (hF : IsUniformVerticalStripSchwartzOn F B a b)
    (hG : IsUniformVerticalStripSchwartzOn G B a b) :
    IsUniformVerticalStripSchwartzOn (fun i s ↦ F i s + G i s) B a b := by
  intro m
  obtain ⟨Cf, hCf, hbf⟩ := hF m
  obtain ⟨Cg, hCg, hbg⟩ := hG m
  refine ⟨Cf + Cg, add_nonneg hCf hCg, fun i hi s ha hb ↦ ?_⟩
  calc (1 + |s.im|) ^ m * ‖F i s + G i s‖
      ≤ (1 + |s.im|) ^ m * (‖F i s‖ + ‖G i s‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ = (1 + |s.im|) ^ m * ‖F i s‖ + (1 + |s.im|) ^ m * ‖G i s‖ := by ring
    _ ≤ Cf + Cg := add_le_add (hbf i hi s ha hb) (hbg i hi s ha hb)

/-- Multiplying a uniformly vertical-strip Schwartz family by a constant preserves uniform rapid
vertical decay. -/
theorem IsUniformVerticalStripSchwartzOn.const_mul {ι : Type*} {F : ι → ℂ → ℂ} {B : Set ι}
    {a b : ℝ} (c : ℂ) (hF : IsUniformVerticalStripSchwartzOn F B a b) :
    IsUniformVerticalStripSchwartzOn (fun i s ↦ c * F i s) B a b := by
  intro m
  obtain ⟨C, hC, hbd⟩ := hF m
  refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun i hi s ha hb ↦ ?_⟩
  calc (1 + |s.im|) ^ m * ‖c * F i s‖
      = ‖c‖ * ((1 + |s.im|) ^ m * ‖F i s‖) := by rw [norm_mul]; ring
    _ ≤ ‖c‖ * C := mul_le_mul_of_nonneg_left (hbd i hi s ha hb) (norm_nonneg c)

/-- Pointwise multiplication of a uniformly vertical-strip Schwartz family by a uniformly bounded
family on `a ≤ Re s ≤ b` preserves uniform rapid vertical decay. -/
theorem IsUniformVerticalStripSchwartzOn.mul_uniformBound {ι : Type*} {F G : ι → ℂ → ℂ}
    {B : Set ι} {a b : ℝ} (hF : IsUniformVerticalStripSchwartzOn F B a b)
    (hG : ∃ M : ℝ, 0 ≤ M ∧ ∀ i ∈ B, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖G i s‖ ≤ M) :
    IsUniformVerticalStripSchwartzOn (fun i s ↦ F i s * G i s) B a b := by
  obtain ⟨M, hM, hbG⟩ := hG
  intro m
  obtain ⟨C, hC, hbF⟩ := hF m
  refine ⟨C * M, mul_nonneg hC hM, fun i hi s ha hb ↦ ?_⟩
  calc (1 + |s.im|) ^ m * ‖F i s * G i s‖
      = ((1 + |s.im|) ^ m * ‖F i s‖) * ‖G i s‖ := by rw [norm_mul]; ring
    _ ≤ C * M := mul_le_mul (hbF i hi s ha hb) (hbG i hi s ha hb) (norm_nonneg _) hC

/-- A uniformly vertical-strip Schwartz family is uniformly bounded on `a ≤ Re s ≤ b`. -/
theorem IsUniformVerticalStripSchwartzOn.exists_uniformBound {ι : Type*} {F : ι → ℂ → ℂ}
    {B : Set ι} {a b : ℝ} (hF : IsUniformVerticalStripSchwartzOn F B a b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i ∈ B, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖F i s‖ ≤ M := by
  obtain ⟨C, hC, hbd⟩ := hF 0
  exact ⟨C, hC, fun i hi s ha hb ↦ by simpa using hbd i hi s ha hb⟩

end StripSchwartzClosure

/-! ### Part 2: Real Local Tate Zeta Integral -/

section RealLocalZeta

/-- Reflection `x ↦ -x` on complex Schwartz functions on `ℝ`. -/
private def schwartzNegReal : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ)

private lemma schwartzNegReal_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    schwartzNegReal f x = f (-x) :=
  rfl

private lemma seminorm_schwartzNegReal_eq (f : 𝓢(ℝ, ℂ)) (k n : ℕ) :
    SchwartzMap.seminorm ℝ k n (schwartzNegReal f) = SchwartzMap.seminorm ℝ k n f := by
  have hle (g : 𝓢(ℝ, ℂ)) :
      SchwartzMap.seminorm ℝ k n (schwartzNegReal g) ≤ SchwartzMap.seminorm ℝ k n g := by
    refine SchwartzMap.seminorm_le_bound ℝ k n _ (apply_nonneg _ _) fun x ↦ ?_
    have hcomp : (schwartzNegReal g : ℝ → ℂ) =
        (g : ℝ → ℂ) ∘ (-(ContinuousLinearMap.id ℝ ℝ)) := rfl
    rw [hcomp]
    have h1 := (-(ContinuousLinearMap.id ℝ ℝ)).norm_iteratedFDeriv_comp_right_le
      (g.smooth ⊤) x (i := n) (WithTop.coe_le_coe.2 le_top)
    have hneg_norm : ‖-(ContinuousLinearMap.id ℝ ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by simp
    have h2 : ‖iteratedFDeriv ℝ n ((g : ℝ → ℂ) ∘ (-(ContinuousLinearMap.id ℝ ℝ))) x‖ ≤
        ‖iteratedFDeriv ℝ n g (-x)‖ := by
      simpa using h1.trans (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) hneg_norm))
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n ((g : ℝ → ℂ) ∘ (-(ContinuousLinearMap.id ℝ ℝ))) x‖
        ≤ ‖-x‖ ^ k * ‖iteratedFDeriv ℝ n g (-x)‖ := by
          rw [norm_neg]
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ SchwartzMap.seminorm ℝ k n g := g.le_seminorm ℝ k n (-x)
  have hinv : schwartzNegReal (schwartzNegReal f) = f := by
    ext x
    simp [schwartzNegReal_apply]
  have h2 := hle (schwartzNegReal f)
  rw [hinv] at h2
  exact le_antisymm (hle f) h2

/-- **Real local Tate zeta integral** of a Schwartz function `f : 𝓢(ℝ, ℂ)` against the continuous
character `x ↦ |x|^s * sgn(x)^ε` of `ℝˣ` with multiplicative Haar measure `|x|⁻¹ dx`:
`∫ x : ℝ, f x * (|x| ^ (s - 1) * sgn(x) ^ ε)`. -/
def realLocalZeta (f : 𝓢(ℝ, ℂ)) (s : ℂ) (ε : ZMod 2) : ℂ :=
  ∫ x : ℝ, f x * (((|x| : ℝ) : ℂ) ^ (s - 1) * (SignType.sign x : ℂ) ^ ε.val)

/-- Definitional formula for `realLocalZeta`. -/
theorem realLocalZeta_def (f : 𝓢(ℝ, ℂ)) (s : ℂ) (ε : ZMod 2) :
    realLocalZeta f s ε =
      ∫ x : ℝ, f x * (((|x| : ℝ) : ℂ) ^ (s - 1) * (SignType.sign x : ℂ) ^ ε.val) := by
  rfl

/-- On nonzero reals `x ≠ 0`, the real local Tate kernel agrees with
`TauCeti.realUnitsCharacter s ε (Units.mk0 x hx) * (|x| : ℂ)⁻¹`. -/
theorem realLocalZeta_kernel_eq_realUnitsCharacter (s : ℂ) (ε : ZMod 2) {x : ℝ} (hx : x ≠ 0) :
    ((|x| : ℝ) : ℂ) ^ (s - 1) * (SignType.sign x : ℂ) ^ ε.val =
      (TauCeti.realUnitsCharacter s ε (Units.mk0 x hx) : ℂ) * ((|x| : ℝ) : ℂ)⁻¹ := by
  have hxpos : (0 : ℝ) < |x| := abs_pos.mpr hx
  have hxne : ((|x| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxpos.ne'
  rw [TauCeti.coe_realUnitsCharacter_apply, Units.val_mk0, sub_eq_add_neg,
    Complex.cpow_add _ _ hxne, Complex.cpow_neg_one]
  ring

private lemma mellinConvergent_schwartz_real (f : 𝓢(ℝ, ℂ)) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent f s := by
  have hzero : (f : ℝ → ℂ) =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ (-(0 : ℝ))) :=
    Asymptotics.IsBigO.of_bound (SchwartzMap.seminorm ℝ 0 0 f) <|
      Filter.eventually_of_mem self_mem_nhdsWithin fun t _ ↦ by
        simpa using SchwartzMap.norm_le_seminorm ℝ f t
  have htop : (f : ℝ → ℂ) =O[atTop] (fun t : ℝ ↦ t ^ (-((⌈s.re⌉₊ + 1 : ℕ) : ℝ))) :=
    Asymptotics.IsBigO.of_bound (SchwartzMap.seminorm ℝ (⌈s.re⌉₊ + 1) 0 f) <|
      Filter.eventually_of_mem (eventually_ge_atTop (1 : ℝ)) fun t ht ↦ by
        have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
        rw [Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), Real.rpow_neg ht0.le,
          Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos ht0 _), mul_comm]
        have hsem := SchwartzMap.norm_pow_mul_le_seminorm ℝ f (⌈s.re⌉₊ + 1) t
        rwa [Real.norm_of_nonneg ht0.le] at hsem
  exact mellinConvergent_of_isBigO_rpow (f.continuous.locallyIntegrable.locallyIntegrableOn _)
    htop (by push_cast; linarith [Nat.le_ceil s.re]) hzero hs

private lemma integrable_realLocalZeta_integrand (f : 𝓢(ℝ, ℂ)) {s : ℂ} (hs : 0 < s.re)
    (ε : ZMod 2) :
    Integrable (fun x : ℝ ↦ f x * (((|x| : ℝ) : ℂ) ^ (s - 1) * (SignType.sign x : ℂ) ^ ε.val)) := by
  have hpos : IntegrableOn
      (fun x : ℝ ↦ f x * (((|x| : ℝ) : ℂ) ^ (s - 1) * (SignType.sign x : ℂ) ^ ε.val)) (Ioi 0) := by
    have hcongr : EqOn
        (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) • f x)
        (fun x : ℝ ↦ f x * (((|x| : ℝ) : ℂ) ^ (s - 1) * (SignType.sign x : ℂ) ^ ε.val)) (Ioi 0) :=
      fun x hx ↦ by
        have hx0 : 0 < x := hx
        have hsign : (SignType.sign x : ℂ) = 1 := by rw [sign_pos hx0]; simp
        dsimp only
        rw [abs_of_pos hx0, hsign, one_pow, mul_one, smul_eq_mul, mul_comm]
    exact (mellinConvergent_schwartz_real f hs).congr_fun hcongr measurableSet_Ioi
  have hneg : IntegrableOn
      (fun x : ℝ ↦ f x * (((|x| : ℝ) : ℂ) ^ (s - 1) * (SignType.sign x : ℂ) ^ ε.val)) (Iio 0) := by
    have hneg_Ioi : IntegrableOn
        (fun x : ℝ ↦ (-1 : ℂ) ^ ε.val * ((x : ℂ) ^ (s - 1) • schwartzNegReal f x)) (Ioi 0) :=
      (mellinConvergent_schwartz_real (schwartzNegReal f) hs).const_mul ((-1 : ℂ) ^ ε.val)
    have hcomp : IntegrableOn
        (fun x : ℝ ↦ (-1 : ℂ) ^ ε.val * (((-x : ℝ) : ℂ) ^ (s - 1) • schwartzNegReal f (-x)))
        (Iio 0) := by
      have hpre : Neg.neg ⁻¹' (Ioi (0 : ℝ)) = Iio (0 : ℝ) := by ext x; simp
      rw [← hpre]
      exact (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding |>.mpr hneg_Ioi
    refine hcomp.congr_fun (fun x hx ↦ ?_) measurableSet_Iio
    have hx0 : x < 0 := hx
    have hsign : (SignType.sign x : ℂ) = -1 := by rw [sign_neg hx0]; simp
    simp only [abs_of_neg hx0, hsign, schwartzNegReal_apply, neg_neg, smul_eq_mul]
    ring
  have hunion : IntegrableOn
      (fun x : ℝ ↦ f x * (((|x| : ℝ) : ℂ) ^ (s - 1) * (SignType.sign x : ℂ) ^ ε.val))
      (Iio 0 ∪ Ioi 0) := hneg.union hpos
  have hae : (Iio (0 : ℝ) ∪ Ioi 0 : Set ℝ) =ᵐ[volume] univ := by
    have hcompl : (Iio (0 : ℝ) ∪ Ioi 0)ᶜ = ({0} : Set ℝ) := by
      ext x
      simp only [mem_compl_iff, mem_union, mem_Iio, mem_Ioi, mem_singleton_iff, not_or, not_lt]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩
    rw [ae_eq_univ, hcompl, measure_singleton]
  exact integrableOn_univ.mp (hunion.congr_set_ae hae.symm)

/-- **Mellin decomposition of the real local zeta integral:** for `0 < s.re`, `realLocalZeta f s ε`
equals `mellin f s + (-1) ^ ε.val * mellin (x ↦ f (-x)) s`. -/
theorem realLocalZeta_eq_mellin (f : 𝓢(ℝ, ℂ)) {s : ℂ} (hs : 0 < s.re) (ε : ZMod 2) :
    realLocalZeta f s ε =
      mellin f s + (-1 : ℂ) ^ ε.val *
        mellin (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (ContinuousLinearEquiv.neg ℝ) f) s := by
  have hint := integrable_realLocalZeta_integrand f hs ε
  have hae : (Iio (0 : ℝ) ∪ Ioi 0 : Set ℝ) =ᵐ[volume] univ := by
    have hcompl : (Iio (0 : ℝ) ∪ Ioi 0)ᶜ = ({0} : Set ℝ) := by
      ext x
      simp only [mem_compl_iff, mem_union, mem_Iio, mem_Ioi, mem_singleton_iff, not_or, not_lt]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩
    rw [ae_eq_univ, hcompl, measure_singleton]
  have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi 0) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2
  rw [realLocalZeta_def, ← setIntegral_univ, ← setIntegral_congr_set hae,
    setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn, add_comm]
  congr 1
  · rw [mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := hx
    have hsign : (SignType.sign x : ℂ) = 1 := by rw [sign_pos hx0]; simp
    rw [abs_of_pos hx0, hsign, one_pow, mul_one, smul_eq_mul, mul_comm]
  · rw [mellin, ← integral_const_mul]
    have hpre : Neg.neg ⁻¹' (Ioi (0 : ℝ)) = Iio (0 : ℝ) := by ext x; simp
    have hchg : (∫ x in Iio (0 : ℝ), (-1 : ℂ) ^ ε.val * (((-x : ℝ) : ℂ) ^ (s - 1) •
          schwartzNegReal f (-x))) =
        ∫ y in Ioi (0 : ℝ), (-1 : ℂ) ^ ε.val * ((y : ℂ) ^ (s - 1) • schwartzNegReal f y) := by
      have hc := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding
        (fun y : ℝ ↦ (-1 : ℂ) ^ ε.val * ((y : ℂ) ^ (s - 1) • schwartzNegReal f y)) (Ioi 0)
      simpa only [hpre] using hc
    change _ = ∫ y in Ioi (0 : ℝ), (-1 : ℂ) ^ ε.val * ((y : ℂ) ^ (s - 1) • schwartzNegReal f y)
    rw [← hchg]
    refine setIntegral_congr_fun measurableSet_Iio fun x hx ↦ ?_
    have hx0 : x < 0 := hx
    have hsign : (SignType.sign x : ℂ) = -1 := by rw [sign_neg hx0]; simp
    simp only [abs_of_neg hx0, hsign, schwartzNegReal_apply, neg_neg, smul_eq_mul]
    ring

@[simp]
theorem realLocalZeta_zero (s : ℂ) (ε : ZMod 2) : realLocalZeta 0 s ε = 0 := by
  simp [realLocalZeta_def]

/-- Additivity of `realLocalZeta` on `0 < s.re`. -/
theorem realLocalZeta_add (f g : 𝓢(ℝ, ℂ)) {s : ℂ} (hs : 0 < s.re) (ε : ZMod 2) :
    realLocalZeta (f + g) s ε = realLocalZeta f s ε + realLocalZeta g s ε := by
  simp only [realLocalZeta_def, add_apply, add_mul]
  exact integral_add (integrable_realLocalZeta_integrand f hs ε)
    (integrable_realLocalZeta_integrand g hs ε)

/-- Complex homogeneity of `realLocalZeta`. -/
theorem realLocalZeta_smul (c : ℂ) (f : 𝓢(ℝ, ℂ)) (s : ℂ) (ε : ZMod 2) :
    realLocalZeta (c • f) s ε = c * realLocalZeta f s ε := by
  simp only [realLocalZeta_def, _root_.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

/-- `s ↦ realLocalZeta f s ε` is holomorphic on `{s : ℂ | 0 < s.re}`. -/
theorem differentiableOn_realLocalZeta (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) :
    DifferentiableOn ℂ (fun s ↦ realLocalZeta f s ε) {s : ℂ | 0 < s.re} := by
  have h1 := (differentiableOn_mellin_schwartz f).add
    ((differentiableOn_mellin_schwartz (schwartzNegReal f)).const_mul ((-1 : ℂ) ^ ε.val))
  exact h1.congr fun s hs ↦ realLocalZeta_eq_mellin f hs ε

/-- `s ↦ realLocalZeta f s ε` is continuous on `{s : ℂ | 0 < s.re}`. -/
theorem continuousOn_realLocalZeta (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) :
    ContinuousOn (fun s ↦ realLocalZeta f s ε) {s : ℂ | 0 < s.re} :=
  (differentiableOn_realLocalZeta f ε).continuousOn

/-- For every family `F : ι → 𝓢(ℝ, ℂ)` bounded in all Schwartz seminorms on `B`, the real local
zeta integrals `i ↦ realLocalZeta (F i) · ε` are uniformly vertical-strip Schwartz on every closed
strip `0 < a ≤ Re s ≤ b`. -/
theorem isUniformVerticalStripSchwartzOn_realLocalZeta {ι : Type*} (F : ι → 𝓢(ℝ, ℂ)) (B : Set ι)
    (hB : ∀ k l : ℕ, ∃ M : ℝ, ∀ i ∈ B, SchwartzMap.seminorm ℝ k l (F i) ≤ M)
    (ε : ZMod 2) {a b : ℝ} (ha : 0 < a) :
    IsUniformVerticalStripSchwartzOn (fun i s ↦ realLocalZeta (F i) s ε) B a b := by
  have h1 := isUniformVerticalStripSchwartzOn_mellin_schwartz F B hB (a := a) (b := b) ha
  have h2 := isUniformVerticalStripSchwartzOn_mellin_schwartz (fun i ↦ schwartzNegReal (F i)) B
    (fun k l ↦ by
      obtain ⟨M, hM⟩ := hB k l
      exact ⟨M, fun i hi ↦ by rw [seminorm_schwartzNegReal_eq]; exact hM i hi⟩)
    (a := a) (b := b) ha
  have hsum := h1.add (h2.const_mul ((-1 : ℂ) ^ ε.val))
  intro m
  obtain ⟨C, hC, hbd⟩ := hsum m
  refine ⟨C, hC, fun i hi s hsa hsb ↦ ?_⟩
  dsimp only
  rw [realLocalZeta_eq_mellin (F i) (lt_of_lt_of_le ha hsa) ε]
  exact hbd i hi s hsa hsb

/-- For every Schwartz function `f : 𝓢(ℝ, ℂ)`, `s ↦ realLocalZeta f s ε` has rapid vertical decay
on every closed strip `0 < a ≤ Re s ≤ b`. -/
theorem isVerticalStripSchwartzOn_realLocalZeta (f : 𝓢(ℝ, ℂ)) (ε : ZMod 2) {a b : ℝ}
    (ha : 0 < a) :
    IsVerticalStripSchwartzOn (fun s ↦ realLocalZeta f s ε) a b :=
  (isUniformVerticalStripSchwartzOn_realLocalZeta (fun _ : Unit ↦ f) Set.univ
    (fun k l ↦ ⟨SchwartzMap.seminorm ℝ k l f, fun _ _ ↦ le_rfl⟩) ε ha).apply (Set.mem_univ ())

end RealLocalZeta

/-! ### Part 3: Angular-Average Schwartz Map and Complex Local Tate Zeta Integral -/

section ComplexLocalZeta

/-- Unit circle phase `e(θ) = cos θ + i sin θ`. -/
private def unitPhase (θ : ℝ) : ℂ :=
  (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I

private lemma norm_unitPhase (θ : ℝ) : ‖unitPhase θ‖ = 1 := by
  rw [unitPhase, Complex.norm_def, Complex.normSq_add_mul_I, Real.cos_sq_add_sin_sq, Real.sqrt_one]

private lemma unitPhase_ne_zero (θ : ℝ) : unitPhase θ ≠ 0 := by
  intro h
  have := congrArg norm h
  rw [norm_unitPhase, norm_zero] at this
  exact one_ne_zero this

private lemma norm_unitPhase_zpow (θ : ℝ) (k : ℤ) : ‖unitPhase θ ^ k‖ = 1 := by
  rw [norm_zpow, norm_unitPhase, one_zpow]

private lemma continuous_unitPhase : Continuous unitPhase := by
  unfold unitPhase
  fun_prop

/-- Real-linear ray embedding `r ↦ r * e(θ)` from `ℝ` into `ℂ`. -/
private def rayCLM (θ : ℝ) : ℝ →L[ℝ] ℂ :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (unitPhase θ)

private lemma rayCLM_apply (θ r : ℝ) : rayCLM θ r = (r : ℂ) * unitPhase θ := by
  simp [rayCLM, Complex.real_smul]

private lemma norm_rayCLM_le_one (θ : ℝ) : ‖rayCLM θ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by
    rw [rayCLM_apply, norm_mul, Complex.norm_real, norm_unitPhase, mul_one, one_mul]

private lemma norm_rayCLM_apply (θ r : ℝ) : ‖rayCLM θ r‖ = ‖r‖ := by
  rw [rayCLM_apply, norm_mul, Complex.norm_real, norm_unitPhase, mul_one]

private lemma hasFTaylorSeriesUpToOn_complexRadialAvg (f : 𝓢(ℂ, ℂ)) (k : ℤ) :
    HasFTaylorSeriesUpToOn (⊤ : ℕ∞)
      (fun r : ℝ ↦ ∫ θ in Ioo (-Real.pi) Real.pi, unitPhase θ ^ k • f (rayCLM θ r))
      (fun r i ↦ ∫ θ in Ioo (-Real.pi) Real.pi,
        unitPhase θ ^ k •
          ((iteratedFDeriv ℝ i f (rayCLM θ r)).compContinuousLinearMap (fun _ ↦ rayCLM θ)))
      univ := by
  let μ : Measure ℝ := volume.restrict (Ioo (-Real.pi) Real.pi)
  have hμ_fin : μ univ < ⊤ := by
    simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  let _ : IsFiniteMeasure μ := ⟨hμ_fin⟩
  let p : ℝ → ℝ → FormalMultilinearSeries ℝ ℝ ℂ := fun r θ i ↦
    unitPhase θ ^ k •
      ((iteratedFDeriv ℝ i f (rayCLM θ r)).compContinuousLinearMap (fun _ ↦ rayCLM θ))
  have hsmul_norm (r θ : ℝ) (i : ℕ) : ‖p r θ i‖ ≤ SchwartzMap.seminorm ℝ 0 i f := by
    dsimp only [p]
    rw [norm_smul, norm_unitPhase_zpow, one_mul]
    have h1 := (iteratedFDeriv ℝ i f (rayCLM θ r)).norm_compContinuousLinearMap_le
      (fun _ ↦ rayCLM θ)
    have hprod : (∏ _ : Fin i, ‖rayCLM θ‖) ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) (norm_rayCLM_le_one θ)
    calc ‖(iteratedFDeriv ℝ i f (rayCLM θ r)).compContinuousLinearMap (fun _ ↦ rayCLM θ)‖
        ≤ ‖iteratedFDeriv ℝ i f (rayCLM θ r)‖ * ∏ _ : Fin i, ‖rayCLM θ‖ := h1
      _ ≤ ‖iteratedFDeriv ℝ i f (rayCLM θ r)‖ * 1 :=
          mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ i f (rayCLM θ r)‖ := mul_one _
      _ ≤ SchwartzMap.seminorm ℝ 0 i f := by simpa using f.le_seminorm ℝ 0 i (rayCLM θ r)
  have hp_eq (θ : ℝ) : ∀ r i, p r θ i =
      ftaylorSeries ℝ (fun t : ℝ ↦ unitPhase θ ^ k • f (rayCLM θ t)) r i := by
    intro r i
    have h1 : iteratedFDeriv ℝ i (fun t : ℝ ↦ unitPhase θ ^ k • f (rayCLM θ t)) r =
        unitPhase θ ^ k • iteratedFDeriv ℝ i (fun t : ℝ ↦ f (rayCLM θ t)) r :=
      iteratedFDeriv_const_smul_apply'
        ((((f.smooth ⊤).comp (rayCLM θ).contDiff).of_le (by simp)).contDiffAt)
    have h2 : iteratedFDeriv ℝ i (fun t : ℝ ↦ f (rayCLM θ t)) r =
        (iteratedFDeriv ℝ i f (rayCLM θ r)).compContinuousLinearMap (fun _ ↦ rayCLM θ) :=
      (rayCLM θ).iteratedFDeriv_comp_right (f.smooth ⊤) r (by simp)
    simp only [p, ftaylorSeries, h1, h2]
  have hcont_p (r : ℝ) (i : ℕ) : Continuous (fun θ : ℝ ↦ p r θ i) := by
    have hphase_pow : Continuous (fun θ : ℝ ↦ unitPhase θ ^ k) :=
      continuous_unitPhase.zpow₀ k fun θ ↦ Or.inl (unitPhase_ne_zero θ)
    have hray_cont : Continuous (fun θ : ℝ ↦ rayCLM θ) := by
      change Continuous (fun θ : ℝ ↦
        ContinuousLinearMap.smulRightL ℝ ℝ ℂ (ContinuousLinearMap.id ℝ ℝ) (unitPhase θ))
      exact (ContinuousLinearMap.smulRightL ℝ ℝ ℂ (ContinuousLinearMap.id ℝ ℝ)).continuous.comp
        continuous_unitPhase
    have hderiv_cont : Continuous (fun θ : ℝ ↦ iteratedFDeriv ℝ i f (rayCLM θ r)) :=
      ((f.smooth ⊤).continuous_iteratedFDeriv (m := i) (by simp)).comp
        ((ContinuousLinearMap.apply ℝ ℂ r).continuous.comp hray_cont)
    have hcomp_cont : Continuous (fun θ : ℝ ↦
        (iteratedFDeriv ℝ i f (rayCLM θ r)).compContinuousLinearMap (fun _ ↦ rayCLM θ)) := by
      let M := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
        ℝ (fun _ : Fin i ↦ ℝ) (fun _ : Fin i ↦ ℂ) ℂ
      have h1 : Continuous (fun θ : ℝ ↦ M (fun _ : Fin i ↦ rayCLM θ)) :=
        M.cont.comp (continuous_pi fun _ ↦ hray_cont)
      exact (isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.comp (h1.prodMk hderiv_cont)
    exact hphase_pow.smul hcomp_cont
  exact hasFTaylorSeriesUpToOn_integral_of_le_bound (μ := μ)
    (bound := fun i _ ↦ SchwartzMap.seminorm ℝ 0 i f) isOpen_univ
    (fun r _ i _ ↦ (hcont_p r i).aestronglyMeasurable)
    (Eventually.of_forall fun θ r _ i _ ↦ hsmul_norm r θ i)
    (fun i _ ↦ integrable_const _)
    (Eventually.of_forall fun θ ↦ by
      have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ unitPhase θ ^ k • f (rayCLM θ t)) :=
        (contDiff_const (c := unitPhase θ ^ k)).smul ((f.smooth ⊤).comp (rayCLM θ).contDiff)
      have hts := contDiff_iff_ftaylorSeries.mp hcd |>.hasFTaylorSeriesUpToOn univ
      refine hts.congr_series (fun i _ r _ ↦ ?_)
      exact (hp_eq θ r i).symm)

/-- **Angular-average Schwartz function** attached to `f : 𝓢(ℂ, ℂ)` and angular frequency `k : ℤ`:
`r ↦ ∫ θ in (-π, π), f (r * e^{iθ}) * e^{ikθ}`. -/
def complexRadialAvg (f : 𝓢(ℂ, ℂ)) (k : ℤ) : 𝓢(ℝ, ℂ) where
  toFun r := ∫ θ in Ioo (-Real.pi) Real.pi, unitPhase θ ^ k • f (rayCLM θ r)
  smooth' := contDiffOn_univ.mp (hasFTaylorSeriesUpToOn_complexRadialAvg f k).contDiffOn
  decay' m n := by
    refine ⟨2 * Real.pi * SchwartzMap.seminorm ℝ m n f, fun r ↦ ?_⟩
    have hts := hasFTaylorSeriesUpToOn_complexRadialAvg f k
    have hderiv_eq : iteratedFDeriv ℝ n
        (fun r : ℝ ↦ ∫ θ in Ioo (-Real.pi) Real.pi, unitPhase θ ^ k • f (rayCLM θ r)) r =
        ∫ θ in Ioo (-Real.pi) Real.pi,
          unitPhase θ ^ k •
            ((iteratedFDeriv ℝ n f (rayCLM θ r)).compContinuousLinearMap (fun _ ↦ rayCLM θ)) := by
      have h1 := hts.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := n) (by simp) uniqueDiffOn_univ
        (mem_univ r)
      simpa [iteratedFDerivWithin_univ] using h1.symm
    rw [hderiv_eq]
    have hvol : (volume.real (Ioo (-Real.pi) Real.pi)) = 2 * Real.pi := by
      rw [Measure.real, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
        ENNReal.toReal_ofReal (by positivity)]
    have hpt (θ : ℝ) : ‖r‖ ^ m *
        ‖unitPhase θ ^ k •
          ((iteratedFDeriv ℝ n f (rayCLM θ r)).compContinuousLinearMap (fun _ ↦ rayCLM θ))‖ ≤
        SchwartzMap.seminorm ℝ m n f := by
      rw [norm_smul, norm_unitPhase_zpow, one_mul, ← norm_rayCLM_apply θ r]
      have h1 := (iteratedFDeriv ℝ n f (rayCLM θ r)).norm_compContinuousLinearMap_le
        (fun _ ↦ rayCLM θ)
      have hprod : (∏ _ : Fin n, ‖rayCLM θ‖) ≤ 1 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_one₀ (norm_nonneg _) (norm_rayCLM_le_one θ)
      have h2 : ‖(iteratedFDeriv ℝ n f (rayCLM θ r)).compContinuousLinearMap (fun _ ↦ rayCLM θ)‖ ≤
          ‖iteratedFDeriv ℝ n f (rayCLM θ r)‖ :=
        h1.trans ((mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans_eq (mul_one _))
      exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans
        (f.le_seminorm ℝ m n (rayCLM θ r))
    have hint_le : ‖∫ θ in Ioo (-Real.pi) Real.pi,
        unitPhase θ ^ k •
          ((iteratedFDeriv ℝ n f (rayCLM θ r)).compContinuousLinearMap (fun _ ↦ rayCLM θ))‖ ≤
        ∫ θ in Ioo (-Real.pi) Real.pi,
          ‖unitPhase θ ^ k •
            ((iteratedFDeriv ℝ n f (rayCLM θ r)).compContinuousLinearMap (fun _ ↦ rayCLM θ))‖ :=
      norm_integral_le_integral_norm _
    have hmul_le : ‖r‖ ^ m *
        ‖∫ θ in Ioo (-Real.pi) Real.pi,
          unitPhase θ ^ k •
            ((iteratedFDeriv ℝ n f (rayCLM θ r)).compContinuousLinearMap (fun _ ↦ rayCLM θ))‖ ≤
        ∫ θ in Ioo (-Real.pi) Real.pi, (SchwartzMap.seminorm ℝ m n f : ℝ) := by
      calc ‖r‖ ^ m * _
          ≤ ‖r‖ ^ m * ∫ θ in Ioo (-Real.pi) Real.pi,
              ‖unitPhase θ ^ k •
                ((iteratedFDeriv ℝ n f (rayCLM θ r)).compContinuousLinearMap (fun _ ↦ rayCLM θ))‖ :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = ∫ θ in Ioo (-Real.pi) Real.pi, ‖r‖ ^ m *
              ‖unitPhase θ ^ k •
                ((iteratedFDeriv ℝ n f (rayCLM θ r)).compContinuousLinearMap (fun _ ↦ rayCLM θ))‖ :=
            (integral_const_mul _ _).symm
        _ ≤ ∫ θ in Ioo (-Real.pi) Real.pi, (SchwartzMap.seminorm ℝ m n f : ℝ) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity)
              (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
              (Eventually.of_forall fun θ ↦ hpt θ)
    calc ‖r‖ ^ m * _
        ≤ ∫ θ in Ioo (-Real.pi) Real.pi, (SchwartzMap.seminorm ℝ m n f : ℝ) := hmul_le
      _ = 2 * Real.pi * SchwartzMap.seminorm ℝ m n f := by
          rw [setIntegral_const, smul_eq_mul, hvol]

/-- Evaluation formula for `complexRadialAvg`. -/
theorem complexRadialAvg_apply (f : 𝓢(ℂ, ℂ)) (k : ℤ) (r : ℝ) :
    complexRadialAvg f k r =
      ∫ θ in Ioo (-Real.pi) Real.pi,
        f ((r : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)) *
          ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) ^ k := by
  change ∫ θ in Ioo (-Real.pi) Real.pi, unitPhase θ ^ k • f (rayCLM θ r) = _
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
  rw [smul_eq_mul, mul_comm, rayCLM_apply, unitPhase]

/-- Every Schwartz seminorm of `complexRadialAvg f k` is bounded by `2π` times the corresponding
seminorm of `f`, uniformly in the angular frequency `k : ℤ`. -/
theorem seminorm_complexRadialAvg_le (f : 𝓢(ℂ, ℂ)) (k : ℤ) (m n : ℕ) :
    SchwartzMap.seminorm ℝ m n (complexRadialAvg f k) ≤
      2 * Real.pi * SchwartzMap.seminorm ℝ m n f := by
  refine SchwartzMap.seminorm_le_bound ℝ m n _ (by positivity) fun r ↦ ?_
  have hts := hasFTaylorSeriesUpToOn_complexRadialAvg f k
  have hderiv_eq : iteratedFDeriv ℝ n (complexRadialAvg f k) r =
      ∫ θ in Ioo (-Real.pi) Real.pi,
        unitPhase θ ^ k •
          ((iteratedFDeriv ℝ n f (rayCLM θ r)).compContinuousLinearMap (fun _ ↦ rayCLM θ)) := by
    have h1 := hts.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := n) (by simp) uniqueDiffOn_univ
      (mem_univ r)
    have hfun : (complexRadialAvg f k : ℝ → ℂ) =
        fun t : ℝ ↦ ∫ θ in Ioo (-Real.pi) Real.pi, unitPhase θ ^ k • f (rayCLM θ t) := rfl
    rw [hfun]
    simpa [iteratedFDerivWithin_univ] using h1.symm
  rw [hderiv_eq]
  have hvol : (volume.real (Ioo (-Real.pi) Real.pi)) = 2 * Real.pi := by
    rw [Measure.real, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
      ENNReal.toReal_ofReal (by positivity)]
  have hpt (θ : ℝ) : ‖r‖ ^ m *
      ‖unitPhase θ ^ k •
        ((iteratedFDeriv ℝ n f (rayCLM θ r)).compContinuousLinearMap (fun _ ↦ rayCLM θ))‖ ≤
      SchwartzMap.seminorm ℝ m n f := by
    rw [norm_smul, norm_unitPhase_zpow, one_mul, ← norm_rayCLM_apply θ r]
    have h1 := (iteratedFDeriv ℝ n f (rayCLM θ r)).norm_compContinuousLinearMap_le
      (fun _ ↦ rayCLM θ)
    have hprod : (∏ _ : Fin n, ‖rayCLM θ‖) ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) (norm_rayCLM_le_one θ)
    have h2 : ‖(iteratedFDeriv ℝ n f (rayCLM θ r)).compContinuousLinearMap (fun _ ↦ rayCLM θ)‖ ≤
        ‖iteratedFDeriv ℝ n f (rayCLM θ r)‖ :=
      h1.trans ((mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans_eq (mul_one _))
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (f.le_seminorm ℝ m n (rayCLM θ r))
  calc ‖r‖ ^ m * _
      ≤ ‖r‖ ^ m * ∫ θ in Ioo (-Real.pi) Real.pi,
          ‖unitPhase θ ^ k •
            ((iteratedFDeriv ℝ n f (rayCLM θ r)).compContinuousLinearMap (fun _ ↦ rayCLM θ))‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ = ∫ θ in Ioo (-Real.pi) Real.pi, ‖r‖ ^ m *
          ‖unitPhase θ ^ k •
            ((iteratedFDeriv ℝ n f (rayCLM θ r)).compContinuousLinearMap (fun _ ↦ rayCLM θ))‖ :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ θ in Ioo (-Real.pi) Real.pi, (SchwartzMap.seminorm ℝ m n f : ℝ) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity)
          (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
          (Eventually.of_forall fun θ ↦ hpt θ)
    _ = 2 * Real.pi * SchwartzMap.seminorm ℝ m n f := by
        rw [setIntegral_const, smul_eq_mul, hvol]

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- **Complex local Tate zeta integral** of a Schwartz function `f : 𝓢(ℂ, ℂ)` against the
continuous character `z ↦ ‖z‖^w * (z / ‖z‖)^k` of `ℂˣ` with Euclidean multiplicative Haar
measure `‖z‖⁻² dz`: transparently forwards to the canonical self-dual complex local zeta
integral `TauCeti.IdelicZeta.complexLocalZeta` via
`complexLocalZeta f w k = (2 : ℂ)⁻¹ * TauCeti.IdelicZeta.complexLocalZeta f k (w / 2)`. -/
abbrev complexLocalZeta (f : 𝓢(ℂ, ℂ)) (w : ℂ) (k : ℤ) : ℂ :=
  (2 : ℂ)⁻¹ * TauCeti.IdelicZeta.complexLocalZeta f k (w / 2)

/-- Bridge relating the canonical self-dual complex local zeta integral
`TauCeti.IdelicZeta.complexLocalZeta` to the Euclidean-measure `complexLocalZeta`. -/
theorem tauCeti_complexLocalZeta_eq_two_mul (f : 𝓢(ℂ, ℂ)) (k : ℤ) (s : ℂ) :
    TauCeti.IdelicZeta.complexLocalZeta f k s = 2 * complexLocalZeta f (2 * s) k := by
  have h2 : (2 : ℂ) * s / 2 = s := by ring
  rw [complexLocalZeta, h2, ← mul_assoc]
  norm_num

/-- Integral formula for `complexLocalZeta` with respect to Euclidean Lebesgue measure on `ℂ`. -/
theorem complexLocalZeta_def (f : 𝓢(ℂ, ℂ)) (w : ℂ) (k : ℤ) :
    complexLocalZeta f w k =
      ∫ z : ℂ, f z * ((‖z‖ : ℂ) ^ (w - 2) * (z / (‖z‖ : ℂ)) ^ k) := by
  rw [complexLocalZeta, TauCeti.IdelicZeta.complexLocalZeta_def,
    TauCeti.IdelicZeta.complexHaarAdd_def, integral_smul_measure, ENNReal.toReal_ofNat,
    Complex.real_smul]
  have hcancel :
      (2 : ℂ)⁻¹ * (((2 : ℝ) : ℂ) *
        ∫ z : ℂ, f z * Complex.archimedeanChar (w / 2 - 1) k z) =
      ∫ z : ℂ, f z * Complex.archimedeanChar (w / 2 - 1) k z := by
    norm_num [← mul_assoc]
  rw [hcancel]
  refine integral_congr_ae ?_
  have hae : ({(0 : ℂ)} : Set ℂ)ᶜ ∈ ae (volume : Measure ℂ) := by
    rw [mem_ae_iff, compl_compl, measure_singleton]
  filter_upwards [hae] with z hz
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hsqne : ((‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hpos).ne'
  rw [Complex.archimedeanChar_of_ne_zero _ _ hz]
  congr 2
  rw [Complex.cpow_def_of_ne_zero hsqne, Complex.cpow_def_of_ne_zero hne,
    ← Complex.ofReal_log (sq_nonneg ‖z‖), Real.log_pow,
    ← Complex.ofReal_log (norm_nonneg z)]
  push_cast
  congr 1
  ring

/-- On nonzero complex numbers `z ≠ 0`, the complex local Tate kernel agrees with
`TauCeti.complexUnitsCharacter w k (Units.mk0 z hz) * (‖z‖ ^ 2 : ℂ)⁻¹`. -/
theorem complexLocalZeta_kernel_eq_complexUnitsCharacter (w : ℂ) (k : ℤ) {z : ℂ} (hz : z ≠ 0) :
    (‖z‖ : ℂ) ^ (w - 2) * (z / (‖z‖ : ℂ)) ^ k =
      (TauCeti.complexUnitsCharacter w k (Units.mk0 z hz) : ℂ) * ((‖z‖ : ℂ) ^ 2)⁻¹ := by
  have hzn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hz).ne'
  rw [TauCeti.coe_complexUnitsCharacter_apply, Units.val_mk0, sub_eq_add_neg,
    Complex.cpow_add _ _ hzn, Complex.cpow_neg, Complex.cpow_two]
  ring

private lemma integrableOn_polar_complexLocalZeta (f : 𝓢(ℂ, ℂ)) {w : ℂ} (hw : 0 < w.re) (k : ℤ) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦
        p.1 • (f (Complex.polarCoord.symm p) *
          ((‖Complex.polarCoord.symm p‖ : ℂ) ^ (w - 2) *
            (Complex.polarCoord.symm p / (‖Complex.polarCoord.symm p‖ : ℂ)) ^ k)))
      polarCoord.target := by
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦
        p.1 • (f (Complex.polarCoord.symm p) *
          ((‖Complex.polarCoord.symm p‖ : ℂ) ^ (w - 2) *
            (Complex.polarCoord.symm p / (‖Complex.polarCoord.symm p‖ : ℂ)) ^ k)))
      (volume.restrict polarCoord.target) := by
    have hcont : ContinuousOn
        (fun p : ℝ × ℝ ↦
          p.1 • (f (Complex.polarCoord.symm p) *
            ((‖Complex.polarCoord.symm p‖ : ℂ) ^ (w - 2) *
              (Complex.polarCoord.symm p / (‖Complex.polarCoord.symm p‖ : ℂ)) ^ k)))
        polarCoord.target := by
      have hne : ∀ p ∈ polarCoord.target, (‖Complex.polarCoord.symm p‖ : ℂ) ≠ 0 := fun p hp ↦ by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1]
        exact Complex.ofReal_ne_zero.mpr hp.1.ne'
      have hslit : ∀ p ∈ polarCoord.target, (‖Complex.polarCoord.symm p‖ : ℂ) ∈ slitPlane :=
        fun p hp ↦ by
          rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1]
          exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hp.1))
      have hsymm : Continuous (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) := by
        have hrew : (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) =
            fun p : ℝ × ℝ ↦ (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I) :=
          funext Complex.polarCoord_symm_apply
        rw [hrew]
        fun_prop
      have hnorm : Continuous (fun p : ℝ × ℝ ↦ (‖Complex.polarCoord.symm p‖ : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_norm.comp hsymm)
      refine continuousOn_fst.smul ((f.continuous.comp hsymm).continuousOn.mul ?_)
      refine (hnorm.continuousOn.cpow continuousOn_const hslit).mul ?_
      refine (hsymm.continuousOn.div hnorm.continuousOn hne).zpow₀ k fun p hp ↦ Or.inl ?_
      refine div_ne_zero ?_ (hne p hp)
      intro h0
      have h1 : (‖Complex.polarCoord.symm p‖ : ℂ) = 0 := by
        dsimp only at h0
        rw [h0, norm_zero, Complex.ofReal_zero]
      exact hne p hp h1
    exact hcont.aestronglyMeasurable polarCoord.open_target.measurableSet
  let N : ℕ := ⌈w.re⌉₊ + 2
  have hN : w.re + 1 ≤ (N : ℝ) - 1 := by push_cast [N]; linarith [Nat.le_ceil w.re]
  let gR : ℝ → ℝ := fun r ↦
    if r ≤ 1 then SchwartzMap.seminorm ℝ 0 0 f * r ^ (w.re - 1)
    else SchwartzMap.seminorm ℝ N 0 f * r ^ (-2 : ℝ)
  have hgR_int : IntegrableOn gR (Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn (fun r : ℝ ↦ SchwartzMap.seminorm ℝ 0 0 f * r ^ (w.re - 1))
        (Ioc (0 : ℝ) 1) := by
      have hr : IntegrableOn (fun r : ℝ ↦ r ^ (w.re - 1)) (Ioc (0 : ℝ) 1) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact hr.const_mul _
    have h2 : IntegrableOn (fun r : ℝ ↦ SchwartzMap.seminorm ℝ N 0 f * r ^ (-2 : ℝ))
        (Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) zero_lt_one).const_mul _
    have h1' : IntegrableOn gR (Ioc (0 : ℝ) 1) :=
      h1.congr_fun (fun r hr ↦ by simp [gR, hr.2]) measurableSet_Ioc
    have h2' : IntegrableOn gR (Ioi (1 : ℝ)) :=
      h2.congr_fun (fun r hr ↦ by simp [gR, not_le.mpr hr]) measurableSet_Ioi
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact h1'.union h2'
  have hg_prod : IntegrableOn (fun p : ℝ × ℝ ↦ gR p.1 * (1 : ℝ))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
    have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo (-Real.pi) Real.pi) :=
      integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    have hmul := hgR_int.mul_prod h1
    change Integrable (fun p : ℝ × ℝ ↦ gR p.1 * (1 : ℝ))
      (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi))
    have hres : volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) =
        (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
      rw [Measure.prod_restrict]; rfl
    rw [hres]
    exact hmul
  refine hg_prod.mono' hmeas ?_
  filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet] with p hp
  have hr : 0 < p.1 := hp.1
  have hnorm_symm : ‖Complex.polarCoord.symm p‖ = p.1 := by
    rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
  have hphase_norm : ‖Complex.polarCoord.symm p / (‖Complex.polarCoord.symm p‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), hnorm_symm,
      div_self hr.ne']
  rw [norm_smul, Real.norm_of_nonneg hr.le, norm_mul, norm_mul, norm_zpow, hphase_norm, one_zpow,
    mul_one, hnorm_symm, Complex.norm_cpow_eq_rpow_re_of_pos hr, sub_re, re_ofNat, mul_one]
  have hrpow : p.1 * (‖f (Complex.polarCoord.symm p)‖ * p.1 ^ (w.re - 2)) =
      ‖f (Complex.polarCoord.symm p)‖ * p.1 ^ (w.re - 1) := by
    have h1 : p.1 * p.1 ^ (w.re - 2) = p.1 ^ (w.re - 1) := by
      have h2 := (Real.rpow_add hr 1 (w.re - 2)).symm
      rw [Real.rpow_one] at h2
      rw [h2]
      congr 1; ring
    calc p.1 * (‖f (Complex.polarCoord.symm p)‖ * p.1 ^ (w.re - 2))
        = ‖f (Complex.polarCoord.symm p)‖ * (p.1 * p.1 ^ (w.re - 2)) := by ring
      _ = ‖f (Complex.polarCoord.symm p)‖ * p.1 ^ (w.re - 1) := by rw [h1]
  rw [hrpow]
  dsimp only [gR]
  split_ifs with hr1
  · exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ f _)
      (Real.rpow_nonneg hr.le _)
  · push Not at hr1
    have hsem := SchwartzMap.norm_pow_mul_le_seminorm ℝ f N (Complex.polarCoord.symm p)
    rw [hnorm_symm] at hsem
    have hpow_eq : p.1 ^ (w.re - 1) = p.1 ^ N * p.1 ^ (w.re - 1 - (N : ℝ)) := by
      rw [← Real.rpow_natCast p.1 N, ← Real.rpow_add hr]
      congr 1; ring
    have hsplit : ‖f (Complex.polarCoord.symm p)‖ * p.1 ^ (w.re - 1) =
        (p.1 ^ N * ‖f (Complex.polarCoord.symm p)‖) * p.1 ^ (w.re - 1 - (N : ℝ)) := by
      rw [hpow_eq]; ring
    rw [hsplit]
    exact mul_le_mul hsem (Real.rpow_le_rpow_of_exponent_le hr1.le (by linarith))
      (Real.rpow_nonneg hr.le _) (apply_nonneg _ _)

/-- **Polar-coordinate Mellin identity for the complex local zeta integral:** for `0 < w.re`,
`complexLocalZeta f w k = mellin (complexRadialAvg f k) w`. -/
theorem complexLocalZeta_eq_mellin (f : 𝓢(ℂ, ℂ)) {w : ℂ} (hw : 0 < w.re) (k : ℤ) :
    complexLocalZeta f w k = mellin (complexRadialAvg f k) w := by
  rw [complexLocalZeta_def, ← Complex.integral_comp_polarCoord_symm]
  have hint := integrableOn_polar_complexLocalZeta f hw k
  have hprod : volume.restrict polarCoord.target =
      (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
    rw [Measure.prod_restrict]
    rfl
  rw [hprod, integral_prod _ (by rwa [← hprod]), mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr0 : 0 < r := hr
  rw [complexRadialAvg_apply, smul_eq_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
  have hsymm : Complex.polarCoord.symm (r, θ) = (r : ℂ) * unitPhase θ := by
    rw [Complex.polarCoord_symm_apply, unitPhase]
  have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
    rw [Complex.norm_polarCoord_symm, abs_of_pos hr0]
  have hdiv : Complex.polarCoord.symm (r, θ) / (‖Complex.polarCoord.symm (r, θ)‖ : ℂ) =
      unitPhase θ := by
    rw [hnorm, hsymm, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr0.ne')]
  have hpow : (r : ℂ) * (r : ℂ) ^ (w - 2) = (r : ℂ) ^ (w - 1) := by
    have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    have h2 := (Complex.cpow_add 1 (w - 2) hrne).symm
    rw [Complex.cpow_one] at h2
    rw [h2]
    congr 1; ring
  rw [Complex.real_smul, hdiv, hnorm, hsymm, unitPhase]
  linear_combination f ((r : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I)) *
    ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) ^ k * hpow

@[simp]
theorem complexLocalZeta_zero (w : ℂ) (k : ℤ) : complexLocalZeta 0 w k = 0 := by
  simp [complexLocalZeta_def]

/-- `w ↦ complexLocalZeta f w k` is holomorphic on `{w : ℂ | 0 < w.re}`. -/
theorem differentiableOn_complexLocalZeta (f : 𝓢(ℂ, ℂ)) (k : ℤ) :
    DifferentiableOn ℂ (fun w ↦ complexLocalZeta f w k) {w : ℂ | 0 < w.re} :=
  (differentiableOn_mellin_schwartz (complexRadialAvg f k)).congr fun _ hw ↦
    complexLocalZeta_eq_mellin f hw k

/-- `w ↦ complexLocalZeta f w k` is continuous on `{w : ℂ | 0 < w.re}`. -/
theorem continuousOn_complexLocalZeta (f : 𝓢(ℂ, ℂ)) (k : ℤ) :
    ContinuousOn (fun w ↦ complexLocalZeta f w k) {w : ℂ | 0 < w.re} :=
  (differentiableOn_complexLocalZeta f k).continuousOn

/-- For every family `F : ι → 𝓢(ℂ, ℂ)` bounded in all Schwartz seminorms on `B`, the complex local
zeta integrals `i ↦ complexLocalZeta (F i) · k` are uniformly vertical-strip Schwartz on every
closed strip `0 < a ≤ Re w ≤ b`. -/
theorem isUniformVerticalStripSchwartzOn_complexLocalZeta {ι : Type*} (F : ι → 𝓢(ℂ, ℂ))
    (B : Set ι) (hB : ∀ m n : ℕ, ∃ M : ℝ, ∀ i ∈ B, SchwartzMap.seminorm ℝ m n (F i) ≤ M)
    (k : ℤ) {a b : ℝ} (ha : 0 < a) :
    IsUniformVerticalStripSchwartzOn (fun i w ↦ complexLocalZeta (F i) w k) B a b := by
  have hrad := isUniformVerticalStripSchwartzOn_mellin_schwartz
    (fun i ↦ complexRadialAvg (F i) k) B
    (fun m n ↦ by
      obtain ⟨M, hM⟩ := hB m n
      exact ⟨2 * Real.pi * max M 0, fun i hi ↦
        (seminorm_complexRadialAvg_le (F i) k m n).trans
          (mul_le_mul_of_nonneg_left ((hM i hi).trans (le_max_left _ _)) (by positivity))⟩)
    (a := a) (b := b) ha
  intro m
  obtain ⟨C, hC, hbd⟩ := hrad m
  refine ⟨C, hC, fun i hi w hwa hwb ↦ ?_⟩
  dsimp only
  rw [complexLocalZeta_eq_mellin (F i) (lt_of_lt_of_le ha hwa) k]
  exact hbd i hi w hwa hwb

/-- For every Schwartz function `f : 𝓢(ℂ, ℂ)`, `w ↦ complexLocalZeta f w k` has rapid vertical
decay on every closed strip `0 < a ≤ Re w ≤ b`. -/
theorem isVerticalStripSchwartzOn_complexLocalZeta (f : 𝓢(ℂ, ℂ)) (k : ℤ) {a b : ℝ} (ha : 0 < a) :
    IsVerticalStripSchwartzOn (fun w ↦ complexLocalZeta f w k) a b :=
  (isUniformVerticalStripSchwartzOn_complexLocalZeta (fun _ : Unit ↦ f) Set.univ
    (fun m n ↦ ⟨SchwartzMap.seminorm ℝ m n f, fun _ _ ↦ le_rfl⟩) k ha).apply (Set.mem_univ ())

end ComplexLocalZeta

/-! ### Part 4: Infinite-Adele Schwartz Pure Tensors and Archimedean Zeta Integral -/

section ArchimedeanPureTensor

/-- An **archimedean Schwartz pure tensor** on the infinite adele ring `𝔸_{K, ∞} ≃ ℝ^{r₁} × ℂ^{r₂}`
of a number field `K`: a Schwartz function on `ℝ` at each real place and a Schwartz function on
`ℂ` at each complex place. -/
structure ArchimedeanSchwartzPureTensor (K : Type*) [Field K] [NumberField K] where
  /-- Local Schwartz component at each real place of `K`. -/
  realComp : (w : {w : InfinitePlace K // w.IsReal}) → 𝓢(ℝ, ℂ)
  /-- Local Schwartz component at each complex place of `K`. -/
  complexComp : (w : {w : InfinitePlace K // w.IsComplex}) → 𝓢(ℂ, ℂ)

namespace ArchimedeanSchwartzPureTensor

variable {K : Type*} [Field K] [NumberField K]

@[ext]
theorem ext {f g : ArchimedeanSchwartzPureTensor K}
    (hr : ∀ w, f.realComp w = g.realComp w) (hc : ∀ w, f.complexComp w = g.complexComp w) :
    f = g := by
  cases f; cases g; congr 1
  · exact funext hr
  · exact funext hc

variable (K) in
/-- The standard archimedean Gaussian pure tensor with `x ↦ exp(-‖x‖²)` at every infinite place of
`K`. -/
def gaussian : ArchimedeanSchwartzPureTensor K where
  realComp _ := SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)
  complexComp _ := SchwartzMap.gaussian (V := ℂ) (b := (1 : ℂ)) (by norm_num)

instance : Inhabited (ArchimedeanSchwartzPureTensor K) := ⟨gaussian K⟩

@[simp]
theorem gaussian_realComp (w : {w : InfinitePlace K // w.IsReal}) :
    (gaussian K).realComp w = SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num) := by
  rfl

@[simp]
theorem gaussian_complexComp (w : {w : InfinitePlace K // w.IsComplex}) :
    (gaussian K).complexComp w = SchwartzMap.gaussian (V := ℂ) (b := (1 : ℂ)) (by norm_num) := by
  rfl

end ArchimedeanSchwartzPureTensor

variable {K : Type*} [Field K] [NumberField K]

/-- A family `F : ι → ArchimedeanSchwartzPureTensor K` is **Schwartz-bounded** on `B : Set ι` when
every Schwartz seminorm of every real and complex component is uniformly bounded over `i ∈ B`. -/
def IsArchimedeanSchwartzBounded {ι : Type*} (F : ι → ArchimedeanSchwartzPureTensor K)
    (B : Set ι) : Prop :=
  (∀ (w : {w : InfinitePlace K // w.IsReal}) (k l : ℕ),
    ∃ M : ℝ, ∀ i ∈ B, SchwartzMap.seminorm ℝ k l ((F i).realComp w) ≤ M) ∧
  (∀ (w : {w : InfinitePlace K // w.IsComplex}) (k l : ℕ),
    ∃ M : ℝ, ∀ i ∈ B, SchwartzMap.seminorm ℝ k l ((F i).complexComp w) ≤ M)

/-- Every singleton family of archimedean Schwartz pure tensors is Schwartz-bounded. -/
theorem isArchimedeanSchwartzBounded_const (f : ArchimedeanSchwartzPureTensor K) {ι : Type*}
    (B : Set ι) :
    IsArchimedeanSchwartzBounded (fun _ : ι ↦ f) B :=
  ⟨fun w k l ↦ ⟨SchwartzMap.seminorm ℝ k l (f.realComp w), fun _ _ ↦ le_rfl⟩,
    fun w k l ↦ ⟨SchwartzMap.seminorm ℝ k l (f.complexComp w), fun _ _ ↦ le_rfl⟩⟩

private instance instFintypeIsReal : Fintype {w : InfinitePlace K // w.IsReal} :=
  Subtype.fintype (fun w : InfinitePlace K ↦ w.IsReal)

private instance instFintypeIsComplex : Fintype {w : InfinitePlace K // w.IsComplex} :=
  Subtype.fintype (fun w : InfinitePlace K ↦ w.IsComplex)

/-- **Infinite-adele (archimedean) Tate zeta integral** of an archimedean Schwartz pure tensor `f`
against a Hecke character `χ`, given by the product of local Tate integrals across all real and
complex places of `K`. -/
def archZetaIntegral (f : ArchimedeanSchwartzPureTensor K) (χ : HeckeCharacter K) : ℂ :=
  (∏ w : {w : InfinitePlace K // w.IsReal},
    realLocalZeta (f.realComp w) (χ.infinityType.realExponent w) (χ.infinityType.realParity w)) *
  (∏ w : {w : InfinitePlace K // w.IsComplex},
    complexLocalZeta (f.complexComp w) (χ.infinityType.complexExponent w)
      (χ.infinityType.complexAngularFrequency w))

/-- Definitional formula for `archZetaIntegral`. -/
theorem archZetaIntegral_def (f : ArchimedeanSchwartzPureTensor K) (χ : HeckeCharacter K) :
    archZetaIntegral f χ =
      (∏ w : {w : InfinitePlace K // w.IsReal},
        realLocalZeta (f.realComp w) (χ.infinityType.realExponent w)
          (χ.infinityType.realParity w)) *
      (∏ w : {w : InfinitePlace K // w.IsComplex},
        complexLocalZeta (f.complexComp w) (χ.infinityType.complexExponent w)
          (χ.infinityType.complexAngularFrequency w)) := by
  rfl

/-- Evaluation of `archZetaIntegral` along the connected-component parametrization
`componentParam χ s`: each real exponent shifts by `+ s` and each complex exponent shifts by
`+ 2 * s`, while real parities and complex angular frequencies are unchanged. -/
theorem archZetaIntegral_componentParam (f : ArchimedeanSchwartzPureTensor K)
    (χ : HeckeCharacter K) (s : ℂ) :
    archZetaIntegral f (componentParam χ s) =
      (∏ w : {w : InfinitePlace K // w.IsReal},
        realLocalZeta (f.realComp w) (χ.infinityType.realExponent w + s)
          (χ.infinityType.realParity w)) *
      (∏ w : {w : InfinitePlace K // w.IsComplex},
        complexLocalZeta (f.complexComp w) (χ.infinityType.complexExponent w + 2 * s)
          (χ.infinityType.complexAngularFrequency w)) := by
  simp only [archZetaIntegral_def, componentParam_def, HeckeCharacter.infinityType_mul,
    HeckeCharacter.infinityType_normPow, ContinuousInfinityType.add_realExponent,
    ContinuousInfinityType.add_realParity, ContinuousInfinityType.add_complexExponent,
    ContinuousInfinityType.add_complexAngularFrequency, add_zero]
  rfl

private lemma realExponent_eq_I_mul_im {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (w : {w : InfinitePlace K // w.IsReal}) :
    χ.infinityType.realExponent w = Complex.I * ((χ.infinityType.realExponent w).im : ℂ) := by
  have hre : (χ.infinityType.realExponent w).re = 0 := by
    rw [HeckeCharacter.re_realExponent_infinityType, hχ]
  apply Complex.ext
  · simp only [hre, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self]
  · simp

private lemma complexExponent_eq_I_mul_im {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (w : {w : InfinitePlace K // w.IsComplex}) :
    χ.infinityType.complexExponent w = Complex.I * ((χ.infinityType.complexExponent w).im : ℂ) := by
  have hre : (χ.infinityType.complexExponent w).re = 0 := by
    rw [HeckeCharacter.re_complexExponent_infinityType, hχ, mul_zero]
  apply Complex.ext
  · simp only [hre, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self]
  · simp

/-- For a unitary Hecke character `χ` (`χ.shift = 0`), `s ↦ archZetaIntegral f (componentParam χ s)`
is holomorphic on `{s : ℂ | 0 < s.re}`. -/
theorem differentiableOn_archZetaIntegral_componentParam (f : ArchimedeanSchwartzPureTensor K)
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) :
    DifferentiableOn ℂ (fun s ↦ archZetaIntegral f (componentParam χ s)) {s : ℂ | 0 < s.re} := by
  simp_rw [archZetaIntegral_componentParam]
  refine (DifferentiableOn.fun_finsetProd fun w _ ↦ ?_).mul
    (DifferentiableOn.fun_finsetProd fun w _ ↦ ?_)
  · refine (differentiableOn_realLocalZeta (f.realComp w) (χ.infinityType.realParity w)).comp
      (differentiableOn_const _ |>.add differentiableOn_id) fun s hs ↦ ?_
    change 0 < (χ.infinityType.realExponent w + s).re
    rw [add_re, HeckeCharacter.re_realExponent_infinityType, hχ, zero_add]
    exact hs
  · refine (differentiableOn_complexLocalZeta (f.complexComp w)
        (χ.infinityType.complexAngularFrequency w)).comp
      (differentiableOn_const _ |>.add (differentiableOn_id.const_mul 2)) fun s hs ↦ ?_
    change 0 < (χ.infinityType.complexExponent w + 2 * s).re
    rw [add_re, HeckeCharacter.re_complexExponent_infinityType, hχ, mul_zero, zero_add]
    have h2 : (2 * s).re = 2 * s.re := by simp
    rw [h2]
    exact mul_pos two_pos hs

/-- For a unitary Hecke character `χ`, `s ↦ archZetaIntegral f (componentParam χ s)` is continuous
on `{s : ℂ | 0 < s.re}`. -/
theorem continuousOn_archZetaIntegral_componentParam (f : ArchimedeanSchwartzPureTensor K)
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) :
    ContinuousOn (fun s ↦ archZetaIntegral f (componentParam χ s)) {s : ℂ | 0 < s.re} :=
  (differentiableOn_archZetaIntegral_componentParam f hχ).continuousOn

/-- For a unitary Hecke character `χ`, `t ↦ archZetaIntegral f (componentParam χ (1 + I * t))` is
continuous on `ℝ`. -/
theorem continuous_archZetaIntegral_componentParam_one_line (f : ArchimedeanSchwartzPureTensor K)
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) :
    Continuous (fun t : ℝ ↦ archZetaIntegral f (componentParam χ (1 + I * (t : ℂ)))) :=
  (continuousOn_archZetaIntegral_componentParam f hχ).comp_continuous (by fun_prop) fun _ ↦ by
    simp

private lemma isUniformVerticalStripSchwartzOn_realPlaceFactor {ι : Type*}
    {F : ι → ArchimedeanSchwartzPureTensor K} {B : Set ι} (hB : IsArchimedeanSchwartzBounded F B)
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (w : {w : InfinitePlace K // w.IsReal})
    {a b : ℝ} (ha : 0 < a) :
    IsUniformVerticalStripSchwartzOn
      (fun i s ↦ realLocalZeta ((F i).realComp w) (χ.infinityType.realExponent w + s)
        (χ.infinityType.realParity w))
      B a b := by
  have h1 := (isUniformVerticalStripSchwartzOn_realLocalZeta (fun i ↦ (F i).realComp w) B
    (hB.1 w) (χ.infinityType.realParity w) (a := a) (b := b) ha).comp_add_I_mul
    (χ.infinityType.realExponent w).im
  have heq : ∀ i s, realLocalZeta ((F i).realComp w) (χ.infinityType.realExponent w + s)
      (χ.infinityType.realParity w) =
      realLocalZeta ((F i).realComp w) (s + I * ((χ.infinityType.realExponent w).im : ℂ))
        (χ.infinityType.realParity w) := fun i s ↦ by
    conv_lhs => rw [realExponent_eq_I_mul_im hχ w, add_comm]
  intro m
  obtain ⟨C, hC, hbd⟩ := h1 m
  refine ⟨C, hC, fun i hi s ha hb ↦ ?_⟩
  dsimp only
  rw [heq]
  exact hbd i hi s ha hb

private lemma isUniformVerticalStripSchwartzOn_complexPlaceFactor {ι : Type*}
    {F : ι → ArchimedeanSchwartzPureTensor K} {B : Set ι} (hB : IsArchimedeanSchwartzBounded F B)
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (w : {w : InfinitePlace K // w.IsComplex})
    {a b : ℝ} (ha : 0 < a) :
    IsUniformVerticalStripSchwartzOn
      (fun i s ↦ complexLocalZeta ((F i).complexComp w) (χ.infinityType.complexExponent w + 2 * s)
        (χ.infinityType.complexAngularFrequency w))
      B a b := by
  have h1 := ((isUniformVerticalStripSchwartzOn_complexLocalZeta (fun i ↦ (F i).complexComp w) B
    (hB.2 w) (χ.infinityType.complexAngularFrequency w) (a := 2 * a) (b := 2 * b)
    (mul_pos two_pos ha)).comp_add_I_mul (χ.infinityType.complexExponent w).im).comp_ofReal_mul
    (a := a) (b := b) two_pos
  have heq : ∀ i s, complexLocalZeta ((F i).complexComp w)
      (χ.infinityType.complexExponent w + 2 * s) (χ.infinityType.complexAngularFrequency w) =
      complexLocalZeta ((F i).complexComp w)
        (((2 : ℝ) : ℂ) * s + I * ((χ.infinityType.complexExponent w).im : ℂ))
        (χ.infinityType.complexAngularFrequency w) := fun i s ↦ by
    conv_lhs => rw [complexExponent_eq_I_mul_im hχ w, add_comm]
    norm_num
  intro m
  obtain ⟨C, hC, hbd⟩ := h1 m
  refine ⟨C, hC, fun i hi s ha hb ↦ ?_⟩
  dsimp only
  rw [heq]
  exact hbd i hi s ha hb

private lemma exists_uniformBound_finsetProd {ι α : Type*} {B : Set ι} {a b : ℝ}
    (S : Finset α) {G : α → ι → ℂ → ℂ}
    (hG : ∀ x ∈ S, ∃ M : ℝ, 0 ≤ M ∧ ∀ i ∈ B, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖G x i s‖ ≤ M) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i ∈ B, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖∏ x ∈ S, G x i s‖ ≤ M := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, zero_le_one, fun _ _ _ _ _ ↦ by simp⟩
  | insert x S hx ih =>
    obtain ⟨Mx, hMx, hbdx⟩ := hG x (Finset.mem_insert_self x S)
    obtain ⟨MS, hMS, hbdS⟩ := ih fun y hy ↦ hG y (Finset.mem_insert_of_mem hy)
    refine ⟨Mx * MS, mul_nonneg hMx hMS, fun i hi s ha hb ↦ ?_⟩
    rw [Finset.prod_insert hx, norm_mul]
    exact mul_le_mul (hbdx i hi s ha hb) (hbdS i hi s ha hb) (norm_nonneg _) hMx

/-- **Uniform vertical-strip Schwartz decay of the infinite-adele Tate zeta integral:** for every
number field `K`, every unitary Hecke character `χ` (`χ.shift = 0`), every Schwartz-bounded family
`F : ι → ArchimedeanSchwartzPureTensor K` on `B : Set ι`, and every closed vertical strip
`0 < a ≤ Re s ≤ b`, the family `i ↦ (s ↦ archZetaIntegral (F i) (componentParam χ s))` is uniformly
vertical-strip Schwartz on `a ≤ Re s ≤ b`. -/
theorem isUniformVerticalStripSchwartzOn_archZetaIntegral_componentParam {ι : Type*}
    {F : ι → ArchimedeanSchwartzPureTensor K} {B : Set ι} (hB : IsArchimedeanSchwartzBounded F B)
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) {a b : ℝ} (ha : 0 < a) :
    IsUniformVerticalStripSchwartzOn
      (fun i s ↦ archZetaIntegral (F i) (componentParam χ s)) B a b := by
  simp_rw [archZetaIntegral_componentParam]
  have hreal_bd (S : Finset {w : InfinitePlace K // w.IsReal}) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ i ∈ B, ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
        ‖∏ w ∈ S, realLocalZeta ((F i).realComp w) (χ.infinityType.realExponent w + s)
          (χ.infinityType.realParity w)‖ ≤ M :=
    exists_uniformBound_finsetProd S fun w _ ↦
      (isUniformVerticalStripSchwartzOn_realPlaceFactor hB hχ w ha).exists_uniformBound
  have hcomplex_bd (S : Finset {w : InfinitePlace K // w.IsComplex}) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ i ∈ B, ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
        ‖∏ w ∈ S, complexLocalZeta ((F i).complexComp w) (χ.infinityType.complexExponent w + 2 * s)
          (χ.infinityType.complexAngularFrequency w)‖ ≤ M :=
    exists_uniformBound_finsetProd S fun w _ ↦
      (isUniformVerticalStripSchwartzOn_complexPlaceFactor hB hχ w ha).exists_uniformBound
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  rcases w₀.isReal_or_isComplex with hw₀ | hw₀
  · let w₀' : {w : InfinitePlace K // w.IsReal} := ⟨w₀, hw₀⟩
    have hsplit : ∀ i s,
        (∏ w : {w : InfinitePlace K // w.IsReal},
          realLocalZeta ((F i).realComp w) (χ.infinityType.realExponent w + s)
            (χ.infinityType.realParity w)) *
        (∏ w : {w : InfinitePlace K // w.IsComplex},
          complexLocalZeta ((F i).complexComp w) (χ.infinityType.complexExponent w + 2 * s)
            (χ.infinityType.complexAngularFrequency w)) =
        realLocalZeta ((F i).realComp w₀') (χ.infinityType.realExponent w₀' + s)
          (χ.infinityType.realParity w₀') *
        ((∏ w ∈ Finset.univ.erase w₀',
          realLocalZeta ((F i).realComp w) (χ.infinityType.realExponent w + s)
            (χ.infinityType.realParity w)) *
        (∏ w : {w : InfinitePlace K // w.IsComplex},
          complexLocalZeta ((F i).complexComp w) (χ.infinityType.complexExponent w + 2 * s)
            (χ.infinityType.complexAngularFrequency w))) := fun i s ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀'), mul_assoc]
    simp_rw [hsplit]
    obtain ⟨M₁, hM₁, hb₁⟩ := hreal_bd (Finset.univ.erase w₀')
    obtain ⟨M₂, hM₂, hb₂⟩ := hcomplex_bd Finset.univ
    exact (isUniformVerticalStripSchwartzOn_realPlaceFactor hB hχ w₀' ha).mul_uniformBound
      ⟨M₁ * M₂, mul_nonneg hM₁ hM₂, fun i hi s hsa hsb ↦ by
        rw [norm_mul]
        exact mul_le_mul (hb₁ i hi s hsa hsb) (hb₂ i hi s hsa hsb) (norm_nonneg _) hM₁⟩
  · let w₀' : {w : InfinitePlace K // w.IsComplex} := ⟨w₀, hw₀⟩
    have hsplit : ∀ i s,
        (∏ w : {w : InfinitePlace K // w.IsReal},
          realLocalZeta ((F i).realComp w) (χ.infinityType.realExponent w + s)
            (χ.infinityType.realParity w)) *
        (∏ w : {w : InfinitePlace K // w.IsComplex},
          complexLocalZeta ((F i).complexComp w) (χ.infinityType.complexExponent w + 2 * s)
            (χ.infinityType.complexAngularFrequency w)) =
        complexLocalZeta ((F i).complexComp w₀') (χ.infinityType.complexExponent w₀' + 2 * s)
          (χ.infinityType.complexAngularFrequency w₀') *
        ((∏ w : {w : InfinitePlace K // w.IsReal},
          realLocalZeta ((F i).realComp w) (χ.infinityType.realExponent w + s)
            (χ.infinityType.realParity w)) *
        (∏ w ∈ Finset.univ.erase w₀',
          complexLocalZeta ((F i).complexComp w) (χ.infinityType.complexExponent w + 2 * s)
            (χ.infinityType.complexAngularFrequency w))) := fun i s ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀'), mul_left_comm]
    simp_rw [hsplit]
    obtain ⟨M₁, hM₁, hb₁⟩ := hreal_bd Finset.univ
    obtain ⟨M₂, hM₂, hb₂⟩ := hcomplex_bd (Finset.univ.erase w₀')
    exact (isUniformVerticalStripSchwartzOn_complexPlaceFactor hB hχ w₀' ha).mul_uniformBound
      ⟨M₁ * M₂, mul_nonneg hM₁ hM₂, fun i hi s hsa hsb ↦ by
        rw [norm_mul]
        exact mul_le_mul (hb₁ i hi s hsa hsb) (hb₂ i hi s hsa hsb) (norm_nonneg _) hM₁⟩

/-- **Vertical-strip Schwartz decay of the infinite-adele Tate zeta integral:** for every fixed
archimedean Schwartz pure tensor `f`, unitary Hecke character `χ`, and strip `0 < a ≤ Re s ≤ b`,
`s ↦ archZetaIntegral f (componentParam χ s)` has rapid vertical decay on `a ≤ Re s ≤ b`. -/
theorem isVerticalStripSchwartzOn_archZetaIntegral_componentParam
    (f : ArchimedeanSchwartzPureTensor K) {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    {a b : ℝ} (ha : 0 < a) :
    IsVerticalStripSchwartzOn (fun s ↦ archZetaIntegral f (componentParam χ s)) a b :=
  (isUniformVerticalStripSchwartzOn_archZetaIntegral_componentParam
    (isArchimedeanSchwartzBounded_const f (Set.univ : Set Unit)) hχ ha).apply (Set.mem_univ ())

end ArchimedeanPureTensor

/-! ### Part 5: Concrete Gaussian Witnesses -/

section ConcreteWitnesses

/-- Concrete real Gaussian witness: at `s = 1`, `ε = 0`, `realLocalZeta (gaussian 1) 1 0 = √π`. -/
theorem realLocalZeta_gaussian_one_zero :
    realLocalZeta (SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)) 1 0 =
      (√Real.pi : ℂ) := by
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)
  have hneg : schwartzNegReal g = g := by
    ext x
    simp [schwartzNegReal_apply, g]
  have hm1 : mellin g 1 = ((√Real.pi / 2 : ℝ) : ℂ) := by
    rw [mellin, show (fun t : ℝ ↦ (t : ℂ) ^ ((1 : ℂ) - 1) • g t) =
        fun t : ℝ ↦ ((Real.exp (-1 * t ^ 2) : ℝ) : ℂ) from funext fun t ↦ by
      simp only [g, sub_self, Complex.cpow_zero, one_smul, SchwartzMap.gaussian_apply,
        Real.norm_eq_abs, neg_mul, one_mul, Complex.ofReal_exp, Complex.ofReal_neg,
        ← Complex.ofReal_pow, sq_abs],
      integral_complex_ofReal, integral_gaussian_Ioi 1]
    simp
  have h := realLocalZeta_eq_mellin g (s := 1) (by simp) 0
  change realLocalZeta g 1 0 =
      mellin g 1 + (-1 : ℂ) ^ (0 : ZMod 2).val * mellin (schwartzNegReal g) 1 at h
  rw [h, hneg, hm1]
  simp only [ZMod.val_zero, pow_zero, one_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

/-- Concrete real odd-parity Gaussian witness: since the Gaussian is even, its odd real local zeta
integral vanishes identically on `{s : ℂ | 0 < s.re}`. -/
theorem realLocalZeta_gaussian_odd {s : ℂ} (hs : 0 < s.re) :
    realLocalZeta (SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)) s 1 = 0 := by
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)
  have hneg : schwartzNegReal g = g := by
    ext x
    simp [schwartzNegReal_apply, g]
  have h := realLocalZeta_eq_mellin g hs 1
  change realLocalZeta g s 1 =
      mellin g s + (-1 : ℂ) ^ (1 : ZMod 2).val * mellin (schwartzNegReal g) s at h
  rw [h, hneg]
  norm_num [ZMod.val_one]

/-- Concrete complex Gaussian witness: at `w = 2`, `k = 0`,
`complexLocalZeta (gaussian 1) 2 0 = π`. -/
theorem complexLocalZeta_gaussian_two_zero :
    complexLocalZeta (SchwartzMap.gaussian (V := ℂ) (b := (1 : ℂ)) (by norm_num)) 2 0 =
      (Real.pi : ℂ) := by
  let g : 𝓢(ℂ, ℂ) := SchwartzMap.gaussian (V := ℂ) (b := (1 : ℂ)) (by norm_num)
  rw [complexLocalZeta_eq_mellin g (by norm_num : (0 : ℝ) < (2 : ℂ).re) 0, mellin]
  have hrad (r : ℝ) : complexRadialAvg g 0 r = ((2 * Real.pi * Real.exp (-r ^ 2) : ℝ) : ℂ) := by
    rw [complexRadialAvg_apply]
    have hcongr : EqOn
        (fun θ : ℝ ↦
          g ((r : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I)) *
            ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) ^ (0 : ℤ))
        (fun _ ↦ ((Real.exp (-r ^ 2) : ℝ) : ℂ)) (Ioo (-Real.pi) Real.pi) := fun θ _ ↦ by
      simp only [zpow_zero, mul_one, g, SchwartzMap.gaussian_apply, neg_mul, one_mul,
        norm_mul, Complex.norm_real]
      have hph : ‖(Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I‖ = 1 := norm_unitPhase θ
      rw [hph, mul_one, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs, Complex.ofReal_exp,
        Complex.ofReal_neg]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const, Measure.real,
      Real.volume_Ioo, sub_neg_eq_add, ← two_mul, ENNReal.toReal_ofReal (by positivity),
      Complex.real_smul]
    push_cast
    ring
  have hrew : EqOn (fun r : ℝ ↦ (r : ℂ) ^ ((2 : ℂ) - 1) • complexRadialAvg g 0 r)
      (fun r : ℝ ↦ ((2 * Real.pi * (r * Real.exp (-r ^ 2)) : ℝ) : ℂ)) (Ioi 0) := fun r _ ↦ by
    dsimp only
    rw [hrad r, show (2 : ℂ) - 1 = 1 by norm_num, Complex.cpow_one, smul_eq_mul]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_complex_ofReal, integral_const_mul]
  have hr_int : ∫ r in Ioi (0 : ℝ), r * Real.exp (-r ^ 2) = 1 / 2 := by
    have hderiv : ∀ r ∈ Ioi (0 : ℝ),
        HasDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-x ^ 2)) (r * Real.exp (-r ^ 2)) r :=
      fun r _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2) (-(2 * r)) r := by
          simpa [Pi.neg_def] using (hasDerivAt_pow 2 r).neg
        have h2 := ((Real.hasDerivAt_exp _).comp r h1).const_mul (-(1 / 2 : ℝ))
        exact h2.congr_deriv (by ring)
    have hcont : ContinuousWithinAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-x ^ 2)) (Ici 0) 0 := by
      have hc : ContinuousAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-x ^ 2)) 0 := by fun_prop
      exact hc.continuousWithinAt
    have hlimTop : Tendsto (fun x : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-x ^ 2)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun x : ℝ ↦ -x ^ 2) atTop atBot :=
        Filter.tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul (-(1 / 2 : ℝ))
    have hint : IntegrableOn (fun r : ℝ ↦ r * Real.exp (-r ^ 2)) (Ioi 0) := by
      have hle : ∀ r ∈ Ioi (0 : ℝ), ‖r * Real.exp (-r ^ 2)‖ ≤ Real.exp (-(1 / 2 : ℝ) * r ^ 2) :=
        fun r hr ↦ by
          have hr0 : 0 < r := hr
          rw [Real.norm_of_nonneg (mul_nonneg hr0.le (Real.exp_pos _).le)]
          have hexp : r ≤ Real.exp ((1 / 2 : ℝ) * r ^ 2) := by
            have h1 : (1 / 2 : ℝ) * r ^ 2 + 1 ≤ Real.exp ((1 / 2 : ℝ) * r ^ 2) := by
              linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * r ^ 2)]
            nlinarith [sq_nonneg (r - 1)]
          calc r * Real.exp (-r ^ 2)
              ≤ Real.exp ((1 / 2 : ℝ) * r ^ 2) * Real.exp (-r ^ 2) :=
                mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
            _ = Real.exp (-(1 / 2 : ℝ) * r ^ 2) := by rw [← Real.exp_add]; congr 1; ring
      exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn.mono'
        (by fun_prop : Continuous fun r : ℝ ↦ r * Real.exp (-r ^ 2)).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioi hle)
    rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlimTop]
    norm_num
  rw [hr_int]
  push_cast
  ring

/-- Concrete non-vacuity witness on `ℚ`: the archimedean Gaussian pure tensor evaluates at
`‖·‖ ^ 1` to `√π ≠ 0`. -/
theorem archZetaIntegral_gaussian_rat_one :
    archZetaIntegral (ArchimedeanSchwartzPureTensor.gaussian ℚ) (HeckeCharacter.normPow ℚ 1) =
      (√Real.pi : ℂ) ∧
    archZetaIntegral (ArchimedeanSchwartzPureTensor.gaussian ℚ)
        (HeckeCharacter.normPow ℚ 1) ≠ 0 := by
  have hreal_uniq : Unique {w : InfinitePlace ℚ // w.IsReal} :=
    { default := ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩
      uniq := fun ⟨w, _⟩ ↦ Subtype.ext (Subsingleton.elim w Rat.infinitePlace) }
  have hcomplex_empty : IsEmpty {w : InfinitePlace ℚ // w.IsComplex} :=
    ⟨fun ⟨w, hw⟩ ↦ by
      rw [Subsingleton.elim w Rat.infinitePlace] at hw
      exact (InfinitePlace.not_isReal_iff_isComplex.mpr hw) Rat.isReal_infinitePlace⟩
  have hval : archZetaIntegral (ArchimedeanSchwartzPureTensor.gaussian ℚ)
      (HeckeCharacter.normPow ℚ 1) = (√Real.pi : ℂ) := by
    rw [archZetaIntegral_def,
      Finset.prod_eq_one (fun w _ ↦ (hcomplex_empty.false w).elim),
      mul_one, @Fintype.prod_unique _ _ _ _ hreal_uniq]
    simp only [ArchimedeanSchwartzPureTensor.gaussian_realComp,
      HeckeCharacter.infinityType_normPow, Pi.zero_apply]
    exact realLocalZeta_gaussian_one_zero
  refine ⟨hval, ?_⟩
  rw [hval, Complex.ofReal_ne_zero]
  exact (Real.sqrt_pos.mpr Real.pi_pos).ne'

/-- Concrete vertical-strip Schwartz witness on `ℚ`: the archimedean Gaussian zeta factor on `ℚ`
is vertical-strip Schwartz on `1 / 2 ≤ Re s ≤ 2`. -/
theorem isVerticalStripSchwartzOn_archZetaIntegral_gaussian_rat :
    IsVerticalStripSchwartzOn
      (fun s ↦ archZetaIntegral (ArchimedeanSchwartzPureTensor.gaussian ℚ)
        (HeckeCharacter.normPow ℚ s))
      (1 / 2) 2 := by
  have h := isVerticalStripSchwartzOn_archZetaIntegral_componentParam
    (ArchimedeanSchwartzPureTensor.gaussian ℚ) (χ := (1 : HeckeCharacter ℚ))
    HeckeCharacter.shift_one (a := 1 / 2) (b := 2) (by norm_num)
  simpa [componentParam_def] using h

end ConcreteWitnesses

end IdelicZeta
