module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Real Laplace Transform and Weighted $L^1$ Causal Convolution

This module develops the weighted $L^1(0, \infty)$ integrability theory
(`MeasureTheory.HasFiniteRealLaplaceTransform`) and causal convolution
(`MeasureTheory.realCausalConv`) for the canonical unilateral real Laplace transform
`LaplaceTransform.realLaplaceTransform` on $(0, \infty)$, under standard Lean axioms.

## Main declarations

- `MeasureTheory.HasFiniteRealLaplaceTransform`: weighted $L^1(0, \infty)$ integrability predicate
  for $s \mapsto f(s) e^{-\lambda s}$.
- `MeasureTheory.HasFiniteRealLaplaceTransform.mono_param`,
  `MeasureTheory.HasFiniteRealLaplaceTransform.add`,
  `MeasureTheory.HasFiniteRealLaplaceTransform.sub`,
  `MeasureTheory.HasFiniteRealLaplaceTransform.const_mul`,
  `MeasureTheory.HasFiniteRealLaplaceTransform.abs`,
  `MeasureTheory.hasFiniteRealLaplaceTransform_const`,
  `MeasureTheory.hasFiniteRealLaplaceTransform_of_bound`: structural and growth criteria for
  weighted $L^1$ Laplace integrability.
- `MeasureTheory.realLaplaceTransform_const_mul`, `MeasureTheory.realLaplaceTransform_add`,
  `MeasureTheory.realLaplaceTransform_sub`, `MeasureTheory.realLaplaceTransform_const`,
  `MeasureTheory.realLaplaceTransform_nonneg`, `MeasureTheory.realLaplaceTransform_mono`,
  `MeasureTheory.abs_realLaplaceTransform_le`: algebraic, order, and norm bounds for
  `LaplaceTransform.realLaplaceTransform`.
- `MeasureTheory.realCausalConv`: causal convolution
  $(f * g)(t) = \int_0^t f(t - s) g(s)\,ds$.
- `MeasureTheory.hasFiniteRealLaplaceTransform_realCausalConv`,
  `MeasureTheory.realLaplaceTransform_realCausalConv`: weighted $L^1$ stability and the
  convolution theorem
  $\mathcal{L}[f * g](\lambda) = \mathcal{L}[f](\lambda)\,\mathcal{L}[g](\lambda)$.
- `MeasureTheory.hasFiniteRealLaplaceTransform_integral`,
  `MeasureTheory.realLaplaceTransform_integral_eq`: Laplace transform of the cumulative integral
  $t \mapsto \int_0^t f(s)\,ds$.
- `MeasureTheory.tendsto_realLaplaceTransform_atTop`,
  `MeasureTheory.realLaplaceTransform_antitoneOn`,
  `MeasureTheory.continuousOn_realCausalConv`: asymptotic vanishing, monotonicity for nonnegative
  signals, and continuity of causal convolution on $[0, \infty)$.
- `MeasureTheory.hasFiniteRealLaplaceTransform_one_one`,
  `MeasureTheory.realLaplaceTransform_one_one`, `MeasureTheory.realCausalConv_one_one`,
  `MeasureTheory.not_hasFiniteRealLaplaceTransform_exp_sq`: positive and negative carrier witnesses.
-/

public section

namespace MeasureTheory

open Filter Set LaplaceTransform
open scoped Topology ENNReal

section Definitions

/-- Weighted $L^1$ integrability predicate asserting that $s \mapsto f(s) e^{-\lambda s}$ is
Lebesgue integrable on $(0, \infty)$. -/
def HasFiniteRealLaplaceTransform (f : ℝ → ℝ) (lam : ℝ) : Prop :=
  IntegrableOn (fun s ↦ f s * Real.exp (-lam * s)) (Set.Ioi (0 : ℝ)) volume

/-- Function-level unfolding identity for `MeasureTheory.HasFiniteRealLaplaceTransform`. -/
theorem hasFiniteRealLaplaceTransform_def :
    HasFiniteRealLaplaceTransform =
      fun f lam ↦ IntegrableOn (fun s ↦ f s * Real.exp (-lam * s)) (Set.Ioi (0 : ℝ)) volume := by
  rfl

/-- Characterization of `MeasureTheory.HasFiniteRealLaplaceTransform` as integrability on
$(0, \infty)$. -/
@[simp]
theorem hasFiniteRealLaplaceTransform_iff (f : ℝ → ℝ) (lam : ℝ) :
    HasFiniteRealLaplaceTransform f lam ↔
      IntegrableOn (fun s ↦ f s * Real.exp (-lam * s)) (Set.Ioi (0 : ℝ)) volume :=
  Iff.rfl

/-- The causal convolution $(f * g)(t) = \int_0^t f(t - s) g(s)\,ds$ of two real functions. -/
noncomputable def realCausalConv (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, f (t - s) * g s

/-- Function-level unfolding identity for `MeasureTheory.realCausalConv`. -/
theorem realCausalConv_def (f g : ℝ → ℝ) :
    realCausalConv f g = fun t ↦ ∫ s in (0 : ℝ)..t, f (t - s) * g s := by
  rfl

/-- Pointwise unfolding identity for `MeasureTheory.realCausalConv`. -/
theorem realCausalConv_apply (f g : ℝ → ℝ) (t : ℝ) :
    realCausalConv f g t = ∫ s in (0 : ℝ)..t, f (t - s) * g s := by
  rfl

end Definitions

section WeightedL1API

/-- Monotonicity of weighted $L^1$ Laplace integrability in the exponential decay parameter:
if $f$ has a finite Laplace transform at $\lambda_1$ and $\lambda_1 \le \lambda_2$, then $f$ has a
finite Laplace transform at $\lambda_2$. -/
theorem HasFiniteRealLaplaceTransform.mono_param {f : ℝ → ℝ} {lam₁ lam₂ : ℝ}
    (h : HasFiniteRealLaplaceTransform f lam₁) (hle : lam₁ ≤ lam₂) :
    HasFiniteRealLaplaceTransform f lam₂ := by
  rw [hasFiniteRealLaplaceTransform_iff] at h ⊢
  have hmeas : AEStronglyMeasurable (fun s ↦ f s * Real.exp (-lam₂ * s))
      (volume.restrict (Ioi 0)) := by
    have heq : (fun s ↦ f s * Real.exp (-lam₂ * s)) =
        fun s ↦ (f s * Real.exp (-lam₁ * s)) * Real.exp (-(lam₂ - lam₁) * s) := by
      ext s
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [heq]
    exact h.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
  refine h.norm.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hs])) (abs_nonneg (f s))

/-- Weighted $L^1$ Laplace integrability is closed under pointwise addition. -/
theorem HasFiniteRealLaplaceTransform.add {f g : ℝ → ℝ} {lam : ℝ}
    (hf : HasFiniteRealLaplaceTransform f lam) (hg : HasFiniteRealLaplaceTransform g lam) :
    HasFiniteRealLaplaceTransform (fun s ↦ f s + g s) lam := by
  rw [hasFiniteRealLaplaceTransform_iff] at hf hg ⊢
  have heq : (fun s ↦ (f s + g s) * Real.exp (-lam * s)) =
      fun s ↦ f s * Real.exp (-lam * s) + g s * Real.exp (-lam * s) := by
    ext s; ring
  rw [heq]
  exact hf.add hg

/-- Weighted $L^1$ Laplace integrability is closed under pointwise subtraction. -/
theorem HasFiniteRealLaplaceTransform.sub {f g : ℝ → ℝ} {lam : ℝ}
    (hf : HasFiniteRealLaplaceTransform f lam) (hg : HasFiniteRealLaplaceTransform g lam) :
    HasFiniteRealLaplaceTransform (fun s ↦ f s - g s) lam := by
  rw [hasFiniteRealLaplaceTransform_iff] at hf hg ⊢
  have heq : (fun s ↦ (f s - g s) * Real.exp (-lam * s)) =
      fun s ↦ f s * Real.exp (-lam * s) - g s * Real.exp (-lam * s) := by
    ext s; ring
  rw [heq]
  exact hf.sub hg

/-- Weighted $L^1$ Laplace integrability is closed under scalar multiplication. -/
theorem HasFiniteRealLaplaceTransform.const_mul {f : ℝ → ℝ} {lam : ℝ}
    (hf : HasFiniteRealLaplaceTransform f lam) (c : ℝ) :
    HasFiniteRealLaplaceTransform (fun s ↦ c * f s) lam := by
  rw [hasFiniteRealLaplaceTransform_iff] at hf ⊢
  have heq : (fun s ↦ c * f s * Real.exp (-lam * s)) =
      fun s ↦ c * (f s * Real.exp (-lam * s)) := by
    ext s; ring
  rw [heq]
  exact hf.const_mul c

/-- Weighted $L^1$ Laplace integrability is preserved by taking absolute values. -/
theorem HasFiniteRealLaplaceTransform.abs {f : ℝ → ℝ} {lam : ℝ}
    (hf : HasFiniteRealLaplaceTransform f lam) :
    HasFiniteRealLaplaceTransform (fun s ↦ |f s|) lam := by
  rw [hasFiniteRealLaplaceTransform_iff] at hf ⊢
  have heq : (fun s ↦ |f s| * Real.exp (-lam * s)) =
      fun s ↦ ‖f s * Real.exp (-lam * s)‖ := by
    ext s
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [heq]
  exact hf.norm

/-- Every constant function has a finite real Laplace transform at any parameter $\lambda > 0$. -/
theorem hasFiniteRealLaplaceTransform_const (c : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    HasFiniteRealLaplaceTransform (fun _ ↦ c) lam := by
  rw [hasFiniteRealLaplaceTransform_iff]
  have hexp : IntegrableOn (fun s ↦ Real.exp (-lam * s)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  exact hexp.const_mul c

/-- Exponential growth criterion: an a.e. strongly measurable function satisfying
$|f(s)| \le C e^{a s}$ on $(0, \infty)$ has a finite real Laplace transform at every
$\lambda > a$. -/
theorem hasFiniteRealLaplaceTransform_of_bound {f : ℝ → ℝ} {C a lam : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)))
    (hbound : ∀ s > 0, |f s| ≤ C * Real.exp (a * s)) (hlt : a < lam) :
    HasFiniteRealLaplaceTransform f lam := by
  rw [hasFiniteRealLaplaceTransform_iff]
  have hdom : IntegrableOn (fun s ↦ C * Real.exp (-(lam - a) * s)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul C
  refine hdom.mono' (hf_meas.mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |f s| * Real.exp (-lam * s)
    _ ≤ (C * Real.exp (a * s)) * Real.exp (-lam * s) :=
      mul_le_mul_of_nonneg_right (hbound s (mem_Ioi.mp hs)) (Real.exp_pos _).le
    _ = C * Real.exp (-(lam - a) * s) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

end WeightedL1API

section BasicLaplaceAPI

/-- Scalar homogeneity of `LaplaceTransform.realLaplaceTransform`. -/
theorem realLaplaceTransform_const_mul (c : ℝ) (f : ℝ → ℝ) (lam : ℝ) :
    realLaplaceTransform (fun s ↦ c * f s) lam = c * realLaplaceTransform f lam := by
  rw [realLaplaceTransform_def, realLaplaceTransform_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  ring

private lemma integrableOn_exp_mul {f : ℝ → ℝ} {lam : ℝ}
    (hf : HasFiniteRealLaplaceTransform f lam) :
    IntegrableOn (fun s ↦ Real.exp (-lam * s) * f s) (Ioi 0) volume :=
  hf.congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi

/-- Additivity of `LaplaceTransform.realLaplaceTransform` on weighted $L^1$ functions. -/
theorem realLaplaceTransform_add {f g : ℝ → ℝ} {lam : ℝ}
    (hf : HasFiniteRealLaplaceTransform f lam) (hg : HasFiniteRealLaplaceTransform g lam) :
    realLaplaceTransform (fun s ↦ f s + g s) lam =
      realLaplaceTransform f lam + realLaplaceTransform g lam := by
  rw [realLaplaceTransform_def, realLaplaceTransform_def, realLaplaceTransform_def,
    ← integral_add (integrableOn_exp_mul hf) (integrableOn_exp_mul hg)]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  ring

/-- Subtraction rule for `LaplaceTransform.realLaplaceTransform` on weighted $L^1$ functions. -/
theorem realLaplaceTransform_sub {f g : ℝ → ℝ} {lam : ℝ}
    (hf : HasFiniteRealLaplaceTransform f lam) (hg : HasFiniteRealLaplaceTransform g lam) :
    realLaplaceTransform (fun s ↦ f s - g s) lam =
      realLaplaceTransform f lam - realLaplaceTransform g lam := by
  rw [realLaplaceTransform_def, realLaplaceTransform_def, realLaplaceTransform_def,
    ← integral_sub (integrableOn_exp_mul hf) (integrableOn_exp_mul hg)]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  ring

/-- The real Laplace transform of a constant function $c$ at $\lambda > 0$ equals $c / \lambda$. -/
theorem realLaplaceTransform_const (c : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    realLaplaceTransform (fun _ ↦ c) lam = c / lam := by
  rw [realLaplaceTransform_def]
  have heq : (fun t : ℝ ↦ Real.exp (-lam * t) * c) = fun t ↦ c * Real.exp (-lam * t) := by
    ext t; ring
  rw [heq, integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
  simp [div_eq_mul_inv]

/-- Nonnegativity of `LaplaceTransform.realLaplaceTransform` for functions nonnegative on
$(0, \infty)$. -/
theorem realLaplaceTransform_nonneg {f : ℝ → ℝ} {lam : ℝ} (hf : ∀ s > 0, 0 ≤ f s) :
    0 ≤ realLaplaceTransform f lam := by
  rw [realLaplaceTransform_def]
  exact setIntegral_nonneg measurableSet_Ioi fun s hs ↦
    mul_nonneg (Real.exp_pos _).le (hf s (mem_Ioi.mp hs))

/-- Monotonicity of `LaplaceTransform.realLaplaceTransform` under pointwise ordering on
$(0, \infty)$. -/
theorem realLaplaceTransform_mono {f g : ℝ → ℝ} {lam : ℝ}
    (hf : HasFiniteRealLaplaceTransform f lam) (hg : HasFiniteRealLaplaceTransform g lam)
    (hfg : ∀ s > 0, f s ≤ g s) :
    realLaplaceTransform f lam ≤ realLaplaceTransform g lam := by
  rw [realLaplaceTransform_def, realLaplaceTransform_def]
  exact setIntegral_mono_on (integrableOn_exp_mul hf) (integrableOn_exp_mul hg) measurableSet_Ioi
    fun s hs ↦ mul_le_mul_of_nonneg_left (hfg s (mem_Ioi.mp hs)) (Real.exp_pos _).le

/-- Triangle inequality for `LaplaceTransform.realLaplaceTransform`:
$|\mathcal{L}[f](\lambda)| \le \mathcal{L}[|f|](\lambda)$. -/
theorem abs_realLaplaceTransform_le (f : ℝ → ℝ) (lam : ℝ) :
    |realLaplaceTransform f lam| ≤ realLaplaceTransform (fun s ↦ |f s|) lam := by
  rw [realLaplaceTransform_def, realLaplaceTransform_def]
  refine (abs_integral_le_integral_abs (f := fun s ↦ Real.exp (-lam * s) * f s)).trans_eq ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]

end BasicLaplaceAPI

section CausalConvolutionAPI

/-- Causal convolution with the zero function on the left vanishes identically. -/
@[simp]
theorem realCausalConv_zero_left (g : ℝ → ℝ) (t : ℝ) : realCausalConv 0 g t = 0 := by
  rw [realCausalConv_apply]
  simp

/-- Causal convolution with the zero function on the right vanishes identically. -/
@[simp]
theorem realCausalConv_zero_right (f : ℝ → ℝ) (t : ℝ) : realCausalConv f 0 t = 0 := by
  rw [realCausalConv_apply]
  simp

/-- Causal convolution evaluated at $t = 0$ vanishes. -/
@[simp]
theorem realCausalConv_at_zero (f g : ℝ → ℝ) : realCausalConv f g 0 = 0 := by
  rw [realCausalConv_apply, intervalIntegral.integral_same]

/-- Commutativity of causal convolution via the substitution $s \mapsto t - s$. -/
theorem realCausalConv_comm (f g : ℝ → ℝ) (t : ℝ) :
    realCausalConv f g t = realCausalConv g f t := by
  rw [realCausalConv_apply, realCausalConv_apply]
  have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t)
    (fun s ↦ f s * g (t - s)) t
  have hsimp : (∫ s in (0 : ℝ)..t, f (t - s) * g (t - (t - s))) =
      ∫ s in (0 : ℝ)..t, f (t - s) * g s :=
    intervalIntegral.integral_congr fun s _ ↦ by rw [sub_sub_cancel]
  rw [← hsimp, hsub]
  simp only [sub_self, sub_zero]
  exact intervalIntegral.integral_congr fun s _ ↦ mul_comm (f s) (g (t - s))

/-- Nonnegativity of causal convolution at $t \ge 0$ for functions nonnegative on $[0, t]$. -/
theorem realCausalConv_nonneg {f g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ s ∈ Set.Icc 0 t, 0 ≤ f s) (hg : ∀ s ∈ Set.Icc 0 t, 0 ≤ g s) :
    0 ≤ realCausalConv f g t := by
  rw [realCausalConv_apply]
  exact intervalIntegral.integral_nonneg ht fun s hs ↦
    mul_nonneg (hf (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩) (hg s hs)

end CausalConvolutionAPI

section AnalyticTheorems

private lemma map_sub_left_volume_eq_self (t : ℝ) :
    Measure.map (fun u : ℝ ↦ t - u) volume = volume := by
  have hcomp : (fun u : ℝ ↦ t - u) = (fun x : ℝ ↦ t + x) ∘ Neg.neg := by
    ext u; simp [sub_eq_add_neg]
  rw [hcomp, ← Measure.map_map (by fun_prop : Measurable fun x : ℝ ↦ t + x) measurable_neg,
    Measure.map_neg_eq_self volume]
  exact map_add_left_eq_self volume t

private lemma ae_sub_left_mem_of_ae_restrict {s : Set ℝ} (hs : MeasurableSet s)
    {g g₁ : ℝ → ℝ} (hg : g =ᵐ[volume.restrict s] g₁) (t : ℝ) :
    ∀ᵐ u ∂volume, t - u ∈ s → g (t - u) = g₁ (t - u) := by
  have hg_null : volume {x : ℝ | ¬ (x ∈ s → g x = g₁ x)} = 0 := by
    rw [← ae_iff]; exact (ae_restrict_iff' hs).mp hg
  obtain ⟨N, hN_sub, hN_meas, hN_vol⟩ := exists_measurable_superset_of_null hg_null
  have hmeas_sub : Measurable (fun u : ℝ ↦ t - u) := by fun_prop
  have hpre : volume ((fun u : ℝ ↦ t - u) ⁻¹' N) = 0 := by
    rw [← Measure.map_apply hmeas_sub hN_meas, map_sub_left_volume_eq_self t, hN_vol]
  have hnotN : ∀ᵐ u ∂volume, u ∉ (fun u : ℝ ↦ t - u) ⁻¹' N := by
    simp only [ae_iff, not_not]; exact hpre
  filter_upwards [hnotN] with u huN hmem
  by_contra hne
  exact huN (hN_sub fun h ↦ hne (h hmem))

private lemma lintegral_Ioi_ite_sub_eq {a : ℝ} (ha : 0 ≤ a) (φ : ℝ → ℝ≥0∞)
    (hφ : Measurable φ) :
    (∫⁻ t in Ioi (0 : ℝ), if a < t then φ (t - a) else 0) = ∫⁻ s in Ioi (0 : ℝ), φ s := by
  let Φ : ℝ → ℝ≥0∞ := (Ioi (0 : ℝ)).indicator φ
  have hΦ_sub : Measurable (fun t : ℝ ↦ Φ (t - a)) :=
    (hφ.indicator measurableSet_Ioi).comp (by fun_prop)
  have h_ind : ∀ t : ℝ,
      (Ioi (0 : ℝ)).indicator (fun t ↦ if a < t then φ (t - a) else 0) t = Φ (t - a) := fun t ↦ by
    by_cases hat : a < t
    · simp [Φ, ha.trans_lt hat, sub_pos.mpr hat, hat]
    · have hta0 : t - a ∉ Ioi (0 : ℝ) := by rw [mem_Ioi, not_lt]; linarith [not_lt.mp hat]
      simp [Φ, hat, hta0]
  rw [← lintegral_indicator measurableSet_Ioi]
  simp_rw [h_ind]
  have htrans : (∫⁻ t : ℝ, Φ (t - a) ∂volume) = ∫⁻ s : ℝ, Φ s ∂volume := by
    conv_lhs => rw [← map_add_left_eq_self volume a]
    rw [lintegral_map hΦ_sub (by fun_prop)]
    exact lintegral_congr fun s ↦ by rw [add_sub_cancel_left]
  exact htrans.trans (lintegral_indicator measurableSet_Ioi φ)

private lemma integral_Ioi_ite_sub_eq {a : ℝ} (ha : 0 ≤ a) (φ : ℝ → ℝ) (hφ : Measurable φ) :
    (∫ t in Ioi (0 : ℝ), if a < t then φ (t - a) else 0) = ∫ s in Ioi (0 : ℝ), φ s := by
  let Φ : ℝ → ℝ := (Ioi (0 : ℝ)).indicator φ
  have hΦ_sub : Measurable (fun t : ℝ ↦ Φ (t - a)) :=
    (hφ.indicator measurableSet_Ioi).comp (by fun_prop)
  have h_ind : ∀ t : ℝ,
      (Ioi (0 : ℝ)).indicator (fun t ↦ if a < t then φ (t - a) else 0) t = Φ (t - a) := fun t ↦ by
    by_cases hat : a < t
    · simp [Φ, ha.trans_lt hat, sub_pos.mpr hat, hat]
    · have hta0 : t - a ∉ Ioi (0 : ℝ) := by rw [mem_Ioi, not_lt]; linarith [not_lt.mp hat]
      simp [Φ, hat, hta0]
  rw [← integral_indicator measurableSet_Ioi]
  simp_rw [h_ind]
  have htrans : (∫ t : ℝ, Φ (t - a) ∂volume) = ∫ s : ℝ, Φ s ∂volume := by
    conv_lhs => rw [← map_add_left_eq_self volume a]
    rw [integral_map (by fun_prop : Measurable fun x : ℝ ↦ a + x).aemeasurable
      hΦ_sub.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun s ↦ by dsimp only; rw [add_sub_cancel_left])
  exact htrans.trans (integral_indicator measurableSet_Ioi)

private lemma aestronglyMeasurable_of_hasFiniteRealLaplaceTransform {f : ℝ → ℝ} {lam : ℝ}
    (hf : HasFiniteRealLaplaceTransform f lam) :
    AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by
  have heq : f = fun s ↦ (f s * Real.exp (-lam * s)) * Real.exp (lam * s) := by
    ext s
    rw [mul_assoc, ← Real.exp_add]
    simp
  rw [heq]
  exact hf.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))

private lemma realCausalConv_congr_ae_Ioi {f f₁ g g₁ : ℝ → ℝ}
    (hf : f =ᵐ[volume.restrict (Ioi 0)] f₁) (hg : g =ᵐ[volume.restrict (Ioi 0)] g₁)
    {t : ℝ} (ht : 0 < t) :
    realCausalConv f g t = realCausalConv f₁ g₁ t := by
  rw [realCausalConv_apply, realCausalConv_apply]
  refine intervalIntegral.integral_congr_ae ?_
  have hg_ae : ∀ᵐ u ∂volume, u ∈ Ioi (0 : ℝ) → g u = g₁ u :=
    (ae_restrict_iff' measurableSet_Ioi).mp hg
  filter_upwards [hg_ae, ae_sub_left_mem_of_ae_restrict measurableSet_Ioi hf t,
    Ioo_ae_eq_Ioc] with u hgu hfu hIoo hu_mem
  rw [uIoc_of_le ht.le] at hu_mem
  have hu_Ioo : u ∈ Ioo (0 : ℝ) t := hIoo.mpr hu_mem
  rw [hfu (sub_pos.mpr hu_Ioo.2), hgu hu_Ioo.1]

private lemma realLaplaceTransform_realCausalConv_aux {f g : ℝ → ℝ} {lam : ℝ}
    (hf : HasFiniteRealLaplaceTransform f lam) (hg : HasFiniteRealLaplaceTransform g lam) :
    HasFiniteRealLaplaceTransform (realCausalConv f g) lam ∧
      realLaplaceTransform (realCausalConv f g) lam =
        realLaplaceTransform f lam * realLaplaceTransform g lam := by
  have hf_meas := aestronglyMeasurable_of_hasFiniteRealLaplaceTransform hf
  have hg_meas := aestronglyMeasurable_of_hasFiniteRealLaplaceTransform hg
  let f₁ : ℝ → ℝ := hf_meas.mk f
  let g₁ : ℝ → ℝ := hg_meas.mk g
  let F : ℝ → ℝ := fun s ↦ f₁ s * Real.exp (-lam * s)
  let G : ℝ → ℝ := fun u ↦ g₁ u * Real.exp (-lam * u)
  have hF_meas : Measurable F :=
    hf_meas.stronglyMeasurable_mk.measurable.mul
      (by fun_prop : Continuous fun s ↦ Real.exp (-lam * s)).measurable
  have hG_meas : Measurable G :=
    hg_meas.stronglyMeasurable_mk.measurable.mul
      (by fun_prop : Continuous fun u ↦ Real.exp (-lam * u)).measurable
  have hF_int : IntegrableOn F (Ioi 0) volume :=
    hf.congr (hf_meas.ae_eq_mk.mono fun s hs ↦ by
      change f s * Real.exp (-lam * s) = f₁ s * Real.exp (-lam * s); rw [hs])
  have hG_int : IntegrableOn G (Ioi 0) volume :=
    hg.congr (hg_meas.ae_eq_mk.mono fun u hu ↦ by
      change g u * Real.exp (-lam * u) = g₁ u * Real.exp (-lam * u); rw [hu])
  let K : ℝ × ℝ → ℝ := fun q ↦ if q.2 < q.1 then F (q.1 - q.2) * G q.2 else 0
  have hK_meas : Measurable K :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      ((hF_meas.comp (measurable_fst.sub measurable_snd)).mul (hG_meas.comp measurable_snd))
      measurable_const
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hK_int : Integrable K (μ.prod μ) := by
    refine ⟨hK_meas.aestronglyMeasurable, ?_⟩
    change (∫⁻ q : ℝ × ℝ, ‖K q‖ₑ ∂(μ.prod μ)) < ⊤
    rw [lintegral_prod_symm _ hK_meas.eNorm.aemeasurable]
    have hinner : ∀ u ∈ Ioi (0 : ℝ),
        (∫⁻ t : ℝ, ‖K (t, u)‖ₑ ∂μ) = (∫⁻ s : ℝ, ‖F s‖ₑ ∂μ) * ‖G u‖ₑ := fun u hu ↦ by
      have h_eq : (∫⁻ t : ℝ, ‖K (t, u)‖ₑ ∂μ) =
          ∫⁻ t in Ioi (0 : ℝ), if u < t then ‖F (t - u)‖ₑ * ‖G u‖ₑ else 0 :=
        lintegral_congr fun t ↦ by by_cases hut : u < t <;> simp [K, hut, eNorm_mul]
      rw [h_eq, lintegral_Ioi_ite_sub_eq (mem_Ioi.mp hu).le _ (hF_meas.eNorm.mul_const _)]
      exact lintegral_mul_const _ hF_meas.eNorm
    have hcongr : (fun u : ℝ ↦ ∫⁻ t : ℝ, ‖K (t, u)‖ₑ ∂μ) =ᵐ[μ]
        fun u : ℝ ↦ (∫⁻ s : ℝ, ‖F s‖ₑ ∂μ) * ‖G u‖ₑ :=
      (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hinner)
    rw [lintegral_congr_ae hcongr, lintegral_const_mul _ hG_meas.eNorm]
    exact ENNReal.mul_lt_top hF_int.hasFiniteIntegral hG_int.hasFiniteIntegral
  have h_row : ∀ t ∈ Ioi (0 : ℝ), (∫ u : ℝ, K (t, u) ∂μ) =
      realCausalConv f g t * Real.exp (-lam * t) := fun t ht ↦ by
    have ht_pos : 0 < t := mem_Ioi.mp ht
    rw [realCausalConv_congr_ae_Ioi hf_meas.ae_eq_mk hg_meas.ae_eq_mk ht_pos,
      realCausalConv_apply, ← intervalIntegral.integral_mul_const,
      intervalIntegral.integral_of_le ht_pos.le, integral_Ioc_eq_integral_Ioo]
    have h_ind_eq : ∀ u ∈ Ioi (0 : ℝ),
        K (t, u) = (Ioo (0 : ℝ) t).indicator
          (fun u ↦ (f₁ (t - u) * g₁ u) * Real.exp (-lam * t)) u := fun u hu ↦ by
      by_cases hut : u < t
      · have hu_mem : u ∈ Ioo (0 : ℝ) t := ⟨mem_Ioi.mp hu, hut⟩
        simp only [K, hut, ↓reduceIte, indicator_of_mem hu_mem, F, G]
        calc f₁ (t - u) * Real.exp (-lam * (t - u)) * (g₁ u * Real.exp (-lam * u))
          _ = (f₁ (t - u) * g₁ u) * (Real.exp (-lam * (t - u)) * Real.exp (-lam * u)) := by ring
          _ = (f₁ (t - u) * g₁ u) * Real.exp (-lam * t) := by
            rw [← Real.exp_add]; congr 2; ring
      · have hu_notMem : u ∉ Ioo (0 : ℝ) t := fun h ↦ hut h.2
        simp [K, hut, hu_notMem]
    dsimp only [μ]
    rw [setIntegral_congr_fun measurableSet_Ioi h_ind_eq, ← integral_indicator measurableSet_Ioi,
      indicator_indicator, inter_eq_self_of_subset_right Ioo_subset_Ioi_self,
      integral_indicator measurableSet_Ioo]
  have hint_row : IntegrableOn (fun t : ℝ ↦ ∫ u : ℝ, K (t, u) ∂μ) (Ioi 0) volume :=
    hK_int.integral_prod_left
  refine ⟨hint_row.congr_fun h_row measurableSet_Ioi, ?_⟩
  have h_col : ∀ u ∈ Ioi (0 : ℝ), (∫ t : ℝ, K (t, u) ∂μ) = (∫ s : ℝ, F s ∂μ) * G u := fun u hu ↦ by
    have h_eq : (∫ t : ℝ, K (t, u) ∂μ) =
        ∫ t in Ioi (0 : ℝ), if u < t then F (t - u) * G u else 0 := rfl
    rw [h_eq, integral_Ioi_ite_sub_eq (mem_Ioi.mp hu).le _ (hF_meas.mul_const _)]
    exact integral_mul_const (G u) F
  have hF_eq : (∫ s : ℝ, F s ∂μ) = realLaplaceTransform f lam := by
    rw [realLaplaceTransform_def]
    exact integral_congr_ae (hf_meas.ae_eq_mk.symm.mono fun s hs ↦ by
      dsimp only [F, f₁]; rw [hs, mul_comm])
  have hG_eq : (∫ u : ℝ, G u ∂μ) = realLaplaceTransform g lam := by
    rw [realLaplaceTransform_def]
    exact integral_congr_ae (hg_meas.ae_eq_mk.symm.mono fun u hu ↦ by
      dsimp only [G, g₁]; rw [hu, mul_comm])
  rw [realLaplaceTransform_def]
  calc (∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * realCausalConv f g t)
      = ∫ t in Ioi (0 : ℝ), realCausalConv f g t * Real.exp (-lam * t) :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ mul_comm _ _
    _ = ∫ t : ℝ, (∫ u : ℝ, K (t, u) ∂μ) ∂μ :=
        setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ (h_row t ht).symm
    _ = ∫ u : ℝ, (∫ t : ℝ, K (t, u) ∂μ) ∂μ := integral_integral_swap hK_int
    _ = ∫ u : ℝ, (∫ s : ℝ, F s ∂μ) * G u ∂μ := setIntegral_congr_fun measurableSet_Ioi h_col
    _ = (∫ s : ℝ, F s ∂μ) * (∫ u : ℝ, G u ∂μ) := integral_const_mul _ _
    _ = realLaplaceTransform f lam * realLaplaceTransform g lam := by rw [hF_eq, hG_eq]

/-- Weighted $L^1$ stability under causal convolution: if $f$ and $g$ both have finite real
Laplace transforms at $\lambda$, then so does $f * g$. -/
theorem hasFiniteRealLaplaceTransform_realCausalConv {f g : ℝ → ℝ} {lam : ℝ}
    (hf : HasFiniteRealLaplaceTransform f lam) (hg : HasFiniteRealLaplaceTransform g lam) :
    HasFiniteRealLaplaceTransform (realCausalConv f g) lam :=
  (realLaplaceTransform_realCausalConv_aux hf hg).1

/-- Convolution theorem for the real Laplace transform:
$\mathcal{L}[f * g](\lambda) = \mathcal{L}[f](\lambda)\,\mathcal{L}[g](\lambda)$. -/
theorem realLaplaceTransform_realCausalConv {f g : ℝ → ℝ} {lam : ℝ}
    (hf : HasFiniteRealLaplaceTransform f lam) (hg : HasFiniteRealLaplaceTransform g lam) :
    realLaplaceTransform (realCausalConv f g) lam =
      realLaplaceTransform f lam * realLaplaceTransform g lam :=
  (realLaplaceTransform_realCausalConv_aux hf hg).2

/-- Weighted $L^1$ Laplace integrability of the cumulative integral $t \mapsto \int_0^t f(s)\,ds$
at any parameter $\lambda > 0$. -/
theorem hasFiniteRealLaplaceTransform_integral {f : ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hf : HasFiniteRealLaplaceTransform f lam) :
    HasFiniteRealLaplaceTransform (fun t ↦ ∫ s in (0 : ℝ)..t, f s) lam := by
  have heq : (fun t ↦ ∫ s in (0 : ℝ)..t, f s) = realCausalConv (fun _ ↦ 1) f := by
    ext t; rw [realCausalConv_apply]; simp
  rw [heq]
  exact hasFiniteRealLaplaceTransform_realCausalConv (hasFiniteRealLaplaceTransform_const 1 hlam) hf

/-- Integration rule for the real Laplace transform: for $\lambda > 0$ and $f$ in the weighted
$L^1$ space at $\lambda$, the cumulative integral $t \mapsto \int_0^t f(s)\,ds$ satisfies
$\mathcal{L}[\int_0^\cdot f](\lambda) = \lambda^{-1} \mathcal{L}[f](\lambda)$. -/
theorem realLaplaceTransform_integral_eq {f : ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hf : HasFiniteRealLaplaceTransform f lam) :
    realLaplaceTransform (fun t ↦ ∫ s in (0 : ℝ)..t, f s) lam =
      lam⁻¹ * realLaplaceTransform f lam := by
  have heq : (fun t ↦ ∫ s in (0 : ℝ)..t, f s) = realCausalConv (fun _ ↦ 1) f := by
    ext t; rw [realCausalConv_apply]; simp
  rw [heq, realLaplaceTransform_realCausalConv (hasFiniteRealLaplaceTransform_const 1 hlam) hf,
    realLaplaceTransform_const 1 hlam, one_div]

/-- Initial-value vanishing of the real Laplace transform at infinity: if $f$ has a finite real
Laplace transform at $\lambda_0$, then $\mathcal{L}[f](\lambda) \to 0$ as $\lambda \to \infty$. -/
theorem tendsto_realLaplaceTransform_atTop {f : ℝ → ℝ} {lam₀ : ℝ}
    (hf : HasFiniteRealLaplaceTransform f lam₀) :
    Filter.Tendsto (realLaplaceTransform f) Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun lam ↦ ∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) * f s)
      Filter.atTop (nhds (∫ s in Ioi (0 : ℝ), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s ↦ ‖f s * Real.exp (-lam₀ * s)‖) ?_ ?_ hf.norm ?_
    · filter_upwards [eventually_ge_atTop lam₀] with lam hlam
      exact (integrableOn_exp_mul (hf.mono_param hlam)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop lam₀] with lam hlam
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), mul_comm (Real.exp (-lam * s))]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hs])) (abs_nonneg (f s))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hneg : Filter.Tendsto (fun lam : ℝ ↦ -lam * s) Filter.atTop Filter.atBot := by
        have hmul : Filter.Tendsto (fun lam : ℝ ↦ lam * s) Filter.atTop Filter.atTop :=
          Filter.Tendsto.atTop_mul_const (mem_Ioi.mp hs) tendsto_id
        exact (tendsto_neg_atTop_atBot.comp hmul).congr fun lam ↦ by simp [neg_mul]
      have hexp : Filter.Tendsto (fun lam : ℝ ↦ Real.exp (-lam * s)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp hneg
      simpa using hexp.mul_const (f s)
  rw [integral_zero] at hlim
  exact hlim.congr fun lam ↦ (realLaplaceTransform_def f lam).symm

/-- For a function nonnegative on $(0, \infty)$ with finite real Laplace transform at $\lambda_0$,
its real Laplace transform is antitone on $[\lambda_0, \infty)$. -/
theorem realLaplaceTransform_antitoneOn {f : ℝ → ℝ} {lam₀ : ℝ}
    (hf_nonneg : ∀ s > 0, 0 ≤ f s) (hf : HasFiniteRealLaplaceTransform f lam₀) :
    AntitoneOn (realLaplaceTransform f) (Set.Ici lam₀) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hle
  rw [realLaplaceTransform_def, realLaplaceTransform_def]
  exact setIntegral_mono_on (integrableOn_exp_mul (hf.mono_param hlam₂))
    (integrableOn_exp_mul (hf.mono_param hlam₁)) measurableSet_Ioi
    fun s hs ↦ mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hs])) (hf_nonneg s (mem_Ioi.mp hs))

private lemma realCausalConv_eq_mul_unit_integral {f g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    realCausalConv f g t = t * ∫ u in (0 : ℝ)..1, f (t * (1 - u)) * g (t * u) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · rw [realCausalConv_apply]
    have hcomp := intervalIntegral.mul_integral_comp_mul_left
      (f := fun s ↦ f (t - s) * g s) (a := (0 : ℝ)) (b := 1) (c := t)
    simp only [mul_zero, mul_one] at hcomp
    rw [← hcomp]
    congr 1
    exact intervalIntegral.integral_congr fun u _ ↦ by
      rw [show t - t * u = t * (1 - u) by ring]

/-- Continuity of causal convolution on $[0, \infty)$ for functions continuous on $[0, \infty)$. -/
theorem continuousOn_realCausalConv {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0)) :
    ContinuousOn (realCausalConv f g) (Set.Ici 0) := by
  intro t₀ ht₀
  let φ : ℝ → ℝ → ℝ := fun t u ↦ f (t * (1 - u)) * g (t * u)
  let K : Set ℝ := Icc 0 (t₀ + 1)
  have hK_nhds : K ∈ 𝓝[Ici 0] t₀ := by
    rw [mem_nhdsWithin]
    refine ⟨Iio (t₀ + 1), isOpen_Iio, show t₀ < t₀ + 1 by linarith, fun t ht ↦ ⟨ht.2, ht.1.le⟩⟩
  have hφ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ φ p.1 p.2) (K ×ˢ Icc 0 1) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ f (p.1 * (1 - p.2))) (K ×ˢ Icc 0 1) :=
      hf.comp (by fun_prop) fun p hp ↦ mul_nonneg hp.1.1 (sub_nonneg.mpr hp.2.2)
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ g (p.1 * p.2)) (K ×ˢ Icc 0 1) :=
      hg.comp (by fun_prop) fun p hp ↦ mul_nonneg hp.1.1 hp.2.1
    exact h1.mul h2
  have hcomp_prod : IsCompact (K ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := (hcomp_prod.image_of_continuousOn hφ_cont).isBounded.subset_closedBall 0
  have hbound : ∀ t ∈ K, ∀ u ∈ Icc (0 : ℝ) 1, ‖φ t u‖ ≤ M := fun t ht u hu ↦ by
    have hmem : φ t u ∈ Metric.closedBall (0 : ℝ) M := hM ⟨(t, u), ⟨ht, hu⟩, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hmem
  have hint_cont : ContinuousWithinAt (fun t ↦ ∫ u in (0 : ℝ)..1, φ t u) (Ici 0) t₀ := by
    have h_eq : (fun t ↦ ∫ u in (0 : ℝ)..1, φ t u) =
        fun t ↦ ∫ u in Ioc (0 : ℝ) 1, φ t u := by
      ext t; exact intervalIntegral.integral_of_le zero_le_one
    rw [h_eq]
    refine continuousWithinAt_of_dominated (bound := fun _ ↦ M) ?_ ?_
      (integrableOn_const (by simp)) ?_
    · filter_upwards [hK_nhds] with t ht
      have ht_cont : ContinuousOn (φ t) (Icc 0 1) :=
        hφ_cont.comp (continuousOn_const.prodMk continuousOn_id) fun u hu ↦ ⟨ht, hu⟩
      exact (ht_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [hK_nhds] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact hbound t ht u (Ioc_subset_Icc_self hu)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu_Icc : u ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hu
      have h1 : ContinuousWithinAt (fun t ↦ f (t * (1 - u))) (Ici 0) t₀ :=
        (hf.comp (continuousOn_id.mul continuousOn_const)
          fun t ht ↦ mul_nonneg ht (sub_nonneg.mpr hu_Icc.2)) t₀ ht₀
      have h2 : ContinuousWithinAt (fun t ↦ g (t * u)) (Ici 0) t₀ :=
        (hg.comp (continuousOn_id.mul continuousOn_const)
          fun t ht ↦ mul_nonneg ht hu_Icc.1) t₀ ht₀
      exact h1.mul h2
  exact (continuousWithinAt_id.mul hint_cont).congr
    (fun t ht ↦ realCausalConv_eq_mul_unit_integral ht)
    (realCausalConv_eq_mul_unit_integral ht₀)

end AnalyticTheorems

section Witnesses

/-- Positive witness: the constant function $1$ has a finite real Laplace transform at
$\lambda = 1$. -/
theorem hasFiniteRealLaplaceTransform_one_one :
    HasFiniteRealLaplaceTransform (fun _ ↦ 1) 1 :=
  hasFiniteRealLaplaceTransform_const 1 zero_lt_one

/-- Positive witness: the real Laplace transform of the constant function $1$ at $\lambda = 1$
equals $1$. -/
theorem realLaplaceTransform_one_one :
    realLaplaceTransform (fun _ ↦ 1) 1 = 1 := by
  rw [realLaplaceTransform_const 1 zero_lt_one, div_one]

/-- Positive witness: the causal convolution of the constant function $1$ with itself is the
identity function. -/
theorem realCausalConv_one_one (t : ℝ) :
    realCausalConv (fun _ ↦ 1) (fun _ ↦ 1) t = t := by
  rw [realCausalConv_apply]
  simp

/-- Negative witness: the super-exponentially growing function $s \mapsto e^{s^2}$ does not have a
finite real Laplace transform at any parameter $\lambda \in \mathbb{R}$. -/
theorem not_hasFiniteRealLaplaceTransform_exp_sq (lam : ℝ) :
    ¬ HasFiniteRealLaplaceTransform (fun s ↦ Real.exp (s ^ 2)) lam := by
  intro h
  rw [hasFiniteRealLaplaceTransform_iff] at h
  let a : ℝ := max (lam + 1) 1
  have ha_int : IntegrableOn (fun s ↦ Real.exp (s ^ 2) * Real.exp (-lam * s)) (Ioi a) volume :=
    h.mono_set (Ioi_subset_Ioi (le_trans zero_le_one (le_max_right _ _)))
  have h1_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi a) volume := by
    refine ha_int.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs_gt : a < s := mem_Ioi.mp hs
    have hs_ge1 : 1 ≤ s := le_trans (le_max_right _ _) hs_gt.le
    have hs_gelam : lam + 1 ≤ s := le_trans (le_max_left _ _) hs_gt.le
    rw [Real.norm_eq_abs, abs_of_pos zero_lt_one, ← Real.exp_add]
    exact Real.one_le_exp (by nlinarith)
  rw [integrableOn_const_iff] at h1_int
  rcases h1_int with hzero | hvol
  · simp at hzero
  · rw [Real.volume_Ioi] at hvol
    exact lt_irrefl ⊤ hvol

end Witnesses

end MeasureTheory
