/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomWalk.EdwardsPolymerSAW
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Independence.Integration

/-!
# Continuum Edwards Polymer Free Energy and Flory Scaling

Continuum Edwards polymer partition function and Gibbs path measure, Hölder log-convexity of
$Z(\beta)$, Fekete existence and concavity of the specific free energy $f(\beta)$, Flory
mean-field scaling exponents $\nu_{\mathrm{Flory}}(d)$, and mean-square end-to-end displacement
scaling for self-avoiding walks (`Combinatorics.SelfAvoidingWalk`), all proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.ProbabilityTheory.edwardsPartitionFn`: Edwards polymer partition function
  $Z(\beta) = \int_\Omega e^{-\beta L(\omega)} \, dP(\omega)$.
* `PaperLib.ProbabilityTheory.edwardsPolymerMeasure`: normalized Edwards Gibbs path measure
  $d\mathbb{P}_\beta = Z(\beta)^{-1} e^{-\beta L} \, dP$.
* `PaperLib.ProbabilityTheory.edwardsFreeEnergy`: specific free energy
  $f(\beta) = \lim_{n \to \infty} -n^{-1} \log Z_n(\beta)$.
* `PaperLib.ProbabilityTheory.floryExponent`: Flory mean-field scaling exponent
  $\nu_{\mathrm{Flory}}(d) = \frac{3}{d + 2}$ for $d \le 4$ and $\frac{1}{2}$ for $d \ge 4$.
* `PaperLib.ProbabilityTheory.sawMeanSqDisplacement`,
  `PaperLib.ProbabilityTheory.HasEndToEndScalingExponent`: mean-square end-to-end displacement of
  $n$-step self-avoiding walks on $\mathbb{Z}^d$ and its asymptotic scaling exponent.

## Main results

* `PaperLib.ProbabilityTheory.edwardsPartitionFn_le_one`,
  `PaperLib.ProbabilityTheory.edwardsPartitionFn_pos`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_edwardsPolymerMeasure`,
  `PaperLib.ProbabilityTheory.edwardsPartitionFn_antitone`: normalization, strict positivity, and
  antitonicity of $Z(\beta)$ and probability normalization of $\mathbb{P}_\beta$.
* `PaperLib.ProbabilityTheory.edwardsPartitionFn_convex_comb_le`,
  `PaperLib.ProbabilityTheory.convexOn_log_edwardsPartitionFn`: Hölder log-convexity of
  $Z(\beta)$ on $[0, \infty)$.
* `PaperLib.ProbabilityTheory.edwardsPartitionFn_submultiplicative`,
  `PaperLib.ProbabilityTheory.tendsto_edwardsFreeEnergy_of_bddBelow`,
  `PaperLib.ProbabilityTheory.tendsto_edwardsFreeEnergy`,
  `PaperLib.ProbabilityTheory.concaveOn_edwardsFreeEnergy`: submultiplicativity of $Z_n(\beta)$,
  Fekete existence of $f(\beta)$, and concavity of $f(\beta)$ on $[0, \infty)$.
* `PaperLib.ProbabilityTheory.floryExponent_one`, `PaperLib.ProbabilityTheory.floryExponent_two`,
  `PaperLib.ProbabilityTheory.floryExponent_three`,
  `PaperLib.ProbabilityTheory.floryExponent_four`,
  `PaperLib.ProbabilityTheory.floryExponent_of_four_le`,
  `PaperLib.ProbabilityTheory.half_le_floryExponent`,
  `PaperLib.ProbabilityTheory.floryExponent_le_one`,
  `PaperLib.ProbabilityTheory.floryExponent_le_of_le`,
  `PaperLib.ProbabilityTheory.floryExponent_antitone`,
  `PaperLib.ProbabilityTheory.floryExponent_antitoneOn`: exact values, bounds, and dimension
  antitonicity of `floryExponent`.
* `PaperLib.ProbabilityTheory.one_le_sawMeanSqDisplacement`,
  `PaperLib.ProbabilityTheory.sawMeanSqDisplacement_le_sq`,
  `PaperLib.ProbabilityTheory.sawMeanSqDisplacement_one`,
  `PaperLib.ProbabilityTheory.hasEndToEndScalingExponent_one`,
  `PaperLib.ProbabilityTheory.not_hasEndToEndScalingExponent_one_half`: universal two-sided
  displacement bounds for $d, n \ge 1$ and exact ballistic 1D scaling ($\nu = 1 \neq 1 / 2$).

## References

* [V. I. Bogachev, *Measure theory. Vol. I, II*][bogachev2007] (2007), Springer-Verlag, Berlin,
  Vol. I, Ch. 2 & Ch. 4, doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* S. F. Edwards, *The statistical mechanics of polymers with excluded volume*, Proceedings of the
  Physical Society **85** (1965), 613--624.
* P. J. Flory, *The configuration of real polymer chains*, The Journal of Chemical Physics **17**
  (1949), 303--310.
* [O. Kallenberg, *Foundations of modern probability*][kallenberg2021] (2021), Third Edition,
  Probability Theory and Stochastic Modelling **99**, Springer Nature Switzerland, Ch. 1, Ch. 3 &
  Ch. 4, doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.
* N. Madras and G. Slade, *The Self-Avoiding Walk*, Probability and Its Applications, Birkhäuser
  Boston (1993), Ch. 1 & Ch. 10.
* [B. Simon, *Convexity: An Analytic Viewpoint*][simon2011] (2011), Cambridge Tracts in
  Mathematics, Cambridge University Press, Ch. 1 & Ch. 2, doi:10.1017/CBO9780511910135.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Finset

namespace PaperLib.ProbabilityTheory

open Combinatorics

/-! ### 1. Continuum Edwards Polymer and Thermodynamic Free Energy -/

section EdwardsPolymer

/-- Edwards polymer partition function
$Z(\beta) = \int_\Omega e^{-\beta L(\omega)} \, dP(\omega)$. -/
def edwardsPartitionFn {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (L : Ω → ℝ) (β : ℝ) : ℝ := ∫ ω, Real.exp (-β * L ω) ∂P

/-- Definitional expansion of `PaperLib.ProbabilityTheory.edwardsPartitionFn`. -/
theorem edwardsPartitionFn_def {Ω : Type*} [MeasurableSpace Ω] :
    @edwardsPartitionFn Ω _ = fun P L β ↦ ∫ ω, Real.exp (-β * L ω) ∂P := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.edwardsPartitionFn`. -/
theorem edwardsPartitionFn_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (L : Ω → ℝ)
    (β : ℝ) : edwardsPartitionFn P L β = ∫ ω, Real.exp (-β * L ω) ∂P := by rfl

/-- Non-negativity of `PaperLib.ProbabilityTheory.edwardsPartitionFn`. -/
theorem edwardsPartitionFn_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (L : Ω → ℝ)
    (β : ℝ) : 0 ≤ edwardsPartitionFn P L β :=
  MeasureTheory.integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- Normalization $Z(0) = 1$ for any probability measure. -/
@[simp]
theorem edwardsPartitionFn_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (L : Ω → ℝ) : edwardsPartitionFn P L 0 = 1 := by
  simp [edwardsPartitionFn_apply]

/-- Edwards polymer Gibbs path measure
$d\mathbb{P}_\beta(\omega) = Z(\beta)^{-1} e^{-\beta L(\omega)} \, dP(\omega)$. -/
def edwardsPolymerMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (L : Ω → ℝ) (β : ℝ) : Measure Ω :=
  P.withDensity (fun ω ↦ ENNReal.ofReal (Real.exp (-β * L ω) / edwardsPartitionFn P L β))

/-- Definitional expansion of `PaperLib.ProbabilityTheory.edwardsPolymerMeasure`. -/
theorem edwardsPolymerMeasure_def {Ω : Type*} [MeasurableSpace Ω] : @edwardsPolymerMeasure Ω _ =
    fun P L β ↦ P.withDensity (fun ω ↦ ENNReal.ofReal (Real.exp (-β * L ω) /
      edwardsPartitionFn P L β)) := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.edwardsPolymerMeasure`. -/
theorem edwardsPolymerMeasure_apply {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (L : Ω → ℝ) (β : ℝ) : edwardsPolymerMeasure P L β = P.withDensity (fun ω ↦
      ENNReal.ofReal (Real.exp (-β * L ω) / edwardsPartitionFn P L β)) := by rfl

/-- At inverse temperature $\beta = 0$, the Edwards polymer Gibbs measure recovers $P$. -/
@[simp]
theorem edwardsPolymerMeasure_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (L : Ω → ℝ) : edwardsPolymerMeasure P L 0 = P := by
  simp [edwardsPolymerMeasure_apply]

private theorem integrable_exp_neg_mul {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {L : Ω → ℝ} (hL_meas : Measurable L)
    (hL_nonneg : ∀ ω, 0 ≤ L ω) {β : ℝ} (hβ : 0 ≤ β) :
    Integrable (fun ω ↦ Real.exp (-β * L ω)) P := by
  refine Integrable.of_bound ((measurable_const.mul hL_meas).exp.aestronglyMeasurable) 1
    (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (hL_nonneg ω))

/-- Upper bound $Z(\beta) \le 1$ for non-negative penalty $L \ge 0$ and $\beta \ge 0$. -/
theorem edwardsPartitionFn_le_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {L : Ω → ℝ} (hL_meas : Measurable L)
    (hL_nonneg : ∀ ω, 0 ≤ L ω) {β : ℝ} (hβ : 0 ≤ β) : edwardsPartitionFn P L β ≤ 1 := by
  rw [edwardsPartitionFn_apply]
  refine (integral_mono (integrable_exp_neg_mul P hL_meas hL_nonneg hβ) (integrable_const 1)
    fun ω ↦ Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (hL_nonneg ω))).trans_eq ?_
  simp

/-- Strict positivity $Z(\beta) > 0$ of the Edwards partition function. -/
theorem edwardsPartitionFn_pos {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {L : Ω → ℝ} (hL_meas : Measurable L)
    (hL_nonneg : ∀ ω, 0 ≤ L ω) {β : ℝ} (hβ : 0 ≤ β) : 0 < edwardsPartitionFn P L β := by
  rw [edwardsPartitionFn_apply,
    integral_pos_iff_support_of_nonneg_ae (ae_of_all P fun ω ↦ (Real.exp_pos _).le)
      (integrable_exp_neg_mul P hL_meas hL_nonneg hβ)]
  have hsupp : Function.support (fun ω ↦ Real.exp (-β * L ω)) = Set.univ := by
    ext ω; simp [(Real.exp_pos _).ne']
  rw [hsupp]; simp

/-- The Edwards polymer Gibbs measure `PaperLib.ProbabilityTheory.edwardsPolymerMeasure` is a
probability measure. -/
theorem isProbabilityMeasure_edwardsPolymerMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {L : Ω → ℝ} (hL_meas : Measurable L)
    (hL_nonneg : ∀ ω, 0 ≤ L ω) {β : ℝ} (hβ : 0 ≤ β) :
    IsProbabilityMeasure (edwardsPolymerMeasure P L β) := by
  refine ⟨?_⟩
  rw [edwardsPolymerMeasure_apply, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  set Z := edwardsPartitionFn P L β; have hZ_pos := edwardsPartitionFn_pos P hL_meas hL_nonneg hβ
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrable_exp_neg_mul P hL_meas hL_nonneg hβ).div_const Z)
    (ae_of_all P fun ω ↦ div_nonneg (Real.exp_pos _).le hZ_pos.le),
    integral_div, ← edwardsPartitionFn_apply, div_self hZ_pos.ne', ENNReal.ofReal_one]

/-- Antitonicity of $Z(\beta)$ in $\beta$: stronger self-repulsion decreases $Z(\beta)$. -/
theorem edwardsPartitionFn_antitone {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {L : Ω → ℝ} (hL_meas : Measurable L)
    (hL_nonneg : ∀ ω, 0 ≤ L ω) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) :
    edwardsPartitionFn P L β₂ ≤ edwardsPartitionFn P L β₁ := by
  rw [edwardsPartitionFn_apply, edwardsPartitionFn_apply]
  refine integral_mono (integrable_exp_neg_mul P hL_meas hL_nonneg (hβ₁.trans hβ))
    (integrable_exp_neg_mul P hL_meas hL_nonneg hβ₁) fun ω ↦
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hβ) (hL_nonneg ω))

private theorem memLp_exp_rpow {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {L : Ω → ℝ} (hL_meas : Measurable L)
    (hL_nonneg : ∀ ω, 0 ≤ L ω) {β a p : ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a) :
    MemLp (fun ω ↦ Real.exp (-β * L ω) ^ a) (ENNReal.ofReal p) P := by
  refine MemLp.of_bound ((measurable_const.mul hL_meas).exp.pow_const a).aestronglyMeasurable
    1 (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.exp_pos _).le a)]
  exact Real.rpow_le_one (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (hL_nonneg ω))) ha

/-- **Hölder log-convexity inequality** for the Edwards partition function:
$Z(a \beta_1 + b \beta_2) \le Z(\beta_1)^a Z(\beta_2)^b$ for $a, b > 0$ with $a + b = 1$. -/
theorem edwardsPartitionFn_convex_comb_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {L : Ω → ℝ} (hL_meas : Measurable L)
    (hL_nonneg : ∀ ω, 0 ≤ L ω) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    edwardsPartitionFn P L (a * β₁ + b * β₂) ≤
      edwardsPartitionFn P L β₁ ^ a * edwardsPartitionFn P L β₂ ^ b := by
  set p : ℝ := a⁻¹; set q : ℝ := b⁻¹
  have hpq : p.HolderConjugate q :=
    Real.holderConjugate_iff.mpr ⟨one_lt_inv₀ ha |>.mpr (by linarith), by simp [p, q, hab]⟩
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all P fun ω ↦ Real.rpow_nonneg (Real.exp_pos (-β₁ * L ω)).le a)
    (ae_of_all P fun ω ↦ Real.rpow_nonneg (Real.exp_pos (-β₂ * L ω)).le b)
    (memLp_exp_rpow P hL_meas hL_nonneg hβ₁ ha.le) (memLp_exp_rpow P hL_meas hL_nonneg hβ₂ hb.le)
  have hprod : (∫ ω, Real.exp (-β₁ * L ω) ^ a * Real.exp (-β₂ * L ω) ^ b ∂P) =
      edwardsPartitionFn P L (a * β₁ + b * β₂) := by
    rw [edwardsPartitionFn_apply]; refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    simp only [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_add]; ring_nf
  have hfp : (∫ ω, (Real.exp (-β₁ * L ω) ^ a) ^ p ∂P) = edwardsPartitionFn P L β₁ := by
    rw [edwardsPartitionFn_apply]; refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    simp only [p, ← Real.rpow_mul (Real.exp_pos _).le, mul_inv_cancel₀ ha.ne', Real.rpow_one]
  have hgq : (∫ ω, (Real.exp (-β₂ * L ω) ^ b) ^ q ∂P) = edwardsPartitionFn P L β₂ := by
    rw [edwardsPartitionFn_apply]; refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    simp only [q, ← Real.rpow_mul (Real.exp_pos _).le, mul_inv_cancel₀ hb.ne', Real.rpow_one]
  rwa [hprod, hfp, hgq, show 1 / p = a by simp [p], show 1 / q = b by simp [q]] at hholder

/-- **Log-convexity of the Edwards partition function**: $\beta \mapsto \log Z(\beta)$ is convex
on $[0, \infty)$. -/
theorem convexOn_log_edwardsPartitionFn {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {L : Ω → ℝ} (hL_meas : Measurable L)
    (hL_nonneg : ∀ ω, 0 ≤ L ω) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun β ↦ Real.log (edwardsPartitionFn P L β)) := by
  refine convexOn_iff_forall_pos.mpr ⟨convex_Ici 0, fun β₁ hβ₁ β₂ hβ₂ a b ha hb hab ↦ ?_⟩
  have hZ1 := edwardsPartitionFn_pos P hL_meas hL_nonneg hβ₁
  have hZ2 := edwardsPartitionFn_pos P hL_meas hL_nonneg hβ₂
  have hZc := edwardsPartitionFn_pos P hL_meas hL_nonneg
    (add_nonneg (mul_nonneg ha.le hβ₁) (mul_nonneg hb.le hβ₂))
  have hlog := Real.log_le_log hZc
    (edwardsPartitionFn_convex_comb_le P hL_meas hL_nonneg hβ₁ hβ₂ ha hb hab)
  rw [Real.log_mul (Real.rpow_pos_of_pos hZ1 a).ne' (Real.rpow_pos_of_pos hZ2 b).ne',
    Real.log_rpow hZ1, Real.log_rpow hZ2] at hlog
  simpa only [smul_eq_mul] using hlog

/-- **Submultiplicativity of the Edwards partition function**: $Z_{m + n}(\beta) \le Z_m(\beta)
Z_n(\beta)$ under measure-preserving independent shifts. -/
theorem edwardsPartitionFn_submultiplicative {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {L : ℕ → Ω → ℝ}
    (hL_meas : ∀ n, Measurable (L n)) (hL_nonneg : ∀ n ω, 0 ≤ L n ω)
    (shift : Ω → Ω) {m n : ℕ} (hmp : MeasurePreserving shift P P)
    (hindep : IndepFun (L m) (fun ω ↦ L n (shift ω)) P)
    (hsuper : ∀ ω, L m ω + L n (shift ω) ≤ L (m + n) ω) {β : ℝ} (hβ : 0 ≤ β) :
    edwardsPartitionFn P (L (m + n)) β ≤
      edwardsPartitionFn P (L m) β * edwardsPartitionFn P (L n) β := by
  have hInt_mn := integrable_exp_neg_mul P (hL_meas (m + n)) (hL_nonneg (m + n)) hβ
  have hInt_m := integrable_exp_neg_mul P (hL_meas m) (hL_nonneg m) hβ
  have hInt_n := integrable_exp_neg_mul P (hL_meas n) (hL_nonneg n) hβ
  have hInt_n_shift : Integrable (fun ω ↦ Real.exp (-β * L n (shift ω))) P :=
    (hmp.integrable_comp hInt_n.aestronglyMeasurable).mpr hInt_n
  have hInt_prod :
      Integrable (fun ω ↦ Real.exp (-β * L m ω) * Real.exp (-β * L n (shift ω))) P := by
    refine Integrable.of_bound
      ((hInt_m.aestronglyMeasurable).mul hInt_n_shift.aestronglyMeasurable) 1
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ)
      (hL_nonneg m ω))) (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hβ) (hL_nonneg n (shift ω)))) (Real.exp_pos _).le zero_le_one).trans_eq
      (one_mul 1)
  have hpoint : edwardsPartitionFn P (L (m + n)) β ≤
      ∫ ω, Real.exp (-β * L m ω) * Real.exp (-β * L n (shift ω)) ∂P := by
    rw [edwardsPartitionFn_apply]; refine integral_mono hInt_mn hInt_prod fun ω ↦ ?_
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by have := hsuper ω; nlinarith)
  have hind := (hindep.comp (measurable_const.mul measurable_id).exp
    (measurable_const.mul measurable_id).exp).integral_mul_eq_mul_integral
    hInt_m.aestronglyMeasurable hInt_n_shift.aestronglyMeasurable
  have hshift_int : (∫ ω, Real.exp (-β * L n (shift ω)) ∂P) = edwardsPartitionFn P (L n) β := by
    have hmap := integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hInt_n.aestronglyMeasurable :
        AEStronglyMeasurable (fun ω ↦ Real.exp (-β * L n ω)) (Measure.map shift P))
    rw [hmp.map_eq] at hmap; rw [edwardsPartitionFn_apply, ← hmap]
  refine hpoint.trans_eq ?_
  simpa only [Pi.mul_apply, Function.comp_apply, id_eq, edwardsPartitionFn_apply,
    hshift_int] using hind

/-- Edwards polymer specific free energy
$f(\beta) = \lim_{n \to \infty} -\frac{1}{n} \log Z_n(\beta)$. -/
def edwardsFreeEnergy {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (L : ℕ → Ω → ℝ) (β : ℝ) :
    ℝ := limUnder atTop (fun n : ℕ ↦ -(1 / (n : ℝ)) * Real.log (edwardsPartitionFn P (L n) β))

/-- Definitional expansion of `PaperLib.ProbabilityTheory.edwardsFreeEnergy`. -/
theorem edwardsFreeEnergy_def {Ω : Type*} [MeasurableSpace Ω] : @edwardsFreeEnergy Ω _ =
    fun P L β ↦ limUnder atTop (fun n : ℕ ↦
      -(1 / (n : ℝ)) * Real.log (edwardsPartitionFn P (L n) β)) := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.edwardsFreeEnergy`. -/
theorem edwardsFreeEnergy_apply {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (L : ℕ → Ω → ℝ) (β : ℝ) : edwardsFreeEnergy P L β = limUnder atTop
      (fun n : ℕ ↦ -(1 / (n : ℝ)) * Real.log (edwardsPartitionFn P (L n) β)) := by rfl

/-- Vanishing of the Edwards free energy at $\beta = 0$ for any probability measure. -/
@[simp]
theorem edwardsFreeEnergy_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (L : ℕ → Ω → ℝ) : edwardsFreeEnergy P L 0 = 0 := by
  rw [edwardsFreeEnergy_apply]
  have htend : Tendsto
      (fun n : ℕ ↦ -(1 / (n : ℝ)) * Real.log (edwardsPartitionFn P (L n) 0)) atTop (𝓝 0) := by
    simpa only [edwardsPartitionFn_zero, Real.log_one, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
  exact htend.limUnder_eq

/-- **Fekete existence of the Edwards polymer free energy** under bounded specific free energy. -/
theorem tendsto_edwardsFreeEnergy_of_bddBelow {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {L : ℕ → Ω → ℝ}
    (hL_meas : ∀ n, Measurable (L n)) (hL_nonneg : ∀ n ω, 0 ≤ L n ω)
    (shift : ℕ → Ω → Ω) (hmp : ∀ m, MeasurePreserving (shift m) P P)
    (hindep : ∀ m n, IndepFun (L m) (fun ω ↦ L n (shift m ω)) P)
    (hsuper : ∀ m n ω, L m ω + L n (shift m ω) ≤ L (m + n) ω) {β : ℝ} (hβ : 0 ≤ β)
    (hbdd : BddBelow (range fun n : ℕ ↦ Real.log (edwardsPartitionFn P (L n) β) / (n : ℝ))) :
    Tendsto (fun n : ℕ ↦ -(1 / (n : ℝ)) * Real.log (edwardsPartitionFn P (L n) β)) atTop
      (𝓝 (edwardsFreeEnergy P L β)) := by
  have hsub : Subadditive (fun n : ℕ ↦ Real.log (edwardsPartitionFn P (L n) β)) := by
    intro m n
    have hZmn := edwardsPartitionFn_pos P (hL_meas (m + n)) (hL_nonneg (m + n)) hβ
    have hZm := edwardsPartitionFn_pos P (hL_meas m) (hL_nonneg m) hβ
    have hZn := edwardsPartitionFn_pos P (hL_meas n) (hL_nonneg n) hβ
    rw [← Real.log_mul hZm.ne' hZn.ne']
    exact Real.log_le_log hZmn (edwardsPartitionFn_submultiplicative P hL_meas hL_nonneg
      (shift m) (hmp m) (hindep m n) (hsuper m n) hβ)
  exact tendsto_nhds_limUnder ⟨-hsub.lim, (hsub.tendsto_lim hbdd).neg.congr fun n ↦ by ring⟩

/-- **Fekete existence of the Edwards polymer free energy** from linear expected self-intersection
growth $\mathbb{E}_P[L_n] \le C n$, via Jensen's inequality. -/
theorem tendsto_edwardsFreeEnergy {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {L : ℕ → Ω → ℝ}
    (hL_meas : ∀ n, Measurable (L n)) (hL_nonneg : ∀ n ω, 0 ≤ L n ω)
    (hL_int : ∀ n, Integrable (L n) P)
    (shift : ℕ → Ω → Ω) (hmp : ∀ m, MeasurePreserving (shift m) P P)
    (hindep : ∀ m n, IndepFun (L m) (fun ω ↦ L n (shift m ω)) P)
    (hsuper : ∀ m n ω, L m ω + L n (shift m ω) ≤ L (m + n) ω)
    {C : ℝ} (hmean : ∀ n : ℕ, 1 ≤ n → (∫ ω, L n ω ∂P) ≤ C * (n : ℝ)) {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun n : ℕ ↦ -(1 / (n : ℝ)) * Real.log (edwardsPartitionFn P (L n) β)) atTop
      (𝓝 (edwardsFreeEnergy P L β)) := by
  refine tendsto_edwardsFreeEnergy_of_bddBelow P hL_meas hL_nonneg shift hmp hindep hsuper hβ ?_
  refine ⟨min (-β * C) 0, ?_⟩; rintro _ ⟨n, rfl⟩; rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine (min_le_left _ _).trans ?_
    have hjensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all P fun _ ↦ Set.mem_univ _) ((hL_int n).const_mul (-β))
      (integrable_exp_neg_mul P (hL_meas n) (hL_nonneg n) hβ)
    simp only [integral_const_mul] at hjensen
    have hlog : -β * (∫ ω, L n ω ∂P) ≤ Real.log (edwardsPartitionFn P (L n) β) := by
      simpa only [edwardsPartitionFn_apply, Real.log_exp] using
        Real.log_le_log (Real.exp_pos _) hjensen
    have hmul : -β * C * (n : ℝ) ≤ -β * (∫ ω, L n ω ∂P) := by
      have hm := mul_le_mul_of_nonneg_left (hmean n hn) hβ; linarith
    exact (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr (hmul.trans hlog)

/-- **Concavity of the Edwards polymer free energy**: $\beta \mapsto f(\beta)$ is concave on
$[0, \infty)$. -/
theorem concaveOn_edwardsFreeEnergy {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {L : ℕ → Ω → ℝ}
    (hL_meas : ∀ n, Measurable (L n)) (hL_nonneg : ∀ n ω, 0 ≤ L n ω)
    (htend : ∀ β ∈ Set.Ici (0 : ℝ),
      Tendsto (fun n : ℕ ↦ -(1 / (n : ℝ)) * Real.log (edwardsPartitionFn P (L n) β)) atTop
        (𝓝 (edwardsFreeEnergy P L β))) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (edwardsFreeEnergy P L) := by
  refine ⟨convex_Ici 0, fun β₁ hβ₁ β₂ hβ₂ a b ha hb hab ↦ ?_⟩
  have hLHS : Tendsto (fun n : ℕ ↦
      a * (-(1 / (n : ℝ)) * Real.log (edwardsPartitionFn P (L n) β₁)) +
      b * (-(1 / (n : ℝ)) * Real.log (edwardsPartitionFn P (L n) β₂))) atTop
      (𝓝 (a * edwardsFreeEnergy P L β₁ + b * edwardsFreeEnergy P L β₂)) :=
    ((htend β₁ hβ₁).const_mul a).add ((htend β₂ hβ₂).const_mul b)
  refine le_of_tendsto_of_tendsto hLHS (htend (a * β₁ + b * β₂) (convex_Ici 0 hβ₁ hβ₂ ha hb hab))
    ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
  have hconv := (convexOn_log_edwardsPartitionFn P (hL_meas n) (hL_nonneg n)).2 hβ₁ hβ₂ ha hb hab
  simp only [smul_eq_mul] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv (one_div_nonneg.mpr (Nat.cast_nonneg n))
  dsimp only; linarith

end EdwardsPolymer

/-! ### 2. Flory Scaling Interfaces and Examples -/

section FloryScaling

/-- Flory mean-field end-to-end scaling exponent
$\nu_{\mathrm{Flory}}(d) = \frac{3}{d + 2}$ for $d \le 4$ and $\frac{1}{2}$ for $d \ge 4$. -/
def floryExponent (d : ℕ) : ℝ := if d ≤ 4 then 3 / ((d : ℝ) + 2) else 1 / 2

/-- Definitional expansion of `PaperLib.ProbabilityTheory.floryExponent`. -/
theorem floryExponent_def :
    floryExponent = fun d : ℕ ↦ if d ≤ 4 then 3 / ((d : ℝ) + 2) else 1 / 2 := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.floryExponent`. -/
theorem floryExponent_apply (d : ℕ) :
    floryExponent d = if d ≤ 4 then 3 / ((d : ℝ) + 2) else 1 / 2 := by rfl

/-- Exact 1D Flory exponent $\nu_{\mathrm{Flory}}(1) = 1$. -/
@[simp] theorem floryExponent_one : floryExponent 1 = 1 := by norm_num [floryExponent_apply]

/-- Exact 2D Flory exponent $\nu_{\mathrm{Flory}}(2) = 3 / 4$. -/
@[simp] theorem floryExponent_two : floryExponent 2 = 3 / 4 := by norm_num [floryExponent_apply]

/-- Exact 3D Flory exponent $\nu_{\mathrm{Flory}}(3) = 3 / 5$. -/
@[simp] theorem floryExponent_three : floryExponent 3 = 3 / 5 := by norm_num [floryExponent_apply]

/-- Exact 4D Flory exponent $\nu_{\mathrm{Flory}}(4) = 1 / 2$. -/
@[simp] theorem floryExponent_four : floryExponent 4 = 1 / 2 := by norm_num [floryExponent_apply]

/-- Above the upper critical dimension $d \ge 4$, the Flory exponent equals $1 / 2$. -/
theorem floryExponent_of_four_le {d : ℕ} (hd : 4 ≤ d) : floryExponent d = 1 / 2 := by
  rw [floryExponent_apply]; split_ifs with h
  · obtain rfl : d = 4 := by omega
    norm_num
  · rfl

/-- Lower bound $1 / 2 \le \nu_{\mathrm{Flory}}(d)$ for all $d \ge 0$. -/
theorem half_le_floryExponent (d : ℕ) : 1 / 2 ≤ floryExponent d := by
  rw [floryExponent_apply]; split_ifs with h
  · have hd : (d : ℝ) ≤ 4 := Nat.cast_le.mpr h; rw [le_div_iff₀ (by positivity)]; linarith
  · exact le_rfl

/-- Strict positivity $\nu_{\mathrm{Flory}}(d) > 0$ for all $d \ge 0$. -/
theorem floryExponent_pos (d : ℕ) : 0 < floryExponent d :=
  lt_of_lt_of_le (by norm_num) (half_le_floryExponent d)

/-- Upper bound $\nu_{\mathrm{Flory}}(d) \le 1$ for all $d \ge 1$. -/
theorem floryExponent_le_one {d : ℕ} (hd : 1 ≤ d) : floryExponent d ≤ 1 := by
  rw [floryExponent_apply]; split_ifs
  · have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd; rw [div_le_one (by positivity)]; linarith
  · norm_num

/-- Dimension antitonicity of the Flory exponent for all $d_1 \le d_2$. -/
theorem floryExponent_le_of_le {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    floryExponent d₂ ≤ floryExponent d₁ := by
  by_cases h2 : d₂ ≤ 4
  · have h1 : d₁ ≤ 4 := h.trans h2
    rw [floryExponent_apply d₂, ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn,
      floryExponent_apply d₁, ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by exact_mod_cast Nat.add_le_add_right h 2)
  · rw [floryExponent_of_four_le (by omega)]; exact half_le_floryExponent d₁

/-- Global antitonicity of `PaperLib.ProbabilityTheory.floryExponent` in the dimension $d$. -/
theorem floryExponent_antitone : Antitone floryExponent :=
  fun _ _ h ↦ floryExponent_le_of_le h

/-- `AntitoneOn` formulation of Flory exponent antitonicity on $[1, \infty)$. -/
theorem floryExponent_antitoneOn : AntitoneOn floryExponent (Set.Ici 1) :=
  fun _ _ _ _ h ↦ floryExponent_le_of_le h

/-- Mean-square end-to-end displacement $\mathbb{E}_{P_{d,n}}[\|X_n\|_2^2]$ of $n$-step
self-avoiding walks on $\mathbb{Z}^d$. -/
def sawMeanSqDisplacement (d n : ℕ) : ℝ :=
  ∫ w : SelfAvoidingWalk d n, (∑ i : Fin d, (w (Fin.last n) i : ℝ) ^ 2) ∂
    (sawUniformMeasure d n)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.sawMeanSqDisplacement`. -/
theorem sawMeanSqDisplacement_def : sawMeanSqDisplacement = fun d n ↦
    ∫ w : SelfAvoidingWalk d n, (∑ i : Fin d, (w (Fin.last n) i : ℝ) ^ 2) ∂
      (sawUniformMeasure d n) := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.sawMeanSqDisplacement`. -/
theorem sawMeanSqDisplacement_apply (d n : ℕ) : sawMeanSqDisplacement d n =
    ∫ w : SelfAvoidingWalk d n, (∑ i : Fin d, (w (Fin.last n) i : ℝ) ^ 2) ∂
      (sawUniformMeasure d n) := by rfl

/-- Finite-sum formula for `PaperLib.ProbabilityTheory.sawMeanSqDisplacement`. -/
theorem sawMeanSqDisplacement_eq_sum (d n : ℕ) : sawMeanSqDisplacement d n = (sawCount d n : ℝ)⁻¹ *
    ∑ w : SelfAvoidingWalk d n, ∑ i : Fin d, (w (Fin.last n) i : ℝ) ^ 2 := by
  rw [sawMeanSqDisplacement_apply, sawUniformMeasure_apply, integral_smul_measure,
    integral_count, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Non-negativity of `PaperLib.ProbabilityTheory.sawMeanSqDisplacement`. -/
theorem sawMeanSqDisplacement_nonneg (d n : ℕ) : 0 ≤ sawMeanSqDisplacement d n :=
  MeasureTheory.integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Vanishing of `PaperLib.ProbabilityTheory.sawMeanSqDisplacement` at $n = 0$. -/
@[simp] theorem sawMeanSqDisplacement_zero (d : ℕ) : sawMeanSqDisplacement d 0 = 0 := by
  rw [sawMeanSqDisplacement_eq_sum]; simp

/-- Non-trivial lower bound $1 \le \mathbb{E}_{P_{d,n}}[\|X_n\|_2^2]$ for $d \ge 1$ and $n \ge 1$,
ensuring non-degenerate logarithmic displacement. -/
theorem one_le_sawMeanSqDisplacement {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    1 ≤ sawMeanSqDisplacement d n := by
  have hprob := isProbabilityMeasure_sawUniform (d := d) (n := n) (Or.inl hd)
  rw [sawMeanSqDisplacement_apply]
  have hpos : (0 : Fin (n + 1)) < Fin.last n := Fin.pos_iff_ne_zero.mpr (by
    simp [Fin.ext_iff, Nat.ne_of_gt hn])
  have hwalk : ∀ w : SelfAvoidingWalk d n,
      (1 : ℝ) ≤ ∑ i : Fin d, (w (Fin.last n) i : ℝ) ^ 2 := fun w ↦ by
    have h1 := w.one_le_sum_sq_sub hpos
    simp only [SelfAvoidingWalk.apply_zero_coord, sub_zero] at h1
    exact_mod_cast h1
  have hconst : (1 : ℝ) = ∫ _ : SelfAvoidingWalk d n, (1 : ℝ) ∂(sawUniformMeasure d n) := by
    rw [integral_const, @probReal_univ _ _ _ hprob, smul_eq_mul, mul_one]
  exact hconst.trans_le
    (MeasureTheory.integral_mono (integrable_const 1) Integrable.of_finite hwalk)

/-- Ballistic upper bound $\mathbb{E}_{P_{d,n}}[\|X_n\|_2^2] \le n^2$ for all $d, n$. -/
theorem sawMeanSqDisplacement_le_sq (d n : ℕ) : sawMeanSqDisplacement d n ≤ (n : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [sawMeanSqDisplacement_eq_sum]; simp [hn.ne']
    · have hprob := isProbabilityMeasure_sawUniform (d := d) (n := n) (Or.inl hd)
      rw [sawMeanSqDisplacement_apply]
      have hpos : (0 : Fin (n + 1)) < Fin.last n := Fin.pos_iff_ne_zero.mpr (by
        simp [Fin.ext_iff, hn.ne'])
      have hwalk : ∀ w : SelfAvoidingWalk d n,
          (∑ i : Fin d, (w (Fin.last n) i : ℝ) ^ 2) ≤ (n : ℝ) ^ 2 := fun w ↦ by
        have hsq := w.sum_sq_sub_le hpos
        simp only [SelfAvoidingWalk.apply_zero_coord, sub_zero, Fin.val_last,
          Fin.val_zero, Nat.cast_zero] at hsq
        exact_mod_cast hsq
      have hconst : (∫ _ : SelfAvoidingWalk d n, (n : ℝ) ^ 2 ∂(sawUniformMeasure d n)) =
          (n : ℝ) ^ 2 := by
        rw [integral_const, @probReal_univ _ _ _ hprob, smul_eq_mul, one_mul]
      exact (MeasureTheory.integral_mono Integrable.of_finite (integrable_const _) hwalk).trans_eq
        hconst

/-- End-to-end scaling exponent predicate:
$\lim_{n \to \infty} \frac{\log \mathbb{E}_{P_{d,n}}[\|X_n\|_2^2]}{\log n} = 2\nu$. -/
def HasEndToEndScalingExponent (d : ℕ) (ν : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ Real.log (sawMeanSqDisplacement d n) / Real.log n) atTop (𝓝 (2 * ν))

/-- Definitional expansion of `PaperLib.ProbabilityTheory.HasEndToEndScalingExponent`. -/
theorem hasEndToEndScalingExponent_def : HasEndToEndScalingExponent = fun d ν ↦ Tendsto
    (fun n : ℕ ↦ Real.log (sawMeanSqDisplacement d n) / Real.log n) atTop (𝓝 (2 * ν)) := by rfl

/-- Unfolding equivalence for `PaperLib.ProbabilityTheory.HasEndToEndScalingExponent`. -/
@[grind =]
theorem hasEndToEndScalingExponent_iff (d : ℕ) (ν : ℝ) :
    HasEndToEndScalingExponent d ν ↔
      Tendsto (fun n : ℕ ↦ Real.log (sawMeanSqDisplacement d n) / Real.log n) atTop
        (𝓝 (2 * ν)) := by rfl

/-- Exact 1D mean-square displacement: $\mathbb{E}_{P_{1,n}}[\|X_n\|_2^2] = n^2$. -/
@[simp] theorem sawMeanSqDisplacement_one (n : ℕ) : sawMeanSqDisplacement 1 n = (n : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [sawMeanSqDisplacement_eq_sum]
    have hwalk : ∀ w : SelfAvoidingWalk 1 n,
        (∑ i : Fin 1, (w (Fin.last n) i : ℝ) ^ 2) = (n : ℝ) ^ 2 := fun w ↦ by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
      have h1lt : 1 < n + 1 := Nat.succ_lt_succ hn
      have hk := selfAvoidingWalk_one_dim_path hn w (Fin.last n)
      rw [Fin.val_last] at hk; set s : ℤ := w ⟨1, h1lt⟩ 0
      have hs_sq : (s : ℝ) ^ 2 = 1 := by
        have h0 := (isLatticeStep_iff).mp (w.isLatticeStep_step ⟨0, hn⟩)
        change ∑ i : Fin 1, |w ⟨1, h1lt⟩ i - w 0 i| = 1 at h0
        simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
          w.apply_zero_coord, sub_zero] at h0
        rcases (abs_eq (zero_le_one' ℤ)).mp h0 with h1 | h1 <;>
          (dsimp only [s]; rw [h1]; norm_num)
      rw [hk]; push_cast; rw [mul_pow, hs_sq, mul_one]
    have hsum : (∑ w : SelfAvoidingWalk 1 n, ∑ i : Fin 1, (w (Fin.last n) i : ℝ) ^ 2) =
        (sawCount 1 n : ℝ) * (n : ℝ) ^ 2 := by
      rw [Finset.sum_congr rfl fun w _ ↦ hwalk w, Finset.sum_const, Finset.card_univ,
        ← sawCount_def, nsmul_eq_mul]
    rw [hsum, inv_mul_cancel_left₀ (Nat.cast_pos.mpr (sawCount_pos le_rfl n)).ne']

/-- **Exact 1D Flory scaling**: in $d = 1$, the self-avoiding walk end-to-end scaling exponent
exists and equals $\nu_{\mathrm{Flory}}(1) = 1$. -/
theorem hasEndToEndScalingExponent_one : HasEndToEndScalingExponent 1 (floryExponent 1) := by
  rw [hasEndToEndScalingExponent_iff, floryExponent_one, mul_one]
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
  have hlog_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
  dsimp only; rw [sawMeanSqDisplacement_one, Real.log_pow, Nat.cast_ofNat]
  exact (mul_div_cancel_right₀ (2 : ℝ) hlog_ne).symm

/-- Negative 1D scaling theorem: 1D self-avoiding walks are ballistic ($\nu = 1$) rather than
diffusive ($\nu = 1 / 2$). -/
theorem not_hasEndToEndScalingExponent_one_half : ¬ HasEndToEndScalingExponent 1 (1 / 2) := by
  intro h
  have hEq := tendsto_nhds_unique h hasEndToEndScalingExponent_one
  rw [floryExponent_one] at hEq
  norm_num at hEq

-- Sanity example: on the Dirac space with linear penalty `L_n () = n`, `Z_1(β) = e^{-β}`,
-- `edwardsPolymerMeasure` is a probability measure, and `edwardsFreeEnergy` equals `β`.
example {β : ℝ} (hβ : 0 ≤ β) :
    let P : Measure Unit := Measure.dirac ()
    let L : ℕ → Unit → ℝ := fun n _ ↦ (n : ℝ)
    edwardsPartitionFn P (L 1) β = Real.exp (-β) ∧
    IsProbabilityMeasure (edwardsPolymerMeasure P (L 1) β) ∧
    edwardsFreeEnergy P L β = β := by
  intro P L
  have hprob := isProbabilityMeasure_edwardsPolymerMeasure P (L := L 1) measurable_const
    (fun _ ↦ Nat.cast_nonneg _) hβ
  have hfree : edwardsFreeEnergy P L β = β := by
    have htend : Tendsto (fun n : ℕ ↦ -(1 / (n : ℝ)) * Real.log (edwardsPartitionFn P (L n) β))
        atTop (𝓝 β) := by
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      dsimp only; simp only [edwardsPartitionFn_apply, P, L, integral_dirac, Real.log_exp]
      field_simp [hn_ne]
    exact htend.limUnder_eq
  exact ⟨by simp [edwardsPartitionFn_apply, P, L], hprob, hfree⟩

-- Non-degenerate two-state example: on `Bool` with uniform probability measure and penalty
-- `L false = 0`, `L true = 1`, `Z(β) = (1 + e^{-β}) / 2` is strictly between `0` and `1` for
-- `β > 0`.
example {β : ℝ} (hβ : 0 < β) :
    let P : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
    let L : Bool → ℝ := fun b ↦ if b then 1 else 0
    edwardsPartitionFn P L β = (1 + Real.exp (-β)) / 2 ∧
    0 < edwardsPartitionFn P L β ∧ edwardsPartitionFn P L β < 1 := by
  intro P L
  have hZ : edwardsPartitionFn P L β = (1 + Real.exp (-β)) / 2 := by
    rw [edwardsPartitionFn_apply, integral_smul_measure, integral_count, smul_eq_mul]
    simp only [Fintype.sum_bool, L, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero,
      Real.exp_zero, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    ring
  refine ⟨hZ, ?_, ?_⟩
  · rw [hZ]; positivity
  · rw [hZ]
    have hexp : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ)
    linarith

end FloryScaling

end PaperLib.ProbabilityTheory
