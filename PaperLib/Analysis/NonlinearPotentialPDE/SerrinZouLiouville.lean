/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.Distribution.TestFunction.Basic

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Sobolev.W1p.BoundedMeanOscillation
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.MeasureTheory.Integral.JohnNirenberg
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Serrin–Zou Liouville Theorems for Entire Nonnegative `p`-Superharmonic and `p`-Harmonic Functions

This module proves Serrin–Zou's Liouville theorems (*Acta Math.* **189** (2002), 79–142) under
standard Lean axioms for entire nonnegative `C¹` weak `p`-superharmonic and `p`-harmonic functions
on `EuclideanSpace ℝ (Fin N)` (`1 < p < ∞`, `1 ≤ N`):
1. `const_of_nonneg_weakPLaplaceSupersol_of_le`: every nonnegative `C¹` weak `p`-supersolution is
   constant when `(N : ℝ) ≤ p` (both `N < p` and `N = p`).
2. `harnack_nonneg_weakPHarmonic` & `const_of_nonneg_weakPHarmonic`: for `1 < p < N`, logarithmic
   BMO + John–Nirenberg crossover paired with negative/positive Moser iteration (via
   `TauCeti.W1p.sobolevEmbeddingTopL`) yields Moser's Harnack inequality `u x ≤ C_H * u y`,
   forcing every entire nonnegative `C¹` weak `p`-harmonic function (`1 < p < ∞`, `1 ≤ N`) to be
   constant.
3. Sharpness and non-vacuity witnesses: `const_one_isWeakPHarmonic` and the smooth positive
   nonconstant `2`-superharmonic profile `serrinZouRadialWitness x = (1 + ‖x‖^2)^{-1/2}` on `ℝ³`.

## Main declarations

* `TauCeti.PDE.logGradient_ball_integral_le`,
  `TauCeti.PDE.const_of_nonneg_weakPLaplaceSupersol_of_le`
* `TauCeti.PDE.harnack_nonneg_weakPHarmonic`, `TauCeti.PDE.const_of_nonneg_weakPHarmonic`,
  `TauCeti.PDE.const_of_nonneg_weakPHarmonic_contDiff`
* `TauCeti.PDE.const_one_isWeakPHarmonic`, `TauCeti.PDE.serrinZouRadialWitness` (with
  `laplacian_serrinZouRadialWitness`, `weakPLaplaceSupersol_serrinZouRadialWitness`,
  `not_const_serrinZouRadialWitness`, `not_weakPHarmonic_serrinZouRadialWitness`)
-/

public section
noncomputable section

open Bornology Filter Function Laplacian MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

/-! ### 1. Radial Cutoffs, `C¹` Power Calculus, and Master Power Caccioppoli Inequality -/
section Caccioppoli
variable {N : ℕ}
private lemma continuous_grad_c1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (∇ f) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
private lemma continuous_add_eps_rpow {E : Type*} [NormedAddCommGroup E] {u : E → ℝ}
    (hu : Continuous u) (hu_nn : ∀ x, 0 ≤ u x) {ε : ℝ} (_hε : 0 < ε) (r : ℝ) :
    Continuous (fun x ↦ (u x + ε) ^ r) :=
  (hu.add continuous_const).rpow_const fun x ↦ Or.inl (by dsimp; linarith [hu_nn x])
private lemma integrableOn_cont_bounded {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin N) → F} (hf : Continuous f) {A : Set (EuclideanSpace ℝ (Fin N))}
    (hAb : IsBounded A) : IntegrableOn f A volume :=
  (hf.continuousOn.integrableOn_compact hAb.isCompact_closure).mono_set subset_closure
private lemma hasCompactSupport_of_zero {E F G : Type*} [TopologicalSpace E] [Zero F] [Zero G]
    {g : E → F} (hg : HasCompactSupport g) {f : E → G} (hf : ∀ x, g x = 0 → f x = 0) :
    HasCompactSupport f := hg.mono fun x hx hgx ↦ hx (hf x hgx)
private lemma volume_real_ball_eq {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x₀ r) = r ^ N * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos volume x₀ hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le N), ← measureReal_def]
private lemma lintegral_enorm_rpow_eq_ofReal {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {F : Type*} [NormedAddCommGroup F] {p : ℝ} (hp : 0 ≤ p) {g : E → F}
    (hint : Integrable (fun x ↦ ‖g x‖ ^ p) μ) :
    ∫⁻ x, ‖g x‖ₑ ^ p ∂μ = ENNReal.ofReal (∫ x, ‖g x‖ ^ p ∂μ) := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity)
    hint.aestronglyMeasurable, ENNReal.ofReal_toReal ((hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun _ ↦ by positivity)).mp hint.2).ne]
  exact lintegral_congr fun x ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp]
private lemma norm_lp_eq_integral_rpow {N : ℕ} {F : Type*} [NormedAddCommGroup F] {p : ℝ}
    (hp : 0 < p) {g : EuclideanSpace ℝ (Fin N) → F} (hg : Continuous g)
    (hg_cs : HasCompactSupport g) {S : Lp F (ENNReal.ofReal p)
      (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set _))}
    (hS : (S : EuclideanSpace ℝ (Fin N) → F) =ᵐ[volume] g) :
    (∫ x, ‖g x‖ ^ p) ^ (1 / p) = ‖S‖ := by
  have hp_int : Integrable (fun x ↦ ‖g x‖ ^ p) volume := (hg.norm.rpow_const fun _ ↦ Or.inr
    hp.le).integrable_of_hasCompactSupport
    (hasCompactSupport_of_zero hg_cs fun x hx ↦ by simp [hx, Real.zero_rpow hp.ne'])
  have hS_top : (S : EuclideanSpace ℝ (Fin N) → F) =ᵐ[volume.restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set _)] g := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hS
  rw [Lp.norm_def, eLpNorm_congr_ae hS_top, Opens.coe_top, Measure.restrict_univ,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
      hg.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le,
    lintegral_enorm_rpow_eq_ofReal hp.le hp_int, ENNReal.ofReal_rpow_of_nonneg
      (integral_nonneg fun _ ↦ by positivity) (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
private lemma exists_radial_cutoff_ball (N : ℕ) :
    ∃ C_η : ℝ, 0 < C_η ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {r R : ℝ}, 0 ≤ r → r < R →
      ∃ η : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧ (∀ x ∈ closedBall x₀ r, η x = 1) ∧
        tsupport η ⊆ ball x₀ R ∧ (∀ x, ‖∇ η x‖ ≤ C_η / (R - r)) ∧
        (∀ x ∉ ball x₀ R \ ball x₀ r, ∇ η x = 0) := by
  obtain ⟨c₀, _, hcut⟩ :=
    TauCeti.exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ (Fin N))
  refine ⟨2 * c₀ + 1, by positivity, fun x₀ r R hr hrR ↦ ?_⟩
  set R' : ℝ := (r + R) / 2
  have hrR' : r < R' := by dsimp only [R']; linarith
  have hR'R : R' < R := by dsimp only [R']; linarith
  obtain ⟨η, hη_cd, hη_rng, hη_one, hη_tsupp, hη_grad, -⟩ := hcut x₀ hr hrR'
  have hts_ball : tsupport η ⊆ ball x₀ R := hη_tsupp.trans (closedBall_subset_ball hR'R)
  refine ⟨η, hη_cd, (isCompact_closedBall x₀ R').of_isClosed_subset (isClosed_tsupport η) hη_tsupp,
    fun x ↦ hη_rng (mem_range_self x), hη_one, hts_ball, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · have hRr := sub_pos.mpr hrR
    have heq : c₀ / (R' - r) = 2 * c₀ / (R - r) := by
      rw [show R' - r = (R - r) / 2 by dsimp only [R']; ring]; field_simp
    exact ((hη_grad x).trans_eq heq).trans (by gcongr; linarith)
  · simp only [Set.mem_sdiff, not_and, not_not] at hx
    by_cases hxR : x ∈ ball x₀ R
    · have hev : η =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := eventually_of_mem (isOpen_ball.mem_nhds (hx hxR))
        fun y hy ↦ hη_one (ball_subset_closedBall hy)
      rw [gradient, hev.fderiv_eq, fderiv_const_apply, map_zero]
    · rw [gradient, fderiv_of_notMem_tsupport ℝ fun h ↦ hxR (hts_ball h), map_zero]
private lemma integral_norm_grad_cutoff_annulus_le {N : ℕ} {p C_η r : ℝ} (hp : 0 ≤ p)
    (hC_η : 0 < C_η) (hr : 0 < r) {x₀ : EuclideanSpace ℝ (Fin N)} {η : EuclideanSpace ℝ (Fin N) → ℝ}
    (hη : ContDiff ℝ 1 η) (hη_grad : ∀ x, ‖∇ η x‖ ≤ C_η / (2 * r - r)) :
    ∫ x in ball x₀ (2 * r) \ ball x₀ r, ‖∇ η x‖ ^ p ≤
      C_η ^ p * r ^ (-p) * volume.real (ball x₀ (2 * r)) := by
  set A := ball x₀ (2 * r) \ ball x₀ r; have hAb : IsBounded A := isBounded_ball.subset sdiff_subset
  calc ∫ x in A, ‖∇ η x‖ ^ p ≤ ∫ _ in A, (C_η / r) ^ p := integral_mono (integrableOn_cont_bounded
        ((continuous_grad_c1 hη).norm.rpow_const fun _ ↦ Or.inr hp) hAb) (integrableOn_const
        hAb.measure_lt_top.ne) fun x ↦ Real.rpow_le_rpow (norm_nonneg _)
        (by simpa [show 2 * r - r = r by ring] using hη_grad x) hp
    _ = volume.real A * (C_η / r) ^ p := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ volume.real (ball x₀ (2 * r)) * (C_η / r) ^ p := mul_le_mul_of_nonneg_right
        (measureReal_mono sdiff_subset measure_ball_lt_top.ne) (by positivity)
    _ = _ := by rw [Real.div_rpow hC_η.le hr.le, div_eq_mul_inv, Real.rpow_neg hr.le]; ring
private lemma contDiff_one_add_const_rpow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (hu_nn : ∀ x, 0 ≤ u x) {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    ContDiff ℝ 1 (fun x ↦ (u x + ε) ^ r) ∧
      ∀ x, ∇ (fun y ↦ (u y + ε) ^ r) x = (r * (u x + ε) ^ (r - 1)) • ∇ u x := by
  have hw_pos : ∀ x, 0 < u x + ε := fun x ↦ by linarith [hu_nn x]
  have hfd : ∀ x, HasFDerivAt (fun y ↦ (u y + ε) ^ r)
      ((r * (u x + ε) ^ (r - 1)) • fderiv ℝ u x) x := fun x ↦
    ((Real.hasDerivAt_rpow_const (Or.inl (hw_pos x).ne')).comp_hasFDerivAt x
      ((hu.differentiable one_ne_zero x).hasFDerivAt.add_const ε)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun x ↦ (hfd x).differentiableAt, ?_⟩,
    fun x ↦ by rw [gradient, gradient, (hfd x).fderiv, map_smul]⟩
  have hcont : Continuous (fun x ↦ (r * (u x + ε) ^ (r - 1)) • fderiv ℝ u x) :=
    continuous_smul.comp ((continuous_mul.comp (continuous_const.prodMk
      (continuous_add_eps_rpow hu.continuous hu_nn hε _))).prodMk
      (hu.continuous_fderiv one_ne_zero))
  simpa only [show fderiv ℝ (fun y ↦ (u y + ε) ^ r) = fun x ↦
    (r * (u x + ε) ^ (r - 1)) • fderiv ℝ u x from funext fun x ↦ (hfd x).fderiv] using hcont
private lemma contDiff_pow_mul_rpow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {u η : E → ℝ} (hu : ContDiff ℝ 1 u) (hu_nn : ∀ x, 0 ≤ u x) {ε : ℝ}
    (hε : 0 < ε) (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) {m : ℕ} (hm : m ≠ 0) (r : ℝ) :
    ContDiff ℝ 1 (fun x ↦ η x ^ m * (u x + ε) ^ r) ∧
      HasCompactSupport (fun x ↦ η x ^ m * (u x + ε) ^ r) ∧
      tsupport (fun x ↦ η x ^ m * (u x + ε) ^ r) ⊆ tsupport η ∧
      ∀ x, ∇ (fun y ↦ η y ^ m * (u y + ε) ^ r) x =
        ((m : ℝ) * η x ^ (m - 1) * (u x + ε) ^ r) • ∇ η x +
          (r * η x ^ m * (u x + ε) ^ (r - 1)) • ∇ u x := by
  obtain ⟨hr_cd, hr_grad⟩ := contDiff_one_add_const_rpow hu hu_nn hε r
  have hηm_ts : tsupport (fun x ↦ η x ^ m) ⊆ tsupport η := closure_mono <|
    support_subset_iff'.mpr fun x hx ↦ by simp [notMem_support.mp hx, zero_pow hm]
  refine ⟨(hη.pow m).mul hr_cd, (hηc.comp_left (zero_pow hm)).mul_right,
    (tsupport_mul_subset_left (f := fun x ↦ η x ^ m) (g := fun x ↦ (u x + ε) ^ r)).trans hηm_ts,
    fun x ↦ ?_⟩
  have hmul : HasFDerivAt (fun y ↦ η y ^ m * (u y + ε) ^ r) (η x ^ m • fderiv ℝ (fun y ↦
      (u y + ε) ^ r) x + (u x + ε) ^ r • ((m : ℝ) * η x ^ (m - 1)) • fderiv ℝ η x) x :=
    (((by simpa [nsmul_eq_mul] using (hη.differentiable one_ne_zero x).hasFDerivAt.pow m :
      HasFDerivAt (fun y ↦ η y ^ m) (((m : ℝ) * η x ^ (m - 1)) • fderiv ℝ η x) x).mul
      (hr_cd.differentiable one_ne_zero x).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl))
  rw [gradient, hmul.fderiv, map_add, map_smul, map_smul, map_smul, ← gradient, hr_grad x,
    ← gradient]
  simp only [smul_smul, mul_comm ((u x + ε) ^ r), mul_assoc]; rw [add_comm]; congr 1; ring_nf
private lemma pow_pred_rpow_conj_le {p : ℝ} {m : ℕ} (hp1 : 1 < p) (hm : p ≤ (m : ℝ))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (t ^ (m - 1)) ^ (p / (p - 1)) ≤ t ^ m := by
  have hp0 : 0 < p := zero_lt_one.trans hp1; have hp1' : 0 < p - 1 := sub_pos.mpr hp1
  have hm2 : 2 ≤ m := by exact_mod_cast (hp1.trans_le hm : (1 : ℝ) < m)
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · rw [zero_pow (by omega), Real.zero_rpow (div_pos hp0 hp1').ne', zero_pow (by omega)]
  · rw [← Real.rpow_natCast t (m - 1), ← Real.rpow_mul ht0, ← Real.rpow_natCast t m]
    refine Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 ?_
    rw [Nat.cast_sub (by omega), Nat.cast_one, ← mul_div_assoc, le_div_iff₀ hp1']; nlinarith
private lemma rpow_add_le_two_rpow' {p a b : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) :=
  (Real.rpow_le_rpow (add_nonneg ha hb) (by linarith [le_max_left a b, le_max_right a b]) hp).trans
    ((Real.mul_rpow zero_le_two (ha.trans (le_max_left a b))).trans_le (mul_le_mul_of_nonneg_left
      (by rcases le_total a b with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;>
        linarith [Real.rpow_nonneg ha p, Real.rpow_nonneg hb p]) (Real.rpow_nonneg zero_le_two p)))
private lemma norm_smul_pow_rpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c t w a p : ℝ) (ht : 0 ≤ t) (hw : 0 < w) (k : ℕ) (z : E) :
    ‖(c * t ^ k * w ^ a) • z‖ ^ p = |c| ^ p * (t ^ k) ^ p * w ^ (a * p) * ‖z‖ ^ p := by
  have h1 : 0 ≤ |c| * t ^ k := mul_nonneg (abs_nonneg c) (pow_nonneg ht k)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht k),
    abs_of_nonneg (Real.rpow_nonneg hw.le a),
    Real.mul_rpow (mul_nonneg h1 (Real.rpow_nonneg hw.le a)) (norm_nonneg z),
    Real.mul_rpow h1 (Real.rpow_nonneg hw.le a), Real.mul_rpow (abs_nonneg c) (pow_nonneg ht k),
    ← Real.rpow_mul hw.le]
private lemma integrable_inner_pLaplaceVec_gradient_c1 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {p : ℝ} (hp1 : 1 < p) {u φ : E → ℝ}
    (hu : ContDiff ℝ 1 u) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    Integrable (fun x ↦ ⟪pLaplaceVec p (∇ u x), ∇ φ x⟫_ℝ) μ :=
  (((continuous_pLaplaceVec hp1).comp (continuous_grad_c1 hu)).inner
    (continuous_grad_c1 hφ)).integrable_of_hasCompactSupport
    (hasCompactSupport_of_zero (hφc.fderiv ℝ) fun x hx ↦ by simp [gradient, hx])
private lemma integrable_pow_mul_rpow_norm_grad {p : ℝ} (hp : 0 ≤ p)
    {u η : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ 1 u) (hu_nn : ∀ x, 0 ≤ u x)
    {ε : ℝ} (hε : 0 < ε) (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    {m : ℕ} (hm : m ≠ 0) (r : ℝ) :
    Integrable (fun x ↦ η x ^ m * (u x + ε) ^ r * ‖∇ u x‖ ^ p) :=
  (((hη.continuous.pow m).mul (continuous_add_eps_rpow hu.continuous hu_nn hε r)).mul
    ((continuous_grad_c1 hu).norm.rpow_const fun _ ↦ Or.inr hp)).integrable_of_hasCompactSupport
    (hasCompactSupport_of_zero hηc fun x hx ↦ by simp [hx, zero_pow hm])
private lemma caccioppoli_of_test_ineq {p : ℝ} (hp1 : 1 < p)
    {u η : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ 1 u) (hu_nn : ∀ x, 0 ≤ u x)
    {ε : ℝ} (hε : 0 < ε) (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) {A : Set (EuclideanSpace ℝ (Fin N))} (hAm : MeasurableSet A)
    (hAb : IsBounded A) (hηA : ∀ x ∉ A, ∇ η x = 0) {m : ℕ} (hm : p ≤ (m : ℝ)) {β : ℝ} (hβ : β ≠ 0)
    (htest : (0 : ℝ) ≤ (if β < 0 then 1 else -1 : ℝ) *
      ∫ x, ⟪pLaplaceVec p (∇ u x), ∇ (fun y ↦ η y ^ m * (u y + ε) ^ β) x⟫_ℝ) :
    (|β| * ∫ x, η x ^ m * (u x + ε) ^ (β - 1) * ‖∇ u x‖ ^ p ≤
      (m : ℝ) * (∫ x in A, η x ^ m * (u x + ε) ^ (β - 1) * ‖∇ u x‖ ^ p) ^ ((p - 1) / p) *
        (∫ x in A, (u x + ε) ^ (β + p - 1) * ‖∇ η x‖ ^ p) ^ (1 / p)) ∧
    (∫ x, η x ^ m * (u x + ε) ^ (β - 1) * ‖∇ u x‖ ^ p ≤
      ((m : ℝ) / |β|) ^ p * ∫ x in A, (u x + ε) ^ (β + p - 1) * ‖∇ η x‖ ^ p) := by
  have hp0 := zero_lt_one.trans hp1; have hp1' := sub_pos.mpr hp1
  have hm1 : 1 < m := by exact_mod_cast (hp1.trans_le hm : (1 : ℝ) < m)
  have hm_ne : m ≠ 0 := by omega
  set w := fun x ↦ u x + ε; have hw_pos : ∀ x, 0 < w x := fun x ↦ by dsimp [w]; linarith [hu_nn x]
  obtain ⟨_, _, _, hgrad_φ⟩ := contDiff_pow_mul_rpow hu hu_nn hε hη hηc hm_ne β
  have hi1 : Integrable (fun x ↦ η x ^ (m - 1) * w x ^ β * ⟪pLaplaceVec p (∇ u x), ∇ η x⟫_ℝ) :=
    (((hη.continuous.pow (m - 1)).mul (continuous_add_eps_rpow hu.continuous hu_nn hε β)).mul
      (((continuous_pLaplaceVec hp1).comp (continuous_grad_c1 hu)).inner
        (continuous_grad_c1 hη))).integrable_of_hasCompactSupport
      (hasCompactSupport_of_zero (hηc.fderiv ℝ) fun x hx ↦ by simp [gradient, hx])
  have hi2 := integrable_pow_mul_rpow_norm_grad hp0.le hu hu_nn hε hη hηc hm_ne (β - 1)
  have hi_abs : Integrable (fun x ↦ η x ^ (m - 1) * w x ^ β * ‖∇ u x‖ ^ (p - 1) * ‖∇ η x‖) :=
    ((((hη.continuous.pow (m - 1)).mul (continuous_add_eps_rpow hu.continuous hu_nn hε β)).mul
      ((continuous_grad_c1 hu).norm.rpow_const fun _ ↦ Or.inr hp1'.le)).mul
      (continuous_grad_c1 hη).norm).integrable_of_hasCompactSupport
      (hasCompactSupport_of_zero (hηc.fderiv ℝ) fun x hx ↦ by simp [gradient, hx])
  have hcore : |β| * ∫ x, η x ^ m * w x ^ (β - 1) * ‖∇ u x‖ ^ p ≤
      (m : ℝ) * ∫ x, η x ^ (m - 1) * w x ^ β * ‖∇ u x‖ ^ (p - 1) * ‖∇ η x‖ := by
    rw [show (fun x ↦ ⟪pLaplaceVec p (∇ u x), ∇ (fun y ↦ η y ^ m * w y ^ β) x⟫_ℝ) = fun x ↦
      (m : ℝ) * (η x ^ (m - 1) * w x ^ β * ⟪pLaplaceVec p (∇ u x), ∇ η x⟫_ℝ) +
        β * (η x ^ m * w x ^ (β - 1) * ‖∇ u x‖ ^ p) from funext fun x ↦ by
      rw [hgrad_φ x, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        inner_pLaplaceVec_self hp1]; ring, integral_add (hi1.const_mul _) (hi2.const_mul _),
      integral_const_mul, integral_const_mul] at htest
    have h_abs := abs_le.mp <| (norm_integral_le_integral_norm _).trans (integral_mono hi1.norm
      hi_abs fun x ↦ by rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg
        (hη01 x).1 _), abs_of_nonneg (Real.rpow_nonneg (hw_pos x).le _)]; exact
        (mul_le_mul_of_nonneg_left (abs_inner_pLaplaceVec_le hp1 _ _) (mul_nonneg (pow_nonneg
          (hη01 x).1 _) (Real.rpow_nonneg (hw_pos x).le _))).trans_eq (by ring))
    rcases lt_or_gt_of_ne hβ with hlt | hgt
    · simp only [hlt, ↓reduceIte, one_mul] at htest; rw [abs_of_neg hlt]
      linarith [mul_le_mul_of_nonneg_left h_abs.2 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    · simp only [hgt.not_gt, ↓reduceIte, neg_one_mul] at htest; rw [abs_of_pos hgt]
      linarith [mul_le_mul_of_nonneg_left h_abs.1 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hconj : Real.HolderConjugate (p / (p - 1)) p := Real.holderConjugate_iff.mpr
    ⟨by rw [one_lt_div hp1']; linarith, by field_simp [hp0.ne', hp1'.ne']; ring⟩
  have : IsFiniteMeasure (volume.restrict A) := ⟨by simpa using hAb.measure_lt_top⟩
  let f₁ : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun x ↦ η x ^ (m - 1) * w x ^ ((β - 1) * (p - 1) / p) * ‖∇ u x‖ ^ (p - 1)
  let f₂ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ w x ^ ((β + p - 1) / p) * ‖∇ η x‖
  have hf₁_cont : Continuous f₁ := ((hη.continuous.pow (m - 1)).mul (continuous_add_eps_rpow
    hu.continuous hu_nn hε _)).mul ((continuous_grad_c1 hu).norm.rpow_const fun _ ↦ Or.inr hp1'.le)
  have hf₂_cont : Continuous f₂ :=
    (continuous_add_eps_rpow hu.continuous hu_nn hε _).mul (continuous_grad_c1 hη).norm
  have mk_memLp : ∀ {g : EuclideanSpace ℝ (Fin N) → ℝ}, Continuous g → ∀ q : ℝ,
      MemLp g (ENNReal.ofReal q) (volume.restrict A) := fun hg q ↦ by
    obtain ⟨B, hB⟩ := hAb.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
    exact MemLp.of_bound hg.aestronglyMeasurable.restrict B
      (ae_restrict_mem hAm |>.mono fun x hx ↦ hB x (subset_closure hx))
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hconj (Eventually.of_forall fun x ↦
    mul_nonneg (mul_nonneg (pow_nonneg (hη01 x).1 _) (Real.rpow_nonneg (hw_pos x).le _))
      (Real.rpow_nonneg (norm_nonneg _) _)) (Eventually.of_forall fun x ↦
    mul_nonneg (Real.rpow_nonneg (hw_pos x).le _) (norm_nonneg _))
    (mk_memLp hf₁_cont _) (mk_memLp hf₂_cont _)
  have hf₁₂_eq : (fun x ↦ f₁ x * f₂ x) =
      fun x ↦ η x ^ (m - 1) * w x ^ β * ‖∇ u x‖ ^ (p - 1) * ‖∇ η x‖ := funext fun x ↦ by
    have hw_eq : w x ^ ((β - 1) * (p - 1) / p) * w x ^ ((β + p - 1) / p) = w x ^ β := by
      rw [← Real.rpow_add (hw_pos x)]; congr 1; field_simp [hp0.ne']; ring
    dsimp only [f₁, f₂]; linear_combination η x ^ (m - 1) * ‖∇ u x‖ ^ (p - 1) * ‖∇ η x‖ * hw_eq
  have hf₁_pow : ∀ x, f₁ x ^ (p / (p - 1)) ≤ η x ^ m * w x ^ (β - 1) * ‖∇ u x‖ ^ p := fun x ↦ by
    dsimp only [f₁]; rw [Real.mul_rpow (mul_nonneg (pow_nonneg (hη01 x).1 _)
        (Real.rpow_nonneg (hw_pos x).le _)) (Real.rpow_nonneg (norm_nonneg _) _),
      Real.mul_rpow (pow_nonneg (hη01 x).1 _) (Real.rpow_nonneg (hw_pos x).le _),
      ← Real.rpow_mul (hw_pos x).le, ← Real.rpow_mul (norm_nonneg _),
      show (β - 1) * (p - 1) / p * (p / (p - 1)) = β - 1 by field_simp [hp0.ne', hp1'.ne'],
      show (p - 1) * (p / (p - 1)) = p by field_simp [hp1'.ne']]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_pred_rpow_conj_le hp1 hm (hη01 x).1 (hη01 x).2) (Real.rpow_nonneg (hw_pos x).le _))
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hf₂_int_eq : (∫ x in A, f₂ x ^ p) = ∫ x in A, w x ^ (β + p - 1) * ‖∇ η x‖ ^ p :=
    setIntegral_congr_fun hAm fun x _ ↦ by dsimp only [f₂]; rw [Real.mul_rpow
      (Real.rpow_nonneg (hw_pos x).le _) (norm_nonneg _), ← Real.rpow_mul (hw_pos x).le,
      div_mul_cancel₀ _ hp0.ne']
  have hJ1 : (∫ x in A, f₁ x ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) ≤
      (∫ x in A, η x ^ m * w x ^ (β - 1) * ‖∇ u x‖ ^ p) ^ ((p - 1) / p) := by
    rw [one_div_div]; exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (mul_nonneg
      (mul_nonneg (pow_nonneg (hη01 _).1 _) (Real.rpow_nonneg (hw_pos _).le _))
      (Real.rpow_nonneg (norm_nonneg _) _)) _) (integral_mono (integrableOn_cont_bounded
        (hf₁_cont.rpow_const fun _ ↦ Or.inr (div_pos hp0 hp1').le) hAb)
        hi2.integrableOn hf₁_pow) (by positivity)
  have hpart1 : |β| * ∫ x, η x ^ m * w x ^ (β - 1) * ‖∇ u x‖ ^ p ≤
      (m : ℝ) * (∫ x in A, η x ^ m * w x ^ (β - 1) * ‖∇ u x‖ ^ p) ^ ((p - 1) / p) *
        (∫ x in A, w x ^ (β + p - 1) * ‖∇ η x‖ ^ p) ^ (1 / p) := by
    rw [show ∫ x, η x ^ (m - 1) * w x ^ β * ‖∇ u x‖ ^ (p - 1) * ‖∇ η x‖ = ∫ x in A, f₁ x * f₂ x
      by rw [hf₁₂_eq]; exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [hηA x hx]).symm] at hcore
    have hhold' : ∫ x in A, f₁ x * f₂ x ≤ (∫ x in A, η x ^ m * w x ^ (β - 1) * ‖∇ u x‖ ^ p) ^
        ((p - 1) / p) * (∫ x in A, w x ^ (β + p - 1) * ‖∇ η x‖ ^ p) ^ (1 / p) := by
      refine hhold.trans ?_; rw [hf₂_int_eq]; exact mul_le_mul_of_nonneg_right hJ1
        (Real.rpow_nonneg (integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (hw_pos x).le _)
          (Real.rpow_nonneg (norm_nonneg _) _)) _)
    exact (hcore.trans (mul_le_mul_of_nonneg_left hhold' (Nat.cast_nonneg m))).trans_eq (by ring)
  refine ⟨hpart1, ?_⟩
  set I := ∫ x, η x ^ m * w x ^ (β - 1) * ‖∇ u x‖ ^ p
  set J := ∫ x in A, w x ^ (β + p - 1) * ‖∇ η x‖ ^ p
  have hI_nn : 0 ≤ I := integral_nonneg fun x ↦ by
    have := (hη01 x).1; have := (hw_pos x).le; positivity
  have hJ_nn : 0 ≤ J := integral_nonneg fun x ↦ by have := (hw_pos x).le; positivity
  rcases eq_or_lt_of_le hI_nn with hI0 | hI_pos
  · rw [← hI0]; positivity
  · have hIA : ∫ x in A, η x ^ m * w x ^ (β - 1) * ‖∇ u x‖ ^ p ≤ I := setIntegral_le_integral hi2
      (Eventually.of_forall fun x ↦ by have := (hη01 x).1; have := (hw_pos x).le; positivity)
    have hIp := hpart1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (integral_nonneg fun x ↦ by
        have := (hη01 x).1; have := (hw_pos x).le; positivity) hIA (by positivity))
      (Nat.cast_nonneg m)) (by positivity))
    have hIpow : I = I ^ (1 / p) * I ^ ((p - 1) / p) := by rw [← Real.rpow_add hI_pos,
      show 1 / p + (p - 1) / p = 1 by field_simp [hp0.ne']; ring, Real.rpow_one]
    have hdiv : |β| * I ^ (1 / p) ≤ (m : ℝ) * J ^ (1 / p) := le_of_mul_le_mul_right (by
      rw [mul_assoc, ← hIpow]; exact hIp.trans_eq (by ring))
      (Real.rpow_pos_of_pos hI_pos ((p - 1) / p))
    have hI1p : I ^ (1 / p) ≤ ((m : ℝ) / |β|) * J ^ (1 / p) :=
      ((le_div_iff₀' (abs_pos.mpr hβ)).mpr hdiv).trans_eq (by ring)
    exact (by rw [← Real.rpow_mul hI_nn, one_div_mul_cancel hp0.ne', Real.rpow_one] :
      I = (I ^ (1 / p)) ^ p).trans_le ((Real.rpow_le_rpow (Real.rpow_nonneg hI_nn _) hI1p
      hp0.le).trans_eq (by rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hJ_nn _),
      ← Real.rpow_mul hJ_nn, one_div_mul_cancel hp0.ne', Real.rpow_one]))
private lemma caccioppoli_supersol {p : ℝ} (hp1 : 1 < p)
    {u η : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ 1 u) (hu_nn : ∀ x, 0 ≤ u x)
    (hu_sup : ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) → 0 ≤ ∫ x, ⟪pLaplaceVec p (∇ u x), ∇ φ x⟫_ℝ)
    {ε : ℝ} (hε : 0 < ε) (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) {A : Set (EuclideanSpace ℝ (Fin N))} (hAm : MeasurableSet A)
    (hAb : IsBounded A) (hηA : ∀ x ∉ A, ∇ η x = 0) {m : ℕ} (hm : p ≤ (m : ℝ)) {β : ℝ} (hβ : β < 0) :
    (|β| * ∫ x, η x ^ m * (u x + ε) ^ (β - 1) * ‖∇ u x‖ ^ p ≤
      (m : ℝ) * (∫ x in A, η x ^ m * (u x + ε) ^ (β - 1) * ‖∇ u x‖ ^ p) ^ ((p - 1) / p) *
        (∫ x in A, (u x + ε) ^ (β + p - 1) * ‖∇ η x‖ ^ p) ^ (1 / p)) ∧
    (∫ x, η x ^ m * (u x + ε) ^ (β - 1) * ‖∇ u x‖ ^ p ≤
      ((m : ℝ) / |β|) ^ p * ∫ x in A, (u x + ε) ^ (β + p - 1) * ‖∇ η x‖ ^ p) := by
  have hm1 : 1 < m := by exact_mod_cast (hp1.trans_le hm : (1 : ℝ) < m)
  obtain ⟨hcd, hcs, _, _⟩ := contDiff_pow_mul_rpow hu hu_nn hε hη hηc (Nat.zero_lt_of_lt hm1).ne' β
  refine caccioppoli_of_test_ineq hp1 hu hu_nn hε hη hηc hη01 hAm hAb hηA hm hβ.ne (by
    simp only [hβ, ↓reduceIte, one_mul]; exact hu_sup _ hcd hcs fun x ↦
      mul_nonneg (pow_nonneg (hη01 x).1 m) (Real.rpow_nonneg (by linarith [hu_nn x]) _))

end Caccioppoli

/-! ### 2. Logarithmic Gradient Decay and Superharmonic Liouville (`N ≤ p`) -/
section SuperharmonicLiouville
variable {N : ℕ}
private lemma norm_inv_smul_gradient_rpow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {u : E → ℝ} (hu_nn : ∀ x, 0 ≤ u x) {ε p : ℝ}
    (_hε : 0 < ε) (x : E) :
    ‖(u x + ε)⁻¹ • ∇ u x‖ ^ p = (u x + ε) ^ (-p) * ‖∇ u x‖ ^ p := by
  have hw : 0 < u x + ε := by linarith [hu_nn x]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw),
    Real.mul_rpow (inv_nonneg.mpr hw.le) (norm_nonneg _), Real.inv_rpow hw.le, Real.rpow_neg hw.le]
/-- **Logarithmic Caccioppoli energy bound on balls**: for every `1 < p < ∞`, any `C¹` weak
`p`-supersolution `u ≥ 0` on `ℝ^N`, and any `ε > 0`, `x₀ ∈ ℝ^N`, `r > 0`,
`∫_{B(x₀, r)} ‖(u + ε)⁻¹ • ∇u‖^p ≤ C r^{N - p}` with `C = C(N, p)`. -/
theorem logGradient_ball_integral_le {p : ℝ} (hp1 : 1 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ}, ContDiff ℝ 1 u → (∀ x, 0 ≤ u x) →
        (∀ φ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
          (∀ x, 0 ≤ φ x) → 0 ≤ ∫ x, ⟪pLaplaceVec p (∇ u x), ∇ φ x⟫_ℝ) →
        ∀ {ε : ℝ}, 0 < ε → ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ}, 0 < r →
          ∫ x in ball x₀ r, ‖(u x + ε)⁻¹ • ∇ u x‖ ^ p ≤ C * r ^ ((N : ℝ) - p) := by
  have hp0 := zero_lt_one.trans hp1; obtain ⟨C_η, hC_η, hcut⟩ := exists_radial_cutoff_ball N
  set m := Nat.ceil p + 1
  have hm : p ≤ (m : ℝ) := (Nat.le_ceil p).trans (by exact_mod_cast Nat.le_succ _)
  set ω_N := volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hω_pos : 0 < ω_N := measureReal_ball_pos volume 0 one_pos
  set C := ((m : ℝ) / (p - 1)) ^ p * (C_η ^ p * (2 : ℝ) ^ N * ω_N)
  refine ⟨C, by positivity, fun {u} hu hu_nn hu_sup {ε} hε x₀ {r} hr ↦ ?_⟩
  obtain ⟨η, hη_cd, hη_cs, hη01, hη_one, _, hη_grad, hη_ann⟩ :=
    hcut x₀ hr.le (by linarith : r < 2 * r)
  have hη1_cd : ContDiff ℝ 1 η := hη_cd.of_le (by simp); set A := ball x₀ (2 * r) \ ball x₀ r
  have hcac := (caccioppoli_supersol hp1 hu hu_nn hu_sup hε hη1_cd hη_cs hη01
    (measurableSet_ball.diff measurableSet_ball) (isBounded_ball.subset sdiff_subset) hη_ann hm
    (show 1 - p < 0 by linarith)).2
  rw [show 1 - p - 1 = -p by ring, show 1 - p + p - 1 = 0 by ring,
    show |1 - p| = p - 1 by rw [abs_of_neg (by linarith)]; ring] at hcac
  simp_rw [Real.rpow_zero, one_mul] at hcac
  have hball_le : ∫ x in ball x₀ r, ‖(u x + ε)⁻¹ • ∇ u x‖ ^ p ≤
      ∫ x, η x ^ m * (u x + ε) ^ (-p) * ‖∇ u x‖ ^ p := (setIntegral_congr_fun measurableSet_ball
    fun x hx ↦ by rw [hη_one x (ball_subset_closedBall hx), one_pow, one_mul,
      norm_inv_smul_gradient_rpow hu_nn hε x]).trans_le (setIntegral_le_integral
    (integrable_pow_mul_rpow_norm_grad hp0.le hu hu_nn hε hη1_cd hη_cs (by dsimp [m]; omega) (-p))
    (Eventually.of_forall fun x ↦ mul_nonneg (mul_nonneg (pow_nonneg (hη01 x).1 m)
      (Real.rpow_nonneg (by linarith [hu_nn x]) _)) (Real.rpow_nonneg (norm_nonneg _) _)))
  have hA_le := integral_norm_grad_cutoff_annulus_le (x₀ := x₀) hp0.le hC_η hr hη1_cd hη_grad
  rw [volume_real_ball_eq x₀ (by positivity), mul_pow] at hA_le
  have hr_pow : r ^ (-p) * r ^ N = r ^ ((N : ℝ) - p) := by
    rw [← Real.rpow_natCast r N, ← Real.rpow_add hr]; congr 1; ring
  refine (hball_le.trans <| hcac.trans <| mul_le_mul_of_nonneg_left hA_le (by positivity)).trans_eq
    ?_
  dsimp only [C]; linear_combination ((m : ℝ) / (p - 1)) ^ p * C_η ^ p * (2 : ℝ) ^ N * ω_N * hr_pow
private lemma const_of_ball_integral_logGrad_eq_zero {p : ℝ} (hp1 : 1 < p)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ 1 u) (hu_nn : ∀ x, 0 ≤ u x)
    (hzero : ∀ r₀ : ℝ, 0 < r₀ → ∫ x in ball 0 r₀, ‖(u x + 1)⁻¹ • ∇ u x‖ ^ p = 0) :
    ∃ c : ℝ, ∀ x, u x = c := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hcont : Continuous (fun x ↦ ‖(u x + 1)⁻¹ • ∇ u x‖ ^ p) :=
    (((hu.continuous.add continuous_const).inv₀ fun x ↦ by dsimp; linarith [hu_nn x]).smul
      (continuous_grad_c1 hu)).norm.rpow_const fun _ ↦ Or.inr hp0.le
  have hG0 : ∀ x : EuclideanSpace ℝ (Fin N), ∇ u x = 0 := fun x ↦ by
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (integrableOn_cont_bounded hcont isBounded_ball)).mp (hzero (‖x‖ + 1) (by positivity))
    have hpt : ‖(u x + 1)⁻¹ • ∇ u x‖ ^ p = 0 := Measure.eqOn_open_of_ae_eq hae isOpen_ball
      hcont.continuousOn continuousOn_const (by rw [mem_ball, dist_zero_right]; linarith)
    have hnorm0 : ‖(u x + 1)⁻¹ • ∇ u x‖ = 0 := by
      by_contra hne; exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _)
        (Ne.symm hne)) p).ne' hpt
    exact (smul_eq_zero.mp (norm_eq_zero.mp hnorm0)).resolve_left
      (inv_ne_zero (by linarith [hu_nn x]))
  exact ⟨u 0, fun x ↦ isOpen_univ.is_const_of_fderiv_eq_zero isPreconnected_univ
    (hu.differentiable one_ne_zero).differentiableOn (fun y _ ↦ (InnerProductSpace.toDual ℝ
      _).symm.injective (by simpa [gradient] using hG0 y)) (mem_univ x) (mem_univ 0)⟩
/-- **Serrin–Zou Superharmonic Liouville Theorem (`N ≤ p`)**: For `1 < p < ∞` and `(N : ℝ) ≤ p`,
every entire nonnegative `C¹` weak `p`-supersolution `u : EuclideanSpace ℝ (Fin N) → ℝ`
(`0 ≤ ∫ ⟪J_p(∇u), ∇φ⟫` for all nonnegative `φ ∈ C_c¹`) is constant. -/
theorem const_of_nonneg_weakPLaplaceSupersol_of_le {p : ℝ} (hp1 : 1 < p)
    (hNp : (N : ℝ) ≤ p) {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ 1 u)
    (hu_nn : ∀ x, 0 ≤ u x)
    (hu_sup : ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) → 0 ≤ ∫ x, ⟪pLaplaceVec p (∇ u x), ∇ φ x⟫_ℝ) :
    ∃ c : ℝ, ∀ x, u x = c := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set G : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ‖(u x + 1)⁻¹ • ∇ u x‖ ^ p
  have hG_cont : Continuous G := (((hu.continuous.add continuous_const).inv₀ fun x ↦ by
    dsimp; linarith [hu_nn x]).smul (continuous_grad_c1 hu)).norm.rpow_const fun _ ↦ Or.inr hp0.le
  have hG_nn : ∀ x, 0 ≤ G x := fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  obtain ⟨C, _, hlog⟩ := logGradient_ball_integral_le (N := N) hp1
  refine const_of_ball_integral_logGrad_eq_zero hp1 hu hu_nn fun r₀ hr₀ ↦ ?_
  rcases lt_or_eq_of_le hNp with hlt | heq
  · have htend : Tendsto (fun R : ℝ ↦ C * R ^ ((N : ℝ) - p)) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_rpow_neg_atTop (by linarith : 0 < -((N : ℝ) - p))).const_mul C
        |>.congr fun R ↦ by rw [neg_neg]
    have hle : ∀ᶠ R in atTop, ∫ x in ball 0 r₀, G x ≤ C * R ^ ((N : ℝ) - p) :=
      (eventually_ge_atTop r₀).mono fun R hR ↦ (setIntegral_mono_set
        (integrableOn_cont_bounded hG_cont isBounded_ball) (Eventually.of_forall hG_nn)
        (Eventually.of_forall fun _ hx ↦ ball_subset_ball hR hx)).trans
        (hlog hu hu_nn hu_sup one_pos 0 (hr₀.trans_le hR))
    exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htend hle)
      (setIntegral_nonneg measurableSet_ball fun x _ ↦ hG_nn x)
  · have hG_ball : ∀ r : ℝ, 0 < r → ∫ x in ball 0 r, G x ≤ C := fun r hr ↦ by
      simpa [heq] using hlog hu hu_nn hu_sup one_pos 0 hr
    have hG_int_glob : Integrable G volume := by
      let fseq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ≥0∞ :=
        fun k x ↦ (ball 0 ((k : ℝ) + 1)).indicator (fun y ↦ ‖G y‖ₑ) x
      have hf_mono : Monotone fseq := fun i j hij x ↦ by
        dsimp only [fseq]; by_cases hx : x ∈ ball 0 ((i : ℝ) + 1)
        · have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
          rw [indicator_of_mem hx, indicator_of_mem (ball_subset_ball (by linarith) hx)]
        · rw [indicator_of_notMem hx]; exact bot_le
      have hf_sup : (fun x ↦ ⨆ k : ℕ, fseq k x) = fun x ↦ ‖G x‖ₑ := funext fun x ↦ by
        obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖; refine le_antisymm (iSup_le fun j ↦
          indicator_le_self _ _ x) ((indicator_of_mem (mem_ball.mpr (by
          rw [dist_zero_right]; linarith)) (fun y ↦ ‖G y‖ₑ) : fseq k x = ‖G x‖ₑ) ▸
          le_iSup (fun j ↦ fseq j x) k)
      have hlin : ∫⁻ x, ‖G x‖ₑ ∂volume ≤ ENNReal.ofReal C := by
        rw [← hf_sup, lintegral_iSup (fun k ↦ hG_cont.measurable.eNorm.indicator measurableSet_ball)
          hf_mono]
        exact iSup_le fun k ↦ by
          rw [lintegral_indicator measurableSet_ball, show ∫⁻ x in ball (0 : EuclideanSpace ℝ
            (Fin N)) ((k : ℝ) + 1), ‖G x‖ₑ ∂volume = ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin N))
            ((k : ℝ) + 1), ENNReal.ofReal (G x) ∂volume from lintegral_congr fun x ↦
            Real.eNorm_eq_ofReal (hG_nn x), ← ofReal_integral_eq_lintegral_ofReal
            (integrableOn_cont_bounded hG_cont isBounded_ball) (Eventually.of_forall hG_nn)]
          exact ENNReal.ofReal_le_ofReal (hG_ball _ (by positivity))
      exact ⟨hG_cont.aestronglyMeasurable,
        by simpa only [hasFiniteIntegral_iff_eNorm] using hlin.trans_lt ENNReal.ofReal_lt_top⟩
    have htail_tend : Tendsto (fun k : ℕ ↦ ∫ x in (ball 0 (k : ℝ))ᶜ, G x) atTop (𝓝 0) := by
      simp_rw [← integral_indicator measurableSet_ball.compl]
      simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
        (F := fun k : ℕ ↦ (ball (0 : EuclideanSpace ℝ (Fin N)) (k : ℝ))ᶜ.indicator G)
        (f := fun _ ↦ (0 : ℝ)) G (fun k ↦ hG_cont.aestronglyMeasurable.indicator
          measurableSet_ball.compl) hG_int_glob (fun k ↦ Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ (ball (0 : EuclideanSpace ℝ (Fin N)) (k : ℝ))ᶜ
          · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (hG_nn x)]
          · rw [indicator_of_notMem hx, norm_zero]; exact hG_nn x) (Eventually.of_forall fun x ↦ by
          obtain ⟨k₀, hk₀⟩ := exists_nat_gt ‖x‖
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩)
          have hmem : x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) (k : ℝ) := by
            rw [mem_ball, dist_zero_right]; exact hk₀.trans_le (by exact_mod_cast hk)
          change (0 : ℝ) = (ball (0 : EuclideanSpace ℝ (Fin N)) (k : ℝ))ᶜ.indicator G x
          rw [indicator_of_notMem (notMem_compl_iff.mpr hmem)])
    obtain ⟨C_η, hC_η, hcut⟩ := exists_radial_cutoff_ball N; set m := Nat.ceil p + 1
    have hm : p ≤ (m : ℝ) := (Nat.le_ceil p).trans (by exact_mod_cast Nat.le_succ _)
    set ω_N := volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1)
    set C₂ := (m : ℝ) / (p - 1) * (C_η ^ p * (2 : ℝ) ^ N * ω_N) ^ (1 / p)
    have hball_tail : ∀ k : ℕ, 1 ≤ k → ∫ x in ball 0 (k : ℝ), G x ≤
        C₂ * (∫ x in (ball 0 (k : ℝ))ᶜ, G x) ^ ((p - 1) / p) := fun k hk ↦ by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      obtain ⟨η, hη_cd, hη_cs, hη01, hη_one, _, hη_grad, hη_ann⟩ :=
        hcut 0 hk_pos.le (by linarith : (k : ℝ) < 2 * (k : ℝ))
      have hη1_cd : ContDiff ℝ 1 η := hη_cd.of_le (by simp)
      set A := ball (0 : EuclideanSpace ℝ (Fin N)) (2 * (k : ℝ)) \ ball 0 (k : ℝ)
      have hAb : IsBounded A := isBounded_ball.subset sdiff_subset
      have hcac := (caccioppoli_supersol hp1 hu hu_nn hu_sup one_pos hη1_cd hη_cs hη01
        (measurableSet_ball.diff measurableSet_ball) hAb hη_ann hm (show 1 - p < 0 by linarith)).1
      rw [show 1 - p - 1 = -p by ring, show 1 - p + p - 1 = 0 by ring,
        show |1 - p| = p - 1 by rw [abs_of_neg (by linarith)]; ring] at hcac
      simp_rw [Real.rpow_zero, one_mul] at hcac
      have hw1 : ∀ x, 0 ≤ u x + 1 := fun x ↦ by linarith [hu_nn x]
      have hG_eq_η : ∫ x in ball 0 (k : ℝ), G x ≤
          ∫ x, η x ^ m * (u x + 1) ^ (-p) * ‖∇ u x‖ ^ p := by
        have hc : ∫ x in ball 0 (k : ℝ), G x =
            ∫ x in ball 0 (k : ℝ), η x ^ m * (u x + 1) ^ (-p) * ‖∇ u x‖ ^ p :=
          setIntegral_congr_fun measurableSet_ball fun x hx ↦ by dsimp only [G]; rw [hη_one x
            (ball_subset_closedBall hx), one_pow, one_mul, norm_inv_smul_gradient_rpow hu_nn
            one_pos x]
        exact hc.trans_le (setIntegral_le_integral (integrable_pow_mul_rpow_norm_grad hp0.le hu
          hu_nn
          one_pos hη1_cd hη_cs (by dsimp only [m]; omega) (-p)) (Eventually.of_forall fun x ↦ by
          have := (hη01 x).1; have := hw1 x; positivity))
      have hA_le_tail : ∫ x in A, η x ^ m * (u x + 1) ^ (-p) * ‖∇ u x‖ ^ p ≤
          ∫ x in (ball 0 (k : ℝ))ᶜ, G x := (integral_mono_of_nonneg (Eventually.of_forall fun x ↦
        by have := (hη01 x).1; have := hw1 x; positivity) hG_int_glob.integrableOn
        (Eventually.of_forall fun x ↦ by
          dsimp only [G]; rw [norm_inv_smul_gradient_rpow hu_nn one_pos x, mul_assoc]
          exact mul_le_of_le_one_left (by have := hw1 x; positivity) (pow_le_one₀ (hη01 x).1
            (hη01 x).2))).trans (setIntegral_mono_set hG_int_glob.integrableOn
        (Eventually.of_forall hG_nn) (Eventually.of_forall fun _ hx ↦ hx.2))
      have hgrad_le : ∫ x in A, ‖∇ η x‖ ^ p ≤ C_η ^ p * (2 : ℝ) ^ N * ω_N := by
        have h1 := integral_norm_grad_cutoff_annulus_le (x₀ := 0) hp0.le hC_η hk_pos hη1_cd hη_grad
        rw [volume_real_ball_eq 0 (by positivity), mul_pow, ← Real.rpow_natCast (k : ℝ) N, heq,
          Real.rpow_neg hk_pos.le] at h1
        exact h1.trans_eq (by dsimp only [ω_N]; field_simp [(Real.rpow_pos_of_pos hk_pos p).ne'])
      exact ((le_div_iff₀' (sub_pos.mpr hp1)).mpr ((mul_le_mul_of_nonneg_left hG_eq_η
        (sub_pos.mpr hp1).le).trans <| hcac.trans <| mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (integral_nonneg fun x ↦ by
          have := (hη01 x).1; have := hw1 x; positivity) hA_le_tail (by positivity))
          (Nat.cast_nonneg m)) (Real.rpow_le_rpow
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hgrad_le (by positivity))
        (by positivity) (by positivity))).trans_eq (by dsimp only [C₂]; ring)
    have htend_rhs : Tendsto (fun k : ℕ ↦
        C₂ * (∫ x in (ball 0 (k : ℝ))ᶜ, G x) ^ ((p - 1) / p)) atTop (𝓝 0) := by
      simpa [mul_zero, comp_def, Real.zero_rpow (div_pos (sub_pos.mpr hp1) hp0).ne'] using
        (((Real.continuous_rpow_const (by positivity : 0 ≤ (p - 1) / p)).tendsto 0).comp
          htail_tend).const_mul C₂
    have hle_ev : ∀ᶠ k : ℕ in atTop,
        ∫ x in ball 0 r₀, G x ≤ C₂ * (∫ x in (ball 0 (k : ℝ))ᶜ, G x) ^ ((p - 1) / p) :=
      (eventually_ge_atTop (Nat.ceil r₀ + 1)).mono fun k hk ↦ (setIntegral_mono_set
        hG_int_glob.integrableOn (Eventually.of_forall hG_nn) (Eventually.of_forall fun _ hx ↦
          ball_subset_ball ((Nat.le_ceil r₀).trans (by exact_mod_cast (by omega :
            Nat.ceil r₀ ≤ k))) hx)).trans (hball_tail k (by omega))
    exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htend_rhs hle_ev)
      (setIntegral_nonneg measurableSet_ball fun x _ ↦ hG_nn x)

end SuperharmonicLiouville

/-! ### 3. Logarithmic BMO and John–Nirenberg Crossover (`1 < p < N`) -/
section HarmonicCrossover
variable {N : ℕ}
private lemma weakPHarmonic_contDiff_of_testFunction {p : ℝ} (hp1 : 1 < p)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ 1 u)
    (hu_harm : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ),
      ∫ x, ⟪pLaplaceVec p (∇ u x), ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ = 0)
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    ∫ x, ⟪pLaplaceVec p (∇ u x), ∇ ψ x⟫_ℝ = 0 := by
  set K : Set (EuclideanSpace ℝ (Fin N)) := tsupport ψ; set K' := cthickening 1 K
  have hnorm_int : IntegrableOn (fun x ↦ ‖∇ u x‖ ^ (p - 1)) K' volume :=
    ((continuous_grad_c1 hu).norm.rpow_const fun _ ↦
      Or.inr (sub_pos.mpr hp1).le).continuousOn.integrableOn_compact hψc.isCompact.cthickening
  set M : ℝ := ∫ x in K', ‖∇ u x‖ ^ (p - 1)
  have hbound : ∀ n : ℕ, |∫ x, ⟪pLaplaceVec p (∇ u x), ∇ ψ x⟫_ℝ| ≤ M * ((n : ℝ) + 1)⁻¹ :=
    fun n ↦ by
      obtain ⟨φ, hφ_ts, hφ_dist⟩ :=
        hψ.exists_testFunction_dist_le_and_dist_fderiv_le (Ω := (⊤ : Opens _)) hψc.isCompact
          subset_rfl one_pos (subset_univ _) (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)
      have h1 := integrable_inner_pLaplaceVec_gradient_c1 (μ := volume) hp1 hu hψ hψc
      have h2 := integrable_inner_pLaplaceVec_gradient_c1 (μ := volume) hp1 hu
        (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
      have heq : ∫ x, ⟪pLaplaceVec p (∇ u x), ∇ ψ x⟫_ℝ = ∫ x in K',
          ⟪pLaplaceVec p (∇ u x), ∇ ψ x - ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ := by
        rw [← sub_zero (∫ x, ⟪pLaplaceVec p (∇ u x), ∇ ψ x⟫_ℝ), ← hu_harm φ, ← integral_sub h1 h2]
        simp_rw [← inner_sub_right]; refine (setIntegral_eq_integral_of_forall_compl_eq_zero
          fun x hx ↦ ?_).symm
        have hg1 : ∇ ψ x = 0 := by
          rw [gradient, fderiv_of_notMem_tsupport ℝ fun h ↦ hx (self_subset_cthickening K h),
            map_zero]
        have hg2 : ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x = 0 := by
          rw [gradient, fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hφ_ts h), map_zero]
        rw [hg1, hg2, sub_self, inner_zero_right]
      rw [heq]
      refine (norm_integral_le_integral_norm _).trans ((integral_mono
        ((h1.sub h2).integrableOn.congr (Eventually.of_forall fun x ↦ by
          simp only [Pi.sub_apply, inner_sub_right])).norm
        (hnorm_int.mul_const _) fun x ↦ ?_).trans_eq (integral_mul_const _ _))
      rw [Real.norm_eq_abs]; refine (abs_inner_pLaplaceVec_le hp1 _ _).trans
        (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (norm_nonneg _) _))
      rw [gradient, gradient, ← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm, dist_comm]
      exact (hφ_dist x).2
  exact abs_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa
    [mul_zero, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul M))
    (Eventually.of_forall hbound)) (abs_nonneg _))
private lemma caccioppoli_harmonic {p : ℝ} (hp1 : 1 < p)
    {u η : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ 1 u) (hu_nn : ∀ x, 0 ≤ u x)
    (hu_harm : ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x, ⟪pLaplaceVec p (∇ u x), ∇ φ x⟫_ℝ = 0)
    {ε : ℝ} (hε : 0 < ε) (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) {A : Set (EuclideanSpace ℝ (Fin N))} (hAm : MeasurableSet A)
    (hAb : IsBounded A) (hηA : ∀ x ∉ A, ∇ η x = 0) {m : ℕ} (hm : p ≤ (m : ℝ)) {β : ℝ} (hβ : β ≠ 0) :
    ∫ x, η x ^ m * (u x + ε) ^ (β - 1) * ‖∇ u x‖ ^ p ≤
      ((m : ℝ) / |β|) ^ p * ∫ x in A, (u x + ε) ^ (β + p - 1) * ‖∇ η x‖ ^ p := by
  have hm1 : 1 < m := by exact_mod_cast (hp1.trans_le hm : (1 : ℝ) < m)
  obtain ⟨hcd, hcs, _, _⟩ := contDiff_pow_mul_rpow hu hu_nn hε hη hηc (Nat.zero_lt_of_lt hm1).ne' β
  exact (caccioppoli_of_test_ineq hp1 hu hu_nn hε hη hηc hη01 hAm hAb hηA hm hβ
    (by rw [hu_harm _ hcd hcs, mul_zero])).2
private lemma exists_log_crossover_const_harmonic [NeZero N] {p : ℝ} (hp1 : 1 < p)
    (hpN : p < (N : ℝ)) :
    ∃ m₀ : ℕ, ∃ C_JN : ℝ, 0 < C_JN ∧
      let κ := (N : ℝ) / ((N : ℝ) - p)
      let q₀ := ((1 + κ) / 2) * (p - 1) / κ ^ m₀
      ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ}, ContDiff ℝ 1 u → (∀ x, 0 ≤ u x) →
        (∀ φ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
          ∫ x, ⟪pLaplaceVec p (∇ u x), ∇ φ x⟫_ℝ = 0) →
        ∀ {ε : ℝ}, 0 < ε → ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {R : ℝ}, 0 < R →
          (⨍ x in ball x₀ (2 * R), (u x + ε) ^ q₀) *
            (⨍ x in ball x₀ (2 * R), (u x + ε) ^ (-q₀)) ≤ C_JN := by
  have hp0 := zero_lt_one.trans hp1; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  set κ := (N : ℝ) / ((N : ℝ) - p)
  have hκ1 : 1 < κ := by rw [one_lt_div (sub_pos.mpr hpN)]; linarith
  have hκ0 := zero_lt_one.trans hκ1
  obtain ⟨C_log, hC_log, hlog_ball⟩ := logGradient_ball_integral_le (N := N) hp1
  obtain ⟨A_JN, hA_JN, C_JN_nn, hJN⟩ :=
    exists_setLIntegral_exp_mul_mul_setLIntegral_exp_neg_mul_ball_le (ι := Fin N)
  set ω_N := volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hω_pos : 0 < ω_N := measureReal_ball_pos volume 0 one_pos
  set M_real := (2 : ℝ) ^ (N + 1) * ω_N ^ (-p⁻¹) * C_log ^ (1 / p)
  have hM_pos : 0 < M_real := by positivity
  set M_nn := M_real.toNNReal
  have hM_coe : (M_nn : ℝ) = M_real := Real.coe_toNNReal M_real hM_pos.le
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((((1 + κ) / 2) * (p - 1) * M_real / A_JN) / (κ - 1))
  set q₀ := ((1 + κ) / 2) * (p - 1) / κ ^ m₀
  have hq₀_pos : 0 < q₀ := by have := sub_pos.mpr hp1; dsimp only [q₀]; positivity
  have hq₀_M : |q₀| * (M_nn : ℝ) ≤ A_JN := by
    rw [abs_of_pos hq₀_pos, hM_coe]; have hbern : 1 + (m₀ : ℝ) * (κ - 1) ≤ κ ^ m₀ := by
      simpa using one_add_mul_le_pow (show (-2 : ℝ) ≤ κ - 1 by linarith) m₀
    have hκm_gt : ((1 + κ) / 2) * (p - 1) * M_real / A_JN < κ ^ m₀ := by
      have := (div_lt_iff₀ (sub_pos.mpr hκ1)).mp hm₀; linarith
    dsimp only [q₀]; rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hκ0 m₀)]
    have := (div_lt_iff₀ hA_JN).mp hκm_gt; linarith
  refine ⟨m₀, (C_JN_nn : ℝ) + 1, by positivity, ?_⟩
  dsimp only; intro u hu hu_nn hu_harm ε hε x₀ R hR
  set R_BMO : ℝ := 4 * √(N : ℝ) * R; set f := fun x ↦ Real.log (u x + ε)
  have hw_pos : ∀ x, 0 < u x + ε := fun x ↦ by linarith [hu_nn x]
  have hf_fd : ∀ x, HasFDerivAt f ((u x + ε)⁻¹ • fderiv ℝ u x) x := fun x ↦
    ((Real.hasDerivAt_log (hw_pos x).ne').comp_hasFDerivAt x
      ((hu.differentiable one_ne_zero x).hasFDerivAt.add_const ε)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hf_cd : ContDiff ℝ 1 f := by
    refine contDiff_one_iff_fderiv.mpr ⟨fun x ↦ (hf_fd x).differentiableAt, ?_⟩
    have hcont : Continuous (fun x ↦ (u x + ε)⁻¹ • fderiv ℝ u x) := continuous_smul.comp
      (((hu.continuous.add continuous_const).inv₀ fun x ↦ (hw_pos x).ne').prodMk
        (hu.continuous_fderiv one_ne_zero))
    simpa only [show fderiv ℝ f = fun x ↦ (u x + ε)⁻¹ • fderiv ℝ u x from
      funext fun x ↦ (hf_fd x).fderiv] using hcont
  have hf_grad : ∀ x, ∇ f x = (u x + ε)⁻¹ • ∇ u x := fun x ↦ by
    rw [gradient, gradient, (hf_fd x).fderiv, map_smul]
  have hgf := continuous_grad_c1 hf_cd
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1.le⟩
  set U : Opens (EuclideanSpace ℝ (Fin N)) := ⟨ball x₀ R_BMO, isOpen_ball⟩
  obtain ⟨W, hWv, hWg⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := U) (p := ENNReal.ofReal p) isOpen_univ hf_cd.contDiffOn
    (isCompact_closedBall x₀ R_BMO) ball_subset_closedBall (subset_univ _)
  have hBMO : ∀ y s, ball y s ⊆ ball x₀ R_BMO →
      ⨍⁻ z in ball y s, ‖f z - ⨍ t in ball y s, f t ∂volume‖ₑ ∂volume ≤ M_nn := fun y s hsub ↦ by
    rcases le_or_gt s 0 with hs | hs
    · simp [ball_eq_empty.mpr hs]
    have hPW := TauCeti.W1p.setLAverage_enorm_value_sub_setAverage_ball_le_mul_measure_rpow
      (mu := volume) (Omega := U) (p := ENNReal.ofReal p) hsub W
    rw [finrank_euclideanSpace_fin, ENNReal.toReal_ofReal hp0.le] at hPW
    have hWv_s : ∀ᵐ z ∂(volume.restrict (ball y s)), TauCeti.W1p.value W z = f z :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hWv
    have hLHS_eq : ⨍⁻ z in ball y s, ‖f z - ⨍ t in ball y s, f t ∂volume‖ₑ ∂volume =
        ⨍⁻ z in ball y s,
          ‖TauCeti.W1p.value W z - ⨍ t in ball y s, TauCeti.W1p.value W t ∂volume‖ₑ ∂volume := by
      rw [average_congr hWv_s, setLAverage_eq, setLAverage_eq]
      congr 1; exact lintegral_congr_ae (hWv_s.mono fun z hz ↦ by simp [hz])
    have hgrad_int := integrableOn_cont_bounded (hgf.norm.rpow_const fun _ ↦ Or.inr hp0.le)
      (isBounded_ball (x := y) (r := s))
    have hgrad_le_real : ∫ z in ball y s, ‖∇ f z‖ ^ p ≤ C_log * s ^ ((N : ℝ) - p) := by
      simpa only [hf_grad] using hlog_ball hu hu_nn (fun φ hφ hφc _ ↦ (hu_harm φ hφ hφc).ge) hε y hs
    have hgrad_eLp : eLpNorm (TauCeti.W1p.gradient W) (ENNReal.ofReal p)
        (volume.restrict (ball y s)) ≤
        ENNReal.ofReal (C_log ^ (1 / p) * s ^ (((N : ℝ) - p) / p)) := by
      rw [eLpNorm_congr_ae (ae_mono (Measure.restrict_mono hsub le_rfl) hWg),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
          ENNReal.ofReal_ne_top hgf.aestronglyMeasurable.restrict, ENNReal.toReal_ofReal hp0.le,
        lintegral_enorm_rpow_eq_ofReal hp0.le hgrad_int]
      refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hgrad_le_real)
        (by positivity)).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), Real.mul_rpow hC_log.le
        (Real.rpow_nonneg hs.le _), ← Real.rpow_mul hs.le, mul_one_div]
    have hvol_pow : volume (ball y s) ^ (-p⁻¹) =
        ENNReal.ofReal (s ^ (-(N : ℝ) / p) * ω_N ^ (-p⁻¹)) := by
      rw [show volume (ball y s) = ENNReal.ofReal (s ^ N * ω_N) from by
        rw [Measure.addHaar_ball_of_pos volume y hs, finrank_euclideanSpace_fin,
          ← ofReal_measureReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul (pow_nonneg hs.le N)],
        ENNReal.ofReal_rpow_of_pos (mul_pos (pow_pos hs N) hω_pos), Real.mul_rpow (pow_nonneg
        hs.le N) hω_pos.le, ← Real.rpow_natCast s N, ← Real.rpow_mul hs.le,
        show (N : ℝ) * -p⁻¹ = -(N : ℝ) / p by ring]
    have hs_cancel : 2 ^ (N + 1) * s * (s ^ (-(N : ℝ) / p) * ω_N ^ (-p⁻¹)) *
        (C_log ^ (1 / p) * s ^ (((N : ℝ) - p) / p)) = M_real := by
      have h1 : s * s ^ (-(N : ℝ) / p) * s ^ (((N : ℝ) - p) / p) = 1 := by
        nth_rw 1 [← Real.rpow_one s]; rw [← Real.rpow_add hs, ← Real.rpow_add hs, show
          1 + -(N : ℝ) / p + ((N : ℝ) - p) / p = 0 by field_simp [hp0.ne']; ring, Real.rpow_zero]
      dsimp only [M_real]; linear_combination 2 ^ (N + 1) * ω_N ^ (-p⁻¹) * C_log ^ (1 / p) * h1
    rw [hLHS_eq]; refine hPW.trans <| (by rw [hvol_pow]; gcongr : ENNReal.ofReal (2 ^ (N + 1) * s)
      * volume (ball y s) ^ (-p⁻¹) * eLpNorm (TauCeti.W1p.gradient W) (ENNReal.ofReal p)
      (volume.restrict (ball y s)) ≤ ENNReal.ofReal (2 ^ (N + 1) * s) * ENNReal.ofReal (s ^
      (-(N : ℝ) / p) * ω_N ^ (-p⁻¹)) * ENNReal.ofReal (C_log ^ (1 / p) * s ^
      (((N : ℝ) - p) / p))).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hs_cancel,
      ← hM_coe, ENNReal.ofReal_coe_nnreal]
  have hJ := hJN (μ := volume) (integrableOn_cont_bounded hf_cd.continuous isBounded_ball)
    hBMO hq₀_M
  rw [show R_BMO / (2 * √(Fintype.card (Fin N) : ℝ)) = 2 * R by
    rw [Fintype.card_fin]; dsimp only [R_BMO]; field_simp [(Real.sqrt_pos.mpr hN_pos).ne']; ring]
    at hJ
  exact (TauCeti.setAverage_mul_setAverage_le_of_setLIntegral_mul_le (μ := volume)
    (B := ball x₀ (2 * R)) (f₁ := fun x ↦ (u x + ε) ^ q₀) (f₂ := fun x ↦ (u x + ε) ^ (-q₀))
    (C := C_JN_nn) (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hw_pos x).le _)
    (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hw_pos x).le _) (by
      have hexp_pos : (fun x ↦ ENNReal.ofReal ((u x + ε) ^ q₀)) =
          fun x ↦ ENNReal.ofReal (Real.exp (q₀ * f x)) := funext fun x ↦ by
        dsimp only [f]; rw [Real.rpow_def_of_pos (hw_pos x), mul_comm]
      have hexp_neg : (fun x ↦ ENNReal.ofReal ((u x + ε) ^ (-q₀))) =
          fun x ↦ ENNReal.ofReal (Real.exp (-(q₀ * f x))) := funext fun x ↦ by
        dsimp only [f]; rw [Real.rpow_def_of_pos (hw_pos x)]; congr 2; ring
      rw [hexp_pos, hexp_neg]; exact hJ)).trans (by linarith)

end HarmonicCrossover

/-! ### 4. Moser Iteration via `W1p.sobolevEmbeddingTopL`, Harnack, and `p`-Harmonic Liouville -/
section HarmonicLiouville
variable {N : ℕ}
private lemma moser_step_pow [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p < (N : ℝ))
    {K_exp : ℝ} (hK : 1 ≤ K_exp) :
    let κ := (N : ℝ) / ((N : ℝ) - p)
    ∃ A_mos : ℝ, 1 ≤ A_mos ∧
      ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ}, ContDiff ℝ 1 u → (∀ x, 0 ≤ u x) →
        (∀ φ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
          ∫ x, ⟪pLaplaceVec p (∇ u x), ∇ φ x⟫_ℝ = 0) →
        ∀ {ε : ℝ}, 0 < ε → ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {ρ₁ ρ₂ γ : ℝ},
          0 < ρ₁ → ρ₁ < ρ₂ → ρ₂ ≤ 2 * ρ₁ → γ ≠ 0 → γ ≠ p - 1 →
          |γ| ≤ K_exp * |γ - (p - 1)| →
          (⨍ x in ball x₀ ρ₁, (u x + ε) ^ (κ * γ)) ^ (1 / (κ * |γ|)) ≤
            (A_mos * (ρ₂ / (ρ₂ - ρ₁))) ^ (p / |γ|) *
              (⨍ x in ball x₀ ρ₂, (u x + ε) ^ γ) ^ (1 / |γ|) := by
  have hp0 := zero_lt_one.trans hp1; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  set κ := (N : ℝ) / ((N : ℝ) - p)
  have hκ1 : 1 < κ := by rw [one_lt_div (sub_pos.mpr hpN)]; linarith
  have hκ0 := zero_lt_one.trans hκ1; obtain ⟨C_η, hC_η, hcut⟩ := exists_radial_cutoff_ball N
  set m := Nat.ceil p + 1
  have hm : p ≤ (m : ℝ) := (Nat.le_ceil p).trans (by exact_mod_cast Nat.le_succ _)
  set pE := ENNReal.ofReal p; have hpE_ge1 : Fact (1 ≤ pE) := ⟨ENNReal.one_le_ofReal.mpr hp1.le⟩
  set pstar := ENNReal.ofReal (κ * p); have hpstar_top : pstar ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hexp : pstar⁻¹ + (finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ≥0∞)⁻¹ = pE⁻¹ := by
    rw [finrank_euclideanSpace_fin, ← ENNReal.ofReal_natCast N,
      ← ENNReal.ofReal_inv_of_pos (mul_pos hκ0 hp0), ← ENNReal.ofReal_inv_of_pos hN_pos,
      ← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; dsimp only [κ]; field_simp [hp0.ne', hN_pos.ne', (sub_pos.mpr hpN).ne']; ring
  set C_S : ℝ :=
    (SNormLESNormFDerivOfEqConst ℝ (volume : Measure (EuclideanSpace ℝ (Fin N))) pE.toReal : ℝ)
  have hCS_nn : 0 ≤ C_S := NNReal.coe_nonneg _
  set ω_N := volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hω_pos : 0 < ω_N := measureReal_ball_pos volume 0 one_pos
  set C₀ := C_S * 2 * (m : ℝ) * ((K_exp / p) ^ p + 1) ^ (1 / p) * C_η
  set A_mos := max 1 (2 ^ ((N : ℝ) / (κ * p)) * ω_N ^ ((N : ℝ)⁻¹) * C₀)
  refine ⟨A_mos, le_max_left _ _, fun {u} hu hu_nn hu_harm {ε} hε x₀ {ρ₁ ρ₂ γ}
      hρ₁ h12 h21 hγ0 hγp hγ_gap ↦ ?_⟩
  have hρ₂ := hρ₁.trans h12; have hdiff_pos := sub_pos.mpr h12; set α := γ / p; set β := γ - (p - 1)
  have hβ0 := sub_ne_zero.mpr hγp; have hαβ_le : |α| / |β| ≤ K_exp / p := by
    dsimp only [α, β]; rw [abs_div, abs_of_pos hp0, div_div, mul_comm p, ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (abs_pos.mpr hβ0)).mpr hγ_gap) hp0.le
  obtain ⟨η, hη_cd, hη_cs, hη01, hη_one, hη_ts, hη_grad, hη_ann⟩ := hcut x₀ hρ₁.le h12
  have hη1_cd : ContDiff ℝ 1 η := hη_cd.of_le (by simp); set w := fun x ↦ u x + ε
  have hw_pos : ∀ x, 0 < w x := fun x ↦ by dsimp only [w]; linarith [hu_nn x]
  set v := fun x ↦ η x ^ m * w x ^ α; have hm_ne : m ≠ 0 := by dsimp only [m]; omega
  obtain ⟨hv_cd, hv_cs, hv_ts, hv_grad⟩ := contDiff_pow_mul_rpow hu hu_nn hε hη1_cd hη_cs hm_ne α
  obtain ⟨V, hVv, hVg, _, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasCompactSupport
    (mu := volume) (p := pE) hv_cd hv_cs
  set S := TauCeti.W1p.sobolevEmbeddingTopL (mu := volume) (p := pE) hpstar_top hexp V
  have hS_norm := TauCeti.W1p.norm_sobolevEmbeddingTopL_le (mu := volume) (p := pE)
    hpstar_top hexp V
  have hS_ae : (S : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume] v := by
    have h1 := TauCeti.W1p.coeFn_sobolevEmbeddingTopL (mu := volume) (p := pE) hpstar_top hexp V
    simp only [Opens.coe_top, Measure.restrict_univ] at h1; exact h1.trans hVv
  have hS_lhs : (∫ x, ‖v x‖ ^ (κ * p)) ^ (1 / (κ * p)) = ‖S‖ :=
    norm_lp_eq_integral_rpow (mul_pos hκ0 hp0) hv_cd.continuous hv_cs hS_ae
  have hVg_rhs : (∫ x, ‖∇ v x‖ ^ p) ^ (1 / p) = ‖TauCeti.W1p.gradient V‖ :=
    norm_lp_eq_integral_rpow hp0 (continuous_grad_c1 hv_cd) ((hv_cs.fderiv ℝ).comp_left
      (map_zero _)) hVg
  set A := ball x₀ ρ₂ \ ball x₀ ρ₁; have hcac := caccioppoli_harmonic hp1 hu hu_nn hu_harm hε
    hη1_cd hη_cs hη01 (measurableSet_ball.diff measurableSet_ball)
    (isBounded_ball.subset sdiff_subset) hη_ann hm hβ0
  rw [show β + p - 1 = γ by dsimp only [β]; ring] at hcac
  have hI_u := integrable_pow_mul_rpow_norm_grad hp0.le hu hu_nn hε hη1_cd hη_cs hm_ne (β - 1)
  have hI_w := integrableOn_cont_bounded (continuous_add_eps_rpow hu.continuous hu_nn hε γ)
    (isBounded_ball (x := x₀) (r := ρ₂))
  have hI_wη : IntegrableOn (fun x ↦ w x ^ γ * ‖∇ η x‖ ^ p) (ball x₀ ρ₂) volume :=
    integrableOn_cont_bounded ((continuous_add_eps_rpow hu.continuous hu_nn hε γ).mul
      ((continuous_grad_c1 hη1_cd).norm.rpow_const fun _ ↦ Or.inr hp0.le)) isBounded_ball
  have hI_v : Integrable (fun x ↦ ‖∇ v x‖ ^ p) volume := ((continuous_grad_c1 hv_cd).norm.rpow_const
    fun _ ↦ Or.inr hp0.le).integrable_of_hasCompactSupport (hasCompactSupport_of_zero
      (hv_cs.fderiv ℝ) fun x hx ↦ by simp [gradient, hx, Real.zero_rpow hp0.ne'])
  have hpt_gv : ∀ x, ‖∇ v x‖ ^ p ≤ 2 ^ p * (|α| ^ p * (η x ^ m * w x ^ (β - 1) * ‖∇ u x‖ ^ p) +
      (m : ℝ) ^ p * (w x ^ γ * ‖∇ η x‖ ^ p)) := fun x ↦ by
    have h1 : ‖((m : ℝ) * η x ^ (m - 1) * w x ^ α) • ∇ η x‖ ^ p ≤
        (m : ℝ) ^ p * (w x ^ γ * ‖∇ η x‖ ^ p) := by
      rw [norm_smul_pow_rpow _ _ _ _ _ (hη01 x).1 (hw_pos x), abs_of_nonneg (Nat.cast_nonneg m),
        show α * p = γ by dsimp only [α]; field_simp [hp0.ne']]
      refine (by ring : (m : ℝ) ^ p * (η x ^ (m - 1)) ^ p * w x ^ γ * ‖∇ η x‖ ^ p =
        (η x ^ (m - 1)) ^ p * ((m : ℝ) ^ p * (w x ^ γ * ‖∇ η x‖ ^ p))).trans_le
        ((mul_le_mul_of_nonneg_right (Real.rpow_le_one (pow_nonneg (hη01 x).1 _) (pow_le_one₀
          (hη01 x).1 (hη01 x).2) hp0.le) (by have := (hw_pos x).le; positivity)).trans_eq
          (one_mul _))
    have h2 : ‖(α * η x ^ m * w x ^ (α - 1)) • ∇ u x‖ ^ p ≤
        |α| ^ p * (η x ^ m * w x ^ (β - 1) * ‖∇ u x‖ ^ p) := by
      rw [norm_smul_pow_rpow _ _ _ _ _ (hη01 x).1 (hw_pos x), show (α - 1) * p = β - 1 by
        dsimp only [α, β]; field_simp [hp0.ne']; ring]
      have hη_le : (η x ^ m) ^ p ≤ η x ^ m := by
        rcases eq_or_lt_of_le (pow_nonneg (hη01 x).1 m) with h0 | hpos
        · rw [← h0, Real.zero_rpow hp0.ne']
        · exact (Real.rpow_le_rpow_of_exponent_ge hpos (pow_le_one₀ (hη01 x).1 (hη01 x).2)
            hp1.le).trans_eq (Real.rpow_one _)
      refine (by ring : |α| ^ p * (η x ^ m) ^ p * w x ^ (β - 1) * ‖∇ u x‖ ^ p =
        (η x ^ m) ^ p * (|α| ^ p * (w x ^ (β - 1) * ‖∇ u x‖ ^ p))).trans_le
        ((mul_le_mul_of_nonneg_right hη_le (by have := (hw_pos x).le; positivity)).trans_eq
          (by ring))
    rw [hv_grad x]; exact (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hp0.le).trans
      ((rpow_add_le_two_rpow' hp0.le (norm_nonneg _) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg zero_le_two p)))
  have hgv_set : ∫ x, ‖∇ v x‖ ^ p = ∫ x in ball x₀ ρ₂, ‖∇ v x‖ ^ p := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    rw [gradient, fderiv_of_notMem_tsupport ℝ fun h ↦ hx ((hv_ts.trans hη_ts) h),
      map_zero, norm_zero, Real.zero_rpow hp0.ne']
  have hgrad_v_int : ∫ x, ‖∇ v x‖ ^ p ≤ 2 ^ p * (m : ℝ) ^ p * ((K_exp / p) ^ p + 1) *
      (C_η / (ρ₂ - ρ₁)) ^ p * ∫ x in ball x₀ ρ₂, w x ^ γ := by
    have hcoeff : |α| ^ p * ((m : ℝ) / |β|) ^ p + (m : ℝ) ^ p ≤
        (m : ℝ) ^ p * ((K_exp / p) ^ p + 1) := by
      rw [show |α| ^ p * ((m : ℝ) / |β|) ^ p = (m : ℝ) ^ p * (|α| / |β|) ^ p by
        rw [Real.div_rpow (Nat.cast_nonneg m) (abs_nonneg β),
          Real.div_rpow (abs_nonneg α) (abs_nonneg β)]; ring]
      nth_rw 2 [← mul_one ((m : ℝ) ^ p)]; rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (add_le_add (Real.rpow_le_rpow (by positivity) hαβ_le hp0.le)
        le_rfl) (by positivity)
    have h1 : ∫ x in ball x₀ ρ₂, η x ^ m * w x ^ (β - 1) * ‖∇ u x‖ ^ p ≤ ((m : ℝ) / |β|) ^ p *
        ∫ x in ball x₀ ρ₂, w x ^ γ * ‖∇ η x‖ ^ p := (setIntegral_le_integral hI_u
      (Eventually.of_forall fun x ↦ by have := (hη01 x).1; have := (hw_pos x).le; positivity)).trans
      (hcac.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set hI_wη (Eventually.of_forall
        fun x ↦
        by have := (hw_pos x).le; positivity) (Eventually.of_forall fun _ hx ↦ hx.1))
        (by positivity)))
    have hgrad_bound : ∫ x in ball x₀ ρ₂, w x ^ γ * ‖∇ η x‖ ^ p ≤
        (C_η / (ρ₂ - ρ₁)) ^ p * ∫ x in ball x₀ ρ₂, w x ^ γ := by
      rw [← integral_const_mul]; exact integral_mono hI_wη (hI_w.const_mul _) fun x ↦ by
        rw [mul_comm ((C_η / (ρ₂ - ρ₁)) ^ p)]; exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (hη_grad x) hp0.le) (Real.rpow_nonneg (hw_pos x).le _)
    have h1' := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (abs_nonneg α) p)
    have hsplit : ∫ x in ball x₀ ρ₂, 2 ^ p * (|α| ^ p * (η x ^ m * w x ^ (β - 1) * ‖∇ u x‖ ^ p) +
        (m : ℝ) ^ p * (w x ^ γ * ‖∇ η x‖ ^ p)) = 2 ^ p * (|α| ^ p * (∫ x in ball x₀ ρ₂,
        η x ^ m * w x ^ (β - 1) * ‖∇ u x‖ ^ p) + (m : ℝ) ^ p * (∫ x in ball x₀ ρ₂,
        w x ^ γ * ‖∇ η x‖ ^ p)) := by
      rw [integral_const_mul, integral_add (hI_u.integrableOn.const_mul _) (hI_wη.const_mul _),
        integral_const_mul, integral_const_mul]
    rw [hgv_set]; refine ((integral_mono hI_v.integrableOn (((hI_u.integrableOn.const_mul _).add
      (hI_wη.const_mul _)).const_mul _) hpt_gv).trans_eq hsplit).trans <|
      (mul_le_mul_of_nonneg_left (by linarith : |α| ^ p * (∫ x in ball x₀ ρ₂, η x ^ m * w x ^
        (β - 1) * ‖∇ u x‖ ^ p) + (m : ℝ) ^ p * (∫ x in ball x₀ ρ₂, w x ^ γ * ‖∇ η x‖ ^ p) ≤
        (|α| ^ p * ((m : ℝ) / |β|) ^ p + (m : ℝ) ^ p) * (∫ x in ball x₀ ρ₂, w x ^ γ *
        ‖∇ η x‖ ^ p)) (Real.rpow_nonneg zero_le_two p)).trans <| (mul_le_mul_of_nonneg_left
      (mul_le_mul hcoeff hgrad_bound (integral_nonneg fun x ↦ by have := (hw_pos x).le; positivity)
      (by positivity)) (Real.rpow_nonneg zero_le_two p)).trans_eq (by ring)
  have hball_lhs : ∫ x in ball x₀ ρ₁, w x ^ (κ * γ) ≤ ∫ x, ‖v x‖ ^ (κ * p) := (setIntegral_congr_fun
    measurableSet_ball fun x hx ↦ by dsimp only [v]; rw [hη_one x (ball_subset_closedBall hx),
      one_pow, one_mul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (hw_pos x) α),
      ← Real.rpow_mul (hw_pos x).le, show α * (κ * p) = κ * γ by dsimp only [α]; field_simp
      [hp0.ne']]).trans_le (setIntegral_le_integral ((hv_cd.continuous.norm.rpow_const fun _ ↦
      Or.inr (mul_pos hκ0 hp0).le).integrable_of_hasCompactSupport (hasCompactSupport_of_zero hv_cs
      fun x hx ↦ by simp [hx, Real.zero_rpow (mul_pos hκ0 hp0).ne'])) (Eventually.of_forall fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) _))
  have hL_rpow : (∫ x in ball x₀ ρ₁, w x ^ (κ * γ)) ^ (1 / (κ * p)) ≤
      C₀ * (ρ₂ - ρ₁)⁻¹ * (∫ x in ball x₀ ρ₂, w x ^ γ) ^ (1 / p) := by
    have h1 := (Real.rpow_le_rpow (integral_nonneg fun x ↦ Real.rpow_nonneg (hw_pos x).le _)
      hball_lhs (by positivity)).trans (by simpa only [hS_lhs, hVg_rhs] using hS_norm :
      (∫ x, ‖v x‖ ^ (κ * p)) ^ (1 / (κ * p)) ≤ C_S * (∫ x, ‖∇ v x‖ ^ p) ^ (1 / p))
    have h2 : (∫ x, ‖∇ v x‖ ^ p) ^ (1 / p) ≤ 2 * (m : ℝ) * ((K_exp / p) ^ p + 1) ^ (1 / p) *
        (C_η / (ρ₂ - ρ₁)) * (∫ x in ball x₀ ρ₂, w x ^ γ) ^ (1 / p) := by
      refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        hgrad_v_int (by positivity)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (integral_nonneg fun x ↦ Real.rpow_nonneg (hw_pos x).le _),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul zero_le_two, ← Real.rpow_mul
          (Nat.cast_nonneg m), ← Real.rpow_mul (div_nonneg hC_η.le hdiff_pos.le),
        mul_one_div_cancel hp0.ne', Real.rpow_one, Real.rpow_one, Real.rpow_one]
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 hCS_nn)).trans_eq
      (by dsimp only [C₀]; rw [div_eq_mul_inv]; ring)
  have havg_step : (⨍ x in ball x₀ ρ₁, w x ^ (κ * γ)) ^ (1 / (κ * p)) ≤
      (A_mos * (ρ₂ / (ρ₂ - ρ₁))) * (⨍ x in ball x₀ ρ₂, w x ^ γ) ^ (1 / p) := by
    have hrad_fac : (volume.real (ball x₀ ρ₁))⁻¹ ^ (1 / (κ * p)) *
        (C₀ * (ρ₂ - ρ₁)⁻¹ * volume.real (ball x₀ ρ₂) ^ (1 / p)) ≤ A_mos * (ρ₂ / (ρ₂ - ρ₁)) := by
      rw [volume_real_ball_eq x₀ hρ₁, volume_real_ball_eq x₀ hρ₂, Real.inv_rpow (mul_nonneg
        (pow_nonneg hρ₁.le N) hω_pos.le), Real.mul_rpow (pow_nonneg hρ₁.le N) hω_pos.le,
        Real.mul_rpow (pow_nonneg hρ₂.le N) hω_pos.le, inv_mul_eq_div, ← Real.rpow_natCast ρ₁ N,
        ← Real.rpow_natCast ρ₂ N, ← Real.rpow_mul hρ₁.le, ← Real.rpow_mul hρ₂.le]
      have hω_pow : (ω_N ^ (1 / (κ * p)))⁻¹ * ω_N ^ (1 / p) = ω_N ^ ((N : ℝ)⁻¹) := by
        rw [← Real.rpow_neg hω_pos.le, ← Real.rpow_add hω_pos]; congr 1
        dsimp only [κ]; field_simp [hp0.ne', hN_pos.ne', (sub_pos.mpr hpN).ne']; ring
      have hρ_pow : ρ₂ ^ ((N : ℝ) * (1 / p)) / ρ₁ ^ ((N : ℝ) * (1 / (κ * p))) =
          (ρ₂ / ρ₁) ^ ((N : ℝ) / (κ * p)) * ρ₂ := by
        have h2 : ρ₂ ^ ((N : ℝ) / p) = ρ₂ ^ ((N : ℝ) / (κ * p)) * ρ₂ := by
          nth_rw 3 [← Real.rpow_one ρ₂]; rw [← Real.rpow_add hρ₂]; congr 1
          dsimp only [κ]; field_simp [hp0.ne', hN_pos.ne', (sub_pos.mpr hpN).ne']; ring
        rw [Real.div_rpow hρ₂.le hρ₁.le, mul_one_div, mul_one_div, h2]
        ring
      calc C₀ * (ρ₂ - ρ₁)⁻¹ * (ρ₂ ^ ((N : ℝ) * (1 / p)) * ω_N ^ (1 / p)) /
            (ρ₁ ^ ((N : ℝ) * (1 / (κ * p))) * ω_N ^ (1 / (κ * p)))
          = (ρ₂ ^ ((N : ℝ) * (1 / p)) / ρ₁ ^ ((N : ℝ) * (1 / (κ * p)))) *
              ((ω_N ^ (1 / (κ * p)))⁻¹ * ω_N ^ (1 / p)) * C₀ * (ρ₂ - ρ₁)⁻¹ := by ring
        _ = (ρ₂ / ρ₁) ^ ((N : ℝ) / (κ * p)) * ω_N ^ ((N : ℝ)⁻¹) * C₀ * (ρ₂ / (ρ₂ - ρ₁)) := by
            rw [hρ_pow, hω_pow, div_eq_mul_inv]; ring
        _ ≤ A_mos * (ρ₂ / (ρ₂ - ρ₁)) := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
              (by rw [div_le_iff₀ hρ₁]; exact h21) (by positivity)) (by positivity))
            (by dsimp only [C₀]; positivity)).trans
            (le_max_right _ _)) (by positivity)
    rw [setAverage_eq, smul_eq_mul, Real.mul_rpow (inv_nonneg.mpr measureReal_nonneg)
      (integral_nonneg fun x ↦ Real.rpow_nonneg (hw_pos x).le _)]
    have hR_eq : (∫ x in ball x₀ ρ₂, w x ^ γ) ^ (1 / p) = volume.real (ball x₀ ρ₂) ^ (1 / p) *
        (⨍ x in ball x₀ ρ₂, w x ^ γ) ^ (1 / p) := by
      rw [setAverage_eq, smul_eq_mul, Real.mul_rpow (inv_nonneg.mpr measureReal_nonneg)
        (integral_nonneg fun x ↦ Real.rpow_nonneg (hw_pos x).le _), Real.inv_rpow
          measureReal_nonneg, ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos
          (measureReal_ball_pos volume x₀ hρ₂) _).ne', one_mul]
    calc (volume.real (ball x₀ ρ₁))⁻¹ ^ (1 / (κ * p)) *
          (∫ x in ball x₀ ρ₁, w x ^ (κ * γ)) ^ (1 / (κ * p))
        ≤ (volume.real (ball x₀ ρ₁))⁻¹ ^ (1 / (κ * p)) * (C₀ * (ρ₂ - ρ₁)⁻¹ *
            (∫ x in ball x₀ ρ₂, w x ^ γ) ^ (1 / p)) := mul_le_mul_of_nonneg_left hL_rpow
              (by positivity)
      _ = ((volume.real (ball x₀ ρ₁))⁻¹ ^ (1 / (κ * p)) * (C₀ * (ρ₂ - ρ₁)⁻¹ *
            volume.real (ball x₀ ρ₂) ^ (1 / p))) * (⨍ x in ball x₀ ρ₂, w x ^ γ) ^ (1 / p) := by
          rw [hR_eq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hrad_fac (Real.rpow_nonneg (average_nonneg fun x ↦
          Real.rpow_nonneg (hw_pos x).le _) _)
  have havg_nn : ∀ q : ℝ, 0 ≤ ⨍ x in ball x₀ ρ₂, w x ^ q := fun q ↦
    average_nonneg fun x ↦ Real.rpow_nonneg (hw_pos x).le _
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (average_nonneg fun x ↦
    Real.rpow_nonneg (hw_pos x).le _) _) havg_step (div_nonneg hp0.le (abs_nonneg γ))
  rw [← Real.rpow_mul (average_nonneg fun x ↦ Real.rpow_nonneg (hw_pos x).le _),
    Real.mul_rpow (mul_nonneg (zero_le_one.trans (le_max_left _ _))
      (div_nonneg hρ₂.le hdiff_pos.le)) (Real.rpow_nonneg (havg_nn γ) _),
    ← Real.rpow_mul (havg_nn γ), show 1 / (κ * p) * (p / |γ|) = 1 / (κ * |γ|) by
      field_simp [hp0.ne', hκ0.ne', (abs_pos.mpr hγ0).ne'],
    show 1 / p * (p / |γ|) = 1 / |γ| by field_simp [hp0.ne', (abs_pos.mpr hγ0).ne']] at hpow
  exact hpow
private lemma geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, r ^ j ≤ 1 / (1 - r) := by
  have hmul : (∑ j ∈ Finset.range n, r ^ j) * (1 - r) = 1 - r ^ n := by
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
  exact (le_div_iff₀ (sub_pos.mpr hr1)).mpr (by rw [hmul]; linarith [pow_nonneg hr0 n])
private lemma weighted_geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, (j : ℝ) * r ^ j ≤ r / (1 - r) ^ 2 := by
  have h1r := sub_pos.mpr hr1
  have hident : ∀ m : ℕ, (1 - r) * ∑ j ∈ Finset.range m, (j : ℝ) * r ^ j + (m : ℝ) * r ^ m =
      ∑ j ∈ Finset.range m, r ^ (j + 1) := fun m ↦ by induction m with
    | zero => simp
    | succ l ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]; push_cast; rw [pow_succ r l]
      linarith
  have hstep :
      (1 - r) * ∑ j ∈ Finset.range n, (j : ℝ) * r ^ j ≤ r * ∑ j ∈ Finset.range n, r ^ j := by
    rw [← show ∑ j ∈ Finset.range n, r ^ (j + 1) = r * ∑ j ∈ Finset.range n, r ^ j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ pow_succ' r j]
    linarith [hident n, show (0 : ℝ) ≤ (n : ℝ) * r ^ n by positivity]
  exact ((le_div_iff₀' h1r).mpr hstep).trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (geom_sum_le_inv hr0 hr1 n) hr0) h1r.le).trans_eq (by field_simp [h1r.ne']))
private lemma moser_iteration_ball {κ p q₀ A : ℝ}
    (hκ : 1 < κ) (hp : 0 < p) (hq₀ : 0 < q₀) (hA : 1 ≤ A)
    {x₀ : EuclideanSpace ℝ (Fin N)} {R : ℝ} (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_cont : Continuous f) (hf_pos : ∀ x, 0 < f x)
    (hstep : ∀ {ρ₁ ρ₂ : ℝ} {j : ℕ}, R ≤ ρ₁ → ρ₁ < ρ₂ → ρ₂ ≤ 2 * R → ρ₂ ≤ 2 * ρ₁ →
      (⨍ x in ball x₀ ρ₁, f x ^ (κ * (κ ^ j * q₀))) ^ (1 / (κ * (κ ^ j * q₀))) ≤
        (A * (ρ₂ / (ρ₂ - ρ₁))) ^ (p / (κ ^ j * q₀)) *
          (⨍ x in ball x₀ ρ₂, f x ^ (κ ^ j * q₀)) ^ (1 / (κ ^ j * q₀))) :
    ∀ x ∈ ball x₀ R,
      f x ≤ (A * 4) ^ (p * κ / (q₀ * (κ - 1))) * 2 ^ (p * κ / (q₀ * (κ - 1) ^ 2)) *
        (⨍ y in ball x₀ (2 * R), f y ^ q₀) ^ (1 / q₀) := by
  have hκ0 : 0 < κ := zero_lt_one.trans hκ; have hκ1 : 0 < κ - 1 := sub_pos.mpr hκ
  set C_M : ℝ := (A * 4) ^ (p * κ / (q₀ * (κ - 1))) * 2 ^ (p * κ / (q₀ * (κ - 1) ^ 2))
  set I₀ : ℝ := (⨍ y in ball x₀ (2 * R), f y ^ q₀) ^ (1 / q₀)
  have hI₀_nn : 0 ≤ I₀ :=
    Real.rpow_nonneg (average_nonneg fun y ↦ Real.rpow_nonneg (hf_pos y).le _) _
  set ρ : ℕ → ℝ := fun j ↦ R * (1 + (2⁻¹ : ℝ) ^ j); set γ : ℕ → ℝ := fun j ↦ κ ^ j * q₀
  have hρ_lo : ∀ j, R < ρ j := fun j ↦ by
    dsimp only [ρ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) j]
  have hρ_hi : ∀ j, ρ j ≤ 2 * R := fun j ↦ by
    have h1 : (2⁻¹ : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp only [ρ]; nlinarith
  have hρ_dec : ∀ j, ρ (j + 1) < ρ j := fun j ↦ by
    have h1 := mul_lt_of_lt_one_right (pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) j)
      (by norm_num : (2⁻¹ : ℝ) < 1)
    rw [← pow_succ] at h1; dsimp only [ρ]; nlinarith
  have hγ_pos : ∀ j, 0 < γ j := fun j ↦ by dsimp only [γ]; positivity
  have hiter : ∀ n : ℕ, (⨍ x in ball x₀ (ρ n), f x ^ γ n) ^ (1 / γ n) ≤
      ((A * 4) ^ ((p / q₀) * ∑ j ∈ Finset.range n, (κ⁻¹) ^ j) *
        2 ^ ((p / q₀) * ∑ j ∈ Finset.range n, (j : ℝ) * (κ⁻¹) ^ j)) * I₀ := fun n ↦ by
    induction n with
    | zero => simp [show ρ 0 = 2 * R by dsimp [ρ]; ring, show γ 0 = q₀ by dsimp [γ]; ring, I₀]
    | succ k ih =>
      have hs := hstep (j := k) (hρ_lo (k + 1)).le (hρ_dec k) (hρ_hi k) (by
        linarith [hρ_hi k, hρ_lo (k + 1)])
      rw [← show γ (k + 1) = κ * γ k by dsimp only [γ]; rw [pow_succ']; ring] at hs
      have hquot : ρ k / (ρ k - ρ (k + 1)) ≤ 4 * (2 : ℝ) ^ k := by
        rw [show ρ k - ρ (k + 1) = R / (2 * (2 : ℝ) ^ k) by
          dsimp only [ρ]; rw [pow_succ, inv_pow]; field_simp; ring, div_div_eq_mul_div,
          div_le_iff₀ hR]; nlinarith [hρ_hi k, pow_nonneg (zero_le_two (α := ℝ)) k]
      have hfac : (A * (ρ k / (ρ k - ρ (k + 1)))) ^ (p / γ k) ≤
          (A * 4) ^ ((p / q₀) * (κ⁻¹) ^ k) * 2 ^ ((p / q₀) * ((k : ℝ) * (κ⁻¹) ^ k)) := by
        refine (Real.rpow_le_rpow (mul_nonneg (zero_le_one.trans hA) (div_nonneg (hR.trans
          (hρ_lo k)).le (sub_pos.mpr (hρ_dec k)).le)) (mul_le_mul_of_nonneg_left hquot
          (zero_le_one.trans hA)) (div_nonneg hp.le (hγ_pos k).le)).trans_eq ?_
        rw [show A * (4 * (2 : ℝ) ^ k) = (A * 4) * (2 : ℝ) ^ k by ring, Real.mul_rpow (by
          positivity) (by positivity), show p / γ k = (p / q₀) * (κ⁻¹) ^ k by
          dsimp only [γ]; rw [inv_pow]; field_simp [hq₀.ne', (pow_pos hκ0 k).ne'],
          ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two]; congr 2; ring
      refine (hs.trans (mul_le_mul hfac ih (Real.rpow_nonneg (average_nonneg fun _ ↦
        Real.rpow_nonneg (hf_pos _).le _) _) (by positivity))).trans_eq ?_
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add,
        Real.rpow_add (by positivity : 0 < A * 4), Real.rpow_add two_pos]; ring
  have hbound_n : ∀ n : ℕ, (⨍ x in ball x₀ R, f x ^ γ n) ^ (1 / γ n) ≤
      ((2 : ℝ) ^ N) ^ (1 / γ n) * (C_M * I₀) := fun n ↦ by
    have hρn_pos := hR.trans (hρ_lo n)
    have hmono : ⨍ x in ball x₀ R, f x ^ γ n ≤ (2 : ℝ) ^ N * ⨍ x in ball x₀ (ρ n), f x ^ γ n := by
      have hvol_rat : volume.real (ball x₀ (ρ n)) / volume.real (ball x₀ R) ≤ (2 : ℝ) ^ N := by
        rw [volume_real_ball_eq x₀ hρn_pos, volume_real_ball_eq x₀ hR, mul_div_mul_right _ _
          (measureReal_ball_pos volume 0 one_pos).ne', ← div_pow]
        exact pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ hR]; linarith [hρ_hi n]) N
      have hset : ∫ x in ball x₀ R, f x ^ γ n ≤ ∫ x in ball x₀ (ρ n), f x ^ γ n :=
        setIntegral_mono_set (integrableOn_cont_bounded (hf_cont.rpow_const fun x ↦
          Or.inl (hf_pos x).ne') (isBounded_ball (x := x₀) (r := ρ n)))
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (hf_pos _).le _)
          (Eventually.of_forall fun _ hx ↦ ball_subset_ball (hρ_lo n).le hx)
      rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
      calc (volume.real (ball x₀ R))⁻¹ * ∫ x in ball x₀ R, f x ^ γ n
          ≤ (volume.real (ball x₀ R))⁻¹ * ∫ x in ball x₀ (ρ n), f x ^ γ n :=
            mul_le_mul_of_nonneg_left hset (inv_nonneg.mpr measureReal_nonneg)
        _ = (volume.real (ball x₀ (ρ n)) / volume.real (ball x₀ R)) *
              ((volume.real (ball x₀ (ρ n)))⁻¹ * ∫ x in ball x₀ (ρ n), f x ^ γ n) := by
            field_simp [(measureReal_ball_pos volume x₀ hρn_pos).ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right hvol_rat (mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
            (integral_nonneg fun _ ↦ Real.rpow_nonneg (hf_pos _).le _))
    have hCM : (A * 4) ^ ((p / q₀) * ∑ j ∈ Finset.range n, (κ⁻¹) ^ j) *
        2 ^ ((p / q₀) * ∑ j ∈ Finset.range n, (j : ℝ) * (κ⁻¹) ^ j) ≤ C_M := mul_le_mul
      (Real.rpow_le_rpow_of_exponent_le (by linarith) ((mul_le_mul_of_nonneg_left (geom_sum_le_inv
        (inv_nonneg.mpr hκ0.le) (inv_lt_one_of_one_lt₀ hκ) n) (by positivity)).trans_eq (by
        field_simp [hq₀.ne', hκ0.ne', hκ1.ne']))) (Real.rpow_le_rpow_of_exponent_le one_le_two
        ((mul_le_mul_of_nonneg_left (weighted_geom_sum_le_inv (inv_nonneg.mpr hκ0.le)
        (inv_lt_one_of_one_lt₀ hκ) n) (by positivity)).trans_eq (by field_simp [hq₀.ne', hκ0.ne',
        hκ1.ne']))) (by positivity) (by positivity)
    refine (Real.rpow_le_rpow (average_nonneg fun _ ↦ Real.rpow_nonneg (hf_pos _).le _) hmono
      (by positivity)).trans_eq (Real.mul_rpow (by positivity) (average_nonneg fun _ ↦
      Real.rpow_nonneg (hf_pos _).le _)) |>.trans (mul_le_mul_of_nonneg_left
      ((hiter n).trans (mul_le_mul_of_nonneg_right hCM hI₀_nn)) (by positivity))
  intro x hx; by_contra hlt; push Not at hlt; set t : ℝ := (C_M * I₀ + f x) / 2
  have hCMI : 0 ≤ C_M * I₀ := by dsimp only [C_M]; positivity
  have ht_pos : 0 < t := by dsimp only [t]; linarith [hf_pos x]
  have ht_lt : t < f x := by dsimp only [t]; linarith
  have hC_lt : C_M * I₀ < t := by dsimp only [t]; linarith
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hx)
  obtain ⟨δ₂, hδ₂, hcont₂⟩ := continuousAt_iff.mp (hf_cont.continuousAt (x := x)) (f x - t)
    (sub_pos.mpr ht_lt)
  set δ : ℝ := min δ₁ δ₂; have hδ := lt_min hδ₁ hδ₂
  have hball_sub := (ball_subset_ball (min_le_left δ₁ δ₂)).trans hsub₁
  have hlow : ∀ n : ℕ, t * (volume.real (ball x δ) / volume.real (ball x₀ R)) ^ (1 / γ n) ≤
      ((2 : ℝ) ^ N) ^ (1 / γ n) * (C_M * I₀) := fun n ↦ by
    have hfR_int : IntegrableOn (fun y ↦ f y ^ γ n) (ball x₀ R) volume :=
      integrableOn_cont_bounded (hf_cont.rpow_const fun y ↦ Or.inl (hf_pos y).ne')
        (isBounded_ball (x := x₀) (r := R))
    have hlow_int : t ^ γ n * volume.real (ball x δ) ≤ ∫ y in ball x₀ R, f y ^ γ n :=
      ((by rw [setIntegral_const, smul_eq_mul]; ring : t ^ γ n * volume.real (ball x δ) =
        ∫ _ in ball x δ, t ^ γ n)).trans_le ((setIntegral_mono_on (integrableOn_const
        measure_ball_lt_top.ne) (hfR_int.mono_set hball_sub) measurableSet_ball fun y hy ↦
        Real.rpow_le_rpow ht_pos.le (by
          have hd := hcont₂ ((mem_ball.mp hy).trans_le (min_le_right _ _))
          linarith [(abs_lt.mp (Real.dist_eq (f y) (f x) ▸ hd)).1]) (hγ_pos n).le).trans
        (setIntegral_mono_set hfR_int (Eventually.of_forall fun _ ↦ Real.rpow_nonneg
          (hf_pos _).le _) (Eventually.of_forall hball_sub)))
    have hlow_avg : t ^ γ n * (volume.real (ball x δ) / volume.real (ball x₀ R)) ≤
        ⨍ y in ball x₀ R, f y ^ γ n := by
      rw [setAverage_eq, smul_eq_mul]; exact (by ring : t ^ γ n * (volume.real (ball x δ) /
        volume.real (ball x₀ R)) = (volume.real (ball x₀ R))⁻¹ * (t ^ γ n * volume.real
        (ball x δ))).trans_le (mul_le_mul_of_nonneg_left hlow_int
        (inv_nonneg.mpr measureReal_nonneg))
    have hpow := Real.rpow_le_rpow (by positivity) hlow_avg (one_div_nonneg.mpr (hγ_pos n).le)
    rw [Real.mul_rpow (Real.rpow_nonneg ht_pos.le _) (by positivity), ← Real.rpow_mul ht_pos.le,
      mul_one_div_cancel (hγ_pos n).ne', Real.rpow_one] at hpow; exact hpow.trans (hbound_n n)
  have htend_base : ∀ {a : ℝ}, 0 < a → Tendsto (fun n ↦ a ^ (1 / γ n)) atTop (𝓝 1) :=
    fun {a} ha ↦ by simpa only [comp_def, Real.rpow_zero] using
      ((Real.continuous_const_rpow ha.ne').continuousAt.tendsto.comp (tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop_atTop_of_one_lt hκ).atTop_mul_const hq₀)))
  exact hC_lt.not_ge (le_of_tendsto_of_tendsto (by simpa [mul_one] using (htend_base (div_pos
    (measureReal_ball_pos volume x hδ) (measureReal_ball_pos volume x₀ hR))).const_mul t)
    (by simpa [one_mul] using (htend_base (by positivity : (0 : ℝ) < 2 ^ N)).mul_const (C_M * I₀))
    (Eventually.of_forall hlow))

/-- **Moser's Harnack inequality (`1 < p < N`)**: for every `1 < p < N`, there exists a constant
`C_H(N, p) > 0` such that any entire nonnegative `C¹` weak `p`-harmonic function `u` on
`EuclideanSpace ℝ (Fin N)` satisfies `u x ≤ C_H * u y` for all `x, y ∈ Metric.ball x₀ R`
(`x₀ ∈ ℝ^N`, `R > 0`). -/
theorem harnack_nonneg_weakPHarmonic [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p < (N : ℝ)) :
    ∃ C_H : ℝ, 0 < C_H ∧
      ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ}, ContDiff ℝ 1 u → (∀ x, 0 ≤ u x) →
        (∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ),
          ∫ x, ⟪pLaplaceVec p (∇ u x), ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ = 0) →
        ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {R : ℝ}, 0 < R →
          ∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, u x ≤ C_H * u y := by
  have hp0 := zero_lt_one.trans hp1; set κ := (N : ℝ) / ((N : ℝ) - p)
  have hκ1 : 1 < κ := by rw [one_lt_div (sub_pos.mpr hpN)]; linarith
  have hκ0 := zero_lt_one.trans hκ1; set K_exp := (1 + κ) / (κ - 1)
  have hK1 : 1 ≤ K_exp := by dsimp only [K_exp]; rw [one_le_div (sub_pos.mpr hκ1)]; linarith
  obtain ⟨m₀, C_JN, hC_JN, hcross⟩ := exists_log_crossover_const_harmonic (N := N) hp1 hpN
  obtain ⟨A_mos, hA_mos, hstep⟩ := moser_step_pow (N := N) hp1 hpN hK1
  set q₀ := ((1 + κ) / 2) * (p - 1) / κ ^ m₀
  have hq₀ : 0 < q₀ := by have := sub_pos.mpr hp1; dsimp only [q₀]; positivity
  set C_M := (A_mos * 4) ^ (p * κ / (q₀ * (κ - 1))) * 2 ^ (p * κ / (q₀ * (κ - 1) ^ 2))
  have hCM_pos : 0 < C_M := by dsimp only [C_M]; positivity
  set C_H := C_M * C_JN ^ (1 / q₀) * C_M
  refine ⟨C_H, by dsimp only [C_H]; positivity, ?_⟩
  intro u hu hu_nn hu_harm_tf x₀ R hR x hx y hy
  have hu_harm : ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ z, ⟪pLaplaceVec p (∇ u z), ∇ φ z⟫_ℝ = 0 :=
    fun φ hφ hφc ↦ weakPHarmonic_contDiff_of_testFunction hp1 hu hu_harm_tf hφ hφc
  have heps : ∀ {ε : ℝ}, 0 < ε → u x + ε ≤ C_H * (u y + ε) := fun {ε} hε ↦ by
    set w : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ u z + ε
    have hw_cont : Continuous w := hu.continuous.add continuous_const
    have hw_pos : ∀ z, 0 < w z := fun z ↦ by dsimp only [w]; linarith [hu_nn z]
    have hneg_y := moser_iteration_ball hκ1 hp0 hq₀ hA_mos hR (hw_cont.inv₀ fun z ↦
      (hw_pos z).ne') (fun z ↦ inv_pos.mpr (hw_pos z)) (fun {ρ₁ ρ₂ j} hlo h12 _ h21 ↦ by
      set γj : ℝ := -(κ ^ j * q₀)
      have hγj_gap : |γj| ≤ K_exp * |γj - (p - 1)| := by
        dsimp only [γj]; rw [abs_neg, abs_of_pos (by positivity), abs_of_neg (by
          linarith [sub_pos.mpr hp1, show 0 < κ ^ j * q₀ by positivity])]
        exact (by linarith [sub_pos.mpr hp1] : κ ^ j * q₀ ≤ 1 * (κ ^ j * q₀ + (p - 1))).trans <|
          (mul_le_mul_of_nonneg_right hK1 (by have := sub_pos.mpr hp1; positivity)).trans_eq
            (by ring)
      have hs := hstep hu hu_nn hu_harm hε x₀ (hR.trans_le hlo) h12 h21 (γ := γj)
        (by dsimp only [γj]; exact neg_ne_zero.mpr (by positivity))
        (by dsimp only [γj]; linarith [show 0 < κ ^ j * q₀ by positivity]) hγj_gap
      rwa [average_congr (Eventually.of_forall fun z ↦ show w z ^ (κ * γj) =
          (w z)⁻¹ ^ (κ * (κ ^ j * q₀)) by dsimp only [γj]; rw [mul_neg,
          Real.rpow_neg (hw_pos z).le, Real.inv_rpow (hw_pos z).le]),
        average_congr (Eventually.of_forall fun z ↦ show w z ^ γj = (w z)⁻¹ ^ (κ ^ j * q₀) by
          dsimp only [γj]; rw [Real.rpow_neg (hw_pos z).le, Real.inv_rpow (hw_pos z).le]),
        show |γj| = κ ^ j * q₀ by dsimp only [γj]; rw [abs_neg, abs_of_pos
          (by positivity)]] at hs) y hy
    have hpos_x := moser_iteration_ball hκ1 hp0 hq₀ hA_mos hR hw_cont hw_pos (fun {ρ₁ ρ₂ j}
        hlo h12 _ h21 ↦ by
      set γj : ℝ := κ ^ j * q₀; have hγj_pos : 0 < γj := by dsimp only [γj]; positivity
      have hγj_gap : |γj| ≤ K_exp * |γj - (p - 1)| := by
        rw [abs_of_pos hγj_pos]; by_cases hj : j < m₀
        · have hpow_le : κ ^ j ≤ κ ^ m₀ / κ := by
            rw [le_div_iff₀ hκ0, ← pow_succ]; exact pow_le_pow_right₀ hκ1.le hj
          have hγj_hi : γj ≤ ((1 + κ) / (2 * κ)) * (p - 1) := by
            dsimp only [γj, q₀]; calc κ ^ j * (((1 + κ) / 2) * (p - 1) / κ ^ m₀)
                ≤ (κ ^ m₀ / κ) * (((1 + κ) / 2) * (p - 1) / κ ^ m₀) :=
                  mul_le_mul_of_nonneg_right hpow_le (by have := sub_pos.mpr hp1; positivity)
              _ = ((1 + κ) / (2 * κ)) * (p - 1) := by field_simp [(pow_pos hκ0 m₀).ne', hκ0.ne']
          have hlt_p1 : γj < p - 1 := by
            have : (1 + κ) / (2 * κ) < 1 := by rw [div_lt_one (by positivity)]; linarith
            nlinarith [sub_pos.mpr hp1]
          rw [abs_of_neg (sub_neg.mpr hlt_p1)]
          have : 2 * κ * γj ≤ (1 + κ) * (p - 1) := by
            have := mul_le_mul_of_nonneg_left hγj_hi (by positivity : (0 : ℝ) ≤ 2 * κ)
            rwa [show 2 * κ * (((1 + κ) / (2 * κ)) * (p - 1)) = (1 + κ) * (p - 1) by
              field_simp [hκ0.ne']] at this
          dsimp only [K_exp]; rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hκ1)]; linarith
        · have hγj_lo : ((1 + κ) / 2) * (p - 1) ≤ γj := by
            dsimp only [γj, q₀]; calc ((1 + κ) / 2) * (p - 1) = κ ^ m₀ * (((1 + κ) / 2) *
                (p - 1) / κ ^ m₀) := by field_simp [(pow_pos hκ0 m₀).ne']
              _ ≤ κ ^ j * (((1 + κ) / 2) * (p - 1) / κ ^ m₀) := mul_le_mul_of_nonneg_right
                  (pow_le_pow_right₀ hκ1.le (Nat.le_of_not_lt hj))
                  (by have := sub_pos.mpr hp1; positivity)
          have hgt_p1 : p - 1 < γj := by
            have : 1 < (1 + κ) / 2 := by linarith
            nlinarith [sub_pos.mpr hp1]
          rw [abs_of_pos (sub_pos.mpr hgt_p1)]; dsimp only [K_exp]
          rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hκ1)]; linarith
      have hγjp : γj ≠ p - 1 := fun heq ↦ by
        have hbad := hγj_gap; rw [heq, sub_self, abs_zero, mul_zero] at hbad
        exact (abs_pos.mpr (heq ▸ hγj_pos.ne')).not_ge hbad
      simpa only [abs_of_pos hγj_pos] using hstep hu hu_nn hu_harm hε x₀ (hR.trans_le hlo) h12 h21
        (γ := γj) hγj_pos.ne' hγjp hγj_gap) x hx
    set I_pos := (⨍ z in ball x₀ (2 * R), w z ^ q₀) ^ (1 / q₀)
    set I_neg := (⨍ z in ball x₀ (2 * R), ((w z)⁻¹) ^ q₀) ^ (1 / q₀)
    have hI_neg_eq : I_neg = (⨍ z in ball x₀ (2 * R), w z ^ (-q₀)) ^ (1 / q₀) := by
      dsimp only [I_neg]; congr 1; exact average_congr (Eventually.of_forall fun z ↦ by
        dsimp only; rw [Real.inv_rpow (hw_pos z).le, Real.rpow_neg (hw_pos z).le])
    have hI_neg_pos : 0 < I_neg := by
      rw [hI_neg_eq]; refine Real.rpow_pos_of_pos ?_ _
      have hB2_pos := measureReal_ball_pos volume x₀ (by positivity : 0 < 2 * R)
      obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x₀ (2 * R)).exists_bound_of_continuousOn
        hw_cont.continuousOn
      set M : ℝ := max M₀ 1
      have hint_low := ((by rw [setIntegral_const, smul_eq_mul]; ring : M ^ (-q₀) *
        volume.real (ball x₀ (2 * R)) = ∫ _ in ball x₀ (2 * R), M ^ (-q₀))).trans_le
        (setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) (integrableOn_cont_bounded
          (hw_cont.rpow_const fun z ↦ Or.inl (hw_pos z).ne') (isBounded_ball (x := x₀)
          (r := 2 * R))) measurableSet_ball fun z hz ↦ Real.rpow_le_rpow_of_nonpos (hw_pos z)
          ((le_abs_self (w z)).trans ((hM₀ z (ball_subset_closedBall hz)).trans (le_max_left _ _)))
          (by linarith))
      rw [setAverage_eq, smul_eq_mul]; exact mul_pos (inv_pos.mpr hB2_pos) ((mul_pos
        (Real.rpow_pos_of_pos (by positivity : 0 < M) (-q₀)) hB2_pos).trans_le hint_low)
    have hprod_le : I_pos * I_neg ≤ C_JN ^ (1 / q₀) := by
      have hrp := Real.rpow_le_rpow (mul_nonneg (average_nonneg fun z ↦
        Real.rpow_nonneg (hw_pos z).le _) (average_nonneg fun z ↦ Real.rpow_nonneg (hw_pos z).le _))
        (hcross hu hu_nn hu_harm hε x₀ hR) (by positivity : 0 ≤ 1 / q₀)
      rw [Real.mul_rpow (average_nonneg fun z ↦ Real.rpow_nonneg (hw_pos z).le _)
        (average_nonneg fun z ↦ Real.rpow_nonneg (hw_pos z).le _), ← hI_neg_eq] at hrp; exact hrp
    have hI_pos_le := (mul_inv_cancel_right₀ hI_neg_pos.ne' I_pos).symm.trans_le
      (mul_le_mul_of_nonneg_right hprod_le (inv_nonneg.mpr hI_neg_pos.le))
    have hI_neg_inv_le : I_neg⁻¹ ≤ C_M * w y := by
      have h2 : I_neg⁻¹ * ((w y)⁻¹ * w y) ≤ I_neg⁻¹ * (C_M * I_neg * w y) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hneg_y (hw_pos y).le)
          (inv_nonneg.mpr hI_neg_pos.le)
      rw [inv_mul_cancel₀ (hw_pos y).ne', mul_one] at h2
      exact h2.trans_eq (by field_simp [hI_neg_pos.ne'])
    exact (hpos_x.trans (mul_le_mul_of_nonneg_left (hI_pos_le.trans (mul_le_mul_of_nonneg_left
      hI_neg_inv_le (by positivity))) hCM_pos.le)).trans_eq (by dsimp only [C_H]; ring)
  have h0 : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun j ↦ one_div ((j : ℝ) + 1)
  have hL : Tendsto (fun j : ℕ ↦ u x + ((j : ℝ) + 1)⁻¹) atTop (𝓝 (u x)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := u x)).add h0
  have hR' : Tendsto (fun j : ℕ ↦ C_H * (u y + ((j : ℝ) + 1)⁻¹)) atTop (𝓝 (C_H * u y)) := by
    simpa only [add_zero] using ((tendsto_const_nhds (x := u y)).add h0).const_mul C_H
  exact le_of_tendsto_of_tendsto hL hR' (Eventually.of_forall fun j ↦ heps (by positivity))

/-- **Serrin–Zou Liouville Theorem for Entire Nonnegative `p`-Harmonic Functions**: for every
`1 < p < ∞` and `N ≥ 1`, every entire nonnegative `C¹` weak `p`-harmonic function
`u : EuclideanSpace ℝ (Fin N) → ℝ` (`∫ ⟪J_p(∇u), ∇φ⟫ = 0` for all `φ ∈ 𝓓(⊤, ℝ)`) is constant. -/
theorem const_of_nonneg_weakPHarmonic [NeZero N] {p : ℝ} (hp1 : 1 < p)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ 1 u) (hu_nn : ∀ x, 0 ≤ u x)
    (hu_harm : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ),
      ∫ x, ⟪pLaplaceVec p (∇ u x), ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ = 0) :
    ∃ c : ℝ, ∀ x, u x = c := by
  by_cases hNp : (N : ℝ) ≤ p
  · exact const_of_nonneg_weakPLaplaceSupersol_of_le hp1 hNp hu hu_nn fun φ hφ hφc _ ↦
      (weakPHarmonic_contDiff_of_testFunction hp1 hu hu_harm hφ hφc).ge
  · obtain ⟨C_H, hCH_pos, hharn⟩ := harnack_nonneg_weakPHarmonic (N := N) hp1 (lt_of_not_ge hNp)
    set m : ℝ := sInf (range u); have hbdd : BddBelow (range u) := ⟨0, fun _ ⟨z, hz⟩ ↦ hz ▸ hu_nn z⟩
    set v : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ u z - m
    have hv_nn : ∀ z, 0 ≤ v z := fun z ↦ sub_nonneg.mpr (csInf_le hbdd ⟨z, rfl⟩)
    refine ⟨m, fun x ↦ sub_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
      (hv_nn x))⟩
    rw [zero_add]; obtain ⟨_, ⟨y, rfl⟩, hy⟩ := (csInf_lt_iff hbdd ⟨u 0, 0, rfl⟩).mp
      (by linarith [div_pos hδ hCH_pos] : m < m + δ / C_H)
    set R := max ‖x‖ ‖y‖ + 1
    exact (hharn (hu.sub contDiff_const) hv_nn (fun φ ↦ by
      simp only [show (fun z ↦ ∇ (fun z ↦ u z - m) z) = ∇ u from funext fun z ↦ by
        simp [gradient, fderiv_sub_const]]
      exact hu_harm φ) 0 (R := R) (by positivity) x (by
      rw [mem_ball, dist_zero_right]; dsimp only [R]; linarith [le_max_left ‖x‖ ‖y‖]) y (by
      rw [mem_ball, dist_zero_right]; dsimp only [R]; linarith [le_max_right ‖x‖ ‖y‖])).trans
      ((mul_le_mul_of_nonneg_left (by dsimp only [v]; linarith : v y < δ / C_H).le
        hCH_pos.le).trans_eq (mul_div_cancel₀ δ hCH_pos.ne'))

/-- `C_c¹`-tested variant of `const_of_nonneg_weakPHarmonic`: every entire nonnegative `C¹`
function satisfying `∫ ⟪J_p(∇u), ∇φ⟫ = 0` for all `φ ∈ C_c¹(ℝ^N)` is constant. -/
theorem const_of_nonneg_weakPHarmonic_contDiff [NeZero N] {p : ℝ} (hp1 : 1 < p)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ 1 u) (hu_nn : ∀ x, 0 ≤ u x)
    (hu_harm : ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x, ⟪pLaplaceVec p (∇ u x), ∇ φ x⟫_ℝ = 0) :
    ∃ c : ℝ, ∀ x, u x = c :=
  const_of_nonneg_weakPHarmonic hp1 hu hu_nn fun φ ↦
    hu_harm (φ : EuclideanSpace ℝ (Fin N) → ℝ) (φ.contDiff.of_le (by simp)) φ.hasCompactSupport

end HarmonicLiouville

/-! ### 5. Sharpness and Non-Vacuity Witnesses -/
section Witnesses
/-- **Witness 1 (non-vacuity)**: the constant function `u ≡ 1` on `EuclideanSpace ℝ (Fin N)` is
`C^∞`, nonnegative, and weakly `p`-harmonic for every `1 < p < ∞` and `N : ℕ`. -/
theorem const_one_isWeakPHarmonic {N : ℕ} {p : ℝ} (_hp1 : 1 < p) :
    ContDiff ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ)) ∧
      (∀ _ : EuclideanSpace ℝ (Fin N), (0 : ℝ) ≤ 1) ∧
      (∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ),
        ∫ x, ⟪pLaplaceVec p (∇ (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ)) x),
          ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ = 0) :=
  ⟨contDiff_const, fun _ ↦ zero_le_one, fun φ ↦ by simp [gradient]⟩
/-- **Witness 2 (sharpness of `N ≤ p`)**: the explicit radial function
`u(x) = (1 + ‖x‖^2)^{-1/2}` on `EuclideanSpace ℝ (Fin 3)`, which is smooth, strictly positive,
nonconstant, and weakly `2`-superharmonic (`-Δu > 0`), showing that
`const_of_nonneg_weakPLaplaceSupersol_of_le` fails when `N = 3 > 2 = p`. -/
@[expose] def serrinZouRadialWitness (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ))
/-- Definitional unfolding of `serrinZouRadialWitness`. -/
theorem serrinZouRadialWitness_def (x : EuclideanSpace ℝ (Fin 3)) :
    serrinZouRadialWitness x = (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ)) := rfl
/-- Evaluation of `serrinZouRadialWitness` at the origin. -/
@[simp] theorem serrinZouRadialWitness_zero : serrinZouRadialWitness 0 = 1 := by
  simp [serrinZouRadialWitness]
/-- Strict positivity of `serrinZouRadialWitness` everywhere on `ℝ³`. -/
theorem serrinZouRadialWitness_pos (x : EuclideanSpace ℝ (Fin 3)) :
    0 < serrinZouRadialWitness x := Real.rpow_pos_of_pos (by positivity) _
/-- Global smoothness (`C^∞`) of `serrinZouRadialWitness` on `ℝ³`. -/
theorem contDiff_serrinZouRadialWitness : ContDiff ℝ ∞ serrinZouRadialWitness :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun x ↦ by positivity
/-- Nonconstancy of `serrinZouRadialWitness` on `ℝ³`. -/
theorem not_const_serrinZouRadialWitness :
    ¬ ∃ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin 3), serrinZouRadialWitness x = c := by
  rintro ⟨c, hc⟩
  have h0 := hc 0; have h1 := hc (EuclideanSpace.single (0 : Fin 3) 1)
  rw [serrinZouRadialWitness_zero] at h0
  rw [serrinZouRadialWitness_def, PiLp.norm_single, norm_one, one_pow,
    show (1 : ℝ) + 1 = 2 by norm_num] at h1
  linarith [(Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num : -(1 / 2 : ℝ) < 0)).trans_eq
    (Real.rpow_zero 2)]
/-- Explicit gradient formula `∇ serrinZouRadialWitness x = -((1 + ‖x‖^2)^{-3/2}) • x`. -/
theorem gradient_serrinZouRadialWitness (x : EuclideanSpace ℝ (Fin 3)) :
    ∇ serrinZouRadialWitness x = -((1 + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ))) • x := by
  have hs_pos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hs_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ 1 + ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    simpa [two_smul] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
  have hr_fd : HasFDerivAt serrinZouRadialWitness
      ((-((1 + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ)))) • innerSL ℝ x) x := by
    refine (((Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hs_pos.ne')).comp_hasFDerivAt
      x hs_fd).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num, smul_smul]; congr 1; ring
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm (innerSL ℝ x) = x :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm_apply_apply x
  rw [gradient, hr_fd.fderiv, map_smul, hdual]
/-- Explicit Laplacian formula `Δ serrinZouRadialWitness x = -3 * (1 + ‖x‖^2)^{-5/2} < 0`. -/
theorem laplacian_serrinZouRadialWitness (x : EuclideanSpace ℝ (Fin 3)) :
    Δ serrinZouRadialWitness x = -3 * (1 + ‖x‖ ^ 2) ^ (-(5 / 2 : ℝ)) := by
  have hs_pos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hs_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ 1 + ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    simpa [two_smul] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ -((1 + ‖y‖ ^ 2) ^ (-(3 / 2 : ℝ)))
  have hf_fd : HasFDerivAt f ((3 * (1 + ‖x‖ ^ 2) ^ (-(5 / 2 : ℝ))) • innerSL ℝ x) x := by
    refine ((((Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hs_pos.ne')).comp_hasFDerivAt
      x hs_fd).neg).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]; ext v; simp; ring
  have hg_fd : HasFDerivAt (∇ serrinZouRadialWitness) ((f x) • ContinuousLinearMap.id ℝ
      (EuclideanSpace ℝ (Fin 3)) + ((3 * (1 + ‖x‖ ^ 2) ^ (-(5 / 2 : ℝ))) •
      innerSL ℝ x).smulRight x) x := by
    rw [show ∇ serrinZouRadialWitness = fun y : EuclideanSpace ℝ (Fin 3) ↦ f y • y from
      funext gradient_serrinZouRadialWitness]; exact hf_fd.smul (hasFDerivAt_id x)
  rw [TauCeti.laplacian_eq_trace_iteratedGradientChain_one, iteratedGradientChain_succ,
    iteratedGradientChain_zero]
  change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) (fderiv ℝ (∇ serrinZouRadialWitness) x :
    _ →ₗ[ℝ] _) = _
  rw [hg_fd.fderiv, show (((3 * (1 + ‖x‖ ^ 2) ^ (-(5 / 2 : ℝ))) • innerSL ℝ x).smulRight x :
      _ →L[ℝ] _) = (3 * (1 + ‖x‖ ^ 2) ^ (-(5 / 2 : ℝ))) • ((innerSL ℝ x).smulRight x) from by
      ext v; simp [smul_smul], ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_smul, map_add, map_smul,
    map_smul, show LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) ((ContinuousLinearMap.id ℝ
      (EuclideanSpace ℝ (Fin 3)) : _ →L[ℝ] _) : _ →ₗ[ℝ] _) = 3 from by
      change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) LinearMap.id = 3
      rw [LinearMap.trace_id, finrank_euclideanSpace_fin]; norm_num,
    show LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) (((innerSL ℝ x).smulRight x : _ →L[ℝ] _) :
      _ →ₗ[ℝ] _) = ‖x‖ ^ 2 from by
      change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) ((innerSL ℝ x : _ →ₗ[ℝ] ℝ).smulRight x)
        = ‖x‖ ^ 2; rw [LinearMap.trace_smulRight]; simp]
  dsimp only [f]
  rw [show (1 + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ)) = (1 + ‖x‖ ^ 2) ^ (-(5 / 2 : ℝ)) * (1 + ‖x‖ ^ 2) from by
    rw [← Real.rpow_add_one hs_pos.ne']; congr 1; norm_num]; simp only [smul_eq_mul, neg_mul]; ring
/-- `serrinZouRadialWitness` satisfies the weak `2`-supersolution inequality
`0 ≤ ∫ ⟪J_2(∇u), ∇φ⟫` against every nonnegative `φ ∈ C_c¹(ℝ³)`. -/
theorem weakPLaplaceSupersol_serrinZouRadialWitness :
    ∀ φ : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) → 0 ≤ ∫ x, ⟪pLaplaceVec 2 (∇ serrinZouRadialWitness x), ∇ φ x⟫_ℝ := by
  intro φ hφ hφc hφ0; let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 3))
  have hgu_cd : ContDiff ℝ 1 (∇ serrinZouRadialWitness) := (InnerProductSpace.toDual ℝ
    (EuclideanSpace ℝ (Fin 3))).symm.toContinuousLinearEquiv.contDiff.comp
    ((contDiff_serrinZouRadialWitness.fderiv_right (m := (1 : ℕ∞)) (by simp)).of_le le_rfl)
  have hc_hi : ∀ i, ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 3) ↦
      ⟪∇ serrinZouRadialWitness y, b i⟫_ℝ) := fun i ↦ by
    simpa only [comp_def, innerSL_apply_apply, real_inner_comm (b i)] using
      ((innerSL ℝ (b i)).contDiff.of_le le_top).comp hgu_cd
  have hint_prod : ∀ i, Integrable (fun x ↦ ⟪∇ serrinZouRadialWitness x, b i⟫_ℝ *
      fderiv ℝ φ x (b i)) volume := fun i ↦ (continuous_mul.comp ((hc_hi i).continuous.prodMk
    ((hφ.continuous_fderiv one_ne_zero).clm_apply
      continuous_const))).integrable_of_hasCompactSupport (hasCompactSupport_of_zero (hφc.fderiv ℝ)
    fun x hx ↦ by simp [hx])
  have hint_div : ∀ i, Integrable (fun x ↦ fderiv ℝ (fun y ↦
      ⟪∇ serrinZouRadialWitness y, b i⟫_ℝ) x (b i) * φ x) volume := fun i ↦ (continuous_mul.comp
    ((((hc_hi i).continuous_fderiv one_ne_zero).clm_apply continuous_const).prodMk
      hφ.continuous)).integrable_of_hasCompactSupport (hasCompactSupport_of_zero hφc fun x hx ↦ by
      simp [hx])
  have hibp : ∀ i, ∫ x, ⟪∇ serrinZouRadialWitness x, b i⟫_ℝ * fderiv ℝ φ x (b i) =
      -∫ x, fderiv ℝ (fun y ↦ ⟪∇ serrinZouRadialWitness y, b i⟫_ℝ) x (b i) * φ x := fun i ↦
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hint_div i) (hint_prod i)
      ((continuous_mul.comp ((hc_hi i).continuous.prodMk
        hφ.continuous)).integrable_of_hasCompactSupport (hasCompactSupport_of_zero hφc fun x hx ↦ by
        simp [hx])) (fun x _ ↦ (hc_hi i).differentiable one_ne_zero x)
      (fun x _ ↦ hφ.differentiable one_ne_zero x)
  have htr_pt : ∀ x, (∑ i, fderiv ℝ (fun y ↦ ⟪∇ serrinZouRadialWitness y, b i⟫_ℝ) x (b i)) =
      Δ serrinZouRadialWitness x := fun x ↦ by
    rw [TauCeti.laplacian_eq_trace_iteratedGradientChain_one, iteratedGradientChain_succ,
      iteratedGradientChain_zero, LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪∇ serrinZouRadialWitness y, b i⟫_ℝ)
        ((innerSL ℝ (b i)).comp (fderiv ℝ (∇ serrinZouRadialWitness) x)) x := by
      simpa only [comp_def, innerSL_apply_apply, real_inner_comm (b i)] using
        (innerSL ℝ (b i)).hasFDerivAt.comp x ((hgu_cd.differentiable one_ne_zero x).hasFDerivAt)
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, innerSL_apply_apply]; rfl
  have heq : ∫ x, ⟪pLaplaceVec 2 (∇ serrinZouRadialWitness x), ∇ φ x⟫_ℝ =
      ∫ x, (-Δ serrinZouRadialWitness x) * φ x := by
    have hpt : ∀ x, ⟪pLaplaceVec 2 (∇ serrinZouRadialWitness x), ∇ φ x⟫_ℝ =
        ∑ i, ⟪∇ serrinZouRadialWitness x, b i⟫_ℝ * fderiv ℝ φ x (b i) := fun x ↦ by
      rw [pLaplaceVec_two, ← b.sum_inner_mul_inner (∇ serrinZouRadialWitness x) (∇ φ x)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_gradient_right, conj_trivial]
    simp_rw [hpt]
    rw [integral_finsetSum _ fun i _ ↦ hint_prod i]; simp_rw [hibp]
    rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ ↦ hint_div i, ← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp_rw [← Finset.sum_mul, htr_pt x, neg_mul])
  rw [heq]; refine integral_nonneg fun x ↦ mul_nonneg ?_ (hφ0 x)
  rw [laplacian_serrinZouRadialWitness x, neg_mul, neg_neg]
  exact mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)
/-- `serrinZouRadialWitness` is not weakly `2`-harmonic on `ℝ³` (by `const_of_nonneg_weakPHarmonic`
and `not_const_serrinZouRadialWitness`). -/
theorem not_weakPHarmonic_serrinZouRadialWitness :
    ¬ (∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ),
      ∫ x, ⟪pLaplaceVec 2 (∇ serrinZouRadialWitness x),
        ∇ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ = 0) := fun hharm ↦
  not_const_serrinZouRadialWitness (const_of_nonneg_weakPHarmonic one_lt_two
    (contDiff_serrinZouRadialWitness.of_le (by simp))
    (fun x ↦ (serrinZouRadialWitness_pos x).le) hharm)

end Witnesses

end TauCeti.PDE
