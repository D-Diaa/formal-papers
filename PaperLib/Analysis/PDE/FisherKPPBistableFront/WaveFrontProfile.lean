/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.BistableTravelingWave.Existence
public import PaperLib.Analysis.PDE.FisherKPP.Monostable
public import Mathlib.Basic.Real.Sign

import PaperLib.Analysis.ODE.BistableTravelingWave.Basic
import PaperLib.Analysis.ODE.BistableTravelingWave.Separatrix
import PaperLib.Analysis.PDE.FisherKPP.Nonlinearity
import PaperLib.Analysis.PDE.FisherKPP.TravelingWave
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.Normed.Group.CompactSupport
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Analysis.ODE.Gronwall

/-!
# Diffusive Fisher--KPP Minimal Wave Speed and Bistable Traveling-Wave Profiles

Analytic theory of 1D diffusive reaction--diffusion fronts `D * U'' + c * U' + f (U) = 0` (`D > 0`)
built on `PaperLib.Analysis.PDE.FisherKPP` (`PDE.IsWeakFisherKPP`, `TauCeti.PDE.kppExt`,
`TauCeti.PDE.IsTravelingFront`) and `PaperLib.Analysis.ODE.BistableTravelingWave`
(`ODE.alleeCubic`, `ODE.huxleyWave`, `ODE.IsUnitIntervalTravelingWave`,
`ODE.IsBistableTravelingWave`), under standard Lean axioms.

## Main declarations
* `Dynamics.KamkeFisherChemotaxis.{IsDiffusiveTravelingFront,diffusiveMinimalWaveSpeed}`
* `Dynamics.KamkeFisherChemotaxis.{kppTrappingTriangle,kppPhaseField}`
* `Dynamics.KamkeFisherChemotaxis.kppTrappingTriangle_positivelyInvariant`
* `Dynamics.KamkeFisherChemotaxis.fisherKPP_monotoneFront_exists_iff_speed_ge`
* `Dynamics.KamkeFisherChemotaxis.fisherKPP_minimalWaveSpeed_eq_two_sqrt`
* `Dynamics.KamkeFisherChemotaxis.IsDiffusiveBistableFront`
* `Dynamics.KamkeFisherChemotaxis.bistableFront_speedSign_eq_integralSign`
* `Dynamics.KamkeFisherChemotaxis.{bistableFront_picone_identity,bistableFront_picone_eq_zero_iff}`
-/

public section
noncomputable section
namespace Dynamics.KamkeFisherChemotaxis
open Filter MeasureTheory Set
open scoped Topology NNReal

private theorem contDiff_deriv_of_two {U : ℝ → ℝ} (h : ContDiff ℝ 2 U) : ContDiff ℝ 1 (deriv U) :=
  (contDiff_succ_iff_deriv.mp (by exact_mod_cast h : ContDiff ℝ ((1 : ℕ) + 1) U)).2.2

private theorem deriv_shift {U : ℝ → ℝ} (hU : Differentiable ℝ U) (τ : ℝ) :
    deriv (fun s ↦ U (s + τ)) = fun s ↦ deriv U (s + τ) := funext fun s ↦ by
  simpa [Function.comp_def] using
    ((hU (s + τ)).hasDerivAt.comp s ((hasDerivAt_id s).add_const τ)).deriv

private theorem deriv2_shift {U : ℝ → ℝ} (hU : Differentiable ℝ U)
    (hUd : Differentiable ℝ (deriv U)) (τ s : ℝ) :
    deriv (deriv (fun t ↦ U (t + τ))) s = deriv (deriv U) (s + τ) := by
  rw [deriv_shift hU τ]; exact congrFun (deriv_shift hUd τ) s

private theorem deriv_scale {U : ℝ → ℝ} (hU : Differentiable ℝ U) (a : ℝ) :
    deriv (fun s ↦ U (a * s)) = fun s ↦ a * deriv U (a * s) := funext fun s ↦ by
  simpa [Function.comp_def, mul_comm] using
    ((hU (a * s)).hasDerivAt.comp s (((hasDerivAt_id s).const_mul a).congr_deriv
      (by simp))).deriv

private theorem deriv2_scale {U : ℝ → ℝ} (hU : Differentiable ℝ U)
    (hUd : Differentiable ℝ (deriv U)) (a s : ℝ) :
    deriv (deriv (fun t ↦ U (a * t))) s = a ^ 2 * deriv (deriv U) (a * s) := by
  have h1 : HasDerivAt (fun t ↦ a * deriv U (a * t))
      (a * (deriv (deriv U) (a * s) * a)) s :=
    ((hUd (a * s)).hasDerivAt.comp s
      (((hasDerivAt_id s).const_mul a).congr_deriv (by simp))).const_mul a
  rw [deriv_scale hU a, h1.deriv]; ring

private theorem hasDerivAt_exp_mul (a t : ℝ) :
    HasDerivAt (fun r ↦ Real.exp (a * r)) (Real.exp (a * t) * a) t :=
  (((hasDerivAt_id t).const_mul a).congr_deriv (by simp)).exp

/-! ### 1. Weak Fisher--KPP Reaction Criteria and Extension Helpers -/

section WeakFisherKPPCriteria
/-- Any `C¹([0, 1])` reaction vanishing at `0, 1`, positive on `(0, 1)`, with nonincreasing
secant quotient `f u / u` on `(0, 1]` satisfies `PDE.IsWeakFisherKPP`. -/
theorem isWeakFisherKPP_of_antitoneOn_div {f : ℝ → ℝ} (hcd : ContDiffOn ℝ 1 f (Icc 0 1))
    (h0 : f 0 = 0) (h1 : f 1 = 0) (hpos : ∀ u ∈ Ioo 0 1, 0 < f u)
    (hanti : AntitoneOn (fun u ↦ f u / u) (Ioc 0 1)) : PDE.IsWeakFisherKPP f :=
  PDE.isWeakFisherKPP_of_isFisherKPP
    ((TauCeti.PDE.isFisherKPP_iff f).mpr ⟨hcd, h0, h1, hpos, hanti⟩)

private theorem kpp_derivWithin_pos {f : ℝ → ℝ} (hf : PDE.IsWeakFisherKPP f) :
    0 < derivWithin f (Icc 0 1) 0 := TauCeti.PDE.kppDerivZero_def f ▸ hf.derivWithin_pos

private theorem kpp_speed_pos {D c : ℝ} (hD : 0 < D) {f : ℝ → ℝ} (hf : PDE.IsWeakFisherKPP f)
    (hc : 2 * Real.sqrt (D * derivWithin f (Icc 0 1) 0) ≤ c) : 0 < c :=
  (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hD (kpp_derivWithin_pos hf)))).trans_le hc

private theorem exists_pos_lower_bound_of_Icc {f : ℝ → ℝ} {a b : ℝ} (hf : PDE.IsWeakFisherKPP f)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) : ∃ m > 0, ∀ u ∈ Icc a b, m ≤ f u := by
  have hsub : Icc a b ⊆ Ioo 0 1 := fun u hu ↦ ⟨ha.trans_le hu.1, hu.2.trans_lt hb⟩
  obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab⟩
    (hf.continuousOn.mono fun u hu ↦ Ioo_subset_Icc_self (hsub hu))
  exact ⟨f u₀, hf.pos_of_mem_Ioo (hsub hu₀), fun u hu ↦ hmin hu⟩
end WeakFisherKPPCriteria

/-! ### 2. Diffusive Fisher--KPP Traveling Fronts, Bridges, and Minimal Speed -/

/-- Diffusive Fisher--KPP traveling front `D * U'' + c * U' + f (U) = 0` (`D > 0`, `U ∈ C²`,
`0 < U < 1`, strictly decreasing with `U(-∞) = 1` and `U(+∞) = 0`). -/
def IsDiffusiveTravelingFront (D : ℝ) (f : ℝ → ℝ) (c : ℝ) (U : ℝ → ℝ) : Prop :=
  0 < D ∧ ContDiff ℝ 2 U ∧ (∀ s, U s ∈ Ioo 0 1) ∧ StrictAnti U ∧
    Tendsto U atBot (𝓝 1) ∧ Tendsto U atTop (𝓝 0) ∧
    ∀ s, D * deriv (deriv U) s + c * deriv U s + f (U s) = 0

theorem isDiffusiveTravelingFront_def (D : ℝ) (f : ℝ → ℝ) (c : ℝ) (U : ℝ → ℝ) :
    IsDiffusiveTravelingFront D f c U = (0 < D ∧ ContDiff ℝ 2 U ∧ (∀ s, U s ∈ Ioo 0 1) ∧
      StrictAnti U ∧ Tendsto U atBot (𝓝 1) ∧ Tendsto U atTop (𝓝 0) ∧
      ∀ s, D * deriv (deriv U) s + c * deriv U s + f (U s) = 0) := by rfl

@[simp, grind =] theorem isDiffusiveTravelingFront_iff (D : ℝ) (f : ℝ → ℝ) (c : ℝ) (U : ℝ → ℝ) :
    IsDiffusiveTravelingFront D f c U ↔ 0 < D ∧ ContDiff ℝ 2 U ∧ (∀ s, U s ∈ Ioo 0 1) ∧
      StrictAnti U ∧ Tendsto U atBot (𝓝 1) ∧ Tendsto U atTop (𝓝 0) ∧
      ∀ s, D * deriv (deriv U) s + c * deriv U s + f (U s) = 0 := by rfl

section DiffusiveFrontAPI
variable {D c : ℝ} {f U : ℝ → ℝ}
theorem IsDiffusiveTravelingFront.diff_pos (hU : IsDiffusiveTravelingFront D f c U) : 0 < D := hU.1

theorem IsDiffusiveTravelingFront.contDiff (hU : IsDiffusiveTravelingFront D f c U) :
    ContDiff ℝ 2 U := hU.2.1

theorem IsDiffusiveTravelingFront.continuous (hU : IsDiffusiveTravelingFront D f c U) :
    Continuous U := hU.2.1.continuous

theorem IsDiffusiveTravelingFront.differentiable (hU : IsDiffusiveTravelingFront D f c U) :
    Differentiable ℝ U := hU.2.1.differentiable (by norm_num)

theorem IsDiffusiveTravelingFront.differentiable_deriv
    (hU : IsDiffusiveTravelingFront D f c U) : Differentiable ℝ (deriv U) :=
  (contDiff_deriv_of_two hU.2.1).differentiable one_ne_zero

theorem IsDiffusiveTravelingFront.mem_Ioo (hU : IsDiffusiveTravelingFront D f c U) (s : ℝ) :
    U s ∈ Ioo 0 1 := hU.2.2.1 s

theorem IsDiffusiveTravelingFront.strictAnti (hU : IsDiffusiveTravelingFront D f c U) :
    StrictAnti U := hU.2.2.2.1

theorem IsDiffusiveTravelingFront.tendsto_atBot (hU : IsDiffusiveTravelingFront D f c U) :
    Tendsto U atBot (𝓝 1) := hU.2.2.2.2.1

theorem IsDiffusiveTravelingFront.tendsto_atTop (hU : IsDiffusiveTravelingFront D f c U) :
    Tendsto U atTop (𝓝 0) := hU.2.2.2.2.2.1

theorem IsDiffusiveTravelingFront.ode (hU : IsDiffusiveTravelingFront D f c U) (s : ℝ) :
    D * deriv (deriv U) s + c * deriv U s + f (U s) = 0 := hU.2.2.2.2.2.2 s

/-- Spatial translation preserves `IsDiffusiveTravelingFront`. -/
theorem IsDiffusiveTravelingFront.translate (hU : IsDiffusiveTravelingFront D f c U) (τ : ℝ) :
    IsDiffusiveTravelingFront D f c (fun s ↦ U (s + τ)) :=
  ⟨hU.diff_pos, hU.contDiff.comp (contDiff_id.add contDiff_const),
    fun s ↦ hU.mem_Ioo (s + τ), fun _ _ hlt ↦ hU.strictAnti (by linarith),
    hU.tendsto_atBot.comp (tendsto_id.atBot_add tendsto_const_nhds),
    hU.tendsto_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds), fun s ↦ by
      rw [deriv2_shift hU.differentiable hU.differentiable_deriv τ s,
        congrFun (deriv_shift hU.differentiable τ) s]; exact hU.ode (s + τ)⟩

private theorem IsDiffusiveTravelingFront.scale {a : ℝ} (hU : IsDiffusiveTravelingFront D f c U)
    (ha : 0 < a) : IsDiffusiveTravelingFront (D / a ^ 2) f (c / a) (fun s ↦ U (a * s)) :=
  ⟨div_pos hU.diff_pos (sq_pos_of_pos ha), hU.contDiff.comp (contDiff_const.mul contDiff_id),
    fun s ↦ hU.mem_Ioo (a * s), fun _ _ hlt ↦ hU.strictAnti (mul_lt_mul_of_pos_left hlt ha),
    hU.tendsto_atBot.comp (tendsto_id.const_mul_atBot ha),
    hU.tendsto_atTop.comp (tendsto_id.const_mul_atTop ha), fun s ↦ by
      rw [deriv2_scale hU.differentiable hU.differentiable_deriv a s,
        congrFun (deriv_scale hU.differentiable a) s]
      have hode := hU.ode (a * s); field_simp [ha.ne'] at hode ⊢; linarith⟩

/-- Unit-diffusivity equivalence with `TauCeti.PDE.IsTravelingFront`. -/
theorem isDiffusiveTravelingFront_one_iff_isTravelingFront :
    IsDiffusiveTravelingFront 1 f c U ↔ TauCeti.PDE.IsTravelingFront f c U := by
  rw [isDiffusiveTravelingFront_iff, TauCeti.PDE.isTravelingFront_iff]
  refine ⟨fun ⟨_, hcd, hmem, hanti, hbot, htop, hode⟩ ↦ ⟨hcd, hmem, hanti, hbot, htop, fun s ↦ by
      rw [TauCeti.PDE.kppExt_of_mem_Icc (Ioo_subset_Icc_self (hmem s))]; simpa using hode s⟩,
    fun ⟨hcd, hmem, hanti, hbot, htop, hode⟩ ↦ ⟨zero_lt_one, hcd, hmem, hanti, hbot, htop,
      fun s ↦ by have hs := hode s
                 rw [TauCeti.PDE.kppExt_of_mem_Icc (Ioo_subset_Icc_self (hmem s))] at hs
                 simpa using hs⟩⟩

/-- Diffusive spatial rescaling equivalence with `TauCeti.PDE.IsTravelingFront`. -/
theorem isDiffusiveTravelingFront_iff_isTravelingFront_rescaled (hD : 0 < D) :
    IsDiffusiveTravelingFront D f c U ↔
      TauCeti.PDE.IsTravelingFront f (c / Real.sqrt D) (fun s ↦ U (Real.sqrt D * s)) := by
  set a := Real.sqrt D; have ha : 0 < a := Real.sqrt_pos.mpr hD
  have ha2 : a ^ 2 = D := Real.sq_sqrt hD.le
  have heq : (fun s ↦ U (a * (a⁻¹ * s))) = U := funext fun s ↦ by simp [mul_inv_cancel_left₀ ha.ne']
  rw [← isDiffusiveTravelingFront_one_iff_isTravelingFront]
  exact ⟨fun hU ↦ by simpa [ha2, div_self hD.ne'] using hU.scale ha, fun hW ↦ by
    simpa [heq, inv_pow, div_inv_eq_mul, ha2, div_mul_cancel₀ _ ha.ne'] using
      hW.scale (inv_pos.mpr ha)⟩

theorem IsDiffusiveTravelingFront.deriv_neg (hU : IsDiffusiveTravelingFront D f c U)
    (hf : PDE.IsWeakFisherKPP f) (s : ℝ) : deriv U s < 0 := by
  have hnp : ∀ t : ℝ, deriv U t ≤ 0 := fun _ ↦ hU.strictAnti.antitone.deriv_nonpos
  by_contra hnot; have hz : deriv U s = 0 := le_antisymm (hnp s) (not_lt.mp hnot)
  have hmax : IsLocalMax (deriv U) s := Filter.Eventually.of_forall fun t ↦ (hnp t).trans_eq hz.symm
  have hode := hU.ode s; rw [hmax.deriv_eq_zero, hz] at hode
  linarith [hf.pos_of_mem_Ioo (hU.mem_Ioo s)]
end DiffusiveFrontAPI
private theorem heteroclinic_speed_pos {D c : ℝ} {f U : ℝ → ℝ}
    (hf : PDE.IsWeakFisherKPP f) (hU_cd : ContDiff ℝ 2 U) (hU_mem : ∀ s, U s ∈ Ioo 0 1)
    (hbot : Tendsto U atBot (𝓝 1)) (htop : Tendsto U atTop (𝓝 0))
    (hode : ∀ s, D * deriv (deriv U) s + c * deriv U s + f (U s) = 0) : 0 < c := by
  let g : ℝ → ℝ := fun s ↦ D * deriv U s + c * U s
  have hg : StrictAnti g := strictAnti_of_deriv_neg fun s ↦ by
    have h := (((contDiff_deriv_of_two hU_cd).differentiable one_ne_zero s).hasDerivAt.const_mul
      D).fun_add (((hU_cd.differentiable (by norm_num)) s).hasDerivAt.const_mul c)
    rw [show D * deriv (deriv U) s + c * deriv U s = -f (U s) by linarith [hode s]] at h
    exact h.deriv ▸ neg_neg_of_pos (hf.pos_of_mem_Ioo (hU_mem s))
  have hslope (x : ℝ) : ∃ ζ ∈ Ioo x (x + 1), deriv U ζ = U (x + 1) - U x := by
    obtain ⟨ζ, hζ, hs⟩ := exists_deriv_eq_slope U (by linarith : x < x + 1)
      hU_cd.continuous.continuousOn (hU_cd.differentiable (by norm_num)).differentiableOn
    exact ⟨ζ, hζ, by simpa using hs⟩
  choose ζ hζm hζd using fun n : ℕ ↦ hslope (n : ℝ)
  choose ξ hξm hξd using fun n : ℕ ↦ hslope (-((n : ℝ) + 1))
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hnb : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp hn
  have hζt : Tendsto ζ atTop atTop := tendsto_atTop_mono (fun n ↦ (hζm n).1.le) hn
  have hξb : Tendsto ξ atTop atBot := tendsto_atBot_mono (fun n ↦ by linarith [(hξm n).2]) hnb
  have hgζ : Tendsto (fun n ↦ g (ζ n)) atTop (𝓝 0) :=
    by simpa [g, hζd] using ((((htop.comp (hn.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).sub
      (htop.comp hn)).const_mul D).add ((htop.comp hζt).const_mul c))
  have hgξ : Tendsto (fun n ↦ g (ξ n)) atTop (𝓝 c) := by
    have hd : Tendsto (fun n ↦ deriv U (ξ n)) atTop (𝓝 0) :=
      by simpa [hξd, show ∀ n : ℕ, -((n : ℝ) + 1) + 1 = -(n : ℝ) by intro n; ring] using
        (hbot.comp hnb).sub (hbot.comp (tendsto_neg_atTop_atBot.comp
          (hn.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))))
    simpa [g] using (hd.const_mul D).add ((hbot.comp hξb).const_mul c)
  exact (le_of_tendsto hgζ ((hζt.eventually (Ici_mem_atTop 1)).mono fun _ hn ↦
    hg.antitone hn)).trans_lt ((hg zero_lt_one).trans_le (ge_of_tendsto hgξ
    ((hξb.eventually (Iic_mem_atBot 0)).mono fun _ hn ↦ hg.antitone hn)))

theorem IsDiffusiveTravelingFront.speed_pos {D c : ℝ} {f U : ℝ → ℝ}
    (hU : IsDiffusiveTravelingFront D f c U) (hf : PDE.IsWeakFisherKPP f) : 0 < c :=
  heteroclinic_speed_pos hf hU.contDiff hU.mem_Ioo hU.tendsto_atBot hU.tendsto_atTop hU.ode

/-- Minimal diffusive traveling-wave speed. -/
def diffusiveMinimalWaveSpeed (D : ℝ) (f : ℝ → ℝ) : ℝ :=
  sInf {c : ℝ | ∃ U : ℝ → ℝ, IsDiffusiveTravelingFront D f c U}

theorem diffusiveMinimalWaveSpeed_def (D : ℝ) (f : ℝ → ℝ) : diffusiveMinimalWaveSpeed D f =
    sInf {c : ℝ | ∃ U : ℝ → ℝ, IsDiffusiveTravelingFront D f c U} := by rfl

/-! ### 3. Positively Invariant Trapping Triangles and Supercritical Shooting -/

/-- Phase-plane trapping triangle `{(u, v) | 0 ≤ u ≤ 1, -lam * u ≤ v ≤ 0}`. -/
def kppTrappingTriangle (lam : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ -lam * p.1 ≤ p.2 ∧ p.2 ≤ 0}

theorem kppTrappingTriangle_def (lam : ℝ) : kppTrappingTriangle lam =
    {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ -lam * p.1 ≤ p.2 ∧ p.2 ≤ 0} := by rfl

@[simp, grind =] theorem mem_kppTrappingTriangle (lam : ℝ) (p : ℝ × ℝ) :
    p ∈ kppTrappingTriangle lam ↔ 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ -lam * p.1 ≤ p.2 ∧ p.2 ≤ 0 := by rfl

/-- Autonomous planar vector field `(u, v) ↦ (v, -(c v + kppExt f u) / D)`. -/
def kppPhaseField (D c : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, -(c * p.2 + TauCeti.PDE.kppExt f p.1) / D)

theorem kppPhaseField_def (D c : ℝ) (f : ℝ → ℝ) :
    kppPhaseField D c f = fun p ↦ (p.2, -(c * p.2 + TauCeti.PDE.kppExt f p.1) / D) := by rfl

@[simp, grind =] theorem kppPhaseField_apply (D c : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) :
    kppPhaseField D c f p = (p.2, -(c * p.2 + TauCeti.PDE.kppExt f p.1) / D) := by rfl

private theorem trapping_quad_half_speed {D c : ℝ} (hD : 0 < D) {f : ℝ → ℝ}
    (hf : PDE.IsWeakFisherKPP f) (hc : 2 * Real.sqrt (D * derivWithin f (Icc 0 1) 0) ≤ c) :
    D * (c / (2 * D)) ^ 2 - c * (c / (2 * D)) + derivWithin f (Icc 0 1) 0 ≤ 0 := by
  have h1 := pow_le_pow_left₀ (by positivity) hc 2
  rw [mul_pow, Real.sq_sqrt (mul_pos hD (kpp_derivWithin_pos hf)).le] at h1
  rw [show D * (c / (2 * D)) ^ 2 - c * (c / (2 * D)) + derivWithin f (Icc 0 1) 0 =
    (4 * (D * derivWithin f (Icc 0 1) 0) - c ^ 2) / (4 * D) by field_simp [hD.ne']; ring]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

/-- `∃ lam > 0, D * lam ^ 2 - c * lam + f'(0) ≤ 0` iff `2 * √(D * f'(0)) ≤ c`. -/
theorem exists_trapping_exponent_iff {D c : ℝ} (hD : 0 < D) {f : ℝ → ℝ}
    (hf : PDE.IsWeakFisherKPP f) :
    (∃ lam : ℝ, 0 < lam ∧ D * lam ^ 2 - c * lam + derivWithin f (Icc 0 1) 0 ≤ 0) ↔
      2 * Real.sqrt (D * derivWithin f (Icc 0 1) 0) ≤ c := by
  have hd0 := kpp_derivWithin_pos hf
  refine ⟨fun ⟨lam, hlam, hquad⟩ ↦ ?_, fun hc ↦ ⟨c / (2 * D), div_pos ((mul_pos two_pos
      (Real.sqrt_pos.mpr (mul_pos hD hd0))).trans_le hc) (by positivity),
    trapping_quad_half_speed hD hf hc⟩⟩
  have hc : 0 < c := by nlinarith [mul_pos hD (sq_pos_of_pos hlam), hd0]
  rw [← Real.sqrt_sq hc.le, ← Real.sqrt_sq zero_le_two, ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (c - 2 * D * lam)])

/-- Inward pointing of `kppPhaseField D c f` along all three edges of `kppTrappingTriangle lam`. -/
theorem kppPhaseField_inward_kppTrappingTriangle {D c lam : ℝ} (hD : 0 < D)
    {f : ℝ → ℝ} (hf : PDE.IsWeakFisherKPP f)
    (hlc : D * lam ^ 2 - c * lam + derivWithin f (Icc 0 1) 0 ≤ 0) {p : ℝ × ℝ}
    (hp : p ∈ kppTrappingTriangle lam) :
    (p.2 = 0 → (kppPhaseField D c f p).2 ≤ 0) ∧ (p.1 = 1 → (kppPhaseField D c f p).1 ≤ 0) ∧
      (p.2 = -lam * p.1 → 0 ≤ lam * (kppPhaseField D c f p).1 + (kppPhaseField D c f p).2) := by
  rw [mem_kppTrappingTriangle] at hp
  refine ⟨fun hv0 ↦ ?_, fun hu1 ↦ by simpa [hu1] using hp.2.2.2, fun hdiag ↦ ?_⟩
  · simp only [kppPhaseField_apply, hv0, mul_zero, zero_add]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (hf.isCompactMonostable.kppExt_nonneg p.1)) hD.le
  · simp only [kppPhaseField_apply, hdiag]
    rw [show lam * (-lam * p.1) + -(c * (-lam * p.1) + TauCeti.PDE.kppExt f p.1) / D =
      (-(D * lam ^ 2 - c * lam + derivWithin f (Icc 0 1) 0) * p.1 +
        (derivWithin f (Icc 0 1) 0 * p.1 - TauCeti.PDE.kppExt f p.1)) / D by
      field_simp [hD.ne']; ring]
    have hle := TauCeti.PDE.kppDerivZero_def f ▸ hf.kppExt_le_mul_derivZero hp.1
    exact div_nonneg (add_nonneg (mul_nonneg (neg_nonneg.mpr hlc) hp.1) (sub_nonneg.mpr hle)) hD.le

private theorem lipschitzWith_kppPhaseField {D c : ℝ} (hD : 0 < D) {f : ℝ → ℝ}
    (hf : PDE.IsWeakFisherKPP f) : ∃ K : ℝ≥0, LipschitzWith K (kppPhaseField D c f) := by
  obtain ⟨L, hL⟩ := hf.isCompactMonostable.exists_lipschitzWith_kppExt
  let Dnn : ℝ≥0 := ⟨D⁻¹, inv_nonneg.mpr hD.le⟩; let K : ℝ≥0 := max 1 (Dnn * (‖c‖₊ + L))
  refine ⟨K, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
  have hKD : D⁻¹ * (|c| + (L : ℝ)) ≤ K := by
    have h2 : ((Dnn * (‖c‖₊ + L) : ℝ≥0) : ℝ) ≤ K := NNReal.coe_le_coe.mpr (le_max_right _ _)
    rwa [NNReal.coe_mul, NNReal.coe_add, coe_nnNorm, Real.norm_eq_abs] at h2
  have hfst : dist p.2 q.2 ≤ (K : ℝ) * dist p q := by
    rw [Prod.dist_eq]; exact (le_max_right _ _).trans (le_mul_of_one_le_left
      (le_max_of_le_left dist_nonneg) (NNReal.one_le_coe.mpr (le_max_left _ _)))
  have hsnd : dist (-(c * p.2 + TauCeti.PDE.kppExt f p.1) / D)
      (-(c * q.2 + TauCeti.PDE.kppExt f q.1) / D) ≤ (K : ℝ) * dist p q := by
    rw [Real.dist_eq, show -(c * p.2 + TauCeti.PDE.kppExt f p.1) / D -
      -(c * q.2 + TauCeti.PDE.kppExt f q.1) / D =
      (-(c * (p.2 - q.2)) - (TauCeti.PDE.kppExt f p.1 - TauCeti.PDE.kppExt f q.1)) / D by ring,
      abs_div, abs_of_pos hD, div_eq_inv_mul]
    have hp1' : |TauCeti.PDE.kppExt f p.1 - TauCeti.PDE.kppExt f q.1| ≤ (L : ℝ) * dist p q := by
      rw [← Real.dist_eq, Prod.dist_eq]
      exact (hL.dist_le_mul p.1 q.1).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) L.2)
    have hp2' : |-(c * (p.2 - q.2))| ≤ |c| * dist p q := by
      rw [abs_neg, abs_mul, ← Real.dist_eq, Prod.dist_eq]; gcongr; exact le_max_right _ _
    have hnum := (abs_sub _ _).trans (add_le_add hp2' hp1')
    nlinarith [inv_nonneg.mpr hD.le, dist_nonneg (x := p) (y := q)]
  simpa [kppPhaseField_apply, Prod.dist_eq] using max_le hfst hsnd

private theorem exists_first_zero_of_Icc {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b)) (ha : 0 < g a) (hneg : ∃ x ∈ Icc a b, g x ≤ 0) :
    ∃ x₀ ∈ Ioc a b, g x₀ = 0 ∧ ∀ x ∈ Icc a x₀, 0 ≤ g x := by
  let S : Set ℝ := Icc a b ∩ g ⁻¹' Iic 0; have hSb : BddBelow S := ⟨a, fun _ hx ↦ hx.1.1⟩
  set x₀ := sInf S
  have hx₀ := (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csInf_mem hneg hSb
  have hgt : a < x₀ := lt_of_le_of_ne hx₀.1.1 fun h ↦ by linarith [show g a ≤ 0 from h ▸ hx₀.2]
  have hlt : ∀ x ∈ Ico a x₀, 0 < g x := fun x hx ↦ not_le.mp fun hle ↦
    (csInf_le hSb ⟨⟨hx.1, hx.2.le.trans hx₀.1.2⟩, hle⟩).not_gt hx.2
  have hnn : 0 ≤ g x₀ :=
    have : (𝓝[Ico a x₀] x₀).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hgt]; infer_instance
    ge_of_tendsto ((hg x₀ hx₀.1).tendsto.mono_left (nhdsWithin_mono x₀
      fun (_ : ℝ) (hx : _ ∈ Ico a x₀) ↦ ⟨hx.1, hx.2.le.trans hx₀.1.2⟩))
      (eventually_of_mem self_mem_nhdsWithin fun x hx ↦ (hlt x hx).le)
  exact ⟨x₀, ⟨hgt, hx₀.1.2⟩, le_antisymm hx₀.2 hnn, fun x hx ↦
    (eq_or_lt_of_le hx.2).elim (fun h ↦ h ▸ hnn) fun h ↦ (hlt x ⟨hx.1, h⟩).le⟩

private theorem kpp_eq_equilibria_on_Icc {D c : ℝ} {f : ℝ → ℝ} {K : ℝ≥0}
    (hK : LipschitzWith K (kppPhaseField D c f)) {γ : ℝ → ℝ × ℝ} {p₀ : ℝ × ℝ}
    (hp₀ : kppPhaseField D c f p₀ = 0) {a b t₀ : ℝ}
    (hγ : ∀ s ∈ Icc a b, HasDerivWithinAt γ (kppPhaseField D c f (γ s)) (Icc a b) s)
    (ht₀ : t₀ ∈ Icc a b) (hval : γ t₀ = p₀) : ∀ t ∈ Icc a b, γ t = p₀ := fun t ht ↦
  sub_eq_zero.mp (TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
    (f := fun s ↦ γ s - p₀) (f' := fun s ↦ kppPhaseField D c f (γ s))
    (fun s hs ↦ (hγ s hs).sub_const p₀) (fun s _ ↦ by
      have hd := hK.dist_le_mul (γ s) p₀; rwa [hp₀, dist_zero_right, dist_eq_norm] at hd)
    ht₀ (sub_eq_zero.mpr hval) t ht)

private theorem kpp_exp_snd_antitoneOn {D c : ℝ} (hD : 0 < D) {f : ℝ → ℝ}
    (hf : PDE.IsWeakFisherKPP f) {s : Set ℝ} (hs : Convex ℝ s) {u v : ℝ → ℝ}
    (hv : ∀ t ∈ s, HasDerivWithinAt v (-(c * v t + TauCeti.PDE.kppExt f (u t)) / D) s t) :
    AntitoneOn (fun t ↦ Real.exp (c / D * t) * v t) s := by
  have hd : ∀ t ∈ s, HasDerivWithinAt (fun r ↦ Real.exp (c / D * r) * v r)
      (-Real.exp (c / D * t) * TauCeti.PDE.kppExt f (u t) / D) s t := fun t ht ↦
    ((hasDerivAt_exp_mul (c / D) t).hasDerivWithinAt.fun_mul (hv t ht)).congr_deriv
      (by field_simp [hD.ne']; ring)
  exact antitoneOn_of_hasDerivWithinAt_nonpos hs (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset) fun t _ ↦
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Real.exp_pos _).le) (hf.isCompactMonostable.kppExt_nonneg _)) hD.le

private theorem kpp_exp_diag_monotoneOn {D c lam : ℝ} (hD : 0 < D) {f : ℝ → ℝ}
    (hf : PDE.IsWeakFisherKPP f) (hlc : D * lam ^ 2 - c * lam + derivWithin f (Icc 0 1) 0 ≤ 0)
    {s : Set ℝ} (hs : Convex ℝ s) {u v : ℝ → ℝ} (hu : ∀ t ∈ s, HasDerivWithinAt u (v t) s t)
    (hv : ∀ t ∈ s, HasDerivWithinAt v (-(c * v t + TauCeti.PDE.kppExt f (u t)) / D) s t)
    (hu_nn : ∀ t ∈ s, 0 ≤ u t) :
    MonotoneOn (fun t ↦ Real.exp ((c / D - lam) * t) * (v t + lam * u t)) s := by
  have hd : ∀ t ∈ s, HasDerivWithinAt (fun r ↦ Real.exp ((c / D - lam) * r) * (v r + lam * u r))
      (Real.exp ((c / D - lam) * t) * (-(D * lam ^ 2 - c * lam + derivWithin f (Icc 0 1) 0) * u t +
        (derivWithin f (Icc 0 1) 0 * u t - TauCeti.PDE.kppExt f (u t))) / D) s t := fun t ht ↦
    ((hasDerivAt_exp_mul (c / D - lam) t).hasDerivWithinAt.fun_mul
      ((hv t ht).fun_add ((hu t ht).const_mul lam))).congr_deriv (by field_simp [hD.ne']; ring)
  exact monotoneOn_of_hasDerivWithinAt_nonneg hs (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset) fun t ht ↦
    div_nonneg (mul_nonneg (Real.exp_pos _).le (add_nonneg
      (mul_nonneg (neg_nonneg.mpr hlc) (hu_nn t (interior_subset ht)))
      (sub_nonneg.mpr (TauCeti.PDE.kppDerivZero_def f ▸
        hf.kppExt_le_mul_derivZero (hu_nn t (interior_subset ht)))))) hD.le

/-- Positive invariance of `kppTrappingTriangle lam` for forward `C¹` orbits. -/
theorem kppTrappingTriangle_positivelyInvariant {D c lam t₀ : ℝ} (hD : 0 < D)
    {f : ℝ → ℝ} (hf : PDE.IsWeakFisherKPP f)
    (hlc : D * lam ^ 2 - c * lam + derivWithin f (Icc 0 1) 0 ≤ 0)
    {γ : ℝ → ℝ × ℝ} (hγ : ∀ t ∈ Ici t₀, HasDerivWithinAt γ (kppPhaseField D c f (γ t)) (Ici t₀) t)
    (hinit : γ t₀ ∈ kppTrappingTriangle lam) : ∀ t ≥ t₀, γ t ∈ kppTrappingTriangle lam := by
  obtain ⟨K, hK⟩ := lipschitzWith_kppPhaseField (c := c) hD hf
  have hγ₁ : ∀ t ∈ Ici t₀, HasDerivWithinAt (fun s ↦ (γ s).1) (γ t).2 (Ici t₀) t :=
    fun t ht ↦ (hγ t ht).fst
  have hγ₂ : ∀ t ∈ Ici t₀, HasDerivWithinAt (fun s ↦ (γ s).2)
      (-(c * (γ t).2 + TauCeti.PDE.kppExt f (γ t).1) / D) (Ici t₀) t := fun t ht ↦ (hγ t ht).snd
  rw [mem_kppTrappingTriangle] at hinit
  have hv_le : ∀ t ≥ t₀, (γ t).2 ≤ 0 := fun t ht ↦ nonpos_of_mul_nonpos_right
    ((kpp_exp_snd_antitoneOn hD hf (convex_Ici t₀) hγ₂ self_mem_Ici ht ht).trans
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hinit.2.2.2)) (Real.exp_pos _)
  have hu_le : ∀ t ≥ t₀, (γ t).1 ≤ 1 := fun t ht ↦ (antitoneOn_of_hasDerivWithinAt_nonpos
    (convex_Ici t₀) (fun s hs ↦ (hγ₁ s hs).continuousWithinAt)
    (fun s hs ↦ (hγ₁ s (interior_subset hs)).mono interior_subset)
    (fun s hs ↦ hv_le s (interior_subset hs)) self_mem_Ici ht ht).trans hinit.2.1
  have hdiag : ∀ b ≥ t₀, (∀ t ∈ Icc t₀ b, 0 ≤ (γ t).1) →
      ∀ t ∈ Icc t₀ b, -lam * (γ t).1 ≤ (γ t).2 := fun b hb hu_nn t ht ↦ by
    have hm := kpp_exp_diag_monotoneOn hD hf hlc (convex_Icc t₀ b)
      (fun s hs ↦ (hγ₁ s hs.1).mono Icc_subset_Ici_self)
      (fun s hs ↦ (hγ₂ s hs.1).mono Icc_subset_Ici_self) hu_nn
    linarith [nonneg_of_mul_nonneg_right ((mul_nonneg (Real.exp_pos _).le (by
      linarith [hinit.2.2.1])).trans (hm (left_mem_Icc.mpr hb) ht ht.1)) (Real.exp_pos _)]
  have hz_eq : kppPhaseField D c f (0, 0) = (0, 0) := by simp [kppPhaseField_apply, hf.map_zero]
  have hu_nn : ∀ t ≥ t₀, 0 ≤ (γ t).1 := fun t ht ↦ by
    rcases eq_or_lt_of_le hinit.1 with h0 | hpos
    · have hd0 := hinit.2.2.1; rw [← h0, mul_zero] at hd0
      rw [kpp_eq_equilibria_on_Icc hK hz_eq (fun s hs ↦ (hγ s hs.1).mono Icc_subset_Ici_self)
        (left_mem_Icc.mpr ht) (Prod.ext h0.symm (le_antisymm hinit.2.2.2 hd0)) t
        (right_mem_Icc.mpr ht)]
    · by_contra hnot; push Not at hnot
      obtain ⟨t₁, ht₁, hu1, hnn1⟩ := exists_first_zero_of_Icc (g := fun s ↦ (γ s).1)
        (fun s hs ↦ ((hγ₁ s hs.1).mono Icc_subset_Ici_self).continuousWithinAt) hpos
        ⟨t, right_mem_Icc.mpr ht, hnot.le⟩
      have hd1 := hdiag t₁ ht₁.1.le hnn1 t₁ (right_mem_Icc.mpr ht₁.1.le); rw [hu1, mul_zero] at hd1
      linarith [congrArg Prod.fst (kpp_eq_equilibria_on_Icc hK hz_eq
        (fun s hs ↦ (hγ s hs.1).mono Icc_subset_Ici_self) (right_mem_Icc.mpr ht₁.1.le)
        (Prod.ext hu1 (le_antisymm (hv_le t₁ ht₁.1.le) hd1)) t₀ (left_mem_Icc.mpr ht₁.1.le))]
  exact fun t ht ↦ (mem_kppTrappingTriangle lam _).mpr ⟨hu_nn t ht, hu_le t ht,
    hdiag t ht (fun s hs ↦ hu_nn s hs.1) t (right_mem_Icc.mpr ht), hv_le t ht⟩

/-- Global-ODE specialization of `kppTrappingTriangle_positivelyInvariant`. -/
theorem kppTrappingTriangle_positivelyInvariant_of_hasDerivAt {D c lam t₀ : ℝ} (hD : 0 < D)
    {f : ℝ → ℝ} (hf : PDE.IsWeakFisherKPP f)
    (hlc : D * lam ^ 2 - c * lam + derivWithin f (Icc 0 1) 0 ≤ 0) {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (kppPhaseField D c f (γ t)) t)
    (hinit : γ t₀ ∈ kppTrappingTriangle lam) : ∀ t ≥ t₀, γ t ∈ kppTrappingTriangle lam :=
  kppTrappingTriangle_positivelyInvariant hD hf hlc (fun t _ ↦ (hγ t).hasDerivWithinAt) hinit
section SupercriticalShooting
section OrbitHelpers
variable {D c : ℝ} {f : ℝ → ℝ} {K : ℝ≥0}
private def kppOrbit (hK : LipschitzWith K (kppPhaseField D c f)) (α t : ℝ) : ℝ × ℝ :=
  ODE.globalSolution (kppPhaseField D c f) hK (1 / 2, -α) t

private theorem kppOrbit_hasDerivAt (hK : LipschitzWith K (kppPhaseField D c f)) (α t : ℝ) :
    HasDerivAt (kppOrbit hK α) (kppPhaseField D c f (kppOrbit hK α t)) t :=
  ODE.hasDerivAt_globalSolution _ hK _ t

private theorem kppOrbit_hasDerivAt_fst (hK : LipschitzWith K (kppPhaseField D c f)) (α t : ℝ) :
    HasDerivAt (fun s ↦ (kppOrbit hK α s).1) (kppOrbit hK α t).2 t :=
  (kppOrbit_hasDerivAt hK α t).fst

private theorem kppOrbit_hasDerivAt_snd (hK : LipschitzWith K (kppPhaseField D c f)) (α t : ℝ) :
    HasDerivAt (fun s ↦ (kppOrbit hK α s).2)
      (-(c * (kppOrbit hK α t).2 + TauCeti.PDE.kppExt f (kppOrbit hK α t).1) / D) t :=
  (kppOrbit_hasDerivAt hK α t).snd

private theorem kppOrbit_cont_fst (hK : LipschitzWith K (kppPhaseField D c f)) (α : ℝ) :
    Continuous (fun t ↦ (kppOrbit hK α t).1) := (ODE.continuous_globalSolution_apply _ hK _).fst

private theorem kppOrbit_contDiff_fst (hf : PDE.IsWeakFisherKPP f)
    (hK : LipschitzWith K (kppPhaseField D c f)) (α : ℝ) :
    ContDiff ℝ 2 (fun t ↦ (kppOrbit hK α t).1) := by
  have hc := ODE.continuous_globalSolution_apply (kppPhaseField D c f) hK (1 / 2, -α)
  have hcd1 : ContDiff ℝ 1 (deriv (fun t ↦ (kppOrbit hK α t).1)) := by
    rw [show deriv (fun t ↦ (kppOrbit hK α t).1) = fun t ↦ (kppOrbit hK α t).2 from
      funext fun t ↦ (kppOrbit_hasDerivAt_fst hK α t).deriv, contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (kppOrbit_hasDerivAt_snd hK α t).differentiableAt, ?_⟩
    rw [show deriv (fun t ↦ (kppOrbit hK α t).2) = fun t ↦ -(c * (kppOrbit hK α t).2 +
      TauCeti.PDE.kppExt f (kppOrbit hK α t).1) / D from funext fun t ↦
      (kppOrbit_hasDerivAt_snd hK α t).deriv]
    exact ((continuous_const.mul hc.snd).add
      (hf.isCompactMonostable.continuous_kppExt.comp hc.fst)).neg.div_const D
  exact_mod_cast (contDiff_succ_iff_deriv.mpr ⟨fun t ↦ (kppOrbit_hasDerivAt_fst hK α
    t).differentiableAt, by simp, hcd1⟩ : ContDiff ℝ ((1 : ℕ) + 1) _)

private theorem kppOrbit_exp_mul_snd_antitone (hD : 0 < D) (hf : PDE.IsWeakFisherKPP f)
    (hK : LipschitzWith K (kppPhaseField D c f)) (α : ℝ) :
    Antitone (fun s ↦ Real.exp (c / D * s) * (kppOrbit hK α s).2) := fun _ _ hst ↦
  kpp_exp_snd_antitoneOn hD hf convex_univ
    (fun s _ ↦ (kppOrbit_hasDerivAt_snd hK α s).hasDerivWithinAt) trivial trivial hst

private theorem kppOrbit_first_integral_slope (hK : LipschitzWith K (kppPhaseField D c f))
    (hD : 0 < D) (α : ℝ) {a b m : ℝ} (hab : a < b)
    (hu : ∀ t ∈ Icc a b, (kppOrbit hK α t).1 ∈ Icc 0 1)
    (hm : ∀ t ∈ Ioo a b, m ≤ f (kppOrbit hK α t).1) :
    (D * (kppOrbit hK α b).2 + c * (kppOrbit hK α b).1) -
      (D * (kppOrbit hK α a).2 + c * (kppOrbit hK α a).1) ≤ -m * (b - a) := by
  let w := fun s ↦ D * (kppOrbit hK α s).2 + c * (kppOrbit hK α s).1
  have hwd : ∀ t ∈ Icc a b, HasDerivAt w (-f (kppOrbit hK α t).1) t := fun t ht ↦
    (((kppOrbit_hasDerivAt_snd hK α t).const_mul D).fun_add ((kppOrbit_hasDerivAt_fst hK α
      t).const_mul c)).congr_deriv (by
        rw [TauCeti.PDE.kppExt_of_mem_Icc (hu t ht)]; field_simp [hD.ne']; ring)
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope w (fun t ↦ -f (kppOrbit hK α t).1) hab
    (fun t ht ↦ (hwd t ht).continuousAt.continuousWithinAt)
    fun t ht ↦ hwd t (Ioo_subset_Icc_self ht)
  exact (div_le_iff₀ (sub_pos.mpr hab)).mp (hξeq ▸ neg_le_neg (hm ξ hξ))

private theorem kppOrbit_forward_behavior (hD : 0 < D) (hf : PDE.IsWeakFisherKPP f)
    (hc : 2 * Real.sqrt (D * derivWithin f (Icc 0 1) 0) ≤ c)
    (hK : LipschitzWith K (kppPhaseField D c f)) {α : ℝ} (hα : α ∈ Ioc 0 (c / (4 * D))) :
    (∀ t ≥ 0, (kppOrbit hK α t).1 ∈ Ioo 0 1 ∧ (kppOrbit hK α t).2 < 0) ∧
      Tendsto (fun t ↦ (kppOrbit hK α t).1) atTop (𝓝 0) := by
  set a := c / (2 * D); have hc_pos := kpp_speed_pos hD hf hc
  have hinit : kppOrbit hK α 0 ∈ kppTrappingTriangle a := by
    simp only [kppOrbit, ODE.globalSolution_zero, mem_kppTrappingTriangle]
    refine ⟨by norm_num, by norm_num, ?_, neg_nonpos.mpr hα.1.le⟩
    rw [show -a * (1 / 2 : ℝ) = -(c / (4 * D)) by dsimp [a]; ring]; linarith [hα.2]
  have hinv := kppTrappingTriangle_positivelyInvariant_of_hasDerivAt hD
    hf (trapping_quad_half_speed hD hf hc) (kppOrbit_hasDerivAt hK α) hinit
  let u := fun t ↦ (kppOrbit hK α t).1; let v := fun t ↦ (kppOrbit hK α t).2
  have hv_neg : ∀ t ≥ 0, v t < 0 := fun t ht ↦ neg_of_mul_neg_right
    ((kppOrbit_exp_mul_snd_antitone hD hf hK α ht).trans_lt (by
      simp only [mul_zero, Real.exp_zero, one_mul, kppOrbit, ODE.globalSolution_zero]
      linarith [hα.1])) (Real.exp_pos _).le
  have hu_anti : AntitoneOn u (Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (kppOrbit_cont_fst hK α).continuousOn (fun t _ ↦ (kppOrbit_hasDerivAt_fst hK α
      t).differentiableAt.differentiableWithinAt)
    fun t ht ↦ (kppOrbit_hasDerivAt_fst hK α t).deriv ▸ (hv_neg t (interior_subset ht)).le
  have hu0 : u 0 = 1 / 2 := by simp [u, kppOrbit]
  have hu_mem : ∀ t ≥ 0, u t ∈ Ioo 0 1 := fun t ht ↦
    ⟨lt_of_le_of_ne ((mem_kppTrappingTriangle a _).mp (hinv t ht)).1 fun h0 ↦ by
      have hd := ((mem_kppTrappingTriangle a _).mp (hinv t ht)).2.2.1
      change -a * u t ≤ v t at hd; rw [← h0, mul_zero] at hd; exact (hv_neg t ht).not_ge hd,
     by linarith [hu_anti self_mem_Ici ht ht, hu0]⟩
  refine ⟨fun t ht ↦ ⟨hu_mem t ht, hv_neg t ht⟩, ?_⟩
  let u' := fun t : ℝ ↦ u (max t 0)
  have hu'_bdd : BddBelow (range u') :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact (hu_mem _ (le_max_right _ _)).1.le⟩
  have hu_lim : Tendsto u atTop (𝓝 (⨅ t, u' t)) := (tendsto_atTop_ciInf (fun _ _ hst ↦
    hu_anti (le_max_right _ _) (le_max_right _ _) (max_le_max hst le_rfl)) hu'_bdd).congr'
    (eventually_atTop.mpr ⟨0, fun t ht ↦ congrArg u (max_eq_left ht)⟩)
  suffices hL0 : ⨅ t, u' t = 0 by rwa [hL0] at hu_lim
  by_contra hne
  obtain ⟨m, hm_pos, hm⟩ := exists_pos_lower_bound_of_Icc hf
    (lt_of_le_of_ne (le_ciInf fun t ↦ (hu_mem _ (le_max_right _ _)).1.le) (Ne.symm hne))
    (b := 1 / 2) ((ciInf_le hu'_bdd 0).trans_eq (by simp [u', hu0])) (by norm_num)
  set T := (c / 2 + 1) / m; have hT : 0 < T := div_pos (by linarith) hm_pos
  have hsl := kppOrbit_first_integral_slope hK hD α hT (fun t ht ↦ Ioo_subset_Icc_self
    (hu_mem t ht.1)) fun t ht ↦ hm (u t) ⟨(ciInf_le hu'_bdd t).trans_eq (congrArg u
      (max_eq_left ht.1.le)), (hu_anti self_mem_Ici ht.1.le ht.1.le).trans_eq hu0⟩
  have h1 := (mem_kppTrappingTriangle a _).mp (hinv T hT.le)
  have h2 : D * a = c / 2 := by dsimp [a]; field_simp [hD.ne']
  have hwT : 0 ≤ D * (kppOrbit hK α T).2 + c * (kppOrbit hK α T).1 := by nlinarith [h1.1, h1.2.2.1]
  have hmT : m * (T - 0) = c / 2 + 1 := by dsimp [T]; field_simp [hm_pos.ne']; ring
  simp only [kppOrbit, ODE.globalSolution_zero] at hsl hwT; nlinarith [hD, hα.1]

private def kppShootTop (hK : LipschitzWith K (kppPhaseField D c f)) : Set ℝ :=
  {α : ℝ | ∃ t < 0, 1 < (kppOrbit hK α t).1}

private def kppShootBot (hK : LipschitzWith K (kppPhaseField D c f)) : Set ℝ :=
  {α : ℝ | ∃ t < 0, 0 < (kppOrbit hK α t).2 ∧ ∀ s ∈ Icc t 0, (kppOrbit hK α s).1 < 1}

private theorem kppOrbit_dist_le (hK : LipschitzWith K (kppPhaseField D c f)) (α β t : ℝ) :
    dist (kppOrbit hK β t) (kppOrbit hK α t) ≤ dist β α * Real.exp ((K : ℝ) * |t|) := by
  simpa [kppOrbit, Prod.dist_eq, dist_neg_neg] using
    ODE.dist_globalSolution_le (kppPhaseField D c f) hK (1 / 2, -β) (1 / 2, -α) t

private theorem isOpen_kppShootTop (hK : LipschitzWith K (kppPhaseField D c f)) :
    IsOpen (kppShootTop hK) := by
  rw [Metric.isOpen_iff]; rintro α ⟨t, ht, hu⟩
  obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.mp (isOpen_Ioi.preimage ((ODE.continuous_globalSolution
    _ hK).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id.neg))).fst) α hu
  exact ⟨δ, hδ, fun β hβ ↦ ⟨t, ht, h hβ⟩⟩

private theorem isOpen_kppShootBot (hK : LipschitzWith K (kppPhaseField D c f)) :
    IsOpen (kppShootBot hK) := by
  rw [Metric.isOpen_iff]; rintro α ⟨t, ht, hv, hu_lt⟩
  obtain ⟨s₀, hs₀, hs₀_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.le)
    (kppOrbit_cont_fst hK α).continuousOn
  refine ⟨min (kppOrbit hK α t).2 (1 - (kppOrbit hK α s₀).1) / Real.exp ((K : ℝ) * |t|),
    div_pos (lt_min hv (sub_pos.mpr (hu_lt s₀ hs₀))) (Real.exp_pos _), fun {β} hβ ↦ ?_⟩
  have h2 := (lt_div_iff₀ (Real.exp_pos _)).mp (Metric.mem_ball.mp hβ)
  refine ⟨t, ht, ?_, fun s hs ↦ ?_⟩
  · have hbd := (le_max_right _ _ : dist _ _ ≤ dist (kppOrbit hK β t) (kppOrbit hK α t)).trans_lt
      ((kppOrbit_dist_le hK α β t).trans_lt h2)
    linarith [(abs_lt.mp hbd).1, min_le_left (kppOrbit hK α t).2 (1 - (kppOrbit hK α s₀).1)]
  · have hst : |s| ≤ |t| := by rw [abs_of_nonpos hs.2, abs_of_nonpos ht.le]; linarith [hs.1]
    have hbd := (le_max_left _ _ : dist _ _ ≤ dist (kppOrbit hK β s) (kppOrbit hK α s)).trans_lt
      ((kppOrbit_dist_le hK α β s).trans_lt ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hst K.coe_nonneg)) dist_nonneg).trans_lt h2))
    linarith [(abs_lt.mp hbd).2, (show (kppOrbit hK α s).1 ≤ (kppOrbit hK α s₀).1 from hs₀_max hs),
      min_le_right (kppOrbit hK α t).2 (1 - (kppOrbit hK α s₀).1)]

private theorem disjoint_kppShootTop_kppShootBot (hD : 0 < D) (hf : PDE.IsWeakFisherKPP f)
    (hK : LipschitzWith K (kppPhaseField D c f)) : Disjoint (kppShootTop hK) (kppShootBot hK) := by
  rw [Set.disjoint_left]; rintro α ⟨t₁, ht₁, hu₁⟩ ⟨t₂, ht₂, hv₂, hu_lt₂⟩
  have ht₁_lt : t₁ < t₂ := not_le.mp fun hle ↦ by linarith [hu_lt₂ t₁ ⟨hle, ht₁.le⟩]
  have hu_mono := strictMonoOn_of_deriv_pos (convex_Iic t₂) (kppOrbit_cont_fst hK α).continuousOn
    fun s hs ↦ (kppOrbit_hasDerivAt_fst hK α s).deriv ▸ pos_of_mul_pos_right ((mul_pos
      (Real.exp_pos _) hv₂).trans_le (kppOrbit_exp_mul_snd_antitone hD hf hK α
      (interior_subset hs))) (Real.exp_pos _).le
  linarith [hu_mono ht₁_lt.le self_mem_Iic ht₁_lt, hu_lt₂ t₂ ⟨le_rfl, ht₂.le⟩]

private theorem kppShootTop_inter_nonempty (hD : 0 < D) (hf : PDE.IsWeakFisherKPP f)
    (hc : 2 * Real.sqrt (D * derivWithin f (Icc 0 1) 0) ≤ c)
    (hK : LipschitzWith K (kppPhaseField D c f)) :
    (Ioc 0 (c / (4 * D)) ∩ kppShootTop hK).Nonempty := by
  have hc_pos := kpp_speed_pos hD hf hc
  set a := c / (2 * D); have ha_pos : 0 < a := div_pos hc_pos (by positivity); set α := c / (4 * D)
  refine ⟨α, ⟨div_pos hc_pos (by positivity), le_rfl⟩, ?_⟩
  by_contra hnot; simp only [kppShootTop, mem_ofPred_eq, not_exists, not_and, not_lt] at hnot
  let u := fun t ↦ (kppOrbit hK α t).1; let v := fun t ↦ (kppOrbit hK α t).2
  have hu0 : u 0 = 1 / 2 := by simp [u, kppOrbit]
  have hu_le : ∀ t ≤ 0, u t ≤ 1 := fun t ht ↦
    (eq_or_lt_of_le ht).elim (fun h0 ↦ by linarith [h0 ▸ hu0]) (hnot t)
  have hg₂_0 : Real.exp ((c / D - a) * 0) * (v 0 + a * u 0) = 0 := by
    simp only [mul_zero, Real.exp_zero, one_mul, u, v, kppOrbit, ODE.globalSolution_zero]
    dsimp [a, α]; field_simp [hD.ne']; ring
  have hback : ∀ {t₀ : ℝ}, t₀ < 0 → (∀ t ∈ Icc t₀ 0, 0 ≤ u t) →
      (1 / 2 : ℝ) ≤ Real.exp (a * t₀) * u t₀ := fun {t₀} ht₀ hu_nn ↦ by
    have hm := kpp_exp_diag_monotoneOn hD hf (trapping_quad_half_speed hD hf hc)
      (convex_Icc t₀ 0) (fun s _ ↦ (kppOrbit_hasDerivAt_fst hK α s).hasDerivWithinAt)
      (fun s _ ↦ (kppOrbit_hasDerivAt_snd hK α s).hasDerivWithinAt) hu_nn
    have hd : ∀ t, HasDerivAt (fun r ↦ Real.exp (a * r) * u r)
        (Real.exp (a * t) * (v t + a * u t)) t := fun t ↦
      ((hasDerivAt_exp_mul a t).fun_mul (kppOrbit_hasDerivAt_fst hK α t)).congr_deriv (by ring)
    have ha := antitoneOn_of_deriv_nonpos (convex_Icc t₀ 0)
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [(hd t).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (nonpos_of_mul_nonpos_right
          ((hm (interior_subset ht) (right_mem_Icc.mpr ht₀.le)
            (interior_subset ht).2).trans_eq hg₂_0) (Real.exp_pos _))
    simpa [u, kppOrbit] using ha (left_mem_Icc.mpr ht₀.le) (right_mem_Icc.mpr ht₀.le) ht₀.le
  set T := -(2 / a); have hT : T < 0 := neg_neg_of_pos (div_pos two_pos ha_pos)
  have hu_nn : ∀ t ∈ Icc T 0, 0 ≤ u t := by
    by_contra hneg; push Not at hneg; obtain ⟨t', ht', hut'⟩ := hneg
    obtain ⟨s₀, hs₀, hus₀, hus_nn⟩ := exists_first_zero_of_Icc (g := fun s ↦ u (-s)) (a := 0)
      (b := -T) ((kppOrbit_cont_fst hK α).comp continuous_neg).continuousOn
      (by rw [neg_zero, hu0]; norm_num) ⟨-t', ⟨neg_nonneg.mpr ht'.2, neg_le_neg ht'.1⟩,
        by simpa using hut'.le⟩
    have hbd := hback (neg_neg_of_pos hs₀.1) fun t ht ↦ by
      simpa using hus_nn (-t) ⟨neg_nonneg.mpr ht.2, by linarith [ht.1]⟩
    rw [show u (-s₀) = 0 from hus₀, mul_zero] at hbd; linarith
  have hbdT := hback hT hu_nn
  rw [show a * T = -2 by dsimp [T]; field_simp [ha_pos.ne'], Real.exp_neg] at hbdT
  have hle : (1 / 2 : ℝ) * Real.exp 2 ≤ u T := by
    have h := mul_le_mul_of_nonneg_right hbdT (Real.exp_pos 2).le
    rwa [mul_right_comm, inv_mul_cancel₀ (Real.exp_pos 2).ne', one_mul] at h
  linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0), hu_le T hT.le]

private theorem kppShootBot_inter_nonempty (hD : 0 < D) (hc_pos : 0 < c)
    (hf : PDE.IsWeakFisherKPP f) (hK : LipschitzWith K (kppPhaseField D c f)) :
    (Ioc 0 (c / (4 * D)) ∩ kppShootBot hK).Nonempty := by
  have h0_mem : (0 : ℝ) ∈ kppShootBot hK := by
    let u := fun t ↦ (kppOrbit hK 0 t).1; let v := fun t ↦ (kppOrbit hK 0 t).2
    have hv0 : v 0 = 0 := by simp [v, kppOrbit]
    have hvd0 : HasDerivAt v (-f (1 / 2) / D) 0 := by
      convert kppOrbit_hasDerivAt_snd hK 0 0 using 1
      simp only [kppOrbit, ODE.globalSolution_zero]
      rw [TauCeti.PDE.kppExt_of_mem_Icc (by norm_num)]; ring
    have hev : ∀ᶠ t in 𝓝[<] (0 : ℝ), 0 < v t := by
      have hsl := (hasDerivAt_iff_tendsto_slope.mp hvd0).mono_left
        (nhdsWithin_mono 0 fun x (hx : x ∈ Iio 0) ↦ ne_of_lt hx)
      have hn := div_neg_of_neg_of_pos
        (neg_lt_zero.mpr (hf.pos_of_mem_Ioo (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1))) hD
      filter_upwards [(hsl.eventually (Iio_mem_nhds hn)).and self_mem_nhdsWithin] with t ⟨ht, hlt⟩
      rw [slope_def_field, hv0, sub_zero, sub_zero] at ht
      exact (div_neg_iff.mp ht).elim (fun h ↦ h.1) (fun h ↦ absurd hlt h.2.not_gt)
    obtain ⟨δu, hδu, hbd⟩ := Metric.continuousAt_iff.mp (kppOrbit_cont_fst hK 0).continuousAt
      (1 / 4) (by norm_num)
    obtain ⟨t, ht_v, ht_m⟩ := (hev.and (Ioo_mem_nhdsLT (neg_lt_zero.mpr hδu))).exists
    refine ⟨t, ht_m.2, ht_v, fun s hs ↦ ?_⟩
    have hb := hbd (by rw [Real.dist_eq, sub_zero, abs_of_nonpos hs.2]; linarith [hs.1, ht_m.1])
    change |u s - u 0| < 1 / 4 at hb
    rw [show u 0 = 1 / 2 by simp [u, kppOrbit], abs_lt] at hb; linarith [hb.2]
  obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.mp (isOpen_kppShootBot hK) 0 h0_mem
  set α₀ := min (c / (4 * D)) (δ / 2)
  have hα₀ : 0 < α₀ := lt_min (div_pos hc_pos (by positivity)) (half_pos hδ)
  exact ⟨α₀, ⟨hα₀, min_le_left _ _⟩, h (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hα₀]
    linarith [min_le_right (c / (4 * D)) (δ / 2)])⟩

private theorem kppOrbit_backward_invariance (hD : 0 < D) (hf : PDE.IsWeakFisherKPP f)
    (hK : LipschitzWith K (kppPhaseField D c f)) {α : ℝ} (hα : 0 < α)
    (hA : α ∉ kppShootTop hK) (hB : α ∉ kppShootBot hK) :
    ∀ t ≤ 0, (kppOrbit hK α t).2 < 0 ∧ (kppOrbit hK α t).1 < 1 := by
  let u := fun t ↦ (kppOrbit hK α t).1; let v := fun t ↦ (kppOrbit hK α t).2
  have hu0 : u 0 = 1 / 2 := by simp [u, kppOrbit]
  have hv0 : v 0 = -α := by simp [v, kppOrbit]
  have hu_le : ∀ t ≤ 0, u t ≤ 1 := fun t ht ↦ (eq_or_lt_of_le ht).elim
    (fun h0 ↦ by linarith [h0 ▸ hu0]) (fun hlt ↦ not_lt.mp fun hgt ↦ hA ⟨t, hlt, hgt⟩)
  have hu_lt : ∀ t ≤ 0, u t < 1 := fun t ht ↦ lt_of_le_of_ne (hu_le t ht) fun heq ↦ by
    have ht_lt : t < 0 := lt_of_le_of_ne ht fun h0 ↦ by linarith [h0 ▸ heq, hu0]
    have hv_z : v t = 0 := by
      dsimp [v]; rw [← (kppOrbit_hasDerivAt_fst hK α t).deriv]
      exact IsLocalMax.deriv_eq_zero (eventually_of_mem (Iio_mem_nhds ht_lt) fun s hs ↦
        (hu_le s hs.le).trans_eq heq.symm)
    have heq0 : kppPhaseField D c f (1, 0) = 0 := by simp [kppPhaseField_apply, hf.map_one]
    have h0 := kpp_eq_equilibria_on_Icc hK (p₀ := (1, 0)) heq0
      (fun s _ ↦ (kppOrbit_hasDerivAt hK α s).hasDerivWithinAt) (left_mem_Icc.mpr ht_lt.le)
      (Prod.ext heq hv_z) 0 (right_mem_Icc.mpr ht_lt.le)
    linarith [congrArg Prod.fst h0, hu0]
  have hv_le : ∀ t ≤ 0, v t ≤ 0 := fun t ht ↦ (eq_or_lt_of_le ht).elim
    (fun h0 ↦ by linarith [h0 ▸ hv0, hα])
    (fun hlt ↦ not_lt.mp fun hgt ↦ hB ⟨t, hlt, hgt, fun s hs ↦ hu_lt s hs.2⟩)
  refine fun t ht ↦ ⟨lt_of_le_of_ne (hv_le t ht) fun heq ↦ ?_, hu_lt t ht⟩
  have ht_lt : t < 0 := lt_of_le_of_ne ht fun h0 ↦ by linarith [h0 ▸ heq, hv0, hα]
  have hu_anti := antitoneOn_of_deriv_nonpos (convex_Icc t 0) (kppOrbit_cont_fst hK α).continuousOn
    (fun s _ ↦ (kppOrbit_hasDerivAt_fst hK α s).differentiableAt.differentiableWithinAt)
    fun s hs ↦ (kppOrbit_hasDerivAt_fst hK α s).deriv ▸ hv_le s (interior_subset hs).2
  have hle0 : u 0 ≤ u t := hu_anti (left_mem_Icc.mpr ht_lt.le) (right_mem_Icc.mpr ht_lt.le) ht_lt.le
  have hu_mem : u t ∈ Ioo 0 1 := ⟨by linarith [hle0, hu0], hu_lt t ht_lt.le⟩
  have hvd0 := IsLocalMax.deriv_eq_zero (eventually_of_mem (Iio_mem_nhds ht_lt) fun s hs ↦
    (hv_le s hs.le).trans_eq heq.symm)
  rw [(kppOrbit_hasDerivAt_snd hK α t).deriv] at hvd0
  change -(c * (kppOrbit hK α t).2 + TauCeti.PDE.kppExt f (u t)) / D = 0 at hvd0
  rw [heq, mul_zero, zero_add, TauCeti.PDE.kppExt_of_mem_Icc (Ioo_subset_Icc_self hu_mem)] at hvd0
  linarith [div_neg_of_neg_of_pos (neg_lt_zero.mpr (hf.pos_of_mem_Ioo hu_mem)) hD]
end OrbitHelpers

/-- **Supercritical and critical Fisher--KPP traveling-front existence**: for `D > 0`,
`hf : PDE.IsWeakFisherKPP f`, and `2 * √(D * f'(0)) ≤ c`, there exists a front `U` with
`U 0 = 1 / 2`. -/
theorem exists_isDiffusiveTravelingFront_of_ge {D c : ℝ} (hD : 0 < D) {f : ℝ → ℝ}
    (hf : PDE.IsWeakFisherKPP f) (hc : 2 * Real.sqrt (D * derivWithin f (Icc 0 1) 0) ≤ c) :
    ∃ U : ℝ → ℝ, IsDiffusiveTravelingFront D f c U ∧ U 0 = 1 / 2 := by
  have hc_pos := kpp_speed_pos hD hf hc
  obtain ⟨K, hK⟩ := lipschitzWith_kppPhaseField (c := c) hD hf
  obtain ⟨α, hα, hαA, hαB⟩ : ∃ α ∈ Ioc 0 (c / (4 * D)), α ∉ kppShootTop hK ∧
    α ∉ kppShootBot hK := by
    by_contra hnot; push Not at hnot
    obtain ⟨α, -, hαA, hαB⟩ := isPreconnected_Ioc (a := (0 : ℝ)) (b := c / (4 * D)) _ _
      (isOpen_kppShootTop hK) (isOpen_kppShootBot hK)
      (fun α hα ↦ or_iff_not_imp_left.mpr (hnot α hα))
      (kppShootTop_inter_nonempty hD hf hc hK) (kppShootBot_inter_nonempty hD hc_pos hf hK)
    exact Set.disjoint_left.mp (disjoint_kppShootTop_kppShootBot hD hf hK) hαA hαB
  let u := fun t ↦ (kppOrbit hK α t).1; let v := fun t ↦ (kppOrbit hK α t).2
  have hu0 : u 0 = 1 / 2 := by simp [u, kppOrbit]
  obtain ⟨hfwd, htend_top⟩ := kppOrbit_forward_behavior hD hf hc hK hα
  have hbwd := kppOrbit_backward_invariance hD hf hK hα.1 hαA hαB
  have hu_strictAnti : StrictAnti u := strictAnti_of_deriv_neg fun t ↦ by
    rw [(kppOrbit_hasDerivAt_fst hK α t).deriv]
    exact if ht : 0 ≤ t then (hfwd t ht).2 else (hbwd t (le_of_not_ge ht)).1
  have hu_mem : ∀ t : ℝ, u t ∈ Ioo 0 1 := fun t ↦ (le_total 0 t).elim (fun ht ↦ (hfwd t ht).1)
    fun ht ↦ ⟨by linarith [hu0 ▸ hu_strictAnti.antitone ht], (hbwd t ht).2⟩
  have htend_bot : Tendsto u atBot (𝓝 1) := by
    let u' := fun t : ℝ ↦ u (min (-t) 0)
    have hu'_bdd : BddAbove (range u') := ⟨1, by rintro _ ⟨t, rfl⟩; exact (hu_mem _).2.le⟩
    have ht_bot : Tendsto u atBot (𝓝 (⨆ t, u' t)) := ((tendsto_atTop_ciSup (fun _ _ hst ↦
      hu_strictAnti.antitone (min_le_min (neg_le_neg hst) le_rfl)) hu'_bdd).comp
        tendsto_neg_atBot_atTop).congr' (eventually_atBot.mpr
          ⟨0, fun t ht ↦ congrArg u (by rw [neg_neg, min_eq_left ht])⟩)
    suffices h1 : ⨆ t, u' t = 1 by rwa [h1] at ht_bot
    by_contra hne
    obtain ⟨m, hm_pos, hm⟩ := exists_pos_lower_bound_of_Icc hf (a := 1 / 2) (by norm_num)
      ((le_ciSup hu'_bdd 0).trans_eq' (by simp [u', hu0]))
      (lt_of_le_of_ne (ciSup_le fun t ↦ (hu_mem _).2.le) hne)
    set T := -((c + D * α + 1) / m)
    have hT : T < 0 := neg_neg_of_pos (div_pos (by nlinarith [hα.1]) hm_pos)
    have hsl := kppOrbit_first_integral_slope hK hD α hT (fun t _ ↦ Ioo_subset_Icc_self
      (hu_mem t)) fun t ht ↦ hm (u t) ⟨hu0.symm.trans_le (hu_strictAnti.antitone ht.2.le),
      (le_ciSup hu'_bdd (-t)).trans_eq' (congrArg u (by rw [neg_neg, min_eq_left ht.2.le]))⟩
    have hmT : m * (0 - T) = c + D * α + 1 := by dsimp [T]; field_simp [hm_pos.ne']; ring
    have hwT : D * (kppOrbit hK α T).2 + c * (kppOrbit hK α T).1 ≤ c := by
      nlinarith [(hbwd T hT.le).1, (hu_mem T).2]
    simp only [kppOrbit, ODE.globalSolution_zero] at hsl hwT; linarith
  have hode : ∀ t, D * deriv (deriv u) t + c * deriv u t + f (u t) = 0 := fun t ↦ by
    rw [show deriv u = v from funext fun s ↦ (kppOrbit_hasDerivAt_fst hK α s).deriv,
      (kppOrbit_hasDerivAt_snd hK α t).deriv]
    change D * (-(c * v t + TauCeti.PDE.kppExt f (u t)) / D) + c * v t + f (u t) = 0
    rw [TauCeti.PDE.kppExt_of_mem_Icc (Ioo_subset_Icc_self (hu_mem t))]; field_simp [hD.ne']; ring
  exact ⟨u, (isDiffusiveTravelingFront_iff D f c u).mpr
    ⟨hD, kppOrbit_contDiff_fst hf hK α, hu_mem, hu_strictAnti, htend_bot, htend_top, hode⟩, hu0⟩
end SupercriticalShooting

/-! ### 4. Subcritical Riccati Nonexistence and Minimal Speed -/

/-- Riccati `arctan` blowup: if `0 < D` and `c ^ 2 < 4 * D * m`, no `C²` function `U > 0`
on `[a, b]` of length `b - a ≥ π / √(m / D - (c / (2 D)) ^ 2)` satisfies
`D U'' + c U' + m U ≤ 0`. -/
theorem not_exists_pos_underdamped_riccati_arctan {D c m a b : ℝ} {U : ℝ → ℝ} (hD : 0 < D)
    (hm : c ^ 2 < 4 * D * m) (hlen : Real.pi / Real.sqrt (m / D - (c / (2 * D)) ^ 2) ≤ b - a)
    (hcd : ContDiff ℝ 2 U) (hpos : ∀ t ∈ Icc a b, 0 < U t)
    (hineq : ∀ t ∈ Icc a b, D * deriv (deriv U) t + c * deriv U t + m * U t ≤ 0) : False := by
  have hδ_sq : 0 < m / D - (c / (2 * D)) ^ 2 :=
    (show m / D - (c / (2 * D)) ^ 2 = (4 * D * m - c ^ 2) / (4 * D ^ 2) by
      field_simp [hD.ne']; ring) ▸ div_pos (sub_pos.mpr hm) (by positivity)
  set δ := Real.sqrt (m / D - (c / (2 * D)) ^ 2); have hδ := Real.sqrt_pos.mpr hδ_sq
  have hab : a < b := by linarith [div_pos Real.pi_pos hδ]
  let r : ℝ → ℝ := fun t ↦ -(deriv U t / U t)
  have hr_d : ∀ t ∈ Icc a b, HasDerivAt r
      (-((deriv (deriv U) t * U t - deriv U t * deriv U t) / (U t) ^ 2)) t := fun t ht ↦
    (((contDiff_deriv_of_two hcd).differentiable one_ne_zero t).hasDerivAt.div
      ((hcd.differentiable (by norm_num)) t).hasDerivAt (hpos t ht).ne').neg
  let θ : ℝ → ℝ := fun t ↦ Real.arctan ((r t - c / (2 * D)) / δ)
  have hθ_d : ∀ t ∈ Icc a b, HasDerivAt θ
      ((deriv r t / δ) / (1 + ((r t - c / (2 * D)) / δ) ^ 2)) t := fun t ht ↦
    ((((hr_d t ht).sub_const (c / (2 * D))).div_const δ).arctan).congr_deriv
      (by rw [(hr_d t ht).deriv]; ring)
  have hθ_ge : ∀ t ∈ Ioo a b, δ ≤ deriv θ t := fun t ht ↦ by
    have htcc := Ioo_subset_Icc_self ht; rw [(hθ_d t htcc).deriv]
    have hr_ineq : (r t - c / (2 * D)) ^ 2 + δ ^ 2 ≤ deriv r t := by
      have hcalc : deriv r t - ((r t - c / (2 * D)) ^ 2 + δ ^ 2) =
          -(D * deriv (deriv U) t + c * deriv U t + m * U t) / (D * U t) := by
        rw [(hr_d t htcc).deriv, Real.sq_sqrt hδ_sq.le]; dsimp [r]
        field_simp [hD.ne', (hpos t htcc).ne']; ring
      linarith [div_nonneg (neg_nonneg.mpr (hineq t htcc)) (mul_pos hD (hpos t htcc)).le]
    rw [le_div_iff₀ (by positivity), show δ * (1 + ((r t - c / (2 * D)) / δ) ^ 2) =
        ((r t - c / (2 * D)) ^ 2 + δ ^ 2) / δ by
      rw [div_pow, one_add_div (pow_ne_zero 2 hδ.ne'), add_comm, sq δ, ← mul_div_assoc,
        mul_div_mul_left _ _ hδ.ne']]
    exact div_le_div_of_nonneg_right hr_ineq hδ.le
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope θ (deriv θ) hab
    (fun t ht ↦ (hθ_d t ht).continuousAt.continuousWithinAt) fun t ht ↦
      (hθ_d t (Ioo_subset_Icc_self ht)).congr_deriv (hθ_d t (Ioo_subset_Icc_self ht)).deriv.symm
  have h1 := (le_div_iff₀ (sub_pos.mpr hab)).mp (hξeq ▸ hθ_ge ξ hξ)
  have hpi : Real.pi ≤ δ * (b - a) := by rw [mul_comm]; exact (div_le_iff₀ hδ).mp hlen
  linarith [Real.arctan_lt_pi_div_two ((r b - c / (2 * D)) / δ),
    Real.neg_pi_div_two_lt_arctan ((r a - c / (2 * D)) / δ)]

/-- Nonexistence of any `C²` front `0 < U < 1`, `U(-∞) = 1`, `U(+∞) = 0` below `2 * √(D f'(0))`. -/
theorem not_exists_heteroclinic_of_lt_minimalSpeed {D c : ℝ} (hD : 0 < D)
    {f : ℝ → ℝ} (hf : PDE.IsWeakFisherKPP f)
    (hc : c < 2 * Real.sqrt (D * derivWithin f (Icc 0 1) 0)) :
    ¬ ∃ U : ℝ → ℝ, ContDiff ℝ 2 U ∧ (∀ s, U s ∈ Ioo 0 1) ∧
      Tendsto U atBot (𝓝 1) ∧ Tendsto U atTop (𝓝 0) ∧
      ∀ s, D * deriv (deriv U) s + c * deriv U s + f (U s) = 0 := by
  rintro ⟨U, hU_cd, hU_mem, hbot, htop, hode⟩
  have hc_pos := heteroclinic_speed_pos hf hU_cd hU_mem hbot htop hode
  set d₀ := derivWithin f (Icc 0 1) 0; have hd0 : 0 < d₀ := kpp_derivWithin_pos hf
  set m := (c ^ 2 / (4 * D) + d₀) / 2
  have hsq : c ^ 2 / (4 * D) < d₀ := (div_lt_iff₀ (by positivity)).mpr <| by
    have := mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hD hd0))
    nlinarith [Real.sq_sqrt (mul_pos hD hd0).le]
  have hm_gt : c ^ 2 < 4 * D * m := by
    rw [mul_comm (4 * D) m]; exact (div_lt_iff₀ (by positivity)).mp (by dsimp [m]; linarith)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := (Metric.tendsto_nhdsWithin_nhds.mp
    (TauCeti.PDE.kppDerivZero_def f ▸ hf.isCompactMonostable.tendsto_div_nhdsGT_zero))
    (d₀ - m) (by dsimp [m]; linarith)
  obtain ⟨S, hS⟩ := eventually_atTop.mp (htop.eventually (Iio_mem_nhds hδ₀_pos))
  refine not_exists_pos_underdamped_riccati_arctan hD hm_gt
    (a := S) (b := S + Real.pi / Real.sqrt (m / D - (c / (2 * D)) ^ 2)) (by linarith)
    hU_cd (fun t _ ↦ (hU_mem t).1) fun t ht ↦ ?_
  have hdiff := abs_lt.mp (Real.dist_eq _ _ ▸ hδ₀ (hU_mem t).1
    (by rw [Real.dist_eq, sub_zero, abs_of_pos (hU_mem t).1]; exact hS t ht.1))
  have hmU : m * U t < f (U t) :=
    (lt_div_iff₀ (hU_mem t).1).mp (by dsimp [d₀] at hdiff; linarith [hdiff.1])
  linarith [hmU, hode t]

/-- **Minimal-speed existence threshold**: for `D > 0` and `PDE.IsWeakFisherKPP f`, a monotone
diffusive traveling front of speed `c` exists iff `2 * √(D * derivWithin f (Icc 0 1) 0) ≤ c`. -/
theorem fisherKPP_monotoneFront_exists_iff_speed_ge {D : ℝ} (hD : 0 < D) {f : ℝ → ℝ}
    (hf : PDE.IsWeakFisherKPP f) (c : ℝ) : (∃ U : ℝ → ℝ, IsDiffusiveTravelingFront D f c U) ↔
      2 * Real.sqrt (D * derivWithin f (Icc 0 1) 0) ≤ c :=
  ⟨fun ⟨U, hU⟩ ↦ not_lt.mp fun hlt ↦ not_exists_heteroclinic_of_lt_minimalSpeed hD hf hlt
      ⟨U, hU.contDiff, hU.mem_Ioo, hU.tendsto_atBot, hU.tendsto_atTop, hU.ode⟩,
   fun hc ↦ let ⟨U, hU, _⟩ := exists_isDiffusiveTravelingFront_of_ge hD hf hc; ⟨U, hU⟩⟩

/-- **Exact minimal wave speed formula**: `diffusiveMinimalWaveSpeed D f = 2 * √(D * f'(0))`. -/
theorem fisherKPP_minimalWaveSpeed_eq_two_sqrt {D : ℝ} (hD : 0 < D) {f : ℝ → ℝ}
    (hf : PDE.IsWeakFisherKPP f) :
    diffusiveMinimalWaveSpeed D f = 2 * Real.sqrt (D * derivWithin f (Icc 0 1) 0) := by
  rw [diffusiveMinimalWaveSpeed_def,
    show {c : ℝ | ∃ U : ℝ → ℝ, IsDiffusiveTravelingFront D f c U} =
      Ici (2 * Real.sqrt (D * derivWithin f (Icc 0 1) 0)) from
      Set.ext (fisherKPP_monotoneFront_exists_iff_speed_ge hD hf), csInf_Ici]

theorem fisherKPP_minimalWaveSpeed_one {f : ℝ → ℝ} (hf : PDE.IsWeakFisherKPP f) :
    diffusiveMinimalWaveSpeed 1 f = 2 * Real.sqrt (derivWithin f (Icc 0 1) 0) := by
  simpa [one_mul] using fisherKPP_minimalWaveSpeed_eq_two_sqrt zero_lt_one hf

theorem fisherKPP_minimalWaveSpeed_eq_sqrt_mul_kppMinimalSpeed {D : ℝ} (hD : 0 < D) {f : ℝ → ℝ}
    (hf : PDE.IsWeakFisherKPP f) :
    diffusiveMinimalWaveSpeed D f = Real.sqrt D * TauCeti.PDE.kppMinimalSpeed f := by
  rw [fisherKPP_minimalWaveSpeed_eq_two_sqrt hD hf, TauCeti.PDE.kppMinimalSpeed_def,
    TauCeti.PDE.kppDerivZero_def, Real.sqrt_mul hD.le]; ring

/-! ### 5. Bistable Fronts, Bridges, Energy Identity, Speed-Sign Law, and Picone Stability -/

/-- Bistable traveling front `D * U'' + c * U' + f (U) = 0` (`D > 0`, `U ∈ C²`, `0 < U < 1`,
`U' < 0`, `U(-∞) = 1`, `U(+∞) = 0`, `U'(±∞) = 0`). -/
def IsDiffusiveBistableFront (D : ℝ) (f : ℝ → ℝ) (c : ℝ) (U : ℝ → ℝ) : Prop :=
  0 < D ∧ ContDiff ℝ 2 U ∧ (∀ s, U s ∈ Ioo 0 1) ∧ (∀ s, deriv U s < 0) ∧
    Tendsto U atBot (𝓝 1) ∧ Tendsto U atTop (𝓝 0) ∧
    Tendsto (deriv U) atBot (𝓝 0) ∧ Tendsto (deriv U) atTop (𝓝 0) ∧
    ∀ s, D * deriv (deriv U) s + c * deriv U s + f (U s) = 0

theorem isDiffusiveBistableFront_def (D : ℝ) (f : ℝ → ℝ) (c : ℝ) (U : ℝ → ℝ) :
    IsDiffusiveBistableFront D f c U = (0 < D ∧ ContDiff ℝ 2 U ∧ (∀ s, U s ∈ Ioo 0 1) ∧
      (∀ s, deriv U s < 0) ∧ Tendsto U atBot (𝓝 1) ∧ Tendsto U atTop (𝓝 0) ∧
      Tendsto (deriv U) atBot (𝓝 0) ∧ Tendsto (deriv U) atTop (𝓝 0) ∧
      ∀ s, D * deriv (deriv U) s + c * deriv U s + f (U s) = 0) := by rfl

@[simp, grind =] theorem isDiffusiveBistableFront_iff (D : ℝ) (f : ℝ → ℝ) (c : ℝ) (U : ℝ → ℝ) :
    IsDiffusiveBistableFront D f c U ↔ 0 < D ∧ ContDiff ℝ 2 U ∧ (∀ s, U s ∈ Ioo 0 1) ∧
      (∀ s, deriv U s < 0) ∧ Tendsto U atBot (𝓝 1) ∧ Tendsto U atTop (𝓝 0) ∧
      Tendsto (deriv U) atBot (𝓝 0) ∧ Tendsto (deriv U) atTop (𝓝 0) ∧
      ∀ s, D * deriv (deriv U) s + c * deriv U s + f (U s) = 0 := by rfl

section BistableFrontAPI
variable {D c : ℝ} {f U : ℝ → ℝ}
theorem IsDiffusiveBistableFront.diff_pos (hU : IsDiffusiveBistableFront D f c U) : 0 < D := hU.1

theorem IsDiffusiveBistableFront.contDiff (hU : IsDiffusiveBistableFront D f c U) :
    ContDiff ℝ 2 U := hU.2.1

theorem IsDiffusiveBistableFront.continuous (hU : IsDiffusiveBistableFront D f c U) :
    Continuous U := hU.2.1.continuous

theorem IsDiffusiveBistableFront.differentiable (hU : IsDiffusiveBistableFront D f c U) :
    Differentiable ℝ U := hU.2.1.differentiable (by norm_num)

theorem IsDiffusiveBistableFront.contDiff_deriv (hU : IsDiffusiveBistableFront D f c U) :
    ContDiff ℝ 1 (deriv U) := contDiff_deriv_of_two hU.2.1

theorem IsDiffusiveBistableFront.differentiable_deriv (hU : IsDiffusiveBistableFront D f c U) :
    Differentiable ℝ (deriv U) := hU.contDiff_deriv.differentiable one_ne_zero

theorem IsDiffusiveBistableFront.mem_Ioo (hU : IsDiffusiveBistableFront D f c U) (s : ℝ) :
    U s ∈ Ioo 0 1 := hU.2.2.1 s

theorem IsDiffusiveBistableFront.deriv_neg (hU : IsDiffusiveBistableFront D f c U) (s : ℝ) :
    deriv U s < 0 := hU.2.2.2.1 s

theorem IsDiffusiveBistableFront.strictAnti (hU : IsDiffusiveBistableFront D f c U) :
    StrictAnti U := strictAnti_of_deriv_neg hU.deriv_neg

theorem IsDiffusiveBistableFront.tendsto_atBot (hU : IsDiffusiveBistableFront D f c U) :
    Tendsto U atBot (𝓝 1) := hU.2.2.2.2.1

theorem IsDiffusiveBistableFront.tendsto_atTop (hU : IsDiffusiveBistableFront D f c U) :
    Tendsto U atTop (𝓝 0) := hU.2.2.2.2.2.1

theorem IsDiffusiveBistableFront.tendsto_deriv_atBot (hU : IsDiffusiveBistableFront D f c U) :
    Tendsto (deriv U) atBot (𝓝 0) := hU.2.2.2.2.2.2.1

theorem IsDiffusiveBistableFront.tendsto_deriv_atTop (hU : IsDiffusiveBistableFront D f c U) :
    Tendsto (deriv U) atTop (𝓝 0) := hU.2.2.2.2.2.2.2.1

theorem IsDiffusiveBistableFront.ode (hU : IsDiffusiveBistableFront D f c U) (s : ℝ) :
    D * deriv (deriv U) s + c * deriv U s + f (U s) = 0 := hU.2.2.2.2.2.2.2.2 s

/-- Spatial translation preserves `IsDiffusiveBistableFront`. -/
theorem IsDiffusiveBistableFront.translate (hU : IsDiffusiveBistableFront D f c U) (τ : ℝ) :
    IsDiffusiveBistableFront D f c (fun s ↦ U (s + τ)) := by
  have hd1 := deriv_shift hU.differentiable τ
  refine ⟨hU.diff_pos, hU.contDiff.comp (contDiff_id.add contDiff_const),
    fun s ↦ hU.mem_Ioo (s + τ), fun s ↦ by rw [congrFun hd1 s]; exact hU.deriv_neg (s + τ),
    hU.tendsto_atBot.comp (tendsto_id.atBot_add tendsto_const_nhds),
    hU.tendsto_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds),
    by rw [hd1]; exact hU.tendsto_deriv_atBot.comp (tendsto_id.atBot_add tendsto_const_nhds),
    by rw [hd1]; exact hU.tendsto_deriv_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds),
    fun s ↦ by rw [deriv2_shift hU.differentiable hU.differentiable_deriv τ s, congrFun hd1 s]
               exact hU.ode (s + τ)⟩

theorem IsDiffusiveBistableFront.congr_reaction (hU : IsDiffusiveBistableFront D f c U)
    {g : ℝ → ℝ} (hfg : ∀ u ∈ Ioo 0 1, f u = g u) : IsDiffusiveBistableFront D g c U :=
  ⟨hU.diff_pos, hU.contDiff, hU.mem_Ioo, hU.deriv_neg, hU.tendsto_atBot, hU.tendsto_atTop,
    hU.tendsto_deriv_atBot, hU.tendsto_deriv_atTop,
    fun s ↦ by rw [← hfg (U s) (hU.mem_Ioo s)]; exact hU.ode s⟩

/-- Unit-diffusivity spatial reflection embeds into `ODE.IsBistableTravelingWave`. -/
theorem IsDiffusiveBistableFront.isBistableTravelingWave_comp_neg
    (hU : IsDiffusiveBistableFront 1 f c U) :
    ODE.IsBistableTravelingWave f (-c) (fun s ↦ U (-s)) := by
  have hd1 : deriv (fun s ↦ U (-s)) = fun s ↦ -deriv U (-s) :=
    funext fun s ↦ deriv_comp_neg U s
  refine ⟨⟨fun s ↦ ⟨?_, ?_⟩, fun s ↦ hU.mem_Ioo (-s),
      hU.tendsto_atTop.comp tendsto_neg_atBot_atTop,
      hU.tendsto_atBot.comp tendsto_neg_atTop_atBot⟩,
    fun s ↦ by rw [congrFun hd1 s, neg_pos]; exact hU.deriv_neg (-s),
    by rw [hd1]; simpa only [neg_zero, Function.comp_def] using
      (hU.tendsto_deriv_atTop.comp tendsto_neg_atBot_atTop).neg,
    by rw [hd1]; simpa only [neg_zero, Function.comp_def] using
      (hU.tendsto_deriv_atBot.comp tendsto_neg_atTop_atBot).neg⟩
  · exact ((hU.differentiable (-s)).hasDerivAt.comp s (hasDerivAt_neg s)).congr_deriv
      (by rw [congrFun hd1 s]; ring)
  · have hode := hU.ode (-s)
    have hdrv : HasDerivAt (fun x ↦ -deriv U (-x)) (-(deriv (deriv U) (-s) * -1)) s :=
      ((hU.differentiable_deriv (-s)).hasDerivAt.comp s (hasDerivAt_neg s)).neg
    rw [hd1]; exact hdrv.congr_deriv (by linear_combination hode)

/-- Unit-diffusivity equivalence with `ODE.IsBistableTravelingWave` under continuous `f`. -/
theorem isDiffusiveBistableFront_one_iff_isBistableTravelingWave_comp_neg
    (hf : ContinuousOn f (Ioo 0 1)) :
    IsDiffusiveBistableFront 1 f c U ↔ ODE.IsBistableTravelingWave f (-c) (fun s ↦ U (-s)) := by
  refine ⟨IsDiffusiveBistableFront.isBistableTravelingWave_comp_neg, fun hW ↦ ?_⟩
  have hU_eq : U = fun s ↦ (fun t ↦ U (-t)) (-s) := funext fun s ↦ by simp
  have hV_cd : ContDiff ℝ 2 (fun t ↦ U (-t)) := by
    have hcd1 : ContDiff ℝ 1 (deriv (fun t ↦ U (-t))) := by
      rw [contDiff_one_iff_deriv]; refine ⟨hW.sol.differentiable_deriv, ?_⟩
      rw [show deriv (deriv (fun t ↦ U (-t))) = fun s ↦
          c * deriv (fun t ↦ U (-t)) s - f (U (-s)) from funext fun s ↦ by
        have := hW.sol.deriv_deriv_eq s; ring_nf at this ⊢; exact this]
      exact (continuous_const.mul hW.sol.continuous_deriv).sub
        (hf.comp_continuous hW.sol.continuous hW.mem_Ioo)
    exact_mod_cast (contDiff_succ_iff_deriv.mpr
      ⟨hW.sol.differentiable, by simp, hcd1⟩ : ContDiff ℝ ((1 : ℕ) + 1) _)
  have hU_cd : ContDiff ℝ 2 U := hU_eq ▸ hV_cd.comp contDiff_neg
  have hd1 : deriv (fun t ↦ U (-t)) = fun t ↦ -deriv U (-t) := funext fun t ↦ deriv_comp_neg U t
  have htop_V := hW.tendsto_deriv_atTop; have hbot_V := hW.tendsto_deriv_atBot
  rw [hd1] at htop_V hbot_V
  refine ⟨zero_lt_one, hU_cd, fun s ↦ by simpa using hW.mem_Ioo (-s),
    fun s ↦ neg_pos.mp (by simpa [congrFun hd1 (-s)] using hW.deriv_pos (-s)),
    by simpa [Function.comp_def] using hW.tendsto_atTop.comp tendsto_neg_atBot_atTop,
    by simpa [Function.comp_def] using hW.tendsto_atBot.comp tendsto_neg_atTop_atBot,
    by simpa [Function.comp_def] using (htop_V.comp tendsto_neg_atBot_atTop).neg,
    by simpa [Function.comp_def] using (hbot_V.comp tendsto_neg_atTop_atBot).neg, fun s ↦ ?_⟩
  have heq := hW.sol.eq_second_order (-s)
  have hdd : deriv (deriv (fun t ↦ U (-t))) (-s) = deriv (deriv U) s := by
    rw [hd1, show (fun t ↦ -deriv U (-t)) = -(fun t ↦ deriv U (-t)) from rfl]
    simp [deriv.neg, deriv_comp_neg]
  rw [hdd, congrFun hd1 (-s), neg_neg] at heq; linarith

private theorem IsDiffusiveBistableFront.scale {a : ℝ} (hU : IsDiffusiveBistableFront D f c U)
    (ha : 0 < a) : IsDiffusiveBistableFront (D / a ^ 2) f (c / a) (fun s ↦ U (a * s)) := by
  have hd1 := deriv_scale hU.differentiable a
  refine ⟨div_pos hU.diff_pos (sq_pos_of_pos ha),
    hU.contDiff.comp (contDiff_const.mul contDiff_id), fun s ↦ hU.mem_Ioo (a * s),
    fun s ↦ by rw [congrFun hd1 s]; exact mul_neg_of_pos_of_neg ha (hU.deriv_neg _),
    hU.tendsto_atBot.comp (tendsto_id.const_mul_atBot ha),
    hU.tendsto_atTop.comp (tendsto_id.const_mul_atTop ha),
    by rw [hd1]; simpa using (hU.tendsto_deriv_atBot.comp
      (tendsto_id.const_mul_atBot ha)).const_mul a,
    by rw [hd1]; simpa using (hU.tendsto_deriv_atTop.comp
      (tendsto_id.const_mul_atTop ha)).const_mul a, fun s ↦ by
      rw [deriv2_scale hU.differentiable hU.differentiable_deriv a s, congrFun hd1 s]
      have hode := hU.ode (a * s); field_simp [ha.ne'] at hode ⊢; linarith⟩

/-- General-diffusivity equivalence with `ODE.IsBistableTravelingWave` under scaling. -/
theorem isDiffusiveBistableFront_iff_isBistableTravelingWave_rescaled (hD : 0 < D)
    (hf : ContinuousOn f (Ioo 0 1)) :
    IsDiffusiveBistableFront D f c U ↔
      ODE.IsBistableTravelingWave f (-c / Real.sqrt D) (fun s ↦ U (-Real.sqrt D * s)) := by
  set a := Real.sqrt D; have ha : 0 < a := Real.sqrt_pos.mpr hD
  have ha2 : a ^ 2 = D := Real.sq_sqrt hD.le
  have hfn : (fun s ↦ U (-a * s)) = fun t ↦ (fun r ↦ U (a * r)) (-t) :=
    funext fun s ↦ by congr 1; ring
  have heq : (fun s ↦ U (a * (a⁻¹ * s))) = U := funext fun s ↦ by simp [mul_inv_cancel_left₀ ha.ne']
  rw [show -c / a = -(c / a) by ring, hfn,
    ← isDiffusiveBistableFront_one_iff_isBistableTravelingWave_comp_neg hf
      (c := c / a) (U := fun r ↦ U (a * r))]
  exact ⟨fun hU ↦ by simpa [ha2, div_self hD.ne'] using hU.scale ha, fun hW ↦ by
    simpa [heq, inv_pow, div_inv_eq_mul, ha2, div_mul_cancel₀ _ ha.ne'] using
      hW.scale (inv_pos.mpr ha)⟩

/-- Exact finite-interval energy balance on `[-R, R]`. -/
theorem bistableFront_interval_energy_identity (hU : IsDiffusiveBistableFront D f c U)
    (hf : ContinuousOn f (Icc 0 1)) (R : ℝ) :
    (D / 2) * ((deriv U R) ^ 2 - (deriv U (-R)) ^ 2) +
      c * (∫ s in -R..R, (deriv U s) ^ 2) + (∫ u in U (-R)..U R, f u) = 0 := by
  have hc1 := hU.contDiff_deriv.continuous
  have hi1 : IntervalIntegrable (fun s ↦ D * deriv U s * deriv (deriv U) s) volume (-R) R :=
    (((continuous_const.mul hc1).mul (hU.contDiff_deriv.continuous_deriv le_rfl)).intervalIntegrable
      (μ := volume) (-R) R)
  have hi2 : IntervalIntegrable (fun s ↦ c * (deriv U s) ^ 2) volume (-R) R :=
    (continuous_const.mul (hc1.pow 2)).intervalIntegrable (μ := volume) (-R) R
  have hi3 : IntervalIntegrable (fun s ↦ f (U s) * deriv U s) volume (-R) R :=
    ((hf.comp hU.continuous.continuousOn fun s _ ↦ Ioo_subset_Icc_self (hU.mem_Ioo s)).mul
      hc1.continuousOn).intervalIntegrable
  have hftc : (∫ s in -R..R, D * deriv U s * deriv (deriv U) s) =
      (D / 2) * ((deriv U R) ^ 2 - (deriv U (-R)) ^ 2) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦
      (((hU.differentiable_deriv s).hasDerivAt.pow 2).const_mul (D / 2)).congr_deriv (by ring))
      hi1).trans (by simp only [Pi.pow_apply]; ring)
  have hsub : (∫ s in -R..R, f (U s) * deriv U s) = ∫ u in U (-R)..U R, f u :=
    intervalIntegral.integral_comp_mul_deriv' (fun s _ ↦ (hU.differentiable s).hasDerivAt)
      hc1.continuousOn (hf.mono fun u ⟨s, _, hs⟩ ↦ hs ▸ Ioo_subset_Icc_self (hU.mem_Ioo s))
  rw [← hftc, ← hsub, (intervalIntegral.integral_const_mul c _).symm,
    ← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_add (hi1.add hi2) hi3,
    intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s _ ↦ by
      linear_combination deriv U s * hU.ode s, intervalIntegral.integral_zero]

/-- Convergence of `c * ∫_{-R}^R (U')^2` to `∫₀¹ f` as `R → ∞`. -/
theorem bistableFront_tendsto_interval_energy (hU : IsDiffusiveBistableFront D f c U)
    (hf : ContinuousOn f (Icc 0 1)) :
    Tendsto (fun R : ℝ ↦ c * (∫ s in -R..R, (deriv U s) ^ 2)) atTop
      (𝓝 (∫ u in (0 : ℝ)..1, f u)) := by
  let g : ℝ → ℝ := fun u ↦ f (projIcc 0 1 zero_le_one u)
  have hg : Continuous g := hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    fun u ↦ (projIcc 0 1 zero_le_one u).2
  let P : ℝ → ℝ := fun b ↦ ∫ u in (0 : ℝ)..b, g u
  have hP := intervalIntegral.continuous_primitive (μ := volume)
    (fun a b ↦ hg.intervalIntegrable a b) 0
  have heq (R : ℝ) : c * (∫ s in -R..R, (deriv U s) ^ 2) =
      -(D / 2) * ((deriv U R) ^ 2 - (deriv U (-R)) ^ 2) - (P (U R) - P (U (-R))) := by
    have hfg : (∫ u in U (-R)..U R, f u) = P (U R) - P (U (-R)) := by
      rw [intervalIntegral.integral_congr (g := g) fun u hu ↦ by
        dsimp [g]; rw [projIcc_of_mem _ (uIcc_subset_Icc (Ioo_subset_Icc_self (hU.mem_Ioo _))
          (Ioo_subset_Icc_self (hU.mem_Ioo _)) hu)]]
      exact (intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable 0 (U R))
        (hg.intervalIntegrable 0 (U (-R)))).symm
    linarith [bistableFront_interval_energy_identity hU hf R]
  have hlim := (tendsto_const_nhds (x := -(D / 2)).mul ((hU.tendsto_deriv_atTop.pow 2).sub
    ((hU.tendsto_deriv_atBot.comp tendsto_neg_atTop_atBot).pow 2))).sub
    ((hP.continuousAt.tendsto.comp hU.tendsto_atTop).sub
      (hP.continuousAt.tendsto.comp (hU.tendsto_atBot.comp tendsto_neg_atTop_atBot)))
  have hP1 : -(D / 2) * ((0 : ℝ) ^ 2 - 0 ^ 2) - (P 0 - P 1) = ∫ u in (0 : ℝ)..1, f u := by
    rw [show P 0 = 0 from intervalIntegral.integral_same, show P 1 = ∫ u in (0 : ℝ)..1, f u from
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le zero_le_one] at hu; dsimp [g]; rw [projIcc_of_mem _ hu]]; ring
  rw [hP1] at hlim; exact hlim.congr fun R ↦ (heq R).symm

/-- **Exact speed-sign equivalence for diffusive bistable fronts**: for any bistable front `U`
of speed `c` and continuous reaction `f` on `[0, 1]`, `Real.sign c = Real.sign (∫₀¹ f)`. -/
theorem bistableFront_speedSign_eq_integralSign (hU : IsDiffusiveBistableFront D f c U)
    (hf : ContinuousOn f (Icc 0 1)) : Real.sign c = Real.sign (∫ u in (0 : ℝ)..1, f u) := by
  have htend := bistableFront_tendsto_interval_energy hU hf
  have hI₁ : 0 < ∫ s in (-1 : ℝ)..1, (deriv U s) ^ 2 := intervalIntegral.integral_pos (by norm_num)
    (hU.contDiff_deriv.continuous.pow 2).continuousOn (fun _ _ ↦ sq_nonneg _)
    ⟨0, by norm_num, sq_pos_of_neg (hU.deriv_neg 0)⟩
  have hmono : ∀ R ≥ 1, (∫ s in (-1 : ℝ)..1, (deriv U s) ^ 2) ≤ ∫ s in -R..R, (deriv U s) ^ 2 :=
    fun R hR ↦ intervalIntegral.integral_mono_interval (by linarith) (by norm_num) hR
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((hU.contDiff_deriv.continuous.pow 2).intervalIntegrable _ _)
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [Real.sign_of_neg hc, Real.sign_of_neg ((le_of_tendsto htend (eventually_atTop.mpr
      ⟨1, fun R hR ↦ mul_le_mul_of_nonpos_left (hmono R hR) hc.le⟩)).trans_lt
      (mul_neg_of_neg_of_pos hc hI₁))]
  · simp only [zero_mul] at htend; rw [tendsto_nhds_unique htend tendsto_const_nhds, Real.sign_zero]
  · rw [Real.sign_of_pos hc, Real.sign_of_pos ((mul_pos hc hI₁).trans_le (ge_of_tendsto htend
      (eventually_atTop.mpr ⟨1, fun R hR ↦ mul_le_mul_of_nonneg_left (hmono R hR) hc.le⟩)))]

private theorem real_sign_eq_iff {a b : ℝ} (h : Real.sign a = Real.sign b) :
    (0 < a ↔ 0 < b) ∧ (a < 0 ↔ b < 0) ∧ (a = 0 ↔ b = 0) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb <;>
    simp only [Real.sign_of_neg, Real.sign_of_pos, Real.sign_zero, *] at h <;> first
    | (exfalso; norm_num at h; done) | exact ⟨⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩,
        ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩, ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩⟩

theorem bistableFront_speed_pos_iff (hU : IsDiffusiveBistableFront D f c U)
    (hf : ContinuousOn f (Icc 0 1)) : 0 < c ↔ 0 < ∫ u in (0 : ℝ)..1, f u :=
  (real_sign_eq_iff (bistableFront_speedSign_eq_integralSign hU hf)).1

theorem bistableFront_speed_lt_zero_iff (hU : IsDiffusiveBistableFront D f c U)
    (hf : ContinuousOn f (Icc 0 1)) : c < 0 ↔ ∫ u in (0 : ℝ)..1, f u < 0 :=
  (real_sign_eq_iff (bistableFront_speedSign_eq_integralSign hU hf)).2.1

theorem bistableFront_speed_eq_zero_iff (hU : IsDiffusiveBistableFront D f c U)
    (hf : ContinuousOn f (Icc 0 1)) : c = 0 ↔ ∫ u in (0 : ℝ)..1, f u = 0 :=
  (real_sign_eq_iff (bistableFront_speedSign_eq_integralSign hU hf)).2.2

/-- Any nonzero-speed bistable front automatically has `(U')^2 ∈ L¹(ℝ)`. -/
theorem IsDiffusiveBistableFront.integrable_sq_deriv_of_ne_zero
    (hU : IsDiffusiveBistableFront D f c U) (hf : ContinuousOn f (Icc 0 1)) (hc : c ≠ 0) :
    Integrable (fun s ↦ (deriv U s) ^ 2) := by
  have ht : Tendsto (fun R : ℝ ↦ ∫ s in -R..R, ‖(deriv U s) ^ 2‖) atTop
      (𝓝 (c⁻¹ * ∫ u in (0 : ℝ)..1, f u)) :=
    ((bistableFront_tendsto_interval_energy hU hf).const_mul c⁻¹).congr fun R ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ (Real.norm_of_nonneg (sq_nonneg _)).symm
  exact integrable_of_intervalIntegral_norm_bounded (c⁻¹ * (∫ u in (0 : ℝ)..1, f u) + 1)
    (fun _ ↦ ((hU.contDiff_deriv.continuous.pow 2).continuousOn.integrableOn_Icc).mono_set
      Ioc_subset_Icc_self) tendsto_neg_atTop_atBot tendsto_id
    ((ht.eventually (Iio_mem_nhds (by linarith))).mono fun _ h ↦ h.le)

/-- Full-line energy identity `c * ∫ (U')^2 = ∫₀¹ f`. -/
theorem bistableFront_energy_identity (hU : IsDiffusiveBistableFront D f c U)
    (hf : ContinuousOn f (Icc 0 1)) (hint : Integrable (fun s ↦ (deriv U s) ^ 2)) :
    c * ∫ s : ℝ, (deriv U s) ^ 2 = ∫ u in (0 : ℝ)..1, f u :=
  (tendsto_nhds_unique (bistableFront_tendsto_interval_energy hU hf)
    ((intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id).const_mul c)).symm

/-- Unique level crossing `∃! s, U s = θ` for every `θ ∈ (0, 1)`. -/
theorem IsDiffusiveBistableFront.existsUnique_eq_of_mem_Ioo (hU : IsDiffusiveBistableFront D f c U)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) : ∃! s : ℝ, U s = θ := by
  obtain ⟨a, ha⟩ := (hU.tendsto_atBot.eventually (Ioi_mem_nhds hθ.2)).exists
  obtain ⟨b, hb⟩ := (hU.tendsto_atTop.eventually (Iio_mem_nhds hθ.1)).exists
  obtain ⟨s, -, hs⟩ := intermediate_value_Ioo ((hU.strictAnti.le_iff_ge).mp (hb.trans ha).le)
    hU.continuous.continuousOn.neg ⟨neg_lt_neg ha, neg_lt_neg hb⟩
  exact ⟨s, neg_inj.mp hs, fun s' hs' ↦ hU.strictAnti.injective (hs'.trans (neg_inj.mp hs).symm)⟩

theorem IsDiffusiveBistableFront.apply_invFun_eq (hU : IsDiffusiveBistableFront D f c U)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) : U (Function.invFun U θ) = θ :=
  Function.invFun_eq (hU.existsUnique_eq_of_mem_Ioo hθ).exists

theorem IsDiffusiveBistableFront.continuousAt_invFun (hU : IsDiffusiveBistableFront D f c U)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) : ContinuousAt (Function.invFun U) θ := by
  rw [Metric.continuousAt_iff]; intro ε hε
  set s₀ := Function.invFun U θ; have hs₀ := hU.apply_invFun_eq hθ
  refine ⟨min (θ - U (s₀ + ε)) (U (s₀ - ε) - θ), lt_min (sub_pos.mpr (hs₀ ▸ hU.strictAnti
    (by linarith))) (sub_pos.mpr (hs₀ ▸ hU.strictAnti (by linarith))), fun {y} hy ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hy ⊢
  have hgt : U (s₀ + ε) < y := by linarith [hy.1, min_le_left (θ - U (s₀ + ε)) (U (s₀ - ε) - θ)]
  have hlt : y < U (s₀ - ε) := by linarith [hy.2, min_le_right (θ - U (s₀ + ε)) (U (s₀ - ε) - θ)]
  have hy_eq := hU.apply_invFun_eq ⟨(hU.mem_Ioo (s₀ + ε)).1.trans hgt, hlt.trans (hU.mem_Ioo _).2⟩
  exact ⟨by linarith [hU.strictAnti.lt_iff_gt.mp (hy_eq.symm ▸ hlt)],
    by linarith [hU.strictAnti.lt_iff_gt.mp (hy_eq.symm ▸ hgt)]⟩

theorem IsDiffusiveBistableFront.hasDerivAt_invFun (hU : IsDiffusiveBistableFront D f c U)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    HasDerivAt (Function.invFun U) (deriv U (Function.invFun U θ))⁻¹ θ :=
  HasDerivAt.of_local_left_inverse (hU.continuousAt_invFun hθ)
    (hU.differentiable (Function.invFun U θ)).hasDerivAt (hU.deriv_neg _).ne
    (eventually_of_mem (isOpen_Ioo.mem_nhds hθ) fun _ hy ↦ hU.apply_invFun_eq hy)

/-- Quantitative crossing-shift bound on `[a, b] ⊆ (0, 1)`. -/
theorem IsDiffusiveBistableFront.uniform_shift_bound (hU : IsDiffusiveBistableFront D f c U)
    {a b : ℝ} (hab : a ≤ b) (ha : 0 < a) (hb : b < 1) :
    ∃ L > 0, (∀ θ₁ ∈ Icc a b, ∀ θ₂ ∈ Icc a b,
        |Function.invFun U θ₁ - Function.invFun U θ₂| ≤ L * |θ₁ - θ₂|) ∧
      ∀ {V : ℝ → ℝ} {θ₀ s₀ : ℝ}, θ₀ ∈ Icc a b → U s₀ ∈ Icc a b → V s₀ = θ₀ →
        |s₀ - Function.invFun U θ₀| ≤ L * |V s₀ - U s₀| := by
  set t₁ := Function.invFun U b; set t₂ := Function.invFun U a
  have hinv : ∀ θ ∈ Icc a b, U (Function.invFun U θ) = θ := fun θ hθ ↦
    hU.apply_invFun_eq ⟨ha.trans_le hθ.1, hθ.2.trans_lt hb⟩
  have ht₁₂ : t₁ ≤ t₂ := (hU.strictAnti.le_iff_ge).mp
    (by rw [hinv b (right_mem_Icc.mpr hab), hinv a (left_mem_Icc.mpr hab)]; exact hab)
  obtain ⟨s_m, _, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht₁₂)
    hU.contDiff_deriv.continuous.neg.continuousOn
  set m := -deriv U s_m; have hm_pos : 0 < m := neg_pos.mpr (hU.deriv_neg s_m)
  have hbd_lt (x y : ℝ) (hx : t₁ ≤ x) (hxy : x < y) (hy : y ≤ t₂) :
      y - x ≤ m⁻¹ * (U x - U y) := by
    obtain ⟨ξ, hξ, hξeq⟩ := exists_deriv_eq_slope U hxy hU.continuous.continuousOn
      hU.differentiable.differentiableOn
    exact (le_inv_mul_iff₀ hm_pos).mpr ((le_div_iff₀ (sub_pos.mpr hxy)).mp
      ((show (U x - U y) / (y - x) = -deriv U ξ by rw [hξeq]; ring) ▸
        hmin ⟨hx.trans hξ.1.le, hξ.2.le.trans hy⟩))
  have hbd : ∀ x ∈ Icc t₁ t₂, ∀ y ∈ Icc t₁ t₂, |x - y| ≤ m⁻¹ * |U x - U y| := fun x hx y hy ↦ by
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · rw [abs_sub_comm x y, abs_of_pos (sub_pos.mpr hlt),
        abs_of_pos (sub_pos.mpr (hU.strictAnti hlt))]; exact hbd_lt x y hx.1 hlt hy.2
    · simp
    · rw [abs_of_pos (sub_pos.mpr hgt), abs_sub_comm (U x) (U y),
        abs_of_pos (sub_pos.mpr (hU.strictAnti hgt))]; exact hbd_lt y x hy.1 hgt hx.2
  have hmem_t : ∀ θ ∈ Icc a b, Function.invFun U θ ∈ Icc t₁ t₂ := fun θ hθ ↦
    ⟨(hU.strictAnti.le_iff_ge).mp (by rw [hinv b (right_mem_Icc.mpr hab), hinv θ hθ]; exact hθ.2),
     (hU.strictAnti.le_iff_ge).mp (by rw [hinv θ hθ, hinv a (left_mem_Icc.mpr hab)]; exact hθ.1)⟩
  refine ⟨m⁻¹, inv_pos.mpr hm_pos, fun θ₁ hθ₁ θ₂ hθ₂ ↦ ?_, fun {V θ₀ s₀} hθ₀ hUs₀ hV ↦ ?_⟩
  · simpa [hinv θ₁ hθ₁, hinv θ₂ hθ₂] using hbd _ (hmem_t θ₁ hθ₁) _ (hmem_t θ₂ hθ₂)
  · have hs₀_m : s₀ ∈ Icc t₁ t₂ :=
      ⟨(hU.strictAnti.le_iff_ge).mp (by rw [hinv b (right_mem_Icc.mpr hab)]; exact hUs₀.2),
       (hU.strictAnti.le_iff_ge).mp (by rw [hinv a (left_mem_Icc.mpr hab)]; exact hUs₀.1)⟩
    rw [abs_sub_comm (V s₀), hV]; simpa [hinv θ₀ hθ₀] using hbd s₀ hs₀_m _ (hmem_t θ₀ hθ₀)

theorem IsDiffusiveBistableFront.contDiff_three (hU : IsDiffusiveBistableFront D f c U)
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) : ContDiff ℝ 3 U ∧
      ∀ s, D * deriv (deriv (deriv U)) s + c * deriv (deriv U) s + deriv f (U s) * deriv U s =
        0 := by
  have hd2_cd : ContDiff ℝ 1 (deriv (deriv U)) := by
    rw [show deriv (deriv U) = fun s ↦ -(c * deriv U s + f (U s)) / D from funext fun s ↦ by
      have := hU.ode s; field_simp [hU.diff_pos.ne']; linarith]
    exact ((contDiff_const.mul hU.contDiff_deriv).add (contDiff_iff_contDiffAt.mpr fun s ↦
      (hf.contDiffAt (Icc_mem_nhds (hU.mem_Ioo s).1 (hU.mem_Ioo s).2)).comp s
        ((hU.contDiff.of_le (by norm_num)).contDiffAt))).neg.div_const D
  refine ⟨by exact_mod_cast (contDiff_succ_iff_deriv.mpr ⟨hU.differentiable, by simp,
    by exact_mod_cast (contDiff_succ_iff_deriv.mpr ⟨hU.differentiable_deriv, by simp, hd2_cd⟩ :
      ContDiff ℝ ((1 : ℕ) + 1) (deriv U))⟩ : ContDiff ℝ ((2 : ℕ) + 1) U), fun s ↦ ?_⟩
  have hlin : deriv (fun t ↦ D * deriv (deriv U) t + c * deriv U t + (f ∘ U) t) s = 0 := by
    rw [show (fun t ↦ D * deriv (deriv U) t + c * deriv U t + (f ∘ U) t) = fun _ ↦ (0 : ℝ) from
      funext hU.ode, deriv_const']
  rwa [((((hd2_cd.differentiable one_ne_zero s).hasDerivAt.const_mul D).fun_add
    ((hU.differentiable_deriv s).hasDerivAt.const_mul c)).fun_add
    (((hf.contDiffAt (Icc_mem_nhds (hU.mem_Ioo s).1 (hU.mem_Ioo s).2)).differentiableAt
      one_ne_zero).hasDerivAt.comp s (hU.differentiable s).hasDerivAt)).deriv] at hlin

private theorem continuous_deriv_comp_front (hU : IsDiffusiveBistableFront D f c U)
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) : Continuous (fun s ↦ deriv f (U s)) := by
  rw [show (fun s ↦ deriv f (U s)) = fun s ↦ derivWithin f (Icc 0 1) (U s) from funext fun s ↦
    ((hf.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds (hU.mem_Ioo s).1
      (hU.mem_Ioo s).2)).derivWithin ((uniqueDiffOn_Icc zero_lt_one) _
      (Ioo_subset_Icc_self (hU.mem_Ioo s))) |>.symm]
  exact (hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).comp_continuous
    hU.continuous fun s ↦ Ioo_subset_Icc_self (hU.mem_Ioo s)

private theorem abs_ge_of_notMem_Ioc {R s : ℝ} (hR : 0 < R) (hs : s ∉ Ioc (-R) R) : R ≤ |s| := by
  rcases not_and_or.mp (mt mem_Ioc.mpr hs) with h | h
  · rw [abs_of_nonpos ((not_lt.mp h).trans (neg_nonpos.mpr hR.le))]; linarith [not_lt.mp h]
  · rw [abs_of_pos (hR.trans (not_le.mp h))]; exact (not_le.mp h).le

private theorem div_eventually_zero_of_notMem_tsupport {v ϕ : ℝ → ℝ} {R : ℝ}
    (hR : ∀ x, R ≤ ‖x‖ → x ∉ tsupport v) {s : ℝ} (hs : R ≤ |s|) :
    (fun t ↦ v t / ϕ t) =ᶠ[nhds s] 0 :=
  (notMem_tsupport_iff_eventuallyEq.mp (hR s (by simpa [Real.norm_eq_abs] using hs))).mono
    fun t ht ↦ by simp [ht]

private theorem continuous_picone_rhs {v : ℝ → ℝ} (hU : IsDiffusiveBistableFront D f c U)
    (hv : ContDiff ℝ 1 v) : Continuous (fun s ↦
    Real.exp (c / D * s) * D * (deriv U s) ^ 2 * (deriv (fun t ↦ v t / deriv U t) s) ^ 2) :=
  (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const).mul
    (hU.contDiff_deriv.continuous.pow 2)).mul
    (((hv.div hU.contDiff_deriv fun s ↦ (hU.deriv_neg s).ne).continuous_deriv le_rfl).pow 2)

/-- Weighted Sturm--Liouville **Picone identity** for `C¹` compactly supported `v`. -/
theorem bistableFront_picone_identity {v : ℝ → ℝ} (hU : IsDiffusiveBistableFront D f c U)
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hv_cd : ContDiff ℝ 1 v) (hv_supp : HasCompactSupport v) :
    ∫ s : ℝ, Real.exp (c / D * s) * (D * (deriv v s) ^ 2 - deriv f (U s) * (v s) ^ 2) =
      ∫ s : ℝ, Real.exp (c / D * s) * D * (deriv U s) ^ 2 *
        (deriv (fun t ↦ v t / deriv U t) s) ^ 2 := by
  obtain ⟨hU3, hlin⟩ := hU.contDiff_three hf
  obtain ⟨R, hR_pos, hR⟩ := hv_supp.exists_pos_le_norm_notMem_tsupport
  let ϕ := deriv U; let w : ℝ → ℝ := fun s ↦ v s / ϕ s
  have hev_v : ∀ s, R ≤ |s| → v =ᶠ[nhds s] 0 := fun s hs ↦
    notMem_tsupport_iff_eventuallyEq.mp (hR s (by simpa [Real.norm_eq_abs] using hs))
  have hϕ_ne : ∀ s, ϕ s ≠ 0 := fun s ↦ (hU.deriv_neg s).ne
  have hϕ'_diff : Differentiable ℝ (deriv ϕ) := (contDiff_deriv_of_two (contDiff_succ_iff_deriv.mp
    (by exact_mod_cast hU3 : ContDiff ℝ ((2 : ℕ) + 1) U)).2.2).differentiable one_ne_zero
  have hw_diff : Differentiable ℝ w :=
    (hv_cd.differentiable one_ne_zero).div hU.differentiable_deriv hϕ_ne
  have hv_eq : ∀ s, v s = ϕ s * w s := fun s ↦ by dsimp [w]; field_simp [hϕ_ne s]
  have hderiv_v : ∀ s, deriv v s = deriv ϕ s * w s + ϕ s * deriv w s := fun s ↦
    (funext fun t ↦ (hv_eq t).symm : (fun t ↦ ϕ t * w t) = v) ▸
      ((hU.differentiable_deriv s).hasDerivAt.fun_mul (hw_diff s).hasDerivAt).deriv
  let g : ℝ → ℝ := fun s ↦ D * Real.exp (c / D * s) * deriv ϕ s * (ϕ s * (w s * w s))
  have hg_deriv : ∀ s, HasDerivAt g (Real.exp (c / D * s) * (D * (deriv v s) ^ 2 -
      deriv f (U s) * (v s) ^ 2) - Real.exp (c / D * s) * D * (ϕ s) ^ 2 * (deriv w s) ^ 2) s :=
    fun s ↦ by
      have h1 : HasDerivAt (fun t ↦ D * Real.exp (c / D * t) * deriv ϕ t)
          (-Real.exp (c / D * s) * deriv f (U s) * ϕ s) s := by
        refine (((hasDerivAt_exp_mul (c / D) s).const_mul D).fun_mul
          (hϕ'_diff s).hasDerivAt).congr_deriv ?_
        have hs : D * deriv (deriv ϕ) s + c * deriv ϕ s + deriv f (U s) * ϕ s = 0 := hlin s
        rw [show D * (Real.exp (c / D * s) * (c / D)) = Real.exp (c / D * s) * c by
          field_simp [hU.diff_pos.ne']]; linear_combination Real.exp (c / D * s) * hs
      refine (h1.fun_mul ((hU.differentiable_deriv s).hasDerivAt.fun_mul
        ((hw_diff s).hasDerivAt.fun_mul (hw_diff s).hasDerivAt))).congr_deriv ?_
      rw [hderiv_v s, hv_eq s]; dsimp [ϕ]; ring
  have hcont1 : Continuous (fun s ↦ Real.exp (c / D * s) * (D * (deriv v s) ^ 2 -
      deriv f (U s) * (v s) ^ 2)) := (Real.continuous_exp.comp (continuous_const.mul
    continuous_id)).mul ((continuous_const.mul ((hv_cd.continuous_deriv le_rfl).pow 2)).sub
      ((continuous_deriv_comp_front hU hf).mul (hv_cd.continuous.pow 2)))
  have hcont2 := continuous_picone_rhs hU hv_cd
  have hftc : ∫ s in (-R)..R, (Real.exp (c / D * s) * (D * (deriv v s) ^ 2 -
      deriv f (U s) * (v s) ^ 2) - Real.exp (c / D * s) * D * (ϕ s) ^ 2 * (deriv w s) ^ 2) = 0 := by
    have hg0 : ∀ s, R ≤ |s| → g s = 0 := fun s hs ↦ by simp [g, w, (hev_v s hs).eq_of_nhds]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg_deriv s)
      ((hcont1.sub hcont2).intervalIntegrable _ _), hg0 R (by simp [abs_of_pos hR_pos]),
      hg0 (-R) (by simp [abs_of_pos hR_pos]), sub_self]
  have hint_eq : ∀ {F : ℝ → ℝ}, (∀ s, R ≤ |s| → F s = 0) → ∫ s in (-R)..R, F s = ∫ s : ℝ, F s :=
    fun hF ↦ (intervalIntegral.integral_of_le (by linarith)).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦
        hF s (abs_ge_of_notMem_Ioc hR_pos hs))
  rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _),
    hint_eq fun s hs ↦ by simp [(hev_v s hs).eq_of_nhds, (hev_v s hs).deriv_eq],
    hint_eq fun s hs ↦ by simp [(div_eventually_zero_of_notMem_tsupport hR hs).deriv_eq]] at hftc
  exact sub_eq_zero.mp hftc

theorem bistableFront_picone_nonneg {v : ℝ → ℝ} (hU : IsDiffusiveBistableFront D f c U)
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hv_cd : ContDiff ℝ 1 v) (hv_supp : HasCompactSupport v) :
    0 ≤ ∫ s : ℝ, Real.exp (c / D * s) * (D * (deriv v s) ^ 2 - deriv f (U s) * (v s) ^ 2) := by
  rw [bistableFront_picone_identity hU hf hv_cd hv_supp]
  exact integral_nonneg fun _ ↦ by have := hU.diff_pos; positivity

theorem bistableFront_picone_eq_zero_iff {v : ℝ → ℝ} (hU : IsDiffusiveBistableFront D f c U)
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hv_cd : ContDiff ℝ 1 v) (hv_supp : HasCompactSupport v) :
    (∫ s : ℝ, Real.exp (c / D * s) * (D * (deriv v s) ^ 2 - deriv f (U s) * (v s) ^ 2) = 0) ↔
      v = 0 := by
  refine ⟨fun hzero ↦ ?_, by rintro rfl; simp [deriv_zero]⟩
  rw [bistableFront_picone_identity hU hf hv_cd hv_supp] at hzero
  let w := fun s ↦ v s / deriv U s
  let g := fun s ↦ Real.exp (c / D * s) * D * (deriv U s) ^ 2 * (deriv w s) ^ 2
  have hϕ_ne : ∀ s, deriv U s ≠ 0 := fun s ↦ (hU.deriv_neg s).ne
  have hw_cd : ContDiff ℝ 1 w := hv_cd.div hU.contDiff_deriv hϕ_ne
  obtain ⟨R, hR_pos, hR⟩ := hv_supp.exists_pos_le_norm_notMem_tsupport
  have hg_supp : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -R) (b := R)) fun s hs ↦ by
      by_contra hnot; apply hs; dsimp [g]
      rw [(div_eventually_zero_of_notMem_tsupport hR
        (abs_ge_of_notMem_Ioc hR_pos fun h ↦ hnot (Ioc_subset_Icc_self h))).deriv_eq,
        deriv_zero, Pi.zero_apply]; ring
  have hg_nn : 0 ≤ g := fun _ ↦ by have := hU.diff_pos; positivity
  have hg_eq : g = 0 := (Continuous.ae_eq_iff_eq volume (continuous_picone_rhs hU hv_cd)
    continuous_zero).mp ((integral_eq_zero_iff_of_nonneg hg_nn
      ((continuous_picone_rhs hU hv_cd).integrable_of_hasCompactSupport hg_supp)).mp hzero)
  have hwd : ∀ s, deriv w s = 0 := fun s ↦ (mul_eq_zero.mp (congrFun hg_eq s)).elim
    (fun h ↦ absurd h (mul_ne_zero (mul_ne_zero (Real.exp_pos _).ne' hU.diff_pos.ne')
      (pow_ne_zero 2 (hϕ_ne s)))) sq_eq_zero_iff.mp
  ext s; exact (div_eq_zero_iff.mp ((is_const_of_deriv_eq_zero (hw_cd.differentiable one_ne_zero)
    hwd s R).trans (div_eventually_zero_of_notMem_tsupport hR
      (by simp [abs_of_pos hR_pos])).eq_of_nhds)).elim id fun h ↦ absurd h (hϕ_ne s)
end BistableFrontAPI

/-! ### 6. Witnesses: Logistic Fisher--KPP and Nagumo / Allee Cubic Fronts -/

/-- Scaled logistic reaction `r * u * (1 - u)` satisfies `PDE.IsWeakFisherKPP` for `r > 0`. -/
theorem isWeakFisherKPP_scaled_logistic {r : ℝ} (hr : 0 < r) :
    PDE.IsWeakFisherKPP (fun u ↦ r * u * (1 - u)) := isWeakFisherKPP_of_antitoneOn_div
  (((contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)).contDiffOn)
  (by ring) (by ring) (fun _ hu ↦ mul_pos (mul_pos hr hu.1) (sub_pos.mpr hu.2))
  fun u₁ hu₁ u₂ hu₂ hle ↦ by
    dsimp; rw [show r * u₁ * (1 - u₁) / u₁ = r * (1 - u₁) by field_simp [hu₁.1.ne'],
      show r * u₂ * (1 - u₂) / u₂ = r * (1 - u₂) by field_simp [hu₂.1.ne']]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hle 1) hr.le

theorem derivWithin_logistic_zero {r : ℝ} : derivWithin (fun u ↦ r * u * (1 - u)) (Icc 0 1) 0 = r :=
  ((((hasDerivAt_id (0 : ℝ)).const_mul r).fun_mul ((hasDerivAt_const (0 : ℝ) 1).fun_sub
    (hasDerivAt_id 0))).congr_deriv (by simp)).hasDerivWithinAt.derivWithin
    ((uniqueDiffOn_Icc zero_lt_one) 0 (left_mem_Icc.mpr zero_le_one))

theorem logistic_minimalWaveSpeed {D r : ℝ} (hD : 0 < D) (hr : 0 < r) :
    diffusiveMinimalWaveSpeed D (fun u ↦ r * u * (1 - u)) = 2 * Real.sqrt (D * r) := by
  rw [fisherKPP_minimalWaveSpeed_eq_two_sqrt hD (isWeakFisherKPP_scaled_logistic hr),
    derivWithin_logistic_zero]

theorem exists_logistic_front_supercritical {D r : ℝ} (hD : 0 < D) (hr : 0 < r) : ∃ U : ℝ → ℝ,
    IsDiffusiveTravelingFront D (fun u ↦ r * u * (1 - u)) (3 * Real.sqrt (D * r)) U := by
  rw [fisherKPP_monotoneFront_exists_iff_speed_ge hD (isWeakFisherKPP_scaled_logistic hr),
    derivWithin_logistic_zero]; nlinarith [Real.sqrt_pos.mpr (mul_pos hD hr)]

theorem not_exists_logistic_front_subcritical {D r : ℝ} (hD : 0 < D) (hr : 0 < r) : ¬ ∃ U : ℝ → ℝ,
    IsDiffusiveTravelingFront D (fun u ↦ r * u * (1 - u)) (Real.sqrt (D * r)) U := by
  rw [fisherKPP_monotoneFront_exists_iff_speed_ge hD (isWeakFisherKPP_scaled_logistic hr),
    derivWithin_logistic_zero]; linarith [Real.sqrt_pos.mpr (mul_pos hD hr)]

theorem not_isWeakFisherKPP_neg_logistic : ¬ PDE.IsWeakFisherKPP (fun u : ℝ ↦ -u * (1 - u)) :=
  fun hf ↦ by have h := hf.pos_of_mem_Ioo (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1); norm_num at h

/-- Explicit Nagumo logistic-tanh traveling-wave profile `(1 + exp (s / √(2 D)))⁻¹`. -/
def nagumoWave (D s : ℝ) : ℝ := (1 + Real.exp (s / Real.sqrt (2 * D)))⁻¹

theorem nagumoWave_def (D s : ℝ) :
    nagumoWave D s = (1 + Real.exp (s / Real.sqrt (2 * D)))⁻¹ := by rfl

@[simp, grind =] theorem nagumoWave_apply (D s : ℝ) :
    nagumoWave D s = (1 + Real.exp (s / Real.sqrt (2 * D)))⁻¹ := by rfl

theorem nagumoWave_one_eq_huxleyWave_neg (s : ℝ) : nagumoWave 1 s = ODE.huxleyWave (-s) := by
  rw [nagumoWave_apply, ODE.huxleyWave_apply]; simp

/-- **Explicit Nagumo bistable front**: `nagumoWave D` solves
`D * U'' + √(2 D) * (1 / 2 - η) * U' + ODE.alleeCubic η U = 0`. -/
theorem isDiffusiveBistableFront_nagumoWave {D : ℝ} (hD : 0 < D) (η : ℝ) :
    IsDiffusiveBistableFront D (ODE.alleeCubic η) (Real.sqrt (2 * D) * (1 / 2 - η))
      (nagumoWave D) := by
  rw [isDiffusiveBistableFront_iff_isBistableTravelingWave_rescaled hD
    (ODE.contDiff_alleeCubic η (n := 1)).continuous.continuousOn]
  have hsq : Real.sqrt (2 * D) = Real.sqrt 2 * Real.sqrt D := Real.sqrt_mul zero_le_two D
  have hne : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hc : -(Real.sqrt (2 * D) * (1 / 2 - η)) / Real.sqrt D = Real.sqrt 2 * (η - 1 / 2) := by
    rw [hsq]; field_simp [hne]; ring
  have hfn : (fun s ↦ nagumoWave D (-Real.sqrt D * s)) = ODE.huxleyWave := funext fun s ↦ by
    rw [nagumoWave_apply, ODE.huxleyWave_apply, hsq]
    congr 2; field_simp [hne, (Real.sqrt_pos.mpr two_pos).ne']
  rw [hc, hfn]; exact ODE.isBistableTravelingWave_huxleyWave η

theorem integrable_sq_deriv_nagumoWave {D : ℝ} (hD : 0 < D) :
    Integrable (fun s ↦ (deriv (nagumoWave D) s) ^ 2) :=
  (isDiffusiveBistableFront_nagumoWave hD (1 / 4)).integrable_sq_deriv_of_ne_zero
    ((ODE.contDiff_alleeCubic _ (n := 1)).continuous.continuousOn)
    (mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' (by norm_num))

theorem integral_sq_deriv_nagumoWave {D : ℝ} (hD : 0 < D) :
    ∫ s : ℝ, (deriv (nagumoWave D) s) ^ 2 = 1 / (6 * Real.sqrt (2 * D)) := by
  have he := bistableFront_energy_identity (isDiffusiveBistableFront_nagumoWave hD (1 / 4))
    ((ODE.contDiff_alleeCubic _ (n := 1)).continuous.continuousOn)
    (integrable_sq_deriv_nagumoWave hD)
  rw [ODE.integral_alleeCubic] at he
  rw [eq_div_iff (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (by positivity)).ne')]; linarith

theorem nagumo_speed_pos_witness :
    0 < Real.sqrt 2 * (1 / 2 - (1 / 4 : ℝ)) ∧ 0 < ∫ u in (0 : ℝ)..1, ODE.alleeCubic (1 / 4) u :=
  ⟨mul_pos (Real.sqrt_pos.mpr two_pos) (by norm_num), by rw [ODE.integral_alleeCubic]; norm_num⟩

theorem nagumo_speed_zero_witness :
    Real.sqrt 2 * (1 / 2 - (1 / 2 : ℝ)) = 0 ∧ ∫ u in (0 : ℝ)..1, ODE.alleeCubic (1 / 2) u = 0 := by
  rw [ODE.integral_alleeCubic]; norm_num

theorem nagumo_speed_neg_witness :
    Real.sqrt 2 * (1 / 2 - (3 / 4 : ℝ)) < 0 ∧ ∫ u in (0 : ℝ)..1, ODE.alleeCubic (3 / 4) u < 0 :=
  ⟨mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr two_pos) (by norm_num),
    by rw [ODE.integral_alleeCubic]; norm_num⟩

theorem not_isDiffusiveBistableFront_const_half :
    ¬ IsDiffusiveBistableFront 1 (ODE.alleeCubic (1 / 2)) 0 (fun _ ↦ 1 / 2) := fun hU ↦ by
  have hneg := hU.deriv_neg 0; rw [deriv_const'] at hneg; exact lt_irrefl 0 hneg

end Dynamics.KamkeFisherChemotaxis
end
