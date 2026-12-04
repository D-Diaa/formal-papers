/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedSolProps
public import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedTesting

import PaperLib.Analysis.NonlinearPotentialPDE.BGOCapacityDecomp.ChoquetSplit
import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Smooth Truncation Profiles and Weak `p`-Laplace Measure Reconstruction

This module constructs the smooth $C^1$ truncation profiles $\Phi_M$ satisfying
$(\Phi_M')^{p-1} = 1 - \mathrm{rampPos}_M$, reconstructs the exact weak $p$-Laplace measure
$-\Delta_p w_n = (1 - \mathrm{rampPos}_{M_n}(T_{k_n}(u)))\,\mu_0 + E_n\,dx$ with narrow
convergence $E_n\,dx|_\Omega \to \mu_s$ on $\Omega$, and recovers the canonical diffuse divergence
representation and singular concentration data of any `CleanRenormalizedSol`.

## Main declarations

* `TauCeti.PDE.truncRampPhi`, `TauCeti.PDE.truncRampPhi_def`, `TauCeti.PDE.truncRampPhi_props`:
  smooth $C^1$ truncation profile
  $\Phi_M(s) = \int_0^s \max(1 - \mathrm{rampPos}_M(t), 0)^{1/(p-1)}\,dt$ with exact derivative
  identity, identity on $[0, M]$, and bound $0 \le \Phi_M(s) \le \min(s, 2M)$.
* `TauCeti.PDE.tendsto_rampPos_trunc_zero_ae`: almost-everywhere eventual vanishing of
  $\mathrm{rampPos}_{n+1}(T_{2(n+1)+1}(u))$ for any almost-everywhere finite `EReal`-valued
  function $u$.
* `TauCeti.PDE.truncation_weak_plaplace_decomp`: weak $p$-Laplace decomposition
  $-\Delta_p w_n = (1 - \mathrm{rampPos}_{M_n}(T_{k_n}(u)))\,\mu_0 + E_n\,dx$ and narrow
  convergence $E_n\,dx|_\Omega \to \mu_s$ on $\Omega$.
* `TauCeti.PDE.cleanRenormalizedSol_capacity_data`: recovers `HasDivergenceRepOn p Ω μ₀ fμ gμ` and
  `IsPCapConcentratedOn p Ω μs` for the diffuse and singular measures of a `CleanRenormalizedSol`.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

open PaperLib.Analysis.NonlinearPotentialPDE

/-! ### 1. Smooth Truncation Profile `truncRampPhi` -/

section TruncRampPhi

/-- Smooth $C^1$ truncation profile
$\Phi_M(s) = \int_0^s (\max(1 - \mathrm{rampPos}_M(t), 0))^{1/(p-1)}\,dt$, equal to the identity
on $[0, M]$ and flat on $[2M, \infty)$ so that $(\Phi_M')^{p-1} = 1 - \mathrm{rampPos}_M$. -/
def truncRampPhi (p M s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, (max (1 - rampPos M t) 0) ^ (1 / (p - 1))

/-- Definitional unfolding of `truncRampPhi`. -/
theorem truncRampPhi_def (p M s : ℝ) :
    truncRampPhi p M s = ∫ t in (0 : ℝ)..s, (max (1 - rampPos M t) 0) ^ (1 / (p - 1)) := by rfl

/-- Regularity, derivative formula, bounds, and plateau properties of `truncRampPhi p M` for
$1 < p$ and $M > 0$. -/
theorem truncRampPhi_props {p M : ℝ} (hp : 1 < p) (hM : 0 < M) :
    ContDiff ℝ 1 (truncRampPhi p M) ∧
    truncRampPhi p M 0 = 0 ∧
    (∀ t : ℝ, deriv (truncRampPhi p M) t = (1 - rampPos M t) ^ (1 / (p - 1))) ∧
    (∀ t : ℝ, 0 ≤ deriv (truncRampPhi p M) t ∧ deriv (truncRampPhi p M) t ≤ 1) ∧
    (∀ s : ℝ, 0 ≤ s → s ≤ M → truncRampPhi p M s = s) ∧
    (∀ s : ℝ, 0 ≤ s → 0 ≤ truncRampPhi p M s ∧ truncRampPhi p M s ≤ min s (2 * M)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hexp_nn : 0 ≤ 1 / (p - 1) := by positivity
  have hrp := rampPos_props hM
  let g : ℝ → ℝ := fun t ↦ (max (1 - rampPos M t) 0) ^ (1 / (p - 1))
  have hg_eq : ∀ t : ℝ, g t = (1 - rampPos M t) ^ (1 / (p - 1)) := fun t ↦ by
    dsimp only [g]
    rw [max_eq_left (sub_nonneg.mpr (hrp.2.1 t).2)]
  have hg_cont : Continuous g :=
    (((continuous_const.sub hrp.1.continuous).max continuous_const).rpow_const
      fun _ ↦ Or.inr hexp_nn)
  have hhasDeriv : ∀ s : ℝ, HasDerivAt (truncRampPhi p M) (g s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 s)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  have hderiv : ∀ t : ℝ, deriv (truncRampPhi p M) t = (1 - rampPos M t) ^ (1 / (p - 1)) :=
    fun t ↦ (hhasDeriv t).deriv.trans (hg_eq t)
  have hcd : ContDiff ℝ 1 (truncRampPhi p M) :=
    contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hhasDeriv s).differentiableAt,
      by simpa only [funext fun t ↦ (hhasDeriv t).deriv] using hg_cont⟩
  have h0 : truncRampPhi p M 0 = 0 := intervalIntegral.integral_same
  have hdb : ∀ t : ℝ, 0 ≤ deriv (truncRampPhi p M) t ∧ deriv (truncRampPhi p M) t ≤ 1 := fun t ↦ by
    rw [hderiv t]
    have hlo : 0 ≤ 1 - rampPos M t := sub_nonneg.mpr (hrp.2.1 t).2
    have hhi : 1 - rampPos M t ≤ 1 := by linarith [(hrp.2.1 t).1]
    exact ⟨Real.rpow_nonneg hlo _,
      (Real.rpow_le_rpow hlo hhi hexp_nn).trans_eq (Real.one_rpow _)⟩
  have hid : ∀ s : ℝ, 0 ≤ s → s ≤ M → truncRampPhi p M s = s := fun s hs0 hsM ↦ by
    rw [truncRampPhi_def]
    have hcongr : ∀ t ∈ uIcc (0 : ℝ) s, g t = 1 := fun t ht ↦ by
      rw [uIcc_of_le hs0] at ht
      rw [hg_eq t, hrp.2.2.1 t (ht.2.trans hsM), sub_zero, Real.one_rpow]
    calc ∫ t in (0 : ℝ)..s, g t = ∫ _ in (0 : ℝ)..s, (1 : ℝ) :=
          intervalIntegral.integral_congr hcongr
      _ = s := by simp
  have hle_s : ∀ s : ℝ, 0 ≤ s → 0 ≤ truncRampPhi p M s ∧ truncRampPhi p M s ≤ s := fun s hs0 ↦ by
    rw [truncRampPhi_def]
    refine ⟨intervalIntegral.integral_nonneg hs0 fun t _ ↦
        Real.rpow_nonneg (le_max_right _ _) _, ?_⟩
    calc ∫ t in (0 : ℝ)..s, g t
        ≤ ∫ _ in (0 : ℝ)..s, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hs0 (hg_cont.intervalIntegrable 0 s)
            intervalIntegrable_const fun t _ ↦ by
              rw [← (hhasDeriv t).deriv]; exact (hdb t).2
      _ = s := by simp
  have hbound : ∀ s : ℝ, 0 ≤ s →
      0 ≤ truncRampPhi p M s ∧ truncRampPhi p M s ≤ min s (2 * M) := fun s hs0 ↦ by
    refine ⟨(hle_s s hs0).1, le_min (hle_s s hs0).2 ?_⟩
    rcases le_total s (2 * M) with hs2 | h2s
    · exact (hle_s s hs0).2.trans hs2
    · have hsplit : truncRampPhi p M s =
          truncRampPhi p M (2 * M) + ∫ t in (2 * M)..s, g t := by
        rw [truncRampPhi_def, truncRampPhi_def,
          intervalIntegral.integral_add_adjacent_intervals
            (hg_cont.intervalIntegrable 0 (2 * M)) (hg_cont.intervalIntegrable (2 * M) s)]
      have hzero : ∫ t in (2 * M)..s, g t = 0 := by
        calc ∫ t in (2 * M)..s, g t = ∫ _ in (2 * M)..s, (0 : ℝ) :=
              intervalIntegral.integral_congr fun t ht ↦ by
                rw [uIcc_of_le h2s] at ht
                rw [hg_eq t, hrp.2.2.2.1 t ht.1, sub_self,
                  Real.zero_rpow (one_div_pos.mpr hp1).ne']
          _ = 0 := intervalIntegral.integral_zero
      rw [hsplit, hzero, add_zero]
      exact (hle_s (2 * M) (by linarith)).2
  exact ⟨hcd, h0, hderiv, hdb, hid, hbound⟩

end TruncRampPhi

/-! ### 2. Truncation Measure Reconstruction -/

section TruncationMeasure

variable {N : ℕ}

private lemma pLaplaceVec_smul_nonneg {p : ℝ} (hp : 1 < p) {c : ℝ} (hc : 0 ≤ c)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    pLaplaceVec p (c • ξ) = (c ^ (p - 1)) • pLaplaceVec p ξ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [pLaplaceVec_zero, Real.zero_rpow hp1.ne']
  · simp only [pLaplaceVec_def, norm_smul, Real.norm_of_nonneg hc,
      Real.mul_rpow hc (norm_nonneg ξ), smul_smul]
    congr 1
    have hmul : c ^ (p - 2) * c = c ^ (p - 1) := by
      conv_rhs => rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hc_pos, Real.rpow_one]
    calc c ^ (p - 2) * ‖ξ‖ ^ (p - 2) * c = (c ^ (p - 2) * c) * ‖ξ‖ ^ (p - 2) := by ring
      _ = c ^ (p - 1) * ‖ξ‖ ^ (p - 2) := by rw [hmul]

private lemma integrable_norm_rpow_of_memLp' {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {r : ℝ} (hr : 0 < r) {v : α → E}
    (hv : MemLp v (ENNReal.ofReal r) μ) :
    Integrable (fun x ↦ ‖v x‖ ^ r) μ := by
  have h := memLp_one_iff_integrable.mp
    (hv.norm_rpow (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top)
  simpa only [ENNReal.toReal_ofReal hr.le] using h

private lemma integral_withDensity_ofReal_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E ψ : α → ℝ}
    (hE_nn : ∀ x, 0 ≤ E x) (hE_m : AEMeasurable E μ) :
    ∫ x, ψ x ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (E x))) = ∫ x, E x * ψ x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hE_m.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (hE_nn x), smul_eq_mul]

/-- For an almost-everywhere finite `EReal`-valued function $u$, the shifted smooth ramp
$\mathrm{rampPos}_{n+1}(T_{2(n+1)+1}(u(x)))$ eventually vanishes for almost every $x$. -/
theorem tendsto_rampPos_trunc_zero_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → EReal} (hu_fin : ∀ᵐ x ∂μ, u x ≠ ⊥ ∧ u x ≠ ⊤) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop,
      rampPos ((n : ℝ) + 1) (symmTruncEReal (2 * ((n : ℝ) + 1) + 1) (u x)) = 0 := by
  filter_upwards [hu_fin] with x ⟨hnbot, hntop⟩
  set r : ℝ := (u x).toReal
  have hr_eq : u x = (r : EReal) := (EReal.coe_toReal hntop hnbot).symm
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max r 0)
  refine eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
  have hM : 0 < (n : ℝ) + 1 := by positivity
  have hr_le : r ≤ (n : ℝ) + 1 := (le_max_left r 0).trans (hN₀.trans (by
    have : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith))
  have htk : symmTruncEReal (2 * ((n : ℝ) + 1) + 1) (u x) ≤ (n : ℝ) + 1 := by
    rw [hr_eq, symmTruncEReal_coe, symmTrunc_def]
    exact max_le (by linarith) ((min_le_right _ _).trans hr_le)
  exact (rampPos_props hM).2.2.1 _ htk

private lemma tendsto_integral_rampPos_sublevel_zero {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsOpen Ω) {τ : Measure (EuclideanSpace ℝ (Fin N))} [IsFiniteMeasure (τ.restrict Ω)]
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu_m : Measurable u)
    (hu_fin : ∀ᵐ x ∂(τ.restrict Ω), u x ≠ ⊥ ∧ u x ≠ ⊤)
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ_m : Measurable ψ) {B : ℝ} (hB : 0 ≤ B)
    (hψ_b : ∀ x, |ψ x| ≤ B) :
    Tendsto (fun n : ℕ ↦ ∫ x in {y | y ∈ Ω ∧ u y < (((2 * ((n : ℝ) + 1) + 1) : ℝ) : EReal)},
      rampPos ((n : ℝ) + 1) (symmTruncEReal (2 * ((n : ℝ) + 1) + 1) (u x)) * ψ x ∂τ)
      atTop (𝓝 0) := by
  let M : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let k : ℕ → ℝ := fun n ↦ 2 * M n + 1
  let F : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n x ↦
    {y | y ∈ Ω ∧ u y < ((k n : ℝ) : EReal)}.indicator
      (fun x ↦ rampPos (M n) (symmTruncEReal (k n) (u x)) * ψ x) x
  have hM : ∀ n, 0 < M n := fun n ↦ by dsimp only [M]; positivity
  have hk : ∀ n, 0 < k n := fun n ↦ by dsimp only [k]; linarith [hM n]
  have hrew : ∀ n, ∫ x in {y | y ∈ Ω ∧ u y < ((k n : ℝ) : EReal)},
      rampPos (M n) (symmTruncEReal (k n) (u x)) * ψ x ∂τ = ∫ x in Ω, F n x ∂τ := fun n ↦ by
    set Sn : Set (EuclideanSpace ℝ (Fin N)) := {y | y ∈ Ω ∧ u y < ((k n : ℝ) : EReal)}
    have hSm : MeasurableSet Sn := hΩ.measurableSet.inter (measurableSet_lt hu_m measurable_const)
    rw [← Measure.restrict_restrict_of_subset (fun _ (h : _ ∈ Sn) ↦ h.1), ← integral_indicator hSm]
  change Tendsto (fun n : ℕ ↦ ∫ x in {y | y ∈ Ω ∧ u y < ((k n : ℝ) : EReal)},
      rampPos (M n) (symmTruncEReal (k n) (u x)) * ψ x ∂τ) atTop (𝓝 0)
  simp_rw [hrew]
  have hFm : ∀ n, AEStronglyMeasurable (F n) (τ.restrict Ω) := fun n ↦
    ((((((rampPos_props (hM n)).1.continuous.comp
      (continuous_symmTruncEReal (hk n).le)).measurable.comp hu_m).mul hψ_m).indicator
      (hΩ.measurableSet.inter (measurableSet_lt hu_m measurable_const))).aestronglyMeasurable)
  have hlim := tendsto_integral_of_dominated_convergence (F := F) (f := fun _ ↦ (0 : ℝ))
    (fun _ ↦ B) hFm (integrable_const B)
    (fun n ↦ Eventually.of_forall fun x ↦ by
      dsimp only [F]
      by_cases hx : x ∈ {y | y ∈ Ω ∧ u y < ((k n : ℝ) : EReal)}
      · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg ((rampPos_props (hM n)).2.1 _).1]
        exact (mul_le_of_le_one_left (abs_nonneg _)
          ((rampPos_props (hM n)).2.1 _).2).trans (hψ_b x)
      · rw [indicator_of_notMem hx, norm_zero]; exact hB)
    ((tendsto_rampPos_trunc_zero_ae hu_fin).mono fun x hx ↦
      tendsto_const_nhds.congr' (hx.mono fun n hn ↦ by
        dsimp only [F, M, k]
        by_cases hmem : x ∈ {y | y ∈ Ω ∧ u y < ((2 * ((n : ℝ) + 1) + 1 : ℝ) : EReal)}
        · rw [indicator_of_mem hmem, hn, zero_mul]
        · rw [indicator_of_notMem hmem]))
  simpa only [integral_zero] using hlim

private lemma tendstoNarrowOn_of_C1_bounded {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {τSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {τ : Measure (EuclideanSpace ℝ (Fin N))}
    (hτSeq_fin : ∀ n, IsFiniteMeasure ((τSeq n).restrict Ω))
    (hτ_fin : IsFiniteMeasure (τ.restrict Ω))
    (hC1 : ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 ψ →
      ∀ B G : ℝ, 0 ≤ B → 0 ≤ G → (∀ x, |ψ x| ≤ B) → (∀ x, ‖gradient ψ x‖ ≤ G) →
      Tendsto (fun n ↦ ∫ x in Ω, ψ x ∂(τSeq n)) atTop (𝓝 (∫ x in Ω, ψ x ∂τ))) :
    TendstoNarrowOn Ω atTop τSeq τ := by
  have hmass_tend : Tendsto (fun n ↦ (τSeq n Ω).toReal) atTop (𝓝 (τ Ω).toReal) := by
    have h1 := hC1 (fun _ ↦ (1 : ℝ)) contDiff_const 1 0 zero_le_one le_rfl
      (fun _ ↦ by norm_num) (fun x ↦ by
        have hg0 : gradient (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ)) x = 0 := by simp [gradient]
        simp only [hg0, norm_zero, le_rfl])
    simpa only [setIntegral_const, smul_eq_mul, mul_one, Measure.real] using h1
  set M : ℝ := (τ Ω).toReal + 1
  have hM_pos : 0 < M := by positivity
  have hev_mass : ∀ᶠ n in atTop, (τSeq n Ω).toReal ≤ M :=
    (hmass_tend.eventually (Iio_mem_nhds (by linarith : (τ Ω).toReal < M))).mono fun _ h ↦ h.le
  refine tendstoNarrowOn_iff.mpr fun ψ hψ_cont ⟨Bψ0, hψ_b0⟩ ↦ ?_
  set Bψ := max Bψ0 0
  have hBψ : 0 ≤ Bψ := le_max_right _ _
  have hψ_b : ∀ x, |ψ x| ≤ Bψ := fun x ↦ (hψ_b0 x).trans (le_max_left _ _)
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have hη : 0 < ε / (3 * M) := by positivity
  obtain ⟨g0, hg0_cd, hg0_b, ⟨Gg0, hg0_g0⟩, hg0_near⟩ :=
    exists_contDiff_bounded_approx_on_compact hψ_cont hψ_b hΩb.isCompact_closure hη
  have hg0_cd1 : ContDiff ℝ 1 g0 := hg0_cd.of_le (by simp)
  have hg0_tend := hC1 g0 hg0_cd1 Bψ (max Gg0 0) hBψ (le_max_right _ _) hg0_b
    (fun x ↦ (hg0_g0 x).trans (le_max_left _ _))
  have hev_g : ∀ᶠ n in atTop,
      |(∫ x in Ω, g0 x ∂(τSeq n)) - (∫ x in Ω, g0 x ∂τ)| < ε / 3 :=
    (hg0_tend.eventually (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < ε / 3))).mono
      fun n hn ↦ by simpa only [Metric.mem_ball, Real.dist_eq] using hn
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev_mass.and hev_g)
  have hbound : ∀ (ν : Measure (EuclideanSpace ℝ (Fin N))), IsFiniteMeasure (ν.restrict Ω) →
      |(∫ x in Ω, ψ x ∂ν) - (∫ x in Ω, g0 x ∂ν)| ≤ (ε / (3 * M)) * (ν Ω).toReal := fun ν hν ↦ by
    have hψ_i : Integrable ψ (ν.restrict Ω) :=
      (integrable_const Bψ).mono' hψ_cont.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hψ_b x)
    have hg_i : Integrable g0 (ν.restrict Ω) :=
      (integrable_const Bψ).mono' hg0_cd1.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hg0_b x)
    have hsub_i : Integrable (fun x ↦ ψ x - g0 x) (ν.restrict Ω) := hψ_i.sub hg_i
    rw [← integral_sub hψ_i hg_i, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle := setIntegral_mono_on hsub_i.norm (integrable_const (ε / (3 * M)))
      hΩ.measurableSet fun x hxΩ ↦ by
        rw [Real.norm_eq_abs, abs_sub_comm]; exact hg0_near x (subset_closure hxΩ)
    simpa only [setIntegral_const, smul_eq_mul, Measure.real, mul_comm] using hle
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rcases hN₀ n hn with ⟨hnm, hng⟩
  have h1 := (hbound (τSeq n) (hτSeq_fin n)).trans (mul_le_mul_of_nonneg_left hnm hη.le)
  have h2 := (hbound τ hτ_fin).trans
    (mul_le_mul_of_nonneg_left (by linarith : (τ Ω).toReal ≤ M) hη.le)
  have hηM : (ε / (3 * M)) * M = ε / 3 := by field_simp [hM_pos.ne']
  rw [hηM] at h1 h2
  rw [Real.dist_eq]
  have htri := (abs_add_le
    ((∫ x in Ω, ψ x ∂(τSeq n)) - ∫ x in Ω, g0 x ∂(τSeq n))
    (((∫ x in Ω, g0 x ∂(τSeq n)) - ∫ x in Ω, g0 x ∂τ) +
      ((∫ x in Ω, g0 x ∂τ) - ∫ x in Ω, ψ x ∂τ))).trans (add_le_add le_rfl (abs_add_le _ _))
  rw [abs_sub_comm (∫ x in Ω, g0 x ∂τ)] at htri
  have hring : (∫ x in Ω, ψ x ∂(τSeq n)) - (∫ x in Ω, ψ x ∂τ) =
      ((∫ x in Ω, ψ x ∂(τSeq n)) - ∫ x in Ω, g0 x ∂(τSeq n)) +
      (((∫ x in Ω, g0 x ∂(τSeq n)) - ∫ x in Ω, g0 x ∂τ) +
        ((∫ x in Ω, g0 x ∂τ) - ∫ x in Ω, ψ x ∂τ)) := by ring
  rw [hring]; linarith

/-- **Truncation measure reconstruction** for a clean nonnegative renormalized $p$-Laplace
solution: for $M_n = n + 1$, $k_n = 2M_n + 1$, $w_n(x) = \Phi_{M_n}(T_{2M_n}(u(x)))$, and
$E_n(x) = \mathrm{rampPos}_{M_n}'(T_{k_n}(u(x)))\,\lVert\nabla T_{k_n}(u)(x)\rVert^p$, we obtain
$w_n \in W_0^{1,p}(\Omega)$ with $0 \le w_n \le \min(u, 2M_n)$ and $w_n \to u$ a.e. on $\Omega$,
the exact weak $p$-Laplace decomposition
$-\Delta_p w_n = (1 - \mathrm{rampPos}_{M_n}(T_{k_n}(u)))\,\mu_0 + E_n\,dx$ against every bounded
$W_0^{1,p}(\Omega)$ test function, and narrow convergence $E_n\,dx|_\Omega \to \mu_s$ on
$\Omega$. -/
theorem truncation_weak_plaplace_decomp {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ μ₀ μs : Measure (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → EReal}
    {gradU : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {gradTrunc : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {lamPos : ℝ → Measure (EuclideanSpace ℝ (Fin N))}
    (hsol : CleanRenormalizedSol p Ω μ μ₀ μs u gradU gradTrunc lamPos) :
    let M : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    let k : ℕ → ℝ := fun n ↦ 2 * M n + 1
    let w : ℕ → EuclideanSpace ℝ (Fin N) → ℝ :=
      fun n x ↦ truncRampPhi p (M n) (symmTruncEReal (2 * M n) (u x))
    let gradW : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
      fun n ↦ Ω.indicator fun x ↦
        deriv (truncRampPhi p (M n)) (symmTruncEReal (2 * M n) (u x)) • gradTrunc (2 * M n) x
    let E : ℕ → EuclideanSpace ℝ (Fin N) → ℝ :=
      fun n x ↦ deriv (rampPos (M n)) (symmTruncEReal (k n) (u x)) * ‖gradTrunc (k n) x‖ ^ p
    (∀ n, HasWeakDirichletGrad p Ω (w n) (gradW n)) ∧
    (∀ n x, |w n x| ≤ 2 * M n) ∧
    (∀ n, ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ w n x ∧ w n x ≤ 2 * M n ∧ (w n x : EReal) ≤ u x) ∧
    (∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun n ↦ (w n x : EReal)) atTop (𝓝 (u x))) ∧
    (∀ n x, 0 ≤ E n x) ∧
    (∀ n, IntegrableOn (E n) Ω volume) ∧
    (∀ n (φ : EuclideanSpace ℝ (Fin N) → ℝ)
      (gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      HasWeakDirichletGrad p Ω φ gradPhi → (∃ C : ℝ, ∀ x, |φ x| ≤ C) →
      ∫ x in Ω, ⟪pLaplaceVec p (gradW n x), gradPhi x⟫_ℝ ∂volume =
        (∫ x in Ω, (1 - rampPos (M n) (symmTruncEReal (k n) (u x))) * φ x ∂μ₀) +
        ∫ x in Ω, E n x * φ x ∂volume) ∧
    TendstoNarrowOn Ω atTop
      (fun n ↦ (volume.withDensity (fun x ↦ ENNReal.ofReal (E n x))).restrict Ω) μs := by
  intro M k w gradW E
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hM_pos : ∀ n, 0 < M n := fun n ↦ by dsimp only [M]; positivity
  have h2M_pos : ∀ n, 0 < 2 * M n := fun n ↦ by linarith [hM_pos n]
  have hk_pos : ∀ n, 0 < k n := fun n ↦ by dsimp only [k]; linarith [hM_pos n]
  have hΦ := fun n ↦ truncRampPhi_props hp (hM_pos n)
  have hrp := fun n ↦ rampPos_props (hM_pos n)
  obtain ⟨Crp, hCrp_pos, hCrp⟩ := exists_deriv_rampPos_bound
  have hw_wdg : ∀ n, HasWeakDirichletGrad p Ω (w n) (gradW n) := fun n ↦
    (hsol.gradTrunc_wdg (2 * M n) (h2M_pos n)).comp_contDiff_zero hp hΩ
      (hΦ n).1 (hΦ n).2.1 zero_le_one fun t ↦ by
        rw [abs_of_nonneg ((hΦ n).2.2.2.1 t).1]; exact ((hΦ n).2.2.2.1 t).2
  have hw_abs : ∀ n x, |w n x| ≤ 2 * M n := fun n x ↦ by
    have hlip : |truncRampPhi p (M n) (symmTruncEReal (2 * M n) (u x)) -
        truncRampPhi p (M n) 0| ≤ 1 * |symmTruncEReal (2 * M n) (u x) - 0| := by
      simpa only [Real.norm_eq_abs] using
        convex_univ.norm_image_sub_le_of_norm_deriv_le
          (fun t _ ↦ (hΦ n).1.differentiable one_ne_zero t)
          (fun t _ ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg ((hΦ n).2.2.2.1 t).1]
            exact ((hΦ n).2.2.2.1 t).2)
          (mem_univ 0) (mem_univ (symmTruncEReal (2 * M n) (u x)))
    rw [(hΦ n).2.1, sub_zero, sub_zero, one_mul] at hlip
    exact hlip.trans (abs_symmTruncEReal_le (h2M_pos n).le (u x))
  have hw_ae_le : ∀ n, ∀ᵐ x ∂(volume.restrict Ω),
      0 ≤ w n x ∧ w n x ≤ 2 * M n ∧ (w n x : EReal) ≤ u x := fun n ↦ by
    filter_upwards [hsol.u_nonneg_vol] with x hux
    have ht_nn : 0 ≤ symmTruncEReal (2 * M n) (u x) := by
      rcases eq_or_ne (u x) ⊤ with htop | hntop
      · rw [htop, symmTruncEReal_top]; exact (h2M_pos n).le
      · have hnbot : u x ≠ ⊥ := fun hb ↦ by rw [hb] at hux; exact absurd hux (by decide)
        rw [← EReal.coe_toReal hntop hnbot, symmTruncEReal_coe, symmTrunc_def]
        exact le_max_of_le_right (le_min (h2M_pos n).le (EReal.toReal_nonneg hux))
    have hbd := (hΦ n).2.2.2.2.2 _ ht_nn
    refine ⟨hbd.1, hbd.2.trans (min_le_right _ _), ?_⟩
    have hle_t : w n x ≤ symmTruncEReal (2 * M n) (u x) := hbd.2.trans (min_le_left _ _)
    rcases eq_or_ne (u x) ⊤ with htop | hntop
    · rw [htop]; exact le_top
    · have hnbot : u x ≠ ⊥ := fun hb ↦ by rw [hb] at hux; exact absurd hux (by decide)
      rw [← EReal.coe_toReal hntop hnbot] at hle_t ⊢
      rw [EReal.coe_le_coe_iff]
      refine hle_t.trans ?_
      rw [symmTruncEReal_coe, symmTrunc_def]
      exact max_le (by linarith [h2M_pos n, EReal.toReal_nonneg hux]) (min_le_right _ _)
  have hw_tend : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun n ↦ (w n x : EReal)) atTop (𝓝 (u x)) := by
    filter_upwards [hsol.u_nonneg_vol, hsol.u_fin_vol] with x hux ⟨hnbot, hntop⟩
    set r : ℝ := (u x).toReal
    have hr_nn : 0 ≤ r := EReal.toReal_nonneg hux
    have hux_eq : u x = (r : EReal) := (EReal.coe_toReal hntop hnbot).symm
    rw [hux_eq]
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge r
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
    have hr_le : r ≤ M n := hN₀.trans (by
      have : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      dsimp only [M]; linarith)
    have htr : symmTruncEReal (2 * M n) (u x) = r := by
      rw [hux_eq, symmTruncEReal_coe, symmTrunc_def, min_eq_right (by linarith),
        max_eq_right (by linarith)]
    dsimp only [w]
    rw [htr, (hΦ n).2.2.2.2.1 r hr_nn hr_le]
  have hE_nn : ∀ n x, 0 ≤ E n x := fun n x ↦
    mul_nonneg (hCrp (hM_pos n) _).1 (Real.rpow_nonneg (norm_nonneg _) _)
  have hE_int : ∀ n, IntegrableOn (E n) Ω volume := fun n ↦ by
    have hnorm_int : Integrable (fun x ↦ ‖gradTrunc (k n) x‖ ^ p) (volume.restrict Ω) :=
      integrable_norm_rpow_of_memLp' hp0
        (hasWeakDirichletGrad_iff.mp (hsol.gradTrunc_wdg (k n) (hk_pos n))).2.2.1
    have hd_meas : AEStronglyMeasurable
        (fun x ↦ deriv (rampPos (M n)) (symmTruncEReal (k n) (u x))) (volume.restrict Ω) :=
      (((hrp n).1.continuous_deriv le_rfl).comp
        (continuous_symmTruncEReal (hk_pos n).le)).measurable.comp hsol.u_meas
        |>.aestronglyMeasurable
    refine (hnorm_int.const_mul (Crp / M n)).mono' (hd_meas.mul hnorm_int.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hE_nn n x)]
    exact mul_le_mul_of_nonneg_right (hCrp (hM_pos n) _).2.1 (Real.rpow_nonneg (norm_nonneg _) _)
  have hpL_w_ae : ∀ n, (fun x ↦ pLaplaceVec p (gradW n x)) =ᵐ[volume.restrict Ω]
      fun x ↦ (1 - rampPos (M n) (symmTruncEReal (k n) (u x))) •
        pLaplaceVec p (gradTrunc (k n) x) := fun n ↦ by
    filter_upwards [ae_restrict_mem hΩ.measurableSet, hsol.u_nonneg_vol,
      hsol.gradTrunc_ae_lt (2 * M n) (h2M_pos n), hsol.gradTrunc_ae_lt (k n) (hk_pos n)]
      with x hxΩ hux hgt2 hgtk
    dsimp only [gradW]
    rw [indicator_of_mem hxΩ, pLaplaceVec_smul_nonneg hp ((hΦ n).2.2.2.1 _).1,
      (hΦ n).2.2.1, ← Real.rpow_mul (sub_nonneg.mpr ((hrp n).2.1 _).2),
      one_div_mul_cancel hp1.ne', Real.rpow_one]
    by_cases hlt : u x < ((2 * M n : ℝ) : EReal)
    · have hlt_k : u x < ((k n : ℝ) : EReal) :=
        hlt.trans (EReal.coe_lt_coe_iff.mpr (by dsimp only [k]; linarith))
      have hntop : u x ≠ ⊤ := fun ht ↦ by rw [ht] at hlt; exact not_top_lt hlt
      have hnbot : u x ≠ ⊥ := fun hb ↦ by rw [hb] at hux; exact absurd hux (by decide)
      set r : ℝ := (u x).toReal
      have hr_eq : u x = (r : EReal) := (EReal.coe_toReal hntop hnbot).symm
      have hr_nn : 0 ≤ r := EReal.toReal_nonneg hux
      have hr_lt : r < 2 * M n := EReal.coe_lt_coe_iff.mp (hr_eq ▸ hlt)
      have ht2 : symmTruncEReal (2 * M n) (u x) = r := by
        rw [hr_eq, symmTruncEReal_coe, symmTrunc_def, min_eq_right hr_lt.le,
          max_eq_right (by linarith [h2M_pos n])]
      have htk : symmTruncEReal (k n) (u x) = r := by
        rw [hr_eq, symmTruncEReal_coe, symmTrunc_def,
          min_eq_right (by dsimp only [k]; linarith), max_eq_right (by dsimp only [k]; linarith)]
      rw [ht2, htk, hgt2, hgtk, ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
        ite_eq_left_iff.mpr fun h ↦ absurd hlt_k h]
    · push Not at hlt
      have htk_ge : 2 * M n ≤ symmTruncEReal (k n) (u x) := by
        rcases eq_or_ne (u x) ⊤ with htop | hntop
        · rw [htop, symmTruncEReal_top]; dsimp only [k]; linarith
        · have hnbot : u x ≠ ⊥ := fun hb ↦ by rw [hb] at hux; exact absurd hux (by decide)
          have hr_eq : u x = ((u x).toReal : EReal) := (EReal.coe_toReal hntop hnbot).symm
          have hr_ge : 2 * M n ≤ (u x).toReal := EReal.coe_le_coe_iff.mp (hr_eq ▸ hlt)
          rw [hr_eq, symmTruncEReal_coe, symmTrunc_def]
          exact le_max_of_le_right (le_min (by dsimp only [k]; linarith) hr_ge)
      rw [hgt2, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlt), pLaplaceVec_zero, smul_zero,
        (hrp n).2.2.2.1 _ htk_ge, sub_self, zero_smul]
  have hweak : ∀ n (φ : EuclideanSpace ℝ (Fin N) → ℝ)
      (gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      HasWeakDirichletGrad p Ω φ gradPhi → (∃ C : ℝ, ∀ x, |φ x| ≤ C) →
      ∫ x in Ω, ⟪pLaplaceVec p (gradW n x), gradPhi x⟫_ℝ ∂volume =
        (∫ x in Ω, (1 - rampPos (M n) (symmTruncEReal (k n) (u x))) * φ x ∂μ₀) +
        ∫ x in Ω, E n x * φ x ∂volume := by
    intro n φ gradPhi hφ ⟨C0, hC0⟩
    set C := max C0 0
    have hφ_b : ∀ x, |φ x| ≤ C := fun x ↦ (hC0 x).trans (le_max_left _ _)
    let hn : ℝ → ℝ := fun t ↦ 1 - rampPos (M n) t
    have hhn_deriv : ∀ t, deriv hn t = -deriv (rampPos (M n)) t := fun t ↦ by
      have hd : HasDerivAt hn (0 - deriv (rampPos (M n)) t) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (((hrp n).1.differentiable one_ne_zero t).hasDerivAt)
      simpa only [zero_sub] using hd.deriv
    have hhn_b : ∀ t, |hn t| ≤ 1 := fun t ↦ by
      rw [abs_of_nonneg (sub_nonneg.mpr ((hrp n).2.1 t).2)]; linarith [((hrp n).2.1 t).1]
    have hψ_wdg := hasWeakDirichletGrad_mul_comp_contDiff hp hΩ hΩb
      (hsol.gradTrunc_wdg (k n) (hk_pos n)) hφ
      (contDiff_const.sub (hrp n).1) zero_le_one (div_nonneg hCrp_pos.le (hM_pos n).le)
      (le_max_right _ _) hhn_b (fun t ↦ by
        rw [hhn_deriv t, abs_neg, abs_of_nonneg (hCrp (hM_pos n) t).1]
        exact (hCrp (hM_pos n) t).2.1) hφ_b
    have hteq := hsol.trunc_eq (k n) (hk_pos n) _ _ hψ_wdg ⟨C, fun x ↦ by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hhn_b _) (abs_nonneg _)).trans (by simpa using hφ_b x)⟩
    have hlam0 : ∫ x in Ω, hn (symmTruncEReal (k n) (u x)) * φ x ∂(lamPos (k n)) = 0 := by
      have hae : ∀ᵐ x ∂((lamPos (k n)).restrict Ω), x ∈ Ω ∧ u x = ((k n : ℝ) : EReal) :=
        ae_restrict_of_ae (ae_iff.mpr (hsol.lamPos_supp (k n) (hk_pos n)))
      refine integral_eq_zero_of_ae (hae.mono fun x ⟨_, hux⟩ ↦ ?_)
      have htk : symmTruncEReal (k n) (u x) = k n := by
        rw [hux, symmTruncEReal_coe, symmTrunc_def, min_self, max_eq_right (by linarith [hk_pos n])]
      dsimp only [hn]
      rw [htk, (hrp n).2.2.2.1 (k n) (by dsimp only [k]; linarith), sub_self, zero_mul]; rfl
    have hμ0_eq : ∫ x in {y | y ∈ Ω ∧ u y < ((k n : ℝ) : EReal)},
        hn (symmTruncEReal (k n) (u x)) * φ x ∂μ₀ =
        ∫ x in Ω, hn (symmTruncEReal (k n) (u x)) * φ x ∂μ₀ := by
      set S := {y | y ∈ Ω ∧ u y < ((k n : ℝ) : EReal)}
      have hSm : MeasurableSet S :=
        hΩ.measurableSet.inter (measurableSet_lt hsol.u_meas measurable_const)
      rw [← Measure.restrict_restrict_of_subset (fun _ (h : _ ∈ S) ↦ h.1),
        ← integral_indicator hSm]
      refine integral_congr_ae (ae_restrict_of_forall_mem hΩ.measurableSet fun x hxΩ ↦ ?_)
      by_cases hxS : x ∈ S
      · rw [indicator_of_mem hxS]
      · rw [indicator_of_notMem hxS]
        have hge : ((k n : ℝ) : EReal) ≤ u x := not_lt.mp fun hlt ↦ hxS ⟨hxΩ, hlt⟩
        have htk : symmTruncEReal (k n) (u x) = k n := by
          rcases eq_or_ne (u x) ⊤ with htop | hntop
          · rw [htop, symmTruncEReal_top]
          · have hnbot : u x ≠ ⊥ := fun hb ↦ by
              rw [hb] at hge; exact absurd hge (not_le.mpr (EReal.bot_lt_coe _))
            have hr_eq : u x = ((u x).toReal : EReal) := (EReal.coe_toReal hntop hnbot).symm
            rw [hr_eq, symmTruncEReal_coe, symmTrunc_def,
              min_eq_left (EReal.coe_le_coe_iff.mp (hr_eq ▸ hge)),
              max_eq_right (by linarith [hk_pos n])]
        dsimp only [hn]
        rw [htk, (hrp n).2.2.2.1 (k n) (by dsimp only [k]; linarith), sub_self, zero_mul]
    have hint_w : Integrable (fun x ↦ ⟪pLaplaceVec p (gradW n x), gradPhi x⟫_ℝ)
        (volume.restrict Ω) :=
      (integrable_inner_of_memLp hp (hasWeakDirichletGrad_iff.mp hφ).2.2.1
        (memLp_pLaplaceVec_of_memLp hp (hasWeakDirichletGrad_iff.mp (hw_wdg n)).2.2.1)).congr
        (Eventually.of_forall fun x ↦ real_inner_comm _ _)
    have hint_E : Integrable (fun x ↦ E n x * φ x) (volume.restrict Ω) :=
      ((hE_int n).const_mul C).mono'
        ((hE_int n).aestronglyMeasurable.mul
          (hasWeakDirichletGrad_iff.mp hφ).2.1.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hE_nn n x), mul_comm C]
          exact mul_le_mul_of_nonneg_left (hφ_b x) (hE_nn n x))
    have hLHS_eq : ∫ x in Ω, ⟪pLaplaceVec p (gradTrunc (k n) x),
        Ω.indicator (fun x ↦ (deriv hn (symmTruncEReal (k n) (u x)) * φ x) • gradTrunc (k n) x +
          hn (symmTruncEReal (k n) (u x)) • gradPhi x) x⟫_ℝ ∂volume =
        (∫ x in Ω, ⟪pLaplaceVec p (gradW n x), gradPhi x⟫_ℝ ∂volume) -
        (∫ x in Ω, E n x * φ x ∂volume) := by
      rw [← integral_sub hint_w hint_E]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hΩ.measurableSet, hpL_w_ae n] with x hxΩ hpLw
      rw [indicator_of_mem hxΩ, inner_add_right, inner_smul_right, inner_smul_right,
        inner_pLaplaceVec_self hp, hhn_deriv, hpLw, inner_smul_left, RCLike.conj_to_real]
      dsimp only [E, hn]; ring
    rw [hLHS_eq, hlam0, add_zero, hμ0_eq] at hteq
    linarith
  have hEn_narrow : TendstoNarrowOn Ω atTop
      (fun n ↦ (volume.withDensity (fun x ↦ ENNReal.ofReal (E n x))).restrict Ω) μs := by
    have hEn_fin : ∀ n, IsFiniteMeasure
        (((volume.withDensity (fun x ↦ ENNReal.ofReal (E n x))).restrict Ω).restrict Ω) :=
      fun n ↦ by
        rw [Measure.restrict_restrict hΩ.measurableSet, inter_self]
        refine ⟨?_⟩
        rw [Measure.restrict_apply_univ, withDensity_apply _ hΩ.measurableSet]
        have hfi := (hE_int n).hasFiniteIntegral
        have hlin : ∫⁻ x in Ω, ENNReal.ofReal (E n x) ∂volume =
            ∫⁻ x in Ω, ‖E n x‖ₑ ∂volume :=
          lintegral_congr fun x ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (hE_nn n x)]
        rwa [hlin]
    refine tendstoNarrowOn_of_C1_bounded hΩ hΩb hEn_fin hsol.μs_fin
      fun ψ hψ_cd B G hB hG hψ_b hψ_g ↦ ?_
    have hrew : ∀ n, ∫ x in Ω, ψ x ∂((volume.withDensity
        (fun x ↦ ENNReal.ofReal (E n x))).restrict Ω) = ∫ x in Ω, E n x * ψ x ∂volume :=
      fun n ↦ by
        rw [Measure.restrict_restrict hΩ.measurableSet, inter_self,
          restrict_withDensity hΩ.measurableSet]
        exact integral_withDensity_ofReal_eq (hE_nn n) (hE_int n).aestronglyMeasurable.aemeasurable
    simp_rw [hrew]
    have hstep : ∀ n, ∫ x in Ω, E n x * ψ x ∂volume =
        (∫ x in Ω, ψ x ∂(lamPos (k n))) +
        (∫ x in {y | y ∈ Ω ∧ u y < ((k n : ℝ) : EReal)},
          rampPos (M n) (symmTruncEReal (k n) (u x)) * ψ x ∂μ₀) -
        (∫ x in Ω, rampPos (M n) (symmTruncEReal (k n) (u x)) *
          ⟪pLaplaceVec p (gradTrunc (k n) x), gradient ψ x⟫_ℝ ∂volume) := fun n ↦ by
      have hcomp := (hsol.gradTrunc_wdg (k n) (hk_pos n)).comp_contDiff_zero hp hΩ
        (hrp n).1 (rampPos_zero (hM_pos n)) (div_nonneg hCrp_pos.le (hM_pos n).le) fun t ↦ by
          rw [abs_of_nonneg (hCrp (hM_pos n) t).1]; exact (hCrp (hM_pos n) t).2.1
      have hmul := hcomp.mul_contDiff_bounded hp hΩ hψ_cd hB hG hψ_b hψ_g
      have hteq := hsol.trunc_eq (k n) (hk_pos n) _ _ hmul ⟨B, fun x ↦ by
        rw [abs_mul, abs_of_nonneg ((hrp n).2.1 _).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) ((hrp n).2.1 _).2).trans (hψ_b x)⟩
      have hlam_eq : ∫ x in Ω, rampPos (M n) (symmTruncEReal (k n) (u x)) * ψ x ∂(lamPos (k n)) =
          ∫ x in Ω, ψ x ∂(lamPos (k n)) := by
        have hae : ∀ᵐ x ∂((lamPos (k n)).restrict Ω), x ∈ Ω ∧ u x = ((k n : ℝ) : EReal) :=
          ae_restrict_of_ae (ae_iff.mpr (hsol.lamPos_supp (k n) (hk_pos n)))
        refine integral_congr_ae (hae.mono fun x ⟨_, hux⟩ ↦ ?_)
        have htk : symmTruncEReal (k n) (u x) = k n := by
          rw [hux, symmTruncEReal_coe, symmTrunc_def, min_self,
            max_eq_right (by linarith [hk_pos n])]
        dsimp only; rw [htk, (hrp n).2.2.2.1 (k n) (by dsimp only [k]; linarith), one_mul]
      have hint1 : Integrable (fun x ↦ E n x * ψ x) (volume.restrict Ω) :=
        ((hE_int n).const_mul B).mono'
          ((hE_int n).aestronglyMeasurable.mul hψ_cd.continuous.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hE_nn n x), mul_comm B]
            exact mul_le_mul_of_nonneg_left (hψ_b x) (hE_nn n x))
      have hint_in : Integrable (fun x ↦ ⟪pLaplaceVec p (gradTrunc (k n) x), gradient ψ x⟫_ℝ)
          (volume.restrict Ω) := by
        have : IsFiniteMeasure (volume.restrict Ω) :=
          ⟨by simpa [Measure.restrict_apply_univ] using hΩb.measure_lt_top⟩
        have hgψ : MemLp (gradient ψ) (ENNReal.ofReal p) (volume.restrict Ω) :=
          MemLp.of_bound (hψ_cd.continuous_gradient one_ne_zero).aestronglyMeasurable G
            (Eventually.of_forall hψ_g)
        exact (integrable_inner_of_memLp hp hgψ (memLp_pLaplaceVec_of_memLp hp
          (hasWeakDirichletGrad_iff.mp (hsol.gradTrunc_wdg (k n) (hk_pos n))).2.2.1)).congr
          (Eventually.of_forall fun x ↦ real_inner_comm _ _)
      have hint2 : Integrable (fun x ↦ rampPos (M n) (symmTruncEReal (k n) (u x)) *
          ⟪pLaplaceVec p (gradTrunc (k n) x), gradient ψ x⟫_ℝ) (volume.restrict Ω) :=
        hint_in.norm.mono'
          (((((hrp n).1.continuous.comp (continuous_symmTruncEReal (hk_pos n).le)).measurable.comp
            hsol.u_meas).aestronglyMeasurable).mul hint_in.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((hrp n).2.1 _).1]
            exact mul_le_of_le_one_left (abs_nonneg _) ((hrp n).2.1 _).2)
      have hLHS_split : ∫ x in Ω, ⟪pLaplaceVec p (gradTrunc (k n) x),
          Ω.indicator (fun x ↦ ψ x • Ω.indicator (fun x ↦ deriv (rampPos (M n))
            (symmTruncEReal (k n) (u x)) • gradTrunc (k n) x) x +
            rampPos (M n) (symmTruncEReal (k n) (u x)) • gradient ψ x) x⟫_ℝ ∂volume =
          (∫ x in Ω, E n x * ψ x ∂volume) +
          ∫ x in Ω, rampPos (M n) (symmTruncEReal (k n) (u x)) *
            ⟪pLaplaceVec p (gradTrunc (k n) x), gradient ψ x⟫_ℝ ∂volume := by
        rw [← integral_add hint1 hint2]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hxΩ
        rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ, inner_add_right, inner_smul_right,
          inner_smul_right, inner_smul_right, inner_pLaplaceVec_self hp]
        dsimp only [E]; ring
      rw [hLHS_split, hlam_eq] at hteq; linarith
    simp_rw [hstep]
    have hT1 : Tendsto (fun n ↦ ∫ x in Ω, ψ x ∂(lamPos (k n))) atTop (𝓝 (∫ x in Ω, ψ x ∂μs)) :=
      (tendstoNarrowOn_iff.mp hsol.lamPos_narrow ψ hψ_cd.continuous ⟨B, hψ_b⟩).comp
        (tendsto_atTop_mono (fun n ↦ by dsimp only [k, M]; linarith) tendsto_natCast_atTop_atTop)
    have : IsFiniteMeasure (μ₀.restrict Ω) := hsol.μ0_fin
    have hT2 := tendsto_integral_rampPos_sublevel_zero hΩ hsol.u_meas hsol.u_fin_μ0
      hψ_cd.continuous.measurable hB hψ_b
    have hT3 : Tendsto (fun n ↦ ∫ x in Ω, rampPos (M n) (symmTruncEReal (k n) (u x)) *
        ⟪pLaplaceVec p (gradTrunc (k n) x), gradient ψ x⟫_ℝ ∂volume) atTop (𝓝 0) := by
      let F3 : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n x ↦
        rampPos (M n) (symmTruncEReal (k n) (u x)) *
          {y | u y < ((k n : ℝ) : EReal)}.indicator
            (fun x ↦ ⟪pLaplaceVec p (gradU x), gradient ψ x⟫_ℝ) x
      have hrew3 : ∀ n, ∫ x in Ω, rampPos (M n) (symmTruncEReal (k n) (u x)) *
          ⟪pLaplaceVec p (gradTrunc (k n) x), gradient ψ x⟫_ℝ ∂volume =
          ∫ x in Ω, F3 n x ∂volume := fun n ↦ by
        refine integral_congr_ae ?_
        filter_upwards [hsol.gradTrunc_ae_lt (k n) (hk_pos n)] with x hgx
        dsimp only [F3]; rw [hgx]
        by_cases hx : u x < ((k n : ℝ) : EReal)
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, indicator_of_mem hx]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, indicator_of_notMem hx, pLaplaceVec_zero,
            inner_zero_left, mul_zero]
      simp_rw [hrew3]
      have hF3_m : ∀ n, AEStronglyMeasurable (F3 n) (volume.restrict Ω) := fun n ↦
        ((((hrp n).1.continuous.comp (continuous_symmTruncEReal (hk_pos n).le)).measurable.comp
          hsol.u_meas).aestronglyMeasurable).mul
          ((hsol.pLaplace_int.aestronglyMeasurable.inner
            (hψ_cd.continuous_gradient one_ne_zero).aestronglyMeasurable).indicator
            (measurableSet_lt hsol.u_meas measurable_const))
      have hlim3 := tendsto_integral_of_dominated_convergence (F := F3) (f := fun _ ↦ (0 : ℝ))
        (fun x ↦ ‖pLaplaceVec p (gradU x)‖ * G) hF3_m (hsol.pLaplace_int.norm.mul_const G)
        (fun n ↦ Eventually.of_forall fun x ↦ by
          dsimp only [F3]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((hrp n).2.1 _).1]
          refine (mul_le_of_le_one_left (abs_nonneg _) ((hrp n).2.1 _).2).trans ?_
          by_cases hx : u x < ((k n : ℝ) : EReal)
          · rw [indicator_of_mem hx]
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (hψ_g x) (norm_nonneg _))
          · rw [indicator_of_notMem hx, abs_zero]; positivity)
        ((tendsto_rampPos_trunc_zero_ae hsol.u_fin_vol).mono fun x hx ↦
          tendsto_const_nhds.congr' (hx.mono fun n hn ↦ by
            dsimp only [F3, M, k]; rw [hn, zero_mul]))
      simpa only [integral_zero] using hlim3
    simpa only [add_zero, sub_zero] using (hT1.add hT2).sub hT3
  exact ⟨hw_wdg, hw_abs, hw_ae_le, hw_tend, hE_nn, hE_int, hweak, hEn_narrow⟩

/-- Recovers the divergence representation `HasDivergenceRepOn p Ω μ₀ fμ gμ` and singular
concentration `IsPCapConcentratedOn p Ω μs` for the diffuse and singular measures carried by a
`CleanRenormalizedSol` of a renormalized $p$-Laplace solution `hu`. -/
theorem cleanRenormalizedSol_capacity_data {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ μ₀ μs : Measure (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → EReal}
    {gradU : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {gradTrunc : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {lamPos : ℝ → Measure (EuclideanSpace ℝ (Fin N))}
    (hsol : CleanRenormalizedSol p Ω μ μ₀ μs u gradU gradTrunc lamPos)
    (hu : IsRenormalizedPLaplaceSol p Ω μ u) :
    ∃ (fμ : EuclideanSpace ℝ (Fin N) → ℝ)
      (gμ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      HasDivergenceRepOn p Ω μ₀ fμ gμ ∧ IsPCapConcentratedOn p Ω μs := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  rcases isRenormalizedPLaplaceSol_iff.mp hu with ⟨μ₀', μs', fμ, gμ, hdecomp', hsigned'⟩
  rcases isCapacityDecomp_iff.mp hdecomp' with
    ⟨hμ_split', hμ₀'_fin, hμs'_fin, hμ₀'_diff, hrep', hμs'_conc⟩
  let M : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let k : ℕ → ℝ := fun n ↦ 2 * M n + 1
  have hM : ∀ n, 0 < M n := fun n ↦ by dsimp only [M]; positivity
  have hk : ∀ n, 0 < k n := fun n ↦ by dsimp only [k]; linarith [hM n]
  obtain ⟨Crp, hCrp_pos, hCrp⟩ := exists_deriv_rampPos_bound
  have hC1_eq : ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 ψ →
      ∀ B G : ℝ, 0 ≤ B → 0 ≤ G → (∀ x, |ψ x| ≤ B) → (∀ x, ‖gradient ψ x‖ ≤ G) →
      ∫ x in Ω, ψ x ∂μs = ∫ x in Ω, ψ x ∂μs' := fun ψ hψ_cd B G hB hG hψ_b hψ_g ↦ by
    have hstep : ∀ n, (∫ x in Ω, ψ x ∂(lamPos (k n))) +
        (∫ x in {y | y ∈ Ω ∧ u y < ((k n : ℝ) : EReal)},
          rampPos (M n) (symmTruncEReal (k n) (u x)) * ψ x ∂μ₀) =
        (∫ x in Ω, ψ x ∂(renormLamPos hsigned' (k n))) +
        (∫ x in {y | y ∈ Ω ∧ u y < ((k n : ℝ) : EReal)},
          rampPos (M n) (symmTruncEReal (k n) (u x)) * ψ x ∂μ₀') := fun n ↦ by
      have hrp := rampPos_props (hM n)
      have hcomp := (hsol.gradTrunc_wdg (k n) (hk n)).comp_contDiff_zero hp1 hΩ
        hrp.1 (rampPos_zero (hM n)) (div_nonneg hCrp_pos.le (hM n).le) fun t ↦ by
          rw [abs_of_nonneg (hCrp (hM n) t).1]; exact (hCrp (hM n) t).2.1
      have hmul := hcomp.mul_contDiff_bounded hp1 hΩ hψ_cd hB hG hψ_b hψ_g
      let gψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := Ω.indicator fun x ↦
        ψ x • Ω.indicator (fun x ↦ deriv (rampPos (M n)) (symmTruncEReal (k n) (u x)) •
          gradTrunc (k n) x) x + rampPos (M n) (symmTruncEReal (k n) (u x)) • gradient ψ x
      have hbdd : ∃ M' : ℝ, ∀ x, |rampPos (M n) (symmTruncEReal (k n) (u x)) * ψ x| ≤ M' :=
        ⟨B, fun x ↦ by
          rw [abs_mul, abs_of_nonneg (hrp.2.1 _).1]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hrp.2.1 _).2).trans (hψ_b x)⟩
      have h1 := hsol.trunc_eq (k n) (hk n) _ gψ hmul hbdd
      have h2 := renorm_eq_of_isSignedRenormalizedPLaplaceSol hsigned' (hk n) hmul hbdd
      simp only [Measure.restrict_zero, integral_zero_measure, sub_zero] at h2
      have hgt_eq : gradTrunc (k n) =ᵐ[volume.restrict Ω] renormGradTrunc hsigned' (k n) :=
        (ae_eq_of_ae_eq hp1 hΩ hΩb (hsol.gradTrunc_wdg (k n) (hk n))
          (hasWeakDirichletGrad_renormGradTrunc hsigned' (hk n)) EventuallyEq.rfl).1
      have hLHS : ∫ x in Ω, ⟪pLaplaceVec p (gradTrunc (k n) x), gψ x⟫_ℝ ∂volume =
          ∫ x in {y | y ∈ Ω ∧ ((-k n : ℝ) : EReal) < u y ∧ u y < ((k n : ℝ) : EReal)},
            ⟪pLaplaceVec p (renormGradU hsigned' x), gψ x⟫_ℝ ∂volume := by
        set Ak := {y | y ∈ Ω ∧ ((-k n : ℝ) : EReal) < u y ∧ u y < ((k n : ℝ) : EReal)}
        have hAkm : MeasurableSet Ak := hΩ.measurableSet.inter
          ((measurableSet_lt measurable_const hsol.u_meas).inter
            (measurableSet_lt hsol.u_meas measurable_const))
        rw [← Measure.restrict_restrict_of_subset (fun _ (h : _ ∈ Ak) ↦ h.1),
          ← integral_indicator hAkm]
        refine integral_congr_ae ?_
        filter_upwards [hgt_eq, gradTrunc_ae_strict hsigned' hp1 hΩ hΩb (hk n),
          ae_restrict_mem hΩ.measurableSet] with x hgx hst hxΩ
        rw [hgx, hst]
        by_cases hxA : x ∈ Ak
        · rw [indicator_of_mem hxA, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hxA.2.1, hxA.2.2⟩ h]
        · have hnot : ¬(((-k n : ℝ) : EReal) < u x ∧ u x < ((k n : ℝ) : EReal)) :=
            fun h ↦ hxA ⟨hxΩ, h.1, h.2⟩
          rw [indicator_of_notMem hxA, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
            pLaplaceVec_zero, inner_zero_left]
      have hlamN0 : ∫ x in Ω,
          rampPos (M n) (symmTruncEReal (k n) (u x)) * ψ x
            ∂(renormLamNeg hsigned' (k n)) = 0 := by
        have hnn := hsol.u_nonneg (renormLamNeg hsigned' (k n))
          (isFiniteMeasure_renormLamNeg hsigned' (hk n))
          (isPCapDiffuseOn_renormLamNeg hsigned' (hk n))
        have hsupp : ∀ᵐ x ∂((renormLamNeg hsigned' (k n)).restrict Ω),
            x ∈ Ω ∧ u x = ((-k n : ℝ) : EReal) :=
          ae_restrict_of_ae (ae_iff.mpr (concentrated_renormLamNeg hsigned' (hk n)))
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hnn, hsupp] with x hge ⟨_, hux⟩
        rw [hux] at hge
        have : (0 : ℝ) ≤ -k n := EReal.coe_le_coe_iff.mp hge
        linarith [hk n]
      have hlam_eq : ∀ (τ : Measure (EuclideanSpace ℝ (Fin N))),
          τ {x | x ∈ Ω ∧ u x = ((k n : ℝ) : EReal)}ᶜ = 0 →
          ∫ x in Ω, rampPos (M n) (symmTruncEReal (k n) (u x)) * ψ x ∂τ =
            ∫ x in Ω, ψ x ∂τ := fun τ hτs ↦ by
        refine integral_congr_ae ((ae_restrict_of_ae (ae_iff.mpr hτs)).mono fun x ⟨_, hux⟩ ↦ ?_)
        have htk : symmTruncEReal (k n) (u x) = k n := by
          rw [hux, symmTruncEReal_coe, symmTrunc_def, min_self, max_eq_right (by linarith [hk n])]
        dsimp only; rw [htk, hrp.2.2.2.1 (k n) (by dsimp only [k]; linarith), one_mul]
      have hμ₀'_eq : ∫ x in {y | y ∈ Ω ∧ ((-k n : ℝ) : EReal) < u y ∧ u y < ((k n : ℝ) : EReal)},
          rampPos (M n) (symmTruncEReal (k n) (u x)) * ψ x ∂μ₀' =
          ∫ x in {y | y ∈ Ω ∧ u y < ((k n : ℝ) : EReal)},
            rampPos (M n) (symmTruncEReal (k n) (u x)) * ψ x ∂μ₀' := by
        set A := {y | y ∈ Ω ∧ ((-k n : ℝ) : EReal) < u y ∧ u y < ((k n : ℝ) : EReal)}
        set B' := {y | y ∈ Ω ∧ u y < ((k n : ℝ) : EReal)}
        have hAm : MeasurableSet A := hΩ.measurableSet.inter
          ((measurableSet_lt measurable_const hsol.u_meas).inter
            (measurableSet_lt hsol.u_meas measurable_const))
        have hBm : MeasurableSet B' :=
          hΩ.measurableSet.inter (measurableSet_lt hsol.u_meas measurable_const)
        rw [← Measure.restrict_restrict_of_subset (fun _ (h : _ ∈ A) ↦ h.1),
          ← integral_indicator hAm,
          ← Measure.restrict_restrict_of_subset (fun _ (h : _ ∈ B') ↦ h.1),
          ← integral_indicator hBm]
        refine integral_congr_ae ?_
        filter_upwards [hsol.u_nonneg μ₀' hμ₀'_fin hμ₀'_diff, ae_restrict_mem hΩ.measurableSet]
          with x hux hxΩ
        have hgt : ((-k n : ℝ) : EReal) < u x :=
          lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith [hk n])) hux
        by_cases hlt : u x < ((k n : ℝ) : EReal)
        · have hxA : x ∈ A := ⟨hxΩ, hgt, hlt⟩
          have hxB : x ∈ B' := ⟨hxΩ, hlt⟩
          rw [indicator_of_mem hxA, indicator_of_mem hxB]
        · have hxA : x ∉ A := fun h ↦ hlt h.2.2
          have hxB : x ∉ B' := fun h ↦ hlt h.2
          rw [indicator_of_notMem hxA, indicator_of_notMem hxB]
      rw [hlam_eq (lamPos (k n)) (hsol.lamPos_supp (k n) (hk n))] at h1
      rw [hlam_eq (renormLamPos hsigned' (k n)) (concentrated_renormLamPos hsigned' (hk n)),
        hlamN0, add_zero, hμ₀'_eq] at h2
      linarith
    have hk_tend : Tendsto k atTop atTop :=
      tendsto_atTop_mono (fun n ↦ by dsimp only [k, M]; linarith) tendsto_natCast_atTop_atTop
    have hL1 : Tendsto (fun n ↦ ∫ x in Ω, ψ x ∂(lamPos (k n))) atTop (𝓝 (∫ x in Ω, ψ x ∂μs)) :=
      (tendstoNarrowOn_iff.mp hsol.lamPos_narrow ψ hψ_cd.continuous ⟨B, hψ_b⟩).comp hk_tend
    have hR1 : Tendsto (fun n ↦ ∫ x in Ω, ψ x ∂(renormLamPos hsigned' (k n))) atTop
        (𝓝 (∫ x in Ω, ψ x ∂μs')) :=
      (tendstoNarrowOn_iff.mp (tendstoNarrowOn_renormLamPos hsigned') ψ
        hψ_cd.continuous ⟨B, hψ_b⟩).comp hk_tend
    have hL2 := @tendsto_integral_rampPos_sublevel_zero _ Ω hΩ μ₀ hsol.μ0_fin u hsol.u_meas
      hsol.u_fin_μ0 ψ hψ_cd.continuous.measurable B hB hψ_b
    have : IsFiniteMeasure (μ₀'.restrict Ω) := hμ₀'_fin
    have hR2 := @tendsto_integral_rampPos_sublevel_zero _ Ω hΩ μ₀' hμ₀'_fin u hsol.u_meas
      (ae_ne_bot_and_top hsigned' hp1 hΩ hΩb hμ₀'_diff)
      ψ hψ_cd.continuous.measurable B hB hψ_b
    have hL_lim : Tendsto (fun n ↦ (∫ x in Ω, ψ x ∂(lamPos (k n))) +
        ∫ x in {y | y ∈ Ω ∧ u y < ((k n : ℝ) : EReal)},
          rampPos (M n) (symmTruncEReal (k n) (u x)) * ψ x ∂μ₀) atTop
        (𝓝 (∫ x in Ω, ψ x ∂μs)) := by
      simpa only [add_zero] using hL1.add hL2
    have hR_lim : Tendsto (fun n ↦ (∫ x in Ω, ψ x ∂(renormLamPos hsigned' (k n))) +
        ∫ x in {y | y ∈ Ω ∧ u y < ((k n : ℝ) : EReal)},
          rampPos (M n) (symmTruncEReal (k n) (u x)) * ψ x ∂μ₀') atTop
        (𝓝 (∫ x in Ω, ψ x ∂μs')) := by
      simpa only [add_zero] using hR1.add hR2
    exact tendsto_nhds_unique hL_lim (hR_lim.congr fun n ↦ (hstep n).symm)
  have hnarrow_const : TendstoNarrowOn Ω atTop (fun _ : ℕ ↦ μs) μs' :=
    tendstoNarrowOn_of_C1_bounded hΩ hΩb (fun _ ↦ hsol.μs_fin) hμs'_fin
      fun ψ hψ B G hB hG hψ_b hψ_g ↦ by
        rw [hC1_eq ψ hψ B G hB hG hψ_b hψ_g]; exact tendsto_const_nhds
  have hμs_eq : μs.restrict Ω = μs'.restrict Ω := by
    have : IsFiniteMeasure (μs.restrict Ω) := hsol.μs_fin
    have : IsFiniteMeasure (μs'.restrict Ω) := hμs'_fin
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
    have hlim := tendstoNarrowOn_iff.mp hnarrow_const f f.continuous ⟨‖f‖, fun x ↦ by
      simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x⟩
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  have hμs_conc : IsPCapConcentratedOn p Ω μs := by
    rcases isPCapConcentratedOn_iff.mp hμs'_conc with ⟨E, hEm, hEΩ, hEc, hE0⟩
    refine isPCapConcentratedOn_iff.mpr ⟨E, hEm, hEΩ, hEc, ?_⟩
    have heq : (μs.restrict Ω) (Ω \ E) = (μs'.restrict Ω) (Ω \ E) :=
      congrArg (fun τ ↦ τ (Ω \ E)) hμs_eq
    rw [Measure.restrict_apply (hΩ.measurableSet.diff hEm),
      Measure.restrict_apply (hΩ.measurableSet.diff hEm),
      inter_eq_left.mpr sdiff_subset] at heq
    exact heq.trans hE0
  have hμ₀_eq : μ₀.restrict Ω = μ₀'.restrict Ω :=
    (isPCapDiffuse_concentrated_restrict_unique hp0 hsol.μ_decomp hμ_split'
      hsol.μ0_diff hμ₀'_diff hμs_conc hμs'_conc).1
  have hrep_μ₀ : HasDivergenceRepOn p Ω μ₀ fμ gμ := by
    refine hasDivergenceRepOn_iff.mpr ⟨(hasDivergenceRepOn_iff.mp hrep').1,
      (hasDivergenceRepOn_iff.mp hrep').2.1, fun φ hφ1 hφ2 hφ3 ↦ ?_⟩
    rw [hμ₀_eq]; exact (hasDivergenceRepOn_iff.mp hrep').2.2 φ hφ1 hφ2 hφ3
  exact ⟨fμ, gμ, hrep_μ₀, hμs_conc⟩

end TruncationMeasure

end TauCeti.PDE
