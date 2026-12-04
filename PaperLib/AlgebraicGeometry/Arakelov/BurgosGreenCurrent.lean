module

public import PaperLib.AlgebraicGeometry.Arakelov.BurgosGreen.LogLogGrowth
public import PaperLib.AlgebraicGeometry.Arakelov.BurgosGreen.PoincareLogForm
public import PaperLib.AlgebraicGeometry.Arakelov.BurgosGreen.BoundaryStokesResidue
public import PaperLib.AlgebraicGeometry.Arakelov.BurgosGreen.BurgosDolbeaultComplex
public import PaperLib.AlgebraicGeometry.Arakelov.BurgosGreen.GreenPairCalculus
public import PaperLib.AlgebraicGeometry.Arakelov.BurgosGreen.HyperbolicCuspGreen

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pre-Log-Log Differential Algebras and Burgos Green Currents
Synthesizes the analytic, Dolbeault–Bott–Chern, current-theoretic, and modular-curve layers of
J. I. Burgos Gil, J. Kramer, and U. Kühn (2007), *J. Inst. Math. Jussieu* **6**, 1–172,
G. Freixas i Montplet (2009), *Ann. Sci. Éc. Norm. Supér.* (4) **42**, 335–369, H. Gillet and
C. Soulé (1990), *Publ. Math. Inst. Hautes Études Sci.* **72**, 93–174, and D. Mumford (1977),
*Invent. Math.* **42**, 239–272.
-/
@[expose] public section
namespace AlgebraicGeometry.Arakelov.BurgosGreenCurrent
open Filter MeasureTheory Set
open scoped Topology
open AlgebraicGeometry.Arakelov.BurgosGreen
universe u₁ u₂
/-! ### Part 1: Canonical Radial Cutoff Unification & Iterated-Logarithmic Dictionary -/
/-- Unification of `llThreshold` across the analytic and hyperbolic-collar leaves. -/
theorem llThreshold_eq_cuspCutoffRadius :
    LogLogGrowth.llThreshold = BoundaryStokesResidue.cuspCutoffRadius := rfl
theorem llThreshold_eq_iteratedExpRadius :
    LogLogGrowth.llThreshold = PoincareLogForm.iteratedExpRadius := rfl
theorem llThreshold_eq_preLogLogCollarRadius :
    LogLogGrowth.llThreshold = HyperbolicCuspGreen.preLogLogCollarRadius := rfl
/-- Four-way collar cutoff unification and strict radial hierarchy `e^{-2π} < e^{-e} < e^{-1}`. -/
theorem canonical_collar_cutoff_chain :
    LogLogGrowth.llThreshold = BoundaryStokesResidue.cuspCutoffRadius ∧
      LogLogGrowth.llThreshold = PoincareLogForm.iteratedExpRadius ∧
      LogLogGrowth.llThreshold = HyperbolicCuspGreen.preLogLogCollarRadius ∧
      PoincareLogForm.cuspRadiusTwoPi < LogLogGrowth.llThreshold ∧
      LogLogGrowth.llThreshold < PoincareLogForm.unitLogRadius ∧
      LogLogGrowth.secondLevelRadius < LogLogGrowth.llThreshold :=
  ⟨rfl, rfl, rfl, PoincareLogForm.cuspRadiusTwoPi_lt_iteratedExpRadius,
    PoincareLogForm.iteratedExpRadius_lt_unitLogRadius,
    LogLogGrowth.secondLevelRadius_lt_llThreshold⟩
/-- Exact dictionary of iterated-logarithm weights across analytic leaves. -/
theorem iterated_log_weight_dictionary (N : ℕ) (r : ℝ) :
    LogLogGrowth.logInvWeight r = BoundaryStokesResidue.invLog r ∧
      LogLogGrowth.logLogInvWeight r = BoundaryStokesResidue.iterLog r ∧
      BoundaryStokesResidue.preLogLogWeight N r =
        PoincareLogForm.preLogLogOneZeroPolarModel N r ∧
      PoincareLogForm.invLogInv r = BoundaryStokesResidue.negIterLogFlux r ∧
      PoincareLogForm.invLogInv r = BoundaryStokesResidue.preLogLogWeight 0 r :=
  ⟨rfl, rfl, rfl, rfl, (BoundaryStokesResidue.preLogLogWeight_zero r).symm⟩
/-- Agreement of `-log(log(1 / r))` and `poincareLogLogPotential` across analytic and hyperbolic
leaves. -/
theorem negLogLogInv_and_poincarePotential_dictionary (r : ℝ) :
    PoincareLogForm.negLogLogInv r = BoundaryStokesResidue.negIterLogPotential r ∧
      PoincareLogForm.negLogLogInv r = -LogLogGrowth.logLogInvWeight r ∧
      PoincareLogForm.poincareLogLogPotential r =
        HyperbolicCuspGreen.logCanonicalHypPotential r := ⟨rfl, rfl, rfl⟩
/-- Decomposition `poincareLogLogPotential r = -logLogInvWeight r - log 2` on `(0, 1)`. -/
theorem poincareLogLogPotential_eq_neg_logLogInvWeight_sub_log_two (r : ℝ) (hr₀ : 0 < r)
    (hr₁ : r < 1) : PoincareLogForm.poincareLogLogPotential r =
      -LogLogGrowth.logLogInvWeight r - Real.log 2 :=
  PoincareLogForm.poincareLogLogPotential_eq_sub_log_two hr₀ hr₁
/-- Four-way dictionary identifying the punctured-disc radial Chern `(1, 1)`-density
`(r (log(1 / r))^2)⁻¹` and borderline exponent-`1` density `(r log(1 / r))⁻¹`. -/
theorem radialCuspChernDensity_dictionary (r : ℝ) :
    HyperbolicCuspGreen.radialCuspChernDensity r = BoundaryStokesResidue.negIterLogLaplacian r ∧
      HyperbolicCuspGreen.radialCuspChernDensity r = PoincareLogForm.preLogLogOneOneModel 0 r ∧
      HyperbolicCuspGreen.radialCuspChernDensity r =
        2 * PoincareLogForm.poincareRadialAreaIntegrand r ∧
      HyperbolicCuspGreen.borderlineLogDensity r = BoundaryStokesResidue.negIterLogDeriv r := by
  refine ⟨rfl, (PoincareLogForm.preLogLogOneOneModel_zero r).symm, ?_, rfl⟩
  rw [PoincareLogForm.poincareRadialAreaIntegrand_eq_half_mul]
  change 1 / (r * Real.log (1 / r) ^ 2) = 2 * (1 / 2 * (1 / (r * Real.log (1 / r) ^ 2)))
  ring
/-- Simultaneous evaluation of iterated-logarithmic weights and potentials at `llThreshold`. -/
theorem collar_normalization_at_llThreshold (N : ℕ) :
    LogLogGrowth.logInvWeight LogLogGrowth.llThreshold = Real.exp 1 ∧
      LogLogGrowth.logLogInvWeight LogLogGrowth.llThreshold = 1 ∧
      BoundaryStokesResidue.preLogLogWeight N LogLogGrowth.llThreshold = (Real.exp 1)⁻¹ ∧
      PoincareLogForm.poincareLogLogPotential LogLogGrowth.llThreshold = -1 - Real.log 2 ∧
      HyperbolicCuspGreen.cuspHeightOfRadius LogLogGrowth.llThreshold =
        HyperbolicCuspGreen.preLogLogCollarHeight := by
  refine ⟨LogLogGrowth.logInvWeight_llThreshold, LogLogGrowth.logLogInvWeight_llThreshold,
    BoundaryStokesResidue.preLogLogWeight_cuspCutoffRadius N, ?_,
    HyperbolicCuspGreen.cuspHeightOfRadius_preLogLogCollarRadius⟩
  rw [poincareLogLogPotential_eq_neg_logLogInvWeight_sub_log_two LogLogGrowth.llThreshold
    LogLogGrowth.llThreshold_pos LogLogGrowth.llThreshold_lt_one,
    LogLogGrowth.logLogInvWeight_llThreshold]

/-! ### Part 2: Unified Pre-Log-Log Differential Current Envelope -/
/-- Unified **pre-log-log radial Green current** on `(0, exp(-exp 1)]`. -/
structure PreLogLogRadialCurrent where
  /-- Iterated-logarithmic polynomial growth order `N`. -/
  order : ℕ
  /-- Radial Green potential `u(r)` on `(0, llThreshold]`. -/
  pot : ℝ → ℝ
  /-- Radial first derivative `u'(r)` on `(0, llThreshold]`. -/
  potDeriv : ℝ → ℝ
  /-- Radial Laplacian divergence `(r * u'(r))'` on `(0, llThreshold]`. -/
  lapDensity : ℝ → ℝ
  /-- Nonnegative pre-log-log bound constant for `pot`. -/
  potConst : ℝ
  /-- Nonnegative pre-log-log bound constant for the radial flux `r * potDeriv`. -/
  fluxConst : ℝ
  /-- Nonnegative pre-log-log bound constant for `lapDensity`. -/
  lapConst : ℝ
  potConst_nonneg : 0 ≤ potConst
  fluxConst_nonneg : 0 ≤ fluxConst
  lapConst_nonneg : 0 ≤ lapConst
  hasDerivAt_pot : ∀ r ∈ Set.Ioc 0 LogLogGrowth.llThreshold, HasDerivAt pot (potDeriv r) r
  hasDerivAt_flux : ∀ r ∈ Set.Ioc 0 LogLogGrowth.llThreshold,
    HasDerivAt (fun s => s * potDeriv s) (lapDensity r) r
  continuousOn_lap : ContinuousOn lapDensity (Set.Ioc 0 LogLogGrowth.llThreshold)
  pot_bound : ∀ r ∈ Set.Ioc 0 LogLogGrowth.llThreshold,
    |pot r| ≤ potConst * LogLogGrowth.logLogInvWeight r ^ order
  deriv_bound : ∀ r ∈ Set.Ioc 0 LogLogGrowth.llThreshold, |potDeriv r| ≤
    fluxConst * LogLogGrowth.logLogInvWeight r ^ order / (r * LogLogGrowth.logInvWeight r)
  lap_bound : ∀ r ∈ Set.Ioc 0 LogLogGrowth.llThreshold,
    |lapDensity r| ≤ lapConst * PoincareLogForm.preLogLogOneOneModel order r
/-- Constant radial current `r ↦ c` of order `0` with vanishing flux and curvature. -/
def constRadialCurrent (c : ℝ) : PreLogLogRadialCurrent :=
  { order := 0, pot := fun _ => c, potDeriv := fun _ => 0, lapDensity := fun _ => 0
    potConst := |c|, fluxConst := 0, lapConst := 0
    potConst_nonneg := abs_nonneg c, fluxConst_nonneg := le_rfl, lapConst_nonneg := le_rfl
    hasDerivAt_pot := fun r _ => hasDerivAt_const r c
    hasDerivAt_flux := fun r _ => by
      rw [show (fun s : ℝ => s * (0 : ℝ)) = fun _ => 0 from funext fun s => mul_zero s]
      exact hasDerivAt_const r 0
    continuousOn_lap := continuousOn_const
    pot_bound := fun _ _ => by simp
    deriv_bound := fun _ _ => by simp
    lap_bound := fun _ _ => by simp }
instance instZeroPreLogLogRadialCurrent : Zero PreLogLogRadialCurrent := ⟨constRadialCurrent 0⟩
instance instInhabitedPreLogLogRadialCurrent : Inhabited PreLogLogRadialCurrent := ⟨0⟩
/-- Real scalar multiplication on `PreLogLogRadialCurrent`. -/
instance instSMulRealPreLogLogRadialCurrent : SMul ℝ PreLogLogRadialCurrent where
  smul c J :=
    { order := J.order, pot := fun r => c * J.pot r, potDeriv := fun r => c * J.potDeriv r
      lapDensity := fun r => c * J.lapDensity r, potConst := |c| * J.potConst
      fluxConst := |c| * J.fluxConst, lapConst := |c| * J.lapConst
      potConst_nonneg := mul_nonneg (abs_nonneg c) J.potConst_nonneg
      fluxConst_nonneg := mul_nonneg (abs_nonneg c) J.fluxConst_nonneg
      lapConst_nonneg := mul_nonneg (abs_nonneg c) J.lapConst_nonneg
      hasDerivAt_pot := fun r hr => (J.hasDerivAt_pot r hr).const_mul c
      hasDerivAt_flux := fun r hr => by
        rw [show (fun s : ℝ => s * (c * J.potDeriv s)) = fun s => c * (s * J.potDeriv s) from
          funext fun _ => by ring]
        exact (J.hasDerivAt_flux r hr).const_mul c
      continuousOn_lap := continuousOn_const.mul J.continuousOn_lap
      pot_bound := fun r hr => by
        rw [abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (J.pot_bound r hr) (abs_nonneg c)
      deriv_bound := fun r hr => by
        rw [abs_mul, mul_assoc, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (J.deriv_bound r hr) (abs_nonneg c)
      lap_bound := fun r hr => by
        rw [abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (J.lap_bound r hr) (abs_nonneg c) }
/-- Constant potential shift `r ↦ c + J.pot r` preserving `potDeriv` and `lapDensity`. -/
def PreLogLogRadialCurrent.addConst (c : ℝ) (J : PreLogLogRadialCurrent) :
    PreLogLogRadialCurrent :=
  { order := J.order, pot := fun r => c + J.pot r, potDeriv := J.potDeriv
    lapDensity := J.lapDensity, potConst := |c| + J.potConst
    fluxConst := J.fluxConst, lapConst := J.lapConst
    potConst_nonneg := add_nonneg (abs_nonneg c) J.potConst_nonneg
    fluxConst_nonneg := J.fluxConst_nonneg, lapConst_nonneg := J.lapConst_nonneg
    hasDerivAt_pot := fun r hr => (J.hasDerivAt_pot r hr).const_add c
    hasDerivAt_flux := J.hasDerivAt_flux, continuousOn_lap := J.continuousOn_lap
    pot_bound := fun r hr => by
      have hpow := one_le_pow₀ (LogLogGrowth.one_le_logLogInvWeight hr.1 hr.2) (n := J.order)
      have hc : |c| ≤ |c| * LogLogGrowth.logLogInvWeight r ^ J.order := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (abs_nonneg c)
      exact (abs_add_le _ _).trans ((add_le_add hc (J.pot_bound r hr)).trans_eq (by ring))
    deriv_bound := J.deriv_bound, lap_bound := J.lap_bound }
@[scoped simp] theorem constRadialCurrent_pot (c r : ℝ) : (constRadialCurrent c).pot r = c := rfl
@[scoped simp] theorem smul_pot (c : ℝ) (J : PreLogLogRadialCurrent) (r : ℝ) :
    (c • J).pot r = c * J.pot r := rfl
@[scoped simp] theorem smul_lapDensity (c : ℝ) (J : PreLogLogRadialCurrent) (r : ℝ) :
    (c • J).lapDensity r = c * J.lapDensity r := rfl
namespace PreLogLogRadialCurrent
/-- Bridge 1 (`LogLogGrowth`): radial profile of bidegree `(J.order, J.order)`. -/
theorem toPreLogLogRadialProfile (J : PreLogLogRadialCurrent) :
    LogLogGrowth.IsPreLogLogRadialProfile LogLogGrowth.llThreshold J.order J.order J.pot :=
  ⟨J.potConst, J.fluxConst, J.potConst_nonneg, J.fluxConst_nonneg,
    fun r hr => ⟨J.pot_bound r hr, J.potDeriv r, J.hasDerivAt_pot r hr, J.deriv_bound r hr⟩⟩
/-- Multi-branch normal-crossing pullback into `logLogSubalgebra` and `logSubalgebra`. -/
theorem hasLogLogGrowth_pullback (J : PreLogLogRadialCurrent) {d r : ℕ} {j : Fin d} (hj : j.1 < r) :
    LogLogGrowth.HasLogLogGrowth d r LogLogGrowth.llThreshold J.order (fun z => (J.pot ‖z j‖ : ℂ)) ∧
      (fun z : Fin d → ℂ => (J.pot ‖z j‖ : ℂ)) ∈ LogLogGrowth.logLogSubalgebra d r le_rfl ∧
      (fun z : Fin d → ℂ => (J.pot ‖z j‖ : ℂ)) ∈ LogLogGrowth.logSubalgebra d r le_rfl := by
  have hll := LogLogGrowth.hasLogLogGrowth_of_isPreLogLogRadialProfile le_rfl hj
    J.toPreLogLogRadialProfile
  have hmem : (fun z : Fin d → ℂ => (J.pot ‖z j‖ : ℂ)) ∈
      LogLogGrowth.logLogSubalgebra d r le_rfl := ⟨J.order, hll⟩
  exact ⟨hll, hmem, LogLogGrowth.logLogSubalgebra_le_logSubalgebra d r le_rfl hmem⟩
/-- Pointwise radial flux bound `|r * J.potDeriv r| ≤ J.fluxConst * preLogLogWeight J.order r`. -/
theorem flux_weight_bound (J : PreLogLogRadialCurrent) {r : ℝ}
    (hr : r ∈ Set.Ioc 0 LogLogGrowth.llThreshold) :
    |r * J.potDeriv r| ≤ J.fluxConst * BoundaryStokesResidue.preLogLogWeight J.order r := by
  have hr_ne : r ≠ 0 := hr.1.ne'
  rw [abs_mul, abs_of_pos hr.1]
  have hmul := mul_le_mul_of_nonneg_left (J.deriv_bound r hr) hr.1.le
  have hcancel : r * (J.fluxConst * LogLogGrowth.logLogInvWeight r ^ J.order /
      (r * LogLogGrowth.logInvWeight r)) =
      J.fluxConst * BoundaryStokesResidue.preLogLogWeight J.order r := by
    change r * (J.fluxConst * LogLogGrowth.logLogInvWeight r ^ J.order /
        (r * LogLogGrowth.logInvWeight r)) =
      J.fluxConst * (LogLogGrowth.logLogInvWeight r ^ J.order / LogLogGrowth.logInvWeight r)
    field_simp [hr_ne]
  rwa [hcancel] at hmul
/-- Bridge 2a (`PoincareLogForm`): `(1, 0)` polar bound and integrability of `r * J.potDeriv r`. -/
theorem hasOneZeroPolarBound_flux (J : PreLogLogRadialCurrent) :
    (∀ r ∈ Set.Ioc 0 LogLogGrowth.llThreshold,
      PoincareLogForm.radialFlux J.pot r = r * J.potDeriv r) ∧
      PoincareLogForm.HasPreLogLogOneZeroPolarBound (fun r => r * J.potDeriv r)
        LogLogGrowth.llThreshold J.fluxConst J.order ∧
      IntegrableOn (fun r => r * J.potDeriv r) (Set.Ioc 0 LogLogGrowth.llThreshold) := by
  have hflux_eq : ∀ r ∈ Set.Ioc 0 LogLogGrowth.llThreshold,
      PoincareLogForm.radialFlux J.pot r = r * J.potDeriv r := fun r hr => by
    change r * deriv J.pot r = r * J.potDeriv r
    rw [(J.hasDerivAt_pot r hr).deriv]
  have hcont : ContinuousOn (fun r => r * J.potDeriv r) (Set.Ioc 0 LogLogGrowth.llThreshold) :=
    fun r hr => (J.hasDerivAt_flux r hr).continuousAt.continuousWithinAt
  have hpolar : PoincareLogForm.HasPreLogLogOneZeroPolarBound (fun r => r * J.potDeriv r)
      LogLogGrowth.llThreshold J.fluxConst J.order :=
    ⟨J.fluxConst_nonneg, hcont.aestronglyMeasurable measurableSet_Ioc,
      fun _ hr => J.flux_weight_bound hr⟩
  exact ⟨hflux_eq, hpolar, (PoincareLogForm.integrableOn_of_hasPreLogLogOneZeroPolarBound
    PoincareLogForm.iteratedExpRadius_lt_unitLogRadius.le hpolar).2⟩
/-- Bridge 2b (`PoincareLogForm`): `(1, 1)` integrability and factorial $L^1$ bound. -/
theorem integrableOn_and_l1_bound (J : PreLogLogRadialCurrent) :
    PoincareLogForm.HasPreLogLogOneOneRadialBound J.lapDensity
        LogLogGrowth.llThreshold J.lapConst J.order ∧
      IntegrableOn J.lapDensity (Set.Ioc 0 LogLogGrowth.llThreshold) ∧
      ∫ r in Set.Ioc 0 LogLogGrowth.llThreshold, |J.lapDensity r| ≤
        J.lapConst * PoincareLogForm.preLogLogAntideriv J.order LogLogGrowth.llThreshold := by
  have hb : PoincareLogForm.HasPreLogLogOneOneRadialBound J.lapDensity
      LogLogGrowth.llThreshold J.lapConst J.order :=
    ⟨J.lapConst_nonneg, J.continuousOn_lap.aestronglyMeasurable measurableSet_Ioc, J.lap_bound⟩
  have hpos := LogLogGrowth.llThreshold_pos
  have hu := PoincareLogForm.iteratedExpRadius_lt_unitLogRadius.le
  exact ⟨hb, PoincareLogForm.integrableOn_of_hasPreLogLogOneOneRadialBound hpos hu hb,
    PoincareLogForm.setIntegral_abs_le_of_hasPreLogLogOneOneRadialBound hpos hu hb⟩
/-- Associated angularly invariant tangential `1`-form `(2π)⁻¹ J.potDeriv r` of `J`. -/
noncomputable def tangentialForm (J : PreLogLogRadialCurrent) (r _θ : ℝ) : ℝ :=
  J.potDeriv r / (2 * Real.pi)
@[scoped simp] theorem tangentialForm_apply (J : PreLogLogRadialCurrent) (r θ : ℝ) :
    J.tangentialForm r θ = J.potDeriv r / (2 * Real.pi) := rfl
/-- Exact equality `boundaryCircleFlux J.tangentialForm ε = ε * J.potDeriv ε`. -/
theorem boundaryCircleFlux_eq (J : PreLogLogRadialCurrent) (ε : ℝ) :
    BoundaryStokesResidue.boundaryCircleFlux J.tangentialForm ε = ε * J.potDeriv ε := by
  unfold tangentialForm
  rw [BoundaryStokesResidue.boundaryCircleFlux_const_angle]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  field_simp [hpi]
/-- Bridge 3a (`BoundaryStokesResidue`): vanishing circle flux as `ε → 0⁺`. -/
theorem hasPotentialAndTangentialBounds (J : PreLogLogRadialCurrent) :
    BoundaryStokesResidue.HasPreLogLogTangentialBound BoundaryStokesResidue.cuspCutoffRadius
        J.order (J.fluxConst / (2 * Real.pi)) J.tangentialForm ∧
      BoundaryStokesResidue.HasPreLogLogPotentialBound BoundaryStokesResidue.cuspCutoffRadius
        J.order (max J.potConst J.fluxConst) J.pot J.potDeriv ∧
      Tendsto (BoundaryStokesResidue.boundaryCircleFlux J.tangentialForm) (𝓝[>] 0) (𝓝 0) := by
  have htan : BoundaryStokesResidue.HasPreLogLogTangentialBound
      BoundaryStokesResidue.cuspCutoffRadius J.order (J.fluxConst / (2 * Real.pi))
      J.tangentialForm := by
    refine ⟨BoundaryStokesResidue.cuspCutoffRadius_pos, le_rfl,
      div_nonneg J.fluxConst_nonneg (by positivity), fun ε hε _ _ => ?_⟩
    have hpi_pos : 0 < 2 * Real.pi := by positivity
    rw [tangentialForm_apply, abs_div, abs_of_pos hpi_pos]
    exact (div_le_div_of_nonneg_right (J.deriv_bound ε hε) hpi_pos.le).trans_eq (by
      change J.fluxConst * Real.log (Real.log (1 / ε)) ^ J.order /
        (ε * Real.log (1 / ε)) / (2 * Real.pi) = _
      ring)
  have hpot : BoundaryStokesResidue.HasPreLogLogPotentialBound
      BoundaryStokesResidue.cuspCutoffRadius J.order (max J.potConst J.fluxConst)
      J.pot J.potDeriv :=
    ⟨BoundaryStokesResidue.cuspCutoffRadius_pos, le_rfl,
      le_trans J.potConst_nonneg (le_max_left _ _), fun r hr =>
        ⟨(J.pot_bound r hr).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (pow_nonneg (LogLogGrowth.logLogInvWeight_nonneg hr.1 hr.2) J.order)),
          (J.flux_weight_bound hr).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (BoundaryStokesResidue.preLogLogWeight_nonneg J.order hr.1 hr.2))⟩⟩
  exact ⟨htan, hpot, BoundaryStokesResidue.tendsto_boundaryCircleFlux_zero_of_preLogLog htan⟩
/-- Bridge 3b (`[dω] = d[ω]`): improper integration by parts with zero origin Dirac residue. -/
theorem distributional_stokes_identity (J : PreLogLogRadialCurrent) {φ φ' : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Icc 0 LogLogGrowth.llThreshold))
    (hφ : ∀ r ∈ Set.Ioc 0 LogLogGrowth.llThreshold, HasDerivAt φ (φ' r) r)
    (hφ'_cont : ContinuousOn φ' (Set.Icc 0 LogLogGrowth.llThreshold))
    (hφ_outer : φ LogLogGrowth.llThreshold = 0) :
    IntervalIntegrable (fun r => (r * J.potDeriv r) * φ' r)
        MeasureTheory.volume 0 LogLogGrowth.llThreshold ∧
      Tendsto (fun ε => ∫ r in ε..LogLogGrowth.llThreshold, J.lapDensity r * φ r) (𝓝[>] 0)
        (𝓝 (-∫ r in (0 : ℝ)..LogLogGrowth.llThreshold, (r * J.potDeriv r) * φ' r)) := by
  have hst := BoundaryStokesResidue.distributional_stokes_no_origin_residue
    J.hasPotentialAndTangentialBounds.2.1.radialFluxBound
    J.hasDerivAt_flux J.continuousOn_lap hφ_cont hφ hφ'_cont hφ_outer
  exact ⟨hst.1, hst.2.2.1⟩
/-- Bridge 3c: second-order Green reciprocity pairing with vanishing inner cusp Wronskian. -/
theorem green_reciprocity_pairing (J₁ J₂ : PreLogLogRadialCurrent) :
    Tendsto (BoundaryStokesResidue.radialWronskian J₁.pot J₁.potDeriv J₂.pot J₂.potDeriv)
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ε => ∫ r in ε..LogLogGrowth.llThreshold,
          (J₁.lapDensity r * J₂.pot r - J₁.pot r * J₂.lapDensity r)) (𝓝[>] 0)
        (𝓝 (LogLogGrowth.llThreshold *
          (J₁.potDeriv LogLogGrowth.llThreshold * J₂.pot LogLogGrowth.llThreshold -
            J₁.pot LogLogGrowth.llThreshold * J₂.potDeriv LogLogGrowth.llThreshold))) := by
  have hb₁ := J₁.hasPotentialAndTangentialBounds.2.1
  have hb₂ := J₂.hasPotentialAndTangentialBounds.2.1
  exact ⟨BoundaryStokesResidue.tendsto_radialWronskian_zero_of_preLogLog hb₁ hb₂,
    BoundaryStokesResidue.green_reciprocity_no_cusp_defect hb₁ hb₂
      J₁.hasDerivAt_pot J₁.hasDerivAt_flux J₁.continuousOn_lap
      J₂.hasDerivAt_pot J₂.hasDerivAt_flux J₂.continuousOn_lap⟩
end PreLogLogRadialCurrent
lemma continuousOn_collar_log_inv :
    ContinuousOn (fun r : ℝ => Real.log (1 / r)) (Set.Ioc 0 LogLogGrowth.llThreshold) := by
  have hc : ContinuousOn (fun r : ℝ => 1 / r) (Set.Ioc 0 LogLogGrowth.llThreshold) :=
    continuousOn_const.div continuousOn_id fun _ hr => hr.1.ne'
  exact hc.log fun _ hr => one_div_ne_zero hr.1.ne'
lemma continuousOn_collar_inv_r_sq_log :
    ContinuousOn (fun r : ℝ => 1 / (r * Real.log (1 / r) ^ 2))
      (Set.Ioc 0 LogLogGrowth.llThreshold) :=
  continuousOn_const.div (continuousOn_id.mul (continuousOn_collar_log_inv.pow 2)) fun _ hr =>
    mul_ne_zero hr.1.ne' (pow_ne_zero 2 (LogLogGrowth.logInvWeight_pos hr.1 hr.2).ne')
/-- Concrete Producer 1 of `PreLogLogRadialCurrent`: `u₁(r) = -log(log(1 / r))` of order `1`. -/
noncomputable def negIterLogCurrent : PreLogLogRadialCurrent :=
  { order := 1, pot := PoincareLogForm.negLogLogInv
    potDeriv := BoundaryStokesResidue.negIterLogDeriv
    lapDensity := BoundaryStokesResidue.negIterLogLaplacian
    potConst := 1, fluxConst := 1, lapConst := 1
    potConst_nonneg := zero_le_one, fluxConst_nonneg := zero_le_one, lapConst_nonneg := zero_le_one
    hasDerivAt_pot := fun _ hr => BoundaryStokesResidue.hasDerivAt_negIterLogPotential hr
    hasDerivAt_flux := fun _ hr => BoundaryStokesResidue.hasDerivAt_negIterLogFlux hr
    continuousOn_lap := continuousOn_collar_inv_r_sq_log
    pot_bound := fun _ hr =>
      (BoundaryStokesResidue.hasPreLogLogPotentialBound_negIterLog.2.2.2 _ hr).1
    deriv_bound := fun r hr => by
      have hden := mul_pos hr.1 (LogLogGrowth.logInvWeight_pos hr.1 hr.2)
      change |1 / (r * LogLogGrowth.logInvWeight r)| ≤
        1 * LogLogGrowth.logLogInvWeight r ^ 1 / (r * LogLogGrowth.logInvWeight r)
      rw [abs_of_pos (one_div_pos.mpr hden), pow_one, one_mul]
      exact div_le_div_of_nonneg_right (LogLogGrowth.one_le_logLogInvWeight hr.1 hr.2) hden.le
    lap_bound := fun r hr => by
      have hden : 0 < r * Real.log (1 / r) ^ 2 :=
        mul_pos hr.1 (sq_pos_of_pos (LogLogGrowth.logInvWeight_pos hr.1 hr.2))
      change |1 / (r * Real.log (1 / r) ^ 2)| ≤
        1 * (Real.log (Real.log (1 / r)) ^ 1 / (r * Real.log (1 / r) ^ 2))
      rw [abs_of_pos (one_div_pos.mpr hden), pow_one, one_mul]
      exact div_le_div_of_nonneg_right (LogLogGrowth.one_le_logLogInvWeight hr.1 hr.2) hden.le }
/-- Concrete Producer 2 of `PreLogLogRadialCurrent`: the Poincaré–Wolpert cusp Kähler potential
`φ_Poin(r) = -log(2 log(1 / r)) = logCanonicalHypPotential r` of order `1`. -/
noncomputable def poincareCuspCurrent : PreLogLogRadialCurrent :=
  { order := 1, pot := PoincareLogForm.poincareLogLogPotential
    potDeriv := BoundaryStokesResidue.negIterLogDeriv
    lapDensity := BoundaryStokesResidue.negIterLogLaplacian
    potConst := 1 + Real.log 2, fluxConst := 1, lapConst := 1
    potConst_nonneg := add_nonneg zero_le_one (Real.log_nonneg one_le_two)
    fluxConst_nonneg := zero_le_one, lapConst_nonneg := zero_le_one
    hasDerivAt_pot := fun _ hr => PoincareLogForm.hasDerivAt_poincareLogLogPotential hr.1
      (hr.2.trans_lt LogLogGrowth.llThreshold_lt_one)
    hasDerivAt_flux := fun _ hr => BoundaryStokesResidue.hasDerivAt_negIterLogFlux hr
    continuousOn_lap := continuousOn_collar_inv_r_sq_log
    pot_bound := fun _ hr =>
      (HyperbolicCuspGreen.abs_logCanonicalHypPotential_preLogLog_bound hr.1 hr.2).2.trans_eq (by
        change (1 + Real.log 2) * LogLogGrowth.logLogInvWeight _ =
          (1 + Real.log 2) * LogLogGrowth.logLogInvWeight _ ^ 1
        rw [pow_one])
    deriv_bound := negIterLogCurrent.deriv_bound, lap_bound := negIterLogCurrent.lap_bound }
/-- Concrete Producer 3 of `PreLogLogRadialCurrent`: `u₂(r) = (log(log(1 / r)))^2` of order `2`. -/
noncomputable def sqIterLogCurrent : PreLogLogRadialCurrent :=
  { order := 2, pot := BoundaryStokesResidue.sqIterLogPotential
    potDeriv := BoundaryStokesResidue.sqIterLogDeriv
    lapDensity := BoundaryStokesResidue.sqIterLogLaplacian
    potConst := 1, fluxConst := 2, lapConst := 2
    potConst_nonneg := zero_le_one, fluxConst_nonneg := zero_le_two, lapConst_nonneg := zero_le_two
    hasDerivAt_pot := fun _ hr => BoundaryStokesResidue.hasDerivAt_sqIterLogPotential hr
    hasDerivAt_flux := fun _ hr => BoundaryStokesResidue.hasDerivAt_sqIterLogFlux hr
    continuousOn_lap := by
      have hc_l2 := continuousOn_collar_log_inv.log fun _ hr =>
        (LogLogGrowth.logInvWeight_pos hr.1 hr.2).ne'
      exact (continuousOn_const.mul (continuousOn_const.sub hc_l2)).div
        (continuousOn_id.mul (continuousOn_collar_log_inv.pow 2)) fun _ hr =>
          mul_ne_zero hr.1.ne' (pow_ne_zero 2 (LogLogGrowth.logInvWeight_pos hr.1 hr.2).ne')
    pot_bound := fun r _ => by
      change |Real.log (Real.log (1 / r)) ^ 2| ≤ 1 * LogLogGrowth.logLogInvWeight r ^ 2
      rw [one_mul, abs_of_nonneg (sq_nonneg _)]
      rfl
    deriv_bound := fun r hr => by
      have hl2_ge := LogLogGrowth.one_le_logLogInvWeight hr.1 hr.2
      have hden := mul_pos hr.1 (LogLogGrowth.logInvWeight_pos hr.1 hr.2)
      change |-(2 * LogLogGrowth.logLogInvWeight r) / (r * LogLogGrowth.logInvWeight r)| ≤
        2 * LogLogGrowth.logLogInvWeight r ^ 2 / (r * LogLogGrowth.logInvWeight r)
      rw [neg_div, abs_neg, abs_of_pos (div_pos (by positivity) hden)]
      exact div_le_div_of_nonneg_right (by nlinarith) hden.le
    lap_bound := fun r hr => by
      have hl2_ge := LogLogGrowth.one_le_logLogInvWeight hr.1 hr.2
      have hden : 0 < r * Real.log (1 / r) ^ 2 :=
        mul_pos hr.1 (sq_pos_of_pos (LogLogGrowth.logInvWeight_pos hr.1 hr.2))
      change |2 * (1 - LogLogGrowth.logLogInvWeight r) / (r * Real.log (1 / r) ^ 2)| ≤
        2 * (LogLogGrowth.logLogInvWeight r ^ 2 / (r * Real.log (1 / r) ^ 2))
      rw [abs_div, abs_of_nonpos (by linarith), abs_of_pos hden, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith) hden.le }
/-- Explicit cusp mass and non-vanishing Green reciprocity evaluation on the concrete currents. -/
theorem preLogLogRadialCurrent_witnesses_evaluation :
    ∫ r in Set.Ioc 0 LogLogGrowth.llThreshold, poincareCuspCurrent.lapDensity r =
        (Real.exp 1)⁻¹ ∧
      0 < poincareCuspCurrent.lapDensity LogLogGrowth.llThreshold ∧
      Tendsto (fun ε => ∫ r in ε..LogLogGrowth.llThreshold,
          (negIterLogCurrent.lapDensity r * sqIterLogCurrent.pot r -
            negIterLogCurrent.pot r * sqIterLogCurrent.lapDensity r))
        (𝓝[>] 0) (𝓝 (-(Real.exp 1)⁻¹)) ∧ (-(Real.exp 1)⁻¹ : ℝ) ≠ 0 := by
  have hint : ∫ r in Set.Ioc 0 LogLogGrowth.llThreshold, poincareCuspCurrent.lapDensity r =
      (Real.exp 1)⁻¹ := by
    rw [llThreshold_eq_iteratedExpRadius]
    have hset := PoincareLogForm.setIntegral_inv_r_mul_sq_log
      PoincareLogForm.iteratedExpRadius_pos PoincareLogForm.iteratedExpRadius_lt_one
    rw [PoincareLogForm.log_one_div_iteratedExpRadius, one_div] at hset
    exact hset
  have hpos_lap : 0 < poincareCuspCurrent.lapDensity LogLogGrowth.llThreshold :=
    one_div_pos.mpr (mul_pos LogLogGrowth.llThreshold_pos
      (sq_pos_of_pos (LogLogGrowth.logInvWeight_pos LogLogGrowth.llThreshold_pos le_rfl)))
  exact ⟨hint, hpos_lap, BoundaryStokesResidue.green_reciprocity_negIterLog_sqIterLog,
    neg_ne_zero.mpr (inv_ne_zero (Real.exp_pos 1).ne')⟩

/-! ### Part 3: Stokes-Closed Dolbeault Algebras & Bott–Chern Realization of Burgos Green Rings -/
/-- **Stokes-closed Dolbeault algebra** over a commutative `ℝ`-algebra `B`. -/
structure StokesDolbeaultAlgebra (B : Type u₁) (D : Type u₂)
    [CommRing B] [Algebra ℝ B] [Ring D] [Algebra ℝ D] where
  /-- Underlying `ℤ/2ℤ`-graded Deligne–Dolbeault differential algebra on `D`. -/
  dolbeault : BurgosDolbeaultComplex.DeligneDolbeaultAlgebra D
  /-- Algebra homomorphism lifting `B` into `biclosedSubalgebra dolbeault`. -/
  biclosedLift : B →ₐ[ℝ] BurgosDolbeaultComplex.biclosedSubalgebra dolbeault
  /-- Stokes-vanishing trace/integration linear map `D →ₗ[ℝ] B`. -/
  stokesTrace : D →ₗ[ℝ] B
  /-- Closed-form curvature projection `ClosedFormSubspace →ₗ[ℝ] B`. -/
  curvProj : BurgosDolbeaultComplex.ClosedFormSubspace dolbeault.toDeligneDolbeaultComplex →ₗ[ℝ] B
  stokesTrace_dHol : ∀ x : D, stokesTrace (dolbeault.dHol x) = 0
  stokesTrace_dBar : ∀ x : D, stokesTrace (dolbeault.dBar x) = 0
  stokesTrace_mul_biclosed : ∀ (b : B) (x : D),
    stokesTrace (x * (biclosedLift b).1) = stokesTrace x * b
  curvProj_ddbar_mul_biclosed : ∀ (b : B) (g : D),
    curvProj (BurgosDolbeaultComplex.ddbarToClosed dolbeault.toDeligneDolbeaultComplex
      (g * (biclosedLift b).1)) =
      curvProj (BurgosDolbeaultComplex.ddbarToClosed dolbeault.toDeligneDolbeaultComplex g) * b
namespace StokesDolbeaultAlgebra
variable {B : Type u₁} {D : Type u₂} [CommRing B] [Algebra ℝ B] [Ring D] [Algebra ℝ D]
/-- `stokesTrace` vanishes identically on `dolbeaultCoboundary = im ∂ + im ∂̄`. -/
theorem stokesTrace_eq_zero_of_mem_coboundary (S : StokesDolbeaultAlgebra B D) {h : D}
    (hh : h ∈ BurgosDolbeaultComplex.dolbeaultCoboundary S.dolbeault.toDeligneDolbeaultComplex) :
    S.stokesTrace h = 0 := by
  change h ∈ LinearMap.range S.dolbeault.dHol + LinearMap.range S.dolbeault.dBar at hh
  rw [Submodule.add_eq_sup, Submodule.mem_sup] at hh
  rcases hh with ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
  rw [map_add, S.stokesTrace_dHol, S.stokesTrace_dBar, add_zero]
@[scoped simp] theorem stokesTrace_ddbar (S : StokesDolbeaultAlgebra B D) (x : D) :
    S.stokesTrace (BurgosDolbeaultComplex.ddbar S.dolbeault.toDeligneDolbeaultComplex x) = 0 :=
  S.stokesTrace_eq_zero_of_mem_coboundary
    (BurgosDolbeaultComplex.range_dHol_inf_range_dBar_le_dolbeaultCoboundary _
      (BurgosDolbeaultComplex.range_ddbar_le_range_dHol_inf_range_dBar _ ⟨x, rfl⟩))
/-- **Deligne–Burgos Integral Reciprocity** (`∫ g₁ dd^c g₂ = ∫ dd^c g₁ g₂`) for even `g₁ ∈ D`. -/
theorem stokesTrace_mul_ddbar_eq (S : StokesDolbeaultAlgebra B D) {g₁ : D}
    (hg₁ : S.dolbeault.parity g₁ = g₁) (g₂ : D) :
    S.stokesTrace (g₁ * BurgosDolbeaultComplex.ddbar S.dolbeault.toDeligneDolbeaultComplex g₂) =
      S.stokesTrace (BurgosDolbeaultComplex.ddbar S.dolbeault.toDeligneDolbeaultComplex g₁ * g₂) :=
  sub_eq_zero.mp (by
    rw [← map_sub]
    exact S.stokesTrace_eq_zero_of_mem_coboundary
      (BurgosDolbeaultComplex.mul_ddbar_sub_ddbar_mul_mem_dolbeaultCoboundary S.dolbeault hg₁ g₂))
/-- Well-defined Bott–Chern quotient trace `BottChernQuotient →ₗ[ℝ] B`. -/
def bottChernTrace (S : StokesDolbeaultAlgebra B D) :
    BurgosDolbeaultComplex.BottChernQuotient S.dolbeault.toDeligneDolbeaultComplex →ₗ[ℝ] B :=
  (BurgosDolbeaultComplex.dolbeaultCoboundary S.dolbeault.toDeligneDolbeaultComplex).liftQ
    S.stokesTrace fun _ hx => S.stokesTrace_eq_zero_of_mem_coboundary hx
@[scoped simp] theorem bottChernTrace_mk (S : StokesDolbeaultAlgebra B D) (x : D) :
    S.bottChernTrace (BurgosDolbeaultComplex.bottChernMk S.dolbeault.toDeligneDolbeaultComplex x) =
      S.stokesTrace x := rfl
theorem bottChernTrace_mulBiclosedRight (S : StokesDolbeaultAlgebra B D) (b : B)
    (q : BurgosDolbeaultComplex.BottChernQuotient S.dolbeault.toDeligneDolbeaultComplex) :
    S.bottChernTrace (BurgosDolbeaultComplex.mulBiclosedRight S.dolbeault (S.biclosedLift b) q) =
      S.bottChernTrace q * b := by
  obtain ⟨x, rfl⟩ :=
    BurgosDolbeaultComplex.bottChernMk_surjective S.dolbeault.toDeligneDolbeaultComplex q
  rw [BurgosDolbeaultComplex.mulBiclosedRight_bottChernMk, bottChernTrace_mk, bottChernTrace_mk,
    S.stokesTrace_mul_biclosed]
/-- Well-defined Bott–Chern cohomology trace `BottChernCohomology →ₗ[ℝ] B`. -/
def cohomTrace (S : StokesDolbeaultAlgebra B D) :
    BurgosDolbeaultComplex.BottChernCohomology S.dolbeault.toDeligneDolbeaultComplex →ₗ[ℝ] B :=
  (BurgosDolbeaultComplex.ddbarExactSubspace S.dolbeault.toDeligneDolbeaultComplex).liftQ
    (S.stokesTrace.comp
      (BurgosDolbeaultComplex.ClosedFormSubspace S.dolbeault.toDeligneDolbeaultComplex).subtype)
    fun ω hω => by
      rcases (BurgosDolbeaultComplex.mem_ddbarExactSubspace_iff _ ω).mp hω with ⟨x, hx⟩
      change S.stokesTrace ω.1 = 0
      rw [← hx, S.stokesTrace_ddbar]
@[scoped simp] theorem cohomTrace_bottChernClass (S : StokesDolbeaultAlgebra B D)
    (ω : BurgosDolbeaultComplex.ClosedFormSubspace S.dolbeault.toDeligneDolbeaultComplex) :
    S.cohomTrace (BurgosDolbeaultComplex.bottChernClass S.dolbeault.toDeligneDolbeaultComplex ω) =
      S.stokesTrace ω.1 := rfl
@[scoped simp] theorem cohomTrace_burgosDeligneDiff (S : StokesDolbeaultAlgebra B D)
    (q : BurgosDolbeaultComplex.BottChernQuotient S.dolbeault.toDeligneDolbeaultComplex) :
    S.cohomTrace (BurgosDolbeaultComplex.bottChernClass S.dolbeault.toDeligneDolbeaultComplex
      (BurgosDolbeaultComplex.burgosDeligneDiff S.dolbeault.toDeligneDolbeaultComplex q)) = 0 := by
  obtain ⟨x, rfl⟩ :=
    BurgosDolbeaultComplex.bottChernMk_surjective S.dolbeault.toDeligneDolbeaultComplex q
  rw [cohomTrace_bottChernClass, BurgosDolbeaultComplex.burgosDeligneDiff_bottChernMk,
    NegMemClass.coe_neg, map_neg, BurgosDolbeaultComplex.coe_ddbarToClosed_apply,
    S.stokesTrace_ddbar, neg_zero]
/-- Descended curvature map `bottChernCurv : BottChernQuotient →ₗ[ℝ] B`. -/
def bottChernCurv (S : StokesDolbeaultAlgebra B D) :
    BurgosDolbeaultComplex.BottChernQuotient S.dolbeault.toDeligneDolbeaultComplex →ₗ[ℝ] B :=
  S.curvProj.comp (BurgosDolbeaultComplex.ddbarQuot S.dolbeault.toDeligneDolbeaultComplex)
@[scoped simp] theorem bottChernCurv_mk (S : StokesDolbeaultAlgebra B D) (g : D) :
    S.bottChernCurv (BurgosDolbeaultComplex.bottChernMk S.dolbeault.toDeligneDolbeaultComplex g) =
      S.curvProj (BurgosDolbeaultComplex.ddbarToClosed S.dolbeault.toDeligneDolbeaultComplex g) :=
  rfl
theorem bottChernCurv_mulBiclosedRight (S : StokesDolbeaultAlgebra B D) (b : B)
    (q : BurgosDolbeaultComplex.BottChernQuotient S.dolbeault.toDeligneDolbeaultComplex) :
    S.bottChernCurv (BurgosDolbeaultComplex.mulBiclosedRight S.dolbeault (S.biclosedLift b) q) =
      b * S.bottChernCurv q := by
  obtain ⟨g, rfl⟩ :=
    BurgosDolbeaultComplex.bottChernMk_surjective S.dolbeault.toDeligneDolbeaultComplex q
  rw [BurgosDolbeaultComplex.mulBiclosedRight_bottChernMk, bottChernCurv_mk, bottChernCurv_mk,
    S.curvProj_ddbar_mul_biclosed, mul_comm]
/-- Functorial `GreenPairCalculus.BurgosGreenComplex` attached to `S`. -/
abbrev toGreenComplex (_S : StokesDolbeaultAlgebra B D) :
    GreenPairCalculus.BurgosGreenComplex B (B × B) (B × B) B (B × B) :=
  GreenPairCalculus.canonicalGreenComplex B
theorem isStokesBalanced (S : StokesDolbeaultAlgebra B D) :
    GreenPairCalculus.IsStokesBalanced S.toGreenComplex := inferInstance
/-- Canonical `PreLogLogPotentials` module directly on `BottChernQuotient S.dolbeault`. -/
def bottChernPotentials (S : StokesDolbeaultAlgebra B D) :
    GreenPairCalculus.PreLogLogPotentials S.toGreenComplex
      (BurgosDolbeaultComplex.BottChernQuotient S.dolbeault.toDeligneDolbeaultComplex) where
  potToForm := (LinearMap.inr ℝ B B).comp S.bottChernCurv
  potToGreen := (LinearMap.inr ℝ B B).comp S.bottChernCurv
  formPotAct :=
    { toFun := fun ω => BurgosDolbeaultComplex.mulBiclosedRight S.dolbeault (S.biclosedLift ω.2)
      map_add' := fun ω₁ ω₂ => LinearMap.ext fun q => by
        obtain ⟨g, rfl⟩ :=
          BurgosDolbeaultComplex.bottChernMk_surjective S.dolbeault.toDeligneDolbeaultComplex q
        simp only [LinearMap.add_apply, BurgosDolbeaultComplex.mulBiclosedRight_bottChernMk,
          Prod.snd_add, map_add, Subalgebra.coe_add, mul_add]
      map_smul' := fun r ω => LinearMap.ext fun q => by
        obtain ⟨g, rfl⟩ :=
          BurgosDolbeaultComplex.bottChernMk_surjective S.dolbeault.toDeligneDolbeaultComplex q
        simp only [LinearMap.smul_apply, BurgosDolbeaultComplex.mulBiclosedRight_bottChernMk,
          Prod.smul_snd, SetLike.val_smul, RingHom.id_apply, mul_smul_comm, map_smul] }
  formToCur_potToForm _ := rfl
  potToForm_formPotAct ω q := Prod.ext (mul_zero ω.1).symm (S.bottChernCurv_mulBiclosedRight ω.2 q)
  potToGreen_formPotAct ω q := Prod.ext (mul_zero ω.1).symm (S.bottChernCurv_mulBiclosedRight ω.2 q)
/-- Embedding of `ker(burgosDeligneDiff)` into purely archimedean closed `BurgosGreenTriple`s. -/
def kerDeligneToPureArch (S : StokesDolbeaultAlgebra B D) :
    LinearMap.ker (BurgosDolbeaultComplex.burgosDeligneDiff S.dolbeault.toDeligneDolbeaultComplex)
      →ₗ[ℝ] GreenPairCalculus.BurgosGreenTriple S.toGreenComplex where
  toFun α := GreenPairCalculus.pureArch S.toGreenComplex (S.bottChernTrace α.1, 0) rfl
  map_add' α β := GreenPairCalculus.BurgosGreenTriple.ext (add_zero (0 : B)).symm
    (Prod.ext (add_zero (0 : B)).symm (add_zero (0 : B)).symm)
    (Prod.ext (map_add S.bottChernTrace α.1 β.1) (add_zero (0 : B)).symm)
  map_smul' r α := GreenPairCalculus.BurgosGreenTriple.ext (smul_zero r).symm
    (Prod.ext (smul_zero r).symm (smul_zero r).symm)
    (Prod.ext (map_smul S.bottChernTrace r α.1) (smul_zero r).symm)
/-- Compatibility of defect-zero `BurgosGreenPair`s with `repShift` and `BurgosCohomologicalChow`.
-/
theorem principalGreenPair_repShift_equiv (S : StokesDolbeaultAlgebra B D)
    (P : BurgosDolbeaultComplex.BurgosGreenPair S.dolbeault.toDeligneDolbeaultComplex)
    (hdef : BurgosDolbeaultComplex.curvatureDefect S.dolbeault.toDeligneDolbeaultComplex P = 0) :
    ((0 : B), S.curvProj P.1) = (-S.bottChernPotentials.repShift P.2).form ∧
      GreenPairCalculus.toCohomologicalChow S.bottChernPotentials
        (S.bottChernPotentials.repShift P.2) = 0 := by
  rcases (BurgosDolbeaultComplex.exact_principalBurgosPair_curvatureDefect
    S.dolbeault.toDeligneDolbeaultComplex P).mp hdef with ⟨q, rfl⟩
  exact ⟨Prod.ext neg_zero.symm (map_neg S.curvProj _), Ideal.Quotient.eq_zero_iff_mem.mpr ⟨q, rfl⟩⟩
/-- `ℝ`-algebra isomorphism with `BurgosCohomologicalChow (canonicalPotentials B)`. -/
noncomputable def cohomChowEquivCanonical (S : StokesDolbeaultAlgebra B D)
    (hsurj : Function.Surjective S.bottChernCurv) :
    GreenPairCalculus.BurgosCohomologicalChow S.bottChernPotentials ≃ₐ[ℝ]
      GreenPairCalculus.BurgosCohomologicalChow (GreenPairCalculus.canonicalPotentials B) :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ S.bottChernPotentials.repShiftIdeal
      (GreenPairCalculus.toCohomologicalChow (GreenPairCalculus.canonicalPotentials B)) (by
        rintro _ ⟨q, rfl⟩
        exact Ideal.Quotient.eq_zero_iff_mem.mpr ⟨S.bottChernCurv q, rfl⟩))
    (Ideal.Quotient.liftₐ (GreenPairCalculus.canonicalPotentials B).repShiftIdeal
      (GreenPairCalculus.toCohomologicalChow S.bottChernPotentials) (by
        rintro _ ⟨b, rfl⟩
        rcases hsurj b with ⟨q, rfl⟩
        exact Ideal.Quotient.eq_zero_iff_mem.mpr ⟨q, rfl⟩))
    (AlgHom.ext fun x => Quotient.inductionOn x fun _ => rfl)
    (AlgHom.ext fun x => Quotient.inductionOn x fun _ => rfl)
/-- `ℝ`-algebra isomorphism `BurgosCohomologicalChow S.bottChernPotentials ≃ₐ[ℝ] DualNumber B`. -/
noncomputable def cohomChowEquivDualNumber (S : StokesDolbeaultAlgebra B D)
    (hsurj : Function.Surjective S.bottChernCurv) :
    GreenPairCalculus.BurgosCohomologicalChow S.bottChernPotentials ≃ₐ[ℝ] DualNumber B :=
  (S.cohomChowEquivCanonical hsurj).trans (GreenPairCalculus.canonicalCohomChowEquivDualNumber B)
/-- Stokes balance, Gillet–Soulé/Burgos star coincidence, and commutativity for `S`. -/
theorem stokesBalanced_and_star_coincidence (S : StokesDolbeaultAlgebra B D)
    (T₁ T₂ : GreenPairCalculus.BurgosGreenTriple S.toGreenComplex) :
    GreenPairCalculus.stokesDefect S.toGreenComplex T₁.green T₂.green = 0 ∧
      GreenPairCalculus.gilletSouleStar S.toGreenComplex T₂.form T₁.cycle T₁.green T₂.green =
        GreenPairCalculus.burgosSymmStar S.toGreenComplex T₁.form T₂.form T₁.green T₂.green ∧
      T₁ * T₂ = T₂ * T₁ :=
  ⟨GreenPairCalculus.stokesDefect_eq_zero S.toGreenComplex T₁.green T₂.green,
    GreenPairCalculus.starProduct_eq_symmStarProduct T₁ T₂,
    GreenPairCalculus.greenTriple_mul_comm T₁ T₂⟩

end StokesDolbeaultAlgebra
/-! ### Functorial Graded-Endomorphism Lift & Four Unconditional Instantiations -/
/-- General constructor lifting any `BurgosDolbeaultComplex.GradedDolbeaultComplex M` with biclosed
`v₀` and coboundary-vanishing `trProj` to a `StokesDolbeaultAlgebra ℝ (Module.End ℝ M)`. -/
noncomputable def gradedEndStokesAlgebra {M : Type u₂} [AddCommGroup M] [Module ℝ M]
    (G : BurgosDolbeaultComplex.GradedDolbeaultComplex M) (v₀ : M)
    (hvHol : G.dHol v₀ = 0) (hvBar : G.dBar v₀ = 0) (trProj curProj : M →ₗ[ℝ] ℝ)
    (htrHol : ∀ y : M, trProj (G.dHol y) = 0) (htrBar : ∀ y : M, trProj (G.dBar y) = 0) :
    StokesDolbeaultAlgebra ℝ (Module.End ℝ M) where
  dolbeault := BurgosDolbeaultComplex.endDolbeaultAlgebra G
  biclosedLift := Algebra.ofId ℝ
    (BurgosDolbeaultComplex.biclosedSubalgebra (BurgosDolbeaultComplex.endDolbeaultAlgebra G))
  stokesTrace := trProj.comp (LinearMap.applyₗ v₀)
  curvProj := curProj.comp ((LinearMap.applyₗ v₀).comp
    (BurgosDolbeaultComplex.ClosedFormSubspace
      (BurgosDolbeaultComplex.endDolbeaultAlgebra G).toDeligneDolbeaultComplex).subtype)
  stokesTrace_dHol U := by
    have h : ((BurgosDolbeaultComplex.endDolbeaultAlgebra G).dHol U) v₀ = G.dHol (U v₀) := by
      change G.dHol (U v₀) - (BurgosDolbeaultComplex.endParity G U) (G.dHol v₀) = _
      rw [hvHol, map_zero, sub_zero]
    change trProj (((BurgosDolbeaultComplex.endDolbeaultAlgebra G).dHol U) v₀) = 0
    rw [h, htrHol]
  stokesTrace_dBar V := by
    have h : ((BurgosDolbeaultComplex.endDolbeaultAlgebra G).dBar V) v₀ = G.dBar (V v₀) := by
      change G.dBar (V v₀) - (BurgosDolbeaultComplex.endParity G V) (G.dBar v₀) = _
      rw [hvBar, map_zero, sub_zero]
    change trProj (((BurgosDolbeaultComplex.endDolbeaultAlgebra G).dBar V) v₀) = 0
    rw [h, htrBar]
  stokesTrace_mul_biclosed b T := by
    have hb : ((Algebra.ofId ℝ (BurgosDolbeaultComplex.biclosedSubalgebra
        (BurgosDolbeaultComplex.endDolbeaultAlgebra G)) b) : Module.End ℝ M) = b • 1 :=
      Algebra.algebraMap_eq_smul_one b
    rw [hb, mul_smul_comm, mul_one, map_smul, smul_eq_mul, mul_comm]
  curvProj_ddbar_mul_biclosed b g := by
    have hb : ((Algebra.ofId ℝ (BurgosDolbeaultComplex.biclosedSubalgebra
        (BurgosDolbeaultComplex.endDolbeaultAlgebra G)) b) : Module.End ℝ M) = b • 1 :=
      Algebra.algebraMap_eq_smul_one b
    rw [hb, mul_smul_comm, mul_one, map_smul, map_smul, smul_eq_mul, mul_comm]
/-- Evaluation of `ddbar` on `v₀` in `endDolbeaultAlgebra G` when `∂ v₀ = 0` and `∂̄ v₀ = 0`. -/
theorem gradedEnd_ddbar_apply_biclosed {M : Type u₂} [AddCommGroup M] [Module ℝ M]
    (G : BurgosDolbeaultComplex.GradedDolbeaultComplex M) (v₀ : M)
    (hvHol : G.dHol v₀ = 0) (hvBar : G.dBar v₀ = 0) (T : Module.End ℝ M) :
    (BurgosDolbeaultComplex.ddbar
        (BurgosDolbeaultComplex.endDolbeaultAlgebra G).toDeligneDolbeaultComplex T) v₀ =
      (-2 : ℝ) • G.dHol (G.dBar (T v₀)) := by
  have hBar : ((BurgosDolbeaultComplex.endDolbeaultAlgebra G).dBar T) v₀ = G.dBar (T v₀) := by
    change G.dBar (T v₀) - (BurgosDolbeaultComplex.endParity G T) (G.dBar v₀) = _
    rw [hvBar, map_zero, sub_zero]
  have hHol : ((BurgosDolbeaultComplex.endDolbeaultAlgebra G).dHol
      ((BurgosDolbeaultComplex.endDolbeaultAlgebra G).dBar T)) v₀ = G.dHol (G.dBar (T v₀)) := by
    change G.dHol (((BurgosDolbeaultComplex.endDolbeaultAlgebra G).dBar T) v₀) -
      (BurgosDolbeaultComplex.endParity G _) (G.dHol v₀) = _
    rw [hvHol, map_zero, sub_zero, hBar]
  rw [BurgosDolbeaultComplex.ddbar_apply]
  change (-2 : ℝ) • (((BurgosDolbeaultComplex.endDolbeaultAlgebra G).dHol
    ((BurgosDolbeaultComplex.endDolbeaultAlgebra G).dBar T)) v₀) = _
  rw [hHol]
/-- Basis vector `e₃ = (0, 0, 0, 1)` in bidegree `(1, 1)` on `Fin 4 → ℝ`. -/
def lineTopVec : Fin 4 → ℝ := fun i => if i = 3 then 1 else 0
lemma dHol_lineTopVec : BurgosDolbeaultComplex.complexLineDHol lineTopVec = 0 :=
  funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
lemma dBar_lineTopVec : BurgosDolbeaultComplex.complexLineDBar lineTopVec = 0 :=
  funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => neg_zero
/-- Concrete Producer 1 of `StokesDolbeaultAlgebra`: unconditional instantiation on the
16-dimensional graded endomorphism algebra `BurgosDolbeaultComplex.complexLineEndAlgebra`. -/
noncomputable def complexLineStokesAlgebra : StokesDolbeaultAlgebra ℝ (Module.End ℝ (Fin 4 → ℝ)) :=
  gradedEndStokesAlgebra BurgosDolbeaultComplex.complexLineGradedComplex lineTopVec
    dHol_lineTopVec dBar_lineTopVec (LinearMap.proj 0) (LinearMap.proj 3)
    (fun _ => rfl) (fun _ => rfl)
noncomputable instance instInhabitedComplexLineStokesAlgebra :
    Inhabited (StokesDolbeaultAlgebra ℝ (Module.End ℝ (Fin 4 → ℝ))) := ⟨complexLineStokesAlgebra⟩
/-- Non-trivial curvature, Deligne–Burgos trace reciprocity, and `DualNumber ℝ` equivalence for
`complexLineStokesAlgebra`. -/
theorem complexLineStokesAlgebra_nontrivial_and_dualEquiv :
    (∃ q, complexLineStokesAlgebra.bottChernCurv q = -2) ∧
      Function.Surjective complexLineStokesAlgebra.bottChernCurv ∧
      (∃ T : Module.End ℝ (Fin 4 → ℝ), complexLineStokesAlgebra.dolbeault.parity T = T ∧
        complexLineStokesAlgebra.stokesTrace (T * BurgosDolbeaultComplex.ddbar
          complexLineStokesAlgebra.dolbeault.toDeligneDolbeaultComplex T) = -2 ∧
        complexLineStokesAlgebra.stokesTrace (BurgosDolbeaultComplex.ddbar
          complexLineStokesAlgebra.dolbeault.toDeligneDolbeaultComplex T * T) = -2) ∧
      Nonempty (GreenPairCalculus.BurgosCohomologicalChow
        complexLineStokesAlgebra.bottChernPotentials ≃ₐ[ℝ] DualNumber ℝ) := by
  let T₀ : Module.End ℝ (Fin 4 → ℝ) := LinearMap.pi fun i => if i = 0 then LinearMap.proj 3 else 0
  have hT₀_even : complexLineStokesAlgebra.dolbeault.parity T₀ = T₀ :=
    LinearMap.ext fun _ =>
      funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => neg_zero | ⟨2, _⟩ => neg_zero | ⟨3, _⟩ => rfl
  have hdd_vec : (BurgosDolbeaultComplex.ddbar
      complexLineStokesAlgebra.dolbeault.toDeligneDolbeaultComplex T₀) lineTopVec =
      (-2 : ℝ) • lineTopVec := by
    change (BurgosDolbeaultComplex.ddbar
      (BurgosDolbeaultComplex.endDolbeaultAlgebra
        BurgosDolbeaultComplex.complexLineGradedComplex).toDeligneDolbeaultComplex T₀) lineTopVec =
      (-2 : ℝ) • lineTopVec
    rw [gradedEnd_ddbar_apply_biclosed BurgosDolbeaultComplex.complexLineGradedComplex
      lineTopVec dHol_lineTopVec dBar_lineTopVec T₀]
    exact congr_arg ((-2 : ℝ) • ·)
      (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl)
  have hcurv_T₀ : complexLineStokesAlgebra.bottChernCurv (BurgosDolbeaultComplex.bottChernMk
      complexLineStokesAlgebra.dolbeault.toDeligneDolbeaultComplex T₀) = -2 := by
    change (BurgosDolbeaultComplex.ddbar
      complexLineStokesAlgebra.dolbeault.toDeligneDolbeaultComplex T₀) lineTopVec 3 = -2
    rw [hdd_vec]
    norm_num [lineTopVec]
  have hsurj : Function.Surjective complexLineStokesAlgebra.bottChernCurv := fun r => by
    refine ⟨((-2⁻¹ : ℝ) * r) • BurgosDolbeaultComplex.bottChernMk
      complexLineStokesAlgebra.dolbeault.toDeligneDolbeaultComplex T₀, ?_⟩
    rw [map_smul, hcurv_T₀, smul_eq_mul]
    ring
  have htr_T₀ : complexLineStokesAlgebra.stokesTrace (T₀ * BurgosDolbeaultComplex.ddbar
      complexLineStokesAlgebra.dolbeault.toDeligneDolbeaultComplex T₀) = -2 := by
    change T₀ ((BurgosDolbeaultComplex.ddbar
      complexLineStokesAlgebra.dolbeault.toDeligneDolbeaultComplex T₀) lineTopVec) 0 = -2
    rw [hdd_vec, map_smul]
    norm_num [T₀, lineTopVec]
  refine ⟨⟨_, hcurv_T₀⟩, hsurj, ⟨T₀, hT₀_even, htr_T₀, ?_⟩,
    ⟨complexLineStokesAlgebra.cohomChowEquivDualNumber hsurj⟩⟩
  rw [← complexLineStokesAlgebra.stokesTrace_mul_ddbar_eq hT₀_even T₀]
  exact htr_T₀
/-- Biclosed top-degree reference vector in `PolynomialDolbeaultSpace n`. -/
def polyTopVec (n : ℕ) : BurgosDolbeaultComplex.PolynomialDolbeaultSpace n :=
  (1, 0, 0, 0, fun _ _ => 1)
/-- Linear `(0, 0)`-entry Levi–Hessian readout on `PolynomialDolbeaultSpace n`. -/
noncomputable def polyCurvReadout (n : ℕ) :
    BurgosDolbeaultComplex.PolynomialDolbeaultSpace n →ₗ[ℝ] ℝ :=
  { toFun := fun z => if hn : 0 < n then z.2.2.2.2 ⟨0, hn⟩ ⟨0, hn⟩ else 0
    map_add' := fun _ _ => by
      split_ifs
      · rfl
      · exact (add_zero 0).symm
    map_smul' := fun r _ => by
      dsimp only [RingHom.id_apply]
      split_ifs
      · rfl
      · exact (mul_zero r).symm }
/-- Concrete Producer 2 of `StokesDolbeaultAlgebra`: multivariable polynomial Levi–Hessian
endomorphism algebra `BurgosDolbeaultComplex.polynomialEndAlgebra n` in dimension `n ≥ 0`. -/
noncomputable def polynomialStokesAlgebra (n : ℕ) :
    StokesDolbeaultAlgebra ℝ (Module.End ℝ (BurgosDolbeaultComplex.PolynomialDolbeaultSpace n)) :=
  gradedEndStokesAlgebra (BurgosDolbeaultComplex.polynomialGradedComplex n) (polyTopVec n)
    rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl neg_zero))))
    (LinearMap.fst ℝ ℝ _) (polyCurvReadout n) (fun _ => rfl) (fun _ => rfl)
/-- Non-trivial curvature, trace reciprocity, and `DualNumber ℝ` equivalence for
`polynomialStokesAlgebra n` in every positive complex dimension `n ≥ 1`. -/
theorem polynomialStokesAlgebra_nontrivial {n : ℕ} (hn : 0 < n) :
    (∃ q, (polynomialStokesAlgebra n).bottChernCurv q = -2) ∧
      Function.Surjective (polynomialStokesAlgebra n).bottChernCurv ∧
      (∃ g₁ g₂, (polynomialStokesAlgebra n).dolbeault.parity g₁ = g₁ ∧
        (polynomialStokesAlgebra n).stokesTrace (g₁ * BurgosDolbeaultComplex.ddbar
          (polynomialStokesAlgebra n).dolbeault.toDeligneDolbeaultComplex g₂) = -2 ∧
        (polynomialStokesAlgebra n).stokesTrace (BurgosDolbeaultComplex.ddbar
          (polynomialStokesAlgebra n).dolbeault.toDeligneDolbeaultComplex g₁ * g₂) = -2) ∧
      Nonempty (GreenPairCalculus.BurgosCohomologicalChow
        (polynomialStokesAlgebra n).bottChernPotentials ≃ₐ[ℝ] DualNumber ℝ) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let g₁ : Module.End ℝ (BurgosDolbeaultComplex.PolynomialDolbeaultSpace n) :=
    { toFun := fun x => (x.2.2.2.2 i₀ i₀, 0)
      map_add' := fun _ _ => Prod.ext rfl (add_zero 0).symm
      map_smul' := fun r _ => Prod.ext rfl (smul_zero r).symm }
  let g₂ : Module.End ℝ (BurgosDolbeaultComplex.PolynomialDolbeaultSpace n) :=
    { toFun := fun x => (0, x.2.2.2.2, 0)
      map_add' := fun _ _ => Prod.ext (add_zero 0).symm (Prod.ext rfl (add_zero 0).symm)
      map_smul' := fun r _ => Prod.ext (smul_zero r).symm (Prod.ext rfl (smul_zero r).symm) }
  have hg₁_even : (polynomialStokesAlgebra n).dolbeault.parity g₁ = g₁ :=
    LinearMap.ext fun _ => Prod.ext rfl (Prod.ext rfl (Prod.ext neg_zero (Prod.ext neg_zero rfl)))
  have hdd_g₂ : ((BurgosDolbeaultComplex.ddbar
      (polynomialStokesAlgebra n).dolbeault.toDeligneDolbeaultComplex g₂)
      (polyTopVec n)).2.2.2.2 i₀ i₀ = -2 := by
    change ((BurgosDolbeaultComplex.ddbar
      (BurgosDolbeaultComplex.endDolbeaultAlgebra
        (BurgosDolbeaultComplex.polynomialGradedComplex n)).toDeligneDolbeaultComplex g₂)
      (polyTopVec n)).2.2.2.2 i₀ i₀ = -2
    rw [gradedEnd_ddbar_apply_biclosed (BurgosDolbeaultComplex.polynomialGradedComplex n)
      (polyTopVec n) rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl neg_zero)))) g₂]
    change (-2 : ℝ) * 1 = -2
    norm_num
  have hcurv : (polynomialStokesAlgebra n).bottChernCurv (BurgosDolbeaultComplex.bottChernMk
      (polynomialStokesAlgebra n).dolbeault.toDeligneDolbeaultComplex g₂) = -2 := by
    unfold StokesDolbeaultAlgebra.bottChernCurv polynomialStokesAlgebra gradedEndStokesAlgebra
      polyCurvReadout
    change (if h : 0 < n then ((BurgosDolbeaultComplex.ddbar
        (BurgosDolbeaultComplex.endDolbeaultAlgebra
          (BurgosDolbeaultComplex.polynomialGradedComplex n)).toDeligneDolbeaultComplex g₂)
      (polyTopVec n)).2.2.2.2 ⟨0, h⟩ ⟨0, h⟩ else 0) = -2
    simp only [hn, ↓reduceDIte]
    exact hdd_g₂
  have hsurj : Function.Surjective (polynomialStokesAlgebra n).bottChernCurv := fun r => by
    refine ⟨((-2⁻¹ : ℝ) * r) • BurgosDolbeaultComplex.bottChernMk
      (polynomialStokesAlgebra n).dolbeault.toDeligneDolbeaultComplex g₂, ?_⟩
    rw [map_smul, hcurv, smul_eq_mul]
    ring
  have htr : (polynomialStokesAlgebra n).stokesTrace (g₁ * BurgosDolbeaultComplex.ddbar
      (polynomialStokesAlgebra n).dolbeault.toDeligneDolbeaultComplex g₂) = -2 := hdd_g₂
  refine ⟨⟨_, hcurv⟩, hsurj, ⟨g₁, g₂, hg₁_even, htr, ?_⟩,
    ⟨(polynomialStokesAlgebra n).cohomChowEquivDualNumber hsurj⟩⟩
  rw [← (polynomialStokesAlgebra n).stokesTrace_mul_ddbar_eq hg₁_even g₂]
  exact htr
/-- Commutative square-zero Dolbeault carrier `B ⊕ ((B × B) × (B × B))` over `B`. -/
abbrev BidegreeDolbeaultAlg (B : Type u₁) := TrivSqZeroExt B ((B × B) × (B × B))
/-- Graded derivation lift of a `B`-linear map on `(B × B) × (B × B)` to `BidegreeDolbeaultAlg B`.
-/
def bidegLiftDer {B : Type u₁} [CommRing B] [Algebra ℝ B]
    (L : ((B × B) × (B × B)) →ₗ[B] ((B × B) × (B × B))) :
    BidegreeDolbeaultAlg B →ₗ[ℝ] BidegreeDolbeaultAlg B :=
  ((TrivSqZeroExt.inrHom B ((B × B) × (B × B))).comp
    (L.comp (TrivSqZeroExt.sndHom B ((B × B) × (B × B))))).restrictScalars ℝ
/-- `ℤ/2ℤ` grading involution negating the odd Dolbeault sector of `BidegreeDolbeaultAlg B`. -/
def bidegParity (B : Type u₁) [CommRing B] [Algebra ℝ B] :
    BidegreeDolbeaultAlg B →ₗ[ℝ] BidegreeDolbeaultAlg B where
  toFun x := TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr (x.snd.1, -x.snd.2)
  map_add' _ _ := TrivSqZeroExt.ext (by simp) (by simp [add_comm])
  map_smul' _ _ := TrivSqZeroExt.ext (by simp) (by simp)
lemma bidegLiftDer_mul {B : Type u₁} [CommRing B] [Algebra ℝ B]
    (L : ((B × B) × (B × B)) →ₗ[B] ((B × B) × (B × B))) (x y : BidegreeDolbeaultAlg B) :
    bidegLiftDer L (x * y) = bidegLiftDer L x * y + bidegParity B x * bidegLiftDer L y :=
  TrivSqZeroExt.ext (by simp [bidegLiftDer, bidegParity])
    (by simp [bidegLiftDer, bidegParity, add_comm])
/-- Holomorphic differential action `((u, w), (α, β)) ↦ ((0, β), (u, 0))` over `B`. -/
def bidegHolMap (B : Type u₁) [CommRing B] : ((B × B) × (B × B)) →ₗ[B] ((B × B) × (B × B)) :=
  { toFun := fun m => ((0, m.2.2), (m.1.1, 0)), map_add' := fun _ _ => by simp
    map_smul' := fun _ _ => by simp }
/-- Antiholomorphic differential action `((u, w), (α, β)) ↦ ((0, -α), (0, u))` over `B`. -/
def bidegBarMap (B : Type u₁) [CommRing B] : ((B × B) × (B × B)) →ₗ[B] ((B × B) × (B × B)) :=
  { toFun := fun m => ((0, -m.2.1), (0, m.1.1))
    map_add' := fun _ _ => Prod.ext (Prod.ext (by simp) (by simp [add_comm])) (by simp)
    map_smul' := fun _ _ => by simp }
/-- Functorial commutative `DeligneDolbeaultAlgebra` on `BidegreeDolbeaultAlg B`. -/
noncomputable def bidegreeDolbeaultAlgebra (B : Type u₁) [CommRing B] [Algebra ℝ B] :
    BurgosDolbeaultComplex.DeligneDolbeaultAlgebra (BidegreeDolbeaultAlg B) :=
  { dHol := bidegLiftDer (bidegHolMap B), dBar := bidegLiftDer (bidegBarMap B)
    dHol_comp_dHol := LinearMap.ext fun _ => TrivSqZeroExt.ext (by simp [bidegLiftDer])
      (by simp [bidegLiftDer, bidegHolMap])
    dBar_comp_dBar := LinearMap.ext fun _ => TrivSqZeroExt.ext (by simp [bidegLiftDer])
      (by simp [bidegLiftDer, bidegBarMap])
    dHol_comp_dBar_add_dBar_comp_dHol := LinearMap.ext fun _ =>
      TrivSqZeroExt.ext (by simp [bidegLiftDer]) (by simp [bidegLiftDer, bidegHolMap, bidegBarMap])
    parity := bidegParity B
    parity_comp_parity := LinearMap.ext fun _ =>
      TrivSqZeroExt.ext (by simp [bidegParity]) (by simp [bidegParity])
    parity_one := TrivSqZeroExt.ext (by simp [bidegParity]) (by simp [bidegParity])
    parity_mul := fun _ _ => TrivSqZeroExt.ext (by simp [bidegParity])
      (by simp [bidegParity, add_comm])
    dHol_comp_parity := LinearMap.ext fun _ =>
      TrivSqZeroExt.ext (by simp [bidegLiftDer, bidegParity])
        (by simp [bidegLiftDer, bidegParity, bidegHolMap])
    dBar_comp_parity := LinearMap.ext fun _ =>
      TrivSqZeroExt.ext (by simp [bidegLiftDer, bidegParity])
        (by simp [bidegLiftDer, bidegParity, bidegBarMap])
    dHol_mul := bidegLiftDer_mul (bidegHolMap B), dBar_mul := bidegLiftDer_mul (bidegBarMap B) }
/-- Functorial `StokesDolbeaultAlgebra` over any commutative `ℝ`-algebra `B`, whose induced
`toGreenComplex` coincides definitionally with `GreenPairCalculus.canonicalGreenComplex B`. -/
noncomputable def bidegreeStokesAlgebra (B : Type u₁) [CommRing B] [Algebra ℝ B] :
    StokesDolbeaultAlgebra B (BidegreeDolbeaultAlg B) where
  dolbeault := bidegreeDolbeaultAlgebra B
  biclosedLift :=
    { toFun := fun b => ⟨TrivSqZeroExt.inl b,
        ⟨TrivSqZeroExt.ext (by simp [bidegreeDolbeaultAlgebra, bidegLiftDer])
          (by simp [bidegreeDolbeaultAlgebra, bidegLiftDer, bidegHolMap]),
         TrivSqZeroExt.ext (by simp [bidegreeDolbeaultAlgebra, bidegLiftDer])
          (by simp [bidegreeDolbeaultAlgebra, bidegLiftDer, bidegBarMap])⟩⟩
      map_one' := Subtype.ext rfl, map_zero' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext (TrivSqZeroExt.ext rfl (by simp))
      map_add' := fun _ _ => Subtype.ext (TrivSqZeroExt.ext rfl (by simp))
      commutes' := fun _ => Subtype.ext rfl }
  stokesTrace := TrivSqZeroExt.fstHom ℝ B ((B × B) × (B × B))
  curvProj := { toFun := fun ω => ω.1.snd.1.2, map_add' := fun _ _ => rfl,
                map_smul' := fun _ _ => rfl }
  stokesTrace_dHol _ := by simp [bidegreeDolbeaultAlgebra, bidegLiftDer]
  stokesTrace_dBar _ := by simp [bidegreeDolbeaultAlgebra, bidegLiftDer]
  stokesTrace_mul_biclosed _ _ := rfl
  curvProj_ddbar_mul_biclosed b g := by
    change ((BurgosDolbeaultComplex.ddbar (bidegreeDolbeaultAlgebra B).toDeligneDolbeaultComplex
        (g * TrivSqZeroExt.inl b)).snd).1.2 =
      ((BurgosDolbeaultComplex.ddbar (bidegreeDolbeaultAlgebra B).toDeligneDolbeaultComplex
        g).snd).1.2 * b
    simp [BurgosDolbeaultComplex.ddbar_apply, bidegreeDolbeaultAlgebra, bidegLiftDer,
      bidegHolMap, bidegBarMap, mul_comm]
theorem bidegreeStokesAlgebra_curv_surjective (B : Type u₁) [CommRing B] [Algebra ℝ B] :
    Function.Surjective (bidegreeStokesAlgebra B).bottChernCurv := fun b => by
  refine ⟨BurgosDolbeaultComplex.bottChernMk
    (bidegreeStokesAlgebra B).dolbeault.toDeligneDolbeaultComplex
    (TrivSqZeroExt.inr (((-2⁻¹ : ℝ) • b, 0), (0, 0))), ?_⟩
  unfold StokesDolbeaultAlgebra.bottChernCurv bidegreeStokesAlgebra
  change (-2 : ℝ) • ((-2⁻¹ : ℝ) • b) = b
  rw [smul_smul]
  norm_num
/-- Concrete Producer 3 of `StokesDolbeaultAlgebra`: projective Dolbeault–Green algebra over
`TruncatedPolyAlg n = ℝ[X] / (X^(n+1))`. -/
noncomputable def truncatedStokesAlgebra (n : ℕ) :
    StokesDolbeaultAlgebra (GreenPairCalculus.TruncatedPolyAlg n)
      (BidegreeDolbeaultAlg (GreenPairCalculus.TruncatedPolyAlg n)) :=
  bidegreeStokesAlgebra (GreenPairCalculus.TruncatedPolyAlg n)
/-- Concrete ground projective-line Dolbeault–Green algebra (`n = 1`). -/
noncomputable def projectiveLineStokesAlgebra :
    StokesDolbeaultAlgebra (GreenPairCalculus.TruncatedPolyAlg 1)
      (BidegreeDolbeaultAlg (GreenPairCalculus.TruncatedPolyAlg 1)) :=
  truncatedStokesAlgebra 1
/-- Concrete Producer 4 of `StokesDolbeaultAlgebra`: bivariate divisor Dolbeault–Green algebra over
`BivariateDivisorAlg = ℝ[X₁, X₂] / (X₁², X₂²)`. -/
noncomputable def bivariateStokesAlgebra :
    StokesDolbeaultAlgebra GreenPairCalculus.BivariateDivisorAlg
      (BidegreeDolbeaultAlg GreenPairCalculus.BivariateDivisorAlg) :=
  bidegreeStokesAlgebra GreenPairCalculus.BivariateDivisorAlg
/-- Unconditional verification of `truncatedStokesAlgebra n` and `bivariateStokesAlgebra`:
definitional agreement with `truncatedGreenComplex n` and `bivariateGreenComplex`, non-zero
Dolbeault curvature `dd^c ≠ 0`, and projective/Segre arithmetic intersection heights. -/
theorem truncated_and_bivariate_stokesAlgebra_heights (n : ℕ) (c₀ h h₁ h₂ : ℝ)
    (q : BurgosDolbeaultComplex.BottChernQuotient
      (truncatedStokesAlgebra n).dolbeault.toDeligneDolbeaultComplex) :
    (truncatedStokesAlgebra n).toGreenComplex = GreenPairCalculus.truncatedGreenComplex n ∧
      BurgosDolbeaultComplex.ddbar
          (truncatedStokesAlgebra n).dolbeault.toDeligneDolbeaultComplex ≠ 0 ∧
      GreenPairCalculus.truncatedArithHeight n c₀
        (((truncatedStokesAlgebra n).bottChernPotentials.shiftRepresentative
          (GreenPairCalculus.hyperplaneGreenTriple n h 0) q) ^ (n + 1)) = (n + 1 : ℝ) * h ∧
      bivariateStokesAlgebra.toGreenComplex = GreenPairCalculus.bivariateGreenComplex ∧
      BurgosDolbeaultComplex.ddbar
          bivariateStokesAlgebra.dolbeault.toDeligneDolbeaultComplex ≠ 0 ∧
      GreenPairCalculus.bivariateArithHeight ((GreenPairCalculus.bivGreenTriple₁ h₁ 0 +
        GreenPairCalculus.bivGreenTriple₂ h₂ 0) ^ 3) = 6 * (h₁ + h₂) := by
  have hdd_trunc : BurgosDolbeaultComplex.ddbar
      (truncatedStokesAlgebra n).dolbeault.toDeligneDolbeaultComplex ≠ 0 := fun h0 => by
    unfold truncatedStokesAlgebra at h0
    rcases bidegreeStokesAlgebra_curv_surjective
      (GreenPairCalculus.TruncatedPolyAlg n) (GreenPairCalculus.hyperplaneClass n ^ n) with
      ⟨q₀, hq₀⟩
    obtain ⟨x₀, rfl⟩ := BurgosDolbeaultComplex.bottChernMk_surjective _ q₀
    rw [StokesDolbeaultAlgebra.bottChernCurv_mk, show BurgosDolbeaultComplex.ddbarToClosed _ x₀ = 0
      from Subtype.ext (LinearMap.congr_fun h0 x₀), map_zero] at hq₀
    have hint := GreenPairCalculus.topInt_hyperplaneClass_pow n
    rw [← hq₀, map_zero] at hint
    exact zero_ne_one hint
  have hdd_biv : BurgosDolbeaultComplex.ddbar
      bivariateStokesAlgebra.dolbeault.toDeligneDolbeaultComplex ≠ 0 := fun h0 => by
    unfold bivariateStokesAlgebra at h0
    rcases bidegreeStokesAlgebra_curv_surjective GreenPairCalculus.BivariateDivisorAlg
        (GreenPairCalculus.bivDiv₁ * GreenPairCalculus.bivDiv₂) with ⟨q₀, hq₀⟩
    obtain ⟨x₀, rfl⟩ := BurgosDolbeaultComplex.bottChernMk_surjective _ q₀
    rw [StokesDolbeaultAlgebra.bottChernCurv_mk, show BurgosDolbeaultComplex.ddbarToClosed _ x₀ = 0
      from Subtype.ext (LinearMap.congr_fun h0 x₀), map_zero] at hq₀
    exact GreenPairCalculus.bivDiv₁_mul_bivDiv₂_ne_zero_and_ne.1 hq₀.symm
  have hshift_eq : (truncatedStokesAlgebra n).bottChernPotentials.shiftRepresentative
      (GreenPairCalculus.hyperplaneGreenTriple n h 0) q =
      GreenPairCalculus.hyperplaneGreenTriple n h ((truncatedStokesAlgebra n).bottChernCurv q) :=
    GreenPairCalculus.BurgosGreenTriple.ext (add_zero _)
      (Prod.ext (add_zero _) ((add_assoc _ _ _).trans (congrArg _ (zero_add _))))
      (Prod.ext (add_zero _) (zero_add _))
  refine ⟨rfl, hdd_trunc, ?_, rfl, hdd_biv,
    (GreenPairCalculus.bivariateArithHeight_segre_cube h₁ h₂ 0 0).1⟩
  rw [hshift_eq]
  exact GreenPairCalculus.truncatedArithHeight_self_pow n c₀ h _
/-! ### Part 4: Hyperbolic Cusp Burgos Green Currents on Pointed and Modular Curves -/
/-- Upper-half-plane points `τ ∈ ℍ` above `preLogLogCollarHeight = e / (2π)` map into
`PuncturedPolydisc 1 1 llThreshold`, and `i ∈ ℍ` maps to `cuspRadiusTwoPi < llThreshold`. -/
theorem upperHalfCuspCoord_collar_and_ellipticI (τ : UpperHalfPlane)
    (hτ : HyperbolicCuspGreen.preLogLogCollarHeight ≤ τ.im) :
    (fun _ : Fin 1 => HyperbolicCuspGreen.upperHalfCuspCoord τ) ∈
        LogLogGrowth.PuncturedPolydisc 1 1 LogLogGrowth.llThreshold ∧
      ‖HyperbolicCuspGreen.upperHalfCuspCoord UpperHalfPlane.I‖ = PoincareLogForm.cuspRadiusTwoPi ∧
      PoincareLogForm.cuspRadiusTwoPi < LogLogGrowth.llThreshold := by
  have hnorm_pos := (HyperbolicCuspGreen.norm_upperHalfCuspCoord_mem_Ioo τ).1
  have hheight : HyperbolicCuspGreen.preLogLogCollarHeight ≤
      HyperbolicCuspGreen.cuspHeightOfRadius ‖HyperbolicCuspGreen.upperHalfCuspCoord τ‖ := by
    rwa [HyperbolicCuspGreen.cuspHeightOfRadius_norm_upperHalfCuspCoord]
  have hle : ‖HyperbolicCuspGreen.upperHalfCuspCoord τ‖ ≤ LogLogGrowth.llThreshold :=
    (HyperbolicCuspGreen.mem_preLogLogCollar_iff_height_ge hnorm_pos).mpr hheight
  refine ⟨⟨fun _ _ => ⟨hnorm_pos, hle⟩, fun _ _ => hle⟩, ?_,
    PoincareLogForm.cuspRadiusTwoPi_lt_iteratedExpRadius⟩
  rw [HyperbolicCuspGreen.norm_upperHalfCuspCoord_I]
  rfl
/-- Exact bridge between the punctured-disc Lebesgue integral of `poincareRadialAreaIntegrand` on
`(0, r(y₀)]` and the improper upper-half-plane cusp-strip Chern integral on `[y₀, ∞)`. -/
theorem poincare_cusp_area_equals_hyperbolic_strip_limit {y₀ : ℝ} (hy₀ : 0 < y₀) :
    2 * (∫ r in Set.Ioc 0 (HyperbolicCuspGreen.cuspRadiusOfHeight y₀),
        PoincareLogForm.poincareRadialAreaIntegrand r) = 1 / (2 * Real.pi * y₀) ∧
      Tendsto (fun Y => HyperbolicCuspGreen.hyperbolicCuspStripIntegral y₀ Y) atTop
        (𝓝 (2 * ∫ r in Set.Ioc 0 (HyperbolicCuspGreen.cuspRadiusOfHeight y₀),
          PoincareLogForm.poincareRadialAreaIntegrand r)) := by
  have hr₀ := HyperbolicCuspGreen.cuspRadiusOfHeight_pos y₀
  have hr₁ := HyperbolicCuspGreen.cuspRadiusOfHeight_lt_one_of_pos hy₀
  have hlog_ne := (HyperbolicCuspGreen.log_one_div_pos hr₀ hr₁).ne'
  have hlog_eq := (HyperbolicCuspGreen.tendsto_hyperbolicCuspStripIntegral_inv_log_radius hy₀).1
  have harea : 2 * (∫ r in Set.Ioc 0 (HyperbolicCuspGreen.cuspRadiusOfHeight y₀),
      PoincareLogForm.poincareRadialAreaIntegrand r) = 1 / (2 * Real.pi * y₀) := by
    rw [PoincareLogForm.setIntegral_poincareRadialAreaIntegrand hr₀ hr₁, hlog_eq]
    field_simp [hlog_ne]
  refine ⟨harea, ?_⟩
  rw [harea]
  exact HyperbolicCuspGreen.tendsto_hyperbolicCuspStripIntegral hy₀
/-- Regularized pre-log-log cusp Green current `κ_P + 2 φ_hyp(r)` for Wolpert constant `κ_P`. -/
noncomputable def bkkCuspPreLogLogCurrent (κ_P : ℝ) : PreLogLogRadialCurrent :=
  ((2 : ℝ) • poincareCuspCurrent).addConst κ_P
/-- Parameter-free Wolpert pre-log-log cusp Green current (`κ_P = 0`). -/
noncomputable def wolpertPreLogLogCurrent : PreLogLogRadialCurrent := bkkCuspPreLogLogCurrent 0
@[scoped simp] theorem bkkCuspPreLogLogCurrent_pot (κ_P r : ℝ) :
    (bkkCuspPreLogLogCurrent κ_P).pot r =
      κ_P + 2 * HyperbolicCuspGreen.logCanonicalHypPotential r := rfl
@[scoped simp] theorem bkkCuspPreLogLogCurrent_lapDensity (κ_P r : ℝ) :
    (bkkCuspPreLogLogCurrent κ_P).lapDensity r = 2 * poincareCuspCurrent.lapDensity r := rfl
/-- **Burgos–Kramer–Kühn Cusp Green Current Decomposition & Wolpert Constant Extraction**. -/
theorem bkkCuspGreenPotential_decomposition_and_zero_stokes (κ_P : ℝ) :
    (∀ r ∈ Set.Ioo (0 : ℝ) 1, HyperbolicCuspGreen.bkkCuspGreenPotential κ_P r =
        -Real.log (r ^ 2) + (bkkCuspPreLogLogCurrent κ_P).pot r) ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) 1, HyperbolicCuspGreen.wolpertCuspGreenPotential r =
        -Real.log (r ^ 2) + wolpertPreLogLogCurrent.pot r) ∧
      Tendsto (BoundaryStokesResidue.boundaryCircleFlux
        (bkkCuspPreLogLogCurrent κ_P).tangentialForm) (𝓝[>] 0) (𝓝 0) ∧
      ∫ r in Set.Ioc 0 LogLogGrowth.llThreshold,
        (bkkCuspPreLogLogCurrent κ_P).lapDensity r = 2 / Real.exp 1 ∧
      Tendsto (fun r => HyperbolicCuspGreen.bkkCuspGreenPotential κ_P r -
          2 * Real.log (1 / r) + 2 * Real.log (2 * Real.log (1 / r))) (𝓝[>] 0) (𝓝 κ_P) := by
  have hdec : ∀ c : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1, HyperbolicCuspGreen.bkkCuspGreenPotential c r =
      -Real.log (r ^ 2) + (bkkCuspPreLogLogCurrent c).pot r := fun c r hr => by
    rw [HyperbolicCuspGreen.bkkCuspGreenPotential_eq_truncated_add_preLogLog c hr.1 hr.2,
      bkkCuspPreLogLogCurrent_pot]
    change -Real.log (r ^ 2) + c + 2 * HyperbolicCuspGreen.logCanonicalHypPotential r = _
    ring
  have hint : ∫ r in Set.Ioc 0 LogLogGrowth.llThreshold,
      (bkkCuspPreLogLogCurrent κ_P).lapDensity r = 2 / Real.exp 1 := by
    rw [funext (bkkCuspPreLogLogCurrent_lapDensity κ_P), MeasureTheory.integral_const_mul,
      preLogLogRadialCurrent_witnesses_evaluation.1, div_eq_mul_inv]
  have hw_ext := HyperbolicCuspGreen.tendsto_wolpertConstant_extraction κ_P
    (η := fun _ => 0) tendsto_const_nhds
  simp only [add_zero] at hw_ext
  exact ⟨hdec κ_P, hdec 0, (bkkCuspPreLogLogCurrent κ_P).hasPotentialAndTangentialBounds.2.2,
    hint, hw_ext⟩
/-- Curve-level Stokes-balanced Burgos Green triple `(d • H₁, ..., (κ, u))` in
`GreenPairCalculus.truncatedGreenComplex 1`. -/
noncomputable def curveDegreeGreenTriple (d κ : ℝ) (u : GreenPairCalculus.TruncatedPolyAlg 1) :
    GreenPairCalculus.BurgosGreenTriple (GreenPairCalculus.truncatedGreenComplex 1) :=
  GreenPairCalculus.mkCanonicalTriple (d • GreenPairCalculus.hyperplaneClass 1)
    (algebraMap ℝ (GreenPairCalculus.TruncatedPolyAlg 1) κ) u
/-- General intersection and self-intersection height law for `curveDegreeGreenTriple`. -/
theorem curveDegreeGreenTriple_intersection_height (c₀ d₁ κ₁ d₂ κ₂ : ℝ)
    (u₁ u₂ : GreenPairCalculus.TruncatedPolyAlg 1)
    (q : BurgosDolbeaultComplex.BottChernQuotient
      (truncatedStokesAlgebra 1).dolbeault.toDeligneDolbeaultComplex) :
    GreenPairCalculus.truncatedArithHeight 1 c₀
        (curveDegreeGreenTriple d₁ κ₁ u₁ * curveDegreeGreenTriple d₂ κ₂ u₂) = d₁ * κ₂ + d₂ * κ₁ ∧
      GreenPairCalculus.truncatedArithHeight 1 c₀
        (curveDegreeGreenTriple d₁ κ₁ u₁ ^ 2) = 2 * d₁ * κ₁ ∧
      GreenPairCalculus.truncatedArithHeight 1 c₀
        (((truncatedStokesAlgebra 1).bottChernPotentials.shiftRepresentative
          (curveDegreeGreenTriple d₁ κ₁ u₁) q) ^ 2) = 2 * d₁ * κ₁ := by
  have hpair : ∀ (a k₁ b k₂ : ℝ) (v₁ v₂ : GreenPairCalculus.TruncatedPolyAlg 1),
      GreenPairCalculus.truncatedArithHeight 1 c₀
        (curveDegreeGreenTriple a k₁ v₁ * curveDegreeGreenTriple b k₂ v₂) =
        a * k₂ + b * k₁ := fun a k₁ b k₂ v₁ v₂ => by
    unfold curveDegreeGreenTriple
    rw [GreenPairCalculus.mkCanonicalTriple_mul]
    have hcyc : (a • GreenPairCalculus.hyperplaneClass 1) *
        (b • GreenPairCalculus.hyperplaneClass 1) = 0 := by
      rw [smul_mul_smul_comm, ← pow_two (GreenPairCalculus.hyperplaneClass 1),
        GreenPairCalculus.hyperplaneClass_pow_succ 1, smul_zero]
    have hharm : (b • GreenPairCalculus.hyperplaneClass 1) *
          algebraMap ℝ (GreenPairCalculus.TruncatedPolyAlg 1) k₁ +
        (a • GreenPairCalculus.hyperplaneClass 1) *
          algebraMap ℝ (GreenPairCalculus.TruncatedPolyAlg 1) k₂ =
        (a * k₂ + b * k₁) • GreenPairCalculus.hyperplaneClass 1 := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        smul_mul_smul_comm, smul_mul_smul_comm, mul_one, ← add_smul]
      congr 1
      ring
    have hint1 : GreenPairCalculus.topInt 1 (GreenPairCalculus.hyperplaneClass 1) = 1 := by
      simpa using GreenPairCalculus.topInt_hyperplaneClass_pow 1
    change c₀ * GreenPairCalculus.topInt 1
        ((a • GreenPairCalculus.hyperplaneClass 1) * (b • GreenPairCalculus.hyperplaneClass 1)) +
      GreenPairCalculus.topInt 1
        ((b • GreenPairCalculus.hyperplaneClass 1) * algebraMap ℝ _ k₁ +
          (a • GreenPairCalculus.hyperplaneClass 1) * algebraMap ℝ _ k₂) = _
    rw [hcyc, hharm, map_zero, mul_zero, zero_add, map_smul, hint1, smul_eq_mul, mul_one]
  have hsq : ∀ (a k : ℝ) (v : GreenPairCalculus.TruncatedPolyAlg 1),
      GreenPairCalculus.truncatedArithHeight 1 c₀ (curveDegreeGreenTriple a k v ^ 2) =
        2 * a * k := fun a k v => by
    rw [pow_two (curveDegreeGreenTriple a k v), hpair a k a k v v]
    ring
  have hshift : (truncatedStokesAlgebra 1).bottChernPotentials.shiftRepresentative
      (curveDegreeGreenTriple d₁ κ₁ u₁) q =
      curveDegreeGreenTriple d₁ κ₁ (u₁ + (truncatedStokesAlgebra 1).bottChernCurv q) :=
    GreenPairCalculus.BurgosGreenTriple.ext (add_zero _)
      (Prod.ext (add_zero _) (add_assoc _ _ _)) (Prod.ext (add_zero _) rfl)
  refine ⟨hpair d₁ κ₁ d₂ κ₂ u₁ u₂, hsq d₁ κ₁ u₁, ?_⟩
  rw [hshift]
  exact hsq d₁ κ₁ _
/-- Log-canonical Burgos Green triple attached to a `PointedHyperbolicSurface`. -/
noncomputable abbrev pointedLogCanonicalTriple (S : HyperbolicCuspGreen.PointedHyperbolicSurface)
    (κ : ℝ) (u : GreenPairCalculus.TruncatedPolyAlg 1) :
    GreenPairCalculus.BurgosGreenTriple (GreenPairCalculus.truncatedGreenComplex 1) :=
  curveDegreeGreenTriple S.logCanonicalChernIntegral κ u
/-- Orbifold log-canonical Burgos Green triple attached to an `OrbifoldHyperbolicSurface`. -/
noncomputable abbrev orbifoldLogCanonicalTriple (X : HyperbolicCuspGreen.OrbifoldHyperbolicSurface)
    (κ : ℝ) (u : GreenPairCalculus.TruncatedPolyAlg 1) :
    GreenPairCalculus.BurgosGreenTriple (GreenPairCalculus.truncatedGreenComplex 1) :=
  curveDegreeGreenTriple X.chernIntegral κ u
/-- Weight-`k` modular Burgos Green triple attached to an `OrbifoldHyperbolicSurface`. -/
noncomputable abbrev modularWeightGreenTriple (X : HyperbolicCuspGreen.OrbifoldHyperbolicSurface)
    (k : ℕ) (κ : ℝ) (u : GreenPairCalculus.TruncatedPolyAlg 1) :
    GreenPairCalculus.BurgosGreenTriple (GreenPairCalculus.truncatedGreenComplex 1) :=
  curveDegreeGreenTriple (X.modularWeightDegree k : ℝ) (((k : ℝ) / 2) * κ) u
/-- General orbifold modular weight-`k` self-intersection height `(k * deg_k(X)) * κ`. -/
theorem modularWeightGreenTriple_selfIntersection_height
    (X : HyperbolicCuspGreen.OrbifoldHyperbolicSurface) (k : ℕ) (c₀ κ : ℝ)
    (u : GreenPairCalculus.TruncatedPolyAlg 1) :
    GreenPairCalculus.truncatedArithHeight 1 c₀ (modularWeightGreenTriple X k κ u ^ 2) =
      (k : ℝ) * (X.modularWeightDegree k : ℝ) * κ := by
  unfold modularWeightGreenTriple
  rw [(curveDegreeGreenTriple_intersection_height c₀ (X.modularWeightDegree k : ℝ)
    (((k : ℝ) / 2) * κ) 0 0 u 0 0).2.1]
  ring
/-- Pointed Gauss–Bonnet self-intersection formula on `S`, `ℙ¹ \ {0, 1, ∞}`, and `E \ {0}`. -/
theorem pointedSurface_selfIntersection_gaussBonnet
    (S : HyperbolicCuspGreen.PointedHyperbolicSurface) (c₀ κ : ℝ)
    (u : GreenPairCalculus.TruncatedPolyAlg 1) :
    GreenPairCalculus.truncatedArithHeight 1 c₀ (pointedLogCanonicalTriple S κ u ^ 2) =
        2 * (S.logCanonicalAlgDegree : ℝ) * κ ∧
      GreenPairCalculus.truncatedArithHeight 1 c₀ (pointedLogCanonicalTriple S κ u ^ 2) =
        (S.hyperbolicArea / Real.pi) * κ ∧
      GreenPairCalculus.truncatedArithHeight 1 c₀
        (pointedLogCanonicalTriple HyperbolicCuspGreen.thricePuncturedLine κ u ^ 2) = 2 * κ ∧
      GreenPairCalculus.truncatedArithHeight 1 c₀
        (pointedLogCanonicalTriple HyperbolicCuspGreen.oncePuncturedTorus κ u ^ 2) = 2 * κ := by
  have hbase : ∀ T : HyperbolicCuspGreen.PointedHyperbolicSurface,
      GreenPairCalculus.truncatedArithHeight 1 c₀ (pointedLogCanonicalTriple T κ u ^ 2) =
        2 * (T.logCanonicalAlgDegree : ℝ) * κ := fun T => by
    unfold pointedLogCanonicalTriple
    have hsq := (curveDegreeGreenTriple_intersection_height c₀
      T.logCanonicalChernIntegral κ 0 0 u 0 0).2.1
    rw [HyperbolicCuspGreen.logCanonical_chernIntegral_eq_algDegree] at hsq ⊢
    exact hsq
  have harea : 2 * (S.logCanonicalAlgDegree : ℝ) * κ = (S.hyperbolicArea / Real.pi) * κ := by
    change 2 * (S.logCanonicalAlgDegree : ℝ) * κ =
      (2 * Real.pi * (S.logCanonicalAlgDegree : ℝ) / Real.pi) * κ
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  have hX2 : GreenPairCalculus.truncatedArithHeight 1 c₀
      (pointedLogCanonicalTriple HyperbolicCuspGreen.thricePuncturedLine κ u ^ 2) = 2 * κ := by
    rw [hbase, HyperbolicCuspGreen.thricePuncturedLine_invariants.2.1]
    norm_num
  have hE1 : GreenPairCalculus.truncatedArithHeight 1 c₀
      (pointedLogCanonicalTriple HyperbolicCuspGreen.oncePuncturedTorus κ u ^ 2) = 2 * κ := by
    rw [hbase, HyperbolicCuspGreen.oncePuncturedTorus_invariants.2.1]
    norm_num
  exact ⟨hbase S, (hbase S).trans harea, hX2, hE1⟩
/-- **Modular Curve `X(1)` Burgos Green Self-Intersection & Weight-`12` Height Theorem**. -/
theorem modularCurveX1_burgosGreen_heights (c₀ κ : ℝ) (u : GreenPairCalculus.TruncatedPolyAlg 1)
    (q : BurgosDolbeaultComplex.BottChernQuotient
      (truncatedStokesAlgebra 1).dolbeault.toDeligneDolbeaultComplex) :
    GreenPairCalculus.truncatedArithHeight 1 c₀
        (orbifoldLogCanonicalTriple HyperbolicCuspGreen.modularCurveX1 κ u ^ 2) = (1 / 3 : ℝ) * κ ∧
      (1 / 3 : ℝ) * κ = (HyperbolicCuspGreen.modularCurveX1.hyperbolicArea / Real.pi) * κ ∧
      (modularWeightGreenTriple HyperbolicCuspGreen.modularCurveX1 12 κ u).cycle =
        GreenPairCalculus.hyperplaneClass 1 ∧
      GreenPairCalculus.truncatedArithHeight 1 c₀
        (modularWeightGreenTriple HyperbolicCuspGreen.modularCurveX1 12 κ u ^ 2) = 12 * κ ∧
      GreenPairCalculus.truncatedArithHeight 1 c₀
        (((truncatedStokesAlgebra 1).bottChernPotentials.shiftRepresentative
          (modularWeightGreenTriple HyperbolicCuspGreen.modularCurveX1 12 κ u) q) ^ 2) =
        12 * κ := by
  rcases HyperbolicCuspGreen.modularCurveX1_gaussBonnet_and_weight12 with
    ⟨_, _, harea, hchern, _, hw12⟩
  have hlog : GreenPairCalculus.truncatedArithHeight 1 c₀
      (orbifoldLogCanonicalTriple HyperbolicCuspGreen.modularCurveX1 κ u ^ 2) =
      (1 / 3 : ℝ) * κ := by
    rw [(curveDegreeGreenTriple_intersection_height c₀
      HyperbolicCuspGreen.modularCurveX1.chernIntegral κ 0 0 u 0 0).2.1, hchern]
    ring
  have harea_eq : (1 / 3 : ℝ) * κ =
      (HyperbolicCuspGreen.modularCurveX1.hyperbolicArea / Real.pi) * κ := by
    rw [harea]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  have hcyc12 : (modularWeightGreenTriple HyperbolicCuspGreen.modularCurveX1 12 κ u).cycle =
      GreenPairCalculus.hyperplaneClass 1 := by
    change (HyperbolicCuspGreen.modularCurveX1.modularWeightDegree 12 : ℝ) •
      GreenPairCalculus.hyperplaneClass 1 = _
    rw [hw12]
    norm_num
  have hmain12 := curveDegreeGreenTriple_intersection_height c₀
    (HyperbolicCuspGreen.modularCurveX1.modularWeightDegree 12 : ℝ)
    (((12 : ℕ) : ℝ) / 2 * κ) 0 0 u 0 q
  have hval12 : 2 * (HyperbolicCuspGreen.modularCurveX1.modularWeightDegree 12 : ℝ) *
      (((12 : ℕ) : ℝ) / 2 * κ) = 12 * κ := by
    rw [hw12]
    norm_num
    ring
  exact ⟨hlog, harea_eq, hcyc12, hmain12.2.1.trans hval12, hmain12.2.2.trans hval12⟩
/-- **Modular Curves `X₀(2)` and `X₀(3)` Burgos Green Self-Intersection Heights**. -/
theorem modularCurveX0_two_and_three_burgosGreen_heights (c₀ κ : ℝ)
    (u : GreenPairCalculus.TruncatedPolyAlg 1) :
    GreenPairCalculus.truncatedArithHeight 1 c₀
        (orbifoldLogCanonicalTriple HyperbolicCuspGreen.modularCurveX0Two κ u ^ 2) = κ ∧
      (HyperbolicCuspGreen.modularCurveX0Two.hyperbolicArea / Real.pi) * κ = κ ∧
      GreenPairCalculus.truncatedArithHeight 1 c₀
        (modularWeightGreenTriple HyperbolicCuspGreen.modularCurveX0Two 12 κ u ^ 2) = 36 * κ ∧
      GreenPairCalculus.truncatedArithHeight 1 c₀
        (orbifoldLogCanonicalTriple HyperbolicCuspGreen.modularCurveX0Three κ u ^ 2) =
          (4 / 3 : ℝ) * κ ∧
      (HyperbolicCuspGreen.modularCurveX0Three.hyperbolicArea / Real.pi) * κ = (4 / 3 : ℝ) * κ ∧
      GreenPairCalculus.truncatedArithHeight 1 c₀
        (modularWeightGreenTriple HyperbolicCuspGreen.modularCurveX0Three 12 κ u ^ 2) = 48 * κ := by
  rcases HyperbolicCuspGreen.modularCurveX0_two_and_three_areas with ⟨hd2, ha2, hd3, ha3⟩
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hl2 : GreenPairCalculus.truncatedArithHeight 1 c₀
      (orbifoldLogCanonicalTriple HyperbolicCuspGreen.modularCurveX0Two κ u ^ 2) = κ := by
    rw [(curveDegreeGreenTriple_intersection_height c₀
      HyperbolicCuspGreen.modularCurveX0Two.chernIntegral κ 0 0 u 0 0).2.1,
      HyperbolicCuspGreen.OrbifoldHyperbolicSurface.chernIntegral_eq_orbifoldDegree, hd2]
    norm_num
  have hw2 : GreenPairCalculus.truncatedArithHeight 1 c₀
      (modularWeightGreenTriple HyperbolicCuspGreen.modularCurveX0Two 12 κ u ^ 2) = 36 * κ := by
    have hdeg : HyperbolicCuspGreen.modularCurveX0Two.modularWeightDegree 12 = 3 := by
      change ((12 : ℚ) / 2) * HyperbolicCuspGreen.modularCurveX0Two.orbifoldLogCanonicalDegree = 3
      rw [hd2]
      norm_num
    rw [modularWeightGreenTriple_selfIntersection_height, hdeg]
    push_cast
    ring
  have hl3 : GreenPairCalculus.truncatedArithHeight 1 c₀
      (orbifoldLogCanonicalTriple HyperbolicCuspGreen.modularCurveX0Three κ u ^ 2) =
      (4 / 3 : ℝ) * κ := by
    rw [(curveDegreeGreenTriple_intersection_height c₀
      HyperbolicCuspGreen.modularCurveX0Three.chernIntegral κ 0 0 u 0 0).2.1,
      HyperbolicCuspGreen.OrbifoldHyperbolicSurface.chernIntegral_eq_orbifoldDegree, hd3]
    push_cast
    ring
  have hw3 : GreenPairCalculus.truncatedArithHeight 1 c₀
      (modularWeightGreenTriple HyperbolicCuspGreen.modularCurveX0Three 12 κ u ^ 2) = 48 * κ := by
    have hdeg : HyperbolicCuspGreen.modularCurveX0Three.modularWeightDegree 12 = 4 := by
      change ((12 : ℚ) / 2) * HyperbolicCuspGreen.modularCurveX0Three.orbifoldLogCanonicalDegree = 4
      rw [hd3]
      norm_num
    rw [modularWeightGreenTriple_selfIntersection_height, hdeg]
    push_cast
    ring
  refine ⟨hl2, ?_, hw2, hl3, ?_, hw3⟩
  · rw [ha2, div_self hpi, one_mul]
  · rw [ha3]
    field_simp [hpi]
/-! ### Part 5: Unified Five-Layer Pre-Log-Log vs. Pure-Log Sharpness Theorem Suite -/
/-- Layer (a) Sharpness (`LogLogGrowth`): strict separation `logLogSubalgebra < logSubalgebra`. -/
theorem sharpness_growth_subalgebras {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) :
    (fun z : Fin d → ℂ => (poincareCuspCurrent.pot ‖z ⟨0, hd⟩‖ : ℂ)) ∈
        LogLogGrowth.logLogSubalgebra d r le_rfl ∧
      LogLogGrowth.pureLogPotential hd ∈ LogLogGrowth.logSubalgebra d r le_rfl ∧
      (∀ N : ℕ, ¬ LogLogGrowth.HasLogLogGrowth d r LogLogGrowth.llThreshold N
        (LogLogGrowth.pureLogPotential hd)) ∧
      LogLogGrowth.logLogSubalgebra d r le_rfl < LogLogGrowth.logSubalgebra d r le_rfl ∧
      (∀ N N' : ℕ, ¬ LogLogGrowth.IsPreLogLogRadialProfile
        LogLogGrowth.llThreshold N N' LogLogGrowth.logInvWeight) :=
  ⟨(poincareCuspCurrent.hasLogLogGrowth_pullback (j := ⟨0, hd⟩) hr).2.1,
    ⟨1, LogLogGrowth.hasLogGrowth_pureLogPotential hd hr le_rfl⟩,
    LogLogGrowth.not_hasLogLogGrowth_pureLogPotential hd hr,
    LogLogGrowth.logLogSubalgebra_lt_logSubalgebra hd hr,
    LogLogGrowth.not_isPreLogLogRadialProfile_logInvWeight⟩
/-- Layer (b) Sharpness (`PoincareLogForm`): `α = 2` integrability vs. `α = 1` divergence. -/
theorem sharpness_poincare_integrability_exponent (N : ℕ) (α : ℝ) :
    IntegrableOn poincareCuspCurrent.lapDensity (Set.Ioc 0 LogLogGrowth.llThreshold) ∧
      IntegrableOn (PoincareLogForm.preLogLogOneOneModel N) (Set.Ioc 0 LogLogGrowth.llThreshold) ∧
      IntegrableOn (PoincareLogForm.logPowerRadialIntegrand 2)
        (Set.Ioc 0 LogLogGrowth.llThreshold) ∧
      ¬ IntegrableOn (PoincareLogForm.logPowerRadialIntegrand 1)
        (Set.Ioc 0 LogLogGrowth.llThreshold) ∧
      ¬ IntegrableOn (fun r => 1 / (r * Real.log (1 / r))) (Set.Ioc 0 LogLogGrowth.llThreshold) ∧
      (IntegrableOn (PoincareLogForm.logPowerRadialIntegrand α)
        (Set.Ioc 0 LogLogGrowth.llThreshold) ↔ 1 < α) := by
  have hpos := LogLogGrowth.llThreshold_pos
  have hlt1 := LogLogGrowth.llThreshold_lt_one
  rcases PoincareLogForm.poincare_alpha_two_vs_one_dichotomy hpos hlt1 with ⟨h2, h1⟩
  exact ⟨poincareCuspCurrent.integrableOn_and_l1_bound.2.1,
    PoincareLogForm.integrableOn_preLogLogOneOneModel N hpos
      PoincareLogForm.iteratedExpRadius_lt_unitLogRadius.le,
    h2, h1, PoincareLogForm.not_integrableOn_inv_r_mul_log_inv hpos hlt1,
    PoincareLogForm.integrableOn_logPowerRadialIntegrand_iff hpos hlt1⟩
/-- Layer (c) Sharpness (`BoundaryStokesResidue`): zero pre-log-log circle flux vs. unit
Poincaré–Lelong jump and `-1` Green reciprocity Wronskian defect. -/
theorem sharpness_stokes_residue_and_reciprocity :
    Tendsto (BoundaryStokesResidue.boundaryCircleFlux poincareCuspCurrent.tangentialForm)
        (𝓝[>] 0) (𝓝 0) ∧
      (∀ ε > 0, BoundaryStokesResidue.boundaryCircleFlux
        BoundaryStokesResidue.logSingularTangentialForm ε = 1) ∧
      (∀ (r₀ : ℝ) (N : ℕ) (C : ℝ), ¬ BoundaryStokesResidue.HasPreLogLogTangentialBound r₀ N C
        BoundaryStokesResidue.logSingularTangentialForm) ∧
      Tendsto (fun ε =>
          (∫ r in ε..LogLogGrowth.llThreshold,
            BoundaryStokesResidue.logGreenLaplacian r * (LogLogGrowth.llThreshold - r)) +
          (∫ r in ε..LogLogGrowth.llThreshold,
            (r * BoundaryStokesResidue.logGreenDeriv r) * (-1 : ℝ)))
        (𝓝[>] 0) (𝓝 LogLogGrowth.llThreshold) ∧
      BoundaryStokesResidue.radialWronskian BoundaryStokesResidue.logGreenPotential
        BoundaryStokesResidue.logGreenDeriv (fun _ => 1) (fun _ => 0) LogLogGrowth.llThreshold =
        -1 :=
  ⟨poincareCuspCurrent.hasPotentialAndTangentialBounds.2.2,
    fun _ hε => BoundaryStokesResidue.boundaryCircleFlux_logSingular_eq_one hε,
    BoundaryStokesResidue.not_hasPreLogLogTangentialBound_logSingular,
    (BoundaryStokesResidue.poincare_lelong_nonzero_origin_residue LogLogGrowth.llThreshold_pos).1,
    (BoundaryStokesResidue.green_reciprocity_logGreen_cusp_defect LogLogGrowth.llThreshold_pos).2⟩
/-- Layer (d) Sharpness (`GreenPairCalculus` & `BurgosDolbeaultComplex`): Stokes-balanced star
commutativity vs. non-commuting boundary-residue triples and Dolbeault counterexamples. -/
theorem sharpness_star_commutativity_and_dolbeault
    (T₁ T₂ : GreenPairCalculus.BurgosGreenTriple complexLineStokesAlgebra.toGreenComplex) :
    (T₁ * T₂ = T₂ * T₁ ∧
      (T₁ * T₂).green = GreenPairCalculus.burgosSymmStar complexLineStokesAlgebra.toGreenComplex
        T₁.form T₂.form T₁.green T₂.green) ∧
      ¬ GreenPairCalculus.IsStokesBalanced GreenPairCalculus.boundaryResidueComplex ∧
      GreenPairCalculus.logSingularTriple 1 * GreenPairCalculus.logSingularTriple 0 ≠
        GreenPairCalculus.logSingularTriple 0 * GreenPairCalculus.logSingularTriple 1 ∧
      (GreenPairCalculus.logSingularTriple 1 * GreenPairCalculus.logSingularTriple 0).green ≠
        GreenPairCalculus.burgosSymmStar GreenPairCalculus.boundaryResidueComplex
          (GreenPairCalculus.logSingularTriple 1).form (GreenPairCalculus.logSingularTriple 0).form
          (GreenPairCalculus.logSingularTriple 1).green
          (GreenPairCalculus.logSingularTriple 0).green ∧
      BurgosDolbeaultComplex.nonAnticommutingDHol.comp
          BurgosDolbeaultComplex.nonAnticommutingDBar +
        BurgosDolbeaultComplex.nonAnticommutingDBar.comp
          BurgosDolbeaultComplex.nonAnticommutingDHol ≠ 0 ∧
      (∃ H ∈ BurgosDolbeaultComplex.dolbeaultCoboundary
          BurgosDolbeaultComplex.koszulEndAlgebra.toDeligneDolbeaultComplex,
        ∃ Ω, BurgosDolbeaultComplex.koszulEndAlgebra.dBar Ω = 0 ∧
          H * Ω ∉ BurgosDolbeaultComplex.dolbeaultCoboundary
            BurgosDolbeaultComplex.koszulEndAlgebra.toDeligneDolbeaultComplex) := by
  rcases GreenPairCalculus.boundaryResidue_noncomm_and_not_stokesBalanced with
    ⟨hnot_bal, _, hnoncomm, hneq_symm⟩
  rcases BurgosDolbeaultComplex.koszul_biclosed_sharpness with ⟨H, hH, Ω, _, hdBar, _, hnot_cob⟩
  exact ⟨⟨(complexLineStokesAlgebra.stokesBalanced_and_star_coincidence T₁ T₂).2.2,
      (complexLineStokesAlgebra.stokesBalanced_and_star_coincidence T₁ T₂).2.1⟩,
    hnot_bal, hnoncomm, hneq_symm, BurgosDolbeaultComplex.nonAnticommuting_sharpness.2.2.1,
    ⟨H, hH, Ω, hdBar, hnot_cob⟩⟩
/-- Layer (e) Sharpness (`HyperbolicCuspGreen`): unique zero-Lelong twist `m = 1`, unboundedness
against `logCanonicalHypPotential`, and instability obstruction for `2g - 2 + n ≤ 0`. -/
theorem sharpness_wolpert_unboundedness_and_stability (m : ℤ) (M : ℝ) (ψ : ℝ → ℝ)
    (hψ : ∀ r ∈ Set.Ioc 0 LogLogGrowth.llThreshold, |ψ r| ≤ M) {g n : ℕ}
    (hunst : 2 * (g : ℤ) - 2 + (n : ℤ) ≤ 0) :
    (((1 - m : ℤ) : ℝ) = 0 ↔ m = 1) ∧
      Tendsto (fun r => HyperbolicCuspGreen.logCanonicalHypPotential r / Real.log (1 / r))
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun r => HyperbolicCuspGreen.unlogCanonicalHypPotential r / Real.log (1 / r))
        (𝓝[>] 0) (𝓝 1) ∧
      (∃ r ∈ Set.Ioc 0 LogLogGrowth.llThreshold,
        1 < |ψ r - HyperbolicCuspGreen.logCanonicalHypPotential r|) ∧
      ¬(∃ K A : ℝ, K < 0 ∧ 0 < A ∧
        -K * A = 2 * Real.pi * ((2 * (g : ℤ) - 2 + (n : ℤ) : ℤ) : ℝ)) :=
  ⟨(HyperbolicCuspGreen.twistedCanonicalHypPotential_eq_and_zero_lelong_iff m
      LogLogGrowth.llThreshold_pos LogLogGrowth.llThreshold_lt_one).2,
    HyperbolicCuspGreen.tendsto_logCanonicalHypPotential_div_log_inv_zero,
    HyperbolicCuspGreen.tendsto_unlogCanonicalHypPotential_div_log_inv_one,
    HyperbolicCuspGreen.no_bounded_potential_matches_wolpert LogLogGrowth.llThreshold_pos M ψ hψ,
    HyperbolicCuspGreen.no_positive_area_neg_curvature_of_unstable hunst⟩
/-- **Five-Layer Pre-Log-Log vs. Pure-Log Sharpness Theorem**. -/
theorem preLogLog_vs_pureLog_fivefold_sharpness :
    LogLogGrowth.logLogSubalgebra 1 1 le_rfl < LogLogGrowth.logSubalgebra 1 1 le_rfl ∧
      (IntegrableOn (PoincareLogForm.logPowerRadialIntegrand 2)
          (Set.Ioc 0 LogLogGrowth.llThreshold) ∧
        ¬ IntegrableOn (PoincareLogForm.logPowerRadialIntegrand 1)
          (Set.Ioc 0 LogLogGrowth.llThreshold)) ∧
      (Tendsto (BoundaryStokesResidue.boundaryCircleFlux poincareCuspCurrent.tangentialForm)
          (𝓝[>] 0) (𝓝 0) ∧
        ∀ ε > 0, BoundaryStokesResidue.boundaryCircleFlux
          BoundaryStokesResidue.logSingularTangentialForm ε = 1) ∧
      (GreenPairCalculus.IsStokesBalanced complexLineStokesAlgebra.toGreenComplex ∧
        ¬ GreenPairCalculus.IsStokesBalanced GreenPairCalculus.boundaryResidueComplex) ∧
      (∀ (M : ℝ) (ψ : ℝ → ℝ),
        (∀ r ∈ Set.Ioc 0 LogLogGrowth.llThreshold, |ψ r| ≤ M) →
          ∃ r ∈ Set.Ioc 0 LogLogGrowth.llThreshold,
            1 < |ψ r - PoincareLogForm.poincareLogLogPotential r|) :=
  ⟨LogLogGrowth.logLogSubalgebra_lt_logSubalgebra le_rfl le_rfl,
    PoincareLogForm.poincare_alpha_two_vs_one_dichotomy
      LogLogGrowth.llThreshold_pos LogLogGrowth.llThreshold_lt_one,
    ⟨poincareCuspCurrent.hasPotentialAndTangentialBounds.2.2,
      fun _ hε => BoundaryStokesResidue.boundaryCircleFlux_logSingular_eq_one hε⟩,
    ⟨inferInstance, GreenPairCalculus.boundaryResidue_noncomm_and_not_stokesBalanced.1⟩,
    fun M ψ hψ => HyperbolicCuspGreen.no_bounded_potential_matches_wolpert
      LogLogGrowth.llThreshold_pos M ψ hψ⟩

end AlgebraicGeometry.Arakelov.BurgosGreenCurrent

end
