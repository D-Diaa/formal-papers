module

public import PaperLib.Analysis.PDE.SchrodingerSobolev.RealPowerH2.Basic
public import PaperLib.Analysis.PDE.SchrodingerSobolev.RealPowerH2.Derivatives
public import PaperLib.Analysis.PDE.SchrodingerSobolev.RealPowerH2.Mapping
public import PaperLib.Analysis.PDE.SchrodingerSobolev.RealPowerH2.Operator
public import PaperLib.Analysis.PDE.SchrodingerSobolev.RealPowerH2.Continuity

import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

/-!
# Real-Power Nonlinearity `u ↦ |u|^{p - 1} u` on `H²(E, ℂ)` (`dim E ≤ 3`, `p ≥ 2`)

This umbrella module re-exports the Sobolev interpolation, derivative, chain-rule, mapping,
Grönwall-difference, and strong-continuity theory for the gauge-invariant real-power nonlinearity
`F_p(u) = |u|^{p - 1} u` on `H²(E, ℂ)` (`Module.finrank ℝ E ≤ 3`, `2 ≤ p`), and supplies a
non-vacuity witness on `H²(ℝ, ℂ)`:

* `PaperLib.Analysis.PDE.SchrodingerSobolev.RealPowerH2.Basic`: multiplicative `H¹ → L⁴`
  Gagliardo–Nirenberg (`exists_eLpNorm_four_le_rpow_sobolevToLp2_mul_rpow`), `H¹ ↪ L⁴`
  (`exists_eLpNorm_four_sobolevToLp2_le`), `H^s` interpolation
  (`norm_inclusion_le_sobolevToLp2_rpow_mul_rpow`), Stampacchia vanishing
  (`ae_lineDerivH2_eq_zero_of_sobolevToLp2_eq_zero`), and `H²` norm decomposition
  (`norm_sq_H2_eq`).
* `PaperLib.Analysis.PDE.SchrodingerSobolev.RealPowerH2.Derivatives`: regularized Fréchet
  derivatives `complexPowerNonlinReg`, pointwise limit derivatives `complexPowerNonlinD1` and
  `complexPowerNonlinD2`, and sharp growth/difference bounds.
* `PaperLib.Analysis.PDE.SchrodingerSobolev.RealPowerH2.Mapping`: Schwartz chain rules and
  `L²` convergence criteria for `D F_p` and `D² F_p`.
* `PaperLib.Analysis.PDE.SchrodingerSobolev.RealPowerH2.Operator`: exact `H²(E, ℂ)` mapping
  `sobolevRealPowerH2`, chain rules, homogeneous growth `‖F_p(u)‖ ≤ C ‖u‖^p`, and
  `L²`-Lipschitz stability.
* `PaperLib.Analysis.PDE.SchrodingerSobolev.RealPowerH2.Continuity`: explicit remainder
  `sobolevRealPowerH2Rem`, Grönwall-ready difference estimate, remainder vanishing, and strong
  `H²` continuity `continuous_sobolevRealPowerH2`.
* `TauCeti.exists_nonzero_sobolevRealPowerH2_real`: non-vacuity witness at `p = 2` on `ℝ`.
-/

public section

noncomputable section

open MeasureTheory TemperedDistribution PaperLib.Analysis.PDE.SchrodingerSobolev
open scoped SchwartzMap BesselPotentialSpace

namespace TauCeti

/-- **Non-vacuity witness**: at `p = 2` on `ℝ`, `sobolevRealPowerH2` maps a nonzero Gaussian in
`H²(ℝ, ℂ)` to a nonzero element of `H²(ℝ, ℂ)`. -/
theorem exists_nonzero_sobolevRealPowerH2_real :
    ∃ u : H^{2}(ℝ, ℂ),
      sobolevRealPowerH2 (E := ℝ) (by simp) (le_rfl : (2 : ℝ) ≤ 2) u ≠ 0 := by
  let ψ : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by simp)
  let u : H^{2}(ℝ, ℂ) := SchwartzMap.toBesselPotentialSpaceCLM 2 2 ψ
  refine ⟨u, fun h0 ↦ ?_⟩
  have htoLp_u : (sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u : ℝ → ℂ) =ᵐ[volume] (ψ : ℝ → ℂ) := by
    have h : sobolevToLp2 (by norm_num : (0 : ℝ) ≤ 2) u = ψ.toLp 2 := by
      refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
        (μ := (volume : Measure ℝ)) (p := 2)) ?_
      simp [u, SchwartzMap.toDistr_toBesselPotentialSpaceCLM, Lp.toTemperedDistribution_toLp_eq]
    rw [h]; exact ψ.coeFn_toLp 2
  have hae : (fun x : ℝ ↦ complexPowerNonlin 2 (ψ x)) =ᵐ[volume] (0 : ℝ → ℂ) := by
    filter_upwards [sobolevToLp2_sobolevRealPowerH2 (E := ℝ) (by simp) (le_rfl : (2 : ℝ) ≤ 2) u,
      htoLp_u, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hfx hux hz
    rw [h0, map_zero, hz, Pi.zero_apply] at hfx
    rw [← hux, ← hfx]; rfl
  have hcont : Continuous fun x : ℝ ↦ complexPowerNonlin 2 (ψ x) := by
    have hF : Continuous (complexPowerNonlin 2) := by
      have : complexPowerNonlin 2 = fun z : ℂ ↦ ((‖z‖ ^ ((2 : ℝ) - 1) : ℝ) : ℂ) * z := by
        ext z; rw [complexPowerNonlin_def]
      rw [this]
      exact (Complex.continuous_ofReal.comp
        (continuous_norm.rpow_const fun _ ↦ Or.inr (by norm_num))).mul continuous_id
    exact hF.comp ψ.continuous
  have heq : (fun x : ℝ ↦ complexPowerNonlin 2 (ψ x)) = (0 : ℝ → ℂ) :=
    Continuous.ae_eq_iff_eq volume hcont continuous_const |>.1 hae
  have hval := congrFun heq 0
  have hψ0 : ψ 0 = 1 := by simp [ψ, SchwartzMap.gaussian_apply]
  rw [Pi.zero_apply, hψ0, complexPowerNonlin_def] at hval
  simp at hval

end TauCeti
