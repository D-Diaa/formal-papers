/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CompressibleNavierStokes.ViscousShock.Wave
public import PaperLib.Analysis.PDE.CompressibleNavierStokes.GlobalRegularity

import PaperLib.Analysis.PDE.CompressibleNavierStokes.CauchyProblem
import PaperLib.Analysis.PDE.CompressibleNavierStokes.KangVasseurProof

/-!
# Global Smooth Regularity for 1D Degenerate-Viscosity Compressible Navier–Stokes

This module establishes global smooth positive Cauchy regularity for the one-dimensional
degenerate-viscosity barotropic compressible Navier–Stokes system in Lagrangian mass coordinates
across all adiabatic and viscosity exponents $\gamma > 1$, $0 < \alpha \le \gamma$ and all positive
viscosities $\nu > 0$, together with canonical regime specializations and unconditional Cauchy
solvability for general admissible, superposed, and compactly perturbed initial data:

1. **Unit-viscosity global smooth regularity**:
   `PaperLib.CompressibleNavierStokes.kangVasseur_lagrangian_globalRegularity_one` establishes
   `LagrangianNSGlobalRegularityAt γ α 1` for all $\gamma > 1$ and $0 < \alpha \le \gamma$.
2. **Arbitrary positive viscosity and regime specializations**:
   `PaperLib.CompressibleNavierStokes.kangVasseur_lagrangian_globalRegularity` lifts unit-viscosity
   regularity to arbitrary $\nu > 0$ via hyperbolic spacetime rescaling
   (`lagrangianNSGlobalRegularityAt_iff_one`), implies
   `KangVasseurLagrangianGlobalExistenceStatement`, and specializes to $\alpha = \gamma$,
   linear-density viscosity $\alpha = 1$ ($\gamma > 1$), Saint-Venant shallow water
   ($\gamma = 2, \alpha = 1$), and $\alpha = \gamma - 1$.
3. **Direct Cauchy solvability for general, composite, and perturbed initial data**:
   unconditional global smooth Cauchy solutions for arbitrary admissible initial data,
   composite-wave superpositions, smooth compactly supported perturbations of admissible reference
   data, and smooth compactly supported perturbations of viscous $1$-shock initial traces.

Unconditional Bresch–Desjardins PDE solvability, boundary smoothness, half-line $L^2$ bounds,
relative-entropy integrability, and boundary-free flux integration by parts follow directly by
passing `(kangVasseur_lagrangian_globalRegularity hγ hα hαγ hν).isGlobalSmooth_volumeOf_velocityOf
hadm` to the `*_of_isGlobalSmoothSolution` theorems in
`PaperLib.Analysis.PDE.CompressibleNavierStokes.GlobalRegularity`.

## Main results

Inside `namespace PaperLib.CompressibleNavierStokes`:

- `kangVasseur_lagrangian_globalRegularity_one`: unit-viscosity global smooth regularity theorem
  for 1D degenerate-viscosity compressible Navier–Stokes across $\gamma > 1$ and
  $0 < \alpha \le \gamma$.
- `kangVasseur_lagrangian_globalRegularity`,
  `kangVasseurLagrangianGlobalExistenceStatement`,
  `kangVasseur_lagrangian_globalRegularity_eq`,
  `kangVasseur_lagrangian_globalRegularity_alpha_one`,
  `kangVasseur_lagrangian_globalRegularity_shallowWater`,
  `kangVasseur_lagrangian_globalRegularity_sub_one`:
  arbitrary-viscosity global regularity, global regularity property, and regime specializations.
- `hasGlobalSmoothLagrangianNSSolutionAt_of_kangVasseur`,
  `hasGlobalSmoothLagrangianNSSolutionAt_one_of_kangVasseur`,
  `exists_isGlobalSmoothLagrangianNSSolution_of_kangVasseur`,
  `exists_isGlobalSmoothLagrangianNSSolution_superposition`,
  `exists_isGlobalSmoothLagrangianNSSolution_compactPerturb`,
  `exists_isGlobalSmoothLagrangianNSSolution_viscousShock_perturb`:
  unconditional Cauchy solvability and solution existence for admissible, superposed, compactly
  perturbed, and perturbed viscous $1$-shock initial data.

## References

- A. Novotný and I. Straškraba, *Introduction to the Mathematical Theory of Compressible Flow*,
  Oxford University Press, 2004, `doi:10.1093/oso/9780198530848.001.0001`.
- A. Mellet and A. Vasseur, *Existence and uniqueness of global strong solutions for
  one-dimensional compressible Navier–Stokes equations*, SIAM J. Math. Anal. **39** (2008),
  1344–1365, `doi:10.1137/060658199`.
- B. Haspot, *Existence of global strong solution for the compressible Navier–Stokes equations
  with degenerate viscosity coefficients in 1D*, Math. Nachr. **291** (2018), 2188–2203,
  `doi:10.1002/mana.201700050`.
- P. Constantin, T. D. Drivas, H. Q. Nguyen, and F. Pasqualotto, *Compressible fluids and active
  potentials*, Ann. Inst. H. Poincaré C Anal. Non Linéaire **37** (2020), 145–180,
  `doi:10.1016/j.anihpc.2019.04.001`.
- M.-J. Kang and A. F. Vasseur, *Contraction property for large perturbations of shocks of the
  barotropic Navier–Stokes system*, J. Eur. Math. Soc. **23** (2021), 585–638,
  `doi:10.4171/jems/1018`.
-/

public section

open CompressibleNavierStokes

namespace PaperLib.CompressibleNavierStokes

open scoped ContDiff

/-!
### Global Smooth Regularity at Unit Viscosity

Global smooth non-vacuum regularity of the one-dimensional degenerate-viscosity compressible
Navier–Stokes system for $\gamma > 1$ and $0 < \alpha \le \gamma$ combines Bresch–Desjardins
entropy dissipation, Mellet–Vasseur higher integrability, uniform two-sided bounds on the specific
volume preventing vacuum and concentration, and higher-order parabolic Sobolev continuation.
Arbitrary positive viscosity $\nu > 0$ reduces to the unit-viscosity case $\nu = 1$ via the
hyperbolic spacetime rescaling equivalence `lagrangianNSGlobalRegularityAt_iff_one`.
-/

/-- **Global smooth regularity for unit-viscosity 1D degenerate-viscosity compressible
Navier–Stokes** (Mellet–Vasseur 2008, *SIAM J. Math. Anal.* 39, 1344–1365; Haspot 2018,
*Math. Nachr.* 291, 2188–2203; Constantin–Drivas–Nguyen–Pasqualotto 2020,
*Ann. Inst. H. Poincaré C* 37, 145–180; Kang–Vasseur 2021, *J. Eur. Math. Soc.* 23, 585–638):
for all adiabatic and viscosity exponents $\gamma > 1$ and $0 < \alpha \le \gamma$, parameterized
global smooth Cauchy regularity holds at unit viscosity (`LagrangianNSGlobalRegularityAt γ α 1`).
Arbitrary positive viscosity $\nu > 0$ follows by hyperbolic spacetime rescaling
(`lagrangianNSGlobalRegularityAt_iff_one`). -/
theorem kangVasseur_lagrangian_globalRegularity_one {γ α : ℝ}
    (hγ : 1 < γ) (hα : 0 < α) (hαγ : α ≤ γ) :
    LagrangianNSGlobalRegularityAt γ α 1 :=
  kangVasseur_lagrangian_globalRegularity_one_proof hγ hα hαγ

section KangVasseurRegimeAndCauchyCorollaries

/-- Global smooth Lagrangian regularity for arbitrary positive viscosity $\nu > 0$ and all
exponents $\gamma > 1$ and $0 < \alpha \le \gamma$, obtained from unit-viscosity regularity by
hyperbolic spacetime rescaling. -/
theorem kangVasseur_lagrangian_globalRegularity {γ α ν : ℝ}
    (hγ : 1 < γ) (hα : 0 < α) (hαγ : α ≤ γ) (hν : 0 < ν) :
    LagrangianNSGlobalRegularityAt γ α ν :=
  (lagrangianNSGlobalRegularityAt_iff_one hν).mpr
    (kangVasseur_lagrangian_globalRegularity_one hγ hα hαγ)

/-- Unconditional validity of the global degenerate-viscosity Lagrangian regularity property
`KangVasseurLagrangianGlobalExistenceStatement` across $\gamma > 1$,
$0 < \alpha \le \gamma \le \alpha + 1$, and $\nu > 0$. -/
theorem kangVasseurLagrangianGlobalExistenceStatement :
    KangVasseurLagrangianGlobalExistenceStatement :=
  kangVasseurLagrangianGlobalExistenceStatement_iff.mpr fun _ _ _ hγ hα hαγ _ hν ↦
    kangVasseur_lagrangian_globalRegularity hγ hα hαγ hν

/-- Upper-boundary degenerate-viscosity specialization ($\alpha = \gamma$): global smooth
Lagrangian regularity holds for all $\gamma > 1$ and $\nu > 0$. -/
theorem kangVasseur_lagrangian_globalRegularity_eq {γ ν : ℝ} (hγ : 1 < γ) (hν : 0 < ν) :
    LagrangianNSGlobalRegularityAt γ γ ν :=
  kangVasseur_lagrangian_globalRegularity hγ (zero_lt_one.trans hγ) le_rfl hν

/-- Linear-density viscosity specialization ($\alpha = 1$, $\gamma > 1$): global smooth
Lagrangian regularity holds for every $\nu > 0$. -/
theorem kangVasseur_lagrangian_globalRegularity_alpha_one {γ ν : ℝ}
    (hγ : 1 < γ) (hν : 0 < ν) :
    LagrangianNSGlobalRegularityAt γ 1 ν :=
  kangVasseur_lagrangian_globalRegularity hγ zero_lt_one hγ.le hν

/-- Saint-Venant shallow-water specialization ($\gamma = 2$, $\alpha = 1$): global smooth
Lagrangian regularity holds for every viscosity $\nu > 0$. -/
theorem kangVasseur_lagrangian_globalRegularity_shallowWater {ν : ℝ} (hν : 0 < ν) :
    LagrangianNSGlobalRegularityAt 2 1 ν :=
  kangVasseur_lagrangian_globalRegularity_alpha_one one_lt_two hν

/-- Lower-boundary viscosity specialization ($\alpha = \gamma - 1$, $\gamma > 1$): global smooth
Lagrangian regularity holds for every viscosity $\nu > 0$. -/
theorem kangVasseur_lagrangian_globalRegularity_sub_one {γ ν : ℝ} (hγ : 1 < γ) (hν : 0 < ν) :
    LagrangianNSGlobalRegularityAt γ (γ - 1) ν :=
  kangVasseur_lagrangian_globalRegularity hγ (sub_pos.mpr hγ) (by linarith) hν

/-- Unconditional Cauchy solvability for any admissible smooth non-vacuum initial pair $(v_0, u_0)$
when $\gamma > 1$, $0 < \alpha \le \gamma$, and $\nu > 0$. -/
theorem hasGlobalSmoothLagrangianNSSolutionAt_of_kangVasseur
    {γ α ν v_minus u_minus v_plus u_plus : ℝ} {v₀ u₀ : ℝ → ℝ}
    (hγ : 1 < γ) (hα : 0 < α) (hαγ : α ≤ γ) (hν : 0 < ν)
    (hadm : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀) :
    HasGlobalSmoothLagrangianNSSolutionAt γ α ν v_minus u_minus v_plus u_plus v₀ u₀ :=
  (lagrangianNSGlobalRegularityAt_iff γ α ν).mp
    (kangVasseur_lagrangian_globalRegularity hγ hα hαγ hν)
    v_minus u_minus v_plus u_plus v₀ u₀ hadm

/-- Unconditional unit-viscosity ($\nu = 1$) Cauchy solvability for any admissible smooth
non-vacuum initial pair $(v_0, u_0)$ when $\gamma > 1$ and $0 < \alpha \le \gamma$. -/
theorem hasGlobalSmoothLagrangianNSSolutionAt_one_of_kangVasseur
    {γ α v_minus u_minus v_plus u_plus : ℝ} {v₀ u₀ : ℝ → ℝ}
    (hγ : 1 < γ) (hα : 0 < α) (hαγ : α ≤ γ)
    (hadm : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀) :
    HasGlobalSmoothLagrangianNSSolutionAt γ α 1 v_minus u_minus v_plus u_plus v₀ u₀ :=
  hasGlobalSmoothLagrangianNSSolutionAt_of_kangVasseur hγ hα hαγ zero_lt_one hadm

/-- Unconditional existential global smooth Cauchy solution extraction for any admissible initial
pair $(v_0, u_0)$ when $\gamma > 1$, $0 < \alpha \le \gamma$, and $\nu > 0$. -/
theorem exists_isGlobalSmoothLagrangianNSSolution_of_kangVasseur
    {γ α ν v_minus u_minus v_plus u_plus : ℝ} {v₀ u₀ : ℝ → ℝ}
    (hγ : 1 < γ) (hα : 0 < α) (hαγ : α ≤ γ) (hν : 0 < ν)
    (hadm : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀) :
    ∃ v u : ℝ × ℝ → ℝ,
      IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u :=
  (hasGlobalSmoothLagrangianNSSolutionAt_iff γ α ν v_minus u_minus v_plus u_plus v₀ u₀).mp
    (hasGlobalSmoothLagrangianNSSolutionAt_of_kangVasseur hγ hα hαγ hν hadm)

/-- Unconditional global smooth Cauchy solution for any uniformly positive composite-wave
superposition $(v_1 + v_2 - v_m, u_1 + u_2 - u_m)$ of two admissible initial pairs connecting
$(v_-, u_-) \to (v_m, u_m)$ and $(v_m, u_m) \to (v_+, u_+)$, when $\gamma > 1$,
$0 < \alpha \le \gamma$, and $\nu > 0$. -/
theorem exists_isGlobalSmoothLagrangianNSSolution_superposition
    {γ α ν v_minus u_minus v_m u_m v_plus u_plus : ℝ} {v₁ u₁ v₂ u₂ : ℝ → ℝ}
    (hγ : 1 < γ) (hα : 0 < α) (hαγ : α ≤ γ) (hν : 0 < ν)
    (h₁ : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_m u_m v₁ u₁)
    (h₂ : IsAdmissibleLagrangianNSInitialData v_m u_m v_plus u_plus v₂ u₂)
    (hpos : ∃ c₀ > 0, ∀ x : ℝ, c₀ ≤ v₁ x + v₂ x - v_m) :
    ∃ v u : ℝ × ℝ → ℝ,
      IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus
        (fun x ↦ v₁ x + v₂ x - v_m) (fun x ↦ u₁ x + u₂ x - u_m) v u :=
  exists_isGlobalSmoothLagrangianNSSolution_of_kangVasseur hγ hα hαγ hν
    (isAdmissibleLagrangianNSInitialData_superposition h₁ h₂ hpos)

/-- Unconditional global smooth Cauchy solution for any uniformly positive smooth compactly
supported perturbation $(v_0, u_0)$ of an admissible reference pair $(v_{\mathrm{ref}},
u_{\mathrm{ref}})$ when $\gamma > 1$, $0 < \alpha \le \gamma$, and $\nu > 0$. -/
theorem exists_isGlobalSmoothLagrangianNSSolution_compactPerturb
    {γ α ν v_minus u_minus v_plus u_plus : ℝ} {v₀ u₀ v_ref u_ref : ℝ → ℝ}
    (hγ : 1 < γ) (hα : 0 < α) (hαγ : α ≤ γ) (hν : 0 < ν)
    (href : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v_ref u_ref)
    (hv₀_cd : ContDiff ℝ ∞ v₀) (hu₀_cd : ContDiff ℝ ∞ u₀)
    (hpos : ∃ c₀ > 0, ∀ x : ℝ, c₀ ≤ v₀ x)
    (hv_cs : HasCompactSupport (fun x ↦ v₀ x - v_ref x))
    (hu_cs : HasCompactSupport (fun x ↦ u₀ x - u_ref x)) :
    ∃ v u : ℝ × ℝ → ℝ,
      IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u :=
  exists_isGlobalSmoothLagrangianNSSolution_of_kangVasseur hγ hα hαγ hν
    (isAdmissibleLagrangianNSInitialData_of_hasCompactSupport_sub href hv₀_cd hu₀_cd hpos
      hv_cs hu_cs)

/-- Unconditional global smooth Cauchy solution for any uniformly positive smooth compactly
supported perturbation $(v_0, u_0)$ of a viscous $1$-shock initial trace along the compressive
$1$-shock curve `IsOnLagrangianShockCurve1` when $0 < \alpha \le \gamma$ and $\nu > 0$. -/
theorem exists_isGlobalSmoothLagrangianNSSolution_viscousShock_perturb
    {γ α ν v_minus u_minus v_plus u_plus : ℝ} {v₀ u₀ : ℝ → ℝ}
    (hshock : IsOnLagrangianShockCurve1 γ v_minus u_minus v_plus u_plus)
    (hα : 0 < α) (hαγ : α ≤ γ) (hν : 0 < ν)
    (hv₀_cd : ContDiff ℝ ∞ v₀) (hu₀_cd : ContDiff ℝ ∞ u₀)
    (hpos : ∃ c₀ > 0, ∀ x : ℝ, c₀ ≤ v₀ x)
    (hv_cs : HasCompactSupport
      (fun x ↦ v₀ x - viscousShockWaveVolume γ α ν v_minus v_plus (0, x)))
    (hu_cs : HasCompactSupport
      (fun x ↦ u₀ x - viscousShockWaveVelocity γ α ν v_minus u_minus v_plus (0, x))) :
    ∃ v u : ℝ × ℝ → ℝ,
      IsGlobalSmoothLagrangianNSSolution γ α ν v_minus u_minus v_plus u_plus v₀ u₀ v u :=
  exists_isGlobalSmoothLagrangianNSSolution_compactPerturb
    ((isOnLagrangianShockCurve1_iff _ _ _ _ _).mp hshock).1 hα hαγ hν
    (isAdmissibleLagrangianNSInitialData_viscousShockWave hshock hα hν)
    hv₀_cd hu₀_cd hpos hv_cs hu_cs

end KangVasseurRegimeAndCauchyCorollaries

end PaperLib.CompressibleNavierStokes
