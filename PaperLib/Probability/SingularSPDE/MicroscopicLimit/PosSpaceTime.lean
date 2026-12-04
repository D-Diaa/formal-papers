/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.SpaceTimeBounds

/-!
# Temporal, Positive-Time, and Nearest-Neighbor Space-Time $L^{32}$ Bounds

Proves uniform-in-`N` temporal and combined space-time $L^{32}$ moment and increment bounds for
microscopic lattice stochastic heat equation (SHE) fields in the near-stationary regime on
$[0, T]$ and the narrow-wedge regime on $[\varepsilon, T]$ ($0 < \varepsilon \le T$), together with
an $O(N^{-1/2})$ nearest-neighbor $L^2$ gradient bound derived by $L^{32} \to L^2$ monotonicity.
All results in this module are proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.ProbabilityTheory.MicroscopicLimit.eventually_nearStationary_spaceTime_bounds`:
  eventual uniform-in-`N` $L^{32}$ moment, spatial increment, and temporal increment bounds for
  near-stationary microscopic SHE fields on $[0, T]$.
* `PaperLib.ProbabilityTheory.MicroscopicLimit.eventually_narrowWedge_spaceTime_bounds`:
  eventual uniform-in-`N` $L^{32}$ moment, spatial increment, and temporal increment bounds for
  narrow-wedge microscopic SHE fields on $[\varepsilon, T]$ ($0 < \varepsilon \le T$).
* `PaperLib.ProbabilityTheory.MicroscopicLimit.nn_sq_le_of_rpow32_space`:
  $O(N^{-1/2})$ nearest-neighbor $L^2$ increment bound deduced from a spatial $L^{32}$ increment
  bound.

## References

* L. Bertini and G. Giacomin, *Stochastic Burgers and KPZ Equations from Particle Systems*,
  Comm. Math. Phys. 183(3) (1997), 571–607. DOI: 10.1007/s002200050044.
* A. Dembo and L.-C. Tsai, *Weakly Asymmetric Non-Simple Exclusion Process and the
  Kardar–Parisi–Zhang Equation*, Comm. Math. Phys. 341(1) (2015), 219–261.
  DOI: 10.1007/s00220-015-2527-1.
* I. Corwin and H. Shen, *Open ASEP in the Weakly Asymmetric Regime*,
  Comm. Pure Appl. Math. 71(10) (2018), 2065–2128. DOI: 10.1002/cpa.21744.
* C. Kipnis and C. Landim, *Scaling Limits of Interacting Particle Systems*,
  Springer, 1999. DOI: 10.1007/978-3-662-03752-2.
* P. Billingsley, *Convergence of Probability Measures*,
  Wiley, 1999. DOI: 10.1002/9780470316962.

## Tags

stochastic heat equation, microscopic limit, space-time regularity, narrow-wedge, near-stationary
-/

public section

open Filter MeasureTheory Set ProbabilityTheory ProbabilityTheory.MicroscopicLimit
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace PaperLib.ProbabilityTheory.MicroscopicLimit

section TemporalAndPosConstants

/-- Temporal discrete heat gradient constant `8 * α^(1/4) * (min 1 α)^(-3/4)`. -/
private noncomputable def tmCtm (α : ℝ) : ℝ := 8 * α ^ (1 / 4 : ℝ) * (min 1 α) ^ (-(3 / 4 : ℝ))

private lemma tmCtm_def (α : ℝ) :
    tmCtm α = 8 * α ^ (1 / 4 : ℝ) * (min 1 α) ^ (-(3 / 4 : ℝ)) := rfl

/-- Temporal kernel L^2 constant `2 * (min 1 α)^(-1/2)`. -/
private noncomputable def tmCn (α : ℝ) : ℝ := 2 * (min 1 α) ^ (-(1 / 2 : ℝ))

private lemma tmCn_def (α : ℝ) : tmCn α = 2 * (min 1 α) ^ (-(1 / 2 : ℝ)) := rfl

/-- Temporal `L^1` kernel constant shared by drift and positive-time initial terms. -/
private noncomputable def tmCl1 (α T κ : ℝ) : ℝ :=
  (19 + 2 * spCexp5 α T κ) * tmCtm α ^ (5 / 8 : ℝ) * (max T 1) ^ (1 / 32 : ℝ)

private lemma tmCl1_def (α T κ : ℝ) :
    tmCl1 α T κ =
      (19 + 2 * spCexp5 α T κ) * tmCtm α ^ (5 / 8 : ℝ) * (max T 1) ^ (1 / 32 : ℝ) := rfl

/-- Leading `(s₂ - s₁)^4` temporal constant for near-stationary initial Duhamel increments. -/
private noncomputable def tmInitAC (α T κ₀ C₀ : ℝ) : ℝ :=
  let Kexp : ℝ := 2 * Real.exp (α * κ₀ ^ 2 * Real.cosh κ₀ * T / 2)
  let C28 : ℝ := 2 * ((Nat.factorial 28 : ℕ) : ℝ) * Real.exp (α * Real.cosh 1 / 2)
  let Cexp2 : ℝ := 2 * Real.exp (α * (2 * κ₀) ^ 2 * Real.cosh (2 * κ₀) * T / 2)
  Kexp ^ 63 * C₀ * (√(C28 * 2 ^ 14 * T ^ 6) * √Cexp2)

private lemma tmInitAC_def (α T κ₀ C₀ : ℝ) :
    tmInitAC α T κ₀ C₀ =
      (2 * Real.exp (α * κ₀ ^ 2 * Real.cosh κ₀ * T / 2)) ^ 63 * C₀ *
        (√(2 * ((Nat.factorial 28 : ℕ) : ℝ) * Real.exp (α * Real.cosh 1 / 2) *
          2 ^ 14 * T ^ 6) *
          √(2 * Real.exp (α * (2 * κ₀) ^ 2 * Real.cosh (2 * κ₀) * T / 2))) := rfl

/-- Subleading `(N^13)⁻¹` temporal constant for near-stationary initial Duhamel increments. -/
private noncomputable def tmInitBC (α T κ₀ C₀ : ℝ) : ℝ :=
  let Kexp : ℝ := 2 * Real.exp (α * κ₀ ^ 2 * Real.cosh κ₀ * T / 2)
  let C28s : ℝ :=
    ((Nat.factorial 28 : ℕ) : ℝ) * α * Real.cosh 1 * Real.exp (α * Real.cosh 1)
  let Cexp2 : ℝ := 2 * Real.exp (α * (2 * κ₀) ^ 2 * Real.cosh (2 * κ₀) * T / 2)
  Kexp ^ 63 * C₀ * (√(C28s * T) * √Cexp2)

private lemma tmInitBC_def (α T κ₀ C₀ : ℝ) :
    tmInitBC α T κ₀ C₀ =
      (2 * Real.exp (α * κ₀ ^ 2 * Real.cosh κ₀ * T / 2)) ^ 63 * C₀ *
        (√(((Nat.factorial 28 : ℕ) : ℝ) * α * Real.cosh 1 *
          Real.exp (α * Real.cosh 1) * T) *
          √(2 * Real.exp (α * (2 * κ₀) ^ 2 * Real.cosh (2 * κ₀) * T / 2))) := rfl

/-- Temporal `L^32` constant for the drift Duhamel term. -/
private noncomputable def tmDriftC (α T C_D κ C_32 : ℝ) : ℝ :=
  2 ^ 32 * ((3 * C_D * tmCl1 α T κ) ^ 32 * T ^ 17 * C_32 +
    (C_D * spCexp5 α T κ) ^ 32 * T ^ 28 * C_32)

private lemma tmDriftC_def (α T C_D κ C_32 : ℝ) :
    tmDriftC α T C_D κ C_32 =
      2 ^ 32 * ((3 * C_D * tmCl1 α T κ) ^ 32 * T ^ 17 * C_32 +
        (C_D * spCexp5 α T κ) ^ 32 * T ^ 28 * C_32) := rfl

/-- Leading `(s₂ - s₁)^4` temporal `L^32` constant for the stochastic noise Duhamel term. -/
private noncomputable def tmNoiseAC (α lam T C_E : ℝ) (R : ℕ) (κ C_32 : ℝ) : ℝ :=
  2 ^ 32 *
    (DiscreteHeat.discreteRosenthalConst 4 * (16 : ℝ) ^ 16 *
        (noiseCovConst lam C_E R * 2 * tmCtm α * noiseCexp1 α T κ *
          (4 * T ^ (1 / 4 : ℝ))) ^ 16 * C_32 +
      DiscreteHeat.discreteRosenthalConst 4 * (16 : ℝ) ^ 16 *
        (noiseCovConst lam C_E R * tmCn α * noiseCexp1 α T κ * 2) ^ 16 * T ^ 4 * C_32)

private lemma tmNoiseAC_def (α lam T C_E : ℝ) (R : ℕ) (κ C_32 : ℝ) :
    tmNoiseAC α lam T C_E R κ C_32 =
      2 ^ 32 *
        (DiscreteHeat.discreteRosenthalConst 4 * (16 : ℝ) ^ 16 *
            (noiseCovConst lam C_E R * 2 * tmCtm α * noiseCexp1 α T κ *
              (4 * T ^ (1 / 4 : ℝ))) ^ 16 * C_32 +
          DiscreteHeat.discreteRosenthalConst 4 * (16 : ℝ) ^ 16 *
            (noiseCovConst lam C_E R * tmCn α * noiseCexp1 α T κ * 2) ^ 16 * T ^ 4 * C_32) := rfl

/-- Subleading `(N^13)⁻¹` temporal `L^32` constant for the stochastic noise Duhamel term. -/
private noncomputable def tmNoiseBC (α T C_D C_xi κ C_32 : ℝ) : ℝ :=
  2 ^ 33 * (DiscreteHeat.discreteRosenthalConst 4 * C_xi ^ 32 * 2 ^ 32 * noiseCSup α C_D *
    (4 * (T + 1) * noiseCexp2 α T κ * C_32 * Real.exp (32 * κ)))

private lemma tmNoiseBC_def (α T C_D C_xi κ C_32 : ℝ) :
    tmNoiseBC α T C_D C_xi κ C_32 =
      2 ^ 33 * (DiscreteHeat.discreteRosenthalConst 4 * C_xi ^ 32 * 2 ^ 32 * noiseCSup α C_D *
        (4 * (T + 1) * noiseCexp2 α T κ * C_32 * Real.exp (32 * κ))) := rfl

/-- Positive-time spatial `L^32` constant for the initial Duhamel term from `a₀ + rMin`. -/
private noncomputable def posInitSpC (α T rMin κ C_32 : ℝ) : ℝ :=
  let Cl1 := (19 + 2 * spCexp5 α T κ) * spCsp α ^ (5 / 8 : ℝ) +
    2 * spCexp5 α T κ * (T + 1) ^ (15 / 32 : ℝ)
  (2 * Cl1 * rMin ^ (-(15 / 32 : ℝ))) ^ 32 * C_32

private lemma posInitSpC_def (α T rMin κ C_32 : ℝ) :
    posInitSpC α T rMin κ C_32 =
      (2 * ((19 + 2 * spCexp5 α T κ) * spCsp α ^ (5 / 8 : ℝ) +
        2 * spCexp5 α T κ * (T + 1) ^ (15 / 32 : ℝ)) * rMin ^ (-(15 / 32 : ℝ))) ^ 32 *
        C_32 := rfl

/-- Positive-time temporal `L^32` constant for the initial Duhamel term from `a₀ + rMin`. -/
private noncomputable def posInitTmC (α T rMin κ C_32 : ℝ) : ℝ :=
  (tmCl1 α T κ * rMin ^ (-(15 / 32 : ℝ))) ^ 32 * C_32

private lemma posInitTmC_def (α T rMin κ C_32 : ℝ) :
    posInitTmC α T rMin κ C_32 = (tmCl1 α T κ * rMin ^ (-(15 / 32 : ℝ))) ^ 32 * C_32 := rfl

/-- Combined near-stationary temporal leading `(s₂ - s₁)^4` constant. -/
private noncomputable def nearStatTmA
    (α lam T C_D C_E : ℝ) (R : ℕ) (κ C_32 κ₀ C₀ : ℝ) : ℝ :=
  4 ^ 32 * (tmInitAC α T κ₀ C₀ + tmDriftC α T C_D κ C_32 + tmNoiseAC α lam T C_E R κ C_32)

private lemma nearStatTmA_def
    (α lam T C_D C_E : ℝ) (R : ℕ) (κ C_32 κ₀ C₀ : ℝ) :
    nearStatTmA α lam T C_D C_E R κ C_32 κ₀ C₀ =
      4 ^ 32 * (tmInitAC α T κ₀ C₀ + tmDriftC α T C_D κ C_32 +
        tmNoiseAC α lam T C_E R κ C_32) := rfl

/-- Combined near-stationary temporal subleading `(N^13)⁻¹` constant. -/
private noncomputable def nearStatTmB (α T C_D C_xi κ C_32 κ₀ C₀ : ℝ) : ℝ :=
  4 ^ 32 * (tmInitBC α T κ₀ C₀ + tmNoiseBC α T C_D C_xi κ C_32)

private lemma nearStatTmB_def (α T C_D C_xi κ C_32 κ₀ C₀ : ℝ) :
    nearStatTmB α T C_D C_xi κ C_32 κ₀ C₀ =
      4 ^ 32 * (tmInitBC α T κ₀ C₀ + tmNoiseBC α T C_D C_xi κ C_32) := rfl

/-- Combined positive-time spatial `L^32` increment constant. -/
private noncomputable def posSpConst
    (α lam T C_D C_xi C_E : ℝ) (R : ℕ) (rMin κ C_32 : ℝ) : ℝ :=
  4 ^ 32 * (posInitSpC α T rMin κ C_32 + spDriftC α T C_D κ C_32 +
    spNoiseAC α lam T C_E R κ C_32 + spNoiseBC α T C_D C_xi κ C_32)

private lemma posSpConst_def
    (α lam T C_D C_xi C_E : ℝ) (R : ℕ) (rMin κ C_32 : ℝ) :
    posSpConst α lam T C_D C_xi C_E R rMin κ C_32 =
      4 ^ 32 * (posInitSpC α T rMin κ C_32 + spDriftC α T C_D κ C_32 +
        spNoiseAC α lam T C_E R κ C_32 + spNoiseBC α T C_D C_xi κ C_32) := rfl

/-- Combined positive-time temporal leading `(s₂ - s₁)^4` constant. -/
private noncomputable def posTmA
    (α lam T C_D C_E : ℝ) (R : ℕ) (rMin κ C_32 : ℝ) : ℝ :=
  4 ^ 32 * (posInitTmC α T rMin κ C_32 + tmDriftC α T C_D κ C_32 +
    tmNoiseAC α lam T C_E R κ C_32)

private lemma posTmA_def
    (α lam T C_D C_E : ℝ) (R : ℕ) (rMin κ C_32 : ℝ) :
    posTmA α lam T C_D C_E R rMin κ C_32 =
      4 ^ 32 * (posInitTmC α T rMin κ C_32 + tmDriftC α T C_D κ C_32 +
        tmNoiseAC α lam T C_E R κ C_32) := rfl

/-- Combined positive-time temporal subleading `(N^13)⁻¹` constant. -/
private noncomputable def posTmB (α T C_D C_xi κ C_32 : ℝ) : ℝ :=
  4 ^ 32 * tmNoiseBC α T C_D C_xi κ C_32

private lemma posTmB_def (α T C_D C_xi κ C_32 : ℝ) :
    posTmB α T C_D C_xi κ C_32 = 4 ^ 32 * tmNoiseBC α T C_D C_xi κ C_32 := rfl

private lemma tmInitAC_nonneg {α T κ₀ C₀ : ℝ} (hT : 0 < T) (hC0 : 0 ≤ C₀) :
    0 ≤ tmInitAC α T κ₀ C₀ := by
  dsimp only [tmInitAC]; positivity

private lemma tmInitBC_nonneg {α T κ₀ C₀ : ℝ}
    (hα : 0 < α) (hT : 0 < T) (hC0 : 0 ≤ C₀) :
    0 ≤ tmInitBC α T κ₀ C₀ := by
  dsimp only [tmInitBC]; positivity

private lemma tmCl1_nonneg {α T κ : ℝ} (hα : 0 < α) : 0 ≤ tmCl1 α T κ := by
  rw [tmCl1_def, tmCtm_def, spCexp5_def]
  have h0 : 0 < min 1 α := lt_min zero_lt_one hα
  positivity

private lemma tmDriftC_nonneg {α T C_D κ C_32 : ℝ} (hα : 0 < α) (hT : 0 < T)
    (hC32 : 0 ≤ C_32) : 0 ≤ tmDriftC α T C_D κ C_32 := by
  dsimp only [tmDriftC]
  rw [spCexp5_def]
  have h1 := tmCl1_nonneg (κ := κ) (T := T) hα
  positivity

private lemma tmNoiseAC_nonneg {α lam T C_E : ℝ} (hα : 0 < α) (hT : 0 < T)
    (hCE : 0 ≤ C_E) (R : ℕ) {κ C_32 : ℝ} (hC32 : 0 ≤ C_32) :
    0 ≤ tmNoiseAC α lam T C_E R κ C_32 := by
  dsimp only [tmNoiseAC]
  rw [tmCtm_def, tmCn_def]
  have h0 : 0 < min 1 α := lt_min zero_lt_one hα
  have h1 : 0 ≤ DiscreteHeat.discreteRosenthalConst 4 :=
    (DiscreteHeat.discreteRosenthalConst_pos 4).le
  have h2 : 0 ≤ noiseCovConst lam C_E R := noiseCovConst_nonneg lam hCE R
  have h3 : 0 ≤ noiseCexp1 α T κ := noiseCexp1_nonneg α T κ
  positivity

private lemma tmNoiseBC_nonneg {α T C_D C_xi κ C_32 : ℝ} (_hT : 0 < T)
    (hCD : 0 ≤ C_D) (hC32 : 0 ≤ C_32) :
    0 ≤ tmNoiseBC α T C_D C_xi κ C_32 := by
  dsimp only [tmNoiseBC]
  have h1 : 0 ≤ DiscreteHeat.discreteRosenthalConst 4 :=
    (DiscreteHeat.discreteRosenthalConst_pos 4).le
  have h2 : 0 ≤ noiseCSup α C_D := noiseCSup_nonneg α hCD
  have h3 : 0 ≤ noiseCexp2 α T κ := noiseCexp2_nonneg α T κ
  positivity

private lemma posInitSpC_nonneg {α T rMin κ C_32 : ℝ} (hα : 0 < α) (_hrMin : 0 < rMin)
    (hC32 : 0 ≤ C_32) : 0 ≤ posInitSpC α T rMin κ C_32 := by
  dsimp only [posInitSpC]
  rw [spCsp_def, spCexp5_def]
  have h0 : 0 < min 1 α := lt_min zero_lt_one hα
  positivity

private lemma posInitTmC_nonneg {α T rMin κ C_32 : ℝ} (hα : 0 < α)
    (hC32 : 0 ≤ C_32) : 0 ≤ posInitTmC α T rMin κ C_32 := by
  dsimp only [posInitTmC]
  have h1 := tmCl1_nonneg (κ := κ) (T := T) hα
  positivity

private lemma lintegral_time_add3_factor_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g h k : Ω → ℝ} {a1 b1 a2 a3 b3 dt4 invN E : ℝ}
    (hg : AEMeasurable g μ) (hh : AEMeasurable h μ) (hk : AEMeasurable k μ)
    (ha1 : 0 ≤ a1) (hb1 : 0 ≤ b1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (hb3 : 0 ≤ b3)
    (hdt4 : 0 ≤ dt4) (hinv : 0 ≤ invN) (hE : 0 ≤ E)
    (hfgk : ∀ᵐ om ∂μ, f om = g om + h om + k om)
    (hg_bd : ∫⁻ om, ENNReal.ofReal (|g om| ^ 32) ∂μ ≤
      ENNReal.ofReal ((a1 * dt4 + b1 * invN) * E))
    (hh_bd : ∫⁻ om, ENNReal.ofReal (|h om| ^ 32) ∂μ ≤
      ENNReal.ofReal ((a2 * dt4) * E))
    (hk_bd : ∫⁻ om, ENNReal.ofReal (|k om| ^ 32) ∂μ ≤
      ENNReal.ofReal ((a3 * dt4 + b3 * invN) * E)) :
    ∫⁻ om, ENNReal.ofReal (|f om| ^ 32) ∂μ ≤
      ENNReal.ofReal ((4 ^ 32 * (a1 + a2 + a3) * dt4 +
        4 ^ 32 * (b1 + b3) * invN) * E) := by
  have hsum := lintegral_rpow32_add3_le hg hh hk
    (mul_nonneg (add_nonneg (mul_nonneg ha1 hdt4) (mul_nonneg hb1 hinv)) hE)
    (mul_nonneg (mul_nonneg ha2 hdt4) hE)
    (mul_nonneg (add_nonneg (mul_nonneg ha3 hdt4) (mul_nonneg hb3 hinv)) hE)
    hg_bd hh_bd hk_bd
  refine (lintegral_mono_ae (hfgk.mono fun om hom ↦ ?_)).trans (hsum.trans ?_)
  · rw [hom]
  · refine ENNReal.ofReal_le_ofReal (le_of_eq ?_); ring

end TemporalAndPosConstants

section NearStationaryTimeAndCombined

private lemma nearStationary_time_rpow32 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T C_D C_xi C_E : ℝ} {R : ℕ}
    (hα : 0 < α) (hT : 0 < T) (hCD : 0 ≤ C_D) (_hCxi : 0 ≤ C_xi) (hCE : 0 ≤ C_E)
    {N : ℕ} (hN : 1 ≤ N)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {κ C_32 κ₀ C₀ κ_eff : ℝ}
    (hκ : 0 ≤ κ) (hC32 : 0 ≤ C_32) (hκ₀ : 0 ≤ κ₀) (hC₀ : 0 ≤ C₀)
    (hκ0_eff : κ₀ ≤ κ_eff) (h5k_eff : 5 * κ + 2 ≤ κ_eff)
    (hZ_ae : ∀ᵐ om ∂μ, ∃ Cω β : ℝ, 0 ≤ Cω ∧ 0 ≤ β ∧
      ∀ v ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ y : ℤ,
        |Z' v y om| ≤ Cω * Real.exp (β * |(y : ℝ)|))
    (hm_ae_of : ∀ {a₀ s₂ : ℝ}, 0 ≤ a₀ → a₀ ≤ s₂ → s₂ ≤ T →
      ∀ᵐ om ∂μ, ∃ Cω β : ℝ, 0 ≤ Cω ∧ 0 ≤ β ∧
        ∀ u ∈ Icc ((N : ℝ) ^ 2 * a₀) ((N : ℝ) ^ 2 * s₂), ∀ y : ℤ,
          |microscopicHeatMartingale α Z' D' u y om -
            microscopicHeatMartingale α Z' D' ((N : ℝ) ^ 2 * a₀) y om| ≤
            Cω * Real.exp (β * |(y : ℝ)|))
    (hduh : ∀ᵐ om ∂μ, ∀ a' b' τ' : ℝ, 0 ≤ a' → a' ≤ τ' → τ' ≤ b' →
      b' ≤ (N : ℝ) ^ 2 * T → ∀ y : ℤ,
        Z' τ' y om = duhamelInitTerm α a' τ' y (Z' a' · om) +
          duhamelDriftTerm α a' τ' y (D' · · om) +
          duhamelNoiseTerm α a' τ' y (microscopicHeatMartingale α Z' D' · · om))
    (hZ_32 : ∀ u ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ z : ℤ,
      Integrable (fun om ↦ |Z' u z om| ^ 32) μ ∧
      ∫ om, |Z' u z om| ^ 32 ∂μ ≤ C_32 * Real.exp (32 * κ * |(z : ℝ)| / (N : ℝ)))
    (hInit_14 : ∀ x y : ℤ,
      Integrable (fun om ↦ |Z 0 x om - Z 0 y om| ^ 32) μ ∧
      ∫ om, |Z 0 x om - Z 0 y om| ^ 32 ∂μ ≤
        C₀ * (|((x - y : ℤ) : ℝ)| / (N : ℝ)) ^ (14 : ℝ) *
          Real.exp (16 * κ₀ * (|(x : ℝ)| + |(y : ℝ)|) / (N : ℝ)))
    {s₁ s₂ : ℝ} (hs1 : 0 ≤ s₁) (hs12 : s₁ ≤ s₂) (hs2T : s₂ ≤ T) (x : ℤ) :
    let aTm := nearStatTmA α lam T C_D C_E R κ C_32 κ₀ C₀
    let bTm := nearStatTmB α T C_D C_xi κ C_32 κ₀ C₀
    Integrable
      (fun om ↦ |Z' ((N : ℝ) ^ 2 * s₂) x om - Z' ((N : ℝ) ^ 2 * s₁) x om| ^ 32) μ ∧
    ∫ om, |Z' ((N : ℝ) ^ 2 * s₂) x om - Z' ((N : ℝ) ^ 2 * s₁) x om| ^ 32 ∂μ ≤
      (aTm * (s₂ - s₁) ^ 4 + bTm * ((N : ℝ) ^ 13)⁻¹) *
        Real.exp (32 * κ_eff * |(x : ℝ)| / (N : ℝ)) := by
  intro aTm bTm
  have ha1 : 0 ≤ tmInitAC α T κ₀ C₀ := tmInitAC_nonneg hT hC₀
  have hb1 : 0 ≤ tmInitBC α T κ₀ C₀ := tmInitBC_nonneg hα hT hC₀
  have ha2 : 0 ≤ tmDriftC α T C_D κ C_32 := tmDriftC_nonneg hα hT hC32
  have ha3 : 0 ≤ tmNoiseAC α lam T C_E R κ C_32 := tmNoiseAC_nonneg hα hT hCE R hC32
  have hb3 : 0 ≤ tmNoiseBC α T C_D C_xi κ C_32 := tmNoiseBC_nonneg hT hCD hC32
  have haTm_nn : 0 ≤ aTm := by dsimp only [aTm]; rw [nearStatTmA_def]; positivity
  have hbTm_nn : 0 ≤ bTm := by dsimp only [bTm]; rw [nearStatTmB_def]; positivity
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  let b₁ : ℝ := (N : ℝ) ^ 2 * s₁
  let b₂ : ℝ := (N : ℝ) ^ 2 * s₂
  have hb1_nn : 0 ≤ b₁ := mul_nonneg (sq_nonneg _) hs1
  have hb12 : b₁ ≤ b₂ := mul_le_mul_of_nonneg_left hs12 (sq_nonneg _)
  have hb2T : b₂ ≤ (N : ℝ) ^ 2 * T := mul_le_mul_of_nonneg_left hs2T (sq_nonneg _)
  have hZ_diff_m : AEStronglyMeasurable (fun om ↦ Z' b₂ x om - Z' b₁ x om) μ :=
    (((hU.Z'_sm b₂ ⟨hb1_nn.trans hb12, hb2T⟩ x).measurable.mono (𝒢.le b₂) le_rfl).sub
      ((hU.Z'_sm b₁ ⟨hb1_nn, hb12.trans hb2T⟩ x).measurable.mono
        (𝒢.le b₁) le_rfl)).aestronglyMeasurable
  have hI_m :=
    (aemeasurable_duhamelInitTerm (b := b₂) hN hU le_rfl (hb1_nn.trans (hb12.trans hb2T))
      hZ_ae x).sub
      (aemeasurable_duhamelInitTerm (b := b₁) hN hU le_rfl
        (hb1_nn.trans (hb12.trans hb2T)) hZ_ae x)
  have hD_m := (aemeasurable_duhamelDriftTerm hα hN hCD hU le_rfl (hb1_nn.trans hb12) hb2T
    hZ_ae x).sub (aemeasurable_duhamelDriftTerm hα hN hCD hU le_rfl hb1_nn (hb12.trans hb2T)
    hZ_ae x)
  have hM_m := (aemeasurable_duhamelNoiseTerm hα hN hCD hU le_rfl (hb1_nn.trans hb12) hb2T
    hZ_ae hduh x).sub (aemeasurable_duhamelNoiseTerm hα hN hCD hU le_rfl hb1_nn (hb12.trans hb2T)
    hZ_ae hduh x)
  have hZ_s : ∀ u ∈ Icc ((N : ℝ) ^ 2 * 0) ((N : ℝ) ^ 2 * s₂), ∀ z : ℤ,
      Integrable (fun om ↦ |Z' u z om| ^ 32) μ ∧
      ∫ om, |Z' u z om| ^ 32 ∂μ ≤ C_32 * Real.exp (32 * κ * |(z : ℝ)| / (N : ℝ)) :=
    fun u hu z ↦ hZ_32 u (Icc_subset_Icc (by simp) hb2T hu) z
  have hI_bd := duhamelInitTerm_time_lintegral_rpow32_of_holder hα hT hN hU hs1 hs12 hs2T
    hκ₀ hC₀ hInit_14 hZ_ae x
  have hD_bd := duhamelDriftTerm_time_lintegral_rpow32_le hα hT hN hCD hU le_rfl hs1 hs12 hs2T
    hκ hC32 hZ_s hZ_ae x
  have hm_s := hm_ae_of le_rfl (hs1.trans hs12) hs2T
  have hM_bd := duhamelNoiseTerm_time_lintegral_rpow32_le hα hT hN hCD (by positivity) hCE hU
    le_rfl hs1 hs12 hs2T hκ hC32 hZ_s hm_s x
  rw [mul_zero] at hD_bd hM_bd
  have hdt4 : 0 ≤ (s₂ - s₁) ^ 4 := by positivity
  have hinv : 0 ≤ ((N : ℝ) ^ 13)⁻¹ := by positivity
  have hEeff : 0 ≤ Real.exp (32 * κ_eff * |(x : ℝ)| / (N : ℝ)) := (Real.exp_pos _).le
  have hExp_it : Real.exp (32 * κ₀ * |(x : ℝ)| / (N : ℝ)) ≤
      Real.exp (32 * κ_eff * |(x : ℝ)| / (N : ℝ)) := by gcongr
  have hExp_dr : Real.exp ((160 * κ + 64) * |(x : ℝ)| / (N : ℝ)) ≤
      Real.exp (32 * κ_eff * |(x : ℝ)| / (N : ℝ)) := by gcongr; linarith
  have hExp_ns : Real.exp ((32 * κ + 16) * |(x : ℝ)| / (N : ℝ)) ≤
      Real.exp (32 * κ_eff * |(x : ℝ)| / (N : ℝ)) := by gcongr; linarith
  have hI_bd' : ∫⁻ om, ENNReal.ofReal
      (|duhamelInitTerm α 0 b₂ x (Z' 0 · om) -
        duhamelInitTerm α 0 b₁ x (Z' 0 · om)| ^ 32) ∂μ ≤
      ENNReal.ofReal ((tmInitAC α T κ₀ C₀ * (s₂ - s₁) ^ 4 +
        tmInitBC α T κ₀ C₀ * ((N : ℝ) ^ 13)⁻¹) *
        Real.exp (32 * κ_eff * |(x : ℝ)| / (N : ℝ))) := by
    refine hI_bd.trans (ENNReal.ofReal_le_ofReal ?_)
    change (tmInitAC α T κ₀ C₀ * (s₂ - s₁) ^ 4 +
      tmInitBC α T κ₀ C₀ * ((N : ℝ) ^ 13)⁻¹) * _ ≤ _
    exact mul_le_mul_of_nonneg_left hExp_it (by positivity)
  have hD_bd' : ∫⁻ om, ENNReal.ofReal
      (|duhamelDriftTerm α 0 b₂ x (D' · · om) -
        duhamelDriftTerm α 0 b₁ x (D' · · om)| ^ 32) ∂μ ≤
      ENNReal.ofReal ((tmDriftC α T C_D κ C_32 * (s₂ - s₁) ^ 4) *
        Real.exp (32 * κ_eff * |(x : ℝ)| / (N : ℝ))) := by
    refine hD_bd.trans (ENNReal.ofReal_le_ofReal ?_)
    change (tmDriftC α T C_D κ C_32 * (s₂ - s₁) ^ 4) * _ ≤ _
    exact mul_le_mul_of_nonneg_left hExp_dr (by positivity)
  have hM_bd' : ∫⁻ om, ENNReal.ofReal
      (|duhamelNoiseTerm α 0 b₂ x (microscopicHeatMartingale α Z' D' · · om) -
        duhamelNoiseTerm α 0 b₁ x (microscopicHeatMartingale α Z' D' · · om)| ^ 32) ∂μ ≤
      ENNReal.ofReal ((tmNoiseAC α lam T C_E R κ C_32 * (s₂ - s₁) ^ 4 +
        tmNoiseBC α T C_D C_xi κ C_32 * ((N : ℝ) ^ 13)⁻¹) *
        Real.exp (32 * κ_eff * |(x : ℝ)| / (N : ℝ))) := by
    refine hM_bd.trans (ENNReal.ofReal_le_ofReal ?_)
    change (tmNoiseAC α lam T C_E R κ C_32 * (s₂ - s₁) ^ 4 +
      tmNoiseBC α T C_D C_xi κ C_32 * ((N : ℝ) ^ 13)⁻¹) * _ ≤ _
    exact mul_le_mul_of_nonneg_left hExp_ns (by positivity)
  have haTm_eq : aTm = 4 ^ 32 * (tmInitAC α T κ₀ C₀ + tmDriftC α T C_D κ C_32 +
      tmNoiseAC α lam T C_E R κ C_32) := rfl
  have hbTm_eq : bTm = 4 ^ 32 * (tmInitBC α T κ₀ C₀ + tmNoiseBC α T C_D C_xi κ C_32) := rfl
  have hlin_Z' := lintegral_time_add3_factor_le hI_m hD_m hM_m ha1 hb1 ha2 ha3 hb3 hdt4 hinv hEeff
    (diff_Z'_time_eq_sum_diffs hduh le_rfl hb1_nn hb12 hb2T x) hI_bd' hD_bd' hM_bd'
  rw [← haTm_eq, ← hbTm_eq] at hlin_Z'
  exact integrable_and_integral_pow_le_of_lintegral
    (mul_nonneg (add_nonneg (mul_nonneg haTm_nn hdt4) (mul_nonneg hbTm_nn hinv)) hEeff)
    hZ_diff_m hlin_Z'

private lemma upgraded_Z_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {α lam T : ℝ} {N : ℕ} {μ : Measure Ω} {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R) :
    ∀ᵐ om ∂μ, ∀ τ x, Z' τ x om = Z τ x om := by
  rw [ae_iff]
  have hsub : {om | ¬∀ τ x, Z' τ x om = Z τ x om} ⊆ Goodᶜ := fun om hom hG ↦
    hom fun τ x ↦ hU.Z'_eq τ x om hG
  exact measure_mono_null hsub hU.good_null

private lemma ae_transfer_Z'_moment_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {q : ℕ} {B : ℝ} (heq : f =ᵐ[μ] g)
    (hf_int : Integrable (fun om ↦ |f om| ^ q) μ)
    (hf_bd : ∫ om, |f om| ^ q ∂μ ≤ B) :
    Integrable (fun om ↦ |g om| ^ q) μ ∧ ∫ om, |g om| ^ q ∂μ ≤ B := by
  have hpow : (fun om ↦ |f om| ^ q) =ᵐ[μ] (fun om ↦ |g om| ^ q) :=
    heq.mono fun om (hom : f om = g om) ↦ by dsimp only; rw [hom]
  exact ⟨hf_int.congr hpow, (integral_congr_ae hpow.symm).trans_le hf_bd⟩

/-- Eventual uniform-in-`N` near-stationary $L^{32}$ moment, spatial increment, and temporal
increment bounds for `Z` on $[0, T]$. -/
theorem eventually_nearStationary_spaceTime_bounds
    {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)}
    {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ}
    {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    {z₀ : C(ℝ, ℝ)}
    (hSemi : HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E)
    (hMom : HasMicroscopicMomentBoundsOn 0 T P Z)
    (hInit : HasMicroscopicNearStationaryInit P Z z₀) :
    ∃ (κ A_sp A_tm B_tm C_32 : ℝ),
      0 ≤ κ ∧ 0 ≤ A_sp ∧ 0 ≤ A_tm ∧ 0 ≤ B_tm ∧ 0 ≤ C_32 ∧
      ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧
        (∀ s ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
          Integrable (fun om ↦ |Z N ((N : ℝ) ^ 2 * s) x om| ^ 32) (P N) ∧
          ∫ om, |Z N ((N : ℝ) ^ 2 * s) x om| ^ 32 ∂P N ≤
            C_32 * Real.exp (32 * κ * |(x : ℝ)| / (N : ℝ))) ∧
        (∀ s ∈ Icc (0 : ℝ) T, ∀ x x' : ℤ,
          Integrable (fun om ↦
            |Z N ((N : ℝ) ^ 2 * s) x' om - Z N ((N : ℝ) ^ 2 * s) x om| ^ 32) (P N) ∧
          ∫ om, |Z N ((N : ℝ) ^ 2 * s) x' om - Z N ((N : ℝ) ^ 2 * s) x om| ^ 32 ∂P N ≤
            A_sp * (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ 8 *
              (Real.exp (32 * κ * |(x' : ℝ)| / (N : ℝ)) +
                Real.exp (32 * κ * |(x : ℝ)| / (N : ℝ)))) ∧
        (∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ T → ∀ x : ℤ,
          Integrable (fun om ↦
            |Z N ((N : ℝ) ^ 2 * s₂) x om - Z N ((N : ℝ) ^ 2 * s₁) x om| ^ 32) (P N) ∧
          ∫ om, |Z N ((N : ℝ) ^ 2 * s₂) x om -
              Z N ((N : ℝ) ^ 2 * s₁) x om| ^ 32 ∂P N ≤
            (A_tm * (s₂ - s₁) ^ 4 + B_tm * ((N : ℝ) ^ 13)⁻¹) *
              Real.exp (32 * κ * |(x : ℝ)| / (N : ℝ))) := by
  obtain ⟨C_D, C_xi, C_E, R, hCD, hCxi, hCE, hU_ev⟩ :=
    eventually_exists_upgraded_microscopicHeat hT hSemi
  obtain ⟨κ₂, hκ₂, C₂, hC₂, hMom2_ev⟩ := hMom 1 (by omega)
  obtain ⟨κ₃₂, hκ₃₂, C₃₂, hC₃₂, hMom32_ev⟩ := hMom 16 (by omega)
  obtain ⟨κ_sp, hκsp, C_sp, hCsp, hInit_sp_ev⟩ :=
    hInit.init_holder 16 (by omega) (1 / 4 : ℝ) ⟨by norm_num, by norm_num⟩
  obtain ⟨κ_tm, hκtm, C_tm, hCtm, hInit_14_ev⟩ :=
    hInit.init_holder 16 (by omega) (7 / 16 : ℝ) ⟨by norm_num, by norm_num⟩
  let κ_eff : ℝ := max (max κ_sp κ_tm) (5 * κ₃₂ + 2)
  have hκ_eff_nn : 0 ≤ κ_eff := le_trans (by positivity) (le_max_right _ _)
  let A_sp : ℝ := nearStatSpConst α lam T C_D C_xi C_E R κ₃₂ C₃₂ κ_sp C_sp
  let A_tm : ℝ := nearStatTmA α lam T C_D C_E R κ₃₂ C₃₂ κ_tm C_tm
  let B_tm : ℝ := nearStatTmB α T C_D C_xi κ₃₂ C₃₂ κ_tm C_tm
  have hAsp_nn : 0 ≤ A_sp :=
    nearStatSpConst_nonneg hα hT hCD hCxi hCE R hκ₃₂ hC₃₂ hCsp
  have hAtm_nn : 0 ≤ A_tm := by
    dsimp only [A_tm]; rw [nearStatTmA_def]
    have h1 := tmInitAC_nonneg (α := α) (κ₀ := κ_tm) hT hCtm
    have h2 := tmDriftC_nonneg (C_D := C_D) (κ := κ₃₂) hα hT hC₃₂
    have h3 := tmNoiseAC_nonneg (lam := lam) (κ := κ₃₂) hα hT hCE R hC₃₂
    positivity
  have hBtm_nn : 0 ≤ B_tm := by
    dsimp only [B_tm]; rw [nearStatTmB_def]
    have h1 := tmInitBC_nonneg (κ₀ := κ_tm) hα hT hCtm
    have h2 := tmNoiseBC_nonneg (α := α) (C_xi := C_xi) (κ := κ₃₂) hT hCD hC₃₂
    positivity
  refine ⟨κ_eff, A_sp, A_tm, B_tm, C₃₂,
    hκ_eff_nn, hAsp_nn, hAtm_nn, hBtm_nn, hC₃₂, ?_⟩
  filter_upwards [hU_ev, hMom2_ev, hMom32_ev, hInit_sp_ev, hInit_14_ev] with N
    ⟨hN, Good, Z', D', E', hU⟩ hM2 hM32 hIsp hItm
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hZZ' : ∀ᵐ om ∂P N, ∀ τ x, Z' τ x om = Z N τ x om := upgraded_Z_ae_eq hU
  have hZ'_bd2 : ∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ x : ℤ,
      Integrable (fun om ↦ |Z' τ x om| ^ 2) (P N) ∧
      ∫ om, |Z' τ x om| ^ 2 ∂P N ≤
        C₂ * Real.exp (2 * κ₂ * |(x : ℝ)|) := fun τ hτ x ↦ by
    let t : ℝ := τ / (N : ℝ) ^ 2
    have ht : t ∈ Icc (0 : ℝ) T := ⟨div_nonneg hτ.1 (sq_nonneg _),
      (div_le_iff₀' (sq_pos_of_pos hN_pos)).mpr hτ.2⟩
    have htau_eq : (N : ℝ) ^ 2 * t = τ := by
      dsimp only [t]; field_simp [hN_pos.ne']
    have horig := hM2 t ht x
    rw [htau_eq] at horig
    have horig1 : Integrable (fun om ↦ |Z N τ x om| ^ 2) (P N) := by
      convert horig.1 using 2
    have horig2 : ∫ om, |Z N τ x om| ^ 2 ∂P N ≤
        C₂ * Real.exp (2 * κ₂ * |(x : ℝ)| / (N : ℝ)) := by
      convert horig.2 using 2; norm_num
    have htr := ae_transfer_Z'_moment_le (hZZ'.mono fun om hom ↦ (hom τ x).symm)
      horig1 horig2
    refine ⟨htr.1, htr.2.trans ?_⟩
    gcongr; exact div_le_self (by positivity) hN_ge1
  have hdec := exists_ae_exp_growth_and_duhamel_of_upgraded hα hT hN hCD hCE hU hC₂ hκ₂
    (fun τ hτ x ↦ (hZ'_bd2 τ hτ x).1) (fun τ hτ x ↦ (hZ'_bd2 τ hτ x).2)
  obtain ⟨hZ_ae, hm_ae_of, hduh⟩ := decomp_extract_ae_bounds hκ₂
    (hdec.mono fun om ⟨Cω, hCω, hbd, hduh⟩ ↦ ⟨Cω, hCω, hbd, fun a b τ ha hab htb hb y ↦ by
      rw [duhamelInitTerm_def, duhamelDriftTerm_def, duhamelNoiseTerm_def, ← add_assoc]
      exact hduh a b τ ha hab htb hb y⟩)
  have hZ'_bd32 : ∀ u ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ z : ℤ,
      Integrable (fun om ↦ |Z' u z om| ^ 32) (P N) ∧
      ∫ om, |Z' u z om| ^ 32 ∂P N ≤
        C₃₂ * Real.exp (32 * κ₃₂ * |(z : ℝ)| / (N : ℝ)) :=
    fun u hu z ↦ by
      let t : ℝ := u / (N : ℝ) ^ 2
      have ht : t ∈ Icc (0 : ℝ) T := ⟨div_nonneg hu.1 (sq_nonneg _),
        (div_le_iff₀' (sq_pos_of_pos hN_pos)).mpr hu.2⟩
      have hu_eq : (N : ℝ) ^ 2 * t = u := by
        dsimp only [t]; field_simp [hN_pos.ne']
      have horig := hM32 t ht z
      rw [hu_eq] at horig
      exact ae_transfer_Z'_moment_le (hZZ'.mono fun om hom ↦ (hom u z).symm)
        (by convert horig.1 using 2) (by convert horig.2 using 2; norm_num)
  have hIsp' : ∀ x y : ℤ, Integrable (fun om ↦ |Z N 0 x om - Z N 0 y om| ^ 32) (P N) ∧
      ∫ om, |Z N 0 x om - Z N 0 y om| ^ 32 ∂P N ≤
        C_sp * (|((x - y : ℤ) : ℝ)| / (N : ℝ)) ^ (32 * (1 / 4 : ℝ)) *
          Real.exp (16 * κ_sp * (|(x : ℝ)| + |(y : ℝ)|) / (N : ℝ)) := fun x y ↦ by
    have ho := hIsp x y
    exact ⟨by convert ho.2.2.1 using 2,
      (by convert ho.2.2.2 using 2; norm_num :
        ∫ om, |Z N 0 x om - Z N 0 y om| ^ 32 ∂P N ≤ _)⟩
  have hItm' : ∀ x y : ℤ, Integrable (fun om ↦ |Z N 0 x om - Z N 0 y om| ^ 32) (P N) ∧
      ∫ om, |Z N 0 x om - Z N 0 y om| ^ 32 ∂P N ≤
        C_tm * (|((x - y : ℤ) : ℝ)| / (N : ℝ)) ^ (14 : ℝ) *
          Real.exp (16 * κ_tm * (|(x : ℝ)| + |(y : ℝ)|) / (N : ℝ)) := fun x y ↦ by
    have ho := hItm x y
    refine ⟨by convert ho.2.2.1 using 2, ?_⟩
    convert ho.2.2.2 using 2; norm_num
  refine ⟨hN, fun s hs x ↦ ?_, fun s hs x x' ↦ ?_, fun s₁ s₂ hs1 hs12 hs2T x ↦ ?_⟩
  · have hm := hM32 s hs x
    refine ⟨by convert hm.1 using 2, ?_⟩
    refine (by convert hm.2 using 2; norm_num :
      ∫ om, |Z N ((N : ℝ) ^ 2 * s) x om| ^ 32 ∂P N ≤
        C₃₂ * Real.exp (32 * κ₃₂ * |(x : ℝ)| / (N : ℝ))).trans ?_
    have hk_le : κ₃₂ ≤ κ_eff := le_trans (by linarith) (le_max_right _ _)
    gcongr
  · have hsp := nearStationary_space_rpow32 (κ_eff := κ_eff) hα hT hCD hCxi hCE hN hU
      hκ₃₂ hC₃₂ hκsp hCsp (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
      hZ_ae (@hm_ae_of) hduh hZ'_bd32 hIsp' hs x x'
    exact ae_transfer_Z'_moment_le
      (hZZ'.mono fun om hom ↦ by rw [hom ((N : ℝ) ^ 2 * s) x', hom ((N : ℝ) ^ 2 * s) x])
      hsp.1 hsp.2
  · have htm := nearStationary_time_rpow32 (κ_eff := κ_eff) hα hT hCD hCxi hCE hN hU
      hκ₃₂ hC₃₂ hκtm hCtm (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
      hZ_ae (@hm_ae_of) hduh hZ'_bd32 hItm' hs1 hs12 hs2T x
    exact ae_transfer_Z'_moment_le
      (hZZ'.mono fun om hom ↦ by rw [hom ((N : ℝ) ^ 2 * s₂) x, hom ((N : ℝ) ^ 2 * s₁) x])
      htm.1 htm.2

end NearStationaryTimeAndCombined

section PositiveTimeSpaceTime

private lemma pos_space_rpow32 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T C_D C_xi C_E : ℝ} {R : ℕ}
    (hα : 0 < α) (hT : 0 < T) (hCD : 0 ≤ C_D) (_hCxi : 0 ≤ C_xi) (hCE : 0 ≤ C_E)
    {N : ℕ} (hN : 1 ≤ N)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {ε κ C_32 : ℝ} (hε : 0 < ε) (hεT : ε ≤ T) (hκ : 0 ≤ κ) (hC32 : 0 ≤ C_32)
    (hZ_ae : ∀ᵐ om ∂μ, ∃ Cω β : ℝ, 0 ≤ Cω ∧ 0 ≤ β ∧
      ∀ v ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ y : ℤ,
        |Z' v y om| ≤ Cω * Real.exp (β * |(y : ℝ)|))
    (hm_ae_of : ∀ {a₀ s₂ : ℝ}, 0 ≤ a₀ → a₀ ≤ s₂ → s₂ ≤ T →
      ∀ᵐ om ∂μ, ∃ Cω β : ℝ, 0 ≤ Cω ∧ 0 ≤ β ∧
        ∀ u ∈ Icc ((N : ℝ) ^ 2 * a₀) ((N : ℝ) ^ 2 * s₂), ∀ y : ℤ,
          |microscopicHeatMartingale α Z' D' u y om -
            microscopicHeatMartingale α Z' D' ((N : ℝ) ^ 2 * a₀) y om| ≤
            Cω * Real.exp (β * |(y : ℝ)|))
    (hduh : ∀ᵐ om ∂μ, ∀ a' b' τ' : ℝ, 0 ≤ a' → a' ≤ τ' → τ' ≤ b' →
      b' ≤ (N : ℝ) ^ 2 * T → ∀ y : ℤ,
        Z' τ' y om = duhamelInitTerm α a' τ' y (Z' a' · om) +
          duhamelDriftTerm α a' τ' y (D' · · om) +
          duhamelNoiseTerm α a' τ' y (microscopicHeatMartingale α Z' D' · · om))
    (hZ_32 : ∀ u ∈ Icc ((N : ℝ) ^ 2 * (ε / 2)) ((N : ℝ) ^ 2 * T), ∀ z : ℤ,
      Integrable (fun om ↦ |Z' u z om| ^ 32) μ ∧
      ∫ om, |Z' u z om| ^ 32 ∂μ ≤ C_32 * Real.exp (32 * κ * |(z : ℝ)| / (N : ℝ)))
    {s : ℝ} (hs : s ∈ Icc ε T) (x x' : ℤ) :
    let aSp := posSpConst α lam T C_D C_xi C_E R (ε / 2) κ C_32
    Integrable
      (fun om ↦ |Z' ((N : ℝ) ^ 2 * s) x' om - Z' ((N : ℝ) ^ 2 * s) x om| ^ 32) μ ∧
    ∫ om, |Z' ((N : ℝ) ^ 2 * s) x' om - Z' ((N : ℝ) ^ 2 * s) x om| ^ 32 ∂μ ≤
      aSp * (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ 8 *
        (Real.exp (32 * (5 * κ + 2) * |(x' : ℝ)| / (N : ℝ)) +
          Real.exp (32 * (5 * κ + 2) * |(x : ℝ)| / (N : ℝ))) := by
  intro aSp
  have hrMin : 0 < ε / 2 := half_pos hε
  have hc1 : 0 ≤ posInitSpC α T (ε / 2) κ C_32 := posInitSpC_nonneg hα hrMin hC32
  have hc2 : 0 ≤ spDriftC α T C_D κ C_32 := by
    rw [spDriftC_def, spCsp_def, spCexp5_def]
    have h0 : 0 < min 1 α := lt_min zero_lt_one hα
    positivity
  have hc3 : 0 ≤ spNoiseAC α lam T C_E R κ C_32 := by
    rw [spNoiseAC_def, spCsp_def]
    have h0 : 0 < min 1 α := lt_min zero_lt_one hα
    have h1 : 0 ≤ DiscreteHeat.discreteRosenthalConst 4 :=
      (DiscreteHeat.discreteRosenthalConst_pos 4).le
    have h2 : 0 ≤ noiseCovConst lam C_E R := noiseCovConst_nonneg lam hCE R
    have h3 : 0 ≤ noiseCexp1 α T κ := noiseCexp1_nonneg α T κ
    positivity
  have hc4 : 0 ≤ spNoiseBC α T C_D C_xi κ C_32 := by
    rw [spNoiseBC_def]
    have h1 : 0 ≤ DiscreteHeat.discreteRosenthalConst 4 :=
      (DiscreteHeat.discreteRosenthalConst_pos 4).le
    have h2 : 0 ≤ noiseCSup α C_D := noiseCSup_nonneg α hCD
    have h3 : 0 ≤ noiseCexp2 α T κ := noiseCexp2_nonneg α T κ
    positivity
  have haSp_nn : 0 ≤ aSp := by dsimp only [aSp]; rw [posSpConst_def]; positivity
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  let a : ℝ := (N : ℝ) ^ 2 * (ε / 2)
  let b : ℝ := (N : ℝ) ^ 2 * s
  have ha0 : 0 ≤ a := mul_nonneg (sq_nonneg _) hrMin.le
  have hab : a ≤ b := mul_le_mul_of_nonneg_left (by linarith [hs.1]) (sq_nonneg _)
  have hbT : b ≤ (N : ℝ) ^ 2 * T := mul_le_mul_of_nonneg_left hs.2 (sq_nonneg _)
  have hZb_m : ∀ z : ℤ, Measurable (Z' b z) := fun z ↦
    (hU.Z'_sm b ⟨ha0.trans hab, hbT⟩ z).measurable.mono (𝒢.le b) le_rfl
  have hZ_diff_m : AEStronglyMeasurable (fun om ↦ Z' b x' om - Z' b x om) μ :=
    ((hZb_m x').sub (hZb_m x)).aestronglyMeasurable
  rcases eq_or_ne x x' with rfl | hne
  · have hzero : ∀ om, |Z' b x om - Z' b x om| ^ 32 = 0 := fun om ↦ by simp [sub_self]
    refine ⟨(integrable_zero _ _ _).congr (.of_forall fun om ↦ (hzero om).symm), ?_⟩
    change ∫ om, |Z' b x om - Z' b x om| ^ 32 ∂μ ≤ _
    rw [show (fun om ↦ |Z' b x om - Z' b x om| ^ 32) = fun _ ↦ 0 from funext hzero,
      integral_const, smul_eq_mul, mul_zero]
    positivity
  · have hI_m := (aemeasurable_duhamelInitTerm (b := b) hN hU ha0 (hab.trans hbT) hZ_ae x').sub
      (aemeasurable_duhamelInitTerm (b := b) hN hU ha0 (hab.trans hbT) hZ_ae x)
    have hD_m := (aemeasurable_duhamelDriftTerm hα hN hCD hU ha0 hab hbT hZ_ae x').sub
      (aemeasurable_duhamelDriftTerm hα hN hCD hU ha0 hab hbT hZ_ae x)
    have hM_m := (aemeasurable_duhamelNoiseTerm hα hN hCD hU ha0 hab hbT hZ_ae hduh x').sub
      (aemeasurable_duhamelNoiseTerm hα hN hCD hU ha0 hab hbT hZ_ae hduh x)
    have hZa_32 : ∀ z : ℤ,
        Integrable (fun om ↦ |Z' ((N : ℝ) ^ 2 * (ε / 2)) z om| ^ 32) μ ∧
        ∫ om, |Z' ((N : ℝ) ^ 2 * (ε / 2)) z om| ^ 32 ∂μ ≤
          C_32 * Real.exp (32 * κ * |(z : ℝ)| / (N : ℝ)) := fun z ↦
      hZ_32 ((N : ℝ) ^ 2 * (ε / 2)) ⟨le_rfl, mul_le_mul_of_nonneg_left
        (by linarith [hs.1, hs.2]) (sq_nonneg _)⟩ z
    have hZ_s : ∀ u ∈ Icc ((N : ℝ) ^ 2 * (ε / 2)) ((N : ℝ) ^ 2 * s), ∀ z : ℤ,
        Integrable (fun om ↦ |Z' u z om| ^ 32) μ ∧
        ∫ om, |Z' u z om| ^ 32 ∂μ ≤ C_32 * Real.exp (32 * κ * |(z : ℝ)| / (N : ℝ)) :=
      fun u hu z ↦ hZ_32 u (Icc_subset_Icc le_rfl hbT hu) z
    have hI_bd := duhamelInitTerm_space_lintegral_rpow32_of_pos hα hT hN hU hrMin.le hrMin
      (by linarith [hs.1]) hs.2 hκ hC32 hZa_32 hZ_ae x x'
    have hD_bd := duhamelDriftTerm_space_lintegral_rpow32_le hα hT hN hCD hU hrMin.le
      (by linarith [hs.1]) hs.2 hκ hC32 hZ_s hZ_ae x x'
    have hm_s := hm_ae_of hrMin.le (by linarith [hs.1]) hs.2
    have hM_bd := duhamelNoiseTerm_space_lintegral_rpow32_le hα hT hN hCD (by positivity) hCE hU
      hrMin.le (by linarith [hs.1]) hs.2 hκ hC32 hZ_s hm_s x x'
    have h_dX8_nn : 0 ≤ (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ 8 := by positivity
    have h_Eeff_nn : 0 ≤ Real.exp (32 * (5 * κ + 2) * |(x' : ℝ)| / (N : ℝ)) +
        Real.exp (32 * (5 * κ + 2) * |(x : ℝ)| / (N : ℝ)) := by positivity
    have hExp_160 : Real.exp ((160 * κ + 64) * |(x' : ℝ)| / (N : ℝ)) +
        Real.exp ((160 * κ + 64) * |(x : ℝ)| / (N : ℝ)) =
        Real.exp (32 * (5 * κ + 2) * |(x' : ℝ)| / (N : ℝ)) +
          Real.exp (32 * (5 * κ + 2) * |(x : ℝ)| / (N : ℝ)) := by ring_nf
    have hExp_ns : Real.exp ((32 * κ + 16) * |(x' : ℝ)| / (N : ℝ)) +
        Real.exp ((32 * κ + 16) * |(x : ℝ)| / (N : ℝ)) ≤
        Real.exp (32 * (5 * κ + 2) * |(x' : ℝ)| / (N : ℝ)) +
          Real.exp (32 * (5 * κ + 2) * |(x : ℝ)| / (N : ℝ)) := by gcongr <;> linarith
    have hI_bd' : ∫⁻ om, ENNReal.ofReal
        (|duhamelInitTerm α a b x' (Z' a · om) -
          duhamelInitTerm α a b x (Z' a · om)| ^ 32) ∂μ ≤
        ENNReal.ofReal (posInitSpC α T (ε / 2) κ C_32 *
          (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ 8 *
          (Real.exp (32 * (5 * κ + 2) * |(x' : ℝ)| / (N : ℝ)) +
            Real.exp (32 * (5 * κ + 2) * |(x : ℝ)| / (N : ℝ)))) := by
      refine hI_bd.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      change posInitSpC α T (ε / 2) κ C_32 * (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ 8 * _ = _
      rw [hExp_160]
    have hD_bd' : ∫⁻ om, ENNReal.ofReal
        (|duhamelDriftTerm α a b x' (D' · · om) -
          duhamelDriftTerm α a b x (D' · · om)| ^ 32) ∂μ ≤
        ENNReal.ofReal (spDriftC α T C_D κ C_32 *
          (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ 8 *
          (Real.exp (32 * (5 * κ + 2) * |(x' : ℝ)| / (N : ℝ)) +
            Real.exp (32 * (5 * κ + 2) * |(x : ℝ)| / (N : ℝ)))) := by
      refine hD_bd.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      change spDriftC α T C_D κ C_32 * (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ 8 * _ = _
      rw [hExp_160]
    have hM_bd' : ∫⁻ om, ENNReal.ofReal
        (|duhamelNoiseTerm α a b x' (microscopicHeatMartingale α Z' D' · · om) -
          duhamelNoiseTerm α a b x (microscopicHeatMartingale α Z' D' · · om)| ^ 32) ∂μ ≤
        ENNReal.ofReal ((spNoiseAC α lam T C_E R κ C_32 +
            spNoiseBC α T C_D C_xi κ C_32) *
          (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ 8 *
          (Real.exp (32 * (5 * κ + 2) * |(x' : ℝ)| / (N : ℝ)) +
            Real.exp (32 * (5 * κ + 2) * |(x : ℝ)| / (N : ℝ)))) := by
      refine hM_bd.trans (ENNReal.ofReal_le_ofReal ?_)
      have hinv := abs_sub_int_inv_rpow8_le hN x x' hne
      change (spNoiseAC α lam T C_E R κ C_32 * (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ 8 +
        spNoiseBC α T C_D C_xi κ C_32 * ((N : ℝ) ^ 13)⁻¹) * _ ≤ _
      have h1 : spNoiseAC α lam T C_E R κ C_32 * (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ 8 +
          spNoiseBC α T C_D C_xi κ C_32 * ((N : ℝ) ^ 13)⁻¹ ≤
          (spNoiseAC α lam T C_E R κ C_32 + spNoiseBC α T C_D C_xi κ C_32) *
            (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ 8 := by nlinarith
      calc _ ≤ ((spNoiseAC α lam T C_E R κ C_32 + spNoiseBC α T C_D C_xi κ C_32) *
              (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ 8) *
            (Real.exp (32 * (5 * κ + 2) * |(x' : ℝ)| / (N : ℝ)) +
              Real.exp (32 * (5 * κ + 2) * |(x : ℝ)| / (N : ℝ))) :=
            mul_le_mul h1 hExp_ns (by positivity) (by positivity)
        _ = _ := by ring
    have haSp_eq : aSp = 4 ^ 32 * (posInitSpC α T (ε / 2) κ C_32 + spDriftC α T C_D κ C_32 +
        spNoiseAC α lam T C_E R κ C_32 + spNoiseBC α T C_D C_xi κ C_32) := rfl
    have hlin_Z' := lintegral_add3_factor_le hI_m hD_m hM_m hc1 hc2 hc3 hc4 h_dX8_nn h_Eeff_nn
      (diff_Z'_eq_sum_diffs hduh ha0 hab hbT x x') hI_bd' hD_bd' hM_bd'
    rw [← haSp_eq] at hlin_Z'
    exact integrable_and_integral_pow_le_of_lintegral
      (mul_nonneg (mul_nonneg haSp_nn h_dX8_nn) h_Eeff_nn) hZ_diff_m hlin_Z'

private lemma pos_time_rpow32 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T C_D C_xi C_E : ℝ} {R : ℕ}
    (hα : 0 < α) (hT : 0 < T) (hCD : 0 ≤ C_D) (_hCxi : 0 ≤ C_xi) (hCE : 0 ≤ C_E)
    {N : ℕ} (hN : 1 ≤ N)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {ε κ C_32 : ℝ} (hε : 0 < ε) (hκ : 0 ≤ κ) (hC32 : 0 ≤ C_32)
    (hZ_ae : ∀ᵐ om ∂μ, ∃ Cω β : ℝ, 0 ≤ Cω ∧ 0 ≤ β ∧
      ∀ v ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ y : ℤ,
        |Z' v y om| ≤ Cω * Real.exp (β * |(y : ℝ)|))
    (hm_ae_of : ∀ {a₀ s₂ : ℝ}, 0 ≤ a₀ → a₀ ≤ s₂ → s₂ ≤ T →
      ∀ᵐ om ∂μ, ∃ Cω β : ℝ, 0 ≤ Cω ∧ 0 ≤ β ∧
        ∀ u ∈ Icc ((N : ℝ) ^ 2 * a₀) ((N : ℝ) ^ 2 * s₂), ∀ y : ℤ,
          |microscopicHeatMartingale α Z' D' u y om -
            microscopicHeatMartingale α Z' D' ((N : ℝ) ^ 2 * a₀) y om| ≤
            Cω * Real.exp (β * |(y : ℝ)|))
    (hduh : ∀ᵐ om ∂μ, ∀ a' b' τ' : ℝ, 0 ≤ a' → a' ≤ τ' → τ' ≤ b' →
      b' ≤ (N : ℝ) ^ 2 * T → ∀ y : ℤ,
        Z' τ' y om = duhamelInitTerm α a' τ' y (Z' a' · om) +
          duhamelDriftTerm α a' τ' y (D' · · om) +
          duhamelNoiseTerm α a' τ' y (microscopicHeatMartingale α Z' D' · · om))
    (hZ_32 : ∀ u ∈ Icc ((N : ℝ) ^ 2 * (ε / 2)) ((N : ℝ) ^ 2 * T), ∀ z : ℤ,
      Integrable (fun om ↦ |Z' u z om| ^ 32) μ ∧
      ∫ om, |Z' u z om| ^ 32 ∂μ ≤ C_32 * Real.exp (32 * κ * |(z : ℝ)| / (N : ℝ)))
    {s₁ s₂ : ℝ} (hs1 : ε ≤ s₁) (hs12 : s₁ ≤ s₂) (hs2T : s₂ ≤ T) (x : ℤ) :
    let aTm := posTmA α lam T C_D C_E R (ε / 2) κ C_32
    let bTm := posTmB α T C_D C_xi κ C_32
    Integrable
      (fun om ↦ |Z' ((N : ℝ) ^ 2 * s₂) x om - Z' ((N : ℝ) ^ 2 * s₁) x om| ^ 32) μ ∧
    ∫ om, |Z' ((N : ℝ) ^ 2 * s₂) x om - Z' ((N : ℝ) ^ 2 * s₁) x om| ^ 32 ∂μ ≤
      (aTm * (s₂ - s₁) ^ 4 + bTm * ((N : ℝ) ^ 13)⁻¹) *
        Real.exp (32 * (5 * κ + 2) * |(x : ℝ)| / (N : ℝ)) := by
  intro aTm bTm
  have hrMin : 0 < ε / 2 := half_pos hε
  have ha1 : 0 ≤ posInitTmC α T (ε / 2) κ C_32 := posInitTmC_nonneg hα hC32
  have ha2 : 0 ≤ tmDriftC α T C_D κ C_32 := tmDriftC_nonneg hα hT hC32
  have ha3 : 0 ≤ tmNoiseAC α lam T C_E R κ C_32 := tmNoiseAC_nonneg hα hT hCE R hC32
  have hb3 : 0 ≤ tmNoiseBC α T C_D C_xi κ C_32 := tmNoiseBC_nonneg hT hCD hC32
  have haTm_nn : 0 ≤ aTm := by dsimp only [aTm]; rw [posTmA_def]; positivity
  have hbTm_nn : 0 ≤ bTm := by dsimp only [bTm]; rw [posTmB_def]; positivity
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  let a : ℝ := (N : ℝ) ^ 2 * (ε / 2)
  let b₁ : ℝ := (N : ℝ) ^ 2 * s₁
  let b₂ : ℝ := (N : ℝ) ^ 2 * s₂
  have ha0 : 0 ≤ a := mul_nonneg (sq_nonneg _) hrMin.le
  have hab1 : a ≤ b₁ := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have hb12 : b₁ ≤ b₂ := mul_le_mul_of_nonneg_left hs12 (sq_nonneg _)
  have hb2T : b₂ ≤ (N : ℝ) ^ 2 * T := mul_le_mul_of_nonneg_left hs2T (sq_nonneg _)
  have hZ_diff_m : AEStronglyMeasurable (fun om ↦ Z' b₂ x om - Z' b₁ x om) μ :=
    (((hU.Z'_sm b₂ ⟨ha0.trans (hab1.trans hb12), hb2T⟩ x).measurable.mono
        (𝒢.le b₂) le_rfl).sub
      ((hU.Z'_sm b₁ ⟨ha0.trans hab1, hb12.trans hb2T⟩ x).measurable.mono
        (𝒢.le b₁) le_rfl)).aestronglyMeasurable
  have hI_m := (aemeasurable_duhamelInitTerm (b := b₂) hN hU ha0
    ((hab1.trans hb12).trans hb2T) hZ_ae x).sub
    (aemeasurable_duhamelInitTerm (b := b₁) hN hU ha0 ((hab1.trans hb12).trans hb2T) hZ_ae x)
  have hD_m := (aemeasurable_duhamelDriftTerm hα hN hCD hU ha0 (hab1.trans hb12) hb2T hZ_ae x).sub
    (aemeasurable_duhamelDriftTerm hα hN hCD hU ha0 hab1 (hb12.trans hb2T) hZ_ae x)
  have hM_m := (aemeasurable_duhamelNoiseTerm hα hN hCD hU ha0 (hab1.trans hb12) hb2T
    hZ_ae hduh x).sub (aemeasurable_duhamelNoiseTerm hα hN hCD hU ha0 hab1 (hb12.trans hb2T)
    hZ_ae hduh x)
  have hZa_32 : ∀ z : ℤ, Integrable (fun om ↦ |Z' a z om| ^ 32) μ ∧
      ∫ om, |Z' a z om| ^ 32 ∂μ ≤
        C_32 * Real.exp (32 * κ * |(z : ℝ)| / (N : ℝ)) := fun z ↦
    hZ_32 a ⟨le_rfl, mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)⟩ z
  have hZ_s : ∀ u ∈ Icc ((N : ℝ) ^ 2 * (ε / 2)) ((N : ℝ) ^ 2 * s₂), ∀ z : ℤ,
      Integrable (fun om ↦ |Z' u z om| ^ 32) μ ∧
      ∫ om, |Z' u z om| ^ 32 ∂μ ≤ C_32 * Real.exp (32 * κ * |(z : ℝ)| / (N : ℝ)) :=
    fun u hu z ↦ hZ_32 u (Icc_subset_Icc le_rfl hb2T hu) z
  have hI_bd := duhamelInitTerm_time_lintegral_rpow32_of_pos hα hT hN hU hrMin.le hrMin
    (by linarith) hs12 hs2T hκ hC32 hZa_32 hZ_ae x
  have hD_bd := duhamelDriftTerm_time_lintegral_rpow32_le hα hT hN hCD hU hrMin.le
    (by linarith) hs12 hs2T hκ hC32 hZ_s hZ_ae x
  have hm_s := hm_ae_of hrMin.le (by linarith) hs2T
  have hM_bd := duhamelNoiseTerm_time_lintegral_rpow32_le hα hT hN hCD (by positivity) hCE hU
    hrMin.le (by linarith) hs12 hs2T hκ hC32 hZ_s hm_s x
  have hdt4 : 0 ≤ (s₂ - s₁) ^ 4 := by positivity
  have hinv : 0 ≤ ((N : ℝ) ^ 13)⁻¹ := by positivity
  have hEeff : 0 ≤ Real.exp (32 * (5 * κ + 2) * |(x : ℝ)| / (N : ℝ)) := (Real.exp_pos _).le
  have hExp_160 : Real.exp ((160 * κ + 64) * |(x : ℝ)| / (N : ℝ)) =
      Real.exp (32 * (5 * κ + 2) * |(x : ℝ)| / (N : ℝ)) := by ring_nf
  have hExp_ns : Real.exp ((32 * κ + 16) * |(x : ℝ)| / (N : ℝ)) ≤
      Real.exp (32 * (5 * κ + 2) * |(x : ℝ)| / (N : ℝ)) := by gcongr; linarith
  have hI_bd' : ∫⁻ om, ENNReal.ofReal
      (|duhamelInitTerm α a b₂ x (Z' a · om) -
        duhamelInitTerm α a b₁ x (Z' a · om)| ^ 32) ∂μ ≤
      ENNReal.ofReal ((posInitTmC α T (ε / 2) κ C_32 * (s₂ - s₁) ^ 4 +
        0 * ((N : ℝ) ^ 13)⁻¹) * Real.exp (32 * (5 * κ + 2) * |(x : ℝ)| / (N : ℝ))) := by
    refine hI_bd.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    change posInitTmC α T (ε / 2) κ C_32 * (s₂ - s₁) ^ 4 * _ = _
    rw [zero_mul, add_zero, hExp_160]
  have hD_bd' : ∫⁻ om, ENNReal.ofReal
      (|duhamelDriftTerm α a b₂ x (D' · · om) -
        duhamelDriftTerm α a b₁ x (D' · · om)| ^ 32) ∂μ ≤
      ENNReal.ofReal ((tmDriftC α T C_D κ C_32 * (s₂ - s₁) ^ 4) *
        Real.exp (32 * (5 * κ + 2) * |(x : ℝ)| / (N : ℝ))) := by
    refine hD_bd.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    change (tmDriftC α T C_D κ C_32 * (s₂ - s₁) ^ 4) * _ = _
    rw [hExp_160]
  have hM_bd' : ∫⁻ om, ENNReal.ofReal
      (|duhamelNoiseTerm α a b₂ x (microscopicHeatMartingale α Z' D' · · om) -
        duhamelNoiseTerm α a b₁ x (microscopicHeatMartingale α Z' D' · · om)| ^ 32) ∂μ ≤
      ENNReal.ofReal ((tmNoiseAC α lam T C_E R κ C_32 * (s₂ - s₁) ^ 4 +
        tmNoiseBC α T C_D C_xi κ C_32 * ((N : ℝ) ^ 13)⁻¹) *
        Real.exp (32 * (5 * κ + 2) * |(x : ℝ)| / (N : ℝ))) := by
    refine hM_bd.trans (ENNReal.ofReal_le_ofReal ?_)
    change (tmNoiseAC α lam T C_E R κ C_32 * (s₂ - s₁) ^ 4 +
      tmNoiseBC α T C_D C_xi κ C_32 * ((N : ℝ) ^ 13)⁻¹) * _ ≤ _
    exact mul_le_mul_of_nonneg_left hExp_ns (by positivity)
  have haTm_eq : aTm = 4 ^ 32 * (posInitTmC α T (ε / 2) κ C_32 + tmDriftC α T C_D κ C_32 +
      tmNoiseAC α lam T C_E R κ C_32) := rfl
  have hbTm_eq : bTm = 4 ^ 32 * (0 + tmNoiseBC α T C_D C_xi κ C_32) := by
    dsimp only [bTm]; rw [posTmB_def, zero_add]
  have hlin_Z' := lintegral_time_add3_factor_le hI_m hD_m hM_m ha1 le_rfl ha2 ha3 hb3
    hdt4 hinv hEeff (diff_Z'_time_eq_sum_diffs hduh ha0 hab1 hb12 hb2T x) hI_bd' hD_bd' hM_bd'
  rw [← haTm_eq, ← hbTm_eq] at hlin_Z'
  exact integrable_and_integral_pow_le_of_lintegral
    (mul_nonneg (add_nonneg (mul_nonneg haTm_nn hdt4) (mul_nonneg hbTm_nn hinv)) hEeff)
    hZ_diff_m hlin_Z'

/-- Eventual uniform-in-`N` positive-time narrow-wedge $L^{32}$ moment, spatial increment, and
temporal increment bounds for `Z` on $[\varepsilon, T]$ ($0 < \varepsilon \le T$). -/
theorem eventually_narrowWedge_spaceTime_bounds
    {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)}
    {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ}
    {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    (hSemi : HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E)
    (hMom : HasMicroscopicNarrowWedgeMomentBounds T P Z)
    {ε : ℝ} (hε : 0 < ε) (hεT : ε ≤ T) :
    ∃ (κ A_sp A_tm B_tm C_32 : ℝ),
      0 ≤ κ ∧ 0 ≤ A_sp ∧ 0 ≤ A_tm ∧ 0 ≤ B_tm ∧ 0 ≤ C_32 ∧
      ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧
        (∀ s ∈ Icc ε T, ∀ x : ℤ,
          Integrable (fun om ↦ |Z N ((N : ℝ) ^ 2 * s) x om| ^ 32) (P N) ∧
          ∫ om, |Z N ((N : ℝ) ^ 2 * s) x om| ^ 32 ∂P N ≤
            C_32 * Real.exp (32 * κ * |(x : ℝ)| / (N : ℝ))) ∧
        (∀ s ∈ Icc ε T, ∀ x x' : ℤ,
          Integrable (fun om ↦
            |Z N ((N : ℝ) ^ 2 * s) x' om - Z N ((N : ℝ) ^ 2 * s) x om| ^ 32) (P N) ∧
          ∫ om, |Z N ((N : ℝ) ^ 2 * s) x' om - Z N ((N : ℝ) ^ 2 * s) x om| ^ 32 ∂P N ≤
            A_sp * (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ 8 *
              (Real.exp (32 * κ * |(x' : ℝ)| / (N : ℝ)) +
                Real.exp (32 * κ * |(x : ℝ)| / (N : ℝ)))) ∧
        (∀ s₁ s₂ : ℝ, ε ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ T → ∀ x : ℤ,
          Integrable (fun om ↦
            |Z N ((N : ℝ) ^ 2 * s₂) x om - Z N ((N : ℝ) ^ 2 * s₁) x om| ^ 32) (P N) ∧
          ∫ om, |Z N ((N : ℝ) ^ 2 * s₂) x om -
              Z N ((N : ℝ) ^ 2 * s₁) x om| ^ 32 ∂P N ≤
            (A_tm * (s₂ - s₁) ^ 4 + B_tm * ((N : ℝ) ^ 13)⁻¹) *
              Real.exp (32 * κ * |(x : ℝ)| / (N : ℝ))) := by
  obtain ⟨C_D, C_xi, C_E, R, hCD, hCxi, hCE, hU_ev⟩ :=
    eventually_exists_upgraded_microscopicHeat hT hSemi
  obtain ⟨κ₂, hκ₂, C₁, hC₁, hMom2_ev⟩ := hMom 1 (by omega)
  obtain ⟨κ₃₂, hκ₃₂, C₁₆, hC₁₆, hMom32_ev⟩ := hMom 16 (by omega)
  have hrMin : 0 < ε / 2 := half_pos hε
  let C_32 : ℝ := C₁₆ * ((ε / 2) ^ 16)⁻¹
  have hC32_nn : 0 ≤ C_32 := mul_nonneg hC₁₆ (by positivity)
  let κ_eff : ℝ := 5 * κ₃₂ + 2
  have hκ_eff_nn : 0 ≤ κ_eff := by dsimp only [κ_eff]; positivity
  let A_sp : ℝ := posSpConst α lam T C_D C_xi C_E R (ε / 2) κ₃₂ C_32
  let A_tm : ℝ := posTmA α lam T C_D C_E R (ε / 2) κ₃₂ C_32
  let B_tm : ℝ := posTmB α T C_D C_xi κ₃₂ C_32
  have hAsp_nn : 0 ≤ A_sp := by
    dsimp only [A_sp]; rw [posSpConst_def, spDriftC_def, spNoiseAC_def, spNoiseBC_def,
      spCsp_def, spCexp5_def]
    have h0 : 0 < min 1 α := lt_min zero_lt_one hα
    have h1 := posInitSpC_nonneg (α := α) (T := T) (κ := κ₃₂) hα hrMin hC32_nn
    have h2 : 0 ≤ DiscreteHeat.discreteRosenthalConst 4 :=
      (DiscreteHeat.discreteRosenthalConst_pos 4).le
    have h3 : 0 ≤ noiseCovConst lam C_E R := noiseCovConst_nonneg lam hCE R
    have h4 : 0 ≤ noiseCexp1 α T κ₃₂ := noiseCexp1_nonneg α T κ₃₂
    have h5 : 0 ≤ noiseCSup α C_D := noiseCSup_nonneg α hCD
    have h6 : 0 ≤ noiseCexp2 α T κ₃₂ := noiseCexp2_nonneg α T κ₃₂
    positivity
  have hAtm_nn : 0 ≤ A_tm := by
    dsimp only [A_tm]; rw [posTmA_def]
    have h1 := posInitTmC_nonneg (α := α) (T := T) (rMin := ε / 2) (κ := κ₃₂) hα hC32_nn
    have h2 := tmDriftC_nonneg (C_D := C_D) (κ := κ₃₂) hα hT hC32_nn
    have h3 := tmNoiseAC_nonneg (lam := lam) (κ := κ₃₂) hα hT hCE R hC32_nn
    positivity
  have hBtm_nn : 0 ≤ B_tm := by
    dsimp only [B_tm]; rw [posTmB_def]
    have h1 := tmNoiseBC_nonneg (α := α) (C_xi := C_xi) (κ := κ₃₂) hT hCD hC32_nn
    positivity
  refine ⟨κ_eff, A_sp, A_tm, B_tm, C_32, hκ_eff_nn, hAsp_nn, hAtm_nn, hBtm_nn, hC32_nn, ?_⟩
  filter_upwards [hU_ev, hMom2_ev, hMom32_ev] with N ⟨hN, Good, Z', D', E', hU⟩ hM2 hM32
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hZZ' : ∀ᵐ om ∂P N, ∀ τ x, Z' τ x om = Z N τ x om := upgraded_Z_ae_eq hU
  have hZ'_bd2 : ∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ x : ℤ,
      Integrable (fun om ↦ |Z' τ x om| ^ 2) (P N) ∧
      ∫ om, |Z' τ x om| ^ 2 ∂P N ≤
        (C₁ * (N : ℝ) ^ 2) * Real.exp (2 * κ₂ * |(x : ℝ)|) :=
    fun τ hτ x ↦ by
      let t : ℝ := τ / (N : ℝ) ^ 2
      have ht : t ∈ Icc (0 : ℝ) T := ⟨div_nonneg hτ.1 (sq_nonneg _),
        (div_le_iff₀' (sq_pos_of_pos hN_pos)).mpr hτ.2⟩
      have htau_eq : (N : ℝ) ^ 2 * t = τ := by dsimp only [t]; field_simp [hN_pos.ne']
      have horig := hM2 t ht x
      rw [htau_eq] at horig
      have horig1 : Integrable (fun om ↦ |Z N τ x om| ^ 2) (P N) := by
        convert horig.1 using 2
      have horig2 : ∫ om, |Z N τ x om| ^ 2 ∂P N ≤
          C₁ * ((t + ((N : ℝ) ^ 2)⁻¹) ^ 1)⁻¹ *
            Real.exp (2 * κ₂ * |(x : ℝ)| / (N : ℝ)) := by
        convert horig.2 using 2; norm_num
      have htr := ae_transfer_Z'_moment_le (hZZ'.mono fun om hom ↦ (hom τ x).symm)
        horig1 horig2
      refine ⟨htr.1, htr.2.trans ?_⟩
      have hinv_pos : 0 < t + ((N : ℝ) ^ 2)⁻¹ :=
        add_pos_of_nonneg_of_pos ht.1 (inv_pos.mpr (sq_pos_of_pos hN_pos))
      have hinv_le : ((t + ((N : ℝ) ^ 2)⁻¹) ^ 1)⁻¹ ≤ (N : ℝ) ^ 2 := by
        rw [pow_one, inv_le_comm₀ hinv_pos (sq_pos_of_pos hN_pos)]
        linarith [ht.1]
      calc C₁ * ((t + ((N : ℝ) ^ 2)⁻¹) ^ 1)⁻¹ *
            Real.exp (2 * κ₂ * |(x : ℝ)| / (N : ℝ))
          ≤ C₁ * (N : ℝ) ^ 2 * Real.exp (2 * κ₂ * |(x : ℝ)| / (N : ℝ)) := by gcongr
        _ ≤ C₁ * (N : ℝ) ^ 2 * Real.exp (2 * κ₂ * |(x : ℝ)|) := by
            gcongr; exact div_le_self (by positivity) hN_ge1
  have hdec := exists_ae_exp_growth_and_duhamel_of_upgraded hα hT hN hCD hCE hU
    (mul_nonneg hC₁ (sq_nonneg _)) hκ₂ (fun τ hτ x ↦ (hZ'_bd2 τ hτ x).1)
    (fun τ hτ x ↦ (hZ'_bd2 τ hτ x).2)
  obtain ⟨hZ_ae, hm_ae_of, hduh⟩ := decomp_extract_ae_bounds hκ₂
    (hdec.mono fun om ⟨Cω, hCω, hbd, hduh⟩ ↦ ⟨Cω, hCω, hbd, fun a b τ ha hab htb hb y ↦ by
      rw [duhamelInitTerm_def, duhamelDriftTerm_def, duhamelNoiseTerm_def, ← add_assoc]
      exact hduh a b τ ha hab htb hb y⟩)
  have hZ'_bd32 : ∀ u ∈ Icc ((N : ℝ) ^ 2 * (ε / 2)) ((N : ℝ) ^ 2 * T), ∀ z : ℤ,
      Integrable (fun om ↦ |Z' u z om| ^ 32) (P N) ∧
      ∫ om, |Z' u z om| ^ 32 ∂P N ≤
        C_32 * Real.exp (32 * κ₃₂ * |(z : ℝ)| / (N : ℝ)) :=
    fun u hu z ↦ by
      let t : ℝ := u / (N : ℝ) ^ 2
      have ht_lo : ε / 2 ≤ t := (le_div_iff₀' (sq_pos_of_pos hN_pos)).mpr hu.1
      have ht : t ∈ Icc (0 : ℝ) T := ⟨le_trans hrMin.le ht_lo,
        (div_le_iff₀' (sq_pos_of_pos hN_pos)).mpr hu.2⟩
      have hu_eq : (N : ℝ) ^ 2 * t = u := by dsimp only [t]; field_simp [hN_pos.ne']
      have horig := hM32 t ht z
      rw [hu_eq] at horig
      have htr := ae_transfer_Z'_moment_le (hZZ'.mono fun om hom ↦ (hom u z).symm)
        (by convert horig.1 using 2) (by convert horig.2 using 2)
      refine ⟨htr.1, htr.2.trans ?_⟩
      have hpos16 : 0 < (t + ((N : ℝ) ^ 2)⁻¹) ^ 16 :=
        pow_pos (add_pos_of_nonneg_of_pos ht.1 (inv_pos.mpr (sq_pos_of_pos hN_pos))) 16
      have hinv16 : ((t + ((N : ℝ) ^ 2)⁻¹) ^ 16)⁻¹ ≤ ((ε / 2) ^ 16)⁻¹ := by
        rw [inv_le_inv₀ hpos16 (pow_pos hrMin 16)]
        have hinv_nn : (0 : ℝ) ≤ ((N : ℝ) ^ 2)⁻¹ := by positivity
        exact pow_le_pow_left₀ hrMin.le (by linarith) 16
      have hpow_eq : C₁₆ * ((t + ((N : ℝ) ^ 2)⁻¹) ^ 16)⁻¹ *
          Real.exp (2 * ((16 : ℕ) : ℝ) * κ₃₂ * |(z : ℝ)| / (N : ℝ)) ≤
          C_32 * Real.exp (32 * κ₃₂ * |(z : ℝ)| / (N : ℝ)) := by
        rw [show 2 * ((16 : ℕ) : ℝ) * κ₃₂ = 32 * κ₃₂ by norm_num]
        dsimp only [C_32]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hinv16 hC₁₆) (Real.exp_pos _).le |>.trans_eq (by ring)
      exact hpow_eq
  refine ⟨hN, fun s hs x ↦ ?_, fun s hs x x' ↦ ?_, fun s₁ s₂ hs1 hs12 hs2T x ↦ ?_⟩
  · have hmem : (N : ℝ) ^ 2 * s ∈ Icc ((N : ℝ) ^ 2 * (ε / 2)) ((N : ℝ) ^ 2 * T) :=
      ⟨mul_le_mul_of_nonneg_left (by linarith [hs.1]) (sq_nonneg _),
        mul_le_mul_of_nonneg_left hs.2 (sq_nonneg _)⟩
    have hz' := hZ'_bd32 ((N : ℝ) ^ 2 * s) hmem x
    have htr := ae_transfer_Z'_moment_le
      (hZZ'.mono fun om hom ↦ hom ((N : ℝ) ^ 2 * s) x) hz'.1 hz'.2
    refine ⟨htr.1, htr.2.trans ?_⟩
    gcongr; dsimp only [κ_eff]; linarith
  · have hsp := pos_space_rpow32 hα hT hCD hCxi hCE hN hU hε hεT hκ₃₂ hC32_nn hZ_ae
      (@hm_ae_of) hduh hZ'_bd32 hs x x'
    exact ae_transfer_Z'_moment_le
      (hZZ'.mono fun om hom ↦ by rw [hom ((N : ℝ) ^ 2 * s) x', hom ((N : ℝ) ^ 2 * s) x])
      hsp.1 hsp.2
  · have htm := pos_time_rpow32 hα hT hCD hCxi hCE hN hU hε hκ₃₂ hC32_nn hZ_ae
      (@hm_ae_of) hduh hZ'_bd32 hs1 hs12 hs2T x
    exact ae_transfer_Z'_moment_le
      (hZZ'.mono fun om hom ↦ by rw [hom ((N : ℝ) ^ 2 * s₂) x, hom ((N : ℝ) ^ 2 * s₁) x])
      htm.1 htm.2

/-- Nearest-neighbor $L^2$ gradient bound $O(N^{-1/2})$ deduced from a spatial $L^{32}$
increment bound by $L^{32} \to L^2$ monotonicity (`integral_sq_le_of_integral_pow32`). -/
lemma nn_sq_le_of_rpow32_space {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N) {Z : ℝ → ℤ → Ω → ℝ}
    {s κ A_sp : ℝ} (hκ : 0 ≤ κ) (hAsp : 0 ≤ A_sp)
    (h_int : ∀ x : ℤ, Integrable (fun om ↦ |Z ((N : ℝ) ^ 2 * s) (x + 1) om -
      Z ((N : ℝ) ^ 2 * s) x om| ^ 32) μ)
    (h_bd : ∀ x : ℤ, ∫ om, |Z ((N : ℝ) ^ 2 * s) (x + 1) om -
      Z ((N : ℝ) ^ 2 * s) x om| ^ 32 ∂μ ≤
      A_sp * (|((x + 1 : ℤ) : ℝ) - (x : ℝ)| / (N : ℝ)) ^ 8 *
        (Real.exp (32 * κ * |((x + 1 : ℤ) : ℝ)| / (N : ℝ)) +
          Real.exp (32 * κ * |(x : ℝ)| / (N : ℝ)))) (x : ℤ) :
    Integrable
      (fun om ↦ |Z ((N : ℝ) ^ 2 * s) (x + 1) om - Z ((N : ℝ) ^ 2 * s) x om| ^ 2) μ ∧
    ∫ om, |Z ((N : ℝ) ^ 2 * s) (x + 1) om - Z ((N : ℝ) ^ 2 * s) x om| ^ 2 ∂μ ≤
      (A_sp * (Real.exp (32 * κ) + 1)) ^ (1 / 16 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) *
        Real.exp (2 * κ * |(x : ℝ)| / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hdx : (|((x + 1 : ℤ) : ℝ) - (x : ℝ)| / (N : ℝ)) ^ 8 = (N : ℝ) ^ (-(8 : ℝ)) := by
    rw [Int.cast_add, Int.cast_one, add_sub_cancel_left, abs_one, one_div,
      ← Real.rpow_natCast ((N : ℝ)⁻¹) 8, Real.inv_rpow hN_pos.le,
      ← Real.rpow_neg hN_pos.le]
    norm_num
  have hxp1 : |((x + 1 : ℤ) : ℝ)| ≤ |(x : ℝ)| + 1 := by
    rw [Int.cast_add, Int.cast_one]
    exact (abs_add_le _ _).trans_eq (by rw [abs_one])
  have hexp_xp1 : Real.exp (32 * κ * |((x + 1 : ℤ) : ℝ)| / (N : ℝ)) ≤
      Real.exp (32 * κ) * Real.exp (32 * κ * |(x : ℝ)| / (N : ℝ)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : 32 * κ / (N : ℝ) ≤ 32 * κ := div_le_self (by positivity) hN_ge1
    have h2 : 32 * κ * |((x + 1 : ℤ) : ℝ)| / (N : ℝ) ≤
        32 * κ * (|(x : ℝ)| + 1) / (N : ℝ) := by gcongr
    linarith [show 32 * κ * (|(x : ℝ)| + 1) / (N : ℝ) =
      32 * κ / (N : ℝ) + 32 * κ * |(x : ℝ)| / (N : ℝ) by ring]
  let B : ℝ := A_sp * (Real.exp (32 * κ) + 1) * (N : ℝ) ^ (-(8 : ℝ)) *
    Real.exp (32 * κ * |(x : ℝ)| / (N : ℝ))
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have h32_le : ∫ om, |Z ((N : ℝ) ^ 2 * s) (x + 1) om -
      Z ((N : ℝ) ^ 2 * s) x om| ^ 32 ∂μ ≤ B := by
    refine (h_bd x).trans ?_
    rw [hdx]
    have hsum_exp : Real.exp (32 * κ * |((x + 1 : ℤ) : ℝ)| / (N : ℝ)) +
        Real.exp (32 * κ * |(x : ℝ)| / (N : ℝ)) ≤
        (Real.exp (32 * κ) + 1) * Real.exp (32 * κ * |(x : ℝ)| / (N : ℝ)) := by linarith
    calc A_sp * (N : ℝ) ^ (-(8 : ℝ)) *
          (Real.exp (32 * κ * |((x + 1 : ℤ) : ℝ)| / (N : ℝ)) +
            Real.exp (32 * κ * |(x : ℝ)| / (N : ℝ)))
        ≤ A_sp * (N : ℝ) ^ (-(8 : ℝ)) *
            ((Real.exp (32 * κ) + 1) * Real.exp (32 * κ * |(x : ℝ)| / (N : ℝ))) := by gcongr
      _ = B := by dsimp only [B]; ring
  let g : Ω → ℝ := fun om ↦
    (|Z ((N : ℝ) ^ 2 * s) (x + 1) om - Z ((N : ℝ) ^ 2 * s) x om| ^ 32) ^ (1 / 32 : ℝ)
  have hg_eq : ∀ om, g om = |Z ((N : ℝ) ^ 2 * s) (x + 1) om - Z ((N : ℝ) ^ 2 * s) x om| :=
    fun om ↦ by
      dsimp only [g]
      rw [← Real.rpow_natCast (|Z ((N : ℝ) ^ 2 * s) (x + 1) om - Z ((N : ℝ) ^ 2 * s) x om|),
        ← Real.rpow_mul (abs_nonneg _), show ((32 : ℕ) : ℝ) * (1 / 32 : ℝ) = 1 by norm_num,
        Real.rpow_one]
  have hg_m : AEMeasurable g μ := (h_int x).aestronglyMeasurable.aemeasurable.pow_const _
  have hsq_eq : (fun om ↦ |g om| ^ 2) =
      fun om ↦ |Z ((N : ℝ) ^ 2 * s) (x + 1) om - Z ((N : ℝ) ^ 2 * s) x om| ^ 2 := by
    ext om; rw [hg_eq om, abs_abs]
  have h32_eq : (fun om ↦ |g om| ^ 32) =
      fun om ↦ |Z ((N : ℝ) ^ 2 * s) (x + 1) om - Z ((N : ℝ) ^ 2 * s) x om| ^ 32 := by
    ext om; rw [hg_eq om, abs_abs]
  have hres := integral_sq_le_of_integral_pow32 hg_m (by rw [h32_eq]; exact h_int x)
    hB_nn (by rw [h32_eq]; exact h32_le)
  rw [hsq_eq] at hres
  refine ⟨hres.1, hres.2.trans ?_⟩
  refine le_of_eq ?_
  dsimp only [B]
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hN_pos.le, ← Real.exp_mul,
    show (-8 : ℝ) * (1 / 16 : ℝ) = -(1 / 2 : ℝ) by norm_num,
    show (32 * κ * |(x : ℝ)| / (N : ℝ)) * (1 / 16 : ℝ) =
      2 * κ * |(x : ℝ)| / (N : ℝ) by ring]

end PositiveTimeSpaceTime

end PaperLib.ProbabilityTheory.MicroscopicLimit
