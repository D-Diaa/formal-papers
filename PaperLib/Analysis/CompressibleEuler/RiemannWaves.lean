module

public import PaperLib.Analysis.CompressibleEuler.EntropyPair

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# One-Dimensional Compressible Euler Riemann Waves

Foundational theory of one-dimensional polytropic ideal-gas primitive states (`PrimState`),
conservative and 1D Euler flux bridges (`PrimState.toCons`, `eulerFlux1D`), Rankine–Hugoniot jump
relations (`IsJumpRH`), Lax 1- and 3-shocks (`IsOneShock`, `IsThreeShock`), contact discontinuities
(`IsContact`), centered rarefaction fans (`centeredOneRarefaction`, `centeredThreeRarefaction`), and
Toro pressure–velocity wave curves (`toroWaveCurve`), together with diatomic gas ($\gamma = 7 / 5$)
positive and negative witnesses.

## Main declarations

- `CompressibleEuler.PrimState`, `CompressibleEuler.IsPrimAdmissible`,
  `CompressibleEuler.PrimState.toCons`, `CompressibleEuler.eulerPressureOfCons_toCons`,
  `CompressibleEuler.velocityOfCons_toCons`, `CompressibleEuler.PrimState.soundSpeed`,
  `CompressibleEuler.PrimState.mach`, `CompressibleEuler.PrimState.signedMach`,
  `CompressibleEuler.PrimState.enthalpy`, `CompressibleEuler.eulerFlux1D`,
  `CompressibleEuler.eulerFlux1D_eq_consToFin_eulerFlux`
- `CompressibleEuler.IsJumpRH`, `CompressibleEuler.isJumpRH_iff_components`,
  `CompressibleEuler.IsOneShock`, `CompressibleEuler.IsThreeShock`,
  `CompressibleEuler.IsContact`, `CompressibleEuler.isJumpRH_of_isContact`
- `CompressibleEuler.toroWaveCurve`, `CompressibleEuler.continuousOn_toroWaveCurve`,
  `CompressibleEuler.strictMonoOn_toroWaveCurve`, `CompressibleEuler.toroWaveCurve_pos_iff`,
  `CompressibleEuler.toroWaveCurve_neg_iff`, `CompressibleEuler.toroWaveCurve_eq_zero_iff`
- `CompressibleEuler.isOneShock_p_lt`, `CompressibleEuler.isOneShock_rho_lt`,
  `CompressibleEuler.isOneShock_u_lt`, `CompressibleEuler.isOneShock_toro_eq`,
  `CompressibleEuler.isThreeShock_p_gt`, `CompressibleEuler.isThreeShock_rho_gt`,
  `CompressibleEuler.isThreeShock_u_lt`, `CompressibleEuler.isThreeShock_toro_eq`
- `CompressibleEuler.centeredOneRarefaction`, `CompressibleEuler.centeredThreeRarefaction`,
  `CompressibleEuler.isPrimAdmissible_centeredOneRarefaction`,
  `CompressibleEuler.isPrimAdmissible_centeredThreeRarefaction`,
  `CompressibleEuler.hasDerivAt_centeredOneRarefaction_mass_antideriv`,
  `CompressibleEuler.hasDerivAt_centeredOneRarefaction_mom_antideriv`,
  `CompressibleEuler.hasDerivAt_centeredThreeRarefaction_mass_antideriv`,
  `CompressibleEuler.hasDerivAt_centeredThreeRarefaction_mom_antideriv`,
  `CompressibleEuler.centeredOneRarefaction_mass_residual`,
  `CompressibleEuler.centeredOneRarefaction_mom_residual`,
  `CompressibleEuler.centeredThreeRarefaction_mass_residual`,
  `CompressibleEuler.centeredThreeRarefaction_mom_residual`,
  `CompressibleEuler.strictMono_centeredOneRarefaction_u`,
  `CompressibleEuler.strictMono_centeredThreeRarefaction_u`,
  `CompressibleEuler.IsOneRarefaction`, `CompressibleEuler.IsThreeRarefaction`,
  `CompressibleEuler.IsOneWave`, `CompressibleEuler.IsThreeWave`,
  `CompressibleEuler.isOneWave_toro_eq`, `CompressibleEuler.isThreeWave_toro_eq`,
  `CompressibleEuler.isOneWave_u_sub_mul_p_sub_nonpos`,
  `CompressibleEuler.isThreeWave_u_sub_mul_p_sub_nonneg`
-/

@[expose] public section

noncomputable section

namespace CompressibleEuler

open PaperLib.CompressibleEuler

/-! ### 1. Primitive States and Conservative Flux Bridge -/

section StatesAndFlux

/-- Primitive thermodynamic state $W = (\rho, u, p) \in \mathbb{R}^3$ for one-dimensional
compressible Euler flow. -/
@[ext]
structure PrimState where
  /-- Mass density $\rho$. -/
  rho : ℝ
  /-- Fluid velocity $u$. -/
  u : ℝ
  /-- Thermodynamic pressure $p$. -/
  p : ℝ

namespace PrimState

@[simp] theorem mk_rho (ρ u p : ℝ) : (PrimState.mk ρ u p).rho = ρ := rfl

@[simp] theorem mk_u (ρ u p : ℝ) : (PrimState.mk ρ u p).u = u := rfl

@[simp] theorem mk_p (ρ u p : ℝ) : (PrimState.mk ρ u p).p = p := rfl

@[simp] theorem eta (s : PrimState) : PrimState.mk s.rho s.u s.p = s := rfl

end PrimState

/-- Admissibility predicate for a primitive state $W = (\rho, u, p)$:
$\gamma > 1$, $\rho > 0$, and $p > 0$. -/
def IsPrimAdmissible (γ : ℝ) (s : PrimState) : Prop := 1 < γ ∧ 0 < s.rho ∧ 0 < s.p

theorem isPrimAdmissible_def (γ : ℝ) (s : PrimState) :
    IsPrimAdmissible γ s = (1 < γ ∧ 0 < s.rho ∧ 0 < s.p) := rfl

@[simp, grind =]
theorem isPrimAdmissible_iff (γ : ℝ) (s : PrimState) :
    IsPrimAdmissible γ s ↔ 1 < γ ∧ 0 < s.rho ∧ 0 < s.p := Iff.rfl

namespace PrimState

/-- Conservative Euler state vector $\mathbf{U}_\gamma(W) =
\bigl(\rho,\, \rho u,\, \frac{p}{\gamma - 1} + \frac{1}{2}\rho u^2\bigr)$ in
$\mathbb{R} \times \mathbb{R}^1 \times \mathbb{R}$. -/
def toCons (γ : ℝ) (s : PrimState) : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  (s.rho, EuclideanSpace.single 0 (s.rho * s.u), s.p / (γ - 1) + s.rho * s.u ^ 2 / 2)

theorem toCons_def (γ : ℝ) (s : PrimState) :
    s.toCons γ =
      (s.rho, EuclideanSpace.single 0 (s.rho * s.u), s.p / (γ - 1) + s.rho * s.u ^ 2 / 2) := rfl

@[simp, grind =] theorem toCons_fst (γ : ℝ) (s : PrimState) : (s.toCons γ).1 = s.rho := rfl

@[simp, grind =] theorem toCons_momentum (γ : ℝ) (s : PrimState) :
    (s.toCons γ).2.1 = EuclideanSpace.single 0 (s.rho * s.u) := rfl

@[simp, grind =] theorem toCons_energy (γ : ℝ) (s : PrimState) :
    (s.toCons γ).2.2 = s.p / (γ - 1) + s.rho * s.u ^ 2 / 2 := rfl

theorem toCons_mem_eulerAdmissibleSet_iff {γ : ℝ} (hγ : 1 < γ) (s : PrimState) :
    s.toCons γ ∈ eulerAdmissibleSet 1 ↔ IsPrimAdmissible γ s := by
  rw [mem_eulerAdmissibleSet_iff, toCons_fst, toCons_momentum, toCons_energy,
    isPrimAdmissible_iff, PiLp.norm_single, Real.norm_eq_abs, sq_abs]
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  constructor
  · rintro ⟨hρ, hint⟩
    have heq : (s.p / (γ - 1) + s.rho * s.u ^ 2 / 2) - (s.rho * s.u) ^ 2 / (2 * s.rho) =
        s.p / (γ - 1) := by field_simp [hρ.ne']; ring
    rw [heq] at hint; exact ⟨hγ, hρ, (div_pos_iff_of_pos_right hγ1).mp hint⟩
  · rintro ⟨_, hρ, hp⟩
    have heq : (s.p / (γ - 1) + s.rho * s.u ^ 2 / 2) - (s.rho * s.u) ^ 2 / (2 * s.rho) =
        s.p / (γ - 1) := by field_simp [hρ.ne']; ring
    exact ⟨hρ, by rw [heq]; exact div_pos hp hγ1⟩

end PrimState

/-- Evaluating `eulerPressureOfCons γ` on `s.toCons γ` recovers `s.p` for $\gamma \ne 1$ and
$\rho \ne 0$. -/
theorem eulerPressureOfCons_toCons {γ : ℝ} {s : PrimState} (hγ : γ ≠ 1) (hρ : s.rho ≠ 0) :
    eulerPressureOfCons γ (s.toCons γ) = s.p := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hkin : (s.rho * s.u) ^ 2 / (2 * s.rho) = s.rho * s.u ^ 2 / 2 := by
    rw [div_eq_iff (mul_ne_zero two_ne_zero hρ)]; ring
  rw [eulerPressureOfCons_def, PrimState.toCons_fst, PrimState.toCons_momentum,
    PrimState.toCons_energy, PiLp.norm_single, Real.norm_eq_abs, sq_abs, hkin]
  field_simp [hγ1]; ring

/-- Evaluating `velocityOfCons` on `s.toCons γ` recovers `EuclideanSpace.single 0 s.u` for
$\rho \ne 0$. -/
theorem velocityOfCons_toCons {γ : ℝ} {s : PrimState} (hρ : s.rho ≠ 0) :
    velocityOfCons (s.toCons γ) = EuclideanSpace.single 0 s.u := by
  ext i; fin_cases i
  rw [velocityOfCons_apply, PrimState.toCons_fst, PrimState.toCons_momentum]
  change (EuclideanSpace.single 0 (s.rho * s.u)).ofLp 0 / s.rho =
    (EuclideanSpace.single 0 s.u).ofLp 0
  simp only [EuclideanSpace.single, PiLp.single_apply, ↓reduceIte]
  field_simp [hρ]

namespace PrimState

/-- Local adiabatic sound speed $a_\gamma(W) = \sqrt{\gamma p / \rho}$. -/
def soundSpeed (γ : ℝ) (s : PrimState) : ℝ := Real.sqrt (γ * s.p / s.rho)

theorem soundSpeed_def (γ : ℝ) (s : PrimState) :
    s.soundSpeed γ = Real.sqrt (γ * s.p / s.rho) := rfl

/-- Positivity of `soundSpeed` for $\gamma > 0$, $\rho > 0$, and $p > 0$. -/
theorem soundSpeed_pos {γ : ℝ} {s : PrimState} (hγ : 0 < γ) (hρ : 0 < s.rho) (hp : 0 < s.p) :
    0 < s.soundSpeed γ := Real.sqrt_pos.mpr (div_pos (mul_pos hγ hp) hρ)

/-- Squared local sound speed $(a_\gamma(W))^2 = \gamma p / \rho$. -/
theorem soundSpeed_sq {γ : ℝ} {s : PrimState} (hγ : 0 ≤ γ) (hρ : 0 < s.rho) (hp : 0 ≤ s.p) :
    s.soundSpeed γ ^ 2 = γ * s.p / s.rho := by
  rw [soundSpeed_def, Real.sq_sqrt (div_nonneg (mul_nonneg hγ hp) hρ.le)]

/-- Bridge from `PrimState.soundSpeed` to `CompressibleEuler.polytropicSoundSpeedSq`. -/
theorem soundSpeed_eq_sqrt_polytropicSoundSpeedSq (γ : ℝ) (s : PrimState) :
    s.soundSpeed γ = Real.sqrt (polytropicSoundSpeedSq γ s.rho s.p) := by
  rw [soundSpeed_def, polytropicSoundSpeedSq_def]

/-- Unsigned Mach number $M_\gamma(W) = |u| / a_\gamma(W)$. -/
def mach (γ : ℝ) (s : PrimState) : ℝ := |s.u| / s.soundSpeed γ

theorem mach_def (γ : ℝ) (s : PrimState) : s.mach γ = |s.u| / s.soundSpeed γ := rfl

/-- Signed Mach number $M_\gamma^{\mathrm{sgn}}(W) = u / a_\gamma(W)$. -/
def signedMach (γ : ℝ) (s : PrimState) : ℝ := s.u / s.soundSpeed γ

theorem signedMach_def (γ : ℝ) (s : PrimState) :
    s.signedMach γ = s.u / s.soundSpeed γ := rfl

/-- Nonnegativity of the unsigned Mach number. -/
theorem mach_nonneg (γ : ℝ) (s : PrimState) : 0 ≤ s.mach γ :=
  div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

/-- For $u \ge 0$, the unsigned and signed Mach numbers coincide. -/
theorem mach_eq_signedMach_of_nonneg {γ : ℝ} {s : PrimState} (hu : 0 ≤ s.u) :
    s.mach γ = s.signedMach γ := by rw [mach_def, signedMach_def, abs_of_nonneg hu]

/-- Specific enthalpy $h_\gamma(W) = \gamma p / ((\gamma - 1)\rho)$. -/
def enthalpy (γ : ℝ) (s : PrimState) : ℝ := γ * s.p / ((γ - 1) * s.rho)

theorem enthalpy_def (γ : ℝ) (s : PrimState) :
    s.enthalpy γ = γ * s.p / ((γ - 1) * s.rho) := rfl

/-- Positivity of specific enthalpy for $\gamma > 1$, $\rho > 0$, and $p > 0$. -/
theorem enthalpy_pos {γ : ℝ} {s : PrimState} (hγ : 1 < γ) (hρ : 0 < s.rho) (hp : 0 < s.p) :
    0 < s.enthalpy γ := by
  rw [enthalpy_def]; have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ; positivity

/-- Identity $h_\gamma(W) = a_\gamma(W)^2 / (\gamma - 1)$ relating enthalpy and sound speed. -/
theorem enthalpy_eq_soundSpeed_sq {γ : ℝ} {s : PrimState} (hγ : 0 ≤ γ) (hγ1 : γ ≠ 1)
    (hρ : 0 < s.rho) (hp : 0 ≤ s.p) : s.enthalpy γ = s.soundSpeed γ ^ 2 / (γ - 1) := by
  have h1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ1
  rw [enthalpy_def, soundSpeed_sq hγ hρ hp, div_eq_div_iff (mul_ne_zero h1 hρ.ne') h1]
  field_simp [hρ.ne']

end PrimState

/-- One-dimensional inviscid Euler flux vector $\mathbf{F}_\gamma(W) \in \mathbb{R}^3$. -/
def eulerFlux1D (γ : ℝ) (s : PrimState) : Fin 3 → ℝ :=
  ![s.rho * s.u, s.rho * s.u ^ 2 + s.p, (s.p / (γ - 1) + s.rho * s.u ^ 2 / 2 + s.p) * s.u]

theorem eulerFlux1D_def (γ : ℝ) (s : PrimState) :
    eulerFlux1D γ s =
      ![s.rho * s.u, s.rho * s.u ^ 2 + s.p,
        (s.p / (γ - 1) + s.rho * s.u ^ 2 / 2 + s.p) * s.u] := rfl

@[simp, grind =] theorem eulerFlux1D_zero (γ : ℝ) (s : PrimState) :
    eulerFlux1D γ s 0 = s.rho * s.u := rfl

@[simp, grind =] theorem eulerFlux1D_one (γ : ℝ) (s : PrimState) :
    eulerFlux1D γ s 1 = s.rho * s.u ^ 2 + s.p := rfl

@[simp, grind =] theorem eulerFlux1D_two (γ : ℝ) (s : PrimState) :
    eulerFlux1D γ s 2 = (s.p / (γ - 1) + s.rho * s.u ^ 2 / 2 + s.p) * s.u := rfl

/-- Exact bridge between `eulerFlux1D γ s` and `consToFin (eulerFlux γ 0 (s.toCons γ))` for
$\gamma \ne 1$ and $\rho \ne 0$. -/
theorem eulerFlux1D_eq_consToFin_eulerFlux {γ : ℝ} {s : PrimState} (hγ : γ ≠ 1) (hρ : s.rho ≠ 0) :
    eulerFlux1D γ s = consToFin (eulerFlux γ 0 (s.toCons γ)) := by
  ext k; fin_cases k
  · simp [eulerFlux_fst]
  · change eulerFlux1D γ s 1 = consToFin (eulerFlux γ 0 (s.toCons γ)) (0 : Fin 1).castSucc.succ
    rw [eulerFlux1D_one, consToFin_momentum_idx, eulerFlux_momentum,
      eulerPressureOfCons_toCons hγ hρ]
    simp only [PrimState.toCons_fst, PrimState.toCons_momentum, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    change s.rho * s.u ^ 2 + s.p =
      (EuclideanSpace.single 0 (s.rho * s.u)).ofLp 0 / s.rho *
        (EuclideanSpace.single 0 (s.rho * s.u)).ofLp 0 +
      s.p * (EuclideanSpace.single 0 (1 : ℝ)).ofLp 0
    simp only [EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, mul_one]; field_simp [hρ]
  · change eulerFlux1D γ s 2 = consToFin (eulerFlux γ 0 (s.toCons γ)) (Fin.last 2)
    rw [eulerFlux1D_two, consToFin_last_idx, eulerFlux_energy, eulerPressureOfCons_toCons hγ hρ]
    simp only [PrimState.toCons_fst, PrimState.toCons_momentum, PrimState.toCons_energy]
    change (s.p / (γ - 1) + s.rho * s.u ^ 2 / 2 + s.p) * s.u =
      (s.p / (γ - 1) + s.rho * s.u ^ 2 / 2 + s.p) *
        ((EuclideanSpace.single 0 (s.rho * s.u)).ofLp 0 / s.rho)
    simp only [EuclideanSpace.single, PiLp.single_apply, ↓reduceIte]; field_simp [hρ]

end StatesAndFlux

/-! ### 2. Rankine–Hugoniot Jumps, Shocks, Contacts, and Toro Wave Curve -/

section ShocksContactsAndWaveCurve

/-- Rankine–Hugoniot jump relation $\mathbf{F}_\gamma(W_R) - \mathbf{F}_\gamma(W_L) =
s(\mathbf{U}_\gamma(W_R) - \mathbf{U}_\gamma(W_L))$ at shock speed $s$. -/
def IsJumpRH (γ s : ℝ) (sL sR : PrimState) : Prop :=
  eulerFlux1D γ sR - eulerFlux1D γ sL = s • (consToFin (sR.toCons γ) - consToFin (sL.toCons γ))

theorem isJumpRH_def (γ s : ℝ) (sL sR : PrimState) :
    IsJumpRH γ s sL sR =
      (eulerFlux1D γ sR - eulerFlux1D γ sL =
        s • (consToFin (sR.toCons γ) - consToFin (sL.toCons γ))) := rfl

@[simp, grind =]
theorem isJumpRH_iff (γ s : ℝ) (sL sR : PrimState) :
    IsJumpRH γ s sL sR ↔
      eulerFlux1D γ sR - eulerFlux1D γ sL =
        s • (consToFin (sR.toCons γ) - consToFin (sL.toCons γ)) := Iff.rfl

/-- Explicit three-component scalar characterization of the Rankine–Hugoniot jump relation. -/
theorem isJumpRH_iff_components (γ s : ℝ) (sL sR : PrimState) :
    IsJumpRH γ s sL sR ↔
      sR.rho * sR.u - sL.rho * sL.u = s * (sR.rho - sL.rho) ∧
        (sR.rho * sR.u ^ 2 + sR.p) - (sL.rho * sL.u ^ 2 + sL.p) =
          s * (sR.rho * sR.u - sL.rho * sL.u) ∧
        (sR.p / (γ - 1) + sR.rho * sR.u ^ 2 / 2 + sR.p) * sR.u -
            (sL.p / (γ - 1) + sL.rho * sL.u ^ 2 / 2 + sL.p) * sL.u =
          s * ((sR.p / (γ - 1) + sR.rho * sR.u ^ 2 / 2) -
            (sL.p / (γ - 1) + sL.rho * sL.u ^ 2 / 2)) := by
  have hc1 (w : PrimState) : consToFin (w.toCons γ) 1 = w.rho * w.u := by
    change consToFin (w.toCons γ) (0 : Fin 1).castSucc.succ = _
    rw [consToFin_momentum_idx, PrimState.toCons_momentum]
    change (EuclideanSpace.single 0 (w.rho * w.u)).ofLp 0 = _; simp [EuclideanSpace.single]
  have hc2 (w : PrimState) : consToFin (w.toCons γ) 2 = w.p / (γ - 1) + w.rho * w.u ^ 2 / 2 := by
    change consToFin (w.toCons γ) (Fin.last 2) = _; rw [consToFin_last_idx, PrimState.toCons_energy]
  rw [isJumpRH_iff]; constructor
  · intro h
    exact ⟨by simpa [consToFin_zero_idx] using congrFun h 0,
      by simpa [hc1] using congrFun h 1, by simpa [hc2] using congrFun h 2⟩
  · rintro ⟨h0, h1, h2⟩; ext k; fin_cases k
    · simpa [consToFin_zero_idx] using h0
    · simpa [hc1] using h1
    · simpa [hc2] using h2

/-- Lax 1-shock predicate: both states are $\gamma$-admissible, satisfy Rankine–Hugoniot at
speed $s$, and obey $u_R - a_R < s < u_L - a_L$. -/
def IsOneShock (γ s : ℝ) (sL sR : PrimState) : Prop :=
  IsPrimAdmissible γ sL ∧ IsPrimAdmissible γ sR ∧ IsJumpRH γ s sL sR ∧
    sR.u - sR.soundSpeed γ < s ∧ s < sL.u - sL.soundSpeed γ

theorem isOneShock_def (γ s : ℝ) (sL sR : PrimState) :
    IsOneShock γ s sL sR = (IsPrimAdmissible γ sL ∧ IsPrimAdmissible γ sR ∧ IsJumpRH γ s sL sR ∧
      sR.u - sR.soundSpeed γ < s ∧ s < sL.u - sL.soundSpeed γ) := rfl

@[simp, grind =]
theorem isOneShock_iff (γ s : ℝ) (sL sR : PrimState) :
    IsOneShock γ s sL sR ↔ IsPrimAdmissible γ sL ∧ IsPrimAdmissible γ sR ∧ IsJumpRH γ s sL sR ∧
      sR.u - sR.soundSpeed γ < s ∧ s < sL.u - sL.soundSpeed γ := Iff.rfl

/-- Lax 3-shock predicate: both states are $\gamma$-admissible, satisfy Rankine–Hugoniot at
speed $s$, and obey $u_R + a_R < s < u_L + a_L$. -/
def IsThreeShock (γ s : ℝ) (sL sR : PrimState) : Prop :=
  IsPrimAdmissible γ sL ∧ IsPrimAdmissible γ sR ∧ IsJumpRH γ s sL sR ∧
    sR.u + sR.soundSpeed γ < s ∧ s < sL.u + sL.soundSpeed γ

theorem isThreeShock_def (γ s : ℝ) (sL sR : PrimState) :
    IsThreeShock γ s sL sR = (IsPrimAdmissible γ sL ∧ IsPrimAdmissible γ sR ∧ IsJumpRH γ s sL sR ∧
      sR.u + sR.soundSpeed γ < s ∧ s < sL.u + sL.soundSpeed γ) := rfl

@[simp, grind =]
theorem isThreeShock_iff (γ s : ℝ) (sL sR : PrimState) :
    IsThreeShock γ s sL sR ↔ IsPrimAdmissible γ sL ∧ IsPrimAdmissible γ sR ∧ IsJumpRH γ s sL sR ∧
      sR.u + sR.soundSpeed γ < s ∧ s < sL.u + sL.soundSpeed γ := Iff.rfl

/-- Contact discontinuity at speed $s$: $u_L = s$, $u_R = s$, and $p_L = p_R$. -/
def IsContact (s : ℝ) (sL sR : PrimState) : Prop := sL.u = s ∧ sR.u = s ∧ sL.p = sR.p

theorem isContact_def (s : ℝ) (sL sR : PrimState) :
    IsContact s sL sR = (sL.u = s ∧ sR.u = s ∧ sL.p = sR.p) := rfl

@[simp, grind =]
theorem isContact_iff (s : ℝ) (sL sR : PrimState) :
    IsContact s sL sR ↔ sL.u = s ∧ sR.u = s ∧ sL.p = sR.p := Iff.rfl

/-- Every contact discontinuity satisfies the Rankine–Hugoniot jump relation at speed $s$. -/
theorem isJumpRH_of_isContact {γ s : ℝ} {sL sR : PrimState} (hc : IsContact s sL sR) :
    IsJumpRH γ s sL sR := by
  rcases hc with ⟨huL, huR, hp⟩
  rw [isJumpRH_iff_components, huL, huR, hp]
  exact ⟨by ring, by ring, by ring⟩

/-- Toro pressure–velocity wave curve $f_\gamma^{\mathrm{wave}}(W_0, p)$ relative to reference
state $W_0$: shock branch for $p > p_0$ and rarefaction branch for $p \le p_0$. -/
def toroWaveCurve (γ : ℝ) (s₀ : PrimState) (p : ℝ) : ℝ :=
  if s₀.p < p then
    (p - s₀.p) * Real.sqrt ((2 / ((γ + 1) * s₀.rho)) / (p + ((γ - 1) / (γ + 1)) * s₀.p))
  else
    (2 * s₀.soundSpeed γ / (γ - 1)) * ((p / s₀.p) ^ ((γ - 1) / (2 * γ)) - 1)

theorem toroWaveCurve_def (γ : ℝ) (s₀ : PrimState) (p : ℝ) :
    toroWaveCurve γ s₀ p =
      if s₀.p < p then
        (p - s₀.p) * Real.sqrt ((2 / ((γ + 1) * s₀.rho)) / (p + ((γ - 1) / (γ + 1)) * s₀.p))
      else
        (2 * s₀.soundSpeed γ / (γ - 1)) * ((p / s₀.p) ^ ((γ - 1) / (2 * γ)) - 1) := rfl

@[simp, grind =]
theorem toroWaveCurve_self {γ : ℝ} {s₀ : PrimState} (hp : s₀.p ≠ 0) :
    toroWaveCurve γ s₀ s₀.p = 0 := by
  rw [toroWaveCurve_def]; split_ifs with h
  · exact absurd h (lt_irrefl _)
  · rw [div_self hp, Real.one_rpow, sub_self, mul_zero]

/-- Continuity of `toroWaveCurve γ s₀` on $(0, \infty)$ for any $\gamma$-admissible state $s_0$. -/
theorem continuousOn_toroWaveCurve {γ : ℝ} {s₀ : PrimState} (hs₀ : IsPrimAdmissible γ s₀) :
    ContinuousOn (toroWaveCurve γ s₀) (Set.Ioi 0) := by
  rcases hs₀ with ⟨hγ, _, hp⟩
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hγp : 0 < γ + 1 := by linarith
  let f : ℝ → ℝ := fun p ↦
    (p - s₀.p) * Real.sqrt ((2 / ((γ + 1) * s₀.rho)) / (p + ((γ - 1) / (γ + 1)) * s₀.p))
  let g : ℝ → ℝ := fun p ↦
    (2 * s₀.soundSpeed γ / (γ - 1)) * ((p / s₀.p) ^ ((γ - 1) / (2 * γ)) - 1)
  have hf : ContinuousOn f (Set.Ici s₀.p) := by
    refine (continuous_id.sub continuous_const).continuousOn.mul (ContinuousOn.sqrt ?_)
    refine continuousOn_const.div (continuous_id.add continuous_const).continuousOn ?_
    intro p (hp_ge : s₀.p ≤ p)
    have hB : 0 < ((γ - 1) / (γ + 1)) * s₀.p := by positivity
    exact (by linarith : 0 < p + ((γ - 1) / (γ + 1)) * s₀.p).ne'
  have hg : ContinuousOn g (Set.Ioi 0) := by
    refine continuousOn_const.mul (ContinuousOn.sub ?_ continuousOn_const)
    exact (continuousOn_id.div_const s₀.p).rpow_const fun p (hp_pos : 0 < p) ↦
      Or.inl (div_pos hp_pos hp).ne'
  have hIoi : {p : ℝ | s₀.p < p} = Set.Ioi s₀.p := rfl
  have hcompl : {p : ℝ | ¬ s₀.p < p} = Set.Iic s₀.p := by ext p; exact not_lt
  refine ContinuousOn.if ?_ ?_ ?_
  · intro p ⟨_, hp_fr⟩; rw [hIoi, frontier_Ioi, Set.mem_singleton_iff] at hp_fr
    subst hp_fr; simp [hp.ne']
  · rw [hIoi, closure_Ioi]; exact hf.mono Set.inter_subset_right
  · rw [hcompl, isClosed_Iic.closure_eq]; exact hg.mono Set.inter_subset_left

/-- Strict monotonicity of `toroWaveCurve γ s₀` on $(0, \infty)$ for any $\gamma$-admissible
state $s_0$. -/
theorem strictMonoOn_toroWaveCurve {γ : ℝ} {s₀ : PrimState} (hs₀ : IsPrimAdmissible γ s₀) :
    StrictMonoOn (toroWaveCurve γ s₀) (Set.Ioi 0) := by
  rcases hs₀ with ⟨hγ, hρ, hp⟩
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hγp : 0 < γ + 1 := by linarith
  have ha₀ : 0 < s₀.soundSpeed γ := s₀.soundSpeed_pos hγ0 hρ hp
  have hrare : ∀ p₁ p₂ : ℝ, 0 < p₁ → p₁ < p₂ →
      (2 * s₀.soundSpeed γ / (γ - 1)) * ((p₁ / s₀.p) ^ ((γ - 1) / (2 * γ)) - 1) <
      (2 * s₀.soundSpeed γ / (γ - 1)) * ((p₂ / s₀.p) ^ ((γ - 1) / (2 * γ)) - 1) := by
    intro p₁ p₂ hp₁ h12
    refine mul_lt_mul_of_pos_left (sub_lt_sub_right ?_ 1) (by positivity)
    exact Real.rpow_lt_rpow (div_pos hp₁ hp).le (div_lt_div_of_pos_right h12 hp) (by positivity)
  have hshock : ∀ p₁ p₂ : ℝ, s₀.p ≤ p₁ → p₁ < p₂ →
      (p₁ - s₀.p) * Real.sqrt ((2 / ((γ + 1) * s₀.rho)) / (p₁ + ((γ - 1) / (γ + 1)) * s₀.p)) <
      (p₂ - s₀.p) * Real.sqrt ((2 / ((γ + 1) * s₀.rho)) / (p₂ + ((γ - 1) / (γ + 1)) * s₀.p)) := by
    intro p₁ p₂ hp₁ h12
    set A₀ := 2 / ((γ + 1) * s₀.rho); set B₀ := ((γ - 1) / (γ + 1)) * s₀.p
    have hA₀ : 0 < A₀ := by positivity
    have hB₀ : 0 < B₀ := by positivity
    have hd₁ : 0 < p₁ + B₀ := by linarith
    have hd₂ : 0 < p₂ + B₀ := by linarith
    have hC₀ : 0 < s₀.p + B₀ := by linarith
    have hL_nonneg : 0 ≤ (p₁ - s₀.p) * Real.sqrt (A₀ / (p₁ + B₀)) :=
      mul_nonneg (sub_nonneg.mpr hp₁) (Real.sqrt_nonneg _)
    have hR_nonneg : 0 ≤ (p₂ - s₀.p) * Real.sqrt (A₀ / (p₂ + B₀)) :=
      mul_nonneg (sub_nonneg.mpr (hp₁.trans h12.le)) (Real.sqrt_nonneg _)
    have hsq : ((p₁ - s₀.p) * Real.sqrt (A₀ / (p₁ + B₀))) ^ 2 <
        ((p₂ - s₀.p) * Real.sqrt (A₀ / (p₂ + B₀))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos hA₀ hd₁).le, Real.sq_sqrt (div_pos hA₀ hd₂).le]
      set x₁ := p₁ - s₀.p; set x₂ := p₂ - s₀.p
      have hx₁ : 0 ≤ x₁ := sub_nonneg.mpr hp₁
      have hx₁₂ : 0 < x₂ - x₁ := sub_pos.mpr (sub_lt_sub_right h12 s₀.p)
      have hsum : 0 < x₁ + x₂ := by linarith
      have hprod : 0 ≤ x₁ * x₂ := mul_nonneg hx₁ (by linarith)
      have hdiff : x₂ ^ 2 * (A₀ / (p₂ + B₀)) - x₁ ^ 2 * (A₀ / (p₁ + B₀)) =
          A₀ * ((x₂ - x₁) * (x₁ * x₂ + (s₀.p + B₀) * (x₁ + x₂))) / ((p₁ + B₀) * (p₂ + B₀)) := by
        have h1 : p₁ + B₀ = x₁ + (s₀.p + B₀) := by dsimp [x₁]; ring
        have h2 : p₂ + B₀ = x₂ + (s₀.p + B₀) := by dsimp [x₂]; ring
        rw [h1] at hd₁; rw [h2] at hd₂; rw [h1, h2]; field_simp [hd₁.ne', hd₂.ne']; ring
      have hpos_diff : 0 < x₂ ^ 2 * (A₀ / (p₂ + B₀)) - x₁ ^ 2 * (A₀ / (p₁ + B₀)) := by
        rw [hdiff]; positivity
      linarith
    nlinarith [hL_nonneg, hR_nonneg]
  intro p₁ hp₁ p₂ hp₂ h12
  simp only [Set.mem_Ioi] at hp₁ hp₂
  by_cases h₂ : p₂ ≤ s₀.p
  · have hn₁ : ¬ s₀.p < p₁ := not_lt.mpr (h12.le.trans h₂)
    have hn₂ : ¬ s₀.p < p₂ := not_lt.mpr h₂
    simp only [toroWaveCurve_def, hn₁, hn₂, ↓reduceIte]
    exact hrare p₁ p₂ hp₁ h12
  · push Not at h₂
    simp only [toroWaveCurve_def, h₂, ↓reduceIte]
    by_cases h₁ : s₀.p < p₁
    · simp only [h₁, ↓reduceIte]
      exact hshock p₁ p₂ h₁.le h12
    · push Not at h₁
      have hs0 : (s₀.p - s₀.p) * Real.sqrt
          ((2 / ((γ + 1) * s₀.rho)) / (s₀.p + ((γ - 1) / (γ + 1)) * s₀.p)) = 0 := by simp
      have hpos_shock : 0 < (p₂ - s₀.p) * Real.sqrt
          ((2 / ((γ + 1) * s₀.rho)) / (p₂ + ((γ - 1) / (γ + 1)) * s₀.p)) := by
        rw [← hs0]; exact hshock s₀.p p₂ le_rfl h₂
      have hle_rare : toroWaveCurve γ s₀ p₁ ≤ 0 := by
        rcases h₁.eq_or_lt with rfl | hlt
        · rw [toroWaveCurve_self hp.ne']
        · have hn₁ : ¬ s₀.p < p₁ := not_lt.mpr hlt.le
          simp only [toroWaveCurve_def, hn₁, ↓reduceIte]
          have hz := hrare p₁ s₀.p hp₁ hlt
          rw [div_self hp.ne', Real.one_rpow, sub_self, mul_zero] at hz; exact hz.le
      exact hle_rare.trans_lt hpos_shock

/-- Positivity characterization of `toroWaveCurve` on $(0, \infty)$. -/
theorem toroWaveCurve_pos_iff {γ : ℝ} {s₀ : PrimState} (hs₀ : IsPrimAdmissible γ s₀) {p : ℝ}
    (hp : 0 < p) : 0 < toroWaveCurve γ s₀ p ↔ s₀.p < p := by
  have hmono := strictMonoOn_toroWaveCurve hs₀
  rw [← toroWaveCurve_self (γ := γ) hs₀.2.2.ne']; exact hmono.lt_iff_lt hs₀.2.2 hp

/-- Negativity characterization of `toroWaveCurve` on $(0, \infty)$. -/
theorem toroWaveCurve_neg_iff {γ : ℝ} {s₀ : PrimState} (hs₀ : IsPrimAdmissible γ s₀) {p : ℝ}
    (hp : 0 < p) : toroWaveCurve γ s₀ p < 0 ↔ p < s₀.p := by
  have hmono := strictMonoOn_toroWaveCurve hs₀
  rw [← toroWaveCurve_self (γ := γ) hs₀.2.2.ne']; exact hmono.lt_iff_lt hp hs₀.2.2

/-- Unique zero characterization of `toroWaveCurve` on $(0, \infty)$. -/
theorem toroWaveCurve_eq_zero_iff {γ : ℝ} {s₀ : PrimState} (hs₀ : IsPrimAdmissible γ s₀) {p : ℝ}
    (hp : 0 < p) : toroWaveCurve γ s₀ p = 0 ↔ p = s₀.p := by
  constructor
  · intro heq
    rcases lt_trichotomy p s₀.p with hlt | rfl | hgt
    · exact absurd heq ((toroWaveCurve_neg_iff hs₀ hp).mpr hlt).ne
    · rfl
    · exact absurd heq ((toroWaveCurve_pos_iff hs₀ hp).mpr hgt).ne'
  · rintro rfl; exact toroWaveCurve_self hs₀.2.2.ne'

private def PrimState.reflect (s : PrimState) : PrimState := ⟨s.rho, -s.u, s.p⟩

private lemma PrimState.reflect_soundSpeed (γ : ℝ) (s : PrimState) :
    s.reflect.soundSpeed γ = s.soundSpeed γ := by simp [PrimState.soundSpeed_def, PrimState.reflect]

private lemma isPrimAdmissible_reflect_iff (γ : ℝ) (s : PrimState) :
    IsPrimAdmissible γ s.reflect ↔ IsPrimAdmissible γ s := by
  simp [isPrimAdmissible_iff, PrimState.reflect]

private lemma isJumpRH_reflect_iff (γ s : ℝ) (sL sR : PrimState) :
    IsJumpRH γ (-s) sR.reflect sL.reflect ↔ IsJumpRH γ s sL sR := by
  simp only [isJumpRH_iff_components, PrimState.reflect]
  constructor <;> rintro ⟨h0, h1, h2⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

private lemma isThreeShock_iff_isOneShock_reflect (γ s : ℝ) (sL sR : PrimState) :
    IsThreeShock γ s sL sR ↔ IsOneShock γ (-s) sR.reflect sL.reflect := by
  rw [isThreeShock_iff, isOneShock_iff, isPrimAdmissible_reflect_iff, isPrimAdmissible_reflect_iff,
    isJumpRH_reflect_iff, PrimState.reflect_soundSpeed, PrimState.reflect_soundSpeed]
  change _ ∧ _ ∧ _ ∧ _ ↔ _ ∧ _ ∧ _ ∧ -sL.u - sL.soundSpeed γ < -s ∧ -s < -sR.u - sR.soundSpeed γ
  constructor <;> rintro ⟨hL, hR, hrh, hl1, hl2⟩ <;> exact ⟨hR, hL, hrh, by linarith, by linarith⟩

private lemma isOneShock_spec {γ s : ℝ} {sL sR : PrimState} (h : IsOneShock γ s sL sR) :
    sL.p < sR.p ∧ sL.rho < sR.rho ∧ sR.u < sL.u ∧
      sR.u = sL.u - toroWaveCurve γ sL sR.p := by
  rcases h with ⟨⟨hγ, hρL, hpL⟩, ⟨_, hρR, hpR⟩, hrh, hLaxR, hLaxL⟩
  have hγ0 : 0 < γ := zero_lt_one.trans hγ; have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hγp : 0 < γ + 1 := by linarith
  set vL := sL.u - s; set vR := sR.u - s; set aL := sL.soundSpeed γ; set aR := sR.soundSpeed γ
  have haL : 0 < aL := sL.soundSpeed_pos hγ0 hρL hpL
  have haR : 0 < aR := sR.soundSpeed_pos hγ0 hρR hpR
  have hvL_gt_aL : aL < vL := by linarith
  have hvL : 0 < vL := haL.trans hvL_gt_aL
  rw [isJumpRH_iff_components] at hrh; rcases hrh with ⟨hmass, hmom, hener⟩
  have hmass_v : sR.rho * vR = sL.rho * vL := by dsimp [vL, vR]; linarith
  have hvR : 0 < vR := (mul_pos_iff_of_pos_left hρR).mp (by rw [hmass_v]; positivity)
  have hmom_v : sR.rho * vR ^ 2 + sR.p = sL.rho * vL ^ 2 + sL.p := by
    have hcomb : (sR.rho * vR ^ 2 + sR.p) - (sL.rho * vL ^ 2 + sL.p) =
        ((sR.rho * sR.u ^ 2 + sR.p) - (sL.rho * sL.u ^ 2 + sL.p) -
          s * (sR.rho * sR.u - sL.rho * sL.u)) -
          s * ((sR.rho * sR.u - sL.rho * sL.u) - s * (sR.rho - sL.rho)) := by dsimp [vL, vR]; ring
    rw [hmom, hmass] at hcomb; linarith
  have hp_diff : sR.p - sL.p = sL.rho * vL * (vL - vR) := by
    calc sR.p - sL.p = sL.rho * vL ^ 2 - (sR.rho * vR) * vR := by linarith
      _ = sL.rho * vL ^ 2 - (sL.rho * vL) * vR := by rw [hmass_v]
      _ = sL.rho * vL * (vL - vR) := by ring
  have hener_v : (γ * sR.p / (γ - 1) + sR.rho * vR ^ 2 / 2) * vR =
      (γ * sL.p / (γ - 1) + sL.rho * vL ^ 2 / 2) * vL := by
    have hER : (sR.p / (γ - 1) + sR.rho * sR.u ^ 2 / 2 + sR.p) * sR.u -
        s * (sR.p / (γ - 1) + sR.rho * sR.u ^ 2 / 2) =
        (γ * sR.p / (γ - 1) + sR.rho * vR ^ 2 / 2) * vR + s * (sR.rho * vR ^ 2 + sR.p) +
          (s ^ 2 / 2) * (sR.rho * vR) := by dsimp [vR]; field_simp [hγ1.ne']; ring
    have hEL : (sL.p / (γ - 1) + sL.rho * sL.u ^ 2 / 2 + sL.p) * sL.u -
        s * (sL.p / (γ - 1) + sL.rho * sL.u ^ 2 / 2) =
        (γ * sL.p / (γ - 1) + sL.rho * vL ^ 2 / 2) * vL + s * (sR.rho * vR ^ 2 + sR.p) +
          (s ^ 2 / 2) * (sR.rho * vR) := by
      rw [hmom_v, hmass_v]; dsimp [vL]; field_simp [hγ1.ne']; ring
    linarith
  have haL_sq : aL ^ 2 = γ * sL.p / sL.rho := sL.soundSpeed_sq hγ0.le hρL hpL.le
  have haR_sq : aR ^ 2 = γ * sR.p / sR.rho := sR.soundSpeed_sq hγ0.le hρR hpR.le
  have hbernoulli : vR ^ 2 + 2 * aR ^ 2 / (γ - 1) = vL ^ 2 + 2 * aL ^ 2 / (γ - 1) := by
    rw [haL_sq, haR_sq]
    have hdiv : (γ * sR.p / (γ - 1) + sR.rho * vR ^ 2 / 2) * vR / (sR.rho * vR) =
        (γ * sL.p / (γ - 1) + sL.rho * vL ^ 2 / 2) * vL / (sL.rho * vL) := by rw [hener_v, hmass_v]
    field_simp [hρR.ne', hρL.ne', hvR.ne', hvL.ne', hγ1.ne'] at hdiv ⊢; linarith
  have hquad : (vR - vL) * ((γ + 1) * vL * vR - ((γ - 1) * vL ^ 2 + 2 * aL ^ 2)) = 0 := by
    have haR_elim : aR ^ 2 = aL ^ 2 * vR / vL + γ * vR * (vL - vR) := by
      have hpR_val : sR.p = sL.p + sL.rho * vL * (vL - vR) := by linarith
      have hρR_val : sR.rho = sL.rho * vL / vR := (eq_div_iff hvR.ne').mpr hmass_v
      rw [haR_sq, haL_sq, hpR_val, hρR_val]; field_simp [hρL.ne', hvL.ne', hvR.ne']
    rw [haR_elim] at hbernoulli
    have hmul := congrArg (fun t ↦ ((γ - 1) * vL) * t) hbernoulli
    field_simp [hγ1.ne', hvL.ne'] at hmul; linarith
  have hv_ne : vR - vL ≠ 0 := by
    intro hdiff; have hv_eq : vR = vL := sub_eq_zero.mp hdiff
    have hρ_eq : sR.rho = sL.rho := mul_right_cancel₀ hvL.ne' (by rwa [hv_eq] at hmass_v)
    have hp_eq : sR.p = sL.p := by
      rw [hv_eq, sub_self, mul_zero] at hp_diff; exact sub_eq_zero.mp hp_diff
    have ha_eq : aR = aL := by
      dsimp [aR, aL]; rw [PrimState.soundSpeed_def, PrimState.soundSpeed_def, hρ_eq, hp_eq]
    linarith
  have hprandtl : (γ + 1) * vL * vR = (γ - 1) * vL ^ 2 + 2 * aL ^ 2 := by
    linarith [(mul_eq_zero.mp hquad).resolve_left hv_ne]
  have hv_gap : (γ + 1) * vL * (vL - vR) = 2 * (vL ^ 2 - aL ^ 2) := by linarith
  have hv_lt : vR < vL := by
    have hpos : 0 < (γ + 1) * vL * (vL - vR) := by rw [hv_gap]; nlinarith [hvL_gt_aL, haL]
    linarith [(mul_pos_iff_of_pos_left (mul_pos hγp hvL)).mp hpos]
  have hp_lt : sL.p < sR.p := by
    have : 0 < sR.p - sL.p := by rw [hp_diff]; exact mul_pos (mul_pos hρL hvL) (sub_pos.mpr hv_lt)
    linarith
  have hρ_lt : sL.rho < sR.rho := by
    have hmul : sL.rho * vL < sR.rho * vL := by
      rw [← hmass_v]; exact mul_lt_mul_of_pos_left hv_lt hρR
    exact lt_of_mul_lt_mul_right hmul hvL.le
  refine ⟨hp_lt, hρ_lt, by linarith, ?_⟩
  simp only [toroWaveCurve_def, hp_lt, ↓reduceIte]
  set A₀ := 2 / ((γ + 1) * sL.rho); set B₀ := ((γ - 1) / (γ + 1)) * sL.p
  have hA₀ : 0 < A₀ := by positivity
  have hB₀ : 0 < B₀ := by positivity
  have hden : 0 < sR.p + B₀ := by linarith
  have hden_eq : sR.p + B₀ = sL.rho ^ 2 * vL ^ 2 * A₀ := by
    have hγpL : γ * sL.p = sL.rho * aL ^ 2 := by rw [haL_sq]; field_simp [hρL.ne']
    have h1 : sR.p + B₀ = sL.rho * vL * (vL - vR) + 2 * (γ * sL.p) / (γ + 1) := by
      dsimp [B₀]; rw [sub_eq_iff_eq_add.mp hp_diff]; field_simp [hγp.ne']; ring
    rw [h1, hγpL]; dsimp [A₀]; field_simp [hγp.ne', hρL.ne']
    linarith [congrArg (fun t ↦ sL.rho * t) hv_gap]
  have hsq : (vL - vR) ^ 2 = ((sR.p - sL.p) * Real.sqrt (A₀ / (sR.p + B₀))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_pos hA₀ hden).le, hp_diff, hden_eq]
    field_simp [hρL.ne', hvL.ne', hA₀.ne']
  have heq_sqrt : vL - vR = (sR.p - sL.p) * Real.sqrt (A₀ / (sR.p + B₀)) := by
    have hpos_lhs : 0 ≤ vL - vR := (sub_pos.mpr hv_lt).le
    have hpos_rhs : 0 ≤ (sR.p - sL.p) * Real.sqrt (A₀ / (sR.p + B₀)) :=
      mul_nonneg (sub_pos.mpr hp_lt).le (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq hpos_lhs, ← Real.sqrt_sq hpos_rhs, hsq]
  linarith

/-- Pressure increases across a Lax 1-shock ($p_L < p_R$). -/
theorem isOneShock_p_lt {γ s : ℝ} {sL sR : PrimState} (h : IsOneShock γ s sL sR) :
    sL.p < sR.p := (isOneShock_spec h).1

/-- Density increases across a Lax 1-shock ($\rho_L < \rho_R$). -/
theorem isOneShock_rho_lt {γ s : ℝ} {sL sR : PrimState} (h : IsOneShock γ s sL sR) :
    sL.rho < sR.rho := (isOneShock_spec h).2.1

/-- Velocity decreases across a Lax 1-shock ($u_R < u_L$). -/
theorem isOneShock_u_lt {γ s : ℝ} {sL sR : PrimState} (h : IsOneShock γ s sL sR) :
    sR.u < sL.u := (isOneShock_spec h).2.2.1

/-- Exact Toro pressure–velocity shock relation across a Lax 1-shock:
$u_R = u_L - f_\gamma^{\mathrm{wave}}(W_L, p_R)$. -/
theorem isOneShock_toro_eq {γ s : ℝ} {sL sR : PrimState} (h : IsOneShock γ s sL sR) :
    sR.u = sL.u - toroWaveCurve γ sL sR.p := (isOneShock_spec h).2.2.2

/-- Pressure decreases across a Lax 3-shock ($p_R < p_L$). -/
theorem isThreeShock_p_gt {γ s : ℝ} {sL sR : PrimState} (h : IsThreeShock γ s sL sR) :
    sR.p < sL.p := by
  simpa [PrimState.reflect] using
    isOneShock_p_lt ((isThreeShock_iff_isOneShock_reflect γ s sL sR).mp h)

/-- Density decreases across a Lax 3-shock ($\rho_R < \rho_L$). -/
theorem isThreeShock_rho_gt {γ s : ℝ} {sL sR : PrimState} (h : IsThreeShock γ s sL sR) :
    sR.rho < sL.rho := by
  simpa [PrimState.reflect] using
    isOneShock_rho_lt ((isThreeShock_iff_isOneShock_reflect γ s sL sR).mp h)

/-- Velocity decreases across a Lax 3-shock ($u_R < u_L$). -/
theorem isThreeShock_u_lt {γ s : ℝ} {sL sR : PrimState} (h : IsThreeShock γ s sL sR) :
    sR.u < sL.u := by
  have hu := isOneShock_u_lt ((isThreeShock_iff_isOneShock_reflect γ s sL sR).mp h)
  change -sL.u < -sR.u at hu; linarith

/-- Exact Toro pressure–velocity shock relation across a Lax 3-shock:
$u_L = u_R + f_\gamma^{\mathrm{wave}}(W_R, p_L)$. -/
theorem isThreeShock_toro_eq {γ s : ℝ} {sL sR : PrimState} (h : IsThreeShock γ s sL sR) :
    sL.u = sR.u + toroWaveCurve γ sR sL.p := by
  have htoro := isOneShock_toro_eq ((isThreeShock_iff_isOneShock_reflect γ s sL sR).mp h)
  have hrefl : toroWaveCurve γ sR.reflect sL.p = toroWaveCurve γ sR sL.p := by
    simp only [toroWaveCurve_def, PrimState.reflect_soundSpeed]; rfl
  change -sL.u = -sR.u - toroWaveCurve γ sR.reflect sL.p at htoro
  rw [hrefl] at htoro; linarith

end ShocksContactsAndWaveCurve

/-! ### 3. Centered Rarefactions and Elementary Wave Curves -/

section RarefactionsAndWaveCurves

/-- Centered 1-rarefaction self-similar fan profile $W_{R_1}(\xi)$ anchored at left state `sL`. -/
def centeredOneRarefaction (γ : ℝ) (sL : PrimState) (ξ : ℝ) : PrimState :=
  let aL := sL.soundSpeed γ; let a := ((γ - 1) * (sL.u - ξ) + 2 * aL) / (γ + 1)
  let ρ := sL.rho * (a / aL) ^ (2 / (γ - 1))
  ⟨ρ, ((γ - 1) * sL.u + 2 * aL + 2 * ξ) / (γ + 1), ρ * a ^ 2 / γ⟩

theorem centeredOneRarefaction_def (γ : ℝ) (sL : PrimState) (ξ : ℝ) :
    centeredOneRarefaction γ sL ξ =
      let aL := sL.soundSpeed γ; let a := ((γ - 1) * (sL.u - ξ) + 2 * aL) / (γ + 1)
      let ρ := sL.rho * (a / aL) ^ (2 / (γ - 1))
      ⟨ρ, ((γ - 1) * sL.u + 2 * aL + 2 * ξ) / (γ + 1), ρ * a ^ 2 / γ⟩ := rfl

@[simp, grind =] theorem centeredOneRarefaction_rho (γ : ℝ) (sL : PrimState) (ξ : ℝ) :
    (centeredOneRarefaction γ sL ξ).rho = sL.rho * ((((γ - 1) * (sL.u - ξ) +
      2 * sL.soundSpeed γ) / (γ + 1)) / sL.soundSpeed γ) ^ (2 / (γ - 1)) := rfl

@[simp, grind =] theorem centeredOneRarefaction_u (γ : ℝ) (sL : PrimState) (ξ : ℝ) :
    (centeredOneRarefaction γ sL ξ).u =
      ((γ - 1) * sL.u + 2 * sL.soundSpeed γ + 2 * ξ) / (γ + 1) := rfl

@[simp, grind =] theorem centeredOneRarefaction_p (γ : ℝ) (sL : PrimState) (ξ : ℝ) :
    (centeredOneRarefaction γ sL ξ).p = sL.rho * ((((γ - 1) * (sL.u - ξ) +
      2 * sL.soundSpeed γ) / (γ + 1)) / sL.soundSpeed γ) ^ (2 / (γ - 1)) *
      (((γ - 1) * (sL.u - ξ) + 2 * sL.soundSpeed γ) / (γ + 1)) ^ 2 / γ := rfl

/-- Centered 3-rarefaction self-similar fan profile $W_{R_3}(\xi)$ anchored at right state `sR`. -/
def centeredThreeRarefaction (γ : ℝ) (sR : PrimState) (ξ : ℝ) : PrimState :=
  let aR := sR.soundSpeed γ; let a := ((γ - 1) * (ξ - sR.u) + 2 * aR) / (γ + 1)
  let ρ := sR.rho * (a / aR) ^ (2 / (γ - 1))
  ⟨ρ, ((γ - 1) * sR.u - 2 * aR + 2 * ξ) / (γ + 1), ρ * a ^ 2 / γ⟩

theorem centeredThreeRarefaction_def (γ : ℝ) (sR : PrimState) (ξ : ℝ) :
    centeredThreeRarefaction γ sR ξ =
      let aR := sR.soundSpeed γ; let a := ((γ - 1) * (ξ - sR.u) + 2 * aR) / (γ + 1)
      let ρ := sR.rho * (a / aR) ^ (2 / (γ - 1))
      ⟨ρ, ((γ - 1) * sR.u - 2 * aR + 2 * ξ) / (γ + 1), ρ * a ^ 2 / γ⟩ := rfl

@[simp, grind =] theorem centeredThreeRarefaction_rho (γ : ℝ) (sR : PrimState) (ξ : ℝ) :
    (centeredThreeRarefaction γ sR ξ).rho = sR.rho * ((((γ - 1) * (ξ - sR.u) +
      2 * sR.soundSpeed γ) / (γ + 1)) / sR.soundSpeed γ) ^ (2 / (γ - 1)) := rfl

@[simp, grind =] theorem centeredThreeRarefaction_u (γ : ℝ) (sR : PrimState) (ξ : ℝ) :
    (centeredThreeRarefaction γ sR ξ).u =
      ((γ - 1) * sR.u - 2 * sR.soundSpeed γ + 2 * ξ) / (γ + 1) := rfl

@[simp, grind =] theorem centeredThreeRarefaction_p (γ : ℝ) (sR : PrimState) (ξ : ℝ) :
    (centeredThreeRarefaction γ sR ξ).p = sR.rho * ((((γ - 1) * (ξ - sR.u) +
      2 * sR.soundSpeed γ) / (γ + 1)) / sR.soundSpeed γ) ^ (2 / (γ - 1)) *
      (((γ - 1) * (ξ - sR.u) + 2 * sR.soundSpeed γ) / (γ + 1)) ^ 2 / γ := rfl

private lemma centeredThreeRarefaction_eq_reflect (γ : ℝ) (sR : PrimState) (ξ : ℝ) :
    centeredThreeRarefaction γ sR ξ = (centeredOneRarefaction γ sR.reflect (-ξ)).reflect := by
  have hu : sR.reflect.u = -sR.u := rfl
  have hρ : sR.reflect.rho = sR.rho := rfl
  have ha : ((γ - 1) * (-sR.u - -ξ) + 2 * sR.soundSpeed γ) / (γ + 1) =
      ((γ - 1) * (ξ - sR.u) + 2 * sR.soundSpeed γ) / (γ + 1) := by ring
  ext
  · rw [PrimState.reflect, centeredThreeRarefaction_rho, centeredOneRarefaction_rho, hρ,
      PrimState.reflect_soundSpeed, hu, ha]
  · rw [PrimState.reflect, centeredThreeRarefaction_u, centeredOneRarefaction_u, hu,
      PrimState.reflect_soundSpeed]; ring
  · rw [PrimState.reflect, centeredThreeRarefaction_p, centeredOneRarefaction_p, hρ,
      PrimState.reflect_soundSpeed, hu, ha]

/-- Whenever its affine sound speed is positive, `centeredOneRarefaction` is $\gamma$-admissible. -/
theorem isPrimAdmissible_centeredOneRarefaction {γ : ℝ} {sL : PrimState} {ξ : ℝ}
    (hsL : IsPrimAdmissible γ sL)
    (ha : 0 < ((γ - 1) * (sL.u - ξ) + 2 * sL.soundSpeed γ) / (γ + 1)) :
    IsPrimAdmissible γ (centeredOneRarefaction γ sL ξ) := by
  rcases hsL with ⟨hγ, hρL, hpL⟩
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have haL : 0 < sL.soundSpeed γ := sL.soundSpeed_pos hγ0 hρL hpL
  have hρ_pos : 0 < (centeredOneRarefaction γ sL ξ).rho := by
    rw [centeredOneRarefaction_rho]; exact mul_pos hρL (Real.rpow_pos_of_pos (div_pos ha haL) _)
  refine ⟨hγ, hρ_pos, ?_⟩
  change 0 < (centeredOneRarefaction γ sL ξ).rho *
    (((γ - 1) * (sL.u - ξ) + 2 * sL.soundSpeed γ) / (γ + 1)) ^ 2 / γ
  positivity

/-- Whenever its affine sound speed is positive, `centeredThreeRarefaction` is
$\gamma$-admissible. -/
theorem isPrimAdmissible_centeredThreeRarefaction {γ : ℝ} {sR : PrimState} {ξ : ℝ}
    (hsR : IsPrimAdmissible γ sR)
    (ha : 0 < ((γ - 1) * (ξ - sR.u) + 2 * sR.soundSpeed γ) / (γ + 1)) :
    IsPrimAdmissible γ (centeredThreeRarefaction γ sR ξ) := by
  rw [centeredThreeRarefaction_eq_reflect, isPrimAdmissible_reflect_iff]
  refine isPrimAdmissible_centeredOneRarefaction ((isPrimAdmissible_reflect_iff γ sR).mpr hsR) ?_
  rw [PrimState.reflect_soundSpeed]
  change 0 < ((γ - 1) * (-sR.u - -ξ) + 2 * sR.soundSpeed γ) / (γ + 1)
  simpa [sub_eq_add_neg, add_comm] using ha

/-- Local sound speed of `centeredOneRarefaction` equals its affine sound speed formula whenever the
latter is nonnegative. -/
theorem soundSpeed_centeredOneRarefaction {γ : ℝ} {sL : PrimState} {ξ : ℝ}
    (hsL : IsPrimAdmissible γ sL)
    (ha : 0 ≤ ((γ - 1) * (sL.u - ξ) + 2 * sL.soundSpeed γ) / (γ + 1)) :
    (centeredOneRarefaction γ sL ξ).soundSpeed γ =
      ((γ - 1) * (sL.u - ξ) + 2 * sL.soundSpeed γ) / (γ + 1) := by
  rcases hsL with ⟨hγ, hρL, hpL⟩
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  by_cases ha0 : ((γ - 1) * (sL.u - ξ) + 2 * sL.soundSpeed γ) / (γ + 1) = 0
  · rw [PrimState.soundSpeed_def, centeredOneRarefaction_p, centeredOneRarefaction_rho, ha0]; simp
  · have ha_pos : 0 < ((γ - 1) * (sL.u - ξ) + 2 * sL.soundSpeed γ) / (γ + 1) :=
      lt_of_le_of_ne ha (Ne.symm ha0)
    have hρ_pos : 0 < (centeredOneRarefaction γ sL ξ).rho :=
      (isPrimAdmissible_centeredOneRarefaction ⟨hγ, hρL, hpL⟩ ha_pos).2.1
    rw [PrimState.soundSpeed_def]
    have heq : γ * (centeredOneRarefaction γ sL ξ).p / (centeredOneRarefaction γ sL ξ).rho =
        (((γ - 1) * (sL.u - ξ) + 2 * sL.soundSpeed γ) / (γ + 1)) ^ 2 := by
      change γ * ((centeredOneRarefaction γ sL ξ).rho *
        (((γ - 1) * (sL.u - ξ) + 2 * sL.soundSpeed γ) / (γ + 1)) ^ 2 / γ) /
        (centeredOneRarefaction γ sL ξ).rho = _
      field_simp [hγ0.ne', hρ_pos.ne']
    rw [heq, Real.sqrt_sq ha]

private lemma centeredOneRarefaction_u_eq_add {γ : ℝ} (hγp : γ + 1 ≠ 0) (sL : PrimState) (ξ : ℝ) :
    (centeredOneRarefaction γ sL ξ).u =
      ξ + ((γ - 1) * (sL.u - ξ) + 2 * sL.soundSpeed γ) / (γ + 1) := by
  rw [centeredOneRarefaction_u]; field_simp [hγp]; ring

private lemma centeredOneRarefaction_hasDerivAt_components {γ : ℝ} {sL : PrimState} {ξ : ℝ}
    (hsL : IsPrimAdmissible γ sL)
    (ha : 0 < ((γ - 1) * (sL.u - ξ) + 2 * sL.soundSpeed γ) / (γ + 1)) :
    let a := ((γ - 1) * (sL.u - ξ) + 2 * sL.soundSpeed γ) / (γ + 1)
    let ρ := (centeredOneRarefaction γ sL ξ).rho
    HasDerivAt (fun t ↦ (centeredOneRarefaction γ sL t).rho) (-(2 / (γ + 1)) * ρ / a) ξ ∧
      HasDerivAt (fun t ↦ (centeredOneRarefaction γ sL t).u) (2 / (γ + 1)) ξ ∧
      HasDerivAt (fun t ↦ (centeredOneRarefaction γ sL t).u ^ 2)
        (2 * (centeredOneRarefaction γ sL ξ).u * (2 / (γ + 1))) ξ ∧
      HasDerivAt (fun t ↦ (centeredOneRarefaction γ sL t).p) (-(2 / (γ + 1)) * ρ * a) ξ := by
  rcases hsL with ⟨hγ, hρL, hpL⟩
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hγp : 0 < γ + 1 := by linarith
  have haL : 0 < sL.soundSpeed γ := sL.soundSpeed_pos hγ0 hρL hpL
  set aFn : ℝ → ℝ := fun t ↦ ((γ - 1) * (sL.u - t) + 2 * sL.soundSpeed γ) / (γ + 1)
  have ha_deriv : HasDerivAt aFn (-(γ - 1) / (γ + 1)) ξ := by
    have h1 : HasDerivAt (fun t ↦ (γ - 1) * (sL.u - t) + 2 * sL.soundSpeed γ) (-(γ - 1)) ξ := by
      simpa using (((hasDerivAt_id ξ).const_sub sL.u).const_mul (γ - 1)).add_const
        (2 * sL.soundSpeed γ)
    simpa [aFn] using h1.div_const (γ + 1)
  have hratio_deriv : HasDerivAt (fun t ↦ aFn t / sL.soundSpeed γ)
      ((-(γ - 1) / (γ + 1)) / sL.soundSpeed γ) ξ := ha_deriv.div_const (sL.soundSpeed γ)
  have hρ_deriv : HasDerivAt (fun t ↦ (centeredOneRarefaction γ sL t).rho)
      (-(2 / (γ + 1)) * (centeredOneRarefaction γ sL ξ).rho / aFn ξ) ξ := by
    have hrpow :=
      (hratio_deriv.rpow_const (p := 2 / (γ - 1)) (Or.inl (div_pos ha haL).ne')).const_mul sL.rho
    refine hrpow.congr_deriv ?_
    have hrpow_eq : (aFn ξ / sL.soundSpeed γ) ^ (2 / (γ - 1) - 1) =
        (aFn ξ / sL.soundSpeed γ) ^ (2 / (γ - 1)) / (aFn ξ / sL.soundSpeed γ) := by
      rw [Real.rpow_sub (div_pos ha haL), Real.rpow_one]
    rw [hrpow_eq, centeredOneRarefaction_rho]
    change sL.rho * ((-(γ - 1) / (γ + 1) / sL.soundSpeed γ) * (2 / (γ - 1)) *
      ((aFn ξ / sL.soundSpeed γ) ^ (2 / (γ - 1)) / (aFn ξ / sL.soundSpeed γ))) =
      -(2 / (γ + 1)) * (sL.rho * (aFn ξ / sL.soundSpeed γ) ^ (2 / (γ - 1))) / aFn ξ
    field_simp [hγ1.ne', hγp.ne', haL.ne', ha.ne']
  have hu_deriv : HasDerivAt (fun t ↦ (centeredOneRarefaction γ sL t).u) (2 / (γ + 1)) ξ := by
    have h1 : HasDerivAt (fun t ↦ (γ - 1) * sL.u + 2 * sL.soundSpeed γ + 2 * t) 2 ξ := by
      simpa using ((hasDerivAt_id ξ).const_mul 2).const_add ((γ - 1) * sL.u + 2 * sL.soundSpeed γ)
    simpa [centeredOneRarefaction_u] using h1.div_const (γ + 1)
  have hu_sq : HasDerivAt (fun t ↦ (centeredOneRarefaction γ sL t).u ^ 2)
      (2 * (centeredOneRarefaction γ sL ξ).u * (2 / (γ + 1))) ξ := by
    have h1 : HasDerivAt (fun t ↦ (centeredOneRarefaction γ sL t).u ^ 2)
        ((2 / (γ + 1)) * (centeredOneRarefaction γ sL ξ).u +
          (centeredOneRarefaction γ sL ξ).u * (2 / (γ + 1))) ξ := by
      simpa only [sq, Pi.mul_def] using hu_deriv.mul hu_deriv
    refine h1.congr_deriv ?_; ring
  have hp_deriv : HasDerivAt (fun t ↦ (centeredOneRarefaction γ sL t).p)
      (-(2 / (γ + 1)) * (centeredOneRarefaction γ sL ξ).rho * aFn ξ) ξ := by
    have ha_sq : HasDerivAt (fun t ↦ aFn t ^ 2) (2 * aFn ξ * (-(γ - 1) / (γ + 1))) ξ := by
      have h1 : HasDerivAt (fun t ↦ aFn t ^ 2)
          ((-(γ - 1) / (γ + 1)) * aFn ξ + aFn ξ * (-(γ - 1) / (γ + 1))) ξ := by
        simpa only [sq, Pi.mul_def] using ha_deriv.mul ha_deriv
      refine h1.congr_deriv ?_; ring
    refine ((hρ_deriv.mul ha_sq).div_const γ).congr_deriv ?_
    field_simp [hγ0.ne', hγp.ne', ha.ne']; ring
  exact ⟨hρ_deriv, hu_deriv, hu_sq, hp_deriv⟩

/-- Exact self-similar mass antiderivative identity along a centered 1-rarefaction:
$\frac{d}{d\xi}\bigl(\xi \rho_{R_1}(\xi) - \rho_{R_1}(\xi) u_{R_1}(\xi)\bigr) = \rho_{R_1}(\xi)$. -/
theorem hasDerivAt_centeredOneRarefaction_mass_antideriv {γ : ℝ} {sL : PrimState} {ξ : ℝ}
    (hsL : IsPrimAdmissible γ sL)
    (ha : 0 < ((γ - 1) * (sL.u - ξ) + 2 * sL.soundSpeed γ) / (γ + 1)) :
    HasDerivAt
      (fun t ↦ t * (centeredOneRarefaction γ sL t).rho -
        (centeredOneRarefaction γ sL t).rho * (centeredOneRarefaction γ sL t).u)
      (centeredOneRarefaction γ sL ξ).rho ξ := by
  have hγp : 0 < γ + 1 := by linarith [hsL.1]
  have hnum : (γ - 1) * (sL.u - ξ) + 2 * sL.soundSpeed γ ≠ 0 :=
    ((div_pos_iff_of_pos_right hγp).mp ha).ne'
  rcases centeredOneRarefaction_hasDerivAt_components hsL ha with ⟨hρ, hu, _, _⟩
  refine (((hasDerivAt_id ξ).mul hρ).sub (hρ.mul hu)).congr_deriv ?_
  simp only [id_eq, one_mul]
  rw [centeredOneRarefaction_u_eq_add hγp.ne']
  field_simp [hγp.ne', hnum]; ring

/-- Exact self-similar momentum antiderivative identity along a centered 1-rarefaction:
$\frac{d}{d\xi}\bigl(\xi (\rho_{R_1}(\xi) u_{R_1}(\xi)) - (\rho_{R_1}(\xi) u_{R_1}(\xi)^2 +
p_{R_1}(\xi))\bigr) = \rho_{R_1}(\xi) u_{R_1}(\xi)$. -/
theorem hasDerivAt_centeredOneRarefaction_mom_antideriv {γ : ℝ} {sL : PrimState} {ξ : ℝ}
    (hsL : IsPrimAdmissible γ sL)
    (ha : 0 < ((γ - 1) * (sL.u - ξ) + 2 * sL.soundSpeed γ) / (γ + 1)) :
    HasDerivAt
      (fun t ↦ t * ((centeredOneRarefaction γ sL t).rho * (centeredOneRarefaction γ sL t).u) -
        ((centeredOneRarefaction γ sL t).rho * (centeredOneRarefaction γ sL t).u ^ 2 +
          (centeredOneRarefaction γ sL t).p))
      ((centeredOneRarefaction γ sL ξ).rho * (centeredOneRarefaction γ sL ξ).u) ξ := by
  have hγp : 0 < γ + 1 := by linarith [hsL.1]
  have hnum : (γ - 1) * (sL.u - ξ) + 2 * sL.soundSpeed γ ≠ 0 :=
    ((div_pos_iff_of_pos_right hγp).mp ha).ne'
  rcases centeredOneRarefaction_hasDerivAt_components hsL ha with ⟨hρ, hu, hu_sq, hp⟩
  have hmom : HasDerivAt (fun t ↦ (centeredOneRarefaction γ sL t).rho *
      (centeredOneRarefaction γ sL t).u) _ ξ := hρ.mul hu
  refine (((hasDerivAt_id ξ).mul hmom).sub ((hρ.mul hu_sq).add hp)).congr_deriv ?_
  simp only [id_eq, one_mul]
  rw [centeredOneRarefaction_u_eq_add hγp.ne']
  field_simp [hγp.ne', hnum]; ring

/-- Vanishing self-similar mass residual $-\xi \rho_{R_1}'(\xi) + (\rho_{R_1} u_{R_1})'(\xi) = 0$
along a centered 1-rarefaction. -/
theorem centeredOneRarefaction_mass_residual {γ : ℝ} {sL : PrimState} {ξ : ℝ}
    (hsL : IsPrimAdmissible γ sL)
    (ha : 0 < ((γ - 1) * (sL.u - ξ) + 2 * sL.soundSpeed γ) / (γ + 1)) :
    -ξ * deriv (fun t ↦ (centeredOneRarefaction γ sL t).rho) ξ +
      deriv (fun t ↦ (centeredOneRarefaction γ sL t).rho *
        (centeredOneRarefaction γ sL t).u) ξ = 0 := by
  have hγp : 0 < γ + 1 := by linarith [hsL.1]
  have hnum : (γ - 1) * (sL.u - ξ) + 2 * sL.soundSpeed γ ≠ 0 :=
    ((div_pos_iff_of_pos_right hγp).mp ha).ne'
  rcases centeredOneRarefaction_hasDerivAt_components hsL ha with ⟨hρ, hu, _, _⟩
  have hmom : HasDerivAt (fun t ↦ (centeredOneRarefaction γ sL t).rho *
      (centeredOneRarefaction γ sL t).u) _ ξ := hρ.mul hu
  rw [hρ.deriv, hmom.deriv, centeredOneRarefaction_u_eq_add hγp.ne']
  field_simp [hγp.ne', hnum]; ring

/-- Vanishing self-similar momentum residual
$-\xi (\rho_{R_1} u_{R_1})'(\xi) + (\rho_{R_1} u_{R_1}^2 + p_{R_1})'(\xi) = 0$ along a centered
1-rarefaction. -/
theorem centeredOneRarefaction_mom_residual {γ : ℝ} {sL : PrimState} {ξ : ℝ}
    (hsL : IsPrimAdmissible γ sL)
    (ha : 0 < ((γ - 1) * (sL.u - ξ) + 2 * sL.soundSpeed γ) / (γ + 1)) :
    -ξ * deriv (fun t ↦ (centeredOneRarefaction γ sL t).rho *
        (centeredOneRarefaction γ sL t).u) ξ +
      deriv (fun t ↦ (centeredOneRarefaction γ sL t).rho *
        (centeredOneRarefaction γ sL t).u ^ 2 + (centeredOneRarefaction γ sL t).p) ξ = 0 := by
  have hγp : 0 < γ + 1 := by linarith [hsL.1]
  have hnum : (γ - 1) * (sL.u - ξ) + 2 * sL.soundSpeed γ ≠ 0 :=
    ((div_pos_iff_of_pos_right hγp).mp ha).ne'
  rcases centeredOneRarefaction_hasDerivAt_components hsL ha with ⟨hρ, hu, hu_sq, hp⟩
  have hmom : HasDerivAt (fun t ↦ (centeredOneRarefaction γ sL t).rho *
      (centeredOneRarefaction γ sL t).u) _ ξ := hρ.mul hu
  have hflux : HasDerivAt (fun t ↦ (centeredOneRarefaction γ sL t).rho *
      (centeredOneRarefaction γ sL t).u ^ 2 + (centeredOneRarefaction γ sL t).p) _ ξ :=
    (hρ.mul hu_sq).add hp
  rw [hmom.deriv, hflux.deriv, centeredOneRarefaction_u_eq_add hγp.ne']
  field_simp [hγp.ne', hnum]; ring

private lemma ha_reflect_pos {γ : ℝ} {sR : PrimState} {ξ : ℝ}
    (ha : 0 < ((γ - 1) * (ξ - sR.u) + 2 * sR.soundSpeed γ) / (γ + 1)) :
    0 < ((γ - 1) * (sR.reflect.u - (-ξ)) + 2 * sR.reflect.soundSpeed γ) / (γ + 1) := by
  rw [PrimState.reflect_soundSpeed]
  change 0 < ((γ - 1) * (-sR.u - -ξ) + 2 * sR.soundSpeed γ) / (γ + 1)
  simpa [sub_eq_add_neg, add_comm] using ha

/-- Exact self-similar mass antiderivative identity along a centered 3-rarefaction:
$\frac{d}{d\xi}\bigl(\xi \rho_{R_3}(\xi) - \rho_{R_3}(\xi) u_{R_3}(\xi)\bigr) = \rho_{R_3}(\xi)$. -/
theorem hasDerivAt_centeredThreeRarefaction_mass_antideriv {γ : ℝ} {sR : PrimState} {ξ : ℝ}
    (hsR : IsPrimAdmissible γ sR)
    (ha : 0 < ((γ - 1) * (ξ - sR.u) + 2 * sR.soundSpeed γ) / (γ + 1)) :
    HasDerivAt
      (fun t ↦ t * (centeredThreeRarefaction γ sR t).rho -
        (centeredThreeRarefaction γ sR t).rho * (centeredThreeRarefaction γ sR t).u)
      (centeredThreeRarefaction γ sR ξ).rho ξ := by
  have h1 := ((hasDerivAt_centeredOneRarefaction_mass_antideriv
    ((isPrimAdmissible_reflect_iff γ sR).mpr hsR) (ha_reflect_pos ha)).comp ξ
    (hasDerivAt_id ξ).neg).neg
  have hfun : (fun t ↦ t * (centeredThreeRarefaction γ sR t).rho -
      (centeredThreeRarefaction γ sR t).rho * (centeredThreeRarefaction γ sR t).u) =
      (-(fun t ↦ t * (centeredOneRarefaction γ sR.reflect t).rho -
        (centeredOneRarefaction γ sR.reflect t).rho *
          (centeredOneRarefaction γ sR.reflect t).u)) ∘ Neg.neg := by
    ext t; simp only [Function.comp_apply, Pi.neg_apply, centeredThreeRarefaction_eq_reflect]
    change t * (centeredOneRarefaction γ sR.reflect (-t)).rho -
      (centeredOneRarefaction γ sR.reflect (-t)).rho *
        -(centeredOneRarefaction γ sR.reflect (-t)).u = _; ring
  rw [hfun]; refine h1.congr_deriv ?_; rw [centeredThreeRarefaction_eq_reflect]
  change -((centeredOneRarefaction γ sR.reflect (-ξ)).rho * -1) =
    (centeredOneRarefaction γ sR.reflect (-ξ)).rho; ring

/-- Exact self-similar momentum antiderivative identity along a centered 3-rarefaction:
$\frac{d}{d\xi}\bigl(\xi (\rho_{R_3}(\xi) u_{R_3}(\xi)) - (\rho_{R_3}(\xi) u_{R_3}(\xi)^2 +
p_{R_3}(\xi))\bigr) = \rho_{R_3}(\xi) u_{R_3}(\xi)$. -/
theorem hasDerivAt_centeredThreeRarefaction_mom_antideriv {γ : ℝ} {sR : PrimState} {ξ : ℝ}
    (hsR : IsPrimAdmissible γ sR)
    (ha : 0 < ((γ - 1) * (ξ - sR.u) + 2 * sR.soundSpeed γ) / (γ + 1)) :
    HasDerivAt
      (fun t ↦ t * ((centeredThreeRarefaction γ sR t).rho * (centeredThreeRarefaction γ sR t).u) -
        ((centeredThreeRarefaction γ sR t).rho * (centeredThreeRarefaction γ sR t).u ^ 2 +
          (centeredThreeRarefaction γ sR t).p))
      ((centeredThreeRarefaction γ sR ξ).rho * (centeredThreeRarefaction γ sR ξ).u) ξ := by
  have h1 := (hasDerivAt_centeredOneRarefaction_mom_antideriv
    ((isPrimAdmissible_reflect_iff γ sR).mpr hsR) (ha_reflect_pos ha)).comp ξ
    (hasDerivAt_id ξ).neg
  have hfun : (fun t ↦ t * ((centeredThreeRarefaction γ sR t).rho *
        (centeredThreeRarefaction γ sR t).u) -
      ((centeredThreeRarefaction γ sR t).rho * (centeredThreeRarefaction γ sR t).u ^ 2 +
        (centeredThreeRarefaction γ sR t).p)) =
      (fun t ↦ t * ((centeredOneRarefaction γ sR.reflect t).rho *
        (centeredOneRarefaction γ sR.reflect t).u) -
        ((centeredOneRarefaction γ sR.reflect t).rho *
          (centeredOneRarefaction γ sR.reflect t).u ^ 2 +
          (centeredOneRarefaction γ sR.reflect t).p)) ∘ Neg.neg := by
    ext t; simp only [Function.comp_apply, centeredThreeRarefaction_eq_reflect]
    change t * ((centeredOneRarefaction γ sR.reflect (-t)).rho *
        -(centeredOneRarefaction γ sR.reflect (-t)).u) -
      ((centeredOneRarefaction γ sR.reflect (-t)).rho *
        (-(centeredOneRarefaction γ sR.reflect (-t)).u) ^ 2 +
          (centeredOneRarefaction γ sR.reflect (-t)).p) = _; ring
  rw [hfun]; refine h1.congr_deriv ?_; rw [centeredThreeRarefaction_eq_reflect]
  change (centeredOneRarefaction γ sR.reflect (-ξ)).rho *
      (centeredOneRarefaction γ sR.reflect (-ξ)).u * -1 =
    (centeredOneRarefaction γ sR.reflect (-ξ)).rho *
      -(centeredOneRarefaction γ sR.reflect (-ξ)).u; ring

private lemma centeredThreeRarefaction_eq_reflect_comp (γ : ℝ) (sR : PrimState) :
    (fun t ↦ (centeredThreeRarefaction γ sR t).rho) =
      (fun t ↦ (centeredOneRarefaction γ sR.reflect t).rho) ∘ Neg.neg ∧
    (fun t ↦ (centeredThreeRarefaction γ sR t).rho * (centeredThreeRarefaction γ sR t).u) =
      (-(fun t ↦ (centeredOneRarefaction γ sR.reflect t).rho *
        (centeredOneRarefaction γ sR.reflect t).u)) ∘ Neg.neg ∧
    (fun t ↦ (centeredThreeRarefaction γ sR t).rho * (centeredThreeRarefaction γ sR t).u ^ 2 +
      (centeredThreeRarefaction γ sR t).p) =
      (fun t ↦ (centeredOneRarefaction γ sR.reflect t).rho *
        (centeredOneRarefaction γ sR.reflect t).u ^ 2 +
        (centeredOneRarefaction γ sR.reflect t).p) ∘ Neg.neg :=
  ⟨by ext t; simp [centeredThreeRarefaction_eq_reflect, PrimState.reflect],
   by ext t; simp [centeredThreeRarefaction_eq_reflect, PrimState.reflect],
   by ext t; simp [centeredThreeRarefaction_eq_reflect, PrimState.reflect]⟩

/-- Vanishing self-similar mass residual $-\xi \rho_{R_3}'(\xi) + (\rho_{R_3} u_{R_3})'(\xi) = 0$
along a centered 3-rarefaction. -/
theorem centeredThreeRarefaction_mass_residual {γ : ℝ} {sR : PrimState} {ξ : ℝ}
    (hsR : IsPrimAdmissible γ sR)
    (ha : 0 < ((γ - 1) * (ξ - sR.u) + 2 * sR.soundSpeed γ) / (γ + 1)) :
    -ξ * deriv (fun t ↦ (centeredThreeRarefaction γ sR t).rho) ξ +
      deriv (fun t ↦ (centeredThreeRarefaction γ sR t).rho *
        (centeredThreeRarefaction γ sR t).u) ξ = 0 := by
  have hs' := (isPrimAdmissible_reflect_iff γ sR).mpr hsR
  have ha' := ha_reflect_pos ha
  rcases centeredOneRarefaction_hasDerivAt_components hs' ha' with ⟨hρ, hu, _, _⟩
  have hmom : HasDerivAt (fun t ↦ (centeredOneRarefaction γ sR.reflect t).rho *
      (centeredOneRarefaction γ sR.reflect t).u) _ (-ξ) := hρ.mul hu
  have hc := centeredThreeRarefaction_eq_reflect_comp γ sR
  have hρ3 := hρ.comp ξ (hasDerivAt_id ξ).neg
  have hmom3 := hmom.neg.comp ξ (hasDerivAt_id ξ).neg
  rw [← hc.1] at hρ3; rw [← hc.2.1] at hmom3
  have h1 := centeredOneRarefaction_mass_residual hs' ha'
  rw [hρ.deriv, hmom.deriv] at h1; rw [hρ3.deriv, hmom3.deriv]; linarith

/-- Vanishing self-similar momentum residual
$-\xi (\rho_{R_3} u_{R_3})'(\xi) + (\rho_{R_3} u_{R_3}^2 + p_{R_3})'(\xi) = 0$ along a centered
3-rarefaction. -/
theorem centeredThreeRarefaction_mom_residual {γ : ℝ} {sR : PrimState} {ξ : ℝ}
    (hsR : IsPrimAdmissible γ sR)
    (ha : 0 < ((γ - 1) * (ξ - sR.u) + 2 * sR.soundSpeed γ) / (γ + 1)) :
    -ξ * deriv (fun t ↦ (centeredThreeRarefaction γ sR t).rho *
        (centeredThreeRarefaction γ sR t).u) ξ +
      deriv (fun t ↦ (centeredThreeRarefaction γ sR t).rho *
        (centeredThreeRarefaction γ sR t).u ^ 2 + (centeredThreeRarefaction γ sR t).p) ξ = 0 := by
  have hs' := (isPrimAdmissible_reflect_iff γ sR).mpr hsR
  have ha' := ha_reflect_pos ha
  rcases centeredOneRarefaction_hasDerivAt_components hs' ha' with ⟨hρ, hu, hu_sq, hp⟩
  have hmom : HasDerivAt (fun t ↦ (centeredOneRarefaction γ sR.reflect t).rho *
      (centeredOneRarefaction γ sR.reflect t).u) _ (-ξ) := hρ.mul hu
  have hflux : HasDerivAt (fun t ↦ (centeredOneRarefaction γ sR.reflect t).rho *
      (centeredOneRarefaction γ sR.reflect t).u ^ 2 +
      (centeredOneRarefaction γ sR.reflect t).p) _ (-ξ) := (hρ.mul hu_sq).add hp
  have hc := centeredThreeRarefaction_eq_reflect_comp γ sR
  have hmom3 := hmom.neg.comp ξ (hasDerivAt_id ξ).neg
  have hflux3 := hflux.comp ξ (hasDerivAt_id ξ).neg
  rw [← hc.2.1] at hmom3; rw [← hc.2.2] at hflux3
  have h1 := centeredOneRarefaction_mom_residual hs' ha'
  rw [hmom.deriv, hflux.deriv] at h1; rw [hmom3.deriv, hflux3.deriv]; linarith

/-- Velocity along `centeredOneRarefaction` is strictly increasing in $\xi$ for $\gamma > 1$. -/
theorem strictMono_centeredOneRarefaction_u {γ : ℝ} (hγ : 1 < γ) (sL : PrimState) :
    StrictMono (fun ξ ↦ (centeredOneRarefaction γ sL ξ).u) := by
  intro ξ₁ ξ₂ h12; dsimp only; rw [centeredOneRarefaction_u, centeredOneRarefaction_u]
  exact div_lt_div_of_pos_right (by linarith) (by linarith)

/-- Velocity along `centeredThreeRarefaction` is strictly increasing in $\xi$ for $\gamma > 1$. -/
theorem strictMono_centeredThreeRarefaction_u {γ : ℝ} (hγ : 1 < γ) (sR : PrimState) :
    StrictMono (fun ξ ↦ (centeredThreeRarefaction γ sR ξ).u) := by
  intro ξ₁ ξ₂ h12; dsimp only; rw [centeredThreeRarefaction_u, centeredThreeRarefaction_u]
  exact div_lt_div_of_pos_right (by linarith) (by linarith)

/-- Left-endpoint recovery: at $\xi = u_L - a_L$, `centeredOneRarefaction` equals `sL`. -/
theorem centeredOneRarefaction_self {γ : ℝ} {sL : PrimState} (hsL : IsPrimAdmissible γ sL) :
    centeredOneRarefaction γ sL (sL.u - sL.soundSpeed γ) = sL := by
  rcases hsL with ⟨hγ, hρL, hpL⟩
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hγp : 0 < γ + 1 := by linarith
  have haL : 0 < sL.soundSpeed γ := sL.soundSpeed_pos hγ0 hρL hpL
  have ha_eq : ((γ - 1) * (sL.u - (sL.u - sL.soundSpeed γ)) + 2 * sL.soundSpeed γ) / (γ + 1) =
      sL.soundSpeed γ := by field_simp [hγp.ne']; ring
  ext
  · rw [centeredOneRarefaction_rho, ha_eq, div_self haL.ne', Real.one_rpow, mul_one]
  · rw [centeredOneRarefaction_u]; field_simp [hγp.ne']; ring
  · rw [centeredOneRarefaction_p, ha_eq, div_self haL.ne', Real.one_rpow, mul_one,
      sL.soundSpeed_sq hγ0.le hρL hpL.le]
    field_simp [hγ0.ne', hρL.ne']

/-- Right-endpoint recovery: at $\xi = u_R + a_R$, `centeredThreeRarefaction` equals `sR`. -/
theorem centeredThreeRarefaction_self {γ : ℝ} {sR : PrimState} (hsR : IsPrimAdmissible γ sR) :
    centeredThreeRarefaction γ sR (sR.u + sR.soundSpeed γ) = sR := by
  rw [centeredThreeRarefaction_eq_reflect]
  have h := centeredOneRarefaction_self ((isPrimAdmissible_reflect_iff γ sR).mpr hsR)
  have harg : -(sR.u + sR.soundSpeed γ) = sR.reflect.u - sR.reflect.soundSpeed γ := by
    rw [PrimState.reflect_soundSpeed]; change _ = -sR.u - sR.soundSpeed γ; ring
  rw [harg, h]; ext <;> simp [PrimState.reflect]

/-- 1-rarefaction predicate between $\gamma$-admissible states `sL` and `sR`:
$p_R \le p_L$, $p_R \rho_R^{-\gamma} = p_L \rho_L^{-\gamma}$, and
$u_R + \frac{2 a_R}{\gamma - 1} = u_L + \frac{2 a_L}{\gamma - 1}$. -/
def IsOneRarefaction (γ : ℝ) (sL sR : PrimState) : Prop :=
  IsPrimAdmissible γ sL ∧ IsPrimAdmissible γ sR ∧ sR.p ≤ sL.p ∧
    sR.p * sR.rho ^ (-γ) = sL.p * sL.rho ^ (-γ) ∧
    sR.u + 2 * sR.soundSpeed γ / (γ - 1) = sL.u + 2 * sL.soundSpeed γ / (γ - 1)

theorem isOneRarefaction_def (γ : ℝ) (sL sR : PrimState) :
    IsOneRarefaction γ sL sR = (IsPrimAdmissible γ sL ∧ IsPrimAdmissible γ sR ∧ sR.p ≤ sL.p ∧
      sR.p * sR.rho ^ (-γ) = sL.p * sL.rho ^ (-γ) ∧
      sR.u + 2 * sR.soundSpeed γ / (γ - 1) = sL.u + 2 * sL.soundSpeed γ / (γ - 1)) := rfl

@[simp, grind =]
theorem isOneRarefaction_iff (γ : ℝ) (sL sR : PrimState) :
    IsOneRarefaction γ sL sR ↔ IsPrimAdmissible γ sL ∧ IsPrimAdmissible γ sR ∧ sR.p ≤ sL.p ∧
      sR.p * sR.rho ^ (-γ) = sL.p * sL.rho ^ (-γ) ∧
      sR.u + 2 * sR.soundSpeed γ / (γ - 1) = sL.u + 2 * sL.soundSpeed γ / (γ - 1) := Iff.rfl

/-- 3-rarefaction predicate between $\gamma$-admissible states `sL` and `sR`:
$p_L \le p_R$, $p_R \rho_R^{-\gamma} = p_L \rho_L^{-\gamma}$, and
$u_R - \frac{2 a_R}{\gamma - 1} = u_L - \frac{2 a_L}{\gamma - 1}$. -/
def IsThreeRarefaction (γ : ℝ) (sL sR : PrimState) : Prop :=
  IsPrimAdmissible γ sL ∧ IsPrimAdmissible γ sR ∧ sL.p ≤ sR.p ∧
    sR.p * sR.rho ^ (-γ) = sL.p * sL.rho ^ (-γ) ∧
    sR.u - 2 * sR.soundSpeed γ / (γ - 1) = sL.u - 2 * sL.soundSpeed γ / (γ - 1)

theorem isThreeRarefaction_def (γ : ℝ) (sL sR : PrimState) :
    IsThreeRarefaction γ sL sR = (IsPrimAdmissible γ sL ∧ IsPrimAdmissible γ sR ∧ sL.p ≤ sR.p ∧
      sR.p * sR.rho ^ (-γ) = sL.p * sL.rho ^ (-γ) ∧
      sR.u - 2 * sR.soundSpeed γ / (γ - 1) = sL.u - 2 * sL.soundSpeed γ / (γ - 1)) := rfl

@[simp, grind =]
theorem isThreeRarefaction_iff (γ : ℝ) (sL sR : PrimState) :
    IsThreeRarefaction γ sL sR ↔ IsPrimAdmissible γ sL ∧ IsPrimAdmissible γ sR ∧ sL.p ≤ sR.p ∧
      sR.p * sR.rho ^ (-γ) = sL.p * sL.rho ^ (-γ) ∧
      sR.u - 2 * sR.soundSpeed γ / (γ - 1) = sL.u - 2 * sL.soundSpeed γ / (γ - 1) := Iff.rfl

private lemma isThreeRarefaction_iff_isOneRarefaction_reflect (γ : ℝ) (sL sR : PrimState) :
    IsThreeRarefaction γ sL sR ↔ IsOneRarefaction γ sR.reflect sL.reflect := by
  rw [isThreeRarefaction_iff, isOneRarefaction_iff, isPrimAdmissible_reflect_iff,
    isPrimAdmissible_reflect_iff, PrimState.reflect_soundSpeed, PrimState.reflect_soundSpeed]
  dsimp [PrimState.reflect]
  constructor <;> rintro ⟨hL, hR, hp, his, hr⟩ <;> exact ⟨hR, hL, hp, his.symm, by linarith⟩

private lemma isOneRarefaction_ratios {γ : ℝ} {sL sR : PrimState} (h : IsOneRarefaction γ sL sR) :
    sR.rho ≤ sL.rho ∧
      sR.soundSpeed γ / sL.soundSpeed γ = (sR.p / sL.p) ^ ((γ - 1) / (2 * γ)) ∧
      (sR.soundSpeed γ / sL.soundSpeed γ) ^ (2 / (γ - 1)) = sR.rho / sL.rho ∧
      sR.soundSpeed γ ≤ sL.soundSpeed γ := by
  rcases h with ⟨⟨hγ, hρL, hpL⟩, ⟨_, hρR, hpR⟩, hp_le, his, _⟩
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have haL : 0 < sL.soundSpeed γ := sL.soundSpeed_pos hγ0 hρL hpL
  have haR : 0 < sR.soundSpeed γ := sR.soundSpeed_pos hγ0 hρR hpR
  have hp_ratio_eq : sR.p / sL.p = (sR.rho / sL.rho) ^ γ := by
    have hρL_pos : 0 < sL.rho ^ γ := Real.rpow_pos_of_pos hρL γ
    have hρR_pos : 0 < sR.rho ^ γ := Real.rpow_pos_of_pos hρR γ
    rw [Real.rpow_neg hρR.le, Real.rpow_neg hρL.le] at his
    rw [Real.div_rpow hρR.le hρL.le, div_eq_div_iff hpL.ne' hρL_pos.ne']
    have h1 := congrArg (fun t ↦ t * (sR.rho ^ γ * sL.rho ^ γ)) his
    field_simp [hρR_pos.ne', hρL_pos.ne'] at h1; linarith
  have hp_ratio_le : sR.p / sL.p ≤ 1 := (div_le_one hpL).mpr hp_le
  have hρ_ratio_le : sR.rho / sL.rho ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hpow : 1 < (sR.rho / sL.rho) ^ γ := by simpa using Real.rpow_lt_rpow zero_le_one hgt hγ0
    linarith [hp_ratio_eq]
  have hρ_le : sR.rho ≤ sL.rho := (div_le_one hρL).mp hρ_ratio_le
  have hρ_from_p : sR.rho / sL.rho = (sR.p / sL.p) ^ (1 / γ) := by
    rw [hp_ratio_eq, ← Real.rpow_mul (div_pos hρR hρL).le, mul_one_div_cancel hγ0.ne',
      Real.rpow_one]
  have ha_sq_eq : (sR.soundSpeed γ / sL.soundSpeed γ) ^ 2 =
      ((sR.p / sL.p) ^ ((γ - 1) / (2 * γ))) ^ 2 := by
    rw [div_pow, sR.soundSpeed_sq hγ0.le hρR hpR.le, sL.soundSpeed_sq hγ0.le hρL hpL.le,
      ← Real.rpow_natCast ((sR.p / sL.p) ^ ((γ - 1) / (2 * γ))) 2,
      ← Real.rpow_mul (div_pos hpR hpL).le]
    have hexp : (γ - 1) / (2 * γ) * ((2 : ℕ) : ℝ) = 1 - 1 / γ := by
      rw [Nat.cast_ofNat]; field_simp [hγ0.ne']
    rw [hexp, Real.rpow_sub (div_pos hpR hpL), Real.rpow_one, ← hρ_from_p]
    field_simp [hγ0.ne', hρL.ne', hρR.ne', hpL.ne']
  have ha_ratio_eq : sR.soundSpeed γ / sL.soundSpeed γ = (sR.p / sL.p) ^ ((γ - 1) / (2 * γ)) := by
    have h1 : 0 ≤ sR.soundSpeed γ / sL.soundSpeed γ := (div_pos haR haL).le
    have h2 : 0 ≤ (sR.p / sL.p) ^ ((γ - 1) / (2 * γ)) :=
      Real.rpow_nonneg (div_pos hpR hpL).le _
    nlinarith [ha_sq_eq]
  have ha_pow_eq : (sR.soundSpeed γ / sL.soundSpeed γ) ^ (2 / (γ - 1)) = sR.rho / sL.rho := by
    rw [ha_ratio_eq, ← Real.rpow_mul (div_pos hpR hpL).le, hρ_from_p]
    have hexp : (γ - 1) / (2 * γ) * (2 / (γ - 1)) = 1 / γ := by field_simp [hγ0.ne', hγ1.ne']
    rw [hexp]
  have ha_le : sR.soundSpeed γ ≤ sL.soundSpeed γ := by
    refine (div_le_one haL).mp ?_; rw [ha_ratio_eq]
    exact Real.rpow_le_one (div_pos hpR hpL).le hp_ratio_le (by positivity)
  exact ⟨hρ_le, ha_ratio_eq, ha_pow_eq, ha_le⟩

/-- Reflexivity of `IsOneRarefaction` on any $\gamma$-admissible state. -/
theorem isOneRarefaction_refl {γ : ℝ} {sL : PrimState} (hsL : IsPrimAdmissible γ sL) :
    IsOneRarefaction γ sL sL := ⟨hsL, hsL, le_rfl, rfl, rfl⟩

/-- Reflexivity of `IsThreeRarefaction` on any $\gamma$-admissible state. -/
theorem isThreeRarefaction_refl {γ : ℝ} {sR : PrimState} (hsR : IsPrimAdmissible γ sR) :
    IsThreeRarefaction γ sR sR := ⟨hsR, hsR, le_rfl, rfl, rfl⟩

/-- Density decreases across a 1-rarefaction ($\rho_R \le \rho_L$). -/
theorem isOneRarefaction_rho_le {γ : ℝ} {sL sR : PrimState} (h : IsOneRarefaction γ sL sR) :
    sR.rho ≤ sL.rho := (isOneRarefaction_ratios h).1

/-- Velocity increases across a 1-rarefaction ($u_L \le u_R$). -/
theorem isOneRarefaction_u_le {γ : ℝ} {sL sR : PrimState} (h : IsOneRarefaction γ sL sR) :
    sL.u ≤ sR.u := by
  have ha_le := (isOneRarefaction_ratios h).2.2.2
  have hγ1 : 0 < γ - 1 := sub_pos.mpr h.1.1
  have hriem := h.2.2.2.2
  have hdiv : 2 * sR.soundSpeed γ / (γ - 1) ≤ 2 * sL.soundSpeed γ / (γ - 1) :=
    div_le_div_of_nonneg_right (by linarith) hγ1.le
  linarith

/-- Characteristic speed ordering $u_L - a_L \le u_R - a_R$ across a 1-rarefaction. -/
theorem isOneRarefaction_charSpeed_le {γ : ℝ} {sL sR : PrimState} (h : IsOneRarefaction γ sL sR) :
    sL.u - sL.soundSpeed γ ≤ sR.u - sR.soundSpeed γ := by
  linarith [isOneRarefaction_u_le h, (isOneRarefaction_ratios h).2.2.2]

/-- Right-endpoint recovery for `IsOneRarefaction`:
`centeredOneRarefaction γ sL (sR.u - sR.soundSpeed γ) = sR`. -/
theorem isOneRarefaction_centeredOneRarefaction_right {γ : ℝ} {sL sR : PrimState}
    (h : IsOneRarefaction γ sL sR) :
    centeredOneRarefaction γ sL (sR.u - sR.soundSpeed γ) = sR := by
  have hrat := isOneRarefaction_ratios h
  rcases h with ⟨⟨hγ, hρL, hpL⟩, ⟨_, hρR, hpR⟩, _, _, hriem⟩
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hγp : 0 < γ + 1 := by linarith
  have hdiff : sL.u - sR.u = 2 * (sR.soundSpeed γ - sL.soundSpeed γ) / (γ - 1) := by
    field_simp [hγ1.ne'] at hriem ⊢; linarith
  have ha_eq : ((γ - 1) * (sL.u - (sR.u - sR.soundSpeed γ)) + 2 * sL.soundSpeed γ) / (γ + 1) =
      sR.soundSpeed γ := by
    rw [show sL.u - (sR.u - sR.soundSpeed γ) = (sL.u - sR.u) + sR.soundSpeed γ by ring, hdiff]
    field_simp [hγ1.ne', hγp.ne']; ring
  have hu_eq : ((γ - 1) * sL.u + 2 * sL.soundSpeed γ + 2 * (sR.u - sR.soundSpeed γ)) / (γ + 1) =
      sR.u := by
    have hsL_u : sL.u = sR.u + 2 * (sR.soundSpeed γ - sL.soundSpeed γ) / (γ - 1) := by linarith
    rw [hsL_u]; field_simp [hγ1.ne', hγp.ne']; ring
  have hρ_eq : sL.rho * (sR.soundSpeed γ / sL.soundSpeed γ) ^ (2 / (γ - 1)) = sR.rho := by
    rw [hrat.2.2.1]; field_simp [hρL.ne']
  ext
  · rw [centeredOneRarefaction_rho, ha_eq, hρ_eq]
  · rw [centeredOneRarefaction_u, hu_eq]
  · rw [centeredOneRarefaction_p, ha_eq, hρ_eq, sR.soundSpeed_sq hγ0.le hρR hpR.le]
    field_simp [hγ0.ne', hρR.ne']

/-- Exact Toro wave-curve relation across a 1-rarefaction:
$u_R = u_L - f_\gamma^{\mathrm{wave}}(W_L, p_R)$. -/
theorem isOneRarefaction_toro_eq {γ : ℝ} {sL sR : PrimState} (h : IsOneRarefaction γ sL sR) :
    sR.u = sL.u - toroWaveCurve γ sL sR.p := by
  have ha_ratio := (isOneRarefaction_ratios h).2.1
  rcases h with ⟨⟨hγ, hρL, hpL⟩, _, hp_le, _, hriem⟩
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have haL : 0 < sL.soundSpeed γ := sL.soundSpeed_pos hγ0 hρL hpL
  have hn : ¬ sL.p < sR.p := not_lt.mpr hp_le
  simp only [toroWaveCurve_def, hn, ↓reduceIte, ← ha_ratio]
  have hval : (2 * sL.soundSpeed γ / (γ - 1)) * (sR.soundSpeed γ / sL.soundSpeed γ - 1) =
      2 * (sR.soundSpeed γ - sL.soundSpeed γ) / (γ - 1) := by field_simp [haL.ne', hγ1.ne']
  rw [hval]; field_simp [hγ1.ne'] at hriem ⊢; linarith

/-- Density increases across a 3-rarefaction ($\rho_L \le \rho_R$). -/
theorem isThreeRarefaction_rho_le {γ : ℝ} {sL sR : PrimState} (h : IsThreeRarefaction γ sL sR) :
    sL.rho ≤ sR.rho := by
  simpa [PrimState.reflect] using
    isOneRarefaction_rho_le ((isThreeRarefaction_iff_isOneRarefaction_reflect γ sL sR).mp h)

/-- Velocity increases across a 3-rarefaction ($u_L \le u_R$). -/
theorem isThreeRarefaction_u_le {γ : ℝ} {sL sR : PrimState} (h : IsThreeRarefaction γ sL sR) :
    sL.u ≤ sR.u := by
  have hu := isOneRarefaction_u_le ((isThreeRarefaction_iff_isOneRarefaction_reflect γ sL sR).mp h)
  change -sR.u ≤ -sL.u at hu; linarith

/-- Characteristic speed ordering $u_L + a_L \le u_R + a_R$ across a 3-rarefaction. -/
theorem isThreeRarefaction_charSpeed_le {γ : ℝ} {sL sR : PrimState}
    (h : IsThreeRarefaction γ sL sR) :
    sL.u + sL.soundSpeed γ ≤ sR.u + sR.soundSpeed γ := by
  have hc := isOneRarefaction_charSpeed_le
    ((isThreeRarefaction_iff_isOneRarefaction_reflect γ sL sR).mp h)
  rw [PrimState.reflect_soundSpeed, PrimState.reflect_soundSpeed] at hc
  change -sR.u - sR.soundSpeed γ ≤ -sL.u - sL.soundSpeed γ at hc; linarith

/-- Left-endpoint recovery for `IsThreeRarefaction`:
`centeredThreeRarefaction γ sR (sL.u + sL.soundSpeed γ) = sL`. -/
theorem isThreeRarefaction_centeredThreeRarefaction_left {γ : ℝ} {sL sR : PrimState}
    (h : IsThreeRarefaction γ sL sR) :
    centeredThreeRarefaction γ sR (sL.u + sL.soundSpeed γ) = sL := by
  rw [centeredThreeRarefaction_eq_reflect]
  have h1 := isOneRarefaction_centeredOneRarefaction_right
    ((isThreeRarefaction_iff_isOneRarefaction_reflect γ sL sR).mp h)
  have harg : -(sL.u + sL.soundSpeed γ) = sL.reflect.u - sL.reflect.soundSpeed γ := by
    rw [PrimState.reflect_soundSpeed]; change _ = -sL.u - sL.soundSpeed γ; ring
  rw [harg, h1]; ext <;> simp [PrimState.reflect]

/-- Exact Toro wave-curve relation across a 3-rarefaction:
$u_L = u_R + f_\gamma^{\mathrm{wave}}(W_R, p_L)$. -/
theorem isThreeRarefaction_toro_eq {γ : ℝ} {sL sR : PrimState} (h : IsThreeRarefaction γ sL sR) :
    sL.u = sR.u + toroWaveCurve γ sR sL.p := by
  have h1 := isOneRarefaction_toro_eq
    ((isThreeRarefaction_iff_isOneRarefaction_reflect γ sL sR).mp h)
  have hrefl : toroWaveCurve γ sR.reflect sL.p = toroWaveCurve γ sR sL.p := by
    simp only [toroWaveCurve_def, PrimState.reflect_soundSpeed]; rfl
  change -sL.u = -sR.u - toroWaveCurve γ sR.reflect sL.p at h1
  rw [hrefl] at h1; linarith

/-- Elementary 1-wave predicate: either a Lax 1-shock or a 1-rarefaction. -/
def IsOneWave (γ : ℝ) (sL sR : PrimState) : Prop :=
  (∃ s, IsOneShock γ s sL sR) ∨ IsOneRarefaction γ sL sR

theorem isOneWave_def (γ : ℝ) (sL sR : PrimState) :
    IsOneWave γ sL sR = ((∃ s, IsOneShock γ s sL sR) ∨ IsOneRarefaction γ sL sR) := rfl

@[simp, grind =]
theorem isOneWave_iff (γ : ℝ) (sL sR : PrimState) :
    IsOneWave γ sL sR ↔ (∃ s, IsOneShock γ s sL sR) ∨ IsOneRarefaction γ sL sR := Iff.rfl

/-- Elementary 3-wave predicate: either a Lax 3-shock or a 3-rarefaction. -/
def IsThreeWave (γ : ℝ) (sL sR : PrimState) : Prop :=
  (∃ s, IsThreeShock γ s sL sR) ∨ IsThreeRarefaction γ sL sR

theorem isThreeWave_def (γ : ℝ) (sL sR : PrimState) :
    IsThreeWave γ sL sR = ((∃ s, IsThreeShock γ s sL sR) ∨ IsThreeRarefaction γ sL sR) := rfl

@[simp, grind =]
theorem isThreeWave_iff (γ : ℝ) (sL sR : PrimState) :
    IsThreeWave γ sL sR ↔ (∃ s, IsThreeShock γ s sL sR) ∨ IsThreeRarefaction γ sL sR := Iff.rfl

/-- Toro pressure–velocity identity for any 1-wave:
$u_R = u_L - f_\gamma^{\mathrm{wave}}(W_L, p_R)$. -/
theorem isOneWave_toro_eq {γ : ℝ} {sL sR : PrimState} (h : IsOneWave γ sL sR) :
    sR.u = sL.u - toroWaveCurve γ sL sR.p :=
  h.elim (fun ⟨_, hs⟩ ↦ isOneShock_toro_eq hs) isOneRarefaction_toro_eq

/-- Toro pressure–velocity identity for any 3-wave:
$u_L = u_R + f_\gamma^{\mathrm{wave}}(W_R, p_L)$. -/
theorem isThreeWave_toro_eq {γ : ℝ} {sL sR : PrimState} (h : IsThreeWave γ sL sR) :
    sL.u = sR.u + toroWaveCurve γ sR sL.p :=
  h.elim (fun ⟨_, hs⟩ ↦ isThreeShock_toro_eq hs) isThreeRarefaction_toro_eq

/-- Along any 1-wave, $(u_R - u_L)(p_R - p_L) \le 0$. -/
theorem isOneWave_u_sub_mul_p_sub_nonpos {γ : ℝ} {sL sR : PrimState} (h : IsOneWave γ sL sR) :
    (sR.u - sL.u) * (sR.p - sL.p) ≤ 0 := by
  rcases h with ⟨_, hs⟩ | hr
  · have hu : sR.u - sL.u < 0 := sub_neg.mpr (isOneShock_u_lt hs)
    have hp : 0 < sR.p - sL.p := sub_pos.mpr (isOneShock_p_lt hs); nlinarith
  · have hu : 0 ≤ sR.u - sL.u := sub_nonneg.mpr (isOneRarefaction_u_le hr)
    have hp : sR.p - sL.p ≤ 0 := sub_nonpos.mpr hr.2.2.1; nlinarith

/-- Along any 3-wave, $(u_L - u_R)(p_L - p_R) \ge 0$. -/
theorem isThreeWave_u_sub_mul_p_sub_nonneg {γ : ℝ} {sL sR : PrimState} (h : IsThreeWave γ sL sR) :
    0 ≤ (sL.u - sR.u) * (sL.p - sR.p) := by
  rcases h with ⟨_, hs⟩ | hr
  · have hu : 0 < sL.u - sR.u := sub_pos.mpr (isThreeShock_u_lt hs)
    have hp : 0 < sL.p - sR.p := sub_pos.mpr (isThreeShock_p_gt hs); nlinarith
  · have hu : sL.u - sR.u ≤ 0 := sub_nonpos.mpr (isThreeRarefaction_u_le hr)
    have hp : sL.p - sR.p ≤ 0 := sub_nonpos.mpr hr.2.2.1; nlinarith

/-- Within a 1-wave, the shock branch occurs iff $p_L < p_R$. -/
theorem isOneWave_shock_iff_p_lt {γ : ℝ} {sL sR : PrimState} (h : IsOneWave γ sL sR) :
    (∃ s, IsOneShock γ s sL sR) ↔ sL.p < sR.p :=
  ⟨fun ⟨_, hs⟩ ↦ isOneShock_p_lt hs,
    fun hp ↦ h.elim id (fun hr ↦ absurd hp (not_lt.mpr hr.2.2.1))⟩

/-- Within a 3-wave, the shock branch occurs iff $p_R < p_L$. -/
theorem isThreeWave_shock_iff_p_gt {γ : ℝ} {sL sR : PrimState} (h : IsThreeWave γ sL sR) :
    (∃ s, IsThreeShock γ s sL sR) ↔ sR.p < sL.p :=
  ⟨fun ⟨_, hs⟩ ↦ isThreeShock_p_gt hs,
    fun hp ↦ h.elim id (fun hr ↦ absurd hp (not_lt.mpr hr.2.2.1))⟩

end RarefactionsAndWaveCurves

/-! ### 4. Diatomic Gas Witnesses ($\gamma = 7 / 5$) -/

section Witnesses

/-- Concrete stationary Lax 1-shock witness for diatomic air ($\gamma = 7 / 5$):
pre-shock $(1, 2, 5/7)$ (Mach 2) to post-shock $(8/3, 3/4, 45/14)$ at speed $s = 0$. -/
theorem exists_isOneShock_witness :
    IsOneShock (7 / 5) 0 ⟨1, 2, 5 / 7⟩ ⟨8 / 3, 3 / 4, 45 / 14⟩ := by
  rw [isOneShock_iff, isPrimAdmissible_iff, isPrimAdmissible_iff, isJumpRH_iff_components]
  refine ⟨by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [PrimState.soundSpeed_def]
    have hlt : (3 / 4 : ℝ) < Real.sqrt ((7 / 5) * (45 / 14) / (8 / 3)) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    simpa using sub_neg.mpr hlt
  · rw [PrimState.soundSpeed_def]
    simp

/-- Negative witness on $\gamma = 7 / 5$: reversing `exists_isOneShock_witness` violates Lax
1-shock entropy admissibility. -/
theorem not_isOneShock_witness :
    ¬ IsOneShock (7 / 5) 0 ⟨8 / 3, 3 / 4, 45 / 14⟩ ⟨1, 2, 5 / 7⟩ := by
  intro h; have hp := isOneShock_p_lt h; norm_num at hp

/-- Concrete stationary Lax 3-shock witness for diatomic air ($\gamma = 7 / 5$) obtained by
spatial reversal of `exists_isOneShock_witness`. -/
theorem exists_isThreeShock_witness :
    IsThreeShock (7 / 5) 0 ⟨8 / 3, -3 / 4, 45 / 14⟩ ⟨1, -2, 5 / 7⟩ := by
  have h := exists_isOneShock_witness
  have hsL : ({ rho := 1, u := -2, p := 5 / 7 } : PrimState).reflect = ⟨1, 2, 5 / 7⟩ := by
    ext <;> norm_num [PrimState.reflect]
  have hsR : ({ rho := 8 / 3, u := -3 / 4, p := 45 / 14 } : PrimState).reflect =
      ⟨8 / 3, 3 / 4, 45 / 14⟩ := by
    ext <;> norm_num [PrimState.reflect]
  rw [isThreeShock_iff_isOneShock_reflect, neg_zero, hsL, hsR]
  exact h

/-- Negative witness on $\gamma = 7 / 5$: reversing `exists_isThreeShock_witness` violates Lax
3-shock entropy admissibility. -/
theorem not_isThreeShock_witness :
    ¬ IsThreeShock (7 / 5) 0 ⟨1, -2, 5 / 7⟩ ⟨8 / 3, -3 / 4, 45 / 14⟩ := by
  intro h; have hp := isThreeShock_p_gt h; norm_num at hp

/-- Nontrivial rational 1-rarefaction witness for diatomic air ($\gamma = 7 / 5$):
$(1, 2, 5/7)$ to $(1/32, 9/2, 5/896)$. -/
theorem exists_isOneRarefaction_witness :
    IsOneRarefaction (7 / 5) ⟨1, 2, 5 / 7⟩ ⟨1 / 32, 9 / 2, 5 / 896⟩ := by
  rw [isOneRarefaction_iff, isPrimAdmissible_iff, isPrimAdmissible_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · have heq1 : ((1 / 32 : ℝ)) ^ (-(7 / 5 : ℝ)) = 2 ^ (7 : ℝ) := by
      rw [show (1 / 32 : ℝ) = 2 ^ (-5 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    dsimp; rw [heq1]; norm_num
  · rw [PrimState.soundSpeed_def, PrimState.soundSpeed_def]
    have h1 : (7 / 5 : ℝ) * (5 / 896) / (1 / 32) = (1 / 2) ^ 2 := by norm_num
    have h2 : (7 / 5 : ℝ) * (5 / 7) / 1 = 1 := by norm_num
    dsimp; rw [h1, h2, Real.sqrt_sq (by norm_num), Real.sqrt_one]; norm_num

end Witnesses
end CompressibleEuler
end
end
