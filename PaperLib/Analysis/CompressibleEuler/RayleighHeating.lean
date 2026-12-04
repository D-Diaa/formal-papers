module

public import PaperLib.Analysis.CompressibleEuler.RiemannWaves

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Steady One-Dimensional Rayleigh Heating Equations and Monotonicity

Theory of steady one-dimensional compressible Euler heat addition (Rayleigh heating jump), choking
Mach numbers, upwind heating domain, physical branch selection, thermodynamic trends, continuity,
derivatives, and strict monotonicity of the weak subsonic heating velocity and pressure ratios.

## Main declarations

- `CompressibleEuler.IsHeatingBalance`, `CompressibleEuler.IsPhysicalHeating`,
  `CompressibleEuler.heatingDiscriminant`, `CompressibleEuler.maxHeatingParam`,
  `CompressibleEuler.subsonicChokingMach`, `CompressibleEuler.subsonicChokingMach_eq_piecewise`,
  `CompressibleEuler.supersonicChokingMach`, `CompressibleEuler.subsonicHeatVelRatio`,
  `CompressibleEuler.subsonicHeatPressRatio`, `CompressibleEuler.supersonicHeatVelRatio`,
  `CompressibleEuler.supersonicHeatPressRatio`
- `CompressibleEuler.subsonicChokingMach_pos`, `CompressibleEuler.subsonicChokingMach_lt_one`,
  `CompressibleEuler.one_lt_supersonicChokingMach`,
  `CompressibleEuler.subsonicChokingMach_lt_supersonicChokingMach`,
  `CompressibleEuler.two_mul_gamma_subsonicChokingMach_sq_sub_gamma_add_one_pos_iff`,
  `CompressibleEuler.subsonicChokingMach_sq_eq_prandtl`,
  `CompressibleEuler.supersonicChokingMach_sq_eq_prandtl`
- `CompressibleEuler.le_maxHeatingParam_iff_ge`, `CompressibleEuler.le_maxHeatingParam_iff_lt`,
  `CompressibleEuler.heatingDiscriminant_sq_mul_mach_sq`,
  `CompressibleEuler.heatingDiscriminant_eq_zero_of_eq_subsonicChokingMach`,
  `CompressibleEuler.heatingDiscriminant_eq_zero_of_eq_supersonicChokingMach`,
  `CompressibleEuler.heatingDiscriminant_pos_of_lt_subsonicChokingMach`,
  `CompressibleEuler.heatingDiscriminant_pos_of_supersonicChokingMach_lt`
- `CompressibleEuler.isHeatingBalance_iff_branches`,
  `CompressibleEuler.isPhysicalHeating_subsonic_eq`,
  `CompressibleEuler.isPhysicalHeating_supersonic_eq`, `CompressibleEuler.isPhysicalHeating_unique`,
  `CompressibleEuler.isPhysicalHeating_subsonic_trends`,
  `CompressibleEuler.isPhysicalHeating_supersonic_trends`,
  `CompressibleEuler.one_lt_subsonicHeatVelRatio`,
  `CompressibleEuler.subsonicHeatPressRatio_lt_one`,
  `CompressibleEuler.subsonicHeatVelRatio_pos`, `CompressibleEuler.subsonicHeatPressRatio_pos`,
  `CompressibleEuler.continuousOn_subsonicHeatVelRatio`,
  `CompressibleEuler.continuousOn_subsonicHeatPressRatio`
- `CompressibleEuler.hasDerivAt_subsonicHeatVelRatio`,
  `CompressibleEuler.deriv_subsonicHeatVelRatio_pos`,
  `CompressibleEuler.strictMonoOn_subsonicHeatVelRatio`,
  `CompressibleEuler.hasDerivAt_subsonicHeatPressRatio`,
  `CompressibleEuler.deriv_subsonicHeatPressRatio_neg`,
  `CompressibleEuler.strictAntiOn_subsonicHeatPressRatio`
- `CompressibleEuler.exists_isPhysicalHeating_subsonic_witness`,
  `CompressibleEuler.exists_isPhysicalHeating_large_k_witness`,
  `CompressibleEuler.not_isPhysicalHeating_sonic_witness`
-/

@[expose] public section

noncomputable section

namespace CompressibleEuler

/-! ### 1. Steady Heating Jump, Choking Mach Numbers, and Ratio Functions -/

section Definitions

/-- Steady single-point heating balance equations between upstream state `sM` and downstream state
`sP` with heating parameter `k`: mass flux, momentum flux, and stagnation-enthalpy scaling. -/
def IsHeatingBalance (γ k : ℝ) (sM sP : PrimState) : Prop :=
  sM.u ≠ 0 ∧ sP.u ≠ 0 ∧ sM.rho * sM.u = sP.rho * sP.u ∧
    sM.rho * sM.u ^ 2 + sM.p = sP.rho * sP.u ^ 2 + sP.p ∧
    (sM.u ^ 2 / 2 + sM.enthalpy γ) * (1 + k) = sP.u ^ 2 / 2 + sP.enthalpy γ

theorem isHeatingBalance_def (γ k : ℝ) (sM sP : PrimState) :
    IsHeatingBalance γ k sM sP =
      (sM.u ≠ 0 ∧ sP.u ≠ 0 ∧ sM.rho * sM.u = sP.rho * sP.u ∧
        sM.rho * sM.u ^ 2 + sM.p = sP.rho * sP.u ^ 2 + sP.p ∧
        (sM.u ^ 2 / 2 + sM.enthalpy γ) * (1 + k) = sP.u ^ 2 / 2 + sP.enthalpy γ) := rfl

@[simp, grind =] theorem isHeatingBalance_iff (γ k : ℝ) (sM sP : PrimState) :
    IsHeatingBalance γ k sM sP ↔
      sM.u ≠ 0 ∧ sP.u ≠ 0 ∧ sM.rho * sM.u = sP.rho * sP.u ∧
        sM.rho * sM.u ^ 2 + sM.p = sP.rho * sP.u ^ 2 + sP.p ∧
        (sM.u ^ 2 / 2 + sM.enthalpy γ) * (1 + k) = sP.u ^ 2 / 2 + sP.enthalpy γ := Iff.rfl

/-- Physical steady heating jump: both states are $\gamma$-admissible, satisfy steady heating
balance with parameter `k`, preserve velocity sign ($u_- u_+ > 0$), and obey the physical branch
selection rule ($M_- < 1 \implies M_+ \le 1$ and $M_- > 1 \implies M_+ \ge 1$). -/
def IsPhysicalHeating (γ k : ℝ) (sM sP : PrimState) : Prop :=
  IsPrimAdmissible γ sM ∧ IsPrimAdmissible γ sP ∧ IsHeatingBalance γ k sM sP ∧
    0 < sM.u * sP.u ∧ (sM.mach γ < 1 → sP.mach γ ≤ 1) ∧ (1 < sM.mach γ → 1 ≤ sP.mach γ)

theorem isPhysicalHeating_def (γ k : ℝ) (sM sP : PrimState) :
    IsPhysicalHeating γ k sM sP =
      (IsPrimAdmissible γ sM ∧ IsPrimAdmissible γ sP ∧ IsHeatingBalance γ k sM sP ∧
        0 < sM.u * sP.u ∧ (sM.mach γ < 1 → sP.mach γ ≤ 1) ∧
        (1 < sM.mach γ → 1 ≤ sP.mach γ)) := rfl

@[simp, grind =] theorem isPhysicalHeating_iff (γ k : ℝ) (sM sP : PrimState) :
    IsPhysicalHeating γ k sM sP ↔
      IsPrimAdmissible γ sM ∧ IsPrimAdmissible γ sP ∧ IsHeatingBalance γ k sM sP ∧
        0 < sM.u * sP.u ∧ (sM.mach γ < 1 → sP.mach γ ≤ 1) ∧
        (1 < sM.mach γ → 1 ≤ sP.mach γ) := Iff.rfl

/-- Heating discriminant
$I(\gamma, k, M) = \sqrt{(\gamma + M^{-2})^2 - 2(\gamma + 1)(M^{-2} + (\gamma - 1)/2)(1 + k)}$. -/
def heatingDiscriminant (γ k M : ℝ) : ℝ :=
  Real.sqrt ((γ + 1 / M ^ 2) ^ 2 - 2 * (γ + 1) * (1 / M ^ 2 + (γ - 1) / 2) * (1 + k))

theorem heatingDiscriminant_def (γ k M : ℝ) :
    heatingDiscriminant γ k M = Real.sqrt
      ((γ + 1 / M ^ 2) ^ 2 - 2 * (γ + 1) * (1 / M ^ 2 + (γ - 1) / 2) * (1 + k)) := rfl

@[simp, grind =] theorem heatingDiscriminant_neg (γ k M : ℝ) :
    heatingDiscriminant γ k (-M) = heatingDiscriminant γ k M := by
  rw [heatingDiscriminant_def, heatingDiscriminant_def, neg_sq]

@[simp, grind =] theorem heatingDiscriminant_zero_heating (γ M : ℝ) :
    heatingDiscriminant γ 0 M = |1 / M ^ 2 - 1| := by
  rw [heatingDiscriminant_def, show (γ + 1 / M ^ 2) ^ 2 -
    2 * (γ + 1) * (1 / M ^ 2 + (γ - 1) / 2) * (1 + 0) = (1 / M ^ 2 - 1) ^ 2 by ring,
    Real.sqrt_sq_eq_abs]

/-- Maximum heating parameter
$k_{\max}(\gamma, M) = \frac{(1 - M^2)^2}{2(\gamma + 1) M^2 (1 + \frac{\gamma - 1}{2} M^2)}$. -/
def maxHeatingParam (γ M : ℝ) : ℝ :=
  (1 - M ^ 2) ^ 2 / (2 * (γ + 1) * M ^ 2 * (1 + (γ - 1) / 2 * M ^ 2))

theorem maxHeatingParam_def (γ M : ℝ) :
    maxHeatingParam γ M =
      (1 - M ^ 2) ^ 2 / (2 * (γ + 1) * M ^ 2 * (1 + (γ - 1) / 2 * M ^ 2)) := rfl

@[simp, grind =] theorem maxHeatingParam_one (γ : ℝ) : maxHeatingParam γ 1 = 0 := by
  rw [maxHeatingParam_def]; simp

@[simp, grind =] theorem maxHeatingParam_neg (γ M : ℝ) :
    maxHeatingParam γ (-M) = maxHeatingParam γ M := by
  rw [maxHeatingParam_def, maxHeatingParam_def, neg_sq]

/-- Subsonic thermal choking Mach number
$M_*(\gamma, k) = \bigl(1 + k(\gamma + 1) + (\gamma + 1)\sqrt{k(k + 1)}\bigr)^{-1/2}$. -/
def subsonicChokingMach (γ k : ℝ) : ℝ :=
  1 / Real.sqrt (1 + k * (γ + 1) + (γ + 1) * Real.sqrt (k * (k + 1)))

theorem subsonicChokingMach_def (γ k : ℝ) :
    subsonicChokingMach γ k =
      1 / Real.sqrt (1 + k * (γ + 1) + (γ + 1) * Real.sqrt (k * (k + 1))) := rfl

@[simp, grind =] theorem subsonicChokingMach_zero (γ : ℝ) : subsonicChokingMach γ 0 = 1 := by
  rw [subsonicChokingMach_def]; simp

/-- Supersonic thermal choking Mach number
$M_{**}(\gamma, k) =
\sqrt{(k(\gamma + 1) + 1 + (\gamma + 1)\sqrt{k(k + 1)})/(1 - k(\gamma^2 - 1))}$. -/
def supersonicChokingMach (γ k : ℝ) : ℝ :=
  Real.sqrt ((k * (γ + 1) + 1 + (γ + 1) * Real.sqrt (k * (k + 1))) / (1 - k * (γ ^ 2 - 1)))

theorem supersonicChokingMach_def (γ k : ℝ) :
    supersonicChokingMach γ k = Real.sqrt
      ((k * (γ + 1) + 1 + (γ + 1) * Real.sqrt (k * (k + 1))) / (1 - k * (γ ^ 2 - 1))) := rfl

@[simp, grind =] theorem supersonicChokingMach_zero (γ : ℝ) :
    supersonicChokingMach γ 0 = 1 := by rw [supersonicChokingMach_def]; simp

/-- Weak subsonic heating velocity ratio
$\phi_{\gamma, k}(M) = \frac{1}{\gamma + 1}(\gamma + M^{-2} - I(\gamma, k, M))$. -/
def subsonicHeatVelRatio (γ k M : ℝ) : ℝ :=
  (γ + 1 / M ^ 2 - heatingDiscriminant γ k M) / (γ + 1)

theorem subsonicHeatVelRatio_def (γ k M : ℝ) :
    subsonicHeatVelRatio γ k M = (γ + 1 / M ^ 2 - heatingDiscriminant γ k M) / (γ + 1) := rfl

@[simp, grind =] theorem subsonicHeatVelRatio_neg (γ k M : ℝ) :
    subsonicHeatVelRatio γ k (-M) = subsonicHeatVelRatio γ k M := by
  rw [subsonicHeatVelRatio_def, subsonicHeatVelRatio_def, neg_sq, heatingDiscriminant_neg]

/-- Weak subsonic heating pressure ratio
$\psi_{\gamma, k}(M) = \frac{M^2}{\gamma + 1}(\gamma + M^{-2} + \gamma I(\gamma, k, M))$. -/
def subsonicHeatPressRatio (γ k M : ℝ) : ℝ :=
  M ^ 2 / (γ + 1) * (γ + 1 / M ^ 2 + γ * heatingDiscriminant γ k M)

theorem subsonicHeatPressRatio_def (γ k M : ℝ) :
    subsonicHeatPressRatio γ k M =
      M ^ 2 / (γ + 1) * (γ + 1 / M ^ 2 + γ * heatingDiscriminant γ k M) := rfl

@[simp, grind =] theorem subsonicHeatPressRatio_neg (γ k M : ℝ) :
    subsonicHeatPressRatio γ k (-M) = subsonicHeatPressRatio γ k M := by
  rw [subsonicHeatPressRatio_def, subsonicHeatPressRatio_def, neg_sq, heatingDiscriminant_neg]

/-- Weak supersonic heating velocity ratio
$\phi_{\gamma, k}^{\mathrm{sup}}(M) = \frac{1}{\gamma + 1}(\gamma + M^{-2} + I(\gamma, k, M))$. -/
def supersonicHeatVelRatio (γ k M : ℝ) : ℝ :=
  (γ + 1 / M ^ 2 + heatingDiscriminant γ k M) / (γ + 1)

theorem supersonicHeatVelRatio_def (γ k M : ℝ) :
    supersonicHeatVelRatio γ k M = (γ + 1 / M ^ 2 + heatingDiscriminant γ k M) / (γ + 1) := rfl

@[simp, grind =] theorem supersonicHeatVelRatio_neg (γ k M : ℝ) :
    supersonicHeatVelRatio γ k (-M) = supersonicHeatVelRatio γ k M := by
  rw [supersonicHeatVelRatio_def, supersonicHeatVelRatio_def, neg_sq, heatingDiscriminant_neg]

/-- Weak supersonic heating pressure ratio
$\psi_{\gamma, k}^{\mathrm{sup}}(M) =
\frac{M^2}{\gamma + 1}(\gamma + M^{-2} - \gamma I(\gamma, k, M))$. -/
def supersonicHeatPressRatio (γ k M : ℝ) : ℝ :=
  M ^ 2 / (γ + 1) * (γ + 1 / M ^ 2 - γ * heatingDiscriminant γ k M)

theorem supersonicHeatPressRatio_def (γ k M : ℝ) :
    supersonicHeatPressRatio γ k M =
      M ^ 2 / (γ + 1) * (γ + 1 / M ^ 2 - γ * heatingDiscriminant γ k M) := rfl

@[simp, grind =] theorem supersonicHeatPressRatio_neg (γ k M : ℝ) :
    supersonicHeatPressRatio γ k (-M) = supersonicHeatPressRatio γ k M := by
  rw [supersonicHeatPressRatio_def, supersonicHeatPressRatio_def, neg_sq, heatingDiscriminant_neg]

end Definitions

/-! ### 2. Choking Mach Bounds and Prandtl Conjugates -/

section ChokingBounds

private lemma sq_lt_sq_nn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 < b ^ 2 ↔ a < b := by
  rw [sq_lt_sq, abs_of_nonneg ha, abs_of_nonneg hb]

private lemma sq_le_sq_nn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 2 ≤ b ^ 2 ↔ a ≤ b := by
  rw [sq_le_sq, abs_of_nonneg ha, abs_of_nonneg hb]

private lemma gamma_sq_sub_one_pos {γ : ℝ} (hγ : 1 < γ) : 0 < γ ^ 2 - 1 := by
  linarith [one_lt_pow₀ hγ two_ne_zero]

private lemma b2_sq_sub_d2_sq (γ k : ℝ) (hk : 0 ≤ k) :
    (1 + k * (γ + 1)) ^ 2 - ((γ + 1) * Real.sqrt (k * (k + 1))) ^ 2 = 1 - k * (γ ^ 2 - 1) := by
  rw [mul_pow, Real.sq_sqrt (by positivity)]; ring

private lemma subsonicChokingMach_denom_pos {γ k : ℝ} (hγ : 1 < γ) (hk : 0 ≤ k) :
    0 < 1 + k * (γ + 1) + (γ + 1) * Real.sqrt (k * (k + 1)) := by
  have : 0 < γ + 1 := by linarith
  positivity

private lemma subsonicChokingMach_sq {γ k : ℝ} (hγ : 1 < γ) (hk : 0 ≤ k) :
    subsonicChokingMach γ k ^ 2 =
      1 / (1 + k * (γ + 1) + (γ + 1) * Real.sqrt (k * (k + 1))) := by
  rw [subsonicChokingMach_def, div_pow, one_pow,
    Real.sq_sqrt (subsonicChokingMach_denom_pos hγ hk).le]

private lemma supersonicChokingMach_sq {γ k : ℝ} (hγ : 1 < γ) (hk : 0 ≤ k)
    (hkγ : k * (γ ^ 2 - 1) < 1) :
    supersonicChokingMach γ k ^ 2 =
      (1 + k * (γ + 1) + (γ + 1) * Real.sqrt (k * (k + 1))) / (1 - k * (γ ^ 2 - 1)) := by
  have hγp : 0 < γ + 1 := by linarith
  have hA : 0 < 1 - k * (γ ^ 2 - 1) := sub_pos.mpr hkγ
  rw [supersonicChokingMach_def, Real.sq_sqrt (by positivity),
    show k * (γ + 1) + 1 = 1 + k * (γ + 1) from add_comm _ _]

/-- Uniformity of `subsonicChokingMach`: equality with the piecewise quadratic-root formula for
$\gamma > 1$ and $k \ge 0$. -/
theorem subsonicChokingMach_eq_piecewise {γ k : ℝ} (hγ : 1 < γ) (hk : 0 ≤ k) :
    subsonicChokingMach γ k =
      if k * (γ ^ 2 - 1) ≠ 1 then
        Real.sqrt ((k * (γ + 1) + 1 - (γ + 1) * Real.sqrt (k * (k + 1))) /
          (1 - k * (γ ^ 2 - 1)))
      else Real.sqrt (1 / (2 * (k * (γ + 1) + 1))) := by
  set B₂ := 1 + k * (γ + 1); set D₂ := (γ + 1) * Real.sqrt (k * (k + 1))
  set A₂ := 1 - k * (γ ^ 2 - 1)
  have hBD : 0 < B₂ + D₂ := subsonicChokingMach_denom_pos hγ hk
  have hid : B₂ ^ 2 - D₂ ^ 2 = A₂ := b2_sq_sub_d2_sq γ k hk
  rw [subsonicChokingMach_def, show 1 / Real.sqrt (B₂ + D₂) = Real.sqrt (1 / (B₂ + D₂)) by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]]
  split_ifs with hne
  · have hA_ne : A₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hprod : (B₂ - D₂) * (B₂ + D₂) = A₂ := by linear_combination hid
    have hBmD : B₂ - D₂ = k * (γ + 1) + 1 - (γ + 1) * Real.sqrt (k * (k + 1)) := by ring
    rw [show (k * (γ + 1) + 1 - (γ + 1) * Real.sqrt (k * (k + 1))) / A₂ = 1 / (B₂ + D₂) by
      rw [← hBmD, div_eq_div_iff hA_ne hBD.ne', ← hprod]; ring]
  · push Not at hne
    have hγp : 0 < γ + 1 := by linarith
    have heq : D₂ = B₂ :=
      (sq_eq_sq₀ (by positivity) (by positivity)).mp (by linarith [sub_eq_zero.mpr hne.symm])
    rw [show B₂ + D₂ = 2 * (k * (γ + 1) + 1) by dsimp [B₂] at heq ⊢; linarith]

/-- Positivity of the subsonic choking Mach number $M_*(\gamma, k)$ for $\gamma > 1$, $k \ge 0$. -/
theorem subsonicChokingMach_pos {γ k : ℝ} (hγ : 1 < γ) (hk : 0 ≤ k) :
    0 < subsonicChokingMach γ k := by
  rw [subsonicChokingMach_def]
  exact div_pos one_pos (Real.sqrt_pos.mpr (subsonicChokingMach_denom_pos hγ hk))

private lemma subsonicChokingMach_le_one {γ k : ℝ} (hγ : 1 < γ) (hk : 0 ≤ k) :
    subsonicChokingMach γ k ≤ 1 := by
  have hγp : 0 < γ + 1 := by linarith
  have h1 : 0 ≤ k * (γ + 1) + (γ + 1) * Real.sqrt (k * (k + 1)) := by positivity
  rw [subsonicChokingMach_def, div_le_one (Real.sqrt_pos.mpr (by linarith))]
  exact Real.one_le_sqrt.mpr (by linarith)

/-- For $\gamma > 1$ and $k > 0$, $M_*(\gamma, k) < 1$. -/
theorem subsonicChokingMach_lt_one {γ k : ℝ} (hγ : 1 < γ) (hk : 0 < k) :
    subsonicChokingMach γ k < 1 := by
  have hγp : 0 < γ + 1 := by linarith
  have h1 : 0 < k * (γ + 1) := mul_pos hk hγp
  have h2 : 0 ≤ (γ + 1) * Real.sqrt (k * (k + 1)) := by positivity
  rw [subsonicChokingMach_def, div_lt_one (Real.sqrt_pos.mpr (by linarith))]
  exact Real.lt_sqrt_of_sq_lt (by norm_num; linarith)

private lemma one_le_supersonicChokingMach {γ k : ℝ} (hγ : 1 < γ) (hk : 0 ≤ k)
    (hkγ : k * (γ ^ 2 - 1) < 1) : 1 ≤ supersonicChokingMach γ k := by
  have hγp : 0 < γ + 1 := by linarith
  have hA : 0 < 1 - k * (γ ^ 2 - 1) := sub_pos.mpr hkγ
  have h1 : 0 ≤ k * (γ + 1) + k * (γ ^ 2 - 1) + (γ + 1) * Real.sqrt (k * (k + 1)) := by
    have := (gamma_sq_sub_one_pos hγ).le; positivity
  rw [supersonicChokingMach_def]; exact Real.one_le_sqrt.mpr ((le_div_iff₀ hA).mpr (by linarith))

/-- For $\gamma > 1$, $k > 0$, and $k(\gamma^2 - 1) < 1$, $M_{**}(\gamma, k) > 1$. -/
theorem one_lt_supersonicChokingMach {γ k : ℝ} (hγ : 1 < γ) (hk : 0 < k)
    (hkγ : k * (γ ^ 2 - 1) < 1) : 1 < supersonicChokingMach γ k := by
  have hγp : 0 < γ + 1 := by linarith
  have hA : 0 < 1 - k * (γ ^ 2 - 1) := sub_pos.mpr hkγ
  have h1 : 0 < k * (γ + 1) := mul_pos hk hγp
  have h2 : 0 ≤ k * (γ ^ 2 - 1) + (γ + 1) * Real.sqrt (k * (k + 1)) := by
    have := (gamma_sq_sub_one_pos hγ).le; positivity
  rw [supersonicChokingMach_def]
  exact Real.lt_sqrt_of_sq_lt (by simpa using (lt_div_iff₀ hA).mpr (by linarith))

/-- For $\gamma > 1$, $k > 0$, and $k(\gamma^2 - 1) < 1$, $M_*(\gamma, k) < M_{**}(\gamma, k)$. -/
theorem subsonicChokingMach_lt_supersonicChokingMach {γ k : ℝ} (hγ : 1 < γ) (hk : 0 < k)
    (hkγ : k * (γ ^ 2 - 1) < 1) : subsonicChokingMach γ k < supersonicChokingMach γ k :=
  (subsonicChokingMach_lt_one hγ hk).trans (one_lt_supersonicChokingMach hγ hk hkγ)

/-- Positivity of the conjugate denominator $2\gamma M_*(\gamma, k)^2 - \gamma + 1$ holds if and
only if $k(\gamma^2 - 1) < 1$, for $\gamma > 1$ and $k \ge 0$. -/
theorem two_mul_gamma_subsonicChokingMach_sq_sub_gamma_add_one_pos_iff {γ k : ℝ} (hγ : 1 < γ)
    (hk : 0 ≤ k) :
    0 < 2 * γ * subsonicChokingMach γ k ^ 2 - γ + 1 ↔ k * (γ ^ 2 - 1) < 1 := by
  set B₂ := 1 + k * (γ + 1); set D₂ := (γ + 1) * Real.sqrt (k * (k + 1))
  have hBD : 0 < B₂ + D₂ := subsonicChokingMach_denom_pos hγ hk
  have hγ2 := gamma_sq_sub_one_pos hγ
  rw [subsonicChokingMach_sq hγ hk, show 2 * γ * (1 / (B₂ + D₂)) - γ + 1 =
    (γ + 1 - (k * (γ ^ 2 - 1) + (γ ^ 2 - 1) * Real.sqrt (k * (k + 1)))) / (B₂ + D₂) by
    field_simp [hBD.ne']; dsimp [B₂, D₂]; ring, div_pos_iff_of_pos_right hBD, sub_pos]
  set u := k * (γ ^ 2 - 1)
  have hu : 0 ≤ u := by positivity
  have hsqrt_sq : ((γ ^ 2 - 1) * Real.sqrt (k * (k + 1))) ^ 2 = u * (u + (γ ^ 2 - 1)) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; dsimp [u]; ring
  have hrt_nn : 0 ≤ (γ ^ 2 - 1) * Real.sqrt (k * (k + 1)) := by positivity
  refine ⟨fun hlt ↦ by_contra fun hge ↦ ?_, fun hlt ↦ ?_⟩
  · push Not at hge
    have hsq : γ ^ 2 ≤ ((γ ^ 2 - 1) * Real.sqrt (k * (k + 1))) ^ 2 := by
      rw [hsqrt_sq]; nlinarith only [hge, hu, hγ2]
    linarith [(sq_le_sq_nn (by linarith) hrt_nn).mp hsq]
  · have hsq : ((γ ^ 2 - 1) * Real.sqrt (k * (k + 1))) ^ 2 < γ ^ 2 := by
      rw [hsqrt_sq]; nlinarith only [hlt, hu, hγ2]
    linarith [(sq_lt_sq_nn hrt_nn (by linarith)).mp hsq]

/-- Prandtl conjugate relation expressing $M_{**}(\gamma, k)^2$ in terms of $M_*(\gamma, k)^2$
whenever $\gamma > 1$, $k \ge 0$, and $k(\gamma^2 - 1) < 1$. -/
theorem supersonicChokingMach_sq_eq_prandtl {γ k : ℝ} (hγ : 1 < γ) (hk : 0 ≤ k)
    (hkγ : k * (γ ^ 2 - 1) < 1) :
    supersonicChokingMach γ k ^ 2 = ((γ - 1) * subsonicChokingMach γ k ^ 2 + 2) /
      (2 * γ * subsonicChokingMach γ k ^ 2 - γ + 1) := by
  set B₂ := 1 + k * (γ + 1); set D₂ := (γ + 1) * Real.sqrt (k * (k + 1))
  set A₂ := 1 - k * (γ ^ 2 - 1)
  have hBD : 0 < B₂ + D₂ := subsonicChokingMach_denom_pos hγ hk
  have hA : 0 < A₂ := sub_pos.mpr hkγ
  have hden_pos := (two_mul_gamma_subsonicChokingMach_sq_sub_gamma_add_one_pos_iff hγ hk).mpr hkγ
  have hM1 := subsonicChokingMach_sq hγ hk; rw [hM1] at hden_pos
  rw [supersonicChokingMach_sq hγ hk hkγ, hM1, div_eq_div_iff hA.ne' hden_pos.ne']
  have hL : (B₂ + D₂) * (2 * γ * (1 / (B₂ + D₂)) - γ + 1) =
      2 * γ - (γ - 1) * (B₂ + D₂) := by field_simp [hBD.ne']; ring
  have hR : ((γ - 1) * (1 / (B₂ + D₂)) + 2) * A₂ =
      ((γ - 1) + 2 * (B₂ + D₂)) * A₂ / (B₂ + D₂) := by field_simp [hBD.ne']
  rw [hL, hR, eq_div_iff hBD.ne']
  have hsq_exp : (B₂ + D₂) ^ 2 = 2 * B₂ * (B₂ + D₂) - A₂ := by
    linarith [b2_sq_sub_d2_sq γ k hk]
  have hBA : (γ - 1) * B₂ = γ - A₂ := by dsimp [B₂, A₂]; ring
  calc (2 * γ - (γ - 1) * (B₂ + D₂)) * (B₂ + D₂)
      = 2 * γ * (B₂ + D₂) - (γ - 1) * (B₂ + D₂) ^ 2 := by ring
    _ = 2 * γ * (B₂ + D₂) - (γ - 1) * (2 * B₂ * (B₂ + D₂) - A₂) := by rw [hsq_exp]
    _ = (γ - 1) * A₂ + (B₂ + D₂) * (2 * γ - 2 * ((γ - 1) * B₂)) := by ring
    _ = ((γ - 1) + 2 * (B₂ + D₂)) * A₂ := by rw [hBA]; ring

/-- Prandtl conjugate relation expressing $M_*(\gamma, k)^2$ in terms of $M_{**}(\gamma, k)^2$
whenever $\gamma > 1$, $k \ge 0$, and $k(\gamma^2 - 1) < 1$. -/
theorem subsonicChokingMach_sq_eq_prandtl {γ k : ℝ} (hγ : 1 < γ) (hk : 0 ≤ k)
    (hkγ : k * (γ ^ 2 - 1) < 1) :
    subsonicChokingMach γ k ^ 2 = ((γ - 1) * supersonicChokingMach γ k ^ 2 + 2) /
      (2 * γ * supersonicChokingMach γ k ^ 2 - γ + 1) := by
  have hM2_ge := one_le_pow₀ (n := 2) (one_le_supersonicChokingMach hγ hk hkγ)
  have hden2 : 0 < 2 * γ * supersonicChokingMach γ k ^ 2 - γ + 1 := by nlinarith only [hγ, hM2_ge]
  set M₁₂ := subsonicChokingMach γ k ^ 2; set D := 2 * γ * M₁₂ - γ + 1
  have hden1 : 0 < D :=
    (two_mul_gamma_subsonicChokingMach_sq_sub_gamma_add_one_pos_iff hγ hk).mpr hkγ
  have hpr : supersonicChokingMach γ k ^ 2 = ((γ - 1) * M₁₂ + 2) / D :=
    supersonicChokingMach_sq_eq_prandtl hγ hk hkγ
  rw [hpr] at hden2 ⊢; rw [eq_div_iff hden2.ne']
  have hc := div_mul_cancel₀ ((γ - 1) * M₁₂ + 2) hden1.ne'
  have hden2' : 2 * γ * (((γ - 1) * M₁₂ + 2) / D) - γ + 1 = (γ + 1) ^ 2 / D :=
    (eq_div_iff hden1.ne').mpr (by
      calc (2 * γ * (((γ - 1) * M₁₂ + 2) / D) - γ + 1) * D
          = 2 * γ * ((((γ - 1) * M₁₂ + 2) / D) * D) + (-γ + 1) * D := by ring
        _ = (γ + 1) ^ 2 := by rw [hc]; dsimp [D]; ring)
  have hnum : (γ - 1) * (((γ - 1) * M₁₂ + 2) / D) + 2 = M₁₂ * (γ + 1) ^ 2 / D :=
    (eq_div_iff hden1.ne').mpr (by
      calc ((γ - 1) * (((γ - 1) * M₁₂ + 2) / D) + 2) * D
          = (γ - 1) * ((((γ - 1) * M₁₂ + 2) / D) * D) + 2 * D := by ring
        _ = M₁₂ * (γ + 1) ^ 2 := by rw [hc]; dsimp [D]; ring)
  rw [hden2', hnum, mul_div_assoc']

end ChokingBounds

/-! ### 3. Upwind Domain and Heating Discriminant -/

section UpwindDomain

private lemma maxHeatingParam_sub_eq_radicand {γ k M : ℝ} (hγ : 1 < γ) (hM : M ≠ 0) :
    (γ + 1 / M ^ 2) ^ 2 - 2 * (γ + 1) * (1 / M ^ 2 + (γ - 1) / 2) * (1 + k) =
      2 * (γ + 1) * (1 / M ^ 2 + (γ - 1) / 2) * (maxHeatingParam γ M - k) := by
  have hγp : 0 < γ + 1 := by linarith
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hden : 0 < 1 + (γ - 1) / 2 * M ^ 2 := by positivity
  rw [maxHeatingParam_def]; field_simp [hγp.ne', hM, hden.ne']; ring

private lemma maxHeatingParam_sub_pos_mul {γ k M : ℝ} (hγ : 1 < γ) (hk : 0 ≤ k) (hM : M ≠ 0) :
    2 * (γ + 1) * M ^ 2 * (1 + (γ - 1) / 2 * M ^ 2) * (maxHeatingParam γ M - k) =
      (1 - (1 + k * (γ + 1) + (γ + 1) * Real.sqrt (k * (k + 1))) * M ^ 2) *
        (1 - (1 + k * (γ + 1) - (γ + 1) * Real.sqrt (k * (k + 1))) * M ^ 2) := by
  have hγp : 0 < γ + 1 := by linarith
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  rw [maxHeatingParam_def, mul_sub, mul_div_cancel₀ _ (by positivity)]
  linear_combination -(M ^ 4) * b2_sq_sub_d2_sq γ k hk

private lemma factor_one_sign_iff {γ k M : ℝ} (hγ : 1 < γ) (hk : 0 ≤ k) (hM : 0 < M) :
    (0 ≤ 1 - (1 + k * (γ + 1) + (γ + 1) * Real.sqrt (k * (k + 1))) * M ^ 2 ↔
      M ≤ subsonicChokingMach γ k) ∧
    (0 < 1 - (1 + k * (γ + 1) + (γ + 1) * Real.sqrt (k * (k + 1))) * M ^ 2 ↔
      M < subsonicChokingMach γ k) := by
  set S := 1 + k * (γ + 1) + (γ + 1) * Real.sqrt (k * (k + 1))
  have hS := subsonicChokingMach_denom_pos hγ hk
  have hM1 := (subsonicChokingMach_pos hγ hk).le
  have hsq := subsonicChokingMach_sq hγ hk
  exact ⟨by rw [sub_nonneg, ← le_div_iff₀' hS, ← hsq, sq_le_sq_nn hM.le hM1],
    by rw [sub_pos, ← lt_div_iff₀' hS, ← hsq, sq_lt_sq_nn hM.le hM1]⟩

private lemma factor_two_sign_iff {γ k M : ℝ} (hγ : 1 < γ) (hk : 0 ≤ k)
    (hkγ : k * (γ ^ 2 - 1) < 1) (hM : 0 < M) :
    (0 ≤ 1 - (1 + k * (γ + 1) - (γ + 1) * Real.sqrt (k * (k + 1))) * M ^ 2 ↔
      M ≤ supersonicChokingMach γ k) ∧
    (0 < 1 - (1 + k * (γ + 1) - (γ + 1) * Real.sqrt (k * (k + 1))) * M ^ 2 ↔
      M < supersonicChokingMach γ k) := by
  set B₂ := 1 + k * (γ + 1); set D₂ := (γ + 1) * Real.sqrt (k * (k + 1))
  set A₂ := 1 - k * (γ ^ 2 - 1)
  have hBD := subsonicChokingMach_denom_pos hγ hk
  have hA : 0 < A₂ := sub_pos.mpr hkγ
  have hid : (B₂ - D₂) * (B₂ + D₂) = A₂ := by linear_combination b2_sq_sub_d2_sq γ k hk
  have hBmD : 0 < B₂ - D₂ := (mul_pos_iff_of_pos_right hBD).mp (by rw [hid]; exact hA)
  have hM2 := zero_le_one.trans (one_le_supersonicChokingMach hγ hk hkγ)
  have hinv : 1 / (B₂ - D₂) = supersonicChokingMach γ k ^ 2 := by
    rw [supersonicChokingMach_sq hγ hk hkγ, div_eq_div_iff hBmD.ne' hA.ne', ← hid]; ring
  exact ⟨by rw [sub_nonneg, ← le_div_iff₀' hBmD, hinv, sq_le_sq_nn hM.le hM2],
    by rw [sub_pos, ← lt_div_iff₀' hBmD, hinv, sq_lt_sq_nn hM.le hM2]⟩

private lemma ge_case_setup {γ k M : ℝ} (hγ : 1 < γ) (hkγ : 1 ≤ k * (γ ^ 2 - 1)) (hM : 0 < M) :
    0 ≤ k ∧ 0 < 2 * (γ + 1) * M ^ 2 * (1 + (γ - 1) / 2 * M ^ 2) ∧
      0 < 1 - (1 + k * (γ + 1) - (γ + 1) * Real.sqrt (k * (k + 1))) * M ^ 2 := by
  have hk := nonneg_of_mul_nonneg_left (zero_le_one.trans hkγ) (gamma_sq_sub_one_pos hγ)
  have hγp : 0 < γ + 1 := by linarith
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hle : 1 + k * (γ + 1) ≤ (γ + 1) * Real.sqrt (k * (k + 1)) :=
    (sq_le_sq_nn (by positivity) (by positivity)).mp (by linarith [b2_sq_sub_d2_sq γ k hk])
  have hnp := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sq_nonneg M)
  exact ⟨hk, by positivity, by linarith⟩

/-- Upwind heating domain when $k(\gamma^2 - 1) \ge 1$: for $\gamma > 1$ and $M > 0$,
$k \le k_{\max}(\gamma, M)$ holds if and only if $M \le M_*(\gamma, k)$. -/
theorem le_maxHeatingParam_iff_ge {γ k M : ℝ} (hγ : 1 < γ) (hkγ : 1 ≤ k * (γ ^ 2 - 1))
    (hM : 0 < M) : k ≤ maxHeatingParam γ M ↔ M ≤ subsonicChokingMach γ k := by
  obtain ⟨hk, hfac, hfac2⟩ := ge_case_setup hγ hkγ hM
  rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left hfac, maxHeatingParam_sub_pos_mul hγ hk hM.ne',
    mul_nonneg_iff_of_pos_right hfac2]
  exact (factor_one_sign_iff hγ hk hM).1

private lemma lt_maxHeatingParam_iff_ge {γ k M : ℝ} (hγ : 1 < γ) (hkγ : 1 ≤ k * (γ ^ 2 - 1))
    (hM : 0 < M) : k < maxHeatingParam γ M ↔ M < subsonicChokingMach γ k := by
  obtain ⟨hk, hfac, hfac2⟩ := ge_case_setup hγ hkγ hM
  rw [← sub_pos, ← mul_pos_iff_of_pos_left hfac, maxHeatingParam_sub_pos_mul hγ hk hM.ne',
    mul_pos_iff_of_pos_right hfac2]
  exact (factor_one_sign_iff hγ hk hM).2

private lemma lt_case_fac_pos {γ M : ℝ} (hγ : 1 < γ) (hM : 0 < M) :
    0 < 2 * (γ + 1) * M ^ 2 * (1 + (γ - 1) / 2 * M ^ 2) := by
  have hγp : 0 < γ + 1 := by linarith
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  positivity

/-- Upwind heating domain when $k(\gamma^2 - 1) < 1$: for $\gamma > 1$, $k \ge 0$, and $M > 0$,
$k \le k_{\max}(\gamma, M)$ holds if and only if $M \le M_*(\gamma, k)$ or
$M \ge M_{**}(\gamma, k)$. -/
theorem le_maxHeatingParam_iff_lt {γ k M : ℝ} (hγ : 1 < γ) (hk : 0 ≤ k)
    (hkγ : k * (γ ^ 2 - 1) < 1) (hM : 0 < M) :
    k ≤ maxHeatingParam γ M ↔ M ≤ subsonicChokingMach γ k ∨ supersonicChokingMach γ k ≤ M := by
  have hf1 := factor_one_sign_iff hγ hk hM; have hf2 := factor_two_sign_iff hγ hk hkγ hM
  have hM12 := (subsonicChokingMach_le_one hγ hk).trans (one_le_supersonicChokingMach hγ hk hkγ)
  rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left (lt_case_fac_pos hγ hM),
    maxHeatingParam_sub_pos_mul hγ hk hM.ne', mul_nonneg_iff]
  refine ⟨?_, fun h ↦ h.elim (fun h1 ↦ Or.inl ⟨hf1.1.mpr h1, hf2.1.mpr (h1.trans hM12)⟩)
    (fun h2 ↦ Or.inr ⟨by_contra fun hp ↦ absurd (hf1.2.mp (not_le.mp hp))
      (not_lt.mpr (hM12.trans h2)),
      by_contra fun hp ↦ absurd (hf2.2.mp (not_le.mp hp)) (not_lt.mpr h2)⟩)⟩
  rintro (⟨h1, _⟩ | ⟨_, h2⟩)
  · exact Or.inl (hf1.1.mp h1)
  · exact Or.inr (by_contra fun hlt ↦ by linarith [hf2.2.mpr (not_le.mp hlt)])

private lemma lt_maxHeatingParam_iff_lt {γ k M : ℝ} (hγ : 1 < γ) (hk : 0 ≤ k)
    (hkγ : k * (γ ^ 2 - 1) < 1) (hM : 0 < M) :
    k < maxHeatingParam γ M ↔ M < subsonicChokingMach γ k ∨ supersonicChokingMach γ k < M := by
  have hf1 := factor_one_sign_iff hγ hk hM; have hf2 := factor_two_sign_iff hγ hk hkγ hM
  have hM12 := (subsonicChokingMach_le_one hγ hk).trans (one_le_supersonicChokingMach hγ hk hkγ)
  rw [← sub_pos, ← mul_pos_iff_of_pos_left (lt_case_fac_pos hγ hM),
    maxHeatingParam_sub_pos_mul hγ hk hM.ne', mul_pos_iff]
  refine ⟨?_, fun h ↦ h.elim (fun h1 ↦ Or.inl ⟨hf1.2.mpr h1, hf2.2.mpr (lt_of_lt_of_le h1 hM12)⟩)
    (fun h2 ↦ Or.inr ⟨by_contra fun hn ↦ absurd (hf1.1.mp (not_lt.mp hn))
      (not_le.mpr (lt_of_le_of_lt hM12 h2)),
      by_contra fun hn ↦ absurd (hf2.1.mp (not_lt.mp hn)) (not_le.mpr h2)⟩)⟩
  rintro (⟨h1, _⟩ | ⟨_, h2⟩)
  · exact Or.inl (hf1.2.mp h1)
  · exact Or.inr (by_contra fun hle ↦ by linarith [hf2.1.mpr (not_lt.mp hle)])

/-- Exact identity relating $I(\gamma, k, M)^2 M^2$ to the margin $k_{\max}(\gamma, M) - k$
whenever $\gamma > 1$, $M \ne 0$, and $k \le k_{\max}(\gamma, M)$. -/
theorem heatingDiscriminant_sq_mul_mach_sq {γ k M : ℝ} (hγ : 1 < γ) (hM : M ≠ 0)
    (hk : k ≤ maxHeatingParam γ M) :
    heatingDiscriminant γ k M ^ 2 * M ^ 2 =
      2 * (γ + 1) * (1 + (γ - 1) / 2 * M ^ 2) * (maxHeatingParam γ M - k) := by
  have hγp : 0 < γ + 1 := by linarith
  have hrad_nn : 0 ≤ (γ + 1 / M ^ 2) ^ 2 -
      2 * (γ + 1) * (1 / M ^ 2 + (γ - 1) / 2) * (1 + k) := by
    rw [maxHeatingParam_sub_eq_radicand hγ hM]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hk)
  rw [heatingDiscriminant_def, Real.sq_sqrt hrad_nn, maxHeatingParam_sub_eq_radicand hγ hM]
  field_simp [hM]

/-- Quartic factorization of $I(\gamma, k, M)^2 M^4$ in terms of $M^2$. -/
theorem heatingDiscriminant_sq_mul_mach_pow_four {γ k M : ℝ} (hγ : 1 < γ) (hk0 : 0 ≤ k)
    (hM : M ≠ 0) (hk : k ≤ maxHeatingParam γ M) :
    heatingDiscriminant γ k M ^ 2 * M ^ 4 =
      (1 - (1 + k * (γ + 1) + (γ + 1) * Real.sqrt (k * (k + 1))) * M ^ 2) *
        (1 - (1 + k * (γ + 1) - (γ + 1) * Real.sqrt (k * (k + 1))) * M ^ 2) := by
  have h1 := congrArg (fun t ↦ t * M ^ 2) (heatingDiscriminant_sq_mul_mach_sq hγ hM hk)
  have h2 : heatingDiscriminant γ k M ^ 2 * M ^ 2 * M ^ 2 =
      heatingDiscriminant γ k M ^ 2 * M ^ 4 := by ring
  have h3 : 2 * (γ + 1) * (1 + (γ - 1) / 2 * M ^ 2) * (maxHeatingParam γ M - k) * M ^ 2 =
      2 * (γ + 1) * M ^ 2 * (1 + (γ - 1) / 2 * M ^ 2) * (maxHeatingParam γ M - k) := by ring
  rw [h2, h3, maxHeatingParam_sub_pos_mul hγ hk0 hM] at h1; exact h1

/-- Vanishing of the heating discriminant at $M = M_*(\gamma, k)$. -/
theorem heatingDiscriminant_eq_zero_of_eq_subsonicChokingMach {γ k M : ℝ} (hγ : 1 < γ)
    (hk : 0 ≤ k) (hM : M = subsonicChokingMach γ k) : heatingDiscriminant γ k M = 0 := by
  subst hM
  have hM0 := subsonicChokingMach_pos hγ hk
  have hle : k ≤ maxHeatingParam γ (subsonicChokingMach γ k) := by
    by_cases hkγ : 1 ≤ k * (γ ^ 2 - 1)
    · exact (le_maxHeatingParam_iff_ge hγ hkγ hM0).mpr le_rfl
    · push Not at hkγ; exact (le_maxHeatingParam_iff_lt hγ hk hkγ hM0).mpr (Or.inl le_rfl)
  have hsq := heatingDiscriminant_sq_mul_mach_pow_four hγ hk hM0.ne' hle
  rw [subsonicChokingMach_sq hγ hk, mul_one_div_cancel (subsonicChokingMach_denom_pos hγ hk).ne',
    sub_self, zero_mul] at hsq
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_right (pow_ne_zero 4 hM0.ne'))

/-- Vanishing of the heating discriminant at $M = M_{**}(\gamma, k)$ when
$k(\gamma^2 - 1) < 1$. -/
theorem heatingDiscriminant_eq_zero_of_eq_supersonicChokingMach {γ k M : ℝ} (hγ : 1 < γ)
    (hk : 0 ≤ k) (hkγ : k * (γ ^ 2 - 1) < 1) (hM : M = supersonicChokingMach γ k) :
    heatingDiscriminant γ k M = 0 := by
  subst hM
  have hM0 := lt_of_lt_of_le zero_lt_one (one_le_supersonicChokingMach hγ hk hkγ)
  have hsq := heatingDiscriminant_sq_mul_mach_pow_four hγ hk hM0.ne'
    ((le_maxHeatingParam_iff_lt hγ hk hkγ hM0).mpr (Or.inr le_rfl))
  have hprod : (1 + k * (γ + 1) - (γ + 1) * Real.sqrt (k * (k + 1))) *
      (1 + k * (γ + 1) + (γ + 1) * Real.sqrt (k * (k + 1))) = 1 - k * (γ ^ 2 - 1) := by
    linear_combination b2_sq_sub_d2_sq γ k hk
  have hzero : 1 - (1 + k * (γ + 1) - (γ + 1) * Real.sqrt (k * (k + 1))) *
      supersonicChokingMach γ k ^ 2 = 0 := by
    rw [supersonicChokingMach_sq hγ hk hkγ, ← mul_div_assoc, hprod,
      div_self (sub_pos.mpr hkγ).ne', sub_self]
  rw [hzero, mul_zero] at hsq
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_right (pow_ne_zero 4 hM0.ne'))

private lemma heatingDiscriminant_pos_of_lt_maxHeatingParam {γ k M : ℝ} (hγ : 1 < γ)
    (hM : M ≠ 0) (hk : k < maxHeatingParam γ M) : 0 < heatingDiscriminant γ k M := by
  have hγp : 0 < γ + 1 := by linarith
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hpos : 0 < heatingDiscriminant γ k M ^ 2 * M ^ 2 := by
    rw [heatingDiscriminant_sq_mul_mach_sq hγ hM hk.le]
    exact mul_pos (by positivity) (sub_pos.mpr hk)
  have hne : heatingDiscriminant γ k M ≠ 0 := fun hz ↦ by
    rw [hz, zero_pow two_ne_zero, zero_mul] at hpos; exact lt_irrefl 0 hpos
  exact lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hne)

/-- Strict positivity of the heating discriminant on $(0, M_*(\gamma, k))$. -/
theorem heatingDiscriminant_pos_of_lt_subsonicChokingMach {γ k M : ℝ} (hγ : 1 < γ) (hk : 0 ≤ k)
    (hM0 : 0 < M) (hM : M < subsonicChokingMach γ k) : 0 < heatingDiscriminant γ k M := by
  have hk_lt : k < maxHeatingParam γ M := by
    by_cases hkγ : 1 ≤ k * (γ ^ 2 - 1)
    · exact (lt_maxHeatingParam_iff_ge hγ hkγ hM0).mpr hM
    · push Not at hkγ; exact (lt_maxHeatingParam_iff_lt hγ hk hkγ hM0).mpr (Or.inl hM)
  exact heatingDiscriminant_pos_of_lt_maxHeatingParam hγ hM0.ne' hk_lt

/-- Strict positivity of the heating discriminant on $(M_{**}(\gamma, k), \infty)$ when
$k(\gamma^2 - 1) < 1$. -/
theorem heatingDiscriminant_pos_of_supersonicChokingMach_lt {γ k M : ℝ} (hγ : 1 < γ) (hk : 0 ≤ k)
    (hkγ : k * (γ ^ 2 - 1) < 1) (hM : supersonicChokingMach γ k < M) :
    0 < heatingDiscriminant γ k M := by
  have hM0 := lt_of_lt_of_le zero_lt_one ((one_le_supersonicChokingMach hγ hk hkγ).trans hM.le)
  exact heatingDiscriminant_pos_of_lt_maxHeatingParam hγ hM0.ne'
    ((lt_maxHeatingParam_iff_lt hγ hk hkγ hM0).mpr (Or.inr hM))

end UpwindDomain

/-! ### 4. Branch Equivalence, Physical Selection, Trends, and Continuity -/

section BranchAndTrends

private lemma heatingDiscriminant_lt_abs_inv_sq_sub_one {γ k M : ℝ} (hγ : 1 < γ) (hk : 0 < k)
    (hM : M ≠ 0) (hle : k ≤ maxHeatingParam γ M) :
    heatingDiscriminant γ k M < |1 / M ^ 2 - 1| := by
  have hγp : 0 < γ + 1 := by linarith
  have hrad : (γ + 1 / M ^ 2) ^ 2 - 2 * (γ + 1) * (1 / M ^ 2 + (γ - 1) / 2) * (1 + k) =
      (1 / M ^ 2 - 1) ^ 2 - 2 * (γ + 1) * (1 / M ^ 2 + (γ - 1) / 2) * k := by ring
  have hpos : 0 < 2 * (γ + 1) * (1 / M ^ 2 + (γ - 1) / 2) * k := by positivity
  rw [heatingDiscriminant_def, ← Real.sqrt_sq_eq_abs (1 / M ^ 2 - 1)]
  refine Real.sqrt_lt_sqrt ?_ (by rw [hrad]; linarith)
  rw [maxHeatingParam_sub_eq_radicand hγ hM]; exact mul_nonneg (by positivity) (sub_nonneg.mpr hle)

private lemma primState_mach_sq {γ : ℝ} {s : PrimState} (hs : IsPrimAdmissible γ s) :
    s.mach γ ^ 2 = s.rho * s.u ^ 2 / (γ * s.p) := by
  rcases (isPrimAdmissible_iff γ s).mp hs with ⟨hγ, hρ, hp⟩
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  rw [PrimState.mach_def, div_pow, sq_abs, s.soundSpeed_sq hγ0.le hρ hp.le]
  field_simp [hγ0.ne', hρ.ne', hp.ne']

private lemma primState_mach_pos {γ : ℝ} {s : PrimState} (hs : IsPrimAdmissible γ s)
    (hu : s.u ≠ 0) : 0 < s.mach γ := by
  rcases (isPrimAdmissible_iff γ s).mp hs with ⟨hγ, hρ, hp⟩
  rw [PrimState.mach_def]
  exact div_pos (abs_pos.mpr hu) (s.soundSpeed_pos (zero_lt_one.trans hγ) hρ hp)

private lemma pressRatio_of_velRatio_mom {γ : ℝ} {sM sP : PrimState}
    (hsM : IsPrimAdmissible γ sM) (hmass : sM.rho * sM.u = sP.rho * sP.u)
    (hmom : sM.rho * sM.u ^ 2 + sM.p = sP.rho * sP.u ^ 2 + sP.p) (hu : sM.u ≠ 0) :
    sP.p / sM.p = 1 + γ * sM.mach γ ^ 2 * (1 - sP.u / sM.u) := by
  have hpM := ((isPrimAdmissible_iff γ sM).mp hsM).2.2.ne'
  have hγ0 := (zero_lt_one.trans ((isPrimAdmissible_iff γ sM).mp hsM).1).ne'
  have hp_diff : sP.p - sM.p = sM.rho * sM.u ^ 2 * (1 - sP.u / sM.u) := by
    have hmul : sP.rho * sP.u ^ 2 = sM.rho * sM.u ^ 2 * (sP.u / sM.u) := by
      calc sP.rho * sP.u ^ 2 = (sP.rho * sP.u) * sP.u := by ring
        _ = (sM.rho * sM.u) * sP.u := by rw [← hmass]
        _ = sM.rho * sM.u ^ 2 * (sP.u / sM.u) := by field_simp [hu]
    linarith
  rw [div_eq_iff hpM, primState_mach_sq hsM]; field_simp [hpM, hγ0, hu] at hp_diff ⊢; linarith

private lemma subsonic_pressRatio_eq_linear {γ k M : ℝ} (hγ : γ ≠ -1) (hM : M ≠ 0) :
    subsonicHeatPressRatio γ k M = 1 + γ * M ^ 2 * (1 - subsonicHeatVelRatio γ k M) := by
  rw [subsonicHeatPressRatio_def, subsonicHeatVelRatio_def]
  have hγp : γ + 1 ≠ 0 := fun h ↦ hγ (by linarith)
  field_simp [hγp, hM]; ring

private lemma supersonic_pressRatio_eq_linear {γ k M : ℝ} (hγ : γ ≠ -1) (hM : M ≠ 0) :
    supersonicHeatPressRatio γ k M = 1 + γ * M ^ 2 * (1 - supersonicHeatVelRatio γ k M) := by
  rw [supersonicHeatPressRatio_def, supersonicHeatVelRatio_def]
  have hγp : γ + 1 ≠ 0 := fun h ↦ hγ (by linarith)
  field_simp [hγp, hM]; ring

/-- Branch equivalence for the steady heating balance: for $\gamma$-admissible upstream state `sM`
and $u_- u_+ > 0$, `IsHeatingBalance γ k sM sP` holds if and only if mass flux is conserved,
$k \le k_{\max}(\gamma, M_-)$, and $(u_+/u_-, p_+/p_-)$ matches either the subsonic or the
supersonic branch. -/
theorem isHeatingBalance_iff_branches {γ k : ℝ} {sM sP : PrimState}
    (hsM : IsPrimAdmissible γ sM) (hu : 0 < sM.u * sP.u) :
    IsHeatingBalance γ k sM sP ↔
      sM.rho * sM.u = sP.rho * sP.u ∧ k ≤ maxHeatingParam γ (sM.mach γ) ∧
        ((sP.u / sM.u = subsonicHeatVelRatio γ k (sM.mach γ) ∧
            sP.p / sM.p = subsonicHeatPressRatio γ k (sM.mach γ)) ∨
          (sP.u / sM.u = supersonicHeatVelRatio γ k (sM.mach γ) ∧
            sP.p / sM.p = supersonicHeatPressRatio γ k (sM.mach γ))) := by
  rcases (isPrimAdmissible_iff γ sM).mp hsM with ⟨hγ, hρM, hpM⟩
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hγp : 0 < γ + 1 := by linarith
  have hγ_ne : γ ≠ -1 := by linarith
  have huM : sM.u ≠ 0 := fun h ↦ by rw [h, zero_mul] at hu; exact lt_irrefl 0 hu
  have huP : sP.u ≠ 0 := fun h ↦ by rw [h, mul_zero] at hu; exact lt_irrefl 0 hu
  set M := sM.mach γ; set r := sP.u / sM.u
  have hM := primState_mach_pos hsM huM
  have hM_sq := primState_mach_sq hsM
  have hener_lhs : sM.u ^ 2 / 2 + sM.enthalpy γ =
      sM.u ^ 2 / (γ - 1) * (1 / M ^ 2 + (γ - 1) / 2) := by
    rw [sM.enthalpy_def, hM_sq]; field_simp [hγ0.ne', hγ1.ne', hρM.ne', hpM.ne', huM]; ring
  have hener_rhs_of : sM.rho * sM.u = sP.rho * sP.u →
      sP.p / sM.p = 1 + γ * M ^ 2 * (1 - r) →
      sP.u ^ 2 / 2 + sP.enthalpy γ =
        sM.u ^ 2 / (γ - 1) * (-(γ + 1) / 2 * r ^ 2 + (γ + 1 / M ^ 2) * r) := fun hmass hpr ↦ by
    have hρP : sP.rho = sM.rho / r := by dsimp [r]; field_simp [huM, huP]; linarith
    have hpP : sP.p = (1 + γ * M ^ 2 * (1 - r)) * sM.p := (div_eq_iff hpM.ne').mp hpr
    have huP' : sP.u = r * sM.u := by dsimp [r]; field_simp [huM]
    rw [sP.enthalpy_def, huP', hρP, hpP, hM_sq]
    field_simp [hγ0.ne', hγ1.ne', hρM.ne', hpM.ne', huM, div_ne_zero huP huM]; ring
  constructor
  · rintro ⟨_, _, hmass, hmom, hener⟩
    have hpr : sP.p / sM.p = 1 + γ * M ^ 2 * (1 - r) :=
      pressRatio_of_velRatio_mom hsM hmass hmom huM
    have hquad : (γ + 1) * r ^ 2 - 2 * (γ + 1 / M ^ 2) * r +
        2 * (1 / M ^ 2 + (γ - 1) / 2) * (1 + k) = 0 := by
      rw [hener_lhs, hener_rhs_of hmass hpr] at hener
      have hdiv := congrArg (fun t ↦ t * (2 * (γ - 1) / sM.u ^ 2)) hener
      field_simp [hγ1.ne', pow_ne_zero 2 huM, hM.ne'] at hdiv ⊢; linarith
    have hcomp : ((γ + 1) * r - (γ + 1 / M ^ 2)) ^ 2 =
        (γ + 1 / M ^ 2) ^ 2 - 2 * (γ + 1) * (1 / M ^ 2 + (γ - 1) / 2) * (1 + k) := by
      linear_combination (γ + 1) * hquad
    have hrad_nn : 0 ≤ (γ + 1 / M ^ 2) ^ 2 -
        2 * (γ + 1) * (1 / M ^ 2 + (γ - 1) / 2) * (1 + k) := by rw [← hcomp]; exact sq_nonneg _
    have hk_le : k ≤ maxHeatingParam γ M := by
      rw [maxHeatingParam_sub_eq_radicand hγ hM.ne'] at hrad_nn
      exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (by positivity)).mp hrad_nn)
    have hsq_I : ((γ + 1) * r - (γ + 1 / M ^ 2)) ^ 2 = heatingDiscriminant γ k M ^ 2 := by
      rw [heatingDiscriminant_def, Real.sq_sqrt hrad_nn, hcomp]
    refine ⟨hmass, hk_le, ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_I with hpos | hneg
    · have hru : r = supersonicHeatVelRatio γ k M := by
        rw [supersonicHeatVelRatio_def, show γ + 1 / M ^ 2 + heatingDiscriminant γ k M =
          (γ + 1) * r by linarith]; field_simp [hγp.ne']
      exact Or.inr ⟨hru, by rw [hpr, supersonic_pressRatio_eq_linear hγ_ne hM.ne', hru]⟩
    · have hru : r = subsonicHeatVelRatio γ k M := by
        rw [subsonicHeatVelRatio_def, show γ + 1 / M ^ 2 - heatingDiscriminant γ k M =
          (γ + 1) * r by linarith]; field_simp [hγp.ne']
      exact Or.inl ⟨hru, by rw [hpr, subsonic_pressRatio_eq_linear hγ_ne hM.ne', hru]⟩
  · rintro ⟨hmass, hk_le, hbr⟩
    have hrad_nn : 0 ≤ (γ + 1 / M ^ 2) ^ 2 -
        2 * (γ + 1) * (1 / M ^ 2 + (γ - 1) / 2) * (1 + k) := by
      rw [maxHeatingParam_sub_eq_radicand hγ hM.ne']
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hk_le)
    have hI_sq : heatingDiscriminant γ k M ^ 2 =
        (γ + 1 / M ^ 2) ^ 2 - 2 * (γ + 1) * (1 / M ^ 2 + (γ - 1) / 2) * (1 + k) := by
      rw [heatingDiscriminant_def, Real.sq_sqrt hrad_nn]
    have hpr : sP.p / sM.p = 1 + γ * M ^ 2 * (1 - r) := by
      rcases hbr with ⟨hru, hrp⟩ | ⟨hru, hrp⟩
      · rw [hrp, hru, subsonic_pressRatio_eq_linear hγ_ne hM.ne']
      · rw [hrp, hru, supersonic_pressRatio_eq_linear hγ_ne hM.ne']
    have hmom : sM.rho * sM.u ^ 2 + sM.p = sP.rho * sP.u ^ 2 + sP.p := by
      have hpP_val : sP.p = sM.p + sM.rho * sM.u ^ 2 * (1 - r) := by
        have h1 := (div_eq_iff hpM.ne').mp hpr
        rw [hM_sq] at h1; field_simp [hγ0.ne', hpM.ne'] at h1 ⊢; linarith
      have hρP_val : sP.rho * sP.u ^ 2 = sM.rho * sM.u ^ 2 * r := by
        calc sP.rho * sP.u ^ 2 = (sP.rho * sP.u) * sP.u := by ring
          _ = (sM.rho * sM.u) * sP.u := by rw [← hmass]
          _ = sM.rho * sM.u ^ 2 * r := by dsimp [r]; field_simp [huM]
      linarith
    have hquad : (γ + 1) * r ^ 2 - 2 * (γ + 1 / M ^ 2) * r +
        2 * (1 / M ^ 2 + (γ - 1) / 2) * (1 + k) = 0 := by
      have hcomp : ((γ + 1) * r - (γ + 1 / M ^ 2)) ^ 2 = heatingDiscriminant γ k M ^ 2 := by
        rcases hbr with ⟨hru, _⟩ | ⟨hru, _⟩ <;>
          · rw [hru]; try rw [subsonicHeatVelRatio_def]
            try rw [supersonicHeatVelRatio_def]
            field_simp [hγp.ne', hM.ne']; ring
      rw [hI_sq] at hcomp
      exact (mul_eq_zero.mp (by linarith : (γ + 1) * ((γ + 1) * r ^ 2 -
        2 * (γ + 1 / M ^ 2) * r + 2 * (1 / M ^ 2 + (γ - 1) / 2) * (1 + k)) = 0)).resolve_left
        hγp.ne'
    have hener : (sM.u ^ 2 / 2 + sM.enthalpy γ) * (1 + k) = sP.u ^ 2 / 2 + sP.enthalpy γ := by
      rw [hener_lhs, hener_rhs_of hmass hpr, mul_assoc,
        show (1 / M ^ 2 + (γ - 1) / 2) * (1 + k) =
          -(γ + 1) / 2 * r ^ 2 + (γ + 1 / M ^ 2) * r by linarith]
    exact ⟨huM, huP, hmass, hmom, hener⟩

private lemma mach_sq_of_branch {γ : ℝ} {sM sP : PrimState} (hsM : IsPrimAdmissible γ sM)
    (hsP : IsPrimAdmissible γ sP) (hmass : sM.rho * sM.u = sP.rho * sP.u)
    (huM : sM.u ≠ 0) (huP : sP.u ≠ 0) :
    sP.mach γ ^ 2 = (sP.u / sM.u) * sM.mach γ ^ 2 / (sP.p / sM.p) := by
  have hpM := ((isPrimAdmissible_iff γ sM).mp hsM).2.2.ne'
  have hpP := ((isPrimAdmissible_iff γ sP).mp hsP).2.2.ne'
  have hρM := ((isPrimAdmissible_iff γ sM).mp hsM).2.1.ne'
  have hγ0 := (zero_lt_one.trans ((isPrimAdmissible_iff γ sM).mp hsM).1).ne'
  rw [primState_mach_sq hsM, primState_mach_sq hsP,
    show sP.rho = sM.rho * sM.u / sP.u from (eq_div_iff huP).mpr hmass.symm]
  field_simp [huM, huP, hpM, hpP, hρM, hγ0]

private lemma subsonic_branch_mach_sq {γ k : ℝ} {sM sP : PrimState} (hsM : IsPrimAdmissible γ sM)
    (hsP : IsPrimAdmissible γ sP) (hmass : sM.rho * sM.u = sP.rho * sP.u)
    (huM : sM.u ≠ 0) (huP : sP.u ≠ 0)
    (hu_eq : sP.u / sM.u = subsonicHeatVelRatio γ k (sM.mach γ))
    (hp_eq : sP.p / sM.p = subsonicHeatPressRatio γ k (sM.mach γ)) :
    sP.mach γ ^ 2 = (γ + 1 / sM.mach γ ^ 2 - heatingDiscriminant γ k (sM.mach γ)) /
      (γ + 1 / sM.mach γ ^ 2 + γ * heatingDiscriminant γ k (sM.mach γ)) := by
  have hγ0 := zero_lt_one.trans ((isPrimAdmissible_iff γ sM).mp hsM).1
  have hM0 := (primState_mach_pos hsM huM).ne'
  have hI : 0 ≤ heatingDiscriminant γ k (sM.mach γ) := Real.sqrt_nonneg _
  have hinv : 0 < 1 / sM.mach γ ^ 2 := by positivity
  have hden : γ + 1 / sM.mach γ ^ 2 + γ * heatingDiscriminant γ k (sM.mach γ) ≠ 0 := by
    linarith [mul_nonneg hγ0.le hI]
  rw [mach_sq_of_branch hsM hsP hmass huM huP, hu_eq, hp_eq, subsonicHeatVelRatio_def,
    subsonicHeatPressRatio_def]
  field_simp [show γ + 1 ≠ 0 by linarith, hM0, hden]

private lemma supersonic_branch_mach_sq {γ k : ℝ} {sM sP : PrimState} (hsM : IsPrimAdmissible γ sM)
    (hsP : IsPrimAdmissible γ sP) (hmass : sM.rho * sM.u = sP.rho * sP.u)
    (huM : sM.u ≠ 0) (huP : sP.u ≠ 0)
    (hu_eq : sP.u / sM.u = supersonicHeatVelRatio γ k (sM.mach γ))
    (hp_eq : sP.p / sM.p = supersonicHeatPressRatio γ k (sM.mach γ)) :
    sP.mach γ ^ 2 = (γ + 1 / sM.mach γ ^ 2 + heatingDiscriminant γ k (sM.mach γ)) /
      (γ + 1 / sM.mach γ ^ 2 - γ * heatingDiscriminant γ k (sM.mach γ)) := by
  have hγp : 0 < γ + 1 := by linarith [((isPrimAdmissible_iff γ sM).mp hsM).1]
  have hM0 := (primState_mach_pos hsM huM).ne'
  have hp_pos : 0 < sP.p / sM.p :=
    div_pos ((isPrimAdmissible_iff γ sP).mp hsP).2.2 ((isPrimAdmissible_iff γ sM).mp hsM).2.2
  rw [hp_eq, supersonicHeatPressRatio_def] at hp_pos
  have hden_pos : 0 < γ + 1 / sM.mach γ ^ 2 - γ * heatingDiscriminant γ k (sM.mach γ) :=
    (mul_pos_iff_of_pos_left (div_pos (sq_pos_of_ne_zero hM0) hγp)).mp hp_pos
  rw [mach_sq_of_branch hsM hsP hmass huM huP, hu_eq, hp_eq, supersonicHeatVelRatio_def,
    supersonicHeatPressRatio_def]
  field_simp [hγp.ne', hM0, hden_pos.ne']

private lemma subsonic_mach_le_choking {γ k M : ℝ} (hγ : 1 < γ) (hk : 0 ≤ k) (hM0 : 0 < M)
    (hM1 : M < 1) (hk_le : k ≤ maxHeatingParam γ M) : M ≤ subsonicChokingMach γ k := by
  by_cases hkγ : 1 ≤ k * (γ ^ 2 - 1)
  · exact (le_maxHeatingParam_iff_ge hγ hkγ hM0).mp hk_le
  · push Not at hkγ
    rcases (le_maxHeatingParam_iff_lt hγ hk hkγ hM0).mp hk_le with h1 | h2
    · exact h1
    · linarith [one_le_supersonicChokingMach hγ hk hkγ]

/-- Physical branch selection in the subsonic regime ($M_- < 1$). -/
theorem isPhysicalHeating_subsonic_eq {γ k : ℝ} {sM sP : PrimState} (hk : 0 ≤ k)
    (h : IsPhysicalHeating γ k sM sP) (hsub : sM.mach γ < 1) :
    sP.u / sM.u = subsonicHeatVelRatio γ k (sM.mach γ) ∧
      sP.p / sM.p = subsonicHeatPressRatio γ k (sM.mach γ) ∧
      sP.rho / sM.rho = (subsonicHeatVelRatio γ k (sM.mach γ))⁻¹ ∧ sP.mach γ ≤ 1 ∧
      (sM.mach γ < subsonicChokingMach γ k → sP.mach γ < 1) ∧
      (sM.mach γ = subsonicChokingMach γ k → sP.mach γ = 1) := by
  rcases (isPhysicalHeating_iff γ k sM sP).mp h with ⟨hsM, hsP, hbal, hu, hle_one, _⟩
  rcases (isHeatingBalance_iff γ k sM sP).mp hbal with ⟨huM, huP, _, _, _⟩
  have hγ := ((isPrimAdmissible_iff γ sM).mp hsM).1
  have hγ0 := zero_lt_one.trans hγ
  have hγp : 0 < γ + 1 := by linarith
  have hM0 := primState_mach_pos hsM huM
  have hMP_nn := sP.mach_nonneg γ
  obtain ⟨hmass, _, hbr⟩ := (isHeatingBalance_iff_branches hsM hu).mp hbal
  have hsub_br : sP.u / sM.u = subsonicHeatVelRatio γ k (sM.mach γ) ∧
      sP.p / sM.p = subsonicHeatPressRatio γ k (sM.mach γ) := by
    rcases hbr with hs | hs
    · exact hs
    · have hI0 : heatingDiscriminant γ k (sM.mach γ) = 0 := by
        by_contra hIne
        have hI_pos : 0 < heatingDiscriminant γ k (sM.mach γ) :=
          lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hIne)
        have hMP_sq := supersonic_branch_mach_sq hsM hsP hmass huM huP hs.1 hs.2
        have hp_pos : 0 < sP.p / sM.p :=
          div_pos ((isPrimAdmissible_iff γ sP).mp hsP).2.2
            ((isPrimAdmissible_iff γ sM).mp hsM).2.2
        rw [hs.2, supersonicHeatPressRatio_def] at hp_pos
        have hden_pos : 0 < γ + 1 / sM.mach γ ^ 2 - γ * heatingDiscriminant γ k (sM.mach γ) :=
          (mul_pos_iff_of_pos_left (div_pos (sq_pos_of_ne_zero hM0.ne') hγp)).mp hp_pos
        have hnum_gt : γ + 1 / sM.mach γ ^ 2 - γ * heatingDiscriminant γ k (sM.mach γ) <
            γ + 1 / sM.mach γ ^ 2 + heatingDiscriminant γ k (sM.mach γ) := by
          nlinarith only [hγ0, hI_pos]
        have hsq_gt : 1 < sP.mach γ ^ 2 := by rw [hMP_sq, one_lt_div hden_pos]; exact hnum_gt
        have hsq_le : sP.mach γ ^ 2 ≤ 1 := by
          simpa using (sq_le_sq_nn hMP_nn zero_le_one).mpr (hle_one hsub)
        linarith
      rw [subsonicHeatVelRatio_def, subsonicHeatPressRatio_def]
      rw [supersonicHeatVelRatio_def, supersonicHeatPressRatio_def] at hs
      rw [hI0] at hs ⊢; simpa using hs
  have hρ_eq : sP.rho / sM.rho = (subsonicHeatVelRatio γ k (sM.mach γ))⁻¹ := by
    rw [← hsub_br.1, inv_div, div_eq_div_iff ((isPrimAdmissible_iff γ sM).mp hsM).2.1.ne' huP]
    linarith
  have hMP_sq := subsonic_branch_mach_sq hsM hsP hmass huM huP hsub_br.1 hsub_br.2
  have hinv : 0 < 1 / sM.mach γ ^ 2 := by positivity
  have hI_nn : 0 ≤ heatingDiscriminant γ k (sM.mach γ) := Real.sqrt_nonneg _
  have hden_pos : 0 < γ + 1 / sM.mach γ ^ 2 + γ * heatingDiscriminant γ k (sM.mach γ) := by
    linarith [mul_nonneg hγ0.le hI_nn]
  refine ⟨hsub_br.1, hsub_br.2, hρ_eq, hle_one hsub, ?_, ?_⟩
  · intro hlt
    have hI_pos := heatingDiscriminant_pos_of_lt_subsonicChokingMach hγ hk hM0 hlt
    have hnum_lt : γ + 1 / sM.mach γ ^ 2 - heatingDiscriminant γ k (sM.mach γ) <
        γ + 1 / sM.mach γ ^ 2 + γ * heatingDiscriminant γ k (sM.mach γ) := by
      nlinarith only [hγ0, hI_pos]
    exact (sq_lt_sq_nn hMP_nn zero_le_one).mp
      (by simpa using (by rw [hMP_sq, div_lt_one hden_pos]; exact hnum_lt : sP.mach γ ^ 2 < 1))
  · intro heq
    have hI0 := heatingDiscriminant_eq_zero_of_eq_subsonicChokingMach hγ hk heq
    have heq_sq : sP.mach γ ^ 2 = 1 := by
      rw [hMP_sq, hI0, mul_zero, add_zero, sub_zero, div_self (by positivity)]
    exact (sq_eq_sq₀ hMP_nn zero_le_one).mp (by simpa using heq_sq)

/-- Physical branch selection in the supersonic regime ($M_- > 1$). -/
theorem isPhysicalHeating_supersonic_eq {γ k : ℝ} {sM sP : PrimState} (hk : 0 ≤ k)
    (h : IsPhysicalHeating γ k sM sP) (hsup : 1 < sM.mach γ) :
    sP.u / sM.u = supersonicHeatVelRatio γ k (sM.mach γ) ∧
      sP.p / sM.p = supersonicHeatPressRatio γ k (sM.mach γ) ∧
      sP.rho / sM.rho = (supersonicHeatVelRatio γ k (sM.mach γ))⁻¹ ∧ 1 ≤ sP.mach γ ∧
      (supersonicChokingMach γ k < sM.mach γ → 1 < sP.mach γ) ∧
      (sM.mach γ = supersonicChokingMach γ k → sP.mach γ = 1) := by
  rcases (isPhysicalHeating_iff γ k sM sP).mp h with ⟨hsM, hsP, hbal, hu, _, hge_one⟩
  rcases (isHeatingBalance_iff γ k sM sP).mp hbal with ⟨huM, huP, _, _, _⟩
  have hγ := ((isPrimAdmissible_iff γ sM).mp hsM).1
  have hγ0 := zero_lt_one.trans hγ
  have hγp : 0 < γ + 1 := by linarith
  have hM0 := zero_lt_one.trans hsup
  have hMP_nn := sP.mach_nonneg γ
  obtain ⟨hmass, hk_le, hbr⟩ := (isHeatingBalance_iff_branches hsM hu).mp hbal
  have hkγ : k * (γ ^ 2 - 1) < 1 := by
    by_contra hge; push Not at hge
    linarith [(le_maxHeatingParam_iff_ge hγ hge hM0).mp hk_le, subsonicChokingMach_le_one hγ hk]
  have hinv : 0 < 1 / sM.mach γ ^ 2 := by positivity
  have hsup_br : sP.u / sM.u = supersonicHeatVelRatio γ k (sM.mach γ) ∧
      sP.p / sM.p = supersonicHeatPressRatio γ k (sM.mach γ) := by
    rcases hbr with hs | hs
    · have hI0 : heatingDiscriminant γ k (sM.mach γ) = 0 := by
        by_contra hIne
        have hI_pos : 0 < heatingDiscriminant γ k (sM.mach γ) :=
          lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hIne)
        have hMP_sq := subsonic_branch_mach_sq hsM hsP hmass huM huP hs.1 hs.2
        have hden_pos : 0 < γ + 1 / sM.mach γ ^ 2 + γ * heatingDiscriminant γ k (sM.mach γ) := by
          linarith [mul_nonneg hγ0.le hI_pos.le]
        have hnum_lt : γ + 1 / sM.mach γ ^ 2 - heatingDiscriminant γ k (sM.mach γ) <
            γ + 1 / sM.mach γ ^ 2 + γ * heatingDiscriminant γ k (sM.mach γ) := by
          nlinarith only [hγ0, hI_pos]
        have hsq_lt : sP.mach γ ^ 2 < 1 := by rw [hMP_sq, div_lt_one hden_pos]; exact hnum_lt
        linarith [one_le_pow₀ (n := 2) (hge_one hsup)]
      rw [supersonicHeatVelRatio_def, supersonicHeatPressRatio_def]
      rw [subsonicHeatVelRatio_def, subsonicHeatPressRatio_def] at hs
      rw [hI0] at hs ⊢; simpa using hs
    · exact hs
  have hρ_eq : sP.rho / sM.rho = (supersonicHeatVelRatio γ k (sM.mach γ))⁻¹ := by
    rw [← hsup_br.1, inv_div, div_eq_div_iff ((isPrimAdmissible_iff γ sM).mp hsM).2.1.ne' huP]
    linarith
  have hMP_sq := supersonic_branch_mach_sq hsM hsP hmass huM huP hsup_br.1 hsup_br.2
  have hp_pos : 0 < sP.p / sM.p :=
    div_pos ((isPrimAdmissible_iff γ sP).mp hsP).2.2 ((isPrimAdmissible_iff γ sM).mp hsM).2.2
  rw [hsup_br.2, supersonicHeatPressRatio_def] at hp_pos
  have hden_pos : 0 < γ + 1 / sM.mach γ ^ 2 - γ * heatingDiscriminant γ k (sM.mach γ) :=
    (mul_pos_iff_of_pos_left (div_pos (sq_pos_of_ne_zero hM0.ne') hγp)).mp hp_pos
  refine ⟨hsup_br.1, hsup_br.2, hρ_eq, hge_one hsup, ?_, ?_⟩
  · intro hgt
    have hI_pos := heatingDiscriminant_pos_of_supersonicChokingMach_lt hγ hk hkγ hgt
    have hnum_gt : γ + 1 / sM.mach γ ^ 2 - γ * heatingDiscriminant γ k (sM.mach γ) <
        γ + 1 / sM.mach γ ^ 2 + heatingDiscriminant γ k (sM.mach γ) := by
      nlinarith only [hγ0, hI_pos]
    exact (sq_lt_sq_nn zero_le_one hMP_nn).mp
      (by simpa using (by rw [hMP_sq, one_lt_div hden_pos]; exact hnum_gt : 1 < sP.mach γ ^ 2))
  · intro heq
    have hI0 := heatingDiscriminant_eq_zero_of_eq_supersonicChokingMach hγ hk hkγ heq
    have heq_sq : sP.mach γ ^ 2 = 1 := by
      rw [hMP_sq, hI0, mul_zero, sub_zero, add_zero, div_self (by positivity)]
    exact (sq_eq_sq₀ hMP_nn zero_le_one).mp (by simpa using heq_sq)

private lemma primState_eq_of_ratios_eq {sM sP₁ sP₂ : PrimState}
    (hρM : sM.rho ≠ 0) (huM : sM.u ≠ 0) (hpM : sM.p ≠ 0)
    (hρ : sP₁.rho / sM.rho = sP₂.rho / sM.rho)
    (hu : sP₁.u / sM.u = sP₂.u / sM.u) (hp : sP₁.p / sM.p = sP₂.p / sM.p) : sP₁ = sP₂ := by
  ext
  · exact mul_right_cancel₀ hρM ((div_eq_div_iff hρM hρM).mp hρ)
  · exact mul_right_cancel₀ huM ((div_eq_div_iff huM huM).mp hu)
  · exact mul_right_cancel₀ hpM ((div_eq_div_iff hpM hpM).mp hp)

/-- Uniqueness of the physical heating downstream state `sP` determined by `sM` and `k ≥ 0`. -/
theorem isPhysicalHeating_unique {γ k : ℝ} {sM sP₁ sP₂ : PrimState} (hk : 0 ≤ k)
    (h₁ : IsPhysicalHeating γ k sM sP₁) (h₂ : IsPhysicalHeating γ k sM sP₂) : sP₁ = sP₂ := by
  rcases (isPhysicalHeating_iff γ k sM sP₁).mp h₁ with ⟨hsM, _, hbal₁, _⟩
  rcases (isPrimAdmissible_iff γ sM).mp hsM with ⟨hγ, hρM, hpM⟩
  have huM := ((isHeatingBalance_iff γ k sM sP₁).mp hbal₁).1
  rcases lt_trichotomy (sM.mach γ) 1 with hsub | hsonic | hsup
  · have e₁ := isPhysicalHeating_subsonic_eq hk h₁ hsub
    have e₂ := isPhysicalHeating_subsonic_eq hk h₂ hsub
    exact primState_eq_of_ratios_eq hρM.ne' huM hpM.ne'
      (e₁.2.2.1.trans e₂.2.2.1.symm) (e₁.1.trans e₂.1.symm) (e₁.2.1.trans e₂.2.1.symm)
  · have hbr1 : ∀ {sP : PrimState}, IsPhysicalHeating γ k sM sP → sP = sM := fun {sP} h ↦ by
      rcases (isPhysicalHeating_iff γ k sM sP).mp h with ⟨_, _, hbal, hu, _⟩
      obtain ⟨hmass, hk_le, hbr⟩ := (isHeatingBalance_iff_branches hsM hu).mp hbal
      have hk0 : k = 0 := by rw [hsonic, maxHeatingParam_one] at hk_le; exact le_antisymm hk_le hk
      have hI0 : heatingDiscriminant γ k (sM.mach γ) = 0 := by
        rw [hk0, hsonic, heatingDiscriminant_zero_heating]; norm_num
      have hγp : γ + 1 ≠ 0 := by linarith
      have hu_eq : sP.u / sM.u = 1 := by
        rcases hbr with ⟨hru, _⟩ | ⟨hru, _⟩ <;>
          [rw [hru, subsonicHeatVelRatio_def, hI0, hsonic];
           rw [hru, supersonicHeatVelRatio_def, hI0, hsonic]] <;> field_simp [hγp] <;> ring
      have hp_eq : sP.p / sM.p = 1 := by
        rcases hbr with ⟨_, hrp⟩ | ⟨_, hrp⟩ <;>
          [rw [hrp, subsonicHeatPressRatio_def, hI0, hsonic];
           rw [hrp, supersonicHeatPressRatio_def, hI0, hsonic]] <;> field_simp [hγp] <;> ring
      have hu_id := (div_eq_one_iff_eq huM).mp hu_eq
      rw [hu_id] at hmass
      exact PrimState.ext (mul_right_cancel₀ huM hmass.symm) hu_id
        ((div_eq_one_iff_eq hpM.ne').mp hp_eq)
    exact (hbr1 h₁).trans (hbr1 h₂).symm
  · have e₁ := isPhysicalHeating_supersonic_eq hk h₁ hsup
    have e₂ := isPhysicalHeating_supersonic_eq hk h₂ hsup
    exact primState_eq_of_ratios_eq hρM.ne' huM hpM.ne'
      (e₁.2.2.1.trans e₂.2.2.1.symm) (e₁.1.trans e₂.1.symm) (e₁.2.1.trans e₂.2.1.symm)

/-- On $(0, M_*(\gamma, k)]$ for $\gamma > 1$ and $k > 0$, $\phi_{\gamma, k}(M) > 1$. -/
theorem one_lt_subsonicHeatVelRatio {γ k M : ℝ} (hγ : 1 < γ) (hk : 0 < k) (hM0 : 0 < M)
    (hM : M ≤ subsonicChokingMach γ k) : 1 < subsonicHeatVelRatio γ k M := by
  have hγp : 0 < γ + 1 := by linarith
  have hM_lt1 := lt_of_le_of_lt hM (subsonicChokingMach_lt_one hγ hk)
  have hle : k ≤ maxHeatingParam γ M := by
    by_cases hkγ : 1 ≤ k * (γ ^ 2 - 1)
    · exact (le_maxHeatingParam_iff_ge hγ hkγ hM0).mpr hM
    · push Not at hkγ; exact (le_maxHeatingParam_iff_lt hγ hk.le hkγ hM0).mpr (Or.inl hM)
  have h1M : 1 < 1 / M ^ 2 := (one_lt_div (sq_pos_of_pos hM0)).mpr
    (by simpa using (sq_lt_sq_nn hM0.le zero_le_one).mpr hM_lt1)
  have hI_lt : heatingDiscriminant γ k M < 1 / M ^ 2 - 1 := by
    have hlt := heatingDiscriminant_lt_abs_inv_sq_sub_one hγ hk hM0.ne' hle
    rwa [abs_of_pos (sub_pos.mpr h1M)] at hlt
  rw [subsonicHeatVelRatio_def, lt_div_iff₀ hγp]; linarith

/-- On $(0, M_*(\gamma, k)]$ for $\gamma > 1$ and $k > 0$, $\psi_{\gamma, k}(M) < 1$. -/
theorem subsonicHeatPressRatio_lt_one {γ k M : ℝ} (hγ : 1 < γ) (hk : 0 < k) (hM0 : 0 < M)
    (hM : M ≤ subsonicChokingMach γ k) : subsonicHeatPressRatio γ k M < 1 := by
  have hγ0 := zero_lt_one.trans hγ
  have hlt := one_lt_subsonicHeatVelRatio hγ hk hM0 hM
  rw [subsonic_pressRatio_eq_linear (by linarith) hM0.ne']
  linarith [mul_neg_of_pos_of_neg (mul_pos hγ0 (sq_pos_of_pos hM0)) (sub_neg.mpr hlt)]

/-- Positivity of $\phi_{\gamma, k}(M)$ on $(0, M_*(\gamma, k)]$ for $\gamma > 1$, $k \ge 0$. -/
theorem subsonicHeatVelRatio_pos {γ k M : ℝ} (hγ : 1 < γ) (hk : 0 ≤ k) (hM0 : 0 < M)
    (hM : M ≤ subsonicChokingMach γ k) : 0 < subsonicHeatVelRatio γ k M := by
  rcases eq_or_lt_of_le hk with rfl | hk_pos
  · have hM1 : M ≤ 1 := by rwa [subsonicChokingMach_zero] at hM
    have h1M : 1 ≤ 1 / M ^ 2 := (one_le_div (sq_pos_of_pos hM0)).mpr
      (by simpa using (sq_le_sq_nn hM0.le zero_le_one).mpr hM1)
    rw [subsonicHeatVelRatio_def, heatingDiscriminant_zero_heating,
      abs_of_nonneg (sub_nonneg.mpr h1M)]
    have hγp : 0 < γ + 1 := by linarith
    rw [show (γ + 1 / M ^ 2 - (1 / M ^ 2 - 1)) / (γ + 1) = 1 by field_simp [hγp.ne']; ring]
    exact zero_lt_one
  · exact zero_lt_one.trans (one_lt_subsonicHeatVelRatio hγ hk_pos hM0 hM)

/-- Positivity of $\psi_{\gamma, k}(M)$ for $\gamma > 1$ and $M > 0$. -/
theorem subsonicHeatPressRatio_pos {γ k M : ℝ} (hγ : 1 < γ) (hM0 : 0 < M) :
    0 < subsonicHeatPressRatio γ k M := by
  have hγ0 := zero_lt_one.trans hγ
  have hγp : 0 < γ + 1 := by linarith
  have hI : 0 ≤ heatingDiscriminant γ k M := Real.sqrt_nonneg _
  have hM2 : 0 < 1 / M ^ 2 := by positivity
  rw [subsonicHeatPressRatio_def]
  exact mul_pos (div_pos (sq_pos_of_pos hM0) hγp) (by linarith [mul_nonneg hγ0.le hI])

private lemma continuousOn_inv_sq_Ioc (γ k : ℝ) :
    ContinuousOn (fun M : ℝ ↦ 1 / M ^ 2) (Set.Ioc 0 (subsonicChokingMach γ k)) :=
  continuousOn_const.div (continuousOn_pow 2) fun _ hM ↦ pow_ne_zero 2 hM.1.ne'

private lemma continuousOn_heatingDiscriminant (γ k : ℝ) :
    ContinuousOn (heatingDiscriminant γ k) (Set.Ioc 0 (subsonicChokingMach γ k)) := by
  have hinv := continuousOn_inv_sq_Ioc γ k
  change ContinuousOn (fun M ↦ Real.sqrt
      ((γ + 1 / M ^ 2) ^ 2 - 2 * (γ + 1) * (1 / M ^ 2 + (γ - 1) / 2) * (1 + k))) _
  exact ContinuousOn.sqrt (((continuousOn_const.add hinv).pow 2).sub
    ((continuousOn_const.mul (hinv.add continuousOn_const)).mul continuousOn_const))

/-- Continuity of $\phi_{\gamma, k}$ on $(0, M_*(\gamma, k)]$. -/
theorem continuousOn_subsonicHeatVelRatio (γ k : ℝ) :
    ContinuousOn (subsonicHeatVelRatio γ k) (Set.Ioc 0 (subsonicChokingMach γ k)) := by
  change ContinuousOn (fun M ↦ (γ + 1 / M ^ 2 - heatingDiscriminant γ k M) / (γ + 1)) _
  exact ((continuousOn_const.add (continuousOn_inv_sq_Ioc γ k)).sub
    (continuousOn_heatingDiscriminant γ k)).div_const (γ + 1)

/-- Continuity of $\psi_{\gamma, k}$ on $(0, M_*(\gamma, k)]$. -/
theorem continuousOn_subsonicHeatPressRatio (γ k : ℝ) :
    ContinuousOn (subsonicHeatPressRatio γ k) (Set.Ioc 0 (subsonicChokingMach γ k)) := by
  change ContinuousOn (fun M ↦ M ^ 2 / (γ + 1) *
    (γ + 1 / M ^ 2 + γ * heatingDiscriminant γ k M)) _
  exact ((continuousOn_pow 2).div_const (γ + 1)).mul
    ((continuousOn_const.add (continuousOn_inv_sq_Ioc γ k)).add
      (continuousOn_const.mul (continuousOn_heatingDiscriminant γ k)))

/-- Physical trends in the subsonic heating regime ($M_- < 1$, $u_- > 0$, $k > 0$):
$u_+ > u_-$, $p_+ < p_-$, $\rho_+ < \rho_-$, and $M_+ > M_-$. -/
theorem isPhysicalHeating_subsonic_trends {γ k : ℝ} {sM sP : PrimState} (hk : 0 < k)
    (hu : 0 < sM.u) (h : IsPhysicalHeating γ k sM sP) (hsub : sM.mach γ < 1) :
    sM.u < sP.u ∧ sP.p < sM.p ∧ sP.rho < sM.rho ∧ sM.mach γ < sP.mach γ := by
  rcases (isPhysicalHeating_iff γ k sM sP).mp h with ⟨hsM, hsP, hbal, hu_mul, _⟩
  rcases (isPrimAdmissible_iff γ sM).mp hsM with ⟨hγ, _, hpM⟩
  rcases (isPrimAdmissible_iff γ sP).mp hsP with ⟨_, hρP, _⟩
  have heq := isPhysicalHeating_subsonic_eq hk.le h hsub
  have hmass := ((isHeatingBalance_iff γ k sM sP).mp hbal).2.2.1
  have huP := ((isHeatingBalance_iff γ k sM sP).mp hbal).2.1
  have hk_le := ((isHeatingBalance_iff_branches hsM hu_mul).mp hbal).2.1
  have hM0 := primState_mach_pos hsM hu.ne'
  have hM_le := subsonic_mach_le_choking hγ hk.le hM0 hsub hk_le
  have hu_lt := (one_lt_div hu).mp (heq.1 ▸ one_lt_subsonicHeatVelRatio hγ hk hM0 hM_le)
  have hp_lt := (div_lt_one hpM).mp (heq.2.1 ▸ subsonicHeatPressRatio_lt_one hγ hk hM0 hM_le)
  have hρ_lt := lt_of_mul_lt_mul_right
    ((mul_lt_mul_of_pos_left hu_lt hρP).trans_eq hmass.symm) hu.le
  have hM_lt : sM.mach γ < sP.mach γ := by
    have h1M : 1 < 1 / sM.mach γ ^ 2 := (one_lt_div (sq_pos_of_pos hM0)).mpr
      (by simpa using (sq_lt_sq_nn hM0.le zero_le_one).mpr hsub)
    have hI_lt : heatingDiscriminant γ k (sM.mach γ) < 1 / sM.mach γ ^ 2 - 1 := by
      have hlt := heatingDiscriminant_lt_abs_inv_sq_sub_one hγ hk hM0.ne' hk_le
      rwa [abs_of_pos (sub_pos.mpr h1M)] at hlt
    have hγ0 := zero_lt_one.trans hγ
    have hMP_sq := subsonic_branch_mach_sq hsM hsP hmass hu.ne' huP heq.1 heq.2.1
    have hinv : 0 < 1 / sM.mach γ ^ 2 := by positivity
    have hI_nn : 0 ≤ heatingDiscriminant γ k (sM.mach γ) := Real.sqrt_nonneg _
    have hden_pos : 0 < γ + 1 / sM.mach γ ^ 2 + γ * heatingDiscriminant γ k (sM.mach γ) := by
      linarith [mul_nonneg hγ0.le hI_nn]
    have h2 : γ + 1 / sM.mach γ ^ 2 + γ * (1 / sM.mach γ ^ 2 - 1) =
        (γ + 1) / sM.mach γ ^ 2 := by field_simp [hM0.ne']; ring
    have h1 : γ + 1 / sM.mach γ ^ 2 + γ * heatingDiscriminant γ k (sM.mach γ) <
        (γ + 1) / sM.mach γ ^ 2 := by nlinarith only [hγ0, hI_lt, h2]
    have hden_lt : sM.mach γ ^ 2 *
        (γ + 1 / sM.mach γ ^ 2 + γ * heatingDiscriminant γ k (sM.mach γ)) < γ + 1 :=
      (mul_lt_mul_of_pos_left h1 (sq_pos_of_pos hM0)).trans_eq
        (show sM.mach γ ^ 2 * ((γ + 1) / sM.mach γ ^ 2) = γ + 1 by field_simp [hM0.ne'])
    exact (sq_lt_sq_nn hM0.le (sP.mach_nonneg γ)).mp
      (by rw [hMP_sq, lt_div_iff₀ hden_pos]; linarith)
  exact ⟨hu_lt, hp_lt, hρ_lt, hM_lt⟩

/-- Physical trends in the supersonic heating regime ($M_- > 1$, $u_- > 0$, $k > 0$):
$u_+ < u_-$, $p_+ > p_-$, $\rho_+ > \rho_-$, and $M_+ < M_-$. -/
theorem isPhysicalHeating_supersonic_trends {γ k : ℝ} {sM sP : PrimState} (hk : 0 < k)
    (hu : 0 < sM.u) (h : IsPhysicalHeating γ k sM sP) (hsup : 1 < sM.mach γ) :
    sP.u < sM.u ∧ sM.p < sP.p ∧ sM.rho < sP.rho ∧ sP.mach γ < sM.mach γ := by
  rcases (isPhysicalHeating_iff γ k sM sP).mp h with ⟨hsM, hsP, hbal, hu_mul, _⟩
  rcases (isPrimAdmissible_iff γ sM).mp hsM with ⟨hγ, hρM, hpM⟩
  have heq := isPhysicalHeating_supersonic_eq hk.le h hsup
  have hmass := ((isHeatingBalance_iff γ k sM sP).mp hbal).2.2.1
  have huP := ((isHeatingBalance_iff γ k sM sP).mp hbal).2.1
  have hk_le := ((isHeatingBalance_iff_branches hsM hu_mul).mp hbal).2.1
  have hM0 := zero_lt_one.trans hsup
  have hγ0 := zero_lt_one.trans hγ
  have hγp : 0 < γ + 1 := by linarith
  have hI_lt : heatingDiscriminant γ k (sM.mach γ) < 1 - 1 / sM.mach γ ^ 2 := by
    have h1M := (div_lt_one (sq_pos_of_pos hM0)).mpr (one_lt_pow₀ hsup two_ne_zero)
    have hlt := heatingDiscriminant_lt_abs_inv_sq_sub_one hγ hk hM0.ne' hk_le
    rwa [abs_of_neg (sub_neg.mpr h1M), neg_sub] at hlt
  have hphi_lt : supersonicHeatVelRatio γ k (sM.mach γ) < 1 := by
    rw [supersonicHeatVelRatio_def, div_lt_iff₀ hγp]; linarith
  have hpsi_gt : 1 < supersonicHeatPressRatio γ k (sM.mach γ) := by
    rw [supersonic_pressRatio_eq_linear (by linarith) hM0.ne']
    linarith [mul_pos (mul_pos hγ0 (sq_pos_of_pos hM0)) (sub_pos.mpr hphi_lt)]
  have hu_lt := (div_lt_one hu).mp (heq.1 ▸ hphi_lt)
  have hp_lt := (one_lt_div hpM).mp (heq.2.1 ▸ hpsi_gt)
  have hρ_lt := lt_of_mul_lt_mul_right ((mul_lt_mul_of_pos_left hu_lt hρM).trans_eq hmass)
    ((mul_pos_iff_of_pos_left hu).mp hu_mul).le
  have hM_lt : sP.mach γ < sM.mach γ := by
    have hMP_sq := supersonic_branch_mach_sq hsM hsP hmass hu.ne' huP heq.1 heq.2.1
    have h1 : γ + 1 / sM.mach γ ^ 2 - γ * (1 - 1 / sM.mach γ ^ 2) =
        (γ + 1) / sM.mach γ ^ 2 := by field_simp [hM0.ne']; ring
    have hden_gt : (γ + 1) / sM.mach γ ^ 2 <
        γ + 1 / sM.mach γ ^ 2 - γ * heatingDiscriminant γ k (sM.mach γ) := by
      nlinarith only [hγ0, hI_lt, h1]
    have hden_pos := lt_trans (div_pos hγp (sq_pos_of_pos hM0)) hden_gt
    have hlt_lhs := (by field_simp [hM0.ne'] :
      γ + 1 = sM.mach γ ^ 2 * ((γ + 1) / sM.mach γ ^ 2)).trans_lt
      (mul_lt_mul_of_pos_left hden_gt (sq_pos_of_pos hM0))
    exact (sq_lt_sq_nn (sP.mach_nonneg γ) hM0.le).mp
      (by rw [hMP_sq, div_lt_iff₀ hden_pos]; linarith)
  exact ⟨hu_lt, hp_lt, hρ_lt, hM_lt⟩

end BranchAndTrends

/-! ### 5. Derivatives and Strict Monotonicity of Subsonic Heating Ratios -/

section Derivatives

private lemma hasDerivAt_inv_sq {M : ℝ} (hM : M ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ 1 / t ^ 2) (-2 / M ^ 3) M := by
  have hfun : (fun t : ℝ ↦ 1 / t ^ 2) = (fun t : ℝ ↦ t ^ 2)⁻¹ := by ext t; simp
  rw [hfun]
  refine ((hasDerivAt_pow 2 M).inv (pow_ne_zero 2 hM)).congr_deriv ?_
  push_cast; field_simp [hM]

private lemma subsonic_discriminant_lt_linear {γ k M : ℝ} (hγ : 1 < γ) (hk : 0 < k)
    (hM : M ∈ Set.Ioo 0 (subsonicChokingMach γ k)) :
    M ^ 2 * heatingDiscriminant γ k M < 1 - (1 + k * (γ + 1)) * M ^ 2 := by
  have hM0 := hM.1
  have hγp : 0 < γ + 1 := by linarith
  have hI_pos := heatingDiscriminant_pos_of_lt_subsonicChokingMach hγ hk.le hM0 hM.2
  set B₂ := 1 + k * (γ + 1); set D₂ := (γ + 1) * Real.sqrt (k * (k + 1))
  have hD₂ : 0 < D₂ := by positivity
  have hBD := subsonicChokingMach_denom_pos hγ hk.le
  have hM_sq_lt : M ^ 2 < 1 / (B₂ + D₂) := by
    rw [← subsonicChokingMach_sq hγ hk.le]
    exact (sq_lt_sq_nn hM0.le (subsonicChokingMach_pos hγ hk.le).le).mpr hM.2
  have hB₂_lt : 0 < 1 - B₂ * M ^ 2 := by
    have h1 := mul_lt_mul_of_pos_right (by linarith : B₂ < B₂ + D₂) (sq_pos_of_pos hM0)
    have h2 : (B₂ + D₂) * M ^ 2 < 1 := (lt_div_iff₀' hBD).mp hM_sq_lt
    linarith
  have hk_lt : k < maxHeatingParam γ M := by
    by_cases hkγ : 1 ≤ k * (γ ^ 2 - 1)
    · exact (lt_maxHeatingParam_iff_ge hγ hkγ hM0).mpr hM.2
    · push Not at hkγ; exact (lt_maxHeatingParam_iff_lt hγ hk.le hkγ hM0).mpr (Or.inl hM.2)
  have hsq_eq := heatingDiscriminant_sq_mul_mach_pow_four hγ hk.le hM0.ne' hk_lt.le
  have hlt_sq : (M ^ 2 * heatingDiscriminant γ k M) ^ 2 < (1 - B₂ * M ^ 2) ^ 2 := by
    rw [show (M ^ 2 * heatingDiscriminant γ k M) ^ 2 =
      heatingDiscriminant γ k M ^ 2 * M ^ 4 by ring, hsq_eq]
    have hexp : (1 - (B₂ + D₂) * M ^ 2) * (1 - (B₂ - D₂) * M ^ 2) =
        (1 - B₂ * M ^ 2) ^ 2 - D₂ ^ 2 * M ^ 4 := by ring
    have hpos := mul_pos (sq_pos_of_pos hD₂) (pow_pos hM0 4)
    rw [hexp]; linarith
  exact (sq_lt_sq_nn (mul_pos (sq_pos_of_pos hM0) hI_pos).le hB₂_lt.le).mp hlt_sq

private lemma hasDerivAt_heatingDiscriminant {γ k M : ℝ} (hγ : 1 < γ) (hk : 0 ≤ k)
    (hM : M ∈ Set.Ioo 0 (subsonicChokingMach γ k)) :
    HasDerivAt (heatingDiscriminant γ k)
      (2 * ((1 + k * (γ + 1)) * M ^ 2 - 1) / (M ^ 5 * heatingDiscriminant γ k M)) M := by
  have hM0 := hM.1
  have hI_pos := heatingDiscriminant_pos_of_lt_subsonicChokingMach hγ hk hM0 hM.2
  let f : ℝ → ℝ := fun t ↦
    (γ + 1 / t ^ 2) ^ 2 - 2 * (γ + 1) * (1 / t ^ 2 + (γ - 1) / 2) * (1 + k)
  have hinv := hasDerivAt_inv_sq hM0.ne'
  have h1 : HasDerivAt (fun t : ℝ ↦ (γ + 1 / t ^ 2) ^ 2)
      (2 * (γ + 1 / M ^ 2) * (-2 / M ^ 3)) M := by
    refine ((hinv.const_add γ).pow 2).congr_deriv ?_; push_cast; field_simp [hM0.ne']
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * (γ + 1) * (1 / t ^ 2 + (γ - 1) / 2) * (1 + k))
      (2 * (γ + 1) * (-2 / M ^ 3) * (1 + k)) M := by
    simpa using ((hinv.add_const ((γ - 1) / 2)).const_mul (2 * (γ + 1))).mul_const (1 + k)
  have hf_deriv : HasDerivAt f
      (2 * (γ + 1 / M ^ 2) * (-2 / M ^ 3) - 2 * (γ + 1) * (-2 / M ^ 3) * (1 + k)) M :=
    h1.sub h2
  have hf_ne : f M ≠ 0 := fun h0 ↦ by
    have : heatingDiscriminant γ k M = 0 := by
      rw [heatingDiscriminant_def]; simp [f] at h0; simp [h0]
    linarith
  have hsqrt_eq : Real.sqrt (f M) = heatingDiscriminant γ k M := by rw [heatingDiscriminant_def]
  change HasDerivAt (fun t ↦ Real.sqrt (f t)) _ M
  refine (hf_deriv.sqrt hf_ne).congr_deriv ?_
  rw [hsqrt_eq]; field_simp [hM0.ne', hI_pos.ne']; ring

/-- Exact derivative of the weak subsonic heating velocity ratio $\phi_{\gamma, k}$ on
$(0, M_*(\gamma, k))$. -/
theorem hasDerivAt_subsonicHeatVelRatio {γ k M : ℝ} (hγ : 1 < γ) (hk : 0 ≤ k)
    (hM : M ∈ Set.Ioo 0 (subsonicChokingMach γ k)) :
    HasDerivAt (subsonicHeatVelRatio γ k)
      (2 * (1 - (1 + k * (γ + 1)) * M ^ 2 - M ^ 2 * heatingDiscriminant γ k M) /
        ((γ + 1) * M ^ 5 * heatingDiscriminant γ k M)) M := by
  have hM0 := hM.1
  have hγp : 0 < γ + 1 := by linarith
  have hI_pos := heatingDiscriminant_pos_of_lt_subsonicChokingMach hγ hk hM0 hM.2
  change HasDerivAt (fun t ↦ (γ + 1 / t ^ 2 - heatingDiscriminant γ k t) / (γ + 1)) _ M
  refine ((((hasDerivAt_inv_sq hM0.ne').const_add γ).sub
    (hasDerivAt_heatingDiscriminant hγ hk hM)).div_const (γ + 1)).congr_deriv ?_
  field_simp [hγp.ne', hM0.ne', hI_pos.ne']; ring

/-- Positivity of $\phi_{\gamma, k}'(M)$ on $(0, M_*(\gamma, k))$ for $\gamma > 1$ and $k > 0$. -/
theorem deriv_subsonicHeatVelRatio_pos {γ k M : ℝ} (hγ : 1 < γ) (hk : 0 < k)
    (hM : M ∈ Set.Ioo 0 (subsonicChokingMach γ k)) :
    0 < deriv (subsonicHeatVelRatio γ k) M := by
  have hM0 := hM.1
  have hγp : 0 < γ + 1 := by linarith
  have hI_pos := heatingDiscriminant_pos_of_lt_subsonicChokingMach hγ hk.le hM0 hM.2
  rw [(hasDerivAt_subsonicHeatVelRatio hγ hk.le hM).deriv]
  exact div_pos (mul_pos two_pos (sub_pos.mpr (subsonic_discriminant_lt_linear hγ hk hM)))
    (by positivity)

/-- Strict monotonicity of the weak subsonic heating velocity ratio $\phi_{\gamma, k}$ on
$(0, M_*(\gamma, k))$ for $\gamma > 1$ and $k > 0$. -/
theorem strictMonoOn_subsonicHeatVelRatio {γ k : ℝ} (hγ : 1 < γ) (hk : 0 < k) :
    StrictMonoOn (subsonicHeatVelRatio γ k) (Set.Ioo 0 (subsonicChokingMach γ k)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (subsonicChokingMach γ k))
    ((continuousOn_subsonicHeatVelRatio γ k).mono Set.Ioo_subset_Ioc_self) ?_
  intro M hM; rw [isOpen_Ioo.interior_eq] at hM
  exact deriv_subsonicHeatVelRatio_pos hγ hk hM

/-- Exact derivative of the weak subsonic heating pressure ratio $\psi_{\gamma, k}$ on
$(0, M_*(\gamma, k))$. -/
theorem hasDerivAt_subsonicHeatPressRatio {γ k M : ℝ} (hγ : 1 < γ) (hk : 0 ≤ k)
    (hM : M ∈ Set.Ioo 0 (subsonicChokingMach γ k)) :
    HasDerivAt (subsonicHeatPressRatio γ k)
      (2 * γ * (M ^ 2 * heatingDiscriminant γ k M +
          (1 - k * (γ ^ 2 - 1)) * M ^ 2 - (1 + k * (γ + 1))) /
        ((γ + 1) * M * heatingDiscriminant γ k M)) M := by
  have hM0 := hM.1
  have hγp : 0 < γ + 1 := by linarith
  have hI_pos := heatingDiscriminant_pos_of_lt_subsonicChokingMach hγ hk hM0 hM.2
  have hM2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * M) M := by simpa using hasDerivAt_pow 2 M
  have hsum : HasDerivAt (fun t ↦ γ + 1 / t ^ 2 + γ * heatingDiscriminant γ k t)
      (-2 / M ^ 3 + γ * (2 * ((1 + k * (γ + 1)) * M ^ 2 - 1) /
        (M ^ 5 * heatingDiscriminant γ k M))) M :=
    ((hasDerivAt_inv_sq hM0.ne').const_add γ).add
      ((hasDerivAt_heatingDiscriminant hγ hk hM).const_mul γ)
  change HasDerivAt (fun t ↦ t ^ 2 / (γ + 1) *
    (γ + 1 / t ^ 2 + γ * heatingDiscriminant γ k t)) _ M
  refine ((hM2.div_const (γ + 1)).mul hsum).congr_deriv ?_
  have hrad_nn : 0 ≤ (γ + 1 / M ^ 2) ^ 2 -
      2 * (γ + 1) * (1 / M ^ 2 + (γ - 1) / 2) * (1 + k) := by
    by_contra! hneg
    have : heatingDiscriminant γ k M = 0 := by
      rw [heatingDiscriminant_def, Real.sqrt_eq_zero_of_nonpos hneg.le]
    linarith
  have hI_sq : heatingDiscriminant γ k M ^ 2 * M ^ 4 =
      (1 - k * (γ ^ 2 - 1)) * M ^ 4 - 2 * (1 + k * (γ + 1)) * M ^ 2 + 1 := by
    rw [heatingDiscriminant_def, Real.sq_sqrt hrad_nn]; field_simp [hM0.ne']; ring
  field_simp [hγp.ne', hM0.ne', hI_pos.ne']
  rw [← sub_eq_zero]
  calc M ^ 2 * heatingDiscriminant γ k M *
        (M ^ 2 * γ + 1 + M ^ 2 * γ * heatingDiscriminant γ k M) +
        (-(M ^ 2 * heatingDiscriminant γ k M) + γ * (M ^ 2 * (1 + (γ + 1) * k) - 1)) -
      M ^ 2 * γ * (M ^ 2 * (heatingDiscriminant γ k M + (1 - k * (γ ^ 2 - 1))) -
        (1 + (γ + 1) * k))
      = γ * (heatingDiscriminant γ k M ^ 2 * M ^ 4 -
          ((1 - k * (γ ^ 2 - 1)) * M ^ 4 - 2 * (1 + k * (γ + 1)) * M ^ 2 + 1)) := by ring
    _ = 0 := by rw [hI_sq, sub_self, mul_zero]

/-- Negativity of $\psi_{\gamma, k}'(M)$ on $(0, M_*(\gamma, k))$ for $\gamma > 1$ and $k > 0$. -/
theorem deriv_subsonicHeatPressRatio_neg {γ k M : ℝ} (hγ : 1 < γ) (hk : 0 < k)
    (hM : M ∈ Set.Ioo 0 (subsonicChokingMach γ k)) :
    deriv (subsonicHeatPressRatio γ k) M < 0 := by
  have hM0 := hM.1
  have hγ0 := zero_lt_one.trans hγ
  have hγp : 0 < γ + 1 := by linarith
  have hI_pos := heatingDiscriminant_pos_of_lt_subsonicChokingMach hγ hk.le hM0 hM.2
  rw [(hasDerivAt_subsonicHeatPressRatio hγ hk.le hM).deriv]
  have hMI_lt := subsonic_discriminant_lt_linear hγ hk hM
  have h1 : 0 < k * (γ + 1) := mul_pos hk hγp
  have h2 : 0 < k * γ * (γ + 1) * M ^ 2 := by positivity
  have hid : ((1 + k * (γ + 1)) - (1 - k * (γ ^ 2 - 1)) * M ^ 2) -
      (1 - (1 + k * (γ + 1)) * M ^ 2) = k * (γ + 1) + k * γ * (γ + 1) * M ^ 2 := by ring
  have hnum : M ^ 2 * heatingDiscriminant γ k M + (1 - k * (γ ^ 2 - 1)) * M ^ 2 -
      (1 + k * (γ + 1)) < 0 := by linarith
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hnum) (by positivity)

/-- Strict antitone monotonicity of the weak subsonic heating pressure ratio $\psi_{\gamma, k}$
on $(0, M_*(\gamma, k))$ for $\gamma > 1$ and $k > 0$. -/
theorem strictAntiOn_subsonicHeatPressRatio {γ k : ℝ} (hγ : 1 < γ) (hk : 0 < k) :
    StrictAntiOn (subsonicHeatPressRatio γ k) (Set.Ioo 0 (subsonicChokingMach γ k)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (subsonicChokingMach γ k))
    ((continuousOn_subsonicHeatPressRatio γ k).mono Set.Ioo_subset_Ioc_self) ?_
  intro M hM; rw [isOpen_Ioo.interior_eq] at hM
  exact deriv_subsonicHeatPressRatio_neg hγ hk hM

end Derivatives

/-! ### 6. Diatomic Gas Witnesses ($\gamma = 7 / 5$) -/

section Witnesses

private lemma mach_le_one_of_sq_le {γ : ℝ} {s : PrimState} (hγ : 0 < γ) (hρ : 0 < s.rho)
    (hp : 0 < s.p) (hsq : s.u ^ 2 ≤ γ * s.p / s.rho) : s.mach γ ≤ 1 := by
  rw [PrimState.mach_def]
  have hrt := s.soundSpeed_pos hγ hρ hp
  have hss := s.soundSpeed_sq hγ.le hρ hp.le
  rw [div_le_one hrt, ← sq_le_sq_nn (abs_nonneg s.u) hrt.le, sq_abs]; linarith

private lemma mach_lt_one_of_sq_lt {γ : ℝ} {s : PrimState} (hγ : 0 < γ) (hρ : 0 < s.rho)
    (hp : 0 < s.p) (hsq : s.u ^ 2 < γ * s.p / s.rho) : s.mach γ < 1 := by
  rw [PrimState.mach_def]
  have hrt := s.soundSpeed_pos hγ hρ hp
  have hss := s.soundSpeed_sq hγ.le hρ hp.le
  rw [div_lt_one hrt, ← sq_lt_sq_nn (abs_nonneg s.u) hrt.le, sq_abs]; linarith

/-- Concrete physical subsonic heating witness for diatomic air ($\gamma = 7 / 5$, $k = 1 / 5$):
upstream $(1, 1, 2)$ ($M_- = \sqrt{5/14} < 1$) to downstream $(2/3, 3/2, 3/2)$
($M_+ = \sqrt{5/7} < 1$). -/
theorem exists_isPhysicalHeating_subsonic_witness :
    IsPhysicalHeating (7 / 5) (1 / 5) ⟨1, 1, 2⟩ ⟨2 / 3, 3 / 2, 3 / 2⟩ := by
  rw [isPhysicalHeating_iff, isPrimAdmissible_iff, isPrimAdmissible_iff, isHeatingBalance_iff]
  refine ⟨by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩,
    by norm_num, fun _ ↦ ?_, fun hgt ↦ ?_⟩
  · rw [PrimState.enthalpy_def, PrimState.enthalpy_def]; norm_num
  · exact mach_le_one_of_sq_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact absurd (mach_lt_one_of_sq_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (not_lt.mpr hgt.le)

/-- Concrete physical heating witness for diatomic air ($\gamma = 7 / 5$) in the large-heating
regime $k(\gamma^2 - 1) > 1$ ($k = 2$, $2((7/5)^2 - 1) = 48 / 25 > 1$):
upstream $(7, 1, 71)$ ($M_- = \sqrt{5 / 71} < 1$) to downstream $(7 / 4, 4, 50)$
($M_+ = \sqrt{2 / 5} < 1$). -/
theorem exists_isPhysicalHeating_large_k_witness :
    1 < (2 : ℝ) * ((7 / 5) ^ 2 - 1) ∧
      IsPhysicalHeating (7 / 5) 2 ⟨7, 1, 71⟩ ⟨7 / 4, 4, 50⟩ := by
  refine ⟨by norm_num, ?_⟩
  rw [isPhysicalHeating_iff, isPrimAdmissible_iff, isPrimAdmissible_iff, isHeatingBalance_iff]
  refine ⟨by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩,
    by norm_num, fun _ ↦ ?_, fun hgt ↦ ?_⟩
  · rw [PrimState.enthalpy_def, PrimState.enthalpy_def]; norm_num
  · exact mach_le_one_of_sq_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact absurd (mach_lt_one_of_sq_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (not_lt.mpr hgt.le)

/-- Negative witness at a sonic upstream state ($M_- = 1$) for diatomic air ($\gamma = 7 / 5$):
no positive heating ($k = 1 / 5 > 0$) admits a physical downstream state from $(1, 1, 5 / 7)$. -/
theorem not_isPhysicalHeating_sonic_witness (sP : PrimState) :
    ¬ IsPhysicalHeating (7 / 5) (1 / 5) ⟨1, 1, 5 / 7⟩ sP := by
  intro h
  rcases (isPhysicalHeating_iff _ _ _ _).mp h with ⟨hsM, _, hbal, hu, _⟩
  have hk_le := ((isHeatingBalance_iff_branches hsM hu).mp hbal).2.1
  have hM1 : (⟨1, 1, 5 / 7⟩ : PrimState).mach (7 / 5) = 1 := by
    rw [PrimState.mach_def, PrimState.soundSpeed_def]; norm_num
  rw [hM1, maxHeatingParam_one] at hk_le
  norm_num at hk_le

end Witnesses
end CompressibleEuler
end
end
