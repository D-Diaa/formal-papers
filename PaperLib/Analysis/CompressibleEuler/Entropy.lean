module

public import PaperLib.Analysis.CompressibleEuler.RadialEquations
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compressible Euler Mathematical Entropy, Strict Convexity, and Normal Shock Entropy Jump

Foundational theory of the Harten–Tadmor mathematical entropy for a multi-dimensional
polytropic ideal gas (`γ > 1`), its two-phase mixture extension, and the classical Rankine–Hugoniot
normal-shock thermodynamic entropy jump:

1. **Ideal-gas mathematical entropy and mixture entropy**:
   `idealGasEntropy γ ρ p = -ρ * log (p / ((γ - 1) * ρ ^ γ))`, its conservative-variable
   formulation `eulerMathEntropy` on `ℝ × EuclideanSpace ℝ (Fin d) × ℝ` with admissible open convex
   state set `eulerAdmissibleSet d`, exact bridge to `CompressibleEuler.specificEntropyFactor` and
   `CompressibleEuler.polytropicPressure`, positivity/homogeneity/contact-discontinuity jump
   identities, and the two-phase volume-fraction mixture entropy `mixtureGasEntropy`.
2. **Strict convexity in conservative variables**:
   `strictConvexOn_eulerMathEntropy` proves directly (via perspective convexity of
   `strictConvexOn_neg_log` and strict convexity of the kinetic-energy functional
   `‖m‖² / (2 ρ)`) that `eulerMathEntropy γ` is strictly convex on `eulerAdmissibleSet d` for
   every `γ > 1` and every spatial dimension `d`, and proves convexity and openness of
   `eulerAdmissibleSet d`.
3. **Rankine–Hugoniot normal shock relations and strict thermodynamic entropy increase**:
   `normalShockDensityRatio`, `normalShockPressureRatio`, `normalShockEntropyLogJump`, exact
   Hugoniot pressure-density identity, strict monotonicity in Mach number `M > 1`, and the
   classical second-law theorem `normalShockEntropyLogJump_pos`: every supersonic normal shock
   (`M > 1`, `γ > 1`) strictly increases physical specific entropy `p / ρ^γ` (equivalently,
   strictly decreases mathematical specific entropy `s = -log (p / ((γ - 1) ρ^γ))`).

## Main declarations

- `CompressibleEuler.idealGasEntropy`, `CompressibleEuler.idealGasSpecificEntropy`,
  `CompressibleEuler.mixtureGasEntropy`, `CompressibleEuler.eulerPressureOfCons`,
  `CompressibleEuler.eulerAdmissibleSet`, `CompressibleEuler.eulerMathEntropy`
- `CompressibleEuler.idealGasEntropy_eq_neg_mul_log_specificEntropyFactor`,
  `CompressibleEuler.idealGasSpecificEntropy_contact_jump`,
  `CompressibleEuler.mixtureGasEntropy_zero`, `CompressibleEuler.mixtureGasEntropy_one`,
  `CompressibleEuler.mixtureGasEntropy_symm`, `CompressibleEuler.mixtureGasEntropy_mem_Icc`
- `CompressibleEuler.convex_eulerAdmissibleSet`, `CompressibleEuler.isOpen_eulerAdmissibleSet`,
  `CompressibleEuler.strictConvexOn_eulerMathEntropy`
- `CompressibleEuler.normalShockDensityRatio`, `CompressibleEuler.normalShockPressureRatio`,
  `CompressibleEuler.normalShockEntropyLogJump`,
  `CompressibleEuler.normalShockDensityRatio_gt_one`,
  `CompressibleEuler.normalShockPressureRatio_gt_one`,
  `CompressibleEuler.normalShockDensityRatio_lt_limit`,
  `CompressibleEuler.normalShock_hugoniot_eq`,
  `CompressibleEuler.normalShockEntropyLogJump_pos`,
  `CompressibleEuler.idealGasSpecificEntropy_normalShock_lt`
-/

@[expose] public section

noncomputable section

namespace CompressibleEuler

open PaperLib.CompressibleEuler

/-! ### Ideal-Gas Mathematical Entropy and Two-Phase Mixture Entropy -/

section IdealAndMixtureEntropy

/-- Specific mathematical entropy $s_{\mathrm{ideal}}(\gamma, \rho, p) =
-\log\!\left(\frac{p}{(\gamma - 1)\rho^\gamma}\right)$ of a polytropic ideal gas. -/
def idealGasSpecificEntropy (γ ρ p : ℝ) : ℝ :=
  -Real.log (p / ((γ - 1) * ρ ^ γ))

/-- Definitional unfolding of `idealGasSpecificEntropy`. -/
theorem idealGasSpecificEntropy_def (γ ρ p : ℝ) :
    idealGasSpecificEntropy γ ρ p = -Real.log (p / ((γ - 1) * ρ ^ γ)) := rfl

/-- Volumetric mathematical entropy $S_{\mathrm{ideal}}(\gamma, \rho, p) =
-\rho \log\!\left(\frac{p}{(\gamma - 1)\rho^\gamma}\right)$ of a polytropic ideal gas. -/
def idealGasEntropy (γ ρ p : ℝ) : ℝ :=
  -ρ * Real.log (p / ((γ - 1) * ρ ^ γ))

/-- Definitional unfolding of `idealGasEntropy`. -/
theorem idealGasEntropy_def (γ ρ p : ℝ) :
    idealGasEntropy γ ρ p = -ρ * Real.log (p / ((γ - 1) * ρ ^ γ)) := rfl

/-- Volumetric entropy factors as density times specific mathematical entropy. -/
theorem idealGasEntropy_eq_mul_specific (γ ρ p : ℝ) :
    idealGasEntropy γ ρ p = ρ * idealGasSpecificEntropy γ ρ p := by
  rw [idealGasEntropy_def, idealGasSpecificEntropy_def]; ring

/-- At zero density the volumetric entropy vanishes. -/
@[simp, grind =]
theorem idealGasEntropy_zero_density (γ p : ℝ) : idealGasEntropy γ 0 p = 0 := by
  rw [idealGasEntropy_def]; simp

/-- Expanded logarithmic decomposition
$S_{\mathrm{ideal}}(\gamma, \rho, p) = \rho \log(\gamma - 1) + \gamma \rho \log\rho - \rho \log p$
for $\gamma > 1$, $\rho > 0$, $p > 0$. -/
theorem idealGasEntropy_eq_log_decomp {γ ρ p : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ) (hp : 0 < p) :
    idealGasEntropy γ ρ p =
      ρ * Real.log (γ - 1) + γ * ρ * Real.log ρ - ρ * Real.log p := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hρg : 0 < ρ ^ γ := Real.rpow_pos_of_pos hρ γ
  rw [idealGasEntropy_def, Real.log_div hp.ne' (mul_pos hγ1 hρg).ne',
    Real.log_mul hγ1.ne' hρg.ne', Real.log_rpow hρ]
  ring

/-- Exact bridge to `CompressibleEuler.polytropicPressure`: when $p = (\gamma - 1)\rho e$ with
$\gamma > 1$ and $\rho > 0$, the ideal-gas mathematical entropy equals
$-\rho \log(e \rho^{1 - \gamma})$. -/
theorem idealGasEntropy_polytropicPressure {γ ρ e : ℝ}
    (hγ : 1 < γ) (hρ : 0 < ρ) :
    idealGasEntropy γ ρ (polytropicPressure γ ρ e) =
      -ρ * Real.log (e * ρ ^ (1 - γ)) := by
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hρg : ρ ^ γ ≠ 0 := (Real.rpow_pos_of_pos hρ γ).ne'
  rw [idealGasEntropy_def, polytropicPressure_def]
  congr 2
  have hpow : ρ / ρ ^ γ = ρ ^ (1 - γ) := by
    rw [Real.rpow_sub hρ, Real.rpow_one]
  calc
    (γ - 1) * ρ * e / ((γ - 1) * ρ ^ γ) = e * (ρ / ρ ^ γ) := by
      field_simp [hγ1, hρg]
    _ = e * ρ ^ (1 - γ) := by rw [hpow]

/-- Exact bridge to `CompressibleEuler.specificEntropyFactor`: when $p = \rho c^2 / \gamma$ with
$\gamma > 1$ and $\rho > 0$, the ideal-gas mathematical entropy equals
$-\rho \log\!\left(\frac{S(\gamma, \rho, c)}{\gamma(\gamma - 1)}\right)$. -/
theorem idealGasEntropy_eq_neg_mul_log_specificEntropyFactor {γ ρ c : ℝ}
    (hγ : 1 < γ) (hρ : 0 < ρ) :
    idealGasEntropy γ ρ (polytropicPressureOfSoundSpeed γ ρ c) =
      -ρ * Real.log (specificEntropyFactor γ ρ c / (γ * (γ - 1))) := by
  have hγ0 : γ ≠ 0 := by linarith
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hρg : ρ ^ γ ≠ 0 := (Real.rpow_pos_of_pos hρ γ).ne'
  rw [idealGasEntropy_def, polytropicPressureOfSoundSpeed_def, specificEntropyFactor_def]
  congr 2
  have hpow : ρ / ρ ^ γ = ρ ^ (1 - γ) := by
    rw [Real.rpow_sub hρ, Real.rpow_one]
  calc
    ρ * c ^ 2 / γ / ((γ - 1) * ρ ^ γ) = c ^ 2 * (ρ / ρ ^ γ) / (γ * (γ - 1)) := by
      field_simp [hγ0, hγ1, hρg]
    _ = c ^ 2 * ρ ^ (1 - γ) / (γ * (γ - 1)) := by rw [hpow]

/-- Strict monotonicity of `idealGasSpecificEntropy` with respect to pressure: at fixed
$\gamma > 1$ and $\rho > 0$, increasing pressure strictly decreases mathematical specific entropy
(equivalently, strictly increases physical specific entropy). -/
theorem idealGasSpecificEntropy_strictAnti_pressure {γ ρ p₁ p₂ : ℝ}
    (hγ : 1 < γ) (hρ : 0 < ρ) (hp₁ : 0 < p₁) (h12 : p₁ < p₂) :
    idealGasSpecificEntropy γ ρ p₂ < idealGasSpecificEntropy γ ρ p₁ := by
  have hden : 0 < (γ - 1) * ρ ^ γ := mul_pos (sub_pos.mpr hγ) (Real.rpow_pos_of_pos hρ γ)
  rw [idealGasSpecificEntropy_def, idealGasSpecificEntropy_def, neg_lt_neg_iff]
  exact Real.log_lt_log (div_pos hp₁ hden) (div_lt_div_of_pos_right h12 hden)

/-- Across a contact discontinuity with uniform pressure $p > 0$ and distinct densities
$\rho_1, \rho_2 > 0$, the specific mathematical entropy jump equals $\gamma \log(\rho_2 / \rho_1)$,
which is strictly non-zero whenever $\rho_1 \ne \rho_2$. -/
theorem idealGasSpecificEntropy_contact_jump {γ ρ₁ ρ₂ p : ℝ}
    (hγ : 1 < γ) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hp : 0 < p) :
    idealGasSpecificEntropy γ ρ₂ p - idealGasSpecificEntropy γ ρ₁ p =
      γ * Real.log (ρ₂ / ρ₁) := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have h1 : 0 < ρ₁ ^ γ := Real.rpow_pos_of_pos hρ₁ γ
  have h2 : 0 < ρ₂ ^ γ := Real.rpow_pos_of_pos hρ₂ γ
  rw [idealGasSpecificEntropy_def, idealGasSpecificEntropy_def,
    Real.log_div hp.ne' (mul_pos hγ1 h2).ne', Real.log_div hp.ne' (mul_pos hγ1 h1).ne',
    Real.log_mul hγ1.ne' h2.ne', Real.log_mul hγ1.ne' h1.ne',
    Real.log_rpow hρ₂, Real.log_rpow hρ₁, Real.log_div hρ₂.ne' hρ₁.ne']
  ring

/-- Non-vanishing of the specific mathematical entropy jump across any nontrivial contact
discontinuity ($\rho_1 \ne \rho_2$, uniform pressure $p > 0$, $\gamma > 1$). -/
theorem idealGasSpecificEntropy_contact_ne {γ ρ₁ ρ₂ p : ℝ}
    (hγ : 1 < γ) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hp : 0 < p) (hne : ρ₁ ≠ ρ₂) :
    idealGasSpecificEntropy γ ρ₂ p ≠ idealGasSpecificEntropy γ ρ₁ p := by
  intro heq
  have hsub : idealGasSpecificEntropy γ ρ₂ p - idealGasSpecificEntropy γ ρ₁ p = 0 :=
    sub_eq_zero.mpr heq
  rw [idealGasSpecificEntropy_contact_jump hγ hρ₁ hρ₂ hp] at hsub
  have hlog : Real.log (ρ₂ / ρ₁) = 0 := by
    rcases mul_eq_zero.mp hsub with hγ0 | hlog
    · linarith
    · exact hlog
  have hdiv : ρ₂ / ρ₁ = 1 := by
    have hpos : 0 < ρ₂ / ρ₁ := div_pos hρ₂ hρ₁
    rcases Real.log_eq_zero.mp hlog with h0 | h1 | hm1
    · linarith
    · exact h1
    · linarith
  exact hne ((div_eq_one_iff_eq hρ₁.ne').mp hdiv).symm

/-- Two-phase volume-fraction mixture entropy
$S_{\mathrm{mix}}(\gamma_1, \gamma_2, \rho_1, \rho_2, p, \mathrm{vf}) =
\mathrm{vf} \cdot S_{\mathrm{ideal}}(\gamma_1, \rho_1, p) +
(1 - \mathrm{vf}) \cdot S_{\mathrm{ideal}}(\gamma_2, \rho_2, p)$. -/
def mixtureGasEntropy (γ₁ γ₂ ρ₁ ρ₂ p vf : ℝ) : ℝ :=
  vf * idealGasEntropy γ₁ ρ₁ p + (1 - vf) * idealGasEntropy γ₂ ρ₂ p

/-- Definitional unfolding of `mixtureGasEntropy`. -/
theorem mixtureGasEntropy_def (γ₁ γ₂ ρ₁ ρ₂ p vf : ℝ) :
    mixtureGasEntropy γ₁ γ₂ ρ₁ ρ₂ p vf =
      vf * idealGasEntropy γ₁ ρ₁ p + (1 - vf) * idealGasEntropy γ₂ ρ₂ p := rfl

/-- Pure phase-2 limit ($\mathrm{vf} = 0$) of `mixtureGasEntropy`. -/
@[simp, grind =]
theorem mixtureGasEntropy_zero (γ₁ γ₂ ρ₁ ρ₂ p : ℝ) :
    mixtureGasEntropy γ₁ γ₂ ρ₁ ρ₂ p 0 = idealGasEntropy γ₂ ρ₂ p := by
  rw [mixtureGasEntropy_def]; ring

/-- Pure phase-1 limit ($\mathrm{vf} = 1$) of `mixtureGasEntropy`. -/
@[simp, grind =]
theorem mixtureGasEntropy_one (γ₁ γ₂ ρ₁ ρ₂ p : ℝ) :
    mixtureGasEntropy γ₁ γ₂ ρ₁ ρ₂ p 1 = idealGasEntropy γ₁ ρ₁ p := by
  rw [mixtureGasEntropy_def]; ring

/-- Identical-phase collapse: when both phases share $(\gamma, \rho)$, `mixtureGasEntropy` is
independent of the volume fraction $\mathrm{vf}$. -/
@[simp, grind =]
theorem mixtureGasEntropy_self (γ ρ p vf : ℝ) :
    mixtureGasEntropy γ γ ρ ρ p vf = idealGasEntropy γ ρ p := by
  rw [mixtureGasEntropy_def]; ring

/-- Phase-exchange symmetry of `mixtureGasEntropy` under $\mathrm{vf} \mapsto 1 - \mathrm{vf}$. -/
theorem mixtureGasEntropy_symm (γ₁ γ₂ ρ₁ ρ₂ p vf : ℝ) :
    mixtureGasEntropy γ₁ γ₂ ρ₁ ρ₂ p (1 - vf) =
      mixtureGasEntropy γ₂ γ₁ ρ₂ ρ₁ p vf := by
  rw [mixtureGasEntropy_def, mixtureGasEntropy_def]; ring

/-- Convex bounds: for $\mathrm{vf} \in [0, 1]$, `mixtureGasEntropy` lies between the minimum and
maximum of the two pure-phase entropies. -/
theorem mixtureGasEntropy_mem_Icc {γ₁ γ₂ ρ₁ ρ₂ p vf : ℝ}
    (hvf0 : 0 ≤ vf) (hvf1 : vf ≤ 1) :
    min (idealGasEntropy γ₁ ρ₁ p) (idealGasEntropy γ₂ ρ₂ p) ≤
        mixtureGasEntropy γ₁ γ₂ ρ₁ ρ₂ p vf ∧
      mixtureGasEntropy γ₁ γ₂ ρ₁ ρ₂ p vf ≤
        max (idealGasEntropy γ₁ ρ₁ p) (idealGasEntropy γ₂ ρ₂ p) := by
  rw [mixtureGasEntropy_def]
  have h1 : 0 ≤ 1 - vf := sub_nonneg.mpr hvf1
  constructor
  · calc
      min (idealGasEntropy γ₁ ρ₁ p) (idealGasEntropy γ₂ ρ₂ p)
          = vf * min (idealGasEntropy γ₁ ρ₁ p) (idealGasEntropy γ₂ ρ₂ p) +
            (1 - vf) * min (idealGasEntropy γ₁ ρ₁ p) (idealGasEntropy γ₂ ρ₂ p) := by ring
      _ ≤ vf * idealGasEntropy γ₁ ρ₁ p + (1 - vf) * idealGasEntropy γ₂ ρ₂ p :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hvf0)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) h1)
  · calc
      vf * idealGasEntropy γ₁ ρ₁ p + (1 - vf) * idealGasEntropy γ₂ ρ₂ p
          ≤ vf * max (idealGasEntropy γ₁ ρ₁ p) (idealGasEntropy γ₂ ρ₂ p) +
            (1 - vf) * max (idealGasEntropy γ₁ ρ₁ p) (idealGasEntropy γ₂ ρ₂ p) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hvf0)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) h1)
      _ = max (idealGasEntropy γ₁ ρ₁ p) (idealGasEntropy γ₂ ρ₂ p) := by ring

end IdealAndMixtureEntropy

/-! ### Conservative-Variable Formulation and Strict Convexity (Harten–Tadmor) -/

section ConservativeStrictConvexity

/-- Polytropic pressure $p(\mathbf{U}) = (\gamma - 1)\bigl(E - \frac{\|\mathbf{m}\|^2}{2\rho}\bigr)$
expressed directly in multi-dimensional conservative Euler variables
$\mathbf{U} = (\rho, \mathbf{m}, E) \in \mathbb{R} \times \mathbb{R}^d \times \mathbb{R}$. -/
def eulerPressureOfCons {d : ℕ} (γ : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  (γ - 1) * (U.2.2 - ‖U.2.1‖ ^ 2 / (2 * U.1))

/-- Definitional unfolding of `eulerPressureOfCons`. -/
theorem eulerPressureOfCons_def {d : ℕ} (γ : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerPressureOfCons γ U =
      (γ - 1) * (U.2.2 - ‖U.2.1‖ ^ 2 / (2 * U.1)) := rfl

/-- Physically admissible conservative Euler state space
$\mathcal{G}_d = \{(\rho, \mathbf{m}, E) \in \mathbb{R} \times \mathbb{R}^d \times \mathbb{R} :
\rho > 0 \text{ and } E - \|\mathbf{m}\|^2 / (2\rho) > 0\}$. -/
def eulerAdmissibleSet (d : ℕ) : Set (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :=
  {U | 0 < U.1 ∧ 0 < U.2.2 - ‖U.2.1‖ ^ 2 / (2 * U.1)}

/-- Definitional unfolding of `eulerAdmissibleSet`. -/
theorem eulerAdmissibleSet_def (d : ℕ) :
    eulerAdmissibleSet d = {U | 0 < U.1 ∧ 0 < U.2.2 - ‖U.2.1‖ ^ 2 / (2 * U.1)} := rfl

/-- Membership characterization for `eulerAdmissibleSet`. -/
@[simp, grind =]
theorem mem_eulerAdmissibleSet_iff {d : ℕ} {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} :
    U ∈ eulerAdmissibleSet d ↔ 0 < U.1 ∧ 0 < U.2.2 - ‖U.2.1‖ ^ 2 / (2 * U.1) := Iff.rfl

/-- Non-vacuity witness for `eulerAdmissibleSet d`: unit density, zero momentum, unit energy. -/
theorem mem_eulerAdmissibleSet_unit (d : ℕ) :
    ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)) ∈ eulerAdmissibleSet d := by
  simp

/-- Non-tautology witness for `eulerAdmissibleSet d`: the zero state is inadmissible. -/
theorem zero_not_mem_eulerAdmissibleSet (d : ℕ) :
    ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin d)), (0 : ℝ)) ∉ eulerAdmissibleSet d := by
  simp

/-- Every physically admissible conservative state has positive pressure for $\gamma > 1$. -/
theorem eulerPressureOfCons_pos {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    0 < eulerPressureOfCons γ U :=
  mul_pos (sub_pos.mpr hγ) hU.2

/-- Mathematical entropy $S(\mathbf{U}) = S_{\mathrm{ideal}}(\gamma, \rho, p(\mathbf{U}))$
as a function of conservative Euler variables $\mathbf{U} = (\rho, \mathbf{m}, E)$. -/
def eulerMathEntropy {d : ℕ} (γ : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  idealGasEntropy γ U.1 (eulerPressureOfCons γ U)

/-- Definitional unfolding of `eulerMathEntropy`. -/
theorem eulerMathEntropy_def {d : ℕ} (γ : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    eulerMathEntropy γ U = idealGasEntropy γ U.1 (eulerPressureOfCons γ U) := rfl

/-- Exact kinetic-energy convexity identity on `EuclideanSpace ℝ (Fin d)`:
for $a, b > 0$, $\rho_1, \rho_2 > 0$, and $a + b = 1$,
\[
  a \frac{\|\mathbf{m}_1\|^2}{\rho_1} + b \frac{\|\mathbf{m}_2\|^2}{\rho_2}
  - \frac{\|a\mathbf{m}_1 + b\mathbf{m}_2\|^2}{a\rho_1 + b\rho_2}
  = \frac{a b}{\rho_1 \rho_2 (a\rho_1 + b\rho_2)} \|\rho_2 \mathbf{m}_1 - \rho_1 \mathbf{m}_2\|^2.
\] -/
private theorem kinetic_convexity_identity {d : ℕ} {a b ρ₁ ρ₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) :
    a * (‖m₁‖ ^ 2 / ρ₁) + b * (‖m₂‖ ^ 2 / ρ₂) -
        ‖a • m₁ + b • m₂‖ ^ 2 / (a * ρ₁ + b * ρ₂) =
      (a * b) / (ρ₁ * ρ₂ * (a * ρ₁ + b * ρ₂)) * ‖ρ₂ • m₁ - ρ₁ • m₂‖ ^ 2 := by
  have hρ : 0 < a * ρ₁ + b * ρ₂ := by positivity
  have h1 : ‖a • m₁ + b • m₂‖ ^ 2 =
      a ^ 2 * ‖m₁‖ ^ 2 + 2 * a * b * @inner ℝ _ _ m₁ m₂ + b ^ 2 * ‖m₂‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos ha, abs_of_pos hb, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    ring
  have h2 : ‖ρ₂ • m₁ - ρ₁ • m₂‖ ^ 2 =
      ρ₂ ^ 2 * ‖m₁‖ ^ 2 - 2 * ρ₁ * ρ₂ * @inner ℝ _ _ m₁ m₂ + ρ₁ ^ 2 * ‖m₂‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hρ₁, abs_of_pos hρ₂, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    ring
  rw [h1, h2]
  field_simp [hρ₁.ne', hρ₂.ne', hρ.ne']
  ring

/-- Concavity of the internal-energy density $U \mapsto E - \|\mathbf{m}\|^2 / (2\rho)$ on
`eulerAdmissibleSet d`, with strictness whenever $\rho_2 \mathbf{m}_1 \ne \rho_1 \mathbf{m}_2$. -/
theorem internalEnergy_convex_ineq {d : ℕ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    {U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin d) × ℝ}
    (hU₁ : U₁ ∈ eulerAdmissibleSet d) (hU₂ : U₂ ∈ eulerAdmissibleSet d) :
    a * (U₁.2.2 - ‖U₁.2.1‖ ^ 2 / (2 * U₁.1)) +
        b * (U₂.2.2 - ‖U₂.2.1‖ ^ 2 / (2 * U₂.1)) ≤
      (a • U₁ + b • U₂).2.2 - ‖(a • U₁ + b • U₂).2.1‖ ^ 2 / (2 * (a • U₁ + b • U₂).1) := by
  have hρ₁ : 0 < U₁.1 := hU₁.1
  have hρ₂ : 0 < U₂.1 := hU₂.1
  have hid := kinetic_convexity_identity ha hb hρ₁ hρ₂ U₁.2.1 U₂.2.1
  have hρ : 0 < a * U₁.1 + b * U₂.1 := by positivity
  have hnonneg : 0 ≤ (a * b) / (U₁.1 * U₂.1 * (a * U₁.1 + b * U₂.1)) *
      ‖U₂.1 • U₁.2.1 - U₁.1 • U₂.2.1‖ ^ 2 := by positivity
  change a * (U₁.2.2 - ‖U₁.2.1‖ ^ 2 / (2 * U₁.1)) +
      b * (U₂.2.2 - ‖U₂.2.1‖ ^ 2 / (2 * U₂.1)) ≤
    (a * U₁.2.2 + b * U₂.2.2) -
      ‖a • U₁.2.1 + b • U₂.2.1‖ ^ 2 / (2 * (a * U₁.1 + b * U₂.1))
  have hdiff :
      ((a * U₁.2.2 + b * U₂.2.2) -
          ‖a • U₁.2.1 + b • U₂.2.1‖ ^ 2 / (2 * (a * U₁.1 + b * U₂.1))) -
        (a * (U₁.2.2 - ‖U₁.2.1‖ ^ 2 / (2 * U₁.1)) +
          b * (U₂.2.2 - ‖U₂.2.1‖ ^ 2 / (2 * U₂.1))) =
      (1 / 2) * (a * (‖U₁.2.1‖ ^ 2 / U₁.1) + b * (‖U₂.2.1‖ ^ 2 / U₂.1) -
        ‖a • U₁.2.1 + b • U₂.2.1‖ ^ 2 / (a * U₁.1 + b * U₂.1)) := by
    field_simp [hρ₁.ne', hρ₂.ne', hρ.ne']
    ring
  linarith

/-- Strict concavity of the internal-energy density when velocities differ
($\rho_2 \mathbf{m}_1 \ne \rho_1 \mathbf{m}_2$). -/
theorem internalEnergy_strict_convex_ineq {d : ℕ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    {U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin d) × ℝ}
    (hU₁ : U₁ ∈ eulerAdmissibleSet d) (hU₂ : U₂ ∈ eulerAdmissibleSet d)
    (hvel : U₂.1 • U₁.2.1 ≠ U₁.1 • U₂.2.1) :
    a * (U₁.2.2 - ‖U₁.2.1‖ ^ 2 / (2 * U₁.1)) +
        b * (U₂.2.2 - ‖U₂.2.1‖ ^ 2 / (2 * U₂.1)) <
      (a • U₁ + b • U₂).2.2 - ‖(a • U₁ + b • U₂).2.1‖ ^ 2 / (2 * (a • U₁ + b • U₂).1) := by
  have hρ₁ : 0 < U₁.1 := hU₁.1
  have hρ₂ : 0 < U₂.1 := hU₂.1
  have hid := kinetic_convexity_identity ha hb hρ₁ hρ₂ U₁.2.1 U₂.2.1
  have hρ : 0 < a * U₁.1 + b * U₂.1 := by positivity
  have hne : U₂.1 • U₁.2.1 - U₁.1 • U₂.2.1 ≠ 0 := sub_ne_zero.mpr hvel
  have hnorm_pos : 0 < ‖U₂.1 • U₁.2.1 - U₁.1 • U₂.2.1‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hpos : 0 < (a * b) / (U₁.1 * U₂.1 * (a * U₁.1 + b * U₂.1)) *
      ‖U₂.1 • U₁.2.1 - U₁.1 • U₂.2.1‖ ^ 2 := by positivity
  change a * (U₁.2.2 - ‖U₁.2.1‖ ^ 2 / (2 * U₁.1)) +
      b * (U₂.2.2 - ‖U₂.2.1‖ ^ 2 / (2 * U₂.1)) <
    (a * U₁.2.2 + b * U₂.2.2) -
      ‖a • U₁.2.1 + b • U₂.2.1‖ ^ 2 / (2 * (a * U₁.1 + b * U₂.1))
  have hdiff :
      ((a * U₁.2.2 + b * U₂.2.2) -
          ‖a • U₁.2.1 + b • U₂.2.1‖ ^ 2 / (2 * (a * U₁.1 + b * U₂.1))) -
        (a * (U₁.2.2 - ‖U₁.2.1‖ ^ 2 / (2 * U₁.1)) +
          b * (U₂.2.2 - ‖U₂.2.1‖ ^ 2 / (2 * U₂.1))) =
      (1 / 2) * (a * (‖U₁.2.1‖ ^ 2 / U₁.1) + b * (‖U₂.2.1‖ ^ 2 / U₂.1) -
        ‖a • U₁.2.1 + b • U₂.2.1‖ ^ 2 / (a * U₁.1 + b * U₂.1)) := by
    field_simp [hρ₁.ne', hρ₂.ne', hρ.ne']
    ring
  linarith

/-- The physically admissible Euler state set `eulerAdmissibleSet d` is convex. -/
theorem convex_eulerAdmissibleSet (d : ℕ) : Convex ℝ (eulerAdmissibleSet d) := by
  intro U₁ hU₁ U₂ hU₂ a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hU₂
  · rcases hb.eq_or_lt with rfl | hb'
    · have ha1 : a = 1 := by linarith
      simpa [ha1] using hU₁
    · refine ⟨?_, ?_⟩
      · change 0 < a * U₁.1 + b * U₂.1
        exact add_pos (mul_pos ha' hU₁.1) (mul_pos hb' hU₂.1)
      · exact lt_of_lt_of_le (add_pos (mul_pos ha' hU₁.2) (mul_pos hb' hU₂.2))
          (internalEnergy_convex_ineq ha' hb' hU₁ hU₂)

/-- The physically admissible Euler state set `eulerAdmissibleSet d` is open. -/
theorem isOpen_eulerAdmissibleSet (d : ℕ) : IsOpen (eulerAdmissibleSet d) := by
  have h1 : IsOpen {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ | 0 < U.1} :=
    isOpen_lt continuous_const continuous_fst
  have hcont : ContinuousOn
      (fun U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦ U.2.2 - ‖U.2.1‖ ^ 2 / (2 * U.1))
      {U | 0 < U.1} := by
    refine (continuous_snd.comp continuous_snd).continuousOn.sub ?_
    refine ((continuous_norm.comp (continuous_fst.comp continuous_snd)).pow 2).continuousOn.div
      (continuous_const.mul continuous_fst).continuousOn ?_
    intro U hU
    exact (mul_pos two_pos hU).ne'
  have h2 : IsOpen ({U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ | 0 < U.1} ∩
      (fun U ↦ U.2.2 - ‖U.2.1‖ ^ 2 / (2 * U.1)) ⁻¹' Set.Ioi 0) :=
    hcont.isOpen_inter_preimage h1 isOpen_Ioi
  have heq : eulerAdmissibleSet d =
      {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ | 0 < U.1} ∩
        (fun U ↦ U.2.2 - ‖U.2.1‖ ^ 2 / (2 * U.1)) ⁻¹' Set.Ioi 0 := by
    ext U
    simp [eulerAdmissibleSet_def]
  rw [heq]
  exact h2

/-- Strict convexity of the positive real function $x \mapsto -\log x$ on $(0, \infty)$. -/
private theorem strictConvexOn_neg_log_Ioi :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x ↦ -Real.log x) := by
  have hconc : StrictConcaveOn ℝ (Set.Ioi (0 : ℝ)) Real.log := strictConcaveOn_log_Ioi
  exact hconc.neg

/-- Strict convexity of $x \mapsto x \log x$ on $(0, \infty)$ (proven directly from its positive
second derivative $1 / x > 0$). -/
private theorem strictConvexOn_mul_log_Ioi :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x ↦ x * Real.log x) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ioi 0) ?_ ?_
  · exact (continuousOn_id.mul (Real.continuousOn_log.mono (fun x hx ↦ ne_of_gt hx)))
  · intro x hx
    simp only [interior_Ioi, Set.mem_Ioi] at hx
    have hd1 : ∀ᶠ y in nhds x,
        HasDerivAt (fun t : ℝ ↦ t * Real.log t) (Real.log y + 1) y := by
      filter_upwards [eventually_gt_nhds hx] with y hy
      have h : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (1 * Real.log y + y * y⁻¹) y :=
        (hasDerivAt_id y).mul (Real.hasDerivAt_log hy.ne')
      refine h.congr_deriv ?_
      rw [one_mul, mul_inv_cancel₀ hy.ne']
    have hd1_eq : deriv (fun t : ℝ ↦ t * Real.log t) =ᶠ[nhds x] fun y ↦ Real.log y + 1 :=
      hd1.mono fun _ hy ↦ hy.deriv
    have hd2 : HasDerivAt (fun y : ℝ ↦ Real.log y + 1) x⁻¹ x := by
      simpa using (Real.hasDerivAt_log hx.ne').add_const 1
    have hd2' : HasDerivAt (deriv (fun t : ℝ ↦ t * Real.log t)) x⁻¹ x :=
      hd2.congr_of_eventuallyEq hd1_eq
    rw [Function.iterate_succ_apply', Function.iterate_one, hd2'.deriv]
    exact inv_pos.mpr hx

/-- Perspective strict convexity of $(\rho, I) \mapsto -\rho \log(I / \rho)$ for $\rho, I > 0$:
for $a, b > 0$ with $a + b = 1$ and $\rho_1, \rho_2, I_1, I_2 > 0$,
\[
  -\rho \log(I / \rho) \le a (-\rho_1 \log(I_1 / \rho_1)) + b (-\rho_2 \log(I_2 / \rho_2))
\]
with strict inequality whenever $I_1 / \rho_1 \ne I_2 / \rho_2$, where
$\rho = a \rho_1 + b \rho_2$ and $I = a I_1 + b I_2$. -/
private theorem perspective_neg_log_ineq {a b ρ₁ ρ₂ I₁ I₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hI₁ : 0 < I₁) (hI₂ : 0 < I₂) :
    -(a * ρ₁ + b * ρ₂) * Real.log ((a * I₁ + b * I₂) / (a * ρ₁ + b * ρ₂)) ≤
      a * (-ρ₁ * Real.log (I₁ / ρ₁)) + b * (-ρ₂ * Real.log (I₂ / ρ₂)) ∧
    (I₁ / ρ₁ ≠ I₂ / ρ₂ →
      -(a * ρ₁ + b * ρ₂) * Real.log ((a * I₁ + b * I₂) / (a * ρ₁ + b * ρ₂)) <
        a * (-ρ₁ * Real.log (I₁ / ρ₁)) + b * (-ρ₂ * Real.log (I₂ / ρ₂))) := by
  set ρ := a * ρ₁ + b * ρ₂
  have hρ : 0 < ρ := by positivity
  set t₁ := a * ρ₁ / ρ
  set t₂ := b * ρ₂ / ρ
  have ht₁ : 0 < t₁ := by positivity
  have ht₂ : 0 < t₂ := by positivity
  have ht : t₁ + t₂ = 1 := by
    simp only [t₁, t₂, ρ]
    field_simp [hρ.ne']
  have hcomb : t₁ * (I₁ / ρ₁) + t₂ * (I₂ / ρ₂) = (a * I₁ + b * I₂) / ρ := by
    simp only [t₁, t₂]
    field_simp [hρ.ne', hρ₁.ne', hρ₂.ne']
  have h1 : 0 < I₁ / ρ₁ := div_pos hI₁ hρ₁
  have h2 : 0 < I₂ / ρ₂ := div_pos hI₂ hρ₂
  constructor
  · have hconv := strictConvexOn_neg_log_Ioi.convexOn.2 h1 h2 ht₁.le ht₂.le ht
    simp only [smul_eq_mul, hcomb] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv hρ.le
    calc
      -ρ * Real.log ((a * I₁ + b * I₂) / ρ)
          = ρ * -Real.log ((a * I₁ + b * I₂) / ρ) := by ring
      _ ≤ ρ * (t₁ * -Real.log (I₁ / ρ₁) + t₂ * -Real.log (I₂ / ρ₂)) := hmul
      _ = a * (-ρ₁ * Real.log (I₁ / ρ₁)) + b * (-ρ₂ * Real.log (I₂ / ρ₂)) := by
          simp only [t₁, t₂]
          field_simp [hρ.ne']
  · intro hne
    have hconv := strictConvexOn_neg_log_Ioi.2 h1 h2 hne ht₁ ht₂ ht
    simp only [smul_eq_mul, hcomb] at hconv
    have hmul := mul_lt_mul_of_pos_left hconv hρ
    calc
      -ρ * Real.log ((a * I₁ + b * I₂) / ρ)
          = ρ * -Real.log ((a * I₁ + b * I₂) / ρ) := by ring
      _ < ρ * (t₁ * -Real.log (I₁ / ρ₁) + t₂ * -Real.log (I₂ / ρ₂)) := hmul
      _ = a * (-ρ₁ * Real.log (I₁ / ρ₁)) + b * (-ρ₂ * Real.log (I₂ / ρ₂)) := by
          simp only [t₁, t₂]
          field_simp [hρ.ne']

/-- **Harten–Tadmor Strict Convexity of Ideal-Gas Mathematical Entropy**:
For every polytropic index $\gamma > 1$ and every spatial dimension $d \in \mathbb{N}$, the
mathematical entropy
\[
  S(\rho, \mathbf{m}, E) =
    -\rho \log\!\left(\frac{p(\rho, \mathbf{m}, E)}{(\gamma - 1)\rho^\gamma}\right)
\]
is strictly convex on the open convex admissible state set `eulerAdmissibleSet d`. -/
theorem strictConvexOn_eulerMathEntropy {d : ℕ} {γ : ℝ} (hγ : 1 < γ) :
    StrictConvexOn ℝ (eulerAdmissibleSet d) (eulerMathEntropy γ) := by
  refine ⟨convex_eulerAdmissibleSet d, ?_⟩
  intro U₁ hU₁ U₂ hU₂ hne a b ha hb hab
  set U := a • U₁ + b • U₂
  have hU : U ∈ eulerAdmissibleSet d := convex_eulerAdmissibleSet d hU₁ hU₂ ha.le hb.le hab
  set I₁ := U₁.2.2 - ‖U₁.2.1‖ ^ 2 / (2 * U₁.1)
  set I₂ := U₂.2.2 - ‖U₂.2.1‖ ^ 2 / (2 * U₂.1)
  set I := U.2.2 - ‖U.2.1‖ ^ 2 / (2 * U.1)
  have hI₁ : 0 < I₁ := hU₁.2
  have hI₂ : 0 < I₂ := hU₂.2
  have hI : 0 < I := hU.2
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hdecomp : ∀ (V : ℝ × EuclideanSpace ℝ (Fin d) × ℝ),
      V ∈ eulerAdmissibleSet d →
      eulerMathEntropy γ V =
        (γ - 1) * (V.1 * Real.log V.1) +
        (-V.1 * Real.log ((V.2.2 - ‖V.2.1‖ ^ 2 / (2 * V.1)) / V.1)) := by
    intro V hV
    have hp : 0 < eulerPressureOfCons γ V := eulerPressureOfCons_pos hγ hV
    rw [eulerMathEntropy_def, idealGasEntropy_eq_log_decomp hγ hV.1 hp,
      eulerPressureOfCons_def, Real.log_mul hγ1.ne' hV.2.ne',
      Real.log_div hV.2.ne' hV.1.ne']
    ring
  rw [hdecomp U hU, hdecomp U₁ hU₁, hdecomp U₂ hU₂]
  have hUρ : U.1 = a * U₁.1 + b * U₂.1 := rfl
  have hI_ge : a * I₁ + b * I₂ ≤ I := internalEnergy_convex_ineq ha hb hU₁ hU₂
  have hI_lin_pos : 0 < a * I₁ + b * I₂ := by positivity
  -- Part 1: `(γ - 1) * (ρ * log ρ)` is strictly convex in `ρ`.
  have hterm1_le :
      U.1 * Real.log U.1 ≤ a * (U₁.1 * Real.log U₁.1) + b * (U₂.1 * Real.log U₂.1) := by
    have hc := strictConvexOn_mul_log_Ioi.convexOn.2 hU₁.1 hU₂.1 ha.le hb.le hab
    simpa [smul_eq_mul, hUρ] using hc
  -- Part 2: `-ρ * log (I / ρ) ≤ -ρ * log ((a I₁ + b I₂) / ρ) ≤ a (-ρ₁ log (I₁ / ρ₁)) + ...`
  have hlog_mono :
      -U.1 * Real.log (I / U.1) ≤ -U.1 * Real.log ((a * I₁ + b * I₂) / U.1) := by
    have hle : Real.log ((a * I₁ + b * I₂) / U.1) ≤ Real.log (I / U.1) :=
      Real.log_le_log (div_pos hI_lin_pos hU.1) (div_le_div_of_nonneg_right hI_ge hU.1.le)
    nlinarith [hU.1]
  have hpersp := perspective_neg_log_ineq ha hb hU₁.1 hU₂.1 hI₁ hI₂
  have hterm2_le :
      -U.1 * Real.log (I / U.1) ≤
        a * (-U₁.1 * Real.log (I₁ / U₁.1)) + b * (-U₂.1 * Real.log (I₂ / U₂.1)) :=
    hlog_mono.trans (by simpa [hUρ] using hpersp.1)
  -- Now establish strictness in at least one of the three inequalities.
  by_cases hρ_eq : U₁.1 = U₂.1
  · by_cases hvel : U₂.1 • U₁.2.1 = U₁.1 • U₂.2.1
    · -- Same density and same momentum; since `U₁ ≠ U₂`, energies must differ, hence `I₁ ≠ I₂`.
      have hm_eq : U₁.2.1 = U₂.2.1 := by
        rw [hρ_eq] at hvel
        exact smul_right_injective _ hU₂.1.ne' hvel
      have hE_ne : U₁.2.2 ≠ U₂.2.2 := by
        intro hE
        apply hne
        exact Prod.ext hρ_eq (Prod.ext hm_eq hE)
      have hI_ne : I₁ / U₁.1 ≠ I₂ / U₂.1 := by
        intro heq
        rw [hρ_eq] at heq
        have hIeq : I₁ = I₂ := (div_left_inj₀ hU₂.1.ne').mp heq
        apply hE_ne
        simp only [I₁, I₂, hρ_eq, hm_eq] at hIeq
        linarith
      have hterm2_lt :
          -U.1 * Real.log (I / U.1) <
            a * (-U₁.1 * Real.log (I₁ / U₁.1)) + b * (-U₂.1 * Real.log (I₂ / U₂.1)) :=
        hlog_mono.trans_lt (by simpa [hUρ] using hpersp.2 hI_ne)
      simp only [smul_eq_mul]
      nlinarith
    · -- Velocities differ: strict concavity of internal energy gives strict log drop.
      have hI_lt : a * I₁ + b * I₂ < I := internalEnergy_strict_convex_ineq ha hb hU₁ hU₂ hvel
      have hlog_lt :
          -U.1 * Real.log (I / U.1) < -U.1 * Real.log ((a * I₁ + b * I₂) / U.1) := by
        have hlt : Real.log ((a * I₁ + b * I₂) / U.1) < Real.log (I / U.1) :=
          Real.log_lt_log (div_pos hI_lin_pos hU.1) (div_lt_div_of_pos_right hI_lt hU.1)
        nlinarith [hU.1]
      have hterm2_lt :
          -U.1 * Real.log (I / U.1) <
            a * (-U₁.1 * Real.log (I₁ / U₁.1)) + b * (-U₂.1 * Real.log (I₂ / U₂.1)) :=
        hlog_lt.trans_le (by simpa [hUρ] using hpersp.1)
      simp only [smul_eq_mul]
      nlinarith
  · -- Densities differ: `ρ * log ρ` is strictly convex.
    have hterm1_lt :
        U.1 * Real.log U.1 < a * (U₁.1 * Real.log U₁.1) + b * (U₂.1 * Real.log U₂.1) := by
      have hc := strictConvexOn_mul_log_Ioi.2 hU₁.1 hU₂.1 hρ_eq ha hb hab
      simpa [smul_eq_mul, hUρ] using hc
    simp only [smul_eq_mul]
    nlinarith

end ConservativeStrictConvexity

/-! ### Rankine–Hugoniot Normal Shock Relations and Strict Entropy Production -/

section NormalShockEntropy

/-- Rankine–Hugoniot density compression ratio across a normal shock of Mach number $M$:
\[
  \frac{\rho_2}{\rho_1} = \frac{(\gamma + 1) M^2}{(\gamma - 1) M^2 + 2}.
\] -/
def normalShockDensityRatio (γ M : ℝ) : ℝ :=
  (γ + 1) * M ^ 2 / ((γ - 1) * M ^ 2 + 2)

/-- Definitional unfolding of `normalShockDensityRatio`. -/
theorem normalShockDensityRatio_def (γ M : ℝ) :
    normalShockDensityRatio γ M = (γ + 1) * M ^ 2 / ((γ - 1) * M ^ 2 + 2) := rfl

/-- Rankine–Hugoniot pressure jump ratio across a normal shock of Mach number $M$:
\[
  \frac{p_2}{p_1} = \frac{2 \gamma M^2 - (\gamma - 1)}{\gamma + 1}.
\] -/
def normalShockPressureRatio (γ M : ℝ) : ℝ :=
  (2 * γ * M ^ 2 - (γ - 1)) / (γ + 1)

/-- Definitional unfolding of `normalShockPressureRatio`. -/
theorem normalShockPressureRatio_def (γ M : ℝ) :
    normalShockPressureRatio γ M = (2 * γ * M ^ 2 - (γ - 1)) / (γ + 1) := rfl

/-- Dimensionless specific thermodynamic entropy jump across a normal shock of Mach number $M$:
\[
  \Delta s_{\mathrm{phys}}(\gamma, M) =
  \log\!\left(\frac{p_2}{p_1}\right) - \gamma \log\!\left(\frac{\rho_2}{\rho_1}\right).
\] -/
def normalShockEntropyLogJump (γ M : ℝ) : ℝ :=
  Real.log (normalShockPressureRatio γ M) - γ * Real.log (normalShockDensityRatio γ M)

/-- Definitional unfolding of `normalShockEntropyLogJump`. -/
theorem normalShockEntropyLogJump_def (γ M : ℝ) :
    normalShockEntropyLogJump γ M =
      Real.log (normalShockPressureRatio γ M) - γ * Real.log (normalShockDensityRatio γ M) := rfl

/-- At sonic Mach number $M = 1$, the normal shock density ratio equals $1$. -/
@[simp, grind =]
theorem normalShockDensityRatio_one {γ : ℝ} (hγ : γ + 1 ≠ 0) :
    normalShockDensityRatio γ 1 = 1 := by
  rw [normalShockDensityRatio_def]
  have hden : (γ - 1) * 1 ^ 2 + 2 = γ + 1 := by ring
  rw [hden, one_pow, mul_one, div_self hγ]

/-- At sonic Mach number $M = 1$, the normal shock pressure ratio equals $1$. -/
@[simp, grind =]
theorem normalShockPressureRatio_one {γ : ℝ} (hγ : γ + 1 ≠ 0) :
    normalShockPressureRatio γ 1 = 1 := by
  rw [normalShockPressureRatio_def]
  have hnum : 2 * γ * 1 ^ 2 - (γ - 1) = γ + 1 := by ring
  rw [hnum, div_self hγ]

/-- At sonic Mach number $M = 1$, the normal shock entropy jump vanishes. -/
@[simp, grind =]
theorem normalShockEntropyLogJump_one {γ : ℝ} (hγ : γ + 1 ≠ 0) :
    normalShockEntropyLogJump γ 1 = 0 := by
  rw [normalShockEntropyLogJump_def, normalShockPressureRatio_one hγ,
    normalShockDensityRatio_one hγ, Real.log_one]
  ring

/-- Across any supersonic normal shock ($M > 1$, $\gamma > 1$), the density ratio is strictly
greater than $1$. -/
theorem normalShockDensityRatio_gt_one {γ M : ℝ} (hγ : 1 < γ) (hM : 1 < M) :
    1 < normalShockDensityRatio γ M := by
  rw [normalShockDensityRatio_def]
  have hM2 : 1 < M ^ 2 := by nlinarith
  have hden : 0 < (γ - 1) * M ^ 2 + 2 := by nlinarith
  rw [one_lt_div hden]
  nlinarith

/-- Across any supersonic normal shock ($M > 1$, $\gamma > 1$), the density ratio is strictly
bounded above by the strong-shock compression limit $(\gamma + 1) / (\gamma - 1)$. -/
theorem normalShockDensityRatio_lt_limit {γ M : ℝ} (hγ : 1 < γ) (hM : 1 < M) :
    normalShockDensityRatio γ M < (γ + 1) / (γ - 1) := by
  rw [normalShockDensityRatio_def]
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hM2 : 0 < M ^ 2 := by positivity
  have hden : 0 < (γ - 1) * M ^ 2 + 2 := by positivity
  rw [div_lt_div_iff₀ hden hγ1]
  nlinarith

/-- Across any supersonic normal shock ($M > 1$, $\gamma > 1$), the pressure ratio is strictly
greater than $1$. -/
theorem normalShockPressureRatio_gt_one {γ M : ℝ} (hγ : 1 < γ) (hM : 1 < M) :
    1 < normalShockPressureRatio γ M := by
  rw [normalShockPressureRatio_def]
  have hM2 : 1 < M ^ 2 := by nlinarith
  have hden : 0 < γ + 1 := by linarith
  rw [one_lt_div hden]
  nlinarith

/-- Exact Rankine–Hugoniot adiabat relating the density and pressure ratios for all $\gamma > 1$
and $M > 1$:
\[
  \frac{\rho_2}{\rho_1} =
  \frac{(\gamma + 1)(p_2 / p_1) + (\gamma - 1)}{(\gamma - 1)(p_2 / p_1) + (\gamma + 1)}.
\] -/
theorem normalShock_hugoniot_eq {γ M : ℝ} (hγ : 1 < γ) (hM : 1 < M) :
    normalShockDensityRatio γ M =
      ((γ + 1) * normalShockPressureRatio γ M + (γ - 1)) /
        ((γ - 1) * normalShockPressureRatio γ M + (γ + 1)) := by
  rw [normalShockDensityRatio_def, normalShockPressureRatio_def]
  have hγp : γ + 1 ≠ 0 := by linarith
  have hden1 : (γ - 1) * M ^ 2 + 2 ≠ 0 := by nlinarith
  have hden2 : (γ - 1) * ((2 * γ * M ^ 2 - (γ - 1)) / (γ + 1)) + (γ + 1) ≠ 0 := by
    have hpos : 0 < (2 * γ * M ^ 2 - (γ - 1)) / (γ + 1) :=
      lt_trans zero_lt_one (by simpa [normalShockPressureRatio_def] using
        normalShockPressureRatio_gt_one hγ hM)
    nlinarith
  rw [div_eq_div_iff hden1 hden2]
  field_simp [hγp]
  ring

/-- Auxiliary derivative formula for the normal-shock entropy jump as a function of $s = M^2$:
for $\gamma > 1$ and $s > 1$,
\[
  \frac{d}{ds}\!\left[\log\!\left(\frac{2\gamma s - (\gamma - 1)}{\gamma + 1}\right)
  - \gamma \log\!\left(\frac{(\gamma + 1)s}{(\gamma - 1)s + 2}\right)\right]
  = \frac{2 \gamma (\gamma - 1) (s - 1)^2}
      {s \bigl(2\gamma s - (\gamma - 1)\bigr)\bigl((\gamma - 1)s + 2\bigr)} > 0.
\] -/
private theorem hasDerivAt_normalShockEntropyLogJump_sq {γ s : ℝ}
    (hγ : 1 < γ) (hs : 1 ≤ s) :
    HasDerivAt
      (fun t ↦ Real.log ((2 * γ * t - (γ - 1)) / (γ + 1)) -
        γ * Real.log ((γ + 1) * t / ((γ - 1) * t + 2)))
      (2 * γ * (γ - 1) * (s - 1) ^ 2 /
        (s * (2 * γ * s - (γ - 1)) * ((γ - 1) * s + 2))) s := by
  have hs0 : 0 < s := by linarith
  have hγp : 0 < γ + 1 := by linarith
  have hnumP : 0 < 2 * γ * s - (γ - 1) := by nlinarith
  have hdenR : 0 < (γ - 1) * s + 2 := by nlinarith
  have hP_pos : 0 < (2 * γ * s - (γ - 1)) / (γ + 1) := div_pos hnumP hγp
  have hR_pos : 0 < (γ + 1) * s / ((γ - 1) * s + 2) := div_pos (mul_pos hγp hs0) hdenR
  have hdP : HasDerivAt (fun t ↦ (2 * γ * t - (γ - 1)) / (γ + 1)) (2 * γ / (γ + 1)) s := by
    have h1 : HasDerivAt (fun t ↦ 2 * γ * t - (γ - 1)) (2 * γ) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 * γ)).sub_const (γ - 1)
    exact h1.div_const (γ + 1)
  have hdR : HasDerivAt (fun t ↦ (γ + 1) * t / ((γ - 1) * t + 2))
      (2 * (γ + 1) / ((γ - 1) * s + 2) ^ 2) s := by
    have hnum : HasDerivAt (fun t ↦ (γ + 1) * t) (γ + 1) s := by
      simpa using (hasDerivAt_id s).const_mul (γ + 1)
    have hden : HasDerivAt (fun t ↦ (γ - 1) * t + 2) (γ - 1) s := by
      simpa using ((hasDerivAt_id s).const_mul (γ - 1)).add_const 2
    have hq := hnum.div hden hdenR.ne'
    refine hq.congr_deriv ?_
    field_simp [hdenR.ne']
    ring
  have hdlogP := hdP.log hP_pos.ne'
  have hdlogR := (hdR.log hR_pos.ne').const_mul γ
  refine (hdlogP.sub hdlogR).congr_deriv ?_
  field_simp [hs0.ne', hγp.ne', hnumP.ne', hdenR.ne']
  ring

/-- **Second Law of Thermodynamics Across Supersonic Normal Shocks**:
For every polytropic ideal gas with $\gamma > 1$ and every supersonic Mach number $M > 1$, the
physical specific entropy strictly increases across the Rankine–Hugoniot normal shock:
\[
  \log\!\left(\frac{p_2}{p_1}\right) - \gamma \log\!\left(\frac{\rho_2}{\rho_1}\right) > 0,
\]
equivalently $\frac{p_2}{\rho_2^\gamma} > \frac{p_1}{\rho_1^\gamma}$. -/
theorem normalShockEntropyLogJump_pos {γ M : ℝ} (hγ : 1 < γ) (hM : 1 < M) :
    0 < normalShockEntropyLogJump γ M := by
  let g : ℝ → ℝ := fun t ↦
    Real.log ((2 * γ * t - (γ - 1)) / (γ + 1)) -
      γ * Real.log ((γ + 1) * t / ((γ - 1) * t + 2))
  have hg1 : g 1 = 0 := by
    have hγp : γ + 1 ≠ 0 := by linarith
    simpa [g, normalShockEntropyLogJump_def, normalShockPressureRatio_def,
      normalShockDensityRatio_def] using normalShockEntropyLogJump_one hγp
  have hgM : g (M ^ 2) = normalShockEntropyLogJump γ M := rfl
  have hM2 : 1 < M ^ 2 := by nlinarith
  have hmono : StrictMonoOn g (Set.Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ ?_
    · intro t ht
      exact (hasDerivAt_normalShockEntropyLogJump_sq hγ ht).continuousAt.continuousWithinAt
    · intro t ht
      simp only [interior_Ici, Set.mem_Ioi] at ht
      rw [(hasDerivAt_normalShockEntropyLogJump_sq hγ ht.le).deriv]
      have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
      have ht1 : 0 < t - 1 := sub_pos.mpr ht
      have hnumP : 0 < 2 * γ * t - (γ - 1) := by nlinarith
      have hdenR : 0 < (γ - 1) * t + 2 := by nlinarith
      positivity
  rw [← hgM, ← hg1]
  exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hM2.le) hM2

/-- Strict monotonicity of the normal-shock entropy jump with respect to Mach number $M > 1$. -/
theorem normalShockEntropyLogJump_strictMono {γ M₁ M₂ : ℝ}
    (hγ : 1 < γ) (hM₁ : 1 ≤ M₁) (h12 : M₁ < M₂) :
    normalShockEntropyLogJump γ M₁ < normalShockEntropyLogJump γ M₂ := by
  let g : ℝ → ℝ := fun t ↦
    Real.log ((2 * γ * t - (γ - 1)) / (γ + 1)) -
      γ * Real.log ((γ + 1) * t / ((γ - 1) * t + 2))
  have hmono : StrictMonoOn g (Set.Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ ?_
    · intro t ht
      exact (hasDerivAt_normalShockEntropyLogJump_sq hγ ht).continuousAt.continuousWithinAt
    · intro t ht
      simp only [interior_Ici, Set.mem_Ioi] at ht
      rw [(hasDerivAt_normalShockEntropyLogJump_sq hγ ht.le).deriv]
      have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
      have ht1 : 0 < t - 1 := sub_pos.mpr ht
      have hnumP : 0 < 2 * γ * t - (γ - 1) := by nlinarith
      have hdenR : 0 < (γ - 1) * t + 2 := by nlinarith
      positivity
  have h1 : 1 ≤ M₁ ^ 2 := by nlinarith
  have hlt : M₁ ^ 2 < M₂ ^ 2 := by nlinarith
  exact hmono h1 (h1.trans hlt.le) hlt

/-- **Mathematical Specific Entropy Drop Across a Supersonic Normal Shock**:
When $(\rho_2, p_2) = (\rho_1 \cdot \frac{\rho_2}{\rho_1}, p_1 \cdot \frac{p_2}{p_1})$ is the
Rankine–Hugoniot post-shock state of a supersonic normal shock ($M > 1$, $\gamma > 1$,
$\rho_1, p_1 > 0$), the mathematical specific entropy strictly decreases:
\[
  s_{\mathrm{ideal}}(\gamma, \rho_2, p_2) =
  s_{\mathrm{ideal}}(\gamma, \rho_1, p_1) - \Delta s_{\mathrm{phys}}(\gamma, M)
  < s_{\mathrm{ideal}}(\gamma, \rho_1, p_1).
\] -/
theorem idealGasSpecificEntropy_normalShock_eq {γ ρ₁ p₁ M : ℝ}
    (hγ : 1 < γ) (hρ₁ : 0 < ρ₁) (hp₁ : 0 < p₁) (hM : 1 < M) :
    idealGasSpecificEntropy γ (ρ₁ * normalShockDensityRatio γ M)
        (p₁ * normalShockPressureRatio γ M) =
      idealGasSpecificEntropy γ ρ₁ p₁ - normalShockEntropyLogJump γ M := by
  have hR : 0 < normalShockDensityRatio γ M :=
    lt_trans zero_lt_one (normalShockDensityRatio_gt_one hγ hM)
  have hP : 0 < normalShockPressureRatio γ M :=
    lt_trans zero_lt_one (normalShockPressureRatio_gt_one hγ hM)
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hρ₁g : 0 < ρ₁ ^ γ := Real.rpow_pos_of_pos hρ₁ γ
  have hRg : 0 < (normalShockDensityRatio γ M) ^ γ := Real.rpow_pos_of_pos hR γ
  rw [idealGasSpecificEntropy_def, idealGasSpecificEntropy_def, normalShockEntropyLogJump_def,
    Real.mul_rpow hρ₁.le hR.le,
    Real.log_div (mul_pos hp₁ hP).ne' (mul_pos hγ1 (mul_pos hρ₁g hRg)).ne',
    Real.log_div hp₁.ne' (mul_pos hγ1 hρ₁g).ne',
    Real.log_mul hp₁.ne' hP.ne',
    Real.log_mul hγ1.ne' (mul_pos hρ₁g hRg).ne',
    Real.log_mul hρ₁g.ne' hRg.ne',
    Real.log_mul hγ1.ne' hρ₁g.ne',
    Real.log_rpow hR]
  ring

/-- Strict inequality corollary: the mathematical specific entropy is strictly lower behind every
supersonic normal shock ($M > 1$, $\gamma > 1$), guaranteeing nonzero entropy production
$|s_2 - s_1| > 0$. -/
theorem idealGasSpecificEntropy_normalShock_lt {γ ρ₁ p₁ M : ℝ}
    (hγ : 1 < γ) (hρ₁ : 0 < ρ₁) (hp₁ : 0 < p₁) (hM : 1 < M) :
    idealGasSpecificEntropy γ (ρ₁ * normalShockDensityRatio γ M)
        (p₁ * normalShockPressureRatio γ M) <
      idealGasSpecificEntropy γ ρ₁ p₁ := by
  rw [idealGasSpecificEntropy_normalShock_eq hγ hρ₁ hp₁ hM]
  linarith [normalShockEntropyLogJump_pos hγ hM]

end NormalShockEntropy

end CompressibleEuler
