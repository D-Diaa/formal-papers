module

public import PaperLib.Optimization.BranchFlow.Basic
public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Complex AC Pi-Section Branch Model, Ideal Transformers, and Lifted Conic Relations

Domain-agnostic complex alternating-current (AC) $\Pi$-section branch model with a sending-end
ideal phase-shifting tap transformer (`tap : E → ℂ`), series impedance/admittance (`z y : E → ℂ`),
and sending/receiving shunt admittances (`yShFrom yShTo : E → ℂ`) over directed branches
`fromNode toNode : E → V`:

1. **Complex $\Pi$-section currents, powers, and exact circuit identities**:
   shunt currents (`Optimization.piShuntCurrentFrom`, `Optimization.piShuntCurrentTo`),
   series currents (`Optimization.piSeriesCurrentFrom`, `Optimization.piSeriesCurrentTo`),
   total terminal currents (`Optimization.piTotalCurrentFrom`, `Optimization.piTotalCurrentTo`),
   series powers (`Optimization.piSeriesPowerFrom`, `Optimization.piSeriesPowerTo`),
   total terminal powers (`Optimization.piTotalPowerFrom`, `Optimization.piTotalPowerTo`),
   series current antisymmetry (`Optimization.piSeriesCurrentTo_eq_neg_piSeriesCurrentFrom`),
   complex Ohm voltage drop (`Optimization.piOhm_voltage_eq`), and shunt-plus-series power
   decompositions (`Optimization.piTotalPowerFrom_eq_shunt_add_series`,
   `Optimization.piTotalPowerTo_eq_shunt_add_series`).
2. **Lifted quadratic variables, BIM identities, and BFM equations**:
   lifted voltage magnitudes squared (`Optimization.liftedVoltageMagSq`), lifted voltage pairs
   (`Optimization.liftedVoltagePair`), lifted series current magnitudes squared
   (`Optimization.liftedCurrentMagSq`), bus-injection model (BIM) power identities
   (`Optimization.piSeriesPowerFrom_eq_bim`, `Optimization.piSeriesPowerTo_eq_bim`),
   branch-flow model (BFM) Ohm voltage-drop, loss, and hyperbolic identities
   (`Optimization.piBfmOhm_eq`, `Optimization.piSeriesPower_add_eq_loss`,
   `Optimization.piSeriesPowerFrom_normSq_eq`), and exact lifted total current formulas
   (`Optimization.piLiftedTotalCurrentFrom_eq`, `Optimization.piLiftedTotalCurrentTo_eq`).
3. **Current and lifted-current bounds**:
   sending/receiving and combined series current limits (`Optimization.piSeriesCurrentMaxFrom`,
   `Optimization.piSeriesCurrentMaxTo`, `Optimization.piSeriesCurrentMax`) together with total
   and series current norm and squared-norm bounds (`Optimization.piTotalCurrentFrom_norm_le`,
   `Optimization.piTotalCurrentTo_norm_le`, `Optimization.piLiftedTotalCurrentFrom_le`,
   `Optimization.piLiftedTotalCurrentTo_le`, `Optimization.piSeriesCurrent_norm_le`,
   `Optimization.piLiftedSeriesCurrent_le`).
4. **Hermitian PSD cone, complex rotated second-order cone, and 4D lifted nonlinear cuts**:
   $2 \times 2$ Hermitian matrix constructor (`Optimization.twoByTwoHermitian`), Sylvester/Fejér
   characterization (`Optimization.posSemidef_twoByTwoHermitian_iff`), complex rotated SOC
   equivalence (`Optimization.mem_rotatedSecondOrderCone_complex_iff`), voltage box and angle
   difference bounds (`Optimization.liftedVoltagePair_box_bounds`,
   `Optimization.liftedVoltagePair_angle_bounds`), and the 4D Lifted Nonlinear Cuts
   (`Optimization.IsLiftedNonlinearCut4D`, `Optimization.liftedVoltagePair_isLiftedNonlinearCut4D`).
5. **Bridges to real DistFlow and non-vacuity benchmarks**:
   exact reductions to `Optimization.IsDistFlowOhm` (`Optimization.isDistFlowOhm_of_piSection`),
   `Optimization.IsBranchACExact` (`Optimization.isBranchACExact_of_piSection`),
   `Optimization.IsBranchSOCPRelaxed`, and `Optimization.nodalNetBranchFlow` when `tap = 1` and
   `yShFrom = yShTo = 0`, alongside a concrete non-unit complex-tap $\Pi$-section benchmark
   (`Optimization.piSection_twoBus_transformer_witness`).

## Main declarations

- `Optimization.piShuntCurrentFrom`, `Optimization.piShuntCurrentTo`,
  `Optimization.piSeriesCurrentFrom`, `Optimization.piSeriesCurrentTo`,
  `Optimization.piTotalCurrentFrom`, `Optimization.piTotalCurrentTo`,
  `Optimization.piSeriesPowerFrom`, `Optimization.piSeriesPowerTo`,
  `Optimization.piTotalPowerFrom`, `Optimization.piTotalPowerTo`.
- `Optimization.piSeriesCurrentTo_eq_neg_piSeriesCurrentFrom`, `Optimization.piOhm_voltage_eq`,
  `Optimization.piTotalPowerFrom_eq_shunt_add_series`,
  `Optimization.piTotalPowerTo_eq_shunt_add_series`.
- `Optimization.liftedVoltageMagSq`, `Optimization.liftedVoltagePair`,
  `Optimization.liftedCurrentMagSq`, `Optimization.piSeriesPowerFrom_eq_bim`,
  `Optimization.piSeriesPowerTo_eq_bim`, `Optimization.piBfmOhm_eq`,
  `Optimization.piSeriesPower_add_eq_loss`, `Optimization.piSeriesPowerFrom_normSq_eq`,
  `Optimization.piLiftedTotalCurrentFrom_eq`, `Optimization.piLiftedTotalCurrentTo_eq`.
- `Optimization.piSeriesCurrentMaxFrom`, `Optimization.piSeriesCurrentMaxTo`,
  `Optimization.piSeriesCurrentMax`, `Optimization.piTotalCurrentFrom_norm_le`,
  `Optimization.piTotalCurrentTo_norm_le`, `Optimization.piLiftedTotalCurrentFrom_le`,
  `Optimization.piLiftedTotalCurrentTo_le`, `Optimization.piSeriesCurrent_norm_le`,
  `Optimization.piLiftedSeriesCurrent_le`.
- `Optimization.twoByTwoHermitian`, `Optimization.posSemidef_twoByTwoHermitian_iff`,
  `Optimization.mem_rotatedSecondOrderCone_complex_iff`, `Optimization.IsLiftedNonlinearCut4D`,
  `Optimization.liftedVoltagePair_box_bounds`, `Optimization.liftedVoltagePair_angle_bounds`,
  `Optimization.liftedVoltagePair_isLiftedNonlinearCut4D`.
- `Optimization.isDistFlowOhm_of_piSection`, `Optimization.isBranchACExact_of_piSection`,
  `Optimization.piSection_twoBus_transformer_witness`.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace Optimization

/-! ### 1. Complex Pi-Section Branch Currents, Powers, and Exact Circuit Identities -/

section PiCircuit
variable {V E : Type*}

private lemma complex_ofReal_normSq_eq (z : ℂ) :
    (Complex.normSq z : ℂ) = z * star z := by
  apply Complex.ext
  · simp [Complex.normSq_apply]
  · simp [Complex.normSq_apply]; ring

private lemma complex_normSq_star (z : ℂ) :
    Complex.normSq (star z) = Complex.normSq z := by
  simp [Complex.normSq_apply]

private lemma complex_normSq_sub_eq (w₁ w₂ : ℂ) :
    Complex.normSq (w₁ - w₂) =
      Complex.normSq w₁ - 2 * (w₁ * star w₂).re + Complex.normSq w₂ := by
  simp [Complex.normSq_apply]; ring

private lemma complex_normSq_add_eq (w₁ w₂ : ℂ) :
    Complex.normSq (w₁ + w₂) =
      Complex.normSq w₁ + 2 * (w₁ * star w₂).re + Complex.normSq w₂ := by
  simp [Complex.normSq_apply]; ring

/-- Sending-end shunt current `yShFrom e * (u (fromNode e) / tap e)` inside the $\Pi$-section
on the secondary side of the sending-end ideal transformer. -/
noncomputable def piShuntCurrentFrom (fromNode : E → V) (tap yShFrom : E → ℂ)
    (u : V → ℂ) (e : E) : ℂ :=
  yShFrom e * (u (fromNode e) / tap e)

theorem piShuntCurrentFrom_def (fromNode : E → V) (tap yShFrom : E → ℂ) (u : V → ℂ) :
    piShuntCurrentFrom fromNode tap yShFrom u = fun e ↦ yShFrom e * (u (fromNode e) / tap e) :=
  rfl

@[simp, grind =] theorem piShuntCurrentFrom_apply (fromNode : E → V) (tap yShFrom : E → ℂ)
    (u : V → ℂ) (e : E) :
    piShuntCurrentFrom fromNode tap yShFrom u e = yShFrom e * (u (fromNode e) / tap e) := rfl

/-- Receiving-end shunt current `yShTo e * u (toNode e)` leaving bus `toNode e`. -/
def piShuntCurrentTo (toNode : E → V) (yShTo : E → ℂ) (u : V → ℂ) (e : E) : ℂ :=
  yShTo e * u (toNode e)

theorem piShuntCurrentTo_def (toNode : E → V) (yShTo : E → ℂ) (u : V → ℂ) :
    piShuntCurrentTo toNode yShTo u = fun e ↦ yShTo e * u (toNode e) := rfl

@[simp, grind =] theorem piShuntCurrentTo_apply (toNode : E → V) (yShTo : E → ℂ)
    (u : V → ℂ) (e : E) :
    piShuntCurrentTo toNode yShTo u e = yShTo e * u (toNode e) := rfl

/-- Sending-end series branch current `y e * (u (fromNode e) / tap e - u (toNode e))`. -/
noncomputable def piSeriesCurrentFrom (fromNode toNode : E → V) (tap y : E → ℂ)
    (u : V → ℂ) (e : E) : ℂ :=
  y e * (u (fromNode e) / tap e - u (toNode e))

theorem piSeriesCurrentFrom_def (fromNode toNode : E → V) (tap y : E → ℂ) (u : V → ℂ) :
    piSeriesCurrentFrom fromNode toNode tap y u =
      fun e ↦ y e * (u (fromNode e) / tap e - u (toNode e)) := rfl

@[simp, grind =] theorem piSeriesCurrentFrom_apply (fromNode toNode : E → V) (tap y : E → ℂ)
    (u : V → ℂ) (e : E) :
    piSeriesCurrentFrom fromNode toNode tap y u e =
      y e * (u (fromNode e) / tap e - u (toNode e)) := rfl

/-- Receiving-end series branch current `y e * (u (toNode e) - u (fromNode e) / tap e)`. -/
noncomputable def piSeriesCurrentTo (fromNode toNode : E → V) (tap y : E → ℂ)
    (u : V → ℂ) (e : E) : ℂ :=
  y e * (u (toNode e) - u (fromNode e) / tap e)

theorem piSeriesCurrentTo_def (fromNode toNode : E → V) (tap y : E → ℂ) (u : V → ℂ) :
    piSeriesCurrentTo fromNode toNode tap y u =
      fun e ↦ y e * (u (toNode e) - u (fromNode e) / tap e) := rfl

@[simp, grind =] theorem piSeriesCurrentTo_apply (fromNode toNode : E → V) (tap y : E → ℂ)
    (u : V → ℂ) (e : E) :
    piSeriesCurrentTo fromNode toNode tap y u e =
      y e * (u (toNode e) - u (fromNode e) / tap e) := rfl

/-- Total complex current leaving sending bus `fromNode e` into branch `e`, obtained by
reflecting the $\Pi$-section sending current across the ideal transformer `tap e`. -/
noncomputable def piTotalCurrentFrom (fromNode toNode : E → V) (tap y yShFrom : E → ℂ)
    (u : V → ℂ) (e : E) : ℂ :=
  (piShuntCurrentFrom fromNode tap yShFrom u e +
    piSeriesCurrentFrom fromNode toNode tap y u e) / star (tap e)

theorem piTotalCurrentFrom_def (fromNode toNode : E → V) (tap y yShFrom : E → ℂ)
    (u : V → ℂ) :
    piTotalCurrentFrom fromNode toNode tap y yShFrom u = fun e ↦
      (piShuntCurrentFrom fromNode tap yShFrom u e +
        piSeriesCurrentFrom fromNode toNode tap y u e) / star (tap e) := rfl

@[simp, grind =] theorem piTotalCurrentFrom_apply (fromNode toNode : E → V) (tap y yShFrom : E → ℂ)
    (u : V → ℂ) (e : E) :
    piTotalCurrentFrom fromNode toNode tap y yShFrom u e =
      (piShuntCurrentFrom fromNode tap yShFrom u e +
        piSeriesCurrentFrom fromNode toNode tap y u e) / star (tap e) := rfl

/-- Total complex current leaving receiving bus `toNode e` into branch `e`. -/
noncomputable def piTotalCurrentTo (fromNode toNode : E → V) (tap y yShTo : E → ℂ)
    (u : V → ℂ) (e : E) : ℂ :=
  piShuntCurrentTo toNode yShTo u e + piSeriesCurrentTo fromNode toNode tap y u e

theorem piTotalCurrentTo_def (fromNode toNode : E → V) (tap y yShTo : E → ℂ)
    (u : V → ℂ) :
    piTotalCurrentTo fromNode toNode tap y yShTo u = fun e ↦
      piShuntCurrentTo toNode yShTo u e + piSeriesCurrentTo fromNode toNode tap y u e := rfl

@[simp, grind =] theorem piTotalCurrentTo_apply (fromNode toNode : E → V) (tap y yShTo : E → ℂ)
    (u : V → ℂ) (e : E) :
    piTotalCurrentTo fromNode toNode tap y yShTo u e =
      piShuntCurrentTo toNode yShTo u e + piSeriesCurrentTo fromNode toNode tap y u e := rfl

/-- Complex power entering the series element of branch `e` at the sending internal terminal. -/
noncomputable def piSeriesPowerFrom (fromNode toNode : E → V) (tap y : E → ℂ)
    (u : V → ℂ) (e : E) : ℂ :=
  (u (fromNode e) / tap e) * star (piSeriesCurrentFrom fromNode toNode tap y u e)

theorem piSeriesPowerFrom_def (fromNode toNode : E → V) (tap y : E → ℂ) (u : V → ℂ) :
    piSeriesPowerFrom fromNode toNode tap y u = fun e ↦
      (u (fromNode e) / tap e) * star (piSeriesCurrentFrom fromNode toNode tap y u e) := rfl

@[simp, grind =] theorem piSeriesPowerFrom_apply (fromNode toNode : E → V) (tap y : E → ℂ)
    (u : V → ℂ) (e : E) :
    piSeriesPowerFrom fromNode toNode tap y u e =
      (u (fromNode e) / tap e) * star (piSeriesCurrentFrom fromNode toNode tap y u e) := rfl

/-- Complex power entering the series element of branch `e` at the receiving bus `toNode e`. -/
noncomputable def piSeriesPowerTo (fromNode toNode : E → V) (tap y : E → ℂ)
    (u : V → ℂ) (e : E) : ℂ :=
  u (toNode e) * star (piSeriesCurrentTo fromNode toNode tap y u e)

theorem piSeriesPowerTo_def (fromNode toNode : E → V) (tap y : E → ℂ) (u : V → ℂ) :
    piSeriesPowerTo fromNode toNode tap y u = fun e ↦
      u (toNode e) * star (piSeriesCurrentTo fromNode toNode tap y u e) := rfl

@[simp, grind =] theorem piSeriesPowerTo_apply (fromNode toNode : E → V) (tap y : E → ℂ)
    (u : V → ℂ) (e : E) :
    piSeriesPowerTo fromNode toNode tap y u e =
      u (toNode e) * star (piSeriesCurrentTo fromNode toNode tap y u e) := rfl

/-- Total complex apparent power leaving sending bus `fromNode e` along branch `e`. -/
noncomputable def piTotalPowerFrom (fromNode toNode : E → V) (tap y yShFrom : E → ℂ)
    (u : V → ℂ) (e : E) : ℂ :=
  u (fromNode e) * star (piTotalCurrentFrom fromNode toNode tap y yShFrom u e)

theorem piTotalPowerFrom_def (fromNode toNode : E → V) (tap y yShFrom : E → ℂ)
    (u : V → ℂ) :
    piTotalPowerFrom fromNode toNode tap y yShFrom u = fun e ↦
      u (fromNode e) * star (piTotalCurrentFrom fromNode toNode tap y yShFrom u e) := rfl

@[simp, grind =] theorem piTotalPowerFrom_apply (fromNode toNode : E → V) (tap y yShFrom : E → ℂ)
    (u : V → ℂ) (e : E) :
    piTotalPowerFrom fromNode toNode tap y yShFrom u e =
      u (fromNode e) * star (piTotalCurrentFrom fromNode toNode tap y yShFrom u e) := rfl

/-- Total complex apparent power leaving receiving bus `toNode e` along branch `e`. -/
noncomputable def piTotalPowerTo (fromNode toNode : E → V) (tap y yShTo : E → ℂ)
    (u : V → ℂ) (e : E) : ℂ :=
  u (toNode e) * star (piTotalCurrentTo fromNode toNode tap y yShTo u e)

theorem piTotalPowerTo_def (fromNode toNode : E → V) (tap y yShTo : E → ℂ)
    (u : V → ℂ) :
    piTotalPowerTo fromNode toNode tap y yShTo u = fun e ↦
      u (toNode e) * star (piTotalCurrentTo fromNode toNode tap y yShTo u e) := rfl

@[simp, grind =] theorem piTotalPowerTo_apply (fromNode toNode : E → V) (tap y yShTo : E → ℂ)
    (u : V → ℂ) (e : E) :
    piTotalPowerTo fromNode toNode tap y yShTo u e =
      u (toNode e) * star (piTotalCurrentTo fromNode toNode tap y yShTo u e) := rfl

/-- Series current antisymmetry: `piSeriesCurrentTo` is the exact negation of
`piSeriesCurrentFrom`. -/
theorem piSeriesCurrentTo_eq_neg_piSeriesCurrentFrom (fromNode toNode : E → V)
    (tap y : E → ℂ) (u : V → ℂ) (e : E) :
    piSeriesCurrentTo fromNode toNode tap y u e =
      -piSeriesCurrentFrom fromNode toNode tap y u e := by
  simp only [piSeriesCurrentTo_apply, piSeriesCurrentFrom_apply]
  ring

/-- Complex $\Pi$-section Ohm voltage-drop relation across the series element when `z e ≠ 0` and
`y e = (z e)⁻¹`. -/
theorem piOhm_voltage_eq {fromNode toNode : E → V} {tap z y : E → ℂ} {u : V → ℂ} {e : E}
    (hz : z e ≠ 0) (hy : y e = (z e)⁻¹) :
    u (toNode e) =
      u (fromNode e) / tap e - z e * piSeriesCurrentFrom fromNode toNode tap y u e := by
  rw [piSeriesCurrentFrom_apply, hy, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
  ring

/-- Admittance-matrix expansion of `piTotalCurrentFrom` in terms of `u (fromNode e)` and
`u (toNode e)`. -/
theorem piTotalCurrentFrom_eq_ybus (fromNode toNode : E → V) (tap y yShFrom : E → ℂ)
    (u : V → ℂ) (e : E) :
    piTotalCurrentFrom fromNode toNode tap y yShFrom u e =
      ((y e + yShFrom e) / (Complex.normSq (tap e) : ℂ)) * u (fromNode e) -
        (y e / star (tap e)) * u (toNode e) := by
  rw [piTotalCurrentFrom_apply, piShuntCurrentFrom_apply, piSeriesCurrentFrom_apply,
    complex_ofReal_normSq_eq]
  have halg :
      (yShFrom e * (u (fromNode e) / tap e) +
          y e * (u (fromNode e) / tap e - u (toNode e))) / star (tap e) =
        ((y e + yShFrom e) * (u (fromNode e) / tap e)) / star (tap e) -
          (y e * u (toNode e)) / star (tap e) := by
    ring
  rw [halg, mul_div_assoc', div_div, mul_div_right_comm, mul_div_right_comm]

/-- Admittance-matrix expansion of `piTotalCurrentTo` in terms of `u (fromNode e)` and
`u (toNode e)`. -/
theorem piTotalCurrentTo_eq_ybus (fromNode toNode : E → V) (tap y yShTo : E → ℂ)
    (u : V → ℂ) (e : E) :
    piTotalCurrentTo fromNode toNode tap y yShTo u e =
      (y e + yShTo e) * u (toNode e) - (y e / tap e) * u (fromNode e) := by
  rw [piTotalCurrentTo_apply, piShuntCurrentTo_apply, piSeriesCurrentTo_apply]
  ring

/-- Decomposition of sending-end total complex power `piTotalPowerFrom` into sending-end shunt
power plus `piSeriesPowerFrom`. -/
theorem piTotalPowerFrom_eq_shunt_add_series (fromNode toNode : E → V)
    (tap y yShFrom : E → ℂ) (u : V → ℂ) (e : E) :
    piTotalPowerFrom fromNode toNode tap y yShFrom u e =
      (u (fromNode e) / tap e) * star (piShuntCurrentFrom fromNode tap yShFrom u e) +
        piSeriesPowerFrom fromNode toNode tap y u e := by
  rw [piTotalPowerFrom_apply, piTotalCurrentFrom_apply, piSeriesPowerFrom_apply,
    star_div₀, star_add, star_star, div_eq_mul_inv, mul_left_comm, ← div_eq_mul_inv]
  ring

/-- Decomposition of receiving-end total complex power `piTotalPowerTo` into receiving-end shunt
power plus `piSeriesPowerTo`. -/
theorem piTotalPowerTo_eq_shunt_add_series (fromNode toNode : E → V)
    (tap y yShTo : E → ℂ) (u : V → ℂ) (e : E) :
    piTotalPowerTo fromNode toNode tap y yShTo u e =
      u (toNode e) * star (piShuntCurrentTo toNode yShTo u e) +
        piSeriesPowerTo fromNode toNode tap y u e := by
  rw [piTotalPowerTo_apply, piTotalCurrentTo_apply, piSeriesPowerTo_apply, star_add]
  ring

end PiCircuit

/-! ### 2. Lifted Quadratic Variables, BIM Identities, and BFM Equations -/

section LiftedVariables
variable {V E : Type*}

/-- Lifted squared nodal voltage magnitude `Complex.normSq (u i)` at bus `i`. -/
noncomputable def liftedVoltageMagSq (u : V → ℂ) (i : V) : ℝ := Complex.normSq (u i)

theorem liftedVoltageMagSq_def (u : V → ℂ) :
    liftedVoltageMagSq u = fun i ↦ Complex.normSq (u i) := rfl

@[simp, grind =] theorem liftedVoltageMagSq_apply (u : V → ℂ) (i : V) :
    liftedVoltageMagSq u i = Complex.normSq (u i) := rfl

/-- Lifted nodal voltage bilinear product `u i * star (u j)` for bus pair `(i, j)`. -/
def liftedVoltagePair (u : V → ℂ) (i j : V) : ℂ := u i * star (u j)

theorem liftedVoltagePair_def (u : V → ℂ) :
    liftedVoltagePair u = fun i j ↦ u i * star (u j) := rfl

@[simp, grind =] theorem liftedVoltagePair_apply (u : V → ℂ) (i j : V) :
    liftedVoltagePair u i j = u i * star (u j) := rfl

/-- Diagonal identity `liftedVoltagePair u i i = liftedVoltageMagSq u i`. -/
theorem liftedVoltagePair_self (u : V → ℂ) (i : V) :
    liftedVoltagePair u i i = (liftedVoltageMagSq u i : ℂ) := by
  rw [liftedVoltagePair_apply, liftedVoltageMagSq_apply, complex_ofReal_normSq_eq]

/-- Conjugate symmetry `star (liftedVoltagePair u i j) = liftedVoltagePair u j i`. -/
theorem liftedVoltagePair_conj_symm (u : V → ℂ) (i j : V) :
    star (liftedVoltagePair u i j) = liftedVoltagePair u j i := by
  rw [liftedVoltagePair_apply, liftedVoltagePair_apply, star_mul, star_star, mul_comm]

/-- Rank-one modulus identity `Complex.normSq (liftedVoltagePair u i j) = W_ii * W_jj`. -/
theorem normSq_liftedVoltagePair (u : V → ℂ) (i j : V) :
    Complex.normSq (liftedVoltagePair u i j) =
      liftedVoltageMagSq u i * liftedVoltageMagSq u j := by
  rw [liftedVoltagePair_apply, liftedVoltageMagSq_apply, liftedVoltageMagSq_apply,
    Complex.normSq_mul, complex_normSq_star]

/-- Lifted squared series branch current magnitude `Complex.normSq (piSeriesCurrentFrom ...)`. -/
noncomputable def liftedCurrentMagSq (fromNode toNode : E → V) (tap y : E → ℂ)
    (u : V → ℂ) (e : E) : ℝ :=
  Complex.normSq (piSeriesCurrentFrom fromNode toNode tap y u e)

theorem liftedCurrentMagSq_def (fromNode toNode : E → V) (tap y : E → ℂ) (u : V → ℂ) :
    liftedCurrentMagSq fromNode toNode tap y u =
      fun e ↦ Complex.normSq (piSeriesCurrentFrom fromNode toNode tap y u e) := rfl

@[simp, grind =] theorem liftedCurrentMagSq_apply (fromNode toNode : E → V) (tap y : E → ℂ)
    (u : V → ℂ) (e : E) :
    liftedCurrentMagSq fromNode toNode tap y u e =
      Complex.normSq (piSeriesCurrentFrom fromNode toNode tap y u e) := rfl

/-- Lifted squared series current equals `Complex.normSq (piSeriesCurrentTo ...)`. -/
theorem liftedCurrentMagSq_eq_normSq_to (fromNode toNode : E → V) (tap y : E → ℂ)
    (u : V → ℂ) (e : E) :
    liftedCurrentMagSq fromNode toNode tap y u e =
      Complex.normSq (piSeriesCurrentTo fromNode toNode tap y u e) := by
  rw [liftedCurrentMagSq_apply, piSeriesCurrentTo_eq_neg_piSeriesCurrentFrom,
    Complex.normSq_neg]

/-- Bus-injection model (BIM) expression for sending-end series power `piSeriesPowerFrom`. -/
theorem piSeriesPowerFrom_eq_bim (fromNode toNode : E → V) (tap y : E → ℂ)
    (u : V → ℂ) (e : E) :
    piSeriesPowerFrom fromNode toNode tap y u e =
      star (y e) *
        ((liftedVoltageMagSq u (fromNode e) : ℂ) / (Complex.normSq (tap e) : ℂ) -
          liftedVoltagePair u (fromNode e) (toNode e) / tap e) := by
  rw [piSeriesPowerFrom_apply, piSeriesCurrentFrom_apply, liftedVoltageMagSq_apply,
    liftedVoltagePair_apply, complex_ofReal_normSq_eq, complex_ofReal_normSq_eq,
    star_mul, star_sub, star_div₀]
  have hsub : (u (fromNode e) / tap e) *
        (star (u (fromNode e)) / star (tap e) - star (u (toNode e))) =
      (u (fromNode e) * star (u (fromNode e))) / (tap e * star (tap e)) -
        (u (fromNode e) * star (u (toNode e))) / tap e := by
    rw [mul_sub, div_mul_div_comm, div_mul_eq_mul_div]
  calc
    (u (fromNode e) / tap e) *
        ((star (u (fromNode e)) / star (tap e) - star (u (toNode e))) * star (y e))
      = star (y e) * ((u (fromNode e) / tap e) *
          (star (u (fromNode e)) / star (tap e) - star (u (toNode e)))) := by ring
    _ = star (y e) *
          ((u (fromNode e) * star (u (fromNode e))) / (tap e * star (tap e)) -
            (u (fromNode e) * star (u (toNode e))) / tap e) := by rw [hsub]

/-- Bus-injection model (BIM) expression for receiving-end series power `piSeriesPowerTo`. -/
theorem piSeriesPowerTo_eq_bim (fromNode toNode : E → V) (tap y : E → ℂ)
    (u : V → ℂ) (e : E) :
    piSeriesPowerTo fromNode toNode tap y u e =
      star (y e) *
        ((liftedVoltageMagSq u (toNode e) : ℂ) -
          liftedVoltagePair u (toNode e) (fromNode e) / star (tap e)) := by
  rw [piSeriesPowerTo_apply, piSeriesCurrentTo_apply, liftedVoltageMagSq_apply,
    liftedVoltagePair_apply, complex_ofReal_normSq_eq, star_mul, star_sub, star_div₀]
  have hsub : u (toNode e) * (star (u (toNode e)) - star (u (fromNode e)) / star (tap e)) =
      u (toNode e) * star (u (toNode e)) -
        (u (toNode e) * star (u (fromNode e))) / star (tap e) := by
    rw [mul_sub, mul_div_assoc']
  calc
    u (toNode e) * ((star (u (toNode e)) - star (u (fromNode e)) / star (tap e)) * star (y e))
      = star (y e) *
          (u (toNode e) * (star (u (toNode e)) - star (u (fromNode e)) / star (tap e))) := by ring
    _ = star (y e) * (u (toNode e) * star (u (toNode e)) -
          (u (toNode e) * star (u (fromNode e))) / star (tap e)) := by rw [hsub]

/-- Branch-flow model (BFM) quadratic Ohm voltage-drop identity for a $\Pi$-section branch with
sending-end ideal transformer tap `tap e` and series impedance `z e`. -/
theorem piBfmOhm_eq {fromNode toNode : E → V} {tap z y : E → ℂ} {u : V → ℂ} {e : E}
    (hz : z e ≠ 0) (hy : y e = (z e)⁻¹) :
    liftedVoltageMagSq u (toNode e) =
      liftedVoltageMagSq u (fromNode e) / Complex.normSq (tap e) -
        2 * ((z e).re * (piSeriesPowerFrom fromNode toNode tap y u e).re +
          (z e).im * (piSeriesPowerFrom fromNode toNode tap y u e).im) +
        Complex.normSq (z e) * liftedCurrentMagSq fromNode toNode tap y u e := by
  have hohm := piOhm_voltage_eq (fromNode := fromNode) (toNode := toNode) (tap := tap)
    (u := u) hz hy
  rw [liftedVoltageMagSq_apply, liftedVoltageMagSq_apply, liftedCurrentMagSq_apply,
    hohm, complex_normSq_sub_eq, Complex.normSq_div, Complex.normSq_mul]
  have hprod :
      (u (fromNode e) / tap e) * star (z e * piSeriesCurrentFrom fromNode toNode tap y u e) =
        star (z e) * piSeriesPowerFrom fromNode toNode tap y u e := by
    rw [piSeriesPowerFrom_apply, star_mul]
    ring
  have hre :
      (star (z e) * piSeriesPowerFrom fromNode toNode tap y u e).re =
        (z e).re * (piSeriesPowerFrom fromNode toNode tap y u e).re +
          (z e).im * (piSeriesPowerFrom fromNode toNode tap y u e).im := by
    simp
  rw [hprod, hre]

/-- Series branch complex power loss identity: `piSeriesPowerFrom + piSeriesPowerTo = z e * l_e`. -/
theorem piSeriesPower_add_eq_loss {fromNode toNode : E → V} {tap z y : E → ℂ}
    {u : V → ℂ} {e : E} (hz : z e ≠ 0) (hy : y e = (z e)⁻¹) :
    piSeriesPowerFrom fromNode toNode tap y u e +
        piSeriesPowerTo fromNode toNode tap y u e =
      z e * (liftedCurrentMagSq fromNode toNode tap y u e : ℂ) := by
  rw [piSeriesPowerFrom_apply, piSeriesPowerTo_apply, piSeriesCurrentTo_eq_neg_piSeriesCurrentFrom,
    star_neg, liftedCurrentMagSq_apply, complex_ofReal_normSq_eq]
  have hdiff : u (fromNode e) / tap e - u (toNode e) =
      z e * piSeriesCurrentFrom fromNode toNode tap y u e := by
    have hohm := piOhm_voltage_eq (fromNode := fromNode) (toNode := toNode) (tap := tap)
      (u := u) hz hy
    linear_combination -hohm
  calc
    (u (fromNode e) / tap e) * star (piSeriesCurrentFrom fromNode toNode tap y u e) +
        u (toNode e) * -star (piSeriesCurrentFrom fromNode toNode tap y u e)
      = (u (fromNode e) / tap e - u (toNode e)) *
          star (piSeriesCurrentFrom fromNode toNode tap y u e) := by ring
    _ = (z e * piSeriesCurrentFrom fromNode toNode tap y u e) *
          star (piSeriesCurrentFrom fromNode toNode tap y u e) := by rw [hdiff]
    _ = z e * (piSeriesCurrentFrom fromNode toNode tap y u e *
          star (piSeriesCurrentFrom fromNode toNode tap y u e)) := by ring

/-- Exact hyperbolic current-power identity at the sending series terminal:
`Complex.normSq (piSeriesPowerFrom ...) = (W_from / |tap|^2) * L_e`. -/
theorem piSeriesPowerFrom_normSq_eq (fromNode toNode : E → V) (tap y : E → ℂ)
    (u : V → ℂ) (e : E) :
    Complex.normSq (piSeriesPowerFrom fromNode toNode tap y u e) =
      (liftedVoltageMagSq u (fromNode e) / Complex.normSq (tap e)) *
        liftedCurrentMagSq fromNode toNode tap y u e := by
  rw [piSeriesPowerFrom_apply, liftedVoltageMagSq_apply, liftedCurrentMagSq_apply,
    Complex.normSq_mul, Complex.normSq_div, complex_normSq_star]

/-- Exact lifted expression for squared sending-end total current magnitude
`Complex.normSq (piTotalCurrentFrom ...)` in terms of `liftedCurrentMagSq`,
`piSeriesPowerFrom`, and `liftedVoltageMagSq`. -/
theorem piLiftedTotalCurrentFrom_eq (fromNode toNode : E → V) (tap y yShFrom : E → ℂ)
    (u : V → ℂ) (e : E) :
    Complex.normSq (piTotalCurrentFrom fromNode toNode tap y yShFrom u e) =
      (liftedCurrentMagSq fromNode toNode tap y u e +
        2 * (yShFrom e * piSeriesPowerFrom fromNode toNode tap y u e).re +
        Complex.normSq (yShFrom e) *
          (liftedVoltageMagSq u (fromNode e) / Complex.normSq (tap e))) /
        Complex.normSq (tap e) := by
  rw [piTotalCurrentFrom_apply, Complex.normSq_div, complex_normSq_star,
    add_comm (piShuntCurrentFrom fromNode tap yShFrom u e), complex_normSq_add_eq,
    liftedCurrentMagSq_apply, piShuntCurrentFrom_apply, Complex.normSq_mul, Complex.normSq_div,
    liftedVoltageMagSq_apply]
  have hcross :
      piSeriesCurrentFrom fromNode toNode tap y u e *
          star (yShFrom e * (u (fromNode e) / tap e)) =
        star (yShFrom e * piSeriesPowerFrom fromNode toNode tap y u e) := by
    rw [piSeriesPowerFrom_apply, star_mul, star_mul, star_mul, star_star]
    ring
  rw [hcross]
  rfl

/-- Exact lifted expression for squared receiving-end total current magnitude
`Complex.normSq (piTotalCurrentTo ...)` in terms of `liftedCurrentMagSq`,
`piSeriesPowerTo`, and `liftedVoltageMagSq`. -/
theorem piLiftedTotalCurrentTo_eq (fromNode toNode : E → V) (tap y yShTo : E → ℂ)
    (u : V → ℂ) (e : E) :
    Complex.normSq (piTotalCurrentTo fromNode toNode tap y yShTo u e) =
      liftedCurrentMagSq fromNode toNode tap y u e +
        2 * (yShTo e * piSeriesPowerTo fromNode toNode tap y u e).re +
        Complex.normSq (yShTo e) * liftedVoltageMagSq u (toNode e) := by
  rw [piTotalCurrentTo_apply, add_comm (piShuntCurrentTo toNode yShTo u e), complex_normSq_add_eq,
    liftedCurrentMagSq_eq_normSq_to, piShuntCurrentTo_apply, Complex.normSq_mul,
    liftedVoltageMagSq_apply]
  have hcross :
      piSeriesCurrentTo fromNode toNode tap y u e * star (yShTo e * u (toNode e)) =
        star (yShTo e * piSeriesPowerTo fromNode toNode tap y u e) := by
    rw [piSeriesPowerTo_apply, star_mul, star_mul, star_mul, star_star]
    ring
  rw [hcross]
  rfl

end LiftedVariables

/-! ### 3. Series Current Ratings, Triangle Bounds, and Lifted Current Inequalities -/

section CurrentBounds
variable {V E : Type*}

/-- Sending-end implied upper bound on series branch current magnitude from total current limit
`iMaxFrom e` and sending-end voltage magnitude upper bound `vMax (fromNode e)`. -/
noncomputable def piSeriesCurrentMaxFrom (fromNode : E → V) (tap yShFrom : E → ℂ)
    (iMaxFrom : E → ℝ) (vMax : V → ℝ) (e : E) : ℝ :=
  ‖tap e‖ * iMaxFrom e + ‖yShFrom e‖ * vMax (fromNode e) / ‖tap e‖

theorem piSeriesCurrentMaxFrom_def (fromNode : E → V) (tap yShFrom : E → ℂ)
    (iMaxFrom : E → ℝ) (vMax : V → ℝ) :
    piSeriesCurrentMaxFrom fromNode tap yShFrom iMaxFrom vMax =
      fun e ↦ ‖tap e‖ * iMaxFrom e + ‖yShFrom e‖ * vMax (fromNode e) / ‖tap e‖ := rfl

@[simp, grind =] theorem piSeriesCurrentMaxFrom_apply (fromNode : E → V) (tap yShFrom : E → ℂ)
    (iMaxFrom : E → ℝ) (vMax : V → ℝ) (e : E) :
    piSeriesCurrentMaxFrom fromNode tap yShFrom iMaxFrom vMax e =
      ‖tap e‖ * iMaxFrom e + ‖yShFrom e‖ * vMax (fromNode e) / ‖tap e‖ := rfl

/-- Receiving-end implied upper bound on series branch current magnitude from total current limit
`iMaxTo e` and receiving-end voltage magnitude upper bound `vMax (toNode e)`. -/
noncomputable def piSeriesCurrentMaxTo (toNode : E → V) (yShTo : E → ℂ)
    (iMaxTo : E → ℝ) (vMax : V → ℝ) (e : E) : ℝ :=
  iMaxTo e + ‖yShTo e‖ * vMax (toNode e)

theorem piSeriesCurrentMaxTo_def (toNode : E → V) (yShTo : E → ℂ)
    (iMaxTo : E → ℝ) (vMax : V → ℝ) :
    piSeriesCurrentMaxTo toNode yShTo iMaxTo vMax =
      fun e ↦ iMaxTo e + ‖yShTo e‖ * vMax (toNode e) := rfl

@[simp, grind =] theorem piSeriesCurrentMaxTo_apply (toNode : E → V) (yShTo : E → ℂ)
    (iMaxTo : E → ℝ) (vMax : V → ℝ) (e : E) :
    piSeriesCurrentMaxTo toNode yShTo iMaxTo vMax e =
      iMaxTo e + ‖yShTo e‖ * vMax (toNode e) := rfl

/-- Tightest implied upper bound on series branch current magnitude combining sending and
receiving terminal ratings. -/
noncomputable def piSeriesCurrentMax (fromNode toNode : E → V) (tap yShFrom yShTo : E → ℂ)
    (iMaxFrom iMaxTo : E → ℝ) (vMax : V → ℝ) (e : E) : ℝ :=
  min (piSeriesCurrentMaxFrom fromNode tap yShFrom iMaxFrom vMax e)
    (piSeriesCurrentMaxTo toNode yShTo iMaxTo vMax e)

theorem piSeriesCurrentMax_def (fromNode toNode : E → V) (tap yShFrom yShTo : E → ℂ)
    (iMaxFrom iMaxTo : E → ℝ) (vMax : V → ℝ) :
    piSeriesCurrentMax fromNode toNode tap yShFrom yShTo iMaxFrom iMaxTo vMax =
      fun e ↦ min (piSeriesCurrentMaxFrom fromNode tap yShFrom iMaxFrom vMax e)
        (piSeriesCurrentMaxTo toNode yShTo iMaxTo vMax e) := rfl

@[simp, grind =] theorem piSeriesCurrentMax_apply (fromNode toNode : E → V)
    (tap yShFrom yShTo : E → ℂ) (iMaxFrom iMaxTo : E → ℝ) (vMax : V → ℝ) (e : E) :
    piSeriesCurrentMax fromNode toNode tap yShFrom yShTo iMaxFrom iMaxTo vMax e =
      min (piSeriesCurrentMaxFrom fromNode tap yShFrom iMaxFrom vMax e)
        (piSeriesCurrentMaxTo toNode yShTo iMaxTo vMax e) := rfl

/-- Triangle-inequality upper bound on the sending-end total branch current norm. -/
theorem piTotalCurrentFrom_norm_le (fromNode toNode : E → V) (tap y yShFrom : E → ℂ)
    (u : V → ℂ) (e : E) :
    ‖piTotalCurrentFrom fromNode toNode tap y yShFrom u e‖ ≤
      ‖piSeriesCurrentFrom fromNode toNode tap y u e‖ / ‖tap e‖ +
        ‖yShFrom e‖ * ‖u (fromNode e)‖ / ‖tap e‖ ^ 2 := by
  rw [piTotalCurrentFrom_apply, piShuntCurrentFrom_apply, norm_div, norm_star]
  have htri : ‖yShFrom e * (u (fromNode e) / tap e) +
        piSeriesCurrentFrom fromNode toNode tap y u e‖ ≤
      ‖yShFrom e‖ * (‖u (fromNode e)‖ / ‖tap e‖) +
        ‖piSeriesCurrentFrom fromNode toNode tap y u e‖ := by
    simpa only [norm_mul, norm_div] using
      norm_add_le (yShFrom e * (u (fromNode e) / tap e))
        (piSeriesCurrentFrom fromNode toNode tap y u e)
  have hdiv := div_le_div_of_nonneg_right htri (norm_nonneg (tap e))
  have halg :
      (‖yShFrom e‖ * (‖u (fromNode e)‖ / ‖tap e‖) +
          ‖piSeriesCurrentFrom fromNode toNode tap y u e‖) / ‖tap e‖ =
        ‖piSeriesCurrentFrom fromNode toNode tap y u e‖ / ‖tap e‖ +
          ‖yShFrom e‖ * ‖u (fromNode e)‖ / ‖tap e‖ ^ 2 := by
    ring
  exact hdiv.trans_eq halg

/-- Triangle-inequality upper bound on the receiving-end total branch current norm. -/
theorem piTotalCurrentTo_norm_le (fromNode toNode : E → V) (tap y yShTo : E → ℂ)
    (u : V → ℂ) (e : E) :
    ‖piTotalCurrentTo fromNode toNode tap y yShTo u e‖ ≤
      ‖piSeriesCurrentTo fromNode toNode tap y u e‖ + ‖yShTo e‖ * ‖u (toNode e)‖ := by
  rw [piTotalCurrentTo_apply, piShuntCurrentTo_apply, add_comm]
  simpa only [norm_mul] using
    norm_add_le (piSeriesCurrentTo fromNode toNode tap y u e) (yShTo e * u (toNode e))

/-- Lifted squared total current bound at the sending end in terms of `liftedCurrentMagSq` and
`liftedVoltageMagSq`. -/
theorem piLiftedTotalCurrentFrom_le (fromNode toNode : E → V) (tap y yShFrom : E → ℂ)
    (u : V → ℂ) (e : E) :
    Complex.normSq (piTotalCurrentFrom fromNode toNode tap y yShFrom u e) ≤
      (Real.sqrt (liftedCurrentMagSq fromNode toNode tap y u e) / ‖tap e‖ +
        ‖yShFrom e‖ * Real.sqrt (liftedVoltageMagSq u (fromNode e)) / ‖tap e‖ ^ 2) ^ 2 := by
  rw [Complex.normSq_eq_norm_sq, liftedCurrentMagSq_apply, liftedVoltageMagSq_apply,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (piTotalCurrentFrom_norm_le fromNode toNode tap y yShFrom u e) 2

/-- Lifted squared total current bound at the receiving end in terms of `liftedCurrentMagSq` and
`liftedVoltageMagSq`. -/
theorem piLiftedTotalCurrentTo_le (fromNode toNode : E → V) (tap y yShTo : E → ℂ)
    (u : V → ℂ) (e : E) :
    Complex.normSq (piTotalCurrentTo fromNode toNode tap y yShTo u e) ≤
      (Real.sqrt (liftedCurrentMagSq fromNode toNode tap y u e) +
        ‖yShTo e‖ * Real.sqrt (liftedVoltageMagSq u (toNode e))) ^ 2 := by
  rw [Complex.normSq_eq_norm_sq, liftedCurrentMagSq_eq_normSq_to, liftedVoltageMagSq_apply,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (piTotalCurrentTo_norm_le fromNode toNode tap y yShTo u e) 2

/-- Sending-end bound on series current norm from total sending current and voltage bounds. -/
theorem piSeriesCurrent_norm_le_from {fromNode toNode : E → V} {tap y yShFrom : E → ℂ}
    {iMaxFrom : E → ℝ} {vMax : V → ℝ} {u : V → ℂ} {e : E}
    (htap : tap e ≠ 0)
    (hiFrom : ‖piTotalCurrentFrom fromNode toNode tap y yShFrom u e‖ ≤ iMaxFrom e)
    (hvFrom : ‖u (fromNode e)‖ ≤ vMax (fromNode e)) :
    ‖piSeriesCurrentFrom fromNode toNode tap y u e‖ ≤
      piSeriesCurrentMaxFrom fromNode tap yShFrom iMaxFrom vMax e := by
  have hstar : star (tap e) ≠ 0 := star_ne_zero.mpr htap
  have hser : piSeriesCurrentFrom fromNode toNode tap y u e =
      star (tap e) * piTotalCurrentFrom fromNode toNode tap y yShFrom u e -
        yShFrom e * (u (fromNode e) / tap e) := by
    rw [piTotalCurrentFrom_apply, piShuntCurrentFrom_apply, mul_div_cancel₀ _ hstar]
    ring
  rw [hser, piSeriesCurrentMaxFrom_apply]
  have htri : ‖star (tap e) * piTotalCurrentFrom fromNode toNode tap y yShFrom u e -
        yShFrom e * (u (fromNode e) / tap e)‖ ≤
      ‖tap e‖ * ‖piTotalCurrentFrom fromNode toNode tap y yShFrom u e‖ +
        ‖yShFrom e‖ * ‖u (fromNode e)‖ / ‖tap e‖ := by
    simpa only [norm_mul, norm_div, norm_star, mul_div_assoc'] using
      norm_sub_le (star (tap e) * piTotalCurrentFrom fromNode toNode tap y yShFrom u e)
        (yShFrom e * (u (fromNode e) / tap e))
  have h1 : ‖tap e‖ * ‖piTotalCurrentFrom fromNode toNode tap y yShFrom u e‖ ≤
      ‖tap e‖ * iMaxFrom e :=
    mul_le_mul_of_nonneg_left hiFrom (norm_nonneg (tap e))
  have h2 : ‖yShFrom e‖ * ‖u (fromNode e)‖ / ‖tap e‖ ≤
      ‖yShFrom e‖ * vMax (fromNode e) / ‖tap e‖ :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hvFrom (norm_nonneg (yShFrom e))) (norm_nonneg (tap e))
  linarith

/-- Receiving-end bound on series current norm from total receiving current and voltage bounds. -/
theorem piSeriesCurrent_norm_le_to {fromNode toNode : E → V} {tap y yShTo : E → ℂ}
    {iMaxTo : E → ℝ} {vMax : V → ℝ} {u : V → ℂ} {e : E}
    (hiTo : ‖piTotalCurrentTo fromNode toNode tap y yShTo u e‖ ≤ iMaxTo e)
    (hvTo : ‖u (toNode e)‖ ≤ vMax (toNode e)) :
    ‖piSeriesCurrentFrom fromNode toNode tap y u e‖ ≤
      piSeriesCurrentMaxTo toNode yShTo iMaxTo vMax e := by
  have hser : piSeriesCurrentFrom fromNode toNode tap y u e =
      yShTo e * u (toNode e) - piTotalCurrentTo fromNode toNode tap y yShTo u e := by
    rw [piTotalCurrentTo_apply, piShuntCurrentTo_apply,
      piSeriesCurrentTo_eq_neg_piSeriesCurrentFrom]
    ring
  rw [hser, piSeriesCurrentMaxTo_apply]
  have htri : ‖yShTo e * u (toNode e) - piTotalCurrentTo fromNode toNode tap y yShTo u e‖ ≤
      ‖piTotalCurrentTo fromNode toNode tap y yShTo u e‖ + ‖yShTo e‖ * ‖u (toNode e)‖ := by
    rw [add_comm]
    simpa only [norm_mul] using
      norm_sub_le (yShTo e * u (toNode e)) (piTotalCurrentTo fromNode toNode tap y yShTo u e)
  have h2 : ‖yShTo e‖ * ‖u (toNode e)‖ ≤ ‖yShTo e‖ * vMax (toNode e) :=
    mul_le_mul_of_nonneg_left hvTo (norm_nonneg (yShTo e))
  linarith

/-- Combined upper bound on series branch current norm from sending and receiving terminal current
and voltage limits. -/
theorem piSeriesCurrent_norm_le {fromNode toNode : E → V} {tap y yShFrom yShTo : E → ℂ}
    {iMaxFrom iMaxTo : E → ℝ} {vMax : V → ℝ} {u : V → ℂ} {e : E}
    (htap : tap e ≠ 0)
    (hiFrom : ‖piTotalCurrentFrom fromNode toNode tap y yShFrom u e‖ ≤ iMaxFrom e)
    (hiTo : ‖piTotalCurrentTo fromNode toNode tap y yShTo u e‖ ≤ iMaxTo e)
    (hvFrom : ‖u (fromNode e)‖ ≤ vMax (fromNode e))
    (hvTo : ‖u (toNode e)‖ ≤ vMax (toNode e)) :
    ‖piSeriesCurrentFrom fromNode toNode tap y u e‖ ≤
      piSeriesCurrentMax fromNode toNode tap yShFrom yShTo iMaxFrom iMaxTo vMax e := by
  rw [piSeriesCurrentMax_apply]
  exact le_min (piSeriesCurrent_norm_le_from htap hiFrom hvFrom)
    (piSeriesCurrent_norm_le_to hiTo hvTo)

private lemma norm_le_of_normSq_le_sq {z : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hsq : Complex.normSq z ≤ r ^ 2) : ‖z‖ ≤ r := by
  rw [Complex.normSq_eq_norm_sq] at hsq
  exact (sq_le_sq₀ (norm_nonneg z) hr).mp hsq

/-- Lifted squared series current upper bound `liftedCurrentMagSq ... ≤ piSeriesCurrentMax ... ^ 2`
from squared terminal current and squared nodal voltage bounds. -/
theorem piLiftedSeriesCurrent_le {fromNode toNode : E → V} {tap y yShFrom yShTo : E → ℂ}
    {iMaxFrom iMaxTo : E → ℝ} {vMax : V → ℝ} {u : V → ℂ} {e : E}
    (htap : tap e ≠ 0)
    (hiFromN : 0 ≤ iMaxFrom e) (hiToN : 0 ≤ iMaxTo e)
    (hvFromN : 0 ≤ vMax (fromNode e)) (hvToN : 0 ≤ vMax (toNode e))
    (hiFrom : Complex.normSq (piTotalCurrentFrom fromNode toNode tap y yShFrom u e) ≤
      iMaxFrom e ^ 2)
    (hiTo : Complex.normSq (piTotalCurrentTo fromNode toNode tap y yShTo u e) ≤
      iMaxTo e ^ 2)
    (hvFrom : liftedVoltageMagSq u (fromNode e) ≤ vMax (fromNode e) ^ 2)
    (hvTo : liftedVoltageMagSq u (toNode e) ≤ vMax (toNode e) ^ 2) :
    liftedCurrentMagSq fromNode toNode tap y u e ≤
      piSeriesCurrentMax fromNode toNode tap yShFrom yShTo iMaxFrom iMaxTo vMax e ^ 2 := by
  have hnorm : ‖piSeriesCurrentFrom fromNode toNode tap y u e‖ ≤
      piSeriesCurrentMax fromNode toNode tap yShFrom yShTo iMaxFrom iMaxTo vMax e :=
    piSeriesCurrent_norm_le htap
      (norm_le_of_normSq_le_sq hiFromN hiFrom)
      (norm_le_of_normSq_le_sq hiToN hiTo)
      (norm_le_of_normSq_le_sq hvFromN hvFrom)
      (norm_le_of_normSq_le_sq hvToN hvTo)
  rw [liftedCurrentMagSq_apply, Complex.normSq_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

end CurrentBounds

/-! ### 4. 2x2 Hermitian PSD Cone, Complex Rotated SOC, and 4D Lifted Nonlinear Cuts -/

section ConicAndLNC
variable {V : Type*}

/-- Canonical $2 \times 2$ complex Hermitian matrix with real diagonal entries `w₁, w₂` and
upper-right off-diagonal entry `w₁₂`. -/
def twoByTwoHermitian (w₁ w₂ : ℝ) (w₁₂ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (w₁ : ℂ) else w₁₂)
    else (if j = 0 then star w₁₂ else (w₂ : ℂ))

theorem twoByTwoHermitian_def (w₁ w₂ : ℝ) (w₁₂ : ℂ) :
    twoByTwoHermitian w₁ w₂ w₁₂ = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then (w₁ : ℂ) else w₁₂)
      else (if j = 0 then star w₁₂ else (w₂ : ℂ)) := rfl

@[simp, grind =] theorem twoByTwoHermitian_apply (w₁ w₂ : ℝ) (w₁₂ : ℂ) (i j : Fin 2) :
    twoByTwoHermitian w₁ w₂ w₁₂ i j =
      if i = 0 then (if j = 0 then (w₁ : ℂ) else w₁₂)
      else (if j = 0 then star w₁₂ else (w₂ : ℂ)) := rfl

/-- Every matrix `twoByTwoHermitian w₁ w₂ w₁₂` is Hermitian. -/
theorem isHermitian_twoByTwoHermitian (w₁ w₂ : ℝ) (w₁₂ : ℂ) :
    (twoByTwoHermitian w₁ w₂ w₁₂).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Rank-one lifted voltage outer product `![u i, u j] * ![u i, u j]ᴴ` equals
`twoByTwoHermitian (liftedVoltageMagSq u i) (liftedVoltageMagSq u j) (liftedVoltagePair u i j)`.
-/
theorem twoByTwoHermitian_liftedVoltage_eq_vecMulVec (u : V → ℂ) (i j : V) :
    twoByTwoHermitian (liftedVoltageMagSq u i) (liftedVoltageMagSq u j)
        (liftedVoltagePair u i j) =
      Matrix.vecMulVec ![u i, u j] (star ![u i, u j]) := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [Matrix.vecMulVec_apply, complex_ofReal_normSq_eq, mul_comm]

/-- Every rank-one lifted voltage matrix `twoByTwoHermitian W_ii W_jj W_ij` is PSD. -/
theorem posSemidef_twoByTwoHermitian_liftedVoltage (u : V → ℂ) (i j : V) :
    (twoByTwoHermitian (liftedVoltageMagSq u i) (liftedVoltageMagSq u j)
      (liftedVoltagePair u i j)).PosSemidef := by
  rw [twoByTwoHermitian_liftedVoltage_eq_vecMulVec]
  exact Matrix.posSemidef_vecMulVec_self_star ![u i, u j]

private lemma twoByTwoHermitian_quadForm (w₁ w₂ : ℝ) (w₁₂ : ℂ) (x : Fin 2 → ℂ) :
    star x ⬝ᵥ (twoByTwoHermitian w₁ w₂ w₁₂ *ᵥ x) =
      ((w₁ * Complex.normSq (x 0) + 2 * (w₁₂ * star (x 0) * x 1).re +
        w₂ * Complex.normSq (x 1) : ℝ) : ℂ) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
    twoByTwoHermitian_apply]
  apply Complex.ext
  · simp [Complex.normSq_apply]; ring
  · simp; ring

/-- Sylvester/Fejér characterization of positive semidefiniteness for `twoByTwoHermitian`:
`(twoByTwoHermitian w₁ w₂ w₁₂).PosSemidef ↔ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ Complex.normSq w₁₂ ≤ w₁ * w₂`. -/
theorem posSemidef_twoByTwoHermitian_iff (w₁ w₂ : ℝ) (w₁₂ : ℂ) :
    (twoByTwoHermitian w₁ w₂ w₁₂).PosSemidef ↔
      0 ≤ w₁ ∧ 0 ≤ w₂ ∧ Complex.normSq w₁₂ ≤ w₁ * w₂ := by
  have hH := isHermitian_twoByTwoHermitian w₁ w₂ w₁₂
  refine ⟨fun hpsd ↦ ?_, fun ⟨hw₁, hw₂, hdet⟩ ↦ ?_⟩
  · have hq : ∀ x : Fin 2 → ℂ,
        0 ≤ w₁ * Complex.normSq (x 0) + 2 * (w₁₂ * star (x 0) * x 1).re +
          w₂ * Complex.normSq (x 1) := fun x ↦ by
      have hre := hpsd.re_dotProduct_nonneg x
      rw [twoByTwoHermitian_quadForm] at hre
      simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hre
    have hw₁ : 0 ≤ w₁ := by simpa using hq ![1, 0]
    have hw₂ : 0 ≤ w₂ := by simpa using hq ![0, 1]
    refine ⟨hw₁, hw₂, ?_⟩
    rcases eq_or_lt_of_le hw₁ with rfl | hw₁pos
    · have hx := hq ![-((w₂ + 1 : ℝ) : ℂ), star w₁₂]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx
      have hterm : (0 : ℝ) * Complex.normSq (-((w₂ + 1 : ℝ) : ℂ)) +
          2 * (w₁₂ * star (-((w₂ + 1 : ℝ) : ℂ)) * star w₁₂).re +
          w₂ * Complex.normSq (star w₁₂) = -(w₂ + 2) * Complex.normSq w₁₂ := by
        simp [Complex.normSq_apply]
        ring
      rw [hterm] at hx
      nlinarith [Complex.normSq_nonneg w₁₂]
    · have hx := hq ![-w₁₂, (w₁ : ℂ)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx
      have hterm : w₁ * Complex.normSq (-w₁₂) +
          2 * (w₁₂ * star (-w₁₂) * (w₁ : ℂ)).re +
          w₂ * Complex.normSq (w₁ : ℂ) = w₁ * (w₁ * w₂ - Complex.normSq w₁₂) := by
        simp [Complex.normSq_apply]
        ring
      rw [hterm] at hx
      nlinarith
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_
    rw [twoByTwoHermitian_quadForm, RCLike.nonneg_iff]
    refine ⟨?_, by simp⟩
    have hre : -(2 * (w₁₂ * star (x 0) * x 1).re) ≤
        2 * (‖w₁₂‖ * ‖x 0‖ * ‖x 1‖) := by
      have h1 : -(w₁₂ * star (x 0) * x 1).re ≤ ‖w₁₂ * star (x 0) * x 1‖ :=
        (neg_le_abs _).trans (Complex.abs_re_le_norm _)
      have h2 : ‖w₁₂ * star (x 0) * x 1‖ = ‖w₁₂‖ * ‖x 0‖ * ‖x 1‖ := by
        simp only [norm_mul, norm_star]
      linarith
    have hsq : (2 * (‖w₁₂‖ * ‖x 0‖ * ‖x 1‖)) ^ 2 ≤
        (w₁ * Complex.normSq (x 0) + w₂ * Complex.normSq (x 1)) ^ 2 := by
      have h4 : (2 * (‖w₁₂‖ * ‖x 0‖ * ‖x 1‖)) ^ 2 =
          4 * (Complex.normSq w₁₂ * Complex.normSq (x 0) * Complex.normSq (x 1)) := by
        simp only [Complex.normSq_eq_norm_sq]
        ring
      have hmul : Complex.normSq w₁₂ * Complex.normSq (x 0) * Complex.normSq (x 1) ≤
          (w₁ * Complex.normSq (x 0)) * (w₂ * Complex.normSq (x 1)) := by
        have h12 : Complex.normSq w₁₂ * (Complex.normSq (x 0) * Complex.normSq (x 1)) ≤
            (w₁ * w₂) * (Complex.normSq (x 0) * Complex.normSq (x 1)) :=
          mul_le_mul_of_nonneg_right hdet
            (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
        linarith
      nlinarith [sq_nonneg (w₁ * Complex.normSq (x 0) - w₂ * Complex.normSq (x 1))]
    have hamgm : 2 * (‖w₁₂‖ * ‖x 0‖ * ‖x 1‖) ≤
        w₁ * Complex.normSq (x 0) + w₂ * Complex.normSq (x 1) :=
      (sq_le_sq₀ (by positivity)
        (add_nonneg (mul_nonneg hw₁ (Complex.normSq_nonneg _))
          (mul_nonneg hw₂ (Complex.normSq_nonneg _)))).mp hsq
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    linarith

/-- Exact characterization of membership in `ProperCone.rotatedSecondOrderCone ℂ` via
`Complex.normSq`. -/
theorem mem_rotatedSecondOrderCone_complex_iff (w₁ w₂ : ℝ) (w₁₂ : ℂ) :
    WithLp.toLp 2 (WithLp.toLp 2 (w₁ / 2, w₂), w₁₂) ∈
        ProperCone.rotatedSecondOrderCone ℂ ↔
      0 ≤ w₁ ∧ 0 ≤ w₂ ∧ Complex.normSq w₁₂ ≤ w₁ * w₂ := by
  rw [ProperCone.mem_rotatedSecondOrderCone_iff]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Complex.normSq_eq_norm_sq]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨by linarith, h₂, by linarith⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨by linarith, h₂, by linarith⟩⟩

/-- Exact equivalence between $2 \times 2$ complex Hermitian positive semidefiniteness and
membership in `ProperCone.rotatedSecondOrderCone ℂ`. -/
theorem posSemidef_twoByTwoHermitian_iff_mem_rotatedSecondOrderCone
    (w₁ w₂ : ℝ) (w₁₂ : ℂ) :
    (twoByTwoHermitian w₁ w₂ w₁₂).PosSemidef ↔
      WithLp.toLp 2 (WithLp.toLp 2 (w₁ / 2, w₂), w₁₂) ∈
        ProperCone.rotatedSecondOrderCone ℂ :=
  (posSemidef_twoByTwoHermitian_iff w₁ w₂ w₁₂).trans
    (mem_rotatedSecondOrderCone_complex_iff w₁ w₂ w₁₂).symm

/-- Coffrin--Hijazi--Van Hentenryck 4D Lifted Nonlinear Cuts (LNCs) on the lifted 4-tuple
`(wFrom, wTo, wPair.re, wPair.im)` given voltage magnitude bounds `[vMinFrom, vMaxFrom]`,
`[vMinTo, vMaxTo]` and phase-angle difference bounds `[thetaMin, thetaMax]`. -/
def IsLiftedNonlinearCut4D (vMinFrom vMaxFrom vMinTo vMaxTo thetaMin thetaMax : ℝ)
    (wFrom wTo : ℝ) (wPair : ℂ) : Prop :=
  let σFrom := vMinFrom + vMaxFrom
  let σTo := vMinTo + vMaxTo
  let φ := (thetaMin + thetaMax) / 2
  let δ := (thetaMax - thetaMin) / 2
  let rotRe := Real.cos φ * wPair.re + Real.sin φ * wPair.im
  Real.cos δ * (σTo * vMinTo * wFrom + σFrom * vMinFrom * wTo +
    vMinFrom * vMinTo * (vMaxFrom * vMaxTo - vMinFrom * vMinTo)) ≤
      σFrom * σTo * rotRe ∧
  Real.cos δ * (σTo * vMaxTo * wFrom + σFrom * vMaxFrom * wTo -
    vMaxFrom * vMaxTo * (vMaxFrom * vMaxTo - vMinFrom * vMinTo)) ≤
      σFrom * σTo * rotRe

theorem isLiftedNonlinearCut4D_def
    (vMinFrom vMaxFrom vMinTo vMaxTo thetaMin thetaMax wFrom wTo : ℝ) (wPair : ℂ) :
    IsLiftedNonlinearCut4D vMinFrom vMaxFrom vMinTo vMaxTo thetaMin thetaMax wFrom wTo wPair =
      (let σFrom := vMinFrom + vMaxFrom
      let σTo := vMinTo + vMaxTo
      let φ := (thetaMin + thetaMax) / 2
      let δ := (thetaMax - thetaMin) / 2
      let rotRe := Real.cos φ * wPair.re + Real.sin φ * wPair.im
      Real.cos δ * (σTo * vMinTo * wFrom + σFrom * vMinFrom * wTo +
        vMinFrom * vMinTo * (vMaxFrom * vMaxTo - vMinFrom * vMinTo)) ≤
          σFrom * σTo * rotRe ∧
      Real.cos δ * (σTo * vMaxTo * wFrom + σFrom * vMaxFrom * wTo -
        vMaxFrom * vMaxTo * (vMaxFrom * vMaxTo - vMinFrom * vMinTo)) ≤
          σFrom * σTo * rotRe) := rfl

@[simp, grind =] theorem isLiftedNonlinearCut4D_iff
    (vMinFrom vMaxFrom vMinTo vMaxTo thetaMin thetaMax wFrom wTo : ℝ) (wPair : ℂ) :
    IsLiftedNonlinearCut4D vMinFrom vMaxFrom vMinTo vMaxTo thetaMin thetaMax wFrom wTo wPair ↔
      (let σFrom := vMinFrom + vMaxFrom
      let σTo := vMinTo + vMaxTo
      let φ := (thetaMin + thetaMax) / 2
      let δ := (thetaMax - thetaMin) / 2
      let rotRe := Real.cos φ * wPair.re + Real.sin φ * wPair.im
      Real.cos δ * (σTo * vMinTo * wFrom + σFrom * vMinFrom * wTo +
        vMinFrom * vMinTo * (vMaxFrom * vMaxTo - vMinFrom * vMinTo)) ≤
          σFrom * σTo * rotRe ∧
      Real.cos δ * (σTo * vMaxTo * wFrom + σFrom * vMaxFrom * wTo -
        vMaxFrom * vMaxTo * (vMaxFrom * vMaxTo - vMinFrom * vMinTo)) ≤
          σFrom * σTo * rotRe) := .rfl

/-- Box bounds on `liftedVoltagePair u i j` induced by nodal voltage magnitude bounds
`0 ≤ vMinFrom ≤ ‖u i‖ ≤ vMaxFrom` and `0 ≤ vMinTo ≤ ‖u j‖ ≤ vMaxTo`. -/
theorem liftedVoltagePair_box_bounds {u : V → ℂ} {i j : V}
    {vMinFrom vMaxFrom vMinTo vMaxTo : ℝ}
    (hvFromMin : 0 ≤ vMinFrom) (hvFromLo : vMinFrom ≤ ‖u i‖) (hvFromHi : ‖u i‖ ≤ vMaxFrom)
    (hvToMin : 0 ≤ vMinTo) (hvToLo : vMinTo ≤ ‖u j‖) (hvToHi : ‖u j‖ ≤ vMaxTo) :
    vMinFrom * vMinTo ≤ ‖liftedVoltagePair u i j‖ ∧
      ‖liftedVoltagePair u i j‖ ≤ vMaxFrom * vMaxTo ∧
      -(vMaxFrom * vMaxTo) ≤ (liftedVoltagePair u i j).re ∧
      (liftedVoltagePair u i j).re ≤ vMaxFrom * vMaxTo ∧
      -(vMaxFrom * vMaxTo) ≤ (liftedVoltagePair u i j).im ∧
      (liftedVoltagePair u i j).im ≤ vMaxFrom * vMaxTo := by
  have hnorm : ‖liftedVoltagePair u i j‖ = ‖u i‖ * ‖u j‖ := by
    rw [liftedVoltagePair_apply, norm_mul, norm_star]
  have hlo : vMinFrom * vMinTo ≤ ‖liftedVoltagePair u i j‖ := by
    rw [hnorm]
    exact mul_le_mul hvFromLo hvToLo hvToMin (hvFromMin.trans hvFromLo)
  have hhi : ‖liftedVoltagePair u i j‖ ≤ vMaxFrom * vMaxTo := by
    rw [hnorm]
    exact mul_le_mul hvFromHi hvToHi (norm_nonneg _) (hvFromMin.trans (hvFromLo.trans hvFromHi))
  have hre_abs : |(liftedVoltagePair u i j).re| ≤ vMaxFrom * vMaxTo :=
    (Complex.abs_re_le_norm _).trans hhi
  have him_abs : |(liftedVoltagePair u i j).im| ≤ vMaxFrom * vMaxTo :=
    (Complex.abs_im_le_norm _).trans hhi
  exact ⟨hlo, hhi, (abs_le.mp hre_abs).1, (abs_le.mp hre_abs).2,
    (abs_le.mp him_abs).1, (abs_le.mp him_abs).2⟩

private lemma rotated_re_liftedVoltagePair (u : V → ℂ) (i j : V) (φ : ℝ) :
    Real.cos φ * (liftedVoltagePair u i j).re + Real.sin φ * (liftedVoltagePair u i j).im =
      ‖liftedVoltagePair u i j‖ * Real.cos (Complex.arg (liftedVoltagePair u i j) - φ) := by
  set w := liftedVoltagePair u i j
  rw [← Complex.norm_mul_cos_arg w, ← Complex.norm_mul_sin_arg w, Real.cos_sub]
  ring

/-- Phase-angle sector and rotated cosine chord bounds on `liftedVoltagePair u i j` when
`thetaMin ≤ Complex.arg (liftedVoltagePair u i j) ≤ thetaMax` with `thetaMax - thetaMin ≤ π`. -/
theorem liftedVoltagePair_angle_bounds {u : V → ℂ} {i j : V} {thetaMin thetaMax : ℝ}
    (hθMin : thetaMin ≤ Complex.arg (liftedVoltagePair u i j))
    (hθMax : Complex.arg (liftedVoltagePair u i j) ≤ thetaMax)
    (hθSpan : thetaMax - thetaMin ≤ Real.pi) :
    Real.sin thetaMin * (liftedVoltagePair u i j).re ≤
        Real.cos thetaMin * (liftedVoltagePair u i j).im ∧
      Real.cos thetaMax * (liftedVoltagePair u i j).im ≤
        Real.sin thetaMax * (liftedVoltagePair u i j).re ∧
      Real.cos ((thetaMax - thetaMin) / 2) * ‖liftedVoltagePair u i j‖ ≤
        Real.cos ((thetaMin + thetaMax) / 2) * (liftedVoltagePair u i j).re +
          Real.sin ((thetaMin + thetaMax) / 2) * (liftedVoltagePair u i j).im ∧
      Real.cos ((thetaMin + thetaMax) / 2) * (liftedVoltagePair u i j).re +
          Real.sin ((thetaMin + thetaMax) / 2) * (liftedVoltagePair u i j).im ≤
        ‖liftedVoltagePair u i j‖ := by
  set w := liftedVoltagePair u i j
  set θ := Complex.arg w
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
  have hsec1 : Real.sin thetaMin * w.re ≤ Real.cos thetaMin * w.im := by
    rw [← sub_nonneg, ← Complex.norm_mul_cos_arg w, ← Complex.norm_mul_sin_arg w]
    have hdiff : Real.cos thetaMin * (‖w‖ * Real.sin θ) -
        Real.sin thetaMin * (‖w‖ * Real.cos θ) = ‖w‖ * Real.sin (θ - thetaMin) := by
      rw [Real.sin_sub]; ring
    rw [hdiff]
    exact mul_nonneg hw0 (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  have hsec2 : Real.cos thetaMax * w.im ≤ Real.sin thetaMax * w.re := by
    rw [← sub_nonneg, ← Complex.norm_mul_cos_arg w, ← Complex.norm_mul_sin_arg w]
    have hdiff : Real.sin thetaMax * (‖w‖ * Real.cos θ) -
        Real.cos thetaMax * (‖w‖ * Real.sin θ) = ‖w‖ * Real.sin (thetaMax - θ) := by
      rw [Real.sin_sub]; ring
    rw [hdiff]
    exact mul_nonneg hw0 (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  rw [rotated_re_liftedVoltagePair]
  have habs : |θ - (thetaMin + thetaMax) / 2| ≤ (thetaMax - thetaMin) / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hcos_lo :
      Real.cos ((thetaMax - thetaMin) / 2) ≤ Real.cos (θ - (thetaMin + thetaMax) / 2) := by
    rw [← Real.cos_abs (θ - (thetaMin + thetaMax) / 2)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) habs
  have hcos_hi : Real.cos (θ - (thetaMin + thetaMax) / 2) ≤ 1 := Real.cos_le_one _
  refine ⟨hsec1, hsec2, ?_, ?_⟩
  · rw [mul_comm (Real.cos _)]
    exact mul_le_mul_of_nonneg_left hcos_lo hw0
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left hcos_hi hw0

private lemma bilinear_lower_envelope_min (x y l₁ u₁ l₂ u₂ : ℝ)
    (hx_lo : l₁ ≤ x) (hx_hi : x ≤ u₁) (hy_lo : l₂ ≤ y) (hy_hi : y ≤ u₂)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) :
    (l₂ + u₂) * l₂ * x ^ 2 + (l₁ + u₁) * l₁ * y ^ 2 + l₁ * l₂ * (u₁ * u₂ - l₁ * l₂) ≤
      (l₁ + u₁) * (l₂ + u₂) * (x * y) := by
  have hσ₁ : 0 ≤ l₁ + u₁ := by linarith
  have hσ₂ : 0 ≤ l₂ + u₂ := by linarith
  have hid : (l₁ + u₁) * (l₂ + u₂) * (x * y) -
      ((l₂ + u₂) * l₂ * x ^ 2 + (l₁ + u₁) * l₁ * y ^ 2 + l₁ * l₂ * (u₁ * u₂ - l₁ * l₂)) =
      (l₁ + u₁) * (l₂ + u₂) * (x - l₁) * (y - l₂) +
      (l₂ + u₂) * l₂ * (u₁ - x) * (x - l₁) +
      (l₁ + u₁) * l₁ * (u₂ - y) * (y - l₂) := by
    ring
  have t1 : 0 ≤ (l₁ + u₁) * (l₂ + u₂) * (x - l₁) * (y - l₂) :=
    mul_nonneg (mul_nonneg (mul_nonneg hσ₁ hσ₂) (by linarith)) (by linarith)
  have t2 : 0 ≤ (l₂ + u₂) * l₂ * (u₁ - x) * (x - l₁) :=
    mul_nonneg (mul_nonneg (mul_nonneg hσ₂ hl₂) (by linarith)) (by linarith)
  have t3 : 0 ≤ (l₁ + u₁) * l₁ * (u₂ - y) * (y - l₂) :=
    mul_nonneg (mul_nonneg (mul_nonneg hσ₁ hl₁) (by linarith)) (by linarith)
  linarith

private lemma bilinear_lower_envelope_max (x y l₁ u₁ l₂ u₂ : ℝ)
    (hx_lo : l₁ ≤ x) (hx_hi : x ≤ u₁) (hy_lo : l₂ ≤ y) (hy_hi : y ≤ u₂)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) :
    (l₂ + u₂) * u₂ * x ^ 2 + (l₁ + u₁) * u₁ * y ^ 2 - u₁ * u₂ * (u₁ * u₂ - l₁ * l₂) ≤
      (l₁ + u₁) * (l₂ + u₂) * (x * y) := by
  have hu₁ : 0 ≤ u₁ := hl₁.trans (hx_lo.trans hx_hi)
  have hu₂ : 0 ≤ u₂ := hl₂.trans (hy_lo.trans hy_hi)
  have hσ₁ : 0 ≤ l₁ + u₁ := by linarith
  have hσ₂ : 0 ≤ l₂ + u₂ := by linarith
  have hid : (l₁ + u₁) * (l₂ + u₂) * (x * y) -
      ((l₂ + u₂) * u₂ * x ^ 2 + (l₁ + u₁) * u₁ * y ^ 2 - u₁ * u₂ * (u₁ * u₂ - l₁ * l₂)) =
      (l₁ + u₁) * (l₂ + u₂) * (u₁ - x) * (u₂ - y) +
      (l₂ + u₂) * u₂ * (u₁ - x) * (x - l₁) +
      (l₁ + u₁) * u₁ * (u₂ - y) * (y - l₂) := by
    ring
  have t1 : 0 ≤ (l₁ + u₁) * (l₂ + u₂) * (u₁ - x) * (u₂ - y) :=
    mul_nonneg (mul_nonneg (mul_nonneg hσ₁ hσ₂) (by linarith)) (by linarith)
  have t2 : 0 ≤ (l₂ + u₂) * u₂ * (u₁ - x) * (x - l₁) :=
    mul_nonneg (mul_nonneg (mul_nonneg hσ₂ hu₂) (by linarith)) (by linarith)
  have t3 : 0 ≤ (l₁ + u₁) * u₁ * (u₂ - y) * (y - l₂) :=
    mul_nonneg (mul_nonneg (mul_nonneg hσ₁ hu₁) (by linarith)) (by linarith)
  linarith

/-- Soundness of the Coffrin--Hijazi--Van Hentenryck 4D Lifted Nonlinear Cuts
(`IsLiftedNonlinearCut4D`) for any complex voltage profile `u` satisfying box magnitude bounds and
branch angle difference bounds with `thetaMax - thetaMin ≤ π`. -/
theorem liftedVoltagePair_isLiftedNonlinearCut4D {u : V → ℂ} {i j : V}
    {vMinFrom vMaxFrom vMinTo vMaxTo thetaMin thetaMax : ℝ}
    (hvFromMin : 0 ≤ vMinFrom) (hvFromLo : vMinFrom ≤ ‖u i‖) (hvFromHi : ‖u i‖ ≤ vMaxFrom)
    (hvToMin : 0 ≤ vMinTo) (hvToLo : vMinTo ≤ ‖u j‖) (hvToHi : ‖u j‖ ≤ vMaxTo)
    (hθMin : thetaMin ≤ Complex.arg (liftedVoltagePair u i j))
    (hθMax : Complex.arg (liftedVoltagePair u i j) ≤ thetaMax)
    (hθSpan : thetaMax - thetaMin ≤ Real.pi) :
    IsLiftedNonlinearCut4D vMinFrom vMaxFrom vMinTo vMaxTo thetaMin thetaMax
      (liftedVoltageMagSq u i) (liftedVoltageMagSq u j) (liftedVoltagePair u i j) := by
  rw [isLiftedNonlinearCut4D_iff]
  dsimp only
  have hang := (liftedVoltagePair_angle_bounds hθMin hθMax hθSpan).2.2.1
  have hnorm : ‖liftedVoltagePair u i j‖ = ‖u i‖ * ‖u j‖ := by
    rw [liftedVoltagePair_apply, norm_mul, norm_star]
  have hσ : 0 ≤ (vMinFrom + vMaxFrom) * (vMinTo + vMaxTo) :=
    mul_nonneg (by linarith) (by linarith)
  have hrot : Real.cos ((thetaMax - thetaMin) / 2) *
        ((vMinFrom + vMaxFrom) * (vMinTo + vMaxTo) * (‖u i‖ * ‖u j‖)) ≤
      (vMinFrom + vMaxFrom) * (vMinTo + vMaxTo) *
        (Real.cos ((thetaMin + thetaMax) / 2) * (liftedVoltagePair u i j).re +
          Real.sin ((thetaMin + thetaMax) / 2) * (liftedVoltagePair u i j).im) := by
    have hmul := mul_le_mul_of_nonneg_left hang hσ
    rw [hnorm] at hmul
    linarith
  have hcos_nn : 0 ≤ Real.cos ((thetaMax - thetaMin) / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hw_from : liftedVoltageMagSq u i = ‖u i‖ ^ 2 := by
    rw [liftedVoltageMagSq_apply, Complex.normSq_eq_norm_sq]
  have hw_to : liftedVoltageMagSq u j = ‖u j‖ ^ 2 := by
    rw [liftedVoltageMagSq_apply, Complex.normSq_eq_norm_sq]
  rw [hw_from, hw_to]
  have hcut1 := mul_le_mul_of_nonneg_left
    (bilinear_lower_envelope_min ‖u i‖ ‖u j‖ vMinFrom vMaxFrom vMinTo vMaxTo
      hvFromLo hvFromHi hvToLo hvToHi hvFromMin hvToMin) hcos_nn
  have hcut2 := mul_le_mul_of_nonneg_left
    (bilinear_lower_envelope_max ‖u i‖ ‖u j‖ vMinFrom vMaxFrom vMinTo vMaxTo
      hvFromLo hvFromHi hvToLo hvToHi hvFromMin hvToMin) hcos_nn
  exact ⟨hcut1.trans hrot, hcut2.trans hrot⟩

end ConicAndLNC

/-! ### 5. Bridges to Real DistFlow and Non-Vacuity Witnesses -/

section DistFlowBridges
variable {V E : Type*}

private lemma piTotalPowerFrom_unit_eq (fromNode toNode : E → V) (y : E → ℂ)
    (u : V → ℂ) (e : E) :
    piTotalPowerFrom fromNode toNode 1 y 0 u e =
      piSeriesPowerFrom fromNode toNode 1 y u e := by
  rw [piTotalPowerFrom_apply, piTotalCurrentFrom_apply, piShuntCurrentFrom_apply,
    piSeriesPowerFrom_apply]
  simp

private lemma piTotalPowerTo_unit_eq (fromNode toNode : E → V) (y : E → ℂ)
    (u : V → ℂ) (e : E) :
    piTotalPowerTo fromNode toNode 1 y 0 u e =
      piSeriesPowerTo fromNode toNode 1 y u e := by
  rw [piTotalPowerTo_apply, piTotalCurrentTo_apply, piShuntCurrentTo_apply,
    piSeriesPowerTo_apply]
  simp

/-- Exact reduction from the complex AC $\Pi$-section model with unit tap (`tap = 1`) and zero
shunt admittances (`yShFrom = 0`, `yShTo = 0`) to `Optimization.IsDistFlowOhm`. -/
theorem isDistFlowOhm_of_piSection {fromNode toNode : E → V} {z y : E → ℂ} {u : V → ℂ}
    (hz : ∀ e : E, z e ≠ 0) (hy : ∀ e : E, y e = (z e)⁻¹) :
    IsDistFlowOhm fromNode toNode
      (fun e ↦ (z e).re)
      (fun e ↦ (z e).im)
      (fun e ↦ (piTotalPowerFrom fromNode toNode 1 y 0 u e).re)
      (fun e ↦ (piTotalPowerFrom fromNode toNode 1 y 0 u e).im)
      (liftedVoltageMagSq u)
      (liftedCurrentMagSq fromNode toNode 1 y u) := by
  rw [isDistFlowOhm_iff]
  intro e
  have hohm := piBfmOhm_eq (fromNode := fromNode) (toNode := toNode) (tap := (1 : E → ℂ))
    (u := u) (hz e) (hy e)
  have hnormz : Complex.normSq (z e) = (z e).re ^ 2 + (z e).im ^ 2 := by
    simp [Complex.normSq_apply, sq]
  simp only [Pi.one_apply, Complex.normSq_one, div_one, hnormz] at hohm
  rw [piTotalPowerFrom_unit_eq]
  exact hohm

/-- Exact reduction from the complex AC $\Pi$-section model with unit tap (`tap = 1`) and zero
shunt admittances (`yShFrom = 0`) to `Optimization.IsBranchACExact`. -/
theorem isBranchACExact_of_piSection (fromNode toNode : E → V) (y : E → ℂ) (u : V → ℂ) :
    IsBranchACExact fromNode
      (fun e ↦ (piTotalPowerFrom fromNode toNode 1 y 0 u e).re)
      (fun e ↦ (piTotalPowerFrom fromNode toNode 1 y 0 u e).im)
      (liftedVoltageMagSq u)
      (liftedCurrentMagSq fromNode toNode 1 y u) := by
  rw [isBranchACExact_iff]
  refine ⟨fun i ↦ Complex.normSq_nonneg (u i), fun e ↦ ⟨Complex.normSq_nonneg _, ?_⟩⟩
  have hnsq : (piTotalPowerFrom fromNode toNode 1 y 0 u e).re ^ 2 +
      (piTotalPowerFrom fromNode toNode 1 y 0 u e).im ^ 2 =
      Complex.normSq (piTotalPowerFrom fromNode toNode 1 y 0 u e) := by
    simp [Complex.normSq_apply, sq]
  rw [hnsq, piTotalPowerFrom_unit_eq, piSeriesPowerFrom_normSq_eq]
  simp

/-- Exact reduction from the complex AC $\Pi$-section model (`tap = 1`, `yShFrom = 0`) to the
Farivar--Low rotated second-order cone relaxation `Optimization.IsBranchSOCPRelaxed`. -/
theorem isBranchSOCPRelaxed_of_piSection (fromNode toNode : E → V) (y : E → ℂ) (u : V → ℂ) :
    IsBranchSOCPRelaxed fromNode
      (fun e ↦ (piTotalPowerFrom fromNode toNode 1 y 0 u e).re)
      (fun e ↦ (piTotalPowerFrom fromNode toNode 1 y 0 u e).im)
      (liftedVoltageMagSq u)
      (liftedCurrentMagSq fromNode toNode 1 y u) :=
  (isBranchACExact_of_piSection fromNode toNode y u).isBranchSOCPRelaxed

/-- Nodal active-power conservation bridge: when `tap = 1` and `yShFrom = yShTo = 0`, the real
part of total complex branch power leaving bus `i` equals `-nodalNetBranchFlow fromNode toNode
r P l i`. -/
theorem nodalNetBranchFlow_of_piSection [Fintype E] [DecidableEq V]
    {fromNode toNode : E → V} {z y : E → ℂ} {u : V → ℂ}
    (hz : ∀ e : E, z e ≠ 0) (hy : ∀ e : E, y e = (z e)⁻¹) (i : V) :
    (∑ e : E,
      ((if i = fromNode e then piTotalPowerFrom fromNode toNode 1 y 0 u e else 0) +
       (if i = toNode e then piTotalPowerTo fromNode toNode 1 y 0 u e else 0))).re =
      -nodalNetBranchFlow fromNode toNode
        (fun e ↦ (z e).re)
        (fun e ↦ (piTotalPowerFrom fromNode toNode 1 y 0 u e).re)
        (liftedCurrentMagSq fromNode toNode 1 y u) i := by
  rw [nodalNetBranchFlow_apply, Complex.re_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hloss := piSeriesPower_add_eq_loss (fromNode := fromNode) (toNode := toNode)
    (tap := (1 : E → ℂ)) (u := u) (hz e) (hy e)
  have hto_re : (piTotalPowerTo fromNode toNode 1 y 0 u e).re =
      -((piTotalPowerFrom fromNode toNode 1 y 0 u e).re -
        (z e).re * liftedCurrentMagSq fromNode toNode 1 y u e) := by
    have hre := congrArg Complex.re hloss
    rw [Complex.add_re, ← piTotalPowerFrom_unit_eq, ← piTotalPowerTo_unit_eq] at hre
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
    linarith
  rw [Complex.add_re]
  split_ifs
  · simp only [hto_re]; ring
  · simp only [Complex.zero_re, add_zero]; ring
  · simp only [Complex.zero_re, zero_add, hto_re, sub_zero]
  · simp only [Complex.zero_re, add_zero, sub_self, neg_zero]

/-- Non-vacuity benchmark witness on a two-bus (`Fin 2`) AC $\Pi$-section branch with non-unit
complex transformer tap `tap 0 = 1 + Complex.I`, nonzero shunt admittances `yShFrom`, `yShTo`,
nonzero series impedance `z`, and bus voltages, simultaneously witnessing the BFM identities,
lifted total current equations, $2 \times 2$ Hermitian PSD cone, complex rotated SOC, and
4D Lifted Nonlinear Cuts. -/
theorem piSection_twoBus_transformer_witness :
    let fromNode : Fin 1 → Fin 2 := ![0]
    let toNode : Fin 1 → Fin 2 := ![1]
    let tap : Fin 1 → ℂ := ![1 + Complex.I]
    let z : Fin 1 → ℂ := ![⟨3 / 5, 4 / 5⟩]
    let y : Fin 1 → ℂ := ![⟨3 / 5, -(4 / 5)⟩]
    let yShFrom : Fin 1 → ℂ := ![⟨1 / 10, 1 / 5⟩]
    let yShTo : Fin 1 → ℂ := ![⟨1 / 10, 1 / 5⟩]
    let u : Fin 2 → ℂ := ![⟨2, 0⟩, ⟨1, 0⟩]
    z 0 ≠ 0 ∧ y 0 = (z 0)⁻¹ ∧ tap 0 ≠ 0 ∧
      liftedVoltageMagSq u (toNode 0) =
        liftedVoltageMagSq u (fromNode 0) / Complex.normSq (tap 0) -
          2 * ((z 0).re * (piSeriesPowerFrom fromNode toNode tap y u 0).re +
            (z 0).im * (piSeriesPowerFrom fromNode toNode tap y u 0).im) +
          Complex.normSq (z 0) * liftedCurrentMagSq fromNode toNode tap y u 0 ∧
      Complex.normSq (piTotalCurrentFrom fromNode toNode tap y yShFrom u 0) =
        (liftedCurrentMagSq fromNode toNode tap y u 0 +
          2 * (yShFrom 0 * piSeriesPowerFrom fromNode toNode tap y u 0).re +
          Complex.normSq (yShFrom 0) *
            (liftedVoltageMagSq u (fromNode 0) / Complex.normSq (tap 0))) /
          Complex.normSq (tap 0) ∧
      Complex.normSq (piTotalCurrentTo fromNode toNode tap y yShTo u 0) =
        liftedCurrentMagSq fromNode toNode tap y u 0 +
          2 * (yShTo 0 * piSeriesPowerTo fromNode toNode tap y u 0).re +
          Complex.normSq (yShTo 0) * liftedVoltageMagSq u (toNode 0) ∧
      (twoByTwoHermitian (liftedVoltageMagSq u 0) (liftedVoltageMagSq u 1)
        (liftedVoltagePair u 0 1)).PosSemidef ∧
      WithLp.toLp 2 (WithLp.toLp 2 (liftedVoltageMagSq u 0 / 2, liftedVoltageMagSq u 1),
        liftedVoltagePair u 0 1) ∈ ProperCone.rotatedSecondOrderCone ℂ ∧
      IsLiftedNonlinearCut4D 1 3 (1 / 2) 2 (-(Real.pi / 4)) (Real.pi / 4)
        (liftedVoltageMagSq u 0) (liftedVoltageMagSq u 1) (liftedVoltagePair u 0 1) := by
  intro fromNode toNode tap z y yShFrom yShTo u
  have hz : z 0 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [z] at hre
  have hy : y 0 = (z 0)⁻¹ := by
    apply Complex.ext
    · simp [z, y, Complex.inv_re, Complex.normSq_apply]; norm_num
    · simp [z, y, Complex.inv_im, Complex.normSq_apply]; norm_num
  have htap : tap 0 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [tap] at hre
  have hpsd := posSemidef_twoByTwoHermitian_liftedVoltage u 0 1
  have hrsoc := (posSemidef_twoByTwoHermitian_iff_mem_rotatedSecondOrderCone _ _ _).mp hpsd
  have hpair : liftedVoltagePair u 0 1 = (2 : ℂ) := by
    rw [liftedVoltagePair_apply]
    apply Complex.ext <;> simp [u]
  have harg : Complex.arg (liftedVoltagePair u 0 1) = 0 := by
    rw [hpair, ← Complex.ofReal_ofNat]
    exact Complex.arg_ofReal_of_nonneg (by norm_num)
  have hnorm0 : ‖u 0‖ = 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [u]
  have hnorm1 : ‖u 1‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [u]
  have hlnc : IsLiftedNonlinearCut4D 1 3 (1 / 2) 2 (-(Real.pi / 4)) (Real.pi / 4)
      (liftedVoltageMagSq u 0) (liftedVoltageMagSq u 1) (liftedVoltagePair u 0 1) := by
    refine liftedVoltagePair_isLiftedNonlinearCut4D
      (by norm_num) (by rw [hnorm0]; norm_num) (by rw [hnorm0]; norm_num)
      (by norm_num) (by rw [hnorm1]; norm_num) (by rw [hnorm1]; norm_num)
      (by rw [harg]; linarith [Real.pi_pos]) (by rw [harg]; linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  exact ⟨hz, hy, htap, piBfmOhm_eq hz hy,
    piLiftedTotalCurrentFrom_eq fromNode toNode tap y yShFrom u 0,
    piLiftedTotalCurrentTo_eq fromNode toNode tap y yShTo u 0,
    hpsd, hrsoc, hlnc⟩

/-- Sharpness counterexample: `twoByTwoHermitian 1 1 2` is not positive semidefinite because
`Complex.normSq 2 = 4 > 1 * 1`. -/
theorem not_posSemidef_twoByTwoHermitian_witness :
    ¬ (twoByTwoHermitian 1 1 2).PosSemidef := by
  rw [posSemidef_twoByTwoHermitian_iff]
  norm_num [Complex.normSq_apply]

/-- Sharpness counterexample: when the voltage phase-angle difference is `π / 2` outside
`[-(π / 4), π / 4]` at minimum voltage magnitudes `(1, 1)`, `IsLiftedNonlinearCut4D` fails. -/
theorem not_isLiftedNonlinearCut4D_angle_violation_witness :
    ¬ IsLiftedNonlinearCut4D 1 2 1 2 (-(Real.pi / 4)) (Real.pi / 4) 1 1 Complex.I := by
  rw [isLiftedNonlinearCut4D_iff]
  dsimp only
  simp only [Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add]
  have hcos : 0 < Real.cos (Real.pi / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin : 0 < Real.sin (Real.pi / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hsub : (Real.pi / 4 - -(Real.pi / 4)) / 2 = Real.pi / 4 := by ring
  have hadd : (-(Real.pi / 4) + Real.pi / 4) / 2 = 0 := by ring
  rw [hsub, hadd, Real.sin_zero, mul_zero]
  intro ⟨h1, _⟩
  linarith

end DistFlowBridges
end Optimization
