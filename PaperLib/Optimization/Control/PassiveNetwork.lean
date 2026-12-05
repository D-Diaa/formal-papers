module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Series-Parallel RLC Networks, Driving-Point Impedances, and Positive-Real Rational Functions

Algebraic and complex-analytic foundations for two-terminal passive series-parallel resistor,
inductor, and capacitor ($RLC$) networks, Seshu--Reed network duality and frequency inversion,
rational driving-point impedances in `RatFunc`, reactive degree bounds, and Brune--Guillemin
positive-realness on the open right half-plane $\{s \in \mathbb{C} \mid 0 < \mathrm{Re}(s)\}$.

## Main declarations

- `Optimization.SeriesParallelNetwork`: universe-polymorphic inductive tree of two-terminal
  series-parallel $RLC$ networks over an arbitrary parameter carrier `R : Type u`.
- `Optimization.SeriesParallelNetwork.numElements`,
  `Optimization.SeriesParallelNetwork.numReactive`,
  `Optimization.SeriesParallelNetwork.numResistors`,
  `Optimization.SeriesParallelNetwork.IsPassive`: element counts and strict passivity predicate.
- `Optimization.SeriesParallelNetwork.freqInv`, `Optimization.SeriesParallelNetwork.dual`,
  `Optimization.SeriesParallelNetwork.graphDual`: the Klein four-group of frequency inversion,
  network duality, and graph duality preserving element counts and passivity.
- `Optimization.SeriesParallelNetwork.numPoly`, `Optimization.SeriesParallelNetwork.denPoly`,
  `Optimization.SeriesParallelNetwork.impedance`, `Optimization.SeriesParallelNetwork.admittance`,
  `Optimization.SeriesParallelNetwork.evalRealImpedance`,
  `Optimization.SeriesParallelNetwork.evalComplexImpedance`: driving-point rational impedance and
  admittance, polynomial fraction representation, reactive degree bound
  (`natDegree_numPoly_le_numReactive`, `natDegree_denPoly_le_numReactive`), positive-axis
  evaluation, identity principle (`impedance_eq_div_iff_forall_pos`), and duality/inversion laws.
- `Optimization.IsPositiveReal`, `Optimization.SeriesParallelNetwork.IsPassive.isPositiveReal`:
  analytic positive-realness of rational functions on
  $\{s \in \mathbb{C} \mid 0 < \mathrm{Re}(s)\}$, strict right-half-plane passivity of every
  passive series-parallel $RLC$ network, odd-reactance obstruction (`purelyReactive_poly_odd`,
  `not_purelyReactive_eq_pos_biquadratic`), and witnesses.
-/

public section

open Polynomial

namespace Optimization

universe u

/-- A two-terminal series-parallel $RLC$ network whose element parameters take values in `R`. -/
inductive SeriesParallelNetwork (R : Type u) : Type u
  /-- A resistive two-terminal element with resistance parameter `r`. -/
  | resistor (r : R) : SeriesParallelNetwork R
  /-- An inductive two-terminal reactive element with inductance parameter `l`. -/
  | inductor (l : R) : SeriesParallelNetwork R
  /-- A capacitive two-terminal reactive element with capacitance parameter `c`. -/
  | capacitor (c : R) : SeriesParallelNetwork R
  /-- Series connection of two subnetworks. -/
  | series (N₁ N₂ : SeriesParallelNetwork R) : SeriesParallelNetwork R
  /-- Parallel connection of two subnetworks. -/
  | parallel (N₁ N₂ : SeriesParallelNetwork R) : SeriesParallelNetwork R
  deriving DecidableEq, Repr

namespace SeriesParallelNetwork

section Counts

variable {R : Type u}

/-- Total number of circuit elements (leaves) in a series-parallel network. -/
@[expose] def numElements : SeriesParallelNetwork R → ℕ
  | resistor _ => 1
  | inductor _ => 1
  | capacitor _ => 1
  | series N₁ N₂ => N₁.numElements + N₂.numElements
  | parallel N₁ N₂ => N₁.numElements + N₂.numElements

@[simp, grind =] theorem numElements_resistor (r : R) : (resistor r).numElements = 1 := by rfl

@[simp, grind =] theorem numElements_inductor (l : R) : (inductor l).numElements = 1 := by rfl

@[simp, grind =] theorem numElements_capacitor (c : R) : (capacitor c).numElements = 1 := by rfl

@[simp, grind =] theorem numElements_series (N₁ N₂ : SeriesParallelNetwork R) :
    (series N₁ N₂).numElements = N₁.numElements + N₂.numElements := by rfl

@[simp, grind =] theorem numElements_parallel (N₁ N₂ : SeriesParallelNetwork R) :
    (parallel N₁ N₂).numElements = N₁.numElements + N₂.numElements := by rfl

/-- Number of reactive elements (inductors and capacitors) in a series-parallel network. -/
@[expose] def numReactive : SeriesParallelNetwork R → ℕ
  | resistor _ => 0
  | inductor _ => 1
  | capacitor _ => 1
  | series N₁ N₂ => N₁.numReactive + N₂.numReactive
  | parallel N₁ N₂ => N₁.numReactive + N₂.numReactive

@[simp, grind =] theorem numReactive_resistor (r : R) : (resistor r).numReactive = 0 := by rfl

@[simp, grind =] theorem numReactive_inductor (l : R) : (inductor l).numReactive = 1 := by rfl

@[simp, grind =] theorem numReactive_capacitor (c : R) : (capacitor c).numReactive = 1 := by rfl

@[simp, grind =] theorem numReactive_series (N₁ N₂ : SeriesParallelNetwork R) :
    (series N₁ N₂).numReactive = N₁.numReactive + N₂.numReactive := by rfl

@[simp, grind =] theorem numReactive_parallel (N₁ N₂ : SeriesParallelNetwork R) :
    (parallel N₁ N₂).numReactive = N₁.numReactive + N₂.numReactive := by rfl

/-- Number of resistive elements (resistors) in a series-parallel network. -/
@[expose] def numResistors : SeriesParallelNetwork R → ℕ
  | resistor _ => 1
  | inductor _ => 0
  | capacitor _ => 0
  | series N₁ N₂ => N₁.numResistors + N₂.numResistors
  | parallel N₁ N₂ => N₁.numResistors + N₂.numResistors

@[simp, grind =] theorem numResistors_resistor (r : R) : (resistor r).numResistors = 1 := by rfl

@[simp, grind =] theorem numResistors_inductor (l : R) : (inductor l).numResistors = 0 := by rfl

@[simp, grind =] theorem numResistors_capacitor (c : R) : (capacitor c).numResistors = 0 := by rfl

@[simp, grind =] theorem numResistors_series (N₁ N₂ : SeriesParallelNetwork R) :
    (series N₁ N₂).numResistors = N₁.numResistors + N₂.numResistors := by rfl

@[simp, grind =] theorem numResistors_parallel (N₁ N₂ : SeriesParallelNetwork R) :
    (parallel N₁ N₂).numResistors = N₁.numResistors + N₂.numResistors := by rfl

/-- Every series-parallel network contains at least one element. -/
theorem one_le_numElements (N : SeriesParallelNetwork R) : 1 ≤ N.numElements := by
  induction N <;> simp_all <;> omega

/-- Every series-parallel network has nonzero element count. -/
theorem numElements_pos (N : SeriesParallelNetwork R) : 0 < N.numElements :=
  N.one_le_numElements

/-- The reactive and resistive element counts partition `numElements`. -/
theorem numReactive_add_numResistors (N : SeriesParallelNetwork R) :
    N.numReactive + N.numResistors = N.numElements := by
  induction N <;> simp_all <;> omega

/-- The reactive count never exceeds the total element count. -/
theorem numReactive_le_numElements (N : SeriesParallelNetwork R) :
    N.numReactive ≤ N.numElements := by
  have h := N.numReactive_add_numResistors
  omega

/-- The resistor count never exceeds the total element count. -/
theorem numResistors_le_numElements (N : SeriesParallelNetwork R) :
    N.numResistors ≤ N.numElements := by
  have h := N.numReactive_add_numResistors
  omega

end Counts

section PassivityPred

variable {R : Type u} [Zero R] [LT R]

/-- Strict elementwise passivity of a series-parallel network: every resistor, inductor, and
capacitor has strictly positive parameter value. -/
@[expose] def IsPassive : SeriesParallelNetwork R → Prop
  | resistor r => 0 < r
  | inductor l => 0 < l
  | capacitor c => 0 < c
  | series N₁ N₂ => N₁.IsPassive ∧ N₂.IsPassive
  | parallel N₁ N₂ => N₁.IsPassive ∧ N₂.IsPassive

@[simp, grind =] theorem isPassive_resistor (r : R) : (resistor r).IsPassive ↔ 0 < r := by rfl

@[simp, grind =] theorem isPassive_inductor (l : R) : (inductor l).IsPassive ↔ 0 < l := by rfl

@[simp, grind =] theorem isPassive_capacitor (c : R) : (capacitor c).IsPassive ↔ 0 < c := by rfl

@[simp, grind =] theorem isPassive_series (N₁ N₂ : SeriesParallelNetwork R) :
    (series N₁ N₂).IsPassive ↔ N₁.IsPassive ∧ N₂.IsPassive := by rfl

@[simp, grind =] theorem isPassive_parallel (N₁ N₂ : SeriesParallelNetwork R) :
    (parallel N₁ N₂).IsPassive ↔ N₁.IsPassive ∧ N₂.IsPassive := by rfl

end PassivityPred

section Transformations

variable {R : Type u} [Inv R]

/-- Frequency-inverse network (`Inv`): preserves graph topology and resistance values while
interchanging inductors and capacitors with reciprocal element values. -/
@[expose] def freqInv : SeriesParallelNetwork R → SeriesParallelNetwork R
  | resistor r => resistor r
  | inductor l => capacitor l⁻¹
  | capacitor c => inductor c⁻¹
  | series N₁ N₂ => series N₁.freqInv N₂.freqInv
  | parallel N₁ N₂ => parallel N₁.freqInv N₂.freqInv

@[simp, grind =] theorem freqInv_resistor (r : R) : (resistor r).freqInv = resistor r := by rfl

@[simp, grind =] theorem freqInv_inductor (l : R) : (inductor l).freqInv = capacitor l⁻¹ := by rfl

@[simp, grind =] theorem freqInv_capacitor (c : R) : (capacitor c).freqInv = inductor c⁻¹ := by rfl

@[simp, grind =] theorem freqInv_series (N₁ N₂ : SeriesParallelNetwork R) :
    (series N₁ N₂).freqInv = series N₁.freqInv N₂.freqInv := by rfl

@[simp, grind =] theorem freqInv_parallel (N₁ N₂ : SeriesParallelNetwork R) :
    (parallel N₁ N₂).freqInv = parallel N₁.freqInv N₂.freqInv := by rfl

/-- Dual network (`Dual`): interchanges series and parallel connections, replaces resistors with
reciprocal values, and interchanges inductors and capacitors with identical parameter values. -/
@[expose] def dual : SeriesParallelNetwork R → SeriesParallelNetwork R
  | resistor r => resistor r⁻¹
  | inductor l => capacitor l
  | capacitor c => inductor c
  | series N₁ N₂ => parallel N₁.dual N₂.dual
  | parallel N₁ N₂ => series N₁.dual N₂.dual

@[simp, grind =] theorem dual_resistor (r : R) : (resistor r).dual = resistor r⁻¹ := by rfl

@[simp, grind =] theorem dual_inductor (l : R) : (inductor l).dual = capacitor l := by rfl

@[simp, grind =] theorem dual_capacitor (c : R) : (capacitor c).dual = inductor c := by rfl

@[simp, grind =] theorem dual_series (N₁ N₂ : SeriesParallelNetwork R) :
    (series N₁ N₂).dual = parallel N₁.dual N₂.dual := by rfl

@[simp, grind =] theorem dual_parallel (N₁ N₂ : SeriesParallelNetwork R) :
    (parallel N₁ N₂).dual = series N₁.dual N₂.dual := by rfl

/-- Frequency-inverse dual / graph-dual network (`GDu`): interchanges series and parallel
connections while preserving element types and inverting all parameter values. -/
@[expose] def graphDual : SeriesParallelNetwork R → SeriesParallelNetwork R
  | resistor r => resistor r⁻¹
  | inductor l => inductor l⁻¹
  | capacitor c => capacitor c⁻¹
  | series N₁ N₂ => parallel N₁.graphDual N₂.graphDual
  | parallel N₁ N₂ => series N₁.graphDual N₂.graphDual

@[simp, grind =] theorem graphDual_resistor (r : R) : (resistor r).graphDual = resistor r⁻¹ := by
  rfl

@[simp, grind =] theorem graphDual_inductor (l : R) : (inductor l).graphDual = inductor l⁻¹ := by
  rfl

@[simp, grind =] theorem graphDual_capacitor (c : R) :
    (capacitor c).graphDual = capacitor c⁻¹ := by rfl

@[simp, grind =] theorem graphDual_series (N₁ N₂ : SeriesParallelNetwork R) :
    (series N₁ N₂).graphDual = parallel N₁.graphDual N₂.graphDual := by rfl

@[simp, grind =] theorem graphDual_parallel (N₁ N₂ : SeriesParallelNetwork R) :
    (parallel N₁ N₂).graphDual = series N₁.graphDual N₂.graphDual := by rfl

/-- Network duality and frequency inversion commute and compose to `graphDual`. -/
theorem dual_freqInv (N : SeriesParallelNetwork R) : N.freqInv.dual = N.graphDual := by
  induction N <;> simp_all

/-- Frequency inversion and network duality commute and compose to `graphDual`. -/
theorem freqInv_dual (N : SeriesParallelNetwork R) : N.dual.freqInv = N.graphDual := by
  induction N <;> simp_all

@[simp] theorem numElements_freqInv (N : SeriesParallelNetwork R) :
    N.freqInv.numElements = N.numElements := by
  induction N <;> simp_all

@[simp] theorem numReactive_freqInv (N : SeriesParallelNetwork R) :
    N.freqInv.numReactive = N.numReactive := by
  induction N <;> simp_all

@[simp] theorem numResistors_freqInv (N : SeriesParallelNetwork R) :
    N.freqInv.numResistors = N.numResistors := by
  induction N <;> simp_all

@[simp] theorem numElements_dual (N : SeriesParallelNetwork R) :
    N.dual.numElements = N.numElements := by
  induction N <;> simp_all

@[simp] theorem numReactive_dual (N : SeriesParallelNetwork R) :
    N.dual.numReactive = N.numReactive := by
  induction N <;> simp_all

@[simp] theorem numResistors_dual (N : SeriesParallelNetwork R) :
    N.dual.numResistors = N.numResistors := by
  induction N <;> simp_all

@[simp] theorem numElements_graphDual (N : SeriesParallelNetwork R) :
    N.graphDual.numElements = N.numElements := by
  induction N <;> simp_all

@[simp] theorem numReactive_graphDual (N : SeriesParallelNetwork R) :
    N.graphDual.numReactive = N.numReactive := by
  induction N <;> simp_all

@[simp] theorem numResistors_graphDual (N : SeriesParallelNetwork R) :
    N.graphDual.numResistors = N.numResistors := by
  induction N <;> simp_all

end Transformations

section Involutions

variable {R : Type u} [InvolutiveInv R]

/-- Frequency inversion is an involution. -/
@[simp] theorem freqInv_freqInv (N : SeriesParallelNetwork R) : N.freqInv.freqInv = N := by
  induction N <;> simp_all

/-- Network duality is an involution. -/
@[simp] theorem dual_dual (N : SeriesParallelNetwork R) : N.dual.dual = N := by
  induction N <;> simp_all

/-- Graph duality is an involution. -/
@[simp] theorem graphDual_graphDual (N : SeriesParallelNetwork R) : N.graphDual.graphDual = N := by
  induction N <;> simp_all

end Involutions

section ImpedanceField

variable {F : Type u} [Field F]

/-- Structural numerator and denominator polynomials `(P, Q)` of the driving-point impedance. -/
private noncomputable def numDenPoly : SeriesParallelNetwork F → F[X] × F[X]
  | resistor r => (C r, 1)
  | inductor l => (C l * X, 1)
  | capacitor c => (1, C c * X)
  | series N₁ N₂ =>
    let p₁ := N₁.numDenPoly
    let p₂ := N₂.numDenPoly
    (p₁.1 * p₂.2 + p₂.1 * p₁.2, p₁.2 * p₂.2)
  | parallel N₁ N₂ =>
    let p₁ := N₁.numDenPoly
    let p₂ := N₂.numDenPoly
    (p₁.1 * p₂.1, p₁.1 * p₂.2 + p₂.1 * p₁.2)

/-- Structural numerator polynomial of the driving-point impedance of a series-parallel network. -/
noncomputable def numPoly (N : SeriesParallelNetwork F) : F[X] := N.numDenPoly.1

/-- Structural denominator polynomial of the driving-point impedance of a series-parallel
network. -/
noncomputable def denPoly (N : SeriesParallelNetwork F) : F[X] := N.numDenPoly.2

@[simp] theorem numPoly_resistor (r : F) : (resistor r).numPoly = C r := by rfl

@[simp] theorem denPoly_resistor (r : F) : (resistor r).denPoly = 1 := by rfl

@[simp] theorem numPoly_inductor (l : F) : (inductor l).numPoly = C l * X := by rfl

@[simp] theorem denPoly_inductor (l : F) : (inductor l).denPoly = 1 := by rfl

@[simp] theorem numPoly_capacitor (c : F) : (capacitor c).numPoly = 1 := by rfl

@[simp] theorem denPoly_capacitor (c : F) : (capacitor c).denPoly = C c * X := by rfl

@[simp] theorem numPoly_series (N₁ N₂ : SeriesParallelNetwork F) :
    (series N₁ N₂).numPoly = N₁.numPoly * N₂.denPoly + N₂.numPoly * N₁.denPoly := by rfl

@[simp] theorem denPoly_series (N₁ N₂ : SeriesParallelNetwork F) :
    (series N₁ N₂).denPoly = N₁.denPoly * N₂.denPoly := by rfl

@[simp] theorem numPoly_parallel (N₁ N₂ : SeriesParallelNetwork F) :
    (parallel N₁ N₂).numPoly = N₁.numPoly * N₂.numPoly := by rfl

@[simp] theorem denPoly_parallel (N₁ N₂ : SeriesParallelNetwork F) :
    (parallel N₁ N₂).denPoly = N₁.numPoly * N₂.denPoly + N₂.numPoly * N₁.denPoly := by rfl

/-- Driving-point rational impedance $Z(s) \in \mathrm{RatFunc}\,F$ of a series-parallel network. -/
noncomputable def impedance : SeriesParallelNetwork F → RatFunc F
  | resistor r => RatFunc.C r
  | inductor l => RatFunc.C l * RatFunc.X
  | capacitor c => (RatFunc.C c * RatFunc.X)⁻¹
  | series N₁ N₂ => N₁.impedance + N₂.impedance
  | parallel N₁ N₂ => (N₁.impedance⁻¹ + N₂.impedance⁻¹)⁻¹

@[simp, grind =] theorem impedance_resistor (r : F) : (resistor r).impedance = RatFunc.C r := by rfl

@[simp, grind =] theorem impedance_inductor (l : F) :
    (inductor l).impedance = RatFunc.C l * RatFunc.X := by rfl

@[simp, grind =] theorem impedance_capacitor (c : F) :
    (capacitor c).impedance = (RatFunc.C c * RatFunc.X)⁻¹ := by rfl

@[simp, grind =] theorem impedance_series (N₁ N₂ : SeriesParallelNetwork F) :
    (series N₁ N₂).impedance = N₁.impedance + N₂.impedance := by rfl

@[simp, grind =] theorem impedance_parallel (N₁ N₂ : SeriesParallelNetwork F) :
    (parallel N₁ N₂).impedance = (N₁.impedance⁻¹ + N₂.impedance⁻¹)⁻¹ := by rfl

/-- Driving-point rational admittance $Y(s) = Z(s)^{-1} \in \mathrm{RatFunc}\,F$. -/
noncomputable def admittance (N : SeriesParallelNetwork F) : RatFunc F := N.impedance⁻¹

theorem admittance_def (N : SeriesParallelNetwork F) :
    N.admittance = N.impedance⁻¹ := by rfl

/-- Direct evaluation of the driving-point impedance at a scalar frequency `s : F`. -/
@[expose] def evalRealImpedance : SeriesParallelNetwork F → F → F
  | resistor r, _ => r
  | inductor l, s => l * s
  | capacitor c, s => (c * s)⁻¹
  | series N₁ N₂, s => N₁.evalRealImpedance s + N₂.evalRealImpedance s
  | parallel N₁ N₂, s => ((N₁.evalRealImpedance s)⁻¹ + (N₂.evalRealImpedance s)⁻¹)⁻¹

@[simp, grind =] theorem evalRealImpedance_resistor (r s : F) :
    (resistor r).evalRealImpedance s = r := by rfl

@[simp, grind =] theorem evalRealImpedance_inductor (l s : F) :
    (inductor l).evalRealImpedance s = l * s := by rfl

@[simp, grind =] theorem evalRealImpedance_capacitor (c s : F) :
    (capacitor c).evalRealImpedance s = (c * s)⁻¹ := by rfl

@[simp, grind =] theorem evalRealImpedance_series (N₁ N₂ : SeriesParallelNetwork F) (s : F) :
    (series N₁ N₂).evalRealImpedance s = N₁.evalRealImpedance s + N₂.evalRealImpedance s := by rfl

@[simp, grind =] theorem evalRealImpedance_parallel (N₁ N₂ : SeriesParallelNetwork F) (s : F) :
    (parallel N₁ N₂).evalRealImpedance s =
      ((N₁.evalRealImpedance s)⁻¹ + (N₂.evalRealImpedance s)⁻¹)⁻¹ := by rfl

/-- Duality theorem (`Dual`): the impedance of `N.dual` is the reciprocal (admittance) of `N`. -/
theorem dual_impedance (N : SeriesParallelNetwork F) : N.dual.impedance = N.impedance⁻¹ := by
  induction N <;> simp_all [map_inv₀]

/-- Direct evaluation of `N.dual` is the reciprocal of `N.evalRealImpedance`. -/
theorem dual_evalRealImpedance (N : SeriesParallelNetwork F) (s : F) :
    N.dual.evalRealImpedance s = (N.evalRealImpedance s)⁻¹ := by
  induction N <;> simp_all

/-- Frequency-inversion evaluation law (`Inv`): `(N.freqInv).evalRealImpedance s` equals
`N.evalRealImpedance s⁻¹` for every `s : F`. -/
theorem freqInv_evalRealImpedance (N : SeriesParallelNetwork F) (s : F) :
    N.freqInv.evalRealImpedance s = N.evalRealImpedance s⁻¹ := by
  induction N <;> simp_all [mul_inv_rev, mul_comm]

/-- Graph-duality evaluation law (`GDu`): `(N.graphDual).evalRealImpedance s` equals
`(N.evalRealImpedance s⁻¹)⁻¹` for every `s : F`. -/
theorem graphDual_evalRealImpedance (N : SeriesParallelNetwork F) (s : F) :
    N.graphDual.evalRealImpedance s = (N.evalRealImpedance s⁻¹)⁻¹ := by
  rw [← N.dual_freqInv, dual_evalRealImpedance, freqInv_evalRealImpedance]

/-- The structural numerator and denominator polynomials have degree at most `numReactive`
(Anderson--Vongpanitlerd, Theorem 4.4.3). -/
theorem natDegree_numPoly_and_denPoly_le_numReactive (N : SeriesParallelNetwork F) :
    N.numPoly.natDegree ≤ N.numReactive ∧ N.denPoly.natDegree ≤ N.numReactive := by
  induction N with
  | resistor r =>
    simp [natDegree_C]
  | inductor l =>
    refine ⟨?_, by simp⟩
    exact natDegree_mul_le.trans (by simp [natDegree_C, natDegree_X])
  | capacitor c =>
    refine ⟨by simp, ?_⟩
    exact natDegree_mul_le.trans (by simp [natDegree_C, natDegree_X])
  | series N₁ N₂ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · simp only [numPoly_series, numReactive_series]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · have h := natDegree_mul_le (p := N₁.numPoly) (q := N₂.denPoly)
        have := ih₁.1; have := ih₂.2; omega
      · have h := natDegree_mul_le (p := N₂.numPoly) (q := N₁.denPoly)
        have := ih₂.1; have := ih₁.2; omega
    · simp only [denPoly_series, numReactive_series]
      have h := natDegree_mul_le (p := N₁.denPoly) (q := N₂.denPoly)
      have := ih₁.2; have := ih₂.2; omega
  | parallel N₁ N₂ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · simp only [numPoly_parallel, numReactive_parallel]
      have h := natDegree_mul_le (p := N₁.numPoly) (q := N₂.numPoly)
      have := ih₁.1; have := ih₂.1; omega
    · simp only [denPoly_parallel, numReactive_parallel]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · have h := natDegree_mul_le (p := N₁.numPoly) (q := N₂.denPoly)
        have := ih₁.1; have := ih₂.2; omega
      · have h := natDegree_mul_le (p := N₂.numPoly) (q := N₁.denPoly)
        have := ih₂.1; have := ih₁.2; omega

/-- The numerator polynomial degree never exceeds the number of reactive elements. -/
theorem natDegree_numPoly_le_numReactive (N : SeriesParallelNetwork F) :
    N.numPoly.natDegree ≤ N.numReactive :=
  N.natDegree_numPoly_and_denPoly_le_numReactive.1

/-- The denominator polynomial degree never exceeds the number of reactive elements. -/
theorem natDegree_denPoly_le_numReactive (N : SeriesParallelNetwork F) :
    N.denPoly.natDegree ≤ N.numReactive :=
  N.natDegree_numPoly_and_denPoly_le_numReactive.2

end ImpedanceField

section OrderedField

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

@[simp] theorem isPassive_freqInv {N : SeriesParallelNetwork F} :
    N.freqInv.IsPassive ↔ N.IsPassive := by
  induction N <;> simp_all [inv_pos]

@[simp] theorem isPassive_dual {N : SeriesParallelNetwork F} :
    N.dual.IsPassive ↔ N.IsPassive := by
  induction N <;> simp_all [inv_pos]

@[simp] theorem isPassive_graphDual {N : SeriesParallelNetwork F} :
    N.graphDual.IsPassive ↔ N.IsPassive := by
  induction N <;> simp_all [inv_pos]

/-- On the positive real axis `0 < s`, both `numPoly` and `denPoly` of a passive network evaluate
strictly positively. -/
theorem IsPassive.eval_numPoly_and_denPoly_pos {N : SeriesParallelNetwork F} (hN : N.IsPassive)
    {s : F} (hs : 0 < s) : 0 < N.numPoly.eval s ∧ 0 < N.denPoly.eval s := by
  induction N with
  | resistor r =>
    exact ⟨by simpa using hN, by simp⟩
  | inductor l =>
    exact ⟨by simpa using mul_pos hN hs, by simp⟩
  | capacitor c =>
    exact ⟨by simp, by simpa using mul_pos hN hs⟩
  | series N₁ N₂ ih₁ ih₂ =>
    rcases ih₁ hN.1 with ⟨hp₁, hq₁⟩
    rcases ih₂ hN.2 with ⟨hp₂, hq₂⟩
    refine ⟨?_, ?_⟩
    · simp only [numPoly_series, eval_add, eval_mul]
      positivity
    · simp only [denPoly_series, eval_mul]
      positivity
  | parallel N₁ N₂ ih₁ ih₂ =>
    rcases ih₁ hN.1 with ⟨hp₁, hq₁⟩
    rcases ih₂ hN.2 with ⟨hp₂, hq₂⟩
    refine ⟨?_, ?_⟩
    · simp only [numPoly_parallel, eval_mul]
      positivity
    · simp only [denPoly_parallel, eval_add, eval_mul]
      positivity

/-- The structural numerator polynomial of a passive network is nonzero. -/
theorem IsPassive.numPoly_ne_zero {N : SeriesParallelNetwork F} (hN : N.IsPassive) :
    N.numPoly ≠ 0 := by
  intro h0
  have hpos := (hN.eval_numPoly_and_denPoly_pos (zero_lt_one (α := F))).1
  simp [h0] at hpos

/-- The structural denominator polynomial of a passive network is nonzero. -/
theorem IsPassive.denPoly_ne_zero {N : SeriesParallelNetwork F} (hN : N.IsPassive) :
    N.denPoly ≠ 0 := by
  intro h0
  have hpos := (hN.eval_numPoly_and_denPoly_pos (zero_lt_one (α := F))).2
  simp [h0] at hpos

/-- For any passive network, `evalRealImpedance` agrees with `numPoly.eval s / denPoly.eval s` on
`0 < s`. -/
theorem IsPassive.evalRealImpedance_eq_div {N : SeriesParallelNetwork F} (hN : N.IsPassive)
    {s : F} (hs : 0 < s) :
    N.evalRealImpedance s = N.numPoly.eval s / N.denPoly.eval s := by
  induction N with
  | resistor r => simp
  | inductor l => simp
  | capacitor c => simp [one_div]
  | series N₁ N₂ ih₁ ih₂ =>
    have hq₁ : N₁.denPoly.eval s ≠ 0 := (hN.1.eval_numPoly_and_denPoly_pos hs).2.ne'
    have hq₂ : N₂.denPoly.eval s ≠ 0 := (hN.2.eval_numPoly_and_denPoly_pos hs).2.ne'
    simp only [evalRealImpedance_series, ih₁ hN.1, ih₂ hN.2, numPoly_series, denPoly_series,
      eval_add, eval_mul]
    field_simp
  | parallel N₁ N₂ ih₁ ih₂ =>
    have hp₁ : N₁.numPoly.eval s ≠ 0 := (hN.1.eval_numPoly_and_denPoly_pos hs).1.ne'
    have hq₁ : N₁.denPoly.eval s ≠ 0 := (hN.1.eval_numPoly_and_denPoly_pos hs).2.ne'
    have hp₂ : N₂.numPoly.eval s ≠ 0 := (hN.2.eval_numPoly_and_denPoly_pos hs).1.ne'
    have hq₂ : N₂.denPoly.eval s ≠ 0 := (hN.2.eval_numPoly_and_denPoly_pos hs).2.ne'
    have hsum : N₁.numPoly.eval s * N₂.denPoly.eval s + N₂.numPoly.eval s * N₁.denPoly.eval s ≠ 0 :=
      (add_pos (mul_pos (hN.1.eval_numPoly_and_denPoly_pos hs).1
          (hN.2.eval_numPoly_and_denPoly_pos hs).2)
        (mul_pos (hN.2.eval_numPoly_and_denPoly_pos hs).1
          (hN.1.eval_numPoly_and_denPoly_pos hs).2)).ne'
    simp only [evalRealImpedance_parallel, ih₁ hN.1, ih₂ hN.2, numPoly_parallel, denPoly_parallel,
      eval_add, eval_mul]
    field_simp
    ring

/-- The driving-point impedance of a passive network is strictly positive at every `s > 0`. -/
theorem IsPassive.evalRealImpedance_pos {N : SeriesParallelNetwork F} (hN : N.IsPassive)
    {s : F} (hs : 0 < s) : 0 < N.evalRealImpedance s := by
  rw [hN.evalRealImpedance_eq_div hs]
  exact div_pos (hN.eval_numPoly_and_denPoly_pos hs).1 (hN.eval_numPoly_and_denPoly_pos hs).2

/-- For every passive network, `N.impedance` equals `numPoly / denPoly` in `RatFunc F`. -/
theorem IsPassive.impedance_eq_numPoly_div_denPoly {N : SeriesParallelNetwork F}
    (hN : N.IsPassive) :
    N.impedance =
      algebraMap F[X] (RatFunc F) N.numPoly / algebraMap F[X] (RatFunc F) N.denPoly := by
  induction N with
  | resistor r =>
    simp [RatFunc.algebraMap_C]
  | inductor l =>
    simp [map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  | capacitor c =>
    simp [map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X, one_div]
  | series N₁ N₂ ih₁ ih₂ =>
    have hq₁ : algebraMap F[X] (RatFunc F) N₁.denPoly ≠ 0 :=
      RatFunc.algebraMap_ne_zero hN.1.denPoly_ne_zero
    have hq₂ : algebraMap F[X] (RatFunc F) N₂.denPoly ≠ 0 :=
      RatFunc.algebraMap_ne_zero hN.2.denPoly_ne_zero
    simp only [impedance_series, ih₁ hN.1, ih₂ hN.2, numPoly_series, denPoly_series, map_add,
      map_mul]
    field_simp
  | parallel N₁ N₂ ih₁ ih₂ =>
    have hp₁ : algebraMap F[X] (RatFunc F) N₁.numPoly ≠ 0 :=
      RatFunc.algebraMap_ne_zero hN.1.numPoly_ne_zero
    have hq₁ : algebraMap F[X] (RatFunc F) N₁.denPoly ≠ 0 :=
      RatFunc.algebraMap_ne_zero hN.1.denPoly_ne_zero
    have hp₂ : algebraMap F[X] (RatFunc F) N₂.numPoly ≠ 0 :=
      RatFunc.algebraMap_ne_zero hN.2.numPoly_ne_zero
    have hq₂ : algebraMap F[X] (RatFunc F) N₂.denPoly ≠ 0 :=
      RatFunc.algebraMap_ne_zero hN.2.denPoly_ne_zero
    have hsum_ne : N₁.numPoly * N₂.denPoly + N₂.numPoly * N₁.denPoly ≠ 0 :=
      IsPassive.denPoly_ne_zero (N := parallel N₁ N₂) hN
    have hsum : algebraMap F[X] (RatFunc F)
        (N₁.numPoly * N₂.denPoly + N₂.numPoly * N₁.denPoly) ≠ 0 :=
      RatFunc.algebraMap_ne_zero hsum_ne
    simp only [impedance_parallel, ih₁ hN.1, ih₂ hN.2, numPoly_parallel, denPoly_parallel]
    rw [map_mul]
    have hsum_eq :
        algebraMap F[X] (RatFunc F) (N₁.numPoly * N₂.denPoly + N₂.numPoly * N₁.denPoly) =
          algebraMap F[X] (RatFunc F) N₁.numPoly * algebraMap F[X] (RatFunc F) N₂.denPoly +
            algebraMap F[X] (RatFunc F) N₂.numPoly * algebraMap F[X] (RatFunc F) N₁.denPoly := by
      simp [map_add, map_mul]
    rw [hsum_eq] at hsum ⊢
    field_simp
    ring

/-- The rational impedance of a passive network is nonzero in `RatFunc F`. -/
theorem IsPassive.impedance_ne_zero {N : SeriesParallelNetwork F} (hN : N.IsPassive) :
    N.impedance ≠ 0 := by
  rw [hN.impedance_eq_numPoly_div_denPoly]
  exact div_ne_zero (RatFunc.algebraMap_ne_zero hN.numPoly_ne_zero)
    (RatFunc.algebraMap_ne_zero hN.denPoly_ne_zero)

private lemma eq_of_forall_pos_eval_eq {P Q : F[X]} (h : ∀ s : F, 0 < s → P.eval s = Q.eval s) :
    P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  let m := (P - Q).natDegree + 1
  let S : Finset F := (Finset.range m).image (fun k : ℕ ↦ (k : F) + 1)
  have hcard : S.card = m := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range m
    · intro a b hab
      have hab' : (a : F) = (b : F) := add_right_cancel hab
      exact Nat.cast_injective hab'
  have hroots : ∀ x ∈ S, (P - Q).IsRoot x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, -, rfl⟩
    have hk : 0 < (k : F) + 1 := by positivity
    simp [Polynomial.IsRoot, eval_sub, h _ hk]
  have hle : S.card ≤ (P - Q).roots.card := by
    calc S.card = S.val.card := rfl
      _ ≤ (P - Q).roots.card := Multiset.card_le_card (Multiset.le_iff_subset S.nodup |>.mpr
          fun x hx ↦ (mem_roots hsub).mpr (hroots x hx))
  have hdeg : (P - Q).roots.card ≤ (P - Q).natDegree := card_roots' (P - Q)
  omega

/-- Polynomial cross-multiplication characterization of `N.impedance = P / Q` for passive `N`. -/
theorem IsPassive.impedance_eq_div_iff_poly {N : SeriesParallelNetwork F} (hN : N.IsPassive)
    (P : F[X]) {Q : F[X]} (hQ : Q ≠ 0) :
    N.impedance = algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) Q ↔
      N.numPoly * Q = P * N.denPoly := by
  rw [hN.impedance_eq_numPoly_div_denPoly]
  have hden : algebraMap F[X] (RatFunc F) N.denPoly ≠ 0 :=
    RatFunc.algebraMap_ne_zero hN.denPoly_ne_zero
  have hQ' : algebraMap F[X] (RatFunc F) Q ≠ 0 := RatFunc.algebraMap_ne_zero hQ
  rw [div_eq_div_iff hden hQ', ← map_mul, ← map_mul]
  exact ⟨fun h ↦ RatFunc.algebraMap_injective F h, fun h ↦ congrArg _ h⟩

/-- Positive-axis evaluation characterization of rational impedance equality for passive
networks. -/
theorem IsPassive.impedance_eq_div_iff_forall_pos {N : SeriesParallelNetwork F} (hN : N.IsPassive)
    (P : F[X]) {Q : F[X]} (hQpos : ∀ s : F, 0 < s → Q.eval s ≠ 0) :
    N.impedance = algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) Q ↔
      ∀ s : F, 0 < s → N.evalRealImpedance s = P.eval s / Q.eval s := by
  have hQ : Q ≠ 0 := by
    intro h0
    exact hQpos 1 zero_lt_one (by simp [h0])
  rw [hN.impedance_eq_div_iff_poly P hQ]
  constructor
  · intro hpoly s hs
    rw [hN.evalRealImpedance_eq_div hs]
    have hden : N.denPoly.eval s ≠ 0 := (hN.eval_numPoly_and_denPoly_pos hs).2.ne'
    rw [div_eq_div_iff hden (hQpos s hs)]
    have hev := congrArg (Polynomial.eval s) hpoly
    simpa [eval_mul] using hev
  · intro heval
    apply eq_of_forall_pos_eval_eq
    intro s hs
    have hden : N.denPoly.eval s ≠ 0 := (hN.eval_numPoly_and_denPoly_pos hs).2.ne'
    have h1 := heval s hs
    rw [hN.evalRealImpedance_eq_div hs, div_eq_div_iff hden (hQpos s hs)] at h1
    simpa [eval_mul] using h1

/-- Two passive networks have identical `RatFunc F` impedance if and only if their positive-axis
evaluations agree at all `s > 0`. -/
theorem IsPassive.impedance_eq_iff_forall_pos {N₁ N₂ : SeriesParallelNetwork F}
    (h₁ : N₁.IsPassive) (h₂ : N₂.IsPassive) :
    N₁.impedance = N₂.impedance ↔
      ∀ s : F, 0 < s → N₁.evalRealImpedance s = N₂.evalRealImpedance s := by
  rw [h₂.impedance_eq_numPoly_div_denPoly,
    h₁.impedance_eq_div_iff_forall_pos N₂.numPoly
      (fun s hs ↦ (h₂.eval_numPoly_and_denPoly_pos hs).2.ne')]
  constructor
  · intro h s hs
    rw [h s hs, ← h₂.evalRealImpedance_eq_div hs]
  · intro h s hs
    rw [h s hs, h₂.evalRealImpedance_eq_div hs]

end OrderedField

section PurelyReactiveParity

variable {F : Type u} [Field F] [LinearOrder F]

/-- Every purely reactive (`numResistors = 0`) passive series-parallel network has opposite parity
between `numPoly` and `denPoly` under `X ↦ -X`. -/
theorem IsPassive.purelyReactive_numPoly_denPoly_parity {N : SeriesParallelNetwork F}
    (hN : N.IsPassive) (hR : N.numResistors = 0) :
    (N.numPoly.comp (-X) = -N.numPoly ∧ N.denPoly.comp (-X) = N.denPoly) ∨
      (N.numPoly.comp (-X) = N.numPoly ∧ N.denPoly.comp (-X) = -N.denPoly) := by
  induction N with
  | resistor r =>
    simp at hR
  | inductor l =>
    left
    simp
  | capacitor c =>
    right
    simp
  | series N₁ N₂ ih₁ ih₂ =>
    simp only [numResistors_series, Nat.add_eq_zero_iff] at hR
    rcases ih₁ hN.1 hR.1 with ⟨hn₁, hd₁⟩ | ⟨hn₁, hd₁⟩ <;>
      rcases ih₂ hN.2 hR.2 with ⟨hn₂, hd₂⟩ | ⟨hn₂, hd₂⟩
    · left
      simp only [numPoly_series, denPoly_series, add_comp, mul_comp, hn₁, hd₁, hn₂, hd₂]
      exact ⟨by ring, trivial⟩
    · right
      simp only [numPoly_series, denPoly_series, add_comp, mul_comp, hn₁, hd₁, hn₂, hd₂]
      exact ⟨by ring, by ring⟩
    · right
      simp only [numPoly_series, denPoly_series, add_comp, mul_comp, hn₁, hd₁, hn₂, hd₂]
      exact ⟨by ring, by ring⟩
    · left
      simp only [numPoly_series, denPoly_series, add_comp, mul_comp, hn₁, hd₁, hn₂, hd₂]
      exact ⟨by ring, by ring⟩
  | parallel N₁ N₂ ih₁ ih₂ =>
    simp only [numResistors_parallel, Nat.add_eq_zero_iff] at hR
    rcases ih₁ hN.1 hR.1 with ⟨hn₁, hd₁⟩ | ⟨hn₁, hd₁⟩ <;>
      rcases ih₂ hN.2 hR.2 with ⟨hn₂, hd₂⟩ | ⟨hn₂, hd₂⟩
    · right
      simp only [numPoly_parallel, denPoly_parallel, add_comp, mul_comp, hn₁, hd₁, hn₂, hd₂]
      exact ⟨by ring, by ring⟩
    · left
      simp only [numPoly_parallel, denPoly_parallel, add_comp, mul_comp, hn₁, hd₁, hn₂, hd₂]
      exact ⟨by ring, by ring⟩
    · left
      simp only [numPoly_parallel, denPoly_parallel, add_comp, mul_comp, hn₁, hd₁, hn₂, hd₂]
      exact ⟨by ring, by ring⟩
    · right
      simp only [numPoly_parallel, denPoly_parallel, add_comp, mul_comp, hn₁, hd₁, hn₂, hd₂]
      exact ⟨trivial, by ring⟩

end PurelyReactiveParity

section PurelyReactive

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Odd-function polynomial relation `P * Q(-X) + Q * P(-X) = 0` for any fraction `P / Q`
realized by a purely reactive passive network. -/
theorem IsPassive.purelyReactive_poly_odd {N : SeriesParallelNetwork F} (hN : N.IsPassive)
    (hR : N.numResistors = 0) {P Q : F[X]} (hQ : Q ≠ 0)
    (hZ : N.impedance = algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) Q) :
    P * Q.comp (-X) + Q * P.comp (-X) = 0 := by
  have hpoly : N.numPoly * Q = P * N.denPoly :=
    (hN.impedance_eq_div_iff_poly P hQ).mp hZ
  have hcomp := congrArg (fun R : F[X] ↦ R.comp (-X)) hpoly
  simp only [mul_comp] at hcomp
  have hpar : N.numPoly * N.denPoly.comp (-X) = -(N.numPoly.comp (-X) * N.denPoly) := by
    rcases hN.purelyReactive_numPoly_denPoly_parity hR with ⟨hn, hd⟩ | ⟨hn, hd⟩ <;>
      rw [hn, hd] <;> ring
  have hd_neg_ne : N.denPoly.comp (-X) ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (-1)) h0
    have hpos := (hN.eval_numPoly_and_denPoly_pos (zero_lt_one (α := F))).2
    simp [eval_comp] at hev
    linarith
  have hprod_ne : N.numPoly * N.denPoly.comp (-X) ≠ 0 :=
    mul_ne_zero hN.numPoly_ne_zero hd_neg_ne
  apply mul_left_cancel₀ hprod_ne
  calc N.numPoly * N.denPoly.comp (-X) * (P * Q.comp (-X) + Q * P.comp (-X))
      = (N.numPoly * N.denPoly.comp (-X)) * (P * Q.comp (-X)) +
          (N.numPoly * Q) * (P.comp (-X) * N.denPoly.comp (-X)) := by ring
    _ = -(N.numPoly.comp (-X) * N.denPoly) * (P * Q.comp (-X)) +
          (P * N.denPoly) * (P.comp (-X) * N.denPoly.comp (-X)) := by rw [hpar, hpoly]
    _ = -(N.numPoly.comp (-X) * Q.comp (-X)) * (P * N.denPoly) +
          (P * N.denPoly) * (P.comp (-X) * N.denPoly.comp (-X)) := by ring
    _ = -(P.comp (-X) * N.denPoly.comp (-X)) * (P * N.denPoly) +
          (P * N.denPoly) * (P.comp (-X) * N.denPoly.comp (-X)) := by rw [hcomp]
    _ = N.numPoly * N.denPoly.comp (-X) * 0 := by ring

/-- No purely reactive (`numResistors = 0`) passive network can realize a biquadratic rational
function `(a s² + b s + c) / (d s² + e s + f)` unless `a * d = 0`, `c * f = 0`, and
`a * f + c * d = b * e`. -/
theorem IsPassive.not_purelyReactive_eq_pos_biquadratic {N : SeriesParallelNetwork F}
    (hN : N.IsPassive) (hR : N.numResistors = 0) {a b c d e f : F}
    (hden_pos : ∀ s : F, 0 < s → d * s ^ 2 + e * s + f ≠ 0)
    (heq : ∀ s : F, 0 < s →
      N.evalRealImpedance s = (a * s ^ 2 + b * s + c) / (d * s ^ 2 + e * s + f)) :
    a * d = 0 ∧ c * f = 0 ∧ a * f + c * d = b * e := by
  let P : F[X] := C a * X ^ 2 + C b * X + C c
  let Q : F[X] := C d * X ^ 2 + C e * X + C f
  have hQpos : ∀ s : F, 0 < s → Q.eval s ≠ 0 := by
    intro s hs
    simpa [Q] using hden_pos s hs
  have hQne : Q ≠ 0 := by
    intro h0; exact hQpos 1 zero_lt_one (by simp [h0])
  have hZ : N.impedance = algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) Q := by
    rw [hN.impedance_eq_div_iff_forall_pos P hQpos]
    intro s hs
    simpa [P, Q] using heq s hs
  have hodd := hN.purelyReactive_poly_odd hR hQne hZ
  have hodd_simp :
      C (2 * (a * d)) * X ^ 4 + C (2 * (a * f + c * d - b * e)) * X ^ 2 + C (2 * (c * f)) = 0 := by
    have hexp : P * Q.comp (-X) + Q * P.comp (-X) =
        C (2 * (a * d)) * X ^ 4 + C (2 * (a * f + c * d - b * e)) * X ^ 2 + C (2 * (c * f)) := by
      simp only [P, Q, add_comp, mul_comp, pow_comp, C_comp, X_comp, map_mul, map_add, map_sub,
        map_ofNat]
      ring
    rwa [← hexp]
  have hc0 := congrArg (fun R : F[X] ↦ R.coeff 0) hodd_simp
  have hc2 := congrArg (fun R : F[X] ↦ R.coeff 2) hodd_simp
  have hc4 := congrArg (fun R : F[X] ↦ R.coeff 4) hodd_simp
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_zero] at hc0 hc2 hc4
  norm_num at hc0 hc2 hc4
  refine ⟨mul_eq_zero.mpr hc4, mul_eq_zero.mpr hc0, by linarith⟩

end PurelyReactive

section ComplexPassivity

/-- Direct evaluation of the driving-point impedance of a real series-parallel network at a complex
frequency `s : ℂ`. -/
noncomputable def evalComplexImpedance : SeriesParallelNetwork ℝ → ℂ → ℂ
  | resistor r, _ => (r : ℂ)
  | inductor l, s => (l : ℂ) * s
  | capacitor c, s => ((c : ℂ) * s)⁻¹
  | series N₁ N₂, s => N₁.evalComplexImpedance s + N₂.evalComplexImpedance s
  | parallel N₁ N₂, s => ((N₁.evalComplexImpedance s)⁻¹ + (N₂.evalComplexImpedance s)⁻¹)⁻¹

@[simp] theorem evalComplexImpedance_resistor (r : ℝ) (s : ℂ) :
    (resistor r).evalComplexImpedance s = (r : ℂ) := by rfl

@[simp] theorem evalComplexImpedance_inductor (l : ℝ) (s : ℂ) :
    (inductor l).evalComplexImpedance s = (l : ℂ) * s := by rfl

@[simp] theorem evalComplexImpedance_capacitor (c : ℝ) (s : ℂ) :
    (capacitor c).evalComplexImpedance s = ((c : ℂ) * s)⁻¹ := by rfl

@[simp] theorem evalComplexImpedance_series (N₁ N₂ : SeriesParallelNetwork ℝ) (s : ℂ) :
    (series N₁ N₂).evalComplexImpedance s =
      N₁.evalComplexImpedance s + N₂.evalComplexImpedance s := by rfl

@[simp] theorem evalComplexImpedance_parallel (N₁ N₂ : SeriesParallelNetwork ℝ) (s : ℂ) :
    (parallel N₁ N₂).evalComplexImpedance s =
      ((N₁.evalComplexImpedance s)⁻¹ + (N₂.evalComplexImpedance s)⁻¹)⁻¹ := by rfl

private lemma inv_re_pos_of_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < (z⁻¹).re := by
  have hne : z ≠ 0 := by
    intro h0; simp [h0] at hz
  have hnsq : 0 < Complex.normSq z := Complex.normSq_pos.mpr hne
  rw [Complex.inv_re]
  exact div_pos hz hnsq

/-- Every passive series-parallel $RLC$ network has strictly positive real part on the open right
half-plane `{s : ℂ | 0 < s.re}` (Brune--Guillemin passivity theorem). -/
theorem IsPassive.re_evalComplexImpedance_pos {N : SeriesParallelNetwork ℝ} (hN : N.IsPassive)
    {s : ℂ} (hs : 0 < s.re) : 0 < (N.evalComplexImpedance s).re := by
  induction N with
  | resistor r =>
    simpa using hN
  | inductor l =>
    simp only [evalComplexImpedance_inductor, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact mul_pos hN hs
  | capacitor c =>
    simp only [evalComplexImpedance_capacitor]
    apply inv_re_pos_of_re_pos
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos hN hs
  | series N₁ N₂ ih₁ ih₂ =>
    simp only [evalComplexImpedance_series, Complex.add_re]
    exact add_pos (ih₁ hN.1) (ih₂ hN.2)
  | parallel N₁ N₂ ih₁ ih₂ =>
    simp only [evalComplexImpedance_parallel]
    apply inv_re_pos_of_re_pos
    rw [Complex.add_re]
    exact add_pos (inv_re_pos_of_re_pos (ih₁ hN.1)) (inv_re_pos_of_re_pos (ih₂ hN.2))

/-- On `{s : ℂ | 0 < s.re}`, both `numPoly` and `denPoly` of a passive network are nonvanishing and
their complex quotient equals `evalComplexImpedance`. -/
theorem IsPassive.aeval_numPoly_denPoly_ne_zero_and_eq {N : SeriesParallelNetwork ℝ}
    (hN : N.IsPassive) {s : ℂ} (hs : 0 < s.re) :
    aeval s N.numPoly ≠ 0 ∧ aeval s N.denPoly ≠ 0 ∧
      N.evalComplexImpedance s = aeval s N.numPoly / aeval s N.denPoly := by
  have hs_ne : s ≠ 0 := by intro h0; simp [h0] at hs
  induction N with
  | resistor r =>
    have hr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
    exact ⟨by simpa using hr, by simp, by simp⟩
  | inductor l =>
    have hl : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
    exact ⟨by simpa using mul_ne_zero hl hs_ne, by simp, by simp⟩
  | capacitor c =>
    have hc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
    exact ⟨by simp, by simpa using mul_ne_zero hc hs_ne, by simp [one_div]⟩
  | series N₁ N₂ ih₁ ih₂ =>
    rcases ih₁ hN.1 with ⟨hp₁, hq₁, heq₁⟩
    rcases ih₂ hN.2 with ⟨hp₂, hq₂, heq₂⟩
    have hsum_ne : N₁.evalComplexImpedance s + N₂.evalComplexImpedance s ≠ 0 := by
      intro h0
      have hre := add_pos (hN.1.re_evalComplexImpedance_pos hs)
        (hN.2.re_evalComplexImpedance_pos hs)
      rw [← Complex.add_re, h0, Complex.zero_re] at hre
      exact lt_irrefl 0 hre
    have heq_ser : N₁.evalComplexImpedance s + N₂.evalComplexImpedance s =
        (aeval s N₁.numPoly * aeval s N₂.denPoly + aeval s N₂.numPoly * aeval s N₁.denPoly) /
          (aeval s N₁.denPoly * aeval s N₂.denPoly) := by
      rw [heq₁, heq₂]
      field_simp
    have hnum_ne :
        aeval s N₁.numPoly * aeval s N₂.denPoly + aeval s N₂.numPoly * aeval s N₁.denPoly ≠ 0 := by
      intro h0
      apply hsum_ne
      rw [heq_ser, h0, zero_div]
    refine ⟨?_, ?_, ?_⟩
    · simpa [numPoly_series, map_add, map_mul] using hnum_ne
    · simpa [denPoly_series, map_mul] using mul_ne_zero hq₁ hq₂
    · simpa [evalComplexImpedance_series, numPoly_series, denPoly_series, map_add, map_mul]
        using heq_ser
  | parallel N₁ N₂ ih₁ ih₂ =>
    rcases ih₁ hN.1 with ⟨hp₁, hq₁, heq₁⟩
    rcases ih₂ hN.2 with ⟨hp₂, hq₂, heq₂⟩
    have hz₁_ne : N₁.evalComplexImpedance s ≠ 0 := by
      rw [heq₁]; exact div_ne_zero hp₁ hq₁
    have hz₂_ne : N₂.evalComplexImpedance s ≠ 0 := by
      rw [heq₂]; exact div_ne_zero hp₂ hq₂
    have hinv_sum_ne : (N₁.evalComplexImpedance s)⁻¹ + (N₂.evalComplexImpedance s)⁻¹ ≠ 0 := by
      intro h0
      have hre := add_pos (inv_re_pos_of_re_pos (hN.1.re_evalComplexImpedance_pos hs))
        (inv_re_pos_of_re_pos (hN.2.re_evalComplexImpedance_pos hs))
      rw [← Complex.add_re, h0, Complex.zero_re] at hre
      exact lt_irrefl 0 hre
    have hden_eq : (N₁.evalComplexImpedance s)⁻¹ + (N₂.evalComplexImpedance s)⁻¹ =
        (aeval s N₁.numPoly * aeval s N₂.denPoly + aeval s N₂.numPoly * aeval s N₁.denPoly) /
          (aeval s N₁.numPoly * aeval s N₂.numPoly) := by
      rw [heq₁, heq₂]
      field_simp
      ring
    have hden_ne :
        aeval s N₁.numPoly * aeval s N₂.denPoly + aeval s N₂.numPoly * aeval s N₁.denPoly ≠ 0 := by
      intro h0
      apply hinv_sum_ne
      rw [hden_eq, h0, zero_div]
    refine ⟨?_, ?_, ?_⟩
    · simpa [numPoly_parallel, map_mul] using mul_ne_zero hp₁ hp₂
    · simpa [denPoly_parallel, map_add, map_mul] using hden_ne
    · simp only [evalComplexImpedance_parallel, numPoly_parallel, denPoly_parallel, map_add,
        map_mul, hden_eq, inv_div]

end ComplexPassivity

end SeriesParallelNetwork

/-- Analytic positive-realness of a real rational function $Z(s) \in \mathrm{RatFunc}\,\mathbb{R}$
(Guillemin, 1957): $Z(s)$ has no poles in the open right half-plane
$\{s \in \mathbb{C} \mid 0 < \mathrm{Re}(s)\}$ and satisfies $\mathrm{Re}(Z(s)) \ge 0$ for every
$s \in \mathbb{C}$ with $0 < \mathrm{Re}(s)$. -/
def IsPositiveReal (Z : RatFunc ℝ) : Prop :=
  ∀ s : ℂ, 0 < s.re → aeval s Z.denom ≠ 0 ∧ 0 ≤ (aeval s Z.num / aeval s Z.denom).re

theorem isPositiveReal_iff (Z : RatFunc ℝ) :
    IsPositiveReal Z ↔
      ∀ s : ℂ, 0 < s.re → aeval s Z.denom ≠ 0 ∧ 0 ≤ (aeval s Z.num / aeval s Z.denom).re := by
  rfl

/-- Brune--Guillemin passivity theorem for series-parallel networks: the driving-point impedance of
every passive series-parallel $RLC$ network is positive real. -/
theorem SeriesParallelNetwork.IsPassive.isPositiveReal {N : SeriesParallelNetwork ℝ}
    (hN : N.IsPassive) : IsPositiveReal N.impedance := by
  intro s hs
  rcases hN.aeval_numPoly_denPoly_ne_zero_and_eq hs with ⟨_, hq_ne, heq⟩
  have hZ := hN.impedance_eq_numPoly_div_denPoly
  have hdvd : N.impedance.denom ∣ N.denPoly := by
    rw [hZ]
    exact RatFunc.denom_div_dvd N.numPoly N.denPoly
  rcases hdvd with ⟨R, hR⟩
  have hdenom_ne : aeval s N.impedance.denom ≠ 0 := by
    intro h0
    apply hq_ne
    rw [hR, map_mul, h0, zero_mul]
  have hnum_denom : N.impedance.num * N.denPoly = N.numPoly * N.impedance.denom := by
    have h1 := (RatFunc.num_div_denom N.impedance).trans hZ
    have hd1 : algebraMap ℝ[X] (RatFunc ℝ) N.impedance.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero N.impedance)
    have hd2 : algebraMap ℝ[X] (RatFunc ℝ) N.denPoly ≠ 0 :=
      RatFunc.algebraMap_ne_zero hN.denPoly_ne_zero
    rw [div_eq_div_iff hd1 hd2, ← map_mul, ← map_mul] at h1
    exact RatFunc.algebraMap_injective ℝ h1
  have hquot_eq : aeval s N.impedance.num / aeval s N.impedance.denom =
      aeval s N.numPoly / aeval s N.denPoly := by
    rw [div_eq_div_iff hdenom_ne hq_ne]
    simpa [map_mul] using congrArg (aeval s) hnum_denom
  refine ⟨hdenom_ne, ?_⟩
  rw [hquot_eq, ← heq]
  exact (hN.re_evalComplexImpedance_pos hs).le

/-- Non-vacuity witness: the parallel $RC$ network `parallel (resistor 1) (capacitor 1)` is passive,
has two elements and one reactive element, and realizes a positive-real rational impedance. -/
theorem isPositiveReal_rc_witness :
    let N : SeriesParallelNetwork ℝ := .parallel (.resistor 1) (.capacitor 1)
    N.IsPassive ∧ N.numElements = 2 ∧ N.numReactive = 1 ∧ IsPositiveReal N.impedance := by
  refine ⟨⟨zero_lt_one, zero_lt_one⟩, rfl, rfl, ?_⟩
  exact SeriesParallelNetwork.IsPassive.isPositiveReal (N := .parallel (.resistor 1) (.capacitor 1))
    ⟨zero_lt_one, zero_lt_one⟩

/-- Sharpness witness: a negative constant rational function `RatFunc.C (-1)` is not positive
real. -/
theorem not_isPositiveReal_neg_const : ¬ IsPositiveReal (RatFunc.C (-1 : ℝ)) := by
  intro h
  have h1 := (h 1 (by simp)).2
  have hnum : (RatFunc.C (-1 : ℝ)).num = C (-1 : ℝ) := by
    rw [← RatFunc.algebraMap_C, RatFunc.num_algebraMap]
  have hden : (RatFunc.C (-1 : ℝ)).denom = 1 := by
    rw [← RatFunc.algebraMap_C, RatFunc.denom_algebraMap]
  rw [hnum, hden] at h1
  simp at h1
  linarith

end Optimization
