module

public import PaperLib.NumericalAnalysis.Quadrature.GaussLobatto
public import PaperLib.NumericalAnalysis.TimeIntegration.TwoDerivativeRungeKutta.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two-Derivative Hermite–Birkhoff Tableaus and Banach Quadrature Remainder

Core two-derivative Hermite–Birkhoff Runge–Kutta tableau representations, quadrature order
conditions, Banach-space two-point Hermite–Taylor Peano-5 defect analysis, and $C^q$ stage
quadrature truncation bounds:

1. **Two-derivative Butcher tableaus and quadrature order**: `TwoDerivTableau`, canonical
   projection `TwoDerivTableau.ofButcherTableau` from
   `NumericalAnalysis.TwoDerivativeButcherTableau` with `hasQuadratureOrder_ofButcherTableau_iff`,
   row-sum norms, boundary node and FSAL-stage predicates (`IsZeroInitialNode`,
   `IsExplicitFirstStage`, `IsTerminalUnitNode`), `HasRowQuadratureOrder` and
   `HasQuadratureOrder`, monotonicity, and exact polynomial integration equivalence
   `hasRowQuadratureOrder_iff_integral_poly`.
2. **Banach-space two-point Hermite–Taylor defect**: `hermiteTwoPointMap`,
   `hermiteTwoPointDefect`, `hermiteTwoPointDefect_eq_peano_five`, and
   `norm_hermiteTwoPointDefect_le` ($M_5 |\Delta t|^5 / 720$, handling signed $\Delta t$).
3. **Stage quadrature operator and truncation error**: `quadEval` and
   `norm_quadEval_sub_exact_le` ($O(|\Delta t|^{q+1})$ for $C^q$ derivatives).

## Main declarations

* `HermiteBirkhoff.TwoDerivTableau`, `HermiteBirkhoff.TwoDerivTableau.ofButcherTableau`,
  `HermiteBirkhoff.TwoDerivTableau.hasQuadratureOrder_ofButcherTableau_iff`,
  `HermiteBirkhoff.TwoDerivTableau.rowWeightNorm1`,
  `HermiteBirkhoff.TwoDerivTableau.rowWeightNorm2`,
  `HermiteBirkhoff.TwoDerivTableau.rowSumNorm1`, `HermiteBirkhoff.TwoDerivTableau.rowSumNorm2`,
  `HermiteBirkhoff.TwoDerivTableau.maxNodeNorm`,
  `HermiteBirkhoff.TwoDerivTableau.IsZeroInitialNode`,
  `HermiteBirkhoff.TwoDerivTableau.IsExplicitFirstStage`,
  `HermiteBirkhoff.TwoDerivTableau.IsTerminalUnitNode`,
  `HermiteBirkhoff.TwoDerivTableau.HasRowQuadratureOrder`,
  `HermiteBirkhoff.TwoDerivTableau.HasQuadratureOrder`,
  `HermiteBirkhoff.TwoDerivTableau.hasRowQuadratureOrder_iff_integral_poly`.
* `HermiteBirkhoff.hermiteTwoPointMap`, `HermiteBirkhoff.hermiteTwoPointDefect`,
  `HermiteBirkhoff.hermiteTwoPointDefect_eq_peano_five`,
  `HermiteBirkhoff.norm_hermiteTwoPointDefect_le`,
  `HermiteBirkhoff.quadEval`, `HermiteBirkhoff.norm_quadEval_sub_exact_le`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Polynomial Topology

namespace HermiteBirkhoff

/-! ### Two-derivative Butcher tableaus and quadrature order conditions -/

/-- A two-derivative Hermite–Birkhoff Runge–Kutta tableau `(c, B^(1), B^(2))` with `s` stages. -/
@[ext]
structure TwoDerivTableau (s : ℕ) where
  /-- Stage abscissae `c_l`. -/
  nodes : Fin s → ℝ
  /-- First-derivative stage quadrature weights `B^{(1)}_{lj}`. -/
  weights1 : Matrix (Fin s) (Fin s) ℝ
  /-- Second-derivative stage quadrature weights `B^{(2)}_{lj}`. -/
  weights2 : Matrix (Fin s) (Fin s) ℝ

namespace TwoDerivTableau

section NormsAndPredicates

variable {s : ℕ}

/-- Absolute row-sum of `B^{(1)}` at row `l`: `∑ j, |T.weights1 l j|`. -/
def rowWeightNorm1 (T : TwoDerivTableau s) (l : Fin s) : ℝ := ∑ j : Fin s, |T.weights1 l j|

lemma rowWeightNorm1_def (T : TwoDerivTableau s) (l : Fin s) :
    T.rowWeightNorm1 l = ∑ j : Fin s, |T.weights1 l j| := rfl

@[simp, grind =]
lemma rowWeightNorm1_apply (T : TwoDerivTableau s) (l : Fin s) :
    T.rowWeightNorm1 l = ∑ j : Fin s, |T.weights1 l j| := rfl

/-- Nonnegativity of `rowWeightNorm1`. -/
theorem rowWeightNorm1_nonneg (T : TwoDerivTableau s) (l : Fin s) : 0 ≤ T.rowWeightNorm1 l :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Absolute row-sum of `B^{(2)}` at row `l`: `∑ j, |T.weights2 l j|`. -/
def rowWeightNorm2 (T : TwoDerivTableau s) (l : Fin s) : ℝ := ∑ j : Fin s, |T.weights2 l j|

lemma rowWeightNorm2_def (T : TwoDerivTableau s) (l : Fin s) :
    T.rowWeightNorm2 l = ∑ j : Fin s, |T.weights2 l j| := rfl

@[simp, grind =]
lemma rowWeightNorm2_apply (T : TwoDerivTableau s) (l : Fin s) :
    T.rowWeightNorm2 l = ∑ j : Fin s, |T.weights2 l j| := rfl

/-- Nonnegativity of `rowWeightNorm2`. -/
theorem rowWeightNorm2_nonneg (T : TwoDerivTableau s) (l : Fin s) : 0 ≤ T.rowWeightNorm2 l :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Row-sum `ℓ^∞` matrix norm `‖B^{(1)}‖_∞ = max_l ∑_j |B^{(1)}_{lj}|` (`0` if `s = 0`). -/
def rowSumNorm1 (T : TwoDerivTableau s) : ℝ :=
  ↑(Finset.univ.sup fun l : Fin s ↦ ∑ j : Fin s, ‖T.weights1 l j‖₊)

lemma rowSumNorm1_def (T : TwoDerivTableau s) :
    T.rowSumNorm1 = ↑(Finset.univ.sup fun l : Fin s ↦ ∑ j : Fin s, ‖T.weights1 l j‖₊) := rfl

/-- Nonnegativity of `rowSumNorm1`. -/
theorem rowSumNorm1_nonneg (T : TwoDerivTableau s) : 0 ≤ T.rowSumNorm1 := NNReal.coe_nonneg _

/-- Row bound `T.rowWeightNorm1 l ≤ T.rowSumNorm1`. -/
theorem rowWeightNorm1_le_rowSumNorm1 (T : TwoDerivTableau s) (l : Fin s) :
    T.rowWeightNorm1 l ≤ T.rowSumNorm1 := by
  have hsup : ((∑ j : Fin s, ‖T.weights1 l j‖₊ : NNReal) : ℝ) ≤ T.rowSumNorm1 :=
    NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun m : Fin s ↦ ∑ j : Fin s, ‖T.weights1 m j‖₊) (Finset.mem_univ l))
  simpa [rowWeightNorm1_apply, NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using hsup

/-- Row-sum `ℓ^∞` matrix norm `‖B^{(2)}‖_∞ = max_l ∑_j |B^{(2)}_{lj}|` (`0` if `s = 0`). -/
def rowSumNorm2 (T : TwoDerivTableau s) : ℝ :=
  ↑(Finset.univ.sup fun l : Fin s ↦ ∑ j : Fin s, ‖T.weights2 l j‖₊)

lemma rowSumNorm2_def (T : TwoDerivTableau s) :
    T.rowSumNorm2 = ↑(Finset.univ.sup fun l : Fin s ↦ ∑ j : Fin s, ‖T.weights2 l j‖₊) := rfl

/-- Nonnegativity of `rowSumNorm2`. -/
theorem rowSumNorm2_nonneg (T : TwoDerivTableau s) : 0 ≤ T.rowSumNorm2 := NNReal.coe_nonneg _

/-- Row bound `T.rowWeightNorm2 l ≤ T.rowSumNorm2`. -/
theorem rowWeightNorm2_le_rowSumNorm2 (T : TwoDerivTableau s) (l : Fin s) :
    T.rowWeightNorm2 l ≤ T.rowSumNorm2 := by
  have hsup : ((∑ j : Fin s, ‖T.weights2 l j‖₊ : NNReal) : ℝ) ≤ T.rowSumNorm2 :=
    NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun m : Fin s ↦ ∑ j : Fin s, ‖T.weights2 m j‖₊) (Finset.mem_univ l))
  simpa [rowWeightNorm2_apply, NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using hsup

/-- Maximum node magnitude `max_j |c_j|` (`0` if `s = 0`). -/
def maxNodeNorm (T : TwoDerivTableau s) : ℝ :=
  ↑(Finset.univ.sup fun j : Fin s ↦ ‖T.nodes j‖₊)

lemma maxNodeNorm_def (T : TwoDerivTableau s) :
    T.maxNodeNorm = ↑(Finset.univ.sup fun j : Fin s ↦ ‖T.nodes j‖₊) := rfl

/-- Nonnegativity of `maxNodeNorm`. -/
theorem maxNodeNorm_nonneg (T : TwoDerivTableau s) : 0 ≤ T.maxNodeNorm := NNReal.coe_nonneg _

/-- Pointwise node bound `|T.nodes j| ≤ T.maxNodeNorm`. -/
theorem abs_node_le_maxNodeNorm (T : TwoDerivTableau s) (j : Fin s) :
    |T.nodes j| ≤ T.maxNodeNorm := by
  have hsup : ((‖T.nodes j‖₊ : NNReal) : ℝ) ≤ T.maxNodeNorm :=
    NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun m : Fin s ↦ ‖T.nodes m‖₊) (Finset.mem_univ j))
  simpa [coe_nnNorm, Real.norm_eq_abs] using hsup

/-- A tableau has zero initial node if `c_0 = 0`. -/
def IsZeroInitialNode [NeZero s] (T : TwoDerivTableau s) : Prop := T.nodes 0 = 0

lemma isZeroInitialNode_def [NeZero s] (T : TwoDerivTableau s) :
    T.IsZeroInitialNode = (T.nodes 0 = 0) := rfl

@[simp, grind =]
lemma isZeroInitialNode_iff [NeZero s] {T : TwoDerivTableau s} :
    T.IsZeroInitialNode ↔ T.nodes 0 = 0 := Iff.rfl

/-- A tableau has an explicit first stage if row `0` of both `B^{(1)}` and `B^{(2)}` vanishes. -/
def IsExplicitFirstStage [NeZero s] (T : TwoDerivTableau s) : Prop :=
  (∀ j : Fin s, T.weights1 0 j = 0) ∧ (∀ j : Fin s, T.weights2 0 j = 0)

lemma isExplicitFirstStage_def [NeZero s] (T : TwoDerivTableau s) :
    T.IsExplicitFirstStage =
      ((∀ j : Fin s, T.weights1 0 j = 0) ∧ (∀ j : Fin s, T.weights2 0 j = 0)) := rfl

@[simp, grind =]
lemma isExplicitFirstStage_iff [NeZero s] {T : TwoDerivTableau s} :
    T.IsExplicitFirstStage ↔
      ((∀ j : Fin s, T.weights1 0 j = 0) ∧ (∀ j : Fin s, T.weights2 0 j = 0)) := Iff.rfl

/-- A tableau has terminal unit node if its final node equals `1`. -/
def IsTerminalUnitNode [NeZero s] (T : TwoDerivTableau s) : Prop :=
  T.nodes ⟨s - 1, Nat.sub_lt (NeZero.pos s) Nat.zero_lt_one⟩ = 1

lemma isTerminalUnitNode_def [NeZero s] (T : TwoDerivTableau s) :
    T.IsTerminalUnitNode =
      (T.nodes ⟨s - 1, Nat.sub_lt (NeZero.pos s) Nat.zero_lt_one⟩ = 1) := rfl

@[simp, grind =]
lemma isTerminalUnitNode_iff [NeZero s] {T : TwoDerivTableau s} :
    T.IsTerminalUnitNode ↔
      T.nodes ⟨s - 1, Nat.sub_lt (NeZero.pos s) Nat.zero_lt_one⟩ = 1 := Iff.rfl

/-- Stage `l` of `T` has two-derivative Hermite–Birkhoff quadrature order `q` if for every
`k < q`, the quadrature formula integrates `τ ↦ τ ^ k` on `[0, c_l]` exactly using nodal values
`c_j ^ k` and nodal derivatives `(X ^ k)'(c_j)`. -/
def HasRowQuadratureOrder (T : TwoDerivTableau s) (l : Fin s) (q : ℕ) : Prop :=
  ∀ k : ℕ, k < q →
    ∑ j : Fin s, T.weights1 l j * T.nodes j ^ k +
        ∑ j : Fin s, T.weights2 l j * (if k = 0 then 0 else (k : ℝ) * T.nodes j ^ (k - 1)) =
      T.nodes l ^ (k + 1) / ((k : ℝ) + 1)

lemma hasRowQuadratureOrder_def (T : TwoDerivTableau s) (l : Fin s) (q : ℕ) :
    T.HasRowQuadratureOrder l q =
      (∀ k : ℕ, k < q →
        ∑ j : Fin s, T.weights1 l j * T.nodes j ^ k +
            ∑ j : Fin s, T.weights2 l j * (if k = 0 then 0 else (k : ℝ) * T.nodes j ^ (k - 1)) =
          T.nodes l ^ (k + 1) / ((k : ℝ) + 1)) := rfl

@[simp, grind =]
lemma hasRowQuadratureOrder_iff {T : TwoDerivTableau s} {l : Fin s} {q : ℕ} :
    T.HasRowQuadratureOrder l q ↔
      ∀ k : ℕ, k < q →
        ∑ j : Fin s, T.weights1 l j * T.nodes j ^ k +
            ∑ j : Fin s, T.weights2 l j * (if k = 0 then 0 else (k : ℝ) * T.nodes j ^ (k - 1)) =
          T.nodes l ^ (k + 1) / ((k : ℝ) + 1) := Iff.rfl

/-- All stages of `T` have two-derivative quadrature order `q`. -/
def HasQuadratureOrder (T : TwoDerivTableau s) (q : ℕ) : Prop :=
  ∀ l : Fin s, T.HasRowQuadratureOrder l q

lemma hasQuadratureOrder_def (T : TwoDerivTableau s) (q : ℕ) :
    T.HasQuadratureOrder q = ∀ l : Fin s, T.HasRowQuadratureOrder l q := rfl

@[simp, grind =]
lemma hasQuadratureOrder_iff {T : TwoDerivTableau s} {q : ℕ} :
    T.HasQuadratureOrder q ↔ ∀ l : Fin s, T.HasRowQuadratureOrder l q := Iff.rfl

/-- Monotonicity of row quadrature order (`q₁ ≤ q₂`). -/
theorem HasRowQuadratureOrder.mono {T : TwoDerivTableau s} {l : Fin s} {q₁ q₂ : ℕ}
    (hq : q₁ ≤ q₂) (hT : T.HasRowQuadratureOrder l q₂) : T.HasRowQuadratureOrder l q₁ :=
  fun k hk ↦ hT k (Nat.lt_of_lt_of_le hk hq)

/-- Monotonicity of tableau quadrature order (`q₁ ≤ q₂`). -/
theorem HasQuadratureOrder.mono {T : TwoDerivTableau s} {q₁ q₂ : ℕ}
    (hq : q₁ ≤ q₂) (hT : T.HasQuadratureOrder q₂) : T.HasQuadratureOrder q₁ :=
  fun l ↦ (hT l).mono hq

/-- Canonical stage-quadrature projection from `NumericalAnalysis.TwoDerivativeButcherTableau`,
retaining the stage abscissae `c` and stage weight matrices `(A^{(1)}, A^{(2)})`. -/
def ofButcherTableau (B : NumericalAnalysis.TwoDerivativeButcherTableau s) :
    TwoDerivTableau s where
  nodes := B.nodes
  weights1 := B.matrix1
  weights2 := B.matrix2

lemma ofButcherTableau_def (B : NumericalAnalysis.TwoDerivativeButcherTableau s) :
    ofButcherTableau B = ⟨B.nodes, B.matrix1, B.matrix2⟩ := rfl

@[simp, grind =]
lemma ofButcherTableau_nodes (B : NumericalAnalysis.TwoDerivativeButcherTableau s) :
    (ofButcherTableau B).nodes = B.nodes := rfl

@[simp, grind =]
lemma ofButcherTableau_weights1 (B : NumericalAnalysis.TwoDerivativeButcherTableau s) :
    (ofButcherTableau B).weights1 = B.matrix1 := rfl

@[simp, grind =]
lemma ofButcherTableau_weights2 (B : NumericalAnalysis.TwoDerivativeButcherTableau s) :
    (ofButcherTableau B).weights2 = B.matrix2 := rfl

/-- Characterization of row quadrature order `q` by exact integration of every polynomial `p` of
degree strictly less than `q` on `[0, c_l]`. -/
theorem hasRowQuadratureOrder_iff_integral_poly {T : TwoDerivTableau s} {l : Fin s} {q : ℕ} :
    T.HasRowQuadratureOrder l q ↔
      ∀ p : ℝ[X], p.natDegree < q →
        ∑ j : Fin s, T.weights1 l j * p.eval (T.nodes j) +
            ∑ j : Fin s, T.weights2 l j * p.derivative.eval (T.nodes j) =
          ∫ τ in (0 : ℝ)..(T.nodes l), p.eval τ := by
  constructor
  · intro hT p hp
    have hsum_p : ∀ τ : ℝ, p.eval τ =
        ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * τ ^ k := fun τ ↦ by
      conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
      simp [Polynomial.eval_finsetSum]
    have hdp : ∀ τ : ℝ, p.derivative.eval τ =
        ∑ k ∈ Finset.range (p.natDegree + 1),
          p.coeff k * (if k = 0 then 0 else (k : ℝ) * τ ^ (k - 1)) := fun τ ↦ by
      have hp_poly : p.derivative =
          ∑ k ∈ Finset.range (p.natDegree + 1),
            (Polynomial.C (p.coeff k) * (Polynomial.X ^ k : ℝ[X])).derivative := by
        conv_lhs => rw [p.as_sum_range_C_mul_X_pow, map_sum]
      rw [hp_poly, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      cases k with
      | zero => simp
      | succ m => simp
    have h1 : ∑ j : Fin s, T.weights1 l j * p.eval (T.nodes j) =
        ∑ k ∈ Finset.range (p.natDegree + 1),
          p.coeff k * ∑ j : Fin s, T.weights1 l j * T.nodes j ^ k := by
      simp_rw [hsum_p, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : ∑ j : Fin s, T.weights2 l j * p.derivative.eval (T.nodes j) =
        ∑ k ∈ Finset.range (p.natDegree + 1),
          p.coeff k * ∑ j : Fin s,
            T.weights2 l j * (if k = 0 then 0 else (k : ℝ) * T.nodes j ^ (k - 1)) := by
      simp_rw [hdp, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hint : ∫ τ in (0 : ℝ)..(T.nodes l), p.eval τ =
        ∑ k ∈ Finset.range (p.natDegree + 1),
          p.coeff k * (T.nodes l ^ (k + 1) / ((k : ℝ) + 1)) := by
      simp_rw [hsum_p]
      rw [intervalIntegral.integral_finsetSum fun k _ ↦
        (by fun_prop : Continuous fun τ : ℝ ↦ p.coeff k * τ ^ k).intervalIntegrable _ _]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k),
        sub_zero]
    rw [h1, h2, ← Finset.sum_add_distrib, hint]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkq : k < q := Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hp
    rw [← mul_add, hT k hkq]
  · intro hp k hk
    have hdeg : (Polynomial.X ^ k : ℝ[X]).natDegree < q := by
      rw [Polynomial.natDegree_X_pow]
      exact hk
    have hspec := hp (Polynomial.X ^ k) hdeg
    have hder : ∀ x : ℝ, (Polynomial.X ^ k : ℝ[X]).derivative.eval x =
        if k = 0 then 0 else (k : ℝ) * x ^ (k - 1) := fun x ↦ by
      cases k with
      | zero => simp
      | succ m => simp
    have hint : ∫ τ in (0 : ℝ)..(T.nodes l), (Polynomial.X ^ k : ℝ[X]).eval τ =
        T.nodes l ^ (k + 1) / ((k : ℝ) + 1) := by
      simp [integral_pow]
    simpa [hder, hint] using hspec

/-- Exact equivalence between `HasQuadratureOrder q` of `ofButcherTableau B` and `HasStageOrder q`
of `B : NumericalAnalysis.TwoDerivativeButcherTableau s`. -/
theorem hasQuadratureOrder_ofButcherTableau_iff
    {B : NumericalAnalysis.TwoDerivativeButcherTableau s} {q : ℕ} :
    (ofButcherTableau B).HasQuadratureOrder q ↔ B.HasStageOrder q := by
  rw [hasQuadratureOrder_iff, NumericalAnalysis.TwoDerivativeButcherTableau.hasStageOrder_iff_poly]
  exact forall_congr' fun _ ↦ hasRowQuadratureOrder_iff_integral_poly

end NormsAndPredicates

end TwoDerivTableau

/-! ### Banach-space two-point Hermite–Taylor map and Peano error analysis -/

section HermiteTwoPoint

private lemma add_mul_mem_uIcc_of_mem_Icc {t₀ dt s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    t₀ + s * dt ∈ Set.uIcc t₀ (t₀ + dt) := by
  by_cases hdt : 0 ≤ dt
  · rw [Set.uIcc_of_le (by linarith)]
    exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  · have hdt' : dt ≤ 0 := le_of_not_ge hdt
    rw [Set.uIcc_of_ge (by linarith)]
    exact ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Two-point fourth-order Hermite–Taylor update over any real module `E`:
`u₀ + (dt / 2) • (g₀ + g₁) + (dt ^ 2 / 12) • (h₀ - h₁)`. -/
def hermiteTwoPointMap (dt : ℝ) (u₀ g₀ h₀ g₁ h₁ : E) : E :=
  u₀ + (dt / 2) • (g₀ + g₁) + (dt ^ 2 / 12) • (h₀ - h₁)

lemma hermiteTwoPointMap_def (dt : ℝ) (u₀ g₀ h₀ g₁ h₁ : E) :
    hermiteTwoPointMap dt u₀ g₀ h₀ g₁ h₁ =
      u₀ + (dt / 2) • (g₀ + g₁) + (dt ^ 2 / 12) • (h₀ - h₁) := rfl

@[simp, grind =]
lemma hermiteTwoPointMap_zero (u₀ g₀ h₀ g₁ h₁ : E) :
    hermiteTwoPointMap 0 u₀ g₀ h₀ g₁ h₁ = u₀ := by
  simp [hermiteTwoPointMap_def]

/-- Two-point fourth-order Hermite–Taylor residual over any real module `E`:
`u₁ - hermiteTwoPointMap dt u₀ g₀ h₀ g₁ h₁`. -/
def hermiteTwoPointDefect (dt : ℝ) (u₀ u₁ g₀ g₁ h₀ h₁ : E) : E :=
  u₁ - hermiteTwoPointMap dt u₀ g₀ h₀ g₁ h₁

lemma hermiteTwoPointDefect_def (dt : ℝ) (u₀ u₁ g₀ g₁ h₀ h₁ : E) :
    hermiteTwoPointDefect dt u₀ u₁ g₀ g₁ h₀ h₁ =
      u₁ - hermiteTwoPointMap dt u₀ g₀ h₀ g₁ h₁ := rfl

/-- For unit step `dt = 1` over `ℝ`, `hermiteTwoPointMap` coincides with
`Quadrature.hermiteTwoPointEval`. -/
theorem hermiteTwoPointMap_one_real (u₀ g₀ h₀ g₁ h₁ : ℝ) :
    hermiteTwoPointMap 1 u₀ g₀ h₀ g₁ h₁ = Quadrature.hermiteTwoPointEval u₀ g₀ h₀ g₁ h₁ := by
  rw [hermiteTwoPointMap_def, Quadrature.hermiteTwoPointEval_def]
  simp only [smul_eq_mul, one_pow]

/-- For unit step `dt = 1` over `ℝ`, `hermiteTwoPointDefect` coincides with
`Quadrature.hermiteTwoPointResidual`. -/
theorem hermiteTwoPointDefect_one_real (u₀ u₁ g₀ g₁ h₀ h₁ : ℝ) :
    hermiteTwoPointDefect 1 u₀ u₁ g₀ g₁ h₀ h₁ =
      Quadrature.hermiteTwoPointResidual u₀ u₁ g₀ g₁ h₀ h₁ := by
  rw [hermiteTwoPointDefect_def, Quadrature.hermiteTwoPointResidual_def,
    hermiteTwoPointMap_one_real]

end Module

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Banach-space order-5 Peano kernel representation** for the two-point Hermite–Taylor defect:
`hermiteTwoPointDefect dt (y t₀) (y (t₀ + dt)) ... =
(dt ^ 5 / 24) • ∫_0^1 s^2 (1 - s)^2 y^(5)(t₀ + s dt) ds`. -/
theorem hermiteTwoPointDefect_eq_peano_five [CompleteSpace E]
    {y y₁ y₂ y₃ y₄ y₅ : ℝ → E} {t₀ dt : ℝ}
    (hy : ∀ t ∈ Set.uIcc t₀ (t₀ + dt), HasDerivAt y (y₁ t) t)
    (hy₁ : ∀ t ∈ Set.uIcc t₀ (t₀ + dt), HasDerivAt y₁ (y₂ t) t)
    (hy₂ : ∀ t ∈ Set.uIcc t₀ (t₀ + dt), HasDerivAt y₂ (y₃ t) t)
    (hy₃ : ∀ t ∈ Set.uIcc t₀ (t₀ + dt), HasDerivAt y₃ (y₄ t) t)
    (hy₄ : ∀ t ∈ Set.uIcc t₀ (t₀ + dt), HasDerivAt y₄ (y₅ t) t)
    (hcont₅ : ContinuousOn y₅ (Set.uIcc t₀ (t₀ + dt))) :
    hermiteTwoPointDefect dt (y t₀) (y (t₀ + dt)) (y₁ t₀) (y₁ (t₀ + dt)) (y₂ t₀)
        (y₂ (t₀ + dt)) =
      (dt ^ 5 / 24) • ∫ s in (0 : ℝ)..1, (s ^ 2 * (1 - s) ^ 2) • y₅ (t₀ + s * dt) := by
  let F : ℝ → E := fun s ↦
    (s ^ 2 * (1 - s) ^ 2 / 24 * dt ^ 4) • y₄ (t₀ + s * dt) -
      (s * (1 - s) * (1 - 2 * s) / 12 * dt ^ 3) • y₃ (t₀ + s * dt) +
      ((1 - 6 * s + 6 * s ^ 2) / 12 * dt ^ 2) • y₂ (t₀ + s * dt) -
      ((s - 1 / 2) * dt) • y₁ (t₀ + s * dt) + y (t₀ + s * dt)
  have hcomp : ∀ (k k' : ℝ → E)
      (hk : ∀ t ∈ Set.uIcc t₀ (t₀ + dt), HasDerivAt k (k' t) t),
      ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun τ ↦ k (t₀ + τ * dt)) (dt • k' (t₀ + s * dt)) s := fun k k' hk s hs ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hs
    have ha : HasDerivAt (fun τ : ℝ ↦ t₀ + τ * dt) dt s :=
      (((hasDerivAt_id s).mul_const dt).const_add t₀).congr_deriv (one_mul dt)
    exact (hk (t₀ + s * dt) (add_mul_mem_uIcc_of_mem_Icc hs)).scomp s ha
  have hF : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((s ^ 2 * (1 - s) ^ 2 / 24 * dt ^ 5) • y₅ (t₀ + s * dt)) s := by
    intro s hs
    have h0 := hcomp y y₁ hy s hs
    have h1 := hcomp y₁ y₂ hy₁ s hs
    have h2 := hcomp y₂ y₃ hy₂ s hs
    have h3 := hcomp y₃ y₄ hy₃ s hs
    have h4 := hcomp y₄ y₅ hy₄ s hs
    have hsub1 : HasDerivAt (fun τ : ℝ ↦ 1 - τ) (-1) s :=
      ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)).congr_deriv (zero_sub 1)
    have hsub2 : HasDerivAt (fun τ : ℝ ↦ 1 - 2 * τ) (-2) s :=
      ((hasDerivAt_const s (1 : ℝ)).fun_sub
        ((hasDerivAt_id s).const_mul (2 : ℝ))).congr_deriv (by ring)
    have hsq1 : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    have hsq2 : HasDerivAt (fun τ : ℝ ↦ (1 - τ) ^ 2) (2 * (1 - s) * (-1)) s :=
      ((hasDerivAt_pow 2 (1 - s)).comp s hsub1).congr_deriv (by simp)
    have hd4 : HasDerivAt (fun τ : ℝ ↦ τ ^ 2 * (1 - τ) ^ 2 / 24 * dt ^ 4)
        (s * (1 - s) * (1 - 2 * s) / 12 * dt ^ 4) s :=
      (((hsq1.fun_mul hsq2).div_const 24).mul_const (dt ^ 4)).congr_deriv (by ring)
    have hd3 : HasDerivAt (fun τ : ℝ ↦ τ * (1 - τ) * (1 - 2 * τ) / 12 * dt ^ 3)
        ((1 - 6 * s + 6 * s ^ 2) / 12 * dt ^ 3) s :=
      ((((((hasDerivAt_id s).fun_mul hsub1).fun_mul hsub2).div_const 12).mul_const
        (dt ^ 3))).congr_deriv (by dsimp only [id]; ring)
    have hd2 : HasDerivAt (fun τ : ℝ ↦ (1 - 6 * τ + 6 * τ ^ 2) / 12 * dt ^ 2)
        ((s - 1 / 2) * dt ^ 2) s := by
      have ha : HasDerivAt (fun τ : ℝ ↦ 1 - 6 * τ) (-6) s :=
        ((hasDerivAt_const s (1 : ℝ)).fun_sub
          ((hasDerivAt_id s).const_mul (6 : ℝ))).congr_deriv (by ring)
      have hb : HasDerivAt (fun τ : ℝ ↦ 6 * τ ^ 2) (12 * s) s :=
        (hsq1.const_mul (6 : ℝ)).congr_deriv (by ring)
      exact ((((ha.fun_add hb).div_const 12).mul_const (dt ^ 2))).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun τ : ℝ ↦ (τ - 1 / 2) * dt) dt s :=
      (((hasDerivAt_id s).sub_const (1 / 2 : ℝ)).mul_const dt).congr_deriv (one_mul dt)
    have hsum := (((hd4.fun_smul h4).fun_sub (hd3.fun_smul h3)).fun_add
      (hd2.fun_smul h2)).fun_sub (hd1.fun_smul h1) |>.fun_add h0
    exact hsum.congr_deriv (by module)
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ (s ^ 2 * (1 - s) ^ 2 / 24 * dt ^ 5) • y₅ (t₀ + s * dt))
      MeasureTheory.volume 0 1 := by
    have hcont_map : ContinuousOn (fun s : ℝ ↦ y₅ (t₀ + s * dt)) (Set.Icc 0 1) :=
      hcont₅.comp (by fun_prop : Continuous fun s : ℝ ↦ t₀ + s * dt).continuousOn
        fun s hs ↦ add_mul_mem_uIcc_of_mem_Icc hs
    have hcont_tot : ContinuousOn
        (fun s : ℝ ↦ (s ^ 2 * (1 - s) ^ 2 / 24 * dt ^ 5) • y₅ (t₀ + s * dt)) (Set.Icc 0 1) :=
      (by fun_prop : Continuous fun s : ℝ ↦ s ^ 2 * (1 - s) ^ 2 / 24 * dt ^ 5).continuousOn.smul
        hcont_map
    exact hcont_tot.intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
  have hpull : ∫ s in (0 : ℝ)..1, (s ^ 2 * (1 - s) ^ 2 / 24 * dt ^ 5) • y₅ (t₀ + s * dt) =
      (dt ^ 5 / 24) • ∫ s in (0 : ℝ)..1, (s ^ 2 * (1 - s) ^ 2) • y₅ (t₀ + s * dt) := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [smul_smul]
    congr 1
    ring
  have hF1 : F 1 = (1 / 12 * dt ^ 2) • y₂ (t₀ + dt) - (dt / 2) • y₁ (t₀ + dt) + y (t₀ + dt) := by
    simp only [F]
    have c4 : (1 : ℝ) ^ 2 * (1 - 1) ^ 2 / 24 * dt ^ 4 = 0 := by ring
    have c3 : (1 : ℝ) * (1 - 1) * (1 - 2 * 1) / 12 * dt ^ 3 = 0 := by ring
    have c2 : (1 - 6 * (1 : ℝ) + 6 * 1 ^ 2) / 12 * dt ^ 2 = 1 / 12 * dt ^ 2 := by ring
    have c1 : ((1 : ℝ) - 1 / 2) * dt = dt / 2 := by ring
    rw [c4, c3, c2, c1, zero_smul, zero_smul, one_mul, sub_zero, zero_add]
  have hF0 : F 0 = (1 / 12 * dt ^ 2) • y₂ t₀ + (dt / 2) • y₁ t₀ + y t₀ := by
    simp only [F]
    have c4 : (0 : ℝ) ^ 2 * (1 - 0) ^ 2 / 24 * dt ^ 4 = 0 := by ring
    have c3 : (0 : ℝ) * (1 - 0) * (1 - 2 * 0) / 12 * dt ^ 3 = 0 := by ring
    have c2 : (1 - 6 * (0 : ℝ) + 6 * 0 ^ 2) / 12 * dt ^ 2 = 1 / 12 * dt ^ 2 := by ring
    have c1 : ((0 : ℝ) - 1 / 2) * dt = -(dt / 2) := by ring
    rw [c4, c3, c2, c1, zero_smul, zero_smul, zero_mul, add_zero, sub_zero, zero_add,
      neg_smul, sub_neg_eq_add]
  rw [hpull] at hftc
  rw [hftc, hF1, hF0, hermiteTwoPointDefect_def, hermiteTwoPointMap_def]
  module

/-- **Sharp order-5 Peano bound for the two-point Hermite–Taylor defect** in any real normed space
`E` (valid for signed `dt : ℝ`): if `‖y^(5)‖ ≤ M₅` on `uIcc t₀ (t₀ + dt)`, then
`‖hermiteTwoPointDefect dt ...‖ ≤ M₅ * |dt| ^ 5 / 720`. -/
theorem norm_hermiteTwoPointDefect_le {y y₁ y₂ y₃ y₄ y₅ : ℝ → E} {t₀ dt M₅ : ℝ}
    (hy : ∀ t ∈ Set.uIcc t₀ (t₀ + dt), HasDerivAt y (y₁ t) t)
    (hy₁ : ∀ t ∈ Set.uIcc t₀ (t₀ + dt), HasDerivAt y₁ (y₂ t) t)
    (hy₂ : ∀ t ∈ Set.uIcc t₀ (t₀ + dt), HasDerivAt y₂ (y₃ t) t)
    (hy₃ : ∀ t ∈ Set.uIcc t₀ (t₀ + dt), HasDerivAt y₃ (y₄ t) t)
    (hy₄ : ∀ t ∈ Set.uIcc t₀ (t₀ + dt), HasDerivAt y₄ (y₅ t) t)
    (hcont₅ : ContinuousOn y₅ (Set.uIcc t₀ (t₀ + dt)))
    (hbound : ∀ t ∈ Set.uIcc t₀ (t₀ + dt), ‖y₅ t‖ ≤ M₅) :
    ‖hermiteTwoPointDefect dt (y t₀) (y (t₀ + dt)) (y₁ t₀) (y₁ (t₀ + dt)) (y₂ t₀)
        (y₂ (t₀ + dt))‖ ≤ M₅ * |dt| ^ 5 / 720 := by
  let d := hermiteTwoPointDefect dt (y t₀) (y (t₀ + dt)) (y₁ t₀) (y₁ (t₀ + dt)) (y₂ t₀)
    (y₂ (t₀ + dt))
  obtain ⟨φ, hφ_norm, hφ_eq⟩ := exists_dual_vector'' ℝ d
  let f : ℝ → ℝ := fun s ↦ φ (y (t₀ + s * dt))
  let f₁ : ℝ → ℝ := fun s ↦ dt * φ (y₁ (t₀ + s * dt))
  let f₂ : ℝ → ℝ := fun s ↦ dt ^ 2 * φ (y₂ (t₀ + s * dt))
  let f₃ : ℝ → ℝ := fun s ↦ dt ^ 3 * φ (y₃ (t₀ + s * dt))
  let f₄ : ℝ → ℝ := fun s ↦ dt ^ 4 * φ (y₄ (t₀ + s * dt))
  let f₅ : ℝ → ℝ := fun s ↦ dt ^ 5 * φ (y₅ (t₀ + s * dt))
  have hchain : ∀ (m : ℕ) (k k' : ℝ → E)
      (hk : ∀ t ∈ Set.uIcc t₀ (t₀ + dt), HasDerivAt k (k' t) t),
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun τ ↦ dt ^ m * φ (k (t₀ + τ * dt)))
          (dt ^ (m + 1) * φ (k' (t₀ + s * dt))) s := fun m k k' hk s hs ↦ by
    have ha : HasDerivAt (fun τ : ℝ ↦ t₀ + τ * dt) dt s :=
      (((hasDerivAt_id s).mul_const dt).const_add t₀).congr_deriv (one_mul dt)
    have hk' : HasDerivAt (fun τ ↦ k (t₀ + τ * dt)) (dt • k' (t₀ + s * dt)) s :=
      (hk (t₀ + s * dt) (add_mul_mem_uIcc_of_mem_Icc hs)).scomp s ha
    have hφk : HasDerivAt (fun τ ↦ φ (k (t₀ + τ * dt))) (φ (dt • k' (t₀ + s * dt))) s :=
      φ.hasFDerivAt.comp_hasDerivAt s hk'
    exact (hφk.const_mul (dt ^ m)).congr_deriv (by rw [map_smul, smul_eq_mul, pow_succ]; ring)
  have hcont_f₅ : ContinuousOn f₅ (Set.Icc 0 1) := by
    have hmap : ContinuousOn (fun s : ℝ ↦ y₅ (t₀ + s * dt)) (Set.Icc 0 1) :=
      hcont₅.comp (by fun_prop : Continuous fun s : ℝ ↦ t₀ + s * dt).continuousOn
        fun _ hs ↦ add_mul_mem_uIcc_of_mem_Icc hs
    exact continuousOn_const.mul (φ.continuous.comp_continuousOn hmap)
  have hbound_f₅ : ∀ s ∈ Set.Icc (0 : ℝ) 1, |f₅ s| ≤ M₅ * |dt| ^ 5 := fun s hs ↦ by
    have hmem : t₀ + s * dt ∈ Set.uIcc t₀ (t₀ + dt) := add_mul_mem_uIcc_of_mem_Icc hs
    have hφy : |φ (y₅ (t₀ + s * dt))| ≤ M₅ := by
      rw [← Real.norm_eq_abs]
      exact (φ.le_opNorm _).trans
        ((mul_le_mul hφ_norm (hbound _ hmem) (norm_nonneg _) zero_le_one).trans_eq (one_mul M₅))
    calc |f₅ s| = |dt| ^ 5 * |φ (y₅ (t₀ + s * dt))| := by
          simp only [f₅, abs_mul, abs_pow]
      _ ≤ |dt| ^ 5 * M₅ := mul_le_mul_of_nonneg_left hφy (by positivity)
      _ = M₅ * |dt| ^ 5 := mul_comm _ _
  have hpeano := Quadrature.abs_hermiteTwoPointResidual_le_of_deriv_five (f := f) (f₁ := f₁)
    (f₂ := f₂) (f₃ := f₃) (f₄ := f₄) (f₅ := f₅)
    (fun s hs ↦ by simpa [f, f₁] using hchain 0 y y₁ hy s hs)
    (fun s hs ↦ by simpa [f₁, f₂] using hchain 1 y₁ y₂ hy₁ s hs)
    (fun s hs ↦ by simpa [f₂, f₃] using hchain 2 y₂ y₃ hy₂ s hs)
    (fun s hs ↦ by simpa [f₃, f₄] using hchain 3 y₃ y₄ hy₃ s hs)
    (fun s hs ↦ by simpa [f₄, f₅] using hchain 4 y₄ y₅ hy₄ s hs)
    hcont_f₅ hbound_f₅
  have hφd : φ d =
      Quadrature.hermiteTwoPointResidual (f 0) (f 1) (f₁ 0) (f₁ 1) (f₂ 0) (f₂ 1) := by
    rw [Quadrature.hermiteTwoPointResidual_eq_sub]
    simp only [d, hermiteTwoPointDefect_def, hermiteTwoPointMap_def, map_sub, map_add, map_smul,
      smul_eq_mul, f, f₁, f₂, zero_mul, add_zero, one_mul]
    ring
  calc ‖d‖ = |φ d| := by
        rw [hφ_eq, RCLike.ofReal_real_eq_id, id_eq, abs_of_nonneg (norm_nonneg _)]
    _ ≤ M₅ * |dt| ^ 5 / 720 := by rwa [hφd]

end Normed

end HermiteTwoPoint

/-! ### Two-derivative quadrature evaluation and smooth Banach-space truncation error -/

section QuadError

private lemma iteratedDerivWithin_clm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) (φ : StrongDual ℝ E) {k : ℕ} {f : ℝ → E}
    (hf : ContDiffOn ℝ k f (Set.Icc a b)) {s : ℝ} (hs : s ∈ Set.Icc a b) :
    iteratedDerivWithin k (fun t ↦ φ (f t)) (Set.Icc a b) s =
      φ (iteratedDerivWithin k f (Set.Icc a b) s) := by
  have h := φ.iteratedFDerivWithin_comp_left (hf s hs) (uniqueDiffOn_Icc hab) hs le_rfl
  change (iteratedFDerivWithin ℝ k (φ ∘ f) (Set.Icc a b) s) (fun _ ↦ 1) =
    φ ((iteratedFDerivWithin ℝ k f (Set.Icc a b) s) (fun _ ↦ 1))
  rw [h]
  rfl

private lemma norm_sub_taylorWithinEval_le_abs {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b B t₀ : ℝ} (hab : a < b) (ht₀ : t₀ ∈ Set.Icc a b) {f : ℝ → E}
    (hf : ContDiffOn ℝ (d + 1) f (Set.Icc a b))
    (hB : ∀ s ∈ Set.Icc a b, ‖iteratedDerivWithin (d + 1) f (Set.Icc a b) s‖ ≤ B)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ‖f x - taylorWithinEval f d (Set.Icc a b) t₀ x‖ ≤
      B / ((d + 1).factorial : ℝ) * |x - t₀| ^ (d + 1) := by
  by_cases hxt : x = t₀
  · subst hxt
    simp [taylorWithinEval_self]
  · obtain ⟨φ, hφ_norm, hφ_eq⟩ :=
      exists_dual_vector'' ℝ (f x - taylorWithinEval f d (Set.Icc a b) t₀ x)
    have hφ_cd : ContDiffOn ℝ (d + 1) (fun t ↦ φ (f t)) (Set.Icc a b) :=
      φ.contDiff.comp_contDiffOn hf
    have hsub : Set.uIcc t₀ x ⊆ Set.Icc a b := Set.uIcc_subset_Icc ht₀ hx
    have hmin_lt : min t₀ x < max t₀ x := by
      rcases lt_or_gt_of_ne hxt with h | h <;> simp [h.le, h]
    have hudiff : UniqueDiffOn ℝ (Set.uIcc t₀ x) := uniqueDiffOn_Icc hmin_lt
    have hderiv_sub : ∀ k ≤ d + 1, ∀ s ∈ Set.uIcc t₀ x,
        iteratedDerivWithin k (fun t ↦ φ (f t)) (Set.uIcc t₀ x) s =
          iteratedDerivWithin k (fun t ↦ φ (f t)) (Set.Icc a b) s := fun k hk s hs ↦
      congrArg (fun m ↦ m (fun _ ↦ 1))
        (iteratedFDerivWithin_subset hsub hudiff (uniqueDiffOn_Icc hab)
          (hφ_cd.of_le (by exact_mod_cast hk)) hs)
    have hφ_taylor : φ (taylorWithinEval f d (Set.Icc a b) t₀ x) =
        taylorWithinEval (fun t ↦ φ (f t)) d (Set.uIcc t₀ x) t₀ x := by
      rw [taylor_within_apply, taylor_within_apply, map_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkd : k ≤ d + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (Nat.le_succ d)
      rw [map_smul, smul_eq_mul, smul_eq_mul,
        hderiv_sub k hkd t₀ Set.left_mem_uIcc,
        iteratedDerivWithin_clm_comp hab φ (hf.of_le (by exact_mod_cast hkd)) ht₀]
    have hφ_cd_u : ContDiffOn ℝ (d + 1) (fun t ↦ φ (f t)) (Set.uIcc t₀ x) := hφ_cd.mono hsub
    obtain ⟨c, hc_mem, hc_eq⟩ := taylor_mean_remainder_lagrange (Ne.symm hxt) hφ_cd_u.of_succ
      ((hφ_cd_u.differentiableOn_iteratedDerivWithin (mod_cast Nat.lt_succ_self d)
        hudiff).mono Set.Ioo_subset_Icc_self)
    have hc_u : c ∈ Set.uIcc t₀ x := Set.Ioo_subset_Icc_self hc_mem
    have hc_bound : |iteratedDerivWithin (d + 1) (fun t ↦ φ (f t)) (Set.uIcc t₀ x) c| ≤ B := by
      rw [hderiv_sub (d + 1) le_rfl c hc_u,
        iteratedDerivWithin_clm_comp hab φ hf (hsub hc_u), ← Real.norm_eq_abs]
      exact (φ.le_opNorm _).trans
        ((mul_le_mul hφ_norm (hB c (hsub hc_u)) (norm_nonneg _) zero_le_one).trans
          (by rw [one_mul]))
    have hfac_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    calc ‖f x - taylorWithinEval f d (Set.Icc a b) t₀ x‖
        = |φ (f x - taylorWithinEval f d (Set.Icc a b) t₀ x)| := by
            rw [hφ_eq, RCLike.ofReal_real_eq_id, id_eq, abs_of_nonneg (norm_nonneg _)]
      _ = |φ (f x) - taylorWithinEval (fun t ↦ φ (f t)) d (Set.uIcc t₀ x) t₀ x| := by
            rw [map_sub, hφ_taylor]
      _ = |iteratedDerivWithin (d + 1) (fun t ↦ φ (f t)) (Set.uIcc t₀ x) c| /
            ((d + 1).factorial : ℝ) * |x - t₀| ^ (d + 1) := by
            rw [hc_eq, abs_div, abs_mul, abs_pow, abs_of_pos hfac_pos, mul_div_right_comm]
      _ ≤ B / ((d + 1).factorial : ℝ) * |x - t₀| ^ (d + 1) := by gcongr

/-- The stage quadrature sum $\mathcal{I}_l$ for a two-derivative tableau `T` at step `dt`:
`dt • ∑ j, B^{(1)}_{lj} • g j + dt^2 • ∑ j, B^{(2)}_{lj} • h j`. -/
def quadEval {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : TwoDerivTableau s) (dt : ℝ) (g h : Fin s → E) (l : Fin s) : E :=
  dt • ∑ j : Fin s, T.weights1 l j • g j + dt ^ 2 • ∑ j : Fin s, T.weights2 l j • h j

lemma quadEval_def {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : TwoDerivTableau s) (dt : ℝ) (g h : Fin s → E) (l : Fin s) :
    quadEval T dt g h l =
      dt • ∑ j : Fin s, T.weights1 l j • g j + dt ^ 2 • ∑ j : Fin s, T.weights2 l j • h j :=
  rfl

@[simp, grind =]
lemma quadEval_zero_dt {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : TwoDerivTableau s) (g h : Fin s → E) (l : Fin s) : quadEval T 0 g h l = 0 := by
  simp [quadEval_def]

@[grind =]
lemma quadEval_zero_row {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    [NeZero s] {T : TwoDerivTableau s} (hT : T.IsExplicitFirstStage)
    (dt : ℝ) (g h : Fin s → E) : quadEval T dt g h 0 = 0 := by
  simp [quadEval_def, hT.1, hT.2]

private lemma intervalIntegral_sub_pow (t₀ x : ℝ) (k : ℕ) :
    ∫ t in t₀..x, (t - t₀) ^ k = (x - t₀) ^ (k + 1) / ((k : ℝ) + 1) := by
  have hcomp := intervalIntegral.integral_comp_sub_right (fun τ : ℝ ↦ τ ^ k) t₀ (a := t₀) (b := x)
  rw [sub_self, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero] at hcomp
  simpa using hcomp

private lemma eq_taylor_of_hasRowQuadratureOrder {s q : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : TwoDerivTableau s} {l : Fin s} (hq : 1 ≤ q)
    (hord : T.HasRowQuadratureOrder l q) (dt : ℝ) (c_l : ℝ) (hc : c_l = T.nodes l)
    (S : Set ℝ) (t₀ : ℝ) (g : ℝ → E) :
    (∫ t in t₀..(t₀ + dt * c_l), taylorWithinEval g (q - 1) S t₀ t) =
      quadEval T dt
        (fun j ↦ taylorWithinEval g (q - 1) S t₀ (t₀ + dt * T.nodes j))
        (fun j ↦ ∑ m ∈ Finset.range (q - 1),
          ((m.factorial : ℝ)⁻¹ * (dt * T.nodes j) ^ m) •
            iteratedDerivWithin (m + 1) g S t₀) l := by
  let d : ℕ := q - 1
  have hq_eq : d + 1 = q := Nat.sub_add_cancel hq
  have hpoly : ∀ t : ℝ, taylorWithinEval g d S t₀ t =
      ∑ k ∈ Finset.range (d + 1),
        ((k.factorial : ℝ)⁻¹ * (t - t₀) ^ k) • iteratedDerivWithin k g S t₀ :=
    fun t ↦ taylor_within_apply g d S t₀ t
  have hint_lhs : ∫ t in t₀..(t₀ + dt * c_l), taylorWithinEval g d S t₀ t =
      ∑ k ∈ Finset.range (d + 1),
        ((k.factorial : ℝ)⁻¹ * ((dt * c_l) ^ (k + 1) / ((k : ℝ) + 1))) •
          iteratedDerivWithin k g S t₀ := by
    simp_rw [hpoly]
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      ((by fun_prop : Continuous fun t : ℝ ↦
        ((k.factorial : ℝ)⁻¹ * (t - t₀) ^ k) • iteratedDerivWithin k g S t₀).intervalIntegrable
          _ _)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul,
      intervalIntegral_sub_pow, add_sub_cancel_left]
  have hrhs1 : dt • ∑ j : Fin s,
      T.weights1 l j • taylorWithinEval g d S t₀ (t₀ + dt * T.nodes j) =
      ∑ k ∈ Finset.range (d + 1),
        ((k.factorial : ℝ)⁻¹ * dt ^ (k + 1) *
          ∑ j : Fin s, T.weights1 l j * T.nodes j ^ k) • iteratedDerivWithin k g S t₀ := by
    simp_rw [hpoly, add_sub_cancel_left, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow]
    ring
  have hrhs2 : dt ^ 2 • ∑ j : Fin s,
      T.weights2 l j • ∑ m ∈ Finset.range d,
        ((m.factorial : ℝ)⁻¹ * (dt * T.nodes j) ^ m) • iteratedDerivWithin (m + 1) g S t₀ =
      ∑ k ∈ Finset.range (d + 1),
        ((k.factorial : ℝ)⁻¹ * dt ^ (k + 1) *
          ∑ j : Fin s, T.weights2 l j * (if k = 0 then 0 else (k : ℝ) * T.nodes j ^ (k - 1))) •
          iteratedDerivWithin k g S t₀ := by
    have hsplit : ∑ k ∈ Finset.range (d + 1),
        ((k.factorial : ℝ)⁻¹ * dt ^ (k + 1) *
          ∑ j : Fin s, T.weights2 l j * (if k = 0 then 0 else (k : ℝ) * T.nodes j ^ (k - 1))) •
          iteratedDerivWithin k g S t₀ =
        ∑ m ∈ Finset.range d,
          (((m + 1).factorial : ℝ)⁻¹ * dt ^ (m + 2) *
            ∑ j : Fin s, T.weights2 l j * ((m + 1 : ℝ) * T.nodes j ^ m)) •
            iteratedDerivWithin (m + 1) g S t₀ := by
      rw [Finset.sum_range_succ']
      simp
    rw [hsplit]
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfac : ((m + 1 : ℕ) : ℝ) / ((m + 1).factorial : ℝ) = (m.factorial : ℝ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm0, hm1]
    calc dt ^ 2 * (T.weights2 l j * ((m.factorial : ℝ)⁻¹ * (dt * T.nodes j) ^ m))
        = (m.factorial : ℝ)⁻¹ * (dt ^ (m + 2) * (T.weights2 l j * T.nodes j ^ m)) := by
            rw [mul_pow]; ring
      _ = (((m + 1 : ℕ) : ℝ) / ((m + 1).factorial : ℝ)) *
            (dt ^ (m + 2) * (T.weights2 l j * T.nodes j ^ m)) := by rw [hfac]
      _ = (((m + 1).factorial : ℝ)⁻¹ * dt ^ (m + 2) *
            (T.weights2 l j * ((m + 1 : ℝ) * T.nodes j ^ m))) := by
            push_cast; ring
  change ∫ t in t₀..(t₀ + dt * c_l), taylorWithinEval g d S t₀ t =
    dt • ∑ j : Fin s, T.weights1 l j • taylorWithinEval g d S t₀ (t₀ + dt * T.nodes j) +
    dt ^ 2 • ∑ j : Fin s, T.weights2 l j • ∑ m ∈ Finset.range d,
      ((m.factorial : ℝ)⁻¹ * (dt * T.nodes j) ^ m) • iteratedDerivWithin (m + 1) g S t₀
  rw [hint_lhs, hrhs1, hrhs2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← add_smul]
  congr 1
  have hkq : k < q := hq_eq ▸ Finset.mem_range.mp hk
  have hspec := hord k hkq
  rw [← hc] at hspec
  calc ((k.factorial : ℝ)⁻¹ * ((dt * c_l) ^ (k + 1) / ((k : ℝ) + 1)))
      = ((k.factorial : ℝ)⁻¹ * dt ^ (k + 1)) * (c_l ^ (k + 1) / ((k : ℝ) + 1)) := by
          rw [mul_pow]; ring
    _ = ((k.factorial : ℝ)⁻¹ * dt ^ (k + 1)) * (∑ j : Fin s, T.weights1 l j * T.nodes j ^ k +
          ∑ j : Fin s, T.weights2 l j * (if k = 0 then 0 else (k : ℝ) * T.nodes j ^ (k - 1))) := by
          rw [← hspec]
    _ = (k.factorial : ℝ)⁻¹ * dt ^ (k + 1) * ∑ j : Fin s, T.weights1 l j * T.nodes j ^ k +
          (k.factorial : ℝ)⁻¹ * dt ^ (k + 1) *
            ∑ j : Fin s, T.weights2 l j * (if k = 0 then 0 else (k : ℝ) * T.nodes j ^ (k - 1)) := by
          ring

private lemma norm_quadSum_taylor_rem_le {s d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {w nodes : Fin s → ℝ} {f P : ℝ → E} {t₀ dt a b M maxNode rowNorm : ℝ}
    (hM0 : 0 ≤ M) (hmax0 : 0 ≤ maxNode) (hmax : ∀ j : Fin s, |nodes j| ≤ maxNode)
    (hrow : ∑ j : Fin s, |w j| ≤ rowNorm) (hj : ∀ j : Fin s, t₀ + dt * nodes j ∈ Set.Icc a b)
    (hrem : ∀ x ∈ Set.Icc a b, ‖f x - P x‖ ≤ M / (d.factorial : ℝ) * |x - t₀| ^ d) :
    ‖∑ j : Fin s, w j • (f (t₀ + dt * nodes j) - P (t₀ + dt * nodes j))‖ ≤
      rowNorm * (M / (d.factorial : ℝ) * (|dt| * maxNode) ^ d) := by
  have hsum : ‖∑ j : Fin s, w j • (f (t₀ + dt * nodes j) - P (t₀ + dt * nodes j))‖ ≤
      ∑ j : Fin s, |w j| * (M / (d.factorial : ℝ) * (|dt| * maxNode) ^ d) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((hrem _ (hj j)).trans ?_) (abs_nonneg _)
    rw [add_sub_cancel_left, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hmax j) (abs_nonneg _)) d)
      (div_nonneg hM0 (Nat.cast_nonneg _))
  rw [← Finset.sum_mul] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_right hrow
    (mul_nonneg (div_nonneg hM0 (Nat.cast_nonneg _))
      (pow_nonneg (mul_nonneg (abs_nonneg _) hmax0) d)))

private lemma norm_quadEval_deriv_taylor_rem_le {q : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g h : ℝ → E} {t₀ a b M : ℝ} (hq : 1 ≤ q) (hab : a < b)
    (ht₀ : t₀ ∈ Set.Icc a b) (hg_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt g (h t) t)
    (hg_cd : ContDiffOn ℝ q g (Set.Icc a b))
    (hM : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin q g (Set.Icc a b) t‖ ≤ M) :
    let d : ℕ := q - 1
    let dQ : ℝ → E := fun τ ↦ ∑ m ∈ Finset.range d,
      ((m.factorial : ℝ)⁻¹ * (τ - t₀) ^ m) • iteratedDerivWithin (m + 1) g (Set.Icc a b) t₀
    ∀ x ∈ Set.Icc a b, ‖h x - dQ x‖ ≤ M / (d.factorial : ℝ) * |x - t₀| ^ d := by
  intro d dQ x hx
  have hh_eq : Set.EqOn h (derivWithin g (Set.Icc a b)) (Set.Icc a b) := fun t ht ↦
    ((hg_deriv t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)).symm
  cases hd0 : d with
  | zero =>
    have hdQ0 : dQ x = 0 := by simp [dQ, hd0]
    have hq1 : q = 1 := by omega
    have hx1 : h x = iteratedDerivWithin 1 g (Set.Icc a b) x := by
      rw [hh_eq hx, ← iteratedDerivWithin_one]
    rw [hdQ0, sub_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, hx1]
    exact hq1 ▸ hM x hx
  | succ m =>
    have hcd_h : ContDiffOn ℝ (m + 1) h (Set.Icc a b) := by
      have hcd_dw : ContDiffOn ℝ (m + 1) (derivWithin g (Set.Icc a b)) (Set.Icc a b) :=
        hg_cd.derivWithin (uniqueDiffOn_Icc hab) (by exact_mod_cast (by omega : m + 1 + 1 ≤ q))
      exact hcd_dw.congr hh_eq
    have hderiv_h : ∀ k, ∀ s ∈ Set.Icc a b,
        iteratedDerivWithin k h (Set.Icc a b) s =
          iteratedDerivWithin (k + 1) g (Set.Icc a b) s := fun k s hs ↦ by
      rw [iteratedDerivWithin_congr hh_eq hs, ← congrFun iteratedDerivWithin_succ' s]
    have hdQ_eq : dQ x = taylorWithinEval h m (Set.Icc a b) t₀ x := by
      rw [taylor_within_apply]
      simp only [dQ, hd0]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hderiv_h k t₀ ht₀]
    have hB_h : ∀ s ∈ Set.Icc a b, ‖iteratedDerivWithin (m + 1) h (Set.Icc a b) s‖ ≤ M :=
      fun s hs ↦ by
        rw [hderiv_h (m + 1) s hs, show m + 1 + 1 = q by omega]
        exact hM s hs
    rw [hdQ_eq]
    exact norm_sub_taylorWithinEval_le_abs hab ht₀ hcd_h hB_h hx

/-- **Smooth Banach-space two-derivative quadrature truncation error**: if stage `l` of `T` has
row quadrature order `q ≥ 1` and `g = y'`, `h = g'` are `C^q` on `[a, b]` with `‖g^(q)‖ ≤ M`,
then the quadrature error at `t₀ + dt * c_l` is bounded by `C * M * |dt| ^ (q + 1)`. -/
theorem norm_quadEval_sub_exact_le {s q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : TwoDerivTableau s} {l : Fin s} (hq : 1 ≤ q)
    (hord : T.HasRowQuadratureOrder l q) {y g h : ℝ → E} {t₀ dt a b M : ℝ} (hab : a < b)
    (ht₀ : t₀ ∈ Set.Icc a b) (hl : t₀ + dt * T.nodes l ∈ Set.Icc a b)
    (hj : ∀ j : Fin s, t₀ + dt * T.nodes j ∈ Set.Icc a b)
    (hy : ∀ t ∈ Set.Icc a b, HasDerivAt y (g t) t)
    (hg_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt g (h t) t)
    (hg_cd : ContDiffOn ℝ q g (Set.Icc a b))
    (hM : ∀ t ∈ Set.Icc a b, ‖iteratedDerivWithin q g (Set.Icc a b) t‖ ≤ M) :
    ‖y (t₀ + dt * T.nodes l) -
        (y t₀ + quadEval T dt (fun j ↦ g (t₀ + dt * T.nodes j))
          (fun j ↦ h (t₀ + dt * T.nodes j)) l)‖ ≤
      M * (|T.nodes l| ^ (q + 1) / (q.factorial : ℝ) +
        T.rowWeightNorm1 l * T.maxNodeNorm ^ q / (q.factorial : ℝ) +
        T.rowWeightNorm2 l * T.maxNodeNorm ^ (q - 1) / ((q - 1).factorial : ℝ)) *
        |dt| ^ (q + 1) := by
  let d : ℕ := q - 1
  have hq_eq : d + 1 = q := Nat.sub_add_cancel hq
  let Q : ℝ → E := taylorWithinEval g d (Set.Icc a b) t₀
  let dQ : ℝ → E := fun τ ↦ ∑ m ∈ Finset.range d,
    ((m.factorial : ℝ)⁻¹ * (τ - t₀) ^ m) • iteratedDerivWithin (m + 1) g (Set.Icc a b) t₀
  have hQ_cont : Continuous Q := by
    have hq_fun : Q = fun t ↦ ∑ k ∈ Finset.range (d + 1),
        ((k.factorial : ℝ)⁻¹ * (t - t₀) ^ k) • iteratedDerivWithin k g (Set.Icc a b) t₀ :=
      funext (taylor_within_apply g d (Set.Icc a b) t₀)
    rw [hq_fun]
    fun_prop
  have hftc : y (t₀ + dt * T.nodes l) - y t₀ = ∫ t in t₀..(t₀ + dt * T.nodes l), g t := by
    have hsub : Set.uIcc t₀ (t₀ + dt * T.nodes l) ⊆ Set.Icc a b := Set.uIcc_subset_Icc ht₀ hl
    have hint : IntervalIntegrable g MeasureTheory.volume t₀ (t₀ + dt * T.nodes l) :=
      (hg_cd.continuousOn.mono hsub).intervalIntegrable
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hy t (hsub ht)) hint).symm
  have hcancel : ∫ t in t₀..(t₀ + dt * T.nodes l), Q t =
      quadEval T dt (fun j ↦ Q (t₀ + dt * T.nodes j))
        (fun j ↦ dQ (t₀ + dt * T.nodes j)) l := by
    simpa [dQ, d, add_sub_cancel_left] using
      eq_taylor_of_hasRowQuadratureOrder hq hord dt (T.nodes l) rfl (Set.Icc a b) t₀ g
  have hrem_g : ∀ x ∈ Set.Icc a b, ‖g x - Q x‖ ≤ M / (q.factorial : ℝ) * |x - t₀| ^ q := by
    intro x hx
    have hg_cd' : ContDiffOn ℝ (d + 1) g (Set.Icc a b) :=
      hg_cd.of_le (by rw [← Nat.cast_add_one]; exact_mod_cast hq_eq.le)
    have hM' : ∀ s ∈ Set.Icc a b, ‖iteratedDerivWithin (d + 1) g (Set.Icc a b) s‖ ≤ M := by
      simpa [hq_eq] using hM
    simpa [hq_eq] using norm_sub_taylorWithinEval_le_abs hab ht₀ hg_cd' hM' hx
  have hrem_h : ∀ x ∈ Set.Icc a b, ‖h x - dQ x‖ ≤ M / (d.factorial : ℝ) * |x - t₀| ^ d :=
    norm_quadEval_deriv_taylor_rem_le hq hab ht₀ hg_deriv hg_cd hM
  have hdecomp : y (t₀ + dt * T.nodes l) -
      (y t₀ + quadEval T dt (fun j ↦ g (t₀ + dt * T.nodes j))
        (fun j ↦ h (t₀ + dt * T.nodes j)) l) =
      (∫ t in t₀..(t₀ + dt * T.nodes l), (g t - Q t)) -
        dt • ∑ j : Fin s, T.weights1 l j • (g (t₀ + dt * T.nodes j) - Q (t₀ + dt * T.nodes j)) -
        dt ^ 2 • ∑ j : Fin s,
          T.weights2 l j • (h (t₀ + dt * T.nodes j) - dQ (t₀ + dt * T.nodes j)) := by
    have hdiff : y (t₀ + dt * T.nodes l) -
        (y t₀ + quadEval T dt (fun j ↦ g (t₀ + dt * T.nodes j))
          (fun j ↦ h (t₀ + dt * T.nodes j)) l) =
        (y (t₀ + dt * T.nodes l) - y t₀) -
          (dt • ∑ j : Fin s, T.weights1 l j • g (t₀ + dt * T.nodes j) +
           dt ^ 2 • ∑ j : Fin s, T.weights2 l j • h (t₀ + dt * T.nodes j)) := by
      rw [quadEval_def]
      abel
    have hsub_u : Set.uIcc t₀ (t₀ + dt * T.nodes l) ⊆ Set.Icc a b := Set.uIcc_subset_Icc ht₀ hl
    have hint_g : IntervalIntegrable g MeasureTheory.volume t₀ (t₀ + dt * T.nodes l) :=
      (hg_cd.continuousOn.mono hsub_u).intervalIntegrable
    have hint_Q : IntervalIntegrable Q MeasureTheory.volume t₀ (t₀ + dt * T.nodes l) :=
      hQ_cont.intervalIntegrable _ _
    rw [hdiff, hftc, intervalIntegral.integral_sub hint_g hint_Q, hcancel, quadEval_def]
    simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM t₀ ht₀)
  have hI_bound : ‖∫ t in t₀..(t₀ + dt * T.nodes l), (g t - Q t)‖ ≤
      M * (|T.nodes l| ^ (q + 1) / (q.factorial : ℝ)) * |dt| ^ (q + 1) := by
    have hsub_u : Set.uIcc t₀ (t₀ + dt * T.nodes l) ⊆ Set.Icc a b := Set.uIcc_subset_Icc ht₀ hl
    have hbd : ∀ t ∈ Set.uIoc t₀ (t₀ + dt * T.nodes l),
        ‖g t - Q t‖ ≤ M / (q.factorial : ℝ) * |dt * T.nodes l| ^ q := by
      intro t ht
      have ht_u : t ∈ Set.uIcc t₀ (t₀ + dt * T.nodes l) := Set.Ioc_subset_Icc_self ht
      have hdist : |t - t₀| ≤ |(t₀ + dt * T.nodes l) - t₀| := by
        rw [← Real.dist_eq, ← Real.dist_eq, dist_comm (t₀ + dt * T.nodes l) t₀]
        exact Real.dist_le_of_mem_uIcc ht_u Set.left_mem_uIcc
      have hpow : |t - t₀| ^ q ≤ |dt * T.nodes l| ^ q :=
        pow_le_pow_left₀ (abs_nonneg _) (by simpa [add_sub_cancel_left] using hdist) q
      exact (hrem_g t (hsub_u ht_u)).trans
        (mul_le_mul_of_nonneg_left hpow (div_nonneg hM0 (Nat.cast_nonneg _)))
    have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    calc ‖∫ t in t₀..(t₀ + dt * T.nodes l), (g t - Q t)‖
        ≤ M / (q.factorial : ℝ) * |dt * T.nodes l| ^ q * |(t₀ + dt * T.nodes l) - t₀| :=
          hint_bd
      _ = M * (|T.nodes l| ^ (q + 1) / (q.factorial : ℝ)) * |dt| ^ (q + 1) := by
          rw [add_sub_cancel_left, abs_mul, mul_pow, pow_succ, pow_succ]
          ring
  have hB1_bound : ‖dt • ∑ j : Fin s,
      T.weights1 l j • (g (t₀ + dt * T.nodes j) - Q (t₀ + dt * T.nodes j))‖ ≤
      M * (T.rowWeightNorm1 l * T.maxNodeNorm ^ q / (q.factorial : ℝ)) * |dt| ^ (q + 1) := by
    have hsum := norm_quadSum_taylor_rem_le hM0 T.maxNodeNorm_nonneg T.abs_node_le_maxNodeNorm
      (le_rfl : ∑ j : Fin s, |T.weights1 l j| ≤ T.rowWeightNorm1 l) hj hrem_g
    rw [norm_smul, Real.norm_eq_abs]
    calc |dt| * ‖∑ j : Fin s,
          T.weights1 l j • (g (t₀ + dt * T.nodes j) - Q (t₀ + dt * T.nodes j))‖
        ≤ |dt| * (T.rowWeightNorm1 l * (M / (q.factorial : ℝ) * (|dt| * T.maxNodeNorm) ^ q)) :=
          mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ = M * (T.rowWeightNorm1 l * T.maxNodeNorm ^ q / (q.factorial : ℝ)) * |dt| ^ (q + 1) := by
          rw [mul_pow, pow_succ]
          ring
  have hB2_bound : ‖dt ^ 2 • ∑ j : Fin s,
      T.weights2 l j • (h (t₀ + dt * T.nodes j) - dQ (t₀ + dt * T.nodes j))‖ ≤
      M * (T.rowWeightNorm2 l * T.maxNodeNorm ^ d / (d.factorial : ℝ)) * |dt| ^ (q + 1) := by
    have hsum := norm_quadSum_taylor_rem_le hM0 T.maxNodeNorm_nonneg T.abs_node_le_maxNodeNorm
      (le_rfl : ∑ j : Fin s, |T.weights2 l j| ≤ T.rowWeightNorm2 l) hj hrem_h
    rw [norm_smul, Real.norm_eq_abs, abs_pow]
    calc |dt| ^ 2 * ‖∑ j : Fin s,
          T.weights2 l j • (h (t₀ + dt * T.nodes j) - dQ (t₀ + dt * T.nodes j))‖
        ≤ |dt| ^ 2 *
            (T.rowWeightNorm2 l * (M / (d.factorial : ℝ) * (|dt| * T.maxNodeNorm) ^ d)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = M * (T.rowWeightNorm2 l * T.maxNodeNorm ^ d / (d.factorial : ℝ)) * |dt| ^ (q + 1) := by
          rw [mul_pow, ← hq_eq, show d + 1 + 1 = 2 + d by omega, pow_add]
          ring
  rw [hdecomp]
  have htri : ‖(∫ t in t₀..(t₀ + dt * T.nodes l), (g t - Q t)) -
        dt • ∑ j : Fin s, T.weights1 l j • (g (t₀ + dt * T.nodes j) - Q (t₀ + dt * T.nodes j)) -
        dt ^ 2 • ∑ j : Fin s,
          T.weights2 l j • (h (t₀ + dt * T.nodes j) - dQ (t₀ + dt * T.nodes j))‖ ≤
      ‖∫ t in t₀..(t₀ + dt * T.nodes l), (g t - Q t)‖ +
        ‖dt • ∑ j : Fin s, T.weights1 l j • (g (t₀ + dt * T.nodes j) - Q (t₀ + dt * T.nodes j))‖ +
        ‖dt ^ 2 • ∑ j : Fin s,
          T.weights2 l j • (h (t₀ + dt * T.nodes j) - dQ (t₀ + dt * T.nodes j))‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  refine htri.trans ((add_le_add (add_le_add hI_bound hB1_bound) hB2_bound).trans_eq ?_)
  dsimp only [d]
  ring

end QuadError

end HermiteBirkhoff
