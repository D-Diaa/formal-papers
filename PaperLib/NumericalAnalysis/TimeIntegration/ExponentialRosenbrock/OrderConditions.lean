/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialRosenbrock.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.Normed

/-!
# Stiff Order Conditions and Classification of Exponential Rosenbrock Methods

Formalization of the Luan–Ostermann strong and weakened stiff order conditions up to order 5 for
explicit $s$-stage exponential Rosenbrock methods (`NumericalAnalysis.ExpRosenbrockTableau`),
together with a complete classification and strict strong-vs.-weak separation of the canonical
schemes $\mathrm{EPI2}$ (`rosenbrockEulerTableau`), $\mathrm{exprb42}$ (`exprb42Tableau`),
$\mathrm{pexprb43}$ (`pexprb43Tableau`), and $\mathrm{exprb53}$ (`exprb53Tableau`).

## Main declarations

- `NumericalAnalysis.ExpRosenbrockTableau.psi3`,
  `NumericalAnalysis.ExpRosenbrockTableau.psi3_def`,
  `NumericalAnalysis.ExpRosenbrockTableau.psi3_eval`,
  `NumericalAnalysis.ExpRosenbrockTableau.psi3_eval_of_isExplicit`,
  `NumericalAnalysis.ExpRosenbrockTableau.psi3_eval_zero`: stage-3 defect combination
  $\psi_{3,i}(Z) = \sum_{k < i} \frac{c_k^2}{2!} a_{ik}(Z) - c_i^3 \varphi_3(c_i Z)$.
- `NumericalAnalysis.ExpRosenbrockTableau.HasStiffOrderThree`,
  `NumericalAnalysis.ExpRosenbrockTableau.HasStiffOrderFour`,
  `NumericalAnalysis.ExpRosenbrockTableau.HasWeakStiffOrderFour`,
  `NumericalAnalysis.ExpRosenbrockTableau.HasStrongStageCompensation`,
  `NumericalAnalysis.ExpRosenbrockTableau.HasStiffOrderFive`,
  `NumericalAnalysis.ExpRosenbrockTableau.HasWeakStiffOrderFive`: strong and Luan–Ostermann
  weakened stiff order condition predicates up to order 5, with `_def`, `_iff`, and implication
  bridges (`HasStiffOrderFour.toWeak`, `HasStrongStageCompensation.toWeak`,
  `HasStiffOrderFive.toWeak`).
- `NumericalAnalysis.not_rosenbrockEulerTableau_hasStiffOrderThree`: strict order-2 barrier for
  exponential Rosenbrock–Euler (`EPI2`).
- `NumericalAnalysis.exprb42Tableau_hasStiffOrderThree`,
  `NumericalAnalysis.exprb42Tableau_hasWeakStiffOrderFour`,
  `NumericalAnalysis.exprb42Tableau_strong_cond2_ne_at_one`,
  `NumericalAnalysis.not_exprb42Tableau_hasStiffOrderFour`: exact classification of `exprb42`
  (satisfies strong order 3 and weak stiff order 4, strictly fails strong order 4 at $Z = 1$).
- `NumericalAnalysis.pexprb43Tableau_hasStiffOrderFour`,
  `NumericalAnalysis.not_pexprb43Tableau_hasWeakStiffOrderFive`: exact classification of
  `pexprb43` (satisfies strong stiff order 4, fails weak stiff order 5).
- `NumericalAnalysis.exprb53Tableau_hasStiffOrderFour`,
  `NumericalAnalysis.exprb53Tableau_hasWeakStiffOrderFive`,
  `NumericalAnalysis.exprb53Tableau_strong_cond3_ne_at_one`,
  `NumericalAnalysis.not_exprb53Tableau_hasStrongStageCompensation`,
  `NumericalAnalysis.not_exprb53Tableau_hasStiffOrderFive`: exact classification of `exprb53`
  (satisfies strong stiff order 4 and weak stiff order 5 with exact $Z$-dependent weak stage
  cancellation, strictly fails both strong order-5 conditions at $Z = 1$).
-/

@[expose] public section

open scoped BigOperators

namespace NumericalAnalysis

/-! ### 1. Stage-3 Defect Weight $\psi_{3,i}(Z)$ -/

namespace ExpRosenbrockTableau

/-- Stage-3 defect $\varphi$-weight combination for stage `i : Fin s`:
$$\psi_{3,i}(Z) = \sum_{k < i} \frac{c_k^2}{2!} a_{ik}(Z) - c_i^3 \varphi_3(c_i Z).$$ -/
noncomputable def psi3 {s : ℕ} (T : ExpRosenbrockTableau s) (i : Fin s) : PhiWeight :=
  ((List.finRange s).foldr
    (fun (k : Fin s) acc ↦
      if (k : ℕ) < (i : ℕ) then ((T.c k ^ 2 / 2) • T.a i k) + acc else acc)
    0) - PhiWeight.phi (T.c i ^ 3) 3 (T.c i)

/-- Definitional unfolding of `ExpRosenbrockTableau.psi3`. -/
theorem psi3_def {s : ℕ} (T : ExpRosenbrockTableau s) (i : Fin s) :
    T.psi3 i =
      ((List.finRange s).foldr
        (fun (k : Fin s) acc ↦
          if (k : ℕ) < (i : ℕ) then ((T.c k ^ 2 / 2) • T.a i k) + acc else acc)
        0) - PhiWeight.phi (T.c i ^ 3) 3 (T.c i) := rfl

/-- Evaluation of `T.psi3 i` in any topological $\mathbb{R}$-algebra $\mathbb{A}$:
$\psi_{3,i}(Z) = \sum_{k : \mathrm{Fin}\,s,\, k < i} \frac{c_k^2}{2} a_{ik}(Z)
  - c_i^3 \varphi_3(c_i Z)$. -/
theorem psi3_eval {s : ℕ} (T : ExpRosenbrockTableau s) (i : Fin s)
    {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸] (Z : 𝔸) :
    (T.psi3 i).eval Z =
      (∑ k : Fin s, if (k : ℕ) < (i : ℕ) then
          (T.c k ^ 2 / 2) • (T.a i k).eval Z else 0) -
        (T.c i ^ 3) • phiSeries 3 (T.c i • Z) := by
  rw [psi3_def, PhiWeight.eval_sub, PhiWeight.eval_phi]
  congr 1
  have hrew : ∀ l : List (Fin s),
      (l.foldr
        (fun (k : Fin s) acc ↦
          if (k : ℕ) < (i : ℕ) then ((T.c k ^ 2 / 2) • T.a i k) + acc else acc)
        0).eval Z =
      (l.map fun (k : Fin s) ↦
        if (k : ℕ) < (i : ℕ) then (T.c k ^ 2 / 2) • (T.a i k).eval Z else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons k ks ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      split_ifs
      · rw [PhiWeight.eval_add, PhiWeight.eval_smul, ih]
      · rw [zero_add, ih]
  rw [hrew (List.finRange s)]
  have hfin : (Finset.univ : Finset (Fin s)) = (List.finRange s).toFinset := by
    ext k; simp
  rw [hfin, List.sum_toFinset _ (List.nodup_finRange s)]

/-- For an explicit tableau, the restricted sum over $k < i$ in `psi3_eval` equals the full sum
over all $k : \mathrm{Fin}\,s$. -/
theorem psi3_eval_of_isExplicit {s : ℕ} {T : ExpRosenbrockTableau s} (hT : T.IsExplicit)
    (i : Fin s) {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸] (Z : 𝔸) :
    (T.psi3 i).eval Z =
      (∑ k : Fin s, (T.c k ^ 2 / 2) • (T.a i k).eval Z) -
        (T.c i ^ 3) • phiSeries 3 (T.c i • Z) := by
  rw [T.psi3_eval]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hlt
  · rfl
  · rw [hT.1 i k (not_lt.mp hlt), PhiWeight.eval_zero, smul_zero]

/-- For an explicit tableau with $s > 0$, $\psi_{3,0}(Z) = 0$ identically for all $Z$. -/
@[grind =]
theorem psi3_eval_zero {s : ℕ} {T : ExpRosenbrockTableau s} (hT : T.IsExplicit) (hs : 0 < s)
    {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸] (Z : 𝔸) :
    (T.psi3 ⟨0, hs⟩).eval Z = 0 := by
  rw [T.psi3_eval, hT.2 hs]
  simp

/-! ### 2. Strong and Weakened Stiff Order Conditions up to Order 5 -/

/-- Strong stiff order-3 condition for an explicit exponential Rosenbrock tableau: `T` is explicit
and $\sum_{i=0}^{s-1} c_i^2 b_i(Z) = 2 \varphi_3(Z)$ in every real Banach algebra $\mathbb{A}$. -/
def HasStiffOrderThree {s : ℕ} (T : ExpRosenbrockTableau s) : Prop :=
  T.IsExplicit ∧
    ∀ {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z : 𝔸),
      ∑ i : Fin s, (T.c i ^ 2) • (T.b i).eval Z = (2 : ℝ) • phiSeries 3 Z

/-- Definitional unfolding of `ExpRosenbrockTableau.HasStiffOrderThree`. -/
theorem hasStiffOrderThree_def {s : ℕ} (T : ExpRosenbrockTableau s) :
    T.HasStiffOrderThree =
      (T.IsExplicit ∧
        ∀ {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z : 𝔸),
          ∑ i : Fin s, (T.c i ^ 2) • (T.b i).eval Z = (2 : ℝ) • phiSeries 3 Z) := rfl

@[simp, grind =]
theorem hasStiffOrderThree_iff {s : ℕ} {T : ExpRosenbrockTableau s} :
    T.HasStiffOrderThree ↔
      T.IsExplicit ∧
        ∀ {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z : 𝔸),
          ∑ i : Fin s, (T.c i ^ 2) • (T.b i).eval Z = (2 : ℝ) • phiSeries 3 Z := Iff.rfl

/-- Strong stiff order-4 condition: `HasStiffOrderThree` together with the operator-valued
quadrature identity $\sum_{i=0}^{s-1} c_i^3 b_i(Z) = 6 \varphi_4(Z)$ in every real Banach algebra
$\mathbb{A}$. -/
def HasStiffOrderFour {s : ℕ} (T : ExpRosenbrockTableau s) : Prop :=
  T.HasStiffOrderThree ∧
    ∀ {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z : 𝔸),
      ∑ i : Fin s, (T.c i ^ 3) • (T.b i).eval Z = (6 : ℝ) • phiSeries 4 Z

/-- Definitional unfolding of `ExpRosenbrockTableau.HasStiffOrderFour`. -/
theorem hasStiffOrderFour_def {s : ℕ} (T : ExpRosenbrockTableau s) :
    T.HasStiffOrderFour =
      (T.HasStiffOrderThree ∧
        ∀ {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z : 𝔸),
          ∑ i : Fin s, (T.c i ^ 3) • (T.b i).eval Z = (6 : ℝ) • phiSeries 4 Z) := rfl

@[simp, grind =]
theorem hasStiffOrderFour_iff {s : ℕ} {T : ExpRosenbrockTableau s} :
    T.HasStiffOrderFour ↔
      T.HasStiffOrderThree ∧
        ∀ {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z : 𝔸),
          ∑ i : Fin s, (T.c i ^ 3) • (T.b i).eval Z = (6 : ℝ) • phiSeries 4 Z := Iff.rfl

/-- Weakened stiff order-4 condition (Luan–Ostermann): strong stiff order-3 (`HasStiffOrderThree`)
together with the scalar order-4 quadrature identity at $Z = 0$,
$\sum_{i=0}^{s-1} c_i^3 b_i(0) = 6 \varphi_4(0) = \frac{1}{4}$. -/
def HasWeakStiffOrderFour {s : ℕ} (T : ExpRosenbrockTableau s) : Prop :=
  T.HasStiffOrderThree ∧ ∑ i : Fin s, T.c i ^ 3 * (T.b i).scalarZero = 1 / 4

/-- Definitional unfolding of `ExpRosenbrockTableau.HasWeakStiffOrderFour`. -/
theorem hasWeakStiffOrderFour_def {s : ℕ} (T : ExpRosenbrockTableau s) :
    T.HasWeakStiffOrderFour =
      (T.HasStiffOrderThree ∧ ∑ i : Fin s, T.c i ^ 3 * (T.b i).scalarZero = 1 / 4) := rfl

@[simp, grind =]
theorem hasWeakStiffOrderFour_iff {s : ℕ} {T : ExpRosenbrockTableau s} :
    T.HasWeakStiffOrderFour ↔
      T.HasStiffOrderThree ∧ ∑ i : Fin s, T.c i ^ 3 * (T.b i).scalarZero = 1 / 4 := Iff.rfl

/-- Strong stage-compensation condition for stiff order-5 exponential Rosenbrock methods:
$\sum_{i=0}^{s-1} c_i b_i(Z) K \psi_{3,i}(Z) = 0$ for all $Z, K$ in every real Banach algebra
$\mathbb{A}$. -/
def HasStrongStageCompensation {s : ℕ} (T : ExpRosenbrockTableau s) : Prop :=
  ∀ {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z K : 𝔸),
    ∑ i : Fin s, (T.c i) • ((T.b i).eval Z * K * (T.psi3 i).eval Z) = 0

/-- Definitional unfolding of `ExpRosenbrockTableau.HasStrongStageCompensation`. -/
theorem hasStrongStageCompensation_def {s : ℕ} (T : ExpRosenbrockTableau s) :
    T.HasStrongStageCompensation =
      ∀ {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z K : 𝔸),
        ∑ i : Fin s, (T.c i) • ((T.b i).eval Z * K * (T.psi3 i).eval Z) = 0 := rfl

@[simp, grind =]
theorem hasStrongStageCompensation_iff {s : ℕ} {T : ExpRosenbrockTableau s} :
    T.HasStrongStageCompensation ↔
      ∀ {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z K : 𝔸),
        ∑ i : Fin s, (T.c i) • ((T.b i).eval Z * K * (T.psi3 i).eval Z) = 0 := Iff.rfl

/-- Strong stiff order-5 condition: `HasStiffOrderFour`, the operator-valued order-5 quadrature
identity $\sum_{i=0}^{s-1} c_i^4 b_i(Z) = 24 \varphi_5(Z)$ in every real Banach algebra, and
`HasStrongStageCompensation`. -/
def HasStiffOrderFive {s : ℕ} (T : ExpRosenbrockTableau s) : Prop :=
  T.HasStiffOrderFour ∧
    (∀ {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z : 𝔸),
      ∑ i : Fin s, (T.c i ^ 4) • (T.b i).eval Z = (24 : ℝ) • phiSeries 5 Z) ∧
    T.HasStrongStageCompensation

/-- Definitional unfolding of `ExpRosenbrockTableau.HasStiffOrderFive`. -/
theorem hasStiffOrderFive_def {s : ℕ} (T : ExpRosenbrockTableau s) :
    T.HasStiffOrderFive =
      (T.HasStiffOrderFour ∧
        (∀ {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z : 𝔸),
          ∑ i : Fin s, (T.c i ^ 4) • (T.b i).eval Z = (24 : ℝ) • phiSeries 5 Z) ∧
        T.HasStrongStageCompensation) := rfl

@[simp, grind =]
theorem hasStiffOrderFive_iff {s : ℕ} {T : ExpRosenbrockTableau s} :
    T.HasStiffOrderFive ↔
      T.HasStiffOrderFour ∧
        (∀ {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z : 𝔸),
          ∑ i : Fin s, (T.c i ^ 4) • (T.b i).eval Z = (24 : ℝ) • phiSeries 5 Z) ∧
        T.HasStrongStageCompensation := Iff.rfl

/-- Weakened stiff order-5 condition (Luan–Ostermann): strong stiff order-4 (`HasStiffOrderFour`),
the scalar order-5 quadrature identity at $Z = 0$ ($\sum_{i=0}^{s-1} c_i^4 b_i(0) = 24 \varphi_5(0)
= \frac{1}{5}$), and weakened stage compensation with $b_i(0)$
($\sum_{i=0}^{s-1} c_i b_i(0) \psi_{3,i}(Z) = 0$ for all $Z$ in every real Banach algebra
$\mathbb{A}$). -/
def HasWeakStiffOrderFive {s : ℕ} (T : ExpRosenbrockTableau s) : Prop :=
  T.HasStiffOrderFour ∧
    (∑ i : Fin s, T.c i ^ 4 * (T.b i).scalarZero = 1 / 5) ∧
    (∀ {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z : 𝔸),
      ∑ i : Fin s, (T.c i * (T.b i).scalarZero) • (T.psi3 i).eval Z = 0)

/-- Definitional unfolding of `ExpRosenbrockTableau.HasWeakStiffOrderFive`. -/
theorem hasWeakStiffOrderFive_def {s : ℕ} (T : ExpRosenbrockTableau s) :
    T.HasWeakStiffOrderFive =
      (T.HasStiffOrderFour ∧
        (∑ i : Fin s, T.c i ^ 4 * (T.b i).scalarZero = 1 / 5) ∧
        (∀ {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z : 𝔸),
          ∑ i : Fin s, (T.c i * (T.b i).scalarZero) • (T.psi3 i).eval Z = 0)) := rfl

@[simp, grind =]
theorem hasWeakStiffOrderFive_iff {s : ℕ} {T : ExpRosenbrockTableau s} :
    T.HasWeakStiffOrderFive ↔
      T.HasStiffOrderFour ∧
        (∑ i : Fin s, T.c i ^ 4 * (T.b i).scalarZero = 1 / 5) ∧
        (∀ {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (Z : 𝔸),
          ∑ i : Fin s, (T.c i * (T.b i).scalarZero) • (T.psi3 i).eval Z = 0) := Iff.rfl

/-! ### 3. Implication Bridges (Strong $\implies$ Weak) -/

/-- Strong stiff order 4 implies Luan–Ostermann weakened stiff order 4. -/
theorem HasStiffOrderFour.toWeak {s : ℕ} {T : ExpRosenbrockTableau s} (h : T.HasStiffOrderFour) :
    T.HasWeakStiffOrderFour := by
  refine ⟨h.1, ?_⟩
  have h0 := h.2 (0 : ℝ)
  simp only [PhiWeight.eval_at_zero_real, smul_eq_mul, phiSeries_apply_zero_field,
    Nat.factorial] at h0
  linarith

private theorem blockDiag_pow {𝔸 : Type} [Ring 𝔸] (Z : 𝔸) (k : ℕ) :
    (Matrix.of ![![(0 : 𝔸), (0 : 𝔸)], ![(0 : 𝔸), Z]] : Matrix (Fin 2) (Fin 2) 𝔸) ^ k =
      Matrix.of ![![if k = 0 then (1 : 𝔸) else 0, 0], ![0, Z ^ k]] := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]

private theorem blockDiag_phiSeries_entries {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (m : ℕ) (Z : 𝔸) :
    let M : Matrix (Fin 2) (Fin 2) 𝔸 := Matrix.of ![![(0 : 𝔸), 0], ![0, Z]]
    phiSeries m M 0 0 = ((m.factorial : ℝ)⁻¹) • (1 : 𝔸) ∧
      phiSeries m M 0 1 = 0 ∧
      phiSeries m M 1 0 = 0 ∧
      phiSeries m M 1 1 = phiSeries m Z := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  intro M
  have hhas (r c : Fin 2) := matrix_phiSeries_entry_hasSum m M r c
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 := hhas 0 0
    have hterm : (fun k : ℕ ↦ (((k + m).factorial : ℚ)⁻¹) • (M ^ k) 0 0) =
        fun k : ℕ ↦ if k = 0 then (((m.factorial : ℝ)⁻¹) • (1 : 𝔸)) else 0 := by
      ext k
      rw [blockDiag_pow]
      cases k with
      | zero => simp [inv_natCast_smul_eq ℝ ℚ m.factorial (1 : 𝔸)]
      | succ k => simp
    rw [hterm] at h0
    exact h0.unique (hasSum_ite_eq 0 (((m.factorial : ℝ)⁻¹) • (1 : 𝔸)))
  · have h0 := hhas 0 1
    have hterm : (fun k : ℕ ↦ (((k + m).factorial : ℚ)⁻¹) • (M ^ k) 0 1) = fun _ ↦ 0 := by
      ext k; rw [blockDiag_pow]; simp
    rw [hterm] at h0
    exact h0.unique hasSum_zero
  · have h0 := hhas 1 0
    have hterm : (fun k : ℕ ↦ (((k + m).factorial : ℚ)⁻¹) • (M ^ k) 1 0) = fun _ ↦ 0 := by
      ext k; rw [blockDiag_pow]; simp
    rw [hterm] at h0
    exact h0.unique hasSum_zero
  · have h0 := hhas 1 1
    have hterm : (fun k : ℕ ↦ (((k + m).factorial : ℚ)⁻¹) • (M ^ k) 1 1) =
        fun k : ℕ ↦ (((k + m).factorial : ℚ)⁻¹) • Z ^ k := by
      ext k; rw [blockDiag_pow]; simp
    rw [hterm] at h0
    exact h0.unique (hasSum_phiSeries m Z)

private theorem blockDiag_phiWeight_eval_entries {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (w : PhiWeight) (Z : 𝔸) :
    let M : Matrix (Fin 2) (Fin 2) 𝔸 := Matrix.of ![![(0 : 𝔸), 0], ![0, Z]]
    w.eval M 0 0 = w.scalarZero • (1 : 𝔸) ∧
      w.eval M 0 1 = 0 ∧
      w.eval M 1 0 = 0 ∧
      w.eval M 1 1 = w.eval Z := by
  intro M
  rw [PhiWeight.eval_def, PhiWeight.eval_def, PhiWeight.scalarZero_def]
  induction w.terms with
  | nil => simp
  | cons t ts ih =>
    have hsmul : t.2.2 • M = Matrix.of ![![(0 : 𝔸), 0], ![0, t.2.2 • Z]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M]
    have hphi := blockDiag_phiSeries_entries t.2.1 (t.2.2 • Z)
    rw [← hsmul] at hphi
    rcases hphi with ⟨h00, h01, h10, h11⟩
    rcases ih with ⟨ih00, ih01, ih10, ih11⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons, Matrix.add_apply, Matrix.smul_apply, h00, ih00,
        smul_smul, add_smul]
    · simp only [List.map_cons, List.sum_cons, Matrix.add_apply, Matrix.smul_apply, h01, ih01,
        smul_zero, add_zero]
    · simp only [List.map_cons, List.sum_cons, Matrix.add_apply, Matrix.smul_apply, h10, ih10,
        smul_zero, add_zero]
    · simp only [List.map_cons, List.sum_cons, Matrix.add_apply, Matrix.smul_apply, h11, ih11]

/-- Strong stage compensation implies Luan–Ostermann weakened stage compensation
$\sum_i c_i b_i(0) \psi_{3,i}(Z) = 0$ for every $Z$ in every real Banach algebra $\mathbb{A}$:
evaluate strong Condition 4 on the $2 \times 2$ block algebra $M_2(\mathbb{A})$ at
$\tilde{Z} = \mathrm{diag}(0, Z)$ and $\tilde{K} = E_{01}$ and extract the $(0, 1)$-block. -/
theorem HasStrongStageCompensation.toWeak {s : ℕ} {T : ExpRosenbrockTableau s}
    (h : T.HasStrongStageCompensation) {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (Z : 𝔸) :
    ∑ i : Fin s, (T.c i * (T.b i).scalarZero) • (T.psi3 i).eval Z = 0 := by
  let M : Matrix (Fin 2) (Fin 2) 𝔸 := Matrix.of ![![(0 : 𝔸), 0], ![0, Z]]
  let K : Matrix (Fin 2) (Fin 2) 𝔸 := Matrix.of ![![(0 : 𝔸), 1], ![0, 0]]
  have hM : ∑ i : Fin s, (T.c i) • ((T.b i).eval M * K * (T.psi3 i).eval M) = 0 :=
    open scoped Matrix.Norms.Operator in h M K
  have h01 : (∑ i : Fin s, (T.c i) • ((T.b i).eval M * K * (T.psi3 i).eval M)) 0 1 = 0 := by
    rw [hM]; rfl
  rw [Matrix.sum_apply] at h01
  rw [← h01]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases blockDiag_phiWeight_eval_entries (T.b i) Z with ⟨hb00, _, _, _⟩
  rcases blockDiag_phiWeight_eval_entries (T.psi3 i) Z with ⟨_, _, _, hpsi11⟩
  simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, K, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add, mul_one,
    mul_smul]
  dsimp only [M] at hb00 hpsi11 ⊢
  rw [hb00, hpsi11, Algebra.smul_mul_assoc, one_mul]

/-- Strong stiff order 5 implies Luan–Ostermann weakened stiff order 5. -/
theorem HasStiffOrderFive.toWeak {s : ℕ} {T : ExpRosenbrockTableau s} (h : T.HasStiffOrderFive) :
    T.HasWeakStiffOrderFive := by
  refine ⟨h.1, ?_, fun Z ↦ HasStrongStageCompensation.toWeak h.2.2 Z⟩
  have h0 := h.2.1 (0 : ℝ)
  simp only [PhiWeight.eval_at_zero_real, smul_eq_mul, phiSeries_apply_zero_field,
    Nat.factorial] at h0
  linarith

end ExpRosenbrockTableau

/-! ### 4. Scalar $\varphi$-Function Values at $Z = 1$ -/

private theorem phiSeries_one_at_one : phiSeries 1 (1 : ℝ) = Real.exp 1 - 1 := by
  have h := phiSeries_succ_eq_div (𝕜 := ℝ) 0 (a := (1 : ℝ)) one_ne_zero
  simpa [phiSeries_zero, Real.exp_eq_exp_ℝ] using h

private theorem phiSeries_two_at_one : phiSeries 2 (1 : ℝ) = Real.exp 1 - 2 := by
  have h := phiSeries_succ_eq_div (𝕜 := ℝ) 1 (a := (1 : ℝ)) one_ne_zero
  rw [phiSeries_one_at_one] at h
  norm_num at h
  linarith

private theorem phiSeries_three_at_one : phiSeries 3 (1 : ℝ) = Real.exp 1 - 5 / 2 := by
  have h := phiSeries_succ_eq_div (𝕜 := ℝ) 2 (a := (1 : ℝ)) one_ne_zero
  rw [phiSeries_two_at_one] at h
  norm_num [Nat.factorial] at h
  linarith

private theorem phiSeries_four_at_one : phiSeries 4 (1 : ℝ) = Real.exp 1 - 8 / 3 := by
  have h := phiSeries_succ_eq_div (𝕜 := ℝ) 3 (a := (1 : ℝ)) one_ne_zero
  rw [phiSeries_three_at_one] at h
  norm_num [Nat.factorial] at h
  linarith

private theorem phiSeries_five_at_one : phiSeries 5 (1 : ℝ) = Real.exp 1 - 65 / 24 := by
  have h := phiSeries_succ_eq_div (𝕜 := ℝ) 4 (a := (1 : ℝ)) one_ne_zero
  rw [phiSeries_four_at_one] at h
  norm_num [Nat.factorial] at h
  linarith

private theorem phiSeries_three_at_half_ne_zero : phiSeries 3 (1 / 2 : ℝ) ≠ 0 := by
  have hpos : (0 : ℝ) < phiSeries 3 (1 / 2 : ℝ) := by
    rw [phiSeries_succ_eq_integral_sub]
    have hcont : Continuous fun θ : ℝ ↦ ((1 - θ) ^ 2 / ((Nat.factorial 2) : ℝ)) •
        NormedSpace.exp (θ • (1 / 2 : ℝ)) := by fun_prop
    refine intervalIntegral.integral_pos zero_lt_one hcont.continuousOn (fun θ _ ↦ ?_)
      ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    · simp only [smul_eq_mul, ← Real.exp_eq_exp_ℝ]
      positivity
    · simp only [sub_zero, one_pow, Nat.factorial, zero_mul, smul_eq_mul, ← Real.exp_eq_exp_ℝ,
        Real.exp_zero]
      norm_num
  exact hpos.ne'

/-! ### 5. Classification and Strict Separation of Canonical Tableaux -/

/-- Strict order-2 barrier for exponential Rosenbrock–Euler (`EPI2`): it does not satisfy the
stiff order-3 condition (evaluated at $Z = 0 \in \mathbb{R}$, $0 \ne \frac{1}{3}$). -/
theorem not_rosenbrockEulerTableau_hasStiffOrderThree :
    ¬ rosenbrockEulerTableau.HasStiffOrderThree := by
  intro h
  have h0 := h.2 (0 : ℝ)
  simp only [Fin.sum_univ_one, rosenbrockEulerTableau_c_zero, rosenbrockEulerTableau_b_zero,
    PhiWeight.eval_zero, phiSeries_apply_zero_field, Nat.factorial, smul_eq_mul] at h0
  norm_num at h0

/-- `exprb42` satisfies the strong stiff order-3 condition (Condition 1) identically in every real
Banach algebra. -/
theorem exprb42Tableau_hasStiffOrderThree : exprb42Tableau.HasStiffOrderThree := by
  refine ⟨exprb42Tableau_isExplicit, fun Z ↦ ?_⟩
  rw [Fin.sum_univ_two]
  simp only [exprb42Tableau_c_zero, exprb42Tableau_c_one, exprb42Tableau_b_zero,
    exprb42Tableau_b_one, PhiWeight.eval_zero, PhiWeight.eval_phi, one_smul, smul_zero, zero_add,
    smul_smul]
  norm_num

/-- `exprb42` satisfies the Luan–Ostermann weakened stiff order-4 condition (Condition 1 strong and
Condition 2 at $Z = 0$: $(\frac{3}{4})^3 \cdot \frac{32}{9 \cdot 6} = \frac{1}{4}$). -/
theorem exprb42Tableau_hasWeakStiffOrderFour : exprb42Tableau.HasWeakStiffOrderFour := by
  refine ⟨exprb42Tableau_hasStiffOrderThree, ?_⟩
  rw [Fin.sum_univ_two]
  simp only [exprb42Tableau_c_zero, exprb42Tableau_c_one, exprb42Tableau_b_zero,
    exprb42Tableau_b_one, PhiWeight.scalarZero_zero, PhiWeight.scalarZero_phi, Nat.factorial]
  norm_num

/-- **Strict separation witness for `exprb42` at $Z = 1 \in \mathbb{R}$**: strong Condition 2 fails
because $\frac{3}{2}\varphi_3(1) - 6\varphi_4(1) = \frac{49}{4} - \frac{9}{2} e > 0$. -/
theorem exprb42Tableau_strong_cond2_ne_at_one :
    ∑ i : Fin 2, (exprb42Tableau.c i ^ 3) • (exprb42Tableau.b i).eval (1 : ℝ) ≠
      (6 : ℝ) • phiSeries 4 (1 : ℝ) := by
  rw [Fin.sum_univ_two]
  simp only [exprb42Tableau_c_zero, exprb42Tableau_c_one, exprb42Tableau_b_zero,
    exprb42Tableau_b_one, PhiWeight.eval_zero, PhiWeight.eval_phi, smul_eq_mul, one_mul,
    phiSeries_three_at_one, phiSeries_four_at_one]
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  linarith

/-- `exprb42` strictly fails the strong stiff order-4 condition (separating weak vs. strong stiff
order 4). -/
theorem not_exprb42Tableau_hasStiffOrderFour : ¬ exprb42Tableau.HasStiffOrderFour :=
  fun h ↦ exprb42Tableau_strong_cond2_ne_at_one (h.2 (1 : ℝ))

private theorem pexprb43_sum_pow_eval {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸]
    (m : ℕ) (Z : 𝔸) :
    ∑ i : Fin 3, (pexprb43Tableau.c i ^ m) • (pexprb43Tableau.b i).eval Z =
      ((1 / 2 : ℝ) ^ m * 16 + (1 : ℝ) ^ m * (-2)) • phiSeries 3 Z +
        ((1 / 2 : ℝ) ^ m * (-48) + (1 : ℝ) ^ m * 12) • phiSeries 4 Z := by
  rw [Fin.sum_univ_three]
  simp only [pexprb43Tableau_c_zero, pexprb43Tableau_c_one, pexprb43Tableau_c_two,
    pexprb43Tableau_b_zero, pexprb43Tableau_b_one, pexprb43Tableau_b_two, PhiWeight.eval_zero,
    PhiWeight.eval_add, PhiWeight.eval_phi, one_smul, smul_zero, zero_add, smul_add, smul_smul,
    add_smul]
  abel

/-- `pexprb43` satisfies the strong stiff order-4 conditions (Conditions 1 and 2 identically in
every real Banach algebra). -/
theorem pexprb43Tableau_hasStiffOrderFour : pexprb43Tableau.HasStiffOrderFour := by
  refine ⟨⟨pexprb43Tableau_isExplicit, fun Z ↦ ?_⟩, fun Z ↦ ?_⟩
  · rw [pexprb43_sum_pow_eval]; norm_num
  · rw [pexprb43_sum_pow_eval]; norm_num

/-- `pexprb43` fails the weakened stiff order-5 condition ($\sum c_i^4 b_i(0) = \frac{5}{24} \ne
\frac{1}{5}$). -/
theorem not_pexprb43Tableau_hasWeakStiffOrderFive : ¬ pexprb43Tableau.HasWeakStiffOrderFive := by
  intro h
  have h3 := h.2.1
  rw [Fin.sum_univ_three] at h3
  simp only [pexprb43Tableau_c_zero, pexprb43Tableau_c_one, pexprb43Tableau_c_two,
    pexprb43Tableau_b_zero, pexprb43Tableau_b_one, pexprb43Tableau_b_two, PhiWeight.scalarZero_zero,
    PhiWeight.scalarZero_add, PhiWeight.scalarZero_phi, Nat.factorial] at h3
  norm_num at h3

private theorem exprb53_sum_pow_eval {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸]
    (m : ℕ) (Z : 𝔸) :
    ∑ i : Fin 3, (exprb53Tableau.c i ^ m) • (exprb53Tableau.b i).eval Z =
      ((1 / 2 : ℝ) ^ m * 18 + (9 / 10 : ℝ) ^ m * (-(250 / 81))) • phiSeries 3 Z +
        ((1 / 2 : ℝ) ^ m * (-60) + (9 / 10 : ℝ) ^ m * (500 / 27)) • phiSeries 4 Z := by
  rw [Fin.sum_univ_three]
  simp only [exprb53Tableau_c_zero, exprb53Tableau_c_one, exprb53Tableau_c_two,
    exprb53Tableau_b_zero, exprb53Tableau_b_one, exprb53Tableau_b_two, PhiWeight.eval_zero,
    PhiWeight.eval_add, PhiWeight.eval_phi, one_smul, smul_zero, zero_add, smul_add, smul_smul,
    add_smul]
  abel

/-- `exprb53` satisfies the strong stiff order-4 conditions (Conditions 1 and 2 identically in
every real Banach algebra). -/
theorem exprb53Tableau_hasStiffOrderFour : exprb53Tableau.HasStiffOrderFour := by
  refine ⟨⟨exprb53Tableau_isExplicit, fun Z ↦ ?_⟩, fun Z ↦ ?_⟩
  · rw [exprb53_sum_pow_eval]; norm_num
  · rw [exprb53_sum_pow_eval]; norm_num

private theorem exprb53Tableau_psi3_one {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸]
    (Z : 𝔸) :
    (exprb53Tableau.psi3 1).eval Z = (-(1 / 8 : ℝ)) • phiSeries 3 ((1 / 2 : ℝ) • Z) := by
  rw [ExpRosenbrockTableau.psi3_eval, Fin.sum_univ_three]
  simp only [exprb53Tableau_c_one, exprb53Tableau_a_of_ne (i := 1) (j := 0) (by decide),
    Fin.val_zero, Fin.val_one, Fin.val_two, Nat.zero_lt_one, lt_self_iff_false,
    show ¬ (2 < 1) by omega, ↓reduceIte, PhiWeight.eval_zero, smul_zero, add_zero, zero_sub,
    ← neg_smul]
  norm_num

private theorem exprb53Tableau_psi3_two {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸]
    (Z : 𝔸) :
    (exprb53Tableau.psi3 2).eval Z = (27 / 200 : ℝ) • phiSeries 3 ((1 / 2 : ℝ) • Z) := by
  rw [ExpRosenbrockTableau.psi3_eval, Fin.sum_univ_three]
  simp only [exprb53Tableau_c_one, exprb53Tableau_c_two, exprb53Tableau_a_two_one,
    exprb53Tableau_a_of_ne (i := 2) (j := 0) (by decide), Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.zero_lt_two, Nat.one_lt_two, lt_self_iff_false, ↓reduceIte, PhiWeight.eval_zero,
    PhiWeight.eval_add, PhiWeight.eval_phi, smul_zero, zero_add, add_zero, smul_add, smul_smul]
  have hcoeff1 : (1 / 2 : ℝ) ^ 2 / 2 * (27 / 25) = 27 / 200 := by norm_num
  have hcoeff2 : (1 / 2 : ℝ) ^ 2 / 2 * (729 / 125) = (9 / 10 : ℝ) ^ 3 := by norm_num
  rw [hcoeff1, hcoeff2, add_sub_cancel_right]

/-- `exprb53` satisfies the Luan–Ostermann weakened stiff order-5 conditions: strong Conditions
1–2, weakened Condition 3 ($\sum c_i^4 b_i(0) = \frac{1}{5}$), and exact $Z$-dependent weakened
stage compensation $\sum c_i b_i(0) \psi_{3,i}(Z) = (-\frac{1}{32} + \frac{1}{32})
\varphi_3(\frac{1}{2} Z) = 0$ identically in every real Banach algebra. -/
theorem exprb53Tableau_hasWeakStiffOrderFive : exprb53Tableau.HasWeakStiffOrderFive := by
  refine ⟨exprb53Tableau_hasStiffOrderFour, ?_, fun Z ↦ ?_⟩
  · rw [Fin.sum_univ_three]
    simp only [exprb53Tableau_c_zero, exprb53Tableau_c_one, exprb53Tableau_c_two,
      exprb53Tableau_b_zero, exprb53Tableau_b_one, exprb53Tableau_b_two, PhiWeight.scalarZero_zero,
      PhiWeight.scalarZero_add, PhiWeight.scalarZero_phi, Nat.factorial]
    norm_num
  · rw [Fin.sum_univ_three]
    have hpsi0 : (exprb53Tableau.psi3 0).eval Z = 0 :=
      ExpRosenbrockTableau.psi3_eval_zero exprb53Tableau_isExplicit (by omega) Z
    rw [hpsi0, exprb53Tableau_psi3_one, exprb53Tableau_psi3_two]
    simp only [exprb53Tableau_c_zero, exprb53Tableau_c_one, exprb53Tableau_c_two,
      exprb53Tableau_b_zero, exprb53Tableau_b_one, exprb53Tableau_b_two, PhiWeight.scalarZero_zero,
      PhiWeight.scalarZero_add, PhiWeight.scalarZero_phi, Nat.factorial, smul_zero, zero_add,
      smul_smul, ← add_smul]
    norm_num

/-- **Strict separation witness (Condition 3) for `exprb53` at $Z = 1 \in \mathbb{R}$**: strong
Condition 3 fails because $\sum c_i^4 b_i(1) - 24 \varphi_5(1) = \frac{219}{20} e - \frac{2977}{100}
\ne 0$. -/
theorem exprb53Tableau_strong_cond3_ne_at_one :
    ∑ i : Fin 3, (exprb53Tableau.c i ^ 4) • (exprb53Tableau.b i).eval (1 : ℝ) ≠
      (24 : ℝ) • phiSeries 5 (1 : ℝ) := by
  rw [exprb53_sum_pow_eval]
  simp only [smul_eq_mul, phiSeries_three_at_one, phiSeries_four_at_one, phiSeries_five_at_one]
  have he : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have he' : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  linarith

/-- **Strict separation witness (Condition 4) for `exprb53` at $Z = 1, K = 1 \in \mathbb{R}$**:
strong stage compensation fails because
$\sum c_i b_i(1) \psi_{3,i}(1) = \left(\frac{39}{40} e - \frac{53}{20}\right) \varphi_3(\frac{1}{2})
\ne 0$. -/
theorem not_exprb53Tableau_hasStrongStageCompensation :
    ¬ exprb53Tableau.HasStrongStageCompensation := by
  intro h
  have h1 := h (1 : ℝ) (1 : ℝ)
  rw [Fin.sum_univ_three] at h1
  have hpsi0 : (exprb53Tableau.psi3 0).eval (1 : ℝ) = 0 :=
    ExpRosenbrockTableau.psi3_eval_zero exprb53Tableau_isExplicit (by omega) (1 : ℝ)
  rw [hpsi0, exprb53Tableau_psi3_one, exprb53Tableau_psi3_two] at h1
  simp only [exprb53Tableau_c_zero, exprb53Tableau_c_one, exprb53Tableau_c_two,
    exprb53Tableau_b_zero, exprb53Tableau_b_one, exprb53Tableau_b_two, PhiWeight.eval_zero,
    PhiWeight.eval_add, PhiWeight.eval_phi, smul_eq_mul, mul_zero, zero_add, mul_one,
    phiSeries_three_at_one, phiSeries_four_at_one] at h1
  have hfac :
      (((1 / 2 : ℝ) * (18 * (Real.exp 1 - 5 / 2) + -60 * (Real.exp 1 - 8 / 3)) * -(1 / 8)) +
        ((9 / 10 : ℝ) * (-(250 / 81) * (Real.exp 1 - 5 / 2) + 500 / 27 * (Real.exp 1 - 8 / 3)) *
          (27 / 200))) * phiSeries 3 (1 / 2 : ℝ) = 0 := by
    linarith
  have hcoeff_zero :
      ((1 / 2 : ℝ) * (18 * (Real.exp 1 - 5 / 2) + -60 * (Real.exp 1 - 8 / 3)) * -(1 / 8)) +
        ((9 / 10 : ℝ) * (-(250 / 81) * (Real.exp 1 - 5 / 2) + 500 / 27 * (Real.exp 1 - 8 / 3)) *
          (27 / 200)) = 0 :=
    (mul_eq_zero.mp hfac).resolve_right phiSeries_three_at_half_ne_zero
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he' : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  linarith

/-- `exprb53` strictly fails the strong stiff order-5 condition (separating Luan–Ostermann weak
stiff order 5 from strong stiff order 5). -/
theorem not_exprb53Tableau_hasStiffOrderFive : ¬ exprb53Tableau.HasStiffOrderFive :=
  fun h ↦ exprb53Tableau_strong_cond3_ne_at_one (h.2.1 (1 : ℝ))

end NumericalAnalysis
