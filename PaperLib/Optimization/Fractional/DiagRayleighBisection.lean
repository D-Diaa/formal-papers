/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diagonal Rank-One Generalized Rayleigh Quotients, Epigraph Reductions, and Bisection

This module develops closed-form optimality theory for diagonal rank-one generalized Rayleigh
quotients together with sum-of-squares tightening, monotone max--min equivalence, fractional
epigraph reformulations, and antitone interval bisection:

1. **Diagonal Rank-One Generalized Rayleigh Quotients**:
   - `PaperLib.Optimization.diagRayleighQuotient`: the quotient
     `(∑ i, c i * x i) ^ 2 / (∑ i, b i * x i ^ 2)` together with its matrix quadratic-form identity
     `PaperLib.Optimization.diagRayleighQuotient_eq_matrix_div`, nonnegativity
     (`PaperLib.Optimization.diagRayleighQuotient_nonneg`), and nonzero scaling invariance
     (`PaperLib.Optimization.diagRayleighQuotient_smul`).
   - `PaperLib.Optimization.diagRayleighOptVal`, `PaperLib.Optimization.diagRayleighOptimizer`,
     `PaperLib.Optimization.diagRayleighUnitOptimizer`: closed-form optimal value
     `∑ i, c i ^ 2 / b i`, unconstrained maximizer `i ↦ c i / b i`, and Euclidean
     unit-normalized maximizer.
   - `PaperLib.Optimization.diagRayleighQuotient_le`,
     `PaperLib.Optimization.diagRayleighQuotient_optimizer`,
     `PaperLib.Optimization.isMaxOn_diagRayleighOptimizer`: Cauchy--Schwarz upper bound and global
     optimality over `Set.univ` whenever `∀ i, 0 ≤ b i` and `∀ i, b i = 0 → c i = 0`.
   - `PaperLib.Optimization.diagRayleighUnitOptimizer_mem_unitBox`,
     `PaperLib.Optimization.sum_diagRayleighUnitOptimizer_sq`,
     `PaperLib.Optimization.diagRayleighQuotient_unitOptimizer`,
     `PaperLib.Optimization.isMaxOn_diagRayleighUnitOptimizer_unitBox`: unit-box `[0, 1] ^ ι`
     containment when `∀ i, 0 ≤ c i` and `∀ i, 0 ≤ b i`, unit Euclidean norm, attainment, and
     global optimality on `{x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}` when
     `0 < diagRayleighOptVal c b`.
   - `PaperLib.Optimization.diagRayleighQuotient_active_le`,
     `PaperLib.Optimization.diagRayleighQuotient_active_optimizer`,
     `PaperLib.Optimization.isMaxOn_diagRayleighOptimizer_active`: specialization to an active
     index subset `A : Finset ι` outside which `c i = 0` and `b i = 0` and on which `0 < b i`.
2. **Sum-of-Squares Tightening and Monotone Max--Min Equivalence**:
   - `PaperLib.Optimization.sq_sum_ge_sum_sq_of_nonneg`: for `y i ≥ 0` on `s : Finset ι`,
     `∑ i ∈ s, y i ^ 2 ≤ (∑ i ∈ s, y i) ^ 2`.
   - `PaperLib.Optimization.min'_comp_strictMono`,
     `PaperLib.Optimization.isMaxOn_comp_min'_iff`: interchange of finite nonempty `Finset.min'`
     with a strictly increasing map `φ : ℝ → ℝ` and preservation of `IsMaxOn`.
3. **Fractional Epigraph Reformulation and Antitone Bisection**:
   - `PaperLib.Optimization.epigraph_div_le_iff`,
     `PaperLib.Optimization.epigraph_feasible_antitone`: equivalence
     `ζ ≤ min_k (N k / D k) ↔ ∀ k, D k - ζ⁻¹ * N k ≤ 0` for `0 < D k` and `0 < ζ`, and
     antitonicity in `ζ > 0` when `0 ≤ N k`.
   - `PaperLib.Optimization.bisectStep`, `PaperLib.Optimization.bisectRun`,
     `PaperLib.Optimization.bisectStep_width`, `PaperLib.Optimization.bisectRun_width`,
     `PaperLib.Optimization.bisectStep_invariant`, `PaperLib.Optimization.bisectRun_invariant`,
     `PaperLib.Optimization.bisectStep_antitone_invariant`,
     `PaperLib.Optimization.bisectRun_antitone_invariant`,
     `PaperLib.Optimization.bisectRun_mem_Icc_of_threshold`,
     `PaperLib.Optimization.bisectRun_abs_sub_le`,
     `PaperLib.Optimization.tendsto_bisectRun_width`,
     `PaperLib.Optimization.bisectRun_exists_width_lt`: exact `(hi - lo) / 2 ^ n` width halving,
     bracket invariant preservation, monotonicity, and quantitative threshold convergence.
4. **Concrete `Fin 2` Witnesses and Sharpness**:
   - Private two-coordinate witness and sharpness checks covering unconstrained/unit-box Rayleigh
     attainment, active-subset degeneration, epigraph bisection localization, and sharpness of
     numerator nonnegativity.

## Main declarations

- `PaperLib.Optimization.diagRayleighQuotient`, `PaperLib.Optimization.diagRayleighQuotient_def`,
  `PaperLib.Optimization.diagRayleighOptVal`, `PaperLib.Optimization.diagRayleighOptVal_def`,
  `PaperLib.Optimization.diagRayleighOptimizer`, `PaperLib.Optimization.diagRayleighOptimizer_def`,
  `PaperLib.Optimization.diagRayleighOptimizer_apply`,
  `PaperLib.Optimization.diagRayleighUnitOptimizer`,
  `PaperLib.Optimization.diagRayleighUnitOptimizer_def`,
  `PaperLib.Optimization.diagRayleighUnitOptimizer_apply`,
  `PaperLib.Optimization.diagRayleighQuotient_nonneg`,
  `PaperLib.Optimization.diagRayleighOptVal_nonneg`,
  `PaperLib.Optimization.diagRayleighQuotient_smul`,
  `PaperLib.Optimization.diagRayleighQuotient_neg`,
  `PaperLib.Optimization.diagRayleighQuotient_eq_matrix_div`.
- `PaperLib.Optimization.diagRayleighQuotient_le`,
  `PaperLib.Optimization.diagRayleighQuotient_optimizer`,
  `PaperLib.Optimization.isMaxOn_diagRayleighOptimizer`,
  `PaperLib.Optimization.diagRayleighUnitOptimizer_mem_unitBox`,
  `PaperLib.Optimization.sum_diagRayleighUnitOptimizer_sq`,
  `PaperLib.Optimization.diagRayleighQuotient_unitOptimizer`,
  `PaperLib.Optimization.isMaxOn_diagRayleighUnitOptimizer_unitBox`,
  `PaperLib.Optimization.diagRayleighQuotient_active_le`,
  `PaperLib.Optimization.diagRayleighQuotient_active_optimizer`,
  `PaperLib.Optimization.isMaxOn_diagRayleighOptimizer_active`.
- `PaperLib.Optimization.sq_sum_ge_sum_sq_of_nonneg`,
  `PaperLib.Optimization.min'_comp_strictMono`,
  `PaperLib.Optimization.isMaxOn_comp_min'_iff`.
- `PaperLib.Optimization.epigraph_div_le_iff`,
  `PaperLib.Optimization.epigraph_feasible_antitone`,
  `PaperLib.Optimization.epigraph_feasible_antitoneOn`,
  `PaperLib.Optimization.bisectStep`, `PaperLib.Optimization.bisectStep_def`,
  `PaperLib.Optimization.bisectRun`, `PaperLib.Optimization.bisectRun_def`,
  `PaperLib.Optimization.bisectRun_zero`, `PaperLib.Optimization.bisectRun_succ`,
  `PaperLib.Optimization.bisectRun_succ'`, `PaperLib.Optimization.bisectStep_width`,
  `PaperLib.Optimization.bisectRun_width`, `PaperLib.Optimization.bisectStep_invariant`,
  `PaperLib.Optimization.bisectRun_invariant`,
  `PaperLib.Optimization.bisectStep_antitone_invariant`,
  `PaperLib.Optimization.bisectRun_antitone_invariant`,
  `PaperLib.Optimization.bisectRun_left_mono`, `PaperLib.Optimization.bisectRun_right_anti`,
  `PaperLib.Optimization.bisectRun_Icc_subset`,
  `PaperLib.Optimization.bisectRun_mem_Icc_of_threshold`,
  `PaperLib.Optimization.bisectRun_abs_sub_le`,
  `PaperLib.Optimization.tendsto_bisectRun_width`,
  `PaperLib.Optimization.bisectRun_exists_width_lt`.

## References

- Beresford N. Parlett, *The Symmetric Eigenvalue Problem*, Classics in Applied Mathematics **20**,
  SIAM, 1998, doi:10.1137/1.9781611971163.
- Roger A. Horn and Charles R. Johnson, *Matrix Analysis*, Cambridge University Press, 2012,
  doi:10.1017/cbo9781139020411.
- Andrew V. Knyazev, *Toward the Optimal Preconditioned Eigensolver: Locally Optimal Block
  Preconditioned Conjugate Gradient Method*, SIAM J. Sci. Comput. (2001),
  doi:10.1137/s1064827500366124.
- Beresford N. Parlett, *The Rayleigh Quotient Iteration and Some Generalizations for Nonnormal
  Matrices*, Math. Comp. (1974), doi:10.1090/s0025-5718-1974-0405823-3.
-/

public section

open Filter Matrix Set
open scoped BigOperators Topology

namespace PaperLib.Optimization

/-! ### 1. Diagonal Rank-One Generalized Rayleigh Quotients -/

section DiagRayleigh

/-- Diagonal rank-one generalized Rayleigh quotient
`(∑ i, c i * x i) ^ 2 / (∑ i, b i * x i ^ 2)`. -/
@[expose] noncomputable def diagRayleighQuotient {ι : Type*} [Fintype ι] (c b x : ι → ℝ) : ℝ :=
  (∑ i, c i * x i) ^ 2 / (∑ i, b i * x i ^ 2)

/-- Definitional unfolding of `PaperLib.Optimization.diagRayleighQuotient`. -/
theorem diagRayleighQuotient_def {ι : Type*} [Fintype ι] (c b x : ι → ℝ) :
    diagRayleighQuotient c b x = (∑ i, c i * x i) ^ 2 / (∑ i, b i * x i ^ 2) := rfl

/-- Closed-form optimal value `∑ i, c i ^ 2 / b i` of the diagonal rank-one Rayleigh quotient. -/
@[expose] noncomputable def diagRayleighOptVal {ι : Type*} [Fintype ι] (c b : ι → ℝ) : ℝ :=
  ∑ i, c i ^ 2 / b i

/-- Definitional unfolding of `PaperLib.Optimization.diagRayleighOptVal`. -/
theorem diagRayleighOptVal_def {ι : Type*} [Fintype ι] (c b : ι → ℝ) :
    diagRayleighOptVal c b = ∑ i, c i ^ 2 / b i := rfl

/-- Unconstrained closed-form maximizer `i ↦ c i / b i` of the diagonal rank-one Rayleigh
quotient. -/
@[expose] noncomputable def diagRayleighOptimizer {ι : Type*} (c b : ι → ℝ) (i : ι) : ℝ :=
  c i / b i

/-- Definitional unfolding of `PaperLib.Optimization.diagRayleighOptimizer`. -/
theorem diagRayleighOptimizer_def {ι : Type*} (c b : ι → ℝ) :
    diagRayleighOptimizer c b = fun i ↦ c i / b i := rfl

/-- Coordinatewise evaluation of `PaperLib.Optimization.diagRayleighOptimizer`. -/
@[simp, grind =]
theorem diagRayleighOptimizer_apply {ι : Type*} (c b : ι → ℝ) (i : ι) :
    diagRayleighOptimizer c b i = c i / b i := rfl

/-- Euclidean unit-normalized closed-form maximizer of the diagonal rank-one Rayleigh quotient. -/
@[expose] noncomputable def diagRayleighUnitOptimizer {ι : Type*} [Fintype ι] (c b : ι → ℝ)
    (i : ι) : ℝ :=
  (c i / b i) / Real.sqrt (∑ j, (c j / b j) ^ 2)

/-- Definitional unfolding of `PaperLib.Optimization.diagRayleighUnitOptimizer`. -/
theorem diagRayleighUnitOptimizer_def {ι : Type*} [Fintype ι] (c b : ι → ℝ) :
    diagRayleighUnitOptimizer c b = fun i ↦ (c i / b i) / Real.sqrt (∑ j, (c j / b j) ^ 2) := rfl

/-- Coordinatewise evaluation of `PaperLib.Optimization.diagRayleighUnitOptimizer`. -/
@[simp, grind =]
theorem diagRayleighUnitOptimizer_apply {ι : Type*} [Fintype ι] (c b : ι → ℝ) (i : ι) :
    diagRayleighUnitOptimizer c b i = (c i / b i) / Real.sqrt (∑ j, (c j / b j) ^ 2) := rfl

/-- Nonnegativity of `PaperLib.Optimization.diagRayleighQuotient` whenever `∀ i, 0 ≤ b i`. -/
theorem diagRayleighQuotient_nonneg {ι : Type*} [Fintype ι] {c b : ι → ℝ}
    (hb : ∀ i, 0 ≤ b i) (x : ι → ℝ) :
    0 ≤ diagRayleighQuotient c b x := by
  rw [diagRayleighQuotient_def]
  exact div_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hb i) (sq_nonneg _))

/-- Nonnegativity of `PaperLib.Optimization.diagRayleighOptVal` whenever `∀ i, 0 ≤ b i`. -/
theorem diagRayleighOptVal_nonneg {ι : Type*} [Fintype ι] {c b : ι → ℝ}
    (hb : ∀ i, 0 ≤ b i) :
    0 ≤ diagRayleighOptVal c b := by
  rw [diagRayleighOptVal_def]
  exact Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hb i)

/-- Scale invariance of `PaperLib.Optimization.diagRayleighQuotient` under nonzero scalar
multiplication. -/
theorem diagRayleighQuotient_smul {ι : Type*} [Fintype ι] (c b : ι → ℝ)
    {t : ℝ} (ht : t ≠ 0) (x : ι → ℝ) :
    diagRayleighQuotient c b (t • x) = diagRayleighQuotient c b x := by
  rw [diagRayleighQuotient_def, diagRayleighQuotient_def]
  have hnum : (∑ i, c i * (t • x) i) ^ 2 = t ^ 2 * (∑ i, c i * x i) ^ 2 := by
    have hsum : ∑ i, c i * (t • x) i = t * ∑ i, c i * x i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsum, mul_pow]
  have hden : ∑ i, b i * (t • x) i ^ 2 = t ^ 2 * ∑ i, b i * x i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hnum, hden]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 ht)

/-- Sign-flip invariance of `PaperLib.Optimization.diagRayleighQuotient`. -/
@[simp, grind =]
theorem diagRayleighQuotient_neg {ι : Type*} [Fintype ι] (c b x : ι → ℝ) :
    diagRayleighQuotient c b (-x) = diagRayleighQuotient c b x := by
  have hneg : (-x : ι → ℝ) = (-1 : ℝ) • x := by
    ext i
    simp
  rw [hneg]
  exact diagRayleighQuotient_smul c b (by norm_num) x

/-- Matrix quadratic-form representation of `PaperLib.Optimization.diagRayleighQuotient` in terms
of the rank-one outer product `Matrix.vecMulVec c c` and diagonal matrix `Matrix.diagonal b`. -/
theorem diagRayleighQuotient_eq_matrix_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c b x : ι → ℝ) :
    diagRayleighQuotient c b x =
      (x ⬝ᵥ ((Matrix.vecMulVec c c) *ᵥ x)) / (x ⬝ᵥ ((Matrix.diagonal b) *ᵥ x)) := by
  rw [diagRayleighQuotient_def]
  have hnum : x ⬝ᵥ ((Matrix.vecMulVec c c) *ᵥ x) = (∑ i, c i * x i) ^ 2 := by
    simp only [dotProduct, mulVec, Matrix.vecMulVec_apply]
    have hterm : ∀ i : ι, x i * (∑ j : ι, c i * c j * x j) =
        (c i * x i) * (∑ j : ι, c j * x j) := by
      intro i
      rw [Finset.mul_sum, Finset.mul_sum]
      congr 1
      ext j
      ring
    simp_rw [hterm, ← Finset.sum_mul, sq]
  have hden : x ⬝ᵥ ((Matrix.diagonal b) *ᵥ x) = ∑ i, b i * x i ^ 2 := by
    simp only [dotProduct, mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hnum, hden]

/-- Cauchy--Schwarz upper bound: if `∀ i, 0 ≤ b i` and `∀ i, b i = 0 → c i = 0`, then
`diagRayleighQuotient c b x ≤ diagRayleighOptVal c b` for every `x : ι → ℝ`. -/
theorem diagRayleighQuotient_le {ι : Type*} [Fintype ι] {c b : ι → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hbc : ∀ i, b i = 0 → c i = 0) (x : ι → ℝ) :
    diagRayleighQuotient c b x ≤ diagRayleighOptVal c b := by
  rw [diagRayleighQuotient_def, diagRayleighOptVal_def]
  set den : ℝ := ∑ i, b i * x i ^ 2
  have hden_nonneg : 0 ≤ den := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hb i) (sq_nonneg _)
  rcases hden_nonneg.eq_or_lt with hden0 | hden_pos
  · rw [← hden0, div_zero]
    exact Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hb i)
  · rw [div_le_iff₀ hden_pos]
    let f : ι → ℝ := fun i ↦ c i / Real.sqrt (b i)
    let g : ι → ℝ := fun i ↦ Real.sqrt (b i) * x i
    have hfg : ∑ i, c i * x i = ∑ i, f i * g i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases (hb i).eq_or_lt with hbi0 | hbi_pos
      · have hci0 : c i = 0 := hbc i hbi0.symm
        simp [f, g, hci0, ← hbi0]
      · have hsq_ne : Real.sqrt (b i) ≠ 0 := (Real.sqrt_pos.mpr hbi_pos).ne'
        simp only [f, g]
        field_simp [hsq_ne]
    have hf2 : ∑ i, f i ^ 2 = ∑ i, c i ^ 2 / b i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [f, div_pow, Real.sq_sqrt (hb i)]
    have hg2 : ∑ i, g i ^ 2 = den := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [g, mul_pow, Real.sq_sqrt (hb i)]
    rw [hfg]
    calc (∑ i, f i * g i) ^ 2
        ≤ (∑ i, f i ^ 2) * (∑ i, g i ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
      _ = (∑ i, c i ^ 2 / b i) * den := by rw [hf2, hg2]

private lemma sum_mul_diagRayleighOptimizer_sq {ι : Type*} [Fintype ι] (c b : ι → ℝ) :
    ∑ i, b i * diagRayleighOptimizer c b i ^ 2 = diagRayleighOptVal c b := by
  rw [diagRayleighOptVal_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diagRayleighOptimizer_apply]
  by_cases hbi : b i = 0
  · simp [hbi]
  · field_simp [hbi]

private lemma sum_mul_diagRayleighOptimizer {ι : Type*} [Fintype ι] (c b : ι → ℝ) :
    ∑ i, c i * diagRayleighOptimizer c b i = diagRayleighOptVal c b := by
  rw [diagRayleighOptVal_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diagRayleighOptimizer_apply]
  ring

/-- Attainment at `PaperLib.Optimization.diagRayleighOptimizer`: when `∀ i, 0 ≤ b i`,
`∀ i, b i = 0 → c i = 0`, and `0 < diagRayleighOptVal c b`, the closed-form optimizer achieves
`diagRayleighOptVal c b` (with strictly positive denominator). -/
theorem diagRayleighQuotient_optimizer {ι : Type*} [Fintype ι] {c b : ι → ℝ}
    (_hb : ∀ i, 0 ≤ b i) (_hbc : ∀ i, b i = 0 → c i = 0)
    (hopt : 0 < diagRayleighOptVal c b) :
    diagRayleighQuotient c b (diagRayleighOptimizer c b) = diagRayleighOptVal c b := by
  rw [diagRayleighQuotient_def, sum_mul_diagRayleighOptimizer, sum_mul_diagRayleighOptimizer_sq]
  have hne : diagRayleighOptVal c b ≠ 0 := hopt.ne'
  field_simp [hne]

/-- Unconstrained global optimality of `PaperLib.Optimization.diagRayleighOptimizer` over
`Set.univ`. -/
theorem isMaxOn_diagRayleighOptimizer {ι : Type*} [Fintype ι] {c b : ι → ℝ}
    (hb : ∀ i, 0 ≤ b i) (hbc : ∀ i, b i = 0 → c i = 0)
    (hopt : 0 < diagRayleighOptVal c b) :
    IsMaxOn (diagRayleighQuotient c b) Set.univ (diagRayleighOptimizer c b) := by
  intro x _
  rw [diagRayleighQuotient_optimizer hb hbc hopt]
  exact diagRayleighQuotient_le hb hbc x

/-- Unit-box containment: if `∀ i, 0 ≤ c i` and `∀ i, 0 ≤ b i`, then every coordinate of
`PaperLib.Optimization.diagRayleighUnitOptimizer c b` lies in `Set.Icc (0 : ℝ) 1`. -/
theorem diagRayleighUnitOptimizer_mem_unitBox {ι : Type*} [Fintype ι] {c b : ι → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hb : ∀ i, 0 ≤ b i) :
    ∀ i, diagRayleighUnitOptimizer c b i ∈ Set.Icc (0 : ℝ) 1 := by
  intro i
  rw [diagRayleighUnitOptimizer_apply]
  set N : ℝ := Real.sqrt (∑ j, (c j / b j) ^ 2)
  have hcb_nonneg : 0 ≤ c i / b i := div_nonneg (hc i) (hb i)
  have hN_nonneg : 0 ≤ N := Real.sqrt_nonneg _
  refine ⟨div_nonneg hcb_nonneg hN_nonneg, ?_⟩
  rcases hN_nonneg.eq_or_lt with hN0 | hN_pos
  · rw [← hN0, div_zero]
    exact zero_le_one
  · refine div_le_one_of_le₀ ?_ hN_nonneg
    have hle_sum : (c i / b i) ^ 2 ≤ ∑ j, (c j / b j) ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (c j / b j)) (Finset.mem_univ i)
    calc c i / b i
        = Real.sqrt ((c i / b i) ^ 2) := (Real.sqrt_sq hcb_nonneg).symm
      _ ≤ N := Real.sqrt_le_sqrt hle_sum

private lemma sum_sq_ratio_pos {ι : Type*} [Fintype ι] {c b : ι → ℝ}
    (hopt : 0 < diagRayleighOptVal c b) :
    0 < ∑ j, (c j / b j) ^ 2 := by
  by_contra hle
  push Not at hle
  have hzero : ∀ j : ι, c j / b j = 0 := fun j ↦ by
    have hsq_le : (c j / b j) ^ 2 ≤ 0 :=
      (Finset.single_le_sum (fun k _ ↦ sq_nonneg (c k / b k)) (Finset.mem_univ j)).trans hle
    exact sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
  have hopt0 : diagRayleighOptVal c b = 0 := by
    rw [diagRayleighOptVal_def]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hmul : c j ^ 2 / b j = (c j / b j) * c j := by ring
    rw [hmul, hzero j, zero_mul]
  linarith

/-- Unit Euclidean norm of `PaperLib.Optimization.diagRayleighUnitOptimizer` whenever
`∀ i, 0 ≤ b i` and `0 < diagRayleighOptVal c b`. -/
theorem sum_diagRayleighUnitOptimizer_sq {ι : Type*} [Fintype ι] {c b : ι → ℝ}
    (_hb : ∀ i, 0 ≤ b i) (hopt : 0 < diagRayleighOptVal c b) :
    ∑ i, diagRayleighUnitOptimizer c b i ^ 2 = 1 := by
  have hS_pos : 0 < ∑ j, (c j / b j) ^ 2 := sum_sq_ratio_pos hopt
  have hS_ne : (∑ j, (c j / b j) ^ 2) ≠ 0 := hS_pos.ne'
  have hterm : ∀ i : ι, diagRayleighUnitOptimizer c b i ^ 2 =
      (c i / b i) ^ 2 / (Real.sqrt (∑ j, (c j / b j) ^ 2)) ^ 2 := fun i ↦ by
    rw [diagRayleighUnitOptimizer_apply, div_pow]
  simp_rw [hterm]
  rw [← Finset.sum_div, Real.sq_sqrt hS_pos.le, div_self hS_ne]

/-- Attainment of `diagRayleighOptVal c b` by
`PaperLib.Optimization.diagRayleighUnitOptimizer c b`. -/
theorem diagRayleighQuotient_unitOptimizer {ι : Type*} [Fintype ι] {c b : ι → ℝ}
    (hb : ∀ i, 0 ≤ b i) (hbc : ∀ i, b i = 0 → c i = 0)
    (hopt : 0 < diagRayleighOptVal c b) :
    diagRayleighQuotient c b (diagRayleighUnitOptimizer c b) = diagRayleighOptVal c b := by
  have hS_pos : 0 < ∑ j, (c j / b j) ^ 2 := sum_sq_ratio_pos hopt
  have hN_ne : (Real.sqrt (∑ j, (c j / b j) ^ 2))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr hS_pos).ne'
  have hsmul : diagRayleighUnitOptimizer c b =
      (Real.sqrt (∑ j, (c j / b j) ^ 2))⁻¹ • diagRayleighOptimizer c b := by
    ext i
    simp [diagRayleighUnitOptimizer_apply, diagRayleighOptimizer_apply, div_eq_inv_mul]
  rw [hsmul, diagRayleighQuotient_smul c b hN_ne, diagRayleighQuotient_optimizer hb hbc hopt]

/-- Constrained global optimality of `PaperLib.Optimization.diagRayleighUnitOptimizer` over the
unit box `{x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}`. -/
theorem isMaxOn_diagRayleighUnitOptimizer_unitBox {ι : Type*} [Fintype ι] {c b : ι → ℝ}
    (hb : ∀ i, 0 ≤ b i) (hbc : ∀ i, b i = 0 → c i = 0)
    (hopt : 0 < diagRayleighOptVal c b) :
    IsMaxOn (diagRayleighQuotient c b) {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
      (diagRayleighUnitOptimizer c b) := by
  intro x _
  rw [diagRayleighQuotient_unitOptimizer hb hbc hopt]
  exact diagRayleighQuotient_le hb hbc x

private lemma nonneg_and_zero_imp_of_active {ι : Type*} {c b : ι → ℝ} (A : Finset ι)
    (hc0 : ∀ i ∉ A, c i = 0) (hb0 : ∀ i ∉ A, b i = 0) (hbA : ∀ i ∈ A, 0 < b i) :
    (∀ i, 0 ≤ b i) ∧ (∀ i, b i = 0 → c i = 0) := by
  refine ⟨fun i ↦ ?_, fun i hbi ↦ ?_⟩
  · by_cases hi : i ∈ A
    · exact (hbA i hi).le
    · rw [hb0 i hi]
  · by_cases hi : i ∈ A
    · exact False.elim ((hbA i hi).ne' hbi)
    · exact hc0 i hi

private lemma diagRayleighOptVal_eq_sum_active {ι : Type*} [Fintype ι] {c b : ι → ℝ}
    (A : Finset ι) (hc0 : ∀ i ∉ A, c i = 0) (hb0 : ∀ i ∉ A, b i = 0) :
    diagRayleighOptVal c b = ∑ i ∈ A, c i ^ 2 / b i := by
  rw [diagRayleighOptVal_def]
  refine (Finset.sum_subset (Finset.subset_univ A) fun i _ hi ↦ ?_).symm
  rw [hc0 i hi, hb0 i hi, zero_pow two_ne_zero, zero_div]

/-- Active-subset specialization of the Rayleigh quotient upper bound: if `c` and `b` vanish outside
`A : Finset ι` and `0 < b i` on `A`, then `diagRayleighQuotient c b x ≤ ∑ i ∈ A, c i ^ 2 / b i`. -/
theorem diagRayleighQuotient_active_le {ι : Type*} [Fintype ι] {c b : ι → ℝ} (A : Finset ι)
    (hc0 : ∀ i ∉ A, c i = 0) (hb0 : ∀ i ∉ A, b i = 0) (hbA : ∀ i ∈ A, 0 < b i) (x : ι → ℝ) :
    diagRayleighQuotient c b x ≤ ∑ i ∈ A, c i ^ 2 / b i := by
  obtain ⟨hb, hbc⟩ := nonneg_and_zero_imp_of_active A hc0 hb0 hbA
  rw [← diagRayleighOptVal_eq_sum_active A hc0 hb0]
  exact diagRayleighQuotient_le hb hbc x

/-- Active-subset specialization of closed-form attainment: if `c` and `b` vanish outside
`A : Finset ι` and `0 < b i` on `A`, then `diagRayleighOptimizer c b` attains
`∑ i ∈ A, c i ^ 2 / b i`. -/
theorem diagRayleighQuotient_active_optimizer {ι : Type*} [Fintype ι] {c b : ι → ℝ} (A : Finset ι)
    (hc0 : ∀ i ∉ A, c i = 0) (hb0 : ∀ i ∉ A, b i = 0) (_hbA : ∀ i ∈ A, 0 < b i) :
    diagRayleighQuotient c b (diagRayleighOptimizer c b) = ∑ i ∈ A, c i ^ 2 / b i := by
  rw [diagRayleighQuotient_def, sum_mul_diagRayleighOptimizer, sum_mul_diagRayleighOptimizer_sq,
    diagRayleighOptVal_eq_sum_active A hc0 hb0]
  set S : ℝ := ∑ i ∈ A, c i ^ 2 / b i
  by_cases hS : S = 0
  · simp [hS]
  · field_simp [hS]

/-- Active-subset global optimality of `PaperLib.Optimization.diagRayleighOptimizer` over
`Set.univ`. -/
theorem isMaxOn_diagRayleighOptimizer_active {ι : Type*} [Fintype ι] {c b : ι → ℝ} (A : Finset ι)
    (hc0 : ∀ i ∉ A, c i = 0) (hb0 : ∀ i ∉ A, b i = 0) (hbA : ∀ i ∈ A, 0 < b i) :
    IsMaxOn (diagRayleighQuotient c b) Set.univ (diagRayleighOptimizer c b) := by
  intro x _
  rw [diagRayleighQuotient_active_optimizer A hc0 hb0 hbA]
  exact diagRayleighQuotient_active_le A hc0 hb0 hbA x

end DiagRayleigh

/-! ### 2. Sum-of-Squares Tightening and Monotone Max--Min Equivalence -/

section TighteningAndMaxMin

/-- Sum-of-squares tightening on the nonnegative orthant: for any `s : Finset ι` and `y : ι → ℝ`
with `∀ i ∈ s, 0 ≤ y i`, `∑ i ∈ s, y i ^ 2 ≤ (∑ i ∈ s, y i) ^ 2`. -/
theorem sq_sum_ge_sum_sq_of_nonneg {ι : Type*} (s : Finset ι) {y : ι → ℝ}
    (hy : ∀ i ∈ s, 0 ≤ y i) :
    ∑ i ∈ s, y i ^ 2 ≤ (∑ i ∈ s, y i) ^ 2 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have ha_nonneg : 0 ≤ y a := hy a (Finset.mem_cons_self a s)
    have hs_nonneg : ∀ i ∈ s, 0 ≤ y i := fun i hi ↦ hy i (Finset.mem_cons_of_mem hi)
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, y i := Finset.sum_nonneg hs_nonneg
    have hcross : 0 ≤ 2 * y a * ∑ i ∈ s, y i :=
      mul_nonneg (mul_nonneg zero_le_two ha_nonneg) hsum_nonneg
    rw [Finset.sum_cons, Finset.sum_cons, add_sq]
    linarith [ih hs_nonneg]

/-- Interchange of a strictly increasing function `φ : ℝ → ℝ` with `Finset.min'` over a nonempty
finite index type. -/
theorem min'_comp_strictMono {κ : Type*} [Nonempty κ] [Fintype κ] {φ : ℝ → ℝ}
    (hφ : StrictMono φ) (g : κ → ℝ)
    (h₁ : ((Finset.univ : Finset κ).image (fun k ↦ φ (g k))).Nonempty :=
      (Finset.univ_nonempty (α := κ)).image _)
    (h₂ : ((Finset.univ : Finset κ).image g).Nonempty :=
      (Finset.univ_nonempty (α := κ)).image g) :
    ((Finset.univ : Finset κ).image (fun k ↦ φ (g k))).min' h₁ =
      φ (((Finset.univ : Finset κ).image g).min' h₂) := by
  set m : ℝ := ((Finset.univ : Finset κ).image g).min' h₂
  have hm_mem : m ∈ (Finset.univ : Finset κ).image g := Finset.min'_mem _ h₂
  obtain ⟨k₀, hk₀, hgk₀⟩ := Finset.mem_image.mp hm_mem
  refine le_antisymm ?_ ?_
  · exact Finset.min'_le _ (φ m) (hgk₀ ▸ Finset.mem_image_of_mem _ hk₀)
  · rw [Finset.le_min'_iff]
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    exact hφ.monotone (Finset.min'_le _ (g k) (Finset.mem_image_of_mem g hk))

/-- Preservation of `IsMaxOn` when composing an inner `Finset.min'` objective with a strictly
increasing map `φ : ℝ → ℝ`. -/
theorem isMaxOn_comp_min'_iff {X κ : Type*} [Nonempty κ] [Fintype κ] {φ : ℝ → ℝ}
    (hφ : StrictMono φ) (f : X → κ → ℝ) (S : Set X) (x₀ : X) :
    IsMaxOn (fun x ↦ ((Finset.univ : Finset κ).image (fun k ↦ φ (f x k))).min'
        ((Finset.univ_nonempty (α := κ)).image _)) S x₀ ↔
      IsMaxOn (fun x ↦ ((Finset.univ : Finset κ).image (f x)).min'
        ((Finset.univ_nonempty (α := κ)).image _)) S x₀ := by
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal]
  refine forall₂_congr fun x _ ↦ ?_
  rw [min'_comp_strictMono hφ (f x), min'_comp_strictMono hφ (f x₀)]
  exact hφ.le_iff_le

end TighteningAndMaxMin

/-! ### 3. Fractional Epigraph Reformulation and Antitone Bisection -/

section EpigraphAndBisection

/-- Fractional epigraph equivalence: for `∀ k, 0 < D k` and `0 < ζ`,
`ζ ≤ min_k (N k / D k) ↔ ∀ k, D k - ζ⁻¹ * N k ≤ 0`. -/
theorem epigraph_div_le_iff {κ : Type*} [Nonempty κ] [Fintype κ] {N D : κ → ℝ}
    (hD : ∀ k, 0 < D k) {ζ : ℝ} (hζ : 0 < ζ) :
    ζ ≤ ((Finset.univ : Finset κ).image (fun k ↦ N k / D k)).min'
        ((Finset.univ_nonempty (α := κ)).image _) ↔
      ∀ k, D k - ζ⁻¹ * N k ≤ 0 := by
  rw [Finset.le_min'_iff]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]
  refine forall_congr' fun k ↦ ?_
  have hDk : 0 < D k := hD k
  rw [le_div_iff₀ hDk, sub_nonpos]
  constructor
  · intro h
    calc D k = ζ⁻¹ * (ζ * D k) := by field_simp [hζ.ne']
      _ ≤ ζ⁻¹ * N k := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hζ.le)
  · intro h
    calc ζ * D k ≤ ζ * (ζ⁻¹ * N k) := mul_le_mul_of_nonneg_left h hζ.le
      _ = N k := by field_simp [hζ.ne']

/-- Antitonicity of the fractional epigraph feasibility system in `ζ > 0` when `∀ k, 0 ≤ N k`. -/
theorem epigraph_feasible_antitone {κ : Type*} {N D : κ → ℝ} (hN : ∀ k, 0 ≤ N k)
    {ζ₁ ζ₂ : ℝ} (hζ₁ : 0 < ζ₁) (hζ : ζ₁ ≤ ζ₂) :
    (∀ k, D k - ζ₂⁻¹ * N k ≤ 0) → (∀ k, D k - ζ₁⁻¹ * N k ≤ 0) := by
  intro h2 k
  have hinv : ζ₂⁻¹ ≤ ζ₁⁻¹ := inv_anti₀ hζ₁ hζ
  have hmul : ζ₂⁻¹ * N k ≤ ζ₁⁻¹ * N k := mul_le_mul_of_nonneg_right hinv (hN k)
  linarith [h2 k]

/-- `AntitoneOn` form of `PaperLib.Optimization.epigraph_feasible_antitone` on `[lo, hi]` when
`0 < lo`. -/
theorem epigraph_feasible_antitoneOn {κ : Type*} {N D : κ → ℝ} (hN : ∀ k, 0 ≤ N k)
    {lo hi : ℝ} (hlo : 0 < lo) :
    AntitoneOn (fun ζ : ℝ ↦ ∀ k, D k - ζ⁻¹ * N k ≤ 0) (Set.Icc lo hi) :=
  fun _ h1 _ _ h12 ↦ epigraph_feasible_antitone hN (lt_of_lt_of_le hlo h1.1) h12

/-- One step of predicate bisection on `[lo, hi]`: evaluates `P` at `mid = (lo + hi) / 2` and
returns `(mid, hi)` if `P mid` holds, or `(lo, mid)` otherwise. -/
@[expose] noncomputable def bisectStep (P : ℝ → Prop) [DecidablePred P] (lo hi : ℝ) : ℝ × ℝ :=
  let mid := (lo + hi) / 2
  if P mid then (mid, hi) else (lo, mid)

/-- Definitional unfolding of `PaperLib.Optimization.bisectStep`. -/
theorem bisectStep_def (P : ℝ → Prop) [DecidablePred P] (lo hi : ℝ) :
    bisectStep P lo hi =
      let mid := (lo + hi) / 2
      if P mid then (mid, hi) else (lo, mid) := rfl

/-- Iterated `n`-step predicate bisection starting from `(lo, hi)`. -/
@[expose] noncomputable def bisectRun (P : ℝ → Prop) [DecidablePred P] (n : ℕ) (lo hi : ℝ) :
    ℝ × ℝ :=
  (fun p : ℝ × ℝ ↦ bisectStep P p.1 p.2)^[n] (lo, hi)

/-- Definitional unfolding of `PaperLib.Optimization.bisectRun`. -/
theorem bisectRun_def (P : ℝ → Prop) [DecidablePred P] (n : ℕ) (lo hi : ℝ) :
    bisectRun P n lo hi = (fun p : ℝ × ℝ ↦ bisectStep P p.1 p.2)^[n] (lo, hi) := rfl

/-- Base case `n = 0` of `PaperLib.Optimization.bisectRun`. -/
@[simp, grind =]
theorem bisectRun_zero (P : ℝ → Prop) [DecidablePred P] (lo hi : ℝ) :
    bisectRun P 0 lo hi = (lo, hi) := rfl

/-- Step-last recurrence for `PaperLib.Optimization.bisectRun`. -/
@[simp, grind =]
theorem bisectRun_succ (P : ℝ → Prop) [DecidablePred P] (n : ℕ) (lo hi : ℝ) :
    bisectRun P (n + 1) lo hi =
      let p := bisectRun P n lo hi
      bisectStep P p.1 p.2 :=
  Function.iterate_succ_apply' (fun p : ℝ × ℝ ↦ bisectStep P p.1 p.2) n (lo, hi)

/-- Step-first recurrence for `PaperLib.Optimization.bisectRun`. -/
theorem bisectRun_succ' (P : ℝ → Prop) [DecidablePred P] (n : ℕ) (lo hi : ℝ) :
    bisectRun P (n + 1) lo hi =
      let next := bisectStep P lo hi
      bisectRun P n next.1 next.2 :=
  Function.iterate_succ_apply (fun p : ℝ × ℝ ↦ bisectStep P p.1 p.2) n (lo, hi)

/-- Exact width halving for one step of `PaperLib.Optimization.bisectStep`. -/
theorem bisectStep_width (P : ℝ → Prop) [DecidablePred P] (lo hi : ℝ) :
    (bisectStep P lo hi).2 - (bisectStep P lo hi).1 = (hi - lo) / 2 := by
  rw [bisectStep_def]
  dsimp only
  split_ifs <;> ring

/-- Exact geometric width halving `(bisectRun P n lo hi).2 - (bisectRun P n lo hi).1 =
(hi - lo) / 2 ^ n` after `n` bisection steps. -/
theorem bisectRun_width (P : ℝ → Prop) [DecidablePred P] (n : ℕ) (lo hi : ℝ) :
    (bisectRun P n lo hi).2 - (bisectRun P n lo hi).1 = (hi - lo) / 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [bisectRun_succ]
    dsimp only
    rw [bisectStep_width, ih, div_div, pow_succ]

/-- One-step bracket invariant preservation: if `P lo` and `¬ P hi`, then
`P (bisectStep P lo hi).1` and `¬ P (bisectStep P lo hi).2`. -/
theorem bisectStep_invariant (P : ℝ → Prop) [DecidablePred P] {lo hi : ℝ}
    (hlo : P lo) (hhi : ¬ P hi) :
    P (bisectStep P lo hi).1 ∧ ¬ P (bisectStep P lo hi).2 := by
  rw [bisectStep_def]
  dsimp only
  split_ifs with hmid
  · exact ⟨hmid, hhi⟩
  · exact ⟨hlo, hmid⟩

/-- Multi-step bracket invariant preservation: if `P lo` and `¬ P hi`, then for every `n : ℕ`,
`P (bisectRun P n lo hi).1` and `¬ P (bisectRun P n lo hi).2`. -/
theorem bisectRun_invariant (P : ℝ → Prop) [DecidablePred P] {lo hi : ℝ}
    (hlo : P lo) (hhi : ¬ P hi) (n : ℕ) :
    P (bisectRun P n lo hi).1 ∧ ¬ P (bisectRun P n lo hi).2 := by
  induction n with
  | zero => exact ⟨hlo, hhi⟩
  | succ n ih =>
    rw [bisectRun_succ]
    exact bisectStep_invariant P ih.1 ih.2

private lemma lt_of_antitone_pos_neg {P : ℝ → Prop} (hP : Antitone P) {a b : ℝ}
    (ha : P a) (hb : ¬ P b) : a < b := by
  by_contra hle
  push Not at hle
  exact hb (hP hle ha)

/-- One-step invariant and strict order preservation when `P` is antitone, `P lo`, and `¬ P hi`. -/
theorem bisectStep_antitone_invariant {P : ℝ → Prop} [DecidablePred P] (hP : Antitone P)
    {lo hi : ℝ} (hlo : P lo) (hhi : ¬ P hi) :
    P (bisectStep P lo hi).1 ∧ ¬ P (bisectStep P lo hi).2 ∧
      (bisectStep P lo hi).1 < (bisectStep P lo hi).2 := by
  obtain ⟨h1, h2⟩ := bisectStep_invariant P hlo hhi
  exact ⟨h1, h2, lt_of_antitone_pos_neg hP h1 h2⟩

/-- Multi-step invariant, strict ordering, and nestedness when `P` is antitone, `P lo`, and
`¬ P hi`. -/
theorem bisectRun_antitone_invariant {P : ℝ → Prop} [DecidablePred P] (hP : Antitone P)
    {lo hi : ℝ} (hlo : P lo) (hhi : ¬ P hi) (n : ℕ) :
    P (bisectRun P n lo hi).1 ∧ ¬ P (bisectRun P n lo hi).2 ∧
      (bisectRun P n lo hi).1 < (bisectRun P n lo hi).2 := by
  obtain ⟨h1, h2⟩ := bisectRun_invariant P hlo hhi n
  exact ⟨h1, h2, lt_of_antitone_pos_neg hP h1 h2⟩

/-- Monotonicity of the lower bisection endpoint sequence when `P` is antitone, `P lo`, and
`¬ P hi`. -/
theorem bisectRun_left_mono {P : ℝ → Prop} [DecidablePred P] (hP : Antitone P)
    {lo hi : ℝ} (hlo : P lo) (hhi : ¬ P hi) :
    Monotone fun n ↦ (bisectRun P n lo hi).1 := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have hlt := (bisectRun_antitone_invariant hP hlo hhi n).2.2
  rw [bisectRun_succ, bisectStep_def]
  dsimp only
  split_ifs
  · linarith
  · exact le_rfl

/-- Antitonicity of the upper bisection endpoint sequence when `P` is antitone, `P lo`, and
`¬ P hi`. -/
theorem bisectRun_right_anti {P : ℝ → Prop} [DecidablePred P] (hP : Antitone P)
    {lo hi : ℝ} (hlo : P lo) (hhi : ¬ P hi) :
    Antitone fun n ↦ (bisectRun P n lo hi).2 := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hlt := (bisectRun_antitone_invariant hP hlo hhi n).2.2
  rw [bisectRun_succ, bisectStep_def]
  dsimp only
  split_ifs
  · exact le_rfl
  · linarith

/-- Nested containment of every bisection bracket `[lo_n, hi_n]` inside `[lo, hi]`. -/
theorem bisectRun_Icc_subset {P : ℝ → Prop} [DecidablePred P] (hP : Antitone P)
    {lo hi : ℝ} (hlo : P lo) (hhi : ¬ P hi) (n : ℕ) :
    Set.Icc (bisectRun P n lo hi).1 (bisectRun P n lo hi).2 ⊆ Set.Icc lo hi :=
  Set.Icc_subset_Icc (bisectRun_left_mono hP hlo hhi (Nat.zero_le n))
    (bisectRun_right_anti hP hlo hhi (Nat.zero_le n))

private lemma bisectRun_bounds_of_le {P : ℝ → Prop} [DecidablePred P]
    {lo hi : ℝ} (hle : lo ≤ hi) (n : ℕ) :
    lo ≤ (bisectRun P n lo hi).1 ∧ (bisectRun P n lo hi).1 ≤ (bisectRun P n lo hi).2 ∧
      (bisectRun P n lo hi).2 ≤ hi := by
  induction n with
  | zero => exact ⟨le_rfl, hle, le_rfl⟩
  | succ n ih =>
    rw [bisectRun_succ, bisectStep_def]
    dsimp only
    split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> linarith [ih.1, ih.2.1, ih.2.2]

/-- Threshold localization on `[lo, hi]`: if `lo ≤ hi`, `P lo`, `¬ P hi`, `P z` holds for all
`z ∈ [lo, hi]` with `z < ζstar`, and `¬ P z` holds for all `z ∈ [lo, hi]` with `ζstar < z`,
then `ζstar` remains inside `[(bisectRun P n lo hi).1, (bisectRun P n lo hi).2]` for all `n`. -/
theorem bisectRun_mem_Icc_of_threshold {P : ℝ → Prop} [DecidablePred P]
    {lo hi ζstar : ℝ} (hle_lohi : lo ≤ hi) (hlo : P lo) (hhi : ¬ P hi)
    (hle : ∀ z ∈ Set.Icc lo hi, z < ζstar → P z)
    (hgt : ∀ z ∈ Set.Icc lo hi, ζstar < z → ¬ P z) (n : ℕ) :
    ζstar ∈ Set.Icc (bisectRun P n lo hi).1 (bisectRun P n lo hi).2 := by
  obtain ⟨h1, h2⟩ := bisectRun_invariant P hlo hhi n
  obtain ⟨hb1, hb12, hb2⟩ := bisectRun_bounds_of_le (P := P) hle_lohi n
  have hmem1 : (bisectRun P n lo hi).1 ∈ Set.Icc lo hi := ⟨hb1, hb12.trans hb2⟩
  have hmem2 : (bisectRun P n lo hi).2 ∈ Set.Icc lo hi := ⟨hb1.trans hb12, hb2⟩
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    exact hgt _ hmem1 hlt h1
  · by_contra hlt
    push Not at hlt
    exact h2 (hle _ hmem2 hlt)

/-- Quantitative error bound for predicate bisection around a threshold `ζstar`. -/
theorem bisectRun_abs_sub_le {P : ℝ → Prop} [DecidablePred P]
    {lo hi ζstar : ℝ} (hle_lohi : lo ≤ hi) (hlo : P lo) (hhi : ¬ P hi)
    (hle : ∀ z ∈ Set.Icc lo hi, z < ζstar → P z)
    (hgt : ∀ z ∈ Set.Icc lo hi, ζstar < z → ¬ P z) (n : ℕ) :
    |(bisectRun P n lo hi).1 - ζstar| ≤ (hi - lo) / 2 ^ n ∧
      |(bisectRun P n lo hi).2 - ζstar| ≤ (hi - lo) / 2 ^ n := by
  have hmem := bisectRun_mem_Icc_of_threshold hle_lohi hlo hhi hle hgt n
  have hwid := bisectRun_width P n lo hi
  constructor <;> rw [abs_le] <;> constructor <;> linarith [hmem.1, hmem.2, hwid]

/-- Asymptotic convergence of the bisection bracket width `(hi - lo) / 2 ^ n` to `0`. -/
theorem tendsto_bisectRun_width (P : ℝ → Prop) [DecidablePred P] (lo hi : ℝ) :
    Tendsto (fun n ↦ (bisectRun P n lo hi).2 - (bisectRun P n lo hi).1) atTop (𝓝 0) := by
  have hrew : (fun n ↦ (bisectRun P n lo hi).2 - (bisectRun P n lo hi).1) =
      fun n ↦ (hi - lo) * (2⁻¹ : ℝ) ^ n := by
    ext n
    rw [bisectRun_width, div_eq_mul_inv, inv_pow]
  rw [hrew]
  have hpow : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using hpow.const_mul (hi - lo)

/-- Finite termination of predicate bisection under any tolerance `ε > 0`. -/
theorem bisectRun_exists_width_lt (P : ℝ → Prop) [DecidablePred P] (lo hi : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (bisectRun P n lo hi).2 - (bisectRun P n lo hi).1 < ε :=
  Filter.eventually_atTop.mp ((tendsto_bisectRun_width P lo hi).eventually (gt_mem_nhds hε))

end EpigraphAndBisection

/-! ### 4. Concrete Two-Coordinate Witnesses and Sharpness -/

section Witnesses

/-- Concrete `Fin 2` witness for `diagRayleighOptVal`, `diagRayleighOptimizer`, and
`diagRayleighUnitOptimizer`: with `c = ![3, 4]` and `b = ![1, 4]`, the optimal Rayleigh value is
`13`, attained at both `![3, 1]` and the unit-box vector `(1 / √10) • ![3, 1]`. -/
private theorem exists_fin_two_diagRayleigh_witness :
    ∃ (c b : Fin 2 → ℝ),
      (∀ i, 0 ≤ c i) ∧ (∀ i, 0 < b i) ∧
      diagRayleighOptVal c b = 13 ∧
      diagRayleighQuotient c b (diagRayleighOptimizer c b) = 13 ∧
      (∀ i, diagRayleighUnitOptimizer c b i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ i, diagRayleighUnitOptimizer c b i ^ 2 = 1 ∧
      diagRayleighQuotient c b (diagRayleighUnitOptimizer c b) = 13 := by
  have hb : ∀ i : Fin 2, 0 ≤ (![1, 4] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hbc : ∀ i : Fin 2, (![1, 4] : Fin 2 → ℝ) i = 0 → (![3, 4] : Fin 2 → ℝ) i = 0 :=
    fun i hi ↦ by fin_cases i <;> norm_num at hi
  have hopt_val : diagRayleighOptVal (![3, 4] : Fin 2 → ℝ) ![1, 4] = 13 := by
    rw [diagRayleighOptVal_def, Fin.sum_univ_two]
    norm_num
  have hopt_pos : 0 < diagRayleighOptVal (![3, 4] : Fin 2 → ℝ) ![1, 4] := by linarith
  refine ⟨![3, 4], ![1, 4], fun i ↦ ?_, fun i ↦ ?_, hopt_val, ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> norm_num
  · fin_cases i <;> norm_num
  · rw [diagRayleighQuotient_optimizer hb hbc hopt_pos, hopt_val]
  · exact diagRayleighUnitOptimizer_mem_unitBox
      (fun i ↦ by fin_cases i <;> norm_num) hb
  · exact sum_diagRayleighUnitOptimizer_sq hb hopt_pos
  · rw [diagRayleighQuotient_unitOptimizer hb hbc hopt_pos, hopt_val]

/-- Concrete `Fin 2` active-subset witness with degenerate second coordinate `b 1 = 0`, `c 1 = 0`,
and active set `{0}`: optimal Rayleigh value `9` attained at `![3 / 2, 0]`. -/
private theorem exists_fin_two_diagRayleigh_active_witness :
    ∃ (c b : Fin 2 → ℝ) (A : Finset (Fin 2)),
      (∀ i ∉ A, c i = 0) ∧ (∀ i ∉ A, b i = 0) ∧ (∀ i ∈ A, 0 < b i) ∧
      (∀ x : Fin 2 → ℝ, diagRayleighQuotient c b x ≤ 9) ∧
      diagRayleighQuotient c b (diagRayleighOptimizer c b) = 9 := by
  refine ⟨![6, 0], ![4, 0], {0}, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun x ↦ ?_, ?_⟩
  · fin_cases i
    · exact False.elim (hi (Finset.mem_singleton_self 0))
    · rfl
  · fin_cases i
    · exact False.elim (hi (Finset.mem_singleton_self 0))
    · rfl
  · rw [Finset.mem_singleton.mp hi]
    norm_num
  · have hle := diagRayleighQuotient_active_le (c := ![6, 0]) (b := ![4, 0]) {0}
      (fun i hi ↦ by fin_cases i <;> simp_all)
      (fun i hi ↦ by fin_cases i <;> simp_all)
      (fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; norm_num) x
    simpa using hle.trans (by norm_num)
  · have heq := diagRayleighQuotient_active_optimizer (c := ![6, 0]) (b := ![4, 0]) {0}
      (fun i hi ↦ by fin_cases i <;> simp_all)
      (fun i hi ↦ by fin_cases i <;> simp_all)
      (fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; norm_num)
    simpa using heq.trans (by norm_num)

/-- Concrete `Fin 2` witness combining `epigraph_div_le_iff`, `epigraph_feasible_antitone`, and
`bisectRun` on `N = ![1, 2]`, `D = ![1, 1]` with threshold `ζ⋆ = 1`. -/
private theorem exists_fin_two_bisectRun_witness :
    ∃ (N D : Fin 2 → ℝ),
      (∀ k, 0 ≤ N k) ∧ (∀ k, 0 < D k) ∧
      ((Finset.univ : Finset (Fin 2)).image (fun k ↦ N k / D k)).min'
        ((Finset.univ_nonempty (α := Fin 2)).image _) = 1 ∧
      let P : ℝ → Prop := fun ζ ↦ ∀ k, D k - ζ⁻¹ * N k ≤ 0
      P (1 / 2) ∧ ¬ P 2 ∧
      (1 : ℝ) ∈ Set.Icc (bisectRun P 2 (1 / 2) 2).1 (bisectRun P 2 (1 / 2) 2).2 ∧
      (bisectRun P 2 (1 / 2) 2).2 - (bisectRun P 2 (1 / 2) 2).1 = 3 / 8 := by
  classical
  refine ⟨![1, 2], ![1, 1], fun k ↦ ?_, fun k ↦ ?_, ?_, ?_⟩
  · fin_cases k <;> norm_num
  · fin_cases k <;> norm_num
  · apply le_antisymm
    · exact Finset.min'_le _ (1 : ℝ) (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by norm_num⟩)
    · rw [Finset.le_min'_iff]
      intro y hy
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
      fin_cases k <;> norm_num
  · dsimp only
    have hlo : ∀ k : Fin 2, (![1, 1] : Fin 2 → ℝ) k - (1 / 2 : ℝ)⁻¹ * (![1, 2] : Fin 2 → ℝ) k ≤ 0 :=
      fun k ↦ by fin_cases k <;> norm_num
    have hhi : ¬ ∀ k : Fin 2, (![1, 1] : Fin 2 → ℝ) k - (2 : ℝ)⁻¹ * (![1, 2] : Fin 2 → ℝ) k ≤ 0 :=
      fun h ↦ by have h0 := h 0; norm_num at h0
    have hle : ∀ z ∈ Set.Icc (1 / 2 : ℝ) 2, z < 1 →
        ∀ k : Fin 2, (![1, 1] : Fin 2 → ℝ) k - z⁻¹ * (![1, 2] : Fin 2 → ℝ) k ≤ 0 := by
      intro z hz_mem hz k
      have hz_pos : 0 < z := lt_of_lt_of_le (by norm_num) hz_mem.1
      have h1 : (1 : ℝ) ≤ z⁻¹ := (one_le_inv₀ hz_pos).mpr hz.le
      fin_cases k
      · change 1 - z⁻¹ * 1 ≤ 0
        linarith
      · change 1 - z⁻¹ * 2 ≤ 0
        linarith
    have hgt : ∀ z ∈ Set.Icc (1 / 2 : ℝ) 2, 1 < z →
        ¬ ∀ k : Fin 2, (![1, 1] : Fin 2 → ℝ) k - z⁻¹ * (![1, 2] : Fin 2 → ℝ) k ≤ 0 := by
      intro z _ hz h
      have h0 := h 0
      change 1 - z⁻¹ * 1 ≤ 0 at h0
      have hlt : z⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz
      linarith
    refine ⟨hlo, hhi, bisectRun_mem_Icc_of_threshold (by norm_num) hlo hhi hle hgt 2, ?_⟩
    rw [bisectRun_width]
    norm_num

/-- Sharpness counterexample for `epigraph_feasible_antitone`: without `∀ k, 0 ≤ N k`,
epigraph feasibility at `ζ₂ = 2` need not imply feasibility at `ζ₁ = 1`. -/
private theorem exists_epigraph_nonneg_sharpness_witness :
    ∃ (N D : Fin 1 → ℝ) (ζ₁ ζ₂ : ℝ),
      0 < ζ₁ ∧ ζ₁ ≤ ζ₂ ∧
      (∀ k, D k - ζ₂⁻¹ * N k ≤ 0) ∧
      ¬ (∀ k, D k - ζ₁⁻¹ * N k ≤ 0) := by
  refine ⟨![-1], ![-3 / 4], 1, 2, zero_lt_one, by norm_num, fun k ↦ ?_, fun h ↦ ?_⟩
  · fin_cases k
    norm_num
  · have h0 := h 0
    norm_num at h0

end Witnesses

end PaperLib.Optimization
