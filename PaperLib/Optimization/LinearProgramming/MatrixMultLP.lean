/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.RealRAM.TimeComplexity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Mul

import PaperLib.Computability.Complexity.RealRAM.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Box-Constrained Linear Programming and Two-Bank Real-RAM Encodings

This module formalizes box-constrained linear programming (`BoxLP`), its canonical two-bank
Real-RAM memory encoding (`encodeBoxLP`) and vector output decoding (`decodeVector`), compactness
and optimal-value attainment under standard Lean axioms, finite-index transport (`transportBoxLP`),
an unconditional linear-time Real-RAM solver (`zeroBaseProg`) for instances with $b \le 0$ and
$c \ge 0$, and sharpness obstructions for feasibility, approximate-feasibility objective shift, and
dimension dependence. All declarations in this module are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Optimization.LinearProgramming.BoxLP`,
  `PaperLib.Optimization.LinearProgramming.BoxLP.ambientDim`,
  `PaperLib.Optimization.LinearProgramming.BoxLP.feasibleSet`,
  `PaperLib.Optimization.LinearProgramming.BoxLP.approxFeasibleSet`,
  `PaperLib.Optimization.LinearProgramming.BoxLP.IsAdmissible`,
  `PaperLib.Optimization.LinearProgramming.BoxLP.optVal`: box-constrained linear programs,
  feasibility and $\delta$-approximate feasibility, admissibility, and optimal value.
- `PaperLib.Optimization.LinearProgramming.encodeBoxLP`,
  `PaperLib.Optimization.LinearProgramming.decodeVector`: canonical two-bank Real-RAM memory
  encoding and $n$-dimensional real output vector decoding.
- `PaperLib.Optimization.LinearProgramming.AdmissibleLPInstance`,
  `PaperLib.Optimization.LinearProgramming.encodeAdmissibleLP`,
  `PaperLib.Optimization.LinearProgramming.vectorOutputSpec`,
  `PaperLib.Optimization.LinearProgramming.lpStepBudget`,
  `PaperLib.Optimization.LinearProgramming.transportBoxLP`,
  `PaperLib.Optimization.LinearProgramming.zeroBaseProg`,
  `PaperLib.Optimization.LinearProgramming.idBoxLP`.

## Main results

- `PaperLib.Optimization.LinearProgramming.BoxLP.isCompact_feasibleSet`,
  `PaperLib.Optimization.LinearProgramming.BoxLP.exists_isMinOn_optVal`,
  `PaperLib.Optimization.LinearProgramming.BoxLP.IsAdmissible.complexity_pos_bounds`:
  compactness, objective bounds, attainment of $\mathrm{OPT}$, and parameter lower bounds.
- `PaperLib.Optimization.LinearProgramming.eq_of_encodeBoxLP_eq`: injectivity of the canonical
  two-bank LP encoding on instances with $m, n \ge 1$.
- `PaperLib.Optimization.LinearProgramming.transportBoxLP_ambientDim`,
  `PaperLib.Optimization.LinearProgramming.transportBoxLP_optVal`: index-transport identities
  over arbitrary finite types.
- `PaperLib.Optimization.LinearProgramming.zeroBaseProg_correct`: unconditional $O(n)$-step
  Real-RAM solver for $b \le 0$, $c \ge 0$ proved under standard Lean axioms.
- `PaperLib.Optimization.LinearProgramming.idBoxLP_steps_lower_bound`,
  `PaperLib.Optimization.LinearProgramming.not_exists_dimension_independent_boxLP_solver`:
  dimension-dependence lower bound and impossibility of dimension-independent solvers under
  standard Lean axioms.

## References

- A. Schrijver, *Theory of Linear and Integer Programming*, John Wiley & Sons, 1986,
  ISBN 978-0-471-90854-8 (MR0874114, Zbl 0665.90063).
- S. J. Wright, *Primal-Dual Interior-Point Methods*, SIAM, 1997,
  doi:10.1137/1.9781611971453.
- Y. T. Lee and A. Sidford, "Path Finding Methods for Linear Programming: Solving Linear Programs
  in $\widetilde{O}(\sqrt{\mathrm{rank}})$ Iterations and Faster Algorithms for Maximum Flow",
  *Proc. 55th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2014)*, pp. 424--433,
  doi:10.1109/FOCS.2014.52.
- F. P. Preparata and M. I. Shamos, *Computational Geometry: An Introduction*, Springer-Verlag,
  New York, 1985, doi:10.1007/978-1-4612-1098-6.
- M. de Berg, O. Cheong, M. van Kreveld, and M. Overmars, *Computational Geometry: Algorithms and
  Applications*, Springer-Verlag, Berlin, 2008, doi:10.1007/978-3-540-77974-2.
-/

public section

namespace PaperLib.Optimization.LinearProgramming

open PaperLib.Computability
open scoped Matrix

/-! ### Section 1: Box-Constrained Linear Programs and Compactness -/

section BoxLPDefs

/-- A box-constrained linear program
$\min \{c^\top x \mid A x \ge b,\; 0 \le x \le R \cdot \mathbf{1}\}$
with $m$ constraints, $n$ variables, constraint matrix $A \in \mathbb{R}^{m \times n}$,
right-hand side $b \in \mathbb{R}^m$, objective vector $c \in \mathbb{R}^n$, and box bound
$R \in \mathbb{R}$. -/
@[ext]
structure BoxLP : Type where
  /-- Number of inequality constraints. -/
  m : ℕ
  /-- Number of decision variables. -/
  n : ℕ
  /-- Constraint matrix $A \in \mathbb{R}^{m \times n}$. -/
  A : Matrix (Fin m) (Fin n) ℝ
  /-- Right-hand side vector $b \in \mathbb{R}^m$. -/
  b : Fin m → ℝ
  /-- Objective cost vector $c \in \mathbb{R}^n$. -/
  c : Fin n → ℝ
  /-- Box upper bound $R \in \mathbb{R}$. -/
  R : ℝ

noncomputable instance : Inhabited BoxLP :=
  ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

namespace BoxLP

/-- Ambient dimension parameter $d(L) := \max(m, \max(n, 2))$. -/
def ambientDim (L : BoxLP) : ℕ :=
  max L.m (max L.n 2)

/-- Every box-constrained LP has ambient dimension at least `2`. -/
lemma two_le_ambientDim (L : BoxLP) : 2 ≤ L.ambientDim := by
  dsimp only [ambientDim]
  exact le_trans (le_max_right L.n 2) (le_max_right L.m (max L.n 2))

/-- The number of constraints is at most `ambientDim`. -/
lemma m_le_ambientDim (L : BoxLP) : L.m ≤ L.ambientDim := by
  dsimp only [ambientDim]
  exact le_max_left L.m (max L.n 2)

/-- The number of variables is at most `ambientDim`. -/
lemma n_le_ambientDim (L : BoxLP) : L.n ≤ L.ambientDim := by
  dsimp only [ambientDim]
  exact le_trans (le_max_left L.n 2) (le_max_right L.m (max L.n 2))

/-- Exact feasible set
$\{x \in \mathbb{R}^n \mid 0 \le x \le R \cdot \mathbf{1} \land A x \ge b\}$. -/
def feasibleSet (L : BoxLP) : Set (Fin L.n → ℝ) :=
  {x | (∀ j : Fin L.n, 0 ≤ x j ∧ x j ≤ L.R) ∧ ∀ i : Fin L.m, L.b i ≤ (L.A *ᵥ x) i}

/-- Membership characterization for `BoxLP.feasibleSet`. -/
lemma mem_feasibleSet_iff (L : BoxLP) (x : Fin L.n → ℝ) :
    x ∈ L.feasibleSet ↔
      (∀ j : Fin L.n, 0 ≤ x j ∧ x j ≤ L.R) ∧ ∀ i : Fin L.m, L.b i ≤ (L.A *ᵥ x) i :=
  Iff.rfl

/-- $\delta$-approximate feasible set
$\{x \in \mathbb{R}^n \mid 0 \le x \le R \cdot \mathbf{1} \land
A x \ge b - \delta \cdot \mathbf{1}\}$. -/
def approxFeasibleSet (L : BoxLP) (δ : ℝ) : Set (Fin L.n → ℝ) :=
  {x | (∀ j : Fin L.n, 0 ≤ x j ∧ x j ≤ L.R) ∧ ∀ i : Fin L.m, L.b i - δ ≤ (L.A *ᵥ x) i}

/-- Membership characterization for `BoxLP.approxFeasibleSet`. -/
lemma mem_approxFeasibleSet_iff (L : BoxLP) (δ : ℝ) (x : Fin L.n → ℝ) :
    x ∈ L.approxFeasibleSet δ ↔
      (∀ j : Fin L.n, 0 ≤ x j ∧ x j ≤ L.R) ∧ ∀ i : Fin L.m, L.b i - δ ≤ (L.A *ᵥ x) i :=
  Iff.rfl

/-- Admissibility predicate: $m \ge 1$, $n \ge 1$, $R \ge 2$, and $|A_{ij}|, |b_i|, |c_j| \le R$. -/
def IsAdmissible (L : BoxLP) : Prop :=
  1 ≤ L.m ∧ 1 ≤ L.n ∧ 2 ≤ L.R ∧
    (∀ i j, |L.A i j| ≤ L.R) ∧ (∀ i, |L.b i| ≤ L.R) ∧ (∀ j, |L.c j| ≤ L.R)

/-- Characterization of `BoxLP.IsAdmissible`. -/
lemma isAdmissible_iff (L : BoxLP) :
    L.IsAdmissible ↔
      1 ≤ L.m ∧ 1 ≤ L.n ∧ 2 ≤ L.R ∧
        (∀ i j, |L.A i j| ≤ L.R) ∧ (∀ i, |L.b i| ≤ L.R) ∧ (∀ j, |L.c j| ≤ L.R) :=
  Iff.rfl

/-- Optimal objective value $\mathrm{OPT}(L) := \inf \{c^\top x \mid x \in \mathcal{F}(L)\}$.
Uses `Real.sInf` (totalizing to `0` when `feasibleSet` is empty). -/
noncomputable def optVal (L : BoxLP) : ℝ :=
  sInf ((fun x : Fin L.n → ℝ ↦ L.c ⬝ᵥ x) '' L.feasibleSet)

/-- For $\delta \ge 0$, every exact feasible point is $\delta$-approximately feasible. -/
theorem feasibleSet_subset_approxFeasibleSet (L : BoxLP) {δ : ℝ} (hδ : 0 ≤ δ) :
    L.feasibleSet ⊆ L.approxFeasibleSet δ := by
  intro x hx
  rw [mem_feasibleSet_iff] at hx
  rw [mem_approxFeasibleSet_iff]
  refine ⟨hx.left, fun i ↦ ?_⟩
  linarith [hx.right i]

/-- If $n \ge 1$ and $R < 0$, the box $[0, R]^n$ is empty, so `feasibleSet` is empty. -/
theorem feasibleSet_eq_empty_of_neg (L : BoxLP) (hn : 1 ≤ L.n) (hR : L.R < 0) :
    L.feasibleSet = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  rw [mem_feasibleSet_iff] at hx
  obtain ⟨h0, hRle⟩ := hx.left ⟨0, hn⟩
  linarith

private lemma feasibleSet_eq_inter (L : BoxLP) :
    L.feasibleSet =
      Set.pi Set.univ (fun _ : Fin L.n ↦ Set.Icc (0 : ℝ) L.R) ∩
        ⋂ i : Fin L.m, {x : Fin L.n → ℝ | L.b i ≤ (L.A *ᵥ x) i} := by
  ext x
  simp only [feasibleSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
    Set.mem_Icc, true_implies, Set.mem_iInter]

/-- `BoxLP.feasibleSet` is compact in `Fin L.n → ℝ`. -/
theorem isCompact_feasibleSet (L : BoxLP) : IsCompact L.feasibleSet := by
  rw [feasibleSet_eq_inter]
  refine (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right ?_
  refine isClosed_iInter fun i ↦ ?_
  have hcont : Continuous (fun x : Fin L.n → ℝ ↦ (L.A *ᵥ x) i) := by
    simp_rw [Matrix.mulVec, dotProduct]
    fun_prop
  exact isClosed_le continuous_const hcont

/-- For any $x \in [0, R]^n$ with $|c_j| \le R$, $|c^\top x| \le n R^2$. -/
theorem abs_dotProduct_le_of_mem_box (L : BoxLP) (hc : ∀ j : Fin L.n, |L.c j| ≤ L.R)
    {x : Fin L.n → ℝ} (hx : ∀ j : Fin L.n, 0 ≤ x j ∧ x j ≤ L.R) :
    |L.c ⬝ᵥ x| ≤ (L.n : ℝ) * L.R ^ 2 := by
  calc
    |L.c ⬝ᵥ x| = |∑ j : Fin L.n, L.c j * x j| := rfl
    _ ≤ ∑ j : Fin L.n, |L.c j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin L.n, |L.c j| * |x j| := by
        refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ _j : Fin L.n, L.R ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hxabs : |x j| = x j := abs_of_nonneg (hx j).left
        have hcle : |L.c j| ≤ L.R := hc j
        have hxle : |x j| ≤ L.R := hxabs.symm ▸ (hx j).right
        have hnonneg : 0 ≤ |L.c j| := abs_nonneg _
        calc
          |L.c j| * |x j| ≤ L.R * |x j| := mul_le_mul_of_nonneg_right hcle (abs_nonneg _)
          _ ≤ L.R * L.R := mul_le_mul_of_nonneg_left hxle (le_trans hnonneg hcle)
          _ = L.R ^ 2 := (sq L.R).symm
    _ = (L.n : ℝ) * L.R ^ 2 := by simp

/-- When `feasibleSet` is nonempty, the objective image is nonempty and bounded below,
`optVal` is attained by some $x^* \in \mathcal{F}(L)$, and $\mathrm{OPT}(L) \le c^\top x$
for every $x \in \mathcal{F}(L)$. -/
theorem exists_isMinOn_optVal (L : BoxLP) (hne : L.feasibleSet.Nonempty) :
    BddBelow ((fun x : Fin L.n → ℝ ↦ L.c ⬝ᵥ x) '' L.feasibleSet) ∧
      (∃ xStar ∈ L.feasibleSet, L.c ⬝ᵥ xStar = L.optVal) ∧
      ∀ x ∈ L.feasibleSet, L.optVal ≤ L.c ⬝ᵥ x := by
  have hcont : Continuous (fun x : Fin L.n → ℝ ↦ L.c ⬝ᵥ x) := by
    simp_rw [dotProduct]
    fun_prop
  obtain ⟨xStar, hxStarMem, hxStarMin⟩ :=
    L.isCompact_feasibleSet.exists_isMinOn hne hcont.continuousOn
  have hle : ∀ x ∈ L.feasibleSet, L.c ⬝ᵥ xStar ≤ L.c ⬝ᵥ x := fun x hx ↦ hxStarMin hx
  have hbdd : BddBelow ((fun x : Fin L.n → ℝ ↦ L.c ⬝ᵥ x) '' L.feasibleSet) :=
    ⟨L.c ⬝ᵥ xStar, by rintro _ ⟨x, hx, rfl⟩; exact hle x hx⟩
  have hopt_eq : L.optVal = L.c ⬝ᵥ xStar := by
    dsimp only [optVal]
    apply le_antisymm
    · exact csInf_le hbdd ⟨xStar, hxStarMem, rfl⟩
    · exact le_csInf (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hle x hx)
  refine ⟨hbdd, ⟨xStar, hxStarMem, hopt_eq.symm⟩, fun x hx ↦ ?_⟩
  rw [hopt_eq]
  exact hle x hx

/-- Parameter lower bounds for admissible instances with $0 < \delta \le 1/2$. -/
theorem IsAdmissible.complexity_pos_bounds {L : BoxLP} (hAdm : L.IsAdmissible) {δ : ℝ}
    (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    2 ≤ L.ambientDim ∧
      4 ≤ L.R / δ ∧
      3 ≤ Real.logb 2 (L.R / δ) + 1 ∧
      1 < (L.ambientDim : ℝ) ^ (2.373 : ℝ) * (Real.logb 2 (L.R / δ) + 1) ^ 2 := by
  rw [isAdmissible_iff] at hAdm
  have hd2 : 2 ≤ L.ambientDim := L.two_le_ambientDim
  have hR2 : 2 ≤ L.R := hAdm.right.right.left
  have hinv : 2 ≤ δ⁻¹ := by
    have := one_div_le_one_div_of_le hδ0 hδhalf
    simpa [one_div] using this
  have hratio : 4 ≤ L.R / δ := by
    rw [div_eq_mul_inv]
    calc
      (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ L.R * δ⁻¹ := mul_le_mul hR2 hinv (by norm_num) (by linarith)
  have hlog4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]
    simp
  have hlog : 2 ≤ Real.logb 2 (L.R / δ) := by
    conv_lhs => rw [← hlog4]
    exact Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hratio
  have hlog1 : 3 ≤ Real.logb 2 (L.R / δ) + 1 := by linarith
  have hsq : 9 ≤ (Real.logb 2 (L.R / δ) + 1) ^ 2 := by nlinarith
  have hdReal : (2 : ℝ) ≤ L.ambientDim := by exact_mod_cast hd2
  have hpow : (4 : ℝ) ≤ (L.ambientDim : ℝ) ^ (2.373 : ℝ) := by
    have hpow2 : (4 : ℝ) ≤ (L.ambientDim : ℝ) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      nlinarith
    have hrpow : (L.ambientDim : ℝ) ^ (2 : ℝ) ≤ (L.ambientDim : ℝ) ^ (2.373 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    exact le_trans hpow2 hrpow
  have hprod : 36 ≤ (L.ambientDim : ℝ) ^ (2.373 : ℝ) * (Real.logb 2 (L.R / δ) + 1) ^ 2 := by
    nlinarith
  exact ⟨hd2, hratio, hlog1, by linarith⟩

end BoxLP

end BoxLPDefs

/-! ### Section 2: Two-Bank Real-RAM Memory Encoding and Output Decoding -/

section Encoding

/-- Canonical two-bank Real-RAM input encoding `E(L, δ) = (rmem₀, imem₀)` for a box-constrained
linear program `L` and accuracy `δ`:
- `imem₀ 0 = L.m`, `imem₀ 1 = L.n`, and `imem₀ k = 0` for `k ≥ 2`;
- `rmem₀ 0 = L.R`, `rmem₀ 1 = δ`, followed by `c`, `b`, and row-major `A`. -/
def encodeBoxLP (L : BoxLP) (δ : ℝ) : (ℕ → ℝ) × (ℕ → ℤ) :=
  let rmem₀ : ℕ → ℝ := fun k ↦
    if hk0 : k = 0 then L.R
    else if hk1 : k = 1 then δ
    else if h₂ : k < 2 + L.n then L.c ⟨k - 2, by omega⟩
    else if h₃ : k < 2 + L.n + L.m then L.b ⟨k - (2 + L.n), by omega⟩
    else if h₄ : 1 ≤ L.n ∧ k < 2 + L.n + L.m + L.m * L.n then
      let off := k - (2 + L.n + L.m)
      L.A ⟨off / L.n, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩
        ⟨off % L.n, Nat.mod_lt off (by omega)⟩
    else 0
  let imem₀ : ℕ → ℤ := fun k ↦
    if k = 0 then (L.m : ℤ)
    else if k = 1 then (L.n : ℤ)
    else 0
  (rmem₀, imem₀)

/-- Output vector decoding $D_n(s)_j := s.\mathrm{rmem}(j)$ for $j \in \mathrm{Fin}\, n$. -/
@[expose] def decodeVector (n : ℕ) (s : RealRAM.State) : Fin n → ℝ :=
  fun j ↦ s.rmem j.val

/-- Coordinate evaluation of `decodeVector`. -/
lemma decodeVector_apply (n : ℕ) (s : RealRAM.State) (j : Fin n) :
    decodeVector n s j = s.rmem j.val :=
  rfl

/-- Exact readback of constraint count `L.m` at `imem 0`. -/
@[simp]
lemma encodeBoxLP_imem_zero (L : BoxLP) (δ : ℝ) :
    (encodeBoxLP L δ).snd 0 = (L.m : ℤ) := by
  simp [encodeBoxLP]

/-- Exact readback of variable count `L.n` at `imem 1`. -/
@[simp]
lemma encodeBoxLP_imem_one (L : BoxLP) (δ : ℝ) :
    (encodeBoxLP L δ).snd 1 = (L.n : ℤ) := by
  simp [encodeBoxLP]

/-- Exact readback of box bound `L.R` at `rmem 0`. -/
@[simp]
lemma encodeBoxLP_rmem_zero (L : BoxLP) (δ : ℝ) :
    (encodeBoxLP L δ).fst 0 = L.R := by
  simp [encodeBoxLP]

/-- Exact readback of tolerance `δ` at `rmem 1`. -/
@[simp]
lemma encodeBoxLP_rmem_one (L : BoxLP) (δ : ℝ) :
    (encodeBoxLP L δ).fst 1 = δ := by
  simp [encodeBoxLP]

/-- Exact readback of objective entries `L.c j` at `rmem (2 + j)`. -/
lemma encodeBoxLP_rmem_c (L : BoxLP) (δ : ℝ) (j : Fin L.n) :
    (encodeBoxLP L δ).fst (2 + j.val) = L.c j := by
  have hj : j.val < L.n := j.isLt
  have hk1 : 2 + j.val ≠ 1 := by omega
  have hk2 : 2 + j.val < 2 + L.n := by omega
  simp [encodeBoxLP, hk1, hk2]

/-- Exact readback of right-hand side entries `L.b i` at `rmem (2 + L.n + i)`. -/
lemma encodeBoxLP_rmem_b (L : BoxLP) (δ : ℝ) (i : Fin L.m) :
    (encodeBoxLP L δ).fst (2 + L.n + i.val) = L.b i := by
  have hi : i.val < L.m := i.isLt
  have hk1 : 2 + L.n + i.val ≠ 1 := by omega
  have hk2 : ¬ (2 + L.n + i.val < 2 + L.n) := by omega
  have hk3 : 2 + L.n + i.val < 2 + L.n + L.m := by omega
  have hsub : 2 + L.n + i.val - (2 + L.n) = i.val := by omega
  simp [encodeBoxLP, hk1, hk2, hk3, hsub]

/-- Exact readback of matrix entries `L.A i j` at `rmem (2 + L.n + L.m + i * L.n + j)`
when `1 ≤ L.n`. -/
lemma encodeBoxLP_rmem_A (L : BoxLP) (δ : ℝ) (hn : 1 ≤ L.n) (i : Fin L.m) (j : Fin L.n) :
    (encodeBoxLP L δ).fst (2 + L.n + L.m + i.val * L.n + j.val) = L.A i j := by
  have hi : i.val < L.m := i.isLt
  have hj : j.val < L.n := j.isLt
  have hoff_lt : i.val * L.n + j.val < L.m * L.n := by
    calc
      i.val * L.n + j.val < i.val * L.n + L.n := Nat.add_lt_add_left hj _
      _ = (i.val + 1) * L.n := by ring
      _ ≤ L.m * L.n := Nat.mul_le_mul_right L.n hi
  set k := 2 + L.n + L.m + i.val * L.n + j.val
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by omega
  have hk2 : ¬ (k < 2 + L.n) := by omega
  have hk3 : ¬ (k < 2 + L.n + L.m) := by omega
  have hk4 : k < 2 + L.n + L.m + L.m * L.n := by omega
  have hoff : k - (2 + L.n + L.m) = j.val + L.n * i.val := by
    have : i.val * L.n = L.n * i.val := mul_comm _ _
    omega
  have hdiv : (k - (2 + L.n + L.m)) / L.n = i.val := by
    rw [hoff, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hj, zero_add]
  have hmod : (k - (2 + L.n + L.m)) % L.n = j.val := by
    rw [hoff, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  simp only [encodeBoxLP, hk0, hk1, hk2, hk3, dite_false]
  simp only [hn, hk4, and_self, dite_true]
  exact congrArg₂ L.A (Fin.ext hdiv) (Fin.ext hmod)

/-- Injectivity of `encodeBoxLP` across box-constrained LPs with `1 ≤ m, n`. -/
theorem eq_of_encodeBoxLP_eq {L₁ L₂ : BoxLP} {δ₁ δ₂ : ℝ}
    (_hm₁ : 1 ≤ L₁.m) (hn₁ : 1 ≤ L₁.n) (_hm₂ : 1 ≤ L₂.m) (_hn₂ : 1 ≤ L₂.n)
    (heq : encodeBoxLP L₁ δ₁ = encodeBoxLP L₂ δ₂) :
    L₁ = L₂ ∧ δ₁ = δ₂ := by
  have hrmem : (encodeBoxLP L₁ δ₁).fst = (encodeBoxLP L₂ δ₂).fst := congrArg Prod.fst heq
  have himem : (encodeBoxLP L₁ δ₁).snd = (encodeBoxLP L₂ δ₂).snd := congrArg Prod.snd heq
  have hm : L₁.m = L₂.m := by
    have h0 := congrFun himem 0
    simpa [encodeBoxLP_imem_zero] using h0
  have hn : L₁.n = L₂.n := by
    have h1 := congrFun himem 1
    simpa [encodeBoxLP_imem_one] using h1
  have hR : L₁.R = L₂.R := by
    have h0 := congrFun hrmem 0
    simpa [encodeBoxLP_rmem_zero] using h0
  have hδ : δ₁ = δ₂ := by
    have h1 := congrFun hrmem 1
    simpa [encodeBoxLP_rmem_one] using h1
  cases L₁ with | mk m₁ n₁ A₁ b₁ c₁ R₁ =>
  cases L₂ with | mk m₂ n₂ A₂ b₂ c₂ R₂ =>
  dsimp only at hm hn hR hn₁
  subst hm hn hR
  let L₁' : BoxLP := ⟨m₁, n₁, A₁, b₁, c₁, R₁⟩
  let L₂' : BoxLP := ⟨m₁, n₁, A₂, b₂, c₂, R₁⟩
  have hc : c₁ = c₂ := by
    funext j
    calc
      c₁ j = (encodeBoxLP L₁' δ₁).fst (2 + j.val) := (encodeBoxLP_rmem_c L₁' δ₁ j).symm
      _ = (encodeBoxLP L₂' δ₂).fst (2 + j.val) := congrFun hrmem (2 + j.val)
      _ = c₂ j := encodeBoxLP_rmem_c L₂' δ₂ j
  have hb : b₁ = b₂ := by
    funext i
    calc
      b₁ i = (encodeBoxLP L₁' δ₁).fst (2 + n₁ + i.val) := (encodeBoxLP_rmem_b L₁' δ₁ i).symm
      _ = (encodeBoxLP L₂' δ₂).fst (2 + n₁ + i.val) := congrFun hrmem (2 + n₁ + i.val)
      _ = b₂ i := encodeBoxLP_rmem_b L₂' δ₂ i
  have hA : A₁ = A₂ := by
    ext i j
    calc
      A₁ i j = (encodeBoxLP L₁' δ₁).fst (2 + n₁ + m₁ + i.val * n₁ + j.val) :=
        (encodeBoxLP_rmem_A L₁' δ₁ hn₁ i j).symm
      _ = (encodeBoxLP L₂' δ₂).fst (2 + n₁ + m₁ + i.val * n₁ + j.val) :=
        congrFun hrmem (2 + n₁ + m₁ + i.val * n₁ + j.val)
      _ = A₂ i j := encodeBoxLP_rmem_A L₂' δ₂ hn₁ i j
  subst hc hb hA
  exact ⟨rfl, hδ⟩

end Encoding

/-! ### Section 3: Time-Complexity Carriers and Finite-Index Transport -/

section CarriersAndTransport

/-- Bundled admissible, feasible box-constrained LP instance with accuracy $\delta \in (0, 1/2]$. -/
@[ext]
structure AdmissibleLPInstance : Type where
  /-- Underlying box-constrained linear program. -/
  lp : BoxLP
  /-- Accuracy tolerance parameter. -/
  delta : ℝ
  /-- Admissibility certificate for `lp`. -/
  admissible : lp.IsAdmissible
  /-- Nonemptiness of the exact feasible set. -/
  nonempty : lp.feasibleSet.Nonempty
  /-- Positivity of `delta`. -/
  deltaPos : 0 < delta
  /-- Upper bound `delta ≤ 1 / 2`. -/
  deltaLe : delta ≤ 1 / 2

/-- Input encoding for `AdmissibleLPInstance` induced by `encodeBoxLP`. -/
@[expose] def encodeAdmissibleLP : RealRAM.InputEncoding AdmissibleLPInstance :=
  fun inst ↦ encodeBoxLP inst.lp inst.delta

/-- Output specification matching a variable-length real vector `(k, v)` against
`s.rmem[0 .. k - 1]`. -/
@[expose] def vectorOutputSpec : RealRAM.OutputSpec ((k : ℕ) × (Fin k → ℝ)) :=
  fun s out ↦ ∀ j : Fin out.fst, s.rmem j.val = out.snd j

/-- Characterization of `vectorOutputSpec` in terms of `s.rmem`. -/
lemma vectorOutputSpec_iff (s : RealRAM.State) (out : (k : ℕ) × (Fin k → ℝ)) :
    vectorOutputSpec s out ↔ ∀ j : Fin out.fst, s.rmem j.val = out.snd j :=
  Iff.rfl

/-- Natural-number step budget $\lceil d(L)^{2.373} (\log_2(R/\delta) + 1)^2 \rceil$. -/
@[expose] noncomputable def lpStepBudget (inst : AdmissibleLPInstance) : ℕ :=
  Nat.ceil
    ((inst.lp.ambientDim : ℝ) ^ (2.373 : ℝ) * (Real.logb 2 (inst.lp.R / inst.delta) + 1) ^ 2)

/-- Transport a box-constrained LP over arbitrary finite index types `ι`, `κ` along
equivalences `e₁ : ι ≃ Fin m` and `e₂ : κ ≃ Fin n` into a canonical `BoxLP`. -/
@[expose, reducible] def transportBoxLP {ι : Type*} {κ : Type*} {m n : ℕ}
    (e₁ : ι ≃ Fin m) (e₂ : κ ≃ Fin n)
    (A : Matrix ι κ ℝ) (b : ι → ℝ) (c : κ → ℝ) (R : ℝ) : BoxLP where
  m := m
  n := n
  A := Matrix.of fun i j ↦ A (e₁.symm i) (e₂.symm j)
  b := fun i ↦ b (e₁.symm i)
  c := fun j ↦ c (e₂.symm j)
  R := R

/-- Ambient dimension of a transported LP equals $\max(|\iota|, |\kappa|, 2)$. -/
theorem transportBoxLP_ambientDim {ι : Type*} {κ : Type*} [Fintype ι] [Fintype κ]
    {m n : ℕ} (e₁ : ι ≃ Fin m) (e₂ : κ ≃ Fin n)
    (A : Matrix ι κ ℝ) (b : ι → ℝ) (c : κ → ℝ) (R : ℝ) :
    (transportBoxLP e₁ e₂ A b c R).ambientDim =
      max (Fintype.card ι) (max (Fintype.card κ) 2) := by
  have hcardι : Fintype.card ι = m := by simpa using Fintype.card_congr e₁
  have hcardκ : Fintype.card κ = n := by simpa using Fintype.card_congr e₂
  dsimp only [BoxLP.ambientDim, transportBoxLP]
  rw [hcardι, hcardκ]

/-- Admissibility transfer across `transportBoxLP`. -/
theorem transportBoxLP_isAdmissible {ι : Type*} {κ : Type*} {m n : ℕ}
    (e₁ : ι ≃ Fin m) (e₂ : κ ≃ Fin n)
    (A : Matrix ι κ ℝ) (b : ι → ℝ) (c : κ → ℝ) (R : ℝ)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hR : 2 ≤ R)
    (hA : ∀ i k, |A i k| ≤ R) (hb : ∀ i, |b i| ≤ R) (hc : ∀ k, |c k| ≤ R) :
    (transportBoxLP e₁ e₂ A b c R).IsAdmissible := by
  rw [BoxLP.isAdmissible_iff]
  refine ⟨hm, hn, hR, ?_, ?_, ?_⟩
  · intro i j; exact hA (e₁.symm i) (e₂.symm j)
  · intro i; exact hb (e₁.symm i)
  · intro j; exact hc (e₂.symm j)

/-- Right-hand side correspondence under `transportBoxLP`. -/
theorem transportBoxLP_b_apply {ι : Type*} {κ : Type*} {m n : ℕ}
    (e₁ : ι ≃ Fin m) (e₂ : κ ≃ Fin n)
    (A : Matrix ι κ ℝ) (b : ι → ℝ) (c : κ → ℝ) (R : ℝ) (i : Fin m) :
    (transportBoxLP e₁ e₂ A b c R).b i = b (e₁.symm i) :=
  rfl

/-- Matrix-vector product correspondence under `transportBoxLP`. -/
theorem transportBoxLP_mulVec_apply {ι : Type*} {κ : Type*} [Fintype κ] {m n : ℕ}
    (e₁ : ι ≃ Fin m) (e₂ : κ ≃ Fin n)
    (A : Matrix ι κ ℝ) (b : ι → ℝ) (c : κ → ℝ) (R : ℝ) (y : κ → ℝ) (i : ι) :
    ((transportBoxLP e₁ e₂ A b c R).A *ᵥ (fun j ↦ y (e₂.symm j))) (e₁ i) = (A *ᵥ y) i := by
  simp only [Matrix.mulVec, dotProduct, transportBoxLP, Matrix.of_apply]
  rw [Equiv.symm_apply_apply]
  exact Fintype.sum_equiv e₂.symm _ _ fun j ↦ by simp

/-- Objective dot-product correspondence under `transportBoxLP`. -/
theorem transportBoxLP_dotProduct {ι : Type*} {κ : Type*} [Fintype κ] {m n : ℕ}
    (e₁ : ι ≃ Fin m) (e₂ : κ ≃ Fin n)
    (A : Matrix ι κ ℝ) (b : ι → ℝ) (c : κ → ℝ) (R : ℝ) (y : κ → ℝ) :
    (transportBoxLP e₁ e₂ A b c R).c ⬝ᵥ (fun j ↦ y (e₂.symm j)) = c ⬝ᵥ y := by
  simp only [dotProduct, transportBoxLP]
  exact Fintype.sum_equiv e₂.symm _ _ fun j ↦ rfl

/-- Feasibility nonemptiness transfer across `transportBoxLP`. -/
theorem transportBoxLP_feasibleSet_nonempty {ι : Type*} {κ : Type*} [Fintype κ] {m n : ℕ}
    (e₁ : ι ≃ Fin m) (e₂ : κ ≃ Fin n)
    (A : Matrix ι κ ℝ) (b : ι → ℝ) (c : κ → ℝ) (R : ℝ)
    (hFeas : ∃ y : κ → ℝ, (∀ k, 0 ≤ y k ∧ y k ≤ R) ∧ ∀ i, b i ≤ (A *ᵥ y) i) :
    (transportBoxLP e₁ e₂ A b c R).feasibleSet.Nonempty := by
  obtain ⟨y, hyBox, hyCon⟩ := hFeas
  refine ⟨fun j ↦ y (e₂.symm j), ?_⟩
  rw [BoxLP.mem_feasibleSet_iff]
  refine ⟨fun j ↦ hyBox (e₂.symm j), fun i ↦ ?_⟩
  have hcon := hyCon (e₁.symm i)
  have hmv := transportBoxLP_mulVec_apply e₁ e₂ A b c R y (e₁.symm i)
  rw [Equiv.apply_symm_apply] at hmv
  change b (e₁.symm i) ≤ ((transportBoxLP e₁ e₂ A b c R).A *ᵥ fun j ↦ y (e₂.symm j)) i
  rw [hmv]
  exact hcon

/-- Optimal value invariance under `transportBoxLP`. -/
theorem transportBoxLP_optVal {ι : Type*} {κ : Type*} [Fintype κ] {m n : ℕ}
    (e₁ : ι ≃ Fin m) (e₂ : κ ≃ Fin n)
    (A : Matrix ι κ ℝ) (b : ι → ℝ) (c : κ → ℝ) (R : ℝ) :
    (transportBoxLP e₁ e₂ A b c R).optVal =
      sInf ((fun y : κ → ℝ ↦ c ⬝ᵥ y) ''
        {y | (∀ k, 0 ≤ y k ∧ y k ≤ R) ∧ ∀ i, b i ≤ (A *ᵥ y) i}) := by
  dsimp only [BoxLP.optVal]
  congr 1
  ext r
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [BoxLP.mem_feasibleSet_iff] at hz
    refine ⟨fun k ↦ z (e₂ k), ⟨fun k ↦ hz.left (e₂ k), fun i ↦ ?_⟩, ?_⟩
    · have hzCon : b i ≤ ((transportBoxLP e₁ e₂ A b c R).A *ᵥ z) (e₁ i) := by
        simpa [transportBoxLP] using hz.right (e₁ i)
      have hmv := transportBoxLP_mulVec_apply e₁ e₂ A b c R (fun k ↦ z (e₂ k)) i
      simp only [Equiv.apply_symm_apply] at hmv
      rw [← hmv]
      exact hzCon
    · have hd := transportBoxLP_dotProduct e₁ e₂ A b c R (fun k ↦ z (e₂ k))
      simp only [Equiv.apply_symm_apply] at hd
      exact hd.symm
  · rintro ⟨y, ⟨hyBox, hyCon⟩, rfl⟩
    refine ⟨fun j ↦ y (e₂.symm j), ?_, transportBoxLP_dotProduct e₁ e₂ A b c R y⟩
    rw [BoxLP.mem_feasibleSet_iff]
    refine ⟨fun j ↦ hyBox (e₂.symm j), fun i ↦ ?_⟩
    have hmv := transportBoxLP_mulVec_apply e₁ e₂ A b c R y (e₁.symm i)
    rw [Equiv.apply_symm_apply] at hmv
    change b (e₁.symm i) ≤ ((transportBoxLP e₁ e₂ A b c R).A *ᵥ fun j ↦ y (e₂.symm j)) i
    rw [hmv]
    exact hyCon (e₁.symm i)

end CarriersAndTransport

/-! ### Section 4: Unconditional Base Case, Witnesses, and Sharpness Obstructions -/

section BaseAndSharpness

@[reducible] private def witnessLP : BoxLP where
  m := 2
  n := 2
  A := Matrix.of fun i j : Fin 2 ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 0 => 1
    | _, _ => 0
  b := fun i : Fin 2 ↦ if i.val = 0 then 1 else 0
  c := fun j : Fin 2 ↦ if j.val = 0 then 1 else 2
  R := 2

private noncomputable def witnessOptVec : Fin 2 → ℝ := fun j ↦ if j.val = 0 then 1 else 0

private theorem witnessLP_isAdmissible : witnessLP.IsAdmissible := by
  rw [BoxLP.isAdmissible_iff]
  refine ⟨by decide, by decide, by norm_num, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [witnessLP]
  · intro i
    fin_cases i <;> simp
  · intro j
    fin_cases j <;> simp

private theorem witnessLP_ambientDim : witnessLP.ambientDim = 2 := by
  dsimp only [BoxLP.ambientDim]
  decide

private theorem witnessOptVec_mem_feasibleSet : witnessOptVec ∈ witnessLP.feasibleSet := by
  rw [BoxLP.mem_feasibleSet_iff]
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases j <;> simp [witnessOptVec]
  · fin_cases i <;> simp [Matrix.mulVec, dotProduct, witnessOptVec, witnessLP]

private theorem witnessLP_optVal : witnessLP.optVal = 1 := by
  have hne : witnessLP.feasibleSet.Nonempty := ⟨witnessOptVec, witnessOptVec_mem_feasibleSet⟩
  have hval : witnessLP.c ⬝ᵥ witnessOptVec = 1 := by
    simp [dotProduct, witnessOptVec, witnessLP]
  have hle : ∀ x ∈ witnessLP.feasibleSet, (1 : ℝ) ≤ witnessLP.c ⬝ᵥ x := by
    intro x hx
    rw [BoxLP.mem_feasibleSet_iff] at hx
    have hx1 : 0 ≤ x 1 := (hx.left 1).left
    have hcon0 : 1 ≤ (witnessLP.A *ᵥ x) 0 := hx.right 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, witnessLP, Matrix.of_apply]
      at hcon0 ⊢
    norm_num at hcon0 ⊢
    linarith
  obtain ⟨_, ⟨xStar, hxStarMem, hxStarEq⟩, hmin⟩ := witnessLP.exists_isMinOn_optVal hne
  apply le_antisymm
  · rw [← hval]
    exact hmin witnessOptVec witnessOptVec_mem_feasibleSet
  · rw [← hxStarEq]
    exact hle xStar hxStarMem

private def zeroBaseInit : List RealRAM.Instr :=
  [.rConst 0 0, .iConst 2 1, .iConst 3 1, .iLt 4 2 1]

private def zeroBaseBody : List RealRAM.Instr :=
  [.rStore 2 0, .iAdd 2 2 3, .iLt 4 2 1]

/-- Explicit fixed two-bank Real-RAM program solving every admissible box-constrained LP with
$b \le 0$ and $c \ge 0$ by zeroing the output slice `rmem[0 .. n - 1]`. -/
def zeroBaseProg : List RealRAM.Instr :=
  RealRAM.seq (RealRAM.seq zeroBaseInit (RealRAM.whileNZ 4 zeroBaseBody)) [.halt]

private lemma zeroBaseInit_exitsAt {s : RealRAM.State} (hs : s.pc = 0) (hh : s.halted = false) :
    ∃ s',
      RealRAM.ExitsAt zeroBaseInit s 4 s' ∧
      s'.rmem 0 = 0 ∧
      s'.imem 1 = s.imem 1 ∧
      s'.imem 2 = 1 ∧
      s'.imem 3 = 1 ∧
      s'.imem 4 = (if (1 : ℤ) < s.imem 1 then 1 else 0) := by
  have hSL : RealRAM.IsStraightLine zeroBaseInit := by trivial
  refine ⟨RealRAM.execList zeroBaseInit s,
    RealRAM.exitsAt_of_isStraightLine hSL hs hh, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [zeroBaseInit]

private lemma zeroBaseBody_exitsAt {s : RealRAM.State} (hs : s.pc = 0) (hh : s.halted = false) :
    let dstAddr := (s.imem 2).natAbs
    ∃ s',
      RealRAM.ExitsAt zeroBaseBody s 3 s' ∧
      s'.rmem 0 = s.rmem 0 ∧
      s'.rmem dstAddr = s.rmem 0 ∧
      (∀ addr, addr ≠ dstAddr → s'.rmem addr = s.rmem addr) ∧
      s'.imem 1 = s.imem 1 ∧
      s'.imem 2 = s.imem 2 + s.imem 3 ∧
      s'.imem 3 = s.imem 3 ∧
      s'.imem 4 = (if s.imem 2 + s.imem 3 < s.imem 1 then 1 else 0) ∧
      s'.writtenR ⊆ insert dstAddr s.writtenR ∧
      s'.writtenI ⊆ s.writtenI ∪ {2, 4} := by
  have hSL : RealRAM.IsStraightLine zeroBaseBody := by trivial
  refine ⟨RealRAM.execList zeroBaseBody s,
    RealRAM.exitsAt_of_isStraightLine hSL hs hh, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h0 : (s.imem 2).natAbs = 0
    · simp [zeroBaseBody, h0]
    · simp [zeroBaseBody, Ne.symm h0]
  · simp [zeroBaseBody]
  · intro addr hne
    simp [zeroBaseBody, hne]
  · simp [zeroBaseBody]
  · simp [zeroBaseBody]
  · simp [zeroBaseBody]
  · simp [zeroBaseBody]
  · simp [zeroBaseBody]
  · simp only [zeroBaseBody, RealRAM.execList_cons, RealRAM.execList_nil,
      RealRAM.execInstr_rStore, RealRAM.execInstr_iAdd, RealRAM.execInstr_iLt,
      RealRAM.State.writeR_writtenI, RealRAM.State.writeI_writtenI,
      Finset.insert_subset_iff]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_true, true_or,
      true_and]
    exact Finset.subset_union_left

/-- Unconditional linear-time two-bank Real-RAM solver for admissible box-constrained LPs with
$b \le 0$ and $c \ge 0$: `zeroBaseProg` halts within $t_0 = 5n + 1 \le d(L)^{2.373}
(\log_2(R/\delta) + 1)^2$ steps and outputs $x = 0 \in \mathcal{F}(L)$ achieving
$c^\top x = 0 = \mathrm{OPT}(L) \le \mathrm{OPT}(L) + \delta R d(L)$. -/
theorem zeroBaseProg_correct (L : BoxLP) (hAdm : L.IsAdmissible)
    (hb : ∀ i : Fin L.m, L.b i ≤ 0) (hc : ∀ j : Fin L.n, 0 ≤ L.c j)
    {δ : ℝ} (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    let sInit := RealRAM.State.init (encodeBoxLP L δ).fst (encodeBoxLP L δ).snd
    let t₀ := 5 * L.n + 1
    ((t₀ : ℝ) ≤ 1 * (L.ambientDim : ℝ) ^ (2.373 : ℝ) * (Real.logb 2 (L.R / δ) + 1) ^ 2) ∧
      RealRAM.HaltsIn zeroBaseProg sInit t₀ ∧
      let x := decodeVector L.n (RealRAM.run zeroBaseProg t₀ sInit)
      x = 0 ∧
      x ∈ L.feasibleSet ∧
      L.c ⬝ᵥ x = 0 ∧
      L.optVal = 0 ∧
      L.c ⬝ᵥ x ≤ L.optVal + δ * L.R * (L.ambientDim : ℝ) := by
  have hAdm' := hAdm
  rw [BoxLP.isAdmissible_iff] at hAdm'
  have hn1 : 1 ≤ L.n := hAdm'.right.left
  have hR2 : 2 ≤ L.R := hAdm'.right.right.left
  set s0 := RealRAM.State.init (encodeBoxLP L δ).fst (encodeBoxLP L δ).snd
  have hs0_i1 : s0.imem 1 = (L.n : ℤ) := by simp [s0]
  obtain ⟨s1, hExit1, hs1_r0, hs1_i1, hs1_i2, hs1_i3, hs1_i4⟩ :=
    zeroBaseInit_exitsAt (s := s0) rfl rfl
  have hs1_i1' : s1.imem 1 = (L.n : ℤ) := hs1_i1.trans hs0_i1
  let Inv : (ℕ → ℝ) → (ℕ → ℤ) → Prop := fun rm im ↦
    im 1 = (L.n : ℤ) ∧ im 3 = 1 ∧
      (∃ k : ℕ, 1 ≤ k ∧ k ≤ L.n ∧
        im 2 = (k : ℤ) ∧
        im 4 = (if k < L.n then 1 else 0) ∧
        rm 0 = 0 ∧
        ∀ u : ℕ, u < k → rm u = 0)
  let pot : (ℕ → ℝ) → (ℕ → ℤ) → ℕ := fun _ im ↦ 5 * ((L.n : ℤ) - im 2).natAbs
  have hInv1 : Inv s1.rmem s1.imem := by
    refine ⟨hs1_i1', hs1_i3, 1, le_rfl, hn1, hs1_i2, ?_, hs1_r0, fun u hu ↦ ?_⟩
    · rw [hs1_i4, hs0_i1]
      split_ifs with h1 h2 h2 <;> try rfl
      · exfalso; exact h2 (Int.ofNat_lt.mp h1)
      · exfalso; exact h1 (Int.ofNat_lt.mpr h2)
    · have hu0 : u = 0 := by omega
      subst hu0
      exact hs1_r0
  have hLoop : ∃ t2 s2,
      RealRAM.ExitsAt (RealRAM.whileNZ 4 zeroBaseBody) { s1 with pc := 0 } t2 s2 ∧
      t2 ≤ pot s1.rmem s1.imem + 1 ∧
      Inv s2.rmem s2.imem ∧
      s2.imem 4 = 0 ∧
      s2.writtenR ⊆ s1.writtenR ∪ Finset.range L.n ∧
      s2.writtenI ⊆ s1.writtenI ∪ {2, 4} := by
    apply RealRAM.whileNZ_exitsAt_of_potential 4 zeroBaseBody Inv pot (Finset.range L.n) {2, 4}
      _ (s := { s1 with pc := 0 }) rfl hExit1.right.right.right hInv1
    intro s _ hsh hInvS hcond
    rcases hInvS with ⟨hi1, hi3, k, hk1, hkn, hi2, hi4, hr0, hzero⟩
    have hkn_lt : k < L.n := by
      by_contra hge
      rw [show (if k < L.n then (1 : ℤ) else 0) = 0 from
        ite_eq_right_iff.mpr fun h ↦ absurd h hge] at hi4
      exact hcond hi4
    obtain ⟨s', hBody, hs'_r0, hs'_dst, hs'_rmem, hs'_i1, hs'_i2, hs'_i3, hs'_i4, hs'_wR, hs'_wI⟩ :=
      zeroBaseBody_exitsAt (s := { s with pc := 0, steps := s.steps + 1 }) rfl hsh
    dsimp only at hs'_r0 hs'_dst hs'_rmem hs'_i1 hs'_i2 hs'_i3 hs'_i4 hs'_wR hs'_wI
    have hdst : (s.imem 2).natAbs = k := by
      rw [hi2]
      exact Int.natAbs_natCast k
    rw [hdst] at hs'_dst hs'_rmem hs'_wR
    have hr0' : s'.rmem 0 = 0 := by
      have hk0 : (0 : ℕ) ≠ k := by omega
      simpa [hr0] using hs'_rmem 0 hk0
    refine ⟨3, s', hBody, ⟨?_, ?_, k + 1, by omega, hkn_lt, ?_, ?_, hr0', ?_⟩, ?_, ?_, ?_⟩
    · rw [hs'_i1, hi1]
    · rw [hs'_i3, hi3]
    · rw [hs'_i2, hi2, hi3]
      norm_cast
    · rw [hs'_i4, hi2, hi3, hi1]
      split_ifs with h1 h2 h2 <;> try rfl
      · exfalso; exact h2 (by omega)
      · exfalso; exact h1 (by omega)
    · intro u hu
      by_cases huk : u = k
      · rw [huk, hs'_dst, hr0]
      · rw [hs'_rmem u huk]
        exact hzero u (by omega)
    · dsimp only [pot]
      rw [hs'_i2, hi2, hi3]
      have hsub1 : ((L.n : ℤ) - ((k : ℤ) + 1)).natAbs = L.n - (k + 1) := by omega
      have hsub0 : ((L.n : ℤ) - (k : ℤ)).natAbs = L.n - k := by omega
      rw [hsub1, hsub0]
      omega
    · intro x hx
      rcases Finset.mem_insert.mp (hs'_wR hx) with rfl | hx_s
      · exact Finset.mem_union_right _ (Finset.mem_range.mpr hkn_lt)
      · exact Finset.mem_union_left _ hx_s
    · exact hs'_wI
  obtain ⟨t2, s2, hExit2, ht2_le, hInv2, hcond2, _, _⟩ := hLoop
  rcases hInv2 with ⟨_, _, k2, hk2_1, hk2_n, _, hk2_cond, _, hk2_zero⟩
  have hk2_eq : k2 = L.n := by
    by_contra hne
    have hlt : k2 < L.n := by omega
    rw [show (if k2 < L.n then (1 : ℤ) else 0) = 1 from
      ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at hk2_cond
    omega
  have hpot1 : pot s1.rmem s1.imem = 5 * (L.n - 1) := by
    dsimp only [pot]
    rw [hs1_i2]
    exact congrArg (5 * ·) (by omega)
  let core := RealRAM.seq zeroBaseInit (RealRAM.whileNZ 4 zeroBaseBody)
  let sc : RealRAM.State := { s2 with pc := core.length }
  have hExitCore : RealRAM.ExitsAt core s0 (4 + t2) sc :=
    RealRAM.seq_exitsAt rfl hExit1 hExit2
  have hEmbCore : RealRAM.EmbedsAt zeroBaseProg 0 core := by
    rw [zeroBaseProg, RealRAM.seq_def]
    exact RealRAM.embedsAt_progConcat_left core [.halt]
  have hEmbHalt : RealRAM.EmbedsAt zeroBaseProg core.length [.halt] := by
    rw [zeroBaseProg, RealRAM.seq_def]
    exact RealRAM.embedsAt_progConcat_right core [.halt]
  have hrun_core : RealRAM.run zeroBaseProg (4 + t2) s0 = sc := by
    have hs0_pc : ({ s0 with pc := 0 + s0.pc } : RealRAM.State) = s0 := by
      ext <;> simp [s0]
    have hr := RealRAM.run_embedsAt_of_exitsAt hEmbCore hExitCore
    rw [hs0_pc] at hr
    exact hr
  have hget_halt : zeroBaseProg[core.length]? = some .halt := by
    have hg := hEmbHalt 0 (by simp)
    simpa [RealRAM.Instr.shiftTarget_def] using hg
  let tExact := (4 + t2) + 1
  have hrun_halt : RealRAM.run zeroBaseProg tExact s0 =
      { sc with steps := sc.steps + 1, halted := true } := by
    rw [RealRAM.run_add, hrun_core, RealRAM.run_succ, RealRAM.run_zero]
    rw [RealRAM.step_of_getElem?_some (by simp [sc, hExit2.right.right.right])
      (by simpa [sc] using hget_halt)]
    simp [sc]
  have ht_le : tExact ≤ 5 * L.n + 1 := by omega
  have hHaltsExact : RealRAM.HaltsIn zeroBaseProg s0 tExact := by
    rw [RealRAM.haltsIn_def, hrun_halt]
  have hHalts : RealRAM.HaltsIn zeroBaseProg s0 (5 * L.n + 1) :=
    hHaltsExact.mono ht_le
  have hsf_eq : RealRAM.run zeroBaseProg (5 * L.n + 1) s0 =
      { sc with steps := sc.steps + 1, halted := true } := by
    rw [hHaltsExact.run_eq_of_le ht_le, hrun_halt]
  have hx_zero : decodeVector L.n (RealRAM.run zeroBaseProg (5 * L.n + 1) s0) = 0 := by
    funext j
    rw [decodeVector_apply, hsf_eq]
    exact hk2_zero j.val (hk2_eq ▸ j.isLt)
  have hzero_feas : (0 : Fin L.n → ℝ) ∈ L.feasibleSet := by
    rw [BoxLP.mem_feasibleSet_iff]
    refine ⟨fun _ ↦ ⟨le_rfl, by simp only [Pi.zero_apply]; linarith⟩, fun i ↦ ?_⟩
    simpa [Matrix.mulVec_zero] using hb i
  have hdot_zero : L.c ⬝ᵥ (0 : Fin L.n → ℝ) = 0 := dotProduct_zero L.c
  have hopt_zero : L.optVal = 0 := by
    have hne : L.feasibleSet.Nonempty := ⟨0, hzero_feas⟩
    obtain ⟨_, ⟨xStar, hxStarMem, hxStarEq⟩, hmin⟩ := L.exists_isMinOn_optVal hne
    apply le_antisymm
    · rw [← hdot_zero]
      exact hmin 0 hzero_feas
    · rw [← hxStarEq]
      rw [BoxLP.mem_feasibleSet_iff] at hxStarMem
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc j) (hxStarMem.left j).left
  obtain ⟨hd2, _, hlog1, _⟩ := hAdm.complexity_pos_bounds hδ0 hδhalf
  have hstep_bound :
      ((5 * L.n + 1 : ℕ) : ℝ) ≤
        1 * (L.ambientDim : ℝ) ^ (2.373 : ℝ) * (Real.logb 2 (L.R / δ) + 1) ^ 2 := by
    have hnd : (L.n : ℝ) ≤ L.ambientDim := by exact_mod_cast L.n_le_ambientDim
    have hdReal : (2 : ℝ) ≤ L.ambientDim := by exact_mod_cast hd2
    have h5n1 : ((5 * L.n + 1 : ℕ) : ℝ) ≤ 6 * (L.ambientDim : ℝ) := by
      push_cast
      linarith
    have hd_rpow : 2 * (L.ambientDim : ℝ) ≤ (L.ambientDim : ℝ) ^ (2.373 : ℝ) := by
      have hd_pow2 : 2 * (L.ambientDim : ℝ) ≤ (L.ambientDim : ℝ) ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        nlinarith
      have h_exp : (L.ambientDim : ℝ) ^ (2 : ℝ) ≤ (L.ambientDim : ℝ) ^ (2.373 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      exact le_trans hd_pow2 h_exp
    have hsq : 9 ≤ (Real.logb 2 (L.R / δ) + 1) ^ 2 := by nlinarith
    have h18d : 18 * (L.ambientDim : ℝ) ≤
        1 * (L.ambientDim : ℝ) ^ (2.373 : ℝ) * (Real.logb 2 (L.R / δ) + 1) ^ 2 := by
      nlinarith
    linarith
  have hobj_le :
      L.c ⬝ᵥ decodeVector L.n (RealRAM.run zeroBaseProg (5 * L.n + 1) s0) ≤
        L.optVal + δ * L.R * (L.ambientDim : ℝ) := by
    rw [hx_zero, hdot_zero, hopt_zero, zero_add]
    positivity
  refine ⟨hstep_bound, hHalts, hx_zero, hx_zero ▸ hzero_feas, ?_, hopt_zero, hobj_le⟩
  rw [hx_zero, hdot_zero]

@[reducible] private def infeasibleWitnessLP : BoxLP where
  m := 2
  n := 1
  A := Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i.val = 0 then 1 else -1
  b := fun i : Fin 2 ↦ if i.val = 0 then 2 else 0
  c := fun _ ↦ 0
  R := 2

private theorem infeasibleWitnessLP_isAdmissible : infeasibleWitnessLP.IsAdmissible := by
  rw [BoxLP.isAdmissible_iff]
  refine ⟨by decide, by decide, by norm_num, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [infeasibleWitnessLP]
  · intro i
    fin_cases i <;> simp
  · intro j
    fin_cases j; simp

private theorem infeasibleWitnessLP_approxFeasibleSet_eq_empty {δ : ℝ} (hδhalf : δ ≤ 1 / 2) :
    infeasibleWitnessLP.approxFeasibleSet δ = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  rw [BoxLP.mem_approxFeasibleSet_iff] at hx
  have h0 := hx.right 0
  have h1 := hx.right 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, infeasibleWitnessLP,
    Matrix.of_apply] at h0 h1
  norm_num at h0 h1
  linarith

private noncomputable def witnessApproxVec : Fin 2 → ℝ :=
  fun j ↦ if j.val = 0 then 1 / 2 else 0

private theorem witnessApproxVec_mem_approxFeasibleSet :
    witnessApproxVec ∈ witnessLP.approxFeasibleSet (1 / 2) := by
  rw [BoxLP.mem_approxFeasibleSet_iff]
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases j <;> (dsimp only [witnessApproxVec]; norm_num)
  · fin_cases i <;>
      (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, witnessApproxVec,
        Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, mul_zero, add_zero, witnessLP,
        Matrix.of_apply, one_mul]; norm_num)

private theorem witnessApproxVec_dotProduct_lt_optVal :
    witnessLP.c ⬝ᵥ witnessApproxVec < witnessLP.optVal ∧
      witnessApproxVec ∉ witnessLP.feasibleSet := by
  constructor
  · rw [witnessLP_optVal]
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, witnessLP, witnessApproxVec,
      Fin.val_zero, ↓reduceIte, one_mul, Fin.val_one, one_ne_zero, mul_zero, add_zero]
    norm_num
  · intro hmem
    rw [BoxLP.mem_feasibleSet_iff] at hmem
    have h0 := hmem.right 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, witnessApproxVec, witnessLP,
      Matrix.of_apply] at h0
    norm_num at h0

example :
    witnessLP.IsAdmissible ∧
      witnessLP.ambientDim = 2 ∧
      witnessOptVec ∈ witnessLP.feasibleSet ∧
      witnessLP.optVal = 1 ∧
      infeasibleWitnessLP.IsAdmissible ∧
      (∀ δ : ℝ, δ ≤ 1 / 2 → infeasibleWitnessLP.approxFeasibleSet δ = ∅) ∧
      witnessApproxVec ∈ witnessLP.approxFeasibleSet (1 / 2) ∧
      witnessLP.c ⬝ᵥ witnessApproxVec < witnessLP.optVal ∧
      witnessApproxVec ∉ witnessLP.feasibleSet :=
  ⟨witnessLP_isAdmissible, witnessLP_ambientDim, witnessOptVec_mem_feasibleSet, witnessLP_optVal,
    infeasibleWitnessLP_isAdmissible, fun _ hδ ↦ infeasibleWitnessLP_approxFeasibleSet_eq_empty hδ,
    witnessApproxVec_mem_approxFeasibleSet, witnessApproxVec_dotProduct_lt_optVal.left,
    witnessApproxVec_dotProduct_lt_optVal.right⟩

/-- Identity-constraint box-constrained LP family $L_n = (n, n, I_n, 2 \cdot \mathbf{1}, 0, 2)$. -/
@[expose, reducible] def idBoxLP (n : ℕ) : BoxLP where
  m := n
  n := n
  A := (1 : Matrix (Fin n) (Fin n) ℝ)
  b := fun _ ↦ 2
  c := fun _ ↦ 0
  R := 2

/-- `idBoxLP n` is admissible for every `1 ≤ n`. -/
theorem idBoxLP_isAdmissible {n : ℕ} (hn : 1 ≤ n) : (idBoxLP n).IsAdmissible := by
  rw [BoxLP.isAdmissible_iff]
  refine ⟨hn, hn, by norm_num, ?_, ?_, ?_⟩
  · intro i j
    simp only [idBoxLP, Matrix.one_apply]
    split_ifs <;> norm_num
  · intro _; simp
  · intro _; simp

/-- `idBoxLP n` has unique feasible vector $2 \cdot \mathbf{1}$. -/
theorem idBoxLP_feasibleSet_eq (n : ℕ) :
    (idBoxLP n).feasibleSet = {fun _ ↦ (2 : ℝ)} := by
  ext x
  rw [BoxLP.mem_feasibleSet_iff]
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hx
    funext j
    have hj_le : x j ≤ 2 := (hx.left j).right
    have hj_ge : 2 ≤ x j := by
      simpa [idBoxLP, Matrix.one_mulVec] using hx.right j
    linarith
  · rintro rfl
    refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ ?_⟩
    simp [Matrix.one_mulVec]

/-- Dimension-dependence lower bound: any Real-RAM program halting on `E(idBoxLP n, 1/2)` with
a `(1/2)`-approximately feasible decoded output vector must take at least `n - 1` steps. -/
theorem idBoxLP_steps_lower_bound {n : ℕ} (prog : List RealRAM.Instr) (t : ℕ)
    (hApprox :
      let sInit := RealRAM.State.init (encodeBoxLP (idBoxLP n) (1 / 2)).fst
        (encodeBoxLP (idBoxLP n) (1 / 2)).snd
      decodeVector n (RealRAM.run prog t sInit) ∈ (idBoxLP n).approxFeasibleSet (1 / 2)) :
    n - 1 ≤ t := by
  by_contra hlt
  push Not at hlt
  let sInit := RealRAM.State.init (encodeBoxLP (idBoxLP n) (1 / 2)).fst
    (encodeBoxLP (idBoxLP n) (1 / 2)).snd
  have hcardW : (RealRAM.run prog t sInit).writtenR.card ≤ t := by
    have hsp := RealRAM.spaceUsed_run_le prog t sInit
    have hs0 : sInit.spaceUsed = 0 := by
      simp [sInit, RealRAM.State.spaceUsed_def]
    rw [RealRAM.State.spaceUsed_def, hs0, zero_add] at hsp
    exact Nat.le_trans (Nat.le_add_right _ _) hsp
  let T : Finset ℕ := Finset.Ico 1 n
  have hTcard : T.card = n - 1 := Nat.card_Ico 1 n
  have hlt_card : (RealRAM.run prog t sInit).writtenR.card < T.card := by omega
  obtain ⟨j, hjT, hjNotW⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hjT).left
  have hjn : j < n := (Finset.mem_Ico.mp hjT).right
  have hrmem_eq : (RealRAM.run prog t sInit).rmem j =
      (encodeBoxLP (idBoxLP n) (1 / 2)).fst j :=
    RealRAM.rmem_run_eq_of_not_mem_writtenR prog t sInit hjNotW
  have hinit_le : (encodeBoxLP (idBoxLP n) (1 / 2)).fst j ≤ 1 / 2 := by
    by_cases hj_one : j = 1
    · subst hj_one
      rw [encodeBoxLP_rmem_one]
    · have hj2 : 2 ≤ j := by omega
      have hjlt : j - 2 < n := by omega
      have hread := encodeBoxLP_rmem_c (idBoxLP n) (1 / 2) ⟨j - 2, hjlt⟩
      have hidx : 2 + (j - 2) = j := by omega
      rw [hidx] at hread
      rw [hread]
      simp
  rw [BoxLP.mem_approxFeasibleSet_iff] at hApprox
  have hcon := hApprox.right ⟨j, hjn⟩
  simp only [idBoxLP, Matrix.one_mulVec, decodeVector_apply] at hcon
  rw [hrmem_eq] at hcon
  linarith

/-- No fixed Real-RAM program can solve all admissible feasible box-constrained LPs in time
$C \cdot (\log_2(R/\delta) + 1)^2$ independent of $d(L)$. -/
theorem not_exists_dimension_independent_boxLP_solver :
    ¬ ∃ (prog : List RealRAM.Instr) (C : ℝ), 0 < C ∧
      ∀ (L : BoxLP) (δ : ℝ),
        L.IsAdmissible →
        L.feasibleSet.Nonempty →
        0 < δ →
        δ ≤ 1 / 2 →
        let sInit := RealRAM.State.init (encodeBoxLP L δ).fst (encodeBoxLP L δ).snd
        ∃ t : ℕ,
          (t : ℝ) ≤ C * (Real.logb 2 (L.R / δ) + 1) ^ 2 ∧
          RealRAM.HaltsIn prog sInit t ∧
          decodeVector L.n (RealRAM.run prog t sInit) ∈ L.approxFeasibleSet δ := by
  rintro ⟨prog, C, _hCpos, hSolver⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (9 * C + 1)
  have hN1 : 1 ≤ N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    simp only [Nat.cast_zero] at hN
    linarith
  have hFeas : (idBoxLP N).feasibleSet.Nonempty := by
    rw [idBoxLP_feasibleSet_eq]
    exact ⟨fun _ ↦ 2, Set.mem_singleton _⟩
  obtain ⟨t, htBound, _hHalts, hApprox⟩ :=
    hSolver (idBoxLP N) (1 / 2) (idBoxLP_isAdmissible hN1) hFeas (by norm_num) (by norm_num)
  have hlog : Real.logb 2 ((idBoxLP N).R / (1 / 2 : ℝ)) + 1 = 3 := by
    have h4 : (idBoxLP N).R / (1 / 2 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num [idBoxLP]
    rw [h4, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [hlog] at htBound
  have hlow : N - 1 ≤ t := idBoxLP_steps_lower_bound prog t hApprox
  have hlowR : (N : ℝ) - 1 ≤ (t : ℝ) := by
    have hNcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub hN1, Nat.cast_one]
    rw [← hNcast]
    exact_mod_cast hlow
  linarith

end BaseAndSharpness

end PaperLib.Optimization.LinearProgramming
