module

public import PaperLib.NumericalAnalysis.LinearAlgebra.ExpTail

import TauCeti.Analysis.Matrix.Normed

/-!
# Paterson–Stockmeyer Polynomial Evaluation and Truncated Exponential Taylor Bounds

This module develops general Paterson–Stockmeyer polynomial evaluation over arbitrary semirings,
proves exact nonscalar multiplication-count optimality for the optimal degree sequence
$\mathbb{M} = \{2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, \dots\}$, and defines the truncated
Taylor polynomials `PaperLib.NumericalAnalysis.phiTaylor` and
`PaperLib.NumericalAnalysis.expTaylor` for $\varphi_1$ and $\exp$ with algebraic evaluation
identities, Banach-algebra truncation error bounds, and local $O(\|x\|^{m+2})$ asymptotics
reusing `NormedSpace.expTail` and `_root_.NumericalAnalysis.phiSeries`.

## Main definitions

- `PaperLib.NumericalAnalysis.psBlock`, `PaperLib.NumericalAnalysis.psEval`,
  `PaperLib.NumericalAnalysis.psHornerAux`, `PaperLib.NumericalAnalysis.psHornerEval`:
  Paterson–Stockmeyer polynomial block decomposition and direct and Horner-form evaluation in
  powers of $x^q$.
- `PaperLib.NumericalAnalysis.psMulCount`, `PaperLib.NumericalAnalysis.psOptimalStep`,
  `PaperLib.NumericalAnalysis.psPiCost`, `PaperLib.NumericalAnalysis.psOptimalSeq`:
  exact nonscalar multiplication count, optimal step $q = \lceil \sqrt{m} \rceil$, literature cost
  formula $\pi_m$, and optimal degree sequence
  $m_i = \lfloor (i + 3) / 2 \rfloor \cdot \lfloor (i + 4) / 2 \rfloor$.
- `PaperLib.NumericalAnalysis.phiTaylor`, `PaperLib.NumericalAnalysis.expTaylor`:
  truncated Taylor polynomials approximating $\varphi_1$ and $\exp$.

## Main results

- `PaperLib.NumericalAnalysis.psHornerEval_eq_psEval`,
  `PaperLib.NumericalAnalysis.psEval_eq_sum`, `PaperLib.NumericalAnalysis.psHornerEval_eq_sum`:
  exact equivalence of direct and Horner-form Paterson–Stockmeyer evaluation with
  $\sum_{j=0}^m c_j \cdot x^j$.
- `PaperLib.NumericalAnalysis.psOptimalStep_psOptimalSeq`,
  `PaperLib.NumericalAnalysis.psOptimalStep_dvd_psOptimalSeq`,
  `PaperLib.NumericalAnalysis.psPiCost_psOptimalSeq`,
  `PaperLib.NumericalAnalysis.psMulCount_psOptimalSeq`,
  `PaperLib.NumericalAnalysis.natFloor_sqrt_psOptimalSeq`,
  `PaperLib.NumericalAnalysis.natFloor_sqrt_psOptimalSeq_eq_div`,
  `PaperLib.NumericalAnalysis.one_le_psMulCount`,
  `PaperLib.NumericalAnalysis.psMulCount_ge_of_gt_psOptimalSeq`,
  `PaperLib.NumericalAnalysis.psMulCount_le_of_le_psOptimalSeq`,
  `PaperLib.NumericalAnalysis.psMulCount_eq_of_mem_Ioc_psOptimalSeq`,
  `PaperLib.NumericalAnalysis.psOptimalStep_eq_of_mem_Ioc_psOptimalSeq`,
  `PaperLib.NumericalAnalysis.psMulCount_psOptimalStep_eq_of_mem_Ioc`,
  `PaperLib.NumericalAnalysis.psMulCount_psOptimalStep_le`,
  `PaperLib.NumericalAnalysis.psMulCount_natFloor_sqrt_eq_psOptimalStep`:
  plateau optimality and global optimality across all step sizes $q \ge 1$.
- `PaperLib.NumericalAnalysis.phiTaylor_eq_psEval`,
  `PaperLib.NumericalAnalysis.phiTaylor_eq_psHornerEval`,
  `PaperLib.NumericalAnalysis.expTaylor_eq_sum`, `PaperLib.NumericalAnalysis.commute_phiTaylor`,
  `PaperLib.NumericalAnalysis.commute_expTaylor`,
  `PaperLib.NumericalAnalysis.expTaylor_eq_sub_expTail`,
  `PaperLib.NumericalAnalysis.phiSeries_one_sub_phiTaylor`,
  `PaperLib.NumericalAnalysis.mul_phiSeries_one_sub_phiTaylor`,
  `PaperLib.NumericalAnalysis.norm_phiSeries_one_sub_phiTaylor_le`,
  `PaperLib.NumericalAnalysis.isBigO_phiSeries_one_sub_phiTaylor`,
  `PaperLib.NumericalAnalysis.norm_exp_sub_expTaylor_le`,
  `PaperLib.NumericalAnalysis.isBigO_exp_sub_expTaylor`,
  `PaperLib.NumericalAnalysis.matrix_phiSeries_one_sub_phiTaylor`,
  `PaperLib.NumericalAnalysis.matrix_mul_phiSeries_one_sub_phiTaylor`:
  Paterson–Stockmeyer evaluation, commutation, remainder identities against
  `_root_.NumericalAnalysis.phiSeries` and `NormedSpace.expTail`, Banach-algebra norm bounds, and
  `𝓝 0` asymptotic bounds.
- `PaperLib.NumericalAnalysis.exists_nonDiag_psHornerEval_fin_two`,
  `PaperLib.NumericalAnalysis.natFloor_sqrt_five_ne_div_ceil_sqrt_five`,
  `PaperLib.NumericalAnalysis.psPiCost_five_ne_psMulCount_five`:
  nontrivial `Fin 2` non-diagonal matrix witness and `m = 5` separation witnesses.

## References

- M. S. Paterson and L. J. Stockmeyer, *On the number of nonscalar multiplications necessary to
  evaluate polynomials*, SIAM Journal on Computing **2** (1973), no. 1, 60–66,
  `doi:10.1137/0202007`.
- N. J. Higham, *Functions of Matrices: Theory and Computation*, Society for Industrial and
  Applied Mathematics (SIAM), Philadelphia, PA, 2008, `doi:10.1137/1.9780898717778`.
- A. H. Al-Mohy and N. J. Higham, *Computing the Action of the Matrix Exponential, with an
  Application to Exponential Integrators*, SIAM Journal on Scientific Computing **33** (2011),
  no. 2, 488–511, `doi:10.1137/100788860`.
-/

public section

open Asymptotics Filter
open scoped Matrix Topology

namespace PaperLib.NumericalAnalysis

open _root_.NumericalAnalysis

/-! ### General Paterson–Stockmeyer Polynomial Evaluation -/

section PatersonStockmeyerEval

variable {𝕜 A : Type*} [Semiring A] [SMul 𝕜 A]

/-- The `k`-th Paterson–Stockmeyer polynomial block of degree `< q` (for `k < m / q`) or degree
`m - q * (m / q)` (for the top block `k = m / q`, or when `m / q ≤ k`) associated to coefficients
`c : ℕ → 𝕜`, total degree `m`, and step size `q`. -/
def psBlock (c : ℕ → 𝕜) (m q k : ℕ) (x : A) : A :=
  if k < m / q then
    ∑ i ∈ Finset.range q, c (q * k + i) • x ^ i
  else
    ∑ i ∈ Finset.range (m - q * (m / q) + 1), c (q * (m / q) + i) • x ^ i

/-- Definitional unfolding of `psBlock`. -/
theorem psBlock_def (c : ℕ → 𝕜) (m q k : ℕ) (x : A) :
    psBlock c m q k x = if k < m / q then ∑ i ∈ Finset.range q, c (q * k + i) • x ^ i
      else ∑ i ∈ Finset.range (m - q * (m / q) + 1), c (q * (m / q) + i) • x ^ i := by rfl

/-- Evaluation of an interior Paterson–Stockmeyer block (`k < m / q`). -/
@[simp, grind =]
theorem psBlock_of_lt (c : ℕ → 𝕜) (m q : ℕ) {k : ℕ} (hk : k < m / q) (x : A) :
    psBlock c m q k x = ∑ i ∈ Finset.range q, c (q * k + i) • x ^ i := by
  simp [psBlock_def, hk]

/-- Evaluation of the top Paterson–Stockmeyer block (`m / q ≤ k`). -/
@[simp, grind =]
theorem psBlock_of_le (c : ℕ → 𝕜) (m q : ℕ) {k : ℕ} (hk : m / q ≤ k) (x : A) :
    psBlock c m q k x =
      ∑ i ∈ Finset.range (m - q * (m / q) + 1), c (q * (m / q) + i) • x ^ i := by
  simp [psBlock_def, not_lt.mpr hk]

/-- At degree `m = 0`, every Paterson–Stockmeyer block collapses to `c 0 • 1`. -/
@[grind =]
theorem psBlock_zero_deg (c : ℕ → 𝕜) (q k : ℕ) (x : A) :
    psBlock c 0 q k x = c 0 • (1 : A) := by simp

/-- Direct Paterson–Stockmeyer evaluation summing all `m / q + 1` blocks weighted by `(x ^ q) ^ k`.
-/
def psEval (c : ℕ → 𝕜) (m q : ℕ) (x : A) : A :=
  ∑ k ∈ Finset.range (m / q + 1), psBlock c m q k x * (x ^ q) ^ k

/-- Definitional unfolding of `psEval`. -/
theorem psEval_def (c : ℕ → 𝕜) (m q : ℕ) (x : A) :
    psEval c m q x = ∑ k ∈ Finset.range (m / q + 1), psBlock c m q k x * (x ^ q) ^ k := by rfl

/-- At degree `m = 0`, `psEval` equals `c 0 • 1`. -/
@[simp, grind =]
theorem psEval_zero_deg (c : ℕ → 𝕜) (q : ℕ) (x : A) :
    psEval c 0 q x = c 0 • (1 : A) := by simp [psEval_def]

/-- Horner-form auxiliary accumulator for Paterson–Stockmeyer evaluation, starting at the top
block `m / q` (`j = 0`) and folding downward by multiplying by `x ^ q` at each step. -/
def psHornerAux (c : ℕ → 𝕜) (m q : ℕ) (x : A) : ℕ → A
  | 0 => psBlock c m q (m / q) x
  | j + 1 => psBlock c m q (m / q - (j + 1)) x + psHornerAux c m q x j * x ^ q

/-- Base step `j = 0` of `psHornerAux` equals the top block `psBlock c m q (m / q) x`. -/
@[simp, grind =]
theorem psHornerAux_zero (c : ℕ → 𝕜) (m q : ℕ) (x : A) :
    psHornerAux c m q x 0 = psBlock c m q (m / q) x := by rfl

/-- Recursive Horner step of `psHornerAux` multiplying the previous accumulator by `x ^ q`. -/
@[simp, grind =]
theorem psHornerAux_succ (c : ℕ → 𝕜) (m q : ℕ) (x : A) (j : ℕ) :
    psHornerAux c m q x (j + 1) =
      psBlock c m q (m / q - (j + 1)) x + psHornerAux c m q x j * x ^ q := by rfl

/-- Horner-form Paterson–Stockmeyer polynomial evaluation in powers of `x ^ q` starting from the
top block `m / q` down to `0`. -/
def psHornerEval (c : ℕ → 𝕜) (m q : ℕ) (x : A) : A := psHornerAux c m q x (m / q)

/-- Definitional unfolding of `psHornerEval`. -/
theorem psHornerEval_def (c : ℕ → 𝕜) (m q : ℕ) (x : A) :
    psHornerEval c m q x = psHornerAux c m q x (m / q) := by rfl

/-- At degree `m = 0`, `psHornerEval` equals `c 0 • 1`. -/
@[simp, grind =]
theorem psHornerEval_zero_deg (c : ℕ → 𝕜) (q : ℕ) (x : A) :
    psHornerEval c 0 q x = c 0 • (1 : A) := by simp [psHornerEval_def]

private theorem psHornerAux_eq_sum (c : ℕ → 𝕜) (m q : ℕ) (x : A) {j : ℕ} (hj : j ≤ m / q) :
    psHornerAux c m q x j =
      ∑ i ∈ Finset.range (j + 1), psBlock c m q (m / q - j + i) x * (x ^ q) ^ i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [psHornerAux_succ, ih (Nat.le_of_succ_le hj), Finset.sum_mul]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one, add_zero]
    rw [add_comm _ (psBlock c m q (m / q - (j + 1)) x)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, ← pow_succ, show m / q - j + i = m / q - (j + 1) + (i + 1) by omega]

/-- Exact equivalence between Horner-form and direct Paterson–Stockmeyer evaluation. -/
theorem psHornerEval_eq_psEval (c : ℕ → 𝕜) (m q : ℕ) (x : A) :
    psHornerEval c m q x = psEval c m q x := by
  rw [psHornerEval_def, psHornerAux_eq_sum c m q x le_rfl, psEval_def]
  simp only [Nat.sub_self, zero_add]

private theorem sum_range_mul_eq {α : Type*} [AddCommMonoid α] (f : ℕ → α) (q r : ℕ) :
    ∑ k ∈ Finset.range r, ∑ i ∈ Finset.range q, f (q * k + i) =
      ∑ j ∈ Finset.range (q * r), f j := by
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add]

/-- Exact identity between direct Paterson–Stockmeyer evaluation `psEval` and the monomial sum
$\sum_{j=0}^m c_j \cdot x^j$ (valid for all `q : ℕ`, and in particular for `0 < q`). -/
theorem psEval_eq_sum [IsScalarTower 𝕜 A A] (c : ℕ → 𝕜) (m q : ℕ) (x : A) :
    psEval c m q x = ∑ j ∈ Finset.range (m + 1), c j • x ^ j := by
  rw [psEval_def, Finset.sum_range_succ]
  have hfirst :
      ∑ k ∈ Finset.range (m / q), psBlock c m q k x * (x ^ q) ^ k =
        ∑ j ∈ Finset.range (q * (m / q)), c j • x ^ j := by
    rw [← sum_range_mul_eq (fun j : ℕ ↦ c j • (x ^ j : A)) q (m / q)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [psBlock_of_lt c m q (Finset.mem_range.mp hk) x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← pow_mul, smul_mul_assoc, ← pow_add, add_comm i (q * k)]
  have hlast :
      psBlock c m q (m / q) x * (x ^ q) ^ (m / q) =
        ∑ i ∈ Finset.range (m - q * (m / q) + 1),
          c (q * (m / q) + i) • x ^ (q * (m / q) + i) := by
    rw [psBlock_of_le c m q le_rfl x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← pow_mul, smul_mul_assoc, ← pow_add, add_comm i (q * (m / q))]
  rw [hfirst, hlast, ← Finset.sum_range_add,
    show q * (m / q) + (m - q * (m / q) + 1) = m + 1 by
      have := Nat.mul_div_le m q; omega]

/-- Exact identity between Horner-form Paterson–Stockmeyer evaluation `psHornerEval` and the
monomial sum $\sum_{j=0}^m c_j \cdot x^j$. -/
theorem psHornerEval_eq_sum [IsScalarTower 𝕜 A A] (c : ℕ → 𝕜) (m q : ℕ) (x : A) :
    psHornerEval c m q x = ∑ j ∈ Finset.range (m + 1), c j • x ^ j := by
  rw [psHornerEval_eq_psEval, psEval_eq_sum]

end PatersonStockmeyerEval

/-! ### Exact Multiplication Cost and Optimal Degree Sequence -/

section MultiplicationCost

/-- Exact number of nonscalar (matrix) multiplications required by the Paterson–Stockmeyer
method of degree `m` and step size `q`: `0` when `m ≤ 1`, and
`(q - 1) + (if q ∣ m then m / q - 1 else m / q)` when `m ≥ 2` (since the top block reduces to a
scalar multiple of the identity when `q ∣ m`). -/
def psMulCount (m q : ℕ) : ℕ :=
  if m ≤ 1 then 0 else (q - 1) + (if q ∣ m then m / q - 1 else m / q)

/-- Definitional unfolding of `psMulCount`. -/
theorem psMulCount_def (m q : ℕ) :
    psMulCount m q =
      if m ≤ 1 then 0 else (q - 1) + (if q ∣ m then m / q - 1 else m / q) := by rfl

/-- At degree `m = 0`, no nonscalar multiplications are needed. -/
@[simp, grind =]
theorem psMulCount_zero_left (q : ℕ) : psMulCount 0 q = 0 := by simp [psMulCount_def]

/-- At degree `m = 1`, no nonscalar multiplications are needed. -/
@[simp, grind =]
theorem psMulCount_one_left (q : ℕ) : psMulCount 1 q = 0 := by simp [psMulCount_def]

/-- Standard Horner's rule (`q = 1`) requires `m - 1` nonscalar multiplications. -/
@[simp, grind =]
theorem psMulCount_one_right (m : ℕ) : psMulCount m 1 = m - 1 := by
  rw [psMulCount_def]
  by_cases hm : m ≤ 1 <;> simp [hm]

/-- Evaluating with step size `q = m` forms `x^2, ..., x^m` using `m - 1` multiplications. -/
@[simp, grind =]
theorem psMulCount_self (m : ℕ) : psMulCount m m = m - 1 := by
  rw [psMulCount_def]
  by_cases hm : m ≤ 1
  · simp [hm]
  · have hm0 : 0 < m := by omega
    simp [hm, Nat.div_self hm0]

/-- Multiplication count formula for `m ≤ 1`. -/
theorem psMulCount_of_le_one {m : ℕ} (hm : m ≤ 1) (q : ℕ) : psMulCount m q = 0 := by
  simp [psMulCount_def, hm]

/-- Multiplication count formula when `2 ≤ m` and `q ∣ m`. -/
theorem psMulCount_of_dvd {m q : ℕ} (hm : 2 ≤ m) (hqm : q ∣ m) :
    psMulCount m q = (q - 1) + (m / q - 1) := by
  have hnot : ¬ m ≤ 1 := by omega
  simp [psMulCount_def, hnot, hqm]

/-- Multiplication count formula when `2 ≤ m` and `¬ q ∣ m`. -/
theorem psMulCount_of_not_dvd {m q : ℕ} (hm : 2 ≤ m) (hqm : ¬ q ∣ m) :
    psMulCount m q = (q - 1) + m / q := by
  have hnot : ¬ m ≤ 1 := by omega
  simp [psMulCount_def, hnot, hqm]

/-- Optimal Paterson–Stockmeyer step parameter `q = ⌈√m⌉`. -/
noncomputable def psOptimalStep (m : ℕ) : ℕ := Nat.ceil (Real.sqrt m)

/-- Definitional unfolding of `psOptimalStep`. -/
theorem psOptimalStep_def (m : ℕ) : psOptimalStep m = Nat.ceil (Real.sqrt m) := by rfl

/-- At degree `m = 0`, `psOptimalStep 0 = 0`. -/
@[simp, grind =]
theorem psOptimalStep_zero : psOptimalStep 0 = 0 := by simp [psOptimalStep_def]

/-- At degree `m = 1`, `psOptimalStep 1 = 1`. -/
@[simp, grind =]
theorem psOptimalStep_one : psOptimalStep 1 = 1 := by simp [psOptimalStep_def]

/-- Exact characterization `⌈√m⌉ ≤ q ↔ m ≤ q ^ 2` for `m, q : ℕ`. -/
theorem psOptimalStep_le_iff (m q : ℕ) : psOptimalStep m ≤ q ↔ m ≤ q ^ 2 := by
  rw [psOptimalStep_def, Nat.ceil_le, Real.sqrt_le_iff]
  refine ⟨fun h ↦ by exact_mod_cast h.2, fun h ↦ ⟨Nat.cast_nonneg q, by exact_mod_cast h⟩⟩

/-- Strict lower-bound characterization `q < ⌈√m⌉ ↔ q ^ 2 < m` for `m, q : ℕ`. -/
theorem lt_psOptimalStep_iff (m q : ℕ) : q < psOptimalStep m ↔ q ^ 2 < m := by
  rw [← not_le, ← not_le, psOptimalStep_le_iff]

/-- Exact characterization `q ≤ ⌊√m⌋ ↔ q ^ 2 ≤ m` for `m, q : ℕ`. -/
theorem le_natFloor_sqrt_iff (m q : ℕ) : q ≤ Nat.floor (Real.sqrt m) ↔ q ^ 2 ≤ m := by
  rw [Nat.le_floor_iff (Real.sqrt_nonneg _), Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  exact_mod_cast Iff.rfl

/-- Positivity of `psOptimalStep m` for `1 ≤ m`. -/
theorem psOptimalStep_pos {m : ℕ} (hm : 1 ≤ m) : 0 < psOptimalStep m :=
  (lt_psOptimalStep_iff m 0).mpr (by omega)

/-- Monotonicity of `psOptimalStep`. -/
theorem psOptimalStep_mono {m n : ℕ} (hmn : m ≤ n) : psOptimalStep m ≤ psOptimalStep n :=
  (psOptimalStep_le_iff m (psOptimalStep n)).mpr
    (hmn.trans ((psOptimalStep_le_iff n (psOptimalStep n)).mp le_rfl))

/-- Literature Paterson–Stockmeyer cost formula `π_m = ⌈√m⌉ + ⌊m / ⌈√m⌉⌋ - 2`, which agrees
with `psMulCount m (psOptimalStep m)` whenever `psOptimalStep m ∣ m` (and in particular on
`psOptimalSeq`). -/
noncomputable def psPiCost (m : ℕ) : ℕ :=
  Nat.ceil (Real.sqrt m) + m / Nat.ceil (Real.sqrt m) - 2

/-- Definitional unfolding of `psPiCost`. -/
theorem psPiCost_def (m : ℕ) :
    psPiCost m = Nat.ceil (Real.sqrt m) + m / Nat.ceil (Real.sqrt m) - 2 := by rfl

/-- At degree `m = 0`, `psPiCost 0 = 0`. -/
@[simp, grind =]
theorem psPiCost_zero : psPiCost 0 = 0 := by simp [psPiCost_def]

/-- At degree `m = 1`, `psPiCost 1 = 0`. -/
@[simp, grind =]
theorem psPiCost_one : psPiCost 1 = 0 := by simp [psPiCost_def]

/-- When `2 ≤ m` and `psOptimalStep m ∣ m`, `psPiCost m` coincides with
`psMulCount m (psOptimalStep m)`. -/
theorem psPiCost_eq_psMulCount_of_dvd {m : ℕ} (hm : 2 ≤ m) (hdvd : psOptimalStep m ∣ m) :
    psPiCost m = psMulCount m (psOptimalStep m) := by
  have hq2 : 2 ≤ psOptimalStep m := (lt_psOptimalStep_iff m 1).mpr (by omega)
  have hdiv : 1 ≤ m / psOptimalStep m :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
  rw [psPiCost_def, ← psOptimalStep_def, psMulCount_of_dvd hm hdvd]; omega

/-- Optimal Paterson–Stockmeyer degree sequence `m_i = ⌊(i + 3) / 2⌋ * ⌊(i + 4) / 2⌋`,
producing `2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, ...`. -/
def psOptimalSeq (i : ℕ) : ℕ := ((i + 3) / 2) * ((i + 4) / 2)

/-- Definitional unfolding of `psOptimalSeq`. -/
theorem psOptimalSeq_def (i : ℕ) :
    psOptimalSeq i = ((i + 3) / 2) * ((i + 4) / 2) := by rfl

/-- Initial term `psOptimalSeq 0 = 2`. -/
@[simp, grind =]
theorem psOptimalSeq_zero : psOptimalSeq 0 = 2 := by norm_num [psOptimalSeq_def]

/-- Strict monotonicity of the optimal degree sequence `psOptimalSeq`. -/
theorem psOptimalSeq_strictMono : StrictMono psOptimalSeq := by
  intro i j hij
  rw [psOptimalSeq_def, psOptimalSeq_def]
  have h1 : (i + 3) / 2 ≤ (j + 3) / 2 := Nat.div_le_div_right (by omega)
  have h2 : (i + 4) / 2 ≤ (j + 4) / 2 := Nat.div_le_div_right (by omega)
  rcases (by omega : (i + 3) / 2 < (j + 3) / 2 ∨ (i + 4) / 2 < (j + 4) / 2) with h1' | h2'
  · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1' (by omega)) (Nat.mul_le_mul_left _ h2)
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h1) (Nat.mul_lt_mul_of_pos_left h2' (by omega))

/-- Exact value of the optimal Paterson–Stockmeyer step on `psOptimalSeq i`:
`psOptimalStep (psOptimalSeq i) = (i + 4) / 2`. -/
@[simp, grind =]
theorem psOptimalStep_psOptimalSeq (i : ℕ) :
    psOptimalStep (psOptimalSeq i) = (i + 4) / 2 := by
  have hb : 2 ≤ (i + 4) / 2 := by omega
  have hab : (i + 3) / 2 ≤ (i + 4) / 2 := by omega
  have hba : (i + 4) / 2 - 1 ≤ (i + 3) / 2 := by omega
  have hle : psOptimalStep (psOptimalSeq i) ≤ (i + 4) / 2 := by
    rw [psOptimalStep_le_iff, psOptimalSeq_def, sq]; exact Nat.mul_le_mul_right _ hab
  have hlt : (i + 4) / 2 - 1 < psOptimalStep (psOptimalSeq i) := by
    rw [lt_psOptimalStep_iff, psOptimalSeq_def, sq]
    exact (Nat.mul_lt_mul_of_pos_left (by omega) (by omega)).trans_le (Nat.mul_le_mul_right _ hba)
  omega

/-- Divisibility of `psOptimalSeq i` by its optimal step `psOptimalStep (psOptimalSeq i)`. -/
theorem psOptimalStep_dvd_psOptimalSeq (i : ℕ) :
    psOptimalStep (psOptimalSeq i) ∣ psOptimalSeq i := by
  rw [psOptimalStep_psOptimalSeq, psOptimalSeq_def]; exact dvd_mul_left _ _

/-- Exact Paterson–Stockmeyer cost `psPiCost` on the optimal degree sequence:
`psPiCost (psOptimalSeq i) = i + 1`. -/
@[simp, grind =]
theorem psPiCost_psOptimalSeq (i : ℕ) : psPiCost (psOptimalSeq i) = i + 1 := by
  have hpos : 0 < (i + 4) / 2 := by omega
  rw [psPiCost_def, ← psOptimalStep_def, psOptimalStep_psOptimalSeq, psOptimalSeq_def,
    Nat.mul_div_cancel _ hpos]; omega

/-- Exact multiplication count `psMulCount` on the optimal degree sequence:
`psMulCount (psOptimalSeq i) (psOptimalStep (psOptimalSeq i)) = i + 1`. -/
@[grind =]
theorem psMulCount_psOptimalSeq (i : ℕ) :
    psMulCount (psOptimalSeq i) (psOptimalStep (psOptimalSeq i)) = i + 1 := by
  have hm : 2 ≤ psOptimalSeq i :=
    psOptimalSeq_zero ▸ psOptimalSeq_strictMono.monotone (Nat.zero_le i)
  rw [← psPiCost_eq_psMulCount_of_dvd hm (psOptimalStep_dvd_psOptimalSeq i),
    psPiCost_psOptimalSeq]

/-- Floor of the square root on the optimal degree sequence:
`Nat.floor (Real.sqrt (psOptimalSeq i)) = (i + 3) / 2`. -/
@[grind =]
theorem natFloor_sqrt_psOptimalSeq (i : ℕ) :
    Nat.floor (Real.sqrt (psOptimalSeq i)) = (i + 3) / 2 := by
  have hle : (i + 3) / 2 ≤ Nat.floor (Real.sqrt (psOptimalSeq i)) := by
    rw [le_natFloor_sqrt_iff, psOptimalSeq_def, sq]; exact Nat.mul_le_mul_left _ (by omega)
  have hlt : Nat.floor (Real.sqrt (psOptimalSeq i)) < (i + 3) / 2 + 1 := by
    rw [Nat.floor_lt (Real.sqrt_nonneg _), Real.sqrt_lt' (by positivity)]
    norm_cast; rw [psOptimalSeq_def, sq]
    exact Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)
  omega

/-- On the optimal degree sequence, `⌊√m⌋` equals `m / ⌈√m⌉`. -/
theorem natFloor_sqrt_psOptimalSeq_eq_div (i : ℕ) :
    Nat.floor (Real.sqrt (psOptimalSeq i)) = psOptimalSeq i / psOptimalStep (psOptimalSeq i) := by
  rw [natFloor_sqrt_psOptimalSeq, psOptimalStep_psOptimalSeq, psOptimalSeq_def,
    Nat.mul_div_cancel _ (by omega)]

/-- Any degree `m ≥ 2` and step `q ≥ 1` require at least `1` nonscalar multiplication. -/
theorem one_le_psMulCount {m q : ℕ} (hm : 2 ≤ m) (hq : 1 ≤ q) : 1 ≤ psMulCount m q := by
  by_cases hdvd : q ∣ m
  · rw [psMulCount_of_dvd hm hdvd]
    by_cases hq1 : q = 1
    · subst hq1; simp; omega
    · exact Nat.le_add_right_of_le (by omega : 1 ≤ q - 1)
  · rw [psMulCount_of_not_dvd hm hdvd]
    have hq1 : q ≠ 1 := fun h ↦ hdvd (h ▸ one_dvd m)
    exact Nat.le_add_right_of_le (by omega : 1 ≤ q - 1)

private theorem mul_le_optimal_half_prod {q r n : ℕ} (hsum : q + r ≤ n) :
    q * r ≤ (n / 2) * ((n + 1) / 2) := by
  have h4qr : 4 * (q * r) ≤ n ^ 2 := by zify; nlinarith [sq_nonneg ((q : ℤ) - r)]
  rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h0 | h1
  · have hsq : n ^ 2 = 4 * ((n / 2) * ((n + 1) / 2)) := by
      have hn : n = 2 * (n / 2) := by omega
      have hn1 : (n + 1) / 2 = n / 2 := by omega
      rw [hn1]; nlinarith
    omega
  · have hsq : n ^ 2 = 4 * ((n / 2) * ((n + 1) / 2)) + 1 := by
      have hn : n = 2 * (n / 2) + 1 := by omega
      have hn1 : (n + 1) / 2 = n / 2 + 1 := by omega
      rw [hn1]; nlinarith
    omega

/-- **Paterson–Stockmeyer optimality lower bound**: for any `i ≥ 1`, any degree
`m > psOptimalSeq (i - 1)`, and any step size `q ≥ 1`, evaluating a degree-`m` polynomial
requires at least `i + 1` nonscalar multiplications. -/
theorem psMulCount_ge_of_gt_psOptimalSeq {i m q : ℕ} (hi : 1 ≤ i)
    (hm : psOptimalSeq (i - 1) < m) (hq : 1 ≤ q) : i + 1 ≤ psMulCount m q := by
  have hm2 : 2 ≤ m := by
    have h0 : 2 ≤ psOptimalSeq (i - 1) :=
      psOptimalSeq_zero ▸ psOptimalSeq_strictMono.monotone (Nat.zero_le _)
    omega
  by_contra hlt
  have _hle : psMulCount m q ≤ i := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)
  let r : ℕ := if q ∣ m then m / q else m / q + 1
  have hr1 : 1 ≤ r := by
    dsimp [r]; split_ifs with hdvd
    · exact Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hq
    · exact Nat.le_add_left 1 (m / q)
  have hmr : m ≤ q * r := by
    dsimp [r]; split_ifs with hdvd
    · exact (Nat.mul_div_cancel' hdvd).symm.le
    · exact (Nat.lt_mul_div_succ m hq).le
  have hcount : psMulCount m q = (q - 1) + (r - 1) := by
    dsimp [r]; split_ifs with hdvd
    · exact psMulCount_of_dvd hm2 hdvd
    · rw [psMulCount_of_not_dvd hm2 hdvd, Nat.add_sub_cancel]
  have hprod := mul_le_optimal_half_prod (by omega : q + r ≤ i + 2)
  have hseq : ((i + 2) / 2) * ((i + 2 + 1) / 2) = psOptimalSeq (i - 1) := by
    rw [psOptimalSeq_def]
    rw [show (i + 2) / 2 = (i - 1 + 3) / 2 by omega,
      show (i + 2 + 1) / 2 = (i - 1 + 4) / 2 by omega]
  exact absurd (hmr.trans (hprod.trans_eq hseq)) (not_le_of_gt hm)

/-- Upper bound for evaluating any degree `k ≤ psOptimalSeq i` with the optimal step of
`psOptimalSeq i`: at most `i + 1` nonscalar multiplications are used. -/
theorem psMulCount_le_of_le_psOptimalSeq {i k : ℕ} (hk : k ≤ psOptimalSeq i) :
    psMulCount k (psOptimalStep (psOptimalSeq i)) ≤ i + 1 := by
  by_cases hk1 : k ≤ 1
  · rw [psMulCount_of_le_one hk1]; omega
  · have hk2 : 2 ≤ k := by omega
    rw [psOptimalStep_psOptimalSeq]
    have hq0 : 0 < (i + 4) / 2 := by omega
    let d : ℕ := k / ((i + 4) / 2)
    have hdiv_le : d ≤ (i + 3) / 2 := by
      dsimp [d]; rw [Nat.div_le_iff_le_mul_add_pred hq0]
      have hk' : k ≤ ((i + 4) / 2) * ((i + 3) / 2) := by
        rw [mul_comm]; simpa [psOptimalSeq_def] using hk
      omega
    by_cases hdvd : (i + 4) / 2 ∣ k
    · have hd1 : 1 ≤ d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hq0
      rw [psMulCount_of_dvd hk2 hdvd]; change ((i + 4) / 2 - 1) + (d - 1) ≤ i + 1; omega
    · have hdiv_lt : d < (i + 3) / 2 := by
        by_contra hge
        have heq : d = (i + 3) / 2 := by omega
        have hlt : k < ((i + 3) / 2) * ((i + 4) / 2) := by
          refine lt_of_le_of_ne (by simpa [psOptimalSeq_def] using hk) ?_
          intro h; apply hdvd; rw [h]; exact dvd_mul_left _ _
        have hmul_le : ((i + 4) / 2) * d ≤ k := Nat.mul_div_le _ _
        rw [heq, mul_comm] at hmul_le; exact absurd hmul_le (not_le_of_gt hlt)
      rw [psMulCount_of_not_dvd hk2 hdvd]; change ((i + 4) / 2 - 1) + d ≤ i + 1; omega

/-- Exact multiplication-count plateau on `(psOptimalSeq (i - 1), psOptimalSeq i]`: every degree
`k` in this interval uses `i + 1` multiplications with step `psOptimalStep (psOptimalSeq i)`. -/
theorem psMulCount_eq_of_mem_Ioc_psOptimalSeq {i k : ℕ} (hi : 1 ≤ i)
    (hlo : psOptimalSeq (i - 1) < k) (hhi : k ≤ psOptimalSeq i) :
    psMulCount k (psOptimalStep (psOptimalSeq i)) = i + 1 := by
  have hge := psMulCount_ge_of_gt_psOptimalSeq hi hlo (q := psOptimalStep (psOptimalSeq i))
    (by rw [psOptimalStep_psOptimalSeq]; omega)
  have hle := psMulCount_le_of_le_psOptimalSeq hhi
  omega

/-- The optimal step `psOptimalStep k` is constant on `(psOptimalSeq (i - 1), psOptimalSeq i]`.
-/
theorem psOptimalStep_eq_of_mem_Ioc_psOptimalSeq {i k : ℕ} (hi : 1 ≤ i)
    (hlo : psOptimalSeq (i - 1) < k) (hhi : k ≤ psOptimalSeq i) :
    psOptimalStep k = psOptimalStep (psOptimalSeq i) := by
  have hle : psOptimalStep k ≤ (i + 4) / 2 :=
    (psOptimalStep_psOptimalSeq i) ▸ psOptimalStep_mono hhi
  have hlt : (i + 4) / 2 - 1 < psOptimalStep k := by
    rw [lt_psOptimalStep_iff]
    have hsq : ((i + 4) / 2 - 1) ^ 2 ≤ psOptimalSeq (i - 1) := by
      rw [psOptimalSeq_def, sq]; exact Nat.mul_le_mul (by omega) (by omega)
    exact hsq.trans_lt hlo
  rw [psOptimalStep_psOptimalSeq]; omega

/-- Every degree `k ∈ (psOptimalSeq (i - 1), psOptimalSeq i]` achieves exact cost `i + 1` with
its own optimal step `psOptimalStep k = ⌈√k⌉`. -/
theorem psMulCount_psOptimalStep_eq_of_mem_Ioc {i k : ℕ} (hi : 1 ≤ i)
    (hlo : psOptimalSeq (i - 1) < k) (hhi : k ≤ psOptimalSeq i) :
    psMulCount k (psOptimalStep k) = i + 1 := by
  rw [psOptimalStep_eq_of_mem_Ioc_psOptimalSeq hi hlo hhi]
  exact psMulCount_eq_of_mem_Ioc_psOptimalSeq hi hlo hhi

private theorem exists_mem_Ioc_psOptimalSeq {m : ℕ} (hm : 3 ≤ m) :
    ∃ i : ℕ, 1 ≤ i ∧ psOptimalSeq (i - 1) < m ∧ m ≤ psOptimalSeq i := by
  have hbdd : ∃ n : ℕ, m ≤ psOptimalSeq n := by
    refine ⟨2 * m, ?_⟩; rw [psOptimalSeq_def]
    nlinarith [Nat.div_add_mod (2 * m + 3) 2, Nat.mod_lt (2 * m + 3) (by omega : 0 < 2),
      Nat.div_add_mod (2 * m + 4) 2, Nat.mod_lt (2 * m + 4) (by omega : 0 < 2)]
  let i := Nat.find hbdd
  have hi_le : m ≤ psOptimalSeq i := Nat.find_spec hbdd
  have hi_pos : 1 ≤ i := by
    by_contra hi0; have hi_eq : i = 0 := by omega
    rw [hi_eq, psOptimalSeq_zero] at hi_le; omega
  exact ⟨i, hi_pos, Nat.lt_of_not_ge (Nat.find_min hbdd (by omega)), hi_le⟩

/-- **Global optimality of `psOptimalStep m = ⌈√m⌉`**: for all `m` and all step sizes `q ≥ 1`,
`psMulCount m (psOptimalStep m) ≤ psMulCount m q`. -/
theorem psMulCount_psOptimalStep_le (m : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    psMulCount m (psOptimalStep m) ≤ psMulCount m q := by
  rcases lt_trichotomy m 2 with hm2 | rfl | hm2
  · rw [psMulCount_of_le_one (by omega)]; exact Nat.zero_le _
  · have h2 : psOptimalStep 2 = 2 := by
      have h1 : psOptimalStep 2 ≤ 2 := (psOptimalStep_le_iff 2 2).mpr (by norm_num)
      have h0 : 1 < psOptimalStep 2 := (lt_psOptimalStep_iff 2 1).mpr (by norm_num)
      omega
    rw [h2, psMulCount_self]; exact one_le_psMulCount le_rfl hq
  · obtain ⟨i, hi, hlo, hhi⟩ := exists_mem_Ioc_psOptimalSeq hm2
    rw [psMulCount_psOptimalStep_eq_of_mem_Ioc hi hlo hhi]
    exact psMulCount_ge_of_gt_psOptimalSeq hi hlo hq

private theorem nat_div_eq_of_bounds {m q d : ℕ} (hq : 0 < q) (hlo : q * d ≤ m)
    (hhi : m < q * (d + 1)) : m / q = d := by
  rw [mul_comm] at hlo hhi
  exact le_antisymm (Nat.lt_add_one_iff.mp ((Nat.div_lt_iff_lt_mul hq).mpr hhi))
    ((Nat.le_div_iff_mul_le hq).mpr hlo)

private theorem mul_succ_mul_pred (k : ℕ) (hk : 1 ≤ k) : (k + 1) * (k - 1) = k ^ 2 - 1 := by
  cases k with
  | zero => omega
  | succ k' => simp; ring_nf; omega

private theorem not_dvd_of_mul_lt {m q a : ℕ} (hlo : q * a < m) (hhi : m < q * (a + 1)) :
    ¬ q ∣ m := fun ⟨t, ht⟩ ↦ by
  have h1 : q * a < q * t := ht ▸ hlo
  have h2 : q * t < q * (a + 1) := ht ▸ hhi
  have h3 := Nat.lt_of_mul_lt_mul_left h1
  have h4 := Nat.lt_of_mul_lt_mul_left h2
  omega

/-- Equivalence of the two optimal step choices `q = ⌊√m⌋` and `q = ⌈√m⌉`: both require the
exact same number of nonscalar multiplications for every `m : ℕ`. -/
theorem psMulCount_natFloor_sqrt_eq_psOptimalStep (m : ℕ) :
    psMulCount m (Nat.floor (Real.sqrt m)) = psMulCount m (psOptimalStep m) := by
  by_cases hm2 : m ≤ 1
  · rw [psMulCount_of_le_one hm2, psMulCount_of_le_one hm2]
  · have hm : 2 ≤ m := by omega
    let k := Nat.floor (Real.sqrt m)
    have hk1 : 1 ≤ k := (le_natFloor_sqrt_iff m 1).mpr (by omega)
    have hk_sq : k ^ 2 ≤ m := (le_natFloor_sqrt_iff m k).mp le_rfl
    have hm_lt : m < (k + 1) ^ 2 := by
      have := (Nat.floor_lt (Real.sqrt_nonneg m)).mp (Nat.lt_succ_self k)
      rw [Real.sqrt_lt' (by positivity)] at this; exact_mod_cast this
    by_cases heq : m = k ^ 2
    · have hstep : psOptimalStep m = k := by
        have h1 : psOptimalStep m ≤ k := (psOptimalStep_le_iff m k).mpr heq.le
        have h2 : k - 1 < psOptimalStep m := (lt_psOptimalStep_iff m (k - 1)).mpr (by
          rw [heq, sq, sq]; exact Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega))
        omega
      rw [hstep]
    · have hgt : k ^ 2 < m := Nat.lt_of_le_of_ne hk_sq (Ne.symm heq)
      have hstep : psOptimalStep m = k + 1 := by
        have h1 : psOptimalStep m ≤ k + 1 := (psOptimalStep_le_iff m (k + 1)).mpr hm_lt.le
        have h2 : k < psOptimalStep m := (lt_psOptimalStep_iff m k).mpr hgt
        omega
      rw [hstep]
      by_cases hmid : m ≤ k * (k + 1)
      · by_cases heqm : m = k * (k + 1)
        · have hd1 : k ∣ m := ⟨k + 1, by rw [heqm]⟩
          have hd2 : k + 1 ∣ m := ⟨k, by rw [heqm, mul_comm]⟩
          rw [psMulCount_of_dvd hm hd1, psMulCount_of_dvd hm hd2, heqm,
            Nat.mul_div_cancel_left _ hk1, Nat.mul_div_cancel _ (by omega)]; omega
        · have hltm : m < k * (k + 1) := Nat.lt_of_le_of_ne hmid heqm
          have hk2 : 2 ≤ k := by
            by_contra hklt; have hk_eq : k = 1 := by omega
            rw [hk_eq] at hgt hltm; norm_num at hgt hltm; omega
          have hnd1 : ¬ k ∣ m := not_dvd_of_mul_lt (by rw [← sq]; exact hgt) hltm
          have hsub_sq := mul_succ_mul_pred k hk1
          have hnd2 : ¬ (k + 1) ∣ m := by
            refine not_dvd_of_mul_lt (a := k - 1) (by omega) ?_
            rwa [Nat.sub_add_cancel hk1, mul_comm]
          have hdiv1 : m / k = k := nat_div_eq_of_bounds hk1 (by rw [← sq]; exact hk_sq) hltm
          have hdiv2 : m / (k + 1) = k - 1 := by
            refine nat_div_eq_of_bounds (by omega) (by omega) ?_
            rwa [Nat.sub_add_cancel hk1, mul_comm]
          rw [psMulCount_of_not_dvd hm hnd1, psMulCount_of_not_dvd hm hnd2, hdiv1, hdiv2]; omega
      · have hgt' : k * (k + 1) < m := Nat.lt_of_not_ge hmid
        have hnd2 : ¬ (k + 1) ∣ m :=
          not_dvd_of_mul_lt (by rw [mul_comm]; exact hgt') (by rw [← sq]; exact hm_lt)
        have hdiv2 : m / (k + 1) = k := nat_div_eq_of_bounds (by omega)
          (by rw [mul_comm]; exact hgt'.le) (by rw [← sq]; exact hm_lt)
        rw [psMulCount_of_not_dvd hm hnd2, hdiv2]
        by_cases hd1 : k ∣ m
        · have heqm : m = k * (k + 2) := by
            obtain ⟨t, ht⟩ := hd1
            have ht1 : k + 1 < t := Nat.lt_of_mul_lt_mul_left (by rw [← ht]; exact hgt')
            have ht2 : t < k + 3 := Nat.lt_of_mul_lt_mul_left
              (by rw [← ht]; exact hm_lt.trans_le (by nlinarith))
            have ht_eq : t = k + 2 := by omega
            rw [ht, ht_eq]
          rw [psMulCount_of_dvd hm hd1, heqm, Nat.mul_div_cancel_left _ hk1]; omega
        · have hdiv1 : m / k = k + 1 := nat_div_eq_of_bounds hk1 hgt'.le
            (lt_of_le_of_ne (by nlinarith [hm_lt]) fun h ↦ hd1 ⟨k + 2, h⟩)
          rw [psMulCount_of_not_dvd hm hd1, hdiv1]; omega

end MultiplicationCost

/-! ### Truncated $\varphi_1$- and $\exp$-Taylor Polynomials and Remainder Bounds -/

section TaylorAlgebra

variable {A : Type*} [Semiring A] [Algebra ℚ A]

/-- Truncated Taylor polynomial of degree `m` approximating $\varphi_1(x)$:
`phiTaylor m x = ∑ k ∈ Finset.range (m + 1), ((k + 1).factorial : ℚ)⁻¹ • x ^ k`. -/
def phiTaylor (m : ℕ) (x : A) : A :=
  ∑ k ∈ Finset.range (m + 1), ((k + 1).factorial : ℚ)⁻¹ • x ^ k

/-- Definitional unfolding of `phiTaylor`. -/
theorem phiTaylor_def (m : ℕ) (x : A) :
    phiTaylor m x = ∑ k ∈ Finset.range (m + 1), ((k + 1).factorial : ℚ)⁻¹ • x ^ k := by rfl

/-- At degree `m = 0`, `phiTaylor 0 x = 1`. -/
@[simp, grind =]
theorem phiTaylor_zero (x : A) : phiTaylor 0 x = 1 := by simp [phiTaylor_def]

/-- Step-up recurrence for `phiTaylor`. -/
theorem phiTaylor_succ (m : ℕ) (x : A) :
    phiTaylor (m + 1) x = phiTaylor m x + ((m + 2).factorial : ℚ)⁻¹ • x ^ (m + 1) := by
  rw [phiTaylor_def, phiTaylor_def, Finset.sum_range_succ]

/-- Evaluation of `phiTaylor` at `0` equals `1`. -/
@[simp, grind =]
theorem phiTaylor_apply_zero (m : ℕ) : phiTaylor m (0 : A) = 1 := by
  rw [phiTaylor_def, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; rw [zero_pow hk, smul_zero]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h0

/-- Truncated Taylor polynomial of degree `m + 1` approximating $\exp(x)$ via `phiTaylor`:
`expTaylor m x = x * phiTaylor m x + 1`. -/
def expTaylor (m : ℕ) (x : A) : A := x * phiTaylor m x + 1

/-- Definitional unfolding of `expTaylor`. -/
theorem expTaylor_def (m : ℕ) (x : A) : expTaylor m x = x * phiTaylor m x + 1 := by rfl

/-- At `m = 0`, `expTaylor 0 x = x + 1`. -/
@[simp, grind =]
theorem expTaylor_zero (x : A) : expTaylor 0 x = x + 1 := by simp [expTaylor_def]

/-- Evaluation of `expTaylor` at `0` equals `1`. -/
@[simp, grind =]
theorem expTaylor_apply_zero (m : ℕ) : expTaylor m (0 : A) = 1 := by simp [expTaylor_def]

/-- Exact Paterson–Stockmeyer direct-sum evaluation of `phiTaylor`. -/
theorem phiTaylor_eq_psEval (m q : ℕ) (x : A) :
    phiTaylor m x = psEval (fun k : ℕ ↦ ((k + 1).factorial : ℚ)⁻¹) m q x := by
  rw [psEval_eq_sum, phiTaylor_def]

/-- Exact Paterson–Stockmeyer Horner-form evaluation of `phiTaylor`. -/
theorem phiTaylor_eq_psHornerEval (m q : ℕ) (x : A) :
    phiTaylor m x = psHornerEval (fun k : ℕ ↦ ((k + 1).factorial : ℚ)⁻¹) m q x := by
  rw [psHornerEval_eq_sum, phiTaylor_def]

/-- Exact Taylor sum formula for `expTaylor`:
`expTaylor m x = ∑ k ∈ Finset.range (m + 2), (k.factorial : ℚ)⁻¹ • x ^ k`. -/
theorem expTaylor_eq_sum (m : ℕ) (x : A) :
    expTaylor m x = ∑ k ∈ Finset.range (m + 2), (k.factorial : ℚ)⁻¹ • x ^ k := by
  rw [expTaylor_def, phiTaylor_def, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_range_succ']
  have h0 : ((Nat.factorial 0 : ℚ)⁻¹) • x ^ 0 = (1 : A) := by simp
  rw [h0]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Algebra.mul_smul_comm, ← pow_succ']

/-- Step-up recurrence for `expTaylor`. -/
theorem expTaylor_succ (m : ℕ) (x : A) :
    expTaylor (m + 1) x = expTaylor m x + ((m + 2).factorial : ℚ)⁻¹ • x ^ (m + 2) := by
  rw [expTaylor_eq_sum, expTaylor_eq_sum, Finset.sum_range_succ]

/-- Commutation preservation for `phiTaylor`. -/
theorem commute_phiTaylor (m : ℕ) {x y : A} (h : Commute x y) : Commute (phiTaylor m x) y := by
  rw [phiTaylor_def]; exact Commute.sum_left _ _ _ fun k _ ↦ (h.pow_left k).smul_left _

/-- Every element `x` commutes with `phiTaylor m x`. -/
theorem commute_phiTaylor_self (m : ℕ) (x : A) : Commute (phiTaylor m x) x :=
  commute_phiTaylor m (Commute.refl x)

/-- Commutation preservation for `expTaylor`. -/
theorem commute_expTaylor (m : ℕ) {x y : A} (h : Commute x y) : Commute (expTaylor m x) y := by
  rw [expTaylor_def]; exact (h.mul_left (commute_phiTaylor m h)).add_left (Commute.one_left y)

/-- Every element `x` commutes with `expTaylor m x`. -/
theorem commute_expTaylor_self (m : ℕ) (x : A) : Commute (expTaylor m x) x :=
  commute_expTaylor m (Commute.refl x)

end TaylorAlgebra

section TaylorTopological

variable {A : Type*} [Ring A] [TopologicalSpace A] [IsTopologicalRing A] [Algebra ℚ A]

/-- Exact representation `expTaylor m x = NormedSpace.exp x - NormedSpace.expTail (m + 2) x`. -/
theorem expTaylor_eq_sub_expTail (m : ℕ) (x : A) :
    expTaylor m x = NormedSpace.exp x - NormedSpace.expTail (m + 2) x := by
  rw [NormedSpace.expTail_def, expTaylor_eq_sum, sub_sub_cancel]

/-- Exact remainder representation
`NormedSpace.exp x - expTaylor m x = NormedSpace.expTail (m + 2) x`. -/
theorem exp_sub_expTaylor_eq_expTail (m : ℕ) (x : A) :
    NormedSpace.exp x - expTaylor m x = NormedSpace.expTail (m + 2) x := by
  rw [expTaylor_eq_sub_expTail, sub_sub_cancel]

end TaylorTopological

section TaylorNormed

variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ A] [CompleteSpace A]

private theorem hasSum_phiSeries_one_sub_phiTaylor (m : ℕ) (x : A) :
    HasSum (fun k : ℕ ↦ (((k + (m + 2)).factorial : ℚ)⁻¹) • x ^ (k + (m + 1)))
      (phiSeries 1 x - phiTaylor m x) := by
  rw [phiTaylor_def]
  refine (hasSum_nat_add_iff' (m + 1)).mpr ?_
  convert hasSum_phiSeries 1 x using 1

/-- Left $\varphi$-series remainder factorization for `phiTaylor`:
`phiSeries 1 x - phiTaylor m x = x ^ (m + 1) * phiSeries (m + 2) x`. -/
theorem phiSeries_one_sub_phiTaylor (m : ℕ) (x : A) :
    phiSeries 1 x - phiTaylor m x = x ^ (m + 1) * phiSeries (m + 2) x := by
  have h2 : HasSum (fun k : ℕ ↦ (((k + (m + 2)).factorial : ℚ)⁻¹) • x ^ (k + (m + 1)))
      (x ^ (m + 1) * phiSeries (m + 2) x) :=
    ((hasSum_phiSeries (m + 2) x).mul_left (x ^ (m + 1))).congr_fun fun k ↦ by
      rw [Algebra.mul_smul_comm, ← pow_add, add_comm (m + 1) k]
  exact (hasSum_phiSeries_one_sub_phiTaylor m x).unique h2

/-- Right $\varphi$-series remainder factorization for `phiTaylor`:
`phiSeries 1 x - phiTaylor m x = phiSeries (m + 2) x * x ^ (m + 1)`. -/
theorem phiSeries_one_sub_phiTaylor_eq_mul_pow (m : ℕ) (x : A) :
    phiSeries 1 x - phiTaylor m x = phiSeries (m + 2) x * x ^ (m + 1) := by
  rw [phiSeries_one_sub_phiTaylor, ((commute_phiSeries_self (m + 2) x).pow_right (m + 1)).eq]

/-- Remainder linkage between `phiTaylor` and `NormedSpace.expTail`:
`x * (phiSeries 1 x - phiTaylor m x) = NormedSpace.expTail (m + 2) x`. -/
theorem mul_phiSeries_one_sub_phiTaylor (m : ℕ) (x : A) :
    x * (phiSeries 1 x - phiTaylor m x) = NormedSpace.expTail (m + 2) x := by
  rw [phiSeries_one_sub_phiTaylor, ← mul_assoc, ← pow_succ',
    NormedSpace.expTail_eq_pow_mul_phiSeries]

/-- Banach-algebra norm error bound for `phiTaylor`:
`‖phiSeries 1 x - phiTaylor m x‖ ≤ Real.exp ‖x‖ * (‖x‖ ^ (m + 1) / ((m + 2).factorial : ℝ))`. -/
theorem norm_phiSeries_one_sub_phiTaylor_le (m : ℕ) (x : A) :
    ‖phiSeries 1 x - phiTaylor m x‖ ≤
      Real.exp ‖x‖ * (‖x‖ ^ (m + 1) / ((m + 2).factorial : ℝ)) := by
  have hhas := hasSum_phiSeries_one_sub_phiTaylor m x
  have hle (k : ℕ) :
      ‖(((k + (m + 2)).factorial : ℚ)⁻¹) • x ^ (k + (m + 1))‖ ≤
        (‖x‖ ^ k / (k.factorial : ℝ)) * (‖x‖ ^ (m + 1) / ((m + 2).factorial : ℝ)) := by
    have hfac : (k.factorial : ℝ) * ((m + 2).factorial : ℝ) ≤ ((k + (m + 2)).factorial : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
        (Nat.factorial_mul_factorial_dvd_factorial_add k (m + 2))
    rw [norm_smul, norm_inv, ← Rat.norm_cast_real, Rat.cast_natCast, Real.norm_natCast,
      inv_mul_eq_div, div_mul_div_comm, ← pow_add]
    calc ‖x ^ (k + (m + 1))‖ / ((k + (m + 2)).factorial : ℝ)
        ≤ ‖x‖ ^ (k + (m + 1)) / ((k + (m + 2)).factorial : ℝ) :=
          div_le_div_of_nonneg_right (norm_pow_le' x (Nat.succ_pos _)) (Nat.cast_nonneg _)
      _ ≤ ‖x‖ ^ (k + (m + 1)) / ((k.factorial : ℝ) * ((m + 2).factorial : ℝ)) :=
          div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg x) _) (by positivity) hfac
  have hdom : Summable fun k : ℕ ↦
      (‖x‖ ^ k / (k.factorial : ℝ)) * (‖x‖ ^ (m + 1) / ((m + 2).factorial : ℝ)) :=
    (Real.summable_pow_div_factorial ‖x‖).mul_right _
  have hnsum : Summable fun k : ℕ ↦ ‖(((k + (m + 2)).factorial : ℚ)⁻¹) • x ^ (k + (m + 1))‖ :=
    hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  calc ‖phiSeries 1 x - phiTaylor m x‖
      = ‖∑' k : ℕ, (((k + (m + 2)).factorial : ℚ)⁻¹) • x ^ (k + (m + 1))‖ := by rw [hhas.tsum_eq]
    _ ≤ ∑' k : ℕ, ‖(((k + (m + 2)).factorial : ℚ)⁻¹) • x ^ (k + (m + 1))‖ :=
          norm_tsum_le_tsum_norm hnsum
    _ ≤ ∑' k : ℕ, (‖x‖ ^ k / (k.factorial : ℝ)) * (‖x‖ ^ (m + 1) / ((m + 2).factorial : ℝ)) :=
          hnsum.tsum_le_tsum hle hdom
    _ = (∑' k : ℕ, ‖x‖ ^ k / (k.factorial : ℝ)) * (‖x‖ ^ (m + 1) / ((m + 2).factorial : ℝ)) :=
          tsum_mul_right
    _ = Real.exp ‖x‖ * (‖x‖ ^ (m + 1) / ((m + 2).factorial : ℝ)) := by
          rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private theorem isBigO_nhds_zero_of_exp_bound {E : Type*} [NormedRing E] (f : E → E) (d c : ℕ)
    (hbound : ∀ x : E, ‖f x‖ ≤ Real.exp ‖x‖ * (‖x‖ ^ d / (c.factorial : ℝ))) :
    f =O[𝓝 (0 : E)] fun x ↦ ‖x‖ ^ d := by
  refine IsBigO.of_bound (Real.exp 1 / (c.factorial : ℝ)) ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : E) zero_lt_one] with x hx
  rw [mem_closedBall_zero_iff] at hx
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) d)]
  calc ‖f x‖
      ≤ Real.exp ‖x‖ * (‖x‖ ^ d / (c.factorial : ℝ)) := hbound x
    _ ≤ Real.exp 1 * (‖x‖ ^ d / (c.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx) (by positivity)
    _ = (Real.exp 1 / (c.factorial : ℝ)) * ‖x‖ ^ d := by ring

/-- Local `𝓝 0` truncation asymptotics for `phiTaylor`:
`phiSeries 1 x - phiTaylor m x = O(‖x‖ ^ (m + 1))` as `x → 0`. -/
theorem isBigO_phiSeries_one_sub_phiTaylor (m : ℕ) :
    (fun x : A ↦ phiSeries 1 x - phiTaylor m x) =O[𝓝 0] fun x ↦ ‖x‖ ^ (m + 1) :=
  isBigO_nhds_zero_of_exp_bound (fun x : A ↦ phiSeries 1 x - phiTaylor m x) (m + 1) (m + 2)
    (norm_phiSeries_one_sub_phiTaylor_le m)

/-- Banach-algebra norm error bound for `expTaylor`:
`‖NormedSpace.exp x - expTaylor m x‖ ≤ Real.exp ‖x‖ * (‖x‖ ^ (m + 2) / ((m + 2).factorial : ℝ))`.
-/
theorem norm_exp_sub_expTaylor_le (m : ℕ) (x : A) :
    ‖NormedSpace.exp x - expTaylor m x‖ ≤
      Real.exp ‖x‖ * (‖x‖ ^ (m + 2) / ((m + 2).factorial : ℝ)) := by
  rw [exp_sub_expTaylor_eq_expTail]; exact NormedSpace.norm_expTail_succ_le (m + 1) x

/-- Local `𝓝 0` truncation asymptotics for `expTaylor`:
`NormedSpace.exp x - expTaylor m x = O(‖x‖ ^ (m + 2))` as `x → 0`. -/
theorem isBigO_exp_sub_expTaylor (m : ℕ) :
    (fun x : A ↦ NormedSpace.exp x - expTaylor m x) =O[𝓝 0] fun x ↦ ‖x‖ ^ (m + 2) :=
  isBigO_nhds_zero_of_exp_bound (fun x : A ↦ NormedSpace.exp x - expTaylor m x) (m + 2) (m + 2)
    (norm_exp_sub_expTaylor_le m)

end TaylorNormed

section MatrixTaylorNormed

variable {ι R : Type*} [Fintype ι] [DecidableEq ι]
  [NormedRing R] [NormedAlgebra ℚ R] [CompleteSpace R]

/-- Norm-instance-free matrix factorization of the `phiTaylor` remainder:
`phiSeries 1 M - phiTaylor m M = M ^ (m + 1) * phiSeries (m + 2) M`. -/
theorem matrix_phiSeries_one_sub_phiTaylor (m : ℕ) (M : Matrix ι ι R) :
    phiSeries 1 M - phiTaylor m M = M ^ (m + 1) * phiSeries (m + 2) M :=
  open scoped Matrix.Norms.Operator in phiSeries_one_sub_phiTaylor m M

/-- Norm-instance-free matrix remainder linkage between `phiTaylor` and `NormedSpace.expTail`:
`M * (phiSeries 1 M - phiTaylor m M) = NormedSpace.expTail (m + 2) M`. -/
theorem matrix_mul_phiSeries_one_sub_phiTaylor (m : ℕ) (M : Matrix ι ι R) :
    M * (phiSeries 1 M - phiTaylor m M) = NormedSpace.expTail (m + 2) M :=
  open scoped Matrix.Norms.Operator in mul_phiSeries_one_sub_phiTaylor m M

end MatrixTaylorNormed

/-! ### Nontrivial `Fin 2` and `m = 5` Separation Witnesses -/

section Witnesses

private def fibStepMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 0 else 1

/-- Nontrivial `Fin 2` witness on a non-diagonal, non-triangular `2 × 2` matrix:
Paterson–Stockmeyer Horner evaluation at `m = 4, q = psOptimalStep 4 = 2` matches `phiTaylor 4`,
strictly reduces multiplication count compared to standard Horner (`2 < 3`), produces a nonzero
off-diagonal entry, and has strictly nonzero exponential truncation error
`expTaylor 4 A ≠ NormedSpace.exp A`. -/
theorem exists_nonDiag_psHornerEval_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A 0 1 ≠ 0 ∧ A 1 0 ≠ 0 ∧
      psHornerEval (fun k : ℕ ↦ ((k + 1).factorial : ℚ)⁻¹) 4 (psOptimalStep 4) A = phiTaylor 4 A ∧
      psMulCount 4 (psOptimalStep 4) < psMulCount 4 1 ∧
      phiTaylor 4 A 0 1 ≠ 0 ∧
      expTaylor 4 A ≠ NormedSpace.exp A := by
  have hstep : psOptimalStep 4 = 2 := by
    have h4 : 4 = psOptimalSeq 1 := by norm_num [psOptimalSeq_def]
    rw [h4, psOptimalStep_psOptimalSeq]
  have hnonneg : ∀ (k : ℕ) (i j : Fin 2), 0 ≤ (fibStepMat ^ k) i j := by
    intro k; induction k with
    | zero => intro i j; fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      intro i j; rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_nonneg fun l _ ↦ mul_nonneg (ih i l) ?_
      fin_cases l <;> fin_cases j <;> norm_num [fibStepMat]
  have hpow_ge : ∀ (k : ℕ), 1 ≤ (fibStepMat ^ (k + 1)) 1 1 := by
    intro k; induction k with
    | zero => simp [fibStepMat]
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
      have h0 := mul_nonneg (hnonneg (k + 1) 1 0) (by norm_num [fibStepMat] : 0 ≤ fibStepMat 0 1)
      have h1 : 1 ≤ (fibStepMat ^ (k + 1)) 1 1 * fibStepMat 1 1 := by simpa [fibStepMat] using ih
      linarith
  have hexp_ne : expTaylor 4 fibStepMat ≠ NormedSpace.exp fibStepMat := by
    intro heq
    have htail : NormedSpace.expTail 6 fibStepMat = 0 := by
      rw [← exp_sub_expTaylor_eq_expTail 4 fibStepMat, heq, sub_self]
    have hsum : HasSum (fun k : ℕ ↦ (((k + 6).factorial : ℚ)⁻¹) • (fibStepMat ^ (k + 6)) 1 1)
        ((NormedSpace.expTail 6 fibStepMat) 1 1) := by
      let e : Matrix (Fin 2) (Fin 2) ℝ →+ ℝ :=
        { toFun := fun M ↦ M 1 1, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
      have he_apply : ∀ M, e M = M 1 1 := fun _ ↦ rfl
      simpa only [Function.comp_def, he_apply, Matrix.smul_apply] using
        (NormedSpace.matrix_hasSum_expTail 6 fibStepMat).map e (continuous_id.matrix_elem 1 1)
    have hpos_term : (0 : ℝ) < (((0 + 6).factorial : ℚ)⁻¹) • (fibStepMat ^ (0 + 6)) 1 1 := by
      rw [Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
      exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _)))
        (lt_of_lt_of_le zero_lt_one (hpow_ge 5))
    have hnn_term : ∀ k : ℕ, 0 ≤ (((k + 6).factorial : ℚ)⁻¹) • (fibStepMat ^ (k + 6)) 1 1 := by
      intro k; rw [Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hnonneg (k + 6) 1 1)
    have hpos_sum : 0 < (NormedSpace.expTail 6 fibStepMat) 1 1 :=
      (lt_of_lt_of_le hpos_term (hsum.summable.le_tsum 0 fun k _ ↦ hnn_term k)).trans_eq
        hsum.tsum_eq
    rw [htail, Matrix.zero_apply] at hpos_sum; exact lt_irrefl (0 : ℝ) hpos_sum
  have hphi_01 : phiTaylor 4 fibStepMat 0 1 ≠ 0 := by
    rw [phiTaylor_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Matrix.add_apply, Matrix.smul_apply, pow_zero, Matrix.one_apply, zero_ne_one, ↓reduceIte,
      smul_zero, pow_one, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
    have h2 := hnonneg 2 0 1; have h3 := hnonneg 3 0 1; have h4 := hnonneg 4 0 1
    have h1 : fibStepMat 0 1 = 1 := by simp [fibStepMat]
    norm_num [h1]; nlinarith
  refine ⟨fibStepMat, by simp [fibStepMat], by simp [fibStepMat],
    (phiTaylor_eq_psHornerEval 4 (psOptimalStep 4) fibStepMat).symm, ?_, hphi_01, hexp_ne⟩
  rw [hstep, psMulCount_one_right, psMulCount_of_dvd (by norm_num) (by norm_num)]; norm_num

private theorem natFloor_sqrt_five : Nat.floor (Real.sqrt 5) = 2 := by
  have hlo : 2 ≤ Nat.floor (Real.sqrt 5) := (le_natFloor_sqrt_iff 5 2).mpr (by norm_num)
  have hhi : Nat.floor (Real.sqrt 5) < 3 := by
    rw [Nat.floor_lt (Real.sqrt_nonneg _), Real.sqrt_lt' (by positivity)]; norm_num
  omega

private theorem psOptimalStep_five : psOptimalStep 5 = 3 := by
  have hhi : psOptimalStep 5 ≤ 3 := (psOptimalStep_le_iff 5 3).mpr (by norm_num)
  have hlo : 2 < psOptimalStep 5 := (lt_psOptimalStep_iff 5 2).mpr (by norm_num)
  omega

/-- Separation witness at `m = 5 ∉ 𝕄`:
`Nat.floor (Real.sqrt 5) = 2 ≠ 1 = 5 / Nat.ceil (Real.sqrt 5)`,
showing that `⌊√m⌋` and `⌊m / ⌈√m⌉⌋` diverge outside the optimal sequence `psOptimalSeq`. -/
theorem natFloor_sqrt_five_ne_div_ceil_sqrt_five :
    Nat.floor (Real.sqrt 5) ≠ 5 / Nat.ceil (Real.sqrt 5) := by
  rw [natFloor_sqrt_five, show Nat.ceil (Real.sqrt 5) = psOptimalStep 5 from rfl,
    psOptimalStep_five]; norm_num

/-- Cost-formula separation witness at `m = 5 ∉ 𝕄`: the unadjusted formula `psPiCost 5 = 2`
undercounts the true nonscalar multiplication count `psMulCount 5 (psOptimalStep 5) = 3` by `1`
because `⌈√5⌉ = 3` does not divide `5`, while `⌊√5⌋ = 2` and `⌈√5⌉ = 3` achieve the same optimal
cost `3`. -/
theorem psPiCost_five_ne_psMulCount_five :
    psPiCost 5 ≠ psMulCount 5 (psOptimalStep 5) ∧
      psMulCount 5 (Nat.floor (Real.sqrt 5)) = psMulCount 5 (psOptimalStep 5) := by
  refine ⟨?_, psMulCount_natFloor_sqrt_eq_psOptimalStep 5⟩
  rw [psPiCost_def, ← psOptimalStep_def, psOptimalStep_five,
    psMulCount_of_not_dvd (by norm_num) (by norm_num)]; norm_num

end Witnesses

end PaperLib.NumericalAnalysis
