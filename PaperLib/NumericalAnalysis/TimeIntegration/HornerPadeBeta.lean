module

public import PaperLib.NumericalAnalysis.TimeIntegration.PadeCayleySymplectic
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Horner Evaluation, Iterative Padé–Cayley Beta Algorithms, and Low-Order Expansions

This module formalizes Horner's polynomial evaluation rule over semirings, the parallel (`P-FSIA`)
and alternative (`A-FSIA`) iterative recurrences for the diagonal Padé even/odd polynomial
coefficients $a^\ell_j$ and $b^\ell_j$ and the Padé–Cayley scaling parameter
$\beta(\ell, c) = n_\ell(-c) / d_\ell(-c)$, equivalence proofs showing that both algorithms
compute `Matrix.padeCayleyBeta l c` for every order $\ell \ge 1$, explicit rational formulas and
$\mathcal{O}(c^7)$ Taylor expansions at $c = 0$ for $1 \le \ell \le 6$, pole-free positivity
intervals
for $d_\ell(-c)$, the small-$c$ limit $\beta(\ell, c) \to 1/2$ as $c \to 0$, and non-degenerate
positive and negative witnesses.

## Main declarations

* `Matrix.hornerEval`, `Matrix.hornerEval_eq_sum`: Horner's nested evaluation algorithm over any
  semiring `[Semiring A]` and proof of equivalence with $\sum_{i=0}^s c_i x^i$ over any
  commutative semiring `[CommSemiring A]`.
* `Matrix.pFsiaCoeffA`, `Matrix.pFsiaCoeffB`, `Matrix.pFsiaGenBeta`,
  `Matrix.pFsiaGenBeta_eq_padeCayleyBeta`: parallel iterative algorithm (`P-FSIA`) and proof that
  it equals `Matrix.padeCayleyBeta l c` for every $\ell \ge 1$.
* `Matrix.aFsiaStep`, `Matrix.aFsiaCoeffB`, `Matrix.aFsiaCoeffA`, `Matrix.aFsiaFullCoeffB`,
  `Matrix.aFsiaGenBeta`, `Matrix.aFsiaGenBeta_eq_padeCayleyBeta`: alternative single-loop iterative
  algorithm (`A-FSIA`) and proof that it equals `Matrix.padeCayleyBeta l c` for every $\ell \ge 1$.
* `Matrix.padeCayleyBeta_one` through `Matrix.padeCayleyBeta_six`: explicit rational formulas for
  $\beta(\ell, c)$ ($1 \le \ell \le 6$).
* `Matrix.padeEvenPoly_one_pos` through `Matrix.padeEvenPoly_six_pos`,
  `Matrix.padeEvenPoly_four_pos_exact`: strict positivity of $d_\ell(-c)$ on pole-free domains for
  $1 \le \ell \le 6$, including the exact interval $[0, 90 - 2\sqrt{1605})$ for $\ell = 4$.
* `Matrix.padeCayleyBeta_one_taylor` through `Matrix.padeCayleyBeta_six_taylor`: sixth-order
  $\mathcal{O}(c^7)$ Taylor expansions of $\beta(\ell, c)$ at $c = 0$ for $1 \le \ell \le 6$.
* `Matrix.padeCayleyBeta_zero_val`, `Matrix.padeCayleyBeta_tendsto_half`: boundary value
  $\beta(\ell, 0) = 1/2$ and limit $\lim_{c \to 0} \beta(\ell, c) = 1/2$ for $\ell \ge 1$.
* `Matrix.witness_pFsia_aFsia_eq_four`, `Matrix.witness_padeEvenPoly_four_pole_exceeded`:
  non-degenerate positive agreement witness at $\ell = 4, c = 2$ and sharpness counterexample at
  $c = 9.87509754$ for the $\ell = 4$ denominator pole.
-/

@[expose] public section

open scoped BigOperators Topology

namespace Matrix

/-! ### Horner's Rule for Polynomial Evaluation -/

section Horner

/-- Horner's nested evaluation loop for $\sum_{i=0}^s c_i x^i$ over any semiring, initializing
with $c_s$ and updating $\mathrm{acc} \mapsto \mathrm{acc} \cdot x + c_{s - (i + 1)}$ for
$i = 0, \dots, s - 1$. -/
def hornerEval {A : Type*} [Semiring A] (coeffs : ℕ → A) (s : ℕ) (x : A) : A :=
  Nat.rec (coeffs s) (fun i acc ↦ acc * x + coeffs (s - (i + 1))) s

/-- Definitional unfolding of `Matrix.hornerEval`. -/
lemma hornerEval_def {A : Type*} [Semiring A] (coeffs : ℕ → A) (s : ℕ) (x : A) :
    hornerEval coeffs s x =
      Nat.rec (coeffs s) (fun i acc ↦ acc * x + coeffs (s - (i + 1))) s := rfl

/-- Base case of `Matrix.hornerEval` at degree `0`. -/
@[simp]
lemma hornerEval_zero {A : Type*} [Semiring A] (coeffs : ℕ → A) (x : A) :
    hornerEval coeffs 0 x = coeffs 0 := rfl

/-- Step identity of `Matrix.hornerEval` at degree `s + 1`. -/
lemma hornerEval_succ {A : Type*} [Semiring A] (coeffs : ℕ → A) (s : ℕ) (x : A) :
    hornerEval coeffs (s + 1) x =
      hornerEval (fun i ↦ coeffs (i + 1)) s x * x + coeffs 0 := by
  have hgen : ∀ k : ℕ, k ≤ s →
      Nat.rec (motive := fun _ ↦ A) (coeffs (s + 1))
        (fun i acc ↦ acc * x + coeffs (s + 1 - (i + 1))) k =
      Nat.rec (motive := fun _ ↦ A) (coeffs (s + 1))
        (fun i acc ↦ acc * x + coeffs ((s - (i + 1)) + 1)) k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk' : k ≤ s := Nat.le_of_succ_le hk
      simp only [ih hk']
      congr 2
      omega
  calc
    hornerEval coeffs (s + 1) x
        = Nat.rec (motive := fun _ ↦ A) (coeffs (s + 1))
            (fun i acc ↦ acc * x + coeffs (s + 1 - (i + 1))) s * x + coeffs 0 := by
          simp [hornerEval_def]
    _ = Nat.rec (motive := fun _ ↦ A) (coeffs (s + 1))
          (fun i acc ↦ acc * x + coeffs ((s - (i + 1)) + 1)) s * x + coeffs 0 := by
          rw [hgen s le_rfl]
    _ = hornerEval (fun i ↦ coeffs (i + 1)) s x * x + coeffs 0 := rfl

/-- Correctness of Horner's evaluation algorithm over any commutative semiring:
`hornerEval coeffs s x = ∑ i ∈ Finset.range (s + 1), coeffs i * x ^ i`. -/
theorem hornerEval_eq_sum {A : Type*} [CommSemiring A] (coeffs : ℕ → A) (s : ℕ) (x : A) :
    hornerEval coeffs s x = ∑ i ∈ Finset.range (s + 1), coeffs i * x ^ i := by
  induction s generalizing coeffs with
  | zero => simp [hornerEval_zero]
  | succ s ih =>
    rw [hornerEval_succ, ih (fun i ↦ coeffs (i + 1)), Finset.sum_mul]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ]
    ring

end Horner

/-! ### Parallel Iterative Method (`P-FSIA`) -/

section ParallelIterative

/-- Parallel iterative recurrence for the odd-power coefficients $a^\ell_j$:
$a^\ell_0 = \frac{1}{2}$ and $a^\ell_{j+1} = a^\ell_j \eta^\ell_{2j+1} \eta^\ell_{2j+2}$. -/
noncomputable def pFsiaCoeffA (l : ℕ) : ℕ → ℝ
  | 0 => 1 / 2
  | j + 1 => pFsiaCoeffA l j * padeEta l (2 * j + 1) * padeEta l (2 * j + 2)

/-- Base case of `Matrix.pFsiaCoeffA` at index `0`. -/
@[simp]
lemma pFsiaCoeffA_zero (l : ℕ) : pFsiaCoeffA l 0 = 1 / 2 := rfl

/-- Step identity of `Matrix.pFsiaCoeffA` at index `j + 1`. -/
@[simp]
lemma pFsiaCoeffA_succ (l j : ℕ) :
    pFsiaCoeffA l (j + 1) =
      pFsiaCoeffA l j * padeEta l (2 * j + 1) * padeEta l (2 * j + 2) := rfl

/-- Parallel iterative recurrence for the even-power coefficients $b^\ell_j$:
$b^\ell_0 = 1$ and $b^\ell_{j+1} = b^\ell_j \eta^\ell_{2j} \eta^\ell_{2j+1}$. -/
noncomputable def pFsiaCoeffB (l : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => pFsiaCoeffB l j * padeEta l (2 * j) * padeEta l (2 * j + 1)

/-- Base case of `Matrix.pFsiaCoeffB` at index `0`. -/
@[simp]
lemma pFsiaCoeffB_zero (l : ℕ) : pFsiaCoeffB l 0 = 1 := rfl

/-- Step identity of `Matrix.pFsiaCoeffB` at index `j + 1`. -/
@[simp]
lemma pFsiaCoeffB_succ (l j : ℕ) :
    pFsiaCoeffB l (j + 1) =
      pFsiaCoeffB l j * padeEta l (2 * j) * padeEta l (2 * j + 1) := rfl

/-- For every $\ell \ge 1$ and $j \in \mathbb{N}$, the parallel recurrence `Matrix.pFsiaCoeffA l j`
equals the closed-form product `Matrix.padeOddCoeff l j`. -/
theorem pFsiaCoeffA_eq_padeOddCoeff {l : ℕ} (hl : 1 ≤ l) (j : ℕ) :
    pFsiaCoeffA l j = padeOddCoeff l j := by
  induction j with
  | zero =>
    rw [pFsiaCoeffA_zero, padeOddCoeff_zero hl]
  | succ j ih =>
    rw [pFsiaCoeffA_succ, ih, padeOddCoeff_def, padeOddCoeff_def,
      show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by omega]
    conv_rhs => rw [Finset.prod_range_succ, Finset.prod_range_succ]

/-- For every $\ell, j \in \mathbb{N}$, the parallel recurrence `Matrix.pFsiaCoeffB l j` equals the
closed-form product `Matrix.padeEvenCoeff l j`. -/
theorem pFsiaCoeffB_eq_padeEvenCoeff (l j : ℕ) :
    pFsiaCoeffB l j = padeEvenCoeff l j := by
  induction j with
  | zero =>
    rw [pFsiaCoeffB_zero, padeEvenCoeff_zero]
  | succ j ih =>
    rw [pFsiaCoeffB_succ, ih, padeEvenCoeff_def, padeEvenCoeff_def,
      show 2 * (j + 1) = (2 * j) + 1 + 1 by omega,
      Finset.prod_range_succ, Finset.prod_range_succ]

/-- Parallel Fast and Stable Iterative Algorithm (`P-FSIA`) for computing $\beta(\ell, c)$
from $\ell \ge 1$ and $c \in \mathbb{R}$. -/
noncomputable def pFsiaGenBeta (l : ℕ) (c : ℝ) : ℝ :=
  let s₁ := (l - 1) / 2
  let s₂ := l / 2
  let n := hornerEval (pFsiaCoeffA l) s₁ (-c)
  let d := hornerEval (pFsiaCoeffB l) s₂ (-c)
  n / d

/-- Definitional unfolding of `Matrix.pFsiaGenBeta`. -/
lemma pFsiaGenBeta_def (l : ℕ) (c : ℝ) :
    pFsiaGenBeta l c =
      hornerEval (pFsiaCoeffA l) ((l - 1) / 2) (-c) /
        hornerEval (pFsiaCoeffB l) (l / 2) (-c) := rfl

/-- Correctness of `Matrix.pFsiaGenBeta`: for every order $\ell \ge 1$ and $c \in \mathbb{R}$,
`pFsiaGenBeta l c = padeCayleyBeta l c`. -/
theorem pFsiaGenBeta_eq_padeCayleyBeta {l : ℕ} (hl : 1 ≤ l) (c : ℝ) :
    pFsiaGenBeta l c = padeCayleyBeta l c := by
  have hs1 : (l - 1) / 2 + 1 = (l + 1) / 2 := by omega
  rw [pFsiaGenBeta_def, hornerEval_eq_sum, hornerEval_eq_sum, hs1, padeCayleyBeta_def,
    padeOddPoly_def, padeEvenPoly_def]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pFsiaCoeffA_eq_padeOddCoeff hl j]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pFsiaCoeffB_eq_padeEvenCoeff l j]

end ParallelIterative

/-! ### Alternative Iterative Method (`A-FSIA`) -/

section AlternativeIterative

/-- Single-loop coupled state `(b^\ell_j, a^\ell_j)` for the alternative iterative method:
$(b^\ell_0, a^\ell_0) = (1, 1/2)$, $b^\ell_{j+1} = a^\ell_j \eta^\ell_{2j+1}$, and
$a^\ell_{j+1} = b^\ell_{j+1} \eta^\ell_{2j+2}$. -/
noncomputable def aFsiaStep (l : ℕ) : ℕ → ℝ × ℝ
  | 0 => (1, 1 / 2)
  | j + 1 =>
    let prev := aFsiaStep l j
    let bNext := prev.2 * padeEta l (2 * j + 1)
    let aNext := bNext * padeEta l (2 * j + 2)
    (bNext, aNext)

/-- Base case of `Matrix.aFsiaStep` at index `0`. -/
@[simp]
lemma aFsiaStep_zero (l : ℕ) : aFsiaStep l 0 = (1, 1 / 2) := rfl

/-- Step identity of `Matrix.aFsiaStep` at index `j + 1`. -/
lemma aFsiaStep_succ (l j : ℕ) :
    aFsiaStep l (j + 1) =
      ( (aFsiaStep l j).2 * padeEta l (2 * j + 1),
        ((aFsiaStep l j).2 * padeEta l (2 * j + 1)) * padeEta l (2 * j + 2) ) := rfl

/-- Coefficient $b^\ell_j$ produced by the alternative iterative recurrence. -/
noncomputable def aFsiaCoeffB (l j : ℕ) : ℝ :=
  (aFsiaStep l j).1

/-- Definitional unfolding of `Matrix.aFsiaCoeffB`. -/
lemma aFsiaCoeffB_def (l j : ℕ) : aFsiaCoeffB l j = (aFsiaStep l j).1 := rfl

/-- Coefficient $a^\ell_j$ produced by the alternative iterative recurrence. -/
noncomputable def aFsiaCoeffA (l j : ℕ) : ℝ :=
  (aFsiaStep l j).2

/-- Definitional unfolding of `Matrix.aFsiaCoeffA`. -/
lemma aFsiaCoeffA_def (l j : ℕ) : aFsiaCoeffA l j = (aFsiaStep l j).2 := rfl

/-- Simultaneous equivalence of `(aFsiaCoeffB l j, aFsiaCoeffA l j)` with
`(padeEvenCoeff l j, padeOddCoeff l j)` for every $\ell \ge 1$ and $j \in \mathbb{N}$. -/
theorem aFsiaStep_eq_prod {l : ℕ} (hl : 1 ≤ l) (j : ℕ) :
    aFsiaStep l j = (padeEvenCoeff l j, padeOddCoeff l j) := by
  induction j with
  | zero =>
    rw [aFsiaStep_zero, padeEvenCoeff_zero, padeOddCoeff_zero hl]
  | succ j ih =>
    rw [aFsiaStep_succ, ih]
    have hb : padeOddCoeff l j * padeEta l (2 * j + 1) = padeEvenCoeff l (j + 1) := by
      rw [padeOddCoeff_def, padeEvenCoeff_def, show 2 * (j + 1) = (2 * j + 1) + 1 by omega]
      conv_rhs => rw [Finset.prod_range_succ]
    have ha : padeEvenCoeff l (j + 1) * padeEta l (2 * j + 2) = padeOddCoeff l (j + 1) := by
      rw [padeEvenCoeff_def, padeOddCoeff_def, show 2 * (j + 1) + 1 = (2 * (j + 1)) + 1 by omega]
      conv_rhs => rw [Finset.prod_range_succ]
      congr 2
    rw [hb, ha]

/-- Equivalence of `Matrix.aFsiaCoeffB l j` with `Matrix.padeEvenCoeff l j` for $\ell \ge 1$. -/
lemma aFsiaCoeffB_eq_padeEvenCoeff {l : ℕ} (hl : 1 ≤ l) (j : ℕ) :
    aFsiaCoeffB l j = padeEvenCoeff l j := by
  simp [aFsiaCoeffB_def, aFsiaStep_eq_prod hl j]

/-- Equivalence of `Matrix.aFsiaCoeffA l j` with `Matrix.padeOddCoeff l j` for $\ell \ge 1$. -/
lemma aFsiaCoeffA_eq_padeOddCoeff {l : ℕ} (hl : 1 ≤ l) (j : ℕ) :
    aFsiaCoeffA l j = padeOddCoeff l j := by
  simp [aFsiaCoeffA_def, aFsiaStep_eq_prod hl j]

/-- Full coefficient sequence $b^\ell_j$ in `Matrix.aFsiaGenBeta`, including the extra step
$b^\ell_{s_2} = a^\ell_{s_1} \eta^\ell_{2s_1 + 1}$ when $\ell$ is even. -/
noncomputable def aFsiaFullCoeffB (l j : ℕ) : ℝ :=
  let s₁ := (l - 1) / 2
  let s₂ := l / 2
  if l % 2 = 0 ∧ j = s₂ then
    aFsiaCoeffA l s₁ * padeEta l (2 * s₁ + 1)
  else
    aFsiaCoeffB l j

/-- Definitional unfolding of `Matrix.aFsiaFullCoeffB`. -/
lemma aFsiaFullCoeffB_def (l j : ℕ) :
    aFsiaFullCoeffB l j =
      if l % 2 = 0 ∧ j = l / 2 then
        aFsiaCoeffA l ((l - 1) / 2) * padeEta l (2 * ((l - 1) / 2) + 1)
      else
        aFsiaCoeffB l j := rfl

/-- Equivalence of `Matrix.aFsiaFullCoeffB l j` with `Matrix.padeEvenCoeff l j` for
$\ell \ge 1$. -/
lemma aFsiaFullCoeffB_eq_padeEvenCoeff {l : ℕ} (hl : 1 ≤ l) (j : ℕ) :
    aFsiaFullCoeffB l j = padeEvenCoeff l j := by
  rw [aFsiaFullCoeffB_def]
  split_ifs with h
  · rcases h with ⟨heven, rfl⟩
    have hs1 : 2 * ((l - 1) / 2) + 1 + 1 = 2 * (l / 2) := by omega
    rw [aFsiaCoeffA_eq_padeOddCoeff hl, padeOddCoeff_def, padeEvenCoeff_def, ← hs1]
    conv_rhs => rw [Finset.prod_range_succ]
  · exact aFsiaCoeffB_eq_padeEvenCoeff hl j

/-- Alternative Fast and Stable Iterative Algorithm (`A-FSIA`) for computing $\beta(\ell, c)$
from $\ell \ge 1$ and $c \in \mathbb{R}$. -/
noncomputable def aFsiaGenBeta (l : ℕ) (c : ℝ) : ℝ :=
  let s₁ := (l - 1) / 2
  let s₂ := l / 2
  let n := hornerEval (aFsiaCoeffA l) s₁ (-c)
  let d := hornerEval (aFsiaFullCoeffB l) s₂ (-c)
  n / d

/-- Definitional unfolding of `Matrix.aFsiaGenBeta`. -/
lemma aFsiaGenBeta_def (l : ℕ) (c : ℝ) :
    aFsiaGenBeta l c =
      hornerEval (aFsiaCoeffA l) ((l - 1) / 2) (-c) /
        hornerEval (aFsiaFullCoeffB l) (l / 2) (-c) := rfl

/-- Correctness of `Matrix.aFsiaGenBeta`: for every order $\ell \ge 1$ and $c \in \mathbb{R}$,
`aFsiaGenBeta l c = padeCayleyBeta l c`. -/
theorem aFsiaGenBeta_eq_padeCayleyBeta {l : ℕ} (hl : 1 ≤ l) (c : ℝ) :
    aFsiaGenBeta l c = padeCayleyBeta l c := by
  have hs1 : (l - 1) / 2 + 1 = (l + 1) / 2 := by omega
  rw [aFsiaGenBeta_def, hornerEval_eq_sum, hornerEval_eq_sum, hs1, padeCayleyBeta_def,
    padeOddPoly_def, padeEvenPoly_def]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [aFsiaCoeffA_eq_padeOddCoeff hl j]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [aFsiaFullCoeffB_eq_padeEvenCoeff hl j]

end AlternativeIterative

/-! ### Explicit Closed-Form Expressions for $\beta(\ell, c)$ ($1 \le \ell \le 6$) -/

section LowOrderFormulas

/-- Closed-form expression $\beta(1, c) = \frac{1}{2}$. -/
@[simp]
theorem padeCayleyBeta_one (c : ℝ) : padeCayleyBeta 1 c = 1 / 2 := by
  simp [padeCayleyBeta_def, padeOddPoly_def, padeEvenPoly_def, padeOddCoeff_def,
    padeEvenCoeff_def, padeEta_def]

/-- Closed-form expression $\beta(2, c) = \frac{1/2}{1 - c/12}$. -/
theorem padeCayleyBeta_two (c : ℝ) : padeCayleyBeta 2 c = (1 / 2) / (1 - c / 12) := by
  simp [padeCayleyBeta_def, padeOddPoly_def, padeEvenPoly_def, Finset.sum_range_succ,
    padeOddCoeff_def, padeEvenCoeff_def, Finset.prod_range_succ, padeEta_def]
  ring

/-- Closed-form expression $\beta(3, c) = \frac{1/2 - c/120}{1 - c/10}$. -/
theorem padeCayleyBeta_three (c : ℝ) :
    padeCayleyBeta 3 c = (1 / 2 - c / 120) / (1 - c / 10) := by
  simp [padeCayleyBeta_def, padeOddPoly_def, padeEvenPoly_def, Finset.sum_range_succ,
    padeOddCoeff_def, padeEvenCoeff_def, Finset.prod_range_succ, padeEta_def]
  ring

/-- Closed-form expression
$\beta(4, c) = \frac{1/2 - c/84}{1 - \frac{3}{28}c + \frac{1}{1680}c^2}$. -/
theorem padeCayleyBeta_four (c : ℝ) :
    padeCayleyBeta 4 c = (1 / 2 - c / 84) / (1 - 3 / 28 * c + 1 / 1680 * c ^ 2) := by
  simp [padeCayleyBeta_def, padeOddPoly_def, padeEvenPoly_def, Finset.sum_range_succ,
    padeOddCoeff_def, padeEvenCoeff_def, Finset.prod_range_succ, padeEta_def]
  ring

/-- Closed-form expression
$\beta(5, c) = \frac{1/2 - c/72 + c^2/30240}{1 - c/9 + c^2/1008}$. -/
theorem padeCayleyBeta_five (c : ℝ) :
    padeCayleyBeta 5 c =
      (1 / 2 - c / 72 + 1 / 30240 * c ^ 2) / (1 - c / 9 + 1 / 1008 * c ^ 2) := by
  simp [padeCayleyBeta_def, padeOddPoly_def, padeEvenPoly_def, Finset.sum_range_succ,
    padeOddCoeff_def, padeEvenCoeff_def, Finset.prod_range_succ, padeEta_def]
  ring

/-- Closed-form expression
$\beta(6, c) =
  \frac{1/2 - c/66 + c^2/15840}{1 - \frac{5}{44}c + \frac{1}{792}c^2 - \frac{1}{665280}c^3}$. -/
theorem padeCayleyBeta_six (c : ℝ) :
    padeCayleyBeta 6 c =
      (1 / 2 - c / 66 + 1 / 15840 * c ^ 2) /
        (1 - 5 / 44 * c + 1 / 792 * c ^ 2 - 1 / 665280 * c ^ 3) := by
  simp [padeCayleyBeta_def, padeOddPoly_def, padeEvenPoly_def, Finset.sum_range_succ,
    padeOddCoeff_def, padeEvenCoeff_def, Finset.prod_range_succ, padeEta_def]
  ring

end LowOrderFormulas

/-! ### Pole-Free Domains of Convergence for $\beta(\ell, c)$ ($1 \le \ell \le 6$) -/

section PoleFreeDomains

private lemma padeEvenPoly_one_eq (c : ℝ) : padeEvenPoly 1 (-c) = 1 := by
  simp [padeEvenPoly_def, padeEvenCoeff_def]

private lemma padeEvenPoly_two_eq (c : ℝ) : padeEvenPoly 2 (-c) = 1 - c / 12 := by
  simp [padeEvenPoly_def, Finset.sum_range_succ, padeEvenCoeff_def, Finset.prod_range_succ,
    padeEta_def]
  ring

private lemma padeEvenPoly_three_eq (c : ℝ) : padeEvenPoly 3 (-c) = 1 - c / 10 := by
  simp [padeEvenPoly_def, Finset.sum_range_succ, padeEvenCoeff_def, Finset.prod_range_succ,
    padeEta_def]
  ring

private lemma padeEvenPoly_four_eq (c : ℝ) :
    padeEvenPoly 4 (-c) = 1 - 3 / 28 * c + 1 / 1680 * c ^ 2 := by
  simp [padeEvenPoly_def, Finset.sum_range_succ, padeEvenCoeff_def, Finset.prod_range_succ,
    padeEta_def]
  ring

private lemma padeEvenPoly_five_eq (c : ℝ) :
    padeEvenPoly 5 (-c) = 1 - c / 9 + 1 / 1008 * c ^ 2 := by
  simp [padeEvenPoly_def, Finset.sum_range_succ, padeEvenCoeff_def, Finset.prod_range_succ,
    padeEta_def]
  ring

private lemma padeEvenPoly_six_eq (c : ℝ) :
    padeEvenPoly 6 (-c) = 1 - 5 / 44 * c + 1 / 792 * c ^ 2 - 1 / 665280 * c ^ 3 := by
  simp [padeEvenPoly_def, Finset.sum_range_succ, padeEvenCoeff_def, Finset.prod_range_succ,
    padeEta_def]
  ring

/-- Positivity of the denominator $d_1(-c) = 1 > 0$ for all $c \in \mathbb{R}$. -/
theorem padeEvenPoly_one_pos (c : ℝ) : 0 < padeEvenPoly 1 (-c) := by
  rw [padeEvenPoly_one_eq]
  norm_num

/-- Positivity of the denominator $d_2(-c) = 1 - c/12 > 0$ for $c < 12$. -/
theorem padeEvenPoly_two_pos {c : ℝ} (hc : c < 12) : 0 < padeEvenPoly 2 (-c) := by
  rw [padeEvenPoly_two_eq]
  linarith

/-- Positivity of the denominator $d_3(-c) = 1 - c/10 > 0$ for $c < 10$. -/
theorem padeEvenPoly_three_pos {c : ℝ} (hc : c < 10) : 0 < padeEvenPoly 3 (-c) := by
  rw [padeEvenPoly_three_eq]
  linarith

/-- Exact pole-free positivity of the denominator $d_4(-c) = 1 - \frac{3}{28}c + \frac{1}{1680}c^2$
on $[0, 90 - 2\sqrt{1605})$ (where $90 - 2\sqrt{1605} \approx 9.875097504$). -/
theorem padeEvenPoly_four_pos_exact {c : ℝ} (_hc0 : 0 ≤ c) (hc : c < 90 - 2 * Real.sqrt 1605) :
    0 < padeEvenPoly 4 (-c) := by
  rw [padeEvenPoly_four_eq]
  have hsqrt_nonneg : 0 ≤ Real.sqrt 1605 := Real.sqrt_nonneg 1605
  have hsq : Real.sqrt 1605 ^ 2 = 1605 := Real.sq_sqrt (by norm_num)
  have hdiff : 2 * Real.sqrt 1605 < 90 - c := by linarith
  have hmul : (2 * Real.sqrt 1605) ^ 2 < (90 - c) ^ 2 := by nlinarith
  nlinarith

/-- Positivity of the denominator $d_4(-c) = 1 - \frac{3}{28}c + \frac{1}{1680}c^2 > 0$ on the
sharp 7-decimal rational subinterval $[0, 9.8750975]$ of the pole-free region. -/
theorem padeEvenPoly_four_pos {c : ℝ} (_hc0 : 0 ≤ c) (hc : c ≤ 9.8750975) :
    0 < padeEvenPoly 4 (-c) := by
  rw [padeEvenPoly_four_eq]
  have h1 : 0 ≤ 9.8750975 - c := sub_nonneg.mpr hc
  have h2 : 0 ≤ 3 / 28 - (c + 9.8750975) / 1680 := by linarith
  have hprod : 0 ≤ (9.8750975 - c) * (3 / 28 - (c + 9.8750975) / 1680) := mul_nonneg h1 h2
  nlinarith

/-- Positivity of the denominator $d_5(-c) = 1 - \frac{1}{9}c + \frac{1}{1008}c^2 > 0$ on
$[0, 2349/238)$. -/
theorem padeEvenPoly_five_pos {c : ℝ} (_hc0 : 0 ≤ c) (hc : c < 2349 / 238) :
    0 < padeEvenPoly 5 (-c) := by
  rw [padeEvenPoly_five_eq]
  have h1 : 0 < 2349 / 238 - c := sub_pos.mpr hc
  have h2 : 0 < 1 / 9 - (c + 2349 / 238) / 1008 := by linarith
  have hprod : 0 < (2349 / 238 - c) * (1 / 9 - (c + 2349 / 238) / 1008) := mul_pos h1 h2
  nlinarith

/-- Positivity of the denominator
$d_6(-c) = 1 - \frac{5}{44}c + \frac{1}{792}c^2 - \frac{1}{665280}c^3 > 0$ on
$[0, 10294/1043)$. -/
theorem padeEvenPoly_six_pos {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 10294 / 1043) :
    0 < padeEvenPoly 6 (-c) := by
  rw [padeEvenPoly_six_eq]
  have h1 : 0 < 10294 / 1043 - c := sub_pos.mpr hc
  have hquad : 0 ≤ c ^ 2 + (10294 / 1043) * c + (10294 / 1043) ^ 2 := by nlinarith
  have h2 : 0 < 5 / 44 - (c + 10294 / 1043) / 792 +
      (c ^ 2 + (10294 / 1043) * c + (10294 / 1043) ^ 2) / 665280 := by linarith
  have hprod : 0 < (10294 / 1043 - c) * (5 / 44 - (c + 10294 / 1043) / 792 +
      (c ^ 2 + (10294 / 1043) * c + (10294 / 1043) ^ 2) / 665280) := mul_pos h1 h2
  nlinarith

end PoleFreeDomains

/-! ### Taylor Expansions at $c = 0$ and Small-$c$ Asymptotics -/

section TaylorExpansions

private lemma isBigO_div_sub_of_poly_rem {N D T R : ℝ → ℝ}
    (hD0 : D 0 = 1) (hDcont : Continuous D) (hRcont : Continuous R)
    (hrem : ∀ c : ℝ, N c - D c * T c = c ^ 7 * R c) :
    (fun c : ℝ ↦ N c / D c - T c) =O[𝓝 (0 : ℝ)] fun c : ℝ ↦ c ^ 7 := by
  have hD_ev : ∀ᶠ c : ℝ in 𝓝 (0 : ℝ), (1 / 2 : ℝ) < D c :=
    (isOpen_lt continuous_const hDcont).mem_nhds (by change (1 / 2 : ℝ) < D 0; linarith)
  have hR_ev : ∀ᶠ c : ℝ in 𝓝 (0 : ℝ), |R c| < |R 0| + 1 :=
    (isOpen_lt hRcont.abs continuous_const).mem_nhds (by change |R 0| < |R 0| + 1; linarith)
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * (|R 0| + 1), ?_⟩
  filter_upwards [hD_ev, hR_ev] with c hDc hRc
  have hDne : D c ≠ 0 := by linarith
  have hDpos : 0 < |D c| := abs_pos.mpr hDne
  have hDhalf : (1 / 2 : ℝ) ≤ |D c| := by
    rw [abs_of_pos (by linarith)]
    exact le_of_lt hDc
  have hEq : N c / D c - T c = c ^ 7 * R c / D c := by
    field_simp [hDne]
    exact hrem c
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hEq, abs_div, abs_mul]
  have hdiv : |R c| / |D c| ≤ 2 * (|R 0| + 1) := by
    rw [div_le_iff₀ hDpos]
    nlinarith [abs_nonneg (R 0), abs_nonneg (R c)]
  calc
    |c ^ 7| * |R c| / |D c| = (|R c| / |D c|) * |c ^ 7| := by ring
    _ ≤ (2 * (|R 0| + 1)) * |c ^ 7| := by gcongr

/-- Sixth-order Taylor remainder bound at $c = 0$ for $\beta(1, c) = \frac{1}{2}$. -/
theorem padeCayleyBeta_one_taylor :
    (fun c : ℝ ↦ padeCayleyBeta 1 c - (1 / 2 : ℝ)) =O[𝓝 (0 : ℝ)] fun c : ℝ ↦ c ^ 7 := by
  simpa [padeCayleyBeta_one] using
    (Asymptotics.isBigO_zero (E' := ℝ) (g := fun c : ℝ ↦ c ^ 7) (l := 𝓝 (0 : ℝ)))

/-- Sixth-order Taylor remainder bound at $c = 0$ for $\beta(2, c)$. -/
theorem padeCayleyBeta_two_taylor :
    (fun c : ℝ ↦ padeCayleyBeta 2 c -
      (1 / 2 + c / 24 + c ^ 2 / 288 + c ^ 3 / 3456 + c ^ 4 / 41472 +
        c ^ 5 / 497664 + c ^ 6 / 5971968)) =O[𝓝 (0 : ℝ)] fun c : ℝ ↦ c ^ 7 := by
  simpa only [padeCayleyBeta_two] using isBigO_div_sub_of_poly_rem
    (N := fun _ : ℝ ↦ 1 / 2)
    (D := fun c : ℝ ↦ 1 - c / 12)
    (T := fun c : ℝ ↦
      1 / 2 + c / 24 + c ^ 2 / 288 + c ^ 3 / 3456 + c ^ 4 / 41472 +
        c ^ 5 / 497664 + c ^ 6 / 5971968)
    (R := fun _ : ℝ ↦ 1 / 71663616)
    (by norm_num) (by fun_prop) (by fun_prop) (fun c ↦ by ring)

/-- Sixth-order Taylor remainder bound at $c = 0$ for $\beta(3, c)$. -/
theorem padeCayleyBeta_three_taylor :
    (fun c : ℝ ↦ padeCayleyBeta 3 c -
      (1 / 2 + c / 24 + c ^ 2 / 240 + c ^ 3 / 2400 + c ^ 4 / 24000 +
        c ^ 5 / 240000 + c ^ 6 / 2400000)) =O[𝓝 (0 : ℝ)] fun c : ℝ ↦ c ^ 7 := by
  simpa only [padeCayleyBeta_three] using isBigO_div_sub_of_poly_rem
    (N := fun c : ℝ ↦ 1 / 2 - c / 120)
    (D := fun c : ℝ ↦ 1 - c / 10)
    (T := fun c : ℝ ↦
      1 / 2 + c / 24 + c ^ 2 / 240 + c ^ 3 / 2400 + c ^ 4 / 24000 +
        c ^ 5 / 240000 + c ^ 6 / 2400000)
    (R := fun _ : ℝ ↦ 1 / 24000000)
    (by norm_num) (by fun_prop) (by fun_prop) (fun c ↦ by ring)

/-- Sixth-order Taylor remainder bound at $c = 0$ for $\beta(4, c)$. -/
theorem padeCayleyBeta_four_taylor :
    (fun c : ℝ ↦ padeCayleyBeta 4 c -
      (1 / 2 + c / 24 + c ^ 2 / 240 + 17 / 40320 * c ^ 3 + 241 / 5644800 * c ^ 4 +
        41 / 9483264 * c ^ 5 + 29063 / 66382848000 * c ^ 6)) =O[𝓝 (0 : ℝ)]
      fun c : ℝ ↦ c ^ 7 := by
  simpa only [padeCayleyBeta_four] using isBigO_div_sub_of_poly_rem
    (N := fun c : ℝ ↦ 1 / 2 - c / 84)
    (D := fun c : ℝ ↦ 1 - 3 / 28 * c + 1 / 1680 * c ^ 2)
    (T := fun c : ℝ ↦
      1 / 2 + c / 24 + c ^ 2 / 240 + 17 / 40320 * c ^ 3 + 241 / 5644800 * c ^ 4 +
        41 / 9483264 * c ^ 5 + 29063 / 66382848000 * c ^ 6)
    (R := fun c : ℝ ↦
      (3 / 28 * (29063 / 66382848000) - 1 / 1680 * (41 / 9483264)) -
        1 / 1680 * (29063 / 66382848000) * c)
    (by norm_num) (by fun_prop) (by fun_prop) (fun c ↦ by ring)

/-- Sixth-order Taylor remainder bound at $c = 0$ for $\beta(5, c)$. -/
theorem padeCayleyBeta_five_taylor :
    (fun c : ℝ ↦ padeCayleyBeta 5 c -
      (1 / 2 + c / 24 + c ^ 2 / 240 + 17 / 40320 * c ^ 3 + 31 / 725760 * c ^ 4 +
        1583 / 365783040 * c ^ 5 + 2887 / 6584094720 * c ^ 6)) =O[𝓝 (0 : ℝ)]
      fun c : ℝ ↦ c ^ 7 := by
  simpa only [padeCayleyBeta_five] using isBigO_div_sub_of_poly_rem
    (N := fun c : ℝ ↦ 1 / 2 - c / 72 + 1 / 30240 * c ^ 2)
    (D := fun c : ℝ ↦ 1 - c / 9 + 1 / 1008 * c ^ 2)
    (T := fun c : ℝ ↦
      1 / 2 + c / 24 + c ^ 2 / 240 + 17 / 40320 * c ^ 3 + 31 / 725760 * c ^ 4 +
        1583 / 365783040 * c ^ 5 + 2887 / 6584094720 * c ^ 6)
    (R := fun c : ℝ ↦
      (1 / 9 * (2887 / 6584094720) - 1 / 1008 * (1583 / 365783040)) -
        1 / 1008 * (2887 / 6584094720) * c)
    (by norm_num) (by fun_prop) (by fun_prop) (fun c ↦ by ring)

/-- Sixth-order Taylor remainder bound at $c = 0$ for $\beta(6, c)$. -/
theorem padeCayleyBeta_six_taylor :
    (fun c : ℝ ↦ padeCayleyBeta 6 c -
      (1 / 2 + c / 24 + c ^ 2 / 240 + 17 / 40320 * c ^ 3 + 31 / 725760 * c ^ 4 +
        691 / 159667200 * c ^ 5 + 388151 / 885194956800 * c ^ 6)) =O[𝓝 (0 : ℝ)]
      fun c : ℝ ↦ c ^ 7 := by
  simpa only [padeCayleyBeta_six] using isBigO_div_sub_of_poly_rem
    (N := fun c : ℝ ↦ 1 / 2 - c / 66 + 1 / 15840 * c ^ 2)
    (D := fun c : ℝ ↦ 1 - 5 / 44 * c + 1 / 792 * c ^ 2 - 1 / 665280 * c ^ 3)
    (T := fun c : ℝ ↦
      1 / 2 + c / 24 + c ^ 2 / 240 + 17 / 40320 * c ^ 3 + 31 / 725760 * c ^ 4 +
        691 / 159667200 * c ^ 5 + 388151 / 885194956800 * c ^ 6)
    (R := fun c : ℝ ↦
      (5 / 44 * (388151 / 885194956800) - 1 / 792 * (691 / 159667200) +
        1 / 665280 * (31 / 725760)) +
      (-1 / 792 * (388151 / 885194956800) + 1 / 665280 * (691 / 159667200)) * c +
      (1 / 665280 * (388151 / 885194956800)) * c ^ 2)
    (by norm_num) (by fun_prop) (by fun_prop) (fun c ↦ by ring)

/-- Exact boundary value $\beta(\ell, 0) = \frac{1}{2}$ for every order $\ell \ge 1$. -/
theorem padeCayleyBeta_zero_val {l : ℕ} (hl : 1 ≤ l) : padeCayleyBeta l 0 = 1 / 2 := by
  have hodd : padeOddPoly l 0 = 1 / 2 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (l + 1) / 2 ≠ 0)
    rw [padeOddPoly_def, hk, Finset.sum_range_succ', pow_zero, mul_one, padeOddCoeff_zero hl]
    simp
  have heven : padeEvenPoly l 0 = 1 := by
    rw [padeEvenPoly_def, Finset.sum_range_succ', pow_zero, mul_one, padeEvenCoeff_zero]
    simp
  simp [padeCayleyBeta_def, hodd, heven]

/-- Small-$c$ limit $\lim_{c \to 0} \beta(\ell, c) = \frac{1}{2}$ for every order $\ell \ge 1$. -/
theorem padeCayleyBeta_tendsto_half {l : ℕ} (hl : 1 ≤ l) :
    Filter.Tendsto (padeCayleyBeta l) (𝓝 (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
  have hodd_cont : Continuous (fun c : ℝ ↦ padeOddPoly l (-c)) := by
    simp only [padeOddPoly_def]
    fun_prop
  have heven_cont : Continuous (fun c : ℝ ↦ padeEvenPoly l (-c)) := by
    simp only [padeEvenPoly_def]
    fun_prop
  have heven0 : padeEvenPoly l (-0) ≠ 0 := by
    have heven : padeEvenPoly l 0 = 1 := by
      rw [padeEvenPoly_def, Finset.sum_range_succ', pow_zero, mul_one, padeEvenCoeff_zero]
      simp
    simp [heven]
  have hcont : ContinuousAt (padeCayleyBeta l) 0 := by
    rw [show padeCayleyBeta l = fun c : ℝ ↦ padeOddPoly l (-c) / padeEvenPoly l (-c) from
      funext (padeCayleyBeta_def l)]
    exact hodd_cont.continuousAt.div heven_cont.continuousAt heven0
  simpa [padeCayleyBeta_zero_val hl] using hcont.tendsto

end TaylorExpansions

/-! ### Non-Degenerate Positive and Negative Witnesses -/

section Witnesses

/-- Non-degenerate positive agreement witness at order $\ell = 4$ and $c = 2$:
$0 \le c < 9.8750975$, $d_4(-c) > 0$, and both iterative algorithms agree with
`Matrix.padeCayleyBeta 4 c`. -/
theorem witness_pFsia_aFsia_eq_four :
    let c : ℝ := 2
    0 ≤ c ∧ c < 9.8750975 ∧ 0 < padeEvenPoly 4 (-c) ∧
      pFsiaGenBeta 4 c = aFsiaGenBeta 4 c ∧
      aFsiaGenBeta 4 c = padeCayleyBeta 4 c := by
  intro c
  refine ⟨by norm_num, by norm_num, padeEvenPoly_four_pos (by norm_num) (by norm_num), ?_, ?_⟩
  · rw [pFsiaGenBeta_eq_padeCayleyBeta (by decide), aFsiaGenBeta_eq_padeCayleyBeta (by decide)]
  · exact aFsiaGenBeta_eq_padeCayleyBeta (by decide) c

/-- Sharpness counterexample showing that the rational upper endpoint
$12650/1281 \approx 9.87509758$ slightly exceeds the smallest positive root
$90 - 2\sqrt{1605} \approx 9.875097504$ of $d_4(-c)$: at $c = 9.87509754 \in [0, 12650/1281)$,
$d_4(-c) < 0$. -/
theorem witness_padeEvenPoly_four_pole_exceeded :
    ¬ ∀ c : ℝ, 0 ≤ c → c < 12650 / 1281 → 0 < padeEvenPoly 4 (-c) := by
  intro h
  have hpos := h 9.87509754 (by norm_num) (by norm_num)
  rw [padeEvenPoly_four_eq] at hpos
  norm_num at hpos

end Witnesses

end Matrix
