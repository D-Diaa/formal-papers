module

public import PaperLib.NumberTheory.Additive.FibonacciPartition.Moments
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Chow–Jones Second Moment of the Fibonacci Partition Function

This module establishes the Chow–Jones theorem (2024) for the second moment
$$V(H) = \sum_{n=0}^{H} R(n)^2$$
of the Fibonacci partition function $R(n)$ (`PaperLib.Nat.fibPartition`), showing that
$$V(H) \asymp H^{\log \lambda_1 / \log \varphi} \qquad (H \ge 1)$$
where $\lambda_1 \approx 2.48$ (`PaperLib.Nat.chowJonesConstant`) is the greatest real root of the
cubic polynomial $x^3 - 2x^2 - 2x + 2$ (`PaperLib.Nat.chowJonesPoly`).

Rather than duplicating the transfer-matrix and Perron–Frobenius power-convergence proof, we
compute the exact Perron roots of Sanna's moment transfer matrix
`PaperLib.Nat.fibPartitionMomentMatrix` at $k = 1$ and $k = 2$ by exhibiting explicit strictly
positive right eigenvectors:
* At $k = 1$, `(2, 2, 3, 1, 1)` is a strictly positive eigenvector of
  `PaperLib.Nat.fibPartitionMomentMatrix 1` with eigenvalue $2$, proving
  `PaperLib.Nat.fibPartitionMomentGrowth 1 = 2` and recovering the linear exponent
  $\log 2 / \log \varphi = 1 / \log_2 \varphi$.
* At $k = 2$, `(2, \lambda_1^2 - \lambda_1 - 2, 2, 2(\lambda_1^2 - 1)/\lambda_1,
  (\lambda_1 - 1)(\lambda_1 + 2)/\lambda_1, 2/\lambda_1, (\lambda_1^2 - \lambda_1 - 2)/\lambda_1,
  2/\lambda_1)` is a strictly positive eigenvector of `PaperLib.Nat.fibPartitionMomentMatrix 2`
  with eigenvalue $\lambda_1$, proving
  `PaperLib.Nat.fibPartitionMomentGrowth 2 = PaperLib.Nat.chowJonesConstant`.

Specializing `PaperLib.Nat.fibPartitionMoment_asymp_rpow` and
`PaperLib.Nat.fibPartitionMoment_isTheta_rpow` at $k = 2$ immediately yields both the uniform
two-sided bound and the `=Θ[atTop]` formulation of the Chow–Jones second-moment asymptotics.

## Main declarations

* `PaperLib.Nat.chowJonesPoly`, `PaperLib.Nat.chowJonesPoly_def`,
  `PaperLib.Nat.eval_chowJonesPoly`, `PaperLib.Nat.chowJonesConstant`,
  `PaperLib.Nat.chowJonesConstant_def`: the cubic polynomial $x^3 - 2x^2 - 2x + 2$ and its greatest
  real root $\lambda_1$.
* `PaperLib.Nat.isGreatest_chowJonesConstant`,
  `PaperLib.Nat.isRoot_chowJonesPoly_chowJonesConstant`, `PaperLib.Nat.chowJonesConstant_cubic`,
  `PaperLib.Nat.chowJonesConstant_mem_Ioo`, `PaperLib.Nat.two_lt_chowJonesConstant`,
  `PaperLib.Nat.one_lt_chowJonesConstant`, `PaperLib.Nat.chowJonesConstant_pos`: guard lemmas
  establishing that the root set has $\lambda_1$ as its greatest element (eliminating any `sSup`
  junk value), $\lambda_1^3 - 2\lambda_1^2 - 2\lambda_1 + 2 = 0$, and $2.48 < \lambda_1 < 2.49$.
* `PaperLib.Nat.fibPartitionMomentGrowth_one`, `PaperLib.Nat.fibPartitionMomentGrowth_two`: exact
  evaluations $e_1 = 2$ and $e_2 = \lambda_1$.
* `PaperLib.Nat.fibPartitionSecondMoment`, `PaperLib.Nat.fibPartitionSecondMoment_def`,
  `PaperLib.Nat.fibPartitionSecondMoment_zero`, `PaperLib.Nat.fibPartitionSecondMoment_succ`,
  `PaperLib.Nat.fibPartitionSecondMoment_eq_fibPartitionMoment`,
  `PaperLib.Nat.fibPartitionSecondMoment_mono`, `PaperLib.Nat.fibPartitionSecondMoment_pos`: the
  second-moment summatory function $V(H)$ and its basic API.
* `PaperLib.Nat.fibPartitionSecondMoment_asymp_rpow`,
  `PaperLib.Nat.fibPartitionSecondMoment_isTheta_rpow`: the Chow–Jones theorem
  $V(H) \asymp H^{\log \lambda_1 / \log \varphi}$ for $H \ge 1$.
* `PaperLib.Nat.two_mul_fibPartitionExponent_sub_one_lt`: strict Cauchy–Schwarz exponent comparison
  $2\lambda - 1 < \log \lambda_1 / \log \varphi$.

## References

* D. A. Klarner, *Partitions of $N$ into Distinct Fibonacci Numbers*, The Fibonacci Quarterly
  **6** (1968), no. 4, 235–244, `doi:10.1080/00150517.1968.12431215`.
* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, SIAM, 1994,
  `doi:10.1137/1.9781611971262`.
* T. Koshy, *Fibonacci and Lucas Numbers with Applications*, Wiley, 2001,
  `doi:10.1002/9781118033067`.
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge Studies in Advanced Mathematics **105**,
  Cambridge University Press, 2006, `doi:10.1017/cbo9780511755149`.
* A. Knopfmacher, R. F. Tichy, S. Wagner, and V. Ziegler, *Graphs, partitions and Fibonacci
  numbers*, Discrete Applied Mathematics **155** (2007), no. 10, 1175–1187,
  `doi:10.1016/j.dam.2006.10.010`.
-/

public section

namespace PaperLib.Nat

open _root_.Nat Asymptotics Filter Matrix Polynomial Real
open scoped Topology

/-! ### The Chow–Jones cubic polynomial and its greatest root $\lambda_1$ -/

/-- The Chow–Jones cubic polynomial $x^3 - 2x^2 - 2x + 2$ governing the second moment of the
Fibonacci partition function. -/
noncomputable def chowJonesPoly : Polynomial ℝ :=
  Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 - 2 * Polynomial.X + 2

theorem chowJonesPoly_def :
    chowJonesPoly = Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 - 2 * Polynomial.X + 2 := by
  rfl

@[simp]
theorem eval_chowJonesPoly (x : ℝ) :
    chowJonesPoly.eval x = x ^ 3 - 2 * x ^ 2 - 2 * x + 2 := by
  simp [chowJonesPoly_def]

/-- The Chow–Jones constant $\lambda_1 \approx 2.48$, defined as the supremum (and greatest element,
by `PaperLib.Nat.isGreatest_chowJonesConstant`) of the set of real roots of
$x^3 - 2x^2 - 2x + 2$. -/
noncomputable def chowJonesConstant : ℝ :=
  sSup {x : ℝ | chowJonesPoly.IsRoot x}

theorem chowJonesConstant_def :
    chowJonesConstant = sSup {x : ℝ | chowJonesPoly.IsRoot x} := by
  rfl

private lemma chowJonesPoly_strict_mono_ge_two {x y : ℝ} (hx : 2 ≤ x) (hxy : x < y) :
    chowJonesPoly.eval x < chowJonesPoly.eval y := by
  have hdiff : chowJonesPoly.eval y - chowJonesPoly.eval x =
      (y - x) * ((y - 2) * y + (x - 2) * x + (x * y - 2)) := by
    simp only [eval_chowJonesPoly]
    ring
  have _hy2 : 0 < y - 2 := by linarith
  have hx2 : 0 ≤ (x - 2) * x := mul_nonneg (by linarith) (by linarith)
  have _hxy2 : 0 < x * y - 2 := by nlinarith
  have hpos : 0 < (y - x) * ((y - 2) * y + (x - 2) * x + (x * y - 2)) :=
    mul_pos (by linarith) (by nlinarith)
  linarith

private lemma exists_greatest_root_chowJonesPoly :
    ∃ r : ℝ, r ∈ Set.Ioo (248 / 100 : ℝ) (249 / 100 : ℝ) ∧
      IsGreatest {x : ℝ | chowJonesPoly.IsRoot x} r := by
  have hlow : chowJonesPoly.eval (248 / 100 : ℝ) < 0 := by
    rw [eval_chowJonesPoly]
    norm_num
  have hhigh : 0 < chowJonesPoly.eval (249 / 100 : ℝ) := by
    rw [eval_chowJonesPoly]
    norm_num
  have hab : (248 / 100 : ℝ) ≤ 249 / 100 := by norm_num
  have hmem0 : (0 : ℝ) ∈ Set.Icc (chowJonesPoly.eval (248 / 100 : ℝ))
      (chowJonesPoly.eval (249 / 100 : ℝ)) := ⟨hlow.le, hhigh.le⟩
  obtain ⟨r, hrIcc, hr_eval⟩ :=
    intermediate_value_Icc hab chowJonesPoly.continuous.continuousOn hmem0
  have hr_root : chowJonesPoly.IsRoot r := hr_eval
  have hr_ne_low : r ≠ 248 / 100 := by
    rintro rfl
    linarith [hr_eval]
  have hr_ne_high : r ≠ 249 / 100 := by
    rintro rfl
    linarith [hr_eval]
  have hrIoo : r ∈ Set.Ioo (248 / 100 : ℝ) (249 / 100 : ℝ) :=
    ⟨lt_of_le_of_ne hrIcc.1 hr_ne_low.symm, lt_of_le_of_ne hrIcc.2 hr_ne_high⟩
  refine ⟨r, hrIoo, hr_root, fun z hz ↦ ?_⟩
  by_contra hlt
  have hrz : r < z := lt_of_not_ge hlt
  have hr2 : (2 : ℝ) ≤ r := by linarith [hrIoo.1]
  have hstrict := chowJonesPoly_strict_mono_ge_two hr2 hrz
  have hz_eval : chowJonesPoly.eval z = 0 := hz
  linarith [hr_eval, hz_eval]

/-- `PaperLib.Nat.chowJonesConstant` is the greatest real root of $x^3 - 2x^2 - 2x + 2$
(confirming in particular that the root set is nonempty and bounded above). -/
theorem isGreatest_chowJonesConstant :
    IsGreatest {x : ℝ | chowJonesPoly.IsRoot x} chowJonesConstant := by
  obtain ⟨r, _, hgreat⟩ := exists_greatest_root_chowJonesPoly
  rw [chowJonesConstant_def, hgreat.csSup_eq]
  exact hgreat

/-- `PaperLib.Nat.chowJonesConstant` is a root of `PaperLib.Nat.chowJonesPoly`. -/
theorem isRoot_chowJonesPoly_chowJonesConstant :
    chowJonesPoly.IsRoot chowJonesConstant :=
  isGreatest_chowJonesConstant.1

/-- Defining cubic relation $\lambda_1^3 - 2\lambda_1^2 - 2\lambda_1 + 2 = 0$. -/
theorem chowJonesConstant_cubic :
    chowJonesConstant ^ 3 - 2 * chowJonesConstant ^ 2 - 2 * chowJonesConstant + 2 = 0 := by
  simpa [ Polynomial.IsRoot.def ] using isRoot_chowJonesPoly_chowJonesConstant

/-- Tight numerical enclosure $2.48 < \lambda_1 < 2.49$. -/
theorem chowJonesConstant_mem_Ioo :
    chowJonesConstant ∈ Set.Ioo (248 / 100 : ℝ) (249 / 100 : ℝ) := by
  obtain ⟨r, hrIoo, hgreat⟩ := exists_greatest_root_chowJonesPoly
  rwa [chowJonesConstant_def, hgreat.csSup_eq]

/-- Lower bound $2 < \lambda_1$. -/
theorem two_lt_chowJonesConstant : 2 < chowJonesConstant := by
  linarith [chowJonesConstant_mem_Ioo.1]

/-- Lower bound $1 < \lambda_1$. -/
theorem one_lt_chowJonesConstant : 1 < chowJonesConstant := by
  linarith [two_lt_chowJonesConstant]

/-- Strict positivity $0 < \lambda_1$. -/
theorem chowJonesConstant_pos : 0 < chowJonesConstant := by
  linarith [two_lt_chowJonesConstant]

/-! ### Exact Perron roots of Sanna's transfer matrix at $k = 1$ and $k = 2$ -/

/-- At $k = 1$, Sanna's moment growth base equals $e_1 = 2$, recovering the Chow–Slattery exponent
$\log 2 / \log \varphi = 1 / \log_2 \varphi$. -/
@[simp]
theorem fibPartitionMomentGrowth_one : fibPartitionMomentGrowth 1 = 2 := by
  let u : FibMomentState 1 → ℝ := fun
    | Sum.inl 0 => 2
    | Sum.inl 1 => 2
    | Sum.inr (Sum.inl 0) => 3
    | Sum.inr (Sum.inr 0) => 1
    | Sum.inr (Sum.inr 1) => 1
  have hu_pos : ∀ s : FibMomentState 1, 0 < u s := by
    intro s
    rcases s with a | j | b
    · fin_cases a <;> norm_num [u]
    · fin_cases j
      norm_num [u]
    · fin_cases b <;> norm_num [u]
  have hu_eig : fibPartitionMomentMatrix 1 *ᵥ u = (2 : ℝ) • u := by
    ext s
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type,
      Fin.sum_univ_succ, Fin.sum_univ_zero]
    rcases s with a | j | b
    · fin_cases a <;> norm_num [u]
    · fin_cases j
      norm_num [u]
    · fin_cases b <;> norm_num [u]
  rw [fibPartitionMomentGrowth_def]
  exact perronRoot_eq_of_isIrreducible_mulVec (isIrreducible_fibPartitionMomentMatrix 1)
    (by norm_num) hu_pos hu_eig

/-- At $k = 2$, Sanna's moment growth base equals the Chow–Jones constant $e_2 = \lambda_1$. -/
@[simp]
theorem fibPartitionMomentGrowth_two : fibPartitionMomentGrowth 2 = chowJonesConstant := by
  set r := chowJonesConstant
  have hr2 : 2 < r := two_lt_chowJonesConstant
  have hr_pos : 0 < r := chowJonesConstant_pos
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hr_cubic : r ^ 3 - 2 * r ^ 2 - 2 * r + 2 = 0 := chowJonesConstant_cubic
  have hquad_pos : 0 < r ^ 2 - r - 2 := by
    have hfac : r ^ 2 - r - 2 = (r - 2) * (r + 1) := by ring
    rw [hfac]
    exact mul_pos (by linarith) (by linarith)
  let u : FibMomentState 2 → ℝ := fun
    | Sum.inl 0 => 2
    | Sum.inl 1 => r ^ 2 - r - 2
    | Sum.inl 2 => 2
    | Sum.inr (Sum.inl 0) => 2 * (r ^ 2 - 1) / r
    | Sum.inr (Sum.inl 1) => (r - 1) * (r + 2) / r
    | Sum.inr (Sum.inr 0) => 2 / r
    | Sum.inr (Sum.inr 1) => (r ^ 2 - r - 2) / r
    | Sum.inr (Sum.inr 2) => 2 / r
  have hu_pos : ∀ s : FibMomentState 2, 0 < u s := by
    intro s
    rcases s with a | j | b
    · fin_cases a
      · dsimp [u]; norm_num
      · dsimp [u]; exact hquad_pos
      · dsimp [u]; norm_num
    · fin_cases j
      · dsimp [u]
        exact _root_.div_pos (by nlinarith) hr_pos
      · dsimp [u]
        exact _root_.div_pos (mul_pos (by linarith) (by linarith)) hr_pos
    · fin_cases b
      · dsimp [u]; exact _root_.div_pos (by norm_num) hr_pos
      · dsimp [u]; exact _root_.div_pos hquad_pos hr_pos
      · dsimp [u]; exact _root_.div_pos (by norm_num) hr_pos
  have hu_eig : fibPartitionMomentMatrix 2 *ᵥ u = r • u := by
    ext s
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type,
      Fin.sum_univ_succ, Fin.sum_univ_zero]
    rcases s with a | j | b
    · fin_cases a
      · norm_num [u]
        field_simp
        ring
      · norm_num [u]
        field_simp
        linear_combination -(r + 1) * hr_cubic
      · norm_num [u]
        field_simp
        linarith [hr_cubic]
    · fin_cases j
      · norm_num [u]
        field_simp
        ring
      · norm_num [u]
        field_simp
        ring
    · fin_cases b
      · norm_num [u]
        field_simp
      · norm_num [u]
        field_simp
      · norm_num [u]
        field_simp
  rw [fibPartitionMomentGrowth_def]
  exact perronRoot_eq_of_isIrreducible_mulVec (isIrreducible_fibPartitionMomentMatrix 2)
    hr_pos.le hu_pos hu_eig

/-! ### The Chow–Jones second moment $V(H)$ and its asymptotics -/

/-- The second-moment summatory function $V(H) = \sum_{n=0}^{H} R(n)^2$ of the Fibonacci partition
function. -/
def fibPartitionSecondMoment (H : ℕ) : ℕ :=
  ∑ n ∈ Finset.range (H + 1), fibPartition n ^ 2

theorem fibPartitionSecondMoment_def (H : ℕ) :
    fibPartitionSecondMoment H = ∑ n ∈ Finset.range (H + 1), fibPartition n ^ 2 := by
  rfl

@[simp]
theorem fibPartitionSecondMoment_zero : fibPartitionSecondMoment 0 = 1 := by
  simp [fibPartitionSecondMoment_def]

/-- One-step recurrence $V(H + 1) = V(H) + R(H + 1)^2$. -/
theorem fibPartitionSecondMoment_succ (H : ℕ) :
    fibPartitionSecondMoment (H + 1) = fibPartitionSecondMoment H + fibPartition (H + 1) ^ 2 := by
  simp [fibPartitionSecondMoment_def, Finset.sum_range_succ]

/-- `PaperLib.Nat.fibPartitionSecondMoment H` agrees with `PaperLib.Nat.fibPartitionMoment 2 H`. -/
theorem fibPartitionSecondMoment_eq_fibPartitionMoment (H : ℕ) :
    fibPartitionSecondMoment H = fibPartitionMoment 2 H := by
  rw [fibPartitionSecondMoment_def, fibPartitionMoment_def]

/-- `PaperLib.Nat.fibPartitionSecondMoment` is monotone. -/
theorem fibPartitionSecondMoment_mono : Monotone fibPartitionSecondMoment :=
  fun _ _ h ↦ by
    simpa only [fibPartitionSecondMoment_eq_fibPartitionMoment] using fibPartitionMoment_mono 2 h

/-- `V(H)` is strictly positive for every $H \in \mathbb{N}$. -/
theorem fibPartitionSecondMoment_pos (H : ℕ) : 0 < fibPartitionSecondMoment H := by
  simpa only [fibPartitionSecondMoment_eq_fibPartitionMoment] using fibPartitionMoment_pos 2 H

/-- Chow–Jones theorem (uniform two-sided form): there exist constants $c_1, c_2 > 0$ such that for
every integer $H \ge 1$,
$$c_1 H^{\log \lambda_1 / \log \varphi} \le V(H) \le c_2 H^{\log \lambda_1 / \log \varphi},$$
where $\lambda_1$ (`PaperLib.Nat.chowJonesConstant`) is the greatest root of
$x^3 - 2x^2 - 2x + 2$. -/
theorem fibPartitionSecondMoment_asymp_rpow :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ H : ℕ, 1 ≤ H →
      c₁ * (H : ℝ) ^ (Real.log chowJonesConstant / Real.log Real.goldenRatio) ≤
        (fibPartitionSecondMoment H : ℝ) ∧
      (fibPartitionSecondMoment H : ℝ) ≤
        c₂ * (H : ℝ) ^ (Real.log chowJonesConstant / Real.log Real.goldenRatio) := by
  simpa only [fibPartitionSecondMoment_eq_fibPartitionMoment, fibPartitionMomentGrowth_two] using
    fibPartitionMoment_asymp_rpow (k := 2) (by decide)

/-- Chow–Jones theorem (`Asymptotics.IsTheta` form):
$V(H) = \Theta(H^{\log \lambda_1 / \log \varphi})$ as $H \to \infty$. -/
theorem fibPartitionSecondMoment_isTheta_rpow :
    (fun H : ℕ ↦ (fibPartitionSecondMoment H : ℝ)) =Θ[atTop]
      fun H : ℕ ↦ (H : ℝ) ^ (Real.log chowJonesConstant / Real.log Real.goldenRatio) := by
  simpa only [fibPartitionSecondMoment_eq_fibPartitionMoment, fibPartitionMomentGrowth_two] using
    fibPartitionMoment_isTheta_rpow (k := 2) (by decide)

/-- The Chow–Jones second-moment exponent $\log \lambda_1 / \log \varphi$ strictly exceeds the
Cauchy–Schwarz lower bound $2 \lambda - 1$ obtained from $A(H)^2 \le (H + 1) V(H)$. -/
theorem two_mul_fibPartitionExponent_sub_one_lt :
    2 * fibPartitionExponent - 1 <
      Real.log chowJonesConstant / Real.log Real.goldenRatio := by
  have hlogφ_pos : 0 < Real.log Real.goldenRatio :=
    Real.log_pos Real.one_lt_goldenRatio
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hsqrt5 : (223 / 100 : ℝ) < √5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hφ_gt : (1615 / 1000 : ℝ) < Real.goldenRatio := by
    rw [Real.goldenRatio]
    linarith
  have hdiv_lt : (4 : ℝ) / Real.goldenRatio < chowJonesConstant := by
    have h1 : (4 : ℝ) / Real.goldenRatio < 248 / 100 := by
      rw [div_lt_iff₀ hφ_pos]
      linarith
    exact h1.trans chowJonesConstant_mem_Ioo.1
  have hlog_lt : Real.log ((4 : ℝ) / Real.goldenRatio) < Real.log chowJonesConstant :=
    Real.log_lt_log (_root_.div_pos (by norm_num) hφ_pos) hdiv_lt
  have hlog_eq : Real.log ((4 : ℝ) / Real.goldenRatio) =
      2 * Real.log 2 - Real.log Real.goldenRatio := by
    rw [Real.log_div (by norm_num) hφ_pos.ne',
      show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
  rw [fibPartitionExponent_def]
  have hrew : 2 * (Real.log 2 / Real.log Real.goldenRatio) - 1 =
      (2 * Real.log 2 - Real.log Real.goldenRatio) / Real.log Real.goldenRatio := by
    field_simp [hlogφ_pos.ne']
  rw [hrew, div_lt_div_iff_of_pos_right hlogφ_pos, ← hlog_eq]
  exact hlog_lt

end PaperLib.Nat
