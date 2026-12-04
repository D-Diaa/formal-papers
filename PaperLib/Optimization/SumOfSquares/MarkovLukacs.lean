module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic

import PaperLib.Probability.Moments.Hamburger

/-!
# Degree-Bounded Univariate Sums of Squares and the Markov–Lukács Theorem

This module develops the exact degree-bounded **Markov–Lukács theorem** characterizing univariate
real polynomials nonnegative on a compact interval $[a, b] \subset \mathbb{R}$ ($a < b$) via
degree-bounded sum-of-squares representations:

1. **Degree-bounded univariate sums of squares (`IsUniBoundedSOS`)**: finite sums
   $\sum_{j=0}^{m-1} f_j^2$ with $\deg f_j \le k$, cone closure properties, convexity, and the
   exact degree-bounded equivalence with global nonnegativity and two-square decompositions
   $u^2 + v^2$ ($\deg u, \deg v \le k$).
2. **Degree-bounded Markov–Lukács interval SOS cone (`intervalSOSCone`)**: parity-indexed
   weighted sum-of-squares cones on $[a, b]$:
   - $d = 0$: nonnegative constants (`IsUniBoundedSOS 0`);
   - even $d = 2(m + 1)$: $s_0 + (X - a)(b - X) s_1$ with $s_0 \in \Sigma_{2(m+1)}$,
     $s_1 \in \Sigma_{2m}$;
   - odd $d = 2k + 1$: $(X - a) s_0 + (b - X) s_1$ with $s_0, s_1 \in \Sigma_{2k}$;
   together with degree bounds, interval nonnegativity, convex cone closure, exact degree-raising
   multiplication by $(X - a)$, $(b - X)$, and bounded-degree SOS polynomials, and cone
   monotonicity for $a < b$.
3. **Markov–Lukács theorem (`mem_intervalSOSCone_iff`, `mem_intervalSOSCone_tfae`)**: for
   $a < b$ and $d \in \mathbb{N}$, membership in `intervalSOSCone a b d` is equivalent to
   $\deg p \le d$ and $p(x) \ge 0$ on $[a, b]$ (equivalently on $(a, b)$, or under the affine
   parameterization $t \mapsto a + t(b - a)$ on $[0, 1]$), yielding explicit four-square
   parity decompositions, cone multiplicativity, and a Putinar-type representation on $[a, b]$.
4. **Sharpness and nontriviality witnesses**: proof that
   $X - a \notin \mathrm{intervalSOSCone}\,a\,a\,(2(m+1))$ (in particular for $d = 2$),
   demonstrating sharpness of the strict inequality $a < b$, alongside concrete positive and
   negative witnesses in even and odd degrees.

## Main declarations

- `Optimization.SumOfSquares.IsUniBoundedSOS`, `Optimization.SumOfSquares.isUniBoundedSOS_def`,
  `Optimization.SumOfSquares.isUniBoundedSOS_iff`,
  `Optimization.SumOfSquares.isUniBoundedSOS_iff_exists_sq_add_sq`,
  `Optimization.SumOfSquares.isUniBoundedSOS_iff_eval_nonneg`,
  `Optimization.SumOfSquares.isUniBoundedSOS_zero_iff`,
  `Optimization.SumOfSquares.convex_setOf_isUniBoundedSOS`.
- `Optimization.SumOfSquares.intervalSOSCone`, `Optimization.SumOfSquares.intervalSOSCone_def`,
  `Optimization.SumOfSquares.mem_intervalSOSCone_zero_iff`,
  `Optimization.SumOfSquares.mem_intervalSOSCone_two_mul_succ_iff`,
  `Optimization.SumOfSquares.mem_intervalSOSCone_two_mul_add_two_iff`,
  `Optimization.SumOfSquares.mem_intervalSOSCone_two_mul_add_one_iff`,
  `Optimization.SumOfSquares.eval_nonneg_of_mem_intervalSOSCone`,
  `Optimization.SumOfSquares.natDegree_le_of_mem_intervalSOSCone`,
  `Optimization.SumOfSquares.convex_intervalSOSCone`,
  `Optimization.SumOfSquares.intervalSOSCone_mono`.
- `Optimization.SumOfSquares.mem_intervalSOSCone_iff`,
  `Optimization.SumOfSquares.mem_intervalSOSCone_tfae`,
  `Optimization.SumOfSquares.exists_even_four_sq_interval_iff`,
  `Optimization.SumOfSquares.exists_odd_four_sq_interval_iff`,
  `Optimization.SumOfSquares.mul_mem_intervalSOSCone`,
  `Optimization.SumOfSquares.exists_putinar_decomp_Icc_iff`.
- `Optimization.SumOfSquares.not_mem_intervalSOSCone_self_even`,
  `Optimization.SumOfSquares.not_mem_intervalSOSCone_self`,
  `Optimization.SumOfSquares.one_sub_X_sq_mem_intervalSOSCone`,
  `Optimization.SumOfSquares.one_sub_X_mem_intervalSOSCone`,
  `Optimization.SumOfSquares.neg_one_not_mem_intervalSOSCone`,
  `Optimization.SumOfSquares.X_not_mem_intervalSOSCone`.
-/

@[expose] public section

namespace Optimization.SumOfSquares

open Polynomial

section BoundedDegreeUnivariateSOS

/-- A univariate real polynomial $s \in \mathbb{R}[X]$ is a *degree-bounded sum of squares* of
half-degree bound $k$ if $s = \sum_{j=0}^{m-1} f_j^2$ for some $m \in \mathbb{N}$ and polynomials
$f_0, \dots, f_{m-1} \in \mathbb{R}[X]$ each satisfying $\deg f_j \le k$. -/
def IsUniBoundedSOS (k : ℕ) (s : ℝ[X]) : Prop :=
  ∃ (m : ℕ) (f : Fin m → ℝ[X]), (∀ j, (f j).natDegree ≤ k) ∧ s = ∑ j, f j ^ 2

/-- Definitional unfolding of `IsUniBoundedSOS`. -/
lemma isUniBoundedSOS_def (k : ℕ) (s : ℝ[X]) : IsUniBoundedSOS k s =
    ∃ (m : ℕ) (f : Fin m → ℝ[X]), (∀ j, (f j).natDegree ≤ k) ∧ s = ∑ j, f j ^ 2 :=
  rfl

/-- Characterization of `IsUniBoundedSOS k s` as a finite sum of squares of polynomials of degree
at most $k$. -/
theorem isUniBoundedSOS_iff {k : ℕ} {s : ℝ[X]} :
    IsUniBoundedSOS k s ↔
      ∃ (m : ℕ) (f : Fin m → ℝ[X]), (∀ j, (f j).natDegree ≤ k) ∧ s = ∑ j, f j ^ 2 :=
  Iff.rfl

/-- The zero polynomial is a degree-bounded sum of squares of any half-degree bound $k$. -/
@[simp]
theorem IsUniBoundedSOS.zero (k : ℕ) : IsUniBoundedSOS k 0 :=
  ⟨0, Fin.elim0, fun j ↦ j.elim0, by simp⟩

/-- The constant polynomial $1$ is a degree-bounded sum of squares of any half-degree bound $k$. -/
@[simp]
theorem IsUniBoundedSOS.one (k : ℕ) : IsUniBoundedSOS k 1 :=
  ⟨1, fun _ ↦ 1, fun _ ↦ by simp, by simp⟩

/-- Any nonnegative constant polynomial $C(c)$ ($c \ge 0$) is a degree-bounded sum of squares of
any half-degree bound $k$. -/
theorem IsUniBoundedSOS.const_of_nonneg (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    IsUniBoundedSOS k (C c) :=
  ⟨1, fun _ ↦ C (Real.sqrt c), fun _ ↦ by simp, by
    simp [← C.map_pow, Real.sq_sqrt hc]⟩

/-- The square $f^2$ of any polynomial $f \in \mathbb{R}[X]$ with $\deg f \le k$ satisfies
`IsUniBoundedSOS k (f ^ 2)`. -/
theorem IsUniBoundedSOS.sq {k : ℕ} {f : ℝ[X]} (hf : f.natDegree ≤ k) :
    IsUniBoundedSOS k (f ^ 2) :=
  ⟨1, fun _ ↦ f, fun _ ↦ hf, by simp⟩

/-- Degree-bounded sums of squares are monotone in the half-degree bound $k$. -/
theorem IsUniBoundedSOS.mono {k₁ k₂ : ℕ} {s : ℝ[X]} (hk : k₁ ≤ k₂) (hs : IsUniBoundedSOS k₁ s) :
    IsUniBoundedSOS k₂ s := by
  rcases hs with ⟨m, f, hf, rfl⟩
  exact ⟨m, f, fun j ↦ (hf j).trans hk, rfl⟩

/-- The cone of degree-bounded sums of squares of half-degree bound $k$ is closed under addition. -/
theorem IsUniBoundedSOS.add {k : ℕ} {s t : ℝ[X]} (hs : IsUniBoundedSOS k s)
    (ht : IsUniBoundedSOS k t) : IsUniBoundedSOS k (s + t) := by
  rcases hs with ⟨m₁, f₁, hf₁, rfl⟩
  rcases ht with ⟨m₂, f₂, hf₂, rfl⟩
  refine ⟨m₁ + m₂, Fin.addCases f₁ f₂, fun j ↦ ?_, ?_⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simpa only [Fin.addCases_left] using hf₁ i
    · simpa only [Fin.addCases_right] using hf₂ i
  · rw [Fin.sum_univ_add]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by simp [Fin.addCases_left]
    · exact Finset.sum_congr rfl fun i _ ↦ by simp [Fin.addCases_right]

/-- The cone of degree-bounded sums of squares is closed under nonnegative scalar multiplication. -/
theorem IsUniBoundedSOS.smul_of_nonneg {k : ℕ} {c : ℝ} {s : ℝ[X]} (hc : 0 ≤ c)
    (hs : IsUniBoundedSOS k s) : IsUniBoundedSOS k (c • s) := by
  rcases hs with ⟨m, f, hf, rfl⟩
  refine ⟨m, fun j ↦ C (Real.sqrt c) * f j, fun j ↦ ?_, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (hf j)
  · rw [smul_eq_C_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, ← C.map_pow, Real.sq_sqrt hc]

/-- Any polynomial satisfying `IsUniBoundedSOS k s` has degree at most $2k$. -/
theorem IsUniBoundedSOS.natDegree_le {k : ℕ} {s : ℝ[X]} (hs : IsUniBoundedSOS k s) :
    s.natDegree ≤ 2 * k := by
  rcases hs with ⟨m, f, hf, rfl⟩
  refine (natDegree_sum_le Finset.univ fun j ↦ f j ^ 2).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j _ ↦ ?_⟩
  exact (natDegree_pow_le).trans (Nat.mul_le_mul_left 2 (hf j))

/-- Any polynomial satisfying `IsUniBoundedSOS k s` is everywhere nonnegative on $\mathbb{R}$. -/
theorem IsUniBoundedSOS.eval_nonneg {k : ℕ} {s : ℝ[X]} (hs : IsUniBoundedSOS k s) (x : ℝ) :
    0 ≤ s.eval x := by
  rcases hs with ⟨m, f, _, rfl⟩
  change 0 ≤ evalRingHom x (∑ j, f j ^ 2)
  rw [map_sum]
  exact Finset.sum_nonneg fun j _ ↦ by
    rw [map_pow]; exact sq_nonneg _

private lemma natDegree_sq_add_sq (u v : ℝ[X]) :
    (u ^ 2 + v ^ 2).natDegree = 2 * max u.natDegree v.natDegree := by
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  have hdu : (u ^ 2).natDegree = 2 * u.natDegree := by simp
  have hdv : (v ^ 2).natDegree = 2 * v.natDegree := by simp
  rcases lt_trichotomy u.natDegree v.natDegree with hlt | heq | hgt
  · rw [max_eq_right hlt.le,
      natDegree_add_eq_right_of_natDegree_lt (by omega : (u ^ 2).natDegree < (v ^ 2).natDegree),
      hdv]
  · rw [heq, max_self]
    have hduv : (u ^ 2).natDegree = (v ^ 2).natDegree := by omega
    refine le_antisymm ((natDegree_add_le _ _).trans (by rw [hdu, hdv, heq]; simp)) ?_
    refine le_natDegree_of_ne_zero ?_
    rw [coeff_add, ← hdv, ← hduv, coeff_natDegree, hduv, coeff_natDegree,
      leadingCoeff_pow, leadingCoeff_pow]
    have hpos : 0 < u.leadingCoeff ^ 2 + v.leadingCoeff ^ 2 :=
      add_pos (sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hu))
        (sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hv))
    exact hpos.ne'
  · rw [max_eq_left hgt.le,
      natDegree_add_eq_left_of_natDegree_lt (by omega : (v ^ 2).natDegree < (u ^ 2).natDegree),
      hdu]

/-- **Exact degree-bounded characterization of global univariate sums of squares**: a polynomial
$s \in \mathbb{R}[X]$ satisfies `IsUniBoundedSOS k s` if and only if $\deg s \le 2k$ and
$s(x) \ge 0$ for all $x \in \mathbb{R}$. -/
theorem isUniBoundedSOS_iff_eval_nonneg {k : ℕ} {s : ℝ[X]} :
    IsUniBoundedSOS k s ↔ s.natDegree ≤ 2 * k ∧ ∀ x : ℝ, 0 ≤ s.eval x := by
  refine ⟨fun hs ↦ ⟨hs.natDegree_le, hs.eval_nonneg⟩, fun ⟨hdeg, hnonneg⟩ ↦ ?_⟩
  obtain ⟨u, v, rfl⟩ := Polynomial.exists_sq_add_sq_iff_eval_nonneg.mpr hnonneg
  have hmax : max u.natDegree v.natDegree ≤ k := by
    have h2 := hdeg
    rw [natDegree_sq_add_sq u v] at h2
    omega
  exact (IsUniBoundedSOS.sq ((le_max_left _ _).trans hmax)).add
    (IsUniBoundedSOS.sq ((le_max_right _ _).trans hmax))

/-- **Two-squares equivalence for degree-bounded univariate sums of squares**: every polynomial
satisfying `IsUniBoundedSOS k s` is a sum of at most two squares $u^2 + v^2$ with
$\deg u, \deg v \le k$. -/
theorem isUniBoundedSOS_iff_exists_sq_add_sq {k : ℕ} {s : ℝ[X]} :
    IsUniBoundedSOS k s ↔
      ∃ u v : ℝ[X], u.natDegree ≤ k ∧ v.natDegree ≤ k ∧ s = u ^ 2 + v ^ 2 := by
  refine ⟨fun hs ↦ ?_, fun ⟨u, v, hu, hv, hEq⟩ ↦ hEq ▸ (IsUniBoundedSOS.sq hu).add (.sq hv)⟩
  obtain ⟨u, v, rfl⟩ := Polynomial.exists_sq_add_sq_iff_eval_nonneg.mpr hs.eval_nonneg
  have hmax : max u.natDegree v.natDegree ≤ k := by
    have h2 := hs.natDegree_le
    rw [natDegree_sq_add_sq u v] at h2
    omega
  exact ⟨u, v, (le_max_left _ _).trans hmax, (le_max_right _ _).trans hmax, rfl⟩

/-- The product of two degree-bounded sums of squares of half-degree bounds $k_1$ and $k_2$ is a
degree-bounded sum of squares of half-degree bound $k_1 + k_2$. -/
theorem IsUniBoundedSOS.mul {k₁ k₂ : ℕ} {s t : ℝ[X]} (hs : IsUniBoundedSOS k₁ s)
    (ht : IsUniBoundedSOS k₂ t) : IsUniBoundedSOS (k₁ + k₂) (s * t) :=
  isUniBoundedSOS_iff_eval_nonneg.mpr
    ⟨natDegree_mul_le.trans (by linarith [hs.natDegree_le, ht.natDegree_le]),
      fun x ↦ by rw [eval_mul]; exact mul_nonneg (hs.eval_nonneg x) (ht.eval_nonneg x)⟩

/-- A polynomial satisfies `IsUniBoundedSOS 0 s` if and only if it is a nonnegative constant. -/
theorem isUniBoundedSOS_zero_iff {s : ℝ[X]} :
    IsUniBoundedSOS 0 s ↔ ∃ c : ℝ, 0 ≤ c ∧ s = C c := by
  refine ⟨fun hs ↦ ?_, fun ⟨c, hc, hEq⟩ ↦ hEq ▸ IsUniBoundedSOS.const_of_nonneg 0 hc⟩
  have hdeg : s.natDegree = 0 := Nat.eq_zero_of_le_zero (by simpa using hs.natDegree_le)
  have hEq : s = C (s.coeff 0) := eq_C_of_natDegree_eq_zero hdeg
  have hc : 0 ≤ s.coeff 0 := by
    have h0 := hs.eval_nonneg 0
    rwa [hEq, eval_C] at h0
  exact ⟨s.coeff 0, hc, hEq⟩

/-- The set of degree-bounded univariate sums of squares of half-degree bound $k$ is convex. -/
theorem convex_setOf_isUniBoundedSOS (k : ℕ) : Convex ℝ {s : ℝ[X] | IsUniBoundedSOS k s} :=
  fun _ hs _ ht _ _ ha hb _ ↦ (hs.smul_of_nonneg ha).add (ht.smul_of_nonneg hb)

/-- Non-vacuity witness: for every $k \in \mathbb{N}$, there exists a nonzero polynomial in
`IsUniBoundedSOS k`. -/
theorem exists_nontrivial_isUniBoundedSOS (k : ℕ) :
    ∃ s : ℝ[X], s ≠ 0 ∧ IsUniBoundedSOS k s :=
  ⟨1, one_ne_zero, IsUniBoundedSOS.one k⟩

/-- Non-tautology witness: for every $k \in \mathbb{N}$, there exists a polynomial not satisfying
`IsUniBoundedSOS k`. -/
theorem exists_not_isUniBoundedSOS (k : ℕ) : ∃ s : ℝ[X], ¬ IsUniBoundedSOS k s :=
  ⟨-1, fun h ↦ by have := h.eval_nonneg 0; norm_num at this⟩

end BoundedDegreeUnivariateSOS

section IntervalSOSCone

/-- The degree-$d$ Markov–Lukács sum-of-squares cone on $[a, b] \subseteq \mathbb{R}$.

- For $d = 0$, it consists of degree-$0$ sums of squares (`IsUniBoundedSOS 0`).
- For even $d = 2(m + 1)$, it consists of polynomials $s_0 + (X - a)(b - X) s_1$ with
  `IsUniBoundedSOS (m + 1) s₀` and `IsUniBoundedSOS m s₁`.
- For odd $d = 2k + 1$, it consists of polynomials $(X - a) s_0 + (b - X) s_1$ with
  `IsUniBoundedSOS k s₀` and `IsUniBoundedSOS k s₁`. -/
def intervalSOSCone (a b : ℝ) (d : ℕ) : Set ℝ[X] :=
  if d = 0 then
    {p : ℝ[X] | IsUniBoundedSOS 0 p}
  else if Even d then
    {p : ℝ[X] | ∃ s₀ s₁ : ℝ[X],
      IsUniBoundedSOS (d / 2) s₀ ∧ IsUniBoundedSOS (d / 2 - 1) s₁ ∧
        p = s₀ + (X - C a) * (C b - X) * s₁}
  else
    {p : ℝ[X] | ∃ s₀ s₁ : ℝ[X],
      IsUniBoundedSOS (d / 2) s₀ ∧ IsUniBoundedSOS (d / 2) s₁ ∧
        p = (X - C a) * s₀ + (C b - X) * s₁}

/-- Definitional unfolding of `intervalSOSCone`. -/
lemma intervalSOSCone_def (a b : ℝ) (d : ℕ) : intervalSOSCone a b d =
    if d = 0 then
      {p : ℝ[X] | IsUniBoundedSOS 0 p}
    else if Even d then
      {p : ℝ[X] | ∃ s₀ s₁ : ℝ[X],
        IsUniBoundedSOS (d / 2) s₀ ∧ IsUniBoundedSOS (d / 2 - 1) s₁ ∧
          p = s₀ + (X - C a) * (C b - X) * s₁}
    else
      {p : ℝ[X] | ∃ s₀ s₁ : ℝ[X],
        IsUniBoundedSOS (d / 2) s₀ ∧ IsUniBoundedSOS (d / 2) s₁ ∧
          p = (X - C a) * s₀ + (C b - X) * s₁} :=
  rfl

/-- Membership in `intervalSOSCone a b 0` is equivalent to `IsUniBoundedSOS 0 p`. -/
@[simp]
theorem mem_intervalSOSCone_zero_iff (a b : ℝ) (p : ℝ[X]) :
    p ∈ intervalSOSCone a b 0 ↔ IsUniBoundedSOS 0 p := by
  simp [intervalSOSCone_def]

/-- Membership in `intervalSOSCone a b (2 * (m + 1))` is equivalent to a Markov–Lukács
even-degree weighted sum-of-squares representation $s_0 + (X - a)(b - X) s_1$. -/
@[simp]
theorem mem_intervalSOSCone_two_mul_succ_iff (a b : ℝ) (m : ℕ) (p : ℝ[X]) :
    p ∈ intervalSOSCone a b (2 * (m + 1)) ↔
      ∃ s₀ s₁ : ℝ[X], IsUniBoundedSOS (m + 1) s₀ ∧ IsUniBoundedSOS m s₁ ∧
        p = s₀ + (X - C a) * (C b - X) * s₁ := by
  have hne : 2 * (m + 1) ≠ 0 := by omega
  have hev : Even (2 * (m + 1)) := ⟨m + 1, by ring⟩
  have hdiv : 2 * (m + 1) / 2 = m + 1 := Nat.mul_div_cancel_left (m + 1) two_pos
  simp [intervalSOSCone_def, hne, hev, hdiv]

/-- Membership in `intervalSOSCone a b (2 * m + 2)` is equivalent to a Markov–Lukács even-degree
weighted sum-of-squares representation $s_0 + (X - a)(b - X) s_1$. -/
@[simp]
theorem mem_intervalSOSCone_two_mul_add_two_iff (a b : ℝ) (m : ℕ) (p : ℝ[X]) :
    p ∈ intervalSOSCone a b (2 * m + 2) ↔
      ∃ s₀ s₁ : ℝ[X], IsUniBoundedSOS (m + 1) s₀ ∧ IsUniBoundedSOS m s₁ ∧
        p = s₀ + (X - C a) * (C b - X) * s₁ := by
  rw [show 2 * m + 2 = 2 * (m + 1) by ring]
  exact mem_intervalSOSCone_two_mul_succ_iff a b m p

/-- Membership in `intervalSOSCone a b (2 * k + 1)` is equivalent to a Markov–Lukács odd-degree
weighted sum-of-squares representation $(X - a) s_0 + (b - X) s_1$. -/
@[simp]
theorem mem_intervalSOSCone_two_mul_add_one_iff (a b : ℝ) (k : ℕ) (p : ℝ[X]) :
    p ∈ intervalSOSCone a b (2 * k + 1) ↔
      ∃ s₀ s₁ : ℝ[X], IsUniBoundedSOS k s₀ ∧ IsUniBoundedSOS k s₁ ∧
        p = (X - C a) * s₀ + (C b - X) * s₁ := by
  have hodd : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [intervalSOSCone_def, hodd, hdiv]

private lemma nat_parity_cases (d : ℕ) :
    d = 0 ∨ (∃ m : ℕ, d = 2 * (m + 1)) ∨ (∃ k : ℕ, d = 2 * k + 1) := by
  rcases d with _ | n
  · exact Or.inl rfl
  · rcases Nat.even_or_odd (n + 1) with ⟨r, hr⟩ | ⟨k, hk⟩
    · rcases r with _ | m
      · omega
      · exact Or.inr (Or.inl ⟨m, by omega⟩)
    · exact Or.inr (Or.inr ⟨k, hk⟩)

private lemma natDegree_C_sub_X_le (b : ℝ) : (C b - X).natDegree ≤ 1 := by
  refine (natDegree_sub_le (C b) X).trans ?_
  simp

private lemma natDegree_X_sub_C_le (a : ℝ) : (X - C a).natDegree ≤ 1 := by
  rw [natDegree_X_sub_C]

/-- Every polynomial in `intervalSOSCone a b d` is nonnegative on $[a, b]$. -/
theorem eval_nonneg_of_mem_intervalSOSCone {a b : ℝ} {d : ℕ} {p : ℝ[X]}
    (hp : p ∈ intervalSOSCone a b d) {x : ℝ} (hx : x ∈ Set.Icc a b) : 0 ≤ p.eval x := by
  have hxa : 0 ≤ x - a := sub_nonneg.mpr hx.1
  have hbx : 0 ≤ b - x := sub_nonneg.mpr hx.2
  rcases nat_parity_cases d with rfl | ⟨m, rfl⟩ | ⟨k, rfl⟩
  · exact (mem_intervalSOSCone_zero_iff a b p).mp hp |>.eval_nonneg x
  · rcases (mem_intervalSOSCone_two_mul_succ_iff a b m p).mp hp with ⟨s₀, s₁, hs₀, hs₁, rfl⟩
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C]
    exact add_nonneg (hs₀.eval_nonneg x)
      (mul_nonneg (mul_nonneg hxa hbx) (hs₁.eval_nonneg x))
  · rcases (mem_intervalSOSCone_two_mul_add_one_iff a b k p).mp hp with ⟨s₀, s₁, hs₀, hs₁, rfl⟩
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C]
    exact add_nonneg (mul_nonneg hxa (hs₀.eval_nonneg x)) (mul_nonneg hbx (hs₁.eval_nonneg x))

/-- Every polynomial in `intervalSOSCone a b d` has degree at most $d$. -/
theorem natDegree_le_of_mem_intervalSOSCone {a b : ℝ} {d : ℕ} {p : ℝ[X]}
    (hp : p ∈ intervalSOSCone a b d) : p.natDegree ≤ d := by
  rcases nat_parity_cases d with rfl | ⟨m, rfl⟩ | ⟨k, rfl⟩
  · simpa using (mem_intervalSOSCone_zero_iff a b p).mp hp |>.natDegree_le
  · rcases (mem_intervalSOSCone_two_mul_succ_iff a b m p).mp hp with ⟨s₀, s₁, hs₀, hs₁, rfl⟩
    refine (natDegree_add_le _ _).trans (max_le hs₀.natDegree_le ?_)
    have := natDegree_mul_le (p := (X - C a) * (C b - X)) (q := s₁)
    have := natDegree_mul_le (p := X - C a) (q := C b - X)
    have := natDegree_X_sub_C_le a; have := natDegree_C_sub_X_le b; have := hs₁.natDegree_le
    omega
  · rcases (mem_intervalSOSCone_two_mul_add_one_iff a b k p).mp hp with ⟨s₀, s₁, hs₀, hs₁, rfl⟩
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · have := natDegree_mul_le (p := X - C a) (q := s₀)
      have := natDegree_X_sub_C_le a; have := hs₀.natDegree_le; omega
    · have := natDegree_mul_le (p := C b - X) (q := s₁)
      have := natDegree_C_sub_X_le b; have := hs₁.natDegree_le; omega

/-- The zero polynomial belongs to `intervalSOSCone a b d` for all $a, b \in \mathbb{R}$ and
$d \in \mathbb{N}$. -/
@[simp]
theorem zero_mem_intervalSOSCone (a b : ℝ) (d : ℕ) : (0 : ℝ[X]) ∈ intervalSOSCone a b d := by
  rcases nat_parity_cases d with rfl | ⟨m, rfl⟩ | ⟨k, rfl⟩
  · simp
  · rw [mem_intervalSOSCone_two_mul_succ_iff]
    exact ⟨0, 0, .zero _, .zero _, by ring⟩
  · rw [mem_intervalSOSCone_two_mul_add_one_iff]
    exact ⟨0, 0, .zero _, .zero _, by ring⟩

/-- `intervalSOSCone a b d` is closed under polynomial addition. -/
theorem add_mem_intervalSOSCone {a b : ℝ} {d : ℕ} {p q : ℝ[X]}
    (hp : p ∈ intervalSOSCone a b d) (hq : q ∈ intervalSOSCone a b d) :
    p + q ∈ intervalSOSCone a b d := by
  rcases nat_parity_cases d with rfl | ⟨m, rfl⟩ | ⟨k, rfl⟩
  · exact (mem_intervalSOSCone_zero_iff a b _).mpr
      (((mem_intervalSOSCone_zero_iff a b p).mp hp).add
        ((mem_intervalSOSCone_zero_iff a b q).mp hq))
  · rcases (mem_intervalSOSCone_two_mul_succ_iff a b m p).mp hp with ⟨s₀, s₁, hs₀, hs₁, rfl⟩
    rcases (mem_intervalSOSCone_two_mul_succ_iff a b m q).mp hq with ⟨t₀, t₁, ht₀, ht₁, rfl⟩
    rw [mem_intervalSOSCone_two_mul_succ_iff]
    exact ⟨s₀ + t₀, s₁ + t₁, hs₀.add ht₀, hs₁.add ht₁, by ring⟩
  · rcases (mem_intervalSOSCone_two_mul_add_one_iff a b k p).mp hp with ⟨s₀, s₁, hs₀, hs₁, rfl⟩
    rcases (mem_intervalSOSCone_two_mul_add_one_iff a b k q).mp hq with ⟨t₀, t₁, ht₀, ht₁, rfl⟩
    rw [mem_intervalSOSCone_two_mul_add_one_iff]
    exact ⟨s₀ + t₀, s₁ + t₁, hs₀.add ht₀, hs₁.add ht₁, by ring⟩

/-- `intervalSOSCone a b d` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_intervalSOSCone {a b : ℝ} {d : ℕ} {c : ℝ} {p : ℝ[X]}
    (hc : 0 ≤ c) (hp : p ∈ intervalSOSCone a b d) : c • p ∈ intervalSOSCone a b d := by
  rcases nat_parity_cases d with rfl | ⟨m, rfl⟩ | ⟨k, rfl⟩
  · exact (mem_intervalSOSCone_zero_iff a b _).mpr
      (((mem_intervalSOSCone_zero_iff a b p).mp hp).smul_of_nonneg hc)
  · rcases (mem_intervalSOSCone_two_mul_succ_iff a b m p).mp hp with ⟨s₀, s₁, hs₀, hs₁, rfl⟩
    rw [mem_intervalSOSCone_two_mul_succ_iff]
    exact ⟨c • s₀, c • s₁, hs₀.smul_of_nonneg hc, hs₁.smul_of_nonneg hc, by
      simp only [smul_eq_C_mul]; ring⟩
  · rcases (mem_intervalSOSCone_two_mul_add_one_iff a b k p).mp hp with ⟨s₀, s₁, hs₀, hs₁, rfl⟩
    rw [mem_intervalSOSCone_two_mul_add_one_iff]
    exact ⟨c • s₀, c • s₁, hs₀.smul_of_nonneg hc, hs₁.smul_of_nonneg hc, by
      simp only [smul_eq_C_mul]; ring⟩

/-- `intervalSOSCone a b d` is a convex subset of $\mathbb{R}[X]$. -/
theorem convex_intervalSOSCone (a b : ℝ) (d : ℕ) : Convex ℝ (intervalSOSCone a b d) :=
  fun _ hp _ hq _ _ ha hb _ ↦
    add_mem_intervalSOSCone (smul_mem_intervalSOSCone ha hp) (smul_mem_intervalSOSCone hb hq)

/-- Multiplying a polynomial in `intervalSOSCone a b d` by a polynomial satisfying
`IsUniBoundedSOS k s` lands in `intervalSOSCone a b (d + 2 * k)`. -/
theorem mul_mem_intervalSOSCone_of_isUniBoundedSOS {a b : ℝ} {d k : ℕ} {s p : ℝ[X]}
    (hs : IsUniBoundedSOS k s) (hp : p ∈ intervalSOSCone a b d) :
    s * p ∈ intervalSOSCone a b (d + 2 * k) := by
  rcases nat_parity_cases d with rfl | ⟨m, rfl⟩ | ⟨j, rfl⟩
  · have hp0 : IsUniBoundedSOS 0 p := (mem_intervalSOSCone_zero_iff a b p).mp hp
    have hsp : IsUniBoundedSOS k (s * p) := by simpa using hs.mul hp0
    rcases k with _ | r
    · simpa using hsp
    · rw [zero_add, mem_intervalSOSCone_two_mul_succ_iff]
      exact ⟨s * p, 0, hsp, .zero _, by ring⟩
  · rcases (mem_intervalSOSCone_two_mul_succ_iff a b m p).mp hp with ⟨s₀, s₁, hs₀, hs₁, rfl⟩
    rw [show 2 * (m + 1) + 2 * k = 2 * (k + m + 1) by ring,
      mem_intervalSOSCone_two_mul_succ_iff]
    exact ⟨s * s₀, s * s₁, by simpa [add_assoc] using hs.mul hs₀, hs.mul hs₁, by ring⟩
  · rcases (mem_intervalSOSCone_two_mul_add_one_iff a b j p).mp hp with ⟨s₀, s₁, hs₀, hs₁, rfl⟩
    rw [show 2 * j + 1 + 2 * k = 2 * (k + j) + 1 by ring,
      mem_intervalSOSCone_two_mul_add_one_iff]
    exact ⟨s * s₀, s * s₁, hs.mul hs₀, hs.mul hs₁, by ring⟩

/-- Multiplying a polynomial in `intervalSOSCone a b d` by $X - a$ lands in
`intervalSOSCone a b (d + 1)`. -/
theorem X_sub_C_mul_mem_intervalSOSCone {a b : ℝ} {d : ℕ} {p : ℝ[X]}
    (hp : p ∈ intervalSOSCone a b d) : (X - C a) * p ∈ intervalSOSCone a b (d + 1) := by
  have hsq : IsUniBoundedSOS 1 ((X - C a) ^ 2) := IsUniBoundedSOS.sq (natDegree_X_sub_C_le a)
  rcases nat_parity_cases d with rfl | ⟨m, rfl⟩ | ⟨k, rfl⟩
  · rw [show 0 + 1 = 2 * 0 + 1 by norm_num, mem_intervalSOSCone_two_mul_add_one_iff]
    exact ⟨p, 0, (mem_intervalSOSCone_zero_iff a b p).mp hp, .zero _, by ring⟩
  · rcases (mem_intervalSOSCone_two_mul_succ_iff a b m p).mp hp with ⟨s₀, s₁, hs₀, hs₁, rfl⟩
    rw [mem_intervalSOSCone_two_mul_add_one_iff]
    exact ⟨s₀, (X - C a) ^ 2 * s₁, hs₀, by simpa [add_comm] using hsq.mul hs₁, by ring⟩
  · rcases (mem_intervalSOSCone_two_mul_add_one_iff a b k p).mp hp with ⟨s₀, s₁, hs₀, hs₁, rfl⟩
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, mem_intervalSOSCone_two_mul_succ_iff]
    exact ⟨(X - C a) ^ 2 * s₀, s₁, by simpa [add_comm] using hsq.mul hs₀, hs₁, by ring⟩

/-- Multiplying a polynomial in `intervalSOSCone a b d` by $b - X$ lands in
`intervalSOSCone a b (d + 1)`. -/
theorem C_sub_X_mul_mem_intervalSOSCone {a b : ℝ} {d : ℕ} {p : ℝ[X]}
    (hp : p ∈ intervalSOSCone a b d) : (C b - X) * p ∈ intervalSOSCone a b (d + 1) := by
  have hsq : IsUniBoundedSOS 1 ((C b - X) ^ 2) := IsUniBoundedSOS.sq (natDegree_C_sub_X_le b)
  rcases nat_parity_cases d with rfl | ⟨m, rfl⟩ | ⟨k, rfl⟩
  · rw [show 0 + 1 = 2 * 0 + 1 by norm_num, mem_intervalSOSCone_two_mul_add_one_iff]
    exact ⟨0, p, .zero _, (mem_intervalSOSCone_zero_iff a b p).mp hp, by ring⟩
  · rcases (mem_intervalSOSCone_two_mul_succ_iff a b m p).mp hp with ⟨s₀, s₁, hs₀, hs₁, rfl⟩
    rw [mem_intervalSOSCone_two_mul_add_one_iff]
    exact ⟨(C b - X) ^ 2 * s₁, s₀, by simpa [add_comm] using hsq.mul hs₁, hs₀, by ring⟩
  · rcases (mem_intervalSOSCone_two_mul_add_one_iff a b k p).mp hp with ⟨s₀, s₁, hs₀, hs₁, rfl⟩
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, mem_intervalSOSCone_two_mul_succ_iff]
    exact ⟨(C b - X) ^ 2 * s₁, s₀, by simpa [add_comm] using hsq.mul hs₁, hs₀, by ring⟩

private lemma linear_comb_mul_mem_intervalSOSCone {a b c₁ c₂ : ℝ} {d : ℕ} {p : ℝ[X]}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hp : p ∈ intervalSOSCone a b d) :
    (C c₁ * (X - C a) + C c₂ * (C b - X)) * p ∈ intervalSOSCone a b (d + 1) := by
  have hEq : (C c₁ * (X - C a) + C c₂ * (C b - X)) * p =
      c₁ • ((X - C a) * p) + c₂ • ((C b - X) * p) := by
    simp only [smul_eq_C_mul]; ring
  rw [hEq]
  exact add_mem_intervalSOSCone
    (smul_mem_intervalSOSCone hc₁ (X_sub_C_mul_mem_intervalSOSCone hp))
    (smul_mem_intervalSOSCone hc₂ (C_sub_X_mul_mem_intervalSOSCone hp))

/-- For $a < b$, the Markov–Lukács interval SOS cones are nested monotonically in the degree
bound: `intervalSOSCone a b d₁ ⊆ intervalSOSCone a b d₂` whenever $d_1 \le d_2$. -/
theorem intervalSOSCone_mono {a b : ℝ} (hab : a < b) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    intervalSOSCone a b d₁ ⊆ intervalSOSCone a b d₂ := by
  induction hd with
  | refl => exact Set.Subset.rfl
  | step _ ih =>
    intro p hp
    have hp' := ih hp
    have hba : 0 < b - a := sub_pos.mpr hab
    have hinv : 0 ≤ (b - a)⁻¹ := inv_nonneg.mpr hba.le
    have h1 : (C (b - a)⁻¹ * (X - C a) + C (b - a)⁻¹ * (C b - X)) * p = p := by
      have hcomb : C (b - a)⁻¹ * (X - C a) + C (b - a)⁻¹ * (C b - X) = 1 := by
        calc
          C (b - a)⁻¹ * (X - C a) + C (b - a)⁻¹ * (C b - X)
              = C (b - a)⁻¹ * C (b - a) := by simp only [map_sub]; ring
          _ = C ((b - a)⁻¹ * (b - a)) := by rw [← C.map_mul]
          _ = 1 := by rw [inv_mul_cancel₀ hba.ne', map_one]
      rw [hcomb, one_mul]
    exact h1 ▸ linear_comb_mul_mem_intervalSOSCone hinv hinv hp'

end IntervalSOSCone

section MarkovLukacsTheorem

private lemma eval_nonneg_of_eval_nonneg_Ioo_left {q : ℝ[X]} {x y : ℝ} (hxy : x < y)
    (hq : ∀ t ∈ Set.Ioo x y, 0 ≤ q.eval t) : 0 ≤ q.eval x := by
  have htend : Filter.Tendsto (fun n : ℕ ↦ x + (y - x) * (1 / ((n : ℝ) + 2)))
      Filter.atTop (nhds (x + (y - x) * 0)) := by
    refine tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Filter.Tendsto (fun n : ℕ ↦ n + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_add_atTop_nat 1
    convert h1.comp h2 using 1
    ext n
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    ring
  rw [mul_zero, add_zero] at htend
  refine ge_of_tendsto (q.continuous.continuousAt.tendsto.comp htend)
    (Filter.Eventually.of_forall fun n ↦ hq _ ⟨?_, ?_⟩)
  · have hsub : 0 < y - x := sub_pos.mpr hxy
    have hpos : (0 : ℝ) < (y - x) * (1 / ((n : ℝ) + 2)) := by positivity
    linarith
  · have hlt1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hmul : (y - x) * (1 / ((n : ℝ) + 2)) < y - x := by
      simpa using mul_lt_mul_of_pos_left hlt1 (sub_pos.mpr hxy)
    linarith

private lemma eval_nonneg_of_eval_nonneg_Ioo_right {q : ℝ[X]} {x y : ℝ} (hxy : x < y)
    (hq : ∀ t ∈ Set.Ioo x y, 0 ≤ q.eval t) : 0 ≤ q.eval y := by
  have hneg : ∀ t ∈ Set.Ioo (-y) (-x), 0 ≤ (q.comp (-X)).eval t := fun t ht ↦ by
    rw [eval_comp, eval_neg, eval_X]
    exact hq (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa [eval_comp] using eval_nonneg_of_eval_nonneg_Ioo_left (neg_lt_neg hxy) hneg

private lemma eval_nonneg_Icc_of_Ioo {q : ℝ[X]} {a b : ℝ} (hab : a < b)
    (hq : ∀ x ∈ Set.Ioo a b, 0 ≤ q.eval x) : ∀ x ∈ Set.Icc a b, 0 ≤ q.eval x := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · exact eval_nonneg_of_eval_nonneg_Ioo_left hab hq
  · rcases eq_or_lt_of_le hx.2 with rfl | hxb
    · exact eval_nonneg_of_eval_nonneg_Ioo_right hab hq
    · exact hq x ⟨hax, hxb⟩

private lemma eval_nonneg_all_of_no_root {p : ℝ[X]} {a : ℝ} (ha : 0 ≤ p.eval a)
    (hno : ∀ r : ℝ, ¬ p.IsRoot r) (x : ℝ) : 0 ≤ p.eval x := by
  have ha_pos : 0 < p.eval a := lt_of_le_of_ne ha (Ne.symm (hno a))
  by_contra hneg
  push Not at hneg
  rcases le_total a x with hax | hxa
  · obtain ⟨r, _, hr⟩ :=
      intermediate_value_Icc' hax p.continuous.continuousOn ⟨hneg.le, ha_pos.le⟩
    exact hno r hr
  · obtain ⟨r, _, hr⟩ :=
      intermediate_value_Icc hxa p.continuous.continuousOn ⟨hneg.le, ha_pos.le⟩
    exact hno r hr

private lemma isRoot_quot_of_interior_root {a b r : ℝ} {p q : ℝ[X]}
    (har : a < r) (hrb : r < b) (hfac : p = (X - C r) * q)
    (hp : ∀ x ∈ Set.Icc a b, 0 ≤ p.eval x) : q.IsRoot r := by
  rw [IsRoot.def]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨δ, hδ_pos, hball⟩ :=
      Metric.isOpen_iff.mp (isOpen_lt q.continuous continuous_const) r hlt
    let ε : ℝ := min (δ / 2) ((b - r) / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hrb))
    have hmem_ball : r + ε ∈ Metric.ball r δ := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    have hmem_Icc : r + ε ∈ Set.Icc a b :=
      ⟨by linarith, by linarith [min_le_right (δ / 2) ((b - r) / 2)]⟩
    have hP := hp (r + ε) hmem_Icc
    rw [hfac, eval_mul, eval_sub, eval_X, eval_C, add_sub_cancel_left] at hP
    linarith [mul_neg_of_pos_of_neg hε_pos (hball hmem_ball)]
  · obtain ⟨δ, hδ_pos, hball⟩ :=
      Metric.isOpen_iff.mp (isOpen_lt continuous_const q.continuous) r hgt
    let ε : ℝ := min (δ / 2) ((r - a) / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr har))
    have hmem_ball : r - ε ∈ Metric.ball r δ := by
      rw [Metric.mem_ball, Real.dist_eq, show r - ε - r = -ε by ring, abs_neg,
        abs_of_pos hε_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    have hmem_Icc : r - ε ∈ Set.Icc a b :=
      ⟨by linarith [min_le_right (δ / 2) ((r - a) / 2)], by linarith⟩
    have hP := hp (r - ε) hmem_Icc
    rw [hfac, eval_mul, eval_sub, eval_X, eval_C, show r - ε - r = -ε by ring] at hP
    linarith [mul_neg_of_neg_of_pos (neg_lt_zero.mpr hε_pos) (hball hmem_ball)]

private lemma X_sub_C_eq_linear_comb {a b : ℝ} (hba : b - a ≠ 0) (r : ℝ) :
    X - C r = C ((b - r) / (b - a)) * (X - C a) + C ((a - r) / (b - a)) * (C b - X) := by
  have h1 : (b - r) / (b - a) - (a - r) / (b - a) = 1 := by field_simp [hba]; ring
  have h0 : (a - r) / (b - a) * b - (b - r) / (b - a) * a = -r := by field_simp [hba]; ring
  calc
    X - C r = C ((b - r) / (b - a) - (a - r) / (b - a)) * X +
        C ((a - r) / (b - a) * b - (b - r) / (b - a) * a) := by
      rw [h1, h0, map_one, one_mul, map_neg, sub_eq_add_neg]
    _ = C ((b - r) / (b - a)) * (X - C a) + C ((a - r) / (b - a)) * (C b - X) := by
      simp only [map_sub, map_mul]; ring

private lemma exists_sq_factor_of_interior_root {a b r : ℝ} {p q : ℝ[X]}
    (har : a < r) (hrb : r < b) (hq0 : q ≠ 0) (hfac : p = (X - C r) * q)
    (hp : ∀ x ∈ Set.Icc a b, 0 ≤ p.eval x) :
    ∃ q₂ : ℝ[X], p = (X - C r) ^ 2 * q₂ ∧ q₂.natDegree + 1 = q.natDegree ∧
      ∀ x ∈ Set.Icc a b, 0 ≤ q₂.eval x := by
  obtain ⟨q₂, hq₂⟩ := dvd_iff_isRoot.mpr (isRoot_quot_of_interior_root har hrb hfac hp)
  have hq₂0 : q₂ ≠ 0 := fun h0 ↦ hq0 (by simp [hq₂, h0])
  have hdeg : q₂.natDegree + 1 = q.natDegree := by
    have hmul := natDegree_mul (X_sub_C_ne_zero r) hq₂0
    rw [← hq₂, natDegree_X_sub_C, add_comm] at hmul; exact hmul.symm
  have hp_fac : p = (X - C r) ^ 2 * q₂ := by rw [hfac, hq₂]; ring
  have hq₂_ne : ∀ x ∈ Set.Icc a b, x ≠ r → 0 ≤ q₂.eval x := fun x hx hxr ↦ by
    have hpx := hp x hx
    rw [hp_fac, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hpx
    exact nonneg_of_mul_nonneg_right hpx (sq_pos_of_ne_zero (sub_ne_zero.mpr hxr))
  refine ⟨q₂, hp_fac, hdeg, fun x hx ↦ ?_⟩
  rcases eq_or_ne x r with rfl | hxr
  · exact eval_nonneg_of_eval_nonneg_Ioo_left hrb fun t ht ↦
      hq₂_ne t ⟨by linarith [ht.1], ht.2.le⟩ (ne_of_gt ht.1)
  · exact hq₂_ne x hx hxr

private lemma mem_intervalSOSCone_natDegree_of_eval_nonneg {a b : ℝ} (hab : a < b) :
    ∀ (n : ℕ) (p : ℝ[X]), p.natDegree = n → (∀ x ∈ Set.Icc a b, 0 ≤ p.eval x) →
      p ∈ intervalSOSCone a b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hn hp
    by_cases hp0 : p = 0
    · simp [hp0]
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hn
      have hc : 0 ≤ p.coeff 0 := by have ha := hp a ⟨le_rfl, hab.le⟩; rwa [hC, eval_C] at ha
      rw [mem_intervalSOSCone_zero_iff]
      exact hC ▸ IsUniBoundedSOS.const_of_nonneg 0 hc
    by_cases hroot : ∃ r : ℝ, p.IsRoot r
    · rcases hroot with ⟨r, hr⟩
      obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hr
      have hq0 : q ≠ 0 := fun h0 ↦ hp0 (by simp [hq, h0])
      have hq_deg : q.natDegree + 1 = n := by
        have hmul := natDegree_mul (X_sub_C_ne_zero r) hq0
        rw [← hq, hn, natDegree_X_sub_C, add_comm] at hmul; exact hmul.symm
      have hba : 0 < b - a := sub_pos.mpr hab
      rcases lt_trichotomy r a with hra | hea | har
      · have hq_mem := ih q.natDegree (by omega) q rfl fun x hx ↦ by
          have hpx := hp x hx; rw [hq, eval_mul, eval_sub, eval_X, eval_C] at hpx
          exact nonneg_of_mul_nonneg_right hpx (by linarith [hx.1])
        rw [← hq_deg, hq, X_sub_C_eq_linear_comb hba.ne' r]
        exact linear_comb_mul_mem_intervalSOSCone
          (div_nonneg (by linarith) hba.le) (div_nonneg (by linarith) hba.le) hq_mem
      · rw [hea] at hq
        have hq_mem := ih q.natDegree (by omega) q rfl <| eval_nonneg_Icc_of_Ioo hab fun x hx ↦ by
          have hpx := hp x ⟨hx.1.le, hx.2.le⟩; rw [hq, eval_mul, eval_sub, eval_X, eval_C] at hpx
          exact nonneg_of_mul_nonneg_right hpx (sub_pos.mpr hx.1)
        rw [← hq_deg, hq]; exact X_sub_C_mul_mem_intervalSOSCone hq_mem
      · rcases lt_trichotomy r b with hrb | heb | hbr
        · obtain ⟨q₂, hp_fac, hq₂_deg, hq₂_nn⟩ :=
            exists_sq_factor_of_interior_root har hrb hq0 hq hp
          have hq₂_mem := ih q₂.natDegree (by omega) q₂ rfl hq₂_nn
          have hsq : IsUniBoundedSOS 1 ((X - C r) ^ 2) :=
            IsUniBoundedSOS.sq (natDegree_X_sub_C_le r)
          rw [show n = q₂.natDegree + 2 * 1 by omega, hp_fac]
          exact mul_mem_intervalSOSCone_of_isUniBoundedSOS hsq hq₂_mem
        · rw [heb] at hq
          have hp_fac : p = (C b - X) * (-q) := by rw [hq]; ring
          have hnq_deg : (-q).natDegree + 1 = n := by rwa [natDegree_neg]
          have hnq_mem := ih (-q).natDegree (by omega) (-q) rfl <|
            eval_nonneg_Icc_of_Ioo hab fun x hx ↦ by
              have hpx := hp x ⟨hx.1.le, hx.2.le⟩
              rw [hp_fac, eval_mul, eval_sub, eval_C, eval_X] at hpx
              exact nonneg_of_mul_nonneg_right hpx (sub_pos.mpr hx.2)
          rw [← hnq_deg, hp_fac]; exact C_sub_X_mul_mem_intervalSOSCone hnq_mem
        · have hp_fac : p = (C r - X) * (-q) := by rw [hq]; ring
          have hnq_deg : (-q).natDegree + 1 = n := by rwa [natDegree_neg]
          have hnq_mem := ih (-q).natDegree (by omega) (-q) rfl fun x hx ↦ by
            have hpx := hp x hx; rw [hp_fac, eval_mul, eval_sub, eval_C, eval_X] at hpx
            exact nonneg_of_mul_nonneg_right hpx (by linarith [hx.2])
          have hlin : C r - X = C ((r - b) / (b - a)) * (X - C a) +
              C ((r - a) / (b - a)) * (C b - X) := by
            have := congrArg Neg.neg (X_sub_C_eq_linear_comb hba.ne' r)
            have hneg1 : -((b - r) / (b - a)) = (r - b) / (b - a) := by ring
            have hneg2 : -((a - r) / (b - a)) = (r - a) / (b - a) := by ring
            calc
              C r - X = -(X - C r) := by ring
              _ = -(C ((b - r) / (b - a)) * (X - C a) +
                    C ((a - r) / (b - a)) * (C b - X)) := this
              _ = C (-((b - r) / (b - a))) * (X - C a) +
                    C (-((a - r) / (b - a))) * (C b - X) := by simp only [map_neg]; ring
              _ = C ((r - b) / (b - a)) * (X - C a) +
                    C ((r - a) / (b - a)) * (C b - X) := by rw [hneg1, hneg2]
          rw [← hnq_deg, hp_fac, hlin]
          exact linear_comb_mul_mem_intervalSOSCone
            (div_nonneg (by linarith) hba.le) (div_nonneg (by linarith) hba.le) hnq_mem
    · push Not at hroot
      have hp_all : ∀ x : ℝ, 0 ≤ p.eval x :=
        eval_nonneg_all_of_no_root (hp a ⟨le_rfl, hab.le⟩) hroot
      obtain ⟨u, v, rfl⟩ := Polynomial.exists_sq_add_sq_iff_eval_nonneg.mpr hp_all
      have hdeg : n = 2 * max u.natDegree v.natDegree := by rw [← hn, natDegree_sq_add_sq u v]
      obtain ⟨m, hm⟩ : ∃ m : ℕ, max u.natDegree v.natDegree = m + 1 :=
        Nat.exists_eq_succ_of_ne_zero (by omega)
      rw [show n = 2 * (m + 1) by rw [hdeg, hm], mem_intervalSOSCone_two_mul_succ_iff]
      refine ⟨u ^ 2 + v ^ 2, 0, ?_, .zero _, by ring⟩
      exact isUniBoundedSOS_iff_exists_sq_add_sq.mpr
        ⟨u, v, hm ▸ le_max_left _ _, hm ▸ le_max_right _ _, rfl⟩

/-- **Degree-bounded Markov–Lukács theorem**: for $a < b$, $d \in \mathbb{N}$, and
$p \in \mathbb{R}[X]$, membership $p \in \mathrm{intervalSOSCone}\,a\,b\,d$ is equivalent to
$\deg p \le d$ and $p(x) \ge 0$ for all $x \in [a, b]$. -/
theorem mem_intervalSOSCone_iff {a b : ℝ} (hab : a < b) {d : ℕ} {p : ℝ[X]} :
    p ∈ intervalSOSCone a b d ↔ p.natDegree ≤ d ∧ ∀ x ∈ Set.Icc a b, 0 ≤ p.eval x :=
  ⟨fun hp ↦ ⟨natDegree_le_of_mem_intervalSOSCone hp,
      fun _ hx ↦ eval_nonneg_of_mem_intervalSOSCone hp hx⟩,
    fun ⟨hd, hp⟩ ↦ intervalSOSCone_mono hab hd
      (mem_intervalSOSCone_natDegree_of_eval_nonneg hab p.natDegree p rfl hp)⟩

/-- Equivalent characterizations of membership in `intervalSOSCone a b d` for $a < b$:
cone membership, degree-bounded nonnegativity on $[a, b]$, degree-bounded nonnegativity on
$(a, b)$, and degree-bounded nonnegativity under the affine parameterization of $[0, 1]$. -/
theorem mem_intervalSOSCone_tfae {a b : ℝ} (hab : a < b) (d : ℕ) (p : ℝ[X]) :
    List.TFAE
      [ p ∈ intervalSOSCone a b d,
        p.natDegree ≤ d ∧ ∀ x ∈ Set.Icc a b, 0 ≤ p.eval x,
        p.natDegree ≤ d ∧ ∀ x ∈ Set.Ioo a b, 0 ≤ p.eval x,
        p.natDegree ≤ d ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p.eval (a + t * (b - a)) ] := by
  tfae_have 1 ↔ 2 := mem_intervalSOSCone_iff hab
  tfae_have 2 → 3 := fun ⟨hd, hp⟩ ↦ ⟨hd, fun x hx ↦ hp x ⟨hx.1.le, hx.2.le⟩⟩
  tfae_have 3 → 2 := fun ⟨hd, hp⟩ ↦ ⟨hd, eval_nonneg_Icc_of_Ioo hab hp⟩
  tfae_have 2 → 4 := fun ⟨hd, hp⟩ ↦ ⟨hd, fun t ht ↦ by
    have hba : 0 < b - a := sub_pos.mpr hab
    refine hp (a + t * (b - a)) ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩⟩
  tfae_have 4 → 2 := fun ⟨hd, hp⟩ ↦ ⟨hd, fun x hx ↦ by
    have hba : 0 < b - a := sub_pos.mpr hab
    have ht : (x - a) / (b - a) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hx.1) hba.le,
        (div_le_one hba).mpr (sub_le_sub_right hx.2 a)⟩
    have heq : a + (x - a) / (b - a) * (b - a) = x := by
      rw [div_mul_cancel₀ _ hba.ne']; ring
    simpa [heq] using hp ((x - a) / (b - a)) ht⟩
  tfae_finish

/-- **Even-degree four-squares Markov–Lukács theorem**: for $a < b$ and $m \in \mathbb{N}$, a
polynomial $p \in \mathbb{R}[X]$ satisfies $\deg p \le 2(m + 1)$ and $p \ge 0$ on $[a, b]$ if and
only if $p = (u_0^2 + v_0^2) + (X - a)(b - X)(u_1^2 + v_1^2)$ with $\deg u_0, \deg v_0 \le m + 1$
and $\deg u_1, \deg v_1 \le m$. -/
theorem exists_even_four_sq_interval_iff {a b : ℝ} (hab : a < b) {m : ℕ} {p : ℝ[X]} :
    (p.natDegree ≤ 2 * (m + 1) ∧ ∀ x ∈ Set.Icc a b, 0 ≤ p.eval x) ↔
      ∃ u₀ v₀ u₁ v₁ : ℝ[X],
        u₀.natDegree ≤ m + 1 ∧ v₀.natDegree ≤ m + 1 ∧
        u₁.natDegree ≤ m ∧ v₁.natDegree ≤ m ∧
        p = (u₀ ^ 2 + v₀ ^ 2) + (X - C a) * (C b - X) * (u₁ ^ 2 + v₁ ^ 2) := by
  rw [← mem_intervalSOSCone_iff hab, mem_intervalSOSCone_two_mul_succ_iff]
  constructor
  · rintro ⟨s₀, s₁, hs₀, hs₁, rfl⟩
    obtain ⟨u₀, v₀, hu₀, hv₀, rfl⟩ := isUniBoundedSOS_iff_exists_sq_add_sq.mp hs₀
    obtain ⟨u₁, v₁, hu₁, hv₁, rfl⟩ := isUniBoundedSOS_iff_exists_sq_add_sq.mp hs₁
    exact ⟨u₀, v₀, u₁, v₁, hu₀, hv₀, hu₁, hv₁, rfl⟩
  · rintro ⟨u₀, v₀, u₁, v₁, hu₀, hv₀, hu₁, hv₁, rfl⟩
    exact ⟨u₀ ^ 2 + v₀ ^ 2, u₁ ^ 2 + v₁ ^ 2,
      isUniBoundedSOS_iff_exists_sq_add_sq.mpr ⟨u₀, v₀, hu₀, hv₀, rfl⟩,
      isUniBoundedSOS_iff_exists_sq_add_sq.mpr ⟨u₁, v₁, hu₁, hv₁, rfl⟩, rfl⟩

/-- **Odd-degree four-squares Markov–Lukács theorem**: for $a < b$ and $k \in \mathbb{N}$, a
polynomial $p \in \mathbb{R}[X]$ satisfies $\deg p \le 2k + 1$ and $p \ge 0$ on $[a, b]$ if and
only if $p = (X - a)(u_0^2 + v_0^2) + (b - X)(u_1^2 + v_1^2)$ with
$\deg u_0, \deg v_0, \deg u_1, \deg v_1 \le k$. -/
theorem exists_odd_four_sq_interval_iff {a b : ℝ} (hab : a < b) {k : ℕ} {p : ℝ[X]} :
    (p.natDegree ≤ 2 * k + 1 ∧ ∀ x ∈ Set.Icc a b, 0 ≤ p.eval x) ↔
      ∃ u₀ v₀ u₁ v₁ : ℝ[X],
        u₀.natDegree ≤ k ∧ v₀.natDegree ≤ k ∧
        u₁.natDegree ≤ k ∧ v₁.natDegree ≤ k ∧
        p = (X - C a) * (u₀ ^ 2 + v₀ ^ 2) + (C b - X) * (u₁ ^ 2 + v₁ ^ 2) := by
  rw [← mem_intervalSOSCone_iff hab, mem_intervalSOSCone_two_mul_add_one_iff]
  constructor
  · rintro ⟨s₀, s₁, hs₀, hs₁, rfl⟩
    obtain ⟨u₀, v₀, hu₀, hv₀, rfl⟩ := isUniBoundedSOS_iff_exists_sq_add_sq.mp hs₀
    obtain ⟨u₁, v₁, hu₁, hv₁, rfl⟩ := isUniBoundedSOS_iff_exists_sq_add_sq.mp hs₁
    exact ⟨u₀, v₀, u₁, v₁, hu₀, hv₀, hu₁, hv₁, rfl⟩
  · rintro ⟨u₀, v₀, u₁, v₁, hu₀, hv₀, hu₁, hv₁, rfl⟩
    exact ⟨u₀ ^ 2 + v₀ ^ 2, u₁ ^ 2 + v₁ ^ 2,
      isUniBoundedSOS_iff_exists_sq_add_sq.mpr ⟨u₀, v₀, hu₀, hv₀, rfl⟩,
      isUniBoundedSOS_iff_exists_sq_add_sq.mpr ⟨u₁, v₁, hu₁, hv₁, rfl⟩, rfl⟩

/-- For $a < b$, multiplying a polynomial in `intervalSOSCone a b d₁` by a polynomial in
`intervalSOSCone a b d₂` lands in `intervalSOSCone a b (d₁ + d₂)`. -/
theorem mul_mem_intervalSOSCone {a b : ℝ} (hab : a < b) {d₁ d₂ : ℕ} {p q : ℝ[X]}
    (hp : p ∈ intervalSOSCone a b d₁) (hq : q ∈ intervalSOSCone a b d₂) :
    p * q ∈ intervalSOSCone a b (d₁ + d₂) := by
  rw [mem_intervalSOSCone_iff hab] at hp hq ⊢
  refine ⟨natDegree_mul_le.trans (add_le_add hp.1 hq.1), fun x hx ↦ ?_⟩
  rw [eval_mul]
  exact mul_nonneg (hp.2 x hx) (hq.2 x hx)

/-- **Unbounded Markov–Lukács / Putinar representation on $[a, b]$**: for $a < b$, a polynomial
$p \in \mathbb{R}[X]$ is nonnegative on $[a, b]$ if and only if $p = s_0 + (X - a)(b - X) s_1$
for globally nonnegative polynomials $s_0, s_1 \in \mathbb{R}[X]$. -/
theorem exists_putinar_decomp_Icc_iff {a b : ℝ} (hab : a < b) {p : ℝ[X]} :
    (∀ x ∈ Set.Icc a b, 0 ≤ p.eval x) ↔
      ∃ s₀ s₁ : ℝ[X], (∀ x : ℝ, 0 ≤ s₀.eval x) ∧ (∀ x : ℝ, 0 ≤ s₁.eval x) ∧
        p = s₀ + (X - C a) * (C b - X) * s₁ := by
  constructor
  · intro hp
    have hmem : p ∈ intervalSOSCone a b (2 * (p.natDegree + 1)) :=
      (mem_intervalSOSCone_iff hab).mpr ⟨by omega, hp⟩
    rcases (mem_intervalSOSCone_two_mul_succ_iff a b p.natDegree p).mp hmem with
      ⟨s₀, s₁, hs₀, hs₁, rfl⟩
    exact ⟨s₀, s₁, hs₀.eval_nonneg, hs₁.eval_nonneg, rfl⟩
  · rintro ⟨s₀, s₁, hs₀, hs₁, rfl⟩ x hx
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C]
    exact add_nonneg (hs₀ x)
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)) (hs₁ x))

end MarkovLukacsTheorem

section SharpnessAndWitnesses

/-- **Sharpness of $a < b$ in the Markov–Lukács theorem (all positive even degrees)**: for every
$a \in \mathbb{R}$ and $m \in \mathbb{N}$, the linear polynomial $X - a$ is nonnegative on
$[a, a] = \{a\}$ with degree $1 \le 2(m + 1)$, yet
$X - a \notin \mathrm{intervalSOSCone}\,a\,a\,(2(m + 1))$. -/
theorem not_mem_intervalSOSCone_self_even (a : ℝ) (m : ℕ) :
    X - C a ∉ intervalSOSCone a a (2 * (m + 1)) := by
  intro hmem
  rcases (mem_intervalSOSCone_two_mul_succ_iff a a m (X - C a)).mp hmem with
    ⟨s₀, s₁, hs₀, _, hEq⟩
  have hcont : Filter.Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * s₁.eval (a - 1 / ((n : ℝ) + 1)))
      Filter.atTop (nhds (0 * s₁.eval (a - 0))) := by
    refine tendsto_one_div_add_atTop_nhds_zero_nat.mul ?_
    exact s₁.continuous.continuousAt.tendsto.comp
      (tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat)
  rw [zero_mul] at hcont
  obtain ⟨n, hn⟩ := (hcont.eventually (gt_mem_nhds zero_lt_one)).exists
  let t : ℝ := 1 / ((n : ℝ) + 1)
  have ht_pos : 0 < t := by positivity
  have hev := congrArg (Polynomial.eval (a - t)) hEq
  simp only [eval_sub, eval_X, eval_C, eval_add, eval_mul] at hev
  have hs₀_val : s₀.eval (a - t) = t * (t * s₁.eval (a - t) - 1) := by linarith
  have hs₀_neg : s₀.eval (a - t) < 0 := by
    rw [hs₀_val]
    exact mul_neg_of_pos_of_neg ht_pos (sub_neg.mpr hn)
  linarith [hs₀.eval_nonneg (a - t)]

/-- **Sharpness counterexample at $a = b$**: for every $a \in \mathbb{R}$,
$X - a \notin \mathrm{intervalSOSCone}\,a\,a\,2$, even though $\deg(X - a) = 1 \le 2$ and
$(X - a)(x) \ge 0$ for all $x \in [a, a]$. -/
theorem not_mem_intervalSOSCone_self (a : ℝ) :
    X - C a ∉ intervalSOSCone a a 2 :=
  not_mem_intervalSOSCone_self_even a 0

/-- Positive even-degree witness: $1 - X^2 \in \mathrm{intervalSOSCone}\,(-1)\,1\,2$. -/
theorem one_sub_X_sq_mem_intervalSOSCone :
    (1 - X ^ 2 : ℝ[X]) ∈ intervalSOSCone (-1) 1 2 := by
  rw [show (2 : ℕ) = 2 * (0 + 1) by norm_num, mem_intervalSOSCone_two_mul_succ_iff]
  exact ⟨0, 1, .zero 1, .one 0, by simp only [map_neg, map_one]; ring⟩

/-- Positive odd-degree witness: $1 - X \in \mathrm{intervalSOSCone}\,(-1)\,1\,1$. -/
theorem one_sub_X_mem_intervalSOSCone :
    (1 - X : ℝ[X]) ∈ intervalSOSCone (-1) 1 1 := by
  rw [show (1 : ℕ) = 2 * 0 + 1 by norm_num, mem_intervalSOSCone_two_mul_add_one_iff]
  exact ⟨0, 1, .zero 0, .one 0, by simp only [map_one]; ring⟩

/-- Negative witness: $-1 \notin \mathrm{intervalSOSCone}\,(-1)\,1\,d$ for any
$d \in \mathbb{N}$. -/
theorem neg_one_not_mem_intervalSOSCone (d : ℕ) :
    (-1 : ℝ[X]) ∉ intervalSOSCone (-1) 1 d := fun h ↦ by
  have := eval_nonneg_of_mem_intervalSOSCone h (x := 0) (by norm_num)
  norm_num at this

/-- Negative odd-degree witness: $X \notin \mathrm{intervalSOSCone}\,(-1)\,1\,1$. -/
theorem X_not_mem_intervalSOSCone :
    (X : ℝ[X]) ∉ intervalSOSCone (-1) 1 1 := fun h ↦ by
  have := eval_nonneg_of_mem_intervalSOSCone h (x := -1) (by norm_num)
  norm_num at this

/-- Non-vacuity witness: for all $a, b \in \mathbb{R}$ and $d \in \mathbb{N}$,
`intervalSOSCone a b d` contains a nonzero polynomial. -/
theorem exists_nontrivial_mem_intervalSOSCone (a b : ℝ) (d : ℕ) :
    ∃ p : ℝ[X], p ≠ 0 ∧ p ∈ intervalSOSCone a b d := by
  rcases nat_parity_cases d with rfl | ⟨m, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨1, one_ne_zero, by simp⟩
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [mem_intervalSOSCone_two_mul_succ_iff]
    exact ⟨1, 0, .one _, .zero _, by ring⟩
  · refine ⟨X - C a, X_sub_C_ne_zero a, ?_⟩
    rw [mem_intervalSOSCone_two_mul_add_one_iff]
    exact ⟨1, 0, .one _, .zero _, by ring⟩

/-- Non-tautology witness: whenever $a \le b$, there exists a polynomial not belonging to
`intervalSOSCone a b d`. -/
theorem exists_not_mem_intervalSOSCone {a b : ℝ} (hab : a ≤ b) (d : ℕ) :
    ∃ p : ℝ[X], p ∉ intervalSOSCone a b d :=
  ⟨-1, fun h ↦ by
    have := eval_nonneg_of_mem_intervalSOSCone h (x := a) ⟨le_rfl, hab⟩
    norm_num at this⟩

end SharpnessAndWitnesses

end Optimization.SumOfSquares
