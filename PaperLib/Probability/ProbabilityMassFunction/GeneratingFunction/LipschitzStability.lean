/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.GeneratingFunction.Multivariate
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import PaperLib.Probability.GeneratingFunction.Subgradient
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Lipschitz Regularity and Total Variation Stability of Multivariate PGFs

This module establishes monomial Lipschitz inequalities on hypercubes $[-\alpha, \alpha]^s$,
uniform Lipschitz bounds on interior cubes $[-\alpha, \alpha]^\iota$ ($\alpha \in [0, 1)$) and
first-moment Lipschitz bounds on $[-1, 1]^\iota$ for `ProbabilityTheory.multivariatePGF`, Jordan
total variation stability via `MeasureTheory.tvDist` (`MeasureTheory.tvDist_eq_tsum_abs_singleton`),
and combined subset-marginal perturbation bounds on `Set.piecewise x 1`, proved unconditionally
under standard Lean axioms.

## Main results

- `PaperLib.ProbabilityTheory.abs_prod_pow_sub_prod_pow_le_sum_mul_pow`,
  `PaperLib.ProbabilityTheory.abs_prod_pow_sub_prod_pow_le_sum`: monomial Lipschitz bounds on
  $[-\alpha, \alpha]^s$ and $[-1, 1]^s$.
- `PaperLib.ProbabilityTheory.abs_multivariatePGF_sub_le_of_mem_Icc_lt_one`: uniform interior-cube
  Lipschitz bound $|G_p(x) - G_p(y)| \le (1 - \alpha)^{-2} \|x - y\|_\infty$ for
  $\alpha \in [0, 1)$.
- `PaperLib.ProbabilityTheory.abs_multivariatePGF_sub_le_sum_moment_mul_abs`,
  `PaperLib.ProbabilityTheory.abs_multivariatePGF_sub_le_sup_mul_sum_moment`: coordinatewise and
  supremum-norm first-moment Lipschitz bounds on $[-1, 1]^\iota$.
- `PaperLib.ProbabilityTheory.tsum_abs_pmf_sub_eq_tvDist`,
  `PaperLib.ProbabilityTheory.abs_multivariatePGF_sub_multivariatePGF_le_tsum_abs`,
  `PaperLib.ProbabilityTheory.abs_multivariatePGF_sub_multivariatePGF_le_tvDist`: $\ell^1$
  point-mass identification with `MeasureTheory.tvDist` and total variation stability of
  `ProbabilityTheory.multivariatePGF` on $[-1, 1]^\iota$.
- `PaperLib.ProbabilityTheory.abs_multivariatePGF_piecewise_one_sub_le_tvDist_add_lt_one`,
  `PaperLib.ProbabilityTheory.abs_multivariatePGF_piecewise_one_sub_le_tvDist_add_moment`:
  subset-marginal joint perturbation bounds combining Jordan total variation distance with
  interior-cube or first-moment Lipschitz bounds.

## References

* [V. I. Bogachev, *Measure Theory. Vol. I, II*][bogachev2007] (2007), Springer-Verlag, Berlin,
  Vol. I, Chapter 3, doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), 3rd ed.,
  Probability Theory and Stochastic Modelling 99, Springer Nature Switzerland, Chapters 1, 4, and
  5, doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.

## Tags

probability generating function, multivariate PGF, Lipschitz regularity, total variation, stability
-/

public section

open MeasureTheory

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

section MonomialLipschitz

variable {ι : Type*}

private lemma abs_pow_sub_pow_le {a b α : ℝ} (hα0 : 0 ≤ α)
    (ha : |a| ≤ α) (hb : |b| ≤ α) (n : ℕ) :
    |a ^ n - b ^ n| ≤ (n : ℝ) * |a - b| * α ^ (n - 1) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [pow_zero, sub_self, abs_zero, CharP.cast_eq_zero, zero_mul, le_refl]
  · have hgeom := geom_sum₂_mul a b n
    have hsum_abs : |∑ m ∈ Finset.range n, a ^ m * b ^ (n - 1 - m)| ≤
        (n : ℝ) * α ^ (n - 1) := by
      calc |∑ m ∈ Finset.range n, a ^ m * b ^ (n - 1 - m)|
          ≤ ∑ m ∈ Finset.range n, |a ^ m * b ^ (n - 1 - m)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ Finset.range n, α ^ (n - 1) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            rw [abs_mul, abs_pow, abs_pow]
            have hm_lt : m < n := Finset.mem_range.mp hm
            have h1 : |a| ^ m * |b| ^ (n - 1 - m) ≤ α ^ m * α ^ (n - 1 - m) :=
              mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha _)
                (pow_le_pow_left₀ (abs_nonneg _) hb _)
                (pow_nonneg (abs_nonneg _) _) (pow_nonneg hα0 _)
            have hexp : m + (n - 1 - m) = n - 1 := by omega
            rwa [← pow_add, hexp] at h1
        _ = (n : ℝ) * α ^ (n - 1) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← hgeom, abs_mul]
    calc |∑ m ∈ Finset.range n, a ^ m * b ^ (n - 1 - m)| * |a - b|
        ≤ ((n : ℝ) * α ^ (n - 1)) * |a - b| :=
          mul_le_mul_of_nonneg_right hsum_abs (abs_nonneg _)
      _ = (n : ℝ) * |a - b| * α ^ (n - 1) := by ring

private lemma abs_prod_pow_le_pow_sum (s : Finset ι) {y : ι → ℝ} {α : ℝ}
    (hy : ∀ i ∈ s, |y i| ≤ α) (k : ι → ℕ) :
    |∏ i ∈ s, y i ^ k i| ≤ α ^ (∑ i ∈ s, k i) := by
  rw [Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i hi ↦ ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hy i hi) _

/-- Monomial Lipschitz bound on $[-\alpha, \alpha]^s$ for a finite subset $s \subseteq \iota$:
if $\alpha \ge 0$ and $|x_i|, |y_i| \le \alpha$ for all $i \in s$, then
$\bigl|\prod_{i \in s} x_i^{k_i} - \prod_{i \in s} y_i^{k_i}\bigr| \le
\bigl(\sum_{i \in s} k_i |x_i - y_i|\bigr)\, \alpha^{(\sum_{i \in s} k_i) - 1}$ (using truncating
natural-number subtraction). -/
theorem abs_prod_pow_sub_prod_pow_le_sum_mul_pow (s : Finset ι)
    {x y : ι → ℝ} {α : ℝ} (hα0 : 0 ≤ α)
    (hx : ∀ i ∈ s, |x i| ≤ α) (hy : ∀ i ∈ s, |y i| ≤ α) (k : ι → ℕ) :
    |∏ i ∈ s, x i ^ k i - ∏ i ∈ s, y i ^ k i| ≤
      (∑ i ∈ s, (k i : ℝ) * |x i - y i|) * α ^ ((∑ i ∈ s, k i) - 1) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, sub_self, abs_zero, Finset.sum_empty, zero_mul, le_refl]
  | insert a s ha ih =>
    have hx_a : |x a| ≤ α := hx a (Finset.mem_insert_self a s)
    have hy_a : |y a| ≤ α := hy a (Finset.mem_insert_self a s)
    have hx_s : ∀ i ∈ s, |x i| ≤ α := fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)
    have hy_s : ∀ i ∈ s, |y i| ≤ α := fun i hi ↦ hy i (Finset.mem_insert_of_mem hi)
    have ihs := ih hx_s hy_s
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    -- Step 1: isolate head coordinate difference and tail product bound
    have hpow_diff : |x a ^ k a - y a ^ k a| ≤ (k a : ℝ) * |x a - y a| * α ^ (k a - 1) :=
      abs_pow_sub_pow_le hα0 hx_a hy_a (k a)
    have hprod_y : |∏ i ∈ s, y i ^ k i| ≤ α ^ (∑ i ∈ s, k i) :=
      abs_prod_pow_le_pow_sum s hy_s k
    have hpow_x : |x a ^ k a| ≤ α ^ k a := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hx_a _
    have hsplit : x a ^ k a * (∏ i ∈ s, x i ^ k i) - y a ^ k a * (∏ i ∈ s, y i ^ k i) =
        x a ^ k a * (∏ i ∈ s, x i ^ k i - ∏ i ∈ s, y i ^ k i) +
          (x a ^ k a - y a ^ k a) * ∏ i ∈ s, y i ^ k i := by ring
    rw [hsplit]
    -- Step 2: bound the inductive tail difference term
    have hterm1 : |x a ^ k a * (∏ i ∈ s, x i ^ k i - ∏ i ∈ s, y i ^ k i)| ≤
        (∑ i ∈ s, (k i : ℝ) * |x i - y i|) * α ^ (k a + ∑ i ∈ s, k i - 1) := by
      rw [abs_mul]
      rcases eq_or_ne (∑ i ∈ s, k i) 0 with hs0 | hsne
      · have hk_zero : ∀ i ∈ s, k i = 0 := fun i hi ↦
          Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi).trans hs0.le)
        have hsum_zero : ∑ i ∈ s, (k i : ℝ) * |x i - y i| = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by simp only [hk_zero i hi, CharP.cast_eq_zero, zero_mul]
        have hprod_eq : (∏ i ∈ s, x i ^ k i) - ∏ i ∈ s, y i ^ k i = 0 := by
          rw [Finset.prod_eq_one fun i hi ↦ by simp only [hk_zero i hi, pow_zero],
            Finset.prod_eq_one fun i hi ↦ by simp only [hk_zero i hi, pow_zero], sub_self]
        rw [hsum_zero, hprod_eq, abs_zero, mul_zero, zero_mul]
      · calc |x a ^ k a| * |∏ i ∈ s, x i ^ k i - ∏ i ∈ s, y i ^ k i|
            ≤ α ^ k a * ((∑ i ∈ s, (k i : ℝ) * |x i - y i|) * α ^ ((∑ i ∈ s, k i) - 1)) :=
              mul_le_mul hpow_x ihs (abs_nonneg _) (pow_nonneg hα0 _)
          _ = (∑ i ∈ s, (k i : ℝ) * |x i - y i|) * (α ^ k a * α ^ ((∑ i ∈ s, k i) - 1)) := by ring
          _ = (∑ i ∈ s, (k i : ℝ) * |x i - y i|) * α ^ (k a + ∑ i ∈ s, k i - 1) := by
              rw [← pow_add]
              congr 2
              omega
    -- Step 3: bound the head coordinate difference term and combine
    have hterm2 : |(x a ^ k a - y a ^ k a) * ∏ i ∈ s, y i ^ k i| ≤
        ((k a : ℝ) * |x a - y a|) * α ^ (k a + ∑ i ∈ s, k i - 1) := by
      rw [abs_mul]
      rcases eq_or_ne (k a) 0 with hka0 | hkane
      · simp only [hka0, pow_zero, sub_self, abs_zero, zero_mul, CharP.cast_eq_zero, le_refl]
      · calc |x a ^ k a - y a ^ k a| * |∏ i ∈ s, y i ^ k i|
            ≤ ((k a : ℝ) * |x a - y a| * α ^ (k a - 1)) * α ^ (∑ i ∈ s, k i) :=
              mul_le_mul hpow_diff hprod_y (abs_nonneg _) (by positivity)
          _ = ((k a : ℝ) * |x a - y a|) * (α ^ (k a - 1) * α ^ (∑ i ∈ s, k i)) := by ring
          _ = ((k a : ℝ) * |x a - y a|) * α ^ (k a + ∑ i ∈ s, k i - 1) := by
              rw [← pow_add]
              congr 2
              omega
    calc |x a ^ k a * (∏ i ∈ s, x i ^ k i - ∏ i ∈ s, y i ^ k i) +
            (x a ^ k a - y a ^ k a) * ∏ i ∈ s, y i ^ k i|
        ≤ |x a ^ k a * (∏ i ∈ s, x i ^ k i - ∏ i ∈ s, y i ^ k i)| +
            |(x a ^ k a - y a ^ k a) * ∏ i ∈ s, y i ^ k i| := abs_add_le _ _
      _ ≤ (∑ i ∈ s, (k i : ℝ) * |x i - y i|) * α ^ (k a + ∑ i ∈ s, k i - 1) +
            ((k a : ℝ) * |x a - y a|) * α ^ (k a + ∑ i ∈ s, k i - 1) := add_le_add hterm1 hterm2
      _ = ((k a : ℝ) * |x a - y a| + ∑ i ∈ s, (k i : ℝ) * |x i - y i|) *
            α ^ (k a + ∑ i ∈ s, k i - 1) := by ring

/-- Monomial Lipschitz bound on $[-1, 1]^s$ for a finite subset $s \subseteq \iota$: if
$|x_i|, |y_i| \le 1$ for all $i \in s$, then
$\bigl|\prod_{i \in s} x_i^{k_i} - \prod_{i \in s} y_i^{k_i}\bigr| \le
\sum_{i \in s} k_i |x_i - y_i|$. -/
theorem abs_prod_pow_sub_prod_pow_le_sum (s : Finset ι)
    {x y : ι → ℝ} (hx : ∀ i ∈ s, |x i| ≤ 1) (hy : ∀ i ∈ s, |y i| ≤ 1) (k : ι → ℕ) :
    |∏ i ∈ s, x i ^ k i - ∏ i ∈ s, y i ^ k i| ≤ ∑ i ∈ s, (k i : ℝ) * |x i - y i| := by
  simpa only [one_pow, mul_one] using abs_prod_pow_sub_prod_pow_le_sum_mul_pow s zero_le_one hx hy k

end MonomialLipschitz

section MultivariatePGFLipschitzAndTV

/-- For discrete probability mass functions `p q : PMF (ι → ℕ)` on a finite index type $\iota$, the
$\ell^1$ point-mass distance $\sum_{k \in \mathbb{N}^\iota} |p(k) - q(k)|$ equals the Jordan total
variation distance `MeasureTheory.tvDist p.toMeasure q.toMeasure`. -/
theorem tsum_abs_pmf_sub_eq_tvDist {ι : Type*} [Finite ι] (p q : PMF (ι → ℕ)) :
    (∑' k : ι → ℕ, |(p k).toReal - (q k).toReal|) =
      MeasureTheory.tvDist p.toMeasure q.toMeasure := by
  rw [MeasureTheory.tvDist_eq_tsum_abs_singleton]
  refine tsum_congr fun k ↦ ?_
  rw [measureReal_def, PMF.toMeasure_apply_singleton p k (MeasurableSet.singleton k),
    measureReal_def, PMF.toMeasure_apply_singleton q k (MeasurableSet.singleton k)]

variable {ι : Type*} [Fintype ι]

private lemma norm_domRestrict_sub_le {S : Set ι} [Fintype S] (x y : ι → ℝ) :
    ‖S.domRestrict x - S.domRestrict y‖ ≤ ‖x - y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg (x - y))).mpr fun i ↦ norm_le_pi_norm (x - y) i.1

private lemma sum_mul_abs_sub_le_sum_mul_norm (c : ι → ℝ) (hc : ∀ i : ι, 0 ≤ c i)
    (x y : ι → ℝ) :
    ∑ i : ι, c i * |x i - y i| ≤ (∑ i : ι, c i) * ‖x - y‖ := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hc i)
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (x - y) i

private lemma abs_multivariatePGF_sub_le_tsum_of_monomial_bound (p : PMF (ι → ℕ))
    {x y : ι → ℝ} (hx : ∀ i : ι, |x i| ≤ 1) (hy : ∀ i : ι, |y i| ≤ 1)
    {g : (ι → ℕ) → ℝ} (hg : Summable g)
    (hbound : ∀ k : ι → ℕ, (p k).toReal * |∏ i : ι, x i ^ k i - ∏ i : ι, y i ^ k i| ≤ g k) :
    |multivariatePGF p x - multivariatePGF p y| ≤ ∑' k : ι → ℕ, g k := by
  have hsx := summable_pmf_mul_prod_pow p hx
  have hsy := summable_pmf_mul_prod_pow p hy
  rw [multivariatePGF_apply, multivariatePGF_apply, ← hsx.tsum_sub hsy, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (hsx.sub hsy).norm).trans
    ((hsx.sub hsy).norm.tsum_le_tsum (fun k ↦ ?_) hg)
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact hbound k

/-- Uniform Lipschitz bound for `ProbabilityTheory.multivariatePGF` on $[-\alpha, \alpha]^\iota$
for a finite index type $\iota$ with $0 \le \alpha < 1$:
$|G_p(x) - G_p(y)| \le (1 - \alpha)^{-2} \|x - y\|_\infty$. -/
theorem abs_multivariatePGF_sub_le_of_mem_Icc_lt_one (p : PMF (ι → ℕ))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {x y : ι → ℝ} (hx : ∀ i : ι, |x i| ≤ α) (hy : ∀ i : ι, |y i| ≤ α) :
    |multivariatePGF p x - multivariatePGF p y| ≤ (1 - α)⁻¹ ^ 2 * ‖x - y‖ := by
  have hmaj : Summable (fun k : ι → ℕ ↦ (p k).toReal * ((1 - α)⁻¹ ^ 2 * ‖x - y‖)) :=
    (summable_pmf_toReal p).mul_right _
  refine (abs_multivariatePGF_sub_le_tsum_of_monomial_bound p (fun i ↦ (hx i).trans hα1.le)
    (fun i ↦ (hy i).trans hα1.le) hmaj fun k ↦ ?_).trans ?_
  · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hmono := abs_prod_pow_sub_prod_pow_le_sum_mul_pow Finset.univ hα0
      (fun i _ ↦ hx i) (fun i _ ↦ hy i) k
    have hsum_le : ∑ i : ι, (k i : ℝ) * |x i - y i| ≤
        ((∑ i : ι, k i : ℕ) : ℝ) * ‖x - y‖ := by
      rw [Nat.cast_sum]
      exact sum_mul_abs_sub_le_sum_mul_norm (fun i ↦ (k i : ℝ)) (fun i ↦ Nat.cast_nonneg _) x y
    calc |∏ i : ι, x i ^ k i - ∏ i : ι, y i ^ k i|
        ≤ (∑ i : ι, (k i : ℝ) * |x i - y i|) * α ^ ((∑ i : ι, k i) - 1) := hmono
      _ ≤ (((∑ i : ι, k i : ℕ) : ℝ) * ‖x - y‖) * α ^ ((∑ i : ι, k i) - 1) :=
          mul_le_mul_of_nonneg_right hsum_le (pow_nonneg hα0 _)
      _ = (((∑ i : ι, k i : ℕ) : ℝ) * α ^ ((∑ i : ι, k i) - 1)) * ‖x - y‖ := by ring
      _ ≤ (1 - α)⁻¹ ^ 2 * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right
            (nat_mul_pow_sub_one_le_sq_inv hα0 hα1 (∑ i : ι, k i)) (norm_nonneg _)
  · rw [tsum_mul_right, tsum_pmf_toReal p, one_mul]

/-- Coordinatewise first-moment Lipschitz bound for `ProbabilityTheory.multivariatePGF` on
$[-1, 1]^\iota$ for a finite index type $\iota$: under `HasFiniteCoordFirstMoment p i` for every
$i \in \iota$,
$|G_p(x) - G_p(y)| \le \sum_{i \in \iota} \bigl(\int k_i \, d\mu_p(k)\bigr) |x_i - y_i|$. -/
theorem abs_multivariatePGF_sub_le_sum_moment_mul_abs (p : PMF (ι → ℕ))
    (hp : ∀ i : ι, HasFiniteCoordFirstMoment p i)
    {x y : ι → ℝ} (hx : ∀ i : ι, |x i| ≤ 1) (hy : ∀ i : ι, |y i| ≤ 1) :
    |multivariatePGF p x - multivariatePGF p y| ≤
      ∑ i : ι, (∫ k : ι → ℕ, (k i : ℝ) ∂p.toMeasure) * |x i - y i| := by
  have hsum_i : ∀ i : ι, Summable (fun k : ι → ℕ ↦ ((p k).toReal * (k i : ℝ)) * |x i - y i|) :=
    fun i ↦ ((hasFiniteCoordFirstMoment_iff p i).mp (hp i)).mul_right |x i - y i|
  have hmaj_sum : Summable (fun k : ι → ℕ ↦
      ∑ i : ι, ((p k).toReal * (k i : ℝ)) * |x i - y i|) :=
    summable_sum fun i _ ↦ hsum_i i
  refine (abs_multivariatePGF_sub_le_tsum_of_monomial_bound p hx hy hmaj_sum fun k ↦ ?_).trans ?_
  · calc (p k).toReal * |∏ i : ι, x i ^ k i - ∏ i : ι, y i ^ k i|
        ≤ (p k).toReal * ∑ i : ι, (k i : ℝ) * |x i - y i| :=
          mul_le_mul_of_nonneg_left
            (abs_prod_pow_sub_prod_pow_le_sum Finset.univ (fun i _ ↦ hx i) (fun i _ ↦ hy i) k)
            ENNReal.toReal_nonneg
      _ = ∑ i : ι, ((p k).toReal * (k i : ℝ)) * |x i - y i| := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [Summable.tsum_finsetSum fun i _ ↦ hsum_i i]
    refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [tsum_mul_right, PMF.integral_eq_tsum p _ (hp i).integrable_coord]
    simp_rw [smul_eq_mul]

/-- Supremum-norm first-moment Lipschitz bound for `ProbabilityTheory.multivariatePGF` on
$[-1, 1]^\iota$ for a finite index type $\iota$: under `HasFiniteCoordFirstMoment p i` for every
$i \in \iota$,
$|G_p(x) - G_p(y)| \le \bigl(\sum_{i \in \iota} \int k_i \, d\mu_p(k)\bigr) \|x - y\|_\infty$. -/
theorem abs_multivariatePGF_sub_le_sup_mul_sum_moment (p : PMF (ι → ℕ))
    (hp : ∀ i : ι, HasFiniteCoordFirstMoment p i)
    {x y : ι → ℝ} (hx : ∀ i : ι, |x i| ≤ 1) (hy : ∀ i : ι, |y i| ≤ 1) :
    |multivariatePGF p x - multivariatePGF p y| ≤
      (∑ i : ι, ∫ k : ι → ℕ, (k i : ℝ) ∂p.toMeasure) * ‖x - y‖ :=
  (abs_multivariatePGF_sub_le_sum_moment_mul_abs p hp hx hy).trans
    (sum_mul_abs_sub_le_sum_mul_norm (fun i ↦ ∫ k : ι → ℕ, (k i : ℝ) ∂p.toMeasure)
      (fun i ↦ integral_nonneg fun k ↦ Nat.cast_nonneg (k i)) x y)

/-- Pointwise $\ell^1$ stability of `ProbabilityTheory.multivariatePGF` on $[-1, 1]^\iota$ for a
finite index type $\iota$: $|G_p(x) - G_q(x)| \le \sum_{k \in \mathbb{N}^\iota} |p(k) - q(k)|$. -/
theorem abs_multivariatePGF_sub_multivariatePGF_le_tsum_abs (p q : PMF (ι → ℕ))
    {x : ι → ℝ} (hx : ∀ i : ι, |x i| ≤ 1) :
    |multivariatePGF p x - multivariatePGF q x| ≤
      ∑' k : ι → ℕ, |(p k).toReal - (q k).toReal| := by
  have hsp := summable_pmf_mul_prod_pow p hx
  have hsq := summable_pmf_mul_prod_pow q hx
  have habs_pq : Summable (fun k : ι → ℕ ↦ |(p k).toReal - (q k).toReal|) :=
    ((summable_pmf_toReal p).sub (summable_pmf_toReal q)).abs
  rw [multivariatePGF_apply, multivariatePGF_apply, ← hsp.tsum_sub hsq]
  calc |∑' k : ι → ℕ, ((p k).toReal * ∏ i : ι, x i ^ k i - (q k).toReal * ∏ i : ι, x i ^ k i)|
      ≤ ∑' k : ι → ℕ,
          |(p k).toReal * ∏ i : ι, x i ^ k i - (q k).toReal * ∏ i : ι, x i ^ k i| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hsp.sub hsq).norm
    _ ≤ ∑' k : ι → ℕ, |(p k).toReal - (q k).toReal| := by
        refine (hsp.sub hsq).abs.tsum_le_tsum (fun k ↦ ?_) habs_pq
        rw [← sub_mul, abs_mul, Finset.abs_prod]
        refine mul_le_of_le_one_right (abs_nonneg _) ?_
        refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (hx i)

/-- Jordan total variation stability of `ProbabilityTheory.multivariatePGF` on $[-1, 1]^\iota$ for a
finite index type $\iota$: for `p q : PMF (ι → ℕ)` and $x \in [-1, 1]^\iota$,
$|G_p(x) - G_q(x)| \le \|\mu_p - \mu_q\|_{\mathrm{TV}}$. -/
theorem abs_multivariatePGF_sub_multivariatePGF_le_tvDist (p q : PMF (ι → ℕ))
    {x : ι → ℝ} (hx : ∀ i : ι, |x i| ≤ 1) :
    |multivariatePGF p x - multivariatePGF q x| ≤
      MeasureTheory.tvDist p.toMeasure q.toMeasure :=
  (abs_multivariatePGF_sub_multivariatePGF_le_tsum_abs p q hx).trans_eq
    (tsum_abs_pmf_sub_eq_tvDist p q)

private lemma abs_multivariatePGF_piecewise_one_sub_le_tvDist_add
    (p q : PMF (ι → ℕ)) (S : Set ι) [DecidablePred (· ∈ S)]
    {x y : ι → ℝ} {C : ℝ} (hy1 : ∀ i ∈ S, |y i| ≤ 1)
    (h1 : |multivariatePGF p (S.piecewise x 1) - multivariatePGF p (S.piecewise y 1)| ≤ C) :
    |multivariatePGF p (S.piecewise x 1) - multivariatePGF q (S.piecewise y 1)| ≤
      MeasureTheory.tvDist p.toMeasure q.toMeasure + C := by
  have h2 := abs_multivariatePGF_sub_multivariatePGF_le_tvDist p q (x := S.piecewise y 1)
    fun i ↦ by
      by_cases hi : i ∈ S
      · simpa only [Set.piecewise_eq_of_mem _ _ _ hi] using hy1 i hi
      · simp only [Set.piecewise_eq_of_notMem _ _ _ hi, Pi.one_apply, abs_one, le_refl]
  exact (abs_sub_le _ (multivariatePGF p (S.piecewise y 1)) _).trans
    ((add_le_add h1 h2).trans_eq (add_comm _ _))

/-- Combined subset-marginal joint perturbation bound on $S \subseteq \iota$ for a finite index type
$\iota$ with $0 \le \alpha < 1$ and $|x_i|, |y_i| \le \alpha$ for all $i \in S$:
$\bigl|G_p(x|_S \oplus 1|_{S^c}) - G_q(y|_S \oplus 1|_{S^c})\bigr| \le
\|\mu_p - \mu_q\|_{\mathrm{TV}} + (1 - \alpha)^{-2} \|x - y\|_\infty$. -/
theorem abs_multivariatePGF_piecewise_one_sub_le_tvDist_add_lt_one
    (p q : PMF (ι → ℕ)) (S : Set ι) [DecidablePred (· ∈ S)]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {x y : ι → ℝ} (hx : ∀ i ∈ S, |x i| ≤ α) (hy : ∀ i ∈ S, |y i| ≤ α) :
    |multivariatePGF p (S.piecewise x 1) - multivariatePGF q (S.piecewise y 1)| ≤
      MeasureTheory.tvDist p.toMeasure q.toMeasure + (1 - α)⁻¹ ^ 2 * ‖x - y‖ := by
  have hx1 : ∀ i ∈ S, |x i| ≤ 1 := fun i hi ↦ (hx i hi).trans hα1.le
  have hy1 : ∀ i ∈ S, |y i| ≤ 1 := fun i hi ↦ (hy i hi).trans hα1.le
  refine abs_multivariatePGF_piecewise_one_sub_le_tvDist_add p q S hy1 ?_
  rw [multivariatePGF_piecewise_one p S hx1, multivariatePGF_piecewise_one p S hy1]
  have hsub := abs_multivariatePGF_sub_le_of_mem_Icc_lt_one (p.map S.domRestrict) hα0 hα1
    (x := S.domRestrict x) (y := S.domRestrict y) (fun i ↦ hx i.1 i.2) (fun i ↦ hy i.1 i.2)
  exact hsub.trans (mul_le_mul_of_nonneg_left (norm_domRestrict_sub_le x y) (sq_nonneg _))

/-- Combined subset-marginal joint perturbation bound on $S \subseteq \iota$ for a finite index type
$\iota$ when `HasFiniteCoordFirstMoment p i` and $|x_i|, |y_i| \le 1$ hold for all $i \in S$:
$\bigl|G_p(x|_S \oplus 1|_{S^c}) - G_q(y|_S \oplus 1|_{S^c})\bigr| \le
\|\mu_p - \mu_q\|_{\mathrm{TV}} + \bigl(\sum_{i \in S} \int k_i \, d\mu_p(k)\bigr)
\|x - y\|_\infty$. -/
theorem abs_multivariatePGF_piecewise_one_sub_le_tvDist_add_moment
    (p q : PMF (ι → ℕ)) (S : Set ι) [DecidablePred (· ∈ S)]
    (hp : ∀ i ∈ S, HasFiniteCoordFirstMoment p i)
    {x y : ι → ℝ} (hx : ∀ i ∈ S, |x i| ≤ 1) (hy : ∀ i ∈ S, |y i| ≤ 1) :
    |multivariatePGF p (S.piecewise x 1) - multivariatePGF q (S.piecewise y 1)| ≤
      MeasureTheory.tvDist p.toMeasure q.toMeasure +
        (∑ i ∈ Finset.univ.filter (· ∈ S), ∫ k : ι → ℕ, (k i : ℝ) ∂p.toMeasure) * ‖x - y‖ := by
  refine abs_multivariatePGF_piecewise_one_sub_le_tvDist_add p q S hy ?_
  rw [multivariatePGF_piecewise_one p S hx, multivariatePGF_piecewise_one p S hy]
  let pS : PMF (↥S → ℕ) := p.map S.domRestrict
  have hmom : ∀ i : ↥S, HasFiniteCoordFirstMoment pS i :=
    fun i ↦ HasFiniteCoordFirstMoment.map_domRestrict (p := p) (S := S) (i := i) (hp i.1 i.2)
  have hsum_eq : (∑ i : ↥S, ∫ m : ↥S → ℕ, (m i : ℝ) ∂pS.toMeasure) =
      ∑ i ∈ Finset.univ.filter (· ∈ S), ∫ k : ι → ℕ, (k i : ℝ) ∂p.toMeasure := by
    have hint_eq : ∀ i : ↥S, ∫ m : ↥S → ℕ, (m i : ℝ) ∂pS.toMeasure =
        ∫ k : ι → ℕ, (k i.1 : ℝ) ∂p.toMeasure := fun i ↦ by
      dsimp only [pS]
      rw [← PMF.toMeasure_map S.domRestrict p Measurable.of_discrete,
        integral_map Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aestronglyMeasurable]
      rfl
    simp_rw [hint_eq]
    exact (Finset.sum_subtype (Finset.univ.filter (· ∈ S))
      (fun _ ↦ Finset.mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩)
      fun i : ι ↦ ∫ k : ι → ℕ, (k i : ℝ) ∂p.toMeasure).symm
  have hsub := abs_multivariatePGF_sub_le_sup_mul_sum_moment pS hmom
    (x := S.domRestrict x) (y := S.domRestrict y) (fun i ↦ hx i.1 i.2) (fun i ↦ hy i.1 i.2)
  rw [hsum_eq] at hsub
  exact hsub.trans (mul_le_mul_of_nonneg_left (norm_domRestrict_sub_le x y)
    (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun k ↦ Nat.cast_nonneg (k i)))

end MultivariatePGFLipschitzAndTV

end PaperLib.ProbabilityTheory
