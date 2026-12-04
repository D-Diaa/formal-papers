module

public import PaperLib.Probability.Renewal.DiscreteKernel

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.PSeries

/-!
# Discrete Cramér Tilting, Cumulant Convexity, and Truncated Tail Moments

This module formalizes exponential (Cramér) tilting for discrete renewal kernels on $\mathbb{N}$
under standard Lean axioms:

- **Generating functions and Cramér-tilted quantities**: the moment generating series
  `PaperLib.ProbabilityTheory.discreteMomentGen`, cumulant generating function
  `PaperLib.ProbabilityTheory.discreteCumulantGen`, Cramér-tilted kernel
  `PaperLib.ProbabilityTheory.cramerTiltedKernel`, tilted mean
  `PaperLib.ProbabilityTheory.cramerTiltedMean`, and tilted variance
  `PaperLib.ProbabilityTheory.cramerTiltedVariance`.
- **Canonical heavy-tailed renewal kernels and exponential tail moments**:
  `PaperLib.ProbabilityTheory.heavyTailRenewalKernel` for power-law kernels $p_{L,\alpha}$ and
  `PaperLib.ProbabilityTheory.expTailMoment` for $k$-th exponential tail moments
  $\mathcal{T}_{p,k}(\xi, A)$.
- **Normalization, convolution tilting, and cumulant convexity**: properness of the tilted kernel
  $q_b$ for $b \le 0$, the exact $M$-fold convolution tilting identity, termwise differentiability
  of $Z_p$, $\Lambda_p$, and $\mu_b(p)$ on $(-\infty, 0)$, the centered second-moment variance
  formula, and strict convexity of $\Lambda_p$ on $(-\infty, 0)$, including for $p_{L,\alpha}$.
- **Truncated tail-moment decompositions and asymptotics**: zeroth- and first-order truncation
  decompositions, summability-free geometric tail bounds, and uniform filtered vanishing as
  $A \to +\infty$.

## Main definitions

- `PaperLib.ProbabilityTheory.discreteMomentGen`,
  `PaperLib.ProbabilityTheory.discreteCumulantGen`,
  `PaperLib.ProbabilityTheory.cramerTiltedKernel`,
  `PaperLib.ProbabilityTheory.cramerTiltedMean`,
  `PaperLib.ProbabilityTheory.cramerTiltedVariance`: moment generating series $Z_p(b)$, cumulant
  generating function $\Lambda_p(b) = \log Z_p(b)$, Cramér-tilted kernel
  $q_b(n) = p(n) e^{b n} / Z_p(b)$, tilted mean $\mu_b(p)$, and tilted variance $\sigma_b^2(p)$.
- `PaperLib.ProbabilityTheory.heavyTailRenewalKernel`,
  `PaperLib.ProbabilityTheory.expTailMoment`: canonical heavy-tailed discrete renewal kernel
  $p_{L,\alpha}$ and $k$-th exponential tail moment $\mathcal{T}_{p,k}(\xi, A)$ above cutoff $A$
  at decay rate $\xi$.

## Main results

- `PaperLib.ProbabilityTheory.IsDiscreteRenewalKernel.discreteMomentGen_pos`,
  `PaperLib.ProbabilityTheory.cramerTiltedKernel_nonneg`,
  `PaperLib.ProbabilityTheory.discreteRenewalConv_eq_exp_mul_cramerTiltedKernel`: positivity of
  $Z_p(b)$, properness of $q_b$ as a `ProbabilityTheory.IsProperDiscreteRenewalKernel` for
  $b \le 0$, and the exact $M$-fold convolution tilting identity
  $p^{*M}(N) = e^{M \Lambda_p(b) - b N} q_b^{*M}(N)$.
- `PaperLib.ProbabilityTheory.hasDerivAt_discreteCumulantGen`,
  `PaperLib.ProbabilityTheory.hasDerivAt_cramerTiltedMean`,
  `PaperLib.ProbabilityTheory.cramerTiltedVariance_eq_tsum`,
  `PaperLib.ProbabilityTheory.strictConvexOn_discreteCumulantGen`,
  `PaperLib.ProbabilityTheory.strictConvexOn_discreteCumulantGen_of_ne`: differentiability of
  $\Lambda_p$ and $\mu_b(p)$ on $(-\infty, 0)$, centered second-moment variance formula, and strict
  convexity of $\Lambda_p$ on $(-\infty, 0)$.
- `PaperLib.ProbabilityTheory.isProperDiscreteRenewalKernel_heavyTailRenewalKernel`,
  `PaperLib.ProbabilityTheory.strictConvexOn_discreteCumulantGen_heavyTailRenewalKernel`:
  properness, positivity, positive tilted variance, and strict cumulant convexity for
  $p_{L,\alpha}$.
- `PaperLib.ProbabilityTheory.discreteMomentGen_truncatedRenewalKernel_add_expTailMoment`,
  `PaperLib.ProbabilityTheory.discreteMomentGen_mul_cramerTiltedMean_truncated_add_expTailMoment`,
  `PaperLib.ProbabilityTheory.sub_mul_cramerTiltedMean_truncatedRenewalKernel_eq_div`,
  `PaperLib.ProbabilityTheory.expTailMoment_zero_le_exp_div`,
  `PaperLib.ProbabilityTheory.tendsto_expTailMoment_of_tendsto_atTop`,
  `PaperLib.ProbabilityTheory.tendsto_expTailMoment_atTop`: truncated tilted tail-moment
  decompositions, summability-free geometric tail bound, and uniform filtered vanishing as
  $A \to +\infty$.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications, Vol. II* (1971), John
  Wiley & Sons, Chapters XI and XVI.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), Springer Nature
  Switzerland, Chapters 5 and 10, doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61870-4.

## Tags

renewal theory, Cramér tilting, cumulant generating function, heavy-tailed kernel, tail moments
-/

public section

open Filter
open _root_.ProbabilityTheory (IsDiscreteRenewalKernel isDiscreteRenewalKernel_iff
  isDiscreteRenewalKernel_iff_succ IsProperDiscreteRenewalKernel isProperDiscreteRenewalKernel_iff
  discreteRenewalConv discreteRenewalConv_zero discreteRenewalConv_succ truncatedRenewalKernel
  truncatedRenewalKernel_apply truncatedRenewalKernel_nonneg truncatedRenewalKernel_le)
open scoped BigOperators Topology

namespace PaperLib.ProbabilityTheory

/-! ### Moment generating series, Cramér-tilted kernels, and tail moments -/

/-- The moment generating series $Z_p(b) = \sum_{n=0}^\infty p(n) e^{b n}$ of a real weight
sequence $p : \mathbb{N} \to \mathbb{R}$ at $b \in \mathbb{R}$ (taking value $0$ if the series is
not summable). -/
noncomputable def discreteMomentGen (p : ℕ → ℝ) (b : ℝ) : ℝ :=
  ∑' n : ℕ, p n * Real.exp (b * (n : ℝ))

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.discreteMomentGen`. -/
lemma discreteMomentGen_apply (p : ℕ → ℝ) (b : ℝ) :
    discreteMomentGen p b = ∑' n : ℕ, p n * Real.exp (b * (n : ℝ)) := by rfl

/-- Nonnegativity of `PaperLib.ProbabilityTheory.discreteMomentGen` for a nonnegative sequence
$p$. -/
lemma discreteMomentGen_nonneg {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (b : ℝ) :
    0 ≤ discreteMomentGen p b :=
  tsum_nonneg fun n ↦ mul_nonneg (hp n) (Real.exp_pos _).le

/-- The cumulant generating function $\Lambda_p(b) = \log Z_p(b)$ of a sequence
$p : \mathbb{N} \to \mathbb{R}$ at $b \in \mathbb{R}$. -/
noncomputable def discreteCumulantGen (p : ℕ → ℝ) (b : ℝ) : ℝ :=
  Real.log (discreteMomentGen p b)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.discreteCumulantGen`. -/
lemma discreteCumulantGen_apply (p : ℕ → ℝ) (b : ℝ) :
    discreteCumulantGen p b = Real.log (discreteMomentGen p b) := by rfl

/-- The Cramér-tilted discrete renewal kernel $q_b(n) = p(n) e^{b n} / Z_p(b)$ of
$p : \mathbb{N} \to \mathbb{R}$ at $b \in \mathbb{R}$ (taking value $0$ if $Z_p(b) = 0$). -/
noncomputable def cramerTiltedKernel (p : ℕ → ℝ) (b : ℝ) (n : ℕ) : ℝ :=
  p n * Real.exp (b * (n : ℝ)) / discreteMomentGen p b

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.cramerTiltedKernel`. -/
lemma cramerTiltedKernel_apply (p : ℕ → ℝ) (b : ℝ) (n : ℕ) :
    cramerTiltedKernel p b n = p n * Real.exp (b * (n : ℝ)) / discreteMomentGen p b := by rfl

/-- If $p(0) = 0$, then the Cramér-tilted kernel $q_b$ vanishes at $0$ for every $b \in \mathbb{R}$.
-/
lemma cramerTiltedKernel_zero {p : ℕ → ℝ} (hp0 : p 0 = 0) (b : ℝ) :
    cramerTiltedKernel p b 0 = 0 := by
  rw [cramerTiltedKernel_apply, hp0, zero_mul, zero_div]

/-- Nonnegativity of `PaperLib.ProbabilityTheory.cramerTiltedKernel` for a nonnegative sequence
$p$. -/
lemma cramerTiltedKernel_nonneg {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (b : ℝ) (n : ℕ) :
    0 ≤ cramerTiltedKernel p b n :=
  div_nonneg (mul_nonneg (hp n) (Real.exp_pos _).le) (discreteMomentGen_nonneg hp b)

/-- The Cramér-tilted mean $\mu_b(p) = \bigl(\sum_{n=0}^\infty n\,p(n) e^{b n}\bigr) / Z_p(b)$ of
$p : \mathbb{N} \to \mathbb{R}$ at $b \in \mathbb{R}$. -/
noncomputable def cramerTiltedMean (p : ℕ → ℝ) (b : ℝ) : ℝ :=
  (∑' n : ℕ, (n : ℝ) * p n * Real.exp (b * (n : ℝ))) / discreteMomentGen p b

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.cramerTiltedMean`. -/
lemma cramerTiltedMean_apply (p : ℕ → ℝ) (b : ℝ) :
    cramerTiltedMean p b =
      (∑' n : ℕ, (n : ℝ) * p n * Real.exp (b * (n : ℝ))) / discreteMomentGen p b := by rfl

/-- Nonnegativity of `PaperLib.ProbabilityTheory.cramerTiltedMean` for a nonnegative sequence
$p$. -/
lemma cramerTiltedMean_nonneg {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (b : ℝ) :
    0 ≤ cramerTiltedMean p b :=
  div_nonneg
    (tsum_nonneg fun n ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (hp n)) (Real.exp_pos _).le)
    (discreteMomentGen_nonneg hp b)

/-- The Cramér-tilted variance
$\sigma_b^2(p) = \bigl(\sum_{n=0}^\infty n^2 p(n) e^{b n}\bigr) / Z_p(b) - \mu_b(p)^2$ of
$p : \mathbb{N} \to \mathbb{R}$ at $b \in \mathbb{R}$. -/
noncomputable def cramerTiltedVariance (p : ℕ → ℝ) (b : ℝ) : ℝ :=
  (∑' n : ℕ, (n : ℝ) ^ 2 * p n * Real.exp (b * (n : ℝ))) / discreteMomentGen p b -
    cramerTiltedMean p b ^ 2

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.cramerTiltedVariance`. -/
lemma cramerTiltedVariance_apply (p : ℕ → ℝ) (b : ℝ) :
    cramerTiltedVariance p b =
      (∑' n : ℕ, (n : ℝ) ^ 2 * p n * Real.exp (b * (n : ℝ))) / discreteMomentGen p b -
        cramerTiltedMean p b ^ 2 := by rfl

/-- The canonical heavy-tailed discrete renewal kernel $p_{L,\alpha} : \mathbb{N} \to \mathbb{R}$
associated to $L : \mathbb{R} \to \mathbb{R}$ and exponent $\alpha \in \mathbb{R}$, defined by
$p_{L,\alpha}(0) = 0$ and
$p_{L,\alpha}(n + 1) = L(n + 1)(n + 1)^{-(1 + \alpha)} /
\sum_{m=0}^\infty L(m + 1)(m + 1)^{-(1 + \alpha)}$. -/
noncomputable def heavyTailRenewalKernel (L : ℝ → ℝ) (α : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    L ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(1 + α)) /
      ∑' m : ℕ, L ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-(1 + α))

/-- Evaluation of `PaperLib.ProbabilityTheory.heavyTailRenewalKernel` at $0$. -/
@[simp, grind =] lemma heavyTailRenewalKernel_zero (L : ℝ → ℝ) (α : ℝ) :
    heavyTailRenewalKernel L α 0 = 0 := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.heavyTailRenewalKernel` at $n + 1$. -/
@[simp, grind =] lemma heavyTailRenewalKernel_succ (L : ℝ → ℝ) (α : ℝ) (n : ℕ) :
    heavyTailRenewalKernel L α (n + 1) =
      L ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(1 + α)) /
        ∑' m : ℕ, L ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-(1 + α)) := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.heavyTailRenewalKernel` at any positive index
$n > 0$. -/
lemma heavyTailRenewalKernel_of_pos (L : ℝ → ℝ) (α : ℝ) {n : ℕ} (hn : 0 < n) :
    heavyTailRenewalKernel L α n =
      L (n : ℝ) * (n : ℝ) ^ (-(1 + α)) /
        ∑' m : ℕ, L ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-(1 + α)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hn
  rfl

/-- The $k$-th exponential tail moment
$\mathcal{T}_{p, k}(\xi, A) = \sum_{t \in \mathbb{N},\, t > A} t^k p(t) e^{-\xi t}$ of
$p : \mathbb{N} \to \mathbb{R}$ above threshold $A \in \mathbb{R}$ at decay rate
$\xi \in \mathbb{R}$. -/
noncomputable def expTailMoment (p : ℕ → ℝ) (k : ℕ) (ξ A : ℝ) : ℝ :=
  ∑' t : ℕ, if A < (t : ℝ) then (t : ℝ) ^ k * p t * Real.exp (-ξ * (t : ℝ)) else 0

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.expTailMoment`. -/
lemma expTailMoment_apply (p : ℕ → ℝ) (k : ℕ) (ξ A : ℝ) :
    expTailMoment p k ξ A =
      ∑' t : ℕ, if A < (t : ℝ) then (t : ℝ) ^ k * p t * Real.exp (-ξ * (t : ℝ)) else 0 := by rfl

/-- Subtype-series representation of `PaperLib.ProbabilityTheory.expTailMoment` over
$\{t \in \mathbb{N} \mid A < t\}$. -/
lemma expTailMoment_eq_tsum_subtype (p : ℕ → ℝ) (k : ℕ) (ξ A : ℝ) :
    expTailMoment p k ξ A =
      ∑' t : {t : ℕ // A < (t : ℝ)},
        ((t : ℕ) : ℝ) ^ k * p t * Real.exp (-ξ * ((t : ℕ) : ℝ)) := by
  have h := tsum_subtype {t : ℕ | A < (t : ℝ)}
    (fun t : ℕ ↦ (t : ℝ) ^ k * p t * Real.exp (-ξ * (t : ℝ)))
  rw [expTailMoment_apply]
  exact (h.trans <| tsum_congr fun t ↦ Set.indicator_apply _ _ t).symm

private lemma pow_mul_exp_nonneg {p : ℕ → ℝ} {t : ℕ} (hp : 0 ≤ p t) (k : ℕ) (b : ℝ) :
    0 ≤ (t : ℝ) ^ k * p t * Real.exp (b * (t : ℝ)) :=
  mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg t) k) hp) (Real.exp_pos _).le

private lemma expTailMoment_term_nonneg {p : ℕ → ℝ} {t : ℕ} (hp : 0 ≤ p t) (k : ℕ) (ξ A : ℝ) :
    0 ≤ if A < (t : ℝ) then (t : ℝ) ^ k * p t * Real.exp (-ξ * (t : ℝ)) else 0 := by
  split_ifs
  · exact pow_mul_exp_nonneg hp k (-ξ)
  · exact le_rfl

/-- Nonnegativity of `PaperLib.ProbabilityTheory.expTailMoment` for a nonnegative sequence $p$. -/
lemma expTailMoment_nonneg {p : ℕ → ℝ} (hp : ∀ t, 0 ≤ p t) (k : ℕ) (ξ A : ℝ) :
    0 ≤ expTailMoment p k ξ A := by
  rw [expTailMoment_apply]
  exact tsum_nonneg fun t ↦ expTailMoment_term_nonneg (hp t) k ξ A

/-! ### Normalization, exact convolution tilting, cumulant derivatives, and strict convexity -/

private lemma summable_mul_exp_of_nonpos {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (hsum : Summable p)
    {b : ℝ} (hb : b ≤ 0) :
    Summable (fun n : ℕ ↦ p n * Real.exp (b * (n : ℝ))) :=
  Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hp n) (Real.exp_pos _).le)
    (fun n ↦ by
      have hexp : Real.exp (b * (n : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hb (Nat.cast_nonneg n))
      exact (mul_le_mul_of_nonneg_left hexp (hp n)).trans_eq (mul_one _))
    hsum

/-- If $p : \mathbb{N} \to \mathbb{R}$ is pointwise nonnegative and summable with
$\sum_{n=0}^\infty p(n) > 0$, then $Z_p(b) > 0$ for every $b \le 0$. -/
theorem discreteMomentGen_pos_of_nonpos {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (hsum : Summable p)
    (hpos : 0 < ∑' n, p n) {b : ℝ} (hb : b ≤ 0) :
    0 < discreteMomentGen p b := by
  have hex : ∃ n₀, 0 < p n₀ := by
    by_contra! hle
    have hzero : p = 0 := funext fun n ↦ le_antisymm (hle n) (hp n)
    exact hpos.ne' (hzero ▸ tsum_zero)
  obtain ⟨n₀, hn₀⟩ := hex
  have hsum_b := summable_mul_exp_of_nonpos hp hsum hb
  rw [discreteMomentGen_apply]
  exact lt_of_lt_of_le (mul_pos hn₀ (Real.exp_pos _))
    (hsum_b.le_tsum n₀ fun n _ ↦ mul_nonneg (hp n) (Real.exp_pos _).le)

/-- For a discrete renewal kernel $p$ with $\sum_{n=0}^\infty p(n) > 0$, the moment generating
series satisfies $Z_p(b) > 0$ for every $b \le 0$. -/
theorem IsDiscreteRenewalKernel.discreteMomentGen_pos {p : ℕ → ℝ}
    (hp : IsDiscreteRenewalKernel p) (hpos : 0 < ∑' n, p n) {b : ℝ} (hb : b ≤ 0) :
    0 < discreteMomentGen p b :=
  discreteMomentGen_pos_of_nonpos hp.nonneg hp.summable hpos hb

/-- If $p$ is a discrete renewal kernel with $\sum_{n=0}^\infty p(n) > 0$, then for every
$b \le 0$ the Cramér-tilted kernel $q_b$ is a proper discrete renewal kernel. -/
theorem IsDiscreteRenewalKernel.isProperDiscreteRenewalKernel_cramerTiltedKernel {p : ℕ → ℝ}
    (hp : IsDiscreteRenewalKernel p) (hpos : 0 < ∑' n, p n) {b : ℝ} (hb : b ≤ 0) :
    IsProperDiscreteRenewalKernel (cramerTiltedKernel p b) := by
  have hZ : 0 < discreteMomentGen p b :=
    IsDiscreteRenewalKernel.discreteMomentGen_pos hp hpos hb
  have hsum_q : Summable (cramerTiltedKernel p b) :=
    (summable_mul_exp_of_nonpos hp.nonneg hp.summable hb).div_const (discreteMomentGen p b)
  have htsum : ∑' n, cramerTiltedKernel p b n = 1 := by
    simp_rw [cramerTiltedKernel_apply]
    rw [tsum_div_const, ← discreteMomentGen_apply, div_self hZ.ne']
  rw [isProperDiscreteRenewalKernel_iff, isDiscreteRenewalKernel_iff]
  exact ⟨⟨cramerTiltedKernel_zero hp.zero_eq b, cramerTiltedKernel_nonneg hp.nonneg b,
    hsum_q, htsum.le⟩, htsum⟩

/-- Exact $M$-fold convolution tilting identity: for any sequence $p : \mathbb{N} \to \mathbb{R}$,
any $b \in \mathbb{R}$ with $Z_p(b) > 0$, and all $M, N \in \mathbb{N}$,
$p^{*M}(N) = e^{M \Lambda_p(b) - b N}\,q_b^{*M}(N)$. -/
theorem discreteRenewalConv_eq_exp_mul_cramerTiltedKernel (p : ℕ → ℝ) {b : ℝ}
    (hZ : 0 < discreteMomentGen p b) (M N : ℕ) :
    discreteRenewalConv p M N =
      Real.exp ((M : ℝ) * discreteCumulantGen p b - b * (N : ℝ)) *
        discreteRenewalConv (cramerTiltedKernel p b) M N := by
  induction M generalizing N with
  | zero =>
    rw [discreteRenewalConv_zero, discreteRenewalConv_zero]
    split_ifs with hN
    · subst hN; simp
    · simp
  | succ k ih =>
    rw [discreteRenewalConv_succ, discreteRenewalConv_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_le : n ≤ N := (Finset.mem_Icc.mp hn).2
    rw [ih (N - n), Nat.cast_sub hn_le, cramerTiltedKernel_apply,
      show discreteMomentGen p b = Real.exp (discreteCumulantGen p b) by
        rw [discreteCumulantGen_apply, Real.exp_log hZ]]
    have hexp :
        Real.exp (((k + 1 : ℕ) : ℝ) * discreteCumulantGen p b - b * (N : ℝ)) *
            (p n * Real.exp (b * (n : ℝ)) / Real.exp (discreteCumulantGen p b)) =
          p n * Real.exp ((k : ℝ) * discreteCumulantGen p b - b * ((N : ℝ) - (n : ℝ))) := by
      rw [mul_div_assoc, ← Real.exp_sub]
      calc
        Real.exp (((k + 1 : ℕ) : ℝ) * discreteCumulantGen p b - b * (N : ℝ)) *
            (p n * Real.exp (b * (n : ℝ) - discreteCumulantGen p b))
          = p n * (Real.exp (((k + 1 : ℕ) : ℝ) * discreteCumulantGen p b - b * (N : ℝ)) *
              Real.exp (b * (n : ℝ) - discreteCumulantGen p b)) := by ring
        _ = p n * Real.exp ((k : ℝ) * discreteCumulantGen p b - b * ((N : ℝ) - (n : ℝ))) := by
            rw [← Real.exp_add]
            congr 2
            push_cast
            ring
    calc
      p n * (Real.exp ((k : ℝ) * discreteCumulantGen p b - b * ((N : ℝ) - (n : ℝ))) *
          discreteRenewalConv (cramerTiltedKernel p b) k (N - n))
        = (p n * Real.exp ((k : ℝ) * discreteCumulantGen p b - b * ((N : ℝ) - (n : ℝ)))) *
            discreteRenewalConv (cramerTiltedKernel p b) k (N - n) := by ring
      _ = Real.exp (((k + 1 : ℕ) : ℝ) * discreteCumulantGen p b - b * (N : ℝ)) *
            (p n * Real.exp (b * (n : ℝ)) / Real.exp (discreteCumulantGen p b) *
              discreteRenewalConv (cramerTiltedKernel p b) k (N - n)) := by
          rw [← hexp, mul_assoc]

private lemma summable_pow_mul_exp {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (hsum : Summable p)
    (k : ℕ) {b : ℝ} (hb : b < 0) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ k * p n * Real.exp (b * (n : ℝ))) := by
  have hr : ‖Real.exp b‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos b)]
    exact Real.exp_lt_one_iff.mpr hb
  have hgeom : Summable (fun n : ℕ ↦ (∑' m, p m) * ((n : ℝ) ^ k * (Real.exp b) ^ n)) :=
    (summable_pow_mul_geometric_of_norm_lt_one k hr).mul_left (∑' m, p m)
  refine Summable.of_nonneg_of_le (fun n ↦ pow_mul_exp_nonneg (hp n) k b) (fun n ↦ ?_) hgeom
  have hpn : p n ≤ ∑' m, p m := hsum.le_tsum n fun m _ ↦ hp m
  have hexp : Real.exp (b * (n : ℝ)) = (Real.exp b) ^ n := by
    rw [← Real.exp_nat_mul, mul_comm]
  rw [hexp]
  calc
    (n : ℝ) ^ k * p n * (Real.exp b) ^ n
      = p n * ((n : ℝ) ^ k * (Real.exp b) ^ n) := by ring
    _ ≤ (∑' m, p m) * ((n : ℝ) ^ k * (Real.exp b) ^ n) :=
        mul_le_mul_of_nonneg_right hpn
          (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) k) (pow_nonneg (Real.exp_pos b).le n))

private lemma hasDerivAt_tsum_pow_mul_exp {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (hsum : Summable p)
    (k : ℕ) {b : ℝ} (hb : b < 0) :
    HasDerivAt (fun z ↦ ∑' n : ℕ, (n : ℝ) ^ k * p n * Real.exp (z * (n : ℝ)))
      (∑' n : ℕ, (n : ℝ) ^ (k + 1) * p n * Real.exp (b * (n : ℝ))) b := by
  let b₀ : ℝ := b / 2
  have hb₀_lt : b₀ < 0 := by dsimp [b₀]; linarith
  have hb_mem : b ∈ Set.Iio b₀ := by simp only [Set.mem_Iio, b₀]; linarith
  have hu : Summable (fun n : ℕ ↦ (n : ℝ) ^ (k + 1) * p n * Real.exp (b₀ * (n : ℝ))) :=
    summable_pow_mul_exp hp hsum (k + 1) hb₀_lt
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : ℕ) (z : ℝ) ↦ (n : ℝ) ^ k * p n * Real.exp (z * (n : ℝ)))
    (g' := fun (n : ℕ) (z : ℝ) ↦ (n : ℝ) ^ (k + 1) * p n * Real.exp (z * (n : ℝ)))
    hu isOpen_Iio isPreconnected_Iio
    (fun n y _ ↦ ?_) (fun n y hy ↦ ?_) hb_mem (summable_pow_mul_exp hp hsum k hb) hb_mem
  · have h1 : HasDerivAt (fun z : ℝ ↦ z * (n : ℝ)) (n : ℝ) y := by
      simpa using (hasDerivAt_id y).mul_const (n : ℝ)
    have h2 : HasDerivAt (fun z : ℝ ↦ Real.exp (z * (n : ℝ)))
        (Real.exp (y * (n : ℝ)) * (n : ℝ)) y := h1.exp
    convert h2.const_mul ((n : ℝ) ^ k * p n) using 1
    rw [pow_succ]
    ring
  · rw [Real.norm_eq_abs, abs_of_nonneg (pow_mul_exp_nonneg (hp n) (k + 1) y)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hy.le (Nat.cast_nonneg n)))
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) (k + 1)) (hp n))

/-- For a pointwise nonnegative summable sequence $p$ and every $b < 0$, the moment generating
series $Z_p$ has derivative $\sum_{n=0}^\infty n\,p(n) e^{b n}$ at $b$. -/
theorem hasDerivAt_discreteMomentGen {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (hsum : Summable p)
    {b : ℝ} (hb : b < 0) :
    HasDerivAt (discreteMomentGen p) (∑' n : ℕ, (n : ℝ) * p n * Real.exp (b * (n : ℝ))) b := by
  rw [funext (discreteMomentGen_apply p)]
  simpa using hasDerivAt_tsum_pow_mul_exp hp hsum 0 hb

/-- If $p$ is pointwise nonnegative and summable with $\sum_{n=0}^\infty p(n) > 0$, then at every
$b < 0$ the cumulant generating function $\Lambda_p$ has derivative $\mu_b(p)$. -/
theorem hasDerivAt_discreteCumulantGen {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (hsum : Summable p)
    (hpos : 0 < ∑' n, p n) {b : ℝ} (hb : b < 0) :
    HasDerivAt (discreteCumulantGen p) (cramerTiltedMean p b) b :=
  (hasDerivAt_discreteMomentGen hp hsum hb).log
    (discreteMomentGen_pos_of_nonpos hp hsum hpos hb.le).ne'

/-- If $p$ is pointwise nonnegative and summable with $\sum_{n=0}^\infty p(n) > 0$, then
$\Lambda_p'(b) = \mu_b(p)$ for every $b < 0$. -/
theorem deriv_discreteCumulantGen {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (hsum : Summable p)
    (hpos : 0 < ∑' n, p n) {b : ℝ} (hb : b < 0) :
    deriv (discreteCumulantGen p) b = cramerTiltedMean p b :=
  (hasDerivAt_discreteCumulantGen hp hsum hpos hb).deriv

/-- If $p$ is pointwise nonnegative and summable with $\sum_{n=0}^\infty p(n) > 0$, then
$\Lambda_p$ is differentiable on $(-\infty, 0)$. -/
theorem differentiableOn_discreteCumulantGen {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (hsum : Summable p)
    (hpos : 0 < ∑' n, p n) :
    DifferentiableOn ℝ (discreteCumulantGen p) (Set.Iio 0) :=
  fun _ hb ↦
    (hasDerivAt_discreteCumulantGen hp hsum hpos hb).differentiableAt.differentiableWithinAt

/-- If $p$ is pointwise nonnegative and summable with $\sum_{n=0}^\infty p(n) > 0$, then at every
$b < 0$ the Cramér-tilted mean $b \mapsto \mu_b(p)$ has derivative $\sigma_b^2(p)$. -/
theorem hasDerivAt_cramerTiltedMean {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (hsum : Summable p)
    (hpos : 0 < ∑' n, p n) {b : ℝ} (hb : b < 0) :
    HasDerivAt (cramerTiltedMean p) (cramerTiltedVariance p b) b := by
  have hZ : discreteMomentGen p b ≠ 0 :=
    (discreteMomentGen_pos_of_nonpos hp hsum hpos hb.le).ne'
  have hnum : HasDerivAt (fun z ↦ ∑' n : ℕ, (n : ℝ) * p n * Real.exp (z * (n : ℝ)))
      (∑' n : ℕ, (n : ℝ) ^ 2 * p n * Real.exp (b * (n : ℝ))) b := by
    simpa using hasDerivAt_tsum_pow_mul_exp hp hsum 1 hb
  have hden := hasDerivAt_discreteMomentGen hp hsum hb
  rw [funext (cramerTiltedMean_apply p)]
  convert hnum.fun_div hden hZ using 1
  rw [cramerTiltedVariance_apply, cramerTiltedMean_apply, eq_div_iff (pow_ne_zero 2 hZ)]
  calc
    ((∑' n : ℕ, (n : ℝ) ^ 2 * p n * Real.exp (b * (n : ℝ))) / discreteMomentGen p b -
        ((∑' n : ℕ, (n : ℝ) * p n * Real.exp (b * (n : ℝ))) / discreteMomentGen p b) ^ 2) *
        discreteMomentGen p b ^ 2
      = ((∑' n : ℕ, (n : ℝ) ^ 2 * p n * Real.exp (b * (n : ℝ))) / discreteMomentGen p b *
          discreteMomentGen p b) * discreteMomentGen p b -
        ((∑' n : ℕ, (n : ℝ) * p n * Real.exp (b * (n : ℝ))) / discreteMomentGen p b *
          discreteMomentGen p b) ^ 2 := by ring
    _ = (∑' n : ℕ, (n : ℝ) ^ 2 * p n * Real.exp (b * (n : ℝ))) * discreteMomentGen p b -
        (∑' n : ℕ, (n : ℝ) * p n * Real.exp (b * (n : ℝ))) *
          (∑' n : ℕ, (n : ℝ) * p n * Real.exp (b * (n : ℝ))) := by
        rw [div_mul_cancel₀ _ hZ, div_mul_cancel₀ _ hZ, sq]

/-- If $p$ is pointwise nonnegative and summable with $\sum_{n=0}^\infty p(n) > 0$, then
$\frac{d}{db}\mu_b(p) = \sigma_b^2(p)$ for every $b < 0$. -/
theorem deriv_cramerTiltedMean {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (hsum : Summable p)
    (hpos : 0 < ∑' n, p n) {b : ℝ} (hb : b < 0) :
    deriv (cramerTiltedMean p) b = cramerTiltedVariance p b :=
  (hasDerivAt_cramerTiltedMean hp hsum hpos hb).deriv

/-- If $p$ is pointwise nonnegative and summable with $\sum_{n=0}^\infty p(n) > 0$, then
$b \mapsto \mu_b(p)$ is differentiable on $(-\infty, 0)$. -/
theorem differentiableOn_cramerTiltedMean {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (hsum : Summable p)
    (hpos : 0 < ∑' n, p n) :
    DifferentiableOn ℝ (cramerTiltedMean p) (Set.Iio 0) :=
  fun _ hb ↦
    (hasDerivAt_cramerTiltedMean hp hsum hpos hb).differentiableAt.differentiableWithinAt

private lemma hasSum_centered_sq_mul_cramerTiltedKernel {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n)
    (hsum : Summable p) {b : ℝ} (hb : b < 0) :
    HasSum (fun n : ℕ ↦ ((n : ℝ) - cramerTiltedMean p b) ^ 2 * cramerTiltedKernel p b n)
      ((∑' n : ℕ, (n : ℝ) ^ 2 * p n * Real.exp (b * (n : ℝ))) / discreteMomentGen p b -
        2 * cramerTiltedMean p b * cramerTiltedMean p b +
        cramerTiltedMean p b ^ 2 * (discreteMomentGen p b / discreteMomentGen p b)) := by
  let μ := cramerTiltedMean p b
  let Z := discreteMomentGen p b
  have hs2 := (summable_pow_mul_exp hp hsum 2 hb).hasSum.div_const Z
  have hs1 :
      HasSum (fun n : ℕ ↦ 2 * μ * (((n : ℝ) * p n * Real.exp (b * (n : ℝ))) / Z))
        (2 * μ * μ) := by
    have h1 := ((by simpa using summable_pow_mul_exp hp hsum 1 hb :
      Summable (fun n : ℕ ↦ (n : ℝ) * p n * Real.exp (b * (n : ℝ)))).hasSum.div_const Z).mul_left
      (2 * μ)
    rwa [← cramerTiltedMean_apply] at h1
  have hs0 :
      HasSum (fun n : ℕ ↦ μ ^ 2 * (p n * Real.exp (b * (n : ℝ)) / Z)) (μ ^ 2 * (Z / Z)) := by
    have h0 := ((summable_mul_exp_of_nonpos hp hsum hb.le).hasSum.div_const Z).mul_left (μ ^ 2)
    rwa [← discreteMomentGen_apply] at h0
  refine ((hs2.sub hs1).add hs0).congr_fun fun n ↦ ?_
  dsimp [μ, Z]
  rw [cramerTiltedKernel_apply]
  ring

/-- Centered second-moment representation of the Cramér-tilted variance: if $p$ is pointwise
nonnegative and summable with $\sum_{n=0}^\infty p(n) > 0$, then
$\sigma_b^2(p) = \sum_{n=0}^\infty (n - \mu_b(p))^2 q_b(n)$ for every $b < 0$. -/
theorem cramerTiltedVariance_eq_tsum {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (hsum : Summable p)
    (hpos : 0 < ∑' n, p n) {b : ℝ} (hb : b < 0) :
    cramerTiltedVariance p b =
      ∑' n : ℕ, ((n : ℝ) - cramerTiltedMean p b) ^ 2 * cramerTiltedKernel p b n := by
  have hZ : discreteMomentGen p b ≠ 0 :=
    (discreteMomentGen_pos_of_nonpos hp hsum hpos hb.le).ne'
  rw [(hasSum_centered_sq_mul_cramerTiltedKernel hp hsum hb).tsum_eq,
    div_self hZ, cramerTiltedVariance_apply]
  ring

/-- If $p$ is pointwise nonnegative and summable with $\sum_{n=0}^\infty p(n) > 0$, then
$\sigma_b^2(p) \ge 0$ for every $b < 0$. -/
theorem cramerTiltedVariance_nonneg {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (hsum : Summable p)
    (hpos : 0 < ∑' n, p n) {b : ℝ} (hb : b < 0) :
    0 ≤ cramerTiltedVariance p b := by
  rw [cramerTiltedVariance_eq_tsum hp hsum hpos hb]
  exact tsum_nonneg fun n ↦ mul_nonneg (sq_nonneg _) (cramerTiltedKernel_nonneg hp b n)

/-- If $p$ is pointwise nonnegative and summable with $\sum_{n=0}^\infty p(n) > 0$ and
$\sigma_b^2(p) > 0$ for all $b < 0$, then $\Lambda_p$ is strictly convex on $(-\infty, 0)$. -/
theorem strictConvexOn_discreteCumulantGen {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (hsum : Summable p)
    (hpos : 0 < ∑' n, p n) (hvar : ∀ b < 0, 0 < cramerTiltedVariance p b) :
    StrictConvexOn ℝ (Set.Iio 0) (discreteCumulantGen p) := by
  have hmean_mono : StrictMonoOn (cramerTiltedMean p) (Set.Iio 0) :=
    strictMonoOn_of_deriv_pos (convex_Iio 0)
      (differentiableOn_cramerTiltedMean hp hsum hpos).continuousOn fun b hb ↦ by
        rw [isOpen_Iio.interior_eq] at hb
        rw [deriv_cramerTiltedMean hp hsum hpos hb]
        exact hvar b hb
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Iio 0)
    (differentiableOn_discreteCumulantGen hp hsum hpos).continuousOn ?_
  rw [isOpen_Iio.interior_eq]
  exact hmean_mono.congr fun b hb ↦ (deriv_discreteCumulantGen hp hsum hpos hb).symm

/-- If a pointwise nonnegative summable sequence $p$ assigns strictly positive weight to at least
two distinct indices $m \ne n$ in $\mathbb{N}$, then $\sigma_b^2(p) > 0$ for every $b < 0$. -/
theorem cramerTiltedVariance_pos_of_ne {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : Summable p)
    {m n : ℕ} (hmn : m ≠ n) (hm : 0 < p m) (hn : 0 < p n) {b : ℝ} (hb : b < 0) :
    0 < cramerTiltedVariance p b := by
  have hpos : 0 < ∑' k, p k := lt_of_lt_of_le hm (hsum.le_tsum m fun k _ ↦ hp k)
  have hZ : 0 < discreteMomentGen p b := discreteMomentGen_pos_of_nonpos hp hsum hpos hb.le
  rw [cramerTiltedVariance_eq_tsum hp hsum hpos hb]
  have hs := (hasSum_centered_sq_mul_cramerTiltedKernel hp hsum hb).summable
  have hne : (m : ℝ) ≠ cramerTiltedMean p b ∨ (n : ℝ) ≠ cramerTiltedMean p b := by
    by_contra! hboth
    exact hmn (Nat.cast_injective (hboth.1.trans hboth.2.symm))
  have hpos_of {k : ℕ} (hk : 0 < p k) (hk_ne : (k : ℝ) ≠ cramerTiltedMean p b) :
      0 < ∑' j : ℕ, ((j : ℝ) - cramerTiltedMean p b) ^ 2 * cramerTiltedKernel p b j := by
    have hq_pos : 0 < cramerTiltedKernel p b k := by
      rw [cramerTiltedKernel_apply]
      exact div_pos (mul_pos hk (Real.exp_pos _)) hZ
    exact lt_of_lt_of_le (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hk_ne)) hq_pos)
      (hs.le_tsum k fun j _ ↦ mul_nonneg (sq_nonneg _) (cramerTiltedKernel_nonneg hp b j))
  exact hne.elim (hpos_of hm) (hpos_of hn)

/-- If a pointwise nonnegative summable sequence $p$ assigns strictly positive weight to at least
two distinct indices $m \ne n$ in $\mathbb{N}$, then $\Lambda_p$ is strictly convex on
$(-\infty, 0)$. -/
theorem strictConvexOn_discreteCumulantGen_of_ne {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hsum : Summable p) {m n : ℕ} (hmn : m ≠ n) (hm : 0 < p m) (hn : 0 < p n) :
    StrictConvexOn ℝ (Set.Iio 0) (discreteCumulantGen p) := by
  have hpos : 0 < ∑' k, p k := lt_of_lt_of_le hm (hsum.le_tsum m fun k _ ↦ hp k)
  exact strictConvexOn_discreteCumulantGen hp hsum hpos fun _ hb ↦
    cramerTiltedVariance_pos_of_ne hp hsum hmn hm hn hb

/-! ### Canonical heavy-tailed power-law renewal kernels -/

private lemma summable_heavyTail_unnormalized {L : ℝ → ℝ} (hL_pos : ∀ x > 0, 0 < L x)
    (hL_bdd : ∃ C > 0, ∀ n : ℕ, 1 ≤ n → L (n : ℝ) ≤ C) {α : ℝ} (hα : 0 < α) :
    Summable (fun m : ℕ ↦ L ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-(1 + α))) := by
  rcases hL_bdd with ⟨C, -, hC⟩
  have hrpow : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(1 + α))) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hshift : Summable (fun m : ℕ ↦ C * ((m + 1 : ℕ) : ℝ) ^ (-(1 + α))) :=
    ((_root_.summable_nat_add_iff 1).mpr hrpow).mul_left C
  refine Summable.of_nonneg_of_le
    (fun m ↦ mul_nonneg (hL_pos _ (Nat.cast_pos.mpr (Nat.succ_pos m))).le
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (fun m ↦ mul_le_mul_of_nonneg_right (hC (m + 1) (Nat.le_add_left 1 m))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    hshift

private lemma tsum_heavyTail_unnormalized_pos {L : ℝ → ℝ} (hL_pos : ∀ x > 0, 0 < L x)
    (hL_bdd : ∃ C > 0, ∀ n : ℕ, 1 ≤ n → L (n : ℝ) ≤ C) {α : ℝ} (hα : 0 < α) :
    0 < ∑' m : ℕ, L ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-(1 + α)) := by
  have hsum := summable_heavyTail_unnormalized hL_pos hL_bdd hα
  have h0 : 0 < L (((0 + 1 : ℕ) : ℝ)) * (((0 + 1 : ℕ) : ℝ)) ^ (-(1 + α)) :=
    mul_pos (hL_pos _ (by norm_num)) (Real.rpow_pos_of_pos (by norm_num) _)
  exact lt_of_lt_of_le h0 <| hsum.le_tsum 0 fun m _ ↦
    mul_nonneg (hL_pos _ (Nat.cast_pos.mpr (Nat.succ_pos m))).le
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Under positive bounded-above slow-variation hypotheses ($L(x) > 0$ for $x > 0$ and
$L(n) \le C$ for $n \ge 1$) and $\alpha > 0$, the heavy-tailed kernel $p_{L,\alpha}(n)$ is
strictly positive at every integer $n \ge 1$. -/
theorem heavyTailRenewalKernel_pos {L : ℝ → ℝ} (hL_pos : ∀ x > 0, 0 < L x)
    (hL_bdd : ∃ C > 0, ∀ n : ℕ, 1 ≤ n → L (n : ℝ) ≤ C) {α : ℝ} (hα : 0 < α)
    {n : ℕ} (hn : 1 ≤ n) :
    0 < heavyTailRenewalKernel L α n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [heavyTailRenewalKernel_of_pos L α hn]
  exact div_pos (mul_pos (hL_pos (n : ℝ) hn_pos) (Real.rpow_pos_of_pos hn_pos _))
    (tsum_heavyTail_unnormalized_pos hL_pos hL_bdd hα)

/-- Under $L(x) > 0$ ($x > 0$), $L(n) \le C$ ($n \ge 1$), and $\alpha > 0$, the canonical
heavy-tailed kernel $p_{L,\alpha}$ is a proper discrete renewal kernel. -/
theorem isProperDiscreteRenewalKernel_heavyTailRenewalKernel {L : ℝ → ℝ}
    (hL_pos : ∀ x > 0, 0 < L x) (hL_bdd : ∃ C > 0, ∀ n : ℕ, 1 ≤ n → L (n : ℝ) ≤ C)
    {α : ℝ} (hα : 0 < α) :
    IsProperDiscreteRenewalKernel (heavyTailRenewalKernel L α) := by
  have hsum_u := summable_heavyTail_unnormalized hL_pos hL_bdd hα
  have hden_pos := tsum_heavyTail_unnormalized_pos hL_pos hL_bdd hα
  have hsum_succ : Summable (fun n : ℕ ↦ heavyTailRenewalKernel L α (n + 1)) :=
    hsum_u.div_const _
  have htsum_succ : (∑' n : ℕ, heavyTailRenewalKernel L α (n + 1)) = 1 := by
    simp only [heavyTailRenewalKernel_succ, tsum_div_const]
    exact div_self hden_pos.ne'
  have hsum : Summable (heavyTailRenewalKernel L α) :=
    (_root_.summable_nat_add_iff 1).mp hsum_succ
  have htsum : ∑' n : ℕ, heavyTailRenewalKernel L α n = 1 := by
    rw [hsum.tsum_eq_zero_add, heavyTailRenewalKernel_zero, zero_add, htsum_succ]
  rw [isProperDiscreteRenewalKernel_iff, isDiscreteRenewalKernel_iff_succ]
  exact ⟨⟨heavyTailRenewalKernel_zero L α,
    fun n ↦ (heavyTailRenewalKernel_pos hL_pos hL_bdd hα (Nat.le_add_left 1 n)).le,
    hsum_succ, htsum_succ.le⟩, htsum⟩

/-- Under $L(x) > 0$ ($x > 0$), $L(n) \le C$ ($n \ge 1$), and $\alpha > 0$, the Cramér-tilted
variance of $p_{L,\alpha}$ is strictly positive at every $b < 0$. -/
theorem cramerTiltedVariance_heavyTailRenewalKernel_pos {L : ℝ → ℝ}
    (hL_pos : ∀ x > 0, 0 < L x) (hL_bdd : ∃ C > 0, ∀ n : ℕ, 1 ≤ n → L (n : ℝ) ≤ C)
    {α : ℝ} (hα : 0 < α) {b : ℝ} (hb : b < 0) :
    0 < cramerTiltedVariance (heavyTailRenewalKernel L α) b := by
  have hp := isProperDiscreteRenewalKernel_heavyTailRenewalKernel hL_pos hL_bdd hα
  exact cramerTiltedVariance_pos_of_ne hp.nonneg hp.summable (by omega : (1 : ℕ) ≠ 2)
    (heavyTailRenewalKernel_pos hL_pos hL_bdd hα le_rfl)
    (heavyTailRenewalKernel_pos hL_pos hL_bdd hα (by omega)) hb

/-- Under $L(x) > 0$ ($x > 0$), $L(n) \le C$ ($n \ge 1$), and $\alpha > 0$, the cumulant
generating function $\Lambda_{p_{L,\alpha}}$ is strictly convex on $(-\infty, 0)$. -/
theorem strictConvexOn_discreteCumulantGen_heavyTailRenewalKernel {L : ℝ → ℝ}
    (hL_pos : ∀ x > 0, 0 < L x) (hL_bdd : ∃ C > 0, ∀ n : ℕ, 1 ≤ n → L (n : ℝ) ≤ C)
    {α : ℝ} (hα : 0 < α) :
    StrictConvexOn ℝ (Set.Iio 0) (discreteCumulantGen (heavyTailRenewalKernel L α)) := by
  have hp := isProperDiscreteRenewalKernel_heavyTailRenewalKernel hL_pos hL_bdd hα
  exact strictConvexOn_discreteCumulantGen hp.nonneg hp.summable
    (by rw [hp.tsum_eq_one]; exact zero_lt_one)
    fun _ hb ↦ cramerTiltedVariance_heavyTailRenewalKernel_pos hL_pos hL_bdd hα hb

/-- The pure zeta power-law kernel $p_{1, \alpha}$ ($\alpha > 0$) is a proper discrete renewal
kernel. -/
theorem isProperDiscreteRenewalKernel_heavyTailRenewalKernel_const_one {α : ℝ} (hα : 0 < α) :
    IsProperDiscreteRenewalKernel (heavyTailRenewalKernel (fun _ ↦ 1) α) :=
  isProperDiscreteRenewalKernel_heavyTailRenewalKernel (fun _ _ ↦ zero_lt_one)
    ⟨1, zero_lt_one, fun _ _ ↦ le_rfl⟩ hα

/-- The pure zeta power-law kernel $p_{1, \alpha}$ ($\alpha > 0$) has strictly convex cumulant
generating function on $(-\infty, 0)$. -/
theorem strictConvexOn_discreteCumulantGen_heavyTailRenewalKernel_const_one {α : ℝ}
    (hα : 0 < α) :
    StrictConvexOn ℝ (Set.Iio 0)
      (discreteCumulantGen (heavyTailRenewalKernel (fun _ ↦ 1) α)) :=
  strictConvexOn_discreteCumulantGen_heavyTailRenewalKernel (fun _ _ ↦ zero_lt_one)
    ⟨1, zero_lt_one, fun _ _ ↦ le_rfl⟩ hα

/-! ### Truncated tilted tail-moment decompositions and filtered asymptotics -/

private lemma summable_expTailMoment_term {p : ℕ → ℝ} (hp : ∀ t, 0 ≤ p t) (hsum : Summable p)
    (k : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (A : ℝ) :
    Summable
      (fun t : ℕ ↦ if A < (t : ℝ) then (t : ℝ) ^ k * p t * Real.exp (-ξ * (t : ℝ)) else 0) :=
  Summable.of_nonneg_of_le
    (fun t ↦ expTailMoment_term_nonneg (hp t) k ξ A)
    (fun t ↦ by
      split_ifs
      · exact le_rfl
      · exact pow_mul_exp_nonneg (hp t) k (-ξ))
    (summable_pow_mul_exp hp hsum k (neg_lt_zero.mpr hξ))

private lemma tsum_pow_truncated_add_expTailMoment {p : ℕ → ℝ} (hp : ∀ t, 0 ≤ p t)
    (hsum : Summable p) (k : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (A : ℝ) :
    (∑' t : ℕ, (t : ℝ) ^ k * truncatedRenewalKernel p A t * Real.exp (-ξ * (t : ℝ))) +
        expTailMoment p k ξ A =
      ∑' t : ℕ, (t : ℝ) ^ k * p t * Real.exp (-ξ * (t : ℝ)) := by
  have hfull : Summable (fun t : ℕ ↦ (t : ℝ) ^ k * p t * Real.exp (-ξ * (t : ℝ))) :=
    summable_pow_mul_exp hp hsum k (neg_lt_zero.mpr hξ)
  have htrunc : Summable
      (fun t : ℕ ↦ (t : ℝ) ^ k * truncatedRenewalKernel p A t * Real.exp (-ξ * (t : ℝ))) :=
    Summable.of_nonneg_of_le
      (fun t ↦ pow_mul_exp_nonneg (truncatedRenewalKernel_nonneg hp A t) k (-ξ))
      (fun t ↦ mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (truncatedRenewalKernel_le hp A t)
          (pow_nonneg (Nat.cast_nonneg t) k))
        (Real.exp_pos _).le)
      hfull
  have htail := summable_expTailMoment_term hp hsum k hξ A
  rw [expTailMoment_apply, ← htrunc.tsum_add htail]
  refine tsum_congr fun t ↦ ?_
  rw [truncatedRenewalKernel_apply]
  by_cases hle : (t : ℝ) ≤ A
  · have hnotlt : ¬ A < (t : ℝ) := not_lt.mpr hle
    simp [hle, hnotlt]
  · have hlt : A < (t : ℝ) := not_le.mp hle
    simp [hle, hlt]

private lemma discreteMomentGen_mul_cramerTiltedMean {q : ℕ → ℝ} (hq : ∀ t, 0 ≤ q t)
    (hsum : Summable q) {b : ℝ} (hb : b ≤ 0) :
    discreteMomentGen q b * cramerTiltedMean q b =
      ∑' t : ℕ, (t : ℝ) * q t * Real.exp (b * (t : ℝ)) := by
  by_cases hZ : discreteMomentGen q b = 0
  · rw [hZ, zero_mul]
    have hsum_q := summable_mul_exp_of_nonpos hq hsum hb
    have hterm_zero (t : ℕ) : q t * Real.exp (b * (t : ℝ)) = 0 := by
      refine le_antisymm ?_ (mul_nonneg (hq t) (Real.exp_pos _).le)
      have hle := hsum_q.le_tsum t fun m _ ↦ mul_nonneg (hq m) (Real.exp_pos _).le
      rwa [← discreteMomentGen_apply, hZ] at hle
    simp_rw [mul_assoc, hterm_zero, mul_zero, tsum_zero]
  · rw [cramerTiltedMean_apply]
    exact mul_div_cancel₀ _ hZ

/-- Zeroth-order truncated moment generating decomposition: for any pointwise nonnegative summable
sequence $p$, any $\xi > 0$, and any cutoff $A \in \mathbb{R}$,
$Z_{p_{\le A}}(-\xi) + \mathcal{T}_{p, 0}(\xi, A) = Z_p(-\xi)$. -/
theorem discreteMomentGen_truncatedRenewalKernel_add_expTailMoment {p : ℕ → ℝ}
    (hp : ∀ t, 0 ≤ p t) (hsum : Summable p) {ξ : ℝ} (hξ : 0 < ξ) (A : ℝ) :
    discreteMomentGen (truncatedRenewalKernel p A) (-ξ) + expTailMoment p 0 ξ A =
      discreteMomentGen p (-ξ) := by
  simpa [discreteMomentGen_apply] using tsum_pow_truncated_add_expTailMoment hp hsum 0 hξ A

/-- First-order truncated tilted-mean decomposition: for any pointwise nonnegative summable
sequence $p$, any $\xi > 0$, and any cutoff $A \in \mathbb{R}$,
$Z_{p_{\le A}}(-\xi)\,\mu_{-\xi}(p_{\le A}) + \mathcal{T}_{p, 1}(\xi, A)
= Z_p(-\xi)\,\mu_{-\xi}(p)$. -/
theorem discreteMomentGen_mul_cramerTiltedMean_truncated_add_expTailMoment {p : ℕ → ℝ}
    (hp : ∀ t, 0 ≤ p t) (hsum : Summable p) {ξ : ℝ} (hξ : 0 < ξ) (A : ℝ) :
    discreteMomentGen (truncatedRenewalKernel p A) (-ξ) *
        cramerTiltedMean (truncatedRenewalKernel p A) (-ξ) + expTailMoment p 1 ξ A =
      discreteMomentGen p (-ξ) * cramerTiltedMean p (-ξ) := by
  have hsum_tr : Summable (truncatedRenewalKernel p A) :=
    Summable.of_nonneg_of_le (truncatedRenewalKernel_nonneg hp A)
      (truncatedRenewalKernel_le hp A) hsum
  have hb : -ξ ≤ 0 := (neg_lt_zero.mpr hξ).le
  rw [discreteMomentGen_mul_cramerTiltedMean (truncatedRenewalKernel_nonneg hp A) hsum_tr hb,
    discreteMomentGen_mul_cramerTiltedMean hp hsum hb]
  simpa using tsum_pow_truncated_add_expTailMoment hp hsum 1 hξ A

/-- Mean-shift identity under truncation: for any pointwise nonnegative summable sequence $p$,
$\xi > 0$, and $A \in \mathbb{R}$, whenever $Z_{p_{\le A}}(-\xi) \ne 0$ and
$l\,\mu_{-\xi}(p) = n$, one has
$n - l\,\mu_{-\xi}(p_{\le A})
= \bigl(l\,\mathcal{T}_{p, 1}(\xi, A) - n\,\mathcal{T}_{p, 0}(\xi, A)\bigr) /
Z_{p_{\le A}}(-\xi)$. -/
theorem sub_mul_cramerTiltedMean_truncatedRenewalKernel_eq_div {p : ℕ → ℝ}
    (hp : ∀ t, 0 ≤ p t) (hsum : Summable p) {ξ : ℝ} (hξ : 0 < ξ) (A : ℝ) {l n : ℝ}
    (hZ : discreteMomentGen (truncatedRenewalKernel p A) (-ξ) ≠ 0)
    (hln : l * cramerTiltedMean p (-ξ) = n) :
    n - l * cramerTiltedMean (truncatedRenewalKernel p A) (-ξ) =
      (l * expTailMoment p 1 ξ A - n * expTailMoment p 0 ξ A) /
        discreteMomentGen (truncatedRenewalKernel p A) (-ξ) := by
  have h0 := discreteMomentGen_truncatedRenewalKernel_add_expTailMoment hp hsum hξ A
  have h1 := discreteMomentGen_mul_cramerTiltedMean_truncated_add_expTailMoment hp hsum hξ A
  rw [eq_div_iff hZ]
  calc
    (n - l * cramerTiltedMean (truncatedRenewalKernel p A) (-ξ)) *
        discreteMomentGen (truncatedRenewalKernel p A) (-ξ)
      = n * (discreteMomentGen (truncatedRenewalKernel p A) (-ξ) + expTailMoment p 0 ξ A) -
          l * (discreteMomentGen (truncatedRenewalKernel p A) (-ξ) *
            cramerTiltedMean (truncatedRenewalKernel p A) (-ξ) + expTailMoment p 1 ξ A) +
          (l * expTailMoment p 1 ξ A - n * expTailMoment p 0 ξ A) := by ring
    _ = n * discreteMomentGen p (-ξ) -
          discreteMomentGen p (-ξ) * (l * cramerTiltedMean p (-ξ)) +
          (l * expTailMoment p 1 ξ A - n * expTailMoment p 0 ξ A) := by
        rw [h0, h1]; ring
    _ = l * expTailMoment p 1 ξ A - n * expTailMoment p 0 ξ A := by
        rw [hln]; ring

/-- Single-term lower bound on the zeroth exponential tail moment: for any pointwise nonnegative
summable sequence $p$, $\xi > 0$, and $A \in \mathbb{R}$, setting
$m_A = \lfloor \max(A, 0) \rfloor + 1$ gives $A < m_A$ and
$p(m_A) e^{-\xi m_A} \le \mathcal{T}_{p, 0}(\xi, A)$. -/
theorem lt_and_mul_exp_le_expTailMoment_zero {p : ℕ → ℝ} (hp : ∀ t, 0 ≤ p t)
    (hsum : Summable p) {ξ : ℝ} (hξ : 0 < ξ) (A : ℝ) :
    A < ((⌊max A 0⌋₊ + 1 : ℕ) : ℝ) ∧
      p (⌊max A 0⌋₊ + 1) * Real.exp (-ξ * ((⌊max A 0⌋₊ + 1 : ℕ) : ℝ)) ≤
        expTailMoment p 0 ξ A := by
  let mA : ℕ := ⌊max A 0⌋₊ + 1
  have hmA : A < (mA : ℝ) := by
    have hlt : max A 0 < (⌊max A 0⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (max A 0)
    exact (le_max_left A 0).trans_lt (by simpa [mA] using hlt)
  refine ⟨hmA, ?_⟩
  have htail := summable_expTailMoment_term hp hsum 0 hξ A
  rw [expTailMoment_apply]
  have hle := htail.le_tsum mA fun t _ ↦ expTailMoment_term_nonneg (hp t) 0 ξ A
  simpa only [hmA, ↓reduceIte, pow_zero, one_mul] using hle

/-- Single-term lower bound $p(\lfloor \max(A, 0) \rfloor + 1)
e^{-\xi(\lfloor \max(A, 0) \rfloor + 1)} \le \mathcal{T}_{p, 0}(\xi, A)$ for any pointwise
nonnegative summable sequence $p$, $\xi > 0$, and $A \in \mathbb{R}$. -/
theorem mul_exp_natFloor_add_one_le_expTailMoment_zero {p : ℕ → ℝ} (hp : ∀ t, 0 ≤ p t)
    (hsum : Summable p) {ξ : ℝ} (hξ : 0 < ξ) (A : ℝ) :
    p (⌊max A 0⌋₊ + 1) * Real.exp (-ξ * ((⌊max A 0⌋₊ + 1 : ℕ) : ℝ)) ≤
      expTailMoment p 0 ξ A :=
  (lt_and_mul_exp_le_expTailMoment_zero hp hsum hξ A).2

/-- Summability-free geometric upper bound on the zeroth exponential tail moment: for any sequence
$p : \mathbb{N} \to \mathbb{R}$ satisfying $0 \le p(t) \le 1$ for all $t \in \mathbb{N}$ (without
assuming summability of $p$), every $\xi > 0$, and every $A \ge 0$,
$\mathcal{T}_{p, 0}(\xi, A) \le e^{-\xi A} / (1 - e^{-\xi})$. -/
theorem expTailMoment_zero_le_exp_div {p : ℕ → ℝ} (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1)
    {ξ : ℝ} (hξ : 0 < ξ) {A : ℝ} (hA : 0 ≤ A) :
    expTailMoment p 0 ξ A ≤ Real.exp (-ξ * A) / (1 - Real.exp (-ξ)) := by
  let f : ℕ → ℝ := fun t ↦ if A < (t : ℝ) then (t : ℝ) ^ 0 * p t * Real.exp (-ξ * (t : ℝ)) else 0
  have hr_lt : Real.exp (-ξ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hξ)
  -- Step 1: Dominate `f` by a geometric series to establish summability.
  have hf_sum : Summable f := by
    refine Summable.of_nonneg_of_le (fun t ↦ expTailMoment_term_nonneg (hp t).1 0 ξ A)
      (fun t ↦ ?_) (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt)
    dsimp [f]
    have hexp : Real.exp (-ξ * (t : ℝ)) = (Real.exp (-ξ)) ^ t := by
      rw [← Real.exp_nat_mul, mul_comm]
    split_ifs
    · simp only [pow_zero, one_mul, hexp]
      exact (mul_le_mul_of_nonneg_right (hp t).2 (pow_nonneg (Real.exp_pos _).le t)).trans_eq
        (one_mul _)
    · exact pow_nonneg (Real.exp_pos _).le t
  -- Step 2: Shift the sum past `m = ⌊A⌋₊ + 1` where the prefix vanishes.
  let m : ℕ := ⌊A⌋₊ + 1
  have hsplit : (∑ i ∈ Finset.range m, f i) + ∑' j, f (j + m) = expTailMoment p 0 ξ A := by
    rw [expTailMoment_apply]
    exact hf_sum.sum_add_tsum_nat_add m
  have hinit : ∑ i ∈ Finset.range m, f i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_le : i ≤ ⌊A⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hnotlt : ¬ A < (i : ℝ) := not_lt.mpr ((Nat.cast_le.mpr hi_le).trans (Nat.floor_le hA))
    simp [f, hnotlt]
  rw [← hsplit, hinit, zero_add]
  -- Step 3: Compare termwise with the geometric series `e^{-ξ A} e^{-ξ j}`.
  have hgeom : HasSum (fun j : ℕ ↦ Real.exp (-ξ * A) * (Real.exp (-ξ)) ^ j)
      (Real.exp (-ξ * A) / (1 - Real.exp (-ξ))) := by
    simpa [div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left (Real.exp (-ξ * A))
  rw [← hgeom.tsum_eq]
  refine (hf_sum.comp_injective (add_left_injective m)).tsum_le_tsum (fun j ↦ ?_) hgeom.summable
  dsimp [f]
  have hm_gt : A < (m : ℝ) := by simpa [m] using Nat.lt_floor_add_one A
  have hjm_ge : A + (j : ℝ) ≤ ((j + m : ℕ) : ℝ) := by
    push_cast
    linarith
  split_ifs
  · simp only [pow_zero, one_mul]
    calc
      p (j + m) * Real.exp (-ξ * ((j + m : ℕ) : ℝ))
        ≤ 1 * Real.exp (-ξ * ((j + m : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (hp (j + m)).2 (Real.exp_pos _).le
      _ ≤ Real.exp (-ξ * (A + (j : ℝ))) := by
          rw [one_mul]
          exact Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp (-ξ * A) * (Real.exp (-ξ)) ^ j := by
          rw [mul_add, Real.exp_add, ← Real.exp_nat_mul, mul_comm (j : ℝ) (-ξ)]
  · exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (Real.exp_pos _).le j)

/-- Uniform filtered vanishing of exponential tail moments: if $p$ is pointwise nonnegative and
summable, $k \in \mathbb{N}$, $\xi_0 > 0$, and families $\xi_i \ge \xi_0$ and $A_i \to +\infty$
are indexed along a filter $F$, then $\mathcal{T}_{p, k}(\xi_i, A_i) \to 0$ along $F$. -/
theorem tendsto_expTailMoment_of_tendsto_atTop {I : Type*} {F : Filter I} {p : ℕ → ℝ}
    (hp : ∀ t, 0 ≤ p t) (hsum : Summable p) (k : ℕ) {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀)
    {ξ_fam A_fam : I → ℝ} (hξ : ∀ i, ξ₀ ≤ ξ_fam i) (hA : Tendsto A_fam F atTop) :
    Tendsto (fun i ↦ expTailMoment p k (ξ_fam i) (A_fam i)) F (𝓝 0) := by
  -- Step 1: Bound `expTailMoment p k (ξ_fam i) (A_fam i)` by `A_fam i⁻¹ * C` via `1 ≤ t / A_fam i`.
  have hdom : Summable (fun t : ℕ ↦ (t : ℝ) ^ (k + 1) * p t * Real.exp (-ξ₀ * (t : ℝ))) :=
    summable_pow_mul_exp hp hsum (k + 1) (neg_lt_zero.mpr hξ₀)
  let C : ℝ := ∑' t : ℕ, (t : ℝ) ^ (k + 1) * p t * Real.exp (-ξ₀ * (t : ℝ))
  have hupper_tendsto : Tendsto (fun i ↦ (A_fam i)⁻¹ * C) F (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hA).mul_const C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto
    (Eventually.of_forall fun i ↦ expTailMoment_nonneg hp k (ξ_fam i) (A_fam i)) ?_
  -- Step 2: Apply the termwise bound whenever `0 < A_fam i`.
  filter_upwards [hA.eventually_gt_atTop 0] with i hi_pos
  have hterm_le (t : ℕ) :
      (if A_fam i < (t : ℝ) then (t : ℝ) ^ k * p t * Real.exp (-ξ_fam i * (t : ℝ)) else 0) ≤
        (A_fam i)⁻¹ * ((t : ℝ) ^ (k + 1) * p t * Real.exp (-ξ₀ * (t : ℝ))) := by
    split_ifs with hAt
    · have h1 : 1 ≤ (A_fam i)⁻¹ * (t : ℝ) := by
        rw [← div_eq_inv_mul, one_le_div hi_pos]
        exact hAt.le
      have hexp : Real.exp (-ξ_fam i * (t : ℝ)) ≤ Real.exp (-ξ₀ * (t : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [neg_mul, neg_mul, neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_right (hξ i) (Nat.cast_nonneg t)
      calc
        (t : ℝ) ^ k * p t * Real.exp (-ξ_fam i * (t : ℝ))
          ≤ 1 * ((t : ℝ) ^ k * p t * Real.exp (-ξ₀ * (t : ℝ))) := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left hexp
              (mul_nonneg (pow_nonneg (Nat.cast_nonneg t) k) (hp t))
        _ ≤ ((A_fam i)⁻¹ * (t : ℝ)) * ((t : ℝ) ^ k * p t * Real.exp (-ξ₀ * (t : ℝ))) :=
            mul_le_mul_of_nonneg_right h1 (pow_mul_exp_nonneg (hp t) k (-ξ₀))
        _ = (A_fam i)⁻¹ * ((t : ℝ) ^ (k + 1) * p t * Real.exp (-ξ₀ * (t : ℝ))) := by
            rw [pow_succ]; ring
    · exact mul_nonneg (inv_nonneg.mpr hi_pos.le) (pow_mul_exp_nonneg (hp t) (k + 1) (-ξ₀))
  have hsum_i : Summable (fun t : ℕ ↦
      if A_fam i < (t : ℝ) then (t : ℝ) ^ k * p t * Real.exp (-ξ_fam i * (t : ℝ)) else 0) :=
    Summable.of_nonneg_of_le
      (fun t ↦ expTailMoment_term_nonneg (hp t) k (ξ_fam i) (A_fam i))
      hterm_le (hdom.mul_left (A_fam i)⁻¹)
  rw [expTailMoment_apply]
  exact (hsum_i.tsum_le_tsum hterm_le (hdom.mul_left (A_fam i)⁻¹)).trans_eq (tsum_mul_left)

/-- For any pointwise nonnegative summable sequence $p$, any $k \in \mathbb{N}$, and any decay
rate $\xi > 0$, the exponential tail moment $\mathcal{T}_{p, k}(\xi, A)$ tends to $0$ as
$A \to +\infty$. -/
theorem tendsto_expTailMoment_atTop {p : ℕ → ℝ} (hp : ∀ t, 0 ≤ p t) (hsum : Summable p)
    (k : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun A ↦ expTailMoment p k ξ A) atTop (𝓝 0) :=
  tendsto_expTailMoment_of_tendsto_atTop hp hsum k hξ (fun _ ↦ le_rfl) tendsto_id

end PaperLib.ProbabilityTheory
end
