module

public import PaperLib.Topology.MetricSpace.QuasiRectangularBMetricSpace.Basic
public import Mathlib.Order.LiminfLimsup

import Mathlib.Tactic

/-!
# Asymptotic Limit Bounds, Subsequence Extraction, and Non-Hausdorff QRB-MS Witness

This module extends `PaperLib.Topology.MetricSpace.QuasiRectangularBMetricSpace.Basic` with
quantitative asymptotic inequalities, directional non-Cauchy subsequence extraction, and the
canonical infinite complete asymmetric non-$b$-metric non-Hausdorff witness on `Bool ⊕ ℕ`:

1. **Asymptotic `liminf`/`limsup` inequalities**:
   Lower `liminf` and upper boundedness estimates along bidirectional convergent sequences and
   injective Cauchy sequences
   (`PaperLib.QuasiRectBMetric.IsQuasiRectBMetric.le_liminf_of_convergesTo`,
   `PaperLib.QuasiRectBMetric.IsQuasiRectBMetric.le_liminf_right_of_isCauchySeq`,
   `PaperLib.QuasiRectBMetric.IsQuasiRectBMetric.le_liminf_left_of_isCauchySeq`).
2. **Directional non-Cauchy subsequence extraction**:
   Quantitative $\varepsilon$-$\delta$ and `liminf`/`limsup` extraction lemmas
   `PaperLib.QuasiRectBMetric.exists_backward_nonCauchy_subseq` and
   `PaperLib.QuasiRectBMetric.exists_forward_nonCauchy_subseq` for injective sequences with
   vanishing one-step and two-step distances.
3. **Infinite complete asymmetric non-$b$-metric non-Hausdorff witness**:
   `PaperLib.QuasiRectBMetric.nonHausdorffAsymDist` on `Bool ⊕ ℕ` with constant $s = 2$,
   establishing asymmetry, failure of the $b$-triangle inequality for every $s \in \mathbb{R}$,
   bicompleteness and completeness, and bidirectional convergence of `Sum.inr` to both
   `Sum.inl false` and `Sum.inl true` while failing Cauchyness.

## Main definitions

- `PaperLib.QuasiRectBMetric.nonHausdorffAsymDist`.

## Main results

- `PaperLib.QuasiRectBMetric.IsQuasiRectBMetric.isBoundedUnder_ge`,
  `PaperLib.QuasiRectBMetric.IsQuasiRectBMetric.isBoundedUnder_le_of_convergesTo`,
  `PaperLib.QuasiRectBMetric.IsQuasiRectBMetric.le_liminf_of_convergesTo`,
  `PaperLib.QuasiRectBMetric.IsQuasiRectBMetric.isBoundedUnder_le_right_of_isCauchySeq`,
  `PaperLib.QuasiRectBMetric.IsQuasiRectBMetric.le_liminf_right_of_isCauchySeq`,
  `PaperLib.QuasiRectBMetric.IsQuasiRectBMetric.le_liminf_left_of_isCauchySeq`.
- `PaperLib.QuasiRectBMetric.exists_backward_nonCauchy_subseq`,
  `PaperLib.QuasiRectBMetric.exists_forward_nonCauchy_subseq`.
- `PaperLib.QuasiRectBMetric.isQuasiRectBMetric_nonHausdorffAsymDist`,
  `PaperLib.QuasiRectBMetric.nonHausdorffAsymDist_not_symm`,
  `PaperLib.QuasiRectBMetric.not_bmetric_nonHausdorffAsymDist`,
  `PaperLib.QuasiRectBMetric.isBicomplete_nonHausdorffAsymDist`,
  `PaperLib.QuasiRectBMetric.isComplete_nonHausdorffAsymDist`,
  `PaperLib.QuasiRectBMetric.convergesTo_nonHausdorffAsymDist_inl`,
  `PaperLib.QuasiRectBMetric.not_isCauchySeq_nonHausdorffAsymDist_inr`.

## References

- R. George, S. Radenović, K. P. Reshma, and S. Shukla, *Rectangular $b$-metric space and
  contraction principles*, J. Nonlinear Sci. Appl. 8 (2015), DOI `10.22436/jnsa.008.06.11`.
- J. R. Roshan, V. Parvaneh, and Z. Kadelburg, *New fixed point results in $b$-rectangular metric
  spaces*, Nonlinear Anal. Model. Control 21 (2016), DOI `10.15388/na.2016.5.4`.
- A. Kari, M. Rossafi, E. M. Marhrani, and M. Aamri, *New Fixed Point Theorems for
  $\theta$-$\phi$-Contraction on Rectangular $b$-Metric Spaces*, Abstract and Applied Analysis
  2020 (2020), DOI `10.1155/2020/8833214`.
- I. R. Sarma, J. M. Rao, and S. S. Rao, *Contractions over generalized metric spaces*,
  J. Nonlinear Sci. Appl. 2 (2009), DOI `10.22436/jnsa.002.03.06`.
- A. Branciari, *A fixed point theorem of Banach-Caccioppoli type on a class of generalized metric
  spaces*, Publ. Math. Debrecen 57 (2000), DOI `10.5486/pmd.2000.2133`.
- W. Kirk and N. Shahzad, *Fixed Point Theory in Distance Spaces*, Springer, 2014,
  DOI `10.1007/978-3-319-10927-5`, ISBN `978-3-319-10926-8`.
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.QuasiRectBMetric

/-! ### Asymptotic `liminf`/`limsup` Inequalities -/

section AsymptoticBounds

variable {X : Type*}

/-- Every sequence of distances $\rho(x_n, y_n)$ in a quasi-rectangular $b$-metric space is
bounded below by $0$. -/
theorem IsQuasiRectBMetric.isBoundedUnder_ge {s : ℝ} {ρ : X → X → ℝ}
    (hρ : IsQuasiRectBMetric s ρ) (x y : ℕ → X) :
    IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ρ (x n) (y n)) :=
  ⟨0, eventually_atTop.mpr ⟨0, fun n _ ↦ hρ.nonneg (x n) (y n)⟩⟩

/-- Along two convergent sequences $x_n \to a$ and $y_n \to b$ with $a \ne b$ and eventually
$x_n \ne a$, $y_n \ne b$, the sequence $\rho(x_n, y_n)$ is eventually bounded above. -/
theorem IsQuasiRectBMetric.isBoundedUnder_le_of_convergesTo {s : ℝ} {ρ : X → X → ℝ}
    (hρ : IsQuasiRectBMetric s ρ) {x y : ℕ → X} {a b : X}
    (hx : ConvergesTo ρ x a) (hy : ConvergesTo ρ y b) (hab : a ≠ b)
    (hxa : ∀ᶠ n in atTop, x n ≠ a) (hyb : ∀ᶠ n in atTop, y n ≠ b) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ρ (x n) (y n)) := by
  have hpos1 : 0 < min 1 (ρ a b) := lt_min zero_lt_one (hρ.pos_of_ne hab)
  have hpos2 : 0 < min 1 (ρ a b) := lt_min zero_lt_one (hρ.pos_of_ne hab)
  rcases (hρ.backwardConvergesTo_iff_eps.mp hx.2) (min 1 (ρ a b)) hpos1 with ⟨N₁, hN₁⟩
  rcases (hρ.forwardConvergesTo_iff_eps.mp hy.1) (min 1 (ρ a b)) hpos2 with ⟨N₂, hN₂⟩
  rcases (hρ.forwardConvergesTo_iff_eps.mp hx.1) (ρ a b) (hρ.pos_of_ne hab) with ⟨N₃, hN₃⟩
  rcases (hρ.backwardConvergesTo_iff_eps.mp hy.2) (ρ a b) (hρ.pos_of_ne hab) with ⟨N₄, hN₄⟩
  rcases eventually_atTop.mp hxa with ⟨N₅, hN₅⟩
  rcases eventually_atTop.mp hyb with ⟨N₆, hN₆⟩
  refine ⟨s * (1 + ρ a b + 1), eventually_atTop.mpr
    ⟨max (max (max N₁ N₂) (max N₃ N₄)) (max N₅ N₆), fun n hn ↦ ?_⟩⟩
  have hn1234 : max (max N₁ N₂) (max N₃ N₄) ≤ n := (le_max_left _ _).trans hn
  have hn1 : N₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn1234
  have hn2 : N₂ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn1234
  have hn3 : N₃ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn1234
  have hn4 : N₄ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn1234
  have hn5 : N₅ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn6 : N₆ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hxnb : x n ≠ b := fun heq ↦ by
    have hlt := hN₃ n hn3
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  have hyna : y n ≠ a := fun heq ↦ by
    have hlt := hN₄ n hn4
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  have hrect := hρ.rect (hN₅ n hn5).symm hyna.symm hxnb.symm (hN₆ n hn6).symm hab
  have h1 : ρ (x n) a < 1 := (hN₁ n hn1).trans_le (min_le_left _ _)
  have h2 : ρ b (y n) < 1 := (hN₂ n hn2).trans_le (min_le_left _ _)
  have hs := hρ.s_nonneg
  have hsum : ρ (x n) a + ρ a b + ρ b (y n) ≤ 1 + ρ a b + 1 := by linarith
  exact hrect.trans (mul_le_mul_of_nonneg_left hsum hs)

/-- Lower `liminf` bound along two convergent sequences: if $x_n \to a$ and $y_n \to b$
bidirectionally with $a \ne b$, and eventually $x_n \ne a$, $y_n \ne b$, and $x_n \ne y_n$, then
$\frac{1}{s}\rho(a, b) \le \liminf_{n \to \infty} \rho(x_n, y_n) \le
\limsup_{n \to \infty} \rho(x_n, y_n)$. -/
theorem IsQuasiRectBMetric.le_liminf_of_convergesTo {s : ℝ} {ρ : X → X → ℝ}
    (hρ : IsQuasiRectBMetric s ρ) {x y : ℕ → X} {a b : X}
    (hx : ConvergesTo ρ x a) (hy : ConvergesTo ρ y b) (hab : a ≠ b)
    (hxa : ∀ᶠ n in atTop, x n ≠ a) (hyb : ∀ᶠ n in atTop, y n ≠ b)
    (hxy : ∀ᶠ n in atTop, x n ≠ y n) :
    (1 / s) * ρ a b ≤ liminf (fun n ↦ ρ (x n) (y n)) atTop ∧
      liminf (fun n ↦ ρ (x n) (y n)) atTop ≤ limsup (fun n ↦ ρ (x n) (y n)) atTop := by
  have hbdd_le := hρ.isBoundedUnder_le_of_convergesTo hx hy hab hxa hyb
  have hbdd_ge := hρ.isBoundedUnder_ge x y
  have hcobdd_ge : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ρ (x n) (y n)) :=
    hbdd_le.isCobounded_ge
  refine ⟨?_, liminf_le_limsup hbdd_le hbdd_ge⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hδ1 : 0 < min (ε / 2) (ρ a b) := lt_min (half_pos hε) (hρ.pos_of_ne hab)
  rcases (hρ.forwardConvergesTo_iff_eps.mp hx.1) _ hδ1 with ⟨N₁, hN₁⟩
  rcases (hρ.backwardConvergesTo_iff_eps.mp hy.2) _ hδ1 with ⟨N₂, hN₂⟩
  rcases eventually_atTop.mp hxy with ⟨N₃, hN₃⟩
  rcases eventually_atTop.mp hxa with ⟨N₄, hN₄⟩
  rcases eventually_atTop.mp hyb with ⟨N₅, hN₅⟩
  have hev : ∀ᶠ n in atTop, (1 / s) * ρ a b - ε ≤ ρ (x n) (y n) := by
    refine eventually_atTop.mpr ⟨max (max (max N₁ N₂) N₃) (max N₄ N₅), fun n hn ↦ ?_⟩
    have hn123 : max (max N₁ N₂) N₃ ≤ n := (le_max_left _ _).trans hn
    have hn1 : N₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn123
    have hn2 : N₂ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn123
    have hn3 : N₃ ≤ n := (le_max_right _ _).trans hn123
    have hn4 : N₄ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hn5 : N₅ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have hxnb : x n ≠ b := fun heq ↦ by
      have hlt := (hN₁ n hn1).trans_le (min_le_right _ _)
      rw [heq] at hlt
      exact lt_irrefl _ hlt
    have hyna : y n ≠ a := fun heq ↦ by
      have hlt := (hN₂ n hn2).trans_le (min_le_right _ _)
      rw [heq] at hlt
      exact lt_irrefl _ hlt
    have hrect := hρ.rect (hN₄ n hn4) hxnb hyna (hN₅ n hn5) (hN₃ n hn3)
    have h1 : ρ a (x n) < ε / 2 := (hN₁ n hn1).trans_le (min_le_left _ _)
    have h2 : ρ (y n) b < ε / 2 := (hN₂ n hn2).trans_le (min_le_left _ _)
    have hdiv : (1 / s) * ρ a b ≤ ρ a (x n) + ρ (x n) (y n) + ρ (y n) b := by
      rw [one_div_mul_eq_div, div_le_iff₀ hρ.pos]
      linarith
    linarith
  have hle := le_liminf_of_le hcobdd_ge hev
  linarith

private lemma eventually_ne_of_pairwise_ne {x : ℕ → X}
    (hinj : ∀ m n, m ≠ n → x m ≠ x n) (a : X) : ∀ᶠ n in atTop, x n ≠ a := by
  by_cases hex : ∃ k, x k = a
  · rcases hex with ⟨k, rfl⟩
    exact eventually_atTop.mpr ⟨k + 1, fun n hn hnk ↦ hinj n k (by omega) hnk⟩
  · push Not at hex
    exact Eventually.of_forall hex

/-- Boundedness above of $\rho(x_n, y)$ along an injective Cauchy sequence $x_n \to a$. -/
theorem IsQuasiRectBMetric.isBoundedUnder_le_right_of_isCauchySeq {s : ℝ} {ρ : X → X → ℝ}
    (hρ : IsQuasiRectBMetric s ρ) {x : ℕ → X} (hcx : IsCauchySeq ρ x)
    (hinj : ∀ m n, m ≠ n → x m ≠ x n) {a y : X} (hx : ConvergesTo ρ x a) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ρ (x n) y) := by
  rcases hcx 1 zero_lt_one with ⟨N₁, hN₁⟩
  rcases (hρ.backwardConvergesTo_iff_eps.mp hx.2) 1 zero_lt_one with ⟨N₂, hN₂⟩
  rcases eventually_atTop.mp (eventually_ne_of_pairwise_ne hinj a) with ⟨N₃, hN₃⟩
  rcases eventually_atTop.mp (eventually_ne_of_pairwise_ne hinj y) with ⟨N₄, hN₄⟩
  refine ⟨s * (1 + 1 + ρ a y), eventually_atTop.mpr
    ⟨max (max N₁ N₂) (max N₃ N₄), fun n hn ↦ ?_⟩⟩
  have hn1 : N₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn2 : N₂ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn3 : N₃ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn4 : N₄ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn1' : N₁ ≤ n + 1 := hn1.trans (Nat.le_succ n)
  have hn2' : N₂ ≤ n + 1 := hn2.trans (Nat.le_succ n)
  have hn3' : N₃ ≤ n + 1 := hn3.trans (Nat.le_succ n)
  have hn4' : N₄ ≤ n + 1 := hn4.trans (Nat.le_succ n)
  by_cases hay : a = y
  · subst hay
    have hlt := hN₂ n hn2
    have hbd : ρ (x n) a ≤ s * (1 + 1 + ρ a a) := by
      rw [hρ.self a]
      have hs1 : 1 ≤ s := hρ.one_le
      nlinarith
    exact hbd
  · have hrect := hρ.rect (hinj (n + 1) n (Nat.succ_ne_self n)) (hN₄ (n + 1) hn4')
      (hN₃ n hn3).symm hay (hN₃ (n + 1) hn3')
    have h1 : ρ (x n) (x (n + 1)) < 1 := hN₁ n (n + 1) hn1 hn1'
    have h2 : ρ (x (n + 1)) a < 1 := hN₂ (n + 1) hn2'
    have hs := hρ.s_nonneg
    have hsum : ρ (x n) (x (n + 1)) + ρ (x (n + 1)) a + ρ a y ≤ 1 + 1 + ρ a y := by linarith
    exact hrect.trans (mul_le_mul_of_nonneg_left hsum hs)

/-- Right-argument asymptotic `liminf` bound along an injective Cauchy sequence: if $(x_n)$ is
Cauchy with pairwise distinct terms, $x_n \to a$ bidirectionally, and $a \ne y$, then
$\frac{1}{s}\rho(a, y) \le \liminf_{n \to \infty} \rho(x_n, y) \le
\limsup_{n \to \infty} \rho(x_n, y)$. -/
theorem IsQuasiRectBMetric.le_liminf_right_of_isCauchySeq {s : ℝ} {ρ : X → X → ℝ}
    (hρ : IsQuasiRectBMetric s ρ) {x : ℕ → X} (hcx : IsCauchySeq ρ x)
    (hinj : ∀ m n, m ≠ n → x m ≠ x n) {a y : X} (hx : ConvergesTo ρ x a) (hay : a ≠ y) :
    (1 / s) * ρ a y ≤ liminf (fun n ↦ ρ (x n) y) atTop ∧
      liminf (fun n ↦ ρ (x n) y) atTop ≤ limsup (fun n ↦ ρ (x n) y) atTop := by
  have hbdd_le := hρ.isBoundedUnder_le_right_of_isCauchySeq hcx hinj hx (y := y)
  have hbdd_ge := hρ.isBoundedUnder_ge x (fun _ ↦ y)
  have hcobdd_ge : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ρ (x n) y) := hbdd_le.isCobounded_ge
  refine ⟨?_, liminf_le_limsup hbdd_le hbdd_ge⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hδ1 : 0 < min (ε / 2) (ρ a y) := lt_min (half_pos hε) (hρ.pos_of_ne hay)
  rcases hcx _ hδ1 with ⟨N₁, hN₁⟩
  rcases (hρ.forwardConvergesTo_iff_eps.mp hx.1) _ hδ1 with ⟨N₂, hN₂⟩
  rcases eventually_atTop.mp (eventually_ne_of_pairwise_ne hinj a) with ⟨N₃, hN₃⟩
  rcases eventually_atTop.mp (eventually_ne_of_pairwise_ne hinj y) with ⟨N₄, hN₄⟩
  have hev : ∀ᶠ n in atTop, (1 / s) * ρ a y - ε ≤ ρ (x n) y := by
    refine eventually_atTop.mpr ⟨max (max N₁ N₂) (max N₃ N₄), fun n hn ↦ ?_⟩
    have hn1 : N₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
    have hn2 : N₂ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
    have hn3 : N₃ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hn4 : N₄ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have hn1' : N₁ ≤ n + 1 := hn1.trans (Nat.le_succ n)
    have hn2' : N₂ ≤ n + 1 := hn2.trans (Nat.le_succ n)
    have hn3' : N₃ ≤ n + 1 := hn3.trans (Nat.le_succ n)
    have hn4' : N₄ ≤ n + 1 := hn4.trans (Nat.le_succ n)
    have hrect := hρ.rect (hN₃ (n + 1) hn3') (hN₄ (n + 1) hn4')
      (hN₃ n hn3) (hN₄ n hn4) (hinj (n + 1) n (Nat.succ_ne_self n))
    have h1 : ρ a (x (n + 1)) < ε / 2 := (hN₂ (n + 1) hn2').trans_le (min_le_left _ _)
    have h2 : ρ (x (n + 1)) (x n) < ε / 2 := (hN₁ (n + 1) n hn1' hn1).trans_le (min_le_left _ _)
    have hdiv : (1 / s) * ρ a y ≤ ρ a (x (n + 1)) + ρ (x (n + 1)) (x n) + ρ (x n) y := by
      rw [one_div_mul_eq_div, div_le_iff₀ hρ.pos]
      linarith
    linarith
  have hle := le_liminf_of_le hcobdd_ge hev
  linarith

/-- Left-argument asymptotic `liminf` bound along an injective Cauchy sequence: if $(x_n)$ is
Cauchy with pairwise distinct terms, $x_n \to a$ bidirectionally, and $y \ne a$, then
$\frac{1}{s}\rho(y, a) \le \liminf_{n \to \infty} \rho(y, x_n) \le
\limsup_{n \to \infty} \rho(y, x_n)$. -/
theorem IsQuasiRectBMetric.le_liminf_left_of_isCauchySeq {s : ℝ} {ρ : X → X → ℝ}
    (hρ : IsQuasiRectBMetric s ρ) {x : ℕ → X} (hcx : IsCauchySeq ρ x)
    (hinj : ∀ m n, m ≠ n → x m ≠ x n) {a y : X} (hx : ConvergesTo ρ x a) (hya : y ≠ a) :
    (1 / s) * ρ y a ≤ liminf (fun n ↦ ρ y (x n)) atTop ∧
      liminf (fun n ↦ ρ y (x n)) atTop ≤ limsup (fun n ↦ ρ y (x n)) atTop := by
  have hcx_dual : IsCauchySeq (fun u v ↦ ρ v u) x := fun ε hε ↦ by
    rcases hcx ε hε with ⟨N, hN⟩
    exact ⟨N, fun m n hm hn ↦ hN n m hn hm⟩
  exact hρ.dual.le_liminf_right_of_isCauchySeq hcx_dual hinj ⟨hx.2, hx.1⟩ hya.symm

end AsymptoticBounds

/-! ### Directional Non-Cauchy Subsequence Extraction -/

section NonCauchyExtraction

variable {X : Type*}

private lemma liminf_limsup_bounds_of_eventually_eps {f : ℕ → ℝ} {L U : ℝ}
    (hnn : ∀ k, 0 ≤ f k)
    (hL : ∀ δ > 0, ∀ᶠ k in atTop, L - δ ≤ f k)
    (hU : ∀ δ > 0, ∀ᶠ k in atTop, f k ≤ U + δ) :
    L ≤ liminf f atTop ∧ liminf f atTop ≤ limsup f atTop ∧ limsup f atTop ≤ U := by
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop f :=
    ⟨0, eventually_map.mpr (Eventually.of_forall hnn)⟩
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop f := ⟨U + 1, hU 1 zero_lt_one⟩
  refine ⟨?_, liminf_le_limsup hbdd_le hbdd_ge, ?_⟩
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hle := le_liminf_of_le hbdd_le.isCobounded_ge (hL δ hδ)
    linarith
  · exact le_of_forall_pos_le_add fun δ hδ ↦ limsup_le_of_le hbdd_ge.isCobounded_le (hU δ hδ)

/-- Backward non-Cauchy subsequence extraction: if $(X, \rho)$ is a quasi-rectangular $b$-metric
space with constant $s$, $(x_k)$ is injective with vanishing one-step distances in both
directions and vanishing backward two-step distances $\rho(x_{n + 2}, x_n) \to 0$, and $(x_k)$ is
not backward-Cauchy, then there exist $\varepsilon > 0$ and index sequences $k < n_k < m_k$ such
that eventually $\varepsilon \le \rho(x_{m_k}, x_{n_k})$,
$\rho(x_{m_k - 1}, x_{n_k}) < \varepsilon$, $n_k + 2 < m_k$, the `liminf`/`limsup` bounds hold for
$\rho(x_{m_k}, x_{n_k}) \in [\varepsilon, s\varepsilon]$,
$\rho(x_{m_k}, x_{n_k + 1}) \in [\varepsilon / s, s\varepsilon]$, and
$\rho(x_{m_k + 1}, x_{n_k + 1}) \in [\varepsilon / s, s^2 \varepsilon]$, and for every $\delta > 0$
eventually $\rho(x_{m_k}, x_{n_k}) \le s\varepsilon + \delta$,
$\varepsilon / s - \delta \le \rho(x_{m_k + 1}, x_{n_k + 1})$, and
$\rho(x_{m_k + 1}, x_{n_k + 1}) \le s^2 \varepsilon + \delta$. -/
theorem exists_backward_nonCauchy_subseq {s : ℝ} {ρ : X → X → ℝ}
    (hρ : IsQuasiRectBMetric s ρ) {x : ℕ → X} (hinj : Function.Injective x)
    (h01 : Tendsto (fun n ↦ ρ (x n) (x (n + 1))) atTop (𝓝 0))
    (h10 : Tendsto (fun n ↦ ρ (x (n + 1)) (x n)) atTop (𝓝 0))
    (h20 : Tendsto (fun n ↦ ρ (x (n + 2)) (x n)) atTop (𝓝 0))
    (hnb : ¬ BackwardCauchySeq ρ x) :
    ∃ ε > 0, ∃ m n : ℕ → ℕ, (∀ k, k < n k ∧ n k < m k) ∧
      (∀ᶠ k in atTop, ε ≤ ρ (x (m k)) (x (n k)) ∧
        ρ (x (m k - 1)) (x (n k)) < ε ∧ n k + 2 < m k) ∧
      (ε ≤ liminf (fun k ↦ ρ (x (m k)) (x (n k))) atTop ∧
        liminf (fun k ↦ ρ (x (m k)) (x (n k))) atTop ≤
          limsup (fun k ↦ ρ (x (m k)) (x (n k))) atTop ∧
        limsup (fun k ↦ ρ (x (m k)) (x (n k))) atTop ≤ s * ε) ∧
      (ε / s ≤ liminf (fun k ↦ ρ (x (m k)) (x (n k + 1))) atTop ∧
        liminf (fun k ↦ ρ (x (m k)) (x (n k + 1))) atTop ≤
          limsup (fun k ↦ ρ (x (m k)) (x (n k + 1))) atTop ∧
        limsup (fun k ↦ ρ (x (m k)) (x (n k + 1))) atTop ≤ s * ε) ∧
      (ε / s ≤ liminf (fun k ↦ ρ (x (m k + 1)) (x (n k + 1))) atTop ∧
        liminf (fun k ↦ ρ (x (m k + 1)) (x (n k + 1))) atTop ≤
          limsup (fun k ↦ ρ (x (m k + 1)) (x (n k + 1))) atTop ∧
        limsup (fun k ↦ ρ (x (m k + 1)) (x (n k + 1))) atTop ≤ s ^ 2 * ε) ∧
      (∀ δ > 0, ∀ᶠ k in atTop, ρ (x (m k)) (x (n k)) ≤ s * ε + δ ∧
        ε / s - δ ≤ ρ (x (m k + 1)) (x (n k + 1)) ∧
        ρ (x (m k + 1)) (x (n k + 1)) ≤ s ^ 2 * ε + δ) := by
  classical
  rw [backwardCauchySeq_iff] at hnb
  push Not at hnb
  rcases hnb with ⟨ε, hε, hbad⟩
  have hpair : ∀ k : ℕ, ∃ n : ℕ, k < n ∧ ∃ m : ℕ, n < m ∧ ε ≤ ρ (x m) (x n) := fun k ↦ by
    rcases hbad (k + 1) with ⟨m', n', hn', hnm', hge⟩
    refine ⟨n', hn', m', lt_of_le_of_ne hnm' ?_, hge⟩
    intro heq
    rw [heq, hρ.self (x m')] at hge
    linarith
  let n : ℕ → ℕ := fun k ↦ Classical.choose (hpair k)
  have hn_gt : ∀ k : ℕ, k < n k := fun k ↦ (Classical.choose_spec (hpair k)).1
  have hm_ex : ∀ k : ℕ, ∃ m : ℕ, n k < m ∧ ε ≤ ρ (x m) (x (n k)) := fun k ↦
    (Classical.choose_spec (hpair k)).2
  let m : ℕ → ℕ := fun k ↦ Nat.find (hm_ex k)
  have hm_gt : ∀ k : ℕ, n k < m k := fun k ↦ (Nat.find_spec (hm_ex k)).1
  have hm_ge : ∀ k : ℕ, ε ≤ ρ (x (m k)) (x (n k)) := fun k ↦ (Nat.find_spec (hm_ex k)).2
  have hm_pred : ∀ k : ℕ, ρ (x (m k - 1)) (x (n k)) < ε := fun k ↦ by
    by_cases hlt : n k < m k - 1
    · have hmin := Nat.find_min (hm_ex k) (Nat.sub_lt (Nat.zero_lt_of_lt (hm_gt k)) zero_lt_one)
      push Not at hmin
      exact hmin hlt
    · have heq : m k - 1 = n k := by have := hm_gt k; omega
      rw [heq, hρ.self (x (n k))]
      exact hε
  have tendsto_lt : ∀ {f : ℕ → ℝ} {η : ℝ}, Tendsto f atTop (𝓝 0) →
      (∀ j, 0 ≤ f j) → 0 < η → ∃ K, ∀ j ≥ K, f j < η := fun {f η} hf hnn hη ↦ by
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hf η hη
    exact ⟨K, fun j hj ↦ by have h := hK j hj; rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (hnn j)] at h⟩
  rcases tendsto_lt h10 (fun j ↦ hρ.nonneg _ _) hε with ⟨K₁, hK₁⟩
  rcases tendsto_lt h20 (fun j ↦ hρ.nonneg _ _) hε with ⟨K₂, hK₂⟩
  have hdiff2 : ∀ k, max K₁ K₂ ≤ k → n k + 2 < m k := fun k hk ↦ by
    have hn1 : K₁ ≤ n k := (le_max_left K₁ K₂).trans (hk.trans (hn_gt k).le)
    have hn2 : K₂ ≤ n k := (le_max_right K₁ K₂).trans (hk.trans (hn_gt k).le)
    have hm1 : m k ≠ n k + 1 := fun heq ↦ by
      have hge := hm_ge k; rw [heq] at hge; linarith [hK₁ (n k) hn1]
    have hm2 : m k ≠ n k + 2 := fun heq ↦ by
      have hge := hm_ge k; rw [heq] at hge; linarith [hK₂ (n k) hn2]
    have := hm_gt k; omega
  have h_ub_mn : ∀ δ > 0, ∀ᶠ k in atTop, ρ (x (m k)) (x (n k)) ≤ s * ε + δ := by
    intro δ hδ
    have hδ2s : 0 < δ / (2 * s) := div_pos hδ (mul_pos (by norm_num) hρ.pos)
    rcases tendsto_lt h01 (fun j ↦ hρ.nonneg _ _) hδ2s with ⟨M₁, hM₁⟩
    rcases tendsto_lt h20 (fun j ↦ hρ.nonneg _ _) hδ2s with ⟨M₂, hM₂⟩
    refine eventually_atTop.mpr ⟨max (max K₁ K₂) (max M₁ M₂), fun k hk ↦ ?_⟩
    have hn2m : n k + 2 < m k := hdiff2 k ((le_max_left _ _).trans hk)
    have hkm2 : k ≤ m k - 2 := by have := hn_gt k; omega
    have hM1_le : M₁ ≤ m k - 2 :=
      ((le_max_left M₁ M₂).trans (le_max_right _ _)).trans (hk.trans hkm2)
    have hM2_le : M₂ ≤ m k - 2 :=
      ((le_max_right M₁ M₂).trans (le_max_right _ _)).trans (hk.trans hkm2)
    have hrect := hρ.rect (hinj.ne (by omega : m k - 2 ≠ m k))
      (hinj.ne (by omega : m k - 2 ≠ n k)) (hinj.ne (by omega : m k - 1 ≠ m k))
      (hinj.ne (by omega : m k - 1 ≠ n k)) (hinj.ne (by omega : m k - 2 ≠ m k - 1))
    have ha1 : ρ (x (m k)) (x (m k - 2)) < δ / (2 * s) := by
      have hsub := hM₂ (m k - 2) hM2_le
      rwa [show m k - 2 + 2 = m k by omega] at hsub
    have ha2 : ρ (x (m k - 2)) (x (m k - 1)) < δ / (2 * s) := by
      have hsub := hM₁ (m k - 2) hM1_le
      rwa [show m k - 2 + 1 = m k - 1 by omega] at hsub
    have hsum : ρ (x (m k)) (x (m k - 2)) + ρ (x (m k - 2)) (x (m k - 1)) +
        ρ (x (m k - 1)) (x (n k)) < 2 * (δ / (2 * s)) + ε := by linarith [hm_pred k]
    have hmul := mul_lt_mul_of_pos_left hsum hρ.pos
    have hsne : s ≠ 0 := hρ.pos.ne'
    have heq : s * (2 * (δ / (2 * s)) + ε) = s * ε + δ := by field_simp [hsne]; ring
    linarith
  have h_lb_succ : ∀ δ > 0, ∀ᶠ k in atTop, ε / s - δ ≤ ρ (x (m k + 1)) (x (n k + 1)) := by
    intro δ hδ
    rcases tendsto_lt h01 (fun j ↦ hρ.nonneg _ _) (half_pos hδ) with ⟨M₃, hM₃⟩
    rcases tendsto_lt h10 (fun j ↦ hρ.nonneg _ _) (half_pos hδ) with ⟨M₄, hM₄⟩
    refine eventually_atTop.mpr ⟨max (max K₁ K₂) (max M₃ M₄), fun k hk ↦ ?_⟩
    have hn2m : n k + 2 < m k := hdiff2 k ((le_max_left _ _).trans hk)
    have hM3_le : M₃ ≤ m k :=
      ((le_max_left M₃ M₄).trans (le_max_right _ _)).trans
        (hk.trans ((hn_gt k).le.trans (hm_gt k).le))
    have hM4_le : M₄ ≤ n k :=
      ((le_max_right M₃ M₄).trans (le_max_right _ _)).trans (hk.trans (hn_gt k).le)
    have hrect := hρ.rect (hinj.ne (by omega : m k + 1 ≠ m k))
      (hinj.ne (by omega : m k + 1 ≠ n k)) (hinj.ne (by omega : n k + 1 ≠ m k))
      (hinj.ne (by omega : n k + 1 ≠ n k)) (hinj.ne (by omega : m k + 1 ≠ n k + 1))
    have hdiv : ε / s ≤ ρ (x (m k)) (x (m k + 1)) + ρ (x (m k + 1)) (x (n k + 1)) +
        ρ (x (n k + 1)) (x (n k)) := by
      rw [div_le_iff₀ hρ.pos]; linarith [hm_ge k]
    linarith [hM₃ (m k) hM3_le, hM₄ (n k) hM4_le]
  have h_ub_succ : ∀ δ > 0, ∀ᶠ k in atTop, ρ (x (m k + 1)) (x (n k + 1)) ≤ s ^ 2 * ε + δ := by
    intro δ hδ
    have hδ3s : 0 < δ / (3 * s) := div_pos hδ (mul_pos (by norm_num) hρ.pos)
    rcases eventually_atTop.mp (h_ub_mn _ hδ3s) with ⟨N_ub, hN_ub⟩
    rcases tendsto_lt h10 (fun j ↦ hρ.nonneg _ _) hδ3s with ⟨M₅, hM₅⟩
    rcases tendsto_lt h01 (fun j ↦ hρ.nonneg _ _) hδ3s with ⟨M₆, hM₆⟩
    refine eventually_atTop.mpr
      ⟨max (max K₁ K₂) (max N_ub (max M₅ M₆)), fun k hk ↦ ?_⟩
    have hn2m : n k + 2 < m k := hdiff2 k ((le_max_left _ _).trans hk)
    have hk_ub : N_ub ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk
    have hM5_le : M₅ ≤ m k :=
      (((le_max_left M₅ M₆).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (hk.trans ((hn_gt k).le.trans (hm_gt k).le))
    have hM6_le : M₆ ≤ n k :=
      (((le_max_right M₅ M₆).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (hk.trans (hn_gt k).le)
    have hrect := hρ.rect (hinj.ne (by omega : m k ≠ m k + 1))
      (hinj.ne (by omega : m k ≠ n k + 1)) (hinj.ne (by omega : n k ≠ m k + 1))
      (hinj.ne (by omega : n k ≠ n k + 1)) (hinj.ne (by omega : m k ≠ n k))
    have h1 : ρ (x (m k + 1)) (x (m k)) < δ / (3 * s) := hM₅ (m k) hM5_le
    have h2 : ρ (x (m k)) (x (n k)) ≤ s * ε + δ / (3 * s) := hN_ub k hk_ub
    have h3 : ρ (x (n k)) (x (n k + 1)) < δ / (3 * s) := hM₆ (n k) hM6_le
    have hsum : ρ (x (m k + 1)) (x (m k)) + ρ (x (m k)) (x (n k)) +
        ρ (x (n k)) (x (n k + 1)) ≤ s * ε + 3 * (δ / (3 * s)) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum hρ.s_nonneg
    have hsne : s ≠ 0 := hρ.pos.ne'
    have heq : s * (s * ε + 3 * (δ / (3 * s))) = s ^ 2 * ε + δ := by field_simp [hsne]
    linarith
  have h_lb_mn1 : ∀ δ > 0, ∀ᶠ k in atTop, ε / s - δ ≤ ρ (x (m k)) (x (n k + 1)) := by
    intro δ hδ
    rcases tendsto_lt h01 (fun j ↦ hρ.nonneg _ _) (half_pos hδ) with ⟨M₇, hM₇⟩
    rcases tendsto_lt h20 (fun j ↦ hρ.nonneg _ _) (half_pos hδ) with ⟨M₈, hM₈⟩
    refine eventually_atTop.mpr ⟨max (max K₁ K₂) (max M₇ M₈), fun k hk ↦ ?_⟩
    have hn2m : n k + 2 < m k := hdiff2 k ((le_max_left _ _).trans hk)
    have hM7_le : M₇ ≤ n k + 1 :=
      ((le_max_left M₇ M₈).trans (le_max_right _ _)).trans
        (hk.trans ((hn_gt k).le.trans (Nat.le_succ (n k))))
    have hM8_le : M₈ ≤ n k :=
      ((le_max_right M₇ M₈).trans (le_max_right _ _)).trans (hk.trans (hn_gt k).le)
    have hrect := hρ.rect (hinj.ne (by omega : n k + 1 ≠ m k))
      (hinj.ne (by omega : n k + 1 ≠ n k)) (hinj.ne (by omega : n k + 2 ≠ m k))
      (hinj.ne (by omega : n k + 2 ≠ n k)) (hinj.ne (by omega : n k + 1 ≠ n k + 2))
    have hdiv : ε / s ≤ ρ (x (m k)) (x (n k + 1)) + ρ (x (n k + 1)) (x (n k + 2)) +
        ρ (x (n k + 2)) (x (n k)) := by
      rw [div_le_iff₀ hρ.pos]; linarith [hm_ge k]
    linarith [hM₇ (n k + 1) hM7_le, hM₈ (n k) hM8_le]
  have h_ub_mn1 : ∀ δ > 0, ∀ᶠ k in atTop, ρ (x (m k)) (x (n k + 1)) ≤ s * ε + δ := by
    intro δ hδ
    have hδ2s : 0 < δ / (2 * s) := div_pos hδ (mul_pos (by norm_num) hρ.pos)
    rcases tendsto_lt h10 (fun j ↦ hρ.nonneg _ _) hδ2s with ⟨M₉, hM₉⟩
    rcases tendsto_lt h01 (fun j ↦ hρ.nonneg _ _) hδ2s with ⟨M₁₀, hM₁₀⟩
    refine eventually_atTop.mpr ⟨max (max K₁ K₂) (max M₉ M₁₀), fun k hk ↦ ?_⟩
    have hn2m : n k + 2 < m k := hdiff2 k ((le_max_left _ _).trans hk)
    have hkm1 : k ≤ m k - 1 := by have := hn_gt k; omega
    have hM9_le : M₉ ≤ m k - 1 :=
      ((le_max_left M₉ M₁₀).trans (le_max_right _ _)).trans (hk.trans hkm1)
    have hM10_le : M₁₀ ≤ n k :=
      ((le_max_right M₉ M₁₀).trans (le_max_right _ _)).trans (hk.trans (hn_gt k).le)
    have hrect := hρ.rect (hinj.ne (by omega : m k - 1 ≠ m k))
      (hinj.ne (by omega : m k - 1 ≠ n k + 1)) (hinj.ne (by omega : n k ≠ m k))
      (hinj.ne (by omega : n k ≠ n k + 1)) (hinj.ne (by omega : m k - 1 ≠ n k))
    have ha1 : ρ (x (m k)) (x (m k - 1)) < δ / (2 * s) := by
      have hsub := hM₉ (m k - 1) hM9_le
      rwa [show m k - 1 + 1 = m k by omega] at hsub
    have ha2 : ρ (x (n k)) (x (n k + 1)) < δ / (2 * s) := hM₁₀ (n k) hM10_le
    have hsum : ρ (x (m k)) (x (m k - 1)) + ρ (x (m k - 1)) (x (n k)) +
        ρ (x (n k)) (x (n k + 1)) < 2 * (δ / (2 * s)) + ε := by linarith [hm_pred k]
    have hmul := mul_lt_mul_of_pos_left hsum hρ.pos
    have hsne : s ≠ 0 := hρ.pos.ne'
    have heq : s * (2 * (δ / (2 * s)) + ε) = s * ε + δ := by field_simp [hsne]; ring
    linarith
  have hlim_mn := liminf_limsup_bounds_of_eventually_eps
    (fun k ↦ hρ.nonneg (x (m k)) (x (n k)))
    (fun δ hδ ↦ Eventually.of_forall fun k ↦ by linarith [hm_ge k]) h_ub_mn
  have hlim_mn1 := liminf_limsup_bounds_of_eventually_eps
    (fun k ↦ hρ.nonneg (x (m k)) (x (n k + 1))) h_lb_mn1 h_ub_mn1
  have hlim_succ := liminf_limsup_bounds_of_eventually_eps
    (fun k ↦ hρ.nonneg (x (m k + 1)) (x (n k + 1))) h_lb_succ h_ub_succ
  refine ⟨ε, hε, m, n, fun k ↦ ⟨hn_gt k, hm_gt k⟩,
    eventually_atTop.mpr ⟨max K₁ K₂, fun k hk ↦ ⟨hm_ge k, hm_pred k, hdiff2 k hk⟩⟩,
    hlim_mn, hlim_mn1, hlim_succ, fun δ hδ ↦ ?_⟩
  filter_upwards [h_ub_mn δ hδ, h_lb_succ δ hδ, h_ub_succ δ hδ] with k h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- Forward non-Cauchy subsequence extraction: dual version of
`PaperLib.QuasiRectBMetric.exists_backward_nonCauchy_subseq` for a sequence failing
`ForwardCauchySeq`. -/
theorem exists_forward_nonCauchy_subseq {s : ℝ} {ρ : X → X → ℝ}
    (hρ : IsQuasiRectBMetric s ρ) {x : ℕ → X} (hinj : Function.Injective x)
    (h01 : Tendsto (fun n ↦ ρ (x n) (x (n + 1))) atTop (𝓝 0))
    (h10 : Tendsto (fun n ↦ ρ (x (n + 1)) (x n)) atTop (𝓝 0))
    (h02 : Tendsto (fun n ↦ ρ (x n) (x (n + 2))) atTop (𝓝 0))
    (hnf : ¬ ForwardCauchySeq ρ x) :
    ∃ ε > 0, ∃ m n : ℕ → ℕ, (∀ k, k < n k ∧ n k < m k) ∧
      (∀ᶠ k in atTop, ε ≤ ρ (x (n k)) (x (m k)) ∧
        ρ (x (n k)) (x (m k - 1)) < ε ∧ n k + 2 < m k) ∧
      (ε ≤ liminf (fun k ↦ ρ (x (n k)) (x (m k))) atTop ∧
        liminf (fun k ↦ ρ (x (n k)) (x (m k))) atTop ≤
          limsup (fun k ↦ ρ (x (n k)) (x (m k))) atTop ∧
        limsup (fun k ↦ ρ (x (n k)) (x (m k))) atTop ≤ s * ε) ∧
      (ε / s ≤ liminf (fun k ↦ ρ (x (n k + 1)) (x (m k))) atTop ∧
        liminf (fun k ↦ ρ (x (n k + 1)) (x (m k))) atTop ≤
          limsup (fun k ↦ ρ (x (n k + 1)) (x (m k))) atTop ∧
        limsup (fun k ↦ ρ (x (n k + 1)) (x (m k))) atTop ≤ s * ε) ∧
      (ε / s ≤ liminf (fun k ↦ ρ (x (n k + 1)) (x (m k + 1))) atTop ∧
        liminf (fun k ↦ ρ (x (n k + 1)) (x (m k + 1))) atTop ≤
          limsup (fun k ↦ ρ (x (n k + 1)) (x (m k + 1))) atTop ∧
        limsup (fun k ↦ ρ (x (n k + 1)) (x (m k + 1))) atTop ≤ s ^ 2 * ε) ∧
      (∀ δ > 0, ∀ᶠ k in atTop, ρ (x (n k)) (x (m k)) ≤ s * ε + δ ∧
        ε / s - δ ≤ ρ (x (n k + 1)) (x (m k + 1)) ∧
        ρ (x (n k + 1)) (x (m k + 1)) ≤ s ^ 2 * ε + δ) :=
  exists_backward_nonCauchy_subseq hρ.dual hinj h10 h01 h02 hnf

end NonCauchyExtraction

/-! ### Infinite Complete Asymmetric Non-$b$-Metric Non-Hausdorff Witness (`Bool ⊕ ℕ`) -/

/-- Canonical infinite asymmetric quasi-rectangular $b$-metric on `Bool ⊕ ℕ` with constant $s = 2$:
$\rho(x, x) = 0$, $\rho(\mathrm{inl}(\mathrm{false}), \mathrm{inl}(\mathrm{true})) = 2$,
$\rho(\mathrm{inl}(\mathrm{true}), \mathrm{inl}(\mathrm{false})) = 1$,
$\rho(\mathrm{inr}(m), \mathrm{inr}(n)) = 2$ ($m \ne n$),
$\rho(\mathrm{inl}(b), \mathrm{inr}(n)) = 1 / (n + 2)$, and
$\rho(\mathrm{inr}(n), \mathrm{inl}(b)) = 2 / (n + 2)$. -/
@[expose]
noncomputable def nonHausdorffAsymDist : (Bool ⊕ ℕ) → (Bool ⊕ ℕ) → ℝ
  | Sum.inl false, Sum.inl true => 2
  | Sum.inl true, Sum.inl false => 1
  | Sum.inl _, Sum.inl _ => 0
  | Sum.inr m, Sum.inr n => if m = n then 0 else 2
  | Sum.inl _, Sum.inr n => 1 / ((n : ℝ) + 2)
  | Sum.inr n, Sum.inl _ => 2 / ((n : ℝ) + 2)

/-- Definitional unfolding of `PaperLib.QuasiRectBMetric.nonHausdorffAsymDist`. -/
lemma nonHausdorffAsymDist_def (x y : Bool ⊕ ℕ) :
    nonHausdorffAsymDist x y =
      match x, y with
      | Sum.inl false, Sum.inl true => 2
      | Sum.inl true, Sum.inl false => 1
      | Sum.inl _, Sum.inl _ => 0
      | Sum.inr m, Sum.inr n => if m = n then 0 else 2
      | Sum.inl _, Sum.inr n => 1 / ((n : ℝ) + 2)
      | Sum.inr n, Sum.inl _ => 2 / ((n : ℝ) + 2) := rfl

@[simp, grind =]
lemma nonHausdorffAsymDist_self (x : Bool ⊕ ℕ) : nonHausdorffAsymDist x x = 0 := by
  rcases x with (_ | _) | _ <;> simp [nonHausdorffAsymDist_def]

@[simp, grind =]
lemma nonHausdorffAsymDist_inl_false_true :
    nonHausdorffAsymDist (Sum.inl false) (Sum.inl true) = 2 := rfl

@[simp, grind =]
lemma nonHausdorffAsymDist_inl_true_false :
    nonHausdorffAsymDist (Sum.inl true) (Sum.inl false) = 1 := rfl

@[simp, grind =]
lemma nonHausdorffAsymDist_inr_inr (m n : ℕ) :
    nonHausdorffAsymDist (Sum.inr m) (Sum.inr n) = if m = n then 0 else 2 := rfl

@[simp, grind =]
lemma nonHausdorffAsymDist_inl_inr (b : Bool) (n : ℕ) :
    nonHausdorffAsymDist (Sum.inl b) (Sum.inr n) = 1 / ((n : ℝ) + 2) := by
  cases b <;> rfl

@[simp, grind =]
lemma nonHausdorffAsymDist_inr_inl (n : ℕ) (b : Bool) :
    nonHausdorffAsymDist (Sum.inr n) (Sum.inl b) = 2 / ((n : ℝ) + 2) := by
  cases b <;> rfl

private lemma nonHausdorffAsymDist_nonneg (x y : Bool ⊕ ℕ) :
    0 ≤ nonHausdorffAsymDist x y := by
  rcases x with (b₁ | m) <;> rcases y with (b₂ | n)
  · cases b₁ <;> cases b₂ <;> norm_num [nonHausdorffAsymDist_def]
  · simp only [nonHausdorffAsymDist_inl_inr]; positivity
  · simp only [nonHausdorffAsymDist_inr_inl]; positivity
  · simp only [nonHausdorffAsymDist_inr_inr]; split_ifs <;> norm_num

private lemma nonHausdorffAsymDist_le_two (x y : Bool ⊕ ℕ) :
    nonHausdorffAsymDist x y ≤ 2 := by
  rcases x with (b₁ | m) <;> rcases y with (b₂ | n)
  · cases b₁ <;> cases b₂ <;> norm_num [nonHausdorffAsymDist_def]
  · simp only [nonHausdorffAsymDist_inl_inr]
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hle1 : 1 / ((n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one hn]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  · simp only [nonHausdorffAsymDist_inr_inl]
    have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    rw [div_le_iff₀ hm]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · simp only [nonHausdorffAsymDist_inr_inr]; split_ifs <;> norm_num

private lemma one_le_nonHausdorffAsymDist_of_same_side {u v : Bool ⊕ ℕ} (huv : u ≠ v)
    (hside : u.isLeft = v.isLeft) : 1 ≤ nonHausdorffAsymDist u v := by
  rcases u with (b₁ | m) <;> rcases v with (b₂ | n)
  · cases b₁ <;> cases b₂
    · exact absurd rfl huv
    · norm_num
    · norm_num
    · exact absurd rfl huv
  · simp at hside
  · simp at hside
  · simp [show m ≠ n from fun h ↦ huv (congrArg Sum.inr h)]

/-- `PaperLib.QuasiRectBMetric.nonHausdorffAsymDist` is a quasi-rectangular $b$-metric on
`Bool ⊕ ℕ` with constant $s = 2$. -/
theorem isQuasiRectBMetric_nonHausdorffAsymDist :
    IsQuasiRectBMetric 2 nonHausdorffAsymDist := by
  refine ⟨by norm_num, nonHausdorffAsymDist_nonneg, fun x y ↦ ?_,
    fun x y u v hux huy hvx hvy huv ↦ ?_⟩
  · rcases x with (b₁ | m) <;> rcases y with (b₂ | n)
    · cases b₁ <;> cases b₂ <;> simp [nonHausdorffAsymDist_def]
    · simp only [nonHausdorffAsymDist_inl_inr, reduceCtorEq, iff_false]; positivity
    · simp only [nonHausdorffAsymDist_inr_inl, reduceCtorEq, iff_false]; positivity
    · simp only [nonHausdorffAsymDist_inr_inr, Sum.inr.injEq]; split_ifs with h <;> simp [h]
  · by_cases hxy : x = y
    · subst hxy
      rw [nonHausdorffAsymDist_self]
      have h1 := nonHausdorffAsymDist_nonneg x u
      have h2 := nonHausdorffAsymDist_nonneg u v
      have h3 := nonHausdorffAsymDist_nonneg v x
      linarith
    · by_cases hxu : x.isLeft = u.isLeft
      · linarith [nonHausdorffAsymDist_le_two x y,
          one_le_nonHausdorffAsymDist_of_same_side hux.symm hxu,
          nonHausdorffAsymDist_nonneg u v, nonHausdorffAsymDist_nonneg v y]
      · by_cases huv_side : u.isLeft = v.isLeft
        · linarith [nonHausdorffAsymDist_le_two x y,
            one_le_nonHausdorffAsymDist_of_same_side huv huv_side,
            nonHausdorffAsymDist_nonneg x u, nonHausdorffAsymDist_nonneg v y]
        · by_cases hvy_side : v.isLeft = y.isLeft
          · linarith [nonHausdorffAsymDist_le_two x y,
              one_le_nonHausdorffAsymDist_of_same_side hvy hvy_side,
              nonHausdorffAsymDist_nonneg x u, nonHausdorffAsymDist_nonneg u v]
          · rcases x with (b₁ | m)
            · rcases u with (b₂ | k)
              · simp at hxu
              · rcases v with (b₃ | l)
                · rcases y with (b₄ | n)
                  · simp at hvy_side
                  · simp only [nonHausdorffAsymDist_inl_inr, nonHausdorffAsymDist_inr_inl]
                    have hposk : (0 : ℝ) ≤ 1 / ((k : ℝ) + 2) := by positivity
                    have hpos2k : (0 : ℝ) ≤ 2 / ((k : ℝ) + 2) := by positivity
                    have hposn : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) := by positivity
                    linarith
                · simp at huv_side
            · rcases u with (b₂ | k)
              · rcases v with (b₃ | l)
                · simp at huv_side
                · rcases y with (b₄ | n)
                  · simp only [nonHausdorffAsymDist_inr_inl, nonHausdorffAsymDist_inl_inr]
                    have hm : (0 : ℝ) ≤ 2 / ((m : ℝ) + 2) := by positivity
                    have hl1 : (0 : ℝ) ≤ 1 / ((l : ℝ) + 2) := by positivity
                    have hl2 : (0 : ℝ) ≤ 2 / ((l : ℝ) + 2) := by positivity
                    linarith
                  · simp at hvy_side
              · simp at hxu

/-- `PaperLib.QuasiRectBMetric.nonHausdorffAsymDist` is asymmetric. -/
theorem nonHausdorffAsymDist_not_symm :
    nonHausdorffAsymDist (Sum.inl false) (Sum.inl true) ≠
      nonHausdorffAsymDist (Sum.inl true) (Sum.inl false) := by
  norm_num

/-- `PaperLib.QuasiRectBMetric.nonHausdorffAsymDist` fails the $b$-metric triangle inequality for
every constant $s \in \mathbb{R}$ (witnessed by `Sum.inl false`, `Sum.inl true`, and `Sum.inr n` for
large $n$). -/
theorem not_bmetric_nonHausdorffAsymDist :
    ∀ s : ℝ, ¬ (∀ x y z : Bool ⊕ ℕ,
      nonHausdorffAsymDist x y ≤ s * (nonHausdorffAsymDist x z + nonHausdorffAsymDist z y)) := by
  intro s hs
  rcases exists_nat_gt (3 * max s 1) with ⟨n, hn⟩
  have htri := hs (Sum.inl false) (Sum.inl true) (Sum.inr n)
  simp only [nonHausdorffAsymDist_inl_false_true, nonHausdorffAsymDist_inl_inr,
    nonHausdorffAsymDist_inr_inl] at htri
  have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hs_le : s ≤ max s 1 := le_max_left s 1
  have hmul : s * (1 / ((n : ℝ) + 2) + 2 / ((n : ℝ) + 2)) ≤
      (max s 1) * (3 / ((n : ℝ) + 2)) := by
    have hrew : 1 / ((n : ℝ) + 2) + 2 / ((n : ℝ) + 2) = 3 / ((n : ℝ) + 2) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hs_le (by positivity)
  have hlt2 : (max s 1) * (3 / ((n : ℝ) + 2)) < 1 := by
    have heq : (max s 1) * (3 / ((n : ℝ) + 2)) = (3 * max s 1) / ((n : ℝ) + 2) := by ring
    rw [heq, div_lt_one hn_pos]
    linarith
  linarith

private lemma eq_of_nonHausdorffAsymDist_lt_half_same_side {p q : Bool ⊕ ℕ}
    (hlt : nonHausdorffAsymDist p q < 1 / 2) (hside : p.isLeft = q.isLeft) : p = q := by
  by_contra hne
  linarith [one_le_nonHausdorffAsymDist_of_same_side hne hside]

private lemma eventually_const_of_one_sided_nonHausdorffAsymDist {x : ℕ → Bool ⊕ ℕ}
    (h12 : ∃ N : ℕ, ∀ m n, N ≤ n → n ≤ m →
      nonHausdorffAsymDist (x n) (x m) < 1 / 2 ∨ nonHausdorffAsymDist (x m) (x n) < 1 / 2)
    (heps : ∀ ε > 0, ∃ N : ℕ, ∀ m n, N ≤ n → n ≤ m →
      nonHausdorffAsymDist (x n) (x m) < ε ∨ nonHausdorffAsymDist (x m) (x n) < ε) :
    ∃ a : Bool ⊕ ℕ, ∀ᶠ n in atTop, x n = a := by
  have lt_half_eq : ∀ {p q : Bool ⊕ ℕ},
      (nonHausdorffAsymDist p q < 1 / 2 ∨ nonHausdorffAsymDist q p < 1 / 2) →
      p.isLeft = q.isLeft → p = q := fun {p q} hlt hside ↦ by
    rcases hlt with h | h
    · exact eq_of_nonHausdorffAsymDist_lt_half_same_side h hside
    · exact (eq_of_nonHausdorffAsymDist_lt_half_same_side h hside.symm).symm
  rcases h12 with ⟨N, hN⟩
  by_cases hex : ∃ m ≥ N, x m ≠ x N
  · rcases hex with ⟨M, hM, hMN⟩
    have hside_ne : (x M).isLeft ≠ (x N).isLeft :=
      fun hs ↦ hMN (lt_half_eq (hN M N le_rfl hM) hs.symm).symm
    have hmem : ∀ n ≥ M, x n = x N ∨ x n = x M := fun n hn ↦ by
      by_cases hs : (x n).isLeft = (x N).isLeft
      · exact Or.inl (lt_half_eq (hN n N le_rfl (hM.trans hn)) hs.symm).symm
      · have hsM : (x n).isLeft = (x M).isLeft := by
          revert hs hside_ne
          cases (x n).isLeft <;> cases (x N).isLeft <;> cases (x M).isLeft <;> decide
        exact Or.inr (lt_half_eq (hN n M hM hn) hsM.symm).symm
    let ε := min (nonHausdorffAsymDist (x N) (x M)) (nonHausdorffAsymDist (x M) (x N))
    have hε : 0 < ε := lt_min
      (isQuasiRectBMetric_nonHausdorffAsymDist.pos_of_ne hMN.symm)
      (isQuasiRectBMetric_nonHausdorffAsymDist.pos_of_ne hMN)
    rcases heps ε hε with ⟨N₂, hN₂⟩
    let K := max M N₂
    have hMK : M ≤ K := le_max_left M N₂
    have hN2K : N₂ ≤ K := le_max_right M N₂
    refine ⟨x K, eventually_atTop.mpr ⟨K, fun n hn ↦ by_contra fun hne ↦ ?_⟩⟩
    have hlt := hN₂ n K hN2K hn
    rcases hmem K hMK with hK | hK <;> rcases hmem n (hMK.trans hn) with hn' | hn'
    · exact hne (hn'.trans hK.symm)
    · rw [hK, hn'] at hlt
      rcases hlt with h | h
      · exact absurd h (not_lt_of_ge (min_le_left _ _))
      · exact absurd h (not_lt_of_ge (min_le_right _ _))
    · rw [hK, hn'] at hlt
      rcases hlt with h | h
      · exact absurd h (not_lt_of_ge (min_le_right _ _))
      · exact absurd h (not_lt_of_ge (min_le_left _ _))
    · exact hne (hn'.trans hK.symm)
  · push Not at hex
    exact ⟨x N, eventually_atTop.mpr ⟨N, hex⟩⟩

/-- `(Bool ⊕ ℕ, nonHausdorffAsymDist)` is bicomplete. -/
theorem isBicomplete_nonHausdorffAsymDist : IsBicomplete nonHausdorffAsymDist := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have h12 : ∃ N, ∀ m n, N ≤ n → n ≤ m →
        nonHausdorffAsymDist (x n) (x m) < 1 / 2 ∨ nonHausdorffAsymDist (x m) (x n) < 1 / 2 := by
      rcases hx (1 / 2) (by norm_num) with ⟨N, hN⟩
      exact ⟨N, fun m n hn hnm ↦ Or.inl (hN m n hn hnm)⟩
    have heps : ∀ ε > 0, ∃ N, ∀ m n, N ≤ n → n ≤ m →
        nonHausdorffAsymDist (x n) (x m) < ε ∨ nonHausdorffAsymDist (x m) (x n) < ε := by
      intro ε hε
      rcases hx ε hε with ⟨N, hN⟩
      exact ⟨N, fun m n hn hnm ↦ Or.inl (hN m n hn hnm)⟩
    rcases eventually_const_of_one_sided_nonHausdorffAsymDist h12 heps with ⟨a, ha⟩
    exact ⟨a, (isQuasiRectBMetric_nonHausdorffAsymDist.convergesTo_of_eventually_eq ha).1⟩
  · have h12 : ∃ N, ∀ m n, N ≤ n → n ≤ m →
        nonHausdorffAsymDist (x n) (x m) < 1 / 2 ∨ nonHausdorffAsymDist (x m) (x n) < 1 / 2 := by
      rcases hx (1 / 2) (by norm_num) with ⟨N, hN⟩
      exact ⟨N, fun m n hn hnm ↦ Or.inr (hN m n hn hnm)⟩
    have heps : ∀ ε > 0, ∃ N, ∀ m n, N ≤ n → n ≤ m →
        nonHausdorffAsymDist (x n) (x m) < ε ∨ nonHausdorffAsymDist (x m) (x n) < ε := by
      intro ε hε
      rcases hx ε hε with ⟨N, hN⟩
      exact ⟨N, fun m n hn hnm ↦ Or.inr (hN m n hn hnm)⟩
    rcases eventually_const_of_one_sided_nonHausdorffAsymDist h12 heps with ⟨a, ha⟩
    exact ⟨a, (isQuasiRectBMetric_nonHausdorffAsymDist.convergesTo_of_eventually_eq ha).2⟩

/-- `(Bool ⊕ ℕ, nonHausdorffAsymDist)` is complete. -/
theorem isComplete_nonHausdorffAsymDist : IsComplete nonHausdorffAsymDist :=
  isQuasiRectBMetric_nonHausdorffAsymDist.isComplete_of_isBicomplete
    isBicomplete_nonHausdorffAsymDist

/-- For every `b : Bool`, the sequence $n \mapsto \mathrm{inr}(n)$ converges bidirectionally to
$\mathrm{inl}(b)$ in `(Bool ⊕ ℕ, nonHausdorffAsymDist)`, witnessing non-Hausdorff sequential
convergence. -/
theorem convergesTo_nonHausdorffAsymDist_inl (b : Bool) :
    ConvergesTo nonHausdorffAsymDist Sum.inr (Sum.inl b) := by
  refine ⟨isQuasiRectBMetric_nonHausdorffAsymDist.forwardConvergesTo_iff_eps.mpr fun ε hε ↦ ?_,
    isQuasiRectBMetric_nonHausdorffAsymDist.backwardConvergesTo_iff_eps.mpr fun ε hε ↦ ?_⟩
  · rcases exists_nat_gt (1 / ε) with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    simp only [nonHausdorffAsymDist_inl_inr,
      div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    nlinarith [Nat.cast_le (α := ℝ).mpr hn, (div_lt_iff₀ hε).mp hN]
  · rcases exists_nat_gt (2 / ε) with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    simp only [nonHausdorffAsymDist_inr_inl,
      div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    nlinarith [Nat.cast_le (α := ℝ).mpr hn, (div_lt_iff₀ hε).mp hN]

/-- The sequence $n \mapsto \mathrm{inr}(n)$ is not Cauchy in `(Bool ⊕ ℕ, nonHausdorffAsymDist)`. -/
theorem not_isCauchySeq_nonHausdorffAsymDist_inr :
    ¬ IsCauchySeq nonHausdorffAsymDist Sum.inr := by
  intro hc
  rcases hc 1 zero_lt_one with ⟨N, hN⟩
  have hlt := hN N (N + 1) le_rfl (Nat.le_succ N)
  simp at hlt

end PaperLib.QuasiRectBMetric
