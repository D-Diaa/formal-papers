/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Transcendental.Hypergeometric.FactorialRatio
public import PaperLib.RingTheory.PowerSeries.PCurvature

import PaperLib.Meta.Megatheorem
import PaperLib.NumberTheory.Transcendental.Hypergeometric.RodriguezVillegas
import PaperLib.RingTheory.PowerSeries.Eisenstein
import PaperLib.RingTheory.PowerSeries.GrothendieckKatz

/-!
# Algebraicity of Golyshev Exponential Companions for Factorial Ratios

This module bridges the combinatorial congruence and algebraicity theory of factorial ratios
(`PaperLib.NumberTheory.Transcendental.Hypergeometric.FactorialRatio`,
`PaperLib.NumberTheory.Transcendental.Hypergeometric.RodriguezVillegas`) with the order-one
Grothendieck–Katz / Bostan–Chudnovsky equivalence
(`PaperLib.RingTheory.PowerSeries.GrothendieckKatz`), establishing Golyshev's algebraicity
prediction for the exponential companion
$$
  G_{\mathbf{c}, \mathbf{d}}(X)
  := \exp\!\left(\sum_{n = 1}^\infty a_n(\mathbf{c}, \mathbf{d}) \frac{X^n}{n}\right)
  \in 1 + X \mathbb{Q}\llbracket X \rrbracket
$$
and $Q_{\mathbf{c}, \mathbf{d}}(X) = X G_{\mathbf{c}, \mathbf{d}}(X)$:

1. **Structural bridges (under standard Lean axioms)**:
   - `PaperLib.FactorialRatio.golyshevCompanion_eq_odeFundSol`: identifies
     `golyshevCompanion c d` with
     `PowerSeries.odeFundSol (PowerSeries.mk fun n ↦ term c d (n + 1))`.
   - `PaperLib.FactorialRatio.isAlgebraic_mk_term_succ_iff`: algebraicity of the shifted series
     $f(X) = (F_{\mathbf{c}, \mathbf{d}}(X) - 1)/X$ is equivalent to algebraicity of
     $F_{\mathbf{c}, \mathbf{d}}(X)$.
   - `PaperLib.FactorialRatio.isAlgebraic_series_of_isAlgebraic_golyshevCompanion`: conversely,
     algebraicity of $G_{\mathbf{c}, \mathbf{d}}(X)$ implies algebraicity of
     $F_{\mathbf{c}, \mathbf{d}}(X)$ under standard Lean axioms via $F - 1 = X G'/G$.
   - `PaperLib.FactorialRatio.hasFrobeniusProperty_term_of_isBalanced_of_isIntegral`: Bostan's
     universal prime congruence gives `Rat.HasFrobeniusProperty (term c d)` for every balanced
     integral pair.
   - `PaperLib.FactorialRatio.isAlgebraic_golyshevCompanion_of_card_pos_le_card_pos` and
     `PaperLib.FactorialRatio.isAlgebraic_golyshevCompanion_empty`: unconditional standard Lean
     axioms algebraicity in the zero-excess degenerate case where $a_n \equiv 1$ and
     $G(X) = (1 - X)^{-1}$.
2. **Golyshev's algebraicity prediction (`@[megatheorem_corollary]`)**:
   - `PaperLib.FactorialRatio.isAlgebraic_golyshevCompanion_of_isAlgebraic_series` and
     `PaperLib.FactorialRatio.isAlgebraic_golyshevCompanion_iff_isAlgebraic_series`: for *any*
     $\ell, \kappa \in \mathbb{N}$ and $\mathbf{c} \in \mathbb{N}^\ell$,
     $\mathbf{d} \in \mathbb{N}^\kappa$, $G_{\mathbf{c}, \mathbf{d}}(X)$ is algebraic over
     $\mathbb{Q}[X]$ if and only if $F_{\mathbf{c}, \mathbf{d}}(X)$ is algebraic over
     $\mathbb{Q}[X]$ (and likewise for $X G_{\mathbf{c}, \mathbf{d}}(X)$).
   - Combining with Rodriguez-Villegas's criterion yields algebraicity of
     $G_{\mathbf{c}, \mathbf{d}}$ and $X G_{\mathbf{c}, \mathbf{d}}$ whenever
     $\#\{j \mid d_j > 0\} \le \#\{i \mid c_i > 0\} + 1$, $(\mathbf{c}, \mathbf{d})$ is balanced,
     and $(\mathbf{c}, \mathbf{d})$ is integral, in particular for all binomial families
     $(a)/(b, a - b)$ ($b \le a$) and the sporadic Bober–Rodriguez-Villegas families
     $(6, 1)/(3, 2, 2)$, $(10, 1)/(5, 4, 2)$, and $(30, 1)/(15, 10, 6)$.

## Main results

* `PaperLib.FactorialRatio.golyshevCompanion_eq_odeFundSol`,
  `PaperLib.FactorialRatio.X_mul_mk_term_succ`,
  `PaperLib.FactorialRatio.isAlgebraic_mk_term_succ_iff`,
  `PaperLib.FactorialRatio.isAlgebraic_X_mul_golyshevCompanion_iff`,
  `PaperLib.FactorialRatio.isAlgebraic_series_of_isAlgebraic_golyshevCompanion`,
  `PaperLib.FactorialRatio.hasFrobeniusProperty_term_of_isBalanced_of_isIntegral`.
* `PaperLib.FactorialRatio.isAlgebraic_golyshevCompanion_of_card_pos_le_card_pos`,
  `PaperLib.FactorialRatio.isAlgebraic_golyshevCompanion_empty`.
* `PaperLib.FactorialRatio.isAlgebraic_golyshevCompanion_of_isAlgebraic_series`,
  `PaperLib.FactorialRatio.isAlgebraic_golyshevCompanion_iff_isAlgebraic_series`,
  `PaperLib.FactorialRatio.isAlgebraic_X_mul_golyshevCompanion_of_isAlgebraic_series`,
  `PaperLib.FactorialRatio.isAlgebraic_golyshevCompanion_of_card_pos_le`,
  `PaperLib.FactorialRatio.isAlgebraic_X_mul_golyshevCompanion_of_card_pos_le`,
  `PaperLib.FactorialRatio.isAlgebraic_golyshevCompanion_of_pos_left`,
  `PaperLib.FactorialRatio.isAlgebraic_golyshevCompanion_binomial`,
  `PaperLib.FactorialRatio.isAlgebraic_golyshevCompanion_brv_six`,
  `PaperLib.FactorialRatio.isAlgebraic_golyshevCompanion_brv_ten`,
  `PaperLib.FactorialRatio.isAlgebraic_golyshevCompanion_brv_thirty`.

## References

* A. Bostan, *On the algebraicity of hypergeometric series and Golyshev's conjecture* (2025).
* D. V. Chudnovsky and G. V. Chudnovsky, *Applications of Padé approximations to the Grothendieck
  conjecture on linear differential equations*, in *Number Theory (New York, 1983–84)*, Lecture
  Notes in Math. **1135**, Springer-Verlag, Berlin, 1985, pp. 52–100, Theorem 8.1.
  DOI: 10.1007/bfb0074601.
* F. Beukers and G. Heckman, *Monodromy for the hypergeometric function ${}_n F_{n-1}$*,
  Invent. Math. 95 (1989), no. 2, 325–354, Theorem 4.8. DOI: 10.1007/bf01393900.
* F. Rodriguez-Villegas, *Integral ratios of factorials and algebraic hypergeometric functions*,
  Oberwolfach Reports 2 (2005), 1814–1816; arXiv:math/0701362, Theorem 1.
* J. W. Bober, *Factorial ratios, hypergeometric series, and a family of step functions*,
  J. Lond. Math. Soc. (2) 79 (2009), no. 2, 422–444, Theorem 1.1. DOI: 10.1112/jlms/jdn078.
* Y. André, *G-Functions and Geometry*, Aspects of Mathematics **E13**, Vieweg, Braunschweig,
  1989. DOI: 10.1007/978-3-663-14108-2.

## Tags

Golyshev companion, factorial ratio, hypergeometric series, Grothendieck–Katz conjecture,
Frobenius congruences, algebraic power series
-/

public section

open scoped Polynomial PowerSeries

namespace PaperLib.FactorialRatio

/-! ### 1. Structural bridges and unconditional base cases (under standard Lean axioms) -/

section Bridges

/-- Identification of `golyshevCompanion c d` with the normalized fundamental solution
`PowerSeries.odeFundSol (PowerSeries.mk fun n ↦ term c d (n + 1))`. -/
theorem golyshevCompanion_eq_odeFundSol {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) :
    golyshevCompanion c d = PowerSeries.odeFundSol (PowerSeries.mk fun n ↦ term c d (n + 1)) := by
  rw [PowerSeries.odeFundSol_mk_succ, golyshevCompanion_def]
  congr 1
  ext (_ | n)
  · simp
  · simp [div_eq_inv_mul]

/-- The shifted factorial ratio series satisfies
`X * (∑ n ≥ 0, a_{n + 1} X^n) = series c d - 1`. -/
theorem X_mul_mk_term_succ {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) :
    PowerSeries.X * (PowerSeries.mk fun n ↦ term c d (n + 1)) = series c d - 1 := by
  rw [← logDeriv_golyshevCompanion, X_mul_logDeriv_golyshevCompanion]

/-- The shifted series `∑ n ≥ 0, a_{n + 1} X^n = (F - 1)/X` is algebraic over `ℚ[X]` if and only
if `series c d` is algebraic over `ℚ[X]`. -/
theorem isAlgebraic_mk_term_succ_iff {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) :
    IsAlgebraic ℚ[X] (PowerSeries.mk fun n ↦ term c d (n + 1)) ↔
      IsAlgebraic ℚ[X] (series c d) := by
  rw [← PowerSeries.isAlgebraic_X_mul_iff, X_mul_mk_term_succ]
  have h1 : IsAlgebraic ℚ[X] (1 : PowerSeries ℚ) := by
    simpa using isAlgebraic_algebraMap (R := ℚ[X]) (A := ℚ⟦X⟧) (1 : ℚ[X])
  have hneg1 : IsAlgebraic ℚ[X] (-1 : PowerSeries ℚ) := by
    simpa using isAlgebraic_algebraMap (R := ℚ[X]) (A := ℚ⟦X⟧) (-1 : ℚ[X])
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa using PowerSeries.isAlgebraic_add_of_isAlgebraic h h1
  · simpa [sub_eq_add_neg] using PowerSeries.isAlgebraic_add_of_isAlgebraic h hneg1

/-- Multiplying `golyshevCompanion c d` by `X` preserves algebraicity over `ℚ[X]`. -/
theorem isAlgebraic_X_mul_golyshevCompanion_iff {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) :
    IsAlgebraic ℚ[X] (PowerSeries.X * golyshevCompanion c d) ↔
      IsAlgebraic ℚ[X] (golyshevCompanion c d) :=
  PowerSeries.isAlgebraic_X_mul_iff (golyshevCompanion c d)

/-- Standard Lean axioms converse of Golyshev's prediction: if `golyshevCompanion c d` is
algebraic over `ℚ[X]`, then `series c d` is algebraic over `ℚ[X]`. -/
theorem isAlgebraic_series_of_isAlgebraic_golyshevCompanion
    {ℓ κ : ℕ} {c : Fin ℓ → ℕ} {d : Fin κ → ℕ}
    (hG : IsAlgebraic ℚ[X] (golyshevCompanion c d)) :
    IsAlgebraic ℚ[X] (series c d) := by
  have hlog : IsAlgebraic ℚ[X] (PowerSeries.X * PowerSeries.logDeriv (golyshevCompanion c d)) :=
    PowerSeries.isAlgebraic_X_mul_logDeriv_of_isAlgebraic hG (constantCoeff_golyshevCompanion c d)
  rw [X_mul_logDeriv_golyshevCompanion] at hlog
  have h1 : IsAlgebraic ℚ[X] (1 : PowerSeries ℚ) := by
    simpa using isAlgebraic_algebraMap (R := ℚ[X]) (A := ℚ⟦X⟧) (1 : ℚ[X])
  simpa using PowerSeries.isAlgebraic_add_of_isAlgebraic hlog h1

/-- Every balanced integral factorial ratio sequence satisfies `Rat.HasFrobeniusProperty`
(with threshold `B = 2`, i.e., for every prime `p`). -/
theorem hasFrobeniusProperty_term_of_isBalanced_of_isIntegral
    {ℓ κ : ℕ} {c : Fin ℓ → ℕ} {d : Fin κ → ℕ}
    (hb : IsBalanced c d) (hi : IsIntegral c d) :
    Rat.HasFrobeniusProperty (term c d) := by
  refine ⟨2, fun p hp _ n _ ↦ ?_⟩
  obtain ⟨k, hk⟩ := bostan_term_sub_eq_mul_int hb hi hp n
  exact ⟨(k : ℚ), intCast_mem (Rat.locSubring p) k, hk⟩

/-- Unconditional standard Lean axioms algebraicity of `golyshevCompanion c d` in the zero-excess
degenerate case `#{j | 0 < d j} ≤ #{i | 0 < c i}`, where `a_n = 1` for all `n` and
`golyshevCompanion c d = (1 - X)⁻¹`. -/
theorem isAlgebraic_golyshevCompanion_of_card_pos_le_card_pos
    {ℓ κ : ℕ} {c : Fin ℓ → ℕ} {d : Fin κ → ℕ}
    (hb : IsBalanced c d) (hi : IsIntegral c d)
    (hle : (Finset.univ.filter fun j : Fin κ ↦ 0 < d j).card ≤
      (Finset.univ.filter fun i : Fin ℓ ↦ 0 < c i).card) :
    IsAlgebraic ℚ[X] (golyshevCompanion c d) := by
  have hmk : (PowerSeries.mk fun n ↦ term c d (n + 1)) = PowerSeries.mk fun _ ↦ (1 : ℚ) := by
    ext n
    simp [term_eq_one_of_card_pos_le hb hi hle]
  rw [golyshevCompanion_eq_odeFundSol, hmk]
  exact PaperLib.PowerSeries.isAlgebraic_odeFundSol_geom

/-- Unconditional base case (under standard Lean axioms): for the empty parameter tuples
`(![] , ![])`, `golyshevCompanion ![] ![] = (1 - X)⁻¹` is algebraic over `ℚ[X]`. -/
theorem isAlgebraic_golyshevCompanion_empty :
    IsAlgebraic ℚ[X] (golyshevCompanion ![] ![]) :=
  isAlgebraic_golyshevCompanion_of_card_pos_le_card_pos
    (by simp [isBalanced_iff]) (by rw [isIntegral_iff]; intro n; simp) (by simp)

end Bridges

/-! ### 2. Golyshev's algebraicity prediction (`@[megatheorem_corollary]`) -/

section Golyshev

/-- **Golyshev's algebraicity prediction (series-to-companion form)**: for arbitrary
`c : Fin ℓ → ℕ` and `d : Fin κ → ℕ`, if the factorial ratio generating series `series c d` is
algebraic over `ℚ[X]`, then its Golyshev exponential companion
`golyshevCompanion c d = exp(∑_{n ≥ 1} a_n X^n / n)` is also algebraic over `ℚ[X]`. -/
@[megatheorem_corollary]
theorem isAlgebraic_golyshevCompanion_of_isAlgebraic_series
    {ℓ κ : ℕ} {c : Fin ℓ → ℕ} {d : Fin κ → ℕ}
    (hF : IsAlgebraic ℚ[X] (series c d)) :
    IsAlgebraic ℚ[X] (golyshevCompanion c d) := by
  have hb : IsBalanced c d := isBalanced_of_isAlgebraic_series hF
  have hi : IsIntegral c d := isIntegral_of_isAlgebraic_series hF
  have hf : IsAlgebraic ℚ[X] (PowerSeries.mk fun n ↦ term c d (n + 1)) :=
    (isAlgebraic_mk_term_succ_iff c d).mpr hF
  have hfrob : Rat.HasFrobeniusProperty (term c d) :=
    hasFrobeniusProperty_term_of_isBalanced_of_isIntegral hb hi
  rw [golyshevCompanion_eq_odeFundSol, PowerSeries.odeFundSol_mk_succ]
  exact (PaperLib.PowerSeries.bostan_isAlgebraic_exp_iff_hasFrobeniusProperty hf).mpr hfrob

/-- Full two-way algebraicity equivalence between a factorial ratio generating series and its
Golyshev exponential companion: `golyshevCompanion c d` is algebraic over `ℚ[X]` if and only if
`series c d` is algebraic over `ℚ[X]`. -/
@[megatheorem_corollary]
theorem isAlgebraic_golyshevCompanion_iff_isAlgebraic_series
    {ℓ κ : ℕ} (c : Fin ℓ → ℕ) (d : Fin κ → ℕ) :
    IsAlgebraic ℚ[X] (golyshevCompanion c d) ↔ IsAlgebraic ℚ[X] (series c d) :=
  ⟨isAlgebraic_series_of_isAlgebraic_golyshevCompanion,
    isAlgebraic_golyshevCompanion_of_isAlgebraic_series⟩

/-- **Golyshev's algebraicity prediction (`Q(X) = X G(X)` form)**: if `series c d` is algebraic
over `ℚ[X]`, then `X * golyshevCompanion c d = X * exp(∑_{n ≥ 1} a_n X^n / n)` is also algebraic
over `ℚ[X]`. -/
@[megatheorem_corollary]
theorem isAlgebraic_X_mul_golyshevCompanion_of_isAlgebraic_series
    {ℓ κ : ℕ} {c : Fin ℓ → ℕ} {d : Fin κ → ℕ}
    (hF : IsAlgebraic ℚ[X] (series c d)) :
    IsAlgebraic ℚ[X] (PowerSeries.X * golyshevCompanion c d) :=
  (isAlgebraic_X_mul_golyshevCompanion_iff c d).mpr
    (isAlgebraic_golyshevCompanion_of_isAlgebraic_series hF)

/-- **Combined Rodriguez-Villegas–Golyshev algebraicity criterion**: whenever
`#{j | d j > 0} ≤ #{i | c i > 0} + 1` and `(c, d)` is balanced and integral, the Golyshev
exponential companion `golyshevCompanion c d` is algebraic over `ℚ[X]`. -/
@[megatheorem_corollary]
theorem isAlgebraic_golyshevCompanion_of_card_pos_le
    {ℓ κ : ℕ} {c : Fin ℓ → ℕ} {d : Fin κ → ℕ}
    (hcard : (Finset.univ.filter fun j : Fin κ ↦ 0 < d j).card ≤
      (Finset.univ.filter fun i : Fin ℓ ↦ 0 < c i).card + 1)
    (hb : IsBalanced c d) (hi : IsIntegral c d) :
    IsAlgebraic ℚ[X] (golyshevCompanion c d) :=
  isAlgebraic_golyshevCompanion_of_isAlgebraic_series
    (isAlgebraic_series_of_card_pos_le hcard hb hi)

/-- Combined Rodriguez-Villegas–Golyshev algebraicity criterion for `X * golyshevCompanion c d`. -/
@[megatheorem_corollary]
theorem isAlgebraic_X_mul_golyshevCompanion_of_card_pos_le
    {ℓ κ : ℕ} {c : Fin ℓ → ℕ} {d : Fin κ → ℕ}
    (hcard : (Finset.univ.filter fun j : Fin κ ↦ 0 < d j).card ≤
      (Finset.univ.filter fun i : Fin ℓ ↦ 0 < c i).card + 1)
    (hb : IsBalanced c d) (hi : IsIntegral c d) :
    IsAlgebraic ℚ[X] (PowerSeries.X * golyshevCompanion c d) :=
  (isAlgebraic_X_mul_golyshevCompanion_iff c d).mpr
    (isAlgebraic_golyshevCompanion_of_card_pos_le hcard hb hi)

/-- Special case of `isAlgebraic_golyshevCompanion_of_card_pos_le` when `κ = ℓ + 1` and all
numerator entries `c i` are strictly positive. -/
@[megatheorem_corollary]
theorem isAlgebraic_golyshevCompanion_of_pos_left
    {ℓ : ℕ} {c : Fin ℓ → ℕ} {d : Fin (ℓ + 1) → ℕ}
    (hc : ∀ i, 0 < c i) (hb : IsBalanced c d) (hi : IsIntegral c d) :
    IsAlgebraic ℚ[X] (golyshevCompanion c d) :=
  isAlgebraic_golyshevCompanion_of_isAlgebraic_series
    (isAlgebraic_series_of_pos_left hc hb hi)

/-- Algebraicity of the Golyshev companion for all binomial factorial ratio families
`a_n = (a * n).choose (b * n)` (`b ≤ a`). -/
@[megatheorem_corollary]
theorem isAlgebraic_golyshevCompanion_binomial {a b : ℕ} (hab : b ≤ a) :
    IsAlgebraic ℚ[X] (golyshevCompanion ![a] ![b, a - b]) :=
  isAlgebraic_golyshevCompanion_of_isAlgebraic_series (isAlgebraic_series_binomial hab)

/-- Algebraicity of the Golyshev companion for the sporadic Bober–Rodriguez-Villegas tuple
`(6, 1) / (3, 2, 2)`. -/
@[megatheorem_corollary]
theorem isAlgebraic_golyshevCompanion_brv_six :
    IsAlgebraic ℚ[X] (golyshevCompanion ![6, 1] ![3, 2, 2]) :=
  isAlgebraic_golyshevCompanion_of_isAlgebraic_series isAlgebraic_series_brv_six

/-- Algebraicity of the Golyshev companion for the sporadic Bober–Rodriguez-Villegas tuple
`(10, 1) / (5, 4, 2)`. -/
@[megatheorem_corollary]
theorem isAlgebraic_golyshevCompanion_brv_ten :
    IsAlgebraic ℚ[X] (golyshevCompanion ![10, 1] ![5, 4, 2]) :=
  isAlgebraic_golyshevCompanion_of_isAlgebraic_series isAlgebraic_series_brv_ten

/-- Algebraicity of the Golyshev companion for the sporadic Bober–Rodriguez-Villegas tuple
`(30, 1) / (15, 10, 6)`. -/
@[megatheorem_corollary]
theorem isAlgebraic_golyshevCompanion_brv_thirty :
    IsAlgebraic ℚ[X] (golyshevCompanion ![30, 1] ![15, 10, 6]) :=
  isAlgebraic_golyshevCompanion_of_isAlgebraic_series isAlgebraic_series_brv_thirty

end Golyshev

end PaperLib.FactorialRatio
