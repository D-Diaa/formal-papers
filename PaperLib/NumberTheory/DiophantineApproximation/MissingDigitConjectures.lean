/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.MissingDigitFractals
public import TauCeti.NumberTheory.DiophantineApproximation.BadlyApproximable

import PaperLib.MeasureTheory.Constructions.Basic
import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet

/-!
# Open Conjectures on Missing-Digit Fractals and Multidimensional Multiplicative Approximation

This module states three central open conjectures in metric and multiplicative Diophantine
approximation on $\mathbb{R}^k$ and missing-digit fractals as canonical `Prop` definitions in
`namespace PaperLib.NumberTheory.DiophantineApproximation`, together with unconditional
equivalences, dimensional reductions, and hypothesis-sharpness counterexamples proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Multidimensional Littlewood conjecture**
   (`PaperLib.NumberTheory.DiophantineApproximation.MultidimLittlewoodConjectureAt`,
   `PaperLib.NumberTheory.DiophantineApproximation.MultidimLittlewoodConjecture`): asserts that for
   every $k \ge 2$ and every $\mathbf{x} \in \mathbb{R}^k$,
   $\liminf_{n \to \infty} n \prod_{j=1}^k \|n x_j\| = 0$. We prove equivalence with the $\liminf$
   formulation (`multidimLittlewoodConjectureAt_iff_liminf`), dimensional monotonicity
   (`multidimLittlewoodConjectureAt_mono`), exact equivalence with `TauCeti.LittlewoodConjecture`
   (`multidimLittlewoodConjecture_iff_littlewoodConjecture`), and failure at $k = 1$ via $\sqrt{2}$
   (`not_multidimLittlewoodConjectureAt_one`).
2. **Dream Theorem conjecture for missing-digit measures**
   (`PaperLib.NumberTheory.DiophantineApproximation.MissingDigitDreamConjecture`, Chow–Yu): asserts
   that every missing-digit measure on $\mathbb{R}^k$ ($k \ge 1$) not supported on any proper affine
   subspace is both a Khinchin measure and a Gallagher measure. We prove equivalence with the
   measure-lt-one and affine-hyperplane formulations, and establish sharpness of the affine-subspace
   exclusion both for the origin measure ($k \ge 1$, failing both Khinchin and Gallagher) and for
   the proper coordinate-hyperplane Cantor–Lebesgue measure ($k \ge 2$, failing Gallagher).
3. **Broderick–Fishman–Reich intrinsic very-well-approximable conjecture**
   (`PaperLib.NumberTheory.DiophantineApproximation.IntrinsicVWAConjecture`): asserts that for
   every $k \ge 1$, every proper missing-digit fractal $\mathcal{K}_{b,\mathcal{D}} \subseteq
   [0, 1]^k$ ($b \ge 2$) not contained in any proper affine subspace, and every $\tau > 0$,
   $\mu_{b,\mathcal{D}}(W_k^{\mathcal{K}_{b,\mathcal{D}}}(\tau)) = 0$. We prove equivalence with
   the affine-hyperplane formulation and establish sharpness of properness and affine
   non-containment at $\mathcal{D} = \{0\}$.

## Main definitions

- `PaperLib.NumberTheory.DiophantineApproximation.MultidimLittlewoodConjectureAt`,
  `PaperLib.NumberTheory.DiophantineApproximation.MultidimLittlewoodConjecture`.
- `PaperLib.NumberTheory.DiophantineApproximation.MissingDigitDreamConjecture`.
- `PaperLib.NumberTheory.DiophantineApproximation.IntrinsicVWAConjecture`.

## Main results

In `namespace PaperLib.NumberTheory.DiophantineApproximation`:

- `multidimLittlewoodConjectureAt_iff_liminf`, `multidimLittlewoodConjectureAt_mono`,
  `multidimLittlewoodConjectureAt_two_iff_littlewoodConjecture`,
  `multidimLittlewoodConjecture_iff_littlewoodConjecture`,
  `not_multidimLittlewoodConjectureAt_zero`, `not_multidimLittlewoodConjectureAt_one`.
- `missingDigitDreamConjecture_iff_measure_lt_one`, `missingDigitDreamConjecture_iff_hyperplane`,
  `exists_missingDigitMeasure_not_khinchin_not_gallagher`,
  `exists_properMissingDigitMeasure_hyperplane_not_gallagher`.
- `intrinsicVWAConjecture_iff_hyperplane`,
  `cantorLebesgueMeasure_singleton_zero_intrinsicPowerApproxSet`.

## References

- J. E. Littlewood, *Some Problems in Real and Complex Analysis*, Heath Mathematical Monographs,
  D. C. Heath and Co., Lexington, MA, 1968, Problem 21.
- [J. W. S. Cassels, *Some metrical theorems in Diophantine approximation. I*][cassels1950] (1950),
  *Proc. Cambridge Philos. Soc.* **46**, 209–218, doi:10.1017/s0305004100025676, MR36787.
- [P. Gallagher, *Approximation by reduced fractions*][Gallagher1961] (1961),
  *J. Math. Soc. Japan* **13**, 342–345, doi:10.2969/jmsj/01340342, MR133297.
- [P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*][mattila1995] (1995),
  Cambridge Studies in Advanced Mathematics **44**, Cambridge University Press, Cambridge,
  ISBN 0-521-46576-1, doi:10.1017/CBO9780511623813.
- D. Kleinbock, E. Lindenstrauss, and B. Weiss, *On fractal measures and Diophantine
  approximation*, Selecta Math. (N.S.) **10** (2004), no. 4, 479–523.
- R. Broderick, L. Fishman, and A. Reich, *Intrinsic approximation on Cantor-like sets, a problem
  of Mahler*, Moscow J. Combin. Number Theory **1** (2011), no. 4, 3–12.
- S. Chow and H. Yu, *Moment transference principles and multiplicative Diophantine approximation
  on fractals*, preprint.

## Tags

Diophantine approximation, Littlewood conjecture, missing-digit fractals,
Cantor-Lebesgue measure, Khinchin measure, Gallagher measure, intrinsic approximation
-/

public section

open Filter Function MeasureTheory Measure Set DiophantineApproximation
open scoped ENNReal NNReal Topology

namespace PaperLib.NumberTheory.DiophantineApproximation

/-! ### Multidimensional Littlewood Conjecture -/

/-- The $k$-dimensional Littlewood property: for every $\mathbf{x} \in \mathbb{R}^k$ and every
$\varepsilon > 0$, there exists an integer $n \ge 1$ such that
$n \prod_{j=1}^k \|n x_j\| < \varepsilon$.

For $k \ge 2$, this is an open problem (Littlewood, c. 1930; *Some Problems in Real and Complex
Analysis*, 1968, Problem 21), recorded here as a `Prop` predicate. -/
def MultidimLittlewoodConjectureAt (k : ℕ) : Prop :=
  ∀ x : Fin k → ℝ, ∀ ε > (0 : ℝ),
    ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) * (∏ j : Fin k, Real.distInt ((n : ℝ) * x j)) < ε

/-- Definitional expansion of
`PaperLib.NumberTheory.DiophantineApproximation.MultidimLittlewoodConjectureAt`. -/
theorem multidimLittlewoodConjectureAt_def (k : ℕ) :
    MultidimLittlewoodConjectureAt k ↔
      ∀ x : Fin k → ℝ, ∀ ε > (0 : ℝ),
        ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) * (∏ j : Fin k, Real.distInt ((n : ℝ) * x j)) < ε := by
  rfl

/-- **Multidimensional Littlewood conjecture** (Littlewood, c. 1930): for every dimension
$k \ge 2$, every $\mathbf{x} \in \mathbb{R}^k$, and every $\varepsilon > 0$, there exists an
integer $n \ge 1$ with $n \prod_{j=1}^k \|n x_j\| < \varepsilon$. -/
def MultidimLittlewoodConjecture : Prop :=
  ∀ k : ℕ, 2 ≤ k → MultidimLittlewoodConjectureAt k

/-- Definitional expansion of
`PaperLib.NumberTheory.DiophantineApproximation.MultidimLittlewoodConjecture`. -/
theorem multidimLittlewoodConjecture_def :
    MultidimLittlewoodConjecture ↔ ∀ k : ℕ, 2 ≤ k → MultidimLittlewoodConjectureAt k := by
  rfl

/-- Helper: for $k \ge 1$ and $\mathbf{x} \in \mathbb{R}^k$, infinitely many indices $m \in
\mathbb{N}$ satisfy $(m + 1) \prod_{j=1}^k \|(m + 1) x_j\| \le 1$. -/
private lemma frequently_succ_mul_prod_distInt_le_one {k : ℕ} (hk : 1 ≤ k) (x : Fin k → ℝ) :
    ∃ᶠ m : ℕ in atTop,
      ((m + 1 : ℕ) : ℝ) * (∏ j : Fin k, Real.distInt (((m + 1 : ℕ) : ℝ) * x j)) ≤ 1 := by
  let j₀ : Fin k := ⟨0, hk⟩
  have hinf := (x j₀).infinite_setOf_mul_abs_mul_sub_round_le_one
  rw [← Nat.frequently_atTop_iff_infinite] at hinf
  rw [Filter.frequently_atTop] at hinf ⊢
  intro N
  obtain ⟨q, hqN, hqpos, hqle⟩ := hinf (N + 1)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hqpos.ne'
  refine ⟨m, by omega, ?_⟩
  have hprod : (∏ j : Fin k, Real.distInt (((m + 1 : ℕ) : ℝ) * x j)) ≤
      Real.distInt (((m + 1 : ℕ) : ℝ) * x j₀) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    refine mul_le_of_le_one_right (Real.distInt_nonneg _) ?_
    exact Finset.prod_le_one₀ (fun j _ ↦ Real.distInt_nonneg _)
      fun j _ ↦ (Real.distInt_le_half _).trans (by norm_num)
  calc ((m + 1 : ℕ) : ℝ) * (∏ j : Fin k, Real.distInt (((m + 1 : ℕ) : ℝ) * x j))
      ≤ ((m + 1 : ℕ) : ℝ) * Real.distInt (((m + 1 : ℕ) : ℝ) * x j₀) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ 1 := by simpa [Real.distInt_def] using hqle

/-- Helper: existence of one $n \ge 1$ for every $\varepsilon > 0$ implies existence of arbitrarily
large $n \ge 1$ for every $\varepsilon > 0$. -/
private lemma frequently_mul_prod_distInt_lt_of_forall {k : ℕ} (x : Fin k → ℝ)
    (h : ∀ ε > (0 : ℝ), ∃ n : ℕ, 1 ≤ n ∧
      (n : ℝ) * (∏ j : Fin k, Real.distInt ((n : ℝ) * x j)) < ε) :
    ∀ ε > (0 : ℝ), ∃ᶠ m : ℕ in atTop,
      ((m + 1 : ℕ) : ℝ) * (∏ j : Fin k, Real.distInt (((m + 1 : ℕ) : ℝ) * x j)) < ε := by
  let F : ℕ → ℝ := fun n ↦ (n : ℝ) * ∏ j : Fin k, Real.distInt ((n : ℝ) * x j)
  intro ε hε
  rw [Filter.frequently_atTop]
  intro N
  by_cases hzero : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ F n₀ = 0
  · -- Step 1: If some `F n₀ = 0`, multiples `(N + 1) * n₀` also give `F = 0 < ε`.
    obtain ⟨n₀, hn₀, hFn₀⟩ := hzero
    have hn₀_ne : (n₀ : ℝ) ≠ 0 := by positivity
    have hprod0 : ∏ j : Fin k, Real.distInt ((n₀ : ℝ) * x j) = 0 :=
      (mul_eq_zero.mp hFn₀).resolve_left hn₀_ne
    obtain ⟨j₀, -, hj₀⟩ := Finset.prod_eq_zero_iff.mp hprod0
    obtain ⟨p, hp⟩ := Real.distInt_eq_zero_iff.mp hj₀
    let q : ℕ := (N + 1) * n₀
    have hq_ne : q ≠ 0 := (Nat.mul_pos (Nat.succ_pos N) (by omega)).ne'
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_one_of_ne_zero hq_ne
    have hmN : N ≤ m := by
      have hle : N + 1 ≤ q := Nat.le_mul_of_pos_right (N + 1) (by omega)
      omega
    refine ⟨m, hmN, ?_⟩
    rw [← hm_eq]
    have hxj₀ : Real.distInt ((q : ℝ) * x j₀) = 0 := by
      have hmul : (q : ℝ) * x j₀ = (((N + 1 : ℤ) * p : ℤ) : ℝ) := by
        dsimp only [q]
        push_cast
        rw [mul_assoc, hp]
      rw [hmul]
      exact Real.distInt_intCast _
    have hprod_q : ∏ j : Fin k, Real.distInt ((q : ℝ) * x j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) hxj₀
    rw [hprod_q, mul_zero]
    exact hε
  · -- Step 2: Otherwise `F n > 0` for all `n ≥ 1`, so shrinking `ε'` forces `n > N`.
    push Not at hzero
    have hFpos : ∀ n : ℕ, 1 ≤ n → 0 < F n := fun n hn ↦
      lt_of_le_of_ne (mul_nonneg (by positivity)
        (Finset.prod_nonneg fun _ _ ↦ Real.distInt_nonneg _)) (hzero n hn).symm
    let S : Finset ℝ := insert ε ((Finset.Icc 1 N).image F)
    have hSne : S.Nonempty := Finset.insert_nonempty _ _
    let ε' : ℝ := S.min' hSne
    have hε'_pos : 0 < ε' := by
      rw [Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact hε
      · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hy'
        exact hFpos n (Finset.mem_Icc.mp hn).1
    obtain ⟨n, hn1, hFn⟩ := h ε' hε'_pos
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
    have hmN : N ≤ m := by
      by_contra hlt
      have hmem : F (m + 1) ∈ S :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem F (Finset.mem_Icc.mpr ⟨hn1, by omega⟩))
      exact (Finset.min'_le S _ hmem).not_gt hFn
    exact ⟨m, hmN, hFn.trans_le (Finset.min'_le S ε (Finset.mem_insert_self _ _))⟩

/-- Equivalence of `PaperLib.NumberTheory.DiophantineApproximation.MultidimLittlewoodConjectureAt k`
($k \ge 1$) with the limit-inferior identity
$\liminf_{m \to \infty} (m + 1) \prod_{j=1}^k \|(m + 1) x_j\| = 0$. -/
theorem multidimLittlewoodConjectureAt_iff_liminf {k : ℕ} (hk : 1 ≤ k) :
    MultidimLittlewoodConjectureAt k ↔
      ∀ x : Fin k → ℝ,
        Filter.liminf
          (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) *
            ∏ j : Fin k, Real.distInt (((m + 1 : ℕ) : ℝ) * x j)) atTop = 0 := by
  rw [multidimLittlewoodConjectureAt_def]
  refine forall_congr' fun x ↦ ?_
  let g : ℕ → ℝ := fun m ↦ ((m + 1 : ℕ) : ℝ) *
    ∏ j : Fin k, Real.distInt (((m + 1 : ℕ) : ℝ) * x j)
  let B : Set ℝ := {a : ℝ | ∀ᶠ m : ℕ in atTop, a ≤ g m}
  have hlim_eq : Filter.liminf g atTop = sSup B := by
    simp [Filter.liminf_eq, B]
  have h0B : (0 : ℝ) ∈ B :=
    Eventually.of_forall fun m ↦ mul_nonneg (by positivity)
      (Finset.prod_nonneg fun _ _ ↦ Real.distInt_nonneg _)
  have hfreq1 : ∃ᶠ m : ℕ in atTop, g m ≤ 1 := frequently_succ_mul_prod_distInt_le_one hk x
  have hbdd : BddAbove B := ⟨1, fun a ha ↦ by
    obtain ⟨m, h1, h2⟩ := (ha.and_frequently hfreq1).exists
    exact h1.trans h2⟩
  have hnonneg : 0 ≤ sSup B := le_csSup hbdd h0B
  rw [hlim_eq]
  refine ⟨fun h ↦ le_antisymm ?_ hnonneg, fun hsSup ε hε ↦ ?_⟩
  · refine csSup_le ⟨0, h0B⟩ fun a ha ↦ ?_
    by_contra! ha_pos
    have hfreq_lt := frequently_mul_prod_distInt_lt_of_forall x h a ha_pos
    obtain ⟨m, hge, hlt⟩ := (ha.and_frequently hfreq_lt).exists
    exact hge.not_gt hlt
  · by_contra! hall
    have hεB : ε ∈ B := Eventually.of_forall fun m ↦ hall (m + 1) (Nat.succ_pos m)
    have hle0 : ε ≤ 0 := hsSup ▸ le_csSup hbdd hεB
    exact hle0.not_gt hε

/-- Dimensional monotonicity: the $k$-dimensional Littlewood property implies the $m$-dimensional
Littlewood property whenever $k \le m$. -/
theorem multidimLittlewoodConjectureAt_mono {k m : ℕ} (hkm : k ≤ m)
    (hk : MultidimLittlewoodConjectureAt k) :
    MultidimLittlewoodConjectureAt m := by
  rw [multidimLittlewoodConjectureAt_def] at hk ⊢
  intro x ε hε
  obtain ⟨n, hn, hlt⟩ := hk (fun i : Fin k ↦ x (Fin.castLE hkm i)) ε hε
  refine ⟨n, hn, lt_of_le_of_lt ?_ hlt⟩
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let emb : Fin k ↪ Fin m := Fin.castLEEmb hkm
  have hmap : (∏ i : Fin k, Real.distInt ((n : ℝ) * x (Fin.castLE hkm i))) =
      ∏ j ∈ Finset.univ.map emb, Real.distInt ((n : ℝ) * x j) := by
    rw [Finset.prod_map]; rfl
  rw [hmap, ← Finset.prod_compl_mul_prod (Finset.univ.map emb)]
  refine mul_le_of_le_one_left
    (Finset.prod_nonneg fun _ _ ↦ Real.distInt_nonneg _) ?_
  exact Finset.prod_le_one₀ (fun _ _ ↦ Real.distInt_nonneg _)
    fun _ _ ↦ (Real.distInt_le_half _).trans (by norm_num)

/-- In dimension $k = 2$,
`PaperLib.NumberTheory.DiophantineApproximation.MultidimLittlewoodConjectureAt 2` is equivalent to
the classical planar `TauCeti.LittlewoodConjecture`. -/
theorem multidimLittlewoodConjectureAt_two_iff_littlewoodConjecture :
    MultidimLittlewoodConjectureAt 2 ↔ TauCeti.LittlewoodConjecture := by
  rw [multidimLittlewoodConjectureAt_def, TauCeti.littlewoodConjecture_def]
  refine ⟨fun h α β ε hε ↦ ?_, fun h x ε hε ↦ ?_⟩
  · obtain ⟨n, hn, hlt⟩ := h ![α, β] ε hε
    refine ⟨n, by omega, ?_⟩
    rw [Fin.prod_univ_two] at hlt
    simpa [Real.distInt_def, mul_assoc] using hlt
  · obtain ⟨n, hn, hlt⟩ := h (x 0) (x 1) ε hε
    refine ⟨n, by omega, ?_⟩
    rw [Fin.prod_univ_two]
    simpa [Real.distInt_def, mul_assoc] using hlt

/-- The full multidimensional Littlewood conjecture ($k \ge 2$) is equivalent to the classical
planar `TauCeti.LittlewoodConjecture` ($k = 2$). -/
theorem multidimLittlewoodConjecture_iff_littlewoodConjecture :
    MultidimLittlewoodConjecture ↔ TauCeti.LittlewoodConjecture := by
  rw [multidimLittlewoodConjecture_def]
  exact ⟨fun h ↦ multidimLittlewoodConjectureAt_two_iff_littlewoodConjecture.mp (h 2 le_rfl),
    fun h k hk ↦ multidimLittlewoodConjectureAt_mono hk
      (multidimLittlewoodConjectureAt_two_iff_littlewoodConjecture.mpr h)⟩

/-- In dimension $k = 0$, the empty product equals $1$, so `MultidimLittlewoodConjectureAt 0` is
false. -/
@[simp]
theorem not_multidimLittlewoodConjectureAt_zero : ¬MultidimLittlewoodConjectureAt 0 := by
  rw [multidimLittlewoodConjectureAt_def]
  intro h
  obtain ⟨n, hn, hlt⟩ := h 0 (1 / 2) (by norm_num)
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hlt
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- Sharpness of $k \ge 2$: the $1$-dimensional analogue `MultidimLittlewoodConjectureAt 1` is
false, witnessed by $\sqrt{2}$. -/
@[simp]
theorem not_multidimLittlewoodConjectureAt_one : ¬MultidimLittlewoodConjectureAt 1 := by
  rw [multidimLittlewoodConjectureAt_def]
  intro h
  obtain ⟨c, hc, hsqrt⟩ := TauCeti.badlyApproximable_iff.mp TauCeti.badlyApproximable_sqrt_two
  obtain ⟨n, hn, hlt⟩ := h (fun _ ↦ √2) c hc
  rw [Fin.prod_univ_one, Real.distInt_def] at hlt
  exact (hsqrt n (by omega)).not_gt hlt

/-! ### Dream Theorem Conjecture for Missing-Digit Fractals -/

/-- **Dream Theorem conjecture for missing-digit measures** (Chow–Yu): for every integer $k \ge 1$
and every missing-digit measure $\mu$ on $\mathbb{R}^k$ whose support is not contained in any proper
affine subspace of $\mathbb{R}^k$, $\mu$ is both a Khinchin measure and a Gallagher measure. -/
def MissingDigitDreamConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∀ μ : Measure (Fin k → ℝ), IsMissingDigitMeasure μ →
      (∀ S : AffineSubspace ℝ (Fin k → ℝ), S ≠ ⊤ → ¬(μ.support ⊆ (S : Set (Fin k → ℝ)))) →
        IsKhinchinMeasure μ ∧ IsGallagherMeasure μ

/-- Definitional expansion of
`PaperLib.NumberTheory.DiophantineApproximation.MissingDigitDreamConjecture`. -/
theorem missingDigitDreamConjecture_def :
    MissingDigitDreamConjecture ↔
      ∀ k : ℕ, 1 ≤ k →
        ∀ μ : Measure (Fin k → ℝ), IsMissingDigitMeasure μ →
          (∀ S : AffineSubspace ℝ (Fin k → ℝ), S ≠ ⊤ → ¬(μ.support ⊆ (S : Set (Fin k → ℝ)))) →
            IsKhinchinMeasure μ ∧ IsGallagherMeasure μ := by
  rfl

/-- Equivalent formulation of
`PaperLib.NumberTheory.DiophantineApproximation.MissingDigitDreamConjecture` using the measure
condition $\mu(S) < 1$ on all proper affine subspaces $S \subsetneq \mathbb{R}^k$. -/
theorem missingDigitDreamConjecture_iff_measure_lt_one :
    MissingDigitDreamConjecture ↔
      ∀ k : ℕ, 1 ≤ k →
        ∀ μ : Measure (Fin k → ℝ), IsMissingDigitMeasure μ →
          (∀ S : AffineSubspace ℝ (Fin k → ℝ), S ≠ ⊤ → μ (S : Set (Fin k → ℝ)) < 1) →
            IsKhinchinMeasure μ ∧ IsGallagherMeasure μ := by
  rw [missingDigitDreamConjecture_def]
  refine forall_congr' fun k ↦ imp_congr_right fun _ ↦ forall_congr' fun μ ↦
    imp_congr_right fun hμ ↦ ?_
  let _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  refine imp_congr_left (forall_congr' fun S ↦ imp_congr_right fun _ ↦ ?_)
  exact (measure_coe_affineSubspace_lt_one_iff_not_support_subset μ S).symm

/-- Equivalent formulation of
`PaperLib.NumberTheory.DiophantineApproximation.MissingDigitDreamConjecture` in terms of affine
hyperplanes $\{x \in \mathbb{R}^k : \sum_j c_j x_j = t\}$ ($c \neq 0$). -/
theorem missingDigitDreamConjecture_iff_hyperplane :
    MissingDigitDreamConjecture ↔
      ∀ k : ℕ, 1 ≤ k →
        ∀ μ : Measure (Fin k → ℝ), IsMissingDigitMeasure μ →
          (∀ (c : Fin k → ℝ) (t : ℝ), c ≠ 0 →
            ¬(μ.support ⊆ {x : Fin k → ℝ | ∑ j : Fin k, c j * x j = t})) →
            IsKhinchinMeasure μ ∧ IsGallagherMeasure μ := by
  rw [missingDigitDreamConjecture_def]
  refine forall_congr' fun k ↦ imp_congr_right fun _ ↦ forall_congr' fun μ ↦
    imp_congr_right fun hμ ↦ imp_congr_left ?_
  exact forall_affineSubspace_not_subset_iff_forall_hyperplane
    hμ.isMissingDigitFractal_support.nonempty

/-- Helper: $\sum_{n=0}^\infty 2^{-(n+1)} (\log(n+1))^m < \infty$ for every $m \in \mathbb{N}$. -/
private lemma summable_inv_two_pow_mul_log_pow (m : ℕ) :
    Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ m) := by
  have hdom : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ m * (2 : ℝ)⁻¹ ^ (n + 1)) := by
    have hgeom : Summable (fun n : ℕ ↦ (n : ℝ) ^ m * ((2 : ℝ)⁻¹) ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one m (by norm_num)
    exact (summable_nat_add_iff 1).mpr hgeom
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hdom
  · have hlog : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_nonneg (by norm_cast; omega)
    positivity
  · have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hlog_nn : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_nonneg (by norm_cast; omega)
    have hlog_le : Real.log ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) :=
      (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
    calc (2 : ℝ)⁻¹ ^ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ m
        ≤ (2 : ℝ)⁻¹ ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog_le m) (by positivity)
      _ = ((n + 1 : ℕ) : ℝ) ^ m * (2 : ℝ)⁻¹ ^ (n + 1) := mul_comm _ _

/-- Helper: the Cantor–Lebesgue measure on $\{0\}$ assigns full mass $1$ to $\{0\}$. -/
private lemma cantorLebesgueMeasure_singleton_zero_at_zero (k b : ℕ) [NeZero b] :
    cantorLebesgueMeasure ({0} : Finset (Fin k → Fin b)) {(0 : Fin k → ℝ)} = 1 := by
  have hD : ({0} : Finset (Fin k → Fin b)).Nonempty := Finset.singleton_nonempty 0
  let _ : IsProbabilityMeasure (cantorLebesgueMeasure ({0} : Finset (Fin k → Fin b))) :=
    isProbabilityMeasure_cantorLebesgueMeasure hD
  have hsupp : (cantorLebesgueMeasure ({0} : Finset (Fin k → Fin b))).support =
      {(0 : Fin k → ℝ)} := by
    rw [support_cantorLebesgueMeasure hD, missingDigitFractal_singleton_zero]
  have hcompl : cantorLebesgueMeasure ({0} : Finset (Fin k → Fin b)) {(0 : Fin k → ℝ)}ᶜ = 0 := by
    rw [← hsupp]
    exact Measure.measure_compl_support
  exact (prob_compl_eq_zero_iff (measurableSet_singleton 0)).mp hcompl

/-- Sharpness of the affine-subspace exclusion in `MissingDigitDreamConjecture` ($k \ge 1$): the
binary missing-digit measure $\mu_{2,\{0\}}$ is supported on a proper affine subspace of
$\mathbb{R}^k$ and fails both `IsKhinchinMeasure` and `IsGallagherMeasure`. -/
theorem exists_missingDigitMeasure_not_khinchin_not_gallagher {k : ℕ} (hk : 1 ≤ k) :
    let μ₀ : Measure (Fin k → ℝ) := cantorLebesgueMeasure ({0} : Finset (Fin k → Fin 2))
    IsMissingDigitMeasure μ₀ ∧
      (∃ S : AffineSubspace ℝ (Fin k → ℝ), S ≠ ⊤ ∧ μ₀.support ⊆ (S : Set (Fin k → ℝ))) ∧
      ¬IsKhinchinMeasure μ₀ ∧ ¬IsGallagherMeasure μ₀ := by
  intro μ₀
  -- Step 1: Show `μ₀` is a missing-digit measure supported on the proper affine subspace `{0}`.
  have hD : ({0} : Finset (Fin k → Fin 2)).Nonempty := Finset.singleton_nonempty 0
  have hμ₀ : IsMissingDigitMeasure μ₀ := isMissingDigitMeasure_cantorLebesgueMeasure le_rfl hD
  have hsupp : μ₀.support = {(0 : Fin k → ℝ)} := by
    rw [support_cantorLebesgueMeasure hD, missingDigitFractal_singleton_zero]
  have hμ₀_zero : μ₀ {(0 : Fin k → ℝ)} = 1 :=
    cantorLebesgueMeasure_singleton_zero_at_zero k 2
  let S₀ : AffineSubspace ℝ (Fin k → ℝ) := AffineSubspace.mk' 0 ⊥
  have hS₀_ne : S₀ ≠ ⊤ := by
    intro htop
    let x₁ : Fin k → ℝ := fun _ ↦ 1
    have hx₁ : x₁ ∈ (S₀ : Set (Fin k → ℝ)) := by rw [htop]; trivial
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, sub_zero, Submodule.mem_bot] at hx₁
    have h10 : (1 : ℝ) = 0 := congrFun hx₁ ⟨0, hk⟩
    exact one_ne_zero h10
  have hsupp_sub : μ₀.support ⊆ (S₀ : Set (Fin k → ℝ)) := by
    rw [hsupp, Set.singleton_subset_iff]
    exact AffineSubspace.self_mem_mk' 0 ⊥
  let ψ : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ n
  have hψ : IsApproximationFunction ψ := isApproximationFunction_inv_two_pow
  refine ⟨hμ₀, ⟨S₀, hS₀_ne, hsupp_sub⟩, ?_, ?_⟩
  · -- Step 2: `0 ∈ simulApproxSet k ψ` gives `μ₀ (simulApproxSet k ψ) ≥ 1`, refuting Khinchin.
    intro hK
    rw [isKhinchinMeasure_def] at hK
    have hsum : Summable (fun n : ℕ ↦ ψ (n + 1) ^ k) := by
      have hdom : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) :=
        (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by positivity) (by norm_num))
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hdom
      dsimp only [ψ]
      calc ((2 : ℝ)⁻¹ ^ (n + 1)) ^ k ≤ ((2 : ℝ)⁻¹ ^ (n + 1)) ^ 1 :=
            pow_le_pow_of_le_one (by positivity)
              (pow_le_one₀ (by positivity) (by norm_num)) hk
        _ = (2 : ℝ)⁻¹ ^ (n + 1) := pow_one _
    have h0_mem : (0 : Fin k → ℝ) ∈ simulApproxSet k ψ := by
      rw [mem_simulApproxSet]
      refine ⟨zero_mem_unitHalfOpenCube k, Set.infinite_of_forall_exists_gt fun N ↦ ?_⟩
      refine ⟨N + 1, ⟨by omega, fun _ ↦ ?_⟩, Nat.lt_succ_self N⟩
      simp only [Pi.zero_apply, mul_zero, Real.distInt_zero, ψ]
      positivity
    have hge1 : 1 ≤ μ₀ (simulApproxSet k ψ) :=
      hμ₀_zero ▸ measure_mono (Set.singleton_subset_iff.mpr h0_mem)
    have heq0 : μ₀ (simulApproxSet k ψ) = 0 := (hK ψ hψ).1 hsum
    rw [heq0] at hge1
    exact zero_lt_one.not_ge hge1
  · -- Step 3: `0 ∈ multApproxSet k ψ` gives `μ₀ (multApproxSet k ψ) ≥ 1`, refuting Gallagher.
    intro hG
    rw [isGallagherMeasure_def] at hG
    have hsum : Summable (fun n : ℕ ↦ ψ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (k - 1)) :=
      summable_inv_two_pow_mul_log_pow (k - 1)
    have h0_mem : (0 : Fin k → ℝ) ∈ multApproxSet k ψ := by
      rw [mem_multApproxSet]
      refine ⟨zero_mem_unitHalfOpenCube k, Set.infinite_of_forall_exists_gt fun N ↦ ?_⟩
      refine ⟨N + 1, ⟨by omega, ?_⟩, Nat.lt_succ_self N⟩
      have hprod0 : (∏ j : Fin k, Real.distInt (((N + 1 : ℕ) : ℝ) * (0 : Fin k → ℝ) j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ⟨0, hk⟩) (by simp)
      rw [hprod0]
      positivity
    have hge1 : 1 ≤ μ₀ (multApproxSet k ψ) :=
      hμ₀_zero ▸ measure_mono (Set.singleton_subset_iff.mpr h0_mem)
    have heq0 : μ₀ (multApproxSet k ψ) = 0 := (hG ψ hψ).1 hsum
    rw [heq0] at hge1
    exact zero_lt_one.not_ge hge1

/-- Sharpness on *proper* missing-digit fractals ($k \ge 2$): the Cantor–Lebesgue measure on
$[0, 1]^{k-1} \times \{0\}$ ($\mathcal{D}_0 = \{d \in \{0, 1\}^k : d_{k-1} = 0\}$) is a proper
missing-digit measure supported in a coordinate hyperplane, and fails `IsGallagherMeasure`. -/
theorem exists_properMissingDigitMeasure_hyperplane_not_gallagher {k : ℕ} (hk : 2 ≤ k) :
    let jLast : Fin k := ⟨k - 1, by omega⟩
    let D₀ : Finset (Fin k → Fin 2) := Finset.univ.filter fun d ↦ d jLast = 0
    let μ : Measure (Fin k → ℝ) := cantorLebesgueMeasure D₀
    IsProperMissingDigitMeasure μ ∧
      (∃ S : AffineSubspace ℝ (Fin k → ℝ), S ≠ ⊤ ∧ μ.support ⊆ (S : Set (Fin k → ℝ))) ∧
      ¬IsGallagherMeasure μ := by
  classical
  intro jLast D₀ μ
  -- Step 1: Verify `2 ≤ D₀.card < 2 ^ k`, so `μ` is a proper missing-digit measure.
  let j₀ : Fin k := ⟨0, by omega⟩
  have hj0_ne : j₀ ≠ jLast := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp only [j₀, jLast] at hval
    omega
  have h0D : (0 : Fin k → Fin 2) ∈ D₀ := by simp [D₀]
  let d₁ : Fin k → Fin 2 := Pi.single j₀ 1
  have hd₁D : d₁ ∈ D₀ := by
    simp [D₀, d₁, Pi.single_eq_of_ne hj0_ne.symm]
  have hd1_ne_0 : d₁ ≠ 0 := by
    intro h
    have h1 := congrFun h j₀
    simp [d₁] at h1
  have hD_card2 : 2 ≤ D₀.card :=
    Finset.one_lt_card.mpr ⟨0, h0D, d₁, hd₁D, hd1_ne_0.symm⟩
  have h1_notMem : (fun _ : Fin k ↦ (1 : Fin 2)) ∉ D₀ := by simp [D₀]
  have hD_cardlt : D₀.card < 2 ^ k := by
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ D₀, fun huniv ↦ h1_notMem (huniv ▸ Finset.mem_univ _)⟩)
    simpa [Fintype.card_fun, Fintype.card_fin] using hlt
  have hD_ne : D₀.Nonempty := ⟨0, h0D⟩
  have hproper : IsProperMissingDigitMeasure μ :=
    (isProperMissingDigitMeasure_cantorLebesgueMeasure_iff le_rfl hD_ne).mpr ⟨hD_card2, hD_cardlt⟩
  -- Step 2: Show `μ.support` lies in the proper coordinate hyperplane `x_{k-1} = 0`.
  let L : (Fin k → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj jLast
  let S : AffineSubspace ℝ (Fin k → ℝ) := AffineSubspace.mk' 0 (LinearMap.ker L)
  have hSne : S ≠ ⊤ := by
    intro htop
    have hmem : (fun _ : Fin k ↦ (1 : ℝ)) ∈ (S : Set (Fin k → ℝ)) := by rw [htop]; trivial
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, sub_zero, LinearMap.mem_ker] at hmem
    exact one_ne_zero hmem
  have hsupp_sub : μ.support ⊆ (S : Set (Fin k → ℝ)) := by
    rw [support_cantorLebesgueMeasure hD_ne]
    intro x hx
    obtain ⟨ω, hω, rfl⟩ := mem_missingDigitFractal.mp hx
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, sub_zero, LinearMap.mem_ker]
    change missingDigitEval k 2 ω jLast = 0
    have hall0 : ∀ m : ℕ, ω m jLast = 0 := fun m ↦ (Finset.mem_filter.mp (hω m)).2
    simp [missingDigitEval_apply, hall0]
  refine ⟨hproper, ⟨S, hSne, hsupp_sub⟩, fun hG ↦ ?_⟩
  -- Step 3: Compare cylinder `C₀ = [0]` with `A` to force `μ (multApproxSet k (2 ^ -·)) > 0`.
  rw [isGallagherMeasure_def] at hG
  let ψ : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ n
  have hψ : IsApproximationFunction ψ := isApproximationFunction_inv_two_pow
  have hsum : Summable (fun n : ℕ ↦ ψ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (k - 1)) :=
    summable_inv_two_pow_mul_log_pow (k - 1)
  have hnull : μ (multApproxSet k ψ) = 0 := (hG ψ hψ).1 hsum
  let P : Measure (Fin k → Fin 2) := uniformDigitMeasure D₀
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_uniformDigitMeasure hD_ne
  let ν : Measure (ℕ → Fin k → Fin 2) := Measure.infinitePi fun _ : ℕ ↦ P
  have hμ_eq : μ = missingDigitMeasure P := cantorLebesgueMeasure_def D₀
  rw [hμ_eq, missingDigitMeasure_def,
    Measure.map_apply (measurable_missingDigitEval k 2) (measurableSet_multApproxSet k ψ)] at hnull
  let A : Set (ℕ → Fin k → Fin 2) := {ω | ω 0 = 0 ∧ ∀ m : ℕ, ω m ∈ D₀}
  have hA_sub : A ⊆ missingDigitEval k 2 ⁻¹' multApproxSet k ψ := by
    rintro ω ⟨hω0, hωD⟩
    rw [Set.mem_preimage, mem_multApproxSet]
    refine ⟨mem_unitHalfOpenCube.mpr fun j ↦ ⟨missingDigitEval_apply_nonneg k 2 ω j, ?_⟩,
      Set.infinite_of_forall_exists_gt fun N ↦ ⟨N + 1, ⟨by omega, ?_⟩, Nat.lt_succ_self N⟩⟩
    · rw [missingDigitEval_shift, hω0]
      have hle1 : missingDigitEval k 2 (fun m ↦ ω (m + 1)) j ≤ 1 :=
        missingDigitEval_apply_le_one k 2 _ j
      simp only [Pi.zero_apply, Fin.val_zero, CharP.cast_eq_zero, zero_div, zero_add]
      linarith
    · have hlast0 : missingDigitEval k 2 ω jLast = 0 := by
        have hall0 : ∀ m : ℕ, ω m jLast = 0 := fun m ↦ (Finset.mem_filter.mp (hωD m)).2
        simp [missingDigitEval_apply, hall0]
      have hprod0 : (∏ j : Fin k, Real.distInt (((N + 1 : ℕ) : ℝ) * missingDigitEval k 2 ω j)) =
          0 := Finset.prod_eq_zero (Finset.mem_univ jLast)
            (by rw [hlast0, mul_zero, Real.distInt_zero])
      rw [hprod0]
      positivity
  have hνA_zero : ν A = 0 := measure_mono_null hA_sub hnull
  have hν_compl : ν {ω : ℕ → Fin k → Fin 2 | ¬∀ m, ω m ∈ D₀} = 0 := by
    refine measure_mono_null ?_ (infinitePi_compl_positiveDigits_eq_zero P)
    intro ω hω hall
    exact hω fun m ↦ uniformDigitMeasure_singleton_ne_zero_iff.mp (Finset.mem_filter.mp (hall m)).2
  let C₀ : Set (ℕ → Fin k → Fin 2) := PiNat.wordCylinder [0]
  have hC₀_sub : C₀ ⊆ A ∪ {ω : ℕ → Fin k → Fin 2 | ¬∀ m, ω m ∈ D₀} := by
    intro ω hω
    have h0 : ω 0 = 0 := by
      simpa using PiNat.mem_wordCylinder_iff.mp hω 0 (by simp)
    by_cases hall : ∀ m : ℕ, ω m ∈ D₀
    · exact Or.inl ⟨h0, hall⟩
    · exact Or.inr hall
  have hνC₀_zero : ν C₀ = 0 :=
    measure_mono_null hC₀_sub (measure_union_null hνA_zero hν_compl)
  have hνC₀_pos : ν C₀ ≠ 0 := by
    rw [MeasureTheory.infinitePi_wordCylinder (fun _ : ℕ ↦ P) [0]]
    simp only [List.length_singleton, Fin.prod_univ_one, Fin.val_zero, List.getElem_cons_zero]
    exact uniformDigitMeasure_singleton_ne_zero_iff.mpr h0D
  exact hνC₀_pos hνC₀_zero

/-! ### Broderick–Fishman–Reich Intrinsic Very-Well-Approximable Conjecture -/

/-- **Intrinsic very-well-approximable conjecture on missing-digit fractals**
(Broderick–Fishman–Reich, 2011): for every dimension $k \ge 1$, every integer base $b \ge 2$, and
every digit set $\mathcal{D} \subseteq \{0,\dots,b-1\}^k$ such that $\mathcal{K}_{b,\mathcal{D}}$
is a proper missing-digit fractal not contained in any proper affine subspace of $\mathbb{R}^k$,
$\mu_{b,\mathcal{D}}(W_k^{\mathcal{K}_{b,\mathcal{D}}}(\tau)) = 0$ for all $\tau > 0$. -/
def IntrinsicVWAConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∀ b : ℕ, 2 ≤ b →
      ∀ D : Finset (Fin k → Fin b),
        IsProperMissingDigitFractal (missingDigitFractal D) →
          (∀ S : AffineSubspace ℝ (Fin k → ℝ), S ≠ ⊤ →
            ¬(missingDigitFractal D ⊆ (S : Set (Fin k → ℝ)))) →
            ∀ τ : ℝ, 0 < τ →
              cantorLebesgueMeasure D (intrinsicPowerApproxSet k (missingDigitFractal D) τ) = 0

/-- Definitional expansion of
`PaperLib.NumberTheory.DiophantineApproximation.IntrinsicVWAConjecture`. -/
theorem intrinsicVWAConjecture_def :
    IntrinsicVWAConjecture ↔
      ∀ k : ℕ, 1 ≤ k →
        ∀ b : ℕ, 2 ≤ b →
          ∀ D : Finset (Fin k → Fin b),
            IsProperMissingDigitFractal (missingDigitFractal D) →
              (∀ S : AffineSubspace ℝ (Fin k → ℝ), S ≠ ⊤ →
                ¬(missingDigitFractal D ⊆ (S : Set (Fin k → ℝ)))) →
                ∀ τ : ℝ, 0 < τ →
                  cantorLebesgueMeasure D
                    (intrinsicPowerApproxSet k (missingDigitFractal D) τ) = 0 := by
  rfl

/-- Equivalent formulation of
`PaperLib.NumberTheory.DiophantineApproximation.IntrinsicVWAConjecture` in terms of affine
hyperplanes $\{x \in \mathbb{R}^k : \sum_j c_j x_j = t\}$ ($c \neq 0$). -/
theorem intrinsicVWAConjecture_iff_hyperplane :
    IntrinsicVWAConjecture ↔
      ∀ k : ℕ, 1 ≤ k →
        ∀ b : ℕ, 2 ≤ b →
          ∀ D : Finset (Fin k → Fin b),
            IsProperMissingDigitFractal (missingDigitFractal D) →
              (∀ (c : Fin k → ℝ) (t : ℝ), c ≠ 0 →
                ¬(missingDigitFractal D ⊆ {x : Fin k → ℝ | ∑ j : Fin k, c j * x j = t})) →
                ∀ τ : ℝ, 0 < τ →
                  cantorLebesgueMeasure D
                    (intrinsicPowerApproxSet k (missingDigitFractal D) τ) = 0 := by
  rw [intrinsicVWAConjecture_def]
  refine forall_congr' fun k ↦ imp_congr_right fun _ ↦ forall_congr' fun b ↦
    imp_congr_right fun _ ↦ forall_congr' fun D ↦ imp_congr_right fun hprop ↦
      imp_congr_left ?_
  have hK : IsMissingDigitFractal (missingDigitFractal D) :=
    ((isProperMissingDigitFractal_def _).mp hprop).1
  exact forall_affineSubspace_not_subset_iff_forall_hyperplane hK.nonempty

/-- Sharpness of properness and affine-subspace non-containment in `IntrinsicVWAConjecture`: for
the degenerate alphabet $\mathcal{D} = \{0\}$ ($b \ge 1$), the Cantor–Lebesgue measure assigns full
mass $1 \neq 0$ to $W_k^{\mathcal{K}_{b,\{0\}}}(\tau)$ for every $\tau \in \mathbb{R}$. -/
@[grind =]
theorem cantorLebesgueMeasure_singleton_zero_intrinsicPowerApproxSet {k b : ℕ} [NeZero b]
    (τ : ℝ) :
    cantorLebesgueMeasure ({0} : Finset (Fin k → Fin b))
      (intrinsicPowerApproxSet k
        (missingDigitFractal ({0} : Finset (Fin k → Fin b))) τ) = 1 := by
  let D : Finset (Fin k → Fin b) := {0}
  have hD : D.Nonempty := Finset.singleton_nonempty 0
  let μ₀ : Measure (Fin k → ℝ) := cantorLebesgueMeasure D
  let _ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_cantorLebesgueMeasure hD
  have hμ₀_zero : μ₀ {(0 : Fin k → ℝ)} = 1 :=
    cantorLebesgueMeasure_singleton_zero_at_zero k b
  have h0_mem : (0 : Fin k → ℝ) ∈ intrinsicPowerApproxSet k (missingDigitFractal D) τ := by
    rw [mem_intrinsicPowerApproxSet, missingDigitFractal_singleton_zero]
    refine ⟨zero_mem_unitHalfOpenCube k, ?_⟩
    have hinf : (Set.range fun n : ℕ ↦ ((0 : Fin k → ℤ), n + 1)).Infinite :=
      Set.infinite_range_of_injective fun m n hmn ↦ by simpa using Prod.mk.inj hmn
    refine Set.Infinite.mono ?_ hinf
    rintro _ ⟨n, rfl⟩
    refine ⟨Nat.succ_pos n, ?_, fun _ ↦ ?_⟩
    · rw [Set.mem_singleton_iff]
      ext j
      simp
    · simp only [Pi.zero_apply, Int.cast_zero, zero_div, sub_self, abs_zero]
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      exact div_pos (Real.rpow_pos_of_pos hn_pos (-τ)) hn_pos
  exact le_antisymm prob_le_one
    (hμ₀_zero ▸ measure_mono (Set.singleton_subset_iff.mpr h0_mem))

end PaperLib.NumberTheory.DiophantineApproximation
