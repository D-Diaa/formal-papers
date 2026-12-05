module

public import PaperLib.NumberTheory.MultipleZeta.DoubleShuffleScheme
public import Mathlib.Algebra.Lie.Graded
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Linearized Ihara Lie Algebra and $\mathfrak{dm}_0$

This module develops the Lie-theoretic foundations for Racinet's linearized double
shuffle theory under standard Lean axioms:
1. **Ambient Ihara Lie algebra (`PaperLib.MultipleZeta.IharaLie`)**: completed noncommutative
   power series $f \in \mathbb{Q}\langle\langle x, y\rangle\rangle$ with zero constant term,
   equipped with the continuous Ihara derivation `iharaDeriv f` ($x \mapsto 0$,
   $y \mapsto y f - f y$) and the Ihara bracket $\{f, g\} = D_f(g) - D_g(f) + [f, g]$, proved
   to be a genuine Mathlib `LieRing` and `LieAlgebra ℚ IharaLie`.
2. **Weight subspaces and graded polynomial subalgebra**: `IharaLie.weightSubmodule n` (proved
   finite-dimensional and bracket-compatible) and the `GradedLieAlgebra` subalgebra
   `IharaLie.polyLieSubalgebra`.
3. **Linearized double shuffle space $\mathfrak{dm}_0$ (`PaperLib.MultipleZeta.dm0Submodule`)**:
   the $\mathbb{Q}$-subspace of `IharaLie` consisting of series vanishing on $x, y, x y$,
   shuffle-primitive, and linearized stuffle-primitive on $\Pi_{\mathcal{Y}}(f) +
   \mathrm{linCorr}(f)$, together with its weight-$n$ graded subspaces `dm0Weight n` (proved
   finite-dimensional for all $n$ and vanishing for $n \le 2$).

The universal enveloping algebra weight grading and graded dual $\mathcal{U}(L)^\vee$ are
constructed in `PaperLib.NumberTheory.MultipleZeta.DoubleShuffleDual`.

## Main definitions

- `PaperLib.MultipleZeta.iharaDerivWord`, `PaperLib.MultipleZeta.iharaDeriv`: word-level and
  continuous Ihara derivations sending $x \mapsto 0$ and $y \mapsto y f - f y$.
- `PaperLib.MultipleZeta.IharaLie`: ambient Ihara Lie algebra (`LieRing`, `LieAlgebra ℚ`), with
  weight subspaces `IharaLie.weightSubmodule` and graded polynomial subalgebra
  `IharaLie.polyLieSubalgebra` (`IharaLie.polyLieWeight`).
- `PaperLib.MultipleZeta.IsShufflePrimitive`, `PaperLib.MultipleZeta.IsStufflePrimitive`,
  `PaperLib.MultipleZeta.linCorr`, `PaperLib.MultipleZeta.dm0Submodule`,
  `PaperLib.MultipleZeta.dm0LieSubalgebra`, `PaperLib.MultipleZeta.dm0Weight`: linearized double
  shuffle space $\mathfrak{dm}_0$, its weight-$n$ subspaces, and its `LieSubalgebra ℚ IharaLie`
  constructor given bracket closure.

## Main results

- `PaperLib.MultipleZeta.iharaDeriv_mul`, `PaperLib.MultipleZeta.iharaDeriv_comm`: derivation
  Leibniz rule and commutator identity $[D_f, D_g] = D_{\{f, g\}}$.
- `PaperLib.MultipleZeta.IharaLie.instLieRing`, `PaperLib.MultipleZeta.IharaLie.instLieAlgebra`,
  `PaperLib.MultipleZeta.IharaLie.bracket_mem_weightSubmodule`,
  `PaperLib.MultipleZeta.IharaLie.instGradedLieAlgebraPolyLieWeight`: Lie algebra axioms, weight
  compatibility of the Ihara bracket, and `GradedLieAlgebra` structure on `polyLieSubalgebra`.
- `PaperLib.MultipleZeta.dm0Weight_le_two_eq_bot`,
  `PaperLib.MultipleZeta.instFiniteDimensionalDm0Weight`: finite-dimensionality of `dm0Weight n`
  and vanishing in weights $\le 2$.

- `\label{def:mz_ds_lie_deriv}`: `PaperLib.MultipleZeta.iharaDerivWord`,
  `PaperLib.MultipleZeta.iharaDeriv`.
- `\label{thm:mz_ds_lie_deriv_leibniz}`: word-level and series-level Ihara derivation laws
  (`PaperLib.MultipleZeta.iharaDerivWord_*`, `PaperLib.MultipleZeta.iharaDeriv_mul`,
  `PaperLib.MultipleZeta.iharaDeriv_comm`).
- `\label{def:mz_ds_lie_algebra}`: `PaperLib.MultipleZeta.IharaLie`, algebra operations,
  `PaperLib.MultipleZeta.IharaLie.weightSubmodule`,
  `PaperLib.MultipleZeta.IharaLie.polyLieSubalgebra`,
  `PaperLib.MultipleZeta.IharaLie.polyLieWeight`.
- `\label{thm:mz_ds_lie_graded}`: `PaperLib.MultipleZeta.IharaLie.instLieRing`,
  `PaperLib.MultipleZeta.IharaLie.instLieAlgebra`,
  `PaperLib.MultipleZeta.IharaLie.bracket_mem_weightSubmodule`,
  `PaperLib.MultipleZeta.IharaLie.instGradedLieAlgebraPolyLieWeight`.
- `\label{def:mz_ds_lie_dm0}`: `PaperLib.MultipleZeta.IsShufflePrimitive`,
  `PaperLib.MultipleZeta.IsStufflePrimitive`, `PaperLib.MultipleZeta.linCorr`,
  `PaperLib.MultipleZeta.coeff_linCorr`, `PaperLib.MultipleZeta.dm0Submodule`,
  `PaperLib.MultipleZeta.dm0LieSubalgebra`, `PaperLib.MultipleZeta.dm0Weight`.
- `\label{thm:mz_ds_lie_dm0_vanishing}`:
  `PaperLib.MultipleZeta.instFiniteDimensionalDm0Weight`,
  `PaperLib.MultipleZeta.dm0Weight_le_two_eq_bot`.

## References

- G. Racinet (2002), "Doubles mélanges des polylogarithmes multiples aux racines de l'unité",
  *Publications Mathématiques de l'IHÉS* **95**, 185–231, doi:10.1007/s102400200004.
- K. Ihara, M. Kaneko, and D. Zagier (2006), "Derivation and double shuffle relations for
  multiple zeta values", *Compositio Mathematica* **142**(2), 307–338,
  doi:10.1112/s0010437x0500182x.
- J. Zhao (2016), *Multiple Zeta Functions, Multiple Polylogarithms and Their Special Values*,
  Series on Number Theory and Its Applications **12**, World Scientific, doi:10.1142/9634.
- M. Lothaire (2002), *Algebraic Combinatorics on Words*, Encyclopedia of Mathematics and Its
  Applications **90**, Cambridge University Press, doi:10.1017/cbo9781107326019.

## Tags

multiple zeta values, Ihara Lie algebra, Ihara derivation, double shuffle, linearized double shuffle
-/

public section

open MultipleZeta

namespace PaperLib.MultipleZeta

/-! ### Section 1: Continuous Ihara Derivation $D_f$ and Ambient Lie Algebra `IharaLie` -/

section IharaLieAlgebra

/-- Word-level Ihara derivation $D_f$ on a single word $u \in \{x, y\}^*$:
$D_f(a_1 \cdots a_m) = \sum_{a_j = y} a_1 \cdots a_{j-1} (y f - f y) a_{j+1} \cdots a_m$. -/
noncomputable def iharaDerivWord (f : DoubleShuffleSeries ℚ) :
    List HoffmanLetter → DoubleShuffleSeries ℚ
  | [] => 0
  | .x :: u => WordPowerSeries.ofWord [.x] * iharaDerivWord f u
  | .y :: u =>
      (WordPowerSeries.ofWord [.y] * f - f * WordPowerSeries.ofWord [.y]) *
        WordPowerSeries.ofWord u +
      WordPowerSeries.ofWord [.y] * iharaDerivWord f u

@[simp] lemma iharaDerivWord_nil (f : DoubleShuffleSeries ℚ) : iharaDerivWord f [] = 0 := by rfl

lemma iharaDerivWord_cons_x (f : DoubleShuffleSeries ℚ) (u : List HoffmanLetter) :
    iharaDerivWord f (.x :: u) = WordPowerSeries.ofWord [.x] * iharaDerivWord f u := by rfl

lemma iharaDerivWord_cons_y (f : DoubleShuffleSeries ℚ) (u : List HoffmanLetter) :
    iharaDerivWord f (.y :: u) =
      (WordPowerSeries.ofWord [.y] * f - f * WordPowerSeries.ofWord [.y]) *
        WordPowerSeries.ofWord u +
      WordPowerSeries.ofWord [.y] * iharaDerivWord f u := by rfl

lemma iharaDerivWord_singleton_x (f : DoubleShuffleSeries ℚ) :
    iharaDerivWord f [.x] = 0 := by simp [iharaDerivWord]

lemma iharaDerivWord_singleton_y (f : DoubleShuffleSeries ℚ) :
    iharaDerivWord f [.y] = WordPowerSeries.ofWord [.y] * f - f * WordPowerSeries.ofWord [.y] := by
  simp [iharaDerivWord]

lemma iharaDerivWord_append (f : DoubleShuffleSeries ℚ) (u v : List HoffmanLetter) :
    iharaDerivWord f (u ++ v) =
      iharaDerivWord f u * WordPowerSeries.ofWord v +
      WordPowerSeries.ofWord u * iharaDerivWord f v := by
  induction u with
  | nil => simp [iharaDerivWord]
  | cons a u ih =>
    cases a with
    | x =>
      change WordPowerSeries.ofWord [.x] * iharaDerivWord f (u ++ v) = _
      rw [ih, mul_add, ← mul_assoc, ← mul_assoc, WordPowerSeries.ofWord_mul_ofWord]; rfl
    | y =>
      change (WordPowerSeries.ofWord [.y] * f - f * WordPowerSeries.ofWord [.y]) *
          WordPowerSeries.ofWord (u ++ v) +
          WordPowerSeries.ofWord [.y] * iharaDerivWord f (u ++ v) = _
      have h1 : WordPowerSeries.ofWord [.y] * WordPowerSeries.ofWord u =
          (WordPowerSeries.ofWord (.y :: u) : DoubleShuffleSeries ℚ) := by
        rw [WordPowerSeries.ofWord_mul_ofWord]; rfl
      rw [ih, ← WordPowerSeries.ofWord_mul_ofWord u v, ← h1]
      simp only [iharaDerivWord]
      noncomm_ring

lemma iharaDerivWord_zero (u : List HoffmanLetter) : iharaDerivWord 0 u = 0 := by
  induction u with | nil => rfl | cons a u ih => cases a <;> simp [iharaDerivWord, ih]

lemma iharaDerivWord_add (f g : DoubleShuffleSeries ℚ) (u : List HoffmanLetter) :
    iharaDerivWord (f + g) u = iharaDerivWord f u + iharaDerivWord g u := by
  induction u with
  | nil => simp [iharaDerivWord]
  | cons a u ih =>
    cases a with
    | x => simp [iharaDerivWord, ih, mul_add]
    | y =>
      simp only [iharaDerivWord, ih]
      noncomm_ring

lemma iharaDerivWord_smul (c : ℚ) (f : DoubleShuffleSeries ℚ) (u : List HoffmanLetter) :
    iharaDerivWord (c • f) u = c • iharaDerivWord f u := by
  induction u with
  | nil => simp [iharaDerivWord]
  | cons a u ih =>
    cases a with
    | x => simp [iharaDerivWord, ih, Algebra.mul_smul_comm]
    | y =>
      simp only [iharaDerivWord, ih, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        ← smul_sub, smul_add]

private lemma iharaDerivWord_coeff_eq_zero_of_lt {f : DoubleShuffleSeries ℚ} (hf : f.coeff [] = 0) :
    ∀ {u w : List HoffmanLetter}, w.length ≤ u.length → (iharaDerivWord f u).coeff w = 0
  | [], _, _ => by simp [iharaDerivWord]
  | .x :: u, w, hw => by
    rw [iharaDerivWord, WordPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : w.take i = [.x]
    · have hlen : (w.drop i).length ≤ u.length := by
        have h1 : (w.take i).length = 1 := by rw [hi]; rfl
        have h2 : (w.take i).length + (w.drop i).length = w.length := by
          rw [← List.length_append, List.take_append_drop]
        simp only [List.length_cons] at hw; omega
      rw [iharaDerivWord_coeff_eq_zero_of_lt hf hlen, mul_zero]
    · simp [hi]
  | .y :: u, w, hw => by
    rw [iharaDerivWord, WordPowerSeries.coeff_add]
    have hcomm : ∀ v : List HoffmanLetter, v.length ≤ 1 →
        (WordPowerSeries.ofWord [HoffmanLetter.y] * f -
          f * WordPowerSeries.ofWord [HoffmanLetter.y]).coeff v = 0 := by
      intro v hv
      rcases v with _ | ⟨c, _ | ⟨d, v⟩⟩
      · simp
      · simp only [WordPowerSeries.coeff_sub, WordPowerSeries.coeff_mul]
        change (∑ i : Fin 2, _) - (∑ i : Fin 2, _) = 0
        rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp [hf]
      · simp at hv
    have hterm1 : ((WordPowerSeries.ofWord [HoffmanLetter.y] * f -
        f * WordPowerSeries.ofWord [HoffmanLetter.y]) *
        WordPowerSeries.ofWord u).coeff w = 0 := by
      rw [WordPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : w.drop i = u
      · have hlen : (w.take i).length ≤ 1 := by
          have h1 : (w.drop i).length = u.length := by rw [hi]
          have h2 : (w.take i).length + (w.drop i).length = w.length := by
            rw [← List.length_append, List.take_append_drop]
          simp only [List.length_cons] at hw; omega
        rw [hcomm _ hlen, zero_mul]
      · simp [hi]
    have hterm2 : (WordPowerSeries.ofWord [HoffmanLetter.y] * iharaDerivWord f u).coeff w = 0 := by
      rw [WordPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : w.take i = [HoffmanLetter.y]
      · have hlen : (w.drop i).length ≤ u.length := by
          have h1 : (w.take i).length = 1 := by rw [hi]; rfl
          have h2 : (w.take i).length + (w.drop i).length = w.length := by
            rw [← List.length_append, List.take_append_drop]
          simp only [List.length_cons] at hw; omega
        rw [iharaDerivWord_coeff_eq_zero_of_lt hf hlen, mul_zero]
      · simp [hi]
    rw [hterm1, hterm2, add_zero]

private lemma iharaDerivWord_coeff_eq_zero_of_ne_add {f : DoubleShuffleSeries ℚ} {m : ℕ}
    (hf : ∀ v : List HoffmanLetter, v.length ≠ m → f.coeff v = 0) :
    ∀ {u w : List HoffmanLetter}, w.length ≠ m + u.length → (iharaDerivWord f u).coeff w = 0
  | [], _, _ => by simp [iharaDerivWord]
  | .x :: u, w, hw => by
    rw [iharaDerivWord, WordPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : w.take i = [.x]
    · have hlen : (w.drop i).length ≠ m + u.length := by
        have h1 : (w.take i).length = 1 := by rw [hi]; rfl
        have h2 : (w.take i).length + (w.drop i).length = w.length := by
          rw [← List.length_append, List.take_append_drop]
        simp only [List.length_cons] at hw; omega
      rw [iharaDerivWord_coeff_eq_zero_of_ne_add hf hlen, mul_zero]
    · simp [hi]
  | .y :: u, w, hw => by
    rw [iharaDerivWord, WordPowerSeries.coeff_add]
    have hcomm : ∀ v : List HoffmanLetter, v.length ≠ m + 1 →
        (WordPowerSeries.ofWord [HoffmanLetter.y] * f -
          f * WordPowerSeries.ofWord [HoffmanLetter.y]).coeff v = 0 := by
      intro v hv
      rw [WordPowerSeries.coeff_sub, WordPowerSeries.coeff_mul, WordPowerSeries.coeff_mul]
      have hL : ∑ i : Fin (v.length + 1),
          (WordPowerSeries.ofWord [HoffmanLetter.y] : DoubleShuffleSeries ℚ).coeff (v.take i) *
            f.coeff (v.drop i) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hi : v.take i = [HoffmanLetter.y]
        · have h1 : (v.take i).length = 1 := by rw [hi]; rfl
          have h2 : (v.take i).length + (v.drop i).length = v.length := by
            rw [← List.length_append, List.take_append_drop]
          rw [hf _ (by omega), mul_zero]
        · simp [hi]
      have hR : ∑ i : Fin (v.length + 1),
          f.coeff (v.take i) *
            (WordPowerSeries.ofWord [HoffmanLetter.y] : DoubleShuffleSeries ℚ).coeff (v.drop i) =
          0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hi : v.drop i = [HoffmanLetter.y]
        · have h1 : (v.drop i).length = 1 := by rw [hi]; rfl
          have h2 : (v.take i).length + (v.drop i).length = v.length := by
            rw [← List.length_append, List.take_append_drop]
          rw [hf _ (by omega), zero_mul]
        · simp [hi]
      rw [hL, hR, sub_self]
    have hterm1 : ((WordPowerSeries.ofWord [HoffmanLetter.y] * f -
        f * WordPowerSeries.ofWord [HoffmanLetter.y]) *
        WordPowerSeries.ofWord u).coeff w = 0 := by
      rw [WordPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : w.drop i = u
      · have h1 : (w.drop i).length = u.length := by rw [hi]
        have h2 : (w.take i).length + (w.drop i).length = w.length := by
          rw [← List.length_append, List.take_append_drop]
        simp only [List.length_cons] at hw
        rw [hcomm _ (by omega), zero_mul]
      · simp [hi]
    have hterm2 : (WordPowerSeries.ofWord [HoffmanLetter.y] * iharaDerivWord f u).coeff w = 0 := by
      rw [WordPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : w.take i = [HoffmanLetter.y]
      · have h1 : (w.take i).length = 1 := by rw [hi]; rfl
        have h2 : (w.take i).length + (w.drop i).length = w.length := by
          rw [← List.length_append, List.take_append_drop]
        simp only [List.length_cons] at hw
        rw [iharaDerivWord_coeff_eq_zero_of_ne_add hf (by omega), mul_zero]
      · simp [hi]
    rw [hterm1, hterm2, add_zero]

private def allWordsOfLength : ℕ → Finset (List HoffmanLetter)
  | 0 => {[]}
  | n + 1 => (allWordsOfLength n).biUnion fun u ↦ {.x :: u, .y :: u}

private lemma mem_allWordsOfLength {n : ℕ} {u : List HoffmanLetter} :
    u ∈ allWordsOfLength n ↔ u.length = n := by
  induction n generalizing u with
  | zero => simp [allWordsOfLength]
  | succ n ih =>
    rw [allWordsOfLength, Finset.mem_biUnion]
    refine ⟨fun ⟨v, hv, huv⟩ ↦ ?_, fun hu ↦ ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at huv
      rcases huv with rfl | rfl <;> simp [ih.mp hv]
    · rcases u with _ | ⟨a, v⟩
      · simp at hu
      · exact ⟨v, ih.mpr (by simpa using hu), by cases a <;> simp⟩

private def allWordsLT (n : ℕ) : Finset (List HoffmanLetter) :=
  (Finset.range n).biUnion allWordsOfLength

private lemma mem_allWordsLT {n : ℕ} {u : List HoffmanLetter} :
    u ∈ allWordsLT n ↔ u.length < n := by
  rw [allWordsLT, Finset.mem_biUnion]
  simp only [Finset.mem_range, mem_allWordsOfLength]
  exact ⟨fun ⟨_, hk, hu⟩ ↦ hu ▸ hk, fun hu ↦ ⟨u.length, hu, rfl⟩⟩

private lemma mem_allWordsLT_succ {n : ℕ} {u : List HoffmanLetter} :
    u ∈ allWordsLT (n + 1) ↔ u.length ≤ n := by rw [mem_allWordsLT, Nat.lt_succ_iff]

/-- Continuous Ihara derivation $D_f : \mathbb{Q}\langle\langle x, y\rangle\rangle \to
\mathbb{Q}\langle\langle x, y\rangle\rangle$ sending $x \mapsto 0$ and $y \mapsto y f - f y$
(a continuous derivation whenever $f(\emptyset) = 0$). -/
noncomputable def iharaDeriv (f g : DoubleShuffleSeries ℚ) :
    DoubleShuffleSeries ℚ where
  coeff w := ∑ u ∈ allWordsLT w.length, g.coeff u * (iharaDerivWord f u).coeff w

private lemma coeff_iharaDeriv (f g : DoubleShuffleSeries ℚ) (w : List HoffmanLetter) :
    (iharaDeriv f g).coeff w =
      ∑ u ∈ allWordsLT w.length, g.coeff u * (iharaDerivWord f u).coeff w := rfl

private lemma coeff_iharaDeriv_eq_sum_of_le {f : DoubleShuffleSeries ℚ} (hf : f.coeff [] = 0)
    (g : DoubleShuffleSeries ℚ) (w : List HoffmanLetter) {N : ℕ} (hN : w.length ≤ N) :
    (iharaDeriv f g).coeff w = ∑ u ∈ allWordsLT N, g.coeff u * (iharaDerivWord f u).coeff w :=
  Finset.sum_subset (fun _ hu ↦ mem_allWordsLT.mpr ((mem_allWordsLT.mp hu).trans_le hN))
    fun _ _ hnot ↦ by
      rw [iharaDerivWord_coeff_eq_zero_of_lt hf (not_lt.mp (mt mem_allWordsLT.mpr hnot)), mul_zero]

@[simp] lemma iharaDeriv_coeff_nil (f g : DoubleShuffleSeries ℚ) :
    (iharaDeriv f g).coeff [] = 0 := by simp [coeff_iharaDeriv, allWordsLT]

@[simp] lemma iharaDeriv_zero_left (g : DoubleShuffleSeries ℚ) : iharaDeriv 0 g = 0 := by
  ext w; simp [coeff_iharaDeriv, iharaDerivWord_zero]

@[simp] lemma iharaDeriv_zero_right (f : DoubleShuffleSeries ℚ) : iharaDeriv f 0 = 0 := by
  ext w; simp [coeff_iharaDeriv]

lemma iharaDeriv_add_left (f₁ f₂ g : DoubleShuffleSeries ℚ) :
    iharaDeriv (f₁ + f₂) g = iharaDeriv f₁ g + iharaDeriv f₂ g := by
  ext w; simp [coeff_iharaDeriv, iharaDerivWord_add, mul_add, Finset.sum_add_distrib]

lemma iharaDeriv_add_right (f g₁ g₂ : DoubleShuffleSeries ℚ) :
    iharaDeriv f (g₁ + g₂) = iharaDeriv f g₁ + iharaDeriv f g₂ := by
  ext w; simp [coeff_iharaDeriv, add_mul, Finset.sum_add_distrib]

lemma iharaDeriv_smul_left (c : ℚ) (f g : DoubleShuffleSeries ℚ) :
    iharaDeriv (c • f) g = c • iharaDeriv f g := by
  ext w; simp only [coeff_iharaDeriv, iharaDerivWord_smul, WordPowerSeries.coeff_smul,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma iharaDeriv_smul_right (c : ℚ) (f g : DoubleShuffleSeries ℚ) :
    iharaDeriv f (c • g) = c • iharaDeriv f g := by
  ext w; simp only [coeff_iharaDeriv, WordPowerSeries.coeff_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] lemma iharaDeriv_ofWord {f : DoubleShuffleSeries ℚ} (hf : f.coeff [] = 0)
    (u : List HoffmanLetter) : iharaDeriv f (WordPowerSeries.ofWord u) = iharaDerivWord f u := by
  ext w; rw [coeff_iharaDeriv]
  by_cases hu : u.length < w.length
  · rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hvu; simp [hvu]
    · exact fun hnot ↦ absurd (mem_allWordsLT.mpr hu) hnot
  · rw [not_lt] at hu; rw [iharaDerivWord_coeff_eq_zero_of_lt hf hu]
    exact Finset.sum_eq_zero fun v hv ↦ by
      have hvu : v ≠ u := fun h ↦ not_le_of_gt (mem_allWordsLT.mp (h ▸ hv)) hu
      simp [hvu]

/-- Leibniz derivation law for `iharaDeriv f` whenever $f(\emptyset) = 0$. -/
theorem iharaDeriv_mul {f : DoubleShuffleSeries ℚ} (hf : f.coeff [] = 0)
    (g h : DoubleShuffleSeries ℚ) :
    iharaDeriv f (g * h) = iharaDeriv f g * h + g * iharaDeriv f h := by
  ext w
  let S := allWordsLT (w.length + w.length + 1)
  have hL : (iharaDeriv f (g * h)).coeff w =
      ∑ u ∈ S, (g * h).coeff u * (iharaDerivWord f u).coeff w :=
    coeff_iharaDeriv_eq_sum_of_le hf (g * h) w (by omega)
  have hsplit : ∀ u ∈ S, (g * h).coeff u * (iharaDerivWord f u).coeff w =
      ∑ p ∈ (allWordsLT (w.length + 1) ×ˢ allWordsLT (w.length + 1)).filter
          (fun p ↦ p.1 ++ p.2 = u),
        g.coeff p.1 * h.coeff p.2 *
          ((iharaDerivWord f p.1 * WordPowerSeries.ofWord p.2).coeff w +
           (WordPowerSeries.ofWord p.1 * iharaDerivWord f p.2).coeff w) := fun u _ ↦ by
    by_cases hu : u.length < w.length
    · rw [WordPowerSeries.coeff_mul, Finset.sum_mul]
      refine Finset.sum_bij (fun (i : Fin (u.length + 1)) _ ↦ (u.take i.val, u.drop i.val))
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨mem_allWordsLT_succ.mpr ((List.length_take_le' _ _).trans hu.le),
           mem_allWordsLT_succ.mpr (by rw [List.length_drop]; omega)⟩,
          List.take_append_drop _ _⟩)
        (fun i₁ _ i₂ _ heq ↦ Fin.ext (by
          have ht := congrArg (List.length ∘ Prod.fst) heq
          simp only [Function.comp_apply, List.length_take, Nat.min_eq_left (Fin.is_le _)] at ht
          exact ht))
        (fun p hp ↦ by
          rw [Finset.mem_filter] at hp
          exact ⟨⟨p.1.length, by rw [← hp.2, List.length_append]; omega⟩, Finset.mem_univ _,
            by ext <;> simp [← hp.2]⟩)
        (fun _ _ ↦ by
          rw [← WordPowerSeries.coeff_add, ← iharaDerivWord_append, List.take_append_drop])
    · rw [not_lt] at hu; rw [iharaDerivWord_coeff_eq_zero_of_lt hf hu, mul_zero]; symm
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [← WordPowerSeries.coeff_add, ← iharaDerivWord_append, (Finset.mem_filter.mp hp).2,
        iharaDerivWord_coeff_eq_zero_of_lt hf hu, mul_zero]
  rw [hL, Finset.sum_congr rfl hsplit, ← Finset.sum_biUnion]
  · have hdom : S.biUnion (fun u ↦ (allWordsLT (w.length + 1) ×ˢ
        allWordsLT (w.length + 1)).filter (fun p ↦ p.1 ++ p.2 = u)) =
        allWordsLT (w.length + 1) ×ˢ allWordsLT (w.length + 1) := by
      ext ⟨u₁, u₂⟩
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, mem_allWordsLT, S]
      exact ⟨fun ⟨_, _, h, _⟩ ↦ h,
        fun ⟨ha, hb⟩ ↦ ⟨u₁ ++ u₂, by rw [List.length_append]; omega, ⟨ha, hb⟩, rfl⟩⟩
    rw [hdom]
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [WordPowerSeries.coeff_add]
    congr 1
    · rw [WordPowerSeries.coeff_mul, Finset.sum_product]
      have h1 : ∀ u₁ ∈ allWordsLT (w.length + 1),
          ∑ u₂ ∈ allWordsLT (w.length + 1),
            g.coeff u₁ * h.coeff u₂ * (iharaDerivWord f u₁ * WordPowerSeries.ofWord u₂).coeff w =
          ∑ i : Fin (w.length + 1),
            g.coeff u₁ * (iharaDerivWord f u₁).coeff (w.take i) * h.coeff (w.drop i) := by
        intro u₁ _
        simp_rw [WordPowerSeries.coeff_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single (w.drop i)]
        · simp [mul_assoc, mul_comm, mul_left_comm]
        · intro u₂ _ hne; simp [hne.symm]
        · exact fun hnot ↦ absurd (mem_allWordsLT_succ.mpr (by rw [List.length_drop]; omega)) hnot
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul, ← coeff_iharaDeriv_eq_sum_of_le hf g (w.take i)
        (by rw [List.length_take]; omega)]
    · rw [WordPowerSeries.coeff_mul, Finset.sum_product]
      have h2 : ∀ u₁ ∈ allWordsLT (w.length + 1),
          ∑ u₂ ∈ allWordsLT (w.length + 1),
            g.coeff u₁ * h.coeff u₂ * (WordPowerSeries.ofWord u₁ * iharaDerivWord f u₂).coeff w =
          ∑ i : Fin (w.length + 1),
            (if w.take i = u₁ then g.coeff u₁ else 0) *
              ∑ u₂ ∈ allWordsLT (w.length + 1),
                h.coeff u₂ * (iharaDerivWord f u₂).coeff (w.drop i) := by
        intro u₁ _
        simp_rw [WordPowerSeries.coeff_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
        rw [WordPowerSeries.coeff_ofWord]; split_ifs <;> ring
      rw [Finset.sum_congr rfl h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul, Finset.sum_eq_single (w.take i)]
      · rw [ite_eq_left rfl, ← coeff_iharaDeriv_eq_sum_of_le hf h (w.drop i)
          (by rw [List.length_drop]; omega)]
      · intro u₁ _ hne; rw [ite_eq_right hne.symm]
      · exact fun hnot ↦ absurd (mem_allWordsLT_succ.mpr (List.length_take_le' _ _)) hnot
  · intro u₁ _ u₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p hp₁ hp₂
    exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)

private lemma iharaDeriv_comm_word {f g : DoubleShuffleSeries ℚ} (hf : f.coeff [] = 0)
    (hg : g.coeff [] = 0) (u : List HoffmanLetter) :
    iharaDeriv f (iharaDeriv g (WordPowerSeries.ofWord u)) -
      iharaDeriv g (iharaDeriv f (WordPowerSeries.ofWord u)) =
    iharaDeriv (iharaDeriv f g - iharaDeriv g f + (f * g - g * f)) (WordPowerSeries.ofWord u) := by
  have hbr0 : (iharaDeriv f g - iharaDeriv g f + (f * g - g * f)).coeff [] = 0 := by
    simp [hf, hg]
  induction u with
  | nil =>
    rw [iharaDeriv_ofWord hg, iharaDeriv_ofWord hf, iharaDeriv_ofWord hbr0,
      iharaDerivWord_nil, iharaDerivWord_nil, iharaDerivWord_nil,
      iharaDeriv_zero_right, iharaDeriv_zero_right, sub_self]
  | cons a u ih =>
    have hcons : (WordPowerSeries.ofWord (a :: u) : DoubleShuffleSeries ℚ) =
        WordPowerSeries.ofWord [a] * WordPowerSeries.ofWord u := by
      rw [WordPowerSeries.ofWord_mul_ofWord]; rfl
    rw [hcons, iharaDeriv_mul hg, iharaDeriv_mul hf, iharaDeriv_add_right, iharaDeriv_add_right,
      iharaDeriv_mul hf, iharaDeriv_mul hf, iharaDeriv_mul hg, iharaDeriv_mul hg,
      iharaDeriv_mul hbr0]
    have hletter :
        iharaDeriv f (iharaDeriv g (WordPowerSeries.ofWord [a])) -
          iharaDeriv g (iharaDeriv f (WordPowerSeries.ofWord [a])) =
        iharaDeriv (iharaDeriv f g - iharaDeriv g f + (f * g - g * f))
          (WordPowerSeries.ofWord [a]) := by
      cases a with
      | x =>
        simp [iharaDeriv_ofWord hf, iharaDeriv_ofWord hg, iharaDeriv_ofWord hbr0,
          iharaDerivWord_singleton_x]
      | y =>
        rw [iharaDeriv_ofWord hg, iharaDeriv_ofWord hf, iharaDeriv_ofWord hbr0,
          iharaDerivWord_singleton_y, iharaDerivWord_singleton_y, iharaDerivWord_singleton_y]
        have hsub : ∀ p q r : DoubleShuffleSeries ℚ,
            iharaDeriv p (q - r) = iharaDeriv p q - iharaDeriv p r := fun p q r ↦ by
          have h := iharaDeriv_add_right p (q - r) r
          rw [sub_add_cancel] at h; exact eq_sub_of_add_eq h.symm
        rw [hsub f, hsub g, iharaDeriv_mul hf, iharaDeriv_mul hf,
          iharaDeriv_mul hg, iharaDeriv_mul hg, iharaDeriv_ofWord hf, iharaDeriv_ofWord hg,
          iharaDerivWord_singleton_y, iharaDerivWord_singleton_y]
        noncomm_ring
    have hstep := congrArg (· * WordPowerSeries.ofWord u) hletter
    have hstep2 := congrArg (WordPowerSeries.ofWord [a] * ·) ih
    rw [sub_mul] at hstep; rw [mul_sub] at hstep2
    calc iharaDeriv f (iharaDeriv g (WordPowerSeries.ofWord [a])) * WordPowerSeries.ofWord u +
          iharaDeriv g (WordPowerSeries.ofWord [a]) * iharaDeriv f (WordPowerSeries.ofWord u) +
          (iharaDeriv f (WordPowerSeries.ofWord [a]) * iharaDeriv g (WordPowerSeries.ofWord u) +
            WordPowerSeries.ofWord [a] * iharaDeriv f (iharaDeriv g (WordPowerSeries.ofWord u))) -
          (iharaDeriv g (iharaDeriv f (WordPowerSeries.ofWord [a])) * WordPowerSeries.ofWord u +
            iharaDeriv f (WordPowerSeries.ofWord [a]) * iharaDeriv g (WordPowerSeries.ofWord u) +
            (iharaDeriv g (WordPowerSeries.ofWord [a]) * iharaDeriv f (WordPowerSeries.ofWord u) +
              WordPowerSeries.ofWord [a] *
                iharaDeriv g (iharaDeriv f (WordPowerSeries.ofWord u))))
        = (iharaDeriv f (iharaDeriv g (WordPowerSeries.ofWord [a])) * WordPowerSeries.ofWord u -
            iharaDeriv g (iharaDeriv f (WordPowerSeries.ofWord [a])) * WordPowerSeries.ofWord u) +
          (WordPowerSeries.ofWord [a] * iharaDeriv f (iharaDeriv g (WordPowerSeries.ofWord u)) -
            WordPowerSeries.ofWord [a] *
              iharaDeriv g (iharaDeriv f (WordPowerSeries.ofWord u))) := by abel
      _ = _ := by rw [hstep, hstep2]

/-- Key commutator identity for Ihara derivations:
$[D_f, D_g] = D_{\{f, g\}}$ whenever $f(\emptyset) = g(\emptyset) = 0$. -/
theorem iharaDeriv_comm {f g : DoubleShuffleSeries ℚ} (hf : f.coeff [] = 0)
    (hg : g.coeff [] = 0) (h : DoubleShuffleSeries ℚ) :
    iharaDeriv f (iharaDeriv g h) - iharaDeriv g (iharaDeriv f h) =
      iharaDeriv (iharaDeriv f g - iharaDeriv g f + (f * g - g * f)) h := by
  have hbr0 : (iharaDeriv f g - iharaDeriv g f + (f * g - g * f)).coeff [] = 0 := by
    simp [hf, hg]
  ext w
  have hcomp : ∀ p q : DoubleShuffleSeries ℚ, p.coeff [] = 0 → q.coeff [] = 0 →
      (iharaDeriv p (iharaDeriv q h)).coeff w =
        ∑ u ∈ allWordsLT w.length, h.coeff u * (iharaDeriv p (iharaDerivWord q u)).coeff w := by
    intro p q _ hq
    rw [coeff_iharaDeriv]
    have hinner : ∀ v ∈ allWordsLT w.length,
        (iharaDeriv q h).coeff v * (iharaDerivWord p v).coeff w =
          ∑ u ∈ allWordsLT w.length,
            h.coeff u * ((iharaDerivWord q u).coeff v * (iharaDerivWord p v).coeff w) := by
      intro v hv
      rw [coeff_iharaDeriv_eq_sum_of_le hq h v (mem_allWordsLT.mp hv).le, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.mul_sum, ← coeff_iharaDeriv]
  rw [WordPowerSeries.coeff_sub, hcomp f g hf hg, hcomp g f hg hf, coeff_iharaDeriv,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← mul_sub, ← WordPowerSeries.coeff_sub, ← iharaDeriv_ofWord hg u, ← iharaDeriv_ofWord hf u,
    iharaDeriv_comm_word hf hg u, iharaDeriv_ofWord hbr0 u]

/-- Ambient Ihara Lie algebra: series $f \in \mathbb{Q}\langle\langle x, y\rangle\rangle$
with zero constant term $f(\emptyset) = 0$, equipped with the Ihara bracket
$\{f, g\} = D_f(g) - D_g(f) + f g - g f$. -/
structure IharaLie where
  /-- Underlying noncommutative power series. -/
  val : DoubleShuffleSeries ℚ
  /-- Zero constant-term condition. -/
  coeff_nil : val.coeff [] = 0

namespace IharaLie

@[ext]
lemma ext {f g : IharaLie} (h : f.val = g.val) : f = g := by
  cases f; cases g; congr

/-- Zero element of `IharaLie`. -/
instance instZero : Zero IharaLie := ⟨⟨0, rfl⟩⟩

/-- Addition in `IharaLie`. -/
instance instAdd : Add IharaLie :=
  ⟨fun f g ↦ ⟨f.val + g.val, by simp [f.coeff_nil, g.coeff_nil]⟩⟩

/-- Negation in `IharaLie`. -/
instance instNeg : Neg IharaLie := ⟨fun f ↦ ⟨-f.val, by simp [f.coeff_nil]⟩⟩

/-- Subtraction in `IharaLie`. -/
instance instSub : Sub IharaLie :=
  ⟨fun f g ↦ ⟨f.val - g.val, by simp [f.coeff_nil, g.coeff_nil]⟩⟩

/-- Scalar multiplication on `IharaLie`. -/
instance instSMul {S : Type*} [SMulZeroClass S ℚ] : SMul S IharaLie :=
  ⟨fun c f ↦ ⟨c • f.val, by simp [f.coeff_nil]⟩⟩

@[simp] lemma val_zero : (0 : IharaLie).val = 0 := rfl

@[simp] lemma val_add (f g : IharaLie) : (f + g).val = f.val + g.val := rfl

@[simp] lemma val_neg (f : IharaLie) : (-f).val = -f.val := rfl

@[simp] lemma val_sub (f g : IharaLie) : (f - g).val = f.val - g.val := rfl

@[simp] lemma val_smul {S : Type*} [SMulZeroClass S ℚ] (c : S) (f : IharaLie) :
    (c • f).val = c • f.val := rfl

/-- Additive commutative group structure on `IharaLie`. -/
instance instAddCommGroup : AddCommGroup IharaLie where
  add_assoc f g h := ext (add_assoc f.val g.val h.val)
  zero_add f := ext (zero_add f.val)
  add_zero f := ext (add_zero f.val)
  nsmul n f := n • f
  nsmul_zero f := ext (zero_smul ℕ f.val)
  nsmul_succ n f := ext (succ_nsmul f.val n)
  zsmul n f := n • f
  zsmul_zero' f := ext (zero_smul ℤ f.val)
  zsmul_succ' n f := ext (SubNegMonoid.zsmul_succ' n f.val)
  zsmul_neg' n f := ext (SubNegMonoid.zsmul_neg' n f.val)
  neg_add_cancel f := ext (neg_add_cancel f.val)
  add_comm f g := ext (add_comm f.val g.val)
  sub_eq_add_neg f g := ext (sub_eq_add_neg f.val g.val)

/-- `ℚ`-module structure on `IharaLie`. -/
instance instModule : Module ℚ IharaLie where
  one_smul f := ext (one_smul ℚ f.val)
  mul_smul c₁ c₂ f := ext (mul_smul c₁ c₂ f.val)
  smul_zero c := ext (smul_zero c)
  smul_add c f g := ext (smul_add c f.val g.val)
  add_smul c₁ c₂ f := ext (add_smul c₁ c₂ f.val)
  zero_smul f := ext (zero_smul ℚ f.val)

/-- The **Ihara bracket** $\{f, g\} = D_f(g) - D_g(f) + f g - g f$ on `IharaLie`. -/
noncomputable instance instBracket : Bracket IharaLie IharaLie where
  bracket f g :=
    ⟨iharaDeriv f.val g.val - iharaDeriv g.val f.val + (f.val * g.val - g.val * f.val),
     by simp [f.coeff_nil, g.coeff_nil]⟩

lemma val_bracket (f g : IharaLie) :
    ⁅f, g⁆.val =
      iharaDeriv f.val g.val - iharaDeriv g.val f.val + (f.val * g.val - g.val * f.val) := rfl

private lemma iharaDeriv_sub_right (p q r : DoubleShuffleSeries ℚ) :
    iharaDeriv p (q - r) = iharaDeriv p q - iharaDeriv p r := by
  have h := iharaDeriv_add_right p (q - r) r; rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- Genuine Mathlib `LieRing` instance on `IharaLie` (with full proof of the Jacobi identity). -/
noncomputable instance instLieRing : LieRing IharaLie where
  add_lie f g h := ext (by
    simp only [val_bracket, val_add, iharaDeriv_add_left, iharaDeriv_add_right, add_mul, mul_add]
    abel)
  lie_add f g h := ext (by
    simp only [val_bracket, val_add, iharaDeriv_add_left, iharaDeriv_add_right, add_mul, mul_add]
    abel)
  lie_self f := ext (by simp [val_bracket])
  leibniz_lie f g h := ext (by
    have hfg := iharaDeriv_comm f.coeff_nil g.coeff_nil h.val
    have hgh := iharaDeriv_comm g.coeff_nil h.coeff_nil f.val
    have hhf := iharaDeriv_comm h.coeff_nil f.coeff_nil g.val
    have hexp : ∀ a b c : IharaLie,
        iharaDeriv a.val ⁅b, c⁆.val =
          iharaDeriv a.val (iharaDeriv b.val c.val) - iharaDeriv a.val (iharaDeriv c.val b.val) +
          (iharaDeriv a.val b.val * c.val + b.val * iharaDeriv a.val c.val -
            (iharaDeriv a.val c.val * b.val + c.val * iharaDeriv a.val b.val)) := fun a b c ↦ by
      rw [val_bracket, iharaDeriv_add_right, iharaDeriv_sub_right, iharaDeriv_sub_right,
        iharaDeriv_mul a.coeff_nil, iharaDeriv_mul a.coeff_nil]
    have hcyc : ⁅f, ⁅g, h⁆⁆.val + ⁅g, ⁅h, f⁆⁆.val + ⁅h, ⁅f, g⁆⁆.val = 0 := by
      rw [val_bracket f ⁅g, h⁆, val_bracket g ⁅h, f⁆, val_bracket h ⁅f, g⁆,
        hexp f g h, hexp g h f, hexp h f g]
      simp only [val_bracket]
      rw [← hgh, ← hhf, ← hfg]
      noncomm_ring
    have hskew : ∀ a b : IharaLie, ⁅a, b⁆ = -⁅b, a⁆ := fun a b ↦ ext (by
      simp only [val_bracket, val_neg]; abel)
    have hgoal : ⁅f, ⁅g, h⁆⁆.val - (⁅⁅f, g⁆, h⁆.val + ⁅g, ⁅f, h⁆⁆.val) =
        ⁅f, ⁅g, h⁆⁆.val + ⁅g, ⁅h, f⁆⁆.val + ⁅h, ⁅f, g⁆⁆.val := by
      rw [hskew ⁅f, g⁆ h, hskew f h, val_neg, show ⁅g, -⁅h, f⁆⁆.val = -⁅g, ⁅h, f⁆⁆.val from by
        simp only [val_bracket, val_neg]
        have hnegL : ∀ p q : DoubleShuffleSeries ℚ, iharaDeriv (-p) q = -iharaDeriv p q :=
          fun p q ↦ by simpa using iharaDeriv_smul_left (-1 : ℚ) p q
        have hnegR : ∀ p q : DoubleShuffleSeries ℚ, iharaDeriv p (-q) = -iharaDeriv p q :=
          fun p q ↦ by simpa using iharaDeriv_smul_right (-1 : ℚ) p q
        rw [hnegL, hnegR]; noncomm_ring]
      abel
    exact sub_eq_zero.mp (hgoal.trans hcyc))

/-- Genuine Mathlib `LieAlgebra ℚ IharaLie` instance. -/
noncomputable instance instLieAlgebra : LieAlgebra ℚ IharaLie where
  lie_smul c f g := ext (by
    simp only [val_bracket, val_smul, iharaDeriv_smul_right, iharaDeriv_smul_left,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_add, smul_sub])

/-- The weight-$n$ homogeneous subspace of `IharaLie`: series supported only on words of length $n$.
-/
@[expose] def weightSubmodule (n : ℕ) : Submodule ℚ IharaLie where
  carrier := { f | ∀ w : List HoffmanLetter, w.length ≠ n → f.val.coeff w = 0 }
  add_mem' {f g} hf hg w hw := by simp [hf w hw, hg w hw]
  zero_mem' _ _ := rfl
  smul_mem' c f hf w hw := by simp [hf w hw]

lemma mem_weightSubmodule_iff (n : ℕ) (f : IharaLie) :
    f ∈ weightSubmodule n ↔ ∀ w : List HoffmanLetter, w.length ≠ n → f.val.coeff w = 0 := Iff.rfl

lemma weightSubmodule_zero_eq_bot : weightSubmodule 0 = ⊥ := by
  rw [eq_bot_iff]; intro f hf; rw [Submodule.mem_bot]; apply IharaLie.ext; ext w
  cases w with
  | nil => exact f.coeff_nil
  | cons a u => exact hf (a :: u) (by simp)

/-- The Ihara bracket respects weights: `⁅weightSubmodule m, weightSubmodule n⁆ ≤
weightSubmodule (m + n)`. -/
lemma bracket_mem_weightSubmodule {m n : ℕ} {f g : IharaLie}
    (hf : f ∈ weightSubmodule m) (hg : g ∈ weightSubmodule n) :
    ⁅f, g⁆ ∈ weightSubmodule (m + n) := by
  intro w hw
  have hd : ∀ (a b : ℕ) (p q : IharaLie), p ∈ weightSubmodule a → q ∈ weightSubmodule b →
      w.length ≠ a + b → (iharaDeriv p.val q.val).coeff w = 0 := by
    intro a b p q hp hq hne
    rw [coeff_iharaDeriv]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hu : u.length = b
    · rw [iharaDerivWord_coeff_eq_zero_of_ne_add hp (by omega), mul_zero]
    · rw [hq u hu, zero_mul]
  have hm : ∀ (a b : ℕ) (p q : IharaLie), p ∈ weightSubmodule a → q ∈ weightSubmodule b →
      w.length ≠ a + b → (p.val * q.val).coeff w = 0 := by
    intro a b p q hp hq hne
    rw [WordPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hlen : (w.take i).length + (w.drop i).length = w.length := by
      rw [← List.length_append, List.take_append_drop]
    by_cases h1 : (w.take i).length = a
    · rw [hq _ (by omega), mul_zero]
    · rw [hp _ h1, zero_mul]
  rw [val_bracket, WordPowerSeries.coeff_add, WordPowerSeries.coeff_sub, WordPowerSeries.coeff_sub,
    hd m n f g hf hg hw, hd n m g f hg hf (by omega), hm m n f g hf hg hw,
    hm n m g f hg hf (by omega)]
  ring

/-- Finite-dimensionality of each weight-$n$ slice `IharaLie.weightSubmodule n` over `ℚ`. -/
instance instFiniteDimensionalWeightSubmodule (n : ℕ) :
    FiniteDimensional ℚ (weightSubmodule n) := by
  let ev : weightSubmodule n →ₗ[ℚ] (allWordsOfLength n → ℚ) :=
    { toFun := fun f w ↦ f.1.val.coeff w.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective ev := by
    intro f g hfg; apply Subtype.ext; apply IharaLie.ext; ext w
    by_cases hw : w.length = n
    · exact congrFun hfg ⟨w, mem_allWordsOfLength.mpr hw⟩
    · rw [f.2 w hw, g.2 w hw]
  exact FiniteDimensional.of_injective ev hinj

/-- The weight-graded polynomial Lie subalgebra `polyLieSubalgebra ≤ IharaLie` consisting of
finite sums of weight-homogeneous series. -/
@[expose] noncomputable def polyLieSubalgebra : LieSubalgebra ℚ IharaLie where
  __ := ⨆ n : ℕ, weightSubmodule n
  lie_mem' {f g} hf hg := by
    refine Submodule.iSup_induction weightSubmodule
      (motive := fun x ↦ ⁅x, g⁆ ∈ ⨆ n : ℕ, weightSubmodule n) hf (fun m x hx ↦ ?_) (by simp)
      (fun x y h1 h2 ↦ by rw [add_lie]; exact Submodule.add_mem _ h1 h2)
    exact Submodule.iSup_induction weightSubmodule
      (motive := fun y ↦ ⁅x, y⁆ ∈ ⨆ n : ℕ, weightSubmodule n) hg
      (fun n y hy ↦ Submodule.mem_iSup_of_mem (m + n) (bracket_mem_weightSubmodule hx hy))
      (by simp) (fun y₁ y₂ h1 h2 ↦ by rw [lie_add]; exact Submodule.add_mem _ h1 h2)

/-- Weight-$n$ homogeneous piece of `polyLieSubalgebra`. -/
@[expose] noncomputable def polyLieWeight (n : ℕ) : Submodule ℚ polyLieSubalgebra :=
  (weightSubmodule n).comap polyLieSubalgebra.incl.toLinearMap

/-- Internal direct-sum decomposition $\mathfrak{L}_{\mathrm{poly}} = \bigoplus_{n \ge 0}
`polyLieWeight n`. -/
theorem isInternal_polyLieWeight : DirectSum.IsInternal polyLieWeight := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_def]
    intro n; rw [Submodule.disjoint_def]; intro x hx1 hx2
    apply Subtype.ext; apply IharaLie.ext; ext w
    by_cases hw : w.length = n
    · have h0 : ∀ y : polyLieSubalgebra, y ∈ ⨆ i, ⨆ (_ : i ≠ n), polyLieWeight i →
          y.1.val.coeff w = 0 := fun y hy ↦
        Submodule.iSup_induction (fun i ↦ ⨆ (_ : i ≠ n), polyLieWeight i)
          (motive := fun z ↦ z.1.val.coeff w = 0) hy
          (fun i z hz ↦ Submodule.iSup_induction (fun (_ : i ≠ n) ↦ polyLieWeight i)
            (motive := fun u ↦ u.1.val.coeff w = 0) hz
            (fun hi u hu ↦ hu w (hw.trans_ne hi.symm)) rfl
            (fun a b ha hb ↦ by simp [ha, hb]))
          rfl (fun a b ha hb ↦ by simp [ha, hb])
      exact h0 x hx2
    · exact hx1 w hw
  · rw [eq_top_iff]; intro x _
    have hmem : ∀ y : IharaLie, y ∈ ⨆ n : ℕ, weightSubmodule n →
        ∀ hy : y ∈ polyLieSubalgebra, (⟨y, hy⟩ : polyLieSubalgebra) ∈ ⨆ n : ℕ, polyLieWeight n :=
      fun y hy ↦ Submodule.iSup_induction' weightSubmodule
        (motive := fun z hz ↦ (⟨z, hz⟩ : polyLieSubalgebra) ∈ ⨆ n : ℕ, polyLieWeight n)
        (fun n z hz ↦ Submodule.mem_iSup_of_mem n hz) (Submodule.zero_mem _)
        (fun a b _ _ ha hb ↦ Submodule.add_mem _ ha hb) hy |> fun h _ ↦ h
    exact hmem x.1 x.2 x.2

/-- `polyLieSubalgebra` is a genuine Mathlib `GradedLieAlgebra` under `polyLieWeight`. -/
noncomputable instance instGradedLieAlgebraPolyLieWeight : GradedLieAlgebra polyLieWeight where
  bracket_mem {_ _ _ _} hf hg := bracket_mem_weightSubmodule hf hg
  toDecomposition := isInternal_polyLieWeight.chooseDecomposition

end IharaLie

end IharaLieAlgebra

/-! ### Section 2: Linearized Double Shuffle Space $\mathfrak{dm}_0$ -/

section Dm0Submodule

/-- A series $f \in \mathbb{Q}\langle\langle x, y\rangle\rangle$ is **shuffle-primitive** iff
$(f \mid u \shuffle v) = 0$ for all non-empty words $u, v$. -/
@[expose] def IsShufflePrimitive (f : DoubleShuffleSeries ℚ) : Prop :=
  ∀ u v : List HoffmanLetter, u ≠ [] → v ≠ [] →
    shufflePairing f (ShuffleAlgebra.ofWord u * ShuffleAlgebra.ofWord v) = 0

/-- A series $\psi \in \mathbb{Q}\langle\langle \mathcal{Y}\rangle\rangle$ is
**stuffle-primitive** iff $(\psi \mid u * v) = 0$ for all non-empty words $u, v \in \mathcal{Y}^*$.
-/
@[expose] def IsStufflePrimitive (ψ : WordPowerSeries ℕ+ ℚ) : Prop :=
  ∀ u v : List ℕ+, u ≠ [] → v ≠ [] →
    stufflePairing ψ (StuffleAlgebra.ofWord u * StuffleAlgebra.ofWord v) = 0

/-- Linearized regularization correction series
$\mathrm{linCorr}(f) = \sum_{n \ge 2} \frac{(-1)^{n-1}}{n} (\Pi_{\mathcal{Y}}(f) \mid y_n) y_1^n$.
-/
@[expose] noncomputable def linCorr (f : DoubleShuffleSeries ℚ) : WordPowerSeries ℕ+ ℚ :=
  corrLogSeries f

lemma linCorr_add (f g : DoubleShuffleSeries ℚ) : linCorr (f + g) = linCorr f + linCorr g := by
  ext u; simp only [linCorr, coeff_corrLogSeries, WordPowerSeries.coeff_add, coeff_projY,
    smul_eq_mul]
  split_ifs <;> ring

lemma linCorr_smul (c : ℚ) (f : DoubleShuffleSeries ℚ) : linCorr (c • f) = c • linCorr f := by
  ext u; simp only [linCorr, coeff_corrLogSeries, WordPowerSeries.coeff_smul, coeff_projY,
    smul_eq_mul]
  split_ifs <;> ring

lemma linCorr_zero : linCorr 0 = 0 := by ext u; simp [linCorr, coeff_corrLogSeries]

lemma coeff_linCorr (f : DoubleShuffleSeries ℚ) (u : List ℕ+) :
    (linCorr f).coeff u = (corrLogSeries f).coeff u := rfl

/-- **Racinet's linearized double shuffle space** $\mathfrak{dm}_0 \subseteq \mathrm{IharaLie}$:
series $f$ with $f(\emptyset) = 0$, $f(x) = f(y) = f(xy) = 0$, shuffle-primitive, and
$\Pi_{\mathcal{Y}}(f) + \mathrm{linCorr}(f)$ stuffle-primitive. -/
@[expose] def dm0Submodule : Submodule ℚ IharaLie where
  carrier :=
    { f : IharaLie |
      f.val.coeff [.x] = 0 ∧ f.val.coeff [.y] = 0 ∧ f.val.coeff [.x, .y] = 0 ∧
      IsShufflePrimitive f.val ∧ IsStufflePrimitive (projY f.val + linCorr f.val) }
  add_mem' {f g} hf hg := by
    refine ⟨by simp [hf.1, hg.1], by simp [hf.2.1, hg.2.1], by simp [hf.2.2.1, hg.2.2.1],
      fun u v hu hv ↦ ?_, fun u v hu hv ↦ ?_⟩
    · have hadd : shufflePairing (f + g).val = shufflePairing f.val + shufflePairing g.val :=
        ShuffleAlgebra.linearMap_ext fun _ ↦ by simp
      rw [hadd, LinearMap.add_apply, hf.2.2.2.1 u v hu hv, hg.2.2.2.1 u v hu hv, add_zero]
    · have hp : projY (f + g).val + linCorr (f + g).val =
          (projY f.val + linCorr f.val) + (projY g.val + linCorr g.val) := by
        rw [IharaLie.val_add, map_add, linCorr_add]; abel
      have hadd : ∀ a b : WordPowerSeries ℕ+ ℚ,
          stufflePairing (a + b) = stufflePairing a + stufflePairing b := fun a b ↦
        StuffleAlgebra.linearMap_ext fun _ ↦ by simp
      rw [hp, hadd, LinearMap.add_apply, hf.2.2.2.2 u v hu hv, hg.2.2.2.2 u v hu hv, add_zero]
  zero_mem' := by
    refine ⟨rfl, rfl, rfl, fun u v _ _ ↦ ?_, fun u v _ _ ↦ ?_⟩
    · have h0 : shufflePairing (0 : DoubleShuffleSeries ℚ) = 0 :=
        ShuffleAlgebra.linearMap_ext fun _ ↦ by simp
      simp [h0]
    · have h0 : stufflePairing (0 : WordPowerSeries ℕ+ ℚ) = 0 :=
        StuffleAlgebra.linearMap_ext fun _ ↦ by simp
      simp [linCorr_zero, h0]
  smul_mem' c f hf := by
    refine ⟨by simp [hf.1], by simp [hf.2.1], by simp [hf.2.2.1], fun u v hu hv ↦ ?_,
      fun u v hu hv ↦ ?_⟩
    · have hsm : shufflePairing (c • f).val = c • shufflePairing f.val :=
        ShuffleAlgebra.linearMap_ext fun _ ↦ by simp
      rw [hsm, LinearMap.smul_apply, hf.2.2.2.1 u v hu hv, smul_zero]
    · have hp : projY (c • f).val + linCorr (c • f).val = c • (projY f.val + linCorr f.val) := by
        rw [IharaLie.val_smul, map_smul, linCorr_smul, smul_add]
      have hsm : ∀ a : WordPowerSeries ℕ+ ℚ, stufflePairing (c • a) = c • stufflePairing a :=
        fun a ↦ StuffleAlgebra.linearMap_ext fun _ ↦ by simp
      rw [hp, hsm, LinearMap.smul_apply, hf.2.2.2.2 u v hu hv, smul_zero]

/-- Construct the `LieSubalgebra ℚ IharaLie` on `dm0Submodule` from a proof of bracket closure. -/
@[expose] def dm0LieSubalgebra
    (hclosed : ∀ f g : IharaLie, f ∈ dm0Submodule → g ∈ dm0Submodule → ⁅f, g⁆ ∈ dm0Submodule) :
    LieSubalgebra ℚ IharaLie where
  __ := dm0Submodule
  lie_mem' := hclosed _ _

/-- Weight-$n$ graded subspace $\mathfrak{dm}_{0, n} = \mathfrak{dm}_0 \cap \mathrm{IharaLie}_n$.
-/
@[expose] def dm0Weight (n : ℕ) : Submodule ℚ IharaLie :=
  dm0Submodule ⊓ IharaLie.weightSubmodule n

/-- Each weight-$n$ subspace `dm0Weight n` is finite-dimensional over `ℚ`. -/
instance instFiniteDimensionalDm0Weight (n : ℕ) : FiniteDimensional ℚ (dm0Weight n) :=
  FiniteDimensional.of_injective (Submodule.inclusion inf_le_right)
    (Submodule.inclusion_injective inf_le_right)

/-- **Vanishing of $\mathfrak{dm}_0$ in weights $\le 2$**:
every element of `dm0Weight n` for $n \le 2$ is zero. -/
theorem dm0Weight_le_two_eq_bot {n : ℕ} (hn : n ≤ 2) : dm0Weight n = ⊥ := by
  rw [eq_bot_iff]; intro f ⟨hdm, hwt⟩
  rw [Submodule.mem_bot]; apply IharaLie.ext; ext w
  change f.val.coeff w = 0
  by_cases hw : w.length = n
  · rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · exact f.coeff_nil
    · cases a
      · exact hdm.1
      · exact hdm.2.1
    · have hsh := hdm.2.2.2.1
      have hpair : ∀ p q : HoffmanLetter, listShuffle [p] [q] = [[p, q], [q, p]] := fun p q ↦ by
        simp [listShuffle_cons_cons]
      cases a <;> cases b
      · have hxx := hsh [.x] [.x] (by decide) (by decide)
        rw [ShuffleAlgebra.ofWord_mul_ofWord, hpair] at hxx
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, map_add, shufflePairing_ofWord] at hxx
        linarith
      · exact hdm.2.2.1
      · have hxy := hsh [.x] [.y] (by decide) (by decide)
        rw [ShuffleAlgebra.ofWord_mul_ofWord, hpair] at hxy
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, map_add, shufflePairing_ofWord] at hxy
        rw [hdm.2.2.1, zero_add] at hxy; exact hxy
      · have hyy := hsh [.y] [.y] (by decide) (by decide)
        rw [ShuffleAlgebra.ofWord_mul_ofWord, hpair] at hyy
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, map_add, shufflePairing_ofWord] at hyy
        linarith
    · simp only [List.length_cons] at hw; omega
  · exact hwt w hw

end Dm0Submodule

end PaperLib.MultipleZeta
