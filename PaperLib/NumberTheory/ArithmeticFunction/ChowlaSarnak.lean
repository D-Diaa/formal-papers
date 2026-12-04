/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

/-!
# Chowla's Conjecture, Sequence Topological Entropy, and Sarnak's Theorem

This module formalizes the canonical open **Chowla Conjecture** on multiple correlations of the
Liouville function `ArithmeticFunction.liouville`, **sequence topological entropy** (valued in
`ℝ≥0∞`, avoiding the `Real.sInf_empty = 0` totalization collision on infinite-entropy bounded
sequences), **deterministic sequences**, the canonical open **Sarnak Conjecture**, and **Sarnak's
theorem that Chowla's conjecture implies Sarnak's conjecture** (along arbitrary filters, uniformly
across growing families of intervals, and globally via Tao's `2k`-th moment method), together with
positive and negative determinism witnesses.

All open conjectures are stated purely as `Prop` predicates following Mathlib's `RiemannHypothesis`
pattern; every theorem in this file is proved unconditionally under standard Lean axioms.

## Main definitions

* `ArithmeticFunction.liouvilleInt`: integer-extended Liouville function equal to
  `liouville n.toNat` for `n > 0` and `0` for `n ≤ 0`.
* `ArithmeticFunction.ChowlaConjectureAt`, `ArithmeticFunction.ChowlaConjecture`: Chowla's
  `k`-point correlation conjecture at a shift tuple `h : Fin k → ℤ` and globally.
* `ArithmeticFunction.HasSeqEntropyLE`, `ArithmeticFunction.seqTopologicalEntropy`: bounded
  sequence topological entropy in `ℝ≥0∞`.
* `ArithmeticFunction.IsDeterministic`: zero sequence topological entropy predicate
  (`HasSeqEntropyLE f 0`).
* `ArithmeticFunction.SarnakConjecture`: Sarnak's disjointness conjecture for `liouville` against
  every deterministic sequence.

## Main results

* `ArithmeticFunction.liouville_sq`, `ArithmeticFunction.abs_liouville_le_one`,
  `ArithmeticFunction.liouvilleInt_sq_of_pos`, `ArithmeticFunction.abs_liouvilleInt_le_one`: basic
  square and unit-bound identities for `liouville` and `liouvilleInt`.
* `ArithmeticFunction.HasSeqEntropyLE.mono`, `ArithmeticFunction.HasSeqEntropyLE.nonneg`,
  `ArithmeticFunction.seqTopologicalEntropy_le_ofReal_iff`,
  `ArithmeticFunction.isDeterministic_iff_seqTopologicalEntropy_eq_zero`,
  `ArithmeticFunction.isDeterministic_iff_bounded_and_seqTopologicalEntropy_eq_zero`: order and
  entropy-zero characterizations.
* `ArithmeticFunction.tendsto_sarnak_of_chowla_filter`,
  `ArithmeticFunction.tendsto_sarnak_on_intervals_of_chowla`,
  `ArithmeticFunction.sarnakConjecture_of_chowlaConjecture`: Sarnak's theorem that Chowla's
  conjecture implies Sarnak's conjecture.
* `ArithmeticFunction.isDeterministic_periodic`, `ArithmeticFunction.isDeterministic_const`,
  `ArithmeticFunction.exists_bounded_seqTopologicalEntropy_eq_log_two`,
  `ArithmeticFunction.exists_bounded_not_isDeterministic`: periodic determinism and explicit
  binary universal sequence witnessing entropy `ENNReal.ofReal (Real.log 2)`.

## References

* S. Chowla, *The Riemann Hypothesis and Hilbert's Tenth Problem*, Gordon and Breach, New York,
  1965.
* P. Sarnak, *Three lectures on the Möbius function, randomness and dynamics*, IAS, 2011.
* T. Tao, *The Chowla conjecture and the Sarnak conjecture*, 2012; and *Equivalence of the
  Logarithmically Averaged Chowla and Sarnak Conjectures*, in *Number Theory: Diophantine Problems,
  Uniform Distribution and Applications*, Springer, 2017, pp. 391–421,
  `doi:10.1007/978-3-319-55357-3_21`.
* E. H. El Abdalaoui, J. Kułaga-Przymus, M. Lemańczyk, and T. de la Rue, *The Chowla and the
  Sarnak conjectures from ergodic theory point of view*, Discrete Contin. Dyn. Syst. **37**
  (2017), no. 6, 2899–2944, `doi:10.3934/dcds.2017125`.
* S. Ferenczi, J. Kułaga-Przymus, and M. Lemańczyk, *Sarnak's Conjecture: What's New*, in
  *Ergodic Theory and Dynamical Systems in their Interactions with Arithmetics and Combinatorics*,
  Springer, 2018, pp. 163–235, `doi:10.1007/978-3-319-74908-2_11`.

## Tags

Liouville function, Chowla conjecture, Sarnak conjecture, sequence topological entropy,
deterministic sequence
-/

public section

open Filter Finset
open scoped Topology ENNReal

namespace ArithmeticFunction

/-! ### Integer-extended Liouville function and Chowla's conjecture -/

section LiouvilleInt

/-- For every nonzero natural number `n`, `liouville n ^ 2 = 1`. -/
theorem liouville_sq {n : ℕ} (hn : n ≠ 0) : liouville n ^ 2 = 1 := by
  rw [liouville_apply hn, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

/-- The Liouville function satisfies `|liouville n| ≤ 1` for all `n : ℕ`. -/
theorem abs_liouville_le_one (n : ℕ) : |liouville n| ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [liouville_apply hn, abs_pow, abs_neg, abs_one, one_pow]

/-- Integer-extended Liouville function, equal to `liouville n.toNat` for `n > 0` and `0` for
`n ≤ 0`. -/
@[expose] def liouvilleInt (n : ℤ) : ℤ := if 0 < n then liouville n.toNat else 0

/-- Definitional unfolding of `ArithmeticFunction.liouvilleInt`. -/
theorem liouvilleInt_def (n : ℤ) :
    liouvilleInt n = if 0 < n then liouville n.toNat else 0 := rfl

/-- On positive integers `n > 0`, `liouvilleInt n = liouville n.toNat`. -/
@[simp] theorem liouvilleInt_of_pos {n : ℤ} (hn : 0 < n) : liouvilleInt n = liouville n.toNat :=
  ite_eq_left hn

/-- On nonpositive integers `n ≤ 0`, `liouvilleInt n = 0`. -/
@[simp] theorem liouvilleInt_of_nonpos {n : ℤ} (hn : n ≤ 0) : liouvilleInt n = 0 :=
  ite_eq_right (not_lt.mpr hn)

/-- On positive natural numbers cast to `ℤ`, `liouvilleInt (n : ℤ) = liouville n`. -/
theorem liouvilleInt_natCast_of_pos {n : ℕ} (hn : 0 < n) : liouvilleInt (n : ℤ) = liouville n := by
  rw [liouvilleInt_of_pos (Int.natCast_pos.mpr hn), Int.toNat_natCast]

/-- On all natural numbers cast to `ℤ`, `liouvilleInt (n : ℤ) = liouville n`. -/
@[simp] theorem liouvilleInt_natCast (n : ℕ) : liouvilleInt (n : ℤ) = liouville n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact liouvilleInt_natCast_of_pos hn

/-- The integer-extended Liouville function satisfies `|liouvilleInt n| ≤ 1` for all `n : ℤ`. -/
@[simp] theorem abs_liouvilleInt_le_one (n : ℤ) : |liouvilleInt n| ≤ 1 := by
  by_cases hn : 0 < n
  · rw [liouvilleInt_of_pos hn]; exact abs_liouville_le_one n.toNat
  · rw [liouvilleInt_of_nonpos (not_lt.mp hn), abs_zero]; exact zero_le_one

/-- For every positive integer `n > 0`, `liouvilleInt n ^ 2 = 1`. -/
theorem liouvilleInt_sq_of_pos {n : ℤ} (hn : 0 < n) : liouvilleInt n ^ 2 = 1 := by
  rw [liouvilleInt_of_pos hn]; exact liouville_sq (by omega)

/-- Chowla's `k`-point correlation conjecture at a shift tuple `h : Fin k → ℤ`:
`(1 / x) * ∑_{1 ≤ n ≤ ⌊x⌋₊} ∏_{i : Fin k} λ(n + h i) → 0` as `x → ∞`. -/
@[expose] def ChowlaConjectureAt (k : ℕ) (h : Fin k → ℤ) : Prop :=
  Tendsto (fun x : ℝ ↦
      (1 / x) * ∑ n ∈ Icc 1 ⌊x⌋₊, ((∏ i : Fin k, liouvilleInt ((n : ℤ) + h i) : ℤ) : ℝ))
    atTop (nhds 0)

/-- Definitional unfolding of `ArithmeticFunction.ChowlaConjectureAt`. -/
theorem chowlaConjectureAt_def (k : ℕ) (h : Fin k → ℤ) :
    ChowlaConjectureAt k h = Tendsto (fun x : ℝ ↦
        (1 / x) * ∑ n ∈ Icc 1 ⌊x⌋₊, ((∏ i : Fin k, liouvilleInt ((n : ℤ) + h i) : ℤ) : ℝ))
      atTop (nhds 0) := rfl

/-- Characterization of `ArithmeticFunction.ChowlaConjectureAt`. -/
theorem chowlaConjectureAt_iff {k : ℕ} {h : Fin k → ℤ} :
    ChowlaConjectureAt k h ↔ Tendsto (fun x : ℝ ↦
        (1 / x) * ∑ n ∈ Icc 1 ⌊x⌋₊, ((∏ i : Fin k, liouvilleInt ((n : ℤ) + h i) : ℤ) : ℝ))
      atTop (nhds 0) := Iff.rfl

/-- Canonical open **Chowla Conjecture**: for every `k > 0` and every injective tuple of integer
shifts `h : Fin k → ℤ`, the `k`-point correlation average of `liouvilleInt` tends to `0`. -/
@[expose] def ChowlaConjecture : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (h : Fin k → ℤ), Function.Injective h → ChowlaConjectureAt k h

/-- Definitional unfolding of `ArithmeticFunction.ChowlaConjecture`. -/
theorem chowlaConjecture_def :
    ChowlaConjecture =
      (∀ (k : ℕ), 0 < k → ∀ (h : Fin k → ℤ), Function.Injective h → ChowlaConjectureAt k h) := rfl

/-- Characterization of `ArithmeticFunction.ChowlaConjecture`. -/
theorem chowlaConjecture_iff :
    ChowlaConjecture ↔
      ∀ (k : ℕ), 0 < k → ∀ (h : Fin k → ℤ), Function.Injective h → ChowlaConjectureAt k h :=
  Iff.rfl

end LiouvilleInt

/-! ### Sequence topological entropy, determinism, and Sarnak's conjecture -/

section SequenceEntropy

/-- A complex sequence `f : ℕ → ℂ` has sequence topological entropy at most `σ : ℝ` if `f` is
bounded and, for every `ε > 0` and `δ > 0`, there is `C₀ > 0` such that for all `m ≥ 1` the set of
length-`m` blocks `{(f (n + 1), ..., f (n + m))}_{n ≥ 1} ⊂ ℂ^m` can be covered in the `ℓ^∞` metric
by at most `C₀ * exp ((σ + δ) * m)` closed balls of radius `ε`. -/
@[expose] def HasSeqEntropyLE (f : ℕ → ℂ) (σ : ℝ) : Prop :=
  (∃ M : ℝ, ∀ n : ℕ, ‖f n‖ ≤ M) ∧
    ∀ ε > 0, ∀ δ > 0, ∃ C₀ > 0, ∀ m : ℕ, 1 ≤ m →
      ∃ S : Finset (Fin m → ℂ), (S.card : ℝ) ≤ C₀ * Real.exp ((σ + δ) * m) ∧
        ∀ n : ℕ, 1 ≤ n → ∃ w ∈ S, ∀ j : Fin m, ‖f (n + j.1 + 1) - w j‖ ≤ ε

/-- Definitional unfolding of `ArithmeticFunction.HasSeqEntropyLE`. -/
theorem hasSeqEntropyLE_def (f : ℕ → ℂ) (σ : ℝ) :
    HasSeqEntropyLE f σ =
      ((∃ M : ℝ, ∀ n : ℕ, ‖f n‖ ≤ M) ∧
        ∀ ε > 0, ∀ δ > 0, ∃ C₀ > 0, ∀ m : ℕ, 1 ≤ m →
          ∃ S : Finset (Fin m → ℂ), (S.card : ℝ) ≤ C₀ * Real.exp ((σ + δ) * m) ∧
            ∀ n : ℕ, 1 ≤ n → ∃ w ∈ S, ∀ j : Fin m, ‖f (n + j.1 + 1) - w j‖ ≤ ε) := rfl

/-- Characterization of `ArithmeticFunction.HasSeqEntropyLE`. -/
theorem hasSeqEntropyLE_iff {f : ℕ → ℂ} {σ : ℝ} :
    HasSeqEntropyLE f σ ↔
      (∃ M : ℝ, ∀ n : ℕ, ‖f n‖ ≤ M) ∧
        ∀ ε > 0, ∀ δ > 0, ∃ C₀ > 0, ∀ m : ℕ, 1 ≤ m →
          ∃ S : Finset (Fin m → ℂ), (S.card : ℝ) ≤ C₀ * Real.exp ((σ + δ) * m) ∧
            ∀ n : ℕ, 1 ≤ n → ∃ w ∈ S, ∀ j : Fin m, ‖f (n + j.1 + 1) - w j‖ ≤ ε := Iff.rfl

/-- Monotonicity of `HasSeqEntropyLE` in the entropy upper bound `σ`. -/
theorem HasSeqEntropyLE.mono {f : ℕ → ℂ} {σ₁ σ₂ : ℝ} (h : HasSeqEntropyLE f σ₁)
    (hle : σ₁ ≤ σ₂) : HasSeqEntropyLE f σ₂ := by
  refine ⟨h.1, fun ε hε δ hδ ↦ ?_⟩
  obtain ⟨C₀, hC₀, hcov⟩ := h.2 ε hε δ hδ
  refine ⟨C₀, hC₀, fun m hm ↦ ?_⟩
  obtain ⟨S, hcard, hball⟩ := hcov m hm
  exact ⟨S, hcard.trans (by gcongr), hball⟩

/-- Any valid entropy upper bound `σ` for a sequence `f : ℕ → ℂ` must be nonnegative. -/
theorem HasSeqEntropyLE.nonneg {f : ℕ → ℂ} {σ : ℝ} (h : HasSeqEntropyLE f σ) : 0 ≤ σ := by
  by_contra hlt; push Not at hlt
  obtain ⟨C₀, _, hcov⟩ := h.2 1 one_pos (-σ / 2) (by linarith)
  set m : ℕ := ⌈2 * C₀ / (-σ)⌉₊ + 1
  obtain ⟨S, hcard, hball⟩ := hcov m (Nat.succ_pos _)
  obtain ⟨w, hw, _⟩ := hball 1 le_rfl
  have hSpos : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.one_le_card.mpr ⟨w, hw⟩
  have hm_ge : 2 * C₀ / (-σ) < m :=
    (Nat.le_ceil _).trans_lt (by push_cast [m]; linarith)
  have hprod : C₀ < (-σ / 2) * m := by
    linarith only [(div_lt_iff₀ (by linarith only [hlt] : 0 < -σ)).mp hm_ge]
  have hexp_mul : Real.exp ((σ + -σ / 2) * m) * Real.exp ((-σ / 2) * m) = 1 := by
    rw [← Real.exp_add, show (σ + -σ / 2) * m + (-σ / 2) * m = 0 by ring, Real.exp_zero]
  have h1 : Real.exp ((-σ / 2) * m) ≤ C₀ := by
    have hmul := mul_le_mul_of_nonneg_right (hSpos.trans hcard) (Real.exp_pos ((-σ / 2) * m)).le
    rwa [one_mul, mul_assoc, hexp_mul, mul_one] at hmul
  linarith only [hprod, h1, Real.add_one_le_exp ((-σ / 2) * m)]

/-- The **sequence topological entropy** of `f : ℕ → ℂ` valued in `ℝ≥0∞`, defined as the infimum of
`ENNReal.ofReal σ` over all `σ ≥ 0` with `HasSeqEntropyLE f σ`. Unbounded sequences and bounded
sequences of infinite topological entropy have entropy `⊤`. -/
@[expose] noncomputable def seqTopologicalEntropy (f : ℕ → ℂ) : ℝ≥0∞ :=
  sInf (ENNReal.ofReal '' { σ : ℝ | 0 ≤ σ ∧ HasSeqEntropyLE f σ })

/-- Definitional unfolding of `ArithmeticFunction.seqTopologicalEntropy`. -/
theorem seqTopologicalEntropy_def (f : ℕ → ℂ) :
    seqTopologicalEntropy f =
      sInf (ENNReal.ofReal '' { σ : ℝ | 0 ≤ σ ∧ HasSeqEntropyLE f σ }) := rfl

/-- For every `σ ≥ 0`, `seqTopologicalEntropy f ≤ ENNReal.ofReal σ` if and only if
`HasSeqEntropyLE f σ`. -/
theorem seqTopologicalEntropy_le_ofReal_iff {f : ℕ → ℂ} {σ : ℝ} (hσ : 0 ≤ σ) :
    seqTopologicalEntropy f ≤ ENNReal.ofReal σ ↔ HasSeqEntropyLE f σ := by
  refine ⟨fun hle ↦ ?_, fun h ↦ sInf_le ⟨σ, ⟨hσ, h⟩, rfl⟩⟩
  have hne : (ENNReal.ofReal '' { τ : ℝ | 0 ≤ τ ∧ HasSeqEntropyLE f τ }).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [seqTopologicalEntropy_def, hempty, sInf_empty] at hle
    exact ENNReal.ofReal_lt_top.not_ge hle
  obtain ⟨_, ⟨τ₀, ⟨_, hτ₀⟩, rfl⟩⟩ := hne
  refine ⟨hτ₀.1, fun ε hε δ hδ ↦ ?_⟩
  have hlt : seqTopologicalEntropy f < ENNReal.ofReal (σ + δ / 2) :=
    hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  rw [seqTopologicalEntropy_def, sInf_lt_iff] at hlt
  obtain ⟨_, ⟨τ, ⟨_, hτ⟩, rfl⟩, hτlt⟩ := hlt
  have hτ_real : τ < σ + δ / 2 := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hτlt
  obtain ⟨C₀, hC₀, hcov⟩ := hτ.2 ε hε (δ / 2) (by positivity)
  refine ⟨C₀, hC₀, fun m hm ↦ ?_⟩
  obtain ⟨S, hcard, hball⟩ := hcov m hm
  exact ⟨S, hcard.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m))) hC₀.le), hball⟩

/-- A complex sequence `f : ℕ → ℂ` is **deterministic** if it has sequence topological entropy zero,
meaning `HasSeqEntropyLE f 0`. -/
@[expose] def IsDeterministic (f : ℕ → ℂ) : Prop := HasSeqEntropyLE f 0

/-- Definitional unfolding of `ArithmeticFunction.IsDeterministic`. -/
theorem isDeterministic_def (f : ℕ → ℂ) : IsDeterministic f = HasSeqEntropyLE f 0 := rfl

/-- Characterization of `ArithmeticFunction.IsDeterministic`. -/
theorem isDeterministic_iff {f : ℕ → ℂ} : IsDeterministic f ↔ HasSeqEntropyLE f 0 := Iff.rfl

/-- A complex sequence `f : ℕ → ℂ` is deterministic if and only if its sequence topological entropy
equals `0` in `ℝ≥0∞`. -/
theorem isDeterministic_iff_seqTopologicalEntropy_eq_zero {f : ℕ → ℂ} :
    IsDeterministic f ↔ seqTopologicalEntropy f = 0 := by
  rw [isDeterministic_iff, ← seqTopologicalEntropy_le_ofReal_iff le_rfl, ENNReal.ofReal_zero,
    nonpos_iff_eq_zero]

/-- A complex sequence `f : ℕ → ℂ` is deterministic if and only if it is bounded and its sequence
topological entropy equals `0`. -/
theorem isDeterministic_iff_bounded_and_seqTopologicalEntropy_eq_zero {f : ℕ → ℂ} :
    IsDeterministic f ↔ (∃ M : ℝ, ∀ n : ℕ, ‖f n‖ ≤ M) ∧ seqTopologicalEntropy f = 0 :=
  ⟨fun hf ↦ ⟨hf.1, isDeterministic_iff_seqTopologicalEntropy_eq_zero.mp hf⟩,
   fun ⟨_, h0⟩ ↦ isDeterministic_iff_seqTopologicalEntropy_eq_zero.mpr h0⟩

/-- Canonical open **Sarnak Conjecture**: the Liouville function is asymptotically orthogonal to
every deterministic complex sequence `f : ℕ → ℂ`. -/
@[expose] def SarnakConjecture : Prop :=
  ∀ (f : ℕ → ℂ), IsDeterministic f → Tendsto
    (fun x : ℝ ↦ ((1 / x : ℝ) : ℂ) * ∑ n ∈ Icc 1 ⌊x⌋₊, (liouville n : ℂ) * f n) atTop (nhds 0)

/-- Definitional unfolding of `ArithmeticFunction.SarnakConjecture`. -/
theorem sarnakConjecture_def :
    SarnakConjecture = (∀ (f : ℕ → ℂ), IsDeterministic f → Tendsto
      (fun x : ℝ ↦ ((1 / x : ℝ) : ℂ) * ∑ n ∈ Icc 1 ⌊x⌋₊, (liouville n : ℂ) * f n)
      atTop (nhds 0)) := rfl

/-- Characterization of `ArithmeticFunction.SarnakConjecture`. -/
theorem sarnakConjecture_iff :
    SarnakConjecture ↔ ∀ (f : ℕ → ℂ), IsDeterministic f → Tendsto
      (fun x : ℝ ↦ ((1 / x : ℝ) : ℂ) * ∑ n ∈ Icc 1 ⌊x⌋₊, (liouville n : ℂ) * f n)
      atTop (nhds 0) := Iff.rfl

end SequenceEntropy

/-! ### Sarnak's theorem: Chowla's conjecture implies Sarnak's conjecture -/

section ChowlaImpliesSarnak

private abbrev liouvBlock (n : ℕ) {H : ℕ} (w : Fin H → ℂ) : ℂ :=
  ∑ j : Fin H, (liouville (n + j.1 + 1) : ℂ) * w j

private noncomputable abbrev liouvCorrAvg (x : ℝ) {m H : ℕ} (t : Fin m → Fin H) : ℝ :=
  (1 / x) * ∑ n ∈ Icc 1 ⌊x⌋₊, ((∏ i : Fin m, liouville (n + (t i).1 + 1) : ℤ) : ℝ)

private lemma liouville_pow_of_even {n c : ℕ} (hn : n ≠ 0) (hc : Even c) : liouville n ^ c = 1 := by
  obtain ⟨r, rfl⟩ := hc
  rw [← two_mul, pow_mul, liouville_sq hn, one_pow]

private lemma liouville_pow_of_odd {n c : ℕ} (hn : n ≠ 0) (hc : Odd c) :
    liouville n ^ c = liouville n := by
  obtain ⟨r, rfl⟩ := hc
  rw [pow_succ, pow_mul, liouville_sq hn, one_pow, one_mul]

private lemma sum_Icc_eq_sum_Icc_add (g : ℕ → ℂ) (N d : ℕ) :
    ∑ n ∈ Icc 1 N, g (n + d) = ∑ k ∈ Icc (d + 1) (N + d), g k :=
  Finset.sum_nbij' (· + d) (· - d) (fun _ h ↦ by simp only [mem_Icc] at h ⊢; omega)
    (fun _ h ↦ by simp only [mem_Icc] at h ⊢; omega) (fun _ _ ↦ by omega)
    (fun _ h ↦ by simp only [mem_Icc] at h; omega) (fun _ _ ↦ rfl)

private lemma sum_Icc_split (g : ℕ → ℂ) (a b : ℕ) :
    ∑ k ∈ Icc 1 (a + b), g k = ∑ k ∈ Icc 1 a, g k + ∑ k ∈ Icc (a + 1) (a + b), g k := by
  rw [← Finset.sum_union]
  · congr 1; ext k; simp only [mem_Icc, mem_union]; omega
  · rw [Finset.disjoint_left]; intro k h1 h2; simp only [mem_Icc] at h1 h2; omega

private lemma norm_sum_Icc_sub_shift_le {g : ℕ → ℂ} {M : ℝ} (hg : ∀ n : ℕ, ‖g n‖ ≤ M) (N d : ℕ) :
    ‖∑ n ∈ Icc 1 N, g n - ∑ n ∈ Icc 1 N, g (n + d)‖ ≤ 2 * (d : ℝ) * M := by
  have h1 := sum_Icc_split g N d
  have h2 : ∑ k ∈ Icc 1 (N + d), g k = ∑ k ∈ Icc 1 d, g k + ∑ k ∈ Icc (d + 1) (N + d), g k := by
    simpa [add_comm d N] using sum_Icc_split g d N
  rw [show ∑ n ∈ Icc 1 N, g n - ∑ n ∈ Icc 1 N, g (n + d) =
      ∑ k ∈ Icc 1 d, g k - ∑ k ∈ Icc (N + 1) (N + d), g k by
    rw [sum_Icc_eq_sum_Icc_add]; linear_combination h2 - h1]
  have hb1 : ‖∑ k ∈ Icc 1 d, g k‖ ≤ (d : ℝ) * M :=
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun k _ ↦ hg k).trans (by simp)
  have hb2 : ‖∑ k ∈ Icc (N + 1) (N + d), g k‖ ≤ (d : ℝ) * M := by
    have hc : (Icc (N + 1) (N + d)).card = d := by rw [Nat.card_Icc]; omega
    exact (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun k _ ↦ hg k).trans (by simp [hc])
  linarith [norm_sub_le (∑ k ∈ Icc 1 d, g k) (∑ k ∈ Icc (N + 1) (N + d), g k)]

private lemma norm_sum_Icc_sub_avg_shift_le {g : ℕ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ n : ℕ, ‖g n‖ ≤ M) (N H : ℕ) (hH : 1 ≤ H) :
    ‖∑ n ∈ Icc 1 N, g n -
        ((1 / (H : ℝ) : ℝ) : ℂ) * ∑ n ∈ Icc 1 N, ∑ j : Fin H, g (n + j.1 + 1)‖ ≤
      2 * (H : ℝ) * M := by
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hHne : (H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrew : ∑ n ∈ Icc 1 N, g n -
        ((1 / (H : ℝ) : ℝ) : ℂ) * ∑ n ∈ Icc 1 N, ∑ j : Fin H, g (n + j.1 + 1) =
      ((1 / (H : ℝ) : ℝ) : ℂ) *
        ∑ j : Fin H, (∑ n ∈ Icc 1 N, g n - ∑ n ∈ Icc 1 N, g (n + (j.1 + 1))) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_comm, mul_sub]
    rw [show ((1 / (H : ℝ) : ℝ) : ℂ) * ((H : ℂ) * ∑ n ∈ Icc 1 N, g n) = ∑ n ∈ Icc 1 N, g n by
      push_cast; rw [one_div, ← mul_assoc, inv_mul_cancel₀ hHne, one_mul]]
    rfl
  rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc (1 / (H : ℝ)) * ‖∑ j : Fin H, (∑ n ∈ Icc 1 N, g n - ∑ n ∈ Icc 1 N, g (n + (j.1 + 1)))‖
      ≤ (1 / (H : ℝ)) * ∑ j : Fin H, ‖∑ n ∈ Icc 1 N, g n - ∑ n ∈ Icc 1 N, g (n + (j.1 + 1))‖ := by
        gcongr; exact norm_sum_le _ _
    _ ≤ (1 / (H : ℝ)) * ∑ _j : Fin H, (2 * (H : ℝ) * M) := by
        gcongr with j _
        have hj : ((j.1 + 1 : ℕ) : ℝ) ≤ H := by exact_mod_cast j.isLt
        exact (norm_sum_Icc_sub_shift_le hg N (j.1 + 1)).trans (by gcongr)
    _ = 2 * (H : ℝ) * M := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hHpos.ne']

private lemma jensen_pow_sum_Icc {x : ℝ} (hx : 1 ≤ x) {m : ℕ} (hm : 1 ≤ m)
    (a : ℕ → ℝ) (ha : ∀ n : ℕ, 0 ≤ a n) :
    ((1 / x) * ∑ n ∈ Icc 1 ⌊x⌋₊, a n) ^ m ≤ (1 / x) * ∑ n ∈ Icc 1 ⌊x⌋₊, (a n) ^ m := by
  set N : ℕ := ⌊x⌋₊
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.le_floor (by simpa using hx)
  have hxpos : 0 < x := by linarith
  have hJ : ((1 / (N : ℝ)) * ∑ n ∈ Icc 1 N, a n) ^ m ≤
      (1 / (N : ℝ)) * ∑ n ∈ Icc 1 N, (a n) ^ m := by
    simpa only [smul_eq_mul, ← Finset.mul_sum] using
      (convexOn_pow (𝕜 := ℝ) m).map_sum_le (t := Icc 1 N) (w := fun _ ↦ 1 / (N : ℝ)) (p := a)
        (fun _ _ ↦ by positivity) (by simp [hNpos.ne']) (fun n _ ↦ ha n)
  have hpow_le : ((N : ℝ) / x) ^ m ≤ (N : ℝ) / x :=
    (pow_le_pow_of_le_one (by positivity) ((div_le_one hxpos).mpr (Nat.floor_le (by linarith)))
      hm).trans_eq (pow_one _)
  rw [show (1 / x) * ∑ n ∈ Icc 1 N, a n = ((N : ℝ) / x) * ((1 / (N : ℝ)) * ∑ n ∈ Icc 1 N, a n) by
    field_simp [hxpos.ne', hNpos.ne'], mul_pow]
  exact (mul_le_mul hpow_le hJ
    (pow_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ ha n)) m)
    (by positivity)).trans_eq (by field_simp [hxpos.ne', hNpos.ne'])

private def conjWeight {k H : ℕ} (w : Fin H → ℂ) (i : Fin (2 * k)) (j : Fin H) : ℂ :=
  if i.1 < k then w j else starRingEnd ℂ (w j)

private lemma norm_conjWeight {k H : ℕ} (w : Fin H → ℂ) (i : Fin (2 * k)) (j : Fin H) :
    ‖conjWeight w i j‖ = ‖w j‖ := by unfold conjWeight; split_ifs <;> simp

private lemma norm_liouvBlock_pow_two_mul {k H : ℕ} (w : Fin H → ℂ) (n : ℕ) :
    ((‖liouvBlock n w‖ ^ (2 * k) : ℝ) : ℂ) =
      ∑ t : Fin (2 * k) → Fin H, (∏ i : Fin (2 * k), conjWeight w i (t i)) *
        ((∏ i : Fin (2 * k), liouville (n + (t i).1 + 1) : ℤ) : ℂ) := by
  set z : ℂ := liouvBlock n w
  have hprod_eq : ∏ i : Fin (2 * k), liouvBlock n (conjWeight w i) =
      z ^ k * (starRingEnd ℂ z) ^ k := by
    rw [Fintype.prod_equiv (finCongr (two_mul k)) _
        (fun i ↦ liouvBlock n (conjWeight w ((finCongr (two_mul k)).symm i))) (fun _ ↦ by simp),
      Fin.prod_univ_add]
    congr 1
    · exact (Finset.prod_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by simp [conjWeight] : _ = ∏ _ : Fin k, z).trans (by simp)
    · exact (Finset.prod_congr rfl fun _ _ ↦ by
        rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [conjWeight] :
        _ = ∏ _ : Fin k, starRingEnd ℂ z).trans (by simp)
  rw [pow_mul, Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_pow,
    ← hprod_eq, Fintype.prod_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.prod_mul_distrib, mul_comm, Int.cast_prod]

private lemma avg_moment_le_sum_tuples {k H : ℕ} {x B : ℝ} (hx : 0 < x)
    {w : Fin H → ℂ} (hw : ∀ j : Fin H, ‖w j‖ ≤ B) :
    (1 / x) * ∑ n ∈ Icc 1 ⌊x⌋₊, ‖liouvBlock n w‖ ^ (2 * k) ≤
      B ^ (2 * k) * ∑ t : Fin (2 * k) → Fin H, |liouvCorrAvg x t| := by
  have hlhs_nonneg : 0 ≤ (1 / x) * ∑ n ∈ Icc 1 ⌊x⌋₊, ‖liouvBlock n w‖ ^ (2 * k) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hcast : (((1 / x) * ∑ n ∈ Icc 1 ⌊x⌋₊, ‖liouvBlock n w‖ ^ (2 * k) : ℝ) : ℂ) =
      ∑ t : Fin (2 * k) → Fin H,
        (∏ i : Fin (2 * k), conjWeight w i (t i)) * (liouvCorrAvg x t : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_sum]
    simp_rw [norm_liouvBlock_pow_two_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum, mul_left_comm]; push_cast; rfl
  rw [← Real.norm_of_nonneg hlhs_nonneg, ← Complex.norm_real, hcast, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
  rw [norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  exact (Finset.prod_le_prod₀ (g := fun _ ↦ B) (fun _ _ ↦ norm_nonneg _)
    fun i _ ↦ by rw [norm_conjWeight]; exact hw (t i)).trans (by simp)

private abbrev IsEvenMult {m H : ℕ} (t : Fin m → Fin H) : Prop :=
  ∀ j : Fin H, (Finset.univ.filter fun i : Fin m ↦ t i = j).card % 2 = 0

private lemma prod_liouville_eq_prod_oddMult {m H : ℕ} (t : Fin m → Fin H) (n : ℕ) :
    ∏ i : Fin m, liouville (n + (t i).1 + 1) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin H ↦
        Odd (Finset.univ.filter fun i : Fin m ↦ t i = j).card), liouville (n + j.1 + 1) := by
  rw [(Finset.prod_fiberwise Finset.univ t (fun i ↦ liouville (n + (t i).1 + 1))).symm]
  simp_rw [show ∀ j : Fin H,
      ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ t i = j), liouville (n + (t i).1 + 1) =
        liouville (n + j.1 + 1) ^ (Finset.univ.filter fun i : Fin m ↦ t i = j).card from fun j ↦
    (Finset.prod_congr rfl fun _ hi ↦ by rw [(Finset.mem_filter.mp hi).2]).trans
      (Finset.prod_const _)]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun j : Fin H ↦ Odd (Finset.univ.filter fun i : Fin m ↦ t i = j).card),
    Finset.prod_eq_one fun _ hj ↦ liouville_pow_of_even (Nat.succ_ne_zero _)
      (Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hj).2), mul_one]
  exact Finset.prod_congr rfl fun _ hj ↦
    liouville_pow_of_odd (Nat.succ_ne_zero _) (Finset.mem_filter.mp hj).2

private lemma card_evenMult_le (k H : ℕ) :
    (Finset.univ.filter (fun t : Fin (2 * k) → Fin H ↦ IsEvenMult t)).card ≤
      (2 * k) ^ k * H ^ k := by
  induction k with
  | zero => simpa using Finset.card_filter_le (Finset.univ : Finset (Fin 0 → Fin H)) IsEvenMult
  | succ k ih =>
    -- Step 1: Pair the first coordinate `t₀ 0` with an equal coordinate `p` in `Fin.tail t₀`.
    have hm : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    set Snext := Finset.univ.filter (fun t : Fin (2 * (k + 1)) → Fin H ↦ IsEvenMult t)
    set Sprev := Finset.univ.filter (fun t : Fin (2 * k) → Fin H ↦ IsEvenMult t)
    let glue : (Fin H × Fin (2 * k + 1)) × (Fin (2 * k) → Fin H) →
        (Fin (2 * (k + 1)) → Fin H) := fun x i ↦
      Fin.cons (α := fun _ ↦ Fin H) x.1.1
        (Fin.insertNth (α := fun _ ↦ Fin H) x.1.2 x.1.1 x.2) (finCongr hm i)
    -- Step 2: Embed `Snext` into the image of `(Fin H × Fin (2 * k + 1)) × Sprev` under `glue`.
    have hsub : Snext ⊆ (((Finset.univ ×ˢ Finset.univ) ×ˢ Sprev).image glue) := by
      intro t ht
      have hev : IsEvenMult t := (Finset.mem_filter.mp ht).2
      let t₀ : Fin ((2 * k + 1) + 1) → Fin H := fun i ↦ t ((finCongr hm).symm i)
      have hev₀ : IsEvenMult t₀ := fun j ↦ by
        rw [show (Finset.univ.filter fun i ↦ t₀ i = j).card =
            (Finset.univ.filter fun i ↦ t i = j).card by
          rw [Finset.card_filter, Finset.card_filter]
          exact Fintype.sum_equiv (finCongr hm).symm _ _ fun _ ↦ rfl]
        exact hev j
      let v : Fin H := t₀ 0
      let s : Fin (2 * k + 1) → Fin H := Fin.tail t₀
      have hcard_v : (Finset.univ.filter fun i ↦ t₀ i = v).card =
          1 + (Finset.univ.filter fun i ↦ s i = v).card := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]; simp [v, s, Fin.tail]
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by have := hev₀ v; omega :
        0 < (Finset.univ.filter fun i ↦ s i = v).card)
      have hsp : s p = v := (Finset.mem_filter.mp hp).2
      let t' : Fin (2 * k) → Fin H := Fin.removeNth p s
      have ht'_even : IsEvenMult t' := fun j ↦ by
        have h1 : (Finset.univ.filter fun i ↦ t₀ i = j).card =
            (if v = j then 1 else 0) + (Finset.univ.filter fun i ↦ s i = j).card := by
          rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]; rfl
        have h2 : (Finset.univ.filter fun i ↦ s i = j).card =
            (if v = j then 1 else 0) + (Finset.univ.filter fun i ↦ t' i = j).card := by
          rw [Finset.card_filter, Finset.card_filter,
            ← Fin.add_sum_removeNth p (fun i ↦ if s i = j then 1 else 0), hsp]; rfl
        have h3 := hev₀ j; rw [h1, h2] at h3
        by_cases hvj : v = j <;> simp only [hvj, ↓reduceIte] at h3 <;> omega
      refine Finset.mem_image.mpr ⟨((v, p), t'),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ht'_even⟩⟩, funext fun i ↦ ?_⟩
      dsimp only [glue]
      rw [show Fin.insertNth (α := fun _ ↦ Fin H) p v t' = s by
        rw [← hsp]; exact Fin.insertNth_self_removeNth p s, Fin.cons_self_tail t₀]
      simp only [t₀, Equiv.symm_apply_apply]
    -- Step 3: Conclude by induction hypothesis.
    have hcard_le : Snext.card ≤ (H * (2 * k + 1)) * Sprev.card :=
      (Finset.card_le_card hsub).trans <| Finset.card_image_le.trans (by simp [Finset.card_product])
    calc Snext.card ≤ (H * (2 * k + 1)) * ((2 * k) ^ k * H ^ k) :=
          hcard_le.trans (Nat.mul_le_mul_left _ ih)
      _ = ((2 * k + 1) * (2 * k) ^ k) * (H * H ^ k) := by ring
      _ ≤ ((2 * (k + 1)) * (2 * (k + 1)) ^ k) * (H * H ^ k) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) k))
      _ = (2 * (k + 1)) ^ (k + 1) * H ^ (k + 1) := by rw [pow_succ', pow_succ']

private lemma tendsto_sum_zero {ι α : Type*} {L : Filter ι} (s : Finset α)
    {F : α → ι → ℝ} (hF : ∀ a ∈ s, Tendsto (F a) L (nhds 0)) :
    Tendsto (fun i ↦ ∑ a ∈ s, F a i) L (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa only [zero_add] using
      (hF a (mem_insert_self a s)).add (ih fun b hb ↦ hF b (mem_insert_of_mem hb))

private lemma tendsto_odd_tuple_corr {ι : Type*} {L : Filter ι} {X : ι → ℝ}
    (hChowla : ∀ (r : ℕ), 1 ≤ r → ∀ (h : Fin r → ℕ), Function.Injective h →
      (∀ j : Fin r, 0 < h j) →
      Tendsto (fun i ↦ (1 / X i) *
        ∑ n ∈ Icc 1 ⌊X i⌋₊, ((∏ j : Fin r, liouville (n + h j) : ℤ) : ℝ)) L (nhds 0))
    {m H : ℕ} {t : Fin m → Fin H} (ht : ¬ IsEvenMult t) :
    Tendsto (fun i ↦ |liouvCorrAvg (X i) t|) L (nhds 0) := by
  classical
  set O : Finset (Fin H) := Finset.univ.filter fun j : Fin H ↦
    Odd (Finset.univ.filter fun u : Fin m ↦ t u = j).card
  have hOne : O.Nonempty := by
    simp only [IsEvenMult, ← Nat.even_iff] at ht
    push Not at ht
    obtain ⟨j, hj⟩ := ht
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let e : Fin O.card ≃ { j : Fin H // j ∈ O } := (O.equivFin).symm
  let h : Fin O.card → ℕ := fun u ↦ (e u).1.1 + 1
  have hinj : Function.Injective h := fun _ _ huv ↦
    e.injective (Subtype.ext (Fin.ext (Nat.succ.inj huv)))
  have hCh := hChowla O.card (Finset.one_le_card.mpr hOne) h hinj fun _ ↦ Nat.succ_pos _
  have hcongr : ∀ i : ι, liouvCorrAvg (X i) t =
      (1 / X i) * ∑ n ∈ Icc 1 ⌊X i⌋₊, ((∏ u : Fin O.card, liouville (n + h u) : ℤ) : ℝ) := by
    intro i
    dsimp only [liouvCorrAvg]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 1
    rw [prod_liouville_eq_prod_oddMult t n, ← Finset.prod_coe_sort O]
    exact (Fintype.prod_equiv e (fun u ↦ liouville (n + h u))
      (fun j ↦ liouville (n + j.1.1 + 1)) (fun u ↦ by simp [h, add_assoc])).symm
  rw [show (fun i ↦ |liouvCorrAvg (X i) t|) = fun i ↦
      |(1 / X i) * ∑ n ∈ Icc 1 ⌊X i⌋₊, ((∏ u : Fin O.card, liouville (n + h u) : ℤ) : ℝ)| by
    funext i; rw [hcongr i]]
  simpa only [abs_zero] using hCh.abs

private lemma abs_corr_le_one {x : ℝ} (hx : 0 < x) {m H : ℕ} (t : Fin m → Fin H) :
    |liouvCorrAvg x t| ≤ 1 := by
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / x)]
  calc (1 / x) * |∑ n ∈ Icc 1 ⌊x⌋₊, ((∏ i : Fin m, liouville (n + (t i).1 + 1) : ℤ) : ℝ)|
      ≤ (1 / x) * ∑ n ∈ Icc 1 ⌊x⌋₊, |((∏ i : Fin m, liouville (n + (t i).1 + 1) : ℤ) : ℝ)| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (1 / x) * ∑ _n ∈ Icc 1 ⌊x⌋₊, (1 : ℝ) := by
        gcongr with n _
        rw [← Int.cast_abs, Finset.abs_prod]
        exact_mod_cast (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
          fun _ _ ↦ abs_liouville_le_one _).trans (by simp)
    _ = (⌊x⌋₊ : ℝ) / x := by simp [div_eq_mul_inv, mul_comm]
    _ ≤ 1 := (div_le_one hx).mpr (Nat.floor_le hx.le)

private lemma sarnak_shift_cover_bound {f : ℕ → ℂ} {M ε x : ℝ} (hM : 0 ≤ M)
    (hfM : ∀ n : ℕ, ‖f n‖ ≤ M) (hε : 0 < ε) (hx : 0 < x) {H : ℕ} (hH : 1 ≤ H)
    {pickW : ℕ → Fin H → ℂ}
    (hclose : ∀ {n : ℕ}, 1 ≤ n → ∀ j : Fin H, ‖f (n + j.1 + 1) - pickW n j‖ ≤ ε / 4) :
    ‖((1 / x : ℝ) : ℂ) * ∑ n ∈ Icc 1 ⌊x⌋₊, (liouville n : ℂ) * f n‖ ≤
      2 * (H : ℝ) * M / x + ε / 4 +
        (1 / (x * (H : ℝ))) * ∑ n ∈ Icc 1 ⌊x⌋₊, ‖liouvBlock n (pickW n)‖ := by
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  let g : ℕ → ℂ := fun n ↦ (liouville n : ℂ) * f n
  have hgM : ∀ n : ℕ, ‖g n‖ ≤ M := fun n ↦ by
    dsimp only [g]; rw [norm_mul, Complex.norm_intCast]
    exact (mul_le_mul (by exact_mod_cast abs_liouville_le_one n) (hfM n)
      (norm_nonneg _) zero_le_one).trans (one_mul M).le
  -- Step 1: Replace `g n` by the shifted block average `H⁻¹ ∑ j, g (n + j + 1)`.
  have h1 : ‖((1 / x : ℝ) : ℂ) * ∑ n ∈ Icc 1 ⌊x⌋₊, g n‖ ≤ 2 * (H : ℝ) * M / x +
      (1 / (x * (H : ℝ))) * ∑ n ∈ Icc 1 ⌊x⌋₊, ‖∑ j : Fin H, g (n + j.1 + 1)‖ := by
    rw [show ((1 / x : ℝ) : ℂ) * ∑ n ∈ Icc 1 ⌊x⌋₊, g n =
        ((1 / x : ℝ) : ℂ) * (∑ n ∈ Icc 1 ⌊x⌋₊, g n -
          ((1 / (H : ℝ) : ℝ) : ℂ) * ∑ n ∈ Icc 1 ⌊x⌋₊, ∑ j : Fin H, g (n + j.1 + 1)) +
        ((1 / (x * (H : ℝ)) : ℝ) : ℂ) * ∑ n ∈ Icc 1 ⌊x⌋₊, ∑ j : Fin H, g (n + j.1 + 1) by
      push_cast; ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left
        (norm_sum_Icc_sub_avg_shift_le hM hgM ⌊x⌋₊ H hH) (by positivity)).trans_eq (by ring)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      gcongr; exact norm_sum_le _ _
  -- Step 2: Approximate `f (n + j + 1)` by `pickW n j` within `ε / 4` on each block.
  have hpt : ∀ n ∈ Icc 1 ⌊x⌋₊, ‖∑ j : Fin H, g (n + j.1 + 1)‖ ≤
      (H : ℝ) * (ε / 4) + ‖liouvBlock n (pickW n)‖ := fun n hn ↦ by
    rw [show ∑ j : Fin H, g (n + j.1 + 1) =
        ∑ j : Fin H, (liouville (n + j.1 + 1) : ℂ) * (f (n + j.1 + 1) - pickW n j) +
        liouvBlock n (pickW n) by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [g]; ring]
    refine (norm_add_le _ _).trans ?_; gcongr
    refine (norm_sum_le _ _).trans <|
      (Finset.sum_le_sum (g := fun _ ↦ ε / 4) fun j _ ↦ ?_).trans (by simp)
    rw [norm_mul, Complex.norm_intCast]
    exact (mul_le_mul (by exact_mod_cast abs_liouville_le_one _)
      (hclose (Finset.mem_Icc.mp hn).1 j) (norm_nonneg _) zero_le_one).trans (one_mul _).le
  -- Step 3: Average the pointwise block bound over `1 ≤ n ≤ ⌊x⌋₊`.
  have h2 : (1 / (x * (H : ℝ))) * ∑ n ∈ Icc 1 ⌊x⌋₊, ‖∑ j : Fin H, g (n + j.1 + 1)‖ ≤
      ε / 4 + (1 / (x * (H : ℝ))) * ∑ n ∈ Icc 1 ⌊x⌋₊, ‖liouvBlock n (pickW n)‖ := by
    calc _ ≤ (1 / (x * (H : ℝ))) * ∑ n ∈ Icc 1 ⌊x⌋₊,
              ((H : ℝ) * (ε / 4) + ‖liouvBlock n (pickW n)‖) := by gcongr with n hn; exact hpt n hn
      _ = ((⌊x⌋₊ : ℝ) / x) * (ε / 4) +
            (1 / (x * (H : ℝ))) * ∑ n ∈ Icc 1 ⌊x⌋₊, ‖liouvBlock n (pickW n)‖ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc]
          simp only [add_tsub_cancel_right, nsmul_eq_mul]; field_simp [hx.ne', hHpos.ne']
      _ ≤ 1 * (ε / 4) + _ := by gcongr; exact (div_le_one hx).mpr (Nat.floor_le hx.le)
      _ = ε / 4 + _ := by rw [one_mul]
  linarith

private lemma sarnak_moment_algebra {M ε C₀ S_card : ℝ} {q k : ℕ}
    (hM : 0 < M) (hε : 0 < ε) (hC₀ : 0 < C₀) (hq : 1 ≤ q) (hk : 1 ≤ k)
    (hq_ge : 128 * M ^ 2 / ε ^ 2 ≤ q) (h2C0_lt : 2 * C₀ < (2 : ℝ) ^ k)
    (hScard : S_card ≤ C₀ * (2 : ℝ) ^ k) :
    (1 / ((q * k : ℕ) : ℝ)) ^ (2 * k) *
      (S_card * (2 * M) ^ (2 * k) * (2 * (((2 * k : ℕ) : ℝ) ^ k * ((q * k : ℕ) : ℝ) ^ k))) <
    (ε / 2) ^ (2 * k) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hratio_q : 8 * M ^ 2 / (q : ℝ) ≤ (1 / 4) * (ε ^ 2 / 4) := by
    rw [div_le_iff₀ hqpos]
    linarith only [(div_le_iff₀ (by positivity : (0 : ℝ) < ε ^ 2)).mp hq_ge]
  have hbase_eq : (1 / ((q * k : ℕ) : ℝ)) ^ (2 * k) *
      ((2 * M) ^ (2 * k) * (((2 * k : ℕ) : ℝ) ^ k * ((q * k : ℕ) : ℝ) ^ k)) =
      (8 * M ^ 2 / (q : ℝ)) ^ k := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, pow_mul (1 / _), pow_mul (2 * M),
      ← mul_pow, ← mul_pow, ← mul_pow]
    congr 1; field_simp [hqpos.ne', hkpos.ne']; ring
  rw [show (1 / ((q * k : ℕ) : ℝ)) ^ (2 * k) *
        (S_card * (2 * M) ^ (2 * k) * (2 * (((2 * k : ℕ) : ℝ) ^ k * ((q * k : ℕ) : ℝ) ^ k))) =
      2 * S_card * (8 * M ^ 2 / (q : ℝ)) ^ k by rw [← hbase_eq]; ring]
  have hpow_eps : ((1 / 4) * (ε ^ 2 / 4)) ^ k = (1 / (4 : ℝ) ^ k) * (ε / 2) ^ (2 * k) := by
    rw [mul_pow, one_div_pow, pow_mul]; congr 2; ring
  have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  calc 2 * S_card * (8 * M ^ 2 / (q : ℝ)) ^ k
      ≤ 2 * (C₀ * (2 : ℝ) ^ k) * (8 * M ^ 2 / (q : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hScard zero_le_two) (by positivity)
    _ ≤ 2 * (C₀ * (2 : ℝ) ^ k) * ((1 / 4) * (ε ^ 2 / 4)) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio_q k) (by positivity)
    _ = (2 * C₀ / (2 : ℝ) ^ k) * (ε / 2) ^ (2 * k) := by
        rw [hpow_eps, h4]; field_simp [pow_ne_zero k (two_ne_zero : (2 : ℝ) ≠ 0)]
    _ < 1 * (ε / 2) ^ (2 * k) :=
        mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr h2C0_lt) (by positivity)
    _ = (ε / 2) ^ (2 * k) := one_mul _

private lemma sarnak_moment_step {M ε C₀ x : ℝ} {q k : ℕ}
    (hM : 0 < M) (hε : 0 < ε) (hC₀ : 0 < C₀) (hq : 1 ≤ q) (hk : 1 ≤ k) (hx : 1 ≤ x)
    (hq_ge : 128 * M ^ 2 / ε ^ 2 ≤ q) (h2C0_lt : 2 * C₀ < (2 : ℝ) ^ k)
    {S' : Finset (Fin (q * k) → ℂ)} (hS'card : (S'.card : ℝ) ≤ C₀ * (2 : ℝ) ^ k)
    (hS'bound : ∀ w ∈ S', ∀ j : Fin (q * k), ‖w j‖ ≤ 2 * M)
    {pickW : ℕ → Fin (q * k) → ℂ} (hpickW_mem : ∀ {n : ℕ}, 1 ≤ n → pickW n ∈ S')
    (hodd : ∑ t ∈ Finset.univ.filter (fun t : Fin (2 * k) → Fin (q * k) ↦ ¬ IsEvenMult t),
      |liouvCorrAvg x t| ≤ ((2 * k : ℕ) : ℝ) ^ k * ((q * k : ℕ) : ℝ) ^ k) :
    (1 / (x * ((q * k : ℕ) : ℝ))) * ∑ n ∈ Icc 1 ⌊x⌋₊, ‖liouvBlock n (pickW n)‖ < ε / 2 := by
  have hHpos : (0 : ℝ) < (q * k : ℕ) := by exact_mod_cast Nat.mul_pos hq hk
  have hxpos : 0 < x := by linarith only [hx]
  let a : ℕ → ℝ := fun n ↦ ‖liouvBlock n (pickW n)‖
  refine lt_of_pow_lt_pow_left₀ (2 * k) (by positivity) ?_
  -- Step 1: Apply Jensen's inequality and sum over all approximating vectors `w ∈ S'`.
  have hjens := jensen_pow_sum_Icc hx (m := 2 * k) (by omega) a (fun _ ↦ norm_nonneg _)
  have hsum_S' : (1 / x) * ∑ n ∈ Icc 1 ⌊x⌋₊, (a n) ^ (2 * k) ≤
      ∑ w ∈ S', (1 / x) * ∑ n ∈ Icc 1 ⌊x⌋₊, ‖liouvBlock n w‖ ^ (2 * k) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    gcongr with n hn
    exact Finset.single_le_sum (f := fun w ↦ ‖liouvBlock n w‖ ^ (2 * k))
      (fun _ _ ↦ by positivity) (hpickW_mem (Finset.mem_Icc.mp hn).1)
  -- Step 2: Bound tuple correlations by splitting into even- and odd-multiplicity tuples.
  have htuples : ∑ t : Fin (2 * k) → Fin (q * k), |liouvCorrAvg x t| ≤
      2 * (((2 * k : ℕ) : ℝ) ^ k * ((q * k : ℕ) : ℝ) ^ k) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t ↦ IsEvenMult t)]
    have hev : ∑ t ∈ Finset.univ.filter (fun t : Fin (2 * k) → Fin (q * k) ↦ IsEvenMult t),
        |liouvCorrAvg x t| ≤ ((2 * k : ℕ) : ℝ) ^ k * ((q * k : ℕ) : ℝ) ^ k :=
      (Finset.sum_le_sum fun t _ ↦ abs_corr_le_one hxpos t).trans <| by
        simpa using (Nat.cast_le (α := ℝ).mpr (card_evenMult_le k (q * k)))
    linarith only [hev, hodd]
  have hmoment_S' : ∑ w ∈ S', (1 / x) * ∑ n ∈ Icc 1 ⌊x⌋₊, ‖liouvBlock n w‖ ^ (2 * k) ≤
      (S'.card : ℝ) * (2 * M) ^ (2 * k) * (2 * (((2 * k : ℕ) : ℝ) ^ k * ((q * k : ℕ) : ℝ) ^ k)) :=
    (Finset.sum_le_sum fun w hw ↦
      (avg_moment_le_sum_tuples hxpos (hS'bound w hw)).trans
        (mul_le_mul_of_nonneg_left htuples (by positivity))).trans <| by
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  -- Step 3: Conclude by `sarnak_moment_algebra`.
  rw [show (1 / (x * ((q * k : ℕ) : ℝ))) * ∑ n ∈ Icc 1 ⌊x⌋₊, a n =
      (1 / ((q * k : ℕ) : ℝ)) * ((1 / x) * ∑ n ∈ Icc 1 ⌊x⌋₊, a n) by
    field_simp [hxpos.ne', hHpos.ne'], mul_pow]
  exact (mul_le_mul_of_nonneg_left (hjens.trans (hsum_S'.trans hmoment_S'))
    (by positivity)).trans_lt (sarnak_moment_algebra hM hε hC₀ hq hk hq_ge h2C0_lt hS'card)

/-- **Master Filter Form of Sarnak's Theorem (`Chowla → Sarnak`)**: along any filter `L` and
scale function `X : ι → ℝ` tending to `+∞`, if all positive-shift `k`-point Liouville correlations
vanish along `L`, then the twisted Liouville averages against every deterministic sequence
`f : ℕ → ℂ` tend to `0` along `L`. -/
theorem tendsto_sarnak_of_chowla_filter {ι : Type*} {L : Filter ι} {X : ι → ℝ}
    (hX : Tendsto X L atTop)
    (hChowla : ∀ (k : ℕ), 1 ≤ k → ∀ (h : Fin k → ℕ), Function.Injective h →
      (∀ j : Fin k, 0 < h j) → Tendsto (fun i ↦ (1 / X i) *
        ∑ n ∈ Icc 1 ⌊X i⌋₊, ((∏ j : Fin k, liouville (n + h j) : ℤ) : ℝ)) L (nhds 0))
    {f : ℕ → ℂ} (hf : IsDeterministic f) :
    Tendsto (fun i ↦ ((1 / X i : ℝ) : ℂ) * ∑ n ∈ Icc 1 ⌊X i⌋₊, (liouville n : ℂ) * f n)
      L (nhds 0) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Step 1: Choose block-scale parameters `q, δ, k` from boundedness and zero-entropy covers.
  obtain ⟨M₀, hM₀⟩ := hf.1
  set M : ℝ := max M₀ 1
  have hMpos : 0 < M := lt_of_lt_of_le one_pos (le_max_right M₀ 1)
  have hfM : ∀ n : ℕ, ‖f n‖ ≤ M := fun n ↦ (hM₀ n).trans (le_max_left M₀ 1)
  set η : ℝ := min (ε / 4) M
  set q : ℕ := ⌈128 * M ^ 2 / ε ^ 2⌉₊ + 1
  have hq1 : 1 ≤ q := Nat.succ_pos _
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
  have hq_ge : 128 * M ^ 2 / ε ^ 2 ≤ q :=
    (Nat.le_ceil _).trans (by push_cast [q]; linarith)
  set δ : ℝ := Real.log 2 / (q : ℝ)
  obtain ⟨C₀, hC₀pos, hcov⟩ := hf.2 η (lt_min (by positivity) hMpos) δ
    (div_pos (Real.log_pos (by norm_num)) hqpos)
  set k : ℕ := ⌈2 * C₀⌉₊ + 1
  have hk1 : 1 ≤ k := Nat.succ_pos _
  have hk_gt : 2 * C₀ < (k : ℝ) := (Nat.le_ceil _).trans_lt (by push_cast [k]; linarith)
  have h2C0_lt : 2 * C₀ < (2 : ℝ) ^ k := hk_gt.trans (by exact_mod_cast Nat.lt_two_pow_self)
  have hH1 : 1 ≤ q * k := Nat.mul_pos hq1 hk1
  -- Step 2: Prune the finite cover `S` to occupied centers `S'` and select block approximations.
  obtain ⟨S, hScard, hSball⟩ := hcov (q * k) hH1
  set S' : Finset (Fin (q * k) → ℂ) :=
    S.filter fun w ↦ ∃ n : ℕ, 1 ≤ n ∧ ∀ j : Fin (q * k), ‖f (n + j.1 + 1) - w j‖ ≤ η
  have hS'card : (S'.card : ℝ) ≤ C₀ * (2 : ℝ) ^ k := by
    rw [show Real.exp ((0 + δ) * ((q * k : ℕ) : ℝ)) = (2 : ℝ) ^ k by
      rw [show (0 + δ) * ((q * k : ℕ) : ℝ) = (k : ℝ) * Real.log 2 by
        simp only [zero_add, δ, Nat.cast_mul]; field_simp [hqpos.ne'],
        Real.exp_nat_mul, Real.exp_log (by norm_num)]] at hScard
    exact (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hScard
  have hS'bound : ∀ w ∈ S', ∀ j : Fin (q * k), ‖w j‖ ≤ 2 * M := fun w hw j ↦ by
    obtain ⟨n, _, hnj⟩ := (Finset.mem_filter.mp hw).2
    have h1 := norm_sub_le (f (n + j.1 + 1)) (f (n + j.1 + 1) - w j)
    rw [sub_sub_cancel] at h1
    linarith only [h1, hfM (n + j.1 + 1), hnj j, min_le_right (ε / 4) M]
  have hS'cover : ∀ n : ℕ, 1 ≤ n → ∃ w ∈ S', ∀ j : Fin (q * k), ‖f (n + j.1 + 1) - w j‖ ≤ η :=
    fun n hn ↦ let ⟨w, hwS, hw⟩ := hSball n hn
      ⟨w, Finset.mem_filter.mpr ⟨hwS, ⟨n, hn, hw⟩⟩, hw⟩
  let pickW : ℕ → Fin (q * k) → ℂ := fun n ↦
    if hn : 1 ≤ n then Classical.choose (hS'cover n hn) else fun _ ↦ 0
  have hpickW_mem : ∀ {n : ℕ}, 1 ≤ n → pickW n ∈ S' := fun {n} hn ↦ by
    simpa only [pickW, dite_eq_left hn] using (Classical.choose_spec (hS'cover n hn)).1
  have hpickW_close : ∀ {n : ℕ}, 1 ≤ n → ∀ j : Fin (q * k), ‖f (n + j.1 + 1) - pickW n j‖ ≤ ε / 4 :=
    fun {n} hn j ↦ by
      simpa only [pickW, dite_eq_left hn] using
        ((Classical.choose_spec (hS'cover n hn)).2 j).trans (min_le_left (ε / 4) M)
  -- Step 3: Bound the odd-multiplicity correlation sum eventually along `L`.
  set oddTuples : Finset (Fin (2 * k) → Fin (q * k)) := Finset.univ.filter fun t ↦ ¬ IsEvenMult t
  have hodd_small : ∀ᶠ i in L, ∑ t ∈ oddTuples, |liouvCorrAvg (X i) t| ≤
      ((2 * k : ℕ) : ℝ) ^ k * ((q * k : ℕ) : ℝ) ^ k := by
    have hball := (Metric.tendsto_nhds.mp (tendsto_sum_zero oddTuples fun t ht ↦
      tendsto_odd_tuple_corr hChowla (Finset.mem_filter.mp ht).2))
      (((2 * k : ℕ) : ℝ) ^ k * ((q * k : ℕ) : ℝ) ^ k) (by positivity)
    filter_upwards [hball] with i hi
    rw [Real.dist_eq, sub_zero] at hi
    exact (le_abs_self _).trans hi.le
  -- Step 4: Combine shift-averaging error and `2k`-th moment bound on the joint tail event.
  filter_upwards
    [hX.eventually (Filter.eventually_ge_atTop (max 1 (8 * ((q * k : ℕ) : ℝ) * M / ε + 1))),
     hodd_small] with i hXi hoddi
  rw [dist_zero_right]
  have hXi1 : 1 ≤ X i := (le_max_left _ _).trans hXi
  have hXipos : 0 < X i := by linarith only [hXi1]
  have hshift_small : 2 * ((q * k : ℕ) : ℝ) * M / X i < ε / 4 := by
    rw [div_lt_iff₀ hXipos]
    have hgt : 8 * ((q * k : ℕ) : ℝ) * M / ε < X i :=
      lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hXi)
    linarith only [(div_lt_iff₀ hε).mp hgt]
  linarith only [hshift_small, sarnak_shift_cover_bound hMpos.le hfM hε hXipos hH1 hpickW_close,
    sarnak_moment_step hMpos hε hC₀pos hq1 hk1 hXi1 hq_ge h2C0_lt hS'card hS'bound
      hpickW_mem hoddi]

/-- **Uniform-Interval Specialization of Sarnak's Theorem**: given sequences `a b : ℕ → ℝ` with
`a ℓ → +∞`, if every positive-shift `k`-point Liouville correlation vanishes uniformly over
`x ∈ [a ℓ, b ℓ]` as `ℓ → ∞`, then for every deterministic sequence `f : ℕ → ℂ` the twisted
Liouville averages vanish uniformly over `x ∈ [a ℓ, b ℓ]` as `ℓ → ∞`. -/
theorem tendsto_sarnak_on_intervals_of_chowla {a b : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    (hChowla : ∀ (k : ℕ), 1 ≤ k → ∀ (h : Fin k → ℕ), Function.Injective h →
      (∀ j : Fin k, 0 < h j) →
      ∀ ε > 0, ∃ L₀ : ℕ, ∀ ℓ ≥ L₀, ∀ x ∈ Set.Icc (a ℓ) (b ℓ),
        |(1 / x) * ∑ n ∈ Icc 1 ⌊x⌋₊, ((∏ j : Fin k, liouville (n + h j) : ℤ) : ℝ)| < ε)
    {f : ℕ → ℂ} (hf : IsDeterministic f) :
    ∀ ε > 0, ∃ L₀ : ℕ, ∀ ℓ ≥ L₀, ∀ x ∈ Set.Icc (a ℓ) (b ℓ),
      ‖((1 / x : ℝ) : ℂ) * ∑ n ∈ Icc 1 ⌊x⌋₊, (liouville n : ℂ) * f n‖ < ε := by
  let L : Filter (ℕ × ℝ) :=
    Filter.comap Prod.fst atTop ⊓ Filter.principal { p : ℕ × ℝ | p.2 ∈ Set.Icc (a p.1) (b p.1) }
  have hev_iff : ∀ P : ℕ × ℝ → Prop,
      (∀ᶠ p in L, P p) ↔ ∃ L₀ : ℕ, ∀ ℓ ≥ L₀, ∀ x ∈ Set.Icc (a ℓ) (b ℓ), P (ℓ, x) := fun P ↦ by
    rw [Filter.eventually_inf_principal, Filter.eventually_comap]
    simp only [Filter.eventually_atTop]
    exact ⟨fun ⟨L₀, hL₀⟩ ↦ ⟨L₀, fun ℓ hℓ x hx ↦ hL₀ ℓ hℓ (ℓ, x) rfl hx⟩,
      fun ⟨L₀, hL₀⟩ ↦ ⟨L₀, fun ℓ hℓ ⟨ℓ', x⟩ heq hx ↦ by cases heq; exact hL₀ ℓ' hℓ x hx⟩⟩
  have hX : Tendsto Prod.snd L atTop := by
    rw [Filter.tendsto_atTop]; intro M; rw [hev_iff]
    obtain ⟨L₀, hL₀⟩ := (Filter.tendsto_atTop.mp ha M).exists_forall_of_atTop
    exact ⟨L₀, fun ℓ hℓ x hx ↦ (hL₀ ℓ hℓ).trans hx.1⟩
  have hChL : ∀ (k : ℕ), 1 ≤ k → ∀ (h : Fin k → ℕ), Function.Injective h →
      (∀ j : Fin k, 0 < h j) → Tendsto (fun p : ℕ × ℝ ↦ (1 / p.2) *
        ∑ n ∈ Icc 1 ⌊p.2⌋₊, ((∏ j : Fin k, liouville (n + h j) : ℤ) : ℝ)) L (nhds 0) :=
    fun k hk h hinj hpos ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ (hev_iff _).mpr <|
      let ⟨L₀, hL₀⟩ := hChowla k hk h hinj hpos ε hε
      ⟨L₀, fun ℓ hℓ x hx ↦ by simpa only [Real.dist_eq, sub_zero] using hL₀ ℓ hℓ x hx⟩
  intro ε hε
  simpa only [hev_iff, dist_zero_right] using
    (Metric.tendsto_nhds.mp (tendsto_sarnak_of_chowla_filter hX hChL hf)) ε hε

/-- **Sarnak's Theorem (`Chowla → Sarnak`)**: the global Chowla Conjecture implies the global
Sarnak Conjecture. -/
theorem sarnakConjecture_of_chowlaConjecture (hC : ChowlaConjecture) : SarnakConjecture :=
  fun f hf ↦ tendsto_sarnak_of_chowla_filter tendsto_id (fun k hk h hinj hpos ↦
    (hC k (Nat.pos_of_ne_zero (by omega)) (fun j ↦ (h j : ℤ))
      (Nat.cast_injective.comp hinj)).congr fun x ↦ by
      congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_; congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [show (n : ℤ) + (h j : ℤ) = ((n + h j : ℕ) : ℤ) by push_cast; rfl,
        liouvilleInt_natCast_of_pos (Nat.add_pos_right n (hpos j))]) hf

end ChowlaImpliesSarnak

/-! ### Positive and negative determinism witnesses -/

section Witnesses

/-- Every periodic sequence `f : ℕ → ℂ` with positive period `T ≥ 1` is deterministic. -/
theorem isDeterministic_periodic {f : ℕ → ℂ} {T : ℕ} (hT : 1 ≤ T)
    (hf : ∀ n : ℕ, f (n + T) = f n) : IsDeterministic f := by
  classical
  have hTpos : 0 < T := hT
  have hper : ∀ q r : ℕ, f (r + q * T) = f r := fun q ↦ by
    induction q with
    | zero => intro r; simp
    | succ q ih => intro r; rw [Nat.succ_mul, ← add_assoc, hf, ih]
  refine ⟨⟨∑ r ∈ Finset.range T, ‖f r‖, fun n ↦ ?_⟩, fun ε hε δ hδ ↦ ?_⟩
  · have hdiv : n = n % T + (n / T) * T := by
      have := (Nat.mod_add_div n T).symm; rwa [mul_comm] at this
    rw [show f n = f (n % T) by conv_lhs => rw [hdiv]; exact hper (n / T) (n % T)]
    exact Finset.single_le_sum (f := fun r ↦ ‖f r‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_range.mpr (Nat.mod_lt n hTpos))
  · refine ⟨(T : ℝ), by exact_mod_cast hTpos, fun m _ ↦
      ⟨(Finset.range T).image fun r j ↦ f (r + j.1 + 1), ?_, fun n _ ↦ ?_⟩⟩
    · calc (((Finset.range T).image fun r (j : Fin m) ↦ f (r + j.1 + 1)).card : ℝ)
          ≤ ((Finset.range T).card : ℝ) := by exact_mod_cast Finset.card_image_le
        _ = (T : ℝ) * 1 := by simp
        _ ≤ (T : ℝ) * Real.exp ((0 + δ) * (m : ℝ)) := by
            gcongr; exact Real.one_le_exp (by positivity)
    · refine ⟨fun j ↦ f (n % T + j.1 + 1),
        Finset.mem_image.mpr ⟨n % T, Finset.mem_range.mpr (Nat.mod_lt n hTpos), rfl⟩,
        fun j ↦ ?_⟩
      have hdiv : n + j.1 + 1 = (n % T + j.1 + 1) + (n / T) * T := by
        have h := (Nat.mod_add_div n T).symm; rw [mul_comm] at h; omega
      rw [hdiv, hper, sub_self, norm_zero]; exact hε.le

/-- Every constant complex sequence `fun _ ↦ c` is deterministic. -/
theorem isDeterministic_const (c : ℂ) : IsDeterministic (fun _ : ℕ ↦ c) :=
  isDeterministic_periodic (T := 1) le_rfl (fun _ ↦ rfl)

private def encodeBits {m : ℕ} : (Fin m → Bool) → ℕ :=
  Nat.rec (motive := fun k ↦ (Fin k → Bool) → ℕ)
    (fun _ ↦ 0) (fun _ ih b ↦ Nat.bit (b 0) (ih (Fin.tail b))) m

private lemma testBit_encodeBits {m : ℕ} (b : Fin m → Bool) (j : Fin m) :
    Nat.testBit (encodeBits b) j.1 = b j := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    refine Fin.cases (by simp [encodeBits]) (fun i ↦ ?_) j
    simpa [encodeBits, Nat.testBit_bit_succ, Fin.tail] using ih (Fin.tail b) i

private def binaryUniversal (n : ℕ) : ℂ :=
  if Nat.testBit (Nat.unpair (Nat.sqrt n)).2 (n - (Nat.sqrt n) ^ 2) then 1 else 0

private lemma norm_binaryUniversal_le_one (n : ℕ) : ‖binaryUniversal n‖ ≤ 1 := by
  unfold binaryUniversal; split_ifs <;> simp

private lemma binaryUniversal_contains_word {m : ℕ} (b : Fin m → Bool) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ j : Fin m, binaryUniversal (n + j.1 + 1) = if b j then 1 else 0 := by
  set r : ℕ := Nat.pair (max m 2) (encodeBits b)
  have hr_ge : max m 2 ≤ r := by simpa [r, Nat.unpair_pair] using Nat.unpair_left_le r
  have hr2 : 2 ≤ r := (le_max_right m 2).trans hr_ge
  have hrm : m ≤ r := (le_max_left m 2).trans hr_ge
  have hr2_sq : 4 ≤ r ^ 2 := by nlinarith
  refine ⟨r ^ 2 - 1, by omega, fun j ↦ ?_⟩
  have hidx : r ^ 2 - 1 + j.1 + 1 = r ^ 2 + j.1 := by omega
  have hsqrt : Nat.sqrt (r ^ 2 + j.1) = r := by
    have hjr : j.1 < r := lt_of_lt_of_le j.isLt hrm
    exact le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by nlinarith)))
      (Nat.le_sqrt.mpr (by nlinarith))
  rw [hidx]
  simp only [binaryUniversal, hsqrt, add_tsub_cancel_left, r, Nat.unpair_pair, testBit_encodeBits]

private lemma log_two_le_of_hasSeqEntropyLE_binaryUniversal {σ : ℝ}
    (h : HasSeqEntropyLE binaryUniversal σ) : Real.log 2 ≤ σ := by
  classical
  by_contra hlt; push Not at hlt
  -- Step 1: Extract a `(1 / 3)`-cover `S` at scale `m := ⌈C₀ / δ⌉₊ + 1`, `δ := (log 2 - σ) / 2`.
  set δ : ℝ := (Real.log 2 - σ) / 2
  have hδpos : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨C₀, _, hcov⟩ := h.2 (1 / 3) (by norm_num) δ hδpos
  set m : ℕ := ⌈C₀ / δ⌉₊ + 1
  obtain ⟨S, hScard, hSball⟩ := hcov m (Nat.succ_pos _)
  -- Step 2: Embed all `2 ^ m` binary words injectively into `S` via well-separated centers.
  have hpick : ∀ b : Fin m → Bool, ∃ w ∈ S,
      ∀ j : Fin m, ‖(if b j then (1 : ℂ) else 0) - w j‖ ≤ 1 / 3 := fun b ↦ by
    obtain ⟨n, hn1, hnb⟩ := binaryUniversal_contains_word b
    obtain ⟨w, hwS, hw⟩ := hSball n hn1
    exact ⟨w, hwS, fun j ↦ by simpa only [hnb j] using hw j⟩
  let φ : (Fin m → Bool) → (Fin m → ℂ) := fun b ↦ Classical.choose (hpick b)
  have hφ_inj : Function.Injective φ := fun b₁ b₂ hEq ↦ by
    by_contra hne
    have ⟨j, hj⟩ : ∃ j : Fin m, b₁ j ≠ b₂ j := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    have hdiff1 : ‖(if b₁ j then (1 : ℂ) else 0) - (if b₂ j then 1 else 0)‖ = 1 := by
      cases hb1 : b₁ j <;> cases hb2 : b₂ j <;> simp_all
    have h1 := (Classical.choose_spec (hpick b₁)).2 j
    rw [show Classical.choose (hpick b₁) = φ b₂ from hEq] at h1
    rw [show (if b₁ j then (1 : ℂ) else 0) - (if b₂ j then 1 else 0) =
        ((if b₁ j then (1 : ℂ) else 0) - φ b₂ j) - ((if b₂ j then (1 : ℂ) else 0) - φ b₂ j) by
      ring] at hdiff1
    linarith [(Classical.choose_spec (hpick b₂)).2 j,
      norm_sub_le ((if b₁ j then (1 : ℂ) else 0) - φ b₂ j)
        ((if b₂ j then (1 : ℂ) else 0) - φ b₂ j)]
  have hcard_ge : 2 ^ m ≤ S.card := by
    calc 2 ^ m = ((Finset.univ : Finset (Fin m → Bool)).image φ).card := by
          rw [Finset.card_image_of_injective _ hφ_inj]; simp
      _ ≤ S.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun b _ ↦
          (Classical.choose_spec (hpick b)).1)
  -- Step 3: Derive the contradiction `exp (δ * m) ≤ C₀ < δ * m + 1 ≤ exp (δ * m)`.
  have hexp_ge : Real.exp (Real.log 2 * (m : ℝ)) ≤ C₀ * Real.exp ((σ + δ) * (m : ℝ)) := by
    rw [show Real.exp (Real.log 2 * (m : ℝ)) = (2 : ℝ) ^ m by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]]
    exact le_trans (by exact_mod_cast hcard_ge) hScard
  have hexp_delta : Real.exp (δ * (m : ℝ)) ≤ C₀ := by
    rw [show Real.log 2 * (m : ℝ) = (σ + δ) * (m : ℝ) + δ * (m : ℝ) by dsimp only [δ]; ring,
      Real.exp_add] at hexp_ge
    nlinarith [Real.exp_pos ((σ + δ) * (m : ℝ))]
  have hm_gt : C₀ / δ < (m : ℝ) :=
    (Nat.le_ceil _).trans_lt (by push_cast [m]; linarith)
  linarith only [hexp_delta, (div_lt_iff₀ hδpos).mp hm_gt, Real.add_one_le_exp (δ * (m : ℝ))]

private lemma hasSeqEntropyLE_binaryUniversal_log_two :
    HasSeqEntropyLE binaryUniversal (Real.log 2) := by
  classical
  refine ⟨⟨1, norm_binaryUniversal_le_one⟩, fun ε hε δ hδ ↦ ⟨1, one_pos, fun m _ ↦ ?_⟩⟩
  let embed : (Fin m → Bool) → (Fin m → ℂ) := fun b j ↦ if b j then 1 else 0
  refine ⟨Finset.univ.image embed, ?_, fun n _ ↦ ?_⟩
  · have hcard : (Finset.univ.image embed).card ≤ 2 ^ m := Finset.card_image_le.trans (by simp)
    calc ((Finset.univ.image embed).card : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hcard
      _ = 1 * Real.exp (Real.log 2 * (m : ℝ)) := by
          rw [one_mul, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
      _ ≤ 1 * Real.exp ((Real.log 2 + δ) * (m : ℝ)) := by gcongr; linarith
  · let b : Fin m → Bool := fun j ↦ Nat.testBit (Nat.unpair (Nat.sqrt (n + j.1 + 1))).2
        ((n + j.1 + 1) - (Nat.sqrt (n + j.1 + 1)) ^ 2)
    refine ⟨embed b, Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩, fun j ↦ ?_⟩
    rw [show binaryUniversal (n + j.1 + 1) = embed b j from rfl, sub_self, norm_zero]; exact hε.le

/-- There exists a bounded complex sequence `f : ℕ → ℂ` with exact sequence topological entropy
`ENNReal.ofReal (Real.log 2)`. -/
theorem exists_bounded_seqTopologicalEntropy_eq_log_two :
    ∃ f : ℕ → ℂ, (∃ M : ℝ, ∀ n : ℕ, ‖f n‖ ≤ M) ∧
      seqTopologicalEntropy f = ENNReal.ofReal (Real.log 2) :=
  ⟨binaryUniversal, ⟨1, norm_binaryUniversal_le_one⟩, le_antisymm
    ((seqTopologicalEntropy_le_ofReal_iff (Real.log_pos (by norm_num)).le).mpr
      hasSeqEntropyLE_binaryUniversal_log_two)
    (le_sInf fun _ ⟨σ, ⟨_, hσ⟩, h⟩ ↦
      h ▸ ENNReal.ofReal_le_ofReal (log_two_le_of_hasSeqEntropyLE_binaryUniversal hσ))⟩

/-- Negative witness: there exists a bounded complex sequence `f : ℕ → ℂ` that is not
deterministic. -/
theorem exists_bounded_not_isDeterministic :
    ∃ f : ℕ → ℂ, (∃ M : ℝ, ∀ n : ℕ, ‖f n‖ ≤ M) ∧ ¬ IsDeterministic f :=
  ⟨binaryUniversal, ⟨1, norm_binaryUniversal_le_one⟩, fun hdet ↦ by
    linarith only [log_two_le_of_hasSeqEntropyLE_binaryUniversal hdet,
      Real.log_pos (by norm_num : (1 : ℝ) < 2)]⟩

end Witnesses

end ArithmeticFunction
