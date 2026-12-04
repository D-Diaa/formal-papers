/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.PolynomialRank.QuadEquidist

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import PaperLib.Combinatorics.Additive.PolynomialRank.FullEquidist

/-!
# General-Degree Equidistribution on Restricted Alphabets and Sharpness Obstructions

This module develops the general-degree restricted-alphabet equidistribution threshold interface,
proves the full-alphabet polynomial equidistribution rank dichotomy (Green–Tao 2009;
Milićević 2019; Janzer 2020) and its bounded-degree and functional decomposition consequences
under standard Lean axioms, states the canonical Gowers–Karam (2022) restricted-alphabet
equidistribution `Prop` hypothesis, and proves base cases and sharpness obstructions.

## Main declarations

* `ZMod.IsEquidistThreshold`, `ZMod.boundedDegThreshold`,
  `ZMod.IsBoundedDegEquidistThreshold`, `ZMod.minimalEquidistThreshold`: exact-degree and
  bounded-degree restricted-alphabet equidistribution thresholds on `S ^ n ⊆ (ZMod p) ^ n`,
  together with the `ℕ∞`-valued canonical minimal threshold.
* `ZMod.IsEquidistThreshold.relPolyRank_le_max_one`,
  `ZMod.IsEquidistThreshold.isBoundedDegEquidistThreshold`,
  `ZMod.exists_poly_comp_of_polyRank_le`, `ZMod.IsEquidistThreshold.polyRank_univ_le_max_one`,
  `ZMod.IsEquidistThreshold.exists_poly_comp_of_bias_univ`: bounded-degree and full-alphabet
  Green–Tao consequences conditional on `IsEquidistThreshold`, proved under standard Lean axioms.
* `ZMod.isEquidistThreshold_const_one_of_subsingleton`,
  `ZMod.isBoundedDegEquidistThreshold_const_one_of_subsingleton`,
  `ZMod.isEquidistThreshold_affineThreshold`, `ZMod.isBoundedDegEquidistThreshold_affineThreshold`,
  `ZMod.isEquidistThreshold_quadThreshold`, `ZMod.isBoundedDegEquidistThreshold_quadThreshold`:
  unmarked base-case thresholds under standard Lean axioms for subsingleton alphabets, `d = 1`,
  and `d = 2`.
* `ZMod.singleton_alphabet_obstruction`, `ZMod.vanishing_ideal_necessity_sum_sq_sub_X`,
  `ZMod.polyBoxAvg_zero_freq_eq_one`, `ZMod.relPolyRank_zero_sum_X_eq`,
  `ZMod.relPolyRank_one_paired_sq_free_ge`, `ZMod.exists_high_relPolyRank_exact_degree`:
  unmarked obstructions under standard Lean axioms showing necessity of `2 ≤ #S`, vanishing-ideal
  quotients `relPolyRank`, and `s ≠ 0`.
* `ZMod.exists_equidistThreshold_univ`: full-alphabet polynomial equidistribution rank dichotomy
  (Green–Tao 2009; Milićević 2019; Janzer 2020), proved under standard Lean axioms via
  `PaperLib.Combinatorics.PolynomialRank.exists_fullEquidist_threshold`.
* `ZMod.forall_minimalEquidistThreshold_univ_lt_top`,
  `ZMod.exists_boundedDegEquidistThreshold_univ`,
  `ZMod.exists_polyRank_univ_bound_of_bias`, `ZMod.exists_poly_comp_of_bias_univ`:
  full-alphabet bounded-degree and Green–Tao consequences proved under standard Lean axioms.
* `ZMod.GowersKaramEquidistHypothesis`, `ZMod.gowersKaramEquidistHypothesis_def`,
  `ZMod.gowersKaramEquidistHypothesis_iff`,
  `ZMod.GowersKaramEquidistHypothesis.forall_minimalEquidistThreshold_lt_top`,
  `ZMod.GowersKaramEquidistHypothesis.exists_boundedDegEquidistThreshold`: canonical restricted-
  alphabet equidistribution `Prop` hypothesis (Gowers–Karam 2022) and unmarked consequences under
  standard Lean axioms.
-/

@[expose] public section

open MvPolynomial Finset

namespace ZMod

section Thresholds

/-- Exact-degree restricted-alphabet equidistribution threshold predicate for `(p, d, S)`:
for every `ε ∈ (0, 1]`, `n ≥ 1`, `P` of total degree `d`, and nonzero frequency `s ≠ 0`,
`ε ≤ ‖polyBoxAvg S s P‖` forces `relPolyRank (d - 1) S P ≤ H ε`. -/
def IsEquidistThreshold {p : ℕ} [NeZero p] (S : Finset (ZMod p)) (d : ℕ)
    (H : ℝ → ℕ) : Prop :=
  ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ (n : ℕ), 1 ≤ n →
    ∀ (P : MvPolynomial (Fin n) (ZMod p)), P.totalDegree = d → ∀ (s : ZMod p), s ≠ 0 →
      ε ≤ ‖polyBoxAvg S s P‖ → relPolyRank (d - 1) (S : Set (ZMod p)) P ≤ H ε

/-- Definitional unfolding of `ZMod.IsEquidistThreshold`. -/
theorem isEquidistThreshold_def {p : ℕ} [NeZero p] (S : Finset (ZMod p)) (d : ℕ)
    (H : ℝ → ℕ) :
    IsEquidistThreshold S d H =
      (∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ (n : ℕ), 1 ≤ n →
        ∀ (P : MvPolynomial (Fin n) (ZMod p)), P.totalDegree = d → ∀ (s : ZMod p), s ≠ 0 →
          ε ≤ ‖polyBoxAvg S s P‖ → relPolyRank (d - 1) (S : Set (ZMod p)) P ≤ H ε) :=
  rfl

/-- Bounded-degree extension `max (H ε) 1` of an exact-degree threshold function `H`. -/
def boundedDegThreshold (H : ℝ → ℕ) (ε : ℝ) : ℕ := max (H ε) 1

/-- Definitional unfolding of `ZMod.boundedDegThreshold`. -/
theorem boundedDegThreshold_def (H : ℝ → ℕ) (ε : ℝ) :
    boundedDegThreshold H ε = max (H ε) 1 := rfl

/-- `boundedDegThreshold H ε` is always at least `1`. -/
@[simp]
theorem one_le_boundedDegThreshold (H : ℝ → ℕ) (ε : ℝ) : 1 ≤ boundedDegThreshold H ε :=
  le_max_right _ _

/-- `H ε ≤ boundedDegThreshold H ε` for all `ε`. -/
theorem le_boundedDegThreshold (H : ℝ → ℕ) (ε : ℝ) : H ε ≤ boundedDegThreshold H ε :=
  le_max_left _ _

/-- Bounded-degree restricted-alphabet equidistribution threshold predicate for `(p, d, S)`:
extends `IsEquidistThreshold` to all polynomials with `P.totalDegree ≤ d`. -/
def IsBoundedDegEquidistThreshold {p : ℕ} [NeZero p] (S : Finset (ZMod p)) (d : ℕ)
    (H : ℝ → ℕ) : Prop :=
  ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ (n : ℕ), 1 ≤ n →
    ∀ (P : MvPolynomial (Fin n) (ZMod p)), P.totalDegree ≤ d → ∀ (s : ZMod p), s ≠ 0 →
      ε ≤ ‖polyBoxAvg S s P‖ → relPolyRank (d - 1) (S : Set (ZMod p)) P ≤ H ε

/-- Definitional unfolding of `ZMod.IsBoundedDegEquidistThreshold`. -/
theorem isBoundedDegEquidistThreshold_def {p : ℕ} [NeZero p] (S : Finset (ZMod p)) (d : ℕ)
    (H : ℝ → ℕ) :
    IsBoundedDegEquidistThreshold S d H =
      (∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ (n : ℕ), 1 ≤ n →
        ∀ (P : MvPolynomial (Fin n) (ZMod p)), P.totalDegree ≤ d → ∀ (s : ZMod p), s ≠ 0 →
          ε ≤ ‖polyBoxAvg S s P‖ → relPolyRank (d - 1) (S : Set (ZMod p)) P ≤ H ε) := rfl

/-- Canonical `ℕ∞`-valued minimal exact-degree equidistribution threshold `H^{min}_{p,d,S}(ε)`. -/
noncomputable def minimalEquidistThreshold {p : ℕ} [NeZero p] (S : Finset (ZMod p))
    (d : ℕ) (ε : ℝ) : ℕ∞ :=
  sSup { r : ℕ∞ | ∃ (n : ℕ) (P : MvPolynomial (Fin n) (ZMod p)) (s : ZMod p),
    1 ≤ n ∧ P.totalDegree = d ∧ s ≠ 0 ∧ ε ≤ ‖polyBoxAvg S s P‖ ∧
      r = (relPolyRank (d - 1) (S : Set (ZMod p)) P : ℕ∞) }

/-- Definitional unfolding of `ZMod.minimalEquidistThreshold`. -/
theorem minimalEquidistThreshold_def {p : ℕ} [NeZero p] (S : Finset (ZMod p))
    (d : ℕ) (ε : ℝ) :
    minimalEquidistThreshold S d ε =
      sSup { r : ℕ∞ | ∃ (n : ℕ) (P : MvPolynomial (Fin n) (ZMod p)) (s : ZMod p),
        1 ≤ n ∧ P.totalDegree = d ∧ s ≠ 0 ∧ ε ≤ ‖polyBoxAvg S s P‖ ∧
          r = (relPolyRank (d - 1) (S : Set (ZMod p)) P : ℕ∞) } := rfl

/-- Monotonicity of `IsEquidistThreshold` under pointwise larger threshold functions on
`(0, 1]`. -/
theorem IsEquidistThreshold.mono_fn {p : ℕ} [NeZero p] {S : Finset (ZMod p)} {d : ℕ}
    {H H' : ℝ → ℕ} (hH : IsEquidistThreshold S d H)
    (hHH' : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, H ε ≤ H' ε) : IsEquidistThreshold S d H' :=
  fun ε hε n hn P hP s hs hbias ↦ (hH ε hε n hn P hP s hs hbias).trans (hHH' ε hε)

/-- An exact-degree threshold holds for any positive `ε` (automatically bounding `ε ≤ 1`). -/
theorem IsEquidistThreshold.apply_of_pos {p : ℕ} [NeZero p] {S : Finset (ZMod p)} {d : ℕ}
    {H : ℝ → ℕ} (hH : IsEquidistThreshold S d H) {ε : ℝ} (hε : 0 < ε)
    {n : ℕ} (hn : 1 ≤ n) {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree = d)
    {s : ZMod p} (hs : s ≠ 0) (hbias : ε ≤ ‖polyBoxAvg S s P‖) :
    relPolyRank (d - 1) (S : Set (ZMod p)) P ≤ H ε :=
  hH ε ⟨hε, hbias.trans (norm_polyBoxAvg_le_one S s P)⟩ n hn P hP s hs hbias

/-- A bounded-degree threshold is in particular an exact-degree threshold. -/
theorem IsBoundedDegEquidistThreshold.isEquidistThreshold {p : ℕ} [NeZero p]
    {S : Finset (ZMod p)} {d : ℕ} {H : ℝ → ℕ} (hH : IsBoundedDegEquidistThreshold S d H) :
    IsEquidistThreshold S d H :=
  fun ε hε n hn P hP s hs hbias ↦ hH ε hε n hn P hP.le s hs hbias

/-- Monotonicity of `IsBoundedDegEquidistThreshold` under pointwise larger thresholds. -/
theorem IsBoundedDegEquidistThreshold.mono_fn {p : ℕ} [NeZero p] {S : Finset (ZMod p)}
    {d : ℕ} {H H' : ℝ → ℕ} (hH : IsBoundedDegEquidistThreshold S d H)
    (hHH' : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, H ε ≤ H' ε) :
    IsBoundedDegEquidistThreshold S d H' :=
  fun ε hε n hn P hP s hs hbias ↦ (hH ε hε n hn P hP s hs hbias).trans (hHH' ε hε)

/-- A bounded-degree threshold holds for any positive `ε` (since `‖polyBoxAvg‖ ≤ 1`). -/
theorem IsBoundedDegEquidistThreshold.apply_of_pos {p : ℕ} [NeZero p]
    {S : Finset (ZMod p)} {d : ℕ} {H : ℝ → ℕ} (hH : IsBoundedDegEquidistThreshold S d H)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) {P : MvPolynomial (Fin n) (ZMod p)}
    (hP : P.totalDegree ≤ d) {s : ZMod p} (hs : s ≠ 0) (hbias : ε ≤ ‖polyBoxAvg S s P‖) :
    relPolyRank (d - 1) (S : Set (ZMod p)) P ≤ H ε :=
  hH ε ⟨hε, hbias.trans (norm_polyBoxAvg_le_one S s P)⟩ n hn P hP s hs hbias

/-- For a nonempty alphabet `S` over a prime field `ZMod p`, any bounded-degree threshold
satisfies `1 ≤ H ε` on `(0, 1]`. -/
theorem IsBoundedDegEquidistThreshold.one_le {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : S.Nonempty) {d : ℕ} {H : ℝ → ℕ} (hH : IsBoundedDegEquidistThreshold S d H)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) : 1 ≤ H ε := by
  have havg : ‖polyBoxAvg S 1 (C 1 : MvPolynomial (Fin 1) (ZMod p))‖ = 1 := by
    have hS_ne : (#S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
    have hbox : polyBoxAvg S 1 (C 1 : MvPolynomial (Fin 1) (ZMod p)) =
        (stdAddChar (N := p) 1 : ℂ) := by
      rw [polyBoxAvg_def]
      simp only [eval_C, mul_one, Finset.sum_const, Fintype.card_piFinset_const, pow_one,
        nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hS_ne, one_mul]
    rw [hbox, stdAddChar_apply]; exact Circle.norm_coe _
  have hle := hH ε hε 1 le_rfl (C 1 : MvPolynomial (Fin 1) (ZMod p)) (by simp) 1 one_ne_zero
    (havg.symm ▸ hε.2)
  have hpos : 0 < relPolyRank (d - 1) (S : Set (ZMod p)) (C 1 : MvPolynomial (Fin 1) (ZMod p)) := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have hrk := hasRelPolyRankLe_relPolyRank (d - 1) (S : Set (ZMod p))
      (C 1 : MvPolynomial (Fin 1) (ZMod p))
    rw [h0] at hrk
    obtain ⟨P₀, _, hvan, h0rk⟩ := hrk
    rw [hasPolyRankLe_zero_right_iff, sub_eq_zero] at h0rk
    obtain ⟨a, ha⟩ := hS
    have h1 := hvan (fun _ ↦ a) (fun _ ↦ ha)
    rw [← h0rk, eval_C] at h1; exact one_ne_zero h1
  omega

/-- Characterization of when `minimalEquidistThreshold S d ε ≤ k` for a finite `k : ℕ`. -/
theorem minimalEquidistThreshold_le_iff {p : ℕ} [NeZero p] {S : Finset (ZMod p)} {d : ℕ}
    {ε : ℝ} {k : ℕ} :
    minimalEquidistThreshold S d ε ≤ (k : ℕ∞) ↔
      ∀ (n : ℕ), 1 ≤ n → ∀ (P : MvPolynomial (Fin n) (ZMod p)), P.totalDegree = d →
        ∀ (s : ZMod p), s ≠ 0 → ε ≤ ‖polyBoxAvg S s P‖ →
          relPolyRank (d - 1) (S : Set (ZMod p)) P ≤ k := by
  rw [minimalEquidistThreshold_def, sSup_le_iff]
  exact ⟨fun h n hn P hP s hs hbias ↦ Nat.cast_le.mp
      (h (relPolyRank (d - 1) (S : Set (ZMod p)) P : ℕ∞) ⟨n, P, s, hn, hP, hs, hbias, rfl⟩),
    fun h _ ⟨n, P, s, hn, hP, hs, hbias, hr⟩ ↦ hr ▸ Nat.cast_le.mpr (h n hn P hP s hs hbias)⟩

/-- A threshold function `H` witnesses `IsEquidistThreshold S d H` if and only if
`minimalEquidistThreshold S d ε ≤ H ε` for all `ε ∈ (0, 1]`. -/
theorem isEquidistThreshold_iff_forall_minimalEquidistThreshold_le {p : ℕ} [NeZero p]
    {S : Finset (ZMod p)} {d : ℕ} {H : ℝ → ℕ} :
    IsEquidistThreshold S d H ↔
      ∀ ε ∈ Set.Ioc (0 : ℝ) 1, minimalEquidistThreshold S d ε ≤ (H ε : ℕ∞) := by
  simp only [isEquidistThreshold_def, minimalEquidistThreshold_le_iff]

/-- Existence of an exact-degree threshold function is equivalent to finiteness of
`minimalEquidistThreshold S d ε` for every `ε ∈ (0, 1]`. -/
theorem exists_isEquidistThreshold_iff_forall_minimalEquidistThreshold_lt_top {p : ℕ} [NeZero p]
    {S : Finset (ZMod p)} {d : ℕ} :
    (∃ H : ℝ → ℕ, IsEquidistThreshold S d H) ↔
      ∀ ε ∈ Set.Ioc (0 : ℝ) 1, minimalEquidistThreshold S d ε < ⊤ := by
  constructor
  · rintro ⟨H, hH⟩ ε hε
    exact lt_of_le_of_lt
      (isEquidistThreshold_iff_forall_minimalEquidistThreshold_le.mp hH ε hε)
      (WithTop.coe_lt_top _)
  · intro hlt
    refine ⟨fun ε ↦ (minimalEquidistThreshold S d ε).toNat,
      isEquidistThreshold_iff_forall_minimalEquidistThreshold_le.mpr fun ε hε ↦ ?_⟩
    exact le_of_eq (ENat.natCast_toNat (hlt ε hε).ne).symm

/-- Conditional bounded-degree corollary (`cor:poly-rank-equidist-le`): from an exact-degree
threshold `H` for `(p, d, S)` with `1 ≤ d`, every polynomial `P` of total degree `≤ d` with
bias `ε ≤ ‖polyBoxAvg S s P‖` (`s ≠ 0`, `0 < ε`) satisfies
`relPolyRank (d - 1) S P ≤ boundedDegThreshold H ε`. -/
theorem IsEquidistThreshold.relPolyRank_le_max_one {p : ℕ} [NeZero p] {S : Finset (ZMod p)}
    {d : ℕ} {H : ℝ → ℕ} (hH : IsEquidistThreshold S d H) (hd : 1 ≤ d)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n)
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ d)
    {s : ZMod p} (hs : s ≠ 0) (hbias : ε ≤ ‖polyBoxAvg S s P‖) :
    relPolyRank (d - 1) (S : Set (ZMod p)) P ≤ boundedDegThreshold H ε := by
  rcases eq_or_lt_of_le hP with rfl | hlt
  · exact (hH.apply_of_pos hε hn rfl hs hbias).trans (le_boundedDegThreshold H ε)
  · have hP1 : P.totalDegree ≤ d - 1 := by omega
    exact (relPolyRank_le_polyRank (d - 1) (S : Set (ZMod p)) P).trans
      ((polyRank_le_one_of_totalDegree_le hP1).trans (one_le_boundedDegThreshold H ε))

/-- Passing from an exact-degree threshold to a bounded-degree threshold via
`boundedDegThreshold`. -/
theorem IsEquidistThreshold.isBoundedDegEquidistThreshold {p : ℕ} [NeZero p]
    {S : Finset (ZMod p)} {d : ℕ} {H : ℝ → ℕ} (hH : IsEquidistThreshold S d H) (hd : 1 ≤ d) :
    IsBoundedDegEquidistThreshold S d (boundedDegThreshold H) :=
  fun _ hε _ hn _ hP _ hs hbias ↦ hH.relPolyRank_le_max_one hd hε.1 hn hP hs hbias

private lemma totalDegree_finsetProd_of_isDomain {σ F ι : Type*} [CommRing F] [IsDomain F]
    {s : Finset ι} {f : ι → MvPolynomial σ F} (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).totalDegree = ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      totalDegree_mul_of_isDomain (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma hasPolyProductRank_eq_C_mul_prod_nonconst {n : ℕ} {F : Type*} [Field F]
    {e d : ℕ} {Q : MvPolynomial (Fin n) F}
    (hQ : HasPolyProductRank e Q) (hdeg : Q.totalDegree ≤ d) :
    ∃ (c : F) (m : ℕ) (f : Fin m → MvPolynomial (Fin n) F),
      m ≤ d ∧ (∀ j, (f j).totalDegree ≤ e) ∧ Q = C c * ∏ j, f j := by
  by_cases hQ0 : Q = 0
  · subst hQ0
    exact ⟨0, 0, Fin.elim0, Nat.zero_le d, fun j ↦ j.elim0, by simp⟩
  rcases hQ with ⟨k, g, hg, rfl⟩
  have hg0 : ∀ i, g i ≠ 0 := fun i hi ↦ hQ0 (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  let nonconst := Finset.univ.filter fun i : Fin k ↦ 1 ≤ (g i).totalDegree
  let consts := Finset.univ.filter fun i : Fin k ↦ (g i).totalDegree = 0
  have hpart : Disjoint nonconst consts ∧ nonconst ∪ consts = Finset.univ := by
    refine ⟨Finset.disjoint_left.mpr fun i h1 h2 ↦ ?_, Finset.ext fun i ↦ ?_⟩
    · rw [Finset.mem_filter] at h1 h2
      omega
    · simp only [nonconst, consts, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      omega
  have hc_prod : ∃ c : F, ∏ i ∈ consts, g i = C c := by
    refine ⟨∏ i ∈ consts, (g i).coeff 0, ?_⟩
    rw [map_prod]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    exact totalDegree_eq_zero_iff_eq_C.mp (Finset.mem_filter.mp hi).2
  obtain ⟨c, hc⟩ := hc_prod
  let m := #nonconst
  let eqv : Fin m ≃ nonconst := nonconst.equivFin.symm
  have hm_le : m ≤ d := by
    have hdeg_nonconst :
        (∏ i ∈ nonconst, g i).totalDegree = ∑ i ∈ nonconst, (g i).totalDegree :=
      totalDegree_finsetProd_of_isDomain fun i _ ↦ hg0 i
    have hdeg_prod : (∏ i ∈ nonconst, g i).totalDegree ≤ d := by
      have hc0 : c ≠ 0 := by
        intro hc0
        have : (∏ i ∈ consts, g i) = 0 := by rw [hc, hc0, map_zero]
        obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp this
        exact hg0 i hi
      have hne_prod : (∏ i ∈ nonconst, g i) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ hg0 i
      have hsplit : (∏ i : Fin k, g i) = C c * ∏ i ∈ nonconst, g i := by
        rw [← hpart.2, Finset.prod_union hpart.1, mul_comm, hc]
      rw [hsplit, totalDegree_mul_of_isDomain (C_ne_zero.mpr hc0) hne_prod,
        totalDegree_C, zero_add] at hdeg
      exact hdeg
    calc
      m = #nonconst := rfl
      _ = ∑ _i ∈ nonconst, 1 := Finset.card_eq_sum_ones nonconst
      _ ≤ ∑ i ∈ nonconst, (g i).totalDegree :=
        Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
      _ = (∏ i ∈ nonconst, g i).totalDegree := hdeg_nonconst.symm
      _ ≤ d := hdeg_prod
  refine ⟨c, m, fun j ↦ g (eqv j).1, hm_le, fun j ↦ hg (eqv j).1, ?_⟩
  rw [← hpart.2, Finset.prod_union hpart.1, mul_comm (∏ i ∈ nonconst, g i), hc]
  congr 1
  rw [← Finset.prod_coe_sort nonconst]
  exact (Equiv.prod_comp eqv (fun i : nonconst ↦ g i.1)).symm

/-- From `polyRank (d - 1) P ≤ r` (`2 ≤ d`) and `P.totalDegree ≤ d` over a field `F`, `P`
equals a polynomial combination `aeval Q G` of `m ≤ d * r` polynomials of degree `≤ d - 1`. -/
theorem exists_poly_comp_of_polyRank_le {n d r : ℕ} {F : Type*} [Field F]
    (hd : 2 ≤ d) {P : MvPolynomial (Fin n) F} (hdeg : P.totalDegree ≤ d)
    (hrk : polyRank (d - 1) P ≤ r) :
    ∃ (m : ℕ) (Q : Fin m → MvPolynomial (Fin n) F) (G : MvPolynomial (Fin m) F),
      m ≤ d * r ∧ (∀ j, (Q j).totalDegree ≤ d - 1) ∧ P = aeval Q G := by
  have hd1 : d - 1 ≠ 0 := by omega
  have hr : HasDegreeRankLe (d - 1) r P := by
    simpa [hd1] using polyRank_le_iff.mp hrk
  rcases hr with ⟨T, hT, hPsum⟩
  have hfac (i : Fin r) :
      ∃ (c : F) (m : ℕ) (f : Fin m → MvPolynomial (Fin n) F),
        m ≤ d ∧ (∀ j, (f j).totalDegree ≤ d - 1) ∧ T i = C c * ∏ j, f j :=
    hasPolyProductRank_eq_C_mul_prod_nonconst (hT i).1 ((hT i).2.trans hdeg)
  choose c m f hm hf hTeq using hfac
  let M := ∑ i : Fin r, m i
  let Q : Fin M → MvPolynomial (Fin n) F :=
    fun idx ↦ f (finSigmaFinEquiv.symm idx).1 (finSigmaFinEquiv.symm idx).2
  let G : MvPolynomial (Fin M) F :=
    ∑ i : Fin r, C (c i) * ∏ j : Fin (m i), X (finSigmaFinEquiv ⟨i, j⟩)
  refine ⟨M, Q, G, ?_, fun idx ↦ hf _ _, ?_⟩
  · calc
      M = ∑ i : Fin r, m i := rfl
      _ ≤ ∑ _i : Fin r, d := Finset.sum_le_sum fun i _ ↦ hm i
      _ = d * r := by simp [mul_comm]
  · rw [hPsum]
    simp only [G, map_sum, map_mul, aeval_C, algebraMap_eq, map_prod, aeval_X, Q]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hTeq i]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by rw [Equiv.symm_apply_apply]

/-- A full-alphabet (`S = Finset.univ`) affine polynomial with nonzero box-averaged Fourier bias
must be constant (`P.totalDegree = 0`). -/
theorem totalDegree_zero_of_univ_affine_bias {p n : ℕ} [Fact p.Prime] {s : ZMod p}
    (hs : s ≠ 0) {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (hbias : ε ≤ ‖polyBoxAvg Finset.univ s P‖) :
    P.totalDegree = 0 := by
  have hne1 (c : ZMod p) (hc : c ≠ 0) :
      (AddChar.mulShift (stdAddChar (N := p)) c) ≠ 1 := by
    intro heq
    have h1 := DFunLike.congr_fun heq 1
    simp only [AddChar.mulShift_apply, mul_one, one_apply] at h1
    exact injective_stdAddChar.ne hc
      (h1.trans (AddChar.map_zero_eq_one (stdAddChar (N := p))).symm)
  have hvars_empty : P.vars = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    have hfac := norm_polyBoxAvg_affine_eq (p := p) (S := Finset.univ) Finset.univ_nonempty s hP
    have hci : P.coeff (Finsupp.single i 1) ≠ 0 := by
      obtain ⟨m, hm, him⟩ := (mem_vars_iff_mem_support i).mp hi
      have hmi1 : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp him)
      have hm_deg1 : m.degree = 1 :=
        le_antisymm ((le_totalDegree hm).trans hP) (hmi1.trans (m.le_degree i))
      obtain ⟨k, rfl⟩ := (Set.ext_iff.mp Finsupp.range_single_one m).mpr hm_deg1
      have hik : i = k := by simpa using him
      subst hik
      exact mem_support_iff.mp hm
    have hcoeff0 : ∑ t ∈ (Finset.univ : Finset (ZMod p)),
        (stdAddChar (N := p) (s * P.coeff (Finsupp.single i 1) * t) : ℂ) = 0 := by
      have hsc_ne : s * P.coeff (Finsupp.single i 1) ≠ 0 := mul_ne_zero hs hci
      have hsum := AddChar.sum_eq_zero_of_ne_one (hne1 _ hsc_ne)
      simpa [AddChar.mulShift_apply, mul_comm] using hsum
    have hzero : ‖polyBoxAvg (Finset.univ : Finset (ZMod p)) s P‖ = 0 := by
      rw [hfac, Finset.prod_eq_zero hi]
      rw [hcoeff0, mul_zero, norm_zero]
    linarith
  exact Nat.eq_zero_of_le_zero <| Finset.sup_le fun m hm ↦ by
    by_cases hm0 : m = 0
    · simp [hm0]
    · obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hm0
      have hjvars : j ∈ P.vars := (mem_vars_iff_mem_support j).mpr ⟨m, hm, hj⟩
      rw [hvars_empty] at hjvars
      exact absurd hjvars (Finset.notMem_empty j)

/-- Conditional Green–Tao dichotomy rank bound (`cor:poly-rank-green-tao(1)`): on full alphabet
`S = Finset.univ` with `1 ≤ d < p`, an exact-degree threshold controls absolute rank `polyRank`. -/
theorem IsEquidistThreshold.polyRank_univ_le_max_one {p : ℕ} [Fact p.Prime] {d : ℕ}
    {H : ℝ → ℕ} (hH : IsEquidistThreshold (Finset.univ : Finset (ZMod p)) d H)
    (hd1 : 1 ≤ d) (hdp : d < p) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n)
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ d)
    {s : ZMod p} (hs : s ≠ 0) (hbias : ε ≤ ‖polyBoxAvg Finset.univ s P‖) :
    polyRank (d - 1) P ≤ boundedDegThreshold H ε := by
  have hrel := hH.relPolyRank_le_max_one hd1 hε hn hP hs hbias
  rwa [Finset.coe_univ, relPolyRank_univ_zmod_eq (d - 1) (hP.trans_lt hdp)] at hrel

/-- Conditional Green–Tao dichotomy functional form (`cor:poly-rank-green-tao(2)`): on full
alphabet `S = Finset.univ` with `1 ≤ d < p`, bias `ε ≤ ‖polyBoxAvg Finset.univ s P‖` forces
`P = aeval Q G` for `m ≤ d * boundedDegThreshold H ε` polynomials `Q j` of degree `≤ d - 1`. -/
theorem IsEquidistThreshold.exists_poly_comp_of_bias_univ {p : ℕ} [Fact p.Prime] {d : ℕ}
    {H : ℝ → ℕ} (hH : IsEquidistThreshold (Finset.univ : Finset (ZMod p)) d H)
    (hd1 : 1 ≤ d) (hdp : d < p) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n)
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ d)
    {s : ZMod p} (hs : s ≠ 0) (hbias : ε ≤ ‖polyBoxAvg Finset.univ s P‖) :
    ∃ (m : ℕ) (Q : Fin m → MvPolynomial (Fin n) (ZMod p)) (G : MvPolynomial (Fin m) (ZMod p)),
      m ≤ d * boundedDegThreshold H ε ∧ (∀ j, (Q j).totalDegree ≤ d - 1) ∧ P = aeval Q G := by
  by_cases hd2 : 2 ≤ d
  · have hrk := hH.polyRank_univ_le_max_one hd1 hdp hε hn hP hs hbias
    exact exists_poly_comp_of_polyRank_le hd2 hP hrk
  · have hd_eq : d = 1 := by omega
    subst hd_eq
    have hP0 := totalDegree_zero_of_univ_affine_bias hs hP hε hbias
    have hPc := totalDegree_eq_zero_iff_eq_C.mp hP0
    exact ⟨0, Fin.elim0, C (P.coeff 0), Nat.zero_le _, fun j ↦ j.elim0, by rw [hPc]; simp⟩

end Thresholds

section BaseCasesAndSharpness

/-- Unmarked base case under standard Lean axioms: every subsingleton alphabet `S` (`#S ≤ 1`) has
bounded-degree threshold `fun _ ↦ 1` for every degree `d`. -/
theorem isBoundedDegEquidistThreshold_const_one_of_subsingleton {p : ℕ} [NeZero p]
    {S : Finset (ZMod p)} (hS : (S : Set (ZMod p)).Subsingleton) (d : ℕ) :
    IsBoundedDegEquidistThreshold S d (fun _ ↦ 1) :=
  fun _ _ _ _ P _ _ _ _ ↦ relPolyRank_le_one_of_subsingleton hS P

/-- Unmarked base case under standard Lean axioms: every subsingleton alphabet `S` has
exact-degree threshold `fun _ ↦ 1` for every degree `d`. -/
theorem isEquidistThreshold_const_one_of_subsingleton {p : ℕ} [NeZero p]
    {S : Finset (ZMod p)} (hS : (S : Set (ZMod p)).Subsingleton) (d : ℕ) :
    IsEquidistThreshold S d (fun _ ↦ 1) :=
  (isBoundedDegEquidistThreshold_const_one_of_subsingleton hS d).isEquidistThreshold

/-- Unmarked base case (`d = 1`) under standard Lean axioms: `affineThreshold p` is a
bounded-degree threshold whenever `2 ≤ #S`. -/
theorem isBoundedDegEquidistThreshold_affineThreshold {p : ℕ} [Fact p.Prime]
    {S : Finset (ZMod p)} (hS : 2 ≤ #S) :
    IsBoundedDegEquidistThreshold S 1 (affineThreshold p) :=
  fun _ hε _ _ _ hP _ hs hbias ↦ relPolyRank_zero_affine_le_of_bias hS hs hP hε.1 hbias

/-- Unmarked base case (`d = 1`) under standard Lean axioms: `affineThreshold p` is an
exact-degree threshold whenever `2 ≤ #S`. -/
theorem isEquidistThreshold_affineThreshold {p : ℕ} [Fact p.Prime]
    {S : Finset (ZMod p)} (hS : 2 ≤ #S) :
    IsEquidistThreshold S 1 (affineThreshold p) :=
  (isBoundedDegEquidistThreshold_affineThreshold hS).isEquidistThreshold

/-- Unmarked base case (`d = 2`, `3 ≤ p`) under standard Lean axioms: `quadThreshold p` is a
bounded-degree threshold whenever `2 ≤ #S`. -/
theorem isBoundedDegEquidistThreshold_quadThreshold {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {S : Finset (ZMod p)} (hS : 2 ≤ #S) :
    IsBoundedDegEquidistThreshold S 2 (quadThreshold p) :=
  fun _ hε _ _ _ hP _ hs hbias ↦ relPolyRank_one_quad_le_of_bias hp hS hs hP hε.1 hbias

/-- Unmarked base case (`d = 2`, `3 ≤ p`) under standard Lean axioms: `quadThreshold p` is an
exact-degree threshold whenever `2 ≤ #S`. -/
theorem isEquidistThreshold_quadThreshold {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {S : Finset (ZMod p)} (hS : 2 ≤ #S) :
    IsEquidistThreshold S 2 (quadThreshold p) :=
  (isBoundedDegEquidistThreshold_quadThreshold hp hS).isEquidistThreshold

/-- Obstruction 1 (`prop:poly-rank-witnesses(1)`): on any singleton or empty alphabet (`#S ≤ 1`),
`relPolyRank (d - 1) S P ≤ 1` holds unconditionally for all `n` and `P`. -/
theorem singleton_alphabet_obstruction {p : ℕ} {S : Finset (ZMod p)} (hS : #S ≤ 1)
    (d n : ℕ) (P : MvPolynomial (Fin n) (ZMod p)) :
    relPolyRank (d - 1) (S : Set (ZMod p)) P ≤ 1 :=
  relPolyRank_le_one_of_subsingleton
    (Finset.card_le_one.mp hS : (S : Set (ZMod p)).Subsingleton) P

/-- Obstruction 2 (`prop:poly-rank-witnesses(2)`): for every odd prime `p ≥ 3` and `S = {0, 1}`,
`P_n = ∑ i : Fin n, (X i ^ 2 - X i)` achieves maximal Fourier bias `‖polyBoxAvg S s P_n‖ = 1`
for all `s ≠ 0` and has `relPolyRank 1 S P_n = 0`, whereas `(n + 1) / 2 ≤ polyRank 1 P_n`
(so no global `polyRank` bound can replace `relPolyRank`). -/
theorem vanishing_ideal_necessity_sum_sq_sub_X {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (n : ℕ) :
    let S : Finset (ZMod p) := {0, 1}
    let P : MvPolynomial (Fin n) (ZMod p) := ∑ i : Fin n, (X i ^ 2 - X i)
    (∀ s : ZMod p, s ≠ 0 → ‖polyBoxAvg S s P‖ = 1) ∧
      relPolyRank 1 (S : Set (ZMod p)) P = 0 ∧
      (n + 1) / 2 ≤ polyRank 1 P := by
  intro S P
  have hvan : VanishesOnPi (S : Set (ZMod p)) P := by
    refine VanishesOnPi.finsetSum Finset.univ _ fun i _ x hx ↦ ?_
    have hi := hx i
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hi
    rcases hi with h0 | h0 <;> simp [h0]
  have hS_ne : S.Nonempty := ⟨0, by simp [S]⟩
  have h2 : (2 : ZMod p) ≠ 0 := fun h0 ↦ by
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))
    omega
  refine ⟨fun s _ ↦ ?_, ?_, ceil_half_le_polyRank_one_sum_sq_sub_X (n := n) h2⟩
  · have havg : polyBoxAvg S s P = polyBoxAvg S s (0 : MvPolynomial (Fin n) (ZMod p)) :=
      polyBoxAvg_eq_of_eqOn s fun x hx ↦ by rw [hvan x hx, map_zero]
    have hzero_avg : polyBoxAvg S s (0 : MvPolynomial (Fin n) (ZMod p)) = 1 := by
      have hS_neC : (#S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS_ne.card_pos.ne'
      rw [polyBoxAvg_def]
      simp only [RingHom.map_zero, mul_zero, AddChar.map_zero_eq_one, Finset.sum_const,
        Fintype.card_piFinset_const, nsmul_eq_mul, mul_one, Nat.cast_pow]
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero n hS_neC)]
    rw [havg, hzero_avg, norm_one]
  · simpa [S, P] using relPolyRank_zero_of_vanishesOnPi (σ := Fin n) (R := ZMod p) hvan

/-- Obstruction 3a (`prop:poly-rank-witnesses(3)`): at zero frequency `s = 0`, every polynomial
on any nonempty alphabet has unit bias `‖polyBoxAvg S 0 P‖ = 1`. -/
theorem polyBoxAvg_zero_freq_eq_one {p n : ℕ} [NeZero p] {S : Finset (ZMod p)}
    (hS : S.Nonempty) (P : MvPolynomial (Fin n) (ZMod p)) :
    ‖polyBoxAvg S 0 P‖ = 1 := by
  rw [polyBoxAvg_zero_mul hS P, norm_one]

/-- Obstruction 3b (`prop:poly-rank-witnesses(3)` for `d = 1`): whenever `2 ≤ #S`, the linear
sum `∑ i : Fin n, X i` has `relPolyRank 0 S = n`. -/
theorem relPolyRank_zero_sum_X_eq {p n : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : 2 ≤ #S) :
    relPolyRank 0 (S : Set (ZMod p)) (∑ i : Fin n, (X i : MvPolynomial (Fin n) (ZMod p))) = n := by
  have hdeg : (∑ i : Fin n, (X i : MvPolynomial (Fin n) (ZMod p))).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun i _ ↦ (totalDegree_X i).le
  rw [relPolyRank_zero_affine_eq hS hdeg, polyRank_eq_card_support]
  have hsupp : (∑ i : Fin n, (X i : MvPolynomial (Fin n) (ZMod p))).support =
      Finset.univ.image fun i : Fin n ↦ Finsupp.single i 1 := by
    ext m
    simp only [mem_support_iff, coeff_sum, coeff_X, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hne
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      split_ifs at hi with him
      · exact ⟨i, him⟩
      · exact absurd rfl hi
    · rintro ⟨i, rfl⟩
      have h1 : (∑ j : Fin n, if Finsupp.single j 1 = Finsupp.single i 1 then (1 : ZMod p)
          else 0) = 1 := by
        rw [Finset.sum_eq_single i]
        · simp
        · exact fun j _ hji ↦
            ite_eq_right fun heq ↦ hji ((Finsupp.single_left_inj Nat.one_ne_zero).mp heq)
        · exact fun hi ↦ absurd (Finset.mem_univ i) hi
      rw [h1]; exact one_ne_zero
  rw [hsupp, Finset.card_image_of_injective _
    (fun _ _ h ↦ (Finsupp.single_left_inj Nat.one_ne_zero).mp h),
    Finset.card_univ, Fintype.card_fin]

private lemma coeff_single_add_single_eq_zero_of_vanishes {p n : ℕ} [Fact p.Prime]
    {S : Finset (ZMod p)} (hS : 2 ≤ #S) {P₀ : MvPolynomial (Fin n) (ZMod p)}
    (hdeg : P₀.totalDegree ≤ 2) (hvan : VanishesOnPi (S : Set (ZMod p)) P₀)
    {u v : Fin n} (huv : u ≠ v) :
    P₀.coeff (Finsupp.single u 1 + Finsupp.single v 1) = 0 := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #S)
  let x (cu cv : ZMod p) : Fin n → ZMod p :=
    fun i ↦ if i = u then cu else if i = v then cv else a
  have hxS (cu cv : ZMod p) (hcu : cu ∈ S) (hcv : cv ∈ S) (i : Fin n) :
      x cu cv i ∈ (S : Set (ZMod p)) := by dsimp only [x]; split_ifs <;> assumption
  have hall : P₀.coeff (Finsupp.single u 1 + Finsupp.single v 1) * (b - a) ^ 2 = 0 := by
    have h0 : eval (x b b) P₀ - eval (x b a) P₀ - eval (x a b) P₀ + eval (x a a) P₀ = 0 := by
      rw [hvan _ (hxS b b hb hb), hvan _ (hxS b a hb ha), hvan _ (hxS a b ha hb),
        hvan _ (hxS a a ha ha)]; ring
    rw [← h0]; simp only [eval_eq]
    have hterm (m : Fin n →₀ ℕ) (hm : m ∈ P₀.support) :
        P₀.coeff m *
          ((∏ i ∈ m.support, x b b i ^ m i) - (∏ i ∈ m.support, x b a i ^ m i) -
            (∏ i ∈ m.support, x a b i ^ m i) + (∏ i ∈ m.support, x a a i ^ m i)) =
          if m = Finsupp.single u 1 + Finsupp.single v 1 then
            P₀.coeff m * (b - a) ^ 2 else 0 := by
      by_cases hmeq : m = Finsupp.single u 1 + Finsupp.single v 1
      · subst hmeq
        rw [ite_eq_left rfl]
        have hsupp : (Finsupp.single u 1 + Finsupp.single v 1 : Fin n →₀ ℕ).support = {u, v} := by
          ext i
          simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
            Finset.mem_insert, Finset.mem_singleton]
          by_cases hiu : i = u <;> by_cases hiv : i = v
          · subst hiu; exact absurd hiv huv
          · subst hiu; simp [huv]
          · subst hiv; simp [huv, huv.symm]
          · simp [hiu, hiv, Ne.symm hiu, Ne.symm hiv]
        have heval (cu cv : ZMod p) :
            (∏ i ∈ ({u, v} : Finset (Fin n)), x cu cv i ^
              ((Finsupp.single u 1 + Finsupp.single v 1 : Fin n →₀ ℕ) i)) = cu * cv := by
          rw [Finset.prod_pair huv]
          simp [x, Finsupp.add_apply, huv.symm]
        rw [hsupp, heval b b, heval b a, heval a b, heval a a]
        ring
      · rw [ite_eq_right hmeq]
        have hdegm : m.degree ≤ 2 := (le_totalDegree hm).trans hdeg
        have hdrop : m u = 0 ∨ m v = 0 := by
          by_contra hboth
          push Not at hboth
          have hu1 : 1 ≤ m u := Nat.pos_of_ne_zero hboth.1
          have hv1 : 1 ≤ m v := Nat.pos_of_ne_zero hboth.2
          have hsum_uv : m u + m v ≤ m.degree := by
            have h1 : u ∈ m.support := Finsupp.mem_support_iff.mpr hboth.1
            have h2 : v ∈ m.support := Finsupp.mem_support_iff.mpr hboth.2
            have hsub : ({u, v} : Finset (Fin n)) ⊆ m.support := fun z hz ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption
            have hs := (Finset.sum_le_sum_of_subset (f := fun i ↦ m i) hsub).trans
              (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
            rw [Finset.sum_pair huv, ← Finsupp.degree_eq_sum] at hs
            exact hs
          have hmu1 : m u = 1 := by omega
          have hmv1 : m v = 1 := by omega
          have hdeg2 : m.degree = 2 := by omega
          apply hmeq
          ext i
          by_cases hiu : i = u
          · subst hiu; simp [huv, hmu1]
          · by_cases hiv : i = v
            · subst hiv; simp [Ne.symm huv, hmv1]
            · have hi0 : m i = 0 := by
                by_contra hne0
                have h3 : m u + m v + m i ≤ m.degree := by
                  have hsub : ({u, v, i} : Finset (Fin n)) ⊆ m.support := fun z hz ↦ by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl | rfl
                    · exact Finsupp.mem_support_iff.mpr hboth.1
                    · exact Finsupp.mem_support_iff.mpr hboth.2
                    · exact Finsupp.mem_support_iff.mpr hne0
                  have hvi : v ≠ i := Ne.symm hiv
                  have hui : u ≠ i := Ne.symm hiu
                  have hpair : ({u, v, i} : Finset (Fin n)).sum m = m u + m v + m i := by
                    rw [Finset.sum_insert (by simp [huv, hui]), Finset.sum_insert (by simp [hvi]),
                      Finset.sum_singleton]
                    ring
                  have hs := (Finset.sum_le_sum_of_subset (f := fun z ↦ m z) hsub).trans
                    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
                  rw [hpair, ← Finsupp.degree_eq_sum] at hs
                  exact hs
                omega
              simp [hiu, hiv, hi0]
        rcases hdrop with hu0 | hv0
        · have heq1 : (∏ i ∈ m.support, x b b i ^ m i) = ∏ i ∈ m.support, x a b i ^ m i :=
            Finset.prod_congr rfl fun i _ ↦ by
              by_cases hiu : i = u
              · subst hiu; simp [hu0]
              · simp [x, hiu]
          have heq2 : (∏ i ∈ m.support, x b a i ^ m i) = ∏ i ∈ m.support, x a a i ^ m i :=
            Finset.prod_congr rfl fun i _ ↦ by
              by_cases hiu : i = u
              · subst hiu; simp [hu0]
              · simp [x, hiu]
          rw [heq1, heq2]
          ring
        · have heq1 : (∏ i ∈ m.support, x b b i ^ m i) = ∏ i ∈ m.support, x b a i ^ m i :=
            Finset.prod_congr rfl fun i _ ↦ by
              by_cases hiv : i = v
              · subst hiv; simp [hv0]
              · simp [x, hiv]
          have heq2 : (∏ i ∈ m.support, x a b i ^ m i) = ∏ i ∈ m.support, x a a i ^ m i :=
            Finset.prod_congr rfl fun i _ ↦ by
              by_cases hiv : i = v
              · subst hiv; simp [hv0]
              · simp [x, hiv]
          rw [heq1, heq2]
          ring
    calc
      P₀.coeff (Finsupp.single u 1 + Finsupp.single v 1) * (b - a) ^ 2 =
          ∑ m ∈ P₀.support,
            if m = Finsupp.single u 1 + Finsupp.single v 1 then P₀.coeff m * (b - a) ^ 2
            else 0 := by
        by_cases hmem : Finsupp.single u 1 + Finsupp.single v 1 ∈ P₀.support
        · rw [Finset.sum_eq_single (Finsupp.single u 1 + Finsupp.single v 1)]
          · simp
          · intro m _ hm; rw [ite_eq_right hm]
          · intro hnot; exact absurd hmem hnot
        · rw [notMem_support_iff.mp hmem, zero_mul, Finset.sum_eq_zero]
          intro m hm
          rw [ite_eq_right (fun (h : m = Finsupp.single u 1 + Finsupp.single v 1) ↦ hmem (h ▸ hm))]
      _ = ∑ m ∈ P₀.support, P₀.coeff m *
            ((∏ i ∈ m.support, x b b i ^ m i) - (∏ i ∈ m.support, x b a i ^ m i) -
              (∏ i ∈ m.support, x a b i ^ m i) + (∏ i ∈ m.support, x a a i ^ m i)) :=
        (Finset.sum_congr rfl fun m hm ↦ hterm m hm).symm
      _ = _ := by
        simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hba2 : (b - a) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hab.symm)
  exact (mul_eq_zero.mp hall).resolve_right hba2

private lemma prod_totalDegree_le_two_cases_aux {σ F : Type*} [Field F] :
    ∀ (m : ℕ) (f : Fin m → MvPolynomial σ F),
      (∀ i, (f i).totalDegree ≤ 1) → (∏ i, f i).totalDegree ≤ 2 →
      (∏ i, f i).totalDegree ≤ 1 ∨
        ∃ g₁ g₂ : MvPolynomial σ F, g₁.totalDegree ≤ 1 ∧ g₂.totalDegree ≤ 1 ∧
          ∏ i, f i = g₁ * g₂
  | 0, _, _, _ => Or.inl (by simp)
  | m + 1, f, hf, hdeg => by
    rw [Fin.prod_univ_succ] at hdeg ⊢
    by_cases hf0 : f 0 = 0
    · left; simp [hf0]
    by_cases hP' : (∏ i : Fin m, f i.succ) = 0
    · left; simp [hP']
    have hmul := totalDegree_mul_of_isDomain hf0 hP'
    by_cases hle1 : (∏ i : Fin m, f i.succ).totalDegree ≤ 1
    · exact Or.inr ⟨f 0, ∏ i : Fin m, f i.succ, hf 0, hle1, rfl⟩
    have hf0_zero : (f 0).totalDegree = 0 := by omega
    rcases prod_totalDegree_le_two_cases_aux m (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
        (by omega) with hle1' | ⟨g₁, g₂, hg₁, hg₂, heq⟩
    · exact absurd hle1' hle1
    · refine Or.inr ⟨C ((f 0).coeff 0) * g₁, g₂,
        (totalDegree_mul _ _).trans (by simpa using hg₁), hg₂, ?_⟩
      rw [← totalDegree_eq_zero_iff_eq_C.mp hf0_zero, heq, mul_assoc]

private lemma eq_C_add_sum_X_of_totalDegree_le_one_aux {n : ℕ} {R : Type*} [CommSemiring R]
    {g : MvPolynomial (Fin n) R} (hg : g.totalDegree ≤ 1) :
    g = C (g.coeff 0) + ∑ i : Fin n, C (g.coeff (Finsupp.single i 1)) * X i := by
  ext d
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, coeff_sum, coeff_C_mul,
    coeff_X]
  by_cases hd0 : d = 0
  · subst hd0
    have hne (i : Fin n) : Finsupp.single i 1 ≠ (0 : Fin n →₀ ℕ) :=
      fun h ↦ Nat.one_ne_zero (by simpa using congrArg (fun f ↦ f i) h)
    simp [hne]
  · simp only [ite_eq_right (Ne.symm hd0), zero_add]
    by_cases hdeg1 : d.degree = 1
    · obtain ⟨i, rfl⟩ := (Set.ext_iff.mp Finsupp.range_single_one d).mpr hdeg1
      simp [Finsupp.single_left_inj Nat.one_ne_zero]
    · have hpos : 0 < d.degree := Nat.pos_of_ne_zero fun h ↦ hd0 (by
        ext i; exact Nat.eq_zero_of_le_zero ((d.le_degree i).trans_eq h))
      rw [coeff_eq_zero_of_totalDegree_lt (show g.totalDegree < ∑ i ∈ d.support, d i by
        change g.totalDegree < d.degree; omega)]
      exact (Finset.sum_eq_zero fun i _ ↦ by
        simp [show Finsupp.single i 1 ≠ d from fun h ↦ hdeg1 (by rw [← h]; simp)]).symm

private lemma homogeneousComponent_two_eval_prod {n : ℕ} {F : Type*} [Field F]
    {Q : MvPolynomial (Fin n) F} (hQ : HasPolyProductRank 1 Q) (hdeg : Q.totalDegree ≤ 2) :
    ∃ u v : Fin n → F, ∀ x : Fin n → F,
      eval x (homogeneousComponent 2 Q) = (∑ i, u i * x i) * (∑ i, v i * x i) := by
  rcases hQ with ⟨m, f, hf, rfl⟩
  rcases prod_totalDegree_le_two_cases_aux m f hf hdeg with hle1 | ⟨g₁, g₂, hg₁, hg₂, heq⟩
  · exact ⟨0, 0, fun x ↦ by simp [homogeneousComponent_eq_zero 2 (∏ i, f i) (by omega)]⟩
  let L (g : MvPolynomial (Fin n) F) := ∑ i : Fin n, C (g.coeff (Finsupp.single i 1)) * X i
  have hL (g : MvPolynomial (Fin n) F) : (L g).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_C_mul_X _ _
  have hc2 : homogeneousComponent 2 (∏ i, f i) = L g₁ * L g₂ := by
    rw [heq]
    nth_rw 1 [eq_C_add_sum_X_of_totalDegree_le_one_aux hg₁,
      eq_C_add_sum_X_of_totalDegree_le_one_aux hg₂]
    have hsplit : (C (g₁.coeff 0) + L g₁) * (C (g₂.coeff 0) + L g₂) =
        C (g₁.coeff 0 * g₂.coeff 0) + (C (g₁.coeff 0) * L g₂ + C (g₂.coeff 0) * L g₁) +
          L g₁ * L g₂ := by simp only [map_mul]; ring
    rw [hsplit, map_add, map_add,
      homogeneousComponent_of_mem (isHomogeneous_C (Fin n) _),
      homogeneousComponent_of_mem (((hL g₂).C_mul _).add ((hL g₁).C_mul _)),
      homogeneousComponent_eq_self ((hL g₁).mul (hL g₂))]
    simp
  refine ⟨fun i ↦ g₁.coeff (Finsupp.single i 1), fun i ↦ g₂.coeff (Finsupp.single i 1), fun x ↦ ?_⟩
  rw [hc2]; simp [L]

/-- Obstruction 3c (`prop:poly-rank-witnesses(3)` for `d = 2`): whenever `2 ≤ #S` over `ZMod p`,
the paired square-free quadratic form `∑ j : Fin m, X ⟨2 * j, _⟩ * X ⟨2 * j + 1, _⟩` has
`relPolyRank 1 S ≥ (m + 1) / 2`. -/
theorem relPolyRank_one_paired_sq_free_ge {p m : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : 2 ≤ #S) :
    (m + 1) / 2 ≤ relPolyRank 1 (S : Set (ZMod p))
      (∑ j : Fin m, (X ⟨2 * j, by omega⟩ * X ⟨2 * j + 1, by omega⟩ :
        MvPolynomial (Fin (2 * m)) (ZMod p))) := by
  let Qm : MvPolynomial (Fin (2 * m)) (ZMod p) :=
    ∑ j : Fin m, X ⟨2 * j, by omega⟩ * X ⟨2 * j + 1, by omega⟩
  have hQm_deg : Qm.totalDegree ≤ 2 := totalDegree_finsetSum_le fun j _ ↦
    (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_X _).le (totalDegree_X _).le)
  have hQm_hom : Qm.IsHomogeneous 2 := IsHomogeneous.sum _ _ _ fun j _ ↦ by
    simpa only [show (2 : ℕ) = 1 + 1 from rfl] using
      (isHomogeneous_X (ZMod p) _).mul (isHomogeneous_X (ZMod p) _)
  obtain ⟨P₀, hP₀deg, hP₀van, hP₀rk⟩ := hasRelPolyRankLe_relPolyRank 1 (S : Set (ZMod p)) Qm
  let k := relPolyRank 1 (S : Set (ZMod p)) Qm
  have hk_deg : HasDegreeRankLe 1 k (Qm - P₀) := by
    simpa [hasPolyRankLe_of_ne_zero one_ne_zero] using hP₀rk
  rcases hk_deg with ⟨T, hT, hsum⟩
  have hdiff_deg : (Qm - P₀).totalDegree ≤ 2 := (totalDegree_sub _ _).trans (max_le hQm_deg
    (hP₀deg.trans hQm_deg))
  choose u v huv using fun r : Fin k ↦
    homogeneousComponent_two_eval_prod (hT r).1 ((hT r).2.trans hdiff_deg)
  have hhc : homogeneousComponent 2 (Qm - P₀) =
      Qm - ∑ i : Fin (2 * m), C (P₀.coeff (Finsupp.single i 2)) * X i ^ 2 := by
    rw [map_sub, homogeneousComponent_eq_self hQm_hom]
    congr 1
    ext d
    rw [coeff_homogeneousComponent, coeff_sum]
    by_cases hdeg2 : d.degree = 2
    · rw [ite_eq_left hdeg2]
      by_cases hsq : ∃ i : Fin (2 * m), d = Finsupp.single i 2
      · obtain ⟨i₀, rfl⟩ := hsq
        rw [Finset.sum_eq_single i₀]
        · simp [X_pow_eq_monomial, coeff_C_mul]
        · intro j _ hji
          simp only [X_pow_eq_monomial, coeff_C_mul, coeff_monomial]
          rw [ite_eq_right fun heq ↦
            hji ((Finsupp.single_left_inj (by decide : (2 : ℕ) ≠ 0)).mp heq), mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i₀) hi
      · have hzero : P₀.coeff d = 0 := by
          by_cases heq_single :
              ∃ a b : Fin (2 * m), a ≠ b ∧ d = Finsupp.single a 1 + Finsupp.single b 1
          · obtain ⟨a, b, hab, rfl⟩ := heq_single
            exact coeff_single_add_single_eq_zero_of_vanishes hS (hP₀deg.trans hQm_deg) hP₀van hab
          · exfalso
            rcases Finset.eq_empty_or_nonempty d.support with hemp | ⟨a, ha⟩
            · have : d = 0 := Finsupp.support_eq_empty.mp hemp
              simp [this] at hdeg2
            · have ha_pos : 1 ≤ d a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha)
              have ha_le : d a ≤ 2 := (d.le_degree a).trans_eq hdeg2
              rcases eq_or_lt_of_le ha_le with ha2 | ha1
              · apply hsq ⟨a, ?_⟩
                ext i
                by_cases hia : i = a
                · subst hia; simp [ha2]
                · have hi0 : d i = 0 := by
                    by_contra hne0
                    have hsub : ({a, i} : Finset (Fin (2 * m))) ⊆ d.support := fun z hz ↦ by
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                      rcases hz with rfl | rfl
                      · exact ha
                      · exact Finsupp.mem_support_iff.mpr hne0
                    have hsum_ai := (Finset.sum_le_sum_of_subset (f := fun z ↦ d z) hsub).trans
                      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
                    rw [Finset.sum_pair (Ne.symm hia), ← Finsupp.degree_eq_sum] at hsum_ai
                    have := Nat.pos_of_ne_zero hne0
                    omega
                  simp [hia, hi0]
              · have ha_eq1 : d a = 1 := by omega
                have hsum_d : ∑ i ∈ d.support, d i = 2 := by
                  calc
                    ∑ i ∈ d.support, d i = ∑ i : Fin (2 * m), d i :=
                      Finset.sum_subset (Finset.subset_univ d.support) fun i _ hi ↦
                        Finsupp.notMem_support_iff.mp hi
                    _ = d.degree := (Finsupp.degree_eq_sum (f := d)).symm
                    _ = 2 := hdeg2
                have herase_sum : ∑ i ∈ d.support.erase a, d i = 1 := by
                  have hadd := Finset.add_sum_erase d.support d ha
                  omega
                have herase_ne : (d.support.erase a).Nonempty := by
                  by_contra hemp
                  rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at herase_sum
                  omega
                obtain ⟨b, hb⟩ := herase_ne
                have hba : b ≠ a := (Finset.mem_erase.mp hb).1
                have hbd_mem : b ∈ d.support := (Finset.mem_erase.mp hb).2
                have hb_pos : 1 ≤ d b := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hbd_mem)
                have hsum_ab : d a + d b ≤ 2 := by
                  have hsub : ({a, b} : Finset (Fin (2 * m))) ⊆ d.support := fun z hz ↦ by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl <;> assumption
                  have hs := (Finset.sum_le_sum_of_subset (f := fun z ↦ d z) hsub).trans_eq hsum_d
                  rwa [Finset.sum_pair (Ne.symm hba)] at hs
                have hdb : d b = 1 := by omega
                apply heq_single ⟨a, b, hba.symm, ?_⟩
                ext i
                by_cases hia : i = a
                · subst hia; simp [hba.symm, ha_eq1]
                · by_cases hib : i = b
                  · subst hib; simp [hba, hdb]
                  · have hi0 : d i = 0 := by
                      by_contra hne0
                      have hsub : ({a, b, i} : Finset (Fin (2 * m))) ⊆ d.support := fun z hz ↦ by
                        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                        rcases hz with rfl | rfl | rfl
                        · exact ha
                        · exact hbd_mem
                        · exact Finsupp.mem_support_iff.mpr hne0
                      have hpair : ({a, b, i} : Finset (Fin (2 * m))).sum d = d a + d b + d i := by
                        rw [Finset.sum_insert (by simp [hba.symm, Ne.symm hia]),
                          Finset.sum_insert (by simp [Ne.symm hib]), Finset.sum_singleton]
                        ring
                      have hsum_le := (Finset.sum_le_sum_of_subset (f := fun z ↦ d z) hsub).trans_eq
                        hsum_d
                      rw [hpair] at hsum_le
                      have := Nat.pos_of_ne_zero hne0
                      omega
                    simp [hia, hib, hi0]
        rw [hzero]
        refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
        simp only [X_pow_eq_monomial, coeff_C_mul, coeff_monomial]
        rw [ite_eq_right fun heq ↦ hsq ⟨j, heq.symm⟩, mul_zero]
    · rw [ite_eq_right hdeg2]
      refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
      simp only [X_pow_eq_monomial, coeff_C_mul, coeff_monomial]
      rw [ite_eq_right fun heq ↦ hdeg2 (by rw [← heq]; simp), mul_zero]
  let c : Fin (2 * m) → ZMod p := fun i ↦ P₀.coeff (Finsupp.single i 2)
  have hpol (x y : Fin (2 * m) → ZMod p) :
      (eval (x + y) Qm - eval x Qm - eval y Qm) -
        ∑ i : Fin (2 * m), c i * (2 * x i * y i) =
      ∑ r : Fin k, ((∑ i, u r i * x i) * (∑ i, v r i * y i) +
        (∑ i, u r i * y i) * (∑ i, v r i * x i)) := by
    have heval (z : Fin (2 * m) → ZMod p) :
        eval z Qm - ∑ i : Fin (2 * m), c i * z i ^ 2 =
          ∑ r : Fin k, (∑ i, u r i * z i) * (∑ i, v r i * z i) := by
      have hc1 : eval z (homogeneousComponent 2 (Qm - P₀)) =
          eval z Qm - ∑ i : Fin (2 * m), c i * z i ^ 2 := by
        rw [hhc, map_sub, map_sum]
        simp [c]
      have hc2 : eval z (homogeneousComponent 2 (Qm - P₀)) =
          ∑ r : Fin k, (∑ i, u r i * z i) * (∑ i, v r i * z i) := by
        nth_rw 1 [hsum, map_sum, map_sum]
        exact Finset.sum_congr rfl fun r _ ↦ huv r z
      exact hc1.symm.trans hc2
    have hdiff := congrArg₂ (· - ·) (congrArg₂ (· - ·) (heval (x + y)) (heval x)) (heval y)
    have hlhs :
        eval (x + y) Qm - ∑ i : Fin (2 * m), c i * (x + y) i ^ 2 -
            (eval x Qm - ∑ i : Fin (2 * m), c i * x i ^ 2) -
            (eval y Qm - ∑ i : Fin (2 * m), c i * y i ^ 2) =
          (eval (x + y) Qm - eval x Qm - eval y Qm) -
            ∑ i : Fin (2 * m), c i * (2 * x i * y i) := by
      have hsum_c :
          ∑ i : Fin (2 * m), c i * (x + y) i ^ 2 -
              ∑ i : Fin (2 * m), c i * x i ^ 2 -
              ∑ i : Fin (2 * m), c i * y i ^ 2 =
            ∑ i : Fin (2 * m), c i * (2 * x i * y i) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Pi.add_apply]
        ring
      rw [← hsum_c]
      ring
    have hrhs :
        (∑ r : Fin k, (∑ i, u r i * (x + y) i) * (∑ i, v r i * (x + y) i)) -
            (∑ r : Fin k, (∑ i, u r i * x i) * (∑ i, v r i * x i)) -
            (∑ r : Fin k, (∑ i, u r i * y i) * (∑ i, v r i * y i)) =
          ∑ r : Fin k, ((∑ i, u r i * x i) * (∑ i, v r i * y i) +
            (∑ i, u r i * y i) * (∑ i, v r i * x i)) := by
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring
    exact hlhs.symm.trans (hdiff.trans hrhs)
  let extEven (w : Fin m → ZMod p) : Fin (2 * m) → ZMod p :=
    fun i ↦ if i.1 % 2 = 0 then w ⟨i.1 / 2, by omega⟩ else 0
  let Φ : (Fin m → ZMod p) →ₗ[ZMod p] (Fin k → ZMod p × ZMod p) :=
    { toFun := fun w r ↦ (∑ i, u r i * extEven w i, ∑ i, v r i * extEven w i)
      map_add' := fun w₁ w₂ ↦ by
        have hev : extEven (w₁ + w₂) = extEven w₁ + extEven w₂ := by
          ext i; by_cases hmod : i.1 % 2 = 0 <;> simp [extEven, hmod]
        ext r <;> simp [hev, mul_add, Finset.sum_add_distrib]
      map_smul' := fun α w ↦ by
        have hev : extEven (α • w) = α • extEven w := by
          ext i; by_cases hmod : i.1 % 2 = 0 <;> simp [extEven, hmod]
        ext r <;> simp [hev, mul_left_comm, Finset.mul_sum] }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hxu (r : Fin k) : ∑ i, u r i * extEven w i = 0 := congrArg (fun f ↦ (f r).1) hw
    have hxv (r : Fin k) : ∑ i, v r i * extEven w i = 0 := congrArg (fun f ↦ (f r).2) hw
    ext j
    let y : Fin (2 * m) → ZMod p := Pi.single ⟨2 * j.1 + 1, by omega⟩ 1
    have hp_pol := hpol (extEven w) y
    have hRHS0 : ∑ r : Fin k, ((∑ i, u r i * extEven w i) * (∑ i, v r i * y i) +
        (∑ i, u r i * y i) * (∑ i, v r i * extEven w i)) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by rw [hxu r, hxv r]; ring
    have hdiag0 : ∑ i : Fin (2 * m), c i * (2 * extEven w i * y i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        by_cases hmod : i.1 % 2 = 0
        · have hy0 : y i = 0 := Pi.single_eq_of_ne (fun heq ↦ by
            have hval := congrArg Fin.val heq; dsimp at hval; omega) _
          rw [hy0, mul_zero, mul_zero]
        · have hx0 : extEven w i = 0 := by simp [extEven, hmod]
          rw [hx0, mul_zero, zero_mul, mul_zero]
    have hQdiff : eval (extEven w + y) Qm - eval (extEven w) Qm - eval y Qm = w j := by
      simp only [Qm, eval_sum, eval_mul, eval_X, Pi.add_apply, ← Finset.sum_sub_distrib]
      have hterm (j' : Fin m) :
          (extEven w ⟨2 * j'.1, by omega⟩ + y ⟨2 * j'.1, by omega⟩) *
              (extEven w ⟨2 * j'.1 + 1, by omega⟩ + y ⟨2 * j'.1 + 1, by omega⟩) -
            extEven w ⟨2 * j'.1, by omega⟩ * extEven w ⟨2 * j'.1 + 1, by omega⟩ -
            y ⟨2 * j'.1, by omega⟩ * y ⟨2 * j'.1 + 1, by omega⟩ =
          if j' = j then w j else 0 := by
        have h_even_y : y ⟨2 * j'.1, by omega⟩ = 0 :=
          Pi.single_eq_of_ne (fun h ↦ by have h' := congrArg Fin.val h; dsimp at h'; omega) _
        have h_odd_x : extEven w ⟨2 * j'.1 + 1, by omega⟩ = 0 := by
          dsimp only [extEven]; rw [ite_eq_right (by omega)]
        have h_even_x : extEven w ⟨2 * j'.1, by omega⟩ = w j' := by
          dsimp only [extEven]; rw [ite_eq_left (by omega)]
          exact congrArg w (Fin.ext (by dsimp; omega))
        have h_odd_y : y ⟨2 * j'.1 + 1, by omega⟩ = if j' = j then 1 else 0 := by
          dsimp only [y]
          by_cases hjj : j' = j
          · subst hjj; rw [ite_eq_left rfl, Pi.single_eq_same]
          · rw [ite_eq_right hjj, Pi.single_eq_of_ne]
            exact fun h ↦ by
              have h' := congrArg Fin.val h; dsimp at h'; exact hjj (Fin.ext (by omega))
        rw [h_even_y, h_odd_x, h_even_x, h_odd_y]
        split_ifs with hjj
        · subst hjj; ring
        · ring
      simp_rw [hterm]; simp
    rw [hQdiff, hdiag0, sub_zero, hRHS0] at hp_pol; exact hp_pol
  have hfin : m ≤ 2 * k := by
    simpa [Module.finrank_fin_fun, Module.finrank_pi_fintype, Module.finrank_prod,
      Module.finrank_self, mul_comm] using LinearMap.finrank_le_finrank_of_injective hinj
  change (m + 1) / 2 ≤ k; omega

private lemma exists_fin_tuple_of_finsupp_degree_le {n e : ℕ} (m : Fin n →₀ ℕ)
    (hm : m.degree ≤ e) :
    ∃ t : Fin e → Option (Fin n),
      m = ∑ k : Fin e, match t k with | none => 0 | some i => Finsupp.single i 1 := by
  induction e generalizing m with
  | zero =>
    have hm0 : m = 0 := by
      ext i; exact Nat.eq_zero_of_le_zero ((m.le_degree i).trans (by simpa using hm))
    exact ⟨Fin.elim0, by simp [hm0]⟩
  | succ e ih =>
    by_cases hm0 : m = 0
    · exact ⟨fun _ ↦ none, by simp [hm0]⟩
    · obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hm0
      have hi₀_pos : 1 ≤ m i₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀)
      let m' := m - Finsupp.single i₀ 1
      have hm_eq : m = Finsupp.single i₀ 1 + m' := by
        ext j
        by_cases hji : j = i₀
        · subst hji; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        · simp [m', hji]
      have hm'_deg : m'.degree ≤ e := by
        have hdeg_add : m.degree = (Finsupp.single i₀ 1).degree + m'.degree := by
          rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by
            simpa using congrArg (fun f : Fin n →₀ ℕ ↦ f j) hm_eq
        have h1 : (Finsupp.single i₀ 1).degree = 1 := by simp [Finsupp.degree_eq_sum]
        omega
      obtain ⟨t', ht'⟩ := ih m' hm'_deg
      refine ⟨Fin.cons (some i₀) t', ?_⟩
      rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]; rw [← ht', hm_eq]

/-- Obstruction 3d (`prop:poly-rank-witnesses(3)` for general `1 ≤ d < p`): whenever `2 ≤ #S`,
for every `k : ℕ` there exist `n ≥ 1` and `P` of exact total degree `d` with
`k < relPolyRank (d - 1) S P` (confirming necessity of `s ≠ 0` and unboundedness of `polyRank`). -/
theorem exists_high_relPolyRank_exact_degree {p d : ℕ} [Fact p.Prime] (hd1 : 1 ≤ d)
    (hdp : d < p) {S : Finset (ZMod p)} (hS : 2 ≤ #S) (k : ℕ) :
    ∃ (n : ℕ) (P : MvPolynomial (Fin n) (ZMod p)),
      1 ≤ n ∧ P.totalDegree = d ∧ k < relPolyRank (d - 1) (S : Set (ZMod p)) P := by
  by_cases hd_eq : d = 1
  · subst hd_eq
    refine ⟨k + 1, ∑ i : Fin (k + 1), X i, by omega, ?_, ?_⟩
    · have hle : (∑ i : Fin (k + 1),
          (X i : MvPolynomial (Fin (k + 1)) (ZMod p))).totalDegree ≤ 1 :=
        totalDegree_finsetSum_le fun i _ ↦ (totalDegree_X i).le
      have hcoeff : (∑ i : Fin (k + 1),
          (X i : MvPolynomial (Fin (k + 1)) (ZMod p))).coeff (Finsupp.single 0 1) = 1 := by
        rw [coeff_sum, Finset.sum_eq_single 0]
        · simp [coeff_X]
        · exact fun j _ hj ↦ by simp [coeff_X, Finsupp.single_left_inj Nat.one_ne_zero, hj]
        · exact fun h ↦ absurd (Finset.mem_univ 0) h
      have hge := le_totalDegree (mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero))
      rw [Finsupp.sum_single_index rfl] at hge; omega
    · rw [Nat.sub_self, relPolyRank_zero_sum_X_eq hS]; omega
  have hd2 : 2 ≤ d := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #S)
  let N0 := Nat.factorial d * (k + 1 + k * d * 2 ^ (d - 1))
  let m := max (d + 1) N0
  let n := d + m
  have hn_pos : 1 ≤ n := by omega
  have hdn : d ≤ n := by omega
  let Mon := Fin (d - 1) → Option (Fin n)
  let monToFinsupp : Mon → (Fin n →₀ ℕ) :=
    fun t ↦ ∑ i : Fin (d - 1), match t i with | none => 0 | some j => Finsupp.single j 1
  let SmallDeg := { g : MvPolynomial (Fin n) (ZMod p) // g.totalDegree ≤ d - 1 }
  let encodeSmall : SmallDeg → (Mon → ZMod p) := fun g t ↦ g.1.coeff (monToFinsupp t)
  have hencode_inj : Function.Injective encodeSmall := by
    rintro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ heq
    ext e
    by_cases he : e.degree ≤ d - 1
    · obtain ⟨t, ht⟩ := exists_fin_tuple_of_finsupp_degree_le e he
      have ht' : monToFinsupp t = e := ht.symm
      rw [← ht']
      exact congr_fun heq t
    · have h1 : g₁.totalDegree < e.degree := by omega
      have h2 : g₂.totalDegree < e.degree := by omega
      rw [coeff_eq_zero_of_totalDegree_lt h1, coeff_eq_zero_of_totalDegree_lt h2]
  let : Fintype SmallDeg := Fintype.ofInjective encodeSmall hencode_inj
  let LowRank := { Q : MvPolynomial (Fin n) (ZMod p) //
    Q.totalDegree ≤ d ∧ HasPolyRankLe (d - 1) k Q }
  let Param := (Fin k → ZMod p) × (Fin k → Fin d → SmallDeg)
  let decode : Param → MvPolynomial (Fin n) (ZMod p) :=
    fun ⟨c, f⟩ ↦ ∑ r : Fin k, C (c r) * ∏ j : Fin d, (f r j).1
  have hsurj : ∀ Q ∈ (Set.univ : Set LowRank), ∃ p_in : Param, decode p_in = Q.1 := by
    rintro ⟨Q, hQdeg, hQrk⟩ _
    have hQrk' : HasDegreeRankLe (d - 1) k Q := by
      simpa [hasPolyRankLe_of_ne_zero (by omega : d - 1 ≠ 0)] using hQrk
    rcases hQrk' with ⟨T, hT, hQsum⟩
    have hTfac (r : Fin k) :
        ∃ (c : ZMod p) (f : Fin d → SmallDeg), T r = C c * ∏ j : Fin d, (f j).1 := by
      obtain ⟨c, l, g, hl, hg, hTeq⟩ :=
        hasPolyProductRank_eq_C_mul_prod_nonconst (hT r).1 ((hT r).2.trans hQdeg)
      let f : Fin d → SmallDeg := fun j ↦
        if hjd : j.1 < l then ⟨g ⟨j.1, hjd⟩, hg ⟨j.1, hjd⟩⟩
        else ⟨1, by simp⟩
      refine ⟨c, f, ?_⟩
      rw [hTeq]
      congr 1
      have hsub : (Finset.univ.filter (fun i : Fin d ↦ i.1 < l)).prod (fun i ↦ (f i).1) =
          ∏ i : Fin d, (f i).1 := by
        refine Finset.prod_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
        have hni : ¬ i.1 < l := fun hlt ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
        simp [f, hni]
      rw [← hsub]
      refine Finset.prod_bij (fun (j : Fin l) _ ↦ (⟨j.1, by omega⟩ : Fin d))
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
        (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
        fun j _ ↦ ?_
      simp only [f]
      rw [dite_eq_left j.2]
    choose c f hTeq using hTfac
    exact ⟨⟨c, f⟩, (hQsum.trans (Finset.sum_congr rfl fun r _ ↦ hTeq r)).symm⟩
  have hcard_small : Fintype.card SmallDeg ≤ p ^ ((n + 1) ^ (d - 1)) := by
    calc
      Fintype.card SmallDeg ≤ Fintype.card (Mon → ZMod p) :=
        Fintype.card_le_of_injective encodeSmall hencode_inj
      _ = p ^ ((n + 1) ^ (d - 1)) := by
        dsimp only [Mon]
        simp only [Fintype.card_fun, ZMod.card, Fintype.card_option, Fintype.card_fin]
  have hcard_param : Fintype.card Param ≤ p ^ (k + k * d * (n + 1) ^ (d - 1)) := by
    calc
      Fintype.card Param = p ^ k * (Fintype.card SmallDeg) ^ (k * d) := by
        dsimp only [Param]
        simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]
        rw [mul_comm d k]
      _ ≤ p ^ k * (p ^ ((n + 1) ^ (d - 1))) ^ (k * d) := by gcongr
      _ = p ^ (k + k * d * (n + 1) ^ (d - 1)) := by
        rw [← pow_mul, ← pow_add, mul_comm ((n + 1) ^ (d - 1)) (k * d)]
  let DSubs := { s : Finset (Fin n) // #s = d }
  let polyOfCoeff (g : DSubs → ZMod p) : MvPolynomial (Fin n) (ZMod p) :=
    ∑ s : DSubs, C (g s) * ∏ i ∈ s.1, X i
  have hpoly_deg (g : DSubs → ZMod p) : (polyOfCoeff g).totalDegree ≤ d :=
    totalDegree_finsetSum_le fun s _ ↦
      (totalDegree_mul _ _).trans <| by
        rw [totalDegree_C, zero_add]
        exact (totalDegree_finsetProd _ _).trans (by simp [s.2])
  have hpoly_exact {g : DSubs → ZMod p} (hg : g ≠ 0) : (polyOfCoeff g).totalDegree = d := by
    have hle := hpoly_deg g
    have hprod_mon_aux (t : Finset (Fin n)) :
        (∏ i ∈ t, (X i : MvPolynomial (Fin n) (ZMod p))) =
          monomial (∑ i ∈ t, Finsupp.single i 1) 1 := by
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X, monomial_mul_monomial, one_mul]
    have hcoeff_sum (s₀ : DSubs) :
        (polyOfCoeff g).coeff (∑ i ∈ s₀.1, Finsupp.single i 1) = g s₀ := by
      simp only [polyOfCoeff, coeff_sum, coeff_C_mul]
      have hterm (s : DSubs) :
          g s * (∏ i ∈ s.1, (X i : MvPolynomial (Fin n) (ZMod p))).coeff
            (∑ i ∈ s₀.1, Finsupp.single i 1) =
            if s = s₀ then g s₀ else 0 := by
        rw [hprod_mon_aux s.1, coeff_monomial]
        have heq_iff : (∑ i ∈ s.1, Finsupp.single i 1) = (∑ i ∈ s₀.1, Finsupp.single i 1) ↔
            s = s₀ := by
          refine ⟨fun heq ↦ Subtype.ext (Finset.ext fun i ↦ ?_), fun h ↦ by rw [h]⟩
          have hi := congrArg (fun f : Fin n →₀ ℕ ↦ f i) heq
          simp only [Finset.sum_apply', Finsupp.single_apply, Finset.sum_ite_eq'] at hi
          by_cases h1 : i ∈ s.1 <;> by_cases h2 : i ∈ s₀.1 <;> simp_all
        by_cases hs : s = s₀
        · subst hs; simp
        · have hne' : (∑ i ∈ s.1, Finsupp.single i 1) ≠ ∑ i ∈ s₀.1, Finsupp.single i 1 :=
            mt heq_iff.mp hs
          rw [ite_eq_right hne', ite_eq_right hs, mul_zero]
      simp_rw [hterm]
      simp
    obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hg
    have hdeg_single_sum (t : Finset (Fin n)) :
        (∑ i ∈ t, Finsupp.single i 1).degree = #t := by
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
        simp only [Finsupp.degree_eq_sum, Finsupp.add_apply, Finsupp.single_apply,
          Finset.sum_add_distrib] at ih ⊢
        rw [ih, add_comm]
        simp
    have hge : d ≤ (polyOfCoeff g).totalDegree := by
      have hm := le_totalDegree (mem_support_iff.mpr (by rw [hcoeff_sum s₀]; exact hs₀))
      have hsum_d : (∑ i ∈ s₀.1, Finsupp.single i 1).sum (fun _ e ↦ e) = d := by
        change (∑ i ∈ s₀.1, Finsupp.single i 1).degree = d
        rw [hdeg_single_sum s₀.1, s₀.2]
      linarith
    omega
  have hpoly_inj_on_box :
      Function.Injective (fun g : DSubs → ZMod p ↦ fun x : (Fin n → S) ↦
        eval (fun i ↦ (x i).1) (polyOfCoeff g)) := by
    intro g₁ g₂ heq
    by_contra hne
    have hdiff_ne : g₁ - g₂ ≠ 0 := sub_ne_zero.mpr hne
    have hP_ne : polyOfCoeff (g₁ - g₂) ≠ 0 := by
      intro h0
      have := hpoly_exact hdiff_ne
      rw [h0, totalDegree_zero] at this
      omega
    have hsub : polyOfCoeff (g₁ - g₂) = polyOfCoeff g₁ - polyOfCoeff g₂ := by
      simp only [polyOfCoeff, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
    let σ (t : Fin n → ZMod p) : Fin n → ZMod p := fun i ↦ a + (b - a) * t i
    let alg : MvPolynomial (Fin n) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin n) (ZMod p) :=
      aeval (fun i ↦ C a + C (b - a) * X i)
    let Q' := alg (polyOfCoeff (g₁ - g₂))
    have hQ'_eval (t : Fin n → ZMod p) : eval t Q' = eval (σ t) (polyOfCoeff (g₁ - g₂)) := by
      dsimp only [Q', alg]
      rw [← aeval_eq_eval (f := t), comp_aeval_apply]
      simp [σ]
    have hQ'_van : VanishesOnPi (({0, 1} : Finset (ZMod p)) : Set (ZMod p)) Q' := by
      intro t ht
      rw [hQ'_eval]
      have hσS (i : Fin n) : σ t i ∈ S := by
        have hti := ht i
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hti
        rcases hti with h0 | h1
        · simpa [σ, h0] using ha
        · simpa [σ, h1] using hb
      have hev := congr_fun heq (fun i ↦ ⟨σ t i, hσS i⟩)
      dsimp at hev
      rw [hsub, eval_sub, sub_eq_zero]
      exact hev
    have hQ'_degOf (i : Fin n) : Q'.degreeOf i < #({0, 1} : Finset (ZMod p)) := by
      have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
      rw [Finset.card_pair h01]
      have h1_lin (j : Fin n) :
          (C a + C (b - a) * X j).degreeOf i ≤ if j = i then 1 else 0 := by
        refine (degreeOf_add_le _ _ _).trans (max_le (by simp) ?_)
        refine (degreeOf_mul_le _ _ _).trans ?_
        rw [degreeOf_C, zero_add, degreeOf_X]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, Ne.symm hji]
      have hdeg_le (s : DSubs) :
          (alg (C ((g₁ - g₂) s) * ∏ j ∈ s.1, X j)).degreeOf i ≤ 1 := by
        simp only [alg, map_mul, aeval_C, algebraMap_eq, map_prod, aeval_X]
        refine (degreeOf_mul_le _ _ _).trans ?_
        rw [degreeOf_C, zero_add]
        refine (degreeOf_prod_le _ _ _).trans ?_
        refine (Finset.sum_le_sum fun j _ ↦ h1_lin j).trans ?_
        by_cases his : i ∈ s.1
        · simp [Finset.sum_ite_eq', his]
        · simp [Finset.sum_ite_eq', his]
      rw [show Q' = ∑ s : DSubs, alg (C ((g₁ - g₂) s) * ∏ j ∈ s.1, X j) by
        simp [Q', polyOfCoeff, map_sum]]
      exact (degreeOf_sum_le i Finset.univ _).trans_lt
        ((Finset.sup_lt_iff (by decide : (⊥ : ℕ) < 2)).mpr fun s _ ↦
          (hdeg_le s).trans_lt (by decide))
    have hQ'_zero : Q' = 0 := eq_zero_of_vanishesOnPi_finset hQ'_degOf hQ'_van
    let algInv : MvPolynomial (Fin n) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin n) (ZMod p) :=
      aeval (fun i ↦ C ((b - a)⁻¹) * (X i - C a))
    have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    have hinv_id : algInv Q' = polyOfCoeff (g₁ - g₂) := by
      dsimp only [Q']
      rw [← AlgHom.comp_apply]
      have hcomp : algInv.comp alg = AlgHom.id (ZMod p) (MvPolynomial (Fin n) (ZMod p)) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp only [AlgHom.comp_apply, AlgHom.id_apply, alg, algInv, aeval_X, map_add, map_mul,
          aeval_C, algebraMap_eq]
        rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hba_ne, C_1, one_mul]
        ring
      rw [hcomp, AlgHom.id_apply]
    rw [hQ'_zero, map_zero] at hinv_id
    exact hP_ne hinv_id.symm
  have hchoose_lb : k + k * d * (n + 1) ^ (d - 1) + 2 ≤ n.choose d := by
    have hfact_pos : 0 < Nat.factorial d := Nat.factorial_pos d
    have hprod_ge : m ^ d ≤ Nat.factorial d * n.choose d := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose n d, Nat.descFactorial_eq_prod_range]
      calc
        m ^ d = ∏ _i ∈ Finset.range d, m := by simp
        _ ≤ ∏ i ∈ Finset.range d, (n - i) := Finset.prod_le_prod fun i hi ↦ by
          have : i < d := Finset.mem_range.mp hi
          omega
    have hm_ge : d + 1 ≤ m := le_max_left _ _
    have hn_le : n + 1 ≤ 2 * m := by omega
    have hpow_le : (n + 1) ^ (d - 1) ≤ (2 * m) ^ (d - 1) := Nat.pow_le_pow_left hn_le _
    have hm_pow_ge2 : 2 ≤ m ^ (d - 1) := by
      have h1 : 3 ≤ m := by omega
      have h2 : 3 ≤ 3 ^ (d - 1) := Nat.le_self_pow (by omega) 3
      exact (by omega : 2 ≤ 3).trans (h2.trans (Nat.pow_le_pow_left h1 (d - 1)))
    have hrhs_le : Nat.factorial d * (k + k * d * (n + 1) ^ (d - 1) + 2) ≤ m ^ d := calc
      Nat.factorial d * (k + k * d * (n + 1) ^ (d - 1) + 2)
          = Nat.factorial d * (k + 2 + k * d * (n + 1) ^ (d - 1)) := by ring
      _ ≤ Nat.factorial d * (k + 2 + k * d * (2 * m) ^ (d - 1)) := by gcongr
      _ = Nat.factorial d * (k + 2 + k * d * 2 ^ (d - 1) * m ^ (d - 1)) := by
            rw [mul_pow, mul_assoc (k * d)]
      _ ≤ Nat.factorial d * ((k + 1) * m ^ (d - 1) + k * d * 2 ^ (d - 1) * m ^ (d - 1)) := by
            gcongr
            calc
              k + 2 ≤ (k + 1) * 2 := by omega
              _ ≤ (k + 1) * m ^ (d - 1) := by gcongr
      _ = N0 * m ^ (d - 1) := by dsimp only [N0]; ring
      _ ≤ m * m ^ (d - 1) := by gcongr; exact le_max_right _ _
      _ = m ^ d := by rw [← pow_succ', show (d - 1) + 1 = d by omega]
    exact Nat.le_of_mul_le_mul_left (hrhs_le.trans hprod_ge) hfact_pos
  have hcard_D : Fintype.card DSubs = n.choose d := by
    have heqv : DSubs ≃ (Finset.univ : Finset (Fin n)).powersetCard d :=
      { toFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
        invFun := fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr heqv, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hlt_pow : Fintype.card Param < Fintype.card (DSubs → ZMod p) - 1 := by
    have hpow : p ^ (k + k * d * (n + 1) ^ (d - 1)) + 1 < p ^ n.choose d := by
      have hpos : 0 < p ^ (k + k * d * (n + 1) ^ (d - 1)) := pow_pos (by omega) _
      calc
        p ^ (k + k * d * (n + 1) ^ (d - 1)) + 1
            ≤ 2 * p ^ (k + k * d * (n + 1) ^ (d - 1)) := by omega
        _ < 4 * p ^ (k + k * d * (n + 1) ^ (d - 1)) := by omega
        _ = 2 ^ 2 * p ^ (k + k * d * (n + 1) ^ (d - 1)) := by norm_num
        _ ≤ p ^ 2 * p ^ (k + k * d * (n + 1) ^ (d - 1)) := by gcongr
        _ = p ^ (k + k * d * (n + 1) ^ (d - 1) + 2) := by rw [← pow_add, add_comm 2]
        _ ≤ p ^ n.choose d := Nat.pow_le_pow_right (by omega) hchoose_lb
    have hD_card : Fintype.card (DSubs → ZMod p) = p ^ n.choose d := by
      rw [Fintype.card_fun, ZMod.card, hcard_D]
    omega
  let evalBox (P : MvPolynomial (Fin n) (ZMod p)) : (Fin n → S) → ZMod p :=
    fun x ↦ eval (fun i ↦ (x i).1) P
  let allBox := (Finset.univ : Finset Param).image (fun p_in ↦ evalBox (decode p_in))
  let allD := (Finset.univ.erase (0 : DSubs → ZMod p)).image (fun g ↦ evalBox (polyOfCoeff g))
  have hcard_allBox : #allBox ≤ Fintype.card Param :=
    Finset.card_image_le.trans (by simp)
  have hcard_allD : #allD = Fintype.card (DSubs → ZMod p) - 1 := by
    rw [Finset.card_image_of_injective _ hpoly_inj_on_box,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hdiff_ne : (allD \ allBox).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := (Finset.card_le_card hsub).trans hcard_allBox
    omega
  obtain ⟨φ, hφ⟩ := hdiff_ne
  rw [Finset.mem_sdiff, Finset.mem_image] at hφ
  obtain ⟨⟨g, hg, hφeq⟩, hnotBox⟩ := hφ
  have hg_ne : g ≠ 0 := (Finset.mem_erase.mp hg).1
  refine ⟨n, polyOfCoeff g, hn_pos, hpoly_exact hg_ne, ?_⟩
  by_contra hle
  push Not at hle
  obtain ⟨P₀, hP₀deg, hP₀van, hP₀rk⟩ :=
    hasRelPolyRankLe_relPolyRank (d - 1) (S : Set (ZMod p)) (polyOfCoeff g)
  have hP₀rk_k : HasPolyRankLe (d - 1) k (polyOfCoeff g - P₀) := hP₀rk.mono_rank hle
  have hsub_deg : (polyOfCoeff g - P₀).totalDegree ≤ d :=
    (totalDegree_sub _ _).trans
      (max_le (hpoly_exact hg_ne).le (hP₀deg.trans (hpoly_exact hg_ne).le))
  obtain ⟨p_in, hp_in⟩ := hsurj ⟨polyOfCoeff g - P₀, hsub_deg, hP₀rk_k⟩ trivial
  apply hnotBox
  refine Finset.mem_image.mpr ⟨p_in, Finset.mem_univ p_in, ?_⟩
  rw [hp_in, ← hφeq]
  ext x
  simp only [evalBox, eval_sub, hP₀van (fun i ↦ (x i).1) (fun i ↦ (x i).2), sub_zero]

end BaseCasesAndSharpness

section EquidistDichotomy

/-- Full-alphabet polynomial equidistribution rank dichotomy
(B. Green and T. Tao, Contr. Discr. Math. 4(2) (2009), 1–36, Theorem 1.7;
L. Milićević, Geom. Funct. Anal. 29 (2019), 1503–1530, Theorem 1;
O. Janzer, Discrete Anal. 7 (2020), 1–18, Theorem 1.10;
`thm:poly-rank-equidist-univ`): for every prime `p` and degree `1 ≤ d < p`,
there exists an exact-degree equidistribution threshold function `H : ℝ → ℕ`
on the full finite prime field `𝔽_p = Finset.univ`. -/
theorem exists_equidistThreshold_univ {p : ℕ} [Fact p.Prime] {d : ℕ}
    (hd1 : 1 ≤ d) (hdp : d < p) :
    ∃ H : ℝ → ℕ, IsEquidistThreshold (Finset.univ : Finset (ZMod p)) d H :=
  PaperLib.Combinatorics.PolynomialRank.exists_fullEquidist_threshold hd1 hdp

/-- Equivalence to `ℕ∞` finiteness of `minimalEquidistThreshold Finset.univ d ε` on `(0, 1]`
(`thm:poly-rank-equidist-univ`). -/
theorem forall_minimalEquidistThreshold_univ_lt_top {p : ℕ} [Fact p.Prime] {d : ℕ}
    (hd1 : 1 ≤ d) (hdp : d < p) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    minimalEquidistThreshold (Finset.univ : Finset (ZMod p)) d ε < ⊤ :=
  exists_isEquidistThreshold_iff_forall_minimalEquidistThreshold_lt_top.mp
    (exists_equidistThreshold_univ hd1 hdp) ε hε

/-- Bounded-degree full-alphabet equidistribution threshold (`cor:poly-rank-equidist-le`):
for `1 ≤ d < p`, there exists `H : ℝ → ℕ` witnessing
`IsBoundedDegEquidistThreshold Finset.univ d H`. -/
theorem exists_boundedDegEquidistThreshold_univ {p : ℕ} [Fact p.Prime] {d : ℕ}
    (hd1 : 1 ≤ d) (hdp : d < p) :
    ∃ H : ℝ → ℕ, IsBoundedDegEquidistThreshold (Finset.univ : Finset (ZMod p)) d H := by
  obtain ⟨H, hH⟩ := exists_equidistThreshold_univ hd1 hdp
  exact ⟨boundedDegThreshold H, hH.isBoundedDegEquidistThreshold hd1⟩

/-- Full-alphabet Green–Tao rank dichotomy (`cor:poly-rank-green-tao(1)`): for `1 ≤ d < p`,
there exists `H : ℝ → ℕ` such that any `P` of degree `≤ d` with bias
`‖polyBoxAvg Finset.univ s P‖ ≥ ε > 0` (`s ≠ 0`) has `polyRank (d - 1) P ≤ H ε`. -/
theorem exists_polyRank_univ_bound_of_bias {p : ℕ} [Fact p.Prime] {d : ℕ}
    (hd1 : 1 ≤ d) (hdp : d < p) :
    ∃ H : ℝ → ℕ, ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ (n : ℕ), 1 ≤ n →
      ∀ (P : MvPolynomial (Fin n) (ZMod p)), P.totalDegree ≤ d → ∀ (s : ZMod p), s ≠ 0 →
        ε ≤ ‖polyBoxAvg Finset.univ s P‖ → polyRank (d - 1) P ≤ H ε := by
  obtain ⟨H, hH⟩ := exists_equidistThreshold_univ hd1 hdp
  exact ⟨boundedDegThreshold H,
    fun _ hε _ hn _ hP _ hs hbias ↦ hH.polyRank_univ_le_max_one hd1 hdp hε.1 hn hP hs hbias⟩

/-- Full-alphabet Green–Tao functional decomposition (`cor:poly-rank-green-tao(2)`): for
`1 ≤ d < p`, there exists `K : ℝ → ℕ` such that any `P` of degree `≤ d` with bias
`‖polyBoxAvg Finset.univ s P‖ ≥ ε > 0` (`s ≠ 0`) factors as `P = aeval Q G` for `m ≤ K ε`
polynomials `Q j` of total degree `≤ d - 1`. -/
theorem exists_poly_comp_of_bias_univ {p : ℕ} [Fact p.Prime] {d : ℕ}
    (hd1 : 1 ≤ d) (hdp : d < p) :
    ∃ K : ℝ → ℕ, ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ (n : ℕ), 1 ≤ n →
      ∀ (P : MvPolynomial (Fin n) (ZMod p)), P.totalDegree ≤ d → ∀ (s : ZMod p), s ≠ 0 →
        ε ≤ ‖polyBoxAvg Finset.univ s P‖ →
          ∃ (m : ℕ) (Q : Fin m → MvPolynomial (Fin n) (ZMod p))
            (G : MvPolynomial (Fin m) (ZMod p)),
            m ≤ K ε ∧ (∀ j, (Q j).totalDegree ≤ d - 1) ∧ P = aeval Q G := by
  obtain ⟨H, hH⟩ := exists_equidistThreshold_univ hd1 hdp
  exact ⟨fun ε ↦ d * boundedDegThreshold H ε,
    fun _ hε _ hn _ hP _ hs hbias ↦ hH.exists_poly_comp_of_bias_univ hd1 hdp hε.1 hn hP hs hbias⟩

/-- Restricted-alphabet polynomial equidistribution hypothesis (W. T. Gowers and T. Karam,
*Equidistribution of high-rank polynomials with variables restricted to subsets of
$\mathbb{F}_p$*, `arXiv:2209.04932` (2022), Theorem 1.4; `def:poly-rank-equidist-gk-hyp`):
for every prime `p`, degree `1 ≤ d < p`, and nonempty subset `S ⊆ 𝔽_p`, there exists an
exact-degree restricted-alphabet equidistribution threshold function `H : ℝ → ℕ`. -/
def GowersKaramEquidistHypothesis : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (d : ℕ), 1 ≤ d → d < p →
    ∀ (S : Finset (ZMod p)), S.Nonempty → ∃ H : ℝ → ℕ, IsEquidistThreshold S d H

/-- Definitional unfolding of `ZMod.GowersKaramEquidistHypothesis`. -/
theorem gowersKaramEquidistHypothesis_def :
    GowersKaramEquidistHypothesis =
      (∀ (p : ℕ) [Fact p.Prime] (d : ℕ), 1 ≤ d → d < p →
        ∀ (S : Finset (ZMod p)), S.Nonempty → ∃ H : ℝ → ℕ, IsEquidistThreshold S d H) := rfl

/-- Characterization of `ZMod.GowersKaramEquidistHypothesis`. -/
@[simp]
theorem gowersKaramEquidistHypothesis_iff :
    GowersKaramEquidistHypothesis ↔
      ∀ (p : ℕ) [Fact p.Prime] (d : ℕ), 1 ≤ d → d < p →
        ∀ (S : Finset (ZMod p)), S.Nonempty → ∃ H : ℝ → ℕ, IsEquidistThreshold S d H := Iff.rfl

/-- Under `GowersKaramEquidistHypothesis`, the canonical minimal restricted-alphabet threshold
`minimalEquidistThreshold S d ε` is finite for every `ε ∈ (0, 1]`. -/
theorem GowersKaramEquidistHypothesis.forall_minimalEquidistThreshold_lt_top
    (hGK : GowersKaramEquidistHypothesis) {p : ℕ} [Fact p.Prime] {d : ℕ}
    (hd1 : 1 ≤ d) (hdp : d < p) {S : Finset (ZMod p)} (hS : S.Nonempty)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    minimalEquidistThreshold S d ε < ⊤ :=
  exists_isEquidistThreshold_iff_forall_minimalEquidistThreshold_lt_top.mp
    (hGK p d hd1 hdp S hS) ε hε

/-- Under `GowersKaramEquidistHypothesis`, every prime `p`, degree `1 ≤ d < p`, and nonempty
`S ⊆ 𝔽_p` admits a bounded-degree equidistribution threshold (`cor:poly-rank-equidist-le`). -/
theorem GowersKaramEquidistHypothesis.exists_boundedDegEquidistThreshold
    (hGK : GowersKaramEquidistHypothesis) {p : ℕ} [Fact p.Prime] {d : ℕ}
    (hd1 : 1 ≤ d) (hdp : d < p) {S : Finset (ZMod p)} (hS : S.Nonempty) :
    ∃ H : ℝ → ℕ, IsBoundedDegEquidistThreshold S d H := by
  obtain ⟨H, hH⟩ := hGK p d hd1 hdp S hS
  exact ⟨boundedDegThreshold H, hH.isBoundedDegEquidistThreshold hd1⟩

end EquidistDichotomy

end ZMod
