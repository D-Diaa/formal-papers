/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Configuration.DesarguesPlane
public import PaperLib.InformationTheory.Coding.KrawtchoukMoments
public import Mathlib.InformationTheory.Hamming

import PaperLib.Combinatorics.Configuration.AffinePlane
import PaperLib.Combinatorics.Krawtchouk.Binary
import TauCeti.InformationTheory.Hamming
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Incidence Line Codes, Hamming Distances, and Krawtchouk Shells

This module constructs the linear code `incidenceLineCode R P L` spanned by the line
characteristic vectors `lineCharVec R P l` of an incidence structure `(P, L)`, studies its
Euclidean dual, Hamming weights and pairwise distances in affine planes and symmetric block
designs, binary sign correlations `lineSignCorr`, degree-1 Krawtchouk shell sums on point-regular
configurations, and the `[7, 4, 3]` Fano incidence code `fanoLineCode`.

## Main definitions

- `PaperLib.InformationTheory.Coding.lineCharVec`: characteristic vector of a block/line `l : L`
  in `P → R` (unfolded by `lineCharVec_def`, with evaluation lemmas `lineCharVec_apply_of_mem`,
  `lineCharVec_apply_of_notMem`, `lineCharVec_apply`, `lineCharVec_apply_eq_one_iff`,
  `lineCharVec_apply_eq_zero_iff`, `lineCharVec_eq_incidenceMatrix_col`,
  `lineCharVec_apply_eq_incidenceMatrix`, `lineCharVec_lineOf_comm`).
- `PaperLib.InformationTheory.Coding.incidenceLineCode`: linear span of line characteristic vectors
  (unfolded by `incidenceLineCode_def`, with membership lemmas `mem_incidenceLineCode_of_line`,
  `mem_incidenceLineCode_lineOf`).
- `PaperLib.InformationTheory.Coding.lineSignCorr`: binary `±1` sign correlation between two blocks
  (unfolded by `lineSignCorr_def`, with `lineSignCorr_self`, `lineSignCorr_comm`,
  `lineSignCorr_lineOf_comm`).
- `PaperLib.InformationTheory.Coding.fanoLineCode`: the binary `[7, 4, 3]` Hamming code realized as
  the incidence code of the cyclic Fano plane (unfolded by `fanoLineCode_def`).

## Main results

- **Dual codes and Hamming geometry**: `dotProduct_lineCharVec_eq_sum_mem`,
  `mem_euclideanDual_incidenceLineCode_iff`,
  `weightDistribution_one_euclideanDual_incidenceLineCode_eq_zero`, `hammingNorm_lineCharVec`,
  `hammingNorm_lineCharVec_lineOf`, `hammingDist_lineCharVec_add_two_mul_blockInterCount`,
  `hammingDist_lineCharVec`, `hammingDist_lineCharVec_affinePlane_of_eq`,
  `hammingDist_lineCharVec_affinePlane_of_parallel_ne`,
  `hammingDist_lineCharVec_affinePlane_of_not_parallel`, `hammingDist_lineCharVec_affinePlane`,
  and `hammingDist_lineCharVec_blockDesign`.
- **Sign correlations and Krawtchouk shells**: `lineSignCorr_eq_krawtchouk`,
  `lineSignCorr_eq_blockInterCount`, `sum_krawtchouk_one_hammingDist_pointRegular`,
  `sum_krawtchouk_one_hammingDist_tactical`,
  `weightDistribution_one_euclideanDual_affinePlane_eq_zero`, and
  `affinePlane_incidenceLineCode_firstMoment`.
- **Fano code and `AG(2, 2)` evaluations**: `natCard_euclideanDual_fanoLineCode`,
  `natCard_fanoLineCode`, `weightDistribution_euclideanDual_fanoLineCode_one_two`,
  `fanoLineCode_meanWeight`, `fanoLineCode_weightVariance`, `fanoLine_pairwise_hammingDist`,
  `fanoLine_krawtchouk_shellSum`, and `coordPlaneZModTwo_lineOf_hammingNorm`.

## References

- E. F. Assmus, Jr. and J. D. Key, *Designs and their Codes*, Cambridge Tracts in Mathematics 103,
  Cambridge University Press, 1992, Chapters 1–2 and 5.
- W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University Press,
  2003, Chapters 1 and 7.

## Tags

incidence code, block design, affine plane, Fano plane, Hamming distance, Krawtchouk polynomial
-/

public section

namespace PaperLib.InformationTheory.Coding

open Finset

section IncidenceCodes

/-- Characteristic indicator vector in `P → R` of a block/line `l : L` in `(P, L)`. -/
noncomputable def lineCharVec (R : Type*) [Zero R] [One R] (P : Type*) {L : Type*}
    [Membership P L] (l : L) (p : P) : R :=
  @ite R (p ∈ l) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `lineCharVec`. -/
theorem lineCharVec_def (R : Type*) [Zero R] [One R] (P : Type*) {L : Type*}
    [Membership P L] (l : L) :
    lineCharVec R P l = fun p ↦ @ite R (p ∈ l) (Classical.propDecidable _) 1 0 := by
  unfold lineCharVec; rfl

/-- Evaluation of `lineCharVec` at an incident point `p ∈ l` equals `1`. -/
@[simp, grind =]
theorem lineCharVec_apply_of_mem {R : Type*} [Zero R] [One R] {P L : Type*}
    [Membership P L] {l : L} {p : P} (h : p ∈ l) :
    lineCharVec R P l p = 1 := by
  simp [lineCharVec_def, h]

/-- Evaluation of `lineCharVec` at a non-incident point `p ∉ l` equals `0`. -/
@[simp, grind =]
theorem lineCharVec_apply_of_notMem {R : Type*} [Zero R] [One R] {P L : Type*}
    [Membership P L] {l : L} {p : P} (h : p ∉ l) :
    lineCharVec R P l p = 0 := by
  simp [lineCharVec_def, h]

/-- Decidable `if`-expression for `lineCharVec`. -/
theorem lineCharVec_apply {R : Type*} [Zero R] [One R] {P L : Type*}
    [Membership P L] (l : L) (p : P) [Decidable (p ∈ l)] :
    lineCharVec R P l p = if p ∈ l then 1 else 0 := by
  by_cases h : p ∈ l <;> simp [h]

/-- Over a type with `1 ≠ 0`, `lineCharVec R P l p = 1 ↔ p ∈ l`. -/
@[simp, grind =]
theorem lineCharVec_apply_eq_one_iff {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {P L : Type*} [Membership P L] {l : L} {p : P} :
    lineCharVec R P l p = 1 ↔ p ∈ l := by
  by_cases h : p ∈ l
  · simp [h]
  · exact iff_of_false ((lineCharVec_apply_of_notMem h).trans_ne zero_ne_one) h

/-- Over a type with `1 ≠ 0`, `lineCharVec R P l p = 0 ↔ p ∉ l`. -/
@[simp, grind =]
theorem lineCharVec_apply_eq_zero_iff {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {P L : Type*} [Membership P L] {l : L} {p : P} :
    lineCharVec R P l p = 0 ↔ p ∉ l := by
  by_cases h : p ∈ l
  · exact iff_of_false ((lineCharVec_apply_of_mem h).trans_ne one_ne_zero) (· h)
  · simp [h]

/-- Identification of `lineCharVec R P l` with the `l`-th column of
`Configuration.incidenceMatrix`. -/
theorem lineCharVec_eq_incidenceMatrix_col (R : Type*) [Zero R] [One R] (P : Type*)
    {L : Type*} [Membership P L] (l : L) :
    lineCharVec R P l = fun p ↦ Configuration.incidenceMatrix R P L p l := by
  funext p; by_cases h : p ∈ l <;> simp [h]

/-- Pointwise evaluation of `lineCharVec` agrees with `Configuration.incidenceMatrix`. -/
theorem lineCharVec_apply_eq_incidenceMatrix (R : Type*) [Zero R] [One R] (P : Type*)
    {L : Type*} [Membership P L] (l : L) (p : P) :
    lineCharVec R P l p = Configuration.incidenceMatrix R P L p l :=
  congrFun (lineCharVec_eq_incidenceMatrix_col R P l) p

/-- Commutativity of `lineCharVec` along `Configuration.lineOf` in an affine plane. -/
theorem lineCharVec_lineOf_comm (R : Type*) [Zero R] [One R] {P L : Type*}
    [Membership P L] [Configuration.AffinePlane P L] {p₁ p₂ : P} (h : p₁ ≠ p₂) :
    lineCharVec R P (Configuration.lineOf L h) =
      lineCharVec R P (Configuration.lineOf L h.symm) := by
  rw [Configuration.lineOf_comm h]

/-- Linear span of the line characteristic vectors `lineCharVec R P l` inside `P → R`. -/
noncomputable def incidenceLineCode (R : Type*) [Semiring R] (P L : Type*)
    [Membership P L] : Submodule R (P → R) :=
  Submodule.span R (Set.range (lineCharVec R P (L := L)))

/-- Definitional unfolding of `incidenceLineCode`. -/
theorem incidenceLineCode_def (R : Type*) [Semiring R] (P L : Type*) [Membership P L] :
    incidenceLineCode R P L = Submodule.span R (Set.range (lineCharVec R P (L := L))) := by
  unfold incidenceLineCode; rfl

/-- Every line characteristic vector lies in `incidenceLineCode R P L`. -/
theorem mem_incidenceLineCode_of_line (R : Type*) [Semiring R] (P : Type*) {L : Type*}
    [Membership P L] (l : L) :
    lineCharVec R P l ∈ incidenceLineCode R P L := by
  rw [incidenceLineCode_def]; exact Submodule.subset_span ⟨l, rfl⟩

/-- Every joining line `Configuration.lineOf L h` produces a codeword in `incidenceLineCode`. -/
theorem mem_incidenceLineCode_lineOf (R : Type*) [Semiring R] {P L : Type*}
    [Membership P L] [Configuration.AffinePlane P L] {p₁ p₂ : P} (h : p₁ ≠ p₂) :
    lineCharVec R P (Configuration.lineOf L h) ∈ incidenceLineCode R P L :=
  mem_incidenceLineCode_of_line R P (Configuration.lineOf L h)

/-- Dot product of `lineCharVec R P l` with `y : P → R` sums `y p` over `p ∈ l`. -/
theorem dotProduct_lineCharVec_eq_sum_mem {R : Type*} [Semiring R] {P L : Type*}
    [Membership P L] [Fintype P] (l : L) [DecidablePred (· ∈ l)] (y : P → R) :
    lineCharVec R P l ⬝ᵥ y = ∑ p ∈ Finset.univ.filter (· ∈ l), y p := by
  rw [dotProduct]
  have hterm : ∀ p : P, lineCharVec R P l p * y p = if p ∈ l then y p else 0 := fun p ↦ by
    by_cases hp : p ∈ l <;> simp [hp]
  simp_rw [hterm, Finset.sum_filter]

/-- Characterization of membership in `Submodule.euclideanDual (incidenceLineCode R P L)`. -/
theorem mem_euclideanDual_incidenceLineCode_iff {R : Type*} [CommSemiring R] {P L : Type*}
    [Membership P L] [Fintype P] (y : P → R) :
    y ∈ Submodule.euclideanDual (incidenceLineCode R P L) ↔
      ∀ l : L, lineCharVec R P l ⬝ᵥ y = 0 := by
  rw [incidenceLineCode_def, Submodule.mem_euclideanDual_span]
  exact ⟨fun h l ↦ h (Set.mem_range_self l), fun h ↦ by rintro _ ⟨l, rfl⟩; exact h l⟩

/-- Whenever every point `p : P` is incident with at least one line `l : L`, the Euclidean dual of
`incidenceLineCode R P L` contains no words of Hamming weight `1`. -/
theorem weightDistribution_one_euclideanDual_incidenceLineCode_eq_zero {R : Type*}
    [CommSemiring R] [DecidableEq R] {P L : Type*} [Membership P L] [Fintype P]
    (hcov : ∀ p : P, ∃ l : L, p ∈ l) :
    (Submodule.euclideanDual (incidenceLineCode R P L) : Set (P → R)).weightDistribution 1 = 0 := by
  classical
  rw [Set.weightDistribution_def, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨y, hy_dual, hy_wt⟩ ↦ ?_⟩
  rw [TauCeti.hammingNorm_eq_card_toFinset_support] at hy_wt
  obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp hy_wt
  have hp₀_ne : y p₀ ≠ 0 := by
    have : p₀ ∈ (Function.support y).toFinset := by
      rw [hp₀]; exact Finset.mem_singleton_self p₀
    simpa [Function.mem_support] using this
  have hzero_ne : ∀ p : P, p ≠ p₀ → y p = 0 := fun p hp ↦ by
    by_contra hpy
    have hmem : p ∈ (Function.support y).toFinset := by simpa [Function.mem_support] using hpy
    rw [hp₀, Finset.mem_singleton] at hmem
    exact hp hmem
  obtain ⟨l, hpl⟩ := hcov p₀
  have hdot := (mem_euclideanDual_incidenceLineCode_iff y).mp hy_dual l
  have hsum : lineCharVec R P l ⬝ᵥ y = y p₀ := by
    rw [dotProduct, Finset.sum_eq_single p₀]
    · simp [hpl]
    · intro p _ hp; rw [hzero_ne p hp, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ p₀) hmem
  rw [hsum] at hdot
  exact hp₀_ne hdot

/-- Hamming norm of a line characteristic vector equals `Configuration.pointCount P l`. -/
theorem hammingNorm_lineCharVec {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    [DecidableEq R] {P L : Type*} [Membership P L] [Fintype P] (l : L) :
    hammingNorm (lineCharVec R P l) = Configuration.pointCount P l := by
  classical
  rw [hammingNorm, Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1; ext p; simp [lineCharVec_apply_eq_zero_iff]

/-- In any finite affine plane, `lineCharVec R P (Configuration.lineOf L h)` has Hamming weight
equal to `Configuration.AffinePlane.order P L`. -/
theorem hammingNorm_lineCharVec_lineOf {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    [DecidableEq R] {P L : Type*} [Membership P L] [Configuration.AffinePlane P L]
    [Fintype P] [Finite L] {p₁ p₂ : P} (h : p₁ ≠ p₂) :
    hammingNorm (lineCharVec R P (Configuration.lineOf L h)) =
      Configuration.AffinePlane.order P L := by
  rw [hammingNorm_lineCharVec, Configuration.AffinePlane.pointCount_eq]

/-- Subtraction-free Hamming distance and intersection-size identity for line characteristic
vectors. -/
theorem hammingDist_lineCharVec_add_two_mul_blockInterCount {R : Type*} [Zero R] [One R]
    [NeZero (1 : R)] [DecidableEq R] {P L : Type*} [Membership P L] [Fintype P]
    (l₁ l₂ : L) :
    hammingDist (lineCharVec R P l₁) (lineCharVec R P l₂) +
        2 * Configuration.blockInterCount P l₁ l₂ =
      Configuration.pointCount P l₁ + Configuration.pointCount P l₂ := by
  classical
  let s₁ : Finset P := Finset.univ.filter (· ∈ l₁)
  let s₂ : Finset P := Finset.univ.filter (· ∈ l₂)
  have hcard1 : s₁.card = Configuration.pointCount P l₁ := by
    rw [Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcard2 : s₂.card = Configuration.pointCount P l₂ := by
    rw [Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hinter : (s₁ ∩ s₂).card = Configuration.blockInterCount P l₁ l₂ := by
    rw [Configuration.blockInterCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext p; simp [s₁, s₂]
  have hfilter :
      (Finset.univ.filter fun p : P ↦ lineCharVec R P l₁ p ≠ lineCharVec R P l₂ p) =
        (s₁ \ s₂) ∪ (s₂ \ s₁) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_sdiff, s₁, s₂]
    by_cases h₁ : p ∈ l₁ <;> by_cases h₂ : p ∈ l₂ <;> simp [h₁, h₂, one_ne_zero, zero_ne_one]
  have hdisj : Disjoint (s₁ \ s₂) (s₂ \ s₁) :=
    Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
      (Finset.mem_sdiff.mp hp₁).2 (Finset.mem_sdiff.mp hp₂).1
  have hdiff1 : (s₁ \ s₂).card + (s₁ ∩ s₂).card = s₁.card :=
    Finset.card_sdiff_add_card_inter s₁ s₂
  have hdiff2 : (s₂ \ s₁).card + (s₁ ∩ s₂).card = s₂.card := by
    rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter s₂ s₁
  rw [hammingDist, hfilter, Finset.card_union_of_disjoint hdisj, ← hcard1, ← hcard2, ← hinter]
  omega

/-- Exact Hamming distance between two line characteristic vectors. -/
theorem hammingDist_lineCharVec {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    [DecidableEq R] {P L : Type*} [Membership P L] [Fintype P] (l₁ l₂ : L) :
    hammingDist (lineCharVec R P l₁) (lineCharVec R P l₂) =
      Configuration.pointCount P l₁ + Configuration.pointCount P l₂ -
        2 * Configuration.blockInterCount P l₁ l₂ := by
  have h := hammingDist_lineCharVec_add_two_mul_blockInterCount (R := R) l₁ l₂
  omega

/-- Coinciding lines in an affine plane have Hamming distance `0`. -/
theorem hammingDist_lineCharVec_affinePlane_of_eq {R : Type*} [Zero R] [One R]
    [DecidableEq R] {P L : Type*} [Membership P L] [Fintype P]
    {l₁ l₂ : L} (h : l₁ = l₂) :
    hammingDist (lineCharVec R P l₁) (lineCharVec R P l₂) = 0 := by
  subst h; exact hammingDist_self _

/-- Distinct parallel lines in a finite affine plane have Hamming distance `2 * order P L`. -/
theorem hammingDist_lineCharVec_affinePlane_of_parallel_ne {R : Type*} [Zero R] [One R]
    [NeZero (1 : R)] [DecidableEq R] {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] [Fintype P] [Finite L] {l₁ l₂ : L}
    (hne : l₁ ≠ l₂) (hpar : Configuration.Parallel P l₁ l₂) :
    hammingDist (lineCharVec R P l₁) (lineCharVec R P l₂) =
      2 * Configuration.AffinePlane.order P L := by
  have hdisj : ∀ p : P, ¬ (p ∈ l₁ ∧ p ∈ l₂) := hpar.resolve_left hne
  have hinter : Configuration.blockInterCount P l₁ l₂ = 0 := by
    rw [Configuration.blockInterCount_def, Nat.card_eq_zero]
    exact Or.inl ⟨fun ⟨p, hp⟩ ↦ hdisj p hp⟩
  rw [hammingDist_lineCharVec, Configuration.AffinePlane.pointCount_eq l₁,
    Configuration.AffinePlane.pointCount_eq l₂, hinter]
  omega

/-- Non-parallel lines in a finite affine plane have Hamming distance `2 * order P L - 2`. -/
theorem hammingDist_lineCharVec_affinePlane_of_not_parallel {R : Type*} [Zero R] [One R]
    [NeZero (1 : R)] [DecidableEq R] {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] [Fintype P] [Finite L] {l₁ l₂ : L}
    (hnp : ¬ Configuration.Parallel P l₁ l₂) :
    hammingDist (lineCharVec R P l₁) (lineCharVec R P l₂) =
      2 * Configuration.AffinePlane.order P L - 2 := by
  obtain ⟨p, hp, huniq⟩ := Configuration.AffinePlane.existsUnique_inter_of_not_parallel hnp
  have hinter : Configuration.blockInterCount P l₁ l₂ = 1 := by
    rw [Configuration.blockInterCount_def, Nat.card_eq_one_iff_exists]
    exact ⟨⟨p, hp⟩, fun q ↦ Subtype.ext (huniq q.1 q.2)⟩
  rw [hammingDist_lineCharVec, Configuration.AffinePlane.pointCount_eq l₁,
    Configuration.AffinePlane.pointCount_eq l₂, hinter]
  omega

/-- Trichotomy for the Hamming distance between two line characteristic vectors in a finite
affine plane: `0`, `2 * order`, or `2 * order - 2`. -/
theorem hammingDist_lineCharVec_affinePlane {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    [DecidableEq R] {P L : Type*} [Membership P L] [Configuration.AffinePlane P L]
    [Fintype P] [Finite L] (l₁ l₂ : L) :
    hammingDist (lineCharVec R P l₁) (lineCharVec R P l₂) =
      @ite ℕ (l₁ = l₂) (Classical.propDecidable _) 0
        (@ite ℕ (Configuration.Parallel P l₁ l₂) (Classical.propDecidable _)
          (2 * Configuration.AffinePlane.order P L)
          (2 * Configuration.AffinePlane.order P L - 2)) := by
  split_ifs with heq hpar
  · exact hammingDist_lineCharVec_affinePlane_of_eq heq
  · exact hammingDist_lineCharVec_affinePlane_of_parallel_ne heq hpar
  · exact hammingDist_lineCharVec_affinePlane_of_not_parallel hpar

/-- In a finite symmetric `(k, m)`-block design, distinct line characteristic vectors lie at
constant Hamming distance `2 * (k - m)`. -/
theorem hammingDist_lineCharVec_blockDesign {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    [DecidableEq R] {P L : Type*} [Membership P L] [Fintype P] [Finite L] {k m : ℕ}
    [Configuration.IsBlockDesign P L k m] (hcard : Nat.card P = Nat.card L)
    (hP : 2 ≤ Nat.card P) (hk : k < Nat.card P) (hm : 1 ≤ m) {l₁ l₂ : L} (hne : l₁ ≠ l₂) :
    hammingDist (lineCharVec R P l₁) (lineCharVec R P l₂) = 2 * (k - m) := by
  have hinter : Configuration.blockInterCount P l₁ l₂ = m :=
    Configuration.IsBlockDesign.blockInterCount_eq_of_card_eq hcard hP hk hm hne
  have hpc1 : Configuration.pointCount P l₁ = k := Configuration.IsLineRegular.pointCount_eq l₁
  have hpc2 : Configuration.pointCount P l₂ = k := Configuration.IsLineRegular.pointCount_eq l₂
  have hm_le : m ≤ k := by
    have h := hammingDist_lineCharVec_add_two_mul_blockInterCount (R := R) l₁ l₂
    rw [hinter, hpc1, hpc2] at h
    omega
  rw [hammingDist_lineCharVec, hpc1, hpc2, hinter]
  omega

/-- Binary `±1` sign correlation between two blocks `l₁, l₂ : L` over a finite point set `P`. -/
noncomputable def lineSignCorr (P : Type*) {L : Type*} [Membership P L] [Fintype P]
    (l₁ l₂ : L) : ℤ :=
  ∑ p : P, (@ite ℤ (p ∈ l₁) (Classical.propDecidable _) (-1) 1) *
    (@ite ℤ (p ∈ l₂) (Classical.propDecidable _) (-1) 1)

/-- Definitional unfolding of `lineSignCorr`. -/
theorem lineSignCorr_def (P : Type*) {L : Type*} [Membership P L] [Fintype P] (l₁ l₂ : L) :
    lineSignCorr P l₁ l₂ =
      ∑ p : P, (@ite ℤ (p ∈ l₁) (Classical.propDecidable _) (-1) 1) *
        (@ite ℤ (p ∈ l₂) (Classical.propDecidable _) (-1) 1) := by
  unfold lineSignCorr; rfl

/-- Self-correlation of any block equals `Fintype.card P`. -/
@[simp, grind =]
theorem lineSignCorr_self (P : Type*) {L : Type*} [Membership P L] [Fintype P] (l : L) :
    lineSignCorr P l l = (Fintype.card P : ℤ) := by
  classical
  rw [lineSignCorr_def]
  have hterm : ∀ p : P,
      (@ite ℤ (p ∈ l) (Classical.propDecidable _) (-1) 1) *
        (@ite ℤ (p ∈ l) (Classical.propDecidable _) (-1) 1) = 1 := fun p ↦ by
    by_cases hp : p ∈ l <;> simp [hp]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Symmetry of `lineSignCorr` in its two block arguments. -/
theorem lineSignCorr_comm (P : Type*) {L : Type*} [Membership P L] [Fintype P] (l₁ l₂ : L) :
    lineSignCorr P l₁ l₂ = lineSignCorr P l₂ l₁ := by
  simp_rw [lineSignCorr_def, mul_comm]

/-- Argument symmetry of `lineSignCorr` along `Configuration.lineOf`. -/
theorem lineSignCorr_lineOf_comm (P : Type*) {L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] [Fintype P] {p₁ p₂ : P} (h : p₁ ≠ p₂) (l : L) :
    lineSignCorr P (Configuration.lineOf L h) l =
      lineSignCorr P (Configuration.lineOf L h.symm) l := by
  rw [Configuration.lineOf_comm h]

/-- Identification of binary sign correlation with the degree-one binary Krawtchouk polynomial:
`lineSignCorr P l₁ l₂ = K_1(d_H(χ_{l₁}, χ_{l₂}); |P|)`. -/
theorem lineSignCorr_eq_krawtchouk (P : Type*) {L : Type*} [Membership P L]
    [Fintype P] (l₁ l₂ : L) :
    lineSignCorr P l₁ l₂ =
      TauCeti.krawtchouk 2 (Fintype.card P) 1
        (hammingDist (lineCharVec (ZMod 2) P l₁) (lineCharVec (ZMod 2) P l₂)) := by
  classical
  let d := hammingDist (lineCharVec (ZMod 2) P l₁) (lineCharVec (ZMod 2) P l₂)
  have hd : d ≤ Fintype.card P := hammingDist_le_card_fintype
  rw [lineSignCorr_def]
  have hterm : ∀ p : P,
      (@ite ℤ (p ∈ l₁) (Classical.propDecidable _) (-1) 1) *
          (@ite ℤ (p ∈ l₂) (Classical.propDecidable _) (-1) 1) =
        if lineCharVec (ZMod 2) P l₁ p ≠ lineCharVec (ZMod 2) P l₂ p then (-1 : ℤ) else 1 := by
    intro p
    by_cases h₁ : p ∈ l₁ <;> by_cases h₂ : p ∈ l₂ <;>
      simp [h₁, h₂, show (1 : ZMod 2) ≠ 0 by decide]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
  have hfilter : (Finset.univ.filter fun p : P ↦
      lineCharVec (ZMod 2) P l₁ p ≠ lineCharVec (ZMod 2) P l₂ p).card = d := rfl
  have hcompl : (Finset.univ.filter fun p : P ↦
      ¬ (lineCharVec (ZMod 2) P l₁ p ≠ lineCharVec (ZMod 2) P l₂ p)).card =
      Fintype.card P - d := by
    rw [show (Finset.univ.filter fun p : P ↦
        ¬ (lineCharVec (ZMod 2) P l₁ p ≠ lineCharVec (ZMod 2) P l₂ p)) =
        Finset.univ \ (Finset.univ.filter fun p : P ↦
          lineCharVec (ZMod 2) P l₁ p ≠ lineCharVec (ZMod 2) P l₂ p) by ext p; simp,
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ, hfilter]
  rw [hfilter, hcompl, Nat.cast_sub hd, Krawtchouk.tauCeti_two_one hd]
  ring

/-- Expansion of `lineSignCorr` via point degrees and block intersection count. -/
theorem lineSignCorr_eq_blockInterCount (P : Type*) {L : Type*} [Membership P L] [Fintype P]
    (l₁ l₂ : L) :
    lineSignCorr P l₁ l₂ =
      (Fintype.card P : ℤ) + 4 * (Configuration.blockInterCount P l₁ l₂ : ℤ) -
        2 * (Configuration.pointCount P l₁ : ℤ) -
        2 * (Configuration.pointCount P l₂ : ℤ) := by
  have hd : hammingDist (lineCharVec (ZMod 2) P l₁) (lineCharVec (ZMod 2) P l₂) ≤
      Fintype.card P := hammingDist_le_card_fintype
  have hsum := hammingDist_lineCharVec_add_two_mul_blockInterCount (R := ZMod 2) l₁ l₂
  have hsumZ := congrArg (Nat.cast (R := ℤ)) hsum
  push_cast at hsumZ
  rw [lineSignCorr_eq_krawtchouk, Krawtchouk.tauCeti_two_one hd]
  linear_combination -2 * hsumZ

/-- Point-regular Krawtchouk shell identity: for any finite `r`-point-regular configuration `(P, L)`
and fixed block `l₀ : L`,
`∑ l : L, K₁(d_H(χ_l, χ_{l₀}); |P|) = (|L| - 2r) * K₁(wt_H(χ_{l₀}); |P|)`. -/
theorem sum_krawtchouk_one_hammingDist_pointRegular {P L : Type*} [Membership P L]
    [Fintype P] [Fintype L] {r : ℕ} [Configuration.IsPointRegular P L r] (l₀ : L) :
    ∑ l : L,
        TauCeti.krawtchouk 2 (Fintype.card P) 1
          (hammingDist (lineCharVec (ZMod 2) P l) (lineCharVec (ZMod 2) P l₀)) =
      ((Fintype.card L : ℤ) - 2 * (r : ℤ)) *
        TauCeti.krawtchouk 2 (Fintype.card P) 1 (hammingNorm (lineCharVec (ZMod 2) P l₀)) := by
  classical
  have hnorm_le : hammingNorm (lineCharVec (ZMod 2) P l₀) ≤ Fintype.card P :=
    hammingNorm_le_card_fintype
  have hline (p : P) :
      ∑ l : L, (@ite ℤ (p ∈ l) (Classical.propDecidable _) (-1) 1) =
        (Fintype.card L : ℤ) - 2 * (r : ℤ) := by
    have hcard_in : (Finset.univ.filter fun l : L ↦ p ∈ l).card = r := by
      rw [← Configuration.IsPointRegular.lineCount_eq (L := L) (r := r) p,
        Configuration.lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hcard_out : (Finset.univ.filter fun l : L ↦ p ∉ l).card = Fintype.card L - r := by
      rw [show (Finset.univ.filter fun l : L ↦ p ∉ l) =
          Finset.univ \ (Finset.univ.filter fun l : L ↦ p ∈ l) by ext l; simp,
        Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ, hcard_in]
    have hsum_ite :
        (∑ l : L, (@ite ℤ (p ∈ l) (Classical.propDecidable _) (-1) 1)) =
          ∑ l : L, if p ∈ l then (-1 : ℤ) else 1 :=
      Finset.sum_congr rfl fun l _ ↦ by by_cases h : p ∈ l <;> simp [h]
    have hr_le : r ≤ Fintype.card L := hcard_in ▸ Finset.card_filter_le _ _
    rw [hsum_ite, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
      nsmul_eq_mul, hcard_in, hcard_out, Nat.cast_sub hr_le]
    ring
  have hp_sum :
      ∑ p : P, (@ite ℤ (p ∈ l₀) (Classical.propDecidable _) (-1) 1) =
        TauCeti.krawtchouk 2 (Fintype.card P) 1 (hammingNorm (lineCharVec (ZMod 2) P l₀)) := by
    have hpc_in : (Finset.univ.filter fun p : P ↦ p ∈ l₀).card =
        Configuration.pointCount P l₀ := by
      rw [Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hpc_le : Configuration.pointCount P l₀ ≤ Fintype.card P :=
      hpc_in ▸ Finset.card_filter_le _ _
    have hpc_out : (Finset.univ.filter fun p : P ↦ p ∉ l₀).card =
        Fintype.card P - Configuration.pointCount P l₀ := by
      rw [show (Finset.univ.filter fun p : P ↦ p ∉ l₀) =
          Finset.univ \ (Finset.univ.filter fun p : P ↦ p ∈ l₀) by ext p; simp,
        Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ, hpc_in]
    have hsum_ite :
        (∑ p : P, (@ite ℤ (p ∈ l₀) (Classical.propDecidable _) (-1) 1)) =
          ∑ p : P, if p ∈ l₀ then (-1 : ℤ) else 1 :=
      Finset.sum_congr rfl fun p _ ↦ by by_cases h : p ∈ l₀ <;> simp [h]
    rw [hsum_ite, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
      nsmul_eq_mul, hpc_in, hpc_out, Nat.cast_sub hpc_le, Krawtchouk.tauCeti_two_one hnorm_le,
      hammingNorm_lineCharVec (R := ZMod 2)]
    ring
  calc
    ∑ l : L,
        TauCeti.krawtchouk 2 (Fintype.card P) 1
          (hammingDist (lineCharVec (ZMod 2) P l) (lineCharVec (ZMod 2) P l₀))
      = ∑ l : L, lineSignCorr P l l₀ :=
          Finset.sum_congr rfl fun l _ ↦ (lineSignCorr_eq_krawtchouk P l l₀).symm
    _ = ∑ l : L, ∑ p : P,
          (@ite ℤ (p ∈ l) (Classical.propDecidable _) (-1) 1) *
            (@ite ℤ (p ∈ l₀) (Classical.propDecidable _) (-1) 1) := by
          simp_rw [lineSignCorr_def]
    _ = ∑ p : P, ∑ l : L,
          (@ite ℤ (p ∈ l) (Classical.propDecidable _) (-1) 1) *
            (@ite ℤ (p ∈ l₀) (Classical.propDecidable _) (-1) 1) := Finset.sum_comm
    _ = ∑ p : P, ((Fintype.card L : ℤ) - 2 * (r : ℤ)) *
          (@ite ℤ (p ∈ l₀) (Classical.propDecidable _) (-1) 1) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [← Finset.sum_mul, hline p]
    _ = ((Fintype.card L : ℤ) - 2 * (r : ℤ)) *
          ∑ p : P, (@ite ℤ (p ∈ l₀) (Classical.propDecidable _) (-1) 1) :=
            (Finset.mul_sum _ _ _).symm
    _ = ((Fintype.card L : ℤ) - 2 * (r : ℤ)) *
          TauCeti.krawtchouk 2 (Fintype.card P) 1 (hammingNorm (lineCharVec (ZMod 2) P l₀)) := by
          rw [hp_sum]

/-- Tactical specialization of `sum_krawtchouk_one_hammingDist_pointRegular`. -/
theorem sum_krawtchouk_one_hammingDist_tactical {P L : Type*} [Membership P L]
    [Fintype P] [Fintype L] {r k : ℕ} [Configuration.IsTactical P L r k] (l₀ : L) :
    ∑ l : L,
        TauCeti.krawtchouk 2 (Fintype.card P) 1
          (hammingDist (lineCharVec (ZMod 2) P l) (lineCharVec (ZMod 2) P l₀)) =
      ((Fintype.card L : ℤ) - 2 * (r : ℤ)) *
        TauCeti.krawtchouk 2 (Fintype.card P) 1 (hammingNorm (lineCharVec (ZMod 2) P l₀)) :=
  sum_krawtchouk_one_hammingDist_pointRegular l₀

/-- In any finite affine plane with a nonempty line set (for instance, given two distinct points),
the Euclidean dual of the binary incidence line code has no words of weight `1`. -/
theorem weightDistribution_one_euclideanDual_affinePlane_eq_zero {P L : Type*} [Membership P L]
    [Fintype P] [Configuration.AffinePlane P L] [Nonempty L] :
    (Submodule.euclideanDual (incidenceLineCode (ZMod 2) P L) : Set (P → ZMod 2)).weightDistribution
        1 = 0 := by
  obtain ⟨l₀⟩ := ‹Nonempty L›
  refine weightDistribution_one_euclideanDual_incidenceLineCode_eq_zero fun p ↦ ?_
  obtain ⟨m, hm, _⟩ := Configuration.AffinePlane.existsUnique_parallel p l₀
  exact ⟨m, hm.1⟩

/-- The binary incidence line code of a finite affine plane has exact first Hamming-weight moment
`|C| * |P| / 2`. -/
theorem affinePlane_incidenceLineCode_firstMoment {P L : Type*} [Membership P L]
    [Fintype P] [Configuration.AffinePlane P L] [Nonempty L] :
    let C := incidenceLineCode (ZMod 2) P L
    (∑ j ∈ Finset.range (Fintype.card P + 1),
        (j : ℚ) * ((C : Set (P → ZMod 2)).weightDistribution j : ℚ)) =
      (Nat.card C : ℚ) * ((Fintype.card P : ℚ) * Krawtchouk.bernoulliMean (1 : ℚ) (1 / 2)) := by
  intro C
  have hdual1 := weightDistribution_one_euclideanDual_affinePlane_eq_zero (P := P) (L := L)
  have hfirst := macwilliams_firstMoment_bernoulliMean (K := ℚ) C
  rw [Nat.card_zmod, hdual1] at hfirst
  simpa [show ((2 : ℚ) - 1) / (2 : ℚ) = 1 / 2 by norm_num] using hfirst

end IncidenceCodes

section FanoAndAffineExamples

/-- The binary `[7, 4, 3]` Hamming code realized as the incidence line code of the cyclic Fano
plane `(ZMod 7, Configuration.FanoCyclicLine)`. -/
noncomputable def fanoLineCode : Submodule (ZMod 2) (ZMod 7 → ZMod 2) :=
  incidenceLineCode (ZMod 2) (ZMod 7) Configuration.FanoCyclicLine

/-- Definitional unfolding of `fanoLineCode`. -/
theorem fanoLineCode_def :
    fanoLineCode = incidenceLineCode (ZMod 2) (ZMod 7) Configuration.FanoCyclicLine := by
  unfold fanoLineCode; rfl

private def fanoDualVec (abc : ZMod 2 × ZMod 2 × ZMod 2) (p : ZMod 7) : ZMod 2 :=
  match p.val with
  | 0 => abc.1
  | 1 => abc.2.1
  | 2 => abc.2.2
  | 3 => abc.1 + abc.2.1
  | 4 => abc.2.1 + abc.2.2
  | 5 => abc.1 + abc.2.1 + abc.2.2
  | _ => abc.1 + abc.2.2

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

private lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : b = a := by
  revert a b h; decide

private lemma dotProduct_lineCharVec_fanoCyclicLine (s : ZMod 7) (y : ZMod 7 → ZMod 2) :
    lineCharVec (ZMod 2) (ZMod 7) (⟨s⟩ : Configuration.FanoCyclicLine) ⬝ᵥ y =
      y s + y (s + 1) + y (s + 3) := by
  classical
  have hmem (p : ZMod 7) :
      p ∈ (⟨s⟩ : Configuration.FanoCyclicLine) ↔ p = s ∨ p = s + 1 ∨ p = s + 3 := by
    change p - s ∈ Configuration.fanoDiffSet ↔ p = s ∨ p = s + 1 ∨ p = s + 3
    rw [Configuration.fanoDiffSet_def, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hp
      rcases hp with h | h | h
      · left; exact sub_eq_zero.mp h
      · right; left; exact eq_add_of_sub_eq' h
      · right; right; exact eq_add_of_sub_eq' h
    · intro hp
      rcases hp with rfl | rfl | rfl <;> simp
  have hsupp : (Finset.univ.filter fun p : ZMod 7 ↦
      p ∈ (⟨s⟩ : Configuration.FanoCyclicLine)) = {s, s + 1, s + 3} := by
    ext p
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨_, hp⟩ ↦ (hmem p).mp hp, fun hp ↦ ⟨Finset.mem_univ p, (hmem p).mpr hp⟩⟩
  have hs1 : s ∉ ({s + 1, s + 3} : Finset (ZMod 7)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h0 : (1 : ZMod 7) = 0 := by linear_combination -h
      revert h0; decide
    · have h0 : (3 : ZMod 7) = 0 := by linear_combination -h
      revert h0; decide
  have h13 : s + 1 ∉ ({s + 3} : Finset (ZMod 7)) := by
    simp only [Finset.mem_singleton]
    intro h
    have h0 : (1 : ZMod 7) = 3 := add_left_cancel h
    revert h0; decide
  rw [dotProduct_lineCharVec_eq_sum_mem, hsupp, Finset.sum_insert hs1, Finset.sum_insert h13,
    Finset.sum_singleton]
  ring

private lemma fanoDualVec_mem_dual (abc : ZMod 2 × ZMod 2 × ZMod 2) :
    fanoDualVec abc ∈ Submodule.euclideanDual fanoLineCode := by
  rw [fanoLineCode_def, mem_euclideanDual_incidenceLineCode_iff]
  rintro ⟨s⟩
  rw [dotProduct_lineCharVec_fanoCyclicLine]
  rcases abc with ⟨a, b, c⟩
  fin_cases s <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma eq_fanoDualVec_of_mem_dual {y : ZMod 7 → ZMod 2}
    (hy : y ∈ Submodule.euclideanDual fanoLineCode) :
    y = fanoDualVec (y 0, y 1, y 2) := by
  rw [fanoLineCode_def, mem_euclideanDual_incidenceLineCode_iff] at hy
  have hdot (s : ZMod 7) : y s + y (s + 1) + y (s + 3) = 0 := by
    simpa only [dotProduct_lineCharVec_fanoCyclicLine] using
      hy (⟨s⟩ : Configuration.FanoCyclicLine)
  have h0 := hdot 0
  have h1 := hdot 1
  have h2 := hdot 2
  have h3 := hdot 3
  have hy3 : y 3 = y 0 + y 1 := by
    rw [show (0 : ZMod 7) + 1 = 1 by decide, show (0 : ZMod 7) + 3 = 3 by decide] at h0
    exact zmod2_eq_of_add_eq_zero h0
  have hy4 : y 4 = y 1 + y 2 := by
    rw [show (1 : ZMod 7) + 1 = 2 by decide, show (1 : ZMod 7) + 3 = 4 by decide] at h1
    exact zmod2_eq_of_add_eq_zero h1
  have hy5 : y 5 = y 0 + y 1 + y 2 := by
    rw [show (2 : ZMod 7) + 1 = 3 by decide, show (2 : ZMod 7) + 3 = 5 by decide, hy3] at h2
    exact zmod2_eq_of_add_eq_zero (by linear_combination h2)
  have hy6 : y 6 = y 0 + y 2 := by
    rw [show (3 : ZMod 7) + 1 = 4 by decide, show (3 : ZMod 7) + 3 = 6 by decide, hy3, hy4] at h3
    exact zmod2_eq_of_add_eq_zero (by linear_combination h3 - zmod2_add_self (y 1))
  funext p
  fin_cases p
  · rfl
  · rfl
  · rfl
  · exact hy3
  · exact hy4
  · exact hy5
  · exact hy6

private def euclideanDualFanoEquiv :
    Submodule.euclideanDual fanoLineCode ≃ ZMod 2 × ZMod 2 × ZMod 2 where
  toFun y := (y.1 0, y.1 1, y.1 2)
  invFun abc := ⟨fanoDualVec abc, fanoDualVec_mem_dual abc⟩
  left_inv y := Subtype.ext (eq_fanoDualVec_of_mem_dual y.2).symm
  right_inv _ := rfl

private lemma hammingNorm_fanoDualVec (abc : ZMod 2 × ZMod 2 × ZMod 2) :
    hammingNorm (fanoDualVec abc) = if abc = (0, 0, 0) then 0 else 4 := by
  rcases abc with ⟨a, b, c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- Exact cardinality `Nat.card (Submodule.euclideanDual fanoLineCode) = 8`. -/
theorem natCard_euclideanDual_fanoLineCode :
    Nat.card (Submodule.euclideanDual fanoLineCode) = 8 := by
  rw [Nat.card_congr euclideanDualFanoEquiv, Nat.card_prod, Nat.card_prod, Nat.card_zmod]

/-- Exact cardinality `Nat.card fanoLineCode = 16`. -/
theorem natCard_fanoLineCode : Nat.card fanoLineCode = 16 := by
  have hprod := Submodule.natCard_mul_natCard_euclideanDual fanoLineCode
  rw [natCard_euclideanDual_fanoLineCode, Nat.card_zmod, ZMod.card] at hprod
  omega

/-- Strength-2 dual weight vanishing for `fanoLineCode`: the Euclidean dual has no words of
Hamming weight `1` or `2`. -/
theorem weightDistribution_euclideanDual_fanoLineCode_one_two :
    (Submodule.euclideanDual fanoLineCode : Set (ZMod 7 → ZMod 2)).weightDistribution 1 = 0 ∧
      (Submodule.euclideanDual fanoLineCode : Set (ZMod 7 → ZMod 2)).weightDistribution 2 = 0 := by
  have hno (w : ℕ) (hw0 : w ≠ 0) (hw4 : w ≠ 4) :
      (Submodule.euclideanDual fanoLineCode : Set (ZMod 7 → ZMod 2)).weightDistribution w = 0 := by
    rw [Set.weightDistribution_def, Nat.card_eq_zero]
    refine Or.inl ⟨fun ⟨y, hy_dual, hy_wt⟩ ↦ ?_⟩
    rw [eq_fanoDualVec_of_mem_dual hy_dual, hammingNorm_fanoDualVec] at hy_wt
    split_ifs at hy_wt
    · exact hw0 hy_wt.symm
    · exact hw4 hy_wt.symm
  exact ⟨hno 1 (by decide) (by decide), hno 2 (by decide) (by decide)⟩

/-- Average Hamming weight of `fanoLineCode` equals `7 / 2`. -/
theorem fanoLineCode_meanWeight :
    (∑ j ∈ Finset.range 8, (j : ℚ) *
        ((fanoLineCode : Set (ZMod 7 → ZMod 2)).weightDistribution j : ℚ)) /
        (Nat.card fanoLineCode : ℚ) = 7 / 2 := by
  have hdual := weightDistribution_euclideanDual_fanoLineCode_one_two
  have hstr := macwilliams_bernoulliMeanVar_of_strengthTwo (K := ℚ) fanoLineCode hdual.1 hdual.2
  have hcard : (Nat.card fanoLineCode : ℚ) = 16 := by rw [natCard_fanoLineCode]; norm_num
  have h1 := hstr.1
  rw [Nat.card_zmod, ZMod.card, Nat.cast_ofNat, Nat.cast_ofNat, hcard] at h1
  rw [h1, hcard]
  norm_num [Krawtchouk.bernoulliMean_eq]

/-- Centered Hamming-weight variance of `fanoLineCode` equals `7 / 4`. -/
theorem fanoLineCode_weightVariance :
    (∑ j ∈ Finset.range 8, ((j : ℚ) - 7 / 2) ^ 2 *
        ((fanoLineCode : Set (ZMod 7 → ZMod 2)).weightDistribution j : ℚ)) /
        (Nat.card fanoLineCode : ℚ) = 7 / 4 := by
  have hdual := weightDistribution_euclideanDual_fanoLineCode_one_two
  have hstr := macwilliams_bernoulliMeanVar_of_strengthTwo (K := ℚ) fanoLineCode hdual.1 hdual.2
  have hcard : (Nat.card fanoLineCode : ℚ) = 16 := by rw [natCard_fanoLineCode]; norm_num
  have hμ : (7 : ℚ) * Krawtchouk.bernoulliMean (1 : ℚ) (((2 : ℚ) - 1) / (2 : ℚ)) = 7 / 2 := by
    norm_num [Krawtchouk.bernoulliMean_eq]
  have h2 := hstr.2
  rw [Nat.card_zmod, ZMod.card, Nat.cast_ofNat, Nat.cast_ofNat, hμ, hcard] at h2
  rw [h2, hcard]
  norm_num [Krawtchouk.bernoulliVar_eq]

/-- Distinct lines of the cyclic Fano plane lie at pairwise Hamming distance `4`. -/
theorem fanoLine_pairwise_hammingDist {l₁ l₂ : Configuration.FanoCyclicLine} (hne : l₁ ≠ l₂) :
    hammingDist (lineCharVec (ZMod 2) (ZMod 7) l₁) (lineCharVec (ZMod 2) (ZMod 7) l₂) = 4 := by
  have hcard : Nat.card (ZMod 7) = Nat.card Configuration.FanoCyclicLine := by
    rw [Nat.card_zmod, Configuration.CyclicLine.card_eq]
  simpa using hammingDist_lineCharVec_blockDesign (R := ZMod 2) (k := 3) (m := 1)
    hcard (by rw [Nat.card_zmod]; omega) (by rw [Nat.card_zmod]; omega) (by omega) hne

/-- The degree-1 binary Krawtchouk shell sum over all lines of the cyclic Fano plane equals `1`. -/
theorem fanoLine_krawtchouk_shellSum (l₀ : Configuration.FanoCyclicLine) :
    ∑ l : Configuration.FanoCyclicLine,
        TauCeti.krawtchouk 2 (Fintype.card (ZMod 7)) 1
          (hammingDist (lineCharVec (ZMod 2) (ZMod 7) l) (lineCharVec (ZMod 2) (ZMod 7) l₀)) =
      1 := by
  have htac := sum_krawtchouk_one_hammingDist_tactical
    (P := ZMod 7) (L := Configuration.FanoCyclicLine) (r := 3) (k := 3) l₀
  have hnorm : hammingNorm (lineCharVec (ZMod 2) (ZMod 7) l₀) = 3 := by
    rw [hammingNorm_lineCharVec,
      Configuration.IsLineRegular.pointCount_eq (P := ZMod 7) (k := 3) l₀]
  rw [htac, hnorm, Configuration.CyclicLine.fintypeCard_eq, ZMod.card,
    Krawtchouk.tauCeti_two_one (by omega)]
  norm_num

/-- In `AG(2, 2)` (`ZMod 2 × ZMod 2`), every joining line `Configuration.lineOf` has incidence
Hamming weight `2`. -/
theorem coordPlaneZModTwo_lineOf_hammingNorm {p₁ p₂ : ZMod 2 × ZMod 2} (h : p₁ ≠ p₂) :
    hammingNorm (lineCharVec (ZMod 2) (ZMod 2 × ZMod 2)
      (Configuration.lineOf (Configuration.AffinePlaneLine (ZMod 2)) h)) = 2 := by
  have : Finite (Configuration.AffinePlaneLine (ZMod 2)) :=
    Finite.of_injective
      (fun s : Configuration.AffinePlaneLine (ZMod 2) ↦ (s.1 : Set (ZMod 2 × ZMod 2)))
      SetLike.coe_injective
  rw [hammingNorm_lineCharVec_lineOf h, Configuration.affineOrder_coord_zmodTwo]

end FanoAndAffineExamples

end PaperLib.InformationTheory.Coding

end
