/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import TauCeti.MeasureTheory.Group.TypeTags

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# $D$-Sequences, $D'$-Sequences, and $D''$-Sequences in Locally Compact Groups

This module introduces the foundational notions of $D$-sequences, open/symmetric/Borel
$D$-sequences, $D'$-sequences, and $D''$-sequences on a topological group equipped with a measure
(in particular, a Haar measure on a Hausdorff locally compact abelian group), following
Hewitt–Ross (*Abstract Harmonic Analysis II*, §44.50) and Edwards–Hewitt (1965).

Both multiplicative and additive versions are provided via `@[to_additive]`, together with
complete characterization, monotonicity, doubling, scaling, Haar-measure independence,
subsequence/shift stability, `Multiplicative`-tag bridging, and concrete positive and negative
witnesses on $\mathbb{R}$.

## Main declarations

- `MeasureTheory.IsDSequence` (`MeasureTheory.IsAddDSequence`): decreasing sequences
  $\{U_k\}_{k \ge 0}$ of $\mu$-measurable subsets containing the neutral element with
  $0 < \mu(U_k) < \infty$ and uniform doubling $\mu(U_k U_k^{-1}) < C \mu(U_k)$.
- `MeasureTheory.IsBorelDSequence`, `MeasureTheory.IsOpenDSequence`,
  `MeasureTheory.IsSymmetricDSequence`: Borel, open, and symmetric $D$-sequences (and their
  additive counterparts).
- `MeasureTheory.IsDPrimeSequence` (`MeasureTheory.IsAddDPrimeSequence`): $D$-sequences shrinking
  into every neighborhood of the neutral element.
- `MeasureTheory.IsDDoublePrimeSequence` (`MeasureTheory.IsAddDDoublePrimeSequence`):
  $D'$-sequences $\{U_k\}$ paired with $\mu$-measurable $\{V_k\}$ satisfying
  $V_k V_k^{-1} \subseteq U_k$ and $\mu(U_k) \le C' \mu(V_k)$.
- `MeasureTheory.isDSequence_smul_iff`, `MeasureTheory.isDSequence_iff_of_isHaarMeasure_regular`,
  `MeasureTheory.isDSequence_iff_of_isHaarMeasure`: scaling invariance and independence of the
  choice of Haar measure (with corresponding results for $D'$- and $D''$-sequences).
- `MeasureTheory.IsDSequence.comp_mono`, `MeasureTheory.IsDPrimeSequence.comp_tendsto`,
  `MeasureTheory.IsDDoublePrimeSequence.shift`: stability under subsequences and index shifts.
- `MeasureTheory.isDSequence_multiplicative_iff`,
  `MeasureTheory.isDPrimeSequence_multiplicative_iff`,
  `MeasureTheory.isDDoublePrimeSequence_multiplicative_iff`: bridging between additive groups and
  their `Multiplicative` type tag.

## References

- E. Hewitt and K. A. Ross, *Abstract Harmonic Analysis II*, Springer, 1970, Chapter XI, §44.50.
- R. E. Edwards and E. Hewitt, *Pointwise limits for sequences of convolution operators*,
  Acta Math. **113** (1965), 181–218.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace MeasureTheory

section CoreDefs

variable {G : Type*} [Group G] [MeasurableSpace G]

/-- A sequence $\{U_k\}_{k \ge 0}$ of $\mu$-measurable subsets of a group $G$ is a **$D$-sequence**
for a measure $\mu$ if every $U_k$ contains the identity, has finite positive measure, satisfies
$U_{k+1} \subseteq U_k$, and satisfies the uniform doubling condition
$\mu(U_k U_k^{-1}) < C \mu(U_k)$ for some constant $C > 0$. -/
@[to_additive IsAddDSequence
/-- A sequence $\{U_k\}_{k \ge 0}$ of $\mu$-measurable subsets of an additive group $G$ is an
**additive $D$-sequence** for a measure $\mu$ if every $U_k$ contains $0$, has finite positive
measure, satisfies $U_{k+1} \subseteq U_k$, and satisfies the uniform doubling condition
$\mu(U_k + (-U_k)) < C \mu(U_k)$ for some constant $C > 0$. -/]
def IsDSequence (μ : Measure G) (U : ℕ → Set G) : Prop :=
  (∀ k, (1 : G) ∈ U k) ∧ (∀ k, NullMeasurableSet (U k) μ) ∧
  (∀ k, 0 < μ (U k)) ∧ (∀ k, μ (U k) < ⊤) ∧ Antitone U ∧
  ∃ C : ℝ≥0, 0 < C ∧ ∀ k, μ (U k * (U k)⁻¹) < C * μ (U k)

/-- Definitional unfolding of `MeasureTheory.IsDSequence`. -/
@[to_additive isAddDSequence_def
/-- Definitional unfolding of `MeasureTheory.IsAddDSequence`. -/]
lemma isDSequence_def (μ : Measure G) (U : ℕ → Set G) :
    IsDSequence μ U =
      ((∀ k, (1 : G) ∈ U k) ∧ (∀ k, NullMeasurableSet (U k) μ) ∧
        (∀ k, 0 < μ (U k)) ∧ (∀ k, μ (U k) < ⊤) ∧ Antitone U ∧
        ∃ C : ℝ≥0, 0 < C ∧ ∀ k, μ (U k * (U k)⁻¹) < C * μ (U k)) :=
  rfl

/-- Characterization of `MeasureTheory.IsDSequence`. -/
@[to_additive isAddDSequence_iff
/-- Characterization of `MeasureTheory.IsAddDSequence`. -/]
theorem isDSequence_iff {μ : Measure G} {U : ℕ → Set G} :
    IsDSequence μ U ↔
      (∀ k, (1 : G) ∈ U k) ∧ (∀ k, NullMeasurableSet (U k) μ) ∧
      (∀ k, 0 < μ (U k)) ∧ (∀ k, μ (U k) < ⊤) ∧ Antitone U ∧
      ∃ C : ℝ≥0, 0 < C ∧ ∀ k, μ (U k * (U k)⁻¹) < C * μ (U k) :=
  Iff.rfl

/-- Construct a $D$-sequence by checking the adjacent inclusion $U_{k+1} \subseteq U_k$. -/
@[to_additive
/-- Construct an additive $D$-sequence by checking the adjacent inclusion
$U_{k+1} \subseteq U_k$. -/]
theorem IsDSequence.mk_of_succ_subset {μ : Measure G} {U : ℕ → Set G}
    (h1 : ∀ k, (1 : G) ∈ U k) (hm : ∀ k, NullMeasurableSet (U k) μ)
    (hpos : ∀ k, 0 < μ (U k)) (htop : ∀ k, μ (U k) < ⊤)
    (hstep : ∀ k, U (k + 1) ⊆ U k)
    (hdbl : ∃ C : ℝ≥0, 0 < C ∧ ∀ k, μ (U k * (U k)⁻¹) < C * μ (U k)) :
    IsDSequence μ U :=
  ⟨h1, hm, hpos, htop, antitone_nat_of_succ_le hstep, hdbl⟩

/-- A $D$-sequence is a **Borel $D$-sequence** if every member is Borel measurable. -/
@[to_additive IsAddBorelDSequence
/-- An additive $D$-sequence is a **Borel additive $D$-sequence** if every member is Borel
measurable. -/]
def IsBorelDSequence (μ : Measure G) (U : ℕ → Set G) : Prop :=
  IsDSequence μ U ∧ ∀ k, MeasurableSet (U k)

/-- Definitional unfolding of `MeasureTheory.IsBorelDSequence`. -/
@[to_additive isAddBorelDSequence_def
/-- Definitional unfolding of `MeasureTheory.IsAddBorelDSequence`. -/]
lemma isBorelDSequence_def (μ : Measure G) (U : ℕ → Set G) :
    IsBorelDSequence μ U = (IsDSequence μ U ∧ ∀ k, MeasurableSet (U k)) :=
  rfl

/-- Characterization of `MeasureTheory.IsBorelDSequence`. -/
@[to_additive (attr := simp, grind =) isAddBorelDSequence_iff
/-- Characterization of `MeasureTheory.IsAddBorelDSequence`. -/]
theorem isBorelDSequence_iff {μ : Measure G} {U : ℕ → Set G} :
    IsBorelDSequence μ U ↔ IsDSequence μ U ∧ ∀ k, MeasurableSet (U k) :=
  Iff.rfl

/-- A $D$-sequence is **symmetric** if $U_k^{-1} = U_k$ for every $k \ge 0$. -/
@[to_additive IsAddSymmetricDSequence
/-- An additive $D$-sequence is **symmetric** if $-U_k = U_k$ for every $k \ge 0$. -/]
def IsSymmetricDSequence (μ : Measure G) (U : ℕ → Set G) : Prop :=
  IsDSequence μ U ∧ ∀ k, (U k)⁻¹ = U k

/-- Definitional unfolding of `MeasureTheory.IsSymmetricDSequence`. -/
@[to_additive isAddSymmetricDSequence_def
/-- Definitional unfolding of `MeasureTheory.IsAddSymmetricDSequence`. -/]
lemma isSymmetricDSequence_def (μ : Measure G) (U : ℕ → Set G) :
    IsSymmetricDSequence μ U = (IsDSequence μ U ∧ ∀ k, (U k)⁻¹ = U k) :=
  rfl

/-- Characterization of `MeasureTheory.IsSymmetricDSequence`. -/
@[to_additive (attr := simp, grind =) isAddSymmetricDSequence_iff
/-- Characterization of `MeasureTheory.IsAddSymmetricDSequence`. -/]
theorem isSymmetricDSequence_iff {μ : Measure G} {U : ℕ → Set G} :
    IsSymmetricDSequence μ U ↔ IsDSequence μ U ∧ ∀ k, (U k)⁻¹ = U k :=
  Iff.rfl

namespace IsDSequence

variable {μ : Measure G} {U : ℕ → Set G}

/-- Each member of a $D$-sequence contains the identity element. -/
@[to_additive
/-- Each member of an additive $D$-sequence contains $0$. -/]
theorem one_mem (hU : IsDSequence μ U) (k : ℕ) : (1 : G) ∈ U k :=
  hU.1 k

/-- Each member of a $D$-sequence is $\mu$-measurable. -/
@[to_additive
/-- Each member of an additive $D$-sequence is $\mu$-measurable. -/]
theorem nullMeasurableSet (hU : IsDSequence μ U) (k : ℕ) : NullMeasurableSet (U k) μ :=
  hU.2.1 k

/-- Each member of a $D$-sequence has strictly positive measure. -/
@[to_additive
/-- Each member of an additive $D$-sequence has strictly positive measure. -/]
theorem measure_pos (hU : IsDSequence μ U) (k : ℕ) : 0 < μ (U k) :=
  hU.2.2.1 k

/-- Each member of a $D$-sequence has finite measure. -/
@[to_additive
/-- Each member of an additive $D$-sequence has finite measure. -/]
theorem measure_lt_top (hU : IsDSequence μ U) (k : ℕ) : μ (U k) < ⊤ :=
  hU.2.2.2.1 k

/-- A $D$-sequence is antitone ($m \le n \implies U_n \subseteq U_m$). -/
@[to_additive
/-- An additive $D$-sequence is antitone ($m \le n \implies U_n \subseteq U_m$). -/]
theorem antitone (hU : IsDSequence μ U) : Antitone U :=
  hU.2.2.2.2.1

/-- Uniform doubling property of a $D$-sequence. -/
@[to_additive
/-- Uniform doubling property of an additive $D$-sequence. -/]
theorem doubling (hU : IsDSequence μ U) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ k, μ (U k * (U k)⁻¹) < C * μ (U k) :=
  hU.2.2.2.2.2

/-- Adjacent step monotonicity $U_{k+1} \subseteq U_k$ of a $D$-sequence. -/
@[to_additive
/-- Adjacent step monotonicity $U_{k+1} \subseteq U_k$ of an additive $D$-sequence. -/]
theorem succ_subset (hU : IsDSequence μ U) (k : ℕ) : U (k + 1) ⊆ U k :=
  hU.antitone (Nat.le_succ k)

/-- Each member of a $D$-sequence has nonzero measure. -/
@[to_additive
/-- Each member of an additive $D$-sequence has nonzero measure. -/]
theorem measure_ne_zero (hU : IsDSequence μ U) (k : ℕ) : μ (U k) ≠ 0 :=
  (hU.measure_pos k).ne'

/-- Each member of a $D$-sequence has measure not equal to $\infty$. -/
@[to_additive
/-- Each member of an additive $D$-sequence has measure not equal to $\infty$. -/]
theorem measure_ne_top (hU : IsDSequence μ U) (k : ℕ) : μ (U k) ≠ ⊤ :=
  (hU.measure_lt_top k).ne

/-- Since $1 \in U_k$, we have $U_k \subseteq U_k U_k^{-1}$. -/
@[to_additive
/-- Since $0 \in U_k$, we have $U_k \subseteq U_k + (-U_k)$. -/]
theorem subset_mul_inv (hU : IsDSequence μ U) (k : ℕ) : U k ⊆ U k * (U k)⁻¹ := by
  intro x hx
  exact ⟨x, hx, 1, by simpa using hU.one_mem k, by simp⟩

/-- For every $k \ge 0$ in a $D$-sequence, $0 < \mu(U_k U_k^{-1})$. -/
@[to_additive
/-- For every $k \ge 0$ in an additive $D$-sequence, $0 < \mu(U_k + (-U_k))$. -/]
theorem measure_mul_inv_pos (hU : IsDSequence μ U) (k : ℕ) : 0 < μ (U k * (U k)⁻¹) :=
  (hU.measure_pos k).trans_le (measure_mono (hU.subset_mul_inv k))

/-- For every $k \ge 0$ in a $D$-sequence, $\mu(U_k U_k^{-1}) < \infty$. -/
@[to_additive
/-- For every $k \ge 0$ in an additive $D$-sequence,
$\mu(U_k + (-U_k)) < \infty$. -/]
theorem measure_mul_inv_lt_top (hU : IsDSequence μ U) (k : ℕ) : μ (U k * (U k)⁻¹) < ⊤ := by
  obtain ⟨C, -, hC⟩ := hU.doubling
  exact (hC k).trans (ENNReal.mul_lt_top ENNReal.coe_lt_top (hU.measure_lt_top k))

/-- Any strict doubling constant $C$ for a $D$-sequence satisfies $1 < C$. -/
@[to_additive
/-- Any strict doubling constant $C$ for an additive $D$-sequence satisfies
$1 < C$. -/]
theorem one_lt_of_doubling (hU : IsDSequence μ U) {C : ℝ≥0}
    (hC : ∀ k, μ (U k * (U k)⁻¹) < C * μ (U k)) : (1 : ℝ≥0) < C := by
  have h0 : μ (U 0) < (C : ℝ≥0∞) * μ (U 0) :=
    (measure_mono (hU.subset_mul_inv 0)).trans_lt (hC 0)
  have h1 : (1 : ℝ≥0∞) * μ (U 0) < (C : ℝ≥0∞) * μ (U 0) := by simpa using h0
  have hlt : (1 : ℝ≥0∞) < (C : ℝ≥0∞) := by
    by_contra hle
    have hge : (C : ℝ≥0∞) * μ (U 0) ≤ (1 : ℝ≥0∞) * μ (U 0) := by
      gcongr
      exact not_lt.mp hle
    exact not_lt_of_ge hge h1
  exact_mod_cast hlt

end IsDSequence

/-- Equivalence between strict (`< C * μ (U k)`) and non-strict (`≤ C * μ (U k)`) doubling in
`MeasureTheory.IsDSequence`. -/
@[to_additive isAddDSequence_iff_le
/-- Equivalence between strict and non-strict doubling in `MeasureTheory.IsAddDSequence`. -/]
theorem isDSequence_iff_le {μ : Measure G} {U : ℕ → Set G} :
    IsDSequence μ U ↔
      (∀ k, (1 : G) ∈ U k) ∧ (∀ k, NullMeasurableSet (U k) μ) ∧
      (∀ k, 0 < μ (U k)) ∧ (∀ k, μ (U k) < ⊤) ∧ Antitone U ∧
      ∃ C : ℝ≥0, 0 < C ∧ ∀ k, μ (U k * (U k)⁻¹) ≤ C * μ (U k) := by
  rw [isDSequence_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hpos ↦
    and_congr_right fun htop ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨C, hCpos, hC⟩
    exact ⟨C, hCpos, fun k ↦ (hC k).le⟩
  · rintro ⟨C, hCpos, hC⟩
    refine ⟨C + 1, by positivity, fun k ↦ ?_⟩
    have hlt : (C : ℝ≥0∞) < ((C + 1 : ℝ≥0) : ℝ≥0∞) := by
      exact_mod_cast lt_add_one C
    calc
      μ (U k * (U k)⁻¹) ≤ (C : ℝ≥0∞) * μ (U k) := hC k
      _ < ((C + 1 : ℝ≥0) : ℝ≥0∞) * μ (U k) :=
        ENNReal.mul_lt_mul_left (hpos k).ne' (htop k).ne hlt

/-- Equivalence with a positive real doubling constant $C \in \mathbb{R}_{>0}$ and explicit
positivity $0 < \mu(U_k U_k^{-1}) < C \mu(U_k)$. -/
@[to_additive isAddDSequence_iff_real
/-- Equivalence with a positive real doubling constant $C \in \mathbb{R}_{>0}$ and explicit
positivity $0 < \mu(U_k + (-U_k)) < C \mu(U_k)$. -/]
theorem isDSequence_iff_real {μ : Measure G} {U : ℕ → Set G} :
    IsDSequence μ U ↔
      (∀ k, (1 : G) ∈ U k) ∧ (∀ k, NullMeasurableSet (U k) μ) ∧
      (∀ k, 0 < μ (U k)) ∧ (∀ k, μ (U k) < ⊤) ∧ Antitone U ∧
      ∃ C : ℝ, 0 < C ∧ ∀ k,
        0 < μ (U k * (U k)⁻¹) ∧ μ (U k * (U k)⁻¹) < ENNReal.ofReal C * μ (U k) := by
  constructor
  · intro hU
    obtain ⟨C, hCpos, hC⟩ := hU.doubling
    refine ⟨hU.one_mem, hU.nullMeasurableSet, hU.measure_pos, hU.measure_lt_top, hU.antitone,
      (C : ℝ), NNReal.coe_pos.mpr hCpos, fun k ↦ ⟨hU.measure_mul_inv_pos k, ?_⟩⟩
    simpa [ENNReal.ofReal_coe_nnreal] using hC k
  · rintro ⟨h1, hm, hpos, htop, hanti, C, hCpos, hC⟩
    let C' : ℝ≥0 := ⟨C, hCpos.le⟩
    refine ⟨h1, hm, hpos, htop, hanti, C', NNReal.coe_pos.mp hCpos, fun k ↦ ?_⟩
    have hEq : ENNReal.ofReal C = (C' : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hCpos.le
    rw [← hEq]
    exact (hC k).2

end CoreDefs

section TopologicalDefs

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- A $D$-sequence is **open** if every member $U_k$ is an open subset of $G$. -/
@[to_additive IsAddOpenDSequence
/-- An additive $D$-sequence is **open** if every member $U_k$ is an open subset of $G$. -/]
def IsOpenDSequence (μ : Measure G) (U : ℕ → Set G) : Prop :=
  IsDSequence μ U ∧ ∀ k, IsOpen (U k)

/-- Definitional unfolding of `MeasureTheory.IsOpenDSequence`. -/
@[to_additive isAddOpenDSequence_def
/-- Definitional unfolding of `MeasureTheory.IsAddOpenDSequence`. -/]
lemma isOpenDSequence_def (μ : Measure G) (U : ℕ → Set G) :
    IsOpenDSequence μ U = (IsDSequence μ U ∧ ∀ k, IsOpen (U k)) :=
  rfl

/-- Characterization of `MeasureTheory.IsOpenDSequence`. -/
@[to_additive (attr := simp, grind =) isAddOpenDSequence_iff
/-- Characterization of `MeasureTheory.IsAddOpenDSequence`. -/]
theorem isOpenDSequence_iff {μ : Measure G} {U : ℕ → Set G} :
    IsOpenDSequence μ U ↔ IsDSequence μ U ∧ ∀ k, IsOpen (U k) :=
  Iff.rfl

/-- Every open $D$-sequence in a space with measurable open sets is a Borel $D$-sequence. -/
@[to_additive IsAddOpenDSequence.isAddBorelDSequence
/-- Every open additive $D$-sequence in a space with measurable open sets is a Borel additive
$D$-sequence. -/]
theorem IsOpenDSequence.isBorelDSequence [OpensMeasurableSpace G] {μ : Measure G} {U : ℕ → Set G}
    (hU : IsOpenDSequence μ U) : IsBorelDSequence μ U :=
  ⟨hU.1, fun k ↦ (hU.2 k).measurableSet⟩

/-- A $D$-sequence $\{U_k\}_{k \ge 0}$ is a **$D'$-sequence** if every neighborhood $V$ of the
neutral element contains $U_k$ for some $k \ge 0$. -/
@[to_additive IsAddDPrimeSequence
/-- An additive $D$-sequence $\{U_k\}_{k \ge 0}$ is an **additive $D'$-sequence** if every
neighborhood $V$ of $0$ contains $U_k$ for some $k \ge 0$. -/]
def IsDPrimeSequence (μ : Measure G) (U : ℕ → Set G) : Prop :=
  IsDSequence μ U ∧ ∀ V ∈ 𝓝 (1 : G), ∃ k, U k ⊆ V

/-- Definitional unfolding of `MeasureTheory.IsDPrimeSequence`. -/
@[to_additive isAddDPrimeSequence_def
/-- Definitional unfolding of `MeasureTheory.IsAddDPrimeSequence`. -/]
lemma isDPrimeSequence_def (μ : Measure G) (U : ℕ → Set G) :
    IsDPrimeSequence μ U = (IsDSequence μ U ∧ ∀ V ∈ 𝓝 (1 : G), ∃ k, U k ⊆ V) :=
  rfl

/-- Characterization of `MeasureTheory.IsDPrimeSequence`. -/
@[to_additive (attr := simp, grind =) isAddDPrimeSequence_iff
/-- Characterization of `MeasureTheory.IsAddDPrimeSequence`. -/]
theorem isDPrimeSequence_iff {μ : Measure G} {U : ℕ → Set G} :
    IsDPrimeSequence μ U ↔ IsDSequence μ U ∧ ∀ V ∈ 𝓝 (1 : G), ∃ k, U k ⊆ V :=
  Iff.rfl

/-- A pair $(\{U_k\}_{k \ge 0}, \{V_k\}_{k \ge 0})$ is a **$D''$-sequence** for $\mu$ if $\{U_k\}$
is a $D'$-sequence, each $V_k$ is $\mu$-measurable with $V_k V_k^{-1} \subseteq U_k$, and there
exists $C' > 0$ such that $\mu(U_k) \le C' \mu(V_k)$ for all $k \ge 0$. -/
@[to_additive IsAddDDoublePrimeSequence
/-- A pair $(\{U_k\}_{k \ge 0}, \{V_k\}_{k \ge 0})$ is an **additive $D''$-sequence** for $\mu$ if
$\{U_k\}$ is an additive $D'$-sequence, each $V_k$ is $\mu$-measurable with
$V_k + (-V_k) \subseteq U_k$, and there exists $C' > 0$ such that $\mu(U_k) \le C' \mu(V_k)$ for
all $k \ge 0$. -/]
def IsDDoublePrimeSequence (μ : Measure G) (U V : ℕ → Set G) : Prop :=
  IsDPrimeSequence μ U ∧ (∀ k, NullMeasurableSet (V k) μ) ∧
  (∀ k, V k * (V k)⁻¹ ⊆ U k) ∧ ∃ C' : ℝ≥0, 0 < C' ∧ ∀ k, μ (U k) ≤ C' * μ (V k)

/-- Definitional unfolding of `MeasureTheory.IsDDoublePrimeSequence`. -/
@[to_additive isAddDDoublePrimeSequence_def
/-- Definitional unfolding of `MeasureTheory.IsAddDDoublePrimeSequence`. -/]
lemma isDDoublePrimeSequence_def (μ : Measure G) (U V : ℕ → Set G) :
    IsDDoublePrimeSequence μ U V =
      (IsDPrimeSequence μ U ∧ (∀ k, NullMeasurableSet (V k) μ) ∧
        (∀ k, V k * (V k)⁻¹ ⊆ U k) ∧ ∃ C' : ℝ≥0, 0 < C' ∧ ∀ k, μ (U k) ≤ C' * μ (V k)) :=
  rfl

/-- Characterization of `MeasureTheory.IsDDoublePrimeSequence`. -/
@[to_additive isAddDDoublePrimeSequence_iff
/-- Characterization of `MeasureTheory.IsAddDDoublePrimeSequence`. -/]
theorem isDDoublePrimeSequence_iff {μ : Measure G} {U V : ℕ → Set G} :
    IsDDoublePrimeSequence μ U V ↔
      IsDPrimeSequence μ U ∧ (∀ k, NullMeasurableSet (V k) μ) ∧
      (∀ k, V k * (V k)⁻¹ ⊆ U k) ∧ ∃ C' : ℝ≥0, 0 < C' ∧ ∀ k, μ (U k) ≤ C' * μ (V k) :=
  Iff.rfl

/-- Real-constant characterization of `MeasureTheory.IsDDoublePrimeSequence`. -/
@[to_additive isAddDDoublePrimeSequence_iff_real
/-- Real-constant characterization of `MeasureTheory.IsAddDDoublePrimeSequence`. -/]
theorem isDDoublePrimeSequence_iff_real {μ : Measure G} {U V : ℕ → Set G} :
    IsDDoublePrimeSequence μ U V ↔
      IsDPrimeSequence μ U ∧ (∀ k, NullMeasurableSet (V k) μ) ∧
      (∀ k, V k * (V k)⁻¹ ⊆ U k) ∧
      ∃ C' : ℝ, 0 < C' ∧ ∀ k, μ (U k) ≤ ENNReal.ofReal C' * μ (V k) := by
  rw [isDDoublePrimeSequence_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨C', hC'pos, hC'⟩
    refine ⟨(C' : ℝ), NNReal.coe_pos.mpr hC'pos, fun k ↦ ?_⟩
    simpa [ENNReal.ofReal_coe_nnreal] using hC' k
  · rintro ⟨C', hC'pos, hC'⟩
    let D' : ℝ≥0 := ⟨C', hC'pos.le⟩
    refine ⟨D', NNReal.coe_pos.mp hC'pos, fun k ↦ ?_⟩
    have hEq : ENNReal.ofReal C' = (D' : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hC'pos.le
    rw [← hEq]
    exact hC' k

namespace IsDPrimeSequence

variable {μ : Measure G} {U : ℕ → Set G}

/-- The underlying $D$-sequence of a $D'$-sequence. -/
@[to_additive IsAddDPrimeSequence.isAddDSequence
/-- The underlying additive $D$-sequence of an additive $D'$-sequence. -/]
theorem isDSequence (hU : IsDPrimeSequence μ U) : IsDSequence μ U :=
  hU.1

/-- Every neighborhood of $1$ contains $U_k$ for some $k$. -/
@[to_additive
/-- Every neighborhood of $0$ contains $U_k$ for some $k$. -/]
theorem exists_subset_nhds (hU : IsDPrimeSequence μ U) {V : Set G} (hV : V ∈ 𝓝 (1 : G)) :
    ∃ k, U k ⊆ V :=
  hU.2 V hV

/-- Every neighborhood of $1$ eventually contains $U_k$ for all sufficiently large $k$. -/
@[to_additive
/-- Every neighborhood of $0$ eventually contains $U_k$ for all sufficiently large $k$. -/]
theorem eventually_subset (hU : IsDPrimeSequence μ U) {V : Set G} (hV : V ∈ 𝓝 (1 : G)) :
    ∀ᶠ k in atTop, U k ⊆ V := by
  obtain ⟨k₀, hk₀⟩ := hU.exists_subset_nhds hV
  exact eventually_atTop.mpr ⟨k₀, fun k hk ↦ (hU.1.antitone hk).trans hk₀⟩

/-- A $D'$-sequence tends to `(𝓝 1).smallSets` along `atTop`. -/
@[to_additive
/-- An additive $D'$-sequence tends to `(𝓝 0).smallSets` along `atTop`. -/]
theorem tendsto_smallSets (hU : IsDPrimeSequence μ U) :
    Tendsto U atTop (𝓝 (1 : G)).smallSets := by
  rw [tendsto_smallSets_iff]
  intro V hV
  exact hU.eventually_subset hV

/-- An open $D'$-sequence forms a countable neighborhood basis at the identity element. -/
@[to_additive
/-- An open additive $D'$-sequence forms a countable neighborhood basis at $0$. -/]
theorem hasBasis_nhds_one_of_isOpen (hU : IsDPrimeSequence μ U) (hopen : ∀ k, IsOpen (U k)) :
    (𝓝 (1 : G)).HasBasis (fun _ : ℕ ↦ True) U := by
  refine ⟨fun V ↦ ⟨fun hV ↦ ?_, fun ⟨k, _, hk⟩ ↦ ?_⟩⟩
  · obtain ⟨k, hk⟩ := hU.exists_subset_nhds hV
    exact ⟨k, trivial, hk⟩
  · exact Filter.mem_of_superset ((hopen k).mem_nhds (hU.1.one_mem k)) hk

/-- If a topological group admits an open $D'$-sequence, then it is first countable. -/
@[to_additive
/-- If an additive topological group admits an open additive $D'$-sequence, then it is first
countable. -/]
theorem firstCountableTopology_of_isOpen [IsTopologicalGroup G] (hU : IsDPrimeSequence μ U)
    (hopen : ∀ k, IsOpen (U k)) : FirstCountableTopology G := by
  have _ : (𝓝 (1 : G)).IsCountablyGenerated :=
    (hU.hasBasis_nhds_one_of_isOpen hopen).isCountablyGenerated
  refine ⟨fun x ↦ ?_⟩
  have hmap : Filter.map (Homeomorph.mulLeft x) (𝓝 (1 : G)) = 𝓝 x := by
    simp
  rw [← hmap]
  infer_instance

end IsDPrimeSequence

namespace IsDDoublePrimeSequence

variable {μ : Measure G} {U V : ℕ → Set G}

/-- The underlying $D'$-sequence of a $D''$-sequence. -/
@[to_additive IsAddDDoublePrimeSequence.isAddDPrimeSequence
/-- The underlying additive $D'$-sequence of an additive $D''$-sequence. -/]
theorem isDPrimeSequence (hUV : IsDDoublePrimeSequence μ U V) : IsDPrimeSequence μ U :=
  hUV.1

/-- Each auxiliary set $V_k$ of a $D''$-sequence is $\mu$-measurable. -/
@[to_additive
/-- Each auxiliary set $V_k$ of an additive $D''$-sequence is $\mu$-measurable. -/]
theorem nullMeasurableSet_aux (hUV : IsDDoublePrimeSequence μ U V) (k : ℕ) :
    NullMeasurableSet (V k) μ :=
  hUV.2.1 k

/-- For every $k$, $V_k V_k^{-1} \subseteq U_k$. -/
@[to_additive
/-- For every $k$, $V_k + (-V_k) \subseteq U_k$. -/]
theorem mul_inv_subset (hUV : IsDDoublePrimeSequence μ U V) (k : ℕ) : V k * (V k)⁻¹ ⊆ U k :=
  hUV.2.2.1 k

/-- Uniform measure comparison $\mu(U_k) \le C' \mu(V_k)$ of a $D''$-sequence. -/
@[to_additive
/-- Uniform measure comparison $\mu(U_k) \le C' \mu(V_k)$ of an additive $D''$-sequence. -/]
theorem ratio_bound (hUV : IsDDoublePrimeSequence μ U V) :
    ∃ C' : ℝ≥0, 0 < C' ∧ ∀ k, μ (U k) ≤ C' * μ (V k) :=
  hUV.2.2.2

/-- In a $D''$-sequence, every auxiliary set $V_k$ has strictly positive measure. -/
@[to_additive
/-- In an additive $D''$-sequence, every auxiliary set $V_k$ has strictly positive measure. -/]
theorem measure_aux_pos (hUV : IsDDoublePrimeSequence μ U V) (k : ℕ) : 0 < μ (V k) := by
  obtain ⟨C', -, hC'⟩ := hUV.ratio_bound
  by_contra h
  have h0 : μ (V k) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h)
  have hU0 : μ (U k) ≤ 0 := by simpa [h0] using hC' k
  exact (hUV.isDPrimeSequence.1.measure_pos k).not_ge hU0

/-- In a $D''$-sequence for a right-invariant measure, every auxiliary set $V_k$ has finite
measure. -/
@[to_additive
/-- In an additive $D''$-sequence for a right-invariant measure, every auxiliary set $V_k$ has
finite measure. -/]
theorem measure_aux_lt_top [MeasurableMul G] [μ.IsMulRightInvariant]
    (hUV : IsDDoublePrimeSequence μ U V) (k : ℕ) : μ (V k) < ⊤ := by
  have hne : (V k).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact (hUV.measure_aux_pos k).ne' (by simp [hemp])
  obtain ⟨v, hv⟩ := hne
  have hsub : (fun x ↦ x * v⁻¹) '' V k ⊆ U k := by
    rintro _ ⟨x, hx, rfl⟩
    exact hUV.mul_inv_subset k ⟨x, hx, v⁻¹, Set.inv_mem_inv.mpr hv, rfl⟩
  have heq : μ ((fun x ↦ x * v⁻¹) '' V k) = μ (V k) := by
    have hpre : (fun x ↦ x * v⁻¹) '' V k = (fun x ↦ x * v) ⁻¹' V k := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx, fun hy ↦ ⟨y * v, hy, by simp⟩⟩
    rw [hpre, measure_preimage_mul_right]
  exact heq ▸ (measure_mono hsub).trans_lt (hUV.isDPrimeSequence.1.measure_lt_top k)

end IsDDoublePrimeSequence

end TopologicalDefs

/-! ### Scaling invariance and independence of the choice of Haar measure -/

section ScalingAndHaar

variable {G : Type*} [Group G] [MeasurableSpace G]

/-- Scaling a measure by a nonzero nonnegative scalar preserves $D$-sequences. -/
@[to_additive isAddDSequence_smul_iff
/-- Scaling a measure by a nonzero nonnegative scalar preserves additive $D$-sequences. -/]
theorem isDSequence_smul_iff {μ : Measure G} {U : ℕ → Set G} {c : ℝ≥0} (hc : c ≠ 0) :
    IsDSequence (c • μ) U ↔ IsDSequence μ U := by
  have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc
  have hctop : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  simp only [isDSequence_iff, smul_apply, ENNReal.smul_def, smul_eq_mul]
  refine and_congr_right fun _ ↦ ?_
  refine and_congr (forall_congr' fun k ↦ nullMeasurableSet_smul_measure_iff hc0) ?_
  refine and_congr ?_ (and_congr ?_ (and_congr_right fun _ ↦ ?_))
  · refine forall_congr' fun k ↦ ?_
    rw [pos_iff_ne_zero, pos_iff_ne_zero, mul_ne_zero_iff, and_iff_right hc0]
  · refine forall_congr' fun k ↦ ?_
    rw [ENNReal.mul_lt_top_iff]
    constructor
    · rintro (⟨-, h⟩ | h | h)
      · exact h
      · exact absurd h hc0
      · simp [h]
    · intro h
      exact Or.inl ⟨ENNReal.coe_lt_top, h⟩
  · refine exists_congr fun C ↦ and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
    rw [mul_left_comm (C : ℝ≥0∞) (c : ℝ≥0∞) (μ (U k)),
      mul_comm (c : ℝ≥0∞) (μ (U k * (U k)⁻¹)),
      mul_comm (c : ℝ≥0∞) ((C : ℝ≥0∞) * μ (U k))]
    exact ⟨fun h ↦ lt_of_mul_lt_mul_right' h,
      fun h ↦ ENNReal.mul_lt_mul_left hc0 hctop h⟩

/-- Scaling a measure by a nonzero nonnegative scalar preserves Borel $D$-sequences. -/
@[to_additive isAddBorelDSequence_smul_iff
/-- Scaling a measure by a nonzero nonnegative scalar preserves Borel additive $D$-sequences. -/]
theorem isBorelDSequence_smul_iff {μ : Measure G} {U : ℕ → Set G} {c : ℝ≥0} (hc : c ≠ 0) :
    IsBorelDSequence (c • μ) U ↔ IsBorelDSequence μ U := by
  simp only [isBorelDSequence_iff, isDSequence_smul_iff hc]

/-- Scaling a measure by a nonzero nonnegative scalar preserves symmetric $D$-sequences. -/
@[to_additive isAddSymmetricDSequence_smul_iff
/-- Scaling a measure by a nonzero nonnegative scalar preserves symmetric additive
$D$-sequences. -/]
theorem isSymmetricDSequence_smul_iff {μ : Measure G} {U : ℕ → Set G} {c : ℝ≥0} (hc : c ≠ 0) :
    IsSymmetricDSequence (c • μ) U ↔ IsSymmetricDSequence μ U := by
  simp only [isSymmetricDSequence_iff, isDSequence_smul_iff hc]

section TopologicalScaling

variable [TopologicalSpace G]

/-- Scaling a measure by a nonzero nonnegative scalar preserves open $D$-sequences. -/
@[to_additive isAddOpenDSequence_smul_iff
/-- Scaling a measure by a nonzero nonnegative scalar preserves open additive $D$-sequences. -/]
theorem isOpenDSequence_smul_iff {μ : Measure G} {U : ℕ → Set G} {c : ℝ≥0} (hc : c ≠ 0) :
    IsOpenDSequence (c • μ) U ↔ IsOpenDSequence μ U := by
  simp only [isOpenDSequence_iff, isDSequence_smul_iff hc]

/-- Scaling a measure by a nonzero nonnegative scalar preserves $D'$-sequences. -/
@[to_additive isAddDPrimeSequence_smul_iff
/-- Scaling a measure by a nonzero nonnegative scalar preserves additive $D'$-sequences. -/]
theorem isDPrimeSequence_smul_iff {μ : Measure G} {U : ℕ → Set G} {c : ℝ≥0} (hc : c ≠ 0) :
    IsDPrimeSequence (c • μ) U ↔ IsDPrimeSequence μ U := by
  simp only [isDPrimeSequence_iff, isDSequence_smul_iff hc]

/-- Scaling a measure by a nonzero nonnegative scalar preserves $D''$-sequences. -/
@[to_additive isAddDDoublePrimeSequence_smul_iff
/-- Scaling a measure by a nonzero nonnegative scalar preserves additive $D''$-sequences. -/]
theorem isDDoublePrimeSequence_smul_iff {μ : Measure G} {U V : ℕ → Set G} {c : ℝ≥0} (hc : c ≠ 0) :
    IsDDoublePrimeSequence (c • μ) U V ↔ IsDDoublePrimeSequence μ U V := by
  have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc
  have hctop : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  rw [isDDoublePrimeSequence_iff, isDDoublePrimeSequence_iff, isDPrimeSequence_smul_iff hc]
  simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
  refine and_congr_right fun _ ↦
    and_congr (forall_congr' fun k ↦ nullMeasurableSet_smul_measure_iff hc0)
      (and_congr_right fun _ ↦ exists_congr fun C' ↦ and_congr_right fun _ ↦
        forall_congr' fun k ↦ ?_)
  rw [mul_left_comm (C' : ℝ≥0∞) (c : ℝ≥0∞) (μ (V k)),
    ENNReal.mul_le_mul_iff_right hc0 hctop]

end TopologicalScaling

section HaarIndependence

variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [BorelSpace G]

/-- Independence of the choice of regular Haar measure for $D$-sequences. -/
@[to_additive isAddDSequence_iff_of_isAddHaarMeasure_regular
/-- Independence of the choice of regular additive Haar measure for additive $D$-sequences. -/]
theorem isDSequence_iff_of_isHaarMeasure_regular (μ μ' : Measure G) [μ.IsHaarMeasure]
    [μ'.IsHaarMeasure] [μ.Regular] [μ'.Regular] {U : ℕ → Set G} :
    IsDSequence μ' U ↔ IsDSequence μ U := by
  rw [Measure.isMulLeftInvariant_eq_smul_of_regular μ' μ]
  exact isDSequence_smul_iff (Measure.haarScalarFactor_pos_of_isHaarMeasure μ' μ).ne'

/-- Independence of the choice of regular Haar measure for $D'$-sequences. -/
@[to_additive isAddDPrimeSequence_iff_of_isAddHaarMeasure_regular
/-- Independence of the choice of regular additive Haar measure for additive $D'$-sequences. -/]
theorem isDPrimeSequence_iff_of_isHaarMeasure_regular (μ μ' : Measure G) [μ.IsHaarMeasure]
    [μ'.IsHaarMeasure] [μ.Regular] [μ'.Regular] {U : ℕ → Set G} :
    IsDPrimeSequence μ' U ↔ IsDPrimeSequence μ U := by
  simp only [isDPrimeSequence_iff, isDSequence_iff_of_isHaarMeasure_regular μ μ']

/-- Independence of the choice of regular Haar measure for $D''$-sequences. -/
@[to_additive isAddDDoublePrimeSequence_iff_of_isAddHaarMeasure_regular
/-- Independence of the choice of regular additive Haar measure for additive $D''$-sequences. -/]
theorem isDDoublePrimeSequence_iff_of_isHaarMeasure_regular (μ μ' : Measure G) [μ.IsHaarMeasure]
    [μ'.IsHaarMeasure] [μ.Regular] [μ'.Regular] {U V : ℕ → Set G} :
    IsDDoublePrimeSequence μ' U V ↔ IsDDoublePrimeSequence μ U V := by
  rw [Measure.isMulLeftInvariant_eq_smul_of_regular μ' μ]
  exact isDDoublePrimeSequence_smul_iff (Measure.haarScalarFactor_pos_of_isHaarMeasure μ' μ).ne'

/-- Independence of the choice of Haar measure for $D$-sequences in a second-countable locally
compact group. -/
@[to_additive isAddDSequence_iff_of_isAddHaarMeasure
/-- Independence of the choice of additive Haar measure for additive $D$-sequences in a
second-countable locally compact group. -/]
theorem isDSequence_iff_of_isHaarMeasure [SecondCountableTopology G] (μ μ' : Measure G)
    [μ.IsHaarMeasure] [μ'.IsHaarMeasure] {U : ℕ → Set G} :
    IsDSequence μ' U ↔ IsDSequence μ U :=
  isDSequence_iff_of_isHaarMeasure_regular μ μ'

/-- Independence of the choice of Haar measure for $D'$-sequences in a second-countable locally
compact group. -/
@[to_additive isAddDPrimeSequence_iff_of_isAddHaarMeasure
/-- Independence of the choice of additive Haar measure for additive $D'$-sequences in a
second-countable locally compact group. -/]
theorem isDPrimeSequence_iff_of_isHaarMeasure [SecondCountableTopology G] (μ μ' : Measure G)
    [μ.IsHaarMeasure] [μ'.IsHaarMeasure] {U : ℕ → Set G} :
    IsDPrimeSequence μ' U ↔ IsDPrimeSequence μ U :=
  isDPrimeSequence_iff_of_isHaarMeasure_regular μ μ'

/-- Independence of the choice of Haar measure for $D''$-sequences in a second-countable locally
compact group. -/
@[to_additive isAddDDoublePrimeSequence_iff_of_isAddHaarMeasure
/-- Independence of the choice of additive Haar measure for additive $D''$-sequences in a
second-countable locally compact group. -/]
theorem isDDoublePrimeSequence_iff_of_isHaarMeasure [SecondCountableTopology G] (μ μ' : Measure G)
    [μ.IsHaarMeasure] [μ'.IsHaarMeasure] {U V : ℕ → Set G} :
    IsDDoublePrimeSequence μ' U V ↔ IsDDoublePrimeSequence μ U V :=
  isDDoublePrimeSequence_iff_of_isHaarMeasure_regular μ μ'

end HaarIndependence

end ScalingAndHaar

/-! ### Subsequences and index shifts -/

section Subsequences

variable {G : Type*} [Group G] [MeasurableSpace G] {μ : Measure G} {U V : ℕ → Set G}

/-- Composing a $D$-sequence with any monotone map $\varphi : \mathbb{N} \to \mathbb{N}$ yields a
$D$-sequence with the same doubling constant. -/
@[to_additive
/-- Composing an additive $D$-sequence with any monotone map $\varphi : \mathbb{N} \to \mathbb{N}$
yields an additive $D$-sequence. -/]
theorem IsDSequence.comp_mono (hU : IsDSequence μ U) {φ : ℕ → ℕ} (hφ : Monotone φ) :
    IsDSequence μ (U ∘ φ) := by
  obtain ⟨C, hCpos, hC⟩ := hU.doubling
  exact ⟨fun k ↦ hU.one_mem (φ k), fun k ↦ hU.nullMeasurableSet (φ k),
    fun k ↦ hU.measure_pos (φ k), fun k ↦ hU.measure_lt_top (φ k),
    hU.antitone.comp_monotone hφ, ⟨C, hCpos, fun k ↦ hC (φ k)⟩⟩

/-- Shifting a $D$-sequence by $k_0 \in \mathbb{N}$ yields a $D$-sequence. -/
@[to_additive
/-- Shifting an additive $D$-sequence by $k_0 \in \mathbb{N}$ yields an additive
$D$-sequence. -/]
theorem IsDSequence.shift (hU : IsDSequence μ U) (k₀ : ℕ) :
    IsDSequence μ (fun k ↦ U (k + k₀)) :=
  hU.comp_mono (fun _ _ h ↦ Nat.add_le_add_right h k₀)

section TopologicalSubsequences

variable [TopologicalSpace G]

/-- Composing a $D'$-sequence with a monotone map tending to $\infty$ yields a $D'$-sequence. -/
@[to_additive
/-- Composing an additive $D'$-sequence with a monotone map tending to $\infty$ yields an additive
$D'$-sequence. -/]
theorem IsDPrimeSequence.comp_tendsto (hU : IsDPrimeSequence μ U) {φ : ℕ → ℕ}
    (hφ : Monotone φ) (htend : Tendsto φ atTop atTop) :
    IsDPrimeSequence μ (U ∘ φ) := by
  refine ⟨hU.1.comp_mono hφ, fun W hW ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ := hU.exists_subset_nhds hW
  obtain ⟨m, hm⟩ := (tendsto_atTop.mp htend k₀).exists
  exact ⟨m, (hU.1.antitone hm).trans hk₀⟩

/-- Shifting a $D'$-sequence by $k_0 \in \mathbb{N}$ yields a $D'$-sequence. -/
@[to_additive
/-- Shifting an additive $D'$-sequence by $k_0 \in \mathbb{N}$ yields an additive
$D'$-sequence. -/]
theorem IsDPrimeSequence.shift (hU : IsDPrimeSequence μ U) (k₀ : ℕ) :
    IsDPrimeSequence μ (fun k ↦ U (k + k₀)) :=
  hU.comp_tendsto (fun _ _ h ↦ Nat.add_le_add_right h k₀) (tendsto_add_atTop_nat k₀)

/-- Composing a $D''$-sequence with a monotone map tending to $\infty$ yields a $D''$-sequence. -/
@[to_additive
/-- Composing an additive $D''$-sequence with a monotone map tending to $\infty$ yields an additive
$D''$-sequence. -/]
theorem IsDDoublePrimeSequence.comp_tendsto (hUV : IsDDoublePrimeSequence μ U V) {φ : ℕ → ℕ}
    (hφ : Monotone φ) (htend : Tendsto φ atTop atTop) :
    IsDDoublePrimeSequence μ (U ∘ φ) (V ∘ φ) := by
  obtain ⟨C', hC'pos, hC'⟩ := hUV.ratio_bound
  exact ⟨hUV.isDPrimeSequence.comp_tendsto hφ htend,
    fun k ↦ hUV.nullMeasurableSet_aux (φ k),
    fun k ↦ hUV.mul_inv_subset (φ k),
    ⟨C', hC'pos, fun k ↦ hC' (φ k)⟩⟩

/-- Shifting a $D''$-sequence by $k_0 \in \mathbb{N}$ yields a $D''$-sequence. -/
@[to_additive
/-- Shifting an additive $D''$-sequence by $k_0 \in \mathbb{N}$ yields an additive
$D''$-sequence. -/]
theorem IsDDoublePrimeSequence.shift (hUV : IsDDoublePrimeSequence μ U V) (k₀ : ℕ) :
    IsDDoublePrimeSequence μ (fun k ↦ U (k + k₀)) (fun k ↦ V (k + k₀)) :=
  hUV.comp_tendsto (fun _ _ h ↦ Nat.add_le_add_right h k₀) (tendsto_add_atTop_nat k₀)

end TopologicalSubsequences

end Subsequences

/-! ### Bridging between additive groups and `Multiplicative` -/

section MultiplicativeBridge

private lemma preimage_toAdd_mul_inv {G : Type*} [AddGroup G] (s : Set G) :
    (Multiplicative.toAdd ⁻¹' s) * (Multiplicative.toAdd ⁻¹' s)⁻¹ =
      Multiplicative.toAdd ⁻¹' (s + -s) := by
  ext x
  simp only [Set.mem_mul, Set.mem_inv, Set.mem_preimage, Set.mem_add, Set.mem_neg]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨Multiplicative.toAdd a, ha, Multiplicative.toAdd b, by simpa using hb, by simp⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    refine ⟨Multiplicative.ofAdd a, by simpa using ha, Multiplicative.ofAdd b,
      by simpa using hb, ?_⟩
    exact Multiplicative.toAdd.injective (by simpa using hab)

private def measurableEquivMultiplicative {G : Type*} [MeasurableSpace G] :
    G ≃ᵐ Multiplicative G where
  toEquiv := Multiplicative.ofAdd
  measurable_toFun _ h := h
  measurable_invFun _ h := h

private lemma map_ofAdd_apply {G : Type*} [MeasurableSpace G] (μ : Measure G) (s : Set G) :
    (μ.map Multiplicative.ofAdd) (Multiplicative.toAdd ⁻¹' s) = μ s := by
  have hcoe : (⇑(measurableEquivMultiplicative (G := G)) : G → Multiplicative G) =
      Multiplicative.ofAdd := rfl
  rw [← hcoe, (measurableEquivMultiplicative (G := G)).map_apply, hcoe]
  rfl

private lemma nullMeasurableSet_preimage_toAdd_iff {G : Type*} [MeasurableSpace G]
    {μ : Measure G} {s : Set G} :
    NullMeasurableSet (Multiplicative.toAdd ⁻¹' s) (μ.map Multiplicative.ofAdd) ↔
      NullMeasurableSet s μ := by
  constructor
  · rintro ⟨t, ht, hst⟩
    refine ⟨Multiplicative.ofAdd ⁻¹' t, ht, ?_⟩
    rw [ae_eq_set] at hst ⊢
    have h1 : s \ Multiplicative.ofAdd ⁻¹' t =
        Multiplicative.ofAdd ⁻¹' (Multiplicative.toAdd ⁻¹' s \ t) := by ext x; simp
    have h2 : Multiplicative.ofAdd ⁻¹' t \ s =
        Multiplicative.ofAdd ⁻¹' (t \ Multiplicative.toAdd ⁻¹' s) := by ext x; simp
    have hpre : ∀ u : Set (Multiplicative G),
        μ (Multiplicative.ofAdd ⁻¹' u) = (μ.map Multiplicative.ofAdd) u := fun u ↦ by
      have hu : u = Multiplicative.toAdd ⁻¹' (Multiplicative.ofAdd ⁻¹' u) := by ext y; simp
      conv_rhs => rw [hu]
      exact (map_ofAdd_apply μ _).symm
    exact ⟨by rw [h1, hpre]; exact hst.1, by rw [h2, hpre]; exact hst.2⟩
  · rintro ⟨t, ht, hst⟩
    refine ⟨Multiplicative.toAdd ⁻¹' t, ht, ?_⟩
    rw [ae_eq_set] at hst ⊢
    have h1 : Multiplicative.toAdd ⁻¹' s \ Multiplicative.toAdd ⁻¹' t =
        Multiplicative.toAdd ⁻¹' (s \ t) := rfl
    have h2 : Multiplicative.toAdd ⁻¹' t \ Multiplicative.toAdd ⁻¹' s =
        Multiplicative.toAdd ⁻¹' (t \ s) := rfl
    rw [h1, h2, map_ofAdd_apply, map_ofAdd_apply]
    exact hst

variable {G : Type*} [AddGroup G] [MeasurableSpace G]

/-- An additive $D$-sequence on $G$ is the same as a multiplicative $D$-sequence on
`Multiplicative G` for the pushed-forward measure `μ.map Multiplicative.ofAdd`. -/
theorem isDSequence_multiplicative_iff {μ : Measure G} {U : ℕ → Set G} :
    IsDSequence (μ.map Multiplicative.ofAdd) (fun k ↦ Multiplicative.toAdd ⁻¹' U k) ↔
      IsAddDSequence μ U := by
  rw [isDSequence_iff, isAddDSequence_iff]
  simp_rw [preimage_toAdd_mul_inv, map_ofAdd_apply, nullMeasurableSet_preimage_toAdd_iff]
  rfl

/-- An additive $D'$-sequence on $G$ is the same as a multiplicative $D'$-sequence on
`Multiplicative G` for the pushed-forward measure `μ.map Multiplicative.ofAdd`. -/
theorem isDPrimeSequence_multiplicative_iff [TopologicalSpace G] {μ : Measure G} {U : ℕ → Set G} :
    IsDPrimeSequence (μ.map Multiplicative.ofAdd) (fun k ↦ Multiplicative.toAdd ⁻¹' U k) ↔
      IsAddDPrimeSequence μ U := by
  rw [isDPrimeSequence_iff, isAddDPrimeSequence_iff, isDSequence_multiplicative_iff]
  rfl

/-- An additive $D''$-sequence on $G$ is the same as a multiplicative $D''$-sequence on
`Multiplicative G` for the pushed-forward measure `μ.map Multiplicative.ofAdd`. -/
theorem isDDoublePrimeSequence_multiplicative_iff [TopologicalSpace G] {μ : Measure G}
    {U V : ℕ → Set G} :
    IsDDoublePrimeSequence (μ.map Multiplicative.ofAdd)
        (fun k ↦ Multiplicative.toAdd ⁻¹' U k) (fun k ↦ Multiplicative.toAdd ⁻¹' V k) ↔
      IsAddDDoublePrimeSequence μ U V := by
  rw [isDDoublePrimeSequence_iff, isAddDDoublePrimeSequence_iff,
    isDPrimeSequence_multiplicative_iff]
  simp_rw [preimage_toAdd_mul_inv, map_ofAdd_apply, nullMeasurableSet_preimage_toAdd_iff]
  rfl

end MultiplicativeBridge

/-! ### Concrete positive and negative benchmark witnesses on $\mathbb{R}$ -/

section Witnesses

/-- The constant sequence of open intervals $(-1, 1)$ is an open symmetric additive $D$-sequence
on $\mathbb{R}$ for Lebesgue measure. -/
theorem isAddDSequence_const_Ioo_real :
    IsAddDSequence (volume : Measure ℝ) (fun _ ↦ Ioo (-1 : ℝ) 1) := by
  refine IsAddDSequence.mk_of_succ_subset (fun _ ↦ by norm_num)
    (fun _ ↦ measurableSet_Ioo.nullMeasurableSet)
    (fun _ ↦ by rw [Real.volume_Ioo]; norm_num)
    (fun _ ↦ by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
    (fun _ ↦ Subset.rfl)
    ⟨3, by norm_num, fun _ ↦ ?_⟩
  have hsub : Ioo (-1 : ℝ) 1 + -Ioo (-1 : ℝ) 1 ⊆ Ioo (-2 : ℝ) 2 := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [Set.mem_neg] at hb
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  calc
    volume (Ioo (-1 : ℝ) 1 + -Ioo (-1 : ℝ) 1) ≤ volume (Ioo (-2 : ℝ) 2) := measure_mono hsub
    _ = ENNReal.ofReal 4 := by rw [Real.volume_Ioo]; norm_num
    _ < (3 : ℝ≥0) * ENNReal.ofReal 2 := by
      rw [show ((3 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    _ = (3 : ℝ≥0) * volume (Ioo (-1 : ℝ) 1) := by rw [Real.volume_Ioo]; norm_num

/-- The constant sequence $(-1, 1)$ is not an additive $D'$-sequence on $\mathbb{R}$, separating
$D$-sequences from $D'$-sequences. -/
theorem not_isAddDPrimeSequence_const_Ioo_real :
    ¬ IsAddDPrimeSequence (volume : Measure ℝ) (fun _ ↦ Ioo (-1 : ℝ) 1) := by
  intro h
  obtain ⟨_, hk⟩ := h.exists_subset_nhds (Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1 / 2))
  have hmem : (3 / 4 : ℝ) ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := hk (by norm_num)
  norm_num at hmem

/-- The constant sequence `Set.univ` fails finiteness and is not an additive $D$-sequence on
$\mathbb{R}$. -/
theorem not_isAddDSequence_univ_real :
    ¬ IsAddDSequence (volume : Measure ℝ) (fun _ ↦ (univ : Set ℝ)) := by
  intro h
  have hlt := h.measure_lt_top 0
  simp at hlt

/-- The constant singleton `{0}` fails positivity and is not an additive $D$-sequence on
$\mathbb{R}$. -/
theorem not_isAddDSequence_singleton_zero_real :
    ¬ IsAddDSequence (volume : Measure ℝ) (fun _ ↦ ({0} : Set ℝ)) := by
  intro h
  have hpos := h.measure_pos 0
  simp at hpos

end Witnesses

end MeasureTheory
