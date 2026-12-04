module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Separated Nested Structures: Basic Definitions and Compactness

Definitions of general Separated Nested Structures (SNS) in $\mathbb{R}$ and their limit sets,
together with basic interval-endpoint accessors, metric-to-Lebesgue length coincidences,
level-shift invariance of the limit set, compactness, and nonemptiness.

A separated nested structure is a sequence $\mathcal{I} = (\mathcal{I}_n)_{n \ge 0}$ of finite
nonempty collections of closed intervals $[a, b] \subseteq \mathbb{R}$ ($a \le b$) that are
pairwise interior-disjoint at each level, uniquely nested into the preceding level, and minimal in
having at least one child at the next level. Its limit set is
$$E(\mathcal{I}) := \bigcap_{n = 0}^{\infty} \bigcup_{I \in \mathcal{I}_n} I
  = \bigcap_{n = 1}^{\infty} \bigcup_{I \in \mathcal{I}_n} I.$$

## Main declarations

- `MeasureTheory.IsSeparatedNestedStructure`, `MeasureTheory.isSeparatedNestedStructure_def`,
  `MeasureTheory.isSeparatedNestedStructure_iff`
- `MeasureTheory.IsSeparatedNestedStructure.exists_Icc`,
  `MeasureTheory.IsSeparatedNestedStructure.finite`,
  `MeasureTheory.IsSeparatedNestedStructure.nonempty`,
  `MeasureTheory.IsSeparatedNestedStructure.disjoint_interior`,
  `MeasureTheory.IsSeparatedNestedStructure.existsUnique_parent`,
  `MeasureTheory.IsSeparatedNestedStructure.exists_child`
- `MeasureTheory.IsSeparatedNestedStructure.eq_Icc_sInf_sSup`,
  `MeasureTheory.IsSeparatedNestedStructure.volume_toReal_eq_diam`,
  `MeasureTheory.IsSeparatedNestedStructure.volume_toReal_eq_sSup_sub_sInf`,
  `MeasureTheory.IsSeparatedNestedStructure.diam_eq_sSup_sub_sInf`,
  `MeasureTheory.IsSeparatedNestedStructure.iUnion_succ_subset`
- `MeasureTheory.snsLimitSet`, `MeasureTheory.snsLimitSet_def`,
  `MeasureTheory.snsLimitSet_eq_iInter_ge_one`, `MeasureTheory.snsLimitSet_eq_iInter_succ`,
  `MeasureTheory.isCompact_snsLimitSet`, `MeasureTheory.nonempty_snsLimitSet`
-/

public section

namespace MeasureTheory

open Set
open scoped ENNReal

section Definitions

/-- A sequence of collections $\mathcal{I} : \mathbb{N} \to \mathcal{P}(\mathcal{P}(\mathbb{R}))$
is a **Separated Nested Structure** (SNS) if every level $\mathcal{I}_n$ is a finite nonempty set
of closed intervals $[a, b]$ ($a \le b$) whose interiors are pairwise disjoint, every interval in
$\mathcal{I}_{n+1}$ is contained in a unique interval of $\mathcal{I}_n$, and every interval of
$\mathcal{I}_n$ contains at least one interval of $\mathcal{I}_{n+1}$. -/
def IsSeparatedNestedStructure (ℐ : ℕ → Set (Set ℝ)) : Prop :=
  (∀ n I, I ∈ ℐ n → ∃ a b : ℝ, a ≤ b ∧ I = Set.Icc a b) ∧
    (∀ n, (ℐ n).Finite ∧ (ℐ n).Nonempty) ∧
    (∀ n, ∀ I ∈ ℐ n, ∀ J ∈ ℐ n, I ≠ J → interior I ∩ interior J = ∅) ∧
    (∀ n, ∀ I ∈ ℐ (n + 1), ∃! J ∈ ℐ n, I ⊆ J) ∧
    (∀ n, ∀ J ∈ ℐ n, ∃ I ∈ ℐ (n + 1), I ⊆ J)

/-- Definitional unfolding of `MeasureTheory.IsSeparatedNestedStructure`. -/
lemma isSeparatedNestedStructure_def (ℐ : ℕ → Set (Set ℝ)) :
    IsSeparatedNestedStructure ℐ =
      ((∀ n I, I ∈ ℐ n → ∃ a b : ℝ, a ≤ b ∧ I = Set.Icc a b) ∧
        (∀ n, (ℐ n).Finite ∧ (ℐ n).Nonempty) ∧
        (∀ n, ∀ I ∈ ℐ n, ∀ J ∈ ℐ n, I ≠ J → interior I ∩ interior J = ∅) ∧
        (∀ n, ∀ I ∈ ℐ (n + 1), ∃! J ∈ ℐ n, I ⊆ J) ∧
        (∀ n, ∀ J ∈ ℐ n, ∃ I ∈ ℐ (n + 1), I ⊆ J)) := by rfl

/-- Membership-level equivalence for `MeasureTheory.IsSeparatedNestedStructure`. -/
@[simp, grind =]
lemma isSeparatedNestedStructure_iff {ℐ : ℕ → Set (Set ℝ)} :
    IsSeparatedNestedStructure ℐ ↔
      (∀ n I, I ∈ ℐ n → ∃ a b : ℝ, a ≤ b ∧ I = Set.Icc a b) ∧
        (∀ n, (ℐ n).Finite ∧ (ℐ n).Nonempty) ∧
        (∀ n, ∀ I ∈ ℐ n, ∀ J ∈ ℐ n, I ≠ J → interior I ∩ interior J = ∅) ∧
        (∀ n, ∀ I ∈ ℐ (n + 1), ∃! J ∈ ℐ n, I ⊆ J) ∧
        (∀ n, ∀ J ∈ ℐ n, ∃ I ∈ ℐ (n + 1), I ⊆ J) := by rfl

/-- The limit set $E(\mathcal{I}) := \bigcap_{n = 0}^{\infty} \bigcup_{I \in \mathcal{I}_n} I$
associated to a level-indexed interval family $\mathcal{I}$. -/
def snsLimitSet (ℐ : ℕ → Set (Set ℝ)) : Set ℝ :=
  ⋂ n : ℕ, ⋃ I ∈ ℐ n, I

/-- Definitional unfolding of `MeasureTheory.snsLimitSet`. -/
lemma snsLimitSet_def (ℐ : ℕ → Set (Set ℝ)) :
    snsLimitSet ℐ = ⋂ n : ℕ, ⋃ I ∈ ℐ n, I := by rfl

/-- Membership characterization for `MeasureTheory.snsLimitSet`. -/
@[simp, grind =]
lemma mem_snsLimitSet {ℐ : ℕ → Set (Set ℝ)} {x : ℝ} :
    x ∈ snsLimitSet ℐ ↔ ∀ n : ℕ, ∃ I ∈ ℐ n, x ∈ I := by
  simp [snsLimitSet_def]

/-- Every level-$n$ set of a separated nested structure is a closed bounded interval $[a, b]$
with $a \le b$. -/
lemma IsSeparatedNestedStructure.exists_Icc {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) (n : ℕ) {I : Set ℝ} (hI : I ∈ ℐ n) :
    ∃ a b : ℝ, a ≤ b ∧ I = Set.Icc a b :=
  hℐ.1 n I hI

/-- Every level $\mathcal{I}_n$ of a separated nested structure is finite. -/
lemma IsSeparatedNestedStructure.finite {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) (n : ℕ) : (ℐ n).Finite :=
  (hℐ.2.1 n).1

/-- Every level $\mathcal{I}_n$ of a separated nested structure is nonempty. -/
lemma IsSeparatedNestedStructure.nonempty {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) (n : ℕ) : (ℐ n).Nonempty :=
  (hℐ.2.1 n).2

/-- Distinct intervals at the same level of a separated nested structure have disjoint
interiors. -/
lemma IsSeparatedNestedStructure.disjoint_interior {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) (n : ℕ) {I J : Set ℝ}
    (hI : I ∈ ℐ n) (hJ : J ∈ ℐ n) (hne : I ≠ J) :
    interior I ∩ interior J = ∅ :=
  hℐ.2.2.1 n I hI J hJ hne

/-- Every interval at level $n + 1$ of a separated nested structure is contained in a unique
interval at level $n$. -/
lemma IsSeparatedNestedStructure.existsUnique_parent {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) (n : ℕ) {I : Set ℝ} (hI : I ∈ ℐ (n + 1)) :
    ∃! J ∈ ℐ n, I ⊆ J :=
  hℐ.2.2.2.1 n I hI

/-- Every interval at level $n$ of a separated nested structure contains at least one interval at
level $n + 1$. -/
lemma IsSeparatedNestedStructure.exists_child {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) (n : ℕ) {J : Set ℝ} (hJ : J ∈ ℐ n) :
    ∃ I ∈ ℐ (n + 1), I ⊆ J :=
  hℐ.2.2.2.2 n J hJ

/-- Every interval $I \in \mathcal{I}_n$ in a separated nested structure satisfies
$\inf I \le \sup I$ and $I = [\inf I, \sup I]$. -/
lemma IsSeparatedNestedStructure.eq_Icc_sInf_sSup {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) {n : ℕ} {I : Set ℝ} (hI : I ∈ ℐ n) :
    sInf I ≤ sSup I ∧ I = Set.Icc (sInf I) (sSup I) := by
  obtain ⟨a, b, hab, rfl⟩ := hℐ.exists_Icc n hI
  rw [csInf_Icc hab, csSup_Icc hab]
  exact ⟨hab, rfl⟩

/-- For every interval $I \in \mathcal{I}_n$ of a separated nested structure, its Lebesgue length
equals its metric diameter. -/
lemma IsSeparatedNestedStructure.volume_toReal_eq_diam {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) {n : ℕ} {I : Set ℝ} (hI : I ∈ ℐ n) :
    (volume I).toReal = Metric.diam I := by
  obtain ⟨a, b, hab, rfl⟩ := hℐ.exists_Icc n hI
  rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), Real.diam_Icc hab]

/-- For every interval $I \in \mathcal{I}_n$ of a separated nested structure, its Lebesgue length
equals $\sup I - \inf I$. -/
lemma IsSeparatedNestedStructure.volume_toReal_eq_sSup_sub_sInf {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) {n : ℕ} {I : Set ℝ} (hI : I ∈ ℐ n) :
    (volume I).toReal = sSup I - sInf I := by
  obtain ⟨a, b, hab, rfl⟩ := hℐ.exists_Icc n hI
  rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), csSup_Icc hab, csInf_Icc hab]

/-- For every interval $I \in \mathcal{I}_n$ of a separated nested structure, its metric diameter
equals $\sup I - \inf I$. -/
lemma IsSeparatedNestedStructure.diam_eq_sSup_sub_sInf {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) {n : ℕ} {I : Set ℝ} (hI : I ∈ ℐ n) :
    Metric.diam I = sSup I - sInf I := by
  rw [← hℐ.volume_toReal_eq_diam hI, hℐ.volume_toReal_eq_sSup_sub_sInf hI]

/-- The level unions $\bigcup_{I \in \mathcal{I}_n} I$ form a decreasing sequence of sets. -/
lemma IsSeparatedNestedStructure.iUnion_succ_subset {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) (n : ℕ) :
    (⋃ I ∈ ℐ (n + 1), I) ⊆ ⋃ J ∈ ℐ n, J := by
  intro x hx
  simp only [Set.mem_iUnion, exists_prop] at hx ⊢
  obtain ⟨I, hI, hxI⟩ := hx
  obtain ⟨J, ⟨hJ, hIJ⟩, -⟩ := hℐ.existsUnique_parent n hI
  exact ⟨J, hJ, hIJ hxI⟩

/-- For a separated nested structure, intersecting from $n = 0$ agrees with intersecting over all
$n \ge 1$. -/
theorem snsLimitSet_eq_iInter_ge_one {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) :
    snsLimitSet ℐ = ⋂ n : ℕ, ⋂ (_ : 1 ≤ n), ⋃ I ∈ ℐ n, I := by
  ext x
  simp only [snsLimitSet_def, Set.mem_iInter]
  refine ⟨fun hx n _ ↦ hx n, fun hx n ↦ ?_⟩
  rcases n with _ | n
  · exact hℐ.iUnion_succ_subset 0 (hx 1 le_rfl)
  · exact hx (n + 1) (Nat.succ_pos n)

/-- For a separated nested structure, `MeasureTheory.snsLimitSet` equals the shifted intersection
$\bigcap_{n = 0}^{\infty} \bigcup_{I \in \mathcal{I}_{n+1}} I$. -/
theorem snsLimitSet_eq_iInter_succ {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) :
    snsLimitSet ℐ = ⋂ n : ℕ, ⋃ I ∈ ℐ (n + 1), I := by
  rw [snsLimitSet_eq_iInter_ge_one hℐ]
  ext x
  simp only [Set.mem_iInter]
  refine ⟨fun hx n ↦ hx (n + 1) (Nat.succ_pos n), fun hx n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact hx k

private lemma isCompact_biUnion_level {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) (n : ℕ) :
    IsCompact (⋃ I ∈ ℐ n, I) := by
  refine (hℐ.finite n).isCompact_biUnion fun I hI ↦ ?_
  obtain ⟨a, b, _, rfl⟩ := hℐ.exists_Icc n hI
  exact isCompact_Icc

private lemma nonempty_biUnion_level {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) (n : ℕ) :
    (⋃ I ∈ ℐ n, I).Nonempty := by
  obtain ⟨I, hI⟩ := hℐ.nonempty n
  obtain ⟨a, b, hab, rfl⟩ := hℐ.exists_Icc n hI
  exact ⟨a, Set.mem_biUnion hI (Set.left_mem_Icc.mpr hab)⟩

/-- The limit set of a separated nested structure is compact in $\mathbb{R}$. -/
theorem isCompact_snsLimitSet {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) : IsCompact (snsLimitSet ℐ) := by
  rw [snsLimitSet_def]
  exact IsCompact.of_isClosed_subset (isCompact_biUnion_level hℐ 0)
    (isClosed_iInter fun n ↦ (isCompact_biUnion_level hℐ n).isClosed) (Set.iInter_subset _ 0)

/-- The limit set of a separated nested structure is nonempty. -/
theorem nonempty_snsLimitSet {ℐ : ℕ → Set (Set ℝ)}
    (hℐ : IsSeparatedNestedStructure ℐ) : (snsLimitSet ℐ).Nonempty := by
  rw [snsLimitSet_def]
  exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n ↦ ⋃ I ∈ ℐ n, I)
    (fun n ↦ hℐ.iUnion_succ_subset n)
    (fun n ↦ nonempty_biUnion_level hℐ n)
    (isCompact_biUnion_level hℐ 0)
    (fun n ↦ (isCompact_biUnion_level hℐ n).isClosed)

end Definitions

end MeasureTheory
