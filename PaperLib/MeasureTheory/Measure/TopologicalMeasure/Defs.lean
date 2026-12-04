module

public import PaperLib.Topology.Sets.SolidSets.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Topological Measures: Definitions, Basic Properties, and Finite Additivity Criteria

This module develops topological measures on topological spaces and compact Hausdorff spaces:
`PaperLib.MeasureTheory.IsTopologicalMeasure`, `PaperLib.MeasureTheory.IsCompactFinite`,
`PaperLib.MeasureTheory.IsCompactTopologicalMeasure`, regularity and partial-additivity predicates,
monotonicity, $\tau$-smoothness, arbitrary open additivity, finite additivity criteria, Wheeler's
and Grubb's compact characterizations, and the Dirac topological measure witness. All results in
this module are proved under standard Lean axioms.

## Main definitions

- `PaperLib.MeasureTheory.IsInnerCompactRegular`, `PaperLib.MeasureTheory.IsOuterOpenRegular`,
  `PaperLib.MeasureTheory.AddOnDisjointCompacts`, `PaperLib.MeasureTheory.AddOnDisjointOpens`,
  `PaperLib.MeasureTheory.AddCompactInOpen`: regularity and finite-additivity predicates.
- `PaperLib.MeasureTheory.IsTopologicalMeasure`, `PaperLib.MeasureTheory.IsCompactFinite`,
  `PaperLib.MeasureTheory.IsCompactTopologicalMeasure`: core topological measure definitions.
- `PaperLib.MeasureTheory.diracTopologicalMeasure`,
  `PaperLib.MeasureTheory.diracCompactTopologicalMeasure`: Dirac topological measure witnesses.

## Main results

- `PaperLib.MeasureTheory.IsTopologicalMeasure.mono`,
  `PaperLib.MeasureTheory.IsTopologicalMeasure.empty`,
  `PaperLib.MeasureTheory.IsTopologicalMeasure.iSup_eq_of_directed_isOpen`,
  `PaperLib.MeasureTheory.IsTopologicalMeasure.iSup_eq_of_monotone_isOpen`,
  `PaperLib.MeasureTheory.IsTopologicalMeasure.tsum_eq_of_pairwiseDisjoint_isOpen`,
  `PaperLib.MeasureTheory.IsTopologicalMeasure.add_le_of_isOpen_disjoint_isCompact`,
  `PaperLib.MeasureTheory.IsCompactFinite.lt_top_of_isBoundedOpenOrCompact`,
  `PaperLib.MeasureTheory.IsTopologicalMeasure.lt_top_univ_iff`: basic structural properties.
- `PaperLib.MeasureTheory.IsInnerCompactRegular.addOnDisjointOpens`,
  `PaperLib.MeasureTheory.IsOuterOpenRegular.addOnDisjointCompacts`,
  `PaperLib.MeasureTheory.addOnDisjointOpens_iff_addOnDisjointCompacts`,
  `PaperLib.MeasureTheory.isTopologicalMeasure_of_addCompactInOpen`,
  `PaperLib.MeasureTheory.isTopologicalMeasure_of_compactSpace`: finite-additivity criteria.
- `PaperLib.MeasureTheory.isCompactTopologicalMeasure_iff_isTopologicalMeasure`,
  `PaperLib.MeasureTheory.isCompactTopologicalMeasure_iff_wheeler`,
  `PaperLib.MeasureTheory.addOnOpenOrClosed_iff_grubb_open`,
  `PaperLib.MeasureTheory.addOnOpenOrClosed_iff_grubb_closed`,
  `PaperLib.MeasureTheory.isCompactTopologicalMeasure_iff_grubb_open`,
  `PaperLib.MeasureTheory.isCompactTopologicalMeasure_iff_grubb_closed`,
  `PaperLib.MeasureTheory.isTopologicalMeasure_iff_grubb_open_of_lt_top`,
  `PaperLib.MeasureTheory.isTopologicalMeasure_iff_grubb_closed_of_lt_top`:
  compact characterizations.
- `PaperLib.MeasureTheory.isTopologicalMeasure_diracTopologicalMeasure`,
  `PaperLib.MeasureTheory.isCompactFinite_diracTopologicalMeasure`,
  `PaperLib.MeasureTheory.isCompactTopologicalMeasure_diracCompactTopologicalMeasure`,
  `PaperLib.MeasureTheory.isTopologicalMeasure_diracTopologicalMeasure_real`:
  Dirac witness theorems.

## References

- V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007,
  doi:10.1007/978-3-540-34514-5.
- D. L. Cohn, *Measure Theory*, 2nd ed., Springer New York, 2013,
  doi:10.1007/978-1-4614-6956-8.
- J. F. Aarnes, *Quasi-states and quasi-measures*, Advances in Mathematics (1991),
  doi:10.1016/0001-8708(91)90035-6.
- J. P. Boardman, *Quasi-Measures on Completely Regular Spaces*, Rocky Mountain Journal of
  Mathematics (1997), doi:10.1216/rmjm/1181071922.
- D. J. Grubb and T. LaBerge, *Additivity of quasi-measures*, Proceedings of the American
  Mathematical Society (1998), doi:10.1090/s0002-9939-98-04494-3.
-/

public section

open PaperLib.TopologicalSpace TopologicalSpace Set Filter Function
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

/-! ### Regularity, partial additivity, and topological measure definitions -/

private lemma union_compl_eq_compl_left {X : Type*} {A B : Set X} (hdisj : Disjoint A B) :
    A ∪ (A ∪ B)ᶜ = Bᶜ := by
  ext x
  exact ⟨fun hx ↦ hx.elim (fun hxA hxB ↦ disjoint_left.mp hdisj hxA hxB)
      (fun hxn hxB ↦ hxn (Or.inr hxB)),
    fun hxB ↦ by_cases (fun hxA : x ∈ A ↦ Or.inl hxA)
      fun hxA ↦ Or.inr (fun hxAB ↦ hxAB.elim hxA hxB)⟩

section Defs

variable {X : Type*} [TopologicalSpace X] {μ : Set X → ℝ≥0∞} {ν : Set X → ℝ≥0}
  {A B K U F : Set X}

/-- Inner compact regularity on open sets `(TM2)`:
$\mu(U) = \sup_{K \subseteq U,\, K \text{ compact}} \mu(K)$. -/
@[expose] def IsInnerCompactRegular (μ : Set X → ℝ≥0∞) : Prop :=
  ∀ U : Set X, IsOpen U → μ U = ⨆ (K : Set X) (_ : IsCompact K ∧ K ⊆ U), μ K

lemma isInnerCompactRegular_def (μ : Set X → ℝ≥0∞) : IsInnerCompactRegular μ =
    (∀ U : Set X, IsOpen U → μ U = ⨆ (K : Set X) (_ : IsCompact K ∧ K ⊆ U), μ K) := rfl

@[grind =] theorem isInnerCompactRegular_iff : IsInnerCompactRegular μ ↔
    ∀ U : Set X, IsOpen U → μ U = ⨆ (K : Set X) (_ : IsCompact K ∧ K ⊆ U), μ K := Iff.rfl

/-- Applying `PaperLib.MeasureTheory.IsInnerCompactRegular` to an open set. -/
theorem IsInnerCompactRegular.eq_iSup (hμ : IsInnerCompactRegular μ) (hU : IsOpen U) :
    μ U = ⨆ (K : Set X) (_ : IsCompact K ∧ K ⊆ U), μ K := hμ U hU

/-- Under `(TM2)`, $\mu(K) \le \mu(U)$ for compact $K \subseteq U$ with $U$ open. -/
theorem IsInnerCompactRegular.le_of_isCompact_subset_isOpen (hμ : IsInnerCompactRegular μ)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) : μ K ≤ μ U := by
  rw [hμ U hU]; exact le_iSup₂ (f := fun C (_ : IsCompact C ∧ C ⊆ U) ↦ μ C) K ⟨hK, hKU⟩

/-- An inner compact regular set function is monotone on open subsets. -/
theorem IsInnerCompactRegular.monotoneOn_isOpen (hμ : IsInnerCompactRegular μ) :
    MonotoneOn μ {U : Set X | IsOpen U} := fun U hU V hV hUV ↦ by
  rw [hμ U hU, hμ V hV]
  exact iSup₂_le fun K ⟨hK, hKU⟩ ↦
    le_iSup₂ (f := fun C (_ : IsCompact C ∧ C ⊆ V) ↦ μ C) K ⟨hK, hKU.trans hUV⟩

/-- Outer open regularity on closed sets `(TM3)`:
$\mu(F) = \inf_{F \subseteq U,\, U \text{ open}} \mu(U)$. -/
@[expose] def IsOuterOpenRegular (μ : Set X → ℝ≥0∞) : Prop :=
  ∀ F : Set X, IsClosed F → μ F = ⨅ (U : Set X) (_ : IsOpen U ∧ F ⊆ U), μ U

lemma isOuterOpenRegular_def (μ : Set X → ℝ≥0∞) : IsOuterOpenRegular μ =
    (∀ F : Set X, IsClosed F → μ F = ⨅ (U : Set X) (_ : IsOpen U ∧ F ⊆ U), μ U) := rfl

@[grind =] theorem isOuterOpenRegular_iff : IsOuterOpenRegular μ ↔
    ∀ F : Set X, IsClosed F → μ F = ⨅ (U : Set X) (_ : IsOpen U ∧ F ⊆ U), μ U := Iff.rfl

/-- Applying `PaperLib.MeasureTheory.IsOuterOpenRegular` to a closed set. -/
theorem IsOuterOpenRegular.eq_iInf (hμ : IsOuterOpenRegular μ) (hF : IsClosed F) :
    μ F = ⨅ (U : Set X) (_ : IsOpen U ∧ F ⊆ U), μ U := hμ F hF

/-- Under `(TM3)`, $\mu(F) \le \mu(U)$ for closed $F \subseteq U$ with $U$ open. -/
theorem IsOuterOpenRegular.le_of_isClosed_subset_isOpen (hμ : IsOuterOpenRegular μ)
    (hF : IsClosed F) (hU : IsOpen U) (hFU : F ⊆ U) : μ F ≤ μ U := by
  rw [hμ F hF]; exact iInf₂_le U ⟨hU, hFU⟩

/-- An outer open regular set function is monotone on closed subsets. -/
theorem IsOuterOpenRegular.monotoneOn_isClosed (hμ : IsOuterOpenRegular μ) :
    MonotoneOn μ {F : Set X | IsClosed F} := fun F hF G hG hFG ↦ by
  rw [hμ F hF, hμ G hG]
  exact le_iInf₂ fun U ⟨hU, hGU⟩ ↦
    iInf₂_le (f := fun W (_ : IsOpen W ∧ F ⊆ W) ↦ μ W) U ⟨hU, hFG.trans hGU⟩

/-- Monotonicity on `PaperLib.TopologicalSpace.IsOpenOrClosed` from `(TM2)` and `(TM3)`. -/
theorem mono_of_isInnerCompactRegular_isOuterOpenRegular (h2 : IsInnerCompactRegular μ)
    (h3 : IsOuterOpenRegular μ) (hA : IsOpenOrClosed A) (hB : IsOpenOrClosed B)
    (hAB : A ⊆ B) : μ A ≤ μ B := by
  rcases isOpenOrClosed_iff.mp hA with hAo | hAc <;>
    rcases isOpenOrClosed_iff.mp hB with hBo | hBc
  · exact h2.monotoneOn_isOpen hAo hBo hAB
  · rw [h3 B hBc]; exact le_iInf₂ fun U ⟨hU, hBU⟩ ↦ h2.monotoneOn_isOpen hAo hU (hAB.trans hBU)
  · exact h3.le_of_isClosed_subset_isOpen hAc hBo hAB
  · exact h3.monotoneOn_isClosed hAc hBc hAB

/-- Additivity of $\mu$ on disjoint pairs of compact subsets. -/
@[expose] def AddOnDisjointCompacts (μ : Set X → ℝ≥0∞) : Prop :=
  ∀ K C : Set X, IsCompact K → IsCompact C → Disjoint K C → μ (K ∪ C) = μ K + μ C

lemma addOnDisjointCompacts_def (μ : Set X → ℝ≥0∞) : AddOnDisjointCompacts μ =
    (∀ K C : Set X, IsCompact K → IsCompact C → Disjoint K C → μ (K ∪ C) = μ K + μ C) := rfl

@[grind =] theorem addOnDisjointCompacts_iff : AddOnDisjointCompacts μ ↔
    ∀ K C : Set X, IsCompact K → IsCompact C → Disjoint K C → μ (K ∪ C) = μ K + μ C := Iff.rfl

/-- Applying `PaperLib.MeasureTheory.AddOnDisjointCompacts` to a disjoint compact pair. -/
theorem AddOnDisjointCompacts.add (hμ : AddOnDisjointCompacts μ) {K C : Set X} (hK : IsCompact K)
    (hC : IsCompact C) (hKC : Disjoint K C) : μ (K ∪ C) = μ K + μ C := hμ K C hK hC hKC

/-- Additivity of $\mu$ on disjoint pairs of open subsets. -/
@[expose] def AddOnDisjointOpens (μ : Set X → ℝ≥0∞) : Prop :=
  ∀ U V : Set X, IsOpen U → IsOpen V → Disjoint U V → μ (U ∪ V) = μ U + μ V

lemma addOnDisjointOpens_def (μ : Set X → ℝ≥0∞) : AddOnDisjointOpens μ =
    (∀ U V : Set X, IsOpen U → IsOpen V → Disjoint U V → μ (U ∪ V) = μ U + μ V) := rfl

@[grind =] theorem addOnDisjointOpens_iff : AddOnDisjointOpens μ ↔
    ∀ U V : Set X, IsOpen U → IsOpen V → Disjoint U V → μ (U ∪ V) = μ U + μ V := Iff.rfl

/-- Applying `PaperLib.MeasureTheory.AddOnDisjointOpens` to a disjoint open pair. -/
theorem AddOnDisjointOpens.add (hμ : AddOnDisjointOpens μ) {U V : Set X} (hU : IsOpen U)
    (hV : IsOpen V) (hUV : Disjoint U V) : μ (U ∪ V) = μ U + μ V := hμ U V hU hV hUV

/-- Compact-in-open additivity: $\mu(U) = \mu(K) + \mu(U \setminus K)$ for compact $K \subseteq U$
open. -/
@[expose] def AddCompactInOpen (μ : Set X → ℝ≥0∞) : Prop :=
  ∀ K U : Set X, IsCompact K → IsOpen U → K ⊆ U → μ U = μ K + μ (U \ K)

lemma addCompactInOpen_def (μ : Set X → ℝ≥0∞) : AddCompactInOpen μ =
    (∀ K U : Set X, IsCompact K → IsOpen U → K ⊆ U → μ U = μ K + μ (U \ K)) := rfl

@[grind =] theorem addCompactInOpen_iff : AddCompactInOpen μ ↔
    ∀ K U : Set X, IsCompact K → IsOpen U → K ⊆ U → μ U = μ K + μ (U \ K) := Iff.rfl

/-- Applying `PaperLib.MeasureTheory.AddCompactInOpen` to $K \subseteq U$. -/
theorem AddCompactInOpen.add (hμ : AddCompactInOpen μ) {K U : Set X} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) : μ U = μ K + μ (U \ K) := hμ K U hK hU hKU

/-- A set function $\mu : \mathcal{P}(X) \to [0, \infty]$ is a *topological measure* on $X$ if it
is finitely additive on compatible `IsOpenOrCompact` pairs, inner compact regular on open sets,
outer open regular on closed sets, and finite on at least one `IsOpenOrClosed` set. -/
@[expose] def IsTopologicalMeasure (μ : Set X → ℝ≥0∞) : Prop :=
  (∀ A B : Set X, IsOpenOrCompact A → IsOpenOrCompact B → IsOpenOrCompact (A ∪ B) →
    Disjoint A B → μ (A ∪ B) = μ A + μ B) ∧
  (∀ U : Set X, IsOpen U → μ U = ⨆ (K : Set X) (_ : IsCompact K ∧ K ⊆ U), μ K) ∧
  (∀ F : Set X, IsClosed F → μ F = ⨅ (U : Set X) (_ : IsOpen U ∧ F ⊆ U), μ U) ∧
  (∃ A : Set X, IsOpenOrClosed A ∧ μ A < ⊤)

lemma isTopologicalMeasure_def (μ : Set X → ℝ≥0∞) : IsTopologicalMeasure μ =
    ((∀ A B : Set X, IsOpenOrCompact A → IsOpenOrCompact B → IsOpenOrCompact (A ∪ B) →
      Disjoint A B → μ (A ∪ B) = μ A + μ B) ∧
    (∀ U : Set X, IsOpen U → μ U = ⨆ (K : Set X) (_ : IsCompact K ∧ K ⊆ U), μ K) ∧
    (∀ F : Set X, IsClosed F → μ F = ⨅ (U : Set X) (_ : IsOpen U ∧ F ⊆ U), μ U) ∧
    (∃ A : Set X, IsOpenOrClosed A ∧ μ A < ⊤)) := rfl

@[grind =] theorem isTopologicalMeasure_iff : IsTopologicalMeasure μ ↔
    (∀ A B : Set X, IsOpenOrCompact A → IsOpenOrCompact B → IsOpenOrCompact (A ∪ B) →
      Disjoint A B → μ (A ∪ B) = μ A + μ B) ∧
    (∀ U : Set X, IsOpen U → μ U = ⨆ (K : Set X) (_ : IsCompact K ∧ K ⊆ U), μ K) ∧
    (∀ F : Set X, IsClosed F → μ F = ⨅ (U : Set X) (_ : IsOpen U ∧ F ⊆ U), μ U) ∧
    (∃ A : Set X, IsOpenOrClosed A ∧ μ A < ⊤) := Iff.rfl

/-- Finite additivity on compatible open-or-compact pairs for a topological measure. -/
theorem IsTopologicalMeasure.add_of_isOpenOrCompact (hμ : IsTopologicalMeasure μ)
    (hA : IsOpenOrCompact A) (hB : IsOpenOrCompact B) (hAB : IsOpenOrCompact (A ∪ B))
    (hdisj : Disjoint A B) : μ (A ∪ B) = μ A + μ B := hμ.1 A B hA hB hAB hdisj

/-- A topological measure is inner compact regular on open sets (`TM2`). -/
theorem IsTopologicalMeasure.isInnerCompactRegular (hμ : IsTopologicalMeasure μ) :
    IsInnerCompactRegular μ := hμ.2.1

/-- Inner compact regularity formula for a topological measure on an open set. -/
theorem IsTopologicalMeasure.eq_iSup_isCompact (hμ : IsTopologicalMeasure μ) (hU : IsOpen U) :
    μ U = ⨆ (K : Set X) (_ : IsCompact K ∧ K ⊆ U), μ K := hμ.2.1 U hU

/-- The inner compact regularity supremum on an open set equals `sSup` of the image set. -/
theorem IsTopologicalMeasure.eq_sSup_isCompact (hμ : IsTopologicalMeasure μ) (hU : IsOpen U) :
    μ U = sSup (μ '' {K : Set X | IsCompact K ∧ K ⊆ U}) := by
  rw [hμ.eq_iSup_isCompact hU, sSup_image]; rfl

/-- A topological measure is outer open regular on closed sets (`TM3`). -/
theorem IsTopologicalMeasure.isOuterOpenRegular (hμ : IsTopologicalMeasure μ) :
    IsOuterOpenRegular μ := hμ.2.2.1

/-- Outer open regularity formula for a topological measure on a closed set. -/
theorem IsTopologicalMeasure.eq_iInf_isOpen (hμ : IsTopologicalMeasure μ) (hF : IsClosed F) :
    μ F = ⨅ (U : Set X) (_ : IsOpen U ∧ F ⊆ U), μ U := hμ.2.2.1 F hF

/-- The outer open regularity infimum on a closed set equals `sInf` of the image set. -/
theorem IsTopologicalMeasure.eq_sInf_isOpen (hμ : IsTopologicalMeasure μ) (hF : IsClosed F) :
    μ F = sInf (μ '' {U : Set X | IsOpen U ∧ F ⊆ U}) := by
  rw [hμ.eq_iInf_isOpen hF, sInf_image]; rfl

/-- A topological measure is finite on at least one open-or-closed set. -/
theorem IsTopologicalMeasure.exists_lt_top (hμ : IsTopologicalMeasure μ) :
    ∃ A : Set X, IsOpenOrClosed A ∧ μ A < ⊤ := hμ.2.2.2

/-- A topological measure is additive on disjoint compact subsets. -/
theorem IsTopologicalMeasure.addOnDisjointCompacts (hμ : IsTopologicalMeasure μ) :
    AddOnDisjointCompacts μ := fun _ _ hK hC hKC ↦
  hμ.add_of_isOpenOrCompact (isOpenOrCompact_of_isCompact hK) (isOpenOrCompact_of_isCompact hC)
    (isOpenOrCompact_of_isCompact (hK.union hC)) hKC

/-- A topological measure is additive on disjoint open subsets. -/
theorem IsTopologicalMeasure.addOnDisjointOpens (hμ : IsTopologicalMeasure μ) :
    AddOnDisjointOpens μ := fun _ _ hU hV hUV ↦
  hμ.add_of_isOpenOrCompact (isOpenOrCompact_of_isOpen hU) (isOpenOrCompact_of_isOpen hV)
    (isOpenOrCompact_of_isOpen (hU.union hV)) hUV

/-- A topological measure satisfies compact-in-open additivity in a Hausdorff space. -/
theorem IsTopologicalMeasure.addCompactInOpen [T2Space X] (hμ : IsTopologicalMeasure μ) :
    AddCompactInOpen μ := fun K U hK hU hKU ↦ by
  have heq : K ∪ (U \ K) = U := union_sdiff_cancel hKU
  have hadd := hμ.add_of_isOpenOrCompact (isOpenOrCompact_of_isCompact hK)
    (isOpenOrCompact_of_isOpen (hU.sdiff hK.isClosed))
    (by rw [heq]; exact isOpenOrCompact_of_isOpen hU) disjoint_sdiff_self_right
  rwa [heq] at hadd

/-- A set function $\mu : \mathcal{P}(X) \to [0, \infty]$ is *compact-finite* if $\mu(K) < \infty$
for every compact $K \subseteq X$. -/
@[expose] def IsCompactFinite (μ : Set X → ℝ≥0∞) : Prop := ∀ K : Set X, IsCompact K → μ K < ⊤

lemma isCompactFinite_def (μ : Set X → ℝ≥0∞) :
    IsCompactFinite μ = (∀ K : Set X, IsCompact K → μ K < ⊤) := rfl

@[grind =] theorem isCompactFinite_iff :
    IsCompactFinite μ ↔ ∀ K : Set X, IsCompact K → μ K < ⊤ := Iff.rfl

/-- A compact-finite set function is finite on every compact subset. -/
theorem IsCompactFinite.lt_top_of_isCompact (hcf : IsCompactFinite μ) (hK : IsCompact K) :
    μ K < ⊤ := hcf K hK

/-- A real-valued set function $\nu : \mathcal{P}(X) \to [0, \infty)$ is a *compact topological
measure* if it is finitely additive on compatible `IsOpenOrClosed` pairs and inner closed regular
on open sets. -/
@[expose] def IsCompactTopologicalMeasure (ν : Set X → ℝ≥0) : Prop :=
  (∀ A B : Set X, IsOpenOrClosed A → IsOpenOrClosed B → IsOpenOrClosed (A ∪ B) →
    Disjoint A B → ν (A ∪ B) = ν A + ν B) ∧
  (∀ U : Set X, IsOpen U → ν U = ⨆ (C : Set X) (_ : IsClosed C ∧ C ⊆ U), ν C)

lemma isCompactTopologicalMeasure_def (ν : Set X → ℝ≥0) : IsCompactTopologicalMeasure ν =
    ((∀ A B : Set X, IsOpenOrClosed A → IsOpenOrClosed B → IsOpenOrClosed (A ∪ B) →
      Disjoint A B → ν (A ∪ B) = ν A + ν B) ∧
    (∀ U : Set X, IsOpen U → ν U = ⨆ (C : Set X) (_ : IsClosed C ∧ C ⊆ U), ν C)) := rfl

@[grind =] theorem isCompactTopologicalMeasure_iff : IsCompactTopologicalMeasure ν ↔
    (∀ A B : Set X, IsOpenOrClosed A → IsOpenOrClosed B → IsOpenOrClosed (A ∪ B) →
      Disjoint A B → ν (A ∪ B) = ν A + ν B) ∧
    (∀ U : Set X, IsOpen U → ν U = ⨆ (C : Set X) (_ : IsClosed C ∧ C ⊆ U), ν C) := Iff.rfl

/-- Finite additivity on compatible open-or-closed pairs for a compact topological measure. -/
theorem IsCompactTopologicalMeasure.add_of_isOpenOrClosed (hν : IsCompactTopologicalMeasure ν)
    (hA : IsOpenOrClosed A) (hB : IsOpenOrClosed B) (hAB : IsOpenOrClosed (A ∪ B))
    (hdisj : Disjoint A B) : ν (A ∪ B) = ν A + ν B := hν.1 A B hA hB hAB hdisj

/-- Inner closed regularity formula for a compact topological measure on an open set. -/
theorem IsCompactTopologicalMeasure.eq_iSup_isClosed (hν : IsCompactTopologicalMeasure ν)
    (hU : IsOpen U) : ν U = ⨆ (C : Set X) (_ : IsClosed C ∧ C ⊆ U), ν C := hν.2 U hU

/-- For a compact topological measure, $\nu(C) \le \nu(U)$ whenever closed $C \subseteq U$ open. -/
theorem IsCompactTopologicalMeasure.le_of_isClosed_subset_isOpen
    (hν : IsCompactTopologicalMeasure ν) {C U : Set X} (hC : IsClosed C) (hU : IsOpen U)
    (hCU : C ⊆ U) : ν C ≤ ν U := by
  have heq : C ∪ (U \ C) = U := union_sdiff_cancel hCU
  have hadd := hν.add_of_isOpenOrClosed (isOpenOrClosed_of_isClosed hC)
    (isOpenOrClosed_of_isOpen (hU.sdiff hC))
    (by rw [heq]; exact isOpenOrClosed_of_isOpen hU) disjoint_sdiff_self_right
  rw [heq] at hadd; exact le_self_add.trans_eq hadd.symm

/-- The supremum family $\{ \nu(C) : C \text{ closed},\; C \subseteq U \}$ for a compact
topological measure is bounded above in $\mathbb{R}_{\ge 0}$ by $\nu(U)$. -/
theorem IsCompactTopologicalMeasure.bddAbove_isClosed_subset
    (hν : IsCompactTopologicalMeasure ν) {U : Set X} (hU : IsOpen U) :
    BddAbove (⋃ C : Set X, range fun (_ : IsClosed C ∧ C ⊆ U) ↦ ν C) := by
  refine ⟨ν U, ?_⟩; rintro _ ⟨_, ⟨C, rfl⟩, ⟨hC, rfl⟩⟩
  exact hν.le_of_isClosed_subset_isOpen hC.1 hU hC.2

end Defs

/-! ### Basic properties of topological measures -/

section BasicProperties

variable {X : Type*} [TopologicalSpace X] {μ : Set X → ℝ≥0∞} {A B K U V : Set X}

/-- **Monotonicity**: a topological measure is monotone on
`PaperLib.TopologicalSpace.IsOpenOrClosed`. -/
theorem IsTopologicalMeasure.mono (hμ : IsTopologicalMeasure μ) (hA : IsOpenOrClosed A)
    (hB : IsOpenOrClosed B) (hAB : A ⊆ B) : μ A ≤ μ B :=
  mono_of_isInnerCompactRegular_isOuterOpenRegular hμ.isInnerCompactRegular
    hμ.isOuterOpenRegular hA hB hAB

/-- Monotonicity of a topological measure from a compact subset into an open superset. -/
theorem IsTopologicalMeasure.le_of_isCompact_subset_isOpen (hμ : IsTopologicalMeasure μ)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) : μ K ≤ μ U :=
  hμ.isInnerCompactRegular.le_of_isCompact_subset_isOpen hK hU hKU

/-- Monotonicity of a topological measure from a compact subset into a closed superset. -/
theorem IsTopologicalMeasure.le_of_isCompact_subset_isClosed (hμ : IsTopologicalMeasure μ)
    (hK : IsCompact K) {F : Set X} (hF : IsClosed F) (hKF : K ⊆ F) : μ K ≤ μ F := by
  rw [hμ.eq_iInf_isOpen hF]
  exact le_iInf₂ fun U ⟨hU, hFU⟩ ↦ hμ.le_of_isCompact_subset_isOpen hK hU (hKF.trans hFU)

/-- **Null empty set**: every topological measure assigns measure `0` to `∅`. -/
theorem IsTopologicalMeasure.empty (hμ : IsTopologicalMeasure μ) : μ ∅ = 0 := by
  obtain ⟨A, hA, hAfin⟩ := hμ.exists_lt_top
  obtain ⟨U, hUo, hUfin⟩ : ∃ U : Set X, IsOpen U ∧ μ U < ⊤ := by
    rcases isOpenOrClosed_iff.mp hA with hAo | hAc
    · exact ⟨A, hAo, hAfin⟩
    · rw [hμ.eq_iInf_isOpen hAc] at hAfin
      obtain ⟨U, hU⟩ := iInf_lt_iff.mp hAfin; obtain ⟨hU', hUfin⟩ := iInf_lt_iff.mp hU
      exact ⟨U, hU'.1, hUfin⟩
  have hadd := hμ.add_of_isOpenOrCompact (isOpenOrCompact_of_isOpen hUo) isOpenOrCompact_empty
    (by simpa only [union_empty] using isOpenOrCompact_of_isOpen hUo) (disjoint_empty U)
  rw [union_empty] at hadd
  exact (ENNReal.add_right_inj hUfin.ne).mp (by simpa only [add_zero] using hadd.symm)

/-- **$\tau$-smoothness**: for an upward-directed family of open sets `(U i)`,
$\mu(\bigcup_i U_i) = \bigsqcup_i \mu(U_i)$. -/
theorem IsTopologicalMeasure.iSup_eq_of_directed_isOpen {ι : Type*} (hμ : IsTopologicalMeasure μ)
    {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) (hdir : Directed (· ⊆ ·) U) :
    μ (⋃ i, U i) = ⨆ i, μ (U i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦
    hμ.mono (isOpenOrClosed_of_isOpen (hU i)) (isOpenOrClosed_of_isOpen (isOpen_iUnion hU))
      (subset_iUnion U i))
  cases isEmpty_or_nonempty ι
  · simp [hμ.empty]
  · rw [hμ.eq_iSup_isCompact (isOpen_iUnion hU)]
    refine iSup₂_le fun K ⟨hK, hKU⟩ ↦ ?_
    obtain ⟨i, hKi⟩ := hK.elim_directed_cover U hU hKU hdir
    exact (hμ.le_of_isCompact_subset_isOpen hK (hU i) hKi).trans (le_iSup (fun j ↦ μ (U j)) i)

/-- **$\tau$-smoothness** for a monotone net of open sets indexed by a directed preorder. -/
theorem IsTopologicalMeasure.iSup_eq_of_monotone_isOpen {ι : Type*} [Preorder ι]
    [IsDirectedOrder ι] (hμ : IsTopologicalMeasure μ) {U : ι → Set X} (hU : ∀ i, IsOpen (U i))
    (hmono : Monotone U) : μ (⋃ i, U i) = ⨆ i, μ (U i) :=
  hμ.iSup_eq_of_directed_isOpen hU hmono.directed_le

/-- **Finite open additivity**: a topological measure is finitely additive on pairwise disjoint
open families indexed by a `Finset`. -/
theorem IsTopologicalMeasure.sum_eq_of_pairwiseDisjoint_isOpen {ι : Type*}
    (hμ : IsTopologicalMeasure μ) {U : ι → Set X} (hU : ∀ i, IsOpen (U i))
    (hdisj : Pairwise (Disjoint on U)) (s : Finset ι) :
    μ (⋃ i ∈ s, U i) = ∑ i ∈ s, μ (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hμ.empty]
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hUo : IsOpen (⋃ i ∈ s, U i) := isOpen_biUnion fun i _ ↦ hU i
    rw [hμ.add_of_isOpenOrCompact (isOpenOrCompact_of_isOpen (hU a))
      (isOpenOrCompact_of_isOpen hUo) (isOpenOrCompact_of_isOpen ((hU a).union hUo))
      (disjoint_iUnion₂_right.mpr fun i hi ↦ hdisj fun h ↦ ha (h ▸ hi)), ih]

/-- **Arbitrary open additivity**: $\mu(\bigcup_i U_i) = \sum'_i \mu(U_i)$ for pairwise disjoint
open sets `(U i)`. -/
theorem IsTopologicalMeasure.tsum_eq_of_pairwiseDisjoint_isOpen {ι : Type*}
    (hμ : IsTopologicalMeasure μ) {U : ι → Set X} (hU : ∀ i, IsOpen (U i))
    (hdisj : Pairwise (Disjoint on U)) : μ (⋃ i, U i) = ∑' i, μ (U i) := by
  classical
  rw [tsum_eq_iSup_sum]
  have hUnion : ⋃ s : Finset ι, (⋃ i ∈ s, U i) = ⋃ i, U i := by
    ext x; simp only [mem_iUnion, exists_prop]
    exact ⟨fun ⟨_, i, _, hxi⟩ ↦ ⟨i, hxi⟩, fun ⟨i, hxi⟩ ↦ ⟨{i}, i, Finset.mem_singleton_self i, hxi⟩⟩
  have hsup := hμ.iSup_eq_of_monotone_isOpen (U := fun s : Finset ι ↦ ⋃ i ∈ s, U i)
    (fun s ↦ isOpen_biUnion fun i _ ↦ hU i) (fun _ _ hst ↦ biUnion_subset_biUnion_left hst)
  rw [← hUnion, hsup]; exact iSup_congr fun s ↦ hμ.sum_eq_of_pairwiseDisjoint_isOpen hU hdisj s

/-- **Compact-open disjoint inequality in open sets**:
$V \sqcup K \subseteq U \implies \mu(V) + \mu(K) \le \mu(U)$. -/
theorem IsTopologicalMeasure.add_le_of_isOpen_disjoint_isCompact (hμ : IsTopologicalMeasure μ)
    (hV : IsOpen V) (hU : IsOpen U) (hK : IsCompact K) (hdisj : Disjoint V K)
    (hsub : V ∪ K ⊆ U) : μ V + μ K ≤ μ U := by
  rw [hμ.eq_iSup_isCompact hV]
  have hsupp : (⨆ (C : Set X) (_ : IsCompact C ∧ C ⊆ V), μ C) + μ K =
      ⨆ (C : Set X) (_ : IsCompact C ∧ C ⊆ V), (μ C + μ K) := by
    simpa only [iSup_and] using ENNReal.biSup_add'
      (p := fun C : Set X ↦ IsCompact C ∧ C ⊆ V) ⟨∅, isCompact_empty, empty_subset V⟩ (fun C ↦ μ C)
  rw [hsupp]
  refine iSup₂_le fun C ⟨hC, hCV⟩ ↦ ?_
  rw [← hμ.add_of_isOpenOrCompact (isOpenOrCompact_of_isCompact hC)
    (isOpenOrCompact_of_isCompact hK) (isOpenOrCompact_of_isCompact (hC.union hK))
    (hdisj.mono_left hCV)]
  exact hμ.le_of_isCompact_subset_isOpen (hC.union hK) hU
    ((union_subset_union_left K hCV).trans hsub)

/-- **Finiteness on $\mathscr{A}^*(X)$**: a compact-finite topological measure is finite on
`PaperLib.TopologicalSpace.IsBoundedOpenOrCompact`. -/
theorem IsCompactFinite.lt_top_of_isBoundedOpenOrCompact (hcf : IsCompactFinite μ)
    (hμ : IsTopologicalMeasure μ) (hA : IsBoundedOpenOrCompact A) : μ A < ⊤ := by
  rcases isBoundedOpenOrCompact_iff.mp hA with hbo | hc
  · exact (hμ.mono hbo.isOpenOrClosed (isOpenOrClosed_of_isClosed isClosed_closure)
        subset_closure).trans_lt
      (hcf _ (isRelCompact_iff.mp hbo.isRelCompact))
  · exact hcf A hc

/-- **Finite total mass equivalence**: $\mu(\mathrm{univ}) < \infty$ iff $\mu$ is finite on
`PaperLib.TopologicalSpace.IsOpenOrClosed`. -/
theorem IsTopologicalMeasure.lt_top_univ_iff (hμ : IsTopologicalMeasure μ) :
    μ univ < ⊤ ↔ ∀ A : Set X, IsOpenOrClosed A → μ A < ⊤ :=
  ⟨fun hfin A hA ↦ (hμ.mono hA isOpenOrClosed_univ (subset_univ A)).trans_lt hfin,
    fun h ↦ h univ isOpenOrClosed_univ⟩

end BasicProperties

/-! ### Finite additivity criteria -/

section FiniteAdditivity

variable {X : Type*} [TopologicalSpace X] {μ : Set X → ℝ≥0∞}

/-- Under `(TM2)` (`PaperLib.MeasureTheory.IsInnerCompactRegular`), additivity on disjoint compact
sets implies additivity on disjoint open sets. -/
theorem IsInnerCompactRegular.addOnDisjointOpens (h2 : IsInnerCompactRegular μ)
    (hc : AddOnDisjointCompacts μ) : AddOnDisjointOpens μ := by
  intro U V hU hV hUV
  refine le_antisymm ?_ ?_
  · rw [h2 U hU, h2 V hV, h2 (U ∪ V) (hU.union hV)]
    refine iSup₂_le fun D ⟨hD, hDUV⟩ ↦ ?_
    have hKsub : D \ V ⊆ U := fun x ⟨hxD, hxV⟩ ↦ (hDUV hxD).resolve_right hxV
    have hCsub : D \ U ⊆ V := fun x ⟨hxD, hxU⟩ ↦ (hDUV hxD).resolve_left hxU
    have hunion : (D \ V) ∪ (D \ U) = D := by
      ext x; exact ⟨fun hx ↦ hx.elim (fun h ↦ h.1) (fun h ↦ h.1), fun hx ↦ (hDUV hx).elim
        (fun hxU ↦ Or.inl ⟨hx, fun hxV ↦ disjoint_left.mp hUV hxU hxV⟩)
        (fun hxV ↦ Or.inr ⟨hx, fun hxU ↦ disjoint_left.mp hUV hxU hxV⟩)⟩
    calc μ D = μ ((D \ V) ∪ (D \ U)) := congrArg μ hunion.symm
      _ = μ (D \ V) + μ (D \ U) := hc.add (hD.diff hV) (hD.diff hU)
          (disjoint_left.mpr fun x ⟨hxD, hxV⟩ ⟨_, hxU⟩ ↦ hxU (hKsub ⟨hxD, hxV⟩))
      _ ≤ _ := add_le_add
          (le_iSup₂ (f := fun K (_ : IsCompact K ∧ K ⊆ U) ↦ μ K) (D \ V) ⟨hD.diff hV, hKsub⟩)
          (le_iSup₂ (f := fun C (_ : IsCompact C ∧ C ⊆ V) ↦ μ C) (D \ U) ⟨hD.diff hU, hCsub⟩)
  · rw [h2 U hU, h2 V hV]
    refine ENNReal.biSup_add_biSup_le' ⟨∅, isCompact_empty, empty_subset U⟩
      ⟨∅, isCompact_empty, empty_subset V⟩ fun K hK C hC ↦ ?_
    rw [← hc.add hK.1 hC.1 (hUV.mono hK.2 hC.2)]
    exact h2.le_of_isCompact_subset_isOpen (hK.1.union hC.1) (hU.union hV)
      (union_subset (hK.2.trans subset_union_left) (hC.2.trans subset_union_right))

/-- In a Hausdorff space, open monotonicity, `(TM3)`, and additivity on disjoint open sets imply
additivity on disjoint compact sets. -/
theorem IsOuterOpenRegular.addOnDisjointCompacts [T2Space X] (h3 : IsOuterOpenRegular μ)
    (hmono : MonotoneOn μ {U : Set X | IsOpen U}) (ho : AddOnDisjointOpens μ) :
    AddOnDisjointCompacts μ := by
  intro K C hK hC hKC
  obtain ⟨U₀, V₀, hU₀, hV₀, hKU₀, hCV₀, hUV₀⟩ := SeparatedNhds.of_isCompact_isCompact hK hC hKC
  have hKCc : IsClosed (K ∪ C) := (hK.union hC).isClosed
  refine le_antisymm ?_ ?_
  · rw [h3 K hK.isClosed, h3 C hC.isClosed]
    refine ENNReal.le_iInf₂_add_iInf₂ fun U' hU' V' hV' ↦ ?_
    have hU := hU₀.inter hU'.1; have hV := hV₀.inter hV'.1
    calc μ (K ∪ C) ≤ μ ((U₀ ∩ U') ∪ (V₀ ∩ V')) :=
          h3.le_of_isClosed_subset_isOpen hKCc (hU.union hV)
            (union_subset ((subset_inter hKU₀ hU'.2).trans subset_union_left)
              ((subset_inter hCV₀ hV'.2).trans subset_union_right))
      _ = μ (U₀ ∩ U') + μ (V₀ ∩ V') := ho.add hU hV (hUV₀.mono inter_subset_left inter_subset_left)
      _ ≤ μ U' + μ V' :=
          add_le_add (hmono hU hU'.1 inter_subset_right) (hmono hV hV'.1 inter_subset_right)
  · rw [h3 (K ∪ C) hKCc]
    refine le_iInf₂ fun W ⟨hW, hKCW⟩ ↦ ?_
    have hU := hU₀.inter hW; have hV := hV₀.inter hW
    calc μ K + μ C ≤ μ (U₀ ∩ W) + μ (V₀ ∩ W) := add_le_add
          (h3.le_of_isClosed_subset_isOpen hK.isClosed hU
            (subset_inter hKU₀ (subset_union_left.trans hKCW)))
          (h3.le_of_isClosed_subset_isOpen hC.isClosed hV
            (subset_inter hCV₀ (subset_union_right.trans hKCW)))
      _ = μ ((U₀ ∩ W) ∪ (V₀ ∩ W)) :=
          (ho.add hU hV (hUV₀.mono inter_subset_left inter_subset_left)).symm
      _ ≤ μ W := hmono (hU.union hV) hW (union_subset inter_subset_right inter_subset_right)

/-- In a Hausdorff space, under `(TM2)` and `(TM3)`, additivity on disjoint open sets is equivalent
to additivity on disjoint compact sets. -/
theorem addOnDisjointOpens_iff_addOnDisjointCompacts [T2Space X] (h2 : IsInnerCompactRegular μ)
    (h3 : IsOuterOpenRegular μ) : AddOnDisjointOpens μ ↔ AddOnDisjointCompacts μ :=
  ⟨fun ho ↦ h3.addOnDisjointCompacts h2.monotoneOn_isOpen ho, fun hc ↦ h2.addOnDisjointOpens hc⟩

private lemma add_isCompact_isOpen_of_criteria [T2Space X] (h2 : IsInnerCompactRegular μ)
    (h3 : IsOuterOpenRegular μ) (hc1 : AddCompactInOpen μ) (hc2 : AddOnDisjointCompacts μ)
    {A B : Set X} (hA : IsCompact A) (hB : IsOpen B) (hAB : IsOpenOrCompact (A ∪ B))
    (hdisj : Disjoint A B) : μ (A ∪ B) = μ A + μ B := by
  rcases isOpenOrCompact_iff.mp hAB with hABo | hABc
  · have hdiff : (A ∪ B) \ A = B := by
      ext x; exact ⟨fun ⟨hx, hxA⟩ ↦ hx.resolve_left hxA,
        fun hxB ↦ ⟨Or.inr hxB, fun hxA ↦ disjoint_left.mp hdisj hxA hxB⟩⟩
    simpa only [hdiff] using hc1.add hA hABo subset_union_left
  · refine le_antisymm ?_ ?_
    · by_cases hAtop : μ A = ⊤
      · rw [hAtop, top_add]; exact le_top
      · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
        have hAlt : ⨅ (U : Set X) (_ : IsOpen U ∧ A ⊆ U), μ U < μ A + ε := by
          rw [← h3.eq_iInf hA.isClosed]
          exact ENNReal.lt_add_right hAtop (ENNReal.coe_pos.mpr hε).ne'
        obtain ⟨U, hU'⟩ := iInf_lt_iff.mp hAlt; obtain ⟨⟨hUo, hAU⟩, hUbound⟩ := iInf_lt_iff.mp hU'
        have hBdiff_c : IsCompact (B \ U) := by
          have heq : B \ U = (A ∪ B) \ U := by
            ext x; exact ⟨fun ⟨hxB, hxU⟩ ↦ ⟨Or.inr hxB, hxU⟩,
              fun ⟨hxAB, hxU⟩ ↦ ⟨hxAB.resolve_left (fun hxA ↦ hxU (hAU hxA)), hxU⟩⟩
          rw [heq]; exact hABc.diff hUo
        have hBU_diff : (B ∪ U) \ (B \ U) = U := by
          ext x
          refine ⟨fun ⟨hxBU, hxn⟩ ↦ hxBU.elim (fun hxB ↦ ?_) id,
            fun hxU ↦ ⟨Or.inr hxU, fun h ↦ h.2 hxU⟩⟩
          by_cases hxU : x ∈ U <;> [exact hxU; exact False.elim (hxn ⟨hxB, hxU⟩)]
        calc μ (A ∪ B) ≤ μ (B ∪ U) := mono_of_isInnerCompactRegular_isOuterOpenRegular h2 h3
              (isOpenOrClosed_of_isClosed hABc.isClosed)
              (isOpenOrClosed_of_isOpen (hB.union hUo))
              (union_subset (subset_union_right.trans' hAU) subset_union_left)
          _ = μ (B \ U) + μ U := by
              have := hc1.add hBdiff_c (hB.union hUo) (sdiff_subset.trans subset_union_left)
              rwa [hBU_diff] at this
          _ ≤ μ B + μ U := add_le_add (mono_of_isInnerCompactRegular_isOuterOpenRegular h2 h3
              (isOpenOrClosed_of_isClosed hBdiff_c.isClosed) (isOpenOrClosed_of_isOpen hB)
              sdiff_subset) le_rfl
          _ ≤ μ B + (μ A + ε) := add_le_add le_rfl hUbound.le
          _ = μ A + μ B + ε := by ac_rfl
    · rw [h2 B hB]
      have hsupp : μ A + ⨆ (C : Set X) (_ : IsCompact C ∧ C ⊆ B), μ C =
          ⨆ (C : Set X) (_ : IsCompact C ∧ C ⊆ B), (μ A + μ C) := by
        simpa only [iSup_and] using ENNReal.add_biSup'
          (p := fun C : Set X ↦ IsCompact C ∧ C ⊆ B)
          ⟨∅, isCompact_empty, empty_subset B⟩ (fun C ↦ μ C)
      rw [hsupp]
      refine iSup₂_le fun C ⟨hC, hCB⟩ ↦ ?_
      rw [← hc2.add hA hC (hdisj.mono_right hCB)]
      exact h3.monotoneOn_isClosed (hA.union hC).isClosed hABc.isClosed
        (union_subset subset_union_left (hCB.trans subset_union_right))

/-- **Finite additivity criterion**: in a Hausdorff space, `(TM2)`, `(TM3)`, compact-in-open
additivity, either `AddOnDisjointCompacts` or `AddOnDisjointOpens`, and finiteness at some
`IsOpenOrClosed` set imply `IsTopologicalMeasure`. -/
theorem isTopologicalMeasure_of_addCompactInOpen [T2Space X] (h2 : IsInnerCompactRegular μ)
    (h3 : IsOuterOpenRegular μ) (hc1 : AddCompactInOpen μ)
    (h23 : AddOnDisjointCompacts μ ∨ AddOnDisjointOpens μ)
    (hfin : ∃ A : Set X, IsOpenOrClosed A ∧ μ A < ⊤) : IsTopologicalMeasure μ := by
  have hc2 : AddOnDisjointCompacts μ :=
    h23.elim id ((addOnDisjointOpens_iff_addOnDisjointCompacts h2 h3).mp)
  have hc3 : AddOnDisjointOpens μ := (addOnDisjointOpens_iff_addOnDisjointCompacts h2 h3).mpr hc2
  refine ⟨fun A B hA hB hAB hdisj ↦ ?_, h2, h3, hfin⟩
  rcases isOpenOrCompact_iff.mp hA with hAo | hAc <;>
    rcases isOpenOrCompact_iff.mp hB with hBo | hBc
  · exact hc3.add hAo hBo hdisj
  · rw [union_comm, add_comm]
    exact add_isCompact_isOpen_of_criteria h2 h3 hc1 hc2 hBc hAo (union_comm A B ▸ hAB) hdisj.symm
  · exact add_isCompact_isOpen_of_criteria h2 h3 hc1 hc2 hAc hBo hAB hdisj
  · exact hc2.add hAc hBc hdisj

private lemma add_isOpen_isClosed_of_compl_ennreal {μ : Set X → ℝ≥0∞} (hfin : μ univ ≠ ⊤)
    (ho : AddOnDisjointOpens μ)
    (hc : ∀ C K : Set X, IsClosed C → IsClosed K → Disjoint C K → μ (C ∪ K) = μ C + μ K)
    (hcompl : ∀ A : Set X, IsOpenOrClosed A → μ univ = μ A + μ Aᶜ)
    {A B : Set X} (hAo : IsOpen A) (hBc : IsClosed B) (hAB : IsOpenOrClosed (A ∪ B))
    (hdisj : Disjoint A B) : μ (A ∪ B) = μ A + μ B := by
  have finish : ∀ {x y z : ℝ≥0∞}, μ univ = x + z → z = y + μ (A ∪ B)ᶜ →
      μ (A ∪ B) = x + y := fun {x y z} h1 h2 ↦ (ENNReal.add_right_inj hfin).mp <| by
    calc μ univ + μ (A ∪ B) = x + z + μ (A ∪ B) := by rw [← h1]
      _ = x + (y + μ (A ∪ B)ᶜ) + μ (A ∪ B) := by rw [h2]
      _ = μ (A ∪ B) + μ (A ∪ B)ᶜ + (x + y) := by ac_rfl
      _ = μ univ + (x + y) := by rw [← hcompl (A ∪ B) hAB]
  rcases isOpenOrClosed_iff.mp hAB with hABo | hABc
  · have hadd := hc B (A ∪ B)ᶜ hBc hABo.isClosed_compl
      (disjoint_left.mpr fun _ hxB h ↦ h (Or.inr hxB))
    have heq : B ∪ (A ∪ B)ᶜ = Aᶜ := by
      simpa only [union_comm A B] using union_compl_eq_compl_left hdisj.symm
    exact finish (hcompl A (isOpenOrClosed_of_isOpen hAo)) (heq ▸ hadd)
  · have hadd := ho.add hAo hABc.isOpen_compl (disjoint_left.mpr fun _ hxA h ↦ h (Or.inl hxA))
    rw [add_comm]
    exact finish (hcompl B (isOpenOrClosed_of_isClosed hBc))
      ((union_compl_eq_compl_left hdisj) ▸ hadd)

private lemma add_isOpenOrClosed_of_open_closed_compl {μ : Set X → ℝ≥0∞} (hfin : μ univ ≠ ⊤)
    (ho : AddOnDisjointOpens μ)
    (hc : ∀ C K : Set X, IsClosed C → IsClosed K → Disjoint C K → μ (C ∪ K) = μ C + μ K)
    (hcompl : ∀ A : Set X, IsOpenOrClosed A → μ univ = μ A + μ Aᶜ)
    {A B : Set X} (hA : IsOpenOrClosed A) (hB : IsOpenOrClosed B) (hAB : IsOpenOrClosed (A ∪ B))
    (hdisj : Disjoint A B) : μ (A ∪ B) = μ A + μ B := by
  rcases isOpenOrClosed_iff.mp hA with hAo | hAc <;>
    rcases isOpenOrClosed_iff.mp hB with hBo | hBc
  · exact ho.add hAo hBo hdisj
  · exact add_isOpen_isClosed_of_compl_ennreal hfin ho hc hcompl hAo hBc hAB hdisj
  · rw [union_comm, add_comm]
    exact add_isOpen_isClosed_of_compl_ennreal hfin ho hc hcompl hBo hAc
      (union_comm A B ▸ hAB) hdisj.symm
  · exact hc A B hAc hBc hdisj

/-- **Compact finite-additivity criterion**: on a compact Hausdorff space, an extended-real set
function with $\mu(\mathrm{univ}) < \infty$ satisfying `(TM2)`, `(TM3)`,
$\mu(\mathrm{univ}) = \mu(K) + \mu(K^c)$ for closed $K$, and either additivity on disjoint compacts
or additivity on disjoint opens is a topological measure. -/
theorem isTopologicalMeasure_of_compactSpace [CompactSpace X] [T2Space X] (hfin : μ univ < ⊤)
    (h2 : IsInnerCompactRegular μ) (h3 : IsOuterOpenRegular μ)
    (hcompl : ∀ K : Set X, IsClosed K → μ univ = μ K + μ Kᶜ)
    (h23 : AddOnDisjointCompacts μ ∨ AddOnDisjointOpens μ) : IsTopologicalMeasure μ := by
  have hc2 : AddOnDisjointCompacts μ :=
    h23.elim id ((addOnDisjointOpens_iff_addOnDisjointCompacts h2 h3).mp)
  have hc3 : AddOnDisjointOpens μ := (addOnDisjointOpens_iff_addOnDisjointCompacts h2 h3).mpr hc2
  have hclosed : ∀ C K : Set X, IsClosed C → IsClosed K → Disjoint C K →
      μ (C ∪ K) = μ C + μ K := fun C K hC hK hCK ↦ hc2.add hC.isCompact hK.isCompact hCK
  have hcompl_oc : ∀ A : Set X, IsOpenOrClosed A → μ univ = μ A + μ Aᶜ := fun A hA ↦
    (isOpenOrClosed_iff.mp hA).elim
      (fun hAo ↦ by simpa only [compl_compl, add_comm] using hcompl Aᶜ hAo.isClosed_compl)
      (fun hAc ↦ hcompl A hAc)
  refine ⟨fun A B hA hB hAB hdisj ↦ ?_, h2, h3, ⟨univ, isOpenOrClosed_univ, hfin⟩⟩
  exact add_isOpenOrClosed_of_open_closed_compl hfin.ne hc3 hclosed hcompl_oc
    hA.isOpenOrClosed hB.isOpenOrClosed hAB.isOpenOrClosed hdisj

end FiniteAdditivity

/-! ### Compact characterizations: compact specialization, Wheeler, and Grubb -/

section CompactCharacterizations

variable {X : Type*} [TopologicalSpace X] {ν : Set X → ℝ≥0} {μ : Set X → ℝ≥0∞}

private lemma iSup_isCompact_eq_isClosed [CompactSpace X] [T2Space X] (f : Set X → ℝ≥0∞)
    (U : Set X) :
    (⨆ (K : Set X) (_ : IsCompact K ∧ K ⊆ U), f K) =
      ⨆ (C : Set X) (_ : IsClosed C ∧ C ⊆ U), f C := by
  refine iSup_congr fun K ↦ ?_
  by_cases hK : IsClosed K ∧ K ⊆ U
  · have hKc : IsCompact K ∧ K ⊆ U := ⟨hK.1.isCompact, hK.2⟩; simp [hK, hKc]
  · have hKc : ¬(IsCompact K ∧ K ⊆ U) := fun h ↦ hK ⟨h.1.isClosed, h.2⟩; simp [hK, hKc]

private lemma coe_iSup_isClosed_subset {ν : Set X → ℝ≥0} {U : Set X}
    (hb : ∀ C : Set X, IsClosed C → C ⊆ U → ν C ≤ ν U) :
    ((⨆ (C : Set X) (_ : IsClosed C ∧ C ⊆ U), ν C : ℝ≥0) : ℝ≥0∞) =
      ⨆ (C : Set X) (_ : IsClosed C ∧ C ⊆ U), (ν C : ℝ≥0∞) := by
  have hb_outer : BddAbove (range fun C : Set X ↦ ⨆ (_ : IsClosed C ∧ C ⊆ U), ν C) := by
    refine ⟨ν U, ?_⟩; rintro _ ⟨C, rfl⟩; dsimp only
    by_cases hC : IsClosed C ∧ C ⊆ U
    · rw [ciSup_pos hC]; exact hb C hC.1 hC.2
    · rw [ciSup_neg hC, csSup_empty]; exact bot_le
  rw [ENNReal.coe_iSup hb_outer]
  exact iSup_congr fun C ↦ ENNReal.coe_iSup ⟨ν C, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩

private lemma isOuterOpenRegular_of_isInnerCompactRegular_compl [CompactSpace X] [T2Space X]
    (hfin : μ univ < ⊤) (h2 : IsInnerCompactRegular μ)
    (hcompl : ∀ F : Set X, IsClosed F → μ univ = μ F + μ Fᶜ) : IsOuterOpenRegular μ := by
  intro F hF
  have hcompl_F := hcompl F hF
  have hF_lt : μ F < ⊤ := (le_self_add.trans_eq hcompl_F.symm).trans_lt hfin
  have hFc_lt : μ Fᶜ < ⊤ := (le_add_self.trans_eq hcompl_F.symm).trans_lt hfin
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun U ⟨hU, hFU⟩ ↦ ?_
    have hUc_le := h2.le_of_isCompact_subset_isOpen
      hU.isClosed_compl.isCompact hF.isOpen_compl (compl_subset_compl.mpr hFU)
    have hcompl_U : μ univ = μ U + μ Uᶜ := by
      simpa only [compl_compl, add_comm] using hcompl Uᶜ hU.isClosed_compl
    have hUc_lt : μ Uᶜ < ⊤ := (le_add_self.trans_eq hcompl_U.symm).trans_lt hfin
    by_contra hnot
    have hbad := ENNReal.add_lt_add_of_lt_of_le hUc_lt.ne (lt_of_not_ge hnot) hUc_le
    rw [← hcompl_U, ← hcompl_F] at hbad; exact lt_irrefl _ hbad
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    by_cases h0 : μ Fᶜ = 0
    · have huniv : μ univ = μ F := by simpa only [h0, add_zero] using hcompl_F
      exact (iInf₂_le (f := fun U (_ : IsOpen U ∧ F ⊆ U) ↦ μ U) univ
        ⟨isOpen_univ, subset_univ F⟩).trans (huniv ▸ le_self_add)
    · have hsub_lt : μ Fᶜ - ε < μ Fᶜ :=
        ENNReal.sub_lt_self hFc_lt.ne h0 (ENNReal.coe_pos.mpr hε).ne'
      conv_rhs at hsub_lt => rw [h2.eq_iSup hF.isOpen_compl]
      obtain ⟨K, hK⟩ := lt_iSup_iff.mp hsub_lt; obtain ⟨⟨hKc, hKFc⟩, hKlt⟩ := lt_iSup_iff.mp hK
      have hK_lt := (h2.le_of_isCompact_subset_isOpen hKc hF.isOpen_compl hKFc).trans_lt hFc_lt
      have hsum_lt : μ Kᶜ + μ K < (μ F + ε) + μ K := by
        calc μ Kᶜ + μ K = μ K + μ Kᶜ := add_comm _ _
          _ = μ univ := (hcompl K hKc.isClosed).symm
          _ = μ F + μ Fᶜ := hcompl_F
          _ < μ F + (μ K + ε) := ENNReal.add_lt_add_left hF_lt.ne
              (ENNReal.lt_add_of_sub_lt_right (Or.inl hFc_lt.ne) hKlt)
          _ = (μ F + ε) + μ K := by ac_rfl
      exact (iInf₂_le (f := fun U (_ : IsOpen U ∧ F ⊆ U) ↦ μ U) Kᶜ
        ⟨hKc.isClosed.isOpen_compl, subset_compl_comm.mp hKFc⟩).trans
        ((ENNReal.add_lt_add_iff_right hK_lt.ne).mp hsum_lt).le

/-- **Compact specialization**: on a compact Hausdorff space, $\nu : \mathcal{P}(X) \to [0, \infty)$
is a compact topological measure iff its extended-real coercion is a topological measure. -/
theorem isCompactTopologicalMeasure_iff_isTopologicalMeasure [CompactSpace X] [T2Space X] :
    IsCompactTopologicalMeasure ν ↔ IsTopologicalMeasure (fun s ↦ (ν s : ℝ≥0∞)) := by
  constructor
  · intro hν
    have hTM2 : IsInnerCompactRegular (fun s ↦ (ν s : ℝ≥0∞)) := fun U hU ↦ by
      have hsup := coe_iSup_isClosed_subset fun C hC hCU ↦ hν.le_of_isClosed_subset_isOpen hC hU hCU
      rw [← hν.eq_iSup_isClosed hU] at hsup; dsimp only; rw [hsup, iSup_isCompact_eq_isClosed]
    have hcompl : ∀ F : Set X, IsClosed F →
        (ν univ : ℝ≥0∞) = (ν F : ℝ≥0∞) + (ν Fᶜ : ℝ≥0∞) := fun F hF ↦ by
      have hadd := hν.add_of_isOpenOrClosed (isOpenOrClosed_of_isClosed hF)
        (isOpenOrClosed_of_isOpen hF.isOpen_compl)
        (by rw [union_compl_self]; exact isOpenOrClosed_univ) disjoint_compl_right
      rw [union_compl_self] at hadd; exact (ENNReal.coe_inj.mpr hadd).trans (ENNReal.coe_add _ _)
    refine ⟨fun A B hA hB hAB hdisj ↦ ?_, hTM2,
      isOuterOpenRegular_of_isInnerCompactRegular_compl ENNReal.coe_lt_top hTM2 hcompl,
      ⟨univ, isOpenOrClosed_univ, ENNReal.coe_lt_top⟩⟩
    exact (ENNReal.coe_inj.mpr (hν.add_of_isOpenOrClosed hA.isOpenOrClosed hB.isOpenOrClosed
      hAB.isOpenOrClosed hdisj)).trans (ENNReal.coe_add _ _)
  · intro hμ
    refine ⟨fun A B hA hB hAB hdisj ↦ ?_, fun U hU ↦ ?_⟩
    · exact_mod_cast hμ.add_of_isOpenOrCompact
        (hA.elim isOpenOrCompact_of_isOpen fun hc ↦ isOpenOrCompact_of_isCompact hc.isCompact)
        (hB.elim isOpenOrCompact_of_isOpen fun hc ↦ isOpenOrCompact_of_isCompact hc.isCompact)
        (hAB.elim isOpenOrCompact_of_isOpen fun hc ↦ isOpenOrCompact_of_isCompact hc.isCompact)
        hdisj
    · have hle : ∀ C : Set X, IsClosed C → C ⊆ U → ν C ≤ ν U := fun C hC hCU ↦ by
        exact_mod_cast hμ.mono (isOpenOrClosed_of_isClosed hC) (isOpenOrClosed_of_isOpen hU) hCU
      have hTM2 := hμ.eq_iSup_isCompact hU
      rw [iSup_isCompact_eq_isClosed, ← coe_iSup_isClosed_subset hle] at hTM2
      exact ENNReal.coe_injective hTM2

/-- **Wheeler's closed-set characterization**: on a compact Hausdorff space,
$\nu : \mathcal{P}(X) \to [0, \infty)$ is a compact topological measure iff on closed sets it is
monotone, additive on disjoint closed sets, satisfies $\nu(X) < \nu(C) + \nu(K) + \varepsilon$ for
closed $K \subseteq C^c$, and satisfies $\nu(U) = \nu(X) - \nu(U^c)$ on open sets. -/
theorem isCompactTopologicalMeasure_iff_wheeler [CompactSpace X] [T2Space X] :
    IsCompactTopologicalMeasure ν ↔
      (∀ C K : Set X, IsClosed C → IsClosed K → C ⊆ K → ν C ≤ ν K) ∧
      (∀ C K : Set X, IsClosed C → IsClosed K → Disjoint C K → ν (C ∪ K) = ν C + ν K) ∧
      (∀ C : Set X, IsClosed C → ∀ ε : ℝ≥0, 0 < ε →
        ∃ K : Set X, IsClosed K ∧ Disjoint C K ∧ ν univ < ν C + ν K + ε) ∧
      (∀ U : Set X, IsOpen U → ν U = ν univ - ν Uᶜ) := by
  constructor
  · intro hν
    have hμ := isCompactTopologicalMeasure_iff_isTopologicalMeasure.mp hν
    have hcompl_o : ∀ A : Set X, IsOpenOrClosed A → ν univ = ν A + ν Aᶜ := fun A hA ↦ by
      have h := hν.add_of_isOpenOrClosed hA hA.compl
        (by rw [union_compl_self]; exact isOpenOrClosed_univ) disjoint_compl_right
      rwa [union_compl_self] at h
    refine ⟨fun C K hC hK hCK ↦ ?_, fun C K hC hK hCK ↦ ?_, fun C hC ε hε ↦ ?_, fun U hU ↦ ?_⟩
    · exact_mod_cast hμ.mono (isOpenOrClosed_of_isClosed hC) (isOpenOrClosed_of_isClosed hK) hCK
    · exact hν.add_of_isOpenOrClosed (isOpenOrClosed_of_isClosed hC)
        (isOpenOrClosed_of_isClosed hK) (isOpenOrClosed_of_isClosed (hC.union hK)) hCK
    · have hlt : ∃ K : Set X, ∃ _ : IsClosed K ∧ K ⊆ Cᶜ, ν Cᶜ < ν K + ε := by
        by_cases h0 : ν Cᶜ = 0
        · exact ⟨∅, ⟨isClosed_empty, empty_subset _⟩, h0 ▸ lt_of_lt_of_le hε le_add_self⟩
        · have hsub_lt : ν Cᶜ - ε < ν Cᶜ := tsub_lt_self (pos_iff_ne_zero.mpr h0) hε
          conv_rhs at hsub_lt => rw [hν.eq_iSup_isClosed hC.isOpen_compl]
          obtain ⟨K, hK, hlt⟩ := exists_lt_of_lt_ciSup₂' hsub_lt
          exact ⟨K, hK, lt_add_of_tsub_lt_right hlt⟩
      obtain ⟨K, ⟨hKc, hKFc⟩, hKlt⟩ := hlt
      refine ⟨K, hKc, disjoint_compl_right.mono_right hKFc, ?_⟩
      calc ν univ = ν C + ν Cᶜ := hcompl_o C (isOpenOrClosed_of_isClosed hC)
        _ < ν C + (ν K + ε) := add_lt_add_of_le_of_lt le_rfl hKlt
        _ = ν C + ν K + ε := by ac_rfl
    · exact eq_tsub_of_add_eq (hcompl_o U (isOpenOrClosed_of_isOpen hU)).symm
  · rintro ⟨hW1, hW2, hW3, hW4⟩
    have hcompl_open : ∀ U : Set X, IsOpen U → ν U + ν Uᶜ = ν univ := fun U hU ↦ by
      rw [hW4 U hU]
      exact tsub_add_cancel_of_le (hW1 Uᶜ univ hU.isClosed_compl isClosed_univ (subset_univ _))
    have hle_open : ∀ C U : Set X, IsClosed C → IsOpen U → C ⊆ U → ν C ≤ ν U := fun C U hC hU hCU ↦
      le_of_add_le_add_right <| (((hW2 C Uᶜ hC hU.isClosed_compl
        (disjoint_compl_right.mono_left hCU)) ▸ hW1 (C ∪ Uᶜ) univ (hC.union hU.isClosed_compl)
          isClosed_univ (subset_univ _)).trans_eq (hcompl_open U hU).symm)
    have hT2_nn : ∀ U : Set X, IsOpen U → ν U = ⨆ (K : Set X) (_ : IsClosed K ∧ K ⊆ U), ν K := by
      intro U hU
      refine le_antisymm ?_ (ciSup₂_le' fun K hK ↦ hle_open K U hK.1 hU hK.2)
      refine le_of_not_gt fun hlt ↦ ?_
      set s := ⨆ (K : Set X) (_ : IsClosed K ∧ K ⊆ U), ν K
      obtain ⟨K, hKc, hdisj, hKlt⟩ := hW3 Uᶜ hU.isClosed_compl (ν U - s) (tsub_pos_of_lt hlt)
      have hb : BddAbove (⋃ C : Set X, range fun (_ : IsClosed C ∧ C ⊆ U) ↦ ν C) := by
        refine ⟨ν U, ?_⟩; rintro _ ⟨_, ⟨C, rfl⟩, ⟨hC, rfl⟩⟩; exact hle_open C U hC.1 hU hC.2
      have hK_le_s : ν K ≤ s := le_ciSup₂ hb K
        ⟨hKc, by simpa only [compl_compl] using subset_compl_iff_disjoint_left.mpr hdisj⟩
      rw [← hcompl_open U hU] at hKlt
      have hlt' : ν U + ν Uᶜ < (s + (ν U - s)) + ν Uᶜ := by
        calc ν U + ν Uᶜ < ν Uᶜ + ν K + (ν U - s) := hKlt
          _ = ν K + (ν U - s) + ν Uᶜ := by ac_rfl
          _ ≤ s + (ν U - s) + ν Uᶜ := by gcongr
      have hlt'' := lt_of_add_lt_add_right hlt'
      rw [add_tsub_cancel_of_le hlt.le] at hlt''; exact lt_irrefl _ hlt''
    let μE : Set X → ℝ≥0∞ := fun s ↦ (ν s : ℝ≥0∞)
    have hTM2 : IsInnerCompactRegular μE := fun U hU ↦ by
      have hsup := coe_iSup_isClosed_subset fun C hC hCU ↦ hle_open C U hC hU hCU
      rw [← hT2_nn U hU] at hsup; dsimp only [μE]; rw [hsup, iSup_isCompact_eq_isClosed]
    have hc2 : AddOnDisjointCompacts μE := fun C K hC hK hCK ↦
      (ENNReal.coe_inj.mpr (hW2 C K hC.isClosed hK.isClosed hCK)).trans (ENNReal.coe_add _ _)
    have hclosedE : ∀ C K : Set X, IsClosed C → IsClosed K → Disjoint C K →
        μE (C ∪ K) = μE C + μE K := fun C K hC hK hCK ↦ hc2.add hC.isCompact hK.isCompact hCK
    have hcompl_oc : ∀ A : Set X, IsOpenOrClosed A → μE univ = μE A + μE Aᶜ := fun A hA ↦
      ENNReal.coe_inj.mpr <| (isOpenOrClosed_iff.mp hA).elim (fun hAo ↦ (hcompl_open A hAo).symm)
        fun hAc ↦ by simpa only [compl_compl, add_comm] using (hcompl_open Aᶜ hAc.isOpen_compl).symm
    refine ⟨fun A B hA hB hAB hdisj ↦ ENNReal.coe_injective ?_, hT2_nn⟩
    exact (add_isOpenOrClosed_of_open_closed_compl ENNReal.coe_ne_top (hTM2.addOnDisjointOpens hc2)
      hclosedE hcompl_oc hA hB hAB hdisj).trans (ENNReal.coe_add _ _).symm

private lemma add_iff_modular_compl_ennreal {μ : Set X → ℝ≥0∞} (hfin : μ univ ≠ ⊤)
    (hcompl : ∀ A : Set X, IsOpenOrClosed A → μ univ = μ A + μ Aᶜ)
    {A B : Set X} (hA : IsOpenOrClosed A) (hB : IsOpenOrClosed B)
    (hAB : IsOpenOrClosed (A ∪ B)) :
    μ (A ∪ B) = μ A + μ B ↔ μ Aᶜ + μ Bᶜ = μ univ + μ (Aᶜ ∩ Bᶜ) := by
  have h1 := hcompl A hA; have h2 := hcompl B hB; have h3 := hcompl (A ∪ B) hAB
  rw [compl_union] at h3
  have hsum : μ A + μ B + (μ Aᶜ + μ Bᶜ) = μ (A ∪ B) + (μ univ + μ (Aᶜ ∩ Bᶜ)) := by
    calc μ A + μ B + (μ Aᶜ + μ Bᶜ) = (μ A + μ Aᶜ) + (μ B + μ Bᶜ) := by ac_rfl
      _ = μ univ + μ univ := by rw [← h1, ← h2]
      _ = μ univ + (μ (A ∪ B) + μ (Aᶜ ∩ Bᶜ)) := by rw [← h3]
      _ = μ (A ∪ B) + (μ univ + μ (Aᶜ ∩ Bᶜ)) := by ac_rfl
  constructor
  · intro heq; rw [← heq] at hsum
    have hle_ab := ((le_self_add.trans_eq h3.symm).trans_lt (lt_top_iff_ne_top.mpr hfin)).ne
    exact (ENNReal.add_right_inj hle_ab).mp (by simpa only [add_assoc] using hsum)
  · intro heq; rw [heq] at hsum
    have hle_mod : μ univ + μ (Aᶜ ∩ Bᶜ) ≠ ⊤ := ENNReal.add_ne_top.mpr
      ⟨hfin, ((le_add_self.trans_eq h3.symm).trans_lt (lt_top_iff_ne_top.mpr hfin)).ne⟩
    exact ((ENNReal.add_right_inj hle_mod).mp (by
      calc (μ univ + μ (Aᶜ ∩ Bᶜ)) + (μ A + μ B) = μ A + μ B + (μ univ + μ (Aᶜ ∩ Bᶜ)) := by ac_rfl
        _ = μ (A ∪ B) + (μ univ + μ (Aᶜ ∩ Bᶜ)) := hsum
        _ = (μ univ + μ (Aᶜ ∩ Bᶜ)) + μ (A ∪ B) := by ac_rfl)).symm

private lemma grubb_half_ennreal {μ : Set X → ℝ≥0∞} (hfin : μ univ ≠ ⊤)
    (P Q : Set X → Prop) (hPQ : ∀ s, Q s → P sᶜ) (hPQ_oc : ∀ s, Q s → IsOpenOrClosed s)
    (hcompl_oc : ∀ A : Set X, IsOpenOrClosed A → μ univ = μ A + μ Aᶜ)
    (h1 : ∀ U V : Set X, P U → P V → Disjoint U V → μ (U ∪ V) = μ U + μ V)
    (h2 : ∀ U V : Set X, P U → P V → U ∪ V = univ → μ U + μ V = μ univ + μ (U ∩ V))
    (hQunion : ∀ C K : Set X, Q C → Q K → IsOpenOrClosed (C ∪ K))
    (hPunion : ∀ U V : Set X, P U → P V → IsOpenOrClosed (U ∪ V)) :
    (∀ C K : Set X, Q C → Q K → Disjoint C K → μ (C ∪ K) = μ C + μ K) ∧
    (∀ C K : Set X, Q C → Q K → C ∪ K = univ → μ C + μ K = μ univ + μ (C ∩ K)) := by
  refine ⟨fun C K hC hK hCK ↦ ?_, fun C K hC hK hCK ↦ ?_⟩
  · exact (add_iff_modular_compl_ennreal hfin hcompl_oc (hPQ_oc C hC) (hPQ_oc K hK)
      (hQunion C K hC hK)).mpr
      (h2 Cᶜ Kᶜ (hPQ C hC) (hPQ K hK) (by rw [← compl_inter, hCK.inter_eq, compl_empty]))
  · have hdisj : Disjoint Cᶜ Kᶜ := by
      rw [disjoint_iff_inter_eq_empty, ← compl_union, hCK, compl_univ]
    simpa only [compl_compl] using (add_iff_modular_compl_ennreal hfin hcompl_oc (hPQ_oc C hC).compl
      (hPQ_oc K hK).compl (hPunion Cᶜ Kᶜ (hPQ C hC) (hPQ K hK))).mp
      (h1 Cᶜ Kᶜ (hPQ C hC) (hPQ K hK) hdisj)

private lemma grubb_open_iff_closed_ennreal {μ : Set X → ℝ≥0∞} (hfin : μ univ < ⊤) :
    ((∀ U V : Set X, IsOpen U → IsOpen V → Disjoint U V → μ (U ∪ V) = μ U + μ V) ∧
     (∀ U V : Set X, IsOpen U → IsOpen V → U ∪ V = univ → μ U + μ V = μ univ + μ (U ∩ V)) ∧
     (∀ U : Set X, IsOpen U → μ univ = μ U + μ Uᶜ)) ↔
    ((∀ C K : Set X, IsClosed C → IsClosed K → Disjoint C K → μ (C ∪ K) = μ C + μ K) ∧
     (∀ C K : Set X, IsClosed C → IsClosed K → C ∪ K = univ → μ C + μ K = μ univ + μ (C ∩ K)) ∧
     (∀ C : Set X, IsClosed C → μ univ = μ C + μ Cᶜ)) := by
  have h3_equiv : (∀ U : Set X, IsOpen U → μ univ = μ U + μ Uᶜ) ↔
      (∀ C : Set X, IsClosed C → μ univ = μ C + μ Cᶜ) :=
    ⟨fun h C hC ↦ by simpa only [compl_compl, add_comm] using h Cᶜ hC.isOpen_compl,
     fun h U hU ↦ by simpa only [compl_compl, add_comm] using h Uᶜ (IsOpen.isClosed_compl hU)⟩
  constructor
  · rintro ⟨h1, h2, h3⟩; have h3c := h3_equiv.mp h3
    have hr := grubb_half_ennreal hfin.ne IsOpen IsClosed (fun _ h ↦ h.isOpen_compl)
      (fun _ h ↦ isOpenOrClosed_of_isClosed h)
      (fun A hA ↦ (isOpenOrClosed_iff.mp hA).elim (h3 A) (h3c A))
      h1 h2 (fun _ _ hC hK ↦ isOpenOrClosed_of_isClosed (hC.union hK))
      (fun _ _ hU hV ↦ isOpenOrClosed_of_isOpen (hU.union hV))
    exact ⟨hr.1, hr.2, h3c⟩
  · rintro ⟨hc1, hc2, h3c⟩; have h3 := h3_equiv.mpr h3c
    have hr := grubb_half_ennreal hfin.ne IsClosed IsOpen (fun _ h ↦ IsOpen.isClosed_compl h)
      (fun _ h ↦ isOpenOrClosed_of_isOpen h)
      (fun A hA ↦ (isOpenOrClosed_iff.mp hA).elim (h3 A) (h3c A))
      hc1 hc2 (fun _ _ hU hV ↦ isOpenOrClosed_of_isOpen (hU.union hV))
      (fun _ _ hC hK ↦ isOpenOrClosed_of_isClosed (hC.union hK))
    exact ⟨hr.1, hr.2, h3⟩

private lemma modular_of_add_open_compl {α : Type*} [AddCommMonoid α] {f : Set X → α}
    (hadd : ∀ A B : Set X, IsOpenOrClosed A → IsOpenOrClosed B → IsOpenOrClosed (A ∪ B) →
      Disjoint A B → f (A ∪ B) = f A + f B)
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) :
    f U + f V = f univ + f (U ∩ V) := by
  have hdecomp : (U ∩ V) ∪ Vᶜ = U := by
    ext x; exact ⟨fun hx ↦ hx.elim (fun h ↦ h.1) fun hxV ↦
      (eq_univ_iff_forall.mp hUV x).resolve_right hxV,
      fun hxU ↦ by_cases (fun hxV : x ∈ V ↦ Or.inl ⟨hxU, hxV⟩) Or.inr⟩
  have hU_eq : f U = f (U ∩ V) + f Vᶜ := by
    have h := hadd (U ∩ V) Vᶜ (isOpenOrClosed_of_isOpen (hU.inter hV))
      (isOpenOrClosed_of_isClosed (IsOpen.isClosed_compl hV))
      (by rw [hdecomp]; exact isOpenOrClosed_of_isOpen hU)
      (disjoint_left.mpr fun _ hx hxV ↦ hxV hx.2)
    simpa only [hdecomp] using h
  have huniv_eq : f univ = f V + f Vᶜ := by
    have h := hadd V Vᶜ (isOpenOrClosed_of_isOpen hV)
      (isOpenOrClosed_of_isClosed (IsOpen.isClosed_compl hV))
      (by rw [union_compl_self]; exact isOpenOrClosed_univ) disjoint_compl_right
    simpa only [union_compl_self] using h
  rw [hU_eq, huniv_eq]; ac_rfl

/-- **Grubb's open-set equivalence**: finite additivity on `IsOpenOrClosed` via open sets. -/
theorem addOnOpenOrClosed_iff_grubb_open :
    (∀ A B : Set X, IsOpenOrClosed A → IsOpenOrClosed B → IsOpenOrClosed (A ∪ B) →
      Disjoint A B → ν (A ∪ B) = ν A + ν B) ↔
    ((∀ U V : Set X, IsOpen U → IsOpen V → Disjoint U V → ν (U ∪ V) = ν U + ν V) ∧
     (∀ U V : Set X, IsOpen U → IsOpen V → U ∪ V = univ → ν U + ν V = ν univ + ν (U ∩ V)) ∧
     (∀ U : Set X, IsOpen U → ν univ = ν U + ν Uᶜ)) := by
  constructor
  · intro hadd
    refine ⟨fun U V hU hV hUV ↦ hadd U V (isOpenOrClosed_of_isOpen hU)
      (isOpenOrClosed_of_isOpen hV) (isOpenOrClosed_of_isOpen (hU.union hV)) hUV,
      fun U V hU hV hUV ↦ modular_of_add_open_compl hadd hU hV hUV, fun U hU ↦ ?_⟩
    simpa only [union_compl_self] using hadd U Uᶜ (isOpenOrClosed_of_isOpen hU)
      (isOpenOrClosed_of_isClosed (IsOpen.isClosed_compl hU))
      (by rw [union_compl_self]; exact isOpenOrClosed_univ) disjoint_compl_right
  · rintro ⟨h1, h2, h3⟩
    let μE : Set X → ℝ≥0∞ := fun s ↦ (ν s : ℝ≥0∞)
    have hgo : (∀ U V : Set X, IsOpen U → IsOpen V → Disjoint U V → μE (U ∪ V) = μE U + μE V) ∧
        (∀ U V : Set X, IsOpen U → IsOpen V → U ∪ V = univ →
          μE U + μE V = μE univ + μE (U ∩ V)) ∧
        (∀ U : Set X, IsOpen U → μE univ = μE U + μE Uᶜ) :=
      ⟨fun U V hU hV hUV ↦ (ENNReal.coe_inj.mpr (h1 U V hU hV hUV)).trans (ENNReal.coe_add _ _),
       fun U V hU hV hUV ↦ by
         have h := congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (h2 U V hU hV hUV)
         simpa only [ENNReal.coe_add] using h,
       fun U hU ↦ (ENNReal.coe_inj.mpr (h3 U hU)).trans (ENNReal.coe_add _ _)⟩
    obtain ⟨hc1, -, h3c⟩ := (grubb_open_iff_closed_ennreal (μ := μE) ENNReal.coe_lt_top).mp hgo
    have hcomplE : ∀ A : Set X, IsOpenOrClosed A → μE univ = μE A + μE Aᶜ := fun A hA ↦
      (isOpenOrClosed_iff.mp hA).elim (hgo.2.2 A) (h3c A)
    intro A B hA hB hAB hdisj
    exact ENNReal.coe_injective <| by
      simpa only [ENNReal.coe_add] using
        add_isOpenOrClosed_of_open_closed_compl ENNReal.coe_ne_top hgo.1 hc1 hcomplE hA hB hAB hdisj

/-- **Grubb's closed-set equivalence**: finite additivity on `IsOpenOrClosed` via closed sets. -/
theorem addOnOpenOrClosed_iff_grubb_closed :
    (∀ A B : Set X, IsOpenOrClosed A → IsOpenOrClosed B → IsOpenOrClosed (A ∪ B) →
      Disjoint A B → ν (A ∪ B) = ν A + ν B) ↔
    ((∀ C K : Set X, IsClosed C → IsClosed K → Disjoint C K → ν (C ∪ K) = ν C + ν K) ∧
     (∀ C K : Set X, IsClosed C → IsClosed K → C ∪ K = univ → ν C + ν K = ν univ + ν (C ∩ K)) ∧
     (∀ C : Set X, IsClosed C → ν univ = ν C + ν Cᶜ)) := by
  rw [addOnOpenOrClosed_iff_grubb_open]
  let μE : Set X → ℝ≥0∞ := fun s ↦ (ν s : ℝ≥0∞)
  simpa only [μE, ← ENNReal.coe_add, ENNReal.coe_inj] using
    grubb_open_iff_closed_ennreal (μ := μE) ENNReal.coe_lt_top

/-- Grubb's open-set characterization of `PaperLib.MeasureTheory.IsCompactTopologicalMeasure`. -/
theorem isCompactTopologicalMeasure_iff_grubb_open :
    IsCompactTopologicalMeasure ν ↔
      (∀ U V : Set X, IsOpen U → IsOpen V → Disjoint U V → ν (U ∪ V) = ν U + ν V) ∧
      (∀ U V : Set X, IsOpen U → IsOpen V → U ∪ V = univ → ν U + ν V = ν univ + ν (U ∩ V)) ∧
      (∀ U : Set X, IsOpen U → ν univ = ν U + ν Uᶜ) ∧
      (∀ U : Set X, IsOpen U → ν U = ⨆ (C : Set X) (_ : IsClosed C ∧ C ⊆ U), ν C) := by
  rw [isCompactTopologicalMeasure_iff, addOnOpenOrClosed_iff_grubb_open, and_assoc, and_assoc]

/-- Grubb's closed-set characterization of `PaperLib.MeasureTheory.IsCompactTopologicalMeasure`. -/
theorem isCompactTopologicalMeasure_iff_grubb_closed :
    IsCompactTopologicalMeasure ν ↔
      (∀ C K : Set X, IsClosed C → IsClosed K → Disjoint C K → ν (C ∪ K) = ν C + ν K) ∧
      (∀ C K : Set X, IsClosed C → IsClosed K → C ∪ K = univ → ν C + ν K = ν univ + ν (C ∩ K)) ∧
      (∀ C : Set X, IsClosed C → ν univ = ν C + ν Cᶜ) ∧
      (∀ U : Set X, IsOpen U → ν U = ⨆ (C : Set X) (_ : IsClosed C ∧ C ⊆ U), ν C) := by
  rw [isCompactTopologicalMeasure_iff, addOnOpenOrClosed_iff_grubb_closed, and_assoc, and_assoc]

/-- **Grubb's open-set characterization** for finite topological measures on compact Hausdorff
spaces. -/
theorem isTopologicalMeasure_iff_grubb_open_of_lt_top [CompactSpace X] [T2Space X]
    (hfin : μ univ < ⊤) :
    IsTopologicalMeasure μ ↔
      (∀ U V : Set X, IsOpen U → IsOpen V → Disjoint U V → μ (U ∪ V) = μ U + μ V) ∧
      (∀ U V : Set X, IsOpen U → IsOpen V → U ∪ V = univ → μ U + μ V = μ univ + μ (U ∩ V)) ∧
      (∀ U : Set X, IsOpen U → μ univ = μ U + μ Uᶜ) ∧
      IsInnerCompactRegular μ := by
  constructor
  · intro hμ
    have hadd_oc : ∀ A B : Set X, IsOpenOrClosed A → IsOpenOrClosed B → IsOpenOrClosed (A ∪ B) →
        Disjoint A B → μ (A ∪ B) = μ A + μ B := fun A B hA hB hAB ↦
      hμ.add_of_isOpenOrCompact
        (hA.elim isOpenOrCompact_of_isOpen fun h ↦ isOpenOrCompact_of_isCompact h.isCompact)
        (hB.elim isOpenOrCompact_of_isOpen fun h ↦ isOpenOrCompact_of_isCompact h.isCompact)
        (hAB.elim isOpenOrCompact_of_isOpen fun h ↦ isOpenOrCompact_of_isCompact h.isCompact)
    refine ⟨hμ.addOnDisjointOpens, fun U V hU hV hUV ↦ modular_of_add_open_compl hadd_oc hU hV hUV,
      fun U hU ↦ ?_, hμ.isInnerCompactRegular⟩
    simpa only [union_compl_self] using hadd_oc U Uᶜ (isOpenOrClosed_of_isOpen hU)
      (isOpenOrClosed_of_isClosed (IsOpen.isClosed_compl hU))
      (by rw [union_compl_self]; exact isOpenOrClosed_univ) disjoint_compl_right
  · rintro ⟨g1, g2, g3, g4⟩
    obtain ⟨gc1, -, hcompl⟩ := (grubb_open_iff_closed_ennreal hfin).mp ⟨g1, g2, g3⟩
    have hTM3 := isOuterOpenRegular_of_isInnerCompactRegular_compl hfin g4 hcompl
    exact isTopologicalMeasure_of_compactSpace hfin g4 hTM3 hcompl
      (Or.inl fun C K hC hK hCK ↦ gc1 C K hC.isClosed hK.isClosed hCK)

/-- **Grubb's closed-set characterization** for finite topological measures on compact Hausdorff
spaces. -/
theorem isTopologicalMeasure_iff_grubb_closed_of_lt_top [CompactSpace X] [T2Space X]
    (hfin : μ univ < ⊤) :
    IsTopologicalMeasure μ ↔
      (∀ C K : Set X, IsClosed C → IsClosed K → Disjoint C K → μ (C ∪ K) = μ C + μ K) ∧
      (∀ C K : Set X, IsClosed C → IsClosed K → C ∪ K = univ → μ C + μ K = μ univ + μ (C ∩ K)) ∧
      (∀ C : Set X, IsClosed C → μ univ = μ C + μ Cᶜ) ∧
      IsInnerCompactRegular μ := by
  rw [isTopologicalMeasure_iff_grubb_open_of_lt_top hfin]
  have h := grubb_open_iff_closed_ennreal hfin
  exact ⟨fun ⟨g1, g2, g3, g4⟩ ↦ ⟨(h.mp ⟨g1, g2, g3⟩).1, (h.mp ⟨g1, g2, g3⟩).2.1,
    (h.mp ⟨g1, g2, g3⟩).2.2, g4⟩,
    fun ⟨gc1, gc2, gc3, g4⟩ ↦ ⟨(h.mpr ⟨gc1, gc2, gc3⟩).1, (h.mpr ⟨gc1, gc2, gc3⟩).2.1,
    (h.mpr ⟨gc1, gc2, gc3⟩).2.2, g4⟩⟩

end CompactCharacterizations

/-! ### Concrete Dirac topological measure witnesses -/

section Dirac

variable {X : Type*} {x₀ : X} {s : Set X}

/-- The extended-real Dirac set function concentrated at `x₀ : X`. -/
@[expose] noncomputable def diracTopologicalMeasure (x₀ : X) (s : Set X) : ℝ≥0∞ := by
  classical
  exact if x₀ ∈ s then 1 else 0

lemma diracTopologicalMeasure_def (x₀ : X) (s : Set X) :
    diracTopologicalMeasure x₀ s = @ite ℝ≥0∞ (x₀ ∈ s) (Classical.propDecidable _) 1 0 := rfl

@[simp, grind =] theorem diracTopologicalMeasure_of_mem (hx : x₀ ∈ s) :
    diracTopologicalMeasure x₀ s = 1 := by
  classical
  dsimp only [diracTopologicalMeasure]
  exact ite_eq_left hx

@[simp, grind =] theorem diracTopologicalMeasure_of_notMem (hx : x₀ ∉ s) :
    diracTopologicalMeasure x₀ s = 0 := by
  classical
  dsimp only [diracTopologicalMeasure]
  exact ite_eq_right hx

/-- `PaperLib.MeasureTheory.diracTopologicalMeasure` takes values at most `1`. -/
theorem diracTopologicalMeasure_le_one (x₀ : X) (s : Set X) :
    diracTopologicalMeasure x₀ s ≤ 1 := by
  by_cases hx : x₀ ∈ s <;> simp [hx]

/-- `PaperLib.MeasureTheory.diracTopologicalMeasure` is compact-finite on every topological
space. -/
theorem isCompactFinite_diracTopologicalMeasure [TopologicalSpace X] (x₀ : X) :
    IsCompactFinite (diracTopologicalMeasure x₀) :=
  fun s _ ↦ (diracTopologicalMeasure_le_one x₀ s).trans_lt ENNReal.one_lt_top

/-- In any $T_1$ space, `PaperLib.MeasureTheory.diracTopologicalMeasure x₀` is a topological
measure. -/
theorem isTopologicalMeasure_diracTopologicalMeasure [TopologicalSpace X] [T1Space X] (x₀ : X) :
    IsTopologicalMeasure (diracTopologicalMeasure x₀) := by
  refine ⟨fun A B _ _ _ hdisj ↦ ?_, fun U _ ↦ ?_, fun F _ ↦ ?_,
    ⟨univ, isOpenOrClosed_univ, by simp⟩⟩
  · by_cases hxA : x₀ ∈ A <;> by_cases hxB : x₀ ∈ B
    · exact False.elim (disjoint_left.mp hdisj hxA hxB)
    all_goals simp [hxA, hxB]
  · refine le_antisymm ?_ (iSup₂_le fun K ⟨_, hKU⟩ ↦ ?_)
    · by_cases hxU : x₀ ∈ U
      · rw [diracTopologicalMeasure_of_mem hxU]
        exact (le_iSup₂ (f := fun K (_ : IsCompact K ∧ K ⊆ U) ↦ diracTopologicalMeasure x₀ K)
          {x₀} ⟨isCompact_singleton, singleton_subset_iff.mpr hxU⟩).trans' (by simp)
      · simp [hxU]
    · by_cases hxK : x₀ ∈ K <;> simp [hxK, fun h ↦ hKU h]
  · refine le_antisymm (le_iInf₂ fun U ⟨_, hFU⟩ ↦ ?_) ?_
    · by_cases hxF : x₀ ∈ F <;> simp [hxF, fun h ↦ hFU h]
    · by_cases hxF : x₀ ∈ F
      · rw [diracTopologicalMeasure_of_mem hxF]
        exact (iInf₂_le (f := fun U (_ : IsOpen U ∧ F ⊆ U) ↦ diracTopologicalMeasure x₀ U)
          univ ⟨isOpen_univ, subset_univ F⟩).trans (diracTopologicalMeasure_le_one x₀ univ)
      · rw [diracTopologicalMeasure_of_notMem hxF]
        exact (iInf₂_le (f := fun U (_ : IsOpen U ∧ F ⊆ U) ↦ diracTopologicalMeasure x₀ U)
          {x₀}ᶜ ⟨isClosed_singleton.isOpen_compl, subset_compl_singleton_iff.mpr hxF⟩).trans_eq
          (diracTopologicalMeasure_of_notMem (by simp))

/-- The real-valued Dirac set function concentrated at `x₀ : X` for compact topological measures. -/
@[expose] noncomputable def diracCompactTopologicalMeasure (x₀ : X) (s : Set X) : ℝ≥0 := by
  classical
  exact if x₀ ∈ s then 1 else 0

lemma diracCompactTopologicalMeasure_def (x₀ : X) (s : Set X) :
    diracCompactTopologicalMeasure x₀ s = @ite ℝ≥0 (x₀ ∈ s) (Classical.propDecidable _) 1 0 := rfl

@[simp, grind =] theorem diracCompactTopologicalMeasure_of_mem (hx : x₀ ∈ s) :
    diracCompactTopologicalMeasure x₀ s = 1 := by
  classical
  dsimp only [diracCompactTopologicalMeasure]
  exact ite_eq_left hx

@[simp, grind =] theorem diracCompactTopologicalMeasure_of_notMem (hx : x₀ ∉ s) :
    diracCompactTopologicalMeasure x₀ s = 0 := by
  classical
  dsimp only [diracCompactTopologicalMeasure]
  exact ite_eq_right hx

/-- In any $T_1$ space, `PaperLib.MeasureTheory.diracCompactTopologicalMeasure x₀` is a compact
topological measure. -/
theorem isCompactTopologicalMeasure_diracCompactTopologicalMeasure [TopologicalSpace X]
    [T1Space X] (x₀ : X) : IsCompactTopologicalMeasure (diracCompactTopologicalMeasure x₀) := by
  refine ⟨fun A B _ _ _ hdisj ↦ ?_, fun U _ ↦ ?_⟩
  · by_cases hxA : x₀ ∈ A <;> by_cases hxB : x₀ ∈ B
    · exact False.elim (disjoint_left.mp hdisj hxA hxB)
    all_goals simp [hxA, hxB]
  · refine le_antisymm ?_ (ciSup₂_le' fun C ⟨_, hCU⟩ ↦ ?_)
    · by_cases hxU : x₀ ∈ U
      · rw [diracCompactTopologicalMeasure_of_mem hxU]
        have hb_outer : BddAbove (⋃ C : Set X, range fun (_ : IsClosed C ∧ C ⊆ U) ↦
            diracCompactTopologicalMeasure x₀ C) := by
          refine ⟨1, ?_⟩; rintro _ ⟨_, ⟨C, rfl⟩, ⟨_, rfl⟩⟩
          by_cases hxC : x₀ ∈ C <;> simp [hxC]
        exact (diracCompactTopologicalMeasure_of_mem (mem_singleton x₀)).symm.trans_le
          (le_ciSup₂ hb_outer {x₀} ⟨isClosed_singleton, singleton_subset_iff.mpr hxU⟩)
      · simp [hxU]
    · by_cases hxC : x₀ ∈ C <;> simp [hxC, fun h ↦ hCU h]

/-- The Dirac topological measure at `0` on `ℝ` is a compact-finite topological measure on a
noncompact locally compact Hausdorff space. -/
theorem isTopologicalMeasure_diracTopologicalMeasure_real :
    IsTopologicalMeasure (diracTopologicalMeasure (0 : ℝ)) ∧
      IsCompactFinite (diracTopologicalMeasure (0 : ℝ)) :=
  ⟨isTopologicalMeasure_diracTopologicalMeasure (0 : ℝ),
    isCompactFinite_diracTopologicalMeasure (0 : ℝ)⟩

end Dirac

end PaperLib.MeasureTheory
