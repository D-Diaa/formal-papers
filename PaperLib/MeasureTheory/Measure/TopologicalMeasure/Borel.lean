module

public import PaperLib.MeasureTheory.Measure.TopologicalMeasure.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Regular Borel Measure Restrictions and Subadditive Borel Extensions

This module connects topological measures to regular Borel measures on Hausdorff spaces:
1. Every outer regular Borel measure that is inner compact regular on open sets restricts on open
   and closed sets to a topological measure (`PaperLib.MeasureTheory.Measure.isTopologicalMeasure`),
   which is compact-finite precisely when the Borel measure is finite on compact sets (hence
   Radon). In particular, every `MeasureTheory.Measure.Regular` Borel measure restricts to a
   compact-finite topological measure
   (`PaperLib.MeasureTheory.Measure.Regular.isTopologicalMeasure`).
2. For any topological measure $\mu$ on a Hausdorff space $X$, subadditivity on compact pairs
   (`PaperLib.MeasureTheory.SubaddOnCompacts`) is equivalent to subadditivity on open pairs
   (`PaperLib.MeasureTheory.SubaddOnOpens`) via
   `PaperLib.MeasureTheory.isTopologicalMeasure_subaddOnCompacts_iff_subaddOnOpens`.
3. Under open subadditivity, the open-cover Carathéodory outer measure
   `PaperLib.MeasureTheory.topologicalMeasureOuterMeasure` extends $\mu$ on all open and closed
   sets, renders every open set Carathéodory measurable, and restricts on any Borel space to a
   unique outer regular, inner compact regular (on open sets) Borel measure
   `PaperLib.MeasureTheory.topologicalMeasureBorelExtension`. This yields the three-way
   equivalence `PaperLib.MeasureTheory.subadd_tfae`, with `MeasureTheory.Measure.Regular`
   characterized by `PaperLib.MeasureTheory.IsCompactFinite` and inner closed regularity on all
   measurable sets holding whenever $\mu(\mathrm{univ}) < \infty$.
4. Concrete examples verify that Lebesgue measure `MeasureTheory.volume` on `ℝ` and
   `PaperLib.MeasureTheory.diracTopologicalMeasure` on Hausdorff Borel spaces satisfy these
   theorems and recover `MeasureTheory.volume` and `MeasureTheory.Measure.dirac`, respectively.

All results in this module are proved under standard Lean axioms.

## Main definitions

- `PaperLib.MeasureTheory.SubaddOnCompacts`, `PaperLib.MeasureTheory.SubaddOnOpens`:
  subadditivity predicates on compact and open pairs.
- `PaperLib.MeasureTheory.topologicalMeasureOuterMeasure`,
  `PaperLib.MeasureTheory.topologicalMeasureBorelExtension`: open-cover Carathéodory outer measure
  and unique regular Borel measure extension.

## Main results

- `PaperLib.MeasureTheory.Measure.isTopologicalMeasure`,
  `PaperLib.MeasureTheory.Measure.isCompactFinite_iff_isFiniteMeasureOnCompacts`,
  `PaperLib.MeasureTheory.Measure.isCompactFinite_of_isFiniteMeasureOnCompacts`,
  `PaperLib.MeasureTheory.Measure.regular_iff_isCompactFinite`,
  `PaperLib.MeasureTheory.Measure.Regular.isTopologicalMeasure`: restriction of regular Borel
  measures to topological measures.
- `PaperLib.MeasureTheory.IsTopologicalMeasure.iUnion_le_of_subaddOnOpens`,
  `PaperLib.MeasureTheory.isTopologicalMeasure_subaddOnCompacts_iff_subaddOnOpens`: countable open
  subadditivity and equivalence between compact and open subadditivity.
- `PaperLib.MeasureTheory.isCaratheodory_topologicalMeasureOuterMeasure_of_isOpen`,
  `PaperLib.MeasureTheory.outerRegular_topologicalMeasureBorelExtension`,
  `PaperLib.MeasureTheory.innerRegularWRT_topologicalMeasureBorelExtension`,
  `PaperLib.MeasureTheory.eq_topologicalMeasureBorelExtension`,
  `PaperLib.MeasureTheory.topologicalMeasureBorelExtension_unique`,
  `PaperLib.MeasureTheory.regular_topologicalMeasureBorelExtension_iff`,
  `PaperLib.MeasureTheory.innerRegularWRT_isClosed_topologicalMeasureBorelExtension`,
  `PaperLib.MeasureTheory.subadd_tfae`: regularity, uniqueness, Radon characterization, finite-mass
  inner closed regularity, and the subadditive Borel extension equivalence.
- `PaperLib.MeasureTheory.isTopologicalMeasure_volume_real`,
  `PaperLib.MeasureTheory.isCompactFinite_volume_real`,
  `PaperLib.MeasureTheory.topologicalMeasureBorelExtension_volume_real`,
  `PaperLib.MeasureTheory.topologicalMeasureBorelExtension_diracTopologicalMeasure`: Lebesgue and
  Dirac examples.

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

open _root_.MeasureTheory PaperLib.TopologicalSpace TopologicalSpace Set Filter
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

/-! ### Restriction of regular Borel measures -/

section Restriction

variable {X : Type*}

/-- Every outer regular Borel measure on a Hausdorff space that is inner compact regular on open
sets restricts to a topological measure. -/
theorem Measure.isTopologicalMeasure [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (m : Measure X) [m.OuterRegular]
    (hm : m.InnerRegularWRT IsCompact IsOpen) :
    IsTopologicalMeasure (fun s ↦ m s) := by
  have hm_oc : ∀ {s : Set X}, IsOpenOrCompact s → MeasurableSet s := fun hs ↦
    (isOpenOrCompact_iff.mp hs).elim IsOpen.measurableSet fun hk ↦ hk.isClosed.measurableSet
  refine ⟨fun A B _ hB _ hdisj ↦ ?_, fun U hU ↦ ?_, fun F _ ↦ ?_,
    ⟨∅, isOpenOrClosed_empty, by simp⟩⟩
  · exact measure_union hdisj (hm_oc hB)
  · dsimp only
    rw [hm.measure_eq_iSup hU]
    simp only [iSup_and]
    exact iSup_congr fun _ ↦ iSup_comm
  · dsimp only
    rw [Set.measure_eq_iInf_isOpen F m]
    simp only [iInf_and]
    exact iInf_congr fun _ ↦ iInf_comm

/-- A Borel measure is compact-finite as a set function if and only if it is finite on compact
sets. -/
theorem Measure.isCompactFinite_iff_isFiniteMeasureOnCompacts [TopologicalSpace X]
    [MeasurableSpace X] (m : Measure X) :
    IsCompactFinite (fun s ↦ m s) ↔ IsFiniteMeasureOnCompacts m :=
  ⟨fun h ↦ ⟨fun _ hK ↦ h _ hK⟩, fun _ _ hK ↦ hK.measure_lt_top⟩

/-- Every measure satisfying `IsFiniteMeasureOnCompacts` is compact-finite as a set function. -/
theorem Measure.isCompactFinite_of_isFiniteMeasureOnCompacts [TopologicalSpace X]
    [MeasurableSpace X] (m : Measure X) [IsFiniteMeasureOnCompacts m] :
    IsCompactFinite (fun s ↦ m s) :=
  fun _ hK ↦ hK.measure_lt_top

/-- An outer regular measure that is inner compact regular on open sets is `Measure.Regular` if
and only if it is compact-finite. -/
theorem Measure.regular_iff_isCompactFinite [TopologicalSpace X] [MeasurableSpace X]
    (m : Measure X) [m.OuterRegular] (hm : m.InnerRegularWRT IsCompact IsOpen) :
    m.Regular ↔ IsCompactFinite (fun s ↦ m s) :=
  ⟨fun _ ↦ Measure.isCompactFinite_of_isFiniteMeasureOnCompacts m,
    fun hcf ↦ { lt_top_of_isCompact := fun {_} hK ↦ hcf _ hK, innerRegular := hm }⟩

/-- Every `MeasureTheory.Measure.Regular` Borel measure on a Hausdorff space restricts to a
topological measure. -/
theorem Measure.Regular.isTopologicalMeasure [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (m : Measure X) [m.Regular] :
    IsTopologicalMeasure (fun s ↦ m s) :=
  Measure.isTopologicalMeasure m _root_.MeasureTheory.Measure.Regular.innerRegular

end Restriction

/-! ### Subadditivity on compact and open sets -/

section Subadditivity

variable {X : Type*} [TopologicalSpace X] {μ : Set X → ℝ≥0∞} {C K U V : Set X}

/-- Subadditivity of a set function on pairs of compact subsets:
$\mu(C \cup K) \le \mu(C) + \mu(K)$. -/
@[expose] def SubaddOnCompacts (μ : Set X → ℝ≥0∞) : Prop :=
  ∀ C K : Set X, IsCompact C → IsCompact K → μ (C ∪ K) ≤ μ C + μ K

/-- Explicit equational unfolding of `PaperLib.MeasureTheory.SubaddOnCompacts`. -/
lemma subaddOnCompacts_def (μ : Set X → ℝ≥0∞) :
    SubaddOnCompacts μ = (∀ C K : Set X, IsCompact C → IsCompact K → μ (C ∪ K) ≤ μ C + μ K) :=
  rfl

/-- Characterization of `PaperLib.MeasureTheory.SubaddOnCompacts`. -/
theorem subaddOnCompacts_iff :
    SubaddOnCompacts μ ↔ ∀ C K : Set X, IsCompact C → IsCompact K → μ (C ∪ K) ≤ μ C + μ K :=
  Iff.rfl

/-- Applying `PaperLib.MeasureTheory.SubaddOnCompacts` to a pair of compact subsets. -/
theorem SubaddOnCompacts.union_le (hμ : SubaddOnCompacts μ) (hC : IsCompact C)
    (hK : IsCompact K) : μ (C ∪ K) ≤ μ C + μ K :=
  hμ C K hC hK

/-- Subadditivity of a set function on pairs of open subsets:
$\mu(U \cup V) \le \mu(U) + \mu(V)$. -/
@[expose] def SubaddOnOpens (μ : Set X → ℝ≥0∞) : Prop :=
  ∀ U V : Set X, IsOpen U → IsOpen V → μ (U ∪ V) ≤ μ U + μ V

/-- Explicit equational unfolding of `PaperLib.MeasureTheory.SubaddOnOpens`. -/
lemma subaddOnOpens_def (μ : Set X → ℝ≥0∞) :
    SubaddOnOpens μ = (∀ U V : Set X, IsOpen U → IsOpen V → μ (U ∪ V) ≤ μ U + μ V) :=
  rfl

/-- Characterization of `PaperLib.MeasureTheory.SubaddOnOpens`. -/
theorem subaddOnOpens_iff :
    SubaddOnOpens μ ↔ ∀ U V : Set X, IsOpen U → IsOpen V → μ (U ∪ V) ≤ μ U + μ V :=
  Iff.rfl

/-- Applying `PaperLib.MeasureTheory.SubaddOnOpens` to a pair of open subsets. -/
theorem SubaddOnOpens.union_le (hμ : SubaddOnOpens μ) (hU : IsOpen U) (hV : IsOpen V) :
    μ (U ∪ V) ≤ μ U + μ V :=
  hμ U V hU hV

/-- Finite union subadditivity on open sets for a topological measure satisfying
`PaperLib.MeasureTheory.SubaddOnOpens`. -/
theorem IsTopologicalMeasure.biUnion_finset_le_of_subaddOnOpens {ι : Type*}
    (hμ : IsTopologicalMeasure μ) (hsub : SubaddOnOpens μ) {U : ι → Set X}
    (s : Finset ι) (hU : ∀ i ∈ s, IsOpen (U i)) :
    μ (⋃ i ∈ s, U i) ≤ ∑ i ∈ s, μ (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hμ.empty]
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hUa : IsOpen (U a) := hU a (Finset.mem_insert_self a s)
    have hUs : IsOpen (⋃ i ∈ s, U i) := isOpen_biUnion fun i hi ↦ hU i (Finset.mem_insert_of_mem hi)
    exact (hsub.union_le hUa hUs).trans
      (add_le_add_right (ih fun i hi ↦ hU i (Finset.mem_insert_of_mem hi)) _)

/-- Arbitrary union subadditivity on open sets for a topological measure satisfying
`PaperLib.MeasureTheory.SubaddOnOpens`, deduced via $\tau$-smoothness. -/
theorem IsTopologicalMeasure.iUnion_le_of_subaddOnOpens {ι : Type*} (hμ : IsTopologicalMeasure μ)
    (hsub : SubaddOnOpens μ) {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) :
    μ (⋃ i, U i) ≤ ∑' i, μ (U i) := by
  classical
  rw [tsum_eq_iSup_sum]
  have hUnion : ⋃ s : Finset ι, (⋃ i ∈ s, U i) = ⋃ i, U i := by
    ext x; simp only [mem_iUnion, exists_prop]
    exact ⟨fun ⟨_, i, _, hxi⟩ ↦ ⟨i, hxi⟩, fun ⟨i, hxi⟩ ↦ ⟨{i}, i, Finset.mem_singleton_self i, hxi⟩⟩
  have hsup := hμ.iSup_eq_of_monotone_isOpen (U := fun s : Finset ι ↦ ⋃ i ∈ s, U i)
    (fun s ↦ isOpen_biUnion fun i _ ↦ hU i) (fun _ _ hst ↦ biUnion_subset_biUnion_left hst)
  rw [← hUnion, hsup]
  exact iSup_le fun s ↦ (hμ.biUnion_finset_le_of_subaddOnOpens hsub s fun i _ ↦ hU i).trans
    (le_iSup (fun t : Finset ι ↦ ∑ i ∈ t, μ (U i)) s)

/-- On a Hausdorff space, a topological measure that is subadditive on open sets is subadditive on
compact sets. -/
theorem IsTopologicalMeasure.subaddOnCompacts_of_subaddOnOpens [T2Space X]
    (hμ : IsTopologicalMeasure μ) (hsub : SubaddOnOpens μ) : SubaddOnCompacts μ := by
  intro C K hC hK
  have hCKc : IsClosed (C ∪ K) := (hC.union hK).isClosed
  rw [hμ.eq_iInf_isOpen hC.isClosed, hμ.eq_iInf_isOpen hK.isClosed]
  refine ENNReal.le_iInf₂_add_iInf₂ fun U hU V hV ↦ ?_
  calc μ (C ∪ K) ≤ μ (U ∪ V) := hμ.mono (isOpenOrClosed_of_isClosed hCKc)
        (isOpenOrClosed_of_isOpen (hU.1.union hV.1)) (union_subset_union hU.2 hV.2)
    _ ≤ μ U + μ V := hsub.union_le hU.1 hV.1

/-- On a Hausdorff space, a topological measure that is subadditive on compact sets is subadditive
on open sets. -/
theorem IsTopologicalMeasure.subaddOnOpens_of_subaddOnCompacts [T2Space X]
    (hμ : IsTopologicalMeasure μ) (hsub : SubaddOnCompacts μ) : SubaddOnOpens μ := by
  intro U V hU hV
  rw [hμ.eq_iSup_isCompact (hU.union hV)]
  refine iSup₂_le fun K ⟨hK, hKUV⟩ ↦ ?_
  have hdisj : Disjoint (K \ U) (K \ V) := disjoint_left.mpr fun x ⟨hxK, hxU⟩ ⟨_, hxV⟩ ↦
    (hKUV hxK).elim hxU hxV
  obtain ⟨W₁, W₂, hW₁, hW₂, hKUW₁, hKVW₂, hWdisj⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hK.diff hU) (hK.diff hV) hdisj
  have hK₁sub : K \ W₁ ⊆ U := fun x ⟨hxK, hxW₁⟩ ↦
    by_contra fun hxU ↦ hxW₁ (hKUW₁ ⟨hxK, hxU⟩)
  have hK₂sub : K \ W₂ ⊆ V := fun x ⟨hxK, hxW₂⟩ ↦
    by_contra fun hxV ↦ hxW₂ (hKVW₂ ⟨hxK, hxV⟩)
  have hKeq : (K \ W₁) ∪ (K \ W₂) = K := by
    ext x
    exact ⟨fun hx ↦ hx.elim (fun h ↦ h.1) (fun h ↦ h.1), fun hxK ↦ by
      by_cases hxW₁ : x ∈ W₁
      · exact Or.inr ⟨hxK, fun hxW₂ ↦ disjoint_left.mp hWdisj hxW₁ hxW₂⟩
      · exact Or.inl ⟨hxK, hxW₁⟩⟩
  calc μ K = μ ((K \ W₁) ∪ (K \ W₂)) := congrArg μ hKeq.symm
    _ ≤ μ (K \ W₁) + μ (K \ W₂) := hsub.union_le (hK.diff hW₁) (hK.diff hW₂)
    _ ≤ μ U + μ V := add_le_add
        (hμ.le_of_isCompact_subset_isOpen (hK.diff hW₁) hU hK₁sub)
        (hμ.le_of_isCompact_subset_isOpen (hK.diff hW₂) hV hK₂sub)

/-- On a Hausdorff space, a topological measure is subadditive on compact sets if and only if it is
subadditive on open sets. -/
theorem isTopologicalMeasure_subaddOnCompacts_iff_subaddOnOpens [T2Space X]
    (hμ : IsTopologicalMeasure μ) : SubaddOnCompacts μ ↔ SubaddOnOpens μ :=
  ⟨hμ.subaddOnOpens_of_subaddOnCompacts, hμ.subaddOnCompacts_of_subaddOnOpens⟩

end Subadditivity

/-! ### Open-cover outer measure and regular Borel extension -/

section BorelExtension

variable {X : Type*} [TopologicalSpace X] {μ : Set X → ℝ≥0∞}

/-- The outer measure generated from open-set outer approximation:
$m^*(E) := \inf\{\mu(U) : U \text{ open},\; E \subseteq U\}$ wrapped via `OuterMeasure.boundedBy`.
When $\mu$ is a topological measure satisfying `PaperLib.MeasureTheory.SubaddOnOpens`, `m*` agrees
with the open-cover infimum on every subset of `X`. -/
@[expose] noncomputable def topologicalMeasureOuterMeasure (μ : Set X → ℝ≥0∞) : OuterMeasure X :=
  OuterMeasure.boundedBy fun s ↦ ⨅ (U : Set X) (_ : IsOpen U ∧ s ⊆ U), μ U

/-- Definitional unfolding of `PaperLib.MeasureTheory.topologicalMeasureOuterMeasure`. -/
lemma topologicalMeasureOuterMeasure_def (μ : Set X → ℝ≥0∞) :
    topologicalMeasureOuterMeasure μ =
      OuterMeasure.boundedBy fun s ↦ ⨅ (U : Set X) (_ : IsOpen U ∧ s ⊆ U), μ U :=
  rfl

/-- Upper bound on `PaperLib.MeasureTheory.topologicalMeasureOuterMeasure` by any open superset. -/
theorem topologicalMeasureOuterMeasure_le_of_isOpen {s U : Set X} (hU : IsOpen U) (hsU : s ⊆ U) :
    topologicalMeasureOuterMeasure μ s ≤ μ U :=
  (OuterMeasure.boundedBy_le s).trans (iInf₂_le U ⟨hU, hsU⟩)

private lemma openOuterInf_iUnion_le (hμ : IsTopologicalMeasure μ) (hsub : SubaddOnOpens μ)
    (f : ℕ → Set X) :
    (⨅ (U : Set X) (_ : IsOpen U ∧ (⋃ i, f i) ⊆ U), μ U) ≤
      ∑' i, ⨅ (U : Set X) (_ : IsOpen U ∧ f i ⊆ U), μ U := by
  let a : Set X → ℝ≥0∞ := fun s ↦ ⨅ (U : Set X) (_ : IsOpen U ∧ s ⊆ U), μ U
  change a (⋃ i, f i) ≤ ∑' i, a (f i)
  by_cases htop : (∑' i, a (f i)) = ⊤
  · rw [htop]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨δ, hδpos, hδsum⟩ :=
    ENNReal.exists_pos_sum_of_countable' (ENNReal.coe_pos.mpr hε).ne' ℕ
  have hchoice : ∀ i : ℕ, ∃ U : Set X, IsOpen U ∧ f i ⊆ U ∧ μ U < a (f i) + δ i := fun i ↦ by
    have hfin_i : a (f i) ≠ ⊤ := ne_top_of_le_ne_top htop (le_tsum (fun j ↦ a (f j)) i)
    have hlt_i : a (f i) < a (f i) + δ i := ENNReal.lt_add_right hfin_i (hδpos i).ne'
    obtain ⟨U, hU⟩ := iInf_lt_iff.mp hlt_i
    obtain ⟨⟨hUo, hfU⟩, hU_lt⟩ := iInf_lt_iff.mp hU
    exact ⟨U, hUo, hfU, hU_lt⟩
  choose U hUo hfU hU_lt using hchoice
  calc a (⋃ i, f i) ≤ μ (⋃ i, U i) := iInf₂_le (⋃ i, U i) ⟨isOpen_iUnion hUo, iUnion_mono hfU⟩
    _ ≤ ∑' i, μ (U i) := hμ.iUnion_le_of_subaddOnOpens hsub hUo
    _ ≤ ∑' i, (a (f i) + δ i) := tsum_le_tsum fun i ↦ (hU_lt i).le
    _ = (∑' i, a (f i)) + ∑' i, δ i := tsum_add
    _ ≤ (∑' i, a (f i)) + ε := add_le_add_right hδsum.le _

/-- Evaluation of `PaperLib.MeasureTheory.topologicalMeasureOuterMeasure` as the open-cover infimum
when $\mu$ is a topological measure satisfying `PaperLib.MeasureTheory.SubaddOnOpens`. -/
theorem topologicalMeasureOuterMeasure_apply (hμ : IsTopologicalMeasure μ)
    (hsub : SubaddOnOpens μ) (s : Set X) :
    topologicalMeasureOuterMeasure μ s = ⨅ (U : Set X) (_ : IsOpen U ∧ s ⊆ U), μ U := by
  refine OuterMeasure.boundedBy_eq s ?_ (fun t hst ↦ ?_) (openOuterInf_iUnion_le hμ hsub)
  · exact le_zero_iff.mp ((iInf₂_le (∅ : Set X) ⟨isOpen_empty, empty_subset ∅⟩).trans_eq hμ.empty)
  · exact le_iInf₂ fun U ⟨hU, htU⟩ ↦ iInf₂_le U ⟨hU, hst.trans htU⟩

/-- Agreement of `PaperLib.MeasureTheory.topologicalMeasureOuterMeasure` with $\mu$ on open
sets. -/
theorem topologicalMeasureOuterMeasure_eq_of_isOpen (hμ : IsTopologicalMeasure μ)
    (hsub : SubaddOnOpens μ) {U : Set X} (hU : IsOpen U) :
    topologicalMeasureOuterMeasure μ U = μ U := by
  rw [topologicalMeasureOuterMeasure_apply hμ hsub U]
  exact le_antisymm (iInf₂_le U ⟨hU, Subset.rfl⟩)
    (le_iInf₂ fun V ⟨hV, hUV⟩ ↦
      hμ.mono (isOpenOrClosed_of_isOpen hU) (isOpenOrClosed_of_isOpen hV) hUV)

/-- Agreement of `PaperLib.MeasureTheory.topologicalMeasureOuterMeasure` with $\mu$ on closed
sets. -/
theorem topologicalMeasureOuterMeasure_eq_of_isClosed (hμ : IsTopologicalMeasure μ)
    (hsub : SubaddOnOpens μ) {F : Set X} (hF : IsClosed F) :
    topologicalMeasureOuterMeasure μ F = μ F := by
  rw [topologicalMeasureOuterMeasure_apply hμ hsub F, ← hμ.eq_iInf_isOpen hF]

/-- Agreement of `PaperLib.MeasureTheory.topologicalMeasureOuterMeasure` with $\mu$ on open or
closed sets. -/
theorem topologicalMeasureOuterMeasure_eq_of_isOpenOrClosed (hμ : IsTopologicalMeasure μ)
    (hsub : SubaddOnOpens μ) {A : Set X} (hA : IsOpenOrClosed A) :
    topologicalMeasureOuterMeasure μ A = μ A :=
  (isOpenOrClosed_iff.mp hA).elim (topologicalMeasureOuterMeasure_eq_of_isOpen hμ hsub)
    (topologicalMeasureOuterMeasure_eq_of_isClosed hμ hsub)

private lemma exists_isCompact_le_add_of_isOpen (hμ : IsTopologicalMeasure μ)
    {V : Set X} (hV : IsOpen V) (hVfin : μ V ≠ ⊤) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ V ∧ μ V ≤ μ K + δ := by
  by_cases h0 : μ V = 0
  · exact ⟨∅, isCompact_empty, empty_subset V, by simp [h0]⟩
  · have hlt : μ V - δ < μ V := ENNReal.sub_lt_self hVfin h0 (ENNReal.coe_pos.mpr hδ).ne'
    conv_rhs at hlt => rw [hμ.eq_iSup_isCompact hV]
    obtain ⟨K, hK⟩ := lt_iSup_iff.mp hlt
    obtain ⟨⟨hKc, hKV⟩, hltK⟩ := lt_iSup_iff.mp hK
    exact ⟨K, hKc, hKV, (ENNReal.lt_add_of_sub_lt_right (Or.inl hVfin) hltK).le⟩

/-- On a Hausdorff space, every open set is Carathéodory measurable for
`PaperLib.MeasureTheory.topologicalMeasureOuterMeasure` whenever $\mu$ is a topological measure
satisfying `PaperLib.MeasureTheory.SubaddOnOpens`. -/
theorem isCaratheodory_topologicalMeasureOuterMeasure_of_isOpen [T2Space X]
    (hμ : IsTopologicalMeasure μ) (hsub : SubaddOnOpens μ) {U : Set X} (hU : IsOpen U) :
    (topologicalMeasureOuterMeasure μ).IsCaratheodory U := by
  rw [OuterMeasure.isCaratheodory_iff_le']
  intro T
  let m := topologicalMeasureOuterMeasure μ
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hTtop ↦ ?_
  have hTne : m T ≠ ⊤ := hTtop.ne
  let δ : ℝ≥0 := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hm_eq := topologicalMeasureOuterMeasure_apply hμ hsub T
  have hTlt : m T < m T + δ := ENNReal.lt_add_right hTne (ENNReal.coe_pos.mpr hδ).ne'
  rw [hm_eq] at hTlt
  obtain ⟨W, hW⟩ := iInf_lt_iff.mp hTlt
  obtain ⟨⟨hWo, hTW⟩, hWlt⟩ := iInf_lt_iff.mp hW
  rw [← hm_eq] at hWlt
  have hWne : μ W ≠ ⊤ := (hWlt.trans (ENNReal.add_lt_top.mpr ⟨hTtop, ENNReal.coe_lt_top⟩)).ne
  have hWUne : μ (W ∩ U) ≠ ⊤ := ne_top_of_le_ne_top hWne
    (hμ.mono (isOpenOrClosed_of_isOpen (hWo.inter hU)) (isOpenOrClosed_of_isOpen hWo)
      inter_subset_left)
  obtain ⟨K, hKc, hKWU, hKle⟩ := exists_isCompact_le_add_of_isOpen hμ (hWo.inter hU) hWUne hδ
  have hTsdiff : T \ U ⊆ W \ K := fun x ⟨hxT, hxU⟩ ↦ ⟨hTW hxT, fun hxK ↦ hxU (hKWU hxK).2⟩
  have hWK_open : IsOpen (W \ K) := hWo.sdiff hKc.isClosed
  have hW_add : μ W = μ K + μ (W \ K) :=
    hμ.addCompactInOpen K W hKc hWo (hKWU.trans inter_subset_left)
  calc m (T ∩ U) + m (T \ U) ≤ μ (W ∩ U) + μ (W \ K) := add_le_add
        (topologicalMeasureOuterMeasure_le_of_isOpen (hWo.inter hU)
          (inter_subset_inter_left U hTW))
        (topologicalMeasureOuterMeasure_le_of_isOpen hWK_open hTsdiff)
    _ ≤ (μ K + δ) + μ (W \ K) := add_le_add_left hKle _
    _ = (μ K + μ (W \ K)) + δ := by ac_rfl
    _ = μ W + δ := by rw [← hW_add]
    _ ≤ (m T + δ) + δ := add_le_add hWlt.le le_rfl
    _ = m T + ε := by rw [add_assoc, ← ENNReal.coe_add, add_halves]

/-- On a Hausdorff Borel space, every Borel measurable set is Carathéodory measurable for
`PaperLib.MeasureTheory.topologicalMeasureOuterMeasure` whenever $\mu$ is a topological measure
satisfying `PaperLib.MeasureTheory.SubaddOnOpens`. -/
theorem measurableSpace_le_caratheodory_topologicalMeasureOuterMeasure [T2Space X]
    [m : MeasurableSpace X] [BorelSpace X] (hμ : IsTopologicalMeasure μ)
    (hsub : SubaddOnOpens μ) :
    m ≤ (topologicalMeasureOuterMeasure μ).caratheodory := by
  rw [BorelSpace.measurable_eq (α := X)]
  exact MeasurableSpace.generateFrom_le fun _ hU ↦
    isCaratheodory_topologicalMeasureOuterMeasure_of_isOpen hμ hsub hU

section BorelMeasure

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- The unique outer regular, inner compact regular (on open sets) Borel measure extending a
subadditive topological measure $\mu$ on a Hausdorff Borel space. -/
@[expose] noncomputable def topologicalMeasureBorelExtension (μ : Set X → ℝ≥0∞)
    (hμ : IsTopologicalMeasure μ) (hsub : SubaddOnOpens μ) : Measure X :=
  (topologicalMeasureOuterMeasure μ).toMeasure
    (measurableSpace_le_caratheodory_topologicalMeasureOuterMeasure hμ hsub)

/-- Definitional unfolding of `PaperLib.MeasureTheory.topologicalMeasureBorelExtension`. -/
lemma topologicalMeasureBorelExtension_def (μ : Set X → ℝ≥0∞) (hμ : IsTopologicalMeasure μ)
    (hsub : SubaddOnOpens μ) :
    topologicalMeasureBorelExtension μ hμ hsub = (topologicalMeasureOuterMeasure μ).toMeasure
      (measurableSpace_le_caratheodory_topologicalMeasureOuterMeasure hμ hsub) :=
  rfl

/-- Evaluation of `PaperLib.MeasureTheory.topologicalMeasureBorelExtension` on any Borel
measurable set. -/
theorem topologicalMeasureBorelExtension_apply (hμ : IsTopologicalMeasure μ)
    (hsub : SubaddOnOpens μ) {s : Set X} (hs : MeasurableSet s) :
    topologicalMeasureBorelExtension μ hμ hsub s = topologicalMeasureOuterMeasure μ s :=
  toMeasure_apply _ _ hs

/-- `PaperLib.MeasureTheory.topologicalMeasureBorelExtension` agrees with $\mu$ on every open
set. -/
@[simp, grind =] theorem topologicalMeasureBorelExtension_of_isOpen (hμ : IsTopologicalMeasure μ)
    (hsub : SubaddOnOpens μ) {U : Set X} (hU : IsOpen U) :
    topologicalMeasureBorelExtension μ hμ hsub U = μ U :=
  (topologicalMeasureBorelExtension_apply hμ hsub hU.measurableSet).trans
    (topologicalMeasureOuterMeasure_eq_of_isOpen hμ hsub hU)

/-- `PaperLib.MeasureTheory.topologicalMeasureBorelExtension` agrees with $\mu$ on every closed
set. -/
@[simp, grind =] theorem topologicalMeasureBorelExtension_of_isClosed (hμ : IsTopologicalMeasure μ)
    (hsub : SubaddOnOpens μ) {F : Set X} (hF : IsClosed F) :
    topologicalMeasureBorelExtension μ hμ hsub F = μ F :=
  (topologicalMeasureBorelExtension_apply hμ hsub hF.measurableSet).trans
    (topologicalMeasureOuterMeasure_eq_of_isClosed hμ hsub hF)

/-- `PaperLib.MeasureTheory.topologicalMeasureBorelExtension` agrees with $\mu$ on every compact
set. -/
@[simp, grind =] theorem topologicalMeasureBorelExtension_of_isCompact (hμ : IsTopologicalMeasure μ)
    (hsub : SubaddOnOpens μ) {K : Set X} (hK : IsCompact K) :
    topologicalMeasureBorelExtension μ hμ hsub K = μ K :=
  topologicalMeasureBorelExtension_of_isClosed hμ hsub hK.isClosed

/-- `PaperLib.MeasureTheory.topologicalMeasureBorelExtension` agrees with $\mu$ on every open or
closed set. -/
theorem topologicalMeasureBorelExtension_of_isOpenOrClosed (hμ : IsTopologicalMeasure μ)
    (hsub : SubaddOnOpens μ) {A : Set X} (hA : IsOpenOrClosed A) :
    topologicalMeasureBorelExtension μ hμ hsub A = μ A :=
  (isOpenOrClosed_iff.mp hA).elim (topologicalMeasureBorelExtension_of_isOpen hμ hsub)
    (topologicalMeasureBorelExtension_of_isClosed hμ hsub)

/-- `PaperLib.MeasureTheory.topologicalMeasureBorelExtension` is outer regular on all Borel
sets. -/
instance outerRegular_topologicalMeasureBorelExtension (hμ : IsTopologicalMeasure μ)
    (hsub : SubaddOnOpens μ) :
    (topologicalMeasureBorelExtension μ hμ hsub).OuterRegular where
  outerRegular A hA r hr := by
    rw [topologicalMeasureBorelExtension_apply hμ hsub hA,
      topologicalMeasureOuterMeasure_apply hμ hsub A] at hr
    obtain ⟨U, hU⟩ := iInf_lt_iff.mp hr
    obtain ⟨⟨hUo, hAU⟩, hμU⟩ := iInf_lt_iff.mp hU
    exact ⟨U, hAU, hUo, by rwa [topologicalMeasureBorelExtension_of_isOpen hμ hsub hUo]⟩

/-- `PaperLib.MeasureTheory.topologicalMeasureBorelExtension` is inner compact regular on open
sets. -/
theorem innerRegularWRT_topologicalMeasureBorelExtension (hμ : IsTopologicalMeasure μ)
    (hsub : SubaddOnOpens μ) :
    (topologicalMeasureBorelExtension μ hμ hsub).InnerRegularWRT IsCompact IsOpen := by
  intro U hU r hr
  rw [topologicalMeasureBorelExtension_of_isOpen hμ hsub hU, hμ.eq_iSup_isCompact hU] at hr
  obtain ⟨K, hK⟩ := lt_iSup_iff.mp hr
  obtain ⟨⟨hKc, hKU⟩, hrK⟩ := lt_iSup_iff.mp hK
  exact ⟨K, hKU, hKc, by rwa [topologicalMeasureBorelExtension_of_isCompact hμ hsub hKc]⟩

/-- Any outer regular Borel measure agreeing with $\mu$ on open sets equals
`PaperLib.MeasureTheory.topologicalMeasureBorelExtension`. -/
theorem eq_topologicalMeasureBorelExtension (hμ : IsTopologicalMeasure μ)
    (hsub : SubaddOnOpens μ) {m' : Measure X} (hm' : m'.OuterRegular)
    (hagree : ∀ U : Set X, IsOpen U → m' U = μ U) :
    m' = topologicalMeasureBorelExtension μ hμ hsub := by
  have hm'_inst : m'.OuterRegular := hm'
  exact _root_.MeasureTheory.Measure.OuterRegular.ext_isOpen fun U hU ↦
    (hagree U hU).trans (topologicalMeasureBorelExtension_of_isOpen hμ hsub hU).symm

/-- Uniqueness of `PaperLib.MeasureTheory.topologicalMeasureBorelExtension` among outer regular
Borel measures agreeing with $\mu$ on `PaperLib.TopologicalSpace.IsOpenOrClosed`. -/
theorem topologicalMeasureBorelExtension_unique (hμ : IsTopologicalMeasure μ)
    (hsub : SubaddOnOpens μ) {m' : Measure X} (hm' : m'.OuterRegular)
    (hagree : ∀ A : Set X, IsOpenOrClosed A → m' A = μ A) :
    m' = topologicalMeasureBorelExtension μ hμ hsub :=
  eq_topologicalMeasureBorelExtension hμ hsub hm' fun U hU ↦
    hagree U (isOpenOrClosed_of_isOpen hU)

/-- `PaperLib.MeasureTheory.topologicalMeasureBorelExtension` is finite on compact sets if and
only if $\mu$ is compact-finite. -/
theorem isFiniteMeasureOnCompacts_topologicalMeasureBorelExtension_iff
    (hμ : IsTopologicalMeasure μ) (hsub : SubaddOnOpens μ) :
    IsFiniteMeasureOnCompacts (topologicalMeasureBorelExtension μ hμ hsub) ↔ IsCompactFinite μ :=
  ⟨fun h _ hK ↦ (topologicalMeasureBorelExtension_of_isCompact hμ hsub hK).symm.trans_lt
      (h.lt_top_of_isCompact hK),
    fun hcf ↦ ⟨fun {K} hK ↦
      (topologicalMeasureBorelExtension_of_isCompact hμ hsub hK).trans_lt (hcf K hK)⟩⟩

end BorelMeasure

section ExtensionRegularity

variable [T2Space X] [MeasurableSpace X]

/-- Any outer regular, inner compact regular (on open sets) Borel extension of a topological
measure $\mu$ is `MeasureTheory.Measure.Regular` if and only if $\mu$ is compact-finite. -/
theorem regular_iff_isCompactFinite_of_extension {m : Measure X}
    (hm_out : m.OuterRegular) (hm_in : m.InnerRegularWRT IsCompact IsOpen)
    (hagree : ∀ A : Set X, IsOpenOrClosed A → m A = μ A) :
    m.Regular ↔ IsCompactFinite μ := by
  have hm_out_inst : m.OuterRegular := hm_out
  rw [Measure.regular_iff_isCompactFinite m hm_in]
  exact ⟨fun h K hK ↦ by
      simpa [hagree K (isOpenOrClosed_of_isClosed hK.isClosed)] using h K hK,
    fun h K hK ↦ by
      simpa [hagree K (isOpenOrClosed_of_isClosed hK.isClosed)] using h K hK⟩

/-- When $\mu(\mathrm{univ}) < \infty$, any outer regular, inner compact regular (on open sets)
Borel extension $m$ of a topological measure $\mu$ is a finite, weakly regular measure that is inner
closed regular on all Borel measurable sets. -/
theorem innerRegularWRT_isClosed_of_extension_lt_top (hμ : IsTopologicalMeasure μ)
    {m : Measure X} (hm_out : m.OuterRegular) (hm_in : m.InnerRegularWRT IsCompact IsOpen)
    (hagree : ∀ A : Set X, IsOpenOrClosed A → m A = μ A) (hfin : μ univ < ⊤) :
    IsFiniteMeasure m ∧ m.WeaklyRegular ∧ m.InnerRegularWRT IsClosed MeasurableSet := by
  have hm_out_inst : m.OuterRegular := hm_out
  have hfm : IsFiniteMeasure m :=
    ⟨by rw [hagree univ isOpenOrClosed_univ]; exact hfin⟩
  have hreg : m.Regular := by
    refine { lt_top_of_isCompact := fun {K} hK ↦ ?_, innerRegular := hm_in }
    rw [hagree K (isOpenOrClosed_of_isClosed hK.isClosed)]
    exact hμ.lt_top_univ_iff.mp hfin K (isOpenOrClosed_of_isClosed hK.isClosed)
  have hwr : m.WeaklyRegular := inferInstance
  refine ⟨hfm, hwr, fun s hs r hr ↦ ?_⟩
  exact _root_.MeasureTheory.Measure.WeaklyRegular.innerRegular_measurable
    ⟨hs, measure_ne_top m s⟩ r hr

end ExtensionRegularity

section BorelFinite

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- `PaperLib.MeasureTheory.topologicalMeasureBorelExtension` is `MeasureTheory.Measure.Regular`
(Radon) if and only if $\mu$ is compact-finite. -/
theorem regular_topologicalMeasureBorelExtension_iff (hμ : IsTopologicalMeasure μ)
    (hsub : SubaddOnOpens μ) :
    (topologicalMeasureBorelExtension μ hμ hsub).Regular ↔ IsCompactFinite μ :=
  regular_iff_isCompactFinite_of_extension
    (outerRegular_topologicalMeasureBorelExtension hμ hsub)
    (innerRegularWRT_topologicalMeasureBorelExtension hμ hsub)
    (fun _ hA ↦ topologicalMeasureBorelExtension_of_isOpenOrClosed hμ hsub hA)

/-- When $\mu(\mathrm{univ}) < \infty$, `PaperLib.MeasureTheory.topologicalMeasureBorelExtension`
is a finite measure. -/
theorem isFiniteMeasure_topologicalMeasureBorelExtension (hμ : IsTopologicalMeasure μ)
    (hsub : SubaddOnOpens μ) (hfin : μ univ < ⊤) :
    IsFiniteMeasure (topologicalMeasureBorelExtension μ hμ hsub) :=
  (innerRegularWRT_isClosed_of_extension_lt_top hμ
    (outerRegular_topologicalMeasureBorelExtension hμ hsub)
    (innerRegularWRT_topologicalMeasureBorelExtension hμ hsub)
    (fun _ hA ↦ topologicalMeasureBorelExtension_of_isOpenOrClosed hμ hsub hA) hfin).1

/-- When $\mu(\mathrm{univ}) < \infty$, `PaperLib.MeasureTheory.topologicalMeasureBorelExtension`
is weakly regular. -/
theorem weaklyRegular_topologicalMeasureBorelExtension (hμ : IsTopologicalMeasure μ)
    (hsub : SubaddOnOpens μ) (hfin : μ univ < ⊤) :
    (topologicalMeasureBorelExtension μ hμ hsub).WeaklyRegular :=
  (innerRegularWRT_isClosed_of_extension_lt_top hμ
    (outerRegular_topologicalMeasureBorelExtension hμ hsub)
    (innerRegularWRT_topologicalMeasureBorelExtension hμ hsub)
    (fun _ hA ↦ topologicalMeasureBorelExtension_of_isOpenOrClosed hμ hsub hA) hfin).2.1

/-- When $\mu(\mathrm{univ}) < \infty$, `PaperLib.MeasureTheory.topologicalMeasureBorelExtension`
is inner closed regular on all Borel measurable sets. -/
theorem innerRegularWRT_isClosed_topologicalMeasureBorelExtension (hμ : IsTopologicalMeasure μ)
    (hsub : SubaddOnOpens μ) (hfin : μ univ < ⊤) :
    (topologicalMeasureBorelExtension μ hμ hsub).InnerRegularWRT IsClosed MeasurableSet :=
  (innerRegularWRT_isClosed_of_extension_lt_top hμ
    (outerRegular_topologicalMeasureBorelExtension hμ hsub)
    (innerRegularWRT_topologicalMeasureBorelExtension hμ hsub)
    (fun _ hA ↦ topologicalMeasureBorelExtension_of_isOpenOrClosed hμ hsub hA) hfin).2.2

end BorelFinite

/-- **Subadditivity and Regular Borel Extension Equivalence**: for a topological measure $\mu$ on
a Hausdorff Borel space, subadditivity on compact sets, subadditivity on open sets, and existence of
a unique outer regular, inner compact regular (on open sets) Borel extension agree. -/
theorem subadd_tfae [T2Space X] [MeasurableSpace X] [BorelSpace X] {μ : Set X → ℝ≥0∞}
    (hμ : IsTopologicalMeasure μ) :
    List.TFAE
      [SubaddOnCompacts μ,
       SubaddOnOpens μ,
       ∃! m : Measure X,
         m.OuterRegular ∧ m.InnerRegularWRT IsCompact IsOpen ∧
           ∀ A : Set X, IsOpenOrClosed A → m A = μ A] := by
  tfae_have 1 ↔ 2 := isTopologicalMeasure_subaddOnCompacts_iff_subaddOnOpens hμ
  tfae_have 2 → 3 := fun hsub ↦
    ⟨topologicalMeasureBorelExtension μ hμ hsub,
      ⟨outerRegular_topologicalMeasureBorelExtension hμ hsub,
       innerRegularWRT_topologicalMeasureBorelExtension hμ hsub,
       fun _ hA ↦ topologicalMeasureBorelExtension_of_isOpenOrClosed hμ hsub hA⟩,
      fun _ ⟨hm'_out, _, hm'_agree⟩ ↦
        topologicalMeasureBorelExtension_unique hμ hsub hm'_out hm'_agree⟩
  tfae_have 3 → 2 := by
    rintro ⟨m, ⟨-, -, hagree⟩, -⟩ U V hU hV
    rw [← hagree U (isOpenOrClosed_of_isOpen hU), ← hagree V (isOpenOrClosed_of_isOpen hV),
      ← hagree (U ∪ V) (isOpenOrClosed_of_isOpen (hU.union hV))]
    exact measure_union_le U V
  tfae_finish

end BorelExtension

/-! ### Concrete examples: Lebesgue measure on `ℝ` and Dirac measures -/

section Examples

/-- Lebesgue measure `MeasureTheory.volume` on `ℝ` restricts to a topological measure. -/
theorem isTopologicalMeasure_volume_real :
    IsTopologicalMeasure (fun s : Set ℝ ↦ volume s) :=
  Measure.Regular.isTopologicalMeasure volume

/-- Lebesgue measure `MeasureTheory.volume` on `ℝ` is compact-finite. -/
theorem isCompactFinite_volume_real :
    IsCompactFinite (fun s : Set ℝ ↦ volume s) :=
  Measure.isCompactFinite_of_isFiniteMeasureOnCompacts volume

/-- Lebesgue measure `MeasureTheory.volume` on `ℝ` is subadditive on compact sets. -/
theorem subaddOnCompacts_volume_real :
    SubaddOnCompacts (fun s : Set ℝ ↦ volume s) :=
  fun C K _ _ ↦ measure_union_le C K

/-- Lebesgue measure `MeasureTheory.volume` on `ℝ` is subadditive on open sets. -/
theorem subaddOnOpens_volume_real :
    SubaddOnOpens (fun s : Set ℝ ↦ volume s) :=
  fun U V _ _ ↦ measure_union_le U V

/-- The Borel extension of the topological-measure restriction of `MeasureTheory.volume` on `ℝ`
recovers `MeasureTheory.volume`. -/
theorem topologicalMeasureBorelExtension_volume_real :
    topologicalMeasureBorelExtension (fun s : Set ℝ ↦ volume s)
      isTopologicalMeasure_volume_real subaddOnOpens_volume_real = volume :=
  (eq_topologicalMeasureBorelExtension isTopologicalMeasure_volume_real
    subaddOnOpens_volume_real inferInstance fun _ _ ↦ rfl).symm

/-- `PaperLib.MeasureTheory.diracTopologicalMeasure` is subadditive on compact sets in any
topological space. -/
theorem subaddOnCompacts_diracTopologicalMeasure {X : Type*} [TopologicalSpace X] (x₀ : X) :
    SubaddOnCompacts (diracTopologicalMeasure x₀) := fun C K _ _ ↦ by
  by_cases hxC : x₀ ∈ C <;> by_cases hxK : x₀ ∈ K <;> simp [hxC, hxK]

/-- `PaperLib.MeasureTheory.diracTopologicalMeasure` is subadditive on open sets in any topological
space. -/
theorem subaddOnOpens_diracTopologicalMeasure {X : Type*} [TopologicalSpace X] (x₀ : X) :
    SubaddOnOpens (diracTopologicalMeasure x₀) := fun U V _ _ ↦ by
  by_cases hxU : x₀ ∈ U <;> by_cases hxV : x₀ ∈ V <;> simp [hxU, hxV]

/-- On any Hausdorff Borel space, the unique regular Borel extension of
`PaperLib.MeasureTheory.diracTopologicalMeasure x₀` equals `MeasureTheory.Measure.dirac x₀`. -/
theorem topologicalMeasureBorelExtension_diracTopologicalMeasure {X : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] (x₀ : X) :
    topologicalMeasureBorelExtension (diracTopologicalMeasure x₀)
      (isTopologicalMeasure_diracTopologicalMeasure x₀)
      (subaddOnOpens_diracTopologicalMeasure x₀) = Measure.dirac x₀ := by
  have houter : (Measure.dirac x₀).OuterRegular := ⟨fun A hA r hr ↦ by
    by_cases hx : x₀ ∈ A
    · exact ⟨univ, subset_univ A, isOpen_univ,
        by simpa [Measure.dirac_apply' x₀ hA, Measure.dirac_apply' x₀ MeasurableSet.univ, hx]
          using hr⟩
    · exact ⟨{x₀}ᶜ, subset_compl_singleton_iff.mpr hx, isClosed_singleton.isOpen_compl,
        by simpa [Measure.dirac_apply' x₀ hA,
          Measure.dirac_apply' x₀ isClosed_singleton.isOpen_compl.measurableSet, hx] using hr⟩⟩
  refine (eq_topologicalMeasureBorelExtension (isTopologicalMeasure_diracTopologicalMeasure x₀)
    (subaddOnOpens_diracTopologicalMeasure x₀) houter fun U hU ↦ ?_).symm
  by_cases hxU : x₀ ∈ U <;> simp [Measure.dirac_apply' x₀ hU.measurableSet, hxU]

end Examples

end PaperLib.MeasureTheory
