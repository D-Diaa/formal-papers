module

public import Mathlib.Topology.CantorBendixson
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.SetTheory.Cardinal.Continuum

import TauCeti.Topology.Baire.KuratowskiUlam
import TauCeti.Topology.MetricSpace.Perfect
import PaperLib.Topology.Baire.BanachCategory
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Perfect
import Mathlib.Topology.Bases
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.SymmDiff
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Real

/-!
# Cantor–Bendixson Decomposition, Baire Property, Kuratowski–Ulam, Pettis, and Lusin Separation

This module develops foundational theorems in classical descriptive set theory over
second-countable, Polish, and topological group spaces, building on the canonical carriers of
`Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms.

## Main definitions

- `PaperLib.Descriptive.condensationPoints`: the set of condensation points of a subset `s` of a
  topological space.
- `PaperLib.Descriptive.HasBaireProperty`: the property of Baire formulated via symmetric
  difference `U Δ M` of an open set `U` and a meager set `M`.
- `PaperLib.Descriptive.bairePropertyMeasurableSpace`: the σ-algebra of subsets with the property
  of Baire.

## Main results

1. **Condensation points and the Cantor–Bendixson theorem**:
   - Homeomorphism invariance, closedness for closed sets, countability of
     `s \ condensationPoints s`, and perfection in second-countable spaces.
   - `cantorBendixson_perfectCountable_decomp`: every closed subset of a second-countable space
     splits disjointly into a perfect set and a countable set (with space-level corollary).
   - Identification `condensationPoints_eq_perfectKernel_of_polish` with the transfinite
     `perfectKernel` and uniqueness of the Cantor–Bendixson decomposition in Polish spaces.
2. **Exact Cantor space closed embeddings and continuum cardinality**:
   - `perfect_polish_exists_cantor_closedEmbedding`: every nonempty perfect subset of a Polish
     space contains a closed embedded copy of the Cantor space `ℕ → Bool`.
   - `perfect_polish_card_eq_continuum` and `uncountable_isClosed_polish_cantor_and_continuum`:
     every uncountable closed subset of a Polish space admits a closed embedding of `ℕ → Bool`
     and has cardinality `Cardinal.continuum`.
3. **The property of Baire σ-algebra (`U Δ M`)**:
   - Equivalence `hasBaireProperty_iff_baireMeasurableSet` with `BaireMeasurableSet`, full
     σ-algebra closure properties, and `borel_le_bairePropertyMeasurableSpace`.
4. **The Kuratowski–Ulam category Fubini theorem**:
   - `polishBaire_meagerComeager_kuratowskiUlam` and `kuratowskiUlam_eventually_swap` for sets
     with the property of Baire in products of second-countable spaces.
5. **Pettis's difference-set theorem and clopen subgroup corollary**:
   - `baireSpace_of_exists_not_isMeagre_addGroup` and `baireSpace_of_exists_not_isMeagre_group`
     via Banach's category theorem.
   - `pettis_sub_mem_nhds_zero`, `pettis_zero_mem_interior_sub`, `pettis_mul_inv_mem_nhds_one`,
     `pettis_one_mem_interior_mul_inv`, and
     `isClopen_addSubgroup_of_hasBaireProperty_not_isMeagre`.
6. **Lusin separation, Suslin's theorem, and Lusin–Souslin Borel images**:
   - `lusin_firstSeparation_analyticSet`, `lusin_firstSeparation_pair`, and
     `lusin_countable_pairwiseDisjoint_analyticSet_separation`.
   - `souslin_measurableSet_iff_analyticSet_compl`: Suslin's theorem identifying Borel sets with
     bi-analytic sets in Polish spaces.
   - `lusinSouslin_image_measurableSet_of_continuousOn_injOn`,
     `lusinSouslin_image_measurableSet_of_continuous_injective`, and
     `lusinSouslin_borel_measurableEquiv_of_continuous_bijective`.

## References

- Alexander S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics,
  vol. 156, Springer, 1995. DOI: `10.1007/978-1-4612-4190-4`, ISBN `0-387-94374-9`.
- B. J. Pettis, *On Continuity and Openness of Homomorphisms in Topological Groups*,
  Annals of Mathematics 52 (1950), no. 2, 293–308. DOI: `10.2307/1969471`.
-/

public section

namespace PaperLib.Descriptive

open Filter Set Topology
open scoped Pointwise Cardinal

/-! ## Section 1: Condensation Points and the Cantor–Bendixson Theorem -/

/-- The set of condensation points of `s` in a topological space `X`: points `x ∈ s` every
neighborhood of which meets `s` in an uncountable set. -/
def condensationPoints {X : Type*} [TopologicalSpace X] (s : Set X) : Set X :=
  {x ∈ s | ∀ U ∈ 𝓝 x, ¬ (U ∩ s).Countable}

/-- Definitional unfolding of `condensationPoints`. -/
theorem condensationPoints_def {X : Type*} [TopologicalSpace X] (s : Set X) :
    condensationPoints s = {x ∈ s | ∀ U ∈ 𝓝 x, ¬ (U ∩ s).Countable} := by
  rfl

/-- Membership characterization for `condensationPoints`. -/
@[grind =]
theorem mem_condensationPoints_iff {X : Type*} [TopologicalSpace X] {s : Set X} {x : X} :
    x ∈ condensationPoints s ↔ x ∈ s ∧ ∀ U ∈ 𝓝 x, ¬ (U ∩ s).Countable := by
  rfl

/-- Every condensation point of `s` belongs to `s`. -/
theorem condensationPoints_subset {X : Type*} [TopologicalSpace X] (s : Set X) :
    condensationPoints s ⊆ s :=
  fun _ hx => hx.1

/-- Taking condensation points is monotone with respect to set inclusion. -/
theorem condensationPoints_mono {X : Type*} [TopologicalSpace X] {s t : Set X} (hst : s ⊆ t) :
    condensationPoints s ⊆ condensationPoints t := by
  intro x hx
  refine ⟨hst hx.1, fun U hU hcnt => hx.2 U hU ?_⟩
  exact hcnt.mono (inter_subset_inter_right U hst)

/-- The empty set has no condensation points. -/
@[simp]
theorem condensationPoints_empty {X : Type*} [TopologicalSpace X] :
    condensationPoints (∅ : Set X) = ∅ := by
  ext x
  simp [mem_condensationPoints_iff]

/-- Every countable set has empty set of condensation points. -/
theorem condensationPoints_eq_empty_of_countable {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : s.Countable) :
    condensationPoints s = ∅ := by
  ext x
  simp only [mem_condensationPoints_iff, mem_empty_iff_false, iff_false, not_and, not_forall,
    not_not]
  intro _
  exact ⟨univ, univ_mem, by simpa using hs⟩

/-- Homeomorphisms preserve condensation points. -/
theorem Homeomorph.image_condensationPoints {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (s : Set X) :
    e '' condensationPoints s = condensationPoints (e '' s) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, hx.1, rfl⟩, fun V hV hcnt => ?_⟩
    have hpre : e ⁻¹' V ∈ 𝓝 x := e.continuous.continuousAt.preimage_mem_nhds hV
    refine hx.2 (e ⁻¹' V) hpre ?_
    have hsub : e ⁻¹' V ∩ s ⊆ e ⁻¹' (V ∩ e '' s) := by
      rintro w ⟨hwV, hws⟩
      exact ⟨hwV, w, hws, rfl⟩
    exact (hcnt.preimage e.injective).mono hsub
  · rintro ⟨⟨x, hxs, rfl⟩, hcond⟩
    refine ⟨x, ⟨hxs, fun U hU hcnt => ?_⟩, rfl⟩
    have himg : e '' U ∈ 𝓝 (e x) := e.isOpenMap.image_mem_nhds hU
    refine hcond (e '' U) himg ?_
    have heq : e '' U ∩ e '' s = e '' (U ∩ s) := (image_inter e.injective).symm
    rw [heq]
    exact hcnt.image e

/-- The condensation points of a closed set form a closed set. -/
theorem isClosed_condensationPoints_of_isClosed {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsClosed s) :
    IsClosed (condensationPoints s) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  by_cases hxs : x ∈ s
  · simp only [mem_compl_iff, mem_condensationPoints_iff, not_and, not_forall, not_not] at hx
    obtain ⟨U, hU, hcnt⟩ := hx hxs
    obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
    refine Filter.mem_of_superset (hVopen.mem_nhds hxV) ?_
    intro y hyV hyc
    exact hyc.2 V (hVopen.mem_nhds hyV) (hcnt.mono (inter_subset_inter_left s hVU))
  · exact Filter.mem_of_superset (hs.isOpen_compl.mem_nhds hxs)
      (compl_subset_compl.mpr (condensationPoints_subset s))

/-- In a second-countable space, the complement of `condensationPoints s` inside `s` is
countable. -/
theorem countable_diff_condensationPoints {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] (s : Set X) :
    (s \ condensationPoints s).Countable := by
  obtain ⟨B, hBcnt, _, hBbasis⟩ := TopologicalSpace.exists_countable_basis X
  let B₀ : Set (Set X) := {U ∈ B | (U ∩ s).Countable}
  have hB₀cnt : B₀.Countable := hBcnt.mono (fun _ h => h.1)
  have hsub : s \ condensationPoints s ⊆ ⋃ U ∈ B₀, U ∩ s := by
    intro x ⟨hxs, hxn⟩
    simp only [mem_condensationPoints_iff, not_and, not_forall, not_not] at hxn
    obtain ⟨W, hW, hWcnt⟩ := hxn hxs
    obtain ⟨U, hUB, hxU, hUW⟩ := hBbasis.mem_nhds_iff.mp hW
    refine mem_biUnion ⟨hUB, hWcnt.mono (inter_subset_inter_left s hUW)⟩ ⟨hxU, hxs⟩
  exact (hB₀cnt.biUnion fun _ hU => hU.2).mono hsub

/-- In a second-countable space, `condensationPoints s` has no isolated points. -/
theorem preperfect_condensationPoints {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] (s : Set X) :
    Preperfect (condensationPoints s) := by
  rw [preperfect_iff_nhds]
  intro x hx U hU
  by_contra hno
  push Not at hno
  have hsub : U ∩ s ⊆ {x} ∪ (s \ condensationPoints s) := by
    intro y ⟨hyU, hys⟩
    by_cases hyc : y ∈ condensationPoints s
    · exact Or.inl (hno y ⟨hyU, hyc⟩)
    · exact Or.inr ⟨hys, hyc⟩
  have hcnt : (U ∩ s).Countable :=
    ((countable_singleton x).union (countable_diff_condensationPoints s)).mono hsub
  exact hx.2 U hU hcnt

/-- In a second-countable space, the condensation points of a closed set form a perfect set. -/
theorem perfect_condensationPoints_of_isClosed {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] {F : Set X} (hF : IsClosed F) :
    Perfect (condensationPoints F) :=
  ⟨isClosed_condensationPoints_of_isClosed hF, preperfect_condensationPoints F⟩

/-- The Cantor–Bendixson theorem: every closed subset of a second-countable topological space
decomposes disjointly into a perfect set and a countable set. -/
theorem cantorBendixson_perfectCountable_decomp {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] {F : Set X} (hF : IsClosed F) :
    ∃ P C : Set X, Perfect P ∧ C.Countable ∧ Disjoint P C ∧ F = P ∪ C :=
  ⟨condensationPoints F, F \ condensationPoints F,
    perfect_condensationPoints_of_isClosed hF,
    countable_diff_condensationPoints F,
    disjoint_sdiff_self_right,
    (union_sdiff_cancel (condensationPoints_subset F)).symm⟩

/-- Space-level Cantor–Bendixson decomposition: every second-countable topological space is the
disjoint union of a perfect set and a countable set. -/
theorem cantorBendixson_space_decomp (X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] :
    ∃ P C : Set X, Perfect P ∧ C.Countable ∧ Disjoint P C ∧ (univ : Set X) = P ∪ C :=
  cantorBendixson_perfectCountable_decomp isClosed_univ

/-- For a closed subset of a second-countable space, its condensation points are contained in
its Cantor–Bendixson perfect kernel. -/
theorem condensationPoints_subset_perfectKernel {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] {F : Set X} (hF : IsClosed F) :
    condensationPoints F ⊆ perfectKernel F :=
  (perfect_condensationPoints_of_isClosed hF).subset_perfectKernel (condensationPoints_subset F)

/-- In a Polish space, every nonempty perfect set is uncountable. -/
private theorem not_countable_of_perfect_polish {X : Type*} [TopologicalSpace X] [PolishSpace X]
    {P : Set X} (hP : Perfect P) (hne : P.Nonempty) :
    ¬ P.Countable := by
  intro hcnt
  have hle : #P ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr hcnt
  have heq : #P = 𝔠 := hP.mk_eq_continuum hne
  exact not_le_of_gt Cardinal.aleph0_lt_continuum (heq ▸ hle)

/-- In a Polish space, every perfect subset of `F` consists entirely of condensation points of
`F`. -/
theorem perfect_subset_condensationPoints_of_polish {X : Type*} [TopologicalSpace X]
    [PolishSpace X] {P F : Set X} (hP : Perfect P) (hPF : P ⊆ F) :
    P ⊆ condensationPoints F := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  intro x hxP
  refine ⟨hPF hxP, fun U hU hcnt => ?_⟩
  obtain ⟨r, hrpos, hrsub⟩ := Metric.mem_nhds_iff.mp hU
  have hWopen : IsOpen (Metric.ball x (r / 2)) := Metric.isOpen_ball
  have hxW : x ∈ Metric.ball x (r / 2) := Metric.mem_ball_self (half_pos hrpos)
  obtain ⟨hP', hne'⟩ := hP.closure_nhds_inter x hxP hxW hWopen
  have hWcl : closure (Metric.ball x (r / 2)) ⊆ U := by
    refine Subset.trans Metric.closure_ball_subset_closedBall ?_
    exact Subset.trans (Metric.closedBall_subset_ball (half_lt_self hrpos)) hrsub
  have hsub : closure (Metric.ball x (r / 2) ∩ P) ⊆ U ∩ F := by
    calc
      closure (Metric.ball x (r / 2) ∩ P) ⊆
          closure (Metric.ball x (r / 2)) ∩ closure P := closure_inter_subset_inter_closure _ _
      _ = closure (Metric.ball x (r / 2)) ∩ P := by rw [hP.closed.closure_eq]
      _ ⊆ U ∩ F := inter_subset_inter hWcl hPF
  exact not_countable_of_perfect_polish hP' hne' (hcnt.mono hsub)

/-- In a Polish space, the condensation points of a closed set coincide with its transfinite
Cantor–Bendixson perfect kernel. -/
theorem condensationPoints_eq_perfectKernel_of_polish {X : Type*} [TopologicalSpace X]
    [PolishSpace X] {F : Set X} (hF : IsClosed F) :
    condensationPoints F = perfectKernel F :=
  Subset.antisymm (condensationPoints_subset_perfectKernel hF)
    (perfect_subset_condensationPoints_of_polish (perfect_perfectKernel hF)
      (perfectKernel_subset F))

/-- Uniqueness of the Cantor–Bendixson decomposition in a Polish space: whenever `F` is the
disjoint union of a perfect set `P` and a countable set `C`, `P` must be the set of
condensation points of `F` and `C = F \ condensationPoints F`. -/
theorem cantorBendixson_decomp_unique_of_polish {X : Type*} [TopologicalSpace X] [PolishSpace X]
    {F P C : Set X} (hP : Perfect P) (hC : C.Countable) (hdisj : Disjoint P C)
    (hF : F = P ∪ C) :
    P = condensationPoints F ∧ C = F \ condensationPoints F := by
  have hPeq : P = condensationPoints F := by
    refine Subset.antisymm (perfect_subset_condensationPoints_of_polish hP (hF ▸ subset_union_left))
      ?_
    intro x hx
    by_contra hxP
    have hnhds : Pᶜ ∈ 𝓝 x := hP.closed.isOpen_compl.mem_nhds hxP
    have hsub : Pᶜ ∩ F ⊆ C := by
      intro y ⟨hyP, hyF⟩
      rw [hF] at hyF
      exact hyF.resolve_left hyP
    exact hx.2 Pᶜ hnhds (hC.mono hsub)
  refine ⟨hPeq, ?_⟩
  rw [← hPeq, hF, union_sdiff_cancel_left hdisj.inter_eq.subset]

/-- Uniqueness of the Cantor–Bendixson decomposition in a Polish space stated in terms of
`perfectKernel`. -/
theorem cantorBendixson_perfectKernel_unique_of_polish {X : Type*} [TopologicalSpace X]
    [PolishSpace X] {F P C : Set X} (hFcl : IsClosed F) (hP : Perfect P) (hC : C.Countable)
    (hdisj : Disjoint P C) (hF : F = P ∪ C) :
    P = perfectKernel F ∧ C = F \ perfectKernel F := by
  rw [← condensationPoints_eq_perfectKernel_of_polish hFcl]
  exact cantorBendixson_decomp_unique_of_polish hP hC hdisj hF

/-! ## Section 2: Cantor Space Closed Embeddings and Continuum Cardinality -/

/-- Every nonempty perfect subset of a Polish space contains a closed embedded copy of the
Cantor space `ℕ → Bool`. -/
theorem perfect_polish_exists_cantor_closedEmbedding {X : Type*} [TopologicalSpace X]
    [PolishSpace X] {P : Set X} (hP : Perfect P) (hne : P.Nonempty) :
    ∃ f : (ℕ → Bool) → X, range f ⊆ P ∧ IsClosedEmbedding f := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  obtain ⟨f, hrange, hcont, hinj⟩ := hP.exists_nat_bool_injection hne
  exact ⟨f, hrange, hcont.isClosedEmbedding hinj⟩

/-- Every nonempty perfect subset of a Polish space has cardinality equal to the continuum. -/
theorem perfect_polish_card_eq_continuum {X : Type*} [TopologicalSpace X] [PolishSpace X]
    {P : Set X} (hP : Perfect P) (hne : P.Nonempty) :
    #P = 𝔠 :=
  hP.mk_eq_continuum hne

/-- Every uncountable closed subset of a Polish space admits a closed embedding of the Cantor
space `ℕ → Bool` and has cardinality equal to the continuum. -/
theorem uncountable_isClosed_polish_cantor_and_continuum {X : Type*} [TopologicalSpace X]
    [PolishSpace X] {F : Set X} (hF : IsClosed F) (hunc : ¬ F.Countable) :
    (∃ f : (ℕ → Bool) → X, range f ⊆ F ∧ IsClosedEmbedding f) ∧ #F = 𝔠 := by
  have hP : Perfect (condensationPoints F) := perfect_condensationPoints_of_isClosed hF
  have hC : (F \ condensationPoints F).Countable := countable_diff_condensationPoints F
  have hne : (condensationPoints F).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hFeq : F = F \ condensationPoints F := by simp [hemp]
    exact hunc (hFeq ▸ hC)
  obtain ⟨f, hrange, hemb⟩ := perfect_polish_exists_cantor_closedEmbedding hP hne
  refine ⟨⟨f, hrange.trans (condensationPoints_subset F), hemb⟩, ?_⟩
  have hPcard : #(condensationPoints F) = 𝔠 := perfect_polish_card_eq_continuum hP hne
  have hlo : 𝔠 ≤ #F := hPcard ▸ Cardinal.mk_le_mk_of_subset (condensationPoints_subset F)
  have hhi : #F ≤ 𝔠 := by
    have hFcov : F ⊆ condensationPoints F ∪ (F \ condensationPoints F) := by
      rw [union_sdiff_cancel (condensationPoints_subset F)]
    calc
      #F ≤ #(condensationPoints F ∪ (F \ condensationPoints F) : Set X) :=
        Cardinal.mk_le_mk_of_subset hFcov
      _ ≤ #(condensationPoints F) + #(F \ condensationPoints F : Set X) :=
        Cardinal.mk_union_le _ _
      _ ≤ 𝔠 + ℵ₀ := add_le_add hPcard.le (Cardinal.le_aleph0_iff_set_countable.mpr hC)
      _ ≤ 𝔠 + 𝔠 := add_le_add_right Cardinal.aleph0_lt_continuum.le 𝔠
      _ = 𝔠 := Cardinal.add_eq_left Cardinal.aleph0_lt_continuum.le le_rfl
  exact le_antisymm hhi hlo

/-! ## Section 3: The Property of Baire σ-Algebra (`U Δ M`) -/

/-- A subset `s` of a topological space `X` has the property of Baire if it equals the
symmetric difference of an open set and a meager set. -/
def HasBaireProperty {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ U M : Set X, IsOpen U ∧ IsMeagre M ∧ s = symmDiff U M

/-- Definitional unfolding of `HasBaireProperty`. -/
theorem hasBaireProperty_def {X : Type*} [TopologicalSpace X] (s : Set X) :
    HasBaireProperty s = (∃ U M : Set X, IsOpen U ∧ IsMeagre M ∧ s = symmDiff U M) := by
  rfl

/-- Characterization of `HasBaireProperty`. -/
@[grind =]
theorem hasBaireProperty_iff {X : Type*} [TopologicalSpace X] {s : Set X} :
    HasBaireProperty s ↔ ∃ U M : Set X, IsOpen U ∧ IsMeagre M ∧ s = symmDiff U M := by
  rfl

/-- Equivalence between `s =ᵇ U` (equality on a comeager set) and meagerness of `symmDiff s U`. -/
private theorem residualEq_iff_isMeagre_symmDiff {X : Type*} [TopologicalSpace X] {s U : Set X} :
    s =ᵇ U ↔ IsMeagre (symmDiff s U) := by
  change (s =ᶠ[residual X] U) ↔ (symmDiff s U)ᶜ ∈ residual X
  rw [Filter.eventuallyEqSet_iff]
  have heq : {x : X | x ∈ s ↔ x ∈ U} = (symmDiff s U)ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_compl_iff, mem_symmDiff]
    tauto
  change ({x : X | x ∈ s ↔ x ∈ U} ∈ residual X) ↔ (symmDiff s U)ᶜ ∈ residual X
  rw [heq]

/-- The property of Baire (`s = U Δ M`) is equivalent to `BaireMeasurableSet s`. -/
theorem hasBaireProperty_iff_baireMeasurableSet {X : Type*} [TopologicalSpace X] {s : Set X} :
    HasBaireProperty s ↔ BaireMeasurableSet s := by
  rw [hasBaireProperty_iff, BaireMeasurableSet.iff_residualEq_isOpen]
  constructor
  · rintro ⟨U, M, hU, hM, rfl⟩
    refine ⟨U, hU, residualEq_iff_isMeagre_symmDiff.mpr ?_⟩
    rw [symmDiff_comm, symmDiff_symmDiff_cancel_left]
    exact hM
  · rintro ⟨U, hU, hEq⟩
    refine ⟨U, symmDiff s U, hU, residualEq_iff_isMeagre_symmDiff.mp hEq, ?_⟩
    rw [symmDiff_comm s U, symmDiff_symmDiff_cancel_left]

/-- Every open set has the property of Baire. -/
theorem IsOpen.hasBaireProperty {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsOpen s) :
    HasBaireProperty s :=
  hasBaireProperty_iff_baireMeasurableSet.mpr (_root_.IsOpen.baireMeasurableSet hs)

/-- The empty set has the property of Baire. -/
theorem hasBaireProperty_empty {X : Type*} [TopologicalSpace X] :
    HasBaireProperty (∅ : Set X) :=
  IsOpen.hasBaireProperty isOpen_empty

/-- The whole space has the property of Baire. -/
theorem hasBaireProperty_univ {X : Type*} [TopologicalSpace X] :
    HasBaireProperty (univ : Set X) :=
  IsOpen.hasBaireProperty isOpen_univ

/-- Every meager set has the property of Baire. -/
theorem IsMeagre.hasBaireProperty {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsMeagre s) :
    HasBaireProperty s :=
  hasBaireProperty_iff_baireMeasurableSet.mpr (_root_.IsMeagre.baireMeasurableSet hs)

/-- Every comeager set has the property of Baire. -/
theorem HasBaireProperty.of_mem_residual {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : s ∈ residual X) :
    HasBaireProperty s :=
  hasBaireProperty_iff_baireMeasurableSet.mpr (BaireMeasurableSet.of_mem_residual hs)

/-- The property of Baire is closed under complements. -/
theorem HasBaireProperty.compl {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : HasBaireProperty s) :
    HasBaireProperty sᶜ :=
  hasBaireProperty_iff_baireMeasurableSet.mpr
    (hasBaireProperty_iff_baireMeasurableSet.mp hs).compl

/-- If `sᶜ` has the property of Baire, then so does `s`. -/
theorem HasBaireProperty.of_compl {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : HasBaireProperty sᶜ) :
    HasBaireProperty s :=
  hasBaireProperty_iff_baireMeasurableSet.mpr
    (hasBaireProperty_iff_baireMeasurableSet.mp hs).of_compl

/-- Every closed set has the property of Baire. -/
theorem IsClosed.hasBaireProperty {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsClosed s) :
    HasBaireProperty s :=
  HasBaireProperty.of_compl (IsOpen.hasBaireProperty hs.isOpen_compl)

/-- Every Borel measurable set has the property of Baire. -/
theorem MeasurableSet.hasBaireProperty {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {s : Set X} (hs : MeasurableSet s) :
    HasBaireProperty s :=
  hasBaireProperty_iff_baireMeasurableSet.mpr (_root_.MeasurableSet.baireMeasurableSet hs)

/-- The property of Baire is closed under countable unions. -/
theorem HasBaireProperty.iUnion {X : Type*} [TopologicalSpace X] {ι : Sort*} [Countable ι]
    {s : ι → Set X} (h : ∀ i, HasBaireProperty (s i)) :
    HasBaireProperty (⋃ i, s i) :=
  hasBaireProperty_iff_baireMeasurableSet.mpr
    (BaireMeasurableSet.iUnion fun i => hasBaireProperty_iff_baireMeasurableSet.mp (h i))

/-- The property of Baire is closed under countable intersections. -/
theorem HasBaireProperty.iInter {X : Type*} [TopologicalSpace X] {ι : Sort*} [Countable ι]
    {s : ι → Set X} (h : ∀ i, HasBaireProperty (s i)) :
    HasBaireProperty (⋂ i, s i) :=
  hasBaireProperty_iff_baireMeasurableSet.mpr
    (BaireMeasurableSet.iInter fun i => hasBaireProperty_iff_baireMeasurableSet.mp (h i))

/-- The property of Baire is closed under binary unions. -/
theorem HasBaireProperty.union {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : HasBaireProperty s) (ht : HasBaireProperty t) :
    HasBaireProperty (s ∪ t) :=
  hasBaireProperty_iff_baireMeasurableSet.mpr
    ((hasBaireProperty_iff_baireMeasurableSet.mp hs).union
      (hasBaireProperty_iff_baireMeasurableSet.mp ht))

/-- The property of Baire is closed under binary intersections. -/
theorem HasBaireProperty.inter {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : HasBaireProperty s) (ht : HasBaireProperty t) :
    HasBaireProperty (s ∩ t) :=
  hasBaireProperty_iff_baireMeasurableSet.mpr
    ((hasBaireProperty_iff_baireMeasurableSet.mp hs).inter
      (hasBaireProperty_iff_baireMeasurableSet.mp ht))

/-- The property of Baire is closed under set differences. -/
theorem HasBaireProperty.diff {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : HasBaireProperty s) (ht : HasBaireProperty t) :
    HasBaireProperty (s \ t) :=
  hasBaireProperty_iff_baireMeasurableSet.mpr
    ((hasBaireProperty_iff_baireMeasurableSet.mp hs).diff
      (hasBaireProperty_iff_baireMeasurableSet.mp ht))

/-- The property of Baire is closed under symmetric differences. -/
theorem HasBaireProperty.symmDiff {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : HasBaireProperty s) (ht : HasBaireProperty t) :
    HasBaireProperty (symmDiff s t) :=
  (hs.diff ht).union (ht.diff hs)

/-- The property of Baire is invariant under equality modulo meager sets. -/
theorem HasBaireProperty.congr {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : HasBaireProperty s) (hst : s =ᵇ t) :
    HasBaireProperty t :=
  hasBaireProperty_iff_baireMeasurableSet.mpr
    ((hasBaireProperty_iff_baireMeasurableSet.mp hs).congr hst)

/-- The σ-algebra of sets with the property of Baire on a topological space `X`. Defined as an
explicit `def` rather than a global `instance` so it does not compete with `borel X`. -/
@[instance_reducible]
def bairePropertyMeasurableSpace (X : Type*) [TopologicalSpace X] : MeasurableSpace X where
  MeasurableSet' := @HasBaireProperty X _
  measurableSet_empty := hasBaireProperty_empty
  measurableSet_compl _ hs := hs.compl
  measurableSet_iUnion _ hf := HasBaireProperty.iUnion hf

/-- Measurability with respect to `bairePropertyMeasurableSpace X` is `HasBaireProperty`. -/
@[simp, grind =]
theorem measurableSet_bairePropertyMeasurableSpace_iff {X : Type*} [TopologicalSpace X]
    {s : Set X} :
    @MeasurableSet X (bairePropertyMeasurableSpace X) s ↔ HasBaireProperty s := by
  rfl

/-- Every Borel set has the property of Baire: `borel X ≤ bairePropertyMeasurableSpace X`. -/
theorem borel_le_bairePropertyMeasurableSpace (X : Type*) [TopologicalSpace X] :
    borel X ≤ bairePropertyMeasurableSpace X :=
  MeasurableSpace.generateFrom_le fun _ h => IsOpen.hasBaireProperty h

/-! ## Section 4: Kuratowski–Ulam Category Fubini Theorem -/

/-- The Kuratowski–Ulam category Fubini theorem for sets with the property of Baire in products
of second-countable topological spaces: comeagerly many slices have the property of Baire, and
meagerness or comeagerness of the product set is equivalent to meagerness or comeagerness of
comeagerly many vertical or horizontal slices. -/
theorem polishBaire_meagerComeager_kuratowskiUlam {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    {s : Set (X × Y)} (hs : HasBaireProperty s) :
    (∀ᵇ x : X, HasBaireProperty ((x, ·) ⁻¹' s)) ∧
    ((∀ᵇ x : X, IsMeagre ((x, ·) ⁻¹' s)) ↔ IsMeagre s) ∧
    ((∀ᵇ x : X, (x, ·) ⁻¹' s ∈ residual Y) ↔ s ∈ residual (X × Y)) ∧
    (∀ᵇ y : Y, HasBaireProperty ((·, y) ⁻¹' s)) ∧
    ((∀ᵇ y : Y, IsMeagre ((·, y) ⁻¹' s)) ↔ IsMeagre s) ∧
    ((∀ᵇ y : Y, (·, y) ⁻¹' s ∈ residual X) ↔ s ∈ residual (X × Y)) := by
  have hbm : BaireMeasurableSet s := hasBaireProperty_iff_baireMeasurableSet.mp hs
  refine ⟨?_, hbm.eventually_isMeagre_curry_left_iff_isMeagre,
    hbm.eventually_eventually_left_iff_mem_residual, ?_,
    hbm.eventually_isMeagre_curry_right_iff_isMeagre,
    hbm.eventually_eventually_right_iff_mem_residual⟩
  · exact hbm.baireMeasurableSet_curry_left.mono fun _ hx =>
      hasBaireProperty_iff_baireMeasurableSet.mpr hx
  · exact hbm.baireMeasurableSet_curry_right.mono fun _ hy =>
      hasBaireProperty_iff_baireMeasurableSet.mpr hy

/-- Fubini quantifier-swap corollary of the Kuratowski–Ulam theorem for sets with the property
of Baire in products of second-countable spaces. -/
theorem kuratowskiUlam_eventually_swap {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    {s : Set (X × Y)} (hs : HasBaireProperty s) :
    (∀ᵇ x : X, ∀ᵇ y : Y, (x, y) ∈ s) ↔ ∀ᵇ y : Y, ∀ᵇ x : X, (x, y) ∈ s :=
  (hasBaireProperty_iff_baireMeasurableSet.mp hs).eventually_eventually_swap

/-! ## Section 5: Pettis's Difference-Set Theorem and Clopen Subgroup Corollary -/

/-- A topological additive group admitting at least one nonmeager subset is a Baire space, by
translation invariance and Banach's category theorem. -/
theorem baireSpace_of_exists_not_isMeagre_addGroup {G : Type*} [AddGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G]
    (h : ∃ A : Set G, ¬ IsMeagre A) :
    BaireSpace G := by
  obtain ⟨A, hA⟩ := h
  rw [_root_.baireSpace_iff_forall_isOpen_nonempty_not_isMeagre]
  intro U hU ⟨u₀, hu₀⟩ hUm
  have hcov : (⋃ g : G, (g - u₀ + ·) ⁻¹' U) = univ := by
    ext x
    simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
    exact ⟨u₀ - x + u₀, by simpa [sub_eq_add_neg, add_assoc] using hu₀⟩
  have hopen : ∀ g : G, IsOpen ((g - u₀ + ·) ⁻¹' U) := fun g =>
    hU.preimage (continuous_const.add continuous_id)
  have hmeag : ∀ g : G, IsMeagre ((g - u₀ + ·) ⁻¹' U) := fun g =>
    hUm.preimage_of_isOpenMap (continuous_const.add continuous_id) (isOpenMap_add_left (g - u₀))
  have huniv : IsMeagre (univ : Set G) := by
    rw [← hcov]
    exact _root_.isMeagre_iUnion_of_isOpen hopen hmeag
  exact hA (huniv.mono (subset_univ A))

/-- A topological group admitting at least one nonmeager subset is a Baire space, by translation
invariance and Banach's category theorem. -/
theorem baireSpace_of_exists_not_isMeagre_group {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G]
    (h : ∃ A : Set G, ¬ IsMeagre A) :
    BaireSpace G := by
  obtain ⟨A, hA⟩ := h
  rw [_root_.baireSpace_iff_forall_isOpen_nonempty_not_isMeagre]
  intro U hU ⟨u₀, hu₀⟩ hUm
  have hcov : (⋃ g : G, (g * u₀⁻¹ * ·) ⁻¹' U) = univ := by
    ext x
    simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
    exact ⟨u₀ * x⁻¹ * u₀, by simpa [mul_assoc] using hu₀⟩
  have hopen : ∀ g : G, IsOpen ((g * u₀⁻¹ * ·) ⁻¹' U) := fun g =>
    hU.preimage (continuous_const.mul continuous_id)
  have hmeag : ∀ g : G, IsMeagre ((g * u₀⁻¹ * ·) ⁻¹' U) := fun g =>
    hUm.preimage_of_isOpenMap (continuous_const.mul continuous_id)
      (isOpenMap_mul_left (g * u₀⁻¹))
  have huniv : IsMeagre (univ : Set G) := by
    rw [← hcov]
    exact _root_.isMeagre_iUnion_of_isOpen hopen hmeag
  exact hA (huniv.mono (subset_univ A))

/-- Pettis's theorem (additive form): if `A` is a nonmeager subset with the property of Baire
in a topological additive group `G`, then `A - A` is a neighborhood of `0`. -/
theorem pettis_sub_mem_nhds_zero {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {A : Set G} (hB : HasBaireProperty A) (hnm : ¬ IsMeagre A) :
    A - A ∈ 𝓝 (0 : G) := by
  have : BaireSpace G := baireSpace_of_exists_not_isMeagre_addGroup ⟨A, hnm⟩
  obtain ⟨U, M, hU, hM, hA⟩ := hB
  have hUne : U.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    subst hemp
    rw [← bot_eq_empty, bot_symmDiff] at hA
    exact hnm (hA ▸ hM)
  obtain ⟨u₀, hu₀⟩ := hUne
  have hUA : IsMeagre (U \ A) := by
    refine hM.mono ?_
    intro x ⟨hxU, hxA⟩
    rw [hA, Set.mem_symmDiff] at hxA
    by_contra hxM
    exact hxA (Or.inl ⟨hxU, hxM⟩)
  let V : Set G := (· + u₀) ⁻¹' U
  have hVopen : IsOpen V := hU.preimage (continuous_id.add continuous_const)
  have h0V : (0 : G) ∈ V := by simpa [V] using hu₀
  refine Filter.mem_of_superset (hVopen.mem_nhds h0V) ?_
  intro g hgV
  let W : Set G := U ∩ ((g + ·) ⁻¹' U)
  have hWopen : IsOpen W := hU.inter (hU.preimage (continuous_const.add continuous_id))
  have hWne : W.Nonempty := ⟨u₀, hu₀, hgV⟩
  have hWnm : ¬ IsMeagre W := not_isMeagre_of_isOpen hWopen hWne
  have hshift : IsMeagre ((g + ·) ⁻¹' (U \ A)) :=
    hUA.preimage_of_isOpenMap (continuous_const.add continuous_id) (isOpenMap_add_left g)
  have hdiff_meag : IsMeagre (W \ (A ∩ ((g + ·) ⁻¹' A))) := by
    refine (hUA.union hshift).mono ?_
    intro y ⟨⟨hyU, hgyU⟩, hyA⟩
    by_cases h1 : y ∈ A
    · exact Or.inr ⟨hgyU, fun h2 => hyA ⟨h1, h2⟩⟩
    · exact Or.inl ⟨hyU, h1⟩
  have hinter_ne : (A ∩ ((g + ·) ⁻¹' A)).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    rw [hemp, sdiff_empty] at hdiff_meag
    exact hWnm hdiff_meag
  obtain ⟨y, hyA, hgyA⟩ := hinter_ne
  exact ⟨g + y, hgyA, y, hyA, add_sub_cancel_right g y⟩

/-- Pettis's theorem (additive interior form): `0` lies in the interior of `A - A`. -/
theorem pettis_zero_mem_interior_sub {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {A : Set G} (hB : HasBaireProperty A) (hnm : ¬ IsMeagre A) :
    (0 : G) ∈ interior (A - A) :=
  mem_interior_iff_mem_nhds.mpr (pettis_sub_mem_nhds_zero hB hnm)

/-- Pettis's theorem (multiplicative form): if `A` is a nonmeager subset with the property of
Baire in a topological group `G`, then `A * A⁻¹` is a neighborhood of `1`. -/
theorem pettis_mul_inv_mem_nhds_one {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {A : Set G} (hB : HasBaireProperty A) (hnm : ¬ IsMeagre A) :
    A * A⁻¹ ∈ 𝓝 (1 : G) := by
  have : BaireSpace G := baireSpace_of_exists_not_isMeagre_group ⟨A, hnm⟩
  obtain ⟨U, M, hU, hM, hA⟩ := hB
  have hUne : U.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    subst hemp
    rw [← bot_eq_empty, bot_symmDiff] at hA
    exact hnm (hA ▸ hM)
  obtain ⟨u₀, hu₀⟩ := hUne
  have hUA : IsMeagre (U \ A) := by
    refine hM.mono ?_
    intro x ⟨hxU, hxA⟩
    rw [hA, Set.mem_symmDiff] at hxA
    by_contra hxM
    exact hxA (Or.inl ⟨hxU, hxM⟩)
  let V : Set G := (· * u₀) ⁻¹' U
  have hVopen : IsOpen V := hU.preimage (continuous_id.mul continuous_const)
  have h1V : (1 : G) ∈ V := by simpa [V] using hu₀
  refine Filter.mem_of_superset (hVopen.mem_nhds h1V) ?_
  intro g hgV
  let W : Set G := U ∩ ((g * ·) ⁻¹' U)
  have hWopen : IsOpen W := hU.inter (hU.preimage (continuous_const.mul continuous_id))
  have hWne : W.Nonempty := ⟨u₀, hu₀, hgV⟩
  have hWnm : ¬ IsMeagre W := not_isMeagre_of_isOpen hWopen hWne
  have hshift : IsMeagre ((g * ·) ⁻¹' (U \ A)) :=
    hUA.preimage_of_isOpenMap (continuous_const.mul continuous_id) (isOpenMap_mul_left g)
  have hdiff_meag : IsMeagre (W \ (A ∩ ((g * ·) ⁻¹' A))) := by
    refine (hUA.union hshift).mono ?_
    intro y ⟨⟨hyU, hgyU⟩, hyA⟩
    by_cases h1 : y ∈ A
    · exact Or.inr ⟨hgyU, fun h2 => hyA ⟨h1, h2⟩⟩
    · exact Or.inl ⟨hyU, h1⟩
  have hinter_ne : (A ∩ ((g * ·) ⁻¹' A)).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    rw [hemp, sdiff_empty] at hdiff_meag
    exact hWnm hdiff_meag
  obtain ⟨y, hyA, hgyA⟩ := hinter_ne
  exact ⟨g * y, hgyA, y⁻¹, by simpa [Set.mem_inv] using hyA, mul_inv_cancel_right g y⟩

/-- Pettis's theorem (multiplicative interior form): `1` lies in the interior of `A * A⁻¹`. -/
theorem pettis_one_mem_interior_mul_inv {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {A : Set G} (hB : HasBaireProperty A) (hnm : ¬ IsMeagre A) :
    (1 : G) ∈ interior (A * A⁻¹) :=
  mem_interior_iff_mem_nhds.mpr (pettis_mul_inv_mem_nhds_one hB hnm)

/-- Clopen subgroup corollary of Pettis's theorem: every nonmeager additive subgroup with the
property of Baire in a topological additive group is both closed and open. -/
theorem isClopen_addSubgroup_of_hasBaireProperty_not_isMeagre {G : Type*} [AddGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] (H : AddSubgroup G)
    (hB : HasBaireProperty (H : Set G)) (hnm : ¬ IsMeagre (H : Set G)) :
    IsClopen (H : Set G) := by
  have hsub : (H : Set G) - (H : Set G) ⊆ (H : Set G) := by
    rintro x ⟨a, ha, b, hb, rfl⟩
    exact H.sub_mem ha hb
  have hnhds : (H : Set G) ∈ 𝓝 (0 : G) :=
    Filter.mem_of_superset (pettis_sub_mem_nhds_zero hB hnm) hsub
  have hopen : IsOpen (H : Set G) := AddSubgroup.isOpen_of_mem_nhds H hnhds
  exact ⟨AddSubgroup.isClosed_of_isOpen H hopen, hopen⟩

/-- Multiplicative clopen subgroup corollary of Pettis's theorem: every nonmeager subgroup with
the property of Baire in a topological group is both closed and open. -/
theorem isClopen_subgroup_of_hasBaireProperty_not_isMeagre {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G)
    (hB : HasBaireProperty (H : Set G)) (hnm : ¬ IsMeagre (H : Set G)) :
    IsClopen (H : Set G) := by
  have hsub : (H : Set G) * (H : Set G)⁻¹ ⊆ (H : Set G) := by
    rintro x ⟨a, ha, b, hb, rfl⟩
    exact H.mul_mem ha (by simpa using H.inv_mem hb)
  have hnhds : (H : Set G) ∈ 𝓝 (1 : G) :=
    Filter.mem_of_superset (pettis_mul_inv_mem_nhds_one hB hnm) hsub
  have hopen : IsOpen (H : Set G) := Subgroup.isOpen_of_mem_nhds H hnhds
  exact ⟨Subgroup.isClosed_of_isOpen H hopen, hopen⟩

/-! ## Section 6: Lusin Separation, Suslin's Theorem, and Lusin–Souslin Borel Images -/

/-- **Lusin's First Separation Theorem**: any two disjoint analytic subsets of a Hausdorff
topological space equipped with a measurable structure making open sets measurable can be separated
by a Borel-measurable set. -/
theorem lusin_firstSeparation_analyticSet {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {A B : Set X}
    (hA : MeasureTheory.AnalyticSet A) (hB : MeasureTheory.AnalyticSet B) (hAB : Disjoint A B) :
    ∃ C : Set X, MeasurableSet C ∧ A ⊆ C ∧ Disjoint B C := by
  obtain ⟨C, hAC, hBC, hC⟩ := hA.measurablySeparable hB hAB
  exact ⟨C, hC, hAC, hBC⟩

/-- Symmetric form of **Lusin's First Separation Theorem**: any two disjoint analytic subsets
are contained in disjoint Borel-measurable sets. -/
theorem lusin_firstSeparation_pair {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {A B : Set X}
    (hA : MeasureTheory.AnalyticSet A) (hB : MeasureTheory.AnalyticSet B) (hAB : Disjoint A B) :
    ∃ U V : Set X, MeasurableSet U ∧ MeasurableSet V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V := by
  obtain ⟨U, hU, hAU, hBU⟩ := lusin_firstSeparation_analyticSet hA hB hAB
  exact ⟨U, Uᶜ, hU, hU.compl, hAU, hBU.subset_compl_right, disjoint_compl_right⟩

/-- **Lusin's Generalized Separation Theorem** for countable families: every sequence of pairwise
disjoint analytic sets in a Hausdorff space with `[OpensMeasurableSpace X]` can be enclosed in a
sequence of pairwise disjoint Borel-measurable sets. -/
theorem lusin_countable_pairwiseDisjoint_analyticSet_separation {X : Type*}
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {A : ℕ → Set X} (hA : ∀ n, MeasureTheory.AnalyticSet (A n))
    (hdisj : Pairwise fun m n => Disjoint (A m) (A n)) :
    ∃ B : ℕ → Set X, (∀ n, MeasurableSet (B n)) ∧
      (∀ n, A n ⊆ B n) ∧ Pairwise fun m n => Disjoint (B m) (B n) := by
  have hsep : ∀ n : ℕ, ∃ C : Set X,
      MeasurableSet C ∧ A n ⊆ C ∧ Disjoint (⋃ k : {k : ℕ // k ≠ n}, A k.1) C := by
    intro n
    have hUnion : MeasureTheory.AnalyticSet (⋃ k : {k : ℕ // k ≠ n}, A k.1) :=
      MeasureTheory.AnalyticSet.iUnion fun k => hA k.1
    have hdisj_n : Disjoint (A n) (⋃ k : {k : ℕ // k ≠ n}, A k.1) := by
      rw [disjoint_iUnion_right]
      intro k
      exact hdisj k.2.symm
    exact lusin_firstSeparation_analyticSet (hA n) hUnion hdisj_n
  choose C hCmeas hAC hCdisj using hsep
  let B : ℕ → Set X := fun n => C n \ ⋃ m : Fin n, C m.1
  refine ⟨B, ?_, ?_, ?_⟩
  · intro n
    exact (hCmeas n).diff (MeasurableSet.iUnion fun m => hCmeas m.1)
  · intro n x hxAn
    refine ⟨hAC n hxAn, ?_⟩
    rw [mem_iUnion]
    rintro ⟨m, hxCm⟩
    have hne : n ≠ m.1 := Nat.ne_of_gt m.2
    have hxUnion : x ∈ ⋃ k : {k : ℕ // k ≠ m.1}, A k.1 :=
      mem_iUnion.mpr ⟨⟨n, hne⟩, hxAn⟩
    exact disjoint_left.mp (hCdisj m.1) hxUnion hxCm
  · intro m n hmn
    wlog hlt : m < n generalizing m n
    · have hgt : n < m := lt_of_le_of_ne (not_lt.mp hlt) hmn.symm
      exact (this hmn.symm hgt).symm
    refine disjoint_left.mpr fun x hxBm hxBn => ?_
    have hxCm : x ∈ C m := hxBm.1
    apply hxBn.2
    exact mem_iUnion.mpr ⟨⟨m, hlt⟩, hxCm⟩

/-- **Suslin's Theorem**: in a Polish space equipped with its Borel σ-algebra, a subset is
Borel-measurable if and only if both the subset and its complement are analytic. -/
theorem souslin_measurableSet_iff_analyticSet_compl {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {s : Set X} :
    MeasurableSet s ↔ MeasureTheory.AnalyticSet s ∧ MeasureTheory.AnalyticSet sᶜ :=
  ⟨fun hs => ⟨hs.analyticSet, hs.compl.analyticSet⟩,
    fun ⟨hs, hsc⟩ => hs.measurableSet_of_compl hsc⟩

/-- **Lusin–Souslin Theorem (restricted form)**: if `s` is Borel-measurable in a Polish space `X`
and `f : X → Y` is continuous and injective on `s` into a Hausdorff space `Y` with
`[OpensMeasurableSpace Y]`, then `f '' s` is Borel-measurable in `Y`. -/
theorem lusinSouslin_image_measurableSet_of_continuousOn_injOn {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {s : Set X} (hs : MeasurableSet s) {f : X → Y}
    (hf_cont : ContinuousOn f s) (hf_inj : InjOn f s) :
    MeasurableSet (f '' s) :=
  hs.image_of_continuousOn_injOn hf_cont hf_inj

/-- **Lusin–Souslin Theorem (global injective map)**: the image of any Borel-measurable subset of
a Polish space `X` under a continuous injection `f : X → Y` into a Hausdorff space `Y` with
`[OpensMeasurableSpace Y]` is Borel-measurable. -/
theorem lusinSouslin_image_measurableSet_of_continuous_injective {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f : X → Y} (hf_cont : Continuous f) (hf_inj : Function.Injective f)
    {s : Set X} (hs : MeasurableSet s) :
    MeasurableSet (f '' s) :=
  lusinSouslin_image_measurableSet_of_continuousOn_injOn hs hf_cont.continuousOn hf_inj.injOn

/-- **Lusin–Souslin Borel Isomorphism Corollary**: every continuous bijection `f : X → Y`
between Polish spaces equipped with their Borel σ-algebras induces a Borel measurable equivalence
`X ≃ᵐ Y`. -/
theorem lusinSouslin_borel_measurableEquiv_of_continuous_bijective {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} (hf_cont : Continuous f) (hf_bij : Function.Bijective f) :
    ∃ e : X ≃ᵐ Y, ∀ x : X, e x = f x := by
  let e₀ : X ≃ Y := Equiv.ofBijective f hf_bij
  refine ⟨⟨e₀, hf_cont.measurable, ?_⟩, fun _ => rfl⟩
  intro s hs
  have hpre : e₀.symm ⁻¹' s = f '' s := by
    ext y
    constructor
    · intro hy
      refine ⟨e₀.symm y, hy, ?_⟩
      exact e₀.apply_symm_apply y
    · rintro ⟨x, hx, rfl⟩
      simpa [e₀] using hx
  rw [hpre]
  exact lusinSouslin_image_measurableSet_of_continuous_injective hf_cont hf_bij.injective hs

/-! ## Section 7: Non-Vacuity and Sharpness Witnesses -/

/-- Witness for Cantor–Bendixson decomposition on `ℝ`: the condensation points of `[0, 1] ∪ {2}`
equal `[0, 1]`. -/
theorem condensationPoints_Icc_union_singleton_real :
    condensationPoints (Icc (0 : ℝ) 1 ∪ {2}) = Icc (0 : ℝ) 1 := by
  have hP : Perfect (Icc (0 : ℝ) 1) := by
    refine ⟨isClosed_Icc, isPreconnected_Icc.preperfect_of_nontrivial ?_⟩
    exact ⟨0, left_mem_Icc.mpr zero_le_one, 1, right_mem_Icc.mpr zero_le_one, zero_ne_one⟩
  have hdisj : Disjoint (Icc (0 : ℝ) 1) {2} := by
    rw [disjoint_singleton_right]
    intro h
    linarith [h.2]
  exact (cantorBendixson_decomp_unique_of_polish hP (countable_singleton (2 : ℝ)) hdisj rfl).1.symm

/-- Witness for countable sets: `ℚ ⊆ ℝ` has no condensation points. -/
theorem condensationPoints_range_ratCast_real :
    condensationPoints (range ((↑) : ℚ → ℝ)) = ∅ :=
  condensationPoints_eq_empty_of_countable (countable_range _)

/-- Non-vacuity witness for the property of Baire and Pettis's theorem: the open interval
`(0, 1) ⊆ ℝ` has the property of Baire and is nonmeager. -/
theorem hasBaireProperty_and_not_isMeagre_Ioo_zero_one_real :
    HasBaireProperty (Ioo (0 : ℝ) 1) ∧ ¬ IsMeagre (Ioo (0 : ℝ) 1) :=
  ⟨IsOpen.hasBaireProperty isOpen_Ioo, _root_.not_isMeagre_Ioo_zero_one_real⟩

/-- Sharpness witness for Pettis's theorem: `ℚ ⊆ ℝ` has the property of Baire and is meager,
and `ℚ - ℚ` has empty interior, showing that the non-meagerness hypothesis cannot be dropped. -/
theorem pettis_sharpness_rat_real :
    HasBaireProperty (range ((↑) : ℚ → ℝ)) ∧
    IsMeagre (range ((↑) : ℚ → ℝ)) ∧
    interior (range ((↑) : ℚ → ℝ) - range ((↑) : ℚ → ℝ)) = ∅ := by
  have hmeag : IsMeagre (range ((↑) : ℚ → ℝ)) := _root_.isMeagre_range_ratCast_real
  refine ⟨IsMeagre.hasBaireProperty hmeag, hmeag, ?_⟩
  have hsub : range ((↑) : ℚ → ℝ) - range ((↑) : ℚ → ℝ) ⊆ range ((↑) : ℚ → ℝ) := by
    rintro x ⟨_, ⟨q, rfl⟩, _, ⟨r, rfl⟩, rfl⟩
    exact ⟨q - r, by push_cast; rfl⟩
  have hdiff_meag : IsMeagre (range ((↑) : ℚ → ℝ) - range ((↑) : ℚ → ℝ)) := hmeag.mono hsub
  exact (_root_.baireSpace_iff_forall_isMeagre_interior_eq_empty.mp
    (inferInstance : BaireSpace ℝ)) _ hdiff_meag

/-- Witness for Kuratowski–Ulam: the closed diagonal `{(x, y) : ℝ × ℝ | x = y}` has the
property of Baire, every vertical slice is meager, and the diagonal itself is meager in
`ℝ × ℝ`. -/
private theorem kuratowskiUlam_diagonal_real_witness :
    HasBaireProperty {p : ℝ × ℝ | p.1 = p.2} ∧
    (∀ x : ℝ, IsMeagre ((x, ·) ⁻¹' {p : ℝ × ℝ | p.1 = p.2})) ∧
    IsMeagre {p : ℝ × ℝ | p.1 = p.2} := by
  have hclosed : IsClosed {p : ℝ × ℝ | p.1 = p.2} := isClosed_eq continuous_fst continuous_snd
  have hbp : HasBaireProperty {p : ℝ × ℝ | p.1 = p.2} := IsClosed.hasBaireProperty hclosed
  have hslice : ∀ x : ℝ, IsMeagre ((x, ·) ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) := by
    intro x
    have heq : ((x, ·) ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = {x} := by
      ext y
      simp [eq_comm]
    rw [heq]
    refine IsNowhereDense.isMeagre ?_
    rw [isClosed_singleton.isNowhereDense_iff, eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨U, hUsub, hUopen, hyU⟩ := mem_interior.mp hy
    have hxy : y = x := hUsub hyU
    subst hxy
    obtain ⟨r, hrpos, hrsub⟩ := Metric.mem_nhds_iff.mp (hUopen.mem_nhds hyU)
    have hlt : y < y + r / 2 := lt_add_of_pos_right y (half_pos hrpos)
    have hmem : y + r / 2 ∈ Metric.ball y r := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hrpos)]
      exact half_lt_self hrpos
    exact hlt.ne.symm (hUsub (hrsub hmem))
  have hmeag : IsMeagre {p : ℝ × ℝ | p.1 = p.2} :=
    ((polishBaire_meagerComeager_kuratowskiUlam hbp).2.1).mp (Eventually.of_forall hslice)
  exact ⟨hbp, hslice, hmeag⟩

/-- Positive non-vacuity witness for Lusin separation on `ℝ`: `[0, 1]` and `[2, 3]` are disjoint
analytic sets separated by a Borel-measurable set. -/
private theorem lusin_separation_Icc_real_witness :
    MeasureTheory.AnalyticSet (Icc (0 : ℝ) 1) ∧
    MeasureTheory.AnalyticSet (Icc (2 : ℝ) 3) ∧
    ∃ C : Set ℝ, MeasurableSet C ∧ Icc (0 : ℝ) 1 ⊆ C ∧ Disjoint (Icc (2 : ℝ) 3) C := by
  have hA : MeasureTheory.AnalyticSet (Icc (0 : ℝ) 1) := isClosed_Icc.analyticSet
  have hB : MeasureTheory.AnalyticSet (Icc (2 : ℝ) 3) := isClosed_Icc.analyticSet
  have hdisj : Disjoint (Icc (0 : ℝ) 1) (Icc (2 : ℝ) 3) := by
    refine disjoint_left.mpr fun x hx1 hx2 => ?_
    linarith [hx1.2, hx2.1]
  exact ⟨hA, hB, lusin_firstSeparation_analyticSet hA hB hdisj⟩

/-- Negative sharpness witness for Lusin separation on `ℝ`: the overlapping closed intervals
`[0, 2]` and `[1, 3]` cannot be separated by any set. -/
theorem not_lusin_separated_intersecting_Icc_real :
    ¬ ∃ C : Set ℝ, MeasurableSet C ∧ Icc (0 : ℝ) 2 ⊆ C ∧ Disjoint (Icc (1 : ℝ) 3) C := by
  rintro ⟨C, _, hsub, hdisj⟩
  have h1 : (1 : ℝ) ∈ C := hsub ⟨zero_le_one, by norm_num⟩
  have h2 : (1 : ℝ) ∈ Icc (1 : ℝ) 3 := ⟨le_rfl, by norm_num⟩
  exact disjoint_left.mp hdisj h2 h1

/-- Non-vacuity witness for countable Lusin separation on `ℝ`: the pairwise disjoint open intervals
`(n, n + 1)` are analytic and admit a separating family of pairwise disjoint Borel sets. -/
private theorem lusin_countable_separation_Ioo_nat_real_witness :
    ∃ B : ℕ → Set ℝ, (∀ n, MeasurableSet (B n)) ∧
      (∀ n : ℕ, Ioo (n : ℝ) ((n : ℝ) + 1) ⊆ B n) ∧
      Pairwise fun m n => Disjoint (B m) (B n) := by
  have hA : ∀ n : ℕ, MeasureTheory.AnalyticSet (Ioo (n : ℝ) ((n : ℝ) + 1)) := fun n =>
    isOpen_Ioo.measurableSet.analyticSet
  have hdisj : Pairwise fun m n : ℕ =>
      Disjoint (Ioo (m : ℝ) ((m : ℝ) + 1)) (Ioo (n : ℝ) ((n : ℝ) + 1)) := by
    intro m n hmn
    wlog hlt : m < n generalizing m n
    · have hgt : n < m := lt_of_le_of_ne (not_lt.mp hlt) hmn.symm
      exact (this hmn.symm hgt).symm
    refine disjoint_left.mpr fun x hxm hxn => ?_
    have hle : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [hxm.2, hxn.1]
  exact lusin_countable_pairwiseDisjoint_analyticSet_separation hA hdisj

end PaperLib.Descriptive

end
