/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Filter.Stationary
public import PaperLib.Order.IdealConvergence
public import PaperLib.SetTheory.Combinatorics.CantorIdeal.Basic
public import PaperLib.SetTheory.Cardinal.NormalIdeal
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Ideal

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# P-Ideals, Coideal Partitions, and Subsequential Ideal Convergence

This module builds under standard Lean axioms on the canonical ideal-filter duality in
`PaperLib.Order.IdealConvergence` (`Order.Ideal.toFilter`, `Filter.toIdeal`,
`Order.Ideal.cofinal`, `Order.Ideal.IsDAdmissible`, `Order.Ideal.trace`), `Filter.IsFree` in
`PaperLib.Order.Filter.Stationary`, `PaperLib.SetTheory.CantorIdeal.IsFreeIdeal` /
`PaperLib.SetTheory.CantorIdeal.coideal` in
`PaperLib.SetTheory.Combinatorics.CantorIdeal.Basic`, and `Order.Ideal.dualFilter` in
`PaperLib.SetTheory.Cardinal.NormalIdeal` to develop P-ideals, weak P-ideals, tall ideals, the
Meza-Alcántara finite-intersection characterization of countable coideal partitions, and
`I*`- and `I⁺`-convergence (`Order.Ideal.TendstoStar`, `Order.Ideal.TendstoPlus`).

## Main declarations

* `Order.Ideal.toFilter_eq_dualFilter`, `Order.Ideal.toFilter_eq_complFilter`,
  `Filter.toIdeal_eq_negligibleIdeal`, `Order.Ideal.isFree_toFilter_iff`,
  `Order.Ideal.isFree_toFilter_iff_isFreeIdeal`,
  `Order.Ideal.isFree_toFilter_iff_isProper_and_isDAdmissible`, `Order.Ideal.isFree_toFilter_trace`:
  definitional bridges unifying `toFilter` / `dualFilter` / `complFilter`, cofinite freeness
  `I.toFilter.IsFree`, `PaperLib.SetTheory.CantorIdeal.IsFreeIdeal`, $D$-admissibility, and
  trace ideals `I.trace C`.
* `Order.Ideal.IsPseudoInterPIdeal`, `Order.Ideal.IsWeakPIdeal`, `Order.Ideal.IsTallIdeal`:
  P-ideals, weak P-ideals, and tall (dense) ideals on `Set α`.
* `Order.Ideal.not_isMaximal_trace_iff`, `Order.Ideal.exists_nat_disjoint_coideal_subset`,
  `Order.Ideal.exists_nat_partition_coideal_iff`: splitting characterization for non-maximal
  trace ideals and the Meza-Alcántara finite-intersection theorem on arbitrary `Set α`.
* `Order.Ideal.TendstoStar`, `Order.Ideal.TendstoPlus`: pseudometric `I*`- and `I⁺`-convergence
  along preordered index types, together with real/norm bridges to `Filter.Tendsto a I.toFilter`
  and `PaperLib.SetTheory.CantorIdeal.TendstoIdeal`.
* `Order.Ideal.isPIdeal_iff_tendsto_iff_tendstoStar_nat`,
  `Order.Ideal.isMaximal_iff_tendstoPlus_iff_tendstoStar_nat`,
  `Order.Ideal.isMaximal_iff_tendstoPlus_imp_tendsto_nat`,
  `Order.Ideal.isWeakPIdeal_iff_tendsto_imp_tendstoPlus_nat`: Kostyrko–Šalát–Wilczyński and
  Filipów–Mrożek–Recław–Szuca characterizations of P-ideals, maximal ideals, and weak P-ideals.
-/

public section

open scoped Topology
open Filter Function Set
open PaperLib.SetTheory.CantorIdeal

namespace Filter

/-- `Filter.toIdeal` (`Order/IdealConvergence`) and `Filter.negligibleIdeal`
(`Order/Filter/Stationary`) coincide definitionally. -/
theorem toIdeal_eq_negligibleIdeal {α : Type*} (F : Filter α) :
    F.toIdeal = F.negligibleIdeal :=
  rfl

end Filter

namespace Order.Ideal

/-! ### Duality, cofinite freeness, coideal, and trace-ideal bridges -/

section DualityBridges

variable {α : Type*}

/-- `Order.Ideal.toFilter` (`Order/IdealConvergence`) and `Order.Ideal.dualFilter`
(`SetTheory/Cardinal/NormalIdeal`) coincide definitionally. -/
theorem toFilter_eq_dualFilter (I : Order.Ideal (Set α)) : I.toFilter = I.dualFilter :=
  rfl

/-- `Order.Ideal.toFilter` (`Order/IdealConvergence`) and `Order.Ideal.complFilter`
(`Order/Filter/Stationary`) coincide definitionally. -/
theorem toFilter_eq_complFilter (I : Order.Ideal (Set α)) : I.toFilter = I.complFilter :=
  rfl

/-- A subset of `α` belongs to `(Filter.cofinite : Filter α).toIdeal` if and only if it is
finite. -/
@[grind =]
theorem mem_toIdeal_cofinite_iff {A : Set α} :
    A ∈ (Filter.cofinite : Filter α).toIdeal ↔ A.Finite := by
  rw [Filter.mem_toIdeal_iff, Filter.mem_cofinite, compl_compl]

/-- The carrier of `(Filter.cofinite : Filter α).toIdeal` is
`PaperLib.SetTheory.CantorIdeal.frechetIdeal α`. -/
theorem coe_toIdeal_cofinite (α : Type*) :
    ((Filter.cofinite : Filter α).toIdeal : Set (Set α)) = frechetIdeal α := by
  ext A
  simp

/-- On an infinite type `α`, `(Filter.cofinite : Filter α).toIdeal` is proper. -/
theorem isProper_toIdeal_cofinite [Infinite α] :
    (Filter.cofinite : Filter α).toIdeal.IsProper :=
  Filter.isProper_toIdeal_iff.mpr Filter.cofinite_neBot

/-- On an infinite type `α`, `(Filter.cofinite : Filter α).toIdeal.toFilter` is free. -/
theorem isFree_toFilter_cofinite [Infinite α] :
    (Filter.cofinite : Filter α).toIdeal.toFilter.IsFree := by
  rw [Filter.toFilter_toIdeal]
  exact Filter.isFree_cofinite

/-- The dual filter `I.toFilter` is free (`Filter.IsFree`) if and only if `I` is proper and
contains all finite subsets (`(Filter.cofinite : Filter α).toIdeal ≤ I`). -/
theorem isFree_toFilter_iff {I : Order.Ideal (Set α)} :
    I.toFilter.IsFree ↔ I.IsProper ∧ (Filter.cofinite : Filter α).toIdeal ≤ I := by
  rw [Filter.isFree_iff, ← Order.Ideal.isProper_iff_neBot_toFilter, ← Filter.toFilter_toIdeal
    (F := (Filter.cofinite : Filter α)), Order.Ideal.toFilter_le_toFilter_iff,
    Filter.toIdeal_toFilter]

/-- The dual filter `I.toFilter` is free if and only if the underlying carrier `(I : Set (Set α))`
satisfies `PaperLib.SetTheory.CantorIdeal.IsFreeIdeal`. -/
theorem isFree_toFilter_iff_isFreeIdeal {I : Order.Ideal (Set α)} :
    I.toFilter.IsFree ↔ IsFreeIdeal (I : Set (Set α)) := by
  rw [isFree_toFilter_iff, isFreeIdeal_iff, Order.Ideal.isProper_iff_top_notMem,
    Set.top_eq_univ]
  refine ⟨fun ⟨huniv, hfin⟩ ↦ ⟨fun _ _ hA hB ↦ I.sup_mem hA hB,
    fun _ _ hAB hB ↦ I.lower hAB hB, fun F hF ↦ hfin (mem_toIdeal_cofinite_iff.mpr hF), huniv⟩,
    fun ⟨_, _, hfin, huniv⟩ ↦ ⟨huniv, fun F hF ↦ hfin (mem_toIdeal_cofinite_iff.mp hF)⟩⟩

/-- Any proper ideal extending an ideal whose dual filter is free also has a free dual filter. -/
theorem isFree_toFilter_of_le {I J : Order.Ideal (Set α)} (hI : I.toFilter.IsFree)
    (hJ : J.IsProper) (hIJ : I ≤ J) : J.toFilter.IsFree :=
  isFree_toFilter_iff.mpr ⟨hJ, (isFree_toFilter_iff.mp hI).2.trans hIJ⟩

/-- If `I.toFilter.IsFree`, then `I` is proper. -/
theorem isProper_of_isFree_toFilter {I : Order.Ideal (Set α)} (hI : I.toFilter.IsFree) :
    I.IsProper :=
  isProper_iff_neBot_toFilter.mpr hI.neBot

/-- Every singleton belongs to any ideal whose dual filter is free. -/
theorem isFree_toFilter_singleton_mem {I : Order.Ideal (Set α)} (hI : I.toFilter.IsFree)
    (x : α) : ({x} : Set α) ∈ I :=
  (isFree_toFilter_iff.mp hI).2 (mem_toIdeal_cofinite_iff.mpr (Set.finite_singleton x))

/-- Any subset not belonging to an ideal with free dual filter is infinite. -/
theorem isFree_toFilter_infinite_of_notMem {I : Order.Ideal (Set α)} (hI : I.toFilter.IsFree)
    {A : Set α} (hA : A ∉ I) : A.Infinite :=
  fun hfin ↦ hA ((isFree_toFilter_iff.mp hI).2 (mem_toIdeal_cofinite_iff.mpr hfin))

/-- On a locally finite-below linear order `Γ` without maximal element, `I.toFilter.IsFree` is
equivalent to `I.IsProper ∧ I.IsDAdmissible`. -/
theorem isFree_toFilter_iff_isProper_and_isDAdmissible {Γ : Type*} [LinearOrder Γ]
    [LocallyFiniteOrderBot Γ] [NoMaxOrder Γ] {I : Order.Ideal (Set Γ)} :
    I.toFilter.IsFree ↔ I.IsProper ∧ I.IsDAdmissible := by
  rw [isFree_toFilter_iff]
  refine and_congr_right fun _ ↦ ⟨fun h n ↦ ?_, fun h s hs ↦ ?_⟩
  · exact h (mem_toIdeal_cofinite_iff.mpr ((Set.finite_Iio n).subset (by simp [Set.compl_Ici])))
  · rcases s.eq_empty_or_nonempty with rfl | hsne
    · exact I.bot_mem
    · have hsfin : s.Finite := mem_toIdeal_cofinite_iff.mp hs
      let m := hsfin.toFinset.max' (hsfin.toFinset_nonempty.mpr hsne)
      obtain ⟨k, hkm⟩ := exists_gt m
      have hsub : s ⊆ (Set.Ici k)ᶜ := fun x hx ↦ by
        rw [Set.compl_Ici, Set.mem_Iio]
        exact (Finset.le_max' _ x (hsfin.mem_toFinset.mpr hx)).trans_lt hkm
      exact I.lower hsub (h k)

/-- If `I.toFilter.IsFree` and `C ∉ I`, then the trace ideal `I.trace C` also has free dual
filter. -/
theorem isFree_toFilter_trace {I : Order.Ideal (Set α)} (hI : I.toFilter.IsFree)
    {C : Set α} (hC : C ∉ I) : (I.trace C).toFilter.IsFree := by
  refine isFree_toFilter_iff.mpr ⟨isProper_trace_iff.mpr hC, fun s hs ↦ ?_⟩
  rw [mem_trace_iff]
  exact (isFree_toFilter_iff.mp hI).2
    (mem_toIdeal_cofinite_iff.mpr ((mem_toIdeal_cofinite_iff.mp hs).image Subtype.val))

/-- For a proper ideal `I`, `Set.univ` belongs to
`PaperLib.SetTheory.CantorIdeal.coideal (I : Set (Set α))`. -/
theorem univ_mem_coideal_of_isProper {I : Order.Ideal (Set α)} (hI : I.IsProper) :
    Set.univ ∈ coideal (I : Set (Set α)) :=
  mem_coideal_iff.mpr hI.top_notMem

/-- The empty set never belongs to `PaperLib.SetTheory.CantorIdeal.coideal (I : Set (Set α))`. -/
theorem empty_notMem_coideal {I : Order.Ideal (Set α)} :
    ∅ ∉ coideal (I : Set (Set α)) := by
  rw [mem_coideal_iff, Classical.not_not]
  exact I.bot_mem

/-- Coideals are upward closed under set inclusion. -/
theorem mem_coideal_of_subset {I : Order.Ideal (Set α)} {A B : Set α} (hAB : A ⊆ B)
    (hA : A ∈ coideal (I : Set (Set α))) : B ∈ coideal (I : Set (Set α)) :=
  fun hB ↦ hA (I.lower hAB hB)

/-- Removing a member of `I` from a set in
`PaperLib.SetTheory.CantorIdeal.coideal (I : Set (Set α))` stays in the coideal. -/
theorem diff_mem_coideal {I : Order.Ideal (Set α)} {A B : Set α}
    (hA : A ∈ coideal (I : Set (Set α))) (hB : B ∈ I) :
    A \ B ∈ coideal (I : Set (Set α)) := by
  intro hdiff
  apply hA
  exact I.lower (Set.subset_sdiff_union A B) (I.sup_mem hdiff hB)

/-- Every member of `I.toFilter` for a proper ideal `I` belongs to
`PaperLib.SetTheory.CantorIdeal.coideal (I : Set (Set α))`.
-/
theorem mem_coideal_of_mem_toFilter {I : Order.Ideal (Set α)} (hI : I.IsProper) {F : Set α}
    (hF : F ∈ I.toFilter) : F ∈ coideal (I : Set (Set α)) :=
  hI.notMem_of_compl_mem (mem_toFilter_iff.mp hF)

/-- Intersecting a coideal set with a member of `I.toFilter` remains in the coideal. -/
theorem inter_mem_coideal_of_mem_toFilter {I : Order.Ideal (Set α)} {A F : Set α}
    (hA : A ∈ coideal (I : Set (Set α))) (hF : F ∈ I.toFilter) :
    A ∩ F ∈ coideal (I : Set (Set α)) := by
  have hdiff : A \ Fᶜ ∈ coideal (I : Set (Set α)) :=
    diff_mem_coideal hA (mem_toFilter_iff.mp hF)
  rwa [Set.sdiff_compl] at hdiff

/-- A family `S` of subsets of `α` is disjoint from `I.toFilter.sets` if and only if for every
`A ∈ S`, the complement `Aᶜ` does not belong to `I`. -/
theorem disjoint_toFilter_iff_le_coideal_compl {I : Order.Ideal (Set α)} {S : Set (Set α)} :
    Disjoint S I.toFilter.sets ↔ ∀ A ∈ S, Aᶜ ∉ I := by
  rw [Set.disjoint_left]
  rfl

/-- An ideal `J` has empty intersection with `I.toFilter.sets` if and only if `Aᶜ ∉ I` for every
`A ∈ J`. -/
theorem coe_inter_toFilter_sets_eq_empty_iff {I J : Order.Ideal (Set α)} :
    (J : Set (Set α)) ∩ I.toFilter.sets = ∅ ↔ ∀ A ∈ J, Aᶜ ∉ I := by
  rw [← Set.disjoint_iff_inter_eq_empty]
  exact disjoint_toFilter_iff_le_coideal_compl

/-- Positive sets for `I.toFilter` (`Filter.IsPositiveSet`) coincide with
`PaperLib.SetTheory.CantorIdeal.coideal`. -/
theorem isPositiveSet_toFilter_iff_mem_coideal {I : Order.Ideal (Set α)} {A : Set α} :
    I.toFilter.IsPositiveSet A ↔ A ∈ coideal (I : Set (Set α)) := by
  rw [Filter.isPositiveSet_iff_notMem_negligibleIdeal, ← Filter.toIdeal_eq_negligibleIdeal,
    Filter.toIdeal_toFilter, mem_coideal_iff]
  rfl

end DualityBridges

/-! ### P-ideals, weak P-ideals, tall ideals, maximal ideals, and coideal partitions -/

section StructuralProperties

variable {α : Type*}

/-- An ideal `I` on `Set α` is a *P-ideal* (via filter pseudo-intersections) if for every
countable sequence `(A k)` in `I` there exists a pseudo-intersection `B ∈ I.toFilter` having
finite intersection with each `A k`. -/
@[expose] def IsPseudoInterPIdeal (I : Order.Ideal (Set α)) : Prop :=
  ∀ A : ℕ → Set α, (∀ k, A k ∈ I) → ∃ B ∈ I.toFilter, ∀ k, (B ∩ A k).Finite

/-- Definitional equality for `Order.Ideal.IsPseudoInterPIdeal`. -/
theorem isPseudoInterPIdeal_def (I : Order.Ideal (Set α)) :
    I.IsPseudoInterPIdeal =
      (∀ A : ℕ → Set α, (∀ k, A k ∈ I) → ∃ B ∈ I.toFilter, ∀ k, (B ∩ A k).Finite) :=
  rfl

/-- Logical equivalence unfolding `Order.Ideal.IsPseudoInterPIdeal`. -/
@[simp, grind =]
theorem isPseudoInterPIdeal_iff {I : Order.Ideal (Set α)} :
    I.IsPseudoInterPIdeal ↔
      ∀ A : ℕ → Set α, (∀ k, A k ∈ I) → ∃ B ∈ I.toFilter, ∀ k, (B ∩ A k).Finite :=
  Iff.rfl

/-- An ideal `I` on `Set α` is a *weak P-ideal* if for every countable sequence `(A k)` in `I`
there exists an `I`-positive set `B ∈ Set.coideal (I : Set (Set α))` having finite intersection
with each `A k`. -/
@[expose] def IsWeakPIdeal (I : Order.Ideal (Set α)) : Prop :=
  ∀ A : ℕ → Set α, (∀ k, A k ∈ I) →
    ∃ B ∈ coideal (I : Set (Set α)), ∀ k, (B ∩ A k).Finite

/-- Definitional equality for `Order.Ideal.IsWeakPIdeal`. -/
theorem isWeakPIdeal_def (I : Order.Ideal (Set α)) :
    I.IsWeakPIdeal =
      (∀ A : ℕ → Set α, (∀ k, A k ∈ I) →
        ∃ B ∈ coideal (I : Set (Set α)), ∀ k, (B ∩ A k).Finite) :=
  rfl

/-- Logical equivalence unfolding `Order.Ideal.IsWeakPIdeal`. -/
@[simp, grind =]
theorem isWeakPIdeal_iff {I : Order.Ideal (Set α)} :
    I.IsWeakPIdeal ↔
      ∀ A : ℕ → Set α, (∀ k, A k ∈ I) →
        ∃ B ∈ coideal (I : Set (Set α)), ∀ k, (B ∩ A k).Finite :=
  Iff.rfl

/-- Every proper P-ideal is a weak P-ideal. -/
theorem IsPseudoInterPIdeal.isWeakPIdeal {I : Order.Ideal (Set α)} (hprop : I.IsProper)
    (hI : I.IsPseudoInterPIdeal) :
    I.IsWeakPIdeal := by
  intro A hA
  obtain ⟨B, hB, hfin⟩ := hI A hA
  exact ⟨B, mem_coideal_of_mem_toFilter hprop hB, hfin⟩

/-- An ideal `I` on `Set α` is *tall* (or *dense*) if every infinite subset of `α` contains an
infinite subset belonging to `I`. -/
@[expose] def IsTallIdeal (I : Order.Ideal (Set α)) : Prop :=
  ∀ A : Set α, A.Infinite → ∃ B ⊆ A, B.Infinite ∧ B ∈ I

/-- Definitional equality for `Order.Ideal.IsTallIdeal`. -/
theorem isTallIdeal_def (I : Order.Ideal (Set α)) :
    I.IsTallIdeal = (∀ A : Set α, A.Infinite → ∃ B ⊆ A, B.Infinite ∧ B ∈ I) :=
  rfl

/-- Logical equivalence unfolding `Order.Ideal.IsTallIdeal`. -/
@[simp, grind =]
theorem isTallIdeal_iff {I : Order.Ideal (Set α)} :
    I.IsTallIdeal ↔ ∀ A : Set α, A.Infinite → ∃ B ⊆ A, B.Infinite ∧ B ∈ I :=
  Iff.rfl

/-- In a maximal ideal `I` on `Set α`, every subset or its complement belongs to `I`. -/
theorem mem_or_compl_mem_of_isMaximal (I : Order.Ideal (Set α)) [hI : I.IsMaximal]
    (A : Set α) : A ∈ I ∨ Aᶜ ∈ I := by
  by_cases hA : A ∈ I
  · exact Or.inl hA
  · right
    have hlt : I < I ⊔ Order.Ideal.principal A := Order.Ideal.lt_sup_principal_of_notMem hA
    have huniv : (Set.univ : Set α) ∈ I ⊔ Order.Ideal.principal A := by
      rw [← SetLike.mem_coe, hI.maximal_proper hlt]
      exact Set.mem_univ _
    obtain ⟨B, hB, D, hDA, htop⟩ := Order.Ideal.mem_sup.mp huniv
    refine I.lower (fun x hx ↦ ?_) hB
    rcases htop (Set.mem_univ x) with hxB | hxD
    · exact hxB
    · exact (hx (hDA hxD)).elim

/-- A proper ideal `I` on `Set α` is maximal if and only if for every `A : Set α`, either `A ∈ I`
or `Aᶜ ∈ I`. -/
theorem IsProper.isMaximal_iff_mem_or_compl_mem {I : Order.Ideal (Set α)} (hI : I.IsProper) :
    I.IsMaximal ↔ ∀ A : Set α, A ∈ I ∨ Aᶜ ∈ I := by
  constructor
  · exact fun h ↦ @mem_or_compl_mem_of_isMaximal _ _ h
  · intro hor
    refine { toIsProper := hI, maximal_proper := ?_ }
    intro J hIJ
    have ⟨A, hAJ, hAI⟩ : ∃ A ∈ J, A ∉ I := Set.not_subset.mp hIJ.not_ge
    have hAcI : Aᶜ ∈ I := (hor A).resolve_left hAI
    have huniv : Set.univ ∈ J := by
      rw [← Set.union_compl_self A]
      exact J.sup_mem hAJ (hIJ.le hAcI)
    exact Set.eq_univ_of_forall fun S ↦ J.lower (Set.subset_univ S) huniv

/-- A proper ideal `I` on `Set α` is maximal if and only if
`PaperLib.SetTheory.CantorIdeal.coideal (I : Set (Set α))`
equals `I.toFilter.sets`. -/
theorem isMaximal_iff_coideal_eq_toFilter {I : Order.Ideal (Set α)} (hI : I.IsProper) :
    I.IsMaximal ↔ coideal (I : Set (Set α)) = I.toFilter.sets := by
  rw [hI.isMaximal_iff_mem_or_compl_mem]
  constructor
  · intro hor
    ext A
    refine ⟨fun hA ↦ (hor A).resolve_left hA, fun hA ↦ mem_coideal_of_mem_toFilter hI hA⟩
  · intro heq A
    by_cases hA : A ∈ I
    · exact Or.inl hA
    · have hco : A ∈ coideal (I : Set (Set α)) := hA
      rw [heq] at hco
      exact Or.inr hco

/-- For `C ∈ Set.coideal (I : Set (Set α))`, the trace ideal `I.trace C` fails to be maximal if
and only if `C` splits into two disjoint subsets both belonging to
`PaperLib.SetTheory.CantorIdeal.coideal (I : Set (Set α))`.
-/
theorem not_isMaximal_trace_iff {I : Order.Ideal (Set α)} {C : Set α}
    (hC : C ∈ coideal (I : Set (Set α))) :
    ¬ (I.trace C).IsMaximal ↔
      ∃ D₁ D₂ : Set α, Disjoint D₁ D₂ ∧ D₁ ∪ D₂ = C ∧
        D₁ ∈ coideal (I : Set (Set α)) ∧ D₂ ∈ coideal (I : Set (Set α)) := by
  have hprop : (I.trace C).IsProper := isProper_trace_iff.mpr hC
  rw [hprop.isMaximal_iff_mem_or_compl_mem]
  push Not
  constructor
  · rintro ⟨A, hA, hAc⟩
    refine ⟨Subtype.val '' A, Subtype.val '' Aᶜ, ?_, ?_, hA, hAc⟩
    · exact Set.disjoint_image_of_injective Subtype.coe_injective disjoint_compl_right
    · rw [← Set.image_union, Set.union_compl_self, Set.image_univ, Subtype.range_coe]
  · rintro ⟨D₁, D₂, hdisj, hunion, hD₁, hD₂⟩
    refine ⟨Subtype.val ⁻¹' D₁, ?_, ?_⟩
    · rw [mem_trace_iff, Subtype.image_preimage_coe]
      have hsub : D₁ ⊆ C := hunion ▸ Set.subset_union_left
      rwa [Set.inter_eq_right.mpr hsub]
    · rw [mem_trace_iff]
      have heq : (Subtype.val ⁻¹' D₁ : Set C)ᶜ = Subtype.val ⁻¹' D₂ := by
        ext ⟨x, hx⟩
        simp only [Set.mem_compl_iff, Set.mem_preimage]
        have hx' : x ∈ D₁ ∪ D₂ := hunion ▸ hx
        exact ⟨fun hx1 ↦ hx'.resolve_left hx1, fun hx2 hx1 ↦ hdisj.le_bot ⟨hx1, hx2⟩⟩
      rw [heq, Subtype.image_preimage_coe]
      have hsub : D₂ ⊆ C := hunion ▸ Set.subset_union_right
      rwa [Set.inter_eq_right.mpr hsub]

private lemma exists_nat_disjoint_coideal_subset_of_subset {I : Order.Ideal (Set α)}
    {C : Set α} (hC : C ∈ coideal (I : Set (Set α)))
    (hsplit : ∀ D ⊆ C, D ∈ coideal (I : Set (Set α)) → ¬ (I.trace D).IsMaximal) :
    ∃ D : ℕ → Set α, Pairwise (Disjoint on D) ∧
      ∀ n, D n ⊆ C ∧ D n ∈ coideal (I : Set (Set α)) := by
  classical
  let SubCo := {S : Set α // S ⊆ C ∧ S ∈ coideal (I : Set (Set α))}
  have hstep : ∀ X : SubCo, ∃ D₁ D₂ : Set α,
      Disjoint D₁ D₂ ∧ D₁ ∪ D₂ = X.1 ∧
        D₁ ∈ coideal (I : Set (Set α)) ∧ D₂ ∈ coideal (I : Set (Set α)) := fun X ↦
    (not_isMaximal_trace_iff X.2.2).mp (hsplit X.1 X.2.1 X.2.2)
  let L (X : SubCo) : Set α := (hstep X).choose
  let R (X : SubCo) : Set α := (hstep X).choose_spec.choose
  have hLR (X : SubCo) :
      Disjoint (L X) (R X) ∧ L X ∪ R X = X.1 ∧
        L X ∈ coideal (I : Set (Set α)) ∧ R X ∈ coideal (I : Set (Set α)) :=
    (hstep X).choose_spec.choose_spec
  have hLsub (X : SubCo) : L X ⊆ X.1 :=
    Set.subset_union_left.trans (hLR X).2.1.subset
  have hRsub (X : SubCo) : R X ⊆ X.1 :=
    Set.subset_union_right.trans (hLR X).2.1.subset
  let rem : ℕ → SubCo := fun n ↦
    Nat.rec ⟨C, Subset.rfl, hC⟩
      (fun _ ih ↦ ⟨R ih, (hRsub ih).trans ih.2.1, (hLR ih).2.2.2⟩) n
  have hrem_succ (m : ℕ) : (rem (m + 1)).1 = R (rem m) := rfl
  have hrem_anti : ∀ {n m : ℕ}, n ≤ m → (rem m).1 ⊆ (rem n).1 := by
    intro n m hnm
    induction hnm with
    | refl => exact Subset.rfl
    | @step m _ ih => exact (hRsub (rem m)).trans ih
  refine ⟨fun n ↦ L (rem n), ?_,
    fun n ↦ ⟨(hLsub (rem n)).trans (rem n).2.1, (hLR (rem n)).2.2.1⟩⟩
  have hlt : ∀ {i j : ℕ}, i < j → Disjoint (L (rem i)) (L (rem j)) := by
    intro i j hij
    have hsub : L (rem j) ⊆ R (rem i) := by
      rw [← hrem_succ i]
      exact (hLsub (rem j)).trans (hrem_anti (Nat.succ_le_of_lt hij))
    exact (hLR (rem i)).1.mono_right hsub
  intro i j hij
  rcases lt_trichotomy i j with h | rfl | h
  · exact hlt h
  · exact (hij rfl).elim
  · exact (hlt h).symm

/-- If no trace ideal on `PaperLib.SetTheory.CantorIdeal.coideal (I : Set (Set α))` is maximal,
then every
`C ∈ Set.coideal (I : Set (Set α))` contains a sequence indexed by `ℕ` of pairwise disjoint
subsets in `PaperLib.SetTheory.CantorIdeal.coideal (I : Set (Set α))`. -/
theorem exists_nat_disjoint_coideal_subset {I : Order.Ideal (Set α)}
    (hsplit : ∀ C ∈ coideal (I : Set (Set α)), ¬ (I.trace C).IsMaximal)
    {C : Set α} (hC : C ∈ coideal (I : Set (Set α))) :
    ∃ D : ℕ → Set α, Pairwise (Disjoint on D) ∧
      ∀ n, D n ⊆ C ∧ D n ∈ coideal (I : Set (Set α)) :=
  exists_nat_disjoint_coideal_subset_of_subset hC fun D _ hD ↦ hsplit D hD

private lemma mem_iInf_ideal_iff {ι : Type*} {M : ι → Order.Ideal (Set α)} {A : Set α} :
    A ∈ (⨅ j, M j) ↔ ∀ j, A ∈ M j := by
  rw [iInf, Order.Ideal.mem_sInf]
  simp

private def pullbackIdeal (I : Order.Ideal (Set α)) (C : Set α) : Order.Ideal (Set α) where
  carrier := {A : Set α | A ∩ C ∈ I}
  lower' _ _ hAB hB := I.lower (Set.inter_subset_inter_left C hAB) hB
  nonempty' := ⟨∅, by
    change (∅ : Set α) ∩ C ∈ I
    rw [Set.empty_inter]
    exact I.bot_mem⟩
  directed' A hA B hB :=
    ⟨A ∪ B, by
      change (A ∪ B) ∩ C ∈ I
      rw [Set.union_inter_distrib_right]
      exact I.sup_mem hA hB,
     Set.subset_union_left, Set.subset_union_right⟩

private lemma isMaximal_pullbackIdeal {I : Order.Ideal (Set α)} {C : Set α}
    (hC : C ∈ coideal (I : Set (Set α))) (hmax : (I.trace C).IsMaximal) :
    (pullbackIdeal I C).IsMaximal := by
  have hprop : (pullbackIdeal I C).IsProper := by
    rw [isProper_iff_top_notMem]
    change Set.univ ∩ C ∉ I
    rwa [Set.univ_inter]
  rw [hprop.isMaximal_iff_mem_or_compl_mem]
  intro A
  rcases @mem_or_compl_mem_of_isMaximal _ _ hmax (Subtype.val ⁻¹' A) with h | h
  · left
    rw [mem_trace_iff, Subtype.image_preimage_coe, Set.inter_comm] at h
    exact h
  · right
    rw [mem_trace_iff] at h
    have heq : Subtype.val '' (Subtype.val ⁻¹' A : Set C)ᶜ = Aᶜ ∩ C := by
      change Subtype.val '' (Subtype.val ⁻¹' Aᶜ : Set C) = Aᶜ ∩ C
      rw [Subtype.image_preimage_coe, Set.inter_comm]
    rwa [heq] at h

/-- **Meza-Alcántara finite-intersection theorem** (`ℕ`-indexed form): for a proper ideal `I` on
`Set α`, there exists a countable pairwise disjoint partition of `Set.univ` into sets in
`PaperLib.SetTheory.CantorIdeal.coideal (I : Set (Set α))` if and only if `I` is not an
intersection of finitely many maximal
ideals. -/
theorem exists_nat_partition_coideal_iff {I : Order.Ideal (Set α)} (hI : I.IsProper) :
    (∃ P : ℕ → Set α, Pairwise (Disjoint on P) ∧ (⋃ n, P n) = Set.univ ∧
      ∀ n, P n ∈ coideal (I : Set (Set α))) ↔
      ¬ ∃ (k : ℕ) (M : Fin k → Order.Ideal (Set α)), (∀ j, (M j).IsMaximal) ∧ I = ⨅ j, M j := by
  classical
  constructor
  · rintro ⟨P, hdisj, -, hP⟩ ⟨k, M, hMmax, rfl⟩
    have hex : ∀ i : Fin (k + 1), ∃ j : Fin k, P i ∉ M j := by
      intro i
      by_contra! hall
      exact hP i (mem_iInf_ideal_iff.mpr hall)
    choose f hf using hex
    obtain ⟨i₁, i₂, hne, hfeq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    have hmax := hMmax (f i₁)
    have hcompl : (P i₁)ᶜ ∈ M (f i₁) :=
      (@mem_or_compl_mem_of_isMaximal _ _ hmax (P i₁)).resolve_left (hf i₁)
    have hsub : P i₂ ⊆ (P i₁)ᶜ :=
      Disjoint.subset_compl_left (hdisj (Fin.val_ne_of_ne hne))
    exact hf i₂ (hfeq ▸ (M (f i₁)).lower hsub hcompl)
  · intro hnotfin
    suffices hseq : ∃ D : ℕ → Set α, Pairwise (Disjoint on D) ∧
        ∀ n, D n ∈ coideal (I : Set (Set α)) by
      obtain ⟨D, hdisj, hD⟩ := hseq
      let R : Set α := (⋃ n, D n)ᶜ
      let P : ℕ → Set α := fun n ↦
        match n with
        | 0 => D 0 ∪ R
        | m + 1 => D (m + 1)
      refine ⟨P, ?_, ?_, ?_⟩
      · have hdisjR : ∀ m : ℕ, Disjoint R (D m) := fun m ↦
          disjoint_compl_left.mono_right (Set.subset_iUnion D m)
        intro i j hij
        cases i with
        | zero =>
          cases j with
          | zero => exact (hij rfl).elim
          | succ m =>
            exact (hdisj (Nat.zero_ne_add_one m)).union_left (hdisjR (m + 1))
        | succ m₁ =>
          cases j with
          | zero =>
            exact ((hdisj (Nat.zero_ne_add_one m₁)).union_left (hdisjR (m₁ + 1))).symm
          | succ m₂ => exact hdisj hij
      · ext x
        simp only [Set.mem_univ, iff_true, Set.mem_iUnion]
        by_cases hx : ∃ n, x ∈ D n
        · rcases hx with ⟨_ | m, hxm⟩
          · exact ⟨0, Or.inl hxm⟩
          · exact ⟨m + 1, hxm⟩
        · exact ⟨0, Or.inr (by simpa [R, Set.mem_iUnion] using hx)⟩
      · rintro (_ | m)
        · exact mem_coideal_of_subset Set.subset_union_left (hD 0)
        · exact hD (m + 1)
    by_contra hnoseq
    have hatom : ∀ B ∈ coideal (I : Set (Set α)),
        ∃ C ⊆ B, C ∈ coideal (I : Set (Set α)) ∧ (I.trace C).IsMaximal := by
      intro B hB
      by_contra! hnoatom
      obtain ⟨D, hdisj, hD⟩ := exists_nat_disjoint_coideal_subset_of_subset hB hnoatom
      exact hnoseq ⟨D, hdisj, fun n ↦ (hD n).2⟩
    have hrem : ∀ (k : ℕ) (C : Fin k → Set α),
        Pairwise (Disjoint on C) →
        (∀ j, C j ∈ coideal (I : Set (Set α)) ∧ (I.trace (C j)).IsMaximal) →
        (⋃ j, C j)ᶜ ∈ coideal (I : Set (Set α)) := by
      intro k C _ hCmax hcomplI
      apply hnotfin
      refine ⟨k, fun j ↦ pullbackIdeal I (C j),
        fun j ↦ isMaximal_pullbackIdeal (hCmax j).1 (hCmax j).2, ?_⟩
      ext A
      simp only [SetLike.mem_coe, mem_iInf_ideal_iff]
      constructor
      · exact fun hA j ↦ I.lower Set.inter_subset_left hA
      · intro hA
        have hunion : (⋃ j : Fin k, A ∩ C j) ∈ I := Order.Ideal.iSup_mem hA
        have hsub : A ⊆ (⋃ j : Fin k, C j)ᶜ ∪ (⋃ j : Fin k, A ∩ C j) := by
          intro x hx
          by_cases hxc : x ∈ ⋃ j : Fin k, C j
          · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxc
            exact Or.inr (Set.mem_iUnion.mpr ⟨j, hx, hj⟩)
          · exact Or.inl hxc
        exact I.lower hsub (I.sup_mem hcomplI hunion)
    let Fam (k : ℕ) :=
      {C : Fin k → Set α // Pairwise (Disjoint on C) ∧
        ∀ j, C j ∈ coideal (I : Set (Set α)) ∧ (I.trace (C j)).IsMaximal}
    let nextAtom {k : ℕ} (F : Fam k) :
        {A : Set α // A ⊆ (⋃ j, F.1 j)ᶜ ∧
          A ∈ coideal (I : Set (Set α)) ∧ (I.trace A).IsMaximal} :=
      let hex := hatom (⋃ j, F.1 j)ᶜ (hrem k F.1 F.2.1 F.2.2)
      ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.1, hex.choose_spec.2.2⟩
    let fam : ∀ k : ℕ, Fam k := fun k ↦
      Nat.rec ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
        (fun n F ↦
          let A := nextAtom F
          ⟨Fin.snoc F.1 A.1, by
            intro i j
            refine i.lastCases ?_ (fun i' ↦ ?_)
            · refine j.lastCases (fun hij ↦ (hij rfl).elim) (fun j' _ ↦ ?_)
              simp only [Function.onFun, Fin.snoc_last, Fin.snoc_castSucc]
              exact Disjoint.mono_left A.2.1
                (disjoint_compl_left.mono_right (Set.subset_iUnion F.1 j'))
            · refine j.lastCases (fun _ ↦ ?_) (fun j' hij ↦ ?_)
              · simp only [Function.onFun, Fin.snoc_last, Fin.snoc_castSucc]
                exact (Disjoint.mono_left A.2.1
                  (disjoint_compl_left.mono_right (Set.subset_iUnion F.1 i'))).symm
              · simp only [Function.onFun, Fin.snoc_castSucc]
                exact F.2.1 fun h ↦ hij (congrArg Fin.castSucc h),
           fun i ↦ i.lastCases (by rw [Fin.snoc_last]; exact A.2.2)
             (fun i' ↦ by rw [Fin.snoc_castSucc]; exact F.2.2 i')⟩) k
    have hcompat : ∀ {m n : ℕ} (hmn : m < n),
        (fam n).1 ⟨m, hmn⟩ = (fam (m + 1)).1 (Fin.last m) := by
      intro m n hmn
      induction hmn with
      | refl => rfl
      | @step n hmn ih =>
        have hsnoc : (fam (n + 1)).1 (Fin.castSucc ⟨m, hmn⟩) = (fam n).1 ⟨m, hmn⟩ :=
          @Fin.snoc_castSucc n (fun _ ↦ Set α) (nextAtom (fam n)).1 (fam n).1 ⟨m, hmn⟩
        exact hsnoc.trans ih
    refine hnoseq ⟨fun m ↦ (fam (m + 1)).1 (Fin.last m), ?_,
      fun m ↦ ((fam (m + 1)).2.2 (Fin.last m)).1⟩
    have hlt : ∀ {m₁ m₂ : ℕ}, m₁ < m₂ →
        Disjoint ((fam (m₁ + 1)).1 (Fin.last m₁)) ((fam (m₂ + 1)).1 (Fin.last m₂)) := by
      intro m₁ m₂ h
      have h1 := hcompat (Nat.lt_succ_of_lt h)
      have h2 : (fam (m₂ + 1)).1 ⟨m₂, Nat.lt_succ_self m₂⟩ = (fam (m₂ + 1)).1 (Fin.last m₂) := rfl
      rw [← h1, ← h2]
      exact (fam (m₂ + 1)).2.1 (Fin.ne_of_lt h)
    intro m₁ m₂ hne
    rcases lt_trichotomy m₁ m₂ with h | rfl | h
    · exact hlt h
    · exact (hne rfl).elim
    · exact (hlt h).symm

end StructuralProperties

/-! ### `I*`-convergence (`TendstoStar`) and `I⁺`-convergence (`TendstoPlus`) -/

section Convergence

/-- Metric characterization of `Filter.Tendsto a I.toFilter (𝓝 L)` using strict threshold sets
`{n | ε < dist (a n) L}`. -/
theorem tendsto_toFilter_iff_gt_dist {α β : Type*} [PseudoMetricSpace β]
    {I : Order.Ideal (Set α)} {a : α → β} {L : β} :
    Filter.Tendsto a I.toFilter (𝓝 L) ↔ ∀ ε > 0, {n : α | ε < dist (a n) L} ∈ I := by
  rw [tendsto_toFilter_iff_dist]
  constructor
  · exact fun h ε hε ↦ I.lower (fun _ (hn : ε < _) ↦ le_of_lt hn) (h ε hε)
  · intro h ε hε
    refine I.lower (fun _ (hn : ε ≤ _) ↦ ?_) (h (ε / 2) (half_pos hε))
    exact (half_lt_self hε).trans_le hn

/-- Real absolute-value characterization of `Filter.Tendsto a I.toFilter (𝓝 L)`. -/
theorem tendsto_toFilter_real_iff {α : Type*} {I : Order.Ideal (Set α)} {a : α → ℝ} {L : ℝ} :
    Filter.Tendsto a I.toFilter (𝓝 L) ↔ ∀ ε > 0, {n : α | ε ≤ |a n - L|} ∈ I := by
  simp_rw [tendsto_toFilter_iff_dist, Real.dist_eq]

/-- On `ℕ`, `Filter.Tendsto a I.toFilter (𝓝 L)` for a free dual filter coincides with
`PaperLib.SetTheory.CantorIdeal.TendstoIdeal (I : Set (Set ℕ)) a L`. -/
theorem tendsto_toFilter_iff_tendstoIdeal_nat {I : Order.Ideal (Set ℕ)} (hI : I.toFilter.IsFree)
    {a : ℕ → ℝ} {L : ℝ} :
    Filter.Tendsto a I.toFilter (𝓝 L) ↔ TendstoIdeal (I : Set (Set ℕ)) a L := by
  have hfree : IsFreeIdeal (I : Set (Set ℕ)) := isFree_toFilter_iff_isFreeIdeal.mp hI
  rw [IsFreeIdeal.tendstoIdeal_iff_tendsto_dualFilter hfree]
  rfl

/-- *`I*`-convergence* (subsequential convergence on a dual-filter set): there exists
`F ∈ I.toFilter` along which `a` converges to `L` with respect to the preorder on `α`. -/
@[expose] def TendstoStar {α β : Type*} [Preorder α] [PseudoMetricSpace β]
    (I : Order.Ideal (Set α)) (a : α → β) (L : β) : Prop :=
  ∃ F ∈ I.toFilter, ∀ ε > 0, ∃ k : α, ∀ n ∈ F, k ≤ n → dist (a n) L < ε

/-- Definitional equality for `Order.Ideal.TendstoStar`. -/
theorem tendstoStar_def {α β : Type*} [Preorder α] [PseudoMetricSpace β]
    (I : Order.Ideal (Set α)) (a : α → β) (L : β) :
    I.TendstoStar a L =
      (∃ F ∈ I.toFilter, ∀ ε > 0, ∃ k : α, ∀ n ∈ F, k ≤ n → dist (a n) L < ε) :=
  rfl

/-- Logical equivalence unfolding `Order.Ideal.TendstoStar`. -/
@[simp, grind =]
theorem tendstoStar_iff {α β : Type*} [Preorder α] [PseudoMetricSpace β]
    {I : Order.Ideal (Set α)} {a : α → β} {L : β} :
    I.TendstoStar a L ↔
      ∃ F ∈ I.toFilter, ∀ ε > 0, ∃ k : α, ∀ n ∈ F, k ≤ n → dist (a n) L < ε :=
  Iff.rfl

/-- Real absolute-value characterization of `Order.Ideal.TendstoStar`. -/
theorem tendstoStar_real_iff {α : Type*} [Preorder α] {I : Order.Ideal (Set α)}
    {a : α → ℝ} {L : ℝ} :
    I.TendstoStar a L ↔
      ∃ F ∈ I.toFilter, ∀ ε > 0, ∃ k : α, ∀ n ∈ F, k ≤ n → |a n - L| < ε := by
  simp_rw [tendstoStar_iff, Real.dist_eq]

/-- *`I⁺`-convergence* (subsequential convergence on a coideal set): there exists
`A ∈ Set.coideal (I : Set (Set α))` along which `a` converges to `L` with respect to the preorder
on `α`. -/
@[expose] def TendstoPlus {α β : Type*} [Preorder α] [PseudoMetricSpace β]
    (I : Order.Ideal (Set α)) (a : α → β) (L : β) : Prop :=
  ∃ A ∈ coideal (I : Set (Set α)),
    ∀ ε > 0, ∃ k : α, ∀ n ∈ A, k ≤ n → dist (a n) L < ε

/-- Definitional equality for `Order.Ideal.TendstoPlus`. -/
theorem tendstoPlus_def {α β : Type*} [Preorder α] [PseudoMetricSpace β]
    (I : Order.Ideal (Set α)) (a : α → β) (L : β) :
    I.TendstoPlus a L =
      (∃ A ∈ coideal (I : Set (Set α)),
        ∀ ε > 0, ∃ k : α, ∀ n ∈ A, k ≤ n → dist (a n) L < ε) :=
  rfl

/-- Logical equivalence unfolding `Order.Ideal.TendstoPlus`. -/
@[simp, grind =]
theorem tendstoPlus_iff {α β : Type*} [Preorder α] [PseudoMetricSpace β]
    {I : Order.Ideal (Set α)} {a : α → β} {L : β} :
    I.TendstoPlus a L ↔
      ∃ A ∈ coideal (I : Set (Set α)),
        ∀ ε > 0, ∃ k : α, ∀ n ∈ A, k ≤ n → dist (a n) L < ε :=
  Iff.rfl

/-- Real absolute-value characterization of `Order.Ideal.TendstoPlus`. -/
theorem tendstoPlus_real_iff {α : Type*} [Preorder α] {I : Order.Ideal (Set α)}
    {a : α → ℝ} {L : ℝ} :
    I.TendstoPlus a L ↔
      ∃ A ∈ coideal (I : Set (Set α)),
        ∀ ε > 0, ∃ k : α, ∀ n ∈ A, k ≤ n → |a n - L| < ε := by
  simp_rw [tendstoPlus_iff, Real.dist_eq]

/-- `I*`-convergence is monotone in the ideal `I`. -/
theorem TendstoStar.mono_ideal {α β : Type*} [Preorder α] [PseudoMetricSpace β]
    {I J : Order.Ideal (Set α)} {a : α → β} {L : β} (hIJ : I ≤ J) (h : I.TendstoStar a L) :
    J.TendstoStar a L := by
  obtain ⟨F, hF, hk⟩ := h
  exact ⟨F, hIJ hF, hk⟩

/-- Every `I*`-convergent family along a free ideal on a locally finite-below linear order
converges along `I.toFilter`. -/
theorem TendstoStar.tendsto_toFilter {α β : Type*} [LinearOrder α] [LocallyFiniteOrderBot α]
    [PseudoMetricSpace β] {I : Order.Ideal (Set α)} (hI : I.toFilter.IsFree) {a : α → β} {L : β}
    (h : I.TendstoStar a L) : Filter.Tendsto a I.toFilter (𝓝 L) := by
  obtain ⟨F, hF, hk⟩ := h
  rw [tendsto_toFilter_iff_dist]
  intro ε hε
  obtain ⟨k, hkε⟩ := hk ε hε
  have hsub : {n : α | ε ≤ dist (a n) L} ⊆ Fᶜ ∪ Set.Iic k := by
    intro n hn
    by_cases hnF : n ∈ F
    · right
      change n ≤ k
      by_contra hnk
      exact not_lt_of_ge hn (hkε n hnF (le_of_not_ge hnk))
    · exact Or.inl hnF
  have hIic : Set.Iic k ∈ I :=
    (isFree_toFilter_iff.mp hI).2 (mem_toIdeal_cofinite_iff.mpr (Set.finite_Iic k))
  exact I.lower hsub (I.sup_mem (mem_toFilter_iff.mp hF) hIic)

/-- Every `I*`-convergent family along a proper ideal is `I⁺`-convergent. -/
theorem TendstoStar.tendstoPlus {α β : Type*} [Preorder α] [PseudoMetricSpace β]
    {I : Order.Ideal (Set α)} (hI : I.IsProper) {a : α → β} {L : β} (h : I.TendstoStar a L) :
    I.TendstoPlus a L := by
  obtain ⟨F, hF, hk⟩ := h
  exact ⟨F, mem_coideal_of_mem_toFilter hI hF, hk⟩

/-- Along a nonempty directed preorder `Γ`, `(cofinal Γ).TendstoStar a L` coincides with ordinary
`Filter.atTop` convergence. -/
theorem tendstoStar_cofinal_iff {Γ β : Type*} [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ]
    [PseudoMetricSpace β] {a : Γ → β} {L : β} :
    (cofinal Γ).TendstoStar a L ↔ Filter.Tendsto a Filter.atTop (𝓝 L) := by
  constructor
  · rintro ⟨F, hF, hk⟩
    rw [mem_toFilter_iff, cofinal_def, Filter.mem_toIdeal_iff, compl_compl,
      Filter.mem_atTop_sets] at hF
    obtain ⟨n₀, hn₀⟩ := hF
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨k, hkε⟩ := hk ε hε
    obtain ⟨m, hm₀, hmk⟩ := exists_ge_ge n₀ k
    exact Filter.eventually_atTop.mpr
      ⟨m, fun n hmn ↦ hkε n (hn₀ n (hm₀.trans hmn)) (hmk.trans hmn)⟩
  · intro h
    refine ⟨Set.univ, Filter.univ_mem, fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp h ε hε)
    exact ⟨N, fun n _ hn ↦ hN n hn⟩

/-- On `ℕ`, `(Filter.cofinite : Filter ℕ).toIdeal.TendstoStar a L` coincides with ordinary
`Filter.atTop` convergence. -/
theorem tendstoStar_toIdeal_cofinite_nat_iff {β : Type*} [PseudoMetricSpace β]
    {a : ℕ → β} {L : β} :
    (Filter.cofinite : Filter ℕ).toIdeal.TendstoStar a L ↔ Filter.Tendsto a Filter.atTop (𝓝 L) := by
  rw [← cofinal_nat_eq_cofinite]
  exact tendstoStar_cofinal_iff

/-- In a seminormed additive group, `Filter.Tendsto a I.toFilter (𝓝 0)` is equivalent to
convergence of norms to `0`. -/
theorem tendsto_toFilter_zero_iff_norm {α β : Type*} [SeminormedAddCommGroup β]
    {I : Order.Ideal (Set α)} {a : α → β} :
    Filter.Tendsto a I.toFilter (𝓝 0) ↔ Filter.Tendsto (fun n ↦ ‖a n‖) I.toFilter (𝓝 0) := by
  simp_rw [tendsto_toFilter_iff_dist, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]

/-- In a seminormed additive group, `I*`-convergence to `0` is equivalent to `I*`-convergence of
norms to `0`. -/
theorem tendstoStar_zero_iff_norm {α β : Type*} [Preorder α] [SeminormedAddCommGroup β]
    {I : Order.Ideal (Set α)} {a : α → β} :
    I.TendstoStar a 0 ↔ I.TendstoStar (fun n ↦ ‖a n‖) 0 := by
  simp_rw [tendstoStar_iff, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]

/-- In a seminormed additive group, `I⁺`-convergence to `0` is equivalent to `I⁺`-convergence of
norms to `0`. -/
theorem tendstoPlus_zero_iff_norm {α β : Type*} [Preorder α] [SeminormedAddCommGroup β]
    {I : Order.Ideal (Set α)} {a : α → β} :
    I.TendstoPlus a 0 ↔ I.TendstoPlus (fun n ↦ ‖a n‖) 0 := by
  simp_rw [tendstoPlus_iff, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]

private lemma forall_dist_const_mul_lt {α β : Type*} [Preorder α] [SeminormedRing β]
    {S : Set α} {a : α → β} {L : β} (c : β)
    (hS : ∀ ε > 0, ∃ k : α, ∀ n ∈ S, k ≤ n → dist (a n) L < ε) :
    ∀ ε > 0, ∃ k : α, ∀ n ∈ S, k ≤ n → dist (c * a n) (c * L) < ε := by
  intro ε hε
  obtain ⟨k₀, -⟩ := hS 1 zero_lt_one
  by_cases hc : ‖c‖ = 0
  · refine ⟨k₀, fun n _ _ ↦ ?_⟩
    calc
      dist (c * a n) (c * L) = ‖c * (a n - L)‖ := by rw [dist_eq_norm, mul_sub]
      _ ≤ ‖c‖ * ‖a n - L‖ := norm_mul_le _ _
      _ = 0 := by rw [hc, zero_mul]
      _ < ε := hε
  · have hcpos : 0 < ‖c‖ := lt_of_le_of_ne (norm_nonneg c) (Ne.symm hc)
    obtain ⟨k, hk⟩ := hS (ε / ‖c‖) (div_pos hε hcpos)
    refine ⟨k, fun n hn hkn ↦ ?_⟩
    calc
      dist (c * a n) (c * L) = ‖c * (a n - L)‖ := by rw [dist_eq_norm, mul_sub]
      _ ≤ ‖c‖ * ‖a n - L‖ := norm_mul_le _ _
      _ = ‖c‖ * dist (a n) L := by rw [dist_eq_norm]
      _ < ‖c‖ * (ε / ‖c‖) := mul_lt_mul_of_pos_left (hk n hn hkn) hcpos
      _ = ε := mul_div_cancel₀ ε hc

/-- Left multiplication by a constant preserves `I*`-convergence in a seminormed ring. -/
theorem TendstoStar.const_mul {α β : Type*} [Preorder α] [SeminormedRing β]
    {I : Order.Ideal (Set α)} {a : α → β} {L : β} (c : β) (h : I.TendstoStar a L) :
    I.TendstoStar (fun n ↦ c * a n) (c * L) := by
  obtain ⟨F, hF, hk⟩ := h
  exact ⟨F, hF, forall_dist_const_mul_lt c hk⟩

/-- Left multiplication by a constant preserves `I⁺`-convergence in a seminormed ring. -/
theorem TendstoPlus.const_mul {α β : Type*} [Preorder α] [SeminormedRing β]
    {I : Order.Ideal (Set α)} {a : α → β} {L : β} (c : β) (h : I.TendstoPlus a L) :
    I.TendstoPlus (fun n ↦ c * a n) (c * L) := by
  obtain ⟨A, hA, hk⟩ := h
  exact ⟨A, hA, forall_dist_const_mul_lt c hk⟩

end Convergence

/-! ### Characterizations of P-ideals, maximal ideals, and weak P-ideals via convergence -/

section ConvergenceCharacterizations

private noncomputable def seqOfIdealSeq (A : ℕ → Set ℕ) (n : ℕ) : ℝ := by
  classical
  exact if h : ∃ m : ℕ, n ∈ A m then (1 : ℝ) / ((Nat.find h : ℝ) + 1) else 0

private lemma tendsto_seqOfIdealSeq_zero {I : Order.Ideal (Set ℕ)} {A : ℕ → Set ℕ}
    (hA : ∀ k, A k ∈ I) : Filter.Tendsto (seqOfIdealSeq A) I.toFilter (𝓝 0) := by
  classical
  rw [tendsto_toFilter_real_iff]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
  have hsub : {n : ℕ | ε ≤ |seqOfIdealSeq A n - 0|} ⊆ ⋃ m ∈ Finset.range (M + 1), A m := by
    intro n hn
    change ε ≤ |seqOfIdealSeq A n - 0| at hn
    simp only [sub_zero, seqOfIdealSeq] at hn
    split_ifs at hn with hex
    · rw [abs_of_pos (by positivity)] at hn
      have hlt : Nat.find hex < M + 1 := by
        by_contra hge
        have hleM : (M : ℝ) ≤ (Nat.find hex : ℝ) := by
          exact_mod_cast Nat.le_of_succ_le (le_of_not_gt hge)
        have hle : (1 : ℝ) / ((Nat.find hex : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) := by
          gcongr
        linarith
      exact Set.mem_biUnion (Finset.mem_range.mpr hlt) (Nat.find_spec hex)
    · rw [abs_zero] at hn
      linarith
  exact I.lower hsub (Order.Ideal.biSup_finset_mem fun m _ ↦ hA m)

private lemma finite_inter_of_forall_seqOfIdealSeq {A : ℕ → Set ℕ} {B : Set ℕ}
    (hB : ∀ ε > 0, ∃ k : ℕ, ∀ n ∈ B, k ≤ n → |seqOfIdealSeq A n - 0| < ε) :
    ∀ m : ℕ, (B ∩ A m).Finite := by
  classical
  intro m
  obtain ⟨k, hk⟩ := hB ((1 : ℝ) / ((m : ℝ) + 1)) (by positivity)
  refine (Set.finite_Iio k).subset fun n ⟨hnB, hnA⟩ ↦ ?_
  change n < k
  by_contra hnk
  have hlt := hk n hnB (le_of_not_gt hnk)
  simp only [seqOfIdealSeq, sub_zero] at hlt
  split_ifs at hlt with hex
  · rw [abs_of_pos (by positivity)] at hlt
    have hfind : (Nat.find hex : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.find_min' hex hnA
    have hge : (1 : ℝ) / ((m : ℝ) + 1) ≤ (1 : ℝ) / ((Nat.find hex : ℝ) + 1) := by
      gcongr
    linarith
  · exact hex ⟨m, hnA⟩

/-- **Kostyrko–Šalát–Wilczyński theorem** (`ℕ` form): an ideal `I` on `Set ℕ` with free dual
filter is a P-ideal if and only if `Filter.Tendsto a I.toFilter (𝓝 L)` and `I.TendstoStar a L`
coincide for all real sequences. -/
theorem isPIdeal_iff_tendsto_iff_tendstoStar_nat {I : Order.Ideal (Set ℕ)}
    (hI : I.toFilter.IsFree) :
    I.IsPseudoInterPIdeal ↔ ∀ (a : ℕ → ℝ) (L : ℝ),
      Filter.Tendsto a I.toFilter (𝓝 L) ↔ I.TendstoStar a L := by
  constructor
  · intro hP a L
    refine ⟨fun ha ↦ ?_, fun ha ↦ ha.tendsto_toFilter hI⟩
    have hA : ∀ m : ℕ, {n : ℕ | (1 : ℝ) / ((m : ℝ) + 1) ≤ dist (a n) L} ∈ I :=
      fun m ↦ tendsto_toFilter_iff_dist.mp ha _ (by positivity)
    obtain ⟨B, hB, hfin⟩ := hP _ hA
    refine ⟨B, hB, fun ε hε ↦ ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    refine ⟨(hfin m).toFinset.sup id + 1, fun n hnB hkn ↦ ?_⟩
    by_contra hge
    have hnA : n ∈ {j : ℕ | (1 : ℝ) / ((m : ℝ) + 1) ≤ dist (a j) L} :=
      hm.le.trans (le_of_not_gt hge)
    have hmem : n ∈ (hfin m).toFinset := (hfin m).mem_toFinset.mpr ⟨hnB, hnA⟩
    have hle : n ≤ (hfin m).toFinset.sup id := Finset.le_sup (f := id) hmem
    omega
  · intro heqv A hA
    have hstar : I.TendstoStar (seqOfIdealSeq A) 0 :=
      (heqv (seqOfIdealSeq A) 0).mp (tendsto_seqOfIdealSeq_zero hA)
    rw [tendstoStar_real_iff] at hstar
    obtain ⟨B, hB, hk⟩ := hstar
    exact ⟨B, hB, finite_inter_of_forall_seqOfIdealSeq hk⟩

/-- An ideal `I` on `Set ℕ` with free dual filter is maximal if and only if `I⁺`-convergence
implies `I`-convergence for all real sequences. -/
theorem isMaximal_iff_tendstoPlus_imp_tendsto_nat {I : Order.Ideal (Set ℕ)}
    (hI : I.toFilter.IsFree) :
    I.IsMaximal ↔ ∀ (a : ℕ → ℝ) (L : ℝ),
      I.TendstoPlus a L → Filter.Tendsto a I.toFilter (𝓝 L) := by
  have hprop : I.IsProper := isProper_of_isFree_toFilter hI
  constructor
  · intro hmax a L hplus
    have heq : coideal (I : Set (Set ℕ)) = I.toFilter.sets :=
      (isMaximal_iff_coideal_eq_toFilter hprop).mp hmax
    obtain ⟨A, hA, hk⟩ := hplus
    have hAd : A ∈ I.toFilter := by
      change A ∈ I.toFilter.sets
      rwa [← heq]
    exact TendstoStar.tendsto_toFilter hI ⟨A, hAd, hk⟩
  · intro himp
    rw [hprop.isMaximal_iff_mem_or_compl_mem]
    intro S
    by_cases hS : S ∈ I
    · exact Or.inl hS
    · right
      classical
      let a : ℕ → ℝ := Sᶜ.indicator fun _ ↦ 1
      have hplus : I.TendstoPlus a 0 := by
        rw [tendstoPlus_real_iff]
        refine ⟨S, hS, fun ε hε ↦ ⟨0, fun n hnS _ ↦ ?_⟩⟩
        have han : a n = 0 := Set.indicator_of_notMem (by simp [hnS]) _
        simp [han, hε]
      have htend : Filter.Tendsto a I.toFilter (𝓝 0) := himp a 0 hplus
      have hhalf : {n : ℕ | (1 / 2 : ℝ) ≤ |a n - 0|} ∈ I :=
        tendsto_toFilter_real_iff.mp htend (1 / 2) (by norm_num)
      refine I.lower (fun n hn ↦ ?_) hhalf
      have han : a n = 1 := Set.indicator_of_mem hn _
      change (1 / 2 : ℝ) ≤ |a n - 0|
      rw [han, sub_zero, abs_one]
      norm_num

/-- An ideal `I` on `Set ℕ` with free dual filter is maximal if and only if `I⁺`-convergence and
`I*`-convergence coincide for all real sequences. -/
theorem isMaximal_iff_tendstoPlus_iff_tendstoStar_nat {I : Order.Ideal (Set ℕ)}
    (hI : I.toFilter.IsFree) :
    I.IsMaximal ↔ ∀ (a : ℕ → ℝ) (L : ℝ), I.TendstoPlus a L ↔ I.TendstoStar a L := by
  have hprop : I.IsProper := isProper_of_isFree_toFilter hI
  constructor
  · intro hmax a L
    have heq : coideal (I : Set (Set ℕ)) = I.toFilter.sets :=
      (isMaximal_iff_coideal_eq_toFilter hprop).mp hmax
    refine ⟨fun ⟨A, hA, hk⟩ ↦ ⟨A, ?_, hk⟩, fun h ↦ h.tendstoPlus hprop⟩
    change A ∈ I.toFilter.sets
    rwa [← heq]
  · intro heqv
    rw [isMaximal_iff_tendstoPlus_imp_tendsto_nat hI]
    exact fun a L hplus ↦ ((heqv a L).mp hplus).tendsto_toFilter hI

/-- **Filipów–Mrożek–Recław–Szuca theorem** (`ℕ` form): an ideal `I` on `Set ℕ` is a weak P-ideal
if and only if `I`-convergence implies `I⁺`-convergence for all real sequences. -/
theorem isWeakPIdeal_iff_tendsto_imp_tendstoPlus_nat {I : Order.Ideal (Set ℕ)} :
    I.IsWeakPIdeal ↔ ∀ (a : ℕ → ℝ) (L : ℝ),
      Filter.Tendsto a I.toFilter (𝓝 L) → I.TendstoPlus a L := by
  constructor
  · intro hWP a L ha
    have hA : ∀ m : ℕ, {n : ℕ | (1 : ℝ) / ((m : ℝ) + 1) ≤ dist (a n) L} ∈ I :=
      fun m ↦ tendsto_toFilter_iff_dist.mp ha _ (by positivity)
    obtain ⟨B, hB, hfin⟩ := hWP _ hA
    refine ⟨B, hB, fun ε hε ↦ ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    refine ⟨(hfin m).toFinset.sup id + 1, fun n hnB hkn ↦ ?_⟩
    by_contra hge
    have hnA : n ∈ {j : ℕ | (1 : ℝ) / ((m : ℝ) + 1) ≤ dist (a j) L} :=
      hm.le.trans (le_of_not_gt hge)
    have hmem : n ∈ (hfin m).toFinset := (hfin m).mem_toFinset.mpr ⟨hnB, hnA⟩
    have hle : n ≤ (hfin m).toFinset.sup id := Finset.le_sup (f := id) hmem
    omega
  · intro himp A hA
    have hplus : I.TendstoPlus (seqOfIdealSeq A) 0 :=
      himp (seqOfIdealSeq A) 0 (tendsto_seqOfIdealSeq_zero hA)
    rw [tendstoPlus_real_iff] at hplus
    obtain ⟨B, hB, hk⟩ := hplus
    exact ⟨B, hB, finite_inter_of_forall_seqOfIdealSeq hk⟩

end ConvergenceCharacterizations

end Order.Ideal
