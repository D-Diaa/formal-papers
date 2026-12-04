/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import PaperLib.Topology.Cardinal.Defs
public import Mathlib.SetTheory.Cardinal.Regular

import PaperLib.SetTheory.BanachBiorthogonalConsistency.DeltaSystem
import PaperLib.SetTheory.Cardinal.ClubFilter
import PaperLib.SetTheory.Cardinal.WeakPower
import PaperLib.SetTheory.Club.StationaryFodor.DiagonalInterFodorUlam
import PaperLib.SetTheory.Forcing.ChainCondition
import PaperLib.Topology.Cardinal.EfimovSupport
import PaperLib.Topology.Cardinal.ProductSuslin
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Order.IsNormal
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions

/-!
# Shanin's $\Delta$-System Lemma, Topological Product Chain Conditions, and Cohen Forcing

This module develops the theory of $\Delta$-systems (sunflowers), Shanin's uncountable and
general regular-cardinal $\Delta$-system lemmas, topological chain conditions (`ccc` via
`TopologicalSpace.HasSuslinProperty` and precaliber $\aleph_1$) for arbitrary topological
products and Cohen forcing posets. All results are proved under standard Lean axioms.

## Main declarations

1. **$\Delta$-Systems and Basic API**:
   - `PaperLib.SetTheory.DeltaSystem.IsDeltaSystem` and
     `PaperLib.SetTheory.DeltaSystem.IsDeltaSystemFamily`: pairwise constant-intersection
     families of sets, with `isDeltaSystem_def`, `isDeltaSystem_iff`, `IsDeltaSystem.mono`,
     `IsDeltaSystem.pairwise_disjoint_sdiff`, `IsDeltaSystem.root_subset_of_nontrivial`,
     `isDeltaSystem_image_equiv`, `isDeltaSystem_iff_isSunflowerWithCore`, and concrete
     positive and negative witnesses.
2. **Shanin's $\Delta$-System Lemmas**:
   - `PaperLib.SetTheory.DeltaSystem.shanin_deltaSystem_alephOne` and
     `PaperLib.SetTheory.DeltaSystem.shanin_deltaSystem_finite_uncountable`: every uncountable
     family of finite sets contains an $\aleph_1$-sized $\Delta$-system with finite root.
   - `PaperLib.SetTheory.DeltaSystem.shanin_erdosRado_deltaSystemLemma`: for any regular cardinal
     $\theta$, cardinal $\kappa < \theta$ satisfying
     $\forall \alpha < \theta,\, \alpha^{<\kappa} < \theta$, and family $\mathcal{F}$ of
     cardinality $\ge \theta$ whose members satisfy $\#A < \kappa$, there exist
     $\mathcal{G} \subseteq \mathcal{F}$ and $R$ with $\#\mathcal{G} = \theta$, $\#R < \kappa$,
     and `IsDeltaSystem 𝒢 R`.
   - `PaperLib.SetTheory.DeltaSystem.shanin_erdosRado_deltaSystem_succ`: successor-cardinal
     specialization for $\theta = (\lambda^{<\kappa})^+$ when $\kappa$ is regular, with
     sharpness witness at $\theta = \aleph_1$.
3. **Topological Chain Conditions, Product Spaces, and Cohen Forcing**:
   - `PaperLib.SetTheory.DeltaSystem.HasPrecaliberAlephOne`: precaliber $\aleph_1$ on
     topological spaces, with implications from separability and from precaliber $\aleph_1$
     to canonical `TopologicalSpace.HasSuslinProperty` (`ccc`).
   - `PaperLib.SetTheory.DeltaSystem.hasPrecaliberAlephOne_pi_of_deltaSystem` and
     `PaperLib.SetTheory.DeltaSystem.ccc_arbitraryProduct_of_deltaSystem`: preservation of
     precaliber $\aleph_1$ and `TopologicalSpace.HasSuslinProperty` under arbitrary topological
     products (and compact separable products), plus discrete uncountable counterexamples.
   - `PaperLib.SetTheory.DeltaSystem.cohenForcing_knaster` and
     `PaperLib.SetTheory.DeltaSystem.cohenForcing_ccc`: Knaster property and countable chain
     condition for Cohen forcing `Order.FinPartialFun I J` with countable `J`.
-/

public section

open Cardinal Ordinal Set TopologicalSpace

namespace PaperLib.SetTheory.DeltaSystem

universe u v

/-! ### Section 1: $\Delta$-Systems and Basic API -/

section DeltaSystemAPI

/-- A family `ℱ : Set (Set α)` is a **$\Delta$-system** (sunflower) with root `R : Set α` if any
two distinct members `A, B ∈ ℱ` have intersection `A ∩ B = R`. -/
@[expose]
def IsDeltaSystem {α : Type*} (ℱ : Set (Set α)) (R : Set α) : Prop :=
  ℱ.Pairwise fun A B ↦ A ∩ B = R

/-- Definitional equation for `IsDeltaSystem`. -/
theorem isDeltaSystem_def {α : Type*} (ℱ : Set (Set α)) (R : Set α) :
    IsDeltaSystem ℱ R = (ℱ.Pairwise fun A B ↦ A ∩ B = R) := rfl

/-- Characterization of `IsDeltaSystem` in terms of distinct pairs. -/
@[grind =]
theorem isDeltaSystem_iff {α : Type*} {ℱ : Set (Set α)} {R : Set α} :
    IsDeltaSystem ℱ R ↔ ∀ ⦃A⦄, A ∈ ℱ → ∀ ⦃B⦄, B ∈ ℱ → A ≠ B → A ∩ B = R := Iff.rfl

/-- A family `ℱ : Set (Set α)` is a **$\Delta$-system family** if it is a $\Delta$-system for
some root `R : Set α`. -/
@[expose]
def IsDeltaSystemFamily {α : Type*} (ℱ : Set (Set α)) : Prop :=
  ∃ R, IsDeltaSystem ℱ R

/-- Definitional equation for `IsDeltaSystemFamily`. -/
theorem isDeltaSystemFamily_def {α : Type*} (ℱ : Set (Set α)) :
    IsDeltaSystemFamily ℱ = ∃ R, IsDeltaSystem ℱ R := rfl

/-- Characterization of `IsDeltaSystemFamily` as existence of a root. -/
@[grind =]
theorem isDeltaSystemFamily_iff {α : Type*} {ℱ : Set (Set α)} :
    IsDeltaSystemFamily ℱ ↔ ∃ R, IsDeltaSystem ℱ R := Iff.rfl

/-- Any $\Delta$-system with root `R` is a $\Delta$-system family. -/
theorem IsDeltaSystem.isDeltaSystemFamily {α : Type*} {ℱ : Set (Set α)} {R : Set α}
    (h : IsDeltaSystem ℱ R) : IsDeltaSystemFamily ℱ := ⟨R, h⟩

/-- Every subfamily of a $\Delta$-system with root `R` is a $\Delta$-system with root `R`. -/
theorem IsDeltaSystem.mono {α : Type*} {ℱ 𝒢 : Set (Set α)} {R : Set α}
    (hℱ : IsDeltaSystem ℱ R) (h𝒢 : 𝒢 ⊆ ℱ) : IsDeltaSystem 𝒢 R :=
  Set.Pairwise.mono h𝒢 hℱ

/-- Every subfamily of a $\Delta$-system family is a $\Delta$-system family. -/
theorem IsDeltaSystemFamily.mono {α : Type*} {ℱ 𝒢 : Set (Set α)}
    (hℱ : IsDeltaSystemFamily ℱ) (h𝒢 : 𝒢 ⊆ ℱ) : IsDeltaSystemFamily 𝒢 :=
  let ⟨R, hR⟩ := hℱ
  ⟨R, hR.mono h𝒢⟩

/-- The empty family is a $\Delta$-system with any root `R`. -/
theorem isDeltaSystem_empty {α : Type*} (R : Set α) :
    IsDeltaSystem (∅ : Set (Set α)) R := Set.pairwise_empty _

/-- The empty family is a $\Delta$-system family. -/
theorem isDeltaSystemFamily_empty {α : Type*} :
    IsDeltaSystemFamily (∅ : Set (Set α)) := ⟨∅, isDeltaSystem_empty ∅⟩

/-- Any singleton family `{A}` is a $\Delta$-system with any root `R`. -/
theorem isDeltaSystem_singleton {α : Type*} (A R : Set α) :
    IsDeltaSystem ({A} : Set (Set α)) R := Set.pairwise_singleton _ _

/-- Any singleton family `{A}` is a $\Delta$-system family. -/
theorem isDeltaSystemFamily_singleton {α : Type*} (A : Set α) :
    IsDeltaSystemFamily ({A} : Set (Set α)) := ⟨A, isDeltaSystem_singleton A A⟩

/-- Any subsingleton family is a $\Delta$-system with any root `R`. -/
theorem IsDeltaSystem.subsingleton {α : Type*} {ℱ : Set (Set α)}
    (hℱ : ℱ.Subsingleton) (R : Set α) : IsDeltaSystem ℱ R := hℱ.pairwise _

/-- Removing the root `R` from every member of a $\Delta$-system produces pairwise disjoint
petals `A \ R`. -/
theorem IsDeltaSystem.pairwise_disjoint_sdiff {α : Type*} {ℱ : Set (Set α)} {R : Set α}
    (hℱ : IsDeltaSystem ℱ R) : ℱ.Pairwise fun A B ↦ Disjoint (A \ R) (B \ R) := by
  intro A hA B hB hAB
  rw [Set.disjoint_iff_inter_eq_empty]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨hxA, hxR⟩, ⟨hxB, _⟩⟩
  have hxAB : x ∈ A ∩ B := ⟨hxA, hxB⟩
  rw [hℱ hA hB hAB] at hxAB
  exact hxR hxAB

/-- When every member of `ℱ` contains `R`, `IsDeltaSystem ℱ R` is equivalent to pairwise
disjointness of the petals `A \ R`. -/
theorem isDeltaSystem_iff_pairwise_disjoint_sdiff {α : Type*} {ℱ : Set (Set α)} {R : Set α}
    (hsub : ∀ A ∈ ℱ, R ⊆ A) :
    IsDeltaSystem ℱ R ↔ ℱ.Pairwise fun A B ↦ Disjoint (A \ R) (B \ R) := by
  refine ⟨IsDeltaSystem.pairwise_disjoint_sdiff, fun hdisj A hA B hB hAB ↦ ?_⟩
  have hinter : (A \ R) ∩ (B \ R) = ∅ :=
    Set.disjoint_iff_inter_eq_empty.mp (hdisj hA hB hAB)
  ext x
  simp only [Set.mem_inter_iff]
  refine ⟨fun ⟨hxA, hxB⟩ ↦ ?_, fun hxR ↦ ⟨hsub A hA hxR, hsub B hB hxR⟩⟩
  by_contra hxR
  have hx : x ∈ (A \ R) ∩ (B \ R) := ⟨⟨hxA, hxR⟩, ⟨hxB, hxR⟩⟩
  rw [hinter] at hx
  exact hx

/-- In any nontrivial $\Delta$-system (containing at least two distinct sets), the root `R` is a
subset of every member of `ℱ`. -/
theorem IsDeltaSystem.root_subset_of_nontrivial {α : Type*} {ℱ : Set (Set α)} {R : Set α}
    (hℱ : IsDeltaSystem ℱ R) (hnt : ℱ.Nontrivial) : ∀ A ∈ ℱ, R ⊆ A := by
  intro A hA
  obtain ⟨B, hB, C, hC, hBC⟩ := hnt
  rcases eq_or_ne A B with rfl | hAB
  · rw [← hℱ hA hC hBC]; exact Set.inter_subset_left
  · rw [← hℱ hA hB hAB]; exact Set.inter_subset_left

/-- The root of a nontrivial $\Delta$-system is unique. -/
theorem IsDeltaSystem.unique_root_of_nontrivial {α : Type*} {ℱ : Set (Set α)} {R₁ R₂ : Set α}
    (hnt : ℱ.Nontrivial) (h₁ : IsDeltaSystem ℱ R₁) (h₂ : IsDeltaSystem ℱ R₂) :
    R₁ = R₂ := by
  obtain ⟨A, hA, B, hB, hAB⟩ := hnt
  rw [← h₁ hA hB hAB, h₂ hA hB hAB]

/-- Transport of `IsDeltaSystem` along an equivalence `e : α ≃ β`. -/
theorem isDeltaSystem_image_equiv {α β : Type*} (e : α ≃ β) {ℱ : Set (Set α)} {R : Set α} :
    IsDeltaSystem ((fun A ↦ (e : α → β) '' A) '' ℱ) ((e : α → β) '' R) ↔ IsDeltaSystem ℱ R := by
  simp only [isDeltaSystem_iff]
  constructor
  · intro h A hA B hB hAB
    have himg : (e : α → β) '' A ≠ (e : α → β) '' B :=
      fun heq ↦ hAB (Set.image_injective.mpr e.injective heq)
    have hcap := h ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩ himg
    rw [← Set.image_inter e.injective] at hcap
    exact Set.image_injective.mpr e.injective hcap
  · rintro h _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ himg
    have hAB : A ≠ B := fun heq ↦ himg (congrArg (fun S ↦ (e : α → β) '' S) heq)
    rw [← Set.image_inter e.injective, h hA hB hAB]

/-- Transport of `IsDeltaSystemFamily` along an equivalence `e : α ≃ β`. -/
theorem isDeltaSystemFamily_image_equiv {α β : Type*} (e : α ≃ β) {ℱ : Set (Set α)} :
    IsDeltaSystemFamily ((fun A ↦ (e : α → β) '' A) '' ℱ) ↔ IsDeltaSystemFamily ℱ := by
  constructor
  · rintro ⟨R', hR'⟩
    refine ⟨(e.symm : β → α) '' R', (isDeltaSystem_image_equiv e).mp ?_⟩
    simpa [Set.image_image] using hR'
  · rintro ⟨R, hR⟩
    exact ⟨(e : α → β) '' R, (isDeltaSystem_image_equiv e).mpr hR⟩

/-- Equivalence between `IsDeltaSystem ℱ R` and `PaperLib.Sunflower.IsSunflowerWithCore R ℱ`. -/
theorem isDeltaSystem_iff_isSunflowerWithCore {α : Type*} {ℱ : Set (Set α)} {R : Set α} :
    IsDeltaSystem ℱ R ↔ PaperLib.Sunflower.IsSunflowerWithCore R ℱ :=
  (PaperLib.Sunflower.isSunflowerWithCore_iff).symm

/-- Concrete infinite $\Delta$-system on `ULift.{u} ℕ` consisting of pairs `{0, n + 1}` with
singleton root `{0}`. -/
def deltaSystemStarFamily : Set (Set (ULift.{u} ℕ)) :=
  Set.range fun n : ℕ ↦ ({ULift.up 0, ULift.up (n + 1)} : Set (ULift.{u} ℕ))

/-- `deltaSystemStarFamily.{u}` is a $\Delta$-system with root `{ULift.up 0}`. -/
theorem isDeltaSystem_deltaSystemStarFamily :
    IsDeltaSystem deltaSystemStarFamily.{u} ({ULift.up 0} : Set (ULift.{u} ℕ)) := by
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hmn
  have hne : m ≠ n := fun h ↦ hmn (by rw [h])
  ext ⟨k⟩
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, ULift.up.injEq]
  omega

/-- Concrete three-element family `{{0, 1}, {0, 2}, {1, 2}}` in `ULift.{u} ℕ` that fails to be
a $\Delta$-system. -/
def nonDeltaSystemTripleFamily : Set (Set (ULift.{u} ℕ)) :=
  {({ULift.up 0, ULift.up 1} : Set (ULift.{u} ℕ)),
    {ULift.up 0, ULift.up 2},
    {ULift.up 1, ULift.up 2}}

/-- `nonDeltaSystemTripleFamily.{u}` is not a $\Delta$-system family for any root. -/
theorem not_isDeltaSystemFamily_nonDeltaSystemTripleFamily :
    ¬ IsDeltaSystemFamily nonDeltaSystemTripleFamily.{u} := by
  rintro ⟨R, hR⟩
  have h01 : ({ULift.up 0, ULift.up 1} : Set (ULift.{u} ℕ)) ∈ nonDeltaSystemTripleFamily.{u} :=
    by simp [nonDeltaSystemTripleFamily]
  have h02 : ({ULift.up 0, ULift.up 2} : Set (ULift.{u} ℕ)) ∈ nonDeltaSystemTripleFamily.{u} :=
    by simp [nonDeltaSystemTripleFamily]
  have h12 : ({ULift.up 1, ULift.up 2} : Set (ULift.{u} ℕ)) ∈ nonDeltaSystemTripleFamily.{u} :=
    by simp [nonDeltaSystemTripleFamily]
  have hne01_02 :
      ({ULift.up 0, ULift.up 1} : Set (ULift.{u} ℕ)) ≠ {ULift.up 0, ULift.up 2} := by
    intro h
    have hmem : (ULift.up 1 : ULift.{u} ℕ) ∈ ({ULift.up 0, ULift.up 2} : Set (ULift.{u} ℕ)) :=
      h ▸ by simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ULift.up.injEq] at hmem
    omega
  have hne01_12 :
      ({ULift.up 0, ULift.up 1} : Set (ULift.{u} ℕ)) ≠ {ULift.up 1, ULift.up 2} := by
    intro h
    have hmem : (ULift.up 0 : ULift.{u} ℕ) ∈ ({ULift.up 1, ULift.up 2} : Set (ULift.{u} ℕ)) :=
      h ▸ by simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ULift.up.injEq] at hmem
    omega
  have hR1 := hR h01 h02 hne01_02
  have hR2 := hR h01 h12 hne01_12
  have hmem0 : (ULift.up 0 : ULift.{u} ℕ) ∈ R := by rw [← hR1]; simp
  rw [← hR2] at hmem0
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, ULift.up.injEq] at hmem0
  omega

/-- Joint non-vacuity and sharpness witness for `IsDeltaSystem` and `IsDeltaSystemFamily`. -/
theorem exists_nontrivial_deltaSystem_and_nonDeltaSystem :
    ∃ (ℱ 𝒢 : Set (Set (ULift.{u} ℕ))) (R : Set (ULift.{u} ℕ)),
      ℱ.Infinite ∧ IsDeltaSystem ℱ R ∧ 𝒢.Finite ∧ ¬ IsDeltaSystemFamily 𝒢 := by
  refine ⟨deltaSystemStarFamily.{u}, nonDeltaSystemTripleFamily.{u}, {ULift.up 0},
    ?_, isDeltaSystem_deltaSystemStarFamily, ?_, not_isDeltaSystemFamily_nonDeltaSystemTripleFamily⟩
  · refine Set.infinite_range_of_injective fun m n hmn ↦ ?_
    have hm : (ULift.up (m + 1) : ULift.{u} ℕ) ∈
        ({ULift.up 0, ULift.up (n + 1)} : Set (ULift.{u} ℕ)) := hmn ▸ by simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ULift.up.injEq] at hm
    omega
  · simp [nonDeltaSystemTripleFamily]

end DeltaSystemAPI

/-! ### Section 2: Shanin's $\Delta$-System Lemmas -/

section ShaninDeltaSystem

private lemma exists_le_of_le_sum {θ : Cardinal.{u}} (hθ : θ.IsRegular)
    {ι : Type u} (hι : #ι < θ) {f : ι → Cardinal.{u}} (hsum : θ ≤ Cardinal.sum f) :
    ∃ i : ι, θ ≤ f i := by
  by_contra! hlt
  have hι' : Cardinal.lift.{u, u} #ι < θ := by simpa using hι
  exact hsum.not_gt (Cardinal.sum_lt_lift_of_isRegular hθ hι' hlt)

private lemma card_subsets_lt_of_lt {X : Type u} {θ κ : Cardinal.{u}}
    (hθ : θ.IsRegular) (hpow : ∀ α < θ, α ^< κ < θ) {U : Set X} (hU : #U < θ) :
    #{S : Set X | S ⊆ U ∧ #S < κ} < θ := by
  let ψ : {S : Set X | S ⊆ U ∧ #S < κ} → {T : Set U | #T < κ} := fun S ↦
    ⟨Subtype.val ⁻¹' S.1, by
      have heq : #(Subtype.val ⁻¹' S.1 : Set U) = #S.1 :=
        Cardinal.eq.mpr ⟨⟨fun x ↦ ⟨x.1.1, x.2⟩,
          fun x ↦ ⟨⟨x.1, S.2.1 x.2⟩, x.2⟩, fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩⟩
      exact heq.trans_lt S.2.2⟩
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨S₁, hS₁sub, _⟩ ⟨S₂, hS₂sub, _⟩ h12
    ext x
    have h12' : (Subtype.val ⁻¹' S₁ : Set U) = Subtype.val ⁻¹' S₂ := Subtype.ext_iff.mp h12
    constructor
    · intro hx
      have hmem : (⟨x, hS₁sub hx⟩ : U) ∈ (Subtype.val ⁻¹' S₁ : Set U) := hx
      rw [h12'] at hmem
      exact hmem
    · intro hx
      have hmem : (⟨x, hS₂sub hx⟩ : U) ∈ (Subtype.val ⁻¹' S₂ : Set U) := hx
      rw [← h12'] at hmem
      exact hmem
  refine (Cardinal.mk_le_of_injective hψ_inj).trans_lt ?_
  by_cases hU_inf : ℵ₀ ≤ #U
  · exact (Cardinal.mk_setOf_card_lt_le hU_inf κ).trans_lt (hpow #U hU)
  · have : Finite U := Cardinal.lt_aleph0_iff_finite.mp (not_le.mp hU_inf)
    have : Finite {T : Set U | #T < κ} := Subtype.finite
    exact (Cardinal.lt_aleph0_of_finite _).trans_le hθ.aleph0_le

/-- **Shanin's $\Delta$-System Lemma (Uncountable Finite-Set Case)**: every uncountable family
`ℱ` of finite subsets of `X : Type u` contains a subfamily `𝒢 ⊆ ℱ` of exact cardinality `ℵ₁`
forming a $\Delta$-system with a finite root `R`. -/
theorem shanin_deltaSystem_alephOne {X : Type u} {ℱ : Set (Set X)}
    (hℱ : ¬ ℱ.Countable) (hfin : ∀ A ∈ ℱ, A.Finite) :
    ∃ 𝒢 ⊆ ℱ, ∃ R : Set X, #𝒢 = Cardinal.aleph 1 ∧ R.Finite ∧ IsDeltaSystem 𝒢 R := by
  obtain ⟨R, 𝒢, hRfin, h𝒢sub, h𝒢mk, -, hsun⟩ :=
    Set.exists_mk_eq_aleph_one_isSunflowerWithCore_of_finite hℱ hfin
  exact ⟨𝒢, h𝒢sub, R, h𝒢mk, hRfin, isDeltaSystem_iff_isSunflowerWithCore.mpr hsun⟩

/-- Uncountable version of Shanin's $\Delta$-system lemma for families of finite sets. -/
theorem shanin_deltaSystem_finite_uncountable {X : Type u} {ℱ : Set (Set X)}
    (hℱ : ¬ ℱ.Countable) (hfin : ∀ A ∈ ℱ, A.Finite) :
    ∃ 𝒢 ⊆ ℱ, ∃ R : Set X, ¬ 𝒢.Countable ∧ R.Finite ∧ IsDeltaSystem 𝒢 R := by
  obtain ⟨𝒢, h𝒢sub, R, h𝒢mk, hRfin, hΔ⟩ := shanin_deltaSystem_alephOne hℱ hfin
  refine ⟨𝒢, h𝒢sub, R, fun hcnt ↦ ?_, hRfin, hΔ⟩
  have hle : #𝒢 ≤ ℵ₀ := hcnt.le_aleph0
  rw [h𝒢mk] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_aleph_one

private lemma exists_pairwise_disjoint_of_card_lt_set {X : Type u} {θ : Cardinal.{u}}
    (hθ : θ.IsRegular) {ℱ : Set (Set X)} (hℱ : θ ≤ #ℱ) (hfin : ∀ A ∈ ℱ, A.Finite)
    (hne : ∀ A ∈ ℱ, A.Nonempty) (hpt : ∀ x : X, #{A ∈ ℱ | x ∈ A} < θ) :
    ∃ 𝒢 ⊆ ℱ, θ ≤ #𝒢 ∧ 𝒢.Pairwise Disjoint := by
  let P : Set (Set (Set X)) := {𝒢 | 𝒢 ⊆ ℱ ∧ 𝒢.Pairwise Disjoint}
  have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → ∃ ub ∈ P, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun s hs ↦ (hc hs).1, ?_⟩,
      fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    rintro A ⟨s₁, hs₁, hA⟩ B ⟨s₂, hs₂, hB⟩ hAB
    rcases hch.total hs₁ hs₂ with hle | hle
    · exact (hc hs₂).2 (hle hA) hB hAB
    · exact (hc hs₁).2 hA (hle hB) hAB
  obtain ⟨𝒢, h𝒢max⟩ := zorn_subset P hchain
  obtain ⟨h𝒢sub, h𝒢disj⟩ := h𝒢max.prop
  refine ⟨𝒢, h𝒢sub, ?_, h𝒢disj⟩
  by_contra! h𝒢lt
  let T : Set X → Set (Set X) := fun B ↦ {A ∈ ℱ | ¬ Disjoint A B}
  have hT_lt : ∀ B : ↥𝒢, #(T B.1) < θ := by
    rintro ⟨B, hB⟩
    have hcov : T B ⊆ ⋃ x ∈ B, {A ∈ ℱ | x ∈ A} := by
      rintro A ⟨hAℱ, hnd⟩
      obtain ⟨x, hxA, hxB⟩ := Set.not_disjoint_iff.mp hnd
      exact Set.mem_biUnion hxB ⟨hAℱ, hxA⟩
    have hfin_lt : ∀ S : Set X, S.Finite → #(⋃ x ∈ S, {A ∈ ℱ | x ∈ A}) < θ := by
      intro S hS
      induction S, hS using Set.Finite.induction_on with
      | empty => simpa using hθ.pos
      | @insert x S _ _ ih =>
        have heq : (⋃ y ∈ insert x S, {A ∈ ℱ | y ∈ A}) =
            {A ∈ ℱ | x ∈ A} ∪ ⋃ y ∈ S, {A ∈ ℱ | y ∈ A} := by ext A; simp
        rw [heq]
        exact (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hθ.aleph0_le (hpt x) ih)
    exact (Cardinal.mk_le_mk_of_subset hcov).trans_lt (hfin_lt B (hfin B (h𝒢sub hB)))
  have hℱcov : ℱ ⊆ ⋃ B : ↥𝒢, T B.1 := by
    intro A hAℱ
    by_cases hA𝒢 : A ∈ 𝒢
    · refine Set.mem_iUnion.mpr ⟨⟨A, hA𝒢⟩, hAℱ, fun hd ↦ ?_⟩
      obtain ⟨x, hx⟩ := hne A hAℱ
      exact (Set.disjoint_left.mp hd hx) hx
    · have hnotP : insert A 𝒢 ∉ P := fun hins ↦
        hA𝒢 (h𝒢max.le_of_ge hins (Set.subset_insert A 𝒢) (Set.mem_insert A 𝒢))
      have hnot_pw : ¬ (insert A 𝒢).Pairwise Disjoint :=
        fun hpw ↦ hnotP ⟨Set.insert_subset hAℱ h𝒢sub, hpw⟩
      rw [Set.pairwise_insert] at hnot_pw
      push Not at hnot_pw
      obtain ⟨B, hB𝒢, -, hnd⟩ := hnot_pw h𝒢disj
      exact Set.mem_iUnion.mpr ⟨⟨B, hB𝒢⟩, hAℱ, fun hd ↦ hnd hd hd.symm⟩
  exact not_lt_of_ge (hℱ.trans (Cardinal.mk_le_mk_of_subset hℱcov))
    ((Cardinal.card_iUnion_lt_iff_forall_of_isRegular hθ h𝒢lt).mpr hT_lt)

private lemma exists_deltaSystem_of_card_eq_nat {X : Type u} {θ : Cardinal.{u}}
    (hθ : θ.IsRegular) :
    ∀ (n : ℕ) {ℱ : Set (Set X)}, θ ≤ #ℱ → (∀ A ∈ ℱ, #A = (n : Cardinal.{u})) →
      ∃ 𝒢 ⊆ ℱ, ∃ R : Set X, θ ≤ #𝒢 ∧ R.Finite ∧ IsDeltaSystem 𝒢 R
  | 0, ℱ, hℱ, hcard => by
    refine ⟨ℱ, Subset.rfl, ∅, hℱ, Set.finite_empty, fun A hA B _ _ ↦ ?_⟩
    have hA0 : A = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      have hne : Nonempty ↥A := ⟨⟨x, hx⟩⟩
      exact absurd (Cardinal.mk_ne_zero_iff.mpr hne) (by simpa using hcard A hA)
    change A ∩ B = ∅
    rw [hA0, Set.empty_inter]
  | n + 1, ℱ, hℱ, hcard => by
    classical
    have hfin : ∀ A ∈ ℱ, A.Finite := fun A hA ↦
      Cardinal.lt_aleph0_iff_finite.mp ((hcard A hA).symm ▸ Cardinal.natCast_lt_aleph0)
    by_cases hpt : ∀ x : X, #{A ∈ ℱ | x ∈ A} < θ
    · have hne : ∀ A ∈ ℱ, A.Nonempty := fun A hA ↦ nonempty_coe_sort.mp
        (Cardinal.mk_ne_zero_iff.mp
          (by rw [hcard A hA]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
      obtain ⟨𝒢, h𝒢sub, h𝒢θ, h𝒢disj⟩ :=
        exists_pairwise_disjoint_of_card_lt_set hθ hℱ hfin hne hpt
      exact ⟨𝒢, h𝒢sub, ∅, h𝒢θ, Set.finite_empty, fun A hA B hB hAB ↦
        Set.disjoint_iff_inter_eq_empty.mp (h𝒢disj hA hB hAB)⟩
    · push Not at hpt
      obtain ⟨x, hx⟩ := hpt
      let 𝒮 : Set (Set X) := {A ∈ ℱ | x ∈ A}
      let f : 𝒮 → Set X := fun A ↦ A.1 \ {x}
      have hf_inj : Function.Injective f := by
        rintro ⟨A, hAℱ, hxA⟩ ⟨B, hBℱ, hxB⟩ hab
        have heq : insert x (A \ {x}) = insert x (B \ {x}) := congrArg (insert x) hab
        rw [Set.insert_sdiff_self_of_mem hxA, Set.insert_sdiff_self_of_mem hxB] at heq
        exact Subtype.ext heq
      let ℱ' : Set (Set X) := Set.range f
      have hℱ'θ : θ ≤ #ℱ' := hx.trans_eq (Cardinal.mk_range_eq f hf_inj).symm
      have hcard' : ∀ B ∈ ℱ', #B = (n : Cardinal.{u}) := by
        rintro _ ⟨⟨A, hAℱ, hxA⟩, rfl⟩
        have hfinA : A.Finite := hfin A hAℱ
        have hfinD : (A \ {x}).Finite := hfinA.sdiff
        have hcardA : hfinA.toFinset.card = n + 1 := by
          have h1 : (hfinA.toFinset.card : Cardinal.{u}) = ((n + 1 : ℕ) : Cardinal.{u}) := by
            rw [← Cardinal.mk_coe_finset, ← hcard A hAℱ]
            exact Cardinal.mk_congr ⟨fun y ↦ ⟨y.1, hfinA.mem_toFinset.mp y.2⟩,
              fun y ↦ ⟨y.1, hfinA.mem_toFinset.mpr y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
          exact Nat.cast_injective h1
        have hcardD : hfinD.toFinset.card = n := by
          have hEq : hfinD.toFinset = hfinA.toFinset.erase x := by
            ext y; simp [hfinD.mem_toFinset, hfinA.mem_toFinset, and_comm]
          rw [hEq, Finset.card_erase_of_mem (hfinA.mem_toFinset.mpr hxA), hcardA]; simp
        change #((A \ {x} : Set X)) = (n : Cardinal.{u})
        rw [← hcardD, ← Cardinal.mk_coe_finset]
        exact Cardinal.mk_congr ⟨fun y ↦ ⟨y.1, hfinD.mem_toFinset.mpr y.2⟩,
          fun y ↦ ⟨y.1, hfinD.mem_toFinset.mp y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      obtain ⟨𝒢', h𝒢'sub, R', h𝒢'θ, hR'fin, h𝒢'Δ⟩ :=
        exists_deltaSystem_of_card_eq_nat hθ n hℱ'θ hcard'
      let 𝒢 : Set (Set X) := {A ∈ ℱ | x ∈ A ∧ A \ {x} ∈ 𝒢'}
      have h𝒢θ : θ ≤ #𝒢 := by
        refine h𝒢'θ.trans ?_
        have himg : 𝒢' ⊆ (fun A ↦ A \ {x}) '' 𝒢 := by
          intro B hB
          obtain ⟨⟨A, hAℱ, hxA⟩, rfl⟩ := h𝒢'sub hB
          exact ⟨A, ⟨hAℱ, hxA, hB⟩, rfl⟩
        exact (Cardinal.mk_le_mk_of_subset himg).trans Cardinal.mk_image_le
      refine ⟨𝒢, fun _ h ↦ h.1, insert x R', h𝒢θ, hR'fin.insert x, fun A hA B hB hAB ↦ ?_⟩
      have hAB' : A \ {x} ≠ B \ {x} := fun heq ↦ by
        apply hAB
        have := congrArg (insert x) heq
        rwa [Set.insert_sdiff_self_of_mem hA.2.1, Set.insert_sdiff_self_of_mem hB.2.1] at this
      have hinter : (A \ {x}) ∩ (B \ {x}) = R' := h𝒢'Δ hA.2.2 hB.2.2 hAB'
      ext y
      simp only [Set.mem_inter_iff, Set.mem_insert_iff]
      by_cases hyx : y = x
      · subst hyx; simp [hA.2.1, hB.2.1]
      · have hyR : y ∈ R' ↔ y ∈ (A \ {x}) ∩ (B \ {x}) := by rw [hinter]
        simp [hyR, hyx]

private lemma isRegularCardinalOrder_ord_toType {θ : Cardinal.{u}} (hθ : θ.IsRegular) :
    IsRegularCardinalOrder θ.ord.ToType :=
  ⟨by rw [Ordinal.type_toType, ← Ordinal.cof_type θ.ord.ToType, Ordinal.type_toType, hθ.cof_ord]⟩

private lemma cof_ord_toType_eq {θ : Cardinal.{u}} (hθ : θ.IsRegular) :
    Order.cof θ.ord.ToType = θ := by
  have := isRegularCardinalOrder_ord_toType hθ
  rw [Order.cof_eq_cardinalMk, Cardinal.mk_ord_toType]

private lemma cof_Iio_ord_toType_ge {θ ν : Cardinal.{u}} (hθ : θ.IsRegular)
    (hν_reg : ν.IsRegular) (hνθ : ν < θ) {C : Set θ.ord.ToType} (hC : IsClub C) :
    ∃ ξ ∈ C, ν ≤ Order.cof (Set.Iio ξ) := by
  have := isRegularCardinalOrder_ord_toType hθ
  let f : θ.ord.ToType → θ.ord.ToType := Subtype.val ∘ Order.enum C hC.isCofinal
  have hf : Order.IsNormal f := IsClub.isNormal_enum hC
  let e : θ.ord.ToType ≃o Set.Iio θ.ord := (Ordinal.ToType.mk (o := θ.ord)).symm
  have hν_ord : ν.ord < θ.ord := Cardinal.ord_lt_ord.mpr hνθ
  let δ₀ : θ.ord.ToType := e.symm ⟨ν.ord, hν_ord⟩
  refine ⟨f δ₀, (Order.enum C hC.isCofinal δ₀).2, ?_⟩
  have heδ₀ : (e δ₀).1 = ν.ord := by simp [δ₀]
  have hδ₀_lim : Order.IsLimitElement δ₀ := by
    rw [Order.isLimitElement_iff]
    refine ⟨⟨e.symm ⟨0, Cardinal.ord_pos.mpr hθ.pos⟩, ?_⟩, fun x hx ↦ ?_⟩
    · rw [← e.lt_iff_lt, Subtype.mk_lt_mk]
      simpa [heδ₀] using Cardinal.ord_pos.mpr hν_reg.pos
    · have hx_lt : (e x).1 < ν.ord := heδ₀ ▸ (Subtype.mk_lt_mk.mp (e.strictMono hx))
      have hx_card : (e x).1.card < ν := Cardinal.lt_ord.mp hx_lt
      have hsucc_card : ((e x).1 + 1).card < ν := by
        calc ((e x).1 + 1).card = (e x).1.card + 1 := by simp
          _ < ν := Cardinal.add_lt_of_lt hν_reg.aleph0_le hx_card
            (Cardinal.one_lt_aleph0.trans_le hν_reg.aleph0_le)
      have hsucc_lt : (e x).1 + 1 < ν.ord := Cardinal.lt_ord.mpr hsucc_card
      refine ⟨e.symm ⟨(e x).1 + 1, hsucc_lt.trans hν_ord⟩, ?_, ?_⟩
      · rw [← e.lt_iff_lt, Subtype.mk_lt_mk]; simp
      · rw [← e.lt_iff_lt, Subtype.mk_lt_mk, e.apply_symm_apply, heδ₀]; exact hsucc_lt
  have hLUB : IsLUB (f '' Set.Iio δ₀) (f δ₀) :=
    hf.isLUB_image_Iio_of_isSuccLimit (Order.isLimitElement_iff_isSuccLimit.mp hδ₀_lim)
  let eν : Set.Iio δ₀ ≃o ν.ord.ToType :=
    { toFun := fun η ↦ (Ordinal.ToType.mk (o := ν.ord))
        ⟨(e η.1).1, heδ₀ ▸ Subtype.mk_lt_mk.mp (e.strictMono η.2)⟩
      invFun := fun ξ ↦ ⟨e.symm ⟨((Ordinal.ToType.mk (o := ν.ord)).symm ξ).1,
        (Set.mem_Iio.mp ((Ordinal.ToType.mk (o := ν.ord)).symm ξ).2).trans hν_ord⟩, by
        change e.symm _ < δ₀
        rw [← e.lt_iff_lt, Subtype.mk_lt_mk, e.apply_symm_apply, heδ₀]
        exact Set.mem_Iio.mp ((Ordinal.ToType.mk (o := ν.ord)).symm ξ).2⟩
      left_inv := fun η ↦ by ext; simp
      right_inv := fun ξ ↦ by simp
      map_rel_iff' := fun {a b} ↦ by
        change (Ordinal.ToType.mk (o := ν.ord)) _ ≤ (Ordinal.ToType.mk (o := ν.ord)) _ ↔ a ≤ b
        rw [OrderIso.le_iff_le]
        exact e.le_iff_le }
  have hcof_δ₀ : Order.cof (Set.Iio δ₀) = ν := by
    rw [OrderIso.cof_congr eν, cof_ord_toType_eq hν_reg]
  rw [Order.le_cof_iff]
  intro T hT
  by_contra! hT_lt
  have hη_ex : ∀ z : ↥T, ∃ η : Set.Iio δ₀, z.1.1 < f η.1 := by
    intro z
    by_contra! hub
    have hub' : z.1.1 ∈ upperBounds (f '' Set.Iio δ₀) := by
      rintro _ ⟨η, hη, rfl⟩; exact hub ⟨η, hη⟩
    exact not_lt_of_ge (hLUB.2 hub') z.1.2
  let η_fn : ↥T → Set.Iio δ₀ := fun z ↦ (hη_ex z).choose
  have hrange_lt : #(Set.range η_fn) < Order.cof (Set.Iio δ₀) :=
    hcof_δ₀ ▸ Cardinal.mk_range_le.trans_lt hT_lt
  have hnot_cof : ¬ IsCofinal (Set.range η_fn) := fun hcof ↦
    hrange_lt.not_ge (Order.cof_le hcof)
  simp only [IsCofinal, not_forall, not_exists] at hnot_cof
  obtain ⟨η₀, hη₀⟩ := hnot_cof
  obtain ⟨z, hzT, hz_ge⟩ := hT ⟨f η₀.1, hf.strictMono η₀.2⟩
  have hlt_z : z.1 < f (η_fn ⟨z, hzT⟩).1 := (hη_ex ⟨z, hzT⟩).choose_spec
  have hlt_η : f (η_fn ⟨z, hzT⟩).1 < f η₀.1 :=
    hf.strictMono (lt_of_not_ge fun hle ↦ hη₀ (η_fn ⟨z, hzT⟩) ⟨⟨⟨z, hzT⟩, rfl⟩, hle⟩)
  exact (hlt_z.trans hlt_η).not_ge hz_ge

private lemma exists_deltaSystem_of_card_eq_inf_ord {θ κ μ : Cardinal.{u}}
    (hθ : θ.IsRegular) (hκ : κ < θ) (hpow : ∀ α < θ, α ^< κ < θ)
    (hμ_inf : ℵ₀ ≤ μ) (hμκ : μ < κ) {ℱ : Set (Set θ.ord.ToType)}
    (hℱ : #ℱ = θ) (hcard : ∀ S ∈ ℱ, #S = μ) :
    ∃ 𝒢 ⊆ ℱ, ∃ R : Set θ.ord.ToType, θ ≤ #𝒢 ∧ #R < κ ∧ IsDeltaSystem 𝒢 R := by
  have := isRegularCardinalOrder_ord_toType hθ
  have hcof_ne : Order.cof θ.ord.ToType ≠ ℵ₀ := by
    rw [cof_ord_toType_eq hθ]
    exact (hμ_inf.trans_lt (hμκ.trans hκ)).ne'
  have hbounded_lt : ∀ ξ : θ.ord.ToType, #{S ∈ ℱ | S ⊆ Set.Iio ξ} < θ := by
    intro ξ
    have hξ_lt : #(Set.Iio ξ) < θ :=
      (Cardinal.mk_Iio_lt_of_isRegularCardinalOrder ξ).trans_eq (Cardinal.mk_ord_toType θ)
    let fS : {S ∈ ℱ | S ⊆ Set.Iio ξ} → {S : Set θ.ord.ToType | S ⊆ Set.Iio ξ ∧ #S < κ} :=
      fun S ↦ ⟨S.1, S.2.2, (hcard S.1 S.2.1).symm ▸ hμκ⟩
    refine (Cardinal.mk_le_of_injective (f := fS)
      fun _ _ h ↦ Subtype.ext (congrArg
        (Subtype.val : {S : Set θ.ord.ToType | S ⊆ Set.Iio ξ ∧ #S < κ} → Set θ.ord.ToType)
        h)).trans_lt ?_
    exact card_subsets_lt_of_lt hθ hpow hξ_lt
  have hstep : ∀ (ξ : θ.ord.ToType) (prev : ∀ η < ξ, Set θ.ord.ToType),
      ∃ S ∈ ℱ, (∀ η (hη : η < ξ), S ≠ prev η hη) ∧ ¬ (S ⊆ Set.Iio ξ) := by
    intro ξ prev
    let used : Set (Set θ.ord.ToType) := Set.range fun η : Set.Iio ξ ↦ prev η.1 η.2
    let bounded : Set (Set θ.ord.ToType) := {S ∈ ℱ | S ⊆ Set.Iio ξ}
    have hused_lt : #used < θ :=
      Cardinal.mk_range_le.trans_lt
        ((Cardinal.mk_Iio_lt_of_isRegularCardinalOrder ξ).trans_eq (Cardinal.mk_ord_toType θ))
    have hunion_lt : #((used ∪ bounded : Set (Set θ.ord.ToType))) < θ :=
      (Cardinal.mk_union_le _ _).trans_lt
        (Cardinal.add_lt_of_lt hθ.aleph0_le hused_lt (hbounded_lt ξ))
    have hnot_sub : ¬ (ℱ ⊆ used ∪ bounded) := fun hsub ↦
      hunion_lt.not_ge (hℱ.symm.le.trans (Cardinal.mk_le_mk_of_subset hsub))
    rw [Set.not_subset] at hnot_sub
    obtain ⟨S, hSℱ, hSnot⟩ := hnot_sub
    simp only [used, bounded, Set.mem_union, Set.mem_range, Set.mem_sep_iff, not_or,
      not_exists, not_and] at hSnot
    exact ⟨S, hSℱ, fun η hη hEq ↦ hSnot.1 ⟨η, hη⟩ hEq.symm, hSnot.2 hSℱ⟩
  let B : θ.ord.ToType → Set θ.ord.ToType :=
    wellFounded_lt.fix fun ξ prev ↦ (hstep ξ prev).choose
  have hB_mem : ∀ ξ, B ξ ∈ ℱ := fun ξ ↦ by
    dsimp only [B]; rw [wellFounded_lt.fix_eq]; exact (hstep ξ _).choose_spec.1
  have hB_inj : Function.Injective B := by
    intro η ξ hEq
    rcases lt_trichotomy η ξ with hlt | rfl | hgt
    · have hfix : B ξ = (hstep ξ (fun a _ ↦ B a)).choose := wellFounded_lt.fix_eq _ ξ
      exact absurd (hfix ▸ hEq.symm) ((hstep ξ (fun a _ ↦ B a)).choose_spec.2.1 η hlt)
    · rfl
    · have hfix : B η = (hstep η (fun a _ ↦ B a)).choose := wellFounded_lt.fix_eq _ η
      exact absurd (hfix ▸ hEq) ((hstep η (fun a _ ↦ B a)).choose_spec.2.1 ξ hgt)
  let ν := Order.succ μ
  have hν_reg : ν.IsRegular := Cardinal.isRegular_succ hμ_inf
  have hνθ : ν < θ := (Order.succ_le_of_lt hμκ).trans_lt hκ
  let S : Set θ.ord.ToType := {ξ : θ.ord.ToType | ν ≤ Order.cof (Set.Iio ξ)}
  have hS_stat : LogicSetTheory.ClubRealizability.IsStationarySet S := by
    rw [LogicSetTheory.ClubRealizability.isStationarySet_iff]
    intro C hC
    obtain ⟨ξ, hξC, hξcof⟩ := cof_Iio_ord_toType_ge hθ hν_reg hνθ hC
    exact ⟨ξ, hξcof, hξC⟩
  have hB_reg : ∀ ξ ∈ S, ∃ y : θ.ord.ToType, y < ξ ∧ B ξ ∩ Set.Iio ξ ⊆ Set.Iio y := by
    intro ξ hξ
    have hlt_cof :
        #(Subtype.val ⁻¹' (B ξ ∩ (Set.Iio ξ : Set θ.ord.ToType)) : Set (Set.Iio ξ)) <
          Order.cof (Set.Iio ξ) := by
      have heq : #(Subtype.val ⁻¹' (B ξ ∩ (Set.Iio ξ : Set θ.ord.ToType)) : Set (Set.Iio ξ)) =
          #((B ξ ∩ Set.Iio ξ : Set θ.ord.ToType)) :=
        Cardinal.eq.mpr ⟨⟨fun z ↦ ⟨z.1.1, z.2⟩,
          fun z ↦ ⟨⟨z.1, z.2.2⟩, z.2⟩, fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩⟩
      rw [heq]
      exact ((Cardinal.mk_le_mk_of_subset Set.inter_subset_left).trans_lt
        ((hcard (B ξ) (hB_mem ξ)).symm ▸ Order.lt_succ μ)).trans_le hξ
    have hnot_cof :
        ¬ IsCofinal (Subtype.val ⁻¹' (B ξ ∩ (Set.Iio ξ : Set θ.ord.ToType)) : Set (Set.Iio ξ)) :=
      fun hcof ↦ hlt_cof.not_ge (Order.cof_le hcof)
    simp only [IsCofinal, not_forall, not_exists] at hnot_cof
    obtain ⟨⟨y, hyξ⟩, hy⟩ := hnot_cof
    refine ⟨y, hyξ, fun z ⟨hzB, hzξ⟩ ↦ Set.mem_Iio.mpr (lt_of_not_ge fun hle ↦ ?_)⟩
    have hzmem : (⟨z, hzξ⟩ : Set.Iio ξ) ∈
        (Subtype.val ⁻¹' (B ξ ∩ (Set.Iio ξ : Set θ.ord.ToType)) : Set (Set.Iio ξ)) := ⟨hzB, hzξ⟩
    exact hy ⟨z, hzξ⟩ ⟨hzmem, hle⟩
  classical
  let g : θ.ord.ToType → θ.ord.ToType := fun ξ ↦
    if hξ : ξ ∈ S then (hB_reg ξ hξ).choose else ξ
  have hg_reg : Set.IsRegressiveOn g S := fun ξ hξ ↦ by
    dsimp only [g]; split_ifs; exact (hB_reg ξ hξ).choose_spec.1
  obtain ⟨γ, hS₁_stat⟩ :=
    LogicSetTheory.ClubRealizability.fodor_pressingDown_constant_stationary hcof_ne hS_stat hg_reg
  let S₁ := S ∩ g ⁻¹' {γ}
  have hS₁_sub : ∀ ξ ∈ S₁, γ < ξ ∧ B ξ ∩ Set.Iio ξ ⊆ Set.Iio γ := by
    rintro ξ ⟨hξS, hξγ⟩
    have hξγ' : (if hξ : ξ ∈ S then (hB_reg ξ hξ).choose else ξ) = γ := hξγ
    split_ifs at hξγ'
    have hspec := (hB_reg ξ hξS).choose_spec
    rwa [hξγ'] at hspec
  let RootType := {T : Set θ.ord.ToType // T ⊆ Set.Iio γ ∧ #T < κ}
  have hRoot_lt : #RootType < θ := by
    have hαγ : #(Set.Iio γ) < θ :=
      (Cardinal.mk_Iio_lt_of_isRegularCardinalOrder γ).trans_eq (Cardinal.mk_ord_toType θ)
    exact card_subsets_lt_of_lt hθ hpow hαγ
  let rootMap : θ.ord.ToType → RootType := fun ξ ↦
    ⟨B ξ ∩ Set.Iio γ, Set.inter_subset_right,
      (Cardinal.mk_le_mk_of_subset Set.inter_subset_left).trans_lt
        ((hcard (B ξ) (hB_mem ξ)).symm ▸ hμκ)⟩
  have hRoot_lt_cof : #RootType < Order.cof θ.ord.ToType := by rwa [cof_ord_toType_eq hθ]
  obtain ⟨R₀, hS₂_stat⟩ :=
    LogicSetTheory.ClubRealizability.exists_isStationarySet_preimage_of_card_lt_cof
      hcof_ne hRoot_lt_cof hS₁_stat rootMap
  let S₂ := S₁ ∩ rootMap ⁻¹' {R₀}
  have hS₂_inter : ∀ ξ ∈ S₂, B ξ ∩ Set.Iio ξ = R₀.1 := by
    rintro ξ ⟨hξS₁, hξR₀⟩
    obtain ⟨hγξ, hsubγ⟩ := hS₁_sub ξ hξS₁
    have hreq : B ξ ∩ Set.Iio γ = R₀.1 := Subtype.ext_iff.mp hξR₀
    rw [← hreq]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_Iio]
    exact ⟨fun ⟨hzB, hzξ⟩ ↦ ⟨hzB, hsubγ ⟨hzB, hzξ⟩⟩, fun ⟨hzB, hzγ⟩ ↦ ⟨hzB, hzγ.trans hγξ⟩⟩
  have hS₂_cof : IsCofinal S₂ :=
    LogicSetTheory.ClubRealizability.IsStationarySet.isCofinal hS₂_stat
  have hthin : ∀ (η : θ.ord.ToType) (prev : ∀ ζ < η, ↥S₂),
      ∃ ξ : ↥S₂, ∀ ζ (hζ : ζ < η), (prev ζ hζ).1 < ξ.1 ∧ B (prev ζ hζ).1 ⊆ Set.Iio ξ.1 := by
    intro η prev
    let U : Set θ.ord.ToType :=
      (⋃ ζ : Set.Iio η, B (prev ζ.1 ζ.2).1) ∪ Set.range (fun ζ : Set.Iio η ↦ (prev ζ.1 ζ.2).1)
    have hη_lt : #(Set.Iio η) < θ :=
      (Cardinal.mk_Iio_lt_of_isRegularCardinalOrder η).trans_eq (Cardinal.mk_ord_toType θ)
    have hU₁_lt : #(⋃ ζ : Set.Iio η, B (prev ζ.1 ζ.2).1) < θ :=
      (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hθ hη_lt).mpr fun ζ ↦
        (hcard _ (hB_mem _)).symm ▸ (hμκ.trans hκ)
    have hU_lt : #U < θ :=
      (Cardinal.mk_union_le _ _).trans_lt
        (Cardinal.add_lt_of_lt hθ.aleph0_le hU₁_lt (Cardinal.mk_range_le.trans_lt hη_lt))
    have hbound : ∃ b : θ.ord.ToType, ∀ z ∈ U, z < b := by
      by_contra! hcof
      have hle : Order.cof θ.ord.ToType ≤ #U := Order.cof_le hcof
      rw [cof_ord_toType_eq hθ] at hle
      exact hU_lt.not_ge hle
    obtain ⟨b, hb⟩ := hbound
    obtain ⟨ξ, hξS₂, hbξ⟩ := hS₂_cof b
    refine ⟨⟨ξ, hξS₂⟩, fun ζ hζ ↦ ⟨?_, fun z hz ↦ ?_⟩⟩
    · exact (hb (prev ζ hζ).1 (Or.inr ⟨⟨ζ, hζ⟩, rfl⟩)).trans_le hbξ
    · exact (hb z (Or.inl (Set.mem_iUnion.mpr ⟨⟨ζ, hζ⟩, hz⟩))).trans_le hbξ
  let φ : θ.ord.ToType → ↥S₂ := wellFounded_lt.fix fun η prev ↦ (hthin η prev).choose
  have hφ_spec : ∀ ζ η : θ.ord.ToType, ζ < η →
      (φ ζ).1 < (φ η).1 ∧ B (φ ζ).1 ⊆ Set.Iio (φ η).1 := by
    intro ζ η hζη
    have hfix : φ η = (hthin η (fun a _ ↦ φ a)).choose := wellFounded_lt.fix_eq _ η
    rw [hfix]
    exact (hthin η (fun a _ ↦ φ a)).choose_spec ζ hζη
  have hφ_strict : StrictMono (fun η ↦ (φ η).1) := fun ζ η hζη ↦ (hφ_spec ζ η hζη).1
  let 𝒢 : Set (Set θ.ord.ToType) := Set.range fun η ↦ B (φ η).1
  refine ⟨𝒢, ?_, R₀.1, ?_, R₀.2.2, ?_⟩
  · rintro _ ⟨η, rfl⟩; exact hB_mem _
  · have hinj : Function.Injective (fun η ↦ B (φ η).1) := hB_inj.comp hφ_strict.injective
    have hmk : #𝒢 = θ :=
      (Cardinal.mk_range_eq (fun η ↦ B (φ η).1) hinj).trans (Cardinal.mk_ord_toType θ)
    exact hmk.ge
  · rintro _ ⟨η₁, rfl⟩ _ ⟨η₂, rfl⟩ hne
    have hη_ne : η₁ ≠ η₂ := fun h ↦ hne (by rw [h])
    have hpair : ∀ a b : θ.ord.ToType, a < b → B (φ a).1 ∩ B (φ b).1 = R₀.1 := by
      intro a b hab
      have hsub_b : B (φ a).1 ⊆ Set.Iio (φ b).1 := (hφ_spec a b hab).2
      have hb_eq : B (φ b).1 ∩ Set.Iio (φ b).1 = R₀.1 := hS₂_inter (φ b).1 (φ b).2
      have hR₀_sub_a : R₀.1 ⊆ B (φ a).1 := (hS₂_inter (φ a).1 (φ a).2) ▸ Set.inter_subset_left
      calc B (φ a).1 ∩ B (φ b).1
          = B (φ a).1 ∩ (B (φ b).1 ∩ Set.Iio (φ b).1) := by
            ext z
            simp only [Set.mem_inter_iff]
            exact ⟨fun ⟨hza, hzb⟩ ↦ ⟨hza, hzb, hsub_b hza⟩, fun ⟨hza, hzb, _⟩ ↦ ⟨hza, hzb⟩⟩
        _ = B (φ a).1 ∩ R₀.1 := by rw [hb_eq]
        _ = R₀.1 := Set.inter_eq_right.mpr hR₀_sub_a
    rcases lt_or_gt_of_ne hη_ne with hlt | hgt
    · exact hpair η₁ η₂ hlt
    · rw [Set.inter_comm]; exact hpair η₂ η₁ hgt

private lemma exists_deltaSystem_of_card_eq_inf {X : Type u} {θ κ μ : Cardinal.{u}}
    (hθ : θ.IsRegular) (hκ : κ < θ) (hpow : ∀ α < θ, α ^< κ < θ)
    (hμ_inf : ℵ₀ ≤ μ) (hμκ : μ < κ) {ℱ : Set (Set X)}
    (hℱ : θ ≤ #ℱ) (hcard : ∀ A ∈ ℱ, #A = μ) :
    ∃ 𝒢 ⊆ ℱ, ∃ R : Set X, θ ≤ #𝒢 ∧ #R < κ ∧ IsDeltaSystem 𝒢 R := by
  obtain ⟨ℱ₀, hℱ₀_sub, hℱ₀_mk⟩ := Cardinal.le_mk_iff_exists_subset.mp hℱ
  have hcard₀ : ∀ A ∈ ℱ₀, #A = μ := fun A hA ↦ hcard A (hℱ₀_sub hA)
  have hU_le : #(⋃₀ ℱ₀) ≤ θ := by
    rw [Set.sUnion_eq_iUnion]
    calc #(⋃ A : ↥ℱ₀, A.1)
        ≤ Cardinal.sum (fun A : ↥ℱ₀ ↦ #A.1) := Cardinal.mk_iUnion_le_sum_mk
      _ = Cardinal.sum (fun _ : ↥ℱ₀ ↦ μ) := by congr 1; ext A; exact hcard₀ A.1 A.2
      _ = #ℱ₀ * μ := Cardinal.sum_const' _ _
      _ = θ * μ := by rw [hℱ₀_mk]
      _ ≤ θ * θ := mul_le_mul' le_rfl (hμκ.trans hκ).le
      _ = θ := Cardinal.mul_eq_self hθ.aleph0_le
  have hU_le' : #(⋃₀ ℱ₀) ≤ #(Set.univ : Set θ.ord.ToType) := by
    simpa [Cardinal.mk_ord_toType] using hU_le
  obtain ⟨s, -, hs_mk⟩ := Cardinal.le_mk_iff_exists_subset.mp hU_le'
  obtain ⟨e⟩ := Cardinal.eq.mp hs_mk.symm
  let ι : ↥(⋃₀ ℱ₀) ↪ θ.ord.ToType := e.toEmbedding.trans (Function.Embedding.subtype _)
  let embedSet : Set X → Set θ.ord.ToType :=
    fun A ↦ {ξ | ∃ x ∈ A, ∃ hx : x ∈ ⋃₀ ℱ₀, ι ⟨x, hx⟩ = ξ}
  have hembed_injOn : Set.InjOn embedSet ℱ₀ := by
    intro A hA B hB hEq
    ext x
    constructor
    · intro hxA
      have hxU : x ∈ ⋃₀ ℱ₀ := Set.subset_sUnion_of_mem hA hxA
      have hmem : ι ⟨x, hxU⟩ ∈ embedSet A := ⟨x, hxA, hxU, rfl⟩
      rw [hEq] at hmem
      obtain ⟨y, hyB, hyU, hyEq⟩ := hmem
      cases ι.injective hyEq
      exact hyB
    · intro hxB
      have hxU : x ∈ ⋃₀ ℱ₀ := Set.subset_sUnion_of_mem hB hxB
      have hmem : ι ⟨x, hxU⟩ ∈ embedSet B := ⟨x, hxB, hxU, rfl⟩
      rw [← hEq] at hmem
      obtain ⟨y, hyA, hyU, hyEq⟩ := hmem
      cases ι.injective hyEq
      exact hyA
  have hembed_card : ∀ A ∈ ℱ₀, #(embedSet A) = μ := by
    intro A hA
    have heq : #(embedSet A) = #A := by
      refine Cardinal.eq.mpr ⟨⟨
        fun ξ ↦ ⟨ξ.2.choose, ξ.2.choose_spec.1⟩,
        fun x ↦ ⟨ι ⟨x.1, Set.subset_sUnion_of_mem hA x.2⟩,
          ⟨x.1, x.2, Set.subset_sUnion_of_mem hA x.2, rfl⟩⟩,
        fun ⟨ξ, hξ⟩ ↦ Subtype.ext hξ.choose_spec.2.choose_spec,
        fun ⟨x, hx⟩ ↦ by
          apply Subtype.ext
          exact congrArg (Subtype.val : ↥(⋃₀ ℱ₀) → X)
            (ι.injective ((⟨x, hx, Set.subset_sUnion_of_mem hA hx, rfl⟩ :
              ∃ y ∈ A, ∃ hy : y ∈ ⋃₀ ℱ₀,
                ι ⟨y, hy⟩ = ι ⟨x, Set.subset_sUnion_of_mem hA hx⟩).choose_spec.2.choose_spec))⟩⟩
    rw [heq, hcard₀ A hA]
  let ℱ' : Set (Set θ.ord.ToType) := embedSet '' ℱ₀
  have hℱ'_mk : #ℱ' = θ := by
    rw [Cardinal.mk_image_eq_of_injOn embedSet ℱ₀ hembed_injOn, hℱ₀_mk]
  obtain ⟨𝒢', h𝒢'sub, R', h𝒢'θ, hR'κ, h𝒢'Δ⟩ :=
    exists_deltaSystem_of_card_eq_inf_ord hθ hκ hpow hμ_inf hμκ hℱ'_mk
      (by rintro _ ⟨A, hA, rfl⟩; exact hembed_card A hA)
  let 𝒢 : Set (Set X) := {A ∈ ℱ₀ | embedSet A ∈ 𝒢'}
  let R : Set X := {x : X | ∃ hx : x ∈ ⋃₀ ℱ₀, ι ⟨x, hx⟩ ∈ R'}
  refine ⟨𝒢, fun _ h ↦ hℱ₀_sub h.1, R, ?_, ?_, ?_⟩
  · refine h𝒢'θ.trans ?_
    have himg : 𝒢' ⊆ embedSet '' 𝒢 := by
      intro S hS
      obtain ⟨A, hA, rfl⟩ := h𝒢'sub hS
      exact ⟨A, ⟨hA, hS⟩, rfl⟩
    exact (Cardinal.mk_le_mk_of_subset himg).trans Cardinal.mk_image_le
  · let fR : ↥R → ↥R' := fun x ↦ ⟨ι ⟨x.1, x.2.choose⟩, x.2.choose_spec⟩
    refine (Cardinal.mk_le_of_injective (f := fR) ?_).trans_lt hR'κ
    rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ h12
    exact Subtype.ext (congrArg (Subtype.val : ↥(⋃₀ ℱ₀) → X)
      (ι.injective (congrArg (Subtype.val : ↥R' → θ.ord.ToType) h12)))
  · intro A hA B hB hAB
    have hcap' : embedSet A ∩ embedSet B = R' :=
      h𝒢'Δ hA.2 hB.2 fun hEq ↦ hAB (hembed_injOn hA.1 hB.1 hEq)
    ext x
    simp only [Set.mem_inter_iff, R, Set.mem_ofPred]
    constructor
    · rintro ⟨hxA, hxB⟩
      have hxU : x ∈ ⋃₀ ℱ₀ := Set.subset_sUnion_of_mem hA.1 hxA
      refine ⟨hxU, ?_⟩
      rw [← hcap']
      exact ⟨⟨x, hxA, hxU, rfl⟩, ⟨x, hxB, hxU, rfl⟩⟩
    · rintro ⟨hxU, hxR'⟩
      rw [← hcap'] at hxR'
      obtain ⟨⟨y₁, hy₁A, hy₁U, hy₁Eq⟩, ⟨y₂, hy₂B, hy₂U, hy₂Eq⟩⟩ := hxR'
      cases ι.injective hy₁Eq
      cases ι.injective hy₂Eq
      exact ⟨hy₁A, hy₂B⟩

/-- **Shanin–Erdős–Rado General Regular-Cardinal $\Delta$-System Lemma**:
Let $\theta$ be a regular cardinal and $\kappa < \theta$ a cardinal such that
$\alpha^{<\kappa} < \theta$ for every $\alpha < \theta$. Then every family $\mathcal{F}$ of
sets with $\#\mathcal{F} \ge \theta$ and $\#A < \kappa$ for all $A \in \mathcal{F}$ contains a
subfamily $\mathcal{G} \subseteq \mathcal{F}$ of cardinality $\#\mathcal{G} = \theta$ forming a
$\Delta$-system with root $R$ of cardinality $\#R < \kappa$. -/
theorem shanin_erdosRado_deltaSystemLemma {θ κ : Cardinal.{u}}
    (hθ : θ.IsRegular) (hκ : κ < θ) (hpow : ∀ α < θ, α ^< κ < θ)
    {X : Type u} {ℱ : Set (Set X)} (hℱ : θ ≤ #ℱ) (hsmall : ∀ A ∈ ℱ, #A < κ) :
    ∃ 𝒢 ⊆ ℱ, ∃ R : Set X, #𝒢 = θ ∧ #R < κ ∧ IsDeltaSystem 𝒢 R := by
  by_cases hκ0 : κ = 0
  · subst hκ0
    obtain ⟨ℱ₀, hℱ₀sub, hℱ₀⟩ := Cardinal.le_mk_iff_exists_subset.mp hℱ
    obtain ⟨A, hA⟩ := Cardinal.mk_ne_zero_iff.mp (hℱ₀ ▸ hθ.ne_zero)
    exact absurd (hsmall A (hℱ₀sub hA)) (by simp)
  · let eκ : κ.ord.ToType ≃o Set.Iio κ.ord := (Ordinal.ToType.mk (o := κ.ord)).symm
    let sizeMap : ↥ℱ → κ.ord.ToType := fun A ↦
      eκ.symm ⟨(#A.1).ord, Cardinal.ord_lt_ord.mpr (hsmall A.1 A.2)⟩
    have hκ_lt : #(κ.ord.ToType) < θ := by rw [Cardinal.mk_ord_toType]; exact hκ
    let fib : κ.ord.ToType → Set ↥ℱ := fun ξ ↦ {A : ↥ℱ | sizeMap A = ξ}
    have heq : ↥ℱ ≃ Σ ξ : κ.ord.ToType, fib ξ :=
      ⟨fun A ↦ ⟨sizeMap A, ⟨A, rfl⟩⟩, fun p ↦ p.2.1, fun _ ↦ rfl, fun ⟨_, ⟨_, h⟩⟩ ↦ by cases h; rfl⟩
    have hθ_le_sum : θ ≤ Cardinal.sum fun ξ : κ.ord.ToType ↦ #(fib ξ) := by
      rw [← Cardinal.mk_sigma, ← Cardinal.mk_congr heq]; exact hℱ
    obtain ⟨ξ₀, hξ₀⟩ := exists_le_of_le_sum hθ hκ_lt hθ_le_sum
    let ℱ₁ : Set (Set X) := {A ∈ ℱ | ∃ hA : A ∈ ℱ, sizeMap ⟨A, hA⟩ = ξ₀}
    have hℱ₁_sub : ℱ₁ ⊆ ℱ := fun _ h ↦ h.1
    have hℱ₁_θ : θ ≤ #ℱ₁ := by
      let fF : fib ξ₀ → ↥ℱ₁ := fun A ↦ ⟨A.1.1, A.1.2, A.1.2, A.2⟩
      refine hξ₀.trans (Cardinal.mk_le_of_injective (f := fF) ?_)
      rintro ⟨⟨A, hA⟩, h1⟩ ⟨⟨B, hB⟩, h2⟩ hAB
      exact Subtype.ext (Subtype.ext (congrArg (Subtype.val : ↥ℱ₁ → Set X) hAB))
    let μ : Cardinal.{u} := (eκ ξ₀).1.card
    have hμκ : μ < κ := Cardinal.lt_ord.mp (eκ ξ₀).2
    have hcard₁ : ∀ A ∈ ℱ₁, #A = μ := by
      rintro A ⟨_, hA', hEq⟩
      have hord : (#A).ord = (eκ ξ₀).1 := by
        simpa [sizeMap] using congrArg (fun ξ ↦ (eκ ξ).1) hEq
      calc #A = (#A).ord.card := (Cardinal.card_ord #A).symm
        _ = (eκ ξ₀).1.card := by rw [hord]
    obtain ⟨𝒢, h𝒢sub, R, h𝒢θ_ge, hRκ, h𝒢Δ⟩ :
        ∃ 𝒢 ⊆ ℱ₁, ∃ R : Set X, θ ≤ #𝒢 ∧ #R < κ ∧ IsDeltaSystem 𝒢 R := by
      by_cases hμ_inf : ℵ₀ ≤ μ
      · exact exists_deltaSystem_of_card_eq_inf hθ hκ hpow hμ_inf hμκ hℱ₁_θ hcard₁
      · obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp (not_le.mp hμ_inf)
        obtain ⟨𝒢, h𝒢sub, R, h𝒢θ_ge, -, h𝒢Δ⟩ :=
          exists_deltaSystem_of_card_eq_nat hθ n hℱ₁_θ (fun A hA ↦ (hcard₁ A hA).trans hn)
        have h𝒢nt : 𝒢.Nontrivial := by
          by_contra hsub
          rw [Set.not_nontrivial_iff] at hsub
          have hle : #𝒢 ≤ 1 := Cardinal.le_one_iff_subsingleton.mpr
            ⟨fun a b ↦ Subtype.ext (hsub a.2 b.2)⟩
          have h2 : (2 : Cardinal.{u}) ≤ θ :=
            (by norm_num : (2 : Cardinal.{u}) ≤ ℵ₀).trans hθ.aleph0_le
          exact absurd ((h2.trans h𝒢θ_ge).trans hle) (by norm_num)
        obtain ⟨A, hA𝒢⟩ := h𝒢nt.nonempty
        have hRκ' : #R < κ :=
          (Cardinal.mk_le_mk_of_subset (h𝒢Δ.root_subset_of_nontrivial h𝒢nt A hA𝒢)).trans_lt
            ((hcard₁ A (h𝒢sub hA𝒢)).symm ▸ hμκ)
        exact ⟨𝒢, h𝒢sub, R, h𝒢θ_ge, hRκ', h𝒢Δ⟩
    obtain ⟨𝒢₀, h𝒢₀sub, h𝒢₀mk⟩ := Cardinal.le_mk_iff_exists_subset.mp h𝒢θ_ge
    exact ⟨𝒢₀, h𝒢₀sub.trans (h𝒢sub.trans hℱ₁_sub), R, h𝒢₀mk, hRκ, h𝒢Δ.mono h𝒢₀sub⟩

/-- **Shanin–Erdős–Rado Successor-Cardinal $\Delta$-System Lemma**:
For any regular cardinal $\kappa$ and any cardinal $\lambda$, setting
$\theta = (\lambda^{<\kappa})^+$, every family $\mathcal{F}$ of sets with
$\#\mathcal{F} \ge (\lambda^{<\kappa})^+$ and $\#A < \kappa$ for all $A \in \mathcal{F}$
contains a $\Delta$-system $\mathcal{G} \subseteq \mathcal{F}$ of cardinality
$(\lambda^{<\kappa})^+$ with root $R$ of cardinality $\#R < \kappa$. -/
theorem shanin_erdosRado_deltaSystem_succ {κ lam : Cardinal.{u}}
    (hκ_reg : κ.IsRegular)
    {X : Type u} {ℱ : Set (Set X)}
    (hℱ : Order.succ (lam ^< κ) ≤ #ℱ) (hsmall : ∀ A ∈ ℱ, #A < κ) :
    ∃ 𝒢 ⊆ ℱ, ∃ R : Set X,
      #𝒢 = Order.succ (lam ^< κ) ∧ #R < κ ∧ IsDeltaSystem 𝒢 R := by
  have hκ_pos : 0 < κ := Cardinal.aleph0_pos.trans_le hκ_reg.aleph0_le
  by_cases hlam2 : lam < 2
  · have hlam1 : lam ≤ 1 := by
      obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp (hlam2.trans Cardinal.natCast_lt_aleph0)
      have : n ≤ 1 := Nat.le_of_lt_succ (Nat.cast_lt.mp hlam2)
      simpa using (Nat.cast_le (α := Cardinal.{u})).mpr this
    have hpow_eq : lam ^< κ = 1 :=
      le_antisymm ((Cardinal.powerlt_le_powerlt_right hlam1).trans_eq (Cardinal.one_powerlt hκ_pos))
        (Cardinal.one_le_powerlt hκ_pos)
    have hsucc_eq : Order.succ (lam ^< κ) = 2 := by
      rw [hpow_eq, ← Nat.cast_one (R := Cardinal.{u}), Cardinal.succ_natCast]; norm_num
    rw [hsucc_eq] at hℱ ⊢
    obtain ⟨ℱ₀, hℱ₀sub, hℱ₀mk⟩ := Cardinal.le_mk_iff_exists_subset.mp hℱ
    have hnt : ℱ₀.Nontrivial := by
      by_contra hsub
      rw [Set.not_nontrivial_iff] at hsub
      have hle : #ℱ₀ ≤ 1 := Cardinal.le_one_iff_subsingleton.mpr
        ⟨fun a b ↦ Subtype.ext (hsub a.2 b.2)⟩
      rw [hℱ₀mk] at hle; exact absurd hle (by norm_num)
    obtain ⟨A, hA, B, hB, hAB⟩ := hnt
    refine ⟨{A, B}, ?_, A ∩ B, ?_, ?_, ?_⟩
    · rintro C (rfl | rfl)
      · exact hℱ₀sub hA
      · exact hℱ₀sub hB
    · classical
      have hpair : ({A, B} : Set (Set X)) = ↑({A, B} : Finset (Set X)) := by simp
      rw [hpair]
      exact (Cardinal.mk_coe_finset (s := ({A, B} : Finset (Set X)))).trans
        (by rw [Finset.card_pair hAB]; norm_num)
    · exact (Cardinal.mk_le_mk_of_subset Set.inter_subset_left).trans_lt (hsmall A (hℱ₀sub hA))
    · rintro C (rfl | rfl) D (rfl | rfl) hCD
      · exact absurd rfl hCD
      · rfl
      · exact Set.inter_comm _ _
      · exact absurd rfl hCD
  · have h2lam : (2 : Cardinal.{u}) ≤ lam := not_lt.mp hlam2
    have hκ_le_pow : κ ≤ lam ^< κ := by
      by_contra! hlt
      exact ((Cardinal.cantor (lam ^< κ)).trans_le
        ((Cardinal.power_le_power_right h2lam).trans (Cardinal.le_powerlt lam hlt))).false
    have hinf_pow : ℵ₀ ≤ lam ^< κ := hκ_reg.aleph0_le.trans hκ_le_pow
    let θ := Order.succ (lam ^< κ)
    have hθ_reg : θ.IsRegular := Cardinal.isRegular_succ hinf_pow
    have hκθ : κ < θ := hκ_le_pow.trans_lt (Order.lt_succ (lam ^< κ))
    have h1κ : 1 < κ := Cardinal.one_lt_aleph0.trans_le hκ_reg.aleph0_le
    have hpow : ∀ α < θ, α ^< κ < θ := fun α hα ↦
      calc α ^< κ ≤ (lam ^< κ) ^< κ := Cardinal.powerlt_le_powerlt_right (Order.lt_succ_iff.mp hα)
        _ = lam ^< κ := Cardinal.powerlt_powerlt_eq hκ_reg h1κ le_rfl
        _ < θ := Order.lt_succ (lam ^< κ)
    exact shanin_erdosRado_deltaSystemLemma hθ_reg hκθ hpow hℱ hsmall

/-- Concrete sharpness family for `shanin_deltaSystem_alephOne` and
`shanin_erdosRado_deltaSystem_succ` at `θ = ℵ₁`: the family of initial segments
`{0, ..., n}` in `ULift.{u} ℕ` has cardinality `ℵ₀` and finite members, yet contains no
$\Delta$-system of cardinality `≥ 3` (hence no infinite or `ℵ₁`-sized $\Delta$-system). -/
def initialSegmentChainFamily : Set (Set (ULift.{u} ℕ)) :=
  Set.range fun n : ℕ ↦ {k : ULift.{u} ℕ | k.down ≤ n}

/-- Sharpness properties of `initialSegmentChainFamily.{u}`: it has cardinality `ℵ₀`, consists of
finite sets, and contains no infinite $\Delta$-system. -/
theorem sharpness_initialSegmentChainFamily :
    #initialSegmentChainFamily.{u} = ℵ₀ ∧
      (∀ A ∈ initialSegmentChainFamily.{u}, A.Finite) ∧
      ∀ 𝒢 ⊆ initialSegmentChainFamily.{u}, IsDeltaSystemFamily 𝒢 → 𝒢.Finite := by
  have hinj :
      Function.Injective (fun n : ℕ ↦ ({k : ULift.{u} ℕ | k.down ≤ n} : Set (ULift.{u} ℕ))) := by
    intro m n hmn
    dsimp only at hmn
    have hm : (ULift.up m : ULift.{u} ℕ) ∈ ({k : ULift.{u} ℕ | k.down ≤ m} : Set (ULift.{u} ℕ)) :=
      Set.mem_ofPred.mpr le_rfl
    have hn : (ULift.up n : ULift.{u} ℕ) ∈ ({k : ULift.{u} ℕ | k.down ≤ n} : Set (ULift.{u} ℕ)) :=
      Set.mem_ofPred.mpr le_rfl
    rw [hmn] at hm; rw [← hmn] at hn
    exact le_antisymm (Set.mem_ofPred.mp hm) (Set.mem_ofPred.mp hn)
  refine ⟨?_, ?_, ?_⟩
  · simpa [initialSegmentChainFamily] using Cardinal.mk_range_eq_of_injective hinj
  · rintro _ ⟨n, rfl⟩
    dsimp only
    have heq : ({k : ULift.{u} ℕ | k.down ≤ n} : Set (ULift.{u} ℕ)) =
        ((fun k : ℕ ↦ (ULift.up k : ULift.{u} ℕ)) '' Set.Iic n) := by ext ⟨k⟩; simp
    rw [heq]; exact (Set.finite_Iic n).image _
  · intro 𝒢 h𝒢sub ⟨R, hR⟩
    by_contra h𝒢inf
    obtain ⟨A, hA, B, hB, hAB⟩ := (Set.not_finite.mp h𝒢inf).nontrivial
    have h𝒢_sub2 : 𝒢 ⊆ ({A, B} : Set (Set (ULift.{u} ℕ))) := by
      intro C hC
      by_cases hCA : C = A
      · exact Or.inl hCA
      · by_cases hCB : C = B
        · exact Or.inr hCB
        · exfalso
          obtain ⟨a, rfl⟩ := h𝒢sub hA; obtain ⟨b, rfl⟩ := h𝒢sub hB; obtain ⟨c, rfl⟩ := h𝒢sub hC
          have hab : a ≠ b := fun h ↦ hAB (by rw [h])
          have hac : a ≠ c := fun h ↦ hCA (by rw [h])
          have hbc : b ≠ c := fun h ↦ hCB (by rw [h])
          have hAB_eq := hR hA hB hAB
          have hAC_eq := hR hA hC (Ne.symm hCA)
          have hBC_eq := hR hB hC (Ne.symm hCB)
          dsimp only at hAB_eq hAC_eq hBC_eq
          have hmin : ∀ m n : ℕ,
              ({k : ULift.{u} ℕ | k.down ≤ m} ∩ {k | k.down ≤ n}) =
                {k : ULift.{u} ℕ | k.down ≤ min m n} := fun m n ↦ by ext ⟨k⟩; simp [le_min_iff]
          rw [hmin] at hAB_eq hAC_eq hBC_eq
          have h1 : min a b = min a c := hinj (hAB_eq.trans hAC_eq.symm)
          have h2 : min a c = min b c := hinj (hAC_eq.trans hBC_eq.symm)
          omega
    exact h𝒢inf ((Set.finite_singleton B).insert A |>.subset h𝒢_sub2)

end ShaninDeltaSystem

/-! ### Section 3: Topological Chain Conditions, Product Spaces, and Cohen Forcing -/

section TopologicalChainConditions

private lemma infinite_of_not_countable {α : Type*} {s : Set α} (hs : ¬ s.Countable) :
    s.Infinite :=
  fun hfin ↦ hs hfin.countable

/-- A topological space `X` has **precaliber $\aleph_1$** if every uncountable family of
nonempty open subsets of `X` contains an uncountable subfamily with the finite intersection
property. -/
@[expose]
def HasPrecaliberAlephOne (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty) → ¬ 𝒰.Countable →
    ∃ 𝒱 ⊆ 𝒰, ¬ 𝒱.Countable ∧
      ∀ ℱ : Finset (Set X), (ℱ : Set (Set X)) ⊆ 𝒱 → (⋂ U ∈ ℱ, U).Nonempty

/-- Definitional equation for `HasPrecaliberAlephOne`. -/
theorem hasPrecaliberAlephOne_def (X : Type*) [TopologicalSpace X] :
    HasPrecaliberAlephOne X =
      (∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty) → ¬ 𝒰.Countable →
        ∃ 𝒱 ⊆ 𝒰, ¬ 𝒱.Countable ∧
          ∀ ℱ : Finset (Set X), (ℱ : Set (Set X)) ⊆ 𝒱 → (⋂ U ∈ ℱ, U).Nonempty) :=
  rfl

/-- Characterization of `HasPrecaliberAlephOne`. -/
@[grind =]
theorem hasPrecaliberAlephOne_iff {X : Type*} [TopologicalSpace X] :
    HasPrecaliberAlephOne X ↔
      ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty) → ¬ 𝒰.Countable →
        ∃ 𝒱 ⊆ 𝒰, ¬ 𝒱.Countable ∧
          ∀ ℱ : Finset (Set X), (ℱ : Set (Set X)) ⊆ 𝒱 → (⋂ U ∈ ℱ, U).Nonempty :=
  Iff.rfl

/-- Any space with precaliber $\aleph_1$ satisfies the pairwise-intersecting property on
uncountable families of nonempty open sets. -/
theorem HasPrecaliberAlephOne.exists_uncountable_pairwise_nonempty_inter
    {X : Type*} [TopologicalSpace X] (hX : HasPrecaliberAlephOne X)
    {𝒰 : Set (Set X)} (hopen : ∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty) (hunc : ¬ 𝒰.Countable) :
    ∃ 𝒱 ⊆ 𝒰, ¬ 𝒱.Countable ∧ 𝒱.Pairwise fun U V ↦ (U ∩ V).Nonempty := by
  classical
  obtain ⟨𝒱, h𝒱sub, h𝒱unc, hFIP⟩ := hX 𝒰 hopen hunc
  refine ⟨𝒱, h𝒱sub, h𝒱unc, fun U hU V hV hUV ↦ ?_⟩
  have hsub : (({U, V} : Finset (Set X)) : Set (Set X)) ⊆ 𝒱 := by
    rintro W hW
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hW
    rcases hW with rfl | rfl <;> assumption
  obtain ⟨x, hx⟩ := hFIP {U, V} hsub
  simp only [Finset.mem_insert, Finset.mem_singleton, Set.iInter_iInter_eq_or_left,
    Set.iInter_iInter_eq_left, Set.mem_inter_iff] at hx
  exact ⟨x, hx⟩

/-- Every topological space with precaliber $\aleph_1$ satisfies the countable chain condition
(`TopologicalSpace.HasSuslinProperty`). -/
theorem HasPrecaliberAlephOne.hasSuslinProperty {X : Type*} [TopologicalSpace X]
    (hX : HasPrecaliberAlephOne X) : TopologicalSpace.HasSuslinProperty X := by
  rw [TopologicalSpace.hasSuslinProperty_iff_forall_isCellularFamily_countable]
  intro 𝒰 h𝒰
  by_contra hunc
  obtain ⟨𝒱, h𝒱sub, h𝒱unc, hpw⟩ := hX.exists_uncountable_pairwise_nonempty_inter
    (fun U hU ↦ ⟨h𝒰.isOpen hU, h𝒰.nonempty hU⟩) hunc
  obtain ⟨U, hU, V, hV, hUV⟩ := (infinite_of_not_countable h𝒱unc).nontrivial
  obtain ⟨x, hxU, hxV⟩ := hpw hU hV hUV
  exact (Set.disjoint_left.mp (h𝒰.pairwiseDisjoint (h𝒱sub hU) (h𝒱sub hV) hUV) hxU) hxV

/-- Every separable topological space has precaliber $\aleph_1$. -/
theorem hasPrecaliberAlephOne_of_separableSpace (X : Type*) [TopologicalSpace X]
    [SeparableSpace X] : HasPrecaliberAlephOne X := by
  intro 𝒰 hopen hunc
  obtain ⟨D, hDcnt, hDdense⟩ := TopologicalSpace.exists_countable_dense X
  have : Countable D := hDcnt.to_subtype
  have hpick : ∀ U : ↥𝒰, ∃ d : ↥D, d.1 ∈ U.1 := fun U ↦
    let ⟨x, hxU, hxD⟩ := hDdense.inter_open_nonempty U.1 (hopen U.1 U.2).1 (hopen U.1 U.2).2
    ⟨⟨x, hxD⟩, hxU⟩
  let f : ↥𝒰 → ↥D := fun U ↦ (hpick U).choose
  have huniv_unc : ¬ (Set.univ : Set ↥𝒰).Countable := fun hcnt ↦
    hunc (by simpa using hcnt.image (Subtype.val : ↥𝒰 → Set X))
  obtain ⟨d₀, hd₀_unc⟩ := Set.exists_uncountable_fiber_of_countable huniv_unc f
  let 𝒱 : Set (Set X) := {U ∈ 𝒰 | ∃ hU : U ∈ 𝒰, f ⟨U, hU⟩ = d₀}
  refine ⟨𝒱, fun _ h ↦ h.1, ?_, fun ℱ hℱ ↦ ⟨d₀.1, ?_⟩⟩
  · intro hcnt
    have hpre : ((Subtype.val : ↥𝒰 → Set X) ⁻¹' 𝒱).Countable :=
      hcnt.preimage Subtype.val_injective
    exact hd₀_unc (hpre.mono fun U hU ↦ show U.1 ∈ 𝒱 from ⟨U.2, U.2, hU.2⟩)
  · simp only [Set.mem_iInter]
    intro U hU
    obtain ⟨_, hU', hfd⟩ := hℱ hU
    have hmem : (f ⟨U, hU'⟩).1 ∈ U := (hpick ⟨U, hU'⟩).choose_spec
    rwa [hfd] at hmem

private lemma exists_uncountable_fip_on_finset {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] (hpre : ∀ i, HasPrecaliberAlephOne (X i)) :
    ∀ (R : Finset ι) {I : Type*} {t : Set I} (_ : ¬ t.Countable)
      (W : I → ∀ i, Set (X i)) (_ : ∀ a ∈ t, ∀ i ∈ R, IsOpen (W a i) ∧ (W a i).Nonempty),
      ∃ t' ⊆ t, ¬ t'.Countable ∧
        ∀ i ∈ R, ∀ ℱ : Finset I, (ℱ : Set I) ⊆ t' → (⋂ a ∈ ℱ, W a i).Nonempty := by
  classical
  intro R
  induction R using Finset.induction with
  | empty =>
    intro I t ht W _
    exact ⟨t, Subset.rfl, ht, fun i hi ↦ absurd hi (Finset.notMem_empty i)⟩
  | @insert i₀ R hi₀ ih =>
    intro I t ht W hW
    obtain ⟨t₁, ht₁t, ht₁unc, ht₁fip⟩ :=
      ih ht W fun a ha i hi ↦ hW a ha i (Finset.mem_insert_of_mem hi)
    by_cases hconst : ∃ U₀ : Set (X i₀), ¬ {a ∈ t₁ | W a i₀ = U₀}.Countable
    · obtain ⟨U₀, ht₂unc⟩ := hconst
      let t₂ := {a ∈ t₁ | W a i₀ = U₀}
      refine ⟨t₂, (Set.sep_subset _ _).trans ht₁t, ht₂unc, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with hEq | hiR
      · subst hEq
        intro ℱ hℱ
        obtain ⟨a₀, ha₀t₁, ha₀U⟩ := (infinite_of_not_countable ht₂unc).nonempty
        obtain ⟨x₀, hx₀⟩ := (hW a₀ (ht₁t ha₀t₁) i (Finset.mem_insert_self i R)).2
        refine ⟨x₀, Set.mem_iInter₂.mpr fun a ha ↦ ?_⟩
        rw [(hℱ ha).2, ← ha₀U]; exact hx₀
      · exact fun ℱ hℱ ↦ ht₁fip i hiR ℱ (hℱ.trans (Set.sep_subset _ _))
    · push Not at hconst
      let 𝒪 : Set (Set (X i₀)) := (fun a ↦ W a i₀) '' t₁
      have h𝒪_open : ∀ U ∈ 𝒪, IsOpen U ∧ U.Nonempty := by
        rintro _ ⟨a, ha, rfl⟩; exact hW a (ht₁t ha) i₀ (Finset.mem_insert_self i₀ R)
      have h𝒪_unc : ¬ 𝒪.Countable := fun h𝒪cnt ↦ ht₁unc <| by
        have hbi : (⋃ U ∈ 𝒪, {a ∈ t₁ | W a i₀ = U}).Countable :=
          h𝒪cnt.biUnion fun U _ ↦ hconst U
        exact hbi.mono fun a ha ↦ Set.mem_biUnion (show W a i₀ ∈ 𝒪 from ⟨a, ha, rfl⟩)
          (show a ∈ {b ∈ t₁ | W b i₀ = W a i₀} from ⟨ha, rfl⟩)
      obtain ⟨𝒪', h𝒪'sub, h𝒪'unc, h𝒪'fip⟩ := hpre i₀ 𝒪 h𝒪_open h𝒪_unc
      let t₂ := {a ∈ t₁ | W a i₀ ∈ 𝒪'}
      have ht₂unc : ¬ t₂.Countable := by
        intro ht₂cnt; apply h𝒪'unc
        have himg : 𝒪' ⊆ (fun a ↦ W a i₀) '' t₂ := by
          intro U hU; obtain ⟨a, ha, rfl⟩ := h𝒪'sub hU; exact ⟨a, ⟨ha, hU⟩, rfl⟩
        exact (ht₂cnt.image _).mono himg
      refine ⟨t₂, (Set.sep_subset _ _).trans ht₁t, ht₂unc, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with hEq | hiR
      · subst hEq
        intro ℱ hℱ
        have himg : ((ℱ.image fun a ↦ W a i : Finset (Set (X i))) : Set (Set (X i))) ⊆ 𝒪' := by
          intro U hU
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hU
          obtain ⟨a, haℱ, rfl⟩ := hU; exact (hℱ haℱ).2
        obtain ⟨x₀, hx₀⟩ := h𝒪'fip (ℱ.image fun a ↦ W a i) himg
        refine ⟨x₀, Set.mem_iInter₂.mpr fun a ha ↦ ?_⟩
        exact Set.mem_iInter₂.mp hx₀ (W a i) (Finset.mem_image_of_mem _ ha)
      · exact fun ℱ hℱ ↦ ht₁fip i hiR ℱ (hℱ.trans (Set.sep_subset _ _))

/-- **Shanin's Product Precaliber Theorem**: an arbitrary topological product `∀ i : ι, X i`
of spaces having precaliber $\aleph_1$ has precaliber $\aleph_1$. -/
theorem hasPrecaliberAlephOne_pi_of_deltaSystem {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] (hpre : ∀ i, HasPrecaliberAlephOne (X i)) :
    HasPrecaliberAlephOne (∀ i, X i) := by
  classical
  intro 𝒰 hopen hunc
  have hX_ne : ∀ i, Nonempty (X i) := by
    obtain ⟨U₀, hU₀⟩ := (infinite_of_not_countable hunc).nonempty
    obtain ⟨x₀, _⟩ := (hopen U₀ hU₀).2
    exact fun i ↦ ⟨x₀ i⟩
  have hrect : ∀ U : ↥𝒰, ∃ (x : ∀ i, X i) (S : Finset ι) (V : ∀ i, Set (X i)),
      (∀ i ∈ S, IsOpen (V i) ∧ x i ∈ V i) ∧ (S : Set ι).pi V ⊆ U.1 := fun U ↦
    let ⟨x, hxU⟩ := (hopen U.1 U.2).2
    let ⟨S, V, hV, hsub⟩ := isOpen_pi_iff.mp (hopen U.1 U.2).1 x hxU
    ⟨x, S, V, hV, hsub⟩
  let rect : ↥𝒰 → Set (∀ i, X i) := fun U ↦
    ((hrect U).choose_spec.choose : Set ι).pi (hrect U).choose_spec.choose_spec.choose
  by_cases hconst : ∃ B : Set (∀ i, X i), ¬ {U : ↥𝒰 | rect U = B}.Countable
  · obtain ⟨B, hBunc⟩ := hconst
    let 𝒱 : Set (Set (∀ i, X i)) := {U ∈ 𝒰 | ∃ hU : U ∈ 𝒰, rect ⟨U, hU⟩ = B}
    refine ⟨𝒱, fun _ h ↦ h.1, ?_, fun ℱ hℱ ↦ ?_⟩
    · intro hcnt
      have hpre' : ((Subtype.val : ↥𝒰 → Set (∀ i, X i)) ⁻¹' 𝒱).Countable :=
        hcnt.preimage Subtype.val_injective
      exact hBunc (hpre'.mono fun U hU ↦ show U.1 ∈ 𝒱 from ⟨U.2, U.2, hU⟩)
    · obtain ⟨⟨U₀, hU₀𝒰⟩, hU₀B⟩ := (infinite_of_not_countable hBunc).nonempty
      let x₀ := (hrect ⟨U₀, hU₀𝒰⟩).choose
      have hx₀B : x₀ ∈ B := by
        rw [← show rect ⟨U₀, hU₀𝒰⟩ = B from hU₀B]
        intro i hi
        exact ((hrect ⟨U₀, hU₀𝒰⟩).choose_spec.choose_spec.choose_spec.1 i hi).2
      refine ⟨x₀, Set.mem_iInter₂.mpr fun U hU ↦ ?_⟩
      obtain ⟨_, hU𝒰, hUB⟩ := hℱ hU
      have hx₀U : x₀ ∈ rect ⟨U, hU𝒰⟩ := hUB.symm ▸ hx₀B
      exact (hrect ⟨U, hU𝒰⟩).choose_spec.choose_spec.choose_spec.2 hx₀U
  · push Not at hconst
    let ℬ : Set (Set (∀ i, X i)) := Set.range rect
    have hℬunc : ¬ ℬ.Countable := fun hℬcnt ↦ hunc <| by
      have hbi : (⋃ B ∈ ℬ, {U : ↥𝒰 | rect U = B}).Countable :=
        hℬcnt.biUnion fun B _ ↦ hconst B
      have hcnt_univ : (Set.univ : Set ↥𝒰).Countable :=
        hbi.mono fun U _ ↦ Set.mem_biUnion (show rect U ∈ ℬ from ⟨U, rfl⟩)
          (show U ∈ {V : ↥𝒰 | rect V = rect U} from rfl)
      simpa using hcnt_univ.image (Subtype.val : ↥𝒰 → Set (∀ i, X i))
    have hpickB : ∀ B : ↥ℬ, ∃ U : ↥𝒰, rect U = B.1 := fun B ↦ B.2
    let σ : ↥ℬ → ↥𝒰 := fun B ↦ (hpickB B).choose
    have hσ_inj : Function.Injective σ := by
      intro B₁ B₂ h12
      have heq : rect (σ B₁) = rect (σ B₂) := congrArg rect h12
      rw [(hpickB B₁).choose_spec, (hpickB B₂).choose_spec] at heq; exact Subtype.ext heq
    let S_fn : ↥ℬ → Finset ι := fun B ↦ (hrect (σ B)).choose_spec.choose
    let V_fn : ↥ℬ → ∀ i, Set (X i) := fun B ↦ (hrect (σ B)).choose_spec.choose_spec.choose
    have huniv_ℬ : ¬ (Set.univ : Set ↥ℬ).Countable := fun hcnt ↦
      hℬunc (by simpa using hcnt.image (Subtype.val : ↥ℬ → Set (∀ i, X i)))
    obtain ⟨r, t₀, hr_fin, _, ht₀_unc, ht₀_pw⟩ :=
      Set.exists_uncountable_pairwise_inter_eq_of_finite huniv_ℬ
        (F := fun B : ↥ℬ ↦ (S_fn B : Set ι)) fun B _ ↦ (S_fn B).finite_toSet
    let R := hr_fin.toFinset
    have hW_good : ∀ a ∈ t₀, ∀ i ∈ R, IsOpen (V_fn a i) ∧ (V_fn a i).Nonempty := by
      intro a ha i hiR
      obtain ⟨b, hb, hab⟩ := (infinite_of_not_countable ht₀_unc).nontrivial.exists_ne a
      have hi_inter : i ∈ (S_fn a : Set ι) ∩ (S_fn b : Set ι) := by
        rw [ht₀_pw ha hb hab.symm]; exact hr_fin.mem_toFinset.mp hiR
      have hspec := (hrect (σ a)).choose_spec.choose_spec.choose_spec.1 i
        (Finset.mem_coe.mp hi_inter.1)
      exact ⟨hspec.1, ⟨_, hspec.2⟩⟩
    obtain ⟨t₁, ht₁t₀, ht₁unc, ht₁fip⟩ :=
      exists_uncountable_fip_on_finset hpre R ht₀_unc V_fn hW_good
    let 𝒱 : Set (Set (∀ i, X i)) := {U ∈ 𝒰 | ∃ hU : U ∈ 𝒰, ∃ a ∈ t₁, σ a = ⟨U, hU⟩}
    refine ⟨𝒱, fun _ h ↦ h.1, ?_, fun ℱ hℱ ↦ ?_⟩
    · intro hcnt
      apply ht₁unc
      let g : ↥t₁ → Set (∀ i, X i) := fun a ↦ (σ a.1).1
      have hinj : Function.Injective g :=
        fun a₁ a₂ h ↦ Subtype.ext (hσ_inj (Subtype.ext h))
      have himg : g '' Set.univ ⊆ 𝒱 := by
        rintro _ ⟨⟨a, ha⟩, _, rfl⟩; exact ⟨(σ a).2, (σ a).2, a, ha, rfl⟩
      have hcnt_univ : (Set.univ : Set ↥t₁).Countable :=
        ((hcnt.mono himg).preimage hinj).mono (Set.subset_preimage_image g Set.univ)
      simpa using hcnt_univ.image (Subtype.val : ↥t₁ → ↥ℬ)
    · have hlift : ∀ U : ↥ℱ, ∃ a ∈ t₁, (σ a).1 = U.1 := fun U ↦ by
        obtain ⟨_, hU, a, ha, hσa⟩ := hℱ U.2; exact ⟨a, ha, congrArg Subtype.val hσa⟩
      let ℱ_idx : Finset ↥ℬ := ℱ.attach.image fun U ↦ (hlift U).choose
      have hℱ_idx_sub : (ℱ_idx : Set ↥ℬ) ⊆ t₁ := by
        intro a ha
        simp only [ℱ_idx, Finset.coe_image, Finset.coe_attach, Set.mem_image,
          Set.mem_univ, true_and, Subtype.exists] at ha
        obtain ⟨U, hU, rfl⟩ := ha; exact (hlift ⟨U, hU⟩).choose_spec.1
      have hcoord : ∀ i : ι, ∃ y : X i, ∀ a ∈ ℱ_idx, i ∈ S_fn a → y ∈ V_fn a i := by
        intro i
        by_cases hiR : i ∈ R
        · obtain ⟨y, hy⟩ := ht₁fip i hiR ℱ_idx hℱ_idx_sub
          exact ⟨y, fun a ha _ ↦ Set.mem_iInter₂.mp hy a ha⟩
        · by_cases hex : ∃ a ∈ ℱ_idx, i ∈ S_fn a
          · obtain ⟨a₀, ha₀, hiS₀⟩ := hex
            refine ⟨(hrect (σ a₀)).choose i, fun a ha hiS ↦ ?_⟩
            have ha₀_eq : a = a₀ := by
              by_contra hne
              have hi_inter : i ∈ (S_fn a : Set ι) ∩ (S_fn a₀ : Set ι) :=
                ⟨Finset.mem_coe.mpr hiS, Finset.mem_coe.mpr hiS₀⟩
              rw [ht₀_pw (ht₁t₀ (hℱ_idx_sub ha)) (ht₁t₀ (hℱ_idx_sub ha₀)) hne] at hi_inter
              exact hiR (hr_fin.mem_toFinset.mpr hi_inter)
            subst ha₀_eq
            exact ((hrect (σ a)).choose_spec.choose_spec.choose_spec.1 i hiS₀).2
          · push Not at hex
            have := hX_ne i
            exact ⟨Classical.arbitrary (X i), fun a ha hiS ↦ absurd hiS (hex a ha)⟩
      let y : ∀ i, X i := fun i ↦ (hcoord i).choose
      refine ⟨y, Set.mem_iInter₂.mpr fun U hU ↦ ?_⟩
      let a₀ := (hlift ⟨U, hU⟩).choose
      have ha₀_mem : a₀ ∈ ℱ_idx :=
        Finset.mem_image_of_mem _ (Finset.mem_attach ℱ ⟨U, hU⟩)
      have hy_sub := (hrect (σ a₀)).choose_spec.choose_spec.choose_spec.2
        (fun i hi ↦ (hcoord i).choose_spec a₀ ha₀_mem hi)
      rwa [(hlift ⟨U, hU⟩).choose_spec.2] at hy_sub

/-- **Marczewski–Shanin Product CCC Theorem**: an arbitrary topological product
`∀ i : ι, X i` of separable topological spaces satisfies the countable chain condition
(`TopologicalSpace.HasSuslinProperty`). -/
theorem ccc_arbitraryProduct_of_deltaSystem {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, SeparableSpace (X i)] :
    TopologicalSpace.HasSuslinProperty (∀ i, X i) :=
  (hasPrecaliberAlephOne_pi_of_deltaSystem
    fun i ↦ hasPrecaliberAlephOne_of_separableSpace (X i)).hasSuslinProperty

/-- Corollary for arbitrary products of compact separable topological spaces (and finite-support
clopen sets): the product is compact, satisfies `TopologicalSpace.HasSuslinProperty` (`ccc`),
and every clopen subset has finite support. -/
theorem ccc_arbitraryProduct_compact_separable {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, SeparableSpace (X i)] :
    CompactSpace (∀ i, X i) ∧ TopologicalSpace.HasSuslinProperty (∀ i, X i) ∧
      ∀ P : Set (∀ i, X i), IsClopen P →
        ∃ B : Finset ι, ∀ x ∈ P, ∀ y : ∀ i, X i, (∀ i ∈ B, y i = x i) → y ∈ P :=
  ⟨Pi.compactSpace, ccc_arbitraryProduct_of_deltaSystem,
    fun _ hP ↦ TopologicalSpace.exists_finite_support_of_isClopen hP⟩

/-- **Knaster Property of Cohen Forcing**: for every index type `I` and countable value type `J`,
Cohen forcing `Order.FinPartialFun I J` satisfies Knaster's property. -/
theorem cohenForcing_knaster {I J : Type*} [Countable J] :
    Forcing.IsKnaster (Order.FinPartialFun I J) :=
  Order.hasKnasterCondition_iff_forcingIsKnaster.mp
    Order.FinPartialFun.instHasKnasterCondition

/-- **Countable Chain Condition of Cohen Forcing**: for every index type `I` and countable value
type `J`, Cohen forcing `Order.FinPartialFun I J` satisfies `Order.HasCountableChainCondition`. -/
theorem cohenForcing_hasCountableChainCondition {I J : Type*} [Countable J] :
    Order.HasCountableChainCondition (Order.FinPartialFun I J) :=
  Order.FinPartialFun.hasCountableChainCondition

/-- **Countable Chain Condition of Cohen Forcing (`Forcing.HasCCC` / Antichain Form)**:
for every index type `I` and countable value type `J`, every pairwise incompatible family of
conditions in `Order.FinPartialFun I J` is countable. -/
theorem cohenForcing_ccc {I J : Type*} [Countable J] :
    Forcing.HasCCC (Order.FinPartialFun I J) ∧
      ∀ ⦃A : Set (Order.FinPartialFun I J)⦄, A.Pairwise Order.Incompatible → A.Countable := by
  refine ⟨Order.hasCountableChainCondition_iff_forcingHasCCC.mp
    Order.FinPartialFun.hasCountableChainCondition, fun A hA ↦ ?_⟩
  exact Order.FinPartialFun.hasCountableChainCondition.countable_of_isForcingAntichain
    (Order.isForcingAntichain_iff.mpr hA)

/-- Positive witness: an arbitrary Cantor cube `ι → Bool` is compact, has precaliber $\aleph_1$,
and satisfies `TopologicalSpace.HasSuslinProperty` (`ccc`). -/
theorem cantorCube_compact_precaliber_ccc (ι : Type*) :
    CompactSpace (ι → Bool) ∧ HasPrecaliberAlephOne (ι → Bool) ∧
      TopologicalSpace.HasSuslinProperty (ι → Bool) :=
  ⟨Pi.compactSpace,
    hasPrecaliberAlephOne_pi_of_deltaSystem fun _ ↦ hasPrecaliberAlephOne_of_separableSpace Bool,
    ccc_arbitraryProduct_of_deltaSystem⟩

/-- Positive Cohen forcing witness: `Order.FinPartialFun (ULift.{u} ℝ) Bool` is uncountable
yet satisfies `Forcing.HasCCC`. -/
private theorem cohenForcing_uncountable_ccc_witness :
    ¬ Countable (Order.FinPartialFun (ULift.{u} ℝ) Bool) ∧
      Forcing.HasCCC (Order.FinPartialFun (ULift.{u} ℝ) Bool) := by
  have : Uncountable (ULift.{u} ℝ) := by
    rw [← Cardinal.aleph0_lt_mk_iff, Cardinal.mk_uLift, Cardinal.mk_real]
    simpa [Cardinal.lift_aleph0] using Cardinal.lift_lt.{u, 0}.mpr Cardinal.aleph0_lt_continuum
  exact ⟨Order.FinPartialFun.not_countable, cohenForcing_ccc.1⟩

/-- Negative witness: any uncountable discrete space (such as `ULift.{u} ℝ` equipped with the
discrete topology) fails both `TopologicalSpace.HasSuslinProperty` (`ccc`) and
`HasPrecaliberAlephOne`. -/
theorem not_hasSuslinProperty_discreteUncountable :
    ¬ @TopologicalSpace.HasSuslinProperty (ULift.{u} ℝ) ⊥ ∧
      ¬ @HasPrecaliberAlephOne (ULift.{u} ℝ) ⊥ := by
  let _ : TopologicalSpace (ULift.{u} ℝ) := ⊥
  have : DiscreteTopology (ULift.{u} ℝ) := ⟨rfl⟩
  have hnot_ccc : ¬ TopologicalSpace.HasSuslinProperty (ULift.{u} ℝ) := by
    refine TopologicalSpace.not_hasSuslinProperty_of_discreteTopology_of_not_countable fun hcnt ↦ ?_
    have hlt : ℵ₀ < #(ULift.{u} ℝ) := by
      rw [Cardinal.mk_uLift, Cardinal.mk_real]
      simpa [Cardinal.lift_aleph0] using Cardinal.lift_lt.{u, 0}.mpr Cardinal.aleph0_lt_continuum
    exact hlt.not_ge (Cardinal.mk_le_aleph0_iff.mpr hcnt)
  exact ⟨hnot_ccc, fun hpre ↦ hnot_ccc hpre.hasSuslinProperty⟩

end TopologicalChainConditions

end PaperLib.SetTheory.DeltaSystem
