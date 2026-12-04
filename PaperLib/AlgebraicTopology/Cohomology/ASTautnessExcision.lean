module

public import PaperLib.AlgebraicTopology.Cohomology.AlexanderSpanier
public import PaperLib.Topology.Dimension.CoveringDimension

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import PaperLib.AlgebraicTopology.Cohomology.ASHomotopyInvariance
import PaperLib.AlgebraicTopology.Cohomology.CoveringDimVanishing
import PaperLib.AlgebraicTopology.Cohomology.PolyhedralNerve

/-!
# Tautness, Closed Excision, Triple Exactness, Mayer–Vietoris, and Localization for AS Cohomology

This module proves tautness, closed excision, the long exact sequence of a closed triple,
Mayer–Vietoris splitting surjectivity, and point localization of top-degree relative
Alexander–Spanier cohomology on compact Hausdorff and compact metric spaces, all under standard
Lean axioms.

## Main declarations

- `PaperLib.relASCohomology_tautness`: every relative cocycle modulo a closed subset `A` of a
  compact Hausdorff space is cohomologous to a cocycle vanishing identically on an open
  neighborhood of `A`.
- `PaperLib.relASCohomologyExcisionEquiv`: closed excision
  `H^k_AS(Y, K; ℤ) ≃+ H^k_AS(Z, Z ∩ K; ℤ)` when `Z ∪ K = univ`.
- `PaperLib.relASTripleConnectingHom` and exactness / naturality of the closed triple LES
  (`PaperLib.relASTriple_exact_at_YA`, `PaperLib.relASTriple_exact_at_BA`,
  `PaperLib.relASTriple_exact_at_YB`, `PaperLib.relASTripleConnectingHom_natural`).
- `PaperLib.relASCohomology_mayerVietoris_surjective`: Mayer–Vietoris splitting surjection.
- `PaperLib.exists_point_nonzero_local_relASCohomology`: localizing a nontrivial top-degree
  relative class to a point with nonzero local restriction maps.

## References

- Spanier (1966), *Algebraic Topology*, McGraw-Hill, Chapter 6, §§4–6.
- Bestvina–Mess (1991), *The boundary of negatively curved groups*, *J. Amer. Math. Soc.* 4(3),
  469–481, Section 1.
-/

public section

open Set Topology AlgebraicTopology

universe u v

namespace PaperLib

section TautnessAndExcision

@[simp]
theorem relASCohomologyMap_id {Z : Type u} [TopologicalSpace Z] {A : Set Z}
    (h : ContinuousMap.id Z '' A ⊆ A) (k : ℕ) (x : RelASCohomology Z A k) :
    relASCohomologyMap (ContinuousMap.id Z) h k x = x := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup Z A k) x
  rw [relASCohomologyMap_mk]
  congr 1; ext1; ext1
  exact DFunLike.congr_fun (asCochainMap_id k) c.1.1

theorem relASCohomologyMap_comp {Z₁ : Type u} {Z₂ : Type v} {Z₃ : Type u}
    [TopologicalSpace Z₁] [TopologicalSpace Z₂] [TopologicalSpace Z₃]
    {A₁ : Set Z₁} {A₂ : Set Z₂} {A₃ : Set Z₃}
    (g : C(Z₂, Z₃)) (f : C(Z₁, Z₂)) (hg : g '' A₂ ⊆ A₃) (hf : f '' A₁ ⊆ A₂)
    (hcomp : (g.comp f) '' A₁ ⊆ A₃) (k : ℕ) (x : RelASCohomology Z₃ A₃ k) :
    relASCohomologyMap (g.comp f) hcomp k x =
      relASCohomologyMap f hf k (relASCohomologyMap g hg k x) := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup Z₃ A₃ k) x
  rw [relASCohomologyMap_mk, relASCohomologyMap_mk, relASCohomologyMap_mk]
  congr 1; ext1; ext1
  exact DFunLike.congr_fun (asCochainMap_comp g f k) c.1.1

/-- Natural restriction map `H^k_AS(Z, B) →+ H^k_AS(Z, A)` induced by `A ⊆ B`. -/
def relASCohomologyIncl {Z : Type u} [TopologicalSpace Z] {A B : Set Z}
    (hAB : A ⊆ B) (k : ℕ) : RelASCohomology Z B k →+ RelASCohomology Z A k :=
  relASCohomologyMap (ContinuousMap.id Z) (show ContinuousMap.id Z '' A ⊆ B by simpa using hAB) k

theorem relASCohomologyIncl_comp {Z : Type u} [TopologicalSpace Z] {A B C : Set Z}
    (hAB : A ⊆ B) (hBC : B ⊆ C) (k : ℕ) (x : RelASCohomology Z C k) :
    relASCohomologyIncl hAB k (relASCohomologyIncl hBC k x) =
      relASCohomologyIncl (hAB.trans hBC) k x := by
  exact (relASCohomologyMap_comp (ContinuousMap.id Z) (ContinuousMap.id Z)
    (show ContinuousMap.id Z '' B ⊆ C by simpa using hBC)
    (show ContinuousMap.id Z '' A ⊆ B by simpa using hAB)
    (show (ContinuousMap.id Z |>.comp (ContinuousMap.id Z)) '' A ⊆ C by
      simpa using hAB.trans hBC) k x).symm

/-- Natural restriction map `H^k_AS(Z, A) →+ H^k_AS(B, B ∩ A)` along `B ↪ Z`. -/
def relASCohomologyRestrict {Z : Type u} [TopologicalSpace Z] {A B : Set Z} (k : ℕ) :
    RelASCohomology Z A k →+ RelASCohomology B (Subtype.val ⁻¹' A) k :=
  relASCohomologyMap ⟨Subtype.val, continuous_subtype_val⟩
    (Set.image_preimage_subset Subtype.val A) k

theorem relASCohomologyIncl_mk {Z : Type u} [TopologicalSpace Z] {A B : Set Z}
    (hAB : A ⊆ B) (k : ℕ) (c : relASCocycleSubgroup Z B k) :
    relASCohomologyIncl hAB k (QuotientAddGroup.mk' (relASCoboundarySubgroup Z B k) c) =
      QuotientAddGroup.mk' (relASCoboundarySubgroup Z A k)
        ⟨⟨asCochainMap (ContinuousMap.id Z) k c.1.1,
          asCochainMap_mem_relASCochainSubgroup (ContinuousMap.id Z)
            (show ContinuousMap.id Z '' A ⊆ B by simpa using hAB) k c.1.2⟩, by
          rw [mem_relASCocycleSubgroup_iff]; ext1
          change asCoboundary Z k (asCochainMap (ContinuousMap.id Z) k c.1.1) = 0
          rw [asCoboundary_asCochainMap,
            show asCoboundary Z k c.1.1 = 0 from congrArg Subtype.val c.2, map_zero]⟩ := by
  exact relASCohomologyMap_mk _ _ k c

theorem relASCohomologyRestrict_mk {Z : Type u} [TopologicalSpace Z] {A B : Set Z} (k : ℕ)
    (c : relASCocycleSubgroup Z A k) :
    relASCohomologyRestrict (B := B) k (QuotientAddGroup.mk' (relASCoboundarySubgroup Z A k) c) =
      QuotientAddGroup.mk' (relASCoboundarySubgroup B (Subtype.val ⁻¹' A) k)
        ⟨⟨asRestrict Z B k c.1.1,
          asCochainMap_mem_relASCochainSubgroup ⟨Subtype.val, continuous_subtype_val⟩
            (Set.image_preimage_subset Subtype.val A) k c.1.2⟩, by
          rw [mem_relASCocycleSubgroup_iff]; ext1
          change asCoboundary B k (asRestrict Z B k c.1.1) = 0
          rw [asRestrict, asCoboundary_asCochainMap,
            show asCoboundary Z k c.1.1 = 0 from congrArg Subtype.val c.2, map_zero]⟩ := by
  exact relASCohomologyMap_mk _ _ k c

/-- Star-retraction helper on a compact Hausdorff space: given a closed subset `A ⊆ Z` and a
finite open cover `U` of `Z`, there exist an open neighborhood `W ⊇ A`, a retraction `r : Z → Z`
fixing `A` and sending `W` into `A` (with `r z ≠ z → r z ∈ A`), and for each `z : Z` an open
neighborhood `Oz` of `z` and index `c` such that `w ∈ Oz → w ∈ U c ∧ r w ∈ U c`. -/
private theorem exists_star_retraction_of_compact_t2 {Z : Type u} [TopologicalSpace Z]
    [CompactSpace Z] [T2Space Z] {A : Set Z} {mU : ℕ} (U : Fin mU → Set Z)
    (hUo : ∀ i, IsOpen (U i)) (hUcov : (⋃ i, U i) = univ) :
    ∃ (W : Set Z) (r : Z → Z),
      IsOpen W ∧ A ⊆ W ∧
      (∀ a ∈ A, r a = a) ∧ (∀ z ∈ W, r z ∈ A) ∧ (∀ z, r z ≠ z → r z ∈ A) ∧
      ∀ z : Z, ∃ (Oz : Set Z) (c : Fin mU), IsOpen Oz ∧ z ∈ Oz ∧
        ∀ w ∈ Oz, w ∈ U c ∧ r w ∈ U c := by
  classical
  obtain ⟨mV, V, hVo, hVcov, hVstar⟩ := exists_star_refinement_of_compact_t2 U hUo hUcov
  obtain ⟨V', hV'o, hV'cl, hV'cov⟩ := exists_closed_shrinking_of_normal mV V hVo hVcov
  let W : Set Z := ⋃ i ∈ Finset.univ.filter (fun i : Fin mV ↦ (V i ∩ A).Nonempty), V' i
  have hWo : IsOpen W := isOpen_biUnion fun i _ ↦ hV'o i
  have hAW : A ⊆ W := fun a ha ↦ by
    obtain ⟨i, hai⟩ := mem_iUnion.mp (hV'cov ▸ mem_univ a)
    exact mem_biUnion (Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, ⟨a, hV'cl i (subset_closure hai), ha⟩⟩) hai
  let r : Z → Z := fun z ↦
    if hzA : z ∈ A then z
    else if hzW : ∃ i : Fin mV, z ∈ V' i ∧ (V i ∩ A).Nonempty then hzW.choose_spec.2.choose
    else z
  refine ⟨W, r, hWo, hAW, fun a ha ↦ by simp [r, ha], ?_, ?_, ?_⟩
  · intro z hz
    by_cases hzA : z ∈ A
    · simp [r, hzA]
    · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hz
      have hex : ∃ i : Fin mV, z ∈ V' i ∧ (V i ∩ A).Nonempty :=
        ⟨i, hzi, (Finset.mem_filter.mp hi).2⟩
      simp only [r, hzA, hex, ↓reduceDIte]
      exact hex.choose_spec.2.choose_spec.2
  · intro z hne
    by_cases hzA : z ∈ A
    · exfalso; exact hne (by simp [r, hzA])
    · by_cases hex : ∃ i : Fin mV, z ∈ V' i ∧ (V i ∩ A).Nonempty
      · simp only [r, hzA, hex, ↓reduceDIte]
        exact hex.choose_spec.2.choose_spec.2
      · exfalso; exact hne (by simp [r, hzA, hex])
  · intro z
    obtain ⟨c, hc⟩ := hVstar z
    let Oz : Set Z :=
      (⋂ i ∈ Finset.univ.filter (fun i : Fin mV ↦ z ∈ V i), V i) ∩
      (⋂ i ∈ Finset.univ.filter (fun i : Fin mV ↦ z ∉ closure (V' i)), (closure (V' i))ᶜ)
    have hOzo : IsOpen Oz :=
      (isOpen_biInter_finset fun i _ ↦ hVo i).inter
        (isOpen_biInter_finset fun i _ ↦ isClosed_closure.isOpen_compl)
    have hzOz : z ∈ Oz := ⟨mem_iInter₂.mpr fun i hi ↦ (Finset.mem_filter.mp hi).2,
      mem_iInter₂.mpr fun i hi ↦ (Finset.mem_filter.mp hi).2⟩
    refine ⟨Oz, c, hOzo, hzOz, fun w hw ↦ ?_⟩
    obtain ⟨i₀, hzi₀⟩ := mem_iUnion.mp (hVcov ▸ mem_univ z)
    have hwU : w ∈ U c := hc i₀ hzi₀
      (mem_iInter₂.mp hw.1 i₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzi₀⟩))
    refine ⟨hwU, ?_⟩
    by_cases hwA : w ∈ A
    · simpa [r, hwA] using hwU
    · by_cases hex : ∃ i : Fin mV, w ∈ V' i ∧ (V i ∩ A).Nonempty
      · simp only [r, hwA, hex, ↓reduceDIte]
        have hzcl : z ∈ closure (V' hex.choose) := by
          by_contra hnot
          have hwout : w ∈ (closure (V' hex.choose))ᶜ :=
            mem_iInter₂.mp hw.2 hex.choose (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
          exact hwout (subset_closure hex.choose_spec.1)
        exact hc hex.choose (hV'cl hex.choose hzcl) hex.choose_spec.2.choose_spec.1
      · simpa [r, hwA, hex] using hwU

/-- **Tautness of Relative Alexander–Spanier Cohomology on Compact Hausdorff Spaces**:
given closed `A ⊆ Z` and any relative cocycle class `α : RelASCohomology Z A k`, there exists an
open neighborhood `W` of `A` in `Z` and a raw cocycle `φ' : (Fin (k + 1) → Z) → ℤ`
representing `α` that vanishes identically on every tuple with `range x ⊆ W`. -/
theorem relASCohomology_tautness {Z : Type u} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {A : Set Z} (hA : IsClosed A) (k : ℕ) (α : RelASCohomology Z A k) :
    ∃ (W : Set Z) (φ' : (Fin (k + 1) → Z) → ℤ)
      (hφ'_rel : asCochainMk φ' ∈ relASCochainSubgroup Z A k)
      (hφ'_coc : (⟨asCochainMk φ', hφ'_rel⟩ : RelASCochain Z A k) ∈
        relASCocycleSubgroup Z A k),
      IsOpen W ∧ A ⊆ W ∧
      (∀ x : Fin (k + 1) → Z, range x ⊆ W → φ' x = 0) ∧
      QuotientAddGroup.mk' (relASCoboundarySubgroup Z A k)
        ⟨⟨asCochainMk φ', hφ'_rel⟩, hφ'_coc⟩ = α := by
  classical
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup Z A k) α
  obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup Z k) c.1.1
  change asCochainMk φ = c.1.1 at hφ
  have hδφ : IsLocallyZeroASCochain (k + 1) (rawASCoboundary k φ) := by
    rw [← asCochainMk_eq_zero_iff, ← asCoboundary_asCochainMk, hφ]
    exact congrArg Subtype.val c.2
  have hφA : IsLocallyZeroASCochain k (fun x : Fin (k + 1) → A ↦ φ (Subtype.val ∘ x)) := by
    rw [← asCochainMk_eq_zero_iff, ← asRestrict_asCochainMk, hφ]
    exact (asRestrict_eq_zero_iff_mem A k c.1.1).mpr c.1.2
  obtain ⟨UA, hUAo, hUAcov, hUA0⟩ := hφA
  obtain ⟨UZ, hUZo, hUZcov, hUZ0⟩ := hδφ
  have hliftA : ∀ V : UA, ∃ O : Set Z, IsOpen O ∧ Subtype.val ⁻¹' O = V.1 := fun V ↦
    isOpen_induced_iff.mp (hUAo V.1 V.2)
  choose OA hOAo hOApre using hliftA
  let Wopt : Option UA → Set Z := fun o ↦ match o with | some V => OA V | none => Aᶜ
  have hWopto : ∀ o, IsOpen (Wopt o) := fun o ↦ by
    cases o with | none => exact hA.isOpen_compl | some V => exact hOAo V
  have hWoptcov : (⋃ o, Wopt o) = univ := eq_univ_of_forall fun z ↦ by
    by_cases hz : z ∈ A
    · obtain ⟨V, hV, hzV⟩ := mem_sUnion.mp (hUAcov ▸ mem_univ (⟨z, hz⟩ : A))
      have hpre : Subtype.val ⁻¹' OA ⟨V, hV⟩ = V := hOApre ⟨V, hV⟩
      exact mem_iUnion.mpr ⟨some ⟨V, hV⟩, by rwa [← hpre] at hzV⟩
    · exact mem_iUnion.mpr ⟨none, hz⟩
  obtain ⟨m₁, idx₁, hU₁cov⟩ := exists_fin_subcover_of_compact Wopt hWopto hWoptcov
  obtain ⟨m₂, idx₂, hU₂cov⟩ := exists_fin_subcover_of_compact (fun V : UZ ↦ V.1)
    (fun V ↦ hUZo V.1 V.2) (by rwa [iUnion_coe_set, ← sUnion_eq_biUnion])
  obtain ⟨mU, U, hUo, hUcov, hUref₁, hUref₂⟩ := exists_common_refinement_pair
    (fun i ↦ Wopt (idx₁ i)) (fun i ↦ hWopto _) hU₁cov
    (fun j ↦ (idx₂ j).1) (fun j ↦ hUZo _ (idx₂ j).2) hU₂cov
  obtain ⟨W, r, hWo, hAW, hr_id_A, hr_mem_A, _, hOz⟩ :=
    exists_star_retraction_of_compact_t2 (A := A) U hUo hUcov
  let ψ : (Fin (k + 1) → Z) → ℤ := fun x ↦ φ (r ∘ x)
  let φ' : (Fin (k + 1) → Z) → ℤ := fun x ↦ if range x ⊆ W then 0 else ψ x
  have hφ'_eq_ψ : asCochainMk φ' = asCochainMk ψ := by
    rw [← sub_eq_zero, ← map_sub, asCochainMk_eq_zero_iff, isLocallyZeroASCochain_iff_forall]
    intro z
    obtain ⟨Oz, cU, hOzo, hzOz, hOzU⟩ := hOz z
    refine ⟨Oz, hOzo, hzOz, fun x hx ↦ ?_⟩
    simp only [Pi.sub_apply, φ', sub_eq_zero]
    split_ifs with hxW
    · obtain ⟨a, ha⟩ := hUref₁ cU
      have hr0A : r (x 0) ∈ A := hr_mem_A (x 0) (hxW ⟨0, rfl⟩)
      have hr0U : r (x 0) ∈ Wopt (idx₁ a) := ha (hOzU (x 0) (hx ⟨0, rfl⟩)).2
      cases hidx : idx₁ a with
      | none =>
        rw [hidx] at hr0U; exact absurd hr0A hr0U
      | some VA =>
        rw [hidx] at ha
        let y : Fin (k + 1) → A := fun i ↦ ⟨r (x i), hr_mem_A (x i) (hxW ⟨i, rfl⟩)⟩
        have hy : range y ⊆ VA.1 := by
          rintro _ ⟨i, rfl⟩
          rw [← hOApre VA]
          exact ha (hOzU (x i) (hx ⟨i, rfl⟩)).2
        exact (hUA0 VA.1 VA.2 y hy).symm
    · rfl
  have hφ'_zero_W : ∀ x : Fin (k + 1) → Z, range x ⊆ W → φ' x = 0 := fun x hx ↦ by
    simp [φ', hx]
  have hφ'_rel : asCochainMk φ' ∈ relASCochainSubgroup Z A k := by
    rw [← asRestrict_eq_zero_iff_mem, asRestrict_asCochainMk, asCochainMk_eq_zero_iff,
      isLocallyZeroASCochain_iff_forall]
    intro a
    refine ⟨univ, isOpen_univ, mem_univ a, fun x _ ↦ ?_⟩
    exact hφ'_zero_W (Subtype.val ∘ x) (by rintro _ ⟨i, rfl⟩; exact hAW (x i).2)
  have hdiff_cohom : ∃ hφ'_coc : (⟨asCochainMk φ', hφ'_rel⟩ : RelASCochain Z A k) ∈
      relASCocycleSubgroup Z A k,
      QuotientAddGroup.mk' (relASCoboundarySubgroup Z A k)
        ⟨⟨asCochainMk φ', hφ'_rel⟩, hφ'_coc⟩ =
        QuotientAddGroup.mk' (relASCoboundarySubgroup Z A k) c := by
    cases k with
    | zero =>
      have hψ_eq_φ : asCochainMk ψ = c.1.1 := by
        rw [← hφ, ← sub_eq_zero, ← map_sub, asCochainMk_eq_zero_iff,
          isLocallyZeroASCochain_iff_forall]
        intro z
        obtain ⟨Oz, cU, hOzo, hzOz, hOzU⟩ := hOz z
        obtain ⟨b, hb⟩ := hUref₂ cU
        refine ⟨Oz, hOzo, hzOz, fun x hx ↦ ?_⟩
        have h0 := hUZ0 (idx₂ b).1 (idx₂ b).2 (prismTuple (k := 0) id r 0 x) (by
          rintro _ ⟨j, rfl⟩
          rw [prismTuple_apply]
          fin_cases j
          · simp only [Fin.zero_eta, Fin.val_zero, le_refl, ↓reduceDIte, id_eq]
            exact hb (hOzU (x 0) (hx ⟨0, rfl⟩)).1
          · simp only [Fin.val_zero, Nat.not_le_of_lt Nat.zero_lt_one, ↓reduceDIte, Nat.sub_self]
            exact hb (hOzU (x 0) (hx ⟨0, rfl⟩)).2)
        have hpr := rawASPrism_rawASCoboundary_zero id r φ x
        rw [rawASPrism_apply] at hpr
        have hsum1 : (∑ j : Fin (0 + 1),
            (-1 : ℤ) ^ (j : ℕ) * rawASCoboundary 0 φ (prismTuple id r j x)) =
            rawASCoboundary 0 φ (prismTuple id r 0 x) := by
          rw [Fin.sum_univ_one]
          simp
        rw [hsum1, h0] at hpr
        simp only [Function.id_comp] at hpr
        exact hpr.symm
      have hEqc : (⟨asCochainMk φ', hφ'_rel⟩ : RelASCochain Z A 0) = c.1 :=
        Subtype.ext (hφ'_eq_ψ.trans hψ_eq_φ)
      refine ⟨hEqc ▸ c.2, ?_⟩
      congr 1; exact Subtype.ext hEqc
    | succ m =>
      have hPδ : IsLocallyZeroASCochain (m + 1)
          (rawASPrism id r (m + 1) (rawASCoboundary (m + 1) φ)) := by
        rw [isLocallyZeroASCochain_iff_forall]
        intro z
        obtain ⟨Oz, cU, hOzo, hzOz, hOzU⟩ := hOz z
        obtain ⟨b, hb⟩ := hUref₂ cU
        refine ⟨Oz, hOzo, hzOz, fun x hx ↦ ?_⟩
        rw [rawASPrism_apply]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        have h0 := hUZ0 (idx₂ b).1 (idx₂ b).2 (prismTuple id r p x)
          ((range_prismTuple_subset id r p x).trans (by
            rintro _ (⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩)
            · exact hb (hOzU (x i) (hx ⟨i, rfl⟩)).1
            · exact hb (hOzU (x i) (hx ⟨i, rfl⟩)).2))
        simp [h0]
      have hPrel : asCochainMk (rawASPrism id r m φ) ∈ relASCochainSubgroup Z A m := by
        rw [← asRestrict_eq_zero_iff_mem, asRestrict_asCochainMk, asCochainMk_eq_zero_iff]
        refine ⟨UA, hUAo, hUAcov, fun V hV x hx ↦ ?_⟩
        dsimp only
        rw [rawASPrism_apply]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        have hcomp : prismTuple id r p (Subtype.val ∘ x) =
            Subtype.val ∘ (prismTuple id id p x) := by
          ext j
          simp only [Function.comp_apply, prismTuple_apply, id_eq]
          split_ifs
          · rfl
          · exact hr_id_A _ (x _).2
        rw [hcomp]
        have h0 := hUA0 V hV (prismTuple id id p x)
          ((range_prismTuple_subset id id p x).trans (by
            rintro _ (⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩) <;>
              exact hx ⟨i, rfl⟩))
        simp [h0]
      let b : RelASCochain Z A m := ⟨asCochainMk (rawASPrism id r m φ), hPrel⟩
      have hcob : relASCoboundary Z A m b =
          ⟨asCochainMk φ', hφ'_rel⟩ - c.1 := by
        ext1
        change asCoboundary Z m (asCochainMk (rawASPrism id r m φ)) = asCochainMk φ' - c.1.1
        rw [hφ'_eq_ψ, ← hφ, asCoboundary_asCochainMk, ← map_sub]
        rw [← sub_eq_zero, ← map_sub, asCochainMk_eq_zero_iff]
        have hfun : rawASCoboundary m (rawASPrism id r m φ) - (ψ - φ) =
            - rawASPrism id r (m + 1) (rawASCoboundary (m + 1) φ) := by
          ext x
          have hid := rawASCoboundary_rawASPrism_add id r m φ x
          simp only [Pi.sub_apply, Pi.neg_apply, ψ, Function.id_comp] at hid ⊢
          linarith
        rw [hfun]
        exact (asLocallyZeroSubgroup Z (m + 1)).neg_mem hPδ
      have hφ'_coc : (⟨asCochainMk φ', hφ'_rel⟩ : RelASCochain Z A (m + 1)) ∈
          relASCocycleSubgroup Z A (m + 1) := by
        rw [mem_relASCocycleSubgroup_iff]
        have hsub : (⟨asCochainMk φ', hφ'_rel⟩ : RelASCochain Z A (m + 1)) =
            c.1 + relASCoboundary Z A m b := by
          rw [hcob, add_sub_cancel]
        rw [hsub, map_add, mem_relASCocycleSubgroup_iff.mp c.2, zero_add]
        ext1
        exact asCoboundary_asCoboundary Z m b.1
      refine ⟨hφ'_coc, ?_⟩
      rw [← sub_eq_zero, ← map_sub, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
        mem_relASCoboundarySubgroup_succ_iff]
      exact ⟨b, hcob⟩
  obtain ⟨hφ'_coc, heq⟩ := hdiff_cohom
  exact ⟨W, φ', hφ'_rel, hφ'_coc, hWo, hAW, hφ'_zero_W, heq⟩

/-- **Closed Excision for Alexander–Spanier Cohomology**: if `Y` is compact Hausdorff and
`Z, K : Set Y` are closed subsets with `Z ∪ K = univ`, then restriction along `Z ↪ Y` induces
an isomorphism `RelASCohomology Y K k ≃+ RelASCohomology Z (Subtype.val ⁻¹' K) k`. -/
theorem relASCohomologyRestrict_bijective_of_union_eq_univ
    {Y : Type u} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {Z K : Set Y} (hZ : IsClosed Z) (hK : IsClosed K) (hZK : Z ∪ K = univ) (k : ℕ) :
    Function.Bijective (relASCohomologyRestrict (Z := Y) (A := K) (B := Z) k) := by
  classical
  have _ : CompactSpace Z := isCompact_iff_compactSpace.mp hZ.isCompact
  have hKZ : IsClosed (Subtype.val ⁻¹' K : Set Z) := hK.preimage continuous_subtype_val
  constructor
  · -- Injectivity
    intro α₁ α₂ hEq
    rw [← sub_eq_zero] at hEq ⊢
    rw [← map_sub] at hEq
    set α := α₁ - α₂
    obtain ⟨W, φ, hφ_rel, hφ_coc, hWo, hKW, hφW, hα_eq⟩ := relASCohomology_tautness hK k α
    rw [← hα_eq] at hEq ⊢
    rw [relASCohomologyRestrict_mk, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff] at hEq
    cases k with
    | zero =>
      replace hEq := AddSubgroup.mem_bot.mp hEq
      have hφZ : IsLocallyZeroASCochain 0 (fun x : Fin 1 → Z ↦ φ (Subtype.val ∘ x)) := by
        rw [← asCochainMk_eq_zero_iff, ← asRestrict_asCochainMk]
        exact congrArg (fun u : relASCocycleSubgroup Z (Subtype.val ⁻¹' K) 0 ↦ u.1.1) hEq
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      apply AddSubgroup.mem_bot.mpr
      apply Subtype.ext; apply Subtype.ext
      change asCochainMk φ = 0
      rw [asCochainMk_eq_zero_iff, isLocallyZeroASCochain_iff_forall]
      intro y
      by_cases hyK : y ∈ K
      · exact ⟨W, hWo, hKW hyK, fun x hx ↦ hφW x hx⟩
      · have hyZ : y ∈ Z := (mem_union _ _ _).mp (hZK ▸ mem_univ y) |>.resolve_right hyK
        obtain ⟨OZ, hOZo, hyOZ, hOZ0⟩ := isLocallyZeroASCochain_iff_forall.mp hφZ ⟨y, hyZ⟩
        obtain ⟨O, hOo, hOpre⟩ := isOpen_induced_iff.mp hOZo
        refine ⟨O ∩ Kᶜ, hOo.inter hK.isOpen_compl,
          ⟨by rwa [← hOpre] at hyOZ, hyK⟩, fun x hx ↦ ?_⟩
        have hxZ : ∀ i, x i ∈ Z := fun i ↦
          ((mem_union _ _ _).mp (hZK ▸ mem_univ (x i))).resolve_right (hx ⟨i, rfl⟩).2
        exact hOZ0 (fun i ↦ ⟨x i, hxZ i⟩) (by
          rintro _ ⟨i, rfl⟩; rw [← hOpre]; exact (hx ⟨i, rfl⟩).1)
    | succ m =>
      rw [mem_relASCoboundarySubgroup_succ_iff] at hEq
      obtain ⟨bZ, hbZ⟩ := hEq
      obtain ⟨β, hβ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup Z m) bZ.1
      change asCochainMk β = bZ.1 at hβ
      have hδβ : IsLocallyZeroASCochain (m + 1)
          (rawASCoboundary m β - fun x : Fin (m + 2) → Z ↦ φ (Subtype.val ∘ x)) := by
        rw [← asCochainMk_eq_zero_iff, map_sub, ← asCoboundary_asCochainMk, hβ,
          ← asRestrict_asCochainMk, sub_eq_zero]
        exact congrArg Subtype.val hbZ
      have hβA : IsLocallyZeroASCochain m
          (fun x : Fin (m + 1) → (Subtype.val ⁻¹' K : Set Z) ↦ β (Subtype.val ∘ x)) := by
        rw [← asCochainMk_eq_zero_iff, ← asRestrict_asCochainMk, hβ]
        exact (asRestrict_eq_zero_iff_mem _ m bZ.1).mpr bZ.2
      let AZ : Set Z := Subtype.val ⁻¹' K
      let WZ : Set Z := Subtype.val ⁻¹' W
      have hWZo : IsOpen WZ := hWo.preimage continuous_subtype_val
      obtain ⟨UA, hUAo, hUAcov, hUA0⟩ := hβA
      obtain ⟨UZ, hUZo, hUZcov, hUZ0⟩ := hδβ
      choose OA hOAo hOApre using fun V : UA ↦ isOpen_induced_iff.mp (hUAo V.1 V.2)
      let Wopt : Option UA → Set Z := fun o ↦ match o with | some V => OA V | none => AZᶜ
      have hWopto : ∀ o, IsOpen (Wopt o) := fun o ↦ by
        cases o with | none => exact hKZ.isOpen_compl | some V => exact hOAo V
      have hWoptcov : (⋃ o, Wopt o) = univ := eq_univ_of_forall fun z ↦ by
        by_cases hz : z ∈ AZ
        · obtain ⟨V, hV, hzV⟩ := mem_sUnion.mp (hUAcov ▸ mem_univ (⟨z, hz⟩ : AZ))
          have hpre : Subtype.val ⁻¹' OA ⟨V, hV⟩ = V := hOApre ⟨V, hV⟩
          exact mem_iUnion.mpr ⟨some ⟨V, hV⟩, by rwa [← hpre] at hzV⟩
        · exact mem_iUnion.mpr ⟨none, hz⟩
      obtain ⟨m₁, idx₁, hU₁cov⟩ := exists_fin_subcover_of_compact Wopt hWopto hWoptcov
      obtain ⟨m₂, idx₂, hU₂cov⟩ := exists_fin_subcover_of_compact (fun V : UZ ↦ V.1)
        (fun V ↦ hUZo V.1 V.2) (by rwa [iUnion_coe_set, ← sUnion_eq_biUnion])
      obtain ⟨m12, U12, hU12o, hU12cov, hU12ref₁, hU12ref₂⟩ := exists_common_refinement_pair
        (fun i ↦ Wopt (idx₁ i)) (fun i ↦ hWopto _) hU₁cov
        (fun j ↦ (idx₂ j).1) (fun j ↦ hUZo _ (idx₂ j).2) hU₂cov
      let Upair : Fin 2 → Set Z := ![WZ, AZᶜ]
      have hUpairo : ∀ i : Fin 2, IsOpen (Upair i) := fun i ↦ by
        fin_cases i
        · exact hWZo
        · exact hKZ.isOpen_compl
      have hUpaircov : (⋃ i : Fin 2, Upair i) = univ := eq_univ_of_forall fun z ↦ by
        by_cases hz : z ∈ AZ
        · exact mem_iUnion.mpr ⟨0, hKW hz⟩
        · exact mem_iUnion.mpr ⟨1, hz⟩
      obtain ⟨mU, U, hUo, hUcov, hUref12, hUrefP⟩ := exists_common_refinement_pair
        U12 hU12o hU12cov Upair hUpairo hUpaircov
      obtain ⟨W₀, r, hW₀o, hAW₀, _, hr_mem_A, hr_ne_mem, hOz⟩ :=
        exists_star_retraction_of_compact_t2 (A := AZ) U hUo hUcov
      let β' : (Fin (m + 1) → Z) → ℤ :=
        fun x ↦ if range x ⊆ W₀ then 0 else β (r ∘ x)
      have hβ'_eq : asCochainMk β' = asCochainMk (fun x ↦ β (r ∘ x)) := by
        rw [← sub_eq_zero, ← map_sub, asCochainMk_eq_zero_iff,
          isLocallyZeroASCochain_iff_forall]
        intro z
        obtain ⟨Oz, cU, hOzo, hzOz, hOzU⟩ := hOz z
        obtain ⟨c12, hc12⟩ := hUref12 cU
        obtain ⟨a, ha⟩ := hU12ref₁ c12
        refine ⟨Oz, hOzo, hzOz, fun x hx ↦ ?_⟩
        simp only [Pi.sub_apply, β', sub_eq_zero]
        split_ifs with hxW₀
        · have hr0A : r (x 0) ∈ AZ := hr_mem_A (x 0) (hxW₀ ⟨0, rfl⟩)
          have hr0U : r (x 0) ∈ Wopt (idx₁ a) := ha (hc12 (hOzU (x 0) (hx ⟨0, rfl⟩)).2)
          cases hidx : idx₁ a with
          | none => rw [hidx] at hr0U; exact absurd hr0A hr0U
          | some VA =>
            rw [hidx] at ha
            let y : Fin (m + 1) → AZ :=
              fun i ↦ ⟨r (x i), hr_mem_A (x i) (hxW₀ ⟨i, rfl⟩)⟩
            have hy : range y ⊆ VA.1 := by
              rintro _ ⟨i, rfl⟩; rw [← hOApre VA]
              exact ha (hc12 (hOzU (x i) (hx ⟨i, rfl⟩)).2)
            exact (hUA0 VA.1 VA.2 y hy).symm
        · rfl
      have hδβ'_Z : IsLocallyZeroASCochain (m + 1)
          (rawASCoboundary m β' - fun x : Fin (m + 2) → Z ↦ φ (Subtype.val ∘ x)) := by
        have h1 : asCoboundary Z m (asCochainMk β') =
            asCoboundary Z m (asCochainMk (fun x ↦ β (r ∘ x))) := congrArg _ hβ'_eq
        rw [← asCochainMk_eq_zero_iff, map_sub, ← asCoboundary_asCochainMk, h1,
          asCoboundary_asCochainMk, ← map_sub, asCochainMk_eq_zero_iff,
          isLocallyZeroASCochain_iff_forall]
        intro z
        obtain ⟨Oz, cU, hOzo, hzOz, hOzU⟩ := hOz z
        obtain ⟨c12, hc12⟩ := hUref12 cU
        obtain ⟨b, hb⟩ := hU12ref₂ c12
        obtain ⟨p, hp⟩ := hUrefP cU
        refine ⟨Oz, hOzo, hzOz, fun x hx ↦ ?_⟩
        have hδr : rawASCoboundary m (fun y ↦ β (r ∘ y)) x =
            rawASCoboundary m β (r ∘ x) := rfl
        have hUZx := hUZ0 (idx₂ b).1 (idx₂ b).2 (r ∘ x) (by
          rintro _ ⟨i, rfl⟩; exact hb (hc12 (hOzU (x i) (hx ⟨i, rfl⟩)).2))
        simp only [Pi.sub_apply, hδr] at hUZx ⊢
        have heq1 : rawASCoboundary m β (r ∘ x) = φ (Subtype.val ∘ (r ∘ x)) :=
          sub_eq_zero.mp hUZx
        rw [heq1, sub_eq_zero]
        fin_cases p
        · have hsubW : U cU ⊆ WZ := hp
          rw [hφW (Subtype.val ∘ (r ∘ x)) (by
              rintro _ ⟨i, rfl⟩; exact hsubW (hOzU (x i) (hx ⟨i, rfl⟩)).2),
            hφW (Subtype.val ∘ x) (by
              rintro _ ⟨i, rfl⟩; exact hsubW (hOzU (x i) (hx ⟨i, rfl⟩)).1)]
        · have hsubC : U cU ⊆ AZᶜ := hp
          have hrx : r ∘ x = x := by
            funext i
            by_contra hne
            exact hsubC (hOzU (x i) (hx ⟨i, rfl⟩)).2 (hr_ne_mem (x i) hne)
          rw [hrx]
      obtain ⟨W₀Y, hW₀Yo, hW₀Ypre⟩ := isOpen_induced_iff.mp hW₀o
      let βY : (Fin (m + 1) → Y) → ℤ := zeroExtendRawCochain Z m β'
      have hβY_zero_nbhd :
          ∀ x : Fin (m + 1) → Y, range x ⊆ W₀Y ∪ Zᶜ → βY x = 0 := by
        intro x hx
        change (if hxZ : ∀ i, x i ∈ Z then β' (fun i ↦ ⟨x i, hxZ i⟩) else 0) = 0
        split_ifs with hxZ
        · simp only [β']
          split_ifs with hxW₀
          · rfl
          · exfalso; apply hxW₀
            rintro _ ⟨i, rfl⟩
            rw [← hW₀Ypre]
            exact (hx ⟨i, rfl⟩).resolve_right (not_not.mpr (hxZ i))
        · rfl
      have hβY_rel : asCochainMk βY ∈ relASCochainSubgroup Y K m := by
        rw [← asRestrict_eq_zero_iff_mem, asRestrict_asCochainMk, asCochainMk_eq_zero_iff,
          isLocallyZeroASCochain_iff_forall]
        intro a
        refine ⟨univ, isOpen_univ, mem_univ a,
          fun x _ ↦ hβY_zero_nbhd (Subtype.val ∘ x) ?_⟩
        rintro _ ⟨i, rfl⟩
        by_cases hiZ : (x i).1 ∈ Z
        · have hmem : (⟨(x i).1, hiZ⟩ : Z) ∈ W₀ := hAW₀ (x i).2
          exact Or.inl (by rw [← hW₀Ypre] at hmem; exact hmem)
        · exact Or.inr hiZ
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
        mem_relASCoboundarySubgroup_succ_iff]
      refine ⟨⟨asCochainMk βY, hβY_rel⟩, Subtype.ext ?_⟩
      change asCoboundary Y m (asCochainMk βY) = asCochainMk φ
      rw [asCoboundary_asCochainMk, ← sub_eq_zero, ← map_sub, asCochainMk_eq_zero_iff,
        isLocallyZeroASCochain_iff_forall]
      intro y
      by_cases hyK : y ∈ K
      · refine ⟨(W₀Y ∪ Zᶜ) ∩ W, (hW₀Yo.union hZ.isOpen_compl).inter hWo,
          ⟨?_, hKW hyK⟩, fun x hx ↦ ?_⟩
        · by_cases hyZ : y ∈ Z
          · have hmem : (⟨y, hyZ⟩ : Z) ∈ W₀ := hAW₀ hyK
            exact Or.inl (by rw [← hW₀Ypre] at hmem; exact hmem)
          · exact Or.inr hyZ
        · simp only [Pi.sub_apply, rawASCoboundary]
          rw [hφW x (fun _ hu ↦ (hx hu).2), sub_zero]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [hβY_zero_nbhd _ (by
            rintro _ ⟨j, rfl⟩; exact (hx ⟨i.succAbove j, rfl⟩).1), mul_zero]
      · have hyZ : y ∈ Z := ((mem_union _ _ _).mp (hZK ▸ mem_univ y)).resolve_right hyK
        obtain ⟨OZ, hOZo, hyOZ, hOZ0⟩ :=
          isLocallyZeroASCochain_iff_forall.mp hδβ'_Z ⟨y, hyZ⟩
        obtain ⟨O, hOo, hOpre⟩ := isOpen_induced_iff.mp hOZo
        refine ⟨O ∩ Kᶜ, hOo.inter hK.isOpen_compl,
          ⟨by rwa [← hOpre] at hyOZ, hyK⟩, fun x hx ↦ ?_⟩
        have hxZ : ∀ i, x i ∈ Z := fun i ↦
          ((mem_union _ _ _).mp (hZK ▸ mem_univ (x i))).resolve_right (hx ⟨i, rfl⟩).2
        have h0 := hOZ0 (fun i ↦ ⟨x i, hxZ i⟩) (by
          rintro _ ⟨i, rfl⟩; rw [← hOpre]; exact (hx ⟨i, rfl⟩).1)
        have hEq : (rawASCoboundary m βY - φ) x =
            (rawASCoboundary m β' - fun y : Fin (m + 2) → Z ↦ φ (Subtype.val ∘ y))
              (fun i ↦ ⟨x i, hxZ i⟩) := by
          simp only [Pi.sub_apply, rawASCoboundary, βY]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          exact zeroExtendRawCochain_restrict Z m β' (fun j ↦ ⟨x (i.succAbove j), hxZ _⟩)
        rw [hEq, h0]
  · -- Surjectivity
    intro β
    obtain ⟨WZ, φZ, hφZ_rel, hφZ_coc, hWZo, hKZWZ, hφZWZ, rfl⟩ :=
      relASCohomology_tautness hKZ k β
    obtain ⟨W, hWo, hWpre⟩ := isOpen_induced_iff.mp hWZo
    let φY : (Fin (k + 1) → Y) → ℤ := zeroExtendRawCochain Z k φZ
    have hφY_zero_nbhd : ∀ x : Fin (k + 1) → Y, range x ⊆ W ∪ Zᶜ → φY x = 0 := by
      intro x hx
      change (if hxZ : ∀ i, x i ∈ Z then φZ (fun i ↦ ⟨x i, hxZ i⟩) else 0) = 0
      split_ifs with hxZ
      · exact hφZWZ _ (by
          rintro _ ⟨i, rfl⟩
          rw [← hWpre]
          exact (hx ⟨i, rfl⟩).resolve_right (not_not.mpr (hxZ i)))
      · rfl
    have hφY_rel : asCochainMk φY ∈ relASCochainSubgroup Y K k := by
      rw [← asRestrict_eq_zero_iff_mem, asRestrict_asCochainMk, asCochainMk_eq_zero_iff,
        isLocallyZeroASCochain_iff_forall]
      intro a
      refine ⟨univ, isOpen_univ, mem_univ a, fun x _ ↦ hφY_zero_nbhd (Subtype.val ∘ x) ?_⟩
      rintro _ ⟨i, rfl⟩
      by_cases hiZ : (x i).1 ∈ Z
      · have hmem : (⟨(x i).1, hiZ⟩ : Z) ∈ WZ := hKZWZ (x i).2
        exact Or.inl (by rw [← hWpre] at hmem; exact hmem)
      · exact Or.inr hiZ
    have hδφZ : IsLocallyZeroASCochain (k + 1) (rawASCoboundary k φZ) := by
      rw [← asCochainMk_eq_zero_iff, ← asCoboundary_asCochainMk]
      exact congrArg Subtype.val hφZ_coc
    have hφY_coc : (⟨asCochainMk φY, hφY_rel⟩ : RelASCochain Y K k) ∈
        relASCocycleSubgroup Y K k := by
      rw [mem_relASCocycleSubgroup_iff]; ext1
      change asCoboundary Y k (asCochainMk φY) = 0
      rw [asCoboundary_asCochainMk, asCochainMk_eq_zero_iff, isLocallyZeroASCochain_iff_forall]
      intro y
      by_cases hyK : y ∈ K
      · refine ⟨W ∪ Zᶜ, hWo.union hZ.isOpen_compl, ?_, fun x hx ↦ ?_⟩
        · by_cases hyZ : y ∈ Z
          · have hmem : (⟨y, hyZ⟩ : Z) ∈ WZ := hKZWZ hyK
            exact Or.inl (by rw [← hWpre] at hmem; exact hmem)
          · exact Or.inr hyZ
        · refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [hφY_zero_nbhd _ (by rintro _ ⟨j, rfl⟩; exact hx ⟨i.succAbove j, rfl⟩),
            mul_zero]
      · have hyZ : y ∈ Z := ((mem_union _ _ _).mp (hZK ▸ mem_univ y)).resolve_right hyK
        obtain ⟨OZ, hOZo, hyOZ, hOZ0⟩ :=
          isLocallyZeroASCochain_iff_forall.mp hδφZ ⟨y, hyZ⟩
        obtain ⟨O, hOo, hOpre⟩ := isOpen_induced_iff.mp hOZo
        refine ⟨O ∩ Kᶜ, hOo.inter hK.isOpen_compl,
          ⟨by rwa [← hOpre] at hyOZ, hyK⟩, fun x hx ↦ ?_⟩
        have hxZ : ∀ i, x i ∈ Z := fun i ↦
          ((mem_union _ _ _).mp (hZK ▸ mem_univ (x i))).resolve_right (hx ⟨i, rfl⟩).2
        have h0 := hOZ0 (fun i ↦ ⟨x i, hxZ i⟩) (by
          rintro _ ⟨i, rfl⟩; rw [← hOpre]; exact (hx ⟨i, rfl⟩).1)
        have hEq : rawASCoboundary k φY x =
            rawASCoboundary k φZ (fun i ↦ ⟨x i, hxZ i⟩) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          exact zeroExtendRawCochain_restrict Z k φZ (fun j ↦ ⟨x (i.succAbove j), hxZ _⟩)
        rw [hEq, h0]
    refine ⟨QuotientAddGroup.mk' (relASCoboundarySubgroup Y K k)
        ⟨⟨asCochainMk φY, hφY_rel⟩, hφY_coc⟩, ?_⟩
    rw [relASCohomologyRestrict_mk]
    congr 1; apply Subtype.ext; apply Subtype.ext
    change asRestrict Y Z k (asCochainMk φY) = asCochainMk φZ
    rw [asRestrict_asCochainMk]
    exact congrArg asCochainMk (funext fun x ↦ zeroExtendRawCochain_restrict Z k φZ x)

/-- Closed excision equivalence `H^k_AS(Y, K) ≃+ H^k_AS(Z, Z ∩ K)` when `Z ∪ K = univ`. -/
noncomputable def relASCohomologyExcisionEquiv
    {Y : Type u} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {Z K : Set Y} (hZ : IsClosed Z) (hK : IsClosed K) (hZK : Z ∪ K = univ) (k : ℕ) :
    RelASCohomology Y K k ≃+ RelASCohomology Z (Subtype.val ⁻¹' K) k :=
  AddEquiv.ofBijective (relASCohomologyRestrict k)
    (relASCohomologyRestrict_bijective_of_union_eq_univ hZ hK hZK k)

end TautnessAndExcision

section TripleLES

/-- Helper: `asZeroExtendCochain hB k` preserves vanishing on `A ⊆ B`. -/
private theorem asZeroExtendCochain_mem_rel {Y : Type u} [TopologicalSpace Y]
    {A B : Set Y} (hB : IsClosed B) (hAB : A ⊆ B) (k : ℕ)
    (c : RelASCochain B (Subtype.val ⁻¹' A) k) :
    asZeroExtendCochain hB k c.1 ∈ relASCochainSubgroup Y A k := by
  let ιAB : C(A, B) := ⟨fun a ↦ ⟨a.1, hAB a.2⟩, continuous_subtype_val.subtype_mk _⟩
  rw [← asRestrict_eq_zero_iff_mem]
  have hcomp : asRestrict Y A k (asZeroExtendCochain hB k c.1) =
      asCochainMap ιAB k (asRestrict Y B k (asZeroExtendCochain hB k c.1)) := by
    exact (DFunLike.congr_fun
      (asCochainMap_comp (⟨Subtype.val, continuous_subtype_val⟩ : C(B, Y)) ιAB k)
      (asZeroExtendCochain hB k c.1))
  rw [hcomp, asRestrict_asZeroExtendCochain]
  obtain ⟨ψ, hψ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup B k) c.1
  change asCochainMk ψ = c.1 at hψ
  rw [← hψ, asCochainMap_asCochainMk, asCochainMk_eq_zero_iff]
  have hloc : IsLocallyZeroASCochain k
      (fun x : Fin (k + 1) → (Subtype.val ⁻¹' A : Set B) ↦ ψ (Subtype.val ∘ x)) := by
    rw [← asCochainMk_eq_zero_iff, ← asRestrict_asCochainMk, hψ]
    exact (asRestrict_eq_zero_iff_mem _ k c.1).mpr c.2
  obtain ⟨UA, hUAo, hUAcov, hUA0⟩ := hloc
  let e : A ≃ₜ (Subtype.val ⁻¹' A : Set B) :=
    { toFun := fun a ↦ ⟨⟨a.1, hAB a.2⟩, a.2⟩
      invFun := fun b ↦ ⟨b.1.1, b.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  refine ⟨(fun V ↦ e ⁻¹' V) '' UA, ?_, ?_, ?_⟩
  · rintro _ ⟨V, hV, rfl⟩; exact (hUAo V hV).preimage e.continuous
  · refine eq_univ_of_forall fun a ↦ ?_
    obtain ⟨V, hV, haV⟩ := mem_sUnion.mp (hUAcov ▸ mem_univ (e a))
    exact mem_sUnion.mpr ⟨e ⁻¹' V, ⟨V, hV, rfl⟩, haV⟩
  · rintro _ ⟨V, hV, rfl⟩ x hx
    exact hUA0 V hV (e ∘ x) (by rintro _ ⟨i, rfl⟩; exact hx ⟨i, rfl⟩)

/-- Connecting homomorphism `δ^k : H^k_AS(B, B ∩ A) →+ H^{k+1}_AS(Y, B)` of the closed triple
`(Y, B, A)` with `A ⊆ B` and `B` closed in `Y`. -/
noncomputable def relASTripleConnectingHom {Y : Type u} [TopologicalSpace Y]
    {A B : Set Y} (hB : IsClosed B) (_hAB : A ⊆ B) (k : ℕ) :
    RelASCohomology B (Subtype.val ⁻¹' A) k →+ RelASCohomology Y B (k + 1) :=
  let toCoc : relASCocycleSubgroup B (Subtype.val ⁻¹' A) k →+
      relASCocycleSubgroup Y B (k + 1) :=
    { toFun := fun b ↦
        ⟨⟨asCoboundary Y k (asZeroExtendCochain hB k b.1.1), by
            rw [← asRestrict_eq_zero_iff_mem]
            change asCochainMap ⟨Subtype.val, continuous_subtype_val⟩ (k + 1)
              (asCoboundary Y k (asZeroExtendCochain hB k b.1.1)) = 0
            rw [← asCoboundary_asCochainMap]
            change asCoboundary B k (asRestrict Y B k (asZeroExtendCochain hB k b.1.1)) = 0
            rw [asRestrict_asZeroExtendCochain]
            exact congrArg Subtype.val b.2⟩,
          by rw [mem_relASCocycleSubgroup_iff]; ext1; exact asCoboundary_asCoboundary Y k _⟩
      map_zero' := Subtype.ext (Subtype.ext (by simp))
      map_add' := fun a b ↦ Subtype.ext (Subtype.ext (by simp)) }
  QuotientAddGroup.lift (relASCoboundarySubgroup B (Subtype.val ⁻¹' A) k)
    ((QuotientAddGroup.mk' (relASCoboundarySubgroup Y B (k + 1))).comp toCoc)
    (by
      cases k with
      | zero =>
        intro b hb
        replace hb := AddSubgroup.mem_bot.mp hb
        simp [hb]
      | succ m =>
        intro b hb
        rw [mem_relASCoboundarySubgroup_succ_iff] at hb
        obtain ⟨c, hc⟩ := hb
        rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
          QuotientAddGroup.eq_zero_iff, mem_relASCoboundarySubgroup_succ_iff]
        let d : ASCochain Y (m + 1) :=
          asZeroExtendCochain hB (m + 1) b.1.1 - asCoboundary Y m (asZeroExtendCochain hB m c.1)
        have hd_rel : d ∈ relASCochainSubgroup Y B (m + 1) := by
          rw [← asRestrict_eq_zero_iff_mem, map_sub, asRestrict_asZeroExtendCochain]
          change b.1.1 - asCochainMap ⟨Subtype.val, continuous_subtype_val⟩ (m + 1)
            (asCoboundary Y m (asZeroExtendCochain hB m c.1)) = 0
          rw [← asCoboundary_asCochainMap]
          change b.1.1 - asCoboundary B m (asRestrict Y B m (asZeroExtendCochain hB m c.1)) = 0
          rw [asRestrict_asZeroExtendCochain]
          have hc' : asCoboundary B m c.1 = b.1.1 := congrArg Subtype.val hc
          rw [hc', sub_self]
        refine ⟨⟨d, hd_rel⟩, Subtype.ext ?_⟩
        change asCoboundary Y (m + 1) d =
          asCoboundary Y (m + 1) (asZeroExtendCochain hB (m + 1) b.1.1)
        simp only [d, map_sub, asCoboundary_asCoboundary, sub_zero])

theorem relASTripleConnectingHom_mk {Y : Type u} [TopologicalSpace Y]
    {A B : Set Y} (hB : IsClosed B) (hAB : A ⊆ B) (k : ℕ)
    (b : relASCocycleSubgroup B (Subtype.val ⁻¹' A) k) :
    relASTripleConnectingHom hB hAB k
        (QuotientAddGroup.mk' (relASCoboundarySubgroup B (Subtype.val ⁻¹' A) k) b) =
      QuotientAddGroup.mk' (relASCoboundarySubgroup Y B (k + 1))
        ⟨⟨asCoboundary Y k (asZeroExtendCochain hB k b.1.1), by
            rw [← asRestrict_eq_zero_iff_mem]
            change asCochainMap ⟨Subtype.val, continuous_subtype_val⟩ (k + 1)
              (asCoboundary Y k (asZeroExtendCochain hB k b.1.1)) = 0
            rw [← asCoboundary_asCochainMap]
            change asCoboundary B k (asRestrict Y B k (asZeroExtendCochain hB k b.1.1)) = 0
            rw [asRestrict_asZeroExtendCochain]
            exact congrArg Subtype.val b.2⟩,
          by rw [mem_relASCocycleSubgroup_iff]; ext1; exact asCoboundary_asCoboundary Y k _⟩ := by
  rfl

/-- Exactness of the closed triple `(Y, B, A)` at `H^k_AS(Y, A)`. -/
theorem relASTriple_exact_at_YA {Y : Type u} [TopologicalSpace Y]
    {A B : Set Y} (hB : IsClosed B) (hAB : A ⊆ B) (k : ℕ)
    (α : RelASCohomology Y A k) :
    relASCohomologyRestrict (A := A) (B := B) k α = 0 ↔
      ∃ β : RelASCohomology Y B k, relASCohomologyIncl hAB k β = α := by
  constructor
  · intro h0
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup Y A k) α
    rw [relASCohomologyRestrict_mk, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff] at h0
    cases k with
    | zero =>
      replace h0 := AddSubgroup.mem_bot.mp h0
      have hcB : c.1.1 ∈ relASCochainSubgroup Y B 0 :=
        (asRestrict_eq_zero_iff_mem B 0 c.1.1).mp
          (congrArg (fun u : relASCocycleSubgroup B (Subtype.val ⁻¹' A) 0 ↦ u.1.1) h0)
      have hcB_coc : (⟨c.1.1, hcB⟩ : RelASCochain Y B 0) ∈ relASCocycleSubgroup Y B 0 := by
        rw [mem_relASCocycleSubgroup_iff]; ext1
        exact show asCoboundary Y 0 c.1.1 = 0 from congrArg Subtype.val c.2
      refine ⟨QuotientAddGroup.mk' (relASCoboundarySubgroup Y B 0)
          ⟨⟨c.1.1, hcB⟩, hcB_coc⟩, ?_⟩
      rw [relASCohomologyIncl_mk]
      congr 1; apply Subtype.ext; apply Subtype.ext
      exact DFunLike.congr_fun (asCochainMap_id 0) c.1.1
    | succ m =>
      rw [mem_relASCoboundarySubgroup_succ_iff] at h0
      obtain ⟨dB, hdB⟩ := h0
      let dY : RelASCochain Y A m :=
        ⟨asZeroExtendCochain hB m dB.1, asZeroExtendCochain_mem_rel hB hAB m dB⟩
      let c' : ASCochain Y (m + 1) := c.1.1 - asCoboundary Y m dY.1
      have hc'B : c' ∈ relASCochainSubgroup Y B (m + 1) := by
        rw [← asRestrict_eq_zero_iff_mem, map_sub]
        change asRestrict Y B (m + 1) c.1.1 -
          asCochainMap ⟨Subtype.val, continuous_subtype_val⟩ (m + 1)
            (asCoboundary Y m (asZeroExtendCochain hB m dB.1)) = 0
        rw [← asCoboundary_asCochainMap]
        change asRestrict Y B (m + 1) c.1.1 -
          asCoboundary B m (asRestrict Y B m (asZeroExtendCochain hB m dB.1)) = 0
        rw [asRestrict_asZeroExtendCochain]
        have hdB' : asCoboundary B m dB.1 = asRestrict Y B (m + 1) c.1.1 :=
          congrArg Subtype.val hdB
        rw [hdB', sub_self]
      have hc'_coc : (⟨c', hc'B⟩ : RelASCochain Y B (m + 1)) ∈
          relASCocycleSubgroup Y B (m + 1) := by
        rw [mem_relASCocycleSubgroup_iff]; ext1
        change asCoboundary Y (m + 1) (c.1.1 - asCoboundary Y m dY.1) = 0
        rw [map_sub, show asCoboundary Y (m + 1) c.1.1 = 0 from congrArg Subtype.val c.2,
          asCoboundary_asCoboundary, sub_zero]
      refine ⟨QuotientAddGroup.mk' (relASCoboundarySubgroup Y B (m + 1))
          ⟨⟨c', hc'B⟩, hc'_coc⟩, ?_⟩
      rw [relASCohomologyIncl_mk, ← sub_eq_zero, ← map_sub,
        QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
        mem_relASCoboundarySubgroup_succ_iff]
      refine ⟨-dY, Subtype.ext ?_⟩
      change asCoboundary Y m (-dY.1) = asCochainMap (ContinuousMap.id Y) (m + 1) c' - c.1.1
      rw [asCochainMap_id, map_neg]
      simp [c']
  · rintro ⟨β, rfl⟩
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup Y B k) β
    rw [relASCohomologyIncl_mk, relASCohomologyRestrict_mk,
      QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    have hzero : asRestrict Y B k (asCochainMap (ContinuousMap.id Y) k c.1.1) = 0 := by
      rw [asCochainMap_id]
      exact (asRestrict_eq_zero_iff_mem B k c.1.1).mpr c.1.2
    convert (relASCoboundarySubgroup B (Subtype.val ⁻¹' A) k).zero_mem using 1
    exact Subtype.ext (Subtype.ext hzero)

/-- Exactness of the closed triple `(Y, B, A)` at `H^k_AS(B, B ∩ A)`. -/
theorem relASTriple_exact_at_BA {Y : Type u} [TopologicalSpace Y]
    {A B : Set Y} (hB : IsClosed B) (hAB : A ⊆ B) (k : ℕ)
    (β : RelASCohomology B (Subtype.val ⁻¹' A) k) :
    relASTripleConnectingHom hB hAB k β = 0 ↔
      ∃ α : RelASCohomology Y A k, relASCohomologyRestrict (A := A) (B := B) k α = β := by
  constructor
  · intro h0
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective
      (relASCoboundarySubgroup B (Subtype.val ⁻¹' A) k) β
    rw [relASTripleConnectingHom_mk, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
      mem_relASCoboundarySubgroup_succ_iff] at h0
    obtain ⟨d, hd⟩ := h0
    let cY : ASCochain Y k := asZeroExtendCochain hB k b.1.1 - d.1
    have hcY_rel : cY ∈ relASCochainSubgroup Y A k := by
      refine (relASCochainSubgroup Y A k).sub_mem
        (asZeroExtendCochain_mem_rel hB hAB k b.1) ?_
      exact (asRestrict_eq_zero_iff_mem A k d.1).mp (by
        let incAB : C(A, B) :=
          ⟨fun a : A ↦ (⟨a.1, hAB a.2⟩ : B), continuous_subtype_val.subtype_mk _⟩
        have hcomp : asRestrict Y A k d.1 =
            asCochainMap incAB k (asRestrict Y B k d.1) :=
          DFunLike.congr_fun
            (asCochainMap_comp (⟨Subtype.val, continuous_subtype_val⟩ : C(B, Y)) incAB k)
            d.1
        rw [hcomp, (asRestrict_eq_zero_iff_mem B k d.1).mpr d.2, map_zero])
    have hcY_coc : (⟨cY, hcY_rel⟩ : RelASCochain Y A k) ∈ relASCocycleSubgroup Y A k := by
      rw [mem_relASCocycleSubgroup_iff]; ext1
      change asCoboundary Y k (asZeroExtendCochain hB k b.1.1 - d.1) = 0
      rw [map_sub]
      have hd' : asCoboundary Y k d.1 = asCoboundary Y k (asZeroExtendCochain hB k b.1.1) :=
        congrArg Subtype.val hd
      rw [hd', sub_self]
    refine ⟨QuotientAddGroup.mk' (relASCoboundarySubgroup Y A k)
        ⟨⟨cY, hcY_rel⟩, hcY_coc⟩, ?_⟩
    rw [relASCohomologyRestrict_mk]
    congr 1; apply Subtype.ext; apply Subtype.ext
    change asRestrict Y B k (asZeroExtendCochain hB k b.1.1 - d.1) = b.1.1
    rw [map_sub, asRestrict_asZeroExtendCochain, (asRestrict_eq_zero_iff_mem B k d.1).mpr d.2,
      sub_zero]
  · rintro ⟨α, rfl⟩
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup Y A k) α
    rw [relASCohomologyRestrict_mk, relASTripleConnectingHom_mk,
      QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
      mem_relASCoboundarySubgroup_succ_iff]
    let d : ASCochain Y k := asZeroExtendCochain hB k (asRestrict Y B k c.1.1) - c.1.1
    have hd_rel : d ∈ relASCochainSubgroup Y B k := by
      rw [← asRestrict_eq_zero_iff_mem, map_sub, asRestrict_asZeroExtendCochain, sub_self]
    refine ⟨⟨d, hd_rel⟩, Subtype.ext ?_⟩
    change asCoboundary Y k (asZeroExtendCochain hB k (asRestrict Y B k c.1.1) - c.1.1) =
      asCoboundary Y k (asZeroExtendCochain hB k (asRestrict Y B k c.1.1))
    rw [map_sub, show asCoboundary Y k c.1.1 = 0 from congrArg Subtype.val c.2, sub_zero]

/-- Exactness of the closed triple `(Y, B, A)` at `H^{k+1}_AS(Y, B)`. -/
theorem relASTriple_exact_at_YB {Y : Type u} [TopologicalSpace Y]
    {A B : Set Y} (hB : IsClosed B) (hAB : A ⊆ B) (k : ℕ)
    (γ : RelASCohomology Y B (k + 1)) :
    relASCohomologyIncl hAB (k + 1) γ = 0 ↔
      ∃ β : RelASCohomology B (Subtype.val ⁻¹' A) k,
        relASTripleConnectingHom hB hAB k β = γ := by
  constructor
  · intro h0
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup Y B (k + 1)) γ
    rw [relASCohomologyIncl_mk, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
      mem_relASCoboundarySubgroup_succ_iff] at h0
    obtain ⟨d, hd⟩ := h0
    have hd' : asCoboundary Y k d.1 = c.1.1 := by
      have h1 := congrArg Subtype.val hd
      simpa [asCochainMap_id] using h1
    let bB : RelASCochain B (Subtype.val ⁻¹' A) k :=
      ⟨asRestrict Y B k d.1, asCochainMap_mem_relASCochainSubgroup
        ⟨Subtype.val, continuous_subtype_val⟩ (Set.image_preimage_subset Subtype.val A) k d.2⟩
    have hbB_coc : bB ∈ relASCocycleSubgroup B (Subtype.val ⁻¹' A) k := by
      rw [mem_relASCocycleSubgroup_iff]; ext1
      change asCoboundary B k (asCochainMap ⟨Subtype.val, continuous_subtype_val⟩ k d.1) = 0
      rw [asCoboundary_asCochainMap, hd']
      exact (asRestrict_eq_zero_iff_mem B (k + 1) c.1.1).mpr c.1.2
    refine ⟨QuotientAddGroup.mk' (relASCoboundarySubgroup B (Subtype.val ⁻¹' A) k)
        ⟨bB, hbB_coc⟩, ?_⟩
    rw [relASTripleConnectingHom_mk, ← sub_eq_zero, ← map_sub, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff, mem_relASCoboundarySubgroup_succ_iff]
    let e : ASCochain Y k := asZeroExtendCochain hB k (asRestrict Y B k d.1) - d.1
    have he_rel : e ∈ relASCochainSubgroup Y B k := by
      rw [← asRestrict_eq_zero_iff_mem, map_sub, asRestrict_asZeroExtendCochain, sub_self]
    refine ⟨⟨e, he_rel⟩, Subtype.ext ?_⟩
    change asCoboundary Y k (asZeroExtendCochain hB k (asRestrict Y B k d.1) - d.1) =
      asCoboundary Y k (asZeroExtendCochain hB k (asRestrict Y B k d.1)) - c.1.1
    rw [map_sub, hd']
  · rintro ⟨β, rfl⟩
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective
      (relASCoboundarySubgroup B (Subtype.val ⁻¹' A) k) β
    rw [relASTripleConnectingHom_mk, relASCohomologyIncl_mk,
      QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
      mem_relASCoboundarySubgroup_succ_iff]
    refine ⟨⟨asZeroExtendCochain hB k b.1.1, asZeroExtendCochain_mem_rel hB hAB k b.1⟩,
      Subtype.ext ?_⟩
    change asCoboundary Y k (asZeroExtendCochain hB k b.1.1) =
      asCochainMap (ContinuousMap.id Y) (k + 1) (asCoboundary Y k (asZeroExtendCochain hB k b.1.1))
    rw [asCochainMap_id]
    rfl

/-- Naturality of the triple connecting homomorphism under a continuous map of triples
`f : C(Y₁, Y₂)` with `f '' B₁ ⊆ B₂` and `f '' A₁ ⊆ A₂`. -/
theorem relASTripleConnectingHom_natural {Y₁ : Type u} {Y₂ : Type v}
    [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    {A₁ B₁ : Set Y₁} {A₂ B₂ : Set Y₂} (hB₁ : IsClosed B₁) (hB₂ : IsClosed B₂)
    (hAB₁ : A₁ ⊆ B₁) (hAB₂ : A₂ ⊆ B₂) (f : C(Y₁, Y₂))
    (hfB : f '' B₁ ⊆ B₂) (hfA : f '' A₁ ⊆ A₂) (k : ℕ)
    (β : RelASCohomology B₂ (Subtype.val ⁻¹' A₂) k) :
    relASCohomologyMap f hfB (k + 1) (relASTripleConnectingHom hB₂ hAB₂ k β) =
      relASTripleConnectingHom hB₁ hAB₁ k
        (relASCohomologyMap
          ⟨fun b : B₁ ↦ ⟨f b.1, hfB ⟨b.1, b.2, rfl⟩⟩,
            (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
          (by rintro _ ⟨b, hb, rfl⟩; exact hfA ⟨b.1, hb, rfl⟩) k β) := by
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective
    (relASCoboundarySubgroup B₂ (Subtype.val ⁻¹' A₂) k) β
  rw [relASTripleConnectingHom_mk, relASCohomologyMap_mk, relASCohomologyMap_mk,
    relASTripleConnectingHom_mk, ← sub_eq_zero, ← map_sub, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq_zero_iff, mem_relASCoboundarySubgroup_succ_iff]
  let fB : C(B₁, B₂) := ⟨fun b ↦ ⟨f b.1, hfB ⟨b.1, b.2, rfl⟩⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let d : ASCochain Y₁ k :=
    asCochainMap f k (asZeroExtendCochain hB₂ k b.1.1) -
      asZeroExtendCochain hB₁ k (asCochainMap fB k b.1.1)
  have hd_rel : d ∈ relASCochainSubgroup Y₁ B₁ k := by
    rw [← asRestrict_eq_zero_iff_mem, map_sub, asRestrict_asZeroExtendCochain]
    have hcomp : asRestrict Y₁ B₁ k (asCochainMap f k (asZeroExtendCochain hB₂ k b.1.1)) =
        asCochainMap fB k (asRestrict Y₂ B₂ k (asZeroExtendCochain hB₂ k b.1.1)) := by
      have h1 := DFunLike.congr_fun
        (asCochainMap_comp f (⟨Subtype.val, continuous_subtype_val⟩ : C(B₁, Y₁)) k)
        (asZeroExtendCochain hB₂ k b.1.1)
      have h2 := DFunLike.congr_fun
        (asCochainMap_comp (⟨Subtype.val, continuous_subtype_val⟩ : C(B₂, Y₂)) fB k)
        (asZeroExtendCochain hB₂ k b.1.1)
      exact h1.symm.trans h2
    rw [hcomp, asRestrict_asZeroExtendCochain, sub_self]
  refine ⟨⟨d, hd_rel⟩, Subtype.ext ?_⟩
  change asCoboundary Y₁ k d =
    asCochainMap f (k + 1) (asCoboundary Y₂ k (asZeroExtendCochain hB₂ k b.1.1)) -
      asCoboundary Y₁ k (asZeroExtendCochain hB₁ k (asCochainMap fB k b.1.1))
  simp only [d, map_sub, asCoboundary_asCochainMap]

end TripleLES

section MayerVietorisAndLocalization

/-- **Mayer–Vietoris Splitting Surjection**: if `Z` is compact Hausdorff, `B₁, B₂ ⊆ Z` are
closed, and `H^{k+1}_AS(Z, B₁ ∪ B₂) = 0`, then every class in `H^k_AS(Z, B₁ ∩ B₂)` is a sum of
images from `H^k_AS(Z, B₁)` and `H^k_AS(Z, B₂)`. -/
theorem relASCohomology_mayerVietoris_surjective
    {Z : Type u} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {B₁ B₂ : Set Z} (hB₁ : IsClosed B₁) (hB₂ : IsClosed B₂) (k : ℕ)
    (hvan : Subsingleton (RelASCohomology Z (B₁ ∪ B₂) (k + 1)))
    (α : RelASCohomology Z (B₁ ∩ B₂) k) :
    ∃ (α₁ : RelASCohomology Z B₁ k) (α₂ : RelASCohomology Z B₂ k),
      relASCohomologyIncl inter_subset_left k α₁ +
        relASCohomologyIncl inter_subset_right k α₂ = α := by
  have _ : CompactSpace (B₁ ∪ B₂ : Set Z) :=
    isCompact_iff_compactSpace.mp (hB₁.union hB₂).isCompact
  let K₁ : Set (B₁ ∪ B₂ : Set Z) := Subtype.val ⁻¹' B₁
  let Z₂ : Set (B₁ ∪ B₂ : Set Z) := Subtype.val ⁻¹' B₂
  have hK₁ : IsClosed K₁ := hB₁.preimage continuous_subtype_val
  have hZ₂ : IsClosed Z₂ := hB₂.preimage continuous_subtype_val
  have hcov : Z₂ ∪ K₁ = univ := eq_univ_of_forall fun z ↦ z.2.symm
  let eB₂ : B₂ ≃ₜ Z₂ :=
    { toFun := fun b ↦ ⟨⟨b.1, Or.inr b.2⟩, b.2⟩
      invFun := fun z ↦ ⟨z.1.1, z.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let β_B₂ : RelASCohomology B₂ (Subtype.val ⁻¹' (B₁ ∩ B₂)) k :=
    relASCohomologyRestrict k α
  let fSymm : C(Z₂, B₂) := ⟨eB₂.symm, eB₂.symm.continuous⟩
  let fFwd : C(B₂, Z₂) := ⟨eB₂, eB₂.continuous⟩
  have heB₂_symm_img :
      fSymm '' (Subtype.val ⁻¹' K₁) ⊆ Subtype.val ⁻¹' (B₁ ∩ B₂) := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨hz, z.2⟩
  have heB₂_img : fFwd '' (Subtype.val ⁻¹' (B₁ ∩ B₂)) ⊆ Subtype.val ⁻¹' K₁ := by
    rintro _ ⟨b, hb, rfl⟩; exact hb.1
  let β_Z₂ : RelASCohomology Z₂ (Subtype.val ⁻¹' K₁) k :=
    relASCohomologyMap fSymm heB₂_symm_img k β_B₂
  obtain ⟨γ, hγ⟩ :=
    (relASCohomologyRestrict_bijective_of_union_eq_univ hZ₂ hK₁ hcov k).2 β_Z₂
  have hconn0 : relASTripleConnectingHom (hB₁.union hB₂) subset_union_left k γ = 0 :=
    hvan.elim _ _
  obtain ⟨α₁, hα₁⟩ :=
    (relASTriple_exact_at_BA (hB₁.union hB₂) subset_union_left k γ).mp hconn0
  have hres_eq : relASCohomologyRestrict (A := B₁ ∩ B₂) (B := B₂) k
      (relASCohomologyIncl inter_subset_left k α₁) = β_B₂ := by
    have hstep1 : relASCohomologyRestrict (A := K₁) (B := Z₂) k
        (relASCohomologyRestrict (A := B₁) (B := B₁ ∪ B₂) k α₁) = β_Z₂ := by
      rw [hα₁, hγ]
    have hcomp_lhs : relASCohomologyMap fFwd heB₂_img k
        (relASCohomologyRestrict (A := K₁) (B := Z₂) k
          (relASCohomologyRestrict (A := B₁) (B := B₁ ∪ B₂) k α₁)) =
        relASCohomologyRestrict (A := B₁ ∩ B₂) (B := B₂) k
          (relASCohomologyIncl inter_subset_left k α₁) := by
      obtain ⟨c, rfl⟩ :=
        QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup Z B₁ k) α₁
      rw [relASCohomologyRestrict_mk, relASCohomologyRestrict_mk, relASCohomologyMap_mk,
        relASCohomologyIncl_mk, relASCohomologyRestrict_mk]
      congr 1; apply Subtype.ext; apply Subtype.ext
      let iU : C((B₁ ∪ B₂ : Set Z), Z) := ⟨Subtype.val, continuous_subtype_val⟩
      let iZ₂ : C(Z₂, (B₁ ∪ B₂ : Set Z)) := ⟨Subtype.val, continuous_subtype_val⟩
      let iB₂ : C(B₂, Z) := ⟨Subtype.val, continuous_subtype_val⟩
      have h1 := DFunLike.congr_fun (asCochainMap_comp iU iZ₂ k) c.1.1
      have h2 := DFunLike.congr_fun (asCochainMap_comp (iU.comp iZ₂) fFwd k) c.1.1
      have h3 := DFunLike.congr_fun (asCochainMap_comp (ContinuousMap.id Z) iB₂ k) c.1.1
      change asCochainMap fFwd k (asCochainMap iZ₂ k (asCochainMap iU k c.1.1)) =
        asCochainMap iB₂ k (asCochainMap (ContinuousMap.id Z) k c.1.1)
      simp only [AddMonoidHom.comp_apply] at h1 h2 h3
      rw [← h1, ← h2, ← h3]; rfl
    have hcomp_rhs : relASCohomologyMap fFwd heB₂_img k β_Z₂ = β_B₂ := by
      dsimp only [β_Z₂]
      rw [← relASCohomologyMap_comp (hcomp := by
        rw [ContinuousMap.coe_comp, image_comp]
        exact (image_mono heB₂_img).trans heB₂_symm_img)]
      have hid : fSymm.comp fFwd = ContinuousMap.id B₂ := by ext b; rfl
      simpa [hid] using relASCohomologyMap_id (Z := B₂) (A := Subtype.val ⁻¹' (B₁ ∩ B₂))
        (by simp) k β_B₂
    rw [← hcomp_lhs, hstep1, hcomp_rhs]
  have hdiff0 : relASCohomologyRestrict (A := B₁ ∩ B₂) (B := B₂) k
      (α - relASCohomologyIncl inter_subset_left k α₁) = 0 := by
    rw [map_sub, hres_eq, sub_self]
  obtain ⟨α₂, hα₂⟩ := (relASTriple_exact_at_YA hB₂ inter_subset_right k _).mp hdiff0
  exact ⟨α₁, α₂, by rw [hα₂, add_sub_cancel]⟩

/-- Finite-cover Mayer–Vietoris splitting: if `Z` is compact Hausdorff with
`HasCoveringDimLE Z n`, `B ⊆ Z` is closed, `O : Fin r → Set Z` is a finite family of open sets
covering `Bᶜ`, and `α : RelASCohomology Z B n` maps to a nonzero class in `RelASCohomology Z A n`
(for `A ⊆ B`), then for some `j : Fin r`, there exists `γ : RelASCohomology Z (B ∪ (O j)ᶜ) n`
mapping to a nonzero class in `RelASCohomology Z A n`. -/
private theorem exists_fin_mayerVietoris_nonzero
    {Z : Type u} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] {n : ℕ}
    (hdim : HasCoveringDimLE Z n) {A B : Set Z} (hAB : A ⊆ B) (hB : IsClosed B)
    {r : ℕ} (O : Fin r → Set Z) (hOo : ∀ j, IsOpen (O j)) (hcov : Bᶜ ⊆ ⋃ j, O j)
    (α : RelASCohomology Z B n) (hne : relASCohomologyIncl hAB n α ≠ 0) :
    ∃ (j : Fin r) (γ : RelASCohomology Z (B ∪ (O j)ᶜ) n),
      relASCohomologyIncl (hAB.trans subset_union_left) n γ ≠ 0 := by
  induction r generalizing B with
  | zero =>
    have hBuniv : B = univ := eq_univ_of_forall fun z ↦ by
      by_contra hz
      have hmem := hcov hz
      simp at hmem
    have hsub : Subsingleton (RelASCohomology Z B n) := by
      rw [hBuniv]
      exact subsingleton_of_forall_eq 0 fun x ↦ by
        obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup Z univ n) x
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        have hc0 : c.1.1 = 0 := by
          have h1 := (asRestrict_eq_zero_iff_mem univ n c.1.1).mpr c.1.2
          have h2 : asCochainMap (ContinuousMap.id Z) n c.1.1 =
              asCochainMap ⟨fun z : Z ↦ (⟨z, mem_univ z⟩ : (univ : Set Z)),
                continuous_id.subtype_mk _⟩ n (asRestrict Z univ n c.1.1) :=
            DFunLike.congr_fun
              (asCochainMap_comp (⟨Subtype.val, continuous_subtype_val⟩ : C((univ : Set Z), Z))
                ⟨fun z : Z ↦ (⟨z, mem_univ z⟩ : (univ : Set Z)),
                  continuous_id.subtype_mk _⟩ n)
              c.1.1
          have hid : asCochainMap (ContinuousMap.id Z) n c.1.1 = c.1.1 :=
            DFunLike.congr_fun (asCochainMap_id n) c.1.1
          rw [← hid, h2, h1, map_zero]
        have : c = 0 := Subtype.ext (Subtype.ext hc0)
        rw [this]; exact (relASCoboundarySubgroup Z univ n).zero_mem
    exfalso; exact hne (by rw [hsub.elim α 0, map_zero])
  | succ r ih =>
    let B₁ : Set Z := B ∪ (O 0)ᶜ
    let B₂ : Set Z := B ∪ (⋃ j : Fin r, O j.succ)ᶜ
    have hB₁ : IsClosed B₁ := hB.union (hOo 0).isClosed_compl
    have hB₂ : IsClosed B₂ :=
      hB.union (isOpen_iUnion fun j : Fin r ↦ hOo j.succ).isClosed_compl
    have hInter : B₁ ∩ B₂ = B := by
      ext z
      simp only [B₁, B₂, mem_inter_iff, mem_union, mem_compl_iff, mem_iUnion]
      constructor
      · rintro ⟨hz | h0, hz' | hs⟩
        · exact hz
        · exact hz
        · exact hz'
        · by_contra hnotB
          obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov hnotB)
          refine Fin.cases ?_ ?_ j hj
          · exact h0
          · intro j' hj'; exact hs ⟨j', hj'⟩
      · intro hz; exact ⟨Or.inl hz, Or.inl hz⟩
    have hvan : Subsingleton (RelASCohomology Z (B₁ ∪ B₂) (n + 1)) :=
      subsingleton_relASCohomology_of_hasCoveringDimLE (hB₁.union hB₂) hdim (Nat.lt_succ_self n)
    have hα_inter : ∃ (α₁ : RelASCohomology Z B₁ n) (α₂ : RelASCohomology Z B₂ n),
        relASCohomologyIncl (subset_union_left : B ⊆ B₁) n α₁ +
          relASCohomologyIncl (subset_union_left : B ⊆ B₂) n α₂ = α := by
      obtain ⟨α₁, α₂, hsum⟩ := relASCohomology_mayerVietoris_surjective hB₁ hB₂ n hvan
        (relASCohomologyIncl hInter.subset n α)
      refine ⟨α₁, α₂, ?_⟩
      have hback := congrArg (relASCohomologyIncl hInter.symm.subset n) hsum
      rw [map_add, relASCohomologyIncl_comp, relASCohomologyIncl_comp,
        relASCohomologyIncl_comp] at hback
      have hid : relASCohomologyIncl (hInter.symm.subset.trans hInter.subset) n α = α :=
        relASCohomologyMap_id _ n α
      rwa [hid] at hback
    obtain ⟨α₁, α₂, hsum⟩ := hα_inter
    have hmap_sum :
        relASCohomologyIncl (hAB.trans subset_union_left) n α₁ +
          relASCohomologyIncl (hAB.trans subset_union_left) n α₂ =
          relASCohomologyIncl hAB n α := by
      rw [← hsum, map_add, relASCohomologyIncl_comp, relASCohomologyIncl_comp]
    by_cases h1 : relASCohomologyIncl (hAB.trans subset_union_left) n α₁ ≠ 0
    · exact ⟨0, α₁, h1⟩
    · push Not at h1
      have h2 : relASCohomologyIncl (hAB.trans subset_union_left) n α₂ ≠ 0 := by
        rw [h1, zero_add] at hmap_sum
        rwa [hmap_sum]
      have hcov' : B₂ᶜ ⊆ ⋃ j : Fin r, O j.succ := fun z hz ↦ by
        simp only [B₂, mem_compl_iff, mem_union, not_or, not_not] at hz
        exact hz.2
      obtain ⟨j, γ, hγ⟩ := ih (hAB.trans subset_union_left) hB₂ (fun j ↦ O j.succ)
        (fun j ↦ hOo j.succ) hcov' α₂ h2
      have hsub : B ∪ (O j.succ)ᶜ ⊆ B₂ ∪ (O j.succ)ᶜ :=
        union_subset_union_left _ subset_union_left
      refine ⟨j.succ, relASCohomologyIncl hsub n γ, ?_⟩
      rwa [relASCohomologyIncl_comp]

/-- **Point Localization of Top-Degree Relative Cohomology**: if `Z` is a compact metric space with
`HasCoveringDimLE Z n`, `A ⊆ Z` is closed, and `RelASCohomology Z A n` is nontrivial, then there
exist a point `p ∈ Z` and an open neighborhood `U` of `p` in `Z` such that for every open
neighborhood `V ⊆ U` of `p`, the restriction map
`RelASCohomology Z Vᶜ n →+ RelASCohomology Z Uᶜ n` is nonzero. -/
theorem exists_point_nonzero_local_relASCohomology
    {Z : Type u} [MetricSpace Z] [CompactSpace Z] {n : ℕ}
    (hdim : HasCoveringDimLE Z n) {A : Set Z} (hA : IsClosed A)
    (hnt : Nontrivial (RelASCohomology Z A n)) :
    ∃ (p : Z) (U : Set Z), IsOpen U ∧ p ∈ U ∧
      ∀ (V : Set Z), IsOpen V → p ∈ V → (hVU : V ⊆ U) →
        ∃ γ : RelASCohomology Z Vᶜ n,
          relASCohomologyIncl (compl_subset_compl.mpr hVU) n γ ≠ 0 := by
  classical
  obtain ⟨α₀, hα₀⟩ := exists_ne (0 : RelASCohomology Z A n)
  obtain ⟨W, φ, hφ_rel, hφ_coc, hWo, hAW, hφW, hα₀_eq⟩ :=
    relASCohomology_tautness hA n α₀
  obtain ⟨W₁, hW₁o, hAW₁, hW₁cl⟩ := normal_exists_closure_subset hA hWo hAW
  have hφ_rel₁ : asCochainMk φ ∈ relASCochainSubgroup Z (closure W₁) n := by
    rw [← asRestrict_eq_zero_iff_mem, asRestrict_asCochainMk, asCochainMk_eq_zero_iff,
      isLocallyZeroASCochain_iff_forall]
    intro z
    exact ⟨univ, isOpen_univ, mem_univ z, fun x _ ↦
      hφW (Subtype.val ∘ x) (by rintro _ ⟨i, rfl⟩; exact hW₁cl (x i).2)⟩
  have hφ_coc₁ : (⟨asCochainMk φ, hφ_rel₁⟩ : RelASCochain Z (closure W₁) n) ∈
      relASCocycleSubgroup Z (closure W₁) n := by
    rw [mem_relASCocycleSubgroup_iff]; ext1
    exact show asCoboundary Z n (asCochainMk φ) = 0 from congrArg Subtype.val hφ_coc
  let α₁ : RelASCohomology Z (closure W₁) n :=
    QuotientAddGroup.mk' (relASCoboundarySubgroup Z (closure W₁) n)
      ⟨⟨asCochainMk φ, hφ_rel₁⟩, hφ_coc₁⟩
  have hA_sub_cl : A ⊆ closure W₁ := hAW₁.trans subset_closure
  have hα₁_ne : relASCohomologyIncl hA_sub_cl n α₁ ≠ 0 := by
    have heq : relASCohomologyIncl hA_sub_cl n α₁ = α₀ := by
      dsimp only [α₁]
      rw [← hα₀_eq, relASCohomologyIncl_mk]
      exact congrArg _ (Subtype.ext (Subtype.ext
        (DFunLike.congr_fun (asCochainMap_id n) (asCochainMk φ))))
    rwa [heq]
  -- Construct a shrinking sequence of open sets `U_m` with `A ⊆ (U_m)ᶜ`, nonzero lift in
  -- `H^n(Z, (U_m)ᶜ)`, and `U_{m+1}` contained in a ball of radius `1 / (m + 1)`.
  let State (m : ℕ) :=
    { S : Set Z // ∃ hAS : A ⊆ Sᶜ, IsOpen S ∧
      (∃ α : RelASCohomology Z Sᶜ n, relASCohomologyIncl hAS n α ≠ 0) ∧
      (m = 0 ∨ ∃ y : Z, S ⊆ Metric.ball y (1 / (m : ℝ))) }
  have hstep : ∀ (m : ℕ) (st : State m),
      ∃ st' : State (m + 1), st'.1 ⊆ st.1 := by
    intro m ⟨S, hAS, hSo, ⟨α, hαne⟩, _⟩
    have hcomp : IsCompact (closure S) := isClosed_closure.isCompact
    have hball_cov : closure S ⊆ ⋃ y ∈ closure S, Metric.ball y (1 / ((m + 1 : ℕ) : ℝ)) :=
      fun y hy ↦ mem_biUnion hy (Metric.mem_ball_self (by positivity))
    obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hcomp.elim_finite_subcover_image
      (fun y _ ↦ Metric.isOpen_ball) hball_cov
    let tf : Finset Z := ht_fin.toFinset
    let e := tf.equivFin
    let O : Fin tf.card → Set Z := fun j ↦ Metric.ball (e.symm j).1 (1 / ((m + 1 : ℕ) : ℝ))
    have hOo : ∀ j, IsOpen (O j) := fun _ ↦ Metric.isOpen_ball
    have hcov : (Sᶜ)ᶜ ⊆ ⋃ j, O j := by
      rw [compl_compl]
      intro z hz
      obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp (ht_cov (subset_closure hz))
      have hyf : y ∈ tf := ht_fin.mem_toFinset.mpr hy
      refine mem_iUnion.mpr ⟨e ⟨y, hyf⟩, ?_⟩
      simpa [O] using hzy
    obtain ⟨j, γ, hγne⟩ := exists_fin_mayerVietoris_nonzero hdim hAS hSo.isClosed_compl O hOo
      hcov α hαne
    let S' : Set Z := S ∩ O j
    have hS'compl : S'ᶜ = Sᶜ ∪ (O j)ᶜ := compl_inter S (O j)
    have hAS' : A ⊆ S'ᶜ := by rw [hS'compl]; exact hAS.trans subset_union_left
    refine ⟨⟨S', hAS', hSo.inter (hOo j),
      ?_, Or.inr ⟨(e.symm j).1, inter_subset_right⟩⟩, inter_subset_left⟩
    refine ⟨relASCohomologyIncl (hS'compl ▸ Subset.rfl) n γ, ?_⟩
    rwa [relASCohomologyIncl_comp]
  have hcl_compl : (closure W₁)ᶜᶜ = closure W₁ := compl_compl (closure W₁)
  have hA_cl0 : A ⊆ (closure W₁)ᶜᶜ := hcl_compl.symm ▸ hA_sub_cl
  let st₀ : State 0 := ⟨(closure W₁)ᶜ, hA_cl0, isClosed_closure.isOpen_compl,
    ⟨relASCohomologyIncl (hcl_compl.le) n α₁, by
      rwa [relASCohomologyIncl_comp]⟩, Or.inl rfl⟩
  let seq : ∀ m : ℕ, State m := Nat.rec st₀ fun m st ↦ (hstep m st).choose
  have hseq_anti : Antitone (fun m ↦ closure (seq m).1) :=
    antitone_nat_of_succ_le fun m ↦ closure_mono (hstep m (seq m)).choose_spec
  have hseq_ne : ∀ m, (closure (seq m).1).Nonempty := fun m ↦ by
    obtain ⟨hAS, _, ⟨α, hαne⟩, _⟩ := (seq m).2
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, closure_empty_iff] at hemp
    have hcompl : (seq m).1ᶜ = univ := by rw [hemp, compl_empty]
    have hsub : Subsingleton (RelASCohomology Z (seq m).1ᶜ n) := by
      rw [hcompl]
      exact subsingleton_of_forall_eq 0 fun x ↦ by
        obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup Z univ n) x
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        have hc0 : c.1.1 = 0 := by
          have h1 := (asRestrict_eq_zero_iff_mem univ n c.1.1).mpr c.1.2
          let toUniv : C(Z, (univ : Set Z)) :=
            ⟨fun z : Z ↦ (⟨z, mem_univ z⟩ : (univ : Set Z)), continuous_id.subtype_mk _⟩
          have h2 : asCochainMap (ContinuousMap.id Z) n c.1.1 =
              asCochainMap toUniv n (asRestrict Z univ n c.1.1) :=
            DFunLike.congr_fun
              (asCochainMap_comp
                (⟨Subtype.val, continuous_subtype_val⟩ : C((univ : Set Z), Z))
                toUniv n)
              c.1.1
          have hid : asCochainMap (ContinuousMap.id Z) n c.1.1 = c.1.1 :=
            DFunLike.congr_fun (asCochainMap_id n) c.1.1
          rw [← hid, h2, h1, map_zero]
        have : c = 0 := Subtype.ext (Subtype.ext hc0)
        rw [this]; exact (relASCoboundarySubgroup Z univ n).zero_mem
    exact hαne (by rw [hsub.elim α 0, map_zero])
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun m ↦ closure (seq m).1) (fun m ↦ hseq_anti (Nat.le_succ m))
    hseq_ne (isClosed_closure.isCompact) (fun _ ↦ isClosed_closure)
  have hp_mem : ∀ m, p ∈ closure (seq m).1 := fun m ↦ mem_iInter.mp hp m
  have hp_notA : p ∉ A := by
    have hp0 : p ∈ closure (closure W₁)ᶜ := hp_mem 0
    have hsub : closure (closure W₁)ᶜ ⊆ W₁ᶜ :=
      closure_minimal (compl_subset_compl.mpr subset_closure) hW₁o.isClosed_compl
    exact fun hpA ↦ hsub hp0 (hAW₁ hpA)
  refine ⟨p, Aᶜ, hA.isOpen_compl, hp_notA, fun V hVo hpV hVU ↦ ?_⟩
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hVo p hpV
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  have hm1 : 0 < m + 1 := Nat.succ_pos m
  have h2m : (2 : ℝ) / ((m + 1 : ℕ) : ℝ) < ε := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hm1)]
    have h1 : 2 / ε < (m + 1 : ℕ) := hm.trans (by exact_mod_cast Nat.lt_succ_self m)
    have h2 := (div_lt_iff₀ hεpos).mp h1
    linarith
  obtain ⟨hASm, _, ⟨αm, hαmne⟩, hball_or⟩ := (seq (m + 1)).2
  obtain ⟨y, hy⟩ := hball_or.resolve_left (Nat.succ_ne_zero m)
  have hSm_sub_V : (seq (m + 1)).1 ⊆ V := fun z hz ↦ by
    apply hball
    rw [Metric.mem_ball]
    have hzy : dist z y < 1 / ((m + 1 : ℕ) : ℝ) := Metric.mem_ball.mp (hy hz)
    have hpy : dist p y ≤ 1 / ((m + 1 : ℕ) : ℝ) := by
      have hcl : closure (seq (m + 1)).1 ⊆ Metric.closedBall y (1 / ((m + 1 : ℕ) : ℝ)) :=
        closure_minimal (hy.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
      exact Metric.mem_closedBall.mp (hcl (hp_mem (m + 1)))
    have htri : dist z p ≤ dist z y + dist y p := dist_triangle z y p
    rw [dist_comm y p] at htri
    have hsum : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) + 1 / ((m + 1 : ℕ) : ℝ) =
        2 / ((m + 1 : ℕ) : ℝ) := by ring
    linarith
  have hcompl_sub : Vᶜ ⊆ (seq (m + 1)).1ᶜ := compl_subset_compl.mpr hSm_sub_V
  refine ⟨relASCohomologyIncl hcompl_sub n αm, ?_⟩
  intro h0
  apply hαmne
  have hAeq : A ⊆ (Aᶜ)ᶜ := (compl_compl A).symm.subset
  have hcomp : relASCohomologyIncl hASm n αm =
      relASCohomologyIncl hAeq n
        (relASCohomologyIncl (compl_subset_compl.mpr hVU) n
          (relASCohomologyIncl hcompl_sub n αm)) := by
    rw [relASCohomologyIncl_comp, relASCohomologyIncl_comp]
  rw [hcomp, h0, map_zero]

end MayerVietorisAndLocalization

end PaperLib

