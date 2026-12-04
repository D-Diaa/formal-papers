/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Scheme.ComponentDecomposition.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# Closed Filtrations, Noetherian Stratified Coverings, and Locally Closed Partial Decompositions

Three foundational layers of scheme-theoretic stratification theory at textbook generality, proved
unconditionally under standard Lean axioms:

1. **Strictly decreasing closed filtrations and locally closed stratifications**
   (`PaperLib.TopologicalSpace.IsClosedFiltration`, `PaperLib.TopologicalSpace.stratum`): finite
   strictly descending closed chains `Set.univ = Λ 0 ⊃ Λ 1 ⊃ ⋯ ⊃ Λ t = D`, locally closed
   pairwise-disjoint nonempty strata `stratum Λ i = Λ i.castSucc \ Λ i.succ` partitioning `Dᶜ`,
   pullback stability, and unique generic-stratum landing for maps from irreducible (and
   quasi-sober) spaces and schemes into `Dᶜ`.
2. **Noetherian inductive construction of stratified coverings**
   (`PaperLib.AlgebraicGeometry.Scheme.exists_stratified_cover_of_morphismProperty`,
   `PaperLib.AlgebraicGeometry.Scheme.exists_stratified_finite_flat_cover`,
   `PaperLib.AlgebraicGeometry.Scheme.exists_stratified_finite_flat_surjective_cover`): well-founded
   induction on `TopologicalSpace.Closeds B` over any `NoetherianSpace` scheme `B`, assembling a
   global stratified covering in any multiplicative base-change-stable morphism property via
   iterated
   fiber products.
3. **Locally closed partial decompositions**
   (`PaperLib.AlgebraicGeometry.Scheme.Hom.IsLocallyClosedPartialDecomposition`): morphisms
   `j : B' ⟶ B` out of a locally connected scheme `B'` restricting to an `IsImmersion` on each
   connected component `B'.connectedComponentsOpen c`, with immersion inclusion, connected-source
   equivalence, open immersion / isomorphism / base-change / binary-coproduct stability,
   `LocallyOfFiniteType`, and `[Nontrivial]` separation theorems over `ℚ`.

## Main definitions

* `PaperLib.TopologicalSpace.stratum`: difference stratum `Λ i.castSucc \ Λ i.succ`.
* `PaperLib.TopologicalSpace.IsClosedFiltration`: finite strictly decreasing closed filtration down
  to a closed subset `D`.
* `PaperLib.AlgebraicGeometry.Scheme.Hom.IsLocallyClosedPartialDecomposition`: morphisms out of a
  locally connected scheme restricting to a locally closed immersion on every connected component.
* `PaperLib.AlgebraicGeometry.Scheme.specRatProdToSpecRat`,
  `PaperLib.AlgebraicGeometry.Scheme.specRatPolyToSpecRat`,
  `PaperLib.AlgebraicGeometry.Scheme.affineLineOriginClosed`,
  `PaperLib.AlgebraicGeometry.Scheme.puncturedAffineLineRat`: rational separation examples over `ℚ`.

## Main results

* `PaperLib.TopologicalSpace.IsClosedFiltration.isLocallyClosed_stratum`,
  `PaperLib.TopologicalSpace.IsClosedFiltration.pairwise_disjoint_stratum`,
  `PaperLib.TopologicalSpace.IsClosedFiltration.iUnion_stratum_eq_compl`,
  `PaperLib.TopologicalSpace.IsClosedFiltration.stratum_nonempty`,
  `PaperLib.TopologicalSpace.IsClosedFiltration.closure_stratum_subset`,
  `PaperLib.TopologicalSpace.IsClosedFiltration.preimage`,
  `PaperLib.TopologicalSpace.IsClosedFiltration.existsUnique_stratum_generic_open`,
  `PaperLib.TopologicalSpace.IsClosedFiltration.existsUnique_stratum_dense_preimage`,
  `PaperLib.TopologicalSpace.IsClosedFiltration.existsUnique_stratum_genericPoint_mem`:
  basic stratum partition, pullback stability, and irreducible generic landing properties.
* `PaperLib.AlgebraicGeometry.Scheme.existsUnique_stratum_genericPoint_mem`,
  `PaperLib.AlgebraicGeometry.Scheme.existsUnique_stratum_opens`,
  `PaperLib.AlgebraicGeometry.Scheme.exists_dense_opens_image_subset_stratum`,
  `PaperLib.AlgebraicGeometry.Scheme.exists_stratified_cover_of_morphismProperty`,
  `PaperLib.AlgebraicGeometry.Scheme.exists_stratified_finite_flat_cover`,
  `PaperLib.AlgebraicGeometry.Scheme.exists_stratified_finite_flat_surjective_cover`:
  generic-stratum landing on schemes and Noetherian inductive stratified coverings.
* `PaperLib.AlgebraicGeometry.Scheme.Hom.IsLocallyClosedPartialDecomposition.of_isImmersion`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.isLocallyClosedPartialDecomposition_iff_isImmersion`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.IsLocallyClosedPartialDecomposition.of_isPullback`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.isLocallyClosedPartialDecomposition_coprod_desc_iff`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.IsLocallyClosedPartialDecomposition.locallyOfFiniteType`,
  and open-immersion / isomorphism / immersion composition invariance: permanence, base change,
  coproducts, and finite-type properties of locally closed partial decompositions.
* Rational separation and sharpness theorems over `ℚ` on `Spec (ℚ × ℚ)`, `Spec ℚ[X]`, and
  `puncturedAffineLineRat` in `PaperLib.AlgebraicGeometry.Scheme`
  (`isLocallyClosedPartialDecomposition_specRatProdToSpecRat`,
  `not_isImmersion_specRatProdToSpecRat`,
  `exists_nontrivial_isLocallyClosedPartialDecomposition_not_isImmersion`,
  `exists_nontrivial_connected_not_isLocallyClosedPartialDecomposition`,
  `isClosedFiltration_affineLine_origin`, `not_isClosedFiltration_affineLine_compl_origin`, and
  `existsUnique_stratum_puncturedAffineLine`).

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique: I. Le langage des schémas*,
  Grundlehren der Mathematischen Wissenschaften 166, Springer-Verlag, 1971, ISBN 978-3-540-05113-8.
* A. Grothendieck (with J. Dieudonné), *Éléments de géométrie algébrique. IV: Étude locale des
  schémas et des morphismes de schémas (Première partie)*, Publ. Math. Inst. Hautes Études Sci.
  **20** (1964), 101–355, doi:10.1007/BF02684747, Zbl 0136.15901.
* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer-Verlag,
  New York–Heidelberg, 1977, Ch. II, ISBN 0-387-90244-9, MR463157.
* The Stacks Project Authors, *Stacks Project*, https://stacks.math.columbia.edu (2018).

## Tags

scheme, stratification, closed filtration, Noetherian space, locally closed partial decomposition
-/

public section

open CategoryTheory Limits _root_.TopologicalSpace

namespace PaperLib

/-! ### Closed Filtrations and Locally Closed Stratifications -/

namespace TopologicalSpace

section Stratum

variable {X Y : Type*} {t : ℕ}

/-- The `i`-th difference stratum `Λ i.castSucc \ Λ i.succ` of a `(t + 1)`-step filtration
`Λ : Fin (t + 1) → Set X`. -/
@[expose]
def stratum (Λ : Fin (t + 1) → Set X) (i : Fin t) : Set X :=
  Λ i.castSucc \ Λ i.succ

/-- Membership characterization of `PaperLib.TopologicalSpace.stratum`. -/
@[simp, grind =]
theorem mem_stratum_iff {Λ : Fin (t + 1) → Set X} {i : Fin t} {x : X} :
    x ∈ stratum Λ i ↔ x ∈ Λ i.castSucc ∧ x ∉ Λ i.succ := Iff.rfl

/-- Every stratum `stratum Λ i` is contained in the closed piece `Λ i.castSucc`. -/
theorem stratum_subset (Λ : Fin (t + 1) → Set X) (i : Fin t) :
    stratum Λ i ⊆ Λ i.castSucc := Set.sdiff_subset

/-- Every stratum `stratum Λ i` is disjoint from the subsequent piece `Λ i.succ`. -/
theorem disjoint_stratum_succ (Λ : Fin (t + 1) → Set X) (i : Fin t) :
    Disjoint (stratum Λ i) (Λ i.succ) := Set.disjoint_sdiff_left

/-- Taking preimages along any function commutes with forming difference strata. -/
@[simp]
theorem preimage_stratum (f : Y → X) (Λ : Fin (t + 1) → Set X) (i : Fin t) :
    f ⁻¹' stratum Λ i = stratum (fun k ↦ f ⁻¹' Λ k) i := rfl

end Stratum

section ClosedFiltration

variable {X : Type*} [TopologicalSpace X]

/-- A finite strictly decreasing closed filtration of `X` down to a closed subset `D : Set X`:
`Set.univ = Λ 0 ⊃ Λ 1 ⊃ ⋯ ⊃ Λ t = D`. -/
def IsClosedFiltration {t : ℕ} (D : Set X) (Λ : Fin (t + 1) → Set X) : Prop :=
  Λ 0 = Set.univ ∧ Λ (Fin.last t) = D ∧ (∀ i, IsClosed (Λ i)) ∧ StrictAnti Λ

/-- Characterization of `PaperLib.TopologicalSpace.IsClosedFiltration`. -/
theorem isClosedFiltration_iff {t : ℕ} {D : Set X} {Λ : Fin (t + 1) → Set X} :
    IsClosedFiltration D Λ ↔
      Λ 0 = Set.univ ∧ Λ (Fin.last t) = D ∧ (∀ i, IsClosed (Λ i)) ∧ StrictAnti Λ := Iff.rfl

/-- The trivial `0`-stratum closed filtration of `X` down to `Set.univ`. -/
theorem isClosedFiltration_zero {D : Set X} (hD : D = Set.univ) :
    IsClosedFiltration D (fun _ : Fin 1 ↦ Set.univ) :=
  ⟨rfl, hD.symm, fun _ ↦ isClosed_univ, fun i j hij ↦ by omega⟩

/-- A proper closed subset `D ≠ Set.univ` determines a `1`-stratum closed filtration
`![Set.univ, D]`. -/
theorem isClosedFiltration_one {D : Set X} (hD : IsClosed D) (hne : D ≠ Set.univ) :
    IsClosedFiltration D ![Set.univ, D] := by
  refine ⟨rfl, rfl, fun i ↦ by fin_cases i <;> simp [hD], fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · exact (lt_irrefl _ hij).elim
  · exact Set.ssubset_univ_iff.mpr hne
  · exact absurd hij (by decide)
  · exact (lt_irrefl _ hij).elim

namespace IsClosedFiltration

variable {t : ℕ} {D : Set X} {Λ : Fin (t + 1) → Set X}

/-- The top piece `Λ 0` of a closed filtration is `Set.univ`. -/
theorem zero_eq (hΛ : IsClosedFiltration D Λ) : Λ 0 = Set.univ := hΛ.1

/-- The bottom piece `Λ (Fin.last t)` of a closed filtration is `D`. -/
theorem last_eq (hΛ : IsClosedFiltration D Λ) : Λ (Fin.last t) = D := hΛ.2.1

/-- Every piece `Λ i` of a closed filtration is closed. -/
theorem isClosed (hΛ : IsClosedFiltration D Λ) (i : Fin (t + 1)) : IsClosed (Λ i) := hΛ.2.2.1 i

/-- A closed filtration is strictly decreasing. -/
theorem strictAnti (hΛ : IsClosedFiltration D Λ) : StrictAnti Λ := hΛ.2.2.2

/-- A closed filtration is antitone. -/
theorem antitone (hΛ : IsClosedFiltration D Λ) : Antitone Λ := hΛ.strictAnti.antitone

/-- The target subset `D` of a closed filtration is closed. -/
theorem isClosed_target (hΛ : IsClosedFiltration D Λ) : IsClosed D := hΛ.last_eq ▸ hΛ.isClosed _

/-- If `i ≤ j`, then `Λ j ⊆ Λ i`. -/
theorem subset_of_le (hΛ : IsClosedFiltration D Λ) {i j : Fin (t + 1)} (hij : i ≤ j) :
    Λ j ⊆ Λ i := hΛ.antitone hij

/-- If `i < j`, then `Λ j ⊂ Λ i`. -/
theorem ssubset_of_lt (hΛ : IsClosedFiltration D Λ) {i j : Fin (t + 1)} (hij : i < j) :
    Λ j ⊂ Λ i := hΛ.strictAnti hij

/-- The target subset `D` is contained in every piece `Λ i`. -/
theorem target_subset (hΛ : IsClosedFiltration D Λ) (i : Fin (t + 1)) : D ⊆ Λ i :=
  hΛ.last_eq ▸ hΛ.subset_of_le (Fin.le_last i)

/-- Appending a strictly smaller closed subset `D' ⊂ D` extends a `t`-step closed filtration down
to `D` into a `(t + 1)`-step closed filtration down to `D'`. -/
theorem snoc (hΛ : IsClosedFiltration D Λ) {D' : Set X} (hD' : IsClosed D') (hssub : D' ⊂ D) :
    IsClosedFiltration D' (Fin.snoc Λ D') := by
  refine ⟨by simpa [Fin.snoc_castSucc] using hΛ.zero_eq, by simp [Fin.snoc_last], fun i ↦ ?_,
    fun i j hij ↦ ?_⟩
  · refine Fin.lastCases (by simpa using hD') (fun j ↦ ?_) i
    simpa [Fin.snoc_castSucc] using hΛ.isClosed j
  · revert hij
    refine Fin.lastCases (fun hij ↦ absurd hij (not_lt_of_ge (Fin.le_last j))) (fun i' ↦ ?_) i
    refine Fin.lastCases (fun _ ↦ ?_) (fun j' hij ↦ ?_) j
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]
      exact hssub.trans_subset (hΛ.target_subset i')
    · simp only [Fin.snoc_castSucc]
      exact hΛ.strictAnti (by simpa using hij)

/-- Every stratum `stratum Λ i` of a closed filtration is locally closed. -/
theorem isLocallyClosed_stratum (hΛ : IsClosedFiltration D Λ) (i : Fin t) :
    IsLocallyClosed (stratum Λ i) := by
  rw [stratum, Set.sdiff_eq]
  exact (hΛ.isClosed i.castSucc).isLocallyClosed.inter
    (hΛ.isClosed i.succ).isOpen_compl.isLocallyClosed

/-- Distinct strata of a closed filtration are pairwise disjoint. -/
theorem pairwise_disjoint_stratum (hΛ : IsClosedFiltration D Λ) :
    Pairwise (Function.onFun Disjoint (stratum Λ)) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact Set.disjoint_left.mpr fun _ hxi hxj ↦
      hxi.2 (hΛ.subset_of_le (Fin.succ_le_castSucc_iff.mpr hlt) hxj.1)
  · exact Set.disjoint_left.mpr fun _ hxi hxj ↦
      hxj.2 (hΛ.subset_of_le (Fin.succ_le_castSucc_iff.mpr hgt) hxi.1)

/-- Every stratum of a closed filtration is disjoint from the target closed subset `D`. -/
theorem disjoint_stratum_target (hΛ : IsClosedFiltration D Λ) (i : Fin t) :
    Disjoint (stratum Λ i) D :=
  Set.disjoint_left.mpr fun _ hx hD ↦ hx.2 (hΛ.target_subset i.succ hD)

/-- The strata of a closed filtration partition the complement `Dᶜ`. -/
theorem iUnion_stratum_eq_compl (hΛ : IsClosedFiltration D Λ) :
    ⋃ i : Fin t, stratum Λ i = Dᶜ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_compl_iff, mem_stratum_iff]
  refine ⟨fun ⟨i, _, hnot⟩ hxD ↦ hnot (hΛ.target_subset i.succ hxD), fun hxD ↦ ?_⟩
  -- Step 1: Take the minimal index `m` such that `x ∉ Λ m`.
  classical
  let S : Finset (Fin (t + 1)) := Finset.univ.filter fun k ↦ x ∉ Λ k
  have hS : S.Nonempty := ⟨Fin.last t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rwa [hΛ.last_eq]⟩⟩
  let m : Fin (t + 1) := S.min' hS
  have hm_not : x ∉ Λ m := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hm_ne : m ≠ 0 := fun h0 ↦ hm_not (by simp [h0, hΛ.zero_eq])
  -- Step 2: Write `m = i.succ`; minimality places `x ∈ Λ i.castSucc \ Λ i.succ`.
  obtain ⟨i, hi⟩ := Fin.eq_succ_of_ne_zero hm_ne
  refine ⟨i, ?_, hi ▸ hm_not⟩
  by_contra hnot
  have hle : m ≤ i.castSucc :=
    Finset.min'_le S i.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
  rw [hi] at hle
  exact not_lt_of_ge hle Fin.castSucc_lt_succ

/-- Every point outside `D` belongs to a unique stratum of the closed filtration. -/
theorem existsUnique_mem_stratum (hΛ : IsClosedFiltration D Λ) {x : X} (hx : x ∉ D) :
    ∃! i : Fin t, x ∈ stratum Λ i := by
  have hx' : x ∈ ⋃ i : Fin t, stratum Λ i := by rw [hΛ.iUnion_stratum_eq_compl]; exact hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx'
  exact ⟨i, hi, fun j hj ↦ by
    by_contra hne; exact Set.disjoint_left.mp (hΛ.pairwise_disjoint_stratum hne) hj hi⟩

/-- Every stratum of a strictly decreasing closed filtration is nonempty. -/
theorem stratum_nonempty (hΛ : IsClosedFiltration D Λ) (i : Fin t) :
    (stratum Λ i).Nonempty :=
  Set.nonempty_of_ssubset (hΛ.ssubset_of_lt Fin.castSucc_lt_succ)

/-- The closure of `stratum Λ i` is contained in the closed piece `Λ i.castSucc`. -/
theorem closure_stratum_subset (hΛ : IsClosedFiltration D Λ) (i : Fin t) :
    closure (stratum Λ i) ⊆ Λ i.castSucc :=
  closure_minimal (stratum_subset Λ i) (hΛ.isClosed i.castSucc)

/-- Along any function `f : Y → X`, the preimages of distinct strata are pairwise disjoint. -/
theorem pairwise_disjoint_preimage_stratum {Y : Type*} (hΛ : IsClosedFiltration D Λ) (f : Y → X) :
    Pairwise (Function.onFun Disjoint (fun i ↦ f ⁻¹' stratum Λ i)) :=
  fun _ _ h ↦ (hΛ.pairwise_disjoint_stratum h).preimage f

/-- Along any function `f : Y → X`, the preimages of the strata partition `(f ⁻¹' D)ᶜ`. -/
theorem iUnion_preimage_stratum_eq_compl {Y : Type*} (hΛ : IsClosedFiltration D Λ) (f : Y → X) :
    ⋃ i : Fin t, f ⁻¹' stratum Λ i = (f ⁻¹' D)ᶜ := by
  rw [← Set.preimage_iUnion, hΛ.iUnion_stratum_eq_compl, Set.preimage_compl]

section ContinuousPreimage

variable {Y : Type*} [TopologicalSpace Y]

/-- Pulling back a closed filtration along a continuous surjective map yields a closed filtration
down to `f ⁻¹' D`. -/
theorem preimage (hΛ : IsClosedFiltration D Λ) {f : Y → X} (hf : Continuous f)
    (hsurj : Function.Surjective f) :
    IsClosedFiltration (f ⁻¹' D) (fun i ↦ f ⁻¹' Λ i) := by
  refine ⟨by dsimp only; rw [hΛ.zero_eq, Set.preimage_univ], by dsimp only; rw [hΛ.last_eq],
    fun i ↦ (hΛ.isClosed i).preimage hf, fun i j hij ↦
      Set.ssubset_iff_subset_ne.mpr ⟨Set.preimage_mono (hΛ.subset_of_le hij.le), fun heq ↦ ?_⟩⟩
  obtain ⟨x, hxi, hxj⟩ := Set.nonempty_of_ssubset (hΛ.ssubset_of_lt hij)
  obtain ⟨y, rfl⟩ := hsurj x
  have hEq : f ⁻¹' Λ j = f ⁻¹' Λ i := heq
  exact hxj (show y ∈ f ⁻¹' Λ j by rw [hEq]; exact hxi)

/-- Along any continuous map `f : Y → X`, the preimage of every stratum is locally closed. -/
theorem isLocallyClosed_preimage_stratum (hΛ : IsClosedFiltration D Λ) {f : Y → X}
    (hf : Continuous f) (i : Fin t) :
    IsLocallyClosed (f ⁻¹' stratum Λ i) :=
  (hΛ.isLocallyClosed_stratum i).preimage hf

end ContinuousPreimage

end IsClosedFiltration

/-- Pulling back a closed filtration along a homeomorphism preserves and reflects
`IsClosedFiltration`. -/
theorem isClosedFiltration_preimage_iff {Y : Type*} [TopologicalSpace Y] {t : ℕ}
    {D : Set X} {Λ : Fin (t + 1) → Set X} (e : Y ≃ₜ X) :
    IsClosedFiltration (e ⁻¹' D) (fun i ↦ e ⁻¹' Λ i) ↔ IsClosedFiltration D Λ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.preimage e.continuous e.surjective⟩
  have h' := h.preimage e.symm.continuous e.symm.surjective
  have hD : e.symm ⁻¹' (e ⁻¹' D) = D := by ext x; simp
  have hΛ : (fun i ↦ e.symm ⁻¹' (e ⁻¹' Λ i)) = Λ := by funext i; ext x; simp
  rwa [hD, hΛ] at h'

section IrreducibleLanding

variable {C : Type*} [TopologicalSpace C] [IrreducibleSpace C]
variable {t : ℕ} {D : Set X} {Λ : Fin (t + 1) → Set X}

private lemma exists_generic_stratum_index (hΛ : IsClosedFiltration D Λ)
    {η : C → X} (hη : Continuous η) (hD : ∀ c, η c ∉ D) :
    ∃ i : Fin t,
      (∀ c, η c ∈ Λ i.castSucc) ∧ IsOpen (η ⁻¹' (Λ i.succ)ᶜ) ∧
      (η ⁻¹' (Λ i.succ)ᶜ).Nonempty ∧ η ⁻¹' stratum Λ i = η ⁻¹' (Λ i.succ)ᶜ := by
  classical
  let S : Finset (Fin (t + 1)) := Finset.univ.filter fun k ↦ ∃ c : C, η c ∉ Λ k
  obtain ⟨c₀⟩ := ‹IrreducibleSpace C›.toNonempty
  have hS : S.Nonempty := ⟨Fin.last t, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ⟨c₀, by rw [hΛ.last_eq]; exact hD c₀⟩⟩⟩
  let m : Fin (t + 1) := S.min' hS
  have hm_ex : ∃ c : C, η c ∉ Λ m := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hm_ne : m ≠ 0 := fun h0 ↦ by obtain ⟨c, hc⟩ := hm_ex; exact hc (by simp [h0, hΛ.zero_eq])
  obtain ⟨i, hi⟩ := Fin.eq_succ_of_ne_zero hm_ne
  have hcast : ∀ c : C, η c ∈ Λ i.castSucc := fun c ↦ by
    by_contra hnot
    have hle : m ≤ i.castSucc :=
      Finset.min'_le S i.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, hnot⟩⟩)
    rw [hi] at hle
    exact not_lt_of_ge hle Fin.castSucc_lt_succ
  obtain ⟨c, hc⟩ := hm_ex
  refine ⟨i, hcast, (hΛ.isClosed i.succ).isOpen_compl.preimage hη, ⟨c, hi ▸ hc⟩, ?_⟩
  ext y
  simp only [Set.mem_preimage, mem_stratum_iff, Set.mem_compl_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hcast y, h⟩⟩

/-- For a continuous map `η : C → X` from an irreducible space `C` into `Dᶜ`, there is a unique
stratum `stratum Λ i` containing the image of a nonempty open subset of `C`. -/
theorem IsClosedFiltration.existsUnique_stratum_generic_open (hΛ : IsClosedFiltration D Λ)
    {η : C → X} (hη : Continuous η) (hD : ∀ c, η c ∉ D) :
    ∃! i : Fin t, ∃ U : Set C, IsOpen U ∧ U.Nonempty ∧ η '' U ⊆ stratum Λ i := by
  obtain ⟨i, -, hopen, hne, heq⟩ := exists_generic_stratum_index hΛ hη hD
  refine ⟨i, ⟨η ⁻¹' (Λ i.succ)ᶜ, hopen, hne, heq ▸ Set.image_preimage_subset η _⟩,
    fun j ⟨V, hV, hVne, hVsub⟩ ↦ ?_⟩
  obtain ⟨c, -, hcU, hcV⟩ := PreirreducibleSpace.isPreirreducible_univ
    (η ⁻¹' (Λ i.succ)ᶜ) V hopen hV (by simpa using hne) (by simpa using hVne)
  have hci : η c ∈ stratum Λ i := by change c ∈ η ⁻¹' stratum Λ i; rw [heq]; exact hcU
  by_contra hij
  exact Set.disjoint_left.mp (hΛ.pairwise_disjoint_stratum hij) (hVsub ⟨c, hcV, rfl⟩) hci

/-- For a continuous map `η : C → X` from an irreducible space `C` into `Dᶜ`, there is a unique
stratum `stratum Λ i` whose preimage `η ⁻¹' stratum Λ i` is dense in `C`. -/
theorem IsClosedFiltration.existsUnique_stratum_dense_preimage (hΛ : IsClosedFiltration D Λ)
    {η : C → X} (hη : Continuous η) (hD : ∀ c, η c ∉ D) :
    ∃! i : Fin t, Dense (η ⁻¹' stratum Λ i) := by
  obtain ⟨i, -, hopen, hne, heq⟩ := exists_generic_stratum_index hΛ hη hD
  refine ⟨i, by dsimp only; rw [heq]; exact hopen.dense hne, fun j hj ↦ ?_⟩
  obtain ⟨c, hcU, hcj⟩ := hj.inter_open_nonempty (η ⁻¹' (Λ i.succ)ᶜ) hopen hne
  have hci : η c ∈ stratum Λ i := by change c ∈ η ⁻¹' stratum Λ i; rw [heq]; exact hcU
  by_contra hij
  exact Set.disjoint_left.mp (hΛ.pairwise_disjoint_stratum hij) hcj hci

/-- For the unique generic stratum `i` of a continuous map `η : C → X` from an irreducible space
into `Dᶜ`, the preimage `η ⁻¹' stratum Λ i` coincides with the dense open subset
`η ⁻¹' (Λ i.succ)ᶜ`. -/
theorem IsClosedFiltration.preimage_stratum_eq_preimage_compl_of_dense
    (hΛ : IsClosedFiltration D Λ) {η : C → X} (hη : Continuous η) (hD : ∀ c, η c ∉ D)
    {i : Fin t} (hi : Dense (η ⁻¹' stratum Λ i)) :
    η ⁻¹' stratum Λ i = η ⁻¹' (Λ i.succ)ᶜ ∧
      IsOpen (η ⁻¹' stratum Λ i) ∧ (η ⁻¹' stratum Λ i).Nonempty := by
  obtain ⟨j, -, hopen, hne, heq⟩ := exists_generic_stratum_index hΛ hη hD
  have hij : i = j :=
    (hΛ.existsUnique_stratum_dense_preimage hη hD).unique hi (by rw [heq]; exact hopen.dense hne)
  subst hij
  exact ⟨heq, by rwa [heq], by rwa [heq]⟩

/-- On a quasi-sober irreducible space `C`, a continuous map `η : C → X` sends `genericPoint C`
into `stratum Λ i` if and only if some nonempty open subset of `C` maps into `stratum Λ i`. -/
theorem IsClosedFiltration.genericPoint_mem_stratum_iff_exists_open [QuasiSober C]
    (hΛ : IsClosedFiltration D Λ) {η : C → X} (hη : Continuous η) (i : Fin t) :
    η (genericPoint C) ∈ stratum Λ i ↔
      ∃ U : Set C, IsOpen U ∧ U.Nonempty ∧ η '' U ⊆ stratum Λ i := by
  constructor
  · intro hmem
    have hall : ∀ c : C, η c ∈ Λ i.castSucc := fun c ↦
      ((genericPoint_spec C).mem_closed_set_iff ((hΛ.isClosed i.castSucc).preimage hη)).mp
        hmem.1 (Set.mem_univ c)
    refine ⟨η ⁻¹' (Λ i.succ)ᶜ, (hΛ.isClosed i.succ).isOpen_compl.preimage hη,
      ⟨genericPoint C, hmem.2⟩, fun _ ⟨c, hc, hce⟩ ↦ hce ▸ ⟨hall c, hc⟩⟩
  · rintro ⟨U, hU, hUne, hUsub⟩
    exact hUsub ⟨genericPoint C, ((genericPoint_spec C).mem_open_set_iff hU).mpr
      (by simpa using hUne), rfl⟩

/-- On a quasi-sober irreducible space `C`, a continuous map `η : C → X` landing in `Dᶜ` sends
`genericPoint C` into a unique stratum `stratum Λ i`. -/
theorem IsClosedFiltration.existsUnique_stratum_genericPoint_mem [QuasiSober C]
    (hΛ : IsClosedFiltration D Λ) {η : C → X} (hη : Continuous η) (hD : ∀ c, η c ∉ D) :
    ∃! i : Fin t, η (genericPoint C) ∈ stratum Λ i := by
  simpa only [← hΛ.genericPoint_mem_stratum_iff_exists_open hη] using
    hΛ.existsUnique_stratum_generic_open hη hD

end IrreducibleLanding

end ClosedFiltration

end TopologicalSpace

/-! ### Generic-Point Landing and Noetherian Stratified Coverings on Schemes -/

namespace AlgebraicGeometry.Scheme

open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme
open PaperLib.TopologicalSpace

universe u

section GenericStratumScheme

variable {C X : Scheme.{u}} [IrreducibleSpace C] {t : ℕ} {D : Set X} {Λ : Fin (t + 1) → Set X}

/-- For a morphism `η : C ⟶ X` from an irreducible scheme `C` landing in `Dᶜ`, the generic point
`genericPoint C` maps into a unique stratum `stratum Λ i`. -/
theorem existsUnique_stratum_genericPoint_mem (hΛ : IsClosedFiltration D Λ)
    (η : C ⟶ X) (hD : ∀ c : C, η c ∉ D) :
    ∃! i : Fin t, η (genericPoint C) ∈ stratum Λ i :=
  hΛ.existsUnique_stratum_genericPoint_mem η.continuous hD

/-- For a morphism `η : C ⟶ X` from an irreducible scheme `C`, `η (genericPoint C)` lies in
`stratum Λ i` if and only if some nonempty open subscheme `U : C.Opens` maps into `stratum Λ i`. -/
theorem genericPoint_mem_stratum_iff_exists_opens (hΛ : IsClosedFiltration D Λ)
    (η : C ⟶ X) (i : Fin t) :
    η (genericPoint C) ∈ stratum Λ i ↔
      ∃ U : C.Opens, (U : Set C).Nonempty ∧ η '' (U : Set C) ⊆ stratum Λ i := by
  rw [hΛ.genericPoint_mem_stratum_iff_exists_open η.continuous i]
  exact ⟨fun ⟨U, hU, hne, hsub⟩ ↦ ⟨⟨U, hU⟩, hne, hsub⟩,
    fun ⟨U, hne, hsub⟩ ↦ ⟨U, U.isOpen, hne, hsub⟩⟩

/-- For a morphism `η : C ⟶ X` from an irreducible scheme `C` landing in `Dᶜ`, there exists a
unique stratum `stratum Λ i` receiving a nonempty open subscheme `U : C.Opens`. -/
theorem existsUnique_stratum_opens (hΛ : IsClosedFiltration D Λ)
    (η : C ⟶ X) (hD : ∀ c : C, η c ∉ D) :
    ∃! i : Fin t, ∃ U : C.Opens, (U : Set C).Nonempty ∧ η '' (U : Set C) ⊆ stratum Λ i := by
  simpa only [← genericPoint_mem_stratum_iff_exists_opens hΛ η] using
    existsUnique_stratum_genericPoint_mem hΛ η hD

/-- For a morphism `η : C ⟶ X` from an irreducible scheme `C` landing in `Dᶜ`, the unique stratum
containing `η (genericPoint C)` receives a dense nonempty open subscheme `U : C.Opens`. -/
theorem exists_dense_opens_image_subset_stratum (hΛ : IsClosedFiltration D Λ)
    (η : C ⟶ X) (hD : ∀ c : C, η c ∉ D) :
    ∃ i : Fin t, η (genericPoint C) ∈ stratum Λ i ∧
      ∃ U : C.Opens, (U : Set C).Nonempty ∧ Dense (U : Set C) ∧
        η '' (U : Set C) ⊆ stratum Λ i := by
  obtain ⟨i, hi, -⟩ := hΛ.existsUnique_stratum_dense_preimage η.continuous hD
  obtain ⟨_, hopen, hne⟩ := hΛ.preimage_stratum_eq_preimage_compl_of_dense η.continuous hD hi
  exact ⟨i, (hΛ.genericPoint_mem_stratum_iff_exists_open η.continuous i).mpr
    ⟨η ⁻¹' stratum Λ i, hopen, hne, Set.image_preimage_subset η _⟩,
    ⟨η ⁻¹' stratum Λ i, hopen⟩, hne, hi, Set.image_preimage_subset η _⟩

end GenericStratumScheme

section NoetherianStratifiedCover

private lemma strictAnti_finCons {X : Type*} {t : ℕ} {Z : Set X} {Λ : Fin (t + 1) → Set X}
    (hΛ : StrictAnti Λ) (hZ : Λ 0 ⊂ Z) :
    StrictAnti (Fin.cons Z Λ : Fin (t + 2) → Set X) := by
  intro a b hab
  revert hab
  refine Fin.cases (Fin.cases (fun hab ↦ (lt_irrefl _ hab).elim) (fun j _ ↦ by
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact Set.ssubset_of_subset_of_ssubset (hΛ.antitone (Fin.zero_le j)) hZ) b)
    (fun i ↦ Fin.cases (fun hab ↦ absurd hab (Fin.not_lt_zero _)) (fun j hab ↦ by
      simp only [Fin.cons_succ]; exact hΛ (Fin.succ_lt_succ_iff.mp hab)) b) a

/-- General Noetherian inductive construction of stratified coverings in any multiplicative,
base-change-stable morphism property `M` of schemes.

Given a `NoetherianSpace` scheme `B`, a closed subset `D : Set B`, and a predicate `P` on subsets
of `B` and `B`-schemes that is stable under precomposition by morphisms in `M`, if every closed
subset `Λ` strictly containing `D` admits a strictly smaller closed subset `Λ'` containing `D` and
a covering `σ_step : W ⟶ B` in `M` satisfying `P (Λ \ Λ') σ_step`, then there exist a closed
filtration `IsClosedFiltration D Λ` and a single covering `σ : V ⟶ B` in `M` satisfying
`P (stratum Λ i) σ` on every stratum simultaneously. -/
theorem exists_stratified_cover_of_morphismProperty
    {B : Scheme.{u}} [NoetherianSpace B] {D : Set B} (hD : IsClosed D)
    (M : MorphismProperty Scheme.{u}) [M.IsMultiplicative] [M.IsStableUnderBaseChange]
    (P : Set B → ∀ {V : Scheme.{u}}, (V ⟶ B) → Prop)
    (hP : ∀ {S : Set B} {V V' : Scheme.{u}} {σ : V ⟶ B} (g : V' ⟶ V),
      M g → P S σ → P S (g ≫ σ))
    (hstep : ∀ Λ : Set B, IsClosed Λ → D ⊂ Λ →
      ∃ (Λ' : Set B) (W : Scheme.{u}) (σ : W ⟶ B),
        IsClosed Λ' ∧ D ⊆ Λ' ∧ Λ' ⊂ Λ ∧ M σ ∧ P (Λ \ Λ') σ) :
    ∃ (t : ℕ) (Λ : Fin (t + 1) → Set B) (V : Scheme.{u}) (σ : V ⟶ B),
      IsClosedFiltration D Λ ∧ M σ ∧ ∀ i : Fin t, P (stratum Λ i) σ := by
  -- Step 1: Prove the general statement for every closed `Z ⊇ D` by Noetherian induction.
  have hind : ∀ Z : Closeds B, D ⊆ (Z : Set B) →
      ∃ (t : ℕ) (Λ : Fin (t + 1) → Set B) (V : Scheme.{u}) (σ : V ⟶ B),
        Λ 0 = (Z : Set B) ∧ Λ (Fin.last t) = D ∧ (∀ i, IsClosed (Λ i)) ∧
        StrictAnti Λ ∧ M σ ∧ ∀ i : Fin t, P (stratum Λ i) σ := fun Z ↦ by
    refine WellFoundedLT.induction (motive := fun Z : Closeds B ↦ D ⊆ (Z : Set B) →
      ∃ (t : ℕ) (Λ : Fin (t + 1) → Set B) (V : Scheme.{u}) (σ : V ⟶ B),
        Λ 0 = (Z : Set B) ∧ Λ (Fin.last t) = D ∧ (∀ i, IsClosed (Λ i)) ∧
        StrictAnti Λ ∧ M σ ∧ ∀ i : Fin t, P (stratum Λ i) σ) Z fun Z ih hDZ ↦ ?_
    by_cases hEq : (Z : Set B) = D
    · exact ⟨0, fun _ ↦ D, B, 𝟙 B, hEq.symm, rfl, fun _ ↦ hD, fun i j hij ↦ by omega,
        M.id_mem B, fun i ↦ Fin.elim0 i⟩
    · -- Step 2: Combine a single step `Z \ Z'` with the inductive chain on `Z'` via pullback.
      obtain ⟨Z', W, σ₁, hZ'_closed, hDZ', hZ'_ssub, hM₁, hP₁⟩ :=
        hstep (Z : Set B) Z.isClosed (Set.ssubset_iff_subset_ne.mpr ⟨hDZ, Ne.symm hEq⟩)
      obtain ⟨t', Λ', V', σ₂, hΛ'0, hΛ'last, hΛ'closed, hΛ'strict, hM₂, hP₂⟩ :=
        ih ⟨Z', hZ'_closed⟩ hZ'_ssub hDZ'
      let p₁ : Limits.pullback σ₁ σ₂ ⟶ W := Limits.pullback.fst σ₁ σ₂
      let p₂ : Limits.pullback σ₁ σ₂ ⟶ V' := Limits.pullback.snd σ₁ σ₂
      have hMp₁ : M p₁ := MorphismProperty.pullback_fst σ₁ σ₂ hM₂
      have hMp₂ : M p₂ := MorphismProperty.pullback_snd σ₁ σ₂ hM₁
      refine ⟨t' + 1, Fin.cons (Z : Set B) Λ', Limits.pullback σ₁ σ₂, p₁ ≫ σ₁,
        Fin.cons_zero _ _, by rw [← Fin.succ_last, Fin.cons_succ]; exact hΛ'last,
        fun i ↦ Fin.cases Z.isClosed hΛ'closed i,
        strictAnti_finCons hΛ'strict (hΛ'0 ▸ hZ'_ssub), M.comp_mem p₁ σ₁ hMp₁ hM₁, fun i ↦ ?_⟩
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · change P ((Z : Set B) \ Λ' 0) (p₁ ≫ σ₁)
        rw [hΛ'0]; exact hP p₁ hMp₁ hP₁
      · change P (stratum Λ' j) (p₁ ≫ σ₁)
        rw [Limits.pullback.condition]; exact hP p₂ hMp₂ (hP₂ j)
  -- Step 3: Specialize to `Z = ⊤` (`Set.univ`).
  obtain ⟨t, Λ, V, σ, h0, hlast, hclosed, hstrict, hMσ, hPσ⟩ := hind ⊤ (Set.subset_univ D)
  exact ⟨t, Λ, V, σ, ⟨h0, hlast, hclosed, hstrict⟩, hMσ, hPσ⟩

/-- Noetherian inductive construction of a stratified finite flat covering over any
`NoetherianSpace` scheme `B`: if every closed subset `Λ ⊃ D` admits a strictly smaller closed
subset `Λ' ⊇ D` and a finite flat morphism `σ_step : W ⟶ B` satisfying a pullback-stable predicate
`P` on `Λ \ Λ'`, then there exist a strictly decreasing closed filtration `IsClosedFiltration D Λ`
and a single finite flat morphism `σ : V ⟶ B` satisfying `P` on every stratum. -/
theorem exists_stratified_finite_flat_cover
    {B : Scheme.{u}} [NoetherianSpace B] {D : Set B} (hD : IsClosed D)
    (P : Set B → ∀ {V : Scheme.{u}}, (V ⟶ B) → Prop)
    (hP : ∀ {S : Set B} {V V' : Scheme.{u}} {σ : V ⟶ B} (g : V' ⟶ V),
      [IsFinite g] → [Flat g] → P S σ → P S (g ≫ σ))
    (hstep : ∀ Λ : Set B, IsClosed Λ → D ⊂ Λ →
      ∃ (Λ' : Set B) (W : Scheme.{u}) (σ : W ⟶ B),
        IsClosed Λ' ∧ D ⊆ Λ' ∧ Λ' ⊂ Λ ∧ IsFinite σ ∧ Flat σ ∧ P (Λ \ Λ') σ) :
    ∃ (t : ℕ) (Λ : Fin (t + 1) → Set B) (V : Scheme.{u}) (σ : V ⟶ B),
      IsClosedFiltration D Λ ∧ IsFinite σ ∧ Flat σ ∧ ∀ i : Fin t, P (stratum Λ i) σ := by
  let M : MorphismProperty Scheme.{u} := (@IsFinite ⊓ @Flat : MorphismProperty Scheme.{u})
  have : M.IsMultiplicative := MorphismProperty.IsMultiplicative.inf
  have : M.IsStableUnderBaseChange := MorphismProperty.IsStableUnderBaseChange.inf
  obtain ⟨t, Λ, V, σ, hΛ, ⟨hfin, hflat⟩, hPσ⟩ :=
    exists_stratified_cover_of_morphismProperty hD M P
      (fun g hg hS ↦ @hP _ _ _ _ g hg.1 hg.2 hS)
      (fun Λ hΛc hDΛ ↦ by
        obtain ⟨Λ', W, σ, h1, h2, h3, h4, h5, h6⟩ := hstep Λ hΛc hDΛ
        exact ⟨Λ', W, σ, h1, h2, h3, ⟨h4, h5⟩, h6⟩)
  exact ⟨t, Λ, V, σ, hΛ, hfin, hflat, hPσ⟩

/-- Surjective variant of `exists_stratified_finite_flat_cover`: when every inductive step produces
a finite flat surjective covering `σ_step : W ⟶ B`, the resulting global stratified covering
`σ : V ⟶ B` is finite, flat, and surjective. -/
theorem exists_stratified_finite_flat_surjective_cover
    {B : Scheme.{u}} [NoetherianSpace B] {D : Set B} (hD : IsClosed D)
    (P : Set B → ∀ {V : Scheme.{u}}, (V ⟶ B) → Prop)
    (hP : ∀ {S : Set B} {V V' : Scheme.{u}} {σ : V ⟶ B} (g : V' ⟶ V),
      [IsFinite g] → [Flat g] → [Surjective g] → P S σ → P S (g ≫ σ))
    (hstep : ∀ Λ : Set B, IsClosed Λ → D ⊂ Λ →
      ∃ (Λ' : Set B) (W : Scheme.{u}) (σ : W ⟶ B),
        IsClosed Λ' ∧ D ⊆ Λ' ∧ Λ' ⊂ Λ ∧ IsFinite σ ∧ Flat σ ∧ Surjective σ ∧
          P (Λ \ Λ') σ) :
    ∃ (t : ℕ) (Λ : Fin (t + 1) → Set B) (V : Scheme.{u}) (σ : V ⟶ B),
      IsClosedFiltration D Λ ∧ IsFinite σ ∧ Flat σ ∧ Surjective σ ∧
        ∀ i : Fin t, P (stratum Λ i) σ := by
  let M₁ : MorphismProperty Scheme.{u} := (@IsFinite ⊓ @Flat : MorphismProperty Scheme.{u})
  have : M₁.IsMultiplicative := MorphismProperty.IsMultiplicative.inf
  have : M₁.IsStableUnderBaseChange := MorphismProperty.IsStableUnderBaseChange.inf
  let M : MorphismProperty Scheme.{u} := (M₁ ⊓ @Surjective : MorphismProperty Scheme.{u})
  have : M.IsMultiplicative := MorphismProperty.IsMultiplicative.inf
  have : M.IsStableUnderBaseChange := MorphismProperty.IsStableUnderBaseChange.inf
  obtain ⟨t, Λ, V, σ, hΛ, ⟨⟨hfin, hflat⟩, hsurj⟩, hPσ⟩ :=
    exists_stratified_cover_of_morphismProperty hD M P
      (fun g hg hS ↦ @hP _ _ _ _ g hg.1.1 hg.1.2 hg.2 hS)
      (fun Λ hΛc hDΛ ↦ by
        obtain ⟨Λ', W, σ, h1, h2, h3, h4, h5, h6, h7⟩ := hstep Λ hΛc hDΛ
        exact ⟨Λ', W, σ, h1, h2, h3, ⟨⟨h4, h5⟩, h6⟩, h7⟩)
  exact ⟨t, Λ, V, σ, hΛ, hfin, hflat, hsurj, hPσ⟩

end NoetherianStratifiedCover

/-! ### Locally Closed Partial Decompositions -/

/-- An open subscheme of a locally connected scheme is locally connected (scoped in
`PaperLib.AlgebraicGeometry.Scheme` to avoid adding an orphan global instance on Mathlib types). -/
scoped instance instLocallyConnectedSpaceOpens {X : Scheme.{u}} [LocallyConnectedSpace X]
    (U : X.Opens) : LocallyConnectedSpace (U : Scheme.{u}) :=
  U.isOpen.locallyConnectedSpace

private lemma exists_isOpen_isConnected_of_openImmersion
    {W Z : Scheme.{u}} [LocallyConnectedSpace W] (u : W ⟶ Z) [IsOpenImmersion u]
    {z : Z} {U : Set Z} (hU : U ∈ nhds z) {w : W} (hw : u w = z) :
    ∃ V ⊆ U, IsOpen V ∧ z ∈ V ∧ _root_.IsConnected V := by
  have hpre : u ⁻¹' U ∈ nhds w := u.continuous.continuousAt (hw.symm ▸ hU)
  obtain ⟨V, hVU, hVopen, hwV, hVconn⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp ‹LocallyConnectedSpace W› w _ hpre
  exact ⟨u '' V, Set.image_subset_iff.mpr hVU, u.isOpenEmbedding.isOpenMap _ hVopen,
    ⟨w, hwV, hw⟩, hVconn.image _ u.continuous.continuousOn⟩

/-- The binary coproduct of two locally connected schemes is locally connected (scoped in
`PaperLib.AlgebraicGeometry.Scheme` to avoid adding an orphan global instance on Mathlib types). -/
scoped instance instLocallyConnectedSpaceCoprod (X Y : Scheme.{u})
    [LocallyConnectedSpace X] [LocallyConnectedSpace Y] :
    LocallyConnectedSpace (X ⨿ Y : Scheme.{u}) := by
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  intro z U hU
  obtain ⟨s, hs⟩ := (coprodMk X Y).surjective z
  cases s with
  | inl x =>
    exact exists_isOpen_isConnected_of_openImmersion (coprod.inl : X ⟶ X ⨿ Y) hU
      (by simpa only [coprodMk_inl] using hs)
  | inr y =>
    exact exists_isOpen_isConnected_of_openImmersion (coprod.inr : Y ⟶ X ⨿ Y) hU
      (by simpa only [coprodMk_inr] using hs)

private lemma connectedComponentsOpen_le_preimage
    {X Y : Scheme.{u}} [LocallyConnectedSpace Y] (f : X ⟶ Y)
    (V : X.Opens) [ConnectedSpace (V : Scheme.{u})] (x : (V : Scheme.{u})) :
    V ≤ f ⁻¹ᵁ Y.connectedComponentsOpen (f (V.ι x)) := by
  intro y hy
  have hconn : _root_.IsConnected (Set.range (V.ι ≫ f)) :=
    Set.image_univ (f := (V.ι ≫ f)) ▸
      _root_.isConnected_univ.image _ (V.ι ≫ f).continuous.continuousOn
  have hmem : f (V.ι x) ∈ Set.range (V.ι ≫ f) := ⟨x, rfl⟩
  have hy_mem : f y ∈ Set.range (V.ι ≫ f) := ⟨⟨y, hy⟩, rfl⟩
  change f y ∈ (Y.connectedComponentsOpen (f (V.ι x)) : Set Y)
  simpa only [connectedComponentsOpen_mk, coe_connectedComponentOpen] using
    hconn.isPreconnected.subset_connectedComponent hmem hy_mem

namespace Hom

section LocallyClosedPartialDecomposition

/-- A morphism `j : B' ⟶ B` out of a locally connected scheme `B'` is a *locally closed partial
decomposition* if its restriction `(B'.connectedComponentsOpen c).ι ≫ j` to every connected
component `c : ConnectedComponents B'` is a locally closed immersion (`IsImmersion`). -/
class IsLocallyClosedPartialDecomposition {B' B : Scheme.{u}} [LocallyConnectedSpace B']
    (j : B' ⟶ B) : Prop where
  /-- Restriction of `j` to each connected component `B'.connectedComponentsOpen c` is a locally
  closed immersion. -/
  isImmersion_comp (c : ConnectedComponents B') :
    IsImmersion ((B'.connectedComponentsOpen c).ι ≫ j)

/-- Characterization of `PaperLib.AlgebraicGeometry.Scheme.Hom.IsLocallyClosedPartialDecomposition`
componentwise as locally closed immersions. -/
theorem isLocallyClosedPartialDecomposition_iff {B' B : Scheme.{u}} [LocallyConnectedSpace B']
    {j : B' ⟶ B} :
    IsLocallyClosedPartialDecomposition j ↔
      ∀ c : ConnectedComponents B', IsImmersion ((B'.connectedComponentsOpen c).ι ≫ j) :=
  ⟨fun h ↦ h.isImmersion_comp, fun h ↦ ⟨h⟩⟩

/-- Every locally closed immersion (and hence every open immersion, closed immersion, and
isomorphism) out of a locally connected scheme is a locally closed partial decomposition. -/
instance (priority := 900) IsLocallyClosedPartialDecomposition.of_isImmersion
    {B' B : Scheme.{u}} [LocallyConnectedSpace B'] (j : B' ⟶ B) [IsImmersion j] :
    IsLocallyClosedPartialDecomposition j :=
  ⟨fun _ ↦ inferInstance⟩

/-- On a connected locally connected source `B'`, a morphism `j : B' ⟶ B` is a locally closed
partial decomposition if and only if it is an immersion. -/
theorem isLocallyClosedPartialDecomposition_iff_isImmersion {B' B : Scheme.{u}}
    [LocallyConnectedSpace B'] [ConnectedSpace B'] (j : B' ⟶ B) :
    IsLocallyClosedPartialDecomposition j ↔ IsImmersion j := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  obtain ⟨x⟩ := ‹ConnectedSpace B'›.toNonempty
  have hcomp : IsImmersion ((B'.connectedComponentsOpen x).ι ≫ j) := h.isImmersion_comp x
  have htop : B'.connectedComponentsOpen x = ⊤ := Opens.ext <| Set.ext fun y ↦ by
    simp only [coe_connectedComponentsOpen, Opens.coe_top, Set.mem_preimage,
      Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  have hiso : IsIso (B'.connectedComponentsOpen x).ι := by
    rw [htop, ← Scheme.topIso_hom]; exact inferInstance
  rw [← IsIso.inv_hom_id_assoc (B'.connectedComponentsOpen x).ι j]
  exact inferInstance

/-- Precomposition by any open immersion `u : U ⟶ B'` preserves locally closed partial
decompositions. -/
theorem IsLocallyClosedPartialDecomposition.of_comp_isOpenImmersion
    {U B' B : Scheme.{u}} [LocallyConnectedSpace U] [LocallyConnectedSpace B']
    (u : U ⟶ B') [IsOpenImmersion u] (j : B' ⟶ B) [hj : IsLocallyClosedPartialDecomposition j] :
    IsLocallyClosedPartialDecomposition (u ≫ j) := by
  refine ⟨fun c ↦ ?_⟩
  let V : U.Opens := U.connectedComponentsOpen c
  obtain ⟨x⟩ := (U.connectedSpace_connectedComponentsOpen c).toNonempty
  let W : B'.Opens := B'.connectedComponentsOpen (u (V.ι x))
  have hle : V ≤ u ⁻¹ᵁ W := connectedComponentsOpen_le_preimage u V x
  have hsub : Set.range (V.ι ≫ u) ⊆ Set.range W.ι := by
    rw [Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    exact hle y.2
  let l : (V : Scheme.{u}) ⟶ (W : Scheme.{u}) := IsOpenImmersion.lift W.ι (V.ι ≫ u) hsub
  have hl : l ≫ W.ι = V.ι ≫ u := IsOpenImmersion.lift_fac W.ι (V.ι ≫ u) hsub
  have : IsImmersion l := by
    have : IsImmersion (l ≫ W.ι) := hl.symm ▸ inferInstance
    exact IsImmersion.of_comp l W.ι
  have : IsImmersion (W.ι ≫ j) := hj.isImmersion_comp (u (V.ι x))
  rw [show V.ι ≫ (u ≫ j) = l ≫ (W.ι ≫ j) by rw [← Category.assoc, ← hl, Category.assoc]]
  exact inferInstance

/-- Precomposition by an isomorphism preserves and reflects locally closed partial
decompositions. -/
theorem isLocallyClosedPartialDecomposition_comp_iff_of_isIso_left
    {B'' B' B : Scheme.{u}} [LocallyConnectedSpace B''] [LocallyConnectedSpace B']
    (e : B'' ⟶ B') [IsIso e] (j : B' ⟶ B) :
    IsLocallyClosedPartialDecomposition (e ≫ j) ↔ IsLocallyClosedPartialDecomposition j := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ IsLocallyClosedPartialDecomposition.of_comp_isOpenImmersion e j⟩
  simpa only [IsIso.inv_hom_id_assoc] using
    IsLocallyClosedPartialDecomposition.of_comp_isOpenImmersion (inv e) (e ≫ j)

/-- Restricting a locally closed partial decomposition to any connected component
`B'.connectedComponentsOpen c` yields a locally closed partial decomposition (in fact an
immersion). -/
theorem IsLocallyClosedPartialDecomposition.connectedComponentsOpen_iota_comp
    {B' B : Scheme.{u}} [LocallyConnectedSpace B'] (j : B' ⟶ B)
    [IsLocallyClosedPartialDecomposition j] (c : ConnectedComponents B') :
    IsLocallyClosedPartialDecomposition ((B'.connectedComponentsOpen c).ι ≫ j) :=
  IsLocallyClosedPartialDecomposition.of_comp_isOpenImmersion (B'.connectedComponentsOpen c).ι j

/-- Postcomposition of a locally closed partial decomposition with an immersion is again a
locally closed partial decomposition. -/
theorem IsLocallyClosedPartialDecomposition.comp_of_isImmersion
    {B' B C : Scheme.{u}} [LocallyConnectedSpace B'] (j : B' ⟶ B) (g : B ⟶ C)
    [hj : IsLocallyClosedPartialDecomposition j] [IsImmersion g] :
    IsLocallyClosedPartialDecomposition (j ≫ g) :=
  ⟨fun c ↦ by
    have : IsImmersion ((B'.connectedComponentsOpen c).ι ≫ j) := hj.isImmersion_comp c
    rw [← Category.assoc]; exact inferInstance⟩

/-- If `j ≫ g` is a locally closed partial decomposition, then so is `j`. -/
theorem IsLocallyClosedPartialDecomposition.of_comp
    {B' B C : Scheme.{u}} [LocallyConnectedSpace B'] (j : B' ⟶ B) (g : B ⟶ C)
    [hjg : IsLocallyClosedPartialDecomposition (j ≫ g)] :
    IsLocallyClosedPartialDecomposition j :=
  ⟨fun c ↦ by
    have : IsImmersion (((B'.connectedComponentsOpen c).ι ≫ j) ≫ g) := by
      rw [Category.assoc]; exact hjg.isImmersion_comp c
    exact IsImmersion.of_comp _ g⟩

/-- Postcomposition with an immersion preserves and reflects locally closed partial
decompositions. -/
theorem isLocallyClosedPartialDecomposition_comp_iff_of_isImmersion
    {B' B C : Scheme.{u}} [LocallyConnectedSpace B'] (j : B' ⟶ B) (g : B ⟶ C) [IsImmersion g] :
    IsLocallyClosedPartialDecomposition (j ≫ g) ↔ IsLocallyClosedPartialDecomposition j :=
  ⟨fun _ ↦ IsLocallyClosedPartialDecomposition.of_comp j g,
    fun _ ↦ IsLocallyClosedPartialDecomposition.comp_of_isImmersion j g⟩

/-- Locally closed partial decompositions are stable under base change (whenever the pullback is
locally connected). -/
theorem IsLocallyClosedPartialDecomposition.of_isPullback
    {P B' T B : Scheme.{u}} [LocallyConnectedSpace P] [LocallyConnectedSpace B']
    {p₁ : P ⟶ B'} {p₂ : P ⟶ T} {j : B' ⟶ B} {f : T ⟶ B}
    (H : IsPullback p₁ p₂ j f) [hj : IsLocallyClosedPartialDecomposition j] :
    IsLocallyClosedPartialDecomposition p₂ := by
  refine ⟨fun c ↦ ?_⟩
  let V : P.Opens := P.connectedComponentsOpen c
  obtain ⟨x⟩ := (P.connectedSpace_connectedComponentsOpen c).toNonempty
  let W : B'.Opens := B'.connectedComponentsOpen (p₁ (V.ι x))
  have hle : V ≤ p₁ ⁻¹ᵁ W := connectedComponentsOpen_le_preimage p₁ V x
  have hpb : IsPullback (p₁ ∣_ W) ((p₁ ⁻¹ᵁ W).ι ≫ p₂) (W.ι ≫ j) f :=
    (isPullback_morphismRestrict p₁ W).paste_vert H
  have : IsImmersion ((p₁ ⁻¹ᵁ W).ι ≫ p₂) :=
    MorphismProperty.of_isPullback hpb (hj.isImmersion_comp (p₁ (V.ι x)))
  rw [show V.ι ≫ p₂ = P.homOfLE hle ≫ ((p₁ ⁻¹ᵁ W).ι ≫ p₂) by rw [← Category.assoc, homOfLE_ι]]
  exact inferInstance

/-- Every locally closed partial decomposition is locally of finite type. -/
theorem IsLocallyClosedPartialDecomposition.locallyOfFiniteType
    {B' B : Scheme.{u}} [LocallyConnectedSpace B'] (j : B' ⟶ B)
    [hj : IsLocallyClosedPartialDecomposition j] :
    LocallyOfFiniteType j := by
  have : IsZariskiLocalAtSource (@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType.{u})
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType.{u})
    B'.connectedComponentsOpenCover]
  intro c
  have : IsImmersion ((B'.connectedComponentsOpen c).ι ≫ j) := hj.isImmersion_comp c
  exact (inferInstance : LocallyOfFiniteType ((B'.connectedComponentsOpen c).ι ≫ j))

private lemma isClopen_image_coprodMk {X₁ X₂ : Scheme.{u}} {S : Set (X₁ ⊕ X₂)}
    (hS : IsClopen S) : IsClopen ((coprodMk X₁ X₂) '' S) :=
  ⟨(coprodMk X₁ X₂).isClosed_image.mpr hS.isClosed, (coprodMk X₁ X₂).isOpen_image.mpr hS.isOpen⟩

private lemma isImmersion_of_lift_clopen_summand
    {W Z B : Scheme.{u}} [LocallyConnectedSpace W] [LocallyConnectedSpace Z]
    {V : Z.Opens} [ConnectedSpace (V : Scheme.{u})]
    {f : Z ⟶ B} {g : W ⟶ B} (u : W ⟶ Z) [IsOpenImmersion u]
    [IsLocallyClosedPartialDecomposition g] (hu_comp : u ≫ f = g)
    (hclopen : IsClopen (Set.range u)) (hmeet : (Set.range V.ι ∩ Set.range u).Nonempty) :
    IsImmersion (V.ι ≫ f) := by
  obtain ⟨z, hzV, hzu⟩ := hmeet
  have hVconn : _root_.IsConnected (Set.range V.ι) :=
    Set.image_univ (f := V.ι) ▸ _root_.isConnected_univ.image _ V.ι.continuous.continuousOn
  have hsub : Set.range V.ι ⊆ Set.range u :=
    (hVconn.isPreconnected.subset_connectedComponent hzV).trans
      (hclopen.connectedComponent_subset hzu)
  let l : (V : Scheme.{u}) ⟶ W := IsOpenImmersion.lift u V.ι hsub
  have hl : l ≫ u = V.ι := IsOpenImmersion.lift_fac u V.ι hsub
  have : IsOpenImmersion l := IsOpenImmersion.of_comp l u
  rw [show V.ι ≫ f = l ≫ g by rw [← hl, Category.assoc, hu_comp]]
  have : IsLocallyClosedPartialDecomposition (l ≫ g) :=
    IsLocallyClosedPartialDecomposition.of_comp_isOpenImmersion l g
  exact (isLocallyClosedPartialDecomposition_iff_isImmersion (l ≫ g)).mp this

/-- A morphism out of a binary coproduct of locally connected schemes is a locally closed partial
decomposition if and only if both components are locally closed partial decompositions. -/
theorem isLocallyClosedPartialDecomposition_coprod_desc_iff
    {X₁ X₂ B : Scheme.{u}} [LocallyConnectedSpace X₁] [LocallyConnectedSpace X₂]
    (f₁ : X₁ ⟶ B) (f₂ : X₂ ⟶ B) :
    IsLocallyClosedPartialDecomposition (Limits.coprod.desc f₁ f₂) ↔
      IsLocallyClosedPartialDecomposition f₁ ∧ IsLocallyClosedPartialDecomposition f₂ := by
  constructor
  · -- Step 1: Forward direction restricts along the clopen summand inclusions `inl` and `inr`.
    intro _
    refine ⟨?_, ?_⟩
    · simpa only [coprod.inl_desc] using
        IsLocallyClosedPartialDecomposition.of_comp_isOpenImmersion
          (coprod.inl : X₁ ⟶ X₁ ⨿ X₂) (Limits.coprod.desc f₁ f₂)
    · simpa only [coprod.inr_desc] using
        IsLocallyClosedPartialDecomposition.of_comp_isOpenImmersion
          (coprod.inr : X₂ ⟶ X₁ ⨿ X₂) (Limits.coprod.desc f₁ f₂)
  · -- Step 2: Conversely, each connected component of `X₁ ⨿ X₂` lies wholly in one clopen summand.
    rintro ⟨_, _⟩
    refine ⟨fun c ↦ ?_⟩
    let V : (X₁ ⨿ X₂ : Scheme.{u}).Opens := (X₁ ⨿ X₂ : Scheme.{u}).connectedComponentsOpen c
    obtain ⟨x⟩ := ((X₁ ⨿ X₂ : Scheme.{u}).connectedSpace_connectedComponentsOpen c).toNonempty
    obtain ⟨s, hs⟩ := (coprodMk X₁ X₂).surjective (V.ι x)
    cases s with
    | inl x₁ =>
      have hclopen : IsClopen (Set.range (coprod.inl : X₁ ⟶ X₁ ⨿ X₂)) := by
        rw [show Set.range (coprod.inl : X₁ ⟶ X₁ ⨿ X₂) = (coprodMk X₁ X₂) '' Set.range Sum.inl by
          ext z; simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and, coprodMk_inl]]
        exact isClopen_image_coprodMk ⟨isClosed_range_inl, isOpen_range_inl⟩
      exact isImmersion_of_lift_clopen_summand (V := V) (coprod.inl : X₁ ⟶ X₁ ⨿ X₂)
        (coprod.inl_desc f₁ f₂) hclopen
        ⟨V.ι x, ⟨x, rfl⟩, ⟨x₁, by simpa only [coprodMk_inl] using hs⟩⟩
    | inr x₂ =>
      have hclopen : IsClopen (Set.range (coprod.inr : X₂ ⟶ X₁ ⨿ X₂)) := by
        rw [show Set.range (coprod.inr : X₂ ⟶ X₁ ⨿ X₂) = (coprodMk X₁ X₂) '' Set.range Sum.inr by
          ext z; simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and, coprodMk_inr]]
        exact isClopen_image_coprodMk ⟨isClosed_range_inr, isOpen_range_inr⟩
      exact isImmersion_of_lift_clopen_summand (V := V) (coprod.inr : X₂ ⟶ X₁ ⨿ X₂)
        (coprod.inr_desc f₁ f₂) hclopen
        ⟨V.ι x, ⟨x, rfl⟩, ⟨x₂, by simpa only [coprodMk_inr] using hs⟩⟩

end LocallyClosedPartialDecomposition

end Hom

/-! ### Nontrivial Positive and Negative Separation Theorems over `ℚ` -/

section Witnesses

open Polynomial

private noncomputable def ratPolyEvalPrime (a : ℚ) : PrimeSpectrum ℚ[X] :=
  ⟨RingHom.ker (Polynomial.evalRingHom a),
    (RingHom.ker_isMaximal_of_surjective _ fun r ↦ ⟨Polynomial.C r, by simp⟩).isPrime⟩

/-- The morphism `Spec (ℚ × ℚ) ⟶ Spec ℚ` induced by `ℚ →+* ℚ × ℚ`. -/
@[expose]
noncomputable def specRatProdToSpecRat : Spec (.of (ℚ × ℚ)) ⟶ Spec (.of ℚ) :=
  Spec.map (CommRingCat.ofHom (RingHom.prod (RingHom.id ℚ) (RingHom.id ℚ)))

/-- The structure morphism `Spec ℚ[X] ⟶ Spec ℚ` of the affine line over `ℚ`. -/
@[expose]
noncomputable def specRatPolyToSpecRat : Spec (.of ℚ[X]) ⟶ Spec (.of ℚ) :=
  Spec.map (CommRingCat.ofHom (Polynomial.C (R := ℚ)))

/-- `Spec (ℚ × ℚ)` is a nontrivial scheme (having two distinct points). -/
scoped instance instNontrivialSpecRatProd : Nontrivial (Spec (.of (ℚ × ℚ))) :=
  ⟨PrimeSpectrum.primeSpectrumProdHomeo.symm (Sum.inl ⊥),
    PrimeSpectrum.primeSpectrumProdHomeo.symm (Sum.inr ⊥),
    fun h ↦ Sum.inl_ne_inr (PrimeSpectrum.primeSpectrumProdHomeo.symm.injective h)⟩

/-- `Spec ℚ[X]` is a nontrivial scheme (containing `(0)` and `(X)`). -/
scoped instance instNontrivialSpecRatPoly : Nontrivial (Spec (.of ℚ[X])) :=
  ⟨⟨⟨⊥, Ideal.isPrime_bot⟩, ratPolyEvalPrime 0, fun h ↦ by
    have hmem : (Polynomial.X : ℚ[X]) ∈ (ratPolyEvalPrime 0).asIdeal := by simp [ratPolyEvalPrime]
    exact Polynomial.X_ne_zero (Ideal.mem_bot.mp (h ▸ hmem))⟩⟩

/-- The morphism `Spec (ℚ × ℚ) ⟶ Spec ℚ` is a locally closed partial decomposition. -/
theorem isLocallyClosedPartialDecomposition_specRatProdToSpecRat :
    Hom.IsLocallyClosedPartialDecomposition specRatProdToSpecRat := by
  have hcomp : coprodSpec ℚ ℚ ≫ specRatProdToSpecRat =
      Limits.coprod.desc (𝟙 (Spec (.of ℚ))) (𝟙 (Spec (.of ℚ))) := by
    apply Limits.coprod.hom_ext
    · rw [← Category.assoc, coprodSpec_inl, specRatProdToSpecRat, ← Spec.map_comp,
        Limits.coprod.inl_desc, show CommRingCat.ofHom (RingHom.prod (RingHom.id ℚ) (RingHom.id ℚ))
          ≫ CommRingCat.ofHom (RingHom.fst ℚ ℚ) = 𝟙 (CommRingCat.of ℚ) by ext; rfl, Spec.map_id]
    · rw [← Category.assoc, coprodSpec_inr, specRatProdToSpecRat, ← Spec.map_comp,
        Limits.coprod.inr_desc, show CommRingCat.ofHom (RingHom.prod (RingHom.id ℚ) (RingHom.id ℚ))
          ≫ CommRingCat.ofHom (RingHom.snd ℚ ℚ) = 𝟙 (CommRingCat.of ℚ) by ext; rfl, Spec.map_id]
  rw [← Hom.isLocallyClosedPartialDecomposition_comp_iff_of_isIso_left
    (coprodSpec ℚ ℚ) specRatProdToSpecRat, hcomp,
    Hom.isLocallyClosedPartialDecomposition_coprod_desc_iff]
  exact ⟨inferInstance, inferInstance⟩

/-- The morphism `Spec (ℚ × ℚ) ⟶ Spec ℚ` is not an immersion. -/
theorem not_isImmersion_specRatProdToSpecRat : ¬ IsImmersion specRatProdToSpecRat := fun himm ↦ by
  obtain ⟨_, _, hxy⟩ := exists_pair_ne (Spec (.of (ℚ × ℚ)))
  exact hxy (himm.isEmbedding.injective (Subsingleton.elim _ _))

/-- Positive-vs-immersion separation: a locally closed partial decomposition on a nontrivial
locally connected source that is not an immersion. -/
theorem exists_nontrivial_isLocallyClosedPartialDecomposition_not_isImmersion :
    ∃ (B' B : Scheme.{0}) (_ : LocallyConnectedSpace B'),
      Nontrivial B' ∧
        ∃ j : B' ⟶ B, Hom.IsLocallyClosedPartialDecomposition j ∧ ¬ IsImmersion j :=
  ⟨Spec (.of (ℚ × ℚ)), Spec (.of ℚ), inferInstance, inferInstance, specRatProdToSpecRat,
    isLocallyClosedPartialDecomposition_specRatProdToSpecRat,
    not_isImmersion_specRatProdToSpecRat⟩

/-- The affine line projection `Spec ℚ[X] ⟶ Spec ℚ` is not a locally closed partial
decomposition. -/
theorem not_isLocallyClosedPartialDecomposition_specRatPolyToSpecRat :
    ¬ Hom.IsLocallyClosedPartialDecomposition specRatPolyToSpecRat := by
  rw [Hom.isLocallyClosedPartialDecomposition_iff_isImmersion]
  intro himm
  obtain ⟨_, _, hxy⟩ := exists_pair_ne (Spec (.of ℚ[X]))
  exact hxy (himm.isEmbedding.injective (Subsingleton.elim _ _))

/-- Negative separation: a morphism out of a connected locally connected nontrivial scheme that is
not a locally closed partial decomposition. -/
theorem exists_nontrivial_connected_not_isLocallyClosedPartialDecomposition :
    ∃ (B' B : Scheme.{0}) (_ : LocallyConnectedSpace B'),
      Nontrivial B' ∧ ConnectedSpace B' ∧
        ∃ j : B' ⟶ B, ¬ Hom.IsLocallyClosedPartialDecomposition j :=
  ⟨Spec (.of ℚ[X]), Spec (.of ℚ), inferInstance, inferInstance, inferInstance,
    specRatPolyToSpecRat, not_isLocallyClosedPartialDecomposition_specRatPolyToSpecRat⟩

/-- The closed origin locus `V(X) ⊂ Spec ℚ[X]`. -/
@[expose]
noncomputable def affineLineOriginClosed : Set (Spec (.of ℚ[X])) :=
  PrimeSpectrum.zeroLocus ({Polynomial.X} : Set ℚ[X])

private lemma bot_notMem_affineLineOriginClosed :
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℚ[X]) ∉ affineLineOriginClosed := fun hmem ↦ by
  change (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℚ[X]) ∈
    PrimeSpectrum.zeroLocus ({Polynomial.X} : Set ℚ[X]) at hmem
  rw [PrimeSpectrum.mem_zeroLocus] at hmem
  exact Polynomial.X_ne_zero (Ideal.mem_bot.mp (hmem (Set.mem_singleton _)))

/-- Positive `IsClosedFiltration` example: `![Set.univ, V(X)]` on `Spec ℚ[X]`. -/
theorem isClosedFiltration_affineLine_origin :
    IsClosedFiltration affineLineOriginClosed ![Set.univ, affineLineOriginClosed] :=
  isClosedFiltration_one (PrimeSpectrum.isClosed_zeroLocus _) fun h ↦
    bot_notMem_affineLineOriginClosed (h ▸ Set.mem_univ _)

/-- Negative `IsClosedFiltration` example: `V(X)ᶜ` is not closed in `Spec ℚ[X]`. -/
theorem not_isClosedFiltration_affineLine_compl_origin :
    ¬ IsClosedFiltration affineLineOriginClosedᶜ ![Set.univ, affineLineOriginClosedᶜ] := fun hΛ ↦ by
  have hne₁ : affineLineOriginClosed.Nonempty := ⟨ratPolyEvalPrime 0, by
    change ratPolyEvalPrime 0 ∈ PrimeSpectrum.zeroLocus ({Polynomial.X} : Set ℚ[X])
    rw [PrimeSpectrum.mem_zeroLocus]; rintro f rfl; simp [ratPolyEvalPrime]⟩
  have hne₂ : affineLineOriginClosedᶜ.Nonempty :=
    ⟨⟨⊥, Ideal.isPrime_bot⟩, bot_notMem_affineLineOriginClosed⟩
  obtain ⟨_, -, hx₁, hx₂⟩ := PreirreducibleSpace.isPreirreducible_univ
    affineLineOriginClosed affineLineOriginClosedᶜ (isClosed_compl_iff.mp hΛ.isClosed_target)
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
    (by simpa using hne₁) (by simpa using hne₂)
  exact hx₂ hx₁

/-- The punctured affine line `D(X) = Spec ℚ[X] \ V(X)` as an open subscheme of `Spec ℚ[X]`. -/
@[expose]
noncomputable def puncturedAffineLineRat : (Spec (.of ℚ[X])).Opens :=
  ⟨affineLineOriginClosedᶜ, (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩

/-- The punctured affine line `D(X) ⊂ Spec ℚ[X]` is an irreducible scheme. -/
scoped instance instIrreducibleSpacePuncturedAffineLineRat :
    IrreducibleSpace (puncturedAffineLineRat : Scheme.{0}) :=
  isIrreducible_iff_irreducibleSpace.mp
    ⟨⟨⟨⊥, Ideal.isPrime_bot⟩, bot_notMem_affineLineOriginClosed⟩,
      PreirreducibleSpace.isPreirreducible_univ.open_subset puncturedAffineLineRat.isOpen
        (Set.subset_univ _)⟩

/-- The punctured affine line `D(X) ⊂ Spec ℚ[X]` is nontrivial (containing `(0)` and `(X - 1)`). -/
scoped instance instNontrivialPuncturedAffineLineRat :
    Nontrivial (puncturedAffineLineRat : Scheme.{0}) := by
  have hp₁ : ratPolyEvalPrime 1 ∈ puncturedAffineLineRat := fun hmem ↦ by
    change ratPolyEvalPrime 1 ∈ PrimeSpectrum.zeroLocus ({Polynomial.X} : Set ℚ[X]) at hmem
    rw [PrimeSpectrum.mem_zeroLocus] at hmem
    have hX : (Polynomial.X : ℚ[X]).eval (1 : ℚ) = 0 := hmem (Set.mem_singleton _)
    simp at hX
  refine ⟨⟨⟨⟨⊥, Ideal.isPrime_bot⟩, bot_notMem_affineLineOriginClosed⟩,
    ⟨ratPolyEvalPrime 1, hp₁⟩, fun h ↦ ?_⟩⟩
  have hEq : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℚ[X]) = ratPolyEvalPrime 1 :=
    congrArg Subtype.val h
  have hmem : (Polynomial.X - 1 : ℚ[X]) ∈ (ratPolyEvalPrime 1).asIdeal := by simp [ratPolyEvalPrime]
  rw [← hEq] at hmem
  have hev := congrArg (Polynomial.eval (0 : ℚ)) (Ideal.mem_bot.mp hmem)
  simp at hev

/-- Positive generic-point landing example: the nontrivial irreducible punctured affine line
`D(X) ↪ Spec ℚ[X]` lands in `V(X)ᶜ` and its generic point maps into the unique stratum `0` of
`![Set.univ, V(X)]`. -/
theorem existsUnique_stratum_puncturedAffineLine :
    (∀ c : (puncturedAffineLineRat : Scheme.{0}),
      puncturedAffineLineRat.ι c ∉ affineLineOriginClosed) ∧
    ∃! i : Fin 1, puncturedAffineLineRat.ι (genericPoint (puncturedAffineLineRat : Scheme.{0})) ∈
      stratum ![Set.univ, affineLineOriginClosed] i :=
  ⟨fun c ↦ c.2, existsUnique_stratum_genericPoint_mem isClosedFiltration_affineLine_origin
    puncturedAffineLineRat.ι (fun c ↦ c.2)⟩

end Witnesses

end AlgebraicGeometry.Scheme

end PaperLib
