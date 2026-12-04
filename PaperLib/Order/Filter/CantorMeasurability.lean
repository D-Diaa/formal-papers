/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Measure.Maharam.Basic
public import PaperLib.Order.Filter.Analytic
public import PaperLib.Order.IdealConvergence
public import PaperLib.SetTheory.Combinatorics.CantorIdeal.Talagrand

import PaperLib.Order.Filter.SummableIdeal

/-!
# Cantor-Space Measurability, Haar Measure, and Zero-One Obstructions for Set Ideals

This module builds under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace PaperLib.Order.Ideal` on the canonical Cantor-cube encoding
`PaperLib.SetTheory.CantorIdeal.charSeqEquiv α : Set α ≃ (α → Bool)`, Baire-property and
Borel ideal predicates
(`PaperLib.SetTheory.CantorIdeal.HasCantorBaireProperty`,
`PaperLib.SetTheory.CantorIdeal.IsCantorBorel`) in
`PaperLib.SetTheory.Combinatorics.CantorIdeal.Talagrand`,
analytic filters (`Filter.cantorSet`, `Filter.IsAnalytic`) in `PaperLib.Order.Filter.Analytic`, and
the uniform Bernoulli product probability measure
`PaperLib.MeasureTheory.Maharam.bernoulliProduct α` in
`PaperLib.MeasureTheory.Measure.Maharam.Basic` to study Haar measurability and hereditary Cantor
regularity of set ideals `I : Order.Ideal (Set α)`:

* **Haar measurability & hereditary regularity**: `PaperLib.Order.Ideal.IsHaarMeasurable`
  (null-measurability of `PaperLib.SetTheory.CantorIdeal.charSeqEquiv α '' I` under
  `PaperLib.MeasureTheory.Maharam.bernoulliProduct α`),
  `PaperLib.Order.Ideal.HasHereditaryBaireProperty`, and
  `PaperLib.Order.Ideal.IsHereditaryHaarMeasurable` via trace ideals `I.trace C` on
  `PaperLib.SetTheory.CantorIdeal.coideal (I : Set (Set α))`.
* **Descriptive & summable bridges**: bridges to `PaperLib.SetTheory.CantorIdeal.IsCantorBorel`,
  `PaperLib.SetTheory.CantorIdeal.HasCantorBaireProperty`, and `Filter.IsAnalytic` on `ℕ`,
  Marczewski's theorem for analytic
  and coanalytic ideals, trace-ideal measurability permanence, recovery of global regularity from
  hereditary regularity, and lifting `PaperLib.SetTheory.CantorIdeal.isCantorBorel_summableIdeal` to
  `(Filter.summableFilter d).toIdeal` and `(Filter.cofinite : Filter α).toIdeal` on arbitrary
  countable types `α`.
* **Bartoszyński–Judah and Talagrand–Sierpiński zero-one obstructions**: transport of
  `Set.not_hasCantorBaireProperty_iInter_of_isMaximalFreeIdeal` along `α ≃ ℕ` together with a
  direct Haar-measure zero-one law and block-flip covering argument showing that no countable-domain
  free-dual-filter ideal representable as `⨅ j : Fin k, M j` of finitely many maximal ideals has
  the property of Baire or is Haar measurable; hence every Baire-measurable or Haar-measurable
  free-dual-filter ideal on a countable type admits a countable coideal partition.

## Main definitions

* `PaperLib.Order.Ideal.IsHaarMeasurable`, `PaperLib.Order.Ideal.HasHereditaryBaireProperty`,
  `PaperLib.Order.Ideal.IsHereditaryHaarMeasurable`: Haar-measurability and hereditary trace
  regularity predicates for ideals on `Set α`.

## Main results

* `PaperLib.Order.Ideal.isCantorBorel_iff_measurableSet`,
  `PaperLib.Order.Ideal.hasCantorBaireProperty_iff_baireMeasurableSet`,
  `PaperLib.Order.Ideal.baireMeasurableSet_charSeqEquiv_of_isAnalytic_toFilter`,
  `PaperLib.Order.Ideal.baireMeasurableSet_charSeqEquiv_of_analyticSet`,
  `PaperLib.Order.Ideal.baireMeasurableSet_charSeqEquiv_of_coanalytic`: bridges from `Talagrand`,
  `Analytic`, and Marczewski's theorem.
* `PaperLib.Order.Ideal.measurableSet_charSeqEquiv_trace`,
  `PaperLib.Order.Ideal.baireMeasurableSet_charSeqEquiv_of_measurableSet`,
  `PaperLib.Order.Ideal.isHaarMeasurable_of_measurableSet`,
  `PaperLib.Order.Ideal.hasHereditaryBaireProperty_of_measurableSet`,
  `PaperLib.Order.Ideal.isHereditaryHaarMeasurable_of_measurableSet`,
  `PaperLib.Order.Ideal.HasHereditaryBaireProperty.baireMeasurableSet`,
  `PaperLib.Order.Ideal.IsHereditaryHaarMeasurable.isHaarMeasurable`,
  `PaperLib.Order.Ideal.measurableSet_charSeqEquiv_summableFilter`,
  `PaperLib.Order.Ideal.measurableSet_charSeqEquiv_cofinite`: trace-ideal permanence,
  Borel-to-hereditary implications, and Borel measurability of `(Filter.summableFilter d).toIdeal`
  and `(Filter.cofinite : Filter α).toIdeal` on countable index types.
* `PaperLib.Order.Ideal.not_baireMeasurableSet_of_iInf_isMaximal`,
  `PaperLib.Order.Ideal.not_isHaarMeasurable_of_iInf_isMaximal`,
  `PaperLib.Order.Ideal.not_baireMeasurableSet_of_isMaximal`,
  `PaperLib.Order.Ideal.not_isHaarMeasurable_of_isMaximal`: non-Baire-property and
  non-Haar-measurability obstructions for finite intersections of maximal ideals.
* `PaperLib.Order.Ideal.not_isMaximal_trace_of_hasHereditaryBaireProperty`,
  `PaperLib.Order.Ideal.not_isMaximal_trace_of_isHereditaryHaarMeasurable`,
  `PaperLib.Order.Ideal.exists_nat_partition_coideal_of_baireMeasurable`,
  `PaperLib.Order.Ideal.exists_nat_partition_coideal_of_isHaarMeasurable`,
  `PaperLib.Order.Ideal.exists_nat_disjoint_coideal_subset_of_hasHereditaryBaireProperty`,
  `PaperLib.Order.Ideal.exists_nat_disjoint_coideal_subset_of_isHereditaryHaarMeasurable`: trace
  non-maximality and countable coideal partitions / disjoint coideal subsets on countable index
  types.

## References

* W. Sierpiński, *Fonctions additives non complètement additives et fonctions non mesurables*
  (1938), Fundamenta Mathematicae **30**, 96–99, doi:10.4064/fm-30-1-96-99.
* M. Talagrand, *Compacts de fonctions mesurables et filtres non mesurables* (1980),
  Studia Mathematica **67**, 13–43, doi:10.4064/sm-67-1-13-43.
* T. Bartoszyński and H. Judah, *Set Theory: On the Structure of the Real Line* (1995),
  A K Peters, ISBN 1-56881-044-X, doi:10.1201/9781439863466.
* A. S. Kechris, *Classical Descriptive Set Theory* (1995), Graduate Texts in Mathematics **156**,
  Springer, ISBN 0-387-94374-9, doi:10.1007/978-1-4612-4190-4.
* I. Farah, *Analytic quotients: theory of liftings for quotients over analytic ideals on the
  integers* (2000), Memoirs of the American Mathematical Society **148**(702),
  doi:10.1090/memo/0702.
* D. Meza-Alcántara, *Ideals and filters on countable sets* (2009), Ph.D. thesis, UNAM.
-/

public section

namespace PaperLib.Order.Ideal

open scoped ENNReal Topology
open Filter Function _root_.MeasureTheory Set
open _root_.Order
open PaperLib.SetTheory.CantorIdeal

/-! ### Haar measurability and hereditary Cantor regularity classes -/

section Classes

variable {α : Type*}

/-- An ideal `I` on `Set α` is *Haar measurable* if its characteristic image
`PaperLib.SetTheory.CantorIdeal.charSeqEquiv α '' (I : Set (Set α))` is null-measurable
with respect to
`PaperLib.MeasureTheory.Maharam.bernoulliProduct α`. -/
@[expose] def IsHaarMeasurable (I : Ideal (Set α)) : Prop :=
  NullMeasurableSet (charSeqEquiv α '' (I : Set (Set α)))
    (PaperLib.MeasureTheory.Maharam.bernoulliProduct α)

/-- Definitional equality for `PaperLib.Order.Ideal.IsHaarMeasurable`. -/
theorem isHaarMeasurable_def (I : Ideal (Set α)) :
    IsHaarMeasurable I =
      NullMeasurableSet (charSeqEquiv α '' (I : Set (Set α)))
        (PaperLib.MeasureTheory.Maharam.bernoulliProduct α) :=
  rfl

/-- `IsHaarMeasurable I` holds if and only if
`PaperLib.SetTheory.CantorIdeal.charSeqEquiv α '' I` is null-measurable for
`PaperLib.MeasureTheory.Maharam.bernoulliProduct α`. -/
@[simp, grind =]
theorem isHaarMeasurable_iff {I : Ideal (Set α)} :
    IsHaarMeasurable I ↔
      NullMeasurableSet (charSeqEquiv α '' (I : Set (Set α)))
        (PaperLib.MeasureTheory.Maharam.bernoulliProduct α) :=
  Iff.rfl

/-- Preimage characterization of `PaperLib.Order.Ideal.IsHaarMeasurable` via
`(Set.charSeqEquiv α).symm`. -/
theorem isHaarMeasurable_iff_preimage {I : Ideal (Set α)} :
    IsHaarMeasurable I ↔
      NullMeasurableSet ((charSeqEquiv α).symm ⁻¹' (I : Set (Set α)))
        (PaperLib.MeasureTheory.Maharam.bernoulliProduct α) := by
  rw [isHaarMeasurable_iff, Equiv.image_eq_preimage_symm]

/-- An ideal `I` on `Set α` *hereditarily has the property of Baire* if for every `I`-positive
subset `C ∈ Set.coideal (I : Set (Set α))`, the trace ideal `I.trace C` has a Baire-measurable
Cantor image in `C → Bool`. -/
@[expose] def HasHereditaryBaireProperty (I : Ideal (Set α)) : Prop :=
  ∀ C ∈ coideal (I : Set (Set α)),
    BaireMeasurableSet (charSeqEquiv C '' (I.trace C : Set (Set C)))

/-- Definitional equality for `PaperLib.Order.Ideal.HasHereditaryBaireProperty`. -/
theorem hasHereditaryBaireProperty_def (I : Ideal (Set α)) :
    HasHereditaryBaireProperty I =
      ∀ C ∈ coideal (I : Set (Set α)),
        BaireMeasurableSet (charSeqEquiv C '' (I.trace C : Set (Set C))) :=
  rfl

/-- Unfolding equivalence for `PaperLib.Order.Ideal.HasHereditaryBaireProperty`. -/
@[grind =]
theorem hasHereditaryBaireProperty_iff {I : Ideal (Set α)} :
    HasHereditaryBaireProperty I ↔
      ∀ C ∈ coideal (I : Set (Set α)),
        BaireMeasurableSet (charSeqEquiv C '' (I.trace C : Set (Set C))) :=
  Iff.rfl

/-- Trace projection for `PaperLib.Order.Ideal.HasHereditaryBaireProperty`. -/
theorem HasHereditaryBaireProperty.baireMeasurableSet_trace {I : Ideal (Set α)}
    (hI : HasHereditaryBaireProperty I) {C : Set α} (hC : C ∈ coideal (I : Set (Set α))) :
    BaireMeasurableSet (charSeqEquiv C '' (I.trace C : Set (Set C))) :=
  hI C hC

/-- An ideal `I` on `Set α` is *hereditarily Haar measurable* if for every `I`-positive subset
`C ∈ Set.coideal (I : Set (Set α))`, the trace ideal `I.trace C` is Haar measurable. -/
@[expose] def IsHereditaryHaarMeasurable (I : Ideal (Set α)) : Prop :=
  ∀ C ∈ coideal (I : Set (Set α)), IsHaarMeasurable (I.trace C)

/-- Definitional equality for `PaperLib.Order.Ideal.IsHereditaryHaarMeasurable`. -/
theorem isHereditaryHaarMeasurable_def (I : Ideal (Set α)) :
    IsHereditaryHaarMeasurable I =
      ∀ C ∈ coideal (I : Set (Set α)), IsHaarMeasurable (I.trace C) :=
  rfl

/-- Unfolding equivalence for `PaperLib.Order.Ideal.IsHereditaryHaarMeasurable`. -/
@[grind =]
theorem isHereditaryHaarMeasurable_iff {I : Ideal (Set α)} :
    IsHereditaryHaarMeasurable I ↔
      ∀ C ∈ coideal (I : Set (Set α)), IsHaarMeasurable (I.trace C) :=
  Iff.rfl

/-- Trace projection for `PaperLib.Order.Ideal.IsHereditaryHaarMeasurable`. -/
theorem IsHereditaryHaarMeasurable.isHaarMeasurable_trace {I : Ideal (Set α)}
    (hI : IsHereditaryHaarMeasurable I) {C : Set α} (hC : C ∈ coideal (I : Set (Set α))) :
    IsHaarMeasurable (I.trace C) :=
  hI C hC

end Classes

/-! ### Bridges to `Talagrand`, `Analytic`, trace permanence, and summable ideals -/

section Permanence

variable {α : Type*}

/-- Bridge to `PaperLib.SetTheory.CantorIdeal.IsCantorBorel`
(`PaperLib.SetTheory.Combinatorics.CantorIdeal.Talagrand`). -/
theorem isCantorBorel_iff_measurableSet {I : Ideal (Set ℕ)} :
    IsCantorBorel (I : Set (Set ℕ)) ↔
      MeasurableSet (charSeqEquiv ℕ '' (I : Set (Set ℕ))) :=
  isCantorBorel_iff

/-- Bridge to `PaperLib.SetTheory.CantorIdeal.HasCantorBaireProperty`
(`PaperLib.SetTheory.Combinatorics.CantorIdeal.Talagrand`). -/
theorem hasCantorBaireProperty_iff_baireMeasurableSet {I : Ideal (Set ℕ)} :
    HasCantorBaireProperty (I : Set (Set ℕ)) ↔
      BaireMeasurableSet (charSeqEquiv ℕ '' (I : Set (Set ℕ))) :=
  hasCantorBaireProperty_iff

/-- If the dual filter `I.toFilter` on `ℕ` is analytic (`Filter.IsAnalytic`), then
`PaperLib.SetTheory.CantorIdeal.charSeqEquiv ℕ '' (I : Set (Set ℕ))` is Baire measurable. -/
theorem baireMeasurableSet_charSeqEquiv_of_isAnalytic_toFilter {I : Ideal (Set ℕ)}
    (h : I.toFilter.IsAnalytic) :
    BaireMeasurableSet (charSeqEquiv ℕ '' (I : Set (Set ℕ))) := by
  have hpre :
      complHomeomorph ℕ ⁻¹' I.toFilter.cantorSet =
        charSeqEquiv ℕ '' (I : Set (Set ℕ)) := by
    rw [image_charSeqEquiv_eq_preimage]
    ext ω
    simp only [Set.mem_preimage, Filter.mem_cantorSet_iff, complHomeomorph_apply,
      Ideal.mem_toFilter_iff, SetLike.mem_coe, charSeqEquiv_symm_apply]
    have heq : {n : ℕ | (!ω n) = true}ᶜ = {a : ℕ | ω a = true} := by
      ext n
      cases ω n <;> simp
    rw [heq]
  rw [← hpre]
  exact h.baireMeasurableSet.preimage
    (complHomeomorph ℕ).continuous (complHomeomorph ℕ).isOpenMap

/-- Every ideal on `Set α` whose Cantor image is analytic (`MeasureTheory.AnalyticSet`) has a
Baire-measurable Cantor image, by Marczewski's theorem. -/
theorem baireMeasurableSet_charSeqEquiv_of_analyticSet {I : Ideal (Set α)}
    (h : AnalyticSet (charSeqEquiv α '' (I : Set (Set α)))) :
    BaireMeasurableSet (charSeqEquiv α '' (I : Set (Set α))) :=
  h.baireMeasurableSet

/-- Every ideal on `Set α` whose Cantor image is coanalytic has a Baire-measurable Cantor image,
by Marczewski's theorem. -/
theorem baireMeasurableSet_charSeqEquiv_of_coanalytic {I : Ideal (Set α)}
    (h : AnalyticSet (charSeqEquiv α '' (I : Set (Set α)))ᶜ) :
    BaireMeasurableSet (charSeqEquiv α '' (I : Set (Set α))) :=
  h.baireMeasurableSet.of_compl

private noncomputable def extendFalse (C : Set α) (y : C → Bool) (a : α) : Bool := by
  classical
  exact if h : a ∈ C then y ⟨a, h⟩ else false

private lemma measurable_extendFalse (C : Set α) : Measurable (extendFalse C) := by
  rw [measurable_pi_iff]
  intro a
  by_cases ha : a ∈ C
  · have heq : (fun y : C → Bool ↦ extendFalse C y a) = fun y ↦ y ⟨a, ha⟩ := by
      funext y
      simp [extendFalse, ha]
    rw [heq]
    exact measurable_pi_apply (⟨a, ha⟩ : C)
  · have heq : (fun y : C → Bool ↦ extendFalse C y a) = fun _ ↦ false := by
      funext y
      simp [extendFalse, ha]
    rw [heq]
    exact measurable_const

private lemma charSeqEquiv_symm_extendFalse (C : Set α) (y : C → Bool) :
    (charSeqEquiv α).symm (extendFalse C y) =
      Subtype.val '' ((charSeqEquiv C).symm y) := by
  ext a
  simp only [charSeqEquiv_symm_apply, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · intro h
    by_cases ha : a ∈ C
    · simp only [extendFalse, ha, ↓reduceDIte] at h
      exact ⟨⟨a, ha⟩, h, rfl⟩
    · simp [extendFalse, ha] at h
  · rintro ⟨⟨_, ha⟩, hy, rfl⟩
    simpa [extendFalse, ha] using hy

/-- Trace ideals preserve measurability of Cantor images. -/
@[measurability]
theorem measurableSet_charSeqEquiv_trace {I : Ideal (Set α)}
    (hI : MeasurableSet (charSeqEquiv α '' (I : Set (Set α)))) (C : Set α) :
    MeasurableSet (charSeqEquiv C '' (I.trace C : Set (Set C))) := by
  rw [Equiv.image_eq_preimage_symm] at hI ⊢
  have hpre :
      (charSeqEquiv C).symm ⁻¹' (I.trace C : Set (Set C)) =
        extendFalse C ⁻¹' ((charSeqEquiv α).symm ⁻¹' (I : Set (Set α))) := by
    ext y
    simp only [Set.mem_preimage, SetLike.mem_coe, Ideal.mem_trace_iff,
      charSeqEquiv_symm_extendFalse]
  rw [hpre]
  exact hI.preimage (measurable_extendFalse C)

private lemma pi_le_baireMeasurableSpace (α : Type*) :
    (inferInstance : MeasurableSpace (α → Bool)) ≤
      eventuallyMeasurableSpace (borel (α → Bool)) (residual (α → Bool)) := by
  refine iSup_le fun a s hs ↦ ?_
  rcases hs with ⟨u, -, rfl⟩
  exact ((isOpen_discrete u).preimage (continuous_apply a)).baireMeasurableSet

/-- Every ideal on `Set α` with a product-measurable Cantor image has a Baire-measurable Cantor
image. -/
theorem baireMeasurableSet_charSeqEquiv_of_measurableSet {I : Ideal (Set α)}
    (hI : MeasurableSet (charSeqEquiv α '' (I : Set (Set α)))) :
    BaireMeasurableSet (charSeqEquiv α '' (I : Set (Set α))) :=
  pi_le_baireMeasurableSpace α _ hI

/-- Every ideal on `Set α` with a product-measurable Cantor image is Haar measurable. -/
theorem isHaarMeasurable_of_measurableSet {I : Ideal (Set α)}
    (hI : MeasurableSet (charSeqEquiv α '' (I : Set (Set α)))) : IsHaarMeasurable I :=
  hI.nullMeasurableSet

/-- Every ideal on `Set α` with a product-measurable Cantor image hereditarily has the property of
Baire on all trace ideals over `PaperLib.SetTheory.CantorIdeal.coideal (I : Set (Set α))`. -/
theorem hasHereditaryBaireProperty_of_measurableSet {I : Ideal (Set α)}
    (hI : MeasurableSet (charSeqEquiv α '' (I : Set (Set α)))) :
    HasHereditaryBaireProperty I :=
  fun C _ ↦ baireMeasurableSet_charSeqEquiv_of_measurableSet (measurableSet_charSeqEquiv_trace hI C)

/-- Every ideal on `Set α` with a product-measurable Cantor image is hereditarily Haar measurable on
all trace ideals over `PaperLib.SetTheory.CantorIdeal.coideal (I : Set (Set α))`. -/
theorem isHereditaryHaarMeasurable_of_measurableSet {I : Ideal (Set α)}
    (hI : MeasurableSet (charSeqEquiv α '' (I : Set (Set α)))) :
    IsHereditaryHaarMeasurable I :=
  fun C _ ↦ isHaarMeasurable_of_measurableSet (measurableSet_charSeqEquiv_trace hI C)

/-- If a proper ideal hereditarily has the property of Baire on its coideal, then its global
Cantor image is Baire measurable. -/
theorem HasHereditaryBaireProperty.baireMeasurableSet {I : Ideal (Set α)}
    (hI : HasHereditaryBaireProperty I) (hprop : I.IsProper) :
    BaireMeasurableSet (charSeqEquiv α '' (I : Set (Set α))) := by
  let ψ : (α → Bool) ≃ₜ (↥(Set.univ : Set α) → Bool) :=
    (Homeomorph.piCongrLeft (Equiv.Set.univ α)).symm
  have hglobal :
      ψ ⁻¹'
          (charSeqEquiv (Set.univ : Set α) ''
            (I.trace Set.univ : Set (Set (Set.univ : Set α)))) =
        charSeqEquiv α '' (I : Set (Set α)) := by
    rw [Equiv.image_eq_preimage_symm, Equiv.image_eq_preimage_symm]
    ext x
    simp only [Set.mem_preimage, SetLike.mem_coe, Ideal.mem_trace_iff,
      charSeqEquiv_symm_apply]
    have hψ : ∀ (u : (Set.univ : Set α)), ψ x u = x u.1 := fun _ ↦ rfl
    have heq :
        Subtype.val '' {u : (Set.univ : Set α) | ψ x u = true} = {a : α | x a = true} := by
      ext a
      simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, hψ]
      exact ⟨fun ⟨_, _, hval, rfl⟩ ↦ hval, fun hx ↦ ⟨a, trivial, hx, rfl⟩⟩
    rw [heq]
  rw [← hglobal]
  exact (hI Set.univ (Ideal.univ_mem_coideal_of_isProper hprop)).preimage ψ.continuous ψ.isOpenMap

/-- If a proper ideal is hereditarily Haar measurable on its coideal, then it is Haar measurable
globally. -/
theorem IsHereditaryHaarMeasurable.isHaarMeasurable {I : Ideal (Set α)}
    (hI : IsHereditaryHaarMeasurable I) (hprop : I.IsProper) : IsHaarMeasurable I := by
  let e : (↥(Set.univ : Set α) → Bool) ≃ᵐ (α → Bool) :=
    MeasurableEquiv.piCongrLeft (fun _ : α ↦ Bool) (Equiv.Set.univ α)
  have hmp :
      MeasurePreserving e.symm
        (PaperLib.MeasureTheory.Maharam.bernoulliProduct α)
        (PaperLib.MeasureTheory.Maharam.bernoulliProduct (Set.univ : Set α)) := by
    refine ⟨e.symm.measurable, ?_⟩
    rw [PaperLib.MeasureTheory.Maharam.bernoulliProduct_def,
      PaperLib.MeasureTheory.Maharam.bernoulliProduct_def]
    have hmap :
        Measure.map e
          (Measure.infinitePi fun _ : ↥(Set.univ : Set α) ↦
            PaperLib.MeasureTheory.Maharam.bernoulliHalf) =
        Measure.infinitePi fun _ : α ↦ PaperLib.MeasureTheory.Maharam.bernoulliHalf :=
      Measure.infinitePi_map_piCongrLeft (fun _ : α ↦ PaperLib.MeasureTheory.Maharam.bernoulliHalf)
        (Equiv.Set.univ α)
    rw [← hmap, Measure.map_map e.symm.measurable e.measurable]
    have hcomp : (e.symm : (α → Bool) → (↥(Set.univ : Set α) → Bool)) ∘ e = id :=
      funext e.symm_apply_apply
    rw [hcomp, Measure.map_id]
  have happly : ∀ (x : α → Bool) (u : (Set.univ : Set α)), e.symm x u = x u.1 :=
    fun _ _ ↦ rfl
  have hglobal :
      e.symm ⁻¹'
          (charSeqEquiv (Set.univ : Set α) ''
            (I.trace Set.univ : Set (Set (Set.univ : Set α)))) =
        charSeqEquiv α '' (I : Set (Set α)) := by
    rw [Equiv.image_eq_preimage_symm, Equiv.image_eq_preimage_symm]
    ext x
    simp only [Set.mem_preimage, SetLike.mem_coe, Ideal.mem_trace_iff,
      charSeqEquiv_symm_apply]
    have heq :
        Subtype.val '' {u : (Set.univ : Set α) | e.symm x u = true} = {a : α | x a = true} := by
      ext a
      simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, happly]
      exact ⟨fun ⟨_, _, hval, rfl⟩ ↦ hval, fun hx ↦ ⟨a, trivial, hx, rfl⟩⟩
    rw [heq]
  rw [isHaarMeasurable_iff, ← hglobal]
  exact (hI Set.univ (Ideal.univ_mem_coideal_of_isProper hprop)).preimage hmp.quasiMeasurePreserving

/-- On any countable index type `α`, the Cantor image of every summable ideal
`(Filter.summableFilter d).toIdeal` is product-measurable (lifting
`PaperLib.SetTheory.CantorIdeal.isCantorBorel_summableIdeal` from
`PaperLib.SetTheory.Combinatorics.CantorIdeal.Talagrand`). -/
@[measurability]
theorem measurableSet_charSeqEquiv_summableFilter [Countable α] (d : α → ℝ) :
    MeasurableSet
      (charSeqEquiv α '' ((Filter.summableFilter d).toIdeal : Set (Set α))) := by
  classical
  by_cases hfin : Finite α
  · exact Set.Finite.measurableSet (Set.toFinite _)
  · have hinf : Infinite α := not_finite_iff_infinite.mp hfin
    obtain ⟨den⟩ := nonempty_denumerable α
    let e : α ≃ ℕ := Denumerable.eqv α
    let f : ℕ → ℝ := fun n ↦ |d (e.symm n)|
    have hf_meas : MeasurableSet (charSeqEquiv ℕ '' summableIdeal f) :=
      isCantorBorel_summableIdeal fun n ↦ abs_nonneg _
    let φ : (ℕ → Bool) ≃ᵐ (α → Bool) :=
      MeasurableEquiv.piCongrLeft (fun _ : α ↦ Bool) e.symm
    have hφ : ∀ (x : α → Bool) (n : ℕ), φ.symm x n = x (e.symm n) := fun _ _ ↦ rfl
    have hpre :
        φ.symm ⁻¹' (charSeqEquiv ℕ '' summableIdeal f) =
          charSeqEquiv α '' ((Filter.summableFilter d).toIdeal : Set (Set α)) := by
      rw [Equiv.image_eq_preimage_symm, Equiv.image_eq_preimage_symm]
      ext x
      simp only [Set.mem_preimage, mem_summableIdeal_iff, SetLike.mem_coe,
        ← Ideal.toIdeal_summableFilter_abs d, Ideal.mem_toIdeal_summableFilter_iff,
        charSeqEquiv_symm_apply]
      let g : {a : α | x a = true} ≃ {n : ℕ | φ.symm x n = true} :=
        { toFun := fun a ↦ ⟨e a.1, by
            change φ.symm x (e a.1) = true
            rw [hφ, e.symm_apply_apply]
            exact a.2⟩
          invFun := fun n ↦ ⟨e.symm n.1, by
            have hn : φ.symm x n.1 = true := n.2
            rw [hφ] at hn
            exact hn⟩
          left_inv := fun a ↦ Subtype.ext (e.symm_apply_apply a.1)
          right_inv := fun n ↦ Subtype.ext (e.apply_symm_apply n.1) }
      rw [← g.summable_iff]
      refine summable_congr fun a ↦ ?_
      simp [f, g]
    rw [← hpre]
    exact hf_meas.preimage φ.symm.measurable

/-- On any countable index type `α`, the cofinite dual ideal `(Filter.cofinite : Filter α).toIdeal`
has a product-measurable Cantor image. -/
@[measurability]
theorem measurableSet_charSeqEquiv_cofinite [Countable α] :
    MeasurableSet
      (charSeqEquiv α '' ((Filter.cofinite : Filter α).toIdeal : Set (Set α))) := by
  have heq :
      (Filter.cofinite : Filter α).toIdeal =
        (Filter.summableFilter (fun _ : α ↦ (1 : ℝ))).toIdeal := by
    ext A
    rw [SetLike.mem_coe, SetLike.mem_coe, Ideal.mem_toIdeal_cofinite_iff,
      Ideal.mem_toIdeal_summableFilter_iff]
    refine ⟨fun hfin ↦ hfin.summable (fun _ : α ↦ (1 : ℝ)), fun hsum ↦ ?_⟩
    rw [← Set.finite_coe_iff, ← not_infinite_iff_finite]
    intro hinf
    exact zero_ne_one (tendsto_nhds_unique hsum.tendsto_cofinite_zero tendsto_const_nhds)
  rw [heq]
  exact measurableSet_charSeqEquiv_summableFilter _

end Permanence

/-! ### Bartoszyński–Judah and Talagrand–Sierpiński zero-one obstructions -/

section ZeroOneObstructions

variable {α : Type*}

private lemma isMaximalFreeIdeal_image_equiv {e : α ≃ ℕ} {M : Ideal (Set α)}
    (hMf : M.toFilter.IsFree) (hMm : M.IsMaximal) :
    IsMaximalFreeIdeal ((fun S : Set α ↦ e '' S) '' (M : Set (Set α))) := by
  rw [isMaximalFreeIdeal_iff_mem_or_compl_mem]
  have hfree : IsFreeIdeal (M : Set (Set α)) := Ideal.isFree_toFilter_iff_isFreeIdeal.mp hMf
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun A ↦ ?_⟩
  · rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨A ∪ B, M.sup_mem hA hB, Set.image_union e A B⟩
  · rintro A _ hAB ⟨B', hB', rfl⟩
    refine ⟨e ⁻¹' A, M.lower (fun a ha ↦ ?_) hB', Set.image_preimage_eq A e.surjective⟩
    obtain ⟨b, hb, hba⟩ := hAB (show e a ∈ A from ha)
    exact e.injective hba ▸ hb
  · intro F hF
    refine ⟨e ⁻¹' F, hfree.finite_mem (hF.preimage e.injective.injOn),
      Set.image_preimage_eq F e.surjective⟩
  · rintro ⟨U, hU, hUeq⟩
    apply hfree.univ_notMem
    have hUimg : e '' U = Set.univ := hUeq
    have : U = Set.univ := Set.univ_subset_iff.mp fun a _ ↦ by
      have ha : e a ∈ e '' U := hUimg ▸ Set.mem_univ (e a)
      obtain ⟨b, hb, hba⟩ := ha
      exact e.injective hba ▸ hb
    exact this ▸ hU
  · rcases Ideal.mem_or_compl_mem_of_isMaximal M (e ⁻¹' A) with h | h
    · left
      exact ⟨e ⁻¹' A, h, Set.image_preimage_eq A e.surjective⟩
    · right
      refine ⟨(e ⁻¹' A)ᶜ, h, ?_⟩
      ext n
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_preimage]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro hn
        exact ⟨e.symm n, by simpa using hn, e.apply_symm_apply n⟩

/-- **Bartoszyński–Judah non-Baire-property theorem for finite intersections of maximal ideals**
(lifted via `α ≃ ℕ` from
`PaperLib.SetTheory.CantorIdeal.not_hasCantorBaireProperty_iInter_of_isMaximalFreeIdeal` in
`PaperLib.SetTheory.Combinatorics.CantorIdeal.Talagrand`): on a countable index type `α`, no ideal
`I` with free dual filter representable as `⨅ j : Fin k, M j` of finitely many maximal ideals has
a Baire-measurable Cantor image. -/
theorem not_baireMeasurableSet_of_iInf_isMaximal [Countable α]
    {I : Ideal (Set α)} (hI : I.toFilter.IsFree)
    (k : ℕ) (M : Fin k → Ideal (Set α)) (hM : ∀ j, (M j).IsMaximal)
    (hIM : I = ⨅ j, M j) :
    ¬ BaireMeasurableSet (charSeqEquiv α '' (I : Set (Set α))) := by
  classical
  cases k with
  | zero =>
    exfalso
    have huniv : (Set.univ : Set α) ∈ I := by
      rw [hIM, iInf, _root_.Order.Ideal.mem_sInf]
      simp
    exact (_root_.Order.Ideal.isProper_of_isFree_toFilter hI).top_notMem huniv
  | succ k' =>
    -- Step 1: Transport each `M j` along `e : α ≃ ℕ` to maximal free ideals on `ℕ`.
    have hinf : Infinite α := (_root_.Order.Ideal.isFree_toFilter_iff_isFreeIdeal.mp hI).infinite
    obtain ⟨den⟩ := nonempty_denumerable α
    let e : α ≃ ℕ := Denumerable.eqv α
    let 𝒥 : Fin (k' + 1) → Set (Set ℕ) := fun j ↦ (fun S : Set α ↦ e '' S) '' (M j : Set (Set α))
    have h𝒥 : ∀ j : Fin (k' + 1), IsMaximalFreeIdeal (𝒥 j) := by
      intro j
      have hMj_free : (M j).toFilter.IsFree :=
        _root_.Order.Ideal.isFree_toFilter_of_le hI (hM j).toIsProper (hIM ▸ iInf_le M j)
      exact isMaximalFreeIdeal_image_equiv hMj_free (hM j)
    have hnot : ¬ HasCantorBaireProperty (⋂ j : Fin (k' + 1), 𝒥 j) :=
      not_hasCantorBaireProperty_iInter_of_isMaximalFreeIdeal h𝒥
    -- Step 2: Identify the image of `I` with `⋂ j, 𝒥 j` and pull back along `piCongrLeft`.
    have hInter_eq :
        (⋂ j : Fin (k' + 1), 𝒥 j) = (fun S : Set α ↦ e '' S) '' (I : Set (Set α)) := by
      ext B
      simp only [Set.mem_iInter, Set.mem_image, SetLike.mem_coe, 𝒥]
      constructor
      · intro hB
        refine ⟨e ⁻¹' B, ?_, Set.image_preimage_eq B e.surjective⟩
        rw [hIM, iInf, _root_.Order.Ideal.mem_sInf]
        rintro J ⟨j, rfl⟩
        obtain ⟨S, hS, hSe⟩ := hB j
        have hSe' : S = e ⁻¹' B := by
          ext a
          rw [Set.mem_preimage, ← hSe]
          exact ⟨fun ha ↦ ⟨a, ha, rfl⟩, fun ⟨b, hb, hba⟩ ↦ e.injective hba ▸ hb⟩
        exact hSe' ▸ hS
      · rintro ⟨S, hS, rfl⟩ j
        refine ⟨S, ?_, rfl⟩
        have hle : I ≤ M j := hIM ▸ iInf_le M j
        exact hle hS
    let ψ : (ℕ → Bool) ≃ₜ (α → Bool) := (Homeomorph.piCongrLeft e).symm
    have hpre :
        ψ ⁻¹' (charSeqEquiv α '' (I : Set (Set α))) =
          charSeqEquiv ℕ '' (⋂ j : Fin (k' + 1), 𝒥 j) := by
      rw [hInter_eq, Equiv.image_eq_preimage_symm, Equiv.image_eq_preimage_symm]
      ext x
      simp only [Set.mem_preimage, Set.mem_image, SetLike.mem_coe, charSeqEquiv_symm_apply]
      have hψ : ∀ a : α, ψ x a = x (e a) := fun _ ↦ rfl
      have himg : e '' {a : α | ψ x a = true} = {n : ℕ | x n = true} := by
        ext n
        simp only [Set.mem_image, Set.mem_ofPred_eq, hψ]
        exact ⟨fun ⟨_, ha, hna⟩ ↦ hna ▸ ha,
          fun hn ↦ ⟨e.symm n, by simpa using hn, e.apply_symm_apply n⟩⟩
      constructor
      · intro h
        exact ⟨{a : α | ψ x a = true}, h, himg⟩
      · rintro ⟨S, hS, hSe⟩
        have heq : S = {a : α | ψ x a = true} := by
          ext a
          change a ∈ S ↔ ψ x a = true
          rw [hψ a]
          have : e a ∈ e '' S ↔ e a ∈ {n : ℕ | x n = true} := by rw [hSe]
          simp only [Set.mem_image, Set.mem_ofPred_eq] at this
          exact ⟨fun ha ↦ this.mp ⟨a, ha, rfl⟩, fun hx ↦ by
            obtain ⟨b, hb, hba⟩ := this.mpr hx
            exact e.injective hba ▸ hb⟩
        exact heq ▸ hS
    intro hBP
    apply hnot
    rw [hasCantorBaireProperty_iff, ← hpre]
    exact hBP.preimage ψ.continuous ψ.isOpenMap

private noncomputable def flipWhere (T : Set α) (x : α → Bool) (a : α) : Bool := by
  classical
  exact if a ∈ T then !x a else x a

private lemma flipWhere_apply_of_mem {T : Set α} {x : α → Bool} {a : α} (ha : a ∈ T) :
    flipWhere T x a = !x a := by
  classical
  simp [flipWhere, ha]

private lemma flipWhere_apply_of_notMem {T : Set α} {x : α → Bool} {a : α} (ha : a ∉ T) :
    flipWhere T x a = x a := by
  classical
  simp [flipWhere, ha]

private lemma flipWhere_involutive (T : Set α) : Function.Involutive (flipWhere T) := by
  intro x
  funext a
  by_cases ha : a ∈ T
  · simp [flipWhere_apply_of_mem ha]
  · simp [flipWhere_apply_of_notMem ha]

private lemma flipWhere_flipWhere (T₁ T₂ : Set α) (x : α → Bool) :
    flipWhere T₁ (flipWhere T₂ x) = flipWhere (symmDiff T₁ T₂) x := by
  funext a
  by_cases h₁ : a ∈ T₁ <;> by_cases h₂ : a ∈ T₂ <;>
    simp [flipWhere_apply_of_mem, flipWhere_apply_of_notMem, Set.mem_symmDiff, h₁, h₂]

private lemma flipWhere_empty : flipWhere (∅ : Set α) = id := by
  funext x a
  simp [flipWhere_apply_of_notMem]

private lemma measurable_flipWhere (T : Set α) : Measurable (flipWhere T) := by
  rw [measurable_pi_iff]
  intro a
  by_cases ha : a ∈ T
  · have heq : (fun x : α → Bool ↦ flipWhere T x a) = fun x ↦ !(x a) := by
      funext x
      exact flipWhere_apply_of_mem ha
    rw [heq]
    exact (measurable_of_countable Bool.not).comp (measurable_pi_apply a)
  · have heq : (fun x : α → Bool ↦ flipWhere T x a) = fun x ↦ x a := by
      funext x
      exact flipWhere_apply_of_notMem ha
    rw [heq]
    exact measurable_pi_apply a

private lemma bernoulliHalf_preimage_not (u : Set Bool) :
    PaperLib.MeasureTheory.Maharam.bernoulliHalf (Bool.not ⁻¹' u) =
      PaperLib.MeasureTheory.Maharam.bernoulliHalf u := by
  by_cases hf : false ∈ u <;> by_cases ht : true ∈ u
  · have hu : u = Set.univ := by ext b; cases b <;> simp [hf, ht]
    have hpre : Bool.not ⁻¹' u = Set.univ := by rw [hu, Set.preimage_univ]
    rw [hpre, hu]
  · have hu : u = {false} := by ext b; cases b <;> simp [hf, ht]
    have hpre : Bool.not ⁻¹' u = {true} := by ext b; cases b <;> simp [hu]
    rw [hpre, hu, PaperLib.MeasureTheory.Maharam.bernoulliHalf_singleton,
      PaperLib.MeasureTheory.Maharam.bernoulliHalf_singleton]
  · have hu : u = {true} := by ext b; cases b <;> simp [hf, ht]
    have hpre : Bool.not ⁻¹' u = {false} := by ext b; cases b <;> simp [hu]
    rw [hpre, hu, PaperLib.MeasureTheory.Maharam.bernoulliHalf_singleton,
      PaperLib.MeasureTheory.Maharam.bernoulliHalf_singleton]
  · have hu : u = ∅ := by ext b; cases b <;> simp [hf, ht]
    have hpre : Bool.not ⁻¹' u = ∅ := by rw [hu, Set.preimage_empty]
    rw [hpre, hu]

private lemma measurePreserving_flipWhere (T : Set α) :
    MeasurePreserving (flipWhere T) (PaperLib.MeasureTheory.Maharam.bernoulliProduct α)
      (PaperLib.MeasureTheory.Maharam.bernoulliProduct α) where
  measurable := measurable_flipWhere T
  map_eq := by
    rw [PaperLib.MeasureTheory.Maharam.bernoulliProduct_def]
    apply Measure.eq_infinitePi
    intro s t ht
    classical
    rw [Measure.map_apply (measurable_flipWhere T)
      (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
    let t' : α → Set Bool := fun i ↦ if i ∈ T then Bool.not ⁻¹' (t i) else t i
    have hpre : flipWhere T ⁻¹' Set.pi (s : Set α) t = Set.pi (s : Set α) t' := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, t']
      refine forall₂_congr fun i _ ↦ ?_
      by_cases hi : i ∈ T
      · simp [flipWhere_apply_of_mem hi, hi]
      · simp [flipWhere_apply_of_notMem hi, hi]
    rw [hpre, Measure.infinitePi_pi _ fun i _ ↦ MeasurableSet.of_discrete]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp [t']
    split_ifs
    · exact bernoulliHalf_preimage_not (t i)
    · rfl

private lemma charSeqEquiv_symm_flipWhere (T : Set α) (x : α → Bool) :
    (charSeqEquiv α).symm (flipWhere T x) = symmDiff ((charSeqEquiv α).symm x) T := by
  ext a
  simp only [charSeqEquiv_symm_apply, Set.mem_ofPred_eq, Set.mem_symmDiff]
  by_cases ha : a ∈ T
  · simp only [flipWhere_apply_of_mem ha, Bool.not_eq_true', ha, true_and]
    cases x a <;> simp
  · simp [flipWhere_apply_of_notMem ha, ha]

private lemma symmDiff_mem_ideal_iff {I : Ideal (Set α)} {A B : Set α} (hB : B ∈ I) :
    symmDiff A B ∈ I ↔ A ∈ I := by
  constructor
  · intro h
    have hsub : A ⊆ symmDiff A B ∪ B := by
      intro a ha
      by_cases haB : a ∈ B
      · exact Or.inr haB
      · exact Or.inl (Or.inl ⟨ha, haB⟩)
    exact I.lower hsub (I.sup_mem h hB)
  · intro hA
    exact I.lower symmDiff_subset_union (I.sup_mem hA hB)

private lemma preimage_flipWhere_finset_ideal {I : Ideal (Set α)} (hI : I.toFilter.IsFree)
    (F : Finset α) :
    flipWhere (F : Set α) ⁻¹' (charSeqEquiv α '' (I : Set (Set α))) =
      charSeqEquiv α '' (I : Set (Set α)) := by
  rw [Equiv.image_eq_preimage_symm]
  ext x
  simp only [Set.mem_preimage, SetLike.mem_coe, charSeqEquiv_symm_flipWhere]
  have hF : (F : Set α) ∈ I :=
    (_root_.Order.Ideal.isFree_toFilter_iff.mp hI).2
      (_root_.Order.Ideal.mem_toIdeal_cofinite_iff.mpr F.finite_toSet)
  exact symmDiff_mem_ideal_iff hF

private lemma inter_preimage_flipWhere_univ_eq_empty {I : Ideal (Set α)} (hI : I.IsProper) :
    (charSeqEquiv α '' (I : Set (Set α))) ∩
        flipWhere Set.univ ⁻¹' (charSeqEquiv α '' (I : Set (Set α))) = ∅ := by
  rw [Equiv.image_eq_preimage_symm]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, SetLike.mem_coe, charSeqEquiv_symm_flipWhere,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro hx hx'
  have hcompl :
      symmDiff ((charSeqEquiv α).symm x) Set.univ = ((charSeqEquiv α).symm x)ᶜ := by
    ext a
    simp [Set.mem_symmDiff]
  rw [hcompl] at hx'
  have huniv : (Set.univ : Set α) ∈ I := by
    rw [← Set.union_compl_self ((charSeqEquiv α).symm x)]
    exact I.sup_mem hx hx'
  exact hI.top_notMem huniv

private lemma bernoulliProduct_pi_inter_of_flip_invariant {B : Set (α → Bool)}
    (hB : MeasurableSet B) (hinv : ∀ a : α, flipWhere {a} ⁻¹' B = B) (F : Finset α)
    (t : α → Set Bool) :
    PaperLib.MeasureTheory.Maharam.bernoulliProduct α (Set.pi (F : Set α) t ∩ B) =
      PaperLib.MeasureTheory.Maharam.bernoulliProduct α B *
        PaperLib.MeasureTheory.Maharam.bernoulliProduct α (Set.pi (F : Set α) t) := by
  classical
  let μ := PaperLib.MeasureTheory.Maharam.bernoulliProduct α
  induction F using Finset.induction_on generalizing t with
  | empty => simp
  | @insert a F haF ih =>
    let F' : Finset α := insert a F
    change μ (Set.pi (F' : Set α) t ∩ B) = μ B * μ (Set.pi (F' : Set α) t)
    have hsingleton : ∀ b : Bool,
        μ (Set.pi (F' : Set α) (Function.update t a {b}) ∩ B) =
          (1 / 2 : ℝ≥0∞) * μ (Set.pi (F : Set α) t ∩ B) := by
      intro b
      let t₀ : α → Set Bool := Function.update t a {false}
      let t₁ : α → Set Bool := Function.update t a {true}
      have hm₁ : MeasurableSet (Set.pi (F' : Set α) t₁ ∩ B) :=
        (MeasurableSet.pi F'.countable_toSet fun _ _ ↦ MeasurableSet.of_discrete).inter hB
      have hdisj : Disjoint (Set.pi (F' : Set α) t₀ ∩ B) (Set.pi (F' : Set α) t₁ ∩ B) := by
        refine Set.disjoint_left.mpr fun x hx₀ hx₁ ↦ ?_
        have haF' : a ∈ (F' : Set α) := Finset.mem_coe.mpr (Finset.mem_insert_self a F)
        have h₀ : x a = false := by simpa [t₀] using hx₀.1 a haF'
        have h₁ : x a = true := by simpa [t₁] using hx₁.1 a haF'
        rw [h₀] at h₁
        exact Bool.false_ne_true h₁
      have hunion :
          (Set.pi (F' : Set α) t₀ ∩ B) ∪ (Set.pi (F' : Set α) t₁ ∩ B) =
            Set.pi (F : Set α) t ∩ B := by
        ext x
        simp only [F', Finset.coe_insert, Set.insert_pi, Set.mem_union, Set.mem_inter_iff,
          Set.mem_preimage, Function.eval, t₀, t₁, Function.update_self, Set.mem_singleton_iff]
        have hFcongr : ∀ b' : Bool,
            x ∈ Set.pi (F : Set α) (Function.update t a {b'}) ↔ x ∈ Set.pi (F : Set α) t := by
          intro b'
          simp only [Set.mem_pi, Finset.mem_coe]
          refine forall₂_congr fun i hiF ↦ ?_
          have hia : i ≠ a := fun h ↦ haF (h ▸ hiF)
          simp [Function.update_of_ne hia]
        rw [hFcongr false, hFcongr true]
        cases x a <;> simp
      have hpre :
          flipWhere {a} ⁻¹' (Set.pi (F' : Set α) t₁ ∩ B) = Set.pi (F' : Set α) t₀ ∩ B := by
        rw [Set.preimage_inter, hinv a]
        congr 1
        ext x
        simp only [F', Finset.coe_insert, Set.insert_pi, Set.mem_preimage, Set.mem_inter_iff,
          Set.mem_pi, Finset.mem_coe, t₀, t₁, Function.update_self, Set.mem_singleton_iff,
          flipWhere_apply_of_mem (Set.mem_singleton a), Bool.not_eq_true']
        refine and_congr_right fun _ ↦ forall₂_congr fun i hiF ↦ ?_
        have hia : i ≠ a := fun h ↦ haF (h ▸ hiF)
        simp [flipWhere_apply_of_notMem (Set.notMem_singleton_iff.mpr hia),
          Function.update_of_ne hia]
      have heq₀₁ : μ (Set.pi (F' : Set α) t₀ ∩ B) = μ (Set.pi (F' : Set α) t₁ ∩ B) := by
        rw [← hpre, (measurePreserving_flipWhere {a}).measure_preimage hm₁.nullMeasurableSet]
      have hsum :
          2 * μ (Set.pi (F' : Set α) (Function.update t a {b}) ∩ B) =
            μ (Set.pi (F : Set α) t ∩ B) := by
        rw [← hunion, measure_union hdisj hm₁, two_mul]
        cases b
        · change μ (Set.pi (F' : Set α) t₀ ∩ B) + μ (Set.pi (F' : Set α) t₀ ∩ B) = _
          rw [heq₀₁]
        · change μ (Set.pi (F' : Set α) t₁ ∩ B) + μ (Set.pi (F' : Set α) t₁ ∩ B) = _
          rw [← heq₀₁]
      rw [← hsum, ← mul_assoc, one_div,
        ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp), one_mul]
    have hmeas_singleton : ∀ b : Bool, t a = {b} →
        μ (Set.pi (F' : Set α) t) = (1 / 2 : ℝ≥0∞) * μ (Set.pi (F : Set α) t) := by
      intro b htb
      rw [show μ = PaperLib.MeasureTheory.Maharam.bernoulliProduct α from rfl,
        PaperLib.MeasureTheory.Maharam.bernoulliProduct_def,
        Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete,
        Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete,
        Finset.prod_insert haF, htb, PaperLib.MeasureTheory.Maharam.bernoulliHalf_singleton]
    by_cases hf : false ∈ t a <;> by_cases ht : true ∈ t a
    · have hta : t a = Set.univ := by ext x; cases x <;> simp [hf, ht]
      have hpi_eq : Set.pi (F' : Set α) t = Set.pi (F : Set α) t := by
        ext x; simp [F', Finset.coe_insert, Set.insert_pi, hta]
      rw [hpi_eq, ih]
    · have hta : t a = {false} := by ext x; cases x <;> simp [hf, ht]
      have hupd : Function.update t a {false} = t := by
        ext i; by_cases hia : i = a <;> simp [hta, hia, Function.update_of_ne]
      have hs := hsingleton false
      rw [hupd] at hs
      rw [hs, ih, hmeas_singleton false hta]
      ring
    · have hta : t a = {true} := by ext x; cases x <;> simp [hf, ht]
      have hupd : Function.update t a {true} = t := by
        ext i; by_cases hia : i = a <;> simp [hta, hia, Function.update_of_ne]
      have hs := hsingleton true
      rw [hupd] at hs
      rw [hs, ih, hmeas_singleton true hta]
      ring
    · have hta : t a = ∅ := by ext x; cases x <;> simp [hf, ht]
      have hpi_eq : Set.pi (F' : Set α) t = ∅ := by
        simp [F', Finset.coe_insert, Set.insert_pi, hta]
      simp [hpi_eq]

private lemma bernoulliProduct_eq_zero_or_one_of_flip_invariant {B : Set (α → Bool)}
    (hB : MeasurableSet B) (hinv : ∀ a : α, flipWhere {a} ⁻¹' B = B) :
    PaperLib.MeasureTheory.Maharam.bernoulliProduct α B = 0 ∨
      PaperLib.MeasureTheory.Maharam.bernoulliProduct α B = 1 := by
  let μ := PaperLib.MeasureTheory.Maharam.bernoulliProduct α
  by_cases hB0 : μ B = 0
  · exact Or.inl hB0
  · right
    have hBtop : μ B ≠ ⊤ := measure_ne_top μ B
    let ν : Measure (α → Bool) := (μ B)⁻¹ • μ.restrict B
    have hν_eq : ν = μ := by
      rw [show μ = PaperLib.MeasureTheory.Maharam.bernoulliProduct α from rfl,
        PaperLib.MeasureTheory.Maharam.bernoulliProduct_def]
      apply Measure.eq_infinitePi
      intro F t ht
      have hmF : MeasurableSet (Set.pi (F : Set α) t) :=
        MeasurableSet.pi F.countable_toSet fun i _ ↦ ht i
      simp only [ν, smul_apply, Measure.restrict_apply hmF, smul_eq_mul]
      rw [bernoulliProduct_pi_inter_of_flip_invariant hB hinv F t, ← mul_assoc,
        ENNReal.inv_mul_cancel hB0 hBtop, one_mul,
        PaperLib.MeasureTheory.Maharam.bernoulliProduct_def,
        Measure.infinitePi_pi _ fun i _ ↦ ht i]
    have hval : ν B = μ B := congrArg (fun m : Measure (α → Bool) ↦ m B) hν_eq
    simp only [ν, smul_apply, Measure.restrict_apply hB, Set.inter_self, smul_eq_mul,
      ENNReal.inv_mul_cancel hB0 hBtop] at hval
    exact hval.symm

private lemma bernoulliProduct_eq_zero_of_isHaarMeasurable [Countable α]
    {I : Ideal (Set α)} (hI : I.toFilter.IsFree) (hH : IsHaarMeasurable I) :
    PaperLib.MeasureTheory.Maharam.bernoulliProduct α
      (charSeqEquiv α '' (I : Set (Set α))) = 0 := by
  classical
  set μ : Measure (α → Bool) := PaperLib.MeasureTheory.Maharam.bernoulliProduct α
  set S : Set (α → Bool) := charSeqEquiv α '' (I : Set (Set α))
  let B₀ : Set (α → Bool) := toMeasurable μ S
  have hB₀_meas : MeasurableSet B₀ := measurableSet_toMeasurable μ S
  have hSB₀ : S ⊆ B₀ := subset_toMeasurable μ S
  have hB₀S_null : μ (B₀ \ S) = 0 := (ae_eq_set.mp hH.toMeasurable_ae_eq).1
  let B : Set (α → Bool) := ⋃ F : Finset α, flipWhere (F : Set α) ⁻¹' B₀
  have hB_meas : MeasurableSet B :=
    MeasurableSet.iUnion fun F ↦ hB₀_meas.preimage (measurable_flipWhere _)
  have hSB : S ⊆ B := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨∅, ?_⟩
    simpa [flipWhere_empty] using hSB₀ hx
  have hBS_null : μ (B \ S) = 0 := by
    have hdiff : B \ S = ⋃ F : Finset α, flipWhere (F : Set α) ⁻¹' (B₀ \ S) := by
      ext x
      simp only [B, Set.mem_sdiff, Set.mem_iUnion, Set.mem_preimage]
      constructor
      · rintro ⟨⟨F, hxF⟩, hxS⟩
        refine ⟨F, hxF, fun h ↦ hxS ?_⟩
        have h' : x ∈ flipWhere (F : Set α) ⁻¹' S := h
        rwa [preimage_flipWhere_finset_ideal hI F] at h'
      · rintro ⟨F, hxF, hxFS⟩
        refine ⟨⟨F, hxF⟩, fun hxS ↦ hxFS ?_⟩
        have h' : x ∈ flipWhere (F : Set α) ⁻¹' S := by
          rwa [preimage_flipWhere_finset_ideal hI F]
        exact h'
    rw [hdiff]
    refine measure_iUnion_null fun F ↦ ?_
    have hpres := measurePreserving_flipWhere (F : Set α)
    have hsub : flipWhere (F : Set α) ⁻¹' (B₀ \ S) ⊆
        flipWhere (F : Set α) ⁻¹' toMeasurable μ (B₀ \ S) :=
      Set.preimage_mono (subset_toMeasurable μ _)
    refine measure_mono_null hsub ?_
    rw [hpres.measure_preimage (measurableSet_toMeasurable μ _).nullMeasurableSet,
      measure_toMeasurable, hB₀S_null]
  have hB_inv : ∀ a : α, flipWhere {a} ⁻¹' B = B := by
    have hfin : ∀ E : Finset α, flipWhere (E : Set α) ⁻¹' B ⊆ B := by
      intro E x hx
      rcases Set.mem_iUnion.mp hx with ⟨F, hxF⟩
      refine Set.mem_iUnion.mpr ⟨symmDiff F E, ?_⟩
      change flipWhere ((symmDiff F E : Finset α) : Set α) x ∈ B₀
      rw [Finset.coe_symmDiff, ← flipWhere_flipWhere]
      exact hxF
    intro a
    have hsub_a : flipWhere {a} ⁻¹' B ⊆ B := by
      simpa [Finset.coe_singleton] using hfin {a}
    refine Set.Subset.antisymm hsub_a fun x hx ↦ ?_
    have hx' : flipWhere {a} x ∈ flipWhere {a} ⁻¹' B := by
      change flipWhere {a} (flipWhere {a} x) ∈ B
      rwa [flipWhere_involutive]
    exact hsub_a hx'
  rcases bernoulliProduct_eq_zero_or_one_of_flip_invariant hB_meas hB_inv with hB0 | hB1
  · exact measure_mono_null hSB hB0
  · exfalso
    have hBc_null : μ Bᶜ = 0 := by
      rw [measure_compl hB_meas (measure_ne_top μ B), measure_univ, hB1, tsub_self]
    have hSc_sub : Sᶜ ⊆ Bᶜ ∪ (B \ S) := by
      intro x hxS
      by_cases hxB : x ∈ B
      · exact Or.inr ⟨hxB, hxS⟩
      · exact Or.inl hxB
    have hSc_null : μ Sᶜ = 0 :=
      measure_mono_null hSc_sub (measure_union_null hBc_null hBS_null)
    have hSc_univ_null : μ (flipWhere Set.univ ⁻¹' Sᶜ) = 0 := by
      have hpres := measurePreserving_flipWhere (Set.univ : Set α)
      refine measure_mono_null (Set.preimage_mono (subset_toMeasurable μ Sᶜ)) ?_
      rw [hpres.measure_preimage (measurableSet_toMeasurable μ Sᶜ).nullMeasurableSet,
        measure_toMeasurable, hSc_null]
    have huniv_eq : (Set.univ : Set (α → Bool)) = Sᶜ ∪ flipWhere Set.univ ⁻¹' Sᶜ := by
      rw [Set.preimage_compl, ← Set.compl_inter,
        inter_preimage_flipWhere_univ_eq_empty (_root_.Order.Ideal.isProper_of_isFree_toFilter hI),
        Set.compl_empty]
    have huniv_null : μ Set.univ = 0 := by
      rw [huniv_eq]
      exact measure_union_null hSc_null hSc_univ_null
    have huniv_one : μ Set.univ = 1 := measure_univ
    rw [huniv_one] at huniv_null
    exact one_ne_zero huniv_null

private lemma exists_fintype_flipWhere_cover_of_iInf_isMaximal {I : Ideal (Set α)}
    (k : ℕ) (M : Fin k → Ideal (Set α)) (hM : ∀ j, (M j).IsMaximal) (hI : I = ⨅ j, M j) :
    ∃ (m : ℕ) (T : (Fin m → Bool) → Set α),
      (⋃ ε : Fin m → Bool, flipWhere (T ε) ⁻¹' (charSeqEquiv α '' (I : Set (Set α)))) =
        Set.univ := by
  classical
  let 𝒜 : Finset (Ideal (Set α)) := Finset.univ.image M
  let m : ℕ := 𝒜.card
  let e : Fin m ≃ 𝒜 := 𝒜.equivFin.symm
  let N : Fin m → Ideal (Set α) := fun r ↦ (e r).1
  have hN_inj : Function.Injective N := fun r₁ r₂ h ↦ e.injective (Subtype.ext h)
  have hN_max : ∀ r : Fin m, (N r).IsMaximal := by
    intro r
    rcases Finset.mem_image.mp (e r).2 with ⟨j, -, hj⟩
    change M j = N r at hj
    rw [← hj]
    exact hM j
  have hmem_I_iff : ∀ A : Set α, A ∈ I ↔ ∀ r : Fin m, A ∈ N r := by
    intro A
    rw [hI, iInf, _root_.Order.Ideal.mem_sInf]
    simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
    constructor
    · intro h r
      rcases Finset.mem_image.mp (e r).2 with ⟨j, -, hj⟩
      change M j = N r at hj
      rw [← hj]
      exact h j
    · intro h j
      have hj𝒜 : M j ∈ 𝒜 := Finset.mem_image_of_mem M (Finset.mem_univ j)
      simpa [N] using h (e.symm ⟨M j, hj𝒜⟩)
  have hsep : ∀ r s : Fin m, r < s → ∃ W : Set α, Wᶜ ∈ N r ∧ W ∈ N s := by
    intro r s hrs
    have hne : N r ≠ N s := fun h ↦ hrs.ne (hN_inj h)
    have hex : ∃ A : Set α, ¬ (A ∈ N r ↔ A ∈ N s) := by
      by_contra! hall
      exact hne (SetLike.ext hall)
    rcases hex with ⟨A, hA⟩
    by_cases hAr : A ∈ N r
    · have hAs : A ∉ N s := fun h ↦ hA ⟨fun _ ↦ h, fun _ ↦ hAr⟩
      have hAc : Aᶜ ∈ N s :=
        (@_root_.Order.Ideal.mem_or_compl_mem_of_isMaximal _ _ (hN_max s) A).resolve_left hAs
      exact ⟨Aᶜ, by simpa using hAr, hAc⟩
    · have hAs : A ∈ N s := by
        by_contra hAs
        exact hA ⟨fun h ↦ (hAr h).elim, fun h ↦ (hAs h).elim⟩
      have hAc : Aᶜ ∈ N r :=
        (@_root_.Order.Ideal.mem_or_compl_mem_of_isMaximal _ _ (hN_max r) A).resolve_left hAr
      exact ⟨A, hAc, hAs⟩
  let W : Fin m → Fin m → Set α := fun r s ↦
    if hrs : r < s then (hsep r s hrs).choose else ∅
  let D : Fin m → Fin m → Set α := fun r s ↦
    if r < s then W r s else (W s r)ᶜ
  have hD_compl : ∀ r s : Fin m, r ≠ s → (D r s)ᶜ ∈ N r := by
    intro r s hrs
    rcases lt_or_gt_of_ne hrs with hlt | hgt
    · simpa [D, W, hlt] using (hsep r s hlt).choose_spec.1
    · have hnot : ¬ r < s := not_lt.mpr hgt.le
      simpa [D, W, hnot, hgt] using (hsep s r hgt).choose_spec.2
  let C : Fin m → Set α := fun r ↦ ⋂ (s : Fin m) (_ : r ≠ s), D r s
  have hC_disj : Pairwise (Disjoint on C) := by
    intro r s hrs
    refine Set.disjoint_left.mpr fun a har has ↦ ?_
    have hdrs : a ∈ D r s := (Set.mem_iInter₂.mp har) s hrs
    have hdsr : a ∈ D s r := (Set.mem_iInter₂.mp has) r hrs.symm
    rcases lt_or_gt_of_ne hrs with hlt | hgt
    · have hnot : ¬ s < r := not_lt.mpr hlt.le
      simp only [D, hlt, ↓reduceIte, hnot] at hdrs hdsr
      exact hdsr hdrs
    · have hnot : ¬ r < s := not_lt.mpr hgt.le
      simp only [D, hnot, ↓reduceIte, hgt] at hdrs hdsr
      exact hdrs hdsr
  have hC_compl_mem : ∀ r : Fin m, (C r)ᶜ ∈ N r := by
    intro r
    have hcompl : (C r)ᶜ = ⋃ s ∈ Finset.univ.filter (fun s : Fin m ↦ r ≠ s), (D r s)ᶜ := by
      ext a
      simp [C]
    rw [hcompl]
    have hfin_mem : ∀ (S : Finset (Fin m)),
        (∀ s ∈ S, (D r s)ᶜ ∈ N r) → (⋃ s ∈ S, (D r s)ᶜ) ∈ N r := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
        exact (N r).bot_mem
      | @insert s S _ ih =>
        intro hS
        rw [Finset.set_biUnion_insert]
        exact (N r).sup_mem (hS s (Finset.mem_insert_self s S))
          (ih fun t ht ↦ hS t (Finset.mem_insert_of_mem ht))
    exact hfin_mem _ fun s hs ↦ hD_compl r s (Finset.mem_filter.mp hs).2
  refine ⟨m, fun ε ↦ ⋃ r : Fin m, if ε r = true then C r else ∅, ?_⟩
  ext x
  simp only [Set.mem_iUnion, Set.mem_preimage, Equiv.image_eq_preimage_symm, SetLike.mem_coe,
    charSeqEquiv_symm_flipWhere, Set.mem_univ, iff_true]
  set A : Set α := (charSeqEquiv α).symm x
  refine ⟨fun r ↦ decide (A ∉ N r), (hmem_I_iff _).mpr fun r₀ ↦ ?_⟩
  set T : Set α := ⋃ r : Fin m, if decide (A ∉ N r) = true then C r else ∅
  have hsub_union : symmDiff A T ⊆ (symmDiff A T ∩ C r₀) ∪ (C r₀)ᶜ := by
    intro a ha
    by_cases haC : a ∈ C r₀
    · exact Or.inl ⟨ha, haC⟩
    · exact Or.inr haC
  refine (N r₀).lower hsub_union ((N r₀).sup_mem ?_ (hC_compl_mem r₀))
  by_cases hAr₀ : A ∈ N r₀
  · have hsub : symmDiff A T ∩ C r₀ ⊆ A := by
      rintro a ⟨ha_sd, haCr₀⟩
      have haT : a ∉ T := by
        intro haT
        rcases Set.mem_iUnion.mp haT with ⟨r, har⟩
        by_cases hrr₀ : r = r₀
        · subst hrr₀
          simp [hAr₀] at har
        · split_ifs at har with hdec
          · exact Set.disjoint_left.mp (hC_disj hrr₀) har haCr₀
          · exact har
      rcases ha_sd with ⟨haA, _⟩ | ⟨haT', _⟩
      · exact haA
      · exact (haT haT').elim
    exact (N r₀).lower hsub hAr₀
  · have hAc : Aᶜ ∈ N r₀ :=
      (@_root_.Order.Ideal.mem_or_compl_mem_of_isMaximal _ _ (hN_max r₀) A).resolve_left hAr₀
    have hsub : symmDiff A T ∩ C r₀ ⊆ Aᶜ := by
      rintro a ⟨ha_sd, haCr₀⟩
      have haT : a ∈ T := by
        refine Set.mem_iUnion.mpr ⟨r₀, ?_⟩
        simpa [hAr₀] using haCr₀
      rcases ha_sd with ⟨_, hnaT⟩ | ⟨_, hnaA⟩
      · exact (hnaT haT).elim
      · exact hnaA
    exact (N r₀).lower hsub hAc

/-- **Talagrand–Sierpiński non-Haar-measurability theorem for finite intersections of maximal
ideals**: on a countable index type `α`, no ideal `I` with free dual filter representable as
`⨅ j : Fin k, M j` of finitely many maximal ideals is Haar measurable with respect to
`PaperLib.MeasureTheory.Maharam.bernoulliProduct α`. -/
theorem not_isHaarMeasurable_of_iInf_isMaximal [Countable α]
    {I : Ideal (Set α)} (hI : I.toFilter.IsFree)
    (k : ℕ) (M : Fin k → Ideal (Set α)) (hM : ∀ j, (M j).IsMaximal)
    (hIM : I = ⨅ j, M j) :
    ¬ IsHaarMeasurable I := by
  intro hHaar
  have hzero :
      PaperLib.MeasureTheory.Maharam.bernoulliProduct α
        (charSeqEquiv α '' (I : Set (Set α))) = 0 :=
    bernoulliProduct_eq_zero_of_isHaarMeasurable hI hHaar
  obtain ⟨m, T, hcover⟩ := exists_fintype_flipWhere_cover_of_iInf_isMaximal k M hM hIM
  let μ := PaperLib.MeasureTheory.Maharam.bernoulliProduct α
  let S := charSeqEquiv α '' (I : Set (Set α))
  have huniv_zero : μ Set.univ = 0 := by
    rw [← hcover]
    refine measure_iUnion_null fun ε ↦ ?_
    have hpres := measurePreserving_flipWhere (T ε)
    refine measure_mono_null (Set.preimage_mono (subset_toMeasurable μ S)) ?_
    rw [hpres.measure_preimage (measurableSet_toMeasurable μ S).nullMeasurableSet,
      measure_toMeasurable, hzero]
  have huniv_one : μ Set.univ = 1 := measure_univ
  rw [huniv_one] at huniv_zero
  exact one_ne_zero huniv_zero

/-- On a countable index type `α`, no maximal ideal with free dual filter has a Baire-measurable
Cantor image. -/
theorem not_baireMeasurableSet_of_isMaximal [Countable α] (I : Ideal (Set α))
    (hI : I.toFilter.IsFree) [hM : I.IsMaximal] :
    ¬ BaireMeasurableSet (charSeqEquiv α '' (I : Set (Set α))) :=
  not_baireMeasurableSet_of_iInf_isMaximal hI 1 (fun _ ↦ I) (fun _ ↦ hM)
    (le_antisymm (le_iInf fun _ ↦ le_rfl) (iInf_le _ 0))

/-- On a countable index type `α`, no maximal ideal with free dual filter is Haar measurable with
respect to `PaperLib.MeasureTheory.Maharam.bernoulliProduct α`. -/
theorem not_isHaarMeasurable_of_isMaximal [Countable α] (I : Ideal (Set α))
    (hI : I.toFilter.IsFree) [hM : I.IsMaximal] : ¬ IsHaarMeasurable I :=
  not_isHaarMeasurable_of_iInf_isMaximal hI 1 (fun _ ↦ I) (fun _ ↦ hM)
    (le_antisymm (le_iInf fun _ ↦ le_rfl) (iInf_le _ 0))

/-! ### Hereditary non-maximality of trace ideals and countable coideal partitions -/

/-- If an ideal `I` with free dual filter on a countable index type `α` hereditarily has the
property of Baire, then for every `C ∈ Set.coideal (I : Set (Set α))` the trace ideal `I.trace C`
is non-maximal. -/
theorem not_isMaximal_trace_of_hasHereditaryBaireProperty [Countable α]
    {I : Ideal (Set α)} (hI : I.toFilter.IsFree) (hBP : HasHereditaryBaireProperty I)
    {C : Set α} (hC : C ∈ coideal (I : Set (Set α))) : ¬ (I.trace C).IsMaximal := by
  have htrace_free : (I.trace C).toFilter.IsFree := _root_.Order.Ideal.isFree_toFilter_trace hI hC
  intro hmax
  exact @not_baireMeasurableSet_of_isMaximal C _ (I.trace C) htrace_free hmax (hBP C hC)

/-- If an ideal `I` with free dual filter on a countable index type `α` is hereditarily Haar
measurable, then for every `C ∈ Set.coideal (I : Set (Set α))` the trace ideal `I.trace C` is
non-maximal. -/
theorem not_isMaximal_trace_of_isHereditaryHaarMeasurable [Countable α]
    {I : Ideal (Set α)} (hI : I.toFilter.IsFree) (hH : IsHereditaryHaarMeasurable I)
    {C : Set α} (hC : C ∈ coideal (I : Set (Set α))) : ¬ (I.trace C).IsMaximal := by
  have htrace_free : (I.trace C).toFilter.IsFree := _root_.Order.Ideal.isFree_toFilter_trace hI hC
  intro hmax
  exact @not_isHaarMeasurable_of_isMaximal C _ (I.trace C) htrace_free hmax (hH C hC)

/-- Every ideal with free dual filter on a countable index type `α` whose Cantor image is Baire
measurable admits an `ℕ`-indexed pairwise disjoint partition of `Set.univ` into `I`-positive
(`PaperLib.SetTheory.CantorIdeal.coideal (I : Set (Set α))`) sets. -/
theorem exists_nat_partition_coideal_of_baireMeasurable [Countable α]
    {I : Ideal (Set α)} (hI : I.toFilter.IsFree)
    (hBP : BaireMeasurableSet (charSeqEquiv α '' (I : Set (Set α)))) :
    ∃ P : ℕ → Set α, Pairwise (Disjoint on P) ∧ (⋃ n, P n) = Set.univ ∧
      ∀ n, P n ∈ coideal (I : Set (Set α)) :=
  (_root_.Order.Ideal.exists_nat_partition_coideal_iff
    (_root_.Order.Ideal.isProper_of_isFree_toFilter hI)).mpr fun ⟨k, M, hM, hEq⟩ ↦
      not_baireMeasurableSet_of_iInf_isMaximal hI k M hM hEq hBP

/-- Every Haar-measurable ideal with free dual filter on a countable index type `α` admits an
`ℕ`-indexed pairwise disjoint partition of `Set.univ` into `I`-positive
(`PaperLib.SetTheory.CantorIdeal.coideal (I : Set (Set α))`) sets. -/
theorem exists_nat_partition_coideal_of_isHaarMeasurable [Countable α]
    {I : Ideal (Set α)} (hI : I.toFilter.IsFree) (hH : IsHaarMeasurable I) :
    ∃ P : ℕ → Set α, Pairwise (Disjoint on P) ∧ (⋃ n, P n) = Set.univ ∧
      ∀ n, P n ∈ coideal (I : Set (Set α)) :=
  (_root_.Order.Ideal.exists_nat_partition_coideal_iff
    (_root_.Order.Ideal.isProper_of_isFree_toFilter hI)).mpr fun ⟨k, M, hM, hEq⟩ ↦
      not_isHaarMeasurable_of_iInf_isMaximal hI k M hM hEq hH

/-- If an ideal `I` with free dual filter on a countable index type `α` hereditarily has the
property of Baire, then every `C ∈ Set.coideal (I : Set (Set α))` contains an `ℕ`-indexed pairwise
disjoint sequence of `I`-positive subsets. -/
theorem exists_nat_disjoint_coideal_subset_of_hasHereditaryBaireProperty [Countable α]
    {I : Ideal (Set α)} (hI : I.toFilter.IsFree) (hBP : HasHereditaryBaireProperty I)
    {C : Set α} (hC : C ∈ coideal (I : Set (Set α))) :
    ∃ D : ℕ → Set α, Pairwise (Disjoint on D) ∧
      ∀ n, D n ⊆ C ∧ D n ∈ coideal (I : Set (Set α)) :=
  _root_.Order.Ideal.exists_nat_disjoint_coideal_subset
    (fun _ hB ↦ not_isMaximal_trace_of_hasHereditaryBaireProperty hI hBP hB) hC

/-- If an ideal `I` with free dual filter on a countable index type `α` is hereditarily Haar
measurable, then every `C ∈ Set.coideal (I : Set (Set α))` contains an `ℕ`-indexed pairwise
disjoint sequence of `I`-positive subsets. -/
theorem exists_nat_disjoint_coideal_subset_of_isHereditaryHaarMeasurable [Countable α]
    {I : Ideal (Set α)} (hI : I.toFilter.IsFree) (hH : IsHereditaryHaarMeasurable I)
    {C : Set α} (hC : C ∈ coideal (I : Set (Set α))) :
    ∃ D : ℕ → Set α, Pairwise (Disjoint on D) ∧
      ∀ n, D n ⊆ C ∧ D n ∈ coideal (I : Set (Set α)) :=
  _root_.Order.Ideal.exists_nat_disjoint_coideal_subset
    (fun _ hB ↦ not_isMaximal_trace_of_isHereditaryHaarMeasurable hI hH hB) hC

end ZeroOneObstructions

end PaperLib.Order.Ideal
