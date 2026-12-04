/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Pcf.ExactUpperBoundGenerator.PcfGenerators
public import PaperLib.SetTheory.Pcf.ReducedProductScale.ShelahPcfTrueCofinalityJbdIdeal

/-!
# Shelah PCF Theory: Localization, Ideal Compactness, and the Good-Point Dichotomy

This module develops structural localization, filtered generator compactness, additive locality,
singular-limit successor jumps, and Shelah's scale-club good-point dichotomy under standard Lean
axioms, unifying the `Set Cardinal`-based `pcfSpectrum` / `shelahBoundedIdeal` API with the
family-based `pcfSet` / `pcfLtIdeal` / `IsPcfGenerator` / `IsExactUpperBoundModIdeal` API:

1. **Spectrum–ideal bridges, hull size, and transitive closure**:
   exact equivalence between `pcfSpectrum A` and `pcfSet` (via `Shrink.{u} A` and via
   `Cardinal.lift.{u + 1}`), exact ideal identities `shelahBoundedIdeal A lam = pcfLtIdeal ...`
   and `shelahBoundedIdeal A (Order.succ lam) = pcfLeIdeal ...`, ideal-jump characterization
   `lam ∈ pcfSpectrum A ↔ shelahBoundedIdeal A (Order.succ lam) ≠ shelahBoundedIdeal A lam`, and
   exact transitive closure `pcfSpectrum (pcfSpectrum A) = pcfSpectrum A`.
2. **Filtered $J_{<\lambda}$ ideal, single-set generators, and exact upper bounds**:
   existence of single-set generators `B_lam : Set A` with
   `shelahBoundedIdeal A (Order.succ lam) = shelahBoundedIdeal A lam ⊔ Order.Ideal.principal B_lam`,
   `B_lam ∉ shelahBoundedIdeal A lam`, true cofinality `lam` on `J_{<lam} ↾ B_lam`, exact upper
   bound realization `fun a ↦ a.1.ord`, uniqueness modulo `J_{<lam}[A]`, and filtered generator
   basis compactness.
3. **Generator additive locality, singular-limit no-gap, and good-point dichotomy**:
   `PaperLib.SetTheory.Pcf.IsGoodScalePoint` and Shelah's scale-club good-point / exact-upper-bound
   dichotomy, additive locality on small subsets `S ⊆ pcfSpectrum A` (`#S ≤ #A`), the
   singular-limit jump `Order.succ (sSup S) ≤ max (pcfSpectrum S) ∈ pcfSpectrum A`, generator
   localization `IsGreatest (pcfSpectrum (Subtype.val '' B_lam)) lam`, and finite-union additivity.

## Main definitions

* `PaperLib.SetTheory.Pcf.IsGoodScalePoint`: good scale point of regular cofinality `κ` below `δ`
  for an ordinal sequence modulo an ideal `I`.

## Main results

* `PaperLib.SetTheory.Pcf.pcfSpectrum_eq_pcfSet`,
  `PaperLib.SetTheory.Pcf.lift_image_pcfSpectrum_eq_pcfSet`,
  `PaperLib.SetTheory.Pcf.shelahBoundedIdeal_eq_pcfLtIdeal`,
  `PaperLib.SetTheory.Pcf.shelahBoundedIdeal_succ_eq_pcfLeIdeal`,
  `PaperLib.SetTheory.Pcf.mem_shelahBoundedIdeal_iff_mem_pcfLtIdeal`: bridges between the
  `Set Cardinal` and family-indexed PCF frameworks.
* `PaperLib.SetTheory.Pcf.pcfSpectrum_empty`,
  `PaperLib.SetTheory.Pcf.mem_pcfSpectrum_iff_shelahBoundedIdeal_succ_ne`,
  `PaperLib.SetTheory.Pcf.pcfSpectrum_pcfSpectrum_eq`,
  `PaperLib.SetTheory.Pcf.pcfBasicProperties_hullSize_leTwoPowCardA`: ideal-jump characterization,
  exact transitive closure, hull cardinality bound, and `max pcf`.
* `PaperLib.SetTheory.Pcf.symmDiff_mem_of_shelahBoundedIdeal_succ_eq`,
  `PaperLib.SetTheory.Pcf.exists_pcfGenerator_of_mem_pcfSpectrum`,
  `PaperLib.SetTheory.Pcf.mem_shelahBoundedIdeal_iff_exists_finset_generator_cover`,
  `PaperLib.SetTheory.Pcf.shelahBoundedIdeal_eq_biSup_principal`,
  `PaperLib.SetTheory.Pcf.shelahJltLambda_normalFiltered_trueCofinality`: single-set generators,
  exact upper bound realization, uniqueness, and filtered generator compactness.
* `PaperLib.SetTheory.Pcf.isGoodScalePoint_of_isExactUpperBoundModIdeal`,
  `PaperLib.SetTheory.Pcf.cof_iSup_good_eq_of_isGoodScalePoint`,
  `PaperLib.SetTheory.Pcf.cof_iSup_eq_of_isGoodScalePoint_of_monotone`: Shelah's scale-club
  good-point theorem and cofinality preservation on the good locus.
* `PaperLib.SetTheory.Pcf.isStronglyProgressive_of_subset_pcfSpectrum`,
  `PaperLib.SetTheory.Pcf.isGreatest_pcfSpectrum_image_of_generator`,
  `PaperLib.SetTheory.Pcf.pcfSpectrum_union_eq`,
  `PaperLib.SetTheory.Pcf.pcfSpectrum_biUnion_finset`,
  `PaperLib.SetTheory.Pcf.pcfGenerator_additiveLocality_noInaccessibleGap`: additive locality,
  singular-limit successor jump, generator spectrum localization, and finite-union additivity.
* `PaperLib.SetTheory.Pcf.sSup_infiniteStronglyProgressiveSet`,
  `PaperLib.SetTheory.Pcf.isSingular_sSup_infiniteStronglyProgressiveSet`,
  `PaperLib.SetTheory.Pcf.infiniteStronglyProgressiveSet_succ_sSup_le_max`,
  `PaperLib.SetTheory.Pcf.exists_isGoodScalePoint_cof_iSup_ne`: canonical singular-limit and
  good-point sharpness results.

## References

* S. Shelah, *Cardinal Arithmetic* (1994), Oxford Logic Guides, vol. 29, Oxford University Press,
  Chapters I, II, and VIII.
* T. Jech, *Set Theory* (2003), 3rd millennium ed., Springer Monographs in Mathematics,
  Springer-Verlag, Berlin, Chapter 24, ISBN 978-3-540-44085-7.

## Tags

set theory, pcf theory, possible cofinalities, bounded ideal, exact upper bound, good scale point
-/

public section

open Function Set
open SetTheory.FodorPcfProper SetTheory.WadgeMeasurablePcfGen
open scoped Cardinal Ordinal

universe u v

namespace PaperLib.SetTheory.Pcf

/-! ### Section 1: Bridges Between `pcfSpectrum`/`shelahBoundedIdeal` and `pcfSet`/`pcfLtIdeal` -/

section SpectrumIdealBridges

private lemma lift_mk_shrink {α : Type (u + 1)} [Small.{u} α] :
    Cardinal.lift.{u + 1} #(Shrink.{u} α) = #α := by
  have h := Cardinal.lift_mk_eq'.mpr ⟨(equivShrink α).symm⟩
  rwa [Cardinal.lift_id'.{u, u + 1}] at h

private lemma orderIso_ord_toType_lift (c : Cardinal.{u}) :
    Nonempty (c.ord.ToType ≃o (Cardinal.lift.{v} c).ord.ToType) := by
  have h : Ordinal.lift.{max u v, u} (Ordinal.type fun x1 x2 : c.ord.ToType ↦ x1 < x2) =
      Ordinal.lift.{u, max u v}
        (Ordinal.type fun x1 x2 : (Cardinal.lift.{v} c).ord.ToType ↦ x1 < x2) := by
    rw [Ordinal.type_toType, Ordinal.type_toType, ← Cardinal.lift_ord, Ordinal.lift_umax.{u, v},
      Ordinal.lift_id'.{u, v}]
  obtain ⟨r⟩ := Ordinal.lift_type_eq.{u, max u v, 0}.mp h
  exact ⟨OrderIso.ofRelIsoLT r⟩

private lemma isTrueCofinality_congr {ι : Type*} {J : Order.Ideal (Set ι)}
    {α β : ι → Type*} [∀ i, Preorder (α i)] [∀ i, Preorder (β i)]
    (e : ∀ i, α i ≃o β i) {κ₁ : Cardinal.{u}} {κ₂ : Cardinal.{v}}
    (eκ : κ₁.ord.ToType ≃o κ₂.ord.ToType) (hκ₂ : κ₂.IsRegular)
    (h : Cardinal.IsTrueCofinality J α κ₁) : Cardinal.IsTrueCofinality J β κ₂ := by
  obtain ⟨hJ, _, f, hf_inc, hf_cof⟩ := h
  refine ⟨hJ, hκ₂, fun y i ↦ e i (f (eκ.symm y) i), fun y₁ y₂ hy ↦ ?_, fun g ↦ ?_⟩
  · have hinc := Order.Ideal.idealLt_iff.mp (hf_inc (eκ.symm.strictMono hy))
    rw [Order.Ideal.idealLt_iff]
    refine J.lower (fun i hi ↦ ?_) hinc
    intro hlt
    apply hi
    exact (e i).lt_iff_lt.mpr hlt
  · obtain ⟨x, hx⟩ := hf_cof fun i ↦ (e i).symm (g i)
    rw [Order.Ideal.idealLt_iff] at hx
    refine ⟨eκ x, Order.Ideal.idealLt_iff.mpr (J.lower (fun i hi ↦ ?_) hx)⟩
    intro hlt
    apply hi
    dsimp only
    rw [eκ.symm_apply_apply]
    calc
      g i = (e i) ((e i).symm (g i)) := ((e i).apply_symm_apply (g i)).symm
      _ < (e i) (f x i) := (e i).strictMono hlt

private lemma cast_equiv_apply {α β : Type*} {γ : β → Type*} (e : α ≃ β)
    (g : ∀ a, γ (e a)) (a : α) :
    cast (congrArg γ (e.apply_symm_apply (e a))) (g (e.symm (e a))) = g a := by
  have h : ∀ (x : α) (hx : e x = e a), cast (congrArg γ hx) (g x) = g a := by
    rintro x hx
    cases e.injective hx
    rfl
  exact h (e.symm (e a)) (e.apply_symm_apply (e a))

private lemma isTrueCofinality_map_equiv {α β : Type*} (e : α ≃ β)
    {γ : β → Type*} [∀ b, Preorder (γ b)] {J : Order.Ideal (Set α)} {κ : Cardinal.{u}}
    {K : Order.Ideal (Set β)} (hJK : ∀ s : Set β, s ∈ K ↔ e ⁻¹' s ∈ J) :
    Cardinal.IsTrueCofinality J (fun a ↦ γ (e a)) κ ↔ Cardinal.IsTrueCofinality K γ κ := by
  constructor <;> rintro ⟨hprop, hκ, f, hf_inc, hf_cof⟩
  · refine ⟨Order.Ideal.isProper_iff_top_notMem.mpr fun htop ↦ ?_, hκ,
      fun x b ↦ cast (congrArg γ (e.apply_symm_apply b)) (f x (e.symm b)),
      fun x y hxy ↦ ?_, fun g ↦ ?_⟩
    · rw [hJK] at htop
      exact hprop.top_notMem htop
    · have hinc := Order.Ideal.idealLt_iff.mp (hf_inc hxy)
      rw [Order.Ideal.idealLt_iff, hJK]
      refine J.lower (fun a ha ↦ ?_) hinc
      intro hlt
      apply ha
      have hcast : ∀ z, cast (congrArg γ (e.apply_symm_apply (e a))) (f z (e.symm (e a))) =
          f z a := fun z ↦ cast_equiv_apply e (f z) a
      simpa only [Set.mem_preimage, Set.mem_ofPred_eq, hcast] using hlt
    · obtain ⟨x, hx⟩ := hf_cof fun a ↦ g (e a)
      rw [Order.Ideal.idealLt_iff] at hx
      refine ⟨x, ?_⟩
      rw [Order.Ideal.idealLt_iff, hJK]
      refine J.lower (fun a ha ↦ ?_) hx
      intro hlt
      apply ha
      have hcast : cast (congrArg γ (e.apply_symm_apply (e a))) (f x (e.symm (e a))) =
          f x a := cast_equiv_apply e (f x) a
      simpa only [Set.mem_preimage, Set.mem_ofPred_eq, hcast] using hlt
  · refine ⟨Order.Ideal.isProper_iff_top_notMem.mpr fun htop ↦ ?_, hκ,
      fun x a ↦ f x (e a), fun x y hxy ↦ ?_, fun g ↦ ?_⟩
    · rw [show (⊤ : Set α) = e ⁻¹' (⊤ : Set β) from rfl, ← hJK] at htop
      exact hprop.top_notMem htop
    · have hmem := Order.Ideal.idealLt_iff.mp (hf_inc hxy)
      rw [hJK] at hmem
      exact Order.Ideal.idealLt_iff.mpr hmem
    · obtain ⟨x, hx⟩ := hf_cof fun b ↦ cast (congrArg γ (e.apply_symm_apply b)) (g (e.symm b))
      refine ⟨x, ?_⟩
      have hmem := Order.Ideal.idealLt_iff.mp hx
      rw [hJK] at hmem
      rw [Order.Ideal.idealLt_iff]
      refine J.lower (fun a ha ↦ ?_) hmem
      intro hlt
      apply ha
      have hcast : cast (congrArg γ (e.apply_symm_apply (e a))) (g (e.symm (e a))) = g a :=
        cast_equiv_apply e g a
      simpa only [Set.mem_preimage, Set.mem_ofPred_eq, hcast] using hlt

private lemma isTrueCofinality_card_congr {ι : Type*} {J : Order.Ideal (Set ι)}
    {a b : ι → Cardinal.{u}} (hab : ∀ i, a i = b i) {μ : Cardinal.{u}} :
    Cardinal.IsTrueCofinality J (fun i ↦ (a i).ord.ToType) μ ↔
      Cardinal.IsTrueCofinality J (fun i ↦ (b i).ord.ToType) μ := by
  have h : a = b := funext hab
  subst h
  rfl

private lemma ultrafilterIdeal_eq_ultrafilterDualIdeal {ι : Type*} (D : Ultrafilter ι) :
    ultrafilterIdeal D = ultrafilterDualIdeal D := by
  ext s
  simp only [SetLike.mem_coe, mem_ultrafilterIdeal_iff, mem_ultrafilterDualIdeal_iff]

private lemma hasTrueCofinalityOn_iff_shrink_map {A : Set Cardinal.{u}} [Small.{u} A]
    {D : Ultrafilter A} {μ : Cardinal.{u}} :
    HasTrueCofinalityOn A (ultrafilterIdeal D) μ ↔
      HasUltrafilterTrueCofinality (fun x : Shrink.{u} A ↦ ((equivShrink A).symm x).1)
        (D.map (equivShrink A)) μ := by
  let e := equivShrink A
  let a : Shrink.{u} A → Cardinal.{u} := fun x ↦ (e.symm x).1
  have ha : ∀ x : A, a (e x) = x.1 := fun x ↦ by dsimp only [a]; rw [e.symm_apply_apply]
  rw [hasTrueCofinalityOn_def, ← isTrueCofinality_card_congr ha, hasUltrafilterTrueCofinality_iff]
  exact isTrueCofinality_map_equiv e (γ := fun i ↦ (a i).ord.ToType)
    (J := ultrafilterIdeal D) (K := ultrafilterDualIdeal (D.map e)) fun s ↦ by
      simp only [mem_ultrafilterDualIdeal_iff, mem_ultrafilterIdeal_iff, Ultrafilter.mem_map,
        Set.preimage_compl]

private lemma hasUltrafilterTrueCofinality_shrink_iff {A : Set Cardinal.{u}} [Small.{u} A]
    {U : Ultrafilter (Shrink.{u} A)} {μ : Cardinal.{u}} :
    HasUltrafilterTrueCofinality (fun x : Shrink.{u} A ↦ ((equivShrink A).symm x).1) U μ ↔
      HasTrueCofinalityOn A (ultrafilterIdeal (U.map (equivShrink A).symm)) μ := by
  let e := equivShrink A
  let a : Shrink.{u} A → Cardinal.{u} := fun x ↦ (e.symm x).1
  have ha : ∀ x : A, a (e x) = x.1 := fun x ↦ by dsimp only [a]; rw [e.symm_apply_apply]
  rw [hasUltrafilterTrueCofinality_iff, hasTrueCofinalityOn_def, ← isTrueCofinality_card_congr ha]
  refine (isTrueCofinality_map_equiv e (γ := fun i ↦ (a i).ord.ToType)
    (J := ultrafilterIdeal (U.map e.symm)) (K := ultrafilterDualIdeal U) fun s ↦ by
      have hpre : e.symm ⁻¹' (e ⁻¹' s) = s := by ext y; simp
      simp only [mem_ultrafilterDualIdeal_iff, mem_ultrafilterIdeal_iff, Ultrafilter.mem_map,
        Set.preimage_compl, hpre]).symm

private lemma hasTrueCofinalityOn_iff_lift {A : Set Cardinal.{u}} {D : Ultrafilter A}
    {μ : Cardinal.{u}} :
    HasTrueCofinalityOn A (ultrafilterIdeal D) μ ↔
      HasUltrafilterTrueCofinality (fun a : A ↦ Cardinal.lift.{u + 1} a.1) D
        (Cardinal.lift.{u + 1} μ) := by
  rw [hasTrueCofinalityOn_def, hasUltrafilterTrueCofinality_iff,
    ultrafilterIdeal_eq_ultrafilterDualIdeal D]
  have h1 := fun a : A ↦ (orderIso_ord_toType_lift.{u, u + 1} a.1).some
  have h2 := (orderIso_ord_toType_lift.{u, u + 1} μ).some
  refine ⟨fun h ↦ isTrueCofinality_congr h1 h2 h.isRegular.lift h, fun h ↦ ?_⟩
  exact isTrueCofinality_congr (fun a ↦ (h1 a).symm) h2.symm
    (Cardinal.isRegular_lift_iff.mp h.isRegular) h

private lemma hasUltrafilterTrueCofinality_lift_eq {A : Set Cardinal.{u}} [Small.{u} A]
    (hA : ∀ a ∈ A, a.IsRegular) {D : Ultrafilter A} {κ : Cardinal.{u + 1}}
    (h : HasUltrafilterTrueCofinality (fun a : A ↦ Cardinal.lift.{u + 1} a.1) D κ) :
    κ = Cardinal.lift.{u + 1} (trueCofinality_reducedOrdProd A (ultrafilterIdeal D)) := by
  have hμ := hasTrueCofinalityOn_ultrafilter_trueCofinality hA D
  have hμ_lift := hasTrueCofinalityOn_iff_lift.mp hμ
  exact h.unique hμ_lift

/-- **Bridge between `pcfSpectrum` and `pcfSet` (shrink form)**: for any small set `A` of
cardinals, `pcfSpectrum A` coincides with `pcfSet` of the shrunk family `Shrink.{u} A → Cardinal`.
-/
theorem pcfSpectrum_eq_pcfSet {A : Set Cardinal.{u}} [Small.{u} A] :
    pcfSpectrum A = pcfSet (fun x : Shrink.{u} A ↦ ((equivShrink A).symm x).1) := by
  ext μ
  simp only [mem_pcfSpectrum_iff, mem_pcfSet_iff]
  exact ⟨fun ⟨D, hD⟩ ↦ ⟨D.map (equivShrink A), hasTrueCofinalityOn_iff_shrink_map.mp hD⟩,
    fun ⟨U, hU⟩ ↦ ⟨U.map (equivShrink A).symm, hasUltrafilterTrueCofinality_shrink_iff.mp hU⟩⟩

/-- **Bridge between `pcfSpectrum` and `pcfSet` (lift form)**: for any small set `A` of regular
cardinals, `Cardinal.lift '' pcfSpectrum A` equals `pcfSet (fun a : A ↦ Cardinal.lift a.1)`. -/
theorem lift_image_pcfSpectrum_eq_pcfSet {A : Set Cardinal.{u}} [Small.{u} A]
    (hA : ∀ a ∈ A, a.IsRegular) :
    Cardinal.lift.{u + 1} '' pcfSpectrum A = pcfSet (fun a : A ↦ Cardinal.lift.{u + 1} a.1) := by
  ext κ
  simp only [Set.mem_image, mem_pcfSpectrum_iff, mem_pcfSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨μ, ⟨D, hD⟩, rfl⟩
    exact ⟨D, hasTrueCofinalityOn_iff_lift.mp hD⟩
  · rintro ⟨D, hD⟩
    refine ⟨trueCofinality_reducedOrdProd A (ultrafilterIdeal D),
      ⟨D, hasTrueCofinalityOn_ultrafilter_trueCofinality hA D⟩, ?_⟩
    exact (hasUltrafilterTrueCofinality_lift_eq hA hD).symm

/-- **Ideal bridge `J_{<λ}`**: for any small set `A` of regular cardinals,
`shelahBoundedIdeal A lam` equals `pcfLtIdeal (fun a : A ↦ Cardinal.lift a.1) (Cardinal.lift lam)`.
-/
theorem shelahBoundedIdeal_eq_pcfLtIdeal {A : Set Cardinal.{u}} [Small.{u} A]
    (hA : ∀ a ∈ A, a.IsRegular) (lam : Cardinal.{u}) :
    shelahBoundedIdeal A lam =
      pcfLtIdeal (fun a : A ↦ Cardinal.lift.{u + 1} a.1) (Cardinal.lift.{u + 1} lam) := by
  ext B
  simp only [SetLike.mem_coe, mem_shelahBoundedIdeal_iff, mem_pcfLtIdeal_iff]
  refine ⟨fun h U hBU κ hU ↦ ?_, fun h D hBD ↦ ?_⟩
  · rw [hasUltrafilterTrueCofinality_lift_eq hA hU, Cardinal.lift_lt]
    exact h U hBU
  · exact Cardinal.lift_lt.mp (h D hBD _ (hasTrueCofinalityOn_iff_lift.mp
      (hasTrueCofinalityOn_ultrafilter_trueCofinality hA D)))

/-- **Ideal bridge `J_{≤λ}`**: for any small set `A` of regular cardinals,
`shelahBoundedIdeal A (Order.succ lam)` equals
`pcfLeIdeal (fun a : A ↦ Cardinal.lift a.1) (Cardinal.lift lam)`. -/
theorem shelahBoundedIdeal_succ_eq_pcfLeIdeal {A : Set Cardinal.{u}} [Small.{u} A]
    (hA : ∀ a ∈ A, a.IsRegular) (lam : Cardinal.{u}) :
    shelahBoundedIdeal A (Order.succ lam) =
      pcfLeIdeal (fun a : A ↦ Cardinal.lift.{u + 1} a.1) (Cardinal.lift.{u + 1} lam) := by
  ext B
  simp only [SetLike.mem_coe, mem_shelahBoundedIdeal_iff, mem_pcfLeIdeal_iff, Order.lt_succ_iff]
  refine ⟨fun h U hBU κ hU ↦ ?_, fun h D hBD ↦ ?_⟩
  · rw [hasUltrafilterTrueCofinality_lift_eq hA hU, Cardinal.lift_le]
    exact h U hBU
  · exact Cardinal.lift_le.mp (h D hBD _ (hasTrueCofinalityOn_iff_lift.mp
      (hasTrueCofinalityOn_ultrafilter_trueCofinality hA D)))

/-- **Shrink ideal bridge `J_{<λ}`**: membership in `shelahBoundedIdeal A lam` corresponds under
`equivShrink A` to membership in `pcfLtIdeal` of the shrunk family. -/
theorem mem_shelahBoundedIdeal_iff_mem_pcfLtIdeal {A : Set Cardinal.{u}} [Small.{u} A]
    (hA : ∀ a ∈ A, a.IsRegular) {lam : Cardinal.{u}} {B : Set A} :
    B ∈ shelahBoundedIdeal A lam ↔
      equivShrink A '' B ∈
        pcfLtIdeal (fun x : Shrink.{u} A ↦ ((equivShrink A).symm x).1) lam := by
  let e := equivShrink A
  rw [mem_shelahBoundedIdeal_iff, mem_pcfLtIdeal_iff]
  refine ⟨fun h U hBU μ hU ↦ ?_, fun h D hBD ↦ ?_⟩
  · have hD' := hasUltrafilterTrueCofinality_shrink_iff.mp hU
    rw [← hD'.eq_trueCofinality_reducedOrdProd]
    have hBU' : B ∈ U.map e.symm := by
      change e.symm ⁻¹' B ∈ U
      rwa [show e.symm ⁻¹' B = e '' B from by ext y; simp]
    exact h (U.map e.symm) hBU'
  · have hU := hasTrueCofinalityOn_iff_shrink_map.mp
      (hasTrueCofinalityOn_ultrafilter_trueCofinality hA D)
    have hBD' : e '' B ∈ D.map e := by
      change e ⁻¹' (e '' B) ∈ D
      rwa [e.preimage_image]
    exact h (D.map e) hBD' _ hU

/-- The PCF spectrum of the empty set is empty. -/
@[simp]
theorem pcfSpectrum_empty : pcfSpectrum (∅ : Set Cardinal.{u}) = ∅ := by
  ext κ
  simp only [mem_pcfSpectrum_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  intro D hD
  exact hD.isProper.top_notMem (by
    have huniv : (⊤ : Set (∅ : Set Cardinal.{u})) = ∅ := Set.eq_empty_of_isEmpty _
    rw [huniv]
    exact (ultrafilterIdeal D).bot_mem)

/-- **Ideal-jump characterization of `pcfSpectrum`**: for strongly progressive `A` and any
cardinal `lam`, `lam ∈ pcfSpectrum A` iff `shelahBoundedIdeal A (Order.succ lam)` strictly
exceeds `shelahBoundedIdeal A lam`. -/
theorem mem_pcfSpectrum_iff_shelahBoundedIdeal_succ_ne {A : Set Cardinal.{u}}
    (hA : IsStronglyProgressiveCardinalSet A) {lam : Cardinal.{u}} :
    lam ∈ pcfSpectrum A ↔ shelahBoundedIdeal A (Order.succ lam) ≠ shelahBoundedIdeal A lam := by
  have : Small.{u} A := hA.small
  obtain ⟨hA_reg, _⟩ := isStronglyProgressiveCardinalSet_iff.mp hA
  refine ⟨fun hlam heq ↦ ?_, fun hne ↦ ?_⟩
  · obtain ⟨B, hB1, hB2, _⟩ := shelahBoundedIdeal_tcf_generator hA hlam
    exact hB2 (heq ▸ hB1)
  · have hle : shelahBoundedIdeal A lam ≤ shelahBoundedIdeal A (Order.succ lam) :=
      shelahBoundedIdeal_mono A (Order.le_succ lam)
    have hnot : ¬ shelahBoundedIdeal A (Order.succ lam) ≤ shelahBoundedIdeal A lam := fun hge ↦
      hne (le_antisymm hge hle)
    rw [IsConcreteLE.not_le_iff_exists] at hnot
    obtain ⟨B, hB1, hB2⟩ := hnot
    rw [mem_shelahBoundedIdeal_iff] at hB1 hB2
    push Not at hB2
    obtain ⟨D, hBD, hlam_le⟩ := hB2
    have hlt_succ : trueCofinality_reducedOrdProd A (ultrafilterIdeal D) < Order.succ lam :=
      hB1 D hBD
    have heq_lam : trueCofinality_reducedOrdProd A (ultrafilterIdeal D) = lam :=
      le_antisymm (Order.lt_succ_iff.mp hlt_succ) hlam_le
    rw [mem_pcfSpectrum_iff]
    exact ⟨D, heq_lam ▸ hasTrueCofinalityOn_ultrafilter_trueCofinality hA_reg D⟩

/-- **Exact transitive closure (idempotence) of `pcfSpectrum`**: for every strongly progressive
set `A` of regular cardinals, `pcfSpectrum (pcfSpectrum A) = pcfSpectrum A`. -/
theorem pcfSpectrum_pcfSpectrum_eq {A : Set Cardinal.{u}}
    (hA : IsStronglyProgressiveCardinalSet A) :
    pcfSpectrum (pcfSpectrum A) = pcfSpectrum A := by
  refine Set.Subset.antisymm ?_ (subset_pcfSpectrum fun _ hμ ↦ isRegular_of_mem_pcfSpectrum hμ)
  obtain ⟨hA_reg, hA_pow⟩ := isStronglyProgressiveCardinalSet_iff.mp hA
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · rw [pcfSpectrum_empty, pcfSpectrum_empty]
  · have : Small.{u} A := hA.small
    have hpow := mk_pcfSpectrum_le_two_power hA
    have : Small.{u} (pcfSpectrum A) :=
      Cardinal.small_iff_exists_lift_mk_le_lift.mpr
        ⟨a₀, by rw [Cardinal.lift_id'.{u, u + 1}]; exact hpow.trans (hA_pow a₀ ha₀).le⟩
    let eA := equivShrink A
    let eP := equivShrink (pcfSpectrum A)
    let a : Shrink.{u} A → Cardinal.{u} := fun x ↦ (eA.symm x).1
    let b : Shrink.{u} (pcfSpectrum A) → Cardinal.{u} := fun x ↦ (eP.symm x).1
    have hsub := shelah_pcfClosure_transitive_cofinality (a := a) (b := b)
      (fun i ↦ hA_reg _ (eA.symm i).2)
      (fun j ↦ by
        rw [← pcfSpectrum_eq_pcfSet]
        exact (eP.symm j).2)
      (fun i ↦ by
        rw [← Cardinal.lift_lt.{u, u + 1}, lift_mk_shrink]
        exact hpow.trans_lt (hA_pow _ (eA.symm i).2))
    rw [← pcfSpectrum_eq_pcfSet, ← pcfSpectrum_eq_pcfSet] at hsub
    exact hsub

/-- **Basic properties, hull size, transitive closure, and `max pcf`**: unified theorem bundling
regularity, ideal-jump characterization, `#(pcf(A)) ≤ 2^{|A|}`, `pcf(pcf(A)) = pcf(A)`, and
`cf(∏ A) = max pcf(A)` for every strongly progressive `A`. -/
theorem pcfBasicProperties_hullSize_leTwoPowCardA {A : Set Cardinal.{u}}
    (hA : IsStronglyProgressiveCardinalSet A) :
    A ⊆ pcfSpectrum A ∧
      (∀ lam ∈ pcfSpectrum A, lam.IsRegular) ∧
      (∀ lam : Cardinal.{u},
        lam ∈ pcfSpectrum A ↔
          shelahBoundedIdeal A (Order.succ lam) ≠ shelahBoundedIdeal A lam) ∧
      #(pcfSpectrum A) ≤ (2 : Cardinal.{u + 1}) ^ #A ∧
      pcfSpectrum (pcfSpectrum A) = pcfSpectrum A ∧
      (A.Nonempty → ∃ lam_max ∈ pcfSpectrum A, IsGreatest (pcfSpectrum A) lam_max ∧
        Order.cof (∀ a : A, a.1.ord.ToType) = Cardinal.lift.{u + 1} lam_max) := by
  obtain ⟨hA_reg, _⟩ := isStronglyProgressiveCardinalSet_iff.mp hA
  refine ⟨subset_pcfSpectrum hA_reg, fun _ hlam ↦ isRegular_of_mem_pcfSpectrum hlam,
    fun _ ↦ mem_pcfSpectrum_iff_shelahBoundedIdeal_succ_ne hA, mk_pcfSpectrum_le_two_power hA,
    pcfSpectrum_pcfSpectrum_eq hA, fun hAne ↦ ?_⟩
  obtain ⟨lam_max, hlam, hmax⟩ := exists_max_pcfSpectrum hA hAne
  exact ⟨lam_max, hlam, ⟨hlam, hmax⟩, cof_pi_eq_max_pcfSpectrum hA hAne hlam hmax⟩

end SpectrumIdealBridges

/-! ### Section 2: Generators, Uniqueness, and Filtered `J_{<λ}` Compactness -/

section NormalFilteredGenerators

private lemma biUnion_finset_mem_ideal {α β : Type*} (J : Order.Ideal (Set α)) (F : Finset β)
    (B : β → Set α) (hB : ∀ μ ∈ F, B μ ∈ J) : (⋃ μ ∈ F, B μ) ∈ J := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    exact J.bot_mem
  | @insert μ₀ s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact J.sup_mem (hB μ₀ (Finset.mem_insert_self μ₀ s))
      (ih fun ν hν ↦ hB ν (Finset.mem_insert_of_mem hν))

/-- Uniqueness of generators for `lam` modulo `shelahBoundedIdeal A lam`. -/
theorem symmDiff_mem_of_shelahBoundedIdeal_succ_eq {A : Set Cardinal.{u}} {lam : Cardinal.{u}}
    {B₁ B₂ : Set A}
    (h₁ : shelahBoundedIdeal A (Order.succ lam) =
      shelahBoundedIdeal A lam ⊔ Order.Ideal.principal B₁)
    (h₂ : shelahBoundedIdeal A (Order.succ lam) =
      shelahBoundedIdeal A lam ⊔ Order.Ideal.principal B₂) :
    symmDiff B₁ B₂ ∈ shelahBoundedIdeal A lam := by
  have hB₁_mem : B₁ ∈ shelahBoundedIdeal A (Order.succ lam) := by
    rw [h₁]; exact IsConcreteLE.le_iff.mp le_sup_right Order.Ideal.mem_principal_self
  have hB₂_mem : B₂ ∈ shelahBoundedIdeal A (Order.succ lam) := by
    rw [h₂]; exact IsConcreteLE.le_iff.mp le_sup_right Order.Ideal.mem_principal_self
  rw [h₂, Order.Ideal.mem_sup] at hB₁_mem
  rw [h₁, Order.Ideal.mem_sup] at hB₂_mem
  obtain ⟨C₂, hC₂, D₂, hD₂, hsub₁⟩ := hB₁_mem
  obtain ⟨C₁, hC₁, D₁, hD₁, hsub₂⟩ := hB₂_mem
  rw [Order.Ideal.mem_principal] at hD₂ hD₁
  rw [symmDiff_def]
  exact (shelahBoundedIdeal A lam).sup_mem
    ((shelahBoundedIdeal A lam).lower
      (fun x ⟨hx1, hx2⟩ ↦ (hsub₁ hx1).resolve_right (fun h ↦ hx2 (hD₂ h))) hC₂)
    ((shelahBoundedIdeal A lam).lower
      (fun x ⟨hx2, hx1⟩ ↦ (hsub₂ hx2).resolve_right (fun h ↦ hx1 (hD₁ h))) hC₁)

/-- **Single-set generator and EUB realization**: for strongly progressive `A` and
`lam ∈ pcfSpectrum A`, there exists a single-set generator `B_lam : Set A` satisfying the
`IsPcfGenerator` / ideal-decomposition identity, `B_lam ∉ J_{<lam}[A]`, true cofinality `lam` on
`J_{<lam}[A] ↾ B_lam`, exact upper bound realization `(fun a ↦ a.1.ord)`, and uniqueness mod
`J_{<lam}[A]`. -/
theorem exists_pcfGenerator_of_mem_pcfSpectrum {A : Set Cardinal.{u}}
    (hA : IsStronglyProgressiveCardinalSet A) {lam : Cardinal.{u}} (hlam : lam ∈ pcfSpectrum A) :
    ∃ B_lam : Set A,
      IsPcfGenerator (fun a : A ↦ Cardinal.lift.{u + 1} a.1) (Cardinal.lift.{u + 1} lam) B_lam ∧
        shelahBoundedIdeal A (Order.succ lam) =
          shelahBoundedIdeal A lam ⊔ Order.Ideal.principal B_lam ∧
        B_lam ∉ shelahBoundedIdeal A lam ∧
        HasTrueCofinalityOn A (restrictIdeal (shelahBoundedIdeal A lam) B_lam) lam ∧
        (∃ f : lam.ord.ToType → A → Ordinal.{u},
          (∀ ⦃x y : lam.ord.ToType⦄, x < y →
            (restrictIdeal (shelahBoundedIdeal A lam) B_lam).IdealLt (f x) (f y)) ∧
          IsExactUpperBoundModIdeal (restrictIdeal (shelahBoundedIdeal A lam) B_lam) f
            (fun a ↦ a.1.ord)) ∧
        (∀ B₁ B₂ : Set A,
          shelahBoundedIdeal A (Order.succ lam) =
            shelahBoundedIdeal A lam ⊔ Order.Ideal.principal B₁ →
          shelahBoundedIdeal A (Order.succ lam) =
            shelahBoundedIdeal A lam ⊔ Order.Ideal.principal B₂ →
          symmDiff B₁ B₂ ∈ shelahBoundedIdeal A lam) := by
  have : Small.{u} A := hA.small
  obtain ⟨hA_reg, _⟩ := isStronglyProgressiveCardinalSet_iff.mp hA
  obtain ⟨B_lam, hB1, hB2, hB3, hB4, _⟩ := shelahBoundedIdeal_tcf_generator hA hlam
  -- Step 1: Establish the ideal supremum decomposition `J_{<λ^+} = J_{<λ} ⊔ principal B_λ`.
  have hsup : shelahBoundedIdeal A (Order.succ lam) =
      shelahBoundedIdeal A lam ⊔ Order.Ideal.principal B_lam := by
    apply le_antisymm
    · intro X hX
      rw [Order.Ideal.mem_sup]
      refine ⟨X \ B_lam, hB3 X hX, B_lam, Order.Ideal.mem_principal_self, fun x hx ↦ ?_⟩
      by_cases hxB : x ∈ B_lam
      · exact Or.inr hxB
      · exact Or.inl ⟨hx, hxB⟩
    · refine sup_le (shelahBoundedIdeal_mono A (Order.le_succ lam)) ?_
      rw [Order.Ideal.principal_le_iff]
      exact hB1
  -- Step 2: Bridge the ideal decomposition to `IsPcfGenerator` and an exact upper bound scale.
  have hgen : IsPcfGenerator (fun a : A ↦ Cardinal.lift.{u + 1} a.1)
      (Cardinal.lift.{u + 1} lam) B_lam := by
    rw [isPcfGenerator_iff, ← shelahBoundedIdeal_eq_pcfLtIdeal hA_reg lam,
      ← shelahBoundedIdeal_succ_eq_pcfLeIdeal hA_reg lam]
    exact hsup
  have hB4' : Cardinal.IsTrueCofinality (restrictIdeal (shelahBoundedIdeal A lam) B_lam)
      (fun a : A ↦ a.1.ord.ToType) lam := by
    rw [← hasTrueCofinalityOn_def]
    exact hB4
  obtain ⟨_, _, f, hf_inc, hf_eub⟩ :=
    (isTrueCofinality_iff_exists_isExactUpperBoundModIdeal
      (a := fun a : A ↦ a.1) (fun a ↦ (hA_reg a.1 a.2).pos)).mp hB4'
  exact ⟨B_lam, hgen, hsup, hB2, hB4, ⟨f, hf_inc, hf_eub⟩,
    fun _ _ h₁ h₂ ↦ symmDiff_mem_of_shelahBoundedIdeal_succ_eq h₁ h₂⟩

private lemma mem_ultrafilter_of_ideal_generator {A : Set Cardinal.{u}}
    (hA : IsStronglyProgressiveCardinalSet A) {B : Cardinal.{u} → Set A}
    (hB : ∀ μ ∈ pcfSpectrum A,
      shelahBoundedIdeal A (Order.succ μ) = shelahBoundedIdeal A μ ⊔ Order.Ideal.principal (B μ))
    {μ : Cardinal.{u}} (hμ : μ ∈ pcfSpectrum A) {D : Ultrafilter A}
    (htcf : trueCofinality_reducedOrdProd A (ultrafilterIdeal D) = μ) : B μ ∈ D := by
  obtain ⟨B₀, hB₀1, _, _, _, hB₀5⟩ := shelahBoundedIdeal_tcf_generator hA hμ
  have hB₀_mem : B₀ ∈ shelahBoundedIdeal A μ ⊔ Order.Ideal.principal (B μ) := (hB μ hμ) ▸ hB₀1
  rw [Order.Ideal.mem_sup] at hB₀_mem
  obtain ⟨C, hC, E, hE, hsub⟩ := hB₀_mem
  rw [Order.Ideal.mem_principal] at hE
  have hunion : C ∪ B μ ∈ D :=
    Filter.mem_of_superset (hB₀5 D htcf) fun x hx ↦
      (hsub hx).elim Or.inl (fun hxE ↦ Or.inr (hE hxE))
  rw [mem_shelahBoundedIdeal_iff] at hC
  exact (Ultrafilter.union_mem_iff.mp hunion).resolve_left fun hCD ↦
    lt_irrefl μ (htcf ▸ hC D hCD)

/-- **Filtered generator compactness**: given any family `B : Cardinal.{u} → Set A` of generators
(`IsPcfGenerator` for each `μ ∈ pcfSpectrum A`), membership `X ∈ shelahBoundedIdeal A lam` holds
iff `X` is covered by finitely many `B μ` with `μ ∈ pcfSpectrum A ∩ Set.Iio lam`. -/
theorem mem_shelahBoundedIdeal_iff_exists_finset_generator_cover {A : Set Cardinal.{u}}
    (hA : IsStronglyProgressiveCardinalSet A) {B : Cardinal.{u} → Set A}
    (hB : ∀ μ ∈ pcfSpectrum A,
      IsPcfGenerator (fun a : A ↦ Cardinal.lift.{u + 1} a.1) (Cardinal.lift.{u + 1} μ) (B μ))
    (lam : Cardinal.{u}) (X : Set A) :
    X ∈ shelahBoundedIdeal A lam ↔
      ∃ F : Finset Cardinal.{u}, (↑F : Set Cardinal.{u}) ⊆ pcfSpectrum A ∩ Set.Iio lam ∧
        X ⊆ ⋃ μ ∈ F, B μ := by
  have : Small.{u} A := hA.small
  obtain ⟨hA_reg, _⟩ := isStronglyProgressiveCardinalSet_iff.mp hA
  have hB_eq : ∀ μ ∈ pcfSpectrum A,
      shelahBoundedIdeal A (Order.succ μ) =
        shelahBoundedIdeal A μ ⊔ Order.Ideal.principal (B μ) := fun μ hμ ↦ by
    rw [shelahBoundedIdeal_eq_pcfLtIdeal hA_reg μ, shelahBoundedIdeal_succ_eq_pcfLeIdeal hA_reg μ]
    exact isPcfGenerator_iff.mp (hB μ hμ)
  refine ⟨fun hX ↦ ?_, ?_⟩
  · obtain ⟨F, hFfin, hFsub, hFcov⟩ := shelahBoundedIdeal_compact hA_reg
      (fun μ hμ D hD ↦ mem_ultrafilter_of_ideal_generator hA hB_eq hμ hD) hX
    exact ⟨hFfin.toFinset, by simpa only [Set.Finite.coe_toFinset] using hFsub,
      fun a ha ↦ by simpa only [Set.Finite.mem_toFinset] using hFcov ha⟩
  · rintro ⟨F, hFsub, hXcov⟩
    refine (shelahBoundedIdeal A lam).lower hXcov
      (biUnion_finset_mem_ideal (shelahBoundedIdeal A lam) F B fun μ hμF ↦ ?_)
    have hμ := hFsub (Finset.mem_coe.mpr hμF)
    have h1 : B μ ∈ shelahBoundedIdeal A (Order.succ μ) := by
      rw [hB_eq μ hμ.1]
      exact IsConcreteLE.le_iff.mp le_sup_right Order.Ideal.mem_principal_self
    exact shelahBoundedIdeal_mono A (Order.succ_le_of_lt hμ.2) h1

/-- **Filtered supremum representation of `J_{<λ}`**: for strongly progressive `A` and any
generator family `B`, `shelahBoundedIdeal A lam` is the filtered supremum
`⨆ μ ∈ pcfSpectrum A ∩ Set.Iio lam, Order.Ideal.principal (B μ)`. -/
theorem shelahBoundedIdeal_eq_biSup_principal {A : Set Cardinal.{u}}
    (hA : IsStronglyProgressiveCardinalSet A) {B : Cardinal.{u} → Set A}
    (hB : ∀ μ ∈ pcfSpectrum A,
      IsPcfGenerator (fun a : A ↦ Cardinal.lift.{u + 1} a.1) (Cardinal.lift.{u + 1} μ) (B μ))
    (lam : Cardinal.{u}) :
    shelahBoundedIdeal A lam = ⨆ μ ∈ pcfSpectrum A ∩ Set.Iio lam, Order.Ideal.principal (B μ) := by
  have : Small.{u} A := hA.small
  obtain ⟨hA_reg, _⟩ := isStronglyProgressiveCardinalSet_iff.mp hA
  have hB_eq : ∀ μ ∈ pcfSpectrum A,
      shelahBoundedIdeal A (Order.succ μ) =
        shelahBoundedIdeal A μ ⊔ Order.Ideal.principal (B μ) := fun μ hμ ↦ by
    rw [shelahBoundedIdeal_eq_pcfLtIdeal hA_reg μ, shelahBoundedIdeal_succ_eq_pcfLeIdeal hA_reg μ]
    exact isPcfGenerator_iff.mp (hB μ hμ)
  apply le_antisymm
  · intro X hX
    obtain ⟨F, hFsub, hXcov⟩ :=
      (mem_shelahBoundedIdeal_iff_exists_finset_generator_cover hA hB lam X).mp hX
    let J := ⨆ μ ∈ pcfSpectrum A ∩ Set.Iio lam, Order.Ideal.principal (B μ)
    refine J.lower hXcov (biUnion_finset_mem_ideal J F B fun μ hμF ↦ ?_)
    exact le_iSup₂ (f := fun μ _ ↦ Order.Ideal.principal (B μ)) μ
      (hFsub (Finset.mem_coe.mpr hμF)) Order.Ideal.mem_principal_self
  · refine iSup₂_le fun μ hμ ↦ Order.Ideal.principal_le_iff.mpr ?_
    have h1 : B μ ∈ shelahBoundedIdeal A (Order.succ μ) := by
      rw [hB_eq μ hμ.1]
      exact IsConcreteLE.le_iff.mp le_sup_right Order.Ideal.mem_principal_self
    exact shelahBoundedIdeal_mono A (Order.succ_le_of_lt hμ.2) h1

/-- **Main theorem on normal/filtered `J_{<λ}` ideal, generators, and true cofinality**: combines
single-set generator existence, ideal decomposition `J_{<λ^+} = J_{<λ} ⊔ principal B_λ`, exact
upper bound realization, uniqueness mod `J_{<λ}`, filtered compactness, and filtered supremum. -/
theorem shelahJltLambda_normalFiltered_trueCofinality {A : Set Cardinal.{u}}
    (hA : IsStronglyProgressiveCardinalSet A) :
    (∀ lam ∈ pcfSpectrum A, ∃ B_lam : Set A,
      IsPcfGenerator (fun a : A ↦ Cardinal.lift.{u + 1} a.1) (Cardinal.lift.{u + 1} lam) B_lam ∧
      shelahBoundedIdeal A (Order.succ lam) =
        shelahBoundedIdeal A lam ⊔ Order.Ideal.principal B_lam ∧
      B_lam ∉ shelahBoundedIdeal A lam ∧
      HasTrueCofinalityOn A (restrictIdeal (shelahBoundedIdeal A lam) B_lam) lam ∧
      (∃ f : lam.ord.ToType → A → Ordinal.{u},
        (∀ ⦃x y : lam.ord.ToType⦄, x < y →
          (restrictIdeal (shelahBoundedIdeal A lam) B_lam).IdealLt (f x) (f y)) ∧
        IsExactUpperBoundModIdeal (restrictIdeal (shelahBoundedIdeal A lam) B_lam) f
          (fun a ↦ a.1.ord)) ∧
      (∀ B' : Set A,
        shelahBoundedIdeal A (Order.succ lam) =
          shelahBoundedIdeal A lam ⊔ Order.Ideal.principal B' →
        symmDiff B_lam B' ∈ shelahBoundedIdeal A lam)) ∧
    (∀ B : Cardinal.{u} → Set A,
      (∀ μ ∈ pcfSpectrum A,
        IsPcfGenerator (fun a : A ↦ Cardinal.lift.{u + 1} a.1) (Cardinal.lift.{u + 1} μ) (B μ)) →
      (∀ (lam : Cardinal.{u}) (X : Set A),
        X ∈ shelahBoundedIdeal A lam ↔
          ∃ F : Finset Cardinal.{u}, (↑F : Set Cardinal.{u}) ⊆ pcfSpectrum A ∩ Set.Iio lam ∧
            X ⊆ ⋃ μ ∈ F, B μ) ∧
      (∀ lam : Cardinal.{u},
        shelahBoundedIdeal A lam =
          ⨆ μ ∈ pcfSpectrum A ∩ Set.Iio lam, Order.Ideal.principal (B μ))) := by
  refine ⟨fun lam hlam ↦ ?_, fun B hB ↦ ⟨fun lam X ↦
    mem_shelahBoundedIdeal_iff_exists_finset_generator_cover hA hB lam X,
    fun lam ↦ shelahBoundedIdeal_eq_biSup_principal hA hB lam⟩⟩
  obtain ⟨B_lam, hgen, hsup, hnot, htcf, heub, huniq⟩ :=
    exists_pcfGenerator_of_mem_pcfSpectrum hA hlam
  exact ⟨B_lam, hgen, hsup, hnot, htcf, heub, fun B' h' ↦ huniq B_lam B' hsup h'⟩

end NormalFilteredGenerators

/-! ### Section 3: Good Scale Points, EUB Dichotomy, and Singular-Limit No-Gap -/

section GoodPointsAndAdditiveLocality

/-- A limit index `δ : lam.ord.ToType` is a *good point* of cofinality `κ` for a sequence
`f : lam.ord.ToType → ι → Ordinal.{u}` modulo an ideal `I` if `κ` is regular and there exist a
strictly increasing cofinal sequence `α : κ.ord.ToType → lam.ord.ToType` below `δ` and sets
`E : κ.ord.ToType → Set ι` in `I` such that `f (α ζ) i < f (α ξ) i` whenever `ζ < ξ` and
`i ∉ E ζ ∪ E ξ`. -/
def IsGoodScalePoint {ι : Type*} (I : Order.Ideal (Set ι)) {lam : Cardinal.{u}}
    (f : lam.ord.ToType → ι → Ordinal.{u}) (δ : lam.ord.ToType) (κ : Cardinal.{u}) : Prop :=
  κ.IsRegular ∧
    ∃ (α : κ.ord.ToType → lam.ord.ToType) (E : κ.ord.ToType → Set ι),
      StrictMono α ∧ (∀ ξ, α ξ < δ) ∧ (∀ β < δ, ∃ ξ, β ≤ α ξ) ∧
      (∀ ξ, E ξ ∈ I) ∧
      ∀ ⦃ζ ξ : κ.ord.ToType⦄, ζ < ξ → ∀ i, i ∉ E ζ → i ∉ E ξ → f (α ζ) i < f (α ξ) i

/-- Characterization of `IsGoodScalePoint`. -/
@[grind =]
theorem isGoodScalePoint_iff {ι : Type*} {I : Order.Ideal (Set ι)} {lam : Cardinal.{u}}
    {f : lam.ord.ToType → ι → Ordinal.{u}} {δ : lam.ord.ToType} {κ : Cardinal.{u}} :
    IsGoodScalePoint I f δ κ ↔
      κ.IsRegular ∧
        ∃ (α : κ.ord.ToType → lam.ord.ToType) (E : κ.ord.ToType → Set ι),
          StrictMono α ∧ (∀ ξ, α ξ < δ) ∧ (∀ β < δ, ∃ ξ, β ≤ α ξ) ∧
          (∀ ξ, E ξ ∈ I) ∧
          ∀ ⦃ζ ξ : κ.ord.ToType⦄, ζ < ξ → ∀ i, i ∉ E ζ → i ∉ E ξ → f (α ζ) i < f (α ξ) i :=
  Iff.rfl

/-- Any good scale point of cofinality `κ` requires `κ` to be regular. -/
theorem IsGoodScalePoint.isRegular {ι : Type*} {I : Order.Ideal (Set ι)} {lam : Cardinal.{u}}
    {f : lam.ord.ToType → ι → Ordinal.{u}} {δ : lam.ord.ToType} {κ : Cardinal.{u}}
    (h : IsGoodScalePoint I f δ κ) : κ.IsRegular :=
  h.1

/-- Any good scale point of regular cofinality `κ` satisfies `Order.cof (Set.Iio δ) = κ`. -/
theorem IsGoodScalePoint.cof_Iio_eq {ι : Type*} {I : Order.Ideal (Set ι)} {lam : Cardinal.{u}}
    {f : lam.ord.ToType → ι → Ordinal.{u}} {δ : lam.ord.ToType} {κ : Cardinal.{u}}
    (h : IsGoodScalePoint I f δ κ) : Order.cof (Set.Iio δ) = κ := by
  obtain ⟨hκ, α, _, hmono, hlt, hcof, _⟩ := h
  let α' : κ.ord.ToType → Set.Iio δ := fun ξ ↦ ⟨α ξ, hlt ξ⟩
  have hmono' : StrictMono α' := fun _ _ hxy ↦ hmono hxy
  have hcof' : IsCofinal (Set.range α') := fun ⟨β, hβ⟩ ↦
    let ⟨ξ, hξ⟩ := hcof β hβ
    ⟨α' ξ, Set.mem_range_self ξ, hξ⟩
  rw [← Order.cof_congr_of_strictMono hmono' hcof', Ordinal.cof_toType, hκ.cof_ord]

/-- Monotonicity of `IsGoodScalePoint` under enlarging the ambient ideal `I ≤ J`. -/
theorem IsGoodScalePoint.mono_ideal {ι : Type*} {I J : Order.Ideal (Set ι)} (hIJ : I ≤ J)
    {lam : Cardinal.{u}} {f : lam.ord.ToType → ι → Ordinal.{u}} {δ : lam.ord.ToType}
    {κ : Cardinal.{u}} (h : IsGoodScalePoint I f δ κ) : IsGoodScalePoint J f δ κ := by
  obtain ⟨hκ, α, E, hmono, hlt, hcof, hE, hgood⟩ := h
  exact ⟨hκ, α, E, hmono, hlt, hcof, fun ξ ↦ hIJ (hE ξ), hgood⟩

private lemma noMaxOrder_ord_toType {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    NoMaxOrder κ.ord.ToType := by
  rw [← Ordinal.isSuccPrelimit_type_lt_iff, Ordinal.type_toType]
  exact (Cardinal.isSuccLimit_ord hκ.aleph0_le).isSuccPrelimit

private lemma exists_gt_of_card_lt_cof_Iio {lam κ : Cardinal.{u}} {δ : lam.ord.ToType}
    (hcofδ : Order.cof (Set.Iio δ) = κ) {S : Set (Set.Iio δ)} (hS : #S < κ) :
    ∃ u : Set.Iio δ, ∀ z ∈ S, z < u :=
  not_isCofinal_iff.mp fun hc ↦ hS.not_ge (hcofδ ▸ Order.cof_le hc)

private noncomputable def goodStepH {ι : Type*} {lam κ : Cardinal.{u}} {δ : lam.ord.ToType}
    (f : lam.ord.ToType → ι → Ordinal.{u}) (g : ι → Ordinal.{u})
    (u : Set.Iio δ) (ξ : κ.ord.ToType) (ih : ∀ ζ < ξ, Set.Iio δ) (i : ι) : Ordinal.{u} :=
  max (if f u.1 i < g i then f u.1 i else 0)
    (⨆ ζ : Set.Iio ξ, if f (ih ζ.1 ζ.2).1 i < g i then f (ih ζ.1 ζ.2).1 i else 0)

private lemma goodStepH_lt {ι : Type*} {lam κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (f : lam.ord.ToType → ι → Ordinal.{u}) {g : ι → Ordinal.{u}} (hg_cof : ∀ i, κ ≤ (g i).cof)
    {δ : lam.ord.ToType} (u : Set.Iio δ) (ξ : κ.ord.ToType) (ih : ∀ ζ < ξ, Set.Iio δ) (i : ι) :
    goodStepH f g u ξ ih i < g i := by
  have hg_pos : 0 < g i := Ordinal.cof_pos.mp (hκ.pos.trans_le (hg_cof i))
  have hIio : #(Set.Iio ξ) < (g i).cof := by
    have hlt := Cardinal.mk_Iio_lt ξ (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
    rw [Cardinal.mk_ord_toType] at hlt
    exact hlt.trans_le (hg_cof i)
  dsimp only [goodStepH]
  refine max_lt (by split_ifs <;> assumption) (Ordinal.iSup_lt_of_lt_cof hIio fun ζ ↦ ?_)
  split_ifs <;> assumption

private lemma idealLe_goodStepH {ι : Type*} {I : Order.Ideal (Set ι)} {lam κ : Cardinal.{u}}
    {δ : lam.ord.ToType} (f : lam.ord.ToType → ι → Ordinal.{u}) (g : ι → Ordinal.{u})
    (u : Set.Iio δ) (hg_u : I.IdealLt (f u.1) g) (ξ : κ.ord.ToType) (ih : ∀ ζ < ξ, Set.Iio δ) :
    I.IdealLe (f u.1) (goodStepH f g u ξ ih) := by
  rw [Order.Ideal.idealLt_iff] at hg_u
  rw [Order.Ideal.idealLe_iff]
  refine I.lower (fun i hi ↦ ?_) hg_u
  intro hlt
  apply hi
  dsimp only [goodStepH]
  rw [ite_eq_left_iff.mpr fun hn ↦ absurd hlt hn]
  exact le_max_left _ _

/-- **Shelah's Scale-Club Good-Point Theorem (EUB → Good point)**: for any proper ideal `I`,
regular `κ`, `δ : lam.ord.ToType` with `Order.cof (Set.Iio δ) = κ`, if `f` is strictly
`I`-increasing below `δ` and admits an exact upper bound `g : ι → Ordinal.{u}` modulo `I` with
`∀ i, κ ≤ (g i).cof`, then `δ` is a good scale point (`IsGoodScalePoint I f δ κ`). -/
theorem isGoodScalePoint_of_isExactUpperBoundModIdeal {ι : Type*} {I : Order.Ideal (Set ι)}
    (hI : I.IsProper) {lam κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {δ : lam.ord.ToType} (hcofδ : Order.cof (Set.Iio δ) = κ)
    {f : lam.ord.ToType → ι → Ordinal.{u}}
    (hf_inc : ∀ ⦃x y : lam.ord.ToType⦄, x < y → y < δ → I.IdealLt (f x) (f y))
    {g : ι → Ordinal.{u}} (hg_eub : IsExactUpperBoundModIdeal I (fun x : Set.Iio δ ↦ f x.1) g)
    (hg_cof : ∀ i : ι, κ ≤ (g i).cof) :
    IsGoodScalePoint I f δ κ := by
  classical
  -- Step 1: Enumerate a cofinal subset of `Set.Iio δ` of order type `κ.ord.ToType`.
  obtain ⟨hg_lt, hg_cof_eub⟩ := isExactUpperBoundModIdeal_iff.mp hg_eub
  obtain ⟨s, hs_cof, hs_type⟩ := Ordinal.exists_ord_cof_eq (Set.Iio δ)
  rw [hcofδ, ← Ordinal.type_toType κ.ord] at hs_type
  obtain ⟨r⟩ := Ordinal.type_eq.mp hs_type
  let e : κ.ord.ToType ≃o s := (OrderIso.ofRelIsoLT r).symm
  let β : κ.ord.ToType → Set.Iio δ := fun ξ ↦ (e ξ).1
  have hβ_cof : ∀ z : Set.Iio δ, ∃ ξ : κ.ord.ToType, z ≤ β ξ := fun z ↦ by
    obtain ⟨w, hw, hzw⟩ := hs_cof z
    exact ⟨e.symm ⟨w, hw⟩, by simpa only [β, e.apply_symm_apply] using hzw⟩
  -- Step 2: Construct `αSub : κ.ord.ToType → Set.Iio δ` recursively via `goodStepH` and EUB.
  have hprev_lt : ∀ (ξ : κ.ord.ToType) (ih : ∀ ζ < ξ, Set.Iio δ),
      #(({β ξ} ∪ Set.range fun ζ : Set.Iio ξ ↦ ih ζ.1 ζ.2 : Set (Set.Iio δ))) < κ := by
    intro ξ ih
    have h1 : #({β ξ} : Set (Set.Iio δ)) < κ := by
      rw [Cardinal.mk_singleton]; exact Cardinal.one_lt_aleph0.trans_le hκ.aleph0_le
    have h2 : #(Set.range fun ζ : Set.Iio ξ ↦ ih ζ.1 ζ.2) < κ := by
      refine Cardinal.mk_range_le.trans_lt ?_
      simpa only [Cardinal.mk_ord_toType] using
        Cardinal.mk_Iio_lt ξ (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
    exact (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ.aleph0_le h1 h2)
  let stepU : ∀ (ξ : κ.ord.ToType), (∀ ζ < ξ, Set.Iio δ) → Set.Iio δ := fun ξ ih ↦
    Classical.choose (exists_gt_of_card_lt_cof_Iio hcofδ (hprev_lt ξ ih))
  have hstepU_gt : ∀ (ξ : κ.ord.ToType) (ih : ∀ ζ < ξ, Set.Iio δ),
      β ξ < stepU ξ ih ∧ ∀ ζ (hζ : ζ < ξ), ih ζ hζ < stepU ξ ih := fun ξ ih ↦ by
    have hs := Classical.choose_spec (exists_gt_of_card_lt_cof_Iio hcofδ (hprev_lt ξ ih))
    exact ⟨hs (β ξ) (Or.inl rfl), fun ζ hζ ↦ hs _ (Or.inr ⟨⟨ζ, hζ⟩, rfl⟩)⟩
  let stepSpec : ∀ (ξ : κ.ord.ToType) (ih : ∀ ζ < ξ, Set.Iio δ),
      ∃ a : Set.Iio δ, I.IdealLt (goodStepH f g (stepU ξ ih) ξ ih) (f a.1) := fun ξ ih ↦
    hg_cof_eub (goodStepH f g (stepU ξ ih) ξ ih)
      (I.idealLt_of_lt (goodStepH_lt hκ f hg_cof (stepU ξ ih) ξ ih))
  let step : ∀ (ξ : κ.ord.ToType), (∀ ζ < ξ, Set.Iio δ) → Set.Iio δ := fun ξ ih ↦
    Classical.choose (stepSpec ξ ih)
  let αSub : κ.ord.ToType → Set.Iio δ := WellFounded.fix wellFounded_lt step
  -- Step 3: Verify `stepU ξ < αSub ξ` using strict `<_I`-monotonicity of `f` below `δ`.
  have hαSub_lt_f : ∀ ξ : κ.ord.ToType,
      I.IdealLt (goodStepH f g (stepU ξ fun ζ _ ↦ αSub ζ) ξ (fun ζ _ ↦ αSub ζ))
        (f (αSub ξ).1) := fun ξ ↦ by
    have hs := Classical.choose_spec (stepSpec ξ (fun ζ _ ↦ αSub ζ))
    change I.IdealLt _ (f (step ξ (fun ζ _ ↦ αSub ζ)).1) at hs
    rwa [← WellFounded.fix_eq wellFounded_lt step ξ] at hs
  have hu_lt_α : ∀ ξ : κ.ord.ToType, (stepU ξ fun ζ _ ↦ αSub ζ) < αSub ξ := fun ξ ↦ by
    by_contra! hle
    have hlt_step : I.IdealLt (f (stepU ξ fun ζ _ ↦ αSub ζ).1) (f (αSub ξ).1) :=
      (idealLe_goodStepH f g (stepU ξ fun ζ _ ↦ αSub ζ) (hg_lt _) ξ _).trans_idealLt
        (hαSub_lt_f ξ)
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact (heq ▸ hlt_step).irrefl hI _
    · exact (hf_inc hlt (stepU ξ fun ζ _ ↦ αSub ζ).2).asymm hI hlt_step
  -- Step 4: Assemble `α`, error sets `E ξ ∈ I`, and pointwise monotonicity off `E ζ ∪ E ξ`.
  let α : κ.ord.ToType → lam.ord.ToType := fun ξ ↦ (αSub ξ).1
  let E : κ.ord.ToType → Set ι := fun ξ ↦
    {i : ι | ¬ f (α ξ) i < g i} ∪
      {i : ι | ¬ goodStepH f g (stepU ξ fun ζ _ ↦ αSub ζ) ξ (fun ζ _ ↦ αSub ζ) i < f (α ξ) i}
  rw [isGoodScalePoint_iff]
  refine ⟨hκ, α, E, ?_, fun ξ ↦ (αSub ξ).2, fun z hz ↦ ?_, fun ξ ↦ ?_, fun ζ ξ hζξ i hiζ hiξ ↦ ?_⟩
  · intro ζ ξ hζξ
    exact ((hstepU_gt ξ fun ζ _ ↦ αSub ζ).2 ζ hζξ).trans (hu_lt_α ξ)
  · obtain ⟨ξ, hξ⟩ := hβ_cof ⟨z, hz⟩
    exact ⟨ξ, hξ.trans ((hstepU_gt ξ fun ζ _ ↦ αSub ζ).1.trans (hu_lt_α ξ)).le⟩
  · exact I.sup_mem (hg_lt (αSub ξ)) (hαSub_lt_f ξ)
  · have hlt_g : f (α ζ) i < g i := not_not.mp fun hn ↦ hiζ (Or.inl hn)
    have hlt_f : goodStepH f g (stepU ξ fun ζ' _ ↦ αSub ζ') ξ
        (fun ζ' _ ↦ αSub ζ') i < f (α ξ) i := not_not.mp fun hn ↦ hiξ (Or.inr hn)
    have hle_sup : f (α ζ) i ≤
        goodStepH f g (stepU ξ fun ζ' _ ↦ αSub ζ') ξ (fun ζ' _ ↦ αSub ζ') i := by
      refine le_trans ?_ (le_max_right _ _)
      refine le_trans ?_ (le_ciSup (Ordinal.bddAbove_iff_small.mpr inferInstance)
        (⟨ζ, hζξ⟩ : Set.Iio ξ))
      change f (α ζ) i ≤ if f (α ζ) i < g i then f (α ζ) i else 0
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hlt_g hn]
    exact hle_sup.trans_lt hlt_f

/-- **Good-point cofinality theorem (good-locus supremum)**: for any good point `(α, E)` of
regular cofinality `κ` and any subset `B : Set ι` on which `{ξ | i ∉ E ξ}` is cofinal in `κ`,
the good-locus supremum `g_good i := ⨆ ξ : {ξ // i ∉ E ξ}, f (α ξ.1) i` satisfies
`(g_good i).cof = κ` for every `i ∈ B`. -/
theorem cof_iSup_good_eq_of_isGoodScalePoint {ι : Type*} {lam κ : Cardinal.{u}}
    (hκ : κ.IsRegular) {f : lam.ord.ToType → ι → Ordinal.{u}}
    {α : κ.ord.ToType → lam.ord.ToType} {E : κ.ord.ToType → Set ι}
    (hgood : ∀ ⦃ζ ξ : κ.ord.ToType⦄, ζ < ξ → ∀ i, i ∉ E ζ → i ∉ E ξ → f (α ζ) i < f (α ξ) i)
    {B : Set ι} (hcof : ∀ i ∈ B, IsCofinal {ξ : κ.ord.ToType | i ∉ E ξ}) :
    ∀ i ∈ B, (⨆ ξ : {ξ : κ.ord.ToType // i ∉ E ξ}, f (α ξ.1) i).cof = κ := by
  intro i hiB
  let S : Set κ.ord.ToType := {ξ : κ.ord.ToType | i ∉ E ξ}
  have hS_cof : IsCofinal S := hcof i hiB
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
  have : NoMaxOrder S := hS_cof.noMaxOrder
  have hmono : StrictMono (fun ξ : S ↦ f (α ξ.1) i) := fun ζ ξ hxy ↦ hgood hxy i ζ.2 ξ.2
  change (⨆ ξ : S, f (α ξ.1) i).cof = κ
  rw [Ordinal.cof_iSup hmono, Order.cof_eq_of_isCofinal hS_cof, Ordinal.cof_toType, hκ.cof_ord]

/-- **Good-point cofinality theorem (full supremum under pointwise dominance)**: if in addition
every coordinate `i ∈ B` has every term `f (α ξ) i` dominated by a good index `η` (`i ∉ E η`,
in particular whenever `fun ξ ↦ f (α ξ) i` is `Monotone`), then `(⨆ ξ, f (α ξ) i).cof = κ`. -/
theorem cof_iSup_eq_of_isGoodScalePoint_of_monotone {ι : Type*} {lam κ : Cardinal.{u}}
    (hκ : κ.IsRegular) {f : lam.ord.ToType → ι → Ordinal.{u}}
    {α : κ.ord.ToType → lam.ord.ToType} {E : κ.ord.ToType → Set ι}
    (hgood : ∀ ⦃ζ ξ : κ.ord.ToType⦄, ζ < ξ → ∀ i, i ∉ E ζ → i ∉ E ξ → f (α ζ) i < f (α ξ) i)
    {B : Set ι} (hcof : ∀ i ∈ B, IsCofinal {ξ : κ.ord.ToType | i ∉ E ξ})
    (hdom : ∀ i ∈ B, ∀ ξ : κ.ord.ToType, ∃ η : κ.ord.ToType, i ∉ E η ∧ f (α ξ) i ≤ f (α η) i) :
    ∀ i ∈ B, (⨆ ξ : κ.ord.ToType, f (α ξ) i).cof = κ := by
  intro i hiB
  let ξ₀ : κ.ord.ToType := Ordinal.ToType.mk ⟨0, hκ.ord_pos⟩
  have : Nonempty κ.ord.ToType := ⟨ξ₀⟩
  obtain ⟨η₀, hη₀, _⟩ := hcof i hiB ξ₀
  have : Nonempty {ξ : κ.ord.ToType // i ∉ E ξ} := ⟨⟨η₀, hη₀⟩⟩
  let G : κ.ord.ToType → Ordinal.{u} := fun ξ ↦ f (α ξ) i
  let F : {ξ : κ.ord.ToType // i ∉ E ξ} → Ordinal.{u} := fun ξ ↦ f (α ξ.1) i
  have heq : (⨆ ξ : κ.ord.ToType, G ξ) = ⨆ ξ : {ξ : κ.ord.ToType // i ∉ E ξ}, F ξ := by
    apply le_antisymm
    · refine ciSup_le fun ξ ↦ ?_
      obtain ⟨η, hη, hle⟩ := hdom i hiB ξ
      exact hle.trans (le_ciSup (Ordinal.bddAbove_iff_small.mpr inferInstance :
        BddAbove (Set.range F)) ⟨η, hη⟩)
    · exact ciSup_le fun ξ ↦ le_ciSup (Ordinal.bddAbove_iff_small.mpr inferInstance :
        BddAbove (Set.range G)) ξ.1
  change (⨆ ξ : κ.ord.ToType, G ξ).cof = κ
  rw [heq]
  exact cof_iSup_good_eq_of_isGoodScalePoint hκ hgood hcof i hiB

private lemma pow_card_lt_of_mem_pcfSpectrum {A : Set Cardinal.{u}}
    (hA : IsStronglyProgressiveCardinalSet A) {μ : Cardinal.{u}} (hμ : μ ∈ pcfSpectrum A) :
    (2 : Cardinal.{u + 1}) ^ #A < Cardinal.lift.{u + 1} μ := by
  have : Small.{u} A := hA.small
  obtain ⟨hA_reg, hA_pow⟩ := isStronglyProgressiveCardinalSet_iff.mp hA
  let p : Cardinal.{u} := (2 : Cardinal.{u}) ^ #(Shrink.{u} A)
  have hp_lift : Cardinal.lift.{u + 1} p = (2 : Cardinal.{u + 1}) ^ #A := by
    simp only [p, ← lift_mk_shrink, Cardinal.lift_power, Cardinal.lift_ofNat]
  have hp_lt_A : ∀ a ∈ A, Order.succ p ≤ a := fun a ha ↦ by
    refine Order.succ_le_of_lt (Cardinal.lift_lt.mp ?_)
    rw [hp_lift]
    exact hA_pow a ha
  rw [← hp_lift, Cardinal.lift_lt]
  exact Order.succ_le_iff.mp (le_of_mem_pcfSpectrum hA_reg hp_lt_A hμ)

/-- **Additive locality and singular-limit no-gap on small subsets `S ⊆ pcfSpectrum A`**:
if `A` is strongly progressive and `S ⊆ pcfSpectrum A` is nonempty with `#S ≤ #A`, then `S` is
strongly progressive, `pcfSpectrum S ⊆ pcfSpectrum A`, `pcfSpectrum S` has a maximum
`μ_max ∈ pcfSpectrum A` with `sSup S ≤ μ_max`, and if `sSup S` is singular (or `∉ pcfSpectrum S`),
then `Order.succ (sSup S) ≤ μ_max`. -/
theorem isStronglyProgressive_of_subset_pcfSpectrum {A S : Set Cardinal.{u}}
    (hA : IsStronglyProgressiveCardinalSet A) (hSA : S ⊆ pcfSpectrum A) (hSne : S.Nonempty)
    (hcard : #S ≤ #A) :
    IsStronglyProgressiveCardinalSet S ∧
      pcfSpectrum S ⊆ pcfSpectrum A ∧
      ∃ μ_max ∈ pcfSpectrum S, IsGreatest (pcfSpectrum S) μ_max ∧ μ_max ∈ pcfSpectrum A ∧
        sSup S ≤ μ_max ∧
        ((sSup S).IsSingular → Order.succ (sSup S) ≤ μ_max) ∧
        (sSup S ∉ pcfSpectrum S → Order.succ (sSup S) ≤ μ_max) := by
  obtain ⟨hA_reg, hA_pow⟩ := isStronglyProgressiveCardinalSet_iff.mp hA
  have hS_sp : IsStronglyProgressiveCardinalSet S := by
    rw [isStronglyProgressiveCardinalSet_iff]
    refine ⟨fun μ hμ ↦ isRegular_of_mem_pcfSpectrum (hSA hμ), fun μ hμ ↦ ?_⟩
    exact (Cardinal.power_le_power_left two_ne_zero hcard).trans_lt
      (pow_card_lt_of_mem_pcfSpectrum hA (hSA hμ))
  obtain ⟨hS_reg, _⟩ := isStronglyProgressiveCardinalSet_iff.mp hS_sp
  have : Small.{u} A := hA.small
  have : Small.{u} S := hS_sp.small
  let eA := equivShrink A
  let eS := equivShrink S
  let a : Shrink.{u} A → Cardinal.{u} := fun x ↦ (eA.symm x).1
  let b : Shrink.{u} S → Cardinal.{u} := fun x ↦ (eS.symm x).1
  have hsub_pcf : pcfSpectrum S ⊆ pcfSpectrum A := by
    have hsub := shelah_pcfClosure_transitive_cofinality (a := a) (b := b)
      (fun i ↦ hA_reg _ (eA.symm i).2)
      (fun j ↦ by
        rw [← pcfSpectrum_eq_pcfSet]
        exact hSA (eS.symm j).2)
      (fun i ↦ by
        rw [← Cardinal.lift_lt.{u, u + 1}, lift_mk_shrink]
        exact (hcard.trans_lt (Cardinal.cantor #A)).trans (hA_pow _ (eA.symm i).2))
    rw [← pcfSpectrum_eq_pcfSet, ← pcfSpectrum_eq_pcfSet] at hsub
    exact hsub
  obtain ⟨μ_max, hμ_mem, hμ_max⟩ := exists_max_pcfSpectrum hS_sp hSne
  have hsup_le : sSup S ≤ μ_max :=
    csSup_le hSne fun ν hν ↦ hμ_max ν (subset_pcfSpectrum hS_reg hν)
  have hnot_mem_jump : sSup S ∉ pcfSpectrum S → Order.succ (sSup S) ≤ μ_max := fun hnot ↦
    Order.succ_le_of_lt (hsup_le.lt_of_ne fun heq ↦ hnot (heq ▸ hμ_mem))
  have hsing_jump : (sSup S).IsSingular → Order.succ (sSup S) ≤ μ_max := fun hsing ↦
    hnot_mem_jump fun hmem ↦ hsing.not_isRegular (isRegular_of_mem_pcfSpectrum hmem)
  exact ⟨hS_sp, hsub_pcf, μ_max, hμ_mem, ⟨hμ_mem, hμ_max⟩, hsub_pcf hμ_mem, hsup_le,
    hsing_jump, hnot_mem_jump⟩

/-- **Generator spectrum localization**: for any strongly progressive `A` and any `B_lam : Set A`
satisfying `IsPcfGenerator` for `lam` and `B_lam ∉ shelahBoundedIdeal A lam`, `lam` is the
greatest element of `pcfSpectrum (Subtype.val '' B_lam)`. -/
theorem isGreatest_pcfSpectrum_image_of_generator {A : Set Cardinal.{u}}
    (hA : IsStronglyProgressiveCardinalSet A) {lam : Cardinal.{u}} {B_lam : Set A}
    (hgen : IsPcfGenerator (fun a : A ↦ Cardinal.lift.{u + 1} a.1)
      (Cardinal.lift.{u + 1} lam) B_lam)
    (hnot : B_lam ∉ shelahBoundedIdeal A lam) :
    IsGreatest (pcfSpectrum (Subtype.val '' B_lam)) lam := by
  have : Small.{u} A := hA.small
  obtain ⟨hA_reg, _⟩ := isStronglyProgressiveCardinalSet_iff.mp hA
  have hB1 : B_lam ∈ shelahBoundedIdeal A (Order.succ lam) := by
    rw [shelahBoundedIdeal_succ_eq_pcfLeIdeal hA_reg lam]
    exact hgen.mem_pcfLeIdeal
  have hsub_succ : pcfSpectrum (Subtype.val '' B_lam) ⊆ Set.Iio (Order.succ lam) :=
    (mem_shelahBoundedIdeal_iff_pcfSpectrum_subset hA_reg).mp hB1
  have hnot_sub : ¬ pcfSpectrum (Subtype.val '' B_lam) ⊆ Set.Iio lam := by
    rwa [← mem_shelahBoundedIdeal_iff_pcfSpectrum_subset hA_reg]
  rw [Set.not_subset] at hnot_sub
  obtain ⟨μ, hμ_mem, hμ_ge⟩ := hnot_sub
  rw [Set.mem_Iio, not_lt] at hμ_ge
  have hμ_le : μ ≤ lam := Order.lt_succ_iff.mp (hsub_succ hμ_mem)
  have hlam_mem : lam ∈ pcfSpectrum (Subtype.val '' B_lam) :=
    (le_antisymm hμ_le hμ_ge) ▸ hμ_mem
  exact ⟨hlam_mem, fun ν hν ↦ Order.lt_succ_iff.mp (hsub_succ hν)⟩

/-- **Finite-union additivity of `pcfSpectrum`**: `pcfSpectrum (A₁ ∪ A₂) = pcfSpectrum A₁ ∪
pcfSpectrum A₂`. -/
theorem pcfSpectrum_union_eq {A₁ A₂ : Set Cardinal.{u}}
    (hA₁ : ∀ a ∈ A₁, a.IsRegular) (hA₂ : ∀ a ∈ A₂, a.IsRegular) :
    pcfSpectrum (A₁ ∪ A₂) = pcfSpectrum A₁ ∪ pcfSpectrum A₂ :=
  pcfSpectrum_union fun a ha ↦ ha.elim (hA₁ a) (hA₂ a)

/-- **Finite indexed union additivity of `pcfSpectrum`**. -/
theorem pcfSpectrum_biUnion_finset {κ : Type*} (S : Finset κ) (A : κ → Set Cardinal.{u})
    (hA : ∀ k ∈ S, ∀ a ∈ A k, a.IsRegular) :
    pcfSpectrum (⋃ k ∈ S, A k) = ⋃ k ∈ S, pcfSpectrum (A k) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, pcfSpectrum_empty]
  | @insert k₀ s _ ih =>
    simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
    have hreg_s : ∀ a ∈ ⋃ k ∈ s, A k, a.IsRegular := fun a ha ↦ by
      rw [Set.mem_iUnion₂] at ha
      obtain ⟨k, hk, hak⟩ := ha
      exact hA k (Finset.mem_insert_of_mem hk) a hak
    rw [pcfSpectrum_union_eq (hA k₀ (Finset.mem_insert_self k₀ s)) hreg_s,
      ih fun k hk ↦ hA k (Finset.mem_insert_of_mem hk)]

/-- **Main theorem on additive locality, singular-limit no-gap, and good-point EUB dichotomy**:
combines small-subset additive locality (`pcfSpectrum S ⊆ pcfSpectrum A`), the singular-limit
successor jump `Order.succ (sSup S) ≤ max pcf(S) ∈ pcf(A)`, generator spectrum localization
`max pcf(B_lam) = lam`, finite-union additivity, and both directions of Shelah's scale-club
good-point dichotomy. -/
theorem pcfGenerator_additiveLocality_noInaccessibleGap :
    (∀ {A S : Set Cardinal.{u}}, IsStronglyProgressiveCardinalSet A → S ⊆ pcfSpectrum A →
      S.Nonempty → #S ≤ #A →
      IsStronglyProgressiveCardinalSet S ∧ pcfSpectrum S ⊆ pcfSpectrum A ∧
        ∃ μ_max ∈ pcfSpectrum S, IsGreatest (pcfSpectrum S) μ_max ∧ μ_max ∈ pcfSpectrum A ∧
          sSup S ≤ μ_max ∧ ((sSup S).IsSingular → Order.succ (sSup S) ≤ μ_max)) ∧
    (∀ {A : Set Cardinal.{u}}, IsStronglyProgressiveCardinalSet A → ∀ {lam : Cardinal.{u}}
      {B_lam : Set A},
      IsPcfGenerator (fun a : A ↦ Cardinal.lift.{u + 1} a.1) (Cardinal.lift.{u + 1} lam) B_lam →
      B_lam ∉ shelahBoundedIdeal A lam → IsGreatest (pcfSpectrum (Subtype.val '' B_lam)) lam) ∧
    (∀ {A₁ A₂ : Set Cardinal.{u}},
      (∀ a ∈ A₁, a.IsRegular) → (∀ a ∈ A₂, a.IsRegular) →
      pcfSpectrum (A₁ ∪ A₂) = pcfSpectrum A₁ ∪ pcfSpectrum A₂) ∧
    (∀ {ι : Type u} {I : Order.Ideal (Set ι)}, I.IsProper → ∀ {lam κ : Cardinal.{u}},
      κ.IsRegular → ∀ {δ : lam.ord.ToType}, Order.cof (Set.Iio δ) = κ →
      ∀ {f : lam.ord.ToType → ι → Ordinal.{u}},
      (∀ ⦃x y : lam.ord.ToType⦄, x < y → y < δ → I.IdealLt (f x) (f y)) →
      ∀ {g : ι → Ordinal.{u}}, IsExactUpperBoundModIdeal I (fun x : Set.Iio δ ↦ f x.1) g →
      (∀ i : ι, κ ≤ (g i).cof) → IsGoodScalePoint I f δ κ) ∧
    (∀ {ι : Type u} {lam κ : Cardinal.{u}}, κ.IsRegular →
      ∀ {f : lam.ord.ToType → ι → Ordinal.{u}}
      {α : κ.ord.ToType → lam.ord.ToType} {E : κ.ord.ToType → Set ι},
      (∀ ⦃ζ ξ : κ.ord.ToType⦄, ζ < ξ → ∀ i, i ∉ E ζ → i ∉ E ξ → f (α ζ) i < f (α ξ) i) →
      ∀ {B : Set ι}, (∀ i ∈ B, IsCofinal {ξ : κ.ord.ToType | i ∉ E ξ}) →
      ∀ i ∈ B, (⨆ ξ : {ξ : κ.ord.ToType // i ∉ E ξ}, f (α ξ.1) i).cof = κ) := by
  refine ⟨fun {A S} hA hSA hSne hcard ↦ ?_,
    fun {A} hA {lam B_lam} hgen hnot ↦
      isGreatest_pcfSpectrum_image_of_generator hA hgen hnot,
    fun {A₁ A₂} hA₁ hA₂ ↦ pcfSpectrum_union_eq hA₁ hA₂,
    fun {ι I} hI {lam κ} hκ {δ} hcofδ {f} hf_inc {g} hg_eub hg_cof ↦
      isGoodScalePoint_of_isExactUpperBoundModIdeal hI hκ hcofδ hf_inc hg_eub hg_cof,
    fun {ι lam κ} hκ {f α E} hgood {B} hcof ↦
      cof_iSup_good_eq_of_isGoodScalePoint hκ hgood hcof⟩
  obtain ⟨hS_sp, hsub, μ_max, hmem, hgreat, hmemA, hsup, hsing, _⟩ :=
    isStronglyProgressive_of_subset_pcfSpectrum hA hSA hSne hcard
  exact ⟨hS_sp, hsub, μ_max, hmem, hgreat, hmemA, hsup, hsing⟩

end GoodPointsAndAdditiveLocality

/-! ### Section 4: Canonical Singular-Limit and Good-Point Sharpness Results -/

section CanonicalExamples

/-- Exact supremum of `infiniteStronglyProgressiveSet.{u}`: it equals
`ℵ_{succ ((2^ℵ₀).ord) + ω}`. -/
theorem sSup_infiniteStronglyProgressiveSet :
    sSup infiniteStronglyProgressiveSet.{u} =
      Cardinal.aleph (Order.succ ((2 : Cardinal.{u}) ^ ℵ₀).ord + ω) := by
  let θ : Ordinal.{u} := Order.succ ((2 : Cardinal.{u}) ^ ℵ₀).ord
  let g : ℕ → Cardinal.{u} := fun n ↦ Cardinal.aleph (θ + (n : Ordinal.{u}))
  have hsup_ord : (⨆ n : ℕ, θ + (n : Ordinal.{u})) = θ + ω := by
    apply le_antisymm
    · refine ciSup_le fun n ↦ add_le_add_right (Ordinal.natCast_lt_omega0 n).le θ
    · rw [← Ordinal.iSup_natCast, (Ordinal.isNormal_add_right θ).leftOrdContinuous.map_ciSup
        (Ordinal.bddAbove_iff_small.mpr inferInstance)]
  rw [infiniteStronglyProgressiveSet_def, sSup_range]
  change (⨆ n : ℕ, g n) = Cardinal.aleph (θ + ω)
  apply le_antisymm
  · exact ciSup_le fun n ↦ Cardinal.aleph.monotone
      (add_le_add_right (Ordinal.natCast_lt_omega0 n).le θ)
  · by_contra! hlt
    have hale0 : (ℵ₀ : Cardinal.{u}) ≤ ⨆ n : ℕ, g n :=
      (Cardinal.aleph0_le_aleph θ).trans
        (by simpa only [g, Nat.cast_zero, add_zero] using
          le_ciSup (Cardinal.bddAbove_of_small : BddAbove (Set.range g)) (0 : ℕ))
    obtain ⟨η, hη⟩ := Cardinal.mem_range_aleph_iff.mpr hale0
    have hle_all : ∀ n : ℕ, θ + (n : Ordinal.{u}) ≤ η := fun n ↦ by
      rw [← Cardinal.aleph_le_aleph, hη]
      exact le_ciSup (Cardinal.bddAbove_of_small : BddAbove (Set.range g)) n
    have hle_sum : θ + ω ≤ η := hsup_ord ▸ ciSup_le hle_all
    exact hlt.not_ge (hη ▸ Cardinal.aleph.monotone hle_sum)

/-- The supremum of `infiniteStronglyProgressiveSet.{u}` is a singular cardinal of cofinality `ℵ₀`.
-/
theorem isSingular_sSup_infiniteStronglyProgressiveSet :
    (sSup infiniteStronglyProgressiveSet.{u}).IsSingular := by
  let θ : Ordinal.{u} := Order.succ ((2 : Cardinal.{u}) ^ ℵ₀).ord
  rw [sSup_infiniteStronglyProgressiveSet, Cardinal.isSingular_aleph_iff]
  refine ⟨Ordinal.isSuccLimit_add θ Ordinal.isSuccLimit_omega0, ?_⟩
  rw [Ordinal.cof_add θ Ordinal.omega0_ne_zero, Ordinal.cof_omega0, ← Cardinal.aleph_zero,
    Cardinal.aleph_lt_aleph]
  exact lt_of_le_of_lt (bot_le : (0 : Ordinal.{u}) ≤ _)
    (lt_add_of_pos_right _ Ordinal.omega0_pos)

/-- Singular-limit successor jump on `infiniteStronglyProgressiveSet.{u}`:
`Order.succ (sSup A) ≤ max (pcfSpectrum A)`. -/
theorem infiniteStronglyProgressiveSet_succ_sSup_le_max :
    ∃ lam_max ∈ pcfSpectrum infiniteStronglyProgressiveSet.{u},
      IsGreatest (pcfSpectrum infiniteStronglyProgressiveSet.{u}) lam_max ∧
      Order.succ (sSup infiniteStronglyProgressiveSet.{u}) ≤ lam_max := by
  have hA := isStronglyProgressive_infiniteStronglyProgressiveSet.{u}
  obtain ⟨hA_reg, _⟩ := isStronglyProgressiveCardinalSet_iff.mp hA
  have hne := infiniteStronglyProgressiveSet_nonempty.{u}
  obtain ⟨_, _, μ_max, hmem, hgreat, _, _, hsing, _⟩ :=
    isStronglyProgressive_of_subset_pcfSpectrum hA (subset_pcfSpectrum hA_reg) hne le_rfl
  exact ⟨μ_max, hmem, hgreat, hsing isSingular_sSup_infiniteStronglyProgressiveSet.{u}⟩

-- Example: `ω < ω₁` is a good scale point of cofinality `ℵ₀` admitting constant `ω` as an EUB.
example :
    let δ : (ℵ₁ : Cardinal.{u}).ord.ToType :=
      Ordinal.ToType.mk ⟨ω, Cardinal.ord_aleph 1 ▸ Ordinal.omega0_lt_omega_one⟩
    let f : (ℵ₁ : Cardinal.{u}).ord.ToType → PUnit.{u + 1} → Ordinal.{u} :=
      fun x _ ↦ (Ordinal.ToType.toOrd x).1
    IsGoodScalePoint (⊥ : Order.Ideal (Set PUnit.{u + 1})) f δ (ℵ₀ : Cardinal.{u}) ∧
      IsExactUpperBoundModIdeal (⊥ : Order.Ideal (Set PUnit.{u + 1}))
        (fun x : Set.Iio δ ↦ f x.1) (fun _ ↦ (ω : Ordinal.{u})) := by
  intro δ f
  have hδ_ord : (Ordinal.ToType.toOrd δ).1 = ω := by
    change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨ω, _⟩)).1 = ω
    rw [OrderIso.symm_apply_apply]
  have hbot : (⊥ : Order.Ideal (Set PUnit.{u + 1})).IsProper :=
    Order.Ideal.isProper_iff_top_notMem.mpr fun htop ↦
      Set.univ_nonempty.ne_empty (Set.subset_empty_iff.mp (Order.Ideal.mem_principal.mp htop))
  have hcofδ : Order.cof (Set.Iio δ) = (ℵ₀ : Cardinal.{u}) := by
    let φ : ℕ → Set.Iio δ := fun n ↦
      ⟨Ordinal.ToType.mk ⟨(n : Ordinal.{u}),
        (Ordinal.natCast_lt_omega0 n).trans (Cardinal.ord_aleph 1 ▸ Ordinal.omega0_lt_omega_one)⟩,
        Ordinal.ToType.mk.strictMono (Subtype.mk_lt_mk.mpr (Ordinal.natCast_lt_omega0 n))⟩
    have hφ_mono : StrictMono φ := fun m n hmn ↦
      Subtype.mk_lt_mk.mpr (Ordinal.ToType.mk.strictMono
        (Subtype.mk_lt_mk.mpr (Nat.cast_lt.mpr hmn)))
    have hφ_cof : IsCofinal (Set.range φ) := fun ⟨x, hx⟩ ↦ by
      have hxlt : (Ordinal.ToType.toOrd x).1 < ω := by
        rw [← hδ_ord]
        exact Subtype.mk_lt_mk.mp (Ordinal.ToType.mk.symm.strictMono hx)
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hxlt
      refine ⟨φ n, Set.mem_range_self n, le_of_eq ?_⟩
      apply Subtype.ext
      apply Ordinal.ToType.mk.symm.injective
      apply Subtype.ext
      simpa only [φ, OrderIso.symm_apply_apply] using hn
    have hc := Order.lift_cof_congr_of_strictMono hφ_mono hφ_cof
    rw [Order.cof_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero] at hc
    exact hc.symm
  have hf_inc : ∀ ⦃x y : (ℵ₁ : Cardinal.{u}).ord.ToType⦄, x < y → y < δ →
      (⊥ : Order.Ideal (Set PUnit.{u + 1})).IdealLt (f x) (f y) := fun x y hxy _ ↦
    Order.Ideal.idealLt_of_lt _ fun _ ↦ Ordinal.ToType.mk.symm.strictMono hxy
  have hg_eub : IsExactUpperBoundModIdeal (⊥ : Order.Ideal (Set PUnit.{u + 1}))
      (fun x : Set.Iio δ ↦ f x.1) (fun _ ↦ (ω : Ordinal.{u})) := by
    rw [isExactUpperBoundModIdeal_iff]
    refine ⟨fun x ↦ Order.Ideal.idealLt_of_lt _ fun _ ↦ ?_, fun h hh ↦ ?_⟩
    · change (Ordinal.ToType.toOrd x.1).1 < ω
      rw [← hδ_ord]
      exact Subtype.mk_lt_mk.mp (Ordinal.ToType.mk.symm.strictMono x.2)
    · have hlt : h PUnit.unit < ω := by
        rw [Order.Ideal.idealLt_iff, ← Order.Ideal.principal_bot, Order.Ideal.mem_principal] at hh
        exact not_not.mp fun hn ↦ hh hn
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hlt
      let yOrd : Ordinal.{u} := ↑(n + 1)
      have hyOrd : yOrd < (ℵ₁ : Cardinal.{u}).ord :=
        (Ordinal.natCast_lt_omega0 (n + 1)).trans
          (Cardinal.ord_aleph 1 ▸ Ordinal.omega0_lt_omega_one)
      let y : (ℵ₁ : Cardinal.{u}).ord.ToType := Ordinal.ToType.mk ⟨yOrd, hyOrd⟩
      have hyδ : y < δ := Ordinal.ToType.mk.strictMono
        (Subtype.mk_lt_mk.mpr (Ordinal.natCast_lt_omega0 (n + 1)))
      refine ⟨⟨y, hyδ⟩, Order.Ideal.idealLt_of_lt _ fun _ ↦ ?_⟩
      change h PUnit.unit < (Ordinal.ToType.toOrd y).1
      rw [hn]
      simpa only [y, OrderIso.symm_apply_apply, yOrd, Nat.cast_lt] using Nat.lt_succ_self n
  exact ⟨isGoodScalePoint_of_isExactUpperBoundModIdeal hbot Cardinal.isRegular_aleph0 hcofδ hf_inc
    hg_eub fun _ ↦ by rw [Ordinal.cof_omega0], hg_eub⟩

/-- Sharpness theorem: if `f` is not monotone at an exceptional coordinate `i ∈ E 0`,
`{ξ | i ∉ E ξ}` can still be cofinal in `κ` while `(⨆ ξ, f (α ξ) i).cof ≠ κ`, showing why the
good-point cofinality theorem restricts the supremum to `{ξ | i ∉ E ξ}` (or assumes dominance). -/
theorem exists_isGoodScalePoint_cof_iSup_ne :
    ∃ (lam κ : Cardinal.{u}) (f : lam.ord.ToType → PUnit.{u + 1} → Ordinal.{u})
      (α : κ.ord.ToType → lam.ord.ToType) (E : κ.ord.ToType → Set PUnit.{u + 1}),
      κ.IsRegular ∧
      (∀ ⦃ζ ξ : κ.ord.ToType⦄, ζ < ξ → ∀ i, i ∉ E ζ → i ∉ E ξ → f (α ζ) i < f (α ξ) i) ∧
      IsCofinal {ξ : κ.ord.ToType | PUnit.unit ∉ E ξ} ∧
      (⨆ ξ : κ.ord.ToType, f (α ξ) PUnit.unit).cof ≠ κ ∧
      (⨆ ξ : {ξ : κ.ord.ToType // PUnit.unit ∉ E ξ}, f (α ξ.1) PUnit.unit).cof = κ := by
  let lam : Cardinal.{u} := ℵ₁
  let κ : Cardinal.{u} := ℵ₀
  have hord : κ.ord < lam.ord := by
    dsimp only [κ, lam]
    rw [Cardinal.ord_aleph0, Cardinal.ord_aleph 1]
    exact Ordinal.omega0_lt_omega_one
  let α : κ.ord.ToType → lam.ord.ToType := fun ξ ↦
    Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd ξ).1, (Ordinal.ToType.toOrd ξ).2.trans hord⟩
  have hα_ord : ∀ ξ : κ.ord.ToType,
      (Ordinal.ToType.toOrd (α ξ)).1 = (Ordinal.ToType.toOrd ξ).1 := fun ξ ↦ by
    change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk _)).1 = _
    rw [OrderIso.symm_apply_apply]
  let f : lam.ord.ToType → PUnit.{u + 1} → Ordinal.{u} := fun x _ ↦
    if (Ordinal.ToType.toOrd x).1 = 0 then ω₁ else (Ordinal.ToType.toOrd x).1
  let E : κ.ord.ToType → Set PUnit.{u + 1} := fun ξ ↦
    if (Ordinal.ToType.toOrd ξ).1 = 0 then Set.univ else ∅
  have hcof_S : IsCofinal {ξ : κ.ord.ToType | PUnit.unit ∉ E ξ} := fun ξ ↦ by
    have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType Cardinal.isRegular_aleph0
    obtain ⟨η, hξη⟩ := exists_gt ξ
    have hη_ne : (Ordinal.ToType.toOrd η).1 ≠ 0 := by
      intro h0
      have hle : (Ordinal.ToType.toOrd ξ).1 < (Ordinal.ToType.toOrd η).1 :=
        Ordinal.ToType.mk.symm.strictMono hξη
      rw [h0] at hle
      exact (bot_le : (0 : Ordinal.{u}) ≤ _).not_gt hle
    exact ⟨η, by simp only [Set.mem_ofPred_eq, E, hη_ne, ↓reduceIte, Set.notMem_empty,
      not_false_eq_true], hξη.le⟩
  have hgood : ∀ ⦃ζ ξ : κ.ord.ToType⦄, ζ < ξ → ∀ i, i ∉ E ζ → i ∉ E ξ →
      f (α ζ) i < f (α ξ) i := fun ζ ξ hζξ ⟨⟩ hζ hξ ↦ by
    have hζ0 : (Ordinal.ToType.toOrd ζ).1 ≠ 0 := fun h0 ↦
      hζ (by simp only [E, h0, ↓reduceIte, Set.mem_univ])
    have hξ0 : (Ordinal.ToType.toOrd ξ).1 ≠ 0 := fun h0 ↦
      hξ (by simp only [E, h0, ↓reduceIte, Set.mem_univ])
    have hlt : (Ordinal.ToType.toOrd ζ).1 < (Ordinal.ToType.toOrd ξ).1 := by
      change (Ordinal.ToType.mk.symm ζ).1 < (Ordinal.ToType.mk.symm ξ).1
      exact Subtype.mk_lt_mk.mp (Ordinal.ToType.mk.symm.strictMono hζξ)
    simpa only [f, hα_ord, hζ0, hξ0, ↓reduceIte] using hlt
  have hsup_eq : (⨆ ξ : κ.ord.ToType, f (α ξ) PUnit.unit) = ω₁ := by
    apply le_antisymm
    · refine ciSup_le fun ξ ↦ ?_
      dsimp only [f]
      rw [hα_ord]
      split_ifs
      · exact le_rfl
      · have hlt : (Ordinal.ToType.toOrd ξ).1 < ω :=
          Cardinal.ord_aleph0 ▸ (Ordinal.ToType.toOrd ξ).2
        exact (hlt.trans Ordinal.omega0_lt_omega_one).le
    · let ξ₀ : κ.ord.ToType := Ordinal.ToType.mk ⟨0, Cardinal.ord_pos.mpr Cardinal.aleph0_pos⟩
      have hξ₀_ord : (Ordinal.ToType.toOrd ξ₀).1 = 0 := by
        change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk _)).1 = 0
        rw [OrderIso.symm_apply_apply]
      have h0 : f (α ξ₀) PUnit.unit = ω₁ := by
        simp only [f, hα_ord, hξ₀_ord, ↓reduceIte]
      exact h0 ▸ le_ciSup (Ordinal.bddAbove_iff_small.mpr inferInstance) ξ₀
  refine ⟨lam, κ, f, α, E, Cardinal.isRegular_aleph0, hgood, hcof_S, ?_, ?_⟩
  · rw [hsup_eq, Cardinal.cof_omega_one]
    exact Cardinal.aleph0_lt_aleph_one.ne'
  · exact cof_iSup_good_eq_of_isGoodScalePoint Cardinal.isRegular_aleph0 hgood (fun _ _ ↦ hcof_S)
      PUnit.unit (Set.mem_univ PUnit.unit)

end CanonicalExamples

end PaperLib.SetTheory.Pcf

end
