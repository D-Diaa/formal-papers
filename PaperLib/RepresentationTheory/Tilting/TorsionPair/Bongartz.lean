module

public import PaperLib.RepresentationTheory.Tilting.TorsionPair.Generated
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.CategoryTheory.Abelian.TorsionTheory.Basic

import TauCeti.Algebra.Homology.Ext.Realization
import TauCeti.CategoryTheory.Abelian.DiagramLemmas.CokernelComp

/-!
# Length-`1` Coresolutions, Tilting Torsion Pairs, and Bongartz Completion

This module develops length-$1$ coresolution retract stability, classical $1$-tilting torsion
pairs, and Bongartz's universal extension and completion theorem over `Mathlib` and `TauCeti`:

1. **Length-$1$ coresolution retract stability (`isCoresolvedOneBy`)**: closure under isomorphisms,
   zero objects, binary and finite products, Schanuel/codiagonal retract stability over
   $\mathrm{Ext}^1$-self-orthogonal classes (`isStableUnderRetracts_isCoresolvedOneBy`), and
   `TauCeti.additiveClosure` permanence (`additiveClosure_le_isCoresolvedOneBy_additiveClosure`).
2. **Degree-$1$ right `Ext`-orthogonal and classical $1$-tilting generation (`kerExtOne`)**:
   closure under zero objects, retracts, extensions, binary/finite products, and (under projective
   dimension $\le 1$) quotients, plus `kerExtOne_eq_isFinitelyGeneratedByObj`,
   `kerExtOne_le_isGeneratedByObj`, and `rightOrthogonal_kerExtOne_eq`.
3. **Trace subobjects, tilting torsion theory, and Bongartz universal completion**: trace
   cokernel orthogonality (`rightOrthogonal_singleton_cokernel_of_trace`), explicit finite
   `End T`-generated traces (`exists_trace_mono_of_end_generates`), classical $1$-tilting
   `CategoryTheory.Abelian.TorsionTheory` (`torsionTheory_kerExtOne_of_forall_exists_mono`), and
   Bongartz's universal extension and completion (`exists_bongartz_shortExact`,
   `hasProjectiveDimensionLE_one_biprod_of_bongartz`, `ext_biprod_eq_zero_of_bongartz`,
   `additiveClosure_le_isCoresolvedOneBy_biprod_of_bongartz`,
   `isProjective_le_isCoresolvedOneBy_biprod_of_bongartz`).

## Main declarations

* `CategoryTheory.ObjectProperty.isCoresolvedOneBy`,
  `CategoryTheory.ObjectProperty.isStableUnderRetracts_isCoresolvedOneBy`,
  `CategoryTheory.ObjectProperty.additiveClosure_le_isCoresolvedOneBy_additiveClosure`: length-$1$
  coresolutions and retract stability.
* `CategoryTheory.ObjectProperty.kerExtOne`,
  `CategoryTheory.ObjectProperty.isClosedUnderQuotients_kerExtOne`,
  `CategoryTheory.ObjectProperty.kerExtOne_eq_isFinitelyGeneratedByObj`,
  `CategoryTheory.ObjectProperty.kerExtOne_le_isGeneratedByObj`,
  `CategoryTheory.ObjectProperty.rightOrthogonal_kerExtOne_eq`: degree-$1$ right `Ext`-orthogonal
  and classical $1$-tilting generation.
* `CategoryTheory.Abelian.rightOrthogonal_singleton_cokernel_of_trace`,
  `CategoryTheory.Abelian.exists_trace_mono_of_end_generates`,
  `CategoryTheory.Abelian.torsionTheory_kerExtOne_of_forall_exists_mono`: trace subobjects and
  classical $1$-tilting torsion pairs.
* `CategoryTheory.Abelian.surjective_postcomp_extClass_of_generates`,
  `CategoryTheory.Abelian.kerExtOne_X₂_of_generates`,
  `CategoryTheory.Abelian.exists_bongartz_shortExact`,
  `CategoryTheory.Abelian.hasProjectiveDimensionLE_one_biprod_of_bongartz`,
  `CategoryTheory.Abelian.ext_biprod_eq_zero_of_bongartz`,
  `CategoryTheory.Abelian.additiveClosure_le_isCoresolvedOneBy_biprod_of_bongartz`,
  `CategoryTheory.Abelian.isProjective_le_isCoresolvedOneBy_biprod_of_bongartz`: Bongartz
  universal extensions and completion.
-/

@[expose] public section

universe w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open scoped ZeroObject

namespace CategoryTheory.ObjectProperty

/-! ### 1. Retract Stability of Length-`1` Coresolutions -/

section Coresolutions

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- `isCoresolvedOneBy Q X` holds when there is a short exact sequence
`0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0` with `X ≅ S.X₁` and `S.X₂, S.X₃ ∈ Q`. -/
def isCoresolvedOneBy (Q : ObjectProperty C) : ObjectProperty C :=
  fun X ↦
    ∃ S : ShortComplex C, S.ShortExact ∧ Nonempty (X ≅ S.X₁) ∧ Q S.X₂ ∧ Q S.X₃

/-- Definitional equation for `isCoresolvedOneBy`. -/
lemma isCoresolvedOneBy_def (Q : ObjectProperty C) :
    isCoresolvedOneBy Q = fun X ↦
      ∃ S : ShortComplex C,
        S.ShortExact ∧ Nonempty (X ≅ S.X₁) ∧ Q S.X₂ ∧ Q S.X₃ := rfl

/-- Membership characterization for `isCoresolvedOneBy Q`. -/
@[simp, grind =]
lemma isCoresolvedOneBy_iff (Q : ObjectProperty C) (X : C) :
    isCoresolvedOneBy Q X ↔
      ∃ S : ShortComplex C,
        S.ShortExact ∧ Nonempty (X ≅ S.X₁) ∧ Q S.X₂ ∧ Q S.X₃ := Iff.rfl

/-- `isCoresolvedOneBy Q X` is equivalent to the existence of a short exact sequence with
`S.X₁ = X` and `S.X₂, S.X₃ ∈ Q`. -/
theorem isCoresolvedOneBy_iff_exists_eq (Q : ObjectProperty C) (X : C) :
    isCoresolvedOneBy Q X ↔
      ∃ S : ShortComplex C, S.ShortExact ∧ S.X₁ = X ∧ Q S.X₂ ∧ Q S.X₃ := by
  refine ⟨?_,
    fun ⟨S, hS, h₁, h₂, h₃⟩ ↦ ⟨S, hS, ⟨eqToIso h₁.symm⟩, h₂, h₃⟩⟩
  rintro ⟨S, hS, ⟨e⟩, h₂, h₃⟩
  let T : ShortComplex C := ShortComplex.mk (e.hom ≫ S.f) S.g (by simp [S.zero])
  let eS : T ≅ S := ShortComplex.isoMk e (Iso.refl _) (Iso.refl _) (by simp [T]) (by simp [T])
  exact ⟨T, ShortComplex.shortExact_of_iso eS.symm hS, rfl, h₂, h₃⟩

/-- Monotonicity of `isCoresolvedOneBy` in the coresolving class. -/
theorem isCoresolvedOneBy_mono {P Q : ObjectProperty C} (hPQ : P ≤ Q) :
    isCoresolvedOneBy P ≤ isCoresolvedOneBy Q :=
  fun _ ⟨S, hS, hIso, h₂, h₃⟩ ↦ ⟨S, hS, hIso, hPQ _ h₂, hPQ _ h₃⟩

/-- `isCoresolvedOneBy Q` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsIsCoresolvedOneBy (Q : ObjectProperty C) :
    (isCoresolvedOneBy Q).IsClosedUnderIsomorphisms where
  of_iso e :=
    fun ⟨S, hS, ⟨e₁⟩, h₂, h₃⟩ ↦ ⟨S, hS, ⟨e.symm ≪≫ e₁⟩, h₂, h₃⟩

end Coresolutions

section CoresolutionsAbelian

variable {C : Type u} [Category.{v} C] [Abelian C]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Every object of `Q` belongs to `isCoresolvedOneBy Q` whenever `Q` contains a zero object. -/
theorem le_isCoresolvedOneBy (Q : ObjectProperty C) [Q.ContainsZero] :
    Q ≤ isCoresolvedOneBy Q := fun X hX ↦
  let ⟨_, hZ, hQZ⟩ := Q.exists_prop_of_containsZero
  let S : ShortComplex C := ShortComplex.mk (𝟙 X) (hZ.from_ X) (hZ.eq_of_tgt _ _)
  ⟨S, (ShortComplex.Splitting.ofIsIsoOfIsZero S inferInstance hZ).shortExact,
    ⟨Iso.refl X⟩, hX, hQZ⟩

/-- `isCoresolvedOneBy Q` contains zero objects whenever `Q` contains zero objects. -/
instance instContainsZeroIsCoresolvedOneBy (Q : ObjectProperty C) [Q.ContainsZero] :
    (isCoresolvedOneBy Q).ContainsZero where
  exists_zero := let ⟨Z, hZ, hQZ⟩ := Q.exists_prop_of_containsZero
    ⟨Z, hZ, le_isCoresolvedOneBy Q Z hQZ⟩

/-- `isCoresolvedOneBy Q` is closed under binary products whenever `Q` is. -/
instance instIsClosedUnderBinaryProductsIsCoresolvedOneBy (Q : ObjectProperty C)
    [Q.IsClosedUnderBinaryProducts] : (isCoresolvedOneBy Q).IsClosedUnderBinaryProducts :=
  isClosedUnderBinaryProducts_of_prop_biprod _
    fun _ _ ⟨SA, hSA, ⟨eA⟩, hA₂, hA₃⟩ ⟨SB, hSB, ⟨eB⟩, hB₂, hB₃⟩ ↦
      ⟨SA.biprod SB, hSA.biprod hSB, ⟨biprod.mapIso eA eB⟩,
        Q.prop_biprod_of_isClosedUnderBinaryProducts hA₂ hB₂,
        Q.prop_biprod_of_isClosedUnderBinaryProducts hA₃ hB₃⟩

/-- `isCoresolvedOneBy Q` is closed under finite products whenever `Q` contains zero objects and is
closed under binary products. -/
instance instIsClosedUnderFiniteProductsIsCoresolvedOneBy (Q : ObjectProperty C)
    [Q.ContainsZero] [Q.IsClosedUnderBinaryProducts] :
    (isCoresolvedOneBy Q).IsClosedUnderFiniteProducts := IsClosedUnderFiniteProducts.mk'

private lemma retract_iso_kernel_biprod {P X : C} (r : Retract P X) :
    Nonempty (X ≅ P ⊞ kernel r.r) := by
  have : Epi r.r := ⟨fun _ _ h ↦ by simpa [reassoc_of% r.retract] using r.i ≫= h⟩
  have hS := TauCeti.kernelSequence_shortExact r.r
  exact ⟨(ShortComplex.Splitting.ofExactOfSection _ hS.exact r.i r.retract
    hS.mono_f).isoBinaryBiproduct ≪≫ biprod.braiding _ _⟩

private lemma schanuel_cokernel_shortExact {P K T₀ T₁ : C} (u : P ⊞ K ⟶ T₀)
    (v : T₀ ⟶ T₁) (huv : u ≫ v = 0) (hS : (ShortComplex.mk u v huv).ShortExact) :
    ∃ (i₃ : T₀ ⟶ cokernel (biprod.inl ≫ u) ⊞ cokernel (biprod.inr ≫ u))
      (τ₃ : cokernel (biprod.inl ≫ u) ⊞ cokernel (biprod.inr ≫ u) ⟶ T₁)
      (h0 : i₃ ≫ τ₃ = 0), (ShortComplex.mk i₃ τ₃ h0).ShortExact := by
  have : Mono u := hS.mono_f; have : Epi v := hS.epi_g
  let uP : P ⟶ T₀ := biprod.inl ≫ u; let uK : K ⟶ T₀ := biprod.inr ≫ u
  have : Mono uP := mono_comp _ _; have : Mono uK := mono_comp _ _
  let a : P ⊞ K ⟶ (P ⊞ K) ⊞ T₀ := biprod.inl
  let diag : T₀ ⟶ T₀ ⊞ T₀ := biprod.lift (𝟙 T₀) (-𝟙 T₀)
  let codiag : T₀ ⊞ T₀ ⟶ T₀ := biprod.desc (𝟙 T₀) (𝟙 T₀)
  have : Epi codiag := epi_of_epi_fac (biprod.inl_desc (𝟙 T₀) (𝟙 T₀))
  have : Epi (codiag ≫ v) := epi_comp _ _
  let b : (P ⊞ K) ⊞ T₀ ⟶ T₀ ⊞ T₀ := biprod.desc (biprod.map uP uK) diag
  have hab : a ≫ b = biprod.map uP uK := by simp [a, b]
  have hu_fac : biprod.map uP uK ≫ codiag = u := by ext <;> simp [uP, uK, codiag]
  have hb_codiag : b ≫ codiag = biprod.fst ≫ u := by
    apply biprod.hom_ext'
    · rw [← Category.assoc, biprod.inl_desc, hu_fac, ← Category.assoc, biprod.inl_fst,
        Category.id_comp]
    · simp [b, diag, codiag, ← Category.assoc]
  have hb_mono : Mono b := Preadditive.mono_of_cancel_zero _ fun w hw ↦ by
    have h1 : (w ≫ b) ≫ codiag = 0 := by rw [hw, zero_comp]
    rw [Category.assoc, hb_codiag, ← Category.assoc] at h1
    have hw1 : w ≫ biprod.fst = 0 := (cancel_mono u).mp (by simp [h1])
    have hw_eta : w = (w ≫ biprod.fst) ≫ biprod.inl + (w ≫ biprod.snd) ≫ biprod.inr := by
      ext <;> simp
    have h2 : (w ≫ b) ≫ biprod.fst = 0 := by rw [hw, zero_comp]
    rw [hw_eta, hw1, zero_comp, zero_add, Category.assoc, Category.assoc] at h2
    have hw2 : w ≫ biprod.snd = 0 := by simpa [b, diag] using h2
    apply biprod.hom_ext <;> simp [hw1, hw2]
  let c₁ : CokernelCofork a := CokernelCofork.ofπ biprod.snd (by simp [a])
  have hc₁ : IsColimit c₁ :=
    (ShortComplex.Splitting.ofHasBinaryBiproduct (P ⊞ K) T₀).gIsCokernel
  have hS_sum := (TauCeti.cokernelSequence_shortExact uP).biprod
    (TauCeti.cokernelSequence_shortExact uK)
  let c₂ : CokernelCofork (biprod.map uP uK) :=
    CokernelCofork.ofπ (biprod.map (cokernel.π uP) (cokernel.π uK))
      ((ShortComplex.cokernelSequence uP).biprod (ShortComplex.cokernelSequence uK)).zero
  have hc₂ : IsColimit c₂ := hS_sum.gIsCokernel
  let c₃ : CokernelCofork b := CokernelCofork.ofπ (codiag ≫ v)
    (by rw [← Category.assoc, hb_codiag, Category.assoc, huv, comp_zero])
  have hc₃ : IsColimit c₃ := CokernelCofork.IsColimit.ofπ' _ _ fun w hw ↦ by
    have h1 : diag ≫ w = 0 := by simpa [b] using biprod.inr ≫= hw
    have h2 : w = biprod.fst ≫ (biprod.inl ≫ w) + biprod.snd ≫ (biprod.inr ≫ w) := by
      apply biprod.hom_ext' <;> simp
    rw [h2] at h1
    have hw_eq : biprod.inl ≫ w = biprod.inr ≫ w :=
      sub_eq_zero.mp (by simpa [diag, sub_eq_add_neg] using h1)
    have hw_cod : codiag ≫ (biprod.inl ≫ w) = w := by
      apply biprod.hom_ext' <;> simp [codiag, hw_eq]
    have hu_w : u ≫ (biprod.inl ≫ w) = 0 := by
      rw [← hu_fac, Category.assoc, hw_cod]; simpa [b] using biprod.inl ≫= hw
    exact ⟨hS.exact.desc (biprod.inl ≫ w) hu_w,
      by rw [Category.assoc, hS.exact.g_desc, hw_cod]⟩
  let i₃ : T₀ ⟶ cokernel uP ⊞ cokernel uK :=
    diag ≫ biprod.map (cokernel.π uP) (cokernel.π uK)
  let τ₃ : cokernel uP ⊞ cokernel uK ⟶ T₁ :=
    biprod.desc (cokernel.desc uP v (by simp [uP, huv])) (cokernel.desc uK v (by simp [uK, huv]))
  have hu : Cofork.π c₁ ≫ i₃ = b ≫ Cofork.π c₂ := by
    apply biprod.hom_ext'
    · dsimp [c₁, c₂, i₃, b]; rw [biprod.inl_snd_assoc, zero_comp, biprod.inl_desc_assoc]
      apply biprod.hom_ext' <;> simp
    · simp [c₁, c₂, i₃, b]
  have hv : Cofork.π c₂ ≫ τ₃ = Cofork.π c₃ := by
    apply biprod.hom_ext' <;> simp [c₂, c₃, τ₃, codiag]
  exact ⟨i₃, τ₃, _,
    TauCeti.shortExact_of_isColimit_cokernelCofork hab hb_mono hc₁ hc₂ hc₃ hu hv⟩

section RetractCoresolutionExt

variable [HasExt.{w} C]

private lemma iso_biprod_of_extClass_eq_zero {S : ShortComplex C} (hS : S.ShortExact)
    (h0 : hS.extClass = (0 : Ext.{w} S.X₃ S.X₁ 1)) :
    Nonempty (S.X₂ ≅ S.X₁ ⊞ S.X₃) := by
  obtain ⟨x, hx⟩ :=
    Ext.contravariant_sequence_exact₁ hS S.X₁ (Ext.mk₀ (𝟙 S.X₁)) rfl (by simp [h0])
  have hfr : S.f ≫ Ext.addEquiv₀ x = 𝟙 S.X₁ := Ext.homEquiv₀.symm.injective (by
    rw [Ext.homEquiv₀_symm_apply, Ext.homEquiv₀_symm_apply, ← Ext.mk₀_comp_mk₀,
      Ext.mk₀_addEquiv₀_apply]
    exact hx)
  exact ⟨(ShortComplex.Splitting.ofExactOfRetraction S hS.exact (Ext.addEquiv₀ x) hfr
    hS.epi_g).isoBinaryBiproduct⟩

/-- **Retract stability of length-$1$ coresolutions** over an $\mathrm{Ext}^1$-self-orthogonal
class: if `Q` is stable under retracts and binary products and `Ext¹(A, B) = 0` for all
`A, B ∈ Q`, then `isCoresolvedOneBy Q` is stable under retracts. -/
theorem isStableUnderRetracts_isCoresolvedOneBy (Q : ObjectProperty C)
    [Q.IsStableUnderRetracts] [Q.IsClosedUnderBinaryProducts]
    (hQ : ∀ ⦃A B : C⦄, Q A → Q B → ∀ e : Ext.{w} A B 1, e = 0) :
    (isCoresolvedOneBy Q).IsStableUnderRetracts where
  of_retract {P X} r hX := by
    obtain ⟨ePK⟩ := retract_iso_kernel_biprod r
    obtain ⟨S, hS, h1, hT₀, hT₁⟩ :=
      (isCoresolvedOneBy_iff_exists_eq Q _).mp ((isCoresolvedOneBy Q).prop_of_iso ePK hX)
    let f : P ⊞ kernel r.r ⟶ S.X₂ := eqToHom h1.symm ≫ S.f
    have hS' : (ShortComplex.mk f S.g (by simp [f, S.zero])).ShortExact :=
      ShortComplex.shortExact_of_iso
        (ShortComplex.isoMk (eqToIso h1) (Iso.refl _) (Iso.refl _) (by simp [f]) (by simp)) hS
    obtain ⟨_, _, _, hSES⟩ := schanuel_cokernel_shortExact f S.g _ hS'
    obtain ⟨eSplit⟩ := iso_biprod_of_extClass_eq_zero hSES (hQ hT₁ hT₀ _)
    have hQP : Q (cokernel (biprod.inl ≫ f)) := IsStableUnderRetracts.of_biprod_left Q
      (Q.prop_of_iso eSplit.symm (Q.prop_biprod_of_isClosedUnderBinaryProducts hT₀ hT₁))
    have : Mono f := hS'.mono_f
    have : Mono (biprod.inl ≫ f : P ⟶ S.X₂) := mono_comp _ _
    exact ⟨ShortComplex.cokernelSequence (biprod.inl ≫ f),
      TauCeti.cokernelSequence_shortExact (biprod.inl ≫ f), ⟨Iso.refl P⟩, hT₀, hQP⟩

end RetractCoresolutionExt

end CoresolutionsAbelian

/-! ### 2. Degree-`1` Right `Ext`-Orthogonal (`kerExtOne`) and Classical `1`-Tilting Generation -/

section KerExtOne

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The degree-$1$ right `Ext`-orthogonal `T^{\perp_1}`, consisting of objects `M` with
`Ext¹(T, M) = 0`. -/
def kerExtOne (T : C) : ObjectProperty C := fun M ↦ ∀ e : Ext.{w} T M 1, e = 0

/-- Definitional equation for `kerExtOne`. -/
lemma kerExtOne_def (T : C) : kerExtOne.{w} T = fun M ↦ ∀ e : Ext.{w} T M 1, e = 0 := rfl

/-- Membership characterization for `kerExtOne T`. -/
@[simp, grind =]
lemma kerExtOne_iff (T M : C) : kerExtOne.{w} T M ↔ ∀ e : Ext.{w} T M 1, e = 0 := Iff.rfl

/-- `kerExtOne T` contains all zero objects. -/
instance instContainsZeroKerExtOne (T : C) : (kerExtOne.{w} T).ContainsZero where
  exists_zero := ⟨0, isZero_zero C,
    fun e ↦ (TauCeti.subsingleton_ext_of_isZero_right T (isZero_zero C) 1).elim e 0⟩

/-- `kerExtOne T` is stable under retracts. -/
instance instIsStableUnderRetractsKerExtOne (T : C) : (kerExtOne.{w} T).IsStableUnderRetracts where
  of_retract r hY e := by
    rw [← Ext.comp_mk₀_id e, ← r.retract, ← Ext.mk₀_comp_mk₀,
      ← Ext.comp_assoc (a₁₂ := 1) e (Ext.mk₀ r.i) (Ext.mk₀ r.r) (add_zero 1) (zero_add 0)
        (add_zero 1),
      hY (e.comp (Ext.mk₀ r.i) (add_zero 1)), Ext.zero_comp]

/-- `kerExtOne T` is closed under extensions in short exact sequences. -/
instance instIsClosedUnderExtensionsKerExtOne (T : C) :
    (kerExtOne.{w} T).IsClosedUnderExtensions where
  prop_X₂_of_shortExact hS h₁ h₃ e := by
    obtain ⟨x₁, rfl⟩ := Ext.covariant_sequence_exact₂ T hS e (h₃ _)
    rw [h₁ x₁, Ext.zero_comp]

/-- `kerExtOne T` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsKerExtOne (T : C) :
    (kerExtOne.{w} T).IsClosedUnderBinaryProducts :=
  isClosedUnderBinaryProducts_of_prop_biprod _ fun _ _ hA hB ↦ (kerExtOne.{w} T).prop_biprod hA hB

/-- `kerExtOne T` is closed under finite products. -/
instance instIsClosedUnderFiniteProductsKerExtOne (T : C) :
    (kerExtOne.{w} T).IsClosedUnderFiniteProducts := IsClosedUnderFiniteProducts.mk'

/-- Every `W ∈ TauCeti.additiveClosure T` satisfies `Ext¹(W, M) = 0` when `M ∈ kerExtOne T`. -/
theorem ext_eq_zero_of_additiveClosure_left {T W M : C} (hW : TauCeti.additiveClosure T W)
    (hM : kerExtOne.{w} T M) (e : Ext.{w} W M 1) : e = 0 := by
  let P : ObjectProperty C := fun A ↦ ∀ x : Ext.{w} A M 1, x = 0
  have : P.ContainsZero := ⟨0, isZero_zero C,
    fun x ↦ (TauCeti.subsingleton_ext_of_isZero_left (isZero_zero C) M 1).elim x 0⟩
  have : P.IsStableUnderRetracts := ⟨fun r hB x ↦ by
    rw [← Ext.mk₀_id_comp x, ← r.retract, ← Ext.mk₀_comp_mk₀,
      Ext.comp_assoc_of_second_deg_zero,
      hB ((Ext.mk₀ r.r).comp x (zero_add 1)), Ext.comp_zero]⟩
  have : P.IsClosedUnderBinaryProducts := isClosedUnderBinaryProducts_of_prop_biprod P
    fun A B hA hB x ↦ Ext.biprodAddEquiv.map_eq_zero_iff.mp (Prod.ext (hA _) (hB _))
  have : P.IsClosedUnderFiniteProducts := IsClosedUnderFiniteProducts.mk'
  exact (TauCeti.additiveClosure_le_iff (Q := P).mpr hM) W hW e

/-- If `Ext¹(T, T) = 0`, then `Ext¹(A, B) = 0` for all `A, B ∈ TauCeti.additiveClosure T`. -/
theorem ext_eq_zero_of_additiveClosure {T A B : C} (hTT : ∀ e : Ext.{w} T T 1, e = 0)
    (hA : TauCeti.additiveClosure T A) (hB : TauCeti.additiveClosure T B)
    (e : Ext.{w} A B 1) : e = 0 :=
  ext_eq_zero_of_additiveClosure_left hA ((TauCeti.additiveClosure_le_iff.mpr hTT) B hB) e

/-- When `Ext¹(T, T) = 0` and `X ∈ isCoresolvedOneBy (TauCeti.additiveClosure T)`, the additive
closure `TauCeti.additiveClosure X` lies in `isCoresolvedOneBy (TauCeti.additiveClosure T)`. -/
theorem additiveClosure_le_isCoresolvedOneBy_additiveClosure {T X : C}
    (hTT : ∀ e : Ext.{w} T T 1, e = 0)
    (hX : isCoresolvedOneBy (TauCeti.additiveClosure T) X) :
    TauCeti.additiveClosure X ≤ isCoresolvedOneBy (TauCeti.additiveClosure T) := by
  have : (TauCeti.additiveClosure T).ContainsZero :=
    ⟨0, isZero_zero C, (TauCeti.additiveClosure T).prop_of_isZero (isZero_zero C)⟩
  have := isStableUnderRetracts_isCoresolvedOneBy (TauCeti.additiveClosure T)
    fun _ _ hA hB ↦ ext_eq_zero_of_additiveClosure hTT hA hB
  exact TauCeti.additiveClosure_le_iff.mpr hX

/-- When `HasProjectiveDimensionLE T 1`, `kerExtOne T` is closed under quotients. -/
theorem isClosedUnderQuotients_kerExtOne (T : C) [HasProjectiveDimensionLE T 1] :
    (kerExtOne.{w} T).IsClosedUnderQuotients where
  prop_of_epi p _ hX e := by
    let S : ShortComplex C := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
    have hS : S.ShortExact := { exact := ShortComplex.kernelSequence_exact p }
    obtain ⟨x₂, rfl⟩ := Ext.covariant_sequence_exact₃ T hS e (rfl : 1 + 1 = 2)
      (Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT _ 2 (le_refl 2))
    rw [hX x₂, Ext.zero_comp]

/-- When `HasProjectiveDimensionLE T 1` and `Ext¹(T, T) = 0`, every finitely `T`-generated object
lies in `kerExtOne T`. -/
theorem isFinitelyGeneratedByObj_le_kerExtOne (T : C) [HasProjectiveDimensionLE T 1]
    (hTT : ∀ e : Ext.{w} T T 1, e = 0) :
    isFinitelyGeneratedByObj T ≤ kerExtOne.{w} T := by
  have := isClosedUnderQuotients_kerExtOne.{w} T
  exact fun _ ⟨m, π, _⟩ ↦ (kerExtOne.{w} T).prop_of_epi π
    ((TauCeti.additiveClosure_le_iff.mpr hTT) _ (TauCeti.additiveClosure_biproduct m))

/-- If `M ∈ kerExtOne T` receives an epimorphism from
`P ∈ isCoresolvedOneBy (additiveClosure T)`, then `M` is finitely `T`-generated. -/
theorem isFinitelyGeneratedByObj_of_epi_of_isCoresolvedOneBy {T P M : C}
    (hP : isCoresolvedOneBy (TauCeti.additiveClosure T) P) (hM : kerExtOne.{w} T M)
    (p : P ⟶ M) [Epi p] : isFinitelyGeneratedByObj T M := by
  obtain ⟨S, hS, rfl, hT₀, hT₁⟩ :=
    (isCoresolvedOneBy_iff_exists_eq (TauCeti.additiveClosure T) P).mp hP
  obtain ⟨p', hp'⟩ := hS.exists_f_comp_eq_of_ext_eq_zero
    (fun x ↦ ext_eq_zero_of_additiveClosure_left hT₁ hM x) p
  have : Epi p' := epi_of_epi_fac hp'
  exact (isFinitelyGeneratedByObj T).prop_of_epi p'
    (additiveClosure_le_isFinitelyGeneratedByObj T S.X₂ hT₀)

/-- Any `M ∈ kerExtOne T ⊓ (singleton T).rightOrthogonal` receiving an epimorphism from
`isCoresolvedOneBy (TauCeti.additiveClosure T)` is a zero object. -/
theorem isZero_of_epi_of_isCoresolvedOneBy_of_rightOrthogonal {T P M : C}
    (hP : isCoresolvedOneBy (TauCeti.additiveClosure T) P) (hM : kerExtOne.{w} T M)
    (hOrth : (singleton T).rightOrthogonal M) (p : P ⟶ M) [Epi p] : IsZero M :=
  (IsZero.iff_id_eq_zero _).mpr (isGeneratedByObj_le_leftOrthogonal_rightOrthogonal T M
    (isFinitelyGeneratedByObj_le_isGeneratedByObj T M
      (isFinitelyGeneratedByObj_of_epi_of_isCoresolvedOneBy hP hM p)) (𝟙 M) hOrth)

/-- Under enough projectives and classical $1$-tilting hypotheses on `T`,
`kerExtOne T = isFinitelyGeneratedByObj T`. -/
theorem kerExtOne_eq_isFinitelyGeneratedByObj [EnoughProjectives C] (T : C)
    [HasProjectiveDimensionLE T 1] (hTT : ∀ e : Ext.{w} T T 1, e = 0)
    (hProj : isProjective C ≤ isCoresolvedOneBy (TauCeti.additiveClosure T)) :
    kerExtOne.{w} T = isFinitelyGeneratedByObj T :=
  le_antisymm (fun M hM ↦ isFinitelyGeneratedByObj_of_epi_of_isCoresolvedOneBy
    (hProj (Projective.over M) inferInstance) hM (Projective.π M))
    (isFinitelyGeneratedByObj_le_kerExtOne T hTT)

/-- Under enough projectives and classical $1$-tilting hypotheses on `T`,
`kerExtOne T ≤ isGeneratedByObj T`. -/
theorem kerExtOne_le_isGeneratedByObj [EnoughProjectives C] (T : C)
    [HasProjectiveDimensionLE T 1] (hTT : ∀ e : Ext.{w} T T 1, e = 0)
    (hProj : isProjective C ≤ isCoresolvedOneBy (TauCeti.additiveClosure T)) :
    kerExtOne.{w} T ≤ isGeneratedByObj T :=
  (kerExtOne_eq_isFinitelyGeneratedByObj T hTT hProj).le.trans
    (isFinitelyGeneratedByObj_le_isGeneratedByObj T)

/-- Under enough projectives and classical $1$-tilting hypotheses on `T`,
`(kerExtOne T).rightOrthogonal = (singleton T).rightOrthogonal`. -/
theorem rightOrthogonal_kerExtOne_eq [EnoughProjectives C] (T : C)
    [HasProjectiveDimensionLE T 1] (hTT : ∀ e : Ext.{w} T T 1, e = 0)
    (hProj : isProjective C ≤ isCoresolvedOneBy (TauCeti.additiveClosure T)) :
    (kerExtOne.{w} T).rightOrthogonal = (singleton T).rightOrthogonal :=
  le_antisymm (antitone_rightOrthogonal (singleton_le_iff.mpr hTT)) <| by
    simpa only [rightOrthogonal_leftOrthogonal_rightOrthogonal] using antitone_rightOrthogonal
      ((kerExtOne_le_isGeneratedByObj T hTT hProj).trans
        (isGeneratedByObj_le_leftOrthogonal_rightOrthogonal T))

end KerExtOne

end CategoryTheory.ObjectProperty

namespace CategoryTheory.Abelian

open CategoryTheory.ObjectProperty

/-! ### 3. Trace Subobjects, Tilting Torsion Theory, and Bongartz Universal Completion -/

section TiltingTorsionAndBongartz

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- **Trace subobject lemma**: if `i : W ⟶ X` is a monomorphism with `W ∈ kerExtOne T` factoring
every morphism `T ⟶ X`, then `cokernel i ∈ (singleton T).rightOrthogonal`. -/
theorem rightOrthogonal_singleton_cokernel_of_trace {T W X : C} (i : W ⟶ X) [Mono i]
    (hW : kerExtOne.{w} T W) (hfac : ∀ f : T ⟶ X, ∃ g : T ⟶ W, g ≫ i = f) :
    (singleton T).rightOrthogonal (cokernel i) := by
  rw [rightOrthogonal_iff]
  intro Y h hY
  obtain rfl : T = Y := (singleton_iff T Y).mp hY
  let S : ShortComplex C := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hS : S.ShortExact := { exact := ShortComplex.cokernelSequence_exact i }
  obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ T hS (Ext.mk₀ h) (zero_add 1) (hW _)
  have hlift : Ext.addEquiv₀ x₂ ≫ cokernel.π i = h := Ext.homEquiv₀.symm.injective (by
    rw [Ext.homEquiv₀_symm_apply, Ext.homEquiv₀_symm_apply, ← Ext.mk₀_comp_mk₀,
      Ext.mk₀_addEquiv₀_apply]
    exact hx₂)
  obtain ⟨g, hg⟩ := hfac (Ext.addEquiv₀ x₂)
  rw [← hlift, ← hg, Category.assoc, cokernel.condition, comp_zero]

/-- Explicit $T$-trace subobject `Abelian.image (biproduct.desc h)` when `h : Fin m → (T ⟶ X)`
generates `T ⟶ X` over `End T`. -/
theorem exists_trace_mono_of_end_generates {T X : C} [HasProjectiveDimensionLE T 1]
    (hTT : ∀ e : Ext.{w} T T 1, e = 0) {m : ℕ} (h : Fin m → (T ⟶ X))
    (hgen : ∀ f : T ⟶ X, ∃ c : Fin m → End T, f = ∑ j, (c j).asHom ≫ h j) :
    kerExtOne.{w} T (Abelian.image (biproduct.desc h)) ∧
      isFinitelyGeneratedByObj T (Abelian.image (biproduct.desc h)) ∧
      ∀ f : T ⟶ X, ∃ g : T ⟶ Abelian.image (biproduct.desc h),
        g ≫ Abelian.image.ι (biproduct.desc h) = f := by
  let φ : (⨁ fun _ : Fin m ↦ T) ⟶ X := biproduct.desc h
  have hfg : isFinitelyGeneratedByObj T (Abelian.image φ) :=
    ⟨m, Abelian.factorThruImage φ, inferInstance⟩
  refine ⟨isFinitelyGeneratedByObj_le_kerExtOne T hTT _ hfg, hfg, fun f ↦ ?_⟩
  obtain ⟨c, rfl⟩ := hgen f
  refine ⟨(∑ j : Fin m, (c j).asHom ≫ biproduct.ι (fun _ : Fin m ↦ T) j) ≫
    Abelian.factorThruImage φ, ?_⟩
  rw [Category.assoc, Abelian.image.fac]; simp [φ, Preadditive.sum_comp]

/-- **Classical $1$-tilting torsion theory**: under enough projectives, if `T` is classical
$1$-tilting and every `X : C` admits a $T$-trace monomorphism from `kerExtOne T`, then
`(kerExtOne T, (singleton T).rightOrthogonal)` is a torsion theory and
`kerExtOne T = isGeneratedByObj T`. -/
theorem torsionTheory_kerExtOne_of_forall_exists_mono [EnoughProjectives C] (T : C)
    [HasProjectiveDimensionLE T 1] (hTT : ∀ e : Ext.{w} T T 1, e = 0)
    (hProj : isProjective C ≤ isCoresolvedOneBy (TauCeti.additiveClosure T))
    (htrace : ∀ X : C, ∃ (W : C) (i : W ⟶ X), Mono i ∧ kerExtOne.{w} T W ∧
      ∀ f : T ⟶ X, ∃ g : T ⟶ W, g ≫ i = f) :
    TorsionTheory (kerExtOne.{w} T) (singleton T).rightOrthogonal ∧
      kerExtOne.{w} T = isGeneratedByObj T := by
  have hLeftLe : (singleton T).rightOrthogonal.leftOrthogonal ≤ kerExtOne.{w} T := fun X hX ↦ by
    obtain ⟨W, i, _, hW, hfac⟩ := htrace X
    have : Epi i := Preadditive.epi_of_cokernel_zero
      (hX (cokernel.π i) (rightOrthogonal_singleton_cokernel_of_trace i hW hfac))
    have : IsIso i := isIso_of_mono_of_epi i
    exact (kerExtOne.{w} T).prop_of_iso (asIso i) hW
  have hKerLeGen := kerExtOne_le_isGeneratedByObj T hTT hProj
  have hGenLe := isGeneratedByObj_le_leftOrthogonal_rightOrthogonal T
  exact ⟨{ leftOrthogonal_eq := le_antisymm hLeftLe (hKerLeGen.trans hGenLe)
           rightOrthogonal_eq := rightOrthogonal_kerExtOne_eq T hTT hProj },
    le_antisymm hKerLeGen (hGenLe.trans hLeftLe)⟩

/-- **Bongartz's universal extension (connecting surjectivity)** onto `Ext¹(T, S.X₁)`. -/
theorem surjective_postcomp_extClass_of_generates {T X : C} {r : ℕ}
    (e : Fin r → Ext.{w} T X 1)
    (hgen : ∀ ξ : Ext.{w} T X 1, ∃ f : Fin r → End T,
      ξ = ∑ j, (Ext.mk₀ (f j).asHom).comp (e j) (zero_add 1))
    {S : ShortComplex C} (hS : S.ShortExact) (h₁ : S.X₁ = X)
    (h₃ : S.X₃ = ⨁ fun _ : Fin r ↦ T)
    (he : ∀ j : Fin r,
      (Ext.mk₀ (biproduct.ι (fun _ : Fin r ↦ T) j ≫ eqToHom h₃.symm)).comp
        (hS.extClass.comp (Ext.mk₀ (eqToHom h₁)) (add_zero 1)) (zero_add 1) = e j) :
    Function.Surjective (fun f : T ⟶ S.X₃ ↦ (Ext.mk₀ f).comp hS.extClass (zero_add 1)) := by
  intro ξ
  obtain ⟨c, hc⟩ := hgen (ξ.comp (Ext.mk₀ (eqToHom h₁)) (add_zero 1))
  refine ⟨∑ j : Fin r,
      (c j).asHom ≫ biproduct.ι (fun _ : Fin r ↦ T) j ≫ eqToHom h₃.symm, ?_⟩
  apply (TauCeti.extAddEquivOfIso (Iso.refl T) (eqToIso h₁) 1).injective
  simp only [TauCeti.extAddEquivOfIso_apply, Iso.refl_inv, Ext.mk₀_id_comp, eqToIso.hom]
  rw [hc, Ext.mk₀_sum, Ext.sum_comp, Ext.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Ext.mk₀_comp_mk₀,
    Ext.comp_assoc (a₁₂ := 0) (Ext.mk₀ (c j).asHom)
      (Ext.mk₀ (biproduct.ι (fun _ : Fin r ↦ T) j ≫ eqToHom h₃.symm)) hS.extClass
      (zero_add 0) (zero_add 1) (zero_add 1),
    Ext.comp_assoc (a₁₂ := 1) _ _ (Ext.mk₀ (eqToHom h₁))
      (zero_add 1) (add_zero 1) (zero_add 1),
    Ext.comp_assoc (a₁₂ := 1) _ hS.extClass (Ext.mk₀ (eqToHom h₁))
      (zero_add 1) (add_zero 1) (zero_add 1),
    he j]

/-- **Bongartz's universal extension (`Ext¹`-vanishing on the middle term)**:
`S.X₂ ∈ kerExtOne T`. -/
theorem kerExtOne_X₂_of_generates {T X : C} (hTT : ∀ η : Ext.{w} T T 1, η = 0) {r : ℕ}
    (e : Fin r → Ext.{w} T X 1)
    (hgen : ∀ ξ : Ext.{w} T X 1, ∃ f : Fin r → End T,
      ξ = ∑ j, (Ext.mk₀ (f j).asHom).comp (e j) (zero_add 1))
    {S : ShortComplex C} (hS : S.ShortExact) (h₁ : S.X₁ = X)
    (h₃ : S.X₃ = ⨁ fun _ : Fin r ↦ T)
    (he : ∀ j : Fin r,
      (Ext.mk₀ (biproduct.ι (fun _ : Fin r ↦ T) j ≫ eqToHom h₃.symm)).comp
        (hS.extClass.comp (Ext.mk₀ (eqToHom h₁)) (add_zero 1)) (zero_add 1) = e j) :
    kerExtOne.{w} T S.X₂ := by
  have hsurj := surjective_postcomp_extClass_of_generates e hgen hS h₁ h₃ he
  intro α
  have hT₃ : kerExtOne.{w} T S.X₃ := h₃ ▸
    (TauCeti.additiveClosure_le_iff.mpr hTT) _ (TauCeti.additiveClosure_biproduct r)
  obtain ⟨x₁, rfl⟩ := Ext.covariant_sequence_exact₂ T hS α (hT₃ _)
  obtain ⟨f, rfl⟩ := hsurj x₁
  rw [Ext.comp_assoc (a₁₂ := 1) (Ext.mk₀ f) hS.extClass (Ext.mk₀ S.f)
    (zero_add 1) (add_zero 1) (zero_add 1), hS.extClass_comp, Ext.comp_zero]

/-- **Existence of Bongartz's universal extension** under `[EnoughProjectives C]`. -/
theorem exists_bongartz_shortExact [EnoughProjectives C] (T X : C) {r : ℕ}
    (e : Fin r → Ext.{w} T X 1) :
    ∃ (E : C) (i : X ⟶ E) (p : E ⟶ ⨁ fun _ : Fin r ↦ T) (hip : i ≫ p = 0)
      (hS : (ShortComplex.mk i p hip).ShortExact),
      ∀ j : Fin r,
        (Ext.mk₀ (biproduct.ι (fun _ : Fin r ↦ T) j)).comp hS.extClass (zero_add 1) = e j := by
  let B := ⨁ fun _ : Fin r ↦ T
  have hS₀ := TauCeti.kernelSequence_shortExact (Projective.π B)
  have : Projective (ShortComplex.kernelSequence (Projective.π B)).X₂ :=
    inferInstanceAs (Projective (Projective.over B))
  obtain ⟨E, i, p, hip, hS, hExt⟩ :=
    hS₀.exists_extClass_eq X ((Ext.biproductAddEquiv (biproduct.isBilimit _) X 1).symm e)
  exact ⟨E, i, p, hip, hS, fun j ↦ hExt ▸
    congrFun ((Ext.biproductAddEquiv (biproduct.isBilimit _) X 1).apply_symm_apply e) j⟩

omit [HasExt.{w} C] in
/-- **Bongartz completion (projective dimension bound)**:
`HasProjectiveDimensionLE (T ⊞ S.X₂) 1`. -/
theorem hasProjectiveDimensionLE_one_biprod_of_bongartz {T X : C} [HasProjectiveDimensionLE T 1]
    [Projective X] {r : ℕ} {S : ShortComplex C} (hS : S.ShortExact) (h₁ : S.X₁ = X)
    (h₃ : S.X₃ = ⨁ fun _ : Fin r ↦ T) : HasProjectiveDimensionLE (T ⊞ S.X₂) 1 := by
  let Ppd : ObjectProperty C := fun Y ↦ HasProjectiveDimensionLT Y 2
  have : Ppd.ContainsZero := ⟨0, isZero_zero C, inferInstance⟩
  have : Ppd.IsClosedUnderIsomorphisms :=
    ⟨fun e hY ↦ @hasProjectiveDimensionLT_of_iso _ _ _ _ _ e 2 hY⟩
  have : Ppd.IsClosedUnderBinaryProducts := isClosedUnderBinaryProducts_of_prop_biprod Ppd
    fun A B hA hB ↦ (ShortComplex.Splitting.ofHasBinaryBiproduct A B).shortExact
      |>.hasProjectiveDimensionLT_X₂ 2 hA hB
  have : Ppd.IsClosedUnderFiniteProducts := IsClosedUnderFiniteProducts.mk'
  have : Ppd.IsStableUnderRetracts :=
    ⟨fun r hY ↦ @Retract.hasProjectiveDimensionLT _ _ _ _ _ r 2 hY⟩
  have hPT : Ppd T := ‹HasProjectiveDimensionLE T 1›
  have hX₁ : HasProjectiveDimensionLE S.X₁ 1 := h₁ ▸ inferInstance
  have hX₃ : HasProjectiveDimensionLE S.X₃ 1 := h₃ ▸
    (TauCeti.additiveClosure_le_iff (Q := Ppd).mpr hPT) _ (TauCeti.additiveClosure_biproduct r)
  have : HasProjectiveDimensionLE S.X₂ 1 := hS.hasProjectiveDimensionLT_X₂ 2 hX₁ hX₃
  infer_instance

/-- **Bongartz completion (self-orthogonality in all positive degrees)** of `T ⊞ S.X₂`. -/
theorem ext_biprod_eq_zero_of_bongartz {T X : C} [HasProjectiveDimensionLE T 1] [Projective X]
    (hTT : ∀ η : Ext.{w} T T 1, η = 0) {r : ℕ}
    (e : Fin r → Ext.{w} T X 1)
    (hgen : ∀ ξ : Ext.{w} T X 1, ∃ f : Fin r → End T,
      ξ = ∑ j, (Ext.mk₀ (f j).asHom).comp (e j) (zero_add 1))
    {S : ShortComplex C} (hS : S.ShortExact) (h₁ : S.X₁ = X)
    (h₃ : S.X₃ = ⨁ fun _ : Fin r ↦ T)
    (he : ∀ j : Fin r,
      (Ext.mk₀ (biproduct.ι (fun _ : Fin r ↦ T) j ≫ eqToHom h₃.symm)).comp
        (hS.extClass.comp (Ext.mk₀ (eqToHom h₁)) (add_zero 1)) (zero_add 1) = e j)
    (k : ℕ) (η : Ext.{w} (T ⊞ S.X₂) (T ⊞ S.X₂) (k + 1)) : η = 0 := by
  have := hasProjectiveDimensionLE_one_biprod_of_bongartz hS h₁ h₃
  obtain _ | k := k
  · have hTE : kerExtOne.{w} T S.X₂ := kerExtOne_X₂_of_generates hTT e hgen hS h₁ h₃ he
    have : Projective S.X₁ := h₁ ▸ inferInstance
    have hAddX₃ : TauCeti.additiveClosure T S.X₃ := h₃ ▸ TauCeti.additiveClosure_biproduct r
    have hET : ∀ α : Ext.{w} S.X₂ T 1, α = 0 := fun α ↦ by
      obtain ⟨β, rfl⟩ :=
        Ext.contravariant_sequence_exact₂ hS T α (Ext.eq_zero_of_projective _)
      rw [ext_eq_zero_of_additiveClosure_left hAddX₃ hTT β, Ext.comp_zero]
    have hEE : ∀ α : Ext.{w} S.X₂ S.X₂ 1, α = 0 := fun α ↦ by
      obtain ⟨β, rfl⟩ :=
        Ext.contravariant_sequence_exact₂ hS S.X₂ α (Ext.eq_zero_of_projective _)
      rw [ext_eq_zero_of_additiveClosure_left hAddX₃ hTE β, Ext.comp_zero]
    have hL (Y : C) (h1 : ∀ α : Ext.{w} T Y 1, α = 0)
        (h2 : ∀ α : Ext.{w} S.X₂ Y 1, α = 0) :
        kerExtOne.{w} (T ⊞ S.X₂) Y := fun α ↦
      Ext.biprodAddEquiv.map_eq_zero_iff.mp (Prod.ext (h1 _) (h2 _))
    exact (kerExtOne.{w} (T ⊞ S.X₂)).prop_biprod (hL T hTT hET) (hL S.X₂ hTE hEE) η
  · exact Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT η 2 (by lia)

/-- **Bongartz completion (coresolution of `add(X)`)** by
`TauCeti.additiveClosure (T ⊞ S.X₂)`. -/
theorem additiveClosure_le_isCoresolvedOneBy_biprod_of_bongartz {T X : C}
    [HasProjectiveDimensionLE T 1] [Projective X]
    (hTT : ∀ η : Ext.{w} T T 1, η = 0) {r : ℕ}
    (e : Fin r → Ext.{w} T X 1)
    (hgen : ∀ ξ : Ext.{w} T X 1, ∃ f : Fin r → End T,
      ξ = ∑ j, (Ext.mk₀ (f j).asHom).comp (e j) (zero_add 1))
    {S : ShortComplex C} (hS : S.ShortExact) (h₁ : S.X₁ = X)
    (h₃ : S.X₃ = ⨁ fun _ : Fin r ↦ T)
    (he : ∀ j : Fin r,
      (Ext.mk₀ (biproduct.ι (fun _ : Fin r ↦ T) j ≫ eqToHom h₃.symm)).comp
        (hS.extClass.comp (Ext.mk₀ (eqToHom h₁)) (add_zero 1)) (zero_add 1) = e j) :
    TauCeti.additiveClosure X ≤ isCoresolvedOneBy (TauCeti.additiveClosure (T ⊞ S.X₂)) := by
  have hT_mem : TauCeti.additiveClosure (T ⊞ S.X₂) T :=
    IsStableUnderRetracts.of_biprod_left _ (TauCeti.additiveClosure_self (T ⊞ S.X₂))
  have hE_mem : TauCeti.additiveClosure (T ⊞ S.X₂) S.X₂ :=
    IsStableUnderRetracts.of_biprod_right _ (TauCeti.additiveClosure_self (T ⊞ S.X₂))
  have hX₃_mem : TauCeti.additiveClosure (T ⊞ S.X₂) S.X₃ :=
    h₃ ▸ (TauCeti.additiveClosure_le_iff.mpr hT_mem) _ (TauCeti.additiveClosure_biproduct r)
  exact additiveClosure_le_isCoresolvedOneBy_additiveClosure
    (ext_biprod_eq_zero_of_bongartz hTT e hgen hS h₁ h₃ he 0)
    ⟨S, hS, ⟨eqToIso h₁.symm⟩, hE_mem, hX₃_mem⟩

/-- When `isProjective C ≤ TauCeti.additiveClosure X`, `T ⊞ S.X₂` coresolves all
projectives. -/
theorem isProjective_le_isCoresolvedOneBy_biprod_of_bongartz {T X : C}
    [HasProjectiveDimensionLE T 1] [Projective X]
    (hTT : ∀ η : Ext.{w} T T 1, η = 0) {r : ℕ}
    (e : Fin r → Ext.{w} T X 1)
    (hgen : ∀ ξ : Ext.{w} T X 1, ∃ f : Fin r → End T,
      ξ = ∑ j, (Ext.mk₀ (f j).asHom).comp (e j) (zero_add 1))
    {S : ShortComplex C} (hS : S.ShortExact) (h₁ : S.X₁ = X)
    (h₃ : S.X₃ = ⨁ fun _ : Fin r ↦ T)
    (he : ∀ j : Fin r,
      (Ext.mk₀ (biproduct.ι (fun _ : Fin r ↦ T) j ≫ eqToHom h₃.symm)).comp
        (hS.extClass.comp (Ext.mk₀ (eqToHom h₁)) (add_zero 1)) (zero_add 1) = e j)
    (hProj : isProjective C ≤ TauCeti.additiveClosure X) :
    isProjective C ≤ isCoresolvedOneBy (TauCeti.additiveClosure (T ⊞ S.X₂)) :=
  hProj.trans (additiveClosure_le_isCoresolvedOneBy_biprod_of_bongartz hTT e hgen hS h₁ h₃ he)

end TiltingTorsionAndBongartz

end CategoryTheory.Abelian
