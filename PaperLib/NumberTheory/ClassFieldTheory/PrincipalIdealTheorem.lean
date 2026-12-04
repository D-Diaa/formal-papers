module

public import PaperLib.NumberTheory.ClassFieldTheory.UnramifiedClosure
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.Field

import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteSubextension
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.HilbertTower
import TauCeti.NumberTheory.NumberField.Global.Ideles.IdealExtension
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.RingTheory.Unramified.AlgEquiv

/-!
# Second Hilbert Class Fields and the Principal Ideal Theorem

This module constructs the embedded second ordinary Hilbert class field `H(H(K))` and second narrow
Hilbert class field `H⁺(H⁺(K))` inside the separable closure `Kˢ` of an algebraic number field `K`,
proves their Galois normality, independence of the chosen separable-closure isomorphism, and
commutator subgroup identifications over `K`, and deduces the Artin–Furtwängler Principal Ideal
Theorem, its narrow counterpart, and explicit capitulation witnesses over `ℚ(√-5)` and `ℚ`.

## Main declarations

* `ClassFieldTheory.secondHilbertClassField`, `secondHilbertClassFieldEquiv`,
  `normal_secondHilbertClassField`, `fixedField_commutator_secondHilbertClassField`,
  `commutator_gal_secondHilbertClassField`: the embedded second Hilbert class field `H(H(K)) ⊆ Kˢ`
  and its Galois and commutator structure over `K`.
* `ClassFieldTheory.secondNarrowHilbertClassField`, `secondNarrowHilbertClassFieldEquiv`,
  `normal_secondNarrowHilbertClassField`, `fixedField_commutator_secondNarrowHilbertClassField`,
  `commutator_gal_secondNarrowHilbertClassField`,
  `classField_maximalAbelianLayer_eq_narrowHilbertClassField`: the embedded second narrow Hilbert
  class field `H⁺(H⁺(K)) ⊆ Kˢ` and its Galois and commutator structure over `K`.
* `ClassFieldTheory.extendedHom_hilbertClassField_eq_one`,
  `extendedHom_eq_one_of_nonempty_algHom_hilbertClassField`,
  `exists_spanSingleton_eq_extendedHom_hilbertClassField`, `isPrincipal_idealMap_hilbertClassField`:
  the Artin–Furtwängler Principal Ideal Theorem in class-group, fractional-ideal, and ideal forms.
* `NumberField.NarrowClassGroup.extendedHom_narrowHilbertClassField_eq_one`,
  `ClassFieldTheory.exists_isTotallyPositive_toPrincipalIdeal_eq_extendedHom`: the Narrow
  Principal Ideal Theorem in narrow-class-group and totally-positive generator forms.
* `ClassFieldTheory.ker_extendedHom_hilbertClassField_eq_top`,
  `natCard_ker_extendedHom_sqrt_neg_five`, `nontrivial_ker_extendedHom_sqrt_neg_five`,
  `subsingleton_ker_extendedHom_rat`, `natCard_ker_extendedHom_rat`: capitulation-kernel
  characterizations and `[Nontrivial]` positive (`ℚ(√-5)`) and negative (`ℚ`) witnesses.
-/

public section
noncomputable section

open FractionalIdeal IntermediateField IsDedekindDomain NumberField
open TauCeti (AbsoluteGaloisGroup)
open TauCeti.ClassFieldTheory
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauCeti.Multiquadratic (candidateGenusFieldBase)
open scoped nonZeroDivisors

namespace ClassFieldTheory

/-! ### Equivariant transport and commutator helpers -/

section TowerHelpers

private theorem isUnramifiedAt_of_ringEquiv {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : R ≃+* R) (ψ : A ≃+* B)
    (hcomm : ∀ r : R, ψ (algebraMap R A (f r)) = algebraMap R B r)
    {q : Ideal B} [q.IsPrime] (hA : Algebra.IsUnramifiedAt R (q.comap (ψ : A →+* B))) :
    Algebra.IsUnramifiedAt R q := by
  let p := q.comap (ψ : A →+* B)
  have hcompl := Ideal.map_primeCompl_comap_of_surjective (ψ : A →+* B) ψ.surjective q
  let eLoc : Localization.AtPrime p ≃+* Localization.AtPrime q :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime p) (Localization.AtPrime q) ψ hcompl
  have hf := RingHom.FormallyUnramified.of_surjective (f := (f : R →+* R)) f.surjective
  have heLoc := RingHom.FormallyUnramified.of_surjective
    (f := (eLoc : Localization.AtPrime p →+* Localization.AtPrime q)) eLoc.surjective
  have hcomp := RingHom.FormallyUnramified.comp
    (RingHom.FormallyUnramified.comp hf (RingHom.formallyUnramified_algebraMap.mpr hA)) heLoc
  have heq : (eLoc : Localization.AtPrime p →+* Localization.AtPrime q).comp
      ((algebraMap R (Localization.AtPrime p)).comp (f : R →+* R)) =
      algebraMap R (Localization.AtPrime q) := by
    ext r; simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom]
    have h1 := IsLocalization.ringEquivOfRingEquiv_eq (S := Localization.AtPrime p)
      (Q := Localization.AtPrime q) hcompl (algebraMap R A (f r))
    rw [IsScalarTower.algebraMap_apply R A (Localization.AtPrime p), h1, hcomm r,
      ← IsScalarTower.algebraMap_apply R B (Localization.AtPrime q)]
  rw [heq] at hcomp; exact RingHom.formallyUnramified_algebraMap.mp hcomp

private theorem isAbelianGalois_of_ringEquiv {R A B : Type*} [Field R] [Field A] [Field B]
    [Algebra R A] [Algebra R B] [IsAbelianGalois R A] (f : R ≃+* R) (ψ : A ≃+* B)
    (hcomm : (algebraMap R B).comp (f : R →+* R) = (ψ : A →+* B).comp (algebraMap R A)) :
    IsAbelianGalois R B := by
  have : IsGalois R B := IsGalois.of_equiv_equiv hcomm
  let tr (g : Gal(B/R)) : Gal(A/R) :=
    AlgEquiv.ofRingEquiv (f := ψ.trans (g.toRingEquiv.trans ψ.symm)) fun r ↦ ψ.injective <| by
      have hr : algebraMap R B (f r) = ψ (algebraMap R A r) := RingHom.congr_fun hcomm r
      simp only [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, RingEquiv.apply_symm_apply,
        ← hr, AlgEquiv.commutes]
  refine { toIsMulCommutative := ⟨⟨fun g₁ g₂ ↦ AlgEquiv.ext fun b ↦ ?_⟩⟩ }
  have hc := DFunLike.congr_fun
    (TauCeti.algEquiv_commute_of_isAbelianGalois (tr g₁) (tr g₂)).eq (ψ.symm b)
  exact ψ.symm.injective (by simpa [tr, AlgEquiv.mul_apply] using hc)

private theorem comap_symm_eq_of_ringEquiv {K : Type} [Field K]
    {E : IntermediateField K (SeparableClosure K)} (F : IntermediateField E (SeparableClosure E))
    (e₁ e₂ : SeparableClosure E ≃+* SeparableClosure K)
    (he₁ : ∀ x : E, e₁ (algebraMap E (SeparableClosure E) x) = E.val x)
    (he₂ : ∀ x : E, e₂ (algebraMap E (SeparableClosure E) x) = E.val x)
    (M₁ M₂ : IntermediateField K (SeparableClosure K)) [Normal K M₁]
    (hM₁ : ∀ y : SeparableClosure K, y ∈ M₁ ↔ e₁.symm y ∈ F)
    (hM₂ : ∀ y : SeparableClosure K, y ∈ M₂ ↔ e₂.symm y ∈ F) : M₂ = M₁ := by
  let σ : Gal(SeparableClosure K/K) :=
    AlgEquiv.ofRingEquiv (f := e₁.symm.trans e₂) fun c ↦ by
      have h1 : e₁.symm (algebraMap K (SeparableClosure K) c) =
          algebraMap E (SeparableClosure E) (algebraMap K E c) :=
        e₁.injective (by rw [RingEquiv.apply_symm_apply, he₁]; rfl)
      simp only [RingEquiv.trans_apply, h1, he₂]; rfl
  ext y; rw [hM₂, show e₂.symm y = e₁.symm (σ.symm y) by simp [σ], ← hM₁]
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · rw [← normal_iff_forall_map_eq'.mp (inferInstance : Normal K M₁) σ]
    exact ⟨σ.symm y, hy, by simp⟩
  · rw [← normal_iff_forall_map_eq'.mp (inferInstance : Normal K M₁) σ.symm]; exact ⟨y, hy, rfl⟩

private theorem fixedField_commutator_eq_restrict {K : Type} [Field K]
    {H₁ H₂ : IntermediateField K (SeparableClosure K)}
    [IsAbelianGalois K H₁] [FiniteDimensional K H₂] [IsGalois K H₂] (h12 : H₁ ≤ H₂)
    (hmax : ∀ M ≤ H₂, FiniteDimensional K M → IsAbelianGalois K M → M ≤ H₁) :
    fixedField (commutator Gal(H₂/K)) = IntermediateField.restrict h12 := by
  set F := fixedField (commutator Gal(H₂/K))
  let R := IntermediateField.restrict h12
  have : IsGalois K F := ⟨⟩
  have : IsAbelianGalois K F := by
    refine { toIsMulCommutative := ⟨⟨fun a b ↦ ?_⟩⟩ }
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective H₂ a
    obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective H₂ b
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement, ← MonoidHom.mem_ker,
      IntermediateField.restrictNormalHom_ker, IntermediateField.fixingSubgroup_fixedField]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top σ) (Subgroup.mem_top τ)
  apply IntermediateField.lift_injective H₂; rw [IntermediateField.lift_restrict]
  apply le_antisymm
  · have : IsAbelianGalois K ↥(IntermediateField.lift F) :=
      IsAbelianGalois.of_algHom (IntermediateField.liftAlgEquiv F).symm.toAlgHom
    have : FiniteDimensional K ↥(IntermediateField.lift F) :=
      Module.Finite.equiv (IntermediateField.liftAlgEquiv F).toLinearEquiv
    exact hmax (IntermediateField.lift F) (IntermediateField.lift_le F) inferInstance inferInstance
  · let eR : ↥R ≃ₐ[K] H₁ := (IntermediateField.liftAlgEquiv R).trans
      (IntermediateField.equivOfEq (IntermediateField.lift_restrict h12))
    have : Normal K ↥R := Normal.of_algEquiv eR.symm
    have : IsAbelianGalois K ↥R := IsAbelianGalois.of_algHom eR.toAlgHom
    rw [← IntermediateField.lift_restrict h12, IntermediateField.lift_le_lift_iff,
      le_fixedField_iff_le_fixingSubgroup, ← IntermediateField.restrictNormalHom_ker]
    exact Subgroup.commutator_le.mpr fun σ _ τ _ ↦ by
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact (TauCeti.algEquiv_commute_of_isAbelianGalois (K := K) (L := ↥R) _ _).eq

private theorem isUnramifiedAt_pullback_algEquiv {E A B : Type*} [Field E] [Field A] [Field B]
    [Algebra E A] [Algebra E B] (e : A ≃ₐ[E] B)
    (hA : ∀ w : HeightOneSpectrum (𝓞 A), Algebra.IsUnramifiedAt (𝓞 E) w.asIdeal)
    (w : HeightOneSpectrum (𝓞 B)) : Algebra.IsUnramifiedAt (𝓞 E) w.asIdeal := by
  let ψ := NumberField.RingOfIntegers.mapAlgEquiv e
  let q := w.asIdeal.comap (ψ : 𝓞 A →+* 𝓞 B)
  have hq : q ≠ ⊥ := (Ideal.comap_mapRingEquiv_eq_bot_iff w.asIdeal e.toRingEquiv).not.mpr w.ne_bot
  exact (ψ.isUnramifiedAt_iff_of_eq_comap (p := q) rfl).mp (hA ⟨q, inferInstance, hq⟩)

private theorem isUnramifiedAt_numberField_tower {K E F : Type*} [Field K] [Field E] [Field F]
    [Algebra K E] [Algebra E F] [Algebra K F] [IsScalarTower K E F]
    (h1 : ∀ p : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 K) p.asIdeal)
    (h2 : ∀ w : HeightOneSpectrum (𝓞 F), Algebra.IsUnramifiedAt (𝓞 E) w.asIdeal)
    (w : HeightOneSpectrum (𝓞 F)) : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := by
  let p := Ideal.comap (algebraMap (𝓞 E) (𝓞 F)) w.asIdeal
  have : w.asIdeal.LiesOver p := ⟨rfl⟩
  have : Algebra.IsUnramifiedAt (𝓞 K) p := h1 (w.under (𝓞 E))
  have : Algebra.IsUnramifiedAt (𝓞 E) w.asIdeal := h2 w
  exact Algebra.IsUnramifiedAt.comp p w.asIdeal

end TowerHelpers

section Tower

variable (K : Type) [Field K] [NumberField K]

/-- Canonical `E`-algebra structure on `SeparableClosure E` for `E : IntermediateField K Kˢ`. -/
local instance instAlgebraSubfieldSepClosure (E : IntermediateField K (SeparableClosure K)) :
    Algebra E (SeparableClosure E) :=
  (separableClosure E (AlgebraicClosure E)).toSubalgebra.algebra

/-- Canonical `E`-algebra structure on intermediate fields of `SeparableClosure E / E`. -/
local instance instAlgebraStepSubfield (E : IntermediateField K (SeparableClosure K))
    (F : IntermediateField E (SeparableClosure E)) : Algebra E F := F.toSubalgebra.algebra

/-- Canonical `E`-module structure on intermediate fields of `SeparableClosure E / E`. -/
local instance instModuleStepSubfield (E : IntermediateField K (SeparableClosure K))
    (F : IntermediateField E (SeparableClosure E)) : Module E F := Algebra.toModule

private def embedSecondStep (E : IntermediateField K (SeparableClosure K))
    (F : IntermediateField E (SeparableClosure E)) : IntermediateField K (SeparableClosure K) :=
  let e := TauCeti.separableClosureRingEquiv K E E.val
  (F.toSubfield.comap e.symm.toRingHom).toIntermediateField fun x ↦ by
    rw [Subfield.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      TauCeti.separableClosureRingEquiv_symm_algebraMap_base]
    exact F.algebraMap_mem (algebraMap K E x)

omit [NumberField K] in
private theorem le_embedSecondStep (E : IntermediateField K (SeparableClosure K))
    (F : IntermediateField E (SeparableClosure E)) : E ≤ embedSecondStep K E F := fun x hx ↦ by
  change (TauCeti.separableClosureRingEquiv K E E.val).symm x ∈ F
  rw [show x = E.val ⟨x, hx⟩ from rfl, TauCeti.separableClosureRingEquiv_symm_apply_eq_algebraMap]
  exact F.algebraMap_mem ⟨x, hx⟩

private def embedSecondStepEquiv (E : IntermediateField K (SeparableClosure K))
    (F : IntermediateField E (SeparableClosure E)) (M : IntermediateField K (SeparableClosure K))
    [Algebra E M] (hEM : ∀ x : E, (algebraMap E M x : SeparableClosure K) = x.1)
    (hmem : ∀ y : SeparableClosure K,
      y ∈ M ↔ (TauCeti.separableClosureRingEquiv K E E.val).symm y ∈ F) : F ≃ₐ[E] M where
  toFun x := ⟨TauCeti.separableClosureRingEquiv K E E.val x,
    (hmem _).mpr (by rw [RingEquiv.symm_apply_apply]; exact x.2)⟩
  invFun y := ⟨(TauCeti.separableClosureRingEquiv K E E.val).symm y, (hmem y).mp y.2⟩
  left_inv x := Subtype.ext (RingEquiv.symm_apply_apply _ x.1)
  right_inv y := Subtype.ext (RingEquiv.apply_symm_apply _ y.1)
  map_mul' x y := Subtype.ext (map_mul _ _ _)
  map_add' x y := Subtype.ext (map_add _ _ _)
  commutes' c := Subtype.ext <| by
    change TauCeti.separableClosureRingEquiv K E E.val (algebraMap E (SeparableClosure E) c) =
      (algebraMap E M c : SeparableClosure K)
    rw [TauCeti.separableClosureRingEquiv_algebraMap, hEM c]; rfl

private theorem normal_of_forall_conj_unramified
    (H₁ H₂ : IntermediateField K (SeparableClosure K))
    [Normal K H₁] [FiniteDimensional K H₂]
    [Algebra H₁ H₂] [IsScalarTower H₁ H₂ (SeparableClosure K)]
    [IsAbelianGalois H₁ H₂] (h12 : H₁ ≤ H₂)
    (hur2 : ∀ w : HeightOneSpectrum (𝓞 H₂), Algebra.IsUnramifiedAt (𝓞 H₁) w.asIdeal)
    (hmax : ∀ (M : IntermediateField K (SeparableClosure K)) [Algebra H₁ M]
      [FiniteDimensional H₁ M] [NumberField M] [IsAbelianGalois H₁ M],
      (∀ x : H₁, (algebraMap H₁ M x : SeparableClosure K) = x.1) →
      (IsUnramifiedAtInfinitePlaces H₁ H₂ → IsUnramifiedAtInfinitePlaces H₁ M) →
      (∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 H₁) w.asIdeal) → M ≤ H₂) :
    Normal K H₂ := by
  refine normal_iff_forall_map_le'.mpr fun σ y hy ↦ ?_
  let σ' : SeparableClosure K →ₐ[K] SeparableClosure K := σ
  set M := H₂.map σ'
  have hH₁M : H₁ ≤ M := by
    rw [← normal_iff_forall_map_eq'.mp (inferInstance : Normal K H₁) σ]
    exact IntermediateField.map_mono σ' h12
  let _ : Algebra H₁ M := (IntermediateField.inclusion hH₁M).toRingHom.toAlgebra
  have : IsScalarTower K H₁ M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional H₁ M := Module.Finite.of_restrictScalars_finite K H₁ M
  have : NumberField M := .of_module_finite K M
  let σ₁ : H₁ ≃ₐ[K] H₁ := AlgEquiv.restrictNormalHom H₁ σ
  let ψ : H₂ ≃+* M := (IntermediateField.equivMap H₂ σ').toRingEquiv
  have hcomm_pt (x : H₁) : algebraMap H₁ M (σ₁ x) = ψ (algebraMap H₁ H₂ x) := by
    apply Subtype.ext
    have hx2 : ((algebraMap H₁ H₂ x : H₂) : SeparableClosure K) = x.1 := by
      rw [← IntermediateField.algebraMap_apply, ← IsScalarTower.algebraMap_apply]; rfl
    change (σ₁ x : SeparableClosure K) = σ ((algebraMap H₁ H₂ x : H₂) : SeparableClosure K)
    rw [hx2]; exact AlgEquiv.restrictNormal_commutes σ H₁ x
  have hcomm : (algebraMap H₁ M).comp (σ₁.toRingEquiv : H₁ →+* H₁) =
      (ψ : H₂ →+* M).comp (algebraMap H₁ H₂) := RingHom.ext hcomm_pt
  let fO : 𝓞 H₁ ≃+* 𝓞 H₁ := RingOfIntegers.mapRingEquiv σ₁.toRingEquiv
  let ψO : 𝓞 H₂ ≃+* 𝓞 M := RingOfIntegers.mapRingEquiv ψ
  have hcommO (r : 𝓞 H₁) :
      ψO (algebraMap (𝓞 H₁) (𝓞 H₂) (fO.symm r)) = algebraMap (𝓞 H₁) (𝓞 M) r := by
    apply RingOfIntegers.ext
    have hr := hcomm_pt (σ₁.symm r.1); rw [AlgEquiv.apply_symm_apply] at hr; exact hr.symm
  have hMfin (w : HeightOneSpectrum (𝓞 M)) : Algebra.IsUnramifiedAt (𝓞 H₁) w.asIdeal := by
    let q := w.asIdeal.comap (ψO : 𝓞 H₂ →+* 𝓞 M)
    have hq_ne : q ≠ ⊥ := (Ideal.comap_mapRingEquiv_eq_bot_iff w.asIdeal ψ).not.mpr w.ne_bot
    exact isUnramifiedAt_of_ringEquiv fO.symm ψO hcommO (hur2 ⟨q, inferInstance, hq_ne⟩)
  have : IsAbelianGalois H₁ M := isAbelianGalois_of_ringEquiv σ₁.toRingEquiv ψ hcomm
  exact hmax M (fun _ ↦ rfl)
    (fun hinf ↦ NumberField.isUnramifiedAtInfinitePlaces_of_ringEquiv (h := hinf) σ₁.toRingEquiv
      ψ hcomm)
    hMfin hy

private theorem ideleClassExtension_mem_norm_of_commutator
    {E H₂ : IntermediateField K (SeparableClosure K)}
    [NumberField E] [FiniteDimensional K H₂] [NumberField H₂] [IsGalois K H₂]
    [Algebra E H₂] [IsScalarTower E H₂ (SeparableClosure K)]
    {F : IntermediateField E (SeparableClosure E)} [NumberField F] [Algebra E F]
    (eF : F ≃ₐ[E] H₂) (hE_le : E ≤ H₂)
    (hmaxLayer : ∀ (V : OpenNormalSubgroup (AbsoluteGaloisGroup K)), classField K V = H₂ →
      fixedField ((NormalLayer.ofOpenNormal V).subgroupLayer
        (commutator (NormalLayer.ofOpenNormal V).Gal)).ground.toSubgroup = E)
    (c : IdeleClassGroup (𝓞 K) K) :
    ideleClassExtension K E c ∈
      (ideleClassNormMap E F : IdeleClassGroup (𝓞 F) F →* IdeleClassGroup (𝓞 E) E).range := by
  let V := TauCeti.fixingOpenNormalSubgroup K H₂
  have hclass : classField K V = H₂ := by
    simpa only [fieldRange_val] using classField_fixingOpenNormalSubgroup H₂.val
  let _ : Algebra E (classField K V) :=
    (IntermediateField.inclusion (hclass.symm ▸ hE_le)).toAlgebra
  have : IsScalarTower E (classField K V) (SeparableClosure K) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let eV : H₂ ≃ₐ[E] classField K V :=
    { (IntermediateField.equivOfEq hclass.symm).toRingEquiv with
      commutes' x := Subtype.ext <| by
        change (algebraMap E H₂ x : SeparableClosure K) = x.1
        rw [← IntermediateField.algebraMap_apply, ← IsScalarTower.algebraMap_apply]; rfl }
  have hmem := ideleClassExtension_mem_range_ideleClassNormMap_commutator_ofOpenNormal V
    (hmaxLayer V hclass) (fixedField_top_ofOpenNormal_eq_classField V) c
  rwa [← range_ideleClassNormMap_eq_of_algEquiv eV,
    ← range_ideleClassNormMap_eq_of_algEquiv eF] at hmem

/-! ### The second Hilbert class field -/

/-- **The second Hilbert class field** `H₂(K)` of `K`: `H(H(K))` embedded in `SeparableClosure K`
via `TauCeti.separableClosureRingEquiv K (hilbertClassField K) (hilbertClassField K).val`. -/
def secondHilbertClassField : IntermediateField K (SeparableClosure K) :=
  embedSecondStep K (hilbertClassField K) (hilbertClassField (hilbertClassField K))

/-- Defining presentation of `secondHilbertClassField` via `TauCeti.separableClosureRingEquiv`. -/
theorem secondHilbertClassField_def :
    secondHilbertClassField K =
      ((hilbertClassField (hilbertClassField K)).toSubfield.comap
        (TauCeti.separableClosureRingEquiv K (hilbertClassField K)
          (hilbertClassField K).val).symm.toRingHom).toIntermediateField fun x ↦ by
        rw [Subfield.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          TauCeti.separableClosureRingEquiv_symm_algebraMap_base]
        exact (hilbertClassField (hilbertClassField K)).algebraMap_mem
          (algebraMap K (hilbertClassField K) x) := (rfl)

/-- Membership characterization of `secondHilbertClassField K` inside `SeparableClosure K`. -/
@[simp, grind =]
theorem mem_secondHilbertClassField_iff (x : SeparableClosure K) :
    x ∈ secondHilbertClassField K ↔
      (TauCeti.separableClosureRingEquiv K (hilbertClassField K)
        (hilbertClassField K).val).symm x ∈ hilbertClassField (hilbertClassField K) := Iff.rfl

/-- `hilbertClassField K` lies inside `secondHilbertClassField K`. -/
theorem hilbertClassField_le_secondHilbertClassField :
    hilbertClassField K ≤ secondHilbertClassField K :=
  le_embedSecondStep K (hilbertClassField K) (hilbertClassField (hilbertClassField K))

/-- Canonical `H(K)`-algebra structure on `secondHilbertClassField K`. -/
instance algebraSecondHilbertClassField :
    Algebra (hilbertClassField K) (secondHilbertClassField K) :=
  (IntermediateField.inclusion (hilbertClassField_le_secondHilbertClassField K)).toAlgebra

/-- `K → H(K) → H₂(K)` is a scalar tower. -/
instance isScalarTower_secondHilbertClassField :
    IsScalarTower K (hilbertClassField K) (secondHilbertClassField K) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- `H(K) → H₂(K) → Kˢ` is a scalar tower. -/
instance isScalarTower_secondHilbertClassField_sepClosure :
    IsScalarTower (hilbertClassField K) (secondHilbertClassField K) (SeparableClosure K) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- Canonical `H(K)`-algebra isomorphism `H(H(K)) ≃ₐ[H(K)] secondHilbertClassField K`. -/
def secondHilbertClassFieldEquiv :
    hilbertClassField (hilbertClassField K) ≃ₐ[hilbertClassField K] secondHilbertClassField K :=
  embedSecondStepEquiv K (hilbertClassField K) (hilbertClassField (hilbertClassField K))
    (secondHilbertClassField K) (fun _ ↦ rfl) (mem_secondHilbertClassField_iff K)

/-- Defining presentation of `secondHilbertClassFieldEquiv` on elements. -/
theorem secondHilbertClassFieldEquiv_def (x : hilbertClassField (hilbertClassField K)) :
    secondHilbertClassFieldEquiv K x =
      ⟨TauCeti.separableClosureRingEquiv K (hilbertClassField K) (hilbertClassField K).val x,
        (mem_secondHilbertClassField_iff K _).mpr
          (by rw [RingEquiv.symm_apply_apply]; exact x.2)⟩ := (rfl)

/-- Coercion of `secondHilbertClassFieldEquiv K x` to `SeparableClosure K`. -/
@[simp, grind =]
theorem coe_secondHilbertClassFieldEquiv_apply (x : hilbertClassField (hilbertClassField K)) :
    (secondHilbertClassFieldEquiv K x : SeparableClosure K) =
      TauCeti.separableClosureRingEquiv K (hilbertClassField K) (hilbertClassField K).val x := (rfl)

/-- Coercion of `(secondHilbertClassFieldEquiv K).symm y` to
`SeparableClosure (hilbertClassField K)`. -/
@[simp, grind =]
theorem coe_secondHilbertClassFieldEquiv_symm_apply (y : secondHilbertClassField K) :
    ((secondHilbertClassFieldEquiv K).symm y : SeparableClosure (hilbertClassField K)) =
      (TauCeti.separableClosureRingEquiv K (hilbertClassField K)
        (hilbertClassField K).val).symm y := (rfl)

/-- `secondHilbertClassField K` is finite-dimensional over `hilbertClassField K`. -/
instance finiteDimensional_secondHilbertClassField_over_hilbert :
    FiniteDimensional (hilbertClassField K) (secondHilbertClassField K) :=
  Module.Finite.equiv (secondHilbertClassFieldEquiv K).toLinearEquiv

/-- `secondHilbertClassField K` is finite-dimensional over `K`. -/
instance finiteDimensional_secondHilbertClassField :
    FiniteDimensional K (secondHilbertClassField K) :=
  Module.Finite.trans (hilbertClassField K) (secondHilbertClassField K)

/-- `secondHilbertClassField K` is an algebraic number field. -/
instance numberField_secondHilbertClassField : NumberField (secondHilbertClassField K) :=
  .of_module_finite K (secondHilbertClassField K)

/-- `secondHilbertClassField K` is an abelian Galois extension of `hilbertClassField K`. -/
instance isAbelianGalois_secondHilbertClassField_over_hilbert :
    IsAbelianGalois (hilbertClassField K) (secondHilbertClassField K) :=
  IsAbelianGalois.of_algHom (secondHilbertClassFieldEquiv K).symm.toAlgHom

/-- Every finite prime of `secondHilbertClassField K` is unramified over `hilbertClassField K`. -/
theorem isUnramifiedAt_secondHilbertClassField_over_hilbert
    (w : HeightOneSpectrum (𝓞 (secondHilbertClassField K))) :
    Algebra.IsUnramifiedAt (𝓞 (hilbertClassField K)) w.asIdeal :=
  isUnramifiedAt_pullback_algEquiv (secondHilbertClassFieldEquiv K)
    (isUnramifiedAt_hilbertClassField (hilbertClassField K)) w

/-- **Every finite prime of `secondHilbertClassField K` is unramified over `𝓞 K`.** -/
theorem isUnramifiedAt_secondHilbertClassField
    (w : HeightOneSpectrum (𝓞 (secondHilbertClassField K))) :
    Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
  isUnramifiedAt_numberField_tower (isUnramifiedAt_hilbertClassField K)
    (isUnramifiedAt_secondHilbertClassField_over_hilbert K) w

/-- `secondHilbertClassField K` is unramified at all infinite places over `hilbertClassField K`. -/
instance isUnramifiedAtInfinitePlaces_secondHilbertClassField_over_hilbert :
    IsUnramifiedAtInfinitePlaces (hilbertClassField K) (secondHilbertClassField K) :=
  NumberField.isUnramifiedAtInfinitePlaces_of_algEquiv (secondHilbertClassFieldEquiv K)

/-- **`secondHilbertClassField K` is unramified at all infinite places over `K`.** -/
instance isUnramifiedAtInfinitePlaces_secondHilbertClassField :
    IsUnramifiedAtInfinitePlaces K (secondHilbertClassField K) :=
  IsUnramifiedAtInfinitePlaces.trans K (hilbertClassField K) (secondHilbertClassField K)

/-- **The second Hilbert class field `H₂(K)` is normal over `K`.** -/
instance normal_secondHilbertClassField : Normal K (secondHilbertClassField K) :=
  normal_of_forall_conj_unramified K (hilbertClassField K) (secondHilbertClassField K)
    (hilbertClassField_le_secondHilbertClassField K)
    (isUnramifiedAt_secondHilbertClassField_over_hilbert K)
    fun M [Algebra (hilbertClassField K) M] [FiniteDimensional (hilbertClassField K) M]
      [NumberField M] [IsAbelianGalois (hilbertClassField K) M] hval hMinf hMfin y hy ↦
      (mem_secondHilbertClassField_iff K y).mpr
        ((fieldRange_le_hilbertClassField_iff
          ((hilbertClassField K).val.liftToSeparableClosure M.val hval)).mpr
          ⟨hMfin, hMinf inferInstance⟩
          ⟨⟨y, hy⟩, AlgHom.liftToSeparableClosure_apply _ M.val hval ⟨y, hy⟩⟩)

/-- **The second Hilbert class field `H₂(K)` is Galois over `K`.** -/
instance isGalois_secondHilbertClassField : IsGalois K (secondHilbertClassField K) := ⟨⟩

/-- **Independence of the chosen separable-closure isomorphism** for `secondHilbertClassField K`. -/
theorem secondHilbertClassField_eq_of_ringEquiv
    (e : SeparableClosure (hilbertClassField K) ≃+* SeparableClosure K)
    (he : ∀ x : hilbertClassField K,
      e (algebraMap (hilbertClassField K) (SeparableClosure (hilbertClassField K)) x) =
        (hilbertClassField K).val x) (M : IntermediateField K (SeparableClosure K))
    (hM : ∀ y : SeparableClosure K,
      y ∈ M ↔ e.symm y ∈ hilbertClassField (hilbertClassField K)) :
    M = secondHilbertClassField K :=
  comap_symm_eq_of_ringEquiv (hilbertClassField (hilbertClassField K))
    (TauCeti.separableClosureRingEquiv K (hilbertClassField K) (hilbertClassField K).val) e
    (TauCeti.separableClosureRingEquiv_algebraMap K (hilbertClassField K) (hilbertClassField K).val)
    he (secondHilbertClassField K) M (mem_secondHilbertClassField_iff K) hM

/-- **Maximal abelian subextension of `H₂(K)/K`**: the fixed field of `[Gal(H₂/K), Gal(H₂/K)]` is
`H(K)`. -/
theorem fixedField_commutator_secondHilbertClassField :
    fixedField (commutator Gal(secondHilbertClassField K/K)) =
      IntermediateField.restrict (hilbertClassField_le_secondHilbertClassField K) :=
  fixedField_commutator_eq_restrict (hilbertClassField_le_secondHilbertClassField K)
    fun M hM hfin hab ↦ by
      let _ := hfin; let _ := hab; have : NumberField M := .of_module_finite K M
      let _ : Algebra M (secondHilbertClassField K) := (IntermediateField.inclusion hM).toAlgebra
      have : IsScalarTower K M (secondHilbertClassField K) :=
        IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      have : Algebra.IsAlgebraic M (secondHilbertClassField K) :=
        Algebra.IsAlgebraic.tower_top (K := K) M
      simpa only [fieldRange_val] using (fieldRange_le_hilbertClassField_iff M.val).mpr
        ⟨fun w ↦ TauCeti.RamificationInertia.isUnramifiedAt_of_isUnramifiedIn
          (S := 𝓞 (secondHilbertClassField K))
          (I := (w.under (𝓞 K)).asIdeal)
          (fun Q _ _ ↦ isUnramifiedAt_secondHilbertClassField K
            ⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot (w.under (𝓞 K)).ne_bot Q⟩)
          w.asIdeal,
          IsUnramifiedAtInfinitePlaces.bot K M (secondHilbertClassField K)⟩

/-- **Commutator subgroup of `Gal(H₂(K)/K)`**: `[Gal(H₂(K)/K), Gal(H₂(K)/K)] = Gal(H₂(K)/H(K))`. -/
theorem commutator_gal_secondHilbertClassField :
    commutator Gal(secondHilbertClassField K/K) =
      (IntermediateField.restrict
        (hilbertClassField_le_secondHilbertClassField K)).fixingSubgroup := by
  rw [← fixedField_commutator_secondHilbertClassField K,
    IntermediateField.fixingSubgroup_fixedField]

/-! ### The second narrow Hilbert class field -/

/-- **The second narrow Hilbert class field** `H₂⁺(K)` of `K`: `H⁺(H⁺(K))` embedded in `Kˢ`. -/
def secondNarrowHilbertClassField : IntermediateField K (SeparableClosure K) :=
  embedSecondStep K (narrowHilbertClassField K)
    (narrowHilbertClassField (narrowHilbertClassField K))

/-- Defining presentation of `secondNarrowHilbertClassField` via `separableClosureRingEquiv`. -/
theorem secondNarrowHilbertClassField_def :
    secondNarrowHilbertClassField K =
      ((narrowHilbertClassField (narrowHilbertClassField K)).toSubfield.comap
        (TauCeti.separableClosureRingEquiv K (narrowHilbertClassField K)
          (narrowHilbertClassField K).val).symm.toRingHom).toIntermediateField fun x ↦ by
        rw [Subfield.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          TauCeti.separableClosureRingEquiv_symm_algebraMap_base]
        exact (narrowHilbertClassField (narrowHilbertClassField K)).algebraMap_mem
          (algebraMap K (narrowHilbertClassField K) x) := (rfl)

/-- Membership characterization of `secondNarrowHilbertClassField K` inside
`SeparableClosure K`. -/
@[simp, grind =]
theorem mem_secondNarrowHilbertClassField_iff (x : SeparableClosure K) :
    x ∈ secondNarrowHilbertClassField K ↔
      (TauCeti.separableClosureRingEquiv K (narrowHilbertClassField K)
        (narrowHilbertClassField K).val).symm x ∈
          narrowHilbertClassField (narrowHilbertClassField K) := Iff.rfl

/-- `narrowHilbertClassField K` lies inside `secondNarrowHilbertClassField K`. -/
theorem narrowHilbertClassField_le_secondNarrowHilbertClassField :
    narrowHilbertClassField K ≤ secondNarrowHilbertClassField K :=
  le_embedSecondStep K (narrowHilbertClassField K)
    (narrowHilbertClassField (narrowHilbertClassField K))

/-- Canonical `H⁺(K)`-algebra structure on `secondNarrowHilbertClassField K`. -/
instance algebraSecondNarrowHilbertClassField :
    Algebra (narrowHilbertClassField K) (secondNarrowHilbertClassField K) :=
  (IntermediateField.inclusion
    (narrowHilbertClassField_le_secondNarrowHilbertClassField K)).toAlgebra

/-- `K → H⁺(K) → H₂⁺(K)` is a scalar tower. -/
instance isScalarTower_secondNarrowHilbertClassField :
    IsScalarTower K (narrowHilbertClassField K) (secondNarrowHilbertClassField K) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- `H⁺(K) → H₂⁺(K) → Kˢ` is a scalar tower. -/
instance isScalarTower_secondNarrowHilbertClassField_sepClosure :
    IsScalarTower (narrowHilbertClassField K) (secondNarrowHilbertClassField K)
      (SeparableClosure K) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- Canonical `H⁺(K)`-algebra isomorphism `H⁺(H⁺(K)) ≃ₐ[H⁺(K)] secondNarrowHilbertClassField K`. -/
def secondNarrowHilbertClassFieldEquiv :
    narrowHilbertClassField (narrowHilbertClassField K) ≃ₐ[narrowHilbertClassField K]
      secondNarrowHilbertClassField K :=
  embedSecondStepEquiv K (narrowHilbertClassField K)
    (narrowHilbertClassField (narrowHilbertClassField K)) (secondNarrowHilbertClassField K)
    (fun _ ↦ rfl) (mem_secondNarrowHilbertClassField_iff K)

/-- Defining presentation of `secondNarrowHilbertClassFieldEquiv` on elements. -/
theorem secondNarrowHilbertClassFieldEquiv_def
    (x : narrowHilbertClassField (narrowHilbertClassField K)) :
    secondNarrowHilbertClassFieldEquiv K x =
      ⟨TauCeti.separableClosureRingEquiv K (narrowHilbertClassField K)
          (narrowHilbertClassField K).val x,
        (mem_secondNarrowHilbertClassField_iff K _).mpr
          (by rw [RingEquiv.symm_apply_apply]; exact x.2)⟩ := (rfl)

/-- Coercion of `secondNarrowHilbertClassFieldEquiv K x` to `SeparableClosure K`. -/
@[simp, grind =]
theorem coe_secondNarrowHilbertClassFieldEquiv_apply
    (x : narrowHilbertClassField (narrowHilbertClassField K)) :
    (secondNarrowHilbertClassFieldEquiv K x : SeparableClosure K) =
      TauCeti.separableClosureRingEquiv K (narrowHilbertClassField K)
        (narrowHilbertClassField K).val x := (rfl)

/-- Coercion of `(secondNarrowHilbertClassFieldEquiv K).symm y` to
`SeparableClosure (narrowHilbertClassField K)`. -/
@[simp, grind =]
theorem coe_secondNarrowHilbertClassFieldEquiv_symm_apply (y : secondNarrowHilbertClassField K) :
    ((secondNarrowHilbertClassFieldEquiv K).symm y :
        SeparableClosure (narrowHilbertClassField K)) =
      (TauCeti.separableClosureRingEquiv K (narrowHilbertClassField K)
        (narrowHilbertClassField K).val).symm y := (rfl)

/-- `secondNarrowHilbertClassField K` is finite-dimensional over `narrowHilbertClassField K`. -/
instance finiteDimensional_secondNarrowHilbertClassField_over_narrow :
    FiniteDimensional (narrowHilbertClassField K) (secondNarrowHilbertClassField K) :=
  Module.Finite.equiv (secondNarrowHilbertClassFieldEquiv K).toLinearEquiv

/-- `secondNarrowHilbertClassField K` is finite-dimensional over `K`. -/
instance finiteDimensional_secondNarrowHilbertClassField :
    FiniteDimensional K (secondNarrowHilbertClassField K) :=
  Module.Finite.trans (narrowHilbertClassField K) (secondNarrowHilbertClassField K)

/-- `secondNarrowHilbertClassField K` is an algebraic number field. -/
instance numberField_secondNarrowHilbertClassField :
    NumberField (secondNarrowHilbertClassField K) :=
  .of_module_finite K (secondNarrowHilbertClassField K)

/-- `secondNarrowHilbertClassField K` is abelian Galois over `narrowHilbertClassField K`. -/
instance isAbelianGalois_secondNarrowHilbertClassField_over_narrow :
    IsAbelianGalois (narrowHilbertClassField K) (secondNarrowHilbertClassField K) :=
  IsAbelianGalois.of_algHom (secondNarrowHilbertClassFieldEquiv K).symm.toAlgHom

/-- Every finite prime of `secondNarrowHilbertClassField K` is unramified over `H⁺(K)`. -/
theorem isUnramifiedAt_secondNarrowHilbertClassField_over_narrow
    (w : HeightOneSpectrum (𝓞 (secondNarrowHilbertClassField K))) :
    Algebra.IsUnramifiedAt (𝓞 (narrowHilbertClassField K)) w.asIdeal :=
  isUnramifiedAt_pullback_algEquiv (secondNarrowHilbertClassFieldEquiv K)
    (isUnramifiedAt_narrowHilbertClassField (narrowHilbertClassField K)) w

/-- **Every finite prime of `secondNarrowHilbertClassField K` is unramified over `𝓞 K`.** -/
theorem isUnramifiedAt_secondNarrowHilbertClassField
    (w : HeightOneSpectrum (𝓞 (secondNarrowHilbertClassField K))) :
    Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
  isUnramifiedAt_numberField_tower (isUnramifiedAt_narrowHilbertClassField K)
    (isUnramifiedAt_secondNarrowHilbertClassField_over_narrow K) w

/-- **The second narrow Hilbert class field `H₂⁺(K)` is normal over `K`.** -/
instance normal_secondNarrowHilbertClassField : Normal K (secondNarrowHilbertClassField K) :=
  normal_of_forall_conj_unramified K (narrowHilbertClassField K) (secondNarrowHilbertClassField K)
    (narrowHilbertClassField_le_secondNarrowHilbertClassField K)
    (isUnramifiedAt_secondNarrowHilbertClassField_over_narrow K)
    fun M [Algebra (narrowHilbertClassField K) M] [FiniteDimensional (narrowHilbertClassField K) M]
      [NumberField M] [IsAbelianGalois (narrowHilbertClassField K) M] hval _ hMfin y hy ↦
      (mem_secondNarrowHilbertClassField_iff K y).mpr
        ((fieldRange_le_narrowHilbertClassField_iff
          ((narrowHilbertClassField K).val.liftToSeparableClosure M.val hval)).mpr
          hMfin ⟨⟨y, hy⟩, AlgHom.liftToSeparableClosure_apply _ M.val hval ⟨y, hy⟩⟩)

/-- **The second narrow Hilbert class field `H₂⁺(K)` is Galois over `K`.** -/
instance isGalois_secondNarrowHilbertClassField : IsGalois K (secondNarrowHilbertClassField K) := ⟨⟩

/-- Because `secondNarrowHilbertClassField K` is normal over `K`, its normal closure over `K` in
`SeparableClosure K` equals `secondNarrowHilbertClassField K` itself. -/
@[simp, grind =]
theorem normalClosure_secondNarrowHilbertClassField :
    normalClosure K (secondNarrowHilbertClassField K) (SeparableClosure K) =
      secondNarrowHilbertClassField K := by
  simpa only [fieldRange_val] using
    IntermediateField.normalClosure_eq_fieldRange (secondNarrowHilbertClassField K).val

/-- Independence of `secondNarrowHilbertClassField K` from the chosen separable-closure
isomorphism extending `H⁺(K) ↪ Kˢ`. -/
theorem secondNarrowHilbertClassField_eq_of_ringEquiv
    (e : SeparableClosure (narrowHilbertClassField K) ≃+* SeparableClosure K)
    (he : ∀ x : narrowHilbertClassField K,
      e (algebraMap (narrowHilbertClassField K)
          (SeparableClosure (narrowHilbertClassField K)) x) = (narrowHilbertClassField K).val x)
    (M : IntermediateField K (SeparableClosure K))
    (hM : ∀ y : SeparableClosure K,
      y ∈ M ↔ e.symm y ∈ narrowHilbertClassField (narrowHilbertClassField K)) :
    M = secondNarrowHilbertClassField K :=
  comap_symm_eq_of_ringEquiv (narrowHilbertClassField (narrowHilbertClassField K))
    (TauCeti.separableClosureRingEquiv K (narrowHilbertClassField K)
      (narrowHilbertClassField K).val) e
    (TauCeti.separableClosureRingEquiv_algebraMap K (narrowHilbertClassField K)
      (narrowHilbertClassField K).val)
    he (secondNarrowHilbertClassField K) M (mem_secondNarrowHilbertClassField_iff K) hM

/-- **Maximal abelian subextension of `H₂⁺(K)/K`**: the fixed field of `[Gal(H₂⁺/K), Gal(H₂⁺/K)]`
is `H⁺(K)`. -/
theorem fixedField_commutator_secondNarrowHilbertClassField :
    fixedField (commutator Gal(secondNarrowHilbertClassField K/K)) =
      IntermediateField.restrict (narrowHilbertClassField_le_secondNarrowHilbertClassField K) :=
  fixedField_commutator_eq_restrict (narrowHilbertClassField_le_secondNarrowHilbertClassField K)
    fun M hM hfin hab ↦ by
      let _ := hfin; let _ := hab; have : NumberField M := .of_module_finite K M
      let _ : Algebra M (secondNarrowHilbertClassField K) :=
        (IntermediateField.inclusion hM).toAlgebra
      have : IsScalarTower K M (secondNarrowHilbertClassField K) :=
        IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      simpa only [fieldRange_val] using (fieldRange_le_narrowHilbertClassField_iff M.val).mpr
        fun w ↦ TauCeti.RamificationInertia.isUnramifiedAt_of_isUnramifiedIn
          (S := 𝓞 (secondNarrowHilbertClassField K))
          (I := (w.under (𝓞 K)).asIdeal)
          (fun Q _ _ ↦ isUnramifiedAt_secondNarrowHilbertClassField K
            ⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot (w.under (𝓞 K)).ne_bot Q⟩)
          w.asIdeal

/-- **Commutator subgroup of `Gal(H₂⁺(K)/K)`**:
`[Gal(H₂⁺(K)/K), Gal(H₂⁺(K)/K)] = Gal(H₂⁺(K)/H⁺(K))`. -/
theorem commutator_gal_secondNarrowHilbertClassField :
    commutator Gal(secondNarrowHilbertClassField K/K) =
      (IntermediateField.restrict
        (narrowHilbertClassField_le_secondNarrowHilbertClassField K)).fixingSubgroup := by
  rw [← fixedField_commutator_secondNarrowHilbertClassField K,
    IntermediateField.fixingSubgroup_fixedField]

/-- For any finite Galois extension of `K` unramified at all finite primes and containing
`narrowHilbertClassField K`, its maximal abelian sublayer cuts out `narrowHilbertClassField K`. -/
theorem classField_maximalAbelianLayer_eq_narrowHilbertClassField
    (V : OpenNormalSubgroup (AbsoluteGaloisGroup K))
    (hH : narrowHilbertClassField K ≤ classField K V)
    (hur : ∀ w : HeightOneSpectrum (𝓞 (classField K V)), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) :
    classField K V.maximalAbelianLayer = narrowHilbertClassField K := by
  let M := classField K V.maximalAbelianLayer
  have hML : M ≤ classField K V :=
    (classField_le_classField_iff K V V.maximalAbelianLayer).2 V.le_maximalAbelianLayer
  let _ : Algebra M (classField K V) := (IntermediateField.inclusion hML).toAlgebra
  have : IsScalarTower K M (classField K V) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsAbelianGalois K M :=
    isAbelianGalois_classField_iff.2 V.isAbelianClassFieldLayer_maximalAbelianLayer
  apply le_antisymm
  · simpa only [fieldRange_val] using
      (fieldRange_le_narrowHilbertClassField_iff M.val).2
        fun w ↦ TauCeti.RamificationInertia.isUnramifiedAt_of_isUnramifiedIn
          (S := 𝓞 (classField K V)) (I := (w.under (𝓞 K)).asIdeal)
          (fun Q _ _ ↦ hur
            ⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot (w.under (𝓞 K)).ne_bot Q⟩)
          w.asIdeal
  · have hHV : rayClassField (narrowModulus K) ≤ classField K V := hH
    rw [rayClassField_def] at hHV
    change rayClassField (narrowModulus K) ≤ classField K V.maximalAbelianLayer
    rw [rayClassField_def]
    exact (classField_le_classField_iff K V.maximalAbelianLayer _).2
      (OpenNormalSubgroup.maximalAbelianLayer_le ((classField_le_classField_iff K V _).1 hHV)
        (globalClassField (rayNormSubgroup (narrowModulus K))).2)

/-! ### The Artin–Furtwängler Principal Ideal Theorem -/

/-- **Idelic Principal Ideal Theorem**: every idele class of `K`, extended to `hilbertClassField K`,
lies in `raySubgroup (Modulus.one (hilbertClassField K))`. -/
theorem ideleClassExtension_hilbertClassField_mem_raySubgroup (c : IdeleClassGroup (𝓞 K) K) :
    ideleClassExtension K (hilbertClassField K) c ∈
      raySubgroup (Modulus.one (hilbertClassField K)) := by
  have hmem := ideleClassExtension_mem_norm_of_commutator K (secondHilbertClassFieldEquiv K)
    (hilbertClassField_le_secondHilbertClassField K) (fun V hV ↦ by
      have : IsUnramifiedAtInfinitePlaces K (classField K V) :=
        NumberField.isUnramifiedAtInfinitePlaces_of_algEquiv (IntermediateField.equivOfEq hV.symm)
      exact fixedField_commutator_eq_hilbertClassField V
        (hV.symm ▸ hilbertClassField_le_secondHilbertClassField K)
        (isUnramifiedAt_pullback_algEquiv (IntermediateField.equivOfEq hV.symm)
          (isUnramifiedAt_secondHilbertClassField K))) c
  rwa [range_ideleClassNormMap_rayClassField] at hmem

/-- **Artin–Furtwängler Principal Ideal Theorem**: `ClassGroup.extendedHom` from `K` to
`hilbertClassField K` is trivial. -/
theorem extendedHom_hilbertClassField_eq_one :
    ClassGroup.extendedHom (𝓞 K) (𝓞 (hilbertClassField K)) = 1 :=
  extendedHom_eq_one_iff_forall_ideleClassExtension_mem_raySubgroup.mpr
    (ideleClassExtension_hilbertClassField_mem_raySubgroup K)

/-- Every ideal class `c` of `𝓞 K` maps to `1` in `ClassGroup (𝓞 (hilbertClassField K))`. -/
@[grind =]
theorem extendedHom_hilbertClassField_apply (c : ClassGroup (𝓞 K)) :
    ClassGroup.extendedHom (𝓞 K) (𝓞 (hilbertClassField K)) c = 1 := by
  rw [extendedHom_hilbertClassField_eq_one, MonoidHom.one_apply]

variable {K} in
/-- **Capitulation in extensions containing `hilbertClassField K`**: if `hilbertClassField K`
embeds into a number field `L` over `K`, then `ClassGroup.extendedHom (𝓞 K) (𝓞 L) = 1`. -/
theorem extendedHom_eq_one_of_nonempty_algHom_hilbertClassField
    (L : Type*) [Field L] [NumberField L] [Algebra K L]
    (hL : Nonempty (hilbertClassField K →ₐ[K] L)) :
    ClassGroup.extendedHom (𝓞 K) (𝓞 L) = 1 := by
  obtain ⟨j⟩ := hL
  let _ : Algebra (hilbertClassField K) L := j.toRingHom.toAlgebra
  have : IsScalarTower K (hilbertClassField K) L :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (j.commutes x).symm
  rw [← ClassGroup.extendedHom_comp (𝓞 K) (𝓞 (hilbertClassField K)) (𝓞 L),
    extendedHom_hilbertClassField_eq_one, MonoidHom.comp_one]

variable {K} in
/-- Every ideal class of `K` capitulates in every ray class field `rayClassField 𝔪` (including
`hilbertClassField K` and `narrowHilbertClassField K`). -/
@[simp]
theorem extendedHom_rayClassField_eq_one (𝔪 : Modulus K) :
    ClassGroup.extendedHom (𝓞 K) (𝓞 (rayClassField 𝔪)) = 1 :=
  extendedHom_eq_one_of_nonempty_algHom_hilbertClassField (rayClassField 𝔪)
    ⟨IntermediateField.inclusion (hilbertClassField_le_rayClassField 𝔪)⟩

/-- Every ideal class of `K` capitulates in `narrowHilbertClassField K`. -/
theorem extendedHom_narrowHilbertClassField_eq_one :
    ClassGroup.extendedHom (𝓞 K) (𝓞 (narrowHilbertClassField K)) = 1 :=
  extendedHom_rayClassField_eq_one (narrowModulus K)

variable {K} in
/-- Every ideal class of `K` capitulates in the ring class field `ringClassField O` of any order
`O` in `K`. -/
@[simp]
theorem extendedHom_ringClassField_eq_one (O : NumberFieldOrder K) :
    ClassGroup.extendedHom (𝓞 K) (𝓞 (ringClassField O)) = 1 :=
  extendedHom_eq_one_of_nonempty_algHom_hilbertClassField (ringClassField O)
    ⟨IntermediateField.inclusion (hilbertClassField_le_ringClassField O)⟩

/-- **Fractional-ideal Principal Ideal Theorem (unit generator)**: every invertible fractional ideal
`I` of `𝓞 K` extends to `toPrincipalIdeal _ _ α` for some `α : (hilbertClassField K)ˣ`. -/
theorem exists_toPrincipalIdeal_eq_extendedHom_hilbertClassField
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ α : (hilbertClassField K)ˣ,
      toPrincipalIdeal (𝓞 (hilbertClassField K)) (hilbertClassField K) α =
        Units.map (FractionalIdeal.extendedHom (hilbertClassField K) (𝓞 (hilbertClassField K)) :
          FractionalIdeal (𝓞 K)⁰ K →+*
            FractionalIdeal (𝓞 (hilbertClassField K))⁰ (hilbertClassField K)).toMonoidHom I := by
  have h1 := extendedHom_hilbertClassField_apply K (ClassGroup.mk K I)
  rwa [ClassGroup.extendedHom_mk_of_isFractionRing (L := hilbertClassField K),
    ClassGroup.mk_eq_one_iff_exists] at h1

/-- **Fractional-ideal Principal Ideal Theorem (`spanSingleton` form)**: every fractional ideal `I`
of `𝓞 K` (including `I = 0`) extends to `spanSingleton _ α` in `hilbertClassField K`. -/
theorem exists_spanSingleton_eq_extendedHom_hilbertClassField (I : FractionalIdeal (𝓞 K)⁰ K) :
    ∃ α : hilbertClassField K,
      FractionalIdeal.extendedHom (hilbertClassField K) (𝓞 (hilbertClassField K)) I =
        FractionalIdeal.spanSingleton (𝓞 (hilbertClassField K))⁰ α := by
  by_cases hI : I = 0
  · exact ⟨0, by rw [hI, map_zero, map_zero]⟩
  · obtain ⟨u, rfl⟩ := isUnit_iff_ne_zero.mpr hI
    obtain ⟨α, hα⟩ := exists_toPrincipalIdeal_eq_extendedHom_hilbertClassField K u
    exact ⟨α, by simpa only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      coe_toPrincipalIdeal] using congrArg Units.val hα.symm⟩

/-- **Integral-ideal Principal Ideal Theorem**: for every ideal `J` of `𝓞 K` (including `J = ⊥`),
its extension `J.map (algebraMap (𝓞 K) (𝓞 (hilbertClassField K)))` is principal. -/
theorem isPrincipal_idealMap_hilbertClassField (J : Ideal (𝓞 K)) :
    (J.map (algebraMap (𝓞 K) (𝓞 (hilbertClassField K)))).IsPrincipal := by
  rcases eq_or_ne J ⊥ with rfl | hJ
  · rw [Ideal.map_bot]; exact bot_isPrincipal
  · let J' : (Ideal (𝓞 K))⁰ := ⟨J, mem_nonZeroDivisors_of_ne_zero hJ⟩
    have h1 := extendedHom_hilbertClassField_apply K (ClassGroup.mk0 J')
    rw [ClassGroup.extendedHom_mk0] at h1
    exact (ClassGroup.mk0_eq_one_iff _).mp h1

/-! ### The Narrow Principal Ideal Theorem -/

/-- **Idelic Narrow Principal Ideal Theorem**: every idele class of `K`, extended to
`narrowHilbertClassField K`, lies in `raySubgroup (narrowModulus (narrowHilbertClassField K))`. -/
theorem ideleClassExtension_narrowHilbertClassField_mem_raySubgroup
    (c : IdeleClassGroup (𝓞 K) K) :
    ideleClassExtension K (narrowHilbertClassField K) c ∈
      raySubgroup (narrowModulus (narrowHilbertClassField K)) := by
  have hmem := ideleClassExtension_mem_norm_of_commutator K (secondNarrowHilbertClassFieldEquiv K)
    (narrowHilbertClassField_le_secondNarrowHilbertClassField K) (fun V hV ↦ by
      rw [NormalLayer.ground_subgroupLayer, V.subgroupGround_commutator,
        show fixedField V.maximalAbelianLayer.toSubgroup = classField K V.maximalAbelianLayer by
          simpa only [NormalLayer.top_ofOpenNormal] using
            fixedField_top_ofOpenNormal_eq_classField V.maximalAbelianLayer]
      exact classField_maximalAbelianLayer_eq_narrowHilbertClassField K V
        (hV.symm ▸ narrowHilbertClassField_le_secondNarrowHilbertClassField K)
        (isUnramifiedAt_pullback_algEquiv (IntermediateField.equivOfEq hV.symm)
          (isUnramifiedAt_secondNarrowHilbertClassField K))) c
  rwa [range_ideleClassNormMap_rayClassField] at hmem

end Tower

end ClassFieldTheory

namespace NumberField.NarrowClassGroup

open ClassFieldTheory

/-- **Narrow Principal Ideal Theorem**: `NarrowClassGroup.extendedHom` from `K` to
`narrowHilbertClassField K` is trivial. -/
@[simp]
theorem extendedHom_narrowHilbertClassField_eq_one (K : Type) [Field K] [NumberField K] :
    NarrowClassGroup.extendedHom K (narrowHilbertClassField K) = 1 :=
  narrowExtendedHom_eq_one_iff_forall_ideleClassExtension_mem_raySubgroup.mpr
    (ideleClassExtension_narrowHilbertClassField_mem_raySubgroup K)

/-- Every narrow ideal class `c` of `K` maps to `1` in
`NarrowClassGroup (narrowHilbertClassField K)`. -/
@[grind =]
theorem extendedHom_narrowHilbertClassField_apply (K : Type) [Field K] [NumberField K]
    (c : NarrowClassGroup K) :
    NarrowClassGroup.extendedHom K (narrowHilbertClassField K) c = 1 := by
  rw [NarrowClassGroup.extendedHom_narrowHilbertClassField_eq_one, MonoidHom.one_apply]

end NumberField.NarrowClassGroup

namespace ClassFieldTheory

section NarrowAndCapitulation

variable (K : Type) [Field K] [NumberField K]

/-- **Totally-positive generator form of the Narrow Principal Ideal Theorem**: every invertible
fractional ideal `I` of `𝓞 K` extends in `narrowHilbertClassField K` to `toPrincipalIdeal _ _ β`
for a totally positive unit `β : (narrowHilbertClassField K)ˣ`. -/
theorem exists_isTotallyPositive_toPrincipalIdeal_eq_extendedHom
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ β : (narrowHilbertClassField K)ˣ, IsTotallyPositive (β : narrowHilbertClassField K) ∧
      toPrincipalIdeal (𝓞 (narrowHilbertClassField K)) (narrowHilbertClassField K) β =
        Units.map (FractionalIdeal.extendedHom (narrowHilbertClassField K)
          (𝓞 (narrowHilbertClassField K)) : FractionalIdeal (𝓞 K)⁰ K →+*
            FractionalIdeal (𝓞 (narrowHilbertClassField K))⁰
              (narrowHilbertClassField K)).toMonoidHom I := by
  have h1 := NarrowClassGroup.extendedHom_narrowHilbertClassField_apply K (NarrowClassGroup.mk I)
  rwa [NarrowClassGroup.extendedHom_mk, NarrowClassGroup.mk_eq_one_iff,
    mem_narrowPrincipalSubgroup] at h1

/-! ### Capitulation witnesses over `ℚ(√-5)` and `ℚ` -/

/-- For every number field `K`, the capitulation kernel
`ker(Cl(𝓞 K) → Cl(𝓞 (hilbertClassField K)))` equals `⊤`. -/
theorem ker_extendedHom_hilbertClassField_eq_top :
    (ClassGroup.extendedHom (𝓞 K) (𝓞 (hilbertClassField K))).ker = ⊤ := by ext c; simp

end NarrowAndCapitulation

section CapitulationWitnesses

section SqrtNegFive

variable (hd : Squarefree (-5 : ℤ))

/-- Canonical base action of `candidateGenusFieldBase hd` on its separable closure. -/
local instance instAlgebraSqrtNegFiveSepClosure :
    Algebra (candidateGenusFieldBase hd) (SeparableClosure (candidateGenusFieldBase hd)) :=
  (separableClosure (candidateGenusFieldBase hd)
    (AlgebraicClosure (candidateGenusFieldBase hd))).toSubalgebra.algebra

/-- Canonical base algebra structure on intermediate fields over `candidateGenusFieldBase hd`. -/
local instance instAlgebraSqrtNegFiveSubfield
    (F : IntermediateField (candidateGenusFieldBase hd)
      (SeparableClosure (candidateGenusFieldBase hd))) :
    Algebra (candidateGenusFieldBase hd) F := F.toSubalgebra.algebra

/-- Canonical base module structure on intermediate fields over `candidateGenusFieldBase hd`. -/
local instance instModuleSqrtNegFiveSubfield
    (F : IntermediateField (candidateGenusFieldBase hd)
      (SeparableClosure (candidateGenusFieldBase hd))) :
    Module (candidateGenusFieldBase hd) F := Algebra.toModule

/-- Canonical ring-of-integers algebra over `candidateGenusFieldBase hd`. -/
local instance instAlgebraRingOfIntegersSqrtNegFive
    (F : IntermediateField (candidateGenusFieldBase hd)
      (SeparableClosure (candidateGenusFieldBase hd))) :
    Algebra (𝓞 (candidateGenusFieldBase hd)) (𝓞 F) :=
  NumberField.inst_ringOfIntegersAlgebra (candidateGenusFieldBase hd) F

/-- Canonical ring-of-integers module over `candidateGenusFieldBase hd`. -/
local instance instModuleRingOfIntegersSqrtNegFive
    (F : IntermediateField (candidateGenusFieldBase hd)
      (SeparableClosure (candidateGenusFieldBase hd))) :
    Module (𝓞 (candidateGenusFieldBase hd)) (𝓞 F) := Algebra.toModule

/-- Torsion-freeness of `𝓞 F` over `𝓞 (candidateGenusFieldBase hd)`. -/
local instance instIsTorsionFreeRingOfIntegersSqrtNegFive
    (F : IntermediateField (candidateGenusFieldBase hd)
      (SeparableClosure (candidateGenusFieldBase hd))) :
    Module.IsTorsionFree (𝓞 (candidateGenusFieldBase hd)) (𝓞 F) :=
  Module.IsTorsionFree.of_smul_eq_zero fun r _ hrm ↦ by
    rw [Algebra.smul_def, mul_eq_zero] at hrm
    refine hrm.imp (fun hr ↦ RingOfIntegers.coe_injective ?_) id
    apply (algebraMap (candidateGenusFieldBase hd)
      (SeparableClosure (candidateGenusFieldBase hd))).injective
    rw [map_zero, map_zero]
    exact congrArg (fun z : 𝓞 F ↦ ((z : F) :
      SeparableClosure (candidateGenusFieldBase hd))) hr

/-- **Nontrivial capitulation order over `ℚ(√-5)`**: for `K = candidateGenusFieldBase hd`
(`hd : Squarefree (-5 : ℤ)`), `ker(Cl(𝓞 K) → Cl(𝓞 (hilbertClassField K)))` has cardinality `2`. -/
theorem natCard_ker_extendedHom_sqrt_neg_five :
    Nat.card (ClassGroup.extendedHom (𝓞 (candidateGenusFieldBase hd))
      (𝓞 (hilbertClassField (candidateGenusFieldBase hd)))).ker = 2 := by
  rw [ker_extendedHom_hilbertClassField_eq_top (candidateGenusFieldBase hd), Subgroup.card_top,
    Nat.card_eq_fintype_card]
  exact NumberField.classNumber_candidateGenusFieldBase_neg_five hd

/-- **Positive `[Nontrivial]` capitulation witness over `ℚ(√-5)`**: the capitulation kernel of
`candidateGenusFieldBase hd` into its Hilbert class field is nontrivial. -/
theorem nontrivial_ker_extendedHom_sqrt_neg_five :
    Nontrivial (ClassGroup.extendedHom (𝓞 (candidateGenusFieldBase hd))
      (𝓞 (hilbertClassField (candidateGenusFieldBase hd)))).ker :=
  Finite.one_lt_card_iff_nontrivial.mp
    (by rw [natCard_ker_extendedHom_sqrt_neg_five hd]; decide)

end SqrtNegFive

/-- **Negative capitulation witness over `ℚ`**: the capitulation kernel of `ℚ` into its Hilbert
class field is a subsingleton. -/
theorem subsingleton_ker_extendedHom_rat :
    Subsingleton (ClassGroup.extendedHom (𝓞 ℚ) (𝓞 (hilbertClassField ℚ))).ker :=
  let _ := NumberField.subsingleton_classGroup_rat
  inferInstance

/-- **Negative capitulation witness over `ℚ` (cardinality form)**: the capitulation kernel of `ℚ`
into its Hilbert class field has cardinality `1`. -/
theorem natCard_ker_extendedHom_rat :
    Nat.card (ClassGroup.extendedHom (𝓞 ℚ) (𝓞 (hilbertClassField ℚ))).ker = 1 := by
  have := subsingleton_ker_extendedHom_rat
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

end CapitulationWitnesses

end ClassFieldTheory
