module

public import PaperLib.NumberTheory.ClassFieldTheory.ShafarevichTower
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.GaloisModule
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.SIdeles
public import TauCeti.NumberTheory.ClassFieldTheory.GlobalExistence.Correspondence

import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Equivariant Idele-Class Homomorphisms and Fundamental-Class Pushforward

This module develops the equivariant idele-class homomorphism group and the degree-two global
fundamental-class pushforward homomorphism used in J. Sonn's theorem (*$\mathbb{Q}$-admissibility
of solvable groups*, Journal of Algebra **84** (1983), 411–419):

1. `EquivariantIdeleClassHom K M` bundles continuous `Gal(K/ℚ)`-equivariant homomorphisms
   `IdeleClassGroup (𝓞 K) K →* M` into a `CommGroup` under pointwise multiplication, together with
   its `ℤ[Gal(K/ℚ)]`-representation morphism coercion `toRepHom`.
2. `instFiniteGroupCohomologyOfMulDistribMulAction` and `finite_groupCohomology_two` prove
   finiteness of `groupCohomology (Rep.ofMulDistribMulAction G M) n` whenever `G` and `M` are
   finite.
3. `ideleClassFundamentalClass`, `fundamentalClassPushforward`, and
   `fundamentalClassPushforwardAddHom` push the global fundamental class in `H²(Gal(K/ℚ), C_K)`
   forward along `EquivariantIdeleClassHom K M`, turning pointwise multiplication into addition in
   degree-two cohomology.

## Main declarations

- `TauCeti.Algebra.SchacherSonnProof.instNumberFieldOfIntermediateFieldRat`
- `TauCeti.Algebra.SchacherSonnProof.EquivariantIdeleClassHom`
- `TauCeti.Algebra.SchacherSonnProof.instFiniteGroupCohomologyOfMulDistribMulAction`,
  `TauCeti.Algebra.SchacherSonnProof.finite_groupCohomology_two`
- `TauCeti.Algebra.SchacherSonnProof.fixingLayerOfIntermediateFieldRat`,
  `TauCeti.Algebra.SchacherSonnProof.fixedField_top_fixingLayerOfIntermediateFieldRat`,
  `TauCeti.Algebra.SchacherSonnProof.layerGalEquiv_val_apply_coe`
- `TauCeti.Algebra.SchacherSonnProof.ideleClassFundamentalClass`,
  `TauCeti.Algebra.SchacherSonnProof.ideleClassCohomologyEquiv_symm_ideleClassFundamentalClass`,
  `TauCeti.Algebra.SchacherSonnProof.fundamentalClassPushforward`,
  `TauCeti.Algebra.SchacherSonnProof.fundamentalClassPushforwardAddHom`
-/

public section
noncomputable section

open CategoryTheory IntermediateField IsDedekindDomain NumberField
open scoped NumberField AdeleGaloisAction

namespace TauCeti.Algebra.SchacherSonnProof

open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields

/-- Canonical `NumberField` instance on any finite-dimensional subfield of `SeparableClosure ℚ`. -/
instance instNumberFieldOfIntermediateFieldRat
    (L : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ L] : NumberField L :=
  NumberField.of_module_finite ℚ L

/-- A continuous `Gal(K/ℚ)`-equivariant homomorphism from the idele class group `C_K` to a
discrete commutative `Gal(K/ℚ)`-module `M`. -/
structure EquivariantIdeleClassHom (K : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K] (M : Type) [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M] where
  /-- Underlying group homomorphism `IdeleClassGroup (𝓞 K) K →* M`. -/
  toMonoidHom : IdeleClassGroup (𝓞 K) K →* M
  /-- Openness of `toMonoidHom.ker` in the idele-class topology. -/
  isOpen_ker : IsOpen (toMonoidHom.ker : Set (IdeleClassGroup (𝓞 K) K))
  /-- `Gal(K/ℚ)`-equivariance on idele classes. -/
  map_smul : ∀ (σ : K ≃ₐ[ℚ] K) (c : IdeleClassGroup (𝓞 K) K),
    toMonoidHom (σ • c) = σ • toMonoidHom c

namespace EquivariantIdeleClassHom

section GroupStructure

variable {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
  {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]

/-- Function coercion on `EquivariantIdeleClassHom K M`. -/
instance instFunLike : FunLike (EquivariantIdeleClassHom K M) (IdeleClassGroup (𝓞 K) K) M where
  coe Φ := Φ.toMonoidHom
  coe_injective Φ₁ Φ₂ h := by
    cases Φ₁; cases Φ₂; congr; exact DFunLike.coe_injective h

/-- `MonoidHomClass` instance on `EquivariantIdeleClassHom K M`. -/
instance instMonoidHomClass :
    MonoidHomClass (EquivariantIdeleClassHom K M) (IdeleClassGroup (𝓞 K) K) M where
  map_mul Φ := Φ.toMonoidHom.map_mul'
  map_one Φ := Φ.toMonoidHom.map_one'

@[ext]
theorem ext {Φ₁ Φ₂ : EquivariantIdeleClassHom K M}
    (h : ∀ c : IdeleClassGroup (𝓞 K) K, Φ₁ c = Φ₂ c) : Φ₁ = Φ₂ :=
  DFunLike.ext Φ₁ Φ₂ h

@[simp, grind =]
theorem coe_toMonoidHom (Φ : EquivariantIdeleClassHom K M) : ⇑Φ.toMonoidHom = ⇑Φ := (rfl)

@[simp, grind =]
theorem toMonoidHom_apply (Φ : EquivariantIdeleClassHom K M) (c : IdeleClassGroup (𝓞 K) K) :
    Φ.toMonoidHom c = Φ c := (rfl)

@[simp, grind =]
theorem mk_apply (f : IdeleClassGroup (𝓞 K) K →* M)
    (hopen : IsOpen (f.ker : Set (IdeleClassGroup (𝓞 K) K)))
    (hsmul : ∀ (σ : K ≃ₐ[ℚ] K) (c : IdeleClassGroup (𝓞 K) K), f (σ • c) = σ • f c)
    (c : IdeleClassGroup (𝓞 K) K) :
    (⟨f, hopen, hsmul⟩ : EquivariantIdeleClassHom K M) c = f c := (rfl)

@[simp, grind =]
theorem apply_smul (Φ : EquivariantIdeleClassHom K M) (σ : K ≃ₐ[ℚ] K)
    (c : IdeleClassGroup (𝓞 K) K) :
    Φ (σ • c) = σ • Φ c :=
  Φ.map_smul σ c

/-- Pointwise `CommGroup` structure on `EquivariantIdeleClassHom K M`. -/
instance instCommGroup : CommGroup (EquivariantIdeleClassHom K M) where
  one := ⟨1, by rw [MonoidHom.ker_one, Subgroup.coe_top]; exact isOpen_univ, fun σ _ ↦ by simp⟩
  mul Φ₁ Φ₂ :=
    { toMonoidHom := Φ₁.toMonoidHom * Φ₂.toMonoidHom
      isOpen_ker := Subgroup.isOpen_mono (H₁ := Φ₁.toMonoidHom.ker ⊓ Φ₂.toMonoidHom.ker)
        (fun c hc ↦ by
          obtain ⟨hc₁, hc₂⟩ := Subgroup.mem_inf.mp hc
          rw [MonoidHom.mem_ker] at hc₁ hc₂ ⊢
          rw [MonoidHom.mul_apply, hc₁, hc₂, one_mul])
        (Φ₁.isOpen_ker.inter Φ₂.isOpen_ker)
      map_smul := fun σ c ↦ by
        rw [MonoidHom.mul_apply, MonoidHom.mul_apply, Φ₁.map_smul, Φ₂.map_smul, smul_mul'] }
  inv Φ :=
    { toMonoidHom := Φ.toMonoidHom⁻¹
      isOpen_ker := Subgroup.isOpen_mono (H₁ := Φ.toMonoidHom.ker)
        (fun c hc ↦ by
          rw [MonoidHom.mem_ker] at hc ⊢
          rw [MonoidHom.inv_apply, hc, inv_one])
        Φ.isOpen_ker
      map_smul := fun σ c ↦ by
        rw [MonoidHom.inv_apply, MonoidHom.inv_apply, Φ.map_smul, smul_inv'] }
  mul_assoc _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  one_mul _ := ext fun _ ↦ one_mul _
  mul_one _ := ext fun _ ↦ mul_one _
  inv_mul_cancel _ := ext fun _ ↦ inv_mul_cancel _
  mul_comm _ _ := ext fun _ ↦ mul_comm _ _

@[simp, grind =]
theorem toMonoidHom_one : (1 : EquivariantIdeleClassHom K M).toMonoidHom = 1 := rfl

@[simp, grind =]
theorem one_apply (c : IdeleClassGroup (𝓞 K) K) : (1 : EquivariantIdeleClassHom K M) c = 1 := by
  rfl

@[simp, grind =]
theorem toMonoidHom_mul (Φ₁ Φ₂ : EquivariantIdeleClassHom K M) :
    (Φ₁ * Φ₂).toMonoidHom = Φ₁.toMonoidHom * Φ₂.toMonoidHom := rfl

@[simp, grind =]
theorem mul_apply (Φ₁ Φ₂ : EquivariantIdeleClassHom K M) (c : IdeleClassGroup (𝓞 K) K) :
    (Φ₁ * Φ₂) c = Φ₁ c * Φ₂ c := by rfl

@[simp, grind =]
theorem toMonoidHom_inv (Φ : EquivariantIdeleClassHom K M) :
    Φ⁻¹.toMonoidHom = Φ.toMonoidHom⁻¹ := rfl

@[simp, grind =]
theorem inv_apply (Φ : EquivariantIdeleClassHom K M) (c : IdeleClassGroup (𝓞 K) K) :
    Φ⁻¹ c = (Φ c)⁻¹ := by rfl

@[simp, grind =]
theorem toMonoidHom_div (Φ₁ Φ₂ : EquivariantIdeleClassHom K M) :
    (Φ₁ / Φ₂).toMonoidHom = Φ₁.toMonoidHom / Φ₂.toMonoidHom := by
  rw [div_eq_mul_inv, div_eq_mul_inv, toMonoidHom_mul, toMonoidHom_inv]

@[simp, grind =]
theorem div_apply (Φ₁ Φ₂ : EquivariantIdeleClassHom K M) (c : IdeleClassGroup (𝓞 K) K) :
    (Φ₁ / Φ₂) c = Φ₁ c / Φ₂ c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_apply, inv_apply]

/-- An `EquivariantIdeleClassHom K M` viewed as a morphism of `ℤ[Gal(K/ℚ)]`-representations
`ideleClassRep ℚ K ⟶ Rep.ofMulDistribMulAction (K ≃ₐ[ℚ] K) M`. -/
def toRepHom (Φ : EquivariantIdeleClassHom K M) :
    ideleClassRep ℚ K ⟶ Rep.ofMulDistribMulAction (K ≃ₐ[ℚ] K) M :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    Φ.toMonoidHom.toAdditive.toIntLinearMap fun σ a ↦
      congrArg Additive.ofMul (Φ.map_smul σ (Additive.toMul a))

theorem toRepHom_def (Φ : EquivariantIdeleClassHom K M) :
    Φ.toRepHom = Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _
      Φ.toMonoidHom.toAdditive.toIntLinearMap fun σ a ↦
        congrArg Additive.ofMul (Φ.map_smul σ (Additive.toMul a))) := (rfl)

@[simp, grind =]
theorem toRepHom_hom_apply (Φ : EquivariantIdeleClassHom K M)
    (a : Additive (IdeleClassGroup (𝓞 K) K)) :
    Φ.toRepHom.hom a = Additive.ofMul (Φ (Additive.toMul a)) := (rfl)

@[simp]
theorem toRepHom_one : (1 : EquivariantIdeleClassHom K M).toRepHom = 0 := by
  apply Rep.hom_ext
  ext a
  change (1 : EquivariantIdeleClassHom K M).toRepHom.hom a = 0
  rw [toRepHom_def]; rfl

@[simp]
theorem toRepHom_mul (Φ₁ Φ₂ : EquivariantIdeleClassHom K M) :
    (Φ₁ * Φ₂).toRepHom = Φ₁.toRepHom + Φ₂.toRepHom := by
  apply Rep.hom_ext
  ext a
  change (Φ₁ * Φ₂).toRepHom.hom a = Φ₁.toRepHom.hom a + Φ₂.toRepHom.hom a
  rw [toRepHom_def, toRepHom_def, toRepHom_def]; rfl

@[simp]
theorem toRepHom_inv (Φ : EquivariantIdeleClassHom K M) :
    Φ⁻¹.toRepHom = -Φ.toRepHom := by
  apply eq_neg_of_add_eq_zero_left
  rw [← toRepHom_mul, inv_mul_cancel, toRepHom_one]

end GroupStructure

end EquivariantIdeleClassHom

/-- Group cohomology `groupCohomology (Rep.ofMulDistribMulAction G M) n` in any degree `n` is
finite whenever both `G` and `M` are finite. -/
instance instFiniteGroupCohomologyOfMulDistribMulAction
    (G M : Type) [Group G] [Finite G] [CommGroup M] [Finite M] [MulDistribMulAction G M]
    (n : ℕ) :
    Finite (groupCohomology (Rep.ofMulDistribMulAction G M) n) := by
  let A := Rep.ofMulDistribMulAction G M
  have _ : Finite A.V := inferInstanceAs (Finite (Additive M))
  have _ : Finite ((groupCohomology.inhomogeneousCochains A).X n) :=
    inferInstanceAs (Finite ((Fin n → G) → A.V))
  have hinj : Function.Injective (groupCohomology.iCocycles A n).hom :=
    (ModuleCat.mono_iff_injective (groupCohomology.iCocycles A n)).mp inferInstance
  have _ : Finite (groupCohomology.cocycles A n) :=
    Finite.of_injective (groupCohomology.iCocycles A n).hom hinj
  have hsurj : Function.Surjective (groupCohomology.π A n).hom := fun x ↦ by
    induction x using groupCohomology_induction_on with
    | h y => exact ⟨y, rfl⟩
  exact Finite.of_surjective (groupCohomology.π A n).hom hsurj

/-- For a finite extension `K/ℚ` and finite `Gal(K/ℚ)`-module `M`, the degree-two cohomology group
`groupCohomology (Rep.ofMulDistribMulAction (K ≃ₐ[ℚ] K) M) 2` is finite. -/
theorem finite_groupCohomology_two
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K]
    (M : Type) [CommGroup M] [Finite M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M] :
    Finite (groupCohomology (Rep.ofMulDistribMulAction (K ≃ₐ[ℚ] K) M) 2) :=
  inferInstance

section FundamentalClassPushforward

variable {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K] [IsGalois ℚ K]

/-- The normal layer of `AbsoluteGaloisGroup ℚ` attached to a finite Galois subextension
`E : IntermediateField ℚ (SeparableClosure ℚ)` over `ℚ`. -/
abbrev fixingLayerOfIntermediateFieldRat
    (E : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ E] :
    NormalLayer (AbsoluteGaloisGroup ℚ) :=
  NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup ℚ E)

/-- The top fixed field of `fixingLayerOfIntermediateFieldRat E` is `E`. -/
theorem fixedField_top_fixingLayerOfIntermediateFieldRat
    (E : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ E] [IsGalois ℚ E] :
    fixedField (fixingLayerOfIntermediateFieldRat E).top.toSubgroup = E :=
  (fixedField_top_ofOpenNormal_eq_classField (fixingOpenNormalSubgroup ℚ E)).trans <|
    (classField_fixingOpenNormalSubgroup E.val).trans E.fieldRange_val

/-- Compatibility of `layerGalEquiv E.val` with the natural `AbsoluteGaloisGroup ℚ`-action on
`E`. -/
theorem layerGalEquiv_val_apply_coe
    (E : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ E] [IsGalois ℚ E]
    (u : (fixingLayerOfIntermediateFieldRat E).ground) (x : E) :
    ((layerGalEquiv E.val u x : E) : SeparableClosure ℚ) = (u : AbsoluteGaloisGroup ℚ) x := by
  have hu : layerGalEquiv E.val (u : (fixingLayerOfIntermediateFieldRat E).Gal) =
      E.val.restrictNormalHom (u : AbsoluteGaloisGroup ℚ) := by
    apply (layerGalEquiv E.val).symm.injective
    rw [MulEquiv.symm_apply_apply, layerGalEquiv_symm_restrictNormalHom,
      NormalLayer.galOfOpenNormalEquiv_symm_mk]
  rw [hu]
  exact E.val.restrictNormalHom_commutes (u : AbsoluteGaloisGroup ℚ) x

variable (K) in
/-- The global fundamental class of `K/ℚ` in `groupCohomology (ideleClassRep ℚ K) 2`, transported
from `(globalClassFormation ℚ).fundamentalClass` along `NormalLayer.ideleClassCohomologyEquiv`. -/
def ideleClassFundamentalClass :
    groupCohomology (ideleClassRep ℚ K) 2 :=
  (fixingLayerOfIntermediateFieldRat K).ideleClassCohomologyEquiv
    (fixedField_top_fixingLayerOfIntermediateFieldRat K) (layerGalEquiv_val_apply_coe K) 2
    ((globalClassFormation ℚ).fundamentalClass (fixingLayerOfIntermediateFieldRat K))

variable (K) in
/-- Applying `ideleClassCohomologyEquiv.symm` to `ideleClassFundamentalClass K` recovers
`(globalClassFormation ℚ).fundamentalClass` on `fixingLayerOfIntermediateFieldRat K`. -/
theorem ideleClassCohomologyEquiv_symm_ideleClassFundamentalClass
    (hK : fixedField (fixingLayerOfIntermediateFieldRat K).top.toSubgroup = K)
    {e : (fixingLayerOfIntermediateFieldRat K).Gal ≃* (K ≃ₐ[ℚ] K)}
    (he : ∀ (u : (fixingLayerOfIntermediateFieldRat K).ground) (x : K),
      ((e u x : K) : SeparableClosure ℚ) = (u : AbsoluteGaloisGroup ℚ) x) :
    ((fixingLayerOfIntermediateFieldRat K).ideleClassCohomologyEquiv hK he 2).symm
        (ideleClassFundamentalClass K) =
      (globalClassFormation ℚ).fundamentalClass (fixingLayerOfIntermediateFieldRat K) := by
  have he_eq : e = layerGalEquiv K.val := by
    ext γ : 1
    induction γ using QuotientGroup.induction_on with
    | H u =>
      apply AlgEquiv.ext; intro x; apply Subtype.ext
      rw [he u x, layerGalEquiv_val_apply_coe K u x]
  subst he_eq
  exact ((fixingLayerOfIntermediateFieldRat K).ideleClassCohomologyEquiv hK he 2).symm_apply_apply _

section ModuleTarget

variable {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]

/-- Pushforward of the global fundamental class `u_{K/ℚ} ∈ H²(Gal(K/ℚ), C_K)` along an equivariant
continuous idele-class homomorphism `Φ : EquivariantIdeleClassHom K M`. -/
def fundamentalClassPushforward (Φ : EquivariantIdeleClassHom K M) :
    groupCohomology (Rep.ofMulDistribMulAction (K ≃ₐ[ℚ] K) M) 2 :=
  (groupCohomology.functor ℤ (K ≃ₐ[ℚ] K) 2).map Φ.toRepHom (ideleClassFundamentalClass K)

theorem fundamentalClassPushforward_def (Φ : EquivariantIdeleClassHom K M) :
    fundamentalClassPushforward Φ =
      (groupCohomology.functor ℤ (K ≃ₐ[ℚ] K) 2).map Φ.toRepHom
        (ideleClassFundamentalClass K) := (rfl)

@[simp, grind =]
theorem fundamentalClassPushforward_one :
    fundamentalClassPushforward (1 : EquivariantIdeleClassHom K M) = 0 := by
  rw [fundamentalClassPushforward_def, EquivariantIdeleClassHom.toRepHom_one,
    (groupCohomology.functor ℤ (K ≃ₐ[ℚ] K) 2).map_zero]
  rfl

@[simp, grind =]
theorem fundamentalClassPushforward_mul (Φ₁ Φ₂ : EquivariantIdeleClassHom K M) :
    fundamentalClassPushforward (Φ₁ * Φ₂) =
      fundamentalClassPushforward Φ₁ + fundamentalClassPushforward Φ₂ := by
  rw [fundamentalClassPushforward_def, EquivariantIdeleClassHom.toRepHom_mul,
    (groupCohomology.functor ℤ (K ≃ₐ[ℚ] K) 2).map_add]
  rfl

@[simp, grind =]
theorem fundamentalClassPushforward_inv (Φ : EquivariantIdeleClassHom K M) :
    fundamentalClassPushforward Φ⁻¹ = -fundamentalClassPushforward Φ := by
  apply eq_neg_of_add_eq_zero_left
  rw [← fundamentalClassPushforward_mul, inv_mul_cancel, fundamentalClassPushforward_one]

@[simp, grind =]
theorem fundamentalClassPushforward_div (Φ₁ Φ₂ : EquivariantIdeleClassHom K M) :
    fundamentalClassPushforward (Φ₁ / Φ₂) =
      fundamentalClassPushforward Φ₁ - fundamentalClassPushforward Φ₂ := by
  rw [div_eq_mul_inv, sub_eq_add_neg, fundamentalClassPushforward_mul,
    fundamentalClassPushforward_inv]

/-- Equal fundamental-class pushforwards cancel upon multiplying by the inverse. -/
theorem fundamentalClassPushforward_mul_inv_eq_zero_of_eq {Φ₁ Φ₂ : EquivariantIdeleClassHom K M}
    (h : fundamentalClassPushforward Φ₁ = fundamentalClassPushforward Φ₂) :
    fundamentalClassPushforward (Φ₁ * Φ₂⁻¹) = 0 := by
  rw [fundamentalClassPushforward_mul, fundamentalClassPushforward_inv, h, add_neg_cancel]

variable (K M) in
/-- `fundamentalClassPushforward` bundled as an additive homomorphism out of
`Additive (EquivariantIdeleClassHom K M)`. -/
def fundamentalClassPushforwardAddHom :
    Additive (EquivariantIdeleClassHom K M) →+
      groupCohomology (Rep.ofMulDistribMulAction (K ≃ₐ[ℚ] K) M) 2 where
  toFun Φ := fundamentalClassPushforward (Additive.toMul Φ)
  map_zero' := fundamentalClassPushforward_one
  map_add' Φ₁ Φ₂ := fundamentalClassPushforward_mul (Additive.toMul Φ₁) (Additive.toMul Φ₂)

@[simp, grind =]
theorem fundamentalClassPushforwardAddHom_apply (Φ : EquivariantIdeleClassHom K M) :
    fundamentalClassPushforwardAddHom K M (Additive.ofMul Φ) = fundamentalClassPushforward Φ :=
  (rfl)

end ModuleTarget

end FundamentalClassPushforward

end TauCeti.Algebra.SchacherSonnProof
