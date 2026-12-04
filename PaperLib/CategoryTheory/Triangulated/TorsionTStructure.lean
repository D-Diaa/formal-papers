module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.AbelianHeart.Basic
public import PaperLib.AlgebraicGeometry.PerverseSheaves.AbelianHeart.Cohomology
public import PaperLib.AlgebraicGeometry.PerverseSheaves.AbelianHeart.Functoriality
public import PaperLib.CategoryTheory.Abelian.TorsionPair
public import PaperLib.CategoryTheory.Triangulated.CoefficientLocalization

import PaperLib.CategoryTheory.Triangulated.RecollementEquivalence

/-!
# Abelian `ℤ`-Torsion, HRS Tilting, Induced `t`-Structures, and Fracture Detection

This module develops five domain-agnostic components connecting abelian $\mathbb{Z}$-torsion,
tilted and induced $t$-structures, and triangulated rational-and-mod-$n$ fracture detection:

1. **Abelian $\mathbb{Z}$-torsion and torsion-free objects** (`CategoryTheory.Abelian`):
   `isTorsionFree`, `isNTorsion n`, `isRationalTorsion`, and `HasEnoughTorsionFree`, with
   isomorphism/zero/subobject/quotient/extension/biproduct closures, Hom-orthogonality
   (`isZero_hom_of_isRationalTorsion_of_isTorsionFree`), the mod-$n$ cokernel functor `modNFunctor`
   with reflection `modNTorsionAdjunction` and counit isomorphism `modNTorsionCounitIso`, and
   agreement with `ModuleCat.intTorsionFreeClass` and `NoZeroSMulDivisors ℤ` on `ModuleCat ℤ`
   plus `hasEnoughTorsionFree_moduleCat_int`.
2. **Happel–Reiten–Smalø (HRS) torsion-pair tilting** (`CategoryTheory.Triangulated.TStructure`):
   cohomological tilt `t.cohomologicalTilt T F hTF` of a `t`-structure `t` at a Dickson torsion
   pair `(T, F)` on `t.heart.FullSubcategory`, its membership/heart API, non-degeneracy transfer
   (`IsNonDegenerate.cohomologicalTilt`), and equivalence transport
   `IsDicksonTorsionPair.ofEquivalence`.
3. **Fully-faithful-induced and family-induced $t$-structures**
   (`CategoryTheory.Triangulated.TStructure`):
   `inducedOfFullyFaithful` and `inducedOfFamily`, `TExact` for structure functors, and
   non-degeneracy transfer under faithfulness / joint zero-reflection.
4. **Triangulated rational-and-mod-$n$ fracture detection** (`CategoryTheory.Functor`):
   isomorphism (`isIso_of_fracture`), conservativity (`reflectsIsomorphisms_of_fracture`),
   unit/counit full-faithfulness (`fullyFaithfulOfAdjunctionFracture`,
   `fullyFaithfulRightAdjointOfAdjunctionFracture`), and equivalence detection via
   distinguished-triangle covers, counit fracture, two-class extension covers, and strictly
   `S`-torsion / `S`-local generation (`isEquivalence_of_adjunction_fracture_of_rational_torsion`).
5. **Concrete `[Nontrivial]` witnesses**:
   witnesses on `ModuleCat.{0} ℤ` (`ℤ` vs `ZMod 2`), `DerivedCategory.heartEquivalence`, and
   `DerivedCategory.cohomologicalTilt_int_separation_witness` separating `cohomologicalTilt` from
   `t` on `(ZMod 2)[-1]` and `(ZMod 2)[0]`.

## Main declarations

- `CategoryTheory.Abelian.isTorsionFree`, `CategoryTheory.Abelian.isNTorsion`,
  `CategoryTheory.Abelian.isRationalTorsion`, `CategoryTheory.Abelian.HasEnoughTorsionFree`,
  `CategoryTheory.Abelian.isZero_hom_of_isRationalTorsion_of_isTorsionFree`,
  `CategoryTheory.Abelian.modNFunctor`, `CategoryTheory.Abelian.modNTorsionFunctor`,
  `CategoryTheory.Abelian.modNTorsionAdjunction`, `CategoryTheory.Abelian.modNTorsionCounitIso`,
  `CategoryTheory.Abelian.isTorsionFree_moduleCat_int_eq`,
  `CategoryTheory.Abelian.isTorsionFree_moduleCat_int_iff_noZeroSMulDivisors`,
  `CategoryTheory.Abelian.hasEnoughTorsionFree_moduleCat_int`,
  `CategoryTheory.Abelian.IsDicksonTorsionPair.ofEquivalence`.
- `CategoryTheory.Triangulated.TStructure.cohomologicalTilt`,
  `CategoryTheory.Triangulated.TStructure.isLE_cohomologicalTilt_iff`,
  `CategoryTheory.Triangulated.TStructure.isGE_cohomologicalTilt_iff`,
  `CategoryTheory.Triangulated.TStructure.mem_heart_cohomologicalTilt_iff`,
  `CategoryTheory.Triangulated.TStructure.IsNonDegenerate.cohomologicalTilt`.
- `CategoryTheory.Triangulated.TStructure.inducedOfFullyFaithful`,
  `CategoryTheory.Triangulated.TStructure.tExact_inducedOfFullyFaithful`,
  `CategoryTheory.Triangulated.TStructure.isNonDegenerate_inducedOfFullyFaithful`,
  `CategoryTheory.Triangulated.TStructure.inducedOfFamily`,
  `CategoryTheory.Triangulated.TStructure.tExact_inducedOfFamily`,
  `CategoryTheory.Triangulated.TStructure.isNonDegenerate_inducedOfFamily`.
- `CategoryTheory.Functor.isIso_of_fracture`,
  `CategoryTheory.Functor.reflectsIsomorphisms_of_fracture`,
  `CategoryTheory.Functor.isIso_unit_of_fracture`,
  `CategoryTheory.Functor.fullyFaithfulOfAdjunctionFracture`,
  `CategoryTheory.Functor.isIso_counit_of_fracture`,
  `CategoryTheory.Functor.fullyFaithfulRightAdjointOfAdjunctionFracture`,
  `CategoryTheory.Functor.isEquivalence_of_adjunction_fracture_of_distTriang`,
  `CategoryTheory.Functor.isEquivalence_of_adjunction_fracture_of_counit`,
  `CategoryTheory.Functor.isEquivalence_of_adjunction_fracture_of_extension_cover`,
  `CategoryTheory.Functor.isEquivalence_of_adjunction_fracture_of_rational_torsion`.
- `DerivedCategory.heartEquivalence`, `CategoryTheory.Abelian.isTorsionFree_int`,
  `CategoryTheory.Abelian.not_isNTorsion_two_int`, `CategoryTheory.Abelian.isNTorsion_two_zmodTwo`,
  `CategoryTheory.Abelian.not_isTorsionFree_zmodTwo`,
  `DerivedCategory.cohomologicalTilt_int_separation_witness`.
-/

@[expose] public section

universe w v u v' u' v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

namespace CategoryTheory

open Category Limits Preadditive Pretriangulated ZeroObject

/-! ### Section 1: Abelian `ℤ`-torsion and torsion-free objects -/

namespace Abelian

section PreadditiveZTorsion

variable {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜]

/-- An object `A` is `ℤ`-torsion-free if `m • 𝟙 A` is a monomorphism for all `m ≠ 0`. -/
def isTorsionFree : ObjectProperty 𝒜 := fun A ↦ ∀ m : ℤ, m ≠ 0 → Mono (m • (𝟙 A : A ⟶ A))

/-- Definitional unfolding of `Abelian.isTorsionFree`. -/
lemma isTorsionFree_def :
    (isTorsionFree : ObjectProperty 𝒜) = fun A ↦ ∀ m : ℤ, m ≠ 0 → Mono (m • (𝟙 A : A ⟶ A)) := rfl

/-- An object `A` is `ℤ`-torsion-free iff `m • 𝟙 A` is a monomorphism for all `m ≠ 0`. -/
@[simp, grind =]
theorem isTorsionFree_iff (A : 𝒜) :
    isTorsionFree A ↔ ∀ m : ℤ, m ≠ 0 → Mono (m • (𝟙 A : A ⟶ A)) := Iff.rfl

/-- An object `A` of a preadditive category is `n`-torsion if `n • 𝟙 A = 0`. -/
def isNTorsion (n : ℤ) : ObjectProperty 𝒜 := fun A ↦ n • (𝟙 A : A ⟶ A) = 0

/-- Definitional unfolding of `Abelian.isNTorsion`. -/
lemma isNTorsion_def (n : ℤ) :
    (isNTorsion n : ObjectProperty 𝒜) = fun A ↦ n • (𝟙 A : A ⟶ A) = 0 := rfl

/-- An object `A` is `n`-torsion iff `n • 𝟙 A = 0`. -/
@[simp, grind =]
theorem isNTorsion_iff (n : ℤ) (A : 𝒜) : isNTorsion n A ↔ n • (𝟙 A : A ⟶ A) = 0 := Iff.rfl

/-- An object `A` is rationally torsion if `m • 𝟙 A = 0` for some nonzero integer `m`. -/
def isRationalTorsion : ObjectProperty 𝒜 := fun A ↦ ∃ m : ℤ, m ≠ 0 ∧ m • (𝟙 A : A ⟶ A) = 0

/-- Definitional unfolding of `Abelian.isRationalTorsion`. -/
lemma isRationalTorsion_def :
    (isRationalTorsion : ObjectProperty 𝒜) = fun A ↦ ∃ m : ℤ, m ≠ 0 ∧ m • (𝟙 A : A ⟶ A) = 0 := rfl

/-- An object `A` is rationally torsion iff `m • 𝟙 A = 0` for some nonzero `m : ℤ`. -/
@[simp, grind =]
theorem isRationalTorsion_iff (A : 𝒜) :
    isRationalTorsion A ↔ ∃ m : ℤ, m ≠ 0 ∧ m • (𝟙 A : A ⟶ A) = 0 := Iff.rfl

variable (𝒜) in
/-- `𝒜` has enough `ℤ`-torsion-free objects if each `A` admits an epi from a torsion-free `B`. -/
def HasEnoughTorsionFree : Prop :=
  ∀ A : 𝒜, ∃ B : 𝒜, isTorsionFree B ∧ ∃ p : B ⟶ A, Epi p

/-- Definitional unfolding of `Abelian.HasEnoughTorsionFree`. -/
lemma hasEnoughTorsionFree_def :
    HasEnoughTorsionFree 𝒜 = (∀ A : 𝒜, ∃ B : 𝒜, isTorsionFree B ∧ ∃ p : B ⟶ A, Epi p) := rfl

/-- Characterization of `HasEnoughTorsionFree 𝒜` via epimorphisms from torsion-free objects. -/
@[grind =]
theorem hasEnoughTorsionFree_iff :
    HasEnoughTorsionFree 𝒜 ↔ ∀ A : 𝒜, ∃ B : 𝒜, isTorsionFree B ∧ ∃ p : B ⟶ A, Epi p := Iff.rfl

private lemma zsmul_id_naturality {A B : 𝒜} (f : A ⟶ B) (n : ℤ) :
    (n • 𝟙 A) ≫ f = f ≫ (n • 𝟙 B) := by rw [zsmul_comp, id_comp, comp_zsmul, comp_id]

instance instIsClosedUnderIsomorphismsIsNTorsion (n : ℤ) :
    (isNTorsion n : ObjectProperty 𝒜).IsClosedUnderIsomorphisms where
  of_iso {A B} e hA := by
    rw [isNTorsion_iff] at hA ⊢
    calc n • 𝟙 B = e.inv ≫ (e.hom ≫ (n • 𝟙 B)) := by rw [← assoc, e.inv_hom_id, id_comp]
      _ = e.inv ≫ ((n • 𝟙 A) ≫ e.hom) := by rw [zsmul_id_naturality]
      _ = 0 := by rw [hA, zero_comp, comp_zero]

instance instIsClosedUnderIsomorphismsIsRationalTorsion :
    (isRationalTorsion : ObjectProperty 𝒜).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨m, hm, hA⟩ ↦ ⟨m, hm, (isNTorsion m).prop_of_iso e hA⟩

instance instIsClosedUnderIsomorphismsIsTorsionFree :
    (isTorsionFree : ObjectProperty 𝒜).IsClosedUnderIsomorphisms where
  of_iso {A B} e hA m hm := by
    have := hA m hm
    have hfac : (m • 𝟙 B) = e.inv ≫ (m • 𝟙 A) ≫ e.hom := by
      rw [zsmul_id_naturality, ← assoc, e.inv_hom_id, id_comp]
    rw [hfac]; exact mono_comp _ _

instance instContainsZeroIsNTorsion [HasZeroObject 𝒜] (n : ℤ) :
    (isNTorsion n : ObjectProperty 𝒜).ContainsZero where
  exists_zero := ⟨0, isZero_zero 𝒜, (isZero_zero 𝒜).eq_of_src _ _⟩

instance instContainsZeroIsRationalTorsion [HasZeroObject 𝒜] :
    (isRationalTorsion : ObjectProperty 𝒜).ContainsZero where
  exists_zero := ⟨0, isZero_zero 𝒜, 1, one_ne_zero, (isZero_zero 𝒜).eq_of_src _ _⟩

instance instContainsZeroIsTorsionFree [HasZeroObject 𝒜] :
    (isTorsionFree : ObjectProperty 𝒜).ContainsZero where
  exists_zero := ⟨0, isZero_zero 𝒜, fun _ _ ↦ (isZero_zero 𝒜).mono _⟩

/-- Every object is `0`-torsion: `isNTorsion 0 = ⊤`. -/
@[simp, grind =]
theorem isNTorsion_zero : (isNTorsion 0 : ObjectProperty 𝒜) = ⊤ := by
  ext A; exact ⟨fun _ ↦ trivial, fun _ ↦ zero_zsmul (𝟙 A)⟩

/-- An object is `1`-torsion iff it is a zero object: `isNTorsion 1 = IsZero`. -/
@[simp, grind =]
theorem isNTorsion_one : (isNTorsion 1 : ObjectProperty 𝒜) = IsZero (C := 𝒜) := by
  ext A; simp only [isNTorsion_iff, one_zsmul, IsZero.iff_id_eq_zero]

/-- For every nonzero integer `n`, every `n`-torsion object is rationally torsion. -/
theorem isNTorsion_le_isRationalTorsion {n : ℤ} (hn : n ≠ 0) :
    (isNTorsion n : ObjectProperty 𝒜) ≤ isRationalTorsion := fun _ hA ↦ ⟨n, hn, hA⟩

instance instIsClosedUnderSubobjectsIsNTorsion (n : ℤ) :
    (isNTorsion n : ObjectProperty 𝒜).IsClosedUnderSubobjects where
  prop_of_mono {A B} f _ hB := by
    rw [isNTorsion_iff] at hB ⊢
    rw [← cancel_mono f, zero_comp, zsmul_id_naturality, hB, comp_zero]

instance instIsClosedUnderQuotientsIsNTorsion (n : ℤ) :
    (isNTorsion n : ObjectProperty 𝒜).IsClosedUnderQuotients where
  prop_of_epi {A B} f _ hA := by
    rw [isNTorsion_iff] at hA ⊢
    rw [← cancel_epi f, comp_zero, ← zsmul_id_naturality, hA, zero_comp]

instance instIsClosedUnderSubobjectsIsRationalTorsion :
    (isRationalTorsion : ObjectProperty 𝒜).IsClosedUnderSubobjects where
  prop_of_mono f _ := fun ⟨m, hm, hB⟩ ↦ ⟨m, hm, (isNTorsion m).prop_of_mono f hB⟩

instance instIsClosedUnderQuotientsIsRationalTorsion :
    (isRationalTorsion : ObjectProperty 𝒜).IsClosedUnderQuotients where
  prop_of_epi f _ := fun ⟨m, hm, hA⟩ ↦ ⟨m, hm, (isNTorsion m).prop_of_epi f hA⟩

instance instIsClosedUnderSubobjectsIsTorsionFree :
    (isTorsionFree : ObjectProperty 𝒜).IsClosedUnderSubobjects where
  prop_of_mono {A B} f _ hB m hm := by
    have := hB m hm; exact mono_of_mono_fac (zsmul_id_naturality f m)

/-- Binary biproduct characterization for `isNTorsion n`. -/
theorem isNTorsion_biprod_iff (n : ℤ) (A B : 𝒜) [HasBinaryBiproduct A B] :
    isNTorsion n (A ⊞ B) ↔ isNTorsion n A ∧ isNTorsion n B := by
  refine ⟨fun h ↦ ⟨(isNTorsion n).prop_of_mono biprod.inl h,
      (isNTorsion n).prop_of_mono biprod.inr h⟩, fun ⟨hA, hB⟩ ↦ ?_⟩
  rw [isNTorsion_iff] at hA hB ⊢
  refine biprod.hom_ext' _ _ ?_ ?_
  · rw [← zsmul_id_naturality, hA, zero_comp, comp_zero]
  · rw [← zsmul_id_naturality, hB, zero_comp, comp_zero]

/-- Biproduct characterization for `isNTorsion n`. -/
theorem isNTorsion_biproduct_iff (n : ℤ) {J : Type*} (f : J → 𝒜) [HasBiproduct f] :
    isNTorsion n (⨁ f) ↔ ∀ j : J, isNTorsion n (f j) := by
  refine ⟨fun h j ↦ (isNTorsion n).prop_of_mono (biproduct.ι f j) h, fun h ↦ ?_⟩
  rw [isNTorsion_iff]; refine biproduct.hom_ext' _ _ fun j ↦ ?_
  rw [← zsmul_id_naturality, (isNTorsion_iff n (f j)).mp (h j), zero_comp, comp_zero]

/-- Binary biproduct characterization for `isRationalTorsion`. -/
theorem isRationalTorsion_biprod_iff (A B : 𝒜) [HasBinaryBiproduct A B] :
    isRationalTorsion (A ⊞ B) ↔ isRationalTorsion A ∧ isRationalTorsion B := by
  refine ⟨fun h ↦ ⟨isRationalTorsion.prop_of_mono biprod.inl h,
      isRationalTorsion.prop_of_mono biprod.inr h⟩,
    fun ⟨⟨m₁, hm₁, hA⟩, ⟨m₂, hm₂, hB⟩⟩ ↦ ⟨m₁ * m₂, mul_ne_zero hm₁ hm₂, ?_⟩⟩
  refine (isNTorsion_biprod_iff (m₁ * m₂) A B).mpr ⟨?_, ?_⟩
  · rw [isNTorsion_iff, mul_comm, mul_zsmul, hA, zsmul_zero]
  · rw [isNTorsion_iff, mul_zsmul, hB, zsmul_zero]

/-- Binary biproduct characterization for `isTorsionFree`. -/
theorem isTorsionFree_biprod_iff (A B : 𝒜) [HasBinaryBiproduct A B] :
    isTorsionFree (A ⊞ B) ↔ isTorsionFree A ∧ isTorsionFree B := by
  refine ⟨fun h ↦ ⟨isTorsionFree.prop_of_mono biprod.inl h,
      isTorsionFree.prop_of_mono biprod.inr h⟩, fun ⟨hA, hB⟩ m hm ↦ ?_⟩
  have := hA m hm; have := hB m hm
  rw [mono_iff_cancel_zero]; intro Z u hu
  refine biprod.hom_ext _ _ ?_ ?_
  · rw [zero_comp, ← cancel_mono (m • 𝟙 A), zero_comp, assoc, ← zsmul_id_naturality, ← assoc, hu,
      zero_comp]
  · rw [zero_comp, ← cancel_mono (m • 𝟙 B), zero_comp, assoc, ← zsmul_id_naturality, ← assoc, hu,
      zero_comp]

/-- Biproduct characterization for `isTorsionFree`. -/
theorem isTorsionFree_biproduct_iff {J : Type*} (f : J → 𝒜) [HasBiproduct f] :
    isTorsionFree (⨁ f) ↔ ∀ j : J, isTorsionFree (f j) := by
  refine ⟨fun h j ↦ isTorsionFree.prop_of_mono (biproduct.ι f j) h, fun h m hm ↦ ?_⟩
  rw [mono_iff_cancel_zero]; intro Z u hu
  refine biproduct.hom_ext _ _ fun j ↦ ?_
  have := h j m hm
  rw [zero_comp, ← cancel_mono (m • 𝟙 (f j)), zero_comp, assoc, ← zsmul_id_naturality, ← assoc, hu,
    zero_comp]

/-- **Hom-orthogonality**: every morphism from a rationally torsion object to a `ℤ`-torsion-free
object vanishes. -/
theorem isZero_hom_of_isRationalTorsion_of_isTorsionFree {T F : 𝒜}
    (hT : isRationalTorsion T) (hF : isTorsionFree F) (f : T ⟶ F) : f = 0 := by
  obtain ⟨m, hm, hmT⟩ := hT; have := hF m hm
  rw [← cancel_mono (m • 𝟙 F), zero_comp, ← zsmul_id_naturality, hmT, zero_comp]

end PreadditiveZTorsion

section AbelianZTorsion

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

/-- In any abelian category, `isTorsionFree` is closed under extensions in short exact sequences. -/
instance instIsClosedUnderExtensionsIsTorsionFree :
    (isTorsionFree : ObjectProperty 𝒜).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hS h₁ h₃ m hm := by
    have := h₁ m hm; have := h₃ m hm; have := hS.mono_f
    rw [mono_iff_cancel_zero]; intro Z u hu
    have hug : u ≫ S.g = 0 := by
      rw [← cancel_mono (m • 𝟙 S.X₃), zero_comp, assoc, ← zsmul_id_naturality, ← assoc, hu,
        zero_comp]
    obtain ⟨v, hv⟩ := KernelFork.IsLimit.lift' hS.fIsKernel u hug
    have hv' : v ≫ S.f = u := hv
    have hv0 : v ≫ (m • 𝟙 S.X₁) = 0 := by
      rw [← cancel_mono S.f, zero_comp, assoc, zsmul_id_naturality S.f m, ← assoc, hv', hu]
    have hvzero : v = 0 := (cancel_mono (m • 𝟙 S.X₁)).mp (hv0.trans (zero_comp).symm)
    rw [← hv', hvzero, zero_comp]

/-- The mod-`n` cokernel endofunctor `A ↦ cokernel (n • 𝟙 A)` on an abelian category `𝒜`. -/
noncomputable def modNFunctor (n : ℤ) : 𝒜 ⥤ 𝒜 where
  obj A := cokernel (n • (𝟙 A : A ⟶ A))
  map {A B} f := cokernel.desc (n • 𝟙 A) (f ≫ cokernel.π (n • 𝟙 B)) (by
    rw [← assoc, zsmul_id_naturality, assoc, cokernel.condition, comp_zero])
  map_id A := (cancel_epi (cokernel.π (n • 𝟙 A))).mp (by rw [cokernel.π_desc, id_comp, comp_id])
  map_comp {A B C} f g := (cancel_epi (cokernel.π (n • 𝟙 A))).mp (by
    rw [cokernel.π_desc, ← assoc (cokernel.π (n • 𝟙 A)), cokernel.π_desc,
      assoc f (cokernel.π (n • 𝟙 B)), cokernel.π_desc, assoc])

/-- Object formula for `modNFunctor n`. -/
@[simp, grind =]
lemma modNFunctor_obj (n : ℤ) (A : 𝒜) :
    (modNFunctor n).obj A = cokernel (n • (𝟙 A : A ⟶ A)) := rfl

/-- Compatibility of `modNFunctor n` with `cokernel.π`. -/
@[reassoc (attr := simp)]
lemma cokernel_π_comp_modNFunctor_map (n : ℤ) {A B : 𝒜} (f : A ⟶ B) :
    cokernel.π (n • 𝟙 A) ≫ (modNFunctor n).map f = f ≫ cokernel.π (n • 𝟙 B) :=
  cokernel.π_desc _ _ _

/-- Every value `(modNFunctor n).obj A` is `n`-torsion. -/
theorem isNTorsion_modNFunctor_obj (n : ℤ) (A : 𝒜) : isNTorsion n ((modNFunctor n).obj A) := by
  rw [isNTorsion_iff, modNFunctor_obj]; apply (cancel_epi (cokernel.π (n • 𝟙 A))).mp
  rw [comp_zero, ← zsmul_id_naturality, cokernel.condition]

/-- The lifted mod-`n` functor `𝒜 ⥤ (isNTorsion (𝒜 := 𝒜) n).FullSubcategory`. -/
noncomputable def modNTorsionFunctor (n : ℤ) : 𝒜 ⥤ (isNTorsion (𝒜 := 𝒜) n).FullSubcategory :=
  (isNTorsion (𝒜 := 𝒜) n).lift (modNFunctor n) (isNTorsion_modNFunctor_obj n)

@[simp, grind =]
lemma modNTorsionFunctor_obj_obj (n : ℤ) (A : 𝒜) :
    ((modNTorsionFunctor n).obj A).obj = cokernel (n • (𝟙 A : A ⟶ A)) := rfl

@[simp, grind =]
lemma modNTorsionFunctor_map_hom (n : ℤ) {A B : 𝒜} (f : A ⟶ B) :
    ((modNTorsionFunctor n).map f).hom = (modNFunctor n).map f := rfl

/-- Canonical projection `A ⟶ ((modNTorsionFunctor n).obj A).obj` onto `cokernel (n • 𝟙 A)`. -/
noncomputable def modNFunctorπ (n : ℤ) (A : 𝒜) : A ⟶ ((modNTorsionFunctor n).obj A).obj :=
  cokernel.π (n • 𝟙 A)

instance instEpiModNFunctorπ (n : ℤ) (A : 𝒜) : Epi (modNFunctorπ n A) :=
  inferInstanceAs (Epi (cokernel.π (n • 𝟙 A)))

/-- Universal descent `((modNTorsionFunctor n).obj A).obj ⟶ B` for morphisms annihilating
`n • 𝟙 A`. -/
noncomputable def modNFunctorDesc (n : ℤ) {A B : 𝒜} (f : A ⟶ B) (hf : (n • 𝟙 A) ≫ f = 0) :
    ((modNTorsionFunctor n).obj A).obj ⟶ B := cokernel.desc (n • 𝟙 A) f hf

@[reassoc (attr := simp)]
lemma modNFunctorπ_desc (n : ℤ) {A B : 𝒜} (f : A ⟶ B) (hf : (n • 𝟙 A) ≫ f = 0) :
    modNFunctorπ n A ≫ modNFunctorDesc n f hf = f := cokernel.π_desc _ _ _

@[reassoc]
lemma modNFunctorπ_comp_map_hom (n : ℤ) {A B : 𝒜} (f : A ⟶ B) :
    modNFunctorπ n A ≫ ((modNTorsionFunctor n).map f).hom = f ≫ modNFunctorπ n B :=
  cokernel.π_desc _ _ _

/-- Canonical Hom-equivalence `((modNTorsionFunctor n).obj A ⟶ M) ≃ (A ⟶ (isNTorsion n).ι.obj M)`
induced by the universal property of `cokernel (n • 𝟙 A)`. -/
noncomputable def modNTorsionHomEquiv (n : ℤ) (A : 𝒜)
    (M : (isNTorsion (𝒜 := 𝒜) n).FullSubcategory) :
    ((modNTorsionFunctor n).obj A ⟶ M) ≃ (A ⟶ (isNTorsion n).ι.obj M) where
  toFun g := modNFunctorπ n A ≫ g.hom
  invFun f := ObjectProperty.homMk (modNFunctorDesc n f (by
    have hM : n • 𝟙 ((isNTorsion n).ι.obj M) = 0 := M.property
    rw [zsmul_id_naturality f, hM, comp_zero]))
  left_inv g := ObjectProperty.hom_ext _
    ((cancel_epi (modNFunctorπ n A)).mp (modNFunctorπ_desc _ _ _))
  right_inv f := modNFunctorπ_desc _ _ _

lemma modNTorsionHomEquiv_apply (n : ℤ) (A : 𝒜) (M : (isNTorsion (𝒜 := 𝒜) n).FullSubcategory)
    (g : (modNTorsionFunctor n).obj A ⟶ M) :
    modNTorsionHomEquiv n A M g = modNFunctorπ n A ≫ g.hom := rfl

lemma modNTorsionHomEquiv_symm_apply_hom (n : ℤ) (A : 𝒜)
    (M : (isNTorsion (𝒜 := 𝒜) n).FullSubcategory) (f : A ⟶ (isNTorsion n).ι.obj M) :
    ((modNTorsionHomEquiv n A M).symm f).hom = modNFunctorDesc n f (by
      have hM : n • 𝟙 ((isNTorsion n).ι.obj M) = 0 := M.property
      rw [zsmul_id_naturality f, hM, comp_zero]) := rfl

/-- The reflection adjunction `modNTorsionFunctor n ⊣ (isNTorsion n).ι`. -/
noncomputable def modNTorsionAdjunction (n : ℤ) :
    modNTorsionFunctor (𝒜 := 𝒜) n ⊣ (isNTorsion (𝒜 := 𝒜) n).ι :=
  Adjunction.mkOfHomEquiv
    { homEquiv := modNTorsionHomEquiv n
      homEquiv_naturality_left_symm := fun {A' A M} f g ↦ ObjectProperty.hom_ext _
        ((cancel_epi (modNFunctorπ n A')).mp (by
          rw [modNTorsionHomEquiv_symm_apply_hom, ObjectProperty.FullSubcategory.comp_hom,
            modNTorsionHomEquiv_symm_apply_hom, modNFunctorπ_comp_map_hom_assoc,
            modNFunctorπ_desc, modNFunctorπ_desc]))
      homEquiv_naturality_right := fun {A M N} g h ↦ by
        rw [modNTorsionHomEquiv_apply, modNTorsionHomEquiv_apply,
          ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.ι_map, assoc] }

/-- Unit component of `modNTorsionAdjunction n` at `A : 𝒜` is `modNFunctorπ n A`. -/
@[simp, grind =]
lemma modNTorsionAdjunction_unit_app (n : ℤ) (A : 𝒜) :
    (modNTorsionAdjunction n).unit.app A = modNFunctorπ n A := by
  change modNTorsionHomEquiv n A ((modNTorsionFunctor n).obj A) (𝟙 _) = modNFunctorπ n A
  rw [modNTorsionHomEquiv_apply, ObjectProperty.FullSubcategory.id_hom, comp_id]

/-- Underlying morphism of the counit component of `modNTorsionAdjunction n`. -/
@[simp, grind =]
lemma modNTorsionAdjunction_counit_app_hom (n : ℤ) (M : (isNTorsion (𝒜 := 𝒜) n).FullSubcategory) :
    ((modNTorsionAdjunction n).counit.app M).hom = modNFunctorDesc n (𝟙 M.obj)
      (by have hM : n • 𝟙 M.obj = 0 := M.property; rw [hM, zero_comp]) := rfl

/-- The counit of `modNTorsionAdjunction n` is a natural isomorphism. -/
instance instIsIsoCounitModNTorsionAdjunction (n : ℤ) :
    IsIso (modNTorsionAdjunction (𝒜 := 𝒜) n).counit := by
  have : ∀ M : (isNTorsion (𝒜 := 𝒜) n).FullSubcategory,
      IsIso ((modNTorsionAdjunction (𝒜 := 𝒜) n).counit.app M) := fun M ↦ by
    refine ⟨⟨ObjectProperty.homMk (modNFunctorπ n M.obj), ?_, ?_⟩⟩
    · apply ObjectProperty.hom_ext; apply (cancel_epi (modNFunctorπ n M.obj)).mp
      change modNFunctorπ n M.obj ≫ (((modNTorsionAdjunction n).counit.app M).hom ≫
        modNFunctorπ n M.obj) = modNFunctorπ n M.obj ≫ 𝟙 _
      rw [modNTorsionAdjunction_counit_app_hom, modNFunctorπ_desc_assoc, id_comp, comp_id]
    · apply ObjectProperty.hom_ext
      change modNFunctorπ n M.obj ≫ ((modNTorsionAdjunction n).counit.app M).hom = 𝟙 M.obj
      rw [modNTorsionAdjunction_counit_app_hom, modNFunctorπ_desc]
  exact NatIso.isIso_of_isIso_app _

/-- Canonical counit isomorphism `(modNTorsionFunctor n).obj ((isNTorsion n).ι.obj M) ≅ M` for
every `n`-torsion object `M`. -/
noncomputable def modNTorsionCounitIso (n : ℤ) (M : (isNTorsion (𝒜 := 𝒜) n).FullSubcategory) :
    (modNTorsionFunctor n).obj ((isNTorsion n).ι.obj M) ≅ M :=
  asIso ((modNTorsionAdjunction n).counit.app M)

@[simp, grind =]
lemma modNTorsionCounitIso_hom (n : ℤ) (M : (isNTorsion (𝒜 := 𝒜) n).FullSubcategory) :
    (modNTorsionCounitIso n M).hom = (modNTorsionAdjunction n).counit.app M := rfl

/-- Transport of a Dickson torsion pair `(T, F)` along an equivalence `e : 𝒜 ≌ ℬ`. -/
theorem IsDicksonTorsionPair.ofEquivalence {ℬ : Type u'} [Category.{v'} ℬ] [Abelian ℬ]
    (e : 𝒜 ≌ ℬ) {T F : ObjectProperty 𝒜} (hTF : IsDicksonTorsionPair T F) :
    IsDicksonTorsionPair (T.inverseImage e.inverse) (F.inverseImage e.inverse) := by
  have := hTF.closedUnderIsomorphisms_left; have := hTF.closedUnderIsomorphisms_right
  refine IsDicksonTorsionPair.of_exists_shortExact (fun X Y φ hX hY ↦ ?_) (fun B ↦ ?_)
  · apply e.inverse.map_injective; rw [e.inverse.map_zero]
    exact hTF.hom_eq_zero (e.inverse.map φ) hX hY
  · let S := hTF.decompShortComplex (e.inverse.obj B)
    have hSe : (S.map e.functor).ShortExact :=
      (hTF.shortExact_decompShortComplex (e.inverse.obj B)).map_of_exact e.functor
    let cB : (S.map e.functor).X₂ ≅ B := e.counitIso.app B
    let f' : (S.map e.functor).X₁ ⟶ B := (S.map e.functor).f ≫ cB.hom
    let g' : B ⟶ (S.map e.functor).X₃ := cB.inv ≫ (S.map e.functor).g
    have hw : f' ≫ g' = 0 := by
      dsimp only [f', g']; rw [assoc, cB.hom_inv_id_assoc, (S.map e.functor).zero]
    let S' : ShortComplex ℬ := ShortComplex.mk f' g' hw
    have hS' : S'.ShortExact := ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk (S₁ := S.map e.functor) (S₂ := S') (Iso.refl _) cB (Iso.refl _)
        (by dsimp [S', f']; rw [id_comp]) (by dsimp [S', g']; rw [comp_id, cB.hom_inv_id_assoc]))
      hSe
    exact ⟨S'.X₁, S'.X₃, S'.f, S'.g, S'.zero, hS',
      T.prop_of_iso (e.unitIso.app S.X₁) (hTF.prop_torsionObj (e.inverse.obj B)),
      F.prop_of_iso (e.unitIso.app S.X₃) (hTF.prop_torsionFreeObj (e.inverse.obj B))⟩

end AbelianZTorsion

section ModuleCatIntAgreement

/-- On `ModuleCat.{u} ℤ`, categorical `isTorsionFree` coincides with
`ModuleCat.intTorsionFreeClass`. -/
theorem isTorsionFree_moduleCat_int_eq :
    (isTorsionFree : ObjectProperty (ModuleCat.{u} ℤ)) = ModuleCat.intTorsionFreeClass.{u} := by
  ext M; rw [isTorsionFree_iff, ModuleCat.mem_intTorsionFreeClass_iff]
  refine ⟨fun h y m hm hmy ↦ ?_, fun h m hm ↦ ?_⟩
  · apply (ModuleCat.mono_iff_injective (m • 𝟙 M)).mp (h m hm)
    change m • y = m • (0 : M); rw [hmy, zsmul_zero]
  · rw [ModuleCat.mono_iff_injective]; intro x y hxy
    have hdiff : m • (x - y) = 0 := by rw [zsmul_sub]; exact sub_eq_zero.mpr hxy
    exact sub_eq_zero.mp (h (x - y) m hm hdiff)

/-- On `ModuleCat.{u} ℤ`, `isTorsionFree M` is equivalent to `NoZeroSMulDivisors ℤ M`. -/
theorem isTorsionFree_moduleCat_int_iff_noZeroSMulDivisors (M : ModuleCat.{u} ℤ) :
    isTorsionFree M ↔ NoZeroSMulDivisors ℤ M := by
  rw [isTorsionFree_moduleCat_int_eq, ModuleCat.mem_intTorsionFreeClass_iff]
  refine ⟨fun h ↦ ⟨fun {m y} hmy ↦ ?_⟩,
    fun h y m hm hmy ↦ (eq_zero_or_eq_zero_of_smul_eq_zero hmy).resolve_left hm⟩
  by_cases hm : m = 0
  · exact Or.inl hm
  · exact Or.inr (h y m hm hmy)

/-- `ModuleCat.{u} ℤ` has enough `ℤ`-torsion-free objects via free `ℤ`-modules `M →₀ ℤ`. -/
theorem hasEnoughTorsionFree_moduleCat_int : HasEnoughTorsionFree (ModuleCat.{u} ℤ) := fun M ↦ by
  let F : ModuleCat.{u} ℤ := ModuleCat.of ℤ (M →₀ ℤ)
  have hF : isTorsionFree F := by
    rw [isTorsionFree_moduleCat_int_eq, ModuleCat.mem_intTorsionFreeClass_iff]
    intro f m hm hmf; ext x
    have hx : m * f x = 0 := by change (m • f) x = 0; rw [hmf]; rfl
    exact (mul_eq_zero.mp hx).resolve_left hm
  let p : F ⟶ M := ModuleCat.ofHom (Finsupp.linearCombination ℤ (id : M → M))
  have hp : Epi p := (ModuleCat.epi_iff_surjective p).mpr fun x ↦ ⟨Finsupp.single x 1, by
    change (Finsupp.linearCombination ℤ (id : M → M)) (Finsupp.single x 1) = x
    simp only [Finsupp.linearCombination_single, id_eq]
    exact @one_smul ℤ M _ M.isModule.toMulAction x⟩
  exact ⟨F, hF, p, hp⟩

end ModuleCatIntAgreement

end Abelian

/-! ### Section 2: Happel–Reiten–Smalø (HRS) torsion-pair tilt of a `t`-structure -/

namespace Triangulated.TStructure

section HRSTilt

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] [CategoryTheory.IsTriangulated C]

private lemma isIso_heartCohomology₀_map₂_of_isZero₁ (t : TStructure C) {T : Triangle C}
    (hT : T ∈ distTriang C) (h₁ : IsZero (t.heartCohomology₀.obj T.obj₁))
    (h₁' : IsZero (t.heartCohomology₀.obj (T.obj₁⟦(1 : ℤ)⟧))) :
    IsIso (t.heartCohomology₀.map T.mor₂) := by
  have hex₂ : (ShortComplex.mk (t.heartCohomology₀.map T.mor₁) (t.heartCohomology₀.map T.mor₂)
      (by rw [← Functor.map_comp, comp_distTriang_mor_zero₁₂ _ hT, Functor.map_zero])).Exact :=
    t.heartCohomology₀.map_distinguished_exact T hT
  have hex₃ : (ShortComplex.mk (t.heartCohomology₀.map T.mor₂) (t.heartCohomology₀.map T.mor₃)
      (by rw [← Functor.map_comp, comp_distTriang_mor_zero₂₃ _ hT, Functor.map_zero])).Exact :=
    t.heartCohomology₀.map_distinguished_exact _ (rot_of_distTriang T hT)
  have : Mono (t.heartCohomology₀.map T.mor₂) :=
    (ShortComplex.exact_iff_mono _ (h₁.eq_of_src _ _)).mp hex₂
  have : Epi (t.heartCohomology₀.map T.mor₂) :=
    (ShortComplex.exact_iff_epi _ (h₁'.eq_of_tgt _ _)).mp hex₃
  exact isIso_of_mono_of_epi _

private lemma isIso_heartCohomology₀_map₁_of_isZero₃ (t : TStructure C) {T : Triangle C}
    (hT : T ∈ distTriang C) (h₃ : IsZero (t.heartCohomology₀.obj T.obj₃))
    (h₃' : IsZero (t.heartCohomology₀.obj (T.obj₃⟦(-1 : ℤ)⟧))) :
    IsIso (t.heartCohomology₀.map T.mor₁) :=
  t.isIso_heartCohomology₀_map₂_of_isZero₁ (inv_rot_of_distTriang T hT) h₃'
    (h₃.of_iso (t.heartCohomology₀.mapIso (shiftNegShift T.obj₃ (1 : ℤ))))

private lemma cohomologicalTilt_exists_triangle_zero (t : TStructure C)
    (T F : ObjectProperty t.heart.FullSubcategory) (hTF : Abelian.IsDicksonTorsionPair T F)
    (B : C) :
    ∃ (U V : C) (_ : t.IsLE U 0) (_ : T (t.heartCohomology₀.obj U))
      (_ : t.IsGE V 0) (_ : F (t.heartCohomology₀.obj V))
      (f : U ⟶ B) (g : B ⟶ V) (h : V ⟶ U⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang C := by
  have := hTF.closedUnderIsomorphisms_left; have := hTF.closedUnderIsomorphisms_right
  let B₀ : C := (t.truncLE 0).obj B
  let H : t.heart.FullSubcategory := t.heartCohomology₀.obj B
  let S := hTF.decompShortComplex H
  obtain ⟨δ, hTdec⟩ := (t.heart_shortExact_iff_exists_distTriang S).1
    (hTF.shortExact_decompShortComplex H)
  obtain ⟨U, u, wU, hTU⟩ := distinguished_cocone_triangle₁ ((t.truncGEπ 0).app B₀ ≫ S.g.hom)
  let o₁ := someOctahedron' rfl (t.triangleLTGE_distinguished 0 B₀) hTdec hTU
  have hLT_le : t.IsLE ((t.truncLT 0).obj B₀) (-1) := t.isLE_truncLT_obj B₀ 0 (-1) (by lia)
  have hU_le : t.IsLE U 0 := t.isLE₂ _ o₁.mem 0
    (by dsimp; exact t.isLE_of_le _ (-1) 0 (by lia)) (((t.mem_heart_iff S.X₁.obj).1 S.X₁.2).1)
  have hLT_sh_le : t.IsLE (((t.truncLT 0).obj B₀)⟦(1 : ℤ)⟧) (-1) := by
    have := t.isLE_shift ((t.truncLT 0).obj B₀) (-1) 1 (-2) (by lia)
    exact t.isLE_of_le _ (-2) (-1) (by lia)
  have hisoU : IsIso (t.heartCohomology₀.map o₁.m₃) :=
    t.isIso_heartCohomology₀_map₂_of_isZero₁ o₁.mem
      (t.isZero_heartCohomology₀_obj_of_isLE ((t.truncLT 0).obj B₀))
      (t.isZero_heartCohomology₀_obj_of_isLE (((t.truncLT 0).obj B₀)⟦(1 : ℤ)⟧))
  have hUT : T (t.heartCohomology₀.obj U) :=
    T.prop_of_iso ((@asIso _ _ _ _ _ hisoU) ≪≫ t.ιCompHeartCohomology₀Iso.app S.X₁).symm
      (hTF.prop_torsionObj H)
  obtain ⟨V, v, wV, hTV⟩ := distinguished_cocone_triangle (u ≫ (t.truncLEι 0).app B)
  let o₂ := someOctahedron rfl hTU (t.triangleLEGT_distinguished 0 B) hTV
  have hGT_ge : t.IsGE ((t.truncGT 0).obj B) 1 := t.isGE_truncGT_obj B 0 1 (by lia)
  have hV_ge : t.IsGE V 0 := t.isGE₂ _ o₂.mem 0 (((t.mem_heart_iff S.X₃.obj).1 S.X₃.2).2)
    (by dsimp; exact t.isGE_of_ge _ 0 1 (by lia))
  have hGT_sh_ge : t.IsGE (((t.truncGT 0).obj B)⟦(-1 : ℤ)⟧) 1 := by
    have := t.isGE_shift ((t.truncGT 0).obj B) 1 (-1) 2 (by lia)
    exact t.isGE_of_ge _ 1 2 (by lia)
  have hisoV : IsIso (t.heartCohomology₀.map o₂.m₁) :=
    t.isIso_heartCohomology₀_map₁_of_isZero₃ o₂.mem
      (t.isZero_heartCohomology₀_obj_of_isGE ((t.truncGT 0).obj B))
      (t.isZero_heartCohomology₀_obj_of_isGE (((t.truncGT 0).obj B)⟦(-1 : ℤ)⟧))
  have hVF : F (t.heartCohomology₀.obj V) :=
    F.prop_of_iso ((t.ιCompHeartCohomology₀Iso.app S.X₃).symm ≪≫ (@asIso _ _ _ _ _ hisoV))
      (hTF.prop_torsionFreeObj H)
  exact ⟨U, V, hU_le, hUT, hV_ge, hVF, u ≫ (t.truncLEι 0).app B, v, wV, hTV⟩

/-- **Happel–Reiten–Smalø (HRS) tilt** of a `t`-structure `t` with respect to a Dickson torsion pair
`(T, F)` on `t.heart.FullSubcategory` (cohomological convention):
- `(t.cohomologicalTilt T F hTF).le n X ↔ t.IsLE X (n + 1) ∧ T ((t.heartCohomology (n + 1)).obj X)`,
- `(t.cohomologicalTilt T F hTF).ge n X ↔ t.IsGE X n ∧ F ((t.heartCohomology n).obj X)`. -/
noncomputable def cohomologicalTilt (t : TStructure C)
    (T F : ObjectProperty t.heart.FullSubcategory) (hTF : Abelian.IsDicksonTorsionPair T F) :
    TStructure C where
  le n X := t.IsLE X (n + 1) ∧ T ((t.heartCohomology (n + 1)).obj X)
  ge n X := t.IsGE X n ∧ F ((t.heartCohomology n).obj X)
  le_isClosedUnderIsomorphisms n := ⟨fun e ⟨_, hT⟩ ↦
    have := hTF.closedUnderIsomorphisms_left
    ⟨t.isLE_of_iso e (n + 1), T.prop_of_iso ((t.heartCohomology (n + 1)).mapIso e) hT⟩⟩
  ge_isClosedUnderIsomorphisms n := ⟨fun e ⟨_, hF⟩ ↦
    have := hTF.closedUnderIsomorphisms_right
    ⟨t.isGE_of_iso e n, F.prop_of_iso ((t.heartCohomology n).mapIso e) hF⟩⟩
  le_shift n a n' _ X := fun ⟨_, hT⟩ ↦ by
    have := hTF.closedUnderIsomorphisms_left
    exact ⟨t.isLE_shift X (n + 1) a (n' + 1) (by lia), T.prop_of_iso
      (t.heartCohomology₀.mapIso ((shiftFunctorAdd' C a (n' + 1) (n + 1) (by lia)).symm.app X)).symm
      hT⟩
  ge_shift n a n' h X := fun ⟨_, hF⟩ ↦ by
    have := hTF.closedUnderIsomorphisms_right
    exact ⟨t.isGE_shift X n a n' h, F.prop_of_iso
      (t.heartCohomology₀.mapIso ((shiftFunctorAdd' C a n' n h).symm.app X)).symm hF⟩
  zero' X Y f := fun ⟨hXle, hXT⟩ ⟨_, hYF⟩ ↦ by
    have := hTF.closedUnderIsomorphisms_left; have := hTF.closedUnderIsomorphisms_right
    have : t.IsLE X 1 := by simpa using hXle
    apply (shiftFunctor C (1 : ℤ)).map_injective; rw [Functor.map_zero]
    let X' := X⟦(1 : ℤ)⟧; let Y' := Y⟦(1 : ℤ)⟧
    have : t.IsLE X' 0 := t.isLE_shift X 1 1 0 (by lia)
    have : t.IsGE Y' 0 := t.isGE_shift Y 1 1 0 (by lia)
    let X'H : t.heart.FullSubcategory :=
      ⟨(t.truncGE 0).obj X', (t.mem_heart_iff _).2 ⟨inferInstance, inferInstance⟩⟩
    let Y'H : t.heart.FullSubcategory :=
      ⟨(t.truncLE 0).obj Y', (t.mem_heart_iff _).2 ⟨inferInstance, inferInstance⟩⟩
    have hX'T : T X'H := T.prop_of_iso
      (t.heart.isoMk ((t.truncGE 0).mapIso (asIso ((t.truncLEι 0).app X'))))
      (by simpa [TStructure.heartCohomology_obj] using hXT)
    have hY'F : F Y'H := F.prop_of_iso (t.heartCohomology₀IsoLE.app Y' ≪≫
        t.heart.isoMk ((t.truncLE 0).mapIso (asIso ((t.truncGEπ 0).app Y')).symm))
      (by simpa [TStructure.heartCohomology_obj] using hYF)
    let f' : X' ⟶ Y' := f⟦(1 : ℤ)⟧'; let g := t.liftTruncLE f' 0; let d := t.descTruncGE g 0
    have hd : d = 0 :=
      t.heart.ι.congr_map (hTF.hom_eq_zero (ObjectProperty.homMk d : X'H ⟶ Y'H) hX'T hY'F)
    calc f' = g ≫ (t.truncLEι 0).app Y' := (t.liftTruncLE_ι f' 0).symm
      _ = ((t.truncGEπ 0).app X' ≫ d) ≫ (t.truncLEι 0).app Y' := by rw [t.π_descTruncGE g 0]
      _ = 0 := by rw [hd, comp_zero, zero_comp]
  le_zero_le X := fun ⟨hLE, _⟩ ↦ by
    have : t.IsLE X 1 := by simpa using hLE
    have : t.IsLE (X⟦(2 : ℤ)⟧) (-1) := t.isLE_shift X 1 2 (-1) (by lia)
    refine ⟨t.isLE_of_le X 1 2 (by lia), ?_⟩
    rw [← hTF.leftOrthogonal_eq]
    exact F.leftOrthogonal_of_isZero (t.isZero_heartCohomology₀_obj_of_isLE (X⟦(2 : ℤ)⟧))
  ge_one_le X := fun ⟨_, _⟩ ↦ by
    have : t.IsGE (X⟦(0 : ℤ)⟧) 1 := t.isGE_shift X 1 0 1 (by lia)
    refine ⟨t.isGE_of_ge X 0 1 (by lia), ?_⟩
    rw [← hTF.rightOrthogonal_eq]
    exact T.rightOrthogonal_of_isZero (t.isZero_heartCohomology₀_obj_of_isGE (X⟦(0 : ℤ)⟧))
  exists_triangle_zero_one A := by
    have := hTF.closedUnderIsomorphisms_left; have := hTF.closedUnderIsomorphisms_right
    obtain ⟨U, V, hUle, hUT, hVge, hVF, f, g, h, hT⟩ :=
      t.cohomologicalTilt_exists_triangle_zero T F hTF (A⟦(1 : ℤ)⟧)
    let Tsh := (Triangle.shiftFunctor C (-1 : ℤ)).obj (Triangle.mk f g h)
    let eA : Tsh.obj₂ ≅ A := (shiftEquiv C (1 : ℤ)).unitIso.symm.app A
    have hTsh : Tsh ∈ distTriang C := Triangle.shift_distinguished _ hT (-1)
    have hT' : Triangle.mk (Tsh.mor₁ ≫ eA.hom) (eA.inv ≫ Tsh.mor₂) Tsh.mor₃ ∈ distTriang C :=
      isomorphic_distinguished _ hTsh _ (Triangle.isoMk _ _ (Iso.refl _) eA.symm (Iso.refl _)
        (by dsimp only [Triangle.mk_mor₁, Iso.refl_hom, Iso.symm_hom]
            rw [id_comp, assoc, eA.hom_inv_id, comp_id])
        (by dsimp only [Triangle.mk_mor₂, Iso.refl_hom, Iso.symm_hom]; rw [comp_id])
        (by dsimp only [Triangle.mk_mor₃, Iso.refl_hom]; rw [Functor.map_id, comp_id, id_comp]))
    refine ⟨U⟦(-1 : ℤ)⟧, V⟦(-1 : ℤ)⟧,
      ⟨t.isLE_shift U 0 (-1) 1 (by lia),
        T.prop_of_iso (t.heartCohomology₀.mapIso (shiftNegShift U (1 : ℤ))).symm hUT⟩,
      ⟨t.isGE_shift V 0 (-1) 1 (by lia),
        F.prop_of_iso (t.heartCohomology₀.mapIso (shiftNegShift V (1 : ℤ))).symm hVF⟩,
      Tsh.mor₁ ≫ eA.hom, eA.inv ≫ Tsh.mor₂, Tsh.mor₃, hT'⟩

/-- Characterization of `(t.cohomologicalTilt T F hTF).IsLE X n`. -/
@[simp, grind =]
theorem isLE_cohomologicalTilt_iff (t : TStructure C)
    (T F : ObjectProperty t.heart.FullSubcategory) (hTF : Abelian.IsDicksonTorsionPair T F)
    (X : C) (n : ℤ) : (t.cohomologicalTilt T F hTF).IsLE X n ↔
      t.IsLE X (n + 1) ∧ T ((t.heartCohomology (n + 1)).obj X) :=
  (t.cohomologicalTilt T F hTF).le_iff_isLE X n |>.symm

/-- Characterization of `(t.cohomologicalTilt T F hTF).IsGE X n`. -/
@[simp, grind =]
theorem isGE_cohomologicalTilt_iff (t : TStructure C)
    (T F : ObjectProperty t.heart.FullSubcategory) (hTF : Abelian.IsDicksonTorsionPair T F)
    (X : C) (n : ℤ) : (t.cohomologicalTilt T F hTF).IsGE X n ↔
      t.IsGE X n ∧ F ((t.heartCohomology n).obj X) :=
  (t.cohomologicalTilt T F hTF).ge_iff_isGE X n |>.symm

/-- Characterization of the heart of the HRS tilt `t.cohomologicalTilt T F hTF`. -/
@[simp, grind =]
theorem mem_heart_cohomologicalTilt_iff (t : TStructure C)
    (T F : ObjectProperty t.heart.FullSubcategory) (hTF : Abelian.IsDicksonTorsionPair T F)
    (X : C) : (t.cohomologicalTilt T F hTF).heart X ↔
      t.IsLE X 1 ∧ t.IsGE X 0 ∧ T ((t.heartCohomology 1).obj X) ∧
        F ((t.heartCohomology 0).obj X) := by
  rw [(t.cohomologicalTilt T F hTF).mem_heart_iff, isLE_cohomologicalTilt_iff,
    isGE_cohomologicalTilt_iff, zero_add]
  tauto

/-- Non-degeneracy transfers from `t` to its HRS tilt `t.cohomologicalTilt T F hTF`. -/
theorem IsNonDegenerate.cohomologicalTilt {t : TStructure C} (ht : t.IsNonDegenerate)
    (T F : ObjectProperty t.heart.FullSubcategory) (hTF : Abelian.IsDicksonTorsionPair T F) :
    (t.cohomologicalTilt T F hTF).IsNonDegenerate :=
  ⟨fun X hX ↦ ht.isZero_of_forall_isLE fun n ↦ by
      have h := ((t.isLE_cohomologicalTilt_iff T F hTF X (n - 1)).1 (hX (n - 1))).1
      rwa [sub_add_cancel] at h,
    fun X hX ↦ ht.isZero_of_forall_isGE fun n ↦
      ((t.isGE_cohomologicalTilt_iff T F hTF X n).1 (hX n)).1⟩

end HRSTilt

/-! ### Section 3: Fully-faithful-induced and family-induced `t`-structures -/

section InducedTStructures

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Induced `t`-structure on `C` pulled back along a faithful triangulated functor `ι : C ⥤ D` from
`tD : TStructure D`, given truncation-triangle existence in `C`. -/
def inducedOfFullyFaithful {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
    [HasShift D ℤ] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
    (ι : C ⥤ D) [ι.CommShift ℤ] [ι.IsTriangulated] [ι.Faithful] (tD : TStructure D)
    (hTri : ∀ A : C, ∃ (X Y : C), tD.IsLE (ι.obj X) 0 ∧ tD.IsGE (ι.obj Y) 1 ∧
      ∃ (f : X ⟶ A) (g : A ⟶ Y) (h : Y ⟶ X⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang C) :
    TStructure C where
  le n X := tD.IsLE (ι.obj X) n
  ge n X := tD.IsGE (ι.obj X) n
  le_isClosedUnderIsomorphisms n := ⟨fun e _ ↦ tD.isLE_of_iso (ι.mapIso e) n⟩
  ge_isClosedUnderIsomorphisms n := ⟨fun e _ ↦ tD.isGE_of_iso (ι.mapIso e) n⟩
  le_shift n a n' h X _ := by
    have : tD.IsLE ((ι ⋙ shiftFunctor D a).obj X) n' := tD.isLE_shift (ι.obj X) n a n' h
    exact tD.isLE_of_iso ((ι.commShiftIso a).symm.app X) n'
  ge_shift n a n' h X _ := by
    have : tD.IsGE ((ι ⋙ shiftFunctor D a).obj X) n' := tD.isGE_shift (ι.obj X) n a n' h
    exact tD.isGE_of_iso ((ι.commShiftIso a).symm.app X) n'
  zero' X Y f _ _ := ι.map_injective (by rw [ι.map_zero]; exact tD.zero (ι.map f) 0 1 (by lia))
  le_zero_le X _ := tD.isLE_of_le (ι.obj X) 0 1 (by lia)
  ge_one_le X _ := tD.isGE_of_ge (ι.obj X) 0 1 (by lia)
  exists_triangle_zero_one A :=
    let ⟨X, Y, hX, hY, f, g, h, hT⟩ := hTri A; ⟨X, Y, hX, hY, f, g, h, hT⟩

section InducedOfFullyFaithfulAPI

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
  (ι : C ⥤ D) [ι.CommShift ℤ] [ι.IsTriangulated] [ι.Faithful] (tD : TStructure D)
  (hTri : ∀ A : C, ∃ (X Y : C), tD.IsLE (ι.obj X) 0 ∧ tD.IsGE (ι.obj Y) 1 ∧
    ∃ (f : X ⟶ A) (g : A ⟶ Y) (h : Y ⟶ X⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang C)

@[simp, grind =]
theorem isLE_inducedOfFullyFaithful_iff (X : C) (n : ℤ) :
    (inducedOfFullyFaithful ι tD hTri).IsLE X n ↔ tD.IsLE (ι.obj X) n :=
  ((inducedOfFullyFaithful ι tD hTri).le_iff_isLE X n).symm

@[simp, grind =]
theorem isGE_inducedOfFullyFaithful_iff (X : C) (n : ℤ) :
    (inducedOfFullyFaithful ι tD hTri).IsGE X n ↔ tD.IsGE (ι.obj X) n :=
  ((inducedOfFullyFaithful ι tD hTri).ge_iff_isGE X n).symm

@[simp, grind =]
theorem mem_heart_inducedOfFullyFaithful_iff (X : C) :
    (inducedOfFullyFaithful ι tD hTri).heart X ↔ tD.heart (ι.obj X) := by
  rw [(inducedOfFullyFaithful ι tD hTri).mem_heart_iff, tD.mem_heart_iff,
    isLE_inducedOfFullyFaithful_iff, isGE_inducedOfFullyFaithful_iff]

/-- The triangulated functor `ι` is `t`-exact from `inducedOfFullyFaithful ι tD hTri` to `tD`. -/
theorem tExact_inducedOfFullyFaithful : ι.TExact (inducedOfFullyFaithful ι tD hTri) tD :=
  ⟨Functor.RightTExact.mk ι _ _ fun X hX ↦ (isLE_inducedOfFullyFaithful_iff ι tD hTri X 0).1 hX,
    Functor.LeftTExact.mk ι _ _ fun X hX ↦ (isGE_inducedOfFullyFaithful_iff ι tD hTri X 0).1 hX⟩

/-- Non-degeneracy of `tD` transfers along a faithful triangulated functor `ι`. -/
theorem isNonDegenerate_inducedOfFullyFaithful (htD : tD.IsNonDegenerate) :
    (inducedOfFullyFaithful ι tD hTri).IsNonDegenerate :=
  have zeroOfMap : ∀ X : C, IsZero (ι.obj X) → IsZero X := fun X hZ ↦
    (IsZero.iff_id_eq_zero X).2 (ι.map_injective (by
      rw [ι.map_id, ι.map_zero]; exact (IsZero.iff_id_eq_zero (ι.obj X)).1 hZ))
  ⟨fun X hX ↦ zeroOfMap X (htD.isZero_of_forall_isLE fun n ↦
      (isLE_inducedOfFullyFaithful_iff ι tD hTri X n).1 (hX n)),
    fun X hX ↦ zeroOfMap X (htD.isZero_of_forall_isGE fun n ↦
      (isGE_inducedOfFullyFaithful_iff ι tD hTri X n).1 (hX n))⟩

end InducedOfFullyFaithfulAPI

/-- Induced `t`-structure on `C` determined by a family of triangulated functors `p : ∀ i, C ⥤ D i`
and `t`-structures `tD : ∀ i, TStructure (D i)` with joint orthogonality and truncations. -/
def inducedOfFamily {ι : Type w} {D : ι → Type u'} [∀ i, Category.{v'} (D i)]
    [∀ i, Preadditive (D i)] [∀ i, HasZeroObject (D i)] [∀ i, HasShift (D i) ℤ]
    [∀ i (n : ℤ), (shiftFunctor (D i) n).Additive] [∀ i, Pretriangulated (D i)]
    (p : ∀ i : ι, C ⥤ D i) [∀ i, (p i).CommShift ℤ]
    (tD : ∀ i : ι, TStructure (D i))
    (hZero : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
      (∀ i, (tD i).IsLE ((p i).obj X) 0) → (∀ i, (tD i).IsGE ((p i).obj Y) 1) → f = 0)
    (hTri : ∀ A : C, ∃ (X Y : C),
      (∀ i, (tD i).IsLE ((p i).obj X) 0) ∧ (∀ i, (tD i).IsGE ((p i).obj Y) 1) ∧
      ∃ (f : X ⟶ A) (g : A ⟶ Y) (h : Y ⟶ X⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang C) :
    TStructure C where
  le n X := ∀ i, (tD i).IsLE ((p i).obj X) n
  ge n X := ∀ i, (tD i).IsGE ((p i).obj X) n
  le_isClosedUnderIsomorphisms n := ⟨fun e hX i ↦
    have := hX i; (tD i).isLE_of_iso ((p i).mapIso e) n⟩
  ge_isClosedUnderIsomorphisms n := ⟨fun e hX i ↦
    have := hX i; (tD i).isGE_of_iso ((p i).mapIso e) n⟩
  le_shift n a n' h X hX i := by
    have := hX i
    have : (tD i).IsLE ((p i ⋙ shiftFunctor (D i) a).obj X) n' :=
      (tD i).isLE_shift ((p i).obj X) n a n' h
    exact (tD i).isLE_of_iso (((p i).commShiftIso a).symm.app X) n'
  ge_shift n a n' h X hX i := by
    have := hX i
    have : (tD i).IsGE ((p i ⋙ shiftFunctor (D i) a).obj X) n' :=
      (tD i).isGE_shift ((p i).obj X) n a n' h
    exact (tD i).isGE_of_iso (((p i).commShiftIso a).symm.app X) n'
  zero' _ _ f hX hY := hZero f hX hY
  le_zero_le X hX i := have := hX i; (tD i).isLE_of_le ((p i).obj X) 0 1 (by lia)
  ge_one_le X hX i := have := hX i; (tD i).isGE_of_ge ((p i).obj X) 0 1 (by lia)
  exists_triangle_zero_one A :=
    let ⟨X, Y, hX, hY, f, g, h, hT⟩ := hTri A; ⟨X, Y, hX, hY, f, g, h, hT⟩

section InducedOfFamilyAPI

variable {ι : Type w} {D : ι → Type u'} [∀ i, Category.{v'} (D i)]
  [∀ i, Preadditive (D i)] [∀ i, HasZeroObject (D i)] [∀ i, HasShift (D i) ℤ]
  [∀ i (n : ℤ), (shiftFunctor (D i) n).Additive] [∀ i, Pretriangulated (D i)]
  (p : ∀ i : ι, C ⥤ D i) [∀ i, (p i).CommShift ℤ]
  (tD : ∀ i : ι, TStructure (D i))
  (hZero : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
    (∀ i, (tD i).IsLE ((p i).obj X) 0) → (∀ i, (tD i).IsGE ((p i).obj Y) 1) → f = 0)
  (hTri : ∀ A : C, ∃ (X Y : C),
    (∀ i, (tD i).IsLE ((p i).obj X) 0) ∧ (∀ i, (tD i).IsGE ((p i).obj Y) 1) ∧
    ∃ (f : X ⟶ A) (g : A ⟶ Y) (h : Y ⟶ X⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang C)

@[simp, grind =]
theorem isLE_inducedOfFamily_iff (X : C) (n : ℤ) :
    (inducedOfFamily p tD hZero hTri).IsLE X n ↔ ∀ i, (tD i).IsLE ((p i).obj X) n :=
  ((inducedOfFamily p tD hZero hTri).le_iff_isLE X n).symm

@[simp, grind =]
theorem isGE_inducedOfFamily_iff (X : C) (n : ℤ) :
    (inducedOfFamily p tD hZero hTri).IsGE X n ↔ ∀ i, (tD i).IsGE ((p i).obj X) n :=
  ((inducedOfFamily p tD hZero hTri).ge_iff_isGE X n).symm

@[simp, grind =]
theorem mem_heart_inducedOfFamily_iff (X : C) :
    (inducedOfFamily p tD hZero hTri).heart X ↔ ∀ i, (tD i).heart ((p i).obj X) := by
  simp only [TStructure.mem_heart_iff, isLE_inducedOfFamily_iff, isGE_inducedOfFamily_iff,
    forall_and]

/-- Every member `p i` of the family is `t`-exact from `inducedOfFamily` to `tD i`. -/
theorem tExact_inducedOfFamily (i : ι) [(p i).IsTriangulated] :
    (p i).TExact (inducedOfFamily p tD hZero hTri) (tD i) :=
  ⟨Functor.RightTExact.mk (p i) _ _ fun X hX ↦
      (isLE_inducedOfFamily_iff p tD hZero hTri X 0).1 hX i,
    Functor.LeftTExact.mk (p i) _ _ fun X hX ↦
      (isGE_inducedOfFamily_iff p tD hZero hTri X 0).1 hX i⟩

/-- Joint zero-reflection transfers non-degeneracy from `tD` to `inducedOfFamily`. -/
theorem isNonDegenerate_inducedOfFamily (htD : ∀ i, (tD i).IsNonDegenerate)
    (hCons : ∀ X : C, (∀ i, IsZero ((p i).obj X)) → IsZero X) :
    (inducedOfFamily p tD hZero hTri).IsNonDegenerate :=
  ⟨fun X hX ↦ hCons X fun i ↦ (htD i).isZero_of_forall_isLE fun n ↦
      (isLE_inducedOfFamily_iff p tD hZero hTri X n).1 (hX n) i,
    fun X hX ↦ hCons X fun i ↦ (htD i).isZero_of_forall_isGE fun n ↦
      (isGE_inducedOfFamily_iff p tD hZero hTri X n).1 (hX n) i⟩

end InducedOfFamilyAPI

end InducedTStructures

end Triangulated.TStructure

/-! ### Section 4: Triangulated rational-and-mod-`n` fracture detection -/

namespace Functor

section FractureDetection

section FractureOnC

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  {C_Q : Type u₁} [Category.{v₁} C_Q] [Preadditive C_Q] [HasZeroObject C_Q] [HasShift C_Q ℤ]
  [∀ (n : ℤ), (shiftFunctor C_Q n).Additive] [Pretriangulated C_Q]
  {C_n : (n : ℤ) → n ≠ 0 → Type u₂} [∀ n hn, Category.{v₂} (C_n n hn)]
  [∀ n hn, Preadditive (C_n n hn)] [∀ n hn, HasZeroObject (C_n n hn)]
  [∀ n hn, HasShift (C_n n hn) ℤ] [∀ n hn (k : ℤ), (shiftFunctor (C_n n hn) k).Additive]
  [∀ n hn, Pretriangulated (C_n n hn)]
  (Q : C ⥤ C_Q) [Functor.CommShift Q ℤ] [Functor.IsTriangulated Q]
  (R : ∀ (n : ℤ) (hn : n ≠ 0), C ⥤ C_n n hn)
  [∀ n hn, Functor.CommShift (R n hn) ℤ] [∀ n hn, Functor.IsTriangulated (R n hn)]

/-- **Fracture isomorphism detection**: if `Q` and `R n` (`n ≠ 0`) are triangulated and jointly
reflect zero objects on `C`, any morphism inverted by `Q` and all `R n` is an isomorphism. -/
theorem isIso_of_fracture
    (hCons : ∀ X : C, IsZero (Q.obj X) →
      (∀ (n : ℤ) (hn : n ≠ 0), IsZero ((R n hn).obj X)) → IsZero X)
    {X Y : C} (f : X ⟶ Y) (hQ : IsIso (Q.map f))
    (hR : ∀ (n : ℤ) (hn : n ≠ 0), IsIso ((R n hn).map f)) : IsIso f := by
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 (hCons Z
    ((Triangle.isZero₃_iff_isIso₁ _ (Q.map_distinguished _ hT)).2 hQ) fun n hn ↦
    (Triangle.isZero₃_iff_isIso₁ _ ((R n hn).map_distinguished _ hT)).2 (hR n hn))

/-- **Unit isomorphism detection via fracture** for `adj : F ⊣ G`. -/
theorem isIso_unit_of_fracture {D : Type u'} [Category.{v'} D] {F : C ⥤ D} {G : D ⥤ C}
    (adj : F ⊣ G) (hCons : ∀ X : C, IsZero (Q.obj X) →
      (∀ (n : ℤ) (hn : n ≠ 0), IsZero ((R n hn).obj X)) → IsZero X)
    (hQ : ∀ X : C, IsIso (Q.map (adj.unit.app X)))
    (hR : ∀ (n : ℤ) (hn : n ≠ 0) (X : C), IsIso ((R n hn).map (adj.unit.app X))) :
    IsIso adj.unit := by
  have : ∀ X : C, IsIso (adj.unit.app X) := fun X ↦
    isIso_of_fracture Q R hCons (adj.unit.app X) (hQ X) (fun n hn ↦ hR n hn X)
  exact NatIso.isIso_of_isIso_app adj.unit

/-- **Left-adjoint full-faithfulness via fracture**: if `adj.unit` becomes an isomorphism after
rational and mod-`n` reductions `(Q, R)` jointly reflecting zero objects, `F` is fully faithful. -/
noncomputable def fullyFaithfulOfAdjunctionFracture {D : Type u'} [Category.{v'} D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    (hCons : ∀ X : C, IsZero (Q.obj X) →
      (∀ (n : ℤ) (hn : n ≠ 0), IsZero ((R n hn).obj X)) → IsZero X)
    (hQ : ∀ X : C, IsIso (Q.map (adj.unit.app X)))
    (hR : ∀ (n : ℤ) (hn : n ≠ 0) (X : C), IsIso ((R n hn).map (adj.unit.app X))) :
    F.FullyFaithful :=
  have := isIso_unit_of_fracture Q R adj hCons hQ hR
  adj.fullyFaithfulLOfIsIsoUnit

section FractureTarget

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]

/-- **Equivalence detection via fracture and distinguished-triangle generation**. -/
theorem isEquivalence_of_adjunction_fracture_of_distTriang
    {F : C ⥤ D} {G : D ⥤ C} [Functor.CommShift F ℤ] [Functor.IsTriangulated F] (adj : F ⊣ G)
    (hCons : ∀ X : C, IsZero (Q.obj X) →
      (∀ (n : ℤ) (hn : n ≠ 0), IsZero ((R n hn).obj X)) → IsZero X)
    (hQ : ∀ X : C, IsIso (Q.map (adj.unit.app X)))
    (hR : ∀ (n : ℤ) (hn : n ≠ 0) (X : C), IsIso ((R n hn).map (adj.unit.app X)))
    (hGen : ∀ Y : D, ∃ T : Triangle D, T ∈ distTriang D ∧ T.obj₂ = Y ∧
      F.essImage T.obj₁ ∧ F.essImage T.obj₃) : F.IsEquivalence := by
  let hff := fullyFaithfulOfAdjunctionFracture Q R adj hCons hQ hR
  have := hff.full; have := hff.faithful
  exact F.isEquivalence_of_fullyFaithful_triangulated_of_localization hGen

/-- **Equivalence detection via fracture and two-class extension generation**. -/
theorem isEquivalence_of_adjunction_fracture_of_extension_cover
    {F : C ⥤ D} {G : D ⥤ C} [Functor.CommShift F ℤ] [Functor.IsTriangulated F] (adj : F ⊣ G)
    (hCons : ∀ X : C, IsZero (Q.obj X) →
      (∀ (n : ℤ) (hn : n ≠ 0), IsZero ((R n hn).obj X)) → IsZero X)
    (hQ : ∀ X : C, IsIso (Q.map (adj.unit.app X)))
    (hR : ∀ (n : ℤ) (hn : n ≠ 0) (X : C), IsIso ((R n hn).map (adj.unit.app X)))
    (P₁ P₂ : ObjectProperty D) (hP₁ : P₁ ≤ F.essImage) (hP₂ : P₂ ≤ F.essImage)
    (hCover : ∀ Y : D, ∃ T : Triangle D, T ∈ distTriang D ∧ T.obj₂ = Y ∧
      P₁ T.obj₁ ∧ P₂ T.obj₃) : F.IsEquivalence :=
  isEquivalence_of_adjunction_fracture_of_distTriang Q R adj hCons hQ hR fun Y ↦
    let ⟨T, hT, hY, h1, h3⟩ := hCover Y; ⟨T, hT, hY, hP₁ _ h1, hP₂ _ h3⟩

/-- **Equivalence detection via fracture and strictly `S`-torsion / `S`-local generation**. -/
theorem isEquivalence_of_adjunction_fracture_of_rational_torsion
    {F : C ⥤ D} {G : D ⥤ C} [Functor.CommShift F ℤ] [Functor.IsTriangulated F] (adj : F ⊣ G)
    (hCons : ∀ X : C, IsZero (Q.obj X) →
      (∀ (n : ℤ) (hn : n ≠ 0), IsZero ((R n hn).obj X)) → IsZero X)
    (hQ : ∀ X : C, IsIso (Q.map (adj.unit.app X)))
    (hR : ∀ (n : ℤ) (hn : n ≠ 0) (X : C), IsIso ((R n hn).map (adj.unit.app X)))
    (S : Submonoid ℤ) (hTors : ObjectProperty.isStrictlyTorsion S ≤ F.essImage)
    (hLoc : ObjectProperty.isLocalCoeff S ≤ F.essImage)
    (hFrac : ∀ Y : D, ∃ T : Triangle D, T ∈ distTriang D ∧ T.obj₂ = Y ∧
      ObjectProperty.isStrictlyTorsion S T.obj₁ ∧ ObjectProperty.isLocalCoeff S T.obj₃) :
    F.IsEquivalence :=
  isEquivalence_of_adjunction_fracture_of_extension_cover Q R adj hCons hQ hR
    (ObjectProperty.isStrictlyTorsion S) (ObjectProperty.isLocalCoeff S) hTors hLoc hFrac

end FractureTarget

end FractureOnC

section FractureOnD

variable {C : Type u} [Category.{v} C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
  {D_Q : Type u₃} [Category.{v₃} D_Q] [Preadditive D_Q] [HasZeroObject D_Q] [HasShift D_Q ℤ]
  [∀ (n : ℤ), (shiftFunctor D_Q n).Additive] [Pretriangulated D_Q]
  {D_n : (n : ℤ) → n ≠ 0 → Type u₄} [∀ n hn, Category.{v₄} (D_n n hn)]
  [∀ n hn, Preadditive (D_n n hn)] [∀ n hn, HasZeroObject (D_n n hn)]
  [∀ n hn, HasShift (D_n n hn) ℤ] [∀ n hn (k : ℤ), (shiftFunctor (D_n n hn) k).Additive]
  [∀ n hn, Pretriangulated (D_n n hn)]
  (Q_D : D ⥤ D_Q) [Functor.CommShift Q_D ℤ] [Functor.IsTriangulated Q_D]
  (R_D : ∀ (n : ℤ) (hn : n ≠ 0), D ⥤ D_n n hn)
  [∀ n hn, Functor.CommShift (R_D n hn) ℤ] [∀ n hn, Functor.IsTriangulated (R_D n hn)]

/-- **Counit isomorphism detection via fracture** for `adj : F ⊣ G`. -/
theorem isIso_counit_of_fracture {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    (hCons : ∀ Y : D, IsZero (Q_D.obj Y) →
      (∀ (n : ℤ) (hn : n ≠ 0), IsZero ((R_D n hn).obj Y)) → IsZero Y)
    (hQ : ∀ Y : D, IsIso (Q_D.map (adj.counit.app Y)))
    (hR : ∀ (n : ℤ) (hn : n ≠ 0) (Y : D), IsIso ((R_D n hn).map (adj.counit.app Y))) :
    IsIso adj.counit := by
  have : ∀ Y : D, IsIso (adj.counit.app Y) := fun Y ↦
    isIso_of_fracture Q_D R_D hCons (adj.counit.app Y) (hQ Y) (fun n hn ↦ hR n hn Y)
  exact NatIso.isIso_of_isIso_app adj.counit

/-- **Right-adjoint full-faithfulness via fracture** on `D`. -/
noncomputable def fullyFaithfulRightAdjointOfAdjunctionFracture
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    (hCons : ∀ Y : D, IsZero (Q_D.obj Y) →
      (∀ (n : ℤ) (hn : n ≠ 0), IsZero ((R_D n hn).obj Y)) → IsZero Y)
    (hQ : ∀ Y : D, IsIso (Q_D.map (adj.counit.app Y)))
    (hR : ∀ (n : ℤ) (hn : n ≠ 0) (Y : D), IsIso ((R_D n hn).map (adj.counit.app Y))) :
    G.FullyFaithful :=
  have := isIso_counit_of_fracture Q_D R_D adj hCons hQ hR
  adj.fullyFaithfulROfIsIsoCounit

/-- **Two-sided fracture equivalence detection**: if `adj.unit` is detected on `C` and `adj.counit`
is detected on `D` by triangulated fracture families, then `F` is an equivalence. -/
theorem isEquivalence_of_adjunction_fracture_of_counit
    [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
    {C_Q : Type u₁} [Category.{v₁} C_Q] [Preadditive C_Q] [HasZeroObject C_Q] [HasShift C_Q ℤ]
    [∀ (n : ℤ), (shiftFunctor C_Q n).Additive] [Pretriangulated C_Q]
    {C_n : (n : ℤ) → n ≠ 0 → Type u₂} [∀ n hn, Category.{v₂} (C_n n hn)]
    [∀ n hn, Preadditive (C_n n hn)] [∀ n hn, HasZeroObject (C_n n hn)]
    [∀ n hn, HasShift (C_n n hn) ℤ] [∀ n hn (k : ℤ), (shiftFunctor (C_n n hn) k).Additive]
    [∀ n hn, Pretriangulated (C_n n hn)] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    (Q : C ⥤ C_Q) [Functor.CommShift Q ℤ] [Functor.IsTriangulated Q]
    (R : ∀ (n : ℤ) (hn : n ≠ 0), C ⥤ C_n n hn)
    [∀ n hn, Functor.CommShift (R n hn) ℤ] [∀ n hn, Functor.IsTriangulated (R n hn)]
    (hConsC : ∀ X : C, IsZero (Q.obj X) →
      (∀ (n : ℤ) (hn : n ≠ 0), IsZero ((R n hn).obj X)) → IsZero X)
    (hQC : ∀ X : C, IsIso (Q.map (adj.unit.app X)))
    (hRC : ∀ (n : ℤ) (hn : n ≠ 0) (X : C), IsIso ((R n hn).map (adj.unit.app X)))
    (hConsD : ∀ Y : D, IsZero (Q_D.obj Y) →
      (∀ (n : ℤ) (hn : n ≠ 0), IsZero ((R_D n hn).obj Y)) → IsZero Y)
    (hQD : ∀ Y : D, IsIso (Q_D.map (adj.counit.app Y)))
    (hRD : ∀ (n : ℤ) (hn : n ≠ 0) (Y : D), IsIso ((R_D n hn).map (adj.counit.app Y))) :
    F.IsEquivalence := by
  have := isIso_unit_of_fracture Q R adj hConsC hQC hRC
  have := isIso_counit_of_fracture Q_D R_D adj hConsD hQD hRD
  exact adj.toEquivalence.isEquivalence_functor

end FractureOnD

section FractureConservativity

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

private lemma isZero_of_reflectsIsomorphisms {𝒜 : Type u₁} {ℬ : Type u₂}
    [Category.{v₁} 𝒜] [Category.{v₂} ℬ] [HasZeroMorphisms 𝒜] [HasZeroMorphisms ℬ]
    [HasZeroObject 𝒜] (H : 𝒜 ⥤ ℬ) [H.PreservesZeroMorphisms] [H.ReflectsIsomorphisms]
    {X : 𝒜} (hX : IsZero (H.obj X)) : IsZero X := by
  have : IsIso (H.map (0 : X ⟶ (0 : 𝒜))) := by
    rw [H.map_zero]; exact ⟨⟨0, hX.eq_of_src _ _, (H.map_isZero (isZero_zero 𝒜)).eq_of_src _ _⟩⟩
  have : IsIso (0 : X ⟶ (0 : 𝒜)) := isIso_of_reflects_iso (0 : X ⟶ (0 : 𝒜)) H
  exact (isZero_zero 𝒜).of_iso (asIso (0 : X ⟶ (0 : 𝒜)))

/-- **Fracture conservativity detection**: `F : C ⥤ D` reflects isomorphisms if its rational and
mod-`n` reductions preserve zero morphisms and reflect isomorphisms. -/
theorem reflectsIsomorphisms_of_fracture
    {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
    {C_Q : Type u₁} [Category.{v₁} C_Q] [HasZeroMorphisms C_Q] [HasZeroObject C_Q]
    {D_Q : Type u₂} [Category.{v₂} D_Q] [HasZeroMorphisms D_Q]
    {C_n : (n : ℤ) → n ≠ 0 → Type u₃} [∀ n hn, Category.{v₃} (C_n n hn)]
    [∀ n hn, HasZeroMorphisms (C_n n hn)] [∀ n hn, HasZeroObject (C_n n hn)]
    {D_n : (n : ℤ) → n ≠ 0 → Type u₄} [∀ n hn, Category.{v₄} (D_n n hn)]
    [∀ n hn, HasZeroMorphisms (D_n n hn)] (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (Q : C ⥤ C_Q) (Q' : D ⥤ D_Q) [Q'.PreservesZeroMorphisms]
    (F_Q : C_Q ⥤ D_Q) [F_Q.PreservesZeroMorphisms] [F_Q.ReflectsIsomorphisms]
    (eQ : F ⋙ Q' ≅ Q ⋙ F_Q) (R : ∀ (n : ℤ) (hn : n ≠ 0), C ⥤ C_n n hn)
    (R' : ∀ (n : ℤ) (hn : n ≠ 0), D ⥤ D_n n hn) [∀ n hn, (R' n hn).PreservesZeroMorphisms]
    (F_n : ∀ (n : ℤ) (hn : n ≠ 0), C_n n hn ⥤ D_n n hn)
    [∀ n hn, (F_n n hn).PreservesZeroMorphisms] [∀ n hn, (F_n n hn).ReflectsIsomorphisms]
    (eR : ∀ (n : ℤ) (hn : n ≠ 0), F ⋙ R' n hn ≅ R n hn ⋙ F_n n hn)
    (hCons : ∀ X : C, IsZero (Q.obj X) →
      (∀ (n : ℤ) (hn : n ≠ 0), IsZero ((R n hn).obj X)) → IsZero X) :
    F.ReflectsIsomorphisms := by
  rw [F.reflectsIsomorphisms_iff_forall_isZero_of_kernel]; intro X hFX
  exact hCons X (isZero_of_reflectsIsomorphisms F_Q ((Q'.map_isZero hFX).of_iso (eQ.app X).symm))
    fun n hn ↦ isZero_of_reflectsIsomorphisms (F_n n hn)
      (((R' n hn).map_isZero hFX).of_iso ((eR n hn).app X).symm)

end FractureConservativity

end FractureDetection

end Functor

/-! ### Section 5: Concrete `[Nontrivial]` witnesses -/

namespace Abelian

section ModuleCatIntWitnesses

/-- In `ModuleCat.{0} ℤ`, `ℤ` is `ℤ`-torsion-free. -/
theorem isTorsionFree_int : isTorsionFree (ModuleCat.of ℤ ℤ) := by
  rw [isTorsionFree_moduleCat_int_eq]; exact ModuleCat.intTorsionFreeClass_int

/-- In `ModuleCat.{0} ℤ`, `ℤ` is not `2`-torsion. -/
theorem not_isNTorsion_two_int : ¬ isNTorsion 2 (ModuleCat.of ℤ ℤ) := fun h ↦ by
  have h1 := DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp h) (1 : ℤ)
  change (2 : ℤ) * 1 = 0 at h1; omega

/-- In `ModuleCat.{0} ℤ`, `ℤ` is not rationally torsion. -/
theorem not_isRationalTorsion_int : ¬ isRationalTorsion (ModuleCat.of ℤ ℤ) := fun ⟨m, hm, h⟩ ↦ by
  have h1 := DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp h) (1 : ℤ)
  change m * 1 = 0 at h1; exact hm (mul_one m ▸ h1)

/-- In `ModuleCat.{0} ℤ`, `ZMod 2` is `2`-torsion. -/
theorem isNTorsion_two_zmodTwo : isNTorsion 2 (ModuleCat.of ℤ (ZMod 2)) := by
  rw [isNTorsion_iff]; ext x; change (2 : ℤ) • x = 0; rw [two_zsmul, CharTwo.add_self_eq_zero]

/-- In `ModuleCat.{0} ℤ`, `ZMod 2` is rationally torsion. -/
theorem isRationalTorsion_zmodTwo : isRationalTorsion (ModuleCat.of ℤ (ZMod 2)) :=
  isNTorsion_le_isRationalTorsion (by decide : (2 : ℤ) ≠ 0) _ isNTorsion_two_zmodTwo

/-- In `ModuleCat.{0} ℤ`, `ZMod 2` is not `ℤ`-torsion-free. -/
theorem not_isTorsionFree_zmodTwo : ¬ isTorsionFree (ModuleCat.of ℤ (ZMod 2)) := by
  rw [isTorsionFree_moduleCat_int_eq]; exact ModuleCat.not_intTorsionFreeClass_zmodTwo

end ModuleCatIntWitnesses

end Abelian

end CategoryTheory

namespace DerivedCategory

open CategoryTheory Category Limits Pretriangulated Triangulated ZeroObject

section HeartEquivalence

variable (𝒜 : Type u) [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]

/-- Lifted degree-`0` single-complex functor `𝒜 ⥤ DerivedCategory.TStructure.t.heart`. -/
noncomputable def singleToHeartFunctor :
    𝒜 ⥤ (DerivedCategory.TStructure.t : TStructure (DerivedCategory 𝒜)).heart.FullSubcategory :=
  DerivedCategory.TStructure.t.heart.lift (DerivedCategory.singleFunctor 𝒜 0) fun _ ↦
    (DerivedCategory.TStructure.t.mem_heart_iff _).2 ⟨inferInstance, inferInstance⟩

@[simp, grind =]
lemma singleToHeartFunctor_obj_obj (X : 𝒜) :
    ((singleToHeartFunctor 𝒜).obj X).obj = (DerivedCategory.singleFunctor 𝒜 0).obj X := rfl

instance instFaithfulSingleToHeartFunctor : (singleToHeartFunctor 𝒜).Faithful where
  map_injective h := (DerivedCategory.singleFunctor 𝒜 0).map_injective
    (DerivedCategory.TStructure.t.heart.ι.congr_map h)

instance instFullSingleToHeartFunctor : (singleToHeartFunctor 𝒜).Full where
  map_surjective f :=
    let ⟨g, hg⟩ := (DerivedCategory.singleFunctor 𝒜 0).map_surjective f.hom
    ⟨g, ObjectProperty.hom_ext _ hg⟩

instance instEssSurjSingleToHeartFunctor : (singleToHeartFunctor 𝒜).EssSurj where
  mem_essImage X := by
    obtain ⟨_, _⟩ := (DerivedCategory.TStructure.t.mem_heart_iff X.obj).1 X.2
    obtain ⟨Y, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE X.obj 0
    exact ⟨Y, ⟨DerivedCategory.TStructure.t.heart.isoMk e.symm⟩⟩

instance instIsEquivalenceSingleToHeartFunctor : (singleToHeartFunctor 𝒜).IsEquivalence where

/-- Canonical equivalence `𝒜 ≌ DerivedCategory.TStructure.t.heart.FullSubcategory`. -/
noncomputable def heartEquivalence :
    𝒜 ≌ (DerivedCategory.TStructure.t : TStructure (DerivedCategory 𝒜)).heart.FullSubcategory :=
  (singleToHeartFunctor 𝒜).asEquivalence

@[simp, grind =]
lemma heartEquivalence_functor : (heartEquivalence 𝒜).functor = singleToHeartFunctor 𝒜 := rfl

end HeartEquivalence

section HRSTiltIntWitness

/-- **Concrete HRS-tilt separation witness on `DerivedCategory (ModuleCat.{0} ℤ)`**:
tilting the canonical `t`-structure `t` at `(intTorsionClass, intTorsionFreeClass)` yields a
non-degenerate `tTilt` with `(ZMod 2)[-1] ∈ tTilt.le 0 \ t.le 0` and
`(ZMod 2)[0] ∈ t.heart \ tTilt.ge 0`. -/
theorem cohomologicalTilt_int_separation_witness :
    let _ : HasDerivedCategory.{1} (ModuleCat.{0} ℤ) :=
      HasDerivedCategory.standard (ModuleCat.{0} ℤ)
    let t : TStructure (DerivedCategory (ModuleCat.{0} ℤ)) := DerivedCategory.TStructure.t
    let e := DerivedCategory.heartEquivalence (ModuleCat.{0} ℤ)
    let T' := ModuleCat.intTorsionClass.{0}.inverseImage e.inverse
    let F' := ModuleCat.intTorsionFreeClass.{0}.inverseImage e.inverse
    let hTF' : Abelian.IsDicksonTorsionPair T' F' :=
      ModuleCat.isDicksonTorsionPair_int.{0}.ofEquivalence e
    let tTilt : TStructure (DerivedCategory (ModuleCat.{0} ℤ)) := t.cohomologicalTilt T' F' hTF'
    let Z₀ := (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ZMod 2))
    let Z₁ := (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ZMod 2))
    tTilt.IsNonDegenerate ∧
      (tTilt.IsLE (Z₀⟦(-1 : ℤ)⟧) 0 ∧ ¬ t.IsLE (Z₀⟦(-1 : ℤ)⟧) 0) ∧
      (tTilt.IsLE Z₁ 0 ∧ ¬ t.IsLE Z₁ 0) ∧
      (t.heart Z₀ ∧ t.IsGE Z₀ 0 ∧ ¬ tTilt.IsGE Z₀ 0) := by
  let _ : HasDerivedCategory.{1} (ModuleCat.{0} ℤ) := HasDerivedCategory.standard (ModuleCat.{0} ℤ)
  let t : TStructure (DerivedCategory (ModuleCat.{0} ℤ)) := DerivedCategory.TStructure.t
  let e := DerivedCategory.heartEquivalence (ModuleCat.{0} ℤ)
  let T' := ModuleCat.intTorsionClass.{0}.inverseImage e.inverse
  let F' := ModuleCat.intTorsionFreeClass.{0}.inverseImage e.inverse
  let hTF' : Abelian.IsDicksonTorsionPair T' F' :=
    ModuleCat.isDicksonTorsionPair_int.{0}.ofEquivalence e
  let tTilt : TStructure (DerivedCategory (ModuleCat.{0} ℤ)) := t.cohomologicalTilt T' F' hTF'
  let M : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 2)
  let Z₀ := (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj M
  let Z₁ := (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 1).obj M
  have hM_not_zero : ¬ IsZero M := fun h ↦
    not_subsingleton (ZMod 2) (ModuleCat.isZero_iff_subsingleton.1 h)
  have hZ₁_shift : Z₁⟦(1 : ℤ)⟧ ≅ t.heart.ι.obj (e.functor.obj M) :=
    ((DerivedCategory.singleFunctors (ModuleCat.{0} ℤ)).shiftIso (1 : ℤ) 0 1 (by lia)).app M
  let eZ₁ : Z₀⟦(-1 : ℤ)⟧ ≅ Z₁ := ((shiftFunctor _ (-1 : ℤ)).mapIso hZ₁_shift).symm ≪≫
    (shiftEquiv (DerivedCategory (ModuleCat.{0} ℤ)) (1 : ℤ)).unitIso.symm.app Z₁
  have hZ₀_shift : Z₀⟦(0 : ℤ)⟧ ≅ t.heart.ι.obj (e.functor.obj M) :=
    (shiftFunctorZero (DerivedCategory (ModuleCat.{0} ℤ)) ℤ).app Z₀
  have hH1_iso : e.inverse.obj ((t.heartCohomology 1).obj Z₁) ≅ M :=
    e.inverse.mapIso (t.heartCohomology₀.mapIso hZ₁_shift ≪≫
      t.ιCompHeartCohomology₀Iso.app (e.functor.obj M)) ≪≫ (e.unitIso.app M).symm
  have hH0_iso : e.inverse.obj ((t.heartCohomology 0).obj Z₀) ≅ M :=
    e.inverse.mapIso (t.heartCohomology₀.mapIso hZ₀_shift ≪≫
      t.ιCompHeartCohomology₀Iso.app (e.functor.obj M)) ≪≫ (e.unitIso.app M).symm
  have := ModuleCat.isDicksonTorsionPair_int.{0}.closedUnderIsomorphisms_left
  have := ModuleCat.isDicksonTorsionPair_int.{0}.closedUnderIsomorphisms_right
  have hZ₁_tiltLE : tTilt.IsLE Z₁ 0 := by
    rw [t.isLE_cohomologicalTilt_iff T' F' hTF' Z₁ 0, zero_add]
    exact ⟨inferInstance,
      ModuleCat.intTorsionClass.{0}.prop_of_iso hH1_iso.symm ModuleCat.intTorsionClass_zmodTwo⟩
  have hZ₁_notLE : ¬ t.IsLE Z₁ 0 := fun _ ↦
    hM_not_zero (IsZero.of_full_of_faithful_of_isZero
      (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 1) M (t.isZero Z₁ 0 1 (by lia)))
  refine ⟨TStructure.derivedCategory_isNonDegenerate.cohomologicalTilt T' F' hTF',
    ⟨tTilt.isLE_of_iso eZ₁.symm 0, fun _ ↦ hZ₁_notLE (t.isLE_of_iso eZ₁ 0)⟩,
    ⟨hZ₁_tiltLE, hZ₁_notLE⟩,
    ⟨(t.mem_heart_iff Z₀).2 ⟨inferInstance, inferInstance⟩, inferInstance, fun hGE ↦ ?_⟩⟩
  exact ModuleCat.not_intTorsionFreeClass_zmodTwo
    (ModuleCat.intTorsionFreeClass.{0}.prop_of_iso hH0_iso
      ((t.isGE_cohomologicalTilt_iff T' F' hTF' Z₀ 0).1 hGE).2)

end HRSTiltIntWitness

end DerivedCategory
