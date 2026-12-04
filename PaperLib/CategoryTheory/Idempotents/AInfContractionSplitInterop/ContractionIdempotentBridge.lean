module

public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import TauCeti.CategoryTheory.AInfinity.Transfer.Basic
public import TauCeti.CategoryTheory.AInfinity.Transfer.Cohomology
public import TauCeti.CategoryTheory.AInfinity.Unit

import PaperLib.CategoryTheory.Idempotents.Lifting
import PaperLib.CategoryTheory.Idempotents.SplitFamily
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Idempotent
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Homology.AInfinity.Algebra
import TauCeti.Algebra.Homology.AInfinity.Algebra.Minimal
import TauCeti.Algebra.Homology.Contraction.Linear.Basic
import TauCeti.CategoryTheory.AInfinity.Basic
import TauCeti.CategoryTheory.AInfinity.Cohomology
import TauCeti.CategoryTheory.AInfinity.DG.Basic
import TauCeti.CategoryTheory.DG.Basic
import TauCeti.CategoryTheory.DG.HomComplexData
import TauCeti.CategoryTheory.Graded.TotalHom
import TauCeti.CategoryTheory.Preadditive.Endomorphism

/-!
# A-Infinity Cohomology Contraction Idempotent and Direct-Summand Splitting Bridge

This module bridges the linear special contraction calculus and homological transfer of
`TauCeti.AInfinityCategory` with idempotent splittings, Karoubi envelopes, and direct-summand
decompositions in `ModuleCat` and `CategoryTheory.Idempotents.Karoubi`.

## Main declarations

* **General contraction idempotents and Karoubi splittings**:
  `contractionProjIdem`, `contractionComplIdem`, `contractionComplIdem_eq_homotopy_comm`,
  `contractionProjIdem_comm_differential`, `contractionKaroubiObj`, and
  `contractionKaroubiIso`.
* **Cohomology contraction idempotents**:
  `cohomologyContraction_projIncl_idempotent`,
  `cohomologyContraction_projIncl_isIdempotentElem`,
  `cohomologyContraction_proj_comp_incl`,
  `cohomologyContraction_complIdem_eq`, and `cohomologyContractionKaroubiIso`.
* **Hom-module extraction and direct-summand splitting**:
  `homInclMap`, `homProjMap`, `homHomotopyMap`, `homContractionOfIsHomCompatible`,
  `homDirectSummandEquiv`, `isHomCompatible_directSummand_retract`, and
  `cohomologyContraction_homDirectSummand_retract`.
* **Zero-differential collapse and DG category sharpness witnesses**:
  `cohomologyContraction_zeroDiff_id_simp`,
  `cohomologyContraction_zeroDiff_apply_simp`,
  `cohomologyContraction_zeroDiff_homotopy_eq_zero`,
  `cohomologyContraction_zeroDiff_hom_id_simp`,
  `isMinimal_iff_cohomologyContraction_incl_comp_proj_eq_id`,
  `formalDGCategory_contraction_witness`, and
  `exists_nonzeroDiff_cohomologyContraction_projIncl_ne_id`.

## Axioms

All results in this module rely solely on standard Lean axioms.
-/

public section

namespace CategoryTheory.AInfMonoidalRelAdjInterop

open TauCeti TauCeti.GradedLinearQuiver CategoryTheory.Idempotents

/-! ### 1. General split-idempotent and complementary-idempotent API -/

section ContractionIdempotents

universe uR uM uN u

variable {R : Type uR} {M : Type uM} {N : Type uN} [Semiring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {dM : Module.End R M} {dN : Module.End R N}

/-- The projection idempotent `incl ∘ proj` associated to a special contraction. -/
def contractionProjIdem (c : LinearSpecialContraction dM dN) : Module.End R M :=
  c.incl ∘ₗ c.proj

/-- Function-level definition of `contractionProjIdem`. -/
theorem contractionProjIdem_def (c : LinearSpecialContraction dM dN) :
    contractionProjIdem c = c.incl ∘ₗ c.proj := by
  rw [contractionProjIdem]

/-- Pointwise evaluation of `contractionProjIdem`. -/
@[simp]
theorem contractionProjIdem_apply (c : LinearSpecialContraction dM dN) (x : M) :
    contractionProjIdem c x = c.incl (c.proj x) := by
  rw [contractionProjIdem_def, LinearMap.comp_apply]

/-- The contraction projector `incl ∘ proj` is idempotent under composition. -/
@[simp]
theorem contractionProjIdem_comp_self (c : LinearSpecialContraction dM dN) :
    contractionProjIdem c ∘ₗ contractionProjIdem c = contractionProjIdem c := by
  rw [contractionProjIdem_def, LinearMap.comp_assoc, ← LinearMap.comp_assoc c.proj,
    c.proj_comp_incl, LinearMap.id_comp]

/-- The contraction projector `incl ∘ proj` is an idempotent element of `Module.End R M`. -/
theorem contractionProjIdem_isIdempotentElem (c : LinearSpecialContraction dM dN) :
    IsIdempotentElem (contractionProjIdem c) := by
  rw [IsIdempotentElem, Module.End.mul_eq_comp, contractionProjIdem_comp_self]

/-- Left composition of the contraction projector with the inclusion recovers the inclusion. -/
@[simp]
theorem contractionProjIdem_comp_incl (c : LinearSpecialContraction dM dN) :
    contractionProjIdem c ∘ₗ c.incl = c.incl := by
  rw [contractionProjIdem_def, LinearMap.comp_assoc, c.proj_comp_incl, LinearMap.comp_id]

/-- Right composition of the projection with the contraction projector recovers the projection. -/
@[simp]
theorem proj_comp_contractionProjIdem (c : LinearSpecialContraction dM dN) :
    c.proj ∘ₗ contractionProjIdem c = c.proj := by
  rw [contractionProjIdem_def, ← LinearMap.comp_assoc, c.proj_comp_incl, LinearMap.id_comp]

/-- The complementary idempotent `id - incl ∘ proj` of a special contraction. -/
def contractionComplIdem (c : LinearSpecialContraction dM dN) : Module.End R M :=
  LinearMap.id - c.incl ∘ₗ c.proj

/-- Function-level definition of `contractionComplIdem`. -/
theorem contractionComplIdem_def (c : LinearSpecialContraction dM dN) :
    contractionComplIdem c = LinearMap.id - c.incl ∘ₗ c.proj := by
  rw [contractionComplIdem]

/-- Pointwise evaluation of `contractionComplIdem`. -/
@[simp]
theorem contractionComplIdem_apply (c : LinearSpecialContraction dM dN) (x : M) :
    contractionComplIdem c x = x - c.incl (c.proj x) := by
  rw [contractionComplIdem_def, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]

/-- The complementary idempotent equals the homotopy commutator `dM ∘ h + h ∘ dM`. -/
theorem contractionComplIdem_eq_homotopy_comm (c : LinearSpecialContraction dM dN) :
    contractionComplIdem c = dM ∘ₗ c.homotopy + c.homotopy ∘ₗ dM := by
  rw [contractionComplIdem_def, c.dM_comp_homotopy_add_homotopy_comp_dM]

/-- The complementary idempotent is idempotent under composition. -/
@[simp]
theorem contractionComplIdem_comp_self (c : LinearSpecialContraction dM dN) :
    contractionComplIdem c ∘ₗ contractionComplIdem c = contractionComplIdem c := by
  rw [contractionComplIdem_def, LinearMap.sub_comp, LinearMap.id_comp, LinearMap.comp_sub,
    LinearMap.comp_id, ← contractionProjIdem_def, contractionProjIdem_comp_self]
  abel

/-- The complementary idempotent is an idempotent element of `Module.End R M`. -/
theorem contractionComplIdem_isIdempotentElem (c : LinearSpecialContraction dM dN) :
    IsIdempotentElem (contractionComplIdem c) := by
  rw [IsIdempotentElem, Module.End.mul_eq_comp, contractionComplIdem_comp_self]

/-- The contraction projector and its complement are left orthogonal. -/
@[simp]
theorem contractionProjIdem_comp_compl (c : LinearSpecialContraction dM dN) :
    contractionProjIdem c ∘ₗ contractionComplIdem c = 0 := by
  rw [contractionProjIdem_def, contractionComplIdem_def, LinearMap.comp_sub, LinearMap.comp_id,
    ← contractionProjIdem_def, contractionProjIdem_comp_self, sub_self]

/-- The complementary idempotent and the contraction projector are right orthogonal. -/
@[simp]
theorem contractionComplIdem_comp_proj (c : LinearSpecialContraction dM dN) :
    contractionComplIdem c ∘ₗ contractionProjIdem c = 0 := by
  rw [contractionComplIdem_def, contractionProjIdem_def, LinearMap.sub_comp, LinearMap.id_comp,
    ← contractionProjIdem_def, contractionProjIdem_comp_self, sub_self]

/-- The contraction projector commutes with the differential `dM`. -/
theorem contractionProjIdem_comm_differential (c : LinearSpecialContraction dM dN) :
    dM ∘ₗ contractionProjIdem c = contractionProjIdem c ∘ₗ dM := by
  rw [contractionProjIdem_def, ← LinearMap.comp_assoc, c.dM_comp_incl, LinearMap.comp_assoc,
    ← c.proj_comp_dM, ← LinearMap.comp_assoc]

/-- The complementary idempotent commutes with the differential `dM`. -/
theorem contractionComplIdem_comm_differential (c : LinearSpecialContraction dM dN) :
    dM ∘ₗ contractionComplIdem c = contractionComplIdem c ∘ₗ dM := by
  rw [contractionComplIdem_def, LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_id,
    LinearMap.id_comp, ← contractionProjIdem_def, contractionProjIdem_comm_differential]

end ContractionIdempotents

section KaroubiBridge

universe w u

variable {R : Type w} [Ring R] {M : Type u} {N : Type u}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {dM : Module.End R M} {dN : Module.End R N}

/-- The formal direct summand `(M, incl ∘ proj)` in the Karoubi envelope `Karoubi (ModuleCat R)`. -/
@[expose]
def contractionKaroubiObj (c : LinearSpecialContraction dM dN) :
    Karoubi (ModuleCat.{u} R) where
  X := ModuleCat.of R M
  p := ModuleCat.ofHom (contractionProjIdem c)
  idem := by
    rw [← ModuleCat.ofHom_comp, contractionProjIdem_comp_self]

/-- Explicit definition of `contractionKaroubiObj`. -/
theorem contractionKaroubiObj_def (c : LinearSpecialContraction dM dN) :
    contractionKaroubiObj c =
      { X := ModuleCat.of R M
        p := ModuleCat.ofHom (contractionProjIdem c)
        idem := (contractionKaroubiObj c).idem } := rfl

/-- The underlying module of `contractionKaroubiObj c` is `ModuleCat.of R M`. -/
@[simp]
theorem contractionKaroubiObj_X (c : LinearSpecialContraction dM dN) :
    (contractionKaroubiObj c).X = ModuleCat.of R M := rfl

/-- The idempotent endomorphism of `contractionKaroubiObj c` is `ModuleCat.ofHom (incl ∘ proj)`. -/
@[simp]
theorem contractionKaroubiObj_p (c : LinearSpecialContraction dM dN) :
    (contractionKaroubiObj c).p = ModuleCat.ofHom (contractionProjIdem c) := rfl

/-- Private helper showing `contractionKaroubiObj c` agrees with `Karoubi.ofEnd`. -/
private lemma contractionKaroubiObj_eq_ofEnd (c : LinearSpecialContraction dM dN) :
    contractionKaroubiObj c =
      Karoubi.ofEnd (show IsIdempotentElem (End.of (ModuleCat.ofHom (contractionProjIdem c))) from
        by
          rw [IsIdempotentElem]
          exact End.ext (by rw [End.mul_asHom]; exact (contractionKaroubiObj c).idem)) := rfl

/-- Canonical Karoubi isomorphism identifying `toKaroubi (ModuleCat R) |>.obj N` with
`contractionKaroubiObj c`. -/
def contractionKaroubiIso (c : LinearSpecialContraction dM dN) :
    (toKaroubi (ModuleCat.{u} R)).obj (ModuleCat.of R N) ≅ contractionKaroubiObj c where
  hom :=
    { f := ModuleCat.ofHom c.incl
      comm := by
        change 𝟙 (ModuleCat.of R N) ≫ ModuleCat.ofHom c.incl ≫
            ModuleCat.ofHom (contractionProjIdem c) = ModuleCat.ofHom c.incl
        rw [Category.id_comp, ← ModuleCat.ofHom_comp, contractionProjIdem_comp_incl] }
  inv :=
    { f := ModuleCat.ofHom c.proj
      comm := by
        change ModuleCat.ofHom (contractionProjIdem c) ≫ ModuleCat.ofHom c.proj ≫
            𝟙 (ModuleCat.of R N) = ModuleCat.ofHom c.proj
        rw [Category.comp_id, ← ModuleCat.ofHom_comp, proj_comp_contractionProjIdem] }
  hom_inv_id := by
    apply Karoubi.hom_ext
    rw [Karoubi.comp_f, Karoubi.id_f]
    change ModuleCat.ofHom c.incl ≫ ModuleCat.ofHom c.proj = 𝟙 (ModuleCat.of R N)
    rw [← ModuleCat.ofHom_comp, c.proj_comp_incl, ModuleCat.ofHom_id]
  inv_hom_id := by
    apply Karoubi.hom_ext
    rw [Karoubi.comp_f, Karoubi.id_f]
    change ModuleCat.ofHom c.proj ≫ ModuleCat.ofHom c.incl =
      ModuleCat.ofHom (contractionProjIdem c)
    rw [← ModuleCat.ofHom_comp, ← contractionProjIdem_def]

/-- The forward map of `contractionKaroubiIso c` has underlying morphism
`ModuleCat.ofHom c.incl`. -/
@[simp]
theorem contractionKaroubiIso_hom_f (c : LinearSpecialContraction dM dN) :
    (contractionKaroubiIso c).hom.f = ModuleCat.ofHom c.incl := by
  rw [contractionKaroubiIso]

/-- The inverse map of `contractionKaroubiIso c` has underlying morphism
`ModuleCat.ofHom c.proj`. -/
@[simp]
theorem contractionKaroubiIso_inv_f (c : LinearSpecialContraction dM dN) :
    (contractionKaroubiIso c).inv.f = ModuleCat.ofHom c.proj := by
  rw [contractionKaroubiIso]

/-- Verification that `contractionKaroubiIso` induces the Karoubi splitting compatible with
`Karoubi.ofEndIncl`. -/
private lemma contractionKaroubiIso_comp_ofEndIncl (c : LinearSpecialContraction dM dN) :
    let he : IsIdempotentElem (End.of (ModuleCat.ofHom (contractionProjIdem c))) := by
      rw [IsIdempotentElem]
      exact End.ext (by rw [End.mul_asHom]; exact (contractionKaroubiObj c).idem)
    (contractionKaroubiIso c).hom ≫ eqToHom (contractionKaroubiObj_eq_ofEnd c) ≫
        Karoubi.ofEndIncl he =
      (toKaroubi (ModuleCat.{u} R)).map (ModuleCat.ofHom c.incl) := by
  intro he
  apply Karoubi.hom_ext
  rw [Karoubi.comp_f, Karoubi.comp_f, contractionKaroubiIso_hom_f, Karoubi.ofEndIncl_f,
    toKaroubi_map_f]
  change ModuleCat.ofHom c.incl ≫ ModuleCat.ofHom (contractionProjIdem c) ≫
      ModuleCat.ofHom (contractionProjIdem c) = ModuleCat.ofHom c.incl
  rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp, contractionProjIdem_comp_self,
    contractionProjIdem_comp_incl]

end KaroubiBridge

/-! ### 2. Cohomology contraction idempotents -/

section CohomologyContractionIdempotents

universe u v w

variable {K : Type w} [Field K] {C : Type u} [GradedLinearQuiver.{u, v, w} K C]
  (𝒞 : AInfinityCategory K C)

/-- The cohomology contraction projector `incl ∘ proj` is idempotent. -/
theorem cohomologyContraction_projIncl_idempotent :
    (𝒞.cohomologyContraction.incl ∘ₗ 𝒞.cohomologyContraction.proj) ∘ₗ
        (𝒞.cohomologyContraction.incl ∘ₗ 𝒞.cohomologyContraction.proj) =
      𝒞.cohomologyContraction.incl ∘ₗ 𝒞.cohomologyContraction.proj :=
  contractionProjIdem_comp_self 𝒞.cohomologyContraction

/-- The cohomology contraction projector `incl ∘ proj` is an idempotent element. -/
theorem cohomologyContraction_projIncl_isIdempotentElem :
    IsIdempotentElem (𝒞.cohomologyContraction.incl ∘ₗ 𝒞.cohomologyContraction.proj) :=
  contractionProjIdem_isIdempotentElem 𝒞.cohomologyContraction

/-- The cohomology contraction projection retracts its inclusion. -/
theorem cohomologyContraction_proj_comp_incl :
    𝒞.cohomologyContraction.proj ∘ₗ 𝒞.cohomologyContraction.incl = LinearMap.id :=
  𝒞.cohomologyContraction.proj_comp_incl

/-- The complementary idempotent of the cohomology contraction equals the homotopy commutator
with `𝒞.differential`. -/
theorem cohomologyContraction_complIdem_eq :
    contractionComplIdem 𝒞.cohomologyContraction =
      𝒞.differential ∘ₗ 𝒞.cohomologyContraction.homotopy +
        𝒞.cohomologyContraction.homotopy ∘ₗ 𝒞.differential :=
  contractionComplIdem_eq_homotopy_comm 𝒞.cohomologyContraction

/-- Canonical Karoubi isomorphism identifying the embedded cohomology total module with
`contractionKaroubiObj 𝒞.cohomologyContraction`. -/
noncomputable def cohomologyContractionKaroubiIso :
    (toKaroubi (ModuleCat.{max u v} K)).obj
        (ModuleCat.of K (TotalHom K 𝒞.CohomologyQuiver)) ≅
      contractionKaroubiObj 𝒞.cohomologyContraction :=
  contractionKaroubiIso 𝒞.cohomologyContraction

/-- Explicit definition of `cohomologyContractionKaroubiIso`. -/
theorem cohomologyContractionKaroubiIso_def :
    cohomologyContractionKaroubiIso 𝒞 = contractionKaroubiIso 𝒞.cohomologyContraction := by
  rw [cohomologyContractionKaroubiIso]

/-- The forward map of `cohomologyContractionKaroubiIso 𝒞` is the contraction inclusion. -/
@[simp]
theorem cohomologyContractionKaroubiIso_hom_f :
    (cohomologyContractionKaroubiIso 𝒞).hom.f =
      ModuleCat.ofHom 𝒞.cohomologyContraction.incl := by
  rw [cohomologyContractionKaroubiIso_def, contractionKaroubiIso_hom_f]

/-- The inverse map of `cohomologyContractionKaroubiIso 𝒞` is the contraction projection. -/
@[simp]
theorem cohomologyContractionKaroubiIso_inv_f :
    (cohomologyContractionKaroubiIso 𝒞).inv.f =
      ModuleCat.ofHom 𝒞.cohomologyContraction.proj := by
  rw [cohomologyContractionKaroubiIso_def, contractionKaroubiIso_inv_f]

end CohomologyContractionIdempotents

/-! ### 3. Hom-module extraction and direct-summand splitting -/

section HomCompatibleExtraction

universe u₁ u₂ v₁ v₂ w

variable {R : Type w} [CommRing R] {C : Type u₁} {D : Type u₂}
  [GradedLinearQuiver.{u₁, v₁, w} R C] [GradedLinearQuiver.{u₂, v₂, w} R D]
  {dC : Module.End R (TotalHom R C)} {dD : Module.End R (TotalHom R D)}
  {e : D ≃ C} {c : LinearSpecialContraction dC dD}

/-- Extracted hom-level inclusion map `Hom_D(X, Y) →ₗ[R] Hom_C(e X, e Y)` from a hom-compatible
special contraction. -/
noncomputable def homInclMap (_hc : c.IsHomCompatible e) (X Y : D) :
    homModule (R := R) X Y →ₗ[R] homModule (R := R) (e X) (e Y) :=
  homProjection (e X) (e Y) ∘ₗ c.incl ∘ₗ homInclusion X Y

/-- Definition of `homInclMap`. -/
theorem homInclMap_def (hc : c.IsHomCompatible e) (X Y : D) :
    homInclMap hc X Y = homProjection (e X) (e Y) ∘ₗ c.incl ∘ₗ homInclusion X Y := by
  rw [homInclMap]

/-- Extracted hom-level projection map `Hom_C(e X, e Y) →ₗ[R] Hom_D(X, Y)` from a hom-compatible
special contraction. -/
noncomputable def homProjMap (_hc : c.IsHomCompatible e) (X Y : D) :
    homModule (R := R) (e X) (e Y) →ₗ[R] homModule (R := R) X Y :=
  homProjection X Y ∘ₗ c.proj ∘ₗ homInclusion (e X) (e Y)

/-- Definition of `homProjMap`. -/
theorem homProjMap_def (hc : c.IsHomCompatible e) (X Y : D) :
    homProjMap hc X Y = homProjection X Y ∘ₗ c.proj ∘ₗ homInclusion (e X) (e Y) := by
  rw [homProjMap]

/-- Extracted hom-level contracting homotopy on `Hom_C(U, V)` from a hom-compatible special
contraction. -/
noncomputable def homHomotopyMap (_hc : c.IsHomCompatible e) (U V : C) :
    Module.End R (homModule (R := R) U V) :=
  homProjection U V ∘ₗ c.homotopy ∘ₗ homInclusion U V

/-- Definition of `homHomotopyMap`. -/
theorem homHomotopyMap_def (hc : c.IsHomCompatible e) (U V : C) :
    homHomotopyMap hc U V = homProjection U V ∘ₗ c.homotopy ∘ₗ homInclusion U V := by
  rw [homHomotopyMap]

/-- Including the hom-level inclusion agrees with the total contraction inclusion. -/
@[simp]
theorem homInclusion_homInclMap (hc : c.IsHomCompatible e) (X Y : D)
    (f : homModule (R := R) X Y) :
    homInclusion (R := R) (e X) (e Y) (homInclMap hc X Y f) =
      c.incl (homInclusion (R := R) X Y f) := by
  rw [homInclMap_def, LinearMap.comp_apply, LinearMap.comp_apply]
  exact homInclusion_homProjection_of_mem_range (hc.incl_homInclusion_mem X Y f)

/-- Including the hom-level projection agrees with the total contraction projection. -/
@[simp]
theorem homInclusion_homProjMap (hc : c.IsHomCompatible e) (X Y : D)
    (f : homModule (R := R) (e X) (e Y)) :
    homInclusion (R := R) X Y (homProjMap hc X Y f) =
      c.proj (homInclusion (R := R) (e X) (e Y) f) := by
  rw [homProjMap_def, LinearMap.comp_apply, LinearMap.comp_apply]
  exact homInclusion_homProjection_of_mem_range
    (hc.proj_mem_range (LinearMap.mem_range_self _ f))

/-- Including the hom-level homotopy agrees with the total contraction homotopy. -/
@[simp]
theorem homInclusion_homHomotopyMap (hc : c.IsHomCompatible e) (U V : C)
    (f : homModule (R := R) U V) :
    homInclusion (R := R) U V (homHomotopyMap hc U V f) =
      c.homotopy (homInclusion (R := R) U V f) := by
  rw [homHomotopyMap_def, LinearMap.comp_apply, LinearMap.comp_apply]
  exact homInclusion_homProjection_of_mem_range (hc.homotopy_homInclusion_mem U V f)

/-- On each hom module, `homProjMap` is a left inverse to `homInclMap`. -/
@[simp]
theorem homProjMap_comp_homInclMap (hc : c.IsHomCompatible e) (X Y : D) :
    homProjMap hc X Y ∘ₗ homInclMap hc X Y = LinearMap.id := by
  ext f
  apply homInclusion_injective X Y
  simp only [LinearMap.comp_apply, LinearMap.id_apply, homInclusion_homProjMap,
    homInclusion_homInclMap]
  exact c.proj_incl_apply (homInclusion (R := R) X Y f)

/-- Pointwise retraction of `homInclMap` by `homProjMap`. -/
@[simp]
theorem homProjMap_homInclMap_apply (hc : c.IsHomCompatible e) (X Y : D)
    (f : homModule (R := R) X Y) :
    homProjMap hc X Y (homInclMap hc X Y f) = f :=
  LinearMap.congr_fun (homProjMap_comp_homInclMap hc X Y) f

/-- On each hom module, `homInclMap ∘ homProjMap` is idempotent. -/
@[simp]
theorem homInclMap_comp_homProjMap_idempotent (hc : c.IsHomCompatible e) (X Y : D) :
    (homInclMap hc X Y ∘ₗ homProjMap hc X Y) ∘ₗ
        (homInclMap hc X Y ∘ₗ homProjMap hc X Y) =
      homInclMap hc X Y ∘ₗ homProjMap hc X Y := by
  rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc (homProjMap hc X Y),
    homProjMap_comp_homInclMap, LinearMap.id_comp]

/-- On each hom module, `homInclMap ∘ homProjMap` is an idempotent element. -/
theorem homInclMap_comp_homProjMap_isIdempotentElem (hc : c.IsHomCompatible e) (X Y : D) :
    IsIdempotentElem (homInclMap hc X Y ∘ₗ homProjMap hc X Y) := by
  rw [IsIdempotentElem, Module.End.mul_eq_comp, homInclMap_comp_homProjMap_idempotent]

/-- Private helper: the retract differential `dD` preserves the hom module `X ⟶ Y` when
extracted from `𝒞.differential`. -/
private lemma dD_homInclusion_mem_range (𝒞 : AInfinityCategory R C)
    {c : LinearSpecialContraction 𝒞.differential dD} (hc : c.IsHomCompatible e)
    (X Y : D) (f : homModule (R := R) X Y) :
    dD (homInclusion (R := R) X Y f) ∈ LinearMap.range (homInclusion (R := R) X Y) := by
  have h₁ : c.proj (c.incl (dD (homInclusion (R := R) X Y f))) =
      dD (homInclusion (R := R) X Y f) := c.proj_incl_apply _
  have h₂ : c.incl (dD (homInclusion (R := R) X Y f)) =
      𝒞.differential (c.incl (homInclusion (R := R) X Y f)) :=
    (c.dM_incl_apply (homInclusion (R := R) X Y f)).symm
  rw [← h₁, h₂]
  exact hc.proj_mem_range (𝒞.differential_mem_range (hc.incl_homInclusion_mem X Y f))

/-- Explicit hom-level special contraction from `(homModule (e X) (e Y), 𝒞.homDifferential (e X)
(e Y))` onto `(homModule X Y, homProjection X Y ∘ dD ∘ homInclusion X Y)` induced by a
hom-compatible total contraction. -/
noncomputable def homContractionOfIsHomCompatible (𝒞 : AInfinityCategory R C)
    {c : LinearSpecialContraction 𝒞.differential dD} (hc : c.IsHomCompatible e) (X Y : D) :
    LinearSpecialContraction (𝒞.homDifferential (e X) (e Y))
      (homProjection X Y ∘ₗ dD ∘ₗ homInclusion X Y) where
  incl := homInclMap hc X Y
  proj := homProjMap hc X Y
  homotopy := homHomotopyMap hc (e X) (e Y)
  dM_comp_incl := by
    ext f
    apply homInclusion_injective (e X) (e Y)
    simp only [LinearMap.comp_apply, 𝒞.homInclusion_homDifferential, homInclusion_homInclMap]
    rw [c.dM_incl_apply, homInclusion_homProjection_of_mem_range
      (dD_homInclusion_mem_range 𝒞 hc X Y f)]
  proj_comp_dM := by
    ext f
    apply homInclusion_injective X Y
    simp only [LinearMap.comp_apply, homInclusion_homProjMap, 𝒞.homInclusion_homDifferential]
    rw [c.proj_dM_apply, ← homInclusion_homProjMap hc X Y f,
      homInclusion_homProjection_of_mem_range (dD_homInclusion_mem_range 𝒞 hc X Y _)]
  proj_comp_incl := homProjMap_comp_homInclMap hc X Y
  dM_comp_homotopy_add_homotopy_comp_dM := by
    ext f
    apply homInclusion_injective (e X) (e Y)
    have h := LinearMap.congr_fun c.dM_comp_homotopy_add_homotopy_comp_dM
      (homInclusion (R := R) (e X) (e Y) f)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
      at h
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      map_add, map_sub, 𝒞.homInclusion_homDifferential, homInclusion_homHomotopyMap,
      homInclusion_homInclMap, homInclusion_homProjMap]
    exact h
  homotopy_comp_incl := by
    ext f
    apply homInclusion_injective (e X) (e Y)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero, homInclusion_homHomotopyMap,
      homInclusion_homInclMap]
    exact c.homotopy_incl_apply _
  proj_comp_homotopy := by
    ext f
    apply homInclusion_injective X Y
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero, homInclusion_homProjMap,
      homInclusion_homHomotopyMap]
    exact c.proj_homotopy_apply _
  homotopy_comp_homotopy := by
    ext f
    apply homInclusion_injective (e X) (e Y)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero, homInclusion_homHomotopyMap]
    exact c.homotopy_homotopy_apply _

/-- The inclusion of `homContractionOfIsHomCompatible` is `homInclMap`. -/
@[simp]
theorem homContractionOfIsHomCompatible_incl (𝒞 : AInfinityCategory R C)
    {c : LinearSpecialContraction 𝒞.differential dD} (hc : c.IsHomCompatible e) (X Y : D) :
    (homContractionOfIsHomCompatible 𝒞 hc X Y).incl = homInclMap hc X Y := by
  rw [homContractionOfIsHomCompatible]

/-- The projection of `homContractionOfIsHomCompatible` is `homProjMap`. -/
@[simp]
theorem homContractionOfIsHomCompatible_proj (𝒞 : AInfinityCategory R C)
    {c : LinearSpecialContraction 𝒞.differential dD} (hc : c.IsHomCompatible e) (X Y : D) :
    (homContractionOfIsHomCompatible 𝒞 hc X Y).proj = homProjMap hc X Y := by
  rw [homContractionOfIsHomCompatible]

/-- The homotopy of `homContractionOfIsHomCompatible` is `homHomotopyMap`. -/
@[simp]
theorem homContractionOfIsHomCompatible_homotopy (𝒞 : AInfinityCategory R C)
    {c : LinearSpecialContraction 𝒞.differential dD} (hc : c.IsHomCompatible e) (X Y : D) :
    (homContractionOfIsHomCompatible 𝒞 hc X Y).homotopy = homHomotopyMap hc (e X) (e Y) := by
  rw [homContractionOfIsHomCompatible]

/-- Explicit direct-summand linear equivalence splitting `Hom_C(e X, e Y)` into
`Hom_D(X, Y) × ker (homProjMap hc X Y)`. -/
noncomputable def homDirectSummandEquiv (hc : c.IsHomCompatible e) (X Y : D) :
    homModule (R := R) (e X) (e Y) ≃ₗ[R]
      homModule (R := R) X Y × LinearMap.ker (homProjMap hc X Y) where
  toFun f :=
    (homProjMap hc X Y f,
      ⟨f - homInclMap hc X Y (homProjMap hc X Y f), by
        rw [LinearMap.mem_ker, map_sub, homProjMap_homInclMap_apply, sub_self]⟩)
  invFun p := homInclMap hc X Y p.1 + p.2.1
  left_inv f := by
    dsimp only
    rw [add_sub_cancel]
  right_inv p := by
    ext
    · simp only [map_add, homProjMap_homInclMap_apply, LinearMap.mem_ker.mp p.2.2, add_zero]
    · simp only [map_add, homProjMap_homInclMap_apply, LinearMap.mem_ker.mp p.2.2, add_zero,
        add_sub_cancel_left]
  map_add' f g := by
    ext
    · simp [map_add]
    · simp only [Prod.snd_add, Submodule.coe_add, map_add, add_sub_add_comm]
  map_smul' r f := by
    ext
    · simp [map_smul]
    · simp only [RingHom.id_apply, Prod.smul_snd, SetLike.val_smul, map_smul, smul_sub]

/-- Forward evaluation of `homDirectSummandEquiv`. -/
@[simp]
theorem homDirectSummandEquiv_apply (hc : c.IsHomCompatible e) (X Y : D)
    (f : homModule (R := R) (e X) (e Y)) :
    homDirectSummandEquiv hc X Y f =
      (homProjMap hc X Y f,
        ⟨f - homInclMap hc X Y (homProjMap hc X Y f), by
          rw [LinearMap.mem_ker, map_sub, homProjMap_homInclMap_apply, sub_self]⟩) := by
  rw [homDirectSummandEquiv]
  rfl

/-- Inverse evaluation of `homDirectSummandEquiv`. -/
@[simp]
theorem homDirectSummandEquiv_symm_apply (hc : c.IsHomCompatible e) (X Y : D)
    (p : homModule (R := R) X Y × LinearMap.ker (homProjMap hc X Y)) :
    (homDirectSummandEquiv hc X Y).symm p = homInclMap hc X Y p.1 + p.2.1 := by
  rw [homDirectSummandEquiv]
  rfl

/-- A hom-compatible special contraction yields a retraction, split idempotence, complementary
direct-summand decomposition `IsCompl (range (homInclMap)) (ker (homProjMap))`, and linear
direct-summand equivalence on every hom module. -/
theorem isHomCompatible_directSummand_retract (hc : c.IsHomCompatible e) (X Y : D) :
    (homProjMap hc X Y ∘ₗ homInclMap hc X Y = LinearMap.id) ∧
      ((homInclMap hc X Y ∘ₗ homProjMap hc X Y) ∘ₗ (homInclMap hc X Y ∘ₗ homProjMap hc X Y) =
        homInclMap hc X Y ∘ₗ homProjMap hc X Y) ∧
      IsCompl (LinearMap.range (homInclMap hc X Y)) (LinearMap.ker (homProjMap hc X Y)) ∧
      Nonempty (homModule (R := R) (e X) (e Y) ≃ₗ[R]
        homModule (R := R) X Y × LinearMap.ker (homProjMap hc X Y)) := by
  refine ⟨homProjMap_comp_homInclMap hc X Y,
    homInclMap_comp_homProjMap_idempotent hc X Y, ?_, ⟨homDirectSummandEquiv hc X Y⟩⟩
  rw [isCompl_iff]
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro x ⟨y, rfl⟩ hx
    rw [LinearMap.mem_ker, homProjMap_homInclMap_apply] at hx
    subst hx
    exact map_zero _
  · rw [codisjoint_iff, eq_top_iff]
    intro f _
    have hsplit : f = homInclMap hc X Y (homProjMap hc X Y f) +
        (f - homInclMap hc X Y (homProjMap hc X Y f)) := (add_sub_cancel _ _).symm
    rw [hsplit]
    refine Submodule.add_mem_sup (LinearMap.mem_range_self _ _) ?_
    rw [LinearMap.mem_ker, map_sub, homProjMap_homInclMap_apply, sub_self]

/-- Specialization of `isHomCompatible_directSummand_retract` to the cohomology contraction of
an `A∞` category over a field. -/
theorem cohomologyContraction_homDirectSummand_retract {K : Type w} [Field K]
    {C : Type u₁} [GradedLinearQuiver.{u₁, v₁, w} K C]
    (𝒞 : AInfinityCategory K C) (X Y : 𝒞.CohomologyQuiver) :
    (homProjMap 𝒞.isHomCompatible_cohomologyContraction X Y ∘ₗ
        homInclMap 𝒞.isHomCompatible_cohomologyContraction X Y = LinearMap.id) ∧
      ((homInclMap 𝒞.isHomCompatible_cohomologyContraction X Y ∘ₗ
          homProjMap 𝒞.isHomCompatible_cohomologyContraction X Y) ∘ₗ
        (homInclMap 𝒞.isHomCompatible_cohomologyContraction X Y ∘ₗ
          homProjMap 𝒞.isHomCompatible_cohomologyContraction X Y) =
        homInclMap 𝒞.isHomCompatible_cohomologyContraction X Y ∘ₗ
          homProjMap 𝒞.isHomCompatible_cohomologyContraction X Y) ∧
      IsCompl (LinearMap.range (homInclMap 𝒞.isHomCompatible_cohomologyContraction X Y))
        (LinearMap.ker (homProjMap 𝒞.isHomCompatible_cohomologyContraction X Y)) ∧
      Nonempty (homModule (R := K) X.obj Y.obj ≃ₗ[K]
        homModule (R := K) X Y ×
          LinearMap.ker (homProjMap 𝒞.isHomCompatible_cohomologyContraction X Y)) := by
  rw [← 𝒞.cohomologyQuiverEquiv_apply X, ← 𝒞.cohomologyQuiverEquiv_apply Y]
  exact isHomCompatible_directSummand_retract 𝒞.isHomCompatible_cohomologyContraction X Y

end HomCompatibleExtraction

/-! ### 4. Zero-differential collapse and concrete formal DG category witnesses -/

section ZeroDifferentialCollapse

universe u v w

variable {K : Type w} [Field K] {C : Type u} [GradedLinearQuiver.{u, v, w} K C]
  (𝒞 : AInfinityCategory K C)

/-- When `𝒞.differential = 0`, the cohomology contraction projector `incl ∘ proj` collapses to the
identity. -/
@[scoped simp]
theorem cohomologyContraction_zeroDiff_id_simp (hdiff : 𝒞.differential = 0) :
    𝒞.cohomologyContraction.incl ∘ₗ 𝒞.cohomologyContraction.proj = LinearMap.id := by
  have hd : ∀ u : TotalHom K C, 𝒞.differential u = 0 := fun u ↦ LinearMap.congr_fun hdiff u
  ext x
  rw [LinearMap.comp_apply, LinearMap.id_apply, 𝒞.cohomologyContraction.incl_proj_apply x,
    hd, hd, map_zero, sub_zero, sub_zero]

/-- Pointwise collapse of `𝒞.cohomologyContraction.incl (𝒞.cohomologyContraction.proj x)` when
`𝒞.differential = 0`. -/
@[scoped simp]
theorem cohomologyContraction_zeroDiff_apply_simp (hdiff : 𝒞.differential = 0)
    (x : TotalHom K C) :
    𝒞.cohomologyContraction.incl (𝒞.cohomologyContraction.proj x) = x := by
  simpa using LinearMap.congr_fun (cohomologyContraction_zeroDiff_id_simp 𝒞 hdiff) x

/-- When `𝒞.differential = 0`, the contracting homotopy of `𝒞.cohomologyContraction` vanishes. -/
theorem cohomologyContraction_zeroDiff_homotopy_eq_zero (hdiff : 𝒞.differential = 0) :
    𝒞.cohomologyContraction.homotopy = 0 := by
  have hd : ∀ u : TotalHom K C, 𝒞.differential u = 0 := fun u ↦ LinearMap.congr_fun hdiff u
  ext x
  rw [← 𝒞.cohomologyContraction.homotopy_dM_homotopy_apply x, hd, map_zero, LinearMap.zero_apply]

/-- When `𝒞.differential = 0`, the hom-level projector `homInclMap ∘ homProjMap` collapses to the
identity on every hom module. -/
@[simp]
theorem cohomologyContraction_zeroDiff_hom_id_simp (hdiff : 𝒞.differential = 0)
    (X Y : 𝒞.CohomologyQuiver) :
    homInclMap 𝒞.isHomCompatible_cohomologyContraction X Y ∘ₗ
        homProjMap 𝒞.isHomCompatible_cohomologyContraction X Y =
      LinearMap.id := by
  ext f
  apply homInclusion_injective (𝒞.cohomologyQuiverEquiv X) (𝒞.cohomologyQuiverEquiv Y)
  simp only [LinearMap.comp_apply, LinearMap.id_apply, homInclusion_homInclMap,
    homInclusion_homProjMap]
  exact cohomologyContraction_zeroDiff_apply_simp 𝒞 hdiff
    (homInclusion (𝒞.cohomologyQuiverEquiv X) (𝒞.cohomologyQuiverEquiv Y) f)

/-- An `A∞` category over a field is minimal if and only if its cohomology contraction projector
`incl ∘ proj` equals the identity. -/
theorem isMinimal_iff_cohomologyContraction_incl_comp_proj_eq_id :
    𝒞.IsMinimal ↔
      𝒞.cohomologyContraction.incl ∘ₗ 𝒞.cohomologyContraction.proj = LinearMap.id := by
  rw [AInfinityAlgebra.isMinimal_def]
  constructor
  · intro hdiff
    exact cohomologyContraction_zeroDiff_id_simp 𝒞 hdiff
  · intro hid
    calc
      𝒞.differential
        = 𝒞.differential ∘ₗ LinearMap.id := (LinearMap.comp_id _).symm
      _ = 𝒞.differential ∘ₗ (𝒞.cohomologyContraction.incl ∘ₗ 𝒞.cohomologyContraction.proj) := by
          rw [hid]
      _ = (𝒞.differential ∘ₗ 𝒞.cohomologyContraction.incl) ∘ₗ 𝒞.cohomologyContraction.proj :=
          (LinearMap.comp_assoc _ _ _).symm
      _ = (𝒞.cohomologyContraction.incl ∘ₗ 0) ∘ₗ 𝒞.cohomologyContraction.proj := by
          rw [𝒞.cohomologyContraction.dM_comp_incl]
      _ = 0 := by
          rw [LinearMap.comp_zero, LinearMap.zero_comp]

end ZeroDifferentialCollapse

section ConcreteWitnesses

/-- Injectivity of `DGCategory.homLof`, derived from the linear equivalence
`DGCategory.grHomEquiv` without unfolding `DGCategory.homLof`. -/
private lemma homLof_injective {R : Type*} [CommRing R] {C : Type*} [DGCategory R C]
    (X Y : C) (n : ℤ) :
    Function.Injective (DGCategory.homLof (R := R) X Y n) := by
  intro f g hfg
  apply (DGCategory.grHomEquiv (R := R) X Y n).injective
  apply Subtype.ext
  rw [DGCategory.coe_grHomEquiv, DGCategory.coe_grHomEquiv, hfg]

/-- Submodule selecting `ℚ` in degree `(Y : ℤ) - (X : ℤ)` for `X ≤ Y` on `Fin 3`, and `⊥`
otherwise. -/
private def triUpperSub (X Y : Fin 3) (n : ℤ) : Submodule ℚ ℚ :=
  if X ≤ Y ∧ n = (Y : ℤ) - (X : ℤ) then ⊤ else ⊥

private lemma triUpperSub_self_zero (X : Fin 3) : (1 : ℚ) ∈ triUpperSub X X 0 := by
  simp [triUpperSub]

private lemma mul_mem_triUpperSub {X Y Z : Fin 3} {p q n : ℤ} (h : p + q = n)
    {f : { r : ℚ // r ∈ triUpperSub X Y p }} {g : { r : ℚ // r ∈ triUpperSub Y Z q }} :
    f.1 * g.1 ∈ triUpperSub X Z n := by
  by_cases hXY : X ≤ Y ∧ p = (Y : ℤ) - (X : ℤ)
  · by_cases hYZ : Y ≤ Z ∧ q = (Z : ℤ) - (Y : ℤ)
    · have hXZ : X ≤ Z := le_trans hXY.1 hYZ.1
      have hn : n = (Z : ℤ) - (X : ℤ) := by omega
      simp [triUpperSub, hXZ, hn]
    · have hg : g.1 = 0 := by simpa [triUpperSub, hYZ] using g.2
      simp [hg]
  · have hf : f.1 = 0 := by simpa [triUpperSub, hXY] using f.2
    simp [hf]

/-- Zero-differential cochain complex on `Fin 3` concentrated in degree `(Y : ℤ) - (X : ℤ)`. -/
private noncomputable def triHomComplex (X Y : Fin 3) : CochainComplex (ModuleCat.{0} ℚ) ℤ where
  X n := ModuleCat.of ℚ { q : ℚ // q ∈ triUpperSub X Y n }
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := Limits.zero_comp

/-- Explicit DG category data for the formal zero-differential upper-triangular category on
`Fin 3`. -/
private noncomputable def triDGCategoryData : DGCategoryData ℚ (Fin 3) where
  hom := triHomComplex
  comp {X Y Z} p q n h :=
    LinearMap.mk₂ ℚ (fun f g ↦ ⟨f.1 * g.1, mul_mem_triUpperSub h⟩)
      (fun f₁ f₂ g ↦ Subtype.ext (add_mul f₁.1 f₂.1 g.1))
      (fun r f g ↦ Subtype.ext (mul_assoc r f.1 g.1))
      (fun f g₁ g₂ ↦ Subtype.ext (mul_add f.1 g₁.1 g₂.1))
      (fun r f g ↦ Subtype.ext (mul_left_comm f.1 r g.1))
  id X := ⟨1, triUpperSub_self_zero X⟩
  d_comp {X Y Z p q n} _ f g := by
    dsimp only [triHomComplex] at f g ⊢
    apply Subtype.ext
    change (0 : ℚ) = 0 * g.1 + p.negOnePow • (f.1 * 0)
    simp
  comp_assoc _ _ _ f g k := Subtype.ext (mul_assoc f.1 g.1 k.1)
  id_comp g := Subtype.ext (one_mul g.1)
  comp_id f := Subtype.ext (mul_one f.1)

/-- Private helper constructing a `SplitIdempotentFamily` on a single idempotent endomorphism
of `ModuleCat ℚ` from a retract pair. -/
private noncomputable def retractSplitFamily {M N : ModuleCat.{0} ℚ}
    (i : N ⟶ M) (p : M ⟶ N) (hip : i ≫ p = 𝟙 N) :
    SplitIdempotentFamily (fun _ : Unit ↦ CategoryTheory.End.of (p ≫ i)) where
  summand _ := N
  ι _ := i
  π _ := p
  ι_π_self _ := hip
  π_ι_eq _ := rfl

/-- Positive formal DG category witness over `ℚ` on `Fin 3` with zero differential:
`𝒞.differential = 0`, `𝒞.StrictlyUnital`, nontrivial composition `𝒞.comp 0 1 2 ≠ 0`,
collapsed cohomology contraction projector `incl ∘ proj = id`, zero homotopy `homotopy = 0`,
hom-compatibility, and nontrivial split idempotent on `homModule 0 1`. -/
theorem formalDGCategory_contraction_witness :
    ∃ (q : GradedLinearQuiver.{0, 0, 0} ℚ (Fin 3))
      (𝒞 : @AInfinityCategory ℚ _ (Fin 3) q),
      Nontrivial (Fin 3) ∧
      𝒞.differential = 0 ∧
      𝒞.StrictlyUnital ∧
      𝒞.comp 0 1 2 ≠ 0 ∧
      𝒞.cohomologyContraction.incl ∘ₗ 𝒞.cohomologyContraction.proj = LinearMap.id ∧
      𝒞.cohomologyContraction.homotopy = 0 ∧
      𝒞.cohomologyContraction.IsHomCompatible 𝒞.cohomologyQuiverEquiv ∧
      Nontrivial (homModule (R := ℚ) (0 : Fin 3) 1) ∧
      let hc := 𝒞.isHomCompatible_cohomologyContraction
      let p₀₁ := homInclMap hc ⟨0⟩ ⟨1⟩ ∘ₗ homProjMap hc ⟨0⟩ ⟨1⟩
      p₀₁ ∘ₗ p₀₁ = p₀₁ ∧
        p₀₁ ≠ 0 ∧
        homProjMap hc ⟨0⟩ ⟨1⟩ ∘ₗ homInclMap hc ⟨0⟩ ⟨1⟩ = LinearMap.id := by
  let _instDG : DGCategory ℚ (Fin 3) := triDGCategoryData.toDGCategory
  let q : GradedLinearQuiver.{0, 0, 0} ℚ (Fin 3) := DGCategory.gradedLinearQuiver ℚ (Fin 3)
  let 𝒞 : AInfinityCategory ℚ (Fin 3) := DGCategory.toAInfinityCategory ℚ (Fin 3)
  have hdiff : 𝒞.differential = 0 := by
    refine totalHom_linearMap_ext fun X Y f ↦ ?_
    rw [LinearMap.zero_apply, ← 𝒞.homInclusion_homDifferential]
    suffices hz : 𝒞.homDifferential X Y f = 0 by rw [hz, map_zero]
    induction f using DGCategory.homModule_induction with
    | zero => exact map_zero _
    | add f₁ f₂ hf₁ hf₂ => rw [map_add, hf₁, hf₂, add_zero]
    | homLof n f =>
      rw [DGCategory.homDifferential_toAInfinityCategory_homLof,
        DGCategoryData.dgDifferential_toDGCategory]
      have hz : ((triDGCategoryData.hom X Y).d n (n + 1)).hom f = 0 := rfl
      rw [hz, map_zero]
  have hcomp : 𝒞.comp 0 1 2 ≠ 0 := by
    intro h0
    let f₀₁ : DGHom ℚ 1 (0 : Fin 3) 1 := ⟨1, by simp [triUpperSub]⟩
    let g₁₂ : DGHom ℚ 1 (1 : Fin 3) 2 := ⟨1, by simp [triUpperSub]⟩
    have h1 : 𝒞.comp 0 1 2 (DGCategory.homLof 1 2 1 g₁₂)
        (DGCategory.homLof 0 1 1 f₀₁) = 0 := by
      rw [h0, LinearMap.zero_apply, LinearMap.zero_apply]
    rw [DGCategory.comp_toAInfinityCategory_homLof, DGCategoryData.dgComp_toDGCategory] at h1
    have hsign : ((1 : ℤ) * 1).negOnePow = (-1 : ℤˣ) := by decide
    rw [hsign, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul, neg_eq_zero,
      ← map_zero (DGCategory.homLof (R := ℚ) (0 : Fin 3) 2 (1 + 1))] at h1
    have h2 := congrArg Subtype.val (homLof_injective (0 : Fin 3) 2 (1 + 1) h1)
    have hval : (triDGCategoryData.comp 1 1 (1 + 1) rfl f₀₁ g₁₂).1 = 1 := by
      change (1 : ℚ) * 1 = 1
      ring
    rw [hval] at h2
    exact one_ne_zero h2
  have hne₀₁ : Nontrivial (homModule (R := ℚ) (0 : Fin 3) 1) := by
    refine ⟨⟨DGCategory.homLof 0 1 1 ⟨1, by simp [triUpperSub]⟩, 0, fun h0 ↦ ?_⟩⟩
    rw [← map_zero (DGCategory.homLof (R := ℚ) (0 : Fin 3) 1 1)] at h0
    have h1 := congrArg Subtype.val (homLof_injective (0 : Fin 3) 1 1 h0)
    exact one_ne_zero h1
  have hne_equiv :
      Nontrivial (homModule (R := ℚ) (𝒞.cohomologyQuiverEquiv ⟨0⟩)
        (𝒞.cohomologyQuiverEquiv ⟨1⟩)) := by
    rw [𝒞.cohomologyQuiverEquiv_apply, 𝒞.cohomologyQuiverEquiv_apply]
    exact hne₀₁
  have hp₀₁_ne : homInclMap 𝒞.isHomCompatible_cohomologyContraction ⟨0⟩ ⟨1⟩ ∘ₗ
      homProjMap 𝒞.isHomCompatible_cohomologyContraction ⟨0⟩ ⟨1⟩ ≠ 0 := by
    rw [cohomologyContraction_zeroDiff_hom_id_simp 𝒞 hdiff]
    intro h0
    obtain ⟨x, y, hxy⟩ := hne_equiv.exists_pair_ne
    have hx' := LinearMap.congr_fun h0 x
    have hy' := LinearMap.congr_fun h0 y
    simp only [LinearMap.id_apply, LinearMap.zero_apply] at hx' hy'
    exact hxy (hx'.trans hy'.symm)
  let _splitFam := retractSplitFamily
    (ModuleCat.ofHom (homInclMap 𝒞.isHomCompatible_cohomologyContraction ⟨0⟩ ⟨1⟩))
    (ModuleCat.ofHom (homProjMap 𝒞.isHomCompatible_cohomologyContraction ⟨0⟩ ⟨1⟩))
    (by
      rw [← ModuleCat.ofHom_comp, homProjMap_comp_homInclMap, ModuleCat.ofHom_id])
  exact ⟨q, 𝒞, inferInstance, hdiff, DGCategory.strictlyUnital_toAInfinityCategory, hcomp,
    cohomologyContraction_zeroDiff_id_simp 𝒞 hdiff,
    cohomologyContraction_zeroDiff_homotopy_eq_zero 𝒞 hdiff,
    𝒞.isHomCompatible_cohomologyContraction, hne₀₁,
    homInclMap_comp_homProjMap_idempotent 𝒞.isHomCompatible_cohomologyContraction ⟨0⟩ ⟨1⟩,
    hp₀₁_ne,
    homProjMap_comp_homInclMap 𝒞.isHomCompatible_cohomologyContraction ⟨0⟩ ⟨1⟩⟩

/-- Submodule selecting `ℚ` on diagonal degree `0` and on `(0, 1)` in degrees `0` and `1` on
`Fin 2`. -/
private def twoUpperSub (X Y : Fin 2) (n : ℤ) : Submodule ℚ ℚ :=
  if (X = Y ∧ n = 0) ∨ (X = 0 ∧ Y = 1 ∧ (n = 0 ∨ n = 1)) then ⊤ else ⊥

private lemma mem_twoUpperSub_iff {X Y : Fin 2} {n : ℤ} {q : ℚ} :
    q ∈ twoUpperSub X Y n ↔
      ((X = Y ∧ n = 0) ∨ (X = 0 ∧ Y = 1 ∧ (n = 0 ∨ n = 1))) ∨ q = 0 := by
  simp only [twoUpperSub]
  split_ifs with h <;> simp [h]

private lemma twoUpperSub_self_zero (X : Fin 2) : (1 : ℚ) ∈ twoUpperSub X X 0 := by
  simp [twoUpperSub]

private lemma mul_mem_twoUpperSub {X Y Z : Fin 2} {p q n : ℤ} (h : p + q = n)
    {f : { r : ℚ // r ∈ twoUpperSub X Y p }} {g : { r : ℚ // r ∈ twoUpperSub Y Z q }} :
    f.1 * g.1 ∈ twoUpperSub X Z n := by
  rw [mem_twoUpperSub_iff]
  have hf := mem_twoUpperSub_iff.mp f.2
  have hg := mem_twoUpperSub_iff.mp g.2
  rcases hf with hf | hf0
  · rcases hg with hg | hg0
    · left
      fin_cases X <;> fin_cases Y <;> fin_cases Z <;> simp_all
    · right
      simp [hg0]
  · right
    simp [hf0]

/-- Differential on the `Fin 2` upper-triangular Hom complex: the identity `ℚ → ℚ` from degree `0`
to degree `1` on `(0, 1)`, and `0` everywhere else. -/
private noncomputable def twoHomDiff (X Y : Fin 2) (i j : ℤ) :
    ModuleCat.of ℚ { q : ℚ // q ∈ twoUpperSub X Y i } ⟶
      ModuleCat.of ℚ { q : ℚ // q ∈ twoUpperSub X Y j } :=
  if h : X = 0 ∧ Y = 1 ∧ i = 0 ∧ j = 1 then
    ModuleCat.ofHom
      { toFun := fun f ↦ ⟨f.1, by simp [twoUpperSub, h.1, h.2.1, h.2.2.2]⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  else 0

private lemma twoHomDiff_apply_val (X Y : Fin 2) (i j : ℤ)
    (f : { q : ℚ // q ∈ twoUpperSub X Y i }) :
    ((twoHomDiff X Y i j).hom f).1 =
      if X = 0 ∧ Y = 1 ∧ i = 0 ∧ j = 1 then f.1 else 0 := by
  by_cases h : X = 0 ∧ Y = 1 ∧ i = 0 ∧ j = 1
  · simp [twoHomDiff, h]
  · simp [twoHomDiff, h]

/-- Upper-triangular cochain complex on `Fin 2` with nontrivial differential on `(0, 1)`. -/
private noncomputable def twoHomComplex (X Y : Fin 2) : CochainComplex (ModuleCat.{0} ℚ) ℤ where
  X n := ModuleCat.of ℚ { q : ℚ // q ∈ twoUpperSub X Y n }
  d := twoHomDiff X Y
  shape i j hij := by
    have hij' : i + 1 ≠ j := hij
    simp only [twoHomDiff]
    rw [dite_eq_right_iff]
    intro ⟨_, _, hi, hj⟩
    omega
  d_comp_d' i j k hij hjk := by
    have hij' : i + 1 = j := hij
    have hjk' : j + 1 = k := hjk
    ext f
    change ((twoHomDiff X Y j k).hom ((twoHomDiff X Y i j).hom f)).1 = 0
    rw [twoHomDiff_apply_val, twoHomDiff_apply_val]
    split_ifs <;> first | rfl | omega

/-- Explicit DG category data for the `Fin 2` upper-triangular category with nonzero differential on
`Hom(0, 1)`. -/
private noncomputable def twoDGCategoryData : DGCategoryData ℚ (Fin 2) where
  hom := twoHomComplex
  comp {X Y Z} p q n h :=
    LinearMap.mk₂ ℚ (fun f g ↦ ⟨f.1 * g.1, mul_mem_twoUpperSub h⟩)
      (fun f₁ f₂ g ↦ Subtype.ext (add_mul f₁.1 f₂.1 g.1))
      (fun r f g ↦ Subtype.ext (mul_assoc r f.1 g.1))
      (fun f g₁ g₂ ↦ Subtype.ext (mul_add f.1 g₁.1 g₂.1))
      (fun r f g ↦ Subtype.ext (mul_left_comm f.1 r g.1))
  id X := ⟨1, twoUpperSub_self_zero X⟩
  d_comp {X Y Z p q n} h f g := by
    dsimp only [twoHomComplex] at f g ⊢
    apply Subtype.ext
    change ((twoHomDiff X Z n (n + 1)).hom ⟨f.1 * g.1, _⟩).1 =
      ((twoHomDiff X Y p (p + 1)).hom f).1 * g.1 +
        p.negOnePow • (f.1 * ((twoHomDiff Y Z q (q + 1)).hom g).1)
    rw [twoHomDiff_apply_val, twoHomDiff_apply_val, twoHomDiff_apply_val,
      Units.smul_def, zsmul_eq_mul]
    have hf := mem_twoUpperSub_iff.mp f.2
    have hg := mem_twoUpperSub_iff.mp g.2
    rcases hf with hf | hf0
    · rcases hg with hg | hg0
      · fin_cases X <;> fin_cases Y <;> fin_cases Z <;> simp_all
        all_goals split_ifs <;> simp_all
      · simp [hg0]
    · simp [hf0]
  comp_assoc _ _ _ f g k := Subtype.ext (mul_assoc f.1 g.1 k.1)
  id_comp g := Subtype.ext (one_mul g.1)
  comp_id f := Subtype.ext (mul_one f.1)

/-- Negative sharpness witness: there exists a concrete `Fin 2` upper-triangular DG category over
`ℚ` with nonzero differential (`d 0 1 = id` from degree `0` to `1`) for which `𝒞.differential ≠ 0`
and the cohomology contraction projector `incl ∘ proj` does not equal the identity. -/
theorem exists_nonzeroDiff_cohomologyContraction_projIncl_ne_id :
    ∃ (q : GradedLinearQuiver.{0, 0, 0} ℚ (Fin 2))
      (𝒞 : @AInfinityCategory ℚ _ (Fin 2) q),
      𝒞.differential ≠ 0 ∧
      𝒞.cohomologyContraction.incl ∘ₗ 𝒞.cohomologyContraction.proj ≠ LinearMap.id := by
  let _instDG : DGCategory ℚ (Fin 2) := twoDGCategoryData.toDGCategory
  let q : GradedLinearQuiver.{0, 0, 0} ℚ (Fin 2) := DGCategory.gradedLinearQuiver ℚ (Fin 2)
  let 𝒞 : AInfinityCategory ℚ (Fin 2) := DGCategory.toAInfinityCategory ℚ (Fin 2)
  have hdiff_ne : 𝒞.differential ≠ 0 := by
    intro h0
    let f₀₁ : DGHom ℚ 0 (0 : Fin 2) 1 := ⟨1, by simp [twoUpperSub]⟩
    have h1 : homProjection (0 : Fin 2) 1
        (𝒞.differential (homInclusion (0 : Fin 2) 1 (DGCategory.homLof 0 1 0 f₀₁))) = 0 := by
      rw [h0, LinearMap.zero_apply, map_zero]
    rw [← 𝒞.homInclusion_homDifferential, homProjection_homInclusion,
      DGCategory.homDifferential_toAInfinityCategory_homLof,
      DGCategoryData.dgDifferential_toDGCategory,
      ← map_zero (DGCategory.homLof (R := ℚ) (0 : Fin 2) 1 (0 + 1))] at h1
    have h2 := congrArg Subtype.val (homLof_injective (0 : Fin 2) 1 (0 + 1) h1)
    have h3 : (((twoDGCategoryData.hom 0 1).d 0 (0 + 1)).hom f₀₁).1 = 1 := by
      change ((twoHomDiff 0 1 0 (0 + 1)).hom f₀₁).1 = 1
      rw [twoHomDiff_apply_val]
      simp
    rw [h3] at h2
    exact one_ne_zero h2
  have hproj_ne : 𝒞.cohomologyContraction.incl ∘ₗ 𝒞.cohomologyContraction.proj ≠ LinearMap.id := by
    intro hid
    have hmin : 𝒞.IsMinimal :=
      (isMinimal_iff_cohomologyContraction_incl_comp_proj_eq_id 𝒞).mpr hid
    exact hdiff_ne ((AInfinityAlgebra.isMinimal_def 𝒞.toAInfinityAlgebra).mp hmin)
  exact ⟨q, 𝒞, hdiff_ne, hproj_ne⟩

end ConcreteWitnesses

end CategoryTheory.AInfMonoidalRelAdjInterop
