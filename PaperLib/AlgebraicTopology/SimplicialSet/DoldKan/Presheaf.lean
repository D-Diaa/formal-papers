module

public import Mathlib.AlgebraicTopology.DoldKan.Equivalence
public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.Whiskering
public import TauCeti.Algebra.Homology.ShortComplex.Colimit
public import PaperLib.AlgebraicTopology.SimplicialSet.DoldKan.CochainShift

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Zero
import TauCeti.CategoryTheory.Sites.CoefficientEquivalence
import TauCeti.CategoryTheory.Sites.Whiskering

/-!
# Presheaf and Sheaf Dold–Kan Equivalences and Base-Comma Filtered Colimits

This module lifts the pseudoabelian and abelian Dold–Kan equivalences to presheaves and sheaves on
categories and Grothendieck sites, defines Eilenberg–Mac Lane simplicial presheaves and simplicial
homotopy group objects for chain and cochain presheaves, and proves that pullback simplicial
homotopy groups along $u : \mathcal{B} \to \mathcal{T}$ commute with colimits over the base comma
category $(u^{\mathrm{op}} \downarrow X^{\mathrm{op}})$, with a concrete `AddCommGrpCat.{0}`
witness on `Fin 2`.

## Main declarations

- `PaperLib.CategoryTheory.Idempotents.DoldKan.presheafN`,
  `PaperLib.CategoryTheory.Idempotents.DoldKan.presheafΓ`,
  `PaperLib.CategoryTheory.Idempotents.DoldKan.presheafEquivalence`,
  `PaperLib.CategoryTheory.Idempotents.DoldKan.sheafN`,
  `PaperLib.CategoryTheory.Idempotents.DoldKan.sheafΓ`,
  `PaperLib.CategoryTheory.Idempotents.DoldKan.sheafEquivalence`: pseudoabelian presheaf and sheaf
  Dold–Kan equivalences and limit/colimit preservation instances on `Idempotents.DoldKan.N` and `Γ`.
- `PaperLib.CategoryTheory.presheafNormalizedMooreComplex`,
  `PaperLib.CategoryTheory.presheafDoldKanGamma`,
  `PaperLib.CategoryTheory.presheafDoldKanEquivalence`,
  `PaperLib.CategoryTheory.sheafNormalizedMooreComplex`,
  `PaperLib.CategoryTheory.sheafDoldKanGamma`,
  `PaperLib.CategoryTheory.sheafDoldKanEquivalence`,
  `PaperLib.CategoryTheory.sheafΓCompDoldKanNIso`,
  `PaperLib.CategoryTheory.sheafΓCompDoldKanGammaIso`: abelian presheaf and sheaf Dold–Kan
  equivalences with evaluation, restriction, forgetful, and global-sections natural isomorphisms.
- `PaperLib.CategoryTheory.doldKanKPresheaf`,
  `PaperLib.CategoryTheory.doldKanCochainKPresheaf`,
  `PaperLib.CategoryTheory.doldKanPiFunctor`,
  `PaperLib.CategoryTheory.doldKanPiObj`,
  `PaperLib.CategoryTheory.doldKanPiMap`,
  `PaperLib.CategoryTheory.doldKanPiIsoCohomology`,
  `PaperLib.CategoryTheory.doldKanCochainPiIsoCohomology`,
  `PaperLib.CategoryTheory.isZero_doldKanCochainPiObj`: Eilenberg–Mac Lane simplicial presheaves,
  simplicial homotopy group functors/objects, homology/cohomology isomorphisms, and higher-degree
  vanishing.
- `PaperLib.CategoryTheory.isFiltered_costructuredArrow_op_iff_isCofiltered_structuredArrow`,
  `PaperLib.CategoryTheory.isFiltered_costructuredArrow_op_of_representablyFlat`,
  `PaperLib.CategoryTheory.preservesColimitsOfShape_costructuredArrow_homologyFunctor`,
  `PaperLib.CategoryTheory.preservesColimitsOfShape_costructuredArrow_of_representablyFlat`, and
`PaperLib.CategoryTheory.preservesColimitsOfShape_costructuredArrow_of_isCofiltered_structuredArrow`
  (base-comma filteredness duality and $(\mathrm{AB5})$ homology colimit preservation).
- `PaperLib.CategoryTheory.doldKanPullbackPiIsoColimCohomology`,
  `PaperLib.CategoryTheory.ι_doldKanPullbackPiIsoColimCohomology_inv`,
  `PaperLib.CategoryTheory.doldKanCochainPullbackPiIsoColimCohomology`,
  `PaperLib.CategoryTheory.ι_doldKanCochainPullbackPiIsoColimCohomology_inv`,
  `PaperLib.CategoryTheory.doldKanPullbackPiIsoColimCohomologyOfAB5`,
  `PaperLib.CategoryTheory.doldKanCochainPullbackPiIsoColimCohomologyOfAB5`: commutation of
  pullback homotopy groups with base-comma colimits and `AB5OfSize` / cofiltered / flat
  specializations.
- `PaperLib.CategoryTheory.mulTwoCochainPresheaf`,
  `PaperLib.CategoryTheory.isFiltered_costructuredArrow_id_fin_two_zero`,
  `PaperLib.CategoryTheory.not_isZero_doldKanCochainPullbackPi_mulTwo`,
  `PaperLib.CategoryTheory.isZero_doldKanCochainPiObj_mulTwo_above`,
  `PaperLib.CategoryTheory.nontrivial_doldKanCochainPullbackPi_mulTwo`: `AddCommGrpCat.{0}`
  witness on `Fin 2`.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

section PseudoabelianPresheafSheaf

open CategoryTheory.Idempotents.DoldKan

namespace PaperLib.CategoryTheory.Idempotents.DoldKan

universe w₁ w₂

variable {C C' : Type*} [Category* C] [Category* C']
variable {D : Type*} [Category* D] [Preadditive D] [IsIdempotentComplete D]
  [Limits.HasFiniteCoproducts D]

/-- `CategoryTheory.Idempotents.DoldKan.N` is an equivalence of categories. -/
scoped instance instIsEquivalenceN : (N (C := D)).IsEquivalence :=
  (equivalence (C := D)).isEquivalence_functor

/-- `CategoryTheory.Idempotents.DoldKan.Γ` is an equivalence of categories. -/
scoped instance instIsEquivalenceΓ : (Γ (C := D)).IsEquivalence :=
  (equivalence (C := D)).isEquivalence_inverse

/-- `CategoryTheory.Idempotents.DoldKan.N` preserves colimits of every size. -/
scoped instance instPreservesColimitsN :
    Limits.PreservesColimitsOfSize.{w₁, w₂} (N : SimplicialObject D ⥤ ChainComplex D ℕ) :=
  (equivalence (C := D)).toAdjunction.leftAdjoint_preservesColimits

/-- `CategoryTheory.Idempotents.DoldKan.N` preserves limits of every size. -/
scoped instance instPreservesLimitsN :
    Limits.PreservesLimitsOfSize.{w₁, w₂} (N : SimplicialObject D ⥤ ChainComplex D ℕ) :=
  (equivalence (C := D)).symm.toAdjunction.rightAdjoint_preservesLimits

/-- `CategoryTheory.Idempotents.DoldKan.Γ` preserves colimits of every size. -/
scoped instance instPreservesColimitsΓ :
    Limits.PreservesColimitsOfSize.{w₁, w₂} (Γ : ChainComplex D ℕ ⥤ SimplicialObject D) :=
  (equivalence (C := D)).symm.toAdjunction.leftAdjoint_preservesColimits

/-- `CategoryTheory.Idempotents.DoldKan.Γ` preserves limits of every size. -/
scoped instance instPreservesLimitsΓ :
    Limits.PreservesLimitsOfSize.{w₁, w₂} (Γ : ChainComplex D ℕ ⥤ SimplicialObject D) :=
  (equivalence (C := D)).toAdjunction.rightAdjoint_preservesLimits

variable (C D) in
/-- **Objectwise pseudoabelian Dold–Kan functor $N_{\mathcal{C}}$ on presheaves**: postcomposition
with `CategoryTheory.Idempotents.DoldKan.N`. -/
@[expose] noncomputable def presheafN : (Cᵒᵖ ⥤ SimplicialObject D) ⥤ (Cᵒᵖ ⥤ ChainComplex D ℕ) :=
  (Functor.whiskeringRight Cᵒᵖ (SimplicialObject D) (ChainComplex D ℕ)).obj N

variable (C D) in
/-- **Objectwise pseudoabelian Dold–Kan inverse functor $\Gamma_{\mathcal{C}}$ on presheaves**:
postcomposition with `CategoryTheory.Idempotents.DoldKan.Γ`. -/
@[expose] noncomputable def presheafΓ : (Cᵒᵖ ⥤ ChainComplex D ℕ) ⥤ (Cᵒᵖ ⥤ SimplicialObject D) :=
  (Functor.whiskeringRight Cᵒᵖ (ChainComplex D ℕ) (SimplicialObject D)).obj Γ

variable (C D) in
/-- **Objectwise pseudoabelian Dold–Kan equivalence on presheaves**:
$(\mathcal{C}^{\mathrm{op}} \to \mathrm{Simp}(\mathcal{D})) \simeq
(\mathcal{C}^{\mathrm{op}} \to \mathrm{Ch}_{\ge 0}(\mathcal{D}))$. -/
@[expose] noncomputable def presheafEquivalence :
    (Cᵒᵖ ⥤ SimplicialObject D) ≌ (Cᵒᵖ ⥤ ChainComplex D ℕ) :=
  (equivalence (C := D)).congrRight

variable (C D) in
/-- The forward functor of `presheafEquivalence` is `presheafN`. -/
@[simp, grind =] theorem presheafEquivalence_functor :
    (presheafEquivalence C D).functor = presheafN C D := rfl

variable (C D) in
/-- The inverse functor of `presheafEquivalence` is `presheafΓ`. -/
@[simp, grind =] theorem presheafEquivalence_inverse :
    (presheafEquivalence C D).inverse = presheafΓ C D := rfl

/-- Evaluation of `presheafN` on a simplicial presheaf at an object `U`. -/
@[simp, grind =] theorem presheafN_obj_obj (F : Cᵒᵖ ⥤ SimplicialObject D) (U : Cᵒᵖ) :
    ((presheafN C D).obj F).obj U = N.obj (F.obj U) := rfl

/-- Component at `U` of the morphism induced by `presheafN`. -/
@[simp, grind =] theorem presheafN_map_app {F G : Cᵒᵖ ⥤ SimplicialObject D} (f : F ⟶ G) (U : Cᵒᵖ) :
    ((presheafN C D).map f).app U = N.map (f.app U) := rfl

/-- Evaluation of `presheafΓ` on a chain-complex presheaf at an object `U`. -/
@[simp, grind =] theorem presheafΓ_obj_obj (K : Cᵒᵖ ⥤ ChainComplex D ℕ) (U : Cᵒᵖ) :
    ((presheafΓ C D).obj K).obj U = Γ.obj (K.obj U) := rfl

/-- Component at `U` of the morphism induced by `presheafΓ`. -/
@[simp, grind =] theorem presheafΓ_map_app {K L : Cᵒᵖ ⥤ ChainComplex D ℕ} (f : K ⟶ L) (U : Cᵒᵖ) :
    ((presheafΓ C D).map f).app U = Γ.map (f.app U) := rfl

variable (C D) in
/-- Naturality of `PaperLib.CategoryTheory.Idempotents.DoldKan.presheafN` with evaluation at
$U$. -/
@[expose, simps!] noncomputable def presheafNCompEvaluationIso (U : Cᵒᵖ) :
    presheafN C D ⋙ (evaluation Cᵒᵖ (ChainComplex D ℕ)).obj U ≅
      (evaluation Cᵒᵖ (SimplicialObject D)).obj U ⋙ N := Iso.refl _

variable (C D) in
/-- Naturality of `PaperLib.CategoryTheory.Idempotents.DoldKan.presheafΓ` with evaluation at
$U$. -/
@[expose, simps!] noncomputable def presheafΓCompEvaluationIso (U : Cᵒᵖ) :
    presheafΓ C D ⋙ (evaluation Cᵒᵖ (SimplicialObject D)).obj U ≅
      (evaluation Cᵒᵖ (ChainComplex D ℕ)).obj U ⋙ Γ := Iso.refl _

variable (D) in
/-- Naturality of `PaperLib.CategoryTheory.Idempotents.DoldKan.presheafN` with restriction along
$u$. -/
@[expose, simps!] noncomputable def whiskeringLeftCompPresheafNIso (u : C' ⥤ C) :
    (Functor.whiskeringLeft C'ᵒᵖ Cᵒᵖ (SimplicialObject D)).obj u.op ⋙ presheafN C' D ≅
      presheafN C D ⋙ (Functor.whiskeringLeft C'ᵒᵖ Cᵒᵖ (ChainComplex D ℕ)).obj u.op := Iso.refl _

variable (D) in
/-- Naturality of `PaperLib.CategoryTheory.Idempotents.DoldKan.presheafΓ` with restriction along
$u$. -/
@[expose, simps!] noncomputable def whiskeringLeftCompPresheafΓIso (u : C' ⥤ C) :
    (Functor.whiskeringLeft C'ᵒᵖ Cᵒᵖ (ChainComplex D ℕ)).obj u.op ⋙ presheafΓ C' D ≅
      presheafΓ C D ⋙ (Functor.whiskeringLeft C'ᵒᵖ Cᵒᵖ (SimplicialObject D)).obj u.op := Iso.refl _

variable (D) in
/-- **Sheaf-level pseudoabelian Dold–Kan functor $N_{\mathcal{C}, J}$** on $(\mathcal{C}, J)$. -/
@[expose] noncomputable def sheafN (J : GrothendieckTopology C) :
    Sheaf J (SimplicialObject D) ⥤ Sheaf J (ChainComplex D ℕ) := sheafCompose J (N (C := D))

variable (D) in
/-- **Sheaf-level pseudoabelian Dold–Kan inverse $\Gamma_{\mathcal{C}, J}$**. -/
@[expose] noncomputable def sheafΓ (J : GrothendieckTopology C) :
    Sheaf J (ChainComplex D ℕ) ⥤ Sheaf J (SimplicialObject D) := sheafCompose J (Γ (C := D))

variable (D) in
/-- **Grothendieck-site sheaf Dold–Kan equivalence** for pseudoabelian coefficients:
$\mathrm{Sh}_J(\mathcal{C}, \mathrm{Simp}(\mathcal{D})) \simeq
\mathrm{Sh}_J(\mathcal{C}, \mathrm{Ch}_{\ge 0}(\mathcal{D}))$. -/
noncomputable def sheafEquivalence (J : GrothendieckTopology C) :
    Sheaf J (SimplicialObject D) ≌ Sheaf J (ChainComplex D ℕ) :=
  (equivalence (C := D)).sheafCongrRight J

variable (D) in
/-- The forward functor of `sheafEquivalence` is `sheafN`. -/
@[simp, grind =] theorem sheafEquivalence_functor (J : GrothendieckTopology C) :
    (sheafEquivalence D J).functor = sheafN D J :=
  Equivalence.sheafCongrRight_functor (equivalence (C := D)) J

variable (D) in
/-- The inverse functor of `sheafEquivalence` is `sheafΓ`. -/
@[simp, grind =] theorem sheafEquivalence_inverse (J : GrothendieckTopology C) :
    (sheafEquivalence D J).inverse = sheafΓ D J :=
  Equivalence.sheafCongrRight_inverse (equivalence (C := D)) J

/-- Underlying presheaf of `(sheafN D J).obj F`. -/
@[simp, grind =] theorem sheafN_obj_obj (J : GrothendieckTopology C)
    (F : Sheaf J (SimplicialObject D)) : ((sheafN D J).obj F).obj = F.obj ⋙ N := rfl

/-- Underlying natural transformation of `(sheafN D J).map f`. -/
@[simp, grind =] theorem sheafN_map_hom (J : GrothendieckTopology C)
    {F G : Sheaf J (SimplicialObject D)} (f : F ⟶ G) :
    ((sheafN D J).map f).hom = Functor.whiskerRight f.hom N := rfl

/-- Underlying presheaf of `(sheafΓ D J).obj K`. -/
@[simp, grind =] theorem sheafΓ_obj_obj (J : GrothendieckTopology C)
    (K : Sheaf J (ChainComplex D ℕ)) : ((sheafΓ D J).obj K).obj = K.obj ⋙ Γ := rfl

/-- Underlying natural transformation of `(sheafΓ D J).map f`. -/
@[simp, grind =] theorem sheafΓ_map_hom (J : GrothendieckTopology C)
    {K L : Sheaf J (ChainComplex D ℕ)} (f : K ⟶ L) :
    ((sheafΓ D J).map f).hom = Functor.whiskerRight f.hom Γ := rfl

variable (D) in
/-- Compatibility of `PaperLib.CategoryTheory.Idempotents.DoldKan.sheafN` with
`sheafToPresheaf`. -/
@[expose, simps!] noncomputable def sheafNCompSheafToPresheafIso (J : GrothendieckTopology C) :
    sheafN D J ⋙ sheafToPresheaf J (ChainComplex D ℕ) ≅
      sheafToPresheaf J (SimplicialObject D) ⋙ presheafN C D := Iso.refl _

variable (D) in
/-- Compatibility of `PaperLib.CategoryTheory.Idempotents.DoldKan.sheafΓ` with
`sheafToPresheaf`. -/
@[expose, simps!] noncomputable def sheafΓCompSheafToPresheafIso (J : GrothendieckTopology C) :
    sheafΓ D J ⋙ sheafToPresheaf J (SimplicialObject D) ≅
      sheafToPresheaf J (ChainComplex D ℕ) ⋙ presheafΓ C D := Iso.refl _

variable (D) in
/-- Compatibility of `CategoryTheory.Idempotents.DoldKan.N` with sheaf global sections on a site
with terminal object. -/
noncomputable def sheafGlobalSectionsCompNIso (J : GrothendieckTopology C)
    [HasWeakSheafify J (SimplicialObject D)] [HasWeakSheafify J (ChainComplex D ℕ)]
    [Limits.HasTerminal C] {T : C} (hT : Limits.IsTerminal T) :
    Sheaf.Γ J (SimplicialObject D) ⋙ N (C := D) ≅
      sheafN D J ⋙ Sheaf.Γ J (ChainComplex D ℕ) :=
  Sheaf.ΓCompIsoSheafComposeCompΓ J (N (C := D)) hT

variable (D) in
/-- Compatibility of `CategoryTheory.Idempotents.DoldKan.Γ` with sheaf global sections on a site
with terminal object. -/
noncomputable def sheafGlobalSectionsCompΓIso (J : GrothendieckTopology C)
    [HasWeakSheafify J (ChainComplex D ℕ)] [HasWeakSheafify J (SimplicialObject D)]
    [Limits.HasTerminal C] {T : C} (hT : Limits.IsTerminal T) :
    Sheaf.Γ J (ChainComplex D ℕ) ⋙ Γ (C := D) ≅
      sheafΓ D J ⋙ Sheaf.Γ J (SimplicialObject D) :=
  Sheaf.ΓCompIsoSheafComposeCompΓ J (Γ (C := D)) hT

end PaperLib.CategoryTheory.Idempotents.DoldKan

end PseudoabelianPresheafSheaf

section AbelianPresheafSheafAndHomotopyGroups

namespace PaperLib.CategoryTheory

universe w₁ w₂

variable {C D : Type*} [Category* C] [Category* D]
variable {A : Type*} [Category* A] [Abelian A]

/-- `CategoryTheory.Abelian.DoldKan.N` is an equivalence of categories. -/
scoped instance instIsEquivalenceAbelianDoldKanN : (Abelian.DoldKan.N (A := A)).IsEquivalence :=
  (Abelian.DoldKan.equivalence (A := A)).isEquivalence_functor

/-- `CategoryTheory.Abelian.DoldKan.Γ` is an equivalence of categories. -/
scoped instance instIsEquivalenceAbelianDoldKanGamma : (Abelian.DoldKan.Γ (A := A)).IsEquivalence :=
  (Abelian.DoldKan.equivalence (A := A)).isEquivalence_inverse

/-- `CategoryTheory.Abelian.DoldKan.N` preserves colimits of every size. -/
scoped instance instPreservesColimitsDoldKanN :
    Limits.PreservesColimitsOfSize.{w₁, w₂}
      (Abelian.DoldKan.N : SimplicialObject A ⥤ ChainComplex A ℕ) :=
  (Abelian.DoldKan.equivalence (A := A)).toAdjunction.leftAdjoint_preservesColimits

/-- `CategoryTheory.Abelian.DoldKan.N` preserves limits of every size. -/
scoped instance instPreservesLimitsDoldKanN :
    Limits.PreservesLimitsOfSize.{w₁, w₂}
      (Abelian.DoldKan.N : SimplicialObject A ⥤ ChainComplex A ℕ) :=
  (Abelian.DoldKan.equivalence (A := A)).symm.toAdjunction.rightAdjoint_preservesLimits

/-- `CategoryTheory.Abelian.DoldKan.Γ` preserves colimits of every size. -/
scoped instance instPreservesColimitsDoldKanGamma :
    Limits.PreservesColimitsOfSize.{w₁, w₂}
      (Abelian.DoldKan.Γ : ChainComplex A ℕ ⥤ SimplicialObject A) :=
  (Abelian.DoldKan.equivalence (A := A)).symm.toAdjunction.leftAdjoint_preservesColimits

/-- `CategoryTheory.Abelian.DoldKan.Γ` preserves limits of every size. -/
scoped instance instPreservesLimitsDoldKanGamma :
    Limits.PreservesLimitsOfSize.{w₁, w₂}
      (Abelian.DoldKan.Γ : ChainComplex A ℕ ⥤ SimplicialObject A) :=
  (Abelian.DoldKan.equivalence (A := A)).toAdjunction.rightAdjoint_preservesLimits

variable (C A) in
/-- **Objectwise normalized Moore complex functor on presheaves**: postcomposition with
$N : \mathrm{Simp}(\mathcal{A}) \to \mathrm{Ch}_{\ge 0}(\mathcal{A})$. -/
@[expose] noncomputable def presheafNormalizedMooreComplex :
    (Cᵒᵖ ⥤ SimplicialObject A) ⥤ (Cᵒᵖ ⥤ ChainComplex A ℕ) :=
  (Functor.whiskeringRight Cᵒᵖ (SimplicialObject A) (ChainComplex A ℕ)).obj Abelian.DoldKan.N

variable (C A) in
/-- **Objectwise Dold–Kan inverse functor $\Gamma$ on presheaves**: postcomposition with
$\Gamma : \mathrm{Ch}_{\ge 0}(\mathcal{A}) \to \mathrm{Simp}(\mathcal{A})$. -/
@[expose] noncomputable def presheafDoldKanGamma :
    (Cᵒᵖ ⥤ ChainComplex A ℕ) ⥤ (Cᵒᵖ ⥤ SimplicialObject A) :=
  (Functor.whiskeringRight Cᵒᵖ (ChainComplex A ℕ) (SimplicialObject A)).obj Abelian.DoldKan.Γ

variable (C A) in
/-- **Objectwise Dold–Kan equivalence on presheaves**:
$(\mathcal{C}^{\mathrm{op}} \to \mathrm{Simp}(\mathcal{A})) \simeq
(\mathcal{C}^{\mathrm{op}} \to \mathrm{Ch}_{\ge 0}(\mathcal{A}))$. -/
@[expose] noncomputable def presheafDoldKanEquivalence :
    (Cᵒᵖ ⥤ SimplicialObject A) ≌ (Cᵒᵖ ⥤ ChainComplex A ℕ) :=
  (Abelian.DoldKan.equivalence (A := A)).congrRight

variable (C A) in
/-- The forward functor of `presheafDoldKanEquivalence` is `presheafNormalizedMooreComplex`. -/
@[simp, grind =] theorem presheafDoldKanEquivalence_functor :
    (presheafDoldKanEquivalence C A).functor = presheafNormalizedMooreComplex C A := rfl

variable (C A) in
/-- The inverse functor of `presheafDoldKanEquivalence` is `presheafDoldKanGamma`. -/
@[simp, grind =] theorem presheafDoldKanEquivalence_inverse :
    (presheafDoldKanEquivalence C A).inverse = presheafDoldKanGamma C A := rfl

/-- Evaluation of `presheafNormalizedMooreComplex` on a simplicial presheaf at an object `U`. -/
@[simp, grind =] theorem presheafNormalizedMooreComplex_obj_obj
    (F : Cᵒᵖ ⥤ SimplicialObject A) (U : Cᵒᵖ) :
    ((presheafNormalizedMooreComplex C A).obj F).obj U = Abelian.DoldKan.N.obj (F.obj U) := rfl

/-- Component at `U` of the morphism induced by `presheafNormalizedMooreComplex`. -/
@[simp, grind =] theorem presheafNormalizedMooreComplex_map_app
    {F G : Cᵒᵖ ⥤ SimplicialObject A} (f : F ⟶ G) (U : Cᵒᵖ) :
    ((presheafNormalizedMooreComplex C A).map f).app U = Abelian.DoldKan.N.map (f.app U) := rfl

/-- Evaluation of `presheafDoldKanGamma` on a chain-complex presheaf at an object `U`. -/
@[simp, grind =] theorem presheafDoldKanGamma_obj_obj (K : Cᵒᵖ ⥤ ChainComplex A ℕ) (U : Cᵒᵖ) :
    ((presheafDoldKanGamma C A).obj K).obj U = Abelian.DoldKan.Γ.obj (K.obj U) := rfl

/-- Component at `U` of the morphism induced by `presheafDoldKanGamma`. -/
@[simp, grind =] theorem presheafDoldKanGamma_map_app
    {K L : Cᵒᵖ ⥤ ChainComplex A ℕ} (f : K ⟶ L) (U : Cᵒᵖ) :
    ((presheafDoldKanGamma C A).map f).app U = Abelian.DoldKan.Γ.map (f.app U) := rfl

variable (C A) in
/-- **Naturality of `PaperLib.CategoryTheory.presheafNormalizedMooreComplex` with evaluation** at
$U$. -/
@[expose, simps!] noncomputable def presheafNormalizedMooreComplexCompEvaluationIso (U : Cᵒᵖ) :
    presheafNormalizedMooreComplex C A ⋙ (evaluation Cᵒᵖ (ChainComplex A ℕ)).obj U ≅
      (evaluation Cᵒᵖ (SimplicialObject A)).obj U ⋙ Abelian.DoldKan.N := Iso.refl _

variable (C A) in
/-- **Naturality of `PaperLib.CategoryTheory.presheafDoldKanGamma` with evaluation** at $U$. -/
@[expose, simps!] noncomputable def presheafDoldKanGammaCompEvaluationIso (U : Cᵒᵖ) :
    presheafDoldKanGamma C A ⋙ (evaluation Cᵒᵖ (SimplicialObject A)).obj U ≅
      (evaluation Cᵒᵖ (ChainComplex A ℕ)).obj U ⋙ Abelian.DoldKan.Γ := Iso.refl _

variable (A) in
/-- **Naturality of `PaperLib.CategoryTheory.presheafNormalizedMooreComplex` with restriction**
along $u$. -/
@[expose, simps!] noncomputable def whiskeringLeftCompPresheafNormalizedMooreComplexIso
    (u : D ⥤ C) :
    (Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (SimplicialObject A)).obj u.op ⋙
        presheafNormalizedMooreComplex D A ≅
      presheafNormalizedMooreComplex C A ⋙
        (Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ChainComplex A ℕ)).obj u.op := Iso.refl _

variable (A) in
/-- **Naturality of `PaperLib.CategoryTheory.presheafDoldKanGamma` with restriction** along $u$. -/
@[expose, simps!] noncomputable def whiskeringLeftCompPresheafDoldKanGammaIso (u : D ⥤ C) :
    (Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ChainComplex A ℕ)).obj u.op ⋙ presheafDoldKanGamma D A ≅
      presheafDoldKanGamma C A ⋙
        (Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (SimplicialObject A)).obj u.op := Iso.refl _

variable (A) in
/-- **Sheaf-level normalized Moore complex functor $N_{\mathcal{C}, J}$** on $(\mathcal{C}, J)$. -/
@[expose] noncomputable def sheafNormalizedMooreComplex (J : GrothendieckTopology C) :
    Sheaf J (SimplicialObject A) ⥤ Sheaf J (ChainComplex A ℕ) :=
  sheafCompose J (Abelian.DoldKan.N (A := A))

variable (A) in
/-- **Sheaf-level Dold–Kan reconstruction functor $\Gamma_{\mathcal{C}, J}$**. -/
@[expose] noncomputable def sheafDoldKanGamma (J : GrothendieckTopology C) :
    Sheaf J (ChainComplex A ℕ) ⥤ Sheaf J (SimplicialObject A) :=
  sheafCompose J (Abelian.DoldKan.Γ (A := A))

variable (A) in
/-- **Grothendieck-site sheaf Dold–Kan equivalence**:
$\mathrm{Sh}_J(\mathcal{C}, \mathrm{Simp}(\mathcal{A})) \simeq
\mathrm{Sh}_J(\mathcal{C}, \mathrm{Ch}_{\ge 0}(\mathcal{A}))$. -/
noncomputable def sheafDoldKanEquivalence (J : GrothendieckTopology C) :
    Sheaf J (SimplicialObject A) ≌ Sheaf J (ChainComplex A ℕ) :=
  (Abelian.DoldKan.equivalence (A := A)).sheafCongrRight J

variable (A) in
/-- The forward functor of `sheafDoldKanEquivalence` is `sheafNormalizedMooreComplex`. -/
@[simp, grind =] theorem sheafDoldKanEquivalence_functor (J : GrothendieckTopology C) :
    (sheafDoldKanEquivalence A J).functor = sheafNormalizedMooreComplex A J :=
  Equivalence.sheafCongrRight_functor (Abelian.DoldKan.equivalence (A := A)) J

variable (A) in
/-- The inverse functor of `sheafDoldKanEquivalence` is `sheafDoldKanGamma`. -/
@[simp, grind =] theorem sheafDoldKanEquivalence_inverse (J : GrothendieckTopology C) :
    (sheafDoldKanEquivalence A J).inverse = sheafDoldKanGamma A J :=
  Equivalence.sheafCongrRight_inverse (Abelian.DoldKan.equivalence (A := A)) J

/-- Underlying presheaf of `(sheafNormalizedMooreComplex A J).obj F`. -/
@[simp, grind =] theorem sheafNormalizedMooreComplex_obj_obj (J : GrothendieckTopology C)
    (F : Sheaf J (SimplicialObject A)) :
    ((sheafNormalizedMooreComplex A J).obj F).obj = F.obj ⋙ Abelian.DoldKan.N := rfl

/-- Underlying natural transformation of `(sheafNormalizedMooreComplex A J).map f`. -/
@[simp, grind =] theorem sheafNormalizedMooreComplex_map_hom (J : GrothendieckTopology C)
    {F G : Sheaf J (SimplicialObject A)} (f : F ⟶ G) :
    ((sheafNormalizedMooreComplex A J).map f).hom =
      Functor.whiskerRight f.hom Abelian.DoldKan.N := rfl

/-- Underlying presheaf of `(sheafDoldKanGamma A J).obj K`. -/
@[simp, grind =] theorem sheafDoldKanGamma_obj_obj (J : GrothendieckTopology C)
    (K : Sheaf J (ChainComplex A ℕ)) :
    ((sheafDoldKanGamma A J).obj K).obj = K.obj ⋙ Abelian.DoldKan.Γ := rfl

/-- Underlying natural transformation of `(sheafDoldKanGamma A J).map f`. -/
@[simp, grind =] theorem sheafDoldKanGamma_map_hom (J : GrothendieckTopology C)
    {K L : Sheaf J (ChainComplex A ℕ)} (f : K ⟶ L) :
    ((sheafDoldKanGamma A J).map f).hom = Functor.whiskerRight f.hom Abelian.DoldKan.Γ := rfl

variable (A) in
/-- Compatibility of `PaperLib.CategoryTheory.sheafNormalizedMooreComplex` with
`sheafToPresheaf`. -/
@[expose, simps!] noncomputable def sheafNormalizedMooreComplexCompSheafToPresheafIso
    (J : GrothendieckTopology C) :
    sheafNormalizedMooreComplex A J ⋙ sheafToPresheaf J (ChainComplex A ℕ) ≅
      sheafToPresheaf J (SimplicialObject A) ⋙ presheafNormalizedMooreComplex C A := Iso.refl _

variable (A) in
/-- Compatibility of `PaperLib.CategoryTheory.sheafDoldKanGamma` with `sheafToPresheaf`. -/
@[expose, simps!] noncomputable def sheafDoldKanGammaCompSheafToPresheafIso
    (J : GrothendieckTopology C) :
    sheafDoldKanGamma A J ⋙ sheafToPresheaf J (SimplicialObject A) ≅
      sheafToPresheaf J (ChainComplex A ℕ) ⋙ presheafDoldKanGamma C A := Iso.refl _

variable (A) in
/-- **Compatibility of `Abelian.DoldKan.N` with sheaf global sections** on a site with terminal
object $T$. -/
noncomputable def sheafΓCompDoldKanNIso (J : GrothendieckTopology C)
    [HasWeakSheafify J (SimplicialObject A)] [HasWeakSheafify J (ChainComplex A ℕ)]
    [Limits.HasTerminal C] {T : C} (hT : Limits.IsTerminal T) :
    Sheaf.Γ J (SimplicialObject A) ⋙ Abelian.DoldKan.N ≅
      sheafNormalizedMooreComplex A J ⋙ Sheaf.Γ J (ChainComplex A ℕ) :=
  Sheaf.ΓCompIsoSheafComposeCompΓ J (Abelian.DoldKan.N (A := A)) hT

variable (A) in
/-- **Compatibility of `Abelian.DoldKan.Γ` with sheaf global sections** on a site with terminal
object $T$. -/
noncomputable def sheafΓCompDoldKanGammaIso (J : GrothendieckTopology C)
    [HasWeakSheafify J (ChainComplex A ℕ)] [HasWeakSheafify J (SimplicialObject A)]
    [Limits.HasTerminal C] {T : C} (hT : Limits.IsTerminal T) :
    Sheaf.Γ J (ChainComplex A ℕ) ⋙ Abelian.DoldKan.Γ ≅
      sheafDoldKanGamma A J ⋙ Sheaf.Γ J (SimplicialObject A) :=
  Sheaf.ΓCompIsoSheafComposeCompΓ J (Abelian.DoldKan.Γ (A := A)) hT

/-- **Eilenberg–Mac Lane simplicial presheaf $\mathcal{K}(\mathcal{C}_\bullet) =
\Gamma \circ \mathcal{C}_\bullet$**. -/
@[expose] noncomputable def doldKanKPresheaf (K : Cᵒᵖ ⥤ ChainComplex A ℕ) :
    Cᵒᵖ ⥤ SimplicialObject A :=
  K ⋙ Abelian.DoldKan.Γ

/-- Value of `doldKanKPresheaf K` at an object `U`. -/
@[simp, grind =] theorem doldKanKPresheaf_obj (K : Cᵒᵖ ⥤ ChainComplex A ℕ) (U : Cᵒᵖ) :
    (doldKanKPresheaf K).obj U = Abelian.DoldKan.Γ.obj (K.obj U) := rfl

/-- Action of `doldKanKPresheaf K` on a morphism `f`. -/
@[simp, grind =] theorem doldKanKPresheaf_map (K : Cᵒᵖ ⥤ ChainComplex A ℕ) {U V : Cᵒᵖ} (f : U ⟶ V) :
    (doldKanKPresheaf K).map f = Abelian.DoldKan.Γ.map (K.map f) := rfl

/-- Identification of `(presheafDoldKanGamma C A).obj K` with `doldKanKPresheaf K`. -/
@[simp, grind =] theorem presheafDoldKanGamma_obj_eq_doldKanKPresheaf (K : Cᵒᵖ ⥤ ChainComplex A ℕ) :
    (presheafDoldKanGamma C A).obj K = doldKanKPresheaf K := rfl

/-- **Shifted Eilenberg–Mac Lane simplicial presheaf $\mathcal{K}(\mathcal{C}^\bullet, n) =
\mathcal{K}(\tau_{\le n} \circ \mathcal{C}^\bullet)$** of a presheaf of cochain complexes. -/
@[expose] noncomputable def doldKanCochainKPresheaf (n : ℕ) (K : Cᵒᵖ ⥤ CochainComplex A ℕ) :
    Cᵒᵖ ⥤ SimplicialObject A := doldKanKPresheaf (K ⋙ cochainToChainShift n)

/-- Value of `doldKanCochainKPresheaf n K` at an object `U`. -/
@[simp, grind =] theorem doldKanCochainKPresheaf_obj (n : ℕ) (K : Cᵒᵖ ⥤ CochainComplex A ℕ)
    (U : Cᵒᵖ) :
    (doldKanCochainKPresheaf n K).obj U =
      Abelian.DoldKan.Γ.obj ((cochainToChainShift n).obj (K.obj U)) := rfl

/-- Action of `doldKanCochainKPresheaf n K` on a morphism `f`. -/
@[simp, grind =] theorem doldKanCochainKPresheaf_map (n : ℕ) (K : Cᵒᵖ ⥤ CochainComplex A ℕ)
    {U V : Cᵒᵖ} (f : U ⟶ V) :
    (doldKanCochainKPresheaf n K).map f =
      Abelian.DoldKan.Γ.map ((cochainToChainShift n).map (K.map f)) := rfl

variable (A) in
/-- **Simplicial homotopy group functor $\pi_q := H_q \circ N : \mathrm{Simp}(\mathcal{A}) \to
\mathcal{A}$** in degree $q \in \mathbb{N}$. -/
@[expose] noncomputable def doldKanPiFunctor (q : ℕ) : SimplicialObject A ⥤ A :=
  Abelian.DoldKan.N ⋙ HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q

/-- Value of `doldKanPiFunctor A q` on a simplicial object `G`. -/
@[simp, grind =] theorem doldKanPiFunctor_obj (G : SimplicialObject A) (q : ℕ) :
    (doldKanPiFunctor A q).obj G = (Abelian.DoldKan.N.obj G).homology q := rfl

/-- Action of `doldKanPiFunctor A q` on a morphism `α` of simplicial objects. -/
@[simp, grind =] theorem doldKanPiFunctor_map {G₁ G₂ : SimplicialObject A} (α : G₁ ⟶ G₂) (q : ℕ) :
    (doldKanPiFunctor A q).map α =
      (HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q).map
        (Abelian.DoldKan.N.map α) := rfl

/-- **Simplicial homotopy group object $\pi_q(\mathcal{G}(U)) := H_q(N(\mathcal{G}(U)))$** of a
simplicial presheaf $\mathcal{G}$ at $U \in \mathcal{C}$ in degree $q \in \mathbb{N}$. -/
@[expose] noncomputable def doldKanPiObj (G : Cᵒᵖ ⥤ SimplicialObject A) (U : C) (q : ℕ) : A :=
  (HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q).obj
    (Abelian.DoldKan.N.obj (G.obj (op U)))

/-- Definitional expansion of `doldKanPiObj G U q` as degree-$q$ homology of the normalized Moore
complex at `op U`. -/
@[simp, grind =] theorem doldKanPiObj_eq (G : Cᵒᵖ ⥤ SimplicialObject A) (U : C) (q : ℕ) :
    doldKanPiObj G U q = (Abelian.DoldKan.N.obj (G.obj (op U))).homology q := rfl

/-- Identification of `PaperLib.CategoryTheory.doldKanPiObj` with
`PaperLib.CategoryTheory.doldKanPiFunctor`. -/
theorem doldKanPiObj_eq_doldKanPiFunctor_obj (G : Cᵒᵖ ⥤ SimplicialObject A) (U : C) (q : ℕ) :
    doldKanPiObj G U q = (doldKanPiFunctor A q).obj (G.obj (op U)) := rfl

/-- **Induced morphism $\pi_q(\mathcal{G}_1(U)) \to \pi_q(\mathcal{G}_2(U))$** associated to a
morphism $\varphi : \mathcal{G}_1 \to \mathcal{G}_2$ of simplicial presheaves. -/
@[expose] noncomputable def doldKanPiMap {G₁ G₂ : Cᵒᵖ ⥤ SimplicialObject A} (φ : G₁ ⟶ G₂)
    (U : C) (q : ℕ) : doldKanPiObj G₁ U q ⟶ doldKanPiObj G₂ U q :=
  (HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q).map
    (Abelian.DoldKan.N.map (φ.app (op U)))

/-- Definitional expansion of `PaperLib.CategoryTheory.doldKanPiMap` as homology of the normalized
Moore complex morphism at `op U`. -/
@[grind =] theorem doldKanPiMap_eq {G₁ G₂ : Cᵒᵖ ⥤ SimplicialObject A} (φ : G₁ ⟶ G₂)
    (U : C) (q : ℕ) :
    doldKanPiMap φ U q =
      (HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q).map
        (Abelian.DoldKan.N.map (φ.app (op U))) := rfl

/-- `doldKanPiMap` preserves identity morphisms of simplicial presheaves. -/
@[simp, grind =] theorem doldKanPiMap_id (G : Cᵒᵖ ⥤ SimplicialObject A) (U : C) (q : ℕ) :
    doldKanPiMap (𝟙 G) U q = 𝟙 (doldKanPiObj G U q) := by
  rw [doldKanPiMap, NatTrans.id_app, Abelian.DoldKan.N.map_id,
    _root_.CategoryTheory.Functor.map_id]
  rfl

/-- `doldKanPiMap` respects composition of simplicial presheaf morphisms. -/
@[simp, grind =, reassoc] theorem doldKanPiMap_comp {G₁ G₂ G₃ : Cᵒᵖ ⥤ SimplicialObject A}
    (φ : G₁ ⟶ G₂) (ψ : G₂ ⟶ G₃) (U : C) (q : ℕ) :
    doldKanPiMap (φ ≫ ψ) U q = doldKanPiMap φ U q ≫ doldKanPiMap ψ U q := by
  dsimp only [doldKanPiMap, doldKanPiObj]
  rw [NatTrans.comp_app, Abelian.DoldKan.N.map_comp, Functor.map_comp]

/-- **Dold–Kan isomorphism $\pi_q(\mathcal{K}(\mathcal{C}_\bullet)(W)) \cong
H_q(\mathcal{C}_\bullet(W))$** for a presheaf of chain complexes $\mathcal{C}_\bullet$. -/
@[expose, simps!] noncomputable def doldKanPiIsoCohomology (K : Cᵒᵖ ⥤ ChainComplex A ℕ)
    (W : C) (q : ℕ) :
    doldKanPiObj (doldKanKPresheaf K) W q ≅ (K.obj (op W)).homology q :=
  (HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q).mapIso
    ((Abelian.DoldKan.equivalence (A := A)).counitIso.app (K.obj (op W)))

/-- **Naturality of `PaperLib.CategoryTheory.doldKanPiIsoCohomology` in the chain presheaf**. -/
@[reassoc] theorem doldKanPiIsoCohomology_hom_naturality {K L : Cᵒᵖ ⥤ ChainComplex A ℕ} (φ : K ⟶ L)
    (W : C) (q : ℕ) :
    doldKanPiMap (Functor.whiskerRight φ Abelian.DoldKan.Γ) W q ≫
        (doldKanPiIsoCohomology L W q).hom =
      (doldKanPiIsoCohomology K W q).hom ≫ HomologicalComplex.homologyMap (φ.app (op W)) q := by
  dsimp only [doldKanPiMap, doldKanPiIsoCohomology, Functor.whiskerRight_app, Functor.mapIso_hom]
  exact ((HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q).map_comp _ _).symm.trans
    ((congrArg (HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q).map
      ((Abelian.DoldKan.equivalence (A := A)).counitIso.hom.naturality (φ.app (op W)))).trans
      ((HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q).map_comp _ _))

/-- Inverse naturality of `PaperLib.CategoryTheory.doldKanPiIsoCohomology` in the chain
presheaf. -/
@[reassoc] theorem doldKanPiIsoCohomology_inv_naturality {K L : Cᵒᵖ ⥤ ChainComplex A ℕ} (φ : K ⟶ L)
    (W : C) (q : ℕ) :
    HomologicalComplex.homologyMap (φ.app (op W)) q ≫ (doldKanPiIsoCohomology L W q).inv =
      (doldKanPiIsoCohomology K W q).inv ≫
        doldKanPiMap (Functor.whiskerRight φ Abelian.DoldKan.Γ) W q := by
  dsimp only [doldKanPiMap, doldKanPiIsoCohomology, Functor.whiskerRight_app, Functor.mapIso_inv]
  exact ((HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q).map_comp _ _).symm.trans
    ((congrArg (HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q).map
      ((Abelian.DoldKan.equivalence (A := A)).counitIso.inv.naturality (φ.app (op W)))).trans
      ((HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q).map_comp _ _))

/-- **Contravariant naturality of `PaperLib.CategoryTheory.doldKanPiIsoCohomology` in the base
object**. -/
@[reassoc] theorem doldKanPiIsoCohomology_hom_naturality_map (K : Cᵒᵖ ⥤ ChainComplex A ℕ)
    {W₁ W₂ : C} (f : W₁ ⟶ W₂) (q : ℕ) :
    (HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q).map
        (Abelian.DoldKan.N.map ((doldKanKPresheaf K).map f.op)) ≫
      (doldKanPiIsoCohomology K W₁ q).hom =
    (doldKanPiIsoCohomology K W₂ q).hom ≫ HomologicalComplex.homologyMap (K.map f.op) q := by
  dsimp only [doldKanKPresheaf, doldKanPiIsoCohomology, Functor.mapIso_hom]
  exact ((HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q).map_comp _ _).symm.trans
    ((congrArg (HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q).map
      ((Abelian.DoldKan.equivalence (A := A)).counitIso.hom.naturality (K.map f.op))).trans
      ((HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q).map_comp _ _))

/-- Inverse naturality of `PaperLib.CategoryTheory.doldKanPiIsoCohomology` in the base object. -/
@[reassoc] theorem doldKanPiIsoCohomology_inv_naturality_map (K : Cᵒᵖ ⥤ ChainComplex A ℕ)
    {W₁ W₂ : C} (f : W₁ ⟶ W₂) (q : ℕ) :
    HomologicalComplex.homologyMap (K.map f.op) q ≫ (doldKanPiIsoCohomology K W₁ q).inv =
      (doldKanPiIsoCohomology K W₂ q).inv ≫
        (HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q).map
          (Abelian.DoldKan.N.map ((doldKanKPresheaf K).map f.op)) := by
  dsimp only [doldKanKPresheaf, doldKanPiIsoCohomology, Functor.mapIso_inv]
  exact ((HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q).map_comp _ _).symm.trans
    ((congrArg (HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q).map
      ((Abelian.DoldKan.equivalence (A := A)).counitIso.inv.naturality (K.map f.op))).trans
      ((HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q).map_comp _ _))

/-- **Dold–Kan isomorphism $\pi_q(\mathcal{K}(\mathcal{C}^\bullet, n)(W)) \cong
H^{n-q}(\mathcal{C}^\bullet(W))$** when $d^{n, n+1} = 0$ at $W$ and $q \le n$. -/
@[expose, simps!] noncomputable def doldKanCochainPiIsoCohomology (n : ℕ)
    (K : Cᵒᵖ ⥤ CochainComplex A ℕ) (W : C) (hd : (K.obj (op W)).d n (n + 1) = 0)
    (q : ℕ) (hqn : q ≤ n) :
    doldKanPiObj (doldKanCochainKPresheaf n K) W q ≅ (K.obj (op W)).homology (n - q) :=
  doldKanPiIsoCohomology (K ⋙ cochainToChainShift n) W q ≪≫
    cochainToChainShiftHomologyIsoOfTruncated n (K.obj (op W)) hd q hqn

/-- **Higher-degree homotopy vanishing of $\mathcal{K}(\mathcal{C}^\bullet, n)$** for $q > n$. -/
theorem isZero_doldKanCochainPiObj (n : ℕ) (K : Cᵒᵖ ⥤ CochainComplex A ℕ)
    (W : C) (q : ℕ) (hq : n < q) :
    Limits.IsZero (doldKanPiObj (doldKanCochainKPresheaf n K) W q) :=
  (isZero_cochainToChainShift_homology n (K.obj (op W)) q hq).of_iso
    (doldKanPiIsoCohomology (K ⋙ cochainToChainShift n) W q)

end PaperLib.CategoryTheory

end AbelianPresheafSheafAndHomotopyGroups

section BaseCommaFilteredness

namespace PaperLib.CategoryTheory

variable {B T : Type*} [Category* B] [Category* T]

/-- **Base-comma filteredness duality**: $(u^{\mathrm{op}} \downarrow X^{\mathrm{op}})$ is
filtered if and only if $(X \downarrow u)$ is cofiltered. -/
theorem isFiltered_costructuredArrow_op_iff_isCofiltered_structuredArrow (u : B ⥤ T) (X : T) :
    IsFiltered (CostructuredArrow u.op (op X)) ↔ IsCofiltered (StructuredArrow X u) :=
  (IsFiltered.iff_of_equivalence (structuredArrowOpEquivalence u X).symm).trans
    (isFiltered_op_iff_isCofiltered _)

/-- **Base-comma filteredness for representably flat functors**: when $u$ is representably flat,
$(u^{\mathrm{op}} \downarrow X^{\mathrm{op}})$ is filtered for every $X \in \mathcal{T}$. -/
theorem isFiltered_costructuredArrow_op_of_representablyFlat (u : B ⥤ T) [RepresentablyFlat u]
    (X : T) : IsFiltered (CostructuredArrow u.op (op X)) :=
  (isFiltered_costructuredArrow_op_iff_isCofiltered_structuredArrow u X).mpr inferInstance

end PaperLib.CategoryTheory

end BaseCommaFilteredness

section FilteredColimitCohomology

namespace PaperLib.CategoryTheory

universe v u

variable {B : Type v} [SmallCategory B] {T : Type v} [SmallCategory T]
variable {A : Type u} [Category.{v} A] [Abelian A] [Limits.HasColimitsOfSize.{v, v} A]

/-- **Filtered base-comma colimits preserve homology under Grothendieck's $(\mathrm{AB5})$
axiom**. -/
theorem preservesColimitsOfShape_costructuredArrow_homologyFunctor [AB5OfSize.{v, v} A]
    (u : B ⥤ T) (X : T) [IsFiltered (CostructuredArrow u.op (op X))]
    {ι : Type*} (c : ComplexShape ι) (i : ι) :
    Limits.PreservesColimitsOfShape (CostructuredArrow u.op (op X))
      (HomologicalComplex.homologyFunctor A c i) :=
  TauCeti.homologicalComplexHomologyFunctor_preservesColimitsOfShape c i

/-- Under `AB5OfSize`, if $(X \downarrow u)$ is cofiltered, `HomologicalComplex.homologyFunctor`
preserves colimits over `CostructuredArrow u.op (op X)`. -/
theorem preservesColimitsOfShape_costructuredArrow_of_isCofiltered_structuredArrow
    [AB5OfSize.{v, v} A] (u : B ⥤ T) (X : T) [IsCofiltered (StructuredArrow X u)]
    {ι : Type*} (c : ComplexShape ι) (i : ι) :
    Limits.PreservesColimitsOfShape (CostructuredArrow u.op (op X))
      (HomologicalComplex.homologyFunctor A c i) := by
  have := (isFiltered_costructuredArrow_op_iff_isCofiltered_structuredArrow u X).mpr inferInstance
  exact TauCeti.homologicalComplexHomologyFunctor_preservesColimitsOfShape c i

/-- Under `AB5OfSize`, if $u$ is representably flat, `HomologicalComplex.homologyFunctor` preserves
colimits over `CostructuredArrow u.op (op X)` for every $X \in \mathcal{T}$. -/
theorem preservesColimitsOfShape_costructuredArrow_of_representablyFlat [AB5OfSize.{v, v} A]
    (u : B ⥤ T) [RepresentablyFlat u] (X : T) {ι : Type*} (c : ComplexShape ι) (i : ι) :
    Limits.PreservesColimitsOfShape (CostructuredArrow u.op (op X))
      (HomologicalComplex.homologyFunctor A c i) := by
  have := isFiltered_costructuredArrow_op_of_representablyFlat u X
  exact TauCeti.homologicalComplexHomologyFunctor_preservesColimitsOfShape c i

/-- Natural isomorphism over `CostructuredArrow u.op (op X)` induced objectwise by
`PaperLib.CategoryTheory.doldKanPiIsoCohomology`. -/
@[expose, simps!] noncomputable def doldKanCounitHomologyNatIso (u : B ⥤ T)
    (K : Bᵒᵖ ⥤ ChainComplex A ℕ) (X : T) (q : ℕ) :
    ((CostructuredArrow.proj u.op (op X) ⋙ doldKanKPresheaf K) ⋙ Abelian.DoldKan.N) ⋙
        HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q ≅
      CostructuredArrow.proj u.op (op X) ⋙ K ⋙
        HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q :=
  NatIso.ofComponents (fun c ↦ doldKanPiIsoCohomology K c.left.unop q)
    (fun φ ↦ by
      dsimp only [Functor.comp_obj, Functor.comp_map, doldKanKPresheaf, doldKanPiIsoCohomology,
        Functor.mapIso_hom, Quiver.Hom.op_unop]
      exact ((HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q).map_comp _ _).symm.trans
        ((congrArg (HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q).map
          ((Abelian.DoldKan.equivalence (A := A)).counitIso.hom.naturality (K.map φ.left))).trans
          ((HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q).map_comp _ _)))

/-- **Commutation of $\pi_q((u^* \mathcal{K}(\mathcal{C}_\bullet))(X))$ with colimits over
$(u^{\mathrm{op}} \downarrow X^{\mathrm{op}})$**. -/
@[expose, simps!] noncomputable def doldKanPullbackPiIsoColimCohomology
    (u : B ⥤ T) (K : Bᵒᵖ ⥤ ChainComplex A ℕ) (X : T) (q : ℕ)
    [Limits.PreservesColimitsOfShape (CostructuredArrow u.op (op X))
      (HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q)] :
    doldKanPiObj (u.op.lan.obj (doldKanKPresheaf K)) X q ≅
      Limits.colimit (CostructuredArrow.proj u.op (op X) ⋙ K ⋙
        HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q) :=
  (HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q).mapIso
      (Abelian.DoldKan.N.mapIso (u.op.leftKanExtensionObjIsoColimit (doldKanKPresheaf K) (op X)) ≪≫
        preservesColimitIso Abelian.DoldKan.N
          (CostructuredArrow.proj u.op (op X) ⋙ doldKanKPresheaf K)) ≪≫
    preservesColimitIso (HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q)
      ((CostructuredArrow.proj u.op (op X) ⋙ doldKanKPresheaf K) ⋙ Abelian.DoldKan.N) ≪≫
    Limits.HasColimit.isoOfNatIso (doldKanCounitHomologyNatIso u K X q)

/-- **Colimit injection compatibility for
`PaperLib.CategoryTheory.doldKanPullbackPiIsoColimCohomology`**. -/
theorem ι_doldKanPullbackPiIsoColimCohomology_inv
    (u : B ⥤ T) (K : Bᵒᵖ ⥤ ChainComplex A ℕ) (X : T) (q : ℕ)
    [Limits.PreservesColimitsOfShape (CostructuredArrow u.op (op X))
      (HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q)]
    (c : CostructuredArrow u.op (op X)) :
    Limits.colimit.ι (CostructuredArrow.proj u.op (op X) ⋙ K ⋙
        HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q) c ≫
      (doldKanPullbackPiIsoColimCohomology u K X q).inv =
    (doldKanPiIsoCohomology K c.left.unop q).inv ≫
      (HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q).map
        (Abelian.DoldKan.N.map
          ((u.op.leftKanExtensionUnit (doldKanKPresheaf K)).app c.left ≫
            (u.op.leftKanExtension (doldKanKPresheaf K)).map c.hom)) := by
  dsimp only [doldKanPullbackPiIsoColimCohomology, doldKanPiObj, Functor.lan]
  rw [Iso.trans_inv, Iso.trans_inv, Category.assoc, Limits.HasColimit.ι_isoOfNatIso_inv_assoc]
  have happ : (doldKanCounitHomologyNatIso u K X q).inv.app c =
      (doldKanPiIsoCohomology K c.left.unop q).inv := rfl
  rw [happ, ι_preservesColimitIso_inv_assoc, Functor.mapIso_inv, ← Functor.map_comp]
  congr 2
  rw [Iso.trans_inv, ι_preservesColimitIso_inv_assoc, Functor.mapIso_inv,
    ← Abelian.DoldKan.N.map_comp, Functor.ι_leftKanExtensionObjIsoColimit_inv]

/-- Natural isomorphism over `CostructuredArrow u.op (op X)` induced objectwise by
`PaperLib.CategoryTheory.cochainToChainShiftHomologyIsoOfTruncated`. -/
@[expose, simps!] noncomputable def doldKanCochainShiftHomologyNatIso
    (u : B ⥤ T) (n : ℕ) (K : Bᵒᵖ ⥤ CochainComplex A ℕ)
    (hd : ∀ W : B, (K.obj (op W)).d n (n + 1) = 0) (X : T) (q : ℕ) (hqn : q ≤ n) :
    CostructuredArrow.proj u.op (op X) ⋙ (K ⋙ cochainToChainShift n) ⋙
        HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q ≅
      CostructuredArrow.proj u.op (op X) ⋙ K ⋙
        HomologicalComplex.homologyFunctor A (ComplexShape.up ℕ) (n - q) :=
  NatIso.ofComponents
    (fun c ↦ cochainToChainShiftHomologyIsoOfTruncated n (K.obj c.left) (hd c.left.unop) q hqn)
    (fun φ ↦ cochainToChainShiftHomologyIsoOfTruncated_hom_naturality n (K.map φ.left)
      (hd _) (hd _) q hqn)

/-- **Commutation of $\pi_q((u^* \mathcal{K}(\mathcal{C}^\bullet, n))(X))$ with colimits over
$(u^{\mathrm{op}} \downarrow X^{\mathrm{op}})$ for presheaves of cochain complexes**. -/
@[expose, simps!] noncomputable def doldKanCochainPullbackPiIsoColimCohomology
    (u : B ⥤ T) (n : ℕ) (K : Bᵒᵖ ⥤ CochainComplex A ℕ)
    (hd : ∀ W : B, (K.obj (op W)).d n (n + 1) = 0) (X : T) (q : ℕ) (hqn : q ≤ n)
    [Limits.PreservesColimitsOfShape (CostructuredArrow u.op (op X))
      (HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q)] :
    doldKanPiObj (u.op.lan.obj (doldKanCochainKPresheaf n K)) X q ≅
      Limits.colimit (CostructuredArrow.proj u.op (op X) ⋙ K ⋙
        HomologicalComplex.homologyFunctor A (ComplexShape.up ℕ) (n - q)) :=
  doldKanPullbackPiIsoColimCohomology u (K ⋙ cochainToChainShift n) X q ≪≫
    Limits.HasColimit.isoOfNatIso (doldKanCochainShiftHomologyNatIso u n K hd X q hqn)

/-- **Colimit injection compatibility for
`PaperLib.CategoryTheory.doldKanCochainPullbackPiIsoColimCohomology`**. -/
theorem ι_doldKanCochainPullbackPiIsoColimCohomology_inv
    (u : B ⥤ T) (n : ℕ) (K : Bᵒᵖ ⥤ CochainComplex A ℕ)
    (hd : ∀ W : B, (K.obj (op W)).d n (n + 1) = 0) (X : T) (q : ℕ) (hqn : q ≤ n)
    [Limits.PreservesColimitsOfShape (CostructuredArrow u.op (op X))
      (HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q)]
    (c : CostructuredArrow u.op (op X)) :
    Limits.colimit.ι (CostructuredArrow.proj u.op (op X) ⋙ K ⋙
        HomologicalComplex.homologyFunctor A (ComplexShape.up ℕ) (n - q)) c ≫
      (doldKanCochainPullbackPiIsoColimCohomology u n K hd X q hqn).inv =
    (doldKanCochainPiIsoCohomology n K c.left.unop (hd c.left.unop) q hqn).inv ≫
      (HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q).map
        (Abelian.DoldKan.N.map
          ((u.op.leftKanExtensionUnit (doldKanCochainKPresheaf n K)).app c.left ≫
            (u.op.leftKanExtension (doldKanCochainKPresheaf n K)).map c.hom)) :=
  (congrArg (Limits.colimit.ι _ c ≫ ·)
      (Iso.trans_inv (doldKanPullbackPiIsoColimCohomology u (K ⋙ cochainToChainShift n) X q)
        (Limits.HasColimit.isoOfNatIso
          (doldKanCochainShiftHomologyNatIso u n K hd X q hqn)))).trans
    (((Limits.HasColimit.ι_isoOfNatIso_inv_assoc
        (doldKanCochainShiftHomologyNatIso u n K hd X q hqn) c
        (doldKanPullbackPiIsoColimCohomology u (K ⋙ cochainToChainShift n) X q).inv).trans
      (congrArg
        ((cochainToChainShiftHomologyIsoOfTruncated n (K.obj (op c.left.unop))
          (hd c.left.unop) q hqn).inv ≫ ·)
        (ι_doldKanPullbackPiIsoColimCohomology_inv u (K ⋙ cochainToChainShift n) X q c))).trans
      (Category.assoc _ _ _).symm)

/-- **Filtered-colimit commutation of $\pi_q((u^* \mathcal{K}(\mathcal{C}_\bullet))(X))$ under
Grothendieck's $(\mathrm{AB5})$ axiom** when $(u^{\mathrm{op}} \downarrow X^{\mathrm{op}})$ is
filtered. -/
noncomputable def doldKanPullbackPiIsoColimCohomologyOfAB5 [AB5OfSize.{v, v} A]
    (u : B ⥤ T) (K : Bᵒᵖ ⥤ ChainComplex A ℕ) (X : T) (q : ℕ)
    [IsFiltered (CostructuredArrow u.op (op X))] :
    doldKanPiObj (u.op.lan.obj (doldKanKPresheaf K)) X q ≅
      Limits.colimit (CostructuredArrow.proj u.op (op X) ⋙ K ⋙
        HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q) :=
  doldKanPullbackPiIsoColimCohomology u K X q

/-- Definitional expansion of `doldKanPullbackPiIsoColimCohomologyOfAB5` in terms of
`doldKanPullbackPiIsoColimCohomology`. -/
@[simp, grind =] theorem doldKanPullbackPiIsoColimCohomologyOfAB5_eq [AB5OfSize.{v, v} A]
    (u : B ⥤ T) (K : Bᵒᵖ ⥤ ChainComplex A ℕ) (X : T) (q : ℕ)
    [IsFiltered (CostructuredArrow u.op (op X))] :
    doldKanPullbackPiIsoColimCohomologyOfAB5 u K X q =
      doldKanPullbackPiIsoColimCohomology u K X q := by
  rw [doldKanPullbackPiIsoColimCohomologyOfAB5]

/-- **Filtered-colimit commutation of $\pi_q((u^* \mathcal{K}(\mathcal{C}^\bullet, n))(X))$
under Grothendieck's $(\mathrm{AB5})$ axiom** when
$(u^{\mathrm{op}} \downarrow X^{\mathrm{op}})$ is filtered. -/
noncomputable def doldKanCochainPullbackPiIsoColimCohomologyOfAB5 [AB5OfSize.{v, v} A]
    (u : B ⥤ T) (n : ℕ) (K : Bᵒᵖ ⥤ CochainComplex A ℕ)
    (hd : ∀ W : B, (K.obj (op W)).d n (n + 1) = 0) (X : T) (q : ℕ) (hqn : q ≤ n)
    [IsFiltered (CostructuredArrow u.op (op X))] :
    doldKanPiObj (u.op.lan.obj (doldKanCochainKPresheaf n K)) X q ≅
      Limits.colimit (CostructuredArrow.proj u.op (op X) ⋙ K ⋙
        HomologicalComplex.homologyFunctor A (ComplexShape.up ℕ) (n - q)) :=
  doldKanCochainPullbackPiIsoColimCohomology u n K hd X q hqn

/-- Definitional expansion of `doldKanCochainPullbackPiIsoColimCohomologyOfAB5` in terms of
`doldKanCochainPullbackPiIsoColimCohomology`. -/
@[simp, grind =] theorem doldKanCochainPullbackPiIsoColimCohomologyOfAB5_eq [AB5OfSize.{v, v} A]
    (u : B ⥤ T) (n : ℕ) (K : Bᵒᵖ ⥤ CochainComplex A ℕ)
    (hd : ∀ W : B, (K.obj (op W)).d n (n + 1) = 0) (X : T) (q : ℕ) (hqn : q ≤ n)
    [IsFiltered (CostructuredArrow u.op (op X))] :
    doldKanCochainPullbackPiIsoColimCohomologyOfAB5 u n K hd X q hqn =
      doldKanCochainPullbackPiIsoColimCohomology u n K hd X q hqn := by
  rw [doldKanCochainPullbackPiIsoColimCohomologyOfAB5]

/-- Commutation of $\pi_q((u^* \mathcal{K}(\mathcal{C}_\bullet))(X))$ with base-comma colimits
under `AB5OfSize` when $(X \downarrow u)$ is cofiltered. -/
noncomputable def doldKanPullbackPiIsoColimCohomologyOfIsCofiltered [AB5OfSize.{v, v} A]
    (u : B ⥤ T) (K : Bᵒᵖ ⥤ ChainComplex A ℕ) (X : T) (q : ℕ)
    [IsCofiltered (StructuredArrow X u)] :
    doldKanPiObj (u.op.lan.obj (doldKanKPresheaf K)) X q ≅
      Limits.colimit (CostructuredArrow.proj u.op (op X) ⋙ K ⋙
        HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q) :=
  have := (isFiltered_costructuredArrow_op_iff_isCofiltered_structuredArrow u X).mpr inferInstance
  doldKanPullbackPiIsoColimCohomology u K X q

/-- Definitional equality between `doldKanPullbackPiIsoColimCohomologyOfIsCofiltered` and
`doldKanPullbackPiIsoColimCohomology` when the base-comma homology colimit-preservation instance
is available. -/
@[simp, grind =] theorem doldKanPullbackPiIsoColimCohomologyOfIsCofiltered_eq [AB5OfSize.{v, v} A]
    (u : B ⥤ T) (K : Bᵒᵖ ⥤ ChainComplex A ℕ) (X : T) (q : ℕ)
    [IsCofiltered (StructuredArrow X u)]
    [Limits.PreservesColimitsOfShape (CostructuredArrow u.op (op X))
      (HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q)] :
    doldKanPullbackPiIsoColimCohomologyOfIsCofiltered u K X q =
      doldKanPullbackPiIsoColimCohomology u K X q := by
  rw [doldKanPullbackPiIsoColimCohomologyOfIsCofiltered]

/-- Commutation of $\pi_q((u^* \mathcal{K}(\mathcal{C}^\bullet, n))(X))$ with base-comma
colimits under `AB5OfSize` when $(X \downarrow u)$ is cofiltered. -/
noncomputable def doldKanCochainPullbackPiIsoColimCohomologyOfIsCofiltered [AB5OfSize.{v, v} A]
    (u : B ⥤ T) (n : ℕ) (K : Bᵒᵖ ⥤ CochainComplex A ℕ)
    (hd : ∀ W : B, (K.obj (op W)).d n (n + 1) = 0) (X : T) (q : ℕ) (hqn : q ≤ n)
    [IsCofiltered (StructuredArrow X u)] :
    doldKanPiObj (u.op.lan.obj (doldKanCochainKPresheaf n K)) X q ≅
      Limits.colimit (CostructuredArrow.proj u.op (op X) ⋙ K ⋙
        HomologicalComplex.homologyFunctor A (ComplexShape.up ℕ) (n - q)) :=
  have := (isFiltered_costructuredArrow_op_iff_isCofiltered_structuredArrow u X).mpr inferInstance
  doldKanCochainPullbackPiIsoColimCohomology u n K hd X q hqn

/-- Definitional equality between `doldKanCochainPullbackPiIsoColimCohomologyOfIsCofiltered` and
`doldKanCochainPullbackPiIsoColimCohomology` when the base-comma homology colimit-preservation
instance is available. -/
@[simp, grind =] theorem doldKanCochainPullbackPiIsoColimCohomologyOfIsCofiltered_eq
    [AB5OfSize.{v, v} A] (u : B ⥤ T) (n : ℕ) (K : Bᵒᵖ ⥤ CochainComplex A ℕ)
    (hd : ∀ W : B, (K.obj (op W)).d n (n + 1) = 0) (X : T) (q : ℕ) (hqn : q ≤ n)
    [IsCofiltered (StructuredArrow X u)]
    [Limits.PreservesColimitsOfShape (CostructuredArrow u.op (op X))
      (HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q)] :
    doldKanCochainPullbackPiIsoColimCohomologyOfIsCofiltered u n K hd X q hqn =
      doldKanCochainPullbackPiIsoColimCohomology u n K hd X q hqn := by
  rw [doldKanCochainPullbackPiIsoColimCohomologyOfIsCofiltered]

/-- Commutation of $\pi_q((u^* \mathcal{K}(\mathcal{C}_\bullet))(X))$ with base-comma colimits
under `AB5OfSize` when $u$ is representably flat. -/
noncomputable def doldKanPullbackPiIsoColimCohomologyOfRepresentablyFlat [AB5OfSize.{v, v} A]
    (u : B ⥤ T) [RepresentablyFlat u] (K : Bᵒᵖ ⥤ ChainComplex A ℕ) (X : T) (q : ℕ) :
    doldKanPiObj (u.op.lan.obj (doldKanKPresheaf K)) X q ≅
      Limits.colimit (CostructuredArrow.proj u.op (op X) ⋙ K ⋙
        HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q) :=
  have := isFiltered_costructuredArrow_op_of_representablyFlat u X
  doldKanPullbackPiIsoColimCohomology u K X q

/-- Definitional equality between `doldKanPullbackPiIsoColimCohomologyOfRepresentablyFlat` and
`doldKanPullbackPiIsoColimCohomology` when the base-comma homology colimit-preservation instance
is available. -/
@[simp, grind =] theorem doldKanPullbackPiIsoColimCohomologyOfRepresentablyFlat_eq
    [AB5OfSize.{v, v} A] (u : B ⥤ T) [RepresentablyFlat u] (K : Bᵒᵖ ⥤ ChainComplex A ℕ)
    (X : T) (q : ℕ)
    [Limits.PreservesColimitsOfShape (CostructuredArrow u.op (op X))
      (HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q)] :
    doldKanPullbackPiIsoColimCohomologyOfRepresentablyFlat u K X q =
      doldKanPullbackPiIsoColimCohomology u K X q := by
  rw [doldKanPullbackPiIsoColimCohomologyOfRepresentablyFlat]

/-- Commutation of $\pi_q((u^* \mathcal{K}(\mathcal{C}^\bullet, n))(X))$ with base-comma
colimits under `AB5OfSize` when $u$ is representably flat. -/
noncomputable def doldKanCochainPullbackPiIsoColimCohomologyOfRepresentablyFlat
    [AB5OfSize.{v, v} A] (u : B ⥤ T) [RepresentablyFlat u] (n : ℕ)
    (K : Bᵒᵖ ⥤ CochainComplex A ℕ) (hd : ∀ W : B, (K.obj (op W)).d n (n + 1) = 0)
    (X : T) (q : ℕ) (hqn : q ≤ n) :
    doldKanPiObj (u.op.lan.obj (doldKanCochainKPresheaf n K)) X q ≅
      Limits.colimit (CostructuredArrow.proj u.op (op X) ⋙ K ⋙
        HomologicalComplex.homologyFunctor A (ComplexShape.up ℕ) (n - q)) :=
  have := isFiltered_costructuredArrow_op_of_representablyFlat u X
  doldKanCochainPullbackPiIsoColimCohomology u n K hd X q hqn

/-- Definitional equality between `doldKanCochainPullbackPiIsoColimCohomologyOfRepresentablyFlat`
and `doldKanCochainPullbackPiIsoColimCohomology` when the base-comma homology colimit-preservation
instance is available. -/
@[simp, grind =] theorem doldKanCochainPullbackPiIsoColimCohomologyOfRepresentablyFlat_eq
    [AB5OfSize.{v, v} A] (u : B ⥤ T) [RepresentablyFlat u] (n : ℕ)
    (K : Bᵒᵖ ⥤ CochainComplex A ℕ) (hd : ∀ W : B, (K.obj (op W)).d n (n + 1) = 0)
    (X : T) (q : ℕ) (hqn : q ≤ n)
    [Limits.PreservesColimitsOfShape (CostructuredArrow u.op (op X))
      (HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q)] :
    doldKanCochainPullbackPiIsoColimCohomologyOfRepresentablyFlat u n K hd X q hqn =
      doldKanCochainPullbackPiIsoColimCohomology u n K hd X q hqn := by
  rw [doldKanCochainPullbackPiIsoColimCohomologyOfRepresentablyFlat]

end PaperLib.CategoryTheory

end FilteredColimitCohomology

section AddCommGrpPullbackWitness

namespace PaperLib.CategoryTheory

/-- Constant presheaf of cochain complexes on the nontrivial two-element poset site `Fin 2`
valued at `PaperLib.CategoryTheory.mulTwoCochainComplex`. -/
@[expose] def mulTwoCochainPresheaf : (Fin 2)ᵒᵖ ⥤ CochainComplex AddCommGrpCat.{0} ℕ :=
  (Functor.const (Fin 2)ᵒᵖ).obj mulTwoCochainComplex

/-- Every object value of `mulTwoCochainPresheaf` is `mulTwoCochainComplex`. -/
@[simp, grind =] theorem mulTwoCochainPresheaf_obj (W : (Fin 2)ᵒᵖ) :
    mulTwoCochainPresheaf.obj W = mulTwoCochainComplex := rfl

/-- Every restriction morphism of `mulTwoCochainPresheaf` is the identity on
`mulTwoCochainComplex`. -/
@[simp, grind =] theorem mulTwoCochainPresheaf_map {U V : (Fin 2)ᵒᵖ} (f : U ⟶ V) :
    mulTwoCochainPresheaf.map f = 𝟙 mulTwoCochainComplex := rfl

/-- On `Fin 2` with $u = \mathrm{id}$, `CostructuredArrow (𝟭 (Fin 2)).op (op (0 : Fin 2))` has a
terminal object and is therefore filtered. -/
theorem isFiltered_costructuredArrow_id_fin_two_zero :
    IsFiltered (CostructuredArrow (𝟭 (Fin 2)).op (op (0 : Fin 2))) :=
  IsFiltered.of_isTerminal _ CostructuredArrow.mkIdTerminal

/-- **Non-zero pullback homotopy group witness in `AddCommGrpCat.{0}`**: on `Fin 2` along
$u = \mathrm{id}$ at $X = 0$, the pullback degree-$0$ homotopy group of
$\mathcal{K}(\mathcal{C}^\bullet, 1)$ for `PaperLib.CategoryTheory.mulTwoCochainPresheaf` is
non-zero. -/
theorem not_isZero_doldKanCochainPullbackPi_mulTwo :
    ¬ Limits.IsZero (doldKanPiObj ((𝟭 (Fin 2)).op.lan.obj
      (doldKanCochainKPresheaf 1 mulTwoCochainPresheaf)) (0 : Fin 2) 0) := by
  have := isFiltered_costructuredArrow_id_fin_two_zero
  have hd : ∀ W : Fin 2, (mulTwoCochainPresheaf.obj (op W)).d 1 2 = 0 :=
    fun _ ↦ mulTwoCochainComplex_d_one_two
  let e := doldKanCochainPullbackPiIsoColimCohomologyOfAB5 (𝟭 (Fin 2)) 1
    mulTwoCochainPresheaf hd (0 : Fin 2) 0 (Nat.zero_le 1)
  intro hz
  let D := CostructuredArrow.proj (𝟭 (Fin 2)).op (op (0 : Fin 2)) ⋙ mulTwoCochainPresheaf ⋙
    HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.up ℕ) 1
  have hcolim : Limits.IsZero (Limits.colimit D) := hz.of_iso e.symm
  let j₀ : CostructuredArrow (𝟭 (Fin 2)).op (op (0 : Fin 2)) :=
    CostructuredArrow.mk (𝟙 (op (0 : Fin 2)))
  let s : Cocone D :=
    { pt := (HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.up ℕ) 1).obj
        mulTwoCochainComplex
      ι :=
        { app := fun _ ↦
            𝟙 ((HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.up ℕ) 1).obj
              mulTwoCochainComplex)
          naturality := fun _ _ _ ↦ by
            dsimp only [D, mulTwoCochainPresheaf, Functor.comp_obj, Functor.comp_map,
              Functor.const_obj_obj, Functor.const_obj_map]
            rw [_root_.CategoryTheory.Functor.map_id, Category.id_comp] } }
  have hid : colimit.ι D j₀ ≫ colimit.desc D s = 𝟙 (mulTwoCochainComplex.homology 1) :=
    colimit.ι_desc s j₀
  have hzero : colimit.ι D j₀ ≫ colimit.desc D s = 0 := by
    rw [hcolim.eq_of_tgt (colimit.ι D j₀) 0, zero_comp]
  exact not_isZero_mulTwoCochainComplex_homology_one
    ((Limits.IsZero.iff_id_eq_zero _).mpr (hid.symm.trans hzero))

/-- **Higher-degree homotopy vanishing on the concrete `AddCommGrpCat.{0}` witness**: in degree
$q = 2 > 1$, $\pi_2(\mathcal{K}(\mathcal{C}^\bullet, 1)(0))$ is a zero object. -/
theorem isZero_doldKanCochainPiObj_mulTwo_above :
    Limits.IsZero (doldKanPiObj (doldKanCochainKPresheaf 1 mulTwoCochainPresheaf) (0 : Fin 2) 2) :=
  isZero_doldKanCochainPiObj 1 mulTwoCochainPresheaf (0 : Fin 2) 2 (by omega)

/-- **Nontriviality witness for the pullback homotopy group in `AddCommGrpCat.{0}`**: on `Fin 2`
along $u = \mathrm{id}$ at $X = 0$, the underlying type of
`doldKanPiObj ((𝟭 (Fin 2)).op.lan.obj (doldKanCochainKPresheaf 1 mulTwoCochainPresheaf)) 0 0`
is nontrivial. -/
theorem nontrivial_doldKanCochainPullbackPi_mulTwo :
    Nontrivial (doldKanPiObj (A := AddCommGrpCat.{0}) ((𝟭 (Fin 2)).op.lan.obj
      (doldKanCochainKPresheaf 1 mulTwoCochainPresheaf)) (0 : Fin 2) 0) :=
  not_subsingleton_iff_nontrivial.mp fun h ↦
    not_isZero_doldKanCochainPullbackPi_mulTwo (AddCommGrpCat.isZero_iff_subsingleton.mpr h)

end PaperLib.CategoryTheory

end AddCommGrpPullbackWitness
