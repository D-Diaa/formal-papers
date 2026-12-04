module

public import PaperLib.Topology.Homotopy.OrbitCategory
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import TauCeti.Algebra.Homology.LinearYoneda

import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-!
# Bredon Singular Chain Presheaves, Cohomology, Bifunctoriality, and Homotopy Invariance

This module constructs Elmendorf's Bredon singular chain presheaf complex
$C_*^{\mathrm{Orb}}(X; R)$ on `MulAction.OrbitCat G`, the Bredon cochain complex
$C^*_G(X; M) = \mathrm{Hom}(C_*^{\mathrm{Orb}}(X; R), M)$, and Bredon equivariant cohomology
$H^n_G(X; M)$ for a topological $G$-space $X$ and a contravariant Bredon coefficient system $M$. It
establishes contravariant functoriality in equivariant maps, covariant functoriality in coefficient
morphisms, bifunctorial commutativity, and $G$-equivariant homotopy invariance. All results are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

## Main declarations

- `AlgebraicTopology.bredonChainPresheafTerm`, `AlgebraicTopology.bredonChainPresheafComplex`,
  `AlgebraicTopology.bredonCochainComplex`, `AlgebraicTopology.bredonCohomology`: Bredon singular
  chain presheaf complex, cochain complex, and equivariant cohomology modules.
- `AlgebraicTopology.bredonCochainCoeffMap`, `AlgebraicTopology.bredonCohomologyCoeffMap`,
  `AlgebraicTopology.bredonChainPresheafMap`, `AlgebraicTopology.bredonCochainMap`,
  `AlgebraicTopology.bredonCohomologyMap`,
  `AlgebraicTopology.bredonCohomologyCoeffMap_comp_bredonCohomologyMap`: functoriality in
  coefficients and equivariant maps and bifunctoriality.
- `AlgebraicTopology.bredonChainPresheafHomotopy`, `AlgebraicTopology.bredonCochainHomotopy`,
  `AlgebraicTopology.bredonCohomologyMap_eq_of_equivariantHomotopic`,
  `AlgebraicTopology.bredonCohomologyIsoOfEquivariantHomotopyEquiv`: $G$-equivariant chain/cochain
  homotopies and homotopy invariance of Bredon cohomology.
-/

public section
noncomputable section

open CategoryTheory Limits Opposite Topology MonoidalCategory Functor.LaxMonoidal
open scoped Simplicial ContinuousMap

universe u

/-! ### 1. Bredon Singular Chain Presheaf Complex and Bifunctoriality -/

namespace AlgebraicTopology
section BredonCohomology
variable (R : Type u) [CommRing R] (G : Type u) [Group G]
  (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- Degree-`n` Bredon singular chain presheaf `H ↦ C_n(X^H; R)` on `MulAction.OrbitCat G`. -/
@[expose] def bredonChainPresheafTerm (n : ℕ) : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R :=
  MulAction.fixedPointFunctor G X ⋙
    ((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)) ⋙
    HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.down ℕ) n

/-- Object value of `bredonChainPresheafTerm R G X n` at `K : (MulAction.OrbitCat G)ᵒᵖ`. -/
@[simp, grind =] theorem bredonChainPresheafTerm_obj (n : ℕ) (K : (MulAction.OrbitCat G)ᵒᵖ) :
    (bredonChainPresheafTerm R G X n).obj K =
      (((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
        ((MulAction.fixedPointFunctor G X).obj K)).X n := rfl

/-- Morphism action of `bredonChainPresheafTerm R G X n` along `u : K₁ ⟶ K₂`. -/
@[simp, grind =] theorem bredonChainPresheafTerm_map (n : ℕ)
    {K₁ K₂ : (MulAction.OrbitCat G)ᵒᵖ} (u : K₁ ⟶ K₂) :
    (bredonChainPresheafTerm R G X n).map u =
      (((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map
        ((MulAction.fixedPointFunctor G X).map u)).f n := rfl

/-- The Bredon singular chain presheaf complex `C_*^{Orb}(X; R)`. -/
@[expose] def bredonChainPresheafComplex :
    ChainComplex ((MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R) ℕ where
  X n := bredonChainPresheafTerm R G X n
  d i j :=
    { app := fun K ↦ (((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
        ((MulAction.fixedPointFunctor G X).obj K)).d i j
      naturality := fun {_ _} u ↦ by
        rw [bredonChainPresheafTerm_map, bredonChainPresheafTerm_map]
        exact (((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map
          ((MulAction.fixedPointFunctor G X).map u)).comm i j }
  shape i j hij := NatTrans.ext <| funext fun K ↦
    (((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
      ((MulAction.fixedPointFunctor G X).obj K)).shape i j hij
  d_comp_d' i j k _ _ := NatTrans.ext <| funext fun K ↦
    (((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
      ((MulAction.fixedPointFunctor G X).obj K)).d_comp_d i j k

/-- Degree-`n` term of `bredonChainPresheafComplex R G X`. -/
@[simp, grind =] theorem bredonChainPresheafComplex_X (n : ℕ) :
    (bredonChainPresheafComplex R G X).X n = bredonChainPresheafTerm R G X n := rfl

/-- Component at `K` of the differential `(bredonChainPresheafComplex R G X).d i j`. -/
@[simp, grind =] theorem bredonChainPresheafComplex_d_app (i j : ℕ)
    (K : (MulAction.OrbitCat G)ᵒᵖ) :
    ((bredonChainPresheafComplex R G X).d i j).app K =
      (((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj
        ((MulAction.fixedPointFunctor G X).obj K)).d i j := rfl

/-- The Bredon singular cochain complex `C^*_G(X; M) = Hom(C_*^{Orb}(X; R), M)`. -/
abbrev bredonCochainComplex (M : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R) :
    CochainComplex (ModuleCat.{u} R) ℕ := (bredonChainPresheafComplex R G X).linearYonedaObj R M

/-- Definitional formula for `bredonCochainComplex R G X M` via `linearYonedaObj`. -/
theorem bredonCochainComplex_def (M : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R) :
    bredonCochainComplex R G X M = (bredonChainPresheafComplex R G X).linearYonedaObj R M := rfl

/-- Degree-`n` Bredon equivariant cohomology `H^n_G(X; M)`. -/
abbrev bredonCohomology (M : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R) (n : ℕ) :
    ModuleCat.{u} R := (bredonCochainComplex R G X M).homology n

/-- Definitional formula for `bredonCohomology R G X M n` as the `n`-th homology of
`bredonCochainComplex R G X M`. -/
theorem bredonCohomology_def (M : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R) (n : ℕ) :
    bredonCohomology R G X M n = (bredonCochainComplex R G X M).homology n := rfl

variable {G}
/-- Covariant cochain map `C^*_G(X; M) ⟶ C^*_G(X; M')` induced by `θ : M ⟶ M'`. -/
@[expose] def bredonCochainCoeffMap
    {M M' : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R} (θ : M ⟶ M') :
    bredonCochainComplex R G X M ⟶ bredonCochainComplex R G X M' :=
  (bredonChainPresheafComplex R G X).linearYonedaObjMap R θ

/-- Definitional formula for `bredonCochainCoeffMap R X θ` via `linearYonedaObjMap`. -/
theorem bredonCochainCoeffMap_def {M M' : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R} (θ : M ⟶ M') :
    bredonCochainCoeffMap R X θ = (bredonChainPresheafComplex R G X).linearYonedaObjMap R θ := rfl

/-- The identity morphism on `M` induces the identity cochain map on `C^*_G(X; M)`. -/
@[simp, grind =] theorem bredonCochainCoeffMap_id
    (M : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R) :
    bredonCochainCoeffMap R X (𝟙 M) = 𝟙 (bredonCochainComplex R G X M) :=
  (bredonChainPresheafComplex R G X).linearYonedaObjMap_id R M

/-- `bredonCochainCoeffMap` preserves composition of morphisms of Bredon coefficient systems. -/
@[simp, grind =] theorem bredonCochainCoeffMap_comp
    {M M' M'' : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R} (θ : M ⟶ M') (θ' : M' ⟶ M'') :
    bredonCochainCoeffMap R X (θ ≫ θ') =
      bredonCochainCoeffMap R X θ ≫ bredonCochainCoeffMap R X θ' :=
  (bredonChainPresheafComplex R G X).linearYonedaObjMap_comp R θ θ'

/-- Covariant pushforward `H^n_G(X; M) ⟶ H^n_G(X; M')` on Bredon cohomology along `θ : M ⟶ M'`. -/
@[expose] def bredonCohomologyCoeffMap {M M' : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R}
    (θ : M ⟶ M') (n : ℕ) : bredonCohomology R G X M n ⟶ bredonCohomology R G X M' n :=
  HomologicalComplex.homologyMap (bredonCochainCoeffMap R X θ) n

/-- Definitional formula for `bredonCohomologyCoeffMap R X θ n` via `homologyMap`. -/
theorem bredonCohomologyCoeffMap_def {M M' : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R}
    (θ : M ⟶ M') (n : ℕ) : bredonCohomologyCoeffMap R X θ n =
      HomologicalComplex.homologyMap (bredonCochainCoeffMap R X θ) n := rfl

/-- The identity coefficient morphism induces the identity on degree-`n` Bredon cohomology. -/
@[simp, grind =] theorem bredonCohomologyCoeffMap_id
    (M : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R) (n : ℕ) :
    bredonCohomologyCoeffMap R X (𝟙 M) n = 𝟙 (bredonCohomology R G X M n) := by
  rw [bredonCohomologyCoeffMap_def, bredonCochainCoeffMap_id, HomologicalComplex.homologyMap_id]

/-- `bredonCohomologyCoeffMap` preserves composition of morphisms of Bredon coefficient systems. -/
@[simp, grind =] theorem bredonCohomologyCoeffMap_comp
    {M M' M'' : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R}
    (θ : M ⟶ M') (θ' : M' ⟶ M'') (n : ℕ) :
    bredonCohomologyCoeffMap R X (θ ≫ θ') n =
      bredonCohomologyCoeffMap R X θ n ≫ bredonCohomologyCoeffMap R X θ' n := by
  rw [bredonCohomologyCoeffMap_def, bredonCohomologyCoeffMap_def, bredonCohomologyCoeffMap_def,
    bredonCochainCoeffMap_comp, HomologicalComplex.homologyMap_comp]

variable {X}
variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
  [MulAction G Y] [MulAction G Z] [ContinuousConstSMul G Y] [ContinuousConstSMul G Z]

/-- Chain map `C_*^{Orb}(X; R) ⟶ C_*^{Orb}(Y; R)` induced by `f : EquivariantMap G X Y`. -/
@[expose] def bredonChainPresheafMap (f : EquivariantMap G X Y) :
    bredonChainPresheafComplex R G X ⟶ bredonChainPresheafComplex R G Y where
  f n :=
    { app := fun K ↦ (((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map
        (f.fixedPointNatTrans.app K)).f n
      naturality := fun {K₁ K₂} u ↦ by
        let F := (singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)
        change (F.map ((MulAction.fixedPointFunctor G X).map u) ≫
            F.map (f.fixedPointNatTrans.app K₂)).f n =
          (F.map (f.fixedPointNatTrans.app K₁) ≫ F.map ((MulAction.fixedPointFunctor G Y).map u)).f
            n
        rw [← Functor.map_comp, ← Functor.map_comp, f.fixedPointNatTrans.naturality u] }
  comm' i j _ := NatTrans.ext <| funext fun K ↦
    (((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map
      (f.fixedPointNatTrans.app K)).comm i j

/-- Component at `K` of the degree-`n` map `(bredonChainPresheafMap R f).f n`. -/
@[simp, grind =] theorem bredonChainPresheafMap_f_app (f : EquivariantMap G X Y) (n : ℕ)
    (K : (MulAction.OrbitCat G)ᵒᵖ) : ((bredonChainPresheafMap R f).f n).app K =
      (((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map
        (f.fixedPointNatTrans.app K)).f n := rfl

/-- The identity equivariant map induces the identity on `bredonChainPresheafComplex R G X`. -/
@[simp, grind =] theorem bredonChainPresheafMap_id :
    bredonChainPresheafMap R (EquivariantMap.id G X) = 𝟙 (bredonChainPresheafComplex R G X) := by
  refine HomologicalComplex.Hom.ext (funext fun n ↦ NatTrans.ext (funext fun K ↦ ?_))
  let F := (singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)
  change (F.map ((EquivariantMap.id G X).fixedPointNatTrans.app K)).f n =
    𝟙 ((F.obj ((MulAction.fixedPointFunctor G X).obj K)).X n)
  rw [EquivariantMap.fixedPointNatTrans_id, NatTrans.id_app, F.map_id, HomologicalComplex.id_f]

/-- `bredonChainPresheafMap` is covariantly functorial in $G$-equivariant continuous maps. -/
@[simp, grind =] theorem bredonChainPresheafMap_comp
    (k : EquivariantMap G Y Z) (f : EquivariantMap G X Y) :
    bredonChainPresheafMap R (k.comp f) =
      bredonChainPresheafMap R f ≫ bredonChainPresheafMap R k := by
  refine HomologicalComplex.Hom.ext (funext fun n ↦ NatTrans.ext (funext fun K ↦ ?_))
  change (((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map
      ((k.comp f).fixedPointNatTrans.app K)).f n =
    ((bredonChainPresheafMap R f).f n).app K ≫ ((bredonChainPresheafMap R k).f n).app K
  rw [EquivariantMap.fixedPointNatTrans_comp, NatTrans.comp_app, Functor.map_comp,
    HomologicalComplex.comp_f]; rfl

/-- Contravariant cochain map `C^*_G(Y; M) ⟶ C^*_G(X; M)` induced by `f : EquivariantMap G X Y`. -/
@[expose] def bredonCochainMap (M : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R)
    (f : EquivariantMap G X Y) :
    bredonCochainComplex R G Y M ⟶ bredonCochainComplex R G X M :=
  (TauCeti.ChainComplex.linearYonedaFunctor R M).map (bredonChainPresheafMap R f).op

/-- Definitional formula for `bredonCochainMap R M f` via `linearYonedaFunctor`. -/
theorem bredonCochainMap_def (M : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R)
    (f : EquivariantMap G X Y) : bredonCochainMap R M f =
      (TauCeti.ChainComplex.linearYonedaFunctor R M).map (bredonChainPresheafMap R f).op := rfl

/-- The identity equivariant map induces the identity on `bredonCochainComplex R G X M`. -/
@[simp, grind =] theorem bredonCochainMap_id (M : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R) :
    bredonCochainMap R M (EquivariantMap.id G X) = 𝟙 (bredonCochainComplex R G X M) := by
  rw [bredonCochainMap_def, bredonChainPresheafMap_id, op_id]
  exact (TauCeti.ChainComplex.linearYonedaFunctor R M).map_id _

/-- `bredonCochainMap` is contravariantly functorial in $G$-equivariant continuous maps. -/
@[simp, grind =] theorem bredonCochainMap_comp (M : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R)
    (k : EquivariantMap G Y Z) (f : EquivariantMap G X Y) :
    bredonCochainMap R M (k.comp f) = bredonCochainMap R M k ≫ bredonCochainMap R M f := by
  rw [bredonCochainMap_def, bredonChainPresheafMap_comp, op_comp, Functor.map_comp]; rfl

/-- Contravariant pullback `H^n_G(Y; M) ⟶ H^n_G(X; M)` on Bredon cohomology. -/
@[expose] def bredonCohomologyMap (M : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R)
    (f : EquivariantMap G X Y) (n : ℕ) :
    bredonCohomology R G Y M n ⟶ bredonCohomology R G X M n :=
  HomologicalComplex.homologyMap (bredonCochainMap R M f) n

/-- Definitional formula for `bredonCohomologyMap R M f n` via `homologyMap`. -/
theorem bredonCohomologyMap_def (M : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R)
    (f : EquivariantMap G X Y) (n : ℕ) :
    bredonCohomologyMap R M f n = HomologicalComplex.homologyMap (bredonCochainMap R M f) n := rfl

/-- The identity equivariant map induces the identity on degree-`n` Bredon cohomology. -/
@[simp, grind =] theorem bredonCohomologyMap_id
    (M : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R) (n : ℕ) :
    bredonCohomologyMap R M (EquivariantMap.id G X) n = 𝟙 (bredonCohomology R G X M n) := by
  rw [bredonCohomologyMap_def, bredonCochainMap_id, HomologicalComplex.homologyMap_id]

/-- `bredonCohomologyMap` is contravariantly functorial in $G$-equivariant continuous maps. -/
@[simp, grind =] theorem bredonCohomologyMap_comp (M : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R)
    (k : EquivariantMap G Y Z) (f : EquivariantMap G X Y) (n : ℕ) :
    bredonCohomologyMap R M (k.comp f) n =
      bredonCohomologyMap R M k n ≫ bredonCohomologyMap R M f n := by
  rw [bredonCohomologyMap_def, bredonCohomologyMap_def, bredonCohomologyMap_def,
    bredonCochainMap_comp, HomologicalComplex.homologyMap_comp]

/-- Bifunctoriality of Bredon cohomology: coefficient pushforwards commute with equivariant
pullbacks. -/
@[reassoc]
theorem bredonCohomologyCoeffMap_comp_bredonCohomologyMap
    {M M' : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R} (θ : M ⟶ M')
    (f : EquivariantMap G X Y) (n : ℕ) :
    bredonCohomologyCoeffMap R Y θ n ≫ bredonCohomologyMap R M' f n =
      bredonCohomologyMap R M f n ≫ bredonCohomologyCoeffMap R X θ n := by
  have hc : bredonCochainCoeffMap R Y θ ≫ bredonCochainMap R M' f =
      bredonCochainMap R M f ≫ bredonCochainCoeffMap R X θ :=
    (bredonChainPresheafComplex R G X).linearYonedaObjMap_comp_linearYonedaFunctor_map R
      (bredonChainPresheafMap R f) θ
  rw [bredonCohomologyCoeffMap_def, bredonCohomologyMap_def, bredonCohomologyMap_def,
    bredonCohomologyCoeffMap_def, ← HomologicalComplex.homologyMap_comp, hc,
    HomologicalComplex.homologyMap_comp]
end BredonCohomology

/-! ### 2. G-Equivariant Homotopy Invariance of Bredon Cohomology -/

section HomotopyInvariance
variable (R : Type u) [CommRing R] {G X Y : Type u} [Group G]
  [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]
  [ContinuousConstSMul G X] [ContinuousConstSMul G Y]

/-- Chain homotopy between `bredonChainPresheafMap R f₀` and `bredonChainPresheafMap R f₁` induced
by `F : EquivariantHomotopy f₀ f₁`. -/
def bredonChainPresheafHomotopy {f₀ f₁ : EquivariantMap G X Y} (F : EquivariantHomotopy f₀ f₁) :
    Homotopy (bredonChainPresheafMap R f₀) (bredonChainPresheafMap R f₁) where
  hom p q :=
    { app := fun K ↦ (TopCat.Homotopy.singularChainComplexFunctorObjMap
        (f := f₀.fixedPointNatTrans.app K) (g := f₁.fixedPointNatTrans.app K)
        (F.fixedPointHomotopy K.unop.subgroup) (ModuleCat.of R R)).hom p q
      naturality := fun {K₁ K₂} u ↦ by
        let H₀ : TopCat.Homotopy (f₀.fixedPointNatTrans.app K₂) (f₁.fixedPointNatTrans.app K₂) :=
          F.fixedPointHomotopy K₂.unop.subgroup
        let H₁ : TopCat.Homotopy (f₀.fixedPointNatTrans.app K₁) (f₁.fixedPointNatTrans.app K₁) :=
          F.fixedPointHomotopy K₁.unop.subgroup
        let uX := (MulAction.fixedPointFunctor G X).map u
        let uY := (MulAction.fixedPointFunctor G Y).map u
        have hh : (uX ▷ TopCat.I.{u}) ≫ H₀.h = H₁.h ≫ uY := by
          ext ⟨x, t⟩ : 1
          obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (u.unop ((1 : G) : G ⧸ K₂.unop.subgroup))
          refine Subtype.ext ?_; let x' : MulAction.fixedPoints K₁.unop.subgroup X := x
          have hl : (((uX ▷ TopCat.I.{u}) ≫ H₀.h) (x, t)).1 =
              F (TopCat.I.homeomorph t, (MulAction.OrbitCat.fixedPointsMap X u.unop x').1) := rfl
          have hr : ((H₁.h ≫ uY) (x, t)).1 = (MulAction.OrbitCat.fixedPointsMap Y u.unop
              (F.fixedPointHomotopy K₁.unop.subgroup (TopCat.I.homeomorph t, x'))).1 := rfl
          rw [hl, hr, MulAction.OrbitCat.coe_fixedPointsMap_apply,
            MulAction.OrbitCat.coe_fixedPointsMap_apply, ← hg, MulAction.OrbitCat.cosetSmulVal_mk,
            MulAction.OrbitCat.cosetSmulVal_mk, EquivariantHomotopy.coe_fixedPointHomotopy_apply]
          exact F.map_smul (TopCat.I.homeomorph t) g x'.1
        let L := sigmaConst.obj (ModuleCat.of R R)
        let su := TopCat.toSSet.map uX; let sv := TopCat.toSSet.map uY
        let S₀ := H₀.toSSet.toSimplicialObjectHomotopy
        let S₁ := H₁.toSSet.toSimplicialObjectHomotopy
        have hss : (su ▷ Δ[1]) ≫ H₀.toSSet.h = H₁.toSSet.h ≫ sv := by
          dsimp only [su, sv, TopCat.Homotopy.toSSet]
          rw [← MonoidalCategory.whisker_exchange_assoc]
          have hμ := μ_natural_left TopCat.toSSet uX TopCat.I.{u}
          rw [Category.assoc, reassoc_of% hμ, ← Functor.map_comp, hh, Functor.map_comp,
            Category.assoc]
        have hS : ∀ {m : ℕ} (i : Fin (m + 1)), su.app (op ⦋m⦌) ≫ S₀.h i =
            S₁.h i ≫ sv.app (op ⦋m + 1⦌) := fun {m} i ↦ by
          ext σ; have hyon := (SSet.yonedaEquiv_symm_comp σ su).symm
          have hcomp : SSet.yonedaEquiv.symm (su.app (op ⦋m⦌) σ) ▷ Δ[1] ≫ H₀.toSSet.h =
              SSet.yonedaEquiv.symm σ ▷ Δ[1] ≫ H₁.toSSet.h ≫ sv := by
            rw [hyon, MonoidalCategory.comp_whiskerRight_assoc, hss]
          exact congrArg (fun m' : Δ[m] ⊗ Δ[1] ⟶ _ ↦
            m'.app (op ⦋m + 1⦌) (SSet.prodStdSimplex₁.nonDegenerateEquiv i).1) hcomp
        change L.map (su.app (op ⦋p⦌)) ≫
            SimplicialObject.Homotopy.ToChainHomotopy.hom (S₀.whiskerRight L) p q =
          SimplicialObject.Homotopy.ToChainHomotopy.hom (S₁.whiskerRight L) p q ≫
            L.map (sv.app (op ⦋q⦌))
        by_cases hpq : p + 1 = q
        · subst hpq
          rw [SimplicialObject.Homotopy.ToChainHomotopy.hom_eq,
            SimplicialObject.Homotopy.ToChainHomotopy.hom_eq,
            Preadditive.comp_neg, Preadditive.neg_comp, Preadditive.comp_sum, Preadditive.sum_comp]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp]; congr 1
          rw [SimplicialObject.Homotopy.whiskerRight_h, SimplicialObject.Homotopy.whiskerRight_h,
            ← L.map_comp, ← L.map_comp, hS i]
        · rw [SimplicialObject.Homotopy.ToChainHomotopy.hom_eq_zero _ p q hpq,
            SimplicialObject.Homotopy.ToChainHomotopy.hom_eq_zero _ p q hpq,
            Limits.comp_zero, Limits.zero_comp] }
  zero p q hpq := NatTrans.ext <| funext fun K ↦
    (TopCat.Homotopy.singularChainComplexFunctorObjMap (f := f₀.fixedPointNatTrans.app K)
      (g := f₁.fixedPointNatTrans.app K) (F.fixedPointHomotopy K.unop.subgroup)
      (ModuleCat.of R R)).zero p q hpq
  comm n := NatTrans.ext <| funext fun K ↦ by
    have hc := (TopCat.Homotopy.singularChainComplexFunctorObjMap
      (f := f₀.fixedPointNatTrans.app K) (g := f₁.fixedPointNatTrans.app K)
      (F.fixedPointHomotopy K.unop.subgroup) (ModuleCat.of R R)).comm n
    cases n with
    | zero => rw [Homotopy.prevD_chainComplex, Homotopy.dNext_zero_chainComplex] at hc ⊢; exact hc
    | succ m => rw [Homotopy.prevD_chainComplex, Homotopy.dNext_succ_chainComplex] at hc ⊢; exact hc

/-- Cochain homotopy between `bredonCochainMap R M f₀` and `bredonCochainMap R M f₁` induced by
`F : EquivariantHomotopy f₀ f₁`. -/
def bredonCochainHomotopy (M : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R)
    {f₀ f₁ : EquivariantMap G X Y} (F : EquivariantHomotopy f₀ f₁) :
    Homotopy (bredonCochainMap R M f₀) (bredonCochainMap R M f₁) :=
  (bredonChainPresheafHomotopy R F).linearYonedaFunctorMap R M

/-- `G`-equivariant homotopy invariance of Bredon cohomology. -/
theorem bredonCohomologyMap_eq_of_equivariantHomotopic
    (M : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R)
    {f₀ f₁ : EquivariantMap G X Y} (h : EquivariantHomotopic f₀ f₁) (n : ℕ) :
    bredonCohomologyMap R M f₀ n = bredonCohomologyMap R M f₁ n := by
  obtain ⟨F⟩ := h; exact (bredonCochainHomotopy R M F).homologyMap_eq n

/-- Every `G`-equivariant homotopy equivalence `e : EquivariantHomotopyEquiv G X Y` induces an
isomorphism `H^n_G(Y; M) ≅ H^n_G(X; M)` in `ModuleCat R` in every degree `n`. -/
@[expose] def bredonCohomologyIsoOfEquivariantHomotopyEquiv
    (M : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R)
    (e : EquivariantHomotopyEquiv G X Y) (n : ℕ) :
    bredonCohomology R G Y M n ≅ bredonCohomology R G X M n where
  hom := bredonCohomologyMap R M e.toFun n
  inv := bredonCohomologyMap R M e.invFun n
  hom_inv_id := by
    rw [← bredonCohomologyMap_comp,
      bredonCohomologyMap_eq_of_equivariantHomotopic R M e.right_inv n, bredonCohomologyMap_id]
  inv_hom_id := by
    rw [← bredonCohomologyMap_comp,
      bredonCohomologyMap_eq_of_equivariantHomotopic R M e.left_inv n, bredonCohomologyMap_id]

/-- Forward morphism of `bredonCohomologyIsoOfEquivariantHomotopyEquiv R M e n`. -/
@[simp, grind =] theorem bredonCohomologyIsoOfEquivariantHomotopyEquiv_hom
    (M : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R)
    (e : EquivariantHomotopyEquiv G X Y) (n : ℕ) :
    (bredonCohomologyIsoOfEquivariantHomotopyEquiv R M e n).hom =
      bredonCohomologyMap R M e.toFun n := rfl

/-- Inverse morphism of `bredonCohomologyIsoOfEquivariantHomotopyEquiv R M e n`. -/
@[simp, grind =] theorem bredonCohomologyIsoOfEquivariantHomotopyEquiv_inv
    (M : (MulAction.OrbitCat G)ᵒᵖ ⥤ ModuleCat.{u} R)
    (e : EquivariantHomotopyEquiv G X Y) (n : ℕ) :
    (bredonCohomologyIsoOfEquivariantHomotopyEquiv R M e n).inv =
      bredonCohomologyMap R M e.invFun n := rfl
end HomotopyInvariance
end AlgebraicTopology
