module

public import TauCeti.AlgebraicTopology.DGNerve.Functor
public import TauCeti.AlgebraicTopology.DGNerve.RightMappingSpace
public import TauCeti.AlgebraicTopology.DoldKan.SimplexChainMap.Module

import TauCeti.Data.Finset.Basic

import all TauCeti.AlgebraicTopology.DoldKan.Simplices

/-!
# Functoriality of Normalized Simplex Chain Maps and Mapping-Space Naturality

This module establishes the functoriality of normalized simplex chain maps $\mathrm{Ch}_{\Delta}(-)$
along morphisms of cochain complexes, proves naturality of the normalized-chain Dold–Kan
identification $\mathrm{Ch}_{\Delta}(-) \cong \Gamma(\tau_{\le 0}(-))$ and its phrasing via
`TauCeti.cochainToSSet`, and establishes naturality of the right-mapping-space isomorphisms on the
differential graded nerve $N_{\mathrm{dg}}$ under any differential graded functor.

## Main declarations

* `CochainComplex.SimplexChainMap.mapHom`, `CochainComplex.SimplexChainMap.map_mapHom`,
  `CochainComplex.SimplexChainMap.mapHomLinear`: degreewise pushforward of normalized simplex chain
  maps along a cochain morphism, its linearity, and compatibility with simplicial pullback.
* `CochainComplex.simplexChainModuleMap`, `CochainComplex.simplexChainMapsMap`: induced morphisms
  on simplicial `R`-modules and simplicial sets of normalized simplex chain maps.
* `CochainComplex.simplexChainMapEquiv_mapHom`, `CochainComplex.simplexChainMapsIso_hom_naturality`,
  `CochainComplex.simplexChainMapsIso_cochainToSSet_map`: naturality of the normalized-chain
  Dold–Kan comparison with respect to cochain morphisms.
* `TauCeti.dgNerve.mapDGNerve_app_vertex`, `TauCeti.dgNerve.mapDGNerve_app_dgNerveEquiv_symm`,
  `TauCeti.dgNerve.rightMappingSpaceIso_mapDGNerve`,
  `TauCeti.dgNerve.rightMappingSpaceIsoCochainToSSet_mapDGNerve`: action of a differential graded
  functor on vertices and naturality of the right-mapping-space isomorphisms on $N_{\mathrm{dg}}$.
-/

public section

open CategoryTheory Limits Opposite Simplicial HomologicalComplex ComplexShape Finset TauCeti

namespace CochainComplex

section Functoriality

universe v u

variable {R : Type u} [Ring R] {K L M : CochainComplex (ModuleCat.{v} R) ℤ}

namespace SimplexChainMap

variable {m n : ℕ}

/-- Pushforward of a normalized simplex chain map `g : K.SimplexChainMap n` along a morphism
`φ : K ⟶ L` of cochain complexes, acting degreewise on every vertex subset `J`. -/
def mapHom (g : K.SimplexChainMap n) (φ : K ⟶ L) : L.SimplexChainMap n where
  val J d := (φ.f d).hom (g.val J d)
  val_eq_zero_of_ne J d h := by rw [g.val_eq_zero_of_ne J d h, map_zero]
  val_empty := by rw [g.val_empty, map_zero]
  d_val J d := by
    rw [show (L.d d (d + 1)).hom ((φ.f d).hom (g.val J d)) =
      (φ.f (d + 1)).hom ((K.d d (d + 1)).hom (g.val J d)) from congr($(φ.comm d (d + 1)).hom _),
      g.d_val, map_sum]
    exact sum_congr rfl fun j _ ↦ by rw [Units.smul_def, Units.smul_def, map_zsmul]

/-- Propositional unfolding of `CochainComplex.SimplexChainMap.mapHom` on values. -/
theorem mapHom_def (g : K.SimplexChainMap n) (φ : K ⟶ L) :
    (g.mapHom φ).val = fun J d ↦ (φ.f d).hom (g.val J d) := by rfl

/-- Evaluating `g.mapHom φ` on a vertex subset `J` in degree `d` applies `φ.f d` to `g.val J d`. -/
@[simp, grind =]
theorem mapHom_val (g : K.SimplexChainMap n) (φ : K ⟶ L) (J : Finset (Fin (n + 1))) (d : ℤ) :
    (g.mapHom φ).val J d = (φ.f d).hom (g.val J d) := by rfl

/-- Pushing forward a simplex chain map along the identity cochain morphism is the identity. -/
@[simp] theorem mapHom_id (g : K.SimplexChainMap n) : g.mapHom (𝟙 K) = g := by ext J d; simp

/-- Pushing forward a simplex chain map along `φ` then `ψ` agrees with pushing forward along
`φ ≫ ψ`. -/
@[simp] theorem mapHom_comp (g : K.SimplexChainMap n) (φ : K ⟶ L) (ψ : L ⟶ M) :
    (g.mapHom φ).mapHom ψ = g.mapHom (φ ≫ ψ) := by ext J d; simp

/-- Pushing forward the zero simplex chain map along a cochain morphism yields zero. -/
@[simp] theorem zero_mapHom (φ : K ⟶ L) : (0 : K.SimplexChainMap n).mapHom φ = 0 := by ext J d; simp

/-- Pushing forward a sum of simplex chain maps along a cochain morphism is additive. -/
@[simp] theorem add_mapHom (g₁ g₂ : K.SimplexChainMap n) (φ : K ⟶ L) :
    (g₁ + g₂).mapHom φ = g₁.mapHom φ + g₂.mapHom φ := by ext J d; simp

/-- Pushing forward a simplex chain map along a cochain morphism commutes with `R`-scalar
multiplication. -/
@[simp] theorem smul_mapHom (r : R) (g : K.SimplexChainMap n) (φ : K ⟶ L) :
    (r • g).mapHom φ = r • g.mapHom φ := by ext J d; simp

/-- Pushing forward along a cochain morphism commutes with simplicial pullback along `α`. -/
theorem map_mapHom (g : K.SimplexChainMap n) (φ : K ⟶ L) (α : Fin (m + 1) →o Fin (n + 1)) :
    (g.mapHom φ).map α = (g.map α).mapHom φ := by
  ext J d; simp only [map_val, mapHom_val]; split_ifs <;> [rfl; exact (map_zero _).symm]

/-- Pushforward of `n`-simplex chain maps along `φ : K ⟶ L` as an `R`-linear map. -/
def mapHomLinear (φ : K ⟶ L) (n : ℕ) : K.SimplexChainMap n →ₗ[R] L.SimplexChainMap n where
  toFun g := g.mapHom φ
  map_add' g₁ g₂ := add_mapHom g₁ g₂ φ
  map_smul' r g := smul_mapHom r g φ

/-- Propositional unfolding of `CochainComplex.SimplexChainMap.mapHomLinear`. -/
theorem mapHomLinear_def (φ : K ⟶ L) (n : ℕ) : ⇑(mapHomLinear φ n) = fun g ↦ g.mapHom φ := by rfl

/-- The underlying function of `mapHomLinear φ n` sends `g` to `g.mapHom φ`. -/
@[simp, grind =] theorem mapHomLinear_apply (φ : K ⟶ L) (n : ℕ) (g : K.SimplexChainMap n) :
    mapHomLinear φ n g = g.mapHom φ := by rfl

/-- `mapHomLinear` sends the identity cochain morphism to the identity linear map. -/
@[simp] theorem mapHomLinear_id (n : ℕ) : mapHomLinear (𝟙 K) n = LinearMap.id := by ext g; simp

/-- `mapHomLinear` sends compositions of cochain morphisms to compositions of linear maps. -/
@[simp] theorem mapHomLinear_comp (φ : K ⟶ L) (ψ : L ⟶ M) (n : ℕ) :
    mapHomLinear (φ ≫ ψ) n = (mapHomLinear ψ n).comp (mapHomLinear φ n) := by ext g; simp

end SimplexChainMap

private lemma simplexChainModule_map_cast {X₀ : CochainComplex (ModuleCat.{v} R) ℤ}
    {Δ Δ' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ') (x : X₀.simplexChainModule.obj Δ) :
    (eqToHom (X₀.simplexChainModule_obj Δ')).hom ((X₀.simplexChainModule.map θ).hom x) =
      ((eqToHom (X₀.simplexChainModule_obj Δ)).hom x).map θ.unop.toOrderHom := by
  have hAux : ∀ {A B : ModuleCat.{v} R} (h₁ : A = ModuleCat.of R (X₀.SimplexChainMap Δ.unop.len))
      (h₂ : B = ModuleCat.of R (X₀.SimplexChainMap Δ'.unop.len)) (f : A ⟶ B) (y : A),
      f.hom y = (by simp only [h₁, h₂] at y ⊢; exact y.map θ.unop.toOrderHom) →
      (eqToHom h₂).hom (f.hom y) = ((eqToHom h₁).hom y).map θ.unop.toOrderHom := by
    rintro _ _ rfl rfl _ _ hy; exact hy
  exact hAux (X₀.simplexChainModule_obj Δ) (X₀.simplexChainModule_obj Δ')
    (X₀.simplexChainModule.map θ) x (X₀.simplexChainModule_map_apply θ x)

private lemma simplexChainModuleMap_naturality_aux {m n : ℕ} (φ : K ⟶ L)
    (α : Fin (m + 1) →o Fin (n + 1)) {M₁ M₁' M₂ M₂' : ModuleCat.{v} R}
    (hK₁ : M₁ = ModuleCat.of R (K.SimplexChainMap n))
    (hK₂ : M₁' = ModuleCat.of R (K.SimplexChainMap m))
    (hL₁ : M₂ = ModuleCat.of R (L.SimplexChainMap n))
    (hL₂ : M₂' = ModuleCat.of R (L.SimplexChainMap m)) (fK : M₁ ⟶ M₁') (fL : M₂ ⟶ M₂')
    (hfK : ∀ x : M₁, (eqToHom hK₂).hom (fK.hom x) = ((eqToHom hK₁).hom x).map α)
    (hfL : ∀ x : M₂, (eqToHom hL₂).hom (fL.hom x) = ((eqToHom hL₁).hom x).map α) :
    fK ≫ eqToHom hK₂ ≫ ModuleCat.ofHom (SimplexChainMap.mapHomLinear φ m) ≫ eqToHom hL₂.symm =
      (eqToHom hK₁ ≫ ModuleCat.ofHom (SimplexChainMap.mapHomLinear φ n) ≫ eqToHom hL₁.symm) ≫
        fL := by
  subst hK₁ hK₂ hL₁ hL₂; ext g J d
  have h1 : fK.hom g = SimplexChainMap.map g α := hfK g
  have h2 : fL.hom (g.mapHom φ) = (g.mapHom φ).map α := hfL (g.mapHom φ)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, eqToHom_refl, Category.id_comp,
    Category.comp_id, ModuleCat.hom_ofHom, SimplexChainMap.mapHomLinear_apply, h1, h2]
  exact congrArg (fun u ↦ u.val J d) (SimplexChainMap.map_mapHom g φ α).symm

/-- The morphism of simplicial `R`-modules `K.simplexChainModule ⟶ L.simplexChainModule` induced by
a cochain morphism `φ : K ⟶ L`. -/
noncomputable def simplexChainModuleMap (φ : K ⟶ L) :
    K.simplexChainModule ⟶ L.simplexChainModule where
  app Δ := eqToHom (K.simplexChainModule_obj Δ) ≫
    ModuleCat.ofHom (SimplexChainMap.mapHomLinear φ Δ.unop.len) ≫
    eqToHom (L.simplexChainModule_obj Δ).symm
  naturality Δ Δ' θ := simplexChainModuleMap_naturality_aux φ θ.unop.toOrderHom
    (K.simplexChainModule_obj Δ) (K.simplexChainModule_obj Δ')
    (L.simplexChainModule_obj Δ) (L.simplexChainModule_obj Δ')
    (K.simplexChainModule.map θ) (L.simplexChainModule.map θ)
    (simplexChainModule_map_cast θ) (simplexChainModule_map_cast θ)

/-- Propositional unfolding of `CochainComplex.simplexChainModuleMap` on components. -/
theorem simplexChainModuleMap_def (φ : K ⟶ L) (Δ : SimplexCategoryᵒᵖ) :
    (simplexChainModuleMap φ).app Δ = eqToHom (K.simplexChainModule_obj Δ) ≫
      ModuleCat.ofHom (SimplexChainMap.mapHomLinear φ Δ.unop.len) ≫
      eqToHom (L.simplexChainModule_obj Δ).symm := by rfl

/-- Under the identification `simplexChainModule_obj`, `(simplexChainModuleMap φ).app Δ` acts as
`SimplexChainMap.mapHom · φ`. -/
@[simp, grind =] theorem simplexChainModuleMap_app_apply (φ : K ⟶ L) (Δ : SimplexCategoryᵒᵖ)
    (g : K.SimplexChainMap Δ.unop.len) :
    (eqToHom (L.simplexChainModule_obj Δ)).hom (((simplexChainModuleMap φ).app Δ).hom
      ((eqToHom (K.simplexChainModule_obj Δ).symm).hom g)) = g.mapHom φ := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    simplexChainModuleMap_def]
  simp

/-- `simplexChainModuleMap` preserves identity cochain morphisms. -/
@[simp]
theorem simplexChainModuleMap_id : simplexChainModuleMap (𝟙 K) = 𝟙 K.simplexChainModule := by
  ext Δ : 2; rw [simplexChainModuleMap_def, NatTrans.id_app, SimplexChainMap.mapHomLinear_id,
    ModuleCat.ofHom_id]; simp

/-- `simplexChainModuleMap` preserves composition of cochain morphisms. -/
@[simp] theorem simplexChainModuleMap_comp (φ : K ⟶ L) (ψ : L ⟶ M) :
    simplexChainModuleMap (φ ≫ ψ) = simplexChainModuleMap φ ≫ simplexChainModuleMap ψ := by
  ext Δ : 2; rw [NatTrans.comp_app, simplexChainModuleMap_def, simplexChainModuleMap_def,
    simplexChainModuleMap_def, SimplexChainMap.mapHomLinear_comp, ModuleCat.ofHom_comp]; simp

/-- The morphism of simplicial sets `K.simplexChainMaps ⟶ L.simplexChainMaps` induced by `φ`. -/
noncomputable def simplexChainMapsMap (φ : K ⟶ L) : K.simplexChainMaps ⟶ L.simplexChainMaps where
  app _ := ↾fun g ↦ g.mapHom φ
  naturality _ _ θ := by ext g; exact (SimplexChainMap.map_mapHom g φ θ.unop.toOrderHom).symm

/-- Propositional unfolding of `CochainComplex.simplexChainMapsMap` on components. -/
theorem simplexChainMapsMap_def (φ : K ⟶ L) (Δ : SimplexCategoryᵒᵖ) :
    (simplexChainMapsMap φ).app Δ = ↾fun g ↦ g.mapHom φ := by rfl

/-- On simplices, `(simplexChainMapsMap φ).app Δ` sends `g` to `g.mapHom φ`. -/
@[simp, grind =] theorem simplexChainMapsMap_app_apply (φ : K ⟶ L) (Δ : SimplexCategoryᵒᵖ)
    (g : K.simplexChainMaps.obj Δ) : (simplexChainMapsMap φ).app Δ g = g.mapHom φ := by rfl

/-- `simplexChainMapsMap` preserves identity cochain morphisms. -/
@[simp] theorem simplexChainMapsMap_id : simplexChainMapsMap (𝟙 K) = 𝟙 K.simplexChainMaps := by
  ext _ g; exact g.mapHom_id

/-- `simplexChainMapsMap` preserves composition of cochain morphisms. -/
@[simp] theorem simplexChainMapsMap_comp (φ : K ⟶ L) (ψ : L ⟶ M) :
    simplexChainMapsMap (φ ≫ ψ) = simplexChainMapsMap φ ≫ simplexChainMapsMap ψ := by
  ext _ g; exact (g.mapHom_comp φ ψ).symm

end Functoriality

section DoldKanNaturality

universe v

private lemma homΓObjEquiv_naturality_right {C : Type*} [Category* C] [Abelian C] [HasCoproducts C]
    (R₀ : C) {L₁ L₂ : ChainComplex C ℕ} (ψ : L₁ ⟶ L₂) (n : ℕ)
    (x : R₀ ⟶ (Idempotents.DoldKan.Γ.obj L₁) _⦋n⦌) :
    (CategoryTheory.Abelian.DoldKan.homΓObjEquiv R₀ L₂ n
      (x ≫ (Idempotents.DoldKan.Γ.map ψ).app (op ⦋n⦌))).1 =
    (CategoryTheory.Abelian.DoldKan.homΓObjEquiv R₀ L₁ n x).1 ≫ ψ := by
  have h1 := (SSet.yonedaEquiv_symm_comp x
    (Functor.whiskerRight (Idempotents.DoldKan.Γ.map ψ) (coyoneda.obj (op R₀)))).symm
  refine (congrArg (fun y ↦ (AlgebraicTopology.DoldKan.normalizedMooreComplexHomEquiv _ L₂
    ((CategoryTheory.Abelian.DoldKan.equivalence.toAdjunction.homEquiv _ L₂).symm
      ((((sigmaConstAdj R₀).whiskerRight SimplexCategoryᵒᵖ).homEquiv _ _).symm y))).1)
        h1).trans ?_
  refine (congrArg (fun y ↦ (AlgebraicTopology.DoldKan.normalizedMooreComplexHomEquiv _ L₂
    ((CategoryTheory.Abelian.DoldKan.equivalence.toAdjunction.homEquiv _ L₂).symm y)).1)
      (Adjunction.homEquiv_naturality_right_symm ((sigmaConstAdj R₀).whiskerRight SimplexCategoryᵒᵖ)
        _ (Idempotents.DoldKan.Γ.map ψ))).trans ?_
  refine (congrArg (fun y ↦ (AlgebraicTopology.DoldKan.normalizedMooreComplexHomEquiv _ L₂ y).1)
    (Adjunction.homEquiv_naturality_right_symm
      CategoryTheory.Abelian.DoldKan.equivalence.toAdjunction _ ψ)).trans ?_
  exact (AlgebraicTopology.DoldKan.normalizedMooreComplexHomEquiv_apply_coe _ L₂ _).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ψ)
      (AlgebraicTopology.DoldKan.normalizedMooreComplexHomEquiv_apply_coe _ L₁ _).symm))

section Ring

variable {R : Type v} [Ring R] {K L : CochainComplex (ModuleCat.{v} R) ℤ}

private lemma chainComplexHomEquiv_mapHom {n : ℕ} (g : K.SimplexChainMap n) (φ : K ⟶ L) :
    (SimplexChainMap.chainComplexHomEquiv (g.mapHom φ)).1 =
      (SimplexChainMap.chainComplexHomEquiv g).1 ≫ truncLE'Map φ embeddingDownNat := by
  ext m : 1; rw [← cancel_mono (L.truncLE'ToX m)]
  refine SSet.chainComplex_hom_ext fun α ↦ ?_
  rw [SimplexChainMap.ιChainComplex_chainComplexHomEquiv_f (g.mapHom φ) α,
    HomologicalComplex.comp_f, Category.assoc, truncLE'Map_f_truncLE'ToX,
    ← Category.assoc ((SimplexChainMap.chainComplexHomEquiv g).1.f m),
    ← Category.assoc (Δ[n].ιChainComplex α),
    SimplexChainMap.ιChainComplex_chainComplexHomEquiv_f g α, SimplexChainMap.map_mapHom]
  ext; simp

/-- The simplex bijection `CochainComplex.simplexChainMapEquiv` intertwines `SimplexChainMap.mapHom`
with the action of `Idempotents.DoldKan.Γ` on the good truncation. -/
theorem simplexChainMapEquiv_mapHom {n : ℕ} (g : K.SimplexChainMap n) (φ : K ⟶ L) :
    L.simplexChainMapEquiv n (g.mapHom φ) =
      ((Idempotents.DoldKan.Γ.map (truncLE'Map φ embeddingDownNat)).app (op ⦋n⦌)).hom
        (K.simplexChainMapEquiv n g) := by
  let e := CategoryTheory.Abelian.DoldKan.homΓObjEquiv
    (ModuleCat.of R R) (K.truncLE' embeddingDownNat) n
  have h : (CategoryTheory.Abelian.DoldKan.homΓObjEquiv _ _ n).symm
      (SimplexChainMap.chainComplexHomEquiv (g.mapHom φ)) =
      e.symm (SimplexChainMap.chainComplexHomEquiv g) ≫
        (Idempotents.DoldKan.Γ.map (truncLE'Map φ embeddingDownNat)).app (op ⦋n⦌) := by
    rw [Equiv.symm_apply_eq]
    exact Subtype.ext ((homΓObjEquiv_naturality_right _ _ n _).trans
      ((congrArg (fun x ↦ x.1 ≫ _) (e.apply_symm_apply _)).trans
        (chainComplexHomEquiv_mapHom g φ).symm)).symm
  rw [simplexChainMapEquiv_apply, simplexChainMapEquiv_apply, h, ModuleCat.hom_comp,
    LinearMap.comp_apply]

/-- Naturality of the normalized-chain Dold–Kan isomorphism `CochainComplex.simplexChainMapsIso`
with respect to any morphism `φ : K ⟶ L` of cochain complexes. -/
@[reassoc]
theorem simplexChainMapsIso_hom_naturality (φ : K ⟶ L) :
    K.simplexChainMapsIso.hom ≫
        Functor.whiskerRight (Idempotents.DoldKan.Γ.map (truncLE'Map φ embeddingDownNat))
          (forget (ModuleCat.{v} R)) =
      simplexChainMapsMap φ ≫ L.simplexChainMapsIso.hom := by
  ext ⟨m⟩ g; induction m using SimplexCategory.rec with | _ n =>
  exact (simplexChainMapEquiv_mapHom g φ).symm

end Ring

section CommRing

variable {R : Type v} [CommRing R] {K L : CochainComplex (ModuleCat.{v} R) ℤ}

/-- Naturality of `CochainComplex.simplexChainMapsIso` phrased directly against
`TauCeti.cochainToSSet`. -/
@[reassoc]
theorem simplexChainMapsIso_cochainToSSet_map (φ : K ⟶ L) :
    K.simplexChainMapsIso.hom ≫ eqToHom (cochainToSSet_obj R K).symm ≫ (cochainToSSet R).map φ =
      simplexChainMapsMap φ ≫ L.simplexChainMapsIso.hom ≫ eqToHom (cochainToSSet_obj R L).symm := by
  have hAux : ∀ {X₁ X₂ Y₁ Y₂ : SSet.{v}} (h₁ : X₁ = Y₁) (h₂ : X₂ = Y₂) (u : Y₁ ⟶ Y₂) (m : X₁ ⟶ X₂),
      m = (by simp only [h₁, h₂]; exact u) → eqToHom h₁.symm ≫ m = u ≫ eqToHom h₂.symm := by
    rintro _ _ _ _ rfl rfl _ _ rfl; simp
  rw [hAux (cochainToSSet_obj R K) (cochainToSSet_obj R L) _ _ (cochainToSSet_map R φ)]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (simplexChainMapsIso_hom_naturality φ)).trans (Category.assoc _ _ _))

end CommRing

end DoldKanNaturality

end CochainComplex

namespace TauCeti.dgNerve

section MappingSpaceNaturality

universe v u

variable {R : Type v} [CommRing R] {C D : Type u} [DGCategory R C] [DGCategory R D]
  (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) (X Y : C)

/-- A differential graded functor sends the vertex `DGNerve.Simplex.vertex X` to
`DGNerve.Simplex.vertex (F.obj X)`. -/
@[simp]
theorem mapDGNerve_app_vertex :
    F.mapDGNerve.app (op ⦋0⦌) (DGNerve.Simplex.vertex X) = DGNerve.Simplex.vertex (F.obj X) :=
  (F.mapDGNerve_app (Δ := op ⦋0⦌) (DGNerve.Simplex.vertex X)).trans (F.mapDGNerveSimplex_vertex X)

/-- A differential graded functor sends `(dgNerveEquiv R C).symm X` to
`(dgNerveEquiv R D).symm (F.obj X)`. -/
theorem mapDGNerve_app_dgNerveEquiv_symm :
    F.mapDGNerve.app (op ⦋0⦌) ((dgNerveEquiv R C).symm X) =
      (dgNerveEquiv R D).symm (F.obj X) := by
  rw [dgNerveEquiv_symm_apply, dgNerveEquiv_symm_apply, mapDGNerve_app_vertex]

/-- Naturality of `TauCeti.dgNerve.rightMappingSpaceIso` under any differential graded functor. -/
@[reassoc]
theorem rightMappingSpaceIso_mapDGNerve :
    SSet.rightMappingSpace.map ((dgNerveEquiv R C).symm X) ((dgNerveEquiv R C).symm Y)
        F.mapDGNerve ≫
      eqToHom (by rw [mapDGNerve_app_dgNerveEquiv_symm, mapDGNerve_app_dgNerveEquiv_symm]) ≫
        (rightMappingSpaceIso (R := R) (F.obj X) (F.obj Y)).hom =
      (rightMappingSpaceIso (R := R) X Y).hom ≫
        SSet.uliftFunctor.{u, v}.map (CochainComplex.simplexChainMapsMap (F.map X Y)) := by
  have hx := mapDGNerve_app_dgNerveEquiv_symm F X
  have hy := mapDGNerve_app_dgNerveEquiv_symm F Y
  ext ⟨m⟩ s; induction m using SimplexCategory.rec with | _ n =>
  let s' : ((dgNerve R D).rightMappingSpace ((dgNerveEquiv R D).symm (F.obj X))
      ((dgNerveEquiv R D).symm (F.obj Y)) : SSet) _⦋n⦌ :=
    (eqToHom (by rw [hx, hy]) :
      ((dgNerve R D).rightMappingSpace (F.mapDGNerve.app _ ((dgNerveEquiv R C).symm X))
        (F.mapDGNerve.app _ ((dgNerveEquiv R C).symm Y)) : SSet) ⟶ _).app (op ⦋n⦌)
      ((SSet.rightMappingSpace.map _ _ F.mapDGNerve).app (op ⦋n⦌) s)
  have hLHS := rightMappingSpaceIso_hom_app_apply (F.obj X) (F.obj Y) (op ⦋n⦌) s'
  have hRHS : (((rightMappingSpaceIso (R := R) X Y).hom ≫ SSet.uliftFunctor.{u, v}.map
      (CochainComplex.simplexChainMapsMap (F.map X Y))).app (op ⦋n⦌) s) =
      ULift.up ((rightMappingSpaceEquiv X Y n s).mapHom (F.map X Y)) :=
    (congrArg ((SSet.uliftFunctor.{u, v}.map (CochainComplex.simplexChainMapsMap (F.map X Y))).app
      (op ⦋n⦌)) (rightMappingSpaceIso_hom_app_apply X Y (op ⦋n⦌) s)).trans
      (congrArg ULift.up (CochainComplex.simplexChainMapsMap_app_apply (F.map X Y) (op ⦋n⦌) _))
  change (rightMappingSpaceIso (R := R) (F.obj X) (F.obj Y)).hom.app (op ⦋n⦌) s' =
    (((rightMappingSpaceIso (R := R) X Y).hom ≫ SSet.uliftFunctor.{u, v}.map
      (CochainComplex.simplexChainMapsMap (F.map X Y))).app (op ⦋n⦌) s)
  rw [hLHS, hRHS]; congr 1
  have hs' : (s'.1 : DGNerve.Simplex R D (n + 1)) = F.mapDGNerveSimplex s.1 := by
    have h1 : ∀ {x x' y y' : (dgNerve R D) _⦋0⦌} (hx₀ : x = x') (hy₀ : y = y')
        (t : ((dgNerve R D).rightMappingSpace x y : SSet) _⦋n⦌),
        (((eqToHom (by rw [hx₀, hy₀]) : ((dgNerve R D).rightMappingSpace x y : SSet) ⟶
          ((dgNerve R D).rightMappingSpace x' y' : SSet)).app (op ⦋n⦌) t).1 :
            DGNerve.Simplex R D (n + 1)) = t.1 := by rintro _ _ _ _ rfl rfl _; rfl
    exact (h1 hx hy _).trans ((SSet.rightMappingSpace.map_app_coe F.mapDGNerve s).trans
      (F.mapDGNerve_app s.1))
  ext J d; rcases J.eq_empty_or_nonempty with rfl | hJ
  · simp
  obtain ⟨i, S, hS, rfl⟩ := hJ.exists_subset_Ioi_insert_eq
  have hi : i ∉ S := fun h ↦ notMem_Ioi_self (hS h)
  by_cases hd : d + #S = 0
  · let σC : DGNerve.Simplex R C (n + 1) := s.1
    let σD : DGNerve.Simplex R D (n + 1) := s'.1
    have hL := rightMappingSpaceEquiv_apply_val_insert_heq σD s'.2 hS hd
    have hR := rightMappingSpaceEquiv_apply_val_insert_heq σC s.2 hS hd
    have hmem := (mem_rightMappingSpace_iff σC).1 s.2
    apply MulAction.injective ((((#S).choose 2 : ℕ) : ℤ).negOnePow); apply eq_of_heq
    have hS' : S.map Fin.castSuccEmb ⊆ Ioo i.castSucc (Fin.last (n + 1)) := fun a ha ↦ by
      obtain ⟨t, ht, rfl⟩ := mem_map.1 ha
      exact mem_Ioo.2 ⟨Fin.castSucc_lt_castSucc_iff.2 (mem_Ioi.1 (hS ht)), Fin.castSucc_lt_last t⟩
    have hcoh : σD.coh i.castSucc (Fin.last (n + 1)) (S.map Fin.castSuccEmb) d
        (Fin.castSucc_lt_last i).le hS' (by rw [card_map]; exact hd) ≍
        F.dgMap d (σC.coh i.castSucc (Fin.last (n + 1)) (S.map Fin.castSuccEmb) d
          (Fin.castSucc_lt_last i).le hS' (by rw [card_map]; exact hd)) := by
      have hEq : σD = F.mapDGNerveSimplex σC := hs'
      rw [hEq, F.mapDGNerveSimplex_coh]; rfl
    have hF : ∀ {A B : C} (hA : A = X) (hB : B = Y) (u : DGHom R d A B) (v : DGHom R d X Y),
        u ≍ v → F.dgMap d u ≍ ((F.map X Y).f d).hom v := by
      rintro _ _ rfl rfl u v huv; cases eq_of_heq huv; exact heq_of_eq (F.dgMap_apply u)
    have hsmul : ((((#S).choose 2 : ℕ) : ℤ).negOnePow •
        ((rightMappingSpaceEquiv X Y n s).mapHom (F.map X Y)).val (insert i S) d) =
        ((F.map X Y).f d).hom ((((#S).choose 2 : ℕ) : ℤ).negOnePow •
          (rightMappingSpaceEquiv X Y n s).val (insert i S) d) := by
      simp only [CochainComplex.SimplexChainMap.mapHom_val, Units.smul_def, map_zsmul]
    exact hL.trans (hcoh.trans ((hF (hmem.1 i) hmem.2.1 _ _ hR.symm).trans (heq_of_eq hsmul.symm)))
  · have hd' : d + #(insert i S) ≠ 1 := by rw [card_insert_of_notMem hi]; push_cast; omega
    rw [(rightMappingSpaceEquiv (F.obj X) (F.obj Y) n s').val_eq_zero_of_ne _ _ hd',
      CochainComplex.SimplexChainMap.mapHom_val,
      (rightMappingSpaceEquiv X Y n s).val_eq_zero_of_ne _ _ hd', map_zero]

/-- Naturality of `TauCeti.dgNerve.rightMappingSpaceIsoCochainToSSet` under any DG functor `F`. -/
@[reassoc]
theorem rightMappingSpaceIsoCochainToSSet_mapDGNerve :
    SSet.rightMappingSpace.map ((dgNerveEquiv R C).symm X) ((dgNerveEquiv R C).symm Y)
        F.mapDGNerve ≫
      eqToHom (by rw [mapDGNerve_app_dgNerveEquiv_symm, mapDGNerve_app_dgNerveEquiv_symm]) ≫
        (rightMappingSpaceIsoCochainToSSet (R := R) (F.obj X) (F.obj Y)).hom =
      (rightMappingSpaceIsoCochainToSSet (R := R) X Y).hom ≫
        SSet.uliftFunctor.{u, v}.map ((cochainToSSet R).map (F.map X Y)) := by
  rw [rightMappingSpaceIsoCochainToSSet_def, rightMappingSpaceIsoCochainToSSet_def]
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Functor.map_comp, Category.assoc]
  rw [rightMappingSpaceIso_mapDGNerve_assoc]
  simp only [← Functor.map_comp, CochainComplex.simplexChainMapsIso_cochainToSSet_map]

end MappingSpaceNaturality

end TauCeti.dgNerve
