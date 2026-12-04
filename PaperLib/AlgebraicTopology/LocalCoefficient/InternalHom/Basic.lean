module

public import TauCeti.AlgebraicTopology.LocalCoefficient

/-!
# Internal Hom and Contragredient Dual Local Coefficient Systems

Over a commutative ring $R$, invertibility of morphisms in the fundamental groupoid $\Pi_1(X)$ of a
topological space $X$ equips the category of local coefficient systems with an internal Hom functor
$\mathcal{H}\mathrm{om}_R(L, K)$ whose fibre over $x \in X$ is $\mathrm{Hom}_R(L(x), K(x))$ and
whose parallel transport along $\gamma : x \to y$ acts by contragredient conjugation
$\varphi \mapsto K(\gamma) \circ \varphi \circ L(\gamma^{-1})$. Specializing $K$ to a constant
local system $\underline{M}$ yields the $M$-valued dual local system
$D_M(L) = \mathcal{H}\mathrm{om}_R(L, \underline{M})$ and the contragredient linear dual
$L^\vee = \mathcal{H}\mathrm{om}_R(L, \underline{R})$.

This module constructs `TauCeti.LocalCoefficientSystem.homSystem`, its contravariant-covariant
bifunctoriality (`homSystemMap`, `homSystemIso`), compatibility with pullback along continuous maps
(`pullbackHomSystemIso`), basepoint monodromy identification with `Representation.linHom`
(`monodromyRepresentation_homSystem`), and the specializations `dualSystem` and `linearDual`
together with their functoriality, pullback, and monodromy APIs.

## Main declarations

- `TauCeti.LocalCoefficientSystem.homSystem`, `TauCeti.LocalCoefficientSystem.homSystemMap`,
  `TauCeti.LocalCoefficientSystem.homSystemIso`,
  `TauCeti.LocalCoefficientSystem.pullbackHomSystemIso`,
  `TauCeti.LocalCoefficientSystem.monodromyRepresentation_homSystem`: internal Hom local system,
  bifunctoriality, pullback compatibility, and basepoint monodromy representation.
- `TauCeti.LocalCoefficientSystem.dualSystem`,
  `TauCeti.LocalCoefficientSystem.dualSystemCoefficientMap`,
  `TauCeti.LocalCoefficientSystem.dualSystemValueMap`,
  `TauCeti.LocalCoefficientSystem.pullbackDualSystemIso`,
  `TauCeti.LocalCoefficientSystem.monodromyRepresentation_dualSystem`: $M$-valued contragredient
  dual local system and its functoriality, pullback, and monodromy representation.
- `TauCeti.LocalCoefficientSystem.linearDual`, `TauCeti.LocalCoefficientSystem.linearDualMap`,
  `TauCeti.LocalCoefficientSystem.pullbackLinearDualIso`,
  `TauCeti.LocalCoefficientSystem.monodromyRepresentation_linearDual`: contragredient linear dual
  local system and its functoriality, pullback, and monodromy representation.
-/

public section

noncomputable section

open CategoryTheory

universe u v w w₁ w₂ v₁ v₂

namespace TauCeti

namespace LocalCoefficientSystem

/-! ### Internal Hom and contragredient dual local systems -/

section HomSystem

variable {R : Type u} [CommRing R] {X : TopCat.{v}}

/-- The internal Hom local coefficient system $\mathcal{H}\mathrm{om}_R(L, K)$ over a commutative
ring $R$: its fibre over $x$ is `ModuleCat.of R (L.obj x →ₗ[R] K.obj x)`, and parallel transport
along $\gamma : x \to y$ sends $\varphi$ to $(K.\mathrm{map}\;\gamma) \circ \varphi \circ
(L.\mathrm{map}\;\gamma^{-1})$. -/
@[expose] def homSystem (L : LocalCoefficientSystem.{u, v, w₁} R X)
    (K : LocalCoefficientSystem.{u, v, w₂} R X) :
    LocalCoefficientSystem.{u, v, max w₁ w₂} R X where
  obj x := ModuleCat.of R (L.obj x →ₗ[R] K.obj x)
  map {x y} γ := ModuleCat.ofHom
    { toFun φ := (K.map γ).hom ∘ₗ φ ∘ₗ (L.map (inv γ)).hom
      map_add' φ ψ := by simp [LinearMap.add_comp, LinearMap.comp_add]
      map_smul' r φ := by simp [LinearMap.smul_comp, LinearMap.comp_smul] }
  map_id x := by ext φ a; simp [IsIso.inv_id]
  map_comp {x y z} γ δ := by ext φ a; simp [IsIso.inv_comp, LinearMap.comp_assoc]

/-- Elements of the fibre `(homSystem L K).obj x` coerce to functions `L.obj x → K.obj x`. -/
instance instFunLikeHomSystemObj (L : LocalCoefficientSystem.{u, v, w₁} R X)
    (K : LocalCoefficientSystem.{u, v, w₂} R X) (x : FundamentalGroupoid X) :
    FunLike ((homSystem L K).obj x) (L.obj x) (K.obj x) :=
  inferInstanceAs (FunLike (L.obj x →ₗ[R] K.obj x) (L.obj x) (K.obj x))

/-- Elements of `(homSystem L K).obj x` act as $R$-linear maps `L.obj x →ₗ[R] K.obj x`. -/
instance instLinearMapClassHomSystemObj (L : LocalCoefficientSystem.{u, v, w₁} R X)
    (K : LocalCoefficientSystem.{u, v, w₂} R X) (x : FundamentalGroupoid X) :
    LinearMapClass ((homSystem L K).obj x) R (L.obj x) (K.obj x) :=
  inferInstanceAs (LinearMapClass (L.obj x →ₗ[R] K.obj x) R (L.obj x) (K.obj x))

/-- Extensionality for elements of the fibre `(homSystem L K).obj x`. -/
@[ext]
theorem homSystem_obj_ext {L : LocalCoefficientSystem.{u, v, w₁} R X}
    {K : LocalCoefficientSystem.{u, v, w₂} R X} {x : FundamentalGroupoid X}
    {φ ψ : (homSystem L K).obj x} (h : ∀ a, φ a = ψ a) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- The fibre of `homSystem L K` over `x` is `ModuleCat.of R (L.obj x →ₗ[R] K.obj x)`. -/
theorem homSystem_obj (L : LocalCoefficientSystem.{u, v, w₁} R X)
    (K : LocalCoefficientSystem.{u, v, w₂} R X) (x : FundamentalGroupoid X) :
    (homSystem L K).obj x = ModuleCat.of R (L.obj x →ₗ[R] K.obj x) := rfl

/-- Parallel transport of `φ` in `homSystem L K` along `γ` evaluates on `a` as
`K.map γ (φ (L.map (inv γ) a))`. -/
@[simp, grind =]
theorem homSystem_map_apply (L : LocalCoefficientSystem.{u, v, w₁} R X)
    (K : LocalCoefficientSystem.{u, v, w₂} R X) {x y : FundamentalGroupoid X} (γ : x ⟶ y)
    (φ : (homSystem L K).obj x) (a : L.obj y) :
    (((homSystem L K).map γ).hom φ) a = K.map γ (φ (L.map (inv γ) a)) := rfl

/-- Evaluating a transported homomorphism in `homSystem L K` on a transported element of `L`
intertwines transport in `L` and `K`. -/
theorem homSystem_map_apply_map (L : LocalCoefficientSystem.{u, v, w₁} R X)
    (K : LocalCoefficientSystem.{u, v, w₂} R X) {x y : FundamentalGroupoid X} (γ : x ⟶ y)
    (φ : (homSystem L K).obj x) (b : L.obj x) :
    (((homSystem L K).map γ).hom φ) (L.map γ b) = K.map γ (φ b) := by simp

/-- Contravariant-covariant functoriality of `homSystem`: morphisms `α : L' ⟶ L` and
`β : K ⟶ K'` induce `homSystem L K ⟶ homSystem L' K'` acting fibrewise by
`φ ↦ β_x ∘ φ ∘ α_x`. -/
def homSystemMap {L L' : LocalCoefficientSystem.{u, v, w₁} R X}
    {K K' : LocalCoefficientSystem.{u, v, w₂} R X} (α : L' ⟶ L) (β : K ⟶ K') :
    homSystem L K ⟶ homSystem L' K' where
  app x := ModuleCat.ofHom
    { toFun φ := (β.app x).hom ∘ₗ φ ∘ₗ (α.app x).hom
      map_add' φ ψ := by simp [LinearMap.add_comp, LinearMap.comp_add]
      map_smul' r φ := by simp [LinearMap.smul_comp, LinearMap.comp_smul] }
  naturality {x y} γ := by
    ext φ a
    change β.app y (K.map γ (φ (L.map (inv γ) (α.app y a)))) =
      K'.map γ (β.app x (φ (α.app x (L'.map (inv γ) a))))
    rw [← α.naturality_apply (inv γ) a, β.naturality_apply γ]

/-- Pointwise evaluation of `homSystemMap α β` at `x`, `φ`, and `a`. -/
@[simp, grind =]
theorem homSystemMap_app_apply {L L' : LocalCoefficientSystem.{u, v, w₁} R X}
    {K K' : LocalCoefficientSystem.{u, v, w₂} R X} (α : L' ⟶ L) (β : K ⟶ K')
    (x : FundamentalGroupoid X) (φ : (homSystem L K).obj x) (a : L'.obj x) :
    (((homSystemMap α β).app x).hom φ) a = β.app x (φ (α.app x a)) := by rfl

/-- `homSystemMap` preserves identity morphisms. -/
@[simp]
theorem homSystemMap_id (L : LocalCoefficientSystem.{u, v, w₁} R X)
    (K : LocalCoefficientSystem.{u, v, w₂} R X) :
    homSystemMap (𝟙 L) (𝟙 K) = 𝟙 (homSystem L K) := by ext x φ a; simp

/-- `homSystemMap` respects composition contravariantly in the first argument and covariantly in
the second. -/
@[reassoc]
theorem homSystemMap_comp {L₁ L₂ L₃ : LocalCoefficientSystem.{u, v, w₁} R X}
    {K₁ K₂ K₃ : LocalCoefficientSystem.{u, v, w₂} R X}
    (α₁ : L₂ ⟶ L₁) (α₂ : L₃ ⟶ L₂)
    (β₁ : K₁ ⟶ K₂) (β₂ : K₂ ⟶ K₃) :
    homSystemMap (α₂ ≫ α₁) (β₁ ≫ β₂) =
      homSystemMap α₁ β₁ ≫ homSystemMap α₂ β₂ := by
  ext x φ a; simp

/-- Isomorphisms `eL : L' ≅ L` and `eK : K ≅ K'` induce an isomorphism
`homSystem L K ≅ homSystem L' K'`. -/
def homSystemIso {L L' : LocalCoefficientSystem.{u, v, w₁} R X}
    {K K' : LocalCoefficientSystem.{u, v, w₂} R X} (eL : L' ≅ L) (eK : K ≅ K') :
    homSystem L K ≅ homSystem L' K' where
  hom := homSystemMap eL.hom eK.hom
  inv := homSystemMap eL.inv eK.inv
  hom_inv_id := by rw [← homSystemMap_comp, eL.inv_hom_id, eK.hom_inv_id, homSystemMap_id]
  inv_hom_id := by rw [← homSystemMap_comp, eL.hom_inv_id, eK.inv_hom_id, homSystemMap_id]

/-- The forward morphism of `homSystemIso eL eK` is `homSystemMap eL.hom eK.hom`. -/
@[simp]
theorem homSystemIso_hom {L L' : LocalCoefficientSystem.{u, v, w₁} R X}
    {K K' : LocalCoefficientSystem.{u, v, w₂} R X} (eL : L' ≅ L) (eK : K ≅ K') :
    (homSystemIso eL eK).hom = homSystemMap eL.hom eK.hom := by rfl

/-- The inverse morphism of `homSystemIso eL eK` is `homSystemMap eL.inv eK.inv`. -/
@[simp]
theorem homSystemIso_inv {L L' : LocalCoefficientSystem.{u, v, w₁} R X}
    {K K' : LocalCoefficientSystem.{u, v, w₂} R X} (eL : L' ≅ L) (eK : K ≅ K') :
    (homSystemIso eL eK).inv = homSystemMap eL.inv eK.inv := by rfl

/-- Pullback along a continuous map `f : C(X, Y)` commutes canonically with `homSystem` via the
componentwise-identity isomorphism. -/
def pullbackHomSystemIso {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    (L : LocalCoefficientSystem.{u, v₂, w₁} R Y)
    (K : LocalCoefficientSystem.{u, v₂, w₂} R Y) :
    (pullback f).obj (homSystem L K) ≅
      homSystem ((pullback f).obj L) ((pullback f).obj K) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {x y} γ ↦ by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro (φ : L.obj ((FundamentalGroupoid.map f).obj x) →ₗ[R]
      K.obj ((FundamentalGroupoid.map f).obj x))
    apply LinearMap.ext
    intro a
    change K.map ((FundamentalGroupoid.map f).map γ)
        (φ (L.map (inv ((FundamentalGroupoid.map f).map γ)) a)) =
      K.map ((FundamentalGroupoid.map f).map γ)
        (φ (L.map ((FundamentalGroupoid.map f).map (inv γ)) a))
    rw [(FundamentalGroupoid.map f).map_inv]

/-- Each forward component of `pullbackHomSystemIso f L K` is the identity. -/
@[simp]
theorem pullbackHomSystemIso_hom_app {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    (L : LocalCoefficientSystem.{u, v₂, w₁} R Y)
    (K : LocalCoefficientSystem.{u, v₂, w₂} R Y) (x : FundamentalGroupoid X) :
    (pullbackHomSystemIso f L K).hom.app x = 𝟙 _ := by rfl

/-- Each inverse component of `pullbackHomSystemIso f L K` is the identity. -/
@[simp]
theorem pullbackHomSystemIso_inv_app {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    (L : LocalCoefficientSystem.{u, v₂, w₁} R Y)
    (K : LocalCoefficientSystem.{u, v₂, w₂} R Y) (x : FundamentalGroupoid X) :
    (pullbackHomSystemIso f L K).inv.app x = 𝟙 _ := by rfl

/-- The pullback comparison `pullbackHomSystemIso` is natural in both local system arguments. -/
@[reassoc]
theorem pullbackHomSystemIso_hom_naturality {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    {L L' : LocalCoefficientSystem.{u, v₂, w₁} R Y}
    {K K' : LocalCoefficientSystem.{u, v₂, w₂} R Y} (α : L' ⟶ L) (β : K ⟶ K') :
    (pullback f).map (homSystemMap α β) ≫ (pullbackHomSystemIso f L' K').hom =
      (pullbackHomSystemIso f L K).hom ≫
        homSystemMap ((pullback f).map α) ((pullback f).map β) := by
  apply NatTrans.ext
  funext x
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro (φ : L.obj ((FundamentalGroupoid.map f).obj x) →ₗ[R]
    K.obj ((FundamentalGroupoid.map f).obj x))
  apply LinearMap.ext
  intro a
  rfl

/-- At every basepoint `x : X`, the monodromy representation of `homSystem L K` coincides with
`Representation.linHom` of the monodromy representations of `L` and `K`. -/
@[simp]
theorem monodromyRepresentation_homSystem
    (L : LocalCoefficientSystem.{u, v, w₁} R X)
    (K : LocalCoefficientSystem.{u, v, w₂} R X) (x : X) :
    monodromyRepresentation (homSystem L K) x =
      Representation.linHom (monodromyRepresentation L x) (monodromyRepresentation K x) := by
  ext g φ a
  change (((homSystem L K).map g.asHom).hom φ) a = K.map g.asHom (φ (L.map (g⁻¹).asHom a))
  rw [homSystem_map_apply, ← Groupoid.inv_eq_inv]
  rfl

/-- The $M$-valued contragredient dual local system $D_M(L) :=
\mathcal{H}\mathrm{om}_R(L, \underline{M})$. -/
@[expose] def dualSystem (L : LocalCoefficientSystem.{u, v, w₁} R X) (M : ModuleCat.{w₂} R) :
    LocalCoefficientSystem.{u, v, max w₁ w₂} R X :=
  homSystem L ((constantFunctor X).obj M)

/-- Elements of `(dualSystem L M).obj x` coerce to functions `L.obj x → M`. -/
instance instFunLikeDualSystemObj (L : LocalCoefficientSystem.{u, v, w₁} R X)
    (M : ModuleCat.{w₂} R) (x : FundamentalGroupoid X) :
    FunLike ((dualSystem L M).obj x) (L.obj x) M :=
  inferInstanceAs (FunLike (L.obj x →ₗ[R] M) (L.obj x) M)

/-- Elements of `(dualSystem L M).obj x` act as $R$-linear maps `L.obj x →ₗ[R] M`. -/
instance instLinearMapClassDualSystemObj (L : LocalCoefficientSystem.{u, v, w₁} R X)
    (M : ModuleCat.{w₂} R) (x : FundamentalGroupoid X) :
    LinearMapClass ((dualSystem L M).obj x) R (L.obj x) M :=
  inferInstanceAs (LinearMapClass (L.obj x →ₗ[R] M) R (L.obj x) M)

/-- Extensionality for elements of the fibre `(dualSystem L M).obj x`. -/
@[ext]
theorem dualSystem_obj_ext {L : LocalCoefficientSystem.{u, v, w₁} R X} {M : ModuleCat.{w₂} R}
    {x : FundamentalGroupoid X} {φ ψ : (dualSystem L M).obj x} (h : ∀ a, φ a = ψ a) :
    φ = ψ :=
  DFunLike.ext φ ψ h

/-- Defining equation for `dualSystem` as `homSystem` into `(constantFunctor X).obj M`. -/
theorem dualSystem_def (L : LocalCoefficientSystem.{u, v, w₁} R X) (M : ModuleCat.{w₂} R) :
    dualSystem L M = homSystem L ((constantFunctor X).obj M) := rfl

/-- The fibre of `dualSystem L M` over `x` is `ModuleCat.of R (L.obj x →ₗ[R] M)`. -/
theorem dualSystem_obj (L : LocalCoefficientSystem.{u, v, w₁} R X) (M : ModuleCat.{w₂} R)
    (x : FundamentalGroupoid X) :
    (dualSystem L M).obj x = ModuleCat.of R (L.obj x →ₗ[R] M) := rfl

/-- Parallel transport of `φ` in `dualSystem L M` along `γ` evaluates on `a` as
`φ (L.map (inv γ) a)`. -/
@[simp, grind =]
theorem dualSystem_map_apply (L : LocalCoefficientSystem.{u, v, w₁} R X) (M : ModuleCat.{w₂} R)
    {x y : FundamentalGroupoid X} (γ : x ⟶ y) (φ : (dualSystem L M).obj x) (a : L.obj y) :
    (((dualSystem L M).map γ).hom φ) a = φ (L.map (inv γ) a) := rfl

/-- Transport in `dualSystem L M` evaluated on a transported element of `L` recovers the original
functional value. -/
theorem dualSystem_map_apply_map (L : LocalCoefficientSystem.{u, v, w₁} R X)
    (M : ModuleCat.{w₂} R) {x y : FundamentalGroupoid X} (γ : x ⟶ y)
    (φ : (dualSystem L M).obj x) (b : L.obj x) :
    (((dualSystem L M).map γ).hom φ) (L.map γ b) = φ b := by simp

/-- Contravariant functoriality of `dualSystem` in the local coefficient system `L`. -/
def dualSystemCoefficientMap {L L' : LocalCoefficientSystem.{u, v, w₁} R X}
    (α : L' ⟶ L) (M : ModuleCat.{w₂} R) :
    dualSystem L M ⟶ dualSystem L' M :=
  homSystemMap α (𝟙 ((constantFunctor X).obj M))

/-- Defining equation for `dualSystemCoefficientMap`. -/
theorem dualSystemCoefficientMap_def {L L' : LocalCoefficientSystem.{u, v, w₁} R X}
    (α : L' ⟶ L) (M : ModuleCat.{w₂} R) :
    dualSystemCoefficientMap α M = homSystemMap α (𝟙 ((constantFunctor X).obj M)) := by rfl

/-- Pointwise evaluation of `dualSystemCoefficientMap α M` at `x`, `φ`, and `a`. -/
@[simp, grind =]
theorem dualSystemCoefficientMap_app_apply {L L' : LocalCoefficientSystem.{u, v, w₁} R X}
    (α : L' ⟶ L) (M : ModuleCat.{w₂} R) (x : FundamentalGroupoid X)
    (φ : (dualSystem L M).obj x) (a : L'.obj x) :
    (((dualSystemCoefficientMap α M).app x).hom φ) a = φ (α.app x a) := by rfl

/-- `dualSystemCoefficientMap` preserves the identity morphism. -/
@[simp]
theorem dualSystemCoefficientMap_id (L : LocalCoefficientSystem.{u, v, w₁} R X)
    (M : ModuleCat.{w₂} R) :
    dualSystemCoefficientMap (𝟙 L) M = 𝟙 (dualSystem L M) := by ext x φ a; simp

/-- `dualSystemCoefficientMap` respects composition contravariantly in the local system. -/
@[reassoc]
theorem dualSystemCoefficientMap_comp {L₁ L₂ L₃ : LocalCoefficientSystem.{u, v, w₁} R X}
    (α₁ : L₂ ⟶ L₁) (α₂ : L₃ ⟶ L₂) (M : ModuleCat.{w₂} R) :
    dualSystemCoefficientMap (α₂ ≫ α₁) M =
      dualSystemCoefficientMap α₁ M ≫ dualSystemCoefficientMap α₂ M := by ext x φ a; simp

/-- Covariant functoriality of `dualSystem` in the target module `M`. -/
def dualSystemValueMap (L : LocalCoefficientSystem.{u, v, w₁} R X)
    {M M' : ModuleCat.{w₂} R} (g : M ⟶ M') :
    dualSystem L M ⟶ dualSystem L M' :=
  homSystemMap (𝟙 L) ((constantFunctor X).map g)

/-- Defining equation for `dualSystemValueMap`. -/
theorem dualSystemValueMap_def (L : LocalCoefficientSystem.{u, v, w₁} R X)
    {M M' : ModuleCat.{w₂} R} (g : M ⟶ M') :
    dualSystemValueMap L g = homSystemMap (𝟙 L) ((constantFunctor X).map g) := by rfl

/-- Pointwise evaluation of `dualSystemValueMap L g` at `x`, `φ`, and `a`. -/
@[simp, grind =]
theorem dualSystemValueMap_app_apply (L : LocalCoefficientSystem.{u, v, w₁} R X)
    {M M' : ModuleCat.{w₂} R} (g : M ⟶ M') (x : FundamentalGroupoid X)
    (φ : (dualSystem L M).obj x) (a : L.obj x) :
    (((dualSystemValueMap L g).app x).hom φ) a = g (φ a) := by rfl

/-- `dualSystemValueMap` preserves the identity morphism. -/
@[simp]
theorem dualSystemValueMap_id (L : LocalCoefficientSystem.{u, v, w₁} R X)
    (M : ModuleCat.{w₂} R) :
    dualSystemValueMap L (𝟙 M) = 𝟙 (dualSystem L M) := by ext x φ a; simp

/-- `dualSystemValueMap` respects composition covariantly in the target module. -/
@[reassoc]
theorem dualSystemValueMap_comp (L : LocalCoefficientSystem.{u, v, w₁} R X)
    {M₁ M₂ M₃ : ModuleCat.{w₂} R} (g₁ : M₁ ⟶ M₂) (g₂ : M₂ ⟶ M₃) :
    dualSystemValueMap L (g₁ ≫ g₂) =
      dualSystemValueMap L g₁ ≫ dualSystemValueMap L g₂ := by
  ext x φ a; simp

/-- Change of local coefficients and change of values commute on `dualSystem`. -/
@[reassoc]
theorem dualSystemCoefficientMap_comp_dualSystemValueMap
    {L L' : LocalCoefficientSystem.{u, v, w₁} R X} (α : L' ⟶ L)
    {M M' : ModuleCat.{w₂} R} (g : M ⟶ M') :
    dualSystemCoefficientMap α M ≫ dualSystemValueMap L' g =
      dualSystemValueMap L g ≫ dualSystemCoefficientMap α M' := by ext x φ a; simp

/-- Pullback along a continuous map commutes canonically with `dualSystem`. -/
def pullbackDualSystemIso {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    (L : LocalCoefficientSystem.{u, v₂, w₁} R Y) (M : ModuleCat.{w₂} R) :
    (pullback f).obj (dualSystem L M) ≅ dualSystem ((pullback f).obj L) M :=
  pullbackHomSystemIso f L ((constantFunctor Y).obj M)

/-- Defining equation for `pullbackDualSystemIso`. -/
theorem pullbackDualSystemIso_def {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    (L : LocalCoefficientSystem.{u, v₂, w₁} R Y) (M : ModuleCat.{w₂} R) :
    pullbackDualSystemIso f L M =
      pullbackHomSystemIso f L ((constantFunctor Y).obj M) := by rfl

/-- Each forward component of `pullbackDualSystemIso f L M` is the identity. -/
@[simp]
theorem pullbackDualSystemIso_hom_app {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    (L : LocalCoefficientSystem.{u, v₂, w₁} R Y) (M : ModuleCat.{w₂} R)
    (x : FundamentalGroupoid X) :
    (pullbackDualSystemIso f L M).hom.app x = 𝟙 _ := by rfl

/-- Each inverse component of `pullbackDualSystemIso f L M` is the identity. -/
@[simp]
theorem pullbackDualSystemIso_inv_app {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    (L : LocalCoefficientSystem.{u, v₂, w₁} R Y) (M : ModuleCat.{w₂} R)
    (x : FundamentalGroupoid X) :
    (pullbackDualSystemIso f L M).inv.app x = 𝟙 _ := by rfl

/-- At every basepoint `x : X`, the monodromy representation of `dualSystem L M` is
`Representation.linHom` into the trivial representation on `M`. -/
@[simp]
theorem monodromyRepresentation_dualSystem
    (L : LocalCoefficientSystem.{u, v, w₁} R X) (M : ModuleCat.{w₂} R) (x : X) :
    monodromyRepresentation (dualSystem L M) x =
      Representation.linHom (monodromyRepresentation L x)
        (Representation.trivial R (FundamentalGroup X x) M) := by
  ext g φ a
  change (((dualSystem L M).map g.asHom).hom φ) a = φ (L.map (g⁻¹).asHom a)
  rw [dualSystem_map_apply, ← Groupoid.inv_eq_inv]
  rfl

/-- The contragredient linear dual local system $L^\vee :=
\mathcal{H}\mathrm{om}_R(L, \underline{R})$. -/
@[expose] def linearDual (L : LocalCoefficientSystem.{u, v, w} R X) :
    LocalCoefficientSystem.{u, v, max u w} R X :=
  dualSystem L (ModuleCat.of R R)

/-- Elements of `(linearDual L).obj x` coerce to functions `L.obj x → R`. -/
instance instFunLikeLinearDualObj (L : LocalCoefficientSystem.{u, v, w} R X)
    (x : FundamentalGroupoid X) :
    FunLike ((linearDual L).obj x) (L.obj x) R :=
  inferInstanceAs (FunLike (L.obj x →ₗ[R] R) (L.obj x) R)

/-- Elements of `(linearDual L).obj x` act as $R$-linear functionals `L.obj x →ₗ[R] R`. -/
instance instLinearMapClassLinearDualObj (L : LocalCoefficientSystem.{u, v, w} R X)
    (x : FundamentalGroupoid X) :
    LinearMapClass ((linearDual L).obj x) R (L.obj x) R :=
  inferInstanceAs (LinearMapClass (L.obj x →ₗ[R] R) R (L.obj x) R)

/-- Extensionality for elements of the fibre `(linearDual L).obj x`. -/
@[ext]
theorem linearDual_obj_ext {L : LocalCoefficientSystem.{u, v, w} R X}
    {x : FundamentalGroupoid X} {φ ψ : (linearDual L).obj x} (h : ∀ a, φ a = ψ a) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- Defining equation for `linearDual` as `dualSystem L (ModuleCat.of R R)`. -/
theorem linearDual_def (L : LocalCoefficientSystem.{u, v, w} R X) :
    linearDual L = dualSystem L (ModuleCat.of R R) := rfl

/-- The fibre of `linearDual L` over `x` is `ModuleCat.of R (L.obj x →ₗ[R] R)`. -/
theorem linearDual_obj (L : LocalCoefficientSystem.{u, v, w} R X) (x : FundamentalGroupoid X) :
    (linearDual L).obj x = ModuleCat.of R (L.obj x →ₗ[R] R) := rfl

/-- Parallel transport of `φ` in `linearDual L` along `γ` evaluates on `a` as
`φ (L.map (inv γ) a)`. -/
@[simp, grind =]
theorem linearDual_map_apply (L : LocalCoefficientSystem.{u, v, w} R X)
    {x y : FundamentalGroupoid X} (γ : x ⟶ y) (φ : (linearDual L).obj x) (a : L.obj y) :
    (((linearDual L).map γ).hom φ) a = φ (L.map (inv γ) a) := rfl

/-- Transport in `linearDual L` evaluated on a transported element recovers the original value. -/
theorem linearDual_map_apply_map (L : LocalCoefficientSystem.{u, v, w} R X)
    {x y : FundamentalGroupoid X} (γ : x ⟶ y) (φ : (linearDual L).obj x) (b : L.obj x) :
    (((linearDual L).map γ).hom φ) (L.map γ b) = φ b := by simp

/-- Contravariant functoriality of `linearDual` with respect to morphisms of local systems. -/
def linearDualMap {L L' : LocalCoefficientSystem.{u, v, w} R X} (α : L' ⟶ L) :
    linearDual L ⟶ linearDual L' :=
  dualSystemCoefficientMap α (ModuleCat.of R R)

/-- Defining equation for `linearDualMap`. -/
theorem linearDualMap_def {L L' : LocalCoefficientSystem.{u, v, w} R X} (α : L' ⟶ L) :
    linearDualMap α = dualSystemCoefficientMap α (ModuleCat.of R R) := by rfl

/-- Pointwise evaluation of `linearDualMap α` at `x`, `φ`, and `a`. -/
@[simp, grind =]
theorem linearDualMap_app_apply {L L' : LocalCoefficientSystem.{u, v, w} R X} (α : L' ⟶ L)
    (x : FundamentalGroupoid X) (φ : (linearDual L).obj x) (a : L'.obj x) :
    (((linearDualMap α).app x).hom φ) a = φ (α.app x a) := by rfl

/-- `linearDualMap` preserves the identity morphism. -/
@[simp]
theorem linearDualMap_id (L : LocalCoefficientSystem.{u, v, w} R X) :
    linearDualMap (𝟙 L) = 𝟙 (linearDual L) :=
  dualSystemCoefficientMap_id L (ModuleCat.of R R)

/-- `linearDualMap` respects composition contravariantly in the local system. -/
@[reassoc]
theorem linearDualMap_comp {L₁ L₂ L₃ : LocalCoefficientSystem.{u, v, w} R X}
    (α₁ : L₂ ⟶ L₁) (α₂ : L₃ ⟶ L₂) :
    linearDualMap (α₂ ≫ α₁) = linearDualMap α₁ ≫ linearDualMap α₂ :=
  dualSystemCoefficientMap_comp α₁ α₂ (ModuleCat.of R R)

/-- Pullback along a continuous map commutes canonically with `linearDual`. -/
def pullbackLinearDualIso {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    (L : LocalCoefficientSystem.{u, v₂, w} R Y) :
    (pullback f).obj (linearDual L) ≅ linearDual ((pullback f).obj L) :=
  pullbackDualSystemIso f L (ModuleCat.of R R)

/-- Defining equation for `pullbackLinearDualIso`. -/
theorem pullbackLinearDualIso_def {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    (L : LocalCoefficientSystem.{u, v₂, w} R Y) :
    pullbackLinearDualIso f L = pullbackDualSystemIso f L (ModuleCat.of R R) := by rfl

/-- Each forward component of `pullbackLinearDualIso f L` is the identity. -/
@[simp]
theorem pullbackLinearDualIso_hom_app {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    (L : LocalCoefficientSystem.{u, v₂, w} R Y) (x : FundamentalGroupoid X) :
    (pullbackLinearDualIso f L).hom.app x = 𝟙 _ := by rfl

/-- Each inverse component of `pullbackLinearDualIso f L` is the identity. -/
@[simp]
theorem pullbackLinearDualIso_inv_app {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    (L : LocalCoefficientSystem.{u, v₂, w} R Y) (x : FundamentalGroupoid X) :
    (pullbackLinearDualIso f L).inv.app x = 𝟙 _ := by rfl

/-- At every basepoint `x : X`, the monodromy representation of `linearDual L` equals the
contragredient dual `(monodromyRepresentation L x).dual`. -/
@[simp]
theorem monodromyRepresentation_linearDual (L : LocalCoefficientSystem.{u, v, w} R X) (x : X) :
    monodromyRepresentation (linearDual L) x = (monodromyRepresentation L x).dual := by
  ext g φ a
  change (((linearDual L).map g.asHom).hom φ) a = φ (L.map (g⁻¹).asHom a)
  rw [linearDual_map_apply, ← Groupoid.inv_eq_inv]
  rfl

end HomSystem

end LocalCoefficientSystem

end TauCeti
