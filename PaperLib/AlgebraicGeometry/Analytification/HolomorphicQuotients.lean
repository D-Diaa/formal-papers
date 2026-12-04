module

public import PaperLib.AlgebraicGeometry.Analytification.SteinSpaces
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Analysis.Matrix.Normed

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import TauCeti.Geometry.Manifold.Instances.GeneralLinearGroup

/-!
# Holomorphic Lie Group Actions and Analytic Hilbert Quotients

This module introduces complex Lie group bridges (`ℂˣ` and `GL (Fin n) ℂ`), holomorphic actions
of complex Lie groups on complex analytic spaces, invariant opens, invariant sections and the
invariant pushforward sheaf `(π_* 𝒪_X)^G`, analytic Hilbert quotients together with their
categorical universal property, and two non-degenerate witnesses (the free product quotient
`ℂˣ ↷ ℂˣ × ℂ → ℂ` and the non-free orbit-closure collapse `ℂˣ ↷ ℂ → Spec(ℂ)^{an}`), all proved
under standard Lean axioms.

## Main declarations
* `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.lieGroup_units_complex`,
  `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.lieGroup_generalLinearGroup_complex`,
  `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.lieGroupInvHom`: canonical complex Lie group
  bridges.
* `PaperLib.AlgebraicGeometry.ComplexAnalyticSpace.HolomorphicGroupAction`,
  `HolomorphicGroupAction.actIso`, `HolomorphicGroupAction.ofManifoldAction`: holomorphic actions
  of complex Lie groups on complex analytic spaces and their manifold constructor.
* `HolomorphicGroupAction.IsInvariantOpen`, `HolomorphicGroupAction.actOnSection`,
  `HolomorphicGroupAction.invariantSubring`, `HolomorphicGroupAction.invariantSubalgebra`,
  `HolomorphicGroupAction.IsInvariantHom`, `HolomorphicGroupAction.invariantPullback`,
  `HolomorphicGroupAction.invariantPushforwardSheaf`,
  `HolomorphicGroupAction.toInvariantPushforward`: invariant sections and the invariant pushforward
  sheaf `(π_* 𝒪_X)^G`.
* `HolomorphicGroupAction.IsAnalyticHilbertQuotient`,
  `HolomorphicGroupAction.IsAnalyticHilbertQuotient.isIso_toInvariantPushforward`,
  `HolomorphicGroupAction.IsAnalyticHilbertQuotient.existsUnique_desc`: analytic Hilbert quotients
  and their universal property for `G`-invariant holomorphic morphisms into Hausdorff targets.
* `unitsProdAction`, `unitsProdProj`, `isAnalyticHilbertQuotient_unitsProdProj`,
  `unitsScalingAction`, `scalingToPoint`, `isAnalyticHilbertQuotient_scalingToPoint`,
  `orbit_closure_collapse_unitsScaling`: free and non-free analytic Hilbert quotient witnesses.
-/

public noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Filter
open AlgebraicGeometry ComplexAnalyticSpace
open scoped Topology ContDiff Manifold

namespace PaperLib.AlgebraicGeometry.ComplexAnalyticSpace

/-! ### 1. Complex Lie Group Bridges and Manifold Morphisms -/

section LieGroupBridges

/-- The complex multiplicative group `ℂˣ` is a complex analytic Lie group modelled on `ℂ`. -/
theorem lieGroup_units_complex : LieGroup 𝓘(ℂ) ⊤ ℂˣ :=
  inferInstance

/-- The complex multiplicative group `ℂˣ` is a `C^1` complex manifold modelled on `ℂ`. -/
theorem isManifold_units_complex : IsManifold 𝓘(ℂ) 1 ℂˣ :=
  inferInstance

section GeneralLinearGroup

open scoped Matrix.Norms.Operator

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- For every `n : ℕ`, the complex general linear group `GL (Fin n) ℂ` is a complex analytic Lie
group modelled on `Matrix (Fin n) (Fin n) ℂ` with the `L∞` operator norm. -/
theorem lieGroup_generalLinearGroup_complex (n : ℕ) :
    LieGroup 𝓘(ℂ, Matrix (Fin n) (Fin n) ℂ) ⊤ (GL (Fin n) ℂ) :=
  inferInstance

/-- For every `n : ℕ`, the complex general linear group `GL (Fin n) ℂ` is a `C^1` complex
manifold modelled on `Matrix (Fin n) (Fin n) ℂ` with the `L∞` operator norm. -/
theorem isManifold_generalLinearGroup_complex (n : ℕ) :
    IsManifold 𝓘(ℂ, Matrix (Fin n) (Fin n) ℂ) 1 (GL (Fin n) ℂ) :=
  inferInstance

end GeneralLinearGroup

/-- Promote a `ℂ`-smooth map between boundaryless finite-dimensional complex manifolds to a
holomorphic morphism between their associated complex analytic spaces. -/
def ofManifoldHom {E M F N : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] [TopologicalSpace N]
    [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) 1 N] (f : M → N)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) :
    ofManifold E M ⟶ ofManifold F N :=
  ⟨ChartedSpace.locallyRingedSpaceMap f hf,
    locallyRingedSpaceMap_comp_holomorphicToSpecComplex f hf⟩

/-- The underlying map of `ofManifoldHom f hf` is `f`. -/
@[simp]
theorem ofManifoldHom_base {E M F N : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] [TopologicalSpace N]
    [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) 1 N] (f : M → N)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) (x : M) :
    (ofManifoldHom f hf).toLRSHom.base x = f x := by
  rfl

/-- Holomorphic inversion `g ↦ g⁻¹` on a finite-dimensional complex Lie group `G` viewed as a
morphism of complex analytic spaces `ofManifold E G ⟶ ofManifold E G`. -/
def lieGroupInvHom (E G : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) 1 G]
    [LieGroup 𝓘(ℂ, E) ω G] : ofManifold E G ⟶ ofManifold E G :=
  ofManifoldHom Inv.inv (contMDiff_inv (I := 𝓘(ℂ, E)) (n := ∞) (G := G))

/-- Underlying map of `ComplexAnalyticSpace.lieGroupInvHom`. -/
@[simp]
theorem lieGroupInvHom_base (E G : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℂ, E) 1 G] [LieGroup 𝓘(ℂ, E) ω G] (g : G) :
    (lieGroupInvHom E G).toLRSHom.base g = g⁻¹ := by
  rfl

/-- Two holomorphic morphisms between complex manifolds are equal if and only if their underlying
maps agree pointwise. -/
theorem ofManifold_hom_ext {E M F N : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] [TopologicalSpace N]
    [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) 1 N]
    {φ₁ φ₂ : ofManifold E M ⟶ ofManifold F N}
    (h : ∀ x : M, φ₁.toLRSHom.base x = φ₂.toLRSHom.base x) :
    φ₁ = φ₂ := by
  apply Hom.ext
  let α₁ : { α : holomorphicLocallyRingedSpace E M ⟶ holomorphicLocallyRingedSpace F N //
      α ≫ holomorphicToSpecComplex F N = holomorphicToSpecComplex E M } :=
    ⟨φ₁.toLRSHom, φ₁.over_spec⟩
  let α₂ : { α : holomorphicLocallyRingedSpace E M ⟶ holomorphicLocallyRingedSpace F N //
      α ≫ holomorphicToSpecComplex F N = holomorphicToSpecComplex E M } :=
    ⟨φ₂.toLRSHom, φ₂.over_spec⟩
  have hα : α₁ = α₂ := holomorphicLocallyRingedSpaceHomEquiv.injective <| Subtype.ext <| by
    funext x
    rw [holomorphicLocallyRingedSpaceHomEquiv_apply_coe,
      holomorphicLocallyRingedSpaceHomEquiv_apply_coe]
    exact h x
  exact congrArg Subtype.val hα

end LieGroupBridges

/-! ### 2. Holomorphic Lie Group Actions -/

section HolomorphicGroupActionSection

/-- A **holomorphic action** of a finite-dimensional complex Lie group `G` (modelled on `E`) on a
complex analytic space `X` consists of a continuous left group action `G ↷ X` whose translations
`x ↦ g • x` lift to holomorphic automorphisms of `X` respecting multiplication and whose orbit
maps `g ↦ g • x` lift to holomorphic morphisms `G^{an} ⟶ X`. -/
structure HolomorphicGroupAction (E G : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℂ, E) 1 G] [LieGroup 𝓘(ℂ, E) ⊤ G] (X : ComplexAnalyticSpace) where
  /-- The underlying set-theoretic left action of `G` on `X`. -/
  toMulAction : MulAction G X
  /-- Continuity of the action map `G × X → X`. -/
  continuous_smul : @ContinuousSMul G X toMulAction.toSMul _ _
  /-- The holomorphic translation automorphism `x ↦ g • x` for each `g : G`. -/
  actHom : G → (X ⟶ X)
  /-- The base map of `actHom g` is left translation by `g`. -/
  actHom_base : ∀ (g : G) (x : X), (actHom g).toLRSHom.base x = toMulAction.smul g x
  /-- The identity element acts as the identity morphism on `X`. -/
  actHom_one : actHom 1 = 𝟙 X
  /-- Multiplication in `G` corresponds to composition of holomorphic translations. -/
  actHom_mul : ∀ (g₁ g₂ : G), actHom (g₁ * g₂) = actHom g₂ ≫ actHom g₁
  /-- The holomorphic orbit morphism `g ↦ g • x` for each `x : X`. -/
  orbitHom : X → (ofManifold E G ⟶ X)
  /-- The base map of `orbitHom x` is `g ↦ g • x`. -/
  orbitHom_base : ∀ (x : X) (g : G), (orbitHom x).toLRSHom.base g = toMulAction.smul g x

namespace HolomorphicGroupAction

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) 1 G]
  [LieGroup 𝓘(ℂ, E) ⊤ G] {X : ComplexAnalyticSpace}

/-- The underlying point action `g • x` of a holomorphic group action `A`. -/
@[expose]
def smul (A : HolomorphicGroupAction E G X) (g : G) (x : X) : X :=
  A.toMulAction.smul g x

/-- Left action by `1 : G` fixes every point of `X`. -/
@[simp]
theorem smul_one (A : HolomorphicGroupAction E G X) (x : X) :
    A.smul 1 x = x :=
  A.toMulAction.one_smul x

/-- Associativity of the underlying point action. -/
@[simp]
theorem smul_mul (A : HolomorphicGroupAction E G X) (g₁ g₂ : G) (x : X) :
    A.smul (g₁ * g₂) x = A.smul g₁ (A.smul g₂ x) :=
  A.toMulAction.mul_smul g₁ g₂ x

/-- Acting by `g⁻¹` cancels acting by `g`. -/
@[simp]
theorem inv_smul_smul (A : HolomorphicGroupAction E G X) (g : G) (x : X) :
    A.smul g⁻¹ (A.smul g x) = x := by
  rw [← A.smul_mul, inv_mul_cancel, A.smul_one]

/-- Acting by `g` cancels acting by `g⁻¹`. -/
@[simp]
theorem smul_inv_smul (A : HolomorphicGroupAction E G X) (g : G) (x : X) :
    A.smul g (A.smul g⁻¹ x) = x := by
  rw [← A.smul_mul, mul_inv_cancel, A.smul_one]

/-- Left translation `x ↦ A.smul g x` is continuous for every `g : G`. -/
theorem continuous_smul_left (A : HolomorphicGroupAction E G X) (g : G) :
    Continuous (fun x : X ↦ A.smul g x) := by
  let _ : SMul G X := A.toMulAction.toSMul
  let _ : ContinuousSMul G X := A.continuous_smul
  exact continuous_const_smul g

/-- Left translation by `g : G` as an automorphism `X ≅ X` in `ComplexAnalyticSpace`. -/
def actIso (A : HolomorphicGroupAction E G X) (g : G) : X ≅ X where
  hom := A.actHom g
  inv := A.actHom g⁻¹
  hom_inv_id := by rw [← A.actHom_mul, inv_mul_cancel, A.actHom_one]
  inv_hom_id := by rw [← A.actHom_mul, mul_inv_cancel, A.actHom_one]

/-- The forward morphism of `A.actIso g` is `A.actHom g`. -/
@[simp]
theorem actIso_hom (A : HolomorphicGroupAction E G X) (g : G) :
    (A.actIso g).hom = A.actHom g := by
  rfl

/-- The inverse morphism of `A.actIso g` is `A.actHom g⁻¹`. -/
@[simp]
theorem actIso_inv (A : HolomorphicGroupAction E G X) (g : G) :
    (A.actIso g).inv = A.actHom g⁻¹ := by
  rfl

private lemma evalAt_congr_pt (X : ComplexAnalyticSpace) (U : Opens X.carrier)
    {x y : X} (hxy : x = y) (hx : x ∈ U) (hy : y ∈ U) (s : X.presheaf.obj (op U)) :
    X.evalAt U x hx s = X.evalAt U y hy s := by
  subst hxy
  rfl

/-- Evaluating the pullback of a section along `A.actHom g` at `x` agrees with evaluating the
original section at `A.smul g x`. -/
theorem actHom_evalAt (A : HolomorphicGroupAction E G X) (g : G) (U : Opens X.carrier)
    (x : X) (hx : (A.actHom g).toLRSHom.base x ∈ U) (f : X.presheaf.obj (op U)) :
    X.evalAt ((Opens.map (A.actHom g).toLRSHom.base).obj U) x hx
        ((A.actHom g).toLRSHom.c.app (op U) f) =
      X.evalAt U (A.smul g x)
        ((show (A.actHom g).toLRSHom.base x = A.smul g x from A.actHom_base g x) ▸ hx) f :=
  (evalAt_c_app (A.actHom g) U x hx f).trans
    (evalAt_congr_pt X U (A.actHom_base g x) hx _ f)

/-- Canonical holomorphic group action on a complex manifold `ofManifold F M` induced by a
`ℂ`-smooth action `G × M → M`. -/
def ofManifoldAction {F M : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℂ, F) 1 M]
    (hAct : MulAction G M)
    (hDiff : ContMDiff (𝓘(ℂ, E).prod 𝓘(ℂ, F)) 𝓘(ℂ, F) ∞
      (fun p : G × M ↦ hAct.smul p.1 p.2)) :
    HolomorphicGroupAction E G (ofManifold F M) where
  toMulAction := hAct
  continuous_smul := @ContinuousSMul.mk G M hAct.toSMul _ _ hDiff.continuous
  actHom g := ofManifoldHom (fun x : M ↦ hAct.smul g x)
    (hDiff.comp (contMDiff_const.prodMk contMDiff_id))
  actHom_base _ _ := rfl
  actHom_one := ofManifold_hom_ext fun x ↦ hAct.one_smul x
  actHom_mul g₁ g₂ := ofManifold_hom_ext fun x ↦ hAct.mul_smul g₁ g₂ x
  orbitHom x := ofManifoldHom (fun g : G ↦ hAct.smul g x)
    (hDiff.comp (contMDiff_id.prodMk contMDiff_const))
  orbitHom_base _ _ := rfl

/-- The point action of `ofManifoldAction` is the supplied `MulAction`. -/
@[simp]
theorem ofManifoldAction_smul {F M : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℂ, F) 1 M]
    (hAct : MulAction G M)
    (hDiff : ContMDiff (𝓘(ℂ, E).prod 𝓘(ℂ, F)) 𝓘(ℂ, F) ∞
      (fun p : G × M ↦ hAct.smul p.1 p.2))
    (g : G) (x : M) :
    (ofManifoldAction (E := E) hAct hDiff).smul g x = hAct.smul g x := by
  rfl

/-! ### 3. Invariant Opens, Invariant Sections, and Invariant Pushforward Sheaf -/

section InvariantSheaf

/-- An open subset `U ⊆ X` is **`G`-invariant** if `g • x ∈ U` for all `g : G` and `x ∈ U`. -/
def IsInvariantOpen (A : HolomorphicGroupAction E G X) (U : Opens X.carrier) : Prop :=
  ∀ (g : G) (x : X), x ∈ U → A.smul g x ∈ U

/-- Definitional unfolding of `HolomorphicGroupAction.IsInvariantOpen`. -/
theorem isInvariantOpen_def (A : HolomorphicGroupAction E G X) (U : Opens X.carrier) :
    A.IsInvariantOpen U ↔ ∀ (g : G) (x : X), x ∈ U → A.smul g x ∈ U :=
  Iff.rfl

/-- Characterization of `HolomorphicGroupAction.IsInvariantOpen`. -/
@[grind =]
theorem isInvariantOpen_iff (A : HolomorphicGroupAction E G X) (U : Opens X.carrier) :
    A.IsInvariantOpen U ↔ ∀ (g : G) (x : X), x ∈ U → A.smul g x ∈ U :=
  Iff.rfl

/-- The whole space `⊤` is `G`-invariant. -/
theorem isInvariantOpen_top (A : HolomorphicGroupAction E G X) :
    A.IsInvariantOpen ⊤ :=
  fun _ _ _ ↦ Opens.mem_top _

/-- The empty open `⊥` is `G`-invariant. -/
theorem isInvariantOpen_bot (A : HolomorphicGroupAction E G X) :
    A.IsInvariantOpen ⊥ :=
  fun _ _ hx ↦ hx.elim

/-- The intersection of two `G`-invariant opens is `G`-invariant. -/
theorem isInvariantOpen_inf (A : HolomorphicGroupAction E G X) {U V : Opens X.carrier}
    (hU : A.IsInvariantOpen U) (hV : A.IsInvariantOpen V) :
    A.IsInvariantOpen (U ⊓ V) :=
  fun g x ⟨hxU, hxV⟩ ↦ ⟨hU g x hxU, hV g x hxV⟩

/-- The union of any family of `G`-invariant opens is `G`-invariant. -/
theorem isInvariantOpen_iSup (A : HolomorphicGroupAction E G X) {ι : Type*}
    (U : ι → Opens X.carrier) (hU : ∀ i, A.IsInvariantOpen (U i)) :
    A.IsInvariantOpen (iSup U) := by
  intro g x hx
  rw [Opens.mem_iSup] at hx ⊢
  obtain ⟨i, hxi⟩ := hx
  exact ⟨i, hU i g x hxi⟩

/-- For a `G`-invariant open `U`, pulling back `U` along `A.actHom g` recovers `U`. -/
theorem map_actHom_eq (A : HolomorphicGroupAction E G X) {U : Opens X.carrier}
    (hU : A.IsInvariantOpen U) (g : G) :
    (Opens.map (A.actHom g).toLRSHom.base).obj U = U := by
  ext x
  change (A.actHom g).toLRSHom.base x ∈ U ↔ x ∈ U
  rw [A.actHom_base]
  exact ⟨fun h ↦ by simpa [A.inv_smul_smul] using hU g⁻¹ (A.smul g x) h, hU g x⟩

/-- The ring endomorphism of `𝒪_X(U)` induced by pullback along `A.actHom g` on a `G`-invariant
open `U ⊆ X`. -/
def actOnSection (A : HolomorphicGroupAction E G X) {U : Opens X.carrier}
    (hU : A.IsInvariantOpen U) (g : G) :
    X.presheaf.obj (op U) →+* X.presheaf.obj (op U) :=
  ((A.actHom g).toLRSHom.c.app (op U) ≫
    X.presheaf.map (homOfLE (A.map_actHom_eq hU g).ge).op).hom

/-- Evaluation of `A.actOnSection hU g f` at `x ∈ U` agrees with evaluating `f` at `A.smul g x`. -/
theorem actOnSection_evalAt (A : HolomorphicGroupAction E G X) {U : Opens X.carrier}
    (hU : A.IsInvariantOpen U) (g : G) (x : X) (hx : x ∈ U) (f : X.presheaf.obj (op U)) :
    X.evalAt U x hx (A.actOnSection hU g f) =
      X.evalAt U (A.smul g x) ((A.isInvariantOpen_def U).mp hU g x hx) f := by
  dsimp only [actOnSection]
  change X.evalAt U x hx (X.presheaf.map (homOfLE (A.map_actHom_eq hU g).ge).op
    ((A.actHom g).toLRSHom.c.app (op U) f)) = _
  rw [evalAt_res X (homOfLE (A.map_actHom_eq hU g).ge) x hx]
  exact A.actHom_evalAt g U x _ f

/-- Naturality of `actOnSection` with respect to restriction between `G`-invariant opens. -/
theorem actOnSection_res (A : HolomorphicGroupAction E G X) {U V : Opens X.carrier}
    (hU : A.IsInvariantOpen U) (hV : A.IsInvariantOpen V) (i : V ⟶ U) (g : G)
    (f : X.presheaf.obj (op U)) :
    A.actOnSection hV g (X.presheaf.map i.op f) =
      X.presheaf.map i.op (A.actOnSection hU g f) := by
  let eU : U ⟶ (Opens.map (A.actHom g).toLRSHom.base).obj U :=
    homOfLE (A.map_actHom_eq hU g).ge
  let eV : V ⟶ (Opens.map (A.actHom g).toLRSHom.base).obj V :=
    homOfLE (A.map_actHom_eq hV g).ge
  have hnat := congrArg (fun φ : X.presheaf.obj (op U) ⟶ _ ↦ φ f)
    ((A.actHom g).toLRSHom.c.naturality i.op)
  dsimp only [actOnSection]
  change X.presheaf.map eV.op ((A.actHom g).toLRSHom.c.app (op V) (X.presheaf.map i.op f)) =
    X.presheaf.map i.op (X.presheaf.map eU.op ((A.actHom g).toLRSHom.c.app (op U) f))
  have h1 : (A.actHom g).toLRSHom.c.app (op V) (X.presheaf.map i.op f) =
      X.presheaf.map ((Opens.map (A.actHom g).toLRSHom.base).map i).op
        ((A.actHom g).toLRSHom.c.app (op U) f) := hnat
  rw [h1]
  have hcomp1 : X.presheaf.map eV.op
      (X.presheaf.map ((Opens.map (A.actHom g).toLRSHom.base).map i).op
        ((A.actHom g).toLRSHom.c.app (op U) f)) =
      X.presheaf.map (eV ≫ (Opens.map (A.actHom g).toLRSHom.base).map i).op
        ((A.actHom g).toLRSHom.c.app (op U) f) := by
    rw [op_comp, CategoryTheory.Functor.map_comp]; rfl
  have hcomp2 : X.presheaf.map i.op
      (X.presheaf.map eU.op ((A.actHom g).toLRSHom.c.app (op U) f)) =
      X.presheaf.map (i ≫ eU).op ((A.actHom g).toLRSHom.c.app (op U) f) := by
    rw [op_comp, CategoryTheory.Functor.map_comp]; rfl
  rw [hcomp1, hcomp2]
  have heq : eV ≫ (Opens.map (A.actHom g).toLRSHom.base).map i = i ≫ eU :=
    Subsingleton.elim _ _
  rw [heq]

/-- Acting on a section by `1 : G` is the identity. -/
theorem actOnSection_one (A : HolomorphicGroupAction E G X) {U : Opens X.carrier}
    (hU : A.IsInvariantOpen U) (f : X.presheaf.obj (op U)) :
    A.actOnSection hU 1 f = f := by
  have hone : (A.actHom 1).toLRSHom = 𝟙 X.toLocallyRingedSpace := by
    rw [A.actHom_one, id_toLRSHom]
  let h := A.map_actHom_eq hU 1
  have hsub : ∀ (α : X.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace)
      (hα : α = 𝟙 X.toLocallyRingedSpace)
      (hle : U ≤ (Opens.map α.base).obj U),
      X.presheaf.map (homOfLE hle).op (α.c.app (op U) f) = f := by
    rintro α rfl hle
    have hid : homOfLE (le_refl U) = 𝟙 U := Subsingleton.elim _ _
    change X.presheaf.map (homOfLE (le_refl U)).op f = f
    rw [hid, op_id, CategoryTheory.Functor.map_id]
    rfl
  exact hsub (A.actHom 1).toLRSHom hone h.ge

/-- Acting on a section by `g₁ * g₂` acts first by `g₁` and then by `g₂`. -/
theorem actOnSection_mul (A : HolomorphicGroupAction E G X) {U : Opens X.carrier}
    (hU : A.IsInvariantOpen U) (g₁ g₂ : G) (f : X.presheaf.obj (op U)) :
    A.actOnSection hU (g₁ * g₂) f = A.actOnSection hU g₂ (A.actOnSection hU g₁ f) := by
  have hmul : (A.actHom (g₁ * g₂)).toLRSHom =
      (A.actHom g₂).toLRSHom ≫ (A.actHom g₁).toLRSHom := by
    rw [A.actHom_mul, comp_toLRSHom]
  have hgen : ∀ (α : X.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace)
      (hα : α = (A.actHom g₂).toLRSHom ≫ (A.actHom g₁).toLRSHom)
      (hle : U ≤ (Opens.map α.base).obj U),
      X.presheaf.map (homOfLE hle).op (α.c.app (op U) f) =
        A.actOnSection hU g₂ (A.actOnSection hU g₁ f) := by
    rintro α rfl hle
    let U₁ := (Opens.map (A.actHom g₁).toLRSHom.base).obj U
    let e₁ : U ⟶ U₁ := homOfLE (A.map_actHom_eq hU g₁).ge
    let e₂ : U ⟶ (Opens.map (A.actHom g₂).toLRSHom.base).obj U :=
      homOfLE (A.map_actHom_eq hU g₂).ge
    have hcomp := congrArg (fun φ : X.presheaf.obj (op U) ⟶ _ ↦ φ f)
      (LocallyRingedSpace.comp_c_app (A.actHom g₂).toLRSHom (A.actHom g₁).toLRSHom (op U))
    have hnat := congrArg (fun φ : X.presheaf.obj (op U₁) ⟶ _ ↦
        φ ((A.actHom g₁).toLRSHom.c.app (op U) f))
      ((A.actHom g₂).toLRSHom.c.naturality e₁.op)
    dsimp only [actOnSection]
    change X.presheaf.map (homOfLE hle).op
      (((A.actHom g₂).toLRSHom ≫ (A.actHom g₁).toLRSHom).c.app (op U) f) =
      X.presheaf.map e₂.op ((A.actHom g₂).toLRSHom.c.app (op U)
        (X.presheaf.map e₁.op ((A.actHom g₁).toLRSHom.c.app (op U) f)))
    rw [hcomp]
    change X.presheaf.map (homOfLE hle).op
      ((A.actHom g₂).toLRSHom.c.app (op U₁)
        ((A.actHom g₁).toLRSHom.c.app (op U) f)) = _
    have h2 : (A.actHom g₂).toLRSHom.c.app (op U)
        (X.presheaf.map e₁.op ((A.actHom g₁).toLRSHom.c.app (op U) f)) =
        X.presheaf.map ((Opens.map (A.actHom g₂).toLRSHom.base).map e₁).op
          ((A.actHom g₂).toLRSHom.c.app (op U₁)
            ((A.actHom g₁).toLRSHom.c.app (op U) f)) := hnat
    rw [h2]
    have hmerge : X.presheaf.map e₂.op
        (X.presheaf.map ((Opens.map (A.actHom g₂).toLRSHom.base).map e₁).op
          ((A.actHom g₂).toLRSHom.c.app (op U₁)
            ((A.actHom g₁).toLRSHom.c.app (op U) f))) =
        X.presheaf.map (e₂ ≫ (Opens.map (A.actHom g₂).toLRSHom.base).map e₁).op
          ((A.actHom g₂).toLRSHom.c.app (op U₁)
            ((A.actHom g₁).toLRSHom.c.app (op U) f)) := by
      rw [op_comp, CategoryTheory.Functor.map_comp]; rfl
    rw [hmerge]
    have heq : homOfLE hle = e₂ ≫ (Opens.map (A.actHom g₂).toLRSHom.base).map e₁ :=
      Subsingleton.elim _ _
    rw [heq]
    rfl
  exact hgen (A.actHom (g₁ * g₂)).toLRSHom hmul (A.map_actHom_eq hU (g₁ * g₂)).ge

/-- Constant complex sections on a `G`-invariant open are fixed by `actOnSection`. -/
theorem actOnSection_sectionComplexHom (A : HolomorphicGroupAction E G X) {U : Opens X.carrier}
    (hU : A.IsInvariantOpen U) (g : G) (c : ℂ) :
    A.actOnSection hU g (X.sectionComplexHom U c) = X.sectionComplexHom U c := by
  dsimp only [actOnSection]
  change X.presheaf.map (homOfLE (A.map_actHom_eq hU g).ge).op
    ((X.sectionComplexHom U ≫ (A.actHom g).toLRSHom.c.app (op U)) c) =
    X.sectionComplexHom U c
  have hnat := congrArg (fun φ : CommRingCat.of ℂ ⟶ _ ↦ φ c)
    (sectionComplexHom_naturality (A.actHom g) U)
  rw [hnat]
  have hres_eq : ∀ (V : Opens X.carrier) (hVU : V = U) (hle : U ≤ V),
      X.presheaf.map (homOfLE hle).op (X.sectionComplexHom V c) = X.sectionComplexHom U c := by
    rintro V rfl hle
    have hid : homOfLE hle = 𝟙 V := Subsingleton.elim _ _
    rw [hid, op_id, CategoryTheory.Functor.map_id]
    rfl
  exact hres_eq _ (A.map_actHom_eq hU g) (A.map_actHom_eq hU g).ge

/-- The subring of `G`-invariant holomorphic sections `𝒪_X(U)^G` on a `G`-invariant open `U`. -/
def invariantSubring (A : HolomorphicGroupAction E G X) {U : Opens X.carrier}
    (hU : A.IsInvariantOpen U) : Subring (X.presheaf.obj (op U)) where
  carrier := { f | ∀ g : G, A.actOnSection hU g f = f }
  mul_mem' {a b} ha hb g := by rw [map_mul, ha g, hb g]
  one_mem' g := map_one _
  add_mem' {a b} ha hb g := by rw [map_add, ha g, hb g]
  zero_mem' g := map_zero _
  neg_mem' {a} ha g := by rw [map_neg, ha g]

/-- Membership characterization for `HolomorphicGroupAction.invariantSubring`. -/
@[grind =]
theorem mem_invariantSubring_iff (A : HolomorphicGroupAction E G X) {U : Opens X.carrier}
    (hU : A.IsInvariantOpen U) (f : X.presheaf.obj (op U)) :
    f ∈ A.invariantSubring hU ↔ ∀ g : G, A.actOnSection hU g f = f := by
  rfl

/-- The `ℂ`-subalgebra of `G`-invariant holomorphic sections `𝒪_X(U)^G` on a `G`-invariant open
`U`, with respect to the canonical `ℂ`-algebra structure `X.sectionComplexHom U`. -/
def invariantSubalgebra (A : HolomorphicGroupAction E G X) {U : Opens X.carrier}
    (hU : A.IsInvariantOpen U) :
    @Subalgebra ℂ (X.presheaf.obj (op U)) _ _ (X.sectionComplexHom U).hom.toAlgebra :=
  let _ : Algebra ℂ (X.presheaf.obj (op U)) := (X.sectionComplexHom U).hom.toAlgebra
  { carrier := A.invariantSubring hU
    mul_mem' := fun ha hb ↦ (A.invariantSubring hU).mul_mem ha hb
    add_mem' := fun ha hb ↦ (A.invariantSubring hU).add_mem ha hb
    algebraMap_mem' := fun c g ↦ A.actOnSection_sectionComplexHom hU g c }

/-- Membership characterization for `HolomorphicGroupAction.invariantSubalgebra`. -/
@[grind =]
theorem mem_invariantSubalgebra_iff (A : HolomorphicGroupAction E G X) {U : Opens X.carrier}
    (hU : A.IsInvariantOpen U) (f : X.presheaf.obj (op U)) :
    f ∈ A.invariantSubalgebra hU ↔ ∀ g : G, A.actOnSection hU g f = f := by
  rfl

/-- A holomorphic morphism `π : X ⟶ Y` is **`G`-invariant** if `actHom g ≫ π = π` for all
`g : G`. -/
def IsInvariantHom (A : HolomorphicGroupAction E G X) {Y : ComplexAnalyticSpace}
    (π : X ⟶ Y) : Prop :=
  ∀ g : G, A.actHom g ≫ π = π

/-- Definitional unfolding of `HolomorphicGroupAction.IsInvariantHom`. -/
theorem isInvariantHom_def (A : HolomorphicGroupAction E G X) {Y : ComplexAnalyticSpace}
    (π : X ⟶ Y) :
    A.IsInvariantHom π ↔ ∀ g : G, A.actHom g ≫ π = π :=
  Iff.rfl

/-- Characterization of `HolomorphicGroupAction.IsInvariantHom`. -/
@[grind =]
theorem isInvariantHom_iff (A : HolomorphicGroupAction E G X) {Y : ComplexAnalyticSpace}
    (π : X ⟶ Y) :
    A.IsInvariantHom π ↔ ∀ g : G, A.actHom g ≫ π = π :=
  Iff.rfl

/-- A `G`-invariant holomorphic morphism is constant along every `G`-orbit on underlying points. -/
theorem isInvariantHom_base (A : HolomorphicGroupAction E G X) {Y : ComplexAnalyticSpace}
    (π : X ⟶ Y) (hπ : A.IsInvariantHom π) (g : G) (x : X) :
    π.toLRSHom.base (A.smul g x) = π.toLRSHom.base x := by
  have h := congrArg (fun φ : X ⟶ Y ↦ φ.toLRSHom.base x) ((A.isInvariantHom_def π).mp hπ g)
  have hb : (A.actHom g).toLRSHom.base x = A.smul g x := A.actHom_base g x
  rw [comp_base, hb] at h
  exact h

/-- Post-composing a `G`-invariant morphism with any holomorphic morphism preserves invariance. -/
theorem isInvariantHom_comp (A : HolomorphicGroupAction E G X) {Y Z : ComplexAnalyticSpace}
    (π : X ⟶ Y) (hπ : A.IsInvariantHom π) (f : Y ⟶ Z) :
    A.IsInvariantHom (π ≫ f) :=
  fun g ↦ by rw [← Category.assoc, (A.isInvariantHom_def π).mp hπ g]

/-- The preimage of any open subset `V ⊆ Y` under a `G`-invariant morphism `π : X ⟶ Y` is a
`G`-invariant open subset of `X`. -/
theorem isInvariantOpen_preimage (A : HolomorphicGroupAction E G X) {Y : ComplexAnalyticSpace}
    (π : X ⟶ Y) (hπ : A.IsInvariantHom π) (V : Opens Y.carrier) :
    A.IsInvariantOpen ((Opens.map π.toLRSHom.base).obj V) := by
  intro g x hx
  change π.toLRSHom.base (A.smul g x) ∈ V
  rw [A.isInvariantHom_base π hπ g x]
  exact hx

/-- Pullback of sections along a `G`-invariant holomorphic morphism `π : X ⟶ Y` lands in the
subring of `G`-invariant sections `𝒪_X(π⁻¹ V)^G`. -/
def invariantPullback (A : HolomorphicGroupAction E G X) {Y : ComplexAnalyticSpace}
    (π : X ⟶ Y) (hπ : A.IsInvariantHom π) (V : Opens Y.carrier) :
    Y.presheaf.obj (op V) →+*
      A.invariantSubring (A.isInvariantOpen_preimage π hπ V) :=
  (π.toLRSHom.c.app (op V)).hom.codRestrict
    (A.invariantSubring (A.isInvariantOpen_preimage π hπ V)) fun s g ↦ by
      have hLRS : (A.actHom g).toLRSHom ≫ π.toLRSHom = π.toLRSHom := by
        rw [← comp_toLRSHom, (A.isInvariantHom_def π).mp hπ g]
      have hgen : ∀ (α : X.toLocallyRingedSpace ⟶ Y.toLocallyRingedSpace)
          (hα : α = (A.actHom g).toLRSHom ≫ π.toLRSHom)
          (hle : (Opens.map α.base).obj V ≤
            (Opens.map (A.actHom g).toLRSHom.base).obj ((Opens.map π.toLRSHom.base).obj V)),
          X.presheaf.map (homOfLE hle).op
            ((A.actHom g).toLRSHom.c.app (op ((Opens.map π.toLRSHom.base).obj V))
              (π.toLRSHom.c.app (op V) s)) = α.c.app (op V) s := by
        rintro α rfl hle
        have hcomp := congrArg (fun φ : Y.presheaf.obj (op V) ⟶ _ ↦ φ s)
          (LocallyRingedSpace.comp_c_app (A.actHom g).toLRSHom π.toLRSHom (op V))
        have hmap : X.presheaf.map (homOfLE hle).op =
            𝟙 (X.presheaf.obj (op ((Opens.map (A.actHom g).toLRSHom.base).obj
              ((Opens.map π.toLRSHom.base).obj V)))) :=
          X.presheaf.map_id _
        rw [hmap]
        exact hcomp.symm
      exact hgen π.toLRSHom hLRS.symm (A.map_actHom_eq (A.isInvariantOpen_preimage π hπ V) g).ge

/-- Underlying section of `A.invariantPullback π hπ V s`. -/
@[simp]
theorem invariantPullback_coe (A : HolomorphicGroupAction E G X) {Y : ComplexAnalyticSpace}
    (π : X ⟶ Y) (hπ : A.IsInvariantHom π) (V : Opens Y.carrier)
    (s : Y.presheaf.obj (op V)) :
    ((A.invariantPullback π hπ V s : A.invariantSubring (A.isInvariantOpen_preimage π hπ V)) :
      X.presheaf.obj (op ((Opens.map π.toLRSHom.base).obj V))) =
      π.toLRSHom.c.app (op V) s := by
  rfl

/-- The presheaf of `G`-invariant sections `V ↦ 𝒪_X(π⁻¹ V)^G` on `Y`. -/
@[expose]
def invariantPushforwardPresheaf (A : HolomorphicGroupAction E G X) {Y : ComplexAnalyticSpace}
    (π : X ⟶ Y) (hπ : A.IsInvariantHom π) :
    TopCat.Presheaf CommRingCat.{0} Y.carrier where
  obj V := CommRingCat.of (A.invariantSubring (A.isInvariantOpen_preimage π hπ (unop V)))
  map {U V} i := CommRingCat.ofHom
    { toFun := fun s ↦
        ⟨X.presheaf.map ((Opens.map π.toLRSHom.base).map i.unop).op s.1,
          (A.mem_invariantSubring_iff _ _).mpr fun g ↦ by
            rw [A.actOnSection_res (A.isInvariantOpen_preimage π hπ (unop U))
              (A.isInvariantOpen_preimage π hπ (unop V))
              ((Opens.map π.toLRSHom.base).map i.unop) g s.1,
              (A.mem_invariantSubring_iff _ _).mp s.2 g]⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  map_id U := by
    apply CommRingCat.hom_ext; ext s : 1; apply Subtype.ext
    change X.presheaf.map ((Opens.map π.toLRSHom.base).map (𝟙 (unop U))).op s.1 = s.1
    rw [CategoryTheory.Functor.map_id, op_id, CategoryTheory.Functor.map_id]; rfl
  map_comp {U V W} f g := by
    apply CommRingCat.hom_ext; ext s : 1; apply Subtype.ext
    change X.presheaf.map ((Opens.map π.toLRSHom.base).map (g.unop ≫ f.unop)).op s.1 =
      X.presheaf.map ((Opens.map π.toLRSHom.base).map g.unop).op
        (X.presheaf.map ((Opens.map π.toLRSHom.base).map f.unop).op s.1)
    rw [CategoryTheory.Functor.map_comp, op_comp, CategoryTheory.Functor.map_comp]; rfl

/-- The invariant pushforward presheaf `(π_* 𝒪_X)^G` satisfies the sheaf condition on `Y`. -/
theorem isSheaf_invariantPushforwardPresheaf (A : HolomorphicGroupAction E G X)
    {Y : ComplexAnalyticSpace} (π : X ⟶ Y) (hπ : A.IsInvariantHom π) :
    (A.invariantPushforwardPresheaf π hπ).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι V sf hcompat
  let F : TopCat.Sheaf CommRingCat.{0} Y.carrier :=
    (TopCat.Sheaf.pushforward CommRingCat.{0} π.toLRSHom.base).obj
      X.toLocallyRingedSpace.toSheafedSpace.sheaf
  have hFcompat : TopCat.Presheaf.IsCompatible F.obj V (fun i ↦ (sf i).1) := fun i j ↦
    congrArg Subtype.val (hcompat i j)
  obtain ⟨s, hs_glue, hs_uniq⟩ :=
    (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing F.obj).mp F.property V
      (fun i ↦ (sf i).1) hFcompat
  have hs_inv : ∀ g : G,
      A.actOnSection (A.isInvariantOpen_preimage π hπ (iSup V)) g s = s := fun g ↦ by
    refine hs_uniq (A.actOnSection (A.isInvariantOpen_preimage π hπ (iSup V)) g s) fun i ↦ ?_
    change X.presheaf.map ((Opens.map π.toLRSHom.base).map (Opens.leSupr V i)).op
      (A.actOnSection (A.isInvariantOpen_preimage π hπ (iSup V)) g s) = (sf i).1
    rw [← A.actOnSection_res (A.isInvariantOpen_preimage π hπ (iSup V))
      (A.isInvariantOpen_preimage π hπ (V i))
      ((Opens.map π.toLRSHom.base).map (Opens.leSupr V i)) g s]
    have hsi : X.presheaf.map ((Opens.map π.toLRSHom.base).map (Opens.leSupr V i)).op s =
        (sf i).1 := hs_glue i
    rw [hsi, (A.mem_invariantSubring_iff _ _).mp (sf i).2 g]
  refine ⟨⟨s, (A.mem_invariantSubring_iff _ _).mpr hs_inv⟩,
    fun i ↦ Subtype.ext (hs_glue i), fun t ht ↦ ?_⟩
  exact Subtype.ext (hs_uniq t.1 fun i ↦ congrArg Subtype.val (ht i))

/-- The **invariant pushforward sheaf** `(π_* 𝒪_X)^G` on `Y` for a `G`-invariant holomorphic
morphism `π : X ⟶ Y`. -/
@[expose]
def invariantPushforwardSheaf (A : HolomorphicGroupAction E G X) {Y : ComplexAnalyticSpace}
    (π : X ⟶ Y) (hπ : A.IsInvariantHom π) :
    TopCat.Sheaf CommRingCat.{0} Y.carrier :=
  ⟨A.invariantPushforwardPresheaf π hπ, A.isSheaf_invariantPushforwardPresheaf π hπ⟩

/-- Canonical sheaf morphism `𝒪_Y ⟶ (π_* 𝒪_X)^G` induced by a `G`-invariant holomorphic morphism
`π : X ⟶ Y`. -/
def toInvariantPushforward (A : HolomorphicGroupAction E G X) {Y : ComplexAnalyticSpace}
    (π : X ⟶ Y) (hπ : A.IsInvariantHom π) :
    Y.toLocallyRingedSpace.toSheafedSpace.sheaf ⟶ A.invariantPushforwardSheaf π hπ :=
  ⟨{ app := fun ⟨V⟩ ↦ CommRingCat.ofHom (A.invariantPullback π hπ V)
     naturality := fun {U V} i ↦ by
       cases U with
       | op U =>
         cases V with
         | op V =>
           apply CommRingCat.hom_ext; ext s : 1; apply Subtype.ext
           exact congrArg (fun φ : Y.presheaf.obj (op U) ⟶ _ ↦ φ s) (π.toLRSHom.c.naturality i) }⟩

/-- Evaluation of `toInvariantPushforward` on a section over `V`. -/
@[simp]
theorem toInvariantPushforward_app_apply (A : HolomorphicGroupAction E G X)
    {Y : ComplexAnalyticSpace} (π : X ⟶ Y) (hπ : A.IsInvariantHom π) (V : Opens Y.carrier)
    (s : Y.presheaf.obj (op V)) :
    (A.toInvariantPushforward π hπ).hom.app (op V) s = A.invariantPullback π hπ V s := by
  rfl

end InvariantSheaf

/-! ### 4. Analytic Hilbert Quotients and Their Universal Property -/

section AnalyticHilbertQuotient

/-- A holomorphic morphism `π : X ⟶ Y` is an **analytic Hilbert quotient** for a holomorphic
Lie group action `A` of `G` on `X` if:
1. `π` is `G`-invariant;
2. `π.base` is a topological quotient map;
3. `π^\sharp` identifies `𝒪_Y(V)` bijectively with the `G`-invariant sections `𝒪_X(π⁻¹ V)^G`
   for every open `V ⊆ Y`; and
4. `π` separates disjoint closed `G`-invariant subsets of `X`. -/
structure IsAnalyticHilbertQuotient (A : HolomorphicGroupAction E G X)
    {Y : ComplexAnalyticSpace} (π : X ⟶ Y) : Prop where
  /-- `π` is `G`-invariant. -/
  isInvariant : A.IsInvariantHom π
  /-- The underlying continuous map `π.base : X → Y` is a topological quotient map. -/
  isQuotientMap_base : Topology.IsQuotientMap π.toLRSHom.base
  /-- Pullback identifies `𝒪_Y(V)` with `𝒪_X(π⁻¹ V)^G` for every open `V ⊆ Y`. -/
  bijective_invariantPullback :
    ∀ V : Opens Y.carrier, Function.Bijective (A.invariantPullback π isInvariant V)
  /-- Disjoint closed `G`-invariant subsets of `X` have disjoint images under `π`. -/
  separates_closedInvariants :
    ∀ (S₁ S₂ : Set X), IsClosed S₁ → IsClosed S₂ →
      (∀ g x, x ∈ S₁ → A.smul g x ∈ S₁) →
      (∀ g x, x ∈ S₂ → A.smul g x ∈ S₂) →
      Disjoint S₁ S₂ →
      Disjoint (π.toLRSHom.base '' S₁) (π.toLRSHom.base '' S₂)

/-- Definitional unfolding of `HolomorphicGroupAction.IsAnalyticHilbertQuotient`. -/
theorem isAnalyticHilbertQuotient_def (A : HolomorphicGroupAction E G X)
    {Y : ComplexAnalyticSpace} (π : X ⟶ Y) :
    A.IsAnalyticHilbertQuotient π ↔
      ∃ (hinv : A.IsInvariantHom π),
        Topology.IsQuotientMap π.toLRSHom.base ∧
        (∀ V : Opens Y.carrier, Function.Bijective (A.invariantPullback π hinv V)) ∧
        (∀ (S₁ S₂ : Set X), IsClosed S₁ → IsClosed S₂ →
          (∀ g x, x ∈ S₁ → A.smul g x ∈ S₁) →
          (∀ g x, x ∈ S₂ → A.smul g x ∈ S₂) →
          Disjoint S₁ S₂ →
          Disjoint (π.toLRSHom.base '' S₁) (π.toLRSHom.base '' S₂)) :=
  ⟨fun h ↦ ⟨h.isInvariant, h.isQuotientMap_base, h.bijective_invariantPullback,
      h.separates_closedInvariants⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Characterization of `HolomorphicGroupAction.IsAnalyticHilbertQuotient`. -/
@[grind =]
theorem isAnalyticHilbertQuotient_iff (A : HolomorphicGroupAction E G X)
    {Y : ComplexAnalyticSpace} (π : X ⟶ Y) :
    A.IsAnalyticHilbertQuotient π ↔
      ∃ (hinv : A.IsInvariantHom π),
        Topology.IsQuotientMap π.toLRSHom.base ∧
        (∀ V : Opens Y.carrier, Function.Bijective (A.invariantPullback π hinv V)) ∧
        (∀ (S₁ S₂ : Set X), IsClosed S₁ → IsClosed S₂ →
          (∀ g x, x ∈ S₁ → A.smul g x ∈ S₁) →
          (∀ g x, x ∈ S₂ → A.smul g x ∈ S₂) →
          Disjoint S₁ S₂ →
          Disjoint (π.toLRSHom.base '' S₁) (π.toLRSHom.base '' S₂)) :=
  isAnalyticHilbertQuotient_def A π

namespace IsAnalyticHilbertQuotient

variable {A : HolomorphicGroupAction E G X} {Y : ComplexAnalyticSpace} {π : X ⟶ Y}

/-- The underlying continuous map of an analytic Hilbert quotient is surjective. -/
theorem surjective_base (h : A.IsAnalyticHilbertQuotient π) :
    Function.Surjective π.toLRSHom.base :=
  h.isQuotientMap_base.surjective

/-- For an analytic Hilbert quotient `π : X ⟶ Y`, the pullback map `π.c.app (op V)` is injective
for every open `V ⊆ Y`. -/
theorem injective_c_app (h : A.IsAnalyticHilbertQuotient π) (V : Opens Y.carrier) :
    Function.Injective (π.toLRSHom.c.app (op V)) := by
  intro s₁ s₂ hs
  exact (h.bijective_invariantPullback V).1 (Subtype.ext hs)

/-- For an analytic Hilbert quotient `π : X ⟶ Y`, the canonical sheaf morphism
`𝒪_Y ⟶ (π_* 𝒪_X)^G` is an isomorphism of sheaves of commutative rings on `Y`. -/
theorem isIso_toInvariantPushforward (h : A.IsAnalyticHilbertQuotient π) :
    IsIso (A.toInvariantPushforward π h.isInvariant) := by
  have : ∀ V : (Opens Y.carrier)ᵒᵖ,
      IsIso ((A.toInvariantPushforward π h.isInvariant).hom.app V) := fun ⟨V⟩ ↦ by
    let e := RingEquiv.ofBijective (A.invariantPullback π h.isInvariant V)
      (h.bijective_invariantPullback V)
    have hEq : (A.toInvariantPushforward π h.isInvariant).hom.app (op V) =
        e.toCommRingCatIso.hom := by
      apply CommRingCat.hom_ext; ext s : 1
      exact A.toInvariantPushforward_app_apply π h.isInvariant V s
    rw [hEq]
    exact e.toCommRingCatIso.isIso_hom
  have : IsIso (A.toInvariantPushforward π h.isInvariant).hom :=
    NatIso.isIso_of_isIso_app _
  exact ⟨⟨inv (A.toInvariantPushforward π h.isInvariant).hom⟩,
    by ext : 1; exact IsIso.hom_inv_id _, by ext : 1; exact IsIso.inv_hom_id _⟩

/-- An analytic Hilbert quotient `π : X ⟶ Y` is an epimorphism in `LocallyRingedSpace`. -/
theorem epi_toLRSHom (h : A.IsAnalyticHilbertQuotient π) :
    Epi π.toLRSHom where
  left_cancellation {Z} g₁ g₂ hEq := by
    have hbase : g₁.base = g₂.base := by
      ext y
      obtain ⟨x, rfl⟩ := h.surjective_base y
      exact congrArg (fun φ : X.toLocallyRingedSpace ⟶ Z ↦ φ.base x) hEq
    have hbase_eq : ∀ (β₁ β₂ : Y.toLocallyRingedSpace ⟶ Z),
        β₁.base = β₂.base → π.toLRSHom ≫ β₁ = π.toLRSHom ≫ β₂ → β₁ = β₂ := by
      intro β₁ β₂ hb hcomp
      apply LocallyRingedSpace.Hom.ext'
      refine PresheafedSpace.ext _ _ hb ?_
      have hsub : ∀ (α : Y.toLocallyRingedSpace ⟶ Z) (hα : α.base = β₂.base)
          (hc : π.toLRSHom ≫ α = π.toLRSHom ≫ β₂),
          α.c ≫ Functor.whiskerRight (eqToHom (by rw [hα])) Y.presheaf = β₂.c := by
        intro α hα hc
        cases α with
        | mk αP αL =>
          cases β₂ with
          | mk βP βL =>
            cases αP with
            | mk αbase αc =>
              cases βP with
              | mk βbase βc =>
                dsimp only at hα
                subst hα
                ext W : 2
                ext s : 1
                change (αc.app (op W) ≫ Y.presheaf.map (𝟙 _)) s = βc.app (op W) s
                rw [CategoryTheory.Functor.map_id]
                change αc.app (op W) s = βc.app (op W) s
                apply h.injective_c_app ((Opens.map αbase).obj W)
                have hcC : (π.toLRSHom ≫ { base := αbase, c := αc, prop := αL }).c =
                    (π.toLRSHom ≫ { base := αbase, c := βc, prop := βL }).c := by
                  have hmk : ∀ (b : X.carrier ⟶ Z.carrier)
                      (c₁ c₂ : Z.presheaf ⟶ (TopCat.Presheaf.pushforward CommRingCat b).obj
                        X.toLocallyRingedSpace.presheaf)
                      (L₁ L₂),
                      ({ base := b, c := c₁, prop := L₁ } : X.toLocallyRingedSpace ⟶ Z) =
                        { base := b, c := c₂, prop := L₂ } → c₁ = c₂ := by
                    rintro b c₁ c₂ L₁ L₂ hEq; cases hEq; rfl
                  exact hmk _ _ _ _ _ hc
                have hcW := congrArg (fun η ↦ η.app (op W) s) hcC
                dsimp only [LocallyRingedSpace.comp_c_app] at hcW
                exact hcW
      exact hsub β₁ hb hcomp
    exact hbase_eq g₁ g₂ hbase hEq

/-- An analytic Hilbert quotient `π : X ⟶ Y` is an epimorphism in `ComplexAnalyticSpace`. -/
theorem epi (h : A.IsAnalyticHilbertQuotient π) : Epi π where
  left_cancellation {Z} g₁ g₂ hEq := by
    have : Epi π.toLRSHom := h.epi_toLRSHom
    apply Hom.ext
    exact cancel_epi π.toLRSHom |>.mp (by simpa [comp_toLRSHom] using congrArg Hom.toLRSHom hEq)

private lemma whiskerRight_eqToHom_app_op {S T : TopCat.{0}}
    (F : TopCat.Presheaf CommRingCat.{0} S) {f g : S ⟶ T} (h : f = g) (W : Opens T)
    (hW : (Opens.map g).obj W = (Opens.map f).obj W) :
    (Functor.whiskerRight (eqToHom (congrArg (fun φ : S ⟶ T ↦ (Opens.map φ).op) h)) F).app
      (op W) = F.map (eqToHom hW).op := by
  subst h
  simp only [eqToHom_refl, Functor.whiskerRight_app, NatTrans.id_app, op_id,
    CategoryTheory.Functor.map_id]
  rfl

/-- Universal property of an analytic Hilbert quotient for any `G`-invariant holomorphic morphism
`f : X ⟶ Z` whose underlying map is constant on the fibers of `π`. -/
theorem existsUnique_desc_of_factors (h : A.IsAnalyticHilbertQuotient π)
    {Z : ComplexAnalyticSpace} (f : X ⟶ Z) (hf : A.IsInvariantHom f)
    (hfac : Function.FactorsThrough f.toLRSHom.base π.toLRSHom.base) :
    ∃! g : Y ⟶ Z, π ≫ g = f := by
  let gBase : Y.carrier ⟶ Z.carrier :=
    TopCat.ofHom (h.isQuotientMap_base.lift f.toLRSHom.base.hom hfac)
  have hgBase_apply (x : X) : gBase (π.toLRSHom.base x) = f.toLRSHom.base x :=
    congrArg (fun φ : C(X, Z) ↦ φ x) (h.isQuotientMap_base.lift_comp f.toLRSHom.base.hom hfac)
  have hgBase_comp : π.toLRSHom.base ≫ gBase = f.toLRSHom.base := by
    ext x
    exact hgBase_apply x
  have hpre (W : Opens Z.carrier) :
      (Opens.map π.toLRSHom.base).obj ((Opens.map gBase).obj W) =
        (Opens.map f.toLRSHom.base).obj W := by
    ext x
    change gBase (π.toLRSHom.base x) ∈ W ↔ f.toLRSHom.base x ∈ W
    rw [hgBase_apply x]
  let invEquiv (V : Opens Y.carrier) :
      Y.presheaf.obj (op V) ≃+*
        A.invariantSubring (A.isInvariantOpen_preimage π h.isInvariant V) :=
    RingEquiv.ofBijective (A.invariantPullback π h.isInvariant V)
      (h.bijective_invariantPullback V)
  have hmemInv (W : Opens Z.carrier) (s : Z.presheaf.obj (op W)) (g : G) :
      A.actOnSection (A.isInvariantOpen_preimage π h.isInvariant ((Opens.map gBase).obj W)) g
        (X.presheaf.map (eqToHom (hpre W)).op (f.toLRSHom.c.app (op W) s)) =
        X.presheaf.map (eqToHom (hpre W)).op (f.toLRSHom.c.app (op W) s) := by
    have hinv : A.actOnSection (A.isInvariantOpen_preimage f hf W) g (f.toLRSHom.c.app (op W) s) =
        f.toLRSHom.c.app (op W) s := by
      have h0 := (A.invariantPullback f hf W s).2 g
      rwa [invariantPullback_coe] at h0
    have hres := A.actOnSection_res (A.isInvariantOpen_preimage f hf W)
      (A.isInvariantOpen_preimage π h.isInvariant ((Opens.map gBase).obj W))
      (eqToHom (hpre W)) g (f.toLRSHom.c.app (op W) s)
    rw [hres, hinv]
  let cApp (W : Opens Z.carrier) :
      Z.presheaf.obj (op W) →+* Y.presheaf.obj (op ((Opens.map gBase).obj W)) :=
    (invEquiv ((Opens.map gBase).obj W)).symm.toRingHom.comp
      { toFun := fun s ↦
          ⟨X.presheaf.map (eqToHom (hpre W)).op (f.toLRSHom.c.app (op W) s), hmemInv W s⟩
        map_one' := Subtype.ext (by simp [map_one])
        map_mul' := fun _ _ ↦ Subtype.ext (by simp [map_mul])
        map_zero' := Subtype.ext (by simp [map_zero])
        map_add' := fun _ _ ↦ Subtype.ext (by simp [map_add]) }
  have hcApp_spec (W : Opens Z.carrier) (s : Z.presheaf.obj (op W)) :
      π.toLRSHom.c.app (op ((Opens.map gBase).obj W)) (cApp W s) =
        X.presheaf.map (eqToHom (hpre W)).op (f.toLRSHom.c.app (op W) s) := by
    have h1 := (invEquiv ((Opens.map gBase).obj W)).apply_symm_apply
      ⟨X.presheaf.map (eqToHom (hpre W)).op (f.toLRSHom.c.app (op W) s), hmemInv W s⟩
    exact congrArg Subtype.val h1
  let gP : Y.toLocallyRingedSpace.toPresheafedSpace ⟶
      Z.toLocallyRingedSpace.toPresheafedSpace :=
    { base := gBase
      c :=
        { app := fun W ↦ CommRingCat.ofHom (cApp (unop W))
          naturality := fun {W₁ W₂} i ↦ by
            apply CommRingCat.hom_ext; ext s : 1
            apply h.injective_c_app ((Opens.map gBase).obj (unop W₂))
            have hnatπ := congrArg
              (fun φ : Y.presheaf.obj (op ((Opens.map gBase).obj (unop W₁))) ⟶ _ ↦
                φ (cApp (unop W₁) s))
              (π.toLRSHom.c.naturality ((Opens.map gBase).map i.unop).op)
            have hnatf := congrArg (fun φ : Z.presheaf.obj W₁ ⟶ _ ↦ φ s)
              (f.toLRSHom.c.naturality i)
            change π.toLRSHom.c.app (op ((Opens.map gBase).obj (unop W₂)))
              (cApp (unop W₂) (Z.presheaf.map i s)) =
              π.toLRSHom.c.app (op ((Opens.map gBase).obj (unop W₂)))
                (Y.presheaf.map ((Opens.map gBase).map i.unop).op (cApp (unop W₁) s))
            rw [hcApp_spec (unop W₂) (Z.presheaf.map i s)]
            have hπ' : π.toLRSHom.c.app (op ((Opens.map gBase).obj (unop W₂)))
                (Y.presheaf.map ((Opens.map gBase).map i.unop).op (cApp (unop W₁) s)) =
                X.presheaf.map ((Opens.map π.toLRSHom.base).map ((Opens.map gBase).map i.unop)).op
                  (π.toLRSHom.c.app (op ((Opens.map gBase).obj (unop W₁)))
                    (cApp (unop W₁) s)) := hnatπ
            rw [hπ', hcApp_spec (unop W₁) s]
            have hf' : f.toLRSHom.c.app W₂ (Z.presheaf.map i s) =
                X.presheaf.map ((Opens.map f.toLRSHom.base).map i.unop).op
                  (f.toLRSHom.c.app W₁ s) := hnatf
            rw [hf']
            have hL : X.presheaf.map (eqToHom (hpre (unop W₂))).op
                (X.presheaf.map ((Opens.map f.toLRSHom.base).map i.unop).op
                  (f.toLRSHom.c.app W₁ s)) =
                X.presheaf.map (eqToHom (hpre (unop W₂)) ≫
                  (Opens.map f.toLRSHom.base).map i.unop).op (f.toLRSHom.c.app W₁ s) := by
              rw [op_comp, CategoryTheory.Functor.map_comp]; rfl
            have hR : X.presheaf.map ((Opens.map π.toLRSHom.base).map
                  ((Opens.map gBase).map i.unop)).op
                (X.presheaf.map (eqToHom (hpre (unop W₁))).op (f.toLRSHom.c.app W₁ s)) =
                X.presheaf.map ((Opens.map π.toLRSHom.base).map ((Opens.map gBase).map i.unop) ≫
                  eqToHom (hpre (unop W₁))).op (f.toLRSHom.c.app W₁ s) := by
              rw [op_comp, CategoryTheory.Functor.map_comp]; rfl
            rw [hL, hR]
            have heq : eqToHom (hpre (unop W₂)) ≫ (Opens.map f.toLRSHom.base).map i.unop =
                (Opens.map π.toLRSHom.base).map ((Opens.map gBase).map i.unop) ≫
                  eqToHom (hpre (unop W₁)) := Subsingleton.elim _ _
            rw [heq] } }
  have hcompP : π.toLRSHom.toHom ≫ gP = f.toLRSHom.toHom := by
    refine PresheafedSpace.ext _ _ hgBase_comp ?_
    ext W : 2
    ext s : 1
    have hwhisker := whiskerRight_eqToHom_app_op X.presheaf hgBase_comp W (hpre W).symm
    change ((gP.c.app (op W) ≫ π.toLRSHom.c.app (op ((Opens.map gBase).obj W))) ≫
      (Functor.whiskerRight
        (eqToHom (congrArg (fun φ : X.carrier ⟶ Z.carrier ↦ (Opens.map φ).op) hgBase_comp))
        X.presheaf).app (op W)) s = f.toLRSHom.c.app (op W) s
    rw [hwhisker]
    change X.presheaf.map (eqToHom (hpre W).symm).op
      (π.toLRSHom.c.app (op ((Opens.map gBase).obj W)) (cApp W s)) = f.toLRSHom.c.app (op W) s
    rw [hcApp_spec W s]
    have hcompMap : X.presheaf.map (eqToHom (hpre W).symm).op
        (X.presheaf.map (eqToHom (hpre W)).op (f.toLRSHom.c.app (op W) s)) =
        X.presheaf.map (eqToHom (hpre W).symm ≫ eqToHom (hpre W)).op
          (f.toLRSHom.c.app (op W) s) := by
      rw [op_comp, CategoryTheory.Functor.map_comp]; rfl
    rw [hcompMap, eqToHom_trans, eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
    rfl
  have hlocal : ∀ y : Y, IsLocalHom (gP.stalkMap y).hom := fun y ↦ by
    obtain ⟨x, rfl⟩ := h.surjective_base y
    refine ⟨fun s hs ↦ ?_⟩
    have hst : (π.toLRSHom.toHom.stalkMap x) (gP.stalkMap (π.toLRSHom.base x) s) =
        (π.toLRSHom.toHom ≫ gP).stalkMap x s := by
      exact (congrArg (fun φ : Z.presheaf.stalk (gBase (π.toLRSHom.base x)) ⟶ _ ↦ φ s)
        (PresheafedSpace.stalkMap.comp π.toLRSHom.toHom gP x)).symm
    have hunit : IsUnit ((π.toLRSHom.toHom ≫ gP).stalkMap x s) := by
      rw [← hst]
      exact hs.map (π.toLRSHom.toHom.stalkMap x).hom
    have hcongr : ∀ (α : X.toLocallyRingedSpace.toPresheafedSpace ⟶
        Z.toLocallyRingedSpace.toPresheafedSpace)
        (hα : α = f.toLRSHom.toHom)
        (t : Z.presheaf.stalk (α.base x)),
        IsUnit (α.stalkMap x t) → IsUnit t := by
      rintro α rfl t ht
      exact isUnit_of_map_unit (f.toLRSHom.stalkMap x).hom t ht
    exact hcongr (π.toLRSHom.toHom ≫ gP) hcompP s hunit
  let gLRS : Y.toLocallyRingedSpace ⟶ Z.toLocallyRingedSpace := ⟨gP, hlocal⟩
  have hcompLRS : π.toLRSHom ≫ gLRS = f.toLRSHom := LocallyRingedSpace.Hom.ext' hcompP
  have : Epi π.toLRSHom := h.epi_toLRSHom
  have hover : gLRS ≫ Z.toSpecComplex = Y.toSpecComplex := by
    rw [← cancel_epi π.toLRSHom, ← Category.assoc, hcompLRS, f.over_spec, π.over_spec]
  let g : Y ⟶ Z := ⟨gLRS, hover⟩
  have hcomp : π ≫ g = f := Hom.ext hcompLRS
  have : Epi π := h.epi
  refine ⟨g, hcomp, fun g' hg' ↦ ?_⟩
  exact (cancel_epi π).mp (hg'.trans hcomp.symm)

/-- **Universal property of an analytic Hilbert quotient**: every `G`-invariant holomorphic
morphism `f : X ⟶ Z` into a Hausdorff complex analytic space `Z` factors uniquely through `π`. -/
theorem existsUnique_desc (h : A.IsAnalyticHilbertQuotient π)
    {Z : ComplexAnalyticSpace} [T2Space Z.carrier]
    (f : X ⟶ Z) (hf : A.IsInvariantHom f) :
    ∃! g : Y ⟶ Z, π ≫ g = f := by
  refine h.existsUnique_desc_of_factors f hf fun x₁ x₂ hx ↦ ?_
  let O₁ : Set X := Set.range (fun g : G ↦ A.smul g x₁)
  let O₂ : Set X := Set.range (fun g : G ↦ A.smul g x₂)
  have hInvCl : ∀ (x : X) (g : G) (z : X),
      z ∈ closure (Set.range fun h : G ↦ A.smul h x) →
        A.smul g z ∈ closure (Set.range fun h : G ↦ A.smul h x) := by
    intro x g z hz
    have hsub : (fun w : X ↦ A.smul g w) '' Set.range (fun h : G ↦ A.smul h x) ⊆
        Set.range (fun h : G ↦ A.smul h x) := by
      rintro _ ⟨_, ⟨h₀, rfl⟩, rfl⟩
      exact ⟨g * h₀, A.smul_mul g h₀ x⟩
    exact closure_mono hsub
      (image_closure_subset_closure_image (A.continuous_smul_left g) ⟨z, hz, rfl⟩)
  have hnotDisj : ¬ Disjoint (closure O₁) (closure O₂) := by
    intro hdisj
    have himg := h.separates_closedInvariants (closure O₁) (closure O₂)
      isClosed_closure isClosed_closure (hInvCl x₁) (hInvCl x₂) hdisj
    have hx₁ : π.toLRSHom.base x₁ ∈ π.toLRSHom.base '' closure O₁ :=
      ⟨x₁, subset_closure ⟨1, A.smul_one x₁⟩, rfl⟩
    have hx₂ : π.toLRSHom.base x₁ ∈ π.toLRSHom.base '' closure O₂ :=
      ⟨x₂, subset_closure ⟨1, A.smul_one x₂⟩, hx.symm⟩
    exact Set.disjoint_left.mp himg hx₁ hx₂
  obtain ⟨z, hz₁, hz₂⟩ := Set.not_disjoint_iff.mp hnotDisj
  have hconst : ∀ (x : X), closure (Set.range fun g : G ↦ A.smul g x) ⊆
      { w : X | f.toLRSHom.base w = f.toLRSHom.base x } := fun x ↦ by
    refine closure_minimal ?_ (isClosed_eq f.toLRSHom.base.hom.continuous continuous_const)
    rintro _ ⟨g, rfl⟩
    exact A.isInvariantHom_base f hf g x
  exact (hconst x₁ hz₁).symm.trans (hconst x₂ hz₂)

end IsAnalyticHilbertQuotient

end AnalyticHilbertQuotient

end HolomorphicGroupAction

end HolomorphicGroupActionSection

/-! ### 5. Non-Degenerate Analytic Hilbert Quotient Witnesses -/

section Witnesses

private lemma ofManifold_section_ext {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
    {U : Opens M} {s₁ s₂ : (ofManifold E M).presheaf.obj (op U)}
    (h : ∀ (x : M) (hx : x ∈ U),
      (ofManifold E M).evalAt U x hx s₁ = (ofManifold E M).evalAt U x hx s₂) :
    s₁ = s₂ := by
  apply Subtype.ext
  funext ⟨x, hx⟩
  simpa [evalAt_ofManifold] using h x hx

private lemma isOpenEmbedding_unitsProdVal :
    Topology.IsOpenEmbedding (fun p : ℂˣ × ℂ ↦ ((p.1 : ℂ), p.2)) :=
  Units.isOpenEmbedding_val.prodMap Topology.IsOpenEmbedding.id

/-- The complex manifold `ℂˣ × ℂ` viewed as a `ComplexAnalyticSpace` modelled on `ℂ × ℂ` via the
open embedding `(u, w) ↦ ((u : ℂ), w)`. -/
@[expose]
def unitsProdSpace : ComplexAnalyticSpace :=
  @ofManifold (ℂ × ℂ) (ℂˣ × ℂ) _ _ _ _
    (Units.isOpenEmbedding_val.prodMap Topology.IsOpenEmbedding.id).singletonChartedSpace
    (Units.isOpenEmbedding_val.prodMap Topology.IsOpenEmbedding.id).isManifold_singleton

/-- Left multiplication of `ℂˣ` on the first factor of `ℂˣ × ℂ`: `u • (z, w) = (u * z, w)`. -/
@[instance_reducible]
def unitsProdMulAction : MulAction ℂˣ (ℂˣ × ℂ) where
  smul u p := (u * p.1, p.2)
  one_smul p := Prod.ext (one_mul p.1) rfl
  mul_smul u v p := Prod.ext (mul_assoc u v p.1) rfl

/-- The free holomorphic action of `ℂˣ` on `ℂˣ × ℂ` by left multiplication on the first factor. -/
def unitsProdAction : HolomorphicGroupAction ℂ ℂˣ unitsProdSpace :=
  let _ : ChartedSpace (ℂ × ℂ) (ℂˣ × ℂ) := isOpenEmbedding_unitsProdVal.singletonChartedSpace
  let _ : IsManifold 𝓘(ℂ, ℂ × ℂ) 1 (ℂˣ × ℂ) := isOpenEmbedding_unitsProdVal.isManifold_singleton
  HolomorphicGroupAction.ofManifoldAction (E := ℂ) (F := ℂ × ℂ) unitsProdMulAction <| by
    refine ContMDiff.of_comp_isOpenEmbedding isOpenEmbedding_unitsProdVal ?_
    have hcomp : ((fun p : ℂˣ × ℂ ↦ ((p.1 : ℂ), p.2)) ∘
        (fun q : ℂˣ × (ℂˣ × ℂ) ↦ unitsProdMulAction.smul q.1 q.2)) =
        fun q : ℂˣ × (ℂˣ × ℂ) ↦ ((q.1 : ℂ) * (q.2.1 : ℂ), q.2.2) := by
      ext ⟨u, z, w⟩ <;> rfl
    rw [hcomp]
    have h1 : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ, ℂ × ℂ)) 𝓘(ℂ) ∞ (fun q : ℂˣ × (ℂˣ × ℂ) ↦ (q.1 : ℂ)) :=
      Units.contMDiff_val.comp contMDiff_fst
    have hval2 : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ (fun p : ℂˣ × ℂ ↦ ((p.1 : ℂ), p.2)) :=
      contMDiff_isOpenEmbedding isOpenEmbedding_unitsProdVal
    have h2 : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ, ℂ × ℂ)) 𝓘(ℂ) ∞ (fun q : ℂˣ × (ℂˣ × ℂ) ↦ (q.2.1 : ℂ)) :=
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).contMDiff.comp hval2).comp contMDiff_snd
    have h3 : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ, ℂ × ℂ)) 𝓘(ℂ) ∞ (fun q : ℂˣ × (ℂˣ × ℂ) ↦ q.2.2) :=
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).contMDiff.comp hval2).comp contMDiff_snd
    exact (h1.mul h2).prodMk_space h3

/-- The holomorphic projection `π₂ : ℂˣ × ℂ ⟶ ℂ` onto the second coordinate. -/
def unitsProdProj : unitsProdSpace ⟶ ofManifold ℂ ℂ :=
  let _ : ChartedSpace (ℂ × ℂ) (ℂˣ × ℂ) := isOpenEmbedding_unitsProdVal.singletonChartedSpace
  let _ : IsManifold 𝓘(ℂ, ℂ × ℂ) 1 (ℂˣ × ℂ) := isOpenEmbedding_unitsProdVal.isManifold_singleton
  ofManifoldHom (fun p : ℂˣ × ℂ ↦ p.2) <| by
    have hval : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ (fun p : ℂˣ × ℂ ↦ ((p.1 : ℂ), p.2)) :=
      contMDiff_isOpenEmbedding isOpenEmbedding_unitsProdVal
    exact (ContinuousLinearMap.snd ℂ ℂ ℂ).contMDiff.comp hval

private def unitsProdSec : ofManifold ℂ ℂ ⟶ unitsProdSpace :=
  let _ : ChartedSpace (ℂ × ℂ) (ℂˣ × ℂ) := isOpenEmbedding_unitsProdVal.singletonChartedSpace
  let _ : IsManifold 𝓘(ℂ, ℂ × ℂ) 1 (ℂˣ × ℂ) := isOpenEmbedding_unitsProdVal.isManifold_singleton
  ofManifoldHom (fun w : ℂ ↦ ((1 : ℂˣ), w)) <| by
    refine ContMDiff.of_comp_isOpenEmbedding isOpenEmbedding_unitsProdVal ?_
    change ContMDiff 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ (fun w : ℂ ↦ ((1 : ℂ), w))
    exact contMDiff_const.prodMk_space contMDiff_id

/-- **Witness 1 (Free analytic Hilbert quotient)**: the projection `ℂˣ × ℂ → ℂ` is an analytic
Hilbert quotient for the free left action `u • (z, w) = (u * z, w)` of `ℂˣ`. -/
theorem isAnalyticHilbertQuotient_unitsProdProj :
    unitsProdAction.IsAnalyticHilbertQuotient unitsProdProj := by
  let _ : ChartedSpace (ℂ × ℂ) (ℂˣ × ℂ) := isOpenEmbedding_unitsProdVal.singletonChartedSpace
  let _ : IsManifold 𝓘(ℂ, ℂ × ℂ) 1 (ℂˣ × ℂ) := isOpenEmbedding_unitsProdVal.isManifold_singleton
  have hinv : unitsProdAction.IsInvariantHom unitsProdProj := fun u ↦
    ofManifold_hom_ext fun p ↦ rfl
  have hproj_base : ∀ p : ℂˣ × ℂ, unitsProdProj.toLRSHom.base p = p.2 := fun _ ↦ rfl
  have hsec_base : ∀ w : ℂ, unitsProdSec.toLRSHom.base w = ((1 : ℂˣ), w) := fun _ ↦ rfl
  have hquot : Topology.IsQuotientMap unitsProdProj.toLRSHom.base := by
    refine IsOpenMap.isQuotientMap ?_ ?_ ?_
    · exact isOpenMap_snd
    · exact continuous_snd
    · intro w; exact ⟨(1, w), rfl⟩
  refine ⟨hinv, hquot, fun V ↦ ⟨?_, ?_⟩, ?_⟩
  · intro f₁ f₂ hf
    apply ofManifold_section_ext (E := ℂ) (M := ℂ)
    intro w hw
    have hmem : ((1 : ℂˣ), w) ∈ (Opens.map unitsProdProj.toLRSHom.base).obj V := hw
    have hval := congrArg
      (fun s : unitsProdSpace.presheaf.obj (op ((Opens.map unitsProdProj.toLRSHom.base).obj V)) ↦
        unitsProdSpace.evalAt ((Opens.map unitsProdProj.toLRSHom.base).obj V) ((1 : ℂˣ), w) hmem s)
      (congrArg Subtype.val hf)
    simp only [HolomorphicGroupAction.invariantPullback_coe] at hval
    rw [evalAt_c_app unitsProdProj V ((1 : ℂˣ), w) hmem f₁,
      evalAt_c_app unitsProdProj V ((1 : ℂˣ), w) hmem f₂] at hval
    exact hval
  · intro s
    let U := (Opens.map unitsProdProj.toLRSHom.base).obj V
    let hU := unitsProdAction.isInvariantOpen_preimage unitsProdProj hinv V
    have hsecU : (Opens.map unitsProdSec.toLRSHom.base).obj U = V := by
      ext w; rfl
    let g : (ofManifold ℂ ℂ).presheaf.obj (op V) :=
      (ofManifold ℂ ℂ).presheaf.map (eqToHom hsecU.symm).op (unitsProdSec.toLRSHom.c.app (op U) s.1)
    have hg_eval : ∀ (w : ℂ) (hw : w ∈ V),
        (ofManifold ℂ ℂ).evalAt V w hw g =
          unitsProdSpace.evalAt U ((1 : ℂˣ), w) hw s.1 := fun w hw ↦ by
      dsimp only [g]
      rw [evalAt_res (ofManifold ℂ ℂ) (eqToHom hsecU.symm) w hw]
      exact evalAt_c_app unitsProdSec U w hw s.1
    refine ⟨g, Subtype.ext ?_⟩
    apply ofManifold_section_ext (E := ℂ × ℂ) (M := ℂˣ × ℂ)
    intro ⟨z, w⟩ hw
    change unitsProdSpace.evalAt U (z, w) hw (unitsProdProj.toLRSHom.c.app (op V) g) =
      unitsProdSpace.evalAt U (z, w) hw s.1
    rw [evalAt_c_app unitsProdProj V (z, w) hw g]
    change (ofManifold ℂ ℂ).evalAt V w hw g = _
    rw [hg_eval w hw]
    have hact := congrArg
      (fun t : unitsProdSpace.presheaf.obj (op U) ↦ unitsProdSpace.evalAt U ((1 : ℂˣ), w) hw t)
      (s.2 z)
    rw [unitsProdAction.actOnSection_evalAt hU z ((1 : ℂˣ), w) hw s.1] at hact
    have hsmul : unitsProdAction.smul z ((1 : ℂˣ), w) = (z, w) := Prod.ext (mul_one z) rfl
    have hact' : unitsProdSpace.evalAt U (z, w) hw s.1 =
        unitsProdSpace.evalAt U ((1 : ℂˣ), w) hw s.1 := by
      simpa [hsmul] using hact
    exact hact'.symm
  · intro S₁ S₂ _ _ hS₁ hS₂ hdisj
    rw [Set.disjoint_left]
    rintro w ⟨⟨z₁, w₁⟩, h₁, hw₁⟩ ⟨⟨z₂, w₂⟩, h₂, hw₂⟩
    have hw : w₁ = w₂ := hw₁.trans hw₂.symm
    subst hw
    have hmem : (z₂, w₁) ∈ S₁ := by
      have hact := hS₁ (z₂ * z₁⁻¹) (z₁, w₁) h₁
      have heq : unitsProdAction.smul (z₂ * z₁⁻¹) (z₁, w₁) = (z₂, w₁) := by
        change ((z₂ * z₁⁻¹) * z₁, w₁) = (z₂, w₁)
        rw [inv_mul_cancel_right]
      exact heq ▸ hact
    exact Set.disjoint_left.mp hdisj hmem h₂

/-- The holomorphic scaling action `u • z = (u : ℂ) * z` of `ℂˣ` on the affine complex line
`ofManifold ℂ ℂ`. -/
def unitsScalingAction : HolomorphicGroupAction ℂ ℂˣ (ofManifold ℂ ℂ) :=
  HolomorphicGroupAction.ofManifoldAction (E := ℂ) (F := ℂ) (inferInstance : MulAction ℂˣ ℂ) <| by
    have h1 : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ∞ (fun p : ℂˣ × ℂ ↦ (p.1 : ℂ)) :=
      Units.contMDiff_val.comp contMDiff_fst
    have h2 : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ∞ (fun p : ℂˣ × ℂ ↦ p.2) :=
      contMDiff_snd
    exact h1.mul h2

/-- The constant holomorphic morphism `ℂ^{an} ⟶ Spec(ℂ)^{an}` collapsing the affine line to a
point. -/
def scalingToPoint : ofManifold ℂ ℂ ⟶ specComplexAnalytic :=
  ofManifoldHom (fun _ : ℂ ↦ (0 : Fin 0 → ℂ)) contMDiff_const

/-- **Witness 2 (Non-free analytic Hilbert quotient with orbit-closure collapse)**: the constant
morphism `ℂ^{an} → Spec(ℂ)^{an}` is an analytic Hilbert quotient for the scaling action
`u • z = (u : ℂ) * z` of `ℂˣ` on `ℂ`. -/
theorem isAnalyticHilbertQuotient_scalingToPoint :
    unitsScalingAction.IsAnalyticHilbertQuotient scalingToPoint := by
  have : Subsingleton specComplexAnalytic.carrier := inferInstanceAs (Subsingleton (Fin 0 → ℂ))
  have hinv : unitsScalingAction.IsInvariantHom scalingToPoint := fun _ ↦
    ofManifold_hom_ext (E := ℂ) (F := Fin 0 → ℂ) (M := ℂ) (N := Fin 0 → ℂ)
      fun _ ↦ Subsingleton.elim (α := Fin 0 → ℂ) _ _
  have hquot : Topology.IsQuotientMap scalingToPoint.toLRSHom.base := by
    refine IsOpenMap.isQuotientMap ?_ ?_ ?_
    · intro U _
      exact isOpen_discrete _
    · exact scalingToPoint.toLRSHom.base.hom.continuous
    · intro y
      exact ⟨(0 : ℂ), Subsingleton.elim _ _⟩
  refine ⟨hinv, hquot, fun V ↦ ?_, ?_⟩
  · let p₀ : specComplexAnalytic.carrier := (0 : Fin 0 → ℂ)
    by_cases hV : p₀ ∈ V
    · refine ⟨?_, ?_⟩
      · intro f₁ f₂ hf
        apply ofManifold_section_ext (E := Fin 0 → ℂ) (M := Fin 0 → ℂ)
        intro y hy
        have hy0 : y = p₀ := Subsingleton.elim y p₀
        subst hy0
        have h0mem : (0 : ℂ) ∈ (Opens.map scalingToPoint.toLRSHom.base).obj V := hV
        have hval := congrArg
          (fun s : (ofManifold ℂ ℂ).presheaf.obj
              (op ((Opens.map scalingToPoint.toLRSHom.base).obj V)) ↦
            (ofManifold ℂ ℂ).evalAt ((Opens.map scalingToPoint.toLRSHom.base).obj V)
              (0 : ℂ) h0mem s)
          (congrArg Subtype.val hf)
        simp only [HolomorphicGroupAction.invariantPullback_coe] at hval
        rw [evalAt_c_app scalingToPoint V (0 : ℂ) h0mem f₁,
          evalAt_c_app scalingToPoint V (0 : ℂ) h0mem f₂] at hval
        exact hval
      · intro s
        let U : Opens (ofManifold ℂ ℂ).carrier := (Opens.map scalingToPoint.toLRSHom.base).obj V
        let hU := unitsScalingAction.isInvariantOpen_preimage scalingToPoint hinv V
        have hUtop : U = ⊤ := by
          ext z; exact ⟨fun _ ↦ Opens.mem_top _, fun _ ↦ hV⟩
        have h1mem : (1 : ℂ) ∈ U := hV
        let c : ℂ := (ofManifold ℂ ℂ).evalAt U (1 : ℂ) h1mem s.1
        let g : specComplexAnalytic.presheaf.obj (op V) := specComplexAnalytic.sectionComplexHom V c
        refine ⟨g, Subtype.ext ?_⟩
        apply ofManifold_section_ext (E := ℂ) (M := ℂ)
        intro z hz
        change (ofManifold ℂ ℂ).evalAt U z hz (scalingToPoint.toLRSHom.c.app (op V) g) =
          (ofManifold ℂ ℂ).evalAt U z hz s.1
        rw [evalAt_c_app scalingToPoint V z hz g]
        have hconst_g : specComplexAnalytic.evalAt V (scalingToPoint.toLRSHom.base z) hz g = c :=
          evalAt_const specComplexAnalytic V (scalingToPoint.toLRSHom.base z) hz c
        rw [hconst_g]
        have hconst_ne : ∀ (w : ℂ) (hw : w ∈ U),
            w ≠ 0 → (ofManifold ℂ ℂ).evalAt U w hw s.1 = c := fun w hw hw0 ↦ by
          let u : ℂˣ := Units.mk0 w hw0
          have hact := congrArg
            (fun t : (ofManifold ℂ ℂ).presheaf.obj (op U) ↦
              (ofManifold ℂ ℂ).evalAt U (1 : ℂ) h1mem t)
            (s.2 u)
          rw [unitsScalingAction.actOnSection_evalAt hU u (1 : ℂ) h1mem s.1] at hact
          have hsmul : unitsScalingAction.smul u (1 : ℂ) = w := by
            change (u : ℂ) * 1 = w; simp [u]
          simpa [hsmul, c] using hact
        symm
        by_cases hz0 : z = 0
        · subst hz0
          let sTop : (ofManifold ℂ ℂ).presheaf.obj (op ⊤) :=
            (ofManifold ℂ ℂ).presheaf.map (eqToHom hUtop.symm).op s.1
          have hsTop_eval : ∀ (w : ℂ) (hw : w ∈ U),
              (ofManifold ℂ ℂ).evalAt ⊤ w (Opens.mem_top w) sTop =
                (ofManifold ℂ ℂ).evalAt U w hw s.1 := fun w hw ↦ by
            dsimp only [sTop]
            exact evalAt_res (ofManifold ℂ ℂ) (eqToHom hUtop.symm) w (Opens.mem_top w) s.1
          have hcont : Continuous (fun w : ℂ ↦
              (ofManifold ℂ ℂ).evalAt ⊤ w (Opens.mem_top w) sTop) :=
            continuous_evalAt_top (ofManifold ℂ ℂ) sTop
          have hR : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds (0 : ℝ)) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by simp [one_div]
          let seq : ℕ → ℂ := fun n ↦ (((n : ℂ) + 1)⁻¹ : ℂ)
          have hC : Tendsto seq atTop (nhds (0 : ℂ)) := by
            have h0 := (Complex.continuous_ofReal.tendsto 0).comp hR
            refine h0.congr (fun n ↦ ?_) |>.trans (by simp)
            simp [seq]
          have h1 : Tendsto (fun n : ℕ ↦
              (ofManifold ℂ ℂ).evalAt ⊤ (seq n) (Opens.mem_top _) sTop)
              atTop (nhds ((ofManifold ℂ ℂ).evalAt ⊤ (0 : ℂ) (Opens.mem_top _) sTop)) :=
            (hcont.tendsto (0 : ℂ)).comp hC
          have h2 : Tendsto (fun n : ℕ ↦
              (ofManifold ℂ ℂ).evalAt ⊤ (seq n) (Opens.mem_top _) sTop)
              atTop (nhds c) := by
            refine tendsto_const_nhds.congr fun n ↦ ?_
            rw [hsTop_eval (seq n) hV]
            have hne : seq n ≠ 0 := inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
            exact (hconst_ne (seq n) hV hne).symm
          rw [← hsTop_eval (0 : ℂ) hz]
          exact tendsto_nhds_unique h1 h2
        · exact hconst_ne z hz hz0
    · have hemptyV : ∀ (y : Fin 0 → ℂ), y ∈ V → False := fun y hy ↦
        hV (Subsingleton.elim y p₀ ▸ hy)
      have hemptyU : ∀ (z : ℂ), z ∈ (Opens.map scalingToPoint.toLRSHom.base).obj V → False :=
        fun _ hy ↦ hV hy
      refine ⟨fun f₁ f₂ _ ↦ ofManifold_section_ext (E := Fin 0 → ℂ) (M := Fin 0 → ℂ)
        fun y hy ↦ (hemptyV y hy).elim, fun s ↦ ?_⟩
      refine ⟨specComplexAnalytic.sectionComplexHom V 0, Subtype.ext ?_⟩
      exact ofManifold_section_ext (E := ℂ) (M := ℂ) fun z hz ↦ (hemptyU z hz).elim
  · intro S₁ S₂ hcl₁ hcl₂ hS₁ hS₂ hdisj
    have hzero : ∀ (S : Set ℂ), IsClosed S → (∀ u : ℂˣ, ∀ z ∈ S, unitsScalingAction.smul u z ∈ S) →
        S.Nonempty → (0 : ℂ) ∈ S := fun S hcl hS ⟨z, hz⟩ ↦ by
      have hR : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by simp [one_div]
      have hC0 : Tendsto (fun n : ℕ ↦ (((n : ℂ) + 1)⁻¹ : ℂ)) atTop (nhds (0 : ℂ)) := by
        have h0 := (Complex.continuous_ofReal.tendsto 0).comp hR
        refine h0.congr (fun n ↦ ?_) |>.trans (by simp)
        simp
      have hC : Tendsto (fun n : ℕ ↦ (((n : ℂ) + 1)⁻¹) * z) atTop (nhds (0 : ℂ)) := by
        simpa using hC0.mul_const z
      refine hcl.mem_of_tendsto hC (Eventually.of_forall fun n ↦ ?_)
      let u : ℂˣ := Units.mk0 (((n : ℂ) + 1)⁻¹)
        (inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero n))
      exact hS u z hz
    rw [Set.disjoint_left]
    rintro y ⟨z₁, hz₁, _⟩ ⟨z₂, hz₂, _⟩
    exact Set.disjoint_left.mp hdisj
      (hzero S₁ hcl₁ hS₁ ⟨z₁, hz₁⟩) (hzero S₂ hcl₂ hS₂ ⟨z₂, hz₂⟩)

/-- Genuine non-free orbit-closure collapse for `ℂˣ ↷ ℂ`: `0` lies in the closure of the open
orbit `ℂˣ • 1`, yet `0` does not belong to `ℂˣ • 1`. -/
theorem orbit_closure_collapse_unitsScaling :
    (0 : ℂ) ∈ closure (Set.range fun u : ℂˣ ↦ (u : ℂ) * (1 : ℂ)) ∧
      (0 : ℂ) ∉ Set.range fun u : ℂˣ ↦ (u : ℂ) * (1 : ℂ) := by
  refine ⟨?_, ?_⟩
  · have hR : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by simp [one_div]
    have hC : Tendsto (fun n : ℕ ↦ (((n : ℂ) + 1)⁻¹ : ℂ)) atTop (nhds (0 : ℂ)) := by
      have h0 := (Complex.continuous_ofReal.tendsto 0).comp hR
      refine h0.congr (fun n ↦ ?_) |>.trans (by simp)
      simp
    refine mem_closure_of_tendsto hC (Eventually.of_forall fun n ↦ ?_)
    refine ⟨Units.mk0 (((n : ℂ) + 1)⁻¹)
      (inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)), ?_⟩
    simp
  · rintro ⟨u, hu⟩
    dsimp only at hu
    rw [mul_one] at hu
    exact u.ne_zero hu

end Witnesses

end PaperLib.AlgebraicGeometry.ComplexAnalyticSpace
