module

public import PaperLib.AlgebraicTopology.Operad.Basic
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.CategoryTheory.Localization.Predicate
public import Mathlib.CategoryTheory.MorphismProperty.Retract
public import Mathlib.GroupTheory.GroupAction.FixedPoints
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence

/-!
# Topological $G$-Operads, $N_\infty$-Operads, and the Homotopy Category of $N_\infty$-Operads

This module develops coordinate-free topological symmetric $G$-operads `TopGOperad G` for an
arbitrary group `G`, their category of continuous $G$-equivariant operad morphisms, induced left
$(G \times \Sigma_I)$-actions on each $I$-ary operation space, the category `NInftyOperad G` of
$N_\infty$-operads, levelwise $\Gamma$-fixed-point weak equivalences `weakEquivalences G`
satisfying multiplicativity and the two-out-of-three property, the localized homotopy category
`HoNInftyOperad G`, and Hadamard binary products in both `TopGOperad G` and `NInftyOperad G`.

## Main declarations

- `CategoryTheory.TopGOperad`, `CategoryTheory.TopGOperad.instMulActionProdPermOp`,
  `CategoryTheory.TopGOperad.instContinuousConstSMulProdPermOp`: coordinate-free topological
  symmetric $G$-operads and continuous left $(G \times \Sigma_I)$-actions `(g, σ) • θ :=
  g • O.reindex σ⁻¹ θ`.
- `CategoryTheory.TopGOperad.Hom`, `CategoryTheory.TopGOperad.instCategory`,
  `CategoryTheory.TopGOperad.isoMk`, `CategoryTheory.TopGOperad.forgetToTopOperad`: continuous
  $G$-equivariant operad morphisms, category structure, isomorphism constructor, and faithful
  forgetful functor to `TopOperad`.
- `CategoryTheory.TopGOperad.hadamard`, `CategoryTheory.TopGOperad.hadamardFst`,
  `CategoryTheory.TopGOperad.hadamardSnd`, `CategoryTheory.TopGOperad.hadamardLift`,
  `CategoryTheory.TopGOperad.hadamardDiag`, `CategoryTheory.TopGOperad.hadamardIsLimit`:
  Hadamard binary products and diagonal morphisms in `TopGOperad G`.
- `CategoryTheory.NInftyOperad`, `CategoryTheory.NInftyOperad.instCategory`,
  `CategoryTheory.NInftyOperad.fixedPointsMap`, `CategoryTheory.NInftyOperad.IsWeakEquivalence`,
  `CategoryTheory.NInftyOperad.weakEquivalences`, `CategoryTheory.HoNInftyOperad`,
  `CategoryTheory.hoFunctor`: $N_\infty$-operads, $\Gamma$-fixed-point weak equivalences with
  `IsMultiplicative`, `HasTwoOutOfThreeProperty`, `RespectsIso`, and `IsStableUnderRetracts`,
  and the homotopy category localization `HoNInftyOperad G`.
- `CategoryTheory.NInftyOperad.hadamard`, `CategoryTheory.NInftyOperad.hadamardFst`,
  `CategoryTheory.NInftyOperad.hadamardSnd`, `CategoryTheory.NInftyOperad.hadamardLift`,
  `CategoryTheory.NInftyOperad.hadamardDiag`,
  `CategoryTheory.NInftyOperad.isWeakEquivalence_hadamardDiag`,
  `CategoryTheory.NInftyOperad.isWeakEquivalence_hadamardFst`,
  `CategoryTheory.NInftyOperad.isWeakEquivalence_hadamardSnd`: Hadamard products in
  `NInftyOperad G`, weak equivalence of the diagonal `hadamardDiag O`, and weak equivalence of
  the projections `hadamardFst` and `hadamardSnd` for subsingleton `G`.

## Source correspondence

- Standard equivariant operad framework following A. J. Blumberg and M. A. Hill,
  *Operadic multiplications in equivariant spectra, norms, and transfers*, Adv. Math. 285 (2015),
  Definition 3.7 (`NInftyOperad`, `weakEquivalences`, `HoNInftyOperad`).
-/

@[expose] public section

namespace CategoryTheory

open PaperLib.CategoryTheory

universe u

/-- A single-colored coordinate-free topological symmetric `G`-operad in `Type u` indexed by
arbitrary finite input sets `{I : Type} [Finite I]`, equipping each operation space `Op I` with a
continuous `G`-action commuting with `unit`, `reindex`, and `comp`. -/
structure TopGOperad (G : Type u) [Group G] : Type (u + 1) extends TopOperad.{u} where
  /-- Left `G`-action on each `I`-ary operation space `Op I`. -/
  [mulActionOp : ∀ {I : Type} [Finite I], MulAction G (Op I)]
  /-- Continuity of scalar multiplication by each fixed `g : G` on `Op I`. -/
  [continuousConstSMulOp : ∀ {I : Type} [Finite I], ContinuousConstSMul G (Op I)]
  /-- The unary identity operation `unit` is fixed by `G`. -/
  smul_unit : ∀ g : G, g • unit = unit
  /-- Reindexing along bijections commutes with the `G`-action. -/
  smul_reindex : ∀ {I I' : Type} [Finite I] [Finite I'] (g : G) (e : I' ≃ I) (θ : Op I),
    g • reindex e θ = reindex e (g • θ)
  /-- `G` acts diagonally on simultaneous operadic composition. -/
  smul_comp : ∀ {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)] (g : G) (θ : Op I)
    (φ : ∀ i, Op (J i)), g • comp θ φ = comp (g • θ) (fun i ↦ g • φ i)

attribute [instance] TopGOperad.mulActionOp TopGOperad.continuousConstSMulOp
attribute [simp, grind =] TopGOperad.smul_unit

namespace TopGOperad

section BasicCalculus

variable {G : Type u} [Group G]

/-- Left `(G × Equiv.Perm I)`-action on `O.Op I` defined by `(g, σ) • θ := g • O.reindex σ⁻¹ θ`.
-/
instance instMulActionProdPermOp (O : TopGOperad G) {I : Type} [Finite I] :
    MulAction (G × Equiv.Perm I) (O.Op I) where
  smul p θ := p.1 • O.reindex p.2⁻¹ θ
  one_smul θ := by
    change (1 : G) • O.reindex (1 : Equiv.Perm I)⁻¹ θ = θ
    rw [inv_one, one_smul]
    exact O.reindex_refl θ
  mul_smul p₁ p₂ θ := by
    change (p₁.1 * p₂.1) • O.reindex (p₁.2 * p₂.2)⁻¹ θ =
      p₁.1 • O.reindex p₁.2⁻¹ (p₂.1 • O.reindex p₂.2⁻¹ θ)
    rw [mul_inv_rev]
    have htrans : (p₁.2⁻¹).trans (p₂.2⁻¹) = (p₂.2⁻¹ * p₁.2⁻¹ : Equiv.Perm I) := rfl
    rw [← htrans, O.reindex_trans, mul_smul, O.smul_reindex]

/-- Component evaluation of the `(G × Equiv.Perm I)`-action on `O.Op I`. -/
lemma prod_smul_eq (O : TopGOperad G) {I : Type} [Finite I]
    (p : G × Equiv.Perm I) (θ : O.Op I) :
    p • θ = p.1 • O.reindex p.2⁻¹ θ := rfl

/-- Evaluation of `(g, σ) • θ` on `O.Op I`. -/
@[simp, grind =] lemma prod_mk_smul (O : TopGOperad G) {I : Type} [Finite I]
    (g : G) (σ : Equiv.Perm I) (θ : O.Op I) :
    (g, σ) • θ = g • O.reindex σ⁻¹ θ := rfl

/-- The left `(G × Equiv.Perm I)`-action on `O.Op I` acts by continuous maps. -/
instance instContinuousConstSMulProdPermOp (O : TopGOperad G) {I : Type} [Finite I] :
    ContinuousConstSMul (G × Equiv.Perm I) (O.Op I) where
  continuous_const_smul p :=
    (continuous_const_smul p.1).comp (O.continuous_reindex p.2⁻¹)

end BasicCalculus

section Category

variable {G : Type u} [Group G]

/-- Continuous `G`-equivariant morphisms `O₁ ⟶ O₂` between topological `G`-operads. -/
@[ext]
structure Hom (O₁ O₂ : TopGOperad G) : Type (max 1 u) extends
    toTopOperadHom : TopOperad.Hom O₁.toTopOperad O₂.toTopOperad where
  /-- Equivariance under the `G`-action in every finite arity. -/
  map_smul : ∀ {I : Type} [Finite I] (g : G) (θ : O₁.Op I), app (g • θ) = g • app θ

attribute [simp, grind =] Hom.map_smul

/-- Bundled continuous component map `C(O₁.Op I, O₂.Op I)` of a `TopGOperad` morphism. -/
def Hom.appContinuousMap {O₁ O₂ : TopGOperad G} (f : Hom O₁ O₂) (I : Type) [Finite I] :
    C(O₁.Op I, O₂.Op I) :=
  ⟨f.app (I := I), f.continuous_app⟩

/-- Evaluation of `TopGOperad.Hom.appContinuousMap` agrees with `f.app`. -/
@[simp, grind =] lemma Hom.appContinuousMap_apply {O₁ O₂ : TopGOperad G} (f : Hom O₁ O₂)
    {I : Type} [Finite I] (θ : O₁.Op I) : f.appContinuousMap I θ = f.app θ := rfl

/-- A `TopGOperad` morphism is equivariant for the `(G × Equiv.Perm I)`-action. -/
lemma Hom.map_prod_smul {O₁ O₂ : TopGOperad G} (f : Hom O₁ O₂) {I : Type} [Finite I]
    (g : G) (σ : Equiv.Perm I) (θ : O₁.Op I) :
    f.app ((g, σ) • θ) = (g, σ) • f.app θ := by
  rw [prod_mk_smul, prod_mk_smul, f.map_smul, f.map_reindex]

/-- Category structure on `TopGOperad G` with componentwise identity and composition of continuous
`G`-equivariant operad morphisms. -/
instance instCategory : Category.{max 1 u} (TopGOperad G) where
  Hom := Hom
  id O :=
    { toTopOperadHom := 𝟙 O.toTopOperad
      map_smul := fun _ _ ↦ rfl }
  comp f g :=
    { toTopOperadHom :=
        @CategoryStruct.comp TopOperad.{u} _ _ _ _ f.toTopOperadHom g.toTopOperadHom
      map_smul := fun h θ ↦ (congrArg g.app (f.map_smul h θ)).trans (g.map_smul h (f.app θ)) }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Extensionality for morphisms in `TopGOperad G` via equality on all `I`-ary operations. -/
@[ext] lemma hom_ext {O₁ O₂ : TopGOperad G} {f g : O₁ ⟶ O₂}
    (h : ∀ {I : Type} [Finite I] (θ : O₁.Op I), f.app θ = g.app θ) : f = g :=
  Hom.ext (funext fun _ ↦ funext fun _ ↦ funext fun θ ↦ h θ)

/-- Underlying `TopOperad` morphism of the identity in `TopGOperad G`. -/
@[simp, grind =] lemma id_toTopOperadHom (O : TopGOperad G) :
    (𝟙 O : O ⟶ O).toTopOperadHom = 𝟙 O.toTopOperad := rfl

/-- Underlying `TopOperad` morphism of a composite in `TopGOperad G`. -/
@[simp, grind =] lemma comp_toTopOperadHom {O₁ O₂ O₃ : TopGOperad G} (f : O₁ ⟶ O₂) (g : O₂ ⟶ O₃) :
    (f ≫ g).toTopOperadHom =
      @CategoryStruct.comp TopOperad.{u} _ _ _ _ f.toTopOperadHom g.toTopOperadHom := rfl

/-- Component evaluation of the identity morphism in `TopGOperad G`. -/
@[simp, grind =] lemma id_app (O : TopGOperad G) {I : Type} [Finite I] (θ : O.Op I) :
    (𝟙 O : O ⟶ O).app θ = θ := rfl

/-- Component evaluation of a composite morphism in `TopGOperad G`. -/
@[simp, grind =] lemma comp_app {O₁ O₂ O₃ : TopGOperad G} (f : O₁ ⟶ O₂) (g : O₂ ⟶ O₃)
    {I : Type} [Finite I] (θ : O₁.Op I) : (f ≫ g).app θ = g.app (f.app θ) := rfl

/-- Construct an isomorphism `O₁ ≅ O₂` in `TopGOperad G` from componentwise `G`-equivariant
homeomorphisms `e : O₁.Op I ≃ₜ O₂.Op I` compatible with `unit`, `reindex`, and `comp`. -/
def isoMk {O₁ O₂ : TopGOperad G}
    (e : ∀ {I : Type} [Finite I], O₁.Op I ≃ₜ O₂.Op I)
    (map_unit : e O₁.unit = O₂.unit)
    (map_reindex : ∀ {I I' : Type} [Finite I] [Finite I'] (σ : I' ≃ I) (θ : O₁.Op I),
      e (O₁.reindex σ θ) = O₂.reindex σ (e θ))
    (map_comp : ∀ {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
      (θ : O₁.Op I) (φ : ∀ i, O₁.Op (J i)),
      e (O₁.comp θ φ) = O₂.comp (e θ) (fun i ↦ e (φ i)))
    (map_smul : ∀ {I : Type} [Finite I] (g : G) (θ : O₁.Op I),
      e (g • θ) = g • e θ) : O₁ ≅ O₂ where
  hom :=
    { toTopOperadHom := (TopOperad.isoMk e map_unit map_reindex map_comp).hom
      map_smul := map_smul }
  inv :=
    { toTopOperadHom := (TopOperad.isoMk e map_unit map_reindex map_comp).inv
      map_smul := fun g θ ↦ (e (I := _)).injective <| by
        change e (e.symm (g • θ)) = e (g • e.symm θ)
        rw [e.apply_symm_apply, map_smul, e.apply_symm_apply] }
  hom_inv_id := hom_ext fun {I} _ θ ↦ (e (I := I)).symm_apply_apply θ
  inv_hom_id := hom_ext fun {I} _ θ ↦ (e (I := I)).apply_symm_apply θ

/-- Forward component evaluation of `TopGOperad.isoMk`. -/
@[simp, grind =] lemma isoMk_hom_app {O₁ O₂ : TopGOperad G}
    (e : ∀ {I : Type} [Finite I], O₁.Op I ≃ₜ O₂.Op I) (hu : e O₁.unit = O₂.unit)
    (hr : ∀ {I I' : Type} [Finite I] [Finite I'] (σ : I' ≃ I) (θ : O₁.Op I),
      e (O₁.reindex σ θ) = O₂.reindex σ (e θ))
    (hc : ∀ {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
      (θ : O₁.Op I) (φ : ∀ i, O₁.Op (J i)), e (O₁.comp θ φ) = O₂.comp (e θ) (fun i ↦ e (φ i)))
    (hs : ∀ {I : Type} [Finite I] (g : G) (θ : O₁.Op I), e (g • θ) = g • e θ)
    {I : Type} [Finite I] (θ : O₁.Op I) : (isoMk e hu hr hc hs).hom.app θ = e θ := rfl

/-- Inverse component evaluation of `TopGOperad.isoMk`. -/
@[simp, grind =] lemma isoMk_inv_app {O₁ O₂ : TopGOperad G}
    (e : ∀ {I : Type} [Finite I], O₁.Op I ≃ₜ O₂.Op I) (hu : e O₁.unit = O₂.unit)
    (hr : ∀ {I I' : Type} [Finite I] [Finite I'] (σ : I' ≃ I) (θ : O₁.Op I),
      e (O₁.reindex σ θ) = O₂.reindex σ (e θ))
    (hc : ∀ {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
      (θ : O₁.Op I) (φ : ∀ i, O₁.Op (J i)), e (O₁.comp θ φ) = O₂.comp (e θ) (fun i ↦ e (φ i)))
    (hs : ∀ {I : Type} [Finite I] (g : G) (θ : O₁.Op I), e (g • θ) = g • e θ)
    {I : Type} [Finite I] (θ : O₂.Op I) : (isoMk e hu hr hc hs).inv.app θ = e.symm θ := rfl

/-- Forgetful functor `TopGOperad G ⥤ TopOperad.{u}` forgetting the `G`-action. -/
def forgetToTopOperad : TopGOperad G ⥤ TopOperad.{u} where
  obj O := O.toTopOperad
  map f := f.toTopOperadHom

/-- Definitional unfolding of `TopGOperad.forgetToTopOperad`. -/
lemma forgetToTopOperad_def :
    forgetToTopOperad (G := G) =
      { obj := TopGOperad.toTopOperad, map := Hom.toTopOperadHom } := rfl

/-- Object action of `TopGOperad.forgetToTopOperad`. -/
@[simp, grind =] lemma forgetToTopOperad_obj (O : TopGOperad G) :
    forgetToTopOperad.obj O = O.toTopOperad := rfl

/-- Morphism action of `TopGOperad.forgetToTopOperad`. -/
@[simp, grind =] lemma forgetToTopOperad_map {O₁ O₂ : TopGOperad G} (f : O₁ ⟶ O₂) :
    forgetToTopOperad.map f = f.toTopOperadHom := rfl

/-- The forgetful functor `forgetToTopOperad : TopGOperad G ⥤ TopOperad.{u}` is faithful. -/
instance instFaithfulForgetToTopOperad : (forgetToTopOperad (G := G)).Faithful where
  map_injective h := hom_ext fun θ ↦ congrArg (fun k : TopOperad.Hom _ _ ↦ k.app θ) h

end Category

section Hadamard

variable {G : Type u} [Group G]

/-- Pointwise (Hadamard) binary product of two topological `G`-operads `O₁` and `O₂`, with
componentwise product topology and diagonal `G`-action on `O₁.Op I × O₂.Op I`. -/
def hadamard (O₁ O₂ : TopGOperad G) : TopGOperad G where
  toTopOperad := TopOperad.hadamard O₁.toTopOperad O₂.toTopOperad
  mulActionOp {I} _ := @Prod.mulAction G (O₁.Op I) (O₂.Op I) _ _ _
  continuousConstSMulOp {I} _ :=
    @Prod.continuousConstSMul G (O₁.Op I) (O₂.Op I) _ _ _ _ _ _
  smul_unit g := Prod.ext (O₁.smul_unit g) (O₂.smul_unit g)
  smul_reindex g e θ := Prod.ext (O₁.smul_reindex g e θ.1) (O₂.smul_reindex g e θ.2)
  smul_comp g θ φ :=
    Prod.ext (O₁.smul_comp g θ.1 fun i ↦ (φ i).1) (O₂.smul_comp g θ.2 fun i ↦ (φ i).2)

/-- Underlying topological operad of `TopGOperad.hadamard O₁ O₂`. -/
@[simp, grind =] lemma hadamard_toTopOperad (O₁ O₂ : TopGOperad G) :
    (hadamard O₁ O₂).toTopOperad = TopOperad.hadamard O₁.toTopOperad O₂.toTopOperad := rfl

/-- Arity space of `TopGOperad.hadamard O₁ O₂` at input set `I`. -/
lemma hadamard_op (O₁ O₂ : TopGOperad G) (I : Type) [Finite I] :
    (hadamard O₁ O₂).Op I = (O₁.Op I × O₂.Op I) := rfl

/-- Operadic unit of `TopGOperad.hadamard O₁ O₂`. -/
@[simp, grind =] lemma hadamard_unit (O₁ O₂ : TopGOperad G) :
    (hadamard O₁ O₂).unit = (O₁.unit, O₂.unit) := rfl

/-- Reindexing in `TopGOperad.hadamard O₁ O₂` acts componentwise. -/
lemma hadamard_reindex (O₁ O₂ : TopGOperad G) {I I' : Type} [Finite I] [Finite I']
    (e : I' ≃ I) (θ : (hadamard O₁ O₂).Op I) :
    (hadamard O₁ O₂).reindex e θ = (O₁.reindex e θ.1, O₂.reindex e θ.2) := rfl

/-- Simultaneous composition in `TopGOperad.hadamard O₁ O₂` acts componentwise. -/
lemma hadamard_comp (O₁ O₂ : TopGOperad G) {I : Type} [Finite I]
    {J : I → Type} [∀ i, Finite (J i)]
    (θ : (hadamard O₁ O₂).Op I) (φ : ∀ i, (hadamard O₁ O₂).Op (J i)) :
    (hadamard O₁ O₂).comp θ φ =
      (O₁.comp θ.1 (fun i ↦ (φ i).1), O₂.comp θ.2 (fun i ↦ (φ i).2)) := rfl

/-- The `G`-action on `TopGOperad.hadamard O₁ O₂` acts componentwise. -/
@[simp, grind =] lemma hadamard_smul (O₁ O₂ : TopGOperad G) {I : Type} [Finite I]
    (g : G) (θ : (hadamard O₁ O₂).Op I) :
    g • θ = (g • θ.1, g • θ.2) := rfl

/-- First projection morphism `hadamard O₁ O₂ ⟶ O₁` in `TopGOperad G`. -/
def hadamardFst (O₁ O₂ : TopGOperad G) : hadamard O₁ O₂ ⟶ O₁ where
  toTopOperadHom := TopOperad.hadamardFst O₁.toTopOperad O₂.toTopOperad
  map_smul _ _ := rfl

/-- Component evaluation of `TopGOperad.hadamardFst O₁ O₂`. -/
@[simp, grind =] lemma hadamardFst_app (O₁ O₂ : TopGOperad G) {I : Type} [Finite I]
    (θ : (hadamard O₁ O₂).Op I) : (hadamardFst O₁ O₂).app θ = θ.1 := rfl

/-- Second projection morphism `hadamard O₁ O₂ ⟶ O₂` in `TopGOperad G`. -/
def hadamardSnd (O₁ O₂ : TopGOperad G) : hadamard O₁ O₂ ⟶ O₂ where
  toTopOperadHom := TopOperad.hadamardSnd O₁.toTopOperad O₂.toTopOperad
  map_smul _ _ := rfl

/-- Component evaluation of `TopGOperad.hadamardSnd O₁ O₂`. -/
@[simp, grind =] lemma hadamardSnd_app (O₁ O₂ : TopGOperad G) {I : Type} [Finite I]
    (θ : (hadamard O₁ O₂).Op I) : (hadamardSnd O₁ O₂).app θ = θ.2 := rfl

/-- Universal pairing morphism `Q ⟶ hadamard O₁ O₂` in `TopGOperad G`. -/
def hadamardLift {Q O₁ O₂ : TopGOperad G} (f₁ : Q ⟶ O₁) (f₂ : Q ⟶ O₂) :
    Q ⟶ hadamard O₁ O₂ where
  toTopOperadHom := TopOperad.hadamardLift f₁.toTopOperadHom f₂.toTopOperadHom
  map_smul g θ := Prod.ext (f₁.map_smul g θ) (f₂.map_smul g θ)

/-- Component evaluation of `TopGOperad.hadamardLift f₁ f₂`. -/
@[simp, grind =] lemma hadamardLift_app {Q O₁ O₂ : TopGOperad G} (f₁ : Q ⟶ O₁) (f₂ : Q ⟶ O₂)
    {I : Type} [Finite I] (θ : Q.Op I) :
    (hadamardLift f₁ f₂).app θ = (f₁.app θ, f₂.app θ) := rfl

/-- Composing `TopGOperad.hadamardLift f₁ f₂` with `hadamardFst` recovers `f₁`. -/
@[simp, grind =] lemma hadamardLift_fst {Q O₁ O₂ : TopGOperad G} (f₁ : Q ⟶ O₁) (f₂ : Q ⟶ O₂) :
    hadamardLift f₁ f₂ ≫ hadamardFst O₁ O₂ = f₁ := by ext; rfl

/-- Composing `TopGOperad.hadamardLift f₁ f₂` with `hadamardSnd` recovers `f₂`. -/
@[simp, grind =] lemma hadamardLift_snd {Q O₁ O₂ : TopGOperad G} (f₁ : Q ⟶ O₁) (f₂ : Q ⟶ O₂) :
    hadamardLift f₁ f₂ ≫ hadamardSnd O₁ O₂ = f₂ := by ext; rfl

/-- Diagonal morphism `O ⟶ hadamard O O` in `TopGOperad G`. -/
def hadamardDiag (O : TopGOperad G) : O ⟶ hadamard O O :=
  hadamardLift (𝟙 O) (𝟙 O)

/-- Component evaluation of `TopGOperad.hadamardDiag O`. -/
@[simp, grind =] lemma hadamardDiag_app (O : TopGOperad G) {I : Type} [Finite I] (θ : O.Op I) :
    (hadamardDiag O).app θ = (θ, θ) := rfl

/-- Morphisms into `TopGOperad.hadamard O₁ O₂` are determined by their two projections. -/
lemma hom_ext_hadamard {Q O₁ O₂ : TopGOperad G} {f g : Q ⟶ hadamard O₁ O₂}
    (h₁ : f ≫ hadamardFst O₁ O₂ = g ≫ hadamardFst O₁ O₂)
    (h₂ : f ≫ hadamardSnd O₁ O₂ = g ≫ hadamardSnd O₁ O₂) : f = g :=
  hom_ext fun θ ↦ congrArg (fun k : TopOperad.Hom _ _ ↦ k.app θ)
    (TopOperad.hom_ext_hadamard (congrArg Hom.toTopOperadHom h₁) (congrArg Hom.toTopOperadHom h₂))

/-- The Hadamard product `TopGOperad.hadamard O₁ O₂` is a categorical binary product in
`TopGOperad G`. -/
def hadamardIsLimit (O₁ O₂ : TopGOperad G) :
    Limits.IsLimit (Limits.BinaryFan.mk (hadamardFst O₁ O₂) (hadamardSnd O₁ O₂)) :=
  Limits.BinaryFan.IsLimit.mk _ (fun f₁ f₂ ↦ hadamardLift f₁ f₂)
    (fun f₁ f₂ ↦ hadamardLift_fst f₁ f₂)
    (fun f₁ f₂ ↦ hadamardLift_snd f₁ f₂)
    fun f₁ f₂ _ hm₁ hm₂ ↦ hom_ext_hadamard
      (hm₁.trans (hadamardLift_fst f₁ f₂).symm)
      (hm₂.trans (hadamardLift_snd f₁ f₂).symm)

/-- The category `TopGOperad G` has all binary products, realized by `TopGOperad.hadamard`. -/
instance instHasBinaryProducts : Limits.HasBinaryProducts (TopGOperad G) :=
  have : ∀ O₁ O₂ : TopGOperad G, Limits.HasBinaryProduct O₁ O₂ := fun O₁ O₂ ↦
    Limits.HasLimit.mk ⟨_, hadamardIsLimit O₁ O₂⟩
  Limits.hasBinaryProducts_of_hasLimit_pair (TopGOperad G)

end Hadamard

end TopGOperad

/-- An `N_∞`-operad for a group `G`: a topological symmetric `G`-operad with free symmetric group
actions in every arity, empty or contractible `Γ`-fixed-point spaces for every subgroup
`Γ ≤ G × Equiv.Perm I`, and nonempty `G`-fixed operations in every finite arity. -/
structure NInftyOperad (G : Type u) [Group G] : Type (u + 1) where
  /-- The underlying topological `G`-operad. -/
  toTopGOperad : TopGOperad G
  /-- Freeness of the symmetric group action in every finite arity. -/
  isFreeSymmetric : toTopGOperad.toTopOperad.IsFreeSymmetric
  /-- Every subgroup `Γ ≤ G × Equiv.Perm I` has empty or contractible `Γ`-fixed points. -/
  empty_or_contractible_fixedPoints : ∀ {I : Type} [Finite I]
    (Γ : Subgroup (G × Equiv.Perm I)),
    IsEmpty (MulAction.fixedPoints Γ (toTopGOperad.Op I)) ∨
      ContractibleSpace (MulAction.fixedPoints Γ (toTopGOperad.Op I))
  /-- Every finite arity space contains at least one `G`-fixed operation. -/
  nonempty_fixedPoints_group : ∀ {I : Type} [Finite I],
    Nonempty (MulAction.fixedPoints G (toTopGOperad.Op I))

namespace NInftyOperad

section Category

variable {G : Type u} [Group G]

/-- Coercion from an `N_∞`-operad to its underlying topological `G`-operad. -/
instance instCoeTopGOperad : CoeOut (NInftyOperad G) (TopGOperad G) :=
  ⟨NInftyOperad.toTopGOperad⟩

/-- The `I`-ary operation space of an `N_∞`-operad `O`. -/
abbrev Op (O : NInftyOperad G) (I : Type) [Finite I] : Type u :=
  O.toTopGOperad.Op I

/-- Category structure on `NInftyOperad G`, with morphisms given by `TopGOperad.Hom`. -/
instance instCategory : Category.{max 1 u} (NInftyOperad G) where
  Hom O₁ O₂ := TopGOperad.Hom O₁.toTopGOperad O₂.toTopGOperad
  id O := 𝟙 O.toTopGOperad
  comp f g := @CategoryStruct.comp (TopGOperad G) _ _ _ _ f g
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Extensionality for morphisms in `NInftyOperad G` via equality on all `I`-ary operations. -/
@[ext] lemma hom_ext {O₁ O₂ : NInftyOperad G} {f g : O₁ ⟶ O₂}
    (h : ∀ {I : Type} [Finite I] (θ : O₁.Op I), f.app θ = g.app θ) : f = g :=
  TopGOperad.hom_ext h

/-- Component evaluation of the identity morphism in `NInftyOperad G`. -/
@[simp, grind =] lemma id_app (O : NInftyOperad G) {I : Type} [Finite I] (θ : O.Op I) :
    (𝟙 O : O ⟶ O).app θ = θ := rfl

/-- Component evaluation of a composite morphism in `NInftyOperad G`. -/
@[simp, grind =] lemma comp_app {O₁ O₂ O₃ : NInftyOperad G} (f : O₁ ⟶ O₂) (g : O₂ ⟶ O₃)
    {I : Type} [Finite I] (θ : O₁.Op I) : (f ≫ g).app θ = g.app (f.app θ) := rfl

/-- Full and faithful forgetful functor `NInftyOperad G ⥤ TopGOperad G`. -/
def forgetToTopGOperad : NInftyOperad G ⥤ TopGOperad G where
  obj O := O.toTopGOperad
  map f := f

/-- Object action of `NInftyOperad.forgetToTopGOperad`. -/
@[simp, grind =] lemma forgetToTopGOperad_obj (O : NInftyOperad G) :
    forgetToTopGOperad.obj O = O.toTopGOperad := rfl

/-- Morphism action of `NInftyOperad.forgetToTopGOperad`. -/
@[simp, grind =] lemma forgetToTopGOperad_map {O₁ O₂ : NInftyOperad G} (f : O₁ ⟶ O₂) :
    forgetToTopGOperad.map f = f := rfl

/-- The forgetful functor `NInftyOperad.forgetToTopGOperad` is faithful. -/
instance instFaithfulForgetToTopGOperad : (forgetToTopGOperad (G := G)).Faithful where
  map_injective h := h

/-- The forgetful functor `NInftyOperad.forgetToTopGOperad` is full. -/
instance instFullForgetToTopGOperad : (forgetToTopGOperad (G := G)).Full where
  map_surjective f := ⟨f, rfl⟩

end Category

section WeakEquivalences

section MorphismPredicates

variable {G : Type u} [Group G]

/-- Continuous map on `Γ`-fixed-point subspaces induced by a morphism `f : O₁ ⟶ O₂` of
`N_∞`-operads for `Γ : Subgroup (G × Equiv.Perm I)`. -/
def fixedPointsMap {O₁ O₂ : NInftyOperad G} (f : O₁ ⟶ O₂) (I : Type) [Finite I]
    (Γ : Subgroup (G × Equiv.Perm I)) :
    C(MulAction.fixedPoints Γ (O₁.Op I), MulAction.fixedPoints Γ (O₂.Op I)) where
  toFun θ := ⟨f.app θ.1, fun γ ↦ by
    have hγ := θ.2 γ
    change γ.1 • f.app θ.1 = f.app θ.1
    rw [← f.map_prod_smul γ.1.1 γ.1.2 θ.1]
    exact congrArg f.app hγ⟩
  continuous_toFun := (f.continuous_app.comp continuous_subtype_val).subtype_mk _

/-- Underlying element of `fixedPointsMap f I Γ θ` in `O₂.Op I`. -/
@[simp, grind =] lemma fixedPointsMap_coe {O₁ O₂ : NInftyOperad G} (f : O₁ ⟶ O₂)
    (I : Type) [Finite I] (Γ : Subgroup (G × Equiv.Perm I))
    (θ : MulAction.fixedPoints Γ (O₁.Op I)) :
    (fixedPointsMap f I Γ θ : O₂.Op I) = f.app (θ : O₁.Op I) := rfl

/-- `fixedPointsMap` sends the identity morphism to `ContinuousMap.id`. -/
@[simp, grind =] lemma fixedPointsMap_id (O : NInftyOperad G) (I : Type) [Finite I]
    (Γ : Subgroup (G × Equiv.Perm I)) :
    fixedPointsMap (𝟙 O) I Γ = ContinuousMap.id _ := by
  ext θ; rfl

/-- `fixedPointsMap` preserves composition of morphisms in `NInftyOperad G`. -/
@[simp, grind =] lemma fixedPointsMap_comp {O₁ O₂ O₃ : NInftyOperad G}
    (f : O₁ ⟶ O₂) (g : O₂ ⟶ O₃) (I : Type) [Finite I]
    (Γ : Subgroup (G × Equiv.Perm I)) :
    fixedPointsMap (f ≫ g) I Γ = (fixedPointsMap g I Γ).comp (fixedPointsMap f I Γ) := by
  ext θ; rfl

private lemma isWeakHomotopyEquivalence_of_isEmpty {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [IsEmpty X] [IsEmpty Y] (f : C(X, Y)) :
    f.IsWeakHomotopyEquivalence :=
  ⟨fun y ↦ IsEmpty.elim ‹IsEmpty Y› y, fun _ x ↦ IsEmpty.elim ‹IsEmpty X› x⟩

/-- A morphism `f : O₁ ⟶ O₂` of `N_∞`-operads is a weak equivalence if `fixedPointsMap f I Γ`
is a weak homotopy equivalence for every finite set `I` and subgroup `Γ ≤ G × Equiv.Perm I`. -/
def IsWeakEquivalence {O₁ O₂ : NInftyOperad G} (f : O₁ ⟶ O₂) : Prop :=
  ∀ {I : Type} [Finite I] (Γ : Subgroup (G × Equiv.Perm I)),
    ContinuousMap.IsWeakHomotopyEquivalence (fixedPointsMap f I Γ)

/-- Definitional characterization of `NInftyOperad.IsWeakEquivalence`. -/
lemma isWeakEquivalence_def {O₁ O₂ : NInftyOperad G} (f : O₁ ⟶ O₂) :
    IsWeakEquivalence f ↔ ∀ {I : Type} [Finite I] (Γ : Subgroup (G × Equiv.Perm I)),
      ContinuousMap.IsWeakHomotopyEquivalence (fixedPointsMap f I Γ) := Iff.rfl

/-- Identity morphisms are weak equivalences of `N_∞`-operads. -/
theorem IsWeakEquivalence.id (O : NInftyOperad G) : IsWeakEquivalence (𝟙 O) := fun {I} _ Γ ↦ by
  rw [fixedPointsMap_id]
  exact ContinuousMap.IsWeakHomotopyEquivalence.id

/-- Composition of weak equivalences of `N_∞`-operads is a weak equivalence. -/
theorem IsWeakEquivalence.comp {O₁ O₂ O₃ : NInftyOperad G} {f : O₁ ⟶ O₂} {g : O₂ ⟶ O₃}
    (hf : IsWeakEquivalence f) (hg : IsWeakEquivalence g) :
    IsWeakEquivalence (f ≫ g) := fun {I} _ Γ ↦ by
  rw [fixedPointsMap_comp]
  exact (hg Γ).comp (hf Γ)

/-- Left cancellation (two-out-of-three) for weak equivalences of `N_∞`-operads. -/
theorem IsWeakEquivalence.of_postcomp {O₁ O₂ O₃ : NInftyOperad G} {f : O₁ ⟶ O₂} {g : O₂ ⟶ O₃}
    (hg : IsWeakEquivalence g) (hfg : IsWeakEquivalence (f ≫ g)) :
    IsWeakEquivalence f := fun {I} _ Γ ↦
  (hg Γ).of_postcomp (fixedPointsMap_comp f g I Γ ▸ hfg Γ)

/-- Right cancellation (two-out-of-three) for weak equivalences of `N_∞`-operads. -/
theorem IsWeakEquivalence.of_precomp {O₁ O₂ O₃ : NInftyOperad G} {f : O₁ ⟶ O₂} {g : O₂ ⟶ O₃}
    (hf : IsWeakEquivalence f) (hfg : IsWeakEquivalence (f ≫ g)) :
    IsWeakEquivalence g := fun {I} _ Γ ↦
  (hf Γ).of_precomp (fixedPointsMap_comp f g I Γ ▸ hfg Γ)

/-- Isomorphisms in `NInftyOperad G` are weak equivalences. -/
theorem IsWeakEquivalence.of_isIso {O₁ O₂ : NInftyOperad G} (f : O₁ ⟶ O₂) [IsIso f] :
    IsWeakEquivalence f := fun {I} _ Γ ↦ by
  let e : MulAction.fixedPoints Γ (O₁.Op I) ≃ₜ MulAction.fixedPoints Γ (O₂.Op I) :=
    { toFun := fixedPointsMap f I Γ
      invFun := fixedPointsMap (inv f) I Γ
      left_inv := fun θ ↦ by
        rw [← ContinuousMap.comp_apply, ← fixedPointsMap_comp, IsIso.hom_inv_id,
          fixedPointsMap_id, ContinuousMap.id_apply]
      right_inv := fun θ ↦ by
        rw [← ContinuousMap.comp_apply, ← fixedPointsMap_comp, IsIso.inv_hom_id,
          fixedPointsMap_id, ContinuousMap.id_apply]
      continuous_toFun := (fixedPointsMap f I Γ).continuous
      continuous_invFun := (fixedPointsMap (inv f) I Γ).continuous }
  exact e.toHomotopyEquiv.isWeakHomotopyEquivalence

end MorphismPredicates

/-- The class of weak equivalences in `NInftyOperad G` as a `MorphismProperty`. -/
def weakEquivalences (G : Type u) [Group G] : MorphismProperty (NInftyOperad G) :=
  fun _ _ f ↦ IsWeakEquivalence f

/-- Membership characterization for `NInftyOperad.weakEquivalences`. -/
@[simp, grind =] lemma mem_weakEquivalences_iff {G : Type u} [Group G]
    {O₁ O₂ : NInftyOperad G} (f : O₁ ⟶ O₂) :
    weakEquivalences G f ↔ IsWeakEquivalence f := Iff.rfl

/-- `weakEquivalences G` is closed under composition and satisfies two-out-of-three. -/
instance instHasTwoOutOfThreePropertyWeakEquivalences {G : Type u} [Group G] :
    (weakEquivalences G).HasTwoOutOfThreeProperty where
  comp_mem _ _ hf hg := hf.comp hg
  of_postcomp _ _ hg hfg := hg.of_postcomp hfg
  of_precomp _ _ hf hfg := hf.of_precomp hfg

/-- `weakEquivalences G` contains identities and is stable under composition. -/
instance instIsMultiplicativeWeakEquivalences {G : Type u} [Group G] :
    (weakEquivalences G).IsMultiplicative where
  id_mem := IsWeakEquivalence.id
  comp_mem _ _ hf hg := hf.comp hg

/-- `weakEquivalences G` respects isomorphisms in `NInftyOperad G`. -/
instance instRespectsIsoWeakEquivalences {G : Type u} [Group G] :
    (weakEquivalences G).RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ f (_ : IsIso f) ↦
    IsWeakEquivalence.of_isIso f

/-- `weakEquivalences G` is stable under retracts in the arrow category. -/
instance instIsStableUnderRetractsWeakEquivalences {G : Type u} [Group G] :
    MorphismProperty.IsStableUnderRetracts (weakEquivalences G) where
  of_retract {X Y Z W f g} h hg {I} _ Γ :=
    (hg Γ).of_retract (fixedPointsMap h.i.left I Γ) (fixedPointsMap h.r.left I Γ)
      (fixedPointsMap h.i.right I Γ) (fixedPointsMap h.r.right I Γ)
      (by rw [← fixedPointsMap_comp, h.retract_left]; ext; rfl)
      (by rw [← fixedPointsMap_comp, h.retract_right]; ext; rfl)
      (by rw [← fixedPointsMap_comp, ← fixedPointsMap_comp, h.i_w])
      (by rw [← fixedPointsMap_comp, ← fixedPointsMap_comp, h.r_w])

end WeakEquivalences

end NInftyOperad

/-- The homotopy category `HoNInftyOperad G` obtained by localizing `NInftyOperad G` at the
levelwise `Γ`-fixed-point weak equivalences `NInftyOperad.weakEquivalences G`. -/
abbrev HoNInftyOperad (G : Type u) [Group G] : Type (u + 1) :=
  (NInftyOperad.weakEquivalences G).Localization

/-- Canonical localization functor `NInftyOperad G ⥤ HoNInftyOperad G` inverting weak
equivalences. -/
noncomputable def hoFunctor (G : Type u) [Group G] :
    NInftyOperad G ⥤ HoNInftyOperad G :=
  (NInftyOperad.weakEquivalences G).Q

/-- Definitional unfolding of `hoFunctor`. -/
lemma hoFunctor_def (G : Type u) [Group G] :
    hoFunctor G = (NInftyOperad.weakEquivalences G).Q := rfl

/-- `hoFunctor G` is a localization functor for `NInftyOperad.weakEquivalences G`. -/
instance instIsLocalizationHoFunctor (G : Type u) [Group G] :
    (hoFunctor G).IsLocalization (NInftyOperad.weakEquivalences G) :=
  inferInstanceAs ((NInftyOperad.weakEquivalences G).Q.IsLocalization _)

/-- Every weak equivalence of `N_∞`-operads becomes an isomorphism in `HoNInftyOperad G`. -/
theorem isIso_hoFunctor_map_of_isWeakEquivalence {G : Type u} [Group G]
    {O₁ O₂ : NInftyOperad G} {f : O₁ ⟶ O₂} (hf : NInftyOperad.IsWeakEquivalence f) :
    IsIso ((hoFunctor G).map f) :=
  (NInftyOperad.weakEquivalences G).Q_inverts f hf

namespace NInftyOperad

section Hadamard

variable {G : Type u} [Group G]

/-- Characterization of `Γ`-fixed points in a Hadamard product of topological `G`-operads. -/
theorem prod_fixedPoints_mem_iff {O₁ O₂ : TopGOperad G} {I : Type} [Finite I]
    (Γ : Subgroup (G × Equiv.Perm I)) (θ : (TopGOperad.hadamard O₁ O₂).Op I) :
    θ ∈ MulAction.fixedPoints Γ ((TopGOperad.hadamard O₁ O₂).Op I) ↔
      θ.1 ∈ MulAction.fixedPoints Γ (O₁.Op I) ∧ θ.2 ∈ MulAction.fixedPoints Γ (O₂.Op I) := by
  refine ⟨fun h ↦ ⟨fun γ ↦ ?_, fun γ ↦ ?_⟩, fun ⟨h₁, h₂⟩ γ ↦ ?_⟩
  · have hfst := congrArg _root_.Prod.fst (h γ)
    rw [Subgroup.smul_def, TopGOperad.prod_smul_eq] at hfst ⊢
    exact hfst
  · have hsnd := congrArg _root_.Prod.snd (h γ)
    rw [Subgroup.smul_def, TopGOperad.prod_smul_eq] at hsnd ⊢
    exact hsnd
  · exact _root_.Prod.ext (h₁ γ) (h₂ γ)

/-- Canonical homeomorphism identifying the `Γ`-fixed points of `TopGOperad.hadamard O₁ O₂` with
the product of the `Γ`-fixed points of `O₁` and `O₂`. -/
def hadamardTopGFixedPointsHomeomorph (O₁ O₂ : TopGOperad G) (I : Type) [Finite I]
    (Γ : Subgroup (G × Equiv.Perm I)) :
    MulAction.fixedPoints Γ ((TopGOperad.hadamard O₁ O₂).Op I) ≃ₜ
      MulAction.fixedPoints Γ (O₁.Op I) × MulAction.fixedPoints Γ (O₂.Op I) where
  toFun θ :=
    (⟨θ.1.1, ((prod_fixedPoints_mem_iff Γ θ.1).mp θ.2).1⟩,
     ⟨θ.1.2, ((prod_fixedPoints_mem_iff Γ θ.1).mp θ.2).2⟩)
  invFun p := ⟨(p.1.1, p.2.1), (prod_fixedPoints_mem_iff Γ (p.1.1, p.2.1)).mpr ⟨p.1.2, p.2.2⟩⟩
  left_inv θ := Subtype.ext (_root_.Prod.ext rfl rfl)
  right_inv p := _root_.Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  continuous_toFun := by
    have hc : Continuous (fun θ : MulAction.fixedPoints Γ ((TopGOperad.hadamard O₁ O₂).Op I) ↦
        (θ.1 : O₁.Op I × O₂.Op I)) := continuous_subtype_val
    exact ((continuous_fst.comp hc).subtype_mk _).prodMk ((continuous_snd.comp hc).subtype_mk _)
  continuous_invFun := by
    have hc : Continuous (fun p : MulAction.fixedPoints Γ (O₁.Op I) ×
        MulAction.fixedPoints Γ (O₂.Op I) ↦ ((p.1.1, p.2.1) :
          (TopGOperad.hadamard O₁ O₂).Op I)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)
    exact hc.subtype_mk _

/-- Pointwise (Hadamard) binary product of two `N_∞`-operads `O₁` and `O₂`. -/
def hadamard (O₁ O₂ : NInftyOperad G) : NInftyOperad G where
  toTopGOperad := TopGOperad.hadamard O₁.toTopGOperad O₂.toTopGOperad
  isFreeSymmetric := ⟨fun σ θ hσ ↦
    O₁.isFreeSymmetric.eq_one_of_reindex_eq σ θ.1 (congrArg _root_.Prod.fst hσ)⟩
  empty_or_contractible_fixedPoints {I} _ Γ := by
    let e := hadamardTopGFixedPointsHomeomorph O₁.toTopGOperad O₂.toTopGOperad I Γ
    rcases O₁.empty_or_contractible_fixedPoints Γ with h₁ | h₁
    · exact Or.inl ⟨fun x ↦ h₁.false (e x).1⟩
    · rcases O₂.empty_or_contractible_fixedPoints Γ with h₂ | h₂
      · exact Or.inl ⟨fun x ↦ h₂.false (e x).2⟩
      · exact Or.inr (e.contractibleSpace_iff.mpr inferInstance)
  nonempty_fixedPoints_group {I} _ := by
    obtain ⟨θ₁, h₁⟩ := O₁.nonempty_fixedPoints_group (I := I)
    obtain ⟨θ₂, h₂⟩ := O₂.nonempty_fixedPoints_group (I := I)
    exact ⟨⟨(θ₁, θ₂), fun g ↦ _root_.Prod.ext (h₁ g) (h₂ g)⟩⟩

/-- Underlying topological `G`-operad of `NInftyOperad.hadamard O₁ O₂`. -/
@[simp, grind =] lemma hadamard_toTopGOperad (O₁ O₂ : NInftyOperad G) :
    (hadamard O₁ O₂).toTopGOperad = TopGOperad.hadamard O₁.toTopGOperad O₂.toTopGOperad := rfl

/-- Arity space of `NInftyOperad.hadamard O₁ O₂` at input set `I`. -/
lemma hadamard_op (O₁ O₂ : NInftyOperad G) (I : Type) [Finite I] :
    (hadamard O₁ O₂).Op I = (O₁.Op I × O₂.Op I) := rfl

/-- Canonical homeomorphism identifying the `Γ`-fixed points of `NInftyOperad.hadamard O₁ O₂`
with the product of the `Γ`-fixed points of `O₁` and `O₂`. -/
def hadamardFixedPointsHomeomorph (O₁ O₂ : NInftyOperad G) (I : Type) [Finite I]
    (Γ : Subgroup (G × Equiv.Perm I)) :
    MulAction.fixedPoints Γ ((hadamard O₁ O₂).Op I) ≃ₜ
      MulAction.fixedPoints Γ (O₁.Op I) × MulAction.fixedPoints Γ (O₂.Op I) :=
  hadamardTopGFixedPointsHomeomorph O₁.toTopGOperad O₂.toTopGOperad I Γ

/-- First projection morphism `hadamard O₁ O₂ ⟶ O₁` in `NInftyOperad G`. -/
def hadamardFst (O₁ O₂ : NInftyOperad G) : hadamard O₁ O₂ ⟶ O₁ :=
  TopGOperad.hadamardFst O₁.toTopGOperad O₂.toTopGOperad

/-- Second projection morphism `hadamard O₁ O₂ ⟶ O₂` in `NInftyOperad G`. -/
def hadamardSnd (O₁ O₂ : NInftyOperad G) : hadamard O₁ O₂ ⟶ O₂ :=
  TopGOperad.hadamardSnd O₁.toTopGOperad O₂.toTopGOperad

/-- Universal pairing morphism `Q ⟶ hadamard O₁ O₂` in `NInftyOperad G`. -/
def hadamardLift {Q O₁ O₂ : NInftyOperad G} (f₁ : Q ⟶ O₁) (f₂ : Q ⟶ O₂) :
    Q ⟶ hadamard O₁ O₂ :=
  TopGOperad.hadamardLift f₁ f₂

/-- Diagonal morphism `O ⟶ hadamard O O` in `NInftyOperad G`. -/
def hadamardDiag (O : NInftyOperad G) : O ⟶ hadamard O O :=
  TopGOperad.hadamardDiag O.toTopGOperad

/-- Composing `NInftyOperad.hadamardLift f₁ f₂` with `hadamardFst` recovers `f₁`. -/
@[simp, grind =] lemma hadamardLift_fst {Q O₁ O₂ : NInftyOperad G} (f₁ : Q ⟶ O₁) (f₂ : Q ⟶ O₂) :
    hadamardLift f₁ f₂ ≫ hadamardFst O₁ O₂ = f₁ :=
  TopGOperad.hadamardLift_fst f₁ f₂

/-- Composing `NInftyOperad.hadamardLift f₁ f₂` with `hadamardSnd` recovers `f₂`. -/
@[simp, grind =] lemma hadamardLift_snd {Q O₁ O₂ : NInftyOperad G} (f₁ : Q ⟶ O₁) (f₂ : Q ⟶ O₂) :
    hadamardLift f₁ f₂ ≫ hadamardSnd O₁ O₂ = f₂ :=
  TopGOperad.hadamardLift_snd f₁ f₂

/-- Morphisms into `NInftyOperad.hadamard O₁ O₂` are determined by their two projections. -/
lemma hom_ext_hadamard {Q O₁ O₂ : NInftyOperad G} {f g : Q ⟶ hadamard O₁ O₂}
    (h₁ : f ≫ hadamardFst O₁ O₂ = g ≫ hadamardFst O₁ O₂)
    (h₂ : f ≫ hadamardSnd O₁ O₂ = g ≫ hadamardSnd O₁ O₂) : f = g :=
  TopGOperad.hom_ext_hadamard h₁ h₂

/-- The Hadamard product `NInftyOperad.hadamard O₁ O₂` is a categorical binary product in
`NInftyOperad G`. -/
def hadamardIsLimit (O₁ O₂ : NInftyOperad G) :
    Limits.IsLimit (Limits.BinaryFan.mk (hadamardFst O₁ O₂) (hadamardSnd O₁ O₂)) :=
  Limits.BinaryFan.IsLimit.mk _ (fun f₁ f₂ ↦ hadamardLift f₁ f₂)
    (fun f₁ f₂ ↦ hadamardLift_fst f₁ f₂)
    (fun f₁ f₂ ↦ hadamardLift_snd f₁ f₂)
    fun f₁ f₂ _ hm₁ hm₂ ↦ hom_ext_hadamard
      (hm₁.trans (hadamardLift_fst f₁ f₂).symm)
      (hm₂.trans (hadamardLift_snd f₁ f₂).symm)

/-- The category `NInftyOperad G` has all binary products, realized by `NInftyOperad.hadamard`. -/
instance instHasBinaryProducts : Limits.HasBinaryProducts (NInftyOperad G) :=
  have : ∀ O₁ O₂ : NInftyOperad G, Limits.HasBinaryProduct O₁ O₂ := fun O₁ O₂ ↦
    Limits.HasLimit.mk ⟨_, hadamardIsLimit O₁ O₂⟩
  Limits.hasBinaryProducts_of_hasLimit_pair (NInftyOperad G)

/-- The diagonal morphism `hadamardDiag O : O ⟶ hadamard O O` is always a weak equivalence of
`N_∞`-operads because each `Γ`-fixed-point space `O(I)^Γ` is either empty or contractible. -/
theorem isWeakEquivalence_hadamardDiag (O : NInftyOperad G) :
    IsWeakEquivalence (hadamardDiag O) := fun {I} _ Γ ↦ by
  let e := hadamardFixedPointsHomeomorph O O I Γ
  rcases O.empty_or_contractible_fixedPoints Γ with hemp | hcontr
  · have : IsEmpty (MulAction.fixedPoints Γ ((hadamard O O).Op I)) := ⟨fun x ↦ hemp.false (e x).1⟩
    exact isWeakHomotopyEquivalence_of_isEmpty _
  · have : ContractibleSpace (MulAction.fixedPoints Γ ((hadamard O O).Op I)) :=
      e.contractibleSpace_iff.mpr inferInstance
    exact ContinuousMap.isWeakHomotopyEquivalence_of_contractibleSpace _

private lemma isEmpty_fixedPoints_of_subsingleton_of_exists_snd_ne_one
    [Subsingleton G] (O : NInftyOperad G) {I : Type} [Finite I]
    {Γ : Subgroup (G × Equiv.Perm I)} (hγ : ∃ γ ∈ Γ, γ.2 ≠ 1) :
    IsEmpty (MulAction.fixedPoints Γ (O.Op I)) := by
  refine ⟨fun ⟨θ, hθ⟩ ↦ ?_⟩
  rcases hγ with ⟨⟨g, σ⟩, hmem, hne⟩
  have hfix := hθ ⟨(g, σ), hmem⟩
  change (g, σ) • θ = θ at hfix
  rw [TopGOperad.prod_mk_smul, Subsingleton.elim g 1, one_smul] at hfix
  exact hne (inv_eq_one.mp (O.isFreeSymmetric.eq_one_of_reindex_eq σ⁻¹ θ hfix))

private lemma contractibleSpace_fixedPoints_of_subsingleton_of_forall_snd_eq_one
    [Subsingleton G] (O : NInftyOperad G) {I : Type} [Finite I]
    {Γ : Subgroup (G × Equiv.Perm I)} (hγ : ∀ γ ∈ Γ, γ.2 = 1) :
    ContractibleSpace (MulAction.fixedPoints Γ (O.Op I)) := by
  obtain ⟨θ₀, _⟩ := O.nonempty_fixedPoints_group (I := I)
  have hne : Nonempty (MulAction.fixedPoints Γ (O.Op I)) :=
    ⟨⟨θ₀, fun γ ↦ by
      have h1 : γ.1 = 1 :=
        _root_.Prod.ext (Subsingleton.elim γ.1.1 1) (hγ γ.1 γ.2)
      change γ.1 • θ₀ = θ₀
      rw [h1, one_smul]⟩⟩
  rcases O.empty_or_contractible_fixedPoints Γ with hemp | hcontr
  · exact False.elim (hemp.false (Classical.arbitrary _))
  · exact hcontr

/-- When `G` is a subsingleton (e.g. the trivial group), the first Hadamard projection
`hadamardFst O₁ O₂ : hadamard O₁ O₂ ⟶ O₁` is a weak equivalence of `N_∞`-operads. -/
theorem isWeakEquivalence_hadamardFst [Subsingleton G] (O₁ O₂ : NInftyOperad G) :
    IsWeakEquivalence (hadamardFst O₁ O₂) := fun {I} _ Γ ↦ by
  let e := hadamardFixedPointsHomeomorph O₁ O₂ I Γ
  by_cases hγ : ∀ γ ∈ Γ, γ.2 = 1
  · have h1 := contractibleSpace_fixedPoints_of_subsingleton_of_forall_snd_eq_one O₁ hγ
    have h2 := contractibleSpace_fixedPoints_of_subsingleton_of_forall_snd_eq_one O₂ hγ
    have : ContractibleSpace (MulAction.fixedPoints Γ ((hadamard O₁ O₂).Op I)) :=
      e.contractibleSpace_iff.mpr inferInstance
    exact ContinuousMap.isWeakHomotopyEquivalence_of_contractibleSpace _
  · push Not at hγ
    have h1 := isEmpty_fixedPoints_of_subsingleton_of_exists_snd_ne_one O₁ hγ
    have : IsEmpty (MulAction.fixedPoints Γ ((hadamard O₁ O₂).Op I)) :=
      ⟨fun x ↦ h1.false (e x).1⟩
    exact isWeakHomotopyEquivalence_of_isEmpty _

/-- When `G` is a subsingleton (e.g. the trivial group), the second Hadamard projection
`hadamardSnd O₁ O₂ : hadamard O₁ O₂ ⟶ O₂` is a weak equivalence of `N_∞`-operads. -/
theorem isWeakEquivalence_hadamardSnd [Subsingleton G] (O₁ O₂ : NInftyOperad G) :
    IsWeakEquivalence (hadamardSnd O₁ O₂) := fun {I} _ Γ ↦ by
  let e := hadamardFixedPointsHomeomorph O₁ O₂ I Γ
  by_cases hγ : ∀ γ ∈ Γ, γ.2 = 1
  · have h1 := contractibleSpace_fixedPoints_of_subsingleton_of_forall_snd_eq_one O₁ hγ
    have h2 := contractibleSpace_fixedPoints_of_subsingleton_of_forall_snd_eq_one O₂ hγ
    have : ContractibleSpace (MulAction.fixedPoints Γ ((hadamard O₁ O₂).Op I)) :=
      e.contractibleSpace_iff.mpr inferInstance
    exact ContinuousMap.isWeakHomotopyEquivalence_of_contractibleSpace _
  · push Not at hγ
    have h2 := isEmpty_fixedPoints_of_subsingleton_of_exists_snd_ne_one O₂ hγ
    have : IsEmpty (MulAction.fixedPoints Γ ((hadamard O₁ O₂).Op I)) :=
      ⟨fun x ↦ h2.false (e x).2⟩
    exact isWeakHomotopyEquivalence_of_isEmpty _

end Hadamard

end NInftyOperad

end CategoryTheory
