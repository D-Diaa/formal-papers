module

public import PaperLib.AlgebraicGeometry.DeformationTheory.ObstructedTorsor

/-!
# Unobstructed Deformation Functors, Linear Obstruction Theories, and Formal Rigidity

Building on `PaperLib.AlgebraicGeometry.DeformationTheory.ObstructedTorsor` and the Artinian
coefficient category `TauCeti.Deformation.ArtinLocalAlg W k`, this module develops Artinian ideal
induction into isomorphisms and small extensions, unobstructedness and formal rigidity classes,
small-extension obstruction theories, equivalence and permanence characterizations, and basic
sharpness witnesses:

1. **Artinian ideal induction into small extensions**:
   Closure of any morphism predicate or `MorphismProperty` on `ArtinLocalAlg W k` containing all
   isomorphisms and small extensions under composition covers every surjective morphism
   (`ArtinLocalAlg.surjective_induction`, `ArtinLocalAlg.surjective_morphismProperty_induction`).
2. **Unobstructedness classes, formal rigidity, and small-extension obstruction theories**:
   Square-zero unobstructedness (`IsSquareZeroUnobstructedFunctor`), surjective unobstructedness
   (`IsSurjectivelyUnobstructedFunctor`), formal rigidity (`IsFormallyRigidFunctor`), lifting fibers
   (`LiftFiber`), and small-extension obstruction theories (`SmallExtObstructionTheory`) without
   Schlessinger preconditions on `F`, bridged from complete Fantechi–Manetti obstruction theories
   under `(H0)`, `(H2)`, and `(H4)` (`SmallExtObstructionTheory.ofCompleteObstructionTheory`).
3. **Unobstructedness equivalences, permanence, `T² = 0` criterion, and formal rigidity**:
   Three-way equivalence of small-extension, square-zero, and surjective unobstructedness
   (`isUnobstructedFunctor_tfae`), jet and first-order liftability, permanence under natural
   isomorphisms and pointwise products (`prodDefFunctor`), vanishing obstruction and tangent space
   criteria for `SmallExtObstructionTheory`, and the `(H0) + (H2) + (H4)` equivalence between
   formal rigidity and subsingleton tangent space
   (`isFormallyRigidFunctor_iff_subsingleton_tangentSpace`).
4. **Characterization witnesses**:
   Constant singleton deformation functor `trivialRigidDefFunctor`, positive and negative witnesses
   on `maxIdealDefFunctor` and `sqZeroMaxIdealDefFunctor`, and non-vacuity witness
   `sqZeroMaxIdealSmallExtObstructionTheory`.

## Main declarations

- `Deformation.ArtinLocalAlg.surjective_induction`,
  `Deformation.ArtinLocalAlg.surjective_morphismProperty_induction`.
- `Deformation.IsSquareZeroUnobstructedFunctor`,
  `Deformation.IsSurjectivelyUnobstructedFunctor`,
  `Deformation.IsFormallyRigidFunctor`, `Deformation.LiftFiber`,
  `Deformation.SmallExtObstructionTheory`, `Deformation.smallExtTensorKerEquiv`,
  `Deformation.smallExtTensorAddAction`,
  `Deformation.SmallExtObstructionTheory.ofCompleteObstructionTheory`.
- `Deformation.isUnobstructedFunctor_tfae`,
  `Deformation.nonempty_obj_of_isUnobstructedFunctor`,
  `Deformation.exists_lift_dualNumbers_of_isUnobstructedFunctor`,
  `Deformation.surjective_map_jetTransition`,
  `Deformation.surjective_map_wittJetTransition`, `Deformation.prodDefFunctor`,
  `Deformation.SmallExtObstructionTheory.isUnobstructed_of_subsingleton`,
  `Deformation.SmallExtObstructionTheory.isFormallyRigid_of_subsingleton`,
  `Deformation.SmallExtObstructionTheory.nonempty_unique_obj_of_subsingleton`,
  `Deformation.isFormallyRigidFunctor_iff_subsingleton_tangentSpace`,
  `Deformation.forall_nonempty_unique_obj_iff`.
- `Deformation.trivialRigidDefFunctor`,
  `Deformation.not_isSquareZeroUnobstructedFunctor_sqZeroMaxIdealDefFunctor`,
  `Deformation.not_isSurjectivelyUnobstructedFunctor_sqZeroMaxIdealDefFunctor`,
  `Deformation.not_isFormallyRigidFunctor_maxIdealDefFunctor`,
  `Deformation.sqZeroMaxIdealSmallExtObstructionTheory`.
-/

@[expose] public section
open CategoryTheory IsLocalRing
open scoped TensorProduct WittVector.ConstantCoeff
universe u v w w₁ w₂ z z₁ z₂

namespace Deformation.ArtinLocalAlg
open TauCeti.Deformation TauCeti.Deformation.ArtinLocalAlg
section SurjectiveInduction
variable {W : Type u} [CommRing W] {k : Type v} [Field k] [Algebra W k]

/-- Artinian ideal induction on `ArtinLocalAlg W k`: any morphism predicate containing all
isomorphisms and all small extensions and closed under composition holds on every morphism with
surjective underlying `W`-algebra homomorphism. -/
theorem surjective_induction (P : ∀ {A' A : ArtinLocalAlg W k}, (A' ⟶ A) → Prop)
    (hIso : ∀ {A' A : ArtinLocalAlg W k} (e : A' ⟶ A) [IsIso e], P e)
    (hSmall : ∀ {A' A : ArtinLocalAlg W k} {p : A' ⟶ A}, IsSmallExtension p → P p)
    (hComp : ∀ {A'' A' A : ArtinLocalAlg W k} {f : A'' ⟶ A'} {g : A' ⟶ A}, P f → P g → P (f ≫ g))
    {A' A : ArtinLocalAlg W k} {p : A' ⟶ A} (hp : Function.Surjective p.hom.left.hom) : P p := by
  have hchain : ∀ {B' B : ArtinLocalAlg W k} (r : B' ⟶ B), IsSmallExtensionChain r → P r := by
    intro B' B r hr; induction hr with
    | of_isIso e => exact hIso e
    | of_isSmallExtension h => exact hSmall h
    | comp _ _ ihf ihg => exact hComp ihf ihg
  exact hchain p (isSmallExtensionChain_of_surjective hp)

/-- Categorical `MorphismProperty` form of Artinian ideal induction on `ArtinLocalAlg W k`. -/
theorem surjective_morphismProperty_induction (P : MorphismProperty (ArtinLocalAlg W k))
    [P.IsMultiplicative] (hIso : MorphismProperty.isomorphisms (ArtinLocalAlg W k) ≤ P)
    (hSmall : ∀ {A' A : ArtinLocalAlg W k} {p : A' ⟶ A}, IsSmallExtension p → P p)
    {A' A : ArtinLocalAlg W k} {p : A' ⟶ A} (hp : Function.Surjective p.hom.left.hom) : P p :=
  surjective_induction (fun f ↦ P f) (fun e he ↦ hIso e he) hSmall
    (fun hf hg ↦ P.comp_mem _ _ hf hg) hp

end SurjectiveInduction
end Deformation.ArtinLocalAlg

namespace Deformation
open TauCeti.Deformation TauCeti.Deformation.ArtinLocalAlg Deformation.ArtinLocalAlg

section UnobstructedAndRigidDefs
variable {W : Type u} [CommRing W] {k : Type v} [Field k] [Algebra W k]

/-- A covariant functor `F : ArtinLocalAlg W k ⥤ Type w` is *square-zero unobstructed* if `F.map p`
is surjective for every square-zero extension `p : A' ⟶ A` in `ArtinLocalAlg W k`. -/
class IsSquareZeroUnobstructedFunctor (F : ArtinLocalAlg W k ⥤ Type w) : Prop where
  /-- Surjectivity of `F.map p` along every square-zero extension `p`. -/
  surjective_map_of_isSquareZeroHom :
    ∀ {A' A : ArtinLocalAlg W k} (p : A' ⟶ A) [IsSquareZeroHom p], Function.Surjective (F.map p)

/-- Characterization of `IsSquareZeroUnobstructedFunctor F` by surjectivity of `F.map p` along
every square-zero extension `p`. -/
@[grind =] theorem isSquareZeroUnobstructedFunctor_iff (F : ArtinLocalAlg W k ⥤ Type w) :
    IsSquareZeroUnobstructedFunctor F ↔ ∀ {A' A : ArtinLocalAlg W k} (p : A' ⟶ A)
      [IsSquareZeroHom p], Function.Surjective (F.map p) :=
  ⟨fun h _ _ p _ ↦ h.surjective_map_of_isSquareZeroHom p, fun h ↦ ⟨h⟩⟩

/-- A covariant functor `F : ArtinLocalAlg W k ⥤ Type w` is *surjectively unobstructed* if `F.map p`
is surjective for every morphism `p : A' ⟶ A` with surjective underlying `W`-algebra map. -/
class IsSurjectivelyUnobstructedFunctor (F : ArtinLocalAlg W k ⥤ Type w) : Prop where
  /-- Surjectivity of `F.map p` along every surjective morphism `p`. -/
  surjective_map_of_surjective : ∀ {A' A : ArtinLocalAlg W k} (p : A' ⟶ A),
    Function.Surjective p.hom.left.hom → Function.Surjective (F.map p)

/-- Characterization of `IsSurjectivelyUnobstructedFunctor F` by surjectivity of `F.map p` along
every morphism `p` with surjective underlying `W`-algebra homomorphism. -/
@[grind =] theorem isSurjectivelyUnobstructedFunctor_iff (F : ArtinLocalAlg W k ⥤ Type w) :
    IsSurjectivelyUnobstructedFunctor F ↔ ∀ {A' A : ArtinLocalAlg W k} (p : A' ⟶ A),
      Function.Surjective p.hom.left.hom → Function.Surjective (F.map p) :=
  ⟨fun h ↦ h.surjective_map_of_surjective, fun h ↦ ⟨h⟩⟩

/-- A covariant functor `F : ArtinLocalAlg W k ⥤ Type w` is *formally rigid* if `F.obj A` has at
most one element for every object `A : ArtinLocalAlg W k`. -/
class IsFormallyRigidFunctor (F : ArtinLocalAlg W k ⥤ Type w) : Prop where
  /-- Every deformation value `F.obj A` is a subsingleton. -/
  subsingleton_obj : ∀ A : ArtinLocalAlg W k, Subsingleton (F.obj A)

/-- Characterization of `IsFormallyRigidFunctor F` by every `F.obj A` being a subsingleton. -/
@[grind =] theorem isFormallyRigidFunctor_iff (F : ArtinLocalAlg W k ⥤ Type w) :
    IsFormallyRigidFunctor F ↔ ∀ A : ArtinLocalAlg W k, Subsingleton (F.obj A) :=
  ⟨fun h ↦ h.subsingleton_obj, fun h ↦ ⟨h⟩⟩

/-- Every object value `F.obj A` of a formally rigid functor is a subsingleton. -/
instance instSubsingletonObjOfIsFormallyRigidFunctor (F : ArtinLocalAlg W k ⥤ Type w)
    [hF : IsFormallyRigidFunctor F] (A : ArtinLocalAlg W k) : Subsingleton (F.obj A) :=
  hF.subsingleton_obj A

/-- Lifting fiber `{x' : F.obj A' // F.map p x' = x}` of `x : F.obj A` along `p : A' ⟶ A`. -/
@[ext] structure LiftFiber (F : ArtinLocalAlg W k ⥤ Type w) {A' A : ArtinLocalAlg W k} (p : A' ⟶ A)
    (x : F.obj A) where
  /-- Underlying lifted deformation in `F.obj A'`. -/
  val : F.obj A'
  /-- Proof that `val` maps to `x` under `F.map p`. -/
  map_eq : F.map p val = x

/-- `LiftFiber F p x` is nonempty iff `x` has a preimage under `F.map p`. -/
@[simp, grind =] theorem nonempty_liftFiber_iff (F : ArtinLocalAlg W k ⥤ Type w)
    {A' A : ArtinLocalAlg W k} (p : A' ⟶ A) (x : F.obj A) :
    Nonempty (LiftFiber F p x) ↔ ∃ x' : F.obj A', F.map p x' = x :=
  ⟨fun ⟨y⟩ ↦ ⟨y.val, y.map_eq⟩, fun ⟨x', hx'⟩ ↦ ⟨⟨x', hx'⟩⟩⟩

/-- Map on `LiftFiber` induced by a natural transformation `η : F ⟶ G`. -/
def LiftFiber.map {F G : ArtinLocalAlg W k ⥤ Type w} (η : F ⟶ G) {A' A : ArtinLocalAlg W k}
    (p : A' ⟶ A) (x : F.obj A) (y : LiftFiber F p x) : LiftFiber G p (η.app A x) :=
  ⟨η.app A' y.val, (NatTrans.naturality_apply η p y.val).symm.trans (congrArg (η.app A) y.map_eq)⟩

/-- Underlying value of `LiftFiber.map η p x y` in `G.obj A'`. -/
@[simp, grind =] theorem LiftFiber.map_val {F G : ArtinLocalAlg W k ⥤ Type w} (η : F ⟶ G)
    {A' A : ArtinLocalAlg W k} (p : A' ⟶ A) (x : F.obj A) (y : LiftFiber F p x) :
    (LiftFiber.map η p x y).val = η.app A' y.val := rfl

/-- Canonical bijection between `LiftFiber F p x` and `SmallExtLiftFiber F t x`. -/
def LiftFiber.smallExtLiftFiberEquiv (F : ArtinLocalAlg W k ⥤ Type w) {A' A : ArtinLocalAlg W k}
    {p : A' ⟶ A} (t : AnnihilatedKer p) (x : F.obj A) : LiftFiber F p x ≃ SmallExtLiftFiber F t x :=
  ⟨fun y ↦ ⟨y.val, y.map_eq⟩, fun y ↦ ⟨y.val, y.map_eq⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `LiftFiber.smallExtLiftFiberEquiv` preserves the underlying lifted deformation. -/
@[simp, grind =] theorem LiftFiber.smallExtLiftFiberEquiv_apply_val (F : ArtinLocalAlg W k ⥤ Type w)
    {A' A : ArtinLocalAlg W k} {p : A' ⟶ A} (t : AnnihilatedKer p) (x : F.obj A)
    (y : LiftFiber F p x) : (LiftFiber.smallExtLiftFiberEquiv F t x y).val = y.val := rfl

/-- The inverse of `LiftFiber.smallExtLiftFiberEquiv` preserves the underlying lifted
deformation. -/
@[simp, grind =] theorem LiftFiber.smallExtLiftFiberEquiv_symm_apply_val
    (F : ArtinLocalAlg W k ⥤ Type w) {A' A : ArtinLocalAlg W k} {p : A' ⟶ A}
    (t : AnnihilatedKer p) (x : F.obj A) (y : SmallExtLiftFiber F t x) :
    ((LiftFiber.smallExtLiftFiberEquiv F t x).symm y).val = y.val := rfl

/-- Small-extension obstruction theory for any covariant functor `F : ArtinLocalAlg W k ⥤ Type w`
with tangent `k`-vector space `T₁` and obstruction `k`-vector space `T₂`, assigning to every small
extension `p : A' ⟶ A` and `x : F.obj A` an obstruction `ob hp x ∈ T₂ ⊗[k] AnnihilatedKer p` and an
obstructed additive torsor action of `T₁ ⊗[k] AnnihilatedKer p` on `LiftFiber F p x`. -/
structure SmallExtObstructionTheory (F : ArtinLocalAlg W k ⥤ Type w) (T₁ : Type z₁) (T₂ : Type z₂)
    [AddCommGroup T₁] [Module k T₁] [AddCommGroup T₂] [Module k T₂] where
  /-- Obstruction element in `T₂ ⊗[k] AnnihilatedKer p` for `x : F.obj A` along `hp`. -/
  ob : ∀ {A' A : ArtinLocalAlg W k} {p : A' ⟶ A} (hp : IsSmallExtension p),
    let _ := hp.isAnnihilatedHom; F.obj A → T₂ ⊗[k] AnnihilatedKer p
  /-- Additive group action of `T₁ ⊗[k] AnnihilatedKer p` on `LiftFiber F p x`. -/
  addAction : ∀ {A' A : ArtinLocalAlg W k} {p : A' ⟶ A} (hp : IsSmallExtension p) (x : F.obj A),
    let _ := hp.isAnnihilatedHom; AddAction (T₁ ⊗[k] AnnihilatedKer p) (LiftFiber F p x)
  /-- Obstructed additive torsor property of `(T₁ ⊗[k] AnnihilatedKer p, LiftFiber F p x, ob)`. -/
  isObstructedAddTorsor : ∀ {A' A : ArtinLocalAlg W k} {p : A' ⟶ A} (hp : IsSmallExtension p)
    (x : F.obj A), let _ := hp.isAnnihilatedHom; let _ := addAction hp x
    IsObstructedAddTorsor (T₁ ⊗[k] AnnihilatedKer p) (LiftFiber F p x) (ob hp x)

/-- Canonical `k`-linear isomorphism `(V ⊗[k] AnnihilatedKer p) ≃ₗ[k] V` for generator `t ≠ 0`. -/
noncomputable def smallExtTensorKerEquiv (V : Type z) [AddCommGroup V] [Module k V]
    {A' A : ArtinLocalAlg W k} (p : A' ⟶ A) [IsAnnihilatedHom p] {t : A'.obj.left} (ht0 : t ≠ 0)
    (hker : RingHom.ker p.hom.left.hom = Ideal.span {t}) : (V ⊗[k] AnnihilatedKer p) ≃ₗ[k] V :=
  (LinearEquiv.lTensor V (smallExtKerLinearEquiv p ht0 hker).symm).trans (TensorProduct.rid k V)

/-- Unfolding formula for `smallExtTensorKerEquiv`. -/
theorem smallExtTensorKerEquiv_def (V : Type z) [AddCommGroup V] [Module k V]
    {A' A : ArtinLocalAlg W k} (p : A' ⟶ A) [IsAnnihilatedHom p] {t : A'.obj.left} (ht0 : t ≠ 0)
    (hker : RingHom.ker p.hom.left.hom = Ideal.span {t}) : smallExtTensorKerEquiv V p ht0 hker =
      (LinearEquiv.lTensor V (smallExtKerLinearEquiv p ht0 hker).symm).trans
        (TensorProduct.rid k V) := rfl

/-- Evaluation of `smallExtTensorKerEquiv` on a pure tensor `v ⊗ₜ[k] u`. -/
@[simp, grind =] theorem smallExtTensorKerEquiv_tmul (V : Type z) [AddCommGroup V] [Module k V]
    {A' A : ArtinLocalAlg W k} (p : A' ⟶ A) [IsAnnihilatedHom p] {t : A'.obj.left} (ht0 : t ≠ 0)
    (hker : RingHom.ker p.hom.left.hom = Ideal.span {t}) (v : V) (u : AnnihilatedKer p) :
    smallExtTensorKerEquiv V p ht0 hker (v ⊗ₜ[k] u) =
      (smallExtKerLinearEquiv p ht0 hker).symm u • v := rfl

/-- Additive action of `TangentSpace F ⊗[k] AnnihilatedKer p` on `LiftFiber F p x` along a small
extension `p`, transported from `smallExtAct` via `smallExtKerLinearEquiv`. -/
@[instance_reducible]
noncomputable def smallExtTensorAddAction (F : ArtinLocalAlg W k ⥤ Type w)
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] {A' A : ArtinLocalAlg W k} {p : A' ⟶ A}
    (hp : IsSmallExtension p) (x : F.obj A) :
    let _ := hp.isAnnihilatedHom
    AddAction (TangentSpace F ⊗[k] AnnihilatedKer p) (LiftFiber F p x) :=
  let _ := hp.isAnnihilatedHom
  let hex := ((isSmallExtension_iff p).mp hp).2
  let t := hex.choose
  let ht0 := hex.choose_spec.1
  let hker := hex.choose_spec.2.1
  let tKer : AnnihilatedKer p := ⟨t, hker.symm ▸ Ideal.mem_span_singleton_self t⟩
  let e := smallExtTensorKerEquiv (TangentSpace F) p ht0 hker
  { vadd := fun u y ↦ ⟨smallExtAct p tKer (e u) y.val, (smallExtAct_map p tKer (e u) y.val).trans
      y.map_eq⟩
    zero_vadd := fun y ↦ LiftFiber.ext <| by
      change smallExtAct p tKer (e 0) y.val = y.val; rw [map_zero, smallExtAct_zero]
    add_vadd := fun u₁ u₂ y ↦ LiftFiber.ext <| by
      change smallExtAct p tKer (e (u₁ + u₂)) y.val =
        smallExtAct p tKer (e u₁) (smallExtAct p tKer (e u₂) y.val)
      rw [map_add, smallExtAct_add] }

/-- Any complete Fantechi–Manetti obstruction theory `O : ObstructionTheory F T₂` on `F` satisfying
`(H0)`, `(H2)`, and `(H4)` induces a canonical `SmallExtObstructionTheory F (TangentSpace F) T₂`. -/
noncomputable def SmallExtObstructionTheory.ofCompleteObstructionTheory
    {F : ArtinLocalAlg W k ⥤ Type w} [HasSchlessingerH0 F] [HasSchlessingerH2 F]
    [HasSchlessingerH4 F] {T₂ : Type z₂} [AddCommGroup T₂] [Module k T₂]
    (O : ObstructionTheory F T₂) (hO : O.IsComplete) :
    SmallExtObstructionTheory F (TangentSpace F) T₂ where
  ob hp x := let _ := hp.isAnnihilatedHom; O.ob _ x
  addAction hp x := smallExtTensorAddAction F hp x
  isObstructedAddTorsor {_ _ p} hp x := by
    let _ := hp.isAnnihilatedHom; let _ := smallExtTensorAddAction F hp x
    let hex := ((isSmallExtension_iff p).mp hp).2
    let t := hex.choose
    have ht0 : t ≠ 0 := hex.choose_spec.1
    have hker : RingHom.ker p.hom.left.hom = Ideal.span {t} := hex.choose_spec.2.1
    let tKer : AnnihilatedKer p := ⟨t, hker.symm ▸ Ideal.mem_span_singleton_self t⟩
    let e := smallExtTensorKerEquiv (TangentSpace F) p ht0 hker
    have hT := isObstructedAddTorsor_smallExtLiftFiber hO hp ht0 hker x
    refine ⟨(nonempty_liftFiber_iff F p x).trans (hO.ob_eq_zero_iff p x).symm, fun y₀ ↦ ?_⟩
    let eFib := (LiftFiber.smallExtLiftFiberEquiv F tKer x).symm
    have hcomp : (fun u : TangentSpace F ⊗[k] AnnihilatedKer p ↦ u +ᵥ y₀) =
        eFib ∘ (fun v : TangentSpace F ↦ v +ᵥ
          (⟨y₀.val, y₀.map_eq⟩ : SmallExtLiftFiber F tKer x)) ∘ e := rfl
    rw [hcomp]; exact eFib.bijective.comp ((hT.bijective_vadd _).comp e.bijective)

/-- Unfolding formula for the obstruction map of
`SmallExtObstructionTheory.ofCompleteObstructionTheory`. -/
theorem SmallExtObstructionTheory.ofCompleteObstructionTheory_def
    {F : ArtinLocalAlg W k ⥤ Type w} [HasSchlessingerH0 F] [HasSchlessingerH2 F]
    [HasSchlessingerH4 F] {T₂ : Type z₂} [AddCommGroup T₂] [Module k T₂]
    (O : ObstructionTheory F T₂) (hO : O.IsComplete) {A' A : ArtinLocalAlg W k} {p : A' ⟶ A}
    (hp : IsSmallExtension p) (x : F.obj A) :
    let _ := hp.isAnnihilatedHom
    (SmallExtObstructionTheory.ofCompleteObstructionTheory O hO).ob hp x = O.ob p x := rfl

/-- The obstruction map of `SmallExtObstructionTheory.ofCompleteObstructionTheory O hO` agrees
with `O.ob p x`. -/
@[simp] theorem SmallExtObstructionTheory.ofCompleteObstructionTheory_ob
    {F : ArtinLocalAlg W k ⥤ Type w} [HasSchlessingerH0 F] [HasSchlessingerH2 F]
    [HasSchlessingerH4 F] {T₂ : Type z₂} [AddCommGroup T₂] [Module k T₂]
    (O : ObstructionTheory F T₂) (hO : O.IsComplete) {A' A : ArtinLocalAlg W k} {p : A' ⟶ A}
    (hp : IsSmallExtension p) [IsAnnihilatedHom p] (x : F.obj A) :
    (SmallExtObstructionTheory.ofCompleteObstructionTheory O hO).ob hp x = O.ob p x := rfl

end UnobstructedAndRigidDefs

section Characterizations
variable {W : Type u} [CommRing W] {k : Type v} [Field k] [Algebra W k]

/-- Surjectively unobstructed functors are square-zero unobstructed. -/
theorem IsSurjectivelyUnobstructedFunctor.isSquareZeroUnobstructed
    {F : ArtinLocalAlg W k ⥤ Type w} [hF : IsSurjectivelyUnobstructedFunctor F] :
    IsSquareZeroUnobstructedFunctor F :=
  ⟨fun p hp ↦ hF.surjective_map_of_surjective p hp.surjective⟩

/-- Square-zero unobstructed functors are unobstructed on all small extensions. -/
theorem IsSquareZeroUnobstructedFunctor.toIsUnobstructedFunctor
    {F : ArtinLocalAlg W k ⥤ Type w} [hF : IsSquareZeroUnobstructedFunctor F] :
    IsUnobstructedFunctor F :=
  ⟨fun p hp ↦ let _ := hp.isSquareZeroHom; hF.surjective_map_of_isSquareZeroHom p⟩

/-- Unobstructed functors on small extensions are surjectively unobstructed by Artinian ideal
induction (`ArtinLocalAlg.surjective_induction`). -/
theorem IsUnobstructedFunctor.toIsSurjectivelyUnobstructedFunctor
    {F : ArtinLocalAlg W k ⥤ Type w} [hF : IsUnobstructedFunctor F] :
    IsSurjectivelyUnobstructedFunctor F where
  surjective_map_of_surjective _ hp :=
    surjective_induction (fun f ↦ Function.Surjective (F.map f))
      (fun e _ ↦ (F.mapIso (asIso e)).toEquiv.surjective)
      (fun hs ↦ hF.surjective_map_of_isSmallExtension _ hs)
      (fun {_ _ _ f g} hf hg y ↦ let ⟨x', hx'⟩ := hg y; let ⟨x'', hx''⟩ := hf x'
        ⟨x'', (Functor.map_comp_apply F f g x'').trans ((congrArg (F.map g) hx'').trans hx')⟩) hp

/-- Square-zero unobstructedness is equivalent to small-extension unobstructedness. -/
theorem isSquareZeroUnobstructedFunctor_iff_isUnobstructedFunctor (F : ArtinLocalAlg W k ⥤ Type w) :
    IsSquareZeroUnobstructedFunctor F ↔ IsUnobstructedFunctor F :=
  ⟨fun h ↦ @IsSquareZeroUnobstructedFunctor.toIsUnobstructedFunctor _ _ _ _ _ F h,
   fun h ↦ @IsSurjectivelyUnobstructedFunctor.isSquareZeroUnobstructed _ _ _ _ _ F
     (@IsUnobstructedFunctor.toIsSurjectivelyUnobstructedFunctor _ _ _ _ _ F h)⟩

/-- Surjective unobstructedness is equivalent to small-extension unobstructedness. -/
theorem isSurjectivelyUnobstructedFunctor_iff_isUnobstructedFunctor
    (F : ArtinLocalAlg W k ⥤ Type w) :
    IsSurjectivelyUnobstructedFunctor F ↔ IsUnobstructedFunctor F :=
  ⟨fun h ↦ @IsSquareZeroUnobstructedFunctor.toIsUnobstructedFunctor _ _ _ _ _ F
     (@IsSurjectivelyUnobstructedFunctor.isSquareZeroUnobstructed _ _ _ _ _ F h),
   fun h ↦ @IsUnobstructedFunctor.toIsSurjectivelyUnobstructedFunctor _ _ _ _ _ F h⟩

/-- Surjective unobstructedness is equivalent to square-zero unobstructedness. -/
theorem isSurjectivelyUnobstructed_iff_isSquareZeroUnobstructed
    (F : ArtinLocalAlg W k ⥤ Type w) :
    IsSurjectivelyUnobstructedFunctor F ↔ IsSquareZeroUnobstructedFunctor F :=
  (isSurjectivelyUnobstructedFunctor_iff_isUnobstructedFunctor F).trans
    (isSquareZeroUnobstructedFunctor_iff_isUnobstructedFunctor F).symm

/-- Three-way equivalence of small-extension, square-zero, and surjective unobstructedness. -/
theorem isUnobstructedFunctor_tfae (F : ArtinLocalAlg W k ⥤ Type w) :
    List.TFAE [IsUnobstructedFunctor F, IsSquareZeroUnobstructedFunctor F,
      IsSurjectivelyUnobstructedFunctor F] := by
  tfae_have 1 → 3 := fun h ↦
    @IsUnobstructedFunctor.toIsSurjectivelyUnobstructedFunctor _ _ _ _ _ F h
  tfae_have 3 → 2 := fun h ↦
    @IsSurjectivelyUnobstructedFunctor.isSquareZeroUnobstructed _ _ _ _ _ F h
  tfae_have 2 → 1 := fun h ↦
    @IsSquareZeroUnobstructedFunctor.toIsUnobstructedFunctor _ _ _ _ _ F h
  tfae_finish

/-- If `F` is unobstructed and `F.obj (residue W k)` is nonempty, then `F.obj A` is nonempty for
every object `A : ArtinLocalAlg W k`. -/
theorem nonempty_obj_of_isUnobstructedFunctor (F : ArtinLocalAlg W k ⥤ Type w)
    [IsUnobstructedFunctor F] (h0 : Nonempty (F.obj (residue W k))) (A : ArtinLocalAlg W k) :
    Nonempty (F.obj A) := by
  obtain ⟨x₀⟩ := h0
  have hS := IsUnobstructedFunctor.toIsSurjectivelyUnobstructedFunctor (F := F)
  obtain ⟨x, -⟩ := hS.surjective_map_of_surjective (toResidue A) A.toResidue_surjective x₀
  exact ⟨x⟩

/-- If `F` is unobstructed, every first-order deformation `ξ : F.obj (dualNumbers W k)` lifts along
every surjective morphism `q : A ⟶ dualNumbers W k` in `ArtinLocalAlg W k`. -/
theorem exists_lift_dualNumbers_of_isUnobstructedFunctor (F : ArtinLocalAlg W k ⥤ Type w)
    [IsUnobstructedFunctor F] {A : ArtinLocalAlg W k} (q : A ⟶ dualNumbers W k)
    (hq : Function.Surjective q.hom.left.hom) (ξ : F.obj (dualNumbers W k)) :
    ∃ x : F.obj A, F.map q x = ξ :=
  (IsUnobstructedFunctor.toIsSurjectivelyUnobstructedFunctor (F := F)).surjective_map_of_surjective
    q hq ξ

/-- An unobstructed functor maps every local-ring `jetTransition R n` surjectively. -/
theorem surjective_map_jetTransition {R : Type u} [CommRing R] [IsLocalRing R]
    (F : ArtinLocalAlg R (ResidueField R) ⥤ Type w) [IsUnobstructedFunctor F] (n : ℕ)
    [IsArtinianRing (R ⧸ maximalIdeal R ^ (n + 2))]
    [IsArtinianRing (R ⧸ maximalIdeal R ^ (n + 1))] :
    Function.Surjective (F.map (jetTransition R n)) :=
  have : IsSurjectivelyUnobstructedFunctor F :=
    IsUnobstructedFunctor.toIsSurjectivelyUnobstructedFunctor
  have : IsSquareZeroUnobstructedFunctor F :=
    IsSurjectivelyUnobstructedFunctor.isSquareZeroUnobstructed
  IsSquareZeroUnobstructedFunctor.surjective_map_of_isSquareZeroHom (jetTransition R n)

/-- An unobstructed functor maps every `p`-typical Witt jet transition `wittJetTransition`
surjectively. -/
theorem surjective_map_wittJetTransition {k₀ : Type u} [Field k₀] (p : ℕ) [Fact p.Prime]
    [CharP k₀ p] [PerfectRing k₀ p] (F : ArtinLocalAlg (WittVector p k₀) k₀ ⥤ Type w)
    [IsUnobstructedFunctor F] (n : ℕ) :
    Function.Surjective (F.map (wittJetTransition k₀ p n)) :=
  have : IsSurjectivelyUnobstructedFunctor F :=
    IsUnobstructedFunctor.toIsSurjectivelyUnobstructedFunctor
  have : IsSquareZeroUnobstructedFunctor F :=
    IsSurjectivelyUnobstructedFunctor.isSquareZeroUnobstructed
  IsSquareZeroUnobstructedFunctor.surjective_map_of_isSquareZeroHom (wittJetTransition k₀ p n)

/-- Transporting `IsUnobstructedFunctor` along a natural isomorphism `e : F ≅ G`. -/
theorem IsUnobstructedFunctor.of_iso {F G : ArtinLocalAlg W k ⥤ Type w} (e : F ≅ G)
    [hF : IsUnobstructedFunctor F] : IsUnobstructedFunctor G :=
  ⟨fun {_ _} p hp y ↦ let ⟨x', hx'⟩ := hF.surjective_map_of_isSmallExtension p hp (e.inv.app _ y)
    ⟨e.hom.app _ x', by rw [← NatTrans.naturality_apply, hx', Iso.inv_hom_id_app_apply]⟩⟩

/-- Natural isomorphisms of functors on `ArtinLocalAlg W k` preserve `IsUnobstructedFunctor`. -/
theorem isUnobstructedFunctor_congr {F G : ArtinLocalAlg W k ⥤ Type w} (e : F ≅ G) :
    IsUnobstructedFunctor F ↔ IsUnobstructedFunctor G :=
  ⟨fun h ↦ @IsUnobstructedFunctor.of_iso _ _ _ _ _ F G e h,
   fun h ↦ @IsUnobstructedFunctor.of_iso _ _ _ _ _ G F e.symm h⟩

/-- Natural isomorphisms preserve `IsSquareZeroUnobstructedFunctor`. -/
theorem isSquareZeroUnobstructedFunctor_congr {F G : ArtinLocalAlg W k ⥤ Type w} (e : F ≅ G) :
    IsSquareZeroUnobstructedFunctor F ↔ IsSquareZeroUnobstructedFunctor G :=
  (isSquareZeroUnobstructedFunctor_iff_isUnobstructedFunctor F).trans <|
    (isUnobstructedFunctor_congr e).trans
      (isSquareZeroUnobstructedFunctor_iff_isUnobstructedFunctor G).symm

/-- Natural isomorphisms preserve `IsSurjectivelyUnobstructedFunctor`. -/
theorem isSurjectivelyUnobstructedFunctor_congr {F G : ArtinLocalAlg W k ⥤ Type w} (e : F ≅ G) :
    IsSurjectivelyUnobstructedFunctor F ↔ IsSurjectivelyUnobstructedFunctor G :=
  (isSurjectivelyUnobstructedFunctor_iff_isUnobstructedFunctor F).trans <|
    (isUnobstructedFunctor_congr e).trans
      (isSurjectivelyUnobstructedFunctor_iff_isUnobstructedFunctor G).symm

/-- Transporting `IsFormallyRigidFunctor` along a natural isomorphism `e : F ≅ G`. -/
theorem IsFormallyRigidFunctor.of_iso {F G : ArtinLocalAlg W k ⥤ Type w} (e : F ≅ G)
    [IsFormallyRigidFunctor F] : IsFormallyRigidFunctor G :=
  ⟨fun A ↦ (e.app A).toEquiv.symm.subsingleton⟩

/-- Natural isomorphisms preserve `IsFormallyRigidFunctor`. -/
theorem isFormallyRigidFunctor_congr {F G : ArtinLocalAlg W k ⥤ Type w} (e : F ≅ G) :
    IsFormallyRigidFunctor F ↔ IsFormallyRigidFunctor G :=
  ⟨fun h ↦ @IsFormallyRigidFunctor.of_iso _ _ _ _ _ F G e h,
   fun h ↦ @IsFormallyRigidFunctor.of_iso _ _ _ _ _ G F e.symm h⟩

/-- Pointwise Cartesian product functor `A ↦ F₁.obj A × F₂.obj A` on `ArtinLocalAlg W k`. -/
def prodDefFunctor (F₁ : ArtinLocalAlg W k ⥤ Type w₁) (F₂ : ArtinLocalAlg W k ⥤ Type w₂) :
    ArtinLocalAlg W k ⥤ Type (max w₁ w₂) where
  obj A := F₁.obj A × F₂.obj A
  map φ := TypeCat.ofHom fun p ↦ (F₁.map φ p.1, F₂.map φ p.2)
  map_id A := by
    apply ConcreteCategory.hom_ext; rintro ⟨x₁, x₂⟩
    exact Prod.ext (Functor.map_id_apply F₁ A x₁) (Functor.map_id_apply F₂ A x₂)
  map_comp f g := by
    apply ConcreteCategory.hom_ext; rintro ⟨x₁, x₂⟩
    exact Prod.ext (Functor.map_comp_apply F₁ f g x₁) (Functor.map_comp_apply F₂ f g x₂)

/-- Unfolding formula for the object values of `prodDefFunctor`. -/
theorem prodDefFunctor_def (F₁ : ArtinLocalAlg W k ⥤ Type w₁) (F₂ : ArtinLocalAlg W k ⥤ Type w₂)
    (A : ArtinLocalAlg W k) : (prodDefFunctor F₁ F₂).obj A = (F₁.obj A × F₂.obj A) := rfl

/-- Coordinatewise action of `prodDefFunctor` on morphisms. -/
@[simp, grind =] theorem prodDefFunctor_map_apply (F₁ : ArtinLocalAlg W k ⥤ Type w₁)
    (F₂ : ArtinLocalAlg W k ⥤ Type w₂) {A B : ArtinLocalAlg W k} (φ : A ⟶ B)
    (x : (prodDefFunctor F₁ F₂).obj A) :
    (prodDefFunctor F₁ F₂).map φ x = (F₁.map φ x.1, F₂.map φ x.2) := rfl

/-- The pointwise product of two unobstructed functors is unobstructed. -/
instance instIsUnobstructedFunctorProdDefFunctor (F₁ : ArtinLocalAlg W k ⥤ Type w₁)
    (F₂ : ArtinLocalAlg W k ⥤ Type w₂) [h₁ : IsUnobstructedFunctor F₁]
    [h₂ : IsUnobstructedFunctor F₂] : IsUnobstructedFunctor (prodDefFunctor F₁ F₂) :=
  ⟨fun p hp y ↦ let ⟨x₁, hx₁⟩ := h₁.surjective_map_of_isSmallExtension p hp y.1
    let ⟨x₂, hx₂⟩ := h₂.surjective_map_of_isSmallExtension p hp y.2; ⟨(x₁, x₂), Prod.ext hx₁ hx₂⟩⟩

/-- The pointwise product of two square-zero unobstructed functors is square-zero unobstructed. -/
instance instIsSquareZeroUnobstructedFunctorProdDefFunctor (F₁ : ArtinLocalAlg W k ⥤ Type w₁)
    (F₂ : ArtinLocalAlg W k ⥤ Type w₂) [h₁ : IsSquareZeroUnobstructedFunctor F₁]
    [h₂ : IsSquareZeroUnobstructedFunctor F₂] :
    IsSquareZeroUnobstructedFunctor (prodDefFunctor F₁ F₂) :=
  ⟨fun p _ y ↦ let ⟨x₁, hx₁⟩ := h₁.surjective_map_of_isSquareZeroHom p y.1
    let ⟨x₂, hx₂⟩ := h₂.surjective_map_of_isSquareZeroHom p y.2; ⟨(x₁, x₂), Prod.ext hx₁ hx₂⟩⟩

/-- The pointwise product of two surjectively unobstructed functors is surjectively unobstructed. -/
instance instIsSurjectivelyUnobstructedFunctorProdDefFunctor (F₁ : ArtinLocalAlg W k ⥤ Type w₁)
    (F₂ : ArtinLocalAlg W k ⥤ Type w₂) [h₁ : IsSurjectivelyUnobstructedFunctor F₁]
    [h₂ : IsSurjectivelyUnobstructedFunctor F₂] :
    IsSurjectivelyUnobstructedFunctor (prodDefFunctor F₁ F₂) :=
  ⟨fun p hp y ↦ let ⟨x₁, hx₁⟩ := h₁.surjective_map_of_surjective p hp y.1
    let ⟨x₂, hx₂⟩ := h₂.surjective_map_of_surjective p hp y.2; ⟨(x₁, x₂), Prod.ext hx₁ hx₂⟩⟩

/-- The pointwise product of two formally rigid functors is formally rigid. -/
instance instIsFormallyRigidFunctorProdDefFunctor (F₁ : ArtinLocalAlg W k ⥤ Type w₁)
    (F₂ : ArtinLocalAlg W k ⥤ Type w₂) [IsFormallyRigidFunctor F₁] [IsFormallyRigidFunctor F₂] :
    IsFormallyRigidFunctor (prodDefFunctor F₁ F₂) := ⟨fun _ ↦ instSubsingletonProd⟩

/-- `T² = 0` unobstructedness criterion: if `F` admits a `SmallExtObstructionTheory F T₁ T₂` with
subsingleton obstruction space `T₂`, then `F` is unobstructed. -/
theorem SmallExtObstructionTheory.isUnobstructed_of_subsingleton
    {F : ArtinLocalAlg W k ⥤ Type w} {T₁ : Type z₁} {T₂ : Type z₂}
    [AddCommGroup T₁] [Module k T₁] [AddCommGroup T₂] [Module k T₂]
    (S : SmallExtObstructionTheory F T₁ T₂) [Subsingleton T₂] : IsUnobstructedFunctor F where
  surjective_map_of_isSmallExtension {_ _} p hp x := by
    let _ := hp.isAnnihilatedHom; let _ := S.addAction hp x
    have hT := S.isObstructedAddTorsor hp x
    exact (nonempty_liftFiber_iff F p x).mp
      (hT.nonempty_iff_ob_eq_zero.mpr (Subsingleton.elim _ _))

/-- If `F` admits a `SmallExtObstructionTheory F T₁ T₂` with subsingleton tangent space `T₁`, then
`F.map p` is injective for every surjective morphism `p : A' ⟶ A` in `ArtinLocalAlg W k`. -/
theorem SmallExtObstructionTheory.injective_map_of_subsingleton
    {F : ArtinLocalAlg W k ⥤ Type w} {T₁ : Type z₁} {T₂ : Type z₂}
    [AddCommGroup T₁] [Module k T₁] [AddCommGroup T₂] [Module k T₂]
    (S : SmallExtObstructionTheory F T₁ T₂) [Subsingleton T₁]
    {A' A : ArtinLocalAlg W k} {p : A' ⟶ A} (hp : Function.Surjective p.hom.left.hom) :
    Function.Injective (F.map p) := by
  refine surjective_induction (fun f ↦ Function.Injective (F.map f))
    (fun e _ ↦ (F.mapIso (asIso e)).toEquiv.injective) (fun {_ _ q} hq x₁ x₂ hmap ↦ ?_)
    (fun {_ _ _ f g} hf hg x y hxy ↦ hf (hg ((Functor.map_comp_apply F f g x).symm.trans
      (hxy.trans (Functor.map_comp_apply F f g y))))) hp
  let _ := hq.isAnnihilatedHom; let _ := S.addAction hq (F.map q x₁)
  have hT := S.isObstructedAddTorsor hq (F.map q x₁)
  let y₁ : LiftFiber F q (F.map q x₁) := ⟨x₁, rfl⟩
  let y₂ : LiftFiber F q (F.map q x₁) := ⟨x₂, hmap.symm⟩
  obtain ⟨v, hv⟩ := (hT.bijective_vadd y₁).2 y₂
  have hv' : v +ᵥ y₁ = y₂ := hv
  rw [Subsingleton.elim v 0, zero_vadd] at hv'; exact congrArg LiftFiber.val hv'

/-- If `F` admits a `SmallExtObstructionTheory F T₁ T₂` with `Subsingleton T₁` and
`Subsingleton (F.obj (residue W k))`, then `F` is formally rigid. -/
theorem SmallExtObstructionTheory.isFormallyRigid_of_subsingleton
    {F : ArtinLocalAlg W k ⥤ Type w} {T₁ : Type z₁} {T₂ : Type z₂}
    [AddCommGroup T₁] [Module k T₁] [AddCommGroup T₂] [Module k T₂]
    (S : SmallExtObstructionTheory F T₁ T₂) [Subsingleton T₁]
    (h0 : Subsingleton (F.obj (residue W k))) : IsFormallyRigidFunctor F :=
  ⟨fun A ↦ (S.injective_map_of_subsingleton A.toResidue_surjective).subsingleton⟩

/-- If `F` admits a `SmallExtObstructionTheory F T₁ T₂` with `Subsingleton T₁`, `Subsingleton T₂`,
and `HasSchlessingerH0 F`, then `F.obj A` has a unique element for every `A : ArtinLocalAlg W k`. -/
theorem SmallExtObstructionTheory.nonempty_unique_obj_of_subsingleton
    {F : ArtinLocalAlg W k ⥤ Type w} {T₁ : Type z₁} {T₂ : Type z₂}
    [AddCommGroup T₁] [Module k T₁] [AddCommGroup T₂] [Module k T₂]
    (S : SmallExtObstructionTheory F T₁ T₂) [Subsingleton T₁] [Subsingleton T₂]
    [HasSchlessingerH0 F] (A : ArtinLocalAlg W k) : Nonempty (Unique (F.obj A)) := by
  have := (HasSchlessingerH0.nonempty_unique_residue (F := F)).some
  have : IsUnobstructedFunctor F := S.isUnobstructed_of_subsingleton
  have : IsFormallyRigidFunctor F := S.isFormallyRigid_of_subsingleton inferInstance
  obtain ⟨x⟩ := nonempty_obj_of_isUnobstructedFunctor F ⟨default⟩ A
  exact ⟨uniqueOfSubsingleton x⟩

/-- Under `(H0)`, `(H2)`, and `(H4)` with `Subsingleton (TangentSpace F)`, every surjective
morphism `p : A' ⟶ A` in `ArtinLocalAlg W k` induces an injective map `F.map p`. -/
theorem injective_map_of_subsingleton_tangentSpace (F : ArtinLocalAlg W k ⥤ Type w)
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] [HasSchlessingerH4 F]
    [Subsingleton (TangentSpace F)] {A' A : ArtinLocalAlg W k} {p : A' ⟶ A}
    (hp : Function.Surjective p.hom.left.hom) : Function.Injective (F.map p) := by
  refine surjective_induction (fun f ↦ Function.Injective (F.map f))
    (fun e _ ↦ (F.mapIso (asIso e)).toEquiv.injective) (fun {_ _ q} hq x₁ x₂ hmap ↦ ?_)
    (fun {_ _ _ f g} hf hg x y hxy ↦ hf (hg ((Functor.map_comp_apply F f g x).symm.trans
      (hxy.trans (Functor.map_comp_apply F f g y))))) hp
  let _ := hq.isAnnihilatedHom; obtain ⟨_, t, ht0, hker, _⟩ := (isSmallExtension_iff q).mp hq
  obtain ⟨v, hv, -⟩ := existsUnique_smallExtAct_eq_of_map_eq (F := F) hq ht0 hker hmap
  rw [Subsingleton.elim v 0, smallExtAct_zero] at hv; exact hv

/-- Formal rigidity criterion under Schlessinger's conditions `(H0)`, `(H2)`, and `(H4)`: `F` is
formally rigid if and only if its tangent space `TangentSpace F` is a subsingleton. -/
theorem isFormallyRigidFunctor_iff_subsingleton_tangentSpace (F : ArtinLocalAlg W k ⥤ Type w)
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] [HasSchlessingerH4 F] :
    IsFormallyRigidFunctor F ↔ Subsingleton (TangentSpace F) := by
  refine ⟨fun _ ↦ (TangentSpace.equiv F).subsingleton, fun _ ↦ ⟨fun A ↦ ?_⟩⟩
  have := (HasSchlessingerH0.nonempty_unique_residue (F := F)).some
  exact (injective_map_of_subsingleton_tangentSpace F A.toResidue_surjective).subsingleton

/-- Under `(H0)`, `(H2)`, and `(H4)`, `F` is formally rigid iff `F.obj (dualNumbers W k)` is a
subsingleton. -/
theorem isFormallyRigidFunctor_iff_subsingleton_dualNumbers (F : ArtinLocalAlg W k ⥤ Type w)
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] [HasSchlessingerH4 F] :
    IsFormallyRigidFunctor F ↔ Subsingleton (F.obj (dualNumbers W k)) :=
  (isFormallyRigidFunctor_iff_subsingleton_tangentSpace F).trans
    (TangentSpace.equiv F).subsingleton_congr

/-- Under `(H0)`, `(H2)`, and `(H4)`, `F.obj A` has a unique element for every
`A : ArtinLocalAlg W k` iff `F` is unobstructed and `TangentSpace F` is a subsingleton. -/
theorem forall_nonempty_unique_obj_iff (F : ArtinLocalAlg W k ⥤ Type w)
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] [HasSchlessingerH4 F] :
    (∀ A : ArtinLocalAlg W k, Nonempty (Unique (F.obj A))) ↔
      IsUnobstructedFunctor F ∧ Subsingleton (TangentSpace F) := by
  refine ⟨fun hU ↦ ⟨⟨fun {A' A} _ _ _ ↦ ?_⟩, ?_⟩, fun ⟨_, hTan⟩ A ↦ ?_⟩
  · have := (hU A').some; have := (hU A).some; exact ⟨default, Subsingleton.elim _ _⟩
  · have := (hU (dualNumbers W k)).some; exact (TangentSpace.equiv F).subsingleton
  · have := (HasSchlessingerH0.nonempty_unique_residue (F := F)).some
    have : IsFormallyRigidFunctor F :=
      (isFormallyRigidFunctor_iff_subsingleton_tangentSpace F).mpr hTan
    obtain ⟨x⟩ := nonempty_obj_of_isUnobstructedFunctor F ⟨default⟩ A
    exact ⟨uniqueOfSubsingleton x⟩

end Characterizations

section CharacterizationWitnesses
variable (W : Type u) [CommRing W] (k : Type v) [Field k] [Algebra W k]

/-- Constant singleton deformation functor `A ↦ PUnit` on `ArtinLocalAlg W k`. -/
def trivialRigidDefFunctor : ArtinLocalAlg W k ⥤ Type := (Functor.const _).obj PUnit

/-- Unfolding formula for the object values of `trivialRigidDefFunctor`. -/
theorem trivialRigidDefFunctor_def (A : ArtinLocalAlg W k) :
    (trivialRigidDefFunctor W k).obj A = PUnit := rfl

/-- `trivialRigidDefFunctor W k` is formally rigid. -/
instance instIsFormallyRigidFunctorTrivialRigidDefFunctor :
    IsFormallyRigidFunctor (trivialRigidDefFunctor W k) :=
  ⟨fun _ ↦ inferInstanceAs (Subsingleton PUnit)⟩

/-- `trivialRigidDefFunctor W k` is unobstructed. -/
instance instIsUnobstructedFunctorTrivialRigidDefFunctor :
    IsUnobstructedFunctor (trivialRigidDefFunctor W k) := ⟨fun _ _ _ ↦ ⟨PUnit.unit, rfl⟩⟩

/-- Positive `[Nontrivial]` witness for `IsSurjectivelyUnobstructedFunctor`. -/
instance instIsSurjectivelyUnobstructedFunctorMaxIdeal :
    IsSurjectivelyUnobstructedFunctor (maxIdealDefFunctor W k) :=
  IsUnobstructedFunctor.toIsSurjectivelyUnobstructedFunctor

/-- Positive `[Nontrivial]` witness for `IsSquareZeroUnobstructedFunctor`. -/
instance instIsSquareZeroUnobstructedFunctorMaxIdeal :
    IsSquareZeroUnobstructedFunctor (maxIdealDefFunctor W k) :=
  IsSurjectivelyUnobstructedFunctor.isSquareZeroUnobstructed

/-- Negative `[Nontrivial]` witness for `IsSquareZeroUnobstructedFunctor`. -/
theorem not_isSquareZeroUnobstructedFunctor_sqZeroMaxIdealDefFunctor :
    ¬ IsSquareZeroUnobstructedFunctor (sqZeroMaxIdealDefFunctor W k) :=
  fun h ↦ not_isUnobstructedFunctor_sqZeroMaxIdealDefFunctor W k
    ((isSquareZeroUnobstructedFunctor_iff_isUnobstructedFunctor _).mp h)

/-- Negative witness: `sqZeroMaxIdealDefFunctor W k` is not surjectively unobstructed. -/
theorem not_isSurjectivelyUnobstructedFunctor_sqZeroMaxIdealDefFunctor :
    ¬ IsSurjectivelyUnobstructedFunctor (sqZeroMaxIdealDefFunctor W k) :=
  fun h ↦ not_isUnobstructedFunctor_sqZeroMaxIdealDefFunctor W k
    ((isSurjectivelyUnobstructedFunctor_iff_isUnobstructedFunctor _).mp h)

/-- Negative `[Nontrivial]` witness for `IsFormallyRigidFunctor` on `maxIdealDefFunctor W k`. -/
theorem not_isFormallyRigidFunctor_maxIdealDefFunctor :
    ¬ IsFormallyRigidFunctor (maxIdealDefFunctor W k) := by
  rw [isFormallyRigidFunctor_iff_subsingleton_tangentSpace]
  exact fun _ ↦ not_subsingleton k (maxIdealTangentLinearEquiv W k).symm.toEquiv.subsingleton

/-- Non-vacuity witness for `SmallExtObstructionTheory` on `sqZeroMaxIdealDefFunctor W k`. -/
noncomputable def sqZeroMaxIdealSmallExtObstructionTheory :
    SmallExtObstructionTheory (sqZeroMaxIdealDefFunctor W k)
      (TangentSpace (sqZeroMaxIdealDefFunctor W k)) k :=
  SmallExtObstructionTheory.ofCompleteObstructionTheory (sqZeroMaxIdealObstructionTheory W k)
    (isComplete_sqZeroMaxIdealObstructionTheory W k)

end CharacterizationWitnesses
end Deformation
