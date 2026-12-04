module

public import PaperLib.AlgebraicGeometry.Deformation.InfinitesimalLifting
public import PaperLib.AlgebraicGeometry.DeformationTheory.ObstructionTheory

/-!
# Small-Extension Lifting Fibers as Obstructed Additive Torsors

Bridges Fantechi–Manetti linear obstruction theories
(`PaperLib.AlgebraicGeometry.DeformationTheory.ObstructionTheory`) and small-extension tangent
actions (`PaperLib.AlgebraicGeometry.DeformationTheory.HullMorphism`) to the obstructed additive
torsor calculus (`TauCeti.Deformation.IsObstructedAddTorsor` and
`TauCeti.Deformation.ObstructedTorsorHom` in
`PaperLib.AlgebraicGeometry.Deformation.InfinitesimalLifting`):

1. **`SmallExtLiftFiber` and additive tangent action**:
   For an annihilated extension `p : A' ⟶ A`, kernel element `t : AnnihilatedKer p`, and base
   deformation `x : F.obj A`, `SmallExtLiftFiber F t x` carries a canonical `AddAction` of
   `TangentSpace F` via `smallExtAct p t`.
2. **`IsObstructedAddTorsor` and `ObstructedTorsorHom` comparison**:
   Along any small extension `p : A' ⟶ A` with generator `t ≠ 0`, when `F` satisfies `(H0)`,
   `(H2)`, and `(H4)` and `O : ObstructionTheory F V` is complete, `SmallExtLiftFiber F tKer x` is
   an `IsObstructedAddTorsor (TangentSpace F)` with obstruction `O.ob p x`
   (`isObstructedAddTorsor_smallExtLiftFiber`), and any `ObstructionTheory.IsCompatible O_F O_G η ω`
   induces an equivariant `ObstructedTorsorHom` (`smallExtObstructedTorsorHom`).

## Main declarations

- `Deformation.SmallExtLiftFiber`,
  `Deformation.SmallExtLiftFiber.map`,
  `Deformation.SmallExtLiftFiber.instAddAction`,
  `Deformation.isObstructedAddTorsor_smallExtLiftFiber`,
  `Deformation.smallExtObstructedTorsorHom`,
  `Deformation.nonempty_smallExtLiftFiber_maxIdealDefFunctor`,
  `Deformation.isEmpty_smallExtLiftFiber_sqZeroMaxIdeal_eps`.
-/

@[expose] public section
open CategoryTheory IsLocalRing
open scoped Polynomial DualNumber TensorProduct
universe u v w z z'

namespace Deformation
open TauCeti.Deformation TauCeti.Deformation.ArtinLocalAlg

section SmallExtObstructedTorsor
variable {W : Type u} [CommRing W] {k : Type v} [Field k] [Algebra W k]

/-- Lifting fiber `{x' : F.obj A' // F.map p x' = x}` of `x : F.obj A` along `p : A' ⟶ A`
indexed by a kernel element `t : AnnihilatedKer p` determining the `TangentSpace F` action. -/
@[ext] structure SmallExtLiftFiber (F : ArtinLocalAlg W k ⥤ Type w) {A' A : ArtinLocalAlg W k}
    {p : A' ⟶ A} (_t : AnnihilatedKer p) (x : F.obj A) where
  /-- Underlying lifted deformation in `F.obj A'`. -/
  val : F.obj A'
  /-- Proof that `val` maps to `x` along `p`. -/
  map_eq : F.map p val = x

namespace SmallExtLiftFiber

/-- Map on `SmallExtLiftFiber` induced by a natural transformation `η : F ⟶ G`. -/
def map {F G : ArtinLocalAlg W k ⥤ Type w} (η : F ⟶ G)
    {A' A : ArtinLocalAlg W k} {p : A' ⟶ A} (t : AnnihilatedKer p) (x : F.obj A)
    (y : SmallExtLiftFiber F t x) : SmallExtLiftFiber G t (η.app A x) where
  val := η.app A' y.val
  map_eq := (NatTrans.naturality_apply η p y.val).symm.trans (congrArg (η.app A) y.map_eq)

/-- Underlying lifted element of `SmallExtLiftFiber.map η t x y`. -/
@[simp, grind =] theorem map_val {F G : ArtinLocalAlg W k ⥤ Type w} (η : F ⟶ G)
    {A' A : ArtinLocalAlg W k} {p : A' ⟶ A} (t : AnnihilatedKer p) (x : F.obj A)
    (y : SmallExtLiftFiber F t x) : (SmallExtLiftFiber.map η t x y).val = η.app A' y.val := rfl

/-- Additive group action of `TangentSpace F` on `SmallExtLiftFiber F t x` via `smallExtAct p t`. -/
noncomputable instance instAddAction (F : ArtinLocalAlg W k ⥤ Type w)
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] {A' A : ArtinLocalAlg W k} {p : A' ⟶ A}
    [IsAnnihilatedHom p] (t : AnnihilatedKer p) (x : F.obj A) :
    AddAction (TangentSpace F) (SmallExtLiftFiber F t x) where
  vadd v y := ⟨smallExtAct p t v y.val, (smallExtAct_map p t v y.val).trans y.map_eq⟩
  zero_vadd y := SmallExtLiftFiber.ext (smallExtAct_zero p t y.val)
  add_vadd u v y := SmallExtLiftFiber.ext (smallExtAct_add p t u v y.val)

/-- Underlying lifted element of the tangent action `v +ᵥ y` on `SmallExtLiftFiber`. -/
@[simp, grind =] theorem vadd_val {F : ArtinLocalAlg W k ⥤ Type w}
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] {A' A : ArtinLocalAlg W k} {p : A' ⟶ A}
    [IsAnnihilatedHom p] (t : AnnihilatedKer p) (x : F.obj A) (v : TangentSpace F)
    (y : SmallExtLiftFiber F t x) : (v +ᵥ y).val = smallExtAct p t v y.val := rfl

end SmallExtLiftFiber

/-- Along any small extension `p : A' ⟶ A` with nonzero kernel generator `t`, a functor `F`
satisfying `(H0)`, `(H2)`, and `(H4)` equipped with a complete obstruction theory `O` makes
`SmallExtLiftFiber` an `IsObstructedAddTorsor` with obstruction `O.ob p x`. -/
theorem isObstructedAddTorsor_smallExtLiftFiber {F : ArtinLocalAlg W k ⥤ Type w}
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] [HasSchlessingerH4 F]
    {V : Type z} [AddCommGroup V] [Module k V] {O : ObstructionTheory F V} (hO : O.IsComplete)
    {A' A : ArtinLocalAlg W k} {p : A' ⟶ A} (hp : IsSmallExtension p) [IsAnnihilatedHom p]
    {t : A'.obj.left} (ht0 : t ≠ 0) (hker : RingHom.ker p.hom.left.hom = Ideal.span {t})
    (x : F.obj A) :
    IsObstructedAddTorsor (TangentSpace F)
      (SmallExtLiftFiber F (⟨t, hker.symm ▸ Ideal.mem_span_singleton_self t⟩ : AnnihilatedKer p) x)
      (O.ob p x) := by
  let tKer : AnnihilatedKer p := ⟨t, hker.symm ▸ Ideal.mem_span_singleton_self t⟩
  refine ⟨?_, fun y₀ ↦ ⟨fun v₁ v₂ hv ↦ ?_, fun y ↦ ?_⟩⟩
  · rw [hO.ob_eq_zero_iff p x]
    exact ⟨fun ⟨⟨x', hx'⟩⟩ ↦ ⟨x', hx'⟩, fun ⟨x', hx'⟩ ↦ ⟨⟨x', hx'⟩⟩⟩
  · obtain ⟨_, _, huniq⟩ := existsUnique_smallExtAct_eq_of_map_eq (F := F) hp ht0 hker
      (x'₁ := y₀.val) (x'₂ := (v₁ +ᵥ y₀).val) (smallExtAct_map p tKer v₁ y₀.val).symm
    exact (huniq v₁ rfl).trans (huniq v₂ (congrArg SmallExtLiftFiber.val hv).symm).symm
  · obtain ⟨v, hv⟩ := (existsUnique_smallExtAct_eq_of_map_eq (F := F) hp ht0 hker
      (y₀.map_eq.trans y.map_eq.symm)).exists
    exact ⟨v, SmallExtLiftFiber.ext hv⟩

/-- Compatible obstruction theories `ObstructionTheory.IsCompatible O_F O_G η ω` induce an
equivariant `ObstructedTorsorHom` between small-extension lifting fibers. -/
noncomputable def smallExtObstructedTorsorHom {F G : ArtinLocalAlg W k ⥤ Type w}
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] [HasSchlessingerH0 G] [HasSchlessingerH2 G]
    {V_F : Type z} [AddCommGroup V_F] [Module k V_F]
    {V_G : Type z'} [AddCommGroup V_G] [Module k V_G]
    (O_F : ObstructionTheory F V_F) (O_G : ObstructionTheory G V_G)
    {η : F ⟶ G} {ω : V_F →ₗ[k] V_G} (hcompat : ObstructionTheory.IsCompatible O_F O_G η ω)
    {A' A : ArtinLocalAlg W k} {p : A' ⟶ A} [IsAnnihilatedHom p] (t : AnnihilatedKer p)
    (x : F.obj A) :
    ObstructedTorsorHom k (TangentSpace F) (TangentSpace G)
      (SmallExtLiftFiber F t x) (SmallExtLiftFiber G t (η.app A x))
      (O_F.ob p x) (O_G.ob p (η.app A x)) where
  mapLift := SmallExtLiftFiber.map η t x
  mapTangent := TangentSpace.mapLinear η
  mapObstruction := LinearMap.rTensor (AnnihilatedKer p) ω
  map_ob := (hcompat.ob_app_eq p x).symm
  map_vadd v y := SmallExtLiftFiber.ext (app_smallExtAct η p t v y.val)

/-- Definitional characterization of the lift map of `smallExtObstructedTorsorHom`. -/
theorem smallExtObstructedTorsorHom_def {F G : ArtinLocalAlg W k ⥤ Type w}
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] [HasSchlessingerH0 G] [HasSchlessingerH2 G]
    {V_F : Type z} [AddCommGroup V_F] [Module k V_F]
    {V_G : Type z'} [AddCommGroup V_G] [Module k V_G]
    (O_F : ObstructionTheory F V_F) (O_G : ObstructionTheory G V_G)
    {η : F ⟶ G} {ω : V_F →ₗ[k] V_G} (hcompat : ObstructionTheory.IsCompatible O_F O_G η ω)
    {A' A : ArtinLocalAlg W k} {p : A' ⟶ A} [IsAnnihilatedHom p] (t : AnnihilatedKer p)
    (x : F.obj A) :
    (smallExtObstructedTorsorHom O_F O_G hcompat t x).mapLift = SmallExtLiftFiber.map η t x := rfl

/-- Underlying lifted element of `(smallExtObstructedTorsorHom O_F O_G hcompat t x).mapLift y`. -/
@[simp, grind =] theorem smallExtObstructedTorsorHom_mapLift_val {F G : ArtinLocalAlg W k ⥤ Type w}
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] [HasSchlessingerH0 G] [HasSchlessingerH2 G]
    {V_F : Type z} [AddCommGroup V_F] [Module k V_F]
    {V_G : Type z'} [AddCommGroup V_G] [Module k V_G]
    (O_F : ObstructionTheory F V_F) (O_G : ObstructionTheory G V_G)
    {η : F ⟶ G} {ω : V_F →ₗ[k] V_G} (hcompat : ObstructionTheory.IsCompatible O_F O_G η ω)
    {A' A : ArtinLocalAlg W k} {p : A' ⟶ A} [IsAnnihilatedHom p] (t : AnnihilatedKer p)
    (x : F.obj A) (y : SmallExtLiftFiber F t x) :
    ((smallExtObstructedTorsorHom O_F O_G hcompat t x).mapLift y).val = η.app A' y.val := rfl

end SmallExtObstructedTorsor

section Witnesses

/-- Positive `[Nontrivial]` witness: every `SmallExtLiftFiber` of `maxIdealDefFunctor W k` along a
small extension is nonempty. -/
theorem nonempty_smallExtLiftFiber_maxIdealDefFunctor (W : Type u) [CommRing W] (k : Type v)
    [Field k] [Algebra W k] {A' A : ArtinLocalAlg W k} {p : A' ⟶ A} (hp : IsSmallExtension p)
    (t : AnnihilatedKer p) (x : (maxIdealDefFunctor W k).obj A) :
    Nonempty (SmallExtLiftFiber (maxIdealDefFunctor W k) t x) :=
  let ⟨x', hx'⟩ := IsUnobstructedFunctor.surjective_map_of_isSmallExtension p hp x
  ⟨⟨x', hx'⟩⟩

/-- Negative `[Nontrivial]` witness: for `sqZeroMaxIdealDefFunctor W k`, the lifting fiber of `ε`
along `cubeAlgToDualNumbers W k` is empty. -/
theorem isEmpty_smallExtLiftFiber_sqZeroMaxIdeal_eps (W : Type u) [CommRing W] (k : Type v)
    [Field k] [Algebra W k] (t : AnnihilatedKer (cubeAlgToDualNumbers W k)) :
    IsEmpty (SmallExtLiftFiber (sqZeroMaxIdealDefFunctor W k) t
      (sqZeroMaxIdealDualNumbersEps W k)) :=
  ⟨fun ⟨x', hx'⟩ ↦ not_exists_map_cubeAlgToDualNumbers_eq_eps W k ⟨x', hx'⟩⟩

end Witnesses
end Deformation
