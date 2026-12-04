module

public import PaperLib.Topology.Algebra.BinaryAction.Basic
public import TauCeti.Topology.Homotopy.MappingPath.LiftingFunction

/-!
# Bi-Equivariant Homotopies, Lifting Functions, and Hurewicz Fibrations

This module develops homotopy theory and Hurewicz fibrations in the category of binary `G`-spaces.

Given a topological monoid `G` and continuous binary `G`-spaces `T` and `Y` (in particular the path
space `Y^I = C(I, Y)` over the unit interval `I = unitInterval`), pointwise application
`(bact g α α') t := bact g (α t) (α' t)` makes `C(T, Y)` a binary `G`-space, jointly continuous
whenever `T` is locally compact (`PaperLib.BinaryAction.instContinuousContinuousMap`) and
distributive whenever `Y` is distributive (`PaperLib.BinaryAction.instDistributiveContinuousMap`).

A **bi-equivariant homotopy** `PaperLib.BinaryHomotopy G f₀ f₁` between continuous bi-equivariant
maps `f₀ f₁ : PaperLib.BinaryActionHom G X Y` is a homotopy `H : ContinuousMap.Homotopy` that is
slicewise bi-equivariant at every time `t : I`. A continuous bi-equivariant map
`p : PaperLib.BinaryActionHom G E B` has the **bi-equivariant homotopy lifting property**
(`PaperLib.HasBinaryHomotopyLiftingProperty G p X`) with respect to `X` if every such homotopy `H`
starting at `p ∘ f` lifts to a slicewise bi-equivariant homotopy starting at `f`. A
**bi-equivariant Hurewicz fibration** `PaperLib.IsBinaryHurewiczFibration.{w} G p` is a continuous
bi-equivariant map with this lifting property for all continuous binary `G`-spaces in `Type w`.

By restricting to the bi-invariant mapping-path subspace
`PaperLib.mappingPathSubspace G p := {(e, α) ∈ E × C(I, B) | α 0 = p e}`, we characterize
bi-equivariant Hurewicz fibrations intrinsically in terms of **bi-equivariant lifting functions**
`PaperLib.BinaryLiftingFunction G p`, establish universe independence, deduce that every
bi-equivariant Hurewicz fibration is an ordinary `TauCeti.IsHurewiczFibration`, and recover the
classical Hurewicz characterization under trivial binary actions.

## Main definitions

- `PaperLib.BinaryAction.instContinuousMap`, `PaperLib.BinaryAction.instContinuousContinuousMap`,
  `PaperLib.BinaryAction.instDistributiveContinuousMap`: pointwise binary action on `C(T, Y)`.
- `PaperLib.BinaryActionHom.postcomp`: postcomposition with `p : PaperLib.BinaryActionHom G E B`
  as a continuous bi-equivariant map `C(T, E) → C(T, B)`.
- `PaperLib.BinaryHomotopy`, `PaperLib.BinaryHomotopic`: slicewise bi-equivariant homotopies and
  the bi-equivariant homotopy relation.
- `PaperLib.HasBinaryHomotopyLiftingProperty`, `PaperLib.IsBinaryHurewiczFibration`: bi-equivariant
  homotopy lifting property and bi-equivariant Hurewicz `G`-fibrations.
- `PaperLib.mappingPathSubspace`, `PaperLib.mappingPathSubspaceHomeomorph`: bi-invariant
  mapping-path subspace `Δ(p) ⊆ E × C(I, B)` and its homeomorphism to `TauCeti.MappingPathSpace`.
- `PaperLib.BinaryLiftingFunction`, `PaperLib.BinaryLiftingFunction.lift`,
  `PaperLib.BinaryLiftingFunction.toLiftingFunction`, `PaperLib.BinaryLiftingFunction.liftFamily`,
  `PaperLib.BinaryLiftingFunction.ofLiftingFunction`: bi-equivariant lifting functions.

## Main results

- `PaperLib.HasBinaryHomotopyLiftingProperty.exists_lift_iff_of_binaryHomotopic`: invariance of
  liftability under bi-equivariant homotopy.
- `PaperLib.isBinaryHurewiczFibration_iff_nonempty_binaryLiftingFunction`: intrinsic
  characterization of bi-equivariant Hurewicz fibrations via bi-equivariant lifting functions.
- `PaperLib.IsBinaryHurewiczFibration.up`, `PaperLib.IsBinaryHurewiczFibration.down`: universe
  independence of bi-equivariant Hurewicz fibrations.
- `PaperLib.IsBinaryHurewiczFibration.toIsHurewiczFibration`: every bi-equivariant Hurewicz
  fibration is an ordinary `TauCeti.IsHurewiczFibration`.
- `PaperLib.isBinaryHurewiczFibration_trivial_iff`: equivalence with `TauCeti.IsHurewiczFibration`
  under trivial binary actions.

## References

- P. S. Gevorgyan, *Bi-equivariant fibrations*, Topology and its Applications 329 (2023), 108361,
  DOI `10.1016/j.topol.2022.108361`.
- W. Hurewicz, *On the concept of fiber space*, Proceedings of the National Academy of Sciences
  41 (1955), no. 11, 956–961, DOI `10.1073/pnas.41.11.956`.
- S. Waner, *Equivariant fibrations and transfer*, Transactions of the American Mathematical
  Society 258 (1980), no. 2, 351–368, DOI `10.1090/s0002-9947-1980-0558179-9`.
- T. tom Dieck, *Transformation Groups*, De Gruyter Studies in Mathematics 8, Walter de Gruyter,
  Berlin, 1987, DOI `10.1515/9783110858372`.
- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN `0-521-79540-0`.
- R. Engelking, *General Topology*, 2nd ed., Sigma Series in Pure Mathematics 6, Heldermann
  Verlag, Berlin, 1989, ISBN `3-88538-006-4`.
-/

public section

namespace PaperLib

open BinaryAction Set TauCeti unitInterval

universe u v w w'

section FunctionSpace

namespace BinaryAction

/-- Pointwise binary action of a topological monoid `G` on the continuous function space
`C(T, Y)` equipped with the compact-open topology. -/
instance instContinuousMap {G T Y : Type*} [Monoid G] [TopologicalSpace G] [TopologicalSpace T]
    [TopologicalSpace Y] [BinaryAction G Y] [ContinuousBinaryAction G Y] :
    BinaryAction G C(T, Y) where
  bact g α α' :=
    ⟨fun t ↦ bact g (α t) (α' t),
      continuous_bact_of_continuous continuous_const α.continuous α'.continuous⟩
  one_bact' _ _ := ContinuousMap.ext fun _ ↦ one_bact _ _
  mul_bact' g h _ _ := ContinuousMap.ext fun _ ↦ mul_bact g h _ _

@[simp]
theorem bact_continuousMap_apply {G T Y : Type*} [Monoid G] [TopologicalSpace G]
    [TopologicalSpace T] [TopologicalSpace Y] [BinaryAction G Y] [ContinuousBinaryAction G Y]
    (g : G) (α α' : C(T, Y)) (t : T) :
    bact g α α' t = bact g (α t) (α' t) :=
  rfl

/-- Joint continuity of the pointwise binary action on `C(T, Y)` when `T` is locally compact
(for instance, `T = unitInterval`). -/
instance instContinuousContinuousMap {G T Y : Type*} [Monoid G] [TopologicalSpace G]
    [TopologicalSpace T] [TopologicalSpace Y] [LocallyCompactSpace T] [BinaryAction G Y]
    [ContinuousBinaryAction G Y] :
    ContinuousBinaryAction G C(T, Y) where
  continuous_bact := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact continuous_bact_of_continuous (continuous_fst.comp continuous_fst)
      (continuous_eval.comp
        ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd))
      (continuous_eval.comp
        ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd))

/-- Pointwise binary action on `C(T, Y)` preserves distributivity. -/
instance instDistributiveContinuousMap {G T Y : Type*} [Monoid G] [TopologicalSpace G]
    [TopologicalSpace T] [TopologicalSpace Y] [BinaryAction G Y] [ContinuousBinaryAction G Y]
    [IsDistributiveBinaryAction G Y] :
    IsDistributiveBinaryAction G C(T, Y) where
  bact_dist g h α α' α'' := ContinuousMap.ext fun t ↦ bact_dist g h (α t) (α' t) (α'' t)

end BinaryAction

/-- Postcomposition with `p : BinaryActionHom G E B` gives a continuous bi-equivariant map
`C(T, E) → C(T, B)`. -/
@[expose] def BinaryActionHom.postcomp {G : Type*} [Monoid G] [TopologicalSpace G]
    {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] [BinaryAction G E] [BinaryAction G B]
    [ContinuousBinaryAction G E] [ContinuousBinaryAction G B] (p : BinaryActionHom G E B)
    (T : Type*) [TopologicalSpace T] :
    BinaryActionHom G C(T, E) C(T, B) where
  toContinuousMap := ⟨p.toContinuousMap.comp, ContinuousMap.continuous_postcomp p.toContinuousMap⟩
  map_bact' g α α' := ContinuousMap.ext fun t ↦ p.map_bact g (α t) (α' t)

@[simp]
theorem BinaryActionHom.postcomp_apply {G : Type*} [Monoid G] [TopologicalSpace G]
    {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] [BinaryAction G E] [BinaryAction G B]
    [ContinuousBinaryAction G E] [ContinuousBinaryAction G B] (p : BinaryActionHom G E B)
    (T : Type*) [TopologicalSpace T] (α : C(T, E)) :
    p.postcomp T α = p.toContinuousMap.comp α :=
  rfl

end FunctionSpace

section BinaryHomotopyDefs

/-- A **bi-equivariant homotopy** between continuous bi-equivariant maps
`f₀, f₁ : BinaryActionHom G X Y` is a homotopy `H : ContinuousMap.Homotopy` whose time slices
`x ↦ H (t, x)` are `G`-bi-equivariant for every `t : I`. -/
structure BinaryHomotopy (G : Type*) [Monoid G] {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [BinaryAction G X] [BinaryAction G Y]
    (f₀ f₁ : BinaryActionHom G X Y)
    extends ContinuousMap.Homotopy f₀.toContinuousMap f₁.toContinuousMap where
  /-- Each time slice `x ↦ toFun (t, x)` is `G`-bi-equivariant. -/
  slice_bact' : ∀ (t : I) (g : G) (x x' : X),
    toFun (t, bact g x x') = bact g (toFun (t, x)) (toFun (t, x'))

namespace BinaryHomotopy

section Basic

variable {G : Type*} [Monoid G] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [BinaryAction G X] [BinaryAction G Y] {f₀ f₁ : BinaryActionHom G X Y}

/-- Function-like coercion for bi-equivariant homotopies. -/
instance : FunLike (BinaryHomotopy G f₀ f₁) (I × X) Y where
  coe H := H.toFun
  coe_injective H₁ H₂ h := by
    obtain ⟨⟨⟨_, _⟩, _, _⟩, _⟩ := H₁
    obtain ⟨⟨⟨_, _⟩, _, _⟩, _⟩ := H₂
    congr

/-- Homotopy-like instance registering continuity and endpoint conditions of `BinaryHomotopy`. -/
instance : ContinuousMap.HomotopyLike (BinaryHomotopy G f₀ f₁)
    f₀.toContinuousMap f₁.toContinuousMap where
  map_continuous H := H.continuous_toFun
  map_zero_left H := H.map_zero_left
  map_one_left H := H.map_one_left

@[ext]
theorem ext {H₁ H₂ : BinaryHomotopy G f₀ f₁} (h : ∀ z : I × X, H₁ z = H₂ z) : H₁ = H₂ :=
  DFunLike.ext H₁ H₂ h

@[simp]
theorem apply_zero (H : BinaryHomotopy G f₀ f₁) (x : X) : H (0, x) = f₀ x :=
  H.map_zero_left x

@[simp]
theorem apply_one (H : BinaryHomotopy G f₀ f₁) (x : X) : H (1, x) = f₁ x :=
  H.map_one_left x

/-- Each time slice of a `BinaryHomotopy` commutes with the binary action. -/
@[simp]
theorem slice_bact (H : BinaryHomotopy G f₀ f₁) (t : I) (g : G) (x x' : X) :
    H (t, bact g x x') = bact g (H (t, x)) (H (t, x')) :=
  H.slice_bact' t g x x'

/-- Constant bi-equivariant homotopy from `f` to `f`. -/
@[expose] def refl (f : BinaryActionHom G X Y) : BinaryHomotopy G f f where
  toHomotopy := ContinuousMap.Homotopy.refl f.toContinuousMap
  slice_bact' _ g x x' := f.map_bact g x x'

@[simp]
theorem refl_apply (f : BinaryActionHom G X Y) (t : I) (x : X) : refl f (t, x) = f x :=
  rfl

/-- Time-reversal symmetry of a `BinaryHomotopy`. -/
@[expose] def symm (H : BinaryHomotopy G f₀ f₁) : BinaryHomotopy G f₁ f₀ where
  toHomotopy := H.toHomotopy.symm
  slice_bact' t g x x' := H.slice_bact (σ t) g x x'

@[simp]
theorem symm_apply (H : BinaryHomotopy G f₀ f₁) (t : I) (x : X) :
    H.symm (t, x) = H (σ t, x) :=
  rfl

end Basic

end BinaryHomotopy

/-- Two continuous bi-equivariant maps `f₀, f₁ : BinaryActionHom G X Y` are **bi-equivariantly
homotopic** if there exists a `BinaryHomotopy G f₀ f₁` between them. -/
@[expose] def BinaryHomotopic (G : Type*) [Monoid G] {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [BinaryAction G X] [BinaryAction G Y]
    (f₀ f₁ : BinaryActionHom G X Y) : Prop :=
  Nonempty (BinaryHomotopy G f₀ f₁)

/-- Definitional characterization of `BinaryHomotopic`. -/
theorem binaryHomotopic_def (G : Type*) [Monoid G] {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [BinaryAction G X] [BinaryAction G Y]
    (f₀ f₁ : BinaryActionHom G X Y) :
    BinaryHomotopic G f₀ f₁ = Nonempty (BinaryHomotopy G f₀ f₁) :=
  rfl

@[simp]
theorem binaryHomotopic_iff {G : Type*} [Monoid G] {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [BinaryAction G X] [BinaryAction G Y]
    {f₀ f₁ : BinaryActionHom G X Y} :
    BinaryHomotopic G f₀ f₁ ↔ Nonempty (BinaryHomotopy G f₀ f₁) :=
  Iff.rfl

section BinaryHomotopicLemmas

variable {G : Type*} [Monoid G] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [BinaryAction G X] [BinaryAction G Y]

/-- Bi-equivariant homotopy is reflexive. -/
theorem BinaryHomotopic.refl (f : BinaryActionHom G X Y) : BinaryHomotopic G f f :=
  ⟨BinaryHomotopy.refl f⟩

/-- Bi-equivariant homotopy is symmetric. -/
theorem BinaryHomotopic.symm {f₀ f₁ : BinaryActionHom G X Y} (h : BinaryHomotopic G f₀ f₁) :
    BinaryHomotopic G f₁ f₀ :=
  ⟨h.some.symm⟩

/-- Note comparing slicewise bi-equivariant homotopy with product-action bi-equivariance on
`I × X` equipped with `BinaryAction.trivial G I`: product-action bi-equivariance implies slicewise
bi-equivariance, while the converse can fail when `Y` carries a non-unary binary action. -/
theorem isSliceBiEquivariant_of_isBiEquivariant_prod_trivial {H : C(I × X, Y)}
    (h : @IsBiEquivariant G _ (I × X) Y
      (@BinaryAction.instProd G I X _ (BinaryAction.trivial G I) _) _ H) :
    ∀ (t : I) (g : G) (x x' : X), H (t, bact g x x') = bact g (H (t, x)) (H (t, x')) :=
  fun t g x x' ↦ h g (t, x) (t, x')

end BinaryHomotopicLemmas

end BinaryHomotopyDefs

section HomotopyLiftingAndFibration

/-- A continuous bi-equivariant map `p : BinaryActionHom G E B` has the **bi-equivariant homotopy
lifting property** with respect to a binary `G`-space `X` if every continuous homotopy
`H : C(I × X, B)` that is slicewise `G`-bi-equivariant and satisfies `H (0, x) = p (f x)` lifts to
a slicewise `G`-bi-equivariant homotopy `G' : C(I × X, E)` starting at `f`. -/
@[expose]
def HasBinaryHomotopyLiftingProperty (G : Type*) [Monoid G]
    {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [BinaryAction G E] [BinaryAction G B] (p : BinaryActionHom G E B)
    (X : Type w) [TopologicalSpace X] [BinaryAction G X] : Prop :=
  ∀ (f : BinaryActionHom G X E) (H : C(I × X, B)),
    (∀ (t : I) (g : G) (x x' : X), H (t, bact g x x') = bact g (H (t, x)) (H (t, x'))) →
    (∀ x : X, H (0, x) = p (f x)) →
    ∃ G' : C(I × X, E),
      (∀ (t : I) (g : G) (x x' : X), G' (t, bact g x x') = bact g (G' (t, x)) (G' (t, x'))) ∧
      ((p : E → B) ∘ G' = H) ∧
      (∀ x : X, G' (0, x) = f x)

/-- Definitional characterization of `HasBinaryHomotopyLiftingProperty`. -/
theorem hasBinaryHomotopyLiftingProperty_def (G : Type*) [Monoid G]
    {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [BinaryAction G E] [BinaryAction G B] (p : BinaryActionHom G E B)
    (X : Type w) [TopologicalSpace X] [BinaryAction G X] :
    HasBinaryHomotopyLiftingProperty G p X =
      (∀ (f : BinaryActionHom G X E) (H : C(I × X, B)),
        (∀ (t : I) (g : G) (x x' : X), H (t, bact g x x') = bact g (H (t, x)) (H (t, x'))) →
        (∀ x : X, H (0, x) = p (f x)) →
        ∃ G' : C(I × X, E),
          (∀ (t : I) (g : G) (x x' : X), G' (t, bact g x x') = bact g (G' (t, x)) (G' (t, x'))) ∧
          ((p : E → B) ∘ G' = H) ∧
          (∀ x : X, G' (0, x) = f x)) :=
  rfl

/-- Equivalence characterization of `HasBinaryHomotopyLiftingProperty`. -/
theorem hasBinaryHomotopyLiftingProperty_iff (G : Type*) [Monoid G]
    {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [BinaryAction G E] [BinaryAction G B] (p : BinaryActionHom G E B)
    (X : Type w) [TopologicalSpace X] [BinaryAction G X] :
    HasBinaryHomotopyLiftingProperty G p X ↔
      ∀ (f : BinaryActionHom G X E) (H : C(I × X, B)),
        (∀ (t : I) (g : G) (x x' : X), H (t, bact g x x') = bact g (H (t, x)) (H (t, x'))) →
        (∀ x : X, H (0, x) = p (f x)) →
        ∃ G' : C(I × X, E),
          (∀ (t : I) (g : G) (x x' : X), G' (t, bact g x x') = bact g (G' (t, x)) (G' (t, x'))) ∧
          ((p : E → B) ∘ G' = H) ∧
          (∀ x : X, G' (0, x) = f x) :=
  Iff.rfl

/-- A continuous bi-equivariant map `p : BinaryActionHom G E B` is a **bi-equivariant Hurewicz
$G$-fibration** (for test spaces in `Type w₀`) if it has the bi-equivariant homotopy lifting
property with respect to every continuous binary `G`-space `X` in `Type w₀`. -/
@[expose]
def IsBinaryHurewiczFibration.{w₀, uG, uE, uB} (G : Type uG) [Monoid G] [TopologicalSpace G]
    {E : Type uE} {B : Type uB} [TopologicalSpace E] [TopologicalSpace B]
    [BinaryAction G E] [BinaryAction G B] (p : BinaryActionHom G E B) : Prop :=
  ∀ (X : Type w₀) [TopologicalSpace X] [BinaryAction G X] [ContinuousBinaryAction G X],
    HasBinaryHomotopyLiftingProperty G p X

/-- Definitional characterization of `IsBinaryHurewiczFibration`. -/
theorem isBinaryHurewiczFibration_def (G : Type*) [Monoid G] [TopologicalSpace G]
    {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [BinaryAction G E] [BinaryAction G B] (p : BinaryActionHom G E B) :
    IsBinaryHurewiczFibration.{w} G p =
      ∀ (X : Type w) [TopologicalSpace X] [BinaryAction G X] [ContinuousBinaryAction G X],
        HasBinaryHomotopyLiftingProperty G p X :=
  rfl

/-- Characterization of `IsBinaryHurewiczFibration`. -/
theorem isBinaryHurewiczFibration_iff (G : Type*) [Monoid G] [TopologicalSpace G]
    {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [BinaryAction G E] [BinaryAction G B] (p : BinaryActionHom G E B) :
    IsBinaryHurewiczFibration.{w} G p ↔
      ∀ (X : Type w) [TopologicalSpace X] [BinaryAction G X] [ContinuousBinaryAction G X],
        HasBinaryHomotopyLiftingProperty G p X :=
  Iff.rfl

/-- Liftability along a map with the bi-equivariant homotopy lifting property with respect to `X` is
invariant under bi-equivariant homotopy of `X → B`. -/
theorem HasBinaryHomotopyLiftingProperty.exists_lift_iff_of_binaryHomotopic
    {G : Type*} [Monoid G] {E : Type u} {B : Type v} {X : Type w}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace X]
    [BinaryAction G E] [BinaryAction G B] [BinaryAction G X]
    {p : BinaryActionHom G E B} (hp : HasBinaryHomotopyLiftingProperty G p X)
    {f₀ f₁ : BinaryActionHom G X B} (h : BinaryHomotopic G f₀ f₁) :
    (∃ f₀' : BinaryActionHom G X E, p.comp f₀' = f₀) ↔
      (∃ f₁' : BinaryActionHom G X E, p.comp f₁' = f₁) := by
  have forward : ∀ {a b : BinaryActionHom G X B}, BinaryHomotopy G a b →
      (∃ a' : BinaryActionHom G X E, p.comp a' = a) →
      (∃ b' : BinaryActionHom G X E, p.comp b' = b) := by
    intro a b Hab ⟨a', ha'⟩
    obtain ⟨G', hG'_bact, hG'_proj, _⟩ := hp a' Hab.toContinuousMap
      (fun t g x x' ↦ Hab.slice_bact t g x x')
      fun x ↦ by
        change Hab (0, x) = p (a' x)
        rw [Hab.apply_zero x, ← ha']
        rfl
    refine ⟨{ toContinuousMap := ⟨fun x ↦ G' (1, x), G'.continuous.comp (continuous_const.prodMk
                continuous_id)⟩
              map_bact' := fun g x x' ↦ hG'_bact 1 g x x' }, ?_⟩
    ext x
    have hp1 := congrFun hG'_proj (1, x)
    exact hp1.trans (Hab.apply_one x)
  obtain ⟨H⟩ := h
  exact ⟨forward H, forward H.symm⟩

/-- A bi-equivariant Hurewicz fibration for test spaces in `Type (max w w')` is one for every
smaller universe `Type w`. -/
theorem IsBinaryHurewiczFibration.down {G : Type*} [Monoid G] [TopologicalSpace G]
    {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [BinaryAction G E] [BinaryAction G B] {p : BinaryActionHom G E B}
    (hp : IsBinaryHurewiczFibration.{max w w'} G p) :
    IsBinaryHurewiczFibration.{w} G p := by
  intro X _ _ _ f H hH_bact hH_zero
  let action : BinaryAction G (ULift.{w'} X) :=
    { bact g a a' := ⟨bact g a.down a'.down⟩
      one_bact' a a' := congrArg ULift.up (one_bact a.down a'.down)
      mul_bact' g h a a' := congrArg ULift.up (mul_bact g h a.down a'.down) }
  let cont : @ContinuousBinaryAction G (ULift.{w'} X) _ _ _ action :=
    let _ := action
    ⟨continuous_uliftUp.comp <| continuous_bact_of_continuous continuous_fst
      (continuous_uliftDown.comp (continuous_fst.comp continuous_snd))
      (continuous_uliftDown.comp (continuous_snd.comp continuous_snd))⟩
  let e : (ULift.{w'} X) ≃ₜ X := Homeomorph.ulift
  let f' : @BinaryActionHom G _ (ULift.{w'} X) E _ _ action _ :=
    let _ := action
    { toContinuousMap := f.toContinuousMap.comp ⟨e, e.continuous⟩
      map_bact' g a a' := f.map_bact g a.down a'.down }
  let H' : C(I × ULift.{w'} X, B) := ⟨fun z ↦ H (z.1, z.2.down),
    H.continuous.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))⟩
  obtain ⟨G', hG'_bact, hG'_proj, hG'_zero⟩ := @hp (ULift.{w'} X) _ action cont
    f' H' (fun t g a a' ↦ hH_bact t g a.down a'.down) fun a ↦ hH_zero a.down
  refine ⟨⟨fun z ↦ G' (z.1, ⟨z.2⟩),
      G'.continuous.comp (continuous_fst.prodMk (continuous_uliftUp.comp continuous_snd))⟩,
    fun t g x x' ↦ hG'_bact t g ⟨x⟩ ⟨x'⟩, funext fun z ↦ congrFun hG'_proj (z.1, ⟨z.2⟩),
    fun x ↦ hG'_zero ⟨x⟩⟩

end HomotopyLiftingAndFibration

section MappingPathAndLiftingFunction

/-- The **mapping-path subspace** $\Delta(p) = \{(e, \alpha) \in E \times C(I, B) \mid
\alpha(0) = p(e)\}$ as a `BinarySubspace G (E × C(I, B))`. -/
@[expose]
def mappingPathSubspace (G : Type*) [Monoid G] [TopologicalSpace G] {E : Type u} {B : Type v}
    [TopologicalSpace E] [TopologicalSpace B] [BinaryAction G E] [BinaryAction G B]
    [ContinuousBinaryAction G B] (p : BinaryActionHom G E B) :
    BinarySubspace G (E × C(I, B)) where
  carrier := {q : E × C(I, B) | q.2 0 = p q.1}
  bact_mem' g a a' ha ha' := by
    change bact g (a.2 0) (a'.2 0) = p (bact g a.1 a'.1)
    rw [ha, ha', p.map_bact]

section SubspaceDef

variable {G : Type*} [Monoid G] [TopologicalSpace G] {E : Type u} {B : Type v}
  [TopologicalSpace E] [TopologicalSpace B] [BinaryAction G E] [BinaryAction G B]
  [ContinuousBinaryAction G B]

@[simp]
theorem mem_mappingPathSubspace (p : BinaryActionHom G E B) (q : E × C(I, B)) :
    q ∈ mappingPathSubspace G p ↔ q.2 0 = p q.1 :=
  Iff.rfl

/-- Canonical homeomorphism between `mappingPathSubspace G p` and `TauCeti.MappingPathSpace`. -/
@[expose] def mappingPathSubspaceHomeomorph (p : BinaryActionHom G E B) :
    mappingPathSubspace G p ≃ₜ TauCeti.MappingPathSpace p.toContinuousMap where
  toFun q := ⟨q.1, q.2⟩
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

@[simp]
theorem mappingPathSubspaceHomeomorph_val (p : BinaryActionHom G E B)
    (q : mappingPathSubspace G p) :
    (mappingPathSubspaceHomeomorph p q).val = q.1 :=
  rfl

@[simp]
theorem mappingPathSubspaceHomeomorph_symm_val (p : BinaryActionHom G E B)
    (q : TauCeti.MappingPathSpace p.toContinuousMap) :
    ((mappingPathSubspaceHomeomorph p).symm q).1 = q.1 :=
  rfl

end SubspaceDef

/-- A **bi-equivariant lifting function** (or covering bi-equivariant $G$-function) for
`p : BinaryActionHom G E B`: a continuous bi-equivariant map
$\lambda : \Delta(p) \to C(I, E)$ satisfying $\lambda(e, \alpha)(0) = e$ and
$p(\lambda(e, \alpha)(t)) = \alpha(t)$. -/
structure BinaryLiftingFunction (G : Type*) [Monoid G] [TopologicalSpace G]
    {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [BinaryAction G E] [BinaryAction G B] [ContinuousBinaryAction G E]
    [ContinuousBinaryAction G B] (p : BinaryActionHom G E B) where
  /-- The underlying continuous bi-equivariant map `Δ(p) → C(I, E)`. -/
  toBinaryActionHom : BinaryActionHom G (mappingPathSubspace G p) C(I, E)
  /-- The lifted path of `(e, α)` starts at `e`. -/
  apply_zero' : ∀ q : mappingPathSubspace G p, toBinaryActionHom q 0 = q.1.1
  /-- The lifted path of `(e, α)` projects to `α`. -/
  comp_apply' : ∀ q : mappingPathSubspace G p,
    p.toContinuousMap.comp (toBinaryActionHom q) = q.1.2

namespace BinaryLiftingFunction

section Core

variable {G : Type*} [Monoid G] [TopologicalSpace G] {E : Type u} {B : Type v}
  [TopologicalSpace E] [TopologicalSpace B] [BinaryAction G E] [BinaryAction G B]
  [ContinuousBinaryAction G E] [ContinuousBinaryAction G B] {p : BinaryActionHom G E B}

@[ext]
theorem ext {Λ₁ Λ₂ : BinaryLiftingFunction G p}
    (h : Λ₁.toBinaryActionHom = Λ₂.toBinaryActionHom) : Λ₁ = Λ₂ := by
  cases Λ₁
  cases Λ₂
  congr

/-- The lifted path in `E` starting at `e` lying over `γ`. -/
@[expose]
def lift (Λ : BinaryLiftingFunction G p) (e : E) (γ : C(I, B)) (h : γ 0 = p e) : C(I, E) :=
  Λ.toBinaryActionHom ⟨(e, γ), h⟩

/-- Definitional characterization of `BinaryLiftingFunction.lift`. -/
theorem lift_def (Λ : BinaryLiftingFunction G p) (e : E) (γ : C(I, B)) (h : γ 0 = p e) :
    Λ.lift e γ h = Λ.toBinaryActionHom ⟨(e, γ), h⟩ :=
  rfl

/-- Congruence lemma for `BinaryLiftingFunction.lift` under equal starting points and paths. -/
theorem lift_congr (Λ : BinaryLiftingFunction G p) {e e' : E} (he : e = e')
    {γ γ' : C(I, B)} (hγ : γ = γ') (h : γ 0 = p e) (h' : γ' 0 = p e') :
    Λ.lift e γ h = Λ.lift e' γ' h' := by
  subst he hγ
  rfl

@[simp]
theorem lift_zero (Λ : BinaryLiftingFunction G p) (e : E) (γ : C(I, B)) (h : γ 0 = p e) :
    Λ.lift e γ h 0 = e :=
  Λ.apply_zero' _

@[simp]
theorem comp_lift (Λ : BinaryLiftingFunction G p) (e : E) (γ : C(I, B)) (h : γ 0 = p e) :
    p.toContinuousMap.comp (Λ.lift e γ h) = γ :=
  Λ.comp_apply' _

@[simp]
theorem apply_lift (Λ : BinaryLiftingFunction G p) (e : E) (γ : C(I, B)) (h : γ 0 = p e) (t : I) :
    p (Λ.lift e γ h t) = γ t :=
  ContinuousMap.congr_fun (Λ.comp_lift e γ h) t

/-- Bi-equivariance of `BinaryLiftingFunction.lift`. -/
theorem lift_bact (Λ : BinaryLiftingFunction G p) (g : G) {e e' : E} {γ γ' : C(I, B)}
    (h : γ 0 = p e) (h' : γ' 0 = p e') (h'' : (bact g γ γ') 0 = p (bact g e e')) :
    Λ.lift (bact g e e') (bact g γ γ') h'' = bact g (Λ.lift e γ h) (Λ.lift e' γ' h') :=
  Λ.toBinaryActionHom.map_bact g ⟨(e, γ), h⟩ ⟨(e', γ'), h'⟩

/-- Joint continuity of `BinaryLiftingFunction.lift` in `(e, γ)`. -/
@[fun_prop]
theorem continuous_lift (Λ : BinaryLiftingFunction G p) {Y : Type*} [TopologicalSpace Y]
    {f : Y → E} {g : Y → C(I, B)} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ y, g y 0 = p (f y)) :
    Continuous fun y ↦ Λ.lift (f y) (g y) (h y) :=
  Λ.toBinaryActionHom.continuous.comp ((hf.prodMk hg).subtype_mk h)

/-- Forget bi-equivariance to obtain an ordinary `TauCeti.LiftingFunction` for `p`. -/
@[expose] def toLiftingFunction (Λ : BinaryLiftingFunction G p) :
    TauCeti.LiftingFunction p.toContinuousMap where
  toContinuousMap := Λ.toBinaryActionHom.toContinuousMap.comp
    ⟨(mappingPathSubspaceHomeomorph p).symm, (mappingPathSubspaceHomeomorph p).symm.continuous⟩
  apply_zero' q := Λ.apply_zero' ((mappingPathSubspaceHomeomorph p).symm q)
  comp_apply' q := Λ.comp_apply' ((mappingPathSubspaceHomeomorph p).symm q)

@[simp]
theorem toLiftingFunction_lift (Λ : BinaryLiftingFunction G p) (e : E) (γ : C(I, B))
    (h : γ 0 = p e) :
    Λ.toLiftingFunction.lift e γ h = Λ.lift e γ h := by
  rw [TauCeti.LiftingFunction.lift_def]
  rfl

/-- Lift a continuous family of slicewise bi-equivariant paths along a `BinaryLiftingFunction`. -/
@[expose]
def liftFamily (Λ : BinaryLiftingFunction G p) {X : Type w} [TopologicalSpace X] [BinaryAction G X]
    (f : BinaryActionHom G X E) (H : C(I × X, B)) (h₀ : ∀ x, H (0, x) = p (f x)) :
    C(I × X, E) :=
  ⟨fun z ↦ Λ.lift (f z.2) (H.comp ContinuousMap.prodSwap |>.curry z.2) (h₀ z.2) z.1,
    continuous_eval.comp
      ((Λ.continuous_lift (f.continuous.comp continuous_snd)
        ((H.comp ContinuousMap.prodSwap).curry.continuous.comp continuous_snd)
        fun z ↦ h₀ z.2).prodMk continuous_fst)⟩

/-- Pointwise evaluation of `BinaryLiftingFunction.liftFamily`. -/
theorem liftFamily_apply (Λ : BinaryLiftingFunction G p) {X : Type w} [TopologicalSpace X]
    [BinaryAction G X] (f : BinaryActionHom G X E) (H : C(I × X, B))
    (h₀ : ∀ x, H (0, x) = p (f x)) (t : I) (x : X) :
    Λ.liftFamily f H h₀ (t, x) =
      Λ.lift (f x) (H.comp ContinuousMap.prodSwap |>.curry x) (h₀ x) t :=
  rfl

/-- Any map admitting a `BinaryLiftingFunction` has the bi-equivariant homotopy lifting
property with respect to *every* binary `G`-space `X` in any universe (even without continuity
assumptions on the binary action of `G` on `X`). -/
theorem hasBinaryHomotopyLiftingProperty (Λ : BinaryLiftingFunction G p) (X : Type w)
    [TopologicalSpace X] [BinaryAction G X] :
    HasBinaryHomotopyLiftingProperty G p X := by
  intro f H hH_bact hH_zero
  refine ⟨Λ.liftFamily f H hH_zero, fun t g x x' ↦ ?_, funext fun z ↦ ?_, fun x ↦ ?_⟩
  · have hcurry :
        (H.comp ContinuousMap.prodSwap).curry (bact g x x') =
          bact g ((H.comp ContinuousMap.prodSwap).curry x)
            ((H.comp ContinuousMap.prodSwap).curry x') := by
      ext s
      exact hH_bact s g x x'
    have hbact0 :
        (bact g ((H.comp ContinuousMap.prodSwap).curry x)
          ((H.comp ContinuousMap.prodSwap).curry x')) 0 = p (bact g (f x) (f x')) := by
      rw [← hcurry, ← f.map_bact]
      exact hH_zero (bact g x x')
    have hcongr :
        Λ.lift (f (bact g x x')) ((H.comp ContinuousMap.prodSwap).curry (bact g x x'))
            (hH_zero (bact g x x')) =
          Λ.lift (bact g (f x) (f x'))
            (bact g ((H.comp ContinuousMap.prodSwap).curry x)
              ((H.comp ContinuousMap.prodSwap).curry x')) hbact0 :=
      Λ.lift_congr (f.map_bact g x x') hcurry _ hbact0
    change (Λ.lift (f (bact g x x')) ((H.comp ContinuousMap.prodSwap).curry (bact g x x'))
      (hH_zero (bact g x x'))) t = bact g (Λ.liftFamily f H hH_zero (t, x))
        (Λ.liftFamily f H hH_zero (t, x'))
    rw [hcongr, Λ.lift_bact g (hH_zero x) (hH_zero x') hbact0]
    rfl
  · exact Λ.apply_lift _ _ _ z.1
  · exact Λ.lift_zero _ _ _

/-- A map with a bi-equivariant lifting function is a bi-equivariant Hurewicz `G`-fibration in
every test-space universe `w`. -/
theorem isBinaryHurewiczFibration (Λ : BinaryLiftingFunction G p) :
    IsBinaryHurewiczFibration.{w} G p :=
  fun X _ _ _ ↦ Λ.hasBinaryHomotopyLiftingProperty X

end Core

section TrivialAction

/-- An ordinary `TauCeti.LiftingFunction` becomes a `BinaryLiftingFunction` when domain and
codomain carry the trivial binary action. -/
@[expose] def ofLiftingFunction (G : Type*) [Monoid G] [TopologicalSpace G]
    {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) (Λ : TauCeti.LiftingFunction p) :
    @BinaryLiftingFunction G _ _ E B _ _ (trivial G E) (trivial G B)
      (continuousBinaryAction_trivial G E) (continuousBinaryAction_trivial G B)
      (BinaryActionHom.trivialMap G p) :=
  let _ := trivial G E
  let _ := trivial G B
  let _ := continuousBinaryAction_trivial G E
  let _ := continuousBinaryAction_trivial G B
  { toBinaryActionHom :=
      { toContinuousMap := Λ.toContinuousMap.comp
          ⟨mappingPathSubspaceHomeomorph (BinaryActionHom.trivialMap G p),
            (mappingPathSubspaceHomeomorph (BinaryActionHom.trivialMap G p)).continuous⟩
        map_bact' g q q' := ContinuousMap.ext fun _ ↦ by
          have htriv : bact g q q' = q' := Subtype.ext (Prod.ext rfl rfl)
          rw [htriv]
          rfl }
    apply_zero' q := Λ.apply_zero' (mappingPathSubspaceHomeomorph _ q)
    comp_apply' q := Λ.comp_apply' (mappingPathSubspaceHomeomorph _ q) }

@[simp]
theorem ofLiftingFunction_lift (G : Type*) [Monoid G] [TopologicalSpace G]
    {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) (Λ : TauCeti.LiftingFunction p) (e : E) (γ : C(I, B)) (h : γ 0 = p e) :
    let _ := trivial G E
    let _ := trivial G B
    let _ := continuousBinaryAction_trivial G E
    let _ := continuousBinaryAction_trivial G B
    (ofLiftingFunction G p Λ).lift e γ h = Λ.lift e γ h := by
  rw [TauCeti.LiftingFunction.lift_def]
  rfl

end TrivialAction

end BinaryLiftingFunction

end MappingPathAndLiftingFunction

section IntrinsicCharacterization

section MainEquivalence

variable {G : Type*} [Monoid G] [TopologicalSpace G] {E : Type u} {B : Type v}
  [TopologicalSpace E] [TopologicalSpace B] [BinaryAction G E] [BinaryAction G B]
  [ContinuousBinaryAction G E] [ContinuousBinaryAction G B]

/-- Every bi-equivariant Hurewicz `G`-fibration for test spaces in `Type (max u v)` admits a
bi-equivariant lifting function `BinaryLiftingFunction G p`. -/
theorem IsBinaryHurewiczFibration.nonempty_binaryLiftingFunction {p : BinaryActionHom G E B}
    (hp : IsBinaryHurewiczFibration.{max u v} G p) : Nonempty (BinaryLiftingFunction G p) := by
  let f : BinaryActionHom G (mappingPathSubspace G p) E :=
    (BinaryActionHom.fst G E C(I, B)).comp (mappingPathSubspace G p).subtype
  let H : C(I × mappingPathSubspace G p, B) :=
    ⟨fun z ↦ z.2.1.2 z.1,
      continuous_eval.comp
        ((continuous_snd.comp continuous_subtype_val).comp continuous_snd |>.prodMk continuous_fst)⟩
  obtain ⟨G', hG'_bact, hG'_proj, hG'_zero⟩ := hp (mappingPathSubspace G p) f H
    (fun _ _ _ _ ↦ rfl) (fun q ↦ q.2)
  exact ⟨{
    toBinaryActionHom :=
      { toContinuousMap := (G'.comp ContinuousMap.prodSwap).curry
        map_bact' g q q' := ContinuousMap.ext fun t ↦ hG'_bact t g q q' }
    apply_zero' q := hG'_zero q
    comp_apply' q := ContinuousMap.ext fun t ↦ congrFun hG'_proj (t, q)
  }⟩

/-- **Intrinsic characterization of bi-equivariant Hurewicz fibrations**: `p : E → B` is a
bi-equivariant Hurewicz `G`-fibration (for test spaces in `Type (max u v)`) if and only if `p`
admits a bi-equivariant lifting function $\lambda : \Delta(p) \to C(I, E)$. -/
theorem isBinaryHurewiczFibration_iff_nonempty_binaryLiftingFunction
    {p : BinaryActionHom G E B} :
    IsBinaryHurewiczFibration.{max u v} G p ↔ Nonempty (BinaryLiftingFunction G p) :=
  ⟨IsBinaryHurewiczFibration.nonempty_binaryLiftingFunction,
    fun ⟨Λ⟩ ↦ Λ.isBinaryHurewiczFibration⟩

/-- Universe upward closure: a bi-equivariant Hurewicz `G`-fibration for test spaces in
`Type (max u v)` is a bi-equivariant Hurewicz `G`-fibration for test spaces in every universe
`Type w`. -/
theorem IsBinaryHurewiczFibration.up {p : BinaryActionHom G E B}
    (hp : IsBinaryHurewiczFibration.{max u v} G p) :
    IsBinaryHurewiczFibration.{w} G p :=
  hp.nonempty_binaryLiftingFunction.some.isBinaryHurewiczFibration

/-- If `p` is a bi-equivariant Hurewicz `G`-fibration for test spaces in `Type (max u v)`, then
it has the bi-equivariant homotopy lifting property with respect to *all* binary `G`-spaces `X`
(even without joint continuity of the binary action on `X`) in any universe. -/
theorem IsBinaryHurewiczFibration.hasBinaryHomotopyLiftingProperty_of_binaryAction
    {p : BinaryActionHom G E B} (hp : IsBinaryHurewiczFibration.{max u v} G p)
    (X : Type w) [TopologicalSpace X] [BinaryAction G X] :
    HasBinaryHomotopyLiftingProperty G p X :=
  hp.nonempty_binaryLiftingFunction.some.hasBinaryHomotopyLiftingProperty X

/-- Every bi-equivariant Hurewicz `G`-fibration (at test-space universe `Type (max u v)`) is an
ordinary `TauCeti.IsHurewiczFibration` in every universe `Type w`. -/
theorem IsBinaryHurewiczFibration.toIsHurewiczFibration {p : BinaryActionHom G E B}
    (hp : IsBinaryHurewiczFibration.{max u v} G p) :
    TauCeti.IsHurewiczFibration.{w} p :=
  hp.nonempty_binaryLiftingFunction.some.toLiftingFunction.isHurewiczFibration

end MainEquivalence

section TrivialEquivalence

/-- **Trivial-action specialization**: when domain and codomain carry the trivial binary action of a
topological monoid `G`, a continuous map `p : C(E, B)` is a bi-equivariant Hurewicz `G`-fibration
in universe `Type w` if and only if it is an ordinary `TauCeti.IsHurewiczFibration` in universe
`Type w`. -/
theorem isBinaryHurewiczFibration_trivial_iff (G : Type*) [Monoid G] [TopologicalSpace G]
    {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B] (p : C(E, B)) :
    let _ := trivial G E
    let _ := trivial G B
    IsBinaryHurewiczFibration.{w} G (BinaryActionHom.trivialMap G p) ↔
      TauCeti.IsHurewiczFibration.{w} p := by
  let _ := trivial G E
  let _ := trivial G B
  constructor
  · intro hp
    refine TauCeti.isHurewiczFibration_iff.2 ⟨p.continuous, fun A _ f H hH ↦ ?_⟩
    let _ := trivial G A
    let _ := continuousBinaryAction_trivial G A
    obtain ⟨G', -, hG'_proj, hG'_zero⟩ := hp A (BinaryActionHom.trivialMap G f) H
      (fun _ _ _ _ ↦ rfl) hH
    exact ⟨G', hG'_proj, hG'_zero⟩
  · intro hp X _ _ _ f H hH_bact hH_zero
    let r : X → X → Prop := fun a b ↦ ∃ (g : G) (x : X), a = bact g x b
    let Q := Quot r
    let fbar : C(Q, E) :=
      ⟨Quot.lift f fun a b ⟨g, x, hab⟩ ↦ by
        rw [hab]
        exact f.map_bact g x b,
      continuous_quot_lift _ f.continuous⟩
    let Hbar : C(I × Q, B) :=
      ⟨fun z ↦ Quot.liftOn z.2 (fun x ↦ H (z.1, x)) fun a b ⟨g, x, hab⟩ ↦ by
        rw [hab]
        exact hH_bact z.1 g x b,
      isQuotientMap_quot_mk.continuous_lift_prod_right
        (by simpa [Quot.liftOn] using H.continuous)⟩
    obtain ⟨Gbar, hGbar_proj, hGbar_zero⟩ := hp.hasHomotopyLiftingProperty Q fbar Hbar
      fun y ↦ Quot.inductionOn y fun x ↦ hH_zero x
    refine ⟨⟨fun z ↦ Gbar (z.1, Quot.mk r z.2),
        Gbar.continuous.comp (continuous_fst.prodMk (continuous_quot_mk.comp continuous_snd))⟩,
      fun t g x x' ↦ ?_,
      funext fun z ↦ congrFun hGbar_proj (z.1, Quot.mk r z.2),
      fun x ↦ hGbar_zero (Quot.mk r x)⟩
    have hq : Quot.mk r (bact g x x') = Quot.mk r x' := Quot.sound ⟨g, x, rfl⟩
    change Gbar (t, Quot.mk r (bact g x x')) = Gbar (t, Quot.mk r x')
    rw [hq]

end TrivialEquivalence

end IntrinsicCharacterization

end PaperLib
