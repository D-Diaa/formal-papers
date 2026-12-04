module

public import PaperLib.Topology.Algebra.BinaryAction.FixedPoints
public import PaperLib.Topology.Algebra.BinaryAction.Homotopy
public import PaperLib.Topology.Algebra.BinaryAction.Orbits
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.PartitionOfUnity
import PaperLib.Topology.Algebra.OrbitSpaceCompact.Separation
import Mathlib.Topology.LocalAtTarget
import TauCeti.Topology.Algebra.GroupAction.CharacterAverage
import TauCeti.Topology.Homotopy.HurewiczFibration.Numerable

/-!
# Restrictions, Fixed-Point Fibrations, and Orbit-Space Descent

This module establishes the structural preservation theorems for bi-equivariant Hurewicz
fibrations (`PaperLib.IsBinaryHurewiczFibration`):

1. **Homomorphism pullback and subgroup restriction**: pulling back along any continuous monoid
   homomorphism `φ : K →* G` (`PaperLib.IsBinaryHurewiczFibration.compHom`), restricting to a
   submonoid (`PaperLib.IsBinaryHurewiczFibration.restrictSubmonoid`), or restricting to an
   arbitrary subgroup (`PaperLib.IsBinaryHurewiczFibration.restrictSubgroup`) preserves
   bi-equivariant Hurewicz fibrations.
2. **Fixed-point fibrations**: for a surjective bi-equivariant Hurewicz fibration `p : E → B`
   between distributive binary `G`-spaces and any subset `H : Set G`, the induced map
   `p.fixedPointMap H hsurj : E^H → B^H` is a bi-equivariant Hurewicz `G`-fibration whenever
   either `p` admits a bi-equivariant lifting function preserving `E^H` over $\Delta(p^H)$
   (`PaperLib.isBinaryHurewiczFibration_fixedPointMap_of_lifting`), or diagonal `H`-fixedness
   implies full `H`-fixedness in `E`
   (`PaperLib.isBinaryHurewiczFibration_fixedPointMap_of_diag_mem`), in particular whenever the
   binary action on `E` is independent of the base point
   (`PaperLib.isBinaryHurewiczFibration_fixedPointMap_of_base_indep`) or unary-induced
   (`PaperLib.isBinaryHurewiczFibration_fixedPointMap_of_mulAction`).
3. **Orbit-space descent**: for a bi-equivariant Hurewicz `G`-fibration `p : E → B` between
   distributive binary `G`-spaces, the induced map `p.orbitMap : E | G → B | G` on binary orbit
   spaces is an ordinary `TauCeti.IsHurewiczFibration` whenever:
   - the orbit projection `PaperLib.binaryOrbitProj G B : B → B | G` is a covering map
     (`PaperLib.isHurewiczFibration_orbitMap_of_isCoveringMap`), in particular when `bact g b b = b`
     for all `g : G` and `b : B` (`PaperLib.isHurewiczFibration_orbitMap_of_diag_fixed`) or when
     `G` is finite and commutative and acts freely on the diagonal of a Hausdorff base `B`
     (`PaperLib.isHurewiczFibration_orbitMap_of_finite_free`); or
   - `G` is compact and commutative, `B` is Hausdorff, `G` acts freely on the diagonal of `B`, and
     `PaperLib.binaryOrbitProj G B` admits continuous local sections over a numerable cover
     (`PaperLib.isHurewiczFibration_orbitMap_of_partitionOfUnity`) or over an open cover of a normal
     paracompact base (`PaperLib.isHurewiczFibration_orbitMap_of_isOpenCover`), in particular when
     `G` is a compact torus `G ≃ₜ* (ι → Circle)` and `B` is paracompact Hausdorff
     (`PaperLib.isHurewiczFibration_orbitMap_of_torus_free`).

## Main definitions

- `PaperLib.BinaryLiftingFunction.compHom`: pullback of a bi-equivariant lifting function along a
  continuous monoid homomorphism.
- `PaperLib.BinaryLiftingFunction.fixedPointMap`: fixed-point restriction of a bi-equivariant
  lifting function.

## Main results

- `PaperLib.IsBinaryHurewiczFibration.compHom`,
  `PaperLib.IsBinaryHurewiczFibration.restrictSubmonoid`,
  `PaperLib.IsBinaryHurewiczFibration.restrictSubgroup`: preservation under continuous
  homomorphisms and submonoid/subgroup restriction.
- `PaperLib.isBinaryHurewiczFibration_fixedPointMap_of_lifting`,
  `PaperLib.isBinaryHurewiczFibration_fixedPointMap_of_diag_mem`,
  `PaperLib.isBinaryHurewiczFibration_fixedPointMap_of_base_indep`,
  `PaperLib.isBinaryHurewiczFibration_fixedPointMap_of_mulAction`: bi-equivariant fibrations on
  $H$-fixed point subspaces.
- `PaperLib.isHurewiczFibration_orbitMap_of_isCoveringMap`,
  `PaperLib.isHurewiczFibration_orbitMap_of_diag_fixed`,
  `PaperLib.isHurewiczFibration_orbitMap_of_finite_free`,
  `PaperLib.isHurewiczFibration_orbitMap_of_partitionOfUnity`,
  `PaperLib.isHurewiczFibration_orbitMap_of_isOpenCover`,
  `PaperLib.isHurewiczFibration_orbitMap_of_torus_free`: orbit-space descent of bi-equivariant
  Hurewicz fibrations.

## References

- P. S. Gevorgyan, *Bi-equivariant fibrations*, Topology and its Applications 329 (2023), 108361,
  DOI `10.1016/j.topol.2022.108361`.
- P. S. Gevorgyan, *On Orbit Spaces of Distributive Binary G-Spaces*, Mathematical Notes 112 (2022),
  no. 1–2, 177–182, DOI `10.1134/s0001434622070215`.
- S. Waner, *Equivariant fibrations and transfer*, Transactions of the American Mathematical
  Society 258 (1980), no. 2, 351–368, DOI `10.1090/s0002-9947-1980-0558179-9`.
- W. Hurewicz, *On the concept of fiber space*, Proceedings of the National Academy of Sciences
  41 (1955), no. 11, 956–961, DOI `10.1073/pnas.41.11.956`.
- T. tom Dieck, *Transformation Groups*, Walter de Gruyter, Berlin, 1987,
  DOI `10.1515/9783110858372`.
- G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, New York, 1972,
  DOI `10.1016/s0079-8169(08)x6007-6`.
-/

public section

namespace PaperLib

open BinaryAction Set TauCeti Topology unitInterval

universe u v w

section SubgroupRestriction

/-- Pullback of a `BinaryLiftingFunction` along a continuous monoid homomorphism `φ : K →* G`. -/
@[expose]
def BinaryLiftingFunction.compHom {K G : Type*} [Monoid K] [Monoid G] [TopologicalSpace K]
    [TopologicalSpace G] (φ : K →* G) (hφ : Continuous φ) {E : Type u} {B : Type v}
    [TopologicalSpace E] [TopologicalSpace B] [BinaryAction G E] [BinaryAction G B]
    [ContinuousBinaryAction G E] [ContinuousBinaryAction G B] {p : BinaryActionHom G E B}
    (Λ : BinaryLiftingFunction G p) :
    @BinaryLiftingFunction K _ _ E B _ _ (BinaryAction.compHom E φ) (BinaryAction.compHom B φ)
      (BinaryAction.continuousBinaryAction_compHom E φ hφ)
      (BinaryAction.continuousBinaryAction_compHom B φ hφ)
      (p.compHom φ) :=
  let _ := BinaryAction.compHom E φ
  let _ := BinaryAction.compHom B φ
  let _ := BinaryAction.continuousBinaryAction_compHom E φ hφ
  let _ := BinaryAction.continuousBinaryAction_compHom B φ hφ
  let toOrig :
      mappingPathSubspace K (p.compHom φ) → mappingPathSubspace G p :=
    fun q ↦ ⟨q.1, q.2⟩
  { toBinaryActionHom :=
      { toFun q := Λ.toBinaryActionHom (toOrig q)
        continuous_toFun := Λ.toBinaryActionHom.continuous.comp
          (continuous_subtype_val.subtype_mk _)
        map_bact' k q q' := by
          ext t
          have hbact : toOrig (bact k q q') =
              @bact G (mappingPathSubspace G p) _ _ (φ k) (toOrig q) (toOrig q') :=
            Subtype.ext (Prod.ext rfl rfl)
          change Λ.toBinaryActionHom (toOrig (bact k q q')) t =
            @bact G E _ _ (φ k) (Λ.toBinaryActionHom (toOrig q) t)
              (Λ.toBinaryActionHom (toOrig q') t)
          rw [hbact]
          exact ContinuousMap.congr_fun
            (Λ.toBinaryActionHom.map_bact (φ k) (toOrig q) (toOrig q')) t }
    apply_zero' q := Λ.apply_zero' (toOrig q)
    comp_apply' q := Λ.comp_apply' (toOrig q) }

@[simp]
theorem BinaryLiftingFunction.compHom_lift {K G : Type*} [Monoid K] [Monoid G]
    [TopologicalSpace K] [TopologicalSpace G] (φ : K →* G) (hφ : Continuous φ)
    {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [BinaryAction G E] [BinaryAction G B] [ContinuousBinaryAction G E]
    [ContinuousBinaryAction G B] {p : BinaryActionHom G E B} (Λ : BinaryLiftingFunction G p)
    (e : E) (γ : C(I, B)) (h : γ 0 = p e) :
    @BinaryLiftingFunction.lift K _ _ E B _ _ (BinaryAction.compHom E φ)
      (BinaryAction.compHom B φ) (BinaryAction.continuousBinaryAction_compHom E φ hφ)
      (BinaryAction.continuousBinaryAction_compHom B φ hφ) (p.compHom φ)
      (Λ.compHom φ hφ) e γ h = Λ.lift e γ h :=
  rfl

/-- Pulling back along a continuous monoid homomorphism `φ : K →* G` preserves bi-equivariant
Hurewicz fibrations in every test-space universe `w`. -/
theorem IsBinaryHurewiczFibration.compHom {K G : Type*} [Monoid K] [Monoid G]
    [TopologicalSpace K] [TopologicalSpace G] (φ : K →* G) (hφ : Continuous φ)
    {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [BinaryAction G E] [BinaryAction G B] [ContinuousBinaryAction G E]
    [ContinuousBinaryAction G B] {p : BinaryActionHom G E B}
    (hp : IsBinaryHurewiczFibration.{max u v} G p) :
    let _ := BinaryAction.compHom E φ
    let _ := BinaryAction.compHom B φ
    IsBinaryHurewiczFibration.{w} K (p.compHom φ) :=
  let _ := BinaryAction.compHom E φ
  let _ := BinaryAction.compHom B φ
  let _ := BinaryAction.continuousBinaryAction_compHom E φ hφ
  let _ := BinaryAction.continuousBinaryAction_compHom B φ hφ
  (hp.nonempty_binaryLiftingFunction.some.compHom φ hφ).isBinaryHurewiczFibration

/-- Restriction to any submonoid `H ≤ G` preserves bi-equivariant Hurewicz fibrations. -/
theorem IsBinaryHurewiczFibration.restrictSubmonoid {G : Type*} [Monoid G] [TopologicalSpace G]
    (H : Submonoid G) {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [BinaryAction G E] [BinaryAction G B] [ContinuousBinaryAction G E]
    [ContinuousBinaryAction G B] {p : BinaryActionHom G E B}
    (hp : IsBinaryHurewiczFibration.{max u v} G p) :
    let _ := BinaryAction.restrictSubmonoid H E
    let _ := BinaryAction.restrictSubmonoid H B
    IsBinaryHurewiczFibration.{w} H (p.compHom H.subtype) :=
  hp.compHom H.subtype continuous_subtype_val

/-- Restriction to any subgroup `H ≤ G` preserves bi-equivariant Hurewicz fibrations (no closedness
or compactness assumptions are required). -/
theorem IsBinaryHurewiczFibration.restrictSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    (H : Subgroup G) {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [BinaryAction G E] [BinaryAction G B] [ContinuousBinaryAction G E]
    [ContinuousBinaryAction G B] {p : BinaryActionHom G E B}
    (hp : IsBinaryHurewiczFibration.{max u v} G p) :
    let _ := BinaryAction.restrictSubgroup H E
    let _ := BinaryAction.restrictSubgroup H B
    IsBinaryHurewiczFibration.{w} H (p.restrictSubgroup H) :=
  hp.compHom H.subtype continuous_subtype_val

end SubgroupRestriction

section FixedPointFibrations

variable {G : Type*} [Monoid G] [TopologicalSpace G] {E : Type u} {B : Type v}
  [TopologicalSpace E] [TopologicalSpace B] [BinaryAction G E] [BinaryAction G B]
  [ContinuousBinaryAction G E] [ContinuousBinaryAction G B]
  [IsDistributiveBinaryAction G E] [IsDistributiveBinaryAction G B]

/-- Restrict a bi-equivariant lifting function `Λ` for `p` to the fixed-point map
`p.fixedPointMap H hsurj` whenever `Λ` preserves `E^H` over $\Delta(p^H)$. -/
@[expose]
def BinaryLiftingFunction.fixedPointMap (H : Set G) {p : BinaryActionHom G E B}
    (hsurj : Function.Surjective p) (Λ : BinaryLiftingFunction G p)
    (hΛ : ∀ (e : E) (α : C(I, B)),
      e ∈ binaryFixedPoints G H E → (∀ s : I, α s ∈ binaryFixedPoints G H B) →
      (h : α 0 = p e) → ∀ t : I, Λ.lift e α h t ∈ binaryFixedPoints G H E) :
    BinaryLiftingFunction G (p.fixedPointMap H hsurj) :=
  let liftVal (q : mappingPathSubspace G (p.fixedPointMap H hsurj)) (t : I) :
      binaryFixedPointSubspace G H E :=
    ⟨Λ.lift q.1.1.1 ((binaryFixedPointSubspace G H B).subtype.toContinuousMap.comp q.1.2)
      (congrArg Subtype.val q.2) t,
      hΛ q.1.1.1 _ q.1.1.2 (fun s ↦ (q.1.2 s).2) (congrArg Subtype.val q.2) t⟩
  have hcontUncurry :
      Continuous fun z : mappingPathSubspace G (p.fixedPointMap H hsurj) × I ↦
        liftVal z.1 z.2 := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_eval.comp ((Λ.continuous_lift
      (continuous_subtype_val.comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)))
      ((ContinuousMap.continuous_postcomp
        (binaryFixedPointSubspace G H B).subtype.toContinuousMap).comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))
      fun z ↦ congrArg Subtype.val z.1.2).prodMk continuous_snd)
  { toBinaryActionHom :=
      { toContinuousMap := ContinuousMap.curry ⟨fun z ↦ liftVal z.1 z.2, hcontUncurry⟩
        map_bact' g q q' := ContinuousMap.ext fun t ↦ Subtype.ext <| by
          let αq : C(I, B) :=
            (binaryFixedPointSubspace G H B).subtype.toContinuousMap.comp q.1.2
          let αq' : C(I, B) :=
            (binaryFixedPointSubspace G H B).subtype.toContinuousMap.comp q'.1.2
          let αb : C(I, B) :=
            (binaryFixedPointSubspace G H B).subtype.toContinuousMap.comp (bact g q q').1.2
          have hαeq : αb = bact g αq αq' := ContinuousMap.ext fun _ ↦ rfl
          have h0 : αq 0 = p q.1.1.1 := congrArg Subtype.val q.2
          have h0' : αq' 0 = p q'.1.1.1 := congrArg Subtype.val q'.2
          have h0b : αb 0 = p (bact g q.1.1.1 q'.1.1.1) := congrArg Subtype.val (bact g q q').2
          have h0b' : (bact g αq αq') 0 = p (bact g q.1.1.1 q'.1.1.1) := by
            rw [← hαeq]
            exact h0b
          have hcongr := Λ.lift_congr (e := bact g q.1.1.1 q'.1.1.1) rfl hαeq h0b h0b'
          change Λ.lift (bact g q.1.1.1 q'.1.1.1) αb h0b t =
            bact g (Λ.lift q.1.1.1 αq h0 t) (Λ.lift q'.1.1.1 αq' h0' t)
          rw [hcongr, Λ.lift_bact g h0 h0' h0b']
          rfl }
    apply_zero' q := Subtype.ext (Λ.lift_zero _ _ _)
    comp_apply' q := ContinuousMap.ext fun t ↦ Subtype.ext (Λ.apply_lift _ _ _ t) }

@[simp]
theorem BinaryLiftingFunction.coe_fixedPointMap_lift (H : Set G) {p : BinaryActionHom G E B}
    (hsurj : Function.Surjective p) (Λ : BinaryLiftingFunction G p)
    (hΛ : ∀ (e : E) (α : C(I, B)),
      e ∈ binaryFixedPoints G H E → (∀ s : I, α s ∈ binaryFixedPoints G H B) →
      (h : α 0 = p e) → ∀ t : I, Λ.lift e α h t ∈ binaryFixedPoints G H E)
    (e : binaryFixedPointSubspace G H E) (γ : C(I, binaryFixedPointSubspace G H B))
    (h : γ 0 = p.fixedPointMap H hsurj e) (t : I) :
    (((Λ.fixedPointMap H hsurj hΛ).lift e γ h t : binaryFixedPointSubspace G H E) : E) =
      Λ.lift e.1 ((binaryFixedPointSubspace G H B).subtype.toContinuousMap.comp γ)
        (congrArg Subtype.val h) t :=
  rfl

/-- If a surjective bi-equivariant map `p` admits a bi-equivariant lifting function preserving
`E^H` on $\Delta(p^H)$, then `p.fixedPointMap H hsurj` is a bi-equivariant Hurewicz
`G`-fibration. -/
theorem isBinaryHurewiczFibration_fixedPointMap_of_lifting (H : Set G)
    {p : BinaryActionHom G E B} (hsurj : Function.Surjective p)
    (Λ : BinaryLiftingFunction G p)
    (hΛ : ∀ (e : E) (α : C(I, B)),
      e ∈ binaryFixedPoints G H E → (∀ s : I, α s ∈ binaryFixedPoints G H B) →
      (h : α 0 = p e) → ∀ t : I, Λ.lift e α h t ∈ binaryFixedPoints G H E) :
    IsBinaryHurewiczFibration.{w} G (p.fixedPointMap H hsurj) :=
  (Λ.fixedPointMap H hsurj hΛ).isBinaryHurewiczFibration

/-- If `p : E → B` is a surjective bi-equivariant Hurewicz `G`-fibration between distributive
binary `G`-spaces and diagonal `H`-fixedness implies full `H`-fixedness in `E`, then
`p.fixedPointMap H hsurj : E^H → B^H` is a bi-equivariant Hurewicz `G`-fibration. -/
theorem isBinaryHurewiczFibration_fixedPointMap_of_diag_mem (H : Set G)
    {p : BinaryActionHom G E B} (hp : IsBinaryHurewiczFibration.{max u v} G p)
    (hsurj : Function.Surjective p)
    (hdiag : ∀ y : E, (∀ h ∈ H, bact h y y = y) → y ∈ binaryFixedPoints G H E) :
    IsBinaryHurewiczFibration.{w} G (p.fixedPointMap H hsurj) := by
  obtain ⟨Λ⟩ := hp.nonempty_binaryLiftingFunction
  refine isBinaryHurewiczFibration_fixedPointMap_of_lifting H hsurj Λ ?_
  intro e α he hα h0 t
  refine hdiag _ fun h hh ↦ ?_
  have he_diag : bact h e e = e := he h hh e
  have hα_diag : bact h α α = α := ContinuousMap.ext fun s ↦ hα s h hh (α s)
  have hbact0 : (bact h α α) 0 = p (bact h e e) := by
    rw [he_diag, hα_diag, h0]
  have hcongr : Λ.lift (bact h e e) (bact h α α) hbact0 = Λ.lift e α h0 :=
    Λ.lift_congr he_diag hα_diag hbact0 h0
  have hstep := ContinuousMap.congr_fun (Λ.lift_bact h h0 h0 hbact0) t
  rw [hcongr] at hstep
  exact hstep.symm

/-- When the binary action on `E` is independent of the first spatial coordinate (`bact g x y =
bact g y y`), diagonal `H`-fixedness equals full `H`-fixedness, so `p.fixedPointMap H hsurj` is
a bi-equivariant Hurewicz `G`-fibration. -/
theorem isBinaryHurewiczFibration_fixedPointMap_of_base_indep (H : Set G)
    {p : BinaryActionHom G E B} (hp : IsBinaryHurewiczFibration.{max u v} G p)
    (hsurj : Function.Surjective p)
    (hindep : ∀ (g : G) (x y : E), bact g x y = bact g y y) :
    IsBinaryHurewiczFibration.{w} G (p.fixedPointMap H hsurj) :=
  isBinaryHurewiczFibration_fixedPointMap_of_diag_mem H hp hsurj fun y hy h hh x ↦
    (hindep h x y).trans (hy h hh)

/-- When `E` carries a unary-induced distributive binary `G`-action `BinaryAction.ofMulAction G E`,
the induced fixed-point map `p^H : E^H → B^H` of any surjective bi-equivariant Hurewicz
`G`-fibration `p : E → B` is a bi-equivariant Hurewicz `G`-fibration. -/
theorem isBinaryHurewiczFibration_fixedPointMap_of_mulAction (H : Set G)
    {E' : Type u} [TopologicalSpace E'] [MulAction G E'] [ContinuousSMul G E']
    (hdistE : @IsDistributiveBinaryAction G E' _ (BinaryAction.ofMulAction G E'))
    {p : @BinaryActionHom G _ E' B _ _ (BinaryAction.ofMulAction G E') _}
    (hp : @IsBinaryHurewiczFibration.{max u v} G _ _ E' B _ _
      (BinaryAction.ofMulAction G E') _ p)
    (hsurj : Function.Surjective p) :
    let _ := BinaryAction.ofMulAction G E'
    let _ := hdistE
    IsBinaryHurewiczFibration.{w} G (p.fixedPointMap H hsurj) :=
  let _ := BinaryAction.ofMulAction G E'
  let _ := continuousBinaryAction_ofMulAction G E'
  let _ := hdistE
  isBinaryHurewiczFibration_fixedPointMap_of_base_indep H hp hsurj fun _ _ _ ↦ rfl

end FixedPointFibrations

section OrbitSpaceDescent

private theorem isCoveringMap_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : IsCoveringMap e := by
  intro y
  have hsub : Subsingleton (e ⁻¹' {y}) :=
    ⟨fun a b ↦ Subtype.ext (e.injective (a.2.trans b.2.symm))⟩
  let fUnit : (e ⁻¹' {y}) ≃ₜ Unit :=
    { toFun _ := ()
      invFun _ := ⟨e.symm y, e.apply_symm_apply y⟩
      left_inv _ := Subsingleton.elim _ _
      right_inv _ := rfl
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  have heven : IsEvenlyCovered e y Unit :=
    ⟨inferInstance, Set.univ, Set.mem_univ y, isOpen_univ, isOpen_univ,
      { toFun x := (⟨e x.1, Set.mem_univ _⟩, ())
        invFun z := ⟨e.symm z.1.1, Set.mem_univ _⟩
        left_inv x := Subtype.ext (e.symm_apply_apply x.1)
        right_inv z := Prod.ext (Subtype.ext (e.apply_symm_apply z.1.1)) rfl
        continuous_toFun :=
          ((e.continuous.comp continuous_subtype_val).subtype_mk _).prodMk continuous_const
        continuous_invFun :=
          ((e.symm.continuous.comp continuous_subtype_val).comp continuous_fst).subtype_mk _ },
      fun _ ↦ rfl⟩
  exact heven.of_fiber_homeomorph fUnit.symm

/-- **Orbit-space descent (covering-projection case)**: if `p : E → B` is a bi-equivariant
Hurewicz `G`-fibration between distributive continuous binary `G`-spaces and the orbit
projection `binaryOrbitProj G B : B → B | G` is a covering map, then `p.orbitMap : E | G → B | G`
is an ordinary Hurewicz fibration in every universe `Type w`. -/
theorem isHurewiczFibration_orbitMap_of_isCoveringMap {G : Type*} [Group G] [TopologicalSpace G]
    {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [BinaryAction G E] [BinaryAction G B] [ContinuousBinaryAction G E]
    [ContinuousBinaryAction G B] [IsDistributiveBinaryAction G E] [IsDistributiveBinaryAction G B]
    {p : BinaryActionHom G E B} (hp : IsBinaryHurewiczFibration.{max u v} G p)
    (hcov : IsCoveringMap (binaryOrbitProj G B)) :
    TauCeti.IsHurewiczFibration.{w} p.orbitMap := by
  obtain ⟨Λ⟩ := hp.nonempty_binaryLiftingFunction
  let Z := TauCeti.MappingPathSpace ((binaryOrbitProj G B).comp p.toContinuousMap)
  let Hcov : C(I × Z, BinaryOrbitQuotient G B) :=
    ⟨fun z ↦ z.2.val.2 z.1,
      continuous_eval.comp
        ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).prodMk
          continuous_fst)⟩
  let fcov : C(Z, B) := ⟨fun q ↦ p q.val.1, p.continuous.comp (continuous_fst.comp
    continuous_subtype_val)⟩
  have hcov0 : ∀ q : Z, Hcov (0, q) = binaryOrbitProj G B (fcov q) := fun q ↦ q.property
  let Lcov : C(I × Z, B) := hcov.liftHomotopy Hcov fcov hcov0
  let Lpath : Z → C(I, B) := fun q ↦ (Lcov.comp ContinuousMap.prodSwap).curry q
  have hLpath_cont : Continuous Lpath :=
    (Lcov.comp ContinuousMap.prodSwap).curry.continuous
  have hLpath_zero : ∀ q : Z, Lpath q 0 = p q.val.1 := fun q ↦
    hcov.liftHomotopy_zero Hcov fcov hcov0 q
  have hLpath_proj : ∀ (q : Z) (t : I), binaryOrbitProj G B (Lpath q t) = q.val.2 t := fun q t ↦
    congrFun (hcov.liftHomotopy_lifts Hcov fcov hcov0) (t, q)
  have hLpath_diag : ∀ (g : G) (q : Z) (q' : Z),
      q'.val = (bact g q.val.1 q.val.1, q.val.2) →
      Lpath q' = bact g (Lpath q) (Lpath q) := by
    intro g q q' hq'
    have heq : (binaryOrbitProj G B : B → BinaryOrbitQuotient G B) ∘ (Lpath q' : I → B) =
        (binaryOrbitProj G B : B → BinaryOrbitQuotient G B) ∘
          ⇑(bact g (Lpath q) (Lpath q)) := by
      ext t
      have hqt : q'.val.2 t = q.val.2 t := congrArg (fun x ↦ x.2 t) hq'
      simp only [Function.comp_apply, bact_continuousMap_apply, binaryOrbitProj_bact_diag,
        hLpath_proj, hqt]
    have h0 : Lpath q' 0 = bact g (Lpath q) (Lpath q) 0 := by
      have hq1 : q'.val.1 = bact g q.val.1 q.val.1 := congrArg Prod.fst hq'
      rw [hLpath_zero q', hq1, p.map_bact, bact_continuousMap_apply, hLpath_zero q]
    have hfun := hcov.eq_of_comp_eq (Lpath q').continuous
      (bact g (Lpath q) (Lpath q)).continuous heq 0 h0
    exact DFunLike.coe_injective hfun
  let Φ : Z → C(I, BinaryOrbitQuotient G E) := fun q ↦
    (binaryOrbitProj G E).comp (Λ.lift q.val.1 (Lpath q) (hLpath_zero q))
  have hΦ_cont : Continuous Φ :=
    (ContinuousMap.continuous_postcomp (binaryOrbitProj G E)).comp
      (Λ.continuous_lift (continuous_fst.comp continuous_subtype_val) hLpath_cont hLpath_zero)
  let qMap : Z → TauCeti.MappingPathSpace p.orbitMap := fun q ↦
    ⟨(binaryOrbitProj G E q.val.1, q.val.2), q.property⟩
  have hqMap_surj : Function.Surjective qMap := by
    rintro ⟨⟨y, α⟩, hy⟩
    obtain ⟨e, rfl⟩ := surjective_binaryOrbitProj (G := G) y
    exact ⟨⟨(e, α), hy⟩, rfl⟩
  have hqMap_quot : IsQuotientMap qMap := by
    let ambQ : E × C(I, BinaryOrbitQuotient G B) →
        BinaryOrbitQuotient G E × C(I, BinaryOrbitQuotient G B) :=
      Prod.map (binaryOrbitProj G E) id
    refine isQuotientMap_of_isOpenQuotientMap_of_isInducing
      (f := Subtype.val) (g := Subtype.val) (p := qMap) (q := ambQ)
      rfl Topology.IsEmbedding.subtypeVal.isInducing hqMap_surj
      (isOpenQuotientMap_binaryOrbitProj.prodMap IsOpenQuotientMap.id)
      Topology.IsEmbedding.subtypeVal ?_
    rintro ⟨e', α'⟩ ⟨_, ⟨q, rfl⟩, hEq⟩
    have hpe : binaryOrbitProj G E q.val.1 = binaryOrbitProj G E e' := congrArg Prod.fst hEq
    have hα : q.val.2 = α' := congrArg Prod.snd hEq
    refine ⟨⟨(e', α'), ?_⟩, rfl⟩
    change α' 0 = (binaryOrbitProj G B).comp p.toContinuousMap e'
    rw [← hα, q.property]
    exact congrArg p.orbitMap hpe
  have hΦ_const : ∀ q₁ q₂ : Z, qMap q₁ = qMap q₂ → Φ q₁ = Φ q₂ := by
    intro q₁ q₂ hq
    have h1 : binaryOrbitProj G E q₁.val.1 = binaryOrbitProj G E q₂.val.1 :=
      congrArg (fun x ↦ x.val.1) hq
    have h2 : q₁.val.2 = q₂.val.2 := congrArg (fun x ↦ x.val.2) hq
    obtain ⟨g, hg⟩ := binaryOrbitProj_eq_iff.1 h1
    have hq2' : q₂.val = (bact g q₁.val.1 q₁.val.1, q₁.val.2) := Prod.ext hg h2.symm
    have hL2 := hLpath_diag g q₁ q₂ hq2'
    have h02 : (bact g (Lpath q₁) (Lpath q₁)) 0 = p (bact g q₁.val.1 q₁.val.1) := by
      rw [bact_continuousMap_apply, hLpath_zero q₁, p.map_bact]
    have hlift_eq :
        Λ.lift q₂.val.1 (Lpath q₂) (hLpath_zero q₂) =
          bact g (Λ.lift q₁.val.1 (Lpath q₁) (hLpath_zero q₁))
            (Λ.lift q₁.val.1 (Lpath q₁) (hLpath_zero q₁)) := by
      have hcongr := Λ.lift_congr hg hL2 (hLpath_zero q₂) h02
      exact hcongr.trans (Λ.lift_bact g (hLpath_zero q₁) (hLpath_zero q₁) h02)
    ext t
    simp only [Φ, ContinuousMap.comp_apply, hlift_eq, bact_continuousMap_apply,
      binaryOrbitProj_bact_diag]
  let ψ : TauCeti.MappingPathSpace p.orbitMap → C(I, BinaryOrbitQuotient G E) :=
    fun x ↦ Φ (hqMap_surj x).choose
  have hψ_comp : ψ ∘ qMap = Φ := funext fun q ↦ hΦ_const _ _ (hqMap_surj (qMap q)).choose_spec
  have hψ_cont : Continuous ψ := hqMap_quot.continuous_iff.2 (hψ_comp.symm ▸ hΦ_cont)
  let Λorbit : TauCeti.LiftingFunction p.orbitMap :=
    { toContinuousMap := ⟨ψ, hψ_cont⟩
      apply_zero' x := by
        obtain ⟨q, rfl⟩ := hqMap_surj x
        have hval := congrFun hψ_comp q
        change (ψ (qMap q)) 0 = binaryOrbitProj G E q.val.1
        rw [Function.comp_apply] at hval
        rw [hval]
        simp [Φ]
      comp_apply' x := by
        obtain ⟨q, rfl⟩ := hqMap_surj x
        have hval := congrFun hψ_comp q
        change p.orbitMap.comp (ψ (qMap q)) = q.val.2
        rw [Function.comp_apply] at hval
        rw [hval]
        ext t
        change binaryOrbitProj G B (p (Λ.lift q.val.1 (Lpath q) (hLpath_zero q) t)) = q.val.2 t
        rw [Λ.apply_lift, hLpath_proj q t] }
  exact Λorbit.isHurewiczFibration

/-- **Orbit-space descent (diagonally fixed base)**: if `bact g b b = b` for all `g : G` and
`b : B` (in particular if `G` acts trivially on `B`), then `binaryOrbitProj G B` is a
homeomorphism and `p.orbitMap : E | G → B | G` is a Hurewicz fibration. -/
theorem isHurewiczFibration_orbitMap_of_diag_fixed {G : Type*} [Group G] [TopologicalSpace G]
    {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [BinaryAction G E] [BinaryAction G B] [ContinuousBinaryAction G E]
    [ContinuousBinaryAction G B] [IsDistributiveBinaryAction G E] [IsDistributiveBinaryAction G B]
    {p : BinaryActionHom G E B} (hp : IsBinaryHurewiczFibration.{max u v} G p)
    (hdiag : ∀ (g : G) (b : B), bact g b b = b) :
    TauCeti.IsHurewiczFibration.{w} p.orbitMap := by
  have hinj : Function.Injective (binaryOrbitProj G B) := by
    intro b₁ b₂ h
    obtain ⟨g, rfl⟩ := binaryOrbitProj_eq_iff.1 h
    exact (hdiag g b₁).symm
  let eEquiv := Equiv.ofBijective (binaryOrbitProj G B) ⟨hinj, surjective_binaryOrbitProj⟩
  let equiv : B ≃ₜ BinaryOrbitQuotient G B :=
    { toEquiv := eEquiv
      continuous_toFun := (binaryOrbitProj G B).continuous
      continuous_invFun := by
        rw [continuous_def]
        intro U hU
        have hpre : eEquiv.symm ⁻¹' U = binaryOrbitProj G B '' U := by
          ext y
          constructor
          · intro hy
            exact ⟨eEquiv.symm y, hy, eEquiv.apply_symm_apply y⟩
          · rintro ⟨b, hb, rfl⟩
            change eEquiv.symm (binaryOrbitProj G B b) ∈ U
            rwa [show eEquiv.symm (binaryOrbitProj G B b) = b from eEquiv.left_inv b]
        change IsOpen (eEquiv.symm ⁻¹' U)
        rw [hpre]
        exact isOpenMap_binaryOrbitProj U hU }
  exact isHurewiczFibration_orbitMap_of_isCoveringMap hp (isCoveringMap_of_homeomorph equiv)

private theorem diag_bact_diag_comm {G X : Type*} [CommGroup G] [BinaryAction G X]
    [IsDistributiveBinaryAction G X] (g k : G) (x : X) :
    bact g (bact k x x) (bact k x x) = bact (g * k) x x := by
  rw [bact_dist, ← mul_bact, mul_comm k g]

private theorem eq_of_diag_bact_eq_of_free {G B : Type*} [CommGroup G] [BinaryAction G B]
    [IsDistributiveBinaryAction G B]
    (hfree : ∀ (g : G) (b : B), bact g b b = b → g = 1)
    {b s : B} {g₁ g₂ : G} (h₁ : bact g₁ b b = s) (h₂ : bact g₂ b b = s) :
    g₁ = g₂ := by
  have hact : bact (g₁⁻¹ * g₂) b b = b := by
    rw [← diag_bact_diag_comm g₁⁻¹ g₂ b, h₂, ← h₁, bact_inv_diag_bact_diag]
  exact inv_mul_eq_one.mp (hfree (g₁⁻¹ * g₂) b hact)

private theorem isHurewiczFibration_orbitMap_restrict {G : Type*} [CommGroup G]
    [TopologicalSpace G] [CompactSpace G] {E : Type u} {B : Type v}
    [TopologicalSpace E] [TopologicalSpace B] [T2Space B]
    [BinaryAction G E] [BinaryAction G B] [ContinuousBinaryAction G E]
    [ContinuousBinaryAction G B] [IsDistributiveBinaryAction G E] [IsDistributiveBinaryAction G B]
    {p : BinaryActionHom G E B} (hp : IsBinaryHurewiczFibration.{max u v} G p)
    (hfree : ∀ (g : G) (b : B), bact g b b = b → g = 1)
    (U : Set (BinaryOrbitQuotient G B)) (sec : C(U, B))
    (hsec : ∀ u : U, binaryOrbitProj G B (sec u) = u.1) :
    TauCeti.IsHurewiczFibration.{w}
      (Set.MapsTo.restrict p.orbitMap (p.orbitMap ⁻¹' U) U (mapsTo_preimage p.orbitMap U)) := by
  let P := {x : U × E // sec x.1 = p x.2}
  let pPull : P → U := fun x ↦ x.1.1
  have hpPull : TauCeti.IsHurewiczFibration.{w} pPull :=
    (hp.toIsHurewiczFibration : TauCeti.IsHurewiczFibration.{w} p).pullback sec
  let Q := ↥(p.orbitMap ⁻¹' U)
  let rU : Q → U := Set.MapsTo.restrict p.orbitMap (p.orbitMap ⁻¹' U) U
    (mapsTo_preimage p.orbitMap U)
  let E_U := ↥(binaryOrbitProj G E ⁻¹' (p.orbitMap ⁻¹' U))
  let qproj : E_U → Q := (p.orbitMap ⁻¹' U).restrictPreimage (binaryOrbitProj G E)
  have hqproj : IsQuotientMap qproj :=
    (isOpenQuotientMap_binaryOrbitProj.restrictPreimage (p.orbitMap ⁻¹' U)).isQuotientMap
  let uMap : E_U → U := fun e ↦ ⟨p.orbitMap (binaryOrbitProj G E e.1), e.2⟩
  have huMap_cont : Continuous uMap :=
    ((p.orbitMap.continuous.comp (binaryOrbitProj G E).continuous).comp
      continuous_subtype_val).subtype_mk _
  have hexG : ∀ e : E_U, ∃! g : G, bact g (p e.1) (p e.1) = sec (uMap e) := by
    intro e
    have horb : binaryOrbitProj G B (p e.1) = binaryOrbitProj G B (sec (uMap e)) := by
      rw [hsec (uMap e)]
      rfl
    obtain ⟨g, hg⟩ := binaryOrbitProj_eq_iff.1 horb
    exact ⟨g, hg.symm, fun g' hg' ↦ eq_of_diag_bact_eq_of_free hfree hg' hg.symm⟩
  let gFun : E_U → G := fun e ↦ (hexG e).choose
  have hgFun_spec : ∀ e : E_U, bact (gFun e) (p e.1) (p e.1) = sec (uMap e) := fun e ↦
    (hexG e).choose_spec.1
  have hgFun_uniq : ∀ (e : E_U) (g : G), bact g (p e.1) (p e.1) = sec (uMap e) → g = gFun e :=
    fun e g hg ↦ (hexG e).choose_spec.2 g hg
  have hgFun_cont : Continuous gFun := by
    refine continuous_of_isClosed_graph ?_
    have hgraph : gFun.graph =
        {z : E_U × G | bact z.2 (p z.1.1) (p z.1.1) = sec (uMap z.1)} := by
      ext ⟨e, g⟩
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · have heq : gFun e = g := hz
        rw [← heq]
        exact hgFun_spec e
      · exact (hgFun_uniq e g hz).symm
    rw [hgraph]
    exact isClosed_eq
      (continuous_bact_of_continuous continuous_snd
        (p.continuous.comp (continuous_subtype_val.comp continuous_fst))
        (p.continuous.comp (continuous_subtype_val.comp continuous_fst)))
      (sec.continuous.comp (huMap_cont.comp continuous_fst))
  let liftE : E_U → P := fun e ↦
    ⟨(uMap e, bact (gFun e) e.1 e.1), by
      change sec (uMap e) = p (bact (gFun e) e.1 e.1)
      rw [p.map_bact, hgFun_spec e]⟩
  have hliftE_cont : Continuous liftE :=
    (huMap_cont.prodMk (continuous_bact_of_continuous hgFun_cont continuous_subtype_val
      continuous_subtype_val)).subtype_mk _
  have hliftE_const : ∀ e₁ e₂ : E_U, qproj e₁ = qproj e₂ → liftE e₁ = liftE e₂ := by
    intro e₁ e₂ hq
    have hproj : binaryOrbitProj G E e₁.1 = binaryOrbitProj G E e₂.1 := congrArg Subtype.val hq
    have hu_eq : uMap e₁ = uMap e₂ := Subtype.ext (congrArg p.orbitMap hproj)
    obtain ⟨k, hk⟩ := binaryOrbitProj_eq_iff.1 hproj
    have hpe₂ : p e₂.1 = bact k (p e₁.1) (p e₁.1) := by
      rw [hk, p.map_bact]
    have hpeq : bact (gFun e₂ * k) (p e₁.1) (p e₁.1) = sec (uMap e₁) := by
      rw [← diag_bact_diag_comm (gFun e₂) k (p e₁.1), ← hpe₂, hgFun_spec e₂, ← hu_eq]
    have hg_eq : gFun e₂ * k = gFun e₁ := hgFun_uniq e₁ (gFun e₂ * k) hpeq
    refine Subtype.ext (Prod.ext hu_eq ?_)
    change bact (gFun e₁) e₁.1 e₁.1 = bact (gFun e₂) e₂.1 e₂.1
    rw [hk, diag_bact_diag_comm, hg_eq]
  let invFun : Q → P := fun q ↦ liftE (hqproj.surjective q).choose
  have hinv_comp : invFun ∘ qproj = liftE := funext fun e ↦
    hliftE_const _ _ (hqproj.surjective (qproj e)).choose_spec
  have hinv_cont : Continuous invFun := hqproj.continuous_iff.2 (hinv_comp.symm ▸ hliftE_cont)
  let toFun : P → Q := fun x ↦
    ⟨binaryOrbitProj G E x.1.2, by
      change binaryOrbitProj G B (p x.1.2) ∈ U
      rw [← x.2, hsec x.1.1]
      exact x.1.1.2⟩
  have hto_cont : Continuous toFun :=
    ((binaryOrbitProj G E).continuous.comp
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  let eHomeo : P ≃ₜ Q :=
    { toFun := toFun
      invFun := invFun
      left_inv x := by
        rcases x with ⟨⟨u, e⟩, hx⟩
        have he_mem : binaryOrbitProj G E e ∈ p.orbitMap ⁻¹' U := by
          change binaryOrbitProj G B (p e) ∈ U
          rw [← hx, hsec u]
          exact u.2
        let e₀ : E_U := ⟨e, he_mem⟩
        have hcomp := congrFun hinv_comp e₀
        change invFun ⟨binaryOrbitProj G E e, he_mem⟩ = liftE e₀ at hcomp
        change invFun (toFun ⟨(u, e), hx⟩) = ⟨(u, e), hx⟩
        rw [show toFun ⟨(u, e), hx⟩ = ⟨binaryOrbitProj G E e, he_mem⟩ from rfl, hcomp]
        have hu₀ : uMap e₀ = u := by
          refine Subtype.ext ?_
          change binaryOrbitProj G B (p e) = u.1
          rw [← hx, hsec u]
        have hg₁ : (1 : G) = gFun e₀ := hgFun_uniq e₀ 1 (by rw [one_bact, hu₀, hx])
        refine Subtype.ext (Prod.ext hu₀ ?_)
        change bact (gFun e₀) e e = e
        rw [← hg₁, one_bact]
      right_inv q := by
        obtain ⟨e, rfl⟩ := hqproj.surjective q
        have hcomp := congrFun hinv_comp e
        change invFun (qproj e) = liftE e at hcomp
        rw [hcomp]
        exact Subtype.ext (binaryOrbitProj_bact_diag (gFun e) e.1)
      continuous_toFun := hto_cont
      continuous_invFun := hinv_cont }
  have hrU : rU = pPull ∘ eHomeo.symm := by
    ext q
    have hcomp := congrArg Subtype.val (eHomeo.apply_symm_apply q)
    change binaryOrbitProj G E (eHomeo.symm q).1.2 = q.1 at hcomp
    have hp1 : p.orbitMap (binaryOrbitProj G E (eHomeo.symm q).1.2) =
        binaryOrbitProj G B (p (eHomeo.symm q).1.2) := rfl
    change p.orbitMap q.1 = (eHomeo.symm q).1.1.1
    rw [← hcomp, hp1, ← (eHomeo.symm q).2, hsec]
  change TauCeti.IsHurewiczFibration.{w} rU
  rw [hrU]
  exact hpPull.comp_homeomorph eHomeo.symm

/-- **Orbit-space descent (free diagonal action with local sections over a numerable cover)**:
let `G` be a commutative group carrying a compact topology, `E` and `B` distributive continuous
binary `G`-spaces with `B` Hausdorff, and `p : E → B` a bi-equivariant Hurewicz `G`-fibration. If
`G` acts freely on the diagonal of `B` and `binaryOrbitProj G B : B → B | G` admits continuous
local sections over a cover subordinate to a partition of unity `ρ`, then
`p.orbitMap : E | G → B | G` is an ordinary Hurewicz fibration in every universe `Type w`. -/
theorem isHurewiczFibration_orbitMap_of_partitionOfUnity {ι : Type*} {G : Type*} [CommGroup G]
    [TopologicalSpace G] [CompactSpace G] {E : Type u} {B : Type v}
    [TopologicalSpace E] [TopologicalSpace B] [T2Space B]
    [BinaryAction G E] [BinaryAction G B] [ContinuousBinaryAction G E]
    [ContinuousBinaryAction G B] [IsDistributiveBinaryAction G E] [IsDistributiveBinaryAction G B]
    {p : BinaryActionHom G E B} (hp : IsBinaryHurewiczFibration.{max u v} G p)
    (hfree : ∀ (g : G) (b : B), bact g b b = b → g = 1)
    {U : ι → Set (BinaryOrbitQuotient G B)}
    (ρ : PartitionOfUnity ι (BinaryOrbitQuotient G B))
    (hρ : ∀ i, Function.support (ρ i) ⊆ U i)
    (sec : ∀ i, C(U i, B))
    (hsec : ∀ i (u : U i), binaryOrbitProj G B (sec i u) = u.1) :
    TauCeti.IsHurewiczFibration.{w} p.orbitMap :=
  TauCeti.isHurewiczFibration_of_partitionOfUnity p.orbitMap.continuous ρ hρ fun i ↦
    isHurewiczFibration_orbitMap_restrict hp hfree (U i) (sec i) (hsec i)

/-- **Orbit-space descent (free diagonal action over an open cover of a normal paracompact
quotient)**: when `B | G` is normal and paracompact and `binaryOrbitProj G B` admits continuous
local sections over an open cover of `B | G`, `p.orbitMap : E | G → B | G` is a Hurewicz
fibration. -/
theorem isHurewiczFibration_orbitMap_of_isOpenCover {ι : Type*} {G : Type*} [CommGroup G]
    [TopologicalSpace G] [CompactSpace G] {E : Type u} {B : Type v}
    [TopologicalSpace E] [TopologicalSpace B] [T2Space B]
    [BinaryAction G E] [BinaryAction G B] [ContinuousBinaryAction G E]
    [ContinuousBinaryAction G B] [IsDistributiveBinaryAction G E] [IsDistributiveBinaryAction G B]
    [NormalSpace (BinaryOrbitQuotient G B)] [ParacompactSpace (BinaryOrbitQuotient G B)]
    {p : BinaryActionHom G E B} (hp : IsBinaryHurewiczFibration.{max u v} G p)
    (hfree : ∀ (g : G) (b : B), bact g b b = b → g = 1)
    {U : ι → Set (BinaryOrbitQuotient G B)} (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ u, ∃ i, u ∈ U i) (sec : ∀ i, C(U i, B))
    (hsec : ∀ i (u : U i), binaryOrbitProj G B (sec i u) = u.1) :
    TauCeti.IsHurewiczFibration.{w} p.orbitMap := by
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hU fun u _ ↦
    mem_iUnion.2 (hcov u)
  exact isHurewiczFibration_orbitMap_of_partitionOfUnity hp hfree ρ
    (fun i ↦ (subset_tsupport _).trans (hρ i)) sec hsec

/-- **Orbit-space descent (finite group acting freely on the diagonal)**: when `G` is finite and
commutative, `B` is Hausdorff, and `G` acts freely on the diagonal of `B`, `binaryOrbitProj G B`
is a covering map and `p.orbitMap : E | G → B | G` is a Hurewicz fibration. -/
theorem isHurewiczFibration_orbitMap_of_finite_free {G : Type*} [CommGroup G] [TopologicalSpace G]
    [Finite G] {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B] [T2Space B]
    [BinaryAction G E] [BinaryAction G B] [ContinuousBinaryAction G E]
    [ContinuousBinaryAction G B] [IsDistributiveBinaryAction G E] [IsDistributiveBinaryAction G B]
    {p : BinaryActionHom G E B} (hp : IsBinaryHurewiczFibration.{max u v} G p)
    (hfree : ∀ (g : G) (b : B), bact g b b = b → g = 1) :
    TauCeti.IsHurewiczFibration.{w} p.orbitMap := by
  classical
  let _ := BinaryAction.binaryDiagMulAction G B
  have _ : ContinuousConstSMul G B :=
    ⟨fun g ↦ continuous_diag_bact_left g⟩
  have hqc : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G B)) G :=
    { toIsQuotientMap := isQuotientMap_quotient_mk'
      toContinuousConstSMul := inferInstance
      apply_eq_iff_mem_orbit := Quotient.eq''
      disjoint := fun b ↦ by
        have hne : ∀ g : {g : G // g ≠ 1}, g.1 • b ≠ b := fun g h ↦ g.2 (hfree g.1 b h)
        choose u v hu hv huv using fun g : {g : G // g ≠ 1} ↦ t2_separation_nhds (hne g)
        refine ⟨⋂ g : {g : G // g ≠ 1}, v g ∩ ((g.1 • ·) ⁻¹' u g), ?_, fun g hg ↦ ?_⟩
        · refine Filter.iInter_mem.2 fun g ↦ Filter.inter_mem (hv g) ?_
          exact (continuous_const_smul g.1).continuousAt.preimage_mem_nhds
            (by simpa using hu g)
        · by_contra hg1
          obtain ⟨_, ⟨z, hz, rfl⟩, hgz⟩ := hg
          rw [mem_iInter] at hz hgz
          exact (huv ⟨g, hg1⟩).le_bot ⟨(hz ⟨g, hg1⟩).2, (hgz ⟨g, hg1⟩).1⟩ }
  let eqQ := binaryOrbitQuotientHomeomorphDiagQuotient G B
  have hcov : IsCoveringMap (binaryOrbitProj G B) := by
    have heq : (binaryOrbitProj G B : B → BinaryOrbitQuotient G B) =
        eqQ.symm ∘ Quotient.mk (MulAction.orbitRel G B) := by
      ext b
      rfl
    rw [heq]
    exact (hqc.homeomorph_comp eqQ.symm).isCoveringMap
  exact isHurewiczFibration_orbitMap_of_isCoveringMap hp hcov

/-- **Orbit-space descent (torus acting freely on the diagonal)**: when `G` is a compact torus
`G ≃ₜ* (ι → Circle)` (`[Finite ι]`), `B` is paracompact Hausdorff, and `G` acts freely on the
diagonal of `B`, Gleason's character-averaging slice supplies continuous local sections of
`binaryOrbitProj G B` and `p.orbitMap : E | G → B | G` is a Hurewicz fibration. -/
theorem isHurewiczFibration_orbitMap_of_torus_free {ι : Type*} [Finite ι]
    {G : Type*} [CommGroup G] [TopologicalSpace G] (e : G ≃ₜ* (ι → Circle))
    {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [T2Space B] [ParacompactSpace B]
    [BinaryAction G E] [BinaryAction G B] [ContinuousBinaryAction G E]
    [ContinuousBinaryAction G B] [IsDistributiveBinaryAction G E] [IsDistributiveBinaryAction G B]
    {p : BinaryActionHom G E B} (hp : IsBinaryHurewiczFibration.{max u v} G p)
    (hfree : ∀ (g : G) (b : B), bact g b b = b → g = 1) :
    TauCeti.IsHurewiczFibration.{w} p.orbitMap := by
  have _ : CompactSpace G := e.toHomeomorph.symm.compactSpace
  let _ := BinaryAction.binaryDiagMulAction G B
  have _ : ContinuousSMul G B := BinaryAction.continuousSMul_binaryDiagMulAction G B
  have _ : IsTopologicalGroup G := e.isInducing.isTopologicalGroup e.toMonoidHom
  have _ : NormalSpace (MulAction.orbitRel.Quotient G B) := MulAction.normalSpace_orbitRelQuotient
  have _ : ParacompactSpace (MulAction.orbitRel.Quotient G B) :=
    MulAction.paracompactSpace_orbitRelQuotient
  let eqQ : BinaryOrbitQuotient G B ≃ₜ MulAction.orbitRel.Quotient G B :=
    binaryOrbitQuotientHomeomorphDiagQuotient G B
  have _ : NormalSpace (BinaryOrbitQuotient G B) := eqQ.symm.normalSpace
  have _ : ParacompactSpace (BinaryOrbitQuotient G B) :=
    eqQ.paracompactSpace_iff.2 inferInstance
  have hstab : ∀ b : B, MulAction.stabilizer G b = ⊥ := fun b ↦ by
    ext g
    simp only [Subgroup.mem_bot, MulAction.mem_stabilizer_iff]
    exact ⟨fun h ↦ hfree g b h, fun h ↦ h ▸ one_bact b b⟩
  choose φ hφ _ using fun y : MulAction.orbitRel.Quotient G B ↦
    TauCeti.exists_trivialization_of_forall_stabilizer_eq_bot e hstab y
  let U (y : MulAction.orbitRel.Quotient G B) : Set (BinaryOrbitQuotient G B) :=
    eqQ ⁻¹' (φ y).baseSet
  have hU_open (y : MulAction.orbitRel.Quotient G B) : IsOpen (U y) :=
    (φ y).open_baseSet.preimage eqQ.continuous
  have hU_cov (u : BinaryOrbitQuotient G B) : ∃ y, u ∈ U y :=
    ⟨eqQ u, hφ (eqQ u)⟩
  let sec (y : MulAction.orbitRel.Quotient G B) : C(U y, B) :=
    ⟨fun u ↦ (φ y).toOpenPartialHomeomorph.symm (eqQ u.1, (1 : G)), by
      have hmap : Continuous fun u : U y ↦ (eqQ u.1, (1 : G)) :=
        (eqQ.continuous.comp continuous_subtype_val).prodMk continuous_const
      refine (φ y).toOpenPartialHomeomorph.continuousOn_symm.comp_continuous hmap fun u ↦ ?_
      rw [(φ y).target_eq]
      exact ⟨u.2, mem_univ _⟩⟩
  have hsec (y : MulAction.orbitRel.Quotient G B) (u : U y) :
      binaryOrbitProj G B (sec y u) = u.1 := by
    apply eqQ.injective
    have hproj : Quotient.mk (MulAction.orbitRel G B) (sec y u) = eqQ u.1 := by
      have hmem : (eqQ u.1, (1 : G)) ∈ (φ y).target := by
        rw [(φ y).target_eq]
        exact ⟨u.2, mem_univ _⟩
      exact (φ y).proj_symm_apply hmem
    exact hproj
  exact isHurewiczFibration_orbitMap_of_isOpenCover hp hfree hU_open hU_cov sec hsec

end OrbitSpaceDescent

end PaperLib
