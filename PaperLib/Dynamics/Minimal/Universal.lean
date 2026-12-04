module

public import PaperLib.Dynamics.Minimal.Equicontinuous.Basic
public import PaperLib.Dynamics.Minimal.Factor
public import PaperLib.GroupTheory.Amenable.UEB
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Maps.Basic

import Mathlib.Topology.ContinuousMap.Ideals

/-!
# Universal Minimal Flows and Extremely Amenable Stabilizers

This module develops the theory of universal minimal flows (`MulAction.IsUniversalMinimalFlow`)
for topological monoid and group actions on compact Hausdorff spaces, together with their
relationship to coalescence, stabilizer fixed points, and extreme amenability
(`TauCeti.IsExtremelyAmenable`):

1. **Universal Minimal Flows**: definition and basic API (`MulAction.IsUniversalMinimalFlow`,
   `_def`, `_iff`, accessors, automatic surjectivity constructor, invariance under equivariant
   homeomorphisms, and `ULift` target-universe transfer).
2. **Transitive Actions and the Stabilizer Fixed-Point Criterion**: if the orbit map
   $g \mapsto g \cdot x_0$ is a quotient map (in particular, for any transitive continuous action
   on a compact discrete space), then $X$ is a universal minimal flow of $G$ if and only if for
   every nonempty compact Hausdorff minimal $G$-flow $Y$, the stabilizer $\mathrm{Stab}_G(x_0)$
   fixes a point of $Y$. Every compact Hausdorff topological group $G$ acting on itself by left
   multiplication is a universal minimal flow of $G$.
3. **Coalescence and Uniqueness**: any finite system is coalescent
   (`MulAction.isCoalescent_of_finite`), and any coalescent (in particular finite) universal
   minimal flow is unique up to $G$-equivariant homeomorphism.
4. **Extreme Amenability and Stabilizer Criteria**: fixed-point theorem on compact Hausdorff flows
   for `TauCeti.IsExtremelyAmenable` via Gelfand duality on $C(Y, \mathbb{C})$, equivalence
   between extreme amenability, the fixed-point property on compact Hausdorff flows, and
   triviality of the universal minimal flow (`PUnit`), target-universe reduction for topological
   groups via the Samuel compactification `WeakDual.characterSpace ℂ (TauCeti.ComplexUCB G)`, and
   the transitive extremely amenable stabilizer theorem for universal minimal flows.
5. **Concrete and `[Nontrivial]` Witnesses**: trivial universal minimal flow on indiscrete
   `Multiplicative ℤ`, nontrivial finite universal minimal flow on `Multiplicative (ZMod 2)`,
   failure of `PUnit` to be universal for discrete `Multiplicative (ZMod 2)`, a nontrivial finite
   minimal `Multiplicative (ZMod 4)`-flow (`Multiplicative (ZMod 2)`) that is not universal,
   non-minimality vs universality separation, and concrete uniqueness between
   `Multiplicative (ZMod 2)` and `ZMod 2`.

All results in this module are proved under standard Lean axioms.

## Main declarations

- `MulAction.IsUniversalMinimalFlow`, `MulAction.isUniversalMinimalFlow_def`,
  `MulAction.isUniversalMinimalFlow_iff`,
  `MulAction.IsUniversalMinimalFlow.of_equivariant_homeomorph`,
  `MulAction.IsUniversalMinimalFlow.of_ulift_target`: universal minimal flows and basic
  persistence.
- `MulAction.isUniversalMinimalFlow_of_isQuotientMap_orbit_of_stabilizer_fixedPoint`,
  `MulAction.isUniversalMinimalFlow_iff_of_isQuotientMap_orbit`,
  `MulAction.isUniversalMinimalFlow_of_isPretransitive_of_discrete`,
  `MulAction.isUniversalMinimalFlow_iff_of_isPretransitive_of_discrete`,
  `MulAction.isUniversalMinimalFlow_self_of_compactSpace`: quotient-orbit and discrete-transitive
  stabilizer criteria for universal minimal flows.
- `MulAction.isCoalescent_of_finite`,
  `MulAction.IsUniversalMinimalFlow.exists_equivariant_homeomorph_of_isCoalescent`,
  `MulAction.IsUniversalMinimalFlow.exists_equivariant_homeomorph_of_finite`: coalescence and
  uniqueness of universal minimal flows up to equivariant homeomorphism.
- `MulAction.exists_fixedPoint_of_isExtremelyAmenable`,
  `MulAction.subsingleton_of_isMinimal_of_isExtremelyAmenable`,
  `MulAction.isExtremelyAmenable_iff_forall_compact_exists_fixedPoint`,
  `MulAction.isUniversalMinimalFlow_of_subsingleton_of_isExtremelyAmenable`,
  `MulAction.isExtremelyAmenable_iff_isUniversalMinimalFlow_punit`,
  `MulAction.subsingleton_of_isUniversalMinimalFlow_of_isExtremelyAmenable`,
  `MulAction.IsUniversalMinimalFlow.of_target_same_univ`,
  `MulAction.isUniversalMinimalFlow_of_isQuotientMap_of_isExtremelyAmenable_stabilizer`,
  `MulAction.isUniversalMinimalFlow_of_isPretransitive_of_isExtremelyAmenable_stabilizer`:
  extreme amenability fixed-point characterizations, Samuel universe reduction, and extremely
  amenable stabilizer criteria.
- `MulAction.exists_nontrivial_group_isUniversalMinimalFlow_punit`,
  `MulAction.isUniversalMinimalFlow_multiplicative_zmod_two`,
  `MulAction.not_isUniversalMinimalFlow_punit_multiplicative_zmod_two`,
  `MulAction.exists_nontrivial_isMinimal_not_isUniversalMinimalFlow`,
  `MulAction.exists_nontrivial_isUniversalMinimalFlow_and_uniqueness`: concrete and `[Nontrivial]`
  separation and uniqueness witnesses.
-/

@[expose] public section

open Filter Function Set Topology
open scoped BoundedContinuousFunction Pointwise Topology

universe u v v' w w'

namespace MulAction

/-! ### Section 1: Universal Minimal Flows -/

section UniversalDef

/-- A compact Hausdorff $G$-space $X$ is a *universal minimal flow* of the topological monoid $G$
(relative to target minimal flows in `Type w`) if $X$ is nonempty, the action of $G$ on $X$ is
minimal and jointly continuous, and every nonempty compact Hausdorff jointly continuous minimal
$G$-flow $Y : \mathrm{Type}\,w$ admits a continuous surjective $G$-equivariant map
$\varphi : C(X, Y)$. -/
@[nolint unusedArguments]
def IsUniversalMinimalFlow (G : Type u) (X : Type v) [Monoid G] [TopologicalSpace G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X] : Prop :=
  Nonempty X ∧ IsMinimal G X ∧ ContinuousSMul G X ∧
    ∀ {Y : Type w} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [Nonempty Y]
      [MulAction G Y] [ContinuousSMul G Y], IsMinimal G Y →
        ∃ φ : C(X, Y), Surjective φ ∧ ∀ (g : G) (x : X), φ (g • x) = g • φ x

/-- Definitional unfolding of `MulAction.IsUniversalMinimalFlow`. -/
lemma isUniversalMinimalFlow_def (G : Type u) (X : Type v) [Monoid G]
    [TopologicalSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X] :
    IsUniversalMinimalFlow.{u, v, w} G X =
      (Nonempty X ∧ IsMinimal G X ∧ ContinuousSMul G X ∧
        ∀ {Y : Type w} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [Nonempty Y]
          [MulAction G Y] [ContinuousSMul G Y], IsMinimal G Y →
            ∃ φ : C(X, Y), Surjective φ ∧ ∀ (g : G) (x : X), φ (g • x) = g • φ x) :=
  rfl

/-- Characterization of `MulAction.IsUniversalMinimalFlow` by nonemptiness, minimality, joint
continuity, and the existence of continuous surjective equivariant factors onto every minimal
flow. -/
lemma isUniversalMinimalFlow_iff {G : Type u} {X : Type v} [Monoid G]
    [TopologicalSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X] :
    IsUniversalMinimalFlow.{u, v, w} G X ↔
      Nonempty X ∧ IsMinimal G X ∧ ContinuousSMul G X ∧
        ∀ {Y : Type w} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [Nonempty Y]
          [MulAction G Y] [ContinuousSMul G Y], IsMinimal G Y →
            ∃ φ : C(X, Y), Surjective φ ∧ ∀ (g : G) (x : X), φ (g • x) = g • φ x :=
  Iff.rfl

section BasicAPI

variable {G : Type u} {X : Type v} [Monoid G] [TopologicalSpace G] [TopologicalSpace X]
  [CompactSpace X] [T2Space X] [MulAction G X]

/-- Every universal minimal flow is nonempty. -/
theorem IsUniversalMinimalFlow.nonempty (h : IsUniversalMinimalFlow.{u, v, w} G X) :
    Nonempty X := h.1

/-- Every universal minimal flow carries a minimal action. -/
theorem IsUniversalMinimalFlow.isMinimal (h : IsUniversalMinimalFlow.{u, v, w} G X) :
    IsMinimal G X := h.2.1

/-- Every universal minimal flow carries a jointly continuous action. -/
theorem IsUniversalMinimalFlow.continuousSMul (h : IsUniversalMinimalFlow.{u, v, w} G X) :
    ContinuousSMul G X := h.2.2.1

/-- Every universal minimal flow maps continuously, surjectively, and equivariantly onto any
nonempty compact Hausdorff minimal $G$-flow in the target universe. -/
theorem IsUniversalMinimalFlow.exists_surjective_equivariant
    (h : IsUniversalMinimalFlow.{u, v, w} G X) (Y : Type w) [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] [Nonempty Y] [MulAction G Y] [ContinuousSMul G Y] [IsMinimal G Y] :
    ∃ φ : C(X, Y), Surjective φ ∧ ∀ (g : G) (x : X), φ (g • x) = g • φ x :=
  h.2.2.2 (Y := Y) inferInstance

/-- Constructor for `MulAction.IsUniversalMinimalFlow` using automatic surjectivity onto minimal
Hausdorff targets (`MulAction.surjective_of_isMinimal`). -/
theorem IsUniversalMinimalFlow.of_forall_exists_equivariant [Nonempty X] [IsMinimal G X]
    [ContinuousSMul G X]
    (h : ∀ {Y : Type w} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [Nonempty Y]
      [MulAction G Y] [ContinuousSMul G Y], IsMinimal G Y →
        ∃ φ : C(X, Y), ∀ (g : G) (x : X), φ (g • x) = g • φ x) :
    IsUniversalMinimalFlow.{u, v, w} G X := by
  refine ⟨inferInstance, inferInstance, inferInstance, fun {Y} _ _ _ _ _ _ hYmin ↦ ?_⟩
  obtain ⟨φ, hφeq⟩ := h hYmin
  exact ⟨φ, surjective_of_isMinimal φ.continuous hφeq, hφeq⟩

/-- Universal minimality is invariant under $G$-equivariant homeomorphisms. -/
theorem IsUniversalMinimalFlow.of_equivariant_homeomorph {X' : Type v'} [TopologicalSpace X']
    [CompactSpace X'] [T2Space X'] [MulAction G X'] [ContinuousSMul G X']
    (hX : IsUniversalMinimalFlow.{u, v, w} G X) (e : X ≃ₜ X')
    (heq : ∀ (g : G) (x : X), e (g • x) = g • e x) :
    IsUniversalMinimalFlow.{u, v', w} G X' := by
  have _ : Nonempty X := hX.nonempty
  have _ : IsMinimal G X := hX.isMinimal
  have _ : Nonempty X' := ⟨e (Classical.arbitrary X)⟩
  have _ : IsMinimal G X' :=
    IsMinimal.of_surjective_equivariant (M := G) (N := G) (φ := id)
      e.continuous e.surjective heq
  refine IsUniversalMinimalFlow.of_forall_exists_equivariant fun {Y} _ _ _ _ _ _ hYmin ↦ ?_
  obtain ⟨φ, _, hφeq⟩ := hX.2.2.2 hYmin
  refine ⟨φ.comp ⟨e.symm, e.symm.continuous⟩, fun g x' ↦ ?_⟩
  have heq_symm : e.symm (g • x') = g • e.symm x' := by
    apply e.injective
    rw [e.apply_symm_apply, heq, e.apply_symm_apply]
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [heq_symm, hφeq]

/-- Lowering the target universe via `ULift`: if $X$ is universal for flows in `Type (max w w')`,
then $X$ is universal for flows in `Type w`. -/
theorem IsUniversalMinimalFlow.of_ulift_target
    (hX : IsUniversalMinimalFlow.{u, v, max w w'} G X) :
    IsUniversalMinimalFlow.{u, v, w} G X := by
  refine ⟨hX.nonempty, hX.isMinimal, hX.continuousSMul, fun {Y} _ _ _ _ _ _ hYmin ↦ ?_⟩
  let actU : MulAction G (ULift.{w'} Y) :=
    { smul := fun g y ↦ ULift.up (g • y.down)
      one_smul := fun y ↦ congrArg ULift.up (one_smul G y.down)
      mul_smul := fun g₁ g₂ y ↦ congrArg ULift.up (mul_smul g₁ g₂ y.down) }
  have csmulU : ContinuousSMul G (ULift.{w'} Y) :=
    ⟨continuous_uliftUp.comp (continuous_fst.smul (continuous_uliftDown.comp continuous_snd))⟩
  have minU : IsMinimal G (ULift.{w'} Y) :=
    IsMinimal.of_surjective_equivariant (M := G) (N := G) (φ := id)
      continuous_uliftUp ULift.up_surjective fun _ _ ↦ rfl
  obtain ⟨φ, hφs, hφeq⟩ := hX.2.2.2 minU
  refine ⟨⟨fun x ↦ (φ x).down, continuous_uliftDown.comp φ.continuous⟩,
    ULift.down_surjective.comp hφs, fun g x ↦ ?_⟩
  exact congrArg ULift.down (hφeq g x)

end BasicAPI

end UniversalDef

/-! ### Section 2: Quotient Orbit Maps, Transitive Actions, and Stabilizer Criterion -/

section TransitiveAndStabilizer

/-- If a single point $x_0 \in X$ has a surjective orbit map $g \mapsto g \cdot x_0$ under a group
$G$, then the action of $G$ on $X$ is transitive (`MulAction.IsPretransitive G X`). -/
theorem isPretransitive_of_surjective_smul {G X : Type*} [Group G] [MulAction G X] {x₀ : X}
    (hsurj : Surjective (fun g : G ↦ g • x₀)) : IsPretransitive G X := by
  refine ⟨fun x₁ x₂ ↦ ?_⟩
  obtain ⟨g₁, rfl⟩ := hsurj x₁
  obtain ⟨g₂, rfl⟩ := hsurj x₂
  exact ⟨g₂ * g₁⁻¹, by rw [mul_smul, inv_smul_smul]⟩

/-- Every minimal monoid action on a finite $T_1$ topological space is transitive. -/
theorem isPretransitive_of_isMinimal_of_finite {M X : Type*} [Monoid M] [TopologicalSpace X]
    [T1Space X] [Finite X] [MulAction M X] [IsMinimal M X] : IsPretransitive M X := by
  refine ⟨fun x y ↦ ?_⟩
  have hcl : IsClosed (MulAction.orbit M x) := (MulAction.orbit M x).toFinite.isClosed
  have huniv : MulAction.orbit M x = Set.univ := by
    rw [← hcl.closure_eq]
    exact (MulAction.dense_orbit M x).closure_eq
  exact MulAction.mem_orbit_iff.mp (huniv.symm ▸ Set.mem_univ y)

private lemma isQuotientMap_of_continuous_surjective_discrete {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [DiscreteTopology B] {f : A → B} (hc : Continuous f)
    (hs : Surjective f) : Topology.IsQuotientMap f :=
  Topology.isQuotientMap_iff_isClosed.mpr
    ⟨hs, fun s ↦ ⟨fun _ ↦ (isClosed_discrete s).preimage hc, fun _ ↦ isClosed_discrete s⟩⟩

/-- **Quotient-Orbit Stabilizer Criterion for Universal Minimal Flows**: if $G$ acts continuously
on a compact Hausdorff space $X$, $x_0 \in X$ has a quotient orbit map $g \mapsto g \cdot x_0$,
and for every nonempty minimal compact Hausdorff continuous $G$-flow $Y$ in `Type w` the
stabilizer `MulAction.stabilizer G x₀` fixes a point of $Y$, then $X$ is a universal minimal flow
of $G$. -/
theorem isUniversalMinimalFlow_of_isQuotientMap_orbit_of_stabilizer_fixedPoint
    {G : Type u} {X : Type v} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] (x₀ : X)
    (hquot : Topology.IsQuotientMap (fun g : G ↦ g • x₀))
    (hfix : ∀ {Y : Type w} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [Nonempty Y]
      [MulAction G Y] [ContinuousSMul G Y], IsMinimal G Y →
        ∃ y₀ : Y, ∀ h ∈ stabilizer G x₀, h • y₀ = y₀) :
    IsUniversalMinimalFlow.{u, v, w} G X := by
  classical
  have _ : Nonempty X := ⟨x₀⟩
  have _ : IsPretransitive G X := isPretransitive_of_surjective_smul hquot.surjective
  have _ : IsMinimal G X := inferInstance
  refine IsUniversalMinimalFlow.of_forall_exists_equivariant fun {Y} _ _ _ _ _ _ hYmin ↦ ?_
  obtain ⟨y₀, hy₀⟩ := hfix hYmin
  let φFun : X → Y := fun x ↦ (Classical.choose (hquot.surjective x)) • y₀
  have hφ_orbit : ∀ g : G, φFun (g • x₀) = g • y₀ := by
    intro g
    have hg' : (Classical.choose (hquot.surjective (g • x₀))) • x₀ = g • x₀ :=
      Classical.choose_spec (hquot.surjective (g • x₀))
    have hstab : g⁻¹ * Classical.choose (hquot.surjective (g • x₀)) ∈ stabilizer G x₀ := by
      change (g⁻¹ * Classical.choose (hquot.surjective (g • x₀))) • x₀ = x₀
      rw [mul_smul, hg', inv_smul_smul]
    have hfix' := hy₀ _ hstab
    calc φFun (g • x₀)
        = (g * (g⁻¹ * Classical.choose (hquot.surjective (g • x₀)))) • y₀ := by
          simp only [φFun, mul_inv_cancel_left]
      _ = g • ((g⁻¹ * Classical.choose (hquot.surjective (g • x₀))) • y₀) := mul_smul _ _ _
      _ = g • y₀ := by rw [hfix']
  have hφ_cont : Continuous φFun := by
    refine hquot.continuous_iff.mpr ?_
    have heq : φFun ∘ (fun g : G ↦ g • x₀) = fun g : G ↦ g • y₀ := funext hφ_orbit
    rw [heq]
    exact continuous_id.smul continuous_const
  refine ⟨⟨φFun, hφ_cont⟩, fun g x ↦ ?_⟩
  obtain ⟨g', rfl⟩ := hquot.surjective x
  change φFun (g • (g' • x₀)) = g • φFun (g' • x₀)
  rw [← mul_smul, hφ_orbit (g * g'), hφ_orbit g', mul_smul]

/-- Conversely, if $X$ is a universal minimal flow of $G$ and $x_0 \in X$, then
`MulAction.stabilizer G x₀` fixes a point in every nonempty minimal compact Hausdorff continuous
$G$-flow $Y$. -/
theorem stabilizer_fixedPoint_of_isUniversalMinimalFlow {G : Type u} {X : Type v} [Group G]
    [TopologicalSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X]
    (hX : IsUniversalMinimalFlow.{u, v, w} G X) (x₀ : X) (Y : Type w) [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] [Nonempty Y] [MulAction G Y] [ContinuousSMul G Y]
    (hYmin : IsMinimal G Y) :
    ∃ y₀ : Y, ∀ h ∈ stabilizer G x₀, h • y₀ = y₀ := by
  obtain ⟨φ, _, hφeq⟩ := hX.2.2.2 hYmin
  refine ⟨φ x₀, fun h hh ↦ ?_⟩
  have hhx : h • x₀ = x₀ := hh
  rw [← hφeq h x₀, hhx]

/-- Full equivalence of the stabilizer fixed-point condition whenever $x_0 \in X$ has a quotient
orbit map $g \mapsto g \cdot x_0$. -/
theorem isUniversalMinimalFlow_iff_of_isQuotientMap_orbit {G : Type u} {X : Type v} [Group G]
    [TopologicalSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X]
    [ContinuousSMul G X] (x₀ : X) (hquot : Topology.IsQuotientMap (fun g : G ↦ g • x₀)) :
    IsUniversalMinimalFlow.{u, v, w} G X ↔
      ∀ {Y : Type w} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [Nonempty Y]
        [MulAction G Y] [ContinuousSMul G Y], IsMinimal G Y →
          ∃ y₀ : Y, ∀ h ∈ stabilizer G x₀, h • y₀ = y₀ :=
  ⟨fun hX {Y} _ _ _ _ _ _ hYmin ↦ stabilizer_fixedPoint_of_isUniversalMinimalFlow hX x₀ Y hYmin,
    isUniversalMinimalFlow_of_isQuotientMap_orbit_of_stabilizer_fixedPoint x₀ hquot⟩

/-- **Discrete-Transitive Stabilizer Criterion for Universal Minimal Flows**: if a topological
group $G$ acts continuously and transitively on a compact discrete space $X$ with basepoint
$x_0 \in X$, and `MulAction.stabilizer G x₀` fixes a point in every nonempty minimal compact
Hausdorff continuous $G$-flow $Y$ in `Type w`, then $X$ is a universal minimal flow of $G$. -/
theorem isUniversalMinimalFlow_of_isPretransitive_of_discrete {G : Type u} {X : Type v} [Group G]
    [TopologicalSpace G] [TopologicalSpace X] [DiscreteTopology X] [CompactSpace X]
    [MulAction G X] [ContinuousSMul G X] [IsPretransitive G X] (x₀ : X)
    (hfix : ∀ {Y : Type w} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [Nonempty Y]
      [MulAction G Y] [ContinuousSMul G Y], IsMinimal G Y →
        ∃ y₀ : Y, ∀ h ∈ stabilizer G x₀, h • y₀ = y₀) :
    IsUniversalMinimalFlow.{u, v, w} G X :=
  isUniversalMinimalFlow_of_isQuotientMap_orbit_of_stabilizer_fixedPoint x₀
    (isQuotientMap_of_continuous_surjective_discrete (continuous_id.smul continuous_const)
      (surjective_smul G x₀))
    hfix

/-- Two-way characterization of universal minimality for transitive continuous group actions on
compact discrete spaces. -/
theorem isUniversalMinimalFlow_iff_of_isPretransitive_of_discrete {G : Type u} {X : Type v}
    [Group G] [TopologicalSpace G] [TopologicalSpace X] [DiscreteTopology X] [CompactSpace X]
    [MulAction G X] [ContinuousSMul G X] [IsPretransitive G X] (x₀ : X) :
    IsUniversalMinimalFlow.{u, v, w} G X ↔
      ∀ {Y : Type w} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [Nonempty Y]
        [MulAction G Y] [ContinuousSMul G Y], IsMinimal G Y →
          ∃ y₀ : Y, ∀ h ∈ stabilizer G x₀, h • y₀ = y₀ :=
  isUniversalMinimalFlow_iff_of_isQuotientMap_orbit x₀
    (isQuotientMap_of_continuous_surjective_discrete (continuous_id.smul continuous_const)
      (surjective_smul G x₀))

/-- Every compact Hausdorff topological group $G$ acting on itself by left multiplication is a
universal minimal flow of $G$. -/
theorem isUniversalMinimalFlow_self_of_compactSpace (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] :
    IsUniversalMinimalFlow.{u, u, w} G G := by
  have horb : (fun g : G ↦ g • (1 : G)) = id := funext mul_one
  refine isUniversalMinimalFlow_of_isQuotientMap_orbit_of_stabilizer_fixedPoint (1 : G)
    (horb ▸ Topology.IsQuotientMap.id) fun {Y} _ _ _ ⟨y₀⟩ _ _ _ ↦ ⟨y₀, fun h hh ↦ ?_⟩
  have hh1 : h = 1 := by simpa only [mem_stabilizer_iff, smul_eq_mul, mul_one] using hh
  rw [hh1, one_smul]

end TransitiveAndStabilizer

/-! ### Section 3: Coalescence and Uniqueness up to Equivariant Homeomorphism -/

section CoalescenceAndUniqueness

/-- Every action on a finite topological space is coalescent (`MulAction.IsCoalescent`). -/
theorem isCoalescent_of_finite (M X : Type*) [TopologicalSpace X] [Finite X] [SMul M X] :
    IsCoalescent M X where
  bijective_of_surjective _ _ hsurj _ := hsurj.bijective_of_finite

/-- **Uniqueness of Coalescent Universal Minimal Flows**: if $X$ is coalescent and both $X$ and
$X'$ are universal minimal flows of $G$ (each universal for the other's universe), then there
exists a $G$-equivariant homeomorphism $e : X \simeq_t X'$. -/
theorem IsUniversalMinimalFlow.exists_equivariant_homeomorph_of_isCoalescent {G : Type u}
    {X : Type v} {X' : Type v'} [Monoid G] [TopologicalSpace G] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [MulAction G X] [TopologicalSpace X'] [CompactSpace X']
    [T2Space X'] [MulAction G X'] (hX : IsUniversalMinimalFlow.{u, v, v'} G X)
    (hX' : IsUniversalMinimalFlow.{u, v', v} G X') (hcoal : IsCoalescent G X) :
    ∃ e : X ≃ₜ X', ∀ (g : G) (x : X), e (g • x) = g • e x := by
  have _ : Nonempty X := hX.nonempty
  have _ : IsMinimal G X := hX.isMinimal
  have _ : ContinuousSMul G X := hX.continuousSMul
  have _ : Nonempty X' := hX'.nonempty
  have _ : IsMinimal G X' := hX'.isMinimal
  have _ : ContinuousSMul G X' := hX'.continuousSMul
  obtain ⟨φ, hφs, hφeq⟩ := hX.exists_surjective_equivariant X'
  obtain ⟨ψ, hψs, hψeq⟩ := hX'.exists_surjective_equivariant X
  have hcomp_bij : Bijective (ψ ∘ φ) :=
    hcoal.bijective_of_surjective (ψ.continuous.comp φ.continuous) (hψs.comp hφs)
      fun g x ↦ by dsimp only [Function.comp_apply]; rw [hφeq, hψeq]
  have hφ_bij : Bijective φ := ⟨hcomp_bij.1.of_comp, hφs⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφ_bij) φ.continuous, hφeq⟩

/-- **Uniqueness of Finite Universal Minimal Flows**: any universal minimal flow $X'$ of $G$
is $G$-equivariantly homeomorphic to a given finite universal minimal flow $X$. -/
theorem IsUniversalMinimalFlow.exists_equivariant_homeomorph_of_finite {G : Type u} {X : Type v}
    {X' : Type v'} [Monoid G] [TopologicalSpace G] [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [Finite X] [MulAction G X] [TopologicalSpace X'] [CompactSpace X'] [T2Space X']
    [MulAction G X'] (hX : IsUniversalMinimalFlow.{u, v, v'} G X)
    (hX' : IsUniversalMinimalFlow.{u, v', v} G X') :
    ∃ e : X ≃ₜ X', ∀ (g : G) (x : X), e (g • x) = g • e x :=
  hX.exists_equivariant_homeomorph_of_isCoalescent hX' (isCoalescent_of_finite G X)

end CoalescenceAndUniqueness

/-! ### Section 4: Extreme Amenability, Fixed Points, and Stabilizer Criteria -/

section ExtremeAmenability

private noncomputable def orbitComplexBCF {G Y : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] [CompactSpace Y] [MulAction G Y] [ContinuousSMul G Y] (y₀ : Y)
    (f : C(Y, ℂ)) : G →ᵇ ℂ :=
  (BoundedContinuousFunction.mkOfCompact f).compContinuous
    ⟨(· • y₀), continuous_id.smul continuous_const⟩

private lemma orbitComplexBCF_mem_complexUCB {G Y : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace Y] [CompactSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] (y₀ : Y) (f : C(Y, ℂ)) :
    orbitComplexBCF (G := G) y₀ f ∈ TauCeti.complexUCB G := by
  rw [TauCeti.mem_complexUCB_iff]
  intro ε hε
  obtain ⟨V, hV, hVspec⟩ := isCompact_univ.mem_uniformity_of_prod
    (f := fun u y ↦ f (u • y)) (s := Set.univ) (q := (1 : G))
    (f.continuous.comp continuous_smul).continuousOn (Set.mem_univ _)
    (Metric.dist_mem_uniformity hε)
  rw [nhdsWithin_univ] at hV
  have hspec := fun u hu (x : G) ↦ hVspec u hu (x • y₀) (Set.mem_univ _)
  filter_upwards [hV] with u hu x
  have hx := hspec u hu x
  rw [Set.mem_ofPred_eq, dist_eq_norm] at hx
  simpa only [orbitComplexBCF, BoundedContinuousFunction.compContinuous_apply,
    BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk, mul_smul, one_smul]
    using hx

private noncomputable def orbitComplexStarAlgHom {G Y : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace Y] [CompactSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] (y₀ : Y) : C(Y, ℂ) →⋆ₐ[ℂ] TauCeti.ComplexUCB G where
  toFun f := ⟨orbitComplexBCF y₀ f, orbitComplexBCF_mem_complexUCB y₀ f⟩
  map_one' := TauCeti.ComplexUCB.ext fun _ ↦ rfl
  map_mul' _ _ := TauCeti.ComplexUCB.ext fun _ ↦ rfl
  map_zero' := TauCeti.ComplexUCB.ext fun _ ↦ rfl
  map_add' _ _ := TauCeti.ComplexUCB.ext fun _ ↦ rfl
  commutes' c := TauCeti.ComplexUCB.ext fun _ ↦ by
    simp [orbitComplexBCF, Algebra.algebraMap_eq_smul_one]
  map_star' _ := TauCeti.ComplexUCB.ext fun _ ↦ rfl

private lemma continuous_orbitComplexStarAlgHom {G Y : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace Y] [CompactSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] (y₀ : Y) :
    Continuous (orbitComplexStarAlgHom (G := G) y₀) := by
  refine AddMonoidHomClass.continuous_of_bound (orbitComplexStarAlgHom (G := G) y₀) 1 fun f ↦ ?_
  rw [one_mul]
  change ‖(orbitComplexStarAlgHom (G := G) y₀ f : G →ᵇ ℂ)‖ ≤ ‖f‖
  exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 fun g ↦
    (BoundedContinuousFunction.mkOfCompact f).norm_coe_le_norm (g • y₀)

private noncomputable def pullbackCharacter {G Y : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace Y] [CompactSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] (y₀ : Y) (χ : WeakDual.characterSpace ℂ (TauCeti.ComplexUCB G)) :
    WeakDual.characterSpace ℂ C(Y, ℂ) :=
  let ψ := orbitComplexStarAlgHom (G := G) y₀
  let χCLM : StrongDual ℂ C(Y, ℂ) :=
    (WeakDual.CharacterSpace.toCLM χ).comp
      ⟨ψ.toAlgHom.toLinearMap, continuous_orbitComplexStarAlgHom y₀⟩
  ⟨StrongDual.toWeakDual χCLM, by
    rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]
    exact ⟨by change χ (ψ 1) = 1; rw [map_one, map_one],
      fun a b ↦ by change χ (ψ (a * b)) = χ (ψ a) * χ (ψ b); rw [map_mul, map_mul]⟩⟩

private lemma pullbackCharacter_apply {G Y : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace Y] [CompactSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] (y₀ : Y) (χ : WeakDual.characterSpace ℂ (TauCeti.ComplexUCB G))
    (f : C(Y, ℂ)) :
    pullbackCharacter y₀ χ f = χ (orbitComplexStarAlgHom (G := G) y₀ f) :=
  rfl

private lemma orbitComplexStarAlgHom_comp_smul {G Y : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace Y] [CompactSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] (y₀ : Y) (f : C(Y, ℂ)) (g : G) :
    orbitComplexStarAlgHom (G := G) y₀ (f.comp ⟨(g • ·), continuous_const_smul g⟩) =
      TauCeti.ComplexUCB.leftTranslation g⁻¹ (orbitComplexStarAlgHom (G := G) y₀ f) := by
  ext h
  change f (g • (h • y₀)) =
    ((TauCeti.ComplexUCB.leftTranslation g⁻¹ (orbitComplexStarAlgHom (G := G) y₀ f) :
      G →ᵇ ℂ) h)
  rw [TauCeti.ComplexUCB.leftTranslation_apply]
  change f (g • (h • y₀)) = f ((g⁻¹⁻¹ * h) • y₀)
  rw [inv_inv, mul_smul]

/-- **Extremely Amenable Fixed-Point Theorem**: every nonempty compact Hausdorff space equipped
with a jointly continuous action of an extremely amenable topological group `G` admits a global
fixed point. -/
theorem exists_fixedPoint_of_isExtremelyAmenable {G : Type u} {Y : Type v} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (hEA : TauCeti.IsExtremelyAmenable G)
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [Nonempty Y] [MulAction G Y]
    [ContinuousSMul G Y] :
    ∃ y : Y, ∀ g : G, g • y = y := by
  obtain ⟨χ, hχ⟩ := hEA.exists_character_leftTranslation_eq
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let y : Y := (WeakDual.CharacterSpace.homeoEval Y ℂ).symm (pullbackCharacter y₀ χ)
  refine ⟨y, fun g ↦ (WeakDual.CharacterSpace.homeoEval Y ℂ).injective ?_⟩
  ext f
  have hy_eval : (WeakDual.CharacterSpace.homeoEval Y ℂ) y = pullbackCharacter y₀ χ :=
    (WeakDual.CharacterSpace.homeoEval Y ℂ).apply_symm_apply _
  have hf1 : (WeakDual.CharacterSpace.homeoEval Y ℂ) (g • y) f = f (g • y) := rfl
  have hf2 : (WeakDual.CharacterSpace.homeoEval Y ℂ) y f = f y := rfl
  rw [hf1, hf2]
  have hcomp : f (g • y) = (f.comp ⟨(g • ·), continuous_const_smul g⟩) y := rfl
  rw [hcomp]
  change (WeakDual.CharacterSpace.homeoEval Y ℂ) y (f.comp ⟨(g • ·), continuous_const_smul g⟩) =
    (WeakDual.CharacterSpace.homeoEval Y ℂ) y f
  rw [hy_eval, pullbackCharacter_apply, pullbackCharacter_apply, orbitComplexStarAlgHom_comp_smul,
    hχ g⁻¹]

/-- Every minimal nonempty compact Hausdorff continuous flow of an extremely amenable topological
group has at most one point (`Subsingleton`). -/
theorem subsingleton_of_isMinimal_of_isExtremelyAmenable {G : Type u} {Y : Type v} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (hEA : TauCeti.IsExtremelyAmenable G)
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [Nonempty Y] [MulAction G Y]
    [ContinuousSMul G Y] [IsMinimal G Y] : Subsingleton Y := by
  obtain ⟨y₀, hy₀⟩ := exists_fixedPoint_of_isExtremelyAmenable (G := G) (Y := Y) hEA
  have horb : MulAction.orbit G y₀ = {y₀} := by
    ext y
    simp [MulAction.mem_orbit_iff, hy₀, eq_comm]
  have huniv : ({y₀} : Set Y) = Set.univ := by
    rw [← (isClosed_singleton : IsClosed ({y₀} : Set Y)).closure_eq, ← horb]
    exact (MulAction.dense_orbit G y₀).closure_eq
  refine ⟨fun a b ↦ ?_⟩
  have ha : a = y₀ := Set.mem_singleton_iff.mp (huniv.symm ▸ Set.mem_univ a)
  have hb : b = y₀ := Set.mem_singleton_iff.mp (huniv.symm ▸ Set.mem_univ b)
  exact ha.trans hb.symm

@[instance_reducible]
private noncomputable def samuelMulAction (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : MulAction G (WeakDual.characterSpace ℂ (TauCeti.ComplexUCB G)) where
  smul g χ :=
    ⟨StrongDual.toWeakDual
        ((WeakDual.CharacterSpace.toCLM χ).comp
          (TauCeti.ComplexUCB.leftTranslation g⁻¹).toLinearIsometry.toContinuousLinearMap), by
      rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]
      refine ⟨?_, fun a b ↦ ?_⟩
      · change χ (TauCeti.ComplexUCB.leftTranslation g⁻¹ 1) = 1
        rw [TauCeti.ComplexUCB.leftTranslation_apply_one, map_one]
      · change χ (TauCeti.ComplexUCB.leftTranslation g⁻¹ (a * b)) =
          χ (TauCeti.ComplexUCB.leftTranslation g⁻¹ a) *
            χ (TauCeti.ComplexUCB.leftTranslation g⁻¹ b)
        rw [TauCeti.ComplexUCB.leftTranslation_mul, map_mul]⟩
  one_smul χ := WeakDual.CharacterSpace.ext fun f ↦ by
    change χ (TauCeti.ComplexUCB.leftTranslation (1 : G)⁻¹ f) = χ f
    rw [inv_one, map_one]; rfl
  mul_smul g₁ g₂ χ := WeakDual.CharacterSpace.ext fun f ↦ by
    change χ (TauCeti.ComplexUCB.leftTranslation (g₁ * g₂)⁻¹ f) =
      χ (TauCeti.ComplexUCB.leftTranslation g₂⁻¹ (TauCeti.ComplexUCB.leftTranslation g₁⁻¹ f))
    rw [mul_inv_rev, map_mul]; rfl

private lemma characterToComplexMean_samuel_smul {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (g : G) (χ : WeakDual.characterSpace ℂ (TauCeti.ComplexUCB G)) :
    TauCeti.ComplexUCB.characterToComplexMean ((samuelMulAction G).smul g χ) =
      g • TauCeti.ComplexUCB.characterToComplexMean χ :=
  TauCeti.ComplexMean.ext fun _ ↦ rfl

private lemma samuel_continuousSMul (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    @ContinuousSMul G (WeakDual.characterSpace ℂ (TauCeti.ComplexUCB G))
      (samuelMulAction G).toSMul _ _ := by
  let _ : MulAction G (WeakDual.characterSpace ℂ (TauCeti.ComplexUCB G)) := samuelMulAction G
  refine ⟨?_⟩
  rw [TauCeti.ComplexUCB.isClosedEmbedding_characterToComplexMean.isEmbedding.continuous_iff]
  have hcomp :
      (TauCeti.ComplexUCB.characterToComplexMean ∘
          fun p : G × WeakDual.characterSpace ℂ (TauCeti.ComplexUCB G) ↦ p.1 • p.2) =
        fun p : G × WeakDual.characterSpace ℂ (TauCeti.ComplexUCB G) ↦
          p.1 • TauCeti.ComplexUCB.characterToComplexMean p.2 := by
    funext ⟨g, χ⟩
    exact characterToComplexMean_samuel_smul g χ
  rw [hcomp]
  exact continuous_fst.smul
    (TauCeti.ComplexUCB.continuous_characterToComplexMean.comp continuous_snd)

/-- **Fixed-Point Characterization of Extreme Amenability**: a topological group
$G : \mathrm{Type}\,u$ is extremely amenable if and only if every nonempty compact Hausdorff
continuous $G$-flow in `Type u` admits a global $G$-fixed point. -/
theorem isExtremelyAmenable_iff_forall_compact_exists_fixedPoint {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] :
    TauCeti.IsExtremelyAmenable G ↔
      ∀ {Y : Type u} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [Nonempty Y]
        [MulAction G Y] [ContinuousSMul G Y], ∃ y : Y, ∀ g : G, g • y = y := by
  refine ⟨fun hG {Y} _ _ _ _ _ _ ↦ exists_fixedPoint_of_isExtremelyAmenable hG, fun hfix ↦ ?_⟩
  let S := WeakDual.characterSpace ℂ (TauCeti.ComplexUCB G)
  have _ : CompactSpace S :=
    TauCeti.ComplexUCB.isClosedEmbedding_characterToComplexMean.compactSpace
  have _ : Nonempty S := ⟨TauCeti.ComplexUCB.diracCharacter 1⟩
  let _ : MulAction G S := samuelMulAction G
  have _ : ContinuousSMul G S := samuel_continuousSMul G
  obtain ⟨χ, hχ⟩ := hfix (Y := S)
  refine ⟨χ, fun g f ↦ ?_⟩
  have hχg := congrArg (fun ψ : S ↦ TauCeti.ComplexUCB.characterToComplexMean ψ f) (hχ g⁻¹)
  change TauCeti.ComplexUCB.characterToComplexMean ((samuelMulAction G).smul g⁻¹ χ) f =
    TauCeti.ComplexUCB.characterToComplexMean χ f at hχg
  rw [characterToComplexMean_samuel_smul] at hχg
  simpa only [TauCeti.ComplexMean.smul_apply, inv_inv,
    TauCeti.ComplexUCB.characterToComplexMean_apply] using hχg

/-- Trivial $G$-action on `PUnit.{v + 1}`. -/
@[instance_reducible]
def trivialPUnitMulAction (G : Type u) [Monoid G] : MulAction G PUnit.{v + 1} where
  smul _ _ := PUnit.unit
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Pointwise reduction of `MulAction.trivialPUnitMulAction`. -/
@[simp, grind =]
theorem trivialPUnitMulAction_smul (G : Type u) [Monoid G] (g : G) (x : PUnit.{v + 1}) :
    @HSMul.hSMul G PUnit.{v + 1} PUnit.{v + 1}
        (@instHSMul G PUnit.{v + 1} (trivialPUnitMulAction.{u, v} G).toSMul) g x =
      PUnit.unit :=
  rfl

/-- Any nonempty compact Hausdorff subsingleton space is a universal minimal flow of an extremely
amenable topological group. -/
theorem isUniversalMinimalFlow_of_subsingleton_of_isExtremelyAmenable {G : Type u} {X : Type v}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (hEA : TauCeti.IsExtremelyAmenable G)
    [TopologicalSpace X] [Nonempty X] [Subsingleton X] [MulAction G X] :
    IsUniversalMinimalFlow.{u, v, w} G X := by
  have _ : ContinuousSMul G X :=
    ⟨continuous_def.mpr fun s _ ↦ by
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨x₀, hx₀⟩
      · rw [Set.preimage_empty]
        exact isOpen_empty
      · have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x₀ ▸ hx₀
        rw [hs, Set.preimage_univ]; exact isOpen_univ⟩
  have _ : IsMinimal G X := ⟨fun x ↦ dense_iff_closure_eq.mpr
    (Set.eq_univ_of_forall fun y ↦ subset_closure
      ⟨(1 : G), Subsingleton.elim ((1 : G) • x) y⟩)⟩
  refine IsUniversalMinimalFlow.of_forall_exists_equivariant fun {Y} _ _ _ _ _ _ _ ↦ ?_
  obtain ⟨y₀, hy₀⟩ := exists_fixedPoint_of_isExtremelyAmenable (G := G) (Y := Y) hEA
  refine ⟨⟨fun _ ↦ y₀, continuous_const⟩, fun g x ↦ ?_⟩
  change y₀ = g • y₀
  exact (hy₀ g).symm

/-- **Veech–Ellis Characterization of Extreme Amenability**: a topological group `G` is extremely
amenable if and only if the one-point flow `PUnit.{v + 1}` (with the trivial action) is a
universal minimal flow of `G`. -/
theorem isExtremelyAmenable_iff_isUniversalMinimalFlow_punit (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] :
    TauCeti.IsExtremelyAmenable G ↔
      @IsUniversalMinimalFlow.{u, v, u} G PUnit.{v + 1} _ _ _ _ _
        (trivialPUnitMulAction.{u, v} G) := by
  let _ : MulAction G PUnit.{v + 1} := trivialPUnitMulAction.{u, v} G
  refine ⟨fun hEA ↦ isUniversalMinimalFlow_of_subsingleton_of_isExtremelyAmenable hEA, fun hU ↦ ?_⟩
  rw [isExtremelyAmenable_iff_forall_compact_exists_fixedPoint]
  intro Y _ _ _ _ _ _
  obtain ⟨K, hK⟩ := exists_isMinimalSet_univ G Y
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isClosed.isCompact
  have _ : Nonempty K := hK.nonempty.to_subtype
  let actK : MulAction G K :=
    { smul := fun g y ↦ ⟨g • y.1, hK.smul_mem g y.2⟩
      one_smul := fun y ↦ Subtype.ext (one_smul G y.1)
      mul_smul := fun g₁ g₂ y ↦ Subtype.ext (mul_smul g₁ g₂ y.1) }
  have csmulK : ContinuousSMul G K :=
    ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  have minK : IsMinimal G K := by
    refine ⟨fun y ↦ dense_iff_inter_open.mpr fun U hUo ⟨z, hzU⟩ ↦ ?_⟩
    obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hUo
    have hVcl : z.1 ∈ V ∩ closure (MulAction.orbit G y.1) := by
      rw [hK.closure_orbit_eq y.2]
      exact ⟨hzU, z.2⟩
    obtain ⟨_, hwV, g, rfl⟩ := mem_closure_iff.mp hVcl.2 V hVo hVcl.1
    exact ⟨g • y, hwV, MulAction.mem_orbit y g⟩
  obtain ⟨φ, _, hφeq⟩ := hU.2.2.2 minK
  refine ⟨(φ PUnit.unit).1, fun g ↦ ?_⟩
  have hg := congrArg Subtype.val (hφeq g PUnit.unit)
  change (φ PUnit.unit).1 = g • (φ PUnit.unit).1 at hg
  exact hg.symm

/-- Every universal minimal flow of an extremely amenable topological group is a subsingleton. -/
theorem subsingleton_of_isUniversalMinimalFlow_of_isExtremelyAmenable {G : Type u} {X : Type v}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (hEA : TauCeti.IsExtremelyAmenable G)
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X]
    (hX : IsUniversalMinimalFlow.{u, v, w} G X) : Subsingleton X :=
  have _ : Nonempty X := hX.nonempty
  have _ : IsMinimal G X := hX.isMinimal
  have _ : ContinuousSMul G X := hX.continuousSMul
  subsingleton_of_isMinimal_of_isExtremelyAmenable (G := G) (Y := X) hEA

/-- **Samuel Target-Universe Reduction for Topological Groups**: if a compact Hausdorff $G$-flow
$X$ is universal for minimal flows in the group's own universe `Type u`, then $X$ is universal for
minimal flows in every universe `Type w`. -/
theorem IsUniversalMinimalFlow.of_target_same_univ {G : Type u} {X : Type v} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MulAction G X] (hX : IsUniversalMinimalFlow.{u, v, u} G X) :
    IsUniversalMinimalFlow.{u, v, w} G X := by
  have _ : Nonempty X := hX.nonempty
  have _ : IsMinimal G X := hX.isMinimal
  have _ : ContinuousSMul G X := hX.continuousSMul
  refine IsUniversalMinimalFlow.of_forall_exists_equivariant fun {Y} _ _ _ _ _ _ hYmin ↦ ?_
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let S := WeakDual.characterSpace ℂ (TauCeti.ComplexUCB G)
  have _ : CompactSpace S :=
    TauCeti.ComplexUCB.isClosedEmbedding_characterToComplexMean.compactSpace
  have _ : Nonempty S := ⟨TauCeti.ComplexUCB.diracCharacter 1⟩
  let _ : MulAction G S := samuelMulAction G
  have _ : ContinuousSMul G S := samuel_continuousSMul G
  let πFun : S → Y :=
    fun χ ↦ (WeakDual.CharacterSpace.homeoEval Y ℂ).symm (pullbackCharacter y₀ χ)
  have hπ_cont : Continuous πFun := by
    refine (WeakDual.CharacterSpace.homeoEval Y ℂ).symm.continuous.comp ?_
    refine Continuous.subtype_mk (WeakDual.continuous_of_continuous_eval fun f ↦ ?_) _
    exact (WeakDual.eval_continuous (orbitComplexStarAlgHom (G := G) y₀ f)).comp
      continuous_subtype_val
  have hπ_eq : ∀ (g : G) (χ : S), πFun (g • χ) = g • πFun χ := by
    intro g χ
    apply (WeakDual.CharacterSpace.homeoEval Y ℂ).injective
    ext f
    have h1 : (WeakDual.CharacterSpace.homeoEval Y ℂ) (πFun (g • χ)) f =
        pullbackCharacter y₀ (g • χ) f := by
      simp only [πFun, Homeomorph.apply_symm_apply]
    have h2 : (WeakDual.CharacterSpace.homeoEval Y ℂ) (g • πFun χ) f = f (g • πFun χ) := rfl
    rw [h1, h2, pullbackCharacter_apply]
    change TauCeti.ComplexUCB.characterToComplexMean ((samuelMulAction G).smul g χ)
      (orbitComplexStarAlgHom y₀ f) = _
    rw [characterToComplexMean_samuel_smul, TauCeti.ComplexMean.smul_apply,
      TauCeti.ComplexUCB.characterToComplexMean_apply, ← orbitComplexStarAlgHom_comp_smul]
    have h3 : (WeakDual.CharacterSpace.homeoEval Y ℂ) (πFun χ)
        (f.comp ⟨(g • ·), continuous_const_smul g⟩) =
        pullbackCharacter y₀ χ (f.comp ⟨(g • ·), continuous_const_smul g⟩) := by
      simp only [πFun, Homeomorph.apply_symm_apply]
    exact h3.symm
  have hπ_surj : Surjective πFun := surjective_of_isMinimal hπ_cont hπ_eq
  let R : Setoid S := Setoid.ker πFun
  let Q : Type u := Quotient R
  let eFun : Q → Y := Quotient.lift πFun fun _ _ h ↦ h
  have he_cont : Continuous eFun := hπ_cont.quotient_lift _
  have he_bij : Bijective eFun := ⟨fun a b h ↦ Quotient.inductionOn₂ a b
    (fun x y hxy ↦ Quotient.sound hxy) h, fun y ↦ let ⟨χ, hχ⟩ := hπ_surj y; ⟨Quotient.mk R χ, hχ⟩⟩
  have _ : CompactSpace Q := Quotient.compactSpace
  let eHomeo : Q ≃ₜ Y :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective eFun he_bij) he_cont
  have _ : T2Space Q := eHomeo.isEmbedding.t2Space
  have _ : Nonempty Q := ⟨eHomeo.symm y₀⟩
  let actQ : MulAction G Q :=
    { smul := fun g q ↦ eHomeo.symm (g • eHomeo q)
      one_smul := fun q ↦ by
        change eHomeo.symm ((1 : G) • eHomeo q) = q
        rw [one_smul, eHomeo.symm_apply_apply]
      mul_smul := fun g₁ g₂ q ↦ by
        change eHomeo.symm ((g₁ * g₂) • eHomeo q) =
          eHomeo.symm (g₁ • eHomeo (eHomeo.symm (g₂ • eHomeo q)))
        rw [mul_smul, eHomeo.apply_symm_apply] }
  let _ : MulAction G Q := actQ
  have csmulQ : ContinuousSMul G Q :=
    ⟨eHomeo.symm.continuous.comp (continuous_fst.smul (eHomeo.continuous.comp continuous_snd))⟩
  have minQ : IsMinimal G Q :=
    IsMinimal.of_surjective_equivariant (M := G) (N := G) (φ := id)
      eHomeo.symm.continuous eHomeo.symm.surjective fun g y ↦
        congrArg eHomeo.symm (congrArg (g • ·) (eHomeo.apply_symm_apply y).symm)
  obtain ⟨φ, _, hφeq⟩ := hX.2.2.2 minQ
  refine ⟨(⟨eHomeo, eHomeo.continuous⟩ : C(Q, Y)).comp φ, fun g x ↦ ?_⟩
  change eHomeo (φ (g • x)) = g • eHomeo (φ x)
  rw [hφeq]
  exact eHomeo.apply_symm_apply (g • eHomeo (φ x))

/-- For any subgroup $H \le G$ acting continuously on compact Hausdorff $G$-flows, $H$ fixes a
point in every nonempty compact Hausdorff continuous $G$-flow if and only if $H$ fixes a point in
every nonempty minimal compact Hausdorff continuous $G$-flow. -/
theorem forall_compact_exists_fixedPoint_iff_forall_isMinimal {G : Type u} [Group G]
    [TopologicalSpace G] (H : Subgroup G) :
    (∀ {Y : Type w} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [Nonempty Y]
      [MulAction G Y] [ContinuousSMul G Y], ∃ y₀ : Y, ∀ h ∈ H, h • y₀ = y₀) ↔
      (∀ {Y : Type w} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [Nonempty Y]
        [MulAction G Y] [ContinuousSMul G Y], IsMinimal G Y →
          ∃ y₀ : Y, ∀ h ∈ H, h • y₀ = y₀) := by
  refine ⟨fun h {Y} _ _ _ _ _ _ _ ↦ h, fun hmin {Y} _ _ _ _ _ _ ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_isMinimalSet_univ G Y
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isClosed.isCompact
  have _ : Nonempty K := hK.nonempty.to_subtype
  let actK : MulAction G K :=
    { smul := fun g y ↦ ⟨g • y.1, hK.smul_mem g y.2⟩
      one_smul := fun y ↦ Subtype.ext (one_smul G y.1)
      mul_smul := fun g₁ g₂ y ↦ Subtype.ext (mul_smul g₁ g₂ y.1) }
  have csmulK : ContinuousSMul G K :=
    ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  have minK : IsMinimal G K := by
    refine ⟨fun y ↦ dense_iff_inter_open.mpr fun U hUo ⟨z, hzU⟩ ↦ ?_⟩
    obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hUo
    have hVcl : z.1 ∈ V ∩ closure (MulAction.orbit G y.1) := by
      rw [hK.closure_orbit_eq y.2]
      exact ⟨hzU, z.2⟩
    obtain ⟨_, hwV, g, rfl⟩ := mem_closure_iff.mp hVcl.2 V hVo hVcl.1
    exact ⟨g • y, hwV, MulAction.mem_orbit y g⟩
  obtain ⟨y₀, hy₀⟩ := hmin (Y := K) minK
  exact ⟨y₀.1, fun h hh ↦ congrArg Subtype.val (hy₀ h hh)⟩

/-- Every subsingleton topological group is extremely amenable. -/
theorem isExtremelyAmenable_of_subsingleton {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [Subsingleton H] : TauCeti.IsExtremelyAmenable H :=
  TauCeti.IsExtremelyAmenable.of_eq_top (Subsingleton.elim _ _)

/-- **Quotient-Orbit Extremely Amenable Stabilizer Theorem**: if $G$ is a topological group acting
continuously on a compact Hausdorff space $X$, and $x_0 \in X$ has a quotient orbit map
$g \mapsto g \cdot x_0$ with an extremely amenable stabilizer `MulAction.stabilizer G x₀`, then
$X$ is a universal minimal flow of $G$. -/
theorem isUniversalMinimalFlow_of_isQuotientMap_of_isExtremelyAmenable_stabilizer
    {G : Type u} {X : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
    (x₀ : X) (hquot : Topology.IsQuotientMap (fun g : G ↦ g • x₀))
    [TauCeti.IsExtremelyAmenable (stabilizer G x₀)] :
    IsUniversalMinimalFlow.{u, v, w} G X := by
  refine isUniversalMinimalFlow_of_isQuotientMap_orbit_of_stabilizer_fixedPoint x₀ hquot
    fun {Y} _ _ _ _ _ _ _ ↦ ?_
  have csmulH : ContinuousSMul (stabilizer G x₀) Y :=
    ⟨continuous_fst.subtype_val.smul continuous_snd⟩
  obtain ⟨y₀, hy₀⟩ :=
    exists_fixedPoint_of_isExtremelyAmenable (G := stabilizer G x₀) (Y := Y) inferInstance
  exact ⟨y₀, fun h hh ↦ hy₀ ⟨h, hh⟩⟩

/-- **Discrete-Transitive Extremely Amenable Stabilizer Theorem**: if a topological group $G$ acts
continuously and transitively on a compact discrete space $X$ with a point $x_0 \in X$ whose
stabilizer `MulAction.stabilizer G x₀` is extremely amenable, then $X$ is a universal minimal flow
of $G$. -/
theorem isUniversalMinimalFlow_of_isPretransitive_of_isExtremelyAmenable_stabilizer
    {G : Type u} {X : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [DiscreteTopology X] [CompactSpace X] [MulAction G X]
    [ContinuousSMul G X] [IsPretransitive G X] (x₀ : X)
    [TauCeti.IsExtremelyAmenable (stabilizer G x₀)] :
    IsUniversalMinimalFlow.{u, v, w} G X :=
  isUniversalMinimalFlow_of_isQuotientMap_of_isExtremelyAmenable_stabilizer x₀
    (isQuotientMap_of_continuous_surjective_discrete (continuous_id.smul continuous_const)
      (surjective_smul G x₀))

end ExtremeAmenability

/-! ### Section 5: Concrete and `[Nontrivial]` Separation and Uniqueness Witnesses -/

section ConcreteWitnesses

/-- Left translation action of `Multiplicative (ZMod k)` on `ZMod k`. -/
@[instance_reducible]
def zmodShiftMulAction (k : ℕ) : MulAction (Multiplicative (ZMod k)) (ZMod k) where
  smul g x := Multiplicative.toAdd g + x
  one_smul x := zero_add x
  mul_smul _ _ x := add_assoc _ _ x

/-- Pointwise reduction of `MulAction.zmodShiftMulAction`. -/
@[simp, grind =]
theorem zmodShiftMulAction_smul (k : ℕ) (g : Multiplicative (ZMod k)) (x : ZMod k) :
    @HSMul.hSMul (Multiplicative (ZMod k)) (ZMod k) (ZMod k)
      (@instHSMul (Multiplicative (ZMod k)) (ZMod k) (zmodShiftMulAction k).toSMul) g x =
      Multiplicative.toAdd g + x :=
  rfl

/-- Positive `[Nontrivial]` witness: on the nontrivial indiscrete topological group
`Multiplicative ℤ` (which is extremely amenable), `PUnit` with the trivial action is a universal
minimal flow. -/
theorem exists_nontrivial_group_isUniversalMinimalFlow_punit :
    ∃ (G : Type) (_ : Nontrivial G) (_ : Group G) (_ : TopologicalSpace G)
      (_ : IsTopologicalGroup G) (act : MulAction G PUnit),
        @IsUniversalMinimalFlow.{0, 0, w} G PUnit _ _ _ _ _ act := by
  let _ : TopologicalSpace (Multiplicative ℤ) := ⊤
  have htop : IsTopologicalGroup (Multiplicative ℤ) :=
    { toContinuousMul := ⟨continuous_top⟩, toContinuousInv := ⟨continuous_top⟩ }
  let _ : MulAction (Multiplicative ℤ) PUnit := trivialPUnitMulAction (Multiplicative ℤ)
  exact ⟨Multiplicative ℤ, inferInstance, inferInstance, ⊤, htop, trivialPUnitMulAction _,
    isUniversalMinimalFlow_of_subsingleton_of_isExtremelyAmenable
      TauCeti.isExtremelyAmenable_multiplicative_int_top.2⟩

/-- Positive nontrivial finite witness: discrete `Multiplicative (ZMod 2)` acting on itself by
left multiplication is a universal minimal flow on a nontrivial finite phase space. -/
theorem isUniversalMinimalFlow_multiplicative_zmod_two :
    let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
    have _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
    Nontrivial (Multiplicative (ZMod 2)) ∧ Finite (Multiplicative (ZMod 2)) ∧
      IsUniversalMinimalFlow.{0, 0, w} (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) := by
  intro _ _
  exact ⟨inferInstance, inferInstance,
    isUniversalMinimalFlow_self_of_compactSpace (Multiplicative (ZMod 2))⟩

/-- Negative witness: `PUnit` with the trivial action is not a universal minimal flow of discrete
`Multiplicative (ZMod 2)` because `Multiplicative (ZMod 2)` is a $2$-element minimal flow. -/
theorem not_isUniversalMinimalFlow_punit_multiplicative_zmod_two :
    let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
    have _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
    ¬ @IsUniversalMinimalFlow.{0, 0, 0} (Multiplicative (ZMod 2)) PUnit.{1} _ _ _ _ _
      (trivialPUnitMulAction (Multiplicative (ZMod 2))) := by
  intro _ _ hU
  let _ : MulAction (Multiplicative (ZMod 2)) PUnit.{1} :=
    trivialPUnitMulAction (Multiplicative (ZMod 2))
  obtain ⟨φ, hφs, -⟩ :=
    @IsUniversalMinimalFlow.exists_surjective_equivariant _ _ _ _ _ _ _
      (trivialPUnitMulAction (Multiplicative (ZMod 2))) hU
      (Multiplicative (ZMod 2)) _ _ _ _ _ _ inferInstance
  obtain ⟨u, hu⟩ := hφs (1 : Multiplicative (ZMod 2))
  obtain ⟨v, hv⟩ := hφs (Multiplicative.ofAdd (1 : ZMod 2))
  rw [Subsingleton.elim u v] at hu
  have h10 : (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd (1 : ZMod 2) := hu.symm.trans hv
  have h01 : (0 : ZMod 2) = 1 := congrArg Multiplicative.toAdd h10
  revert h01
  decide

/-- Strict separation on a nontrivial finite minimal flow: discrete `Multiplicative (ZMod 4)`
acting on discrete `Multiplicative (ZMod 2)` via reduction mod $2$ is transitive (hence minimal)
and continuous on a nontrivial compact Hausdorff space, yet fails to be a universal minimal flow.
-/
theorem exists_nontrivial_isMinimal_not_isUniversalMinimalFlow :
    ∃ (G X : Type) (_ : Nontrivial X) (_ : Group G) (_ : TopologicalSpace G)
      (_ : IsTopologicalGroup G) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : MulAction G X) (_ : ContinuousSMul G X),
        IsMinimal G X ∧ ¬ IsUniversalMinimalFlow.{0, 0, 0} G X := by
  let _ : TopologicalSpace (Multiplicative (ZMod 4)) := ⊥
  have _ : DiscreteTopology (Multiplicative (ZMod 4)) := ⟨rfl⟩
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  have _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  let π : ZMod 4 →+ ZMod 2 := (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom
  let act : MulAction (Multiplicative (ZMod 4)) (Multiplicative (ZMod 2)) :=
    { smul := fun g x ↦ Multiplicative.ofAdd (π (Multiplicative.toAdd g) + Multiplicative.toAdd x)
      one_smul := fun x ↦ by
        change Multiplicative.ofAdd (π 0 + Multiplicative.toAdd x) = x
        rw [map_zero, zero_add]
        rfl
      mul_smul := fun g₁ g₂ x ↦ by
        change Multiplicative.ofAdd
          (π (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂) + Multiplicative.toAdd x) =
          Multiplicative.ofAdd (π (Multiplicative.toAdd g₁) +
            (π (Multiplicative.toAdd g₂) + Multiplicative.toAdd x))
        rw [π.map_add, add_assoc] }
  let _ : MulAction (Multiplicative (ZMod 4)) (Multiplicative (ZMod 2)) := act
  have csmul : ContinuousSMul (Multiplicative (ZMod 4)) (Multiplicative (ZMod 2)) :=
    ⟨continuous_of_discreteTopology⟩
  have htrans : IsPretransitive (Multiplicative (ZMod 4)) (Multiplicative (ZMod 2)) := by
    refine ⟨fun x y ↦ ⟨Multiplicative.ofAdd
      ((Multiplicative.toAdd y - Multiplicative.toAdd x).val : ZMod 4), ?_⟩⟩
    change Multiplicative.ofAdd (π ((Multiplicative.toAdd y - Multiplicative.toAdd x).val :
      ZMod 4) + Multiplicative.toAdd x) = y
    have hcast : π ((Multiplicative.toAdd y - Multiplicative.toAdd x).val : ZMod 4) =
        Multiplicative.toAdd y - Multiplicative.toAdd x := by
      simp [π]
    rw [hcast, sub_add_cancel]
    rfl
  have hmin : IsMinimal (Multiplicative (ZMod 4)) (Multiplicative (ZMod 2)) := inferInstance
  refine ⟨Multiplicative (ZMod 4), Multiplicative (ZMod 2), inferInstance, inferInstance, ⊥,
    inferInstance, ⊥, inferInstance, inferInstance, act, csmul, hmin, fun hU ↦ ?_⟩
  obtain ⟨φ, hφs, -⟩ := hU.exists_surjective_equivariant (Multiplicative (ZMod 4))
  have hle := Fintype.card_le_of_surjective φ hφs
  simp [Fintype.card_multiplicative, ZMod.card] at hle

/-- Negative witness showing minimality cannot be omitted: the trivial action of `PUnit` on
discrete `Multiplicative (ZMod 2)` is continuous on a nontrivial compact Hausdorff space, yet
fails both minimality and universal minimality. -/
theorem not_isUniversalMinimalFlow_trivial_zmod_two :
    let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
    have _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
    let act : MulAction PUnit (Multiplicative (ZMod 2)) :=
      { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
    Nontrivial (Multiplicative (ZMod 2)) ∧
      ¬ @IsMinimal PUnit (Multiplicative (ZMod 2)) _ _ act ∧
      ¬ @IsUniversalMinimalFlow.{0, 0, 0} PUnit (Multiplicative (ZMod 2)) _ _ _ _ _ act := by
  intro _ _ act
  let _ : MulAction PUnit (Multiplicative (ZMod 2)) := act
  refine ⟨inferInstance, fun hmin ↦ ?_, fun hU ↦ ?_⟩
  · have hd := MulAction.dense_orbit PUnit (1 : Multiplicative (ZMod 2))
    have hmem : Multiplicative.ofAdd (1 : ZMod 2) ∈
        closure (MulAction.orbit PUnit (1 : Multiplicative (ZMod 2))) :=
      hd.closure_eq.symm ▸ Set.mem_univ _
    have horb : MulAction.orbit PUnit (1 : Multiplicative (ZMod 2)) = {1} := by
      ext y; simp [MulAction.mem_orbit_iff, eq_comm]
    rw [horb, isClosed_singleton.closure_eq, Set.mem_singleton_iff] at hmem
    have h01 : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd hmem
    revert h01; decide
  · have _ : IsMinimal PUnit (Multiplicative (ZMod 2)) := hU.isMinimal
    have hd := MulAction.dense_orbit PUnit (1 : Multiplicative (ZMod 2))
    have hmem : Multiplicative.ofAdd (1 : ZMod 2) ∈
        closure (MulAction.orbit PUnit (1 : Multiplicative (ZMod 2))) :=
      hd.closure_eq.symm ▸ Set.mem_univ _
    have horb : MulAction.orbit PUnit (1 : Multiplicative (ZMod 2)) = {1} := by
      ext y; simp [MulAction.mem_orbit_iff, eq_comm]
    rw [horb, isClosed_singleton.closure_eq, Set.mem_singleton_iff] at hmem
    have h01 : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd hmem
    revert h01; decide

/-- Concrete uniqueness witness on a nontrivial finite universal minimal flow: for discrete
$G = \mathrm{Multiplicative}\,(\mathrm{ZMod}\,2)$, both left multiplication on $G$ and additive
translation on $\mathrm{ZMod}\,2$ are universal minimal flows, and coalescence yields a
$G$-equivariant homeomorphism between them. -/
theorem exists_nontrivial_isUniversalMinimalFlow_and_uniqueness :
    let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
    have _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
    let _ : TopologicalSpace (ZMod 2) := ⊥
    have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
    let _ : MulAction (Multiplicative (ZMod 2)) (ZMod 2) := zmodShiftMulAction 2
    IsUniversalMinimalFlow.{0, 0, w} (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) ∧
      IsUniversalMinimalFlow.{0, 0, w} (Multiplicative (ZMod 2)) (ZMod 2) ∧
      ∃ e : Multiplicative (ZMod 2) ≃ₜ ZMod 2,
        ∀ (g : Multiplicative (ZMod 2)) (x : Multiplicative (ZMod 2)), e (g • x) = g • e x := by
  intro _ _ _ _ _
  have _ : ContinuousSMul (Multiplicative (ZMod 2)) (ZMod 2) := ⟨continuous_of_discreteTopology⟩
  have htrans : IsPretransitive (Multiplicative (ZMod 2)) (ZMod 2) :=
    ⟨fun x y ↦ ⟨Multiplicative.ofAdd (y - x), by
      change (y - x) + x = y; exact sub_add_cancel y x⟩⟩
  have hsub : Subsingleton (stabilizer (Multiplicative (ZMod 2)) (0 : ZMod 2)) := by
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ?_⟩
    have ha0 : Multiplicative.toAdd a + 0 = 0 := ha
    have hb0 : Multiplicative.toAdd b + 0 = 0 := hb
    rw [add_zero] at ha0 hb0
    exact Multiplicative.toAdd.injective (ha0.trans hb0.symm)
  have _ : TauCeti.IsExtremelyAmenable (stabilizer (Multiplicative (ZMod 2)) (0 : ZMod 2)) :=
    isExtremelyAmenable_of_subsingleton
  have h1 : IsUniversalMinimalFlow.{0, 0, w} (Multiplicative (ZMod 2))
      (Multiplicative (ZMod 2)) :=
    isUniversalMinimalFlow_self_of_compactSpace (Multiplicative (ZMod 2))
  have h2 : IsUniversalMinimalFlow.{0, 0, w} (Multiplicative (ZMod 2)) (ZMod 2) :=
    isUniversalMinimalFlow_of_isPretransitive_of_isExtremelyAmenable_stabilizer (0 : ZMod 2)
  have h10 : IsUniversalMinimalFlow.{0, 0, 0} (Multiplicative (ZMod 2))
      (Multiplicative (ZMod 2)) :=
    isUniversalMinimalFlow_self_of_compactSpace (Multiplicative (ZMod 2))
  have h20 : IsUniversalMinimalFlow.{0, 0, 0} (Multiplicative (ZMod 2)) (ZMod 2) :=
    isUniversalMinimalFlow_of_isPretransitive_of_isExtremelyAmenable_stabilizer (0 : ZMod 2)
  exact ⟨h1, h2, IsUniversalMinimalFlow.exists_equivariant_homeomorph_of_finite h10 h20⟩

end ConcreteWitnesses

end MulAction

end
