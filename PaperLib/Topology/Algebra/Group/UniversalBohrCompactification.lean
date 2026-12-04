module

public import PaperLib.Topology.Algebra.Group.BohrTopology
public import PaperLib.Topology.Algebra.Group.CompactDiscreteDuality
public import PaperLib.Topology.ContinuousMap.PointwiseConvergence

/-!
# Bohr Compactifications and Discrete-Dual Pontryagin Evaluation

For an arbitrary group $G$ equipped with a topology — without assuming commutativity, local
compactness, or any separation axiom — the **Bohr compactification** $bG$
(`PaperLib.UniversalBohrCompactification G`) is the universal compact Hausdorff topological group
receiving a continuous homomorphism
`PaperLib.toUniversalBohrCompactification G : G →ₜ* PaperLib.UniversalBohrCompactification G`.

All results are proved under standard Lean axioms.

## Main declarations

Inside `namespace PaperLib`:

* `TopologicalGroup.DiscreteGroup` (`TopologicalAddGroup.DiscreteAddGroup`), `toDiscrete`,
  `ofDiscrete`, `toHom` (`toAddHom`), `TopologicalAddGroup.multiplicativeDiscreteAddGroupEquiv`:
  discrete topological group wrappers.
* `PontryaginDual.continuous_iff_forall_eval`, `PontryaginDual.evalDiscreteDual`,
  `PontryaginDual.addBidualEquivOfDiscrete`, `PontryaginDual.addBidualEquivOfCompact`:
  pointwise continuity into discrete duals, continuous evaluation into the bidual of the
  discretized dual, and additive compact–discrete Pontryagin duality transported from
  `PaperLib.Topology.Algebra.Group.CompactDiscreteDuality`.
* `UniversalBohrCompactification` (`AddUniversalBohrCompactification`),
  `toUniversalBohrCompactification` (`toAddUniversalBohrCompactification`),
  `denseRange_toUniversalBohrCompactification` (`denseRange_toAddUniversalBohrCompactification`),
  `multiplicativeAddUniversalBohrCompactificationEquiv`, `UniversalBohrCompactification.lift`,
  `UniversalBohrCompactification.liftEquiv`, `UniversalBohrCompactification.liftMulEquiv`,
  `UniversalBohrCompactification.map`, `UniversalBohrCompactification.congr`,
  `UniversalBohrCompactification.equivOfCompact`: same-universe construction, universal property,
  functoriality, and idempotence (with `@[to_additive]` counterparts).
* `UniversalBohrCompactification.fromStoneCech`,
  `UniversalBohrCompactification.isQuotientMap_fromStoneCech`,
  `UniversalBohrCompactification.fromUltrafilter`,
  `UniversalBohrCompactification.isQuotientMap_fromUltrafilter`,
  `UniversalBohrCompactification.dense_orbit_one`, `UniversalBohrCompactification.stoneCechLeftMul`,
  `UniversalBohrCompactification.fromStoneCech_stoneCechLeftMul`,
  `UniversalBohrCompactification.fromUltrafilter_map_mul` (with `@[to_additive]` counterparts).
* `UniversalBohrCompactification.pontryaginDualEquiv`,
  `UniversalBohrCompactification.equivPontryaginDualDiscrete`,
  `AddUniversalBohrCompactification.pontryaginDualEquiv`,
  `AddUniversalBohrCompactification.equivPontryaginDualDiscrete`,
  `AddUniversalBohrCompactification.addEquivPontryaginDualDiscrete`,
  `AddUniversalBohrCompactification.equivAddRaikovCompletionBohr`: abelian Pontryagin bidual
  characterization and bridge to `BohrTopology`.
* Concrete witnesses on `Circle`, `ℤ`, `ℝ`, and
  `TopologicalGroup.DiscreteGroup (Equiv.Perm (Fin 3))`.
-/

public section

noncomputable section

universe u v w

open Filter Function Set Topology

namespace PaperLib

/-! ### Discrete Group and Additive Group Wrappers -/

/-- Type wrapper equipping an additive group `A` with the discrete topology `⊥`. -/
@[ext]
structure TopologicalAddGroup.DiscreteAddGroup (A : Type u) where
  /-- The underlying element of `A`. -/
  toVal : A

/-- Type wrapper equipping a group `G` with the discrete topology `⊥`. -/
@[to_additive TopologicalAddGroup.DiscreteAddGroup, ext]
structure TopologicalGroup.DiscreteGroup (G : Type u) where
  /-- The underlying element of `G`. -/
  toVal : G

attribute [to_additive existing] TopologicalGroup.DiscreteGroup.ext
  TopologicalGroup.DiscreteGroup.ext_iff

namespace TopologicalGroup.DiscreteGroup

/-- Underlying bijection `DiscreteGroup G ≃ G`. -/
@[expose, to_additive /-- Underlying bijection `DiscreteAddGroup G ≃ G`. -/]
def equiv (G : Type*) : DiscreteGroup G ≃ G where
  toFun := toVal; invFun := mk; left_inv _ := rfl; right_inv _ := rfl

@[to_additive (attr := simp, grind =)]
theorem equiv_apply {G : Type*} (x : DiscreteGroup G) : equiv G x = x.toVal := rfl

@[to_additive (attr := simp, grind =)]
theorem equiv_symm_apply {G : Type*} (g : G) : (equiv G).symm g = mk g := rfl

@[to_additive]
instance instTopologicalSpace {G : Type*} : TopologicalSpace (DiscreteGroup G) := ⊥

@[to_additive]
instance instDiscreteTopology {G : Type*} : DiscreteTopology (DiscreteGroup G) := ⟨rfl⟩

@[to_additive]
instance instNontrivial {G : Type*} [Nontrivial G] : Nontrivial (DiscreteGroup G) :=
  (equiv G).symm.injective.nontrivial

@[to_additive]
instance instSubsingleton {G : Type*} [Subsingleton G] : Subsingleton (DiscreteGroup G) :=
  (equiv G).subsingleton

@[to_additive]
instance instFinite {G : Type*} [Finite G] : Finite (DiscreteGroup G) :=
  Finite.of_equiv G (equiv G).symm

@[to_additive]
instance instInfinite {G : Type*} [Infinite G] : Infinite (DiscreteGroup G) :=
  Infinite.of_surjective (equiv G) (equiv G).surjective

@[to_additive]
instance instOne {M : Type*} [One M] : One (DiscreteGroup M) := ⟨⟨1⟩⟩

@[to_additive]
instance instMul {M : Type*} [Mul M] : Mul (DiscreteGroup M) := ⟨fun x y ↦ ⟨x.toVal * y.toVal⟩⟩

@[to_additive]
instance instInv {G : Type*} [Inv G] : Inv (DiscreteGroup G) := ⟨fun x ↦ ⟨x.toVal⁻¹⟩⟩

@[to_additive]
instance instDiv {G : Type*} [Div G] : Div (DiscreteGroup G) := ⟨fun x y ↦ ⟨x.toVal / y.toVal⟩⟩

@[to_additive]
instance instMonoid {M : Type*} [Monoid M] : Monoid (DiscreteGroup M) where
  mul_assoc _ _ _ := DiscreteGroup.ext (mul_assoc _ _ _)
  one_mul _ := DiscreteGroup.ext (one_mul _); mul_one _ := DiscreteGroup.ext (mul_one _)
  npow n x := ⟨x.toVal ^ n⟩; npow_zero _ := DiscreteGroup.ext (pow_zero _)
  npow_succ _ _ := DiscreteGroup.ext (pow_succ _ _)

@[to_additive]
instance instCommMonoid {M : Type*} [CommMonoid M] : CommMonoid (DiscreteGroup M) where
  mul_comm _ _ := DiscreteGroup.ext (mul_comm _ _)

@[to_additive]
instance instGroup {G : Type*} [Group G] : Group (DiscreteGroup G) where
  div_eq_mul_inv _ _ := DiscreteGroup.ext (div_eq_mul_inv _ _)
  zpow k x := ⟨x.toVal ^ k⟩; zpow_zero' _ := DiscreteGroup.ext (zpow_zero _)
  zpow_succ' n x := DiscreteGroup.ext <| by
    change x.toVal ^ ((n : ℤ) + 1) = x.toVal ^ (n : ℤ) * x.toVal; rw [zpow_add_one]
  zpow_neg' n x := DiscreteGroup.ext <| by
    change x.toVal ^ Int.negSucc n = (x.toVal ^ ((n.succ : ℕ) : ℤ))⁻¹
    rw [Int.negSucc_eq, zpow_neg, Nat.cast_succ]
  inv_mul_cancel _ := DiscreteGroup.ext (inv_mul_cancel _)

@[to_additive]
instance instCommGroup {G : Type*} [CommGroup G] : CommGroup (DiscreteGroup G) where
  mul_comm _ _ := DiscreteGroup.ext (mul_comm _ _)

@[to_additive]
instance instContinuousMul {M : Type*} [Mul M] : ContinuousMul (DiscreteGroup M) :=
  ⟨continuous_of_discreteTopology⟩

@[to_additive]
instance instIsTopologicalGroup {G : Type*} [Group G] : IsTopologicalGroup (DiscreteGroup G) where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

@[to_additive]
instance instInhabited {M : Type*} [One M] : Inhabited (DiscreteGroup M) := ⟨1⟩

/-- Canonical multiplicative isomorphism `M ≃* DiscreteGroup M`. -/
@[expose, to_additive /-- Canonical additive isomorphism `M ≃+ DiscreteAddGroup M`. -/]
def toDiscrete {M : Type*} [Mul M] : M ≃* DiscreteGroup M where
  toFun := mk; invFun := toVal; left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl

/-- Canonical multiplicative isomorphism `DiscreteGroup M ≃* M`. -/
@[expose, to_additive /-- Canonical additive isomorphism `DiscreteAddGroup M ≃+ M`. -/]
def ofDiscrete {M : Type*} [Mul M] : DiscreteGroup M ≃* M where
  toFun := toVal; invFun := mk; left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl

@[to_additive (attr := simp, grind =)]
theorem toDiscrete_ofDiscrete {M : Type*} [Mul M] (x : DiscreteGroup M) :
    toDiscrete (ofDiscrete x) = x := rfl

@[to_additive (attr := simp, grind =)]
theorem ofDiscrete_toDiscrete {M : Type*} [Mul M] (m : M) : ofDiscrete (toDiscrete m) = m := rfl

@[to_additive (attr := simp)]
theorem toDiscrete_symm {M : Type*} [Mul M] : (toDiscrete (M := M)).symm = ofDiscrete := rfl

@[to_additive (attr := simp)]
theorem ofDiscrete_symm {M : Type*} [Mul M] : (ofDiscrete (M := M)).symm = toDiscrete := rfl

@[to_additive]
theorem toDiscrete_def {M : Type*} [Mul M] (m : M) : toDiscrete m = ⟨m⟩ := rfl

@[to_additive]
theorem ofDiscrete_def {M : Type*} [Mul M] (x : DiscreteGroup M) : ofDiscrete x = x.toVal := rfl

/-- Canonical continuous homomorphism `DiscreteGroup M →ₜ* M` for any topology on `M`. -/
@[expose, to_additive TopologicalAddGroup.DiscreteAddGroup.toAddHom
  /-- Canonical continuous additive homomorphism `DiscreteAddGroup M →ₜ+ M`. -/]
def toHom (M : Type*) [Monoid M] [TopologicalSpace M] : DiscreteGroup M →ₜ* M where
  toFun := ofDiscrete; map_one' := rfl; map_mul' _ _ := rfl
  continuous_toFun := continuous_of_discreteTopology

@[to_additive (attr := simp, grind =) TopologicalAddGroup.DiscreteAddGroup.toAddHom_apply]
theorem toHom_apply {M : Type*} [Monoid M] [TopologicalSpace M] (x : DiscreteGroup M) :
    toHom M x = ofDiscrete x := rfl

end TopologicalGroup.DiscreteGroup

namespace TopologicalAddGroup

/-- Canonical isomorphism
`Multiplicative (DiscreteAddGroup A) ≃ₜ* DiscreteGroup (Multiplicative A)`. -/
@[expose]
def multiplicativeDiscreteAddGroupEquiv (A : Type*) [AddMonoid A] :
    Multiplicative (DiscreteAddGroup A) ≃ₜ*
      TopologicalGroup.DiscreteGroup (Multiplicative A) where
  toFun x := TopologicalGroup.DiscreteGroup.toDiscrete
    (Multiplicative.ofAdd (DiscreteAddGroup.ofDiscrete (Multiplicative.toAdd x)))
  invFun y := Multiplicative.ofAdd
    (DiscreteAddGroup.toDiscrete
      (Multiplicative.toAdd (TopologicalGroup.DiscreteGroup.ofDiscrete y)))
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

@[simp, grind =]
theorem multiplicativeDiscreteAddGroupEquiv_apply {A : Type*} [AddMonoid A]
    (x : Multiplicative (DiscreteAddGroup A)) :
    TopologicalGroup.DiscreteGroup.ofDiscrete (multiplicativeDiscreteAddGroupEquiv A x) =
      Multiplicative.ofAdd (DiscreteAddGroup.ofDiscrete (Multiplicative.toAdd x)) := rfl

@[simp, grind =]
theorem multiplicativeDiscreteAddGroupEquiv_symm_apply {A : Type*} [AddMonoid A]
    (y : TopologicalGroup.DiscreteGroup (Multiplicative A)) :
    DiscreteAddGroup.ofDiscrete
        (Multiplicative.toAdd ((multiplicativeDiscreteAddGroupEquiv A).symm y)) =
      Multiplicative.toAdd (TopologicalGroup.DiscreteGroup.ofDiscrete y) := rfl

end TopologicalAddGroup

/-! ### Pointwise Continuity and Discrete-Dual Evaluation -/

namespace PontryaginDual

/-- When `M` is discrete, `f : X → PontryaginDual M` is continuous iff every evaluation
`x ↦ f x m` is continuous. -/
theorem continuous_iff_forall_eval {X M : Type*} [TopologicalSpace X] [Monoid M]
    [TopologicalSpace M] [DiscreteTopology M] {f : X → PontryaginDual M} :
    Continuous f ↔ ∀ m : M, Continuous (fun x ↦ f x m) :=
  (ContinuousMonoidHom.isClosedEmbedding_coe (A := M) (B := Circle)).isInducing.continuous_iff.trans
    continuous_pi_iff

/-- Canonical continuous evaluation homomorphism
`M →ₜ* PontryaginDual (DiscreteGroup (PontryaginDual M))` for any topological space `M`. -/
@[expose]
def evalDiscreteDual (M : Type*) [Monoid M] [TopologicalSpace M] :
    M →ₜ* PontryaginDual (TopologicalGroup.DiscreteGroup (PontryaginDual M)) where
  toFun m :=
    { toFun := fun χ ↦ (TopologicalGroup.DiscreteGroup.ofDiscrete χ) m
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_of_discreteTopology }
  map_one' := _root_.PontryaginDual.ext fun χ ↦
    _root_.map_one (TopologicalGroup.DiscreteGroup.ofDiscrete χ)
  map_mul' m₁ m₂ := _root_.PontryaginDual.ext fun χ ↦
    _root_.map_mul (TopologicalGroup.DiscreteGroup.ofDiscrete χ) m₁ m₂
  continuous_toFun := continuous_iff_forall_eval.mpr fun χ ↦
    map_continuous (TopologicalGroup.DiscreteGroup.ofDiscrete χ)

@[simp, grind =]
theorem evalDiscreteDual_apply {M : Type*} [Monoid M] [TopologicalSpace M]
    (m : M) (χ : TopologicalGroup.DiscreteGroup (PontryaginDual M)) :
    evalDiscreteDual M m χ = (TopologicalGroup.DiscreteGroup.ofDiscrete χ) m := rfl

/-- **Additive Discrete Pontryagin Duality** transported from `PontryaginDual.discreteEvalEquiv`. -/
@[expose]
def addBidualEquivOfDiscrete (A : Type*) [AddCommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] :
    A ≃ₜ+ Additive (PontryaginDual (PontryaginDual (Multiplicative A))) :=
  ContinuousMulEquiv.multiplicativeEquiv
    (_root_.PontryaginDual.discreteEvalEquiv (Multiplicative A))

@[simp, grind =]
theorem addBidualEquivOfDiscrete_apply {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] (a : A) (χ : PontryaginDual (Multiplicative A)) :
    Additive.toMul (addBidualEquivOfDiscrete A a) χ = χ (Multiplicative.ofAdd a) := rfl

/-- **Additive Compact Pontryagin Duality** transported from `PontryaginDual.compactEvalEquiv`. -/
@[expose]
def addBidualEquivOfCompact (A : Type*) [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [CompactSpace A] [T2Space A] :
    A ≃ₜ+ Additive (PontryaginDual (PontryaginDual (Multiplicative A))) :=
  have _ : T2Space (Multiplicative A) := inferInstanceAs (T2Space A)
  ContinuousMulEquiv.multiplicativeEquiv
    (_root_.PontryaginDual.compactEvalEquiv (Multiplicative A))

@[simp, grind =]
theorem addBidualEquivOfCompact_apply {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [CompactSpace A] [T2Space A]
    (a : A) (χ : PontryaginDual (Multiplicative A)) :
    Additive.toMul (addBidualEquivOfCompact A a) χ = χ (Multiplicative.ofAdd a) := rfl

end PontryaginDual

/-! ### General Bohr Compactification of Arbitrary Topological Groups -/

/-- Index structure for precompact Hausdorff topological group quotients of `A` (additive). -/
structure AddPrecompactQuotient (A : Type u) [AddGroup A] [TopologicalSpace A] : Type u where
  /-- Normal additive subgroup defining the quotient. -/
  N : AddSubgroup A
  normal : N.Normal
  /-- Precompact Hausdorff additive group topology on the quotient `A ⧸ N`. -/
  top : TopologicalSpace (A ⧸ N)
  topGrp : @IsTopologicalAddGroup (A ⧸ N) top _
  t2 : @T2Space (A ⧸ N) top
  precompact : @TopologicalAddGroup.IsPrecompact (A ⧸ N) _ top topGrp
  continuous_mk : @Continuous A (A ⧸ N) _ top (QuotientAddGroup.mk' N)

/-- Index structure for precompact Hausdorff topological group quotients of `G`. -/
@[to_additive AddPrecompactQuotient]
structure PrecompactQuotient (G : Type u) [Group G] [TopologicalSpace G] : Type u where
  /-- Normal subgroup defining the quotient. -/
  N : Subgroup G
  normal : N.Normal
  /-- Precompact Hausdorff topological group topology on the quotient `G ⧸ N`. -/
  top : TopologicalSpace (G ⧸ N)
  topGrp : @IsTopologicalGroup (G ⧸ N) top _
  t2 : @T2Space (G ⧸ N) top
  precompact : @TopologicalGroup.IsPrecompact (G ⧸ N) _ top topGrp
  continuous_mk : @Continuous G (G ⧸ N) _ top (QuotientGroup.mk' N)

/-- Factor space `RaikovCompletion (G ⧸ i.N)` attached to a precompact quotient `i`. -/
@[to_additive /-- Factor space `AddRaikovCompletion (A ⧸ i.N)` attached to `i`. -/]
abbrev PrecompactQuotient.Factor {G : Type u} [Group G] [TopologicalSpace G]
    (i : PrecompactQuotient G) : Type u :=
  @RaikovCompletion (G ⧸ i.N) (@QuotientGroup.Quotient.group G _ i.N i.normal) i.top i.topGrp

namespace PrecompactQuotient

@[to_additive]
instance instGroupFactor {G : Type u} [Group G] [TopologicalSpace G] (i : PrecompactQuotient G) :
    Group (Factor i) :=
  @RaikovCompletion.instGroup (G ⧸ i.N) (@QuotientGroup.Quotient.group G _ i.N i.normal)
    i.top i.topGrp

@[to_additive]
instance instCommGroupFactor {G : Type u} [CommGroup G] [TopologicalSpace G]
    (i : PrecompactQuotient G) : CommGroup (Factor i) :=
  @RaikovCompletion.instCommGroup (G ⧸ i.N) (QuotientGroup.Quotient.commGroup i.N) i.top i.topGrp

@[to_additive]
instance instUniformSpaceFactor {G : Type u} [Group G] [TopologicalSpace G]
    (i : PrecompactQuotient G) : UniformSpace (Factor i) :=
  @RaikovCompletion.instUniformSpace (G ⧸ i.N) (@QuotientGroup.Quotient.group G _ i.N i.normal)
    i.top i.topGrp

@[to_additive]
instance instIsTopologicalGroupFactor {G : Type u} [Group G] [TopologicalSpace G]
    (i : PrecompactQuotient G) : IsTopologicalGroup (Factor i) :=
  @RaikovCompletion.instIsTopologicalGroup (G ⧸ i.N)
    (@QuotientGroup.Quotient.group G _ i.N i.normal) i.top i.topGrp

@[to_additive]
instance instT0SpaceFactor {G : Type u} [Group G] [TopologicalSpace G]
    (i : PrecompactQuotient G) : T0Space (Factor i) :=
  @RaikovCompletion.instT0Space (G ⧸ i.N) (@QuotientGroup.Quotient.group G _ i.N i.normal)
    i.top i.topGrp

@[to_additive]
instance instCompactSpaceFactor {G : Type u} [Group G] [TopologicalSpace G]
    (i : PrecompactQuotient G) : CompactSpace (Factor i) :=
  @RaikovCompletion.instCompactSpace (G ⧸ i.N) (@QuotientGroup.Quotient.group G _ i.N i.normal)
    i.top i.topGrp i.precompact

/-- Diagonal continuous homomorphism into the product of Raïkov completions of all precompact
Hausdorff quotients of `G`. -/
@[expose, to_additive /-- Diagonal continuous additive homomorphism into the quotient product. -/]
def diagonalHom (G : Type u) [Group G] [TopologicalSpace G] :
    G →ₜ* (∀ i : PrecompactQuotient G, Factor i) where
  toFun g i :=
    let _ := i.normal
    @RaikovCompletion.coeHom (G ⧸ i.N) _ i.top i.topGrp (QuotientGroup.mk' i.N g)
  map_one' := funext fun i ↦ by
    let _ := i.normal; let _ := i.top; have _ := i.topGrp
    change RaikovCompletion.coeHom (G ⧸ i.N) (QuotientGroup.mk' i.N (1 : G)) = 1
    rw [map_one, map_one]
  map_mul' g₁ g₂ := funext fun i ↦ by
    let _ := i.normal; let _ := i.top; have _ := i.topGrp
    change RaikovCompletion.coeHom (G ⧸ i.N) (QuotientGroup.mk' i.N (g₁ * g₂)) =
      RaikovCompletion.coeHom (G ⧸ i.N) (QuotientGroup.mk' i.N g₁) *
        RaikovCompletion.coeHom (G ⧸ i.N) (QuotientGroup.mk' i.N g₂)
    rw [map_mul, map_mul]
  continuous_toFun := continuous_pi fun i ↦ by
    let _ := i.normal; let _ := i.top; have _ := i.topGrp
    exact (RaikovCompletion.coeHom (G ⧸ i.N)).continuous_toFun.comp i.continuous_mk

/-- Closed subgroup of the compact quotient product defining the Bohr compactification. -/
@[expose, to_additive /-- Closed additive subgroup defining the additive Bohr compactification. -/]
def closureSubgroup (G : Type u) [Group G] [TopologicalSpace G] :
    Subgroup (∀ i : PrecompactQuotient G, Factor i) :=
  (diagonalHom G).toMonoidHom.range.topologicalClosure

end PrecompactQuotient

/-- The **Bohr compactification** $bG$ of an arbitrary group `G` equipped with a topology. -/
@[expose, to_additive AddUniversalBohrCompactification /-- The **additive Bohr compactification**
$bA$ of an arbitrary additive group `A` equipped with a topology. -/]
def UniversalBohrCompactification (G : Type u) [Group G] [TopologicalSpace G] : Type u :=
  PrecompactQuotient.closureSubgroup G

namespace UniversalBohrCompactification

section Instances

variable {G : Type u} [Group G] [TopologicalSpace G]

@[to_additive]
instance instGroup : Group (UniversalBohrCompactification G) :=
  Subgroup.toGroup (PrecompactQuotient.closureSubgroup G)

@[to_additive]
instance instTopologicalSpace : TopologicalSpace (UniversalBohrCompactification G) :=
  inferInstanceAs (TopologicalSpace (PrecompactQuotient.closureSubgroup G))

@[to_additive]
instance instIsTopologicalGroup : IsTopologicalGroup (UniversalBohrCompactification G) :=
  inferInstanceAs (IsTopologicalGroup (PrecompactQuotient.closureSubgroup G))

@[to_additive]
instance instT2Space : T2Space (UniversalBohrCompactification G) :=
  inferInstanceAs (T2Space (PrecompactQuotient.closureSubgroup G))

@[to_additive]
instance instCompactSpace : CompactSpace (UniversalBohrCompactification G) :=
  isCompact_iff_compactSpace.mp
    (Subgroup.isClosed_topologicalClosure
      (PrecompactQuotient.diagonalHom G).toMonoidHom.range).isCompact

@[to_additive]
instance instInhabited : Inhabited (UniversalBohrCompactification G) := ⟨1⟩

end Instances

@[to_additive]
instance instCommGroup {G : Type u} [CommGroup G] [TopologicalSpace G] :
    CommGroup (UniversalBohrCompactification G) :=
  { instGroup with mul_comm := fun x y ↦ Subtype.ext (funext fun i ↦ mul_comm (x.1 i) (y.1 i)) }

end UniversalBohrCompactification

/-- The canonical continuous group homomorphism `G →ₜ* UniversalBohrCompactification G`. -/
@[expose, to_additive toAddUniversalBohrCompactification
  /-- The canonical continuous additive group homomorphism
  `A →ₜ+ AddUniversalBohrCompactification A`. -/]
def toUniversalBohrCompactification (G : Type u) [Group G] [TopologicalSpace G] :
    G →ₜ* UniversalBohrCompactification G where
  toFun g := ⟨PrecompactQuotient.diagonalHom G g, Subgroup.le_topologicalClosure _ ⟨g, rfl⟩⟩
  map_one' := Subtype.ext (map_one (PrecompactQuotient.diagonalHom G))
  map_mul' g₁ g₂ := Subtype.ext (map_mul (PrecompactQuotient.diagonalHom G) g₁ g₂)
  continuous_toFun := (map_continuous (PrecompactQuotient.diagonalHom G)).subtype_mk _

/-- The canonical homomorphism `toUniversalBohrCompactification G` has dense range. -/
@[to_additive denseRange_toAddUniversalBohrCompactification
  /-- The canonical homomorphism `toAddUniversalBohrCompactification A` has dense range. -/]
theorem denseRange_toUniversalBohrCompactification (G : Type u) [Group G] [TopologicalSpace G] :
    DenseRange (toUniversalBohrCompactification G) := fun x ↦ by
  rw [mem_closure_iff_nhds]; intro V hV
  let ι : UniversalBohrCompactification G →
    ∀ i : PrecompactQuotient G, PrecompactQuotient.Factor i :=
    fun y ↦ y.1
  have hind : IsInducing ι := ⟨rfl⟩
  rw [hind.nhds_eq_comap] at hV
  rcases mem_comap.mp hV with ⟨W, hW_nhds, hW_sub⟩
  rcases mem_closure_iff_nhds.mp x.2 W hW_nhds with ⟨y, hyW, ⟨g, rfl⟩⟩
  exact ⟨toUniversalBohrCompactification G g, hW_sub hyW, ⟨g, rfl⟩⟩

namespace UniversalBohrCompactification

section UniversalProperty

variable {G : Type u} [Group G] [TopologicalSpace G]
variable {K : Type w} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K]

/-- Precompact quotient index associated to `f : G →ₜ* K` with compact Hausdorff `K`. -/
@[expose, to_additive /-- Precompact additive quotient index associated to `f : A →ₜ+ K`. -/]
def quotientIndexOfCompactHom (f : G →ₜ* K) : PrecompactQuotient G :=
  let N : Subgroup G := f.toMonoidHom.ker
  let φ : G ⧸ N →* K := QuotientGroup.kerLift f.toMonoidHom
  let t : TopologicalSpace (G ⧸ N) := TopologicalSpace.induced φ inferInstance
  have hind : @IsInducing (G ⧸ N) K t _ φ := ⟨rfl⟩
  have hemb : @IsEmbedding (G ⧸ N) K t _ φ := ⟨hind, QuotientGroup.kerLift_injective _⟩
  have htopGrp : @IsTopologicalGroup (G ⧸ N) t _ := isTopologicalGroup_induced φ
  { N := N, normal := inferInstance, top := t, topGrp := htopGrp,
    t2 := @IsEmbedding.t2Space (G ⧸ N) K t _ _ φ hemb,
    precompact := @TopologicalGroup.IsPrecompact.of_isInducing (G ⧸ N) K _ t htopGrp _ _ _
      (G ⧸ N →* K) _ _ φ hind (TopologicalGroup.IsPrecompact.of_compactSpace K),
    continuous_mk := by rw [hind.continuous_iff]; exact map_continuous f }

/-- Coordinate projection from `UniversalBohrCompactification G` to factor `i`. -/
@[expose, to_additive /-- Coordinate projection from `AddUniversalBohrCompactification A` to
factor `i`. -/]
def coordHom (i : PrecompactQuotient G) :
    UniversalBohrCompactification G →ₜ* PrecompactQuotient.Factor i where
  toFun x := x.1 i; map_one' := rfl; map_mul' _ _ := rfl
  continuous_toFun := (continuous_apply i).comp continuous_subtype_val

/-- **Universal property of the Bohr compactification**: every `f : G →ₜ* K` into a compact
Hausdorff topological group `K` factors through `lift f : UniversalBohrCompactification G →ₜ* K`. -/
@[expose, to_additive /-- **Universal property of the additive Bohr compactification**. -/]
def lift (f : G →ₜ* K) : UniversalBohrCompactification G →ₜ* K :=
  let i₀ := quotientIndexOfCompactHom f
  let _ := i₀.normal; let _ := i₀.top; have _ := i₀.topGrp
  let φCont : @ContinuousMonoidHom (G ⧸ i₀.N) K _ _ i₀.top _ :=
    @ContinuousMonoidHom.mk (G ⧸ i₀.N) K _ _ i₀.top _
      (QuotientGroup.kerLift f.toMonoidHom) (@continuous_induced_dom (G ⧸ i₀.N) K _ _)
  let extHom : PrecompactQuotient.Factor i₀ →ₜ* K :=
    @RaikovCompletion.extend (G ⧸ i₀.N) K _ i₀.top i₀.topGrp _ _ _ _ _ φCont
  extHom.comp (coordHom i₀)

@[to_additive (attr := simp, grind =) lift_toAddUniversalBohrCompactification]
theorem lift_toUniversalBohrCompactification (f : G →ₜ* K) (g : G) :
    lift f (toUniversalBohrCompactification G g) = f g := by
  let i₀ := quotientIndexOfCompactHom f
  let _ := i₀.normal; let _ := i₀.top; have _ := i₀.topGrp
  let φCont : @ContinuousMonoidHom (G ⧸ i₀.N) K _ _ i₀.top _ :=
    @ContinuousMonoidHom.mk (G ⧸ i₀.N) K _ _ i₀.top _
      (QuotientGroup.kerLift f.toMonoidHom) (@continuous_induced_dom (G ⧸ i₀.N) K _ _)
  change (@RaikovCompletion.extend (G ⧸ i₀.N) K _ i₀.top i₀.topGrp _ _ _ _ _ φCont)
    (@RaikovCompletion.coeHom (G ⧸ i₀.N) _ i₀.top i₀.topGrp (QuotientGroup.mk' i₀.N g)) = f g
  rw [@RaikovCompletion.extend_coeHom (G ⧸ i₀.N) K _ i₀.top i₀.topGrp _ _ _ _ _ φCont]
  exact QuotientGroup.kerLift_mk f.toMonoidHom g

@[to_additive (attr := simp) lift_comp_toAddUniversalBohrCompactification]
theorem lift_comp_toUniversalBohrCompactification (f : G →ₜ* K) :
    (lift f).comp (toUniversalBohrCompactification G) = f :=
  ContinuousMonoidHom.ext (lift_toUniversalBohrCompactification f)

/-- Uniqueness of continuous homomorphisms out of `UniversalBohrCompactification G` into a Hausdorff
topological group. -/
@[to_additive /-- Uniqueness of continuous additive homomorphisms out of
`AddUniversalBohrCompactification A` into a Hausdorff topological additive group. -/]
theorem hom_ext {L : Type*} [Group L] [TopologicalSpace L] [T2Space L]
    {g₁ g₂ : UniversalBohrCompactification G →ₜ* L}
    (h : ∀ g : G, g₁ (toUniversalBohrCompactification G g) =
      g₂ (toUniversalBohrCompactification G g)) :
    g₁ = g₂ :=
  ContinuousMonoidHom.ext <| congr_fun <|
    (map_continuous g₁).ext_on (denseRange_toUniversalBohrCompactification G)
      (map_continuous g₂) <| by
      rintro _ ⟨g, rfl⟩; exact h g

/-- Uniqueness half of the universal property of `UniversalBohrCompactification G`. -/
@[to_additive /-- Uniqueness half of the universal property of
`AddUniversalBohrCompactification A`. -/]
theorem lift_unique {f : G →ₜ* K} {g : UniversalBohrCompactification G →ₜ* K}
    (hg : ∀ x : G, g (toUniversalBohrCompactification G x) = f x) : g = lift f :=
  hom_ext fun x ↦ (hg x).trans (lift_toUniversalBohrCompactification f x).symm

end UniversalProperty

section UniversalEquivs

/-- Universal bijection `(UniversalBohrCompactification G →ₜ* K) ≃ (G →ₜ* K)`. -/
@[expose, to_additive /-- Universal bijection
`(AddUniversalBohrCompactification A →ₜ+ K) ≃ (A →ₜ+ K)`. -/]
def liftEquiv (G : Type u) [Group G] [TopologicalSpace G]
    (K : Type w) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] : (UniversalBohrCompactification G →ₜ* K) ≃ (G →ₜ* K) where
  toFun ψ := ψ.comp (toUniversalBohrCompactification G)
  invFun := lift
  left_inv _ := (lift_unique fun _ ↦ rfl).symm
  right_inv := lift_comp_toUniversalBohrCompactification

@[to_additive (attr := simp, grind =)]
theorem liftEquiv_apply {G : Type u} [Group G] [TopologicalSpace G]
    {K : Type w} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] (ψ : UniversalBohrCompactification G →ₜ* K) (g : G) :
    liftEquiv G K ψ g = ψ (toUniversalBohrCompactification G g) := rfl

@[to_additive (attr := simp, grind =)]
theorem liftEquiv_symm_apply {G : Type u} [Group G] [TopologicalSpace G]
    {K : Type w} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] (f : G →ₜ* K) : (liftEquiv G K).symm f = lift f := rfl

/-- When `K` is commutative, precomposition with `toUniversalBohrCompactification G` is a group
isomorphism `(UniversalBohrCompactification G →ₜ* K) ≃* (G →ₜ* K)`. -/
@[expose, to_additive /-- When `K` is commutative, precomposition is an additive group
isomorphism. -/]
def liftMulEquiv (G : Type u) [Group G] [TopologicalSpace G]
    (K : Type w) [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] : (UniversalBohrCompactification G →ₜ* K) ≃* (G →ₜ* K) :=
  { liftEquiv G K with map_mul' := fun _ _ ↦ ContinuousMonoidHom.ext fun _ ↦ rfl }

@[to_additive (attr := simp, grind =)]
theorem liftMulEquiv_apply {G : Type u} [Group G] [TopologicalSpace G]
    {K : Type w} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] (ψ : UniversalBohrCompactification G →ₜ* K) (g : G) :
    liftMulEquiv G K ψ g = ψ (toUniversalBohrCompactification G g) := rfl

@[to_additive (attr := simp, grind =)]
theorem liftMulEquiv_symm_apply {G : Type u} [Group G] [TopologicalSpace G]
    {K : Type w} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] (f : G →ₜ* K) : (liftMulEquiv G K).symm f = lift f := rfl

/-- Functorial action of `UniversalBohrCompactification` on continuous group homomorphisms. -/
@[to_additive /-- Functorial action of `AddUniversalBohrCompactification`. -/]
def map {G : Type u} [Group G] [TopologicalSpace G] {H : Type v} [Group H] [TopologicalSpace H]
    (φ : G →ₜ* H) : UniversalBohrCompactification G →ₜ* UniversalBohrCompactification H :=
  lift ((toUniversalBohrCompactification H).comp φ)

@[to_additive (attr := simp, grind =) map_toAddUniversalBohrCompactification]
theorem map_toUniversalBohrCompactification {G : Type u} [Group G] [TopologicalSpace G]
    {H : Type v} [Group H] [TopologicalSpace H] (φ : G →ₜ* H) (g : G) :
    map φ (toUniversalBohrCompactification G g) = toUniversalBohrCompactification H (φ g) :=
  lift_toUniversalBohrCompactification ((toUniversalBohrCompactification H).comp φ) g

@[to_additive (attr := simp)]
theorem map_id (G : Type u) [Group G] [TopologicalSpace G] :
    map (ContinuousMonoidHom.id G) = ContinuousMonoidHom.id (UniversalBohrCompactification G) :=
  hom_ext fun _ ↦ map_toUniversalBohrCompactification (ContinuousMonoidHom.id G) _

@[to_additive]
theorem map_comp {G : Type u} [Group G] [TopologicalSpace G]
    {H : Type v} [Group H] [TopologicalSpace H] {L : Type w} [Group L] [TopologicalSpace L]
    (ψ : H →ₜ* L) (φ : G →ₜ* H) : map (ψ.comp φ) = (map ψ).comp (map φ) :=
  hom_ext fun g ↦ by simp [map_toUniversalBohrCompactification]

/-- Functorial topological group isomorphism induced by `e : G ≃ₜ* H`. -/
@[to_additive /-- Functorial topological additive group isomorphism induced by
`e : A ≃ₜ+ B`. -/]
def congr {G : Type u} [Group G] [TopologicalSpace G] {H : Type v} [Group H] [TopologicalSpace H]
    (e : G ≃ₜ* H) : UniversalBohrCompactification G ≃ₜ* UniversalBohrCompactification H where
  toFun := map (e : G →ₜ* H); invFun := map (e.symm : H →ₜ* G)
  left_inv x := DFunLike.congr_fun
    (hom_ext fun g ↦ by simp [map_toUniversalBohrCompactification] :
      (map (e.symm : H →ₜ* G)).comp (map (e : G →ₜ* H)) = ContinuousMonoidHom.id _) x
  right_inv y := DFunLike.congr_fun
    (hom_ext fun h ↦ by simp [map_toUniversalBohrCompactification] :
      (map (e : G →ₜ* H)).comp (map (e.symm : H →ₜ* G)) = ContinuousMonoidHom.id _) y
  map_mul' := map_mul (map (e : G →ₜ* H))
  continuous_toFun := map_continuous (map (e : G →ₜ* H))
  continuous_invFun := map_continuous (map (e.symm : H →ₜ* G))

@[to_additive (attr := simp, grind =) congr_toAddUniversalBohrCompactification]
theorem congr_toUniversalBohrCompactification {G : Type u} [Group G] [TopologicalSpace G]
    {H : Type v} [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) (g : G) :
    congr e (toUniversalBohrCompactification G g) = toUniversalBohrCompactification H (e g) :=
  map_toUniversalBohrCompactification (e : G →ₜ* H) g

/-- Idempotence of the Bohr compactification on compact Hausdorff topological groups. -/
@[expose, to_additive /-- Idempotence of the additive Bohr compactification. -/]
def equivOfCompact (K : Type w) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] : UniversalBohrCompactification K ≃ₜ* K where
  toFun := lift (ContinuousMonoidHom.id K); invFun := toUniversalBohrCompactification K
  left_inv x := DFunLike.congr_fun
    (hom_ext fun k ↦ by simp [lift_toUniversalBohrCompactification] :
      (toUniversalBohrCompactification K).comp (lift (ContinuousMonoidHom.id K)) =
        ContinuousMonoidHom.id _) x
  right_inv k := lift_toUniversalBohrCompactification (ContinuousMonoidHom.id K) k
  map_mul' := map_mul (lift (ContinuousMonoidHom.id K))
  continuous_toFun := map_continuous (lift (ContinuousMonoidHom.id K))
  continuous_invFun := map_continuous (toUniversalBohrCompactification K)

@[to_additive (attr := simp, grind =) equivOfCompact_toAddUniversalBohrCompactification]
theorem equivOfCompact_toUniversalBohrCompactification {K : Type w} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K] (k : K) :
    equivOfCompact K (toUniversalBohrCompactification K k) = k :=
  lift_toUniversalBohrCompactification (ContinuousMonoidHom.id K) k

@[to_additive (attr := simp, grind =)]
theorem equivOfCompact_symm_apply {K : Type w} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K] (k : K) :
    (equivOfCompact K).symm k = toUniversalBohrCompactification K k := rfl

end UniversalEquivs

end UniversalBohrCompactification

/-- Canonical topological group isomorphism
`Multiplicative (AddUniversalBohrCompactification A) ≃ₜ*`
`UniversalBohrCompactification (Multiplicative A)`. -/
@[expose]
def multiplicativeAddUniversalBohrCompactificationEquiv (A : Type u) [AddGroup A]
    [TopologicalSpace A] :
    Multiplicative (AddUniversalBohrCompactification A) ≃ₜ*
      UniversalBohrCompactification (Multiplicative A) :=
  have _ : T2Space (Multiplicative (AddUniversalBohrCompactification A)) :=
    (inferInstance : T2Space (AddUniversalBohrCompactification A))
  have _ : T2Space (Additive (UniversalBohrCompactification (Multiplicative A))) :=
    (inferInstance : T2Space (UniversalBohrCompactification (Multiplicative A)))
  let toMul : Multiplicative A →ₜ* Multiplicative (AddUniversalBohrCompactification A) :=
    { toFun := fun x ↦
        Multiplicative.ofAdd (toAddUniversalBohrCompactification A (Multiplicative.toAdd x))
      map_one' := by
        change Multiplicative.ofAdd (toAddUniversalBohrCompactification A 0) = 1; rw [map_zero]; rfl
      map_mul' := fun x y ↦ by
        change Multiplicative.ofAdd (toAddUniversalBohrCompactification A
          (Multiplicative.toAdd x + Multiplicative.toAdd y)) = _
        rw [map_add]; rfl
      continuous_toFun := continuous_ofAdd.comp
        ((map_continuous (toAddUniversalBohrCompactification A)).comp continuous_toAdd) }
  let invH := UniversalBohrCompactification.lift toMul
  let toAddB : A →ₜ+ Additive (UniversalBohrCompactification (Multiplicative A)) :=
    { toFun := fun a ↦ Additive.ofMul
        (toUniversalBohrCompactification (Multiplicative A) (Multiplicative.ofAdd a))
      map_zero' := by
        change Additive.ofMul (toUniversalBohrCompactification (Multiplicative A) 1) =
          0; rw [map_one]; rfl
      map_add' := fun a b ↦ by
        change Additive.ofMul (toUniversalBohrCompactification (Multiplicative A)
          (Multiplicative.ofAdd a * Multiplicative.ofAdd b)) = _
        rw [map_mul]; rfl
      continuous_toFun := continuous_ofMul.comp
        ((map_continuous (toUniversalBohrCompactification (Multiplicative A))).comp
          continuous_ofAdd) }
  let fwdAdd := AddUniversalBohrCompactification.lift toAddB
  let fwdH : Multiplicative (AddUniversalBohrCompactification A) →ₜ*
      UniversalBohrCompactification (Multiplicative A) :=
    { toFun := fun x ↦ Additive.toMul (fwdAdd (Multiplicative.toAdd x))
      map_one' := by change Additive.toMul (fwdAdd 0) = 1; rw [map_zero]; rfl
      map_mul' := fun x y ↦ by
        change Additive.toMul (fwdAdd (Multiplicative.toAdd x + Multiplicative.toAdd y)) = _
        rw [map_add]; rfl
      continuous_toFun := continuous_toMul.comp (fwdAdd.continuous_toFun.comp continuous_toAdd) }
  let compAdd : AddUniversalBohrCompactification A →ₜ+ AddUniversalBohrCompactification A :=
    { toFun := fun y ↦ Multiplicative.toAdd (invH (fwdH (Multiplicative.ofAdd y)))
      map_zero' := by
        change Multiplicative.toAdd (invH (fwdH 1)) = 0; rw [map_one, map_one]; rfl
      map_add' := fun y₁ y₂ ↦ by
        change Multiplicative.toAdd
          (invH (fwdH (Multiplicative.ofAdd y₁ * Multiplicative.ofAdd y₂))) = _
        rw [map_mul, map_mul]; rfl
      continuous_toFun := (map_continuous invH).comp (map_continuous fwdH) }
  have hleft : ∀ x, invH (fwdH x) = x := fun x ↦
    congrArg Multiplicative.ofAdd <| DFunLike.congr_fun
      (AddUniversalBohrCompactification.hom_ext fun a ↦ by
        change Multiplicative.toAdd (invH (fwdH (Multiplicative.ofAdd
          (toAddUniversalBohrCompactification A a)))) = toAddUniversalBohrCompactification A a
        rw [show fwdH (Multiplicative.ofAdd (toAddUniversalBohrCompactification A a)) =
            toUniversalBohrCompactification (Multiplicative A) (Multiplicative.ofAdd a) from
          congrArg Additive.toMul
            (AddUniversalBohrCompactification.lift_toAddUniversalBohrCompactification toAddB a)]
        exact congrArg Multiplicative.toAdd
          (UniversalBohrCompactification.lift_toUniversalBohrCompactification toMul
            (Multiplicative.ofAdd a)) :
        compAdd = ContinuousAddMonoidHom.id (AddUniversalBohrCompactification A))
      (Multiplicative.toAdd x)
  have hright : ∀ y, fwdH (invH y) = y := DFunLike.congr_fun
    (UniversalBohrCompactification.hom_ext fun x ↦ by
      change fwdH (invH (toUniversalBohrCompactification (Multiplicative A) x)) = _
      rw [UniversalBohrCompactification.lift_toUniversalBohrCompactification toMul x]
      exact congrArg Additive.toMul
        (AddUniversalBohrCompactification.lift_toAddUniversalBohrCompactification toAddB
          (Multiplicative.toAdd x)) :
      fwdH.comp invH = ContinuousMonoidHom.id (UniversalBohrCompactification (Multiplicative A)))
  { toFun := fwdH, invFun := invH, left_inv := hleft, right_inv := hright,
    map_mul' := map_mul fwdH, continuous_toFun := map_continuous fwdH,
    continuous_invFun := map_continuous invH }

@[simp, grind =]
theorem multiplicativeAddUniversalBohrCompactificationEquiv_apply {A : Type u} [AddGroup A]
    [TopologicalSpace A] (a : A) :
    multiplicativeAddUniversalBohrCompactificationEquiv A
        (Multiplicative.ofAdd (toAddUniversalBohrCompactification A a)) =
      toUniversalBohrCompactification (Multiplicative A) (Multiplicative.ofAdd a) :=
  have _ : T2Space (Additive (UniversalBohrCompactification (Multiplicative A))) :=
    (inferInstance : T2Space (UniversalBohrCompactification (Multiplicative A)))
  congrArg Additive.toMul
    (AddUniversalBohrCompactification.lift_toAddUniversalBohrCompactification _ a)

@[simp, grind =]
theorem multiplicativeAddUniversalBohrCompactificationEquiv_symm_apply {A : Type u} [AddGroup A]
    [TopologicalSpace A] (x : Multiplicative A) :
    (multiplicativeAddUniversalBohrCompactificationEquiv A).symm
        (toUniversalBohrCompactification (Multiplicative A) x) =
      Multiplicative.ofAdd (toAddUniversalBohrCompactification A (Multiplicative.toAdd x)) :=
  have _ : T2Space (Multiplicative (AddUniversalBohrCompactification A)) :=
    (inferInstance : T2Space (AddUniversalBohrCompactification A))
  UniversalBohrCompactification.lift_toUniversalBohrCompactification _ x

/-! ### Stone–Čech and Ultrafilter Quotient Realizations and Dense Orbits -/

private lemma surjective_of_compact_dense_subset {X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f)
    {s : Set Y} (hs_dense : Dense s) (hs_sub : s ⊆ range f) : Surjective f := by
  rw [← range_eq_univ, ← hs_dense.closure_eq]
  exact Subset.antisymm (hs_dense.closure_eq ▸ subset_univ _)
    (closure_minimal hs_sub (isCompact_range hf).isClosed)

namespace UniversalBohrCompactification

section StoneCechAndUltrafilter

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- Canonical continuous Stone–Čech extension `C(StoneCech G, UniversalBohrCompactification G)`. -/
@[to_additive /-- Canonical Stone–Čech extension
`C(StoneCech A, AddUniversalBohrCompactification A)`. -/]
def fromStoneCech : C(StoneCech G, UniversalBohrCompactification G) where
  toFun := stoneCechExtend (map_continuous (toUniversalBohrCompactification G))
  continuous_toFun :=
    continuous_stoneCechExtend (map_continuous (toUniversalBohrCompactification G))

@[to_additive (attr := simp, grind =)]
theorem fromStoneCech_stoneCechUnit (g : G) :
    fromStoneCech G (stoneCechUnit g) = toUniversalBohrCompactification G g :=
  stoneCechExtend_stoneCechUnit (map_continuous (toUniversalBohrCompactification G)) g

/-- `fromStoneCech G` is surjective. -/
@[to_additive /-- `fromStoneCech A` is surjective. -/]
theorem surjective_fromStoneCech : Surjective (fromStoneCech G) :=
  surjective_of_compact_dense_subset (fromStoneCech G).continuous
    (denseRange_toUniversalBohrCompactification G)
    (by rintro _ ⟨g, rfl⟩; exact ⟨stoneCechUnit g, fromStoneCech_stoneCechUnit G g⟩)

/-- `fromStoneCech G` is a closed map. -/
@[to_additive /-- `fromStoneCech A` is a closed map. -/]
theorem isClosedMap_fromStoneCech : IsClosedMap (fromStoneCech G) :=
  (fromStoneCech G).continuous.isClosedMap

/-- `fromStoneCech G` is a topological quotient map realizing `UniversalBohrCompactification G`. -/
@[to_additive /-- `fromStoneCech A` is a topological quotient map. -/]
theorem isQuotientMap_fromStoneCech : IsQuotientMap (fromStoneCech G) :=
  (isClosedMap_fromStoneCech G).isQuotientMap (fromStoneCech G).continuous
    (surjective_fromStoneCech G)

/-- Canonical continuous ultrafilter extension
`C(Ultrafilter G, UniversalBohrCompactification G)`. -/
@[to_additive /-- Canonical ultrafilter extension
`C(Ultrafilter A, AddUniversalBohrCompactification A)`. -/]
def fromUltrafilter : C(Ultrafilter G, UniversalBohrCompactification G) where
  toFun := Ultrafilter.extend (toUniversalBohrCompactification G)
  continuous_toFun := continuous_ultrafilter_extend (toUniversalBohrCompactification G)

@[to_additive (attr := simp, grind =)]
theorem fromUltrafilter_pure (g : G) :
    fromUltrafilter G (pure g) = toUniversalBohrCompactification G g :=
  ultrafilter_extend_pure (toUniversalBohrCompactification G) g

/-- `fromUltrafilter G` is surjective. -/
@[to_additive /-- `fromUltrafilter A` is surjective. -/]
theorem surjective_fromUltrafilter : Surjective (fromUltrafilter G) :=
  surjective_of_compact_dense_subset (fromUltrafilter G).continuous
    (denseRange_toUniversalBohrCompactification G)
    (by rintro _ ⟨g, rfl⟩; exact ⟨pure g, fromUltrafilter_pure G g⟩)

/-- `fromUltrafilter G` is a closed map. -/
@[to_additive /-- `fromUltrafilter A` is a closed map. -/]
theorem isClosedMap_fromUltrafilter : IsClosedMap (fromUltrafilter G) :=
  (fromUltrafilter G).continuous.isClosedMap

/-- `fromUltrafilter G` is a topological quotient map realizing
`UniversalBohrCompactification G`. -/
@[to_additive /-- `fromUltrafilter A` is a topological quotient map. -/]
theorem isQuotientMap_fromUltrafilter : IsQuotientMap (fromUltrafilter G) :=
  (isClosedMap_fromUltrafilter G).isQuotientMap (fromUltrafilter G).continuous
    (surjective_fromUltrafilter G)

variable {G}

/-- Canonical left action `g • x = toUniversalBohrCompactification G g * x` on
`UniversalBohrCompactification G`. -/
@[to_additive /-- Canonical additive action
`a +ᵥ x = toAddUniversalBohrCompactification A a + x`. -/]
instance instMulAction : MulAction G (UniversalBohrCompactification G) where
  smul g x := toUniversalBohrCompactification G g * x
  one_smul x := by change toUniversalBohrCompactification G 1 * x = x; rw [map_one, one_mul]
  mul_smul g₁ g₂ x := by
    change toUniversalBohrCompactification G (g₁ * g₂) * x =
      toUniversalBohrCompactification G g₁ * (toUniversalBohrCompactification G g₂ * x)
    rw [map_mul, mul_assoc]

@[to_additive (attr := grind =)]
theorem smul_def (g : G) (x : UniversalBohrCompactification G) :
    g • x = toUniversalBohrCompactification G g * x := rfl

@[to_additive]
instance instContinuousSMul : ContinuousSMul G (UniversalBohrCompactification G) :=
  ⟨((map_continuous (toUniversalBohrCompactification G)).comp continuous_fst).mul continuous_snd⟩

variable (G) in
/-- The `G`-orbit of `1 : UniversalBohrCompactification G` is dense in
`UniversalBohrCompactification G`. -/
@[to_additive /-- The `A`-orbit of `0 : AddUniversalBohrCompactification A` is dense. -/]
theorem dense_orbit_one : Dense (MulAction.orbit G (1 : UniversalBohrCompactification G)) := by
  have horb :
      MulAction.orbit G (1 : UniversalBohrCompactification G) =
        range (toUniversalBohrCompactification G) := by
    ext x; simp [MulAction.mem_orbit_iff, smul_def]
  rw [horb]; exact denseRange_toUniversalBohrCompactification G

/-- Continuous Stone–Čech lift of left multiplication `h ↦ g * h`. -/
@[to_additive /-- Continuous Stone–Čech lift of left translation `b ↦ a + b`. -/]
def stoneCechLeftMul [ContinuousMul G] (g : G) : C(StoneCech G, StoneCech G) where
  toFun := stoneCechExtend (continuous_stoneCechUnit.comp
    ((continuous_const : Continuous fun _ : G ↦ g).mul continuous_id))
  continuous_toFun := continuous_stoneCechExtend
    (continuous_stoneCechUnit.comp
      ((continuous_const : Continuous fun _ : G ↦ g).mul continuous_id))

@[to_additive (attr := simp, grind =)]
theorem stoneCechLeftMul_stoneCechUnit [ContinuousMul G] (g h : G) :
    stoneCechLeftMul g (stoneCechUnit h) = stoneCechUnit (g * h) :=
  stoneCechExtend_stoneCechUnit
    (continuous_stoneCechUnit.comp
      ((continuous_const : Continuous fun _ : G ↦ g).mul continuous_id)) h

/-- Left-$G$-equivariance of `fromStoneCech G`. -/
@[to_additive /-- Left-$A$-equivariance of `fromStoneCech A`. -/]
theorem fromStoneCech_stoneCechLeftMul [ContinuousMul G] (g : G) (z : StoneCech G) :
    fromStoneCech G (stoneCechLeftMul g z) = g • fromStoneCech G z := by
  refine congr_fun (stoneCech_hom_ext
    ((fromStoneCech G).continuous.comp (stoneCechLeftMul g).continuous)
    (((continuous_const : Continuous fun _ : UniversalBohrCompactification G ↦
      toUniversalBohrCompactification G g).mul continuous_id).comp
        (fromStoneCech G).continuous) ?_) z
  ext h; simp [Function.comp_apply, map_mul]

/-- Left-$G$-equivariance of `fromUltrafilter G` along `Ultrafilter.map`. -/
@[to_additive /-- Left-$A$-equivariance of `fromUltrafilter A` along `Ultrafilter.map`. -/]
theorem fromUltrafilter_map_mul (g : G) (u : Ultrafilter G) :
    fromUltrafilter G (Ultrafilter.map (g * ·) u) = g • fromUltrafilter G u := by
  have hmap_eq : (Ultrafilter.map (g * ·) : Ultrafilter G → Ultrafilter G) =
      Ultrafilter.extend (fun h : G ↦ (pure (g * h) : Ultrafilter G)) := by
    symm; refine funext fun v ↦ ultrafilter_extend_eq_iff.mpr ?_
    have hcomp : ((Ultrafilter.map (fun h : G ↦ (pure (g * h) : Ultrafilter G)) v) :
        Filter (Ultrafilter G)) =
        Filter.map pure ((Ultrafilter.map (g * ·) v) : Filter G) := by
      rw [Ultrafilter.coe_map, Ultrafilter.coe_map, Filter.map_map]; rfl
    rw [hcomp]; exact Ultrafilter.tendsto_pure_self _
  have hmap_cont : Continuous (Ultrafilter.map (g * ·) : Ultrafilter G → Ultrafilter G) := by
    rw [hmap_eq]; exact continuous_ultrafilter_extend _
  refine congr_fun ((((fromUltrafilter G).continuous.comp hmap_cont).ext_on denseRange_pure
    (((continuous_const : Continuous fun _ : UniversalBohrCompactification G ↦
      toUniversalBohrCompactification G g).mul continuous_id).comp
      (fromUltrafilter G).continuous)) ?_) u
  rintro _ ⟨h, rfl⟩; simp [map_mul]

end StoneCechAndUltrafilter

end UniversalBohrCompactification

/-! ### Abelian Pontryagin Bidual Characterization and Bohr Topology Bridge -/

namespace UniversalBohrCompactification

/-- Precomposition with `toUniversalBohrCompactification G` identifies
`PontryaginDual (UniversalBohrCompactification G)` with `DiscreteGroup (PontryaginDual G)`. -/
@[expose]
def pontryaginDualEquiv (G : Type u) [Group G] [TopologicalSpace G] :
    PontryaginDual (UniversalBohrCompactification G) ≃ₜ*
      TopologicalGroup.DiscreteGroup (PontryaginDual G) :=
  { toMulEquiv := (liftMulEquiv G Circle).trans TopologicalGroup.DiscreteGroup.toDiscrete
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

@[simp, grind =]
theorem pontryaginDualEquiv_apply {G : Type u} [Group G] [TopologicalSpace G]
    (ψ : PontryaginDual (UniversalBohrCompactification G)) :
    TopologicalGroup.DiscreteGroup.ofDiscrete (pontryaginDualEquiv G ψ) =
      ψ.comp (toUniversalBohrCompactification G) := rfl

@[simp, grind =]
theorem pontryaginDualEquiv_symm_apply {G : Type u} [Group G] [TopologicalSpace G]
    (χ : TopologicalGroup.DiscreteGroup (PontryaginDual G)) :
    (pontryaginDualEquiv G).symm χ = lift (TopologicalGroup.DiscreteGroup.ofDiscrete χ) := rfl

/-- **Pontryagin Bidual Characterization of the Abelian Bohr Compactification**: for every
abelian group `G` equipped with a topology,
`UniversalBohrCompactification G ≃ₜ* PontryaginDual (DiscreteGroup (PontryaginDual G))`. -/
def equivPontryaginDualDiscrete (G : Type u) [CommGroup G] [TopologicalSpace G] :
    UniversalBohrCompactification G ≃ₜ*
      PontryaginDual (TopologicalGroup.DiscreteGroup (PontryaginDual G)) :=
  (_root_.PontryaginDual.compactEvalEquiv (UniversalBohrCompactification G)).trans
    (_root_.PontryaginDual.congr (pontryaginDualEquiv G))

@[simp, grind =]
theorem equivPontryaginDualDiscrete_toUniversalBohrCompactification
    {G : Type u} [CommGroup G] [TopologicalSpace G] (g : G) :
    equivPontryaginDualDiscrete G (toUniversalBohrCompactification G g) =
      PontryaginDual.evalDiscreteDual G g := by
  ext χ
  dsimp only [equivPontryaginDualDiscrete, ContinuousMulEquiv.trans_apply]
  rw [_root_.PontryaginDual.congr_apply, _root_.PontryaginDual.compactEvalEquiv_apply,
    PontryaginDual.evalDiscreteDual_apply, pontryaginDualEquiv_symm_apply]
  exact congrArg Subtype.val
    (lift_toUniversalBohrCompactification (TopologicalGroup.DiscreteGroup.ofDiscrete χ) g)

@[simp]
theorem equivPontryaginDualDiscrete_comp_toUniversalBohrCompactification
    (G : Type u) [CommGroup G] [TopologicalSpace G] :
    (equivPontryaginDualDiscrete G : UniversalBohrCompactification G →ₜ*
      PontryaginDual (TopologicalGroup.DiscreteGroup (PontryaginDual G))).comp
      (toUniversalBohrCompactification G) = PontryaginDual.evalDiscreteDual G :=
  ContinuousMonoidHom.ext equivPontryaginDualDiscrete_toUniversalBohrCompactification

end UniversalBohrCompactification

namespace AddUniversalBohrCompactification

/-- Precomposition identifies
`PontryaginDual (Multiplicative (AddUniversalBohrCompactification A))` with
`DiscreteGroup (PontryaginDual (Multiplicative A))`. -/
def pontryaginDualEquiv (A : Type u) [AddGroup A] [TopologicalSpace A] :
    PontryaginDual (Multiplicative (AddUniversalBohrCompactification A)) ≃ₜ*
      TopologicalGroup.DiscreteGroup (PontryaginDual (Multiplicative A)) :=
  (_root_.PontryaginDual.congr (multiplicativeAddUniversalBohrCompactificationEquiv A)).trans
    (UniversalBohrCompactification.pontryaginDualEquiv (Multiplicative A))

@[simp, grind =]
theorem pontryaginDualEquiv_apply {A : Type u} [AddGroup A] [TopologicalSpace A]
    (ψ : PontryaginDual (Multiplicative (AddUniversalBohrCompactification A)))
    (x : Multiplicative A) :
    TopologicalGroup.DiscreteGroup.ofDiscrete (pontryaginDualEquiv A ψ) x =
      ψ (Multiplicative.ofAdd (toAddUniversalBohrCompactification A (Multiplicative.toAdd x))) := by
  dsimp only [pontryaginDualEquiv, ContinuousMulEquiv.trans_apply]
  rw [UniversalBohrCompactification.pontryaginDualEquiv_apply]
  change (_root_.PontryaginDual.congr (multiplicativeAddUniversalBohrCompactificationEquiv A) ψ)
    (toUniversalBohrCompactification (Multiplicative A) x) = _
  rw [_root_.PontryaginDual.congr_apply,
    multiplicativeAddUniversalBohrCompactificationEquiv_symm_apply]

/-- Multiplicative Pontryagin bidual characterization of `AddUniversalBohrCompactification A`. -/
def equivPontryaginDualDiscrete (A : Type u) [AddCommGroup A] [TopologicalSpace A] :
    Multiplicative (AddUniversalBohrCompactification A) ≃ₜ*
      PontryaginDual (TopologicalGroup.DiscreteGroup (PontryaginDual (Multiplicative A))) :=
  (multiplicativeAddUniversalBohrCompactificationEquiv A).trans
    (UniversalBohrCompactification.equivPontryaginDualDiscrete (Multiplicative A))

@[simp, grind =]
theorem equivPontryaginDualDiscrete_toAddUniversalBohrCompactification
    {A : Type u} [AddCommGroup A] [TopologicalSpace A] (a : A) :
    equivPontryaginDualDiscrete A (Multiplicative.ofAdd (toAddUniversalBohrCompactification A a)) =
      PontryaginDual.evalDiscreteDual (Multiplicative A) (Multiplicative.ofAdd a) := by
  dsimp only [equivPontryaginDualDiscrete, ContinuousMulEquiv.trans_apply]
  rw [multiplicativeAddUniversalBohrCompactificationEquiv_apply,
    UniversalBohrCompactification.equivPontryaginDualDiscrete_toUniversalBohrCompactification]

/-- Additive Pontryagin bidual characterization of `AddUniversalBohrCompactification A`. -/
@[expose]
def addEquivPontryaginDualDiscrete (A : Type u) [AddCommGroup A] [TopologicalSpace A] :
    AddUniversalBohrCompactification A ≃ₜ+
      Additive (PontryaginDual
        (TopologicalGroup.DiscreteGroup (PontryaginDual (Multiplicative A)))) :=
  ContinuousMulEquiv.multiplicativeEquiv (equivPontryaginDualDiscrete A)

@[simp, grind =]
theorem addEquivPontryaginDualDiscrete_toAddUniversalBohrCompactification
    {A : Type u} [AddCommGroup A] [TopologicalSpace A] (a : A) :
    Additive.toMul (addEquivPontryaginDualDiscrete A (toAddUniversalBohrCompactification A a)) =
      PontryaginDual.evalDiscreteDual (Multiplicative A) (Multiplicative.ofAdd a) :=
  equivPontryaginDualDiscrete_toAddUniversalBohrCompactification a

/-- **Bridge to `BohrTopology`**: for any discrete abelian topological additive group `A`,
`AddUniversalBohrCompactification A ≃ₜ+ AddRaikovCompletion (Bohr A)`. -/
@[expose]
def equivAddRaikovCompletionBohr (A : Type u) [AddCommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] : AddUniversalBohrCompactification A ≃ₜ+ AddRaikovCompletion (Bohr A) :=
  let j : A →ₜ+ Bohr A := ⟨Bohr.toBohr.toAddMonoidHom, continuous_of_discreteTopology⟩
  let fwd : AddUniversalBohrCompactification A →ₜ+ AddRaikovCompletion (Bohr A) :=
    lift ((AddRaikovCompletion.coeHom (Bohr A)).comp j)
  let toBHom : A →+ AddUniversalBohrCompactification A :=
    (toAddUniversalBohrCompactification A).toAddMonoidHom
  let bohrToB : Bohr A →ₜ+ AddUniversalBohrCompactification A := Bohr.liftOfIsPrecompact toBHom
  let bwd : AddRaikovCompletion (Bohr A) →ₜ+ AddUniversalBohrCompactification A :=
    AddRaikovCompletion.extend bohrToB
  have hleft : ∀ x : AddUniversalBohrCompactification A, bwd (fwd x) = x :=
    DFunLike.congr_fun
      (hom_ext fun a ↦ by
        change bwd (fwd (toAddUniversalBohrCompactification A a)) =
          toAddUniversalBohrCompactification A a
        rw [lift_toAddUniversalBohrCompactification]
        change bwd (AddRaikovCompletion.coeHom (Bohr A) (Bohr.toBohr a)) = _
        rw [AddRaikovCompletion.extend_coeHom]
        exact Bohr.liftOfIsPrecompact_apply toBHom (Bohr.toBohr a) :
        bwd.comp fwd = ContinuousAddMonoidHom.id _)
  have hright : ∀ y : AddRaikovCompletion (Bohr A), fwd (bwd y) = y :=
    congr_fun <| AddRaikovCompletion.ext
      ((map_continuous fwd).comp (map_continuous bwd)) continuous_id fun x ↦ by
        rw [AddRaikovCompletion.extend_coeHom,
          show bohrToB x = toAddUniversalBohrCompactification A (Bohr.ofBohr x) from
            Bohr.liftOfIsPrecompact_apply toBHom x, lift_toAddUniversalBohrCompactification]
        change AddRaikovCompletion.coeHom (Bohr A) (Bohr.toBohr (Bohr.ofBohr x)) = _
        rw [Bohr.toBohr_ofBohr]
  { toFun := fwd, invFun := bwd, left_inv := hleft, right_inv := hright,
    map_add' := map_add fwd, continuous_toFun := map_continuous fwd,
    continuous_invFun := map_continuous bwd }

@[simp, grind =]
theorem equivAddRaikovCompletionBohr_toAddUniversalBohrCompactification
    {A : Type u} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] (a : A) :
    equivAddRaikovCompletionBohr A (toAddUniversalBohrCompactification A a) =
      AddRaikovCompletion.coeHom (Bohr A) (Bohr.toBohr a) :=
  lift_toAddUniversalBohrCompactification _ a

end AddUniversalBohrCompactification

/-! ### Concrete Positive and Negative Witnesses -/

namespace UniversalBohrCompactification

/-- Positive witness: `toUniversalBohrCompactification Circle` is a homeomorphism. -/
theorem isHomeomorph_toUniversalBohrCompactification_circle :
    IsHomeomorph (toUniversalBohrCompactification Circle) :=
  (equivOfCompact Circle).symm.toHomeomorph.isHomeomorph

/-- Positive witness: `UniversalBohrCompactification Circle` is nontrivial. -/
instance nontrivial_circle : Nontrivial (UniversalBohrCompactification Circle) :=
  (equivOfCompact Circle).symm.injective.nontrivial

/-- Non-abelian witness: `UniversalBohrCompactification (DiscreteGroup (Equiv.Perm (Fin 3)))` is
non-commutative. -/
theorem exists_mul_ne_comm_perm_fin_three :
    ∃ x y : UniversalBohrCompactification (TopologicalGroup.DiscreteGroup (Equiv.Perm (Fin 3))),
      x * y ≠ y * x := by
  let σ := TopologicalGroup.DiscreteGroup.toDiscrete (Equiv.swap (0 : Fin 3) 1)
  let τ := TopologicalGroup.DiscreteGroup.toDiscrete (Equiv.swap (1 : Fin 3) 2)
  have hne : σ * τ ≠ τ * σ := fun h ↦ by
    have h0 := Equiv.Perm.ext_iff.mp (congrArg TopologicalGroup.DiscreteGroup.ofDiscrete h) 0
    have hlhs : ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0) = 1 := by
      decide
    have hrhs : ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0) = 2 := by
      decide
    change (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 =
      (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0 at h0
    rw [hlhs, hrhs] at h0; exact absurd h0 (by decide)
  refine ⟨toUniversalBohrCompactification _ σ, toUniversalBohrCompactification _ τ, fun h ↦ hne ?_⟩
  rw [← _root_.map_mul (toUniversalBohrCompactification _) σ τ,
    ← _root_.map_mul (toUniversalBohrCompactification _) τ σ] at h
  change (equivOfCompact _).symm (σ * τ) = (equivOfCompact _).symm (τ * σ) at h
  exact (equivOfCompact _).symm.injective h

end UniversalBohrCompactification

namespace AddUniversalBohrCompactification

/-- For discrete `ℤ`, `toAddUniversalBohrCompactification ℤ` is injective. -/
theorem injective_toAddUniversalBohrCompactification_int :
    Injective (toAddUniversalBohrCompactification ℤ) := by
  intro m n hmn; by_contra hne
  obtain ⟨χ, hχ⟩ := AddCommGroup.exists_addMonoidHom_unitAddCircle_apply_ne hne
  have hEq := congrArg (lift (⟨χ, continuous_of_discreteTopology⟩ : ℤ →ₜ+ UnitAddCircle)) hmn
  rw [lift_toAddUniversalBohrCompactification, lift_toAddUniversalBohrCompactification] at hEq
  exact hχ hEq

/-- Positive witness: `AddUniversalBohrCompactification ℤ` is nontrivial. -/
instance nontrivial_int : Nontrivial (AddUniversalBohrCompactification ℤ) :=
  injective_toAddUniversalBohrCompactification_int.nontrivial

/-- Negative witness: `toAddUniversalBohrCompactification ℤ` is not topology-inducing. -/
theorem not_isInducing_toAddUniversalBohrCompactification_int :
    ¬ IsInducing (toAddUniversalBohrCompactification ℤ) := fun hind ↦
  TopologicalAddGroup.not_isPrecompact_int <|
    TopologicalAddGroup.IsPrecompact.of_isInducing (toAddUniversalBohrCompactification ℤ) hind
      (TopologicalAddGroup.IsPrecompact.of_compactSpace _)

/-- For Euclidean `ℝ`, `toAddUniversalBohrCompactification ℝ` is injective (with dense range). -/
theorem injective_toAddUniversalBohrCompactification_real :
    Injective (toAddUniversalBohrCompactification ℝ) := by
  intro x y hxy; by_contra hne
  let δ : ℝ := x - y
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hne
  let qHom : ℝ →ₜ+ UnitAddCircle := ⟨QuotientAddGroup.mk' _, QuotientAddGroup.continuous_mk⟩
  let sHom : ℝ →ₜ+ ℝ :=
    { toFun := fun t ↦ t / (2 * δ), map_zero' := by simp
      map_add' := fun a b ↦ add_div a b (2 * δ), continuous_toFun := continuous_id.div_const _ }
  let χ : ℝ →ₜ+ UnitAddCircle := qHom.comp sHom
  have hEq := congrArg (lift χ) hxy
  rw [lift_toAddUniversalBohrCompactification, lift_toAddUniversalBohrCompactification] at hEq
  have hsub : χ (x - y) = 0 := by rw [map_sub, hEq, sub_self]
  have hval : χ (x - y) = ((1 / 2 : ℝ) : UnitAddCircle) := by
    change (((x - y) / (2 * δ) : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle)
    congr 1; change δ / (2 * δ) = 1 / 2; field_simp [hδ]
  rw [hval, AddCircle.coe_eq_zero_iff] at hsub
  rcases hsub with ⟨k, hk⟩
  simp only [zsmul_eq_mul, mul_one] at hk
  have hk0 : (0 : ℤ) < k := by exact_mod_cast (hk.symm ▸ (by norm_num : (0 : ℝ) < 1 / 2))
  have hk1 : k < (1 : ℤ) := by exact_mod_cast (hk.symm ▸ (by norm_num : (1 / 2 : ℝ) < 1))
  omega

/-- Positive witness: `AddUniversalBohrCompactification ℝ` is nontrivial. -/
instance nontrivial_real : Nontrivial (AddUniversalBohrCompactification ℝ) :=
  injective_toAddUniversalBohrCompactification_real.nontrivial

/-- Negative witness: `toAddUniversalBohrCompactification ℝ` is not topology-inducing. -/
theorem not_isInducing_toAddUniversalBohrCompactification_real :
    ¬ IsInducing (toAddUniversalBohrCompactification ℝ) := fun hind ↦
  TopologicalAddGroup.not_isPrecompact_real <|
    TopologicalAddGroup.IsPrecompact.of_isInducing (toAddUniversalBohrCompactification ℝ) hind
      (TopologicalAddGroup.IsPrecompact.of_compactSpace _)

end AddUniversalBohrCompactification

end PaperLib

end
