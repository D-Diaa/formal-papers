module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Basic
public import PaperLib.GroupTheory.GroupAction.GeneralizedCrossedModule.CoveringLifting

import Mathlib.Topology.Homotopy.Lifting

/-!
# Self-Acting Topological Groups and Path-Homotopy Generalized Crossed Modules

This module develops the theory of **self-acting topological groups**
(`PaperLib.IsSelfActingTopologicalGroup`) following Aytekin Arıcı–Şahan (2022): the multiplicative
group with left self-action $\pi(X)$ of endpoint-fixing homotopy classes of paths in a self-acting
topological group $X$ (`PaperLib.PathHomotopyGroup.Carrier X`), the ideal $\mathcal{P}(X, 1)$ of
path classes starting at the identity (`PaperLib.PathHomotopyGroup.basedSubgroup X`), the
associated aspherical generalized crossed module, and the induced covering morphism of generalized
crossed modules from any equivariant covering homomorphism $p : Y \to X$ of self-acting topological
groups, all under standard Lean axioms.

We use genuine Mathlib topological-group and covering-space carriers (`IsTopologicalGroup`,
`Continuous`, `ContinuousMap.HomotopicRel`, `IsCoveringMap`, `IsCoveringMap.liftPath`,
`IsCoveringMap.homotopicRel_iff_comp`).

## Main definitions

* `PaperLib.IsSelfActingTopologicalGroup`,
  `PaperLib.IsSelfActingTopologicalGroup.instDiscrete`,
  `PaperLib.IsSelfActingTopologicalGroup.instIsSubobject`,
  `PaperLib.PathHomotopyGroup.pathSetoid`, `PaperLib.PathHomotopyGroup.Carrier`,
  `PaperLib.PathHomotopyGroup.mk`, `PaperLib.PathHomotopyGroup.evalZero`,
  `PaperLib.PathHomotopyGroup.evalOne`.
* `PaperLib.PathHomotopyGroup.pathMul`, `PaperLib.PathHomotopyGroup.pathOne`,
  `PaperLib.PathHomotopyGroup.pathInv`, `PaperLib.PathHomotopyGroup.instGroup`,
  `PaperLib.PathHomotopyGroup.evalZeroHom`, `PaperLib.PathHomotopyGroup.evalOneHom`,
  `PaperLib.PathHomotopyGroup.basedSubgroup`.
* `PaperLib.PathHomotopyGroup.pathSelfAct`, `PaperLib.PathHomotopyGroup.instMulGroupWithAction`,
  `PaperLib.PathHomotopyGroup.evalZeroGwaHom`,
  `PaperLib.PathHomotopyGroup.isIdeal_basedSubgroup`.
* `PaperLib.PathHomotopyGroup.map`, `PaperLib.PathHomotopyGroup.mapBased`,
  `PaperLib.PathHomotopyGroup.basedCoveringHom`.

## Main results

* `PaperLib.IsSelfActingTopologicalGroup.ofConj`,
  `PaperLib.IsSelfActingTopologicalGroup.ofTrivial`,
  `PaperLib.IsSelfActingTopologicalGroup.ofContinuousMulEquiv`.
* `PaperLib.PathHomotopyGroup.mk_eq_mk_iff`, `PaperLib.PathHomotopyGroup.evalZero_mk`,
  `PaperLib.PathHomotopyGroup.evalOne_mk`, `PaperLib.PathHomotopyGroup.homotopicRel_pathMul`,
  `PaperLib.PathHomotopyGroup.homotopicRel_pathInv`,
  `PaperLib.PathHomotopyGroup.mem_basedSubgroup_iff`,
  `PaperLib.PathHomotopyGroup.homotopicRel_pathSelfAct`,
  `PaperLib.PathHomotopyGroup.selfAct_mk`.
* `PaperLib.PathHomotopyGroup.isGeneralizedCrossedModule_basedSubtype`,
  `PaperLib.PathHomotopyGroup.isAspherical_basedSubtype`,
  `PaperLib.PathHomotopyGroup.map_mk`, `PaperLib.PathHomotopyGroup.coe_mapBased`,
  `PaperLib.PathHomotopyGroup.isCovering_basedCoveringHom`.

## References

* G. Aytekin Arıcı and T. Şahan (2022), *Coverings and liftings of generalized crossed modules*,
  Categ. Gen. Algebr. Struct. Appl. **17** (1), 117–140, doi:10.52547/cgasa.2022.102491.
* M. Yavari and A. Salemkar (2018), *The category of generalized crossed modules*, Categ. Gen.
  Algebr. Struct. Appl. **10** (1), 157–171, doi:10.29252/cgasa.10.1.157.
* A. Hatcher (2002), *Algebraic Topology*, Cambridge University Press, ISBN 0-521-79540-0.
* A. Arhangel'skii and M. Tkachenko (2008), *Topological Groups and Related Structures*, Atlantis
  Stud. Math. **1**, Atlantis Press / World Scientific, doi:10.2991/978-94-91216-35-0,
  ISBN 9789491216350.
* R. Brown, P. J. Higgins, and R. Sivera (2011), *Nonabelian Algebraic Topology*, EMS Tracts Math.
  **15**, European Mathematical Society, doi:10.4171/083, ISBN 9783037190838.

## Tags

self-acting topological group, path homotopy, covering space, generalized crossed module
-/

public section

namespace PaperLib

open unitInterval

/-! ### 1. Self-Acting Topological Groups -/

/-- A *self-acting topological group* (Aytekin Arıcı–Şahan, 2022) is a topological group `X`
equipped with a `MulGroupWithAction X` structure whose self-action `X × X → X` is continuous. -/
class IsSelfActingTopologicalGroup (X : Type*) [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] [MulGroupWithAction X] : Prop where
  /-- Continuity of the self-action `(x, y) ↦ {}^x y` on `X × X`. -/
  continuous_selfAct : Continuous (fun p : X × X ↦ MulGroupWithAction.selfAct p.1 p.2)

namespace IsSelfActingTopologicalGroup

/-- Any discrete topological group with any `MulGroupWithAction` structure is a self-acting
topological group. -/
instance instDiscrete (X : Type*) [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [MulGroupWithAction X] [DiscreteTopology X] : IsSelfActingTopologicalGroup X :=
  ⟨continuous_of_discreteTopology⟩

/-- Any subobject of a self-acting topological group, equipped with the subspace topology, is a
self-acting topological group. -/
instance instIsSubobject {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [MulGroupWithAction X] [IsSelfActingTopologicalGroup X] (H : Subgroup X)
    [MulGroupWithAction.IsSubobject H] : IsSelfActingTopologicalGroup H where
  continuous_selfAct := by
    rw [Topology.IsInducing.subtypeVal.continuous_iff]
    exact continuous_selfAct.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))

/-- Transfer continuity of the self-action along an equivariant continuous group isomorphism
`f : X ≃ₜ* Y`. -/
theorem ofContinuousMulEquiv {X Y : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [MulGroupWithAction X] [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    [MulGroupWithAction Y] (f : X ≃ₜ* Y)
    (hf : ∀ x₁ x₂ : X, f (MulGroupWithAction.selfAct x₁ x₂) =
      MulGroupWithAction.selfAct (f x₁) (f x₂))
    [IsSelfActingTopologicalGroup X] : IsSelfActingTopologicalGroup Y := by
  refine ⟨?_⟩
  have hcont : Continuous (fun p : Y × Y ↦ f (MulGroupWithAction.selfAct (f.symm p.1)
      (f.symm p.2))) :=
    f.continuous_toFun.comp (continuous_selfAct.comp
      ((f.continuous_invFun.comp continuous_fst).prodMk
        (f.continuous_invFun.comp continuous_snd)))
  refine hcont.congr fun p ↦ ?_
  rw [hf, f.apply_symm_apply, f.apply_symm_apply]

/-- Any topological group with conjugation self-action is a self-acting topological group. -/
theorem ofConj (X : Type*) [Group X] [TopologicalSpace X] [IsTopologicalGroup X] :
    @IsSelfActingTopologicalGroup X _ _ _ (MulGroupWithAction.conj X) :=
  @IsSelfActingTopologicalGroup.mk X _ _ _ (MulGroupWithAction.conj X)
    (by
      change Continuous (fun p : X × X ↦ p.1 * p.2 * p.1⁻¹)
      fun_prop)

/-- Any topological group with trivial self-action is a self-acting topological group. -/
theorem ofTrivial (X : Type*) [Group X] [TopologicalSpace X] [IsTopologicalGroup X] :
    @IsSelfActingTopologicalGroup X _ _ _ (MulGroupWithAction.trivial X) :=
  @IsSelfActingTopologicalGroup.mk X _ _ _ (MulGroupWithAction.trivial X) continuous_snd

end IsSelfActingTopologicalGroup

/-! ### 2. The Group with Action $\pi(X)$ of Path Homotopy Classes -/

namespace PathHomotopyGroup

section SetoidAndGroup

variable (X : Type*) [TopologicalSpace X]

/-- Endpoint-fixing homotopy relation on continuous paths `C(I, X)`. -/
@[expose]
def pathSetoid : Setoid C(I, X) where
  r α β := α.HomotopicRel β ({0, 1} : Set I)
  iseqv :=
    ⟨fun α ↦ ContinuousMap.HomotopicRel.refl α,
     fun h ↦ h.symm,
     fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- The type $\pi(X)$ of homotopy classes (relative to `{0, 1}`) of all continuous paths in `X`. -/
@[expose]
def Carrier : Type _ := Quotient (pathSetoid X)

variable {X}

/-- Quotient map sending a continuous path `α : C(I, X)` to its homotopy class `[α] ∈ π(X)`. -/
@[expose]
def mk (α : C(I, X)) : Carrier X := Quotient.mk (pathSetoid X) α

/-- Equality criterion in `PathHomotopyGroup.Carrier X`. -/
theorem mk_eq_mk_iff {α β : C(I, X)} :
    mk α = mk β ↔ α.HomotopicRel β ({0, 1} : Set I) :=
  Quotient.eq

/-- Initial-point evaluation `[α] ↦ α 0` is well-defined on `π(X)`. -/
@[expose]
def evalZero : Carrier X → X :=
  Quotient.lift (fun α : C(I, X) ↦ α 0) fun α β h ↦ by
    obtain ⟨H⟩ := h
    have h0 : H (1, 0) = α 0 := H.eq_fst 1 (Or.inl rfl)
    have h1 : H (1, 0) = β 0 := H.apply_one 0
    exact h0.symm.trans h1

/-- Initial-point evaluation of a path class `[α]`. -/
@[simp, grind =]
theorem evalZero_mk (α : C(I, X)) : evalZero (mk α) = α 0 := rfl

/-- Final-point evaluation `[α] ↦ α 1` is well-defined on `π(X)`. -/
@[expose]
def evalOne : Carrier X → X :=
  Quotient.lift (fun α : C(I, X) ↦ α 1) fun α β h ↦ by
    obtain ⟨H⟩ := h
    have h0 : H (1, 1) = α 1 := H.eq_fst 1 (Or.inr rfl)
    have h1 : H (1, 1) = β 1 := H.apply_one 1
    exact h0.symm.trans h1

/-- Final-point evaluation of a path class `[α]`. -/
@[simp, grind =]
theorem evalOne_mk (α : C(I, X)) : evalOne (mk α) = α 1 := rfl

end SetoidAndGroup

section TopologicalGroup

variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]

/-- Pointwise multiplication of continuous paths in a topological group. -/
@[expose]
def pathMul (α β : C(I, X)) : C(I, X) :=
  ⟨fun t ↦ α t * β t, α.continuous.mul β.continuous⟩

omit [IsTopologicalGroup X] in
/-- Constant identity path in a topological group. -/
@[expose]
def pathOne : C(I, X) :=
  ContinuousMap.const I (1 : X)

/-- Pointwise inverse of a continuous path in a topological group. -/
@[expose]
def pathInv (α : C(I, X)) : C(I, X) :=
  ⟨fun t ↦ (α t)⁻¹, α.continuous.inv⟩

/-- Pointwise multiplication evaluated at `t ∈ I`. -/
@[simp, grind =]
theorem pathMul_apply (α β : C(I, X)) (t : I) : pathMul α β t = α t * β t := rfl

omit [IsTopologicalGroup X] in
/-- Constant identity path evaluated at `t ∈ I`. -/
@[simp, grind =]
theorem pathOne_apply (t : I) : (pathOne (X := X)) t = 1 := rfl

/-- Pointwise inverse path evaluated at `t ∈ I`. -/
@[simp, grind =]
theorem pathInv_apply (α : C(I, X)) (t : I) : pathInv α t = (α t)⁻¹ := rfl

/-- Endpoint-fixing homotopies are preserved by pointwise multiplication of paths. -/
theorem homotopicRel_pathMul {α α' β β' : C(I, X)}
    (hα : α.HomotopicRel α' ({0, 1} : Set I)) (hβ : β.HomotopicRel β' ({0, 1} : Set I)) :
    (pathMul α β).HomotopicRel (pathMul α' β') ({0, 1} : Set I) := by
  obtain ⟨F⟩ := hα
  obtain ⟨G⟩ := hβ
  refine ⟨⟨⟨⟨fun p ↦ F p * G p, F.continuous.mul G.continuous⟩, ?_, ?_⟩, ?_⟩⟩
  · intro t; exact congrArg₂ (· * ·) (F.apply_zero t) (G.apply_zero t)
  · intro t; exact congrArg₂ (· * ·) (F.apply_one t) (G.apply_one t)
  · intro s t ht; exact congrArg₂ (· * ·) (F.prop s t ht) (G.prop s t ht)

/-- Endpoint-fixing homotopies are preserved by pointwise inversion of paths. -/
theorem homotopicRel_pathInv {α α' : C(I, X)}
    (hα : α.HomotopicRel α' ({0, 1} : Set I)) :
    (pathInv α).HomotopicRel (pathInv α') ({0, 1} : Set I) := by
  obtain ⟨F⟩ := hα
  refine ⟨⟨⟨⟨fun p ↦ (F p)⁻¹, F.continuous.inv⟩, ?_, ?_⟩, ?_⟩⟩
  · intro t; exact congrArg (·⁻¹) (F.apply_zero t)
  · intro t; exact congrArg (·⁻¹) (F.apply_one t)
  · intro s t ht; exact congrArg (·⁻¹) (F.prop s t ht)

/-- Group structure on `π(X)` induced by pointwise multiplication of paths in `X`. -/
instance instGroup : Group (Carrier X) where
  mul := Quotient.lift₂ (fun α β ↦ mk (pathMul α β)) fun _ _ _ _ h₁ h₂ ↦
    Quotient.sound (homotopicRel_pathMul h₁ h₂)
  one := mk pathOne
  inv := Quotient.lift (fun α ↦ mk (pathInv α)) fun _ _ h ↦
    Quotient.sound (homotopicRel_pathInv h)
  mul_assoc := Quotient.ind fun α ↦ Quotient.ind fun β ↦ Quotient.ind fun γ ↦
    congrArg mk (ContinuousMap.ext fun t ↦ mul_assoc (α t) (β t) (γ t))
  one_mul := Quotient.ind fun α ↦
    congrArg mk (ContinuousMap.ext fun t ↦ one_mul (α t))
  mul_one := Quotient.ind fun α ↦
    congrArg mk (ContinuousMap.ext fun t ↦ mul_one (α t))
  inv_mul_cancel := Quotient.ind fun α ↦
    congrArg mk (ContinuousMap.ext fun t ↦ inv_mul_cancel (α t))

/-- Multiplication of path homotopy classes. -/
@[simp, grind =]
theorem mk_mul (α β : C(I, X)) : mk α * mk β = mk (pathMul α β) := rfl

/-- Identity element of `π(X)` as the constant identity path class. -/
@[simp]
theorem mk_one : (1 : Carrier X) = mk pathOne := rfl

/-- Inversion of a path homotopy class. -/
@[simp, grind =]
theorem mk_inv (α : C(I, X)) : (mk α)⁻¹ = mk (pathInv α) := rfl

/-- Initial-point evaluation `[α] ↦ α 0` as a group homomorphism `π(X) →* X`. -/
@[expose]
def evalZeroHom : Carrier X →* X where
  toFun := evalZero
  map_one' := by simp [evalZero, mk, pathOne]
  map_mul' := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ rfl

/-- Initial-point evaluation homomorphism on a path class `[α]`. -/
@[simp, grind =]
theorem evalZeroHom_mk (α : C(I, X)) : evalZeroHom (mk α) = α 0 := rfl

/-- Final-point evaluation `[α] ↦ α 1` as a group homomorphism `π(X) →* X`. -/
@[expose]
def evalOneHom : Carrier X →* X where
  toFun := evalOne
  map_one' := by simp [evalOne, mk, pathOne]
  map_mul' := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ rfl

/-- Final-point evaluation homomorphism on a path class `[α]`. -/
@[simp, grind =]
theorem evalOneHom_mk (α : C(I, X)) : evalOneHom (mk α) = α 1 := rfl

variable (X) in
/-- The subgroup $\mathcal{P}(X, 1)$ of homotopy classes of paths starting at the identity `1 : X`,
equal to `evalZeroHom.ker`. -/
@[expose]
def basedSubgroup : Subgroup (Carrier X) :=
  evalZeroHom.ker

/-- Membership characterization for `basedSubgroup X`. -/
@[simp, grind =]
theorem mem_basedSubgroup_iff (x : Carrier X) : x ∈ basedSubgroup X ↔ evalZero x = 1 :=
  Iff.rfl

end TopologicalGroup

/-! ### 3. Self-Action on $\pi(X)$ and the Ideal $\mathcal{P}(X, 1)$ -/

section SelfActing

variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
  [MulGroupWithAction X] [IsSelfActingTopologicalGroup X]

/-- Pointwise self-action of continuous paths `({}^α β)(t) = {}^{α(t)} (β(t))`. -/
@[expose]
def pathSelfAct (α β : C(I, X)) : C(I, X) :=
  ⟨fun t ↦ MulGroupWithAction.selfAct (α t) (β t),
   IsSelfActingTopologicalGroup.continuous_selfAct.comp (α.continuous.prodMk β.continuous)⟩

/-- Pointwise self-action evaluated at `t ∈ I`. -/
@[simp, grind =]
theorem pathSelfAct_apply (α β : C(I, X)) (t : I) :
    pathSelfAct α β t = MulGroupWithAction.selfAct (α t) (β t) := rfl

/-- Pointwise self-action respects endpoint-fixing homotopies. -/
theorem homotopicRel_pathSelfAct {α α' β β' : C(I, X)}
    (hα : α.HomotopicRel α' ({0, 1} : Set I)) (hβ : β.HomotopicRel β' ({0, 1} : Set I)) :
    (pathSelfAct α β).HomotopicRel (pathSelfAct α' β') ({0, 1} : Set I) := by
  obtain ⟨F⟩ := hα
  obtain ⟨G⟩ := hβ
  refine ⟨⟨⟨⟨fun p ↦ MulGroupWithAction.selfAct (F p) (G p),
    IsSelfActingTopologicalGroup.continuous_selfAct.comp (F.continuous.prodMk G.continuous)⟩,
    ?_, ?_⟩, ?_⟩⟩
  · intro t; exact congrArg₂ MulGroupWithAction.selfAct (F.apply_zero t) (G.apply_zero t)
  · intro t; exact congrArg₂ MulGroupWithAction.selfAct (F.apply_one t) (G.apply_one t)
  · intro s t ht; exact congrArg₂ MulGroupWithAction.selfAct (F.prop s t ht) (G.prop s t ht)

/-- For any self-acting topological group `X`, the path-homotopy group `π(X)` is a
multiplicative group with left self-action under `${}^{[α]} [β] = [{}^α β]`. -/
instance instMulGroupWithAction : MulGroupWithAction (Carrier X) where
  selfAct := Quotient.lift₂ (fun α β ↦ mk (pathSelfAct α β)) fun _ _ _ _ h₁ h₂ ↦
    Quotient.sound (homotopicRel_pathSelfAct h₁ h₂)
  one_selfAct := Quotient.ind fun α ↦
    congrArg mk (ContinuousMap.ext fun t ↦ MulGroupWithAction.one_selfAct (α t))
  mul_selfAct := Quotient.ind fun α ↦ Quotient.ind fun β ↦ Quotient.ind fun γ ↦
    congrArg mk (ContinuousMap.ext fun t ↦ MulGroupWithAction.mul_selfAct (α t) (β t) (γ t))
  selfAct_mul := Quotient.ind fun α ↦ Quotient.ind fun β ↦ Quotient.ind fun γ ↦
    congrArg mk (ContinuousMap.ext fun t ↦ MulGroupWithAction.selfAct_mul (α t) (β t) (γ t))
  selfAct_one := Quotient.ind fun α ↦
    congrArg mk (ContinuousMap.ext fun t ↦ MulGroupWithAction.selfAct_one (α t))

/-- Evaluation of the self-action on path homotopy classes. -/
@[simp, grind =]
theorem selfAct_mk (α β : C(I, X)) :
    MulGroupWithAction.selfAct (mk α) (mk β) = mk (pathSelfAct α β) := rfl

/-- Initial-point evaluation `evalZeroHom : π(X) → X` is a morphism in `Gr•`. -/
@[expose]
def evalZeroGwaHom : MulGroupWithActionHom (Carrier X) X where
  toMonoidHom := evalZeroHom
  map_selfAct' := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ rfl

/-- For any self-acting topological group `X`, the subgroup $\mathcal{P}(X, 1)$ of paths starting
at `1` is an ideal of $\pi(X)$ in $\mathsf{Gr}^\bullet$. -/
instance isIdeal_basedSubgroup : MulGroupWithAction.IsIdeal (basedSubgroup X) :=
  MulGroupWithAction.IsIdeal.ker evalZeroGwaHom

/-- For any self-acting topological group `X`, the inclusion
$(\mathcal{P}(X, 1), \pi(X), i)$ is an aspherical generalized crossed module. -/
theorem isGeneralizedCrossedModule_basedSubtype :
    @IsGeneralizedCrossedModule (basedSubgroup X) (Carrier X) _ _ _ _
      (MulGroupWithAction.IsSelfActInvariant.instMulDistribMulAction (basedSubgroup X))
      (basedSubgroup X).subtype :=
  MulGroupWithAction.IsSelfActInvariant.isGeneralizedCrossedModule_subtype (basedSubgroup X)

omit [MulGroupWithAction X] [IsSelfActingTopologicalGroup X] in
/-- $(\mathcal{P}(X, 1), \pi(X), i)$ is aspherical. -/
theorem isAspherical_basedSubtype :
    IsGeneralizedCrossedModule.IsAspherical (basedSubgroup X).subtype :=
  (IsGeneralizedCrossedModule.isAspherical_iff_injective (basedSubgroup X).subtype).mpr
    Subtype.val_injective

end SelfActing

/-! ### 4. Functoriality and Covering Morphisms from Covering Homomorphisms -/

section CoveringMorphisms

variable {Y X : Type*}
  [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
  [MulGroupWithAction Y] [IsSelfActingTopologicalGroup Y]
  [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
  [MulGroupWithAction X] [IsSelfActingTopologicalGroup X]

/-- Induced morphism `p* : π(Y) → π(X)` in `Gr•` for any continuous
`MulGroupWithActionHom` `p`. -/
@[expose]
def map (p : MulGroupWithActionHom Y X) (hp : Continuous p) :
    MulGroupWithActionHom (Carrier Y) (Carrier X) where
  toFun := Quotient.lift (fun α : C(I, Y) ↦ mk ((ContinuousMap.mk p hp).comp α)) fun _ _ h ↦
    Quotient.sound (h.map fun H ↦ H.compContinuousMap (ContinuousMap.mk p hp))
  map_one' := congrArg mk (ContinuousMap.ext fun _ ↦ map_one p)
  map_mul' := Quotient.ind fun α ↦ Quotient.ind fun β ↦
    congrArg mk (ContinuousMap.ext fun t ↦ map_mul p (α t) (β t))
  map_selfAct' := Quotient.ind fun α ↦ Quotient.ind fun β ↦
    congrArg mk (ContinuousMap.ext fun t ↦ p.map_selfAct (α t) (β t))

/-- Evaluation of `PathHomotopyGroup.map` on a path class `[α]`. -/
@[simp, grind =]
theorem map_mk (p : MulGroupWithActionHom Y X) (hp : Continuous p) (α : C(I, Y)) :
    map p hp (mk α) = mk ((ContinuousMap.mk p hp).comp α) := rfl

/-- Restriction of `p*` to `basedSubgroup Y →* basedSubgroup X`. -/
@[expose]
def mapBased (p : MulGroupWithActionHom Y X) (hp : Continuous p) :
    basedSubgroup Y →* basedSubgroup X where
  toFun x := ⟨map p hp x.1, by
    rcases Quotient.exists_rep x.1 with ⟨α, hα⟩
    have hmk : x.1 = mk α := hα.symm
    have h0 : α 0 = 1 := by
      have hx : evalZero x.1 = 1 := x.2
      rw [hmk] at hx
      exact hx
    rw [mem_basedSubgroup_iff, hmk, map_mk, evalZero_mk, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, h0, map_one]⟩
  map_one' := Subtype.ext (map_one (map p hp))
  map_mul' x y := Subtype.ext (map_mul (map p hp) x.1 y.1)

/-- Coercion of `PathHomotopyGroup.mapBased` agrees with `PathHomotopyGroup.map`. -/
@[simp, grind =]
theorem coe_mapBased (p : MulGroupWithActionHom Y X) (hp : Continuous p)
    (x : basedSubgroup Y) :
    ((mapBased p hp x : basedSubgroup X) : Carrier X) = map p hp x.1 := rfl

/-- The morphism `⟨p*|_{\mathcal{P}(Y, 1)}, p*⟩ : (\mathcal{P}(Y, 1), π(Y), ĩ) →
(\mathcal{P}(X, 1), π(X), i)` of generalized crossed modules induced by a continuous
`MulGroupWithActionHom` `p : Y → X`. -/
@[expose]
def basedCoveringHom (p : MulGroupWithActionHom Y X) (hp : Continuous p) :
    @GeneralizedCrossedModuleHom (basedSubgroup Y) (Carrier Y) (basedSubgroup X) (Carrier X)
      _ _ _ _ (MulGroupWithAction.IsSelfActInvariant.instMulDistribMulAction (basedSubgroup Y))
      _ _ _ _ (MulGroupWithAction.IsSelfActInvariant.instMulDistribMulAction (basedSubgroup X))
      (basedSubgroup Y).subtype (basedSubgroup X).subtype :=
  let _ : MulDistribMulAction (Carrier Y) (basedSubgroup Y) :=
    MulGroupWithAction.IsSelfActInvariant.instMulDistribMulAction (basedSubgroup Y)
  let _ : MulDistribMulAction (Carrier X) (basedSubgroup X) :=
    MulGroupWithAction.IsSelfActInvariant.instMulDistribMulAction (basedSubgroup X)
  { homTop := mapBased p hp
    homBot := (map p hp).toMonoidHom
    comm_bdy' := fun _ ↦ rfl
    map_smul' := fun c y ↦ Subtype.ext ((map p hp).map_selfAct c y.1) }

/-- Let `Y` and `X` be self-acting topological groups and `p : Y → X` be a covering morphism of
topological groups preserving the self-action (`IsCoveringMap p`). Then
`⟨p*|_{\mathcal{P}(Y, 1)}, p*⟩ : (\mathcal{P}(Y, 1), π(Y), ĩ) → (\mathcal{P}(X, 1), π(X), i)` is
a covering morphism of generalized crossed modules. -/
theorem isCovering_basedCoveringHom (p : MulGroupWithActionHom Y X) (hcov : IsCoveringMap p) :
    @GeneralizedCrossedModuleHom.IsCovering
      (basedSubgroup X) (Carrier X) (basedSubgroup Y) (Carrier Y)
      _ _ _ _ (MulGroupWithAction.IsSelfActInvariant.instMulDistribMulAction (basedSubgroup X))
      _ _ _ _ (MulGroupWithAction.IsSelfActInvariant.instMulDistribMulAction (basedSubgroup Y))
      (basedSubgroup X).subtype (basedSubgroup Y).subtype
      (basedCoveringHom p hcov.continuous) := by
  constructor
  · -- Injectivity of `mapBased p hcov.continuous` via homotopy lifting relative to `{0, 1}`.
    intro x₁ x₂ hEq
    rcases x₁ with ⟨q₁, hq₁⟩
    rcases x₂ with ⟨q₂, hq₂⟩
    rcases Quotient.exists_rep q₁ with ⟨α₁, hα₁⟩
    rcases Quotient.exists_rep q₂ with ⟨α₂, hα₂⟩
    have hq₁eq : q₁ = mk α₁ := hα₁.symm
    have hq₂eq : q₂ = mk α₂ := hα₂.symm
    subst hq₁eq hq₂eq
    have hα₁0 : α₁ 0 = 1 := hq₁
    have hα₂0 : α₂ 0 = 1 := hq₂
    have hval : map p hcov.continuous (mk α₁) = map p hcov.continuous (mk α₂) :=
      congrArg Subtype.val hEq
    rw [map_mk, map_mk] at hval
    have hproj : ((ContinuousMap.mk p hcov.continuous).comp α₁).HomotopicRel
        ((ContinuousMap.mk p hcov.continuous).comp α₂) ({0, 1} : Set I) :=
      mk_eq_mk_iff.mp hval
    apply Subtype.ext
    apply mk_eq_mk_iff.mpr
    exact (hcov.homotopicRel_iff_comp ⟨(0 : I), Or.inl rfl, hα₁0.trans hα₂0.symm⟩).mpr hproj
  · -- Surjectivity of `mapBased p hcov.continuous` via path lifting starting at `1 : Y`.
    rintro ⟨q, hq⟩
    rcases Quotient.exists_rep q with ⟨γ, hγ⟩
    have hqeq : q = mk γ := hγ.symm
    subst hqeq
    have hγ0 : γ 0 = p 1 := (hq : γ 0 = 1).trans (map_one p).symm
    let Γ : C(I, Y) := hcov.liftPath γ 1 hγ0
    have hΓ0 : Γ 0 = 1 := hcov.liftPath_zero γ 1 hγ0
    have hΓlifts : p ∘ Γ = γ := hcov.liftPath_lifts γ 1 hγ0
    refine ⟨⟨mk Γ, hΓ0⟩, Subtype.ext ?_⟩
    change map p hcov.continuous (mk Γ) = mk γ
    rw [map_mk]
    congr 1
    exact ContinuousMap.ext fun t ↦ congrFun hΓlifts t

end CoveringMorphisms

end PathHomotopyGroup

end PaperLib
