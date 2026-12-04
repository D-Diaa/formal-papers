module

public import PaperLib.Algebra.NonAssociative.EmergentAlgebra.Defs
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.Homeomorph.Defs

import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.ContinuousInv
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field

/-!
# Conical Groups and Structure Theory of Emergent Algebras

This file develops **conical groups** over commutative scalar groups with absolutes and proves the
bidirectional structure theorem between emergent algebras and conical groups, together with the
Bruck--Murdoch--Toyoda characterization of commutativity via mediality (`IsShuffle`) and right
distributivity (`IsCoLinear`).

## Main declarations

- `PaperLib.EmergentAlgebra.IsConicalGroup`, `PaperLib.EmergentAlgebra.isConicalGroup_iff`,
  `PaperLib.EmergentAlgebra.isConicalGroup_def`: topological groups with a
  continuous-for-fixed-scalar
  group-automorphism action satisfying global locally uniform contraction `a • x → 1` along
  `abs ×ˢ 𝓝 x₀`.
- `PaperLib.EmergentAlgebra.IsPointwiseConical`, `PaperLib.EmergentAlgebra.isPointwiseConical_def`,
  `PaperLib.EmergentAlgebra.isPointwiseConical_iff`,
  `PaperLib.EmergentAlgebra.IsConicalGroup.isPointwiseConical`,
  `PaperLib.EmergentAlgebra.IsConicalGroup.tendsto_smul_one`: pointwise contraction along `abs`.
- `PaperLib.EmergentAlgebra.tendsto_smul_nhds_one_iff_tendstoLocallyUniformly`,
  `PaperLib.EmergentAlgebra.IsConicalGroup.iff_tendstoLocallyUniformly`,
  `PaperLib.EmergentAlgebra.IsConicalGroup.of_tendstoLocallyUniformly`,
  `PaperLib.EmergentAlgebra.IsConicalGroup.tendstoLocallyUniformly_smul`: equivalence between
  `IsConicalGroup` contraction and locally uniform convergence to `1` in `[IsLeftUniformGroup X]`.
- `PaperLib.EmergentAlgebra.IsLocalConicalGroup`,
  `PaperLib.EmergentAlgebra.isLocalConicalGroup_def`,
  `PaperLib.EmergentAlgebra.isLocalConicalGroup_iff`: local neighborhood invariance and uniform
  contraction.
- `PaperLib.EmergentAlgebra.limDiff_limSum_self`, `PaperLib.EmergentAlgebra.limSum_limDiff_self`,
  `PaperLib.EmergentAlgebra.limDiff_self_right`, `PaperLib.EmergentAlgebra.limSum_left_id`,
  `PaperLib.EmergentAlgebra.limSum_right_id`, `PaperLib.EmergentAlgebra.limSum_inv_left`,
  `PaperLib.EmergentAlgebra.limSum_inv_right`, `PaperLib.EmergentAlgebra.limSum_assoc`,
  `PaperLib.EmergentAlgebra.limDiff_eq_limSum_inv`, `PaperLib.EmergentAlgebra.dil_limSum`: unbundled
  tangent group
  laws of an emergent algebra.
- `PaperLib.EmergentAlgebra.TangentGroup`: bundled tangent conical group at a base point `e : X`,
  equipped
  with `Group`, `IsTopologicalGroup`, `T2Space`, `MulDistribMulAction`, `ContinuousConstSMul`,
  and `IsConicalGroup` instances.
- `PaperLib.EmergentAlgebra.conicalDilationOps`,
  `PaperLib.EmergentAlgebra.isPreEmergentAlgebra_conical`,
  `PaperLib.EmergentAlgebra.isLinear_conical`, `PaperLib.EmergentAlgebra.isEmergentAlgebra_conical`,
  `PaperLib.EmergentAlgebra.limDiff_conical`, `PaperLib.EmergentAlgebra.limSum_conical`,
  `PaperLib.EmergentAlgebra.isLeftUniformGroup_leftUniformSpace`,
  `PaperLib.EmergentAlgebra.isEmergentAlgebra_conical_leftUniform`,
  `PaperLib.EmergentAlgebra.tangentConicalMulEquiv`,
  `PaperLib.EmergentAlgebra.tangentConicalHomeomorph`:
  converse construction from a conical group to a linear emergent algebra and round-trip
  isomorphism at `e = 1`.
- `PaperLib.EmergentAlgebra.dil_limSum_of_isLinear`,
  `PaperLib.EmergentAlgebra.dil_eq_tangent_of_isLinear`,
  `PaperLib.EmergentAlgebra.TangentGroup.of_dil_of_isLinear`,
  `PaperLib.EmergentAlgebra.approxSum_eq_limSum_dil_of_isLinear`: characterization of linear
  emergent
  algebras in terms of their tangent conical group.
- `PaperLib.EmergentAlgebra.colinDev_conical_eq_commutator`,
  `PaperLib.EmergentAlgebra.conical_comm_tfae`,
  `PaperLib.EmergentAlgebra.conical_comm_iff_isShuffle`,
  `PaperLib.EmergentAlgebra.conical_isShuffle_iff_isCoLinear`,
  `PaperLib.EmergentAlgebra.conical_comm_iff_isCoLinear`: Bruck--Murdoch--Toyoda equivalence for
  conical
  groups.
- `PaperLib.EmergentAlgebra.exists_nontrivial_conicalGroup_real`: nontrivial Hausdorff conical group
  witness over `PaperLib.EmergentAlgebra.posRealAbs`.
-/

public section

open Filter
open scoped Topology Uniformity commutatorElement

namespace PaperLib.EmergentAlgebra

open scoped IsAbsoluteFilter

/-! ### Conical Groups -/

section ConicalGroupDefs

/-- A **conical group** over `(Γ, abs)` is a topological group `X` equipped with a group-
automorphism action of `Γ` (`MulDistribMulAction Γ X`) that is continuous for each fixed scalar
(`ContinuousConstSMul Γ X`) and satisfies global locally uniform contraction: `(a, x) ↦ a • x`
converges to `1` along `abs ×ˢ 𝓝 x₀` for every `x₀ : X`. -/
class IsConicalGroup (Γ : Type*) [CommGroup Γ] (abs : Filter Γ)
    (X : Type*) [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [MulDistribMulAction Γ X] [ContinuousConstSMul Γ X] : Prop where
  /-- Global locally uniform contraction: `(a, x) ↦ a • x` tends to `1` along `abs ×ˢ 𝓝 x₀`. -/
  tendsto_smul_nhds_one :
    ∀ x₀ : X, Filter.Tendsto (fun q : Γ × X ↦ q.1 • q.2) (abs ×ˢ 𝓝 x₀) (𝓝 (1 : X))

/-- Characterization of `PaperLib.EmergentAlgebra.IsConicalGroup`. -/
theorem isConicalGroup_iff (Γ : Type*) [CommGroup Γ] (abs : Filter Γ)
    (X : Type*) [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [MulDistribMulAction Γ X] [ContinuousConstSMul Γ X] :
    IsConicalGroup Γ abs X ↔
      ∀ x₀ : X, Filter.Tendsto (fun q : Γ × X ↦ q.1 • q.2) (abs ×ˢ 𝓝 x₀) (𝓝 (1 : X)) :=
  ⟨fun h ↦ h.tendsto_smul_nhds_one, fun h ↦ ⟨h⟩⟩

/-- Definitional propositional equality for `PaperLib.EmergentAlgebra.IsConicalGroup`. -/
theorem isConicalGroup_def (Γ : Type*) [CommGroup Γ] (abs : Filter Γ)
    (X : Type*) [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [MulDistribMulAction Γ X] [ContinuousConstSMul Γ X] :
    IsConicalGroup Γ abs X =
      (∀ x₀ : X, Filter.Tendsto (fun q : Γ × X ↦ q.1 • q.2) (abs ×ˢ 𝓝 x₀) (𝓝 (1 : X))) :=
  propext (isConicalGroup_iff Γ abs X)

/-- A **pointwise conical** action over `(Γ, abs)` satisfies `a • x → 1` along `abs` for each
fixed `x : X`. -/
@[expose]
def IsPointwiseConical (Γ : Type*) (abs : Filter Γ) (X : Type*)
    [Monoid X] [TopologicalSpace X] [SMul Γ X] : Prop :=
  ∀ x : X, Filter.Tendsto (· • x) abs (𝓝 (1 : X))

/-- Definitional unfolding of `PaperLib.EmergentAlgebra.IsPointwiseConical`. -/
theorem isPointwiseConical_def (Γ : Type*) (abs : Filter Γ) (X : Type*)
    [Monoid X] [TopologicalSpace X] [SMul Γ X] :
    IsPointwiseConical Γ abs X = (∀ x : X, Filter.Tendsto (· • x) abs (𝓝 (1 : X))) := by
  rfl

/-- Characterization of `PaperLib.EmergentAlgebra.IsPointwiseConical`. -/
theorem isPointwiseConical_iff (Γ : Type*) (abs : Filter Γ) (X : Type*)
    [Monoid X] [TopologicalSpace X] [SMul Γ X] :
    IsPointwiseConical Γ abs X ↔ ∀ x : X, Filter.Tendsto (· • x) abs (𝓝 (1 : X)) :=
  Iff.rfl

/-- Every conical group satisfies pointwise contraction `a • x → 1` along `abs` for each `x`. -/
theorem IsConicalGroup.tendsto_smul_one {Γ : Type*} [CommGroup Γ] {abs : Filter Γ}
    {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [MulDistribMulAction Γ X] [ContinuousConstSMul Γ X] [h : IsConicalGroup Γ abs X] (x : X) :
    Filter.Tendsto (· • x) abs (𝓝 (1 : X)) :=
  (h.tendsto_smul_nhds_one x).comp (Filter.tendsto_id.prodMk tendsto_const_nhds)

/-- Every conical group is pointwise conical. -/
theorem IsConicalGroup.isPointwiseConical {Γ : Type*} [CommGroup Γ] {abs : Filter Γ}
    {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [MulDistribMulAction Γ X] [ContinuousConstSMul Γ X] [IsConicalGroup Γ abs X] :
    IsPointwiseConical Γ abs X :=
  fun x ↦ IsConicalGroup.tendsto_smul_one (abs := abs) x

/-- In a left-uniform topological group, convergence of `(a, x) ↦ a • x` to `1` along `abs ×ˢ 𝓝 x₀`
for all `x₀` is equivalent to `TendstoLocallyUniformly (fun a x ↦ a • x) (fun _ ↦ 1) abs`. -/
theorem tendsto_smul_nhds_one_iff_tendstoLocallyUniformly
    {Γ : Type*} {abs : Filter Γ} {X : Type*} [Group X] [UniformSpace X] [IsLeftUniformGroup X]
    [SMul Γ X] :
    (∀ x₀ : X, Filter.Tendsto (fun q : Γ × X ↦ q.1 • q.2) (abs ×ˢ 𝓝 x₀) (𝓝 (1 : X))) ↔
      TendstoLocallyUniformly (fun (a : Γ) (x : X) ↦ a • x) (fun _ ↦ (1 : X)) abs := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  refine forall_congr' fun x₀ ↦ ?_
  rw [uniformity_eq_comap_inv_mul_nhds_one X, Filter.tendsto_comap_iff]
  simp only [Function.comp_def, inv_one, one_mul]

/-- In a left-uniform topological group, `IsConicalGroup Γ abs X` is equivalent to locally uniform
contraction `(a, x) ↦ a • x → 1` along `abs`. -/
theorem IsConicalGroup.iff_tendstoLocallyUniformly
    {Γ : Type*} [CommGroup Γ] (abs : Filter Γ) (X : Type*)
    [Group X] [UniformSpace X] [IsLeftUniformGroup X]
    [MulDistribMulAction Γ X] [ContinuousConstSMul Γ X] :
    IsConicalGroup Γ abs X ↔
      TendstoLocallyUniformly (fun (a : Γ) (x : X) ↦ a • x) (fun _ ↦ (1 : X)) abs :=
  (isConicalGroup_iff Γ abs X).trans tendsto_smul_nhds_one_iff_tendstoLocallyUniformly

/-- Construct `PaperLib.EmergentAlgebra.IsConicalGroup` in a left-uniform group from locally uniform
contraction to `1`. -/
theorem IsConicalGroup.of_tendstoLocallyUniformly
    {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} {X : Type*}
    [Group X] [UniformSpace X] [IsLeftUniformGroup X]
    [MulDistribMulAction Γ X] [ContinuousConstSMul Γ X]
    (h : TendstoLocallyUniformly (fun (a : Γ) (x : X) ↦ a • x) (fun _ ↦ (1 : X)) abs) :
    IsConicalGroup Γ abs X :=
  (IsConicalGroup.iff_tendstoLocallyUniformly abs X).mpr h

/-- In a left-uniform conical group, `a • x → 1` locally uniformly on `X` as `a → abs`. -/
theorem IsConicalGroup.tendstoLocallyUniformly_smul
    {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} {X : Type*}
    [Group X] [UniformSpace X] [IsLeftUniformGroup X]
    [MulDistribMulAction Γ X] [ContinuousConstSMul Γ X] [h : IsConicalGroup Γ abs X] :
    TendstoLocallyUniformly (fun (a : Γ) (x : X) ↦ a • x) (fun _ ↦ (1 : X)) abs :=
  (IsConicalGroup.iff_tendstoLocallyUniformly abs X).mp h

/-- A **local conical group** over `(Γ, abs)` on a uniform space `X` with identity `1` has a
neighborhood `U` of `1` and `V ∈ abs` such that `V` preserves `U` and `a • x → 1` uniformly on
`U` along `abs`. -/
def IsLocalConicalGroup (Γ : Type*) (abs : Filter Γ) (X : Type*)
    [UniformSpace X] [One X] [SMul Γ X] : Prop :=
  ∃ U ∈ 𝓝 (1 : X), ∃ V ∈ abs,
    (∀ a ∈ V, ∀ x ∈ U, a • x ∈ U) ∧
      TendstoUniformlyOn (fun (a : Γ) (x : X) ↦ a • x) (fun _ ↦ (1 : X)) abs U

/-- Definitional unfolding of `PaperLib.EmergentAlgebra.IsLocalConicalGroup`. -/
theorem isLocalConicalGroup_def (Γ : Type*) (abs : Filter Γ) (X : Type*)
    [UniformSpace X] [One X] [SMul Γ X] :
    IsLocalConicalGroup Γ abs X =
      (∃ U ∈ 𝓝 (1 : X), ∃ V ∈ abs,
        (∀ a ∈ V, ∀ x ∈ U, a • x ∈ U) ∧
          TendstoUniformlyOn (fun (a : Γ) (x : X) ↦ a • x) (fun _ ↦ (1 : X)) abs U) := by
  rfl

/-- Characterization of `PaperLib.EmergentAlgebra.IsLocalConicalGroup`. -/
theorem isLocalConicalGroup_iff (Γ : Type*) (abs : Filter Γ) (X : Type*)
    [UniformSpace X] [One X] [SMul Γ X] :
    IsLocalConicalGroup Γ abs X ↔
      ∃ U ∈ 𝓝 (1 : X), ∃ V ∈ abs,
        (∀ a ∈ V, ∀ x ∈ U, a • x ∈ U) ∧
          TendstoUniformlyOn (fun (a : Γ) (x : X) ↦ a • x) (fun _ ↦ (1 : X)) abs U :=
  Iff.rfl

end ConicalGroupDefs

/-! ### Tangent Group Laws of an Emergent Algebra -/

section TangentLaws

variable {Γ : Type*} [CommGroup Γ] {abs : Filter Γ}
variable {X : Type*} [UniformSpace X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]

private theorem tendsto_approxDiff_at (e x y : X) :
    Filter.Tendsto (fun a ↦ approxDiff a e x y) abs (𝓝 (limDiff abs e x y)) :=
  (tendstoLocallyUniformly_approxDiff (abs := abs)).tendstoLocallyUniformlyOn.tendsto_at
    (Set.mem_univ (e, x, y))

private theorem tendsto_approxSum_at (e x y : X) :
    Filter.Tendsto (fun a ↦ approxSum a e x y) abs (𝓝 (limSum abs e x y)) :=
  (tendstoLocallyUniformly_approxSum (abs := abs)).tendstoLocallyUniformlyOn.tendsto_at
    (Set.mem_univ (e, x, y))

private theorem tendsto_dil_at (e x : X) :
    Filter.Tendsto (fun a ↦ DilationOps.dil a e x) abs (𝓝 e) :=
  (tendsto_dil_prod_nhds (abs := abs) e x).comp
    (Filter.tendsto_id.prodMk tendsto_const_nhds)

section NeBotLaws

variable [abs.NeBot] [T2Space X]

/-- Limiting cancellation: `limDiff abs e x (limSum abs e x y) = y`. -/
theorem limDiff_limSum_self (e x y : X) : limDiff abs e x (limSum abs e x y) = y := by
  have hlim : Filter.Tendsto (fun a ↦ approxDiff a e x (approxSum a e x y)) abs
      (𝓝 (limDiff abs e x (limSum abs e x y))) := by
    have hS : Filter.Tendsto (fun a ↦ approxSum a e x y) abs (𝓝 (limSum abs e x y)) :=
      tendsto_approxSum_at (Γ := Γ) (abs := abs) e x y
    have hpair :
        Filter.Tendsto (fun a ↦ (a, (e, x, approxSum a e x y))) abs
          (abs ×ˢ 𝓝 (e, x, limSum abs e x y)) :=
      Filter.tendsto_id.prodMk
        (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hS))
    exact (tendstoLocallyUniformly_tendsto_prod_nhds
      (tendstoLocallyUniformly_approxDiff (abs := abs))
      (continuous_limDiff (abs := abs)).continuousAt).comp hpair
  have hid : (fun a : Γ ↦ approxDiff a e x (approxSum a e x y)) = fun _ ↦ y := by
    funext a
    exact approxDiff_approxSum_self a e x y
  rw [hid] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Limiting cancellation: `limSum abs e x (limDiff abs e x y) = y`. -/
theorem limSum_limDiff_self (e x y : X) : limSum abs e x (limDiff abs e x y) = y := by
  have hlim : Filter.Tendsto (fun a ↦ approxSum a e x (approxDiff a e x y)) abs
      (𝓝 (limSum abs e x (limDiff abs e x y))) := by
    have hD : Filter.Tendsto (fun a ↦ approxDiff a e x y) abs (𝓝 (limDiff abs e x y)) :=
      tendsto_approxDiff_at (Γ := Γ) (abs := abs) e x y
    have hpair :
        Filter.Tendsto (fun a ↦ (a, (e, x, approxDiff a e x y))) abs
          (abs ×ˢ 𝓝 (e, x, limDiff abs e x y)) :=
      Filter.tendsto_id.prodMk
        (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hD))
    exact (tendstoLocallyUniformly_tendsto_prod_nhds
      (tendstoLocallyUniformly_approxSum (abs := abs))
      (continuous_limSum (abs := abs)).continuousAt).comp hpair
  have hid : (fun a : Γ ↦ approxSum a e x (approxDiff a e x y)) = fun _ ↦ y := by
    funext a
    exact approxSum_approxDiff_self a e x y
  rw [hid] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Diagonal evaluation of the limiting difference: `limDiff abs e x x = e`. -/
theorem limDiff_self_right (e x : X) : limDiff abs e x x = e := by
  have hlim := tendsto_approxDiff_at (Γ := Γ) (abs := abs) e x x
  have hdil : (fun a : Γ ↦ approxDiff a e x x) = fun a : Γ ↦ DilationOps.dil a e x := by
    funext a
    exact approxDiff_self_right a e x
  rw [hdil] at hlim
  exact tendsto_nhds_unique hlim (tendsto_dil_at (Γ := Γ) (abs := abs) e x)

/-- Left identity law for the tangent group multiplication `limSum abs e`:
`limSum abs e e y = y`. -/
theorem limSum_left_id (e y : X) : limSum abs e e y = y := by
  have hlim := tendsto_approxSum_at (Γ := Γ) (abs := abs) e e y
  have hid : (fun a : Γ ↦ approxSum a e e y) = fun _ ↦ y := by
    funext a
    exact approxSum_self_left a e y
  rw [hid] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Right identity law for the tangent group multiplication `limSum abs e`:
`limSum abs e x e = x`. -/
theorem limSum_right_id (e x : X) : limSum abs e x e = x := by
  nth_rw 2 [← limDiff_self_right (Γ := Γ) (abs := abs) e x]
  exact limSum_limDiff_self e x x

/-- Associativity law for the tangent group multiplication `limSum abs e`. -/
theorem limSum_assoc (e x y z : X) :
    limSum abs e (limSum abs e x y) z = limSum abs e x (limSum abs e y z) := by
  have hS : ∀ p : X × X × X,
      Filter.Tendsto (fun q : Γ × (X × X × X) ↦ approxSum q.1 q.2.1 q.2.2.1 q.2.2.2)
        (abs ×ˢ 𝓝 p) (𝓝 (limSum abs p.1 p.2.1 p.2.2)) :=
    fun p ↦ tendstoLocallyUniformly_tendsto_prod_nhds
      (tendstoLocallyUniformly_approxSum (abs := abs))
      (continuous_limSum (abs := abs)).continuousAt
  have hlhs : Filter.Tendsto (fun a ↦ approxSum a e (approxSum a e x y) z) abs
      (𝓝 (limSum abs e (limSum abs e x y) z)) := by
    have hpair :
        Filter.Tendsto (fun a ↦ (a, (e, approxSum a e x y, z))) abs
          (abs ×ˢ 𝓝 (e, limSum abs e x y, z)) :=
      Filter.tendsto_id.prodMk
        (tendsto_const_nhds.prodMk_nhds
          ((tendsto_approxSum_at (Γ := Γ) (abs := abs) e x y).prodMk_nhds tendsto_const_nhds))
    exact (hS (e, limSum abs e x y, z)).comp hpair
  have hrhs : Filter.Tendsto
      (fun a ↦ approxSum a e x (approxSum a (DilationOps.dil a e x) y z)) abs
      (𝓝 (limSum abs e x (limSum abs e y z))) := by
    have hinner : Filter.Tendsto (fun a ↦ approxSum a (DilationOps.dil a e x) y z) abs
        (𝓝 (limSum abs e y z)) := by
      have hpair :
          Filter.Tendsto (fun a ↦ (a, (DilationOps.dil a e x, y, z))) abs (abs ×ˢ 𝓝 (e, y, z)) :=
        Filter.tendsto_id.prodMk
          ((tendsto_dil_at (Γ := Γ) (abs := abs) e x).prodMk_nhds
            (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds))
      exact (hS (e, y, z)).comp hpair
    have hpair :
        Filter.Tendsto (fun a ↦ (a, (e, x, approxSum a (DilationOps.dil a e x) y z))) abs
          (abs ×ˢ 𝓝 (e, x, limSum abs e y z)) :=
      Filter.tendsto_id.prodMk
        (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hinner))
    exact (hS (e, x, limSum abs e y z)).comp hpair
  have heq : (fun a : Γ ↦ approxSum a e (approxSum a e x y) z) =
      fun a : Γ ↦ approxSum a e x (approxSum a (DilationOps.dil a e x) y z) := by
    funext a
    exact approxSum_approxSum_assoc a e x y z
  rw [heq] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

/-- Right inverse law for the tangent group at `e`:
`limSum abs e x (limDiff abs e x e) = e`. -/
theorem limSum_inv_right (e x : X) : limSum abs e x (limDiff abs e x e) = e :=
  limSum_limDiff_self e x e

/-- Expression of the limiting difference in terms of tangent inversion and multiplication:
`limDiff abs e x y = limSum abs e (limDiff abs e x e) y`. -/
theorem limDiff_eq_limSum_inv (e x y : X) :
    limDiff abs e x y = limSum abs e (limDiff abs e x e) y := by
  have hmul : limSum abs e x (limSum abs e (limDiff abs e x e) y) = y := by
    rw [← limSum_assoc, limSum_inv_right, limSum_left_id]
  have := congrArg (limDiff abs e x) hmul
  simpa only [limDiff_limSum_self] using this.symm

/-- Left inverse law for the tangent group at `e`:
`limSum abs e (limDiff abs e x e) x = e`. -/
theorem limSum_inv_left (e x : X) : limSum abs e (limDiff abs e x e) x = e := by
  rw [← limDiff_eq_limSum_inv, limDiff_self_right]

end NeBotLaws

/-- Under scalar invariance (`IsAbsoluteFilter abs`), `DilationOps.dil a e` distributes over the
tangent group multiplication `limSum abs e`. -/
theorem dil_limSum [IsAbsoluteFilter abs] [T2Space X] (a : Γ) (e u v : X) :
    DilationOps.dil a e (limSum abs e u v) =
      limSum abs e (DilationOps.dil a e u) (DilationOps.dil a e v) := by
  have hmul : Filter.Tendsto (a * ·) abs abs := IsAbsoluteFilter.tendsto_const_mul a
  have hdil : Continuous (fun p : X × X ↦ DilationOps.dil a p.1 p.2) :=
    IsEmergentAlgebra.continuous_dil (abs := abs) a
  have hlhs : Filter.Tendsto (fun c ↦ DilationOps.dil a e (approxSum (a * c) e u v)) abs
      (𝓝 (DilationOps.dil a e (limSum abs e u v))) := by
    have hcomp : Continuous (fun y ↦ DilationOps.dil a e y) :=
      hdil.comp (continuous_const.prodMk continuous_id)
    exact (hcomp.tendsto (limSum abs e u v)).comp
      ((tendsto_approxSum_at (Γ := Γ) (abs := abs) e u v).comp hmul)
  have hrhs : Filter.Tendsto
      (fun c ↦ approxSum c e (DilationOps.dil a e u)
        (DilationOps.dil a (DilationOps.dil (a * c) e u) v)) abs
      (𝓝 (limSum abs e (DilationOps.dil a e u) (DilationOps.dil a e v))) := by
    have hdil_ac : Filter.Tendsto (fun c ↦ DilationOps.dil (a * c) e u) abs (𝓝 e) :=
      (tendsto_dil_at (Γ := Γ) (abs := abs) e u).comp hmul
    have harg : Filter.Tendsto (fun c ↦ DilationOps.dil a (DilationOps.dil (a * c) e u) v) abs
        (𝓝 (DilationOps.dil a e v)) :=
      (hdil.tendsto (e, v)).comp (hdil_ac.prodMk_nhds tendsto_const_nhds)
    have hpair :
        Filter.Tendsto
          (fun c ↦ (c, (e, DilationOps.dil a e u,
            DilationOps.dil a (DilationOps.dil (a * c) e u) v)))
          abs (abs ×ˢ 𝓝 (e, DilationOps.dil a e u, DilationOps.dil a e v)) :=
      Filter.tendsto_id.prodMk
        (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds harg))
    exact (tendstoLocallyUniformly_tendsto_prod_nhds
      (tendstoLocallyUniformly_approxSum (abs := abs))
      (continuous_limSum (abs := abs)).continuousAt).comp hpair
  have heq : (fun c : Γ ↦ DilationOps.dil a e (approxSum (a * c) e u v)) =
      fun c : Γ ↦ approxSum c e (DilationOps.dil a e u)
        (DilationOps.dil a (DilationOps.dil (a * c) e u) v) := by
    funext c
    exact dil_approxSum_mul a c e u v
  rw [heq] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

end TangentLaws

/-! ### Bundled Tangent Conical Group -/

/-- The **tangent group** of an emergent algebra `X` at a base point `e : X`, carrying the same
underlying set and topology as `X` equipped with the limiting group operations `limSum abs e`,
identity `e`, inversion `x ↦ limDiff abs e x e`, and dilation action
`a • x := DilationOps.dil a e x`. -/
@[ext]
structure TangentGroup (Γ : Type*) (abs : Filter Γ) (X : Type*) (e : X) where
  /-- The underlying point in `X`. -/
  val : X

namespace TangentGroup

/-- Wrap a point `x : X` as an element of `PaperLib.EmergentAlgebra.TangentGroup Γ abs X e`. -/
@[expose]
def of {Γ : Type*} {abs : Filter Γ} {X : Type*} {e : X} (x : X) :
    TangentGroup Γ abs X e :=
  ⟨x⟩

/-- Projection after wrapping recovers the original point. -/
@[simp]
theorem val_of {Γ : Type*} {abs : Filter Γ} {X : Type*} {e : X} (x : X) :
    (of (Γ := Γ) (abs := abs) (e := e) x).val = x := by
  rfl

/-- Wrapping after projection recovers the original element of `TangentGroup`. -/
@[simp]
theorem of_val {Γ : Type*} {abs : Filter Γ} {X : Type*} {e : X}
    (x : TangentGroup Γ abs X e) : of x.val = x := by
  rfl

/-- Canonical bijection between `TangentGroup Γ abs X e` and `X`. -/
def equiv (Γ : Type*) (abs : Filter Γ) (X : Type*) (e : X) :
    TangentGroup Γ abs X e ≃ X where
  toFun := TangentGroup.val
  invFun := of
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `PaperLib.EmergentAlgebra.TangentGroup.equiv`. -/
@[simp]
theorem equiv_apply {Γ : Type*} {abs : Filter Γ} {X : Type*} {e : X}
    (x : TangentGroup Γ abs X e) : equiv Γ abs X e x = x.val := by
  rfl

/-- Inverse evaluation of `PaperLib.EmergentAlgebra.TangentGroup.equiv`. -/
@[simp]
theorem equiv_symm_apply {Γ : Type*} {abs : Filter Γ} {X : Type*} {e : X} (x : X) :
    (equiv Γ abs X e).symm x = of x := by
  rfl

/-- Topology on `TangentGroup Γ abs X e` induced by `TangentGroup.val`. -/
instance instTopologicalSpace {Γ : Type*} {abs : Filter Γ} {X : Type*} [TopologicalSpace X]
    {e : X} : TopologicalSpace (TangentGroup Γ abs X e) :=
  TopologicalSpace.induced TangentGroup.val (inferInstance : TopologicalSpace X)

/-- Canonical homeomorphism between `TangentGroup Γ abs X e` and `X`. -/
def homeomorph {Γ : Type*} {abs : Filter Γ} {X : Type*} [TopologicalSpace X] {e : X} :
    TangentGroup Γ abs X e ≃ₜ X where
  toEquiv := equiv Γ abs X e
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- Forward evaluation of `PaperLib.EmergentAlgebra.TangentGroup.homeomorph`. -/
@[simp]
theorem homeomorph_apply {Γ : Type*} {abs : Filter Γ} {X : Type*} [TopologicalSpace X] {e : X}
    (x : TangentGroup Γ abs X e) : (homeomorph (Γ := Γ) (abs := abs) (e := e)) x = x.val := by
  rfl

/-- Inverse evaluation of `PaperLib.EmergentAlgebra.TangentGroup.homeomorph`. -/
@[simp]
theorem homeomorph_symm_apply {Γ : Type*} {abs : Filter Γ} {X : Type*} [TopologicalSpace X]
    {e : X} (x : X) : (homeomorph (Γ := Γ) (abs := abs) (e := e)).symm x = of x := by
  rfl

/-- Hausdorff separation on `TangentGroup Γ abs X e` inherited from `X`. -/
instance instT2Space {Γ : Type*} {abs : Filter Γ} {X : Type*} [TopologicalSpace X] [T2Space X]
    {e : X} : T2Space (TangentGroup Γ abs X e) :=
  (homeomorph (Γ := Γ) (abs := abs) (e := e)).isEmbedding.t2Space

section GroupStructure

variable {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} [abs.NeBot]
variable {X : Type*} [UniformSpace X] [T2Space X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]

/-- Group structure on `TangentGroup Γ abs X e` induced by `limSum abs e` and `limDiff abs e`. -/
noncomputable instance instGroup (e : X) : Group (TangentGroup Γ abs X e) where
  mul x y := ⟨limSum abs e x.val y.val⟩
  one := ⟨e⟩
  inv x := ⟨limDiff abs e x.val e⟩
  mul_assoc x y z := by
    ext
    exact limSum_assoc e x.val y.val z.val
  one_mul x := by
    ext
    exact limSum_left_id e x.val
  mul_one x := by
    ext
    exact limSum_right_id e x.val
  inv_mul_cancel x := by
    ext
    exact limSum_inv_left e x.val

/-- Underlying value of multiplication in `TangentGroup Γ abs X e`. -/
@[simp]
theorem val_mul {e : X} (x y : TangentGroup Γ abs X e) :
    (x * y).val = limSum abs e x.val y.val := by
  rfl

/-- Underlying value of the identity in `TangentGroup Γ abs X e`. -/
@[simp]
theorem val_one {e : X} : (1 : TangentGroup Γ abs X e).val = e := by
  rfl

/-- Underlying value of inversion in `TangentGroup Γ abs X e`. -/
@[simp]
theorem val_inv {e : X} (x : TangentGroup Γ abs X e) :
    x⁻¹.val = limDiff abs e x.val e := by
  rfl

/-- Characterization of `limDiff abs e x y` as
`((TangentGroup.of x)⁻¹ * TangentGroup.of y).val`. -/
theorem val_limDiff_eq (e x y : X) :
    limDiff abs e x y =
      ((of x : TangentGroup Γ abs X e)⁻¹ * of y).val := by
  rw [val_mul, val_inv, val_of, val_of, ← limDiff_eq_limSum_inv]

/-- Continuity of multiplication and inversion in `TangentGroup Γ abs X e`. -/
instance instIsTopologicalGroup (e : X) : IsTopologicalGroup (TangentGroup Γ abs X e) where
  continuous_mul := by
    refine continuous_induced_rng.mpr ?_
    have hval : Continuous (TangentGroup.val : TangentGroup Γ abs X e → X) :=
      (homeomorph (Γ := Γ) (abs := abs) (e := e)).continuous
    have hlim : Continuous (fun p : X × X × X ↦ limSum abs p.1 p.2.1 p.2.2) :=
      continuous_limSum (abs := abs)
    exact hlim.comp
      (continuous_const.prodMk
        ((hval.comp continuous_fst).prodMk (hval.comp continuous_snd)))
  continuous_inv := by
    refine continuous_induced_rng.mpr ?_
    have hval : Continuous (TangentGroup.val : TangentGroup Γ abs X e → X) :=
      (homeomorph (Γ := Γ) (abs := abs) (e := e)).continuous
    have hlim : Continuous (fun p : X × X × X ↦ limDiff abs p.1 p.2.1 p.2.2) :=
      continuous_limDiff (abs := abs)
    exact hlim.comp (continuous_const.prodMk (hval.prodMk continuous_const))

end GroupStructure

section ActionStructure

/-- Scalar multiplication on `TangentGroup Γ abs X e` given by
`a • x = ⟨DilationOps.dil a e x.val⟩`. -/
instance instSMul {Γ : Type*} {abs : Filter Γ} {X : Type*} [DilationOps Γ X] {e : X} :
    SMul Γ (TangentGroup Γ abs X e) where
  smul a x := ⟨DilationOps.dil a e x.val⟩

/-- Underlying value of scalar multiplication in `TangentGroup Γ abs X e`. -/
@[simp]
theorem val_smul {Γ : Type*} {abs : Filter Γ} {X : Type*} [DilationOps Γ X] {e : X}
    (a : Γ) (x : TangentGroup Γ abs X e) :
    (a • x).val = DilationOps.dil a e x.val := by
  rfl

/-- `MulAction Γ` on `TangentGroup Γ abs X e` in any pre-emergent algebra. -/
instance instMulAction {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} {X : Type*}
    [DilationOps Γ X] [IsPreEmergentAlgebra Γ X] {e : X} :
    MulAction Γ (TangentGroup Γ abs X e) where
  toSMul := instSMul
  one_smul x := by
    ext
    exact dil_one e x.val
  mul_smul a b x := by
    ext
    exact (dil_dil a b e x.val).symm

/-- `MulDistribMulAction Γ` on `TangentGroup Γ abs X e` in an emergent algebra over an absolute
filter. -/
instance instMulDistribMulAction {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} [IsAbsoluteFilter abs]
    {X : Type*} [UniformSpace X] [T2Space X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]
    (e : X) : MulDistribMulAction Γ (TangentGroup Γ abs X e) where
  toMulAction := instMulAction
  smul_one a := by
    ext
    exact dil_self a e
  smul_mul a x y := by
    ext
    exact dil_limSum a e x.val y.val

/-- Continuity of `x ↦ a • x` on `TangentGroup Γ abs X e` for each fixed scalar `a : Γ`. -/
instance instContinuousConstSMul {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} {X : Type*}
    [UniformSpace X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X] (e : X) :
    ContinuousConstSMul Γ (TangentGroup Γ abs X e) where
  continuous_const_smul a := by
    refine continuous_induced_rng.mpr ?_
    have hval : Continuous (TangentGroup.val : TangentGroup Γ abs X e → X) :=
      (homeomorph (Γ := Γ) (abs := abs) (e := e)).continuous
    exact (IsEmergentAlgebra.continuous_dil (abs := abs) a).comp
      (continuous_const.prodMk hval)

/-- The tangent group `TangentGroup Γ abs X e` of a Hausdorff emergent algebra over `(Γ, abs)`
(with `IsAbsoluteFilter abs`) is a conical group. -/
instance instIsConicalGroup {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} [IsAbsoluteFilter abs]
    {X : Type*} [UniformSpace X] [T2Space X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]
    (e : X) : IsConicalGroup Γ abs (TangentGroup Γ abs X e) where
  tendsto_smul_nhds_one x₀ := by
    rw [(homeomorph (Γ := Γ) (abs := abs) (e := e)).isEmbedding.tendsto_nhds_iff]
    have hval : Continuous (TangentGroup.val : TangentGroup Γ abs X e → X) :=
      (homeomorph (Γ := Γ) (abs := abs) (e := e)).continuous
    have hpair :
        Filter.Tendsto (fun q : Γ × TangentGroup Γ abs X e ↦ (q.1, (e, q.2.val)))
          (abs ×ˢ 𝓝 x₀) (abs ×ˢ 𝓝 (e, x₀.val)) :=
      Filter.tendsto_fst.prodMk
        (tendsto_const_nhds.prodMk_nhds (hval.continuousAt.tendsto.comp tendsto_snd))
    exact (tendsto_dil_prod_nhds (abs := abs) e x₀.val).comp hpair

end ActionStructure

end TangentGroup

/-! ### Converse Construction and Linearity Characterization -/

section ConicalEmergent

/-- Canonical dilation operations induced on a group `X` by a scalar `SMul Γ X` action:
`dil a x y := x * a • (x⁻¹ * y)` and `invDil a x y := x * a⁻¹ • (x⁻¹ * y)`. Defined explicitly
(not as a global `instance`) to avoid overlapping `DilationOps Γ X` synthesis. -/
@[expose, instance_reducible]
def conicalDilationOps (Γ X : Type*) [Inv Γ] [Group X] [SMul Γ X] : DilationOps Γ X where
  dil a x y := x * a • (x⁻¹ * y)
  invDil a x y := x * a⁻¹ • (x⁻¹ * y)

/-- Forward dilation in `PaperLib.EmergentAlgebra.conicalDilationOps` evaluates to `x * a • (x⁻¹ *
y)`. -/
@[simp]
theorem conicalDilationOps_dil {Γ X : Type*} [Inv Γ] [Group X] [SMul Γ X]
    (a : Γ) (x y : X) :
    @DilationOps.dil Γ X (conicalDilationOps Γ X) a x y = x * a • (x⁻¹ * y) := by
  rfl

/-- Inverse dilation in `PaperLib.EmergentAlgebra.conicalDilationOps` evaluates to
`x * a⁻¹ • (x⁻¹ * y)`. -/
@[simp]
theorem conicalDilationOps_invDil {Γ X : Type*} [Inv Γ] [Group X] [SMul Γ X]
    (a : Γ) (x y : X) :
    @DilationOps.invDil Γ X (conicalDilationOps Γ X) a x y = x * a⁻¹ • (x⁻¹ * y) := by
  rfl

/-- Any group `X` equipped with a `MulDistribMulAction` by a commutative group `Γ` forms a
pre-emergent algebra under `conicalDilationOps Γ X`. -/
theorem isPreEmergentAlgebra_conical {Γ X : Type*} [CommGroup Γ] [Group X]
    [MulDistribMulAction Γ X] :
    @IsPreEmergentAlgebra Γ X _ (conicalDilationOps Γ X) :=
  @IsPreEmergentAlgebra.of_act Γ X _ (conicalDilationOps Γ X)
    (fun a x ↦ by
      simp only [conicalDilationOps_dil, inv_mul_cancel, smul_one, mul_one])
    (fun a b x y ↦ by
      simp only [conicalDilationOps_dil, inv_mul_cancel_left, mul_smul])
    (fun x y ↦ by
      simp only [conicalDilationOps_dil, one_smul, mul_inv_cancel_left])
    (fun _ _ _ ↦ rfl)

/-- The canonical dilation algebra `conicalDilationOps Γ X` of a `MulDistribMulAction` always
satisfies left-distributivity (`IsLinear`). -/
theorem isLinear_conical {Γ X : Type*} [CommGroup Γ] [Group X] [MulDistribMulAction Γ X] :
    @IsLinear Γ X (conicalDilationOps Γ X) := by
  rw [@isLinear_iff Γ X (conicalDilationOps Γ X)]
  intro a b x y z
  simp only [conicalDilationOps_dil]
  have hinv : (x * a • (x⁻¹ * y))⁻¹ = a • (y⁻¹ * x) * x⁻¹ := by
    rw [mul_inv_rev, ← smul_inv', mul_inv_rev, inv_inv]
  have hL : x⁻¹ * (y * b • (y⁻¹ * z)) = (x⁻¹ * y) * b • (y⁻¹ * z) := by
    simp only [mul_assoc]
  have hR : (x * a • (x⁻¹ * y))⁻¹ * (x * a • (x⁻¹ * z)) = a • (y⁻¹ * z) := by
    rw [hinv]
    calc
      a • (y⁻¹ * x) * x⁻¹ * (x * a • (x⁻¹ * z))
          = a • (y⁻¹ * x) * (x⁻¹ * x * a • (x⁻¹ * z)) := by simp only [mul_assoc]
      _ = a • (y⁻¹ * x) * a • (x⁻¹ * z) := by rw [inv_mul_cancel, one_mul]
      _ = a • (y⁻¹ * x * (x⁻¹ * z)) := (smul_mul' a (y⁻¹ * x) (x⁻¹ * z)).symm
      _ = a • (y⁻¹ * z) := by rw [mul_assoc, mul_inv_cancel_left]
  rw [hL, smul_mul', hR, ← mul_smul, ← mul_smul, mul_comm a b, mul_assoc]

private theorem approxDiff_conical {Γ X : Type*} [CommGroup Γ] [Group X]
    [MulDistribMulAction Γ X] (a : Γ) (x y z : X) :
    @approxDiff Γ X (conicalDilationOps Γ X) a x y z = x * a • (x⁻¹ * y) * (y⁻¹ * z) := by
  let _ : DilationOps Γ X := conicalDilationOps Γ X
  rw [approxDiff_def, conicalDilationOps_invDil, conicalDilationOps_dil, conicalDilationOps_dil]
  have h1 :
      (x * a • (x⁻¹ * y))⁻¹ * (x * a • (x⁻¹ * z)) = a • (y⁻¹ * z) := by
    rw [mul_inv_rev, ← smul_inv', mul_inv_rev, inv_inv]
    calc
      a • (y⁻¹ * x) * x⁻¹ * (x * a • (x⁻¹ * z))
          = a • (y⁻¹ * x) * (x⁻¹ * x * a • (x⁻¹ * z)) := by simp only [mul_assoc]
      _ = a • (y⁻¹ * x) * a • (x⁻¹ * z) := by rw [inv_mul_cancel, one_mul]
      _ = a • (y⁻¹ * x * (x⁻¹ * z)) := (smul_mul' a (y⁻¹ * x) (x⁻¹ * z)).symm
      _ = a • (y⁻¹ * z) := by rw [mul_assoc, mul_inv_cancel_left]
  rw [h1, inv_smul_smul, mul_assoc]

private theorem approxSum_conical {Γ X : Type*} [CommGroup Γ] [Group X]
    [MulDistribMulAction Γ X] (a : Γ) (x y z : X) :
    @approxSum Γ X (conicalDilationOps Γ X) a x y z = y * a • (y⁻¹ * x) * (x⁻¹ * z) := by
  let _ : DilationOps Γ X := conicalDilationOps Γ X
  rw [approxSum_def, conicalDilationOps_invDil, conicalDilationOps_dil, conicalDilationOps_dil]
  have hinner :
      x⁻¹ * (x * a • (x⁻¹ * y) * a • ((x * a • (x⁻¹ * y))⁻¹ * z)) =
        a • ((x⁻¹ * y) * (a • (y⁻¹ * x) * (x⁻¹ * z))) := by
    have hinv : (x * a • (x⁻¹ * y))⁻¹ * z = a • (y⁻¹ * x) * (x⁻¹ * z) := by
      rw [mul_inv_rev, ← smul_inv', mul_inv_rev, inv_inv, mul_assoc]
    rw [hinv, ← mul_assoc, inv_mul_cancel_left, ← smul_mul']
  rw [hinner, inv_smul_smul, ← mul_assoc, ← mul_assoc, mul_inv_cancel_left]

section ConicalUniform

variable {Γ : Type*} [CommGroup Γ] {abs : Filter Γ}
variable {X : Type*} [Group X] [UniformSpace X] [IsLeftUniformGroup X]
variable [MulDistribMulAction Γ X] [ContinuousConstSMul Γ X] [IsConicalGroup Γ abs X]

private theorem tendstoLocallyUniformly_approxDiff_conical :
    TendstoLocallyUniformly
      (fun a (p : X × X × X) ↦ @approxDiff Γ X (conicalDilationOps Γ X) a p.1 p.2.1 p.2.2)
      (fun p : X × X × X ↦ p.1 * p.2.1⁻¹ * p.2.2) abs := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro p₀
  rw [uniformity_eq_comap_inv_mul_nhds_one X, Filter.tendsto_comap_iff]
  have heq :
      (fun q : Γ × (X × X × X) ↦
          (q.2.1 * q.2.2.1⁻¹ * q.2.2.2)⁻¹ *
            @approxDiff Γ X (conicalDilationOps Γ X) q.1 q.2.1 q.2.2.1 q.2.2.2) =
        fun q : Γ × (X × X × X) ↦
          (q.2.2.1⁻¹ * q.2.2.2)⁻¹ * q.1 • (q.2.1⁻¹ * q.2.2.1) * (q.2.2.1⁻¹ * q.2.2.2) := by
    funext q
    rw [approxDiff_conical]
    simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  change Filter.Tendsto
      (fun q : Γ × (X × X × X) ↦
        (q.2.1 * q.2.2.1⁻¹ * q.2.2.2)⁻¹ *
          @approxDiff Γ X (conicalDilationOps Γ X) q.1 q.2.1 q.2.2.1 q.2.2.2)
      (abs ×ˢ 𝓝 p₀) (𝓝 1)
  rw [heq]
  have hsmul : Filter.Tendsto
      (fun q : Γ × (X × X × X) ↦ q.1 • (q.2.1⁻¹ * q.2.2.1))
      (abs ×ˢ 𝓝 p₀) (𝓝 (1 : X)) := by
    have hcont : Continuous (fun p : X × X × X ↦ p.1⁻¹ * p.2.1) :=
      continuous_fst.inv.mul (continuous_fst.comp continuous_snd)
    exact (IsConicalGroup.tendsto_smul_nhds_one (abs := abs) (p₀.1⁻¹ * p₀.2.1)).comp
      (Filter.tendsto_fst.prodMk (hcont.continuousAt.tendsto.comp tendsto_snd))
  have hconj : Filter.Tendsto
      (fun q : Γ × (X × X × X) ↦ q.2.2.1⁻¹ * q.2.2.2)
      (abs ×ˢ 𝓝 p₀) (𝓝 (p₀.2.1⁻¹ * p₀.2.2)) :=
    ((continuous_fst.comp continuous_snd).inv.mul
      (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp tendsto_snd
  have hmul : Filter.Tendsto
      (fun q : Γ × (X × X × X) ↦
        (q.2.2.1⁻¹ * q.2.2.2)⁻¹ * q.1 • (q.2.1⁻¹ * q.2.2.1) * (q.2.2.1⁻¹ * q.2.2.2))
      (abs ×ˢ 𝓝 p₀)
      (𝓝 ((p₀.2.1⁻¹ * p₀.2.2)⁻¹ * 1 * (p₀.2.1⁻¹ * p₀.2.2))) :=
    (hconj.inv.mul hsmul).mul hconj
  simpa only [mul_one, inv_mul_cancel] using hmul

private theorem tendstoLocallyUniformly_approxSum_conical :
    TendstoLocallyUniformly
      (fun a (p : X × X × X) ↦ @approxSum Γ X (conicalDilationOps Γ X) a p.1 p.2.1 p.2.2)
      (fun p : X × X × X ↦ p.2.1 * p.1⁻¹ * p.2.2) abs := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro p₀
  rw [uniformity_eq_comap_inv_mul_nhds_one X, Filter.tendsto_comap_iff]
  have heq :
      (fun q : Γ × (X × X × X) ↦
          (q.2.2.1 * q.2.1⁻¹ * q.2.2.2)⁻¹ *
            @approxSum Γ X (conicalDilationOps Γ X) q.1 q.2.1 q.2.2.1 q.2.2.2) =
        fun q : Γ × (X × X × X) ↦
          (q.2.1⁻¹ * q.2.2.2)⁻¹ * q.1 • (q.2.2.1⁻¹ * q.2.1) * (q.2.1⁻¹ * q.2.2.2) := by
    funext q
    rw [approxSum_conical]
    simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  change Filter.Tendsto
      (fun q : Γ × (X × X × X) ↦
        (q.2.2.1 * q.2.1⁻¹ * q.2.2.2)⁻¹ *
          @approxSum Γ X (conicalDilationOps Γ X) q.1 q.2.1 q.2.2.1 q.2.2.2)
      (abs ×ˢ 𝓝 p₀) (𝓝 1)
  rw [heq]
  have hsmul : Filter.Tendsto
      (fun q : Γ × (X × X × X) ↦ q.1 • (q.2.2.1⁻¹ * q.2.1))
      (abs ×ˢ 𝓝 p₀) (𝓝 (1 : X)) := by
    have hcont : Continuous (fun p : X × X × X ↦ p.2.1⁻¹ * p.1) :=
      (continuous_fst.comp continuous_snd).inv.mul continuous_fst
    exact (IsConicalGroup.tendsto_smul_nhds_one (abs := abs) (p₀.2.1⁻¹ * p₀.1)).comp
      (Filter.tendsto_fst.prodMk (hcont.continuousAt.tendsto.comp tendsto_snd))
  have hconj : Filter.Tendsto
      (fun q : Γ × (X × X × X) ↦ q.2.1⁻¹ * q.2.2.2)
      (abs ×ˢ 𝓝 p₀) (𝓝 (p₀.1⁻¹ * p₀.2.2)) :=
    (continuous_fst.inv.mul (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp
      tendsto_snd
  have hmul : Filter.Tendsto
      (fun q : Γ × (X × X × X) ↦
        (q.2.1⁻¹ * q.2.2.2)⁻¹ * q.1 • (q.2.2.1⁻¹ * q.2.1) * (q.2.1⁻¹ * q.2.2.2))
      (abs ×ˢ 𝓝 p₀)
      (𝓝 ((p₀.1⁻¹ * p₀.2.2)⁻¹ * 1 * (p₀.1⁻¹ * p₀.2.2))) :=
    (hconj.inv.mul hsmul).mul hconj
  simpa only [mul_one, inv_mul_cancel] using hmul

/-- Converse of the structure theorem: every left-uniform conical group `X` over `(Γ, abs)`
forms an emergent algebra under `conicalDilationOps Γ X`. -/
theorem isEmergentAlgebra_conical :
    @IsEmergentAlgebra Γ _ abs X _ (conicalDilationOps Γ X) := by
  let _ : DilationOps Γ X := conicalDilationOps Γ X
  refine
    { toIsPreEmergentAlgebra := isPreEmergentAlgebra_conical
      continuous_dil := fun a ↦ by
        change Continuous (fun p : X × X ↦ p.1 * a • (p.1⁻¹ * p.2))
        exact continuous_fst.mul
          ((continuous_const_smul a).comp (continuous_fst.inv.mul continuous_snd))
      tendstoLocallyUniformly_dil := by
        rw [tendstoLocallyUniformly_iff_forall_tendsto]
        intro p₀
        rw [uniformity_eq_comap_inv_mul_nhds_one X, Filter.tendsto_comap_iff]
        have heq :
            (fun q : Γ × (X × X) ↦ q.2.1⁻¹ * (q.2.1 * q.1 • (q.2.1⁻¹ * q.2.2))) =
              fun q : Γ × (X × X) ↦ q.1 • (q.2.1⁻¹ * q.2.2) := by
          funext q
          exact inv_mul_cancel_left q.2.1 (q.1 • (q.2.1⁻¹ * q.2.2))
        change Filter.Tendsto
            (fun q : Γ × (X × X) ↦ q.2.1⁻¹ * (q.2.1 * q.1 • (q.2.1⁻¹ * q.2.2)))
            (abs ×ˢ 𝓝 p₀) (𝓝 1)
        rw [heq]
        have hcont : Continuous (fun p : X × X ↦ p.1⁻¹ * p.2) :=
          continuous_fst.inv.mul continuous_snd
        exact (IsConicalGroup.tendsto_smul_nhds_one (abs := abs) (p₀.1⁻¹ * p₀.2)).comp
          (Filter.tendsto_fst.prodMk (hcont.continuousAt.tendsto.comp tendsto_snd))
      exists_tendstoLocallyUniformly_approxDiff :=
        ⟨fun p ↦ p.1 * p.2.1⁻¹ * p.2.2, tendstoLocallyUniformly_approxDiff_conical⟩
      exists_tendstoLocallyUniformly_approxSum :=
        ⟨fun p ↦ p.2.1 * p.1⁻¹ * p.2.2, tendstoLocallyUniformly_approxSum_conical⟩ }

/-- Explicit formula for `limDiff` of the emergent algebra associated with a Hausdorff
left-uniform conical group: `limDiff abs x y z = x * y⁻¹ * z`. -/
theorem limDiff_conical [abs.NeBot] [T2Space X] (x y z : X) :
    @limDiff Γ _ abs X _ (conicalDilationOps Γ X) isEmergentAlgebra_conical x y z =
      x * y⁻¹ * z :=
  let _ : DilationOps Γ X := conicalDilationOps Γ X
  let _ : IsEmergentAlgebra Γ abs X := isEmergentAlgebra_conical
  limDiff_eq_of_tendstoLocallyUniformly (abs := abs) tendstoLocallyUniformly_approxDiff_conical
    x y z

/-- Explicit formula for `limSum` of the emergent algebra associated with a Hausdorff
left-uniform conical group: `limSum abs x y z = y * x⁻¹ * z`. -/
theorem limSum_conical [abs.NeBot] [T2Space X] (x y z : X) :
    @limSum Γ _ abs X _ (conicalDilationOps Γ X) isEmergentAlgebra_conical x y z =
      y * x⁻¹ * z :=
  let _ : DilationOps Γ X := conicalDilationOps Γ X
  let _ : IsEmergentAlgebra Γ abs X := isEmergentAlgebra_conical
  limSum_eq_of_tendstoLocallyUniformly (abs := abs) tendstoLocallyUniformly_approxSum_conical
    x y z

end ConicalUniform

section LeftUniformConverse

/-- Any topological group `X` equipped with its canonical left uniformity
`IsTopologicalGroup.leftUniformSpace X` satisfies `IsLeftUniformGroup X`. -/
theorem isLeftUniformGroup_leftUniformSpace (X : Type*) [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] :
    @IsLeftUniformGroup X (IsTopologicalGroup.leftUniformSpace X) _ :=
  let _ : UniformSpace X := IsTopologicalGroup.leftUniformSpace X
  { toIsTopologicalGroup := ‹IsTopologicalGroup X›
    uniformity_eq := rfl }

/-- Converse of the structure theorem for any conical group `(X, •)` (without a pre-existing
uniformity), equipping `X` with `IsTopologicalGroup.leftUniformSpace X`. -/
theorem isEmergentAlgebra_conical_leftUniform
    {Γ : Type*} [CommGroup Γ] {abs : Filter Γ}
    {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [MulDistribMulAction Γ X] [ContinuousConstSMul Γ X] [IsConicalGroup Γ abs X] :
    @IsEmergentAlgebra Γ _ abs X (IsTopologicalGroup.leftUniformSpace X)
      (conicalDilationOps Γ X) :=
  @isEmergentAlgebra_conical Γ _ abs X _ (IsTopologicalGroup.leftUniformSpace X)
    (isLeftUniformGroup_leftUniformSpace X) _ _ _

end LeftUniformConverse

section ConicalRoundTrip

/-- In the tangent group at `1` of the emergent algebra associated with a conical group `X`,
scalar action recovers the original conical action `(a • x).val = a • x.val`. -/
theorem tangentConical_val_smul {Γ : Type*} [Inv Γ] {abs : Filter Γ}
    {X : Type*} [Group X] [SMul Γ X] (a : Γ) (x : TangentGroup Γ abs X (1 : X)) :
    (@HSMul.hSMul _ _ _
      (@instHSMul _ _ (@TangentGroup.instSMul Γ abs X (conicalDilationOps Γ X) (1 : X)))
      a x).val = a • x.val := by
  change DilationOps.dil (self := conicalDilationOps Γ X) a (1 : X) x.val = a • x.val
  rw [conicalDilationOps_dil, inv_one, one_mul, one_mul]

/-- Canonical homeomorphism `TangentGroup Γ abs X 1 ≃ₜ X` between the tangent conical group
at `1` and `X`. -/
def tangentConicalHomeomorph {Γ : Type*} (abs : Filter Γ) {X : Type*} [One X]
    [TopologicalSpace X] : TangentGroup Γ abs X (1 : X) ≃ₜ X :=
  TangentGroup.homeomorph

/-- Forward evaluation of `PaperLib.EmergentAlgebra.tangentConicalHomeomorph`. -/
@[simp]
theorem tangentConicalHomeomorph_apply {Γ : Type*} {abs : Filter Γ} {X : Type*} [One X]
    [TopologicalSpace X] (x : TangentGroup Γ abs X (1 : X)) :
    tangentConicalHomeomorph abs x = x.val := by
  rfl

/-- Inverse evaluation of `PaperLib.EmergentAlgebra.tangentConicalHomeomorph`. -/
@[simp]
theorem tangentConicalHomeomorph_symm_apply {Γ : Type*} {abs : Filter Γ} {X : Type*} [One X]
    [TopologicalSpace X] (x : X) :
    (tangentConicalHomeomorph abs).symm x = TangentGroup.of x := by
  rfl

/-- `PaperLib.EmergentAlgebra.tangentConicalHomeomorph` is equivariant with respect to the
`Γ`-action. -/
theorem tangentConicalHomeomorph_smul {Γ : Type*} [Inv Γ] {abs : Filter Γ}
    {X : Type*} [Group X] [TopologicalSpace X] [SMul Γ X]
    (a : Γ) (x : TangentGroup Γ abs X (1 : X)) :
    tangentConicalHomeomorph abs
      (@HSMul.hSMul _ _ _
        (@instHSMul _ _ (@TangentGroup.instSMul Γ abs X (conicalDilationOps Γ X) (1 : X)))
        a x) = a • tangentConicalHomeomorph abs x :=
  tangentConical_val_smul a x

variable {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} [abs.NeBot]
variable {X : Type*} [Group X] [UniformSpace X] [IsLeftUniformGroup X] [T2Space X]
variable [MulDistribMulAction Γ X] [ContinuousConstSMul Γ X] [IsConicalGroup Γ abs X]

/-- In the tangent group at `1` of the emergent algebra associated with a conical group `X`,
multiplication recovers the original group multiplication `(x * y).val = x.val * y.val`. -/
theorem tangentConical_val_mul (x y : TangentGroup Γ abs X (1 : X)) :
    (@HMul.hMul _ _ _
      (@instHMul _
        (@TangentGroup.instGroup Γ _ abs _ X _ _ (conicalDilationOps Γ X)
          isEmergentAlgebra_conical (1 : X)).toMul)
      x y).val = x.val * y.val := by
  let _ : DilationOps Γ X := conicalDilationOps Γ X
  let _ : IsEmergentAlgebra Γ abs X := isEmergentAlgebra_conical
  change limSum abs (1 : X) x.val y.val = x.val * y.val
  rw [limSum_conical, inv_one, mul_one]

/-- In the tangent group at `1` of the emergent algebra associated with a conical group `X`,
inversion recovers the original group inversion `x⁻¹.val = x.val⁻¹`. -/
theorem tangentConical_val_inv (x : TangentGroup Γ abs X (1 : X)) :
    (@Inv.inv _
      (@TangentGroup.instGroup Γ _ abs _ X _ _ (conicalDilationOps Γ X)
        isEmergentAlgebra_conical (1 : X)).toInv
      x).val = x.val⁻¹ := by
  let _ : DilationOps Γ X := conicalDilationOps Γ X
  let _ : IsEmergentAlgebra Γ abs X := isEmergentAlgebra_conical
  change limDiff abs (1 : X) x.val (1 : X) = x.val⁻¹
  rw [limDiff_conical, one_mul, mul_one]

/-- Canonical group isomorphism `TangentGroup Γ abs X 1 ≃* X` between the tangent conical group
at `1` of the emergent algebra associated with a conical group `X` and `X` itself. -/
noncomputable def tangentConicalMulEquiv :
    @MulEquiv (TangentGroup Γ abs X (1 : X)) X
      (@TangentGroup.instGroup Γ _ abs _ X _ _ (conicalDilationOps Γ X)
        isEmergentAlgebra_conical (1 : X)).toMul
      _ :=
  let _ : DilationOps Γ X := conicalDilationOps Γ X
  let _ : IsEmergentAlgebra Γ abs X := isEmergentAlgebra_conical
  { toEquiv := TangentGroup.equiv Γ abs X (1 : X)
    map_mul' := fun x y ↦ tangentConical_val_mul x y }

/-- Forward evaluation of `PaperLib.EmergentAlgebra.tangentConicalMulEquiv`. -/
@[simp]
theorem tangentConicalMulEquiv_apply (x : TangentGroup Γ abs X (1 : X)) :
    tangentConicalMulEquiv x = x.val := by
  rfl

/-- Inverse evaluation of `PaperLib.EmergentAlgebra.tangentConicalMulEquiv`. -/
@[simp]
theorem tangentConicalMulEquiv_symm_apply (x : X) :
    (@MulEquiv.symm _ _
      (@TangentGroup.instGroup Γ _ abs _ X _ _ (conicalDilationOps Γ X)
        isEmergentAlgebra_conical (1 : X)).toMul
      _ (tangentConicalMulEquiv (Γ := Γ) (abs := abs))) x = TangentGroup.of x := by
  rfl

/-- Equivariance of `PaperLib.EmergentAlgebra.tangentConicalMulEquiv` with respect to the
`Γ`-action. -/
theorem tangentConicalMulEquiv_smul (a : Γ) (x : TangentGroup Γ abs X (1 : X)) :
    tangentConicalMulEquiv
      (@HSMul.hSMul _ _ _
        (@instHSMul _ _ (@TangentGroup.instSMul Γ abs X (conicalDilationOps Γ X) (1 : X)))
        a x) = a • tangentConicalMulEquiv x :=
  tangentConical_val_smul a x

/-- `PaperLib.EmergentAlgebra.tangentConicalHomeomorph` preserves the tangent group
multiplication. -/
theorem tangentConicalHomeomorph_mul (x y : TangentGroup Γ abs X (1 : X)) :
    tangentConicalHomeomorph abs
      (@HMul.hMul _ _ _
        (@instHMul _
          (@TangentGroup.instGroup Γ _ abs _ X _ _ (conicalDilationOps Γ X)
            isEmergentAlgebra_conical (1 : X)).toMul)
        x y) = tangentConicalHomeomorph abs x * tangentConicalHomeomorph abs y :=
  tangentConical_val_mul x y

/-- `PaperLib.EmergentAlgebra.tangentConicalHomeomorph` preserves the tangent group inversion. -/
theorem tangentConicalHomeomorph_inv (x : TangentGroup Γ abs X (1 : X)) :
    tangentConicalHomeomorph abs
      (@Inv.inv _
        (@TangentGroup.instGroup Γ _ abs _ X _ _ (conicalDilationOps Γ X)
          isEmergentAlgebra_conical (1 : X)).toInv
        x) = (tangentConicalHomeomorph abs x)⁻¹ :=
  tangentConical_val_inv x

end ConicalRoundTrip

section LinearCharacterization

private theorem dil_approxSum_of_isLinear {Γ X : Type*} [CommGroup Γ] [DilationOps Γ X]
    [IsPreEmergentAlgebra Γ X] (hlin : IsLinear Γ X) (a c : Γ) (e x y : X) :
    DilationOps.dil a e (approxSum c e x y) =
      approxSum c e (DilationOps.dil a e x) (DilationOps.dil a e y) := by
  rw [isLinear_iff] at hlin
  rw [approxSum_def, approxSum_def, ← dil_inv (X := X) c, ← dil_inv (X := X) c]
  rw [hlin a c⁻¹ e e (DilationOps.dil c (DilationOps.dil c e x) y), dil_self]
  rw [hlin a c e (DilationOps.dil c e x) y]
  have hcomm : DilationOps.dil a e (DilationOps.dil c e x) =
      DilationOps.dil c e (DilationOps.dil a e x) := by
    rw [dil_dil, mul_comm a c, ← dil_dil]
  rw [hcomm]

variable {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} [abs.NeBot]
variable {X : Type*} [UniformSpace X] [T2Space X] [DilationOps Γ X] [IsEmergentAlgebra Γ abs X]

/-- In a linear emergent algebra, `DilationOps.dil a e` distributes over `limSum abs e` (even
without assuming `IsAbsoluteFilter abs`). -/
theorem dil_limSum_of_isLinear (hlin : IsLinear Γ X) (a : Γ) (e x y : X) :
    DilationOps.dil a e (limSum abs e x y) =
      limSum abs e (DilationOps.dil a e x) (DilationOps.dil a e y) := by
  have hdil : Continuous (fun y ↦ DilationOps.dil a e y) :=
    (IsEmergentAlgebra.continuous_dil (abs := abs) a).comp
      (continuous_const.prodMk continuous_id)
  have hlhs : Filter.Tendsto (fun c ↦ DilationOps.dil a e (approxSum c e x y)) abs
      (𝓝 (DilationOps.dil a e (limSum abs e x y))) :=
    (hdil.tendsto (limSum abs e x y)).comp
      (tendsto_approxSum_at (Γ := Γ) (abs := abs) e x y)
  have hrhs := tendsto_approxSum_at (Γ := Γ) (abs := abs) e
    (DilationOps.dil a e x) (DilationOps.dil a e y)
  have heq : (fun c : Γ ↦ DilationOps.dil a e (approxSum c e x y)) =
      fun c : Γ ↦ approxSum c e (DilationOps.dil a e x) (DilationOps.dil a e y) := by
    funext c
    exact dil_approxSum_of_isLinear hlin a c e x y
  rw [heq] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

/-- Characterization of linearity (`IsLinear`) via the tangent conical group at `e`:
`DilationOps.dil b u v = limSum abs e u (DilationOps.dil b e (limDiff abs e u v))`. -/
theorem dil_eq_tangent_of_isLinear (hlin : IsLinear Γ X) (e : X) (b : Γ) (u v : X) :
    DilationOps.dil b u v = limSum abs e u (DilationOps.dil b e (limDiff abs e u v)) := by
  have hdiff :
      limDiff abs e u (DilationOps.dil b u v) = DilationOps.dil b e (limDiff abs e u v) := by
    have hlhs := tendsto_approxDiff_at (Γ := Γ) (abs := abs) e u (DilationOps.dil b u v)
    have hrhs : Filter.Tendsto
        (fun a ↦ DilationOps.dil b (DilationOps.dil a e u) (approxDiff a e u v))
        abs (𝓝 (DilationOps.dil b e (limDiff abs e u v))) :=
      ((IsEmergentAlgebra.continuous_dil (abs := abs) b).tendsto (e, limDiff abs e u v)).comp
        ((tendsto_dil_at (Γ := Γ) (abs := abs) e u).prodMk_nhds
          (tendsto_approxDiff_at (Γ := Γ) (abs := abs) e u v))
    have heq : (fun a : Γ ↦ approxDiff a e u (DilationOps.dil b u v)) =
        fun a : Γ ↦ DilationOps.dil b (DilationOps.dil a e u) (approxDiff a e u v) := by
      funext a
      exact approxDiff_dil_of_isLinear hlin a b e u v
    rw [heq] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  have := congrArg (limSum abs e u) hdiff
  simpa only [limSum_limDiff_self] using this

/-- Characterization of linearity (`IsLinear`) inside `PaperLib.EmergentAlgebra.TangentGroup`:
`of (dil b u v) = of u * b • ((of u)⁻¹ * of v)`. -/
theorem TangentGroup.of_dil_of_isLinear (hlin : IsLinear Γ X) (e : X) (b : Γ) (u v : X) :
    (TangentGroup.of (DilationOps.dil b u v) : TangentGroup Γ abs X e) =
      TangentGroup.of u * b • ((TangentGroup.of u)⁻¹ * TangentGroup.of v) := by
  ext
  rw [TangentGroup.val_of, TangentGroup.val_mul, TangentGroup.val_of, TangentGroup.val_smul,
    ← TangentGroup.val_limDiff_eq]
  exact dil_eq_tangent_of_isLinear hlin e b u v

/-- In a linear emergent algebra, `approxSum a e u v` coincides with left translation by
`DilationOps.dil a u e` in the tangent group at `e`:
`approxSum a e u v = limSum abs e (DilationOps.dil a u e) v`. -/
theorem approxSum_eq_limSum_dil_of_isLinear (hlin : IsLinear Γ X) (e : X) (a : Γ) (u v : X) :
    approxSum a e u v = limSum abs e (DilationOps.dil a u e) v := by
  calc
    approxSum a e u v = approxSum a e u (DilationOps.dil a e (DilationOps.invDil a e v)) := by
      rw [dil_invDil]
    _ = DilationOps.dil a u (DilationOps.invDil a e v) :=
      approxSum_dil_of_isLinear hlin a e u (DilationOps.invDil a e v)
    _ = limSum abs e u (DilationOps.dil a e (limDiff abs e u (DilationOps.invDil a e v))) :=
      dil_eq_tangent_of_isLinear hlin e a u (DilationOps.invDil a e v)
    _ = limSum abs e u
          (DilationOps.dil a e (limSum abs e (limDiff abs e u e) (DilationOps.invDil a e v))) := by
      rw [limDiff_eq_limSum_inv]
    _ = limSum abs e u
          (limSum abs e (DilationOps.dil a e (limDiff abs e u e))
            (DilationOps.dil a e (DilationOps.invDil a e v))) := by
      rw [dil_limSum_of_isLinear hlin]
    _ = limSum abs e u (limSum abs e (DilationOps.dil a e (limDiff abs e u e)) v) := by
      rw [dil_invDil]
    _ = limSum abs e (limSum abs e u (DilationOps.dil a e (limDiff abs e u e))) v := by
      rw [← limSum_assoc]
    _ = limSum abs e (DilationOps.dil a u e) v := by
      rw [← dil_eq_tangent_of_isLinear hlin e a u e]

end LinearCharacterization

end ConicalEmergent

/-! ### Bruck--Murdoch--Toyoda Equivalence for Conical Groups -/

section BruckMurdochToyoda

/-- Exact commutator identity for the co-linearity deviation in `conicalDilationOps Γ X` (purely
algebraic, requiring no topology):
`colinDev a b⁻¹ 1 (invDil a 1 y) z = ⁅dil b y 1, dil a z 1⁆ * z`. -/
theorem colinDev_conical_eq_commutator
    {Γ X : Type*} [CommGroup Γ] [Group X] [MulDistribMulAction Γ X] (a b : Γ) (y z : X) :
    @colinDev Γ X (conicalDilationOps Γ X) a b⁻¹ 1
        (@DilationOps.invDil Γ X (conicalDilationOps Γ X) a 1 y) z =
      ⁅@DilationOps.dil Γ X (conicalDilationOps Γ X) b y 1,
        @DilationOps.dil Γ X (conicalDilationOps Γ X) a z 1⁆ * z := by
  let _ : DilationOps Γ X := conicalDilationOps Γ X
  rw [colinDev_def, commutatorElement_def]
  simp only [conicalDilationOps_invDil, conicalDilationOps_dil, inv_one, one_mul, mul_one,
    inv_inv, mul_inv_rev, smul_mul', ← smul_inv', ← mul_smul]
  have ha1 : a * a⁻¹ = 1 := mul_inv_cancel a
  have hb1 : b * b⁻¹ = 1 := mul_inv_cancel b
  have hba1 : b * (a * a⁻¹) = b := by rw [mul_inv_cancel, mul_one]
  have hbab : b * (a * b⁻¹) = a := by rw [mul_comm a b⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]
  have hbaba : b * (a * (b⁻¹ * a⁻¹)) = 1 := by
    rw [mul_left_comm a b⁻¹, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel]
  rw [hba1, ha1, hb1, hbab, hbaba]
  simp only [one_smul, mul_assoc, inv_mul_cancel, mul_one]

private theorem isShuffle_conical_of_commGroup
    {Γ X : Type*} [CommGroup Γ] [CommGroup X] [MulDistribMulAction Γ X] :
    @IsShuffle Γ X (conicalDilationOps Γ X) := by
  rw [@isShuffle_iff Γ X (conicalDilationOps Γ X)]
  intro a b x y u v
  simp only [conicalDilationOps_dil, mul_inv_rev, inv_inv, ← smul_inv', smul_mul',
    ← mul_smul, mul_assoc]
  rw [mul_comm b a]
  ac_rfl

private theorem isShuffle_conical_of_comm
    {Γ X : Type*} [CommGroup Γ] [Group X] [MulDistribMulAction Γ X]
    (hcomm : ∀ x y : X, x * y = y * x) :
    @IsShuffle Γ X (conicalDilationOps Γ X) :=
  @isShuffle_conical_of_commGroup Γ X _ { ‹Group X› with mul_comm := hcomm } _

/-- **Bruck--Murdoch--Toyoda Equivalence for Conical Groups**: in a Hausdorff group `X` with a
pointwise conical `MulDistribMulAction` of `(Γ, abs)` (`abs.NeBot`), commutativity of `X`,
mediality (`IsShuffle`) of `conicalDilationOps Γ X`, and right distributivity (`IsCoLinear`) of
`conicalDilationOps Γ X` are equivalent. -/
theorem conical_comm_tfae
    {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} [abs.NeBot]
    {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
    [MulDistribMulAction Γ X] (hpt : IsPointwiseConical Γ abs X) :
    List.TFAE [
      ∀ x y : X, x * y = y * x,
      @IsShuffle Γ X (conicalDilationOps Γ X),
      @IsCoLinear Γ X (conicalDilationOps Γ X)
    ] := by
  let _ : DilationOps Γ X := conicalDilationOps Γ X
  let _ : IsPreEmergentAlgebra Γ X := isPreEmergentAlgebra_conical
  tfae_have 1 → 2 := fun hcomm ↦ isShuffle_conical_of_comm hcomm
  tfae_have 2 → 3 := fun hshuf ↦ IsShuffle.isCoLinear hshuf
  tfae_have 3 → 1 := by
    intro hcolin y z
    have hdev : ∀ a b : Γ,
        ⁅DilationOps.dil b y (1 : X), DilationOps.dil a z (1 : X)⁆ * z = z := by
      intro a b
      rw [← colinDev_conical_eq_commutator a b y z]
      exact (isCoLinear_iff_colinDev_eq.mp hcolin) a b⁻¹ 1 (DilationOps.invDil a 1 y) z
    have hcomm_ab : ∀ a b : Γ,
        DilationOps.dil b y (1 : X) * DilationOps.dil a z (1 : X) =
          DilationOps.dil a z (1 : X) * DilationOps.dil b y (1 : X) := by
      intro a b
      have h1 : ⁅DilationOps.dil b y (1 : X), DilationOps.dil a z (1 : X)⁆ = 1 :=
        mul_eq_right.mp (hdev a b)
      rwa [commutatorElement_def, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
    have hlim_z : ∀ c : X,
        Filter.Tendsto (fun a : Γ ↦ DilationOps.dil a c (1 : X)) abs (𝓝 c) := by
      intro c
      have heq : (fun a : Γ ↦ DilationOps.dil a c (1 : X)) = fun a : Γ ↦ c * a • c⁻¹ := by
        funext a
        change c * a • (c⁻¹ * 1) = c * a • c⁻¹
        rw [mul_one]
      rw [heq]
      simpa only [mul_one] using tendsto_const_nhds.mul (hpt c⁻¹)
    have hcomm_b : ∀ b : Γ, DilationOps.dil b y (1 : X) * z = z * DilationOps.dil b y (1 : X) := by
      intro b
      have hlhs : Filter.Tendsto (fun a : Γ ↦ DilationOps.dil b y (1 : X) * DilationOps.dil a z 1)
          abs (𝓝 (DilationOps.dil b y (1 : X) * z)) :=
        tendsto_const_nhds.mul (hlim_z z)
      have hrhs : Filter.Tendsto (fun a : Γ ↦ DilationOps.dil a z (1 : X) * DilationOps.dil b y 1)
          abs (𝓝 (z * DilationOps.dil b y (1 : X))) :=
        (hlim_z z).mul tendsto_const_nhds
      have heq : (fun a : Γ ↦ DilationOps.dil b y (1 : X) * DilationOps.dil a z 1) =
          fun a : Γ ↦ DilationOps.dil a z (1 : X) * DilationOps.dil b y 1 := by
        funext a
        exact hcomm_ab a b
      rw [heq] at hlhs
      exact tendsto_nhds_unique hlhs hrhs
    have hlhs : Filter.Tendsto (fun b : Γ ↦ DilationOps.dil b y (1 : X) * z) abs (𝓝 (y * z)) :=
      (hlim_z y).mul tendsto_const_nhds
    have hrhs : Filter.Tendsto (fun b : Γ ↦ z * DilationOps.dil b y (1 : X)) abs (𝓝 (z * y)) :=
      tendsto_const_nhds.mul (hlim_z y)
    have heq : (fun b : Γ ↦ DilationOps.dil b y (1 : X) * z) =
        fun b : Γ ↦ z * DilationOps.dil b y (1 : X) := by
      funext b
      exact hcomm_b b
    rw [heq] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  tfae_finish

/-- A Hausdorff pointwise conical group `X` is commutative if and only if `conicalDilationOps Γ X`
satisfies `IsShuffle`. -/
theorem conical_comm_iff_isShuffle
    {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} [abs.NeBot]
    {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
    [MulDistribMulAction Γ X] (hpt : IsPointwiseConical Γ abs X) :
    (∀ x y : X, x * y = y * x) ↔ @IsShuffle Γ X (conicalDilationOps Γ X) :=
  (conical_comm_tfae hpt).out 1 2

/-- In a Hausdorff pointwise conical group `X`, `conicalDilationOps Γ X` satisfies `IsShuffle`
if and only if it satisfies `IsCoLinear`. -/
theorem conical_isShuffle_iff_isCoLinear
    {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} [abs.NeBot]
    {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
    [MulDistribMulAction Γ X] (hpt : IsPointwiseConical Γ abs X) :
    @IsShuffle Γ X (conicalDilationOps Γ X) ↔ @IsCoLinear Γ X (conicalDilationOps Γ X) :=
  (conical_comm_tfae hpt).out 2 3

/-- A Hausdorff pointwise conical group `X` is commutative if and only if `conicalDilationOps Γ X`
satisfies `IsCoLinear`. -/
theorem conical_comm_iff_isCoLinear
    {Γ : Type*} [CommGroup Γ] {abs : Filter Γ} [abs.NeBot]
    {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
    [MulDistribMulAction Γ X] (hpt : IsPointwiseConical Γ abs X) :
    (∀ x y : X, x * y = y * x) ↔ @IsCoLinear Γ X (conicalDilationOps Γ X) :=
  (conical_comm_tfae hpt).out 1 3

end BruckMurdochToyoda

/-! ### Nontrivial Conical Group Witness -/

section RealWitness

@[instance_reducible]
private noncomputable def realPosMulDistribMulAction :
    MulDistribMulAction {a : ℝ // 0 < a} (Multiplicative ℝ) where
  smul a x := Multiplicative.ofAdd ((a : ℝ) * Multiplicative.toAdd x)
  one_smul x := by
    change Multiplicative.ofAdd (((1 : {r : ℝ // 0 < r}) : ℝ) * Multiplicative.toAdd x) = x
    simp
  mul_smul a b x := by
    change Multiplicative.ofAdd (((a * b : {r : ℝ // 0 < r}) : ℝ) * Multiplicative.toAdd x) =
      Multiplicative.ofAdd ((a : ℝ) * ((b : ℝ) * Multiplicative.toAdd x))
    have hmul : ((a * b : {r : ℝ // 0 < r}) : ℝ) = (a : ℝ) * (b : ℝ) := rfl
    rw [hmul, mul_assoc]
  smul_one a := by
    change Multiplicative.ofAdd ((a : ℝ) * (0 : ℝ)) = 1
    simp
  smul_mul a x y := by
    change Multiplicative.ofAdd ((a : ℝ) * (Multiplicative.toAdd x + Multiplicative.toAdd y)) =
      Multiplicative.ofAdd ((a : ℝ) * Multiplicative.toAdd x + (a : ℝ) * Multiplicative.toAdd y)
    rw [mul_add]

private theorem realPosContinuousConstSMul :
    @ContinuousConstSMul {a : ℝ // 0 < a} (Multiplicative ℝ) _ realPosMulDistribMulAction.toSMul :=
  let _ : SMul {a : ℝ // 0 < a} (Multiplicative ℝ) := realPosMulDistribMulAction.toSMul
  { continuous_const_smul := fun a ↦ by
      change Continuous (fun x : ℝ ↦ (a : ℝ) * x)
      fun_prop }

private theorem realPosIsConicalGroup :
    @IsConicalGroup {a : ℝ // 0 < a} _ posRealAbs (Multiplicative ℝ) _ _ _
      realPosMulDistribMulAction realPosContinuousConstSMul :=
  let _ : MulDistribMulAction {a : ℝ // 0 < a} (Multiplicative ℝ) := realPosMulDistribMulAction
  let _ : ContinuousConstSMul {a : ℝ // 0 < a} (Multiplicative ℝ) := realPosContinuousConstSMul
  { tendsto_smul_nhds_one := fun x₀ ↦ by
      change Filter.Tendsto
        (fun q : {a : ℝ // 0 < a} × ℝ ↦ (q.1 : ℝ) * q.2)
        (posRealAbs ×ˢ 𝓝 (Multiplicative.toAdd x₀)) (𝓝 (0 : ℝ))
      have hfst : Filter.Tendsto (fun q : {a : ℝ // 0 < a} × ℝ ↦ (q.1 : ℝ))
          (posRealAbs ×ˢ 𝓝 (Multiplicative.toAdd x₀)) (𝓝 0) :=
        tendsto_coe_posRealAbs_nhds.comp Filter.tendsto_fst
      have hsnd : Filter.Tendsto (fun q : {a : ℝ // 0 < a} × ℝ ↦ q.2)
          (posRealAbs ×ˢ 𝓝 (Multiplicative.toAdd x₀)) (𝓝 (Multiplicative.toAdd x₀)) :=
        Filter.tendsto_snd
      simpa only [zero_mul] using hfst.mul hsnd }

/-- Nontrivial Hausdorff conical group witness `(Multiplicative ℝ, ·)` over
`({a : ℝ // 0 < a}, posRealAbs)`. -/
theorem exists_nontrivial_conicalGroup_real :
    ∃ (X : Type) (_ : Group X) (_ : TopologicalSpace X) (_ : IsTopologicalGroup X)
      (_ : T2Space X) (_ : Nontrivial X)
      (_ : MulDistribMulAction {a : ℝ // 0 < a} X)
      (_ : ContinuousConstSMul {a : ℝ // 0 < a} X),
      IsConicalGroup {a : ℝ // 0 < a} posRealAbs X :=
  ⟨Multiplicative ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    realPosMulDistribMulAction, realPosContinuousConstSMul, realPosIsConicalGroup⟩

end RealWitness

end PaperLib.EmergentAlgebra
