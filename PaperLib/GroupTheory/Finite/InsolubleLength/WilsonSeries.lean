module

public import PaperLib.GroupTheory.Finite.InsolubleLength.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ProC

import Mathlib.CategoryTheory.CofilteredSystem
import TauCeti.Topology.Algebra.Group.Profinite.Limit

/-!
# Cartesian Products of Simple Groups and Wilson's Series Theorem

This module develops topological Cartesian products of finite discrete nonabelian simple groups
(`PaperLib.ProfiniteGrp.IsCartesianNonabelianSimple`) and proves Wilson's two structural lemmas
for profinite groups of bounded finite-quotient insoluble length (`[Wil83, Lemmas 2–3]`):

1. **Cartesian nonabelian simple profinite groups**
   (`PaperLib.ProfiniteGrp.IsCartesianNonabelianSimple`): universe-polymorphic invariance under
   `ContinuousMulEquiv`, absorption of arbitrary-universe products via open normal coordinate
   kernels, closure under finite nonabelian simple products, arbitrary products, and binary
   products, plus centerlessness and non-commutativity when nontrivial.
2. **Wilson's Lemma 3**
   (`PaperLib.ProfiniteGrp.isCartesianNonabelianSimple_of_forall_openNormalSubgroup`): any
   profinite group $H$ whose continuous finite quotients $H/U$ are all finite direct products of
   finite nonabelian simple groups is topologically isomorphic to a Cartesian product
   $\prod_{M \in \mathcal{M}} H/M$ of finite discrete nonabelian simple groups.
3. **Wilson's Lemma 2**
   (`PaperLib.ProfiniteGrp.exists_closed_normal_series_of_bounded_insolubleLength`): any profinite
   group $G$ satisfying $\lambda(G/U) \le h$ for all open normal subgroups $U \trianglelefteq_o G$
   admits a closed normal series $1 = S_0 \le S_1 \le \cdots \le S_{2h+1} = G$ whose even factors
   are prosoluble and whose odd factors are Cartesian products of finite discrete nonabelian simple
   groups.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.ProfiniteGrp.IsCartesianNonabelianSimple`: topological groups isomorphic to a
  Cartesian product of finite discrete nonabelian simple groups.

## Main results

- `PaperLib.ProfiniteGrp.isCartesianNonabelianSimple_def`,
  `PaperLib.ProfiniteGrp.isCartesianNonabelianSimple_iff`,
  `PaperLib.ProfiniteGrp.IsCartesianNonabelianSimple.isTopologicalGroup`,
  `PaperLib.ProfiniteGrp.IsCartesianNonabelianSimple.compactSpace`,
  `PaperLib.ProfiniteGrp.IsCartesianNonabelianSimple.totallyDisconnectedSpace`,
  `PaperLib.ProfiniteGrp.IsCartesianNonabelianSimple.center_eq_bot`,
  `PaperLib.ProfiniteGrp.IsCartesianNonabelianSimple.not_isMulCommutative_of_nontrivial`,
  `PaperLib.ProfiniteGrp.IsCartesianNonabelianSimple.of_continuousMulEquiv_pi`,
  `PaperLib.ProfiniteGrp.IsCartesianNonabelianSimple.of_continuousMulEquiv`,
  `PaperLib.ContinuousMulEquiv.isCartesianNonabelianSimple_iff`,
  `PaperLib.ProfiniteGrp.IsCartesianNonabelianSimple.of_subsingleton`,
  `PaperLib.ProfiniteGrp.IsCartesianNonabelianSimple.of_isNonabelianSimple`,
  `PaperLib.ProfiniteGrp.IsCartesianNonabelianSimple.of_finite_isNonabelianSimpleProd`,
  `PaperLib.ProfiniteGrp.IsCartesianNonabelianSimple.pi`,
  `PaperLib.ProfiniteGrp.IsCartesianNonabelianSimple.prod`: topological/algebraic properties and
  closure under topological isomorphisms and products.
- `PaperLib.ProfiniteGrp.IsCartesianNonabelianSimple.isNonabelianSimpleProd_quotient`,
  `PaperLib.ProfiniteGrp.isCartesianNonabelianSimple_of_forall_openNormalSubgroup`,
  `PaperLib.ProfiniteGrp.isCartesianNonabelianSimple_iff_forall_openNormalSubgroup`: Wilson's
  Lemma 3 and its converse.
- `PaperLib.ProfiniteGrp.isProC_finiteGroupClassSolvable_iff`,
  `PaperLib.ProfiniteGrp.exists_closed_normal_series_of_bounded_insolubleLength`: prosoluble
  quotient characterization and Wilson's Lemma 2.
- `PaperLib.ProfiniteGrp.isCartesianNonabelianSimple_alternatingGroup_fin_five`,
  `PaperLib.ProfiniteGrp.isCartesianNonabelianSimple_nat_fun_alternatingGroup_fin_five`,
  `PaperLib.ProfiniteGrp.not_isCartesianNonabelianSimple_multiplicative_zmod_two`: concrete
  positive and negative witnesses.

## References

- J. S. Wilson, *On the structure of compact torsion groups*, Monatsh. Math. 96 (1983), 57–66,
  `doi:10.1007/bf01298934`.
- J. S. Wilson, *Profinite Groups*, Oxford University Press, 1998,
  `doi:10.1093/oso/9780198500827.001.0001`.
- L. Ribes and P. Zalesskii, *Profinite Groups*, 2nd ed., Springer, 2010,
  `doi:10.1007/978-3-642-01642-4`.
-/

public section

namespace PaperLib

open CategoryTheory

universe u v w

/-! ### Cartesian products of finite discrete nonabelian simple groups -/

namespace ProfiniteGrp

/-- A topological group $H$ is a *Cartesian product of finite discrete nonabelian simple groups* if
$H \simeq_t^* \prod_{i \in I} S_i$ for a family of finite discrete nonabelian simple groups $S_i$.
-/
@[expose]
def IsCartesianNonabelianSimple (H : Type u) [Group H] [TopologicalSpace H] : Prop :=
  ∃ (I : Type u) (S : I → Type u) (_ : ∀ i, Group (S i)) (_ : ∀ i, TopologicalSpace (S i)),
    (∀ i, Finite (S i) ∧ DiscreteTopology (S i) ∧ _root_.Group.IsNonabelianSimple (S i)) ∧
      Nonempty (H ≃ₜ* (∀ i, S i))

/-- Definitional equality unfolding `PaperLib.ProfiniteGrp.IsCartesianNonabelianSimple`. -/
theorem isCartesianNonabelianSimple_def (H : Type u) [Group H] [TopologicalSpace H] :
    IsCartesianNonabelianSimple H =
      ∃ (I : Type u) (S : I → Type u) (_ : ∀ i, Group (S i)) (_ : ∀ i, TopologicalSpace (S i)),
        (∀ i, Finite (S i) ∧ DiscreteTopology (S i) ∧ _root_.Group.IsNonabelianSimple (S i)) ∧
          Nonempty (H ≃ₜ* (∀ i, S i)) :=
  rfl

/-- Characterization of `PaperLib.ProfiniteGrp.IsCartesianNonabelianSimple` as a topological
isomorphism to a Cartesian product of finite discrete nonabelian simple groups. -/
@[grind =]
theorem isCartesianNonabelianSimple_iff {H : Type u} [Group H] [TopologicalSpace H] :
    IsCartesianNonabelianSimple H ↔
      ∃ (I : Type u) (S : I → Type u) (_ : ∀ i, Group (S i)) (_ : ∀ i, TopologicalSpace (S i)),
        (∀ i, Finite (S i) ∧ DiscreteTopology (S i) ∧ _root_.Group.IsNonabelianSimple (S i)) ∧
          Nonempty (H ≃ₜ* (∀ i, S i)) :=
  Iff.rfl

private theorem discreteIsTopologicalGroup (S : Type*) [Group S] [TopologicalSpace S]
    [DiscreteTopology S] : IsTopologicalGroup S where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

private noncomputable def discreteMulEquivToContinuousMulEquiv {G H : Type*}
    [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [Group H] [TopologicalSpace H] [DiscreteTopology H] (e : G ≃* H) : G ≃ₜ* H :=
  e.toContinuousMulEquiv fun _ ↦ ⟨fun _ ↦ isOpen_discrete _, fun _ ↦ isOpen_discrete _⟩

@[reducible]
private def sumProdType {I₁ : Type u} {I₂ : Type v} (S₁ : I₁ → Type u) (S₂ : I₂ → Type v) :
    I₁ ⊕ I₂ → Type (max u v)
  | Sum.inl i => ULift.{v} (S₁ i)
  | Sum.inr j => ULift.{u} (S₂ j)

@[instance_reducible]
private def sumProdGroup {I₁ : Type u} {I₂ : Type v} {S₁ : I₁ → Type u} {S₂ : I₂ → Type v}
    [∀ i, Group (S₁ i)] [∀ j, Group (S₂ j)] : ∀ k, Group (sumProdType S₁ S₂ k)
  | Sum.inl _ => inferInstance
  | Sum.inr _ => inferInstance

@[instance_reducible]
private def sumProdTopologicalSpace {I₁ : Type u} {I₂ : Type v} {S₁ : I₁ → Type u}
    {S₂ : I₂ → Type v} [∀ i, TopologicalSpace (S₁ i)] [∀ j, TopologicalSpace (S₂ j)] :
    ∀ k, TopologicalSpace (sumProdType S₁ S₂ k)
  | Sum.inl _ => inferInstance
  | Sum.inr _ => inferInstance

namespace IsCartesianNonabelianSimple

section Properties

variable {H : Type u} [Group H] [TopologicalSpace H] (hH : IsCartesianNonabelianSimple H)

include hH

/-- Every `PaperLib.ProfiniteGrp.IsCartesianNonabelianSimple` group is a topological group. -/
theorem isTopologicalGroup : IsTopologicalGroup H := by
  obtain ⟨_, S, _, _, hS, ⟨e⟩⟩ := hH
  have : ∀ i, DiscreteTopology (S i) := fun i ↦ (hS i).2.1
  have : ∀ i, IsTopologicalGroup (S i) := fun i ↦ discreteIsTopologicalGroup (S i)
  exact e.toHomeomorph.isInducing.isTopologicalGroup e.toMulEquiv.toMonoidHom

/-- Every `PaperLib.ProfiniteGrp.IsCartesianNonabelianSimple` group is compact. -/
theorem compactSpace : CompactSpace H := by
  obtain ⟨_, S, _, _, hS, ⟨e⟩⟩ := hH
  have : ∀ i, Finite (S i) := fun i ↦ (hS i).1
  have : ∀ i, CompactSpace (S i) := fun _ ↦ Finite.compactSpace
  exact e.symm.toHomeomorph.compactSpace

/-- Every `PaperLib.ProfiniteGrp.IsCartesianNonabelianSimple` group is totally disconnected. -/
theorem totallyDisconnectedSpace : TotallyDisconnectedSpace H := by
  obtain ⟨_, S, _, _, hS, ⟨e⟩⟩ := hH
  have : ∀ i, DiscreteTopology (S i) := fun i ↦ (hS i).2.1
  have : ∀ i, TotallyDisconnectedSpace (S i) := fun _ ↦ inferInstance
  exact e.symm.toHomeomorph.totallyDisconnectedSpace

/-- Every `PaperLib.ProfiniteGrp.IsCartesianNonabelianSimple` group has trivial center. -/
theorem center_eq_bot : _root_.Subgroup.center H = ⊥ := by
  classical
  obtain ⟨I, S, _, _, hS, ⟨e⟩⟩ := hH
  have : ∀ i, _root_.Group.IsNonabelianSimple (S i) := fun i ↦ (hS i).2.2
  rw [eq_bot_iff]; intro x hx; rw [_root_.Subgroup.mem_bot]
  apply e.injective
  ext i
  have hZ : e x i ∈ _root_.Subgroup.center (S i) :=
    _root_.Subgroup.mem_center_iff.mpr fun s ↦ by
      obtain ⟨y, hy⟩ := e.surjective (Function.update 1 i s)
      have hxy := congrArg e (_root_.Subgroup.mem_center_iff.mp hx y)
      have hco := congrFun hxy i
      simpa [hy, map_mul] using hco
  rw [_root_.Group.IsNonabelianSimple.center_eq_bot, _root_.Subgroup.mem_bot] at hZ
  simpa using hZ

/-- A nontrivial `PaperLib.ProfiniteGrp.IsCartesianNonabelianSimple` group is non-commutative. -/
theorem not_isMulCommutative_of_nontrivial [Nontrivial H] : ¬ IsMulCommutative H := by
  intro hcomm
  have htop : _root_.Subgroup.center H = ⊤ := _root_.Subgroup.center_eq_top_iff.mpr hcomm
  rw [hH.center_eq_bot] at htop
  exact bot_ne_top htop

end Properties

/-- Any group topologically isomorphic to a Cartesian product of finite discrete nonabelian simple
groups (over index and factor types in arbitrary universes) satisfies
`PaperLib.ProfiniteGrp.IsCartesianNonabelianSimple`. -/
theorem of_continuousMulEquiv_pi {H : Type u} [Group H] [TopologicalSpace H]
    {I : Type v} {S : I → Type w} [∀ i, Group (S i)] [∀ i, TopologicalSpace (S i)]
    (hS : ∀ i, Finite (S i) ∧ DiscreteTopology (S i) ∧ _root_.Group.IsNonabelianSimple (S i))
    (e : H ≃ₜ* (∀ i, S i)) :
    IsCartesianNonabelianSimple H := by
  classical
  have : ∀ i, DiscreteTopology (S i) := fun i ↦ (hS i).2.1
  have : ∀ i, IsTopologicalGroup (S i) := fun i ↦ discreteIsTopologicalGroup (S i)
  have htopH : IsTopologicalGroup H :=
    e.toHomeomorph.isInducing.isTopologicalGroup e.toMulEquiv.toMonoidHom
  let φ (i : I) : H →* S i := (_root_.Pi.evalMonoidHom S i).comp e.toMulEquiv.toMonoidHom
  have hφ_cont (i : I) : Continuous (φ i) := (continuous_apply i).comp e.continuous
  have hφ_surj (i : I) : Function.Surjective (φ i) := fun s ↦
    ⟨e.symm (_root_.Pi.mulSingle i s), by simp [φ]⟩
  let M (i : I) : OpenNormalSubgroup H :=
    { toSubgroup := (φ i).ker
      isOpen' := (isOpen_discrete {(1 : S i)}).preimage (hφ_cont i)
      isNormal' := (φ i).normal_ker }
  have hM_inj : Function.Injective M := by
    intro i j hij
    by_contra hne
    have : _root_.Group.IsNonabelianSimple (S i) := (hS i).2.2
    obtain ⟨s, hs⟩ := exists_ne (1 : S i)
    let x := e.symm (_root_.Pi.mulSingle i s)
    have hxi : x ∉ (M i).toSubgroup := by
      change φ i x ≠ 1
      simpa [φ, x] using hs
    have hxj : x ∈ (M j).toSubgroup := by
      change φ j x = 1
      simp [φ, x, Ne.symm hne]
    exact hxi (hij ▸ hxj)
  let I' : Type u := Set.range M
  let σ : I ≃ I' := Equiv.ofInjective M hM_inj
  let S' (u : I') : Type u := H ⧸ u.1.toSubgroup
  have hS'_eq (u : I') : (M (σ.symm u)).toSubgroup = u.1.toSubgroup :=
    congrArg (fun p : I' ↦ p.1.toSubgroup) (σ.apply_symm_apply u)
  let eqU (u : I') : S' u ≃* S (σ.symm u) :=
    (QuotientGroup.quotientMulEquivOfEq (hS'_eq u).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective (φ (σ.symm u)) (hφ_surj (σ.symm u)))
  have hdiscS' (u : I') : DiscreteTopology (S' u) := QuotientGroup.discreteTopology u.1.isOpen
  let ceqU (u : I') : S' u ≃ₜ* S (σ.symm u) :=
    discreteMulEquivToContinuousMulEquiv (eqU u)
  let eLeft : (∀ i, S i) ≃ₜ* (∀ u : I', S (σ.symm u)) :=
    _root_.ContinuousMulEquiv.mk' (Homeomorph.piCongrLeft σ.symm).symm fun _ _ ↦ rfl
  let eRight : (∀ u : I', S (σ.symm u)) ≃ₜ* (∀ u : I', S' u) :=
    { _root_.MulEquiv.piCongrRight fun u ↦ (ceqU u).symm.toMulEquiv with
      continuous_toFun := continuous_pi fun u ↦ (ceqU u).symm.continuous.comp (continuous_apply u)
      continuous_invFun := continuous_pi fun u ↦ (ceqU u).continuous.comp (continuous_apply u) }
  refine ⟨I', S', inferInstance, inferInstance, fun u ↦ ⟨?_, hdiscS' u, ?_⟩,
    ⟨e.trans (eLeft.trans eRight)⟩⟩
  · have : Finite (S (σ.symm u)) := (hS (σ.symm u)).1
    exact Finite.of_equiv _ (eqU u).symm.toEquiv
  · have : _root_.Group.IsNonabelianSimple (S (σ.symm u)) := (hS (σ.symm u)).2.2
    exact _root_.Group.IsNonabelianSimple.of_mulEquiv (eqU u).symm

/-- Topological group isomorphisms preserve `PaperLib.ProfiniteGrp.IsCartesianNonabelianSimple`
across arbitrary universes. -/
theorem of_continuousMulEquiv {H₁ : Type u} {H₂ : Type v} [Group H₁] [TopologicalSpace H₁]
    [Group H₂] [TopologicalSpace H₂] (hH₁ : IsCartesianNonabelianSimple H₁) (e : H₁ ≃ₜ* H₂) :
    IsCartesianNonabelianSimple H₂ := by
  obtain ⟨_, _, _, _, hS, ⟨e₁⟩⟩ := hH₁
  exact of_continuousMulEquiv_pi hS (e.symm.trans e₁)

/-- Every trivial topological group is `PaperLib.ProfiniteGrp.IsCartesianNonabelianSimple` (as the
empty product). -/
theorem of_subsingleton {H : Type u} [Group H] [TopologicalSpace H] [Subsingleton H] :
    IsCartesianNonabelianSimple H := by
  let S : PEmpty.{u + 1} → Type u := PEmpty.elim
  let _ : ∀ i, Group (S i) := fun i ↦ i.elim
  let _ : ∀ i, TopologicalSpace (S i) := fun i ↦ i.elim
  refine ⟨PEmpty.{u + 1}, S, inferInstance, inferInstance, fun i ↦ i.elim, ⟨?_⟩⟩
  exact
    { toFun := fun _ i ↦ i.elim
      invFun := fun _ ↦ 1
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ funext fun i ↦ i.elim
      map_mul' := fun _ _ ↦ funext fun i ↦ i.elim
      continuous_toFun := continuous_pi fun i ↦ i.elim
      continuous_invFun := continuous_const }

/-- Every finite discrete nonabelian simple group is
`PaperLib.ProfiniteGrp.IsCartesianNonabelianSimple`. -/
theorem of_isNonabelianSimple {H : Type u} [Group H] [TopologicalSpace H]
    [Finite H] [DiscreteTopology H] [hH : _root_.Group.IsNonabelianSimple H] :
    IsCartesianNonabelianSimple H :=
  of_continuousMulEquiv_pi (I := PUnit.{u + 1}) (S := fun _ ↦ H)
    (fun _ ↦ ⟨‹_›, ‹_›, hH⟩)
    { toFun := fun x _ ↦ x
      invFun := fun f ↦ f PUnit.unit
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_pi fun _ ↦ continuous_id
      continuous_invFun := continuous_apply PUnit.unit }

/-- Every finite discrete direct product of finite nonabelian simple groups is
`PaperLib.ProfiniteGrp.IsCartesianNonabelianSimple`. -/
theorem of_finite_isNonabelianSimpleProd {H : Type u} [Group H] [TopologicalSpace H]
    [DiscreteTopology H] (hH : Group.IsNonabelianSimpleProd H) :
    IsCartesianNonabelianSimple H := by
  obtain ⟨k, S, _, hS, ⟨e⟩⟩ := hH
  let _ : ∀ i, TopologicalSpace (S i) := fun _ ↦ ⊥
  have : ∀ i, DiscreteTopology (S i) := fun _ ↦ ⟨rfl⟩
  have : DiscreteTopology (∀ i, S i) := _root_.Pi.discreteTopology
  exact of_continuousMulEquiv_pi (fun i ↦ ⟨(hS i).1, inferInstance, (hS i).2⟩)
    (discreteMulEquivToContinuousMulEquiv e)

/-- Arbitrary Cartesian products preserve `PaperLib.ProfiniteGrp.IsCartesianNonabelianSimple`. -/
theorem pi {ι : Type w} {H : ι → Type v} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    (hH : ∀ i, IsCartesianNonabelianSimple (H i)) :
    IsCartesianNonabelianSimple (∀ i, H i) := by
  classical
  choose I S instG instT hS he using hH
  let eProd : (∀ i, H i) ≃ₜ* (∀ p : Σ i, I i, S p.1 p.2) :=
    { toFun := fun f p ↦ (he p.1).some (f p.1) p.2
      invFun := fun g i ↦ (he i).some.symm (fun j ↦ g ⟨i, j⟩)
      left_inv := fun f ↦ funext fun i ↦ by
        simp [(he i).some.symm_apply_apply]
      right_inv := fun g ↦ funext fun ⟨i, j⟩ ↦ by
        simp [(he i).some.apply_symm_apply]
      map_mul' := fun f₁ f₂ ↦ funext fun ⟨i, j⟩ ↦ by
        simp [map_mul]
      continuous_toFun := continuous_pi fun ⟨i, j⟩ ↦
        (continuous_apply j).comp ((he i).some.continuous.comp (continuous_apply i))
      continuous_invFun := continuous_pi fun i ↦
        (he i).some.symm.continuous.comp (continuous_pi fun j ↦
          continuous_apply (⟨i, j⟩ : Σ a, I a)) }
  exact of_continuousMulEquiv_pi (fun p ↦ hS p.1 p.2) eProd

/-- Binary products preserve `PaperLib.ProfiniteGrp.IsCartesianNonabelianSimple` across independent
universes. -/
theorem prod {H₁ : Type u} {H₂ : Type v} [Group H₁] [TopologicalSpace H₁]
    [Group H₂] [TopologicalSpace H₂] (h₁ : IsCartesianNonabelianSimple H₁)
    (h₂ : IsCartesianNonabelianSimple H₂) :
    IsCartesianNonabelianSimple (H₁ × H₂) := by
  obtain ⟨I₁, S₁, _, _, hS₁, ⟨e₁⟩⟩ := h₁
  obtain ⟨I₂, S₂, _, _, hS₂, ⟨e₂⟩⟩ := h₂
  let _ := sumProdGroup (S₁ := S₁) (S₂ := S₂)
  let _ := sumProdTopologicalSpace (S₁ := S₁) (S₂ := S₂)
  have hS : ∀ k, Finite (sumProdType S₁ S₂ k) ∧ DiscreteTopology (sumProdType S₁ S₂ k) ∧
      _root_.Group.IsNonabelianSimple (sumProdType S₁ S₂ k)
    | Sum.inl i => by
      have : Finite (S₁ i) := (hS₁ i).1
      have : DiscreteTopology (S₁ i) := (hS₁ i).2.1
      have : _root_.Group.IsNonabelianSimple (S₁ i) := (hS₁ i).2.2
      exact ⟨inferInstance, inferInstance,
        _root_.Group.IsNonabelianSimple.of_mulEquiv _root_.MulEquiv.ulift.symm⟩
    | Sum.inr j => by
      have : Finite (S₂ j) := (hS₂ j).1
      have : DiscreteTopology (S₂ j) := (hS₂ j).2.1
      have : _root_.Group.IsNonabelianSimple (S₂ j) := (hS₂ j).2.2
      exact ⟨inferInstance, inferInstance,
        _root_.Group.IsNonabelianSimple.of_mulEquiv _root_.MulEquiv.ulift.symm⟩
  let e : (H₁ × H₂) ≃ₜ* (∀ k, sumProdType S₁ S₂ k) :=
    { toFun := fun p k ↦ match k with
        | Sum.inl i => ULift.up (e₁ p.1 i)
        | Sum.inr j => ULift.up (e₂ p.2 j)
      invFun := fun g ↦ (e₁.symm (fun i ↦ (g (Sum.inl i)).down),
        e₂.symm (fun j ↦ (g (Sum.inr j)).down))
      left_inv := fun p ↦ Prod.ext (e₁.symm_apply_apply p.1) (e₂.symm_apply_apply p.2)
      right_inv := fun g ↦ funext fun k ↦ match k with
        | Sum.inl i => congrArg ULift.up (congrFun (e₁.apply_symm_apply _) i)
        | Sum.inr j => congrArg ULift.up (congrFun (e₂.apply_symm_apply _) j)
      map_mul' := fun p q ↦ funext fun k ↦ match k with
        | Sum.inl i => congrArg ULift.up (congrFun (map_mul e₁ p.1 q.1) i)
        | Sum.inr j => congrArg ULift.up (congrFun (map_mul e₂ p.2 q.2) j)
      continuous_toFun := continuous_pi fun k ↦ match k with
        | Sum.inl i =>
            continuous_uliftUp.comp ((continuous_apply i).comp (e₁.continuous.comp continuous_fst))
        | Sum.inr j =>
            continuous_uliftUp.comp ((continuous_apply j).comp (e₂.continuous.comp continuous_snd))
      continuous_invFun := (e₁.symm.continuous.comp (continuous_pi fun i ↦
          continuous_uliftDown.comp (continuous_apply (Sum.inl i)))).prodMk
        (e₂.symm.continuous.comp (continuous_pi fun j ↦
          continuous_uliftDown.comp (continuous_apply (Sum.inr j)))) }
  exact of_continuousMulEquiv_pi hS e

end IsCartesianNonabelianSimple

end ProfiniteGrp

namespace ContinuousMulEquiv

/-- Two topologically isomorphic groups simultaneously satisfy
`PaperLib.ProfiniteGrp.IsCartesianNonabelianSimple`. -/
theorem isCartesianNonabelianSimple_iff {H₁ : Type u} {H₂ : Type v}
    [Group H₁] [TopologicalSpace H₁] [Group H₂] [TopologicalSpace H₂] (e : H₁ ≃ₜ* H₂) :
    ProfiniteGrp.IsCartesianNonabelianSimple H₁ ↔ ProfiniteGrp.IsCartesianNonabelianSimple H₂ :=
  ⟨fun h ↦ h.of_continuousMulEquiv e, fun h ↦ h.of_continuousMulEquiv e.symm⟩

end ContinuousMulEquiv

/-! ### Wilson's Lemma 3: profinite characterization of Cartesian simple products -/

namespace ProfiniteGrp

section WilsonLemmaThree

private lemma pi_range_mulSingle_normal {k : ℕ} (S : Fin k → Type u) [∀ i, Group (S i)]
    (i : Fin k) : (MonoidHom.mulSingle S i).range.Normal where
  conj_mem := by
    rintro _ ⟨s, rfl⟩ g
    refine ⟨g i * s * (g i)⁻¹, ?_⟩
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]

private lemma pi_quotient_isNonabelianSimple_existsUnique_coord {k : ℕ} {S : Fin k → Type u}
    [∀ i, Group (S i)] (hS : ∀ i, _root_.Group.IsNonabelianSimple (S i))
    {P : _root_.Subgroup (∀ i, S i)} [P.Normal]
    (hSimp : _root_.Group.IsNonabelianSimple ((∀ i, S i) ⧸ P)) :
    ∃! i : Fin k, ¬ (MonoidHom.mulSingle S i).range ≤ P := by
  have hex : ∃ i : Fin k, ¬ (MonoidHom.mulSingle S i).range ≤ P := by
    by_contra hall
    push Not at hall
    have hPtop : P = ⊤ := eq_top_iff.mpr fun f _ ↦
      (Pi.mem_normal_iff_forall_ne_one P f).mpr fun i _ ↦ hall i
    have : Subsingleton ((∀ i, S i) ⧸ P) := hPtop ▸ QuotientGroup.subsingleton_quotient_top
    exact false_of_nontrivial_of_subsingleton ((∀ i, S i) ⧸ P)
  obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨i₀, hi₀, fun j hj ↦ ?_⟩
  by_contra hne
  let _ := pi_range_mulSingle_normal S j
  let K : _root_.Subgroup ((∀ i, S i) ⧸ P) :=
    ((MonoidHom.mulSingle S j).range).map (QuotientGroup.mk' P)
  have hKnorm : K.Normal :=
    _root_.Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective P)
  have : IsSimpleGroup ((∀ i, S i) ⧸ P) := hSimp.toIsSimpleGroup
  rcases _root_.Subgroup.Normal.eq_bot_or_eq_top K with hbot | htop
  · apply hj
    intro x hx
    have hq : QuotientGroup.mk' P x = 1 :=
      _root_.Subgroup.mem_bot.mp (hbot ▸ _root_.Subgroup.mem_map_of_mem _ hx)
    exact (QuotientGroup.eq_one_iff x).mp hq
  · have : IsSimpleGroup (S i₀) := (hS i₀).toIsSimpleGroup
    obtain ⟨s, hs⟩ := exists_ne (1 : S i₀)
    have hmem : QuotientGroup.mk' P (MonoidHom.mulSingle S i₀ s) ∈ K :=
      htop.symm ▸ _root_.Subgroup.mem_top _
    obtain ⟨_, ⟨t, rfl⟩, ht_eq⟩ := _root_.Subgroup.mem_map.mp hmem
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply] at ht_eq
    have hdiff : (MonoidHom.mulSingle S j t)⁻¹ * MonoidHom.mulSingle S i₀ s ∈ P :=
      (QuotientGroup.eq_one_iff _).mp (by
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ht_eq, inv_mul_cancel])
    have hcoord : ((MonoidHom.mulSingle S j t)⁻¹ * MonoidHom.mulSingle S i₀ s) i₀ ≠ 1 := by
      simpa [Ne.symm hne] using hs
    exact hi₀ (Pi.range_mulSingle_le_of_normal_of_apply_ne_one hdiff hcoord)

private lemma openNormalSubgroup_eq_iInf_nonabelianSimple {H : Type u} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H]
    (hquot : ∀ U : OpenNormalSubgroup H, Group.IsNonabelianSimpleProd (H ⧸ U.toSubgroup))
    (U : OpenNormalSubgroup H) :
    U.toSubgroup =
      ⨅ (M : {M : OpenNormalSubgroup H // _root_.Group.IsNonabelianSimple (H ⧸ M.toSubgroup)})
        (_ : U ≤ M.1), M.1.toSubgroup := by
  refine le_antisymm (le_iInf fun M ↦ le_iInf fun hUM ↦ hUM) fun x hx ↦ ?_
  obtain ⟨k, S, _, hS, ⟨e⟩⟩ := Group.isNonabelianSimpleProd_iff.mp (hquot U)
  have hmk : e (QuotientGroup.mk' U.toSubgroup x) = 1 := by
    ext i
    let ψ : H →* S i :=
      (_root_.Pi.evalMonoidHom S i).comp (e.toMonoidHom.comp (QuotientGroup.mk' U.toSubgroup))
    have hψ_surj : Function.Surjective ψ := fun s ↦ by
      obtain ⟨q, hq⟩ := e.surjective (_root_.Pi.mulSingle i s)
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective U.toSubgroup q
      refine ⟨y, ?_⟩
      change (e (QuotientGroup.mk' U.toSubgroup y)) i = s
      rw [hq]
      simp
    have hUle : U.toSubgroup ≤ ψ.ker := fun u hu ↦ by
      change (e (QuotientGroup.mk' U.toSubgroup u)) i = 1
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff u).mpr hu, map_one,
        _root_.Pi.one_apply]
    let M : OpenNormalSubgroup H :=
      { toSubgroup := ψ.ker
        isOpen' := _root_.Subgroup.isOpen_mono hUle U.isOpen
        isNormal' := ψ.normal_ker }
    have hSimp : _root_.Group.IsNonabelianSimple (H ⧸ M.toSubgroup) :=
      have : _root_.Group.IsNonabelianSimple (S i) := (hS i).2
      _root_.Group.IsNonabelianSimple.of_mulEquiv
        (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj).symm
    exact _root_.Subgroup.mem_iInf.mp (_root_.Subgroup.mem_iInf.mp hx ⟨M, hSimp⟩) hUle
  exact (QuotientGroup.eq_one_iff x).mp (e.map_eq_one_iff.mp hmk)

private lemma diag_finset_nonabelianSimple_surjective {H : Type u} [Group H]
    [TopologicalSpace H]
    (hquot : ∀ U : OpenNormalSubgroup H, Group.IsNonabelianSimpleProd (H ⧸ U.toSubgroup))
    (F : Finset {M : OpenNormalSubgroup H //
      _root_.Group.IsNonabelianSimple (H ⧸ M.toSubgroup)}) :
    Function.Surjective (fun h : H ↦ fun M : F ↦ (h : H ⧸ M.1.1.toSubgroup)) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro g
    exact ⟨1, funext fun M ↦ (Finset.notMem_empty _ M.2).elim⟩
  | insert M F hMF ih =>
    let I : _root_.Subgroup H := ⨅ N : F, N.1.1.toSubgroup
    have hI_norm : I.Normal := _root_.Subgroup.normal_iInf_normal fun N ↦ N.1.1.isNormal'
    have hsup : I ⊔ M.1.toSubgroup = ⊤ := by
      by_contra hne
      let K : _root_.Subgroup (H ⧸ M.1.toSubgroup) := I.map (QuotientGroup.mk' M.1.toSubgroup)
      have hKnorm : K.Normal :=
        _root_.Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective _)
      have : IsSimpleGroup (H ⧸ M.1.toSubgroup) := M.2.toIsSimpleGroup
      have hIleM : I ≤ M.1.toSubgroup := by
        rcases _root_.Subgroup.Normal.eq_bot_or_eq_top K with hbot | htop
        · exact (_root_.Subgroup.map_eq_bot_iff _).mp hbot |>.trans (by rw [QuotientGroup.ker_mk'])
        · exfalso
          apply hne
          rw [eq_top_iff]
          intro y _
          have hyK : (y : H ⧸ M.1.toSubgroup) ∈ K := htop.symm ▸ _root_.Subgroup.mem_top _
          obtain ⟨a, haI, hay⟩ := _root_.Subgroup.mem_map.mp hyK
          have ham : a⁻¹ * y ∈ M.1.toSubgroup :=
            (QuotientGroup.eq_one_iff _).mp (by
              rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← QuotientGroup.mk'_apply, hay,
                inv_mul_cancel])
          have hy_eq : y = a * (a⁻¹ * y) := by group
          exact hy_eq ▸ _root_.Subgroup.mul_mem_sup haI ham
      have hI_open : IsOpen (I : Set H) := by
        rw [_root_.Subgroup.coe_iInf]
        exact isOpen_iInter_of_finite fun N ↦ N.1.1.isOpen
      let U : OpenNormalSubgroup H :=
        { toSubgroup := M.1.toSubgroup ⊓ I
          isOpen' := M.1.isOpen.inter hI_open
          isNormal' := _root_.Subgroup.normal_inf_normal M.1.toSubgroup I }
      obtain ⟨k, S, _, hS, ⟨e⟩⟩ := Group.isNonabelianSimpleProd_iff.mp (hquot U)
      have hS_simp : ∀ i, _root_.Group.IsNonabelianSimple (S i) := fun i ↦ (hS i).2
      let π : H →* (∀ i, S i) := e.toMonoidHom.comp (QuotientGroup.mk' U.toSubgroup)
      have hπ_surj : Function.Surjective π := e.surjective.comp (QuotientGroup.mk'_surjective _)
      have hπ_ker : π.ker = U.toSubgroup := by
        ext x
        change e (QuotientGroup.mk' U.toSubgroup x) = 1 ↔ x ∈ U.toSubgroup
        rw [e.map_eq_one_iff, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      have hP_uniq : ∀ (N : {N : OpenNormalSubgroup H //
            _root_.Group.IsNonabelianSimple (H ⧸ N.toSubgroup)}),
          U ≤ N.1 → ∃! i : Fin k, ¬ (MonoidHom.mulSingle S i).range ≤ N.1.toSubgroup.map π := by
        intro N hUN
        let PN := N.1.toSubgroup.map π
        have : PN.Normal := N.1.isNormal'.map π hπ_surj
        let qN : H →* ((∀ i, S i) ⧸ PN) := (QuotientGroup.mk' PN).comp π
        have hqN_surj : Function.Surjective qN :=
          (QuotientGroup.mk'_surjective PN).comp hπ_surj
        have hqN_ker : qN.ker = N.1.toSubgroup := by
          rw [show qN = (QuotientGroup.mk' PN).comp π from rfl, ← MonoidHom.comap_ker,
            QuotientGroup.ker_mk', _root_.Subgroup.comap_map_eq, hπ_ker]
          exact sup_eq_left.mpr hUN
        have hSimpPN : _root_.Group.IsNonabelianSimple ((∀ i, S i) ⧸ PN) :=
          have : _root_.Group.IsNonabelianSimple (H ⧸ N.1.toSubgroup) := N.2
          _root_.Group.IsNonabelianSimple.of_mulEquiv
            ((QuotientGroup.quotientMulEquivOfEq hqN_ker.symm).trans
              (QuotientGroup.quotientKerEquivOfSurjective qN hqN_surj))
        exact pi_quotient_isNonabelianSimple_existsUnique_coord hS_simp hSimpPN
      obtain ⟨iM, hiM, hiM_uniq⟩ := hP_uniq M (OpenNormalSubgroup.toSubgroup_le.mp inf_le_left)
      have hN_le : ∀ N : F, (MonoidHom.mulSingle S iM).range ≤ N.1.1.toSubgroup.map π := by
        intro N
        by_contra hnot
        have hUN : U ≤ N.1.1 := inf_le_right.trans (iInf_le (fun N' : F ↦ N'.1.1.toSubgroup) N)
        obtain ⟨iN, _, hiN_uniq⟩ := hP_uniq N.1 hUN
        have hi_eq : iM = iN := hiN_uniq iM hnot
        have hPM_eq : M.1.toSubgroup.map π = N.1.1.toSubgroup.map π := by
          let PM := M.1.toSubgroup.map π
          let PN := N.1.1.toSubgroup.map π
          have : PM.Normal := M.1.isNormal'.map π hπ_surj
          have : PN.Normal := N.1.1.isNormal'.map π hπ_surj
          ext f
          rw [Pi.mem_normal_iff_forall_ne_one, Pi.mem_normal_iff_forall_ne_one]
          refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
          · by_cases him : i = iM
            · exact absurd (him ▸ h i hi) hiM
            · by_contra hbad
              exact him ((hiN_uniq i hbad).trans hi_eq.symm)
          · by_cases hin : i = iN
            · exact absurd (hin ▸ h i hi) (hi_eq ▸ hnot)
            · by_contra hbad
              exact hin ((hiM_uniq i hbad).trans hi_eq)
        have hMN_sub : M.1.toSubgroup = N.1.1.toSubgroup := by
          have h1 : (M.1.toSubgroup.map π).comap π = M.1.toSubgroup := by
            rw [_root_.Subgroup.comap_map_eq, hπ_ker,
              sup_eq_left.mpr (show U.toSubgroup ≤ M.1.toSubgroup from inf_le_left)]
          have h2 : (N.1.1.toSubgroup.map π).comap π = N.1.1.toSubgroup := by
            rw [_root_.Subgroup.comap_map_eq, hπ_ker,
              sup_eq_left.mpr (OpenNormalSubgroup.toSubgroup_le.mpr hUN)]
          rw [← h1, ← h2, hPM_eq]
        have hMN : M = N.1 := Subtype.ext (OpenNormalSubgroup.toSubgroup_injective hMN_sub)
        exact hMF (hMN ▸ N.2)
      have : IsSimpleGroup (S iM) := (hS_simp iM).toIsSimpleGroup
      obtain ⟨s, hs⟩ := exists_ne (1 : S iM)
      obtain ⟨x, hx⟩ := hπ_surj (MonoidHom.mulSingle S iM s)
      have hxI : x ∈ I := _root_.Subgroup.mem_iInf.mpr fun N ↦ by
        have hxN : π x ∈ N.1.1.toSubgroup.map π := hN_le N ⟨s, hx.symm⟩
        have hUN : U ≤ N.1.1 := inf_le_right.trans (iInf_le (fun N' : F ↦ N'.1.1.toSubgroup) N)
        have hcom : (N.1.1.toSubgroup.map π).comap π = N.1.1.toSubgroup := by
          rw [_root_.Subgroup.comap_map_eq, hπ_ker,
            sup_eq_left.mpr (OpenNormalSubgroup.toSubgroup_le.mpr hUN)]
        exact hcom ▸ _root_.Subgroup.mem_comap.mpr hxN
      have : (M.1.toSubgroup.map π).Normal := M.1.isNormal'.map π hπ_surj
      have hxM : π x ∈ M.1.toSubgroup.map π := _root_.Subgroup.mem_map_of_mem π (hIleM hxI)
      have hcoord : (π x) iM ≠ 1 := by simpa [hx] using hs
      exact hiM (Pi.range_mulSingle_le_of_normal_of_apply_ne_one hxM hcoord)
    intro g
    obtain ⟨x₁, hx₁⟩ := ih fun N ↦ g ⟨N.1, Finset.mem_insert_of_mem N.2⟩
    obtain ⟨x₂, hx₂⟩ := QuotientGroup.mk'_surjective M.1.toSubgroup
      (g ⟨M, Finset.mem_insert_self M F⟩)
    have htop : x₁⁻¹ * x₂ ∈ I ⊔ M.1.toSubgroup := hsup.symm ▸ _root_.Subgroup.mem_top _
    rw [← SetLike.mem_coe, _root_.Subgroup.mul_normal I M.1.toSubgroup] at htop
    obtain ⟨a, haI, b, hbM, hab⟩ := htop
    refine ⟨x₁ * a, funext fun ⟨N, hN⟩ ↦ ?_⟩
    rcases Finset.mem_insert.mp hN with hNM | hNF
    · subst hNM
      have ha_eq : x₁ * a = x₂ * b⁻¹ := by
        calc x₁ * a = x₁ * (a * b) * b⁻¹ := by group
          _ = x₁ * (x₁⁻¹ * x₂) * b⁻¹ := by rw [← hab]
          _ = x₂ * b⁻¹ := by group
      have hb_inv : (b⁻¹ : H) ∈ N.1.toSubgroup := N.1.toSubgroup.inv_mem hbM
      calc ((x₁ * a : H) : H ⧸ N.1.toSubgroup) = ((x₂ * b⁻¹ : H) : H ⧸ N.1.toSubgroup) := by
            rw [ha_eq]
        _ = (x₂ : H ⧸ N.1.toSubgroup) := by
            rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff b⁻¹).mpr hb_inv, mul_one]
        _ = g ⟨N, hN⟩ := by simpa using hx₂
    · have haN : a ∈ N.1.toSubgroup := _root_.Subgroup.mem_iInf.mp haI ⟨N, hNF⟩
      calc ((x₁ * a : H) : H ⧸ N.1.toSubgroup) = (x₁ : H ⧸ N.1.toSubgroup) := by
            rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff a).mpr haN, mul_one]
        _ = g ⟨N, hN⟩ := congrFun hx₁ ⟨N, hNF⟩

/-- **Wilson's Lemma 3** (`[Wil83, Lemma 3]`): a profinite group $H$ every continuous finite
quotient $H / U$ of which is a finite direct product of finite nonabelian simple groups is
topologically isomorphic to a Cartesian product of finite discrete nonabelian simple groups. -/
theorem isCartesianNonabelianSimple_of_forall_openNormalSubgroup {H : Type u} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
    (hquot : ∀ U : OpenNormalSubgroup H, Group.IsNonabelianSimpleProd (H ⧸ U.toSubgroup)) :
    IsCartesianNonabelianSimple H := by
  let ℳ : Type u :=
    {M : OpenNormalSubgroup H // _root_.Group.IsNonabelianSimple (H ⧸ M.toSubgroup)}
  let S (M : ℳ) : Type u := H ⧸ M.1.toSubgroup
  let Φ : H →* (∀ M : ℳ, S M) :=
    { toFun := fun h M ↦ (h : S M)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hΦ_cont : Continuous Φ := continuous_pi fun M ↦ QuotientGroup.continuous_mk
  have hΦ_inj : Function.Injective Φ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro h hh
    rw [_root_.Subgroup.mem_bot]
    refine _root_.Subgroup.eq_one_of_mem_iInf_openNormalSubgroup fun U ↦ ?_
    rw [openNormalSubgroup_eq_iInf_nonabelianSimple hquot U]
    refine _root_.Subgroup.mem_iInf.mpr fun M ↦ _root_.Subgroup.mem_iInf.mpr fun _ ↦ ?_
    exact (QuotientGroup.eq_one_iff h).mp (congrFun hh M)
  have hΦ_dense : DenseRange Φ := by
    refine dense_iff_inter_open.mpr fun W hW ⟨g, hg⟩ ↦ ?_
    obtain ⟨F, u, hu, huW⟩ := isOpen_pi_iff.mp hW g hg
    obtain ⟨h, hh⟩ := diag_finset_nonabelianSimple_surjective hquot F fun M ↦ g M.1
    refine ⟨Φ h, huW fun M hMF ↦ ?_, h, rfl⟩
    have hEq : Φ h M = g M := congrFun hh ⟨M, hMF⟩
    exact hEq ▸ (hu M hMF).2
  have : ∀ M : ℳ, DiscreteTopology (S M) := fun M ↦ QuotientGroup.discreteTopology M.1.isOpen
  have hΦ_closed : IsClosed (Set.range Φ) := hΦ_cont.isClosedMap.isClosed_range
  have hΦ_surj : Function.Surjective Φ := by
    rw [← Set.range_eq_univ, ← closure_eq_iff_isClosed.mpr hΦ_closed, hΦ_dense.closure_eq]
  let eBij : H ≃* (∀ M : ℳ, S M) := _root_.MulEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
  let hHomeo : H ≃ₜ (∀ M : ℳ, S M) := hΦ_cont.homeoOfEquivCompactToT2 (f := eBij.toEquiv)
  let e : H ≃ₜ* (∀ M : ℳ, S M) :=
    { eBij with
      continuous_toFun := hHomeo.continuous_toFun
      continuous_invFun := hHomeo.continuous_invFun }
  exact ⟨ℳ, S, inferInstance, inferInstance,
    fun M ↦ ⟨_root_.Subgroup.quotient_finite_of_isOpen _ M.1.isOpen, inferInstance, M.2⟩, ⟨e⟩⟩

/-- Every quotient of a `PaperLib.ProfiniteGrp.IsCartesianNonabelianSimple` group by an open normal
subgroup is a finite direct product of finite nonabelian simple groups. -/
theorem IsCartesianNonabelianSimple.isNonabelianSimpleProd_quotient {H : Type u} [Group H]
    [TopologicalSpace H] (hH : IsCartesianNonabelianSimple H) (U : OpenNormalSubgroup H) :
    Group.IsNonabelianSimpleProd (H ⧸ U.toSubgroup) := by
  classical
  obtain ⟨I, S, _, _, hS, ⟨e⟩⟩ := hH
  let U' : _root_.Subgroup (∀ i, S i) := U.toSubgroup.map e.toMulEquiv.toMonoidHom
  have hU'_norm : U'.Normal := e.toMulEquiv.normal_map_iff.mpr U.isNormal'
  have hU'_open : IsOpen (U' : Set (∀ i, S i)) := by
    have hpre : (U' : Set (∀ i, S i)) = e.symm ⁻¹' (U.toSubgroup : Set H) := by
      ext f
      simp only [SetLike.mem_coe, _root_.Subgroup.mem_map, _root_.MulEquiv.coe_toMonoidHom,
        Set.mem_preimage, U']
      exact ⟨fun ⟨x, hx, hfx⟩ ↦ hfx ▸ (by simpa using hx),
        fun hf ↦ ⟨e.symm f, hf, e.apply_symm_apply f⟩⟩
    rw [hpre]
    exact U.isOpen.preimage e.symm.continuous
  obtain ⟨F, u, hu, hu_sub⟩ := isOpen_pi_iff.mp hU'_open 1 U'.one_mem
  let proj : (∀ i, S i) →* (∀ j : F, S j.1) :=
    { toFun := fun f j ↦ f j.1
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hproj_surj : Function.Surjective proj := fun g ↦
    ⟨fun i ↦ if hi : i ∈ F then g ⟨i, hi⟩ else 1, funext fun j ↦ by simp [proj, j.2]⟩
  have hker_le : proj.ker ≤ U' := fun f hf ↦ by
    apply hu_sub
    intro i hi
    have hfi : f i = 1 := congrFun hf ⟨i, hi⟩
    rw [hfi]
    exact (hu i hi).2
  let Q := (∀ j : F, S j.1) ⧸ U'.map proj
  have : (U'.map proj).Normal := hU'_norm.map proj hproj_surj
  let q : (∀ i, S i) →* Q := (QuotientGroup.mk' (U'.map proj)).comp proj
  have hq_surj : Function.Surjective q := (QuotientGroup.mk'_surjective _).comp hproj_surj
  have hq_ker : q.ker = U' := by
    rw [show q = (QuotientGroup.mk' (U'.map proj)).comp proj from rfl, ← MonoidHom.comap_ker,
      QuotientGroup.ker_mk', _root_.Subgroup.comap_map_eq, sup_eq_left.mpr hker_le]
  let e1 : (H ⧸ U.toSubgroup) ≃* ((∀ i, S i) ⧸ U') :=
    QuotientGroup.congr U.toSubgroup U' e.toMulEquiv rfl
  let e2 : ((∀ i, S i) ⧸ U') ≃* Q :=
    (QuotientGroup.quotientMulEquivOfEq hq_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective q hq_surj)
  have hFinProd : Group.IsNonabelianSimpleProd (∀ j : F, S j.1) :=
    Group.IsNonabelianSimpleProd.pi fun j ↦
      have : Finite (S j.1) := (hS j.1).1
      have : _root_.Group.IsNonabelianSimple (S j.1) := (hS j.1).2.2
      Group.IsNonabelianSimpleProd.of_isNonabelianSimple
  exact (hFinProd.quotient (U'.map proj)).of_mulEquiv (e1.trans e2).symm

/-- **Characterization of Cartesian products of finite nonabelian simple groups**: a profinite
group $H$ is topologically isomorphic to a Cartesian product of finite discrete nonabelian simple
groups if and only if every continuous finite quotient $H / U$ is a finite direct product of finite
nonabelian simple groups. -/
theorem isCartesianNonabelianSimple_iff_forall_openNormalSubgroup {H : Type u} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] :
    IsCartesianNonabelianSimple H ↔
      ∀ U : OpenNormalSubgroup H, Group.IsNonabelianSimpleProd (H ⧸ U.toSubgroup) :=
  ⟨fun hH U ↦ hH.isNonabelianSimpleProd_quotient U,
    isCartesianNonabelianSimple_of_forall_openNormalSubgroup⟩

end WilsonLemmaThree

end ProfiniteGrp

/-! ### Wilson's Lemma 2: closed alternating insoluble series for profinite groups -/

section WilsonLemmaTwo

namespace ProfiniteGrp

/-- A topological group is prosoluble (`TauCeti.IsProC TauCeti.finiteGroupClassSolvable`) iff
every quotient by an open normal subgroup is finite and solvable. -/
theorem isProC_finiteGroupClassSolvable_iff {H : Type v} [Group H] [TopologicalSpace H] :
    TauCeti.IsProC TauCeti.finiteGroupClassSolvable.{w} H ↔
      ∀ U : OpenNormalSubgroup H,
        Finite (H ⧸ U.toSubgroup) ∧ _root_.Group.IsSolvable (H ⧸ U.toSubgroup) := by
  rw [TauCeti.isProC_iff]
  exact forall_congr' fun U ↦ TauCeti.finiteGroupClassSolvable_memFinite_iff (H ⧸ U.toSubgroup)

private abbrev ValidAlternatingSeries (G : Type u) [Group G] [TopologicalSpace G] (h : ℕ)
    (U : OpenNormalSubgroup G) : Type u :=
  {T : Fin (2 * h + 2) → _root_.Subgroup (G ⧸ U.toSubgroup) //
    Group.IsAlternatingInsolubleSeries h T}

private noncomputable def alternatingSeriesSystem (G : Type u) [Group G] [TopologicalSpace G]
    (h : ℕ) : OpenNormalSubgroup G ⥤ Type u where
  obj U := ValidAlternatingSeries G h U
  map {U V} f := ↾fun T ↦
    ⟨fun i ↦ (T.1 i).map (TauCeti.QuotientGroup.mapOfLE (leOfHom f)),
      T.2.map_of_surjective _ (TauCeti.QuotientGroup.mapOfLE_surjective (leOfHom f))⟩
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro T
    apply Subtype.ext
    funext i
    change (T.1 i).map (TauCeti.QuotientGroup.mapOfLE (le_refl U.toSubgroup)) = T.1 i
    rw [TauCeti.QuotientGroup.mapOfLE_refl, _root_.Subgroup.map_id]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro T
    apply Subtype.ext
    funext i
    change (T.1 i).map (TauCeti.QuotientGroup.mapOfLE ((leOfHom f).trans (leOfHom g))) =
      ((T.1 i).map (TauCeti.QuotientGroup.mapOfLE (leOfHom f))).map
        (TauCeti.QuotientGroup.mapOfLE (leOfHom g))
    rw [_root_.Subgroup.map_map, TauCeti.QuotientGroup.mapOfLE_comp]

private theorem alternatingSeriesSystem_finite {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (h : ℕ) (U : OpenNormalSubgroup G) :
    Finite ((alternatingSeriesSystem G h).obj U) := by
  have : Finite (G ⧸ U.toSubgroup) := _root_.Subgroup.quotient_finite_of_isOpen _ U.isOpen
  change Finite (ValidAlternatingSeries G h U)
  infer_instance

private theorem alternatingSeriesSystem_nonempty {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {h : ℕ}
    (hlen : ∀ U : OpenNormalSubgroup G, Group.insolubleLength (G ⧸ U.toSubgroup) ≤ h)
    (U : OpenNormalSubgroup G) :
    Nonempty ((alternatingSeriesSystem G h).obj U) := by
  have : Finite (G ⧸ U.toSubgroup) := _root_.Subgroup.quotient_finite_of_isOpen _ U.isOpen
  obtain ⟨T, hT⟩ := Group.insolubleLength_le_iff.mp (hlen U)
  exact ⟨⟨T, hT⟩⟩

private lemma factor_quotient_surjective_of_le {G : Type u} [Group G] [TopologicalSpace G]
    {A B : _root_.Subgroup G} [A.Normal] (hAB : A ≤ B)
    {U : OpenNormalSubgroup G} {T_cs T_sc : _root_.Subgroup (G ⧸ U.toSubgroup)} [T_cs.Normal]
    (hAmap : A.map (QuotientGroup.mk' U.toSubgroup) = T_cs)
    (hBmap : B.map (QuotientGroup.mk' U.toSubgroup) = T_sc)
    (V : OpenNormalSubgroup (↥B ⧸ A.subgroupOf B))
    (hUV : U.toSubgroup.comap B.subtype ≤
      (OpenNormalSubgroup.comap V (QuotientGroup.mk' (A.subgroupOf B))
        QuotientGroup.continuous_mk).toSubgroup) :
    ∃ Φ : (↥T_sc ⧸ T_cs.subgroupOf T_sc) →* ((↥B ⧸ A.subgroupOf B) ⧸ V.toSubgroup),
      Function.Surjective Φ := by
  let Hsub : _root_.Subgroup B := A.subgroupOf B
  let VB : OpenNormalSubgroup B :=
    OpenNormalSubgroup.comap V (QuotientGroup.mk' Hsub) QuotientGroup.continuous_mk
  let πU : G →* G ⧸ U.toSubgroup := QuotientGroup.mk' U.toSubgroup
  let ψ : ↥B →* ↥T_sc :=
    (πU.comp B.subtype).codRestrict T_sc fun b ↦ hBmap ▸ _root_.Subgroup.mem_map_of_mem πU b.2
  have hψ_surj : Function.Surjective ψ := fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, hxB, rfl⟩ := _root_.Subgroup.mem_map.mp (hBmap.symm ▸ hy)
    exact ⟨⟨x, hxB⟩, rfl⟩
  let qU : ↥B →* (↥T_sc ⧸ T_cs.subgroupOf T_sc) :=
    (QuotientGroup.mk' (T_cs.subgroupOf T_sc)).comp ψ
  have hqU_surj : Function.Surjective qU := (QuotientGroup.mk'_surjective _).comp hψ_surj
  let rV : ↥B →* (↥B ⧸ Hsub) ⧸ V.toSubgroup :=
    (QuotientGroup.mk' V.toSubgroup).comp (QuotientGroup.mk' Hsub)
  have hrV_surj : Function.Surjective rV :=
    (QuotientGroup.mk'_surjective V.toSubgroup).comp (QuotientGroup.mk'_surjective Hsub)
  have hker : qU.ker ≤ rV.ker := by
    intro b hb
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, _root_.Subgroup.mem_subgroupOf] at hb
    have hmemA : πU b.1 ∈ A.map πU := hAmap.symm ▸ hb
    obtain ⟨a, haA, ha_eq⟩ := _root_.Subgroup.mem_map.mp hmemA
    let aB : ↥B := ⟨a, hAB haA⟩
    have ha_VB : aB ∈ VB.toSubgroup := by
      change QuotientGroup.mk' Hsub aB ∈ V.toSubgroup
      have ha_H : aB ∈ Hsub := haA
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff aB).mpr ha_H]
      exact V.one_mem
    have ha_diff_U : a⁻¹ * b.1 ∈ U.toSubgroup := by
      refine (QuotientGroup.eq_one_iff _).mp ?_
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← QuotientGroup.mk'_apply, ha_eq,
        ← QuotientGroup.mk'_apply, inv_mul_cancel]
    have ha_diff_VB : aB⁻¹ * b ∈ VB.toSubgroup := hUV ha_diff_U
    have hb_VB : b ∈ VB.toSubgroup := by
      have hmul : aB * (aB⁻¹ * b) = b := by group
      exact hmul ▸ VB.toSubgroup.mul_mem ha_VB ha_diff_VB
    change QuotientGroup.mk' V.toSubgroup (QuotientGroup.mk' Hsub b) = 1
    exact (QuotientGroup.eq_one_iff _).mpr hb_VB
  refine ⟨(QuotientGroup.lift qU.ker rV hker).comp
    (QuotientGroup.quotientKerEquivOfSurjective qU hqU_surj).symm.toMonoidHom, ?_⟩
  exact (QuotientGroup.lift_surjective_of_surjective qU.ker rV hrV_surj hker).comp
    (QuotientGroup.quotientKerEquivOfSurjective qU hqU_surj).symm.surjective

/-- **Wilson's Lemma 2** (`[Wil83, Lemma 2]`): if every continuous finite quotient $G / U$ of a
profinite group $G$ has insoluble length $\lambda(G / U) \le h$, then $G$ admits a closed normal
series $1 = S_0 \le S_1 \le \cdots \le S_{2h+1} = G$ such that $S_{i+1} / S_i$ is prosoluble for
even $i$ and is a Cartesian product of finite discrete nonabelian simple groups for odd $i$. -/
theorem exists_closed_normal_series_of_bounded_insolubleLength {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    {h : ℕ} (hlen : ∀ U : OpenNormalSubgroup G, Group.insolubleLength (G ⧸ U.toSubgroup) ≤ h) :
    ∃ S : Fin (2 * h + 2) → _root_.Subgroup G,
      S 0 = ⊥ ∧ S ⟨2 * h + 1, by omega⟩ = ⊤ ∧ Monotone S ∧
        (∀ i, (S i).Normal ∧ IsClosed (S i : Set G)) ∧
        ∀ (i : Fin (2 * h + 1)) [(S i.castSucc).Normal],
          if Even (i : ℕ) then
            TauCeti.IsProC TauCeti.finiteGroupClassSolvable.{u}
              (↥(S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ))
          else
            IsCartesianNonabelianSimple
              (↥(S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ)) := by
  have : ∀ U : OpenNormalSubgroup G, Finite ((alternatingSeriesSystem G h).obj U) :=
    alternatingSeriesSystem_finite h
  have : ∀ U : OpenNormalSubgroup G, Nonempty ((alternatingSeriesSystem G h).obj U) :=
    alternatingSeriesSystem_nonempty hlen
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_cofiltered_system (alternatingSeriesSystem G h)
  let T (U : OpenNormalSubgroup G) (i : Fin (2 * h + 2)) :
      _root_.Subgroup (G ⧸ U.toSubgroup) :=
    (s U).1 i
  have hcompat : ∀ (i : Fin (2 * h + 2)) ⦃U V : OpenNormalSubgroup G⦄ (hUV : U ≤ V),
      (T U i).map (TauCeti.QuotientGroup.mapOfLE hUV) = T V i := by
    intro i U V hUV
    have hsec : (alternatingSeriesSystem G h).map (homOfLE hUV) (s U) = s V := hs (homOfLE hUV)
    exact congrFun (congrArg Subtype.val hsec) i
  let S (i : Fin (2 * h + 2)) : _root_.Subgroup G := TauCeti.limitSubgroup (fun U ↦ T U i)
  have hS0 : S 0 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [_root_.Subgroup.mem_bot]
    refine _root_.Subgroup.eq_one_of_mem_iInf_openNormalSubgroup fun U ↦ ?_
    have hmem : (x : G ⧸ U.toSubgroup) ∈ T U 0 := TauCeti.mem_limitSubgroup_iff.mp hx U
    have hT0 : T U 0 = ⊥ := (s U).2.apply_zero
    rw [hT0, _root_.Subgroup.mem_bot] at hmem
    exact (QuotientGroup.eq_one_iff x).mp hmem
  have hSlast : S ⟨2 * h + 1, by omega⟩ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    refine TauCeti.mem_limitSubgroup_iff.mpr fun U ↦ ?_
    have hTlast : T U ⟨2 * h + 1, by omega⟩ = ⊤ := (s U).2.apply_last
    rw [hTlast]
    exact _root_.Subgroup.mem_top _
  have hSmono : Monotone S := fun i j hij x hx ↦
    TauCeti.mem_limitSubgroup_iff.mpr fun U ↦
      (s U).2.monotone hij (TauCeti.mem_limitSubgroup_iff.mp hx U)
  have hSnorm : ∀ i, (S i).Normal := fun i ↦
    ⟨fun n hn g ↦ TauCeti.mem_limitSubgroup_iff.mpr fun U ↦ by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      exact ((s U).2.normal i).conj_mem _ (TauCeti.mem_limitSubgroup_iff.mp hn U) _⟩
  have hSclosed : ∀ i, IsClosed (S i : Set G) := fun i ↦
    TauCeti.isClosed_limitSubgroup (fun U ↦ T U i)
  have hSmap : ∀ (i : Fin (2 * h + 2)) (U : OpenNormalSubgroup G),
      (S i).map (QuotientGroup.mk' U.toSubgroup) = T U i := fun i U ↦
    TauCeti.map_mk'_limitSubgroup (hcompat i) U
  refine ⟨S, hS0, hSlast, hSmono, fun i ↦ ⟨hSnorm i, hSclosed i⟩, fun i _ ↦ ?_⟩
  let A : _root_.Subgroup G := S i.castSucc
  let B : _root_.Subgroup G := S i.succ
  let Hsub : _root_.Subgroup B := A.subgroupOf B
  let _ : A.Normal := hSnorm i.castSucc
  let _ : B.Normal := hSnorm i.succ
  let _ : Hsub.Normal := _root_.Subgroup.normal_subgroupOf
  let Q := ↥B ⧸ Hsub
  have hAB : A ≤ B := hSmono (Fin.castSucc_le_succ i)
  split_ifs with hev
  · rw [isProC_finiteGroupClassSolvable_iff]
    intro V
    let VB : OpenNormalSubgroup B :=
      OpenNormalSubgroup.comap V (QuotientGroup.mk' Hsub) QuotientGroup.continuous_mk
    obtain ⟨U, hUV⟩ := B.exists_openNormalSubgroup_comap_le VB
    let _ : (T U i.castSucc).Normal := (s U).2.normal i.castSucc
    obtain ⟨Φ, hΦ_surj⟩ := factor_quotient_surjective_of_le hAB (hSmap i.castSucc U)
      (hSmap i.succ U) V hUV
    have : Finite (G ⧸ U.toSubgroup) := _root_.Subgroup.quotient_finite_of_isOpen _ U.isOpen
    have : _root_.Group.IsSolvable (↥(T U i.succ) ⧸ (T U i.castSucc).subgroupOf (T U i.succ)) :=
      (s U).2.isSolvable_factor i hev
    exact ⟨Finite.of_surjective Φ hΦ_surj, _root_.Group.isSolvable_of_surjective hΦ_surj⟩
  · have : CompactSpace ↥B := isCompact_iff_compactSpace.mp (hSclosed i.succ).isCompact
    have : CompactSpace Q := Quotient.compactSpace
    have hHsub_closed : IsClosed (Hsub : Set ↥B) :=
      (hSclosed i.castSucc).preimage continuous_subtype_val
    have : TotallyDisconnectedSpace Q :=
      @TauCeti.QuotientGroup.instTotallyDisconnectedSpace ↥B _ _ _ _ _ Hsub _ hHsub_closed
    refine isCartesianNonabelianSimple_of_forall_openNormalSubgroup fun V ↦ ?_
    let VB : OpenNormalSubgroup B :=
      OpenNormalSubgroup.comap V (QuotientGroup.mk' Hsub) QuotientGroup.continuous_mk
    obtain ⟨U, hUV⟩ := B.exists_openNormalSubgroup_comap_le VB
    let _ : (T U i.castSucc).Normal := (s U).2.normal i.castSucc
    obtain ⟨Φ, hΦ_surj⟩ := factor_quotient_surjective_of_le hAB (hSmap i.castSucc U)
      (hSmap i.succ U) V hUV
    have hprod := (s U).2.isNonabelianSimpleProd_factor i hev
    exact (hprod.quotient Φ.ker).of_mulEquiv
      (QuotientGroup.quotientKerEquivOfSurjective Φ hΦ_surj)

end ProfiniteGrp

end WilsonLemmaTwo

/-! ### Concrete positive and negative witnesses -/

namespace ProfiniteGrp

/-- The discrete alternating group $A_5$ is a Cartesian product of finite discrete nonabelian
simple groups. -/
theorem isCartesianNonabelianSimple_alternatingGroup_fin_five :
    let _ : TopologicalSpace (alternatingGroup (Fin 5)) := ⊥
    IsCartesianNonabelianSimple (alternatingGroup (Fin 5)) := by
  let _ : TopologicalSpace (alternatingGroup (Fin 5)) := ⊥
  have : DiscreteTopology (alternatingGroup (Fin 5)) := ⟨rfl⟩
  exact IsCartesianNonabelianSimple.of_isNonabelianSimple

/-- The infinite product $\prod_{n \in \mathbb{N}} A_5$ (with the product of discrete topologies) is
a Cartesian product of finite discrete nonabelian simple groups. -/
theorem isCartesianNonabelianSimple_nat_fun_alternatingGroup_fin_five :
    let _ : TopologicalSpace (alternatingGroup (Fin 5)) := ⊥
    IsCartesianNonabelianSimple (ℕ → alternatingGroup (Fin 5)) := by
  let _ : TopologicalSpace (alternatingGroup (Fin 5)) := ⊥
  have : DiscreteTopology (alternatingGroup (Fin 5)) := ⟨rfl⟩
  exact IsCartesianNonabelianSimple.pi fun _ ↦ IsCartesianNonabelianSimple.of_isNonabelianSimple

/-- The discrete cyclic group of order $2$ is not a Cartesian product of finite discrete nonabelian
simple groups. -/
theorem not_isCartesianNonabelianSimple_multiplicative_zmod_two :
    let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
    ¬ IsCartesianNonabelianSimple (Multiplicative (ZMod 2)) := by
  intro _ h
  exact h.not_isMulCommutative_of_nontrivial inferInstance

end ProfiniteGrp

end PaperLib
