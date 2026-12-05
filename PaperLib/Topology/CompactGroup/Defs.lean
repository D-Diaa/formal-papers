module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Topology.CompactOpen
public import TauCeti.RepresentationTheory.SU2.Basic
public import TauCeti.Topology.Algebra.Group.ClosedSubgroup
public import TauCeti.Topology.Algebra.Group.Connected
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Characteristic

import Mathlib.Topology.Algebra.IsUniformGroup.Defs
import TauCeti.RepresentationTheory.SU2.Adjoint
import TauCeti.RepresentationTheory.SU2.TorusConjugacy
import TauCeti.Topology.CompactOpen

/-!
# Connected Centers, Semisimple Compact Groups, and the Birkhoff Automorphism Group

This module develops foundational subgroup, semisimplicity, and automorphism-group structures for
compact and locally compact topological groups under standard Lean axioms:

1. **Identity component of the center (`Subgroup.centerConnectedComponent`)**:
   For a topological group $G$, $Z_0(G) = Z(G)^\circ$ is the connected component of the identity
   inside the center $Z(G)$, embedded into $G$ via `(Subgroup.center G).subtype`. It is a
   connected, commutative, normal, topologically characteristic subgroup of $G$ (closed when $G$
   is Hausdorff), contained in $Z(G) \cap G^\circ$ with equality when $G$ is commutative and
   strict inclusion on $\mathrm{SU}(2)$. We also prove that every totally disconnected normal
   subgroup of a preconnected topological group is central
   (`Subgroup.le_center_of_normal_of_totallyDisconnectedSpace`).
2. **Semisimple connected compact groups (`TopologicalGroup.IsSemisimpleConnectedCompact`)**:
   A group $G$ equipped with a topology is a semisimple connected compact group if it is a compact
   Hausdorff connected topological group satisfying $[G, G] = \top$. We establish invariance under
   continuous multiplicative equivalences, passage to closed normal quotients and binary products,
   both the trivial witness `PUnit` and the non-abelian witness `TauCeti.SU2`, and sharpness on
   `Circle`.
3. **Birkhoff automorphism group (`TopologicalGroup.BirkhoffAut`)**:
   While `TauCeti.ContinuousAut G` carries the profinite congruence topology, `BirkhoffAut G`
   equips the group of continuous automorphisms $G \simeq_t^* G$ with Birkhoff's two-sided
   compact-open topology induced from $C(G, G) \times C(G, G)$ via
   $\varphi \mapsto (\varphi, \varphi^{-1})$. We prove openness of the Birkhoff basic sets
   $\mathcal{B}(L, U) = \{\varphi : \forall x \in L,\, \varphi(x) \in U x \wedge
   \varphi^{-1}(x) \in U x\}$, show that they form a neighborhood basis of $1$, prove that
   `BirkhoffAut G` is a topological group on every locally compact group $G$ (Hausdorff whenever
   $G$ is Hausdorff), establish the exponential adjunction criterion
   `BirkhoffAut.continuous_iff_continuous_eval`, and construct continuous conjugation, invariant
   subgroup restriction, and invariant normal quotient descent homomorphisms.

## Main declarations

- `Subgroup.centerConnectedComponent`, `Subgroup.mem_centerConnectedComponent_iff`,
  `Subgroup.centerConnectedComponent_le_center`,
  `Subgroup.centerConnectedComponent_le_connectedComponentOfOne`,
  `Subgroup.instNormalCenterConnectedComponent`, `Subgroup.isClosed_centerConnectedComponent`,
  `Subgroup.isConnected_centerConnectedComponent`,
  `Subgroup.instConnectedSpaceCenterConnectedComponent`,
  `Subgroup.instIsMulCommutativeCenterConnectedComponent`,
  `Subgroup.commGroupCenterConnectedComponent`,
  `Subgroup.isTopCharacteristic_centerConnectedComponent`,
  `Subgroup.centerConnectedComponent_su2_eq_bot`,
  `Subgroup.centerConnectedComponent_su2_lt_center_inf_connectedComponentOfOne`
- `Subgroup.le_center_of_normal_of_totallyDisconnectedSpace`,
  `Subgroup.le_center_of_normal_of_isTotallyDisconnected`,
  `Subgroup.normal_iff_le_center_of_totallyDisconnectedSpace`
- `TopologicalGroup.IsSemisimpleConnectedCompact`,
  `TopologicalGroup.IsSemisimpleConnectedCompact.of_continuousMulEquiv`,
  `TopologicalGroup.isSemisimpleConnectedCompact_congr`,
  `TopologicalGroup.IsSemisimpleConnectedCompact.quotient`,
  `TopologicalGroup.IsSemisimpleConnectedCompact.prod`,
  `TopologicalGroup.isSemisimpleConnectedCompact_punit`,
  `TopologicalGroup.connectedSpace_su2`,
  `TopologicalGroup.isSemisimpleConnectedCompact_su2`,
  `TopologicalGroup.not_isSemisimpleConnectedCompact_circle`
- `TopologicalGroup.BirkhoffAut`, `TopologicalGroup.BirkhoffAut.toContinuousAut`,
  `TopologicalGroup.BirkhoffAut.birkhoffBasicSet`,
  `TopologicalGroup.BirkhoffAut.isOpen_birkhoffBasicSet`,
  `TopologicalGroup.BirkhoffAut.hasBasis_nhds_one`,
  `TopologicalGroup.BirkhoffAut.instT2Space`,
  `TopologicalGroup.BirkhoffAut.instIsTopologicalGroup`,
  `TopologicalGroup.BirkhoffAut.continuous_eval`,
  `TopologicalGroup.BirkhoffAut.instContinuousSMul`,
  `TopologicalGroup.BirkhoffAut.continuous_of_continuous_eval`,
  `TopologicalGroup.BirkhoffAut.continuous_iff_continuous_eval`,
  `TopologicalGroup.BirkhoffAut.conjHom`, `TopologicalGroup.BirkhoffAut.conjNormalHom`,
  `TopologicalGroup.BirkhoffAut.subgroupHom`, `TopologicalGroup.BirkhoffAut.continuous_subgroupHom`,
  `TopologicalGroup.BirkhoffAut.quotientHom`, `TopologicalGroup.BirkhoffAut.continuous_quotientHom`,
  `Subgroup.mapBirkhoffAutQuotient`, `Subgroup.continuous_mapBirkhoffAutQuotient`,
  `Subgroup.mapBirkhoffAutQuotientHom`
-/

public section

open Filter Set TopologicalSpace
open scoped Pointwise Topology commutatorElement

/-! ### 1. Identity Component of the Center and Centrality of Disconnected Normal Subgroups -/

namespace Subgroup

section CenterConnectedComponent

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The identity component $Z_0(G) = Z(G)^\circ$ of the center $Z(G)$ of a topological group $G$,
embedded as a subgroup of $G$ via `(Subgroup.center G).subtype`. -/
def centerConnectedComponent : Subgroup G :=
  (connectedComponentOfOne (center G)).map (center G).subtype

/-- Definitional unfolding of `Subgroup.centerConnectedComponent`. -/
lemma centerConnectedComponent_def :
    centerConnectedComponent G = (connectedComponentOfOne (center G)).map (center G).subtype :=
  (rfl)

variable {G} in
@[simp, grind =]
theorem mem_centerConnectedComponent_iff {g : G} :
    g ∈ centerConnectedComponent G ↔
      ∃ hz : g ∈ center G, (⟨g, hz⟩ : center G) ∈ connectedComponent (1 : center G) := by
  constructor
  · rintro ⟨⟨z, hz⟩, hconn, rfl⟩
    exact ⟨hz, hconn⟩
  · rintro ⟨hz, hconn⟩
    exact ⟨⟨g, hz⟩, hconn, rfl⟩

variable {G} in
/-- Coercion membership criterion for `Subgroup.centerConnectedComponent` on elements of
`Subgroup.center G`. -/
theorem coe_mem_centerConnectedComponent_iff (z : center G) :
    (z : G) ∈ centerConnectedComponent G ↔ z ∈ connectedComponent (1 : center G) := by
  simp

/-- The underlying set of `Subgroup.centerConnectedComponent G` is the image of
`connectedComponent (1 : Subgroup.center G)` under `Subtype.val`. -/
theorem coe_centerConnectedComponent :
    (centerConnectedComponent G : Set G) =
      (Subtype.val : center G → G) '' connectedComponent (1 : center G) :=
  (rfl)

/-- The connected center $Z_0(G)$ is contained in the center $Z(G)$. -/
theorem centerConnectedComponent_le_center :
    centerConnectedComponent G ≤ center G :=
  map_subtype_le _

/-- The connected center $Z_0(G)$ is contained in the identity component $G^\circ$. -/
theorem centerConnectedComponent_le_connectedComponentOfOne :
    centerConnectedComponent G ≤ connectedComponentOfOne G :=
  map_connectedComponentOfOne_le continuous_subtype_val

/-- The connected center $Z_0(G)$ is contained in $Z(G) \cap G^\circ$. -/
theorem centerConnectedComponent_le_center_inf_connectedComponentOfOne :
    centerConnectedComponent G ≤ center G ⊓ connectedComponentOfOne G :=
  le_inf (centerConnectedComponent_le_center G)
    (centerConnectedComponent_le_connectedComponentOfOne G)

/-- In a commutative topological group, $Z_0(G)$ coincides with the identity component $G^\circ$. -/
theorem centerConnectedComponent_eq_connectedComponentOfOne [IsMulCommutative G] :
    centerConnectedComponent G = connectedComponentOfOne G := by
  refine le_antisymm (centerConnectedComponent_le_connectedComponentOfOne G) fun g hg ↦ ?_
  have htop : center G = ⊤ := center_eq_top
  let e : G ≃ₜ* center G :=
    { toFun := fun x ↦ ⟨x, htop.ge (mem_top x)⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtype_val }
  have he : (⟨g, htop.ge (mem_top g)⟩ : center G) ∈ connectedComponentOfOne (center G) := by
    rw [← e.map_connectedComponentOfOne]
    exact mem_map_of_mem _ hg
  exact mem_centerConnectedComponent_iff.mpr ⟨htop.ge (mem_top g), he⟩

/-- The connected center $Z_0(G)$ is a normal subgroup of $G$. -/
instance instNormalCenterConnectedComponent : (centerConnectedComponent G).Normal :=
  normal_of_le_center (centerConnectedComponent_le_center G)

/-- In a Hausdorff topological group $G$, the connected center $Z_0(G)$ is closed in $G$. -/
instance isClosed_centerConnectedComponent [T2Space G] :
    IsClosed (centerConnectedComponent G : Set G) := by
  rw [coe_centerConnectedComponent]
  exact (isClosed_center (G := G)).isClosedEmbedding_subtypeVal.isClosedMap _
    isClosed_connectedComponent

/-- The connected center $Z_0(G)$ is a connected subset of $G$. -/
theorem isConnected_centerConnectedComponent :
    IsConnected (centerConnectedComponent G : Set G) := by
  rw [coe_centerConnectedComponent]
  exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn

/-- The connected center $Z_0(G)$ is a connected space in the subspace topology. -/
instance instConnectedSpaceCenterConnectedComponent :
    ConnectedSpace (centerConnectedComponent G) :=
  isConnected_iff_connectedSpace.mp (isConnected_centerConnectedComponent G)

/-- Multiplication in $Z_0(G)$ is commutative. -/
instance instIsMulCommutativeCenterConnectedComponent :
    IsMulCommutative (centerConnectedComponent G) where
  is_comm :=
    ⟨fun a b ↦ Subtype.ext (mem_center_iff.mp (centerConnectedComponent_le_center G b.2) a)⟩

/-- Explicit `CommGroup` structure on `Subgroup.centerConnectedComponent G`. -/
@[instance_reducible]
def commGroupCenterConnectedComponent :
    CommGroup (centerConnectedComponent G) :=
  { (inferInstance : Group (centerConnectedComponent G)) with mul_comm := mul_comm' }

variable {G}

/-- If $H$ is a topologically characteristic subgroup of a topological group $G$, then the embedded
identity component `(H^\circ).map H.subtype` is also topologically characteristic in $G$. -/
theorem isTopCharacteristic_map_connectedComponentOfOne {H : Subgroup G}
    (hH : TauCeti.IsTopCharacteristic G H) :
    TauCeti.IsTopCharacteristic G ((connectedComponentOfOne H).map H.subtype) := by
  refine TauCeti.isTopCharacteristic_iff_map_eq.mpr fun φ ↦ ?_
  have hmap : H.map φ.toMulEquiv.toMonoidHom = H :=
    TauCeti.isTopCharacteristic_iff_map_eq.mp hH φ
  have hsymm : H.map φ.symm.toMulEquiv.toMonoidHom = H :=
    TauCeti.isTopCharacteristic_iff_map_eq.mp hH φ.symm
  let φH : H ≃ₜ* H :=
    { toFun := fun x ↦ ⟨φ x.1, hmap.le (mem_map_of_mem _ x.2)⟩
      invFun := fun x ↦ ⟨φ.symm x.1, hsymm.le (mem_map_of_mem _ x.2)⟩
      left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (φ.apply_symm_apply x.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul φ x.1 y.1)
      continuous_toFun := (φ.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (φ.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  have hcomp :
      φ.toMulEquiv.toMonoidHom.comp H.subtype = H.subtype.comp φH.toMulEquiv.toMonoidHom :=
    MonoidHom.ext fun _ ↦ rfl
  rw [map_map, hcomp, ← map_map, φH.map_connectedComponentOfOne]

variable (G) in
/-- The connected center $Z_0(G)$ is topologically characteristic in $G$: every continuous
automorphism of $G$ maps $Z_0(G)$ onto itself. -/
theorem isTopCharacteristic_centerConnectedComponent :
    TauCeti.IsTopCharacteristic G (centerConnectedComponent G) :=
  isTopCharacteristic_map_connectedComponentOfOne
    (centerCharacteristic (G := G)).isTopCharacteristic

/-- Every totally disconnected normal subgroup of a preconnected topological group is contained in
the center: conjugation by $G$ defines a continuous map from a preconnected space into a totally
disconnected subset, which must be constant and equal to its value at $1$. -/
theorem le_center_of_normal_of_isTotallyDisconnected [PreconnectedSpace G] {D : Subgroup G}
    [hN : D.Normal] (hD : IsTotallyDisconnected (D : Set G)) :
    D ≤ center G := by
  intro d hd
  rw [mem_center_iff]
  intro g
  let c : G → G := fun x ↦ x * d * x⁻¹
  have hc : Continuous c := (continuous_id.mul continuous_const).mul continuous_inv
  have hsubD : Set.range c ⊆ (D : Set G) := by
    rintro _ ⟨x, rfl⟩
    exact hN.conj_mem d hd x
  have hsub : (Set.range c).Subsingleton := hD (Set.range c) hsubD (isPreconnected_range hc)
  have hval : g * d * g⁻¹ = d := by
    have heq : c g = c 1 := hsub ⟨g, rfl⟩ ⟨1, rfl⟩
    simpa [c] using heq
  exact mul_inv_eq_iff_eq_mul.mp hval

/-- Every normal subgroup $D$ with `[TotallyDisconnectedSpace D]` in a preconnected topological
group $G$ is contained in `Subgroup.center G`. -/
theorem le_center_of_normal_of_totallyDisconnectedSpace [PreconnectedSpace G] (D : Subgroup G)
    [D.Normal] [TotallyDisconnectedSpace D] :
    D ≤ center G := by
  intro d hd
  rw [mem_center_iff]
  intro g
  let c : G → D := fun x ↦ ⟨x * d * x⁻¹, Normal.conj_mem d hd x⟩
  have hc : Continuous c :=
    continuous_induced_rng.mpr ((continuous_id.mul continuous_const).mul continuous_inv)
  have hsub : (Set.range c).Subsingleton :=
    TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (Set.subset_univ _)
      (isPreconnected_range hc)
  have hval : g * d * g⁻¹ = d := by
    simpa [c] using congrArg Subtype.val (hsub ⟨g, rfl⟩ ⟨1, rfl⟩)
  exact mul_inv_eq_iff_eq_mul.mp hval

/-- In a preconnected topological group, a totally disconnected subgroup is normal if and only if
it is contained in the center. -/
theorem normal_iff_le_center_of_totallyDisconnectedSpace [PreconnectedSpace G] (D : Subgroup G)
    [TotallyDisconnectedSpace D] :
    D.Normal ↔ D ≤ center G :=
  ⟨fun hN ↦
    let _ := hN
    le_center_of_normal_of_totallyDisconnectedSpace D,
    normal_of_le_center⟩

end CenterConnectedComponent

end Subgroup

namespace ContinuousMulEquiv

/-- Continuous multiplicative equivalences transport `Subgroup.centerConnectedComponent` to
`Subgroup.centerConnectedComponent`. -/
theorem map_centerConnectedComponent {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (e : G ≃ₜ* H) :
    (Subgroup.centerConnectedComponent G).map e.toMulEquiv.toMonoidHom =
      Subgroup.centerConnectedComponent H := by
  have hZ : (Subgroup.center G).map e.toMulEquiv.toMonoidHom = Subgroup.center H :=
    Subgroup.map_center_eq e.toMulEquiv
  have hZsymm : (Subgroup.center H).map e.symm.toMulEquiv.toMonoidHom = Subgroup.center G :=
    Subgroup.map_center_eq e.symm.toMulEquiv
  let eZ : Subgroup.center G ≃ₜ* Subgroup.center H :=
    { toFun := fun x ↦ ⟨e x.1, hZ.le (Subgroup.mem_map_of_mem _ x.2)⟩
      invFun := fun x ↦ ⟨e.symm x.1, hZsymm.le (Subgroup.mem_map_of_mem _ x.2)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (e.apply_symm_apply x.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul e x.1 y.1)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  have hcomp :
      e.toMulEquiv.toMonoidHom.comp (Subgroup.center G).subtype =
        (Subgroup.center H).subtype.comp eZ.toMulEquiv.toMonoidHom :=
    MonoidHom.ext fun _ ↦ rfl
  rw [Subgroup.centerConnectedComponent_def, Subgroup.centerConnectedComponent_def,
    Subgroup.map_map, hcomp, ← Subgroup.map_map, eZ.map_connectedComponentOfOne]

end ContinuousMulEquiv

/-! ### 2. Semisimple Connected Compact Groups and the $\mathrm{SU}(2)$ Benchmark -/

namespace TopologicalGroup

/-- A group $G$ equipped with a topology is a **semisimple connected compact group**
(Hofmann--Morris, *The Structure of Compact Groups*) if it is a compact Hausdorff connected
topological group whose algebraic commutator subgroup is the whole group: $[G, G] = \top$. -/
def IsSemisimpleConnectedCompact (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  IsTopologicalGroup G ∧ CompactSpace G ∧ T2Space G ∧ ConnectedSpace G ∧ commutator G = ⊤

/-- Definitional unfolding of `TopologicalGroup.IsSemisimpleConnectedCompact`. -/
lemma isSemisimpleConnectedCompact_def (G : Type*) [Group G] [TopologicalSpace G] :
    IsSemisimpleConnectedCompact G =
      (IsTopologicalGroup G ∧ CompactSpace G ∧ T2Space G ∧ ConnectedSpace G ∧ commutator G = ⊤) :=
  (rfl)

@[simp, grind =]
theorem isSemisimpleConnectedCompact_iff (G : Type*) [Group G] [TopologicalSpace G] :
    IsSemisimpleConnectedCompact G ↔
      IsTopologicalGroup G ∧ CompactSpace G ∧ T2Space G ∧ ConnectedSpace G ∧ commutator G = ⊤ :=
  Iff.rfl

namespace IsSemisimpleConnectedCompact

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

/-- Underlying `IsTopologicalGroup` witness of `IsSemisimpleConnectedCompact`. -/
theorem isTopologicalGroup (hG : IsSemisimpleConnectedCompact G) : IsTopologicalGroup G := hG.1

/-- Underlying `CompactSpace` witness of `IsSemisimpleConnectedCompact`. -/
theorem compactSpace (hG : IsSemisimpleConnectedCompact G) : CompactSpace G := hG.2.1

/-- Underlying `T2Space` witness of `IsSemisimpleConnectedCompact`. -/
theorem t2Space (hG : IsSemisimpleConnectedCompact G) : T2Space G := hG.2.2.1

/-- Underlying `ConnectedSpace` witness of `IsSemisimpleConnectedCompact`. -/
theorem connectedSpace (hG : IsSemisimpleConnectedCompact G) : ConnectedSpace G := hG.2.2.2.1

/-- Underlying perfectness witness `commutator G = ⊤` of `IsSemisimpleConnectedCompact`. -/
theorem commutator_eq_top (hG : IsSemisimpleConnectedCompact G) : commutator G = ⊤ := hG.2.2.2.2

/-- A commutative semisimple connected compact group is trivial. -/
theorem subsingleton_of_isMulCommutative [IsMulCommutative G]
    (hG : IsSemisimpleConnectedCompact G) : Subsingleton G := by
  have hbt : (⊥ : Subgroup G) = ⊤ := (commutator_eq_bot G).symm.trans hG.commutator_eq_top
  exact subsingleton_of_forall_eq 1 fun g ↦ Subgroup.mem_bot.mp (hbt.ge (Subgroup.mem_top g))

/-- Transporting `IsSemisimpleConnectedCompact` forward along a continuous multiplicative
equivalence `e : G ≃ₜ* H`. -/
theorem of_continuousMulEquiv (hG : IsSemisimpleConnectedCompact G) (e : G ≃ₜ* H) :
    IsSemisimpleConnectedCompact H := by
  have := hG.isTopologicalGroup
  have := hG.compactSpace
  have := hG.t2Space
  have := hG.connectedSpace
  refine ⟨e.symm.toHomeomorph.isInducing.isTopologicalGroup e.symm.toMulEquiv.toMonoidHom,
    e.toHomeomorph.compactSpace, e.toHomeomorph.t2Space,
    e.surjective.connectedSpace e.continuous, ?_⟩
  rw [← map_commutator_of_surjective (f := e.toMulEquiv.toMonoidHom) e.surjective,
    hG.commutator_eq_top, Subgroup.map_top,
    MonoidHom.range_eq_top_of_surjective e.toMulEquiv.toMonoidHom e.surjective]

/-- Any quotient of a semisimple connected compact group by a closed normal subgroup is again a
semisimple connected compact group. -/
theorem quotient (hG : IsSemisimpleConnectedCompact G) (N : Subgroup G) [N.Normal]
    [IsClosed (N : Set G)] : IsSemisimpleConnectedCompact (G ⧸ N) := by
  have := hG.isTopologicalGroup
  have := hG.compactSpace
  have := hG.t2Space
  have := hG.connectedSpace
  refine ⟨inferInstance, inferInstance, inferInstance,
    (QuotientGroup.mk'_surjective N).connectedSpace QuotientGroup.continuous_mk, ?_⟩
  rw [← map_commutator_of_surjective (QuotientGroup.mk'_surjective N), hG.commutator_eq_top,
    Subgroup.map_top, MonoidHom.range_eq_top_of_surjective _ (QuotientGroup.mk'_surjective N)]

/-- A binary product of semisimple connected compact groups is semisimple connected compact. -/
theorem prod (hG : IsSemisimpleConnectedCompact G) (hH : IsSemisimpleConnectedCompact H) :
    IsSemisimpleConnectedCompact (G × H) := by
  have := hG.isTopologicalGroup
  have := hG.compactSpace
  have := hG.t2Space
  have := hG.connectedSpace
  have := hH.isTopologicalGroup
  have := hH.compactSpace
  have := hH.t2Space
  have := hH.connectedSpace
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  have htop : (⊤ : Subgroup (G × H)) = (⊤ : Subgroup G).prod (⊤ : Subgroup H) :=
    Subgroup.top_prod_top.symm
  rw [commutator_def, htop, Subgroup.commutator_prod_prod, ← commutator_def, ← commutator_def,
    hG.commutator_eq_top, hH.commutator_eq_top, Subgroup.top_prod_top]

end IsSemisimpleConnectedCompact

/-- Invariance of `IsSemisimpleConnectedCompact` under continuous multiplicative equivalences. -/
theorem isSemisimpleConnectedCompact_congr {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) :
    IsSemisimpleConnectedCompact G ↔ IsSemisimpleConnectedCompact H :=
  ⟨fun h ↦ h.of_continuousMulEquiv e, fun h ↦ h.of_continuousMulEquiv e.symm⟩

/-- Positive base witness: the one-element group `PUnit` is semisimple, connected, and compact. -/
theorem isSemisimpleConnectedCompact_punit : IsSemisimpleConnectedCompact PUnit :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, Subsingleton.elim _ _⟩

/-- Every nontrivial commutative group fails `IsSemisimpleConnectedCompact`. -/
theorem not_isSemisimpleConnectedCompact_of_nontrivial_comm (G : Type*) [Group G]
    [TopologicalSpace G] [IsMulCommutative G] [Nontrivial G] :
    ¬ IsSemisimpleConnectedCompact G :=
  fun hG ↦ not_subsingleton G hG.subsingleton_of_isMulCommutative

/-- Negative sharpness witness: `Circle` is a compact Hausdorff connected topological group, but is
not semisimple because it is commutative and nontrivial (`commutator Circle = ⊥ ≠ ⊤`). -/
theorem not_isSemisimpleConnectedCompact_circle : ¬ IsSemisimpleConnectedCompact Circle := by
  have hne : (1 : Circle) ≠ -1 := fun h ↦ by
    have hval : (1 : ℂ) = -1 := by simpa using congrArg Subtype.val h
    norm_num at hval
  have : Nontrivial Circle := ⟨⟨1, -1, hne⟩⟩
  exact not_isSemisimpleConnectedCompact_of_nontrivial_comm Circle

/-- `TauCeti.SU2` is a connected topological space: every element is conjugate to `torusExp θ`,
which is joined to `1 = torusExp 0` by the continuous one-parameter path `t ↦ torusExp (t * θ)`. -/
theorem connectedSpace_su2 : ConnectedSpace TauCeti.SU2 := by
  rw [connectedSpace_iff_connectedComponent]
  refine ⟨1, Set.eq_univ_iff_forall.mpr fun g ↦ ?_⟩
  obtain ⟨θ, u, rfl⟩ :=
    (TauCeti.SU2.exists_isConj_torusExp g).imp fun θ h ↦ isConj_iff.mp h.symm
  let γ : ℝ → TauCeti.SU2 := fun t ↦
    (u : TauCeti.SU2) * TauCeti.SU2.torusHom (Circle.exp (t * θ)) * (u : TauCeti.SU2)⁻¹
  have hγ : Continuous γ :=
    ((continuous_const.mul (TauCeti.SU2.continuous_torusHom.comp
      (Circle.exp.continuous.comp (continuous_id.mul continuous_const)))).mul continuous_const)
  have h0 : γ 0 = 1 := by simp [γ]
  have h1 : γ 1 = (u : TauCeti.SU2) * TauCeti.SU2.torusExp θ * (u : TauCeti.SU2)⁻¹ := by
    simp [γ, TauCeti.SU2.torusExp_def]
  have hpre : IsPreconnected (Set.range γ) := isPreconnected_range hγ
  rw [← h0]
  exact hpre.subset_connectedComponent ⟨0, rfl⟩ ⟨1, h1⟩

/-- Every element of `TauCeti.SU2` is a single commutator, so `commutator TauCeti.SU2 = ⊤`. -/
theorem commutator_su2_eq_top : commutator TauCeti.SU2 = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro g
  obtain ⟨θ, hconj⟩ := TauCeti.SU2.exists_isConj_torusExp g
  obtain ⟨u, rfl⟩ := isConj_iff.mp hconj.symm
  set z : Circle := Circle.exp (θ / 2)
  have hsq : z * z = Circle.exp θ := by rw [← Circle.exp_add, add_halves]
  have hexp : TauCeti.SU2.torusExp θ =
      TauCeti.SU2.torusHom z * TauCeti.SU2.torusHom z := by
    rw [TauCeti.SU2.torusExp_def, ← hsq, map_mul]
  have hcomm : ⁅TauCeti.SU2.torusHom z, TauCeti.SU2.weylElement⁆ =
      TauCeti.SU2.torusHom z * TauCeti.SU2.torusHom z := by
    have hweyl : TauCeti.SU2.weylElement * (TauCeti.SU2.torusHom z)⁻¹ * TauCeti.SU2.weylElement⁻¹ =
        TauCeti.SU2.torusHom z := by
      rw [← map_inv, TauCeti.SU2.weylElement_conj_torusHom, inv_inv]
    calc
      ⁅TauCeti.SU2.torusHom z, TauCeti.SU2.weylElement⁆
          = TauCeti.SU2.torusHom z *
              (TauCeti.SU2.weylElement * (TauCeti.SU2.torusHom z)⁻¹ *
                TauCeti.SU2.weylElement⁻¹) := by
            simp only [commutatorElement_def, mul_assoc]
      _ = TauCeti.SU2.torusHom z * TauCeti.SU2.torusHom z := by rw [hweyl]
  have hmem : TauCeti.SU2.torusExp θ ∈ commutator TauCeti.SU2 := by
    rw [hexp, ← hcomm, commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  exact Subgroup.Normal.conj_mem _ hmem (u : TauCeti.SU2)

/-- Non-degenerate positive witness: $G = \mathrm{SU}(2)$ (`TauCeti.SU2`) is a nontrivial
semisimple connected compact group. -/
theorem isSemisimpleConnectedCompact_su2 : IsSemisimpleConnectedCompact TauCeti.SU2 :=
  ⟨inferInstance, inferInstance, inferInstance, connectedSpace_su2, commutator_su2_eq_top⟩

end TopologicalGroup

namespace Subgroup

private theorem coe_torusHom_neg_one :
    (TauCeti.SU2.torusHom (-1) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  rw [TauCeti.SU2.coe_torusHom]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- For $G = \mathrm{SU}(2)$, the connected center $Z_0(\mathrm{SU}(2))$ is trivial because
$Z(\mathrm{SU}(2)) = \{\pm I\}$ is finite Hausdorff. -/
theorem centerConnectedComponent_su2_eq_bot :
    centerConnectedComponent TauCeti.SU2 = ⊥ := by
  refine eq_bot_iff.mpr fun g hg ↦ ?_
  obtain ⟨hz, hconn⟩ := mem_centerConnectedComponent_iff.mp hg
  let negOne : TauCeti.SU2 := TauCeti.SU2.torusHom (-1)
  have hfin : (center TauCeti.SU2 : Set TauCeti.SU2).Finite := by
    refine ({1, negOne} : Set TauCeti.SU2).toFinite.subset fun x hx ↦ ?_
    have hker : x ∈ TauCeti.SU2.toSO3.ker := TauCeti.SU2.ker_toSO3.symm ▸ hx
    rcases (TauCeti.SU2.toSO3_eq_one_iff x).mp hker with h1 | hm1
    · exact Or.inl (Subtype.ext h1)
    · exact Or.inr (Subtype.ext (hm1.trans coe_torusHom_neg_one.symm))
  have : Finite (center TauCeti.SU2) := hfin.to_subtype
  have : DiscreteTopology (center TauCeti.SU2) := Finite.instDiscreteTopology
  have hsing : connectedComponent (1 : center TauCeti.SU2) = {1} :=
    totallyDisconnectedSpace_iff_connectedComponent_singleton.mp inferInstance 1
  rw [hsing, Set.mem_singleton_iff] at hconn
  exact mem_bot.mpr (congrArg Subtype.val hconn)

/-- On $G = \mathrm{SU}(2)$, $Z_0(G) = \bot$ is strictly smaller than
$Z(G) \cap G^\circ = \{\pm I\}$, showing that
`(Subgroup.center G) ⊓ (Subgroup.connectedComponentOfOne G)` does not coincide with $Z_0(G)$. -/
theorem centerConnectedComponent_su2_lt_center_inf_connectedComponentOfOne :
    centerConnectedComponent TauCeti.SU2 <
      center TauCeti.SU2 ⊓ connectedComponentOfOne TauCeti.SU2 := by
  refine lt_of_le_of_ne (centerConnectedComponent_le_center_inf_connectedComponentOfOne _) ?_
  intro heq
  let negOne : TauCeti.SU2 := TauCeti.SU2.torusHom (-1)
  have hm1_center : negOne ∈ center TauCeti.SU2 := by
    rw [← TauCeti.SU2.ker_toSO3, MonoidHom.mem_ker, TauCeti.SU2.toSO3_eq_one_iff]
    exact Or.inr coe_torusHom_neg_one
  have hm1_conn : negOne ∈ connectedComponentOfOne TauCeti.SU2 := by
    have _ : ConnectedSpace TauCeti.SU2 := TopologicalGroup.connectedSpace_su2
    rw [connectedComponentOfOne_eq_top]
    exact mem_top _
  have hm1_bot : negOne ∈ (⊥ : Subgroup TauCeti.SU2) := by
    rw [← centerConnectedComponent_su2_eq_bot, heq]
    exact ⟨hm1_center, hm1_conn⟩
  have h1m1 : (-1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    coe_torusHom_neg_one.symm.trans (congrArg Subtype.val (mem_bot.mp hm1_bot))
  have h00 : (-1 : ℂ) = 1 := by
    simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h1m1
  norm_num at h00

end Subgroup

/-! ### 3. The Birkhoff Automorphism Group $\mathrm{Aut}_{\mathrm{Birk}}(G)$ -/

namespace TopologicalGroup

/-- The group of continuous multiplicative self-equivalences $G \simeq_t^* G$ equipped with
Birkhoff's two-sided compact-open topology, induced from $C(G, G) \times C(G, G)$ via
$\varphi \mapsto (\varphi, \varphi^{-1})$.

Unlike `TauCeti.ContinuousAut G` (which carries the profinite congruence topology), `BirkhoffAut G`
is a topological group for every locally compact topological group $G$. -/
structure BirkhoffAut (G : Type*) [Mul G] [TopologicalSpace G] where
  /-- Package a continuous multiplicative self-equivalence as an element of `BirkhoffAut G`. -/
  ofContinuousMulEquiv ::
  /-- The underlying continuous multiplicative self-equivalence `G ≃ₜ* G`. -/
  toContinuousMulEquiv : G ≃ₜ* G

namespace BirkhoffAut

section Mul

variable {G : Type*} [Mul G] [TopologicalSpace G]

/-- `EquivLike` coercion and inversion for `BirkhoffAut G`. -/
instance instEquivLike : EquivLike (BirkhoffAut G) G G where
  coe φ := φ.toContinuousMulEquiv
  inv φ := φ.toContinuousMulEquiv.symm
  left_inv φ := φ.toContinuousMulEquiv.left_inv
  right_inv φ := φ.toContinuousMulEquiv.right_inv
  coe_injective' φ ψ h₁ _ := by
    cases φ; cases ψ; congr; exact DFunLike.coe_injective h₁

/-- `MulEquivClass` witness for `BirkhoffAut G`. -/
instance instMulEquivClass : MulEquivClass (BirkhoffAut G) G G where
  map_mul φ := map_mul φ.toContinuousMulEquiv

/-- `HomeomorphClass` witness for `BirkhoffAut G`. -/
instance instHomeomorphClass : HomeomorphClass (BirkhoffAut G) G G where
  map_continuous φ := φ.toContinuousMulEquiv.continuous
  inv_continuous φ := φ.toContinuousMulEquiv.symm.continuous

@[ext]
theorem ext {φ ψ : BirkhoffAut G} (h : ∀ x, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

@[simp, grind =]
theorem coe_ofContinuousMulEquiv (e : G ≃ₜ* G) : ⇑(ofContinuousMulEquiv e) = e := (rfl)

@[simp, grind =]
theorem coe_toContinuousMulEquiv (φ : BirkhoffAut G) : ⇑φ.toContinuousMulEquiv = φ := (rfl)

@[simp, grind =]
theorem ofContinuousMulEquiv_toContinuousMulEquiv (φ : BirkhoffAut G) :
    ofContinuousMulEquiv φ.toContinuousMulEquiv = φ := (rfl)

/-- Group structure on `BirkhoffAut G` under composition: `(φ * ψ) x = φ (ψ x)`, matching
`TauCeti.ContinuousAut G` and `MulAut G`. -/
instance instGroup : Group (BirkhoffAut G) where
  mul φ ψ := ⟨ψ.toContinuousMulEquiv.trans φ.toContinuousMulEquiv⟩
  one := ⟨ContinuousMulEquiv.refl G⟩
  inv φ := ⟨φ.toContinuousMulEquiv.symm⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel φ := ext φ.toContinuousMulEquiv.symm_apply_apply

/-- Default identity automorphism for `Inhabited (BirkhoffAut G)`. -/
instance instInhabited : Inhabited (BirkhoffAut G) := ⟨1⟩

theorem mul_def (φ ψ : BirkhoffAut G) :
    φ * ψ = ⟨ψ.toContinuousMulEquiv.trans φ.toContinuousMulEquiv⟩ := (rfl)

theorem one_def : (1 : BirkhoffAut G) = ⟨ContinuousMulEquiv.refl G⟩ := (rfl)

theorem inv_def (φ : BirkhoffAut G) : φ⁻¹ = ⟨φ.toContinuousMulEquiv.symm⟩ := (rfl)

@[simp, grind =]
theorem coe_mul (φ ψ : BirkhoffAut G) : ⇑(φ * ψ) = φ ∘ ψ := (rfl)

@[simp, grind =]
theorem coe_one : ⇑(1 : BirkhoffAut G) = id := (rfl)

@[grind =]
theorem coe_inv (φ : BirkhoffAut G) : ⇑φ⁻¹ = φ.toContinuousMulEquiv.symm := (rfl)

@[simp, grind =]
theorem mul_apply (φ ψ : BirkhoffAut G) (x : G) : (φ * ψ) x = φ (ψ x) := (rfl)

@[simp, grind =]
theorem one_apply (x : G) : (1 : BirkhoffAut G) x = x := (rfl)

@[grind =]
theorem inv_apply (φ : BirkhoffAut G) (x : G) : φ⁻¹ x = φ.toContinuousMulEquiv.symm x := (rfl)

@[simp, grind =]
theorem inv_apply_self (φ : BirkhoffAut G) (x : G) : φ⁻¹ (φ x) = x :=
  φ.toContinuousMulEquiv.symm_apply_apply x

@[simp, grind =]
theorem apply_inv_self (φ : BirkhoffAut G) (x : G) : φ (φ⁻¹ x) = x :=
  φ.toContinuousMulEquiv.apply_symm_apply x

/-- Group isomorphism identifying `BirkhoffAut G` with `TauCeti.ContinuousAut G` as abstract
groups. -/
def toContinuousAut : BirkhoffAut G ≃* TauCeti.ContinuousAut G where
  toFun φ := φ.toContinuousMulEquiv
  invFun φ := ⟨φ⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem toContinuousAut_apply (φ : BirkhoffAut G) :
    toContinuousAut φ = φ.toContinuousMulEquiv := (rfl)

@[simp, grind =]
theorem toContinuousAut_symm_apply (φ : TauCeti.ContinuousAut G) :
    toContinuousAut.symm φ = ofContinuousMulEquiv φ := (rfl)

/-- Forgetful group homomorphism from `BirkhoffAut G` to abstract automorphisms `MulAut G`. -/
def toMulAut : BirkhoffAut G →* MulAut G where
  toFun φ := φ.toContinuousMulEquiv.toMulEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem coe_toMulAut (φ : BirkhoffAut G) : ⇑(toMulAut φ) = φ := (rfl)

theorem toMulAut_injective : Function.Injective (toMulAut (G := G)) :=
  fun _ _ h ↦ ext fun x ↦ by simpa using DFunLike.congr_fun h x

/-- The two-sided continuous-map pair $(\varphi, \varphi^{-1}) \in C(G, G) \times C(G, G)$. -/
def toContinuousMapPair (φ : BirkhoffAut G) : C(G, G) × C(G, G) :=
  ((φ : C(G, G)), ((φ⁻¹ : BirkhoffAut G) : C(G, G)))

theorem toContinuousMapPair_def (φ : BirkhoffAut G) :
    toContinuousMapPair φ = ((φ : C(G, G)), ((φ⁻¹ : BirkhoffAut G) : C(G, G))) := (rfl)

@[simp, grind =]
theorem toContinuousMapPair_fst (φ : BirkhoffAut G) :
    (toContinuousMapPair φ).1 = (φ : C(G, G)) := (rfl)

@[simp, grind =]
theorem toContinuousMapPair_snd (φ : BirkhoffAut G) :
    (toContinuousMapPair φ).2 = ((φ⁻¹ : BirkhoffAut G) : C(G, G)) := (rfl)

@[simp, grind =]
theorem toContinuousMapPair_one :
    toContinuousMapPair (1 : BirkhoffAut G) = (ContinuousMap.id G, ContinuousMap.id G) := (rfl)

@[simp, grind =]
theorem toContinuousMapPair_inv (φ : BirkhoffAut G) :
    toContinuousMapPair φ⁻¹ = Prod.swap (toContinuousMapPair φ) := (rfl)

theorem toContinuousMapPair_injective : Function.Injective (toContinuousMapPair (G := G)) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun (congrArg Prod.fst h) x

/-- Birkhoff's two-sided compact-open topology on `BirkhoffAut G`, induced from
`C(G, G) × C(G, G)` along `toContinuousMapPair`. -/
instance instTopologicalSpace : TopologicalSpace (BirkhoffAut G) :=
  TopologicalSpace.induced toContinuousMapPair inferInstance

theorem isInducing_toContinuousMapPair :
    Topology.IsInducing (toContinuousMapPair (G := G)) := ⟨rfl⟩

theorem isEmbedding_toContinuousMapPair :
    Topology.IsEmbedding (toContinuousMapPair (G := G)) :=
  ⟨isInducing_toContinuousMapPair, toContinuousMapPair_injective⟩

/-- Forward coercion `BirkhoffAut G → C(G, G)` is continuous. -/
@[fun_prop]
theorem continuous_toContinuousMap : Continuous (fun φ : BirkhoffAut G ↦ (φ : C(G, G))) :=
  continuous_fst.comp isInducing_toContinuousMapPair.continuous

/-- Inverse coercion `φ ↦ (φ⁻¹ : C(G, G))` from `BirkhoffAut G` to `C(G, G)` is continuous. -/
@[fun_prop]
theorem continuous_inv_toContinuousMap :
    Continuous (fun φ : BirkhoffAut G ↦ ((φ⁻¹ : BirkhoffAut G) : C(G, G))) :=
  continuous_snd.comp isInducing_toContinuousMapPair.continuous

/-- A map into `BirkhoffAut G` is continuous if and only if both `x ↦ (f x : C(G, G))` and
`x ↦ ((f x)⁻¹ : C(G, G))` are continuous into `C(G, G)` with the compact-open topology. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → BirkhoffAut G} :
    Continuous f ↔
      Continuous (fun x ↦ (f x : C(G, G))) ∧
        Continuous (fun x ↦ (((f x)⁻¹ : BirkhoffAut G) : C(G, G))) := by
  rw [isInducing_toContinuousMapPair.continuous_iff]
  exact ⟨fun h ↦ ⟨continuous_fst.comp h, continuous_snd.comp h⟩,
    fun ⟨h₁, h₂⟩ ↦ h₁.prodMk h₂⟩

/-- Inversion on `BirkhoffAut G` is always continuous, since it swaps the two `C(G, G)` factors. -/
instance instContinuousInv : ContinuousInv (BirkhoffAut G) where
  continuous_inv :=
    continuous_iff.mpr ⟨continuous_inv_toContinuousMap, continuous_toContinuousMap⟩

/-- `BirkhoffAut G` inherits $T_0$ separation from $G$. -/
instance instT0Space [T0Space G] : T0Space (BirkhoffAut G) :=
  isEmbedding_toContinuousMapPair.t0Space

/-- `BirkhoffAut G` inherits $T_1$ separation from $G$. -/
instance instT1Space [T1Space G] : T1Space (BirkhoffAut G) :=
  isEmbedding_toContinuousMapPair.t1Space

/-- `BirkhoffAut G` inherits Hausdorffness ($T_2$) from $G$. -/
instance instT2Space [T2Space G] : T2Space (BirkhoffAut G) :=
  isEmbedding_toContinuousMapPair.t2Space

/-- `BirkhoffAut G` inherits regularity from $G$. -/
instance instRegularSpace [RegularSpace G] : RegularSpace (BirkhoffAut G) :=
  isEmbedding_toContinuousMapPair.regularSpace

/-- `BirkhoffAut G` inherits $T_3$ regularity from $G$. -/
instance instT3Space [T3Space G] : T3Space (BirkhoffAut G) :=
  isEmbedding_toContinuousMapPair.t3Space

/-- Multiplication on `BirkhoffAut G` is continuous when $G$ is locally compact, via continuity of
composition on `C(G, G)` in the compact-open topology. -/
instance instContinuousMul [LocallyCompactSpace G] : ContinuousMul (BirkhoffAut G) where
  continuous_mul := by
    refine continuous_iff.mpr ⟨?_, ?_⟩
    · exact (continuous_toContinuousMap.comp continuous_fst).compCM
        (continuous_toContinuousMap.comp continuous_snd)
    · have h2 : Continuous (fun p : BirkhoffAut G × BirkhoffAut G ↦
          ((p.2⁻¹ : BirkhoffAut G) : C(G, G)).comp ((p.1⁻¹ : BirkhoffAut G) : C(G, G))) :=
        (continuous_inv_toContinuousMap.comp continuous_snd).compCM
          (continuous_inv_toContinuousMap.comp continuous_fst)
      refine h2.congr fun p ↦ ?_
      ext x
      simp [mul_inv_rev]

/-- **Birkhoff's topological automorphism group theorem**: when $G$ is locally compact,
`BirkhoffAut G` is a topological group. -/
instance instIsTopologicalGroup [LocallyCompactSpace G] : IsTopologicalGroup (BirkhoffAut G) where

/-- Evaluation `BirkhoffAut G × G → G` is jointly continuous when $G$ is locally compact. -/
instance instContinuousEval [LocallyCompactSpace G] : ContinuousEval (BirkhoffAut G) G G :=
  ContinuousEval.of_continuous_forget continuous_toContinuousMap

/-- Joint continuity of evaluation `BirkhoffAut G × G → G` when $G$ is locally compact. -/
@[fun_prop]
theorem continuous_eval [LocallyCompactSpace G] :
    Continuous (fun p : BirkhoffAut G × G ↦ p.1 p.2) :=
  ContinuousEval.continuous_eval

/-- For any group $H$ with continuous inversion (in particular any topological group $H$), a group
homomorphism `f : H →* BirkhoffAut G` is continuous whenever its uncurried action
`H × G → G` is jointly continuous — without requiring local compactness of $G$. -/
theorem continuous_of_continuous_eval {H : Type*} [Group H] [TopologicalSpace H] [ContinuousInv H]
    {f : H →* BirkhoffAut G} (hf : Continuous (fun p : H × G ↦ f p.1 p.2)) :
    Continuous f := by
  refine continuous_iff.mpr ⟨ContinuousMap.continuous_of_continuous_uncurry _ hf, ?_⟩
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hinv : Continuous (fun p : H × G ↦ f p.1⁻¹ p.2) :=
    hf.comp (continuous_inv.prodMap continuous_id)
  exact hinv.congr fun ⟨h, x⟩ ↦ by simp [Function.uncurry, map_inv]

/-- **Universal property of `BirkhoffAut G`**: when $G$ is locally compact and $H$ has continuous
inversion, a group homomorphism `f : H →* BirkhoffAut G` is continuous if and only if the
evaluation action `(h, g) ↦ f h g` on `H × G` is jointly continuous. -/
theorem continuous_iff_continuous_eval {H : Type*} [Group H] [TopologicalSpace H] [ContinuousInv H]
    [LocallyCompactSpace G] {f : H →* BirkhoffAut G} :
    Continuous f ↔ Continuous (fun p : H × G ↦ f p.1 p.2) :=
  ⟨fun hf ↦ BirkhoffAut.continuous_eval.comp (hf.prodMap continuous_id),
    continuous_of_continuous_eval⟩

end Mul

section Monoid

variable {G : Type*} [Monoid G] [TopologicalSpace G]

/-- `BirkhoffAut G` acts on $G$ by multiplicative-distributive evaluation. -/
instance instMulDistribMulAction : MulDistribMulAction (BirkhoffAut G) G where
  smul φ x := φ x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_mul φ := map_mul φ
  smul_one φ := map_one φ

@[simp, grind =]
theorem smul_def (φ : BirkhoffAut G) (x : G) : φ • x = φ x := (rfl)

/-- The evaluation action of `BirkhoffAut G` on $G$ is faithful. -/
instance instFaithfulSMul : FaithfulSMul (BirkhoffAut G) G where
  eq_of_smul_eq_smul h := ext h

/-- Individual Birkhoff automorphisms act continuously on $G$. -/
instance instContinuousConstSMul : ContinuousConstSMul (BirkhoffAut G) G where
  continuous_const_smul φ := φ.toContinuousMulEquiv.continuous

/-- Joint scalar-action continuity of `BirkhoffAut G` on $G$ when $G$ is locally compact. -/
instance instContinuousSMul [LocallyCompactSpace G] : ContinuousSMul (BirkhoffAut G) G where
  continuous_smul := BirkhoffAut.continuous_eval

end Monoid

/-! ### 4. Birkhoff Basic Open Sets and Neighborhood Basis of $1$ -/

section BirkhoffBasis

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Birkhoff's basic neighborhood set
$\mathcal{B}(L, U) = \{\varphi \in \mathrm{Aut}(G) : \forall x \in L,\,
\varphi(x) \in U x \text{ and } \varphi^{-1}(x) \in U x\}$. -/
def birkhoffBasicSet (L U : Set G) : Set (BirkhoffAut G) :=
  {φ | ∀ x ∈ L, φ x ∈ U * {x} ∧ φ⁻¹ x ∈ U * {x}}

/-- Definitional unfolding of `BirkhoffAut.birkhoffBasicSet`. -/
lemma birkhoffBasicSet_def (L U : Set G) :
    birkhoffBasicSet L U = {φ | ∀ x ∈ L, φ x ∈ U * {x} ∧ φ⁻¹ x ∈ U * {x}} := (rfl)

@[simp, grind =]
theorem mem_birkhoffBasicSet_iff {L U : Set G} {φ : BirkhoffAut G} :
    φ ∈ birkhoffBasicSet L U ↔ ∀ x ∈ L, φ x ∈ U * {x} ∧ φ⁻¹ x ∈ U * {x} :=
  Iff.rfl

/-- Right-quotient reformulation of membership in `birkhoffBasicSet L U`. -/
theorem mem_birkhoffBasicSet_iff_mul_inv {L U : Set G} {φ : BirkhoffAut G} :
    φ ∈ birkhoffBasicSet L U ↔ ∀ x ∈ L, φ x * x⁻¹ ∈ U ∧ φ⁻¹ x * x⁻¹ ∈ U := by
  have hmul (y x : G) : y ∈ U * {x} ↔ y * x⁻¹ ∈ U := by
    constructor
    · rintro ⟨u, hu, z, rfl : z = x, rfl⟩
      simpa using hu
    · intro hy
      exact ⟨y * x⁻¹, hy, x, rfl, inv_mul_cancel_right y x⟩
  simp_rw [mem_birkhoffBasicSet_iff, hmul]

/-- The identity automorphism belongs to `birkhoffBasicSet L U` whenever $1 \in U$. -/
theorem one_mem_birkhoffBasicSet {L U : Set G} (h1 : (1 : G) ∈ U) :
    (1 : BirkhoffAut G) ∈ birkhoffBasicSet L U := by
  rw [mem_birkhoffBasicSet_iff_mul_inv]
  intro x _
  simpa using h1

@[grind =]
theorem inv_mem_birkhoffBasicSet_iff {L U : Set G} {φ : BirkhoffAut G} :
    φ⁻¹ ∈ birkhoffBasicSet L U ↔ φ ∈ birkhoffBasicSet L U := by
  simp only [mem_birkhoffBasicSet_iff, inv_inv, and_comm]

/-- `birkhoffBasicSet L U` is antitone in $L$ and monotone in $U$. -/
theorem birkhoffBasicSet_mono {L₁ L₂ U₁ U₂ : Set G} (hL : L₂ ⊆ L₁) (hU : U₁ ⊆ U₂) :
    birkhoffBasicSet L₁ U₁ ⊆ birkhoffBasicSet L₂ U₂ := by
  have hmul : ∀ x : G, U₁ * {x} ⊆ U₂ * {x} := fun x ↦ Set.mul_subset_mul_right hU
  exact fun φ hφ x hx ↦ ⟨hmul x (hφ x (hL hx)).1, hmul x (hφ x (hL hx)).2⟩

/-- Binary union law in the compact-set argument of `birkhoffBasicSet`. -/
theorem birkhoffBasicSet_union_left (L₁ L₂ U : Set G) :
    birkhoffBasicSet (L₁ ∪ L₂) U = birkhoffBasicSet L₁ U ∩ birkhoffBasicSet L₂ U := by
  ext φ
  simp only [mem_birkhoffBasicSet_iff, Set.mem_union, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩,
    fun ⟨h₁, h₂⟩ x hx ↦ hx.elim (h₁ x) (h₂ x)⟩

/-- Binary intersection law in the neighborhood argument of `birkhoffBasicSet`. -/
theorem birkhoffBasicSet_inter_right (L U₁ U₂ : Set G) :
    birkhoffBasicSet L (U₁ ∩ U₂) = birkhoffBasicSet L U₁ ∩ birkhoffBasicSet L U₂ := by
  ext φ
  simp only [mem_birkhoffBasicSet_iff_mul_inv, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun x hx ↦ ⟨(h x hx).1.1, (h x hx).2.1⟩,
      fun x hx ↦ ⟨(h x hx).1.2, (h x hx).2.2⟩⟩,
    fun ⟨h₁, h₂⟩ x hx ↦ ⟨⟨(h₁ x hx).1, (h₂ x hx).1⟩, ⟨(h₁ x hx).2, (h₂ x hx).2⟩⟩⟩

section TopologicalGroup

variable [IsTopologicalGroup G]

/-- In `C(G, G)` with the compact-open topology, `{f | ∀ x ∈ L, f x * x⁻¹ ∈ U}` is open for
compact $L$ and open $U$, because $f \mapsto (x \mapsto f(x) x^{-1})$ is continuous on `C(G, G)`
over the regular space $G$. -/
private theorem isOpen_setOf_mul_inv_mem {L U : Set G} (hL : IsCompact L) (hU : IsOpen U) :
    IsOpen {f : C(G, G) | ∀ x ∈ L, f x * x⁻¹ ∈ U} := by
  let μ : C(G × G, G) :=
    ⟨fun p ↦ p.1 * p.2⁻¹, continuous_mul.comp (continuous_id.prodMap continuous_inv)⟩
  let Φ : C(G, G) → C(G, G) := fun f ↦ μ.comp (f.prodMk (ContinuousMap.id G))
  have hΦ : Continuous Φ :=
    (ContinuousMap.continuous_postcomp μ).comp
      (ContinuousMap.continuous_prodMk.comp (continuous_id.prodMk continuous_const))
  have heq : {f : C(G, G) | ∀ x ∈ L, f x * x⁻¹ ∈ U} = Φ ⁻¹' {h : C(G, G) | Set.MapsTo h L U} := by
    ext f
    simp [Φ, μ, Set.MapsTo]
  rw [heq]
  exact (ContinuousMap.isOpen_setOfPred_mapsTo hL hU).preimage hΦ

/-- Every Birkhoff basic set $\mathcal{B}(L, U)$ with $L$ compact and $U$ open is open in
`BirkhoffAut G`. -/
theorem isOpen_birkhoffBasicSet {L U : Set G} (hL : IsCompact L) (hU : IsOpen U) :
    IsOpen (birkhoffBasicSet L U) := by
  have heq : birkhoffBasicSet L U =
      (fun φ : BirkhoffAut G ↦ (φ : C(G, G))) ⁻¹' {f : C(G, G) | ∀ x ∈ L, f x * x⁻¹ ∈ U} ∩
      (fun φ : BirkhoffAut G ↦ ((φ⁻¹ : BirkhoffAut G) : C(G, G))) ⁻¹'
        {f : C(G, G) | ∀ x ∈ L, f x * x⁻¹ ∈ U} := by
    ext φ
    rw [Set.mem_inter_iff, Set.mem_preimage, Set.mem_preimage, mem_birkhoffBasicSet_iff_mul_inv]
    simp only [Set.mem_ofPred_eq, ContinuousMap.coe_ofClass, forall_and]
  rw [heq]
  exact ((isOpen_setOf_mul_inv_mem hL hU).preimage continuous_toContinuousMap).inter
    ((isOpen_setOf_mul_inv_mem hL hU).preimage continuous_inv_toContinuousMap)

/-- Every compact-open neighborhood of `ContinuousMap.id G` in `C(G, G)` contains a right-translate
tube `{f | ∀ x ∈ L, f x ∈ U * {x}}` with $L$ compact and $U$ an open neighborhood of $1$. -/
private theorem exists_compact_open_mul_subset_of_mem_nhds_id {M : Set C(G, G)}
    (hM : M ∈ 𝓝 (ContinuousMap.id G)) :
    ∃ L U : Set G, IsCompact L ∧ IsOpen U ∧ (1 : G) ∈ U ∧
      {f : C(G, G) | ∀ x ∈ L, f x ∈ U * {x}} ⊆ M := by
  classical
  obtain ⟨S, hSf, hS, hSsub⟩ := ContinuousMap.mem_nhds_iff.mp hM
  have htube : ∀ p : S, ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧
      ∀ u ∈ U, ∀ x ∈ p.1.1, u * x ∈ p.1.2 := by
    rintro ⟨⟨K, V⟩, hpS⟩
    obtain ⟨hK, hV, hKV⟩ := hS K V hpS
    have hprod : ({(1 : G)} : Set G) ×ˢ K ⊆ (fun q : G × G ↦ q.1 * q.2) ⁻¹' V := by
      rintro ⟨u, x⟩ ⟨rfl : u = 1, hxK⟩
      simpa using hKV hxK
    obtain ⟨U, W, hU, _, h1U, hKW, hUW⟩ :=
      generalized_tube_lemma isCompact_singleton hK (hV.preimage continuous_mul) hprod
    refine ⟨U, hU, h1U rfl, fun u hu x hx ↦ ?_⟩
    exact Set.mem_preimage.mp (hUW (Set.mk_mem_prod hu (hKW hx)))
  choose U hUopen h1U hUV using htube
  have : Finite S := hSf.to_subtype
  refine ⟨⋃ p : S, p.1.1, ⋂ p : S, U p,
    isCompact_iUnion fun p ↦ (hS p.1.1 p.1.2 p.2).1,
    isOpen_iInter_of_finite fun p ↦ hUopen p,
    Set.mem_iInter.mpr h1U, fun f hf ↦ hSsub fun K V hKV ↦ ?_⟩
  intro x hxK
  let p : S := ⟨(K, V), hKV⟩
  have hfx : f x ∈ (⋂ q : S, U q) * {x} := hf x (Set.mem_iUnion.mpr ⟨p, hxK⟩)
  obtain ⟨u, hu, z, hz, hfz⟩ := Set.mem_mul.mp hfx
  rw [Set.mem_singleton_iff] at hz
  rw [← hfz, hz]
  exact hUV p u (Set.mem_iInter.mp hu p) x hxK

/-- The sets $\mathcal{B}(L, U)$ with $L \subseteq G$ compact and $U \subseteq G$ open containing
$1$ form a neighborhood basis of $1 \in \mathrm{Aut}_{\mathrm{Birk}}(G)$ for every topological
group $G$. -/
theorem hasBasis_nhds_one :
    (𝓝 (1 : BirkhoffAut G)).HasBasis
      (fun p : Set G × Set G ↦ IsCompact p.1 ∧ IsOpen p.2 ∧ (1 : G) ∈ p.2)
      (fun p ↦ birkhoffBasicSet p.1 p.2) := by
  refine ⟨fun S ↦ ⟨fun hS ↦ ?_, ?_⟩⟩
  · rw [isInducing_toContinuousMapPair.nhds_eq_comap, toContinuousMapPair_one,
      nhds_prod_eq, Filter.mem_comap] at hS
    obtain ⟨T, hT, hTS⟩ := hS
    obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp hT
    obtain ⟨L₁, U₁, hL₁, hU₁, h1₁, hsub₁⟩ := exists_compact_open_mul_subset_of_mem_nhds_id hA
    obtain ⟨L₂, U₂, hL₂, hU₂, h1₂, hsub₂⟩ := exists_compact_open_mul_subset_of_mem_nhds_id hB
    refine ⟨(L₁ ∪ L₂, U₁ ∩ U₂), ⟨hL₁.union hL₂, hU₁.inter hU₂, ⟨h1₁, h1₂⟩⟩, fun φ hφ ↦ hTS ?_⟩
    refine hAB ⟨hsub₁ fun x hx ↦ ?_, hsub₂ fun x hx ↦ ?_⟩
    · exact Set.mul_subset_mul_right Set.inter_subset_left (hφ x (Or.inl hx)).1
    · exact Set.mul_subset_mul_right Set.inter_subset_right (hφ x (Or.inr hx)).2
  · rintro ⟨⟨L, U⟩, ⟨hL, hU, h1⟩, hsub⟩
    exact Filter.mem_of_superset ((isOpen_birkhoffBasicSet hL hU).mem_nhds
      (one_mem_birkhoffBasicSet h1)) hsub

end TopologicalGroup

end BirkhoffBasis

/-! ### 5. Conjugation, Subgroup Restriction, and Quotient Descent for `BirkhoffAut` -/

section Functorial

variable {G : Type*} [Group G] [TopologicalSpace G]

section Conjugation

variable [IsTopologicalGroup G]

/-- Inner automorphisms of $G$ as a group homomorphism `G →* BirkhoffAut G`. -/
def conj : G →* BirkhoffAut G :=
  toContinuousAut.symm.toMonoidHom.comp TauCeti.ContinuousAut.conj

@[simp, grind =]
theorem conj_apply (g x : G) : conj g x = g * x * g⁻¹ :=
  TauCeti.ContinuousAut.conj_apply g x

@[simp, grind =]
theorem conj_inv_apply (g x : G) : (conj g)⁻¹ x = g⁻¹ * x * g :=
  TauCeti.ContinuousAut.conj_inv_apply g x

theorem ker_conj : (conj (G := G)).ker = Subgroup.center G := by
  ext g
  simp [conj, ← TauCeti.ContinuousAut.ker_conj]

/-- Continuity of `BirkhoffAut.conj : G →* BirkhoffAut G` on any topological group $G$. -/
@[fun_prop]
theorem continuous_conj : Continuous (conj (G := G)) :=
  continuous_of_continuous_eval <|
    ((continuous_fst.mul continuous_snd).mul continuous_fst.inv).congr fun ⟨g, x⟩ ↦
      (conj_apply g x).symm

/-- Inner automorphisms of $G$ as a continuous homomorphism `G →ₜ* BirkhoffAut G`. -/
def conjHom : G →ₜ* BirkhoffAut G :=
  ⟨conj, continuous_conj⟩

@[simp, grind =]
theorem coe_conjHom : ⇑(conjHom (G := G)) = conj := (rfl)

@[grind =]
theorem conjHom_apply (g x : G) : conjHom g x = g * x * g⁻¹ :=
  conj_apply g x

theorem ker_conjHom : (conjHom (G := G)).toMonoidHom.ker = Subgroup.center G :=
  ker_conj

/-- Conjugation action of $G$ on a normal subgroup $N \trianglelefteq G$ as a group homomorphism
`G →* BirkhoffAut N`. -/
def conjNormal (N : Subgroup G) [N.Normal] : G →* BirkhoffAut N :=
  toContinuousAut.symm.toMonoidHom.comp TauCeti.ContinuousAut.conjNormal

@[simp, grind =]
theorem conjNormal_apply (N : Subgroup G) [N.Normal] (g : G) (n : N) :
    (conjNormal N g n : G) = g * n * g⁻¹ :=
  TauCeti.ContinuousAut.conjNormal_apply g n

@[simp, grind =]
theorem conjNormal_inv_apply (N : Subgroup G) [N.Normal] (g : G) (n : N) :
    ((conjNormal N g)⁻¹ n : G) = g⁻¹ * n * g :=
  TauCeti.ContinuousAut.conjNormal_inv_apply g n

@[simp, grind =]
theorem conjNormal_coe (N : Subgroup G) [N.Normal] (n : N) :
    conjNormal N (n : G) = conj n := by
  simp [conjNormal, conj]

theorem ker_conjNormal (N : Subgroup G) [N.Normal] :
    (conjNormal N).ker = Subgroup.centralizer (N : Set G) := by
  ext g
  simp [conjNormal, ← TauCeti.ContinuousAut.ker_conjNormal (N := N)]

/-- Conjugation `G →* BirkhoffAut N` on any normal subgroup $N \trianglelefteq G$ of a topological
group $G$ is continuous, without requiring $N$ to be closed or locally compact. -/
@[fun_prop]
theorem continuous_conjNormal (N : Subgroup G) [N.Normal] :
    Continuous (conjNormal N) :=
  continuous_of_continuous_eval <|
    continuous_induced_rng.mpr <|
      (((continuous_fst.mul (continuous_subtype_val.comp continuous_snd)).mul
        continuous_fst.inv)).congr fun ⟨g, n⟩ ↦ (conjNormal_apply N g n).symm

/-- Conjugation of $G$ on a normal subgroup $N \trianglelefteq G$ packaged as a continuous
homomorphism `G →ₜ* BirkhoffAut N`. -/
def conjNormalHom (N : Subgroup G) [N.Normal] : G →ₜ* BirkhoffAut N :=
  ⟨conjNormal N, continuous_conjNormal N⟩

@[simp, grind =]
theorem coe_conjNormalHom (N : Subgroup G) [N.Normal] :
    ⇑(conjNormalHom N) = conjNormal N := (rfl)

@[grind =]
theorem conjNormalHom_apply (N : Subgroup G) [N.Normal] (g : G) (n : N) :
    (conjNormalHom N g n : G) = g * n * g⁻¹ :=
  conjNormal_apply N g n

theorem ker_conjNormalHom (N : Subgroup G) [N.Normal] :
    (conjNormalHom N).toMonoidHom.ker = Subgroup.centralizer (N : Set G) :=
  ker_conjNormal N

end Conjugation

section SubgroupAndQuotient

/-- If a group homomorphism `f : H →* BirkhoffAut G` maps a subgroup $N \le G$ into itself, then
every `f h` maps $N$ onto $N$. -/
theorem map_subgroup_eq_of_forall_mem {H : Type*} [Group H] (f : H →* BirkhoffAut G)
    {N : Subgroup G} (hN : ∀ h : H, ∀ n ∈ N, f h n ∈ N) (h : H) :
    N.map (f h).toContinuousMulEquiv.toMulEquiv.toMonoidHom = N := by
  refine le_antisymm ?_ fun n hn ↦ ?_
  · rintro _ ⟨n, hn, rfl⟩
    exact hN h n hn
  · refine ⟨f h⁻¹ n, hN h⁻¹ n hn, ?_⟩
    change (f h * f h⁻¹) n = n
    rw [← map_mul, mul_inv_cancel, map_one, one_apply]

private theorem inv_apply_mem_of_map_eq (φ : BirkhoffAut G) {N : Subgroup G}
    (hN : N.map φ.toContinuousMulEquiv.toMulEquiv.toMonoidHom = N) {n : G} (hn : n ∈ N) :
    φ⁻¹ n ∈ N := by
  obtain ⟨m, hm, rfl⟩ := hN.ge hn
  change φ⁻¹ (φ m) ∈ N
  rwa [φ.inv_apply_self]

/-- Restriction of a single `φ : BirkhoffAut G` stabilizing a subgroup $N \le G$ to
`BirkhoffAut N`. -/
def subgroupCongr (φ : BirkhoffAut G) (N : Subgroup G)
    (hN : N.map φ.toContinuousMulEquiv.toMulEquiv.toMonoidHom = N) : BirkhoffAut N where
  toContinuousMulEquiv :=
    { toFun := fun n ↦ ⟨φ n.1, hN.le (Subgroup.mem_map_of_mem _ n.2)⟩
      invFun := fun n ↦ ⟨φ⁻¹ n.1, inv_apply_mem_of_map_eq φ hN n.2⟩
      left_inv := fun n ↦ Subtype.ext (φ.inv_apply_self n.1)
      right_inv := fun n ↦ Subtype.ext (φ.apply_inv_self n.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul φ x.1 y.1)
      continuous_toFun :=
        (φ.toContinuousMulEquiv.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (φ.toContinuousMulEquiv.symm.continuous.comp continuous_subtype_val).subtype_mk _ }

@[simp, grind =]
theorem subgroupCongr_apply (φ : BirkhoffAut G) (N : Subgroup G)
    (hN : N.map φ.toContinuousMulEquiv.toMulEquiv.toMonoidHom = N) (n : N) :
    (φ.subgroupCongr N hN n : G) = φ n := (rfl)

/-- Restriction of a group homomorphism `f : H →* BirkhoffAut G` preserving a subgroup $N \le G$ to
`H →* BirkhoffAut N`. -/
def subgroupHom {H : Type*} [Group H] (f : H →* BirkhoffAut G) (N : Subgroup G)
    (hN : ∀ h : H, ∀ n ∈ N, f h n ∈ N) : H →* BirkhoffAut N where
  toFun h := (f h).subgroupCongr N (map_subgroup_eq_of_forall_mem f hN h)
  map_one' := ext fun n ↦ Subtype.ext (by simp)
  map_mul' h₁ h₂ := ext fun n ↦ Subtype.ext (by simp)

@[simp, grind =]
theorem subgroupHom_apply {H : Type*} [Group H] (f : H →* BirkhoffAut G) (N : Subgroup G)
    (hN : ∀ h : H, ∀ n ∈ N, f h n ∈ N) (h : H) (n : N) :
    (subgroupHom f N hN h n : G) = f h n := (rfl)

/-- When $G$ is locally compact, restricting a continuous homomorphism `f : H →* BirkhoffAut G` to
an invariant subgroup $N \le G$ gives a continuous homomorphism `H →* BirkhoffAut N`. -/
theorem continuous_subgroupHom {H : Type*} [Group H] [TopologicalSpace H] [ContinuousInv H]
    [LocallyCompactSpace G] {f : H →* BirkhoffAut G} (hf : Continuous f) (N : Subgroup G)
    (hN : ∀ h : H, ∀ n ∈ N, f h n ∈ N) :
    Continuous (subgroupHom f N hN) :=
  continuous_of_continuous_eval <|
    continuous_induced_rng.mpr
      (BirkhoffAut.continuous_eval.comp (hf.prodMap continuous_subtype_val))

/-- Continuous restriction homomorphism `H →ₜ* BirkhoffAut N` for an invariant subgroup $N \le G$
of a locally compact group $G$. -/
def subgroupContinuousHom {H : Type*} [Group H] [TopologicalSpace H] [ContinuousInv H]
    [LocallyCompactSpace G] (f : H →ₜ* BirkhoffAut G) (N : Subgroup G)
    (hN : ∀ h : H, ∀ n ∈ N, f h n ∈ N) : H →ₜ* BirkhoffAut N :=
  ⟨subgroupHom f.toMonoidHom N hN, continuous_subgroupHom f.continuous N hN⟩

@[simp, grind =]
theorem subgroupContinuousHom_apply {H : Type*} [Group H] [TopologicalSpace H] [ContinuousInv H]
    [LocallyCompactSpace G] (f : H →ₜ* BirkhoffAut G) (N : Subgroup G)
    (hN : ∀ h : H, ∀ n ∈ N, f h n ∈ N) (h : H) (n : N) :
    (subgroupContinuousHom f N hN h n : G) = f h n := (rfl)

/-- Descent of a single `φ : BirkhoffAut G` stabilizing a normal subgroup $N \trianglelefteq G$ to
`BirkhoffAut (G ⧸ N)`. -/
noncomputable def quotientCongr (φ : BirkhoffAut G) (N : Subgroup G) [N.Normal]
    (hN : N.map φ.toContinuousMulEquiv.toMulEquiv.toMonoidHom = N) : BirkhoffAut (G ⧸ N) :=
  ⟨φ.toContinuousMulEquiv.quotientCongr N N hN⟩

@[simp, grind =]
theorem quotientCongr_mk (φ : BirkhoffAut G) (N : Subgroup G) [N.Normal]
    (hN : N.map φ.toContinuousMulEquiv.toMulEquiv.toMonoidHom = N) (x : G) :
    φ.quotientCongr N hN (x : G ⧸ N) = (φ x : G ⧸ N) :=
  ContinuousMulEquiv.quotientCongr_mk φ.toContinuousMulEquiv N N hN x

/-- Descent of a group homomorphism `f : H →* BirkhoffAut G` stabilizing a normal subgroup
$N \trianglelefteq G$ to `H →* BirkhoffAut (G ⧸ N)`. -/
noncomputable def quotientHom {H : Type*} [Group H] (f : H →* BirkhoffAut G) (N : Subgroup G)
    [N.Normal] (hN : ∀ h : H, ∀ n ∈ N, f h n ∈ N) : H →* BirkhoffAut (G ⧸ N) where
  toFun h := (f h).quotientCongr N (map_subgroup_eq_of_forall_mem f hN h)
  map_one' := ext fun q ↦ by
    induction q using QuotientGroup.induction_on with
    | H x => simp
  map_mul' h₁ h₂ := ext fun q ↦ by
    induction q using QuotientGroup.induction_on with
    | H x => simp

@[simp, grind =]
theorem quotientHom_apply_mk {H : Type*} [Group H] (f : H →* BirkhoffAut G) (N : Subgroup G)
    [N.Normal] (hN : ∀ h : H, ∀ n ∈ N, f h n ∈ N) (h : H) (x : G) :
    quotientHom f N hN h (x : G ⧸ N) = (f h x : G ⧸ N) :=
  quotientCongr_mk (f h) N (map_subgroup_eq_of_forall_mem f hN h) x

/-- **Quotient descent continuity for `BirkhoffAut`**: when $G$ is a locally compact topological
group and `f : H →* BirkhoffAut G` is continuous and leaves $N \trianglelefteq G$ invariant, the
induced homomorphism `quotientHom f N hN : H →* BirkhoffAut (G ⧸ N)` is continuous (because
$\mathrm{id} \times \pi : H \times G \to H \times (G / N)$ is an open quotient map). -/
theorem continuous_quotientHom [IsTopologicalGroup G] [LocallyCompactSpace G] {H : Type*}
    [Group H] [TopologicalSpace H] [ContinuousInv H] {f : H →* BirkhoffAut G} (hf : Continuous f)
    (N : Subgroup G) [N.Normal] (hN : ∀ h : H, ∀ n ∈ N, f h n ∈ N) :
    Continuous (quotientHom f N hN) := by
  refine continuous_of_continuous_eval ?_
  have hquot : Topology.IsQuotientMap
      (Prod.map (id : H → H) (QuotientGroup.mk : G → G ⧸ N)) :=
    (isOpenQuotientMap_prodMap_iff.mpr
      ⟨IsOpenQuotientMap.id, QuotientGroup.isOpenQuotientMap_mk (N := N)⟩).isQuotientMap
  rw [hquot.continuous_iff]
  have hact : Continuous (fun p : H × G ↦ (f p.1 p.2 : G ⧸ N)) :=
    QuotientGroup.continuous_mk.comp (BirkhoffAut.continuous_eval.comp (hf.prodMap continuous_id))
  exact hact.congr fun ⟨h, x⟩ ↦ (quotientHom_apply_mk f N hN h x).symm

/-- Continuous quotient descent homomorphism `H →ₜ* BirkhoffAut (G ⧸ N)` for an invariant normal
subgroup $N \trianglelefteq G$ of a locally compact topological group $G$. -/
noncomputable def quotientContinuousHom [IsTopologicalGroup G] [LocallyCompactSpace G] {H : Type*}
    [Group H] [TopologicalSpace H] [ContinuousInv H] (f : H →ₜ* BirkhoffAut G) (N : Subgroup G)
    [N.Normal] (hN : ∀ h : H, ∀ n ∈ N, f h n ∈ N) : H →ₜ* BirkhoffAut (G ⧸ N) :=
  ⟨quotientHom f.toMonoidHom N hN, continuous_quotientHom f.continuous N hN⟩

@[simp, grind =]
theorem quotientContinuousHom_apply_mk [IsTopologicalGroup G] [LocallyCompactSpace G] {H : Type*}
    [Group H] [TopologicalSpace H] [ContinuousInv H] (f : H →ₜ* BirkhoffAut G) (N : Subgroup G)
    [N.Normal] (hN : ∀ h : H, ∀ n ∈ N, f h n ∈ N) (h : H) (x : G) :
    quotientContinuousHom f N hN h (x : G ⧸ N) = (f h x : G ⧸ N) :=
  quotientHom_apply_mk f.toMonoidHom N hN h x

/-- Canonical restriction homomorphism `BirkhoffAut G →* BirkhoffAut N` for a topologically
characteristic subgroup $N \le G$. -/
def characteristicSubgroupHom {N : Subgroup G} (hN : TauCeti.IsTopCharacteristic G N) :
    BirkhoffAut G →* BirkhoffAut N :=
  subgroupHom (MonoidHom.id (BirkhoffAut G)) N fun φ n hn ↦
    TauCeti.isTopCharacteristic_iff_map_le.mp hN φ.toContinuousMulEquiv ⟨n, hn, rfl⟩

@[simp, grind =]
theorem characteristicSubgroupHom_apply {N : Subgroup G} (hN : TauCeti.IsTopCharacteristic G N)
    (φ : BirkhoffAut G) (n : N) :
    (characteristicSubgroupHom hN φ n : G) = φ n := (rfl)

theorem continuous_characteristicSubgroupHom [LocallyCompactSpace G] {N : Subgroup G}
    (hN : TauCeti.IsTopCharacteristic G N) :
    Continuous (characteristicSubgroupHom hN) :=
  continuous_subgroupHom continuous_id N _

/-- Canonical quotient homomorphism `BirkhoffAut G →* BirkhoffAut (G ⧸ N)` for a topologically
characteristic normal subgroup $N \trianglelefteq G$. -/
noncomputable def characteristicQuotientHom {N : Subgroup G} [N.Normal]
    (hN : TauCeti.IsTopCharacteristic G N) : BirkhoffAut G →* BirkhoffAut (G ⧸ N) :=
  quotientHom (MonoidHom.id (BirkhoffAut G)) N fun φ n hn ↦
    TauCeti.isTopCharacteristic_iff_map_le.mp hN φ.toContinuousMulEquiv ⟨n, hn, rfl⟩

@[simp, grind =]
theorem characteristicQuotientHom_apply_mk {N : Subgroup G} [N.Normal]
    (hN : TauCeti.IsTopCharacteristic G N) (φ : BirkhoffAut G) (x : G) :
    characteristicQuotientHom hN φ (x : G ⧸ N) = (φ x : G ⧸ N) :=
  quotientHom_apply_mk (MonoidHom.id _) N _ φ x

theorem continuous_characteristicQuotientHom [IsTopologicalGroup G] [LocallyCompactSpace G]
    {N : Subgroup G} [N.Normal] (hN : TauCeti.IsTopCharacteristic G N) :
    Continuous (characteristicQuotientHom hN) :=
  continuous_quotientHom continuous_id N _

end SubgroupAndQuotient

end Functorial

end BirkhoffAut

end TopologicalGroup

namespace Subgroup

/-- Descent of a subgroup `K : Subgroup (TopologicalGroup.BirkhoffAut G)` stabilizing a normal
subgroup $N \trianglelefteq G$ to a group homomorphism `K →* TopologicalGroup.BirkhoffAut (G ⧸ N)`.
-/
noncomputable def mapBirkhoffAutQuotient {G : Type*} [Group G] [TopologicalSpace G]
    (K : Subgroup (TopologicalGroup.BirkhoffAut G)) (N : Subgroup G) [N.Normal]
    (hKN : ∀ k ∈ K, ∀ n ∈ N, k n ∈ N) : K →* TopologicalGroup.BirkhoffAut (G ⧸ N) :=
  TopologicalGroup.BirkhoffAut.quotientHom K.subtype N fun k n hn ↦ hKN k.1 k.2 n hn

@[simp, grind =]
theorem mapBirkhoffAutQuotient_apply_mk {G : Type*} [Group G] [TopologicalSpace G]
    (K : Subgroup (TopologicalGroup.BirkhoffAut G)) (N : Subgroup G) [N.Normal]
    (hKN : ∀ k ∈ K, ∀ n ∈ N, k n ∈ N) (k : K) (x : G) :
    mapBirkhoffAutQuotient K N hKN k (x : G ⧸ N) = (k.1 x : G ⧸ N) :=
  TopologicalGroup.BirkhoffAut.quotientHom_apply_mk K.subtype N _ k x

/-- Continuity of `Subgroup.mapBirkhoffAutQuotient` when $G$ is a locally compact topological
group. -/
theorem continuous_mapBirkhoffAutQuotient {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    (K : Subgroup (TopologicalGroup.BirkhoffAut G)) (N : Subgroup G) [N.Normal]
    (hKN : ∀ k ∈ K, ∀ n ∈ N, k n ∈ N) :
    Continuous (mapBirkhoffAutQuotient K N hKN) :=
  TopologicalGroup.BirkhoffAut.continuous_quotientHom continuous_subtype_val N _

/-- Continuous quotient descent homomorphism `K →ₜ* TopologicalGroup.BirkhoffAut (G ⧸ N)` for a
subgroup `K` of `BirkhoffAut G` leaving $N \trianglelefteq G$ invariant. -/
noncomputable def mapBirkhoffAutQuotientHom {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (K : Subgroup (TopologicalGroup.BirkhoffAut G))
    (N : Subgroup G) [N.Normal] (hKN : ∀ k ∈ K, ∀ n ∈ N, k n ∈ N) :
    K →ₜ* TopologicalGroup.BirkhoffAut (G ⧸ N) :=
  ⟨mapBirkhoffAutQuotient K N hKN, continuous_mapBirkhoffAutQuotient K N hKN⟩

@[simp, grind =]
theorem mapBirkhoffAutQuotientHom_apply_mk {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    (K : Subgroup (TopologicalGroup.BirkhoffAut G)) (N : Subgroup G) [N.Normal]
    (hKN : ∀ k ∈ K, ∀ n ∈ N, k n ∈ N) (k : K) (x : G) :
    mapBirkhoffAutQuotientHom K N hKN k (x : G ⧸ N) = (k.1 x : G ⧸ N) :=
  mapBirkhoffAutQuotient_apply_mk K N hKN k x

end Subgroup
