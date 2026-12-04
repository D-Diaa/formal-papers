/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.LocallyCompactGroupLie.AlmostAbelian
public import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe
public import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.LieQuotient
public import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Compactness.SigmaCompact
public import TauCeti.Algebra.Module.ZLattice.Cylinder
public import TauCeti.Algebra.Module.ZLattice.DenseSubgroup
public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Basic
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv

/-!
# Structural Pairs of Hausdorff Locally Compact Abelian Groups

This module develops the theory of **structural pairs** `(k', Γ')` of a Hausdorff locally compact
abelian group `G`, together with the structure theorem and closed-quotient permanence for
compactly generated abelian finite-dimensional smooth real Lie groups.

## Main definitions

* `SchwartzBruhat.LieStructuralPair G`: a pair `(k', Γ')` of subgroups of a commutative topological
  group `G` with `k'` compact, `Γ'` open and compactly generated, `k' ≤ Γ'`, and `Γ' / k'` a
  finite-dimensional smooth real Lie group.
* `SchwartzBruhat.LieStructuralPair.instPartialOrder`: the directed partial order on structural
  pairs given by `(k₁, Γ₁) ≤ (k₂, Γ₂) ↔ Γ₁ ≤ Γ₂ ∧ k₂ ≤ k₁`.
* `SchwartzBruhat.LieStructuralPair.mapQuotient`: pushforward of a structural pair `(k', Γ')` on `G`
  along the quotient `G → G ⧸ k` by a closed subgroup `k ≤ G`, yielding `(k'k / k, kΓ' / k)`.
* `SchwartzBruhat.LieStructuralPair.quotientMapQuotientEquiv`: the canonical topological group
  isomorphism identifying `(kΓ' / k) / (k'k / k)` with the quotient of the elementary abelian Lie
  group `Γ' / k'` by the closed subgroup `((k ⊔ k') ⊓ Γ') / k'`.

## Main results

* `SchwartzBruhat.exists_continuousMulEquiv_elemAbelianModel`: every compactly generated
  commutative finite-dimensional smooth real Lie group is topologically isomorphic to
  `Multiplicative (EuclideanSpace ℝ (Fin n) × UnitAddTorus (Fin m) × (Fin r → ℤ) × F)` for some
  `n m r : ℕ` and finite discrete additive abelian group `F`.
* `SchwartzBruhat.isCompactlyGenerated_quotient` and
  `SchwartzBruhat.isFiniteDimRealLieGroup_quotient_of_isClosed`: quotients of compactly generated
  commutative finite-dimensional smooth real Lie groups by closed subgroups are again compactly
  generated finite-dimensional smooth real Lie groups.
* `SchwartzBruhat.exists_structuralPair_containing`: given any compact subset `C ⊆ G` and
  identity neighborhood `U ∈ 𝓝 (1 : G)`, there exists a structural pair `(k', Γ')` with
  `C ⊆ Γ'` and `k' ⊆ U`.
* `SchwartzBruhat.LieStructuralPair.exists_upper_bound` and
  `SchwartzBruhat.LieStructuralPair.instIsDirected`: the poset of structural pairs is directed.
* `SchwartzBruhat.LieStructuralPair.exists_le_mapQuotient`: pushed-forward structural pairs
  `(k'k / k, kΓ' / k)` are cofinal among all structural pairs of `G ⧸ k`.
* `SchwartzBruhat.LieStructuralPair.exists_cofinal_nat_chain`: when `G` is second-countable,
  `LieStructuralPair G` admits a monotone cofinal `ℕ`-indexed chain.
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff Manifold Pointwise

namespace SchwartzBruhat

/-! ### Auxiliary topological group equivalences -/

section AuxEquivs

/-- `QuotientGroup.quotientMulEquivOfEq` upgraded to a `ContinuousMulEquiv`. -/
noncomputable def continuousMulEquivOfQuotientEq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N₁ N₂ : Subgroup G} [N₁.Normal] [N₂.Normal] (h : N₁ = N₂) :
    (G ⧸ N₁) ≃ₜ* (G ⧸ N₂) where
  toMulEquiv := QuotientGroup.quotientMulEquivOfEq h
  continuous_toFun := by
    have hq : Topology.IsQuotientMap (QuotientGroup.mk : G → G ⧸ N₁) :=
      QuotientGroup.isOpenMap_coe.isQuotientMap QuotientGroup.continuous_mk
        QuotientGroup.mk_surjective
    rw [hq.continuous_iff]
    exact QuotientGroup.continuous_mk
  continuous_invFun := by
    have hq : Topology.IsQuotientMap (QuotientGroup.mk : G → G ⧸ N₂) :=
      QuotientGroup.isOpenMap_coe.isQuotientMap QuotientGroup.continuous_mk
        QuotientGroup.mk_surjective
    rw [hq.continuous_iff]
    exact QuotientGroup.continuous_mk

/-- `QuotientAddGroup.quotientAddEquivOfEq` upgraded to a `ContinuousAddEquiv`. -/
private noncomputable def continuousAddEquivOfQuotientEq {A : Type*} [AddGroup A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] {N₁ N₂ : AddSubgroup A} [N₁.Normal] [N₂.Normal]
    (h : N₁ = N₂) : (A ⧸ N₁) ≃ₜ+ (A ⧸ N₂) where
  toAddEquiv := QuotientAddGroup.quotientAddEquivOfEq h
  continuous_toFun := by
    have hq : Topology.IsQuotientMap (QuotientAddGroup.mk : A → A ⧸ N₁) :=
      QuotientAddGroup.isOpenMap_coe.isQuotientMap QuotientAddGroup.continuous_mk
        QuotientAddGroup.mk_surjective
    rw [hq.continuous_iff]
    exact QuotientAddGroup.continuous_mk
  continuous_invFun := by
    have hq : Topology.IsQuotientMap (QuotientAddGroup.mk : A → A ⧸ N₂) :=
      QuotientAddGroup.isOpenMap_coe.isQuotientMap QuotientAddGroup.continuous_mk
        QuotientAddGroup.mk_surjective
    rw [hq.continuous_iff]
    exact QuotientAddGroup.continuous_mk

/-- `Multiplicative` as a continuous multiplicative equivalence from `Additive` via
`ContinuousAddEquiv`. -/
private noncomputable def continuousMulEquivOfAdditive {G : Type*} {A : Type*}
    [Group G] [TopologicalSpace G] [AddGroup A] [TopologicalSpace A]
    (e : Additive G ≃ₜ+ A) : G ≃ₜ* Multiplicative A where
  toFun g := Multiplicative.ofAdd (e (Additive.ofMul g))
  invFun a := Additive.toMul (e.symm (Multiplicative.toAdd a))
  left_inv g := by simp
  right_inv a := by simp
  map_mul' x y := by simp [ofMul_mul, map_add, ofAdd_add]
  continuous_toFun := continuous_ofAdd.comp (e.continuous.comp continuous_ofMul)
  continuous_invFun := continuous_toMul.comp (e.symm.continuous.comp continuous_toAdd)

/-- Continuous multiplicative isomorphism `Multiplicative A × Multiplicative B ≃ₜ*
Multiplicative (A × B)`. -/
private def prodMultiplicativeContinuousMulEquiv (A B : Type*) [AddGroup A] [AddGroup B]
    [TopologicalSpace A] [TopologicalSpace B] :
    Multiplicative A × Multiplicative B ≃ₜ* Multiplicative (A × B) where
  toFun p := Multiplicative.ofAdd (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2)
  invFun p := (Multiplicative.ofAdd (Multiplicative.toAdd p).1,
    Multiplicative.ofAdd (Multiplicative.toAdd p).2)
  left_inv p := by rcases p with ⟨a, b⟩; rfl
  right_inv p := by rfl
  map_mul' x y := rfl
  continuous_toFun := continuous_ofAdd.comp
    ((continuous_toAdd.comp continuous_fst).prodMk (continuous_toAdd.comp continuous_snd))
  continuous_invFun :=
    (continuous_ofAdd.comp (continuous_fst.comp continuous_toAdd)).prodMk
      (continuous_ofAdd.comp (continuous_snd.comp continuous_toAdd))

/-- Continuous multiplicative isomorphism associating a product of additive groups inside
`Multiplicative`. -/
private def multiplicativeProdAssoc (A B C D : Type*) [AddGroup A] [AddGroup B] [AddGroup C]
    [AddGroup D] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [TopologicalSpace D] :
    Multiplicative ((A × B) × (C × D)) ≃ₜ* Multiplicative (A × B × C × D) where
  toFun x :=
    let y := Multiplicative.toAdd x
    Multiplicative.ofAdd (y.1.1, y.1.2, y.2.1, y.2.2)
  invFun x :=
    let y := Multiplicative.toAdd x
    Multiplicative.ofAdd ((y.1, y.2.1), (y.2.2.1, y.2.2.2))
  left_inv x := by rfl
  right_inv x := by rfl
  map_mul' x y := rfl
  continuous_toFun := by
    refine continuous_ofAdd.comp ?_
    exact (continuous_fst.comp (continuous_fst.comp continuous_toAdd)).prodMk
      ((continuous_snd.comp (continuous_fst.comp continuous_toAdd)).prodMk
        ((continuous_fst.comp (continuous_snd.comp continuous_toAdd)).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_toAdd))))
  continuous_invFun := by
    refine continuous_ofAdd.comp ?_
    exact ((continuous_fst.comp continuous_toAdd).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_toAdd))).prodMk
      ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_toAdd))).prodMk
        (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_toAdd))))

/-- Quotient by an open subgroup is discrete. -/
private lemma discreteTopology_quotient_of_isOpen {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K : Subgroup G) [K.Normal] (hK : IsOpen (K : Set G)) :
    DiscreteTopology (G ⧸ K) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hopen : IsOpen ((QuotientGroup.mk : G → G ⧸ K) '' (g • (K : Set G))) :=
    QuotientGroup.isOpenMap_coe _ ((Homeomorph.mulLeft g).isOpenMap _ hK)
  have heq : (QuotientGroup.mk : G → G ⧸ K) '' (g • (K : Set G)) = {QuotientGroup.mk g} := by
    ext x
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      simp [(QuotientGroup.eq_one_iff k).mpr hk]
    · rintro rfl
      exact ⟨g * 1, ⟨1, K.one_mem, rfl⟩, by simp⟩
  exact heq ▸ hopen

/-- The quotient of a finite-dimensional real normed space by a closed additive subgroup is
topologically isomorphic to a quotient of a finite-dimensional real normed space by a discrete
subgroup. -/
private lemma exists_quotient_discrete_of_isClosed_addSubgroup
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : AddSubgroup E) (hL : IsClosed (L : Set E)) :
    ∃ (W : Submodule ℝ E) (D : AddSubgroup W),
      DiscreteTopology D ∧ Nonempty ((E ⧸ L) ≃ₜ+ (W ⧸ D)) := by
  let V : Submodule ℝ E :=
    { carrier := {v | ∀ t : ℝ, t • v ∈ L}
      add_mem' := fun hv hw t ↦ by simpa [smul_add] using L.add_mem (hv t) (hw t)
      zero_mem' := fun t ↦ by simp
      smul_mem' := fun c v hv t ↦ by simpa [smul_smul] using hv (t * c) }
  have hVL : ∀ v ∈ V, v ∈ L := fun v hv ↦ by simpa using hv 1
  obtain ⟨W, hVW⟩ := V.exists_isCompl
  let π : E →ₗ[ℝ] W := W.projectionOnto V hVW.symm
  let D : AddSubgroup W := L.comap W.subtype.toAddMonoidHom
  have hD_closed : IsClosed (D : Set W) := hL.preimage continuous_subtype_val
  have hD_disc : DiscreteTopology D := by
    refine AddSubgroup.discreteTopology_of_isClosed_of_forall_smul_mem hD_closed fun w hw ↦ ?_
    have hwV : (w : E) ∈ V := fun t ↦ hw t
    exact Subtype.ext ((Submodule.disjoint_def.1 hVW.disjoint) _ hwV w.2)
  have hπ_cont : Continuous π := LinearMap.continuous_of_finiteDimensional π
  have hπ_open : IsOpenMap π := by
    intro U hU
    have heq : π '' U = (W.subtype : W → E) ⁻¹' (U + (V : Set E)) := by
      ext w
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hsub : ((π u : W) : E) - u ∈ V := by
          have : u - ((π u : W) : E) ∈ V := by
            rw [← Submodule.projectionOnto_apply_eq_zero_iff hVW.symm, map_sub,
              Submodule.projectionOnto_apply_left hVW.symm, sub_self]
          simpa [neg_sub] using V.neg_mem this
        exact ⟨u, hu, ((π u : W) : E) - u, hsub, by
          change u + (((π u : W) : E) - u) = ((π u : W) : E)
          abel⟩
      · rintro ⟨u, hu, v, hv, huv⟩
        refine ⟨u, hu, ?_⟩
        have huv' : u + v = (w : E) := huv
        have hπu : π u = π (u + v) := by
          rw [map_add, (Submodule.projectionOnto_apply_eq_zero_iff hVW.symm).mpr hv, add_zero]
        rw [hπu, huv']
        exact Submodule.projectionOnto_apply_left hVW.symm w
    rw [heq]
    have hUV_open : IsOpen (U + (V : Set E)) := hU.add_right
    exact hUV_open.preimage continuous_subtype_val
  let q : E →+ W ⧸ D := (QuotientAddGroup.mk' D).comp π.toAddMonoidHom
  have hq_cont : Continuous q := QuotientAddGroup.continuous_mk.comp hπ_cont
  have hq_open : IsOpenMap q := QuotientAddGroup.isOpenMap_coe.comp hπ_open
  have hq_surj : Function.Surjective q :=
    QuotientAddGroup.mk_surjective.comp (Submodule.projectionOnto_surjective hVW.symm)
  have hq_ker : q.ker = L := by
    ext x
    rw [AddMonoidHom.mem_ker]
    change QuotientAddGroup.mk (s := D) (π x) = 0 ↔ x ∈ L
    rw [QuotientAddGroup.eq_zero_iff]
    change ((π x : W) : E) ∈ L ↔ x ∈ L
    have hxV : x - ((π x : W) : E) ∈ V := by
      rw [← Submodule.projectionOnto_apply_eq_zero_iff hVW.symm, map_sub,
        Submodule.projectionOnto_apply_left hVW.symm, sub_self]
    have hxL : x - ((π x : W) : E) ∈ L := hVL _ hxV
    constructor
    · intro h
      have : x = (x - ((π x : W) : E)) + ((π x : W) : E) := by abel
      exact this ▸ L.add_mem hxL h
    · intro h
      have : ((π x : W) : E) = x - (x - ((π x : W) : E)) := by abel
      exact this ▸ L.sub_mem h hxL
  let e₁ : (E ⧸ q.ker) ≃ₜ+ (W ⧸ D) :=
    ContinuousAddEquiv.quotientKerEquivOfSurjective q (hq_open.isStrictMap hq_cont) hq_surj
  let e₂ : (E ⧸ L) ≃ₜ+ (E ⧸ q.ker) := continuousAddEquivOfQuotientEq hq_ker.symm
  exact ⟨W, D, hD_disc, ⟨e₂.trans e₁⟩⟩

/-- For any finite-dimensional real normed space `W` and discrete additive subgroup `D ≤ W`,
`Multiplicative (W ⧸ D)` is a finite-dimensional smooth real Lie group. -/
private lemma isFiniteDimRealLieGroup_multiplicative_quotient_discrete
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (D : AddSubgroup W) [DiscreteTopology D] :
    TopologicalGroup.IsFiniteDimRealLieGroup (Multiplicative (W ⧸ D)) := by
  let d := Module.finrank ℝ W
  let b : Module.Basis (Fin d) ℝ W := Module.finBasis ℝ W
  let eCLE : W ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    b.equivFun.toContinuousLinearEquiv.trans (EuclideanSpace.equiv (Fin d) ℝ).symm
  let eMul : Multiplicative W ≃ₜ* Multiplicative (EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (eCLE (Multiplicative.toAdd x))
      invFun := fun y ↦ Multiplicative.ofAdd (eCLE.symm (Multiplicative.toAdd y))
      left_inv := fun x ↦ by simp
      right_inv := fun y ↦ by simp
      map_mul' := fun x y ↦ by simp [toAdd_mul, map_add, ofAdd_add]
      continuous_toFun := continuous_ofAdd.comp (eCLE.continuous.comp continuous_toAdd)
      continuous_invFun := continuous_ofAdd.comp (eCLE.symm.continuous.comp continuous_toAdd) }
  have hLieW : TopologicalGroup.IsFiniteDimRealLieGroup (Multiplicative W) :=
    (TopologicalGroup.isFiniteDimRealLieGroup_multiplicative_euclideanSpace d).of_continuousMulEquiv
      eMul
  let D_mul : Subgroup (Multiplicative W) := D.toSubgroup
  have _ : DiscreteTopology D_mul := ‹DiscreteTopology D›
  have hLieQ : TopologicalGroup.IsFiniteDimRealLieGroup (Multiplicative W ⧸ D_mul) :=
    TopologicalGroup.IsFiniteDimRealLieGroup.quotient_discrete hLieW D_mul
  let q : Multiplicative W →* Multiplicative (W ⧸ D) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (QuotientAddGroup.mk (Multiplicative.toAdd x))
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hq_cont : Continuous q :=
    continuous_ofAdd.comp (QuotientAddGroup.continuous_mk.comp continuous_toAdd)
  have hq_open : IsOpenMap q :=
    isOpenMap_ofAdd.comp (QuotientAddGroup.isOpenMap_coe.comp isOpenMap_toAdd)
  have hq_surj : Function.Surjective q := fun y ↦ by
    obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd y)
    refine ⟨Multiplicative.ofAdd w, ?_⟩
    change Multiplicative.ofAdd (QuotientAddGroup.mk w) = y
    rw [hw, ofAdd_toAdd]
  have hq_ker : q.ker = D_mul := by
    ext x
    change QuotientAddGroup.mk (Multiplicative.toAdd x) = (0 : W ⧸ D) ↔ x ∈ D_mul
    rw [QuotientAddGroup.eq_zero_iff]
    rfl
  let e₁ : (Multiplicative W ⧸ q.ker) ≃ₜ* Multiplicative (W ⧸ D) :=
    ContinuousMulEquiv.quotientKerEquivOfSurjective q (hq_open.isStrictMap hq_cont) hq_surj
  let e₂ : (Multiplicative W ⧸ D_mul) ≃ₜ* (Multiplicative W ⧸ q.ker) :=
    continuousMulEquivOfQuotientEq hq_ker.symm
  exact hLieQ.of_continuousMulEquiv (e₂.trans e₁).symm

end AuxEquivs

/-! ### Structure theorem and quotient permanence for abelian Lie groups -/

section AbelianLieStructure

/-- Every commutative finite-dimensional smooth real Lie group has its quotient by any closed
subgroup again a finite-dimensional smooth real Lie group. -/
theorem isFiniteDimRealLieGroup_quotient_of_isClosed
    {H : Type*} [CommGroup H] [TopologicalSpace H]
    (hlie : TopologicalGroup.IsFiniteDimRealLieGroup H)
    (K : Subgroup H) (hK : IsClosed (K : Set H)) :
    TopologicalGroup.IsFiniteDimRealLieGroup (H ⧸ K) := by
  have _ : T2Space H := hlie.t2Space
  have _ : IsTopologicalGroup H := hlie.isTopologicalGroup
  have _ : T2Space (H ⧸ K) := inferInstance
  let H₀ : OpenSubgroup H :=
    ⟨Subgroup.connectedComponentOfOne H, hlie.isOpen_connectedComponent 1⟩
  have hlie₀ : TopologicalGroup.IsFiniteDimRealLieGroup H₀ := hlie.openSubgroup H₀
  obtain ⟨_, d, cs₀, hlie₀_str⟩ := hlie₀
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) H₀ := cs₀
  have _ : LieGroup (𝓡 d) ∞ H₀ := hlie₀_str
  have _ := LieGroup.minSmoothness_of_isRCLikeNormedField (I := 𝓡 d) (G := H₀) (n := ∞)
  have _ : BoundarylessManifold (𝓡 d) H₀ := ContMDiffMul.boundarylessManifold (I := 𝓡 d) (G := H₀)
  have _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) H₀) :=
    finiteDimensional_leftInvariantDerivation
      (ContMDiffMul.isInteriorPoint (I := 𝓡 d) (n := ∞) (by simp) (1 : H₀))
  let ψ_mul : Multiplicative (LeftInvariantDerivation (𝓡 d) H₀) →* H ⧸ K :=
    { toFun := fun X ↦ QuotientGroup.mk (s := K)
        ((lieExp (I := 𝓡 d) (Multiplicative.toAdd X) : H₀) : H)
      map_one' := by simp [lieExp_zero]
      map_mul' := fun X Y ↦ by
        simp [toAdd_mul, TauCeti.lieExp_add, QuotientGroup.mk_mul] }
  have hψm_cont : Continuous ψ_mul :=
    QuotientGroup.continuous_mk.comp
      (continuous_subtype_val.comp
        ((contMDiff_lieExp (I := 𝓡 d) (G := H₀)).continuous.comp continuous_toAdd))
  have hψm_open : IsOpenMap ψ_mul :=
    QuotientGroup.isOpenMap_coe.comp
      (H₀.isOpen.isOpenMap_subtype_val.comp
        ((TauCeti.isOpenMap_lieExp (I := 𝓡 d) (G := H₀)).comp isOpenMap_toAdd))
  have hU_open : IsOpen (ψ_mul.range : Set (H ⧸ K)) := by
    have heq : (ψ_mul.range : Set (H ⧸ K)) = ψ_mul '' Set.univ := by ext; simp
    exact heq ▸ hψm_open _ isOpen_univ
  let U : OpenSubgroup (H ⧸ K) := ⟨ψ_mul.range, hU_open⟩
  let ψU : LeftInvariantDerivation (𝓡 d) H₀ →+ Additive U :=
    { toFun := fun X ↦ Additive.ofMul (ψ_mul.rangeRestrict (Multiplicative.ofAdd X))
      map_zero' := by simp [ofAdd_zero, map_one, ofMul_one]
      map_add' := fun X Y ↦ by simp [ofAdd_add, map_mul, ofMul_mul] }
  have hψU_cont : Continuous ψU :=
    continuous_ofMul.comp ((hψm_cont.subtype_mk _).comp continuous_ofAdd)
  have hψU_surj : Function.Surjective ψU := fun u ↦ by
    obtain ⟨X, hX⟩ := ψ_mul.rangeRestrict_surjective (Additive.toMul u)
    exact ⟨Multiplicative.toAdd X, by simp [ψU, hX]⟩
  have hψU_open : IsOpenMap ψU := by
    intro s hs
    have h1 : IsOpen (ψ_mul '' (Multiplicative.ofAdd '' s)) :=
      hψm_open _ (isOpenMap_ofAdd s hs)
    have h2 : IsOpen ((Subtype.val : U → H ⧸ K) ⁻¹' (ψ_mul '' (Multiplicative.ofAdd '' s))) :=
      h1.preimage continuous_subtype_val
    have heq : ψU '' s = Additive.toMul ⁻¹'
        ((Subtype.val : U → H ⧸ K) ⁻¹' (ψ_mul '' (Multiplicative.ofAdd '' s))) := by
      ext u
      constructor
      · rintro ⟨X, hXs, rfl⟩
        exact ⟨Multiplicative.ofAdd X, ⟨X, hXs, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨X, hXs, rfl⟩, hu⟩
        refine ⟨X, hXs, ?_⟩
        apply Additive.toMul.injective
        apply Subtype.ext
        exact hu
    rw [heq]
    exact h2.preimage continuous_toMul
  let e₁ : (LeftInvariantDerivation (𝓡 d) H₀ ⧸ ψU.ker) ≃ₜ+ Additive U :=
    ContinuousAddEquiv.quotientKerEquivOfSurjective ψU (hψU_open.isStrictMap hψU_cont) hψU_surj
  have hker_closed : IsClosed (ψU.ker : Set (LeftInvariantDerivation (𝓡 d) H₀)) := by
    have heq : (ψU.ker : Set (LeftInvariantDerivation (𝓡 d) H₀)) =
        (fun X ↦ ψ_mul.rangeRestrict (Multiplicative.ofAdd X)) ⁻¹' {1} := by
      ext X
      simp [AddMonoidHom.mem_ker, ψU]
    exact heq ▸ isClosed_singleton.preimage ((hψm_cont.subtype_mk _).comp continuous_ofAdd)
  obtain ⟨W, D, hD_disc, ⟨e₂⟩⟩ :=
    exists_quotient_discrete_of_isClosed_addSubgroup ψU.ker hker_closed
  have hLieWD : TopologicalGroup.IsFiniteDimRealLieGroup (Multiplicative (W ⧸ D)) :=
    isFiniteDimRealLieGroup_multiplicative_quotient_discrete D
  have hLieU : TopologicalGroup.IsFiniteDimRealLieGroup U :=
    hLieWD.of_continuousMulEquiv (continuousMulEquivOfAdditive (e₁.symm.trans e₂))
  exact TopologicalGroup.isFiniteDimRealLieGroup_of_openSubgroup U hLieU

/-- Quotients of compactly generated topological groups by normal subgroups are compactly
generated. -/
theorem isCompactlyGenerated_quotient
    {H : Type*} [Group H] [TopologicalSpace H]
    (hcg : TopologicalGroup.IsCompactlyGenerated H)
    (K : Subgroup H) [K.Normal] :
    TopologicalGroup.IsCompactlyGenerated (H ⧸ K) :=
  hcg.of_surjective (f := QuotientGroup.mk' K) QuotientGroup.continuous_mk
    QuotientGroup.mk_surjective

/-- Divisibility of `EuclideanSpace ℝ (Fin n) × UnitAddTorus (Fin m)` by `ℕ`. -/
@[instance_reducible]
private noncomputable def divisibleByNat_euclideanProdTorus (n m : ℕ) :
    DivisibleBy (EuclideanSpace ℝ (Fin n) × UnitAddTorus (Fin m)) ℕ where
  div p k :=
    ((k : ℝ)⁻¹ • p.1, fun i ↦
      (((QuotientAddGroup.mk_surjective (p.2 i)).choose / (k : ℝ) : ℝ) : UnitAddCircle))
  div_zero p := by
    ext i
    · simp
    · simp
  div_cancel {k} p hk := by
    have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    ext i
    · change k • ((k : ℝ)⁻¹ • p.1 i) = p.1 i
      rw [nsmul_eq_mul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hkr, one_mul]
    · change k • ((((QuotientAddGroup.mk_surjective (p.2 i)).choose / (k : ℝ) : ℝ) :
        UnitAddCircle)) = p.2 i
      rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hkr]
      exact (QuotientAddGroup.mk_surjective (p.2 i)).choose_spec

/-- **Structure theorem for compactly generated abelian Lie groups**: every compactly generated
commutative finite-dimensional smooth real Lie group is topologically isomorphic to
`Multiplicative (EuclideanSpace ℝ (Fin n) × UnitAddTorus (Fin m) × (Fin r → ℤ) × F)` for some
`n m r : ℕ` and a finite discrete additive abelian group `F`. -/
theorem exists_continuousMulEquiv_elemAbelianModel
    (H : Type*) [CommGroup H] [TopologicalSpace H]
    (hcg : TopologicalGroup.IsCompactlyGenerated H)
    (hlie : TopologicalGroup.IsFiniteDimRealLieGroup H) :
    ∃ (n m r : ℕ) (F : Type) (_ : AddCommGroup F) (_ : Fintype F)
      (_ : TopologicalSpace F) (_ : DiscreteTopology F),
      Nonempty (H ≃ₜ* Multiplicative (EuclideanSpace ℝ (Fin n) × UnitAddTorus (Fin m) ×
        (Fin r → ℤ) × F)) := by
  have _ : T2Space H := hlie.t2Space
  have _ : IsTopologicalGroup H := hlie.isTopologicalGroup
  -- Step 1: Structure of the identity component `H₀`.
  let H₀ : OpenSubgroup H :=
    ⟨Subgroup.connectedComponentOfOne H, hlie.isOpen_connectedComponent 1⟩
  have hlie₀ : TopologicalGroup.IsFiniteDimRealLieGroup H₀ := hlie.openSubgroup H₀
  have hconn₀ : PreconnectedSpace H₀ := by
    have hc : IsConnected (H₀ : Set H) := isConnected_connectedComponent
    have : ConnectedSpace H₀ := Subtype.connectedSpace hc
    infer_instance
  obtain ⟨_, d, cs₀, hlie₀_str⟩ := hlie₀
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) H₀ := cs₀
  have _ : LieGroup (𝓡 d) ∞ H₀ := hlie₀_str
  have _ := LieGroup.minSmoothness_of_isRCLikeNormedField (I := 𝓡 d) (G := H₀) (n := ∞)
  have _ : BoundarylessManifold (𝓡 d) H₀ := ContMDiffMul.boundarylessManifold (I := 𝓡 d) (G := H₀)
  have _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) H₀) :=
    finiteDimensional_leftInvariantDerivation
      (ContMDiffMul.isInteriorPoint (I := 𝓡 d) (n := ∞) (by simp) (1 : H₀))
  let L := (TauCeti.lieExpAddMonoidHom (I := 𝓡 d) (G := H₀)).ker
  let eExp : (LeftInvariantDerivation (𝓡 d) H₀ ⧸ L) ≃ₜ+ Additive H₀ :=
    TauCeti.lieExpQuotientKerContinuousAddEquiv (I := 𝓡 d) (G := H₀)
  obtain ⟨eCyl⟩ := AddSubgroup.nonempty_quotient_continuousAddEquiv_unitAddTorus_prod (L := L)
  set m : ℕ := Module.finrank ℤ L.toIntSubmodule
  set n : ℕ := Module.finrank ℝ (LeftInvariantDerivation (𝓡 d) H₀) - m
  let eSwap : UnitAddTorus (Fin m) × (Fin n → ℝ) ≃ₜ+
      EuclideanSpace ℝ (Fin n) × UnitAddTorus (Fin m) :=
    { toFun := fun p ↦ ((EuclideanSpace.equiv (Fin n) ℝ).symm p.2, p.1)
      invFun := fun p ↦ (p.2, (EuclideanSpace.equiv (Fin n) ℝ) p.1)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl rfl
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl rfl
      map_add' := fun _ _ ↦ by simp [map_add]
      continuous_toFun :=
        ((EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp continuous_snd).prodMk
          continuous_fst
      continuous_invFun :=
        continuous_snd.prodMk ((EuclideanSpace.equiv (Fin n) ℝ).continuous.comp continuous_fst) }
  let e₀ : Additive H₀ ≃ₜ+ EuclideanSpace ℝ (Fin n) × UnitAddTorus (Fin m) :=
    eExp.symm.trans (eCyl.trans eSwap)
  let eH₀ : H₀ ≃ₜ* Multiplicative (EuclideanSpace ℝ (Fin n) × UnitAddTorus (Fin m)) :=
    continuousMulEquivOfAdditive e₀
  -- Step 2: Divisibility of `Additive H₀` and algebraic + topological splitting `H ≃ₜ* H₀ × H/H₀`.
  let _ : DivisibleBy (EuclideanSpace ℝ (Fin n) × UnitAddTorus (Fin m)) ℕ :=
    divisibleByNat_euclideanProdTorus n m
  let _ : DivisibleBy (Additive H₀) ℕ :=
    { div := fun x k ↦ e₀.symm (DivisibleBy.div (e₀ x) k)
      div_zero := fun x ↦ by simp [DivisibleBy.div_zero]
      div_cancel := fun x hk ↦ by
        rw [← map_nsmul, DivisibleBy.div_cancel _ hk, e₀.symm_apply_apply] }
  let _ : DivisibleBy (Additive H₀) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  let ιAdd : Additive H₀ →+ Additive H :=
    { toFun := fun x ↦ Additive.ofMul ((Additive.toMul x : H₀) : H)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hιAdd_inj : Function.Injective ιAdd := fun a b h ↦
    Additive.toMul.injective (Subtype.ext (Additive.ofMul.injective h))
  obtain ⟨ρAdd, hρAdd⟩ := (Module.Baer.of_divisible (Additive H₀)).extension_property_addMonoidHom
    ιAdd hιAdd_inj (AddMonoidHom.id (Additive H₀))
  let rHom : H →* H₀ :=
    { toFun := fun g ↦ Additive.toMul (ρAdd (Additive.ofMul g))
      map_one' := by simp [ofMul_one, map_zero, toMul_zero]
      map_mul' := fun x y ↦ by simp [ofMul_mul, map_add, toMul_add] }
  have hr_id : ∀ u : H₀, rHom (u : H) = u := fun u ↦ by
    have h := congrArg Additive.toMul (DFunLike.congr_fun hρAdd (Additive.ofMul u))
    simpa [rHom, ιAdd] using h
  have hr_cont : Continuous rHom := by
    classical
    refine continuous_of_continuousAt_one rHom ?_
    have h_eq : rHom =ᶠ[𝓝 (1 : H)] fun g ↦
        if hg : g ∈ H₀ then (⟨g, hg⟩ : H₀) else 1 := by
      filter_upwards [H₀.isOpen.mem_nhds H₀.one_mem] with g hg
      have hg' : g ∈ H₀ := hg
      simp only [hg', ↓reduceDIte]
      exact hr_id ⟨g, hg'⟩
    rw [continuousAt_congr h_eq]
    have hcont' : ContinuousAt (fun g : H ↦ if hg : g ∈ H₀ then (⟨g, hg⟩ : H₀) else 1) 1 := by
      rw [ContinuousAt, tendsto_subtype_rng]
      have h1 : (fun g : H ↦ ((if hg : g ∈ H₀ then (⟨g, hg⟩ : H₀) else 1 : H₀) : H)) =ᶠ[𝓝 1]
          id := by
        filter_upwards [H₀.isOpen.mem_nhds H₀.one_mem] with g hg
        have hg' : g ∈ H₀ := hg
        simp [hg']
      have hval1 : ((if hg : (1 : H) ∈ H₀ then (⟨1, hg⟩ : H₀) else 1 : H₀) : H) = 1 := by
        simp
      rw [hval1]
      exact (tendsto_id (x := 𝓝 (1 : H))).congr' h1.symm
    exact hcont'
  have _ : DiscreteTopology (H ⧸ H₀.toSubgroup) :=
    discreteTopology_quotient_of_isOpen H₀.toSubgroup H₀.isOpen
  let Φ : H →* H₀ × (H ⧸ H₀.toSubgroup) :=
    rHom.prod (QuotientGroup.mk' H₀.toSubgroup)
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · intro x y hxy
      have hq : QuotientGroup.mk (s := H₀.toSubgroup) x = QuotientGroup.mk y :=
        congrArg Prod.snd hxy
      have hmem : x⁻¹ * y ∈ H₀ := QuotientGroup.eq.mp hq
      have hr : rHom x = rHom y := congrArg Prod.fst hxy
      have h1 : (⟨x⁻¹ * y, hmem⟩ : H₀) = 1 := by
        rw [← hr_id ⟨x⁻¹ * y, hmem⟩, map_mul, map_inv, hr, inv_mul_cancel]
      have h2 : x⁻¹ * y = 1 := congrArg Subtype.val h1
      exact inv_mul_eq_one.mp h2
    · rintro ⟨u, q⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      refine ⟨(u : H) * (rHom g : H)⁻¹ * g, Prod.ext ?_ ?_⟩
      · change rHom ((u : H) * (rHom g : H)⁻¹ * g) = u
        rw [map_mul, map_mul, map_inv, hr_id u, hr_id (rHom g), mul_assoc, inv_mul_cancel, mul_one]
      · change QuotientGroup.mk (s := H₀.toSubgroup) ((u : H) * (rHom g : H)⁻¹ * g) =
          QuotientGroup.mk g
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
          (QuotientGroup.eq_one_iff (u : H)).mpr u.2,
          (QuotientGroup.eq_one_iff (rHom g : H)).mpr (rHom g).2]
        simp
  let eΦ_alg : H ≃* H₀ × (H ⧸ H₀.toSubgroup) := MulEquiv.ofBijective Φ hΦ_bij
  have heΦ_inv_cont : Continuous eΦ_alg.symm := by
    refine continuous_of_continuousAt_one eΦ_alg.symm.toMonoidHom ?_
    have hnbhd : (Set.univ ×ˢ ({(1 : H ⧸ H₀.toSubgroup)} : Set (H ⧸ H₀.toSubgroup))) ∈
        𝓝 ((1 : H₀), (1 : H ⧸ H₀.toSubgroup)) :=
      prod_mem_nhds Filter.univ_mem (isOpen_discrete _ |>.mem_nhds rfl)
    have h_eq : (eΦ_alg.symm : H₀ × (H ⧸ H₀.toSubgroup) → H) =ᶠ[𝓝 (1, 1)]
        fun p ↦ (p.1 : H) := by
      filter_upwards [hnbhd] with ⟨u, q⟩ ⟨_, hq⟩
      simp only [Set.mem_singleton_iff] at hq
      subst hq
      apply eΦ_alg.injective
      rw [eΦ_alg.apply_symm_apply]
      exact Prod.ext (hr_id u).symm ((QuotientGroup.eq_one_iff (u : H)).mpr u.2).symm
    change ContinuousAt (eΦ_alg.symm : H₀ × (H ⧸ H₀.toSubgroup) → H) (1, 1)
    rw [continuousAt_congr h_eq]
    exact (continuous_subtype_val.comp continuous_fst).continuousAt
  let eSplit : H ≃ₜ* H₀ × (H ⧸ H₀.toSubgroup) :=
    { toMulEquiv := eΦ_alg
      continuous_toFun := hr_cont.prodMk QuotientGroup.continuous_mk
      continuous_invFun := heΦ_inv_cont }
  -- Step 3: Structure of the discrete finitely generated quotient `H ⧸ H₀`.
  have hcgQ : TopologicalGroup.IsCompactlyGenerated (H ⧸ H₀.toSubgroup) :=
    isCompactlyGenerated_quotient hcg H₀.toSubgroup
  have _ : Group.FG (H ⧸ H₀.toSubgroup) :=
    (TopologicalGroup.isCompactlyGenerated_iff_fg_of_discreteTopology _).mp hcgQ
  obtain ⟨T, _, _, ⟨eQ_alg⟩⟩ :=
    PaperLib.Group.exists_mulEquiv_pi_int_prod_finite (H ⧸ H₀.toSubgroup)
  set r : ℕ := PaperLib.Group.mulTorsionFreeRank (H ⧸ H₀.toSubgroup)
  let F : Type := Additive T
  let _ : Fintype F := Fintype.ofFinite F
  let _ : TopologicalSpace F := ⊥
  have _ : DiscreteTopology F := ⟨rfl⟩
  let eInt : (Fin r → Multiplicative ℤ) ≃* Multiplicative (Fin r → ℤ) :=
    (MulEquiv.piMultiplicative fun _ : Fin r ↦ ℤ).symm
  let eT : T ≃* Multiplicative F :=
    { toFun := fun t ↦ Multiplicative.ofAdd (Additive.ofMul t)
      invFun := fun t ↦ Additive.toMul (Multiplicative.toAdd t)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let eQ_mul : (H ⧸ H₀.toSubgroup) ≃* Multiplicative ((Fin r → ℤ) × F) :=
    eQ_alg.trans ((eInt.prodCongr eT).trans (MulEquiv.prodMultiplicative _ _).symm)
  let eQ : (H ⧸ H₀.toSubgroup) ≃ₜ* Multiplicative ((Fin r → ℤ) × F) :=
    { toMulEquiv := eQ_mul
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  -- Step 4: Combine `H₀` and `H ⧸ H₀`.
  let eProd : H₀ × (H ⧸ H₀.toSubgroup) ≃ₜ*
      Multiplicative (EuclideanSpace ℝ (Fin n) × UnitAddTorus (Fin m)) ×
        Multiplicative ((Fin r → ℤ) × F) :=
    { toMulEquiv := eH₀.toMulEquiv.prodCongr eQ.toMulEquiv
      continuous_toFun := (eH₀.continuous.comp continuous_fst).prodMk
        (eQ.continuous.comp continuous_snd)
      continuous_invFun := (eH₀.symm.continuous.comp continuous_fst).prodMk
        (eQ.symm.continuous.comp continuous_snd) }
  let eAll : H ≃ₜ* Multiplicative (EuclideanSpace ℝ (Fin n) × UnitAddTorus (Fin m) ×
      (Fin r → ℤ) × F) :=
    eSplit.trans
      (eProd.trans
        ((prodMultiplicativeContinuousMulEquiv _ _).trans
          (multiplicativeProdAssoc _ _ _ _)))
  exact ⟨n, m, r, F, inferInstance, inferInstance, inferInstance, inferInstance, ⟨eAll⟩⟩

end AbelianLieStructure

/-! ### Structural pairs of Hausdorff locally compact abelian groups -/

/-- A **structural pair** `(k', Γ')` of a commutative topological group `G` consists of a compact
subgroup `k' ≤ G` and an open compactly generated subgroup `Γ' ≤ G` with `k' ≤ Γ'` such that the
quotient `Γ' ⧸ k'` is a Hausdorff finite-dimensional smooth real Lie group. -/
@[ext]
structure LieStructuralPair (G : Type*) [CommGroup G] [TopologicalSpace G] where
  /-- Compact subgroup `k' ≤ G`. -/
  compactSubgroup : Subgroup G
  /-- Open compactly generated subgroup `Γ' ≤ G`. -/
  openSubgroup : Subgroup G
  isCompact_compactSubgroup : IsCompact (compactSubgroup : Set G)
  isOpen_openSubgroup : IsOpen (openSubgroup : Set G)
  isCompactlyGenerated_openSubgroup : TopologicalGroup.IsCompactlyGenerated openSubgroup
  le : compactSubgroup ≤ openSubgroup
  isFiniteDimRealLieGroup_quotient :
    TopologicalGroup.IsFiniteDimRealLieGroup
      (openSubgroup ⧸ compactSubgroup.subgroupOf openSubgroup)

namespace LieStructuralPair

section BasicOrder

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- Partial order on structural pairs: `(k₁, Γ₁) ≤ (k₂, Γ₂)` iff `Γ₁ ≤ Γ₂` and `k₂ ≤ k₁`. -/
instance : PartialOrder (LieStructuralPair G) where
  le P Q := P.openSubgroup ≤ Q.openSubgroup ∧ Q.compactSubgroup ≤ P.compactSubgroup
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩
  le_antisymm _ _ h₁ h₂ := LieStructuralPair.ext (le_antisymm h₂.2 h₁.2) (le_antisymm h₁.1 h₂.1)

@[simp]
theorem le_iff (P Q : LieStructuralPair G) :
    P ≤ Q ↔ P.openSubgroup ≤ Q.openSubgroup ∧ Q.compactSubgroup ≤ P.compactSubgroup :=
  Iff.rfl

/-- The quotient `Γ' ⧸ k'` of a structural pair is compactly generated. -/
theorem isCompactlyGenerated_quotient (P : LieStructuralPair G) :
    TopologicalGroup.IsCompactlyGenerated
      (P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup) :=
  SchwartzBruhat.isCompactlyGenerated_quotient P.isCompactlyGenerated_openSubgroup _

/-- The quotient `Γ' ⧸ k'` of a structural pair is topologically isomorphic to a standard
elementary abelian Lie group model `ℝⁿ × 𝕋ᵐ × ℤʳ × F`. -/
theorem exists_continuousMulEquiv_elemAbelianModel (P : LieStructuralPair G) :
    ∃ (n m r : ℕ) (F : Type) (_ : AddCommGroup F) (_ : Fintype F)
      (_ : TopologicalSpace F) (_ : DiscreteTopology F),
      Nonempty ((P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup) ≃ₜ*
        Multiplicative (EuclideanSpace ℝ (Fin n) × UnitAddTorus (Fin m) ×
          (Fin r → ℤ) × F)) :=
  SchwartzBruhat.exists_continuousMulEquiv_elemAbelianModel _
    P.isCompactlyGenerated_quotient P.isFiniteDimRealLieGroup_quotient

/-- Every structural pair `(k', Γ')` admits an identity neighborhood `V ∈ 𝓝 (1 : G)` such that
every subgroup of `G` contained in `V` is contained in `k'`. -/
theorem exists_nhds_one_subgroup_le_compactSubgroup (P : LieStructuralPair G) :
    ∃ V ∈ 𝓝 (1 : G), ∀ S : Subgroup G, (S : Set G) ⊆ V → S ≤ P.compactSubgroup := by
  obtain ⟨W₀, hW₀_nhds, hW₀_nss⟩ := P.isFiniteDimRealLieGroup_quotient.hasNoSmallSubgroups
  let qP := QuotientGroup.mk' (P.compactSubgroup.subgroupOf P.openSubgroup)
  let W₁ : Set P.openSubgroup := qP ⁻¹' W₀
  have hW₁_nhds : W₁ ∈ 𝓝 (1 : P.openSubgroup) :=
    QuotientGroup.continuous_mk.continuousAt.preimage_mem_nhds (by simpa [qP] using hW₀_nhds)
  let V : Set G := Subtype.val '' W₁
  have hV_nhds : V ∈ 𝓝 (1 : G) :=
    P.isOpen_openSubgroup.isOpenMap_subtype_val.image_mem_nhds hW₁_nhds
  refine ⟨V, hV_nhds, fun S hSV g hgS ↦ ?_⟩
  have hS_le : S ≤ P.openSubgroup := fun x hx ↦ by
    obtain ⟨u, _, rfl⟩ := hSV hx
    exact u.2
  let SQ : Subgroup (P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup) :=
    (S.subgroupOf P.openSubgroup).map qP
  have hSQ_sub : (SQ : Set _) ⊆ W₀ := by
    rintro _ ⟨u, huS, rfl⟩
    obtain ⟨v, hvW₁, hvu⟩ := hSV huS
    have huv : u = v := Subtype.ext hvu.symm
    exact huv ▸ hvW₁
  have hSQ_bot : SQ = ⊥ := hW₀_nss SQ hSQ_sub
  have hg_mem : qP ⟨g, hS_le hgS⟩ ∈ SQ := ⟨⟨g, hS_le hgS⟩, hgS, rfl⟩
  rw [hSQ_bot, Subgroup.mem_bot] at hg_mem
  exact (QuotientGroup.eq_one_iff (⟨g, hS_le hgS⟩ : P.openSubgroup)).mp hg_mem

end BasicOrder

/-! ### Existence of structural pairs -/

/-- Every almost-connected locally compact Hausdorff group is compactly generated. -/
private lemma isCompactlyGenerated_of_isAlmostConnected {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (hAC : TopologicalGroup.IsAlmostConnected G) :
    TopologicalGroup.IsCompactlyGenerated G := by
  obtain ⟨K₀, hK₀_comp, hK₀_nhds⟩ := exists_compact_mem_nhds (1 : G)
  let S₀ : Subgroup G := Subgroup.closure K₀
  have hS₀_open : IsOpen (S₀ : Set G) :=
    Subgroup.isOpen_of_mem_nhds S₀ (Filter.mem_of_superset hK₀_nhds Subgroup.subset_closure)
  have hS₀_closed : IsClosed (S₀ : Set G) := S₀.isClosed_of_isOpen hS₀_open
  have hG0_le : Subgroup.connectedComponentOfOne G ≤ S₀ := fun x hx ↦
    IsClopen.connectedComponent_subset ⟨hS₀_closed, hS₀_open⟩ S₀.one_mem hx
  have hQ0_comp : CompactSpace (G ⧸ Subgroup.connectedComponentOfOne G) := hAC
  let p : G ⧸ Subgroup.connectedComponentOfOne G → G ⧸ S₀ :=
    Quotient.map' id fun _ _ hab ↦
      QuotientGroup.leftRel_apply.mpr (hG0_le (QuotientGroup.leftRel_apply.mp hab))
  have hp_cont : Continuous p := by
    have hq : Topology.IsQuotientMap
        (QuotientGroup.mk : G → G ⧸ Subgroup.connectedComponentOfOne G) :=
      QuotientGroup.isOpenMap_coe.isQuotientMap QuotientGroup.continuous_mk
        QuotientGroup.mk_surjective
    rw [hq.continuous_iff]
    exact QuotientGroup.continuous_mk
  have hp_surj : Function.Surjective p := fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨QuotientGroup.mk g, rfl⟩
  have hQS₀_comp : CompactSpace (G ⧸ S₀) :=
    isCompact_univ_iff.mp (by
      rw [← Set.image_univ_of_surjective hp_surj]
      exact isCompact_univ.image hp_cont)
  have hQS₀_disc : DiscreteTopology (G ⧸ S₀) := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hopen : IsOpen ((QuotientGroup.mk : G → G ⧸ S₀) '' (g • (S₀ : Set G))) :=
      QuotientGroup.isOpenMap_coe _ ((Homeomorph.mulLeft g).isOpenMap _ hS₀_open)
    have heq : (QuotientGroup.mk : G → G ⧸ S₀) '' (g • (S₀ : Set G)) = {QuotientGroup.mk g} := by
      ext x
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
        exact QuotientGroup.eq.mpr (by simpa using S₀.inv_mem hs)
      · rintro rfl
        exact ⟨g * 1, ⟨1, S₀.one_mem, rfl⟩, by simp⟩
    exact heq ▸ hopen
  have _ : Finite (G ⧸ S₀) := finite_of_compact_of_discrete
  let T : Set G := Set.range (Function.surjInv (QuotientGroup.mk_surjective (s := S₀)))
  have hT_fin : T.Finite := Set.finite_range _
  refine ⟨K₀ ∪ T, hK₀_comp.union hT_fin.isCompact, ?_⟩
  rw [eq_top_iff]
  intro g _
  let t : G := Function.surjInv (QuotientGroup.mk_surjective (s := S₀)) (QuotientGroup.mk g)
  have htT : t ∈ T := ⟨QuotientGroup.mk g, rfl⟩
  have hqt : QuotientGroup.mk (s := S₀) t = QuotientGroup.mk g :=
    Function.surjInv_eq (QuotientGroup.mk_surjective (s := S₀)) _
  have htg : t⁻¹ * g ∈ S₀ := QuotientGroup.eq.mp hqt
  have htg' : t⁻¹ * g ∈ Subgroup.closure (K₀ ∪ T) :=
    Subgroup.closure_mono Set.subset_union_left htg
  have ht' : t ∈ Subgroup.closure (K₀ ∪ T) :=
    Subgroup.subset_closure (Or.inr htT)
  have heq : g = t * (t⁻¹ * g) := by group
  exact heq ▸ Subgroup.mul_mem _ ht' htg'

/-- Given an open subgroup `V ≤ Γ` containing `k'`, the quotient `V ⧸ (k'.subgroupOf V)` is
topologically isomorphic to an open subgroup of `Γ ⧸ (k'.subgroupOf Γ)`. -/
private lemma isFiniteDimRealLieGroup_of_openSubgroup_quotient
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {k' V Γ : Subgroup G} (hk'_comp : IsCompact (k' : Set G))
    (hV_open : IsOpen (V : Set G)) (_hkV : k' ≤ V) (hVΓ : V ≤ Γ)
    (hV_lie : TopologicalGroup.IsFiniteDimRealLieGroup (V ⧸ k'.subgroupOf V)) :
    TopologicalGroup.IsFiniteDimRealLieGroup (Γ ⧸ k'.subgroupOf Γ) := by
  have hk'_closed : IsClosed (k' : Set G) := hk'_comp.isClosed
  have hkΓ_closed : IsClosed ((k'.subgroupOf Γ : Subgroup Γ) : Set Γ) :=
    hk'_closed.preimage continuous_subtype_val
  have _ : T2Space (Γ ⧸ k'.subgroupOf Γ) := inferInstance
  let ι : V →* Γ := Subgroup.inclusion hVΓ
  have hι_cont : Continuous ι := continuous_subtype_val.subtype_mk _
  have hι_open : IsOpenMap ι := by
    intro s hs
    have h1 : IsOpen ((Subtype.val : V → G) '' s) := hV_open.isOpenMap_subtype_val s hs
    have heq : ι '' s = (Subtype.val : Γ → G) ⁻¹' ((Subtype.val : V → G) '' s) := by
      ext ⟨x, hxΓ⟩
      constructor
      · rintro ⟨⟨v, hvV⟩, hvs, hvx⟩
        exact ⟨⟨v, hvV⟩, hvs, congrArg Subtype.val hvx⟩
      · rintro ⟨⟨v, hvV⟩, hvs, hvx⟩
        exact ⟨⟨v, hvV⟩, hvs, Subtype.ext hvx⟩
    rw [heq]
    exact h1.preimage continuous_subtype_val
  let f : V →* Γ ⧸ k'.subgroupOf Γ := (QuotientGroup.mk' (k'.subgroupOf Γ)).comp ι
  have hf_cont : Continuous f := QuotientGroup.continuous_mk.comp hι_cont
  have hf_open : IsOpenMap f := QuotientGroup.isOpenMap_coe.comp hι_open
  have hrange_open : IsOpen (f.range : Set (Γ ⧸ k'.subgroupOf Γ)) := by
    have heq : (f.range : Set (Γ ⧸ k'.subgroupOf Γ)) = f '' Set.univ := by ext; simp
    exact heq ▸ hf_open _ isOpen_univ
  let U : OpenSubgroup (Γ ⧸ k'.subgroupOf Γ) := ⟨f.range, hrange_open⟩
  let fU : V →* U := f.rangeRestrict
  have hfU_cont : Continuous fU := hf_cont.subtype_mk _
  have hfU_surj : Function.Surjective fU := f.rangeRestrict_surjective
  have hfU_open : IsOpenMap fU := by
    intro s hs
    have heq : fU '' s = (Subtype.val : U → _) ⁻¹' (f '' s) := by
      ext ⟨y, hy⟩
      constructor
      · rintro ⟨v, hvs, hv⟩
        exact ⟨v, hvs, congrArg Subtype.val hv⟩
      · rintro ⟨v, hvs, hv⟩
        exact ⟨v, hvs, Subtype.ext hv⟩
    rw [heq]
    exact (hf_open s hs).preimage continuous_subtype_val
  have hfU_ker : fU.ker = k'.subgroupOf V := by
    ext v
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    change (QuotientGroup.mk (s := k'.subgroupOf Γ) (ι v) : Γ ⧸ k'.subgroupOf Γ) = 1 ↔ (v : G) ∈ k'
    rw [QuotientGroup.eq_one_iff]
    rfl
  let e₁ : (V ⧸ fU.ker) ≃ₜ* U :=
    ContinuousMulEquiv.quotientKerEquivOfSurjective fU (hfU_open.isStrictMap hfU_cont) hfU_surj
  let e₂ : (V ⧸ k'.subgroupOf V) ≃ₜ* (V ⧸ fU.ker) := continuousMulEquivOfQuotientEq hfU_ker.symm
  have hU_lie : TopologicalGroup.IsFiniteDimRealLieGroup U :=
    hV_lie.of_continuousMulEquiv (e₂.trans e₁).symm
  exact TopologicalGroup.isFiniteDimRealLieGroup_of_openSubgroup U hU_lie

end LieStructuralPair

/-- **Existence of structural pairs**: in any Hausdorff locally compact abelian group `G`, for
every compact set `C ⊆ G` and every identity neighborhood `U ∈ 𝓝 (1 : G)`, there exists a
structural pair `P = (k', Γ')` with `C ⊆ Γ'` and `k' ⊆ U`. -/
theorem exists_structuralPair_containing {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (C : Set G) (hC : IsCompact C) (U : Set G) (hU : U ∈ 𝓝 (1 : G)) :
    ∃ P : LieStructuralPair G,
      C ⊆ (P.openSubgroup : Set G) ∧ (P.compactSubgroup : Set G) ⊆ U := by
  obtain ⟨V, _, _, hV_ac, hV_approx⟩ :=
    TopologicalGroup.exists_open_almostConnected_admitsLieApproximation (G := G)
      (⊥ : Subgroup G) inferInstance
  have _ : LocallyCompactSpace V := V.isOpen.locallyCompactSpace
  have hU_V : (Subtype.val : V → G) ⁻¹' U ∈ 𝓝 (1 : V) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨_, _, _, _, N, hN⟩ := hV_approx
  obtain ⟨j, hjU⟩ := hN.exists_subset_nhds hU_V
  have hNj : (N j).IsLieQuotientKernel := hN.isLieQuotientKernel j
  let k' : Subgroup G := (N j).map V.toSubgroup.subtype
  have hk'_le_V : k' ≤ V.toSubgroup := by
    rintro _ ⟨v, _, rfl⟩
    exact v.2
  have hk'_comp : IsCompact (k' : Set G) := by
    have _ : CompactSpace (N j) := hNj.compactSpace
    have hNj_comp : IsCompact ((N j : Subgroup V) : Set V) :=
      isCompact_iff_compactSpace.mpr inferInstance
    have himg : (k' : Set G) = (Subtype.val : V → G) '' ((N j : Subgroup V) : Set V) := rfl
    rw [himg]
    exact hNj_comp.image continuous_subtype_val
  have hk'_sub_U : (k' : Set G) ⊆ U := by
    rintro _ ⟨v, hv, rfl⟩
    exact hjU hv
  have hNj_eq : N j = k'.subgroupOf V.toSubgroup := by
    ext v
    constructor
    · intro hv; exact ⟨v, hv, rfl⟩
    · rintro ⟨w, hw, hvw⟩
      exact (Subtype.ext hvw) ▸ hw
  have hV_lie : TopologicalGroup.IsFiniteDimRealLieGroup (V ⧸ k'.subgroupOf V.toSubgroup) := by
    have hlie := hNj.isFiniteDimRealLieGroup
    exact hlie.of_continuousMulEquiv (continuousMulEquivOfQuotientEq hNj_eq.symm)
  obtain ⟨KV, hKV_comp, hKV_gen⟩ :=
    LieStructuralPair.isCompactlyGenerated_of_isAlmostConnected hV_ac
  let K : Set G := (Subtype.val '' KV) ∪ C
  have hK_comp : IsCompact K := (hKV_comp.image continuous_subtype_val).union hC
  let Γ' : Subgroup G := Subgroup.closure K
  have hV_le_Γ : V.toSubgroup ≤ Γ' := fun g hgV ↦ by
    have hv : (⟨g, hgV⟩ : V) ∈ Subgroup.closure KV := hKV_gen ▸ Subgroup.mem_top _
    have hmap : V.toSubgroup.subtype ⟨g, hgV⟩ ∈ (Subgroup.closure KV).map V.toSubgroup.subtype :=
      Subgroup.mem_map_of_mem _ hv
    rw [MonoidHom.map_closure] at hmap
    exact Subgroup.closure_mono Set.subset_union_left hmap
  have hC_sub_Γ : C ⊆ (Γ' : Set G) := Set.subset_union_right.trans Subgroup.subset_closure
  have hΓ_open : IsOpen (Γ' : Set G) :=
    Subgroup.isOpen_of_mem_nhds Γ' (Filter.mem_of_superset (V.isOpen.mem_nhds V.one_mem) hV_le_Γ)
  have hΓ_cg : TopologicalGroup.IsCompactlyGenerated Γ' := by
    let K' : Set Γ' := Subtype.val ⁻¹' K
    have hK'_img : (Subtype.val : Γ' → G) '' K' = K :=
      Set.image_preimage_eq_iff.mpr (by rw [Subtype.range_coe]; exact Subgroup.subset_closure)
    have hK'_comp : IsCompact K' :=
      (Topology.IsInducing.subtypeVal.isCompact_iff).mpr (hK'_img ▸ hK_comp)
    refine ⟨K', hK'_comp, ?_⟩
    rw [eq_top_iff]
    rintro ⟨g, hg⟩ _
    have hK'_img' : Γ'.subtype '' K' = K := hK'_img
    have hg' : g ∈ (Subgroup.closure K').map Γ'.subtype := by
      rw [MonoidHom.map_closure, hK'_img']
      exact hg
    obtain ⟨x, hx, hxg⟩ := hg'
    exact (show x = ⟨g, hg⟩ from Subtype.ext hxg) ▸ hx
  have hΓ_lie : TopologicalGroup.IsFiniteDimRealLieGroup (Γ' ⧸ k'.subgroupOf Γ') :=
    LieStructuralPair.isFiniteDimRealLieGroup_of_openSubgroup_quotient
      hk'_comp V.isOpen hk'_le_V hV_le_Γ hV_lie
  exact ⟨⟨k', Γ', hk'_comp, hΓ_open, hΓ_cg, hk'_le_V.trans hV_le_Γ, hΓ_lie⟩, hC_sub_Γ, hk'_sub_U⟩

namespace LieStructuralPair

/-! ### Directedness of structural pairs -/

/-- Helper: restricting a structural pair's quotient to an open subgroup `U ≤ P.openSubgroup`
yields a Lie quotient kernel `P.compactSubgroup.subgroupOf U` of `U`. -/
private lemma isLieQuotientKernel_subgroupOf_open {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (P : LieStructuralPair G)
    {U : Subgroup G} (hU_open : IsOpen (U : Set G)) (hU_le : U ≤ P.openSubgroup) :
    (P.compactSubgroup.subgroupOf U).IsLieQuotientKernel := by
  have hU_closed : IsClosed (U : Set G) := U.isClosed_of_isOpen hU_open
  have hkU_comp : IsCompact ((P.compactSubgroup.subgroupOf U : Subgroup U) : Set U) := by
    have h1 : IsCompact ((P.compactSubgroup : Set G) ∩ (U : Set G)) :=
      P.isCompact_compactSubgroup.inter_right hU_closed
    have himg : (Subtype.val : U → G) '' ((P.compactSubgroup.subgroupOf U : Subgroup U) : Set U) =
        (P.compactSubgroup : Set G) ∩ (U : Set G) := by
      ext g
      constructor
      · rintro ⟨⟨x, hxU⟩, hxk, rfl⟩; exact ⟨hxk, hxU⟩
      · rintro ⟨hxk, hxU⟩; exact ⟨⟨g, hxU⟩, hxk, rfl⟩
    exact (Topology.IsInducing.subtypeVal.isCompact_iff).mpr (himg ▸ h1)
  have hComp : CompactSpace (P.compactSubgroup.subgroupOf U) :=
    isCompact_iff_compactSpace.mp hkU_comp
  let ι : U →* P.openSubgroup := Subgroup.inclusion hU_le
  have hι_cont : Continuous ι := continuous_subtype_val.subtype_mk _
  have hι_open : IsOpenMap ι := by
    intro s hs
    have h1 : IsOpen ((Subtype.val : U → G) '' s) := hU_open.isOpenMap_subtype_val s hs
    have heq : ι '' s = (Subtype.val : P.openSubgroup → G) ⁻¹' ((Subtype.val : U → G) '' s) := by
      ext ⟨x, hxP⟩
      constructor
      · rintro ⟨⟨u, hu⟩, hus, hux⟩; exact ⟨⟨u, hu⟩, hus, congrArg Subtype.val hux⟩
      · rintro ⟨⟨u, hu⟩, hus, hux⟩; exact ⟨⟨u, hu⟩, hus, Subtype.ext hux⟩
    rw [heq]
    exact h1.preimage continuous_subtype_val
  let f : U →* P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup :=
    (QuotientGroup.mk' (P.compactSubgroup.subgroupOf P.openSubgroup)).comp ι
  have hf_cont : Continuous f := QuotientGroup.continuous_mk.comp hι_cont
  have hf_open : IsOpenMap f := QuotientGroup.isOpenMap_coe.comp hι_open
  have hrange_open :
      IsOpen (f.range : Set (P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup)) := by
    have heq : (f.range : Set (P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup)) =
        f '' Set.univ := by ext; simp
    exact heq ▸ hf_open _ isOpen_univ
  let R : OpenSubgroup (P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup) :=
    ⟨f.range, hrange_open⟩
  let fR : U →* R := f.rangeRestrict
  have hfR_cont : Continuous fR := hf_cont.subtype_mk _
  have hfR_surj : Function.Surjective fR := f.rangeRestrict_surjective
  have hfR_open : IsOpenMap fR := by
    intro s hs
    have heq : fR '' s = (Subtype.val : R → _) ⁻¹' (f '' s) := by
      ext ⟨y, hy⟩
      constructor
      · rintro ⟨u, hus, hu⟩; exact ⟨u, hus, congrArg Subtype.val hu⟩
      · rintro ⟨u, hus, hu⟩; exact ⟨u, hus, Subtype.ext hu⟩
    rw [heq]
    exact (hf_open s hs).preimage continuous_subtype_val
  have hfR_ker : fR.ker = P.compactSubgroup.subgroupOf U := by
    ext u
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    change (QuotientGroup.mk (s := P.compactSubgroup.subgroupOf P.openSubgroup) (ι u) :
        P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup) = 1 ↔
      (u : G) ∈ P.compactSubgroup
    rw [QuotientGroup.eq_one_iff]
    rfl
  let e₁ : (U ⧸ fR.ker) ≃ₜ* R :=
    ContinuousMulEquiv.quotientKerEquivOfSurjective fR (hfR_open.isStrictMap hfR_cont) hfR_surj
  let e₂ : (U ⧸ P.compactSubgroup.subgroupOf U) ≃ₜ* (U ⧸ fR.ker) :=
    continuousMulEquivOfQuotientEq hfR_ker.symm
  have hR_lie : TopologicalGroup.IsFiniteDimRealLieGroup R :=
    P.isFiniteDimRealLieGroup_quotient.openSubgroup R
  exact ⟨hComp, inferInstance, hR_lie.of_continuousMulEquiv (e₂.trans e₁)⟩

/-- Any two structural pairs `P₁, P₂` of a Hausdorff locally compact abelian group admit a common
upper bound `P₃ = (P₁.compactSubgroup ⊓ P₂.compactSubgroup, P₁.openSubgroup ⊔ P₂.openSubgroup)`. -/
theorem exists_upper_bound {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (P₁ P₂ : LieStructuralPair G) :
    ∃ P₃ : LieStructuralPair G, P₁ ≤ P₃ ∧ P₂ ≤ P₃ := by
  let k₃ : Subgroup G := P₁.compactSubgroup ⊓ P₂.compactSubgroup
  let Γ₃ : Subgroup G := P₁.openSubgroup ⊔ P₂.openSubgroup
  have hk₃_comp : IsCompact (k₃ : Set G) :=
    P₁.isCompact_compactSubgroup.inter_right P₂.isCompact_compactSubgroup.isClosed
  have hΓ₃_open : IsOpen (Γ₃ : Set G) :=
    Subgroup.isOpen_of_mem_nhds Γ₃
      (Filter.mem_of_superset (P₁.isOpen_openSubgroup.mem_nhds P₁.openSubgroup.one_mem)
        (le_sup_left : P₁.openSubgroup ≤ Γ₃))
  have hΓ₃_cg : TopologicalGroup.IsCompactlyGenerated Γ₃ := by
    obtain ⟨K₁, hK₁_comp, hK₁_gen⟩ := P₁.isCompactlyGenerated_openSubgroup
    obtain ⟨K₂, hK₂_comp, hK₂_gen⟩ := P₂.isCompactlyGenerated_openSubgroup
    let ι₁ : P₁.openSubgroup →* Γ₃ := Subgroup.inclusion le_sup_left
    let ι₂ : P₂.openSubgroup →* Γ₃ := Subgroup.inclusion le_sup_right
    have hι₁_cont : Continuous ι₁ := continuous_subtype_val.subtype_mk _
    have hι₂_cont : Continuous ι₂ := continuous_subtype_val.subtype_mk _
    refine ⟨ι₁ '' K₁ ∪ ι₂ '' K₂, (hK₁_comp.image hι₁_cont).union (hK₂_comp.image hι₂_cont), ?_⟩
    rw [eq_top_iff]
    rintro ⟨g, hg⟩ _
    have h1 : P₁.openSubgroup ≤ (Subgroup.closure (ι₁ '' K₁ ∪ ι₂ '' K₂)).map Γ₃.subtype := by
      intro x hx
      have hx' : (⟨x, hx⟩ : P₁.openSubgroup) ∈ Subgroup.closure K₁ := hK₁_gen ▸ Subgroup.mem_top _
      have hm : ι₁ ⟨x, hx⟩ ∈ Subgroup.closure (ι₁ '' K₁ ∪ ι₂ '' K₂) := by
        have : ι₁ ⟨x, hx⟩ ∈ (Subgroup.closure K₁).map ι₁ := Subgroup.mem_map_of_mem _ hx'
        rw [MonoidHom.map_closure] at this
        exact Subgroup.closure_mono Set.subset_union_left this
      exact ⟨ι₁ ⟨x, hx⟩, hm, rfl⟩
    have h2 : P₂.openSubgroup ≤ (Subgroup.closure (ι₁ '' K₁ ∪ ι₂ '' K₂)).map Γ₃.subtype := by
      intro x hx
      have hx' : (⟨x, hx⟩ : P₂.openSubgroup) ∈ Subgroup.closure K₂ := hK₂_gen ▸ Subgroup.mem_top _
      have hm : ι₂ ⟨x, hx⟩ ∈ Subgroup.closure (ι₁ '' K₁ ∪ ι₂ '' K₂) := by
        have : ι₂ ⟨x, hx⟩ ∈ (Subgroup.closure K₂).map ι₂ := Subgroup.mem_map_of_mem _ hx'
        rw [MonoidHom.map_closure] at this
        exact Subgroup.closure_mono Set.subset_union_right this
      exact ⟨ι₂ ⟨x, hx⟩, hm, rfl⟩
    obtain ⟨y, hy, hyg⟩ := sup_le h1 h2 hg
    exact (show y = ⟨g, hg⟩ from Subtype.ext hyg) ▸ hy
  have hk₃_le : k₃ ≤ Γ₃ := inf_le_left.trans (P₁.le.trans le_sup_left)
  let U : Subgroup G := P₁.openSubgroup ⊓ P₂.openSubgroup
  have hU_open : IsOpen (U : Set G) := P₁.isOpen_openSubgroup.inter P₂.isOpen_openSubgroup
  have hk₃_le_U : k₃ ≤ U := inf_le_inf P₁.le P₂.le
  have hU_le_Γ₃ : U ≤ Γ₃ := inf_le_left.trans le_sup_left
  have hN₁ : (P₁.compactSubgroup.subgroupOf U).IsLieQuotientKernel :=
    isLieQuotientKernel_subgroupOf_open P₁ hU_open inf_le_left
  have hN₂ : (P₂.compactSubgroup.subgroupOf U).IsLieQuotientKernel :=
    isLieQuotientKernel_subgroupOf_open P₂ hU_open inf_le_right
  have hN₁₂ : ((P₁.compactSubgroup.subgroupOf U) ⊓
      (P₂.compactSubgroup.subgroupOf U)).IsLieQuotientKernel :=
    TopologicalGroup.Subgroup.IsLieQuotientKernel.inf hN₁ hN₂
  have hinf_eq : (P₁.compactSubgroup.subgroupOf U) ⊓ (P₂.compactSubgroup.subgroupOf U) =
      k₃.subgroupOf U := by
    ext u; rfl
  have hU_lie : TopologicalGroup.IsFiniteDimRealLieGroup (U ⧸ k₃.subgroupOf U) :=
    hN₁₂.isFiniteDimRealLieGroup.of_continuousMulEquiv (continuousMulEquivOfQuotientEq hinf_eq.symm)
  have hΓ₃_lie : TopologicalGroup.IsFiniteDimRealLieGroup (Γ₃ ⧸ k₃.subgroupOf Γ₃) :=
    isFiniteDimRealLieGroup_of_openSubgroup_quotient hk₃_comp hU_open hk₃_le_U hU_le_Γ₃ hU_lie
  exact ⟨⟨k₃, Γ₃, hk₃_comp, hΓ₃_open, hΓ₃_cg, hk₃_le, hΓ₃_lie⟩,
    ⟨le_sup_left, inf_le_left⟩, ⟨le_sup_right, inf_le_right⟩⟩

/-- The poset of structural pairs of a Hausdorff topological abelian group is directed. -/
instance instIsDirected {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] :
    IsDirected (LieStructuralPair G) (· ≤ ·) :=
  ⟨exists_upper_bound⟩

/-! ### Quotient permanence, canonical quotient-of-elementary isomorphism, and cofinality -/

section QuotientPermanence

/-- The kernel subgroup `((k ⊔ P.compactSubgroup) ⊓ P.openSubgroup) / P.compactSubgroup` inside
the elementary abelian Lie group `P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup`. -/
def quotientMapQuotientKernel {G : Type*} [CommGroup G] [TopologicalSpace G]
    (k : Subgroup G) (P : LieStructuralPair G) :
    Subgroup (P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup) :=
  ((k ⊔ P.compactSubgroup).subgroupOf P.openSubgroup).map
    (QuotientGroup.mk' (P.compactSubgroup.subgroupOf P.openSubgroup))

/-- The canonical homomorphism from `P.openSubgroup ⧸ k'` onto `(kΓ' / k) ⧸ (k'k / k)`. -/
def quotientMapQuotientHom {G : Type*} [CommGroup G] [TopologicalSpace G]
    (k : Subgroup G) (P : LieStructuralPair G) :
    (P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup) →*
      (P.openSubgroup.map (QuotientGroup.mk' k)) ⧸
        ((P.compactSubgroup.map (QuotientGroup.mk' k)).subgroupOf
          (P.openSubgroup.map (QuotientGroup.mk' k))) :=
  let q := QuotientGroup.mk' k
  let φ : P.openSubgroup →* (P.openSubgroup.map q) ⧸
      ((P.compactSubgroup.map q).subgroupOf (P.openSubgroup.map q)) :=
    { toFun := fun x ↦ QuotientGroup.mk (⟨q x.1, ⟨x.1, x.2, rfl⟩⟩ : P.openSubgroup.map q)
      map_one' := by
        change QuotientGroup.mk (⟨q 1, _⟩ : P.openSubgroup.map q) = 1
        rw [QuotientGroup.eq_one_iff]
        exact ⟨1, P.compactSubgroup.one_mem, rfl⟩
      map_mul' := fun x y ↦ by
        change QuotientGroup.mk (⟨q (x.1 * y.1), _⟩ : P.openSubgroup.map q) =
          QuotientGroup.mk (⟨q x.1, ⟨x.1, x.2, rfl⟩⟩ : P.openSubgroup.map q) *
            QuotientGroup.mk (⟨q y.1, ⟨y.1, y.2, rfl⟩⟩ : P.openSubgroup.map q)
        rw [← QuotientGroup.mk_mul]
        congr 1 }
  QuotientGroup.lift (P.compactSubgroup.subgroupOf P.openSubgroup) φ fun x hx ↦ by
    change QuotientGroup.mk (⟨q x.1, _⟩ : P.openSubgroup.map q) = 1
    rw [QuotientGroup.eq_one_iff]
    exact ⟨x.1, hx, rfl⟩

lemma continuous_quotientMapQuotientHom {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (k : Subgroup G) (P : LieStructuralPair G) :
    Continuous (quotientMapQuotientHom k P) := by
  have hq : Topology.IsQuotientMap
      (QuotientGroup.mk : P.openSubgroup →
        P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup) :=
    QuotientGroup.isOpenMap_coe.isQuotientMap QuotientGroup.continuous_mk
      QuotientGroup.mk_surjective
  rw [hq.continuous_iff]
  exact QuotientGroup.continuous_mk.comp
    ((QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _)

lemma surjective_quotientMapQuotientHom {G : Type*} [CommGroup G] [TopologicalSpace G]
    (k : Subgroup G) (P : LieStructuralPair G) :
    Function.Surjective (quotientMapQuotientHom k P) := fun y ↦ by
  obtain ⟨⟨z, x, hxΓ, rfl⟩, rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨QuotientGroup.mk ⟨x, hxΓ⟩, rfl⟩

lemma isOpenMap_quotientMapQuotientHom {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (k : Subgroup G) (P : LieStructuralPair G) :
    IsOpenMap (quotientMapQuotientHom k P) := by
  intro U hU
  let q := QuotientGroup.mk' k
  let W : Set P.openSubgroup := (QuotientGroup.mk : P.openSubgroup → _) ⁻¹' U
  have hW_open : IsOpen W := hU.preimage QuotientGroup.continuous_mk
  have hW_G_open : IsOpen ((Subtype.val : P.openSubgroup → G) '' W) :=
    P.isOpen_openSubgroup.isOpenMap_subtype_val W hW_open
  have hqW_open : IsOpen (q '' ((Subtype.val : P.openSubgroup → G) '' W)) :=
    QuotientGroup.isOpenMap_coe _ hW_G_open
  let V : Set (P.openSubgroup.map q) :=
    (Subtype.val : P.openSubgroup.map q → G ⧸ k) ⁻¹'
      (q '' ((Subtype.val : P.openSubgroup → G) '' W))
  have hV_open : IsOpen V := hqW_open.preimage continuous_subtype_val
  have heq : quotientMapQuotientHom k P '' U =
      (QuotientGroup.mk : P.openSubgroup.map q → _) '' V := by
    ext y
    constructor
    · rintro ⟨z, hzU, rfl⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
      refine ⟨⟨q x.1, ⟨x.1, x.2, rfl⟩⟩, ?_, rfl⟩
      exact ⟨x.1, ⟨x, hzU, rfl⟩, rfl⟩
    · rintro ⟨⟨z, hz⟩, ⟨g, ⟨x, hxW, rfl⟩, hgx⟩, rfl⟩
      refine ⟨QuotientGroup.mk x, hxW, ?_⟩
      change QuotientGroup.mk (⟨q x.1, _⟩ : P.openSubgroup.map q) = QuotientGroup.mk ⟨z, hz⟩
      congr 1
      exact Subtype.ext hgx
  rw [heq]
  exact QuotientGroup.isOpenMap_coe _ hV_open

lemma ker_quotientMapQuotientHom {G : Type*} [CommGroup G] [TopologicalSpace G]
    (k : Subgroup G) (P : LieStructuralPair G) :
    (quotientMapQuotientHom k P).ker = quotientMapQuotientKernel k P := by
  ext z
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
  change QuotientGroup.mk (⟨QuotientGroup.mk x.1, _⟩ :
      P.openSubgroup.map (QuotientGroup.mk' k)) = 1 ↔
    QuotientGroup.mk x ∈ quotientMapQuotientKernel k P
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨c, hc, hcx⟩
    have hxc : c⁻¹ * x.1 ∈ k := QuotientGroup.eq.mp hcx
    have hx_sup : x.1 ∈ k ⊔ P.compactSubgroup := by
      have : x.1 = (c⁻¹ * x.1) * c := by rw [mul_comm (c⁻¹ * x.1), mul_inv_cancel_left]
      rw [this]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hxc) (Subgroup.mem_sup_right hc)
    exact ⟨x, hx_sup, rfl⟩
  · rintro ⟨y, hy_sup, hyx⟩
    have hxy : y⁻¹ * x ∈ P.compactSubgroup.subgroupOf P.openSubgroup := QuotientGroup.eq.mp hyx
    have hx_sup : x.1 ∈ k ⊔ P.compactSubgroup := by
      have : x.1 = y.1 * (y⁻¹ * x).1 := by
        change x.1 = y.1 * (y.1⁻¹ * x.1)
        group
      rw [this]
      exact Subgroup.mul_mem _ hy_sup (Subgroup.mem_sup_right hxy)
    rw [Subgroup.mem_sup] at hx_sup
    obtain ⟨a, ha, c, hc, hac⟩ := hx_sup
    refine ⟨c, hc, ?_⟩
    change QuotientGroup.mk (s := k) c = QuotientGroup.mk x.1
    rw [← hac, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff a).mpr ha, one_mul]

/-- The kernel `((k ⊔ k') ⊓ Γ') / k'` is closed in `Γ' ⧸ k'` whenever `k` is closed in `G`. -/
theorem isClosed_quotientMapQuotientKernel {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (k : Subgroup G) (hk : IsClosed (k : Set G))
    (P : LieStructuralPair G) :
    IsClosed (quotientMapQuotientKernel k P :
      Set (P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup)) := by
  have _ : T2Space (G ⧸ k) := inferInstance
  have hk_map_comp : IsCompact (P.compactSubgroup.map (QuotientGroup.mk' k) : Set (G ⧸ k)) :=
    P.isCompact_compactSubgroup.image QuotientGroup.continuous_mk
  have hk_map_closed : IsClosed (((P.compactSubgroup.map (QuotientGroup.mk' k)).subgroupOf
      (P.openSubgroup.map (QuotientGroup.mk' k))) :
        Set (P.openSubgroup.map (QuotientGroup.mk' k))) :=
    hk_map_comp.isClosed.preimage continuous_subtype_val
  have _ : T2Space ((P.openSubgroup.map (QuotientGroup.mk' k)) ⧸
      ((P.compactSubgroup.map (QuotientGroup.mk' k)).subgroupOf
        (P.openSubgroup.map (QuotientGroup.mk' k)))) := inferInstance
  rw [← ker_quotientMapQuotientHom k P]
  have heq : ((quotientMapQuotientHom k P).ker : Set _) =
      (quotientMapQuotientHom k P) ⁻¹' {1} := by
    ext x; simp [MonoidHom.mem_ker]
  exact heq ▸ isClosed_singleton.preimage (continuous_quotientMapQuotientHom k P)

/-- **Canonical quotient-of-elementary isomorphism**: for a subgroup `k ≤ G` and a structural
pair `P = (k', Γ')`, the group `(kΓ' / k) ⧸ (k'k / k)` is topologically isomorphic to the quotient
of the elementary abelian Lie group `Γ' ⧸ k'` by the subgroup `((k ⊔ k') ⊓ Γ') / k'`. -/
noncomputable def quotientMapQuotientEquiv {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (k : Subgroup G) (P : LieStructuralPair G) :
    ((P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup) ⧸
        quotientMapQuotientKernel k P) ≃ₜ*
      ((P.openSubgroup.map (QuotientGroup.mk' k)) ⧸
        ((P.compactSubgroup.map (QuotientGroup.mk' k)).subgroupOf
          (P.openSubgroup.map (QuotientGroup.mk' k)))) :=
  (continuousMulEquivOfQuotientEq (ker_quotientMapQuotientHom k P).symm).trans
    (ContinuousMulEquiv.quotientKerEquivOfSurjective (quotientMapQuotientHom k P)
      ((isOpenMap_quotientMapQuotientHom k P).isStrictMap (continuous_quotientMapQuotientHom k P))
      (surjective_quotientMapQuotientHom k P))

@[simp]
theorem quotientMapQuotientEquiv_apply_mk {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (k : Subgroup G) (P : LieStructuralPair G) (x : P.openSubgroup) :
    quotientMapQuotientEquiv k P
        (QuotientGroup.mk (QuotientGroup.mk x)) =
      QuotientGroup.mk (⟨QuotientGroup.mk x.1, ⟨x.1, x.2, rfl⟩⟩ :
        P.openSubgroup.map (QuotientGroup.mk' k)) := by
  simp only [quotientMapQuotientEquiv, ContinuousMulEquiv.trans_apply]
  change ContinuousMulEquiv.quotientKerEquivOfSurjective (quotientMapQuotientHom k P) _ _
      (QuotientGroup.mk (QuotientGroup.mk x)) = _
  rw [ContinuousMulEquiv.quotientKerEquivOfSurjective_apply_mk]
  rfl

/-- **Quotient permanence**: pushing a structural pair `P = (k', Γ')` on `G` forward along the
quotient by a closed subgroup `k ≤ G` yields a structural pair `(k'k / k, kΓ' / k)` on `G ⧸ k`. -/
def mapQuotient {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    (k : Subgroup G) (hk : IsClosed (k : Set G)) (P : LieStructuralPair G) :
    LieStructuralPair (G ⧸ k) where
  compactSubgroup := P.compactSubgroup.map (QuotientGroup.mk' k)
  openSubgroup := P.openSubgroup.map (QuotientGroup.mk' k)
  isCompact_compactSubgroup := P.isCompact_compactSubgroup.image QuotientGroup.continuous_mk
  isOpen_openSubgroup := QuotientGroup.isOpenMap_coe _ P.isOpen_openSubgroup
  isCompactlyGenerated_openSubgroup := by
    let q := QuotientGroup.mk' k
    let f : P.openSubgroup →* P.openSubgroup.map q :=
      { toFun := fun x ↦ ⟨q x.1, ⟨x.1, x.2, rfl⟩⟩
        map_one' := Subtype.ext (q.map_one)
        map_mul' := fun x y ↦ Subtype.ext (q.map_mul x.1 y.1) }
    have hf_cont : Continuous f :=
      (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _
    have hf_surj : Function.Surjective f := fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩
    exact P.isCompactlyGenerated_openSubgroup.of_surjective hf_cont hf_surj
  le := Subgroup.map_mono P.le
  isFiniteDimRealLieGroup_quotient := by
    have hLieQ : TopologicalGroup.IsFiniteDimRealLieGroup
        ((P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup) ⧸
          quotientMapQuotientKernel k P) :=
      isFiniteDimRealLieGroup_quotient_of_isClosed P.isFiniteDimRealLieGroup_quotient
        (quotientMapQuotientKernel k P) (isClosed_quotientMapQuotientKernel k hk P)
    exact hLieQ.of_continuousMulEquiv (quotientMapQuotientEquiv k P).symm

@[simp]
theorem mapQuotient_compactSubgroup {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (k : Subgroup G) (hk : IsClosed (k : Set G))
    (P : LieStructuralPair G) :
    (P.mapQuotient k hk).compactSubgroup = P.compactSubgroup.map (QuotientGroup.mk' k) :=
  rfl

@[simp]
theorem mapQuotient_openSubgroup {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (k : Subgroup G) (hk : IsClosed (k : Set G))
    (P : LieStructuralPair G) :
    (P.mapQuotient k hk).openSubgroup = P.openSubgroup.map (QuotientGroup.mk' k) :=
  rfl

/-- Pushing structural pairs forward along `G → G ⧸ k` is monotone. -/
theorem mapQuotient_mono {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    (k : Subgroup G) (hk : IsClosed (k : Set G)) :
    Monotone (mapQuotient k hk) := fun _ _ h ↦
  ⟨Subgroup.map_mono h.1, Subgroup.map_mono h.2⟩

/-- **Compact lifting along a quotient of a locally compact group**: every compact subset of
`G ⧸ k` is contained in the image of a compact subset of `G`. -/
private lemma exists_compact_lift_quotient {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (k : Subgroup G)
    (K : Set (G ⧸ k)) (hK : IsCompact K) :
    ∃ C : Set G, IsCompact C ∧ K ⊆ (QuotientGroup.mk : G → G ⧸ k) '' C := by
  have hnbhd : ∀ g : G, ∃ W : Set G, IsCompact W ∧ g ∈ interior W := fun g ↦ by
    obtain ⟨W, hW_comp, hW_nhds⟩ := exists_compact_mem_nhds g
    exact ⟨W, hW_comp, mem_interior_iff_mem_nhds.mpr hW_nhds⟩
  choose W hW_comp hW_int using hnbhd
  have hopen : ∀ g : G, IsOpen ((QuotientGroup.mk : G → G ⧸ k) '' interior (W g)) := fun g ↦
    QuotientGroup.isOpenMap_coe _ isOpen_interior
  have hcov : K ⊆ ⋃ g : G, (QuotientGroup.mk : G → G ⧸ k) '' interior (W g) := fun y _ ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    exact Set.mem_iUnion.mpr ⟨g, g, hW_int g, rfl⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover _ hopen hcov
  refine ⟨⋃ g ∈ s, W g, s.isCompact_biUnion fun g _ ↦ hW_comp g, ?_⟩
  intro y hy
  obtain ⟨g, hgs, x, hx_int, rfl⟩ := Set.mem_iUnion₂.mp (hs hy)
  exact ⟨x, Set.mem_biUnion hgs (interior_subset hx_int), rfl⟩

/-- **Cofinality on `G ⧸ k`**: every structural pair `Q` on `G ⧸ k` is dominated by
`P.mapQuotient k hk` for some structural pair `P` on `G`. -/
theorem exists_le_mapQuotient {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (k : Subgroup G) (hk : IsClosed (k : Set G)) (Q : LieStructuralPair (G ⧸ k)) :
    ∃ P : LieStructuralPair G, Q ≤ P.mapQuotient k hk := by
  obtain ⟨KQ, hKQ_comp, hKQ_gen⟩ := Q.isCompactlyGenerated_openSubgroup
  have hKbar_comp : IsCompact ((Subtype.val : Q.openSubgroup → G ⧸ k) '' KQ) :=
    hKQ_comp.image continuous_subtype_val
  obtain ⟨C, hC_comp, hC_lift⟩ :=
    exists_compact_lift_quotient k ((Subtype.val : Q.openSubgroup → G ⧸ k) '' KQ) hKbar_comp
  obtain ⟨V, hV_nhds, hV_sub⟩ := Q.exists_nhds_one_subgroup_le_compactSubgroup
  let U : Set G := (QuotientGroup.mk : G → G ⧸ k) ⁻¹' V
  have hU_nhds : U ∈ 𝓝 (1 : G) :=
    QuotientGroup.continuous_mk.continuousAt.preimage_mem_nhds (by simpa using hV_nhds)
  obtain ⟨P, hC_sub, hkP_sub⟩ := exists_structuralPair_containing C hC_comp U hU_nhds
  refine ⟨P, ?_, ?_⟩
  · intro y hyQ
    have hy' : (⟨y, hyQ⟩ : Q.openSubgroup) ∈ Subgroup.closure KQ := hKQ_gen ▸ Subgroup.mem_top _
    have hmap : y ∈ (Subgroup.closure KQ).map Q.openSubgroup.subtype :=
      Subgroup.mem_map_of_mem _ hy'
    rw [MonoidHom.map_closure] at hmap
    have hle : Subgroup.closure ((Subtype.val : Q.openSubgroup → G ⧸ k) '' KQ) ≤
        P.openSubgroup.map (QuotientGroup.mk' k) := by
      rw [Subgroup.closure_le]
      intro z hz
      obtain ⟨c, hcC, rfl⟩ := hC_lift hz
      exact ⟨c, hC_sub hcC, rfl⟩
    exact hle hmap
  · refine hV_sub (P.compactSubgroup.map (QuotientGroup.mk' k)) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hkP_sub hx

end QuotientPermanence

/-! ### Countable cofinal chains for second-countable groups -/

/-- **Countable cofinal chain**: when `G` is second-countable, `LieStructuralPair G` admits a
monotone cofinal sequence `P : ℕ → LieStructuralPair G`. -/
theorem exists_cofinal_nat_chain {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] :
    ∃ P : ℕ → LieStructuralPair G, Monotone P ∧ ∀ Q : LieStructuralPair G, ∃ n : ℕ, Q ≤ P n := by
  let E : CompactExhaustion G := CompactExhaustion.choice G
  obtain ⟨U, hU_basis⟩ := (𝓝 (1 : G)).exists_antitone_basis
  have hstep : ∀ n : ℕ, ∃ P₀ : LieStructuralPair G,
      E n ⊆ (P₀.openSubgroup : Set G) ∧ (P₀.compactSubgroup : Set G) ⊆ U n := fun n ↦
    exists_structuralPair_containing (E n) (E.isCompact n) (U n) (hU_basis.mem n)
  choose P₀ hP₀_open hP₀_comp using hstep
  let next : LieStructuralPair G → LieStructuralPair G → LieStructuralPair G := fun A B ↦
    (exists_upper_bound A B).choose
  have hnext_left : ∀ A B, A ≤ next A B := fun A B ↦ (exists_upper_bound A B).choose_spec.1
  have hnext_right : ∀ A B, B ≤ next A B := fun A B ↦ (exists_upper_bound A B).choose_spec.2
  let P : ℕ → LieStructuralPair G := Nat.rec (P₀ 0) fun n acc ↦ next acc (P₀ (n + 1))
  have hP_mono : Monotone P := monotone_nat_of_le_succ fun n ↦ hnext_left (P n) (P₀ (n + 1))
  have hP₀_le : ∀ n : ℕ, P₀ n ≤ P n := fun n ↦ by
    cases n with
    | zero => exact le_rfl
    | succ n => exact hnext_right (P n) (P₀ (n + 1))
  refine ⟨P, hP_mono, fun Q ↦ ?_⟩
  obtain ⟨KQ, hKQ_comp, hKQ_gen⟩ := Q.isCompactlyGenerated_openSubgroup
  have hCQ_comp : IsCompact ((Subtype.val : Q.openSubgroup → G) '' KQ) :=
    hKQ_comp.image continuous_subtype_val
  obtain ⟨n₁, hn₁⟩ := E.exists_superset_of_isCompact hCQ_comp
  obtain ⟨V, hV_nhds, hV_sub⟩ := Q.exists_nhds_one_subgroup_le_compactSubgroup
  obtain ⟨n₂, hn₂⟩ := hU_basis.mem_iff.mp hV_nhds
  let n : ℕ := max n₁ n₂
  refine ⟨n, ?_, ?_⟩
  · intro g hgQ
    have hg' : (⟨g, hgQ⟩ : Q.openSubgroup) ∈ Subgroup.closure KQ := hKQ_gen ▸ Subgroup.mem_top _
    have hmap : g ∈ (Subgroup.closure KQ).map Q.openSubgroup.subtype :=
      Subgroup.mem_map_of_mem _ hg'
    rw [MonoidHom.map_closure] at hmap
    have hle : Subgroup.closure ((Subtype.val : Q.openSubgroup → G) '' KQ) ≤
        (P n).openSubgroup := by
      rw [Subgroup.closure_le]
      intro x hx
      exact (hP₀_le n).1 (hP₀_open n (E.subset (le_max_left n₁ n₂) (hn₁ hx)))
    exact hle hmap
  · refine hV_sub (P n).compactSubgroup ?_
    intro x hx
    exact hn₂ (hU_basis.antitone (le_max_right n₁ n₂) (hP₀_comp n ((hP₀_le n).2 hx)))

end LieStructuralPair

end SchwartzBruhat
