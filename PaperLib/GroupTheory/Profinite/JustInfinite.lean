module

public import PaperLib.GroupTheory.Profinite.InverseLimit
public import Mathlib.Topology.Instances.ZMod

import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Topology.Algebra.Group.Profinite.Limit

/-!
# Just Infinite and Hereditarily Just Infinite Profinite Groups

A profinite group $G$ is **just infinite** (`ProfiniteGrp.IsJustInfinite`) if it is infinite and
every nontrivial closed normal subgroup $N \trianglelefteq G$ is open (equivalently, has finite
index). It is **hereditarily just infinite** (`ProfiniteGrp.IsHereditarilyJustInfinite`) if it is
just infinite and every open subgroup $U \le G$ is also just infinite.

This module develops:

1. **Predicates and finite-index equivalence**: `ProfiniteGrp.IsJustInfinite` and
   `ProfiniteGrp.IsHereditarilyJustInfinite` as canonical `Prop` classes with unfolding and
   characterization lemmas (`isJustInfinite_def`, `isJustInfinite_iff`,
   `isJustInfinite_iff_finiteIndex`, `isHereditarilyJustInfinite_def`,
   `isHereditarilyJustInfinite_iff`, `IsHereditarilyJustInfinite.isJustInfinite_openSubgroup`).
2. **Invariance under topological group isomorphisms**: transfer along `ContinuousMulEquiv`
   (`IsJustInfinite.of_continuousMulEquiv`, `ContinuousMulEquiv.isJustInfinite_iff`,
   `IsHereditarilyJustInfinite.of_continuousMulEquiv`,
   `ContinuousMulEquiv.isHereditarilyJustInfinite_iff`).
3. **The Wilson–Reid chain criterion** (Wilson, *Profinite Groups*, 1998; Reid,
   `arXiv:1106.4423`): a just infinite profinite group admitting a cofinal family (or decreasing
   chain with trivial intersection) of open normal subgroups that are centerless and just infinite
   is hereditarily just infinite (`isHereditarilyJustInfinite_of_cofinal_normal`,
   `isHereditarilyJustInfinite_of_chain`).
4. **Nontrivial positive and negative witnesses**: the $2$-adic limit `twoAdicSeq.Limit` is both
   just infinite and hereditarily just infinite (`isJustInfinite_twoAdicSeq_limit`,
   `isHereditarilyJustInfinite_twoAdicSeq_limit`), whereas no finite topological group is just
   infinite (`not_isJustInfinite_of_finite`, `not_isJustInfinite_zmodTwo`) and the infinite
   profinite group `ℕ → Multiplicative (ZMod 2)` is not just infinite
   (`not_isJustInfinite_nat_fun_zmodTwo`).

## Main declarations

* `ProfiniteGrp.IsJustInfinite`, `ProfiniteGrp.isJustInfinite_def`,
  `ProfiniteGrp.isJustInfinite_iff`,
  `ProfiniteGrp.IsJustInfinite.finiteIndex_of_normal_of_isClosed_of_ne_bot`,
  `ProfiniteGrp.isJustInfinite_iff_finiteIndex`
* `ProfiniteGrp.IsHereditarilyJustInfinite`, `ProfiniteGrp.isHereditarilyJustInfinite_def`,
  `ProfiniteGrp.isHereditarilyJustInfinite_iff`,
  `ProfiniteGrp.IsHereditarilyJustInfinite.isJustInfinite_openSubgroup`
* `ProfiniteGrp.IsJustInfinite.of_continuousMulEquiv`,
  `ContinuousMulEquiv.isJustInfinite_iff`,
  `ProfiniteGrp.IsHereditarilyJustInfinite.of_continuousMulEquiv`,
  `ContinuousMulEquiv.isHereditarilyJustInfinite_iff`
* `ProfiniteGrp.isHereditarilyJustInfinite_of_cofinal_normal`,
  `ProfiniteGrp.isHereditarilyJustInfinite_of_chain`
* `ProfiniteGrp.isJustInfinite_twoAdicSeq_limit`,
  `ProfiniteGrp.isHereditarilyJustInfinite_twoAdicSeq_limit`,
  `ProfiniteGrp.not_isJustInfinite_of_finite`,
  `ProfiniteGrp.not_isJustInfinite_zmodTwo`,
  `ProfiniteGrp.not_isJustInfinite_nat_fun_zmodTwo`
-/

@[expose] public section

open Filter Topology

namespace ProfiniteGrp

/-! ### 1. Just Infinite and Hereditarily Just Infinite Profinite Groups -/

/-- A topological group `G` is a **just infinite profinite group** if it is a profinite
(compact, totally disconnected topological) group, is infinite, and every nontrivial closed normal
subgroup of `G` is open. -/
class IsJustInfinite (G : Type*) [Group G] [TopologicalSpace G] : Prop where
  /-- A just infinite profinite group is a topological group. -/
  isTopologicalGroup : IsTopologicalGroup G
  /-- A just infinite profinite group is compact. -/
  compactSpace : CompactSpace G
  /-- A just infinite profinite group is totally disconnected. -/
  totallyDisconnectedSpace : TotallyDisconnectedSpace G
  /-- A just infinite profinite group is infinite. -/
  infinite : Infinite G
  /-- Every nontrivial closed normal subgroup of `G` is open. -/
  isOpen_of_normal_of_isClosed_of_ne_bot :
    ∀ (N : Subgroup G), N.Normal → IsClosed (N : Set G) → N ≠ ⊥ → IsOpen (N : Set G)

/-- A topological group `G` is a **hereditarily just infinite profinite group** if it is a just
infinite profinite group and every open subgroup of `G` is also a just infinite profinite
group. -/
class IsHereditarilyJustInfinite (G : Type*) [Group G] [TopologicalSpace G] : Prop extends
    IsJustInfinite G where
  /-- Every open subgroup of `G` is a just infinite profinite group. -/
  isJustInfinite_of_isOpen : ∀ (U : Subgroup G), IsOpen (U : Set G) → IsJustInfinite U

section Basic

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Propositional equality unfolding `ProfiniteGrp.IsJustInfinite`. -/
theorem isJustInfinite_def :
    IsJustInfinite G =
      (IsTopologicalGroup G ∧ CompactSpace G ∧ TotallyDisconnectedSpace G ∧ Infinite G ∧
        ∀ (N : Subgroup G), N.Normal → IsClosed (N : Set G) → N ≠ ⊥ → IsOpen (N : Set G)) :=
  propext
    ⟨fun h ↦ ⟨h.isTopologicalGroup, h.compactSpace, h.totallyDisconnectedSpace, h.infinite,
        h.isOpen_of_normal_of_isClosed_of_ne_bot⟩,
      fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- `G` is a just infinite profinite group if and only if it is an infinite profinite group in
which every nontrivial closed normal subgroup is open. -/
@[simp, grind =]
theorem isJustInfinite_iff :
    IsJustInfinite G ↔
      IsTopologicalGroup G ∧ CompactSpace G ∧ TotallyDisconnectedSpace G ∧ Infinite G ∧
        ∀ (N : Subgroup G), N.Normal → IsClosed (N : Set G) → N ≠ ⊥ → IsOpen (N : Set G) :=
  ⟨fun h ↦ ⟨h.isTopologicalGroup, h.compactSpace, h.totallyDisconnectedSpace, h.infinite,
      h.isOpen_of_normal_of_isClosed_of_ne_bot⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- In a just infinite profinite group `G`, every nontrivial closed normal subgroup has finite
index. -/
theorem IsJustInfinite.finiteIndex_of_normal_of_isClosed_of_ne_bot (hG : IsJustInfinite G)
    {N : Subgroup G} (hN : N.Normal) (hN_closed : IsClosed (N : Set G)) (hN_ne : N ≠ ⊥) :
    N.FiniteIndex := by
  let _ : IsTopologicalGroup G := hG.isTopologicalGroup
  let _ : CompactSpace G := hG.compactSpace
  have hN_open : IsOpen (N : Set G) :=
    hG.isOpen_of_normal_of_isClosed_of_ne_bot N hN hN_closed hN_ne
  have _ : Finite (G ⧸ N) := N.quotient_finite_of_isOpen hN_open
  exact Subgroup.finiteIndex_of_finite_quotient

/-- A topological group `G` is a just infinite profinite group if and only if it is an infinite
profinite group in which every nontrivial closed normal subgroup has finite index. -/
theorem isJustInfinite_iff_finiteIndex :
    IsJustInfinite G ↔
      IsTopologicalGroup G ∧ CompactSpace G ∧ TotallyDisconnectedSpace G ∧ Infinite G ∧
        ∀ (N : Subgroup G), N.Normal → IsClosed (N : Set G) → N ≠ ⊥ → N.FiniteIndex := by
  refine ⟨fun hG ↦ ⟨hG.isTopologicalGroup, hG.compactSpace, hG.totallyDisconnectedSpace,
      hG.infinite, fun N hN hN_closed hN_ne ↦
        hG.finiteIndex_of_normal_of_isClosed_of_ne_bot hN hN_closed hN_ne⟩,
    fun ⟨htop, hcomp, htd, hinf, hfin⟩ ↦
      ⟨htop, hcomp, htd, hinf, fun N hN hN_closed hN_ne ↦ by
        let _ : N.FiniteIndex := hfin N hN hN_closed hN_ne
        exact N.isOpen_of_isClosed_of_finiteIndex hN_closed⟩⟩

/-- Propositional equality unfolding `ProfiniteGrp.IsHereditarilyJustInfinite`. -/
theorem isHereditarilyJustInfinite_def :
    IsHereditarilyJustInfinite G =
      (IsJustInfinite G ∧ ∀ (U : Subgroup G), IsOpen (U : Set G) → IsJustInfinite U) :=
  propext ⟨fun h ↦ ⟨h.toIsJustInfinite, h.isJustInfinite_of_isOpen⟩, fun ⟨_, h2⟩ ↦ ⟨h2⟩⟩

/-- `G` is a hereditarily just infinite profinite group if and only if it is a just infinite
profinite group all of whose open subgroups are just infinite. -/
@[simp, grind =]
theorem isHereditarilyJustInfinite_iff :
    IsHereditarilyJustInfinite G ↔
      IsJustInfinite G ∧ ∀ (U : Subgroup G), IsOpen (U : Set G) → IsJustInfinite U :=
  ⟨fun h ↦ ⟨h.toIsJustInfinite, h.isJustInfinite_of_isOpen⟩, fun ⟨_, h2⟩ ↦ ⟨h2⟩⟩

/-- Every `OpenSubgroup G` of a hereditarily just infinite profinite group is just infinite. -/
theorem IsHereditarilyJustInfinite.isJustInfinite_openSubgroup (hG : IsHereditarilyJustInfinite G)
    (U : OpenSubgroup G) : IsJustInfinite U :=
  hG.isJustInfinite_of_isOpen U.toSubgroup U.isOpen

end Basic

/-! ### 2. Invariance under Topological Group Isomorphisms -/

section ContinuousMulEquiv

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

/-- `ProfiniteGrp.IsJustInfinite` transfers forward along a topological group isomorphism. -/
theorem IsJustInfinite.of_continuousMulEquiv (e : G ≃ₜ* H) (hG : IsJustInfinite G) :
    IsJustInfinite H := by
  let _ : IsTopologicalGroup G := hG.isTopologicalGroup
  let _ : CompactSpace G := hG.compactSpace
  let _ : TotallyDisconnectedSpace G := hG.totallyDisconnectedSpace
  have htopH : IsTopologicalGroup H :=
    e.symm.toHomeomorph.isInducing.isTopologicalGroup e.symm.toMulEquiv.toMonoidHom
  have hcompH : CompactSpace H := e.toHomeomorph.compactSpace
  have htdH : TotallyDisconnectedSpace H := by
    have hrange : IsTotallyDisconnected (Set.range (e.toHomeomorph : G → H)) :=
      e.toHomeomorph.isEmbedding.isTotallyDisconnected_range.mpr inferInstance
    rw [e.toHomeomorph.surjective.range_eq] at hrange
    exact ⟨hrange⟩
  have hinfH : Infinite H := e.toEquiv.infinite_iff.mp hG.infinite
  refine ⟨htopH, hcompH, htdH, hinfH, fun N hN hN_closed hN_ne ↦ ?_⟩
  let M : Subgroup G := N.comap e.toMulEquiv.toMonoidHom
  have hM_norm : M.Normal := hN.comap e.toMulEquiv.toMonoidHom
  have hM_closed : IsClosed (M : Set G) := hN_closed.preimage e.continuous
  have hM_ne : M ≠ ⊥ := by
    intro hbot
    apply hN_ne
    rw [eq_bot_iff]
    intro y hy
    have hmem : e.symm y ∈ M := by
      change e (e.symm y) ∈ N
      simpa using hy
    rw [hbot, Subgroup.mem_bot] at hmem
    have hy1 : y = 1 := by simpa using congrArg e hmem
    exact Subgroup.mem_bot.mpr hy1
  have hM_open : IsOpen (M : Set G) :=
    hG.isOpen_of_normal_of_isClosed_of_ne_bot M hM_norm hM_closed hM_ne
  have hpre : e.symm ⁻¹' (M : Set G) = (N : Set H) := by
    ext y
    change e (e.symm y) ∈ N ↔ y ∈ N
    rw [e.apply_symm_apply]
  rw [← hpre]
  exact hM_open.preimage e.symm.continuous

/-- `ProfiniteGrp.IsHereditarilyJustInfinite` transfers forward along a topological group
isomorphism. -/
theorem IsHereditarilyJustInfinite.of_continuousMulEquiv (e : G ≃ₜ* H)
    (hG : IsHereditarilyJustInfinite G) : IsHereditarilyJustInfinite H := by
  have hH : IsJustInfinite H := hG.toIsJustInfinite.of_continuousMulEquiv e
  refine ⟨fun U hU_open ↦ ?_⟩
  let V : Subgroup G := U.comap e.toMulEquiv.toMonoidHom
  have hV_open : IsOpen (V : Set G) := hU_open.preimage e.continuous
  have hV_ji : IsJustInfinite V := hG.isJustInfinite_of_isOpen V hV_open
  have hmap : V.map e.toMulEquiv.toMonoidHom = U :=
    Subgroup.map_comap_eq_self (by simp)
  let eVU : V ≃ₜ* U :=
    (e.subgroupMap V).trans
      { toMulEquiv := MulEquiv.subgroupCongr hmap
        continuous_toFun := continuous_subtype_val.subtype_mk _
        continuous_invFun := continuous_subtype_val.subtype_mk _ }
  exact hV_ji.of_continuousMulEquiv eVU

end ContinuousMulEquiv

end ProfiniteGrp

namespace ContinuousMulEquiv

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

/-- `ProfiniteGrp.IsJustInfinite` is invariant under topological group isomorphism. -/
theorem isJustInfinite_iff (e : G ≃ₜ* H) :
    ProfiniteGrp.IsJustInfinite G ↔ ProfiniteGrp.IsJustInfinite H :=
  ⟨ProfiniteGrp.IsJustInfinite.of_continuousMulEquiv e,
    ProfiniteGrp.IsJustInfinite.of_continuousMulEquiv e.symm⟩

/-- `ProfiniteGrp.IsHereditarilyJustInfinite` is invariant under topological group isomorphism. -/
theorem isHereditarilyJustInfinite_iff (e : G ≃ₜ* H) :
    ProfiniteGrp.IsHereditarilyJustInfinite G ↔ ProfiniteGrp.IsHereditarilyJustInfinite H :=
  ⟨ProfiniteGrp.IsHereditarilyJustInfinite.of_continuousMulEquiv e,
    ProfiniteGrp.IsHereditarilyJustInfinite.of_continuousMulEquiv e.symm⟩

end ContinuousMulEquiv

namespace ProfiniteGrp

/-! ### 3. The Wilson–Reid Chain Criterion -/

section WilsonReid

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- **Wilson–Reid criterion (cofinal form)**: let `G` be a just infinite profinite group admitting
a family `N : ι → Subgroup G` of open normal subgroups that is cofinal among open subgroups of `G`.
If every `N i` is just infinite and has trivial center `Subgroup.center (N i) = ⊥`, then `G` is
hereditarily just infinite. -/
theorem isHereditarilyJustInfinite_of_cofinal_normal {ι : Type*} (hG : IsJustInfinite G)
    (N : ι → Subgroup G) (hN_norm : ∀ i, (N i).Normal) (hN_open : ∀ i, IsOpen (N i : Set G))
    (hcofinal : ∀ (U : Subgroup G), IsOpen (U : Set G) → ∃ i, N i ≤ U)
    (hN_ji : ∀ i, IsJustInfinite (N i)) (hN_center : ∀ i, Subgroup.center (N i) = ⊥) :
    IsHereditarilyJustInfinite G := by
  let _ : IsTopologicalGroup G := hG.isTopologicalGroup
  let _ : CompactSpace G := hG.compactSpace
  let _ : TotallyDisconnectedSpace G := hG.totallyDisconnectedSpace
  refine ⟨fun U hU_open ↦ ?_⟩
  have hU_closed : IsClosed (U : Set G) := U.isClosed_of_isOpen hU_open
  have hU_comp : CompactSpace U := isCompact_iff_compactSpace.mp hU_closed.isCompact
  have hU_td : TotallyDisconnectedSpace U := inferInstance
  obtain ⟨i, hNiU⟩ := hcofinal U hU_open
  have hU_inf : Infinite U := by
    let _ : Infinite (N i) := (hN_ji i).infinite
    exact Infinite.of_injective (Subgroup.inclusion hNiU) (Subgroup.inclusion_injective hNiU)
  refine ⟨inferInstance, hU_comp, hU_td, hU_inf, fun K hK_norm hK_closed hK_ne ↦ ?_⟩
  let incl : N i →* U := Subgroup.inclusion hNiU
  have hincl_cont : Continuous incl := continuous_subtype_val.subtype_mk _
  let L : Subgroup (N i) := K.comap incl
  by_cases hL_ne : L ≠ ⊥
  · -- Case 1: `K ∩ N i` is nontrivial, so it is open in `N i`, hence in `U`, forcing `K` open.
    have hL_norm : L.Normal := hK_norm.comap incl
    have hL_closed : IsClosed (L : Set (N i)) := hK_closed.preimage hincl_cont
    have hL_open : IsOpen (L : Set (N i)) :=
      (hN_ji i).isOpen_of_normal_of_isClosed_of_ne_bot L hL_norm hL_closed hL_ne
    have hL_open_G : IsOpen ((L.map (N i).subtype : Subgroup G) : Set G) := by
      have hset : ((L.map (N i).subtype : Subgroup G) : Set G) = Subtype.val '' (L : Set (N i)) :=
        rfl
      rw [hset]
      exact (hN_open i).isOpenMap_subtype_val _ hL_open
    have hL_open_U : IsOpen ((L.map incl : Subgroup U) : Set U) := by
      have hpre : (Subtype.val : U → G) ⁻¹' ((L.map (N i).subtype : Subgroup G) : Set G) =
          ((L.map incl : Subgroup U) : Set U) := by
        ext u
        constructor
        · rintro ⟨x, hx, hxu⟩
          exact ⟨x, hx, Subtype.ext hxu⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x, hx, rfl⟩
      rw [← hpre]
      exact hL_open_G.preimage continuous_subtype_val
    exact Subgroup.isOpen_mono (Subgroup.map_comap_le incl K) hL_open_U
  · -- Case 2: `K ∩ N i = ⊥`, so `K` centralizes `N i`; then `C_G(N i)` is open and forces
    -- `{1} = Z(N i)` open in the infinite compact group `N i`, a contradiction.
    push Not at hL_ne
    let KG : Subgroup G := K.map U.subtype
    let C : Subgroup G := Subgroup.centralizer (N i : Set G)
    have hKG_le_C : KG ≤ C := by
      rintro g ⟨k, hk, rfl⟩
      rw [Subgroup.mem_centralizer_iff]
      intro n hn
      have hcomm_U : (⟨n, hNiU hn⟩ : U) * k * (⟨n, hNiU hn⟩ : U)⁻¹ * k⁻¹ ∈ K := by
        have h1 : (⟨n, hNiU hn⟩ : U) * k * (⟨n, hNiU hn⟩ : U)⁻¹ ∈ K :=
          hK_norm.conj_mem k hk ⟨n, hNiU hn⟩
        exact K.mul_mem h1 (K.inv_mem hk)
      have hcomm_Ni : n * k.1 * n⁻¹ * k.1⁻¹ ∈ N i := by
        have h1 : k.1 * n⁻¹ * k.1⁻¹ ∈ N i := (hN_norm i).conj_mem n⁻¹ ((N i).inv_mem hn) k.1
        have h2 : n * (k.1 * n⁻¹ * k.1⁻¹) ∈ N i := (N i).mul_mem hn h1
        simpa [mul_assoc] using h2
      have hmemL : (⟨n * k.1 * n⁻¹ * k.1⁻¹, hcomm_Ni⟩ : N i) ∈ L := by
        change (⟨n * k.1 * n⁻¹ * k.1⁻¹, hNiU hcomm_Ni⟩ : U) ∈ K
        exact hcomm_U
      rw [hL_ne, Subgroup.mem_bot] at hmemL
      have hval : n * k.1 * n⁻¹ * k.1⁻¹ = 1 := congrArg Subtype.val hmemL
      have hnk : n * k.1 = k.1 * n := by
        have h1 : n * k.1 * (k.1 * n)⁻¹ = 1 := by simpa [mul_assoc] using hval
        exact mul_inv_eq_one.mp h1
      exact hnk
    have hC_ne : C ≠ ⊥ := by
      intro hC_bot
      apply hK_ne
      rw [eq_bot_iff]
      intro k hk
      have hkC : (k : G) ∈ C := hKG_le_C ⟨k, hk, rfl⟩
      rw [hC_bot, Subgroup.mem_bot] at hkC
      exact Subgroup.mem_bot.mpr (Subtype.ext hkC)
    have hC_norm : C.Normal :=
      @Subgroup.normal_centralizer G _ (N i) (hN_norm i)
    have hC_closed : IsClosed (C : Set G) := Set.isClosed_centralizer (N i : Set G)
    have hC_open : IsOpen (C : Set G) :=
      hG.isOpen_of_normal_of_isClosed_of_ne_bot C hC_norm hC_closed hC_ne
    have hZ_eq : C.comap (N i).subtype = Subgroup.center (N i) := by
      ext x
      simp only [Subgroup.mem_comap, Subgroup.coe_subtype, C, Subgroup.mem_centralizer_iff,
        Subgroup.mem_center_iff]
      constructor
      · intro hx y
        exact Subtype.ext (hx y.1 y.2)
      · intro hx g hg
        exact congrArg Subtype.val (hx ⟨g, hg⟩)
    have hbot_open : IsOpen (({1} : Set (N i))) := by
      have hopen_comap : IsOpen ((C.comap (N i).subtype : Subgroup (N i)) : Set (N i)) :=
        hC_open.preimage continuous_subtype_val
      rw [hZ_eq, hN_center i, Subgroup.coe_bot] at hopen_comap
      exact hopen_comap
    let _ : IsTopologicalGroup (N i) := (hN_ji i).isTopologicalGroup
    let _ : CompactSpace (N i) := (hN_ji i).compactSpace
    let _ : Infinite (N i) := (hN_ji i).infinite
    have hdisc : DiscreteTopology (N i) := by
      rw [discreteTopology_iff_isOpen_singleton]
      intro x
      have hpre : (fun y : N i ↦ x⁻¹ * y) ⁻¹' ({1} : Set (N i)) = {x} := by
        ext y
        simp [eq_comm]
      rw [← hpre]
      exact hbot_open.preimage (continuous_const.mul continuous_id)
    have hfin : Finite (N i) := finite_of_compact_of_discrete
    exact (not_finite (N i)).elim

/-- **Wilson–Reid chain criterion**: let `G` be a just infinite profinite group admitting an
antitone sequence `N : ℕ → Subgroup G` of open normal subgroups with trivial intersection
`⨅ k, N k = ⊥`. If every `N k` is just infinite and has trivial center
`Subgroup.center (N k) = ⊥`, then `G` is hereditarily just infinite. -/
theorem isHereditarilyJustInfinite_of_chain (hG : IsJustInfinite G) (N : ℕ → Subgroup G)
    (hanti : Antitone N) (hN_norm : ∀ k, (N k).Normal) (hN_open : ∀ k, IsOpen (N k : Set G))
    (hinf : (⨅ k, N k) = ⊥) (hN_ji : ∀ k, IsJustInfinite (N k))
    (hN_center : ∀ k, Subgroup.center (N k) = ⊥) :
    IsHereditarilyJustInfinite G := by
  let _ : IsTopologicalGroup G := hG.isTopologicalGroup
  let _ : CompactSpace G := hG.compactSpace
  have hbasis : (𝓝 (1 : G)).HasAntitoneBasis fun k ↦ (N k : Set G) :=
    TauCeti.hasAntitoneBasis_nhds_one_of_iInf_eq_bot hanti hN_open hinf
  refine isHereditarilyJustInfinite_of_cofinal_normal hG N hN_norm hN_open ?_ hN_ji hN_center
  intro U hU_open
  obtain ⟨k, hk⟩ := hbasis.mem_iff.mp (hU_open.mem_nhds U.one_mem)
  exact ⟨k, hk⟩

end WilsonReid

/-! ### 4. Positive and Negative Witnesses -/

section Witnesses

private lemma nat_exists_twoPow_mul_odd {k : ℕ} (hk : 0 < k) :
    ∃ v q : ℕ, k = 2 ^ v * q ∧ ¬ 2 ∣ q := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h2 : 2 ∣ n
    · obtain ⟨m, rfl⟩ := h2
      have hm_pos : 0 < m := by omega
      have hm_lt : m < 2 * m := by omega
      obtain ⟨v, q, hmq, hodd⟩ := ih m hm_lt hm_pos
      exact ⟨v + 1, q, by rw [hmq, pow_succ]; ring, hodd⟩
    · exact ⟨0, n, by simp, h2⟩

private lemma zmod_twoPow_addSubgroup_eq_range_pow (m : ℕ) (H : AddSubgroup (ZMod (2 ^ m))) :
    ∃ r ≤ m, ∀ x : ZMod (2 ^ m), x ∈ H ↔ ∃ y : ZMod (2 ^ m), (2 ^ r : ℕ) • y = x := by
  classical
  have _ : NeZero (2 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  have h1 : ∃ r ≤ m, ((2 ^ r : ℕ) : ZMod (2 ^ m)) ∈ H :=
    ⟨m, le_rfl, by rw [ZMod.natCast_self]; exact H.zero_mem⟩
  let r := Nat.find h1
  have hr_spec := Nat.find_spec h1
  have hr_le : r ≤ m := hr_spec.1
  have hr_mem : ((2 ^ r : ℕ) : ZMod (2 ^ m)) ∈ H := hr_spec.2
  refine ⟨r, hr_le, fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · by_cases hx0 : x = 0
    · exact ⟨0, by simp [hx0]⟩
    · let k : ℕ := x.val
      have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ hx0 <| by
        simpa [k, ZMod.val_eq_zero] using h0
      have hk_lt : k < 2 ^ m := ZMod.val_lt x
      obtain ⟨v, q, hq, hodd⟩ := nat_exists_twoPow_mul_odd hk_pos
      have hv_lt : v < m := by
        by_contra hge
        push Not at hge
        have h2le : 2 ^ m ≤ 2 ^ v := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge
        have hq_pos : 0 < q := by
          by_contra hq0
          have : q = 0 := by omega
          rw [this, mul_zero] at hq
          omega
        have : 2 ^ v ≤ k := by rw [hq]; exact Nat.le_mul_of_pos_right _ hq_pos
        omega
      have hcop : Nat.Coprime q (2 ^ m) := by
        refine Nat.Coprime.pow_right m ?_
        exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd |>.symm
      obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, (q : ℤ) * a + (2 ^ m : ℤ) * b = 1 :=
        ⟨Nat.gcdA q (2 ^ m), Nat.gcdB q (2 ^ m), by
          have := Nat.gcd_eq_gcd_ab q (2 ^ m)
          rw [hcop.gcd_eq_one] at this
          simpa [Nat.cast_pow, Nat.cast_ofNat] using this.symm⟩
      have h2v_mem : ((2 ^ v : ℕ) : ZMod (2 ^ m)) ∈ H := by
        have hcast : (a : ZMod (2 ^ m)) * x = ((2 ^ v : ℕ) : ZMod (2 ^ m)) := by
          have hxk : x = (k : ZMod (2 ^ m)) := (ZMod.natCast_zmod_val x).symm
          have hqa : (q : ZMod (2 ^ m)) * (a : ZMod (2 ^ m)) = 1 := by
            have h0 := congrArg (Int.cast (R := ZMod (2 ^ m))) hab
            simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_pow,
              Int.cast_ofNat, Int.cast_one] at h0
            have hpow : ((2 : ZMod (2 ^ m)) ^ m) = 0 := by
              have hcast2 : ((2 ^ m : ℕ) : ZMod (2 ^ m)) = 0 := ZMod.natCast_self (2 ^ m)
              rw [Nat.cast_pow, Nat.cast_ofNat] at hcast2
              exact hcast2
            rw [hpow, zero_mul, add_zero] at h0
            exact h0
          rw [hxk, hq, Nat.cast_mul]
          calc (a : ZMod (2 ^ m)) * (((2 ^ v : ℕ) : ZMod (2 ^ m)) * (q : ZMod (2 ^ m)))
              = ((2 ^ v : ℕ) : ZMod (2 ^ m)) * ((q : ZMod (2 ^ m)) * (a : ZMod (2 ^ m))) := by ring
            _ = ((2 ^ v : ℕ) : ZMod (2 ^ m)) := by rw [hqa, mul_one]
        have hzsmul : a • x = (a : ZMod (2 ^ m)) * x := by simp
        rw [← hcast, ← hzsmul]
        exact H.zsmul_mem hx a
      have hr_le_v : r ≤ v := Nat.find_min' h1 ⟨hv_lt.le, h2v_mem⟩
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hr_le_v
      refine ⟨((2 ^ d * q : ℕ) : ZMod (2 ^ m)), ?_⟩
      have hxk : x = (k : ZMod (2 ^ m)) := (ZMod.natCast_zmod_val x).symm
      rw [nsmul_eq_mul, hxk, hq, hd, pow_add]
      push_cast
      ring
  · rintro ⟨y, rfl⟩
    have hmul : (2 ^ r : ℕ) • y = y.val • ((2 ^ r : ℕ) : ZMod (2 ^ m)) := by
      rw [nsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
    rw [hmul]
    exact H.nsmul_mem hr_mem y.val

private lemma twoAdicSeq_bondingHom_toAdd {a b : ℕ} (hab : a ≤ b)
    (z : InverseGroupSeq.twoAdicSeq.obj b) :
    Multiplicative.toAdd (α := ZMod (2 ^ (a + 1)))
        (InverseGroupSeq.twoAdicSeq.bondingHom a b hab z) =
      ZMod.castHom (pow_dvd_pow 2 (Nat.add_le_add_right hab 1)) (ZMod (2 ^ (a + 1)))
        (Multiplicative.toAdd (α := ZMod (2 ^ (b + 1))) z) := by
  induction hab with
  | refl =>
    rw [InverseGroupSeq.bondingHom_self_apply]
    simp [ZMod.castHom_self]
  | @step k hak ih =>
    rw [InverseGroupSeq.bondingHom_succ_right (h := hak), ih]
    change ZMod.castHom (pow_dvd_pow 2 (Nat.add_le_add_right hak 1)) (ZMod (2 ^ (a + 1)))
      (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (k + 1))) (ZMod (2 ^ (k + 1)))
        (Multiplicative.toAdd (α := ZMod (2 ^ (k + 2))) z)) = _
    rw [← RingHom.comp_apply, ZMod.castHom_comp]

private lemma twoAdicSeq_closed_subgroup_contains_ker
    {K : Subgroup InverseGroupSeq.twoAdicSeq.Limit}
    (hK_closed : IsClosed (K : Set InverseGroupSeq.twoAdicSeq.Limit)) (hK_ne : K ≠ ⊥) :
    ∃ r : ℕ, InverseGroupSeq.twoAdicSeq.kerSubgroup r ≤ K := by
  have hnot_all : ∃ n : ℕ, ¬ K ≤ InverseGroupSeq.twoAdicSeq.kerSubgroup n := by
    by_contra! hall
    apply hK_ne
    rw [eq_bot_iff, ← InverseGroupSeq.iInf_kerSubgroup_eq_bot (T := InverseGroupSeq.twoAdicSeq)]
    exact le_iInf hall
  obtain ⟨n₀, hn₀⟩ := hnot_all
  have hstep : ∀ n : ℕ, InverseGroupSeq.twoAdicSeq.kerSubgroup n₀ ≤
      K ⊔ InverseGroupSeq.twoAdicSeq.kerSubgroup n := by
    intro n
    by_cases hle : n ≤ n₀
    · exact (InverseGroupSeq.kerSubgroup_antitone hle).trans le_sup_right
    · push Not at hle
      let P : Subgroup (Multiplicative (ZMod (2 ^ (n + 1)))) :=
        K.map (InverseGroupSeq.twoAdicSeq.proj n)
      let Padd : AddSubgroup (ZMod (2 ^ (n + 1))) := Subgroup.toAddSubgroup P
      obtain ⟨r, -, hr_iff⟩ := zmod_twoPow_addSubgroup_eq_range_pow (n + 1) Padd
      have hr_le_n0 : r ≤ n₀ := by
        by_contra hgt
        push Not at hgt
        apply hn₀
        intro x hxK
        have hxn : InverseGroupSeq.twoAdicSeq.proj n x ∈ P := Subgroup.mem_map_of_mem _ hxK
        have hxn_add :
            Multiplicative.toAdd (α := ZMod (2 ^ (n + 1)))
              (InverseGroupSeq.twoAdicSeq.proj n x) ∈ Padd := hxn
        obtain ⟨y, hy⟩ := (hr_iff _).mp hxn_add
        have hproj0 : InverseGroupSeq.twoAdicSeq.proj n₀ x =
            InverseGroupSeq.twoAdicSeq.bondingHom n₀ n hle.le
              (InverseGroupSeq.twoAdicSeq.proj n x) :=
          (InverseGroupSeq.Limit.bondingHom_proj x hle.le).symm
        rw [InverseGroupSeq.mem_kerSubgroup_iff, ← InverseGroupSeq.proj_apply n₀ x, hproj0]
        apply Multiplicative.toAdd (α := ZMod (2 ^ (n₀ + 1))) |>.injective
        rw [twoAdicSeq_bondingHom_toAdd hle.le, ← hy, map_nsmul]
        change (2 ^ r : ℕ) • _ = (0 : ZMod (2 ^ (n₀ + 1)))
        have hdvd : 2 ^ (n₀ + 1) ∣ 2 ^ r := Nat.pow_dvd_pow 2 hgt
        rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff (2 ^ r) (2 ^ (n₀ + 1))).mpr hdvd, zero_mul]
      intro x hx
      have hxn_mem : InverseGroupSeq.twoAdicSeq.proj n x ∈ P := by
        have hzero :
            ZMod.castHom (pow_dvd_pow 2 (Nat.add_le_add_right hle.le 1)) (ZMod (2 ^ (n₀ + 1)))
              (Multiplicative.toAdd (α := ZMod (2 ^ (n + 1)))
                (InverseGroupSeq.twoAdicSeq.proj n x)) = 0 := by
          rw [← twoAdicSeq_bondingHom_toAdd hle.le]
          have hbh : InverseGroupSeq.twoAdicSeq.bondingHom n₀ n hle.le
              (InverseGroupSeq.twoAdicSeq.proj n x) = InverseGroupSeq.twoAdicSeq.proj n₀ x :=
            InverseGroupSeq.Limit.bondingHom_proj x hle.le
          rw [hbh]
          exact congrArg (Multiplicative.toAdd (α := ZMod (2 ^ (n₀ + 1)))) hx
        let z : ZMod (2 ^ (n + 1)) :=
          Multiplicative.toAdd (α := ZMod (2 ^ (n + 1))) (InverseGroupSeq.twoAdicSeq.proj n x)
        have _ : NeZero (2 ^ (n + 1)) := ⟨pow_ne_zero (n + 1) (by decide)⟩
        have hdvd_z : 2 ^ (n₀ + 1) ∣ z.val := by
          have hzval : ((z.val : ℕ) : ZMod (2 ^ (n₀ + 1))) = 0 := by
            have h1 : ZMod.castHom (pow_dvd_pow 2 (Nat.add_le_add_right hle.le 1))
                (ZMod (2 ^ (n₀ + 1))) z = 0 := hzero
            rw [← ZMod.natCast_zmod_val z, map_natCast] at h1
            exact h1
          exact (ZMod.natCast_eq_zero_iff z.val (2 ^ (n₀ + 1))).mp hzval
        have hdvd_r : 2 ^ r ∣ z.val := (Nat.pow_dvd_pow 2 (Nat.le_succ_of_le hr_le_n0)).trans hdvd_z
        obtain ⟨q, hq⟩ := hdvd_r
        have hz_mem : z ∈ Padd := (hr_iff z).mpr ⟨(q : ZMod (2 ^ (n + 1))), by
          rw [nsmul_eq_mul, ← Nat.cast_mul, ← hq, ZMod.natCast_zmod_val]⟩
        exact hz_mem
      obtain ⟨k, hkK, hkx⟩ := Subgroup.mem_map.mp hxn_mem
      have hdiff : k⁻¹ * x ∈ InverseGroupSeq.twoAdicSeq.kerSubgroup n := by
        rw [InverseGroupSeq.mem_kerSubgroup_iff, ← InverseGroupSeq.proj_apply n, map_mul, map_inv]
        have hkx' : InverseGroupSeq.twoAdicSeq.proj n k = InverseGroupSeq.twoAdicSeq.proj n x := hkx
        rw [hkx', inv_mul_cancel]
      have heq : x = k * (k⁻¹ * x) := (mul_inv_cancel_left k x).symm
      rw [heq]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hkK) (Subgroup.mem_sup_right hdiff)
  refine ⟨n₀, ?_⟩
  have _ (n : ℕ) : DiscreteTopology (InverseGroupSeq.twoAdicSeq.obj n) :=
    inferInstanceAs (DiscreteTopology (Multiplicative (ZMod (2 ^ (n + 1)))))
  have _ (n : ℕ) : Finite (InverseGroupSeq.twoAdicSeq.obj n) :=
    inferInstanceAs (Finite (Multiplicative (ZMod (2 ^ (n + 1)))))
  rw [← InverseGroupSeq.iInf_sup_kerSubgroup_eq_of_isClosed hK_closed]
  exact le_iInf hstep

/-- Positive nontrivial witness: the $2$-adic limit `InverseGroupSeq.twoAdicSeq.Limit` is a just
infinite profinite group. -/
theorem isJustInfinite_twoAdicSeq_limit :
    IsJustInfinite InverseGroupSeq.twoAdicSeq.Limit := by
  have ⟨htop, hcomp, htd, _, _, hinf⟩ := InverseGroupSeq.twoAdicSeq_profinite_and_infinite
  have _ (n : ℕ) : DiscreteTopology (InverseGroupSeq.twoAdicSeq.obj n) :=
    inferInstanceAs (DiscreteTopology (Multiplicative (ZMod (2 ^ (n + 1)))))
  refine ⟨htop, hcomp, htd, hinf, fun K _ hK_closed hK_ne ↦ ?_⟩
  obtain ⟨r, hr⟩ := twoAdicSeq_closed_subgroup_contains_ker hK_closed hK_ne
  exact Subgroup.isOpen_mono hr (InverseGroupSeq.isOpen_kerSubgroup r)

/-- Positive nontrivial witness: the $2$-adic limit `InverseGroupSeq.twoAdicSeq.Limit` is a
hereditarily just infinite profinite group. -/
theorem isHereditarilyJustInfinite_twoAdicSeq_limit :
    IsHereditarilyJustInfinite InverseGroupSeq.twoAdicSeq.Limit := by
  have hji := isJustInfinite_twoAdicSeq_limit
  let _ : IsTopologicalGroup InverseGroupSeq.twoAdicSeq.Limit := hji.isTopologicalGroup
  let _ : CompactSpace InverseGroupSeq.twoAdicSeq.Limit := hji.compactSpace
  let _ : TotallyDisconnectedSpace InverseGroupSeq.twoAdicSeq.Limit := hji.totallyDisconnectedSpace
  let _ : Infinite InverseGroupSeq.twoAdicSeq.Limit := hji.infinite
  have _ (n : ℕ) : DiscreteTopology (InverseGroupSeq.twoAdicSeq.obj n) :=
    inferInstanceAs (DiscreteTopology (Multiplicative (ZMod (2 ^ (n + 1)))))
  refine ⟨fun U hU_open ↦ ?_⟩
  have hU_closed : IsClosed (U : Set InverseGroupSeq.twoAdicSeq.Limit) :=
    U.isClosed_of_isOpen hU_open
  have hU_comp : CompactSpace U := isCompact_iff_compactSpace.mp hU_closed.isCompact
  have hU_td : TotallyDisconnectedSpace U := inferInstance
  have hU_inf : Infinite U := by
    have _ : Finite (InverseGroupSeq.twoAdicSeq.Limit ⧸ U) := U.quotient_finite_of_isOpen hU_open
    have _ : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have hcard : Nat.card InverseGroupSeq.twoAdicSeq.Limit ≠ 0 :=
      U.card_mul_index ▸ mul_ne_zero Nat.card_pos.ne' Subgroup.FiniteIndex.index_ne_zero
    have _ : Finite InverseGroupSeq.twoAdicSeq.Limit := Nat.finite_of_card_ne_zero hcard
    exact not_finite InverseGroupSeq.twoAdicSeq.Limit
  refine ⟨inferInstance, hU_comp, hU_td, hU_inf, fun K _ hK_closed hK_ne ↦ ?_⟩
  let KG : Subgroup InverseGroupSeq.twoAdicSeq.Limit := K.map U.subtype
  have hKG_closed : IsClosed (KG : Set InverseGroupSeq.twoAdicSeq.Limit) := by
    have hset : (KG : Set InverseGroupSeq.twoAdicSeq.Limit) = Subtype.val '' (K : Set U) := rfl
    rw [hset]
    exact hU_closed.isClosedMap_subtype_val _ hK_closed
  have hKG_ne : KG ≠ ⊥ := by
    intro hbot
    apply hK_ne
    rw [eq_bot_iff]
    intro k hk
    have hkG : (k : InverseGroupSeq.twoAdicSeq.Limit) ∈ KG := ⟨k, hk, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hkG
    exact Subgroup.mem_bot.mpr (Subtype.ext hkG)
  obtain ⟨r, hr⟩ := twoAdicSeq_closed_subgroup_contains_ker hKG_closed hKG_ne
  have hKG_open : IsOpen (KG : Set InverseGroupSeq.twoAdicSeq.Limit) :=
    Subgroup.isOpen_mono hr (InverseGroupSeq.isOpen_kerSubgroup r)
  have hpre : (Subtype.val : U → InverseGroupSeq.twoAdicSeq.Limit) ⁻¹'
      (KG : Set InverseGroupSeq.twoAdicSeq.Limit) = (K : Set U) := by
    ext u
    constructor
    · rintro ⟨k, hk, hku⟩
      exact Subtype.ext hku ▸ hk
    · intro hu
      exact ⟨u, hu, rfl⟩
  rw [← hpre]
  exact hKG_open.preimage continuous_subtype_val

/-- No finite topological group is a just infinite profinite group. -/
theorem not_isJustInfinite_of_finite (G : Type*) [Group G] [TopologicalSpace G] [Finite G] :
    ¬ IsJustInfinite G := fun hG ↦
  let _ : Infinite G := hG.infinite
  not_finite G

/-- Negative nontrivial finite witness: `Multiplicative (ZMod 2)` is a nontrivial finite profinite
group that is not just infinite. -/
theorem not_isJustInfinite_zmodTwo :
    Nontrivial (Multiplicative (ZMod 2)) ∧ ¬ IsJustInfinite (Multiplicative (ZMod 2)) :=
  ⟨inferInstance, not_isJustInfinite_of_finite _⟩

/-- Negative infinite profinite witness: the countable direct product
`ℕ → Multiplicative (ZMod 2)` is an infinite profinite group that is not just infinite, witnessed
by the closed normal subgroup of elements supported at coordinate `0` (which has order `2` and
infinite index, hence is not open). -/
theorem not_isJustInfinite_nat_fun_zmodTwo :
    Infinite (ℕ → Multiplicative (ZMod 2)) ∧
      ¬ IsJustInfinite (ℕ → Multiplicative (ZMod 2)) := by
  let G := ℕ → Multiplicative (ZMod 2)
  have hinf : Infinite G := by
    refine Infinite.of_injective
      (fun (n : ℕ) (k : ℕ) ↦ if k = n then Multiplicative.ofAdd (1 : ZMod 2) else 1)
      fun m n hmn ↦ ?_
    by_contra hne
    have h0 := congrFun hmn m
    simp only [↓reduceIte, hne] at h0
    exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg (Multiplicative.toAdd (α := ZMod 2)) h0)
  refine ⟨hinf, fun hji ↦ ?_⟩
  let N : Subgroup G :=
    { carrier := {f : G | ∀ n : ℕ, n ≠ 0 → f n = 1}
      mul_mem' := fun {f g} hf hg n hn ↦ by
        change f n * g n = 1
        rw [hf n hn, hg n hn, one_mul]
      one_mem' := fun _ _ ↦ rfl
      inv_mem' := fun {f} hf n hn ↦ by
        change (f n)⁻¹ = 1
        rw [hf n hn, inv_one] }
  have hN_norm : N.Normal := ⟨fun f hf g n hn ↦ by
    change g n * f n * (g n)⁻¹ = 1
    rw [hf n hn, mul_one, mul_inv_cancel]⟩
  have hN_closed : IsClosed (N : Set G) := by
    have hset : (N : Set G) = ⋂ n : {k : ℕ // k ≠ 0}, {f : G | f n.1 = 1} := by
      ext f
      simp [N]
    rw [hset]
    exact isClosed_iInter fun n ↦
      isClosed_eq (continuous_apply n.1) continuous_const
  have hN_ne : N ≠ ⊥ := by
    intro hbot
    let f₀ : G := fun n ↦ if n = 0 then Multiplicative.ofAdd (1 : ZMod 2) else 1
    have hf₀ : f₀ ∈ N := fun n hn ↦ by simp [f₀, hn]
    rw [hbot, Subgroup.mem_bot] at hf₀
    have h0 := congrFun hf₀ 0
    simp only [f₀, ↓reduceIte] at h0
    exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg (Multiplicative.toAdd (α := ZMod 2)) h0)
  have hN_finIndex : N.FiniteIndex :=
    hji.finiteIndex_of_normal_of_isClosed_of_ne_bot hN_norm hN_closed hN_ne
  have hN_fin : Finite N := by
    refine Finite.of_injective (fun f : N ↦ f.1 0) fun f g hfg ↦ ?_
    ext n
    by_cases hn : n = 0
    · subst hn; exact hfg
    · rw [f.2 n hn, g.2 n hn]
  have hcard : Nat.card G ≠ 0 :=
    N.card_mul_index ▸ mul_ne_zero Nat.card_pos.ne' hN_finIndex.index_ne_zero
  have _ : Finite G := Nat.finite_of_card_ne_zero hcard
  exact not_finite G

end Witnesses

end ProfiniteGrp
