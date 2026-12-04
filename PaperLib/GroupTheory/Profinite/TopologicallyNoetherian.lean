/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import TauCeti.Topology.Algebra.Group.LowerCentralSeries.Graded.FiniteGeneration
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Decomposition

import Mathlib.GroupTheory.Nilpotent
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Topology.Algebra.Group.Profinite.Limit

/-!
# Topologically Noetherian Profinite Groups

A topological group $G$ is **topologically Noetherian** (`ProfiniteGrp.IsTopologicallyNoetherian`)
if every increasing chain of closed subgroups of $G$ stabilizes (equivalently, has a maximal
element), i.e., `WellFoundedGT (ClosedSubgroup G)`.

This module develops:

1. **Predicate and chain characterizations**: `ProfiniteGrp.IsTopologicallyNoetherian`,
   `ProfiniteGrp.isTopologicallyNoetherian_def`, `ProfiniteGrp.isTopologicallyNoetherian_iff`,
   `ProfiniteGrp.isTopologicallyNoetherian_iff_monotone`,
   `ProfiniteGrp.isTopologicallyNoetherian_iff_exists_max`, and finite/subsingleton base cases.
2. **Invariance and closure properties**: invariance under topological group isomorphisms
   (`ContinuousMulEquiv.isTopologicallyNoetherian_iff`), closed subgroups
   (`IsTopologicallyNoetherian.closedSubgroup`), continuous surjective images and quotients
   (`IsTopologicallyNoetherian.of_surjective`, `IsTopologicallyNoetherian.quotient`), compact
   group extensions (`IsTopologicallyNoetherian.extension`), finite products
   (`IsTopologicallyNoetherian.prod`, `IsTopologicallyNoetherian.pi`), and open / finite-index
   closed subgroups (`IsTopologicallyNoetherian.iff_openSubgroup`).
3. **Abelian and nilpotent topologically finitely generated pro-$p$ groups**:
   `TauCeti.IsProP.isTopologicallyNoetherian_of_commGroup` (via the finitely generated
   `ℤ_[p]`-module structure on an abelian pro-$p$ group) and
   `TauCeti.IsProP.isTopologicallyNoetherian_of_isNilpotent` (via descending induction along the
   closed lower central series and `TauCeti.IsProP.module_finite_lcsGradedPiece`).
4. **Canonical positive and negative examples**:
   - Every closed subgroup of `Multiplicative ℤ_[p]` is trivial or a level `p ^ k ℤ_p`
     (`ProfiniteGrp.padicInt_closedSubgroup_eq_bot_or_padicIntLevel`), so `Multiplicative ℤ_[p]`
     is topologically Noetherian
     (`ProfiniteGrp.isTopologicallyNoetherian_multiplicative_padicInt`).
   - Any infinite product of nontrivial $T_1$ topological groups fails to be topologically
     Noetherian (`ProfiniteGrp.not_isTopologicallyNoetherian_pi_of_infinite`), yielding
     `ProfiniteGrp.not_isTopologicallyNoetherian_pi_zmod` and
     `ProfiniteGrp.not_isTopologicallyNoetherian_zHat`.

## Main declarations

* `ProfiniteGrp.IsTopologicallyNoetherian`, `ProfiniteGrp.isTopologicallyNoetherian_def`,
  `ProfiniteGrp.isTopologicallyNoetherian_iff`,
  `ProfiniteGrp.isTopologicallyNoetherian_iff_monotone`,
  `ProfiniteGrp.isTopologicallyNoetherian_iff_exists_max`
* `ContinuousMulEquiv.isTopologicallyNoetherian_iff`,
  `ProfiniteGrp.IsTopologicallyNoetherian.closedSubgroup`,
  `ProfiniteGrp.IsTopologicallyNoetherian.of_surjective`,
  `ProfiniteGrp.IsTopologicallyNoetherian.quotient`,
  `ProfiniteGrp.IsTopologicallyNoetherian.extension`,
  `ProfiniteGrp.IsTopologicallyNoetherian.prod`,
  `ProfiniteGrp.IsTopologicallyNoetherian.pi`,
  `ProfiniteGrp.IsTopologicallyNoetherian.iff_openSubgroup`
* `TauCeti.IsProP.isTopologicallyNoetherian_of_commGroup`,
  `TauCeti.IsProP.isTopologicallyNoetherian_of_isNilpotent`
* `ProfiniteGrp.padicInt_closedSubgroup_eq_bot_or_padicIntLevel`,
  `ProfiniteGrp.isTopologicallyNoetherian_multiplicative_padicInt`,
  `ProfiniteGrp.not_isTopologicallyNoetherian_pi_of_infinite`,
  `ProfiniteGrp.not_isTopologicallyNoetherian_pi_zmod`,
  `ProfiniteGrp.not_isTopologicallyNoetherian_zHat`
-/

@[expose] public section

open TauCeti

namespace ProfiniteGrp

/-! ### 1. Topologically Noetherian Topological Groups -/

/-- A topological group `G` is **topologically Noetherian** if every ascending chain of closed
subgroups stabilizes (equivalently, `WellFoundedGT (ClosedSubgroup G)`). -/
class IsTopologicallyNoetherian (G : Type*) [Group G] [TopologicalSpace G] : Prop where
  /-- The lattice of closed subgroups satisfies the ascending chain condition. -/
  wellFoundedGT : WellFoundedGT (ClosedSubgroup G)

/-- Propositional unfolding of `ProfiniteGrp.IsTopologicallyNoetherian`. -/
theorem isTopologicallyNoetherian_def (G : Type*) [Group G] [TopologicalSpace G] :
    IsTopologicallyNoetherian G = WellFoundedGT (ClosedSubgroup G) :=
  propext ⟨fun h ↦ h.wellFoundedGT, fun h ↦ ⟨h⟩⟩

/-- `G` is topologically Noetherian if and only if its lattice of closed subgroups satisfies the
ascending chain condition `WellFoundedGT (ClosedSubgroup G)`. -/
@[simp, grind =]
theorem isTopologicallyNoetherian_iff (G : Type*) [Group G] [TopologicalSpace G] :
    IsTopologicallyNoetherian G ↔ WellFoundedGT (ClosedSubgroup G) :=
  ⟨fun h ↦ h.wellFoundedGT, fun h ↦ ⟨h⟩⟩

/-- A topological group `G` is topologically Noetherian if and only if every monotone sequence of
closed subgroups stabilizes. -/
theorem isTopologicallyNoetherian_iff_monotone (G : Type*) [Group G] [TopologicalSpace G] :
    IsTopologicallyNoetherian G ↔
      ∀ H : ℕ → Subgroup G, (∀ n, IsClosed (H n : Set G)) → Monotone H →
        ∃ n₀, ∀ n, n₀ ≤ n → H n = H n₀ := by
  rw [isTopologicallyNoetherian_iff, wellFoundedGT_iff_monotone_chain_condition]
  constructor
  · intro h H hclosed hmono
    let a : ℕ →o ClosedSubgroup G := ⟨fun n ↦ ⟨H n, hclosed n⟩, fun _ _ hmn ↦ hmono hmn⟩
    obtain ⟨n₀, hn₀⟩ := h a
    exact ⟨n₀, fun n hn ↦ congrArg ClosedSubgroup.toSubgroup (hn₀ n hn).symm⟩
  · intro h a
    obtain ⟨n₀, hn₀⟩ := h (fun n ↦ (a n).toSubgroup) (fun n ↦ (a n).isClosed')
      (fun _ _ hmn ↦ a.monotone hmn)
    exact ⟨n₀, fun n hn ↦ ClosedSubgroup.toSubgroup_injective (hn₀ n hn).symm⟩

/-- A topological group `G` is topologically Noetherian if and only if every increasing chain of
closed subgroups has a maximal element in the chain. -/
theorem isTopologicallyNoetherian_iff_exists_max (G : Type*) [Group G] [TopologicalSpace G] :
    IsTopologicallyNoetherian G ↔
      ∀ H : ℕ → Subgroup G, (∀ n, IsClosed (H n : Set G)) → Monotone H →
        ∃ n₀, ∀ n, H n ≤ H n₀ := by
  rw [isTopologicallyNoetherian_iff_monotone]
  constructor
  · intro h H hclosed hmono
    obtain ⟨n₀, hn₀⟩ := h H hclosed hmono
    refine ⟨n₀, fun n ↦ ?_⟩
    rcases le_or_gt n n₀ with hn | hn
    · exact hmono hn
    · exact (hn₀ n hn.le).le
  · intro h H hclosed hmono
    obtain ⟨n₀, hn₀⟩ := h H hclosed hmono
    exact ⟨n₀, fun n hn ↦ le_antisymm (hn₀ n) (hmono hn)⟩

namespace IsTopologicallyNoetherian

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Every monotone sequence of closed subgroups of a topologically Noetherian group stabilizes. -/
theorem stabilizes (hG : IsTopologicallyNoetherian G) {H : ℕ → Subgroup G}
    (hclosed : ∀ n, IsClosed (H n : Set G)) (hmono : Monotone H) :
    ∃ n₀, ∀ n, n₀ ≤ n → H n = H n₀ :=
  (isTopologicallyNoetherian_iff_monotone G).mp hG H hclosed hmono

private def subgroupTopEquiv : (⊤ : Subgroup G) ≃ₜ* G where
  toMulEquiv := Subgroup.topEquiv
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

/-- Every closed subgroup of a topologically Noetherian topological group is topologically
finitely generated. -/
theorem isTopologicallyFinitelyGenerated_of_isClosed [IsTopologicalGroup G]
    (hG : IsTopologicallyNoetherian G) (K : Subgroup G) (hK : IsClosed (K : Set G)) :
    IsTopologicallyFinitelyGenerated K := by
  classical
  let _ : WellFoundedGT (ClosedSubgroup G) := hG.wellFoundedGT
  let P : ClosedSubgroup G → Prop := fun L ↦
    L.toSubgroup ≤ K ∧ ∃ s : Finset G, (s : Set G) ⊆ K ∧
      L.toSubgroup = (Subgroup.closure (s : Set G)).topologicalClosure
  let M₀ : ClosedSubgroup G :=
    ⟨(Subgroup.closure (∅ : Set G)).topologicalClosure, Subgroup.isClosed_topologicalClosure _⟩
  have hM₀ : P M₀ :=
    ⟨Subgroup.topologicalClosure_minimal _ (by simp) hK, ∅, by simp, by simp [M₀]⟩
  obtain ⟨M, ⟨hMK, s, hsK, hsM⟩, hM_max⟩ := exists_maximal_of_wellFoundedGT P ⟨M₀, hM₀⟩
  have hM_eq_K : M.toSubgroup = K := by
    refine le_antisymm hMK ?_
    by_contra hnot
    obtain ⟨x, hxK, hxM⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
    let s' : Finset G := insert x s
    let M' : ClosedSubgroup G :=
      ⟨(Subgroup.closure (s' : Set G)).topologicalClosure, Subgroup.isClosed_topologicalClosure _⟩
    have hs'K : (s' : Set G) ⊆ K := by
      simp only [s', Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨hxK, hsK⟩
    have hM'K : M'.toSubgroup ≤ K :=
      Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le K).mpr hs'K) hK
    have hM_le_M' : M ≤ M' := by
      change M.toSubgroup ≤ M'.toSubgroup
      rw [hsM]
      exact Subgroup.topologicalClosure_mono
        (Subgroup.closure_mono (by simp [s']))
    have hM'_mem : P M' := ⟨hM'K, s', hs'K, rfl⟩
    have hM'_le_M : M' ≤ M := hM_max hM'_mem hM_le_M'
    have hxM' : x ∈ M'.toSubgroup :=
      Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (by simp [s']))
    exact hxM (hM'_le_M hxM')
  refine ((s.finite_toSet.preimage Subtype.val_injective.injOn)).isTopologicallyFinitelyGenerated
    ?_
  rw [← Subgroup.dense_iff_topologicalClosure_eq_top, ← Subgroup.coe_subtype K,
    K.subtype.closure_preimage_eq_of_injective K.subtype_injective (s := (s : Set G))
      (fun x hx ↦ ⟨⟨x, hsK hx⟩, rfl⟩),
    Subgroup.coe_comap, Subgroup.coe_subtype,
    Subgroup.dense_preimage_val_iff_le_topologicalClosure ((Subgroup.closure_le K).mpr hsK)]
  exact (hM_eq_K.symm.trans hsM).le

/-- Every topologically Noetherian topological group is topologically finitely generated. -/
theorem isTopologicallyFinitelyGenerated [IsTopologicalGroup G]
    (hG : IsTopologicallyNoetherian G) : IsTopologicallyFinitelyGenerated G := by
  have htop := hG.isTopologicallyFinitelyGenerated_of_isClosed (⊤ : Subgroup G) isClosed_univ
  exact (isTopologicallyFinitelyGenerated_congr (subgroupTopEquiv (G := G))).mp htop

/-- Every finite topological group is topologically Noetherian. -/
theorem of_finite [Finite G] : IsTopologicallyNoetherian G := by
  rw [isTopologicallyNoetherian_iff]
  have _ : Finite (ClosedSubgroup G) :=
    Finite.of_injective ClosedSubgroup.toSubgroup ClosedSubgroup.toSubgroup_injective
  exact inferInstance

/-- Every trivial (subsingleton) topological group is topologically Noetherian. -/
theorem of_subsingleton [Subsingleton G] : IsTopologicallyNoetherian G :=
  of_finite

/-- `PUnit` is topologically Noetherian. -/
theorem punit : IsTopologicallyNoetherian PUnit :=
  of_subsingleton

end IsTopologicallyNoetherian

end ProfiniteGrp

/-! ### 2. Invariance and Closure Properties -/

namespace ContinuousMulEquiv

open ProfiniteGrp

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

/-- Topological Noetherianity is invariant under topological group isomorphisms. -/
theorem isTopologicallyNoetherian_iff (e : G ≃ₜ* H) :
    IsTopologicallyNoetherian G ↔ IsTopologicallyNoetherian H := by
  rw [ProfiniteGrp.isTopologicallyNoetherian_iff, ProfiniteGrp.isTopologicallyNoetherian_iff,
    wellFoundedGT_iff_monotone_chain_condition, wellFoundedGT_iff_monotone_chain_condition]
  constructor
  · intro h a
    let b : ℕ →o ClosedSubgroup G :=
      ⟨fun n ↦ e.closedSubgroupOrderIso.symm (a n),
        fun _ _ hmn ↦ e.closedSubgroupOrderIso.symm.monotone (a.monotone hmn)⟩
    obtain ⟨n₀, hn₀⟩ := h b
    exact ⟨n₀, fun m hm ↦ e.closedSubgroupOrderIso.symm.injective (hn₀ m hm)⟩
  · intro h a
    let b : ℕ →o ClosedSubgroup H :=
      ⟨fun n ↦ e.closedSubgroupOrderIso (a n),
        fun _ _ hmn ↦ e.closedSubgroupOrderIso.monotone (a.monotone hmn)⟩
    obtain ⟨n₀, hn₀⟩ := h b
    exact ⟨n₀, fun m hm ↦ e.closedSubgroupOrderIso.injective (hn₀ m hm)⟩

end ContinuousMulEquiv

namespace ProfiniteGrp

namespace IsTopologicallyNoetherian

private theorem wellFoundedGT_of_strictMono {α β : Type*} [PartialOrder α] [PartialOrder β]
    (hβ : WellFoundedGT β) (f : α → β) (hf_mono : ∀ ⦃x y : α⦄, x ≤ y → f x ≤ f y)
    (hf_inj : Function.Injective f) : WellFoundedGT α := by
  rw [wellFoundedGT_iff_monotone_chain_condition]
  intro a
  let b : ℕ →o β := ⟨fun n ↦ f (a n), fun _ _ hmn ↦ hf_mono (a.monotone hmn)⟩
  obtain ⟨n₀, hn₀⟩ := hβ.monotone_chain_condition b
  exact ⟨n₀, fun m hm ↦ hf_inj (hn₀ m hm)⟩

/-- Transfer of topological Noetherianity along a topological group isomorphism. -/
theorem of_continuousMulEquiv {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) (hG : IsTopologicallyNoetherian G) :
    IsTopologicallyNoetherian H :=
  e.isTopologicallyNoetherian_iff.mp hG

/-- Every closed subgroup of a topologically Noetherian group is topologically Noetherian. -/
theorem closedSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsTopologicallyNoetherian G) (K : Subgroup G) (hK : IsClosed (K : Set G)) :
    IsTopologicallyNoetherian K := by
  rw [isTopologicallyNoetherian_iff]
  let f : ClosedSubgroup K → ClosedSubgroup G := fun L ↦
    ⟨L.toSubgroup.map K.subtype, by
      change IsClosed ((L.toSubgroup.map K.subtype : Subgroup G) : Set G)
      rw [Subgroup.coe_map, Subgroup.coe_subtype]
      exact hK.isClosedEmbedding_subtypeVal.isClosedMap _ L.isClosed'⟩
  refine wellFoundedGT_of_strictMono hG.wellFoundedGT f (fun L₁ L₂ hL ↦ Subgroup.map_mono hL) ?_
  intro L₁ L₂ hL
  exact ClosedSubgroup.toSubgroup_injective
    (Subgroup.map_injective K.subtype_injective (congrArg ClosedSubgroup.toSubgroup hL))

/-- A continuous surjective homomorphic image of a topologically Noetherian group is
topologically Noetherian. -/
theorem of_surjective {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (hG : IsTopologicallyNoetherian G) (f : G →* H)
    (hf_cont : Continuous f) (hf_surj : Function.Surjective f) :
    IsTopologicallyNoetherian H := by
  rw [isTopologicallyNoetherian_iff]
  let g : ClosedSubgroup H → ClosedSubgroup G := fun L ↦
    ⟨L.toSubgroup.comap f, by
      change IsClosed ((L.toSubgroup.comap f : Subgroup G) : Set G)
      rw [Subgroup.coe_comap]
      exact L.isClosed'.preimage hf_cont⟩
  refine wellFoundedGT_of_strictMono hG.wellFoundedGT g
    (fun L₁ L₂ hL ↦ Subgroup.comap_mono hL) ?_
  intro L₁ L₂ hL
  exact ClosedSubgroup.toSubgroup_injective
    (Subgroup.comap_injective hf_surj (congrArg ClosedSubgroup.toSubgroup hL))

/-- Every quotient of a topologically Noetherian group by a normal subgroup is topologically
Noetherian. -/
theorem quotient {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsTopologicallyNoetherian G) (N : Subgroup G) [N.Normal] :
    IsTopologicallyNoetherian (G ⧸ N) :=
  hG.of_surjective (QuotientGroup.mk' N) QuotientGroup.continuous_mk
    (QuotientGroup.mk'_surjective N)

/-- **Extension closure for compact topological groups.** If `N` is a closed normal subgroup of a
compact topological group `G` such that both `N` and `G ⧸ N` are topologically Noetherian, then
`G` is topologically Noetherian. -/
theorem extension {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (N : Subgroup G) [N.Normal] (hN_closed : IsClosed (N : Set G))
    (hN : IsTopologicallyNoetherian N) (hQ : IsTopologicallyNoetherian (G ⧸ N)) :
    IsTopologicallyNoetherian G := by
  rw [isTopologicallyNoetherian_iff_monotone]
  intro H hH_closed hH_mono
  have ht1 : T1Space (G ⧸ N) := QuotientGroup.t1Space_iff.mpr hN_closed
  have ht2 : T2Space (G ⧸ N) := IsTopologicalGroup.t2Space_iff_one_closed.mpr isClosed_singleton
  let H_N : ℕ → Subgroup N := fun n ↦ (H n).subgroupOf N
  have hH_N_closed : ∀ n, IsClosed (H_N n : Set N) := fun n ↦
    (hH_closed n).preimage continuous_subtype_val
  have hH_N_mono : Monotone H_N := fun _ _ hmn x hx ↦ hH_mono hmn hx
  obtain ⟨n₁, hn₁⟩ := hN.stabilizes hH_N_closed hH_N_mono
  let q : G →* G ⧸ N := QuotientGroup.mk' N
  let H_Q : ℕ → Subgroup (G ⧸ N) := fun n ↦ (H n).map q
  have hH_Q_closed : ∀ n, IsClosed (H_Q n : Set (G ⧸ N)) := fun n ↦ by
    dsimp only [H_Q]
    rw [Subgroup.coe_map]
    exact ((hH_closed n).isCompact.image QuotientGroup.continuous_mk).isClosed
  have hH_Q_mono : Monotone H_Q := fun _ _ hmn ↦ Subgroup.map_mono (hH_mono hmn)
  obtain ⟨n₂, hn₂⟩ := hQ.stabilizes hH_Q_closed hH_Q_mono
  refine ⟨max n₁ n₂, fun n hn ↦ ?_⟩
  let m := max n₁ n₂
  have hm_le : H m ≤ H n := hH_mono hn
  refine le_antisymm (fun x hx ↦ ?_) hm_le
  have hqx : q x ∈ H_Q m := by
    rw [hn₂ m (le_max_right n₁ n₂), ← hn₂ n ((le_max_right n₁ n₂).trans hn)]
    exact Subgroup.mem_map_of_mem q hx
  obtain ⟨y, hy_m, hyx⟩ := Subgroup.mem_map.mp hqx
  have hyx_N : y⁻¹ * x ∈ N := by
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_mul, map_inv]
    change (q y)⁻¹ * q x = 1
    rw [hyx, inv_mul_cancel]
  have hy_n : y ∈ H n := hm_le hy_m
  have hyx_Hn : (⟨y⁻¹ * x, hyx_N⟩ : N) ∈ H_N n := (H n).mul_mem ((H n).inv_mem hy_n) hx
  have hyx_Hm : (⟨y⁻¹ * x, hyx_N⟩ : N) ∈ H_N m := by
    have heq1 : H_N n = H_N n₁ := hn₁ n ((le_max_left n₁ n₂).trans hn)
    have heq2 : H_N m = H_N n₁ := hn₁ m (le_max_left n₁ n₂)
    rwa [heq2, ← heq1]
  have hmul : y * (y⁻¹ * x) ∈ H m := (H m).mul_mem hy_m hyx_Hm
  simpa [mul_assoc] using hmul

/-- Exact-sequence form of extension closure: if `f : E →* Q` is a continuous surjection from a
compact topological group `E` onto a Hausdorff group `Q` with both `f.ker` and `Q`
topologically Noetherian, then `E` is topologically Noetherian. -/
theorem of_surjective_ker {E Q : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [Group Q] [TopologicalSpace Q] [T2Space Q]
    (f : E →* Q) (hf_cont : Continuous f) (hf_surj : Function.Surjective f)
    (hker : IsTopologicallyNoetherian f.ker) (hQ : IsTopologicallyNoetherian Q) :
    IsTopologicallyNoetherian E := by
  have hker_closed : IsClosed (f.ker : Set E) := isClosed_singleton.preimage hf_cont
  have hbij : Function.Bijective (QuotientGroup.quotientKerEquivOfSurjective f hf_surj) :=
    (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).bijective
  have hcont : Continuous (QuotientGroup.quotientKerEquivOfSurjective f hf_surj) :=
    (QuotientGroup.isQuotientMap_mk f.ker).continuous_iff.mpr hf_cont
  let e : (E ⧸ f.ker) ≃ₜ* Q :=
    { QuotientGroup.quotientKerEquivOfSurjective f hf_surj with
      continuous_toFun := hcont
      continuous_invFun := hcont.continuous_symm_of_equiv_compact_to_t2 }
  exact extension f.ker hker_closed hker (of_continuousMulEquiv e.symm hQ)

/-- Binary product of compact/Hausdorff topologically Noetherian groups is topologically
Noetherian. -/
theorem prod {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (hG : IsTopologicallyNoetherian G) (hH : IsTopologicallyNoetherian H) :
    IsTopologicallyNoetherian (G × H) := by
  let N : Subgroup (G × H) := (MonoidHom.snd G H).ker
  have hN_closed : IsClosed (N : Set (G × H)) := isClosed_singleton.preimage continuous_snd
  let eN : G ≃ₜ* N :=
    { toFun := fun g ↦ ⟨(g, 1), rfl⟩
      invFun := fun k ↦ k.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, y⟩, hy⟩ ↦ by
        change y = 1 at hy
        subst hy
        rfl
      map_mul' := fun g₁ g₂ ↦ Subtype.ext (Prod.ext rfl (mul_one 1).symm)
      continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _
      continuous_invFun := continuous_fst.comp continuous_subtype_val }
  let liftSnd : ((G × H) ⧸ N) →* H :=
    QuotientGroup.lift N (MonoidHom.snd G H) fun _ h ↦ h
  let eQ : ((G × H) ⧸ N) ≃ₜ* H :=
    { toFun := liftSnd
      invFun := fun y ↦ QuotientGroup.mk (1, y)
      left_inv := fun q ↦ by
        obtain ⟨⟨x, y⟩, rfl⟩ := QuotientGroup.mk_surjective q
        exact QuotientGroup.eq.mpr (by
          change ((x, y)⁻¹ * (1, y)).2 = 1
          simp)
      right_inv := fun _ ↦ rfl
      map_mul' := map_mul liftSnd
      continuous_toFun :=
        (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr continuous_snd
      continuous_invFun :=
        QuotientGroup.continuous_mk.comp (continuous_const.prodMk continuous_id) }
  have hN_noeth : IsTopologicallyNoetherian N := of_continuousMulEquiv eN hG
  have hQ_noeth : IsTopologicallyNoetherian ((G × H) ⧸ N) := of_continuousMulEquiv eQ.symm hH
  rw [isTopologicallyNoetherian_iff_monotone]
  intro K hK_closed hK_mono
  have ht1 : T1Space ((G × H) ⧸ N) := QuotientGroup.t1Space_iff.mpr hN_closed
  have ht2 : T2Space ((G × H) ⧸ N) :=
    IsTopologicalGroup.t2Space_iff_one_closed.mpr isClosed_singleton
  let K_N : ℕ → Subgroup N := fun n ↦ (K n).subgroupOf N
  have hK_N_closed : ∀ n, IsClosed (K_N n : Set N) := fun n ↦
    (hK_closed n).preimage continuous_subtype_val
  obtain ⟨n₁, hn₁⟩ := hN_noeth.stabilizes hK_N_closed fun _ _ hmn x hx ↦ hK_mono hmn hx
  let K_H : ℕ → Subgroup H := fun n ↦ (K n).map (MonoidHom.snd G H)
  have hK_H_closed : ∀ n, IsClosed (K_H n : Set H) := fun n ↦ by
    rw [Subgroup.coe_map]
    exact isClosedMap_snd_of_compactSpace _ (hK_closed n)
  obtain ⟨n₂, hn₂⟩ := hH.stabilizes hK_H_closed fun _ _ hmn ↦ Subgroup.map_mono (hK_mono hmn)
  refine ⟨max n₁ n₂, fun n hn ↦ ?_⟩
  let m := max n₁ n₂
  refine le_antisymm (fun ⟨x, y⟩ hxy ↦ ?_) (hK_mono hn)
  have hy : y ∈ K_H m := by
    rw [hn₂ m (le_max_right n₁ n₂), ← hn₂ n ((le_max_right n₁ n₂).trans hn)]
    exact Subgroup.mem_map_of_mem (MonoidHom.snd G H) hxy
  obtain ⟨⟨x', y'⟩, hx'y', hy'⟩ := Subgroup.mem_map.mp hy
  change y' = y at hy'
  rw [← hy'] at hxy
  have hker_mem : (⟨(x', y')⁻¹ * (x, y'), by
      change ((x', y')⁻¹ * (x, y')).2 = 1
      simp⟩ : N) ∈ K_N n :=
    (K n).mul_mem ((K n).inv_mem (hK_mono hn hx'y')) hxy
  have hker_m : (⟨(x', y')⁻¹ * (x, y'), by
      change ((x', y')⁻¹ * (x, y')).2 = 1
      simp⟩ : N) ∈ K_N m := by
    have heq1 : K_N n = K_N n₁ := hn₁ n ((le_max_left n₁ n₂).trans hn)
    have heq2 : K_N m = K_N n₁ := hn₁ m (le_max_left n₁ n₂)
    rwa [heq2, ← heq1]
  have hprod_mem : (x', y') * ((x', y')⁻¹ * (x, y')) ∈ K m := (K m).mul_mem hx'y' hker_m
  simpa [mul_assoc, hy'] using hprod_mem

/-- Finite indexed product of compact Hausdorff topologically Noetherian groups is
topologically Noetherian. -/
theorem pi {ι : Type*} [Finite ι] {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [∀ i, CompactSpace (G i)]
    [∀ i, T2Space (G i)] (hG : ∀ i, IsTopologicallyNoetherian (G i)) :
    IsTopologicallyNoetherian (∀ i, G i) := by
  classical
  have key : ∀ (n : ℕ) (L : Fin n → Type _) [∀ i, Group (L i)] [∀ i, TopologicalSpace (L i)]
      [∀ i, IsTopologicalGroup (L i)] [∀ i, CompactSpace (L i)] [∀ i, T2Space (L i)],
      (∀ i, IsTopologicallyNoetherian (L i)) → IsTopologicallyNoetherian (∀ i, L i) := by
    intro n
    induction n with
    | zero => intro L _ _ _ _ _ _; exact of_subsingleton (G := ∀ i, L i)
    | succ n ih =>
      intro L _ _ _ _ _ hL
      let e : (∀ i, L i) ≃ₜ* L 0 × ∀ i : Fin n, L i.succ :=
        { (Fin.consEquiv L).symm with
          map_mul' := fun _ _ ↦ rfl
          continuous_toFun :=
            (continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ)
          continuous_invFun := continuous_pi fun i ↦ Fin.cases continuous_fst
            (fun j ↦ (continuous_apply j).comp continuous_snd) i }
      exact of_continuousMulEquiv e.symm ((hL 0).prod (ih _ fun i ↦ hL i.succ))
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have hcont_cast : ∀ (j : Fin n) (i : ι) (h : e.symm j = i),
      Continuous fun x : (∀ k : Fin n, G (e.symm k)) ↦ h ▸ x j := by
    rintro j _ rfl
    exact continuous_apply j
  let f : (∀ i, G i) ≃ₜ* ∀ j : Fin n, G (e.symm j) :=
    { Equiv.piCongrLeft' G e with
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_pi fun j ↦ by
        simpa [Equiv.piCongrLeft'_apply] using continuous_apply (e.symm j)
      continuous_invFun := continuous_pi fun i ↦ by
        change Continuous fun x : (∀ j : Fin n, G (e.symm j)) ↦
          (Equiv.piCongrLeft' G e).symm x i
        simp_rw [Equiv.piCongrLeft'_symm_apply]
        exact hcont_cast (e i) i (e.symm_apply_apply i) }
  exact of_continuousMulEquiv f.symm (key n _ fun j ↦ hG (e.symm j))

/-- A compact topological group is topologically Noetherian if and only if a given open subgroup
(equivalently, closed finite-index subgroup) is topologically Noetherian. -/
theorem iff_openSubgroup {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (U : OpenSubgroup G) :
    IsTopologicallyNoetherian G ↔ IsTopologicallyNoetherian U := by
  constructor
  · intro hG
    exact hG.closedSubgroup U.toSubgroup U.isClosed
  · intro hU
    let N : Subgroup G := U.toSubgroup.normalCore
    have hN_open : IsOpen (N : Set G) := by
      have _ : U.toSubgroup.FiniteIndex :=
        @Subgroup.finiteIndex_of_finite_quotient G _ U.toSubgroup
          (Subgroup.quotient_finite_of_isOpen U.toSubgroup U.isOpen)
      exact Subgroup.isOpen_of_isClosed_of_finiteIndex N
        (Subgroup.normalCore_isClosed U.toSubgroup U.isClosed)
    have hN_closed : IsClosed (N : Set G) := Subgroup.isClosed_of_isOpen N hN_open
    have _ : Finite (G ⧸ N) := Subgroup.quotient_finite_of_isOpen N hN_open
    have hN_le : N ≤ U.toSubgroup := Subgroup.normalCore_le U.toSubgroup
    have hN_closed_U : IsClosed ((N.subgroupOf U.toSubgroup) : Set U) :=
      hN_closed.preimage continuous_subtype_val
    have hNU_noeth : IsTopologicallyNoetherian (N.subgroupOf U.toSubgroup) :=
      hU.closedSubgroup (N.subgroupOf U.toSubgroup) hN_closed_U
    have hN_noeth : IsTopologicallyNoetherian N :=
      of_continuousMulEquiv (Subgroup.subgroupOfContinuousMulEquivOfLe hN_le) hNU_noeth
    exact extension N hN_closed hN_noeth (of_finite (G := G ⧸ N))

/-- A compact topological group is topologically Noetherian if and only if a given closed
finite-index subgroup is topologically Noetherian. -/
theorem iff_of_finiteIndex_isClosed {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (H : Subgroup G) [H.FiniteIndex]
    (hH_closed : IsClosed (H : Set G)) :
    IsTopologicallyNoetherian G ↔ IsTopologicallyNoetherian H := by
  let U : OpenSubgroup G := ⟨H, Subgroup.isOpen_of_isClosed_of_finiteIndex H hH_closed⟩
  exact iff_openSubgroup U

end IsTopologicallyNoetherian

end ProfiniteGrp

/-! ### 3. Topologically Finitely Generated Nilpotent Pro-$p$ Groups -/

namespace TauCeti.IsProP

open ProfiniteGrp

private theorem isTopologicallyNoetherian_of_commGroup_module_finite {p : ℕ} [Fact p.Prime]
    {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
    [TotallyDisconnectedSpace A] (hA : IsProP p A)
    (hmod : let _ := hA.module; Module.Finite ℤ_[p] (Additive A)) :
    IsTopologicallyNoetherian A := by
  let _ : Module ℤ_[p] (Additive A) := hA.module
  let _ : ContinuousSMul ℤ_[p] (Additive A) := hA.continuousSMul_module
  have _ : Module.Finite ℤ_[p] (Additive A) := hmod
  have hwf_sub : WellFoundedGT (Submodule ℤ_[p] (Additive A)) := inferInstance
  let f : ClosedSubgroup A → Submodule ℤ_[p] (Additive A) := fun K ↦
    { K.toSubgroup.toAddSubgroup with
      smul_mem' := fun r x hx ↦ by
        rw [hA.module_smul]
        exact hA.padicPow_mem K.isClosed' hx r }
  rw [isTopologicallyNoetherian_iff, wellFoundedGT_iff_monotone_chain_condition]
  intro a
  let b : ℕ →o Submodule ℤ_[p] (Additive A) :=
    ⟨fun n ↦ f (a n), fun _ _ hmn x hx ↦ a.monotone hmn hx⟩
  obtain ⟨n₀, hn₀⟩ := hwf_sub.monotone_chain_condition b
  refine ⟨n₀, fun m hm ↦ ClosedSubgroup.toSubgroup_injective (SetLike.ext fun x ↦ ?_)⟩
  have hmem := SetLike.ext_iff.mp (hn₀ m hm) (Additive.ofMul x)
  exact hmem

/-- **Abelian topologically finitely generated pro-`p` groups are topologically Noetherian**:
every closed subgroup of `A` is a `ℤ_[p]`-submodule of the finitely generated `ℤ_[p]`-module
`Additive A`, and `ℤ_[p]` is a Noetherian ring. -/
theorem isTopologicallyNoetherian_of_commGroup {p : ℕ} [Fact p.Prime] {A : Type*} [CommGroup A]
    [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [TotallyDisconnectedSpace A]
    (hA : IsProP p A) (hfg : IsTopologicallyFinitelyGenerated A) :
    IsTopologicallyNoetherian A :=
  hA.isTopologicallyNoetherian_of_commGroup_module_finite
    (hA.isTopologicallyFinitelyGenerated_iff_module_finite.mp hfg)

/-- **Nilpotent topologically finitely generated pro-`p` groups are topologically Noetherian.**
Descending induction along the closed lower central series reduces to the graded pieces
`γ_n / γ_{n+1}`, each of which is a finitely generated `ℤ_[p]`-module by
`TauCeti.IsProP.module_finite_lcsGradedPiece`. -/
theorem isTopologicallyNoetherian_of_isNilpotent {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (hG : IsProP p G) (hfg : IsTopologicallyFinitelyGenerated G) [Group.IsNilpotent G] :
    IsTopologicallyNoetherian G := by
  obtain ⟨c, hc⟩ :=
    Subgroup.nilpotent_iff_lowerCentralSeries.mp (inferInstance : Group.IsNilpotent G)
  have hstep : ∀ k ≤ c, IsTopologicallyNoetherian (closedLowerCentralSeries G (c - k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.sub_zero, closedLowerCentralSeries_eq_topologicalClosure, hc]
      have hbot_closed : IsClosed ((⊥ : Subgroup G) : Set G) := by simp
      rw [hbot_closed.subgroup_topologicalClosure_eq]
      exact IsTopologicallyNoetherian.of_subsingleton
    | succ k ih =>
      intro hk
      have ih' := ih (Nat.le_of_succ_le hk)
      let n := c - (k + 1)
      have hn_succ : n + 1 = c - k := by omega
      let H := closedLowerCentralSeries G n
      let N : Subgroup H := (closedLowerCentralSeries G (n + 1)).subgroupOf H
      have hN_le : closedLowerCentralSeries G (n + 1) ≤ H :=
        closedLowerCentralSeries_antitone (Nat.le_succ n)
      have hN_normal : N.Normal :=
        (closedLowerCentralSeries_normal (G := G) (n + 1)).subgroupOf H
      have hN_closed : IsClosed (N : Set H) :=
        (isClosed_closedLowerCentralSeries (G := G) (n + 1)).preimage continuous_subtype_val
      have hN_noeth : IsTopologicallyNoetherian N :=
        IsTopologicallyNoetherian.of_continuousMulEquiv
          (Subgroup.subgroupOfContinuousMulEquivOfLe hN_le).symm
          (hn_succ ▸ ih')
      let Q := pLowerCentralSeries 0 G n ⧸
        (pLowerCentralSeries 0 G (n + 1)).subgroupOf (pLowerCentralSeries 0 G n)
      have hQ_proP : IsProP p Q :=
        (hG.subgroup (pLowerCentralSeries 0 G n)).quotient _
      have hQ_mod :
          let _ := hQ_proP.module
          Module.Finite ℤ_[p] (Additive Q) := by
        have hfin := hG.module_finite_lcsGradedPiece hfg n
        rwa [hG.gradedPieceModule_def 0 n] at hfin
      have hQ_noeth : IsTopologicallyNoetherian Q :=
        hQ_proP.isTopologicallyNoetherian_of_commGroup_module_finite hQ_mod
      have hHeq : H = pLowerCentralSeries 0 G n := closedLowerCentralSeries_def G n
      have hNeq : closedLowerCentralSeries G (n + 1) = pLowerCentralSeries 0 G (n + 1) :=
        closedLowerCentralSeries_def G (n + 1)
      let eH : H ≃ₜ* pLowerCentralSeries 0 G n :=
        { toFun := fun x ↦ ⟨x.1, hHeq ▸ x.2⟩
          invFun := fun y ↦ ⟨y.1, hHeq.symm ▸ y.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl
          continuous_toFun := continuous_subtype_val.subtype_mk _
          continuous_invFun := continuous_subtype_val.subtype_mk _ }
      let eHN : (H ⧸ N) ≃ₜ* Q := by
        let f : H →* Q := (QuotientGroup.mk' _).comp eH.toMulEquiv.toMonoidHom
        have hf_cont : Continuous f := QuotientGroup.continuous_mk.comp eH.continuous
        have hf_surj : Function.Surjective f :=
          (QuotientGroup.mk'_surjective _).comp eH.surjective
        have hker : f.ker = N := by
          ext x
          rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
            QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
          change (eH x : G) ∈ pLowerCentralSeries 0 G (n + 1) ↔
            (x : G) ∈ closedLowerCentralSeries G (n + 1)
          have heHx : (eH x : G) = (x : G) := rfl
          rw [heHx, hNeq]
        let g : (H ⧸ N) ≃* Q :=
          (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
            (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)
        have hg_cont : Continuous g :=
          (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr hf_cont
        have hK_closed : IsClosed
            (((pLowerCentralSeries 0 G (n + 1)).subgroupOf (pLowerCentralSeries 0 G n)) :
              Set (pLowerCentralSeries 0 G n)) :=
          (hNeq ▸ isClosed_closedLowerCentralSeries (G := G) (n + 1)).preimage
            continuous_subtype_val
        have _ : T1Space Q := QuotientGroup.t1Space_iff.mpr hK_closed
        let _ : T2Space Q := IsTopologicalGroup.t2Space_iff_one_closed.mpr isClosed_singleton
        exact
          { g with
            continuous_toFun := hg_cont
            continuous_invFun := hg_cont.continuous_symm_of_equiv_compact_to_t2 }
      have hHN_noeth : IsTopologicallyNoetherian (H ⧸ N) :=
        IsTopologicallyNoetherian.of_continuousMulEquiv eHN.symm hQ_noeth
      exact IsTopologicallyNoetherian.extension N hN_closed hN_noeth hHN_noeth
  have htop : IsTopologicallyNoetherian (closedLowerCentralSeries G 0) := by
    have h0 := hstep c le_rfl
    rwa [Nat.sub_self] at h0
  rw [closedLowerCentralSeries_zero] at htop
  exact IsTopologicallyNoetherian.of_continuousMulEquiv
    (IsTopologicallyNoetherian.subgroupTopEquiv (G := G)) htop

end TauCeti.IsProP

/-! ### 4. Canonical Positive and Negative Witnesses -/

namespace ProfiniteGrp

open TauCeti

/-- Every closed subgroup of `Multiplicative ℤ_[p]` is either `⊥` or `padicIntLevel p k` for
some `k : ℕ`. -/
theorem padicInt_closedSubgroup_eq_bot_or_padicIntLevel (p : ℕ) [Fact p.Prime]
    (K : ClosedSubgroup (Multiplicative ℤ_[p])) :
    K.toSubgroup = ⊥ ∨ ∃ k : ℕ, K.toSubgroup = (padicIntLevel p k).toSubgroup := by
  let hP := isProP_multiplicative_padicInt p
  have hsmul : ∀ (r : ℤ_[p]) (x : ℤ_[p]),
      hP.padicPow (Multiplicative.ofAdd x) r = Multiplicative.ofAdd (r * x) := fun r x ↦ by
    let g : ℤ_[p] →+ ℤ_[p] := AddMonoidHom.mulRight x
    have hg : Continuous g := continuous_id.mul continuous_const
    have h1 : g 1 = x := one_mul x
    simpa [g, h1, mul_comm] using hP.padicPow_ofAdd_apply_one g hg r
  let I : Ideal ℤ_[p] :=
    { carrier := {x : ℤ_[p] | Multiplicative.ofAdd x ∈ K}
      zero_mem' := K.one_mem'
      add_mem' := fun hx hy ↦ K.mul_mem hx hy
      smul_mem' := fun r x hx ↦ by
        change Multiplicative.ofAdd (r * x) ∈ K
        rw [← hsmul r x]
        exact hP.padicPow_mem K.isClosed' hx r }
  by_cases hI : I = ⊥
  · left
    refine SetLike.ext fun x ↦ ?_
    rw [Subgroup.mem_bot]
    constructor
    · intro hx
      have hxI : x.toAdd ∈ I := hx
      rw [hI, Ideal.mem_bot] at hxI
      exact Multiplicative.toAdd.injective (hxI.trans toAdd_one.symm)
    · rintro rfl
      exact K.one_mem'
  · right
    obtain ⟨k, hk⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI
      (PadicInt.irreducible_p (p := p))
    refine ⟨k, SetLike.ext fun x ↦ ?_⟩
    change x ∈ K ↔ x ∈ padicIntLevel p k
    rw [mem_padicIntLevel_iff, ← Ideal.mem_span_singleton, ← hk]
    exact Iff.rfl

/-- For every prime `p`, the additive group `Multiplicative ℤ_[p]` is topologically
Noetherian. -/
theorem isTopologicallyNoetherian_multiplicative_padicInt (p : ℕ) [Fact p.Prime] :
    IsTopologicallyNoetherian (Multiplicative ℤ_[p]) :=
  (isProP_multiplicative_padicInt p).isTopologicallyNoetherian_of_commGroup
    (isTopologicallyFinitelyGenerated_multiplicative_padicInt p)

/-- An infinite product of nontrivial $T_1$ topological groups is not topologically
Noetherian. -/
theorem not_isTopologicallyNoetherian_pi_of_infinite {ι : Type*} [Infinite ι]
    {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, T1Space (G i)]
    [∀ i, Nontrivial (G i)] :
    ¬ IsTopologicallyNoetherian (∀ i, G i) := by
  classical
  intro hnoeth
  let e : ℕ ↪ ι := Infinite.natEmbedding ι
  let H : ℕ → Subgroup (∀ i, G i) := fun n ↦
    { carrier := {x | ∀ m, n ≤ m → x (e m) = 1}
      mul_mem' := fun hx hy m hm ↦ by simp [hx m hm, hy m hm]
      one_mem' := fun _ _ ↦ rfl
      inv_mem' := fun hx m hm ↦ by simp [hx m hm] }
  have hH_closed : ∀ n, IsClosed (H n : Set (∀ i, G i)) := fun n ↦ by
    have hset : (H n : Set (∀ i, G i)) = ⋂ m : {m : ℕ // n ≤ m},
        (fun x : ∀ i, G i ↦ x (e m.1)) ⁻¹' {1} := by
      ext x
      simp [H]
    rw [hset]
    exact isClosed_iInter fun m ↦ isClosed_singleton.preimage (continuous_apply (e m.1))
  have hH_mono : Monotone H := fun a b hab x hx m hm ↦ hx m (hab.trans hm)
  obtain ⟨n₀, hn₀⟩ := hnoeth.stabilizes hH_closed hH_mono
  have heq := hn₀ (n₀ + 1) (Nat.le_succ n₀)
  obtain ⟨g, hg⟩ := exists_ne (1 : G (e n₀))
  let x : ∀ i, G i := Pi.mulSingle (e n₀) g
  have hx_succ : x ∈ H (n₀ + 1) := fun m hm ↦ by
    have hne : e m ≠ e n₀ := fun h ↦
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self n₀) hm).ne' (e.injective h)
    exact Pi.mulSingle_eq_of_ne hne g
  have hx_n₀ : x ∈ H n₀ := heq ▸ hx_succ
  have h1 : x (e n₀) = 1 := hx_n₀ n₀ le_rfl
  dsimp only [x] at h1
  rw [Pi.mulSingle_eq_same] at h1
  exact hg h1

/-- An infinite product of nontrivial finite cyclic groups `Multiplicative (ZMod (p i))` is not
topologically Noetherian. -/
theorem not_isTopologicallyNoetherian_pi_zmod {ι : Type*} [Infinite ι] {p : ι → ℕ}
    [∀ i, Fact (1 < p i)] :
    ¬ IsTopologicallyNoetherian (∀ i, Multiplicative (ZMod (p i))) := by
  have hnt : ∀ i, Nontrivial (Multiplicative (ZMod (p i))) := fun i ↦ by
    have hlt : 1 < p i := Fact.out
    have : NeZero (p i) := ⟨by omega⟩
    have hne : (1 : ZMod (p i)) ≠ 0 := by
      intro h
      have hdvd : p i ∣ 1 := (ZMod.natCast_eq_zero_iff 1 (p i)).mp (Nat.cast_one.trans h)
      have hle : p i ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
      omega
    exact ⟨⟨Multiplicative.ofAdd 1, 1, fun h ↦ hne (congrArg Multiplicative.toAdd h)⟩⟩
  exact not_isTopologicallyNoetherian_pi_of_infinite

/-- The profinite integers `zHat` are not topologically Noetherian, as `zHat` decomposes
topologically as the infinite product `∀ ℓ : Nat.Primes, Multiplicative ℤ_[ℓ]`. -/
theorem not_isTopologicallyNoetherian_zHat : ¬ IsTopologicallyNoetherian zHat := by
  intro hz
  let e : zHat ≃ₜ* ∀ ℓ : Nat.Primes, Multiplicative ℤ_[ℓ] :=
    { toFun := fun x ℓ ↦ Multiplicative.ofAdd (zHat.ringEquivPiPadicInt (Additive.ofMul x) ℓ)
      invFun := fun f ↦
        Additive.toMul (zHat.ringEquivPiPadicInt.symm fun ℓ ↦ (f ℓ).toAdd)
      left_inv := fun x ↦
        congrArg Additive.toMul (zHat.ringEquivPiPadicInt.symm_apply_apply (Additive.ofMul x))
      right_inv := fun f ↦ funext fun ℓ ↦ by
        dsimp only
        simp
      map_mul' := fun x y ↦ funext fun ℓ ↦ by
        simp [map_add, ofAdd_add]
      continuous_toFun := continuous_pi fun ℓ ↦
        continuous_ofAdd.comp ((continuous_apply ℓ).comp
          (zHat.continuous_ringEquivPiPadicInt.comp continuous_ofMul))
      continuous_invFun := continuous_toMul.comp
        (zHat.continuous_ringEquivPiPadicInt_symm.comp
          (continuous_pi fun ℓ ↦ continuous_toAdd.comp (continuous_apply ℓ))) }
  have hpi : IsTopologicallyNoetherian (∀ ℓ : Nat.Primes, Multiplicative ℤ_[ℓ]) :=
    IsTopologicallyNoetherian.of_continuousMulEquiv e hz
  have hnt : ∀ ℓ : Nat.Primes, Nontrivial (Multiplicative ℤ_[ℓ]) := fun ℓ ↦
    ⟨⟨Multiplicative.ofAdd 1, 1, fun h ↦ one_ne_zero (congrArg Multiplicative.toAdd h)⟩⟩
  exact not_isTopologicallyNoetherian_pi_of_infinite hpi

end ProfiniteGrp
