module

public import PaperLib.Combinatorics.SlidingPuzzle.EdgeSwap
public import PaperLib.Combinatorics.SlidingPuzzle.ThreeCycle
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Data.Finite.Perm

/-!
# Return-Blank Holonomy, Bipartite Parity, Four-Cycle Ears, and Two-Component Classification

This module develops the return-blank holonomy subgroup `SimpleGraph.returnBlankSubgroup` of a
sliding-tile puzzle on a simple graph `G : SimpleGraph V`, four-cycle ear-extension lemmas, proper
`2`-coloring parity invariants and bipartite non-blank swap obstructions, pivot `3`-cycle
alternating holonomy criteria, and the complete two-component solvability classification and orbit
cardinality formulas on finite connected bipartite graphs:

1. **Return-blank holonomy subgroup (`def:sp_return_blank_subgroup`,
   `lem:sp_holonomy_subgroup_basic`)**:
   `SimpleGraph.returnBlankSubgroup G u₀` consists of closed-walk sliding permutations `w.slidePerm`
   for `w : G.Walk u₀ u₀`, lying inside `MulAction.stabilizer (Equiv.Perm V) u₀` and
   `G.edgeSwapSubgroup`, trivial on edgeless and acyclic graphs
   (`SimpleGraph.bot_returnBlankSubgroup`, `SimpleGraph.IsAcyclic.returnBlankSubgroup_eq_bot`),
   conjugate across walks (`SimpleGraph.Walk.map_conj_returnBlankSubgroup`), invariant under graph
   isomorphisms (`SimpleGraph.Iso.map_returnBlankSubgroup`), and governing same-blank reachability
   (`SimpleGraph.slidingReachable_and_eq_blank_iff_trans_symm_mem_returnBlankSubgroup`,
   `SimpleGraph.slidingReachable_iff_inv_mul_mem_returnBlankSubgroup`).
2. **Four-cycle holonomy and ear extensions (`lem:sp_four_cycle_ear_extension`)**:
   Every `4`-cycle produces a `3`-cycle in `G.returnBlankSubgroup`, giving `1`-vertex and `2`-vertex
   (adjacent and opposite) `4`-cycle ear-extension principles for `Equiv.Perm.ThreeCyclesIn`.
3. **Bipartite coloring parity invariants and obstructions (`prop:sp_two_coloring_walk_parity`,
   `thm:sp_bipartite_parity_obstruction`)**:
   Proper `2`-colorings equate walk-length parity, shortest-path distance sign, and endpoint color
   equality, defining the bipartite sign-coloring invariant `SimpleGraph.Coloring.bipartiteSignInv`,
   confining `G.returnBlankSubgroup u₀` to `alternatingGroup V`, and obstructing opposite-sign
   same-blank configurations and isolated non-blank swaps.
4. **Alternating holonomy and two-component classification (`thm:sp_pivot_three_cycle_holonomy`,
   `thm:sp_two_component_classification`)**:
   `ThreeCyclesIn` and pivot `3`-cycle generation identify `G.returnBlankSubgroup u₀` with
   `alternatingGroup V ⊓ MulAction.stabilizer (Equiv.Perm V) u₀` (isomorphic via
   `SimpleGraph.returnBlankSubgroupMulEquivAltCompl` to `alternatingGroup {v : V // v ≠ u₀}`),
   propagate across walks to every vertex, yield the `List.TFAE` solvability equivalence
   (`SimpleGraph.slidingReachable_tfae`) and `Xor` swap dichotomy, and partition configurations into
   at most two classes (exactly two of size `|V|! / 2` whenever `3 ≤ Fintype.card V`).

## Main declarations

- `SimpleGraph.returnBlankSubgroup`, `SimpleGraph.returnBlankSubgroup_def`,
  `SimpleGraph.mem_returnBlankSubgroup_iff`, `SimpleGraph.Walk.slidePerm_mem_returnBlankSubgroup`,
  `SimpleGraph.apply_eq_self_of_mem_returnBlankSubgroup`,
  `SimpleGraph.returnBlankSubgroup_le_stabilizer`,
  `SimpleGraph.returnBlankSubgroup_le_edgeSwapSubgroup`, `SimpleGraph.returnBlankSubgroup_mono`,
  `SimpleGraph.bot_returnBlankSubgroup`, `SimpleGraph.IsAcyclic.returnBlankSubgroup_eq_bot`,
  `SimpleGraph.Walk.conj_mem_returnBlankSubgroup_iff`,
  `SimpleGraph.Walk.map_conj_returnBlankSubgroup`,
  `SimpleGraph.Iso.permCongr_mem_returnBlankSubgroup_iff`,
  `SimpleGraph.Iso.map_returnBlankSubgroup`,
  `SimpleGraph.slidingReachable_and_eq_blank_iff_trans_symm_mem_returnBlankSubgroup`,
  `SimpleGraph.slidingReachable_iff_inv_mul_mem_returnBlankSubgroup`
- `SimpleGraph.fourCycle_threeCycle_mem_returnBlankSubgroup`,
  `SimpleGraph.swap_mul_swap_mem_returnBlankSubgroup_of_fourCycle`,
  `SimpleGraph.threeCyclesIn_returnBlankSubgroup_insert`,
  `SimpleGraph.threeCyclesIn_returnBlankSubgroup_insert_two`,
  `SimpleGraph.threeCyclesIn_returnBlankSubgroup_insert_two_opp`
- `SimpleGraph.Coloring.val_add_length_mod_two_eq`, `SimpleGraph.Coloring.even_length_iff_eq`,
  `SimpleGraph.Coloring.eq_iff_neg_one_pow_length`, `SimpleGraph.Coloring.eq_iff_neg_one_pow_dist`,
  `SimpleGraph.Walk.sign_slidePerm_eq_one_iff_coloring_eq`,
  `SimpleGraph.IsBipartite.even_length_of_closed_walk`,
  `SimpleGraph.IsBipartite.sign_slidePerm_of_closed`,
  `SimpleGraph.IsBipartite.returnBlankSubgroup_le_alternatingGroup`,
  `SimpleGraph.IsBipartite.returnBlankSubgroup_le_alternatingGroup_inf_stabilizer`,
  `SimpleGraph.Coloring.bipartiteSignInv`, `SimpleGraph.SlidingReachable.bipartiteSignInv_eq`,
  `SimpleGraph.SlidingReachable.sign_symm_trans_eq_one_iff_coloring_eq`,
  `SimpleGraph.SlidingReachable.sign_trans_symm_eq_one_iff_coloring_eq`,
  `SimpleGraph.SlidingReachable.sign_mul_inv_eq_one_iff_coloring_eq`,
  `SimpleGraph.SlidingReachable.sign_mul_inv_eq_neg_one_pow_dist`,
  `SimpleGraph.IsBipartite.not_slidingReachable_of_symm_blank_eq_of_sign_eq_neg`,
  `SimpleGraph.IsBipartite.not_slidingReachable_swap_trans`,
  `SimpleGraph.IsBipartite.not_slidingReachable_mul_swap`,
  `SimpleGraph.IsBipartite.not_slidingReachable_trans_swap`,
  `SimpleGraph.IsBipartite.not_slidingReachable_swap_mul`
- `SimpleGraph.mem_returnBlankSubgroup_iff_alt_and_fix_of_threeCycles`,
  `SimpleGraph.mem_returnBlankSubgroup_iff_alt_and_fix_of_pivot`,
  `SimpleGraph.returnBlankSubgroup_eq_alternatingGroup_inf_stabilizer_of_pivot`,
  `SimpleGraph.returnBlankSubgroupMulEquivAltCompl`,
  `SimpleGraph.mem_returnBlankSubgroup_iff_of_walk_alt`,
  `SimpleGraph.Preconnected.returnBlankSubgroup_eq_alternating_inf_stabilizer`,
  `SimpleGraph.slidingReachable_iff_sign_symm_trans_iff_coloring_eq_of_returnBlank`,
  `SimpleGraph.slidingReachable_iff_coloring_of_returnBlank`,
  `SimpleGraph.slidingReachable_iff_bipartiteSignInv_eq_of_returnBlank`,
  `SimpleGraph.slidingReachable_iff_sign_eq_pow_dist_of_returnBlank`,
  `SimpleGraph.slidingReachable_tfae`,
  `SimpleGraph.slidingReachable_one_iff_coloring_of_returnBlank`,
  `SimpleGraph.slidingReachable_one_iff_sign_eq_pow_dist_of_returnBlank`,
  `SimpleGraph.xor_slidingReachable_swap_mul`, `SimpleGraph.slidingReachable_or_swap_mul`,
  `SimpleGraph.slidingReachable_odd_iff_not_one_of_returnBlank`,
  `SimpleGraph.slidingReachable_one_or_odd_of_returnBlank`,
  `SimpleGraph.card_quotient_slidingSetoid_le_two`,
  `SimpleGraph.card_quotient_slidingSetoid_eq_two`,
  `SimpleGraph.two_mul_natCard_slidingReachable_eq_factorial_of_returnBlank`,
  `SimpleGraph.natCard_slidingReachable_eq_factorial_div_two_of_returnBlank`,
  `SimpleGraph.natCard_slidingReachable_one_of_returnBlank`,
  `SimpleGraph.natCard_slidingReachable_odd_of_returnBlank`
-/

@[expose] public section

namespace SimpleGraph

/-! ### Return-blank holonomy subgroup -/

section ReturnBlankSubgroup

variable {V W T : Type*} [DecidableEq V]

/-- Mapping a walk along a subgraph inclusion `h : G ≤ G'` preserves its induced sliding
permutation `Walk.slidePerm`. -/
@[simp, grind =]
theorem Walk.slidePerm_mapLe {G G' : SimpleGraph V} (h : G ≤ G') {u v : V} (w : G.Walk u v) :
    (w.mapLe h).slidePerm = w.slidePerm := by
  induction w with
  | nil => simp
  | cons _ _ ih => simp [ih]

/-- The return-blank holonomy subgroup of `Equiv.Perm V` at a base vertex `u₀ : V` on `G`,
consisting of all vertex permutations `w.slidePerm` induced by closed walks `w : G.Walk u₀ u₀`. -/
def returnBlankSubgroup (G : SimpleGraph V) (u₀ : V) : Subgroup (Equiv.Perm V) where
  carrier := {σ | ∃ w : G.Walk u₀ u₀, σ = w.slidePerm}
  one_mem' := ⟨.nil, Walk.slidePerm_nil.symm⟩
  mul_mem' := by
    rintro _ _ ⟨w₁, rfl⟩ ⟨w₂, rfl⟩
    exact ⟨w₁.append w₂, (w₁.slidePerm_append w₂).symm⟩
  inv_mem' := by
    rintro _ ⟨w, rfl⟩
    exact ⟨w.reverse, w.slidePerm_reverse.symm⟩

/-- Carrier expansion of `SimpleGraph.returnBlankSubgroup`. -/
theorem returnBlankSubgroup_def (G : SimpleGraph V) (u₀ : V) :
    (G.returnBlankSubgroup u₀ : Set (Equiv.Perm V)) =
      {σ | ∃ w : G.Walk u₀ u₀, σ = w.slidePerm} :=
  rfl

/-- Membership in `G.returnBlankSubgroup u₀` holds iff `σ = w.slidePerm` for some closed walk
`w : G.Walk u₀ u₀`. -/
@[simp, grind =]
theorem mem_returnBlankSubgroup_iff {G : SimpleGraph V} {u₀ : V} {σ : Equiv.Perm V} :
    σ ∈ G.returnBlankSubgroup u₀ ↔ ∃ w : G.Walk u₀ u₀, σ = w.slidePerm :=
  Iff.rfl

/-- The sliding permutation `w.slidePerm` of any closed walk `w : G.Walk u₀ u₀` belongs to
`G.returnBlankSubgroup u₀`. -/
theorem Walk.slidePerm_mem_returnBlankSubgroup {G : SimpleGraph V} {u₀ : V} (w : G.Walk u₀ u₀) :
    w.slidePerm ∈ G.returnBlankSubgroup u₀ :=
  ⟨w, rfl⟩

/-- Every permutation in `G.returnBlankSubgroup u₀` fixes the base vertex `u₀`. -/
theorem apply_eq_self_of_mem_returnBlankSubgroup {G : SimpleGraph V} {u₀ : V} {σ : Equiv.Perm V}
    (hσ : σ ∈ G.returnBlankSubgroup u₀) :
    σ u₀ = u₀ := by
  obtain ⟨w, rfl⟩ := hσ
  exact w.slidePerm_terminal

/-- `G.returnBlankSubgroup u₀` is contained in `MulAction.stabilizer (Equiv.Perm V) u₀`. -/
theorem returnBlankSubgroup_le_stabilizer (G : SimpleGraph V) (u₀ : V) :
    G.returnBlankSubgroup u₀ ≤ MulAction.stabilizer (Equiv.Perm V) u₀ :=
  fun _ hσ ↦ MulAction.mem_stabilizer_iff.mpr (apply_eq_self_of_mem_returnBlankSubgroup hσ)

/-- `G.returnBlankSubgroup u₀` is contained in the unconstrained edge-transposition subgroup
`G.edgeSwapSubgroup`. -/
theorem returnBlankSubgroup_le_edgeSwapSubgroup (G : SimpleGraph V) (u₀ : V) :
    G.returnBlankSubgroup u₀ ≤ G.edgeSwapSubgroup := by
  rintro _ ⟨w, rfl⟩
  exact w.slidePerm_mem_edgeSwapSubgroup

/-- Monotonicity of `SimpleGraph.returnBlankSubgroup` with respect to subgraph inclusion
`G ≤ G'`. -/
@[gcongr, mono]
theorem returnBlankSubgroup_mono {G G' : SimpleGraph V} {u₀ : V} (h : G ≤ G') :
    G.returnBlankSubgroup u₀ ≤ G'.returnBlankSubgroup u₀ := by
  rintro _ ⟨w, rfl⟩
  exact ⟨w.mapLe h, (w.slidePerm_mapLe h).symm⟩

/-- On the edgeless graph `⊥`, the return-blank holonomy subgroup at every vertex `u₀` is `⊥`. -/
@[simp, grind =]
theorem bot_returnBlankSubgroup {u₀ : V} : (⊥ : SimpleGraph V).returnBlankSubgroup u₀ = ⊥ :=
  eq_bot_iff.mpr ((bot_edgeSwapSubgroup (V := V)) ▸ returnBlankSubgroup_le_edgeSwapSubgroup ⊥ u₀)

/-- On any acyclic graph (forest or tree), the return-blank holonomy subgroup at every vertex is
trivial (`⊥`). -/
theorem IsAcyclic.returnBlankSubgroup_eq_bot {G : SimpleGraph V} (hacyc : G.IsAcyclic) (u₀ : V) :
    G.returnBlankSubgroup u₀ = ⊥ := by
  ext σ
  simp only [mem_returnBlankSubgroup_iff, Subgroup.mem_bot]
  refine ⟨?_, fun h ↦ ⟨Walk.nil, h⟩⟩
  rintro ⟨w, rfl⟩
  rw [hacyc.walk_slidePerm_eq_toPath w]
  have hnil : w.toPath = ⟨Walk.nil, Walk.IsPath.nil⟩ := (hacyc.subsingleton_path u₀ u₀).elim _ _
  rw [hnil]
  rfl

/-- Basepoint conjugation along a walk `p : G.Walk u₀ u₁` identifies membership in
`G.returnBlankSubgroup u₁` with membership of `p.slidePerm * σ * p.slidePerm⁻¹` in
`G.returnBlankSubgroup u₀`. -/
theorem Walk.conj_mem_returnBlankSubgroup_iff {G : SimpleGraph V} {u₀ u₁ : V} (p : G.Walk u₀ u₁)
    {σ : Equiv.Perm V} :
    p.slidePerm * σ * p.slidePerm⁻¹ ∈ G.returnBlankSubgroup u₀ ↔ σ ∈ G.returnBlankSubgroup u₁ := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨(p.reverse.append q).append p, ?_⟩
    rw [slidePerm_append, slidePerm_append, slidePerm_reverse, ← hq]
    group
  · rintro ⟨q, rfl⟩
    refine ⟨(p.append q).append p.reverse, ?_⟩
    rw [slidePerm_append, slidePerm_append, slidePerm_reverse]

/-- Subgroup-level basepoint conjugacy along `p : G.Walk u₀ u₁`: mapping `G.returnBlankSubgroup u₁`
under `MulAut.conj p.slidePerm` yields `G.returnBlankSubgroup u₀`. -/
theorem Walk.map_conj_returnBlankSubgroup {G : SimpleGraph V} {u₀ u₁ : V} (p : G.Walk u₀ u₁) :
    (G.returnBlankSubgroup u₁).map (MulAut.conj p.slidePerm).toMonoidHom =
      G.returnBlankSubgroup u₀ := by
  ext σ
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine ⟨?_, fun hσ ↦ ?_⟩
  · rintro ⟨τ, hτ, rfl⟩
    exact (p.conj_mem_returnBlankSubgroup_iff).mpr hτ
  · refine ⟨p.slidePerm⁻¹ * σ * p.slidePerm, ?_, by group⟩
    have hrev : p.reverse.slidePerm * σ * p.reverse.slidePerm⁻¹ ∈ G.returnBlankSubgroup u₁ :=
      (p.reverse.conj_mem_returnBlankSubgroup_iff).mpr hσ
    simpa using hrev

/-- Pointwise transport of `returnBlankSubgroup` along a graph isomorphism `φ : G ≃g H`. -/
theorem Iso.permCongr_mem_returnBlankSubgroup_iff [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) (u₀ : V) (σ : Equiv.Perm V) :
    φ.toEquiv.permCongr σ ∈ H.returnBlankSubgroup (φ u₀) ↔ σ ∈ G.returnBlankSubgroup u₀ := by
  constructor
  · rintro ⟨q, hq⟩
    have hu₀ : φ.symm (φ u₀) = u₀ := φ.symm_apply_apply u₀
    refine ⟨(q.map φ.symm.toHom).copy hu₀ hu₀, ?_⟩
    rw [Walk.slidePerm_copy, Walk.slidePerm_map_iso, ← hq]
    ext x
    simp only [Equiv.permCongr_apply]
    change σ x = φ.symm (φ (σ (φ.symm (φ x))))
    simp only [RelIso.symm_apply_apply]
  · rintro ⟨w, rfl⟩
    exact ⟨w.map φ.toHom, (w.slidePerm_map_iso φ).symm⟩

/-- Subgroup-level transport of `returnBlankSubgroup` along a graph isomorphism `φ : G ≃g H`. -/
theorem Iso.map_returnBlankSubgroup [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (u₀ : V) :
    (G.returnBlankSubgroup u₀).map φ.toEquiv.permCongrHom =
      H.returnBlankSubgroup (φ u₀) := by
  ext τ
  simp only [Subgroup.mem_map]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact (φ.permCongr_mem_returnBlankSubgroup_iff u₀ σ).mpr hσ
  · intro hτ
    refine ⟨φ.toEquiv.symm.permCongr τ, ?_, ?_⟩
    · rw [← φ.permCongr_mem_returnBlankSubgroup_iff u₀]
      have hcancel : φ.toEquiv.permCongr (φ.toEquiv.symm.permCongr τ) = τ := by
        ext x; simp [Equiv.permCongr_apply]
      rwa [hcancel]
    · ext x; simp [Equiv.permCongrHom_coe, Equiv.permCongr_apply]

/-- General blank-preserving reachability bridge on `V ≃ T`: starting from `C₁` with
`C₁ u₀ = blank`, a configuration `C₂ : V ≃ T` is reachable from `C₁` and also places `blank` at
`u₀` if and only if `C₂.trans C₁.symm ∈ G.returnBlankSubgroup u₀`. -/
theorem slidingReachable_and_eq_blank_iff_trans_symm_mem_returnBlankSubgroup {G : SimpleGraph V}
    {u₀ : V} {blank : T} {C₁ C₂ : V ≃ T} (h₁ : C₁ u₀ = blank) :
    G.SlidingReachable blank C₁ C₂ ∧ C₂ u₀ = blank ↔
      C₂.trans C₁.symm ∈ G.returnBlankSubgroup u₀ := by
  constructor
  · rintro ⟨hreach, h₂⟩
    obtain ⟨w, hC₂⟩ := slidingReachable_iff_exists_walk.mp hreach
    refine ⟨w.copy (C₁.symm_apply_eq.mpr h₁.symm) (C₂.symm_apply_eq.mpr h₂.symm), ?_⟩
    ext x
    simp [hC₂]
  · rintro ⟨w, hw⟩
    have hC₂ : C₂ = w.slideEquiv C₁ :=
      Equiv.ext fun x ↦ by simpa using congrArg C₁ (DFunLike.congr_fun hw x)
    rw [hC₂]
    exact ⟨w.slidingReachable_slideEquiv h₁, w.slideEquiv_blank_terminal h₁⟩

/-- Blank-fixing reachability bridge on `Equiv.Perm V`: when both `C₁` and `C₂` place `blank` at
`u₀`, `G.SlidingReachable blank C₁ C₂` holds if and only if `C₁⁻¹ * C₂ ∈ G.returnBlankSubgroup u₀`.
-/
theorem slidingReachable_iff_inv_mul_mem_returnBlankSubgroup {G : SimpleGraph V} {u₀ blank : V}
    {C₁ C₂ : Equiv.Perm V} (h₁ : C₁ u₀ = blank) (h₂ : C₂ u₀ = blank) :
    G.SlidingReachable blank C₁ C₂ ↔ C₁⁻¹ * C₂ ∈ G.returnBlankSubgroup u₀ := by
  have hmul : C₂.trans C₁.symm = C₁⁻¹ * C₂ := Equiv.ext fun _ ↦ rfl
  rw [← hmul, ← slidingReachable_and_eq_blank_iff_trans_symm_mem_returnBlankSubgroup h₁,
    and_iff_left h₂]

end ReturnBlankSubgroup

/-! ### Four-cycle holonomy and ear-extension principles -/

section FourCycleEarExtensions

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- Every `4`-cycle `u - v - y - w - u` with `u ≠ y` contributes `Equiv.swap v y * Equiv.swap y w`
to `G.returnBlankSubgroup u`. -/
theorem fourCycle_threeCycle_mem_returnBlankSubgroup {u v y w : V} (huy : u ≠ y)
    (huv : G.Adj u v) (hvy : G.Adj v y) (hyw : G.Adj y w) (hwu : G.Adj w u) :
    Equiv.swap v y * Equiv.swap y w ∈ G.returnBlankSubgroup u :=
  ⟨Walk.cons huv (Walk.cons hvy (Walk.cons hyw (Walk.cons hwu Walk.nil))),
    (Walk.slidePerm_fourCycle huv hvy hyw hwu huy).symm⟩

/-- Given a `4`-cycle `a - b - c - d - a` and a walk `p : G.Walk u₀ a` avoiding `b`, `c`, and `d`,
the product `Equiv.swap b c * Equiv.swap c d` lies in `G.returnBlankSubgroup u₀`. -/
theorem swap_mul_swap_mem_returnBlankSubgroup_of_fourCycle {u₀ a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (p : G.Walk u₀ a) (hb : b ∉ p.support) (hc : c ∉ p.support) (hd : d ∉ p.support) :
    Equiv.swap b c * Equiv.swap c d ∈ G.returnBlankSubgroup u₀ := by
  have hac : a ≠ c := fun hEq ↦ hc (hEq ▸ p.end_mem_support)
  have hc4 : Equiv.swap b c * Equiv.swap c d ∈ G.returnBlankSubgroup a :=
    fourCycle_threeCycle_mem_returnBlankSubgroup hac hab hbc hcd hda
  have hconj :
      p.slidePerm * (Equiv.swap b c * Equiv.swap c d) * p.slidePerm⁻¹ ∈
        G.returnBlankSubgroup u₀ :=
    (p.conj_mem_returnBlankSubgroup_iff).mpr hc4
  rw [Equiv.Perm.conj_threeCycle, p.slidePerm_apply_of_notMem_support hb,
    p.slidePerm_apply_of_notMem_support hc, p.slidePerm_apply_of_notMem_support hd] at hconj
  exact hconj

/-- **1-vertex `4`-cycle ear extension**: if `S` is `3`-cycle closed in `G.returnBlankSubgroup u₀`
and a new vertex `y ∉ insert u₀ S` forms a `4`-cycle `u - v - y - w - u` with distinct
`v, w ∈ insert u₀ S` and a walk `P : G.Walk u₀ u` supported in `insert u₀ S`, then `insert y S` is
`3`-cycle closed in `G.returnBlankSubgroup u₀`. -/
theorem threeCyclesIn_returnBlankSubgroup_insert {u₀ : V} {S : Set V}
    (hS : Equiv.Perm.ThreeCyclesIn (G.returnBlankSubgroup u₀) S)
    {y u v w : V} (hyS : y ∉ S) (hyu₀ : y ≠ u₀)
    (hv : v ∈ insert u₀ S) (hw : w ∈ insert u₀ S) (hvw : v ≠ w)
    (huv : G.Adj u v) (hvy : G.Adj v y) (hyw : G.Adj y w) (hwu : G.Adj w u)
    (P : G.Walk u₀ u) (hP : ∀ z ∈ P.support, z ∈ insert u₀ S) :
    Equiv.Perm.ThreeCyclesIn (G.returnBlankSubgroup u₀) (insert y S) := by
  have hyNotIns : y ∉ insert u₀ S := by simp [hyu₀, hyS]
  have huy : u ≠ y := fun h ↦ hyNotIns (h ▸ hP u P.end_mem_support)
  have hcyc : Equiv.swap v y * Equiv.swap y w ∈ G.returnBlankSubgroup u :=
    fourCycle_threeCycle_mem_returnBlankSubgroup huy huv hvy hyw hwu
  have hconj :
      P.slidePerm * (Equiv.swap v y * Equiv.swap y w) * P.slidePerm⁻¹ ∈
        G.returnBlankSubgroup u₀ :=
    (P.conj_mem_returnBlankSubgroup_iff).mpr hcyc
  have hy_fix : P.slidePerm y = y :=
    P.slidePerm_apply_of_notMem_support fun hyP ↦ hyNotIns (hP y hyP)
  set v' : V := P.slidePerm v
  set w' : V := P.slidePerm w
  have hv'_ne_u₀ : v' ≠ u₀ := fun h ↦
    huv.ne.symm (P.slidePerm.injective (h.trans P.slidePerm_terminal.symm))
  have hw'_ne_u₀ : w' ≠ u₀ := fun h ↦
    hwu.ne (P.slidePerm.injective (h.trans P.slidePerm_terminal.symm))
  have hv'S : v' ∈ S :=
    (Set.mem_insert_iff.mp (P.slidePerm_mem_of_support_subset hP hv)).resolve_left hv'_ne_u₀
  have hw'S : w' ∈ S :=
    (Set.mem_insert_iff.mp (P.slidePerm_mem_of_support_subset hP hw)).resolve_left hw'_ne_u₀
  have hvw' : v' ≠ w' := P.slidePerm.injective.ne hvw
  have hv'y : v' ≠ y := fun h ↦ hyS (h ▸ hv'S)
  have hyw' : y ≠ w' := fun h ↦ hyS (h.symm ▸ hw'S)
  have hγ : Equiv.swap w' v' * Equiv.swap v' y ∈ G.returnBlankSubgroup u₀ := by
    rw [Equiv.Perm.conj_threeCycle, hy_fix] at hconj
    rw [← Equiv.Perm.threeCycle_rot_right hv'y hyw' hvw']
    exact hconj
  exact hS.insert_of_mem_threeCycle hw'S hv'S hvw'.symm hγ

private lemma threeCyclesIn_insert_two_of_seed {H : Subgroup (Equiv.Perm V)} {S : Set V}
    (hS : Equiv.Perm.ThreeCyclesIn H S)
    (h3 : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ b ≠ c ∧ a ≠ c)
    {y₁ y₂ w' : V} (hy₁S : y₁ ∉ S) (hy₂S : y₂ ∉ S) (hy₁y₂ : y₁ ≠ y₂) (hw'S : w' ∈ S)
    (hγ : Equiv.swap y₁ y₂ * Equiv.swap y₂ w' ∈ H) :
    Equiv.Perm.ThreeCyclesIn H (insert y₁ (insert y₂ S)) := by
  refine Equiv.Perm.threeCyclesIn_of_pivot hy₁y₂ fun x hx hxy₁ hxy₂ ↦ ?_
  have hxS : x ∈ S :=
    (Set.mem_insert_iff.mp ((Set.mem_insert_iff.mp hx).resolve_left hxy₁)).resolve_left hxy₂
  by_cases hxw' : x = w'
  · subst hxw'; exact hγ
  · have hexz : ∃ z ∈ S, z ≠ w' ∧ z ≠ x := by
      obtain ⟨a, ha, b, hb, c, hc, hab, hbc, hac⟩ := h3
      by_cases haw : a = w'
      · by_cases hbx : b = x
        · exact ⟨c, hc, fun h ↦ hac (haw.trans h.symm), fun h ↦ hbc (hbx.trans h.symm)⟩
        · exact ⟨b, hb, fun h ↦ hab (haw.trans h.symm), hbx⟩
      · by_cases hax : a = x
        · by_cases hbw : b = w'
          · exact ⟨c, hc, fun h ↦ hbc (hbw.trans h.symm), fun h ↦ hac (hax.trans h.symm)⟩
          · exact ⟨b, hb, hbw, fun h ↦ hab (hax.trans h.symm)⟩
        · exact ⟨a, ha, haw, hax⟩
    obtain ⟨z, hzS, hzw', hzx⟩ := hexz
    let δ : Equiv.Perm V := Equiv.swap w' x * Equiv.swap x z
    have hδ : δ ∈ H := hS w' hw'S x hxS z hzS (Ne.symm hxw') hzx.symm hzw'.symm
    have hδy₁ : δ y₁ = y₁ := by
      have h1 : y₁ ≠ w' := fun h ↦ hy₁S (h ▸ hw'S)
      have h2 : y₁ ≠ x := fun h ↦ hy₁S (h ▸ hxS)
      have h3' : y₁ ≠ z := fun h ↦ hy₁S (h ▸ hzS)
      simp [δ, Equiv.swap_apply_of_ne_of_ne h2 h3', Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hδy₂ : δ y₂ = y₂ := by
      have h1 : y₂ ≠ w' := fun h ↦ hy₂S (h ▸ hw'S)
      have h2 : y₂ ≠ x := fun h ↦ hy₂S (h ▸ hxS)
      have h3' : y₂ ≠ z := fun h ↦ hy₂S (h ▸ hzS)
      simp [δ, Equiv.swap_apply_of_ne_of_ne h2 h3', Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hδw' : δ w' = x := by
      simp [δ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hxw') hzw'.symm]
    have hconj : δ * (Equiv.swap y₁ y₂ * Equiv.swap y₂ w') * δ⁻¹ =
        Equiv.swap y₁ y₂ * Equiv.swap y₂ x := by
      rw [Equiv.Perm.conj_threeCycle, hδy₁, hδy₂, hδw']
    rw [← hconj]
    exact H.mul_mem (H.mul_mem hδ hγ) (H.inv_mem hδ)

/-- **2-vertex `4`-cycle ear extension (adjacent new vertices)**: if `S` is `3`-cycle closed in
`G.returnBlankSubgroup u₀` with at least three vertices, and new vertices `y₁, y₂ ∉ insert u₀ S`
form a `4`-cycle `u - y₁ - y₂ - w - u` with `w ∈ insert u₀ S` and a walk `P : G.Walk u₀ u`
supported in `insert u₀ S`, then `insert y₁ (insert y₂ S)` is `3`-cycle closed in
`G.returnBlankSubgroup u₀`. -/
theorem threeCyclesIn_returnBlankSubgroup_insert_two {u₀ : V} {S : Set V}
    (hS : Equiv.Perm.ThreeCyclesIn (G.returnBlankSubgroup u₀) S)
    (h3 : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ b ≠ c ∧ a ≠ c)
    {y₁ y₂ u w : V} (hy₁S : y₁ ∉ S) (hy₂S : y₂ ∉ S) (hy₁u₀ : y₁ ≠ u₀) (hy₂u₀ : y₂ ≠ u₀)
    (hw : w ∈ insert u₀ S)
    (huy₁ : G.Adj u y₁) (hy₁y₂ : G.Adj y₁ y₂) (hy₂w : G.Adj y₂ w) (hwu : G.Adj w u)
    (P : G.Walk u₀ u) (hP : ∀ z ∈ P.support, z ∈ insert u₀ S) :
    Equiv.Perm.ThreeCyclesIn (G.returnBlankSubgroup u₀) (insert y₁ (insert y₂ S)) := by
  have hy₁NotIns : y₁ ∉ insert u₀ S := by simp [hy₁u₀, hy₁S]
  have hy₂NotIns : y₂ ∉ insert u₀ S := by simp [hy₂u₀, hy₂S]
  have huy₂ : u ≠ y₂ := fun h ↦ hy₂NotIns (h ▸ hP u P.end_mem_support)
  have hcyc : Equiv.swap y₁ y₂ * Equiv.swap y₂ w ∈ G.returnBlankSubgroup u :=
    fourCycle_threeCycle_mem_returnBlankSubgroup huy₂ huy₁ hy₁y₂ hy₂w hwu
  have hconj :
      P.slidePerm * (Equiv.swap y₁ y₂ * Equiv.swap y₂ w) * P.slidePerm⁻¹ ∈
        G.returnBlankSubgroup u₀ :=
    (P.conj_mem_returnBlankSubgroup_iff).mpr hcyc
  have hy₁_fix : P.slidePerm y₁ = y₁ :=
    P.slidePerm_apply_of_notMem_support fun h ↦ hy₁NotIns (hP y₁ h)
  have hy₂_fix : P.slidePerm y₂ = y₂ :=
    P.slidePerm_apply_of_notMem_support fun h ↦ hy₂NotIns (hP y₂ h)
  set w' : V := P.slidePerm w
  have hw'_ne_u₀ : w' ≠ u₀ := fun h ↦
    hwu.ne (P.slidePerm.injective (h.trans P.slidePerm_terminal.symm))
  have hw'S : w' ∈ S :=
    (Set.mem_insert_iff.mp (P.slidePerm_mem_of_support_subset hP hw)).resolve_left hw'_ne_u₀
  rw [Equiv.Perm.conj_threeCycle, hy₁_fix, hy₂_fix] at hconj
  exact threeCyclesIn_insert_two_of_seed hS h3 hy₁S hy₂S hy₁y₂.ne hw'S hconj

/-- **2-vertex `4`-cycle ear extension (opposite new vertices)**: if `S` is `3`-cycle closed in
`G.returnBlankSubgroup u₀` with at least three vertices, and distinct new vertices
`y₁, y₂ ∉ insert u₀ S` sit opposite on a `4`-cycle `u - y₁ - w - y₂ - u` with `w ∈ insert u₀ S`,
`u ≠ w`, and a walk `P : G.Walk u₀ u` supported in `insert u₀ S`, then `insert y₁ (insert y₂ S)` is
`3`-cycle closed in `G.returnBlankSubgroup u₀`. -/
theorem threeCyclesIn_returnBlankSubgroup_insert_two_opp {u₀ : V} {S : Set V}
    (hS : Equiv.Perm.ThreeCyclesIn (G.returnBlankSubgroup u₀) S)
    (h3 : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ b ≠ c ∧ a ≠ c)
    {y₁ y₂ u w : V} (hy₁S : y₁ ∉ S) (hy₂S : y₂ ∉ S) (hy₁u₀ : y₁ ≠ u₀) (hy₂u₀ : y₂ ≠ u₀)
    (hy₁y₂ : y₁ ≠ y₂) (huw : u ≠ w) (hw : w ∈ insert u₀ S)
    (huy₁ : G.Adj u y₁) (hy₁w : G.Adj y₁ w) (hwy₂ : G.Adj w y₂) (hy₂u : G.Adj y₂ u)
    (P : G.Walk u₀ u) (hP : ∀ z ∈ P.support, z ∈ insert u₀ S) :
    Equiv.Perm.ThreeCyclesIn (G.returnBlankSubgroup u₀) (insert y₁ (insert y₂ S)) := by
  have hy₁NotIns : y₁ ∉ insert u₀ S := by simp [hy₁u₀, hy₁S]
  have hy₂NotIns : y₂ ∉ insert u₀ S := by simp [hy₂u₀, hy₂S]
  have hcyc : Equiv.swap y₁ w * Equiv.swap w y₂ ∈ G.returnBlankSubgroup u :=
    fourCycle_threeCycle_mem_returnBlankSubgroup huw huy₁ hy₁w hwy₂ hy₂u
  have hcyc_inv : Equiv.swap y₁ y₂ * Equiv.swap y₂ w ∈ G.returnBlankSubgroup u := by
    rw [← Equiv.Perm.threeCycle_inv_eq hy₁w.ne hwy₂.ne hy₁y₂]
    exact inv_mem hcyc
  have hconj :
      P.slidePerm * (Equiv.swap y₁ y₂ * Equiv.swap y₂ w) * P.slidePerm⁻¹ ∈
        G.returnBlankSubgroup u₀ :=
    (P.conj_mem_returnBlankSubgroup_iff).mpr hcyc_inv
  have hy₁_fix : P.slidePerm y₁ = y₁ :=
    P.slidePerm_apply_of_notMem_support fun h ↦ hy₁NotIns (hP y₁ h)
  have hy₂_fix : P.slidePerm y₂ = y₂ :=
    P.slidePerm_apply_of_notMem_support fun h ↦ hy₂NotIns (hP y₂ h)
  set w' : V := P.slidePerm w
  have hw'_ne_u₀ : w' ≠ u₀ := fun h ↦
    huw.symm (P.slidePerm.injective (h.trans P.slidePerm_terminal.symm))
  have hw'S : w' ∈ S :=
    (Set.mem_insert_iff.mp (P.slidePerm_mem_of_support_subset hP hw)).resolve_left hw'_ne_u₀
  rw [Equiv.Perm.conj_threeCycle, hy₁_fix, hy₂_fix] at hconj
  exact threeCyclesIn_insert_two_of_seed hS h3 hy₁S hy₂S hy₁y₂ hw'S hconj

end FourCycleEarExtensions

/-! ### Proper `2`-coloring walk parity and bipartite sliding obstructions -/

section BipartiteParity

variable {V T : Type*}

private lemma units_int_eq_iff_eq_one_iff (a b : ℤˣ) : (a = 1 ↔ b = 1) ↔ a = b := by
  rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;> decide

/-- Along any walk `w : G.Walk u v` under a proper `2`-coloring `c : G.Coloring (Fin 2)`, the color
values modulo `2` satisfy `((c u).val + w.length) % 2 = (c v).val`. -/
theorem Coloring.val_add_length_mod_two_eq {G : SimpleGraph V} (c : G.Coloring (Fin 2))
    {u v : V} (w : G.Walk u v) :
    ((c u).val + w.length) % 2 = (c v).val := by
  induction w with
  | @nil a =>
    have ha := (c a).isLt
    rw [Walk.length_nil]
    omega
  | @cons a b _ hadj _ ih =>
    have hne : (c a).val ≠ (c b).val := fun h ↦ c.valid hadj (Fin.ext h)
    have ha := (c a).isLt
    have hb := (c b).isLt
    rw [Walk.length_cons]
    omega

/-- Under a proper `2`-coloring `c : G.Coloring (Fin 2)`, a walk `w : G.Walk u v` has even length
if and only if its endpoints receive the same color. -/
theorem Coloring.even_length_iff_eq {G : SimpleGraph V} (c : G.Coloring (Fin 2))
    {u v : V} (w : G.Walk u v) :
    Even w.length ↔ c u = c v := by
  have hmod := c.val_add_length_mod_two_eq w
  have hu := (c u).isLt
  have hv := (c v).isLt
  rw [Fin.ext_iff, Nat.even_iff]
  omega

/-- Under a proper `2`-coloring `c : G.Coloring (Fin 2)`, the endpoints of `w : G.Walk u v` receive
the same color if and only if `(-1 : ℤˣ) ^ w.length = 1`. -/
theorem Coloring.eq_iff_neg_one_pow_length {G : SimpleGraph V} (c : G.Coloring (Fin 2))
    {u v : V} (w : G.Walk u v) :
    c u = c v ↔ (-1 : ℤˣ) ^ w.length = 1 := by
  rw [← c.even_length_iff_eq w, (neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤˣ) ≠ 1)).symm]

/-- On a preconnected simple graph `G`, a proper `2`-coloring `c : G.Coloring (Fin 2)` assigns the
same color to `u` and `v` if and only if `(-1 : ℤˣ) ^ G.dist u v = 1`. -/
theorem Coloring.eq_iff_neg_one_pow_dist {G : SimpleGraph V} (hconn : G.Preconnected)
    (c : G.Coloring (Fin 2)) (u v : V) :
    c u = c v ↔ (-1 : ℤˣ) ^ G.dist u v = 1 := by
  obtain ⟨w, hw⟩ := (hconn u v).exists_walk_length_eq_dist
  rw [← hw]
  exact c.eq_iff_neg_one_pow_length w

/-- On a finite properly `2`-colored graph, `w.slidePerm` has sign `1` iff its endpoints share the
same color. -/
theorem Walk.sign_slidePerm_eq_one_iff_coloring_eq [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) {u v : V} (w : G.Walk u v) :
    Equiv.Perm.sign w.slidePerm = 1 ↔ c u = c v := by
  rw [w.sign_slidePerm, neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤˣ) ≠ 1),
    c.even_length_iff_eq w]

/-- Every closed walk `w : G.Walk u u` in a bipartite simple graph `G` has even length. -/
theorem IsBipartite.even_length_of_closed_walk {G : SimpleGraph V} (hbip : G.IsBipartite)
    {u : V} (w : G.Walk u u) :
    Even w.length := by
  obtain ⟨c⟩ := hbip
  exact (c.even_length_iff_eq w).mpr rfl

/-- On any finite bipartite simple graph, the sliding permutation of every closed walk is even. -/
theorem IsBipartite.sign_slidePerm_of_closed [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) {u : V} (w : G.Walk u u) :
    Equiv.Perm.sign w.slidePerm = 1 := by
  obtain ⟨c⟩ := hbip
  exact (w.sign_slidePerm_eq_one_iff_coloring_eq c).mpr rfl

/-- On a finite bipartite simple graph `G`, `G.returnBlankSubgroup u₀` is contained in
`alternatingGroup V`. -/
theorem IsBipartite.returnBlankSubgroup_le_alternatingGroup [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u₀ : V} (hbip : G.IsBipartite) :
    G.returnBlankSubgroup u₀ ≤ alternatingGroup V := by
  rintro _ ⟨w, rfl⟩
  exact Equiv.Perm.mem_alternatingGroup.mpr (hbip.sign_slidePerm_of_closed w)

/-- On a finite bipartite simple graph `G`, `G.returnBlankSubgroup u₀` lies inside
`alternatingGroup V ⊓ MulAction.stabilizer (Equiv.Perm V) u₀`. -/
theorem IsBipartite.returnBlankSubgroup_le_alternatingGroup_inf_stabilizer [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hbip : G.IsBipartite) (u₀ : V) :
    G.returnBlankSubgroup u₀ ≤ alternatingGroup V ⊓ MulAction.stabilizer (Equiv.Perm V) u₀ :=
  le_inf hbip.returnBlankSubgroup_le_alternatingGroup (returnBlankSubgroup_le_stabilizer G u₀)

/-- The **bipartite sign-coloring invariant** `Φ_{c, b}(σ) = sign(σ) * (-1) ^ (c (σ.symm b))` on a
finite properly `2`-colored graph. -/
def Coloring.bipartiteSignInv [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) (blank : V) (σ : Equiv.Perm V) : ℤˣ :=
  Equiv.Perm.sign σ * (-1 : ℤˣ) ^ (c (σ.symm blank)).val

/-- Definitional expansion of `SimpleGraph.Coloring.bipartiteSignInv`. -/
theorem Coloring.bipartiteSignInv_def [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) (blank : V) (σ : Equiv.Perm V) :
    c.bipartiteSignInv blank σ = Equiv.Perm.sign σ * (-1 : ℤˣ) ^ (c (σ.symm blank)).val :=
  rfl

/-- Evaluation of `Coloring.bipartiteSignInv` on the identity configuration `1`. -/
@[simp, grind =]
theorem Coloring.bipartiteSignInv_one [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) (blank : V) :
    c.bipartiteSignInv blank 1 = (-1 : ℤˣ) ^ (c blank).val := by
  simp [Coloring.bipartiteSignInv_def, Equiv.Perm.one_def]

/-- For any configurations `C₁, C₂ : V ≃ T` on finite `V` and `T`, the tile-space transition
`C₁.symm.trans C₂ : Equiv.Perm T` and vertex-space transition `C₂.trans C₁.symm : Equiv.Perm V`
have equal permutation signs. -/
theorem sign_symm_trans_eq_sign_trans_symm [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]
    (C₁ C₂ : V ≃ T) :
    Equiv.Perm.sign (C₁.symm.trans C₂) = Equiv.Perm.sign (C₂.trans C₁.symm) := by
  have hconj : C₂.trans C₁.symm = C₁.symm.permCongr (C₁.symm.trans C₂) := by ext v; simp
  rw [hconj, Equiv.Perm.sign_permCongr]

/-- **Bipartite Sliding Parity Invariant (Tile-Space Form)**: for any proper `2`-coloring
`c : G.Coloring (Fin 2)` and reachable configurations `C₁, C₂ : V ≃ T` on a finite tile type `T`,
`Equiv.Perm.sign (C₁.symm.trans C₂) = 1 ↔ c (C₁.symm blank) = c (C₂.symm blank)`. -/
theorem SlidingReachable.sign_symm_trans_eq_one_iff_coloring_eq [Fintype T] [DecidableEq T]
    {G : SimpleGraph V} {blank : T} {C₁ C₂ : V ≃ T} (h : G.SlidingReachable blank C₁ C₂)
    (c : G.Coloring (Fin 2)) :
    Equiv.Perm.sign (C₁.symm.trans C₂) = 1 ↔ c (C₁.symm blank) = c (C₂.symm blank) := by
  classical
  let _ : Fintype V := Fintype.ofEquiv T C₁.symm
  obtain ⟨w, hC₂⟩ := slidingReachable_iff_exists_walk.mp h
  have hperm : C₁.symm.trans C₂ = C₁.permCongr w.slidePerm := by ext t; simp [hC₂]
  rw [hperm, Equiv.Perm.sign_permCongr, w.sign_slidePerm_eq_one_iff_coloring_eq c]

/-- Power-sign form of `SimpleGraph.SlidingReachable.sign_symm_trans_eq_one_iff_coloring_eq`. -/
theorem SlidingReachable.sign_symm_trans_eq_neg_one_zpow [Fintype T] [DecidableEq T]
    {G : SimpleGraph V} {blank : T} {C₁ C₂ : V ≃ T} (h : G.SlidingReachable blank C₁ C₂)
    (c : G.Coloring (Fin 2)) :
    Equiv.Perm.sign (C₁.symm.trans C₂) =
      (-1 : ℤˣ) ^ (((c (C₂.symm blank)).val : ℤ) - (c (C₁.symm blank)).val) := by
  have hiff := h.sign_symm_trans_eq_one_iff_coloring_eq c
  rcases Int.units_eq_one_or (Equiv.Perm.sign (C₁.symm.trans C₂)) with hs | hs <;>
    rw [hs] at hiff ⊢ <;>
    generalize c (C₁.symm blank) = x, c (C₂.symm blank) = y at hiff ⊢ <;>
    fin_cases x <;> fin_cases y <;> simp_all

/-- **Bipartite Sliding Parity Invariant (Vertex-Space Form)**: for any proper `2`-coloring
`c : G.Coloring (Fin 2)` and reachable configurations `C₁, C₂ : V ≃ T` on a finite vertex type `V`,
`Equiv.Perm.sign (C₂.trans C₁.symm) = 1 ↔ c (C₁.symm blank) = c (C₂.symm blank)`. -/
theorem SlidingReachable.sign_trans_symm_eq_one_iff_coloring_eq [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {blank : T} {C₁ C₂ : V ≃ T} (h : G.SlidingReachable blank C₁ C₂)
    (c : G.Coloring (Fin 2)) :
    Equiv.Perm.sign (C₂.trans C₁.symm) = 1 ↔ c (C₁.symm blank) = c (C₂.symm blank) := by
  classical
  let _ : Fintype T := Fintype.ofEquiv V C₁
  rw [← sign_symm_trans_eq_sign_trans_symm C₁ C₂]
  exact h.sign_symm_trans_eq_one_iff_coloring_eq c

/-- **Bipartite Sliding Parity Invariant (Permutation Form)**: for reachable configurations
`C₁, C₂ : Equiv.Perm V` under a proper `2`-coloring `c : G.Coloring (Fin 2)`,
`Equiv.Perm.sign (C₂ * C₁⁻¹) = 1 ↔ c (C₁.symm blank) = c (C₂.symm blank)`. -/
theorem SlidingReachable.sign_mul_inv_eq_one_iff_coloring_eq [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {blank : V} {C₁ C₂ : Equiv.Perm V} (h : G.SlidingReachable blank C₁ C₂)
    (c : G.Coloring (Fin 2)) :
    Equiv.Perm.sign (C₂ * C₁⁻¹) = 1 ↔ c (C₁.symm blank) = c (C₂.symm blank) := by
  have hmul : C₂ * C₁⁻¹ = C₁.symm.trans C₂ := Equiv.ext fun _ ↦ rfl
  rw [hmul]
  exact h.sign_symm_trans_eq_one_iff_coloring_eq c

private lemma bipartiteSignInv_eq_iff_sign_mul_inv [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) (blank : V) (C₁ C₂ : Equiv.Perm V) :
    c.bipartiteSignInv blank C₁ = c.bipartiteSignInv blank C₂ ↔
      (Equiv.Perm.sign (C₂ * C₁⁻¹) = 1 ↔ c (C₁.symm blank) = c (C₂.symm blank)) := by
  rw [Coloring.bipartiteSignInv_def, Coloring.bipartiteSignInv_def, map_mul, map_inv]
  rcases Int.units_eq_one_or (Equiv.Perm.sign C₁) with h1 | h1 <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign C₂) with h2 | h2 <;>
    generalize c (C₁.symm blank) = a1 <;>
    generalize c (C₂.symm blank) = a2 <;>
    fin_cases a1 <;> fin_cases a2 <;> simp [h1, h2]

/-- **Invariance of the bipartite sign-coloring invariant**: sliding-reachable permutation
configurations have equal `Coloring.bipartiteSignInv`. -/
theorem SlidingReachable.bipartiteSignInv_eq [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) {blank : V} {C₁ C₂ : Equiv.Perm V}
    (h : G.SlidingReachable blank C₁ C₂) :
    c.bipartiteSignInv blank C₁ = c.bipartiteSignInv blank C₂ :=
  (bipartiteSignInv_eq_iff_sign_mul_inv c blank C₁ C₂).mpr
    (h.sign_mul_inv_eq_one_iff_coloring_eq c)

/-- **Bipartite distance-sign invariant**: on a finite preconnected bipartite graph, any reachable
pair satisfies `Equiv.Perm.sign (C₂ * C₁⁻¹) = (-1 : ℤˣ) ^ G.dist (C₁.symm blank) (C₂.symm blank)`.
-/
theorem SlidingReachable.sign_mul_inv_eq_neg_one_pow_dist [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hbip : G.IsBipartite) (hconn : G.Preconnected) {blank : V}
    {C₁ C₂ : Equiv.Perm V} (h : G.SlidingReachable blank C₁ C₂) :
    Equiv.Perm.sign (C₂ * C₁⁻¹) = (-1 : ℤˣ) ^ G.dist (C₁.symm blank) (C₂.symm blank) := by
  obtain ⟨c⟩ := hbip
  rw [← units_int_eq_iff_eq_one_iff, h.sign_mul_inv_eq_one_iff_coloring_eq c,
    c.eq_iff_neg_one_pow_dist hconn]

/-- **General opposite-sign obstruction**: on a finite bipartite graph, two permutation
configurations sharing the same blank position and opposite signs cannot be sliding-reachable from
each other. -/
theorem IsBipartite.not_slidingReachable_of_symm_blank_eq_of_sign_eq_neg [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hbip : G.IsBipartite) {blank : V} {C₁ C₂ : Equiv.Perm V}
    (hblank : C₁.symm blank = C₂.symm blank) (hsign : Equiv.Perm.sign C₂ = -Equiv.Perm.sign C₁) :
    ¬ G.SlidingReachable blank C₁ C₂ := by
  obtain ⟨c⟩ := hbip
  intro h
  have hinv := h.bipartiteSignInv_eq c
  rw [Coloring.bipartiteSignInv_def, Coloring.bipartiteSignInv_def, hblank, hsign, neg_mul] at hinv
  rcases Int.units_eq_one_or (Equiv.Perm.sign C₁ * (-1 : ℤˣ) ^ (c (C₂.symm blank)).val) with
    heq | heq <;> simp [heq] at hinv

/-- **Bipartite Single-Transposition Impossibility (Precomposition Form)**: swapping the tiles at
two distinct non-blank vertices `x ≠ y` (`C x ≠ blank`, `C y ≠ blank`) yields an unreachable
configuration `(Equiv.swap x y).trans C`. -/
theorem IsBipartite.not_slidingReachable_swap_trans [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) {blank : T} {C : V ≃ T} {x y : V}
    (hxy : x ≠ y) (hx : C x ≠ blank) (hy : C y ≠ blank) :
    ¬ G.SlidingReachable blank C ((Equiv.swap x y).trans C) := by
  cases nonempty_fintype V
  intro hreach
  obtain ⟨c⟩ := hbip
  have hsign := hreach.sign_trans_symm_eq_one_iff_coloring_eq c
  have hu_ne_x : C.symm blank ≠ x := fun hEq ↦ hx (by rw [← hEq, C.apply_symm_apply])
  have hu_ne_y : C.symm blank ≠ y := fun hEq ↦ hy (by rw [← hEq, C.apply_symm_apply])
  have hblank_eq : ((Equiv.swap x y).trans C).symm blank = C.symm blank := by
    apply ((Equiv.swap x y).trans C).symm_apply_eq.mpr
    simp [Equiv.swap_apply_of_ne_of_ne hu_ne_x hu_ne_y]
  have htrans_eq : ((Equiv.swap x y).trans C).trans C.symm = Equiv.swap x y := by ext v; simp
  rw [hblank_eq, htrans_eq, Equiv.Perm.sign_swap hxy] at hsign
  exact absurd (hsign.mpr rfl) (by decide)

/-- **Bipartite Single-Transposition Impossibility (Right-Multiplication Form)**: on a finite
bipartite graph, `C * Equiv.swap x y` is unreachable from `C` for distinct non-blank positions
`x ≠ y`. -/
theorem IsBipartite.not_slidingReachable_mul_swap [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) {blank : V} {C : Equiv.Perm V} {x y : V}
    (hxy : x ≠ y) (hx : C x ≠ blank) (hy : C y ≠ blank) :
    ¬ G.SlidingReachable blank C (C * Equiv.swap x y) := by
  have hmul : C * Equiv.swap x y = (Equiv.swap x y).trans C := Equiv.ext fun _ ↦ rfl
  rw [hmul]
  exact hbip.not_slidingReachable_swap_trans hxy hx hy

/-- **Bipartite Single-Transposition Impossibility (Tile-Swap Form)**: swapping two distinct
non-blank tiles `t₁ ≠ t₂` via `C.trans (Equiv.swap t₁ t₂)` produces an unreachable configuration. -/
theorem IsBipartite.not_slidingReachable_trans_swap [Finite V] [DecidableEq T] {G : SimpleGraph V}
    (hbip : G.IsBipartite) {blank : T} {C : V ≃ T} {t₁ t₂ : T}
    (ht₁₂ : t₁ ≠ t₂) (ht₁ : t₁ ≠ blank) (ht₂ : t₂ ≠ blank) :
    ¬ G.SlidingReachable blank C (C.trans (Equiv.swap t₁ t₂)) := by
  classical
  have hxy : C.symm t₁ ≠ C.symm t₂ := fun h ↦ ht₁₂ (C.symm.injective h)
  have hx : C (C.symm t₁) ≠ blank := by simpa using ht₁
  have hy : C (C.symm t₂) ≠ blank := by simpa using ht₂
  have hdual : C.trans (Equiv.swap t₁ t₂) = (Equiv.swap (C.symm t₁) (C.symm t₂)).trans C := by
    ext v
    simp only [Equiv.trans_apply, Equiv.swap_apply_def]
    by_cases hv₁ : v = C.symm t₁
    · subst hv₁; simp
    · by_cases hv₂ : v = C.symm t₂
      · subst hv₂; simp [ht₁₂.symm]
      · have hCv₁ : C v ≠ t₁ := fun h ↦ hv₁ (C.eq_symm_apply.mpr h)
        have hCv₂ : C v ≠ t₂ := fun h ↦ hv₂ (C.eq_symm_apply.mpr h)
        simp [hv₁, hv₂, hCv₁, hCv₂]
  rw [hdual]
  exact hbip.not_slidingReachable_swap_trans hxy hx hy

/-- **Bipartite Single-Transposition Impossibility (Left-Multiplication Form)**: on a finite
bipartite graph, `Equiv.swap t₁ t₂ * C` is unreachable from `C` for distinct non-blank tiles
`t₁ ≠ t₂`. -/
theorem IsBipartite.not_slidingReachable_swap_mul [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) {blank : V} {C : Equiv.Perm V} {t₁ t₂ : V}
    (ht₁₂ : t₁ ≠ t₂) (ht₁ : t₁ ≠ blank) (ht₂ : t₂ ≠ blank) :
    ¬ G.SlidingReachable blank C (Equiv.swap t₁ t₂ * C) :=
  hbip.not_slidingReachable_trans_swap ht₁₂ ht₁ ht₂

end BipartiteParity

/-! ### Alternating return-blank holonomy and two-component classification -/

section AlternatingHolonomyAndClassification

variable {V T : Type*} [Fintype V] [DecidableEq V]

/-- **`ThreeCyclesIn` Alternating Return-Blank Holonomy**: on a finite bipartite graph `G`, if
`{x : V | x ≠ u₀}` is `3`-cycle closed in `G.returnBlankSubgroup u₀`, then
`σ ∈ G.returnBlankSubgroup u₀ ↔ σ ∈ alternatingGroup V ∧ σ u₀ = u₀`. -/
theorem mem_returnBlankSubgroup_iff_alt_and_fix_of_threeCycles {G : SimpleGraph V}
    (hbip : G.IsBipartite) {u₀ : V}
    (h3 : Equiv.Perm.ThreeCyclesIn (G.returnBlankSubgroup u₀) {x : V | x ≠ u₀})
    {σ : Equiv.Perm V} :
    σ ∈ G.returnBlankSubgroup u₀ ↔ σ ∈ alternatingGroup V ∧ σ u₀ = u₀ :=
  ⟨fun hσ ↦ ⟨hbip.returnBlankSubgroup_le_alternatingGroup hσ,
      apply_eq_self_of_mem_returnBlankSubgroup hσ⟩,
   fun ⟨halt, hfix⟩ ↦ h3.mem_of_alternatingGroup_fix halt hfix⟩

/-- **Pivot Three-Cycle Generation of Alternating Return-Blank Holonomy**: on a finite bipartite
graph `G`, if `p ≠ q` and `Equiv.swap p q * Equiv.swap q x ∈ G.returnBlankSubgroup u₀` for every
`x ∉ {p, q, u₀}`, then `σ ∈ G.returnBlankSubgroup u₀ ↔ σ ∈ alternatingGroup V ∧ σ u₀ = u₀`. -/
theorem mem_returnBlankSubgroup_iff_alt_and_fix_of_pivot {G : SimpleGraph V} (hbip : G.IsBipartite)
    {u₀ p q : V} (hpq : p ≠ q)
    (hpivot : ∀ x : V, x ≠ p → x ≠ q → x ≠ u₀ →
      Equiv.swap p q * Equiv.swap q x ∈ G.returnBlankSubgroup u₀)
    {σ : Equiv.Perm V} :
    σ ∈ G.returnBlankSubgroup u₀ ↔ σ ∈ alternatingGroup V ∧ σ u₀ = u₀ :=
  mem_returnBlankSubgroup_iff_alt_and_fix_of_threeCycles hbip
    (Equiv.Perm.threeCyclesIn_of_pivot hpq fun x hxu hxp hxq ↦ hpivot x hxp hxq hxu)

/-- Subgroup-equality form of `SimpleGraph.mem_returnBlankSubgroup_iff_alt_and_fix_of_pivot`:
`G.returnBlankSubgroup u₀ = alternatingGroup V ⊓ MulAction.stabilizer (Equiv.Perm V) u₀`. -/
theorem returnBlankSubgroup_eq_alternatingGroup_inf_stabilizer_of_pivot {G : SimpleGraph V}
    (hbip : G.IsBipartite) {u₀ p q : V} (hpq : p ≠ q)
    (hpivot : ∀ x : V, x ≠ p → x ≠ q → x ≠ u₀ →
      Equiv.swap p q * Equiv.swap q x ∈ G.returnBlankSubgroup u₀) :
    G.returnBlankSubgroup u₀ = alternatingGroup V ⊓ MulAction.stabilizer (Equiv.Perm V) u₀ := by
  ext σ
  rw [mem_returnBlankSubgroup_iff_alt_and_fix_of_pivot hbip hpq hpivot, Subgroup.mem_inf,
    MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]

/-- Canonical isomorphism `↥(G.returnBlankSubgroup u₀) ≃* ↥(alternatingGroup {v : V // v ≠ u₀})`
whenever `G.returnBlankSubgroup u₀ = alternatingGroup V ⊓ MulAction.stabilizer (Equiv.Perm V) u₀`.
-/
def returnBlankSubgroupMulEquivAltCompl {G : SimpleGraph V} {u₀ : V}
    (h : G.returnBlankSubgroup u₀ = alternatingGroup V ⊓ MulAction.stabilizer (Equiv.Perm V) u₀) :
    ↥(G.returnBlankSubgroup u₀) ≃* ↥(alternatingGroup {v : V // v ≠ u₀}) :=
  (MulEquiv.subgroupCongr h).trans (Equiv.Perm.alternatingInfStabilizerMulEquiv u₀)

/-- Definitional expansion of `SimpleGraph.returnBlankSubgroupMulEquivAltCompl`. -/
theorem returnBlankSubgroupMulEquivAltCompl_def {G : SimpleGraph V} {u₀ : V}
    (h : G.returnBlankSubgroup u₀ = alternatingGroup V ⊓ MulAction.stabilizer (Equiv.Perm V) u₀) :
    returnBlankSubgroupMulEquivAltCompl h =
      (MulEquiv.subgroupCongr h).trans (Equiv.Perm.alternatingInfStabilizerMulEquiv u₀) :=
  rfl

/-- Pointwise action of `SimpleGraph.returnBlankSubgroupMulEquivAltCompl`. -/
@[simp, grind =]
theorem returnBlankSubgroupMulEquivAltCompl_apply_coe {G : SimpleGraph V} {u₀ : V}
    (h : G.returnBlankSubgroup u₀ = alternatingGroup V ⊓ MulAction.stabilizer (Equiv.Perm V) u₀)
    (σ : ↥(G.returnBlankSubgroup u₀)) (x : {v : V // v ≠ u₀}) :
    ((returnBlankSubgroupMulEquivAltCompl h σ : Equiv.Perm {v : V // v ≠ u₀}) x : V) = σ.1 x.1 :=
  rfl

/-- Inverse of `SimpleGraph.returnBlankSubgroupMulEquivAltCompl` embeds via `Equiv.Perm.ofSubtype`.
-/
@[simp, grind =]
theorem returnBlankSubgroupMulEquivAltCompl_symm_coe {G : SimpleGraph V} {u₀ : V}
    (h : G.returnBlankSubgroup u₀ = alternatingGroup V ⊓ MulAction.stabilizer (Equiv.Perm V) u₀)
    (τ : ↥(alternatingGroup {v : V // v ≠ u₀})) :
    ((returnBlankSubgroupMulEquivAltCompl h).symm τ : Equiv.Perm V) = Equiv.Perm.ofSubtype τ.1 :=
  rfl

/-- Basepoint-transfer characterization of full alternating return-blank holonomy on a finite
bipartite graph along any walk `w : G.Walk u v`. -/
theorem mem_returnBlankSubgroup_iff_of_walk_alt {G : SimpleGraph V} (hbip : G.IsBipartite)
    {u v : V} (w : G.Walk u v)
    (hu : ∀ σ ∈ alternatingGroup V, σ u = u → σ ∈ G.returnBlankSubgroup u)
    {σ : Equiv.Perm V} :
    σ ∈ G.returnBlankSubgroup v ↔ σ ∈ alternatingGroup V ∧ σ v = v := by
  constructor
  · intro hσ
    exact ⟨hbip.returnBlankSubgroup_le_alternatingGroup hσ,
      apply_eq_self_of_mem_returnBlankSubgroup hσ⟩
  · rintro ⟨hσ_alt, hσ_fix⟩
    rw [← w.conj_mem_returnBlankSubgroup_iff]
    refine hu _ ?_ ?_
    · rw [Equiv.Perm.mem_alternatingGroup] at hσ_alt ⊢
      simp [map_mul, map_inv, hσ_alt, mul_comm]
    · simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, w.slidePerm_symm_initial, hσ_fix,
        w.slidePerm_terminal]

/-- On a finite preconnected bipartite graph, full alternating holonomy at one basepoint `u₀`
propagates to `alternatingGroup V ⊓ MulAction.stabilizer (Equiv.Perm V) u` at every vertex `u`. -/
theorem Preconnected.returnBlankSubgroup_eq_alternating_inf_stabilizer {G : SimpleGraph V}
    (hconn : G.Preconnected) (hbip : G.IsBipartite) {u₀ : V}
    (hu₀ : ∀ σ ∈ alternatingGroup V, σ u₀ = u₀ → σ ∈ G.returnBlankSubgroup u₀) (u : V) :
    G.returnBlankSubgroup u = alternatingGroup V ⊓ MulAction.stabilizer (Equiv.Perm V) u := by
  obtain ⟨w⟩ := hconn u₀ u
  ext σ
  rw [mem_returnBlankSubgroup_iff_of_walk_alt hbip w hu₀, Subgroup.mem_inf,
    MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]

/-- **Two-Orbit Solvability Criterion (General `V ≃ T` Form)**: on a finite preconnected properly
`2`-colored graph with alternating holonomy at `u₀`, two configurations `C₁, C₂ : V ≃ T` on a
finite tile set `T` satisfy `G.SlidingReachable blank C₁ C₂` if and only if
`Equiv.Perm.sign (C₁.symm.trans C₂) = 1 ↔ c (C₁.symm blank) = c (C₂.symm blank)`. -/
theorem slidingReachable_iff_sign_symm_trans_iff_coloring_eq_of_returnBlank [Fintype T]
    [DecidableEq T] {G : SimpleGraph V} (hconn : G.Preconnected) (c : G.Coloring (Fin 2))
    {u₀ : V} (hhol : ∀ σ ∈ alternatingGroup V, σ u₀ = u₀ → σ ∈ G.returnBlankSubgroup u₀)
    (blank : T) (C₁ C₂ : V ≃ T) :
    G.SlidingReachable blank C₁ C₂ ↔
      (Equiv.Perm.sign (C₁.symm.trans C₂) = 1 ↔ c (C₁.symm blank) = c (C₂.symm blank)) := by
  constructor
  · exact fun h ↦ h.sign_symm_trans_eq_one_iff_coloring_eq c
  · intro hpar
    set u : V := C₁.symm blank
    set v : V := C₂.symm blank
    obtain ⟨w₀⟩ := hconn u v
    obtain ⟨wvu⟩ := hconn u₀ u
    let ρ : Equiv.Perm V := (C₂.trans C₁.symm) * w₀.slidePerm⁻¹
    have hρ_fix : ρ u = u := by
      have hv_eq : C₂ v = blank := C₂.apply_symm_apply blank
      simp [ρ, u, v, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, w₀.slidePerm_symm_initial, hv_eq]
    have hρ_alt : ρ ∈ alternatingGroup V := by
      rw [Equiv.Perm.mem_alternatingGroup]
      have hsign_eq : Equiv.Perm.sign (C₂.trans C₁.symm) = Equiv.Perm.sign w₀.slidePerm := by
        rw [← sign_symm_trans_eq_sign_trans_symm C₁ C₂]
        exact (units_int_eq_iff_eq_one_iff _ _).mp
          (hpar.trans (w₀.sign_slidePerm_eq_one_iff_coloring_eq c).symm)
      simp [ρ, map_mul, map_inv, hsign_eq]
    have hρ_mem : ρ ∈ G.returnBlankSubgroup u :=
      (mem_returnBlankSubgroup_iff_of_walk_alt ⟨c⟩ wvu hhol).mpr ⟨hρ_alt, hρ_fix⟩
    obtain ⟨l, hl⟩ := mem_returnBlankSubgroup_iff.mp hρ_mem
    refine slidingReachable_iff_exists_walk.mpr ⟨l.append w₀, ?_⟩
    ext x
    have hmul : l.slidePerm * w₀.slidePerm = C₂.trans C₁.symm := by
      rw [← hl]
      simp [ρ]
    have hx := congrArg C₁ (DFunLike.congr_fun hmul x)
    simpa [Walk.slideEquiv_apply, Walk.slidePerm_append] using hx.symm

/-- **Exact Pairwise Reachability Criterion (`Equiv.Perm V` Form)** in terms of a `2`-coloring. -/
theorem slidingReachable_iff_coloring_of_returnBlank {G : SimpleGraph V} (hconn : G.Preconnected)
    (c : G.Coloring (Fin 2)) {u₀ : V}
    (hhol : ∀ σ ∈ alternatingGroup V, σ u₀ = u₀ → σ ∈ G.returnBlankSubgroup u₀)
    (blank : V) (C₁ C₂ : Equiv.Perm V) :
    G.SlidingReachable blank C₁ C₂ ↔
      (Equiv.Perm.sign (C₂ * C₁⁻¹) = 1 ↔ c (C₁.symm blank) = c (C₂.symm blank)) := by
  have hmul : C₂ * C₁⁻¹ = C₁.symm.trans C₂ := Equiv.ext fun _ ↦ rfl
  rw [hmul]
  exact slidingReachable_iff_sign_symm_trans_iff_coloring_eq_of_returnBlank hconn c hhol blank C₁ C₂

/-- **Exact Pairwise Reachability Criterion** in terms of `Coloring.bipartiteSignInv`. -/
theorem slidingReachable_iff_bipartiteSignInv_eq_of_returnBlank {G : SimpleGraph V}
    (hconn : G.Preconnected) (c : G.Coloring (Fin 2)) {u₀ : V}
    (hhol : ∀ σ ∈ alternatingGroup V, σ u₀ = u₀ → σ ∈ G.returnBlankSubgroup u₀)
    (blank : V) (C₁ C₂ : Equiv.Perm V) :
    G.SlidingReachable blank C₁ C₂ ↔
      c.bipartiteSignInv blank C₁ = c.bipartiteSignInv blank C₂ := by
  rw [slidingReachable_iff_coloring_of_returnBlank hconn c hhol blank C₁ C₂,
    bipartiteSignInv_eq_iff_sign_mul_inv]

/-- **Exact Pairwise Reachability Criterion** in terms of shortest-path distance `G.dist`. -/
theorem slidingReachable_iff_sign_eq_pow_dist_of_returnBlank {G : SimpleGraph V}
    (hconn : G.Preconnected) (c : G.Coloring (Fin 2)) {u₀ : V}
    (hhol : ∀ σ ∈ alternatingGroup V, σ u₀ = u₀ → σ ∈ G.returnBlankSubgroup u₀)
    (blank : V) (C₁ C₂ : Equiv.Perm V) :
    G.SlidingReachable blank C₁ C₂ ↔
      Equiv.Perm.sign (C₂ * C₁⁻¹) = (-1 : ℤˣ) ^ G.dist (C₁.symm blank) (C₂.symm blank) := by
  rw [slidingReachable_iff_coloring_of_returnBlank hconn c hhol blank C₁ C₂,
    c.eq_iff_neg_one_pow_dist hconn, units_int_eq_iff_eq_one_iff]

/-- Equivalence of all five standard characterizations of sliding reachability on a finite
preconnected `2`-colored graph with alternating return-blank holonomy. -/
theorem slidingReachable_tfae {G : SimpleGraph V} (hconn : G.Preconnected) (c : G.Coloring (Fin 2))
    {u₀ : V} (hhol : ∀ σ ∈ alternatingGroup V, σ u₀ = u₀ → σ ∈ G.returnBlankSubgroup u₀)
    (blank : V) (C₁ C₂ : Equiv.Perm V) :
    List.TFAE
      [ G.SlidingReachable blank C₁ C₂
      , Equiv.Perm.sign (C₂ * C₁⁻¹) = 1 ↔ c (C₁.symm blank) = c (C₂.symm blank)
      , Equiv.Perm.sign C₁ = Equiv.Perm.sign C₂ ↔ c (C₁.symm blank) = c (C₂.symm blank)
      , c.bipartiteSignInv blank C₁ = c.bipartiteSignInv blank C₂
      , Equiv.Perm.sign (C₂ * C₁⁻¹) = (-1 : ℤˣ) ^ G.dist (C₁.symm blank) (C₂.symm blank) ] := by
  tfae_have 1 ↔ 2 := slidingReachable_iff_coloring_of_returnBlank hconn c hhol blank C₁ C₂
  tfae_have 2 ↔ 3 := by rw [map_mul, map_inv, mul_inv_eq_one, eq_comm]
  tfae_have 1 ↔ 4 :=
    slidingReachable_iff_bipartiteSignInv_eq_of_returnBlank hconn c hhol blank C₁ C₂
  tfae_have 1 ↔ 5 :=
    slidingReachable_iff_sign_eq_pow_dist_of_returnBlank hconn c hhol blank C₁ C₂
  tfae_finish

/-- Exact solvability criterion (reachability to `1`) in terms of the `2`-coloring `c`. -/
theorem slidingReachable_one_iff_coloring_of_returnBlank {G : SimpleGraph V}
    (hconn : G.Preconnected) (c : G.Coloring (Fin 2)) {u₀ : V}
    (hhol : ∀ σ ∈ alternatingGroup V, σ u₀ = u₀ → σ ∈ G.returnBlankSubgroup u₀)
    (blank : V) (C : Equiv.Perm V) :
    G.SlidingReachable blank C 1 ↔
      (Equiv.Perm.sign C = 1 ↔ c (C.symm blank) = c blank) := by
  simpa [Equiv.Perm.one_def] using
    slidingReachable_iff_coloring_of_returnBlank hconn c hhol blank C 1

/-- Exact solvability criterion (reachability to `1`) in terms of shortest-path distance `G.dist`.
-/
theorem slidingReachable_one_iff_sign_eq_pow_dist_of_returnBlank {G : SimpleGraph V}
    (hconn : G.Preconnected) (c : G.Coloring (Fin 2)) {u₀ : V}
    (hhol : ∀ σ ∈ alternatingGroup V, σ u₀ = u₀ → σ ∈ G.returnBlankSubgroup u₀)
    (blank : V) (C : Equiv.Perm V) :
    G.SlidingReachable blank C 1 ↔
      Equiv.Perm.sign C = (-1 : ℤˣ) ^ G.dist (C.symm blank) blank := by
  rw [slidingReachable_one_iff_coloring_of_returnBlank hconn c hhol blank C,
    c.eq_iff_neg_one_pow_dist hconn, units_int_eq_iff_eq_one_iff]

/-- Swapping two distinct non-blank tiles `t₁ ≠ t₂` exclusively flips reachability (`Xor`). -/
theorem xor_slidingReachable_swap_mul {G : SimpleGraph V} (hconn : G.Preconnected)
    (c : G.Coloring (Fin 2)) {u₀ : V}
    (hhol : ∀ σ ∈ alternatingGroup V, σ u₀ = u₀ → σ ∈ G.returnBlankSubgroup u₀)
    {blank t₁ t₂ : V} (ht : t₁ ≠ t₂) (hb₁ : t₁ ≠ blank) (hb₂ : t₂ ≠ blank)
    (C₁ C₂ : Equiv.Perm V) :
    Xor (G.SlidingReachable blank C₁ C₂)
      (G.SlidingReachable blank C₁ (Equiv.swap t₁ t₂ * C₂)) := by
  have hblank : (Equiv.swap t₁ t₂ * C₂).symm blank = C₂.symm blank := by
    change C₂.symm ((Equiv.swap t₁ t₂).symm blank) = C₂.symm blank
    rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hb₁.symm hb₂.symm]
  rw [slidingReachable_iff_bipartiteSignInv_eq_of_returnBlank hconn c hhol blank C₁ C₂,
    slidingReachable_iff_bipartiteSignInv_eq_of_returnBlank hconn c hhol blank C₁
      (Equiv.swap t₁ t₂ * C₂),
    Coloring.bipartiteSignInv_def, Coloring.bipartiteSignInv_def, Coloring.bipartiteSignInv_def,
    hblank, map_mul, Equiv.Perm.sign_swap ht, neg_one_mul, neg_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign C₁ * (-1 : ℤˣ) ^ (c (C₁.symm blank)).val) with
    h1 | h1 <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign C₂ * (-1 : ℤˣ) ^ (c (C₂.symm blank)).val) with
      h2 | h2 <;>
    simp [h1, h2, Xor]

/-- For distinct non-blank tiles `t₁ ≠ t₂`, at least one of `C₂` and `Equiv.swap t₁ t₂ * C₂` is
reachable from `C₁`. -/
theorem slidingReachable_or_swap_mul {G : SimpleGraph V} (hconn : G.Preconnected)
    (c : G.Coloring (Fin 2)) {u₀ : V}
    (hhol : ∀ σ ∈ alternatingGroup V, σ u₀ = u₀ → σ ∈ G.returnBlankSubgroup u₀)
    {blank t₁ t₂ : V} (ht : t₁ ≠ t₂) (hb₁ : t₁ ≠ blank) (hb₂ : t₂ ≠ blank)
    (C₁ C₂ : Equiv.Perm V) :
    G.SlidingReachable blank C₁ C₂ ∨
      G.SlidingReachable blank C₁ (Equiv.swap t₁ t₂ * C₂) := by
  rcases xor_slidingReachable_swap_mul hconn c hhol ht hb₁ hb₂ C₁ C₂ with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h

/-- Given any odd permutation `τ` fixing `blank`, a configuration `C` is sliding-reachable to `τ`
if and only if it is not sliding-reachable to `1`. -/
theorem slidingReachable_odd_iff_not_one_of_returnBlank {G : SimpleGraph V} (hconn : G.Preconnected)
    (c : G.Coloring (Fin 2)) {u₀ : V}
    (hhol : ∀ σ ∈ alternatingGroup V, σ u₀ = u₀ → σ ∈ G.returnBlankSubgroup u₀)
    {blank : V} {τ : Equiv.Perm V} (hτ_sign : Equiv.Perm.sign τ = -1) (hτ_fix : τ blank = blank)
    (C : Equiv.Perm V) :
    G.SlidingReachable blank C τ ↔ ¬ G.SlidingReachable blank C 1 := by
  have hτ_symm : τ.symm blank = blank := τ.symm_apply_eq.mpr hτ_fix.symm
  rw [slidingReachable_iff_coloring_of_returnBlank hconn c hhol blank C τ,
    slidingReachable_one_iff_coloring_of_returnBlank hconn c hhol blank C, hτ_symm]
  have hneg : Equiv.Perm.sign (τ * C⁻¹) = 1 ↔ Equiv.Perm.sign C ≠ 1 := by
    rw [map_mul, map_inv, hτ_sign]
    rcases Int.units_eq_one_or (Equiv.Perm.sign C) with h | h <;> simp [h]
  rw [hneg]
  tauto

/-- Every configuration lies in either the identity component `[1]` or the odd-swap component `[τ]`.
-/
theorem slidingReachable_one_or_odd_of_returnBlank {G : SimpleGraph V} (hconn : G.Preconnected)
    (c : G.Coloring (Fin 2)) {u₀ : V}
    (hhol : ∀ σ ∈ alternatingGroup V, σ u₀ = u₀ → σ ∈ G.returnBlankSubgroup u₀)
    {blank : V} {τ : Equiv.Perm V} (hτ_sign : Equiv.Perm.sign τ = -1) (hτ_fix : τ blank = blank)
    (C : Equiv.Perm V) :
    G.SlidingReachable blank C 1 ∨ G.SlidingReachable blank C τ := by
  rw [slidingReachable_odd_iff_not_one_of_returnBlank hconn c hhol hτ_sign hτ_fix C]
  exact Classical.em _

/-- On a finite preconnected `2`-colored graph with alternating holonomy at `u₀`, configurations on
`Equiv.Perm V` partition into at most two sliding-reachable components. -/
theorem card_quotient_slidingSetoid_le_two {G : SimpleGraph V} (hconn : G.Preconnected)
    (c : G.Coloring (Fin 2)) {u₀ : V}
    (hhol : ∀ σ ∈ alternatingGroup V, σ u₀ = u₀ → σ ∈ G.returnBlankSubgroup u₀)
    (blank : V) :
    Nat.card (Quotient (G.slidingSetoid blank)) ≤ 2 := by
  classical
  let f : Quotient (G.slidingSetoid blank) → ℤˣ :=
    Quotient.lift (c.bipartiteSignInv blank) fun _ _ h ↦ h.bipartiteSignInv_eq c
  have hinj : Function.Injective f := by
    intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun C₁ C₂ h ↦ ?_) hq
    exact Quotient.sound
      ((slidingReachable_iff_bipartiteSignInv_eq_of_returnBlank hconn c hhol blank C₁ C₂).mpr h)
  have hfintype : Fintype (Quotient (G.slidingSetoid blank)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_le_of_injective f hinj).trans_eq (by decide : Fintype.card ℤˣ = 2)

/-- On a finite preconnected `2`-colored graph with `3 ≤ Fintype.card V` and alternating holonomy at
`u₀`, configurations on `Equiv.Perm V` partition into exactly two sliding-reachable components. -/
theorem card_quotient_slidingSetoid_eq_two {G : SimpleGraph V} (hconn : G.Preconnected)
    (c : G.Coloring (Fin 2)) {u₀ : V}
    (hhol : ∀ σ ∈ alternatingGroup V, σ u₀ = u₀ → σ ∈ G.returnBlankSubgroup u₀)
    (hcard : 3 ≤ Fintype.card V) (blank : V) :
    Nat.card (Quotient (G.slidingSetoid blank)) = 2 := by
  classical
  obtain ⟨τ, hτ_sign, hτ_fix⟩ :=
    (Equiv.Perm.exists_sign_eq_neg_one_fix_iff_three_le_card blank).mpr hcard
  let f : Quotient (G.slidingSetoid blank) → ℤˣ :=
    Quotient.lift (c.bipartiteSignInv blank) fun _ _ h ↦ h.bipartiteSignInv_eq c
  have hinj : Function.Injective f := by
    intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun C₁ C₂ h ↦ ?_) hq
    exact Quotient.sound
      ((slidingReachable_iff_bipartiteSignInv_eq_of_returnBlank hconn c hhol blank C₁ C₂).mpr h)
  have hsurj : Function.Surjective f := by
    intro s
    have hτ_symm : τ.symm blank = blank := τ.symm_apply_eq.mpr hτ_fix.symm
    have hτ_val : c.bipartiteSignInv blank τ = -c.bipartiteSignInv blank 1 := by
      rw [Coloring.bipartiteSignInv_def, Coloring.bipartiteSignInv_one, hτ_sign, hτ_symm,
        neg_one_mul]
    by_cases hs : s = c.bipartiteSignInv blank 1
    · exact ⟨⟦1⟧, hs.symm⟩
    · refine ⟨⟦τ⟧, ?_⟩
      change c.bipartiteSignInv blank τ = s
      rw [hτ_val]
      rcases Int.units_eq_one_or s with rfl | rfl <;>
        rcases Int.units_eq_one_or (c.bipartiteSignInv blank 1) with h1 | h1 <;> simp_all
  have hfintype : Fintype (Quotient (G.slidingSetoid blank)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_of_bijective ⟨hinj, hsurj⟩).trans (by decide : Fintype.card ℤˣ = 2)

/-- Twice the cardinality of any reachability class `{C // G.SlidingReachable blank C₀ C}` equals
`(Fintype.card V).factorial` whenever `3 ≤ Fintype.card V`. -/
theorem two_mul_natCard_slidingReachable_eq_factorial_of_returnBlank {G : SimpleGraph V}
    (hconn : G.Preconnected) (c : G.Coloring (Fin 2)) {u₀ : V}
    (hhol : ∀ σ ∈ alternatingGroup V, σ u₀ = u₀ → σ ∈ G.returnBlankSubgroup u₀)
    (hcard : 3 ≤ Fintype.card V) (blank : V) (C₀ : Equiv.Perm V) :
    2 * Nat.card {C : Equiv.Perm V // G.SlidingReachable blank C₀ C} =
      (Fintype.card V).factorial := by
  classical
  obtain ⟨τ, hτ_sign, hτ_fix⟩ :=
    (Equiv.Perm.exists_sign_eq_neg_one_fix_iff_three_le_card blank).mpr hcard
  have hτ_inv : τ⁻¹ blank = blank := τ.symm_apply_eq.mpr hτ_fix.symm
  have hflip : ∀ C : Equiv.Perm V,
      G.SlidingReachable blank C₀ (τ * C) ↔ ¬ G.SlidingReachable blank C₀ C := by
    intro C
    rw [slidingReachable_iff_bipartiteSignInv_eq_of_returnBlank hconn c hhol blank C₀ (τ * C),
      slidingReachable_iff_bipartiteSignInv_eq_of_returnBlank hconn c hhol blank C₀ C,
      Coloring.bipartiteSignInv_def, Coloring.bipartiteSignInv_def, Coloring.bipartiteSignInv_def]
    have hbl : (τ * C).symm blank = C.symm blank := by
      change C.symm (τ.symm blank) = C.symm blank
      rw [show τ.symm blank = blank from hτ_inv]
    rw [hbl, map_mul, hτ_sign, neg_one_mul, neg_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign C₀ * (-1 : ℤˣ) ^ (c (C₀.symm blank)).val) with
      h1 | h1 <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign C * (-1 : ℤˣ) ^ (c (C.symm blank)).val) with
        h2 | h2 <;> simp [h1, h2]
  let e : {C : Equiv.Perm V // G.SlidingReachable blank C₀ C} ≃
      {C : Equiv.Perm V // ¬ G.SlidingReachable blank C₀ C} :=
    { toFun := fun ⟨C, hC⟩ ↦ ⟨τ * C, fun hreach ↦ (hflip C).mp hreach hC⟩
      invFun := fun ⟨C, hC⟩ ↦ ⟨τ⁻¹ * C, by
        have h' : G.SlidingReachable blank C₀ (τ * (τ⁻¹ * C)) ↔
            ¬ G.SlidingReachable blank C₀ (τ⁻¹ * C) := hflip (τ⁻¹ * C)
        rw [mul_inv_cancel_left] at h'
        exact not_not.mp (h'.not.mp hC)⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp) }
  have hsum :
      Nat.card {C : Equiv.Perm V // G.SlidingReachable blank C₀ C} +
        Nat.card {C : Equiv.Perm V // ¬ G.SlidingReachable blank C₀ C} =
        Nat.card (Equiv.Perm V) := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl fun C : Equiv.Perm V ↦ G.SlidingReachable blank C₀ C)
  have heq : Nat.card {C : Equiv.Perm V // ¬ G.SlidingReachable blank C₀ C} =
      Nat.card {C : Equiv.Perm V // G.SlidingReachable blank C₀ C} := (Nat.card_congr e).symm
  have hperm : Nat.card (Equiv.Perm V) = (Fintype.card V).factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
  omega

/-- Every reachability class `{C // G.SlidingReachable blank C₀ C}` has cardinality
`(Fintype.card V).factorial / 2` whenever `3 ≤ Fintype.card V`. -/
theorem natCard_slidingReachable_eq_factorial_div_two_of_returnBlank {G : SimpleGraph V}
    (hconn : G.Preconnected) (c : G.Coloring (Fin 2)) {u₀ : V}
    (hhol : ∀ σ ∈ alternatingGroup V, σ u₀ = u₀ → σ ∈ G.returnBlankSubgroup u₀)
    (hcard : 3 ≤ Fintype.card V) (blank : V) (C₀ : Equiv.Perm V) :
    Nat.card {C : Equiv.Perm V // G.SlidingReachable blank C₀ C} =
      (Fintype.card V).factorial / 2 := by
  have h := two_mul_natCard_slidingReachable_eq_factorial_of_returnBlank hconn c hhol hcard blank C₀
  omega

/-- Whenever `3 ≤ Fintype.card V`, the solvable component `{C // G.SlidingReachable blank C 1}` has
cardinality `(Fintype.card V).factorial / 2`. -/
theorem natCard_slidingReachable_one_of_returnBlank {G : SimpleGraph V} (hconn : G.Preconnected)
    (c : G.Coloring (Fin 2)) {u₀ : V}
    (hhol : ∀ σ ∈ alternatingGroup V, σ u₀ = u₀ → σ ∈ G.returnBlankSubgroup u₀)
    (hcard : 3 ≤ Fintype.card V) (blank : V) :
    Nat.card {C : Equiv.Perm V // G.SlidingReachable blank C 1} =
      (Fintype.card V).factorial / 2 := by
  have heq : {C : Equiv.Perm V // G.SlidingReachable blank C 1} ≃
      {C : Equiv.Perm V // G.SlidingReachable blank 1 C} :=
    Equiv.subtypeEquivRight fun _ ↦ slidingReachable_comm
  rw [Nat.card_congr heq]
  exact natCard_slidingReachable_eq_factorial_div_two_of_returnBlank hconn c hhol hcard blank 1

/-- For any odd blank-fixing `τ`, the odd reachability component
`{C // G.SlidingReachable blank C τ}` has cardinality `(Fintype.card V).factorial / 2`. -/
theorem natCard_slidingReachable_odd_of_returnBlank {G : SimpleGraph V} (hconn : G.Preconnected)
    (c : G.Coloring (Fin 2)) {u₀ : V}
    (hhol : ∀ σ ∈ alternatingGroup V, σ u₀ = u₀ → σ ∈ G.returnBlankSubgroup u₀)
    {blank : V} {τ : Equiv.Perm V} (hτ_sign : Equiv.Perm.sign τ = -1) (hτ_fix : τ blank = blank) :
    Nat.card {C : Equiv.Perm V // G.SlidingReachable blank C τ} =
      (Fintype.card V).factorial / 2 := by
  have hcard : 3 ≤ Fintype.card V :=
    (Equiv.Perm.exists_sign_eq_neg_one_fix_iff_three_le_card blank).mp ⟨τ, hτ_sign, hτ_fix⟩
  have heq : {C : Equiv.Perm V // G.SlidingReachable blank C τ} ≃
      {C : Equiv.Perm V // G.SlidingReachable blank τ C} :=
    Equiv.subtypeEquivRight fun _ ↦ slidingReachable_comm
  rw [Nat.card_congr heq]
  exact natCard_slidingReachable_eq_factorial_div_two_of_returnBlank hconn c hhol hcard blank τ

end AlternatingHolonomyAndClassification

end SimpleGraph
