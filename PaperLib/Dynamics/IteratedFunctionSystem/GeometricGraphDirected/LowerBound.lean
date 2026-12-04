/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.IteratedFunctionSystem.GeometricGraphDirected.Dimension
public import Mathlib.Topology.Instances.CantorSet

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperLib.Dynamics.IteratedFunctionSystem.GeometricGraphDirected.RatioCut
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Lower Hausdorff Dimension Bound and Full Dimension Theorem for GGDC Attractors

This module completes the Mauldin–Williams Hausdorff dimension theorem for finite geometric
graph-directed constructions (`Dynamics.IsGeometricGraphDirected`) in finite-dimensional real inner
product spaces, proved unconditionally under standard Lean axioms:

1. **Positive Perron eigenvector and sub-construction restriction**:
   For any $0 < s < \alpha = \mathrm{ggdcDimension}\ hG$, we have $r := \rho(A_{G, s}) > 1$.
   A nonnegative Perron eigenvector $u \ge 0$ restricts to a nonempty sub-construction on
   $V_0 := \{i \in V \mid u_i > 0\}$ where every vertex has an outgoing edge into $V_0$ and
   $A_{G, s}\big|_{V_0} u_0 = r\, u_0$ with $u_0 > 0$.
2. **$\delta$-stopping prefix cut, martingale balance, and sibling separation**:
   Using `Dynamics.IsMinRatioCut` and `Dynamics.minRatioCut_martingale_balance`, minimal paths in
   $V_0$ of ratio $\le \delta$ exceed length $m_0$, satisfy
   $t_{\min}\delta \le \mathrm{ratio}(p) \le \delta$, telescope to
   $(c + 1)\,u_0(i) \le \sum_{p \in \mathrm{cut}(i)} \mathrm{ratio}(p)^s\,u_0(\mathrm{last}(p))$,
   and admit disjoint interior balls bounding nearby siblings by $c$, matching
   `MeasureTheory.le_dimH_of_isStrictlyNestedSelfSimilar_weighted`.
3. **Full Mauldin–Williams dimension theorem and Cantor witness**:
   Establishes $\alpha \le \dim_{\mathrm{H}}(K)$, $\dim_{\mathrm{H}}(K) = \alpha$, and recovers
   $\dim_{\mathrm{H}}(\mathcal{C}) = \log 2 / \log 3$ from the two-vertex GGDC
   `Dynamics.isGeometricGraphDirected_twoBranchInterval`.

## Main results

- `Dynamics.le_dimH_ggdcAttractorUnion`: lower Hausdorff dimension bound
  $\alpha \le \dim_{\mathrm{H}}(K)$.
- `Dynamics.dimH_ggdcAttractorUnion_eq`: Mauldin–Williams Hausdorff dimension theorem
  $\dim_{\mathrm{H}}(K) = \alpha$.
- `Dynamics.ggdcDimension_twoBranchInterval`, `Dynamics.dimH_cantorSet_via_ggdc`:
  positive witness recovering the ternary Cantor set Hausdorff dimension $\log 2 / \log 3$.

## References

- R. D. Mauldin and S. C. Williams, *Hausdorff dimension in graph directed constructions*,
  Trans. Amer. Math. Soc. 309 (1988), no. 2, 811–829, Theorem 3 (lower bound) and Section 4,
  `doi:10.1090/s0002-9947-1988-0961615-4`.
-/

public section

namespace Dynamics

open Set Filter TopologicalSpace Metric Matrix MeasureTheory
open scoped BigOperators NNReal ENNReal Topology

/-! ### 1. Strictly nested GGDC tree lemmas -/

section LowerBoundHelpers

variable {V : Type*}

private lemma ggdcPathCompose_image_subset {E : Type*} [MetricSpace E]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) :
    ∀ (q : List V) (hq : IsDirectedPath adj q),
      ggdcPathCompose T q '' J (q.getLast hq.ne_nil) ⊆ J (q.head hq.ne_nil)
  | [], hq => absurd rfl hq.ne_nil
  | [_], _ => by simp
  | a :: b :: s, hq => by
    simp only [ggdcPathCompose_cons_cons, Set.image_comp, List.head_cons]
    have ih := ggdcPathCompose_image_subset hG (b :: s) hq.tail
    have hlast : (b :: s).getLast hq.tail.ne_nil = (a :: b :: s).getLast hq.ne_nil := rfl
    rw [hlast] at ih
    exact (Set.image_mono ih).trans (hG.image_subset hq.head_adj)

private abbrev CutIdx {V : Type*} (P : V → Prop) (adj : V → V → Prop) : Type _ :=
  {σ : List {i : V // P i} // 1 ≤ σ.length ∧ IsDirectedPath (fun a b ↦ adj a.1 b.1) σ}

private def cutNext {P : V → Prop} {adj : V → V → Prop} (t : V → V → ℝ) (δ : ℝ)
    (σ : CutIdx P adj) : Set (CutIdx P adj) :=
  {τ : CutIdx P adj | ∃ u : List {i : V // P i},
    IsMinRatioCut (fun a b ↦ adj a.1 b.1) (fun a b ↦ t a.1 b.1) δ
      (σ.1.getLast σ.2.2.ne_nil :: u) ∧ τ.1 = σ.1 ++ u}

private lemma cutIdx_length_ge {P : V → Prop} {adj : V → V → Prop} {t : V → V → ℝ} {δ : ℝ}
    (α : ℕ → CutIdx P adj) (hα : IsAdmissibleSeq (cutNext t δ) α) :
    ∀ k : ℕ, k + 1 ≤ (α k).1.length
  | 0 => (α 0).2.1
  | k + 1 => by
    obtain ⟨u, hu_cut, hu_eq⟩ := hα k
    have hu2 : 2 ≤ ((α k).1.getLast (α k).2.2.ne_nil :: u).length := hu_cut.1
    have ih := cutIdx_length_ge α hα k
    rw [hu_eq, List.length_append]
    simp only [List.length_cons] at hu2
    omega

private def cutPiece {P : V → Prop} {adj : V → V → Prop} {E : Type*}
    (T : V → V → E → E) (J : V → Set E) (σ : CutIdx P adj) : Set E :=
  ggdcPathCompose T (σ.1.map Subtype.val) '' J (σ.1.getLast σ.2.2.ne_nil).1

private lemma cutNext_eq_finset {P : V → Prop} [Fintype {i : V // P i}]
    [DecidableEq {i : V // P i}] {adj : V → V → Prop} {t : V → V → ℝ} {δ : ℝ} {L : ℕ}
    (hL : ∀ p : List {i : V // P i},
      IsMinRatioCut (fun a b ↦ adj a.1 b.1) (fun a b ↦ t a.1 b.1) δ p → p.length ≤ L)
    (α : CutIdx P adj) :
    let V₀ := {i : V // P i}
    let adj₀ : V₀ → V₀ → Prop := fun a b ↦ adj a.1 b.1
    let t₀ : V₀ → V₀ → ℝ := fun a b ↦ t a.1 b.1
    let i := α.1.getLast α.2.2.ne_nil
    cutNext t δ α =
      (((minRatioCutFinset adj₀ t₀ δ L i).attach.image fun p ↦
        (⟨α.1 ++ p.1.tail, Nat.le_trans α.2.1 (by simp), by
          have hp := (mem_minRatioCutFinset_iff hL i p.1).mp p.2
          have hcons := cons_tail_eq_of_head? hp.2.2.1.ne_nil hp.1
          exact isDirectedPath_append_tail α.2.2 (hcons ▸ hp.2.2.1)⟩ :
          CutIdx P adj) : Finset (CutIdx P adj)) : Set (CutIdx P adj)) := by
  intro V₀ adj₀ t₀ i
  ext τ
  rw [Finset.mem_coe, Finset.mem_image]
  constructor
  · rintro ⟨u, hu_cut, hτ_eq⟩
    have hmem : i :: u ∈ minRatioCutFinset adj₀ t₀ δ L i :=
      (mem_minRatioCutFinset_iff hL i (i :: u)).mpr ⟨rfl, hu_cut⟩
    refine ⟨⟨i :: u, hmem⟩, Finset.mem_attach _ _, ?_⟩
    exact Subtype.ext hτ_eq.symm
  · rintro ⟨p, _, hτ_eq⟩
    obtain ⟨hp_head, hp_cut⟩ := (mem_minRatioCutFinset_iff hL i p.1).mp p.2
    have hp_cons := cons_tail_eq_of_head? hp_cut.2.1.ne_nil hp_head
    exact ⟨p.1.tail, hp_cons ▸ hp_cut, (congrArg Subtype.val hτ_eq).symm⟩

private lemma cutPiece_nonempty_isCompact {P : V → Prop} {E : Type*} [MetricSpace E]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) (α : CutIdx P adj) :
    (cutPiece T J α).Nonempty ∧ IsCompact (cutPiece T J α) := by
  have hsim := isSimilarity_ggdcPathCompose (fun _ _ h ↦ hG.isSimilarity h)
    (isDirectedPath_map_subtype (P := P) (adj := adj) α.2.2)
  exact ⟨(hG.nonempty _).image _, (hG.isCompact _).image hsim.continuous⟩

private lemma diam_cutPiece {P : V → Prop} {E : Type*} [MetricSpace E]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) (α : CutIdx P adj) :
    Metric.diam (cutPiece T J α) =
      ggdcPathRatio t (α.1.map Subtype.val) * Metric.diam (J (α.1.getLast α.2.2.ne_nil).1) :=
  (isSimilarity_ggdcPathCompose (fun _ _ h ↦ hG.isSimilarity h)
    (isDirectedPath_map_subtype (P := P) (adj := adj) α.2.2)).diam_image _

private lemma cutPiece_ratio_append {P : V → Prop} {adj : V → V → Prop} (t : V → V → ℝ)
    {α β : CutIdx P adj} {u : List {i : V // P i}} (hβ_eq : β.1 = α.1 ++ u) :
    ggdcPathRatio t (β.1.map Subtype.val) =
      ggdcPathRatio t (α.1.map Subtype.val) *
        ggdcPathRatio (fun a b ↦ t a.1 b.1) (α.1.getLast α.2.2.ne_nil :: u) := by
  have hmap_α : α.1.map Subtype.val ≠ [] := mt List.map_eq_nil_iff.mp α.2.2.ne_nil
  rw [hβ_eq, List.map_append, ggdcPathRatio_append_tail t (α.1.map Subtype.val)
    (u.map Subtype.val) hmap_α, List.getLast_map, ← List.map_cons,
    ggdcPathRatio_map_subtype (P := P) t (α.1.getLast α.2.2.ne_nil :: u)]

private lemma cutPiece_nest {P : V → Prop} {E : Type*} [MetricSpace E]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) {d_min d_max δ : ℝ}
    (hδ_pos : 0 < δ) (hd_min_pos : 0 < d_min) (hδ_diam : δ * d_max < d_min / 2)
    (hd_min : ∀ i : V, d_min ≤ Metric.diam (J i))
    (hd_max : ∀ i : V, Metric.diam (J i) ≤ d_max)
    (α β : CutIdx P adj) (hβ : β ∈ cutNext t δ α) :
    cutPiece T J β ⊆ cutPiece T J α ∧
      Metric.diam (cutPiece T J β) < Metric.diam (cutPiece T J α) := by
  obtain ⟨u, hu_cut, hβ_eq⟩ := hβ
  have hα_ne := α.2.2.ne_nil
  have hβ_ne := β.2.2.ne_nil
  have hmap_α : α.1.map Subtype.val ≠ [] := mt List.map_eq_nil_iff.mp hα_ne
  have hlast_α : (α.1.map Subtype.val).getLast hmap_α = (α.1.getLast hα_ne).1 :=
    List.getLast_map _
  have hu_map_path := isDirectedPath_map_subtype (P := P) (adj := adj) hu_cut.2.1
  have hlast_u : ((α.1.getLast hα_ne :: u).map Subtype.val).getLast hu_map_path.ne_nil =
      (β.1.getLast hβ_ne).1 := by
    have h1 : β.1.getLast hβ_ne = (α.1.getLast hα_ne :: u).getLast (List.cons_ne_nil _ _) := by
      cases hu_c : u with
      | nil => have := hu_cut.1; simp [hu_c] at this
      | cons v r => simp [hβ_eq, hu_c]
    rw [List.getLast_map, h1]
  have hu_sub : ggdcPathCompose T ((α.1.getLast hα_ne :: u).map Subtype.val) ''
      J (β.1.getLast hβ_ne).1 ⊆ J (α.1.getLast hα_ne).1 := by
    have hs := ggdcPathCompose_image_subset hG _ hu_map_path
    rwa [hlast_u] at hs
  have hcomp_eq : ggdcPathCompose T (β.1.map Subtype.val) =
      ggdcPathCompose T (α.1.map Subtype.val) ∘
        ggdcPathCompose T ((α.1.getLast hα_ne :: u).map Subtype.val) := by
    rw [hβ_eq, List.map_append,
      ggdcPathCompose_append_tail T (α.1.map Subtype.val) (u.map Subtype.val) hmap_α,
      hlast_α, List.map_cons]
  have hsub_B : cutPiece T J β ⊆ cutPiece T J α := by
    change ggdcPathCompose T (β.1.map Subtype.val) '' J (β.1.getLast hβ_ne).1 ⊆
      ggdcPathCompose T (α.1.map Subtype.val) '' J (α.1.getLast hα_ne).1
    rw [hcomp_eq, Set.image_comp]
    exact Set.image_mono hu_sub
  have hdiam_lt : Metric.diam (cutPiece T J β) < Metric.diam (cutPiece T J α) := by
    rw [diam_cutPiece hG β, diam_cutPiece hG α, cutPiece_ratio_append t hβ_eq]
    have hr_α_pos : 0 < ggdcPathRatio t (α.1.map Subtype.val) :=
      ggdcPathRatio_pos (fun _ _ h ↦ hG.ratio_pos h)
        (isDirectedPath_map_subtype (P := P) (adj := adj) α.2.2)
    calc ggdcPathRatio t (α.1.map Subtype.val) *
            ggdcPathRatio (fun a b ↦ t a.1 b.1) (α.1.getLast hα_ne :: u) *
            Metric.diam (J (β.1.getLast hβ_ne).1)
        ≤ ggdcPathRatio t (α.1.map Subtype.val) * δ * d_max := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hu_cut.2.2.1 hr_α_pos.le)
            (hd_max _) Metric.diam_nonneg (mul_nonneg hr_α_pos.le hδ_pos.le)
      _ = ggdcPathRatio t (α.1.map Subtype.val) * (δ * d_max) := by ring
      _ < ggdcPathRatio t (α.1.map Subtype.val) * (d_min / 2) :=
          mul_lt_mul_of_pos_left hδ_diam hr_α_pos
      _ ≤ ggdcPathRatio t (α.1.map Subtype.val) * d_min :=
          mul_le_mul_of_nonneg_left (by linarith) hr_α_pos.le
      _ ≤ ggdcPathRatio t (α.1.map Subtype.val) * Metric.diam (J (α.1.getLast hα_ne).1) :=
          mul_le_mul_of_nonneg_left (hd_min _) hr_α_pos.le
  exact ⟨hsub_B, hdiam_lt⟩

private lemma cutPiece_tendsto_diam [Finite V] {P : V → Prop} {E : Type*} [MetricSpace E]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) {d_max δ : ℝ}
    (hd_max : ∀ i : V, Metric.diam (J i) ≤ d_max)
    (α : ℕ → CutIdx P adj) (hα : IsAdmissibleSeq (cutNext t δ) α) :
    Tendsto (fun k ↦ Metric.diam (cutPiece T J (α k))) atTop (𝓝 0) := by
  obtain ⟨Cg, hCg_pos, rg, hrg_mem, hdec_path⟩ := hG.exists_pathRatio_decay
  have hlen_grow := cutIdx_length_ge α hα
  have hbound : ∀ k : ℕ, Metric.diam (cutPiece T J (α k)) ≤ (Cg * d_max) * rg ^ k := fun k ↦ by
    rw [diam_cutPiece hG (α k)]
    have hk_len : k ≤ ((α k).1.map Subtype.val).length - 1 := by
      rw [List.length_map]
      have := hlen_grow k
      omega
    have hpow_le : rg ^ (((α k).1.map Subtype.val).length - 1) ≤ rg ^ k :=
      pow_le_pow_of_le_one hrg_mem.1.le hrg_mem.2.le hk_len
    have hrat_le : ggdcPathRatio t ((α k).1.map Subtype.val) ≤ Cg * rg ^ k :=
      (hdec_path (isDirectedPath_map_subtype (P := P) (adj := adj) (α k).2.2)).trans
        (mul_le_mul_of_nonneg_left hpow_le hCg_pos.le)
    calc ggdcPathRatio t ((α k).1.map Subtype.val) *
            Metric.diam (J ((α k).1.getLast (α k).2.2.ne_nil).1)
        ≤ (Cg * rg ^ k) * d_max :=
          mul_le_mul hrat_le (hd_max _) Metric.diam_nonneg
            (mul_nonneg hCg_pos.le (pow_nonneg hrg_mem.1.le k))
      _ = (Cg * d_max) * rg ^ k := by ring
  have htend_hi : Tendsto (fun k : ℕ ↦ (Cg * d_max) * rg ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hrg_mem.1.le hrg_mem.2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_hi
    (Eventually.of_forall fun _ ↦ Metric.diam_nonneg) (Eventually.of_forall hbound)

private lemma cutPiece_drop_suffix {E : Type*} [MetricSpace E]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) (p : ℕ) :
    ∀ (m : ℕ) (q : List V) (hq : IsDirectedPath adj q), q.length = p + 2 + m →
      ggdcPathCompose T q '' J (q.getLast hq.ne_nil) ⊆
        ggdcPathCompose T (q.take (p + 2)) ''
          J ((q.take (p + 2)).getLast (isDirectedPath_prefix_of_ge_one hq (by omega)).ne_nil)
  | 0, q, _, hlen => by
    have ht : q.take (p + 2) = q := List.take_of_length_le (by omega)
    simp [ht]
  | m + 1, q, hq, hlen => by
    rcases q with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp at hlen
    · simp only [List.length_singleton] at hlen; omega
    · have hq_drop := hq.dropLast
      have hadj := hq.getLast_dropLast_adj
      have hdrop_eq : (a :: b :: l).dropLast ++
          [(a :: b :: l).getLast (List.cons_ne_nil _ _)] = a :: b :: l :=
        List.dropLast_append_getLast (List.cons_ne_nil _ _)
      have hcomp : ggdcPathCompose T (a :: b :: l) =
          ggdcPathCompose T (a :: b :: l).dropLast ∘
            T ((a :: b :: l).dropLast.getLast hq_drop.ne_nil)
              ((a :: b :: l).getLast (List.cons_ne_nil _ _)) := by
        conv_lhs => rw [← hdrop_eq]
        exact ggdcPathCompose_append_singleton T _ _ hq_drop.ne_nil
      have hstep : ggdcPathCompose T (a :: b :: l) ''
            J ((a :: b :: l).getLast (List.cons_ne_nil _ _)) ⊆
          ggdcPathCompose T (a :: b :: l).dropLast ''
            J ((a :: b :: l).dropLast.getLast hq_drop.ne_nil) := by
        rw [hcomp, Set.image_comp]
        exact Set.image_mono (hG.image_subset hadj)
      have hlen_d : (a :: b :: l).dropLast.length = p + 2 + m := by
        simp only [List.length_dropLast, List.length_cons] at hlen ⊢
        omega
      have htake_d : (a :: b :: l).dropLast.take (p + 2) = (a :: b :: l).take (p + 2) := by
        rw [List.dropLast_eq_take, List.take_take]
        congr 1
        simp only [List.length_cons] at hlen ⊢
        omega
      have hih := cutPiece_drop_suffix hG p m (a :: b :: l).dropLast hq_drop hlen_d
      simpa only [htake_d] using hstep.trans hih

private lemma nestedLimitSet_cutPiece_subset [Finite V] (P : V → Prop) {E : Type*} [MetricSpace E]
    [CompleteSpace E] {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) (δ : ℝ) :
    nestedLimitSet (cutNext (P := P) t δ) (cutPiece (P := P) (adj := adj) T J) ⊆
      ggdcAttractorUnion hG := by
  intro θ hθ
  rw [mem_nestedLimitSet_iff] at hθ
  obtain ⟨α, hα_adm, hθ_inter⟩ := hθ
  rw [ggdcAttractorUnion_eq_iInter_pathImage hG, mem_iInter]
  intro p
  have hθ_mem_k : θ ∈ cutPiece T J (α (p + 1)) := by
    have : θ ∈ ⋂ k, cutPiece T J (α k) := by rw [hθ_inter]; exact mem_singleton θ
    exact mem_iInter.mp this (p + 1)
  have hlen_p1 : p + 2 ≤ (α (p + 1)).1.length := cutIdx_length_ge α hα_adm (p + 1)
  let σ := ((α (p + 1)).1.map Subtype.val).take (p + 2)
  have hmap_path := isDirectedPath_map_subtype (P := P) (adj := adj) (α (p + 1)).2.2
  have hσ_len : σ.length = p + 2 := by
    dsimp [σ]
    rw [List.length_take, List.length_map]
    exact min_eq_left hlen_p1
  have hσ_path : IsDirectedPath adj σ := isDirectedPath_prefix_of_ge_one hmap_path (by omega)
  have hB_sub_σ : cutPiece T J (α (p + 1)) ⊆
      ggdcPathCompose T σ '' J (σ.getLast hσ_path.ne_nil) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hlen_p1
    have hres := cutPiece_drop_suffix hG p m ((α (p + 1)).1.map Subtype.val) hmap_path
      (by rw [List.length_map]; exact hm)
    have hlast_eq : ((α (p + 1)).1.map Subtype.val).getLast hmap_path.ne_nil =
        ((α (p + 1)).1.getLast (α (p + 1)).2.2.ne_nil).1 := List.getLast_map _
    simpa only [cutPiece, hlast_eq, σ] using hres
  exact mem_iUnion.mpr ⟨⟨σ, hσ_len, hσ_path⟩, hB_sub_σ hθ_mem_k⟩

private lemma cutPiece_branch_prefix_subset {P : V → Prop} {E : Type*} [MetricSpace E]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) {δ : ℝ}
    {α γ : CutIdx P adj} {u_γ : List {i : V // P i}}
    (hu_γ : IsMinRatioCut (fun a b ↦ adj a.1 b.1) (fun a b ↦ t a.1 b.1) δ
      (α.1.getLast α.2.2.ne_nil :: u_γ))
    (hγ_eq : γ.1 = α.1 ++ u_γ) {k : ℕ} {pref : List {i : V // P i}} (hpref_ne : pref ≠ [])
    (hk_len : k < (α.1.getLast α.2.2.ne_nil :: u_γ).length)
    (htake_γ : (α.1.getLast α.2.2.ne_nil :: u_γ).take k = pref) :
    cutPiece T J γ ⊆
      (ggdcPathCompose T (α.1.map Subtype.val) ∘ ggdcPathCompose T (pref.map Subtype.val)) ''
        (T (pref.getLast hpref_ne).1 ((α.1.getLast α.2.2.ne_nil :: u_γ)[k]).1 ''
          J ((α.1.getLast α.2.2.ne_nil :: u_γ)[k]).1) := by
  let q := α.1.getLast α.2.2.ne_nil :: u_γ
  have hdrop_q : q = pref ++ q.drop k := (List.take_append_drop k q).symm.trans (by rw [htake_γ])
  have hdrop_ne : q.drop k ≠ [] := by
    intro h
    have h1 : (q.drop k).length = 0 := congrArg List.length h
    rw [List.length_drop] at h1
    exact absurd h1 (Nat.sub_ne_zero_of_lt hk_len)
  have hdrop_cons : q.drop k = q[k] :: q.drop (k + 1) := List.drop_eq_getElem_cons hk_len
  have hq_split : q = pref ++ q[k] :: q.drop (k + 1) := by rw [← hdrop_cons]; exact hdrop_q
  have hsub_p : IsDirectedPath (fun a b ↦ adj a.1 b.1) (q[k] :: q.drop (k + 1)) := by
    rw [← hdrop_cons]
    exact ⟨hdrop_ne, hu_γ.2.1.isChain.drop k⟩
  have hq_path_drop := isDirectedPath_map_subtype (P := P) (adj := adj) hsub_p
  have hlast_q : ((q[k] :: q.drop (k + 1)).map Subtype.val).getLast hq_path_drop.ne_nil =
      (γ.1.getLast γ.2.2.ne_nil).1 := by
    have hq_last : q.getLast (List.cons_ne_nil _ _) = γ.1.getLast γ.2.2.ne_nil := by
      have hu_ne : u_γ ≠ [] := by intro h; have h2 := hu_γ.1; simp [h] at h2
      dsimp only [q]
      simp only [hγ_eq]
      rw [List.getLast_cons hu_ne, List.getLast_append_of_ne_nil _ hu_ne]
    have hd_last : (q[k] :: q.drop (k + 1)).getLast (List.cons_ne_nil _ _) =
        q.getLast (List.cons_ne_nil _ _) := by
      have hlen_gt : k < q.length := hk_len
      have hdrop_len : (q.drop k).length = q.length - k := List.length_drop
      have hsub_pos : 0 < q.length - k := Nat.sub_pos_of_lt hlen_gt
      have h1 : (q[k] :: q.drop (k + 1)).getLast (List.cons_ne_nil _ _) =
          (q.drop k).getLast hdrop_ne := by
        congr 1
        exact hdrop_cons.symm
      rw [h1, List.getLast_eq_getElem, List.getLast_eq_getElem]
      have hl_lt : (q.drop k).length - 1 < (q.drop k).length :=
        Nat.sub_lt (by rw [hdrop_len]; exact hsub_pos) zero_lt_one
      have h1_idx : (q.drop k)[(q.drop k).length - 1]'hl_lt =
          q[k + ((q.drop k).length - 1)]'(by rw [hdrop_len]; omega) := List.getElem_drop
      rw [h1_idx]
      congr 1
      omega
    rw [List.getLast_map, hd_last, hq_last]
  have hsub_tail : ggdcPathCompose T ((q[k] :: q.drop (k + 1)).map Subtype.val) ''
      J (γ.1.getLast γ.2.2.ne_nil).1 ⊆ J (q[k]).1 := by
    have hs := ggdcPathCompose_image_subset hG _ hq_path_drop
    rwa [hlast_q] at hs
  have hpref_edge : ggdcPathCompose T (q.map Subtype.val) =
      ggdcPathCompose T (pref.map Subtype.val) ∘
        T (pref.getLast hpref_ne).1 (q[k]).1 ∘
          ggdcPathCompose T ((q[k] :: q.drop (k + 1)).map Subtype.val) := by
    conv_lhs => rw [hq_split, List.map_append, List.map_cons]
    rw [ggdcPathCompose_append_cons T (pref.map Subtype.val) (q[k]).1
        ((q.drop (k + 1)).map Subtype.val),
      ggdcPathCompose_append_singleton T (pref.map Subtype.val) (q[k]).1
        (mt List.map_eq_nil_iff.mp hpref_ne),
      List.getLast_map, ← List.map_cons, Function.comp_assoc]
  have hfull_comp : ggdcPathCompose T (γ.1.map Subtype.val) =
      (ggdcPathCompose T (α.1.map Subtype.val) ∘ ggdcPathCompose T (pref.map Subtype.val)) ∘
        T (pref.getLast hpref_ne).1 (q[k]).1 ∘
          ggdcPathCompose T ((q[k] :: q.drop (k + 1)).map Subtype.val) := by
    rw [hγ_eq, List.map_append,
      ggdcPathCompose_append_tail T (α.1.map Subtype.val) (u_γ.map Subtype.val)
        (mt List.map_eq_nil_iff.mp α.2.2.ne_nil),
      List.getLast_map, ← List.map_cons]
    change ggdcPathCompose T (α.1.map Subtype.val) ∘ ggdcPathCompose T (q.map Subtype.val) = _
    rw [hpref_edge, Function.comp_assoc]
  change ggdcPathCompose T (γ.1.map Subtype.val) '' J (γ.1.getLast γ.2.2.ne_nil).1 ⊆
    (ggdcPathCompose T (α.1.map Subtype.val) ∘ ggdcPathCompose T (pref.map Subtype.val)) ''
      (T (pref.getLast hpref_ne).1 (q[k]).1 '' J (q[k]).1)
  have hsub1 : (T (pref.getLast hpref_ne).1 (q[k]).1 ∘
      ggdcPathCompose T ((q[k] :: q.drop (k + 1)).map Subtype.val)) ''
        J (γ.1.getLast γ.2.2.ne_nil).1 ⊆
      T (pref.getLast hpref_ne).1 (q[k]).1 '' J (q[k]).1 := by
    rw [Set.image_comp]
    exact Set.image_mono hsub_tail
  rw [hfull_comp, Set.image_comp]
  exact Set.image_mono hsub1

private lemma pairwiseDisjoint_interior_cutPiece {P : V → Prop}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) (δ : ℝ) (α : CutIdx P adj) :
    (cutNext t δ α).PairwiseDisjoint fun γ ↦ interior (cutPiece T J γ) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hne
  obtain ⟨u₁, hu₁_cut, hγ₁_eq⟩ := hγ₁
  obtain ⟨u₂, hu₂_cut, hγ₂_eq⟩ := hγ₂
  let q₁ := α.1.getLast α.2.2.ne_nil :: u₁
  let q₂ := α.1.getLast α.2.2.ne_nil :: u₂
  have hq_ne : q₁ ≠ q₂ := fun heq ↦ hne <| Subtype.ext <| by
    rw [hγ₁_eq, hγ₂_eq]; congr 1; exact (List.cons.inj heq).2
  obtain ⟨k, hk₁, hk₂, hk1, htake_eq, hne_k⟩ :=
    exists_first_diff_of_isMinRatioCut hu₁_cut hu₂_cut rfl hq_ne
  let pref := q₁.take k
  have hpref_ne : pref ≠ [] := by
    intro h
    have h1 : pref.length = 0 := congrArg List.length h
    have h2 : pref.length = k := List.length_take_of_le hk₁.le
    have h3 : 1 ≤ k := hk1
    omega
  have hpref_path := isDirectedPath_map_subtype (P := P) (adj := adj)
    (isDirectedPath_prefix_of_ge_one hu₁_cut.2.1 hk1)
  let u := (pref.getLast hpref_ne).1
  let v₁ := q₁[k].1
  let v₂ := q₂[k].1
  have hk_pos : 0 < k := hk1
  have hk1_lt : k - 1 < k := Nat.sub_lt hk_pos zero_lt_one
  have hk_lt_q₁ : k < q₁.length := hk₁
  have hk_lt_q₂ : k < q₂.length := hk₂
  have hlen_pref : pref.length = k := List.length_take_of_le hk_lt_q₁.le
  have hlast₁ : pref.getLast hpref_ne = q₁[k - 1]'(hk1_lt.trans hk_lt_q₁) := by
    rw [List.getLast_eq_getElem]
    have hidx : pref[pref.length - 1]'(by omega) = pref[k - 1]'(by omega) := by
      congr 1; omega
    rw [hidx]
    exact List.getElem_take
  have hlast₂ : pref.getLast hpref_ne = q₂[k - 1]'(hk1_lt.trans hk_lt_q₂) := by
    rw [List.getLast_eq_getElem]
    have hidx : pref[pref.length - 1]'(by omega) = pref[k - 1]'(by omega) := by
      congr 1; omega
    rw [hidx]
    have htake_el : pref[k - 1]'(by omega) =
        (q₂.take k)[k - 1]'(by rw [List.length_take]; omega) := by
      congr 1
    rw [htake_el]
    exact List.getElem_take
  have huv₁ : adj u v₁ := by
    have hch := List.isChain_iff_getElem.mp hu₁_cut.2.1.isChain (k - 1) (by omega)
    have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    have hidx : (q₁[k - 1]'(hk1_lt.trans hk_lt_q₁)).1 = u := congrArg Subtype.val hlast₁.symm
    change adj u q₁[k].1
    rw [← hidx]
    simpa only [hsub] using hch
  have huv₂ : adj u v₂ := by
    have hch := List.isChain_iff_getElem.mp hu₂_cut.2.1.isChain (k - 1) (by omega)
    have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    have hidx : (q₂[k - 1]'(hk1_lt.trans hk_lt_q₂)).1 = u := congrArg Subtype.val hlast₂.symm
    change adj u q₂[k].1
    rw [← hidx]
    simpa only [hsub] using hch
  have hv_ne : v₁ ≠ v₂ := fun heq ↦ hne_k (Subtype.ext heq)
  have hchild_disj : Disjoint (interior (T u v₁ '' J v₁)) (interior (T u v₂ '' J v₂)) :=
    hG.pairwise_disjoint_child_interior u
      (show (⟨v₁, huv₁⟩ : {j : V // adj u j}) ≠ ⟨v₂, huv₂⟩ from
        fun h ↦ hv_ne (congrArg (Subtype.val : {j : V // adj u j} → V) h))
  let F_map := ggdcPathCompose T (α.1.map Subtype.val) ∘ ggdcPathCompose T (pref.map Subtype.val)
  have hsim_F : IsSimilarity
      (ggdcPathRatio t (α.1.map Subtype.val) * ggdcPathRatio t (pref.map Subtype.val)) F_map :=
    (isSimilarity_ggdcPathCompose (fun _ _ h ↦ hG.isSimilarity h)
      (isDirectedPath_map_subtype (P := P) (adj := adj) α.2.2)).comp
      (isSimilarity_ggdcPathCompose (fun _ _ h ↦ hG.isSimilarity h) hpref_path)
  have hsub1 : interior (cutPiece T J γ₁) ⊆ F_map '' interior (T u v₁ '' J v₁) := by
    rw [hsim_F.image_interior]
    exact interior_mono (cutPiece_branch_prefix_subset hG hu₁_cut hγ₁_eq hpref_ne hk₁ rfl)
  have hsub2 : interior (cutPiece T J γ₂) ⊆ F_map '' interior (T u v₂ '' J v₂) := by
    rw [hsim_F.image_interior]
    exact interior_mono (cutPiece_branch_prefix_subset hG hu₂_cut hγ₂_eq hpref_ne hk₂ htake_eq.symm)
  exact (Set.disjoint_image_of_injective hsim_F.injective hchild_disj).mono hsub1 hsub2

private lemma minRatioCut_ratio_lower {P : V → Prop} {adj : V → V → Prop} {t : V → V → ℝ}
    {t_min δ : ℝ} (ht_min_pos : 0 < t_min) (ht_min_bnd : ∀ i j : V, adj i j → t_min ≤ t i j)
    {α γ : CutIdx P adj} {u_γ : List {i : V // P i}}
    (hu_γ : IsMinRatioCut (fun a b ↦ adj a.1 b.1) (fun a b ↦ t a.1 b.1) δ
      (α.1.getLast α.2.2.ne_nil :: u_γ))
    (hγ_eq : γ.1 = α.1 ++ u_γ)
    (hr_α_nn : 0 ≤ ggdcPathRatio t (α.1.map Subtype.val)) :
    ggdcPathRatio t (α.1.map Subtype.val) * t_min * δ ≤
      ggdcPathRatio t (γ.1.map Subtype.val) := by
  let V₀ := {i : V // P i}
  let adj₀ : V₀ → V₀ → Prop := fun a b ↦ adj a.1 b.1
  let t₀ : V₀ → V₀ → ℝ := fun a b ↦ t a.1 b.1
  let q := α.1.getLast α.2.2.ne_nil :: u_γ
  have hq2 : 2 ≤ q.length := hu_γ.1
  rcases hqc : q with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp [hqc] at hq2
  · simp [hqc] at hq2
  · have hq_path : IsDirectedPath adj₀ (a :: b :: l) := hqc ▸ hu_γ.2.1
    have hq_drop_lt : δ < ggdcPathRatio t₀ (a :: b :: l).dropLast := by
      rw [← hqc]
      exact ggdcPathRatio_dropLast_gt_of_isMinRatioCut hu_γ
    have hq_last_adj := hq_path.getLast_dropLast_adj
    have hq_split : ggdcPathRatio t₀ (a :: b :: l) =
        ggdcPathRatio t₀ (a :: b :: l).dropLast *
          t₀ ((a :: b :: l).dropLast.getLast hq_path.dropLast.ne_nil)
            ((a :: b :: l).getLast (List.cons_ne_nil _ _)) := by
      conv_lhs => rw [← List.dropLast_append_getLast (List.cons_ne_nil a (b :: l))]
      exact ggdcPathRatio_append_singleton t₀ _ _ hq_path.dropLast.ne_nil
    have hq_drop_nn : 0 ≤ ggdcPathRatio t₀ (a :: b :: l).dropLast := by
      have := ggdcPathRatio_pos
        (fun (x y : V₀) (h : adj x.1 y.1) ↦ ht_min_pos.trans_le (ht_min_bnd x.1 y.1 h))
        hq_path.dropLast
      exact this.le
    have hq_lb : t_min * δ ≤ ggdcPathRatio t₀ q := by
      rw [hqc, hq_split]
      calc t_min * δ
          ≤ t_min * ggdcPathRatio t₀ (a :: b :: l).dropLast :=
            mul_le_mul_of_nonneg_left hq_drop_lt.le ht_min_pos.le
        _ ≤ t₀ _ _ * ggdcPathRatio t₀ (a :: b :: l).dropLast :=
            mul_le_mul_of_nonneg_right (ht_min_bnd _ _ hq_last_adj) hq_drop_nn
        _ = ggdcPathRatio t₀ (a :: b :: l).dropLast * t₀ _ _ := mul_comm _ _
    rw [cutPiece_ratio_append t hγ_eq]
    calc ggdcPathRatio t (α.1.map Subtype.val) * t_min * δ
        = ggdcPathRatio t (α.1.map Subtype.val) * (t_min * δ) := by ring
      _ ≤ ggdcPathRatio t (α.1.map Subtype.val) * ggdcPathRatio t₀ q :=
          mul_le_mul_of_nonneg_left hq_lb hr_α_nn

private lemma cutPiece_sep_card_le {P : V → Prop}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J)
    {t_min d_max vol_min vol_ball δ : ℝ} (ht_min_pos : 0 < t_min)
    (ht_min_bnd : ∀ i j : V, adj i j → t_min ≤ t i j)
    (hd_max_pos : 0 < d_max) (hd_max : ∀ i : V, Metric.diam (J i) ≤ d_max)
    (hvol_min : ∀ i : V, ENNReal.ofReal vol_min ≤ volume (interior (J i)))
    (hvol_min_pos : 0 < vol_min) (hvol_ball : vol_ball = (volume (Metric.ball (0 : E) 1)).toReal)
    (hvol_ball_pos : 0 < vol_ball) (hδ_pos : 0 < δ)
    (hnext_fin : ∀ α : CutIdx P adj, (cutNext t δ α).Finite)
    {ρ : CutIdx P adj → ℝ}
    (hρ_diam : ∀ α : CutIdx P adj,
      ρ α * Metric.diam (cutPiece T J α) ≤
        ggdcPathRatio t (α.1.map Subtype.val) * (δ * d_max / 2))
    (α β : CutIdx P adj) (hβ : β ∈ cutNext t δ α) :
    ({γ ∈ cutNext t δ α | γ ≠ β ∧ ∃ x ∈ cutPiece T J β, ∃ y ∈ cutPiece T J γ,
        dist x y ≤ ρ α * Metric.diam (cutPiece T J α)}.ncard : ℝ) ≤
      ((3 * d_max / t_min) ^ Module.finrank ℝ E) * vol_ball / vol_min := by
  let c : ℝ := ((3 * d_max / t_min) ^ Module.finrank ℝ E) * vol_ball / vol_min
  have hc_nn : 0 ≤ c := by positivity
  let S_near : Set (CutIdx P adj) :=
    {γ ∈ cutNext t δ α | γ ≠ β ∧ ∃ x ∈ cutPiece T J β, ∃ y ∈ cutPiece T J γ,
      dist x y ≤ ρ α * Metric.diam (cutPiece T J α)}
  have hS_fin : S_near.Finite := (hnext_fin α).subset fun _ h ↦ h.1
  by_cases hSne : S_near.Nonempty
  swap
  · change (S_near.ncard : ℝ) ≤ c
    rw [Set.not_nonempty_iff_eq_empty.mp hSne, Set.ncard_empty]
    simpa using hc_nn
  obtain ⟨γ₀, hγ₀⟩ := hSne
  obtain ⟨x₀, hx₀_β, _, _, _⟩ := hγ₀.2.2
  let r_α : ℝ := ggdcPathRatio t (α.1.map Subtype.val)
  have hr_α_pos : 0 < r_α :=
    ggdcPathRatio_pos (fun _ _ h ↦ hG.ratio_pos h)
      (isDirectedPath_map_subtype (P := P) (adj := adj) α.2.2)
  have hdiam_child : ∀ γ ∈ cutNext t δ α, Metric.diam (cutPiece T J γ) ≤ r_α * (δ * d_max) := by
    intro γ hγ
    obtain ⟨u_γ, hu_γ, hγ_eq⟩ := hγ
    rw [diam_cutPiece hG γ, cutPiece_ratio_append t hγ_eq, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hu_γ.2.2.1 hr_α_pos.le)
      (hd_max _) Metric.diam_nonneg (mul_nonneg hr_α_pos.le hδ_pos.le)
  have hdiam_β := hdiam_child β hβ
  have hsub_ball : ∀ γ ∈ S_near,
      interior (cutPiece T J γ) ⊆ Metric.ball x₀ (3 * r_α * δ * d_max) := by
    intro γ hγ z hz
    obtain ⟨x_γ, hx_γ, y_γ, hy_γ, hdist_xy⟩ := hγ.2.2
    have hdiam_γ := hdiam_child γ hγ.1
    have h1 : dist z y_γ ≤ Metric.diam (cutPiece T J γ) :=
      Metric.dist_le_diam_of_mem (cutPiece_nonempty_isCompact hG γ).2.isBounded
        (interior_subset hz) hy_γ
    have h2 : dist y_γ x_γ ≤ ρ α * Metric.diam (cutPiece T J α) := dist_comm x_γ y_γ ▸ hdist_xy
    have h3 : dist x_γ x₀ ≤ Metric.diam (cutPiece T J β) :=
      Metric.dist_le_diam_of_mem (cutPiece_nonempty_isCompact hG β).2.isBounded hx_γ hx₀_β
    rw [Metric.mem_ball]
    have hsum_le : dist z x₀ ≤ r_α * (δ * d_max) + r_α * (δ * d_max / 2) + r_α * (δ * d_max) := by
      have htri := dist_triangle4 z y_γ x_γ x₀
      linarith [htri, h1, h2, h3, hρ_diam α, hdiam_β, hdiam_γ]
    have hrad : r_α * δ * d_max > 0 := mul_pos (mul_pos hr_α_pos hδ_pos) hd_max_pos
    calc dist z x₀ ≤ r_α * (δ * d_max) + r_α * (δ * d_max / 2) + r_α * (δ * d_max) := hsum_le
      _ = (5 / 2 : ℝ) * (r_α * δ * d_max) := by ring
      _ < 3 * (r_α * δ * d_max) := by linarith
      _ = 3 * r_α * δ * d_max := by ring
  have hdisj_int := pairwiseDisjoint_interior_cutPiece hG δ α (P := P)
  have hvol_γ : ∀ γ ∈ cutNext t δ α,
      ENNReal.ofReal ((r_α * t_min * δ) ^ Module.finrank ℝ E * vol_min) ≤
        volume (interior (cutPiece T J γ)) := fun γ hγ ↦ by
    obtain ⟨u_γ, hu_γ, hγ_eq⟩ := hγ
    have hsim_γ := isSimilarity_ggdcPathCompose (fun _ _ h ↦ hG.isSimilarity h)
      (isDirectedPath_map_subtype (P := P) (adj := adj) γ.2.2)
    let j := (γ.1.getLast γ.2.2.ne_nil).1
    have hB_int : interior (cutPiece T J γ) =
        ggdcPathCompose T (γ.1.map Subtype.val) '' interior (J j) := by
      change interior (ggdcPathCompose T (γ.1.map Subtype.val) '' J j) = _
      exact (hsim_γ.image_interior (J j)).symm
    rw [hB_int, hsim_γ.volume_image (interior (J j))]
    have hrat_lb := minRatioCut_ratio_lower ht_min_pos ht_min_bnd hu_γ hγ_eq hr_α_pos.le
    have hpow_le : (r_α * t_min * δ) ^ Module.finrank ℝ E ≤
        ggdcPathRatio t (γ.1.map Subtype.val) ^ Module.finrank ℝ E :=
      pow_le_pow_left₀ (by positivity) hrat_lb _
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hpow_le) (hvol_min j)
  let Sfin := hS_fin.toFinset
  have hdisj_fin : (Sfin : Set (CutIdx P adj)).PairwiseDisjoint fun γ ↦ interior (cutPiece T J γ) :=
    hdisj_int.subset fun _ h ↦ (hS_fin.mem_toFinset.mp h).1
  have hmeas_fin : ∀ γ ∈ Sfin, MeasurableSet (interior (cutPiece T J γ)) := fun _ _ ↦
    isOpen_interior.measurableSet
  have hunion_sub : (⋃ γ ∈ Sfin, interior (cutPiece T J γ)) ⊆
      Metric.ball x₀ (3 * r_α * δ * d_max) :=
    iUnion₂_subset fun γ hγ ↦ hsub_ball γ (hS_fin.mem_toFinset.mp hγ)
  have hvol_sum_le : (∑ γ ∈ Sfin, volume (interior (cutPiece T J γ))) ≤
      volume (Metric.ball x₀ (3 * r_α * δ * d_max)) := by
    rw [← measure_biUnion_finset hdisj_fin hmeas_fin]
    exact measure_mono hunion_sub
  have hr_rad_pos : 0 < 3 * r_α * δ * d_max := by
    have hz := hvol_γ γ₀ hγ₀.1
    have hpos_m : 0 < volume (Metric.ball x₀ (3 * r_α * δ * d_max)) := by
      have h0 : interior (cutPiece T J γ₀) ⊆ Metric.ball x₀ (3 * r_α * δ * d_max) :=
        hsub_ball γ₀ hγ₀
      have hp : 0 < ENNReal.ofReal ((r_α * t_min * δ) ^ Module.finrank ℝ E * vol_min) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      exact (hp.trans_le hz).trans_le (measure_mono h0)
    by_contra! hle
    rw [Metric.ball_eq_empty.mpr hle, measure_empty] at hpos_m
    exact lt_irrefl 0 hpos_m
  have hvol_ball_eq : volume (Metric.ball x₀ (3 * r_α * δ * d_max)) =
      ENNReal.ofReal ((3 * r_α * δ * d_max) ^ Module.finrank ℝ E * vol_ball) := by
    rw [Measure.addHaar_ball_of_pos volume x₀ hr_rad_pos, ENNReal.ofReal_mul (by positivity),
      hvol_ball, ENNReal.ofReal_toReal Metric.isBounded_ball.measure_lt_top.ne]
  have hsum_lb : ENNReal.ofReal
      ((Sfin.card : ℝ) * ((r_α * t_min * δ) ^ Module.finrank ℝ E * vol_min)) ≤
      ∑ γ ∈ Sfin, volume (interior (cutPiece T J γ)) := by
    calc ENNReal.ofReal ((Sfin.card : ℝ) * ((r_α * t_min * δ) ^ Module.finrank ℝ E * vol_min))
        = (Sfin.card : ℝ≥0∞) *
            ENNReal.ofReal ((r_α * t_min * δ) ^ Module.finrank ℝ E * vol_min) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ = ∑ _ ∈ Sfin, ENNReal.ofReal ((r_α * t_min * δ) ^ Module.finrank ℝ E * vol_min) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ γ ∈ Sfin, volume (interior (cutPiece T J γ)) :=
          Finset.sum_le_sum fun γ hγ ↦ hvol_γ γ (hS_fin.mem_toFinset.mp hγ).1
  have hsum_vol : (S_near.ncard : ℝ) * ((r_α * t_min * δ) ^ Module.finrank ℝ E * vol_min) ≤
      (3 * r_α * δ * d_max) ^ Module.finrank ℝ E * vol_ball := by
    have hle_enn := hsum_lb.trans (hvol_sum_le.trans_eq hvol_ball_eq)
    have hcard : S_near.ncard = Sfin.card := Set.ncard_eq_toFinset_card S_near hS_fin
    rw [hcard]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
  have hden_pos : 0 < (r_α * t_min * δ) ^ Module.finrank ℝ E * vol_min := by positivity
  rw [← le_div_iff₀ hden_pos] at hsum_vol
  refine hsum_vol.trans_eq ?_
  have hfrac : (3 * r_α * δ * d_max) ^ Module.finrank ℝ E / (r_α * t_min * δ) ^ Module.finrank ℝ E =
      (3 * d_max / t_min) ^ Module.finrank ℝ E := by
    rw [← div_pow]
    congr 1
    field_simp [hr_α_pos.ne', hδ_pos.ne', ht_min_pos.ne']
  calc (3 * r_α * δ * d_max) ^ Module.finrank ℝ E * vol_ball /
        ((r_α * t_min * δ) ^ Module.finrank ℝ E * vol_min)
      = ((3 * r_α * δ * d_max) ^ Module.finrank ℝ E / (r_α * t_min * δ) ^ Module.finrank ℝ E) *
          vol_ball / vol_min := by ring
    _ = c := by rw [hfrac]

private lemma cutPiece_branch_le {P : V → Prop} [Fintype {i : V // P i}]
    [DecidableEq {i : V // P i}] {E : Type*} [MetricSpace E]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J)
    {u₀ : {i : V // P i} → ℝ} (hu₀ : ∀ i, 0 < u₀ i)
    {s : ℝ≥0} (hs_pos : 0 < s) {c_scale c r δ : ℝ} {m₀ L : ℕ}
    (hc_scale_pos : 0 < c_scale) (hrm₀ : c + 1 ≤ r ^ m₀)
    (hdiam_J_pos : ∀ i : V, 0 < Metric.diam (J i))
    (hL : ∀ p : List {i : V // P i},
      IsMinRatioCut (fun a b ↦ adj a.1 b.1) (fun a b ↦ t a.1 b.1) δ p → p.length ≤ L)
    (hbal : ∀ i : {i : V // P i},
      r ^ m₀ * u₀ i ≤ ∑ p ∈ minRatioCutFinset (fun a b ↦ adj a.1 b.1)
        (fun a b ↦ t a.1 b.1) δ L i,
        (ggdcPathRatio (fun a b ↦ t a.1 b.1) p) ^ (s : ℝ) * ggdcLastVal u₀ p)
    (hnext_fin : ∀ α : CutIdx P adj, (cutNext t δ α).Finite)
    (α : CutIdx P adj) :
    let ρ : CutIdx P adj → ℝ := fun σ ↦
      c_scale * (u₀ (σ.1.getLast σ.2.2.ne_nil)) ^ (s : ℝ)⁻¹ /
        Metric.diam (J (σ.1.getLast σ.2.2.ne_nil).1)
    (c + 1) * (ρ α * Metric.diam (cutPiece T J α)) ^ (s : ℝ) ≤
      ∑ β ∈ (hnext_fin α).toFinset, (ρ β * Metric.diam (cutPiece T J β)) ^ (s : ℝ) := by
  intro ρ
  let V₀ := {i : V // P i}
  let adj₀ : V₀ → V₀ → Prop := fun a b ↦ adj a.1 b.1
  let t₀ : V₀ → V₀ → ℝ := fun a b ↦ t a.1 b.1
  let i := α.1.getLast α.2.2.ne_nil
  let r_α := ggdcPathRatio t (α.1.map Subtype.val)
  have hr_α_pos : 0 < r_α :=
    ggdcPathRatio_pos (fun _ _ h ↦ hG.ratio_pos h)
      (isDirectedPath_map_subtype (P := P) (adj := adj) α.2.2)
  have hs_pos' : (0 : ℝ) < s := NNReal.coe_pos.mpr hs_pos
  have hr_α_s_pos : 0 < r_α ^ (s : ℝ) := Real.rpow_pos_of_pos hr_α_pos _
  have hc_scale_s_pos : 0 < c_scale ^ (s : ℝ) := Real.rpow_pos_of_pos hc_scale_pos _
  have hterm_val : ∀ σ : CutIdx P adj,
      (ρ σ * Metric.diam (cutPiece T J σ)) ^ (s : ℝ) =
        ggdcPathRatio t (σ.1.map Subtype.val) ^ (s : ℝ) * c_scale ^ (s : ℝ) *
          u₀ (σ.1.getLast σ.2.2.ne_nil) := fun σ ↦ by
    let j := σ.1.getLast σ.2.2.ne_nil
    have hj_d := hdiam_J_pos j.1
    have hmap_σ := isDirectedPath_map_subtype (P := P) (adj := adj) σ.2.2
    have hr_σ_pos : 0 < ggdcPathRatio t (σ.1.map Subtype.val) :=
      ggdcPathRatio_pos (fun _ _ h ↦ hG.ratio_pos h) hmap_σ
    have hmul : ρ σ * Metric.diam (cutPiece T J σ) =
        (ggdcPathRatio t (σ.1.map Subtype.val) * c_scale) * (u₀ j ^ (s : ℝ)⁻¹) := by
      rw [diam_cutPiece hG σ]
      calc (c_scale * u₀ j ^ (s : ℝ)⁻¹ / Metric.diam (J j.1)) *
              (ggdcPathRatio t (σ.1.map Subtype.val) * Metric.diam (J j.1))
          = ggdcPathRatio t (σ.1.map Subtype.val) *
              ((c_scale * u₀ j ^ (s : ℝ)⁻¹ / Metric.diam (J j.1)) * Metric.diam (J j.1)) := by ring
        _ = (ggdcPathRatio t (σ.1.map Subtype.val) * c_scale) * u₀ j ^ (s : ℝ)⁻¹ := by
            rw [div_mul_cancel₀ _ hj_d.ne']; ring
    rw [hmul, Real.mul_rpow (mul_nonneg hr_σ_pos.le hc_scale_pos.le)
      (Real.rpow_nonneg (hu₀ j).le _), Real.mul_rpow hr_σ_pos.le hc_scale_pos.le,
      ← Real.rpow_mul (hu₀ j).le, inv_mul_cancel₀ hs_pos'.ne', Real.rpow_one]
  have hLHS : (c + 1) * (ρ α * Metric.diam (cutPiece T J α)) ^ (s : ℝ) =
      r_α ^ (s : ℝ) * c_scale ^ (s : ℝ) * ((c + 1) * u₀ i) := by
    rw [hterm_val α]
    ring
  have hsum_RHS : ∑ β ∈ (hnext_fin α).toFinset, (ρ β * Metric.diam (cutPiece T J β)) ^ (s : ℝ) =
      r_α ^ (s : ℝ) * c_scale ^ (s : ℝ) *
        ∑ p ∈ minRatioCutFinset adj₀ t₀ δ L i,
          (ggdcPathRatio t₀ p) ^ (s : ℝ) * ggdcLastVal u₀ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun β _ ↦ i :: β.1.drop α.1.length) (fun β hβ ↦ ?_)
      (fun β₁ hβ₁ β₂ hβ₂ heq ↦ ?_) (fun p hp ↦ ?_) (fun β hβ ↦ ?_)
    · obtain ⟨u, hu_cut, hβ_eq⟩ := (hnext_fin α).mem_toFinset.mp hβ
      have hdrop : β.1.drop α.1.length = u := by simp [hβ_eq]
      rw [hdrop]
      exact (mem_minRatioCutFinset_iff hL i (i :: u)).mpr ⟨rfl, hu_cut⟩
    · apply Subtype.ext
      obtain ⟨_, _, hβ₁_eq⟩ := (hnext_fin α).mem_toFinset.mp hβ₁
      obtain ⟨_, _, hβ₂_eq⟩ := (hnext_fin α).mem_toFinset.mp hβ₂
      have heq_tail := congrArg List.tail heq
      simp only [List.tail_cons, hβ₁_eq, hβ₂_eq, List.drop_left'] at heq_tail
      rw [hβ₁_eq, hβ₂_eq, heq_tail]
    · obtain ⟨hp_head, hp_cut⟩ := (mem_minRatioCutFinset_iff hL i p).mp hp
      have hp_cons := cons_tail_eq_of_head? hp_cut.2.1.ne_nil hp_head
      have hp_cut' : IsMinRatioCut adj₀ t₀ δ (i :: p.tail) := hp_cons ▸ hp_cut
      have hpath_app := isDirectedPath_append_tail α.2.2 hp_cut'.2.1
      let β : CutIdx P adj := ⟨α.1 ++ p.tail, Nat.le_trans α.2.1 (by simp), hpath_app⟩
      refine ⟨β, (hnext_fin α).mem_toFinset.mpr ⟨p.tail, hp_cut', rfl⟩, ?_⟩
      simp only [β, List.drop_left']
      exact hp_cons.symm
    · obtain ⟨u, hu_cut, hβ_eq⟩ := (hnext_fin α).mem_toFinset.mp hβ
      have hdrop : β.1.drop α.1.length = u := by simp [hβ_eq]
      have hrat_β : ggdcPathRatio t (β.1.map Subtype.val) =
          r_α * ggdcPathRatio t₀ (i :: β.1.drop α.1.length) := by
        rw [hdrop]
        exact cutPiece_ratio_append t hβ_eq
      have hp_pos : 0 ≤ ggdcPathRatio t₀ (i :: β.1.drop α.1.length) :=
        (ggdcPathRatio_pos (fun _ _ h ↦ hG.ratio_pos h) (hdrop ▸ hu_cut.2.1)).le
      have hlast_v : ggdcLastVal u₀ (i :: β.1.drop α.1.length) =
          u₀ (β.1.getLast β.2.2.ne_nil) := by
        rw [ggdcLastVal_eq u₀ (List.cons_ne_nil _ _)]
        congr 1
        rw [hdrop]
        cases hu_c : u with
        | nil => have := hu_cut.1; simp [hu_c] at this
        | cons v r => simp [hβ_eq, hu_c]
      rw [hterm_val β, hrat_β, Real.mul_rpow hr_α_pos.le hp_pos, hlast_v]
      ring
  rw [hLHS, hsum_RHS]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hr_α_s_pos.le hc_scale_s_pos.le)
  exact (mul_le_mul_of_nonneg_right hrm₀ (hu₀ i).le).trans (hbal i)

end LowerBoundHelpers

/-! ### 2. Lower Hausdorff dimension bound, full theorem, and Cantor witness -/

section LowerBound

variable {V : Type*}

private lemma ggdc_diam_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hE_pos : 0 < Module.finrank ℝ E)
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ}
    {J : V → Set E} (hG : IsGeometricGraphDirected adj T t J) (i : V) :
    0 < Metric.diam (J i) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp hE_pos
  obtain ⟨x, hx⟩ := hG.interior_nonempty i
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  obtain ⟨z, hz_ne⟩ := exists_ne (0 : E)
  let w := x + ((ε / 2) / ‖z‖) • z
  have hw_ball : w ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz_ne)]
    linarith
  have hxw_pos : 0 < dist w x := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz_ne)]
    positivity
  exact hxw_pos.trans_le (Metric.dist_le_diam_of_mem (hG.isCompact i).isBounded
    (interior_subset (hball hw_ball)) (interior_subset hx))

private lemma exists_perron_subeigenvector [Fintype V] [Nonempty V]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {adj : V → V → Prop} [DecidableRel adj] {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) {s : ℝ≥0} (hs_lt : (s : ℝ) < ggdcDimension hG) :
    ∃ (r : ℝ) (_ : 1 < r) (u : V → ℝ) (_ : ∀ i, 0 ≤ u i)
      (_ : Nonempty {i : V // 0 < u i}),
      ∀ i : {i : V // 0 < u i},
        (∑ j : {i : V // 0 < u i},
          if adj i.1 j.1 then (t i.1 j.1) ^ (s : ℝ) * u j.1 else 0) = r * u i.1 := by
  classical
  let A_s := ggdcWeightMatrix adj t (s : ℝ)
  have hA_nn : ∀ i j : V, 0 ≤ A_s i j := fun i j ↦
    ggdcWeightMatrix_nonneg (fun _ _ h ↦ (hG.ratio_pos h).le) (s : ℝ) i j
  obtain ⟨r, hr_nn, hspec_eq, u, hu_nn, hu_ne, hAu⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg hA_nn
  have hr_eq : r = perronRoot A_s := by
    have h1 : ENNReal.ofReal r = ENNReal.ofReal (perronRoot A_s) := by
      rw [Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot, hspec_eq]
    exact (ENNReal.ofReal_eq_ofReal_iff hr_nn (perronRoot_nonneg A_s)).mp h1
  have hr1 : 1 < r := by
    rw [hr_eq]
    have hgt := (strictAnti_perronRoot_ggdcWeightMatrix hG) hs_lt
    dsimp only at hgt
    rwa [perronRoot_ggdcWeightMatrix_ggdcDimension hG] at hgt
  have hV₀_ne : Nonempty {i : V // 0 < u i} := by
    by_contra! hemp
    have hu0 : u = 0 := funext fun i ↦ by
      by_contra hne
      exact hemp.false ⟨i, lt_of_le_of_ne (hu_nn i) (Ne.symm hne)⟩
    exact hu_ne hu0
  refine ⟨r, hr1, u, hu_nn, hV₀_ne, fun i ↦ ?_⟩
  have hi_mul : (A_s *ᵥ u) i.1 = r * u i.1 := congrFun hAu i.1
  rw [← hi_mul, Matrix.mulVec, dotProduct]
  have hsplit : (∑ k : V, A_s i.1 k * u k) =
      ∑ k ∈ Finset.univ.filter (fun k : V ↦ 0 < u k), A_s i.1 k * u k := by
    symm
    refine Finset.sum_filter_of_ne fun k _ hne ↦ ?_
    by_contra! hle
    have huk : u k = 0 := le_antisymm hle (hu_nn k)
    simp [huk] at hne
  rw [hsplit]
  have hbij : (∑ k ∈ Finset.univ.filter (fun k : V ↦ 0 < u k), A_s i.1 k * u k) =
      ∑ j : {i : V // 0 < u i}, A_s i.1 j.1 * u j.1 :=
    (Finset.sum_bij (fun (j : {i : V // 0 < u i}) _ ↦ j.1)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hbij]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (if adj i.1 j.1 then (t i.1 j.1) ^ (s : ℝ) * u j.1 else 0) =
    ggdcWeightMatrix adj t (s : ℝ) i.1 j.1 * u j.1
  rw [ggdcWeightMatrix_apply]
  split_ifs <;> simp

private lemma ggdcAttractorUnion_lower_step [Fintype V] [Nonempty V]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hE_pos : 0 < Module.finrank ℝ E)
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) {s : ℝ≥0} (hs_pos : 0 < s)
    (hs_lt : (s : ℝ) < ggdcDimension hG) :
    (s : ℝ≥0∞) ≤ dimH (ggdcAttractorUnion hG) := by
  classical
  borelize E
  -- Step 1: Extract a Perron eigenvalue $r > 1$ and positive sub-eigenvector on $V_0$.
  obtain ⟨r, hr1, u, _, hV₀_ne, heig₀⟩ := exists_perron_subeigenvector hG hs_lt
  let P : V → Prop := fun i ↦ 0 < u i
  let V₀ : Type _ := {i : V // P i}
  have : Nonempty V₀ := hV₀_ne
  let adj₀ : V₀ → V₀ → Prop := fun i j ↦ adj i.1 j.1
  let t₀ : V₀ → V₀ → ℝ := fun i j ↦ t i.1 j.1
  let u₀ : V₀ → ℝ := fun i ↦ u i.1
  have hu₀_pos : ∀ i : V₀, 0 < u₀ i := fun i ↦ i.2
  have ht₀_pos : ∀ i j : V₀, adj₀ i j → 0 < t₀ i j := fun _ _ h ↦ hG.ratio_pos h
  -- Step 2: Uniform edge-ratio, diameter, and interior-volume bounds on $J_i$.
  let E_set : Finset {p : V × V // adj p.1 p.2} := Finset.univ
  have hE_set_ne : E_set.Nonempty := by
    obtain ⟨i₀⟩ := ‹Nonempty V›
    obtain ⟨j₀, hj₀⟩ := hG.exists_edge i₀
    exact ⟨⟨(i₀, j₀), hj₀⟩, Finset.mem_univ _⟩
  let t_min : ℝ := E_set.inf' hE_set_ne (fun e ↦ t e.1.1 e.1.2)
  have ht_min_pos : 0 < t_min := (Finset.lt_inf'_iff hE_set_ne).mpr fun e _ ↦ hG.ratio_pos e.2
  have ht_min_bnd : ∀ i j : V, adj i j → t_min ≤ t i j := fun i j hij ↦
    Finset.inf'_le (fun e : {p : V × V // adj p.1 p.2} ↦ t e.1.1 e.1.2)
      (Finset.mem_univ ⟨(i, j), hij⟩)
  let t_min1 : ℝ := min t_min 1
  have ht_min1_pos : 0 < t_min1 := lt_min ht_min_pos zero_lt_one
  have ht_min1_le1 : t_min1 ≤ 1 := min_le_right _ _
  have ht₀_min1 : ∀ i j : V₀, adj₀ i j → t_min1 ≤ t₀ i j := fun i j hij ↦
    (min_le_left _ _).trans (ht_min_bnd i.1 j.1 hij)
  let d_min : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : V ↦ Metric.diam (J i))
  let d_max : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : V ↦ Metric.diam (J i))
  have hdiam_J_pos : ∀ i : V, 0 < Metric.diam (J i) := fun i ↦ ggdc_diam_pos hE_pos hG i
  have hd_min_pos : 0 < d_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hdiam_J_pos i
  have hd_max_pos : 0 < d_max :=
    (hdiam_J_pos (Classical.arbitrary V)).trans_le
      (Finset.le_sup' (fun i : V ↦ Metric.diam (J i)) (Finset.mem_univ _))
  have hd_min_le : ∀ i : V, d_min ≤ Metric.diam (J i) := fun i ↦
    Finset.inf'_le (fun k : V ↦ Metric.diam (J k)) (Finset.mem_univ i)
  have hd_max_ge : ∀ i : V, Metric.diam (J i) ≤ d_max := fun i ↦
    Finset.le_sup' (fun k : V ↦ Metric.diam (J k)) (Finset.mem_univ i)
  let volVec : V → ℝ := fun i ↦ (volume (interior (J i))).toReal
  have hvol_pos : ∀ i : V, 0 < volVec i := fun i ↦
    ENNReal.toReal_pos (isOpen_interior.measure_pos (μ := volume) (hG.interior_nonempty i)).ne'
      ((measure_mono interior_subset).trans_lt (hG.isCompact i).measure_lt_top).ne
  let vol_min : ℝ := Finset.univ.inf' Finset.univ_nonempty volVec
  have hvol_min_pos : 0 < vol_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hvol_pos i
  have hvol_min_le : ∀ i : V, ENNReal.ofReal vol_min ≤ volume (interior (J i)) := fun i ↦ by
    have hlt_top : volume (interior (J i)) < ⊤ :=
      (measure_mono interior_subset).trans_lt (hG.isCompact i).measure_lt_top
    rw [← ENNReal.ofReal_toReal hlt_top.ne]
    exact ENNReal.ofReal_le_ofReal (Finset.inf'_le volVec (Finset.mem_univ i))
  let vol_ball : ℝ := (volume (Metric.ball (0 : E) 1)).toReal
  have hvol_ball_pos : 0 < vol_ball :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos (μ := volume) ⟨0, Metric.mem_ball_self zero_lt_one⟩).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  -- Step 3: Choose packing constant $c$, cut depth $m_0$, and stopping threshold $\delta$.
  let c : ℝ := ((3 * d_max / t_min) ^ Module.finrank ℝ E) * vol_ball / vol_min
  have htend_r : Tendsto (fun m : ℕ ↦ r ^ m) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hr1
  obtain ⟨m₀_raw, hm₀_raw⟩ := (htend_r.eventually_ge_atTop (c + 1)).exists
  let m₀ : ℕ := max m₀_raw 1
  have hrm₀ : c + 1 ≤ r ^ m₀ := hm₀_raw.trans (pow_le_pow_right₀ hr1.le (le_max_left _ _))
  let δ : ℝ := (1 / 2 : ℝ) * min (t_min1 ^ m₀) (d_min / (2 * d_max))
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_pow : δ < t_min1 ^ m₀ := by
    have hle : min (t_min1 ^ m₀) (d_min / (2 * d_max)) ≤ t_min1 ^ m₀ := min_le_left _ _
    have hpos : 0 < t_min1 ^ m₀ := pow_pos ht_min1_pos m₀
    dsimp [δ]; linarith
  have hδ_lt1 : δ < 1 := hδ_lt_pow.trans_le (pow_le_one₀ ht_min1_pos.le ht_min1_le1)
  have hδ_diam : δ * d_max < d_min / 2 := by
    have h1 : δ ≤ d_min / (4 * d_max) := calc
      δ ≤ (1 / 2 : ℝ) * (d_min / (2 * d_max)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      _ = d_min / (4 * d_max) := by ring
    calc δ * d_max
        ≤ (d_min / (4 * d_max)) * d_max := mul_le_mul_of_nonneg_right h1 hd_max_pos.le
      _ = d_min / 4 := by field_simp [hd_max_pos.ne']
      _ < d_min / 2 := by linarith
  -- Step 4: Stopping martingale balance and strictly nested self-similar tree construction.
  have hdec₀ := exists_pathRatio_decay_of_sub (f := (Subtype.val : V₀ → V))
    (adj₀ := adj₀) (fun _ _ h ↦ h) hG.exists_pathRatio_decay
  obtain ⟨L_raw, hL_raw⟩ := minRatioCut_length_bound (V₀ := V₀) hδ_pos hdec₀
  let L := max L_raw 2
  have hL : ∀ p : List V₀, IsMinRatioCut adj₀ t₀ δ p → p.length ≤ L := fun p hp ↦
    (hL_raw p hp).trans (le_max_left _ _)
  have hL2 : 2 ≤ L := le_max_right _ _
  have hm₀_len : ∀ p : List V₀, IsMinRatioCut adj₀ t₀ δ p → m₀ + 2 ≤ p.length := fun p hp ↦
    minRatioCut_length_gt ht_min1_pos ht_min1_le1 ht₀_min1 hδ_lt_pow hp
  have hbal_all : ∀ i : V₀,
      r ^ m₀ * u₀ i ≤ ∑ p ∈ minRatioCutFinset adj₀ t₀ δ L i,
        (ggdcPathRatio t₀ p) ^ (s : ℝ) * ggdcLastVal u₀ p := fun i ↦
    (minRatioCut_martingale_balance adj₀ t₀ ht₀_pos hdec₀ hr1 hu₀_pos heig₀
      hδ_pos hδ_lt1 hL hL2 hm₀_len i).1
  have hne_all : ∀ i : V₀, (minRatioCutFinset adj₀ t₀ δ L i).Nonempty := fun i ↦
    (minRatioCut_martingale_balance adj₀ t₀ ht₀_pos hdec₀ hr1 hu₀_pos heig₀
      hδ_pos hδ_lt1 hL hL2 hm₀_len i).2
  have : Nonempty (CutIdx P adj) :=
    ⟨⟨[Classical.arbitrary V₀], le_rfl, isDirectedPath_singleton adj₀ _⟩⟩
  have hnext_fin_ne : ∀ α : CutIdx P adj,
      (cutNext t δ α).Finite ∧ (cutNext t δ α).Nonempty := fun α ↦ by
    rw [cutNext_eq_finset hL α]
    refine ⟨Finset.finite_toSet _, Finset.coe_nonempty.mpr ?_⟩
    obtain ⟨p, hp⟩ := hne_all (α.1.getLast α.2.2.ne_nil)
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨p, hp⟩)⟩
  have hsn : IsStrictlyNestedSelfSimilar (cutNext (P := P) t δ) (cutPiece (P := P) T J) :=
    ⟨hnext_fin_ne, fun α ↦ cutPiece_nonempty_isCompact hG α,
      fun α β hβ ↦ cutPiece_nest hG hδ_pos hd_min_pos hδ_diam hd_min_le hd_max_ge α β hβ,
      fun α hα ↦ cutPiece_tendsto_diam hG hd_max_ge α hα⟩
  have hsub := nestedLimitSet_cutPiece_subset P hG δ
  -- Step 5: Define separation scales $\rho(\sigma)$ and apply the lower dimension theorem.
  let u_rpow_max : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : V₀ ↦ u₀ i ^ (s : ℝ)⁻¹)
  have hu_rpow_max_pos : 0 < u_rpow_max := by
    obtain ⟨i₀⟩ := hV₀_ne
    exact (Real.rpow_pos_of_pos (hu₀_pos i₀) _).trans_le
      (Finset.le_sup' (fun i : V₀ ↦ u₀ i ^ (s : ℝ)⁻¹) (Finset.mem_univ i₀))
  let c_scale : ℝ := (1 / 2 : ℝ) * min (d_min / u_rpow_max) (δ * d_max / u_rpow_max)
  have hc_scale_pos : 0 < c_scale := by positivity
  let ρ : CutIdx P adj → ℝ := fun σ ↦
    c_scale * (u₀ (σ.1.getLast σ.2.2.ne_nil)) ^ (s : ℝ)⁻¹ /
      Metric.diam (J (σ.1.getLast σ.2.2.ne_nil).1)
  have hρ_bounds : ∀ α : CutIdx P adj, 0 < ρ α ∧ ρ α < 1 := fun α ↦ by
    let j := α.1.getLast α.2.2.ne_nil
    have hj_u : 0 < u₀ j ^ (s : ℝ)⁻¹ := Real.rpow_pos_of_pos (hu₀_pos j) _
    have hj_d : 0 < Metric.diam (J j.1) := hdiam_J_pos j.1
    refine ⟨div_pos (mul_pos hc_scale_pos hj_u) hj_d, ?_⟩
    have hnum_le : c_scale * u₀ j ^ (s : ℝ)⁻¹ ≤ d_min / 2 := calc
      c_scale * u₀ j ^ (s : ℝ)⁻¹
          ≤ ((1 / 2 : ℝ) * (d_min / u_rpow_max)) * u_rpow_max :=
            mul_le_mul (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
              (Finset.le_sup' (fun i : V₀ ↦ u₀ i ^ (s : ℝ)⁻¹) (Finset.mem_univ j))
              hj_u.le (by positivity)
      _ = d_min / 2 := by field_simp [hu_rpow_max_pos.ne']
    rw [div_lt_one hj_d]
    linarith [hd_min_le j.1]
  have hρ_diam : ∀ α : CutIdx P adj,
      ρ α * Metric.diam (cutPiece T J α) ≤
        ggdcPathRatio t (α.1.map Subtype.val) * (δ * d_max / 2) := fun α ↦ by
    rw [diam_cutPiece hG α]
    let j := α.1.getLast α.2.2.ne_nil
    have hj_d : 0 < Metric.diam (J j.1) := hdiam_J_pos j.1
    have hr_α_nn : 0 ≤ ggdcPathRatio t (α.1.map Subtype.val) :=
      (ggdcPathRatio_pos (fun _ _ h ↦ hG.ratio_pos h)
        (isDirectedPath_map_subtype (P := P) (adj := adj) α.2.2)).le
    have hnum_le : c_scale * u₀ j ^ (s : ℝ)⁻¹ ≤ δ * d_max / 2 := calc
      c_scale * u₀ j ^ (s : ℝ)⁻¹
          ≤ ((1 / 2 : ℝ) * (δ * d_max / u_rpow_max)) * u_rpow_max :=
            mul_le_mul (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
              (Finset.le_sup' (fun i : V₀ ↦ u₀ i ^ (s : ℝ)⁻¹) (Finset.mem_univ j))
              (Real.rpow_pos_of_pos (hu₀_pos j) _).le (by positivity)
      _ = δ * d_max / 2 := by field_simp [hu_rpow_max_pos.ne']
    calc ρ α * (ggdcPathRatio t (α.1.map Subtype.val) * Metric.diam (J j.1))
        = ggdcPathRatio t (α.1.map Subtype.val) *
            ((c_scale * u₀ j ^ (s : ℝ)⁻¹ / Metric.diam (J j.1)) * Metric.diam (J j.1)) := by
          dsimp [ρ, j]; ring
      _ = ggdcPathRatio t (α.1.map Subtype.val) * (c_scale * u₀ j ^ (s : ℝ)⁻¹) := by
          rw [div_mul_cancel₀ _ hj_d.ne']
      _ ≤ ggdcPathRatio t (α.1.map Subtype.val) * (δ * d_max / 2) :=
          mul_le_mul_of_nonneg_left hnum_le hr_α_nn
  have hsep : ∀ α ∈ (Set.univ : Set (CutIdx P adj)), ∀ β ∈ cutNext t δ α,
      ({γ ∈ cutNext t δ α | γ ≠ β ∧ ∃ x ∈ cutPiece T J β, ∃ y ∈ cutPiece T J γ,
        dist x y ≤ ρ α * Metric.diam (cutPiece T J α)}.ncard : ℝ) ≤ c := fun α _ β hβ ↦
    cutPiece_sep_card_le hG ht_min_pos ht_min_bnd hd_max_pos hd_max_ge hvol_min_le hvol_min_pos rfl
      hvol_ball_pos hδ_pos (fun σ ↦ (hnext_fin_ne σ).1) hρ_diam α β hβ
  have hbranch : ∀ α ∈ (Set.univ : Set (CutIdx P adj)),
      (c + 1) * (ρ α * Metric.diam (cutPiece T J α)) ^ (s : ℝ) ≤
        ∑ β ∈ (hsn.1 α).1.toFinset, (ρ β * Metric.diam (cutPiece T J β)) ^ (s : ℝ) := fun α _ ↦
    cutPiece_branch_le hG hu₀_pos hs_pos hc_scale_pos hrm₀ hdiam_J_pos hL hbal_all
      (fun σ ↦ (hnext_fin_ne σ).1) α
  exact le_dimH_of_isStrictlyNestedSelfSimilar_weighted hsn hsub
    (fun _ _ ↦ ⟨0, fun _ _ ↦ Set.mem_univ _⟩) hρ_bounds hsep hbranch

/-- **Mauldin–Williams Lower Hausdorff Dimension Bound** (`Mauldin & Williams 1988, Theorem 3`):
for every finite nonempty GGDC on a finite-dimensional real inner product space $E$,
$\alpha \le \dim_{\mathrm{H}}(K)$. -/
theorem le_dimH_ggdcAttractorUnion [Fintype V] [Nonempty V]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) :
    ENNReal.ofReal (ggdcDimension hG) ≤ dimH (ggdcAttractorUnion hG) := by
  by_cases hE0 : Module.finrank ℝ E = 0
  · have hd0 : ggdcDimension hG ≤ 0 := by
      simpa [hE0] using ggdcDimension_le_finrank hG
    have hd_eq : ggdcDimension hG = 0 := le_antisymm hd0 (ggdcDimension_nonneg hG)
    rw [hd_eq, ENNReal.ofReal_zero]
    exact zero_le
  have hE_pos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hE0
  by_cases hα0 : ggdcDimension hG = 0
  · rw [hα0, ENNReal.ofReal_zero]
    exact zero_le
  have hα_pos : 0 < ggdcDimension hG :=
    lt_of_le_of_ne (ggdcDimension_nonneg hG) (Ne.symm hα0)
  rw [ENNReal.ofReal_le_iff_le_toReal]
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    by_contra! hgt
    let s₀ : ℝ := max (ggdcDimension hG / 2) (ggdcDimension hG - ε / 2)
    have hs₀_pos : 0 < s₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hs₀_lt : s₀ < ggdcDimension hG := max_lt (by linarith) (by linarith)
    have hs₀_gt : (dimH (ggdcAttractorUnion hG)).toReal < s₀ := calc
      (dimH (ggdcAttractorUnion hG)).toReal ≤ ggdcDimension hG - ε := by linarith
      _ < ggdcDimension hG - ε / 2 := by linarith
      _ ≤ s₀ := le_max_right _ _
    have hlow := ggdcAttractorUnion_lower_step hE_pos hG (Real.toNNReal_pos.mpr hs₀_pos)
      (by rwa [Real.coe_toNNReal s₀ hs₀_pos.le])
    have hlow' : ENNReal.ofReal s₀ ≤ dimH (ggdcAttractorUnion hG) := by
      simpa [ENNReal.ofReal] using hlow
    have htop : dimH (ggdcAttractorUnion hG) ≠ ⊤ :=
      ((dimH_ggdcAttractorUnion_le hG).trans_lt ENNReal.ofReal_lt_top).ne
    have hlow_real : s₀ ≤ (dimH (ggdcAttractorUnion hG)).toReal := by
      rw [← ENNReal.ofReal_toReal htop] at hlow'
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hlow'
    linarith
  · exact ((dimH_ggdcAttractorUnion_le hG).trans_lt ENNReal.ofReal_lt_top).ne

/-- **Mauldin–Williams Hausdorff Dimension Theorem** (`Mauldin & Williams 1988, Theorem 3`):
for every finite nonempty geometric graph-directed construction on a finite-dimensional real inner
product space $E$, $\dim_{\mathrm{H}}(K) = \alpha$ where $\rho(A_{G,\alpha}) = 1$. -/
theorem dimH_ggdcAttractorUnion_eq [Fintype V] [Nonempty V]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {adj : V → V → Prop} {T : V → V → E → E} {t : V → V → ℝ} {J : V → Set E}
    (hG : IsGeometricGraphDirected adj T t J) :
    dimH (ggdcAttractorUnion hG) = ENNReal.ofReal (ggdcDimension hG) :=
  le_antisymm (dimH_ggdcAttractorUnion_le hG) (le_dimH_ggdcAttractorUnion hG)

/-- Critical GGDC dimension of the two-vertex ternary Cantor construction on $\mathbb{R}$:
`ggdcDimension isGeometricGraphDirected_twoBranchInterval = Real.log 2 / Real.log 3`. -/
theorem ggdcDimension_twoBranchInterval :
    ggdcDimension isGeometricGraphDirected_twoBranchInterval = Real.log 2 / Real.log 3 := by
  symm
  refine eq_ggdcDimension_of_perronRoot_eq_one isGeometricGraphDirected_twoBranchInterval ?_
  rw [perronRoot_ggdcWeightMatrix_const (fun _ _ : Fin 2 ↦ True) (by norm_num : (0 : ℝ) < 1 / 3)
    (fun _ _ _ ↦ rfl)]
  have hA2 : perronRoot (ggdcWeightMatrix (fun _ _ : Fin 2 ↦ True) (fun _ _ ↦ (1 : ℝ)) 0) = 2 := by
    have hmat : ggdcWeightMatrix (fun _ _ : Fin 2 ↦ True) (fun _ _ ↦ (1 : ℝ)) 0 =
        Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ) := by
      ext i j
      rw [ggdcWeightMatrix_apply]
      simp
    rw [hmat]
    refine perronRoot_eq_of_isIrreducible_mulVec ?_ (by norm_num)
      (u := ![1, 1]) (fun i ↦ by fin_cases i <;> norm_num) ?_
    · rw [Matrix.isIrreducible_iff_forall_hasAccess (fun _ _ ↦ by norm_num)]
      intro i j
      exact ⟨1, le_rfl, by simp⟩
    · ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> norm_num
  rw [hA2]
  have hpow : ((1 / 3 : ℝ)) ^ (Real.log 2 / Real.log 3) = (2 : ℝ)⁻¹ := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have hlog : Real.log (1 / 3 : ℝ) = -Real.log 3 := by simp [Real.log_inv]
    rw [hlog, neg_mul, mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne',
      Real.exp_neg, Real.exp_log (by norm_num)]
  rw [hpow]
  norm_num

/-- **Positive witness**: recovering $\dim_{\mathrm{H}}(\mathcal{C}) = \log 2 / \log 3$ for the
middle-thirds `cantorSet` via `Dynamics.dimH_ggdcAttractorUnion_eq` applied to
`Dynamics.isGeometricGraphDirected_twoBranchInterval`. -/
theorem dimH_cantorSet_via_ggdc :
    dimH cantorSet = ENNReal.ofReal (Real.log 2 / Real.log 3) := by
  let hG := isGeometricGraphDirected_twoBranchInterval
  let K : Fin 2 → NonemptyCompacts ℝ := fun i ↦ match i with
    | 0 => ⟨⟨(· / 3) '' cantorSet,
        isCompact_cantorSet.image (by fun_prop)⟩, ⟨0, 0, zero_mem_cantorSet, by norm_num⟩⟩
    | 1 => ⟨⟨(fun x ↦ x / 3 + 2 / 3) '' cantorSet,
        isCompact_cantorSet.image (by fun_prop)⟩, ⟨2 / 3, 0, zero_mem_cantorSet, by norm_num⟩⟩
  have hC01 : (K 0 : Set ℝ) ∪ (K 1 : Set ℝ) = cantorSet := by
    have himg : (fun y : ℝ ↦ y / 3 + 2 / 3) '' cantorSet =
        (fun y : ℝ ↦ (2 + y) / 3) '' cantorSet := by
      congr 1; ext y; ring
    change (· / 3) '' cantorSet ∪ (fun y ↦ y / 3 + 2 / 3) '' cantorSet = cantorSet
    rw [himg, ← cantorSet_eq_union_halves]
  have hK_eq : K = ggdcAttractor hG := by
    refine eq_ggdcAttractor_of_eq_biUnion hG fun i ↦ ?_
    have hUnion : (⋃ j : {j : Fin 2 // True}, twoBranchIntervalT i j.1 '' (K j.1 : Set ℝ)) =
        twoBranchIntervalT i 0 '' (K 0 : Set ℝ) ∪ twoBranchIntervalT i 1 '' (K 1 : Set ℝ) := by
      ext x
      simp only [mem_iUnion, mem_union, Subtype.exists]
      constructor
      · rintro ⟨j, _, hx⟩
        fin_cases j <;> [exact Or.inl hx; exact Or.inr hx]
      · rintro (hx | hx)
        · exact ⟨0, trivial, hx⟩
        · exact ⟨1, trivial, hx⟩
    rw [hUnion]
    fin_cases i
    · change (· / 3) '' cantorSet = (· / 3) '' (K 0 : Set ℝ) ∪ (· / 3) '' (K 1 : Set ℝ)
      rw [← Set.image_union, hC01]
    · change (fun x ↦ x / 3 + 2 / 3) '' cantorSet =
          (fun x ↦ x / 3 + 2 / 3) '' (K 0 : Set ℝ) ∪ (fun x ↦ x / 3 + 2 / 3) '' (K 1 : Set ℝ)
      rw [← Set.image_union, hC01]
  have hunion_eq : ggdcAttractorUnion hG = cantorSet := by
    rw [← hC01]
    ext x
    simp only [mem_ggdcAttractorUnion_iff, mem_union]
    rw [← hK_eq]
    constructor
    · rintro ⟨i, hx⟩
      fin_cases i <;> [exact Or.inl hx; exact Or.inr hx]
    · rintro (hx | hx)
      · exact ⟨0, hx⟩
      · exact ⟨1, hx⟩
  rw [← hunion_eq, dimH_ggdcAttractorUnion_eq hG, ggdcDimension_twoBranchInterval]

end LowerBound

end Dynamics
