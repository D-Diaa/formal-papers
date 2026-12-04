module

public import PaperLib.Geometry.Metric.LpCompression.Defs
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TreeRealization
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Explicit $\ell^p$ Embeddings of Simplicial Trees

This module develops explicit $\ell^p$ embeddings and compression bounds for countable combinatorial
trees (`SimpleGraph.IsTree`):

- Exact isometric embedding of any countable simplicial tree into $\ell^1(\mathbb{N}, \mathbb{R})$
  via rooted geodesic-path indicators (`SimpleGraph.IsTree.exists_isometry_lp_one`,
  `SimpleGraph.IsTree.admitsLpEmbedding_one`).
- Explicit multi-scale dyadic trapezoid embedding into $\ell^q(\mathbb{N}, \mathbb{R})$ for any
  $q \ge 1$ and any $\ell^q$-summable nonnegative weight sequence `w : ℕ → ℝ`
  (`SimpleGraph.IsTree.exists_weighted_trapezoid_lp`).
- Concave $\ell^q$ compression under Hume's $(C_q)$ condition
  (`SimpleGraph.IsTree.hasConcaveLpCompression`), polynomial $\ell^q$ compression for every
  $\alpha \in (0, 1)$ (`SimpleGraph.IsTree.hasLpCompressionWith`), and $\ell^q$ compression
  exponent $1$ (`SimpleGraph.IsTree.lpCompressionExponent_eq_one`).

## Main declarations

- `SimpleGraph.IsTree.exists_isometry_lp_one`, `SimpleGraph.IsTree.admitsLpEmbedding_one`,
  `SimpleGraph.IsTree.exists_weighted_trapezoid_lp`,
  `SimpleGraph.IsTree.hasConcaveLpCompression`, `SimpleGraph.IsTree.hasLpCompressionWith`,
  `SimpleGraph.IsTree.lpCompressionExponent_eq_one`
-/

@[expose] public section

open scoped ENNReal

namespace SimpleGraph

section SimplicialTrees

variable {V : Type*} {T : SimpleGraph V}

/-- Every countable simplicial tree `(V, hT.connected.metricSpace)` admits an exact isometric
embedding into `lp (fun _ : ℕ ↦ ℝ) 1` via the indicator of non-root ancestors along the unique
geodesic from a chosen root `v₀`. -/
theorem IsTree.exists_isometry_lp_one [Countable V] (hT : T.IsTree) :
    ∃ f : V → lp (fun _ : ℕ ↦ ℝ) 1,
      @Isometry V (lp (fun _ : ℕ ↦ ℝ) 1)
        hT.connected.metricSpace.toPseudoEMetricSpace inferInstance f := by
  classical
  obtain ⟨v₀⟩ := hT.connected.nonempty
  obtain ⟨ι, hι⟩ := Countable.exists_injective_nat V
  let _ : MetricSpace V := hT.connected.metricSpace
  let anc : V → Finset V := fun v ↦ (hT.ancestorFinset v₀ v).erase v₀
  let raw : V → ℕ → ℝ := fun v n ↦ if ∃ u ∈ anc v, ι u = n then 1 else 0
  have hmem : ∀ v : V, Memℓp (raw v) 1 := fun v ↦ by
    rw [memℓp_gen_iff (by simp)]
    refine summable_of_ne_finset_zero (s := (anc v).image ι) fun n hn ↦ ?_
    have hnot : ¬ ∃ u ∈ anc v, ι u = n := by
      rintro ⟨u, hu, rfl⟩; exact hn (Finset.mem_image_of_mem ι hu)
    simp [raw, hnot]
  let f : V → lp (fun _ : ℕ ↦ ℝ) 1 := fun v ↦ ⟨raw v, hmem v⟩
  refine ⟨f, Isometry.of_dist_eq fun u w ↦ ?_⟩
  rw [_root_.dist_eq_norm, SimpleGraph.Connected.metricSpace_dist_eq]
  have hnorm : ‖f u - f w‖ = ∑' n : ℕ, ‖raw u n - raw w n‖ := by
    have h := lp.norm_rpow_eq_tsum (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal) (f u - f w)
    simp only [ENNReal.toReal_one, Real.rpow_one] at h
    exact h
  rw [hnorm]
  let S : Finset V := anc u ∪ anc w
  have htsum : ∑' n : ℕ, ‖raw u n - raw w n‖ = ∑ x ∈ S, ‖raw u (ι x) - raw w (ι x)‖ := by
    rw [tsum_eq_sum (s := S.image ι)]
    · exact Finset.sum_image (fun a _ b _ hab ↦ hι hab)
    · intro n hn
      have hnu : ¬ ∃ a ∈ anc u, ι a = n := by
        rintro ⟨a, ha, rfl⟩; exact hn (Finset.mem_image_of_mem ι (Finset.mem_union_left _ ha))
      have hnw : ¬ ∃ a ∈ anc w, ι a = n := by
        rintro ⟨a, ha, rfl⟩; exact hn (Finset.mem_image_of_mem ι (Finset.mem_union_right _ ha))
      simp [raw, hnu, hnw]
  rw [htsum]
  have hraw_ι : ∀ (v x : V), raw v (ι x) = if x ∈ anc v then 1 else 0 := fun v x ↦ by
    dsimp only [raw]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; obtain ⟨a, ha, hea⟩ := h1; exact h2 (hι hea ▸ ha)
    · exfalso; exact h1 ⟨x, h2, rfl⟩
    · rfl
  have hsum_card : ∑ x ∈ S, ‖raw u (ι x) - raw w (ι x)‖ =
      (((anc u \ anc w).card + (anc w \ anc u).card : ℕ) : ℝ) := by
    have hterm : ∀ x ∈ S, ‖raw u (ι x) - raw w (ι x)‖ =
        if x ∈ anc u \ anc w ∨ x ∈ anc w \ anc u then (1 : ℝ) else 0 := fun x _ ↦ by
      rw [hraw_ι, hraw_ι]
      by_cases hu : x ∈ anc u <;> by_cases hw : x ∈ anc w <;> simp [hu, hw]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : S.filter (fun x ↦ x ∈ anc u \ anc w ∨ x ∈ anc w \ anc u) =
        (anc u \ anc w) ∪ (anc w \ anc u) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, S]; tauto
    rw [hfilt, Finset.card_union_of_disjoint]
    exact Finset.disjoint_left.mpr fun x h1 h2 ↦
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  rw [hsum_card]
  have hcard_anc : ∀ v : V, (anc v).card = T.dist v₀ v := fun v ↦ by
    have hv₀ : v₀ ∈ hT.ancestorFinset v₀ v :=
      hT.mem_ancestorFinset_iff.mpr (hT.isAncestor_root v₀ v)
    have h1 := Finset.card_erase_of_mem hv₀
    have h2 := hT.card_ancestorFinset v₀ v
    rw [vertexLength_def] at h2; dsimp only [anc]; omega
  let I : Finset V := hT.ancestorFinset v₀ u ∩ hT.ancestorFinset v₀ w
  have hI_ne : I.Nonempty := ⟨v₀, Finset.mem_inter.mpr
    ⟨hT.mem_ancestorFinset_iff.mpr (hT.isAncestor_root v₀ u),
     hT.mem_ancestorFinset_iff.mpr (hT.isAncestor_root v₀ w)⟩⟩
  obtain ⟨z, hzI, hz_max⟩ := I.exists_max_image (fun x ↦ T.dist v₀ x) hI_ne
  have hzu : hT.IsAncestor v₀ z u := hT.mem_ancestorFinset_iff.mp (Finset.mem_inter.mp hzI).1
  have hzw : hT.IsAncestor v₀ z w := hT.mem_ancestorFinset_iff.mp (Finset.mem_inter.mp hzI).2
  have hI_eq : I = hT.ancestorFinset v₀ z := by
    ext x
    simp only [I, Finset.mem_inter, hT.mem_ancestorFinset_iff]
    refine ⟨fun ⟨hxu, hxw⟩ ↦ ?_,
      fun hxz ↦ ⟨hT.isAncestor_trans hxz hzu, hT.isAncestor_trans hxz hzw⟩⟩
    have hx_le : T.dist v₀ x ≤ T.dist v₀ z := hz_max x (Finset.mem_inter.mpr
      ⟨hT.mem_ancestorFinset_iff.mpr hxu, hT.mem_ancestorFinset_iff.mpr hxw⟩)
    have hx_mem : x ∈ ((hT.uniquePath v₀ z).append (hT.uniquePath z u)).support := by
      rw [hT.uniquePath_append_of_mem_support hzu]; exact hxu
    rcases (Walk.mem_support_append_iff _ _).mp hx_mem with hxz | hzx
    · exact hxz
    · have hd1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hzx
      have hd2 := hT.isAncestor_iff_dist_add_dist_eq.mp hzu
      have hd3 := hT.isAncestor_iff_dist_add_dist_eq.mp hxu
      have hzx_eq : z = x := hT.connected.dist_eq_zero_iff.mp (by omega)
      subst hzx_eq; exact hT.isAncestor_refl v₀ z
  have hdist_uw : T.dist u w = T.dist z u + T.dist z w := by
    let p₁ := hT.uniquePath z u
    let p₂ := hT.uniquePath z w
    have hdisj : p₁.reverse.support.Disjoint p₂.support.tail := by
      intro x hx1 hx2
      rw [Walk.support_reverse, List.mem_reverse] at hx1
      have hx2_mem : x ∈ p₂.support := List.mem_of_mem_tail hx2
      have hxz_ne : x ≠ z := by
        intro hxe
        have hnd : p₂.support.Nodup := (hT.uniquePath_isPath z w).support_nodup
        cases hq : p₂ with
        | nil => simp [hq] at hx2
        | cons _ _ =>
          have hnd' : _ := hq ▸ hnd
          rw [Walk.support_cons, List.nodup_cons] at hnd'
          rw [hq, Walk.support_cons, List.tail_cons] at hx2
          exact hnd'.1 (hxe ▸ hx2)
      have hxu : hT.IsAncestor v₀ x u := by
        rw [hT.isAncestor_def, ← hT.uniquePath_append_of_mem_support hzu]
        exact (Walk.mem_support_append_iff _ _).mpr (Or.inr hx1)
      have hxw : hT.IsAncestor v₀ x w := by
        rw [hT.isAncestor_def, ← hT.uniquePath_append_of_mem_support hzw]
        exact (Walk.mem_support_append_iff _ _).mpr (Or.inr hx2_mem)
      have hxz : hT.IsAncestor v₀ x z := by
        have hxI : x ∈ I := Finset.mem_inter.mpr
          ⟨hT.mem_ancestorFinset_iff.mpr hxu, hT.mem_ancestorFinset_iff.mpr hxw⟩
        rwa [hI_eq, hT.mem_ancestorFinset_iff] at hxI
      have hd1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hx1
      have hd2 := hT.isAncestor_iff_dist_add_dist_eq.mp hzu
      have hd3 := hT.isAncestor_iff_dist_add_dist_eq.mp hxu
      have hd4 := hT.isAncestor_iff_dist_add_dist_eq.mp hxz
      have hpos : 0 < T.dist x z := hT.connected.pos_dist_of_ne hxz_ne
      omega
    have htail_path : p₂.tail.IsPath := by
      have hnd : p₂.support.Nodup := (hT.uniquePath_isPath z w).support_nodup
      cases hq : p₂ with
      | nil => exact Walk.IsPath.nil
      | cons _ _ =>
        rw [Walk.isPath_def, Walk.support_tail_of_not_nil _ Walk.not_nil_cons]
        have hnd' := hq ▸ hnd
        exact hnd'.tail
    have happ_path : (p₁.reverse.append p₂).IsPath :=
      (Walk.isPath_append p₁.reverse p₂).mpr
        ⟨(hT.uniquePath_isPath z u).reverse, htail_path, hdisj⟩
    have heq : p₁.reverse.append p₂ = hT.uniquePath u w := hT.uniquePath_eq_of_isPath happ_path
    rw [← hT.uniquePath_length_eq_dist u w, ← heq, Walk.length_append, Walk.length_reverse,
      hT.uniquePath_length_eq_dist z u, hT.uniquePath_length_eq_dist z w]
  have hinter_anc : anc u ∩ anc w = anc z := by
    ext x
    simp only [anc, Finset.mem_inter, Finset.mem_erase]
    have hmem := Finset.ext_iff.mp hI_eq x
    simp only [I, Finset.mem_inter] at hmem
    tauto
  have hcard1 : (anc u \ anc w).card = T.dist v₀ u - T.dist v₀ z := by
    rw [Finset.card_sdiff, Finset.inter_comm (anc w) (anc u), hinter_anc, hcard_anc, hcard_anc]
  have hcard2 : (anc w \ anc u).card = T.dist v₀ w - T.dist v₀ z := by
    rw [Finset.card_sdiff, hinter_anc, hcard_anc, hcard_anc]
  have hdu := hT.isAncestor_iff_dist_add_dist_eq.mp hzu
  have hdw := hT.isAncestor_iff_dist_add_dist_eq.mp hzw
  have hnat_eq : (anc u \ anc w).card + (anc w \ anc u).card = T.dist u w := by omega
  exact_mod_cast hnat_eq

/-- Every countable simplicial tree admits an $\ell^1$ quasi-isometric (in fact isometric)
embedding. -/
theorem IsTree.admitsLpEmbedding_one [Countable V] (hT : T.IsTree) :
    @Metric.AdmitsLpEmbedding 1 _ V hT.connected.metricSpace.toPseudoMetricSpace := by
  let _ : PseudoMetricSpace V := hT.connected.metricSpace.toPseudoMetricSpace
  obtain ⟨f, hf⟩ := hT.exists_isometry_lp_one
  exact ⟨1, 0, f, hf.isQuasiIsometricEmbedding⟩

/-! #### Multi-Scale Dyadic Trapezoid Embedding -/

/-- Auxiliary trapezoid height at scale `s = 2^k` and vertical offset `d = depth x - depth a`. -/
private def trapHeight (s d : ℕ) : ℕ :=
  if d ≤ s then d else if d ≤ 2 * s then s else if d ≤ 3 * s then 3 * s - d else 0

private lemma trapHeight_le_self (s d : ℕ) : trapHeight s d ≤ d := by
  unfold trapHeight; split_ifs <;> omega

private lemma trapHeight_step_le_one (s d : ℕ) :
    |(trapHeight s (d + 1) : ℝ) - (trapHeight s d : ℝ)| ≤ 1 := by
  have h1 : trapHeight s (d + 1) ≤ trapHeight s d + 1 := by unfold trapHeight; split_ifs <;> omega
  have h2 : trapHeight s d ≤ trapHeight s (d + 1) + 1 := by unfold trapHeight; split_ifs <;> omega
  have h1R : (trapHeight s (d + 1) : ℝ) ≤ (trapHeight s d : ℝ) + 1 := by exact_mod_cast h1
  have h2R : (trapHeight s d : ℝ) ≤ (trapHeight s (d + 1) : ℝ) + 1 := by exact_mod_cast h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma trapHeight_flat {s d : ℕ} (hlo : s ≤ d) (hhi : d ≤ 2 * s) :
    trapHeight s d = s := by
  unfold trapHeight; split_ifs <;> omega

/-- Existence of a unique ancestor of `v` at any given depth `d ≤ T.dist v₀ v`. -/
private lemma exists_ancestor_at_depth (hT : T.IsTree) (v₀ v : V) {d : ℕ} (hd : d ≤ T.dist v₀ v) :
    ∃ a : V, hT.IsAncestor v₀ a v ∧ T.dist v₀ a = d := by
  let p := hT.uniquePath v₀ v
  have hlen : p.length = T.dist v₀ v := hT.uniquePath_length_eq_dist v₀ v
  refine ⟨p.getVert d, p.getVert_mem_support d, ?_⟩
  have hgeo : p.IsGeodesic := by rw [Walk.isGeodesic_iff, hlen]
  have hdist := hgeo.dist_getVert (Nat.zero_le d) (by omega)
  simpa only [Walk.getVert_zero, Nat.sub_zero] using hdist

private lemma eq_of_isAncestor_of_dist_eq (hT : T.IsTree) {v₀ a b v : V}
    (ha : hT.IsAncestor v₀ a v) (hb : hT.IsAncestor v₀ b v)
    (hdist : T.dist v₀ a = T.dist v₀ b) : a = b := by
  let p := hT.uniquePath v₀ v
  have hgeo : p.IsGeodesic := by rw [Walk.isGeodesic_iff, hT.uniquePath_length_eq_dist]
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp ha
  obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hb
  have hdi : T.dist v₀ (p.getVert i) = i := by
    simpa only [Walk.getVert_zero, Nat.sub_zero] using hgeo.dist_getVert (Nat.zero_le i) hi
  have hdj : T.dist v₀ (p.getVert j) = j := by
    simpa only [Walk.getVert_zero, Nat.sub_zero] using hgeo.dist_getVert (Nat.zero_le j) hj
  rw [hdi, hdj] at hdist; subst hdist; rfl

/-- Cardinality bound `≤ 3` on any subset `F ⊆ ancestorFinset v₀ u` of ancestors of `u` whose
depths are multiples of `s > 0` within vertical distance `< 3 * s` of `u`. -/
private lemma card_filter_ancestors_le_three (hT : T.IsTree) [DecidableEq V] (v₀ u : V)
    {s : ℕ} (_hs : 0 < s) {F : Finset V} (hF_sub : F ⊆ hT.ancestorFinset v₀ u)
    (hF_mod : ∀ a ∈ F, T.dist v₀ a % s = 0)
    (hF_lt : ∀ a ∈ F, T.dist v₀ u - T.dist v₀ a < 3 * s) : F.card ≤ 3 := by
  have hF_inj : Set.InjOn (fun a ↦ (T.dist v₀ u - T.dist v₀ a) / s) (F : Set V) := by
    intro a ha b hb hab
    dsimp only at hab
    have hau : hT.IsAncestor v₀ a u := hT.mem_ancestorFinset_iff.mp (hF_sub ha)
    have hbu : hT.IsAncestor v₀ b u := hT.mem_ancestorFinset_iff.mp (hF_sub hb)
    have hda_le : T.dist v₀ a ≤ T.dist v₀ u := by
      have := hT.isAncestor_iff_dist_add_dist_eq.mp hau; omega
    have hdb_le : T.dist v₀ b ≤ T.dist v₀ u := by
      have := hT.isAncestor_iff_dist_add_dist_eq.mp hbu; omega
    obtain ⟨qa, hqa⟩ := Nat.dvd_of_mod_eq_zero (hF_mod a ha)
    obtain ⟨qb, hqb⟩ := Nat.dvd_of_mod_eq_zero (hF_mod b hb)
    have h1 : T.dist v₀ u = (T.dist v₀ u - T.dist v₀ a) + s * qa := by omega
    have h2 : T.dist v₀ u = (T.dist v₀ u - T.dist v₀ b) + s * qb := by omega
    have hm1 : T.dist v₀ u % s = (T.dist v₀ u - T.dist v₀ a) % s := by
      conv_lhs => rw [h1]
      exact Nat.add_mul_mod_self_left _ s qa
    have hm2 : T.dist v₀ u % s = (T.dist v₀ u - T.dist v₀ b) % s := by
      conv_lhs => rw [h2]
      exact Nat.add_mul_mod_self_left _ s qb
    have hmod_eq : (T.dist v₀ u - T.dist v₀ a) % s = (T.dist v₀ u - T.dist v₀ b) % s :=
      hm1.symm.trans hm2
    have hdiff_eq : T.dist v₀ u - T.dist v₀ a = T.dist v₀ u - T.dist v₀ b := by
      have hd1 := (Nat.div_add_mod (T.dist v₀ u - T.dist v₀ a) s).symm
      have hd2 := (Nat.div_add_mod (T.dist v₀ u - T.dist v₀ b) s).symm
      rw [hd1, hd2, hab, hmod_eq]
    exact eq_of_isAncestor_of_dist_eq hT hau hbu (by omega)
  have hF_img : F.image (fun a ↦ (T.dist v₀ u - T.dist v₀ a) / s) ⊆ Finset.range 3 := by
    intro r hr
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
    rw [Finset.mem_range]
    exact Nat.div_lt_of_lt_mul (by linarith [hF_lt a ha])
  calc F.card = (F.image (fun a ↦ (T.dist v₀ u - T.dist v₀ a) / s)).card :=
        (Finset.card_image_of_injOn hF_inj).symm
    _ ≤ (Finset.range 3).card := Finset.card_le_card hF_img
    _ = 3 := Finset.card_range 3

/-- Explicit multi-scale dyadic trapezoid embedding of any countable simplicial tree into
`lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal q)` ($q \ge 1$) for an arbitrary $\ell^q$-summable weight
sequence `w : ℕ → ℝ` and point-indicator weight `c₀ ≥ 0`. -/
theorem IsTree.exists_weighted_trapezoid_lp [Countable V] (hT : T.IsTree) (v₀ : V)
    {q : ℝ} (hq : 1 ≤ q) {w : ℕ → ℝ} (hw : ∀ k : ℕ, 0 ≤ w k)
    (hw_sum : Summable (fun k : ℕ ↦ (w k) ^ q)) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    let _ : Fact (1 ≤ ENNReal.ofReal q) :=
      ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq⟩
    ∃ φ : V → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal q),
      (∀ x y : V, _root_.Dist.dist (φ x) (φ y) ≤
        (2 * c₀ ^ q + 3 * ∑' k : ℕ, (w k) ^ q) ^ (1 / q) * (T.dist x y : ℝ)) ∧
      (∀ x y : V, x ≠ y → c₀ ≤ _root_.Dist.dist (φ x) (φ y)) ∧
      (∀ (x y : V) (k : ℕ), 8 * 2 ^ k ≤ T.dist x y →
        w k * (2 ^ k : ℝ) ≤ _root_.Dist.dist (φ x) (φ y)) := by
  classical
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hp_toReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq_pos.le
  have hp_pos : 0 < (ENNReal.ofReal q).toReal := hp_toReal.symm ▸ hq_pos
  let _ : Fact (1 ≤ ENNReal.ofReal q) :=
    ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq⟩
  obtain ⟨ι, hι⟩ := Countable.exists_injective_nat (V ⊕ (ℕ × V))
  let trap : ℕ → V → V → ℝ := fun k a x ↦
    if hT.IsAncestor v₀ a x ∧ T.dist v₀ a % 2 ^ k = 0 then
      w k * (trapHeight (2 ^ k) (T.dist v₀ x - T.dist v₀ a) : ℝ)
    else 0
  let coord : V → V ⊕ (ℕ × V) → ℝ := fun x idx ↦
    match idx with
    | .inl v => if x = v then c₀ else 0
    | .inr (k, a) => trap k a x
  have htrap_nn : ∀ k a x, 0 ≤ trap k a x := fun k a x ↦ by
    dsimp only [trap]; split_ifs
    · exact mul_nonneg (hw k) (Nat.cast_nonneg _)
    · exact le_rfl
  have htrap_eq_zero_of_not_anc : ∀ k a x, ¬ hT.IsAncestor v₀ a x → trap k a x = 0 :=
    fun k a x h ↦ by simp [trap, h]
  have htrap_self : ∀ k x, trap k x x = 0 := fun k x ↦ by simp [trap, trapHeight]
  have htrap_supp_card : ∀ (k : ℕ) (x : V),
      ((hT.ancestorFinset v₀ x).filter fun a ↦ trap k a x ≠ 0).card ≤ 3 := fun k x ↦ by
    refine card_filter_ancestors_le_three hT v₀ x (pow_pos (by decide : 0 < 2) k)
      (Finset.filter_subset _ _) (fun a ha ↦ ?_) (fun a ha ↦ ?_)
    · simp only [Finset.mem_filter, hT.mem_ancestorFinset_iff] at ha
      by_contra hne; exact ha.2 (by simp [trap, ha.1, hne])
    · simp only [Finset.mem_filter, hT.mem_ancestorFinset_iff] at ha
      by_contra hge
      have hzero : trapHeight (2 ^ k) (T.dist v₀ x - T.dist v₀ a) = 0 := by
        unfold trapHeight; split_ifs <;> omega
      exact ha.2 (by simp [trap, hzero])
  have hcoord_sum : ∀ x : V, Summable (fun idx : V ⊕ (ℕ × V) ↦ ‖coord x idx‖ ^ q) := fun x ↦ by
    refine Summable.sum _ ?_ ?_
    · refine summable_of_ne_finset_zero (s := {x}) fun v hv ↦ ?_
      change ‖coord x (.inl v)‖ ^ q = 0
      simp [coord, Ne.symm (Finset.notMem_singleton.mp hv), Real.zero_rpow hq_pos.ne']
    · change Summable (fun p : ℕ × V ↦ ‖trap p.1 p.2 x‖ ^ q)
      rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
      have hinner : ∀ k : ℕ, Summable (fun a : V ↦ ‖trap k a x‖ ^ q) := fun k ↦
        summable_of_ne_finset_zero (s := hT.ancestorFinset v₀ x) fun a ha ↦ by
          have hnot : ¬ hT.IsAncestor v₀ a x := by rwa [hT.mem_ancestorFinset_iff] at ha
          simp [htrap_eq_zero_of_not_anc k a x hnot, Real.zero_rpow hq_pos.ne']
      refine ⟨hinner, ?_⟩
      have hbound : ∀ k : ℕ, ∑' a : V, ‖trap k a x‖ ^ q ≤
          (3 * (T.dist v₀ x : ℝ) ^ q) * (w k) ^ q := fun k ↦ by
        let F : Finset V := (hT.ancestorFinset v₀ x).filter fun a ↦ trap k a x ≠ 0
        rw [tsum_eq_sum (s := F)]
        · have hterm : ∀ a ∈ F, ‖trap k a x‖ ^ q ≤ (T.dist v₀ x : ℝ) ^ q * (w k) ^ q := by
            intro a _
            have hwk_nn := hw k
            rw [Real.norm_eq_abs, abs_of_nonneg (htrap_nn k a x)]
            have hle : trap k a x ≤ (T.dist v₀ x : ℝ) * w k := by
              dsimp only [trap]; split_ifs
              · have h1 : (trapHeight (2 ^ k) (T.dist v₀ x - T.dist v₀ a) : ℝ) ≤
                    (T.dist v₀ x : ℝ) := by
                  exact_mod_cast (trapHeight_le_self _ _).trans (Nat.sub_le _ _)
                rw [mul_comm]; exact mul_le_mul_of_nonneg_right h1 hwk_nn
              · positivity
            rw [← Real.mul_rpow (Nat.cast_nonneg _) hwk_nn]
            exact Real.rpow_le_rpow (htrap_nn k a x) hle hq_pos.le
          have hwk_nn := hw k
          calc ∑ a ∈ F, ‖trap k a x‖ ^ q
              ≤ ∑ _a ∈ F, (T.dist v₀ x : ℝ) ^ q * (w k) ^ q := Finset.sum_le_sum hterm
            _ = (F.card : ℝ) * ((T.dist v₀ x : ℝ) ^ q * (w k) ^ q) := by simp
            _ ≤ (3 : ℝ) * ((T.dist v₀ x : ℝ) ^ q * (w k) ^ q) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast htrap_supp_card k x) (by positivity)
            _ = (3 * (T.dist v₀ x : ℝ) ^ q) * (w k) ^ q := by ring
        · intro a ha
          simp only [F, Finset.mem_filter, hT.mem_ancestorFinset_iff, not_and, not_not] at ha
          by_cases hanc : hT.IsAncestor v₀ a x
          · simp [ha hanc, Real.zero_rpow hq_pos.ne']
          · simp [htrap_eq_zero_of_not_anc k a x hanc, Real.zero_rpow hq_pos.ne']
      exact (hw_sum.mul_left (3 * (T.dist v₀ x : ℝ) ^ q)).of_nonneg_of_le
        (fun k ↦ tsum_nonneg fun _ ↦ by positivity) hbound
  let raw : V → ℕ → ℝ := fun x n ↦
    if h : ∃ idx, ι idx = n then coord x (Classical.choose h) else 0
  have hraw_ι : ∀ x idx, raw x (ι idx) = coord x idx := fun x idx ↦ by
    have hex : ∃ i, ι i = ι idx := ⟨idx, rfl⟩
    simp only [raw, hex, ↓reduceDIte]
    exact congrArg (coord x) (hι (Classical.choose_spec hex))
  have hraw_zero : ∀ x n, n ∉ Set.range ι → raw x n = 0 := fun x n hn ↦ by
    have hnot : ¬ ∃ idx, ι idx = n := fun h ↦ hn h
    simp only [raw, hnot, ↓reduceDIte]
  have hraw_mem : ∀ x : V, Memℓp (raw x) (ENNReal.ofReal q) := fun x ↦ by
    rw [memℓp_gen_iff hp_pos, hp_toReal]
    refine (hι.summable_iff (f := fun n : ℕ ↦ ‖raw x n‖ ^ q) fun n hn ↦ ?_).mp ?_
    · rw [hraw_zero x n hn, norm_zero, Real.zero_rpow hq_pos.ne']
    · simpa only [Function.comp_def, hraw_ι] using hcoord_sum x
  let φ : V → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal q) := fun x ↦ ⟨raw x, hraw_mem x⟩
  have hnorm_diff : ∀ x y : V,
      _root_.Dist.dist (φ x) (φ y) ^ q =
        ∑' idx : V ⊕ (ℕ × V), ‖coord x idx - coord y idx‖ ^ q := fun x y ↦ by
    rw [_root_.dist_eq_norm]
    have h := lp.norm_rpow_eq_tsum hp_pos (φ x - φ y)
    rw [hp_toReal] at h; rw [h]
    have hext : (fun n : ℕ ↦ ‖(φ x - φ y) n‖ ^ q) =
        Function.extend ι (fun idx ↦ ‖coord x idx - coord y idx‖ ^ q) 0 := by
      ext n
      change ‖raw x n - raw y n‖ ^ q =
        Function.extend ι (fun idx ↦ ‖coord x idx - coord y idx‖ ^ q) 0 n
      by_cases hex : ∃ idx, ι idx = n
      · obtain ⟨idx, rfl⟩ := hex
        rw [hraw_ι, hraw_ι, hι.extend_apply]
      · rw [hraw_zero x n hex, hraw_zero y n hex, sub_self, norm_zero,
          Real.zero_rpow hq_pos.ne', Function.extend_apply' _ _ _ hex, Pi.zero_apply]
    rw [hext, tsum_extend_zero hι]
  let L : ℝ := (2 * c₀ ^ q + 3 * ∑' k : ℕ, (w k) ^ q) ^ (1 / q)
  have htsum_w_nn : 0 ≤ ∑' k : ℕ, (w k) ^ q :=
    tsum_nonneg fun k ↦ Real.rpow_nonneg (hw k) q
  have hbase_L_nn : 0 ≤ 2 * c₀ ^ q + 3 * ∑' k : ℕ, (w k) ^ q := by positivity
  have hL_nn : 0 ≤ L := Real.rpow_nonneg hbase_L_nn (1 / q)
  have hL_rpow : L ^ q = 2 * c₀ ^ q + 3 * ∑' k : ℕ, (w k) ^ q := by
    dsimp only [L]
    rw [← Real.rpow_mul hbase_L_nn]
    field_simp; simp
  have hedge : ∀ u x : V, hT.IsChild v₀ u x → _root_.Dist.dist (φ u) (φ x) ≤ L :=
    fun u x hchild ↦ by
      have hux_ne : u ≠ x := hchild.ne
      have hdux : T.dist v₀ x = T.dist v₀ u + 1 := (hT.isChild_iff_adj_and_dist_eq.mp hchild).2
      have hanc_x : ∀ a : V, hT.IsAncestor v₀ a x ↔ a = x ∨ hT.IsAncestor v₀ a u := fun a ↦ by
        rw [hT.isAncestor_iff_eq_or_isAncestor_treeParent hchild.ne_root,
          hT.isAncestor_treeParent_of_isChild hchild]
      rw [← Real.rpow_le_rpow_iff _root_.dist_nonneg hL_nn hq_pos, hL_rpow, hnorm_diff]
      have hsum_diff : Summable (fun idx : V ⊕ (ℕ × V) ↦ ‖coord u idx - coord x idx‖ ^ q) := by
        have h1 := (lp.memℓp (φ u - φ x)).summable hp_pos
        rw [hp_toReal] at h1
        refine (h1.comp_injective hι).congr fun idx ↦ ?_
        change ‖raw u (ι idx) - raw x (ι idx)‖ ^ q = ‖coord u idx - coord x idx‖ ^ q
        rw [hraw_ι, hraw_ι]
      have hsum_inl : Summable ((fun idx : V ⊕ (ℕ × V) ↦ ‖coord u idx - coord x idx‖ ^ q) ∘ .inl) :=
        hsum_diff.comp_injective Sum.inl_injective
      have hsum_inr : Summable ((fun idx : V ⊕ (ℕ × V) ↦ ‖coord u idx - coord x idx‖ ^ q) ∘ .inr) :=
        hsum_diff.comp_injective Sum.inr_injective
      rw [hsum_inl.tsum_sum hsum_inr]
      have hleft : ∑' v : V, ‖coord u (.inl v) - coord x (.inl v)‖ ^ q = 2 * c₀ ^ q := by
        rw [tsum_eq_sum (s := ({u, x} : Finset V))]
        · rw [Finset.sum_pair hux_ne]
          simp [coord, hux_ne, hux_ne.symm, abs_of_nonneg hc₀, two_mul]
        · intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
          simp [coord, Ne.symm hv.1, Ne.symm hv.2, Real.zero_rpow hq_pos.ne']
      have hright : ∑' p : ℕ × V, ‖coord u (.inr p) - coord x (.inr p)‖ ^ q ≤
          3 * ∑' k : ℕ, (w k) ^ q := by
        have hprod_sum : Summable (fun p : ℕ × V ↦ ‖trap p.1 p.2 u - trap p.1 p.2 x‖ ^ q) :=
          hsum_inr
        change ∑' p : ℕ × V, ‖trap p.1 p.2 u - trap p.1 p.2 x‖ ^ q ≤ 3 * ∑' k : ℕ, (w k) ^ q
        rw [hprod_sum.tsum_prod, ← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun k ↦ ?_)
          ((summable_prod_of_nonneg (fun _ ↦ by positivity)).mp hprod_sum).2 (hw_sum.mul_left 3)
        let F : Finset V := (hT.ancestorFinset v₀ u).filter fun a ↦ trap k a u ≠ trap k a x
        have hF_card : F.card ≤ 3 := by
          refine card_filter_ancestors_le_three hT v₀ u (pow_pos (by decide : 0 < 2) k)
            (Finset.filter_subset _ _) (fun a ha ↦ ?_) (fun a ha ↦ ?_)
          · simp only [F, Finset.mem_filter, hT.mem_ancestorFinset_iff] at ha
            by_contra hne
            have hax := hT.isAncestor_trans ha.1 hchild.isAncestor
            exact ha.2 (by simp [trap, ha.1, hax, hne])
          · simp only [F, Finset.mem_filter, hT.mem_ancestorFinset_iff] at ha
            by_contra hge
            have hda_le : T.dist v₀ a ≤ T.dist v₀ u := by
              have := hT.isAncestor_iff_dist_add_dist_eq.mp ha.1; omega
            have hax := hT.isAncestor_trans ha.1 hchild.isAncestor
            have hzu : trapHeight (2 ^ k) (T.dist v₀ u - T.dist v₀ a) = 0 := by
              unfold trapHeight; split_ifs <;> omega
            have hzx : trapHeight (2 ^ k) (T.dist v₀ x - T.dist v₀ a) = 0 := by
              unfold trapHeight; split_ifs <;> omega
            exact ha.2 (by simp [trap, ha.1, hax, hzu, hzx])
        rw [tsum_eq_sum (s := F)]
        · have hterm : ∀ a ∈ F, ‖trap k a u - trap k a x‖ ^ q ≤ (w k) ^ q := fun a ha ↦ by
            simp only [F, Finset.mem_filter, hT.mem_ancestorFinset_iff] at ha
            have hax := hT.isAncestor_trans ha.1 hchild.isAncestor
            have hda_le : T.dist v₀ a ≤ T.dist v₀ u := by
              have := hT.isAncestor_iff_dist_add_dist_eq.mp ha.1; omega
            have hle : ‖trap k a u - trap k a x‖ ≤ w k := by
              dsimp only [trap]
              by_cases hmod : T.dist v₀ a % 2 ^ k = 0
              · simp only [ha.1, hax, hmod, and_self, ↓reduceIte, Real.norm_eq_abs, ← mul_sub,
                  abs_mul, abs_of_nonneg (hw k), hdux,
                  show T.dist v₀ u + 1 - T.dist v₀ a = (T.dist v₀ u - T.dist v₀ a) + 1 by omega]
                rw [abs_sub_comm]
                simpa only [mul_one] using
                  mul_le_mul_of_nonneg_left (trapHeight_step_le_one (2 ^ k) _) (hw k)
              · simp [hmod, hw k]
            exact Real.rpow_le_rpow (norm_nonneg _) hle hq_pos.le
          have hwk_nn := hw k
          calc ∑ a ∈ F, ‖trap k a u - trap k a x‖ ^ q
              ≤ ∑ _a ∈ F, (w k) ^ q := Finset.sum_le_sum hterm
            _ = (F.card : ℝ) * (w k) ^ q := by simp
            _ ≤ 3 * (w k) ^ q :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hF_card) (by positivity)
        · intro a ha
          simp only [F, Finset.mem_filter, hT.mem_ancestorFinset_iff, not_and, not_not] at ha
          by_cases hau : hT.IsAncestor v₀ a u
          · simp [ha hau, Real.zero_rpow hq_pos.ne']
          · by_cases hax_eq : a = x
            · subst hax_eq
              rw [htrap_eq_zero_of_not_anc k a u hau, htrap_self, sub_self, norm_zero,
                Real.zero_rpow hq_pos.ne']
            · have hnotx : ¬ hT.IsAncestor v₀ a x := by
                rw [hanc_x]; exact not_or.mpr ⟨hax_eq, hau⟩
              rw [htrap_eq_zero_of_not_anc k a u hau, htrap_eq_zero_of_not_anc k a x hnotx,
                sub_self, norm_zero, Real.zero_rpow hq_pos.ne']
      linarith
  have hadj_le : ∀ u x : V, T.Adj u x → _root_.Dist.dist (φ u) (φ x) ≤ L := fun u x hadj ↦ by
    rcases (hT.adj_iff_isChild_or_isChild (o := v₀)).mp hadj with hc | hc
    · exact hedge u x hc
    · rw [_root_.dist_comm]; exact hedge x u hc
  have hwalk_le : ∀ (x y : V) (p : T.Walk x y),
      _root_.Dist.dist (φ x) (φ y) ≤ L * (p.length : ℝ) := by
    intro x y p
    induction p with
    | nil => simp
    | @cons a b c hab tail ih =>
      rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]
      linarith [_root_.dist_triangle (φ a) (φ b) (φ c), hadj_le a b hab]
  refine ⟨φ, fun x y ↦ ?_, fun x y hxy ↦ ?_, fun x y k hdist ↦ ?_⟩
  · have h := hwalk_le x y (hT.uniquePath x y)
    rwa [hT.uniquePath_length_eq_dist] at h
  · have hpt : ‖(φ x - φ y) (ι (.inl x))‖ ≤ ‖φ x - φ y‖ :=
      lp.norm_apply_le_norm (by simp [hq_pos]) (φ x - φ y) (ι (.inl x))
    rw [_root_.dist_eq_norm]
    have hval : (φ x - φ y) (ι (.inl x)) = c₀ := by
      change raw x (ι (.inl x)) - raw y (ι (.inl x)) = c₀
      rw [hraw_ι, hraw_ι]; simp [coord, hxy.symm]
    rw [hval, Real.norm_eq_abs, abs_of_nonneg hc₀] at hpt; exact hpt
  · let s : ℕ := 2 ^ k
    have hs_pos : 0 < s := pow_pos (by decide : 0 < 2) k
    have hs_cast : (s : ℝ) = (2 : ℝ) ^ k := by simp [s]
    let I : Finset V := hT.ancestorFinset v₀ x ∩ hT.ancestorFinset v₀ y
    have hI_ne : I.Nonempty := ⟨v₀, Finset.mem_inter.mpr
      ⟨hT.mem_ancestorFinset_iff.mpr (hT.isAncestor_root v₀ x),
       hT.mem_ancestorFinset_iff.mpr (hT.isAncestor_root v₀ y)⟩⟩
    obtain ⟨z, hzI, hz_max⟩ := I.exists_max_image (fun v ↦ T.dist v₀ v) hI_ne
    have hzx : hT.IsAncestor v₀ z x := hT.mem_ancestorFinset_iff.mp (Finset.mem_inter.mp hzI).1
    have hzy : hT.IsAncestor v₀ z y := hT.mem_ancestorFinset_iff.mp (Finset.mem_inter.mp hzI).2
    have hdx_add := hT.isAncestor_iff_dist_add_dist_eq.mp hzx
    have hdy_add := hT.isAncestor_iff_dist_add_dist_eq.mp hzy
    have htri_z : T.dist x y ≤ T.dist z x + T.dist z y := by
      rw [SimpleGraph.dist_comm (u := z) (v := x)]
      exact hT.connected.dist_triangle
    have hbranch : 4 * s ≤ T.dist v₀ x - T.dist v₀ z ∨ 4 * s ≤ T.dist v₀ y - T.dist v₀ z := by omega
    have hfrom_side : ∀ (u₁ u₂ : V),
        (∀ a : V, hT.IsAncestor v₀ a u₁ → hT.IsAncestor v₀ a u₂ → T.dist v₀ a ≤ T.dist v₀ z) →
        4 * s ≤ T.dist v₀ u₁ - T.dist v₀ z → w k * (s : ℝ) ≤ _root_.Dist.dist (φ u₁) (φ u₂) := by
      intro u₁ u₂ hmax hdeep
      let h : ℕ := ((T.dist v₀ u₁ - s) / s) * s
      have hh_mod : h % s = 0 := Nat.mul_mod_left _ s
      have hdiv_le : h ≤ T.dist v₀ u₁ - s := Nat.div_mul_le_self _ s
      have hdiv_lt : T.dist v₀ u₁ - s < h + s := by
        dsimp only [h]; have := Nat.lt_div_mul_add (a := T.dist v₀ u₁ - s) hs_pos; omega
      obtain ⟨a, hau, hda⟩ := exists_ancestor_at_depth hT v₀ u₁ (by omega : h ≤ T.dist v₀ u₁)
      have haw : ¬ hT.IsAncestor v₀ a u₂ := fun h' ↦ by have := hmax a hau h'; omega
      have htrap_u : trap k a u₁ = w k * (s : ℝ) := by
        simp only [trap, hau, hda, hh_mod, and_self, ↓reduceIte, s]
        rw [trapHeight_flat (by omega) (by omega)]
      have hpt : ‖(φ u₁ - φ u₂) (ι (.inr (k, a)))‖ ≤ ‖φ u₁ - φ u₂‖ :=
        lp.norm_apply_le_norm (by simp [hq_pos]) (φ u₁ - φ u₂) (ι (.inr (k, a)))
      rw [_root_.dist_eq_norm]
      have hval : (φ u₁ - φ u₂) (ι (.inr (k, a))) = w k * (s : ℝ) := by
        change raw u₁ (ι (.inr (k, a))) - raw u₂ (ι (.inr (k, a))) = w k * (s : ℝ)
        rw [hraw_ι, hraw_ι]
        change trap k a u₁ - trap k a u₂ = w k * (s : ℝ)
        rw [htrap_u, htrap_eq_zero_of_not_anc k a u₂ haw, sub_zero]
      have hwk_nn := hw k
      rw [hval, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hpt; exact hpt
    have hmax_xy : ∀ a : V, hT.IsAncestor v₀ a x → hT.IsAncestor v₀ a y →
        T.dist v₀ a ≤ T.dist v₀ z := fun a hax hay ↦
      hz_max a (Finset.mem_inter.mpr
        ⟨hT.mem_ancestorFinset_iff.mpr hax, hT.mem_ancestorFinset_iff.mpr hay⟩)
    rw [← hs_cast]
    rcases hbranch with hx_deep | hy_deep
    · exact hfrom_side x y hmax_xy hx_deep
    · rw [_root_.dist_comm]; exact hfrom_side y x (fun a hay hax ↦ hmax_xy a hax hay) hy_deep

/-- Concave $\ell^q$ compression for every countable simplicial tree under Hume's condition
$(C_q)$ ($q \ge 1$). -/
theorem IsTree.hasConcaveLpCompression [Countable V] (hT : T.IsTree) {q : ℝ} (hq : 1 ≤ q)
    {f : ℕ → ℕ} (hf : Metric.IsConcaveNat f) (hCp : Metric.SatisfiesCpCondition q f) :
    let _ : Fact (1 ≤ ENNReal.ofReal q) :=
      ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq⟩
    @Metric.HasConcaveLpCompression (ENNReal.ofReal q) _ f V
      hT.connected.metricSpace.toPseudoMetricSpace := by
  let _ : Fact (1 ≤ ENNReal.ofReal q) :=
    ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq⟩
  let _ : PseudoMetricSpace V := hT.connected.metricSpace.toPseudoMetricSpace
  obtain ⟨v₀⟩ := hT.connected.nonempty
  let w : ℕ → ℝ := fun k ↦ (f (2 ^ k) : ℝ) / (2 ^ k : ℝ)
  have hw : ∀ k : ℕ, 0 ≤ w k := fun k ↦ by dsimp only [w]; positivity
  have hw_sum : Summable (fun k : ℕ ↦ (w k) ^ q) :=
    hf.summable_dyadic_of_satisfiesCpCondition hq hCp
  obtain ⟨φ, hlip, _, hdyad⟩ :=
    hT.exists_weighted_trapezoid_lp v₀ hq hw hw_sum (c₀ := (f 1 : ℝ)) (Nat.cast_nonneg _)
  let L₀ : ℝ := (2 * (f 1 : ℝ) ^ q + 3 * ∑' k : ℕ, (w k) ^ q) ^ (1 / q)
  let L : ℝ := max (max L₀ 1) 16
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine ⟨φ, L, (f 8 : ℝ), hL_pos, Nat.cast_nonneg _, fun x y ↦ ?_⟩
  have hdist_eq : _root_.Dist.dist x y = (T.dist x y : ℝ) :=
    SimpleGraph.Connected.metricSpace_dist_eq hT.connected x y
  have hfloor : ⌊_root_.Dist.dist x y⌋₊ = T.dist x y := by rw [hdist_eq, Nat.floor_natCast]
  refine ⟨?_, ?_⟩
  · rw [hfloor]
    by_cases hsmall : T.dist x y < 8
    · have hf_le : (f (T.dist x y) : ℝ) ≤ (f 8 : ℝ) := by exact_mod_cast hf.monotone hsmall.le
      have hinv_le : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_trans (by norm_num) (le_max_right _ _))
      have hmul : L⁻¹ * (f (T.dist x y) : ℝ) ≤ (f 8 : ℝ) :=
        (mul_le_mul_of_nonneg_right hinv_le (Nat.cast_nonneg _)).trans
          (by simpa only [one_mul] using hf_le)
      linarith [_root_.dist_nonneg (x := φ x) (y := φ y)]
    · have hbig : 8 ≤ T.dist x y := Nat.le_of_not_lt hsmall
      let m : ℕ := T.dist x y / 8
      have hm_pos : 1 ≤ m := Nat.div_pos hbig (by omega)
      let k : ℕ := Nat.log 2 m
      have h2k_le : 2 ^ k ≤ m := Nat.pow_log_le_self 2 (by omega)
      have hm_lt : m < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) m
      have h8_le : 8 * 2 ^ k ≤ T.dist x y := by
        have := Nat.mul_le_mul_left 8 h2k_le; have := Nat.mul_div_le (T.dist x y) 8; omega
      have hd_le : T.dist x y ≤ 16 * 2 ^ k := by
        have := Nat.lt_mul_div_succ (T.dist x y) (by omega : 0 < 8)
        have h3 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
        omega
      have hf_bound : (f (T.dist x y) : ℝ) ≤ 16 * (f (2 ^ k) : ℝ) := by
        exact_mod_cast (hf.monotone hd_le).trans (hf.mul_le (by omega : 1 ≤ 16) (2 ^ k))
      have hdyad_k : w k * (2 ^ k : ℝ) ≤ _root_.Dist.dist (φ x) (φ y) := hdyad x y k h8_le
      have hwk_eq : w k * (2 ^ k : ℝ) = (f (2 ^ k) : ℝ) := div_mul_cancel₀ _ (by positivity)
      rw [hwk_eq] at hdyad_k
      have hinv_le : L⁻¹ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (le_max_right _ _)
      have hstep : L⁻¹ * (f (T.dist x y) : ℝ) ≤ (f (2 ^ k) : ℝ) := by
        calc L⁻¹ * (f (T.dist x y) : ℝ)
            ≤ (16 : ℝ)⁻¹ * (16 * (f (2 ^ k) : ℝ)) :=
              mul_le_mul hinv_le hf_bound (Nat.cast_nonneg _) (by positivity)
          _ = (f (2 ^ k) : ℝ) := by ring
      linarith [Nat.cast_nonneg (α := ℝ) (f 8)]
  · rw [hdist_eq]
    have hL₀_le : L₀ ≤ L := (le_max_left L₀ 1).trans (le_max_left _ _)
    have hmul := mul_le_mul_of_nonneg_right hL₀_le (Nat.cast_nonneg (α := ℝ) (T.dist x y))
    linarith [hlip x y, Nat.cast_nonneg (α := ℝ) (f 8)]

/-- Polynomial $\ell^q$ compression at every exponent $\alpha \in (0, 1)$ for every countable
simplicial tree ($q \ge 1$). -/
theorem IsTree.hasLpCompressionWith [Countable V] (hT : T.IsTree) {q α : ℝ} (hq : 1 ≤ q)
    (hα0 : 0 < α) (hα1 : α < 1) :
    let _ : Fact (1 ≤ ENNReal.ofReal q) :=
      ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq⟩
    @Metric.HasLpCompressionWith (ENNReal.ofReal q) _ α V
      hT.connected.metricSpace.toPseudoMetricSpace := by
  let _ : Fact (1 ≤ ENNReal.ofReal q) :=
    ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq⟩
  let _ : PseudoMetricSpace V := hT.connected.metricSpace.toPseudoMetricSpace
  obtain ⟨v₀⟩ := hT.connected.nonempty
  let w : ℕ → ℝ := fun k ↦ ((2 : ℝ) ^ (α - 1)) ^ k
  have hbase_lt : (2 : ℝ) ^ (α - 1) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hbase_nn : 0 ≤ (2 : ℝ) ^ (α - 1) := by positivity
  have hw : ∀ k : ℕ, 0 ≤ w k := fun k ↦ pow_nonneg hbase_nn k
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hw_sum : Summable (fun k : ℕ ↦ (w k) ^ q) := by
    let r : ℝ := ((2 : ℝ) ^ (α - 1)) ^ q
    have hr_nn : 0 ≤ r := Real.rpow_nonneg hbase_nn q
    have hr_lt : r < 1 := Real.rpow_lt_one hbase_nn hbase_lt hq_pos
    have heq : (fun k : ℕ ↦ (w k) ^ q) = fun k : ℕ ↦ r ^ k := by
      ext k; dsimp only [w, r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn, mul_comm,
        Real.rpow_mul hbase_nn, Real.rpow_natCast]
    rw [heq]; exact summable_geometric_of_lt_one hr_nn hr_lt
  obtain ⟨φ, hlip, _, hdyad⟩ :=
    hT.exists_weighted_trapezoid_lp v₀ hq hw hw_sum (c₀ := 1) zero_le_one
  let L₀ : ℝ := (2 * (1 : ℝ) ^ q + 3 * ∑' k : ℕ, (w k) ^ q) ^ (1 / q)
  let L : ℝ := max (max L₀ 1) ((16 : ℝ) ^ α)
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨hα0.le, φ, L, (8 : ℝ) ^ α, hL_pos, by positivity, fun x y ↦ ?_⟩
  have hdist_eq : _root_.Dist.dist x y = (T.dist x y : ℝ) :=
    SimpleGraph.Connected.metricSpace_dist_eq hT.connected x y
  refine ⟨?_, ?_⟩
  · rw [hdist_eq]
    by_cases hsmall : T.dist x y < 8
    · have hpow : (T.dist x y : ℝ) ^ α ≤ (8 : ℝ) ^ α :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hsmall.le) hα0.le
      have hinv : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ((le_max_right L₀ 1).trans (le_max_left _ _))
      have hmul : L⁻¹ * (T.dist x y : ℝ) ^ α ≤ (8 : ℝ) ^ α :=
        (mul_le_mul_of_nonneg_right hinv (by positivity)).trans (by simpa only [one_mul] using hpow)
      linarith [_root_.dist_nonneg (x := φ x) (y := φ y)]
    · have hbig : 8 ≤ T.dist x y := Nat.le_of_not_lt hsmall
      let m : ℕ := T.dist x y / 8
      have hm_pos : 1 ≤ m := Nat.div_pos hbig (by omega)
      let k : ℕ := Nat.log 2 m
      have h2k_le : 2 ^ k ≤ m := Nat.pow_log_le_self 2 (by omega)
      have hm_lt : m < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) m
      have h8_le : 8 * 2 ^ k ≤ T.dist x y := by
        have := Nat.mul_le_mul_left 8 h2k_le; have := Nat.mul_div_le (T.dist x y) 8; omega
      have hd_le : (T.dist x y : ℝ) ≤ 16 * (2 ^ k : ℝ) := by
        have := Nat.lt_mul_div_succ (T.dist x y) (by omega : 0 < 8)
        have h3 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
        exact_mod_cast (show T.dist x y ≤ 16 * 2 ^ k by omega)
      have hdyad_k : w k * (2 ^ k : ℝ) ≤ _root_.Dist.dist (φ x) (φ y) := hdyad x y k h8_le
      have hwk_eq : w k * (2 ^ k : ℝ) = ((2 ^ k : ℝ)) ^ α := by
        dsimp only [w]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (α - 1)) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      rw [hwk_eq] at hdyad_k
      have hpow_le : (T.dist x y : ℝ) ^ α ≤ (16 : ℝ) ^ α * ((2 ^ k : ℝ)) ^ α := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) hd_le hα0.le
      have hinv : L⁻¹ ≤ ((16 : ℝ) ^ α)⁻¹ := inv_anti₀ (by positivity) (le_max_right _ _)
      have hstep : L⁻¹ * (T.dist x y : ℝ) ^ α ≤ ((2 ^ k : ℝ)) ^ α := by
        calc L⁻¹ * (T.dist x y : ℝ) ^ α
            ≤ ((16 : ℝ) ^ α)⁻¹ * ((16 : ℝ) ^ α * ((2 ^ k : ℝ)) ^ α) :=
              mul_le_mul hinv hpow_le (by positivity) (by positivity)
          _ = ((2 ^ k : ℝ)) ^ α := inv_mul_cancel_left₀ (by positivity) _
      linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 8) α]
  · rw [hdist_eq]
    have hL₀_le : L₀ ≤ L := (le_max_left L₀ 1).trans (le_max_left _ _)
    have hmul := mul_le_mul_of_nonneg_right hL₀_le (Nat.cast_nonneg (α := ℝ) (T.dist x y))
    linarith [hlip x y, Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 8) α]

/-- Every countable simplicial tree has $\ell^q$ compression exponent $1$ for every $q \ge 1$. -/
theorem IsTree.lpCompressionExponent_eq_one [Countable V] (hT : T.IsTree) {q : ℝ} (hq : 1 ≤ q) :
    let _ : Fact (1 ≤ ENNReal.ofReal q) :=
      ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq⟩
    @Metric.lpCompressionExponent (ENNReal.ofReal q) _ V
      hT.connected.metricSpace.toPseudoMetricSpace = 1 := by
  let _ : Fact (1 ≤ ENNReal.ofReal q) :=
    ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq⟩
  let _ : PseudoMetricSpace V := hT.connected.metricSpace.toPseudoMetricSpace
  exact Metric.lpCompressionExponent_eq_one_of_forall_lt fun α hα0 hα1 ↦
    hT.hasLpCompressionWith hq hα0 hα1

end SimplicialTrees

end SimpleGraph
