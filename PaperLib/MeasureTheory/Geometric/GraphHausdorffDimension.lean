/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Geometric.RieszEnergy
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Hausdorff Dimension of Graphs of Continuous Functions on Compact Sets

This module develops bi-Lipschitz graph invariance, the product upper bound
$\dim_{\mathrm{H}} G_u(K) \le \dim_{\mathrm{H}} K + 1$, and the theorem of Bayart and Heurteaux
(2013, Theorem 3) asserting that every compact set $L \subset \mathbb{R}$ with
$\dim_{\mathrm{H}} L > 0$ carries a continuous function $q \in C(L, \mathbb{R})$ (indeed, a global
continuous function $f \in C(\mathbb{R}, \mathbb{R})$) satisfying
$\dim_{\mathrm{H}} G_q(L) = \dim_{\mathrm{H}} L + 1$.

## Main declarations

* `MeasureTheory.dimH_image_toLp_finTwo`: equivalence between Hausdorff dimension in `ℝ × ℝ` and
  in `EuclideanSpace ℝ (Fin 2)`.
* `MeasureTheory.dimH_graphOn_add_lipschitz`: invariance of
  $\dim_{\mathrm{H}} \mathrm{graphOn}\,f\,D$ under adding a globally Lipschitz function.
* `MeasureTheory.dimH_graphOn_le_add_one`,
  `MeasureTheory.dimH_graphOn_le_add_one_of_continuousOn`: upper bound
  $\dim_{\mathrm{H}} G_u(K) \le \dim_{\mathrm{H}} K + 1$ for compact $K \subset \mathbb{R}$ and
  continuous $u$.
* `MeasureTheory.exists_continuous_dimH_graphOn_eq_add_one_on_real`,
  `MeasureTheory.exists_continuous_dimH_graphOn_eq_add_one`: Bayart–Heurteaux existence of a
  continuous function achieving $\dim_{\mathrm{H}} G_q(L) = \dim_{\mathrm{H}} L + 1$ on any
  compact $L \subset \mathbb{R}$ with $\dim_{\mathrm{H}} L > 0$.

## Source correspondence

* F. Bayart and Y. Heurteaux, *On the Hausdorff dimension of graphs of prevalent continuous
  functions on compact sets*, in *Further Developments in Fractals and Related Fields*, Trends
  Math., Birkhäuser/Springer, 2013, Theorem 3, pp. 25–34.
-/

public section

open Filter MeasureTheory MeasureTheory.Measure Metric Set Topology
open scoped ENNReal NNReal MeasureTheory

namespace MeasureTheory

/-! ### Euclidean equivalence, shear invariance, and the product upper bound -/

section BasicGraphDimension

private lemma ediam_prod_le {A B : Set ℝ} :
    Metric.ediam (A ×ˢ B) ≤ max (Metric.ediam A) (Metric.ediam B) := by
  refine Metric.ediam_le fun p hp q hq ↦ ?_
  rw [Prod.edist_eq]
  exact max_le_max (Metric.edist_le_ediam_of_mem hp.1 hq.1)
    (Metric.edist_le_ediam_of_mem hp.2 hq.2)

private lemma ediam_pos_of_not_subsingleton {S : Set ℝ} (hsub : ¬S.Subsingleton) :
    0 < Metric.ediam S := by
  by_contra! h0
  rw [nonpos_iff_eq_zero, Metric.ediam_eq_zero_iff] at h0
  exact hsub h0

private lemma graphOn_cover_of_subsingleton {K : Set ℝ} (u : C(K, ℝ)) (U : Set ℝ)
    (hsub : (U ∩ K).Subsingleton) :
    ∃ W : Set (ℝ × ℝ), W.Subsingleton ∧
      (fun x : K ↦ ((x : ℝ), u x)) '' {x : K | (x : ℝ) ∈ U ∩ K} ⊆ W := by
  by_cases hne : (U ∩ K).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨{((x₀ : ℝ), u ⟨x₀, hx₀.2⟩)}, subsingleton_singleton, ?_⟩
    rintro p ⟨x, hx, rfl⟩
    have hx_eq : (x : ℝ) = x₀ := hsub hx hx₀
    have hx_sub : x = ⟨x₀, hx₀.2⟩ := Subtype.ext hx_eq
    simp [hx_sub]
  · rw [not_nonempty_iff_eq_empty] at hne
    refine ⟨∅, subsingleton_empty, ?_⟩
    rintro p ⟨x, hx, _⟩
    rw [hne] at hx
    exact False.elim hx

private lemma graphOn_cover_of_not_subsingleton {K : Set ℝ} (u : C(K, ℝ)) {M : ℝ} (hM : 1 ≤ M)
    (hu : ∀ x : K, |u x| ≤ M) (U : Set ℝ) (hU_le1 : Metric.ediam (U ∩ K) ≤ 1)
    (hsub : ¬(U ∩ K).Subsingleton) :
    ∃ (N : ℕ) (W : ℕ → Set (ℝ × ℝ)),
      (N : ℝ≥0∞) ≤ ENNReal.ofReal (2 * M + 2) / Metric.ediam (U ∩ K) ∧
      (∀ k, Metric.ediam (W k) ≤ Metric.ediam (U ∩ K)) ∧
      (fun x : K ↦ ((x : ℝ), u x)) '' {x : K | (x : ℝ) ∈ U ∩ K} ⊆ ⋃ k < N, W k := by
  set δ := Metric.ediam (U ∩ K)
  set s := δ.toReal
  have hδ_ne_top : δ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hU_le1
  have hδ_pos : 0 < δ := ediam_pos_of_not_subsingleton hsub
  have hs_pos : 0 < s := ENNReal.toReal_pos hδ_pos.ne' hδ_ne_top
  have hs_le1 : s ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hU_le1
    simpa [s] using this
  have hs_ofReal : ENNReal.ofReal s = δ := ENNReal.ofReal_toReal hδ_ne_top
  let N : ℕ := Nat.ceil (2 * M / s) + 1
  let I : ℕ → Set ℝ := fun k ↦ Set.Icc (-M + (k : ℝ) * s) (-M + ((k : ℝ) + 1) * s)
  refine ⟨N, fun k ↦ (U ∩ K) ×ˢ I k, ?_, ?_, ?_⟩
  · have hN_le : (N : ℝ) ≤ (2 * M + 2) / s := by
      have hceil : (Nat.ceil (2 * M / s) : ℝ) < 2 * M / s + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h1 : (N : ℝ) ≤ 2 * M / s + 2 := by
        simp only [N, Nat.cast_add, Nat.cast_one]
        linarith
      calc (N : ℝ) ≤ 2 * M / s + 2 := h1
        _ = (2 * M + 2 * s) / s := by field_simp
        _ ≤ (2 * M + 2) / s := by gcongr; linarith
    rw [ENNReal.le_div_iff_mul_le (Or.inl hδ_pos.ne') (Or.inl hδ_ne_top), ← hs_ofReal,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    refine ENNReal.ofReal_le_ofReal ?_
    exact (mul_le_mul_of_nonneg_right hN_le hs_pos.le).trans_eq (div_mul_cancel₀ _ hs_pos.ne')
  · intro k
    refine ediam_prod_le.trans (max_le le_rfl ?_)
    rw [Real.ediam_Icc, ← hs_ofReal]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith
  · rintro p ⟨x, hx, rfl⟩
    have hx_bounds : -M ≤ u x ∧ u x ≤ M := abs_le.mp (hu x)
    let k : ℕ := Nat.floor ((u x + M) / s)
    have hk_nonneg : 0 ≤ (u x + M) / s := div_nonneg (by linarith) hs_pos.le
    have hk_le : (k : ℝ) ≤ (u x + M) / s := Nat.floor_le hk_nonneg
    have hk_gt : (u x + M) / s < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk_lt_N : k < N := by
      have hfloor_lt : (k : ℝ) < 2 * M / s + 1 := by
        calc (k : ℝ) ≤ (u x + M) / s := hk_le
          _ ≤ (2 * M) / s := by gcongr; linarith
          _ < 2 * M / s + 1 := lt_add_one _
      have hceil_ge : 2 * M / s ≤ (Nat.ceil (2 * M / s) : ℝ) := Nat.le_ceil _
      have : (k : ℝ) < (N : ℝ) := by
        simp only [N, Nat.cast_add, Nat.cast_one]
        linarith
      exact Nat.cast_lt.mp this
    refine mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hk_lt_N, hx, ?_, ?_⟩⟩
    · have : (k : ℝ) * s ≤ u x + M := (le_div_iff₀ hs_pos).mp hk_le
      linarith
    · have : u x + M < ((k : ℝ) + 1) * s := (div_lt_iff₀ hs_pos).mp hk_gt
      linarith

/-- Hausdorff dimension in `ℝ × ℝ` (with the product sup metric) agrees with Euclidean Hausdorff
dimension in `EuclideanSpace ℝ (Fin 2)` under the coordinate embedding `(x, y) ↦ ![x, y]`. -/
theorem dimH_image_toLp_finTwo (S : Set (ℝ × ℝ)) :
    dimH ((fun p : ℝ × ℝ ↦ (WithLp.toLp 2 ![p.1, p.2] : EuclideanSpace ℝ (Fin 2))) '' S) =
      dimH S := by
  let emb : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ WithLp.toLp 2 ![p.1, p.2]
  let proj : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun v ↦ (v 0, v 1)
  have hdist : ∀ p q : ℝ × ℝ, dist (emb p) (emb q) ^ 2 =
      dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2 := by
    intro p q
    rw [EuclideanSpace.dist_sq_eq]
    simp [emb, Fin.sum_univ_two, Real.dist_eq]
  have hemb_lip : LipschitzWith ⟨Real.sqrt 2, Real.sqrt_nonneg 2⟩ emb := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    have hsq : dist (emb p) (emb q) ^ 2 ≤ (Real.sqrt 2 * dist p q) ^ 2 := by
      rw [hdist, mul_pow, Real.sq_sqrt zero_le_two, Prod.dist_eq]
      have hd1 : 0 ≤ dist p.1 q.1 := dist_nonneg
      have hd2 : 0 ≤ dist p.2 q.2 := dist_nonneg
      have hm1 : dist p.1 q.1 ≤ max (dist p.1 q.1) (dist p.2 q.2) := le_max_left _ _
      have hm2 : dist p.2 q.2 ≤ max (dist p.1 q.1) (dist p.2 q.2) := le_max_right _ _
      have h1 : dist p.1 q.1 ^ 2 ≤ max (dist p.1 q.1) (dist p.2 q.2) ^ 2 :=
        sq_le_sq' (by linarith) hm1
      have h2 : dist p.2 q.2 ^ 2 ≤ max (dist p.1 q.1) (dist p.2 q.2) ^ 2 :=
        sq_le_sq' (by linarith) hm2
      linarith
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg 2) dist_nonneg)
  have hproj_lip : LipschitzWith 1 proj := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [NNReal.coe_one, one_mul, Prod.dist_eq]
    have hcomp : ∀ i : Fin 2, dist (u i) (v i) ≤ dist u v := fun i ↦ by
      have hsq : dist (u i) (v i) ^ 2 ≤ dist u v ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (dist (u j) (v j))) (Finset.mem_univ i)
      exact le_of_sq_le_sq hsq dist_nonneg
    exact max_le (hcomp 0) (hcomp 1)
  have hback : proj '' (emb '' S) = S := by
    ext p
    simp only [mem_image, emb, proj]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact hq
    · intro hp
      exact ⟨WithLp.toLp 2 ![p.1, p.2], ⟨p, hp, rfl⟩, Prod.ext rfl rfl⟩
  refine le_antisymm (hemb_lip.dimH_image_le S) ?_
  calc dimH S = dimH (proj '' (emb '' S)) := by rw [hback]
    _ ≤ dimH (emb '' S) := hproj_lip.dimH_image_le _

/-- Adding a globally Lipschitz perturbation `g : α → ℝ` preserves the Hausdorff dimension of
`Set.graphOn f D` on any metric space `α`. -/
theorem dimH_graphOn_add_lipschitz {α : Type*} [MetricSpace α] (f : α → ℝ)
    {g : α → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) (D : Set α) :
    dimH (Set.graphOn (fun x : α ↦ f x + g x) D) = dimH (Set.graphOn f D) := by
  let shear : (α → ℝ) → (α × ℝ → α × ℝ) := fun h p ↦ (p.1, p.2 + h p.1)
  have hshear_lip : ∀ {h : α → ℝ}, LipschitzWith L h → LipschitzWith (1 + L) (shear h) := by
    intro h hh
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    simp only [shear, Prod.dist_eq, NNReal.coe_add, NNReal.coe_one, add_mul, one_mul]
    refine max_le (le_add_of_le_of_nonneg (le_max_left _ _)
        (mul_nonneg L.coe_nonneg (le_max_of_le_left dist_nonneg))) ?_
    calc dist (p.2 + h p.1) (q.2 + h q.1)
        ≤ dist p.2 q.2 + dist (h p.1) (h q.1) := dist_add_add_le _ _ _ _
      _ ≤ max (dist p.1 q.1) (dist p.2 q.2) + L * dist p.1 q.1 :=
          add_le_add (le_max_right _ _) (hh.dist_le_mul p.1 q.1)
      _ ≤ max (dist p.1 q.1) (dist p.2 q.2) + L * max (dist p.1 q.1) (dist p.2 q.2) := by
          gcongr; exact le_max_left _ _
  have himg : ∀ (u h : α → ℝ),
      shear h '' Set.graphOn u D = Set.graphOn (fun x : α ↦ u x + h x) D := by
    intro u h
    ext p
    simp only [mem_image, Set.graphOn, shear]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(x, u x), ⟨x, hx, rfl⟩, rfl⟩
  have hg_neg : LipschitzWith L (fun x ↦ -g x) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by simpa only [dist_neg_neg] using hg.dist_le_mul x y
  refine le_antisymm ?_ ?_
  · rw [← himg f g]
    exact (hshear_lip hg).dimH_image_le _
  · have hback : Set.graphOn f D =
        shear (fun x ↦ -g x) '' Set.graphOn (fun x : α ↦ f x + g x) D := by
      rw [himg (fun x ↦ f x + g x) (fun x ↦ -g x)]
      have hfn : (fun x : α ↦ f x + g x + -g x) = f := by ext x; ring
      rw [hfn]
    rw [hback]
    exact (hshear_lip hg_neg).dimH_image_le _

/-- Product upper bound: for any compact subset $K \subset \mathbb{R}$ and continuous function
$u \in C(K, \mathbb{R})$, $\dim_{\mathrm{H}} G_u(K) \le \dim_{\mathrm{H}} K + 1$. -/
theorem dimH_graphOn_le_add_one {K : Set ℝ} (hK : IsCompact K) (u : C(K, ℝ)) :
    dimH (Set.graphOn (u : K → ℝ) Set.univ) ≤ dimH K + 1 := by
  let embK : K × ℝ → ℝ × ℝ := Prod.map Subtype.val id
  have hemb_iso : Isometry embK := isometry_subtype_coe.prodMap isometry_id
  have himg_eq : embK '' Set.graphOn (u : K → ℝ) Set.univ =
      (fun x : K ↦ ((x : ℝ), u x)) '' Set.univ := by
    ext p
    simp only [mem_image, Set.graphOn, mem_univ, true_and, embK]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨(x, u x), ⟨x, rfl⟩, rfl⟩
  rw [← hemb_iso.dimH_image, himg_eq]
  set G : Set (ℝ × ℝ) := (fun x : K ↦ ((x : ℝ), u x)) '' Set.univ
  by_cases hKne : K.Nonempty
  · have : Nonempty K := hKne.to_subtype
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    obtain ⟨M₀, hM₀⟩ := (isCompact_range u.continuous).isBounded.subset_closedBall 0
    set M : ℝ := max 1 M₀
    have hM1 : 1 ≤ M := le_max_left _ _
    have hu_bound : ∀ x : K, |u x| ≤ M := fun x ↦ by
      have hx : u x ∈ Metric.closedBall (0 : ℝ) M₀ := hM₀ ⟨x, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx
      exact hx.trans (le_max_right _ _)
    borelize ℝ (ℝ × ℝ)
    refine dimH_le fun d' hd' ↦ ?_
    by_cases hd1 : d' ≤ 1
    · calc (d' : ℝ≥0∞) ≤ (1 : ℝ≥0) := ENNReal.coe_le_coe.mpr hd1
        _ = 0 + 1 := by norm_num
        _ ≤ dimH K + 1 := add_le_add_left zero_le 1
    · push Not at hd1
      let r : ℝ≥0 := ⟨(d' : ℝ) - 1, sub_nonneg.mpr (by exact_mod_cast hd1.le)⟩
      have hr_pos : (0 : ℝ) < r := sub_pos.mpr (by exact_mod_cast hd1)
      have hdr : (d' : ℝ) = (r : ℝ) + 1 := by change (d' : ℝ) = ((d' : ℝ) - 1) + 1; ring
      have hdr_enn : (d' : ℝ≥0∞) = (r : ℝ≥0∞) + 1 := by
        rw [← ENNReal.coe_one, ← ENNReal.coe_add]
        congr 1; ext; exact hdr
      by_contra hnot
      push Not at hnot
      rw [hdr_enn] at hnot
      have hdimK_lt : dimH K < (r : ℝ≥0∞) :=
        (ENNReal.add_lt_add_iff_right ENNReal.one_ne_top).mp hnot
      have hμr : μH[(r : ℝ)] K = 0 := hausdorffMeasure_of_dimH_lt hdimK_lt
      let C : ℝ≥0∞ := ENNReal.ofReal (2 * M + 2)
      have hC_pos : 0 < C := ENNReal.ofReal_pos.mpr (by linarith)
      have hC_ne_top : C ≠ ⊤ := ENNReal.ofReal_ne_top
      have hCinv_pos : 0 < C⁻¹ := ENNReal.inv_pos.mpr hC_ne_top
      have hμd_le : μH[(d' : ℝ)] G ≤ 1 := by
        rw [hausdorffMeasure_apply]
        refine iSup₂_le fun δ hδ ↦ ?_
        set δ₀ : ℝ≥0∞ := min δ 1
        have hδ₀_pos : 0 < δ₀ := lt_min hδ zero_lt_one
        have hδ₀_le1 : δ₀ ≤ 1 := min_le_right _ _
        have hδ₀_leδ : δ₀ ≤ δ := min_le_left _ _
        have hinf0 : (⨅ (U : ℕ → Set ℝ) (_ : K ⊆ ⋃ n, U n) (_ : ∀ n, Metric.ediam (U n) ≤ δ₀),
            ∑' n, ⨆ (_ : (U n).Nonempty), Metric.ediam (U n) ^ (r : ℝ)) < C⁻¹ := by
          have hle0 : (⨅ (U : ℕ → Set ℝ) (_ : K ⊆ ⋃ n, U n) (_ : ∀ n, Metric.ediam (U n) ≤ δ₀),
              ∑' n, ⨆ (_ : (U n).Nonempty), Metric.ediam (U n) ^ (r : ℝ)) ≤ μH[(r : ℝ)] K := by
            rw [hausdorffMeasure_apply]
            exact le_iSup₂ (f := fun (ε : ℝ≥0∞) (_ : 0 < ε) ↦
              ⨅ (U : ℕ → Set ℝ) (_ : K ⊆ ⋃ n, U n) (_ : ∀ n, Metric.ediam (U n) ≤ ε),
                ∑' n, ⨆ (_ : (U n).Nonempty), Metric.ediam (U n) ^ (r : ℝ)) δ₀ hδ₀_pos
          rw [hμr] at hle0
          exact hle0.trans_lt hCinv_pos
        rw [iInf_lt_iff] at hinf0
        obtain ⟨U, hinf0⟩ := hinf0
        rw [iInf_lt_iff] at hinf0
        obtain ⟨hKU, hinf0⟩ := hinf0
        rw [iInf_lt_iff] at hinf0
        obtain ⟨hU_diam, hU_sum⟩ := hinf0
        have hpiece : ∀ n : ℕ, ∃ W : ℕ → Set (ℝ × ℝ),
            (∀ k, Metric.ediam (W k) ≤ δ) ∧
            ((fun x : K ↦ ((x : ℝ), u x)) '' {x : K | (x : ℝ) ∈ U n ∩ K} ⊆ ⋃ k, W k) ∧
            (∑' k, ⨆ (_ : (W k).Nonempty), Metric.ediam (W k) ^ (d' : ℝ)) ≤
              C * ⨆ (_ : (U n).Nonempty), Metric.ediam (U n) ^ (r : ℝ) := by
          intro n
          have hVn_diam : Metric.ediam (U n ∩ K) ≤ δ₀ :=
            (Metric.ediam_mono inter_subset_left).trans (hU_diam n)
          by_cases hsub : (U n ∩ K).Subsingleton
          · obtain ⟨W₀, hW₀_sub, hW₀_cov⟩ := graphOn_cover_of_subsingleton u (U n) hsub
            refine ⟨fun k ↦ if k = 0 then W₀ else ∅, fun k ↦ ?_, ?_, ?_⟩
            · dsimp only; split_ifs
              · rw [hW₀_sub.ediam_eq]; exact zero_le
              · simp
            · intro p hp; exact mem_iUnion.mpr ⟨0, by simpa using hW₀_cov hp⟩
            · have hterm : ∀ k : ℕ,
                  (⨆ (_ : ((if k = 0 then W₀ else ∅ : Set (ℝ × ℝ))).Nonempty),
                    Metric.ediam (if k = 0 then W₀ else ∅ : Set (ℝ × ℝ)) ^ (d' : ℝ)) = 0 := by
                intro k; split_ifs with hk
                · by_cases hne0 : W₀.Nonempty
                  · rw [ciSup_pos hne0, hW₀_sub.ediam_eq,
                      ENNReal.zero_rpow_of_pos (by positivity)]
                  · simp [hne0]
                · simp
              simp [hterm]
          · have hVn_le1 : Metric.ediam (U n ∩ K) ≤ 1 := hVn_diam.trans hδ₀_le1
            have hVn_ne : (U n ∩ K).Nonempty := by
              by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
              exact hsub (hemp ▸ subsingleton_empty)
            have hUn_ne : (U n).Nonempty := hVn_ne.mono inter_subset_left
            obtain ⟨N, W₀, hN_le, hW₀_diam, hW₀_cov⟩ :=
              graphOn_cover_of_not_subsingleton u hM1 hu_bound (U n) hVn_le1 hsub
            refine ⟨fun k ↦ if k < N then W₀ k else ∅, fun k ↦ ?_, ?_, ?_⟩
            · dsimp only; split_ifs
              · exact (hW₀_diam k).trans (hVn_diam.trans hδ₀_leδ)
              · simp
            · intro p hp
              obtain ⟨k, hkN, hpW⟩ := mem_iUnion₂.mp (hW₀_cov hp)
              exact mem_iUnion.mpr ⟨k, by simpa [hkN] using hpW⟩
            · set α := Metric.ediam (U n ∩ K)
              have hα_pos : 0 < α := ediam_pos_of_not_subsingleton hsub
              have hα_ne_top : α ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hVn_le1
              have hterm_le : ∀ k : ℕ,
                  (⨆ (_ : ((if k < N then W₀ k else ∅ : Set (ℝ × ℝ))).Nonempty),
                    Metric.ediam (if k < N then W₀ k else ∅ : Set (ℝ × ℝ)) ^ (d' : ℝ)) ≤
                    if k < N then α ^ (d' : ℝ) else 0 := by
                intro k; split_ifs
                · exact iSup_le fun _ ↦ ENNReal.rpow_le_rpow (hW₀_diam k) d'.coe_nonneg
                · simp
              calc (∑' k : ℕ, ⨆ (_ : ((if k < N then W₀ k else ∅ : Set (ℝ × ℝ))).Nonempty),
                      Metric.ediam (if k < N then W₀ k else ∅ : Set (ℝ × ℝ)) ^ (d' : ℝ))
                  ≤ ∑' k : ℕ, (if k < N then α ^ (d' : ℝ) else 0) := tsum_le_tsum hterm_le
                _ = ∑ _k ∈ Finset.range N, α ^ (d' : ℝ) := by
                      rw [tsum_eq_sum (s := Finset.range N)]
                      · exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
                      · intro k hk; simp [Finset.mem_range.not.mp hk]
                _ = (N : ℝ≥0∞) * α ^ (d' : ℝ) := by simp
                _ ≤ (C / α) * α ^ (d' : ℝ) := mul_le_mul_left hN_le _
                _ = ((C / α) * α) * α ^ (r : ℝ) := by
                      rw [hdr, ENNReal.rpow_add _ _ hα_pos.ne' hα_ne_top, ENNReal.rpow_one]; ring
                _ = C * α ^ (r : ℝ) := by rw [ENNReal.div_mul_cancel hα_pos.ne' hα_ne_top]
                _ ≤ C * ⨆ (_ : (U n).Nonempty), Metric.ediam (U n) ^ (r : ℝ) := by
                      rw [ciSup_pos hUn_ne]
                      exact mul_le_mul_right
                        (ENNReal.rpow_le_rpow (Metric.ediam_mono inter_subset_left) r.coe_nonneg) C
        choose W hW_diam hW_cov hW_sum using hpiece
        let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
        let t : ℕ → Set (ℝ × ℝ) := fun m ↦ W (e m).1 (e m).2
        have ht_cov : G ⊆ ⋃ m, t m := by
          rintro p ⟨x, _, rfl⟩
          obtain ⟨n, hxn⟩ := mem_iUnion.mp (hKU x.2)
          obtain ⟨k, hpk⟩ := mem_iUnion.mp (hW_cov n ⟨x, ⟨hxn, x.2⟩, rfl⟩)
          refine mem_iUnion.mpr ⟨e.symm (n, k), ?_⟩
          simpa [t] using hpk
        have ht_diam : ∀ m, Metric.ediam (t m) ≤ δ := fun m ↦ hW_diam (e m).1 (e m).2
        have ht_sum : (∑' m : ℕ, ⨆ (_ : (t m).Nonempty), Metric.ediam (t m) ^ (d' : ℝ)) ≤ 1 := by
          have hreidx : (∑' m : ℕ, ⨆ (_ : (t m).Nonempty), Metric.ediam (t m) ^ (d' : ℝ)) =
              ∑' n : ℕ, ∑' k : ℕ, ⨆ (_ : (W n k).Nonempty), Metric.ediam (W n k) ^ (d' : ℝ) := by
            rw [← e.symm.tsum_eq]
            simp only [t, Equiv.apply_symm_apply]
            exact tsum_prod'
          rw [hreidx]
          calc (∑' n : ℕ, ∑' k : ℕ, ⨆ (_ : (W n k).Nonempty), Metric.ediam (W n k) ^ (d' : ℝ))
              ≤ ∑' n : ℕ, (C * ⨆ (_ : (U n).Nonempty), Metric.ediam (U n) ^ (r : ℝ)) :=
                  tsum_le_tsum hW_sum
            _ = C * ∑' n : ℕ, ⨆ (_ : (U n).Nonempty), Metric.ediam (U n) ^ (r : ℝ) :=
                  ENNReal.tsum_mul_left
            _ ≤ C * C⁻¹ := mul_le_mul_right hU_sum.le C
            _ = 1 := ENNReal.mul_inv_cancel hC_pos.ne' hC_ne_top
        exact (iInf₂_le t ht_cov).trans ((iInf_le _ ht_diam).trans ht_sum)
      rw [hd'] at hμd_le
      exact absurd hμd_le (by simp)
  · rw [not_nonempty_iff_eq_empty] at hKne
    have hemp : G = ∅ := by
      ext p
      simp only [G, mem_image, mem_empty_iff_false, iff_false, not_exists]
      rintro x ⟨_, _⟩
      have hxK : (x : ℝ) ∈ K := x.2
      simp [hKne] at hxK
    rw [hemp, dimH_empty]
    exact zero_le

/-- Product upper bound for a function continuous on a compact set $K \subset \mathbb{R}$:
$\dim_{\mathrm{H}} \mathrm{graphOn}(f, K) \le \dim_{\mathrm{H}} K + 1$. -/
theorem dimH_graphOn_le_add_one_of_continuousOn {K : Set ℝ} (hK : IsCompact K)
    {f : ℝ → ℝ} (hf : ContinuousOn f K) :
    dimH (Set.graphOn f K) ≤ dimH K + 1 := by
  let u : C(K, ℝ) := ⟨fun x : K ↦ f x, hf.domRestrict⟩
  let embK : K × ℝ → ℝ × ℝ := Prod.map Subtype.val id
  have hemb_iso : Isometry embK := isometry_subtype_coe.prodMap isometry_id
  have himg_eq : embK '' Set.graphOn (u : K → ℝ) Set.univ = Set.graphOn f K := by
    ext p
    simp only [mem_image, Set.graphOn, mem_univ, true_and, embK]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨(⟨x, hx⟩, u ⟨x, hx⟩), ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  rw [← himg_eq, hemb_iso.dimH_image]
  exact dimH_graphOn_le_add_one hK u

end BasicGraphDimension

/-! ### Bayart–Heurteaux random nodal-series construction -/

section BayartHeurteaux

private noncomputable def unitIntervalSymmProb : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • volume.restrict (Set.Icc (-1 : ℝ) 1)

private lemma isProbabilityMeasure_unitIntervalSymmProb :
    IsProbabilityMeasure unitIntervalSymmProb := by
  constructor
  rw [unitIntervalSymmProb, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Icc]
  have h2 : ENNReal.ofReal ((1 : ℝ) - -1) = 2 := by norm_num
  rw [h2]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

private noncomputable def nodalSeriesProb : Measure ((ℕ × ℕ) → ℝ) :=
  Measure.infinitePi fun _ ↦ unitIntervalSymmProb

private lemma isProbabilityMeasure_nodalSeriesProb :
    IsProbabilityMeasure nodalSeriesProb := by
  have : IsProbabilityMeasure unitIntervalSymmProb := isProbabilityMeasure_unitIntervalSymmProb
  unfold nodalSeriesProb
  exact inferInstance

private def clampUnit (r : ℝ) : ℝ := max (-1 : ℝ) (min (1 : ℝ) r)

private lemma continuous_clampUnit : Continuous clampUnit :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma abs_clampUnit_le_one (r : ℝ) : |clampUnit r| ≤ 1 := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clampUnit_eq_self {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) : clampUnit r = r := by
  simp [clampUnit, min_eq_right hr.2, max_eq_right hr.1]

private def nodalHat (m j : ℕ) (x : ℝ) : ℝ := max 0 (1 - |(2 : ℝ) ^ m * x - (j : ℝ)|)

private lemma continuous_nodalHat (m j : ℕ) : Continuous (nodalHat m j) :=
  continuous_const.max
    (continuous_const.sub (continuous_abs.comp ((continuous_const.mul continuous_id).sub
      continuous_const)))

private lemma nodalHat_nonneg (m j : ℕ) (x : ℝ) : 0 ≤ nodalHat m j x := le_max_left _ _

private lemma nodalHat_le_one (m j : ℕ) (x : ℝ) : nodalHat m j x ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (abs_nonneg _))

private lemma sum_nodalHat_le_two (m : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range (2 ^ m + 1), nodalHat m j x ≤ 2 := by
  let S : Finset ℕ := (Finset.range (2 ^ m + 1)).filter (fun j ↦ |(2 : ℝ) ^ m * x - (j : ℝ)| < 1)
  have hsum_split : ∑ j ∈ Finset.range (2 ^ m + 1), nodalHat m j x = ∑ j ∈ S, nodalHat m j x := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 ^ m + 1))
      (fun j : ℕ ↦ |(2 : ℝ) ^ m * x - (j : ℝ)| < 1)]
    have hzero : ∑ j ∈ (Finset.range (2 ^ m + 1)).filter
        (fun j : ℕ ↦ ¬ |(2 : ℝ) ^ m * x - (j : ℝ)| < 1), nodalHat m j x = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hge : 1 ≤ |(2 : ℝ) ^ m * x - (j : ℝ)| := not_lt.mp (Finset.mem_filter.mp hj).2
      simp only [nodalHat]
      rw [max_eq_left (sub_nonpos.mpr hge)]
    rw [hzero, add_zero]
  rw [hsum_split]
  have hcard : S.card ≤ 2 := by
    by_cases hSne : S.Nonempty
    · let j₀ := S.min' hSne
      have hj₀ : j₀ ∈ S := S.min'_mem hSne
      have hsub : S ⊆ {j₀, j₀ + 1} := by
        intro j hj
        have hj₀_le : j₀ ≤ j := S.min'_le j hj
        have h1 : |(2 : ℝ) ^ m * x - (j₀ : ℝ)| < 1 := (Finset.mem_filter.mp hj₀).2
        have h2 : |(2 : ℝ) ^ m * x - (j : ℝ)| < 1 := (Finset.mem_filter.mp hj).2
        have hdiff : |(j : ℝ) - (j₀ : ℝ)| < 2 := by
          have : (j : ℝ) - (j₀ : ℝ) = ((2 : ℝ) ^ m * x - (j₀ : ℝ)) - ((2 : ℝ) ^ m * x - (j : ℝ)) :=
            by ring
          rw [this]
          exact (abs_sub _ _).trans_lt (by linarith)
        rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj₀_le))] at hdiff
        have hj_lt : j < j₀ + 2 := by
          have : (j : ℝ) < ((j₀ + 2 : ℕ) : ℝ) := by push_cast; linarith
          exact Nat.cast_lt.mp this
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty]
      norm_num
  calc ∑ j ∈ S, nodalHat m j x
      ≤ ∑ _j ∈ S, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ nodalHat_le_one m j x
    _ = (S.card : ℝ) := by simp
    _ ≤ 2 := by exact_mod_cast hcard

private noncomputable def levelTermWith (m : ℕ) (coeff : ℕ → ℕ → ℝ) (x : ℝ) : ℝ :=
  ((m : ℝ) + 1)⁻¹ ^ 2 *
    ∑ j ∈ Finset.range (2 ^ (m + 2) + 1), coeff (m + 2) j * nodalHat (m + 2) j x

private lemma norm_levelTermWith_le (m : ℕ) {coeff : ℕ → ℕ → ℝ}
    (hcoeff : ∀ M j, |coeff M j| ≤ 1) (x : ℝ) :
    ‖levelTermWith m coeff x‖ ≤ 2 * ((m : ℝ) + 1)⁻¹ ^ 2 := by
  rw [levelTermWith, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  have hsum_le : |∑ j ∈ Finset.range (2 ^ (m + 2) + 1),
      coeff (m + 2) j * nodalHat (m + 2) j x| ≤ 2 := by
    calc |∑ j ∈ Finset.range (2 ^ (m + 2) + 1), coeff (m + 2) j * nodalHat (m + 2) j x|
        ≤ ∑ j ∈ Finset.range (2 ^ (m + 2) + 1),
            |coeff (m + 2) j * nodalHat (m + 2) j x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.range (2 ^ (m + 2) + 1),
            |coeff (m + 2) j| * nodalHat (m + 2) j x := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (nodalHat_nonneg _ _ _)]
      _ ≤ ∑ j ∈ Finset.range (2 ^ (m + 2) + 1), 1 * nodalHat (m + 2) j x := by
          refine Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (hcoeff _ _) (nodalHat_nonneg _ _ _)
      _ ≤ 2 := by simpa only [one_mul] using sum_nodalHat_le_two (m + 2) x
  calc ((m : ℝ) + 1)⁻¹ ^ 2 *
          |∑ j ∈ Finset.range (2 ^ (m + 2) + 1), coeff (m + 2) j * nodalHat (m + 2) j x|
      ≤ ((m : ℝ) + 1)⁻¹ ^ 2 * 2 := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 2 * ((m : ℝ) + 1)⁻¹ ^ 2 := mul_comm _ _

private lemma summable_two_mul_inv_sq :
    Summable (fun m : ℕ ↦ (2 : ℝ) * ((m : ℝ) + 1)⁻¹ ^ 2) := by
  have h0 : Summable (fun m : ℕ ↦ ((m : ℝ))⁻¹ ^ 2) := by
    simpa only [inv_pow] using Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
  have h1 : Summable (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h0
  exact h1.mul_left 2

private lemma summable_levelTermWith {coeff : ℕ → ℕ → ℝ}
    (hcoeff : ∀ M j, |coeff M j| ≤ 1) (x : ℝ) :
    Summable (fun m : ℕ ↦ levelTermWith m coeff x) :=
  Summable.of_norm_bounded summable_two_mul_inv_sq fun m ↦ norm_levelTermWith_le m hcoeff x

private noncomputable def nodalSeries (ω : (ℕ × ℕ) → ℝ) (x : ℝ) : ℝ :=
  ∑' m : ℕ, levelTermWith m (fun M j ↦ clampUnit (ω (M, j))) x

private noncomputable def nodalSeriesWithout (k₀ : ℕ × ℕ) (η : ({k₀}ᶜ : Set (ℕ × ℕ)) → ℝ)
    (x : ℝ) : ℝ :=
  ∑' m : ℕ, levelTermWith m
    (fun M j ↦ if h : (M, j) = k₀ then 0 else clampUnit (η ⟨(M, j), h⟩)) x

private lemma continuous_nodalSeries (ω : (ℕ × ℕ) → ℝ) : Continuous (nodalSeries ω) := by
  refine continuous_tsum (fun m ↦ ?_) summable_two_mul_inv_sq fun m x ↦
    norm_levelTermWith_le m (fun _ _ ↦ abs_clampUnit_le_one _) x
  refine continuous_const.mul ?_
  have hfin : ∀ N : Finset ℕ,
      Continuous fun x ↦ ∑ j ∈ N, clampUnit (ω (m + 2, j)) * nodalHat (m + 2) j x := by
    intro N
    classical
    induction N using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact (continuous_const.mul (continuous_nodalHat (m + 2) j)).add ih
  exact hfin _

private lemma measurable_nodalSeries :
    Measurable (fun p : ((ℕ × ℕ) → ℝ) × ℝ ↦ nodalSeries p.1 p.2) := by
  refine measurable_of_tendsto_metrizable
    (f := fun N (p : ((ℕ × ℕ) → ℝ) × ℝ) ↦
      ∑ m ∈ Finset.range N, levelTermWith m (fun M j ↦ clampUnit (p.1 (M, j))) p.2)
    (fun N ↦ Finset.measurable_sum _ fun m _ ↦ measurable_const.mul
      (Finset.measurable_sum _ fun j _ ↦
        (continuous_clampUnit.measurable.comp
          ((measurable_pi_apply (m + 2, j)).comp measurable_fst)).mul
        ((continuous_nodalHat (m + 2) j).measurable.comp measurable_snd))) ?_
  rw [tendsto_pi_nhds]
  rintro ⟨ω, x⟩
  exact (summable_levelTermWith (fun _ _ ↦ abs_clampUnit_le_one _) x).hasSum.tendsto_sum_nat

private lemma measurable_nodalSeriesWithout (k₀ : ℕ × ℕ) :
    Measurable (fun p : (({k₀}ᶜ : Set (ℕ × ℕ)) → ℝ) × ℝ ↦ nodalSeriesWithout k₀ p.1 p.2) := by
  refine measurable_of_tendsto_metrizable
    (f := fun N (p : (({k₀}ᶜ : Set (ℕ × ℕ)) → ℝ) × ℝ) ↦
      ∑ m ∈ Finset.range N, levelTermWith m
        (fun M j ↦ if h : (M, j) = k₀ then 0 else clampUnit (p.1 ⟨(M, j), h⟩)) p.2)
    (fun N ↦ Finset.measurable_sum _ fun m _ ↦ measurable_const.mul
      (Finset.measurable_sum _ fun j _ ↦ ?_)) ?_
  · by_cases h : (m + 2, j) = k₀
    · simp [h]
    · simp only [dite_eq_right_of_eq_false (eq_false h)]
      exact (continuous_clampUnit.measurable.comp
        ((measurable_pi_apply (⟨(m + 2, j), h⟩ : ↥({k₀}ᶜ : Set (ℕ × ℕ)))).comp
          measurable_fst)).mul
        ((continuous_nodalHat (m + 2) j).measurable.comp measurable_snd)
  · rw [tendsto_pi_nhds]
    rintro ⟨η, x⟩
    refine (summable_levelTermWith (fun M j ↦ ?_) x).hasSum.tendsto_sum_nat
    split_ifs
    · norm_num
    · exact abs_clampUnit_le_one _

private lemma nodalSeries_sub_without (m₀ j₀ : ℕ) (hj₀ : j₀ < 2 ^ (m₀ + 2) + 1)
    (ω : (ℕ × ℕ) → ℝ) (x : ℝ) :
    nodalSeries ω x =
      ((m₀ : ℝ) + 1)⁻¹ ^ 2 * clampUnit (ω (m₀ + 2, j₀)) * nodalHat (m₀ + 2) j₀ x +
        nodalSeriesWithout (m₀ + 2, j₀) (({(m₀ + 2, j₀)}ᶜ : Set (ℕ × ℕ)).domRestrict ω) x := by
  have hsub : nodalSeries ω x -
      nodalSeriesWithout (m₀ + 2, j₀) (({(m₀ + 2, j₀)}ᶜ : Set (ℕ × ℕ)).domRestrict ω) x =
      ((m₀ : ℝ) + 1)⁻¹ ^ 2 * clampUnit (ω (m₀ + 2, j₀)) * nodalHat (m₀ + 2) j₀ x := by
    let k₀ : ℕ × ℕ := (m₀ + 2, j₀)
    have hsum₁ := summable_levelTermWith (fun M j ↦ abs_clampUnit_le_one (ω (M, j))) x
    have hsum₂ := summable_levelTermWith (coeff := fun M j ↦
      if h : (M, j) = k₀ then 0 else clampUnit ((({k₀}ᶜ : Set (ℕ × ℕ)).domRestrict ω) ⟨(M, j), h⟩))
      (fun M j ↦ by split_ifs <;> [norm_num; exact abs_clampUnit_le_one _]) x
    rw [nodalSeries, nodalSeriesWithout, ← hsum₁.tsum_sub hsum₂]
    refine (tsum_eq_single m₀ fun m hm ↦ ?_).trans ?_
    · have hterm_eq : levelTermWith m (fun M j ↦ clampUnit (ω (M, j))) x =
          levelTermWith m (fun M j ↦ if h : (M, j) = k₀ then 0
            else clampUnit ((({k₀}ᶜ : Set (ℕ × ℕ)).domRestrict ω) ⟨(M, j), h⟩)) x := by
        simp only [levelTermWith]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hne : (m + 2, j) ≠ k₀ := fun h ↦ hm (by injection h with h1 _; omega)
        simp [hne, Set.domRestrict_apply]
      rw [hterm_eq, sub_self]
    · simp only [levelTermWith, ← mul_sub, ← Finset.sum_sub_distrib]
      have hsingle : ∑ j ∈ Finset.range (2 ^ (m₀ + 2) + 1),
          (clampUnit (ω (m₀ + 2, j)) * nodalHat (m₀ + 2) j x -
            (if h : (m₀ + 2, j) = k₀ then 0
              else clampUnit ((({k₀}ᶜ : Set (ℕ × ℕ)).domRestrict ω) ⟨(m₀ + 2, j), h⟩)) *
              nodalHat (m₀ + 2) j x) =
          clampUnit (ω k₀) * nodalHat (m₀ + 2) j₀ x := by
        refine (Finset.sum_eq_single j₀ (fun j _ hj ↦ ?_) fun hnot ↦
            False.elim (hnot (Finset.mem_range.mpr hj₀))).trans ?_
        · have hne : (m₀ + 2, j) ≠ k₀ := fun h ↦ hj (by injection h)
          simp [hne, Set.domRestrict_apply]
        · simp [k₀]
      rw [hsingle, mul_assoc]
  linarith

private lemma lintegral_Ioi_max_rpow_le {δ t : ℝ} (hδ : 0 < δ) (ht : 1 < t) :
    ∫⁻ u : ℝ, ENNReal.ofReal ((max δ |u|) ^ (-t)) ∂volume ≤
      ENNReal.ofReal (2 * (t / (t - 1)) * δ ^ (1 - t)) := by
  let f : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal ((max δ |u|) ^ (-t))
  have hf_meas : Measurable f :=
    ENNReal.measurable_ofReal.comp ((continuous_const.max continuous_abs).measurable.pow_const (-t))
  have hsplit : ∫⁻ u : ℝ, f u ∂volume =
      (∫⁻ u in Set.Iic (0 : ℝ), f u ∂volume) + ∫⁻ u in Set.Ioi (0 : ℝ), f u ∂volume := by
    rw [← lintegral_add_compl f measurableSet_Iic, Set.compl_Iic]
  have hleft : ∫⁻ u in Set.Iic (0 : ℝ), f u ∂volume = ∫⁻ u in Set.Ioi (0 : ℝ), f u ∂volume := by
    have hIio : ∫⁻ u in Set.Iic (0 : ℝ), f u ∂volume = ∫⁻ u in Set.Iio (0 : ℝ), f u ∂volume := by
      have hIic : Set.Iic (0 : ℝ) = Set.Iio (0 : ℝ) ∪ {0} := by ext u; simp [le_iff_lt_or_eq]
      have hdisj : Disjoint (Set.Iio (0 : ℝ)) {0} :=
        Set.disjoint_singleton_right.mpr (by simp)
      have h0 : ∫⁻ u in ({0} : Set ℝ), f u ∂volume = 0 :=
        setLIntegral_measure_zero _ _ Real.volume_singleton
      rw [hIic, lintegral_union (measurableSet_singleton 0) hdisj, h0, add_zero]
    rw [hIio]
    have hneg_map : Measure.map Neg.neg (volume : Measure ℝ) = volume := Measure.map_neg_eq_self _
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext u; simp
    conv_rhs =>
      rw [← hneg_map, setLIntegral_map measurableSet_Ioi hf_meas measurable_neg, hpre]
    refine setLIntegral_congr_fun measurableSet_Iio fun u _ ↦ ?_
    simp [f]
  have hIoi_split : ∫⁻ u in Set.Ioi (0 : ℝ), f u ∂volume =
      (∫⁻ u in Set.Ioc 0 δ, f u ∂volume) + ∫⁻ u in Set.Ioi δ, f u ∂volume := by
    have hu : Set.Ioi (0 : ℝ) = Set.Ioc 0 δ ∪ Set.Ioi δ := (Set.Ioc_union_Ioi_eq_Ioi hδ.le).symm
    rw [hu, lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
  have hpart1 : ∫⁻ u in Set.Ioc 0 δ, f u ∂volume = ENNReal.ofReal (δ ^ (1 - t)) := by
    have hcongr : Set.EqOn f (fun _ ↦ ENNReal.ofReal (δ ^ (-t))) (Set.Ioc 0 δ) := by
      intro u ⟨hu0, huδ⟩
      simp only [f, abs_of_pos hu0, max_eq_left huδ]
    rw [setLIntegral_congr_fun measurableSet_Ioc hcongr, setLIntegral_const, Real.volume_Ioc,
      sub_zero, ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _),
      show (1 - t : ℝ) = -t + 1 by ring, Real.rpow_add hδ, Real.rpow_one]
  have hpart2 : ∫⁻ u in Set.Ioi δ, f u ∂volume = ENNReal.ofReal ((t - 1)⁻¹ * δ ^ (1 - t)) := by
    have hcongr : Set.EqOn f (fun u ↦ ENNReal.ofReal (u ^ (-t))) (Set.Ioi δ) := by
      intro u hu
      have hu0 : 0 < u := hδ.trans hu
      simp only [f, abs_of_pos hu0, max_eq_right hu.le]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
    have hint : IntegrableOn (fun u : ℝ ↦ u ^ (-t)) (Set.Ioi δ) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hδ
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi δ)] fun u : ℝ ↦ u ^ (-t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact Real.rpow_nonneg (hδ.trans hu).le _
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      integral_Ioi_rpow_of_lt (by linarith) hδ]
    congr 1
    have hneg_eq : (-t + 1 : ℝ) = -(t - 1) := by ring
    rw [show (1 - t : ℝ) = -t + 1 by ring, hneg_eq, div_neg, neg_div, neg_neg,
      inv_mul_eq_div]
  rw [hsplit, hleft, ← two_mul, hIoi_split, hpart1, hpart2,
    ← ENNReal.ofReal_add (Real.rpow_nonneg hδ.le _) (mul_nonneg (by positivity)
      (Real.rpow_nonneg hδ.le _)),
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
  refine ENNReal.ofReal_le_ofReal ?_
  have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht.ne'
  have hid : δ ^ (1 - t) + (t - 1)⁻¹ * δ ^ (1 - t) = (t / (t - 1)) * δ ^ (1 - t) := by
    field_simp [ht1]
    ring
  linarith [hid]

private lemma lintegral_unitIntervalSymmProb_max_le {δ c R t : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (ht : 1 < t) :
    ∫⁻ z : ℝ, ENNReal.ofReal ((max δ |c * clampUnit z + R|) ^ (-t)) ∂unitIntervalSymmProb ≤
      ENNReal.ofReal (c⁻¹ * (t / (t - 1)) * δ ^ (1 - t)) := by
  have hrestrict_le :
      ∫⁻ z : ℝ, ENNReal.ofReal ((max δ |c * clampUnit z + R|) ^ (-t)) ∂unitIntervalSymmProb ≤
        (2⁻¹ : ℝ≥0∞) * ∫⁻ z : ℝ, ENNReal.ofReal ((max δ |c * z + R|) ^ (-t)) ∂volume := by
    rw [unitIntervalSymmProb, lintegral_smul_measure]
    refine mul_le_mul_right ?_ _
    have hcongr : ∫⁻ z in Set.Icc (-1 : ℝ) 1,
          ENNReal.ofReal ((max δ |c * clampUnit z + R|) ^ (-t)) ∂volume =
        ∫⁻ z in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal ((max δ |c * z + R|) ^ (-t)) ∂volume := by
      refine setLIntegral_congr_fun measurableSet_Icc fun z hz ↦ ?_
      rw [clampUnit_eq_self hz]
    rw [hcongr]
    exact setLIntegral_le_lintegral _ _
  let g : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal ((max δ |u|) ^ (-t))
  have hg_meas : Measurable g :=
    ENNReal.measurable_ofReal.comp ((continuous_const.max continuous_abs).measurable.pow_const (-t))
  have hshift : ∫⁻ z : ℝ, ENNReal.ofReal ((max δ |c * z + R|) ^ (-t)) ∂volume =
      ∫⁻ z : ℝ, ENNReal.ofReal ((max δ |c * z|) ^ (-t)) ∂volume := by
    let h : ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ((max δ |c * z|) ^ (-t))
    have hh_meas : Measurable h := hg_meas.comp (measurable_const_mul c)
    have hmap : Measure.map (fun z : ℝ ↦ z + R / c) volume = volume :=
      map_add_right_eq_self volume (R / c)
    have heq : (∫⁻ z : ℝ, ENNReal.ofReal ((max δ |c * z + R|) ^ (-t)) ∂volume) =
        ∫⁻ z : ℝ, h (z + R / c) ∂volume := by
      refine lintegral_congr fun z ↦ ?_
      have hmul : c * (z + R / c) = c * z + R := by field_simp [hc.ne']
      dsimp only [h]
      rw [hmul]
    rw [heq, ← lintegral_map hh_meas (measurable_add_const _), hmap]
  have hscale : ∫⁻ z : ℝ, ENNReal.ofReal ((max δ |c * z|) ^ (-t)) ∂volume =
      ENNReal.ofReal c⁻¹ * ∫⁻ u : ℝ, g u ∂volume := by
    have hmap := Real.map_volume_mul_left hc.ne'
    have hmeas : Measurable (fun z : ℝ ↦ c * z) := measurable_const_mul c
    calc ∫⁻ z : ℝ, g (c * z) ∂volume
        = ∫⁻ u : ℝ, g u ∂(Measure.map (c * ·) volume) := (lintegral_map hg_meas hmeas).symm
      _ = ENNReal.ofReal c⁻¹ * ∫⁻ u : ℝ, g u ∂volume := by
          rw [hmap, lintegral_smul_measure, abs_of_pos (inv_pos.mpr hc), smul_eq_mul]
  calc ∫⁻ z : ℝ, ENNReal.ofReal ((max δ |c * clampUnit z + R|) ^ (-t)) ∂unitIntervalSymmProb
      ≤ (2⁻¹ : ℝ≥0∞) * (ENNReal.ofReal c⁻¹ * ∫⁻ u : ℝ, g u ∂volume) :=
        hrestrict_le.trans_eq (by rw [hshift, hscale])
    _ ≤ (2⁻¹ : ℝ≥0∞) * (ENNReal.ofReal c⁻¹ * ENNReal.ofReal (2 * (t / (t - 1)) * δ ^ (1 - t))) :=
        mul_le_mul_right (mul_le_mul_right (lintegral_Ioi_max_rpow_le hδ ht) _) _
    _ = ENNReal.ofReal (c⁻¹ * (t / (t - 1)) * δ ^ (1 - t)) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
        have h2inv : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
          rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
        rw [h2inv, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

private lemma exists_dyadic_separation {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hxy : x ≠ y) :
    ∃ m₀ j₀ : ℕ, j₀ < 2 ^ (m₀ + 2) + 1 ∧
      |x - y| ≤ (2 : ℝ) ^ (-(m₀ : ℝ)) ∧
      (1 / 2 : ℝ) ≤ nodalHat (m₀ + 2) j₀ x - nodalHat (m₀ + 2) j₀ y := by
  have hδ_pos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  have hδ_le1 : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have hex : ∃ m : ℕ, 2 ≤ (2 : ℝ) ^ (m + 2) * |x - y| := by
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / |x - y|)
    refine ⟨m, ?_⟩
    have hm1 : 2 < (m : ℝ) * |x - y| := (div_lt_iff₀ hδ_pos).mp hm
    have hm2 : (m : ℝ) ≤ (2 : ℝ) ^ (m + 2) := by
      have h1 : m ≤ 2 ^ (m + 2) := (Nat.lt_two_pow_self (n := m)).le.trans
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact_mod_cast h1
    nlinarith [hδ_pos]
  classical
  let m₀ := Nat.find hex
  have hm₀_spec : 2 ≤ (2 : ℝ) ^ (m₀ + 2) * |x - y| := Nat.find_spec hex
  have hδ_le_pow : |x - y| ≤ (2 : ℝ) ^ (-(m₀ : ℝ)) := by
    by_cases hm₀ : m₀ = 0
    · simpa [hm₀] using hδ_le1
    · have hprev : ¬ 2 ≤ (2 : ℝ) ^ ((m₀ - 1) + 2) * |x - y| := Nat.find_min hex (Nat.pred_lt hm₀)
      rw [not_le] at hprev
      have hexp : (m₀ - 1) + 2 = m₀ + 1 := by omega
      rw [hexp] at hprev
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (m₀ + 1) := by positivity
      have hlt : |x - y| < 2 / (2 : ℝ) ^ (m₀ + 1) := (lt_div_iff₀' hpow_pos).mpr hprev
      have heq : 2 / (2 : ℝ) ^ (m₀ + 1) = (2 : ℝ) ^ (-(m₀ : ℝ)) := by
        rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, pow_succ']
        field_simp
      exact (hlt.trans_eq heq).le
  let j₀ : ℕ := Int.toNat ⌊(2 : ℝ) ^ (m₀ + 2) * x + 1 / 2⌋
  have hj₀_nonneg : 0 ≤ ⌊(2 : ℝ) ^ (m₀ + 2) * x + 1 / 2⌋ :=
    Int.floor_nonneg.mpr (by positivity [hx.1])
  have hj₀_cast : (j₀ : ℝ) = (⌊(2 : ℝ) ^ (m₀ + 2) * x + 1 / 2⌋ : ℝ) := by
    dsimp only [j₀]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hj₀_nonneg]
  have hj₀_le : j₀ < 2 ^ (m₀ + 2) + 1 := by
    have hlt_floor : ⌊(2 : ℝ) ^ (m₀ + 2) * x + 1 / 2⌋ < (2 ^ (m₀ + 2) + 1 : ℕ) := by
      rw [Int.floor_lt]
      push_cast
      have : (2 : ℝ) ^ (m₀ + 2) * x ≤ (2 : ℝ) ^ (m₀ + 2) :=
        mul_le_of_le_one_right (by positivity) hx.2
      linarith
    exact (Int.toNat_lt hj₀_nonneg).mpr hlt_floor
  have hfloor_lo : (j₀ : ℝ) ≤ (2 : ℝ) ^ (m₀ + 2) * x + 1 / 2 := by
    rw [hj₀_cast]
    exact Int.floor_le _
  have hfloor_hi : (2 : ℝ) ^ (m₀ + 2) * x + 1 / 2 < (j₀ : ℝ) + 1 := by
    rw [hj₀_cast]
    exact Int.lt_floor_add_one _
  have hclose : |(2 : ℝ) ^ (m₀ + 2) * x - (j₀ : ℝ)| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hhat_x : 1 / 2 ≤ nodalHat (m₀ + 2) j₀ x := by
    rw [nodalHat]
    exact le_max_of_le_right (by linarith)
  have hfar : 3 / 2 ≤ |(2 : ℝ) ^ (m₀ + 2) * y - (j₀ : ℝ)| := by
    have htri : |(2 : ℝ) ^ (m₀ + 2) * y - (2 : ℝ) ^ (m₀ + 2) * x| ≤
        |(2 : ℝ) ^ (m₀ + 2) * y - (j₀ : ℝ)| + |(2 : ℝ) ^ (m₀ + 2) * x - (j₀ : ℝ)| := by
      have heq : (2 : ℝ) ^ (m₀ + 2) * y - (2 : ℝ) ^ (m₀ + 2) * x =
          ((2 : ℝ) ^ (m₀ + 2) * y - (j₀ : ℝ)) - ((2 : ℝ) ^ (m₀ + 2) * x - (j₀ : ℝ)) := by ring
      rw [heq]
      exact abs_sub _ _
    have hdiff : |(2 : ℝ) ^ (m₀ + 2) * y - (2 : ℝ) ^ (m₀ + 2) * x| =
        (2 : ℝ) ^ (m₀ + 2) * |x - y| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity), abs_sub_comm]
    linarith
  have hhat_y : nodalHat (m₀ + 2) j₀ y = 0 := by
    rw [nodalHat, max_eq_left (by linarith)]
  refine ⟨m₀, j₀, hj₀_le, hδ_le_pow, ?_⟩
  rw [hhat_y, sub_zero]
  exact hhat_x

private lemma expectation_graph_edist_rpow_le {u t : ℝ} (ht : 1 < t)
    (htu : t < u + 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {x y : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 → x ≠ y →
        ∫⁻ ω : (ℕ × ℕ) → ℝ,
            edist (x, nodalSeries ω x) (y, nodalSeries ω y) ^ (-t) ∂nodalSeriesProb ≤
          ENNReal.ofReal C * edist x y ^ (-u) := by
  let ε : ℝ := u + 1 - t
  have hε : 0 < ε := by linarith
  let r : ℝ := (2 : ℝ) ^ (-ε)
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hε)
  have hsum_poly : Summable (fun m : ℕ ↦ ((m : ℝ) + 1) ^ 2 * r ^ m) := by
    have hnorm : ‖r‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos hr_pos]
      exact hr_lt
    have hraw := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 hnorm
    have hshift := (summable_nat_add_iff 1).mpr hraw
    refine (hshift.mul_left r⁻¹).congr fun n ↦ ?_
    have hpow : r ^ (n + 1) = r * r ^ n := by ring
    push_cast
    rw [hpow]
    field_simp [hr_pos.ne']
  let B : ℝ := ∑' m : ℕ, ((m : ℝ) + 1) ^ 2 * r ^ m
  let C : ℝ := 2 * (t / (t - 1)) * B
  have hB_nonneg : 0 ≤ B := tsum_nonneg fun m ↦ by positivity
  have hC_nonneg : 0 ≤ C := mul_nonneg (mul_nonneg zero_le_two (by positivity)) hB_nonneg
  refine ⟨C, hC_nonneg, fun {x y} hx hy hxy ↦ ?_⟩
  obtain ⟨m₀, j₀, hj₀_lt, hδ_pow, hhat_diff⟩ := exists_dyadic_separation hx hy hxy
  let k₀ : ℕ × ℕ := (m₀ + 2, j₀)
  let S : Set (ℕ × ℕ) := {k₀}
  let T : Set (ℕ × ℕ) := {k₀}ᶜ
  have hST : Disjoint S T := disjoint_compl_right
  set δ := |x - y|
  have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hxy)
  let a := ((m₀ : ℝ) + 1)⁻¹ ^ 2 * (nodalHat (m₀ + 2) j₀ x - nodalHat (m₀ + 2) j₀ y)
  have ha_ge : 2⁻¹ * ((m₀ : ℝ) + 1)⁻¹ ^ 2 ≤ a := by
    have h := mul_le_mul_of_nonneg_left hhat_diff (by positivity : 0 ≤ ((m₀ : ℝ) + 1)⁻¹ ^ 2)
    simpa only [a, one_div, mul_comm] using h
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ha_ge
  have : IsProbabilityMeasure unitIntervalSymmProb := isProbabilityMeasure_unitIntervalSymmProb
  have : IsProbabilityMeasure (Measure.infinitePi fun _ : S ↦ unitIntervalSymmProb) :=
    inferInstance
  have : IsProbabilityMeasure (Measure.infinitePi fun _ : T ↦ unitIntervalSymmProb) :=
    inferInstance
  let φ : ((ℕ × ℕ) → ℝ) → (S → ℝ) × (T → ℝ) := fun ω ↦ (S.domRestrict ω, T.domRestrict ω)
  have hφ_meas : Measurable φ := (Set.measurable_restrict S).prodMk (Set.measurable_restrict T)
  let Φ_rpow : ℝ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal ((max δ |w|) ^ (-t))
  have hΦ_cont : Continuous Φ_rpow := by
    refine ENNReal.continuous_ofReal.comp ?_
    refine Continuous.rpow_const (continuous_const.max continuous_abs) fun w ↦ Or.inl ?_
    exact (hδ_pos.trans_le (le_max_left _ _)).ne'
  let F : (S → ℝ) × (T → ℝ) → ℝ≥0∞ := fun q ↦
    Φ_rpow (a * clampUnit (q.1 ⟨k₀, rfl⟩) +
      (nodalSeriesWithout k₀ q.2 x - nodalSeriesWithout k₀ q.2 y))
  have hF_meas : Measurable F := by
    refine hΦ_cont.measurable.comp ?_
    have h1 : Measurable fun q : (S → ℝ) × (T → ℝ) ↦ a * clampUnit (q.1 ⟨k₀, rfl⟩) :=
      measurable_const.mul (continuous_clampUnit.measurable.comp
        ((measurable_pi_apply (⟨k₀, rfl⟩ : S)).comp measurable_fst))
    have h2 : Measurable fun q : (S → ℝ) × (T → ℝ) ↦
        nodalSeriesWithout k₀ q.2 x - nodalSeriesWithout k₀ q.2 y :=
      ((measurable_nodalSeriesWithout k₀).comp (measurable_snd.prodMk measurable_const)).sub
        ((measurable_nodalSeriesWithout k₀).comp (measurable_snd.prodMk measurable_const))
    exact h1.add h2
  have hcongr_ω : ∀ ω : (ℕ × ℕ) → ℝ,
      edist (x, nodalSeries ω x) (y, nodalSeries ω y) ^ (-t) = F (φ ω) := by
    intro ω
    have hmax_pos : 0 < max δ |nodalSeries ω x - nodalSeries ω y| :=
      hδ_pos.trans_le (le_max_left _ _)
    have hed : edist (x, nodalSeries ω x) (y, nodalSeries ω y) =
        ENNReal.ofReal (max δ |nodalSeries ω x - nodalSeries ω y|) := by
      rw [Prod.edist_eq, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
        ← ENNReal.ofReal_max]
    have hsub : nodalSeries ω x - nodalSeries ω y =
        a * clampUnit (ω k₀) +
          (nodalSeriesWithout k₀ (T.domRestrict ω) x -
            nodalSeriesWithout k₀ (T.domRestrict ω) y) := by
      have hx_s := nodalSeries_sub_without m₀ j₀ hj₀_lt ω x
      have hy_s := nodalSeries_sub_without m₀ j₀ hj₀_lt ω y
      simp only [a, k₀, T]
      rw [hx_s, hy_s]
      ring
    rw [hed, ENNReal.ofReal_rpow_of_pos hmax_pos, hsub]
    rfl
  simp_rw [hcongr_ω]
  have hmap_prod : (nodalSeriesProb.map φ) =
      (Measure.infinitePi fun _ : S ↦ unitIntervalSymmProb).prod
        (Measure.infinitePi fun _ : T ↦ unitIntervalSymmProb) :=
    TauCeti.Probability.infinitePi_map_pair_domRestrict (fun _ ↦ unitIntervalSymmProb) hST
  have hlint_swap : ∫⁻ ω, F (φ ω) ∂nodalSeriesProb =
      ∫⁻ η : T → ℝ,
        (∫⁻ ξ : S → ℝ, F (ξ, η) ∂(Measure.infinitePi fun _ : S ↦ unitIntervalSymmProb))
        ∂(Measure.infinitePi fun _ : T ↦ unitIntervalSymmProb) := by
    rw [← lintegral_map hF_meas hφ_meas, hmap_prod, lintegral_prod_symm _ hF_meas.aemeasurable]
  rw [hlint_swap]
  have hinner : ∀ η : T → ℝ,
      (∫⁻ ξ : S → ℝ, F (ξ, η) ∂(Measure.infinitePi fun _ : S ↦ unitIntervalSymmProb)) ≤
        ENNReal.ofReal (a⁻¹ * (t / (t - 1)) * δ ^ (1 - t)) := by
    intro η
    let R := nodalSeriesWithout k₀ η x - nodalSeriesWithout k₀ η y
    let eval0 : (S → ℝ) → ℝ := fun ξ ↦ ξ ⟨k₀, rfl⟩
    have hmap_eval : (Measure.infinitePi fun _ : S ↦ unitIntervalSymmProb).map eval0 =
        unitIntervalSymmProb :=
      Measure.infinitePi_map_eval (fun _ : S ↦ unitIntervalSymmProb) ⟨k₀, rfl⟩
    have hinner_meas : Measurable fun z : ℝ ↦
        ENNReal.ofReal ((max δ |a * clampUnit z + R|) ^ (-t)) :=
      hΦ_cont.measurable.comp ((measurable_const.mul continuous_clampUnit.measurable).add
        measurable_const)
    have heq : (∫⁻ ξ : S → ℝ, F (ξ, η) ∂(Measure.infinitePi fun _ : S ↦ unitIntervalSymmProb)) =
        ∫⁻ z : ℝ, ENNReal.ofReal ((max δ |a * clampUnit z + R|) ^ (-t))
          ∂unitIntervalSymmProb := by
      calc (∫⁻ ξ : S → ℝ, F (ξ, η) ∂(Measure.infinitePi fun _ : S ↦ unitIntervalSymmProb))
          = ∫⁻ z : ℝ, ENNReal.ofReal ((max δ |a * clampUnit z + R|) ^ (-t))
              ∂((Measure.infinitePi fun _ : S ↦ unitIntervalSymmProb).map eval0) :=
            (lintegral_map hinner_meas (measurable_pi_apply (⟨k₀, rfl⟩ : S))).symm
        _ = ∫⁻ z : ℝ, ENNReal.ofReal ((max δ |a * clampUnit z + R|) ^ (-t))
              ∂unitIntervalSymmProb := by rw [hmap_eval]
    rw [heq]
    exact lintegral_unitIntervalSymmProb_max_le hδ_pos ha_pos ht
  calc ∫⁻ η : T → ℝ,
          (∫⁻ ξ : S → ℝ, F (ξ, η) ∂(Measure.infinitePi fun _ : S ↦ unitIntervalSymmProb))
          ∂(Measure.infinitePi fun _ : T ↦ unitIntervalSymmProb)
      ≤ ∫⁻ _η : T → ℝ, ENNReal.ofReal (a⁻¹ * (t / (t - 1)) * δ ^ (1 - t))
          ∂(Measure.infinitePi fun _ : T ↦ unitIntervalSymmProb) := lintegral_mono hinner
    _ = ENNReal.ofReal (a⁻¹ * (t / (t - 1)) * δ ^ (1 - t)) := by
        simp only [lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (C * δ ^ (-u)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have ha_inv : a⁻¹ ≤ 2 * ((m₀ : ℝ) + 1) ^ 2 := by
          have hpos_m : (0 : ℝ) < 2⁻¹ * ((m₀ : ℝ) + 1)⁻¹ ^ 2 := by positivity
          have hinv := inv_anti₀ hpos_m ha_ge
          calc a⁻¹ ≤ (2⁻¹ * ((m₀ : ℝ) + 1)⁻¹ ^ 2)⁻¹ := hinv
            _ = 2 * ((m₀ : ℝ) + 1) ^ 2 := by field_simp
        have hδ_eps : δ ^ ε ≤ r ^ m₀ := by
          have h2m : ((2 : ℝ) ^ (-(m₀ : ℝ))) ^ ε = r ^ m₀ := by
            rw [← Real.rpow_mul zero_le_two, show -(m₀ : ℝ) * ε = (-ε) * (m₀ : ℝ) by ring,
              Real.rpow_mul zero_le_two, Real.rpow_natCast]
          exact h2m ▸ Real.rpow_le_rpow hδ_pos.le hδ_pow hε.le
        have hm₀_B : ((m₀ : ℝ) + 1) ^ 2 * δ ^ ε ≤ B := by
          calc ((m₀ : ℝ) + 1) ^ 2 * δ ^ ε
              ≤ ((m₀ : ℝ) + 1) ^ 2 * r ^ m₀ :=
                mul_le_mul_of_nonneg_left hδ_eps (by positivity)
            _ ≤ B := hsum_poly.le_tsum m₀ fun m _ ↦ by positivity
        have hδ_pow_eq : δ ^ (1 - t) = δ ^ ε * δ ^ (-u) := by
          rw [← Real.rpow_add hδ_pos]
          congr 1
          simp only [ε]
          ring
        calc a⁻¹ * (t / (t - 1)) * δ ^ (1 - t)
            ≤ (2 * ((m₀ : ℝ) + 1) ^ 2) * (t / (t - 1)) * (δ ^ ε * δ ^ (-u)) := by
              rw [hδ_pow_eq]
              gcongr
          _ = 2 * (t / (t - 1)) * (((m₀ : ℝ) + 1) ^ 2 * δ ^ ε) * δ ^ (-u) := by ring
          _ ≤ 2 * (t / (t - 1)) * B * δ ^ (-u) := by gcongr
    _ = ENNReal.ofReal C * edist x y ^ (-u) := by
        rw [ENNReal.ofReal_mul hC_nonneg, edist_dist, Real.dist_eq,
          ← ENNReal.ofReal_rpow_of_pos hδ_pos]

private lemma exists_continuous_dimH_graphOn_eq_add_one_of_subset_Icc {L : Set ℝ}
    (hL_sub : L ⊆ Set.Icc (0 : ℝ) 1) (hL : IsCompact L) (hd : 0 < dimH L) :
    ∃ f : C(ℝ, ℝ), dimH (Set.graphOn (f : ℝ → ℝ) L) = dimH L + 1 := by
  have hd_ne_top : dimH L ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((dimH_mono (subset_univ L)).trans_eq Real.dimH_univ)
  set d : ℝ := (dimH L).toReal
  have hd_pos : 0 < d := ENNReal.toReal_pos hd.ne' hd_ne_top
  have hd_ofReal : ENNReal.ofReal d = dimH L := ENNReal.ofReal_toReal hd_ne_top
  let e₁ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
  let e₁Inv : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ v 0
  have he₁_iso : Isometry e₁ := Isometry.of_dist_eq fun a b ↦ by
    rw [EuclideanSpace.dist_eq]
    simp [e₁, Real.sqrt_sq_eq_abs, Real.dist_eq]
  have he₁Inv_iso : Isometry e₁Inv := Isometry.of_dist_eq fun u v ↦ by
    rw [EuclideanSpace.dist_eq]
    simp [e₁Inv, Real.sqrt_sq_eq_abs, Real.dist_eq]
  have he₁_analytic : AnalyticSet (e₁ '' L) :=
    (hL.image he₁_iso.continuous).isClosed.analyticSet
  have he₁_dimH : dimH (e₁ '' L) = dimH L := he₁_iso.dimH_image L
  have hω_for_k : ∀ k : ℕ, ∃ (μ : Measure ℝ), IsFiniteMeasure μ ∧ μ Lᶜ = 0 ∧ 0 < μ L ∧
      ∀ᵐ ω ∂nodalSeriesProb,
        rieszEnergy (1 + d * (1 - 1 / ((k : ℝ) + 2)))
          (μ.map (fun x ↦ (x, nodalSeries ω x))) < ⊤ := by
    intro k
    let u : ℝ := d * (1 - 1 / (2 * ((k : ℝ) + 2)))
    let t : ℝ := 1 + d * (1 - 1 / ((k : ℝ) + 2))
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := le_add_of_nonneg_left (Nat.cast_nonneg k)
    have hu_pos : 0 < u :=
      mul_pos hd_pos (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith)))
    have hu_lt : u < d := by
      have : 0 < 1 / (2 * ((k : ℝ) + 2)) := one_div_pos.mpr (by positivity)
      nlinarith
    have ht_gt : 1 < t := by
      have hpos : 0 < 1 - 1 / ((k : ℝ) + 2) :=
        sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
      linarith [mul_pos hd_pos hpos]
    have htu : t < u + 1 := by
      have hdiff : 1 / (2 * ((k : ℝ) + 2)) < 1 / ((k : ℝ) + 2) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      have : d * (1 - 1 / ((k : ℝ) + 2)) < d * (1 - 1 / (2 * ((k : ℝ) + 2))) :=
        mul_lt_mul_of_pos_left (by linarith) hd_pos
      linarith
    have hlt_dim : ENNReal.ofReal u < dimH (e₁ '' L) := by
      rw [he₁_dimH, ← hd_ofReal]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu_pos.le).mpr hu_lt
    obtain ⟨ν, hν_fin, hν_c, hν_pos, hν_energy⟩ :=
      exists_measure_rieszEnergy_lt_top_of_analyticSet_of_lt_dimH hu_pos.le he₁_analytic hlt_dim
    let μ : Measure ℝ := ν.map e₁Inv
    have hμ_fin : IsFiniteMeasure μ := Measure.isFiniteMeasure_map ν e₁Inv
    have hμ_c : μ Lᶜ = 0 := by
      rw [Measure.map_apply he₁Inv_iso.continuous.measurable hL.isClosed.measurableSet.compl]
      refine measure_mono_null (fun v hv ↦ ?_) hν_c
      rintro ⟨x, hxL, rfl⟩
      exact hv hxL
    have hμ_pos : 0 < μ L := by
      rw [Measure.map_apply he₁Inv_iso.continuous.measurable hL.isClosed.measurableSet]
      refine hν_pos.trans_le (measure_mono ?_)
      rintro _ ⟨x, hxL, rfl⟩
      exact hxL
    have hμ_energy : rieszEnergy u μ < ⊤ := by
      rw [rieszEnergy_map_isometry u he₁Inv_iso.continuous.measurable he₁Inv_iso ν]
      exact hν_energy
    have : NullSingletonClass μ := nullSingletonClass_of_rieszEnergy_lt_top hu_pos hμ_energy
    obtain ⟨C, hC_nonneg, hC_exp⟩ := expectation_graph_edist_rpow_le ht_gt htu
    have : IsProbabilityMeasure nodalSeriesProb := isProbabilityMeasure_nodalSeriesProb
    let G : ((ℕ × ℕ) → ℝ) → (ℝ × ℝ) → ℝ≥0∞ := fun ω p ↦
      edist (p.1, nodalSeries ω p.1) (p.2, nodalSeries ω p.2) ^ (-t)
    have hG_meas : Measurable (Function.uncurry G) := by
      let φ₁ : (((ℕ × ℕ) → ℝ) × (ℝ × ℝ)) → ℝ × ℝ := fun q ↦ (q.2.1, nodalSeries q.1 q.2.1)
      let φ₂ : (((ℕ × ℕ) → ℝ) × (ℝ × ℝ)) → ℝ × ℝ := fun q ↦ (q.2.2, nodalSeries q.1 q.2.2)
      have hφ₁ : Measurable φ₁ := (measurable_fst.comp measurable_snd).prodMk
        (measurable_nodalSeries.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
      have hφ₂ : Measurable φ₂ := (measurable_snd.comp measurable_snd).prodMk
        (measurable_nodalSeries.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
      exact (measurable_edist.comp (hφ₁.prodMk hφ₂)).pow_const (-t)
    have hae_pair : ∀ᵐ p ∂(μ.prod μ),
        p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ p.1 ≠ p.2 := by
      have hae_x : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1 := by
        rw [ae_iff]
        exact measure_mono_null (Set.compl_subset_compl.mpr hL_sub) hμ_c
      have hae1 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 ∈ Set.Icc (0 : ℝ) 1 :=
        Measure.quasiMeasurePreserving_fst.ae hae_x
      have hae2 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.2 ∈ Set.Icc (0 : ℝ) 1 :=
        Measure.quasiMeasurePreserving_snd.ae hae_x
      have hae_ne : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 ≠ p.2 := by
        rw [ae_iff]
        have hdiag_meas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
          measurableSet_eq_fun measurable_fst measurable_snd
        have hset : {p : ℝ × ℝ | ¬ p.1 ≠ p.2} = {p : ℝ × ℝ | p.1 = p.2} := by ext p; simp
        rw [hset, Measure.prod_apply hdiag_meas]
        have hzero : ∀ x : ℝ, μ (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := fun x ↦ by
          have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
          rw [hpre, measure_singleton]
        simp_rw [hzero]
        simp
      exact hae1.and (hae2.and hae_ne)
    have hcongr_ω : ∀ ω : (ℕ × ℕ) → ℝ,
        rieszEnergy t (μ.map (fun x ↦ (x, nodalSeries ω x))) =
          ∫⁻ p : ℝ × ℝ, G ω p ∂(μ.prod μ) := by
      intro ω
      have hφ_meas : Measurable (fun x : ℝ ↦ (x, nodalSeries ω x)) :=
        (continuous_id.prodMk (continuous_nodalSeries ω)).measurable
      have : SFinite (μ.map (fun x : ℝ ↦ (x, nodalSeries ω x))) := inferInstance
      rw [rieszEnergy_eq_lintegral_lintegral]
      have h1 : ∀ a : ℝ × ℝ,
          ∫⁻ b : ℝ × ℝ, edist a b ^ (-t) ∂(μ.map (fun x : ℝ ↦ (x, nodalSeries ω x))) =
            ∫⁻ y : ℝ, edist a (y, nodalSeries ω y) ^ (-t) ∂μ := fun a ↦
        lintegral_map (measurable_edist_right.pow_const (-t)) hφ_meas
      simp_rw [h1]
      have h2_meas : Measurable fun x : ℝ × ℝ ↦
          ∫⁻ y : ℝ, edist x (y, nodalSeries ω y) ^ (-t) ∂μ := by
        refine Measurable.lintegral_prod_right ?_
        exact (measurable_edist.comp (measurable_fst.prodMk
          (hφ_meas.comp measurable_snd))).pow_const (-t)
      rw [lintegral_map h2_meas hφ_meas, lintegral_prod]
      exact (hG_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
    have hint_swap :
        ∫⁻ ω, rieszEnergy t (μ.map (fun x ↦ (x, nodalSeries ω x))) ∂nodalSeriesProb ≤
          ENNReal.ofReal C * rieszEnergy u μ := by
      simp_rw [hcongr_ω]
      rw [lintegral_lintegral_swap hG_meas.aemeasurable, rieszEnergy_eq_lintegral_prod]
      calc ∫⁻ p : ℝ × ℝ, (∫⁻ ω, G ω p ∂nodalSeriesProb) ∂(μ.prod μ)
          ≤ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal C * edist p.1 p.2 ^ (-u) ∂(μ.prod μ) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hae_pair] with p ⟨hp1, hp2, hne⟩
            exact hC_exp hp1 hp2 hne
        _ = ENNReal.ofReal C * ∫⁻ p : ℝ × ℝ, edist p.1 p.2 ^ (-u) ∂(μ.prod μ) :=
            lintegral_const_mul _ (measurable_edist.pow_const (-u))
    have hint_lt :
        ∫⁻ ω, rieszEnergy t (μ.map (fun x ↦ (x, nodalSeries ω x))) ∂nodalSeriesProb < ⊤ :=
      hint_swap.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ_energy)
    have hfn_eq : (fun ω : (ℕ × ℕ) → ℝ ↦
        rieszEnergy t (μ.map (fun x ↦ (x, nodalSeries ω x)))) =
        fun ω ↦ ∫⁻ p : ℝ × ℝ, G ω p ∂(μ.prod μ) := funext hcongr_ω
    refine ⟨μ, hμ_fin, hμ_c, hμ_pos, ae_lt_top' ?_ hint_lt.ne⟩
    exact (hfn_eq ▸ Measurable.lintegral_prod_right hG_meas).aemeasurable
  choose μ hμ_fin hμ_c hμ_pos hae_ω using hω_for_k
  have hae_all : ∀ᵐ ω ∂nodalSeriesProb, ∀ k : ℕ,
      rieszEnergy (1 + d * (1 - 1 / ((k : ℝ) + 2)))
        ((μ k).map (fun x ↦ (x, nodalSeries ω x))) < ⊤ :=
    ae_all_iff.mpr hae_ω
  have : IsProbabilityMeasure nodalSeriesProb := isProbabilityMeasure_nodalSeriesProb
  obtain ⟨ω, hω⟩ := hae_all.exists
  let f : C(ℝ, ℝ) := ⟨nodalSeries ω, continuous_nodalSeries ω⟩
  refine ⟨f, le_antisymm (dimH_graphOn_le_add_one_of_continuousOn hL f.continuous.continuousOn) ?_⟩
  have hlower_k : ∀ k : ℕ,
      ENNReal.ofReal (1 + d * (1 - 1 / ((k : ℝ) + 2))) ≤ dimH (Set.graphOn (f : ℝ → ℝ) L) := by
    intro k
    let φ : ℝ → ℝ × ℝ := fun x ↦ (x, f x)
    have hφ_cont : Continuous φ := continuous_id.prodMk f.continuous
    let ν := (μ k).map φ
    have : IsFiniteMeasure (μ k) := hμ_fin k
    have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map (μ k) φ
    have hν0 : ν Set.univ ≠ 0 := by
      rw [Measure.map_apply hφ_cont.measurable MeasurableSet.univ, Set.preimage_univ]
      exact ((hμ_pos k).trans_le (measure_mono (Set.subset_univ L))).ne'
    have hGraph_comp : IsCompact (Set.graphOn (f : ℝ → ℝ) L) := hL.image hφ_cont
    have hνc : ν (Set.graphOn (f : ℝ → ℝ) L)ᶜ = 0 := by
      rw [Measure.map_apply hφ_cont.measurable hGraph_comp.isClosed.measurableSet.compl]
      refine measure_mono_null (fun x hx ↦ ?_) (hμ_c k)
      intro hmem
      exact hx ⟨x, hmem, rfl⟩
    have hnonneg : 0 ≤ 1 + d * (1 - 1 / ((k : ℝ) + 2)) := by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := le_add_of_nonneg_left (Nat.cast_nonneg k)
      have hpos : 0 < 1 - 1 / ((k : ℝ) + 2) :=
        sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
      linarith [mul_pos hd_pos hpos]
    exact ofReal_le_dimH_of_rieszEnergy_lt_top hnonneg hν0 hνc (hω k)
  have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 + d * (1 - 1 / ((k : ℝ) + 2))))
      atTop (𝓝 (dimH L + 1)) := by
    have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    have hlim : Tendsto (fun k : ℕ ↦ 1 + d * (1 - 1 / ((k : ℝ) + 2))) atTop (𝓝 (d + 1)) := by
      have h : Tendsto (fun k : ℕ ↦ (1 : ℝ) + d * (1 - 1 / ((k : ℝ) + 2)))
          atTop (𝓝 (1 + d * (1 - 0))) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub hinv))
      simpa only [sub_zero, mul_one, add_comm 1 d] using h
    have henn : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 + d * (1 - 1 / ((k : ℝ) + 2))))
        atTop (𝓝 (ENNReal.ofReal (d + 1))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
    rwa [ENNReal.ofReal_add hd_pos.le zero_le_one, ENNReal.ofReal_one, hd_ofReal] at henn
  exact le_of_tendsto htend (Eventually.of_forall hlower_k)

/-- **Bayart–Heurteaux Graph Dimension Theorem** (2013, Theorem 3, global continuous form):
for every compact set $L \subset \mathbb{R}$ with $\dim_{\mathrm{H}} L > 0$, there exists a
continuous function $f \in C(\mathbb{R}, \mathbb{R})$ such that
$\dim_{\mathrm{H}} \mathrm{graphOn}(f, L) = \dim_{\mathrm{H}} L + 1$. -/
theorem exists_continuous_dimH_graphOn_eq_add_one_on_real {L : Set ℝ} (hL : IsCompact L)
    (hd : 0 < dimH L) :
    ∃ f : C(ℝ, ℝ), dimH (Set.graphOn (f : ℝ → ℝ) L) = dimH L + 1 := by
  have hL_ne : L.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    rw [hemp, dimH_empty] at hd
    exact lt_irrefl 0 hd
  set a := sInf L
  set b := sSup L
  have hab_le : a ≤ b := csInf_le_csSup hL_ne hL.bddBelow hL.bddAbove
  have hab_lt : a < b := by
    refine lt_of_le_of_ne hab_le fun heq ↦ ?_
    have hsub : L ⊆ {a} := fun x hx ↦ by
      have h1 : a ≤ x := csInf_le hL.bddBelow hx
      have h2 : x ≤ b := le_csSup hL.bddAbove hx
      rw [← heq] at h2
      exact le_antisymm h2 h1
    have h0 : dimH L = 0 := nonpos_iff_eq_zero.mp ((dimH_mono hsub).trans_eq (dimH_singleton a))
    exact hd.ne' h0
  have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
  let φ : ℝ → ℝ := fun x ↦ (x - a) / (b - a)
  let φInv : ℝ → ℝ := fun y ↦ a + (b - a) * y
  have hφ_cont : Continuous φ := (continuous_id.sub continuous_const).div_const _
  have hφ_lip : LipschitzWith ⟨(b - a)⁻¹, by positivity⟩ φ := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    simp only [φ, Real.dist_eq]
    have heq : (x₁ - a) / (b - a) - (x₂ - a) / (b - a) = (b - a)⁻¹ * (x₁ - x₂) := by
      field_simp [hba_pos.ne']
      ring
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hba_pos)]
    rfl
  have hφInv_lip : LipschitzWith ⟨b - a, hba_pos.le⟩ φInv := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    simp only [φInv, Real.dist_eq]
    have heq : a + (b - a) * y₁ - (a + (b - a) * y₂) = (b - a) * (y₁ - y₂) := by ring
    rw [heq, abs_mul, abs_of_pos hba_pos]
    rfl
  let L' : Set ℝ := φ '' L
  have hL'_sub : L' ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨x, hxL, rfl⟩
    have h1 : a ≤ x := csInf_le hL.bddBelow hxL
    have h2 : x ≤ b := le_csSup hL.bddAbove hxL
    exact ⟨div_nonneg (sub_nonneg.mpr h1) hba_pos.le,
      (div_le_one hba_pos).mpr (by linarith)⟩
  have hL'_comp : IsCompact L' := hL.image hφ_cont
  have hL'_back : φInv '' L' = L := by
    ext x
    simp only [L', mem_image, φ, φInv]
    constructor
    · rintro ⟨_, ⟨z, hzL, rfl⟩, rfl⟩
      have h : a + (b - a) * ((z - a) / (b - a)) = z := by field_simp [hba_pos.ne']; ring
      rwa [h]
    · intro hxL
      refine ⟨φ x, ⟨x, hxL, rfl⟩, ?_⟩
      dsimp only [φ]
      field_simp [hba_pos.ne']
      ring
  have hL'_dim : dimH L' = dimH L := by
    refine le_antisymm (hφ_lip.dimH_image_le L) ?_
    calc dimH L = dimH (φInv '' L') := by rw [hL'_back]
      _ ≤ dimH L' := hφInv_lip.dimH_image_le L'
  have hL'_pos : 0 < dimH L' := hL'_dim.symm ▸ hd
  obtain ⟨f', hf'_dim⟩ :=
    exists_continuous_dimH_graphOn_eq_add_one_of_subset_Icc hL'_sub hL'_comp hL'_pos
  let f : C(ℝ, ℝ) := f'.comp ⟨φ, hφ_cont⟩
  let ψ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (φ p.1, p.2)
  let ψInv : ℝ × ℝ → ℝ × ℝ := fun p ↦ (φInv p.1, p.2)
  have hψ_lip : LipschitzWith (max 1 ⟨(b - a)⁻¹, by positivity⟩) ψ := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    simp only [ψ, Prod.dist_eq]
    have h1 : dist (φ p.1) (φ q.1) ≤ (b - a)⁻¹ * dist p.1 q.1 := hφ_lip.dist_le_mul p.1 q.1
    have hmax_nn : 0 ≤ max (dist p.1 q.1) (dist p.2 q.2) := le_max_of_le_left dist_nonneg
    refine max_le ?_ ?_
    · calc dist (φ p.1) (φ q.1)
          ≤ (b - a)⁻¹ * dist p.1 q.1 := h1
        _ ≤ max (1 : ℝ) (b - a)⁻¹ * max (dist p.1 q.1) (dist p.2 q.2) :=
            mul_le_mul (le_max_right _ _) (le_max_left _ _) dist_nonneg (by positivity)
    · calc dist p.2 q.2
          ≤ 1 * max (dist p.1 q.1) (dist p.2 q.2) := by simp
        _ ≤ max (1 : ℝ) (b - a)⁻¹ * max (dist p.1 q.1) (dist p.2 q.2) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hmax_nn
  have hψInv_lip : LipschitzWith (max 1 ⟨b - a, hba_pos.le⟩) ψInv := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    simp only [ψInv, Prod.dist_eq]
    have h1 : dist (φInv p.1) (φInv q.1) ≤ (b - a) * dist p.1 q.1 := hφInv_lip.dist_le_mul p.1 q.1
    have hmax_nn : 0 ≤ max (dist p.1 q.1) (dist p.2 q.2) := le_max_of_le_left dist_nonneg
    refine max_le ?_ ?_
    · calc dist (φInv p.1) (φInv q.1)
          ≤ (b - a) * dist p.1 q.1 := h1
        _ ≤ max (1 : ℝ) (b - a) * max (dist p.1 q.1) (dist p.2 q.2) :=
            mul_le_mul (le_max_right _ _) (le_max_left _ _) dist_nonneg (by positivity)
    · calc dist p.2 q.2
          ≤ 1 * max (dist p.1 q.1) (dist p.2 q.2) := by simp
        _ ≤ max (1 : ℝ) (b - a) * max (dist p.1 q.1) (dist p.2 q.2) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hmax_nn
  have himg : ψ '' Set.graphOn (f : ℝ → ℝ) L = Set.graphOn (f' : ℝ → ℝ) L' := by
    ext p
    simp only [mem_image, Set.graphOn, ψ, L']
    constructor
    · rintro ⟨_, ⟨x, hxL, rfl⟩, rfl⟩
      exact ⟨φ x, ⟨x, hxL, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hxL, rfl⟩, rfl⟩
      exact ⟨(x, f x), ⟨x, hxL, rfl⟩, rfl⟩
  have himg_back : ψInv '' Set.graphOn (f' : ℝ → ℝ) L' = Set.graphOn (f : ℝ → ℝ) L := by
    ext p
    simp only [mem_image, Set.graphOn, ψInv, L']
    constructor
    · rintro ⟨_, ⟨_, ⟨x, hxL, rfl⟩, rfl⟩, rfl⟩
      have h : φInv (φ x) = x := by simp only [φ, φInv]; field_simp [hba_pos.ne']; ring
      exact ⟨x, hxL, by simp [f, h]⟩
    · rintro ⟨x, hxL, rfl⟩
      refine ⟨(φ x, f' (φ x)), ⟨φ x, ⟨x, hxL, rfl⟩, rfl⟩, ?_⟩
      have h : φInv (φ x) = x := by simp only [φ, φInv]; field_simp [hba_pos.ne']; ring
      simp [f, h]
  have hdim_eq : dimH (Set.graphOn (f : ℝ → ℝ) L) = dimH (Set.graphOn (f' : ℝ → ℝ) L') := by
    refine le_antisymm ?_ ?_
    · rw [← himg_back]
      exact hψInv_lip.dimH_image_le _
    · rw [← himg]
      exact hψ_lip.dimH_image_le _
  exact ⟨f, hdim_eq.trans (hf'_dim.trans (by rw [hL'_dim]))⟩

/-- **Bayart–Heurteaux Graph Dimension Theorem** (2013, Theorem 3): for every compact set
$L \subset \mathbb{R}$ with $\dim_{\mathrm{H}} L > 0$, there exists $q \in C(L, \mathbb{R})$
such that $\dim_{\mathrm{H}} G_q(L) = \dim_{\mathrm{H}} L + 1$. -/
theorem exists_continuous_dimH_graphOn_eq_add_one {L : Set ℝ} (hL : IsCompact L)
    (hd : 0 < dimH L) :
    ∃ q : C(L, ℝ), dimH (Set.graphOn (q : L → ℝ) Set.univ) = dimH L + 1 := by
  obtain ⟨f, hf_dim⟩ := exists_continuous_dimH_graphOn_eq_add_one_on_real hL hd
  let q : C(L, ℝ) := f.comp ⟨Subtype.val, continuous_subtype_val⟩
  let embL : L × ℝ → ℝ × ℝ := Prod.map Subtype.val id
  have hemb_iso : Isometry embL := isometry_subtype_coe.prodMap isometry_id
  have himg_eq : embL '' Set.graphOn (q : L → ℝ) Set.univ = Set.graphOn (f : ℝ → ℝ) L := by
    ext p
    simp only [mem_image, Set.graphOn, mem_univ, true_and, embL, q]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨(⟨x, hx⟩, f x), ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  refine ⟨q, ?_⟩
  rw [← hemb_iso.dimH_image, himg_eq]
  exact hf_dim

end BayartHeurteaux

end MeasureTheory
