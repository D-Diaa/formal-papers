/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.MetricSpace.AssouadProjection.Defs

/-!
# Wu's Planar Assouad Projection Hypothesis and Sharpness Witnesses

This module defines the named proposition `Metric.WuPlanarAssouadProjectionHypothesis` formalizing
Meng Wu's planar Assouad projection countability statement (2025, Theorem 1.15): for every nonempty
subset $F \subseteq \mathbb{R}^2$, the exceptional set `Metric.assouadExceptionalSet 1 F` of
$1$-dimensional subspaces $L \in \mathrm{Gr}(1, 2)$ satisfying
$\dim_{\mathrm{A}}(P_L F) < \min(1, \dim_{\mathrm{A}}(F))$ is at most countable, with no
compactness, Borel, or measure-theoretic regularity hypotheses.

Assuming `Metric.WuPlanarAssouadProjectionHypothesis`, we derive unconditional-in-$F$ countability,
zero packing dimension, and zero Hausdorff dimension in $\mathbb{R}^2$
(`Metric.countable_assouadExceptionalSet_fin_two`,
`Metric.packingDim_assouadExceptionalSet_fin_two`,
`Metric.dimH_assouadExceptionalSet_fin_two`), as well as isometric transfer to arbitrary
$2$-dimensional linear subspaces $W \subseteq \mathbb{R}^d$
(`Metric.wu_assouad_projection_countable_subspace`).

We also prove four unconditional theorems under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`): vanishing of `Metric.assouadExceptionalSet 1 F` when $F \subseteq \mathbb{R}^2$
has nonempty interior, the line-interior subsingleton bound in $\mathbb{R}^2$, uncountability upon
relaxing $<$ to $\le$, and uncountability of `Metric.assouadExceptionalSet 2 F` for the planar
unit square in $\mathbb{R}^3$.

## Main definitions

* `Metric.WuPlanarAssouadProjectionHypothesis`: canonical `Prop` statement for Meng Wu's planar
  countability theorem (2025, Theorem 1.15).

## Main results

* `Metric.wuPlanarAssouadProjectionHypothesis_def`,
  `Metric.wuPlanarAssouadProjectionHypothesis_iff`: definitional and logical characterizations of
  `Metric.WuPlanarAssouadProjectionHypothesis`.
* `Metric.countable_assouadExceptionalSet_fin_two`,
  `Metric.packingDim_assouadExceptionalSet_fin_two`,
  `Metric.dimH_assouadExceptionalSet_fin_two`: conditional planar countability and zero packing
  and Hausdorff dimension corollaries.
* `Metric.wu_assouad_projection_countable_subspace`: conditional countability of exceptional
  $1$-dimensional subspaces inside an arbitrary $2$-dimensional subspace $W \subseteq \mathbb{R}^d$.
* `Metric.assouadExceptionalSet_one_fin_two_eq_empty_of_nonempty_interior`,
  `Metric.assouadExceptionalSet_one_fin_two_line_subsingleton`,
  `Metric.not_countable_le_assouadExceptional_fin_two`,
  `Metric.not_countable_assouadExceptionalSet_two_fin_three_square`: unconditional base-case and
  sharpness witnesses under standard Lean axioms.

## References

* M. Wu, *Projection theorems with countably many exceptions and applications to the exact
  overlaps conjecture*, arXiv preprint arXiv:2503.21923 (2025), Theorem 1.15,
  `doi:10.48550/arXiv.2503.21923`.
* J. M. Fraser and T. Orponen, *The Assouad dimensions of projections of planar sets*,
  Proc. London Math. Soc. **114** (2017), 374–398, `doi:10.1112/plms.12012`.
* J. M. Fraser, *Assouad Dimension and Fractal Geometry*, Cambridge University Press (2020),
  `doi:10.1017/9781108778459`.
* P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge University Press
  (1995), `doi:10.1017/CBO9780511623813`.
-/

open Module Set
open scoped ENNReal InnerProductSpace

namespace Metric

/-! ### Wu's Planar Countability Hypothesis and Corollaries -/

/-- **Wu's Planar Assouad Projection Hypothesis** (M. Wu, 2025, Theorem 1.15):
for every nonempty subset $F \subseteq \mathbb{R}^2$, the exceptional set
`Metric.assouadExceptionalSet 1 F` of $1$-dimensional subspaces $L \in \mathrm{Gr}(1, 2)$
satisfying $\dim_{\mathrm{A}}(P_L F) < \min(1, \dim_{\mathrm{A}}(F))$ is at most countable,
without compactness, Borel, or measure-regularity assumptions. -/
@[expose] public def WuPlanarAssouadProjectionHypothesis : Prop :=
  ∀ (F : Set (EuclideanSpace ℝ (Fin 2))), F.Nonempty →
    (Metric.assouadExceptionalSet 1 F).Countable

/-- Definitional unfolding of `Metric.WuPlanarAssouadProjectionHypothesis`. -/
public theorem wuPlanarAssouadProjectionHypothesis_def :
    WuPlanarAssouadProjectionHypothesis =
      (∀ (F : Set (EuclideanSpace ℝ (Fin 2))), F.Nonempty →
        (Metric.assouadExceptionalSet 1 F).Countable) := rfl

/-- Characterization of `Metric.WuPlanarAssouadProjectionHypothesis`. -/
public theorem wuPlanarAssouadProjectionHypothesis_iff :
    WuPlanarAssouadProjectionHypothesis ↔
      ∀ (F : Set (EuclideanSpace ℝ (Fin 2))), F.Nonempty →
        (Metric.assouadExceptionalSet 1 F).Countable := Iff.rfl

/-- Assuming `Metric.WuPlanarAssouadProjectionHypothesis`, `Metric.assouadExceptionalSet 1 F` is
countable for every subset $F \subseteq \mathbb{R}^2$ (including $F = \emptyset$). -/
public theorem countable_assouadExceptionalSet_fin_two (hWu : WuPlanarAssouadProjectionHypothesis)
    (F : Set (EuclideanSpace ℝ (Fin 2))) :
    (assouadExceptionalSet 1 F).Countable := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp only [assouadExceptionalSet_empty, countable_empty]
  · exact hWu F hF

/-- Assuming `Metric.WuPlanarAssouadProjectionHypothesis`, every subset $F \subseteq \mathbb{R}^2$
satisfies $\dim_{\mathrm{P}}(\mathcal{E}_1(F)) = 0$. -/
public theorem packingDim_assouadExceptionalSet_fin_two (hWu : WuPlanarAssouadProjectionHypothesis)
    (F : Set (EuclideanSpace ℝ (Fin 2))) :
    packingDim (assouadExceptionalSet 1 F) = 0 :=
  (countable_assouadExceptionalSet_fin_two hWu F).packingDim_eq_zero

/-- Assuming `Metric.WuPlanarAssouadProjectionHypothesis`, every subset $F \subseteq \mathbb{R}^2$
satisfies $\dim_{\mathrm{H}}(\mathcal{E}_1(F)) = 0$. -/
public theorem dimH_assouadExceptionalSet_fin_two (hWu : WuPlanarAssouadProjectionHypothesis)
    (F : Set (EuclideanSpace ℝ (Fin 2))) :
    dimH (assouadExceptionalSet 1 F) = 0 :=
  (countable_assouadExceptionalSet_fin_two hWu F).dimH_zero

/-- Countability of exceptional $1$-dimensional subspaces inside an arbitrary $2$-dimensional
subspace $W \subseteq \mathbb{R}^d$ for any nonempty subset $F \subseteq W$, transferred
isometrically from `Metric.WuPlanarAssouadProjectionHypothesis`. -/
public theorem wu_assouad_projection_countable_subspace
    (hWu : WuPlanarAssouadProjectionHypothesis) {d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hW : Module.finrank ℝ W = 2)
    (F : Set (EuclideanSpace ℝ (Fin d))) (hFW : F ⊆ (W : Set _)) (hF : F.Nonempty) :
    {L : TauCeti.finiteGrassmannian.WithGap ℝ 1 d |
      (TauCeti.finiteGrassmannian.ofWithGap L).toEuclidean ≤ W ∧
        assouadDim (TauCeti.finiteGrassmannian.starProjectionMap
          (TauCeti.finiteGrassmannian.ofWithGap L) '' F) < min 1 (assouadDim F)}.Countable := by
  -- Step 1: Identify $W$ with $\mathbb{R}^2$ via an orthonormal basis isometry $\iota$.
  let b : OrthonormalBasis (Fin 2) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
  let ι : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    W.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  have hι_mem : ∀ y : EuclideanSpace ℝ (Fin 2), ι y ∈ W := fun y ↦ (b.repr.symm y).2
  have hι_range : LinearMap.range ι.toLinearMap = W := by
    refine le_antisymm ?_ fun x hxW ↦ ?_
    · rintro _ ⟨y, rfl⟩
      exact hι_mem y
    · refine ⟨b.repr ⟨x, hxW⟩, ?_⟩
      change W.subtype (b.repr.symm (b.repr ⟨x, hxW⟩)) = x
      simp only [LinearIsometryEquiv.symm_apply_apply, Submodule.coe_subtype]
  -- Step 2: Pull back $F$ to $F_0 \subseteq \mathbb{R}^2$ and apply Wu's hypothesis.
  let F₀ : Set (EuclideanSpace ℝ (Fin 2)) := ι ⁻¹' F
  have hι_img : ι '' F₀ = F := by
    ext x
    simp only [F₀, mem_image, mem_preimage]
    constructor
    · rintro ⟨y, hyF, rfl⟩
      exact hyF
    · intro hxF
      obtain ⟨y, hy⟩ : x ∈ LinearMap.range ι.toLinearMap := hι_range.symm ▸ hFW hxF
      exact ⟨y, hy ▸ hxF, hy⟩
  have hF₀_ne : F₀.Nonempty := by
    obtain ⟨x, hxF⟩ := hF
    obtain ⟨y, hy⟩ : x ∈ LinearMap.range ι.toLinearMap := hι_range.symm ▸ hFW hxF
    have hyF : ι y ∈ F := by change ι.toLinearMap y ∈ F; rw [hy]; exact hxF
    exact ⟨y, hyF⟩
  have hF₀_dim : assouadDim F₀ = assouadDim F := by
    rw [← hι_img]
    exact ι.isometry.biLipschitzOnWith.assouadDim_image.symm
  have hcnt : (assouadExceptionalSet 1 F₀).Countable := hWu F₀ hF₀_ne
  -- Step 3: Push forward exceptional lines from $\mathrm{Gr}(1, 2)$ into $W$.
  let Φ : TauCeti.finiteGrassmannian.WithGap ℝ 1 2 → TauCeti.finiteGrassmannian.WithGap ℝ 1 d :=
    fun L₀ ↦ TauCeti.finiteGrassmannian.toWithGap
      (TauCeti.finiteGrassmannian.mapLinearIsometry ι (TauCeti.finiteGrassmannian.ofWithGap L₀))
  refine (hcnt.image Φ).mono ?_
  rintro L ⟨hLW, hLdim⟩
  let U₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (TauCeti.finiteGrassmannian.ofWithGap L).toEuclidean.comap ι.toLinearMap
  have hU₀_map : U₀.map ι.toLinearMap = (TauCeti.finiteGrassmannian.ofWithGap L).toEuclidean :=
    Submodule.map_comap_eq_of_le (hLW.trans hι_range.symm.le)
  have hU₀_rank : Module.finrank ℝ U₀ = 1 := by
    have h1 : Module.finrank ℝ (U₀.map ι.toLinearMap) = Module.finrank ℝ U₀ := by
      change Module.finrank ℝ (U₀.map (W.subtype.comp b.repr.symm.toLinearEquiv.toLinearMap)) = _
      rw [Submodule.map_comp, Submodule.finrank_map_subtype_eq,
        b.repr.symm.toLinearEquiv.finrank_map_eq]
    rw [hU₀_map, TauCeti.finiteGrassmannian.finrank_toEuclidean] at h1
    exact h1.symm
  let V₀ : TauCeti.finiteGrassmannian ℝ 1 2 :=
    ⟨U₀.comap (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap, by
      rw [Submodule.comap_equiv_eq_map_symm, LinearEquiv.symm_symm]
      exact ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).finrank_map_eq _).trans hU₀_rank⟩
  have hV₀_euc : V₀.toEuclidean = U₀ := by
    ext y
    rw [TauCeti.finiteGrassmannian.mem_toEuclidean]
    exact Iff.rfl
  have hmap_V₀ : TauCeti.finiteGrassmannian.mapLinearIsometry ι V₀ =
      TauCeti.finiteGrassmannian.ofWithGap L := by
    apply TauCeti.finiteGrassmannian.toEuclidean_injective
    rw [TauCeti.finiteGrassmannian.toEuclidean_mapLinearIsometry, hV₀_euc, hU₀_map]
  let L₀ : TauCeti.finiteGrassmannian.WithGap ℝ 1 2 := TauCeti.finiteGrassmannian.toWithGap V₀
  have hΦ : Φ L₀ = L := by
    dsimp [Φ, L₀]
    rw [TauCeti.finiteGrassmannian.ofWithGap_toWithGap, hmap_V₀,
      TauCeti.finiteGrassmannian.toWithGap_ofWithGap]
  have himg_proj :
      TauCeti.finiteGrassmannian.starProjectionMap
          (TauCeti.finiteGrassmannian.ofWithGap L) '' F =
        ι '' (TauCeti.finiteGrassmannian.starProjectionMap V₀ '' F₀) := by
    rw [← hι_img, ← hmap_V₀]
    ext z
    simp only [mem_image, exists_exists_and_eq_and]
    refine exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
    rw [TauCeti.finiteGrassmannian.starProjectionMap_def,
      TauCeti.finiteGrassmannian.starProjectionMap_def,
      TauCeti.finiteGrassmannian.toEuclidean_mapLinearIsometry,
      ι.map_starProjection V₀.toEuclidean y]
  have hL₀_mem : L₀ ∈ assouadExceptionalSet 1 F₀ := by
    rw [mem_assouadExceptionalSet_iff]
    dsimp [L₀]
    rw [TauCeti.finiteGrassmannian.ofWithGap_toWithGap, hF₀_dim]
    rw [himg_proj, ι.isometry.biLipschitzOnWith.assouadDim_image] at hLdim
    simpa only [Nat.cast_one] using hLdim
  exact ⟨L₀, hL₀_mem, hΦ⟩

/-! ### Unconditional Base-Case and Sharpness Witnesses -/

/-- If a planar set $F \subseteq \mathbb{R}^2$ has nonempty interior, then every $1$-dimensional
projection has Assouad dimension $1$, so `Metric.assouadExceptionalSet 1 F = ∅`. -/
public theorem assouadExceptionalSet_one_fin_two_eq_empty_of_nonempty_interior
    {F : Set (EuclideanSpace ℝ (Fin 2))} (hF : (interior F).Nonempty) :
    assouadExceptionalSet 1 F = ∅ := by
  ext V
  simp only [mem_assouadExceptionalSet_iff, mem_empty_iff_false, iff_false, not_lt]
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ⊤
  have hFW : F ⊆ (W : Set _) := fun _ _ ↦ Submodule.mem_top
  have hF_int : (interior ((Subtype.val : W → _) ⁻¹' F)).Nonempty := by
    obtain ⟨x, hx_int⟩ := hF
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx_int
    obtain ⟨r, hr_pos, hr_sub⟩ := hx_int
    refine ⟨⟨x, Submodule.mem_top⟩, mem_interior.mpr ⟨ball ⟨x, Submodule.mem_top⟩ r,
      fun y hy ↦ hr_sub hy, isOpen_ball, mem_ball_self hr_pos⟩⟩
  have hdim : assouadDim
      (TauCeti.finiteGrassmannian.starProjectionMap
        (TauCeti.finiteGrassmannian.ofWithGap V) '' F) = 1 := by
    rw [assouadDim_starProjection_eq_finrank V hFW hF_int]
    have hrange : LinearMap.range
        ((TauCeti.finiteGrassmannian.starProjectionMap
          (TauCeti.finiteGrassmannian.ofWithGap V)).toLinearMap.domRestrict W) =
        (TauCeti.finiteGrassmannian.ofWithGap V).toEuclidean := by
      ext z
      simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe,
        Subtype.exists]
      rw [← TauCeti.finiteGrassmannian.range_starProjectionMap
        (TauCeti.finiteGrassmannian.ofWithGap V), LinearMap.mem_range]
      exact ⟨fun ⟨w, _, hw⟩ ↦ ⟨w, hw⟩, fun ⟨w, hw⟩ ↦ ⟨w, Submodule.mem_top, hw⟩⟩
    rw [hrange, TauCeti.finiteGrassmannian.finrank_toEuclidean]
    simp only [Nat.cast_one]
  rw [hdim, Nat.cast_one]
  exact min_le_left _ _

/-- If $F \subseteq L$ has nonempty relative interior in a $1$-dimensional subspace
$L \subseteq \mathbb{R}^2$, then only the orthogonal line $L^\perp$ can lie in
`Metric.assouadExceptionalSet 1 F`, so the exceptional set is a subsingleton. -/
public theorem assouadExceptionalSet_one_fin_two_line_subsingleton
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin 2))} (hL : Module.finrank ℝ L = 1)
    {F : Set (EuclideanSpace ℝ (Fin 2))} (hFL : F ⊆ (L : Set _))
    (hF : (interior ((Subtype.val : L → _) ⁻¹' F)).Nonempty) :
    (assouadExceptionalSet 1 F).Subsingleton := by
  have hF_dim : assouadDim F = 1 := by
    rw [assouadDim_eq_finrank_of_nonempty_interior hFL hF, hL, Nat.cast_one]
  have hV_eq : ∀ V ∈ assouadExceptionalSet 1 F,
      (TauCeti.finiteGrassmannian.ofWithGap V).toEuclidean = Lᗮ := by
    intro V hV
    rw [mem_assouadExceptionalSet_iff, hF_dim, Nat.cast_one, min_self,
      assouadDim_starProjection_eq_finrank V hFL hF] at hV
    have hrk_lt : Module.finrank ℝ (LinearMap.range
        ((TauCeti.finiteGrassmannian.starProjectionMap
          (TauCeti.finiteGrassmannian.ofWithGap V)).toLinearMap.domRestrict L)) < 1 := by
      exact_mod_cast hV
    have hrk0 : Module.finrank ℝ (LinearMap.range
        ((TauCeti.finiteGrassmannian.starProjectionMap
          (TauCeti.finiteGrassmannian.ofWithGap V)).toLinearMap.domRestrict L)) = 0 := by
      omega
    have hnull := finrank_range_starProjection_domRestrict_add_finrank_inf_orthogonal
      (TauCeti.finiteGrassmannian.ofWithGap V) L
    rw [hrk0, zero_add, hL] at hnull
    have hinf_eq : L ⊓ (TauCeti.finiteGrassmannian.ofWithGap V).toEuclideanᗮ = L :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [hnull, hL])
    have hL_le_perp : L ≤ (TauCeti.finiteGrassmannian.ofWithGap V).toEuclideanᗮ :=
      hinf_eq ▸ inf_le_right
    have hV_le : (TauCeti.finiteGrassmannian.ofWithGap V).toEuclidean ≤ Lᗮ := by
      rw [← Submodule.orthogonal_orthogonal (TauCeti.finiteGrassmannian.ofWithGap V).toEuclidean]
      exact Submodule.orthogonal_le hL_le_perp
    have hLperp_dim : Module.finrank ℝ Lᗮ = 1 := by
      have h := L.finrank_add_finrank_orthogonal
      rw [hL, finrank_euclideanSpace_fin] at h
      omega
    exact Submodule.eq_of_le_of_finrank_eq hV_le
      (by rw [TauCeti.finiteGrassmannian.finrank_toEuclidean, hLperp_dim])
  intro V₁ hV₁ V₂ hV₂
  exact TauCeti.finiteGrassmannian.ofWithGap.injective
    (TauCeti.finiteGrassmannian.toEuclidean_injective ((hV_eq V₁ hV₁).trans (hV_eq V₂ hV₂).symm))

/-- Sharpness of strict inequality `$<$`: replacing `$<$` by `$\le$` makes the exceptional set for
$\mathbb{R}^2$ all of $\mathrm{Gr}(1, 2)$, which is uncountable. -/
public theorem not_countable_le_assouadExceptional_fin_two :
    ¬ {V : TauCeti.finiteGrassmannian.WithGap ℝ 1 2 |
        assouadDim (TauCeti.finiteGrassmannian.starProjectionMap
          (TauCeti.finiteGrassmannian.ofWithGap V) '' (univ : Set (EuclideanSpace ℝ (Fin 2)))) ≤
          min (1 : ℝ≥0∞) (assouadDim (univ : Set (EuclideanSpace ℝ (Fin 2))))}.Countable := by
  have huniv_eq : {V : TauCeti.finiteGrassmannian.WithGap ℝ 1 2 |
      assouadDim (TauCeti.finiteGrassmannian.starProjectionMap
        (TauCeti.finiteGrassmannian.ofWithGap V) '' (univ : Set (EuclideanSpace ℝ (Fin 2)))) ≤
        min (1 : ℝ≥0∞) (assouadDim (univ : Set (EuclideanSpace ℝ (Fin 2))))} = univ := by
    ext V
    simp only [mem_ofPred_eq, mem_univ, iff_true, assouadDim_univ_euclideanSpace, Nat.cast_ofNat]
    have hsub : TauCeti.finiteGrassmannian.starProjectionMap
        (TauCeti.finiteGrassmannian.ofWithGap V) '' (univ : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        ((TauCeti.finiteGrassmannian.ofWithGap V).toEuclidean : Set _) := by
      rintro _ ⟨x, -, rfl⟩
      rw [TauCeti.finiteGrassmannian.starProjectionMap_def]
      exact Submodule.starProjection_apply_mem _ x
    have hle : assouadDim (TauCeti.finiteGrassmannian.starProjectionMap
        (TauCeti.finiteGrassmannian.ofWithGap V) ''
          (univ : Set (EuclideanSpace ℝ (Fin 2)))) ≤ 1 := by
      simpa [TauCeti.finiteGrassmannian.finrank_toEuclidean] using
        assouadDim_le_finrank_of_subset hsub
    exact hle.trans (le_min (by norm_num) (by norm_num))
  rw [huniv_eq]
  intro hcnt
  let γ : ℝ → TauCeti.finiteGrassmannian.WithGap ℝ 1 2 := fun t ↦
    TauCeti.finiteGrassmannian.toWithGap
      (TauCeti.finiteGrassmannian.graph (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ t))
  have hγ_inj : Function.Injective γ := fun t₁ t₂ h ↦ by
    dsimp only [γ] at h
    have hmat := TauCeti.finiteGrassmannian.graph_injective
      ((TauCeti.finiteGrassmannian.toWithGap (𝕜 := ℝ) (r := 1) (N := 2)).injective h)
    simpa using congrFun (congrFun hmat 0) 0
  exact Set.not_countable_univ (α := ℝ)
    (by simpa only [preimage_univ] using hcnt.preimage hγ_inj)

/-- Higher-dimensional planar obstruction: for the unit square
$F = [-1, 1]^2 \times \{0\} \subseteq \mathbb{R}^3$, the $2$-plane exceptional set
`Metric.assouadExceptionalSet 2 F` is uncountable. -/
public theorem not_countable_assouadExceptionalSet_two_fin_three_square :
    ¬ (assouadExceptionalSet 2
        {x : EuclideanSpace ℝ (Fin 3) |
          x 0 ∈ Icc (-1 : ℝ) 1 ∧ x 1 ∈ Icc (-1 : ℝ) 1 ∧ x 2 = 0}).Countable := by
  -- Step 1: Embed $F$ in the $2$-plane $W = \{x_2 = 0\}$ and show $\dim_{\mathrm{A}}(F) = 2$.
  let F : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x | x 0 ∈ Icc (-1 : ℝ) 1 ∧ x 1 ∈ Icc (-1 : ℝ) 1 ∧ x 2 = 0}
  let p₂ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).comp
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := LinearMap.ker p₂
  have hmem_W : ∀ x : EuclideanSpace ℝ (Fin 3), x ∈ W ↔ x 2 = 0 := fun _ ↦ Iff.rfl
  have hFW : F ⊆ (W : Set _) := fun x hx ↦ (hmem_W x).mpr hx.2.2
  have hW_ball : (W : Set _) ∩ closedBall 0 1 ⊆ F := by
    intro x ⟨hxW, hx_ball⟩
    rw [mem_closedBall_zero_iff] at hx_ball
    have h0 : |x 0| ≤ 1 := (PiLp.norm_apply_le x 0).trans hx_ball
    have h1 : |x 1| ≤ 1 := (PiLp.norm_apply_le x 1).trans hx_ball
    exact ⟨abs_le.mp h0, abs_le.mp h1, (hmem_W x).mp hxW⟩
  have hF_int : (interior ((Subtype.val : W → _) ⁻¹' F)).Nonempty :=
    (hasNonemptyRelInterior_iff_closedBall W F).mpr ⟨0, W.zero_mem, 1, zero_lt_one, hW_ball⟩
  have hW_dim : Module.finrank ℝ W = 2 := by
    have hrank := p₂.finrank_range_add_finrank_ker
    have hrange : LinearMap.range p₂ = ⊤ :=
      LinearMap.range_eq_top.mpr fun t ↦ ⟨WithLp.toLp 2 (Pi.single 2 t), by simp [p₂]⟩
    rw [hrange, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hrank
    change 1 + Module.finrank ℝ W = 3 at hrank
    omega
  have hF_dim : assouadDim F = 2 := by
    rw [assouadDim_eq_finrank_of_nonempty_interior hFW hF_int, hW_dim, Nat.cast_ofNat]
  -- Step 2: Construct an injective family $V : \mathbb{R} \to \mathrm{Gr}(2, 3)$ of $2$-planes
  -- whose orthogonal lines lie in $W$.
  let M : ℝ → Matrix (Fin 1) (Fin 2) ℝ := fun t ↦ Matrix.of fun _ j ↦ if j = 0 then t else 0
  let V : ℝ → TauCeti.finiteGrassmannian.WithGap ℝ 2 3 := fun t ↦
    TauCeti.finiteGrassmannian.toWithGap
      (TauCeti.finiteGrassmannian.rankCongr (by decide : 3 - 1 = 2)
        (TauCeti.finiteGrassmannian.graph (M t)).orthogonal)
  have hV_inj : Function.Injective V := fun t₁ t₂ h ↦ by
    have h1 := TauCeti.finiteGrassmannian.rankCongr (by decide : 3 - 1 = 2) |>.injective
      (TauCeti.finiteGrassmannian.toWithGap.injective h)
    have h2 := TauCeti.finiteGrassmannian.graph_injective
      (TauCeti.finiteGrassmannian.orthogonal_injective h1)
    simpa [M] using congrFun (congrFun h2 0) 0
  -- Step 3: Verify every $V(t)$ lies in $\mathcal{E}_2(F)$ and deduce uncountability.
  have hV_mem : ∀ t : ℝ, V t ∈ assouadExceptionalSet 2 F := by
    intro t
    rw [mem_assouadExceptionalSet_iff, hF_dim, Nat.cast_ofNat, min_self]
    let vt : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then 1 else if i = 1 then t else 0)
    have hvt_ne : vt ≠ 0 := by
      intro h
      have h0 := congrFun (congrArg WithLp.ofLp h) 0
      simp [vt] at h0
    have hvt_W : vt ∈ W := by simp [W, p₂, vt]
    have hvt_graph : vt ∈ (TauCeti.finiteGrassmannian.graph (M t)).toEuclidean := by
      rw [TauCeti.finiteGrassmannian.mem_toEuclidean, TauCeti.finiteGrassmannian.mem_graph_iff]
      ext j
      fin_cases j <;> simp [vt, M, Matrix.vecMul, dotProduct]
    have hvt_perp : vt ∈ (TauCeti.finiteGrassmannian.ofWithGap (V t)).toEuclideanᗮ := by
      dsimp [V]
      rw [TauCeti.finiteGrassmannian.ofWithGap_toWithGap,
        TauCeti.finiteGrassmannian.toEuclidean_rankCongr,
        TauCeti.finiteGrassmannian.toEuclidean_orthogonal, Submodule.orthogonal_orthogonal]
      exact hvt_graph
    have hker_ge : 1 ≤ Module.finrank ℝ
        ↥(W ⊓ (TauCeti.finiteGrassmannian.ofWithGap (V t)).toEuclideanᗮ) := by
      have hspan_le : Submodule.span ℝ {vt} ≤
          W ⊓ (TauCeti.finiteGrassmannian.ofWithGap (V t)).toEuclideanᗮ :=
        Submodule.span_le.mpr (singleton_subset_iff.mpr ⟨hvt_W, hvt_perp⟩)
      exact (finrank_span_singleton hvt_ne).symm.trans_le (Submodule.finrank_mono hspan_le)
    have hrk_le : Module.finrank ℝ (LinearMap.range
        ((TauCeti.finiteGrassmannian.starProjectionMap
          (TauCeti.finiteGrassmannian.ofWithGap (V t))).toLinearMap.domRestrict W)) ≤ 1 := by
      have hsum := finrank_range_starProjection_domRestrict_add_finrank_inf_orthogonal
        (TauCeti.finiteGrassmannian.ofWithGap (V t)) W
      rw [hW_dim] at hsum
      omega
    have himg_sub : TauCeti.finiteGrassmannian.starProjectionMap
        (TauCeti.finiteGrassmannian.ofWithGap (V t)) '' F ⊆
        (LinearMap.range ((TauCeti.finiteGrassmannian.starProjectionMap
          (TauCeti.finiteGrassmannian.ofWithGap (V t))).toLinearMap.domRestrict W) : Set _) := by
      rintro _ ⟨x, hxF, rfl⟩
      exact ⟨⟨x, hFW hxF⟩, rfl⟩
    calc assouadDim (TauCeti.finiteGrassmannian.starProjectionMap
          (TauCeti.finiteGrassmannian.ofWithGap (V t)) '' F)
      _ ≤ Module.finrank ℝ (LinearMap.range
          ((TauCeti.finiteGrassmannian.starProjectionMap
            (TauCeti.finiteGrassmannian.ofWithGap (V t))).toLinearMap.domRestrict W)) :=
          assouadDim_le_finrank_of_subset himg_sub
      _ ≤ (1 : ℕ) := Nat.cast_le.mpr hrk_le
      _ < (2 : ℝ≥0∞) := by norm_num
  intro hcnt
  have huniv : V ⁻¹' assouadExceptionalSet 2 F = univ := eq_univ_iff_forall.mpr hV_mem
  exact Set.not_countable_univ (α := ℝ) (huniv ▸ hcnt.preimage hV_inj)

end Metric
