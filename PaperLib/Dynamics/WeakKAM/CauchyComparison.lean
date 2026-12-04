/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.WeakKAM.CauchyProblem

import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-!
# Evolutive Hamilton–Jacobi Comparison Principle and Cauchy Uniqueness

This module proves the Crandall–Lions comparison principle for continuous evolutive viscosity
subsolutions and supersolutions of `∂_t w + H (x, d_x w) = 0` on `M × [0, ∞)` for a continuous
fiberwise superlinear Hamiltonian on a compact finite-dimensional smooth Riemannian manifold
without boundary, and deduces uniqueness of the Cauchy solution given by
`Dynamics.manifoldLaxOleinik`.

## Main declarations

- `Dynamics.evolutive_comparison_of_time_lipschitz`: comparison principle assuming uniform
  temporal Lipschitz regularity on compact subintervals of `(0, ∞)` for either the subsolution or
  the supersolution.
- `Dynamics.evolutive_comparison`: unconditional comparison principle when `H` is also fiberwise
  convex.
- `Dynamics.eq_manifoldLaxOleinik_of_isEvolutiveHJSolution`: uniqueness of continuous evolutive
  viscosity solutions of `∂_t w + fenchelHamiltonian I L (x, d_x w) = 0` with prescribed initial
  datum `f`.
-/

public section

namespace Dynamics

open Bundle ContinuousLinearMap Filter MeasureTheory Metric Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

/-! ### Private chart and bundle helpers -/

section ComparisonHelpers

private lemma coordNormSq_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (v : E) : coordNormSq (-v) = coordNormSq v := by
  simp only [coordNormSq_apply, map_neg, neg_sq]

private lemma tendsto_zero_of_tendsto_coordNormSq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} {l : Filter ι} {v : ι → E}
    (hv : Tendsto (fun i ↦ coordNormSq (v i)) l (𝓝 0)) : Tendsto v l (𝓝 0) := by
  have hcoord : ∀ j : Fin (Module.finrank ℝ E),
      Tendsto (fun i ↦ (Module.finBasis ℝ E).coord j (v i)) l (𝓝 0) := fun j ↦ by
    have hsq : Tendsto (fun i ↦ ((Module.finBasis ℝ E).coord j (v i)) ^ 2) l (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv (fun _ ↦ sq_nonneg _)
        fun i ↦ (Finset.single_le_sum
          (f := fun k : Fin (Module.finrank ℝ E) ↦ ((Module.finBasis ℝ E).coord k (v i)) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans_eq (coordNormSq_apply (v i)).symm
    rw [Metric.tendsto_nhds] at hsq ⊢; intro ε hε
    refine (hsq (ε ^ 2) (sq_pos_of_pos hε)).mono fun i hi ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_sq] at hi; rw [Real.dist_eq, sub_zero]
    exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hi hε.le)
  have hsum : Tendsto (fun i ↦ ∑ j : Fin (Module.finrank ℝ E),
      (Module.finBasis ℝ E).coord j (v i) • Module.finBasis ℝ E j) l (𝓝 0) := by
    have hfin : ∀ s : Finset (Fin (Module.finrank ℝ E)), Tendsto
        (fun i ↦ ∑ j ∈ s, (Module.finBasis ℝ E).coord j (v i) • Module.finBasis ℝ E j)
        l (𝓝 0) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        simpa only [zero_smul, add_zero] using
          ((hcoord a).smul_const (Module.finBasis ℝ E a)).add ih
    exact hfin Finset.univ
  exact hsum.congr fun i ↦ (Module.finBasis ℝ E).sum_repr (v i)

private lemma hasFDerivAt_coordNormSq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (v : E) :
    HasFDerivAt (coordNormSq (E := E))
      (∑ i : Fin (Module.finrank ℝ E), (2 * (Module.finBasis ℝ E).coord i v) •
        ((Module.finBasis ℝ E).coord i).toContinuousLinearMap) v := by
  have hterm : ∀ i : Fin (Module.finrank ℝ E),
      HasFDerivAt (fun w : E ↦ ((Module.finBasis ℝ E).coord i w) ^ 2)
        ((2 * (Module.finBasis ℝ E).coord i v) •
          ((Module.finBasis ℝ E).coord i).toContinuousLinearMap) v := fun i ↦ by
    refine (((Module.finBasis ℝ E).coord i).toContinuousLinearMap.hasFDerivAt.pow 2).congr_fderiv
      ?_
    ext w; simp only [smul_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap']; ring
  change HasFDerivAt (fun w : E ↦ ∑ i : Fin (Module.finrank ℝ E),
    ((Module.finBasis ℝ E).coord i w) ^ 2) _ v
  exact HasFDerivAt.fun_sum fun i _ ↦ hterm i

private lemma continuous_fderiv_coordNormSq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Continuous (fderiv ℝ (coordNormSq (E := E))) :=
  (coordNormSq_contDiff (E := E)).continuous_fderiv (by simp)

private lemma fderiv_coordNormSq_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (v : E) :
    fderiv ℝ (coordNormSq (E := E)) (-v) = -fderiv ℝ (coordNormSq (E := E)) v := by
  rw [(hasFDerivAt_coordNormSq (-v)).fderiv, (hasFDerivAt_coordNormSq v).fderiv,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_neg, mul_neg, neg_smul]

private lemma ec_symm_eq_mk_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 1 M]
    {x₀ x : M} (hx : x ∈ (chartAt H_mod x₀).source) (q : E →L[ℝ] ℝ) :
    (TotalSpace.mk' (E →L[ℝ] ℝ) x
      ((trivializationAt (E →L[ℝ] ℝ)
        (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x₀).symm x q) : CotangentBundle I M) =
      TotalSpace.mk' (E →L[ℝ] ℝ) x
        (q ∘L (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x) := by
  set T := trivializationAt E (TangentSpace I) x₀
  set ec := trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x₀
  have hxb_T : x ∈ T.baseSet := by simpa [T] using hx
  have hxb_ec : x ∈ ec.baseSet := by simpa [ec, T] using hxb_T
  set p : TangentSpace I x →L[ℝ] ℝ := q ∘L T.continuousLinearMapAt ℝ x
  have hclm : ec.continuousLinearMapAt ℝ x p = q := by
    rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) ec hxb_ec]; ext u
    simp [ec, T, p, hom_trivializationAt, Trivialization.continuousLinearMap_apply,
      Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization,
      T.continuousLinearMapAt_symmL hxb_T u]
  have hsymm : ec.symmL ℝ x q = p := by rw [← hclm, ec.symmL_continuousLinearMapAt hxb_ec p]
  refine CotangentBundle.ext rfl fun v ↦ ?_; rw [← hsymm, ec.symmL_apply hxb_ec q]

private lemma mk_mfderiv_comp_extChartAt_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
    [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 1 M]
    {x₀ x : M} {g : E → ℝ} {q : E →L[ℝ] ℝ} (hx_src : x ∈ (chartAt H_mod x₀).source)
    (hg : HasFDerivAt g q (extChartAt I x₀ x)) :
    (TotalSpace.mk' (E →L[ℝ] ℝ) x (mfderiv I 𝓘(ℝ) (g ∘ extChartAt I x₀) x) :
        CotangentBundle I M) =
      TotalSpace.mk' (E →L[ℝ] ℝ) x
        (q ∘L (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x) := by
  have hev : (g ∘ extChartAt I x₀) ∘ (extChartAt I x₀).symm =ᶠ[𝓝 (extChartAt I x₀ x)] g := by
    have hx_tgt := (extChartAt I x₀).map_source (by simpa [extChartAt_source] using hx_src)
    filter_upwards [(isOpen_extChartAt_target (I := I) x₀).mem_nhds hx_tgt] with e he
    dsimp only [Function.comp_apply]; rw [(extChartAt I x₀).right_inv he]
  have hdiff := hg.differentiableAt.congr_of_eventuallyEq hev
  have hmf := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt (I := I) (x := x₀)
    (by simpa [extChartAt_source] using hx_src) hdiff
  have hfd : fderiv ℝ ((g ∘ extChartAt I x₀) ∘ (extChartAt I x₀).symm)
      (extChartAt I x₀ x) = q := (hg.congr_of_eventuallyEq hev).fderiv
  refine CotangentBundle.ext rfl fun v ↦ ?_
  change (mfderiv I 𝓘(ℝ) (g ∘ extChartAt I x₀) x : TangentSpace I x →L[ℝ] ℝ) v = _
  rw [hmf, hfd, ← TangentBundle.continuousLinearMapAt_trivializationAt hx_src]; rfl

private lemma bddBelow_range_of_continuous {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {u : M → ℝ} (hu : Continuous u) (x : M) : BddBelow (range u) := by
  obtain ⟨y₁, _, hy₁⟩ := (isCompact_univ (X := M)).exists_isMinOn ⟨x, mem_univ x⟩ hu.continuousOn
  exact ⟨u y₁, by rintro _ ⟨y, rfl⟩; exact hy₁ (mem_univ y)⟩

end ComparisonHelpers

/-! ### Evolutive comparison principle and uniqueness -/

section EvolutiveComparison

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [IsRiemannianManifold I M] in
/-- **Evolutive comparison principle under temporal Lipschitz regularity** of either the
subsolution `w₁` or the supersolution `w₂` on compact subintervals of `(0, ∞)`. -/
theorem evolutive_comparison_of_time_lipschitz {H : CotangentBundle I M → ℝ}
    (hH_cont : Continuous H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {w₁ w₂ : M × ℝ → ℝ}
    (hw₁_cont : ContinuousOn w₁ (univ ×ˢ Ici 0)) (hw₂_cont : ContinuousOn w₂ (univ ×ˢ Ici 0))
    (hw₁_sub : IsEvolutiveHJSubsolution I H w₁) (hw₂_sup : IsEvolutiveHJSupersolution I H w₂)
    (hinit : ∀ x : M, w₁ (x, 0) ≤ w₂ (x, 0))
    (htlip : (∀ a b : ℝ, 0 < a → a ≤ b →
        ∃ K : ℝ≥0, ∀ x : M, LipschitzOnWith K (fun t ↦ w₁ (x, t)) (Icc a b)) ∨
      (∀ a b : ℝ, 0 < a → a ≤ b →
        ∃ K : ℝ≥0, ∀ x : M, LipschitzOnWith K (fun t ↦ w₂ (x, t)) (Icc a b))) :
    ∀ x : M, ∀ t : ℝ, 0 ≤ t → w₁ (x, t) ≤ w₂ (x, t) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  intro x_bar T hT
  rcases hT.eq_or_lt with rfl | hT_pos
  · exact hinit x_bar
  by_contra hnot; push Not at hnot
  set m₀ : ℝ := w₁ (x_bar, T) - w₂ (x_bar, T)
  have hm₀ : 0 < m₀ := sub_pos.mpr hnot
  set T₁ : ℝ := T + 1
  have hT₁_pos : 0 < T₁ := by linarith
  set δ : ℝ := m₀ / 2
  have hδ_pos : 0 < δ := half_pos hm₀
  have hcomp_T₁ : IsCompact ((univ : Set M) ×ˢ Icc (0 : ℝ) T₁) :=
    isCompact_univ.prod isCompact_Icc
  have hw₁_T₁ : ContinuousOn w₁ (univ ×ˢ Icc 0 T₁) :=
    hw₁_cont.mono (prod_mono Subset.rfl Icc_subset_Ici_self)
  have hw₂_T₁ : ContinuousOn w₂ (univ ×ˢ Icc 0 T₁) :=
    hw₂_cont.mono (prod_mono Subset.rfl Icc_subset_Ici_self)
  obtain ⟨B₁, hB₁⟩ := hcomp_T₁.bddAbove_image hw₁_T₁.norm
  obtain ⟨B₂, hB₂⟩ := hcomp_T₁.bddAbove_image hw₂_T₁.norm
  set M_diff : ℝ := max 1 (max B₁ 0 + max B₂ 0)
  have hM_diff_pos : 0 < M_diff := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hdiff_le_M : ∀ p ∈ (univ : Set M) ×ˢ Icc (0 : ℝ) T₁, w₁ p - w₂ p ≤ M_diff := fun p hp ↦ by
    have h1 : |w₁ p| ≤ B₁ := hB₁ ⟨p, hp, rfl⟩
    have h2 : |w₂ p| ≤ B₂ := hB₂ ⟨p, hp, rfl⟩
    linarith [(abs_le.mp h1).2, (abs_le.mp h2).1, le_max_left B₁ 0, le_max_left B₂ 0,
      le_max_right 1 (max B₁ 0 + max B₂ 0)]
  set κ : ℝ := min (1 / 2) (δ / (2 * M_diff))
  have hκ_pos : 0 < κ := lt_min (by norm_num) (by positivity)
  have hκ_le_half : κ ≤ 1 / 2 := min_le_left _ _
  set T₂ : ℝ := T₁ - κ
  have hT_lt_T₂ : T < T₂ := by dsimp only [T₂, T₁]; linarith
  have hT₂_lt_T₁ : T₂ < T₁ := sub_lt_self T₁ hκ_pos
  have hcomp_T₂ : IsCompact ((univ : Set M) ×ˢ Icc (0 : ℝ) T₂) :=
    isCompact_univ.prod isCompact_Icc
  have hbar_cont : ContinuousOn (fun t : ℝ ↦ δ / (T₁ - t)) (Icc 0 T₂) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun t ht ↦
      sub_ne_zero.mpr (ne_of_gt (ht.2.trans_lt hT₂_lt_T₁))
  let F : M × ℝ → ℝ := fun p ↦ w₁ p - w₂ p - δ / (T₁ - p.2)
  have hF_cont : ContinuousOn F (univ ×ˢ Icc 0 T₂) :=
    ((hw₁_T₁.mono (prod_mono Subset.rfl (Icc_subset_Icc_right hT₂_lt_T₁.le))).sub
      (hw₂_T₁.mono (prod_mono Subset.rfl (Icc_subset_Icc_right hT₂_lt_T₁.le)))).sub
      (hbar_cont.comp continuous_snd.continuousOn fun _ hp ↦ hp.2)
  obtain ⟨⟨x₀, t₀⟩, ht₀x₀_mem, ht₀x₀_max⟩ := hcomp_T₂.exists_isMaxOn
    ⟨(x_bar, T), ⟨mem_univ x_bar, ⟨hT_pos.le, hT_lt_T₂.le⟩⟩⟩ hF_cont
  let M₁ : ℝ := F (x₀, t₀)
  have hM₁_pos : 0 < M₁ := by
    have hmem_bar : (x_bar, T) ∈ (univ : Set M) ×ˢ Icc (0 : ℝ) T₂ :=
      ⟨mem_univ x_bar, ⟨hT_pos.le, hT_lt_T₂.le⟩⟩
    have h1 : F (x_bar, T) ≤ F (x₀, t₀) := ht₀x₀_max hmem_bar
    have hFT : F (x_bar, T) = m₀ / 2 := by
      dsimp only [F, T₁, δ, m₀]; rw [show T + 1 - T = 1 by ring, div_one]; ring
    dsimp only [M₁]; linarith
  have ht₀_pos : 0 < t₀ := by
    refine lt_of_le_of_ne ht₀x₀_mem.2.1 (Ne.symm fun h0 ↦ ?_)
    have hle0 : M₁ ≤ -(δ / T₁) := by
      dsimp only [M₁, F]; rw [h0, sub_zero]; linarith [hinit x₀]
    linarith [div_pos hδ_pos hT₁_pos]
  have ht₀_lt_T₂ : t₀ < T₂ := by
    refine lt_of_le_of_ne ht₀x₀_mem.2.2 fun heq ↦ ?_
    have hdiff := hdiff_le_M (x₀, t₀)
      ⟨mem_univ x₀, ⟨ht₀x₀_mem.2.1, ht₀x₀_mem.2.2.trans hT₂_lt_T₁.le⟩⟩
    rw [heq] at hdiff
    have hκ_le : κ ≤ δ / (2 * M_diff) := min_le_right _ _
    have hdiv : 2 * M_diff ≤ δ / κ := by
      rw [le_div_iff₀ hκ_pos]
      calc 2 * M_diff * κ ≤ 2 * M_diff * (δ / (2 * M_diff)) :=
            mul_le_mul_of_nonneg_left hκ_le (by positivity)
        _ = δ := mul_div_cancel₀ _ (by positivity)
    have hF_le : M₁ ≤ M_diff - δ / κ := by
      dsimp only [M₁, F]
      rw [heq, show T₁ - T₂ = κ by dsimp only [T₂]; ring]; linarith
    linarith
  set T_bdl := trivializationAt E (TangentSpace I) x₀
  set ec := trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x₀
  obtain ⟨C₁, _, hC₁⟩ :=
    eventually_norm_symmL_trivializationAt_lt E (fun x : M ↦ TangentSpace I x) x₀
  obtain ⟨r, hr, hcb_tgt, hcb_sub⟩ := exists_compact_chart_ball (I := I) x₀
    (inter_mem (chart_source_mem_nhds H_mod x₀) hC₁)
  set φ := extChartAt I x₀; set c₀ : E := φ x₀
  have hc₀_cb : c₀ ∈ closedBall c₀ r := mem_closedBall_self hr.le
  have hc₀_symm : φ.symm c₀ = x₀ := φ.left_inv (mem_extChartAt_source x₀)
  have hsymm_cont : ContinuousOn φ.symm (closedBall c₀ r) :=
    (continuousOn_extChartAt_symm x₀).mono hcb_tgt
  let K_prod : Set ((ℝ × ℝ) × (E × E)) :=
    (Icc (0 : ℝ) T₂ ×ˢ Icc (0 : ℝ) T₂) ×ˢ (closedBall c₀ r ×ˢ closedBall c₀ r)
  have hK_comp : IsCompact K_prod :=
    (isCompact_Icc.prod isCompact_Icc).prod
      ((isCompact_closedBall c₀ r).prod (isCompact_closedBall c₀ r))
  let Ψ : ℕ → (ℝ × ℝ) × (E × E) → ℝ := fun n q ↦
    w₁ (φ.symm q.2.1, q.1.1) - w₂ (φ.symm q.2.2, q.1.2) -
      (((n : ℝ) + 1) / 2) * ((q.1.1 - q.1.2) ^ 2 + coordNormSq (q.2.1 - q.2.2)) -
      ((q.1.1 - t₀) ^ 2 + coordNormSq (q.2.1 - c₀)) - δ / (T₁ - q.1.1)
  have hΨ_cont : ∀ n : ℕ, ContinuousOn (Ψ n) K_prod := fun n ↦ by
    have hw₁_q : ContinuousOn (fun q : (ℝ × ℝ) × (E × E) ↦ w₁ (φ.symm q.2.1, q.1.1)) K_prod :=
      (hw₁_T₁.mono (prod_mono Subset.rfl (Icc_subset_Icc_right hT₂_lt_T₁.le))).comp
        ((hsymm_cont.comp ((continuous_fst.comp continuous_snd).continuousOn (s := K_prod))
            fun q hq ↦ hq.2.1).prodMk
          (continuous_fst.comp continuous_fst).continuousOn)
        fun q hq ↦ ⟨mem_univ _, hq.1.1⟩
    have hw₂_q : ContinuousOn (fun q : (ℝ × ℝ) × (E × E) ↦ w₂ (φ.symm q.2.2, q.1.2)) K_prod :=
      (hw₂_T₁.mono (prod_mono Subset.rfl (Icc_subset_Icc_right hT₂_lt_T₁.le))).comp
        ((hsymm_cont.comp ((continuous_snd.comp continuous_snd).continuousOn (s := K_prod))
            fun q hq ↦ hq.2.2).prodMk
          (continuous_snd.comp continuous_fst).continuousOn)
        fun q hq ↦ ⟨mem_univ _, hq.1.2⟩
    have hbar_q : ContinuousOn (fun q : (ℝ × ℝ) × (E × E) ↦ δ / (T₁ - q.1.1)) K_prod :=
      hbar_cont.comp (continuous_fst.comp continuous_fst).continuousOn fun q hq ↦ hq.1.1
    exact (((hw₁_q.sub hw₂_q).sub (continuous_const.mul
      ((((continuous_fst.comp continuous_fst).sub
        (continuous_snd.comp continuous_fst)).pow 2).add
        (coordNormSq_contDiff.continuous.comp ((continuous_fst.comp continuous_snd).sub
          (continuous_snd.comp continuous_snd))))).continuousOn).sub
      ((((continuous_fst.comp continuous_fst).sub continuous_const).pow 2).add
        (coordNormSq_contDiff.continuous.comp ((continuous_fst.comp continuous_snd).sub
          continuous_const))).continuousOn).sub hbar_q
  have hq0_mem : ((t₀, t₀), (c₀, c₀)) ∈ K_prod :=
    ⟨⟨ht₀x₀_mem.2, ht₀x₀_mem.2⟩, ⟨hc₀_cb, hc₀_cb⟩⟩
  choose q_seq hq_mem hq_max using
    fun n : ℕ ↦ hK_comp.exists_isMaxOn ⟨_, hq0_mem⟩ (hΨ_cont n)
  let t_seq : ℕ → ℝ := fun n ↦ (q_seq n).1.1
  let s_seq : ℕ → ℝ := fun n ↦ (q_seq n).1.2
  let z_seq : ℕ → E := fun n ↦ (q_seq n).2.1
  let z'_seq : ℕ → E := fun n ↦ (q_seq n).2.2
  have hΨ_t₀ : ∀ n : ℕ, M₁ ≤ Ψ n (q_seq n) := fun n ↦ by
    have h0 := hq_max n hq0_mem
    change Ψ n ((t₀, t₀), (c₀, c₀)) ≤ Ψ n (q_seq n) at h0
    rwa [show Ψ n ((t₀, t₀), (c₀, c₀)) = M₁ by simp [Ψ, hc₀_symm, M₁, F]] at h0
  have hpen_le : ∀ n : ℕ, (((n : ℝ) + 1) / 2) *
      ((t_seq n - s_seq n) ^ 2 + coordNormSq (z_seq n - z'_seq n)) ≤ M_diff - M₁ := fun n ↦ by
    have h1 := hΨ_t₀ n
    have hwb := hdiff_le_M (φ.symm (z_seq n), t_seq n)
      ⟨mem_univ _, ⟨(hq_mem n).1.1.1, (hq_mem n).1.1.2.trans hT₂_lt_T₁.le⟩⟩
    have h1b : |w₁ (φ.symm (z_seq n), t_seq n)| ≤ B₁ := hB₁ ⟨_, ⟨mem_univ _,
      ⟨(hq_mem n).1.1.1, (hq_mem n).1.1.2.trans hT₂_lt_T₁.le⟩⟩, rfl⟩
    have h2b : |w₂ (φ.symm (z'_seq n), s_seq n)| ≤ B₂ := hB₂ ⟨_, ⟨mem_univ _,
      ⟨(hq_mem n).1.2.1, (hq_mem n).1.2.2.trans hT₂_lt_T₁.le⟩⟩, rfl⟩
    have hwu : w₁ (φ.symm (z_seq n), t_seq n) - w₂ (φ.symm (z'_seq n), s_seq n) ≤ M_diff := by
      linarith [(abs_le.mp h1b).2, (abs_le.mp h2b).1, le_max_left B₁ 0, le_max_left B₂ 0,
        le_max_right 1 (max B₁ 0 + max B₂ 0)]
    have hbar_nn : 0 ≤ δ / (T₁ - t_seq n) :=
      div_nonneg hδ_pos.le (sub_nonneg.mpr ((hq_mem n).1.1.2.trans hT₂_lt_T₁.le))
    have hq_nn : 0 ≤ (t_seq n - t₀) ^ 2 + coordNormSq (z_seq n - c₀) :=
      add_nonneg (sq_nonneg _) (coordNormSq_nonneg _)
    dsimp only [Ψ, t_seq, s_seq, z_seq, z'_seq] at h1 ⊢; linarith
  have hpen_zero : Tendsto (fun n ↦ (t_seq n - s_seq n) ^ 2 + coordNormSq (z_seq n - z'_seq n))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
        Tendsto (fun n : ℕ ↦ 2 * (M_diff - M₁) / ((n : ℝ) + 1)) atTop (𝓝 0))
      (fun _ ↦ add_nonneg (sq_nonneg _) (coordNormSq_nonneg _))
      fun n ↦ by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; linarith [hpen_le n]
  have hts_zero : Tendsto (fun n ↦ t_seq n - s_seq n) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n ↦ (t_seq n - s_seq n) ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpen_zero (fun _ ↦ sq_nonneg _)
        fun n ↦ le_add_of_nonneg_right (coordNormSq_nonneg _)
    rw [Metric.tendsto_nhds] at hsq ⊢; intro ε hε
    refine (hsq (ε ^ 2) (sq_pos_of_pos hε)).mono fun n hn ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_sq] at hn; rw [Real.dist_eq, sub_zero]
    exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hn hε.le)
  have hzz_zero : Tendsto (fun n ↦ z_seq n - z'_seq n) atTop (𝓝 0) :=
    tendsto_zero_of_tendsto_coordNormSq
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpen_zero
        (fun _ ↦ coordNormSq_nonneg _) fun n ↦ le_add_of_nonneg_left (sq_nonneg _))
  obtain ⟨⟨⟨t_bar, s_bar⟩, ⟨z_bar, z'_bar⟩⟩, hbar_mem, σ, hσ_mono, hσ_lim⟩ :=
    hK_comp.isSeqCompact fun n ↦ hq_mem n
  have ht_sub : Tendsto (fun k ↦ t_seq (σ k)) atTop (𝓝 t_bar) :=
    (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp hσ_lim
  have hs_sub : Tendsto (fun k ↦ s_seq (σ k)) atTop (𝓝 s_bar) :=
    (continuous_snd.comp continuous_fst).continuousAt.tendsto.comp hσ_lim
  have hz_sub : Tendsto (fun k ↦ z_seq (σ k)) atTop (𝓝 z_bar) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hσ_lim
  have hz'_sub : Tendsto (fun k ↦ z'_seq (σ k)) atTop (𝓝 z'_bar) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hσ_lim
  have hts_eq : t_bar = s_bar := sub_eq_zero.mp <|
    tendsto_nhds_unique (ht_sub.sub hs_sub) (hts_zero.comp hσ_mono.tendsto_atTop)
  have hzz_eq : z_bar = z'_bar := sub_eq_zero.mp <|
    tendsto_nhds_unique (hz_sub.sub hz'_sub) (hzz_zero.comp hσ_mono.tendsto_atTop)
  have hx_sub : Tendsto (fun k ↦ φ.symm (z_seq (σ k))) atTop (𝓝 (φ.symm z_bar)) :=
    (hsymm_cont.continuousWithinAt hbar_mem.2.1).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hz_sub, Eventually.of_forall fun k ↦ (hq_mem (σ k)).2.1⟩)
  have hy_sub : Tendsto (fun k ↦ φ.symm (z'_seq (σ k))) atTop (𝓝 (φ.symm z'_bar)) :=
    (hsymm_cont.continuousWithinAt hbar_mem.2.2).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hz'_sub, Eventually.of_forall fun k ↦ (hq_mem (σ k)).2.2⟩)
  have hw₁_sub_lim : Tendsto (fun k ↦ w₁ (φ.symm (z_seq (σ k)), t_seq (σ k))) atTop
      (𝓝 (w₁ (φ.symm z_bar, t_bar))) :=
    ((hw₁_T₁.mono (prod_mono Subset.rfl (Icc_subset_Icc_right hT₂_lt_T₁.le))).continuousWithinAt
      ⟨mem_univ _, hbar_mem.1.1⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hx_sub.prodMk_nhds ht_sub, Eventually.of_forall fun k ↦ ⟨mem_univ _, (hq_mem (σ k)).1.1⟩⟩)
  have hw₂_sub_lim : Tendsto (fun k ↦ w₂ (φ.symm (z'_seq (σ k)), s_seq (σ k))) atTop
      (𝓝 (w₂ (φ.symm z'_bar, s_bar))) :=
    ((hw₂_T₁.mono (prod_mono Subset.rfl (Icc_subset_Icc_right hT₂_lt_T₁.le))).continuousWithinAt
      ⟨mem_univ _, hbar_mem.1.2⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hy_sub.prodMk_nhds hs_sub, Eventually.of_forall fun k ↦ ⟨mem_univ _, (hq_mem (σ k)).1.2⟩⟩)
  have hbar_sub_lim : Tendsto (fun k ↦ δ / (T₁ - t_seq (σ k))) atTop (𝓝 (δ / (T₁ - t_bar))) :=
    (hbar_cont.continuousWithinAt hbar_mem.1.1).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨ht_sub, Eventually.of_forall fun k ↦ (hq_mem (σ k)).1.1⟩)
  have hlim_val : Tendsto (fun k ↦ w₁ (φ.symm (z_seq (σ k)), t_seq (σ k)) -
      w₂ (φ.symm (z'_seq (σ k)), s_seq (σ k)) -
      ((t_seq (σ k) - t₀) ^ 2 + coordNormSq (z_seq (σ k) - c₀)) - δ / (T₁ - t_seq (σ k))) atTop
      (𝓝 (F (φ.symm z_bar, t_bar) - ((t_bar - t₀) ^ 2 + coordNormSq (z_bar - c₀)))) := by
    have h1 := ((hw₁_sub_lim.sub hw₂_sub_lim).sub
      (((ht_sub.sub (tendsto_const_nhds (x := t₀))).pow 2).add
        (coordNormSq_contDiff.continuous.continuousAt.tendsto.comp
          (hz_sub.sub (tendsto_const_nhds (x := c₀)))))).sub hbar_sub_lim
    rw [show w₁ (φ.symm z_bar, t_bar) - w₂ (φ.symm z'_bar, s_bar) -
        ((t_bar - t₀) ^ 2 + coordNormSq (z_bar - c₀)) - δ / (T₁ - t_bar) =
        F (φ.symm z_bar, t_bar) - ((t_bar - t₀) ^ 2 + coordNormSq (z_bar - c₀)) by
      dsimp only [F]; rw [hts_eq, hzz_eq]; ring] at h1
    exact h1
  have hge_M₁ : M₁ ≤ F (φ.symm z_bar, t_bar) - ((t_bar - t₀) ^ 2 + coordNormSq (z_bar - c₀)) := by
    refine ge_of_tendsto hlim_val (Eventually.of_forall fun k ↦ ?_)
    have h1 := hΨ_t₀ (σ k)
    have hnn : 0 ≤ (((σ k : ℝ) + 1) / 2) *
        ((t_seq (σ k) - s_seq (σ k)) ^ 2 + coordNormSq (z_seq (σ k) - z'_seq (σ k))) :=
      mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (coordNormSq_nonneg _))
    dsimp only [Ψ, t_seq, s_seq, z_seq, z'_seq] at h1 ⊢; linarith
  have hF_le_M₁ : F (φ.symm z_bar, t_bar) ≤ M₁ := ht₀x₀_max ⟨mem_univ _, hbar_mem.1.1⟩
  have ht_bar_eq : t_bar = t₀ := by
    by_contra hne
    linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne), coordNormSq_nonneg (z_bar - c₀)]
  have hs_bar_eq : s_bar = t₀ := hts_eq.symm.trans ht_bar_eq
  have hz_bar_eq : z_bar = c₀ := by
    by_contra hne; linarith [coordNormSq_pos (sub_ne_zero.mpr hne), sq_nonneg (t_bar - t₀)]
  have hz'_bar_eq : z'_bar = c₀ := hzz_eq.symm.trans hz_bar_eq
  have ht_lim : Tendsto (fun k ↦ t_seq (σ k)) atTop (𝓝 t₀) := ht_bar_eq ▸ ht_sub
  have hs_lim : Tendsto (fun k ↦ s_seq (σ k)) atTop (𝓝 t₀) := hs_bar_eq ▸ hs_sub
  have hz_lim : Tendsto (fun k ↦ z_seq (σ k)) atTop (𝓝 c₀) := hz_bar_eq ▸ hz_sub
  have hz'_lim : Tendsto (fun k ↦ z'_seq (σ k)) atTop (𝓝 c₀) := hz'_bar_eq ▸ hz'_sub
  have hev_int : ∀ᶠ k in atTop,
      t_seq (σ k) ∈ Ioo (t₀ / 2) T₂ ∧ s_seq (σ k) ∈ Ioo (t₀ / 2) T₂ ∧
      z_seq (σ k) ∈ ball c₀ r ∧ z'_seq (σ k) ∈ ball c₀ r :=
    (((ht_lim.eventually (Ioo_mem_nhds (half_lt_self ht₀_pos) ht₀_lt_T₂)).and
      (hs_lim.eventually (Ioo_mem_nhds (half_lt_self ht₀_pos) ht₀_lt_T₂))).and
      ((hz_lim.eventually (ball_mem_nhds c₀ hr)).and
      (hz'_lim.eventually (ball_mem_nhds c₀ hr)))).mono
      fun _ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨h1, h2, h3, h4⟩
  let a_seq : ℕ → ℝ := fun k ↦ ((σ k : ℝ) + 1) * (t_seq (σ k) - s_seq (σ k))
  let p_cov : ℕ → E →L[ℝ] ℝ := fun k ↦
    (((σ k : ℝ) + 1) / 2) • fderiv ℝ (coordNormSq (E := E)) (z_seq (σ k) - z'_seq (σ k))
  let q_cov : ℕ → E →L[ℝ] ℝ := fun k ↦ fderiv ℝ (coordNormSq (E := E)) (z_seq (σ k) - c₀)
  let x_seq : ℕ → M := fun k ↦ φ.symm (z_seq (σ k))
  let y_seq : ℕ → M := fun k ↦ φ.symm (z'_seq (σ k))
  have ha_bdd : ∃ L_t : ℝ, ∀ᶠ k in atTop, |a_seq k| ≤ L_t := by
    rcases htlip with hlip1 | hlip2
    · obtain ⟨K₁, hK₁⟩ := hlip1 (t₀ / 2) T₂ (half_pos ht₀_pos) (by linarith)
      refine ⟨2 * (K₁ : ℝ) + 4 * T₂ + 2 * δ / (T₁ - T₂) ^ 2, ?_⟩
      filter_upwards [hev_int] with k ⟨ht_k, hs_k, _, _⟩
      have hmax_s : Ψ (σ k) ((s_seq (σ k), s_seq (σ k)), (z_seq (σ k), z'_seq (σ k))) ≤
          Ψ (σ k) (q_seq (σ k)) :=
        hq_max (σ k) ⟨⟨(hq_mem (σ k)).1.2, (hq_mem (σ k)).1.2⟩, (hq_mem (σ k)).2⟩
      have hdiff1 : w₁ (x_seq k, t_seq (σ k)) - w₁ (x_seq k, s_seq (σ k)) ≤
          (K₁ : ℝ) * |t_seq (σ k) - s_seq (σ k)| := by
        have h1 := (hK₁ (x_seq k)).dist_le_mul (t_seq (σ k)) ⟨ht_k.1.le, ht_k.2.le⟩
          (s_seq (σ k)) ⟨hs_k.1.le, hs_k.2.le⟩
        rw [Real.dist_eq, Real.dist_eq] at h1; exact (abs_le.mp h1).2
      have hsq_diff : (s_seq (σ k) - t₀) ^ 2 - (t_seq (σ k) - t₀) ^ 2 ≤
          2 * T₂ * |t_seq (σ k) - s_seq (σ k)| := by
        have hfact : (s_seq (σ k) - t₀) ^ 2 - (t_seq (σ k) - t₀) ^ 2 =
            -(t_seq (σ k) + s_seq (σ k) - 2 * t₀) * (t_seq (σ k) - s_seq (σ k)) := by ring
        rw [hfact]
        have habs : |-(t_seq (σ k) + s_seq (σ k) - 2 * t₀)| ≤ 2 * T₂ := by
          rw [abs_neg, abs_le]; constructor <;> linarith [ht_k.1, ht_k.2, hs_k.1, hs_k.2]
        calc -(t_seq (σ k) + s_seq (σ k) - 2 * t₀) * (t_seq (σ k) - s_seq (σ k))
            ≤ |-(t_seq (σ k) + s_seq (σ k) - 2 * t₀) * (t_seq (σ k) - s_seq (σ k))| := le_abs_self _
          _ = |-(t_seq (σ k) + s_seq (σ k) - 2 * t₀)| * |t_seq (σ k) - s_seq (σ k)| := abs_mul _ _
          _ ≤ 2 * T₂ * |t_seq (σ k) - s_seq (σ k)| := by gcongr
      have hbar_diff : δ / (T₁ - s_seq (σ k)) - δ / (T₁ - t_seq (σ k)) ≤
          (δ / (T₁ - T₂) ^ 2) * |t_seq (σ k) - s_seq (σ k)| := by
        have hpos1 : 0 < T₁ - t_seq (σ k) := by linarith [ht_k.2]
        have hpos2 : 0 < T₁ - s_seq (σ k) := by linarith [hs_k.2]
        have hpos3 : 0 < T₁ - T₂ := sub_pos.mpr hT₂_lt_T₁
        have heq : δ / (T₁ - s_seq (σ k)) - δ / (T₁ - t_seq (σ k)) =
            δ * (s_seq (σ k) - t_seq (σ k)) / ((T₁ - s_seq (σ k)) * (T₁ - t_seq (σ k))) := by
          field_simp [hpos1.ne', hpos2.ne']; ring
        rw [heq]
        have hden : (T₁ - T₂) ^ 2 ≤ (T₁ - s_seq (σ k)) * (T₁ - t_seq (σ k)) := by
          rw [sq]; exact mul_le_mul (by linarith [hs_k.2]) (by linarith [ht_k.2]) hpos3.le hpos2.le
        have hnum : δ * (s_seq (σ k) - t_seq (σ k)) ≤ δ * |t_seq (σ k) - s_seq (σ k)| := by
          rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_left (le_abs_self _) hδ_pos.le
        calc δ * (s_seq (σ k) - t_seq (σ k)) / ((T₁ - s_seq (σ k)) * (T₁ - t_seq (σ k)))
            ≤ δ * |t_seq (σ k) - s_seq (σ k)| / ((T₁ - s_seq (σ k)) * (T₁ - t_seq (σ k))) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ ≤ δ * |t_seq (σ k) - s_seq (σ k)| / (T₁ - T₂) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = (δ / (T₁ - T₂) ^ 2) * |t_seq (σ k) - s_seq (σ k)| := by ring
      have hquad : (((σ k : ℝ) + 1) / 2) * (t_seq (σ k) - s_seq (σ k)) ^ 2 ≤
          ((K₁ : ℝ) + 2 * T₂ + δ / (T₁ - T₂) ^ 2) * |t_seq (σ k) - s_seq (σ k)| := by
        dsimp only [Ψ, t_seq, s_seq, z_seq, z'_seq, x_seq] at hmax_s hdiff1 hsq_diff hbar_diff ⊢
        simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
          at hmax_s
        linarith
      by_cases h0 : t_seq (σ k) - s_seq (σ k) = 0
      · simp only [a_seq, h0, mul_zero, abs_zero]
        have hpos_bar : 0 ≤ 2 * δ / (T₁ - T₂) ^ 2 := by positivity
        linarith [show (0 : ℝ) ≤ (K₁ : ℝ) from K₁.coe_nonneg, ht₀_pos, ht₀_lt_T₂]
      · have hpos_abs : 0 < |t_seq (σ k) - s_seq (σ k)| := abs_pos.mpr h0
        have hsq_eq : (t_seq (σ k) - s_seq (σ k)) ^ 2 =
            |t_seq (σ k) - s_seq (σ k)| * |t_seq (σ k) - s_seq (σ k)| := by rw [← sq, sq_abs]
        rw [hsq_eq] at hquad
        have hdiv := le_of_mul_le_mul_right (by linarith :
          (((σ k : ℝ) + 1) / 2 * |t_seq (σ k) - s_seq (σ k)|) * |t_seq (σ k) - s_seq (σ k)| ≤
          ((K₁ : ℝ) + 2 * T₂ + δ / (T₁ - T₂) ^ 2) * |t_seq (σ k) - s_seq (σ k)|) hpos_abs
        dsimp only [a_seq]
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (σ k : ℝ) + 1)]
        have hle_mul : ((σ k : ℝ) + 1) * |t_seq (σ k) - s_seq (σ k)| ≤
            2 * ((K₁ : ℝ) + 2 * T₂ + δ / (T₁ - T₂) ^ 2) := by linarith
        linarith [show 2 * ((K₁ : ℝ) + 2 * T₂ + δ / (T₁ - T₂) ^ 2) =
          2 * (K₁ : ℝ) + 4 * T₂ + 2 * δ / (T₁ - T₂) ^ 2 by ring]
    · obtain ⟨K₂, hK₂⟩ := hlip2 (t₀ / 2) T₂ (half_pos ht₀_pos) (by linarith)
      refine ⟨2 * (K₂ : ℝ), ?_⟩
      filter_upwards [hev_int] with k ⟨ht_k, hs_k, _, _⟩
      have hmax_t : Ψ (σ k) ((t_seq (σ k), t_seq (σ k)), (z_seq (σ k), z'_seq (σ k))) ≤
          Ψ (σ k) (q_seq (σ k)) :=
        hq_max (σ k) ⟨⟨(hq_mem (σ k)).1.1, (hq_mem (σ k)).1.1⟩, (hq_mem (σ k)).2⟩
      have hdiff2 : w₂ (y_seq k, t_seq (σ k)) - w₂ (y_seq k, s_seq (σ k)) ≤
          (K₂ : ℝ) * |t_seq (σ k) - s_seq (σ k)| := by
        have h1 := (hK₂ (y_seq k)).dist_le_mul (t_seq (σ k)) ⟨ht_k.1.le, ht_k.2.le⟩
          (s_seq (σ k)) ⟨hs_k.1.le, hs_k.2.le⟩
        rw [Real.dist_eq, Real.dist_eq] at h1; exact (abs_le.mp h1).2
      have hquad : (((σ k : ℝ) + 1) / 2) * (t_seq (σ k) - s_seq (σ k)) ^ 2 ≤
          (K₂ : ℝ) * |t_seq (σ k) - s_seq (σ k)| := by
        dsimp only [Ψ, t_seq, s_seq, z_seq, z'_seq, y_seq] at hmax_t hdiff2 ⊢
        simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
          at hmax_t
        linarith
      by_cases h0 : t_seq (σ k) - s_seq (σ k) = 0
      · simp only [a_seq, h0, mul_zero, abs_zero]; positivity
      · have hpos_abs : 0 < |t_seq (σ k) - s_seq (σ k)| := abs_pos.mpr h0
        have hsq_eq : (t_seq (σ k) - s_seq (σ k)) ^ 2 =
            |t_seq (σ k) - s_seq (σ k)| * |t_seq (σ k) - s_seq (σ k)| := by rw [← sq, sq_abs]
        rw [hsq_eq] at hquad
        have hdiv := le_of_mul_le_mul_right (by linarith :
          (((σ k : ℝ) + 1) / 2 * |t_seq (σ k) - s_seq (σ k)|) * |t_seq (σ k) - s_seq (σ k)| ≤
          (K₂ : ℝ) * |t_seq (σ k) - s_seq (σ k)|) hpos_abs
        dsimp only [a_seq]
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (σ k : ℝ) + 1)]; linarith
  have hsub_ineq : ∀ᶠ k in atTop,
      a_seq k + 2 * (t_seq (σ k) - t₀) + δ / (T₁ - t_seq (σ k)) ^ 2 +
        H (TotalSpace.mk' (E →L[ℝ] ℝ) (x_seq k)
          ((p_cov k + q_cov k) ∘L T_bdl.continuousLinearMapAt ℝ (x_seq k))) ≤ 0 := by
    filter_upwards [hev_int] with k ⟨ht_k, _, hz_ball, _⟩
    have hz_cb := (hq_mem (σ k)).2.1
    have hx_src : x_seq k ∈ (chartAt H_mod x₀).source := (hcb_sub ⟨z_seq (σ k), hz_cb, rfl⟩).1
    have ht_pos : 0 < t_seq (σ k) := (half_pos ht₀_pos).trans ht_k.1
    have ht_lt_T₁ : t_seq (σ k) < T₁ := ht_k.2.trans hT₂_lt_T₁
    let g₁_x : E → ℝ := fun e ↦
      (((σ k : ℝ) + 1) / 2) * coordNormSq (e - z'_seq (σ k)) + coordNormSq (e - c₀)
    let g₁_t : ℝ → ℝ := fun t ↦
      w₂ (y_seq k, s_seq (σ k)) + (((σ k : ℝ) + 1) / 2) * (t - s_seq (σ k)) ^ 2 +
        (t - t₀) ^ 2 + δ / (T₁ - t)
    let φ₁ : M × ℝ → ℝ := fun p ↦ g₁_x (φ p.1) + g₁_t p.2
    have hg₁x_c1 : ContMDiffAt I 𝓘(ℝ) 1 (g₁_x ∘ φ) (x_seq k) :=
      ((contDiff_const.mul ((coordNormSq_contDiff (E := E)).of_le (by simp) |>.comp
        (contDiff_id.sub contDiff_const))).add ((coordNormSq_contDiff (E := E)).of_le (by simp)
        |>.comp (contDiff_id.sub contDiff_const))).contDiffAt.contMDiffAt.comp (x_seq k)
        ((contMDiffOn_extChartAt (I := I) (n := (1 : ℕ∞ω)) (x := x₀) (x_seq k) hx_src).contMDiffAt
          ((chartAt H_mod x₀).open_source.mem_nhds hx_src))
    have hg₁t_c1 : ContDiffAt ℝ 1 g₁_t (t_seq (σ k)) :=
      (((contDiffAt_const.add
        (contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).pow 2))).add
        ((contDiffAt_id.sub contDiffAt_const).pow 2)).add
        (contDiffAt_const.div (contDiffAt_const.sub contDiffAt_id)
          (sub_ne_zero.mpr (ne_of_gt ht_lt_T₁))))
    have hφ₁_c1 : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) 1 φ₁ (x_seq k, t_seq (σ k)) :=
      (hg₁x_c1.comp (x_seq k, t_seq (σ k)) contMDiffAt_fst).add
        (hg₁t_c1.contMDiffAt.comp (x_seq k, t_seq (σ k)) contMDiffAt_snd)
    have hφ₁_max : IsLocalMax (fun p ↦ w₁ p - φ₁ p) (x_seq k, t_seq (σ k)) := by
      filter_upwards [prod_mem_nhds
        (image_ball_mem_nhds x₀ hcb_tgt hz_cb hz_ball hx_src)
        (Ioo_mem_nhds ht_k.1 ht_k.2)] with p ⟨⟨v, hv, hvp⟩, hpt⟩
      change w₁ (p.1, p.2) - φ₁ (p.1, p.2) ≤ w₁ (x_seq k, t_seq (σ k)) - φ₁ (x_seq k, t_seq (σ k))
      rw [← hvp]
      have hv_c₀ : v ∈ closedBall c₀ r := ball_subset_closedBall (by simpa [c₀, φ] using hv)
      have hpt_Icc : p.2 ∈ Icc 0 T₂ :=
        ⟨(half_pos ht₀_pos).le.trans hpt.1.le, hpt.2.le⟩
      let q_cand : (ℝ × ℝ) × (E × E) := ((p.2, s_seq (σ k)), (v, z'_seq (σ k)))
      have hq_cand : q_cand ∈ K_prod :=
        ⟨⟨hpt_Icc, (hq_mem (σ k)).1.2⟩, ⟨hv_c₀, (hq_mem (σ k)).2.2⟩⟩
      have hle : Ψ (σ k) q_cand ≤ Ψ (σ k) (q_seq (σ k)) := hq_max (σ k) hq_cand
      have hrv : φ (φ.symm v) = v := φ.right_inv (hcb_tgt hv_c₀)
      have hrz : φ (x_seq k) = z_seq (σ k) := φ.right_inv (hcb_tgt hz_cb)
      dsimp only [Ψ, q_cand, φ₁, g₁_x, g₁_t, x_seq, y_seq, t_seq, s_seq, z_seq, z'_seq]
        at hle hrz ⊢
      rw [hrv, hrz]; linarith
    have hdt₁ : deriv (fun t ↦ φ₁ (x_seq k, t)) (t_seq (σ k)) =
        a_seq k + 2 * (t_seq (σ k) - t₀) + δ / (T₁ - t_seq (σ k)) ^ 2 := by
      have hd_bar : HasDerivAt (fun t : ℝ ↦ δ / (T₁ - t)) (δ / (T₁ - t_seq (σ k)) ^ 2)
          (t_seq (σ k)) := by
        have h1 : HasDerivAt (fun t : ℝ ↦ δ / (T₁ - t))
            ((0 * (T₁ - t_seq (σ k)) - δ * (0 - 1)) / (T₁ - t_seq (σ k)) ^ 2)
            (t_seq (σ k)) :=
          (hasDerivAt_const (t_seq (σ k)) δ).div
            ((hasDerivAt_const (t_seq (σ k)) T₁).sub (hasDerivAt_id (t_seq (σ k))))
            (sub_ne_zero.mpr (ne_of_gt ht_lt_T₁))
        convert h1 using 1; ring
      have hd_t : HasDerivAt g₁_t
          (a_seq k + 2 * (t_seq (σ k) - t₀) + δ / (T₁ - t_seq (σ k)) ^ 2) (t_seq (σ k)) := by
        have hsq1 := ((hasDerivAt_id (t_seq (σ k))).sub_const (s_seq (σ k))).pow 2
        have hsq2 := ((hasDerivAt_id (t_seq (σ k))).sub_const t₀).pow 2
        have hall := (((hasDerivAt_const (t_seq (σ k)) (w₂ (y_seq k, s_seq (σ k)))).add
          (hsq1.const_mul (((σ k : ℝ) + 1) / 2))).add hsq2).add hd_bar
        refine hall.congr_deriv ?_
        have hpow1 : ∀ u : ℝ, u ^ (2 - 1) = u := fun u ↦ by simp
        dsimp only [a_seq]; simp only [id_eq, hpow1]; ring
      exact (hd_t.const_add (g₁_x (φ (x_seq k)))).deriv
    have hdx₁ : (TotalSpace.mk' (E →L[ℝ] ℝ) (x_seq k)
        (mfderiv I 𝓘(ℝ) (fun x ↦ φ₁ (x, t_seq (σ k))) (x_seq k)) : CotangentBundle I M) =
        TotalSpace.mk' (E →L[ℝ] ℝ) (x_seq k)
          ((p_cov k + q_cov k) ∘L T_bdl.continuousLinearMapAt ℝ (x_seq k)) := by
      have hrz : φ (x_seq k) = z_seq (σ k) := φ.right_inv (hcb_tgt hz_cb)
      have hfd_g₁ : HasFDerivAt (fun e : E ↦ g₁_x e + g₁_t (t_seq (σ k))) (p_cov k + q_cov k)
          (φ (x_seq k)) := by
        have ha := (((hasFDerivAt_coordNormSq (φ (x_seq k) - z'_seq (σ k))).comp (φ (x_seq k))
          ((hasFDerivAt_id (φ (x_seq k))).sub_const (z'_seq (σ k)))).const_mul
          (((σ k : ℝ) + 1) / 2)).congr_fderiv (by
            rw [ContinuousLinearMap.comp_id,
              ← (hasFDerivAt_coordNormSq (φ (x_seq k) - z'_seq (σ k))).fderiv, hrz])
        have hb := ((hasFDerivAt_coordNormSq (φ (x_seq k) - c₀)).comp (φ (x_seq k))
          ((hasFDerivAt_id (φ (x_seq k))).sub_const c₀)).congr_fderiv (by
            rw [ContinuousLinearMap.comp_id,
              ← (hasFDerivAt_coordNormSq (φ (x_seq k) - c₀)).fderiv, hrz])
        have hsum : HasFDerivAt (fun e : E ↦ g₁_x e + g₁_t (t_seq (σ k)))
            (p_cov k + q_cov k + 0) (φ (x_seq k)) :=
          HasFDerivAt.fun_add (HasFDerivAt.fun_add ha hb)
            (hasFDerivAt_const (g₁_t (t_seq (σ k))) (φ (x_seq k)))
        simpa only [add_zero] using hsum
      exact mk_mfderiv_comp_extChartAt_eq hx_src hfd_g₁
    have h0 := (isEvolutiveHJSubsolution_iff.mp hw₁_sub)
      (x_seq k) (t_seq (σ k)) ht_pos φ₁ hφ₁_c1 hφ₁_max
    rwa [hdt₁, hdx₁] at h0
  have hsup_ineq : ∀ᶠ k in atTop,
      0 ≤ a_seq k + H (TotalSpace.mk' (E →L[ℝ] ℝ) (y_seq k)
        (p_cov k ∘L T_bdl.continuousLinearMapAt ℝ (y_seq k))) := by
    filter_upwards [hev_int] with k ⟨_, hs_k, _, hz'_ball⟩
    have hz'_cb := (hq_mem (σ k)).2.2
    have hy_src : y_seq k ∈ (chartAt H_mod x₀).source := (hcb_sub ⟨z'_seq (σ k), hz'_cb, rfl⟩).1
    have hs_pos : 0 < s_seq (σ k) := (half_pos ht₀_pos).trans hs_k.1
    let g₂_x : E → ℝ := fun e ↦ -(((σ k : ℝ) + 1) / 2) * coordNormSq (z_seq (σ k) - e)
    let g₂_s : ℝ → ℝ := fun s ↦
      w₁ (x_seq k, t_seq (σ k)) - (((σ k : ℝ) + 1) / 2) * (t_seq (σ k) - s) ^ 2 -
        ((t_seq (σ k) - t₀) ^ 2 + coordNormSq (z_seq (σ k) - c₀)) - δ / (T₁ - t_seq (σ k))
    let ψ₂ : M × ℝ → ℝ := fun p ↦ g₂_x (φ p.1) + g₂_s p.2
    have hg₂x_c1 : ContMDiffAt I 𝓘(ℝ) 1 (g₂_x ∘ φ) (y_seq k) :=
      (contDiff_const.mul ((coordNormSq_contDiff (E := E)).of_le (by simp) |>.comp
        (contDiff_const.sub contDiff_id))).contDiffAt.contMDiffAt.comp (y_seq k)
        ((contMDiffOn_extChartAt (I := I) (n := (1 : ℕ∞ω)) (x := x₀) (y_seq k) hy_src).contMDiffAt
          ((chartAt H_mod x₀).open_source.mem_nhds hy_src))
    have hg₂s_c1 : ContDiffAt ℝ 1 g₂_s (s_seq (σ k)) :=
      (((contDiffAt_const.sub
        (contDiffAt_const.mul ((contDiffAt_const.sub contDiffAt_id).pow 2))).sub
        contDiffAt_const).sub contDiffAt_const)
    have hψ₂_c1 : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) 1 ψ₂ (y_seq k, s_seq (σ k)) :=
      (hg₂x_c1.comp (y_seq k, s_seq (σ k)) contMDiffAt_fst).add
        (hg₂s_c1.contMDiffAt.comp (y_seq k, s_seq (σ k)) contMDiffAt_snd)
    have hψ₂_min : IsLocalMin (fun p ↦ w₂ p - ψ₂ p) (y_seq k, s_seq (σ k)) := by
      filter_upwards [prod_mem_nhds
        (image_ball_mem_nhds x₀ hcb_tgt hz'_cb hz'_ball hy_src)
        (Ioo_mem_nhds hs_k.1 hs_k.2)] with p ⟨⟨v, hv, hvp⟩, hps⟩
      change w₂ (y_seq k, s_seq (σ k)) - ψ₂ (y_seq k, s_seq (σ k)) ≤ w₂ (p.1, p.2) - ψ₂ (p.1, p.2)
      rw [← hvp]
      have hv_c₀ : v ∈ closedBall c₀ r := ball_subset_closedBall (by simpa [c₀, φ] using hv)
      have hps_Icc : p.2 ∈ Icc 0 T₂ :=
        ⟨(half_pos ht₀_pos).le.trans hps.1.le, hps.2.le⟩
      let q_cand : (ℝ × ℝ) × (E × E) := ((t_seq (σ k), p.2), (z_seq (σ k), v))
      have hq_cand : q_cand ∈ K_prod :=
        ⟨⟨(hq_mem (σ k)).1.1, hps_Icc⟩, ⟨(hq_mem (σ k)).2.1, hv_c₀⟩⟩
      have hle : Ψ (σ k) q_cand ≤ Ψ (σ k) (q_seq (σ k)) := hq_max (σ k) hq_cand
      have hrv : φ (φ.symm v) = v := φ.right_inv (hcb_tgt hv_c₀)
      have hrw : φ (y_seq k) = z'_seq (σ k) := φ.right_inv (hcb_tgt hz'_cb)
      dsimp only [Ψ, q_cand, ψ₂, g₂_x, g₂_s, x_seq, y_seq, t_seq, s_seq, z_seq, z'_seq]
        at hle hrw ⊢
      rw [hrv, hrw]; linarith
    have hdt₂ : deriv (fun s ↦ ψ₂ (y_seq k, s)) (s_seq (σ k)) = a_seq k := by
      have hsq := ((hasDerivAt_const (s_seq (σ k)) (t_seq (σ k))).sub
        (hasDerivAt_id (s_seq (σ k)))).pow 2
      have hd_s : HasDerivAt g₂_s (a_seq k) (s_seq (σ k)) := by
        have hall := (((hasDerivAt_const (s_seq (σ k)) (w₁ (x_seq k, t_seq (σ k)))).sub
          (hsq.const_mul (((σ k : ℝ) + 1) / 2))).sub_const
            ((t_seq (σ k) - t₀) ^ 2 + coordNormSq (z_seq (σ k) - c₀))).sub_const
          (δ / (T₁ - t_seq (σ k)))
        refine hall.congr_deriv ?_
        have hpow1 : ∀ u : ℝ, u ^ (2 - 1) = u := fun u ↦ by simp
        dsimp only [a_seq]; simp only [Pi.sub_apply, id_eq, hpow1]; ring
      exact (hd_s.const_add (g₂_x (φ (y_seq k)))).deriv
    have hdx₂ : (TotalSpace.mk' (E →L[ℝ] ℝ) (y_seq k)
        (mfderiv I 𝓘(ℝ) (fun x ↦ ψ₂ (x, s_seq (σ k))) (y_seq k)) : CotangentBundle I M) =
        TotalSpace.mk' (E →L[ℝ] ℝ) (y_seq k)
          (p_cov k ∘L T_bdl.continuousLinearMapAt ℝ (y_seq k)) := by
      have hrw : φ (y_seq k) = z'_seq (σ k) := φ.right_inv (hcb_tgt hz'_cb)
      have hfn : (fun e : E ↦ g₂_x e + g₂_s (s_seq (σ k))) = fun e : E ↦
          -(((σ k : ℝ) + 1) / 2) * coordNormSq (e - z_seq (σ k)) + g₂_s (s_seq (σ k)) := by
        ext e; dsimp only [g₂_x]
        rw [show z_seq (σ k) - e = -(e - z_seq (σ k)) by abel, coordNormSq_neg]
      have hfd_g₂ : HasFDerivAt (fun e : E ↦ g₂_x e + g₂_s (s_seq (σ k))) (p_cov k)
          (φ (y_seq k)) := by
        rw [hfn]
        have hneg : fderiv ℝ (coordNormSq (E := E)) (z'_seq (σ k) - z_seq (σ k)) =
            -fderiv ℝ (coordNormSq (E := E)) (z_seq (σ k) - z'_seq (σ k)) := by
          rw [show z'_seq (σ k) - z_seq (σ k) = -(z_seq (σ k) - z'_seq (σ k)) by abel,
            fderiv_coordNormSq_neg]
        have ha : HasFDerivAt (fun e : E ↦
            -(((σ k : ℝ) + 1) / 2) * coordNormSq (e - z_seq (σ k))) (p_cov k) (φ (y_seq k)) := by
          refine (((hasFDerivAt_coordNormSq (φ (y_seq k) - z_seq (σ k))).comp (φ (y_seq k))
            ((hasFDerivAt_id (φ (y_seq k))).sub_const (z_seq (σ k)))).const_mul
            (-(((σ k : ℝ) + 1) / 2))).congr_fderiv ?_
          rw [ContinuousLinearMap.comp_id,
            ← (hasFDerivAt_coordNormSq (φ (y_seq k) - z_seq (σ k))).fderiv, hrw, hneg,
            neg_smul, smul_neg, neg_neg]
        have hsum : HasFDerivAt (fun e : E ↦
            -(((σ k : ℝ) + 1) / 2) * coordNormSq (e - z_seq (σ k)) + g₂_s (s_seq (σ k)))
            (p_cov k + 0) (φ (y_seq k)) :=
          HasFDerivAt.fun_add ha (hasFDerivAt_const (g₂_s (s_seq (σ k))) (φ (y_seq k)))
        simpa only [add_zero] using hsum
      exact mk_mfderiv_comp_extChartAt_eq hy_src hfd_g₂
    have h0 := (isEvolutiveHJSupersolution_iff.mp hw₂_sup)
      (y_seq k) (s_seq (σ k)) hs_pos ψ₂ hψ₂_c1 hψ₂_min
    rwa [hdt₂, hdx₂] at h0
  have hq_lim_all : Tendsto q_cov atTop (𝓝 0) := by
    have hzc : Tendsto (fun k ↦ z_seq (σ k) - c₀) atTop (𝓝 0) := by
      simpa only [sub_self] using hz_lim.sub (tendsto_const_nhds (x := c₀))
    have hc := (continuous_fderiv_coordNormSq (E := E)).continuousAt.tendsto.comp hzc
    rwa [fderiv_coordNormSq_zero] at hc
  obtain ⟨L_t, ha_ev⟩ := ha_bdd
  have hp_bdd : ∃ K_p : ℝ, ∀ᶠ k in atTop, ‖p_cov k‖ ≤ K_p := by
    have hq_bdd : ∀ᶠ k in atTop, ‖q_cov k‖ ≤ 1 :=
      (hq_lim_all.eventually (Metric.ball_mem_nhds 0 one_pos)).mono fun k hk ↦ by
        simpa [mem_ball, dist_zero_right] using hk.le
    let C_H : ℝ := L_t + 2 * T₂
    refine ⟨max 0 (coercivityBound I H C_H) * C₁ + 1, ?_⟩
    filter_upwards [hsub_ineq, hq_bdd, ha_ev, hev_int] with k hk_H hk_q hk_a ⟨ht_k, _, _, _⟩
    have hx_mem := hcb_sub ⟨z_seq (σ k), (hq_mem (σ k)).2.1, rfl⟩
    have hx_T : x_seq k ∈ T_bdl.baseSet := by simpa [T_bdl] using hx_mem.1
    have hbar_nn : 0 ≤ δ / (T₁ - t_seq (σ k)) ^ 2 := div_nonneg hδ_pos.le (sq_nonneg _)
    have hk_H' : H (TotalSpace.mk' (E →L[ℝ] ℝ) (x_seq k)
        ((p_cov k + q_cov k) ∘L T_bdl.continuousLinearMapAt ℝ (x_seq k))) ≤ C_H := by
      have ha_lb := (abs_le.mp hk_a).1
      dsimp only [C_H]; linarith [ht_k.1, ht_k.2]
    have hnorm_cov : ‖((p_cov k + q_cov k) ∘L T_bdl.continuousLinearMapAt ℝ (x_seq k) :
        TangentSpace I (x_seq k) →L[ℝ] ℝ)‖ ≤ max 0 (coercivityBound I H C_H) :=
      (norm_le_coercivityBound hH_sup hk_H').trans (le_max_right _ _)
    have hcomp_id : p_cov k + q_cov k =
        ((p_cov k + q_cov k) ∘L T_bdl.continuousLinearMapAt ℝ (x_seq k)) ∘L
          T_bdl.symmL ℝ (x_seq k) := by ext v; simp [T_bdl.continuousLinearMapAt_symmL hx_T v]
    have hpq_norm : ‖p_cov k + q_cov k‖ ≤ max 0 (coercivityBound I H C_H) * C₁ := by
      rw [hcomp_id]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hnorm_cov hx_mem.2.le (norm_nonneg _) (le_max_left _ _))
    have htri : ‖p_cov k‖ ≤ ‖p_cov k + q_cov k‖ + ‖q_cov k‖ := by
      simpa using norm_sub_le (p_cov k + q_cov k) (q_cov k)
    linarith
  obtain ⟨K_p, hp_ev⟩ := hp_bdd; obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hp_ev
  obtain ⟨p_bar, _, τ, hτ_mono, hτ_lim⟩ := (isCompact_closedBall (0 : E →L[ℝ] ℝ) K_p).isSeqCompact
    (fun k ↦ by simpa [mem_closedBall, dist_zero_right] using hN₀ (k + N₀) (Nat.le_add_left N₀ k))
  let idx : ℕ → ℕ := fun m ↦ τ m + N₀
  have hidx_top : Tendsto idx atTop atTop := Filter.tendsto_atTop.mpr fun b ↦
    (Filter.tendsto_atTop.mp hτ_mono.tendsto_atTop b).mono fun m hm ↦
      hm.trans (Nat.le_add_right _ _)
  have hx_lim : Tendsto (fun m ↦ x_seq (idx m)) atTop (𝓝 x₀) := by
    have h0 : Tendsto (fun m ↦ φ.symm (z_seq (σ (idx m)))) atTop (𝓝 (φ.symm c₀)) :=
      (hsymm_cont.continuousWithinAt hc₀_cb).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hz_lim.comp hidx_top, Eventually.of_forall fun m ↦ (hq_mem (σ (idx m))).2.1⟩)
    rwa [hc₀_symm] at h0
  have hy_lim : Tendsto (fun m ↦ y_seq (idx m)) atTop (𝓝 x₀) := by
    have h0 : Tendsto (fun m ↦ φ.symm (z'_seq (σ (idx m)))) atTop (𝓝 (φ.symm c₀)) :=
      (hsymm_cont.continuousWithinAt hc₀_cb).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hz'_lim.comp hidx_top, Eventually.of_forall fun m ↦ (hq_mem (σ (idx m))).2.2⟩)
    rwa [hc₀_symm] at h0
  have hpq_lim : Tendsto (fun m ↦ p_cov (idx m) + q_cov (idx m)) atTop (𝓝 p_bar) := by
    simpa only [add_zero, Function.comp_apply] using hτ_lim.add (hq_lim_all.comp hidx_top)
  have hec_cont : ContinuousWithinAt (fun z : M × (E →L[ℝ] ℝ) ↦
      (TotalSpace.mk' (E →L[ℝ] ℝ) z.1 (ec.symm z.1 z.2) : CotangentBundle I M))
      (ec.baseSet ×ˢ univ) (x₀, p_bar) :=
    ec.continuousOn_symm.continuousWithinAt
      ⟨FiberBundle.mem_baseSet_trivializationAt' x₀, mem_univ _⟩
  let z_lim : CotangentBundle I M := TotalSpace.mk x₀ (ec.symm x₀ p_bar)
  have hcov_lim : ∀ {a_s : ℕ → M} {r_s : ℕ → E →L[ℝ] ℝ},
      (∀ m, a_s m ∈ (chartAt H_mod x₀).source) →
      Tendsto a_s atTop (𝓝 x₀) → Tendsto r_s atTop (𝓝 p_bar) →
      Tendsto (fun m ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (a_s m)
        (r_s m ∘L T_bdl.continuousLinearMapAt ℝ (a_s m))) atTop (𝓝 z_lim) :=
    fun ha_src ha_lim hr_lim ↦ (hec_cont.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨ha_lim.prodMk_nhds hr_lim, Eventually.of_forall fun m ↦
        ⟨by simpa [ec] using ha_src m, mem_univ _⟩⟩)).congr fun m ↦
      ec_symm_eq_mk_comp (ha_src m) _
  have hcov_x_lim := hcov_lim
    (fun m ↦ (hcb_sub ⟨z_seq (σ (idx m)), (hq_mem (σ (idx m))).2.1, rfl⟩).1) hx_lim hpq_lim
  have hcov_y_lim := hcov_lim
    (fun m ↦ (hcb_sub ⟨z'_seq (σ (idx m)), (hq_mem (σ (idx m))).2.2, rfl⟩).1) hy_lim hτ_lim
  have hdiff_ev : ∀ᶠ m in atTop,
      2 * (t_seq (σ (idx m)) - t₀) + δ / (T₁ - t_seq (σ (idx m))) ^ 2 ≤
        H (TotalSpace.mk' (E →L[ℝ] ℝ) (y_seq (idx m))
            (p_cov (idx m) ∘L T_bdl.continuousLinearMapAt ℝ (y_seq (idx m)))) -
          H (TotalSpace.mk' (E →L[ℝ] ℝ) (x_seq (idx m))
            ((p_cov (idx m) + q_cov (idx m)) ∘L
              T_bdl.continuousLinearMapAt ℝ (x_seq (idx m)))) := by
    filter_upwards [hidx_top.eventually hsub_ineq, hidx_top.eventually hsup_ineq] with m h1 h2
    linarith
  have hlhs_lim : Tendsto (fun m ↦ 2 * (t_seq (σ (idx m)) - t₀) + δ / (T₁ - t_seq (σ (idx m))) ^ 2)
      atTop (𝓝 (δ / (T₁ - t₀) ^ 2)) := by
    have ht_idx : Tendsto (fun m ↦ t_seq (σ (idx m))) atTop (𝓝 t₀) := ht_lim.comp hidx_top
    have hbar_lim : Tendsto (fun m ↦ δ / (T₁ - t_seq (σ (idx m))) ^ 2) atTop
        (𝓝 (δ / (T₁ - t₀) ^ 2)) :=
      tendsto_const_nhds.div ((tendsto_const_nhds.sub ht_idx).pow 2)
        (pow_ne_zero 2 (sub_ne_zero.mpr (ne_of_gt (ht₀_lt_T₂.trans hT₂_lt_T₁))))
    have hlin : Tendsto (fun m ↦ 2 * (t_seq (σ (idx m)) - t₀)) atTop (𝓝 (2 * (t₀ - t₀))) :=
      (tendsto_const_nhds (x := (2 : ℝ))).mul (ht_idx.sub tendsto_const_nhds)
    simpa only [sub_self, mul_zero, zero_add] using hlin.add hbar_lim
  have hrhs_lim : Tendsto (fun m ↦
      H (TotalSpace.mk' (E →L[ℝ] ℝ) (y_seq (idx m))
          (p_cov (idx m) ∘L T_bdl.continuousLinearMapAt ℝ (y_seq (idx m)))) -
        H (TotalSpace.mk' (E →L[ℝ] ℝ) (x_seq (idx m))
          ((p_cov (idx m) + q_cov (idx m)) ∘L T_bdl.continuousLinearMapAt ℝ (x_seq (idx m)))))
      atTop (𝓝 0) := by
    simpa only [sub_self, Function.comp_apply] using
      (hH_cont.continuousAt.tendsto.comp hcov_y_lim).sub
        (hH_cont.continuousAt.tendsto.comp hcov_x_lim)
  have hcontr := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hdiff_ev
  have hpos_final : 0 < δ / (T₁ - t₀) ^ 2 :=
    div_pos hδ_pos (sq_pos_of_pos (sub_pos.mpr (ht₀_lt_T₂.trans hT₂_lt_T₁)))
  linarith

/-- **Unconditional evolutive comparison principle** for continuous fiberwise convex superlinear
Hamiltonians on compact finite-dimensional smooth Riemannian manifolds without boundary. -/
theorem evolutive_comparison {H : CotangentBundle I M → ℝ}
    (hH_cont : Continuous H) (hH_conv : IsFiberConvexHamiltonian I H)
    (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {w₁ w₂ : M × ℝ → ℝ}
    (hw₁_cont : ContinuousOn w₁ (univ ×ˢ Ici 0)) (hw₂_cont : ContinuousOn w₂ (univ ×ˢ Ici 0))
    (hw₁_sub : IsEvolutiveHJSubsolution I H w₁) (hw₂_sup : IsEvolutiveHJSupersolution I H w₂)
    (hinit : ∀ x : M, w₁ (x, 0) ≤ w₂ (x, 0)) :
    ∀ x : M, ∀ t : ℝ, 0 ≤ t → w₁ (x, t) ≤ w₂ (x, t) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x_ne⟩⟩
  · exact fun x ↦ (hM.false x).elim
  let L := fenchelLagrangianBundle I H
  have hL_cont := continuous_fenchelLagrangianBundle hH_cont hH_sup
  have hL_conv := isFiberConvexLagrangian_fenchelLagrangianBundle hH_cont hH_sup
  have hL_sup := isFiberSuperlinearLagrangian_fenchelLagrangianBundle hH_cont hH_sup
  have hf_cont : Continuous (fun x : M ↦ w₂ (x, 0)) := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    have hcomp : ContinuousOn (fun y : M ↦ w₂ (y, 0)) univ :=
      hw₂_cont.comp ((continuousOn_id (s := (univ : Set M))).prodMk
        (continuousOn_const (s := (univ : Set M)) (c := (0 : ℝ))))
        (fun y _ ↦ ⟨mem_univ y, mem_Ici.mpr le_rfl⟩)
    exact hcomp.continuousAt univ_mem
  let w_LO : M × ℝ → ℝ := fun p ↦ manifoldLaxOleinik I L p.2 (fun y ↦ w₂ (y, 0)) p.1
  have hw_LO_sol : IsEvolutiveHJSolution I H w_LO := by
    have h0 := isEvolutiveHJSolution_manifoldLaxOleinik hL_conv hL_cont hL_sup hf_cont
    rwa [fenchelHamiltonian_fenchelLagrangianBundle hH_conv hH_cont hH_sup] at h0
  obtain ⟨hw_LO_cont, hw_LO_sub, hw_LO_sup⟩ := isEvolutiveHJSolution_iff.mp hw_LO_sol
  have hLO_lip : ∀ a b : ℝ, 0 < a → a ≤ b →
      ∃ K : ℝ≥0, ∀ x : M, LipschitzOnWith K (fun t ↦ w_LO (x, t)) (Icc a b) := fun a b ha hab ↦ by
    obtain ⟨K, hK⟩ := exists_lipschitzOnWith_manifoldLaxOleinik_time hL_conv hL_cont hL_sup ha hab
    exact ⟨K, fun x ↦ hK _ (bddBelow_range_of_continuous hf_cont x_ne) x⟩
  have hle1 : ∀ x : M, ∀ t : ℝ, 0 ≤ t → w₁ (x, t) ≤ w_LO (x, t) :=
    evolutive_comparison_of_time_lipschitz hH_cont hH_sup hw₁_cont hw_LO_cont hw₁_sub
      hw_LO_sup (fun x ↦ by simpa [w_LO] using hinit x) (Or.inr hLO_lip)
  have hle2 : ∀ x : M, ∀ t : ℝ, 0 ≤ t → w_LO (x, t) ≤ w₂ (x, t) :=
    evolutive_comparison_of_time_lipschitz hH_cont hH_sup hw_LO_cont hw₂_cont hw_LO_sub
      hw₂_sup (fun x ↦ by simp [w_LO]) (Or.inl hLO_lip)
  exact fun x t ht ↦ (hle1 x t ht).trans (hle2 x t ht)

/-- **Uniqueness of evolutive viscosity solutions for the Cauchy problem**: any continuous
evolutive viscosity solution `w` of `∂_t w + fenchelHamiltonian I L (x, d_x w) = 0` on `M × [0, ∞)`
with initial datum `w (·, 0) = f` coincides on `M × [0, ∞)` with `manifoldLaxOleinik I L t f x`. -/
theorem eq_manifoldLaxOleinik_of_isEvolutiveHJSolution {L : TangentBundle I M → ℝ}
    (hL_conv : IsFiberConvexLagrangian I L) (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L) {f : M → ℝ} (hf : Continuous f)
    {w : M × ℝ → ℝ} (hw : IsEvolutiveHJSolution I (fenchelHamiltonian I L) w)
    (hinit : ∀ x : M, w (x, 0) = f x) :
    ∀ x : M, ∀ t : ℝ, 0 ≤ t → w (x, t) = manifoldLaxOleinik I L t f x := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  have hH_cont := continuous_fenchelHamiltonian hL_cont hL_sup
  have hH_conv := isFiberConvexHamiltonian_fenchelHamiltonian hL_cont hL_sup
  have hH_sup := isFiberSuperlinearHamiltonian_fenchelHamiltonian hL_cont hL_sup
  obtain ⟨hw_cont, hw_sub, hw_sup⟩ := isEvolutiveHJSolution_iff.mp hw
  obtain ⟨hLO_cont, hLO_sub, hLO_sup⟩ := isEvolutiveHJSolution_iff.mp
    (isEvolutiveHJSolution_manifoldLaxOleinik hL_conv hL_cont hL_sup hf)
  intro x t ht
  exact le_antisymm
    (evolutive_comparison hH_cont hH_conv hH_sup hw_cont hLO_cont hw_sub hLO_sup
      (fun y ↦ by simp [hinit y]) x t ht)
    (evolutive_comparison hH_cont hH_conv hH_sup hLO_cont hw_cont hLO_sub hw_sup
      (fun y ↦ by simp [hinit y]) x t ht)

end EvolutiveComparison

end

end Dynamics
