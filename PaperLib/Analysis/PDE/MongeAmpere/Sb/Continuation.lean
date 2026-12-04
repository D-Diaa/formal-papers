/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Leray–Schauder continuation and Banach method of continuity

This file establishes three functional-analytic continuation principles on real normed and Banach
spaces, built directly on `TauCeti.schauderFixedPoint_closedConvex_continuousOn` and Banach's
contraction principle:

* `TauCeti.PDE.leraySchauder_continuation_of_open`: nonlinear Leray–Schauder continuation on an
  arbitrary open subset `U` of a real normed space, using an Urysohn cutoff between the fixed-point
  set and `Uᶜ` (avoiding finite-dimensional degree theory).
* `TauCeti.PDE.leraySchauder_continuation_two_stage`: two-stage homotopy pasting for
  `leraySchauder_continuation_of_open`.
* `TauCeti.PDE.bijective_of_method_of_continuity`: Banach's method of continuity for a linear
  homotopy `(1 - t) • L₀ + t • L₁` satisfying a uniform a priori estimate.
-/

public section

open Filter Metric Set Topology

namespace TauCeti.PDE

section LeraySchauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Leray–Schauder continuation on an open set** (nonlinear alternative via Schauder's
fixed-point theorem and an Urysohn function): if `U ⊆ E` is open, `u₀ ∈ U`, and
`H : ℝ → E → E` is continuous with relatively compact image on `[0, 1] × closure U`, satisfies
`H 0 v = u₀` on `closure U`, and has no fixed point on `frontier U` for any `t ∈ [0, 1]`, then
`H 1` has a fixed point in `U`. -/
theorem leraySchauder_continuation_of_open {U : Set E} (hU : IsOpen U) {u₀ : E} (hu₀ : u₀ ∈ U)
    {H : ℝ → E → E}
    (hH_cont : ContinuousOn (Function.uncurry H) (Icc (0 : ℝ) 1 ×ˢ closure U))
    (hH_cpt : IsCompact (closure ((Function.uncurry H) '' (Icc (0 : ℝ) 1 ×ˢ closure U))))
    (hH_zero : ∀ v ∈ closure U, H 0 v = u₀)
    (hH_bdry : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v ∈ frontier U, H t v ≠ v) :
    ∃ u ∈ U, H 1 u = u := by
  by_cases hUc : Uᶜ.Nonempty
  · let A : Set E := {v ∈ closure U | ∃ t ∈ Icc (0 : ℝ) 1, H t v = v}
    have hu₀A : u₀ ∈ A :=
      ⟨subset_closure hu₀, 0, ⟨le_rfl, zero_le_one⟩, hH_zero u₀ (subset_closure hu₀)⟩
    have hA_ne : A.Nonempty := ⟨u₀, hu₀A⟩
    have hA_sub : A ⊆ U := by
      rintro v ⟨hvcl, t, ht, hfix⟩
      by_contra hvU
      have hvfr : v ∈ frontier U := by
        rw [frontier, hU.interior_eq]
        exact ⟨hvcl, hvU⟩
      exact hH_bdry t ht v hvfr hfix
    have hA_closed : IsClosed A := by
      rw [← isSeqClosed_iff_isClosed]
      intro v_seq v hvA hv_lim
      have hvcl : v ∈ closure U :=
        isClosed_closure.mem_of_tendsto hv_lim (Eventually.of_forall fun k ↦ (hvA k).1)
      choose t_seq ht_mem ht_fix using fun k ↦ (hvA k).2
      obtain ⟨t, ht, φ, hφ, ht_lim⟩ := isCompact_Icc.tendsto_subseq ht_mem
      have hpair_lim : Tendsto (fun k ↦ (t_seq (φ k), v_seq (φ k))) atTop (𝓝 (t, v)) :=
        ht_lim.prodMk_nhds (hv_lim.comp hφ.tendsto_atTop)
      have hpair_mem : ∀ k, (t_seq (φ k), v_seq (φ k)) ∈ Icc (0 : ℝ) 1 ×ˢ closure U :=
        fun k ↦ ⟨ht_mem (φ k), (hvA (φ k)).1⟩
      have hH_lim :
          Tendsto (fun k ↦ H (t_seq (φ k)) (v_seq (φ k))) atTop (𝓝 (H t v)) :=
        (hH_cont (t, v) ⟨ht, hvcl⟩).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨hpair_lim, Eventually.of_forall hpair_mem⟩)
      have hv_sub : Tendsto (fun k ↦ H (t_seq (φ k)) (v_seq (φ k))) atTop (𝓝 v) := by
        simpa only [ht_fix, Function.comp_def] using hv_lim.comp hφ.tendsto_atTop
      exact ⟨hvcl, t, ht, tendsto_nhds_unique hH_lim hv_sub⟩
    have hdenom_pos : ∀ v : E, 0 < infDist v A + infDist v Uᶜ := by
      intro v
      have h1 : 0 ≤ infDist v A := infDist_nonneg
      have h2 : 0 ≤ infDist v Uᶜ := infDist_nonneg
      rcases lt_or_eq_of_le (add_nonneg h1 h2) with hpos | hzero
      · exact hpos
      · exfalso
        have h10 : infDist v A = 0 := by linarith
        have h20 : infDist v Uᶜ = 0 := by linarith
        have hvA : v ∈ A := (hA_closed.mem_iff_infDist_zero hA_ne).2 h10
        have hvUc : v ∈ Uᶜ := (hU.isClosed_compl.mem_iff_infDist_zero hUc).2 h20
        exact hvUc (hA_sub hvA)
    let τ : E → ℝ := fun v ↦ infDist v Uᶜ / (infDist v A + infDist v Uᶜ)
    have hτ_cont : Continuous τ :=
      (continuous_infDist_pt Uᶜ).div
        ((continuous_infDist_pt A).add (continuous_infDist_pt Uᶜ))
        (fun v ↦ (hdenom_pos v).ne')
    have hτ_mem : ∀ v, τ v ∈ Icc (0 : ℝ) 1 := by
      intro v
      have hd : 0 < infDist v A + infDist v Uᶜ := hdenom_pos v
      refine ⟨div_nonneg infDist_nonneg hd.le, (div_le_one hd).2 ?_⟩
      linarith [infDist_nonneg (x := v) (s := A)]
    have hτ_A : ∀ v ∈ A, τ v = 1 := by
      intro v hv
      have h10 : infDist v A = 0 := infDist_zero_of_mem hv
      have h2p : 0 < infDist v Uᶜ := by
        have := hdenom_pos v
        linarith
      simp only [τ, h10, zero_add, div_self h2p.ne']
    have hτ_Uc : ∀ v ∈ Uᶜ, τ v = 0 := by
      intro v hv
      have h20 : infDist v Uᶜ = 0 := infDist_zero_of_mem hv
      simp only [τ, h20, zero_div]
    classical
    let S : E → E := fun v ↦ if v ∈ closure U then H (τ v) v else u₀
    have hS_cl : ContinuousOn S (closure U) := by
      have hcomp : ContinuousOn (fun v ↦ H (τ v) v) (closure U) := by
        refine hH_cont.comp (hτ_cont.continuousOn.prodMk continuousOn_id) ?_
        intro v hv
        exact ⟨hτ_mem v, hv⟩
      exact hcomp.congr fun v hv ↦ by simp only [S, hv, ↓reduceIte]
    have hS_Uc : ContinuousOn S Uᶜ := by
      refine (continuousOn_const (c := u₀)).congr fun v hv ↦ ?_
      by_cases hvcl : v ∈ closure U
      · simp only [S, hvcl, ↓reduceIte, hτ_Uc v hv, hH_zero v hvcl]
      · simp only [S, hvcl, ↓reduceIte]
    have hS_cont : Continuous S := by
      rw [← continuousOn_univ]
      have hunion : closure U ∪ Uᶜ = univ := by
        ext v
        by_cases hv : v ∈ U
        · exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inl (subset_closure hv)⟩
        · exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inr hv⟩
      rw [← hunion]
      exact hS_cl.union_of_isClosed hS_Uc isClosed_closure hU.isClosed_compl
    have hS_img : S '' univ ⊆ (Function.uncurry H) '' (Icc (0 : ℝ) 1 ×ˢ closure U) := by
      rintro _ ⟨v, -, rfl⟩
      by_cases hvcl : v ∈ closure U
      · refine ⟨(τ v, v), ⟨hτ_mem v, hvcl⟩, ?_⟩
        simp only [S, hvcl, ↓reduceIte, Function.uncurry]
      · refine ⟨(0, u₀), ⟨⟨le_rfl, zero_le_one⟩, subset_closure hu₀⟩, ?_⟩
        simp only [S, hvcl, ↓reduceIte, Function.uncurry, hH_zero u₀ (subset_closure hu₀)]
    have hS_cpt : IsCompact (closure (S '' univ)) :=
      hH_cpt.of_isClosed_subset isClosed_closure (closure_mono hS_img)
    obtain ⟨u, -, hu_fix⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
      isClosed_univ convex_univ ⟨u₀, mem_univ u₀⟩ hS_cont.continuousOn (mapsTo_univ S univ) hS_cpt
    have hu_cl : u ∈ closure U := by
      by_contra hnot
      have hu_eq : u = u₀ := by
        have hSu : S u = u := hu_fix
        simp only [S, hnot, ↓reduceIte] at hSu
        exact hSu.symm
      exact hnot (hu_eq ▸ subset_closure hu₀)
    have hH_fix : H (τ u) u = u := by
      have hSu : S u = u := hu_fix
      simp only [S, hu_cl, ↓reduceIte] at hSu
      exact hSu
    have huA : u ∈ A := ⟨hu_cl, τ u, hτ_mem u, hH_fix⟩
    refine ⟨u, hA_sub huA, ?_⟩
    rwa [hτ_A u huA] at hH_fix
  · have hU_univ : U = univ := by
      rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hUc
      exact hUc
    have hcl_univ : closure U = univ := by rw [hU_univ, closure_univ]
    have hH1_cont : ContinuousOn (H 1) univ := by
      have h1 : ContinuousOn (fun v : E ↦ ((1 : ℝ), v)) univ :=
        continuousOn_const.prodMk continuousOn_id
      refine hH_cont.comp h1 ?_
      intro v _
      exact ⟨⟨zero_le_one, le_rfl⟩, hcl_univ ▸ mem_univ v⟩
    have hH1_img : H 1 '' univ ⊆ (Function.uncurry H) '' (Icc (0 : ℝ) 1 ×ˢ closure U) := by
      rintro _ ⟨v, -, rfl⟩
      exact ⟨(1, v), ⟨⟨zero_le_one, le_rfl⟩, hcl_univ ▸ mem_univ v⟩, rfl⟩
    have hH1_cpt : IsCompact (closure (H 1 '' univ)) :=
      hH_cpt.of_isClosed_subset isClosed_closure (closure_mono hH1_img)
    obtain ⟨u, -, hu⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
      isClosed_univ convex_univ ⟨u₀, mem_univ u₀⟩ hH1_cont (mapsTo_univ (H 1) univ) hH1_cpt
    exact ⟨u, hU_univ ▸ mem_univ u, hu⟩

/-- **Two-stage Leray–Schauder continuation** on an open set `U ⊆ E`: concatenating a first
homotopy `H₁` starting at constant `u₀ ∈ U` with a second homotopy `H₂` satisfying `H₁ 1 = H₂ 0`
on `closure U`, when neither homotopy has fixed points on `frontier U`, yields a fixed point of
`H₂ 1` in `U`. -/
theorem leraySchauder_continuation_two_stage {U : Set E} (hU : IsOpen U) {u₀ : E} (hu₀ : u₀ ∈ U)
    {H₁ H₂ : ℝ → E → E}
    (hH₁_cont : ContinuousOn (Function.uncurry H₁) (Icc (0 : ℝ) 1 ×ˢ closure U))
    (hH₁_cpt : IsCompact (closure ((Function.uncurry H₁) '' (Icc (0 : ℝ) 1 ×ˢ closure U))))
    (hH₂_cont : ContinuousOn (Function.uncurry H₂) (Icc (0 : ℝ) 1 ×ˢ closure U))
    (hH₂_cpt : IsCompact (closure ((Function.uncurry H₂) '' (Icc (0 : ℝ) 1 ×ˢ closure U))))
    (hH₁_zero : ∀ v ∈ closure U, H₁ 0 v = u₀)
    (hH_match : ∀ v ∈ closure U, H₁ 1 v = H₂ 0 v)
    (hH₁_bdry : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v ∈ frontier U, H₁ t v ≠ v)
    (hH₂_bdry : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v ∈ frontier U, H₂ t v ≠ v) :
    ∃ u ∈ U, H₂ 1 u = u := by
  let H : ℝ → E → E := fun s v ↦ if s ≤ (1 / 2 : ℝ) then H₁ (2 * s) v else H₂ (2 * s - 1) v
  have hS1_closed : IsClosed (Icc (0 : ℝ) (1 / 2) ×ˢ closure U) :=
    isClosed_Icc.prod isClosed_closure
  have hS2_closed : IsClosed (Icc (1 / 2 : ℝ) 1 ×ˢ closure U) :=
    isClosed_Icc.prod isClosed_closure
  have hS_union :
      Icc (0 : ℝ) (1 / 2) ×ˢ closure U ∪ Icc (1 / 2 : ℝ) 1 ×ˢ closure U =
        Icc (0 : ℝ) 1 ×ˢ closure U := by
    ext ⟨s, v⟩
    simp only [mem_union, mem_prod, mem_Icc]
    constructor
    · rintro (⟨⟨h0, h1⟩, hv⟩ | ⟨⟨h0, h1⟩, hv⟩)
      · exact ⟨⟨h0, by linarith⟩, hv⟩
      · exact ⟨⟨by linarith, h1⟩, hv⟩
    · rintro ⟨⟨h0, h1⟩, hv⟩
      rcases le_total s (1 / 2) with hs | hs
      · exact Or.inl ⟨⟨h0, hs⟩, hv⟩
      · exact Or.inr ⟨⟨hs, h1⟩, hv⟩
  have hH_cont1 : ContinuousOn (Function.uncurry H) (Icc (0 : ℝ) (1 / 2) ×ˢ closure U) := by
    have hmap : ContinuousOn (fun p : ℝ × E ↦ (2 * p.1, p.2))
        (Icc (0 : ℝ) (1 / 2) ×ˢ closure U) :=
      (continuousOn_const.mul continuousOn_fst).prodMk continuousOn_snd
    have hcomp : ContinuousOn (fun p : ℝ × E ↦ H₁ (2 * p.1) p.2)
        (Icc (0 : ℝ) (1 / 2) ×ˢ closure U) := by
      refine hH₁_cont.comp hmap ?_
      rintro ⟨s, v⟩ ⟨⟨h0, h1⟩, hv⟩
      exact ⟨⟨by linarith, by linarith⟩, hv⟩
    exact hcomp.congr fun ⟨s, v⟩ ⟨⟨_, h1⟩, _⟩ ↦ by
      simp only [Function.uncurry, H, h1, ↓reduceIte]
  have hH_cont2 : ContinuousOn (Function.uncurry H) (Icc (1 / 2 : ℝ) 1 ×ˢ closure U) := by
    have hmap : ContinuousOn (fun p : ℝ × E ↦ (2 * p.1 - 1, p.2))
        (Icc (1 / 2 : ℝ) 1 ×ˢ closure U) :=
      ((continuousOn_const.mul continuousOn_fst).sub continuousOn_const).prodMk continuousOn_snd
    have hcomp : ContinuousOn (fun p : ℝ × E ↦ H₂ (2 * p.1 - 1) p.2)
        (Icc (1 / 2 : ℝ) 1 ×ˢ closure U) := by
      refine hH₂_cont.comp hmap ?_
      rintro ⟨s, v⟩ ⟨⟨h0, h1⟩, hv⟩
      exact ⟨⟨by linarith, by linarith⟩, hv⟩
    exact hcomp.congr fun ⟨s, v⟩ ⟨⟨h0, _⟩, hv⟩ ↦ by
      by_cases hs : s ≤ 1 / 2
      · have hseq : s = 1 / 2 := le_antisymm hs h0
        simp only [Function.uncurry, H, hseq]
        norm_num
        exact hH_match v hv
      · simp only [Function.uncurry, H, hs, ↓reduceIte]
  have hH_cont : ContinuousOn (Function.uncurry H) (Icc (0 : ℝ) 1 ×ˢ closure U) := by
    rw [← hS_union]
    exact hH_cont1.union_of_isClosed hH_cont2 hS1_closed hS2_closed
  have hH_img :
      (Function.uncurry H) '' (Icc (0 : ℝ) 1 ×ˢ closure U) ⊆
        (Function.uncurry H₁) '' (Icc (0 : ℝ) 1 ×ˢ closure U) ∪
          (Function.uncurry H₂) '' (Icc (0 : ℝ) 1 ×ˢ closure U) := by
    rintro _ ⟨⟨s, v⟩, ⟨⟨h0, h1⟩, hv⟩, rfl⟩
    by_cases hs : s ≤ 1 / 2
    · left
      refine ⟨(2 * s, v), ⟨⟨by linarith, by linarith⟩, hv⟩, ?_⟩
      simp only [Function.uncurry, H, hs, ↓reduceIte]
    · right
      refine ⟨(2 * s - 1, v), ⟨⟨by linarith, by linarith⟩, hv⟩, ?_⟩
      simp only [Function.uncurry, H, hs, ↓reduceIte]
  have hH_cpt : IsCompact (closure ((Function.uncurry H) '' (Icc (0 : ℝ) 1 ×ˢ closure U))) := by
    refine (hH₁_cpt.union hH₂_cpt).of_isClosed_subset isClosed_closure ?_
    rw [← closure_union]
    exact closure_mono hH_img
  have hH_zero : ∀ v ∈ closure U, H 0 v = u₀ := by
    intro v hv
    have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [H, h0, ↓reduceIte, mul_zero]
    exact hH₁_zero v hv
  have hH_bdry : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ frontier U, H s v ≠ v := by
    rintro s ⟨h0, h1⟩ v hv
    by_cases hs : s ≤ 1 / 2
    · simp only [H, hs, ↓reduceIte]
      exact hH₁_bdry (2 * s) ⟨by linarith, by linarith⟩ v hv
    · simp only [H, hs, ↓reduceIte]
      exact hH₂_bdry (2 * s - 1) ⟨by linarith, by linarith⟩ v hv
  obtain ⟨u, huU, hu_fix⟩ :=
    leraySchauder_continuation_of_open hU hu₀ hH_cont hH_cpt hH_zero hH_bdry
  have h1 : ¬((1 : ℝ) ≤ 1 / 2) := by norm_num
  simp only [H, h1, ↓reduceIte] at hu_fix
  norm_num at hu_fix
  exact ⟨u, huU, hu_fix⟩

end LeraySchauder

section MethodOfContinuity

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Banach's method of continuity**: if `L₀, L₁ : X →L[ℝ] Y` are bounded linear operators between
a real Banach space and a real normed space, `L₀` is surjective, and the linear homotopy
`L_t = (1 - t) • L₀ + t • L₁` satisfies a uniform a priori bound `‖x‖ ≤ C * ‖L_t x‖` for all
`t ∈ [0, 1]`, then `L₁` is bijective. -/
theorem bijective_of_method_of_continuity (L₀ L₁ : X →L[ℝ] Y) {C : ℝ} (hC : 0 < C)
    (hL₀ : Function.Surjective L₀)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : X, ‖x‖ ≤ C * ‖((1 - t) • L₀ + t • L₁) x‖) :
    Function.Bijective L₁ := by
  let L : ℝ → X →L[ℝ] Y := fun t ↦ (1 - t) • L₀ + t • L₁
  have hL_inj : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (L t) := by
    intro t ht x₁ x₂ hx
    have hdiff : L t (x₁ - x₂) = 0 := by rw [map_sub, hx, sub_self]
    have hnorm : ‖x₁ - x₂‖ ≤ 0 := by
      simpa only [L, hdiff, norm_zero, mul_zero] using hbound t ht (x₁ - x₂)
    exact sub_eq_zero.1 (norm_le_zero_iff.1 hnorm)
  have hL_sub : ∀ s t : ℝ, ∀ x : X, L s x - L t x = (s - t) • (L₁ - L₀) x := by
    intro s t x
    simp only [L, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sub,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
    module
  let M : ℝ := ‖L₁ - L₀‖ + 1
  have hM : 0 < M := by positivity
  have hstep : ∀ t ∈ Icc (0 : ℝ) 1, Function.Surjective (L t) →
      ∀ s ∈ Icc (0 : ℝ) 1, |s - t| ≤ 1 / (2 * C * M) → Function.Surjective (L s) := by
    intro t ht hsurj_t s _ hdist y
    let inv_t : Y → X := Function.surjInv hsurj_t
    have hinv_right : ∀ z : Y, L t (inv_t z) = z := Function.surjInv_eq hsurj_t
    have hinv_sub : ∀ z₁ z₂ : Y, ‖inv_t z₁ - inv_t z₂‖ ≤ C * ‖z₁ - z₂‖ := by
      intro z₁ z₂
      have h1 := hbound t ht (inv_t z₁ - inv_t z₂)
      change ‖inv_t z₁ - inv_t z₂‖ ≤ C * ‖L t (inv_t z₁ - inv_t z₂)‖ at h1
      rwa [map_sub, hinv_right z₁, hinv_right z₂] at h1
    let Φ : X → X := fun x ↦ inv_t (y - (s - t) • (L₁ - L₀) x)
    have hΦ_lip : ContractingWith (1 / 2 : NNReal) Φ := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
      simp only [dist_eq_norm, Φ, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      calc ‖inv_t (y - (s - t) • (L₁ - L₀) x₁) - inv_t (y - (s - t) • (L₁ - L₀) x₂)‖
          ≤ C * ‖(y - (s - t) • (L₁ - L₀) x₁) - (y - (s - t) • (L₁ - L₀) x₂)‖ :=
            hinv_sub _ _
        _ = C * ‖(s - t) • (L₁ - L₀) (x₂ - x₁)‖ := by
            congr 1
            rw [sub_sub_sub_cancel_left, ← smul_sub, ← map_sub]
        _ = C * (|s - t| * ‖(L₁ - L₀) (x₂ - x₁)‖) := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ C * ((1 / (2 * C * M)) * (‖L₁ - L₀‖ * ‖x₂ - x₁‖)) := by
            gcongr
            exact (L₁ - L₀).le_opNorm (x₂ - x₁)
        _ ≤ C * ((1 / (2 * C * M)) * (M * ‖x₂ - x₁‖)) := by
            gcongr
            linarith
        _ = 1 / 2 * ‖x₁ - x₂‖ := by
            rw [norm_sub_rev]
            field_simp [hC.ne', hM.ne']
    let x := hΦ_lip.fixedPoint Φ
    refine ⟨x, ?_⟩
    have hx_fix : Φ x = x := hΦ_lip.fixedPoint_isFixedPt
    have hLt_x : L t x = y - (s - t) • (L₁ - L₀) x := by
      conv_lhs => rw [← hx_fix]
      exact hinv_right _
    have hdiff := hL_sub s t x
    rw [hLt_x] at hdiff
    calc L s x = (s - t) • (L₁ - L₀) x + (y - (s - t) • (L₁ - L₀) x) := eq_add_of_sub_eq hdiff
      _ = y := add_sub_cancel _ _
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C * M)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    subst hN0
    simp only [Nat.cast_zero] at hN
    linarith [mul_pos (mul_pos (two_pos) hC) hM]
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.2 hN_pos
  have hinv_le : (1 : ℝ) / N ≤ 1 / (2 * C * M) :=
    one_div_le_one_div_of_le (by positivity) hN.le
  have hreach : ∀ k : ℕ, k ≤ N → Function.Surjective (L ((k : ℝ) / N)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hL0 : L ((0 : ℕ) / (N : ℝ)) = L₀ := by
        simp only [L, Nat.cast_zero, zero_div, sub_zero, one_smul, zero_smul, add_zero]
      rwa [hL0]
    | succ k ih =>
      intro hk
      have hk_prev : k ≤ N := Nat.le_of_succ_le hk
      have htk : ((k : ℝ) / N) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg k) hN_real.le,
          (div_le_one hN_real).2 (Nat.cast_le.2 hk_prev)⟩
      have htk1 : (((k + 1 : ℕ) : ℝ) / N) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg (k + 1)) hN_real.le,
          (div_le_one hN_real).2 (Nat.cast_le.2 hk)⟩
      have hdiff_eq : (((k + 1 : ℕ) : ℝ) / N) - ((k : ℝ) / N) = 1 / N := by
        push_cast
        ring
      have hdist : |(((k + 1 : ℕ) : ℝ) / N) - ((k : ℝ) / N)| ≤ 1 / (2 * C * M) := by
        rw [hdiff_eq, abs_of_pos (one_div_pos.2 hN_real)]
        exact hinv_le
      exact hstep _ htk (ih hk_prev) _ htk1 hdist
  have hL1_eq : L ((N : ℝ) / N) = L₁ := by
    rw [div_self hN_real.ne']
    simp only [L, sub_self, zero_smul, one_smul, zero_add]
  have hL1_surj : Function.Surjective L₁ := hL1_eq ▸ hreach N le_rfl
  have hL1_inj : Function.Injective L₁ := by
    have h1 := hL_inj 1 ⟨zero_le_one, le_rfl⟩
    have hL1' : L 1 = L₁ := by simp only [L, sub_self, zero_smul, one_smul, zero_add]
    rwa [hL1'] at h1
  exact ⟨hL1_inj, hL1_surj⟩

end MethodOfContinuity

end TauCeti.PDE
