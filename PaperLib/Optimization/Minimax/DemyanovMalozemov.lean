/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Minimax.InfEnvelopeSensitivity
public import Mathlib.Analysis.Calculus.MeanValue

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Dem'yanov–Malozemov Directional Derivative Theorem for Parametric Infimum Envelopes

First-order directional differentiability of parametric infimum value functions
`g(u) = inf_{k ∈ K} f(u, k)` over a nonempty compact parameter space `K` in any topological
space `Y` and an open subset `U` of a real normed vector space `E`, following Dem'yanov and
Malozemov (1971), Theorem 2.2.1: when `f` and its partial Fréchet derivative `D_u f(u, k)` are
jointly continuous on `U ×ˢ K`, the right directional derivative along any direction `v : E` exists
and equals `inf_{k ∈ R(u)} D_u f(u, k)(v)`, where `R(u) = Optimization.activeInfSet K f u` is the
compact active minimizer set.

## Main declarations

* `Optimization.infEnvelope_le`, `Optimization.le_infEnvelope_iff_of_isCompact`,
  `Optimization.exists_mem_infEnvelope_eq`, `Optimization.nonempty_activeInfSet`,
  `Optimization.isCompact_activeInfSet_of_isCompact`,
  `Optimization.mem_activeInfSet_iff_eq_infEnvelope`, `Optimization.continuousOn_infEnvelope`:
  compact-domain attainment, non-Hausdorff compactness of `Optimization.activeInfSet`, and
  joint-continuity API extending `PaperLib.Optimization.Minimax.InfEnvelopeSensitivity`.
* `Optimization.hasDirectionalDerivAt_infEnvelope`: Dem'yanov–Malozemov right directional
  derivative theorem along any direction `v : E` at `u ∈ U`.
* `Optimization.hasRightDerivAt_infEnvelope_real`, `Optimization.hasLeftDerivAt_infEnvelope_real`,
  `Optimization.hasDerivAt_infEnvelope_of_activeInfSet_subsingleton`: one-dimensional right, left,
  and two-sided derivative corollaries when the active minimizer set is a singleton.
* `Optimization.infEnvelope_abs_kink_witness`, `Optimization.infEnvelope_noncompact_counterexample`:
  concrete non-vacuity kink witness and noncompact parameter-set counterexample.
-/

public section

noncomputable section

open Filter Set Topology

namespace Optimization

/-! ### Private filter extraction helpers -/

section PrivateHelpers

private lemma neBot_inf_comap_of_clusterPt {ι α : Type*} [TopologicalSpace α] {l : Filter ι}
    {f : ι → α} {a : α} (h : ClusterPt a (Filter.map f l)) :
    (l ⊓ Filter.comap f (𝓝 a)).NeBot := by
  have : (𝓝 a ⊓ Filter.map f l).NeBot := h
  refine Filter.inf_neBot_iff.2 fun {U} hU {V} hV ↦ ?_
  obtain ⟨W, hW, hWV⟩ := Filter.mem_comap.1 hV
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hdisj : U ⊆ f ⁻¹' Wᶜ := fun x hx hfx ↦ by
    have hmem : x ∈ U ∩ V := ⟨hx, hWV hfx⟩
    rwa [hemp] at hmem
  have hWc : Wᶜ ∈ Filter.map f l := Filter.mem_map.2 (Filter.mem_of_superset hU hdisj)
  exact Filter.empty_notMem (𝓝 a ⊓ Filter.map f l)
    (by simpa [Set.inter_compl_self] using Filter.inter_mem_inf hW hWc)

end PrivateHelpers

/-! ### Compact-domain infimum envelope and active minimizer API -/

section CompactInfAPI

variable {E Y : Type*} [TopologicalSpace Y]

/-- Lower bound property for `infEnvelope` over a compact parameter set `K`. -/
theorem infEnvelope_le {K : Set Y} (hK_comp : IsCompact K) {f : E → Y → ℝ} {u : E}
    (hcont : ContinuousOn (fun k ↦ f u k) K) {k : Y} (hk : k ∈ K) :
    infEnvelope K f u ≤ f u k := by
  rw [infEnvelope_def]
  exact csInf_le (hK_comp.image_of_continuousOn hcont).bddBelow ⟨k, hk, rfl⟩

/-- Lower-bound equivalence for `infEnvelope` over a nonempty compact parameter set `K`. -/
theorem le_infEnvelope_iff_of_isCompact {K : Set Y} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    {f : E → Y → ℝ} {u : E} (hcont : ContinuousOn (fun k ↦ f u k) K) {b : ℝ} :
    b ≤ infEnvelope K f u ↔ ∀ k ∈ K, b ≤ f u k := by
  refine ⟨fun h k hk ↦ h.trans (infEnvelope_le hK_comp hcont hk), fun h ↦ ?_⟩
  rw [infEnvelope_def]
  refine le_csInf (hK_ne.image _) ?_
  rintro _ ⟨q, hq, rfl⟩
  exact h q hq

/-- Attainment of `infEnvelope` on a nonempty compact parameter set `K`. -/
theorem exists_mem_infEnvelope_eq {K : Set Y} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    {f : E → Y → ℝ} {u : E} (hcont : ContinuousOn (fun k ↦ f u k) K) :
    ∃ k ∈ K, f u k = infEnvelope K f u := by
  obtain ⟨k, hkK, hmin⟩ := hK_comp.exists_isMinOn hK_ne hcont
  exact ⟨k, hkK, le_antisymm
    ((le_infEnvelope_iff_of_isCompact hK_ne hK_comp hcont).2 fun _ hq ↦ hmin hq)
    (infEnvelope_le hK_comp hcont hkK)⟩

/-- On a nonempty compact parameter set `K`, `activeInfSet K f u` is nonempty. -/
theorem nonempty_activeInfSet {K : Set Y} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    {f : E → Y → ℝ} {u : E} (hcont : ContinuousOn (fun k ↦ f u k) K) :
    (activeInfSet K f u).Nonempty := by
  obtain ⟨k, hkK, hmin⟩ := hK_comp.exists_isMinOn hK_ne hcont
  exact ⟨k, mem_activeInfSet_iff.2 ⟨hkK, hmin⟩⟩

/-- On a compact parameter set `K`, `activeInfSet K f u` is compact (requiring no `T2Space Y`). -/
theorem isCompact_activeInfSet_of_isCompact {K : Set Y} (hK_comp : IsCompact K)
    {f : E → Y → ℝ} {u : E} (hcont : ContinuousOn (fun k ↦ f u k) K) :
    IsCompact (activeInfSet K f u) := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · have hemp : activeInfSet (∅ : Set Y) f u = ∅ := by
      ext k
      simp
    rw [hemp]
    exact isCompact_empty
  · have : CompactSpace K := isCompact_iff_compactSpace.1 hK_comp
    have hcl : IsClosed {k : K | f u k.1 = infEnvelope K f u} :=
      isClosed_singleton.preimage hcont.domRestrict
    have himg : Subtype.val '' {k : K | f u k.1 = infEnvelope K f u} = activeInfSet K f u := by
      ext k
      simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
        exists_eq_right, exists_prop]
      exact ⟨fun ⟨hkK, heq⟩ ↦ mem_activeInfSet_iff.2
        ⟨hkK, fun _ hq ↦ heq.trans_le (infEnvelope_le hK_comp hcont hq)⟩,
        fun hk ↦ ⟨(mem_activeInfSet_iff.1 hk).1, eq_infEnvelope_of_mem_activeInfSet hk⟩⟩
    exact himg ▸ hcl.isCompact.image continuous_subtype_val

/-- On a compact parameter set `K` where `f u ·` is continuous, membership in
`activeInfSet K f u` is equivalent to attaining `infEnvelope K f u`. -/
theorem mem_activeInfSet_iff_eq_infEnvelope {K : Set Y} (hK_comp : IsCompact K)
    {f : E → Y → ℝ} {u : E} (hcont : ContinuousOn (fun k ↦ f u k) K) {k : Y} :
    k ∈ activeInfSet K f u ↔ k ∈ K ∧ f u k = infEnvelope K f u :=
  ⟨fun hk ↦ ⟨(mem_activeInfSet_iff.1 hk).1, eq_infEnvelope_of_mem_activeInfSet hk⟩,
    fun ⟨hkK, heq⟩ ↦ mem_activeInfSet_iff.2
      ⟨hkK, fun _ hq ↦ heq.trans_le (infEnvelope_le hK_comp hcont hq)⟩⟩

/-- If `f` is jointly continuous on `U ×ˢ K` with `K` nonempty compact, then `infEnvelope K f` is
continuous on `U`. -/
theorem continuousOn_infEnvelope [TopologicalSpace E] {U : Set E} {K : Set Y}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) {f : E → Y → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (U ×ˢ K)) :
    ContinuousOn (infEnvelope K f) U := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK_comp
  let g : U × K → ℝ := fun p ↦ f p.1.1 p.2.1
  have hg_cont : Continuous g :=
    hf_cont.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
      fun p ↦ ⟨p.1.2, p.2.2⟩
  have hcont_k : ∀ x : U, ContinuousOn (fun k ↦ f x.1 k) K := fun x ↦
    hf_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun k hk ↦ ⟨x.2, hk⟩
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  rw [ContinuousAt, tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hopen : IsOpen {p : U × K | a < g p} := isOpen_lt continuous_const hg_cont
    have htube : ({x₀} : Set U) ×ˢ (Set.univ : Set K) ⊆ {p : U × K | a < g p} := by
      rintro ⟨x, k⟩ ⟨hx, _⟩
      rw [Set.mem_singleton_iff] at hx
      change x = x₀ at hx
      subst hx
      exact ha.trans_le (infEnvelope_le hK_comp (hcont_k x) k.2)
    obtain ⟨W, V, hW_open, _, hx₀W, hunivV, hW_sub⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ hopen htube
    filter_upwards [hW_open.mem_nhds (hx₀W (Set.mem_singleton x₀))] with x hxW
    obtain ⟨k₀, hk₀K, heq⟩ := exists_mem_infEnvelope_eq hK_ne hK_comp (hcont_k x)
    change a < infEnvelope K f x.1
    rw [← heq]
    exact hW_sub (Set.mk_mem_prod hxW (hunivV (Set.mem_univ ⟨k₀, hk₀K⟩)))
  · obtain ⟨y, ⟨k₀, hk₀K, rfl⟩, hk₀b⟩ := exists_lt_of_csInf_lt (hK_ne.image _) hb
    have hcont_x : Continuous (fun x : U ↦ g (x, ⟨k₀, hk₀K⟩)) :=
      hg_cont.comp (continuous_id.prodMk continuous_const)
    filter_upwards [(hcont_x.continuousAt.eventually (isOpen_Iio.mem_nhds hk₀b))] with x hx
    exact (infEnvelope_le hK_comp (hcont_k x) hk₀K).trans_lt hx

end CompactInfAPI

/-! ### Dem'yanov–Malozemov directional derivative theorem -/

section DemyanovMalozemov

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]

/-- **Dem'yanov–Malozemov directional derivative theorem** (1971, Theorem 2.2.1):
for an open set `U ⊆ E`, a nonempty compact parameter set `K ⊆ Y`, and a function
`f : E → Y → ℝ` jointly continuous on `U ×ˢ K` whose partial Fréchet derivative
`du : E → Y → (E →L[ℝ] ℝ)` is jointly continuous on `U ×ˢ K`, the infimum envelope
`g(u) = inf_{k ∈ K} f(u, k)` admits a right directional derivative at every `u ∈ U` along every
direction `v : E`, equal to `inf_{k ∈ activeInfSet K f u} du u k v`. -/
theorem hasDirectionalDerivAt_infEnvelope {U : Set E} (hU : IsOpen U) {K : Set Y}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) {f : E → Y → ℝ} {du : E → Y → (E →L[ℝ] ℝ)}
    (hf_cont : ContinuousOn (Function.uncurry f) (U ×ˢ K))
    (hdu_cont : ContinuousOn (Function.uncurry du) (U ×ˢ K))
    (hf_deriv : ∀ p ∈ U ×ˢ K, HasFDerivAt (fun x ↦ f x p.2) (du p.1 p.2) p.1)
    {u : E} (hu : u ∈ U) (v : E) :
    Tendsto (fun t : ℝ ↦ (infEnvelope K f (u + t • v) - infEnvelope K f u) / t)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (sInf ((fun k ↦ du u k v) '' activeInfSet K f u))) := by
  classical
  rw [Function.uncurry_def] at hf_cont hdu_cont
  set g : E → ℝ := infEnvelope K f
  set R : Set Y := activeInfSet K f u
  set μ : ℝ := sInf ((fun k ↦ du u k v) '' R)
  have hcont_k : ∀ x ∈ U, ContinuousOn (fun k ↦ f x k) K := fun x hx ↦
    hf_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun k hk ↦ ⟨hx, hk⟩
  have hdu_v_cont : ContinuousOn (fun p : E × Y ↦ du p.1 p.2 v) (U ×ˢ K) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn hdu_cont
  have hdu_k_cont : ContinuousOn (fun k ↦ du u k v) R :=
    hdu_v_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun k hk ↦ ⟨hu, (mem_activeInfSet_iff.1 hk).1⟩
  have hR_ne : R.Nonempty := nonempty_activeInfSet hK_ne hK_comp (hcont_k u hu)
  have hR_comp : IsCompact R := isCompact_activeInfSet_of_isCompact hK_comp (hcont_k u hu)
  obtain ⟨k₀, hk₀R, hmin₀⟩ := hR_comp.exists_isMinOn hR_ne hdu_k_cont
  have hk₀_eq : du u k₀ v = μ :=
    le_antisymm (le_csInf (hR_ne.image _) (by rintro _ ⟨q, hq, rfl⟩; exact hmin₀ hq))
      (csInf_le (hR_comp.image_of_continuousOn hdu_k_cont).bddBelow ⟨k₀, hk₀R, rfl⟩)
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := Metric.isOpen_iff.1 hU u hu
  set r₀ : ℝ := δ₀ / (‖v‖ + 1)
  have hr₀_pos : 0 < r₀ := by positivity
  have hseg_U : ∀ {t : ℝ}, 0 ≤ t → t < r₀ → u + t • v ∈ U := by
    intro t ht0 htr
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0]
    have hden : ‖v‖ ≤ ‖v‖ + 1 := by linarith
    calc t * ‖v‖ ≤ t * (‖v‖ + 1) := mul_le_mul_of_nonneg_left hden ht0
      _ < r₀ * (‖v‖ + 1) := mul_lt_mul_of_pos_right htr (by positivity)
      _ = δ₀ := div_mul_cancel₀ δ₀ (by positivity)
  rw [tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · -- Lower bound: eventually `b < (g (u + t • v) - g u) / t` along `𝓝[>] 0`
    by_contra hnot
    have hfreq : ∃ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ¬ b < (g (u + t • v) - g u) / t := Filter.not_eventually.1 hnot
    let S : Set ℝ :=
      {t : ℝ | 0 < t ∧ t < r₀ ∧ ¬ b < (g (u + t • v) - g u) / t}
    have hF_ne : (nhdsWithin 0 (Set.Ioi 0) ⊓ 𝓟 S).NeBot := by
      refine Filter.inf_neBot_iff.2 fun {A} hA {B} hB ↦ ?_
      rw [Filter.mem_principal] at hB
      have h_ev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
          t ∈ A ∧ t ∈ Set.Ioo (0 : ℝ) r₀ :=
        Filter.Eventually.and hA (Ioo_mem_nhdsGT hr₀_pos)
      obtain ⟨t, htb, htA, ht0, htr⟩ := (hfreq.and_eventually h_ev).exists
      exact ⟨t, htA, hB ⟨ht0, htr, htb⟩⟩
    let 𝓕 : Filter ℝ := nhdsWithin 0 (Set.Ioi 0) ⊓ 𝓟 S
    have h_sel : ∀ t : ℝ, ∃ k : Y, t ∈ S → k ∈ K ∧ f (u + t • v) k = g (u + t • v) := by
      intro t
      by_cases htS : t ∈ S
      · obtain ⟨k, hkK, heq⟩ :=
          exists_mem_infEnvelope_eq hK_ne hK_comp (hcont_k (u + t • v) (hseg_U htS.1.le htS.2.1))
        exact ⟨k, fun _ ↦ ⟨hkK, heq⟩⟩
      · obtain ⟨k₀', _⟩ := hK_ne
        exact ⟨k₀', fun h ↦ absurd h htS⟩
    choose k hk_spec using h_sel
    have hk_mem : ∀ᶠ t in 𝓕, k t ∈ K :=
      Filter.mem_inf_of_right (Filter.mem_principal.2 fun t ht ↦ (hk_spec t ht).1)
    obtain ⟨kstar, hkstarK, hcl⟩ :=
      hK_comp (f := Filter.map k 𝓕) (Filter.tendsto_principal.2 hk_mem)
    let 𝓖 : Filter ℝ := 𝓕 ⊓ Filter.comap k (𝓝 kstar)
    have hG_ne : 𝓖.NeBot := neBot_inf_comap_of_clusterPt hcl
    have ht_lim : Tendsto (fun t : ℝ ↦ t) 𝓖 (𝓝 0) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mono_left (inf_le_left.trans inf_le_left)
    have hk_limK : Tendsto k 𝓖 (𝓝[K] kstar) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within k
        (Filter.tendsto_comap.mono_left inf_le_right)
        (hk_mem.filter_mono inf_le_left)
    have hpath_lim : Tendsto (fun t : ℝ ↦ u + t • v) 𝓖 (𝓝[U] u) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using tendsto_const_nhds.add (ht_lim.smul_const v))
        (Filter.mem_inf_of_left (Filter.mem_inf_of_right
          (Filter.mem_principal.2 fun t ht ↦ hseg_U ht.1.le ht.2.1)))
    have hg_cont : ContinuousOn g U := continuousOn_infEnvelope hK_ne hK_comp hf_cont
    have hg_lim : Tendsto (fun t : ℝ ↦ g (u + t • v)) 𝓖 (𝓝 (g u)) :=
      (hg_cont u hu).tendsto.comp hpath_lim
    have hf_lim : Tendsto (fun t : ℝ ↦ f (u + t • v) (k t)) 𝓖 (𝓝 (f u kstar)) := by
      have hf_at : Tendsto (fun p : E × Y ↦ f p.1 p.2) (𝓝[U ×ˢ K] (u, kstar)) (𝓝 (f u kstar)) :=
        (hf_cont (u, kstar) ⟨hu, hkstarK⟩).tendsto
      have hprod : Tendsto (fun t : ℝ ↦ (u + t • v, k t)) 𝓖 (𝓝[U ×ˢ K] (u, kstar)) := by
        rw [nhdsWithin_prod_eq]
        exact hpath_lim.prodMk hk_limK
      exact hf_at.comp hprod
    have hf_eq_g : ∀ᶠ t in 𝓖, f (u + t • v) (k t) = g (u + t • v) :=
      Filter.mem_inf_of_left (Filter.mem_inf_of_right
        (Filter.mem_principal.2 fun t ht ↦ (hk_spec t ht).2))
    have hkstarR : kstar ∈ R :=
      (mem_activeInfSet_iff_eq_infEnvelope hK_comp (hcont_k u hu)).2
        ⟨hkstarK, tendsto_nhds_unique hf_lim (hg_lim.congr' (hf_eq_g.mono fun _ h ↦ h.symm))⟩
    -- Apply the Mean Value Theorem on `[0, t]` for each `t ∈ S`
    have hmvt : ∀ t : ℝ, ∃ θ : ℝ,
        t ∈ S → θ ∈ Set.Ioo 0 t ∧
          f (u + t • v) (k t) - f u (k t) = t * du (u + θ • v) (k t) v := by
      intro t
      by_cases htS : t ∈ S
      · let φ : ℝ → ℝ := fun s ↦ f (u + s • v) (k t)
        have hφ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t,
            HasDerivAt φ (du (u + s • v) (k t) v) s := by
          intro s hs
          have hmem : u + s • v ∈ U := hseg_U hs.1 (hs.2.trans_lt htS.2.1)
          have hline : HasDerivAt (fun z : ℝ ↦ u + z • v) v s := by
            simpa using ((hasDerivAt_id s).smul_const v).const_add u
          have hfd := hf_deriv (u + s • v, k t) ⟨hmem, (hk_spec t htS).1⟩
          have hcomp := (hfd.comp s hline.hasFDerivAt).hasDerivAt
          simpa [φ, Function.comp_def] using hcomp
        obtain ⟨θ, hθ_mem, hθ_eq⟩ := exists_hasDerivAt_eq_slope φ (fun s ↦ du (u + s • v) (k t) v)
          htS.1 (fun s hs ↦ (hφ_deriv s hs).continuousAt.continuousWithinAt)
          (fun s hs ↦ hφ_deriv s (Ioo_subset_Icc_self hs))
        refine ⟨θ, fun _ ↦ ⟨hθ_mem, ?_⟩⟩
        rw [sub_zero] at hθ_eq
        have hmul := (div_eq_iff htS.1.ne').1 hθ_eq.symm
        simpa [φ, mul_comm] using hmul
      · exact ⟨0, fun h ↦ absurd h htS⟩
    choose θ hθ_spec using hmvt
    have hθ_lim : Tendsto θ 𝓖 (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_lim ?_ ?_
      · exact Filter.mem_inf_of_left (Filter.mem_inf_of_right
          (Filter.mem_principal.2 fun t ht ↦ (hθ_spec t ht).1.1.le))
      · exact Filter.mem_inf_of_left (Filter.mem_inf_of_right
          (Filter.mem_principal.2 fun t ht ↦ (hθ_spec t ht).1.2.le))
    have hθ_path : Tendsto (fun t : ℝ ↦ u + θ t • v) 𝓖 (𝓝[U] u) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using tendsto_const_nhds.add (hθ_lim.smul_const v)) ?_
      exact Filter.mem_inf_of_left (Filter.mem_inf_of_right
        (Filter.mem_principal.2 fun t ht ↦
          hseg_U (hθ_spec t ht).1.1.le ((hθ_spec t ht).1.2.trans ht.2.1)))
    have hdu_lim : Tendsto (fun t : ℝ ↦ du (u + θ t • v) (k t) v) 𝓖 (𝓝 (du u kstar v)) := by
      have hθ_prod : Tendsto (fun t : ℝ ↦ (u + θ t • v, k t)) 𝓖 (𝓝[U ×ˢ K] (u, kstar)) := by
        rw [nhdsWithin_prod_eq]
        exact hθ_path.prodMk hk_limK
      exact ((hdu_v_cont (u, kstar) ⟨hu, hkstarK⟩).tendsto).comp hθ_prod
    have hdu_le_b : ∀ᶠ t in 𝓖, du (u + θ t • v) (k t) v ≤ b := by
      refine Filter.mem_inf_of_left (Filter.mem_inf_of_right
        (Filter.mem_principal.2 fun t ht ↦ ?_))
      have h1 : g u ≤ f u (k t) := infEnvelope_le hK_comp (hcont_k u hu) (hk_spec t ht).1
      have h2 : f (u + t • v) (k t) = g (u + t • v) := (hk_spec t ht).2
      have h3 : f (u + t • v) (k t) - f u (k t) = t * du (u + θ t • v) (k t) v :=
        (hθ_spec t ht).2
      have h4 : (g (u + t • v) - g u) / t ≤ b := not_lt.1 ht.2.2
      have h5 : t * du (u + θ t • v) (k t) v ≤ g (u + t • v) - g u := by linarith
      have h6 : du (u + θ t • v) (k t) v ≤ (g (u + t • v) - g u) / t :=
        (le_div_iff₀' ht.1).2 h5
      exact h6.trans h4
    have hlim_le : du u kstar v ≤ b := le_of_tendsto hdu_lim hdu_le_b
    have hμ_le : μ ≤ du u kstar v :=
      csInf_le (hR_comp.image_of_continuousOn hdu_k_cont).bddBelow ⟨kstar, hkstarR, rfl⟩
    linarith
  · -- Upper bound: eventually `(g (u + t • v) - g u) / t < b` along `𝓝[>] 0`
    have hline0 : HasDerivAt (fun t : ℝ ↦ u + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
    have hfd0 : HasFDerivAt (fun x ↦ f x k₀) (du u k₀) (u + (0 : ℝ) • v) := by
      simpa using hf_deriv (u, k₀) ⟨hu, (mem_activeInfSet_iff.1 hk₀R).1⟩
    have hd0 : HasDerivAt (fun t : ℝ ↦ f (u + t • v) k₀) μ 0 := by
      rw [← hk₀_eq]
      have hcomp := (hfd0.comp (0 : ℝ) hline0.hasFDerivAt).hasDerivAt
      simpa [Function.comp_def] using hcomp
    have hslope : Tendsto (fun t : ℝ ↦ (f (u + t • v) k₀ - f u k₀) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 μ) := by
      have h1 := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hd0.hasDerivWithinAt
      refine h1.congr fun t ↦ ?_
      simp [slope_def_field]
    filter_upwards [Ioo_mem_nhdsGT hr₀_pos, hslope.eventually (isOpen_Iio.mem_nhds hb)] with
      t ht htb
    have hle_num : g (u + t • v) - g u ≤ f (u + t • v) k₀ - f u k₀ := by
      have hgu : g u = f u k₀ := (eq_infEnvelope_of_mem_activeInfSet hk₀R).symm
      have hgt : g (u + t • v) ≤ f (u + t • v) k₀ :=
        infEnvelope_le hK_comp (hcont_k (u + t • v) (hseg_U ht.1.le ht.2))
          (mem_activeInfSet_iff.1 hk₀R).1
      linarith
    exact (div_le_div_of_nonneg_right hle_num ht.1.le).trans_lt htb

end DemyanovMalozemov

/-! ### One-dimensional right, left, and two-sided derivative corollaries -/

section OneDimensional

variable {Y : Type*} [TopologicalSpace Y]

/-- **One-dimensional right derivative of `infEnvelope`** on `ℝ`: for an open set `U ⊆ ℝ`,
nonempty compact `K ⊆ Y`, jointly continuous `f : ℝ → Y → ℝ` on `U ×ˢ K` with jointly continuous
partial derivative `df : ℝ → Y → ℝ` on `U ×ˢ K`, and `α₀ ∈ U`, the right difference quotient
`(infEnvelope K f α - infEnvelope K f α₀) / (α - α₀)` converges along `𝓝[>] α₀` to
`sInf ((fun k ↦ df α₀ k) '' activeInfSet K f α₀)`. -/
theorem hasRightDerivAt_infEnvelope_real {U : Set ℝ} (hU : IsOpen U) {K : Set Y}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) {f df : ℝ → Y → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (U ×ˢ K))
    (hdf_cont : ContinuousOn (Function.uncurry df) (U ×ˢ K))
    (hf_deriv : ∀ p ∈ U ×ˢ K, HasDerivAt (fun α ↦ f α p.2) (df p.1 p.2) p.1)
    {α₀ : ℝ} (hα₀ : α₀ ∈ U) :
    Tendsto (fun α : ℝ ↦ (infEnvelope K f α - infEnvelope K f α₀) / (α - α₀))
      (nhdsWithin α₀ (Set.Ioi α₀))
      (𝓝 (sInf ((fun k ↦ df α₀ k) '' activeInfSet K f α₀))) := by
  let du : ℝ → Y → (ℝ →L[ℝ] ℝ) := fun α k ↦ df α k • (1 : ℝ →L[ℝ] ℝ)
  have hdu_cont : ContinuousOn (Function.uncurry du) (U ×ˢ K) := by
    rw [Function.uncurry_def] at hdf_cont ⊢
    exact hdf_cont.smul continuousOn_const
  have hf_fderiv : ∀ p ∈ U ×ˢ K, HasFDerivAt (fun x ↦ f x p.2) (du p.1 p.2) p.1 := fun p hp ↦
    (hf_deriv p hp).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun y ↦ by simp [du, mul_comm])
  have hdir := hasDirectionalDerivAt_infEnvelope hU hK_ne hK_comp hf_cont hdu_cont hf_fderiv hα₀ 1
  simp only [du, smul_apply, one_apply_eq_self, smul_eq_mul, mul_one] at hdir
  have hshift : Tendsto (fun α : ℝ ↦ α - α₀) (nhdsWithin α₀ (Set.Ioi α₀))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hsub : Tendsto (fun α : ℝ ↦ α - α₀) (𝓝 α₀) (𝓝 (α₀ - α₀)) :=
        tendsto_id.sub tendsto_const_nhds
      rw [sub_self] at hsub
      exact hsub.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with α hα
      exact sub_pos.2 hα
  have hcomp := hdir.comp hshift
  refine hcomp.congr fun α ↦ ?_
  simp [add_sub_cancel]

/-- **One-dimensional left derivative of `infEnvelope`** on `ℝ`: under the hypotheses of
`hasRightDerivAt_infEnvelope_real`, the left difference quotient converges to
`- sInf ((fun k ↦ -df α₀ k) '' activeInfSet K f α₀)`. -/
theorem hasLeftDerivAt_infEnvelope_real {U : Set ℝ} (hU : IsOpen U) {K : Set Y}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) {f df : ℝ → Y → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (U ×ˢ K))
    (hdf_cont : ContinuousOn (Function.uncurry df) (U ×ˢ K))
    (hf_deriv : ∀ p ∈ U ×ˢ K, HasDerivAt (fun α ↦ f α p.2) (df p.1 p.2) p.1)
    {α₀ : ℝ} (hα₀ : α₀ ∈ U) :
    Tendsto (fun α : ℝ ↦ (infEnvelope K f α - infEnvelope K f α₀) / (α - α₀))
      (nhdsWithin α₀ (Set.Iio α₀))
      (𝓝 (- sInf ((fun k ↦ -df α₀ k) '' activeInfSet K f α₀))) := by
  let du : ℝ → Y → (ℝ →L[ℝ] ℝ) := fun α k ↦ df α k • (1 : ℝ →L[ℝ] ℝ)
  have hdu_cont : ContinuousOn (Function.uncurry du) (U ×ˢ K) := by
    rw [Function.uncurry_def] at hdf_cont ⊢
    exact hdf_cont.smul continuousOn_const
  have hf_fderiv : ∀ p ∈ U ×ˢ K, HasFDerivAt (fun x ↦ f x p.2) (du p.1 p.2) p.1 := fun p hp ↦
    (hf_deriv p hp).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun y ↦ by simp [du, mul_comm])
  have hdir := (hasDirectionalDerivAt_infEnvelope hU hK_ne hK_comp hf_cont hdu_cont hf_fderiv
    hα₀ (-1)).neg
  simp only [du, smul_apply, one_apply_eq_self, smul_eq_mul, mul_neg_one] at hdir
  have hshift : Tendsto (fun α : ℝ ↦ α₀ - α) (nhdsWithin α₀ (Set.Iio α₀))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hsub : Tendsto (fun α : ℝ ↦ α₀ - α) (𝓝 α₀) (𝓝 (α₀ - α₀)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at hsub
      exact hsub.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with α hα
      exact sub_pos.2 hα
  have hcomp := hdir.comp hshift
  refine hcomp.congr fun α ↦ ?_
  dsimp only [Function.comp_def]
  rw [← sub_eq_add_neg, sub_sub_cancel, ← neg_sub α α₀, div_neg, neg_neg]

/-- **Two-sided differentiability at a unique minimizer**: if `activeInfSet K f α₀ = {k₀}` is a
singleton, then `infEnvelope K f` is two-sided differentiable at `α₀` with derivative `df α₀ k₀`. -/
theorem hasDerivAt_infEnvelope_of_activeInfSet_subsingleton {U : Set ℝ} (hU : IsOpen U)
    {K : Set Y} (hK_ne : K.Nonempty) (hK_comp : IsCompact K) {f df : ℝ → Y → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (U ×ˢ K))
    (hdf_cont : ContinuousOn (Function.uncurry df) (U ×ˢ K))
    (hf_deriv : ∀ p ∈ U ×ˢ K, HasDerivAt (fun α ↦ f α p.2) (df p.1 p.2) p.1)
    {α₀ : ℝ} (hα₀ : α₀ ∈ U) {k₀ : Y} (hR : activeInfSet K f α₀ = {k₀}) :
    HasDerivAt (infEnvelope K f) (df α₀ k₀) α₀ := by
  have hright := hasRightDerivAt_infEnvelope_real hU hK_ne hK_comp hf_cont hdf_cont hf_deriv hα₀
  have hleft := hasLeftDerivAt_infEnvelope_real hU hK_ne hK_comp hf_cont hdf_cont hf_deriv hα₀
  rw [hR, Set.image_singleton, csInf_singleton] at hright
  rw [hR, Set.image_singleton, csInf_singleton, neg_neg] at hleft
  rw [hasDerivAt_iff_tendsto_slope, ← Set.Iio_union_Ioi, nhdsWithin_union]
  refine Tendsto.sup ?_ ?_
  · refine hleft.congr fun α ↦ ?_
    simp [slope_def_field]
  · refine hright.congr fun α ↦ ?_
    simp [slope_def_field]

end OneDimensional

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive kink witness on `ℝ` with `K = {-1, 1}` and `f(u, k) = k * u`:
`infEnvelope {-1, 1} (fun u k ↦ k * u) u = -|u|`, its right directional derivative at `0` along `1`
is `-1`, and at `u = 1` the active minimizer set is the singleton `{-1}` with two-sided derivative
`-1`. -/
theorem infEnvelope_abs_kink_witness :
    (∀ u : ℝ, infEnvelope ({(-1 : ℝ), 1} : Set ℝ) (fun x k ↦ k * x) u = -|u|) ∧
    Tendsto (fun t : ℝ ↦
      (infEnvelope ({(-1 : ℝ), 1} : Set ℝ) (fun x k ↦ k * x) (0 + t • 1) -
        infEnvelope ({(-1 : ℝ), 1} : Set ℝ) (fun x k ↦ k * x) 0) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (-1)) ∧
    HasDerivAt (infEnvelope ({(-1 : ℝ), 1} : Set ℝ) (fun x k ↦ k * x)) (-1) 1 := by
  let K : Set ℝ := {(-1 : ℝ), 1}
  let f : ℝ → ℝ → ℝ := fun x k ↦ k * x
  have hK_ne : K.Nonempty := ⟨1, by simp [K]⟩
  have hK_comp : IsCompact K := isCompact_singleton.insert (-1 : ℝ)
  have hval : ∀ u : ℝ, infEnvelope K f u = -|u| := by
    intro u
    rw [infEnvelope_def, show f u '' K = {(-1 : ℝ) * u, (1 : ℝ) * u} by
      ext y; simp [K, f, or_comm]]
    rw [csInf_pair]
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu, min_eq_left (by linarith)]
      ring
    · rw [abs_of_nonpos hu, min_eq_right (by linarith)]
      ring
  have hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ K) :=
    (continuous_snd.mul continuous_fst).continuousOn
  have hdf_cont : ContinuousOn (Function.uncurry (fun (_ : ℝ) (k : ℝ) ↦ k)) (Set.univ ×ˢ K) :=
    continuous_snd.continuousOn
  have hf_deriv : ∀ p ∈ (Set.univ : Set ℝ) ×ˢ K,
      HasDerivAt (fun α : ℝ ↦ f α p.2) p.2 p.1 := fun p _ ↦ by
    simpa [f] using (hasDerivAt_id p.1).const_mul p.2
  have hR0 : activeInfSet K f 0 = K := by
    ext k
    simp [mem_activeInfSet_iff, IsMinOn, IsMinFilter, f]
  have hdir0 := hasRightDerivAt_infEnvelope_real isOpen_univ hK_ne hK_comp hf_cont
    hdf_cont hf_deriv (Set.mem_univ (0 : ℝ))
  have hR0_inf : sInf ((fun k : ℝ ↦ k) '' activeInfSet K f 0) = -1 := by
    rw [hR0, Set.image_id', show K = {(-1 : ℝ), 1} from rfl, csInf_pair]
    norm_num
  rw [hR0_inf] at hdir0
  have hdir0' : Tendsto (fun t : ℝ ↦
      (infEnvelope K f (0 + t • 1) - infEnvelope K f 0) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (-1)) := by
    refine hdir0.congr fun t ↦ ?_
    simp
  have hR1 : activeInfSet K f 1 = {(-1 : ℝ)} := by
    ext k
    have hcont1 : ContinuousOn (fun x : ℝ ↦ f 1 x) K :=
      (continuous_id.mul continuous_const).continuousOn
    rw [mem_activeInfSet_iff_eq_infEnvelope hK_comp hcont1]
    simp only [hval, abs_one, f, mul_one, Set.mem_singleton_iff, K, Set.mem_insert_iff]
    constructor
    · rintro ⟨rfl | rfl, hk⟩
      · rfl
      · norm_num at hk
    · rintro rfl
      exact ⟨Or.inl rfl, rfl⟩
  exact ⟨hval, hdir0',
    hasDerivAt_infEnvelope_of_activeInfSet_subsingleton isOpen_univ hK_ne hK_comp
      hf_cont hdf_cont hf_deriv (Set.mem_univ (1 : ℝ)) hR1⟩

/-- Negative sharpness counterexample showing compactness of `K` is essential:
for the noncompact open ray `K = Set.Ioi (0 : ℝ)` and `f(u, k) = u * (k ^ 2 - 1)`,
`infEnvelope (Set.Ioi 0) f 1 = -1`, yet `activeInfSet (Set.Ioi 0) f 1 = ∅` (the infimum is not
attained on `K`). -/
theorem infEnvelope_noncompact_counterexample :
    infEnvelope (Set.Ioi (0 : ℝ)) (fun x k ↦ x * (k ^ 2 - 1)) 1 = -1 ∧
    activeInfSet (Set.Ioi (0 : ℝ)) (fun x k ↦ x * (k ^ 2 - 1)) 1 = ∅ := by
  let K : Set ℝ := Set.Ioi 0
  let f : ℝ → ℝ → ℝ := fun x k ↦ x * (k ^ 2 - 1)
  have hval : infEnvelope K f 1 = -1 := by
    rw [infEnvelope_def]
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      set k₀ : ℝ := Real.sqrt (ε / 2)
      have hk₀K : k₀ ∈ K := Real.sqrt_pos.2 (half_pos hε)
      have hle : sInf ((fun k ↦ f 1 k) '' K) ≤ f 1 k₀ := by
        refine csInf_le ⟨-1, ?_⟩ ⟨k₀, hk₀K, rfl⟩
        rintro _ ⟨k, _, rfl⟩
        dsimp only [f]
        nlinarith [sq_nonneg k]
      have hlt : f 1 k₀ < -1 + ε := by
        have hsq : k₀ ^ 2 = ε / 2 := Real.sq_sqrt (half_pos hε).le
        dsimp only [f]
        linarith
      exact hle.trans_lt hlt
    · refine le_csInf ⟨f 1 1, 1, zero_lt_one, rfl⟩ ?_
      rintro _ ⟨k, _, rfl⟩
      dsimp only [f]
      nlinarith [sq_nonneg k]
  refine ⟨hval, ?_⟩
  ext k
  simp only [mem_activeInfSet_iff, IsMinOn, IsMinFilter, Filter.eventually_principal,
    Set.mem_empty_iff_false, iff_false, not_and, not_forall, not_le]
  intro hkK
  have hk0 : (0 : ℝ) < k := Set.mem_Ioi.1 hkK
  refine ⟨k / 2, Set.mem_Ioi.2 (half_pos hk0), ?_⟩
  have hsq : (0 : ℝ) < k ^ 2 := sq_pos_of_ne_zero (ne_of_gt hk0)
  nlinarith

end Witnesses

end Optimization

end
