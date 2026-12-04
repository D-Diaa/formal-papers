/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Complex.ClassK.Connectivity
public import PaperLib.Dynamics.Complex.ClassK.Surrounding
public import PaperLib.Dynamics.Complex.FatouSullivan.ConstantRank

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.RiemannSurface.OpenMapping
import TauCeti.Topology.Covering.Comp
import TauCeti.Topology.Covering.Homeomorph
import TauCeti.Topology.Covering.Proper
import PaperLib.Dynamics.Complex.ClassKClassification.RationalJulia

/-!
# Eventual Simple Connectivity and Univalence on Wandering Fatou Components

For a globally holomorphic non-Möbius class-$\mathbb{K}$ map $f \colon \widehat{\mathbb{C}} \to
\widehat{\mathbb{C}}$ (`IsClassK ∅ f`, `¬ IsMobiusSphere f`) and a wandering Fatou component $U$
(i.e. a Fatou component whose forward iterates $U_n = f^{[n]}(U)$ are pairwise disjoint), this
module proves:

* `PaperLib.Dynamics.exists_eventually_isSimplyConnected_and_bijOn`: there exists $N \in \mathbb{N}$
  such that for every $n \ge N$, the Fatou component $U_n = f^{[n]}(U)$ is simply connected and
  $f$ restricts to a bijection $U_n \to U_{n+1}$.

## Main declarations

* `PaperLib.Dynamics.exists_eventually_isSimplyConnected_and_bijOn`
-/

public section

open _root_.Dynamics Filter Function Metric OnePoint Set Topology
open TauCeti.RiemannSurface
open scoped Manifold OnePoint

namespace PaperLib.Dynamics

section WanderingSimpleConnectivity

private noncomputable abbrev S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private lemma isFatouComponent_iterate_image {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK ∅ f) :
    ∀ (n : ℕ) {U : Set (OnePoint ℂ)}, IsFatouComponent ∅ f U → IsFatouComponent ∅ f (f^[n] '' U)
  | 0, _, hU => by simpa using hU
  | n + 1, _, hU => by
    rw [Function.iterate_succ', Set.image_comp]
    exact hf.isFatouComponent_image (isFatouComponent_iterate_image hf n hU)

private lemma isOpenMap_of_isClassK_empty {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK ∅ f) :
    IsOpenMap f := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hxU, rfl⟩
  have hmd : ∀ᶠ z in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z :=
    Eventually.of_forall fun z ↦ hf.mdifferentiableAt (by simp)
  have hnc : ¬ EventuallyConst f (𝓝 x) := hf.not_eventuallyConst (by simp)
  exact (TauCeti.RiemannSurface.nhds_le_map_nhds_of_not_eventuallyConst hmd hnc)
    (mem_map.mpr (mem_of_superset (hU.mem_nhds hxU) (subset_preimage_image f U)))

private lemma continuous_of_isClassK_empty {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK ∅ f) :
    Continuous f :=
  continuous_iff_continuousAt.mpr fun z ↦ (hf.mdifferentiableAt (by simp)).continuousAt

private lemma exists_tail_localMultiplicity_eq_one {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK ∅ f) {U : Set (OnePoint ℂ)}
    (hdisj : ∀ m n : ℕ, m ≠ n → Disjoint (f^[m] '' U) (f^[n] '' U)) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ z ∈ f^[n] '' U, localMultiplicity f z = 1 := by
  classical
  have hfin := finite_ramificationPts_of_isClassK_empty hf
  let badIdx : Set ℕ := { n | ∃ z ∈ f^[n] '' U, 1 < localMultiplicity f z }
  have hbad_fin : badIdx.Finite := by
    have hinj : ∀ n ∈ badIdx, ∃ z ∈ {w : OnePoint ℂ | 1 < localMultiplicity f w},
        z ∈ f^[n] '' U := fun n ⟨z, hzU, hz⟩ ↦ ⟨z, hz, hzU⟩
    choose g hg_ram hg_mem using hinj
    have _ : Finite {w : OnePoint ℂ | 1 < localMultiplicity f w} := hfin.to_subtype
    have hsub : Finite badIdx :=
      Finite.of_injective
        (fun n : badIdx ↦ (⟨g n.1 n.2, hg_ram n.1 n.2⟩ :
          {w : OnePoint ℂ | 1 < localMultiplicity f w}))
        fun a b hab ↦ by
          ext
          by_contra hne
          have heq : g a.1 a.2 = g b.1 b.2 := congrArg Subtype.val hab
          exact Set.disjoint_left.mp (hdisj a.1 b.1 hne) (hg_mem a.1 a.2) (heq ▸ hg_mem b.1 b.2)
    exact Set.toFinite badIdx
  have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := fun z ↦ hf.mdifferentiableAt (by simp)
  have hpos : ∀ z, 0 < localMultiplicity f z := fun z ↦ by
    have hnc : ¬ EventuallyConst f (𝓝 z) := hf.not_eventuallyConst (by simp)
    exact (TauCeti.RiemannSurface.localMultiplicity_pos_iff
      (Eventually.of_forall fun w ↦ hmd w)).mpr hnc
  by_cases hemp : badIdx.Nonempty
  · refine ⟨hbad_fin.toFinset.max' (hbad_fin.toFinset_nonempty.mpr hemp) + 1, fun n hn z hz ↦ ?_⟩
    have hn_not : n ∉ badIdx := fun hmem ↦ by
      have hle := Finset.le_max' hbad_fin.toFinset n (hbad_fin.mem_toFinset.mpr hmem)
      omega
    have hle1 : ¬ 1 < localMultiplicity f z := fun hgt ↦ hn_not ⟨z, hz, hgt⟩
    have hp := hpos z
    omega
  · refine ⟨0, fun n _ z hz ↦ ?_⟩
    have hle1 : ¬ 1 < localMultiplicity f z := fun hgt ↦ hemp ⟨n, z, hz, hgt⟩
    have hp := hpos z
    omega

private lemma isProperMap_restrict_fatou {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK ∅ f)
    {U₁ U₂ : Set (OnePoint ℂ)} (hU₁ : IsFatouComponent ∅ f U₁) (hU₂ : IsFatouComponent ∅ f U₂)
    (himg : f '' U₁ = U₂) :
    IsProperMap (MapsTo.restrict f U₁ U₂ (fun _ hx ↦ himg ▸ mem_image_of_mem f hx)) := by
  let p : U₁ → U₂ := MapsTo.restrict f U₁ U₂ (fun _ hx ↦ himg ▸ mem_image_of_mem f hx)
  have hf_cont : Continuous f := continuous_of_isClassK_empty hf
  have hp_cont : Continuous p := (hf_cont.comp continuous_subtype_val).codRestrict _
  have _ : LocallyCompactSpace U₂ := hU₂.isOpen.locallyCompactSpace
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hp_cont, fun K hK ↦ ?_⟩
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  have hK_cpt : IsCompact (Subtype.val '' K) := hK.image continuous_subtype_val
  have hval_eq : Subtype.val '' (p ⁻¹' K) = f ⁻¹' (Subtype.val '' K) ∩ closure U₁ := by
    ext z
    simp only [mem_image, mem_preimage, mem_inter_iff, Subtype.exists]
    constructor
    · rintro ⟨a, haU₁, hfaK, rfl⟩
      exact ⟨⟨f a, himg ▸ mem_image_of_mem f haU₁, hfaK, rfl⟩, subset_closure haU₁⟩
    · rintro ⟨⟨y, hyU₂, hyK, hfz⟩, hz_cl⟩
      have hzU₁ : z ∈ U₁ := by
        by_contra hz_not
        have hz_fr : z ∈ frontier U₁ := ⟨hz_cl, by rwa [hU₁.isOpen.interior_eq]⟩
        have hzJ : z ∈ sphereJuliaSet ∅ f := hU₁.frontier_subset_sphereJuliaSet hz_fr
        have hfzJ : f z ∈ sphereJuliaSet ∅ f :=
          hf.mapsTo_sphereJuliaSet_inter_compl ⟨hzJ, by simp⟩
        rw [← hfz] at hfzJ
        exact hfzJ (hU₂.subset_sphereFatouSet hyU₂)
      refine ⟨z, hzU₁, ?_, rfl⟩
      have heq : p ⟨z, hzU₁⟩ = ⟨y, hyU₂⟩ := Subtype.ext hfz.symm
      exact heq.symm ▸ hyK
  rw [hval_eq]
  exact ((hK_cpt.isClosed.preimage hf_cont).inter isClosed_closure).isCompact

private lemma isCoveringMap_restrict_fatou {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK ∅ f)
    {U₁ U₂ : Set (OnePoint ℂ)} (hU₁ : IsFatouComponent ∅ f U₁) (hU₂ : IsFatouComponent ∅ f U₂)
    (himg : f '' U₁ = U₂) (hreg : ∀ x ∈ U₁, localMultiplicity f x = 1) :
    IsCoveringMap (MapsTo.restrict f U₁ U₂ (fun _ hx ↦ himg ▸ mem_image_of_mem f hx)) := by
  let p : U₁ → U₂ := MapsTo.restrict f U₁ U₂ (fun _ hx ↦ himg ▸ mem_image_of_mem f hx)
  have hf_cont : Continuous f := continuous_of_isClassK_empty hf
  have hf_open : IsOpenMap f := isOpenMap_of_isClassK_empty hf
  have hp_cont : Continuous p := (hf_cont.comp continuous_subtype_val).codRestrict _
  have _ : Nonempty U₁ := hU₁.nonempty.to_subtype
  have hp_loc : IsLocalHomeomorph p := by
    rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
    intro ⟨x, hx⟩ _
    have hmd_ev : ∀ᶠ z in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z :=
      Eventually.of_forall fun z ↦ hf.mdifferentiableAt (by simp)
    obtain ⟨V₀, hV₀_nhds, hV₀_inj⟩ :=
      (TauCeti.RiemannSurface.localMultiplicity_eq_one_iff hmd_ev).mp (hreg x hx)
    obtain ⟨V, hVV₀, hV_open, hxV⟩ := mem_nhds_iff.mp hV₀_nhds
    let W : Set (OnePoint ℂ) := V ∩ U₁
    have hW_open : IsOpen W := hV_open.inter hU₁.isOpen
    have hxW : x ∈ W := ⟨hxV, hx⟩
    have hW_inj : InjOn f W := hV₀_inj.mono (inter_subset_left.trans hVV₀)
    let S : Set U₁ := Subtype.val ⁻¹' W
    let T : Set U₂ := Subtype.val ⁻¹' (f '' W)
    have hS_open : IsOpen S := hW_open.preimage continuous_subtype_val
    have hp_bij : BijOn p S T := by
      refine ⟨fun a ha ↦ ⟨a.1, ha, rfl⟩, fun a ha b hb hab ↦ ?_, ?_⟩
      · exact Subtype.ext (hW_inj ha hb (congrArg Subtype.val hab))
      · rintro ⟨y, hy⟩ ⟨a, haW, hay⟩
        exact ⟨⟨a, haW.2⟩, haW, Subtype.ext hay⟩
    let e : OpenPartialHomeomorph U₁ U₂ :=
      OpenPartialHomeomorph.ofContinuousOpenRestrict
        (hp_bij.toPartialEquiv p S T)
        (by
          rw [show (hp_bij.toPartialEquiv p S T : U₁ → U₂) = p from rfl]
          exact hp_cont.continuousOn)
        (by
          intro A hA_open
          have hA_U₁ : IsOpen (Subtype.val '' A : Set U₁) := hS_open.isOpenMap_subtype_val A hA_open
          have hA_val : IsOpen (Subtype.val '' (Subtype.val '' A : Set U₁)) :=
            hU₁.isOpen.isOpenMap_subtype_val _ hA_U₁
          have himg_eq : (hp_bij.toPartialEquiv p S T).source.domRestrict
              (hp_bij.toPartialEquiv p S T) '' A =
              Subtype.val ⁻¹' (f '' (Subtype.val '' (Subtype.val '' A : Set U₁))) := by
            ext ⟨y, hy⟩
            constructor
            · rintro ⟨b, hbA, hfb⟩
              refine ⟨b.1.1, ⟨b.1, ⟨b, hbA, rfl⟩, rfl⟩, ?_⟩
              exact congrArg Subtype.val hfb
            · rintro ⟨w, ⟨a, ⟨b, hbA, rfl⟩, rfl⟩, hfa⟩
              exact ⟨b, hbA, Subtype.ext hfa⟩
          rw [himg_eq]
          exact (hf_open _ hA_val).preimage continuous_subtype_val)
        hS_open
    have hxS : (⟨x, hx⟩ : U₁) ∈ S := hxW
    exact ⟨e, hxS, rfl⟩
  exact hp_loc.isCoveringMap_of_isProperMap (isProperMap_restrict_fatou hf hU₁ hU₂ himg)

private lemma isCoveringMap_iterate_restrict {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK ∅ f)
    {U : Set (OnePoint ℂ)} (hU : IsFatouComponent ∅ f U)
    (hreg : ∀ n : ℕ, ∀ x ∈ f^[n] '' U, localMultiplicity f x = 1) :
    ∀ n : ℕ, IsCoveringMap
      (MapsTo.restrict (f^[n]) U (f^[n] '' U) (fun _ hx ↦ mem_image_of_mem (f^[n]) hx))
  | 0 => by
    have hfun : MapsTo.restrict (f^[0]) U (f^[0] '' U)
        (fun _ hx ↦ mem_image_of_mem (f^[0]) hx) =
        Homeomorph.setCongr (by simp : U = f^[0] '' U) := by
      ext ⟨x, hx⟩; rfl
    rw [hfun]
    exact (Homeomorph.setCongr _).isCoveringMap
  | n + 1 => by
    have hstep_img : f '' (f^[n] '' U) = f^[n + 1] '' U := by
      rw [Function.iterate_succ', Set.image_comp]
    have hcov_n := isCoveringMap_iterate_restrict hf hU hreg n
    have hU_n := isFatouComponent_iterate_image hf n hU
    have hU_n1 := isFatouComponent_iterate_image hf (n + 1) hU
    have hcov_step := isCoveringMap_restrict_fatou hf hU_n hU_n1 hstep_img (hreg n)
    have hprop_step := isProperMap_restrict_fatou hf hU_n hU_n1 hstep_img
    have hfin_step : ∀ y : (f^[n + 1] '' U : Set (OnePoint ℂ)),
        (MapsTo.restrict f (f^[n] '' U) (f^[n + 1] '' U)
          (fun _ hx ↦ hstep_img ▸ mem_image_of_mem f hx) ⁻¹' {y}).Finite := fun y ↦
      (hprop_step.isCompact_preimage isCompact_singleton).finite
        ⟨(hcov_step y).discreteTopology_fiber⟩
    have hcomp : MapsTo.restrict (f^[n + 1]) U (f^[n + 1] '' U)
        (fun _ hx ↦ mem_image_of_mem (f^[n + 1]) hx) =
        (MapsTo.restrict f (f^[n] '' U) (f^[n + 1] '' U)
          (fun _ hx ↦ hstep_img ▸ mem_image_of_mem f hx)) ∘
        (MapsTo.restrict (f^[n]) U (f^[n] '' U) (fun _ hx ↦ mem_image_of_mem (f^[n]) hx)) := by
      funext ⟨x, hx⟩
      apply Subtype.ext
      exact Function.iterate_succ_apply' f n x
    rw [hcomp]
    exact hcov_step.comp hcov_n hfin_step

/-- On a wandering Fatou component, every compact subset has spherical iterate diameters tending
to `0`. -/
private lemma tendsto_diam_iterate_image_zero {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK ∅ f)
    {U : Set (OnePoint ℂ)} (hU : IsFatouComponent ∅ f U)
    (hdisj : ∀ m n : ℕ, m ≠ n → Disjoint (f^[m] '' U) (f^[n] '' U))
    {K : Set (OnePoint ℂ)} (hKU : K ⊆ U) (hK : IsCompact K) :
    Tendsto (fun n : ℕ ↦ Metric.diam (riemannSphereEquiv '' (f^[n] '' K))) atTop (𝓝 0) := by
  by_contra hnt
  rw [Metric.tendsto_atTop] at hnt
  push Not at hnt
  obtain ⟨ε, hε, hfreq⟩ := hnt
  have hex : ∀ k : ℕ, ∃ n ≥ k, ε ≤ Metric.diam (riemannSphereEquiv '' (f^[n] '' K)) := fun k ↦ by
    obtain ⟨n, hn, hge⟩ := hfreq k
    have hnn : 0 ≤ Metric.diam (riemannSphereEquiv '' (f^[n] '' K)) := Metric.diam_nonneg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hge
    exact ⟨n, hn, hge⟩
  let φ : ℕ → ℕ := Nat.rec (hex 0).choose (fun _ prev ↦ (hex (prev + 1)).choose)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hex (φ k + 1)).choose_spec.1
  have hφ_ge : ∀ k, ε ≤ Metric.diam (riemannSphereEquiv '' (f^[φ k] '' K)) := fun k ↦ by
    cases k with
    | zero => exact (hex 0).choose_spec.2
    | succ k => exact (hex (φ k + 1)).choose_spec.2
  have hN : IsNormalIterateOn ∅ f U :=
    (isNormalIterateOn_sphereFatouSet ∅ f).mono hU.subset_sphereFatouSet
  obtain ⟨ψ, g, hψ_mono, hg_cont, hconv⟩ :=
    hN.exists_tendstoLocallyUniformlyOn hU.isOpen φ
  -- Show `g` is constant on `U`; otherwise Hurwitz forces infinitely many `f^[φ (ψ k)] '' U`
  -- to share a value `g z₀`.
  have hg_const : ∃ c : OnePoint ℂ, ∀ z ∈ U, g z = c := by
    by_contra hnc
    push Not at hnc
    have hex_fin : ∃ z₁ ∈ U, g z₁ ≠ (∞ : OnePoint ℂ) := by
      obtain ⟨z₀, hz₀⟩ := hU.nonempty
      by_cases h0 : g z₀ = (∞ : OnePoint ℂ)
      · obtain ⟨z₁, hz₁, hne⟩ := hnc (∞ : OnePoint ℂ)
        exact ⟨z₁, hz₁, hne⟩
      · exact ⟨z₀, hz₀, h0⟩
    obtain ⟨z₁, hz₁U, hz₁_fin⟩ := hex_fin
    let S : Set (OnePoint ℂ) := { z ∈ U | g z = g z₁ }
    have hS_not_open : ¬ IsOpen S := by
      intro hS_open
      obtain ⟨z₂, hz₂U, hz₂_ne⟩ := hnc (g z₁)
      have hT_open : IsOpen { z ∈ U | g z ≠ g z₁ } := by
        have h1 : IsOpen (Subtype.val ⁻¹' { z ∈ U | g z ≠ g z₁ } : Set U) := by
          have : (Subtype.val ⁻¹' { z ∈ U | g z ≠ g z₁ } : Set U) =
              (fun z : U ↦ g z.1) ⁻¹' ({g z₁}ᶜ) := by ext ⟨z, hz⟩; simp
          rw [this]
          exact isClosed_singleton.isOpen_compl.preimage
            (continuousOn_iff_continuous_domRestrict.mp hg_cont)
        have h2 := hU.isOpen.isOpenMap_subtype_val _ h1
        have h3 : Subtype.val '' (Subtype.val ⁻¹' { z ∈ U | g z ≠ g z₁ } : Set U) =
            { z ∈ U | g z ≠ g z₁ } := by
          ext z; simp only [mem_image, mem_preimage, Subtype.exists]
          exact ⟨fun ⟨w, hw, ⟨_, hgw⟩, hweq⟩ ↦ hweq ▸ ⟨hw, hgw⟩,
            fun ⟨hz, hgz⟩ ↦ ⟨z, hz, ⟨hz, hgz⟩, rfl⟩⟩
        rwa [h3] at h2
      obtain ⟨w, _, hwS, hwT⟩ := hU.isConnected.isPreconnected S { z ∈ U | g z ≠ g z₁ }
        hS_open hT_open
        (fun z hz ↦ (Classical.em (g z = g z₁)).imp (fun h ↦ ⟨hz, h⟩) (fun h ↦ ⟨hz, h⟩))
        ⟨z₁, hz₁U, hz₁U, rfl⟩ ⟨z₂, hz₂U, hz₂U, hz₂_ne⟩
      exact hwT.2 hwS.2
    have hex_z₀ : ∃ z₀ ∈ S, ¬ EventuallyConst g (𝓝 z₀) := by
      by_contra hall
      push Not at hall
      refine hS_not_open (isOpen_iff_mem_nhds.mpr fun z hz ↦ ?_)
      obtain ⟨c, hc⟩ := eventuallyConst_iff_exists_eventuallyEq.mp (hall z hz)
      have hcz : g z = c := hc.self_of_nhds
      filter_upwards [hU.isOpen.mem_nhds hz.1, hc] with w hwU hwc
      exact ⟨hwU, hwc.trans (hcz.symm.trans hz.2)⟩
    obtain ⟨z₀, ⟨hz₀U, hgz₀_eq⟩, hz₀_nc⟩ := hex_z₀
    have hgz₀_fin : g z₀ ≠ (∞ : OnePoint ℂ) := hgz₀_eq ▸ hz₁_fin
    -- Work in the chart `e = chartAt ℂ z₀` around `z₀` and `affineChart` around `g z₀`.
    let e := chartAt ℂ z₀
    have hz₀e : z₀ ∈ e.source := mem_chart_source ℂ z₀
    let c₀ : ℂ := e z₀
    have hc₀t : c₀ ∈ e.target := e.map_source hz₀e
    let δ₀ : ℝ := dist (riemannSphereEquiv (g z₀)) (riemannSphereEquiv (∞ : OnePoint ℂ))
    have hδ₀_pos : 0 < δ₀ := dist_pos.mpr fun h ↦ hgz₀_fin (riemannSphereEquiv.injective h)
    have hpre_nhds : ∀ᶠ w in 𝓝 c₀,
        w ∈ e.target ∧ e.symm w ∈ U ∧
        dist (riemannSphereEquiv (g (e.symm w))) (riemannSphereEquiv (g z₀)) < δ₀ / 3 := by
      have hes : ContinuousAt e.symm c₀ := e.continuousAt_symm hc₀t
      have hes0 : e.symm c₀ = z₀ := e.left_inv hz₀e
      have hdist_cont : ContinuousAt (fun z ↦
          dist (riemannSphereEquiv (g z)) (riemannSphereEquiv (g z₀))) z₀ :=
        (riemannSphereEquiv.continuous.continuousAt.comp
          (hg_cont.continuousAt (hU.isOpen.mem_nhds hz₀U))).dist continuousAt_const
      have hdist_nhds : ∀ᶠ z in 𝓝 z₀,
          dist (riemannSphereEquiv (g z)) (riemannSphereEquiv (g z₀)) < δ₀ / 3 := by
        have ht := hdist_cont.tendsto
        rw [dist_self] at ht
        exact ht.eventually (gt_mem_nhds (by linarith))
      exact Filter.Eventually.and (e.open_target.mem_nhds hc₀t)
        (hes.eventually (by
          rw [hes0]
          exact Filter.Eventually.and (hU.isOpen.mem_nhds hz₀U) hdist_nhds))
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff_ball.mp hpre_nhds
    let B : Set ℂ := Metric.ball c₀ (r / 2)
    let B_cl : Set ℂ := Metric.closedBall c₀ (r / 2)
    have hBcl_sub : B_cl ⊆ Metric.ball c₀ r := Metric.closedBall_subset_ball (half_lt_self hr_pos)
    have hK_im_cpt : IsCompact (e.symm '' B_cl) :=
      (isCompact_closedBall c₀ (r / 2)).image_of_continuousOn
        (e.continuousOn_symm.mono fun w hw ↦ (hr_sub w (hBcl_sub hw)).1)
    have hK_im_sub : e.symm '' B_cl ⊆ U := by
      rintro _ ⟨w, hw, rfl⟩
      exact (hr_sub w (hBcl_sub hw)).2.1
    have hunif_B : TendstoUniformlyOn (fun k ↦ riemannSphereEquiv ∘ f^[φ (ψ k)])
        (riemannSphereEquiv ∘ g) atTop (e.symm '' B_cl) :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK_im_cpt).1
        (hconv.mono hK_im_sub)
    let G : ℂ → ℂ := fun w ↦ OnePoint.affineChart (g (e.symm w))
    let F : ℕ → ℂ → ℂ := fun k w ↦ OnePoint.affineChart (f^[φ (ψ k)] (e.symm w))
    let K_S2 : Set S2 := Metric.closedBall (riemannSphereEquiv (g z₀)) (2 * δ₀ / 3)
    have hKS2_ne_inf : ∀ p ∈ K_S2, riemannSphereEquiv.symm p ≠ (∞ : OnePoint ℂ) := by
      intro p hp hinf
      have hpeq : p = riemannSphereEquiv (∞ : OnePoint ℂ) :=
        riemannSphereEquiv.symm.injective (hinf.trans (riemannSphereEquiv.symm_apply_apply _).symm)
      rw [Metric.mem_closedBall, hpeq, dist_comm] at hp
      linarith
    have hKS2_cpt : IsCompact K_S2 := isCompact_closedBall _ _
    have haff_cont : ContinuousOn (fun p : S2 ↦ OnePoint.affineChart (riemannSphereEquiv.symm p))
        K_S2 := by
      intro p hp
      have hsrc : riemannSphereEquiv.symm p ∈ OnePoint.affineChart.source := by
        rw [OnePoint.affineChart_source]
        exact hKS2_ne_inf p hp
      exact ((OnePoint.affineChart.continuousAt hsrc).comp
        riemannSphereEquiv.symm.continuous.continuousAt).continuousWithinAt
    have haff_uc : UniformContinuousOn
        (fun p : S2 ↦ OnePoint.affineChart (riemannSphereEquiv.symm p)) K_S2 :=
      hKS2_cpt.uniformContinuousOn_of_continuous haff_cont
    have hev_in_KS2 : ∀ᶠ k in atTop, ∀ w ∈ B_cl,
        riemannSphereEquiv (f^[φ (ψ k)] (e.symm w)) ∈ K_S2 := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_B (δ₀ / 3) (by linarith)]
        with k hk w hw
      rw [Metric.mem_closedBall]
      have hd1 := hk (e.symm w) ⟨w, hw, rfl⟩
      rw [Function.comp_apply, Function.comp_apply, dist_comm] at hd1
      have hd2 := (hr_sub w (hBcl_sub hw)).2.2
      calc dist (riemannSphereEquiv (f^[φ (ψ k)] (e.symm w))) (riemannSphereEquiv (g z₀))
          ≤ dist (riemannSphereEquiv (f^[φ (ψ k)] (e.symm w)))
              (riemannSphereEquiv (g (e.symm w))) +
            dist (riemannSphereEquiv (g (e.symm w))) (riemannSphereEquiv (g z₀)) :=
            dist_triangle _ _ _
        _ ≤ δ₀ / 3 + δ₀ / 3 := add_le_add hd1.le hd2.le
        _ = 2 * δ₀ / 3 := by ring
    have hF_unif : TendstoUniformlyOn F G atTop B := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro η hη
      obtain ⟨η₁, hη₁, huc⟩ := Metric.uniformContinuousOn_iff.mp haff_uc η hη
      filter_upwards [hev_in_KS2, Metric.tendstoUniformlyOn_iff.mp hunif_B η₁ hη₁] with
        k hkS2 hkd w hw
      have hwcl : w ∈ B_cl := Metric.ball_subset_closedBall hw
      have hp1 : riemannSphereEquiv (g (e.symm w)) ∈ K_S2 :=
        Metric.mem_closedBall.mpr ((hr_sub w (hBcl_sub hwcl)).2.2.le.trans (by linarith))
      have hp2 : riemannSphereEquiv (f^[φ (ψ k)] (e.symm w)) ∈ K_S2 := hkS2 w hwcl
      have hd := hkd (e.symm w) ⟨w, hwcl, rfl⟩
      simpa [F, G, riemannSphereEquiv.symm_apply_apply] using huc _ hp1 _ hp2 hd
    have hF_diff : ∀ᶠ k in atTop, DifferentiableOn ℂ (F k) B := by
      filter_upwards [hev_in_KS2] with k hk w hw
      have hwcl : w ∈ B_cl := Metric.ball_subset_closedBall hw
      have hwt : w ∈ e.target := (hr_sub w (hBcl_sub hwcl)).1
      have hne_inf : f^[φ (ψ k)] (e.symm w) ≠ (∞ : OnePoint ℂ) := by
        have := hKS2_ne_inf _ (hk w hwcl)
        simpa using this
      have hmd_fk : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (f^[φ (ψ k)]) := by
        have hmd1 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := fun z ↦ hf.mdifferentiableAt (by simp)
        clear hk hw hwcl hwt hne_inf
        induction (φ (ψ k)) with
        | zero => exact mdifferentiable_id
        | succ m ih =>
          rw [Function.iterate_succ']
          exact hmd1.comp ih
      have hmd_es : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm w :=
        mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ z₀) hwt
      have hmd_aff : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) OnePoint.affineChart (f^[φ (ψ k)] (e.symm w)) :=
        mdifferentiableAt_atlas (chart_mem_atlas ℂ ((0 : ℂ) : OnePoint ℂ)) (by
          change f^[φ (ψ k)] (e.symm w) ∈ OnePoint.affineChart.source
          rw [OnePoint.affineChart_source]; exact hne_inf)
      have hmd_comp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (F k) w :=
        hmd_aff.comp w ((hmd_fk (e.symm w)).comp w hmd_es)
      exact (mdifferentiableAt_iff_differentiableAt.mp hmd_comp).differentiableWithinAt
    have hG_nc : ¬ ∀ w ∈ B, G w = G c₀ := by
      intro hG_all
      apply hz₀_nc
      rw [eventuallyConst_iff_exists_eventuallyEq]
      refine ⟨g z₀, ?_⟩
      have hev : ∀ᶠ z in 𝓝 z₀, e z ∈ B ∧ z ∈ e.source :=
        Filter.Eventually.and
          ((e.continuousAt hz₀e).preimage_mem_nhds
            (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hr_pos))))
          (e.open_source.mem_nhds hz₀e)
      filter_upwards [hev] with z ⟨hzB, hze⟩
      have hGeq : G (e z) = G c₀ := hG_all (e z) hzB
      have hne1 : g z ≠ (∞ : OnePoint ℂ) := by
        have hp : riemannSphereEquiv (g (e.symm (e z))) ∈ K_S2 :=
          Metric.mem_closedBall.mpr
            ((hr_sub (e z) (hBcl_sub (Metric.ball_subset_closedBall hzB))).2.2.le.trans
              (by linarith))
        have := hKS2_ne_inf _ hp
        simpa [e.left_inv hze] using this
      have haff1 : OnePoint.affineChart (g z) = OnePoint.affineChart (g z₀) := by
        simpa [G, c₀, e.left_inv hze, e.left_inv hz₀e] using hGeq
      have h1 := congrArg OnePoint.affineChart.symm haff1
      rw [OnePoint.affineChart.left_inv (by rw [OnePoint.affineChart_source]; exact hne1),
        OnePoint.affineChart.left_inv (by rw [OnePoint.affineChart_source]; exact hgz₀_fin)] at h1
      exact h1
    have hhur := TauCeti.hurwitz_eventually_exists_eq Metric.isOpen_ball
      (convex_ball c₀ (r / 2)).isPreconnected hF_diff hF_unif.tendstoLocallyUniformlyOn
      (Metric.mem_ball_self (half_pos hr_pos)) rfl hG_nc (half_pos hr_pos)
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hhur.and hev_in_KS2)
    obtain ⟨⟨w₁, hw₁B, hw₁eq⟩, hS₂₁⟩ := hK₀ K₀ le_rfl
    obtain ⟨⟨w₂, hw₂B, hw₂eq⟩, hS₂₂⟩ := hK₀ (K₀ + 1) (Nat.le_succ K₀)
    have hmem₁ : g z₀ ∈ f^[φ (ψ K₀)] '' U := by
      refine ⟨e.symm w₁, (hr_sub w₁ (hBcl_sub (Metric.ball_subset_closedBall hw₁B.1))).2.1, ?_⟩
      have hne1 : f^[φ (ψ K₀)] (e.symm w₁) ≠ (∞ : OnePoint ℂ) := by
        have := hKS2_ne_inf _ (hS₂₁ w₁ (Metric.ball_subset_closedBall hw₁B.1))
        simpa using this
      have h1 := congrArg OnePoint.affineChart.symm hw₁eq
      rw [OnePoint.affineChart.left_inv (by rw [OnePoint.affineChart_source]; exact hne1),
        OnePoint.affineChart.left_inv (by
          rw [OnePoint.affineChart_source, e.left_inv hz₀e]; exact hgz₀_fin)] at h1
      simpa [e.left_inv hz₀e, c₀] using h1
    have hmem₂ : g z₀ ∈ f^[φ (ψ (K₀ + 1))] '' U := by
      refine ⟨e.symm w₂, (hr_sub w₂ (hBcl_sub (Metric.ball_subset_closedBall hw₂B.1))).2.1, ?_⟩
      have hne2 : f^[φ (ψ (K₀ + 1))] (e.symm w₂) ≠ (∞ : OnePoint ℂ) := by
        have := hKS2_ne_inf _ (hS₂₂ w₂ (Metric.ball_subset_closedBall hw₂B.1))
        simpa using this
      have h2 := congrArg OnePoint.affineChart.symm hw₂eq
      rw [OnePoint.affineChart.left_inv (by rw [OnePoint.affineChart_source]; exact hne2),
        OnePoint.affineChart.left_inv (by
          rw [OnePoint.affineChart_source, e.left_inv hz₀e]; exact hgz₀_fin)] at h2
      simpa [e.left_inv hz₀e, c₀] using h2
    have hne_idx : φ (ψ K₀) ≠ φ (ψ (K₀ + 1)) :=
      (hφ_mono.comp hψ_mono (Nat.lt_succ_self K₀)).ne
    exact Set.disjoint_left.mp (hdisj _ _ hne_idx) hmem₁ hmem₂
  -- Constant limit contradicts `hφ_ge`.
  obtain ⟨c, hc⟩ := hg_const
  have hunif : TendstoUniformlyOn (fun k ↦ riemannSphereEquiv ∘ f^[φ (ψ k)])
      (fun _ ↦ riemannSphereEquiv c) atTop K := by
    have h1 := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 (hconv.mono hKU)
    refine h1.congr_right fun x hx ↦ ?_
    simp [hc x (hKU hx)]
  have hlt := (Metric.tendstoUniformlyOn_iff.mp hunif) (ε / 3) (by linarith)
  obtain ⟨k, hk⟩ := hlt.exists
  have hdiam_le : Metric.diam (riemannSphereEquiv '' (f^[φ (ψ k)] '' K)) ≤ 2 * (ε / 3) := by
    refine Metric.diam_le_of_forall_dist_le (by linarith) ?_
    rintro _ ⟨_, ⟨x, hxK, rfl⟩, rfl⟩ _ ⟨_, ⟨y, hyK, rfl⟩, rfl⟩
    calc dist (riemannSphereEquiv (f^[φ (ψ k)] x)) (riemannSphereEquiv (f^[φ (ψ k)] y))
        ≤ dist (riemannSphereEquiv (f^[φ (ψ k)] x)) (riemannSphereEquiv c) +
          dist (riemannSphereEquiv c) (riemannSphereEquiv (f^[φ (ψ k)] y)) := dist_triangle _ _ _
      _ = dist (riemannSphereEquiv c) (riemannSphereEquiv (f^[φ (ψ k)] x)) +
          dist (riemannSphereEquiv c) (riemannSphereEquiv (f^[φ (ψ k)] y)) := by rw [dist_comm]
      _ ≤ ε / 3 + ε / 3 := add_le_add (le_of_lt (hk x hxK)) (le_of_lt (hk y hyK))
      _ = 2 * (ε / 3) := by ring
  linarith [hφ_ge (ψ k)]

/-- The closed spherical cap `{y : S² | r ≤ dist y x}` (for `0 < r ≤ 2`) is connected. -/
private lemma isConnected_sphericalCap (x : S2) {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2) :
    IsConnected { y : S2 | r ≤ dist y x } := by
  let negX : S2 := ⟨-x.1, by simp⟩
  have hnorm_x : ‖x.1‖ = 1 := by simp
  have hnegX_dist : dist negX x = 2 := by
    change ‖(-x.1) - x.1‖ = 2
    rw [show -x.1 - x.1 = (-2 : ℝ) • x.1 by module, norm_smul, Real.norm_eq_abs, hnorm_x]
    norm_num
  have hnegX_mem : negX ∈ { y : S2 | r ≤ dist y x } := by
    change r ≤ dist negX x
    linarith
  refine ⟨⟨negX, hnegX_mem⟩, ?_⟩
  suffices hpc : IsPathConnected { y : S2 | r ≤ dist y x } from hpc.isConnected.isPreconnected
  refine ⟨negX, hnegX_mem, fun {y} hy ↦ ?_⟩
  have hnorm_y : ‖y.1‖ = 1 := by simp
  have hdist_xy : r ≤ ‖y.1 - x.1‖ := hy
  have hy_ne_x : y.1 ≠ x.1 := fun h ↦ by
    rw [h, sub_self, norm_zero] at hdist_xy
    linarith
  let c : ℝ := @inner ℝ _ _ y.1 x.1
  have hc_lt1 : c < 1 := by
    have hsq : ‖y.1 - x.1‖ ^ 2 = 2 - 2 * c := by
      rw [norm_sub_sq_real, hnorm_y, hnorm_x]
      ring
    have hpos : 0 < ‖y.1 - x.1‖ ^ 2 := sq_pos_of_pos (lt_of_lt_of_le hr0 hdist_xy)
    linarith
  have hc_ge : -1 ≤ c := by
    have hcs := abs_real_inner_le_norm y.1 x.1
    rw [hnorm_y, hnorm_x, mul_one] at hcs
    linarith [(abs_le.mp hcs).1]
  let chord : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ (1 - t) • y.1 + t • (-x.1)
  have hchord_sq : ∀ t : ℝ, ‖chord t‖ ^ 2 = (1 - t) ^ 2 + t ^ 2 - 2 * (1 - t) * t * c := by
    intro t
    have h1 : chord t = (1 - t) • y.1 - t • x.1 := by simp [chord, sub_eq_add_neg]
    rw [h1, norm_sub_sq_real, norm_smul, norm_smul, hnorm_y, hnorm_x, Real.norm_eq_abs,
      Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right, mul_one, mul_one,
      sq_abs, sq_abs]
    ring
  have hchord_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, chord t ≠ 0 := by
    intro t ht h0
    have hsq0 : ‖chord t‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow two_ne_zero]
    rw [hchord_sq] at hsq0
    have hge : (1 - t) ^ 2 + t ^ 2 - 2 * (1 - t) * t * c ≥
        (1 - 2 * t) ^ 2 + 2 * (1 - t) * t * (1 - c) := by ring_nf; linarith
    have h1 : 0 ≤ (1 - 2 * t) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ 2 * (1 - t) * t * (1 - c) := by
      have : 0 ≤ 1 - t := by linarith [ht.2]
      have : 0 ≤ t := ht.1
      have : 0 < 1 - c := by linarith
      positivity
    have ht_half : (1 - 2 * t) ^ 2 = 0 := by linarith
    have ht_eq : t = 1 / 2 := by nlinarith
    rw [ht_eq] at hsq0
    nlinarith
  have hchord_cont : Continuous chord :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let γ_fun : unitInterval → S2 := fun t ↦
    ⟨‖chord t.1‖⁻¹ • chord t.1, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hchord_ne t.1 t.2))⟩
  have hγ_cont : Continuous γ_fun := by
    refine Continuous.subtype_mk ?_ _
    have hinv : Continuous (fun t : unitInterval ↦ ‖chord t.1‖⁻¹) :=
      (continuous_norm.comp (hchord_cont.comp continuous_subtype_val)).inv₀ fun t ↦
        norm_ne_zero_iff.mpr (hchord_ne t.1 t.2)
    exact hinv.smul (hchord_cont.comp continuous_subtype_val)
  refine ⟨⟨⟨fun t ↦ γ_fun (unitInterval.symm t), hγ_cont.comp unitInterval.continuous_symm⟩,
    ?_, ?_⟩, ?_⟩
  · apply Subtype.ext
    simp [γ_fun, chord, hnorm_x, negX]
  · apply Subtype.ext
    simp [γ_fun, chord, hnorm_y]
  · intro t
    change r ≤ ‖(γ_fun (unitInterval.symm t)).1 - x.1‖
    set s : ℝ := (unitInterval.symm t).1
    have hs0 : 0 ≤ s := (unitInterval.symm t).2.1
    have hs1 : s ≤ 1 := (unitInterval.symm t).2.2
    have hns_pos : 0 < ‖chord s‖ := norm_pos_iff.mpr (hchord_ne s ⟨hs0, hs1⟩)
    have hinner_le : @inner ℝ _ _ (γ_fun (unitInterval.symm t)).1 x.1 ≤ c := by
      have hin : @inner ℝ _ _ (γ_fun (unitInterval.symm t)).1 x.1 =
          ((1 - s) * c - s) / ‖chord s‖ := by
        change @inner ℝ _ _ (‖chord s‖⁻¹ • ((1 - s) • y.1 + s • (-x.1))) x.1 = _
        rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          inner_neg_left, real_inner_self_eq_norm_sq, hnorm_x, one_pow, div_eq_inv_mul]
        ring
      rw [hin, div_le_iff₀ hns_pos]
      by_cases hnum : (1 - s) * c - s ≤ 0
      · by_cases hc0 : 0 ≤ c
        · exact hnum.trans (mul_nonneg hc0 hns_pos.le)
        · have hnorm_le1 : ‖chord s‖ ≤ 1 := by
            calc ‖chord s‖
                ≤ ‖(1 - s) • y.1‖ + ‖s • (-x.1)‖ := norm_add_le _ _
              _ = (1 - s) + s := by
                  rw [norm_smul, norm_smul, norm_neg, hnorm_y, hnorm_x, Real.norm_eq_abs,
                    Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg hs0]
                  ring
              _ = 1 := by ring
          nlinarith
      · push Not at hnum
        have hc_pos : 0 < c := by nlinarith
        have hsq_le : ((1 - s) * c - s) ^ 2 ≤ (c * ‖chord s‖) ^ 2 := by
          rw [mul_pow, hchord_sq s]
          have hfac : c ^ 2 * ((1 - s) ^ 2 + s ^ 2 - 2 * (1 - s) * s * c) -
              ((1 - s) * c - s) ^ 2 = s * (1 - c ^ 2) * (2 * (1 - s) * c - s) := by ring
          have h1c2 : 0 < 1 - c ^ 2 := by nlinarith
          have h2sc : 0 ≤ 2 * (1 - s) * c - s := by linarith
          have hprod : 0 ≤ s * (1 - c ^ 2) * (2 * (1 - s) * c - s) := by positivity
          linarith
        nlinarith [mul_nonneg hc_pos.le hns_pos.le]
    have hnorm_γ : ‖(γ_fun (unitInterval.symm t)).1‖ = 1 := by simp
    have hsq_ge : ‖y.1 - x.1‖ ^ 2 ≤ ‖(γ_fun (unitInterval.symm t)).1 - x.1‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_sub_sq_real, hnorm_y, hnorm_x, hnorm_γ]
      linarith
    have hle : ‖y.1 - x.1‖ ≤ ‖(γ_fun (unitInterval.symm t)).1 - x.1‖ := by
      nlinarith [norm_nonneg (y.1 - x.1), norm_nonneg ((γ_fun (unitInterval.symm t)).1 - x.1)]
    exact hdist_xy.trans hle

private lemma locallyPathConnectedSpace_onePoint : LocallyPathConnectedSpace (OnePoint ℂ) := by
  refine LocallyPathConnectedSpace.of_bases
    (p := fun z r ↦ 0 < r ∧ Metric.ball (chartAt ℂ z z) r ⊆ (chartAt ℂ z).target)
    (s := fun z r ↦ (chartAt ℂ z).symm '' Metric.ball (chartAt ℂ z z) r) (fun z ↦ ?_) ?_
  · let e := chartAt ℂ z
    have hze : z ∈ e.source := mem_chart_source ℂ z
    have hzt : e z ∈ e.target := e.map_source hze
    refine Filter.hasBasis_iff.mpr fun t ↦ ?_
    constructor
    · intro ht
      have hpre : e.symm ⁻¹' t ∩ e.target ∈ 𝓝 (e z) :=
        inter_mem ((e.continuousAt_symm hzt).preimage_mem_nhds (by rwa [e.left_inv hze]))
          (e.open_target.mem_nhds hzt)
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hpre
      refine ⟨r, ⟨hr_pos, hr_sub.trans inter_subset_right⟩, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      exact (hr_sub hw).1
    · rintro ⟨r, ⟨hr_pos, hr_sub⟩, hrt⟩
      refine Filter.mem_of_superset ?_ hrt
      have hopen : IsOpen (e.symm '' Metric.ball (e z) r) :=
        e.isOpen_image_symm_of_subset_target Metric.isOpen_ball hr_sub
      refine hopen.mem_nhds ⟨e z, Metric.mem_ball_self hr_pos, e.left_inv hze⟩
  · intro z r ⟨hr_pos, hr_sub⟩
    exact ((convex_ball (chartAt ℂ z z) r).isPathConnected (Metric.nonempty_ball.mpr hr_pos)).image'
      ((chartAt ℂ z).continuousOn_symm.mono hr_sub)

private lemma connectedSpace_onePoint_local : ConnectedSpace (OnePoint ℂ) := by
  have hpre : IsPreconnected (Set.univ : Set (OnePoint ℂ)) := by
    have hdense : DenseRange (OnePoint.some : ℂ → OnePoint ℂ) := OnePoint.denseRange_coe
    rw [← hdense.closure_eq, ← Set.image_univ]
    have hcont : Continuous (OnePoint.some : ℂ → OnePoint ℂ) := OnePoint.continuous_coe
    exact (isPreconnected_univ.image OnePoint.some hcont.continuousOn).closure
  exact { toPreconnectedSpace := preconnectedSpace_iff_univ.mpr hpre,
          toNonempty := ⟨(∞ : OnePoint ℂ)⟩ }

/-- If `U` is open, `C = Uᶜ` is contained in a connected component `E` of `Kᶜ` (where `K ⊆ U` is
compact and connected), then `K` is contained in a simply connected open subset `W ⊆ U`. -/
private lemma exists_isSimplyConnected_superset_of_compl_subset {U K : Set (OnePoint ℂ)}
    (hU_open : IsOpen U) (hK_cpt : IsCompact K) (hK_conn : IsConnected K) (_hKU : K ⊆ U)
    {p : OnePoint ℂ} (hpK : p ∉ K)
    (hcompl_sub : Uᶜ ⊆ connectedComponentIn Kᶜ p) :
    ∃ W : Set (OnePoint ℂ), IsOpen W ∧ IsSimplyConnected W ∧ K ⊆ W ∧ W ⊆ U := by
  classical
  have _ : LocallyPathConnectedSpace (OnePoint ℂ) := locallyPathConnectedSpace_onePoint
  have _ : ConnectedSpace (OnePoint ℂ) := connectedSpace_onePoint_local
  let E : Set (OnePoint ℂ) := connectedComponentIn Kᶜ p
  have hKc_open : IsOpen Kᶜ := hK_cpt.isClosed.isOpen_compl
  have hE_open : IsOpen E := hKc_open.connectedComponentIn
  have hE_conn : IsConnected E :=
    ⟨⟨p, mem_connectedComponentIn hpK⟩, isPreconnected_connectedComponentIn⟩
  have hE_pc : IsPathConnected E := hE_open.isConnected_iff_isPathConnected.mp hE_conn
  -- Cover compact `Uᶜ ⊆ E` by finitely many compact connected chart-balls inside `E`,
  -- each linked to `p` by a path inside `E`.
  have hball_at : ∀ x ∈ Uᶜ, ∃ (V B : Set (OnePoint ℂ)) (γ : Path p x),
      IsOpen V ∧ x ∈ V ∧ V ⊆ B ∧ IsCompact B ∧ IsConnected B ∧ B ⊆ E ∧
      (∀ t, γ t ∈ E) := by
    intro x hx
    have hxE : x ∈ E := hcompl_sub hx
    let e := chartAt ℂ x
    have hxe : x ∈ e.source := mem_chart_source ℂ x
    have hxt : e x ∈ e.target := e.map_source hxe
    have hpre : e.symm ⁻¹' E ∩ e.target ∈ 𝓝 (e x) :=
      inter_mem ((e.continuousAt_symm hxt).preimage_mem_nhds
        (by rw [e.left_inv hxe]; exact hE_open.mem_nhds hxE)) (e.open_target.mem_nhds hxt)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hpre
    let r' : ℝ := r / 2
    have hr'_pos : 0 < r' := half_pos hr_pos
    have hcl_sub : Metric.closedBall (e x) r' ⊆ Metric.ball (e x) r :=
      Metric.closedBall_subset_ball (half_lt_self hr_pos)
    let V : Set (OnePoint ℂ) := e.symm '' Metric.ball (e x) r'
    let B : Set (OnePoint ℂ) := e.symm '' Metric.closedBall (e x) r'
    obtain ⟨γ, hγ⟩ := hE_pc.joinedIn p (mem_connectedComponentIn hpK) x hxE
    refine ⟨V, B, γ, ?_, ?_, ?_, ?_, ?_, ?_, hγ⟩
    · exact e.isOpen_image_symm_of_subset_target Metric.isOpen_ball
        ((Metric.ball_subset_closedBall.trans hcl_sub).trans (hr_sub.trans inter_subset_right))
    · exact ⟨e x, Metric.mem_ball_self hr'_pos, e.left_inv hxe⟩
    · exact Set.image_mono Metric.ball_subset_closedBall
    · exact (isCompact_closedBall (e x) r').image_of_continuousOn
        (e.continuousOn_symm.mono (hcl_sub.trans (hr_sub.trans inter_subset_right)))
    · exact ((convex_closedBall (e x) r').isConnected (Metric.nonempty_closedBall.mpr hr'_pos.le))
        |>.image _ (e.continuousOn_symm.mono (hcl_sub.trans (hr_sub.trans inter_subset_right)))
    · rintro _ ⟨w, hw, rfl⟩
      exact (hr_sub (hcl_sub hw)).1
  choose V B γ hV_open hxV hVB hB_cpt hB_conn hBE hγE using hball_at
  have hUc_cpt : IsCompact Uᶜ := hU_open.isClosed_compl.isCompact
  obtain ⟨s, hs_sub⟩ := hUc_cpt.elim_nhds_subcover' V
    (fun x hx ↦ (hV_open x hx).mem_nhds (hxV x hx))
  let F : Set (OnePoint ℂ) :=
    insert p ((⋃ x ∈ s, B x.1 x.2) ∪ (⋃ x ∈ s, range (γ x.1 x.2)))
  have hF_closed : IsClosed F := by
    refine IsClosed.union isClosed_singleton (IsClosed.union ?_ ?_)
    · exact isClosed_biUnion_finset fun x _ ↦ (hB_cpt x.1 x.2).isClosed
    · exact isClosed_biUnion_finset fun x _ ↦ (isCompact_range (γ x.1 x.2).continuous).isClosed
  have hF_sub_E : F ⊆ E := by
    rintro z (rfl | h1 | h2)
    · exact mem_connectedComponentIn hpK
    · obtain ⟨x, _, hzx⟩ := Set.mem_iUnion₂.mp h1
      exact hBE x.1 x.2 hzx
    · obtain ⟨x, _, t, rfl⟩ := Set.mem_iUnion₂.mp h2
      exact hγE x.1 x.2 t
  have hUc_sub_F : Uᶜ ⊆ F := by
    intro z hz
    obtain ⟨x, hxs, hzx⟩ := Set.mem_iUnion₂.mp (hs_sub hz)
    exact Or.inr (Or.inl (Set.mem_biUnion hxs (hVB x.1 x.2 hzx)))
  have hF_conn : IsConnected F := by
    refine ⟨⟨p, Or.inl rfl⟩, ?_⟩
    have hpiece : ∀ x : (Uᶜ : Set (OnePoint ℂ)),
        IsPreconnected (B x.1 x.2 ∪ range (γ x.1 x.2)) := fun x ↦
      (hB_conn x.1 x.2).isPreconnected.union x.1
        (hVB x.1 x.2 (hxV x.1 x.2)) ⟨1, (γ x.1 x.2).target⟩
        (isPreconnected_range (γ x.1 x.2).continuous)
    let 𝒞 : Set (Set (OnePoint ℂ)) :=
      insert {p} ((fun x : (Uᶜ : Set (OnePoint ℂ)) ↦ B x.1 x.2 ∪ range (γ x.1 x.2)) ''
        (s : Set (Uᶜ : Set (OnePoint ℂ))))
    have hF_eq : F = ⋃₀ 𝒞 := by
      ext z
      simp only [F, 𝒞, mem_insert_iff, mem_union, mem_iUnion, mem_sUnion, mem_image,
        Finset.mem_coe, exists_eq_or_imp, mem_singleton_iff]
      constructor
      · rintro (rfl | ⟨x, hxs, hzx⟩ | ⟨x, hxs, hzx⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨_, ⟨x, hxs, rfl⟩, Or.inl hzx⟩
        · exact Or.inr ⟨_, ⟨x, hxs, rfl⟩, Or.inr hzx⟩
      · rintro (rfl | ⟨_, ⟨x, hxs, rfl⟩, hzx | hzx⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨x, hxs, hzx⟩)
        · exact Or.inr (Or.inr ⟨x, hxs, hzx⟩)
    rw [hF_eq]
    refine isPreconnected_sUnion p 𝒞 ?_ ?_
    · rintro T (rfl | ⟨x, _, rfl⟩)
      · exact Set.mem_singleton p
      · exact Or.inr ⟨0, (γ x.1 x.2).source⟩
    · rintro T (rfl | ⟨x, _, rfl⟩)
      · exact isPreconnected_singleton
      · exact hpiece x
  -- Let `W` be the connected component of `Fᶜ` containing `K`.
  obtain ⟨xK, hxK⟩ := hK_conn.nonempty
  have hKF : K ⊆ Fᶜ := fun z hzK hzF ↦
    (connectedComponentIn_subset Kᶜ p (hF_sub_E hzF)) hzK
  let W : Set (OnePoint ℂ) := connectedComponentIn Fᶜ xK
  have hW_open : IsOpen W := hF_closed.isOpen_compl.connectedComponentIn
  have hW_conn : IsConnected W :=
    ⟨⟨xK, mem_connectedComponentIn (hKF hxK)⟩, isPreconnected_connectedComponentIn⟩
  have hKW : K ⊆ W := hK_conn.isPreconnected.subset_connectedComponentIn hxK hKF
  have hWU : W ⊆ U := fun z hzW ↦ by
    by_contra hzUc
    exact connectedComponentIn_subset Fᶜ xK hzW (hUc_sub_F hzUc)
  have hW_ne_univ : W ≠ Set.univ := fun huniv ↦ by
    have hpW : p ∈ W := huniv.symm ▸ Set.mem_univ p
    exact connectedComponentIn_subset Fᶜ xK hpW (Or.inl rfl)
  -- Show `Wᶜ` is connected: every point of `Wᶜ` connects to `p` inside `Wᶜ`.
  have hWc_conn : IsConnected Wᶜ := by
    have hF_sub_Wc : F ⊆ Wᶜ := fun z hzF hzW ↦ connectedComponentIn_subset Fᶜ xK hzW hzF
    refine ⟨⟨p, hF_sub_Wc (Or.inl rfl)⟩, ?_⟩
    suffices hall : ∀ z ∈ Wᶜ, z ∈ connectedComponentIn Wᶜ p by
      have heq : Wᶜ = connectedComponentIn Wᶜ p :=
        Set.Subset.antisymm hall (connectedComponentIn_subset Wᶜ p)
      rw [heq]
      exact isPreconnected_connectedComponentIn
    intro z hzWc
    by_cases hzF : z ∈ F
    · exact hF_conn.isPreconnected.subset_connectedComponentIn (Or.inl rfl) hF_sub_Wc hzF
    · let Q : Set (OnePoint ℂ) := connectedComponentIn Fᶜ z
      have hQ_disj_W : Disjoint Q W := by
        rw [Set.disjoint_left]
        intro w hwQ hwW
        have heqQ : Q = connectedComponentIn Fᶜ w := connectedComponentIn_eq hwQ
        have heqW : W = connectedComponentIn Fᶜ w := connectedComponentIn_eq hwW
        exact hzWc (heqW ▸ heqQ ▸ mem_connectedComponentIn hzF)
      have hQ_sub_Wc : Q ⊆ Wᶜ := Set.subset_compl_iff_disjoint_right.mpr hQ_disj_W
      have hclQ_sub_Wc : closure Q ⊆ Wᶜ := closure_minimal hQ_sub_Wc hW_open.isClosed_compl
      have hmeet : (closure Q ∩ F).Nonempty := by
        by_contra hdisj
        rw [Set.not_nonempty_iff_eq_empty] at hdisj
        have hQ_closed : IsClosed Q := by
          rw [← closure_subset_iff_isClosed]
          have hsub : closure Q ⊆ Fᶜ := fun u hu huF ↦
            Set.notMem_empty u (hdisj ▸ (⟨hu, huF⟩ : u ∈ closure Q ∩ F))
          exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
            (subset_closure (mem_connectedComponentIn hzF)) hsub
        have hQ_open : IsOpen Q := hF_closed.isOpen_compl.connectedComponentIn
        have hQ_clopen : IsClopen Q := ⟨hQ_closed, hQ_open⟩
        rcases isClopen_iff.mp hQ_clopen with h0 | huniv
        · exact Set.notMem_empty z (h0 ▸ mem_connectedComponentIn hzF)
        · have hpQ : p ∈ Q := huniv.symm ▸ Set.mem_univ p
          exact connectedComponentIn_subset Fᶜ z hpQ (Or.inl rfl)
      obtain ⟨q, hq_clQ, hqF⟩ := hmeet
      have hUF_pre : IsPreconnected (closure Q ∪ F) :=
        isPreconnected_connectedComponentIn.closure.union q hq_clQ hqF hF_conn.isPreconnected
      exact hUF_pre.subset_connectedComponentIn (Or.inr (Or.inl rfl))
        (Set.union_subset hclQ_sub_Wc hF_sub_Wc)
        (Or.inl (subset_closure (mem_connectedComponentIn hzF)))
  have hW_sc : IsSimplyConnected W :=
    (isSimplyConnected_iff_sphereConnectivity_eq_one hW_open hW_conn hW_ne_univ).mpr
      (sphereConnectivity_eq_one_iff_isConnected_compl.mpr hWc_conn)
  exact ⟨W, hW_open, hW_sc, hKW, hWU⟩

private lemma isOpen_sdiff_connectedComponentIn {S : Set (OnePoint ℂ)} (hS : IsOpen S)
    (p : OnePoint ℂ) : IsOpen (S \ connectedComponentIn S p) := by
  have _ : LocallyPathConnectedSpace (OnePoint ℂ) := locallyPathConnectedSpace_onePoint
  rw [isOpen_iff_mem_nhds]
  intro w ⟨hwS, hwnp⟩
  have hcw_open : IsOpen (connectedComponentIn S w) := hS.connectedComponentIn
  refine Filter.mem_of_superset (hcw_open.mem_nhds (mem_connectedComponentIn hwS)) fun u hu ↦ ?_
  refine ⟨connectedComponentIn_subset S w hu, fun hup ↦ hwnp ?_⟩
  have h1 : connectedComponentIn S w = connectedComponentIn S u := connectedComponentIn_eq hu
  have h2 : connectedComponentIn S p = connectedComponentIn S u := connectedComponentIn_eq hup
  exact h2.symm ▸ h1 ▸ mem_connectedComponentIn hwS

/-- A critical-point-free wandering Fatou component tail is simply connected. -/
private lemma isSimplyConnected_of_wandering_unramified {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK ∅ f) {U : Set (OnePoint ℂ)} (hU : IsFatouComponent ∅ f U)
    (hdisj : ∀ m n : ℕ, m ≠ n → Disjoint (f^[m] '' U) (f^[n] '' U))
    (hreg : ∀ n : ℕ, ∀ x ∈ f^[n] '' U, localMultiplicity f x = 1) :
    IsSimplyConnected U := by
  have _ : LocallyPathConnectedSpace (OnePoint ℂ) := locallyPathConnectedSpace_onePoint
  have hf_cont : Continuous f := continuous_of_isClassK_empty hf
  have hf_open : IsOpenMap f := isOpenMap_of_isClassK_empty hf
  have hS2_bdd : ∀ A : Set S2, Bornology.IsBounded A := fun A ↦
    (isCompact_univ : IsCompact (Set.univ : Set S2)).isBounded.subset (Set.subset_univ A)
  by_contra hnot_sc
  have hU_pc : IsPathConnected U := hU.isOpen.isConnected_iff_isPathConnected.mp hU.isConnected
  rw [isSimplyConnected_iff_exists_homotopy_refl_forall_mem] at hnot_sc
  push Not at hnot_sc
  obtain ⟨x₀, γ₀, hγ₀_mem, hγ₀_nontriv⟩ := hnot_sc hU_pc
  have hx₀U : x₀ ∈ U := by simpa using hγ₀_mem 0
  let Un : ℕ → Set (OnePoint ℂ) := fun n ↦ f^[n] '' U
  let xn : ℕ → OnePoint ℂ := fun n ↦ f^[n] x₀
  let Kn : ℕ → Set (OnePoint ℂ) := fun n ↦ f^[n] '' range γ₀
  let pn : ℕ → OnePoint ℂ := fun n ↦
    riemannSphereEquiv.symm ⟨-(riemannSphereEquiv (xn n)).1, by simp⟩
  let En : ℕ → Set (OnePoint ℂ) := fun n ↦ connectedComponentIn (Kn n)ᶜ (pn n)
  let Dtilde : ℕ → Set (OnePoint ℂ) := fun n ↦ (En n)ᶜ
  let Dn : ℕ → Set (OnePoint ℂ) := fun n ↦ Dtilde n \ Kn n
  have hKn_cpt : ∀ n, IsCompact (Kn n) := fun n ↦
    (isCompact_range γ₀.continuous).image (hf_cont.iterate n)
  have hKn_conn : ∀ n, IsConnected (Kn n) := fun n ↦
    (isConnected_range γ₀.continuous).image (f^[n]) (hf_cont.iterate n).continuousOn
  have hKn_sub : ∀ n, Kn n ⊆ Un n := fun n ↦ by
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨γ₀ t, hγ₀_mem t, rfl⟩
  have hxn_Kn : ∀ n, xn n ∈ Kn n := fun n ↦ ⟨x₀, ⟨0, γ₀.source⟩, rfl⟩
  have hdist_pn : ∀ n, dist (riemannSphereEquiv (pn n)) (riemannSphereEquiv (xn n)) = 2 := by
    intro n
    simp only [pn, riemannSphereEquiv.apply_symm_apply]
    have hnorm : ‖(riemannSphereEquiv (xn n)).1‖ = 1 := by simp
    change ‖-(riemannSphereEquiv (xn n)).1 - (riemannSphereEquiv (xn n)).1‖ = 2
    rw [show -(riemannSphereEquiv (xn n)).1 - (riemannSphereEquiv (xn n)).1 =
      (-2 : ℝ) • (riemannSphereEquiv (xn n)).1 by module,
      norm_smul, Real.norm_eq_abs, hnorm]
    norm_num
  have hDn_open_all : ∀ n : ℕ, IsOpen (Dn n) := fun n ↦ by
    have h1 : Dn n = (Kn n)ᶜ \ En n := by
      ext w; simp only [Dn, Dtilde, Set.mem_sdiff, Set.mem_compl_iff]; tauto
    rw [h1]
    exact isOpen_sdiff_connectedComponentIn (hKn_cpt n).isClosed.isOpen_compl (pn n)
  -- Claim 1: `γ_n = f^[n] ∘ γ₀` is NOT null-homotopic in `Un n`.
  have hγn_nontriv : ∀ n : ℕ, ¬ ∃ F : (γ₀.map (hf_cont.iterate n)).Homotopy (.refl (xn n)),
      ∀ t, F t ∈ Un n := by
    intro n ⟨H, hH_mem⟩
    have hcov := isCoveringMap_iterate_restrict hf hU hreg n
    let p : U → Un n := MapsTo.restrict (f^[n]) U (Un n) (fun _ hx ↦ mem_image_of_mem (f^[n]) hx)
    let γ₀U : C(unitInterval, U) :=
      ⟨fun t ↦ ⟨γ₀ t, hγ₀_mem t⟩, γ₀.continuous.subtype_mk _⟩
    let c₀U : C(unitInterval, U) := ContinuousMap.const unitInterval ⟨x₀, hx₀U⟩
    let HU : ContinuousMap.HomotopyRel (ContinuousMap.comp ⟨p, hcov.continuous⟩ γ₀U)
        (ContinuousMap.comp ⟨p, hcov.continuous⟩ c₀U) {0, 1} :=
      { toFun := fun q ↦ ⟨H q, hH_mem q⟩
        continuous_toFun := H.continuous.subtype_mk _
        map_zero_left := fun t ↦ Subtype.ext (H.map_zero_left t)
        map_one_left := fun t ↦ Subtype.ext (H.map_one_left t)
        prop' := fun t a ha ↦ by
          rcases ha with rfl | rfl
          · have h0 := H.prop' t 0 (Or.inl rfl)
            exact Subtype.ext h0
          · have h1 := H.prop' t 1 (Or.inr rfl)
            exact Subtype.ext h1 }
    have hrel := (hcov.homotopicRel_iff_comp (f₀ := γ₀U) (f₁ := c₀U) (S := {0, 1})
      ⟨0, Or.inl rfl, Subtype.ext γ₀.source⟩).mpr ⟨HU⟩
    obtain ⟨G⟩ := hrel
    let G_path : γ₀.Homotopy (Path.refl x₀) :=
      { toFun := fun q ↦ (G q).1
        continuous_toFun := continuous_subtype_val.comp G.continuous
        map_zero_left := fun t ↦ congrArg Subtype.val (G.map_zero_left t)
        map_one_left := fun t ↦ congrArg Subtype.val (G.map_one_left t)
        prop' := fun t a ha ↦ by
          rcases ha with rfl | rfl
          · exact congrArg Subtype.val (G.prop' t 0 (Or.inl rfl))
          · exact congrArg Subtype.val (G.prop' t 1 (Or.inr rfl)) }
    obtain ⟨q, hq⟩ := hγ₀_nontriv G_path
    exact hq (G q).2
  -- Claim 2: `diam_S (Kn n) → 0`, hence `diam_S (Dtilde n) → 0`.
  have hdiam_Kn : Tendsto (fun n : ℕ ↦ Metric.diam (riemannSphereEquiv '' Kn n)) atTop (𝓝 0) :=
    tendsto_diam_iterate_image_zero hf hU hdisj
      (by rintro _ ⟨t, rfl⟩; exact hγ₀_mem t) (isCompact_range γ₀.continuous)
  have hDtilde_ball : ∀ n : ℕ, Metric.diam (riemannSphereEquiv '' Kn n) < 1 →
      pn n ∉ Kn n ∧
      ∀ z ∈ Dtilde n, dist (riemannSphereEquiv z) (riemannSphereEquiv (xn n)) ≤
        Metric.diam (riemannSphereEquiv '' Kn n) + 1 / ((n : ℝ) + 1) := by
    intro n hlt1
    have hpn_not : pn n ∉ Kn n := by
      intro hmem
      have hle := Metric.dist_le_diam_of_mem (hS2_bdd _)
        (mem_image_of_mem riemannSphereEquiv hmem)
        (mem_image_of_mem riemannSphereEquiv (hxn_Kn n))
      rw [hdist_pn n] at hle
      linarith
    refine ⟨hpn_not, fun z hzD ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    let r : ℝ := min 2 (Metric.diam (riemannSphereEquiv '' Kn n) + 1 / ((n : ℝ) + 1))
    have hr_pos : 0 < r :=
      lt_min two_pos (add_pos_of_nonneg_of_pos Metric.diam_nonneg (by positivity))
    have hr_le2 : r ≤ 2 := min_le_left _ _
    let cap : Set (OnePoint ℂ) :=
      riemannSphereEquiv ⁻¹' { y : S2 | r ≤ dist y (riemannSphereEquiv (xn n)) }
    have hcap_eq : cap =
        riemannSphereEquiv.symm '' { y : S2 | r ≤ dist y (riemannSphereEquiv (xn n)) } := by
      ext w
      simp [cap, riemannSphereEquiv.symm_apply_eq]
    have hcap_conn : IsConnected cap := by
      rw [hcap_eq]
      exact (isConnected_sphericalCap (riemannSphereEquiv (xn n)) hr_pos hr_le2).image
        riemannSphereEquiv.symm riemannSphereEquiv.symm.continuous.continuousOn
    have hcap_disj : cap ⊆ (Kn n)ᶜ := by
      intro w hwcap hwK
      have hle := Metric.dist_le_diam_of_mem (hS2_bdd _)
        (mem_image_of_mem riemannSphereEquiv hwK)
        (mem_image_of_mem riemannSphereEquiv (hxn_Kn n))
      have hge : r ≤ dist (riemannSphereEquiv w) (riemannSphereEquiv (xn n)) := hwcap
      have hlt_r : Metric.diam (riemannSphereEquiv '' Kn n) < r := by
        apply lt_min (by linarith)
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      linarith
    have hpn_cap : pn n ∈ cap := by
      change r ≤ dist (riemannSphereEquiv (pn n)) (riemannSphereEquiv (xn n))
      rw [hdist_pn n]
      exact hr_le2
    have hz_cap : z ∈ cap := by
      change r ≤ dist (riemannSphereEquiv z) (riemannSphereEquiv (xn n))
      exact (min_le_right _ _).trans hgt.le
    exact hzD (hcap_conn.isPreconnected.subset_connectedComponentIn hpn_cap hcap_disj hz_cap)
  have hdiam_Dtilde : Tendsto (fun n : ℕ ↦ Metric.diam (riemannSphereEquiv '' Dtilde n))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h1 := (Metric.tendsto_atTop.mp hdiam_Kn) (min 1 (ε / 4)) (lt_min one_pos (by linarith))
    obtain ⟨N₁, hN₁⟩ := h1
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 / ε)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hn1 : N₁ ≤ n := le_of_max_le_left hn
    have hn2 : N₂ ≤ n := le_of_max_le_right hn
    have hdKn : Metric.diam (riemannSphereEquiv '' Kn n) < min 1 (ε / 4) := by
      have := hN₁ n hn1
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg] at this
    have hinv : 1 / ((n : ℝ) + 1) < ε / 4 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hN2_le : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2
      have hgt : 4 / ε < (n : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ hn_pos]
      have := (div_lt_iff₀ hε).mp hgt
      linarith
    have hball := (hDtilde_ball n (hdKn.trans_le (min_le_left _ _))).2
    have hdiam_le : Metric.diam (riemannSphereEquiv '' Dtilde n) ≤
        2 * (Metric.diam (riemannSphereEquiv '' Kn n) + 1 / ((n : ℝ) + 1)) := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      calc dist (riemannSphereEquiv a) (riemannSphereEquiv b)
          ≤ dist (riemannSphereEquiv a) (riemannSphereEquiv (xn n)) +
            dist (riemannSphereEquiv (xn n)) (riemannSphereEquiv b) := dist_triangle _ _ _
        _ = dist (riemannSphereEquiv a) (riemannSphereEquiv (xn n)) +
            dist (riemannSphereEquiv b) (riemannSphereEquiv (xn n)) := by
            rw [dist_comm (riemannSphereEquiv (xn n))]
        _ ≤ _ := add_le_add (hball a ha) (hball b hb)
        _ = 2 * (Metric.diam (riemannSphereEquiv '' Kn n) + 1 / ((n : ℝ) + 1)) := by ring
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg]
    have hdKn' : Metric.diam (riemannSphereEquiv '' Kn n) < ε / 4 :=
      hdKn.trans_le (min_le_right _ _)
    linarith
  -- Claim 3: For every `n` with `pn n ∉ Kn n`, `Dn n` meets `sphereJuliaSet ∅ f`.
  have hDn_meets_J : ∀ n : ℕ, pn n ∉ Kn n → (Dn n ∩ sphereJuliaSet ∅ f).Nonempty := by
    intro n hpn_not
    by_contra hdisjJ
    rw [Set.not_nonempty_iff_eq_empty] at hdisjJ
    have hDt_sub_Un : Dtilde n ⊆ Un n := by
      intro z hzD
      by_cases hzK : z ∈ Kn n
      · exact hKn_sub n hzK
      · have hzDn : z ∈ Dn n := ⟨hzD, hzK⟩
        have hDn_sub_F : Dn n ⊆ sphereFatouSet ∅ f := fun w hw ↦ by
          by_contra hwF
          exact Set.notMem_empty w (hdisjJ ▸ ⟨hw, hwF⟩)
        let C : Set (OnePoint ℂ) := connectedComponentIn (Dn n) z
        have hC_open : IsOpen C := (hDn_open_all n).connectedComponentIn
        have hmeetK : (closure C ∩ Kn n).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          have hcl_sub_Dn : closure C ⊆ Dn n := by
            intro w hw
            have hw_notK : w ∉ Kn n := fun hwK ↦ Set.notMem_empty w (hemp ▸ ⟨hw, hwK⟩)
            have hw_notE : w ∉ En n := by
              have hC_sub_Dtilde : C ⊆ Dtilde n :=
                (connectedComponentIn_subset (Dn n) z).trans Set.sdiff_subset
              have hDt_cl : IsClosed (Dtilde n) :=
                ((hKn_cpt n).isClosed.isOpen_compl.connectedComponentIn).isClosed_compl
              exact closure_minimal hC_sub_Dtilde hDt_cl hw
            exact ⟨hw_notE, hw_notK⟩
          have hC_cl : IsClosed C := by
            rw [← closure_subset_iff_isClosed]
            exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
              (subset_closure (mem_connectedComponentIn hzDn)) hcl_sub_Dn
          have _ : ConnectedSpace (OnePoint ℂ) := connectedSpace_onePoint_local
          rcases isClopen_iff.mp ⟨hC_cl, hC_open⟩ with h0 | huniv
          · exact Set.notMem_empty z (h0 ▸ mem_connectedComponentIn hzDn)
          · have hpC : pn n ∈ C := huniv.symm ▸ Set.mem_univ (pn n)
            exact (connectedComponentIn_subset (Dn n) z hpC).1 (mem_connectedComponentIn hpn_not)
        obtain ⟨q, hq_clC, hqK⟩ := hmeetK
        have hclC_sub_F : closure C ⊆ sphereFatouSet ∅ f := by
          intro w hw
          by_cases hwK : w ∈ Kn n
          · exact (isFatouComponent_iterate_image hf n hU).subset_sphereFatouSet (hKn_sub n hwK)
          · have hwDt : w ∈ Dtilde n :=
              closure_minimal ((connectedComponentIn_subset (Dn n) z).trans Set.sdiff_subset)
                ((hKn_cpt n).isClosed.isOpen_compl.connectedComponentIn).isClosed_compl hw
            exact hDn_sub_F ⟨hwDt, hwK⟩
        have hUn_eq : Un n = connectedComponentIn (sphereFatouSet ∅ f) q := by
          obtain ⟨w, _, hw_eq⟩ := isFatouComponent_iterate_image hf n hU
          change f^[n] '' U = _
          rw [hw_eq]
          exact connectedComponentIn_eq (hw_eq ▸ hKn_sub n hqK)
        rw [hUn_eq]
        exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
          hq_clC hclC_sub_F (subset_closure (mem_connectedComponentIn hzDn))
    have hcompl_sub : (Un n)ᶜ ⊆ En n := by
      intro z hz
      by_contra hzE
      exact hz (hDt_sub_Un hzE)
    obtain ⟨W, _, hW_sc, hKW, hW_sub⟩ :=
      exists_isSimplyConnected_superset_of_compl_subset
        (isFatouComponent_iterate_image hf n hU).isOpen (hKn_cpt n) (hKn_conn n)
        (hKn_sub n) hpn_not hcompl_sub
    have hnull := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp hW_sc).2
      (xn n) (γ₀.map (hf_cont.iterate n))
      (fun t ↦ hKW ⟨γ₀ t, ⟨t, rfl⟩, rfl⟩)
    obtain ⟨H, hH⟩ := hnull
    exact hγn_nontriv n ⟨H, fun t ↦ hW_sub (hH t)⟩
  -- Claim 4: Uniform continuity of `f` forces `f '' Dtilde n ⊆ Dtilde (n + 1)` for `n ≥ N₂`.
  have hf_uc : UniformContinuous (riemannSphereEquiv ∘ f ∘ riemannSphereEquiv.symm) :=
    CompactSpace.uniformContinuous_of_continuous
      (riemannSphereEquiv.continuous.comp (hf_cont.comp riemannSphereEquiv.symm.continuous))
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuous_iff.mp hf_uc (1 / 2) (by norm_num)
  obtain ⟨N₂a, hN₂a⟩ := (Metric.tendsto_atTop.mp hdiam_Dtilde) δ hδ_pos
  obtain ⟨N₂b, hN₂b⟩ := (Metric.tendsto_atTop.mp hdiam_Kn) 1 one_pos
  let N₂ : ℕ := max N₂a N₂b
  have hN₂ : ∀ n ≥ N₂, Metric.diam (riemannSphereEquiv '' Dtilde n) < δ ∧
      Metric.diam (riemannSphereEquiv '' Kn n) < 1 := fun n hn ↦ by
    have h1 := hN₂a n ((le_max_left N₂a N₂b).trans hn)
    have h2 := hN₂b n ((le_max_right N₂a N₂b).trans hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg] at h1 h2
    exact ⟨h1, h2⟩
  have hstep : ∀ n ≥ N₂, f '' Dtilde n ⊆ Dtilde (n + 1) := by
    intro n hn
    have hdt_lt : Metric.diam (riemannSphereEquiv '' Dtilde n) < δ := (hN₂ n hn).1
    have hkn1_lt : Metric.diam (riemannSphereEquiv '' Kn (n + 1)) < 1 :=
      (hN₂ (n + 1) (Nat.le_succ_of_le hn)).2
    have hpn_not : pn n ∉ Kn n := (hDtilde_ball n (hN₂ n hn).2).1
    have hpn1_not : pn (n + 1) ∉ Kn (n + 1) := (hDtilde_ball (n + 1) hkn1_lt).1
    have hxn_Dt : xn n ∈ Dtilde n := fun hE ↦
      (connectedComponentIn_subset (Kn n)ᶜ (pn n) hE) (hxn_Kn n)
    have hpn1_not_im : pn (n + 1) ∉ f '' Dtilde n := by
      rintro ⟨z, hzD, hfz⟩
      have hdist_z : dist (riemannSphereEquiv z) (riemannSphereEquiv (xn n)) < δ :=
        (Metric.dist_le_diam_of_mem (hS2_bdd _)
          (mem_image_of_mem riemannSphereEquiv hzD)
          (mem_image_of_mem riemannSphereEquiv hxn_Dt)).trans_lt hdt_lt
      have hdist_fz := hδ_uc hdist_z
      simp only [Function.comp_apply, riemannSphereEquiv.symm_apply_apply, hfz] at hdist_fz
      have hfxn : f (xn n) = xn (n + 1) := (Function.iterate_succ_apply' f n x₀).symm
      rw [hfxn, hdist_pn (n + 1)] at hdist_fz
      norm_num at hdist_fz
    have hDn_disj : Disjoint (f '' Dn n) (En (n + 1)) := by
      rw [Set.disjoint_left]
      intro y hy_im hyE
      let S : Set (En (n + 1)) := Subtype.val ⁻¹' (f '' Dn n)
      have hS_open : IsOpen S := (hf_open _ (hDn_open_all n)).preimage continuous_subtype_val
      have hS_closed : IsClosed S := by
        rw [← closure_subset_iff_isClosed]
        intro ⟨w, hwE⟩ hw_cl
        have hw_cl_amb : w ∈ closure (f '' Dn n) := by
          rw [mem_closure_iff_nhds]
          intro V hV
          obtain ⟨⟨u, huE⟩, huV, huS⟩ := mem_closure_iff_nhds.mp hw_cl
            (Subtype.val ⁻¹' V) (continuous_subtype_val.continuousAt.preimage_mem_nhds hV)
          exact ⟨u, huV, huS⟩
        have hDt_cpt : IsCompact (Dtilde n) :=
          ((hKn_cpt n).isClosed.isOpen_compl.connectedComponentIn).isClosed_compl.isCompact
        have hw_in_fDt : w ∈ f '' Dtilde n :=
          closure_minimal (Set.image_mono Set.sdiff_subset)
            (hDt_cpt.image hf_cont).isClosed hw_cl_amb
        obtain ⟨z, hzDt, rfl⟩ := hw_in_fDt
        by_cases hzK : z ∈ Kn n
        · exfalso
          have hfzK : f z ∈ Kn (n + 1) := by
            obtain ⟨u, hu, rfl⟩ := hzK
            exact ⟨u, hu, Function.iterate_succ_apply' f n u⟩
          exact (connectedComponentIn_subset (Kn (n + 1))ᶜ (pn (n + 1)) hwE) hfzK
        · exact ⟨z, ⟨hzDt, hzK⟩, rfl⟩
      have hEn1_conn : ConnectedSpace (En (n + 1)) :=
        isConnected_iff_connectedSpace.mp
          ⟨⟨pn (n + 1), mem_connectedComponentIn hpn1_not⟩, isPreconnected_connectedComponentIn⟩
      rcases isClopen_iff.mp ⟨hS_closed, hS_open⟩ with h0 | huniv
      · exact Set.notMem_empty (⟨y, hyE⟩ : En (n + 1)) (h0 ▸ hy_im)
      · have hpS : (⟨pn (n + 1), mem_connectedComponentIn hpn1_not⟩ : En (n + 1)) ∈ S :=
          huniv.symm ▸ Set.mem_univ _
        obtain ⟨z, hzDn, hfz⟩ := hpS
        exact hpn1_not_im ⟨z, hzDn.1, hfz⟩
    rintro _ ⟨z, hzDt, rfl⟩
    by_cases hzK : z ∈ Kn n
    · intro hE
      have hfzK : f z ∈ Kn (n + 1) := by
        obtain ⟨u, hu, rfl⟩ := hzK
        exact ⟨u, hu, Function.iterate_succ_apply' f n u⟩
      exact (connectedComponentIn_subset (Kn (n + 1))ᶜ (pn (n + 1)) hE) hfzK
    · exact Set.disjoint_left.mp hDn_disj ⟨z, ⟨hzDt, hzK⟩, rfl⟩
  -- Claim 5: By induction, `f^[k] '' Dn N₂ ⊆ Dtilde (N₂ + k)`, so `Dn N₂ ⊆ sphereFatouSet ∅ f`,
  -- contradicting `hDn_meets_J N₂`.
  have hiter_sub : ∀ k : ℕ, f^[k] '' Dn N₂ ⊆ Dtilde (N₂ + k) := by
    intro k
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq, image_id', Nat.add_zero]
      exact Set.sdiff_subset
    | succ k ih =>
      rw [Function.iterate_succ', Set.image_comp]
      exact (Set.image_mono ih).trans (hstep (N₂ + k) (Nat.le_add_right N₂ k))
  have hpnN₂_not : pn N₂ ∉ Kn N₂ := (hDtilde_ball N₂ (hN₂ N₂ le_rfl).2).1
  have hnormal_DnN₂ : IsNormalIterateOn ∅ f (Dn N₂) := by
    refine ⟨by simp, fun _ ↦ by simp [MapsTo], fun z hz W hW ↦ ?_⟩
    obtain ⟨ε, hε_pos, hεW⟩ := Metric.mem_uniformity_dist.mp hW
    obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hdiam_Dtilde) ε hε_pos
    have hfin : ∀ᶠ w in 𝓝[Dn N₂] z, ∀ m < K₀,
        dist (riemannSphereEquiv (f^[m] z)) (riemannSphereEquiv (f^[m] w)) < ε := by
      have hall : ∀ m ∈ Finset.range K₀, ∀ᶠ w in 𝓝 z,
          dist (riemannSphereEquiv (f^[m] z)) (riemannSphereEquiv (f^[m] w)) < ε := fun m _ ↦ by
        have hcont_m : ContinuousAt (fun w ↦
            dist (riemannSphereEquiv (f^[m] z)) (riemannSphereEquiv (f^[m] w))) z :=
          continuousAt_const.dist
            (riemannSphereEquiv.continuous.continuousAt.comp (hf_cont.iterate m).continuousAt)
        have ht := hcont_m.tendsto
        rw [dist_self] at ht
        exact ht.eventually (gt_mem_nhds hε_pos)
      exact mem_nhdsWithin_of_mem_nhds
        ((Filter.eventually_all_finset (Finset.range K₀)).mpr hall |> fun h ↦
          h.mono fun w hw m hm ↦ hw m (Finset.mem_range.mpr hm))
    filter_upwards [hfin, self_mem_nhdsWithin] with w hw_fin hw_mem m
    refine hεW ?_
    by_cases hm : m < K₀
    · exact hw_fin m hm
    · have hge : K₀ ≤ N₂ + m := by omega
      have hdiam_lt : Metric.diam (riemannSphereEquiv '' Dtilde (N₂ + m)) < ε := by
        have := hK₀ (N₂ + m) hge
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg] at this
      exact (Metric.dist_le_diam_of_mem (hS2_bdd _)
        (mem_image_of_mem riemannSphereEquiv (hiter_sub m (mem_image_of_mem _ hz)))
        (mem_image_of_mem riemannSphereEquiv (hiter_sub m (mem_image_of_mem _ hw_mem)))).trans_lt
        hdiam_lt
  have hsub_F : Dn N₂ ⊆ sphereFatouSet ∅ f :=
    subset_sphereFatouSet_of_isNormalIterateOn (hDn_open_all N₂) hnormal_DnN₂
  obtain ⟨z, hzDn, hzJ⟩ := hDn_meets_J N₂ hpnN₂_not
  exact hzJ (hsub_F hzDn)

/-- A covering map from a nonempty connected space onto a simply connected locally path-connected
space is bijective. -/
private lemma bijective_of_isCoveringMap_of_simplyConnectedSpace
    {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    [PreconnectedSpace E] [Nonempty E] [SimplyConnectedSpace B] [LocallyPathConnectedSpace B]
    {p : E → B} (hcov : IsCoveringMap p) :
    Bijective p := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  obtain ⟨s, ⟨hs_e₀, hs_lift⟩, _⟩ :=
    hcov.existsUnique_continuousMap_lifts (ContinuousMap.id B) (p e₀) e₀ rfl
  have hps : ∀ b : B, p (s b) = b := fun b ↦ congrFun hs_lift b
  have hsp : ∀ e : E, s (p e) = e := by
    have hcomp_eq : p ∘ (s ∘ p) = p ∘ id := by
      ext e; exact hps (p e)
    have heq := hcov.eq_of_comp_eq (s.continuous.comp hcov.continuous) continuous_id
      hcomp_eq e₀ hs_e₀
    exact congrFun heq
  exact ⟨Function.LeftInverse.injective hsp, Function.RightInverse.surjective hps⟩

/-- **Eventual simple connectivity and univalence on wandering Fatou components**:
if $f$ is a globally holomorphic non-Möbius class-$\mathbb{K}$ map (`IsClassK ∅ f`,
`¬ IsMobiusSphere f`) and $U$ is a wandering Fatou component (forward iterates pairwise disjoint),
then there exists $N \in \mathbb{N}$ such that for all $n \ge N$, $f^{[n]}(U)$ is simply connected
and $f$ maps $f^{[n]}(U)$ bijectively onto $f^{[n+1]}(U)$. -/
theorem exists_eventually_isSimplyConnected_and_bijOn
    {f : OnePoint ℂ → OnePoint ℂ} (hf : IsClassK ∅ f) (_hnm : ¬ IsMobiusSphere f)
    {U : Set (OnePoint ℂ)} (hU : IsFatouComponent ∅ f U)
    (hdisj : ∀ m n : ℕ, m ≠ n → Disjoint (f^[m] '' U) (f^[n] '' U)) :
    ∃ N : ℕ, ∀ n ≥ N,
      IsSimplyConnected (f^[n] '' U) ∧ BijOn f (f^[n] '' U) (f^[n + 1] '' U) := by
  have _ : LocallyPathConnectedSpace (OnePoint ℂ) := locallyPathConnectedSpace_onePoint
  obtain ⟨N₀, hN₀⟩ := exists_tail_localMultiplicity_eq_one hf hdisj
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hUn : IsFatouComponent ∅ f (f^[n] '' U) := isFatouComponent_iterate_image hf n hU
  have hUn1 : IsFatouComponent ∅ f (f^[n + 1] '' U) := isFatouComponent_iterate_image hf (n + 1) hU
  have hdisj_from : ∀ k : ℕ, N₀ ≤ k →
      ∀ a b : ℕ, a ≠ b → Disjoint (f^[a] '' (f^[k] '' U)) (f^[b] '' (f^[k] '' U)) := by
    intro k _ a b hab
    rw [← Set.image_comp, ← Function.iterate_add, ← Set.image_comp, ← Function.iterate_add]
    exact hdisj (a + k) (b + k) (by omega)
  have hreg_from : ∀ k : ℕ, N₀ ≤ k →
      ∀ m : ℕ, ∀ x ∈ f^[m] '' (f^[k] '' U), localMultiplicity f x = 1 := by
    intro k hk m x hx
    rw [← Set.image_comp, ← Function.iterate_add] at hx
    exact hN₀ (m + k) (by omega) x hx
  have hsc_n : IsSimplyConnected (f^[n] '' U) :=
    isSimplyConnected_of_wandering_unramified hf hUn (hdisj_from n hn) (hreg_from n hn)
  have hsc_n1 : IsSimplyConnected (f^[n + 1] '' U) :=
    isSimplyConnected_of_wandering_unramified hf hUn1
      (hdisj_from (n + 1) (Nat.le_succ_of_le hn)) (hreg_from (n + 1) (Nat.le_succ_of_le hn))
  refine ⟨hsc_n, ?_⟩
  have himg : f '' (f^[n] '' U) = f^[n + 1] '' U := by
    rw [Function.iterate_succ', Set.image_comp]
  let p : (f^[n] '' U : Set (OnePoint ℂ)) → (f^[n + 1] '' U : Set (OnePoint ℂ)) :=
    MapsTo.restrict f (f^[n] '' U) (f^[n + 1] '' U) (fun _ hx ↦ himg ▸ mem_image_of_mem f hx)
  have hcov : IsCoveringMap p := isCoveringMap_restrict_fatou hf hUn hUn1 himg (hN₀ n hn)
  have _ : PreconnectedSpace (f^[n] '' U : Set (OnePoint ℂ)) :=
    isPreconnected_iff_preconnectedSpace.mp hUn.isConnected.isPreconnected
  have _ : Nonempty (f^[n] '' U : Set (OnePoint ℂ)) := hUn.nonempty.to_subtype
  have _ : SimplyConnectedSpace (f^[n + 1] '' U : Set (OnePoint ℂ)) := hsc_n1
  have _ : LocallyPathConnectedSpace (f^[n + 1] '' U : Set (OnePoint ℂ)) :=
    hUn1.isOpen.locallyPathConnectedSpace
  have hbij := bijective_of_isCoveringMap_of_simplyConnectedSpace hcov
  refine ⟨fun _ hx ↦ himg ▸ mem_image_of_mem f hx, fun a ha b hb hab ↦ ?_, fun y hy ↦ ?_⟩
  · have hpeq : p ⟨a, ha⟩ = p ⟨b, hb⟩ := Subtype.ext hab
    exact congrArg Subtype.val (hbij.1 hpeq)
  · obtain ⟨⟨x, hx⟩, hfx⟩ := hbij.2 ⟨y, hy⟩
    exact ⟨x, hx, congrArg Subtype.val hfx⟩

end WanderingSimpleConnectivity

end PaperLib.Dynamics

