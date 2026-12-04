/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.RiemannUniformization.SurfaceHarmonic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.WithTopology
import TauCeti.Geometry.Manifold.Topology

public section

noncomputable section

namespace Complex.Uniformization

open Complex Filter Function InnerProductSpace Metric Real Set Topology
open scoped Manifold

section Cocycle

private def CocycleSpace {S G : Type*} (_U : S → Set S) (_τ : S → S → S → G) : Type _ := S × G

variable {S G : Type*} [TopologicalSpace S] [Group G] {U : S → Set S} {τ : S → S → S → G}

private def cocProj (e : CocycleSpace U τ) : S := Prod.fst (α := S) (β := G) e

private def cocFiber (e : CocycleSpace U τ) : G := Prod.snd (α := S) (β := G) e

private def cocSheet (U : S → Set S) (τ : S → S → S → G) (x : S) (h : G) (z : S) :
    CocycleSpace U τ := ((z, h * (τ x z z)⁻¹) : S × G)

private instance : TopologicalSpace (CocycleSpace U τ) :=
  TopologicalSpace.generateFrom
    {T | ∃ (x : S) (h : G) (W : Set S), IsOpen W ∧ W ⊆ U x ∧ T = cocSheet U τ x h '' W}

end Cocycle

theorem exists_global_section_of_local_action
    {S G Y : Type*} [TopologicalSpace S] [LocallyPathConnectedSpace S] [SimplyConnectedSpace S]
    [Group G] (act : G → Y → Y)
    (mul_act : ∀ g₁ g₂ y, act (g₁ * g₂) y = act g₁ (act g₂ y))
    (U : S → Set S) (hUo : ∀ x, IsOpen (U x)) (hxU : ∀ x, x ∈ U x)
    (s : S → S → Y)
    (hfaith : ∀ x z, z ∈ U x → ∀ g₁ g₂ : G,
      (∀ᶠ w in 𝓝 z, act g₁ (s x w) = act g₂ (s x w)) → g₁ = g₂)
    (hcompat : ∀ x y z, z ∈ U x ∩ U y → ∃ g : G, ∀ᶠ w in 𝓝 z, act g (s x w) = s y w) :
    ∃ F : S → Y, ∀ x : S, ∃ g : G, ∀ᶠ z in 𝓝 x, F z = act g (s x z) := by
  classical
  let τ : S → S → S → G := fun x y z ↦
    if h : z ∈ U x ∩ U y then (hcompat x y z h).choose else 1
  have hτ : ∀ x y z, z ∈ U x ∩ U y → ∀ᶠ w in 𝓝 z, act (τ x y z) (s x w) = s y w :=
    fun x y z hz ↦ by simp only [τ, dite_eq_left hz]; exact (hcompat x y z hz).choose_spec
  have hloc : ∀ x y z, z ∈ U x ∩ U y → ∀ᶠ w in 𝓝 z, τ x y w = τ x y z := fun x y z hz ↦ by
    filter_upwards [((hUo x).inter (hUo y)).mem_nhds hz, (hτ x y z hz).eventually_nhds] with
      w hw hev
    exact hfaith x w hw.1 _ _ ((hτ x y w hw).and hev |>.mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2.symm)
  have hcoc : ∀ x y w z, z ∈ U x → z ∈ U y → z ∈ U w → τ y w z * τ x y z = τ x w z :=
    fun x y w z hx hy hw ↦ hfaith x z hx _ _ <| by
      filter_upwards [hτ x y z ⟨hx, hy⟩, hτ y w z ⟨hy, hw⟩, hτ x w z ⟨hx, hw⟩] with v h1 h2 h3
      rw [mul_act, h1, h2, h3]
  have hopen_sh : ∀ {x h W}, IsOpen W → W ⊆ U x → IsOpen (cocSheet U τ x h '' W) :=
    fun hW hWU ↦ TopologicalSpace.GenerateOpen.basic _ ⟨_, _, _, hW, hWU, rfl⟩
  have hcov : IsCoveringMap (cocProj (U := U) (τ := τ)) := by
    have : Nonempty (S → CocycleSpace U τ) := ⟨fun z ↦ (z, 1)⟩
    let c : WithDiscreteTopology G → G := WithTopology.ofTopology
    refine IsCoveringMap.mk _ _ (fun x ↦ (hUo x).trivializationDiscrete
      (fun i ↦ cocSheet U τ x (c i) '' U x) (U x) (fun i W hWU ↦ ⟨fun hW ↦ ?_, fun hW ↦ ?_⟩)
      (fun _ ↦ InjOn.image_of_comp (injOn_id _)) (fun _ _ hy ↦ ⟨_, mem_image_of_mem _ hy, rfl⟩)
      (fun i j hij ↦ ?_) ?_) hxU
    · suffices cocProj ⁻¹' W ∩ cocSheet U τ x (c i) '' U x = cocSheet U τ x (c i) '' W by
        rw [this]; exact hopen_sh hW hWU
      ext e
      exact ⟨by rintro ⟨he, z, _, rfl⟩; exact ⟨z, he, rfl⟩,
        by rintro ⟨z, hz, rfl⟩; exact ⟨hz, z, hWU hz, rfl⟩⟩
    · have hcont : ContinuousOn (cocSheet U τ x (c i)) (U x) := fun z hz ↦
        ContinuousAt.continuousWithinAt <| TopologicalSpace.tendsto_nhds_generateFrom_iff.mpr <| by
          rintro _ ⟨y, h₂, W₂, hW₂, hW₂U, rfl⟩ ⟨z', hzW, hzeq⟩
          rcases Prod.mk.inj hzeq with ⟨hzz, hfib⟩; subst z'
          have hh₂ : h₂ = c i * (τ x y z)⁻¹ := mul_right_cancel (b := (τ y z z)⁻¹) <| by
            rw [hfib, ← hcoc x y z z hz (hW₂U hzW) (hxU z), mul_inv_rev, mul_assoc]
          filter_upwards [(hUo x).mem_nhds hz, hW₂.mem_nhds hzW, hloc x y z ⟨hz, hW₂U hzW⟩] with
            w hwU hwW hwτ
          refine ⟨w, hwW, Prod.ext rfl ?_⟩
          dsimp only [cocSheet]
          rw [hh₂, ← hcoc x y w w hwU (hW₂U hwW) (hxU w), mul_inv_rev, ← mul_assoc, hwτ]
      convert hcont.isOpen_inter_preimage (hUo x) hW using 1
      ext y; exact ⟨fun hy ↦ ⟨hWU hy, hy, mem_image_of_mem _ (hWU hy)⟩, fun h ↦ h.2.1⟩
    · refine disjoint_left.mpr fun _ ⟨y, _, h1⟩ ⟨z, _, h2⟩ ↦ ?_
      rcases Prod.mk.inj (h1.trans h2.symm) with ⟨rfl, hf⟩
      exact hij (WithTopology.ofTopology_injective _ (mul_right_cancel hf))
    · intro e he
      exact mem_iUnion.mpr ⟨WithTopology.toTopology _ (cocFiber e * τ x (cocProj e) (cocProj e)),
        cocProj e, he, Prod.ext rfl (mul_inv_cancel_right (cocFiber e) _)⟩
  obtain ⟨x₀⟩ := (inferInstance : Nonempty S)
  obtain ⟨σ, ⟨-, hσ⟩, -⟩ :=
    hcov.existsUnique_continuousMap_lifts (ContinuousMap.id S) x₀ (cocSheet U τ x₀ 1 x₀) rfl
  have hproj : ∀ z, cocProj (σ z) = z := congrFun hσ
  refine ⟨fun z ↦ act (cocFiber (σ z)) (s z z), fun x ↦ ⟨cocFiber (σ x), ?_⟩⟩
  have hmem : σ x ∈ cocSheet U τ x (cocFiber (σ x)) '' U x :=
    ⟨x, hxU x, Prod.ext (hproj x).symm (by
      have hself : τ x x x = 1 :=
        mul_left_cancel (a := τ x x x) <| by simpa using hcoc x x x x (hxU x) (hxU x) (hxU x)
      simp [cocSheet, cocFiber, hself])⟩
  filter_upwards [(σ.continuous.continuousAt (x := x)).preimage_mem_nhds
    ((hopen_sh (hUo x) Subset.rfl).mem_nhds hmem)] with z ⟨z', hzU, heq⟩
  have hzz : z' = z := (congrArg cocProj heq).trans (hproj z); subst z'
  have hfib : cocFiber (σ z) = cocFiber (σ x) * (τ x z z)⁻¹ := (congrArg cocFiber heq).symm
  rw [hfib, ← (hτ x z z ⟨hzU, hxU z⟩).self_of_nhds, ← mul_act, inv_mul_cancel_right]

private lemma eqOn_const_of_re_eq_zero {φ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hφ : DifferentiableOn ℂ φ U) (hre : ∀ z ∈ U, (φ z).re = 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) : ∀ z ∈ U, φ z = φ z₀ := fun z hz ↦ by
  refine hU.is_const_of_fderiv_eq_zero hUc hφ (fun w hw ↦ ?_) hz hz₀
  have hd := ((hφ w hw).differentiableAt (hU.mem_nhds hw)).hasDerivAt
  have h0 := (reCLM.hasFDerivAt.comp w (hd.hasFDerivAt.restrictScalars ℝ)).unique
    ((hasFDerivAt_const (0 : ℝ) w).congr_of_eventuallyEq (eventually_of_mem (hU.mem_nhds hw) hre))
  have hd0 : deriv φ w = 0 := Complex.ext
    (by simpa using congrArg (· (1 : ℂ)) h0) (by simpa using congrArg (· I) h0)
  rw [hd.hasFDerivAt.fderiv, hd0]; ext; simp

section SurfaceHelpers

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]

private lemma disc1_sub_closed2 {p : S} (d : CoordDisc S p) : d.disc 1 ⊆ d.closedDisc 2 :=
  (d.disc_subset_closedDisc 1).trans (image_mono (closedBall_subset_closedBall (by norm_num)))

private lemma symm_chart {p : S} (d : CoordDisc S p) {x : S} (hx : x ∈ d.disc 1) :
    d.chart.symm (d.chart x) = x :=
  d.chart.left_inv (d.disc_subset_source (by norm_num) hx)

private lemma chart_mem_ball1 {p : S} (d : CoordDisc S p) {x : S} (hx : x ∈ d.disc 1) :
    d.chart x ∈ ball (0 : ℂ) 1 :=
  mem_ball_zero_iff.mpr ((d.mem_disc_iff (by norm_num)).mp hx).2

private lemma chart_ne_zero {p : S} (d : CoordDisc S p) {x : S} (hx : x ∈ d.disc 1) (hxp : x ≠ p) :
    d.chart x ≠ 0 :=
  fun h ↦ hxp ((d.chart_eq_zero_iff (d.disc_subset_source (by norm_num) hx)).mp h)

private lemma symm_ne_center {p : S} (d : CoordDisc S p) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hz0 : z ≠ 0) : d.chart.symm z ≠ p := fun h ↦ hz0 <| by
  have := congrArg d.chart h
  rwa [d.chart.right_inv (d.ball_subset_target (by norm_num) hz), d.map_center] at this

private lemma mdiffAt_comp_chart {p : S} (d : CoordDisc S p) {g : ℂ → ℂ} {x : S}
    (hx : x ∈ d.disc 1) (hg : DifferentiableAt ℂ g (d.chart x)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g ∘ d.chart) x :=
  have hxs := d.disc_subset_source (by norm_num) hx
  (mdifferentiableAt_iff_differentiableAt.mpr hg).comp x
    (((contMDiffOn_of_mem_maximalAtlas d.mem_atlas x hxs).mdifferentiableWithinAt
      one_ne_zero).mdifferentiableAt (d.chart.open_source.mem_nhds hxs))

private lemma diffAt_comp_symm {p : S} (d : CoordDisc S p) {f : S → ℂ} {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (d.chart.symm z)) :
    DifferentiableAt ℂ (f ∘ d.chart.symm) z :=
  have hzt := d.ball_subset_target (by norm_num) hz
  mdifferentiableAt_iff_differentiableAt.mp <| hf.comp z <|
    ((contMDiffOn_symm_of_mem_maximalAtlas d.mem_atlas z hzt).mdifferentiableWithinAt
      one_ne_zero).mdifferentiableAt (d.chart.open_target.mem_nhds hzt)

private lemma exists_away_harm [T2Space S] {p : S} {u : S → ℝ}
    (hu : SurfaceHarmonicOn u {p}ᶜ) (x : S) (hxp : x ≠ p) :
    ∃ (dx : CoordDisc S x) (Hx : ℂ → ℂ), dx.closedDisc 2 ⊆ {p}ᶜ ∧
      AnalyticOnNhd ℂ Hx (ball (0 : ℂ) 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, (Hx z).re = u (dx.chart.symm z) := by
  obtain ⟨dx, hdx⟩ := exists_coordDisc x (isOpen_ne.mem_nhds hxp)
  obtain ⟨Hx, h1, h2⟩ := ((hu dx.chart dx.mem_atlas).mono fun z hz ↦
    ⟨hdx (disc1_sub_closed2 dx ⟨z, hz, rfl⟩), dx.ball_subset_target (by norm_num) hz⟩
    : HarmonicOnNhd (u ∘ dx.chart.symm) (ball (0 : ℂ) 1)).exists_analyticOnNhd_ball_re_eq
  exact ⟨dx, Hx, hdx, h1, h2⟩

private def pCov [DecidableEq S] {p : S} (d : CoordDisc S p)
    (dx : ∀ x, x ≠ p → CoordDisc S x) (x : S) : Set S :=
  if h : x = p then d.disc 1 else (dx x h).disc 1

private lemma mem_pCov_self [DecidableEq S] {p : S} (d : CoordDisc S p)
    (dx : ∀ x, x ≠ p → CoordDisc S x) (x : S) : x ∈ pCov d dx x := by
  dsimp only [pCov]; split_ifs with h
  · exact h ▸ d.center_mem_disc one_pos
  · exact (dx x h).center_mem_disc one_pos

private lemma exists_global_section_cover [DecidableEq S] [T2Space S] [SimplyConnectedSpace S]
    {G Y : Type*} [Group G] {p : S} (d : CoordDisc S p)
    (dx : ∀ x, x ≠ p → CoordDisc S x) (hdx : ∀ x (h : x ≠ p), (dx x h).closedDisc 2 ⊆ {p}ᶜ)
    (act : G → Y → Y) (mul_act : ∀ g₁ g₂ y, act (g₁ * g₂) y = act g₁ (act g₂ y))
    (one_act : ∀ y, act 1 y = y) (s : S → S → Y)
    (hfaith : ∀ x w, w ∈ pCov d dx x → w ≠ p → ∀ g₁ g₂, act g₁ (s x w) = act g₂ (s x w) → g₁ = g₂)
    (hcompat : ∀ x y z (dz : CoordDisc S z), dz.disc 1 ⊆ (pCov d dx x ∩ pCov d dx y) \ {p} →
      ∃ g, ∀ w ∈ dz.disc 1, act g (s x w) = s y w) :
    ∃ F : S → Y, ∀ x, ∃ g, ∀ᶠ z in 𝓝 x, F z = act g (s x z) := by
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  have hUo : ∀ x, IsOpen (pCov d dx x) := fun x ↦ by
    dsimp only [pCov]; split_ifs <;> exact CoordDisc.isOpen_disc _ (by norm_num)
  refine exists_global_section_of_local_action act mul_act (pCov d dx) hUo
    (mem_pCov_self d dx) s (fun x z hz g₁ g₂ hev ↦ ?_) (fun x y z ⟨hzx, hzy⟩ ↦ ?_)
  · obtain ⟨W, hW, hWo, hzW⟩ := mem_nhds_iff.mp (inter_mem hev ((hUo x).mem_nhds hz))
    obtain ⟨dz, hdz⟩ := exists_coordDisc z (hWo.mem_nhds hzW)
    by_cases hzp : z = p
    · subst z
      have hw := hdz (disc1_sub_closed2 dz ⟨1 / 2, by norm_num, rfl⟩)
      exact hfaith x _ (hW hw).2 (symm_ne_center dz (by norm_num) (by norm_num)) _ _ (hW hw).1
    · exact hfaith x z (hW hzW).2 hzp _ _ (hW hzW).1
  · by_cases hzp : z = p
    · subst z
      have hx : x = p := by_contra fun h ↦
        hdx x h (disc1_sub_closed2 _ (by simpa [pCov, h] using hzx)) rfl
      have hy : y = p := by_contra fun h ↦
        hdx y h (disc1_sub_closed2 _ (by simpa [pCov, h] using hzy)) rfl
      subst x y; exact ⟨1, Eventually.of_forall fun _ ↦ one_act _⟩
    · obtain ⟨dz, hdz⟩ := exists_coordDisc z
        ((((hUo x).inter (hUo y)).sdiff isClosed_singleton).mem_nhds ⟨⟨hzx, hzy⟩, hzp⟩)
      obtain ⟨g, hg⟩ := hcompat x y z dz ((disc1_sub_closed2 dz).trans hdz)
      exact ⟨g, eventually_of_mem ((dz.isOpen_disc (by norm_num)).mem_nhds
        (dz.center_mem_disc one_pos)) hg⟩

end SurfaceHelpers

theorem exists_mdifferentiable_norm_eq_exp_neg
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S] [T2Space S]
    [SimplyConnectedSpace S] {p : S} (d : CoordDisc S p) {u : S → ℝ}
    (hu : SurfaceHarmonicOn u {p}ᶜ)
    (hp_harm : ∃ h : ℂ → ℝ, HarmonicOnNhd h (ball (0 : ℂ) 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1 \ {0}, h z = u (d.chart.symm z) + Real.log ‖z‖) :
    ∃ f : S → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧ f p = 0 ∧
      ∀ x : S, x ≠ p → ‖f x‖ = Real.exp (-u x) := by
  classical
  obtain ⟨hp_fun, hph, hp_eq⟩ := hp_harm
  obtain ⟨Hp, hHp_an, hHp_re⟩ := hph.exists_analyticOnNhd_ball_re_eq
  change ∀ z ∈ ball (0 : ℂ) 1, (Hp z).re = hp_fun z at hHp_re
  choose dx Hx hdx hAn hRe using exists_away_harm hu
  let s : S → S → ℂ := fun x y ↦
    if h : x = p then d.chart y * Complex.exp (-Hp (d.chart y))
    else Complex.exp (-Hx x h ((dx x h).chart y))
  have hs_mdiff : ∀ x y, y ∈ pCov d dx x → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (s x) y := by
    intro x y hy; rcases eq_or_ne x p with rfl | h
    · simp only [pCov, ↓reduceDIte] at hy
      simpa only [s, ↓reduceDIte, comp_def] using mdiffAt_comp_chart d hy
        (g := fun z ↦ z * Complex.exp (-Hp z))
        (differentiableAt_id.mul ((hHp_an _ (chart_mem_ball1 d hy)).differentiableAt.neg.cexp))
    · simp only [pCov, dite_eq_right h] at hy
      simpa only [s, dite_eq_right h, comp_def] using mdiffAt_comp_chart (dx x h) hy
        (g := fun z ↦ Complex.exp (-Hx x h z))
        ((hAn x h _ (chart_mem_ball1 _ hy)).differentiableAt.neg.cexp)
  have hs_norm : ∀ x y, y ∈ pCov d dx x → y ≠ p → ‖s x y‖ = Real.exp (-u y) := by
    intro x y hy hyp; rcases eq_or_ne x p with rfl | h
    · simp only [pCov, ↓reduceDIte] at hy
      have hz1 := chart_mem_ball1 d hy; have hz0 := chart_ne_zero d hy hyp
      simp only [s, ↓reduceDIte, norm_mul, norm_exp, neg_re, hHp_re _ hz1,
        hp_eq _ ⟨hz1, hz0⟩, symm_chart d hy, neg_add, Real.exp_add, Real.exp_neg,
        Real.exp_log (norm_pos_iff.mpr hz0)]
      field_simp [norm_ne_zero_iff.mpr hz0]
    · simp only [pCov, dite_eq_right h] at hy
      simp only [s, dite_eq_right h, norm_exp, neg_re, hRe x h _ (chart_mem_ball1 _ hy),
        symm_chart _ hy]
  have hs_ne : ∀ x y, y ∈ pCov d dx x → y ≠ p → s x y ≠ 0 :=
    fun x y hy hyp ↦ norm_ne_zero_iff.mp (hs_norm x y hy hyp ▸ (Real.exp_pos _).ne')
  obtain ⟨f, hf_loc⟩ := exists_global_section_cover d dx hdx
    (fun (c : Circle) (z : ℂ) ↦ (c : ℂ) * z) (fun _ _ _ ↦ by simp [mul_assoc]) (fun _ ↦ by simp) s
    (fun x w hw hwp _ _ h ↦ Subtype.ext (mul_right_cancel₀ (hs_ne x w hw hwp) h))
    (fun x y z dz hD ↦ by
      let φ : ℂ → ℂ := fun ζ ↦ s y (dz.chart.symm ζ) / s x (dz.chart.symm ζ)
      have hφ_d : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) := fun ζ hζ ↦
        have hm := hD ⟨ζ, hζ, rfl⟩
        ((diffAt_comp_symm dz hζ (hs_mdiff y _ hm.1.2)).div
          (diffAt_comp_symm dz hζ (hs_mdiff x _ hm.1.1))
          (hs_ne x _ hm.1.1 hm.2)).differentiableWithinAt
      have hφ_n : ∀ ζ ∈ ball (0 : ℂ) 1, ‖φ ζ‖ = 1 := fun ζ hζ ↦ by
        have hm := hD ⟨ζ, hζ, rfl⟩
        simp [φ, hs_norm y _ hm.1.2 hm.2, hs_norm x _ hm.1.1 hm.2]
      have hφ0 := hφ_n 0 (mem_ball_self one_pos)
      refine ⟨⟨φ 0, mem_sphere_zero_iff_norm.mpr hφ0⟩, fun w hw ↦ ?_⟩
      have hconst := eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
        isOpen_ball hφ_d (mem_ball_self one_pos) (fun ζ hζ ↦ by simp [hφ_n ζ hζ, hφ0])
        (chart_mem_ball1 dz hw)
      change φ 0 * s x w = s y w
      rw [show φ 0 = φ (dz.chart w) from hconst.symm]
      simp [φ, symm_chart dz hw, div_mul_cancel₀ _ (hs_ne x w (hD hw).1.1 (hD hw).2)])
  refine ⟨f, fun x ↦ ?_, ?_, fun x hxp ↦ ?_⟩
  · obtain ⟨g, hg⟩ := hf_loc x
    exact ((mdifferentiableAt_iff_differentiableAt.mpr
      ((differentiableAt_const (g : ℂ)).mul differentiableAt_id)).comp x
        (hs_mdiff x x (mem_pCov_self d dx x))).congr_of_eventuallyEq hg
  · obtain ⟨g, hg⟩ := hf_loc p; simpa [s, d.map_center] using hg.self_of_nhds
  · obtain ⟨g, hg⟩ := hf_loc x
    rw [hg.self_of_nhds, norm_mul, Circle.norm_coe, one_mul]
    exact hs_norm x x (mem_pCov_self d dx x) hxp

theorem exists_mdifferentiable_onePoint_re_eq
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S] [T2Space S]
    [SimplyConnectedSpace S] {p : S} (d : CoordDisc S p) {U : S → ℝ} {lam : ℂ} (hlam : lam ≠ 0)
    (hU : SurfaceHarmonicOn U {p}ᶜ)
    (hp_harm : ∃ h : ℂ → ℝ, HarmonicOnNhd h (ball (0 : ℂ) 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1 \ {0}, h z = U (d.chart.symm z) - (lam / z).re) :
    ∃ F : S → OnePoint ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧ F p = OnePoint.infty ∧
      (∀ x : S, x ≠ p → F x ≠ OnePoint.infty) ∧
      (∀ x : S, x ≠ p → (OnePoint.affineChart (F x)).re = U x) ∧
      ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
        ∀ z ∈ ball (0 : ℂ) 1 \ {0},
          OnePoint.affineChart (F (d.chart.symm z)) = lam / z + g z := by
  classical
  obtain ⟨hp_fun, hph, hp_eq⟩ := hp_harm
  obtain ⟨Hp, hHp_an, hHp_re⟩ := hph.exists_analyticOnNhd_ball_re_eq
  change ∀ z ∈ ball (0 : ℂ) 1, (Hp z).re = hp_fun z at hHp_re
  choose dx Hx hdx hAn hRe using exists_away_harm hU
  let s : S → S → ℂ := fun x y ↦
    if h : x = p then if y = p then 0 else lam / d.chart y + Hp (d.chart y)
    else Hx x h ((dx x h).chart y)
  have hs_re : ∀ x y, y ∈ pCov d dx x → y ≠ p → (s x y).re = U y := by
    intro x y hy hyp; rcases eq_or_ne x p with rfl | h
    · simp only [pCov, ↓reduceDIte] at hy
      have hz1 := chart_mem_ball1 d hy; have hz0 := chart_ne_zero d hy hyp
      simp only [s, ↓reduceDIte, ite_eq_right hyp, add_re, hHp_re _ hz1,
        hp_eq _ ⟨hz1, hz0⟩, symm_chart d hy]; ring
    · simp only [pCov, dite_eq_right h] at hy
      simp only [s, dite_eq_right h, hRe x h _ (chart_mem_ball1 _ hy), symm_chart _ hy]
  have hs_mdiff : ∀ x y, y ∈ pCov d dx x → y ≠ p → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (s x) y := by
    intro x y hy hyp; rcases eq_or_ne x p with rfl | h
    · simp only [pCov, ↓reduceDIte] at hy
      refine (mdiffAt_comp_chart d hy
        (((differentiableAt_const lam).div differentiableAt_id (chart_ne_zero d hy hyp)).add
          (hHp_an _ (chart_mem_ball1 d hy)).differentiableAt)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hyp] with w hwp; simp [s, hwp]
    · simp only [pCov, dite_eq_right h] at hy
      simpa only [s, dite_eq_right h, comp_def] using mdiffAt_comp_chart (dx x h) hy
        (hAn x h _ (chart_mem_ball1 _ hy)).differentiableAt
  obtain ⟨f, hf_loc⟩ := exists_global_section_cover d dx hdx
    (fun (t : Multiplicative ℝ) (z : ℂ) ↦ z + ((Multiplicative.toAdd t : ℝ) : ℂ) * I)
    (fun _ _ _ ↦ by simp only [toAdd_mul, ofReal_add]; ring) (fun _ ↦ by simp) s
    (fun _ _ _ _ _ _ h ↦ Multiplicative.toAdd.injective (ofReal_injective
      (mul_right_cancel₀ I_ne_zero (add_left_cancel h))))
    (fun x y z dz hD ↦ by
      let φ : ℂ → ℂ := fun ζ ↦ s y (dz.chart.symm ζ) - s x (dz.chart.symm ζ)
      have hφ_d : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) := fun ζ hζ ↦
        have hm := hD ⟨ζ, hζ, rfl⟩
        ((diffAt_comp_symm dz hζ (hs_mdiff y _ hm.1.2 hm.2)).sub
          (diffAt_comp_symm dz hζ (hs_mdiff x _ hm.1.1 hm.2))).differentiableWithinAt
      have hφ_re : ∀ ζ ∈ ball (0 : ℂ) 1, (φ ζ).re = 0 := fun ζ hζ ↦ by
        have hm := hD ⟨ζ, hζ, rfl⟩
        simp [φ, hs_re y _ hm.1.2 hm.2, hs_re x _ hm.1.1 hm.2]
      refine ⟨Multiplicative.ofAdd (φ 0).im, fun w hw ↦ ?_⟩
      have hconst := eqOn_const_of_re_eq_zero isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
        hφ_d hφ_re (mem_ball_self one_pos) (dz.chart w) (chart_mem_ball1 dz hw)
      have h0 : φ 0 = ((φ 0).im : ℂ) * I :=
        Complex.ext (by simp [hφ_re 0 (mem_ball_self one_pos)]) (by simp)
      rw [h0] at hconst; simp only [φ, symm_chart dz hw] at hconst
      simp only [toAdd_ofAdd]; linear_combination -hconst)
  have hf_re : ∀ x, x ≠ p → (f x).re = U x := fun x hxp ↦ by
    obtain ⟨g, hg⟩ := hf_loc x; simp [hg.self_of_nhds, hs_re x x (mem_pCov_self d dx x) hxp]
  have hf_mdiff : ∀ x, x ≠ p → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x := fun x hxp ↦ by
    obtain ⟨g, hg⟩ := hf_loc x
    exact ((mdifferentiableAt_iff_differentiableAt.mpr
      (differentiableAt_id.add (differentiableAt_const _))).comp x
        (hs_mdiff x x (mem_pCov_self d dx x) hxp)).congr_of_eventuallyEq hg
  let φ : ℂ → ℂ := fun z ↦ f (d.chart.symm z) - (lam / z + Hp z)
  have hmem : ∀ {w : ℂ}, reCLM w < 0 → Complex.exp w ∈ ball (0 : ℂ) 1 ∧ Complex.exp w ≠ 0 :=
    fun hw ↦ ⟨by simpa [norm_exp] using hw, Complex.exp_ne_zero _⟩
  have hψ_c := eqOn_const_of_re_eq_zero (φ := fun w ↦ φ (Complex.exp w))
    (isOpen_lt reCLM.continuous continuous_const)
    (convex_halfSpace_lt reCLM.isLinear 0).isPreconnected
    (fun w hw ↦ have ⟨h1, h0⟩ := hmem hw
      (((diffAt_comp_symm d h1 (hf_mdiff _ (symm_ne_center d h1 h0))).sub
        (((differentiableAt_const lam).div differentiableAt_id h0).add
          (hHp_an _ h1).differentiableAt)).comp w
        Complex.differentiableAt_exp).differentiableWithinAt)
    (fun w hw ↦ by
      have ⟨h1, h0⟩ := hmem hw
      simp only [φ, sub_re, add_re, hf_re _ (symm_ne_center d h1 h0),
        hHp_re _ h1, hp_eq _ ⟨h1, h0⟩]; ring)
    (z₀ := -1) (by simp)
  let g : ℂ → ℂ := fun z ↦ Hp z + φ (Complex.exp (-1))
  have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) := fun z hz ↦ (hHp_an z hz).add analyticAt_const
  have hfl : ∀ z ∈ ball (0 : ℂ) 1 \ {(0 : ℂ)}, f (d.chart.symm z) = lam / z + g z :=
    fun z ⟨h1, h0⟩ ↦ by
      have hc := hψ_c (Complex.log z) (by
        simpa [log_re] using Real.log_neg (norm_pos_iff.mpr h0) (mem_ball_zero_iff.mp h1))
      rw [Complex.exp_log h0] at hc; linear_combination hc
  let F : S → OnePoint ℂ := fun x ↦ if x = p then OnePoint.infty else (f x : OnePoint ℂ)
  refine ⟨F, fun x ↦ ?_, by simp [F], fun x h ↦ by simp [F, h],
    fun x h ↦ by simp [F, h, hf_re x h], g, hg_an, fun z ⟨h1, h0⟩ ↦ by
      simp [F, ite_eq_right (symm_ne_center d h1 h0), hfl z ⟨h1, h0⟩]⟩
  by_cases hxp : x = p
  · subst x
    have hd0 : DifferentiableAt ℂ (fun z ↦ lam + z * g z) 0 := (differentiableAt_const lam).add
      (differentiableAt_id.mul (hg_an 0 (mem_ball_self one_pos)).differentiableAt)
    refine MDifferentiableAt.congr_of_eventuallyEq
      (((OnePoint.contMDiff_invChart_symm _).mdifferentiableAt (by simp)).comp p
        (mdiffAt_comp_chart d (g := fun z ↦ z / (lam + z * g z)) (d.center_mem_disc one_pos) <| by
          rw [d.map_center]; exact differentiableAt_id.div hd0 (by simpa using hlam))) ?_
    filter_upwards [(d.isOpen_disc (by norm_num)).mem_nhds (d.center_mem_disc one_pos),
      (d.chart.continuousAt d.mem_source).eventually
        (by rw [d.map_center]; exact hd0.continuousAt.eventually_ne (by simpa using hlam))]
      with w hwD hwden
    by_cases hwp : w = p
    · subst w; simp [F, d.map_center]
    · have hzw := chart_ne_zero d hwD hwp
      rw [comp_apply, comp_apply, OnePoint.invChart_symm_of_ne_zero (div_ne_zero hzw hwden)]
      simp only [F, ite_eq_right hwp, show f w = lam / d.chart w + g (d.chart w) by
        simpa [symm_chart d hwD] using hfl _ ⟨chart_mem_ball1 d hwD, hzw⟩, inv_div]
      congr 1; field_simp [hzw]
  · refine (OnePoint.mdifferentiableAt_coe_comp_iff.mpr
      (hf_mdiff x hxp)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hxp] with w hwp; simp [F, hwp]

end Complex.Uniformization

end
