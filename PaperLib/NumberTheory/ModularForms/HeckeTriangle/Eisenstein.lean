/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.HeckeTriangle.Uniformization
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Manifold
import TauCeti.Analysis.Complex.Fuchsian.Cusp.Growth

/-!
# Weight-Zero Constancy, Weight-Two Vanishing, and Weight-Two Eisenstein Series on Hecke Groups

This module develops weight-$0$ constancy, weight-$2$ vanishing, and the canonical normalized
weight-$2$ quasi-automorphic Eisenstein series $E_{2,\mu}$ on the Hecke triangle groups
$G_\mu \le \mathrm{SL}_2(\mathbb{R})$ ($\mu \ge 3$), following.

Specifically, we prove:
1. **Weight-$0$ constancy**: every $G_\mu$-invariant holomorphic function on $\mathbb{H}$ bounded
   at $i\infty$ descends to a global holomorphic function on the compact connected Riemann surface
   $X_\mu = (\overline{G}_\mu \backslash \mathbb{H}) \cup \{[\infty]\}$, hence is constant.
2. **Weight-$2$ vanishing**: $\mathcal{M}_2(\mathcal{G}_\mu) = \{0\}$ for every $\mu \ge 3$, proved
   by showing that $(J_\mu / D J_\mu) f$ has removable singularities at $[i]$ and $[\rho_\mu]$,
   vanishes at $[\rho_\mu]$, and is bounded at $i\infty$.
3. **Normalized weight-$2$ quasi-automorphic Eisenstein series**: using the logarithmic derivative
   combination
   $$F_\mu = 2\mu \frac{D^2 J_\mu}{D J_\mu} - (2\mu - 2)\frac{D J_\mu}{J_\mu}
     - \mu \frac{D J_\mu}{J_\mu - 1},$$
   the poles at $[\rho_\mu]$ and $[i]$ cancel identically, yielding after scaling by
   $\lambda_\mu / (\mu - 2)$ the unique holomorphic $T_\mu$-periodic weight-$2$ function
   `PaperLib.ModularForm.heckeEisenstein2 μ hμ` with
   $\lim_{\mathrm{Im}\, z \to \infty} E_{2,\mu}(z) = 1$, satisfying
   $(E_{2,\mu} \mid_2 \gamma)(z) = E_{2,\mu}(z) + C_{2,\mu}
   \frac{\gamma_{1,0}}{\gamma_{1,0} z + \gamma_{1,1}}$ with
   $C_{2,\mu} = \frac{-2 i \mu \lambda_\mu}{\pi (\mu - 2)}$ and $E_{2,3} = E_2$.

## Main declarations

* `PaperLib.ModularForm.modularForm_heckeGLGroup_zero_const`,
  `PaperLib.ModularForm.modularForm_heckeGLGroup_zero_eq_const`: weight-$0$ constancy on
  `heckeGLGroup μ`.
* `PaperLib.ModularForm.modularForm_heckeGLGroup_two_eq_zero`,
  `PaperLib.ModularForm.subsingleton_modularForm_heckeGLGroup_two`,
  `PaperLib.ModularForm.cuspForm_heckeGLGroup_two_eq_zero`,
  `PaperLib.ModularForm.subsingleton_cuspForm_heckeGLGroup_two`: vanishing of weight-$2$ modular
  and cusp forms on `heckeGLGroup μ`.
* `PaperLib.ModularForm.heckeEisenstein2Anomaly`, `PaperLib.ModularForm.heckeEisenstein2`: the
  canonical weight-$2$ anomaly $C_{2,\mu}$ and normalized quasi-automorphic Eisenstein series
  $E_{2,\mu}$.
* `PaperLib.ModularForm.heckeEisenstein2_mdifferentiable`,
  `PaperLib.ModularForm.heckeEisenstein2_heckeTMatrix`,
  `PaperLib.ModularForm.heckeEisenstein2_slash_heckeSLGroup`,
  `PaperLib.ModularForm.slash_mapGL_heckeSMatrix_heckeEisenstein2`,
  `PaperLib.ModularForm.tendsto_heckeEisenstein2_atImInfty`,
  `PaperLib.ModularForm.isBoundedAtImInfty_heckeEisenstein2`,
  `PaperLib.ModularForm.heckeEisenstein2_unique`, `PaperLib.ModularForm.heckeEisenstein2_three`,
  `PaperLib.ModularForm.heckeEisenstein2_not_modularForm`: analytic, transformation, uniqueness,
  level-one $E_2$ identification, and non-modularity.
-/

public section

noncomputable section

open Complex Filter Function MulAction OnePoint Set Subgroup.CompactifiedQuotient
open TauCeti TauCeti.Subgroup.CuspDatum Topology UpperHalfPlane Derivative
open scoped Manifold MatrixGroups ModularForm Topology

namespace PaperLib.ModularForm

/-! ### 1. Weight-zero constancy on `heckeGLGroup μ` -/

private theorem slash_zero_mapGL_sl_apply (f : ℍ → ℂ) (γ : SL(2, ℝ)) (z : ℍ) :
    (f ∣[(0 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ) z = f (γ • z) := by
  have hdet : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ γ).det.val := by simp
  have hsmul : Matrix.SpecialLinearGroup.mapGL ℝ γ • z = γ • z := rfl
  rw [ModularForm.slash_apply, hsmul, UpperHalfPlane.σ, ite_eq_left hdet]
  simp

private theorem smul_eq_of_heckeT_S_zero {μ : ℕ} {f : ℍ → ℂ}
    (hT : f ∣[(0 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ (heckeTMatrix μ) = f)
    (hS : f ∣[(0 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ heckeSMatrix = f)
    {g : PSL(2, ℝ)} (hg : g ∈ heckePSLGroup μ) (z : ℍ) :
    f (g • z) = f z := by
  rw [heckePSLGroup_def] at hg
  obtain ⟨γ, hγ, rfl⟩ := hg
  have hinv := heckeGLGroup_slash_eq_of_generators hT hS
    (heckeGLGroup_def μ ▸ Subgroup.mem_map_of_mem _ hγ)
  have hz := congrFun hinv z
  rw [slash_zero_mapGL_sl_apply] at hz
  change f ((γ : PSL(2, ℝ)) • z) = f z
  rwa [UpperHalfPlane.pslMk_smul]

private theorem isBigO_one_of_isBoundedAtImInfty {f : ℍ → ℂ} (hbdd : IsBoundedAtImInfty f) :
    f =O[atImInfty] (fun _ : ℍ ↦ (1 : ℝ)) := by
  obtain ⟨M, A, hM⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp hbdd
  refine Asymptotics.isBigO_iff.mpr
    ⟨max M 0, (UpperHalfPlane.atImInfty_mem _).mpr ⟨A, fun z hz ↦ ?_⟩⟩
  simpa using (hM z hz).trans (le_max_left M 0)

private theorem mdifferentiableAt_of_continuousAt_of_meromorphicAt {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {f : X → ℂ} {x : X} (hc : ContinuousAt f x)
    (hm : TauCeti.RiemannSurface.MeromorphicAt f x) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x := by
  have hord : 0 ≤ TauCeti.RiemannSurface.meromorphicOrderAt f x :=
    TauCeti.RiemannSurface.meromorphicOrderAt_nonneg_of_continuousAt hc
  rw [TauCeti.RiemannSurface.meromorphicAt_def] at hm
  rw [TauCeti.RiemannSurface.meromorphicOrderAt_def] at hord
  obtain ⟨g, hg_an, hfg⟩ := hm.meromorphicOrderAt_nonneg_iff.mp hord
  have hchart_cont : ContinuousAt (chartAt ℂ x).symm (chartAt ℂ x x) :=
    (chartAt ℂ x).continuousOn_symm.continuousAt
      ((chartAt ℂ x).open_target.mem_nhds ((chartAt ℂ x).map_source (mem_chart_source ℂ x)))
  have hcomp_cont : ContinuousAt (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
    have hcx : (chartAt ℂ x).symm (chartAt ℂ x x) = x :=
      (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
    exact hc.comp_of_eq hchart_cont hcx
  have heq_at : (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = g (chartAt ℂ x x) := by
    have ht1 : Tendsto (f ∘ (chartAt ℂ x).symm) (𝓝[≠] (chartAt ℂ x x))
        (𝓝 ((f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x))) :=
      hcomp_cont.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto g (𝓝[≠] (chartAt ℂ x x)) (𝓝 (g (chartAt ℂ x x))) :=
      hg_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique ht1 (ht2.congr' hfg.symm)
  have heq_nhd : (f ∘ (chartAt ℂ x).symm) =ᶠ[𝓝 (chartAt ℂ x x)] g := by
    rw [eventuallyEq_nhdsWithin_iff] at hfg
    filter_upwards [hfg] with w hw
    by_cases hwx : w = chartAt ℂ x x
    · subst hwx
      exact heq_at
    · exact hw hwx
  have han_comp : AnalyticAt ℂ (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
    hg_an.congr heq_nhd.symm
  rw [_root_.mdifferentiableAt_iff]
  refine ⟨hc, ?_⟩
  simpa [writtenInExtChartAt] using han_comp.differentiableAt.differentiableWithinAt

/-- Every holomorphic `G_μ`-invariant function on `ℍ` (`3 ≤ μ`) that is bounded at `i∞` is
constant. -/
theorem modularForm_heckeGLGroup_zero_const {μ : ℕ} (hμ : 3 ≤ μ) {f : ℍ → ℂ} (hf : MDiff f)
    (hT : f ∣[(0 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ (heckeTMatrix μ) = f)
    (hS : f ∣[(0 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ heckeSMatrix = f)
    (hbdd : IsBoundedAtImInfty f) (z w : ℍ) :
    f z = f w := by
  have := discreteTopology_heckePSLGroup hμ
  have hinv : ∀ g : heckePSLGroup μ, ∀ τ : ℍ, f (g • τ) = f τ :=
    fun g τ ↦ smul_eq_of_heckeT_S_zero hT hS g.2 τ
  let fbar : orbitRel.Quotient (heckePSLGroup μ) ℍ → ℂ :=
    Quotient.lift f fun a b h ↦ by
      obtain ⟨g, rfl⟩ := mem_orbit_iff.mp (orbitRel_apply.mp h)
      exact hinv g b
  have hfbar_cont : Continuous fbar := hf.continuous.quotient_lift _
  have hfbar_mero : ∀ q, TauCeti.RiemannSurface.MeromorphicAt fbar q := fun q ↦ by
    induction q using Quotient.inductionOn with
    | h τ =>
      rw [← Subgroup.meromorphicAt_comp_quotientMk_iff]
      exact TauCeti.RiemannSurface.meromorphicAt_of_eventually_mdifferentiableAt
        (Filter.Eventually.of_forall fun u ↦ hf u)
  have hfbar : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fbar := fun q ↦
    mdifferentiableAt_of_continuousAt_of_meromorphicAt hfbar_cont.continuousAt (hfbar_mero q)
  let cdat := heckeCuspDatumInfty μ hμ
  have hstab : ∀ (g : stabilizer (heckePSLGroup μ) cdat.cusp) (τ : ℍ), f (g • τ) = f τ :=
    fun g τ ↦ hinv ⟨g.1.1, g.1.2⟩ τ
  have hhol_cusp : ∀ᶠ τ in atImInfty, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (cdat.scaling⁻¹ • τ) :=
    Filter.Eventually.of_forall fun τ ↦ hf (cdat.scaling⁻¹ • τ)
  have hbound : (fun τ : ℍ ↦ f (cdat.scaling⁻¹ • τ)) =O[atImInfty]
      fun τ ↦ Real.exp (2 * Real.pi * ((0 : ℤ) : ℝ) * τ.im / cdat.width) := by
    have hsc : cdat.scaling = 1 := heckeCuspDatumInfty_scaling μ hμ
    simp only [hsc, inv_one, one_smul, Int.cast_zero, mul_zero, zero_mul, zero_div, Real.exp_zero]
    exact isBigO_one_of_isBoundedAtImInfty hbdd
  have han : AnalyticAt ℂ (cuspExtension cdat f) 0 := by
    have htw := analyticAt_twistedExtension_zero cdat 0 f hstab hhol_cusp hbound
    have hfeq : cdat.twistedExtension 0 f = cuspExtension cdat f := by
      rw [twistedExtension_def]
      congr 1
      ext τ
      simp [cuspTwist_apply]
    rwa [hfeq] at htw
  let F : (heckePSLGroup μ).CompactifiedQuotient → ℂ
    | .ofQuotient q => fbar q
    | .ofCusp _ => cuspExtension cdat f 0
  have hF_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F := by
    intro x
    cases x with
    | ofQuotient q =>
      rw [← Subgroup.CompactifiedQuotient.mdifferentiableAt_comp_ofQuotient_iff]
      exact hfbar q
    | ofCusp C =>
      have := uniqueCuspOrbitHeckePSLGroup μ hμ
      have hC : C = cdat.cuspOrbit := Subsingleton.elim C cdat.cuspOrbit
      subst hC
      let e := cuspChart cdat (le_refl cdat.width)
      have hchart_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e (ofCusp cdat.cuspOrbit) := by
        have hmem := (cuspChart_mem_atlas cdat (le_refl cdat.width))
        exact mdifferentiableAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hmem)
          (by rw [cuspChart_source]; exact ofCusp_mem_cuspNhd cdat cdat.width)
      have han_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (cuspExtension cdat f)
          (e (ofCusp cdat.cuspOrbit)) := by
        change MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (cuspExtension cdat f)
          (cuspChart cdat le_rfl (ofCusp _))
        rw [cuspChart_ofCusp]
        exact mdifferentiableAt_iff_differentiableAt.mpr han.differentiableAt
      have heq_nhd : ((cuspExtension cdat f) ∘ e) =ᶠ[𝓝 (ofCusp cdat.cuspOrbit)] F := by
        refine Filter.eventuallyEq_of_mem (cuspNhd_mem_nhds cdat cdat.width) fun y hy ↦ ?_
        cases y with
        | ofCusp C' =>
          have hC' : C' = cdat.cuspOrbit := Subsingleton.elim C' cdat.cuspOrbit
          subst hC'
          simp [e, F]
        | ofQuotient q' =>
          obtain ⟨τ, hτ, rfl⟩ := (ofQuotient_mem_cuspNhd_iff cdat cdat.width).mp hy
          simp only [Function.comp_apply, e, cuspChart_ofQuotient_mk cdat le_rfl hτ]
          exact cuspExtension_coordinate cdat f (fun g u ↦ hinv g.1 u) τ
      exact (han_md.comp _ hchart_md).congr_of_eventuallyEq heq_nhd.symm
  have hcpt : CompactSpace (heckePSLGroup μ).CompactifiedQuotient :=
    compactSpace_compactifiedQuotient_heckePSLGroup hμ
  have hsc : TopologicalSpace.IsSimplyConnectedSpace (heckePSLGroup μ).CompactifiedQuotient :=
    isSimplyConnectedSpace_compactifiedQuotient_heckePSLGroup hμ
  have : PathConnectedSpace (heckePSLGroup μ).CompactifiedQuotient :=
    pathConnectedSpace_iff_univ.mpr hsc.2.1
  have hconn : ConnectedSpace (heckePSLGroup μ).CompactifiedQuotient :=
    ⟨⟨ofQuotient (Quotient.mk _ UpperHalfPlane.I)⟩⟩
  have hman : IsManifold 𝓘(ℂ) 1 (heckePSLGroup μ).CompactifiedQuotient :=
    IsManifold.of_le (n := ⊤) le_top
  exact PaperLib.Complex.const_of_mdifferentiable_compact_connected hF_md
    (ofQuotient (Quotient.mk _ z)) (ofQuotient (Quotient.mk _ w))

/-- Every weight-`0` modular form on `heckeGLGroup μ` (`3 ≤ μ`) is constant. -/
theorem modularForm_heckeGLGroup_zero_eq_const {μ : ℕ} (hμ : 3 ≤ μ)
    (f : ModularForm (heckeGLGroup μ) 0) (z w : ℍ) :
    f z = f w :=
  modularForm_heckeGLGroup_zero_const hμ f.holo'
    (f.slash_action_eq' _ (mapGL_heckeTMatrix_mem_heckeGLGroup μ))
    (f.slash_action_eq' _ (mapGL_heckeSMatrix_mem_heckeGLGroup μ))
    (OnePoint.isBoundedAt_infty_iff.mp (f.bdd_at_cusps' (isCusp_infty_heckeGLGroup hμ))) z w

/-! ### 2. Weight-two vanishing on `heckeGLGroup μ` -/

private theorem mdifferentiable_iff_analyticOnNhd {f : ℍ → ℂ} :
    MDiff f ↔ AnalyticOnNhd ℂ (f ∘ UpperHalfPlane.ofComplex) upperHalfPlaneSet := by
  constructor
  · intro hf w hw
    exact TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hf hw.out
  · intro hf z
    have hdiff : DifferentiableAt ℂ (f ∘ UpperHalfPlane.ofComplex) (z : ℂ) :=
      (hf (z : ℂ) z.im_pos).differentiableAt
    exact UpperHalfPlane.mdifferentiableAt_iff.mpr hdiff

private theorem eqOn_upperHalfPlane_of_eventuallyEq {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g)
    {z₀ : ℍ}
    (heq : (f ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (z₀ : ℂ)] (g ∘ UpperHalfPlane.ofComplex)) :
    f = g := by
  have hanf : AnalyticOnNhd ℂ (f ∘ UpperHalfPlane.ofComplex) upperHalfPlaneSet :=
    mdifferentiable_iff_analyticOnNhd.mp hf
  have hang : AnalyticOnNhd ℂ (g ∘ UpperHalfPlane.ofComplex) upperHalfPlaneSet :=
    mdifferentiable_iff_analyticOnNhd.mp hg
  have hpre : IsPreconnected upperHalfPlaneSet := (convex_halfSpace_im_gt 0).isPreconnected
  have heqOn := hanf.eqOn_of_preconnected_of_eventuallyEq hang hpre z₀.im_pos heq
  ext z
  have hz := heqOn z.im_pos
  simpa [Function.comp_apply, UpperHalfPlane.ofComplex_apply] using hz

private theorem eq_of_frequently_atImInfty {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g)
    (hopen : ∀ᶠ z : ℍ in atImInfty, f z = g z) :
    f = g := by
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp hopen
  let Y : ℝ := max A 0 + 1
  have hY : 0 < Y := by positivity
  let z₀ : ℍ := ⟨(Y : ℂ) * Complex.I, by simpa using hY⟩
  have hnhd : {w : ℂ | A < w.im} ∈ 𝓝 (z₀ : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds
      (by simpa [z₀, Y] using lt_of_le_of_lt (le_max_left A 0) (lt_add_one (max A 0)))
  refine eqOn_upperHalfPlane_of_eventuallyEq (z₀ := z₀) hf hg ?_
  filter_upwards [hnhd, isOpen_upperHalfPlaneSet.mem_nhds z₀.im_pos] with w hwA hwpos
  have him : A ≤ (UpperHalfPlane.ofComplex w).im := by
    rw [← UpperHalfPlane.coe_im,
      congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hwpos)]
    exact (show A < w.im from hwA).le
  exact hA _ him

private theorem mdifferentiable_limUnder_of_local_analytic {h : ℍ → ℂ}
    (hloc : ∀ z₀ : ℍ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g (z₀ : ℂ) ∧
      (h ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝[≠] (z₀ : ℂ)] g) :
    MDiff (fun z : ℍ ↦ limUnder (𝓝[≠] (z : ℂ)) (h ∘ UpperHalfPlane.ofComplex)) := by
  let H : ℍ → ℂ := fun z ↦ limUnder (𝓝[≠] (z : ℂ)) (h ∘ UpperHalfPlane.ofComplex)
  refine mdifferentiable_iff_analyticOnNhd.mpr fun z_c hz_c ↦ ?_
  let z₀ : ℍ := ⟨z_c, hz_c.out⟩
  obtain ⟨g, hg_an, hfg⟩ := hloc z₀
  obtain ⟨U, hU_sub, hUo, hz₀U⟩ := eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hfg)
  obtain ⟨V, hV_sub, hVo, hz₀V⟩ := eventually_nhds_iff.mp hg_an.eventually_analyticAt
  have hH_eq : (H ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 z_c] g := by
    have hmem : U ∩ V ∩ upperHalfPlaneSet ∈ 𝓝 z_c :=
      ((hUo.inter hVo).inter isOpen_upperHalfPlaneSet).mem_nhds ⟨⟨hz₀U, hz₀V⟩, hz_c⟩
    refine Filter.eventuallyEq_of_mem hmem fun w ⟨⟨hwU, hwV⟩, hwpos⟩ ↦ ?_
    have hw_coe : ((UpperHalfPlane.ofComplex w : ℍ) : ℂ) = w :=
      congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hwpos)
    have heq_w : (h ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝[≠] w] g := by
      by_cases hwz : w = z_c
      · subst hwz
        exact hfg
      · have hnhd : U \ {z_c} ∈ 𝓝 w := (hUo.sdiff isClosed_singleton).mem_nhds ⟨hwU, hwz⟩
        exact (Filter.eventuallyEq_of_mem hnhd fun x ⟨hxU, hx0⟩ ↦
          hU_sub x hxU hx0).filter_mono nhdsWithin_le_nhds
    have hcont_w : ContinuousAt g w := (hV_sub w hwV).continuousAt
    have hlim : Tendsto (h ∘ UpperHalfPlane.ofComplex) (𝓝[≠] w) (𝓝 (g w)) :=
      (hcont_w.tendsto.mono_left nhdsWithin_le_nhds).congr' heq_w.symm
    change limUnder (𝓝[≠] ((UpperHalfPlane.ofComplex w : ℍ) : ℂ))
      (h ∘ UpperHalfPlane.ofComplex) = g w
    rw [hw_coe]
    exact hlim.limUnder_eq
  exact hg_an.congr hH_eq.symm

private theorem limUnder_eq_self_of_analytic {h : ℍ → ℂ} {z₀ : ℍ}
    (han : AnalyticAt ℂ (h ∘ UpperHalfPlane.ofComplex) (z₀ : ℂ)) :
    limUnder (𝓝[≠] (z₀ : ℂ)) (h ∘ UpperHalfPlane.ofComplex) = h z₀ := by
  have hlim : Tendsto (h ∘ UpperHalfPlane.ofComplex) (𝓝[≠] (z₀ : ℂ))
      (𝓝 ((h ∘ UpperHalfPlane.ofComplex) (z₀ : ℂ))) :=
    han.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa [Function.comp_apply, UpperHalfPlane.ofComplex_apply] using hlim.limUnder_eq

private theorem stabilizer_card_eq_of_quotientMk_eq {μ : ℕ} {z w : ℍ}
    (h : Quotient.mk (orbitRel (heckePSLGroup μ) ℍ) z = Quotient.mk _ w) :
    Nat.card (MulAction.stabilizer (heckePSLGroup μ) z) =
      Nat.card (MulAction.stabilizer (heckePSLGroup μ) w) := by
  obtain ⟨g, rfl⟩ := mem_orbit_iff.mp (Quotient.exact h)
  exact TauCeti.card_stabilizer_smul g w

private theorem heckeSMatrix_smul_I :
    Matrix.SpecialLinearGroup.mapGL ℝ heckeSMatrix • UpperHalfPlane.I = UpperHalfPlane.I := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul]
  simp [UpperHalfPlane.σ, UpperHalfPlane.num, UpperHalfPlane.denom]

private theorem modularForm_two_I_eq_zero {μ : ℕ} (f : ModularForm (heckeGLGroup μ) 2) :
    f UpperHalfPlane.I = 0 := by
  have hS := congrFun (f.slash_action_eq' _ (mapGL_heckeSMatrix_mem_heckeGLGroup μ))
    UpperHalfPlane.I
  have hdet : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ heckeSMatrix).det.val := by simp
  have hdet1 : (Matrix.SpecialLinearGroup.mapGL ℝ heckeSMatrix).det.val = 1 := by simp
  rw [ModularForm.slash_apply, UpperHalfPlane.σ, ite_eq_left hdet, heckeSMatrix_smul_I] at hS
  have hden : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ heckeSMatrix)
      UpperHalfPlane.I = Complex.I := by
    simp [UpperHalfPlane.denom]
  rw [hden] at hS
  have hI2 : (Complex.I : ℂ) ^ (-2 : ℤ) = -1 := by
    rw [zpow_neg, zpow_two, Complex.I_mul_I, inv_neg, inv_one]
  simp only [ContinuousAlgEquiv.refl_apply, hdet1, abs_one, Complex.ofReal_one,
    Int.reduceSub, zpow_one, mul_one, hI2] at hS
  change f UpperHalfPlane.I * -1 = f UpperHalfPlane.I at hS
  have h2 : (2 : ℂ) * f UpperHalfPlane.I = 0 := by linear_combination -hS
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private theorem modularForm_two_eq_zero_of_orbit_I {μ : ℕ} (f : ModularForm (heckeGLGroup μ) 2)
    {z : ℍ} (hz : Quotient.mk (orbitRel (heckePSLGroup μ) ℍ) z = Quotient.mk _ UpperHalfPlane.I) :
    f z = 0 := by
  obtain ⟨⟨g, hg⟩, rfl⟩ := mem_orbit_iff.mp (Quotient.exact hz)
  rw [heckePSLGroup_def] at hg
  obtain ⟨γ, hγ, rfl⟩ := hg
  have hγ_sl := congrFun
    (f.slash_action_eq' _ (heckeGLGroup_def μ ▸ Subgroup.mem_map_of_mem _ hγ)) UpperHalfPlane.I
  have hdet : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ γ).det.val := by simp
  have hsmul : Matrix.SpecialLinearGroup.mapGL ℝ γ • UpperHalfPlane.I =
      (⟨QuotientGroup.mk' (Subgroup.center SL(2, ℝ)) γ,
        heckePSLGroup_def μ ▸ Subgroup.mem_map_of_mem _ hγ⟩ : heckePSLGroup μ) •
        UpperHalfPlane.I := by
    change Matrix.SpecialLinearGroup.mapGL ℝ γ • UpperHalfPlane.I =
      (γ : PSL(2, ℝ)) • UpperHalfPlane.I
    rw [UpperHalfPlane.pslMk_smul]
    rfl
  rw [ModularForm.slash_apply, UpperHalfPlane.σ, ite_eq_left hdet, hsmul] at hγ_sl
  have hdet1 : (Matrix.SpecialLinearGroup.mapGL ℝ γ).det.val = 1 := by simp
  simp only [ContinuousAlgEquiv.refl_apply, hdet1, abs_one, Complex.ofReal_one,
    Int.reduceSub, zpow_one, mul_one] at hγ_sl
  change f _ * UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ)
    UpperHalfPlane.I ^ (-2 : ℤ) = f UpperHalfPlane.I at hγ_sl
  rw [modularForm_two_I_eq_zero f] at hγ_sl
  have hden : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ)
      UpperHalfPlane.I ^ (-2 : ℤ) ≠ 0 :=
    zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero _ UpperHalfPlane.I)
  exact (mul_eq_zero.mp hγ_sl).resolve_right hden

private theorem isBoundedAtImInfty_heckeHauptmodul_div_deriv {μ : ℕ} (hμ : 3 ≤ μ) :
    (∀ᶠ z : ℍ in atImInfty,
      Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) z ≠ 0) ∧
    Filter.Tendsto
      (fun z : ℍ ↦ heckeHauptmodul μ hμ z /
        Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) z)
      atImInfty (𝓝 (-(PaperLib.UpperHalfPlane.heckeWidth μ : ℂ))) := by
  set ϖ : ℝ := PaperLib.UpperHalfPlane.heckeWidth μ
  set cJ : ℂ := heckeHauptmodulCuspLead μ hμ
  have hcJ : cJ ≠ 0 := heckeHauptmodulCuspLead_ne_zero μ hμ
  have hϖ : (ϖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (PaperLib.UpperHalfPlane.heckeWidth_pos hμ).ne'
  have hlimJ := tendsto_qParam_mul_heckeHauptmodul_atImInfty μ hμ
  have hlimDJ := tendsto_qParam_mul_normalizedDerivOfComplex_heckeHauptmodul_atImInfty μ hμ
  have hdiv : Filter.Tendsto
      (fun z : ℍ ↦ (Function.Periodic.qParam ϖ (z : ℂ) * heckeHauptmodul μ hμ z) /
        (Function.Periodic.qParam ϖ (z : ℂ) *
          Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) z))
      atImInfty (𝓝 (cJ / (-cJ / (ϖ : ℂ)))) :=
    hlimJ.div hlimDJ (div_ne_zero (neg_ne_zero.mpr hcJ) hϖ)
  have hval_lim : cJ / (-cJ / (ϖ : ℂ)) = -(ϖ : ℂ) := by
    field_simp [hcJ, hϖ]
  rw [hval_lim] at hdiv
  have hDJ_ne : ∀ᶠ z : ℍ in atImInfty,
      Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) z ≠ 0 := by
    have hprod_ne : ∀ᶠ z : ℍ in atImInfty,
        Function.Periodic.qParam ϖ (z : ℂ) *
          Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) z ≠ 0 :=
      hlimDJ.eventually_ne (div_ne_zero (neg_ne_zero.mpr hcJ) hϖ)
    filter_upwards [hprod_ne] with z hz
    exact right_ne_zero_of_mul hz
  have hdiv_congr : Filter.Tendsto
      (fun z : ℍ ↦ heckeHauptmodul μ hμ z /
        Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) z)
      atImInfty (𝓝 (-(ϖ : ℂ))) := by
    refine hdiv.congr fun z ↦ ?_
    have hq : Function.Periodic.qParam ϖ (z : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
    field_simp [hq]
  exact ⟨hDJ_ne, hdiv_congr⟩

private theorem heckeHauptmodul_div_deriv_has_removable {μ : ℕ} (hμ : 3 ≤ μ)
    {f : ℍ → ℂ} (hf_md : MDiff f)
    (hfI : ∀ z : ℍ, Quotient.mk (orbitRel (heckePSLGroup μ) ℍ) z =
      Quotient.mk _ UpperHalfPlane.I → f z = 0)
    (z₀ : ℍ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (z₀ : ℂ) ∧
      (fun w : ℂ ↦
        (heckeHauptmodul μ hμ (UpperHalfPlane.ofComplex w) /
          Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ)
            (UpperHalfPlane.ofComplex w)) *
        f (UpperHalfPlane.ofComplex w)) =ᶠ[𝓝[≠] (z₀ : ℂ)] g ∧
      (heckeHauptmodul μ hμ z₀ = 0 → g (z₀ : ℂ) = 0) := by
  let j : ℂ → ℂ := heckeHauptmodul μ hμ ∘ UpperHalfPlane.ofComplex
  let dj : ℂ → ℂ :=
    Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) ∘ UpperHalfPlane.ofComplex
  let fC : ℂ → ℂ := f ∘ UpperHalfPlane.ofComplex
  have hj_an : AnalyticAt ℂ j (z₀ : ℂ) :=
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
      (heckeHauptmodul_mdifferentiable μ hμ) z₀.im_pos
  have hdj_md : MDiff (Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ)) :=
    Derivative.normalizedDerivOfComplex_mdifferentiable (heckeHauptmodul_mdifferentiable μ hμ)
  have hdj_an : AnalyticAt ℂ dj (z₀ : ℂ) :=
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hdj_md z₀.im_pos
  have hf_an : AnalyticAt ℂ fC (z₀ : ℂ) :=
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hf_md z₀.im_pos
  by_cases hnz : Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) z₀ ≠ 0
  · refine ⟨fun w ↦ (j w / dj w) * fC w, ?_, EventuallyEq.rfl.filter_mono nhdsWithin_le_nhds, ?_⟩
    · have hdj0 : dj (z₀ : ℂ) ≠ 0 := by simpa [dj, UpperHalfPlane.ofComplex_apply] using hnz
      exact (hj_an.div hdj_an hdj0).mul hf_an
    · intro hj0
      have hj_val : j (z₀ : ℂ) = 0 := by simpa [j, UpperHalfPlane.ofComplex_apply] using hj0
      simp [hj_val]
  · rw [not_not, normalizedDerivOfComplex_heckeHauptmodul_eq_zero_iff hμ z₀] at hnz
    rcases hnz with horbI | horbRho
    · have hdj_ord : analyticOrderAt dj (z₀ : ℂ) = (1 : ℕ) := by
        have h1 := analyticOrderAt_normalizedDerivOfComplex_heckeHauptmodul hμ z₀
        have h2 : Nat.card (MulAction.stabilizer (heckePSLGroup μ) z₀) = 2 :=
          (stabilizer_card_eq_of_quotientMk_eq horbI).trans
            (natCard_stabilizer_heckePSLGroup_I hμ)
        rw [h2] at h1
        exact h1
      obtain ⟨u, hu_an, hu0, hu_eq⟩ := (hdj_an.analyticOrderAt_eq_natCast).mp hdj_ord
      have hf0 : fC (z₀ : ℂ) = 0 := by
        simpa [fC, UpperHalfPlane.ofComplex_apply] using hfI z₀ horbI
      have hslope_an : AnalyticAt ℂ (dslope fC (z₀ : ℂ)) (z₀ : ℂ) := hf_an.dslope (z₀ : ℂ)
      let g : ℂ → ℂ := fun w ↦ j w * (dslope fC (z₀ : ℂ) w / u w)
      refine ⟨g, hj_an.mul (hslope_an.div hu_an hu0), ?_, ?_⟩
      · have hne0 : ∀ᶠ w in 𝓝[≠] (z₀ : ℂ), w - (z₀ : ℂ) ≠ 0 :=
          eventually_nhdsWithin_of_forall fun _ hw ↦ sub_ne_zero.mpr hw
        have hu_ne : ∀ᶠ w in 𝓝[≠] (z₀ : ℂ), u w ≠ 0 :=
          (hu_an.continuousAt.eventually_ne hu0).filter_mono nhdsWithin_le_nhds
        filter_upwards [hu_eq.filter_mono nhdsWithin_le_nhds, hne0, hu_ne] with w hdj_w hwz huw
        have hf_w : fC w = (w - (z₀ : ℂ)) * dslope fC (z₀ : ℂ) w := by
          have := sub_smul_dslope fC (z₀ : ℂ) w
          rw [hf0, sub_zero, smul_eq_mul] at this
          exact this.symm
        change (j w / dj w) * fC w = j w * (dslope fC (z₀ : ℂ) w / u w)
        rw [hdj_w, pow_one, smul_eq_mul, hf_w]
        field_simp [hwz, huw]
      · intro hj0
        have hj_val : j (z₀ : ℂ) = 0 := by simpa [j, UpperHalfPlane.ofComplex_apply] using hj0
        simp [g, hj_val]
    · have hj_zero : heckeHauptmodul μ hμ z₀ = 0 := (heckeHauptmodul_eq_zero_iff hμ).mpr horbRho
      have hstab : Nat.card (MulAction.stabilizer (heckePSLGroup μ) z₀) = μ :=
        (stabilizer_card_eq_of_quotientMk_eq horbRho).trans
          (natCard_stabilizer_heckePSLGroup_heckeRho hμ)
      have hj_ord : analyticOrderAt j (z₀ : ℂ) = μ := by
        have h1 := analyticOrderAt_heckeHauptmodul_sub hμ z₀
        rw [hj_zero, hstab] at h1
        simpa [j, Function.comp_def, sub_zero] using h1
      have hdj_ord : analyticOrderAt dj (z₀ : ℂ) = (μ - 1 : ℕ) := by
        have h1 := analyticOrderAt_normalizedDerivOfComplex_heckeHauptmodul hμ z₀
        rw [hstab] at h1
        exact h1
      obtain ⟨u₁, hu₁_an, _, hu₁_eq⟩ := (hj_an.analyticOrderAt_eq_natCast).mp hj_ord
      obtain ⟨u₂, hu₂_an, hu₂0, hu₂_eq⟩ := (hdj_an.analyticOrderAt_eq_natCast).mp hdj_ord
      let g : ℂ → ℂ := fun w ↦ ((w - (z₀ : ℂ)) * (u₁ w / u₂ w)) * fC w
      refine ⟨g, ((analyticAt_id.sub analyticAt_const).mul (hu₁_an.div hu₂_an hu₂0)).mul hf_an,
        ?_, ?_⟩
      · have hne0 : ∀ᶠ w in 𝓝[≠] (z₀ : ℂ), w - (z₀ : ℂ) ≠ 0 :=
          eventually_nhdsWithin_of_forall fun _ hw ↦ sub_ne_zero.mpr hw
        have hu₂_ne : ∀ᶠ w in 𝓝[≠] (z₀ : ℂ), u₂ w ≠ 0 :=
          (hu₂_an.continuousAt.eventually_ne hu₂0).filter_mono nhdsWithin_le_nhds
        filter_upwards [hu₁_eq.filter_mono nhdsWithin_le_nhds,
          hu₂_eq.filter_mono nhdsWithin_le_nhds, hne0, hu₂_ne] with w hj_w hdj_w hwz hu₂w
        have hpow : (w - (z₀ : ℂ)) ^ μ = (w - (z₀ : ℂ)) * (w - (z₀ : ℂ)) ^ (μ - 1) := by
          obtain ⟨k, rfl⟩ : ∃ k, μ = k + 1 := ⟨μ - 1, by omega⟩
          rw [add_tsub_cancel_right, pow_succ']
        change (j w / dj w) * fC w = ((w - (z₀ : ℂ)) * (u₁ w / u₂ w)) * fC w
        rw [hj_w, hdj_w, smul_eq_mul, smul_eq_mul, hpow]
        have hpow_ne : (w - (z₀ : ℂ)) ^ (μ - 1) ≠ 0 := pow_ne_zero _ hwz
        field_simp [hwz, hpow_ne, hu₂w]
      · intro _
        simp [g]

private theorem normalizedDerivOfComplex_heckeHauptmodul_slash_two {μ : ℕ} (hμ : 3 ≤ μ)
    {γ : SL(2, ℝ)} (hγ : γ ∈ heckeSLGroup μ) :
    Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) ∣[(2 : ℤ)]
        Matrix.SpecialLinearGroup.mapGL ℝ γ =
      Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) := by
  have hdet_pos : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ γ).val.det := by simp
  have h0 : heckeHauptmodul μ hμ ∣[(0 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ =
      heckeHauptmodul μ hμ := by
    ext z
    rw [slash_zero_mapGL_sl_apply]
    exact heckeHauptmodul_smul_sl hμ hγ z
  have hbol := Derivative.normalizedDerivOfComplex_slash_eq_slashConnection (k := 0)
    (heckeHauptmodul_mdifferentiable μ hμ) hdet_pos
  have hdet1 : ((Matrix.SpecialLinearGroup.mapGL ℝ γ).val.det : ℂ) = 1 := by simp
  rw [h0, zero_add, Int.cast_zero, zero_smul, sub_zero, hdet1, inv_one, one_smul] at hbol
  exact hbol.symm

private theorem isBoundedAtImInfty_mul_of_tendsto {f g : ℍ → ℂ} {a : ℂ}
    (ht : Tendsto f atImInfty (𝓝 a)) (hb : IsBoundedAtImInfty g) :
    IsBoundedAtImInfty (fun z : ℍ ↦ f z * g z) := by
  obtain ⟨M, A, hM⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp hb
  have hfa : ∀ᶠ z in atImInfty, ‖f z‖ ≤ ‖a‖ + 1 := by
    have hdist : ∀ᶠ z in atImInfty, dist (f z) a < 1 :=
      Metric.tendsto_nhds.mp ht 1 one_pos
    filter_upwards [hdist] with z hz
    have hle : ‖f z‖ - ‖a‖ ≤ ‖f z - a‖ := norm_sub_norm_le _ _
    rw [dist_eq_norm] at hz
    linarith
  obtain ⟨B, hB⟩ := (UpperHalfPlane.atImInfty_mem _).mp hfa
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  refine ⟨(‖a‖ + 1) * max M 0, max A B, fun z hz ↦ ?_⟩
  have hfz : ‖f z‖ ≤ ‖a‖ + 1 := hB z ((le_max_right A B).trans hz)
  have hgz : ‖g z‖ ≤ max M 0 := (hM z ((le_max_left A B).trans hz)).trans (le_max_left M 0)
  calc ‖f z * g z‖ = ‖f z‖ * ‖g z‖ := norm_mul _ _
    _ ≤ (‖a‖ + 1) * max M 0 :=
      mul_le_mul hfz hgz (norm_nonneg _) (by positivity)

/-- Every weight-`2` modular form on `heckeGLGroup μ` (`3 ≤ μ`) vanishes identically. -/
theorem modularForm_heckeGLGroup_two_eq_zero {μ : ℕ} (hμ : 3 ≤ μ)
    (f : ModularForm (heckeGLGroup μ) 2) : f = 0 := by
  let Qraw : ℍ → ℂ := fun z ↦
    (heckeHauptmodul μ hμ z / Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) z) * f z
  let Q : ℍ → ℂ := fun z ↦ limUnder (𝓝[≠] (z : ℂ)) (Qraw ∘ UpperHalfPlane.ofComplex)
  have hQ_md : MDiff Q :=
    mdifferentiable_limUnder_of_local_analytic fun z₀ ↦ by
      obtain ⟨g, hg_an, hfg, -⟩ := heckeHauptmodul_div_deriv_has_removable hμ f.holo'
        (fun z hz ↦ modularForm_two_eq_zero_of_orbit_I f hz) z₀
      exact ⟨g, hg_an, hfg⟩
  obtain ⟨hDJ_ne, hlim_ratio⟩ := isBoundedAtImInfty_heckeHauptmodul_div_deriv hμ
  have hQ_eq_raw_of_ne : ∀ z : ℍ,
      Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) z ≠ 0 → Q z = Qraw z := by
    intro z hz
    have hj_an : AnalyticAt ℂ (heckeHauptmodul μ hμ ∘ UpperHalfPlane.ofComplex) (z : ℂ) :=
      TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex (heckeHauptmodul_mdifferentiable μ hμ)
        z.im_pos
    have hdj_an : AnalyticAt ℂ
        (Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) ∘ UpperHalfPlane.ofComplex)
        (z : ℂ) :=
      TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
        (Derivative.normalizedDerivOfComplex_mdifferentiable (heckeHauptmodul_mdifferentiable μ hμ))
        z.im_pos
    have hf_an : AnalyticAt ℂ (f ∘ UpperHalfPlane.ofComplex) (z : ℂ) :=
      TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex f.holo' z.im_pos
    have hdj0 : (Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) ∘
        UpperHalfPlane.ofComplex) (z : ℂ) ≠ 0 := by
      simpa [UpperHalfPlane.ofComplex_apply] using hz
    exact limUnder_eq_self_of_analytic ((hj_an.div hdj_an hdj0).mul hf_an)
  have hQ_eq_atInfty : ∀ᶠ z : ℍ in atImInfty, Q z = Qraw z := by
    filter_upwards [hDJ_ne] with z hz
    exact hQ_eq_raw_of_ne z hz
  have hQ_slash : ∀ {γ : SL(2, ℝ)}, γ ∈ heckeSLGroup μ →
      Q ∣[(0 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ = Q := by
    intro γ hγ
    refine eq_of_frequently_atImInfty ((hQ_md.slash (0 : ℤ) _)) hQ_md ?_
    filter_upwards [hDJ_ne] with z hz
    have hdet : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ γ).det.val := by simp
    have hdet1 : (Matrix.SpecialLinearGroup.mapGL ℝ γ).det.val = 1 := by simp
    have hsmul : Matrix.SpecialLinearGroup.mapGL ℝ γ • z = γ • z := rfl
    have hDJ_slash := congrFun (normalizedDerivOfComplex_heckeHauptmodul_slash_two hμ hγ) z
    rw [ModularForm.slash_apply, UpperHalfPlane.σ, ite_eq_left hdet, hsmul] at hDJ_slash
    simp only [ContinuousAlgEquiv.refl_apply, hdet1, abs_one, Complex.ofReal_one, Int.reduceSub,
      zpow_one, mul_one] at hDJ_slash
    have hf_slash := congrFun
      (f.slash_action_eq' _ (heckeGLGroup_def μ ▸ Subgroup.mem_map_of_mem _ hγ)) z
    rw [ModularForm.slash_apply, UpperHalfPlane.σ, ite_eq_left hdet, hsmul] at hf_slash
    change (ContinuousAlgEquiv.refl ℝ ℂ) (f (γ • z)) * _ * _ = f z at hf_slash
    simp only [ContinuousAlgEquiv.refl_apply, hdet1, abs_one, Complex.ofReal_one, Int.reduceSub,
      zpow_one, mul_one] at hf_slash
    have hden_ne : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z ≠ 0 :=
      UpperHalfPlane.denom_ne_zero _ z
    have hDJ_γ_ne : Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) (γ • z) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hDJ_slash
      exact hz hDJ_slash.symm
    rw [slash_zero_mapGL_sl_apply, hQ_eq_raw_of_ne (γ • z) hDJ_γ_ne, hQ_eq_raw_of_ne z hz]
    simp only [Qraw, heckeHauptmodul_smul_sl hμ hγ z]
    have hDJ_val : Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) (γ • z) =
        Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) z *
          UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z ^ (2 : ℤ) := by
      have := hDJ_slash
      simp only [zpow_neg, zpow_two] at this
      rw [← this, zpow_two]
      field_simp [hden_ne]
    have hf_val : f (γ • z) =
        f z * UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z ^ (2 : ℤ) := by
      have := hf_slash
      simp only [zpow_neg, zpow_two] at this
      rw [← this, zpow_two]
      field_simp [hden_ne]
    rw [hDJ_val, hf_val, zpow_two]
    field_simp [hden_ne, hz]
  have hQ_bdd : IsBoundedAtImInfty Q := by
    have hbdd_f : IsBoundedAtImInfty f :=
      OnePoint.isBoundedAt_infty_iff.mp (f.bdd_at_cusps' (isCusp_infty_heckeGLGroup hμ))
    have hbdd_raw : IsBoundedAtImInfty Qraw := isBoundedAtImInfty_mul_of_tendsto hlim_ratio hbdd_f
    obtain ⟨M, A₁, hM⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp hbdd_raw
    obtain ⟨A₂, hA₂⟩ := (UpperHalfPlane.atImInfty_mem _).mp hQ_eq_atInfty
    rw [UpperHalfPlane.isBoundedAtImInfty_iff]
    refine ⟨M, max A₁ A₂, fun z hz ↦ ?_⟩
    rw [hA₂ z ((le_max_right A₁ A₂).trans hz)]
    exact hM z ((le_max_left A₁ A₂).trans hz)
  have hQ_const : ∀ z w : ℍ, Q z = Q w :=
    modularForm_heckeGLGroup_zero_const hμ hQ_md
      (hQ_slash (heckeTMatrix_mem_heckeSLGroup μ))
      (hQ_slash (heckeSMatrix_mem_heckeSLGroup μ)) hQ_bdd
  have hQ_rho : Q (heckeRho μ hμ) = 0 := by
    obtain ⟨g, hg_an, hfg, hg0⟩ := heckeHauptmodul_div_deriv_has_removable hμ f.holo'
      (fun z hz ↦ modularForm_two_eq_zero_of_orbit_I f hz) (heckeRho μ hμ)
    have hlim : Tendsto (Qraw ∘ UpperHalfPlane.ofComplex) (𝓝[≠] (heckeRho μ hμ : ℂ)) (𝓝 0) := by
      have h0 := hg0 (heckeHauptmodul_heckeRho μ hμ)
      have ht : Tendsto g (𝓝[≠] (heckeRho μ hμ : ℂ)) (𝓝 (g (heckeRho μ hμ : ℂ))) :=
        hg_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [h0] at ht
      exact ht.congr' hfg.symm
    exact hlim.limUnder_eq
  have hQ_zero : Q = 0 := by
    ext z
    exact (hQ_const z (heckeRho μ hμ)).trans hQ_rho
  have hf_zero_fn : (f : ℍ → ℂ) = 0 := by
    refine eq_of_frequently_atImInfty f.holo' (fun _ ↦ mdifferentiableAt_const) ?_
    have hJ_ne : ∀ᶠ z : ℍ in atImInfty, heckeHauptmodul μ hμ z ≠ 0 := by
      have hlimJ := tendsto_qParam_mul_heckeHauptmodul_atImInfty μ hμ
      have hne := hlimJ.eventually_ne (heckeHauptmodulCuspLead_ne_zero μ hμ)
      filter_upwards [hne] with z hz
      exact right_ne_zero_of_mul hz
    filter_upwards [hQ_eq_atInfty, hDJ_ne, hJ_ne] with z hQz hDJz hJz
    have h0 : Q z = 0 := congrFun hQ_zero z
    rw [hQz] at h0
    have hrat : heckeHauptmodul μ hμ z /
        Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) z ≠ 0 :=
      div_ne_zero hJz hDJz
    exact (mul_eq_zero.mp h0).resolve_left hrat
  ext z
  exact congrFun hf_zero_fn z

/-- In weight `2`, `ModularForm (heckeGLGroup μ) 2` (`3 ≤ μ`) is a subsingleton. -/
theorem subsingleton_modularForm_heckeGLGroup_two {μ : ℕ} (hμ : 3 ≤ μ) :
    Subsingleton (ModularForm (heckeGLGroup μ) 2) :=
  ⟨fun f g ↦ by
    rw [modularForm_heckeGLGroup_two_eq_zero hμ f, modularForm_heckeGLGroup_two_eq_zero hμ g]⟩

/-- Every weight-`2` cusp form on `heckeGLGroup μ` (`3 ≤ μ`) vanishes identically. -/
theorem cuspForm_heckeGLGroup_two_eq_zero {μ : ℕ} (hμ : 3 ≤ μ)
    (f : CuspForm (heckeGLGroup μ) 2) : f = 0 := by
  have hm : ModularFormClass.modularForm f = (0 : ModularForm (heckeGLGroup μ) 2) :=
    modularForm_heckeGLGroup_two_eq_zero hμ (ModularFormClass.modularForm f)
  ext z
  exact congrArg (fun g : ModularForm (heckeGLGroup μ) 2 ↦ g z) hm

/-- In weight `2`, `CuspForm (heckeGLGroup μ) 2` (`3 ≤ μ`) is a subsingleton. -/
theorem subsingleton_cuspForm_heckeGLGroup_two {μ : ℕ} (hμ : 3 ≤ μ) :
    Subsingleton (CuspForm (heckeGLGroup μ) 2) :=
  ⟨fun f g ↦ by
    rw [cuspForm_heckeGLGroup_two_eq_zero hμ f, cuspForm_heckeGLGroup_two_eq_zero hμ g]⟩

/-! ### 3. Normalized weight-two quasi-automorphic Eisenstein series `E_{2,μ}` -/

/-- The weight-`2` `S`-transformation anomaly
`C_{2,μ} = -2 i μ λ_μ / (π (μ - 2)) = 2 μ λ_μ / ((μ - 2) π i)` of the unit-limit
normalized quasi-automorphic Eisenstein series `heckeEisenstein2 μ hμ`. -/
def heckeEisenstein2Anomaly (μ : ℕ) : ℂ :=
  -2 * Complex.I * (μ : ℂ) * (PaperLib.UpperHalfPlane.heckeWidth μ : ℂ) /
    (Real.pi * ((μ : ℂ) - 2))

/-- Definitional formula for `PaperLib.ModularForm.heckeEisenstein2Anomaly`. -/
theorem heckeEisenstein2Anomaly_def (μ : ℕ) :
    heckeEisenstein2Anomaly μ =
      -2 * Complex.I * (μ : ℂ) * (PaperLib.UpperHalfPlane.heckeWidth μ : ℂ) /
        (Real.pi * ((μ : ℂ) - 2)) := by
  rw [heckeEisenstein2Anomaly]

/-- Alternative form `heckeEisenstein2Anomaly μ = 2 * μ * λ_μ / ((μ - 2) * π * I)`. -/
theorem heckeEisenstein2Anomaly_eq_div_I (μ : ℕ) :
    heckeEisenstein2Anomaly μ =
      2 * (μ : ℂ) * (PaperLib.UpperHalfPlane.heckeWidth μ : ℂ) /
        (((μ : ℂ) - 2) * Real.pi * Complex.I) := by
  by_cases hμ2 : (μ : ℂ) - 2 = 0
  · simp [heckeEisenstein2Anomaly, hμ2]
  · have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [heckeEisenstein2Anomaly_def]
    field_simp [hμ2, hpi, Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring

/-- For `3 ≤ μ`, `heckeEisenstein2Anomaly μ ≠ 0`. -/
theorem heckeEisenstein2Anomaly_ne_zero {μ : ℕ} (hμ : 3 ≤ μ) :
    heckeEisenstein2Anomaly μ ≠ 0 := by
  have hμ_ne : (μ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hμ2_ne : (μ : ℂ) - 2 ≠ 0 := sub_ne_zero.mpr (mod_cast (by omega : μ ≠ 2))
  have hϖ_ne : (PaperLib.UpperHalfPlane.heckeWidth μ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (PaperLib.UpperHalfPlane.heckeWidth_pos hμ).ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [heckeEisenstein2Anomaly_def]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hμ_ne) hϖ_ne)
    (mul_ne_zero hpi_ne hμ2_ne)

/-- At `μ = 3`, `heckeEisenstein2Anomaly 3 = -6 * I / π = 6 / (π * I)`. -/
@[simp]
theorem heckeEisenstein2Anomaly_three :
    heckeEisenstein2Anomaly 3 = -6 * Complex.I / Real.pi := by
  rw [heckeEisenstein2Anomaly_def, PaperLib.UpperHalfPlane.heckeWidth_three]
  norm_num [mul_assoc]
  ring

private def heckeEisenstein2Raw (μ : ℕ) (hμ : 3 ≤ μ) (z : ℍ) : ℂ :=
  2 * (μ : ℂ) * (Derivative.normalizedDerivOfComplex
      (Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ)) z /
      Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) z) -
    (2 * (μ : ℂ) - 2) * (Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) z /
      heckeHauptmodul μ hμ z) -
    (μ : ℂ) * (Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) z /
      (heckeHauptmodul μ hμ z - 1))

/-- The canonical normalized weight-`2` quasi-automorphic Eisenstein series `E_{2,μ}` on
`heckeGLGroup μ` (`3 ≤ μ`), uniquely normalized to satisfy
`Tendsto (heckeEisenstein2 μ hμ) atImInfty (𝓝 1)`. -/
def heckeEisenstein2 (μ : ℕ) (hμ : 3 ≤ μ) (z : ℍ) : ℂ :=
  ((PaperLib.UpperHalfPlane.heckeWidth μ : ℂ) / ((μ : ℂ) - 2)) *
    limUnder (𝓝[≠] (z : ℂ)) (heckeEisenstein2Raw μ hμ ∘ UpperHalfPlane.ofComplex)

/-- Definitional expansion of `PaperLib.ModularForm.heckeEisenstein2`. -/
theorem heckeEisenstein2_def (μ : ℕ) (hμ : 3 ≤ μ) (z : ℍ) :
    heckeEisenstein2 μ hμ z =
      ((PaperLib.UpperHalfPlane.heckeWidth μ : ℂ) / ((μ : ℂ) - 2)) *
        limUnder (𝓝[≠] (z : ℂ))
          ((fun w : ℍ ↦
            2 * (μ : ℂ) * (Derivative.normalizedDerivOfComplex
                (Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ)) w /
                Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) w) -
              (2 * (μ : ℂ) - 2) * (Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) w /
                heckeHauptmodul μ hμ w) -
              (μ : ℂ) * (Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) w /
                (heckeHauptmodul μ hμ w - 1))) ∘ UpperHalfPlane.ofComplex) := by
  rw [heckeEisenstein2]
  rfl

private theorem deriv_div_eq_order_inv_add_analytic {h : ℂ → ℂ} {w₀ : ℂ} (n : ℕ)
    (hh_an : AnalyticAt ℂ h w₀) (hord : analyticOrderAt h w₀ = (n : ℕ∞)) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r w₀ ∧
      (fun w : ℂ ↦ deriv h w / h w) =ᶠ[𝓝[≠] w₀] fun w : ℂ ↦ (n : ℂ) * (w - w₀)⁻¹ + r w := by
  obtain ⟨u, hu_an, hu0, hu_eq⟩ := (hh_an.analyticOrderAt_eq_natCast).mp hord
  obtain ⟨U, hU_sub, hUo, hw₀U⟩ := eventually_nhds_iff.mp hu_eq
  have hu_an_nhd := hu_an.eventually_analyticAt
  have hu_ne_nhd := hu_an.continuousAt.eventually_ne hu0
  let r : ℂ → ℂ := fun w ↦ deriv u w / u w
  refine ⟨r, hu_an.deriv.div hu_an hu0, ?_⟩
  have hmem : U ∈ 𝓝[≠] w₀ := nhdsWithin_le_nhds (hUo.mem_nhds hw₀U)
  have hne_z : ∀ᶠ w in 𝓝[≠] w₀, w - w₀ ≠ 0 :=
    eventually_nhdsWithin_of_forall fun _ hw ↦ sub_ne_zero.mpr hw
  filter_upwards [hmem, hu_an_nhd.filter_mono nhdsWithin_le_nhds,
    hu_ne_nhd.filter_mono nhdsWithin_le_nhds, hne_z] with w hwU huw_an huw_ne hwz
  have hloc : h =ᶠ[𝓝 w] fun x ↦ (x - w₀) ^ n * u x :=
    Filter.eventuallyEq_of_mem (hUo.mem_nhds hwU) fun y hy ↦ by simpa using hU_sub y hy
  have hpow := ((hasDerivAt_id w).sub_const w₀).pow n
  have hd_prod := hpow.mul huw_an.differentiableAt.hasDerivAt
  have hderiv : deriv h w =
      ((n : ℂ) * (w - w₀) ^ (n - 1)) * u w + (w - w₀) ^ n * deriv u w := by
    have hd := (hd_prod.congr_of_eventuallyEq hloc).deriv
    simpa only [id_eq, mul_one, Pi.mul_apply, Pi.pow_apply] using hd
  have hw_eq : h w = (w - w₀) ^ n * u w := by simpa using hU_sub w hwU
  rw [hderiv, hw_eq]
  cases n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero, one_mul, r]
    simp
  | succ k =>
    have hpow : (w - w₀) ^ (k + 1) = (w - w₀) * (w - w₀) ^ k := pow_succ' _ k
    have hpow_ne : (w - w₀) ^ k ≠ 0 := pow_ne_zero _ hwz
    simp only [Nat.add_sub_cancel, r]
    rw [hpow]
    field_simp [hwz, hpow_ne, huw_ne]

private theorem heckeEisenstein2Raw_has_removable {μ : ℕ} (hμ : 3 ≤ μ) (z₀ : ℍ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (z₀ : ℂ) ∧
      (heckeEisenstein2Raw μ hμ ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝[≠] (z₀ : ℂ)] g := by
  let j : ℂ → ℂ := heckeHauptmodul μ hμ ∘ UpperHalfPlane.ofComplex
  let dj : ℂ → ℂ :=
    Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) ∘ UpperHalfPlane.ofComplex
  let ddj : ℂ → ℂ :=
    Derivative.normalizedDerivOfComplex
      (Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ)) ∘ UpperHalfPlane.ofComplex
  have hj_md := heckeHauptmodul_mdifferentiable μ hμ
  have hdj_md := Derivative.normalizedDerivOfComplex_mdifferentiable hj_md
  have hj_an : AnalyticAt ℂ j (z₀ : ℂ) :=
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hj_md z₀.im_pos
  have hj1_an : AnalyticAt ℂ (fun x ↦ j x - 1) (z₀ : ℂ) := hj_an.sub analyticAt_const
  have hdj_an : AnalyticAt ℂ dj (z₀ : ℂ) :=
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hdj_md z₀.im_pos
  let c2πi : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hdj_deriv : ∀ᶠ w in 𝓝 (z₀ : ℂ), dj w = c2πi⁻¹ * deriv j w := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z₀.im_pos] with w hw
    simp [dj, j, Derivative.normalizedDerivOfComplex, UpperHalfPlane.ofComplex_apply_of_im_pos hw,
      c2πi]
  have hddj_deriv : ∀ᶠ w in 𝓝 (z₀ : ℂ), ddj w = c2πi⁻¹ * deriv dj w := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z₀.im_pos] with w hw
    simp [ddj, dj, Derivative.normalizedDerivOfComplex,
      UpperHalfPlane.ofComplex_apply_of_im_pos hw, c2πi]
  have hraw_eq : (heckeEisenstein2Raw μ hμ ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (z₀ : ℂ)]
      fun w ↦ c2πi⁻¹ * (2 * (μ : ℂ) * (deriv dj w / dj w) -
        (2 * (μ : ℂ) - 2) * (deriv j w / j w) -
        (μ : ℂ) * (deriv (fun x ↦ j x - 1) w / (j w - 1))) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z₀.im_pos, hdj_deriv, hddj_deriv]
      with w _ h1 h2
    have hderiv_sub : deriv (fun x ↦ j x - 1) w = deriv j w := deriv_sub_const 1
    simp only [Function.comp_apply, heckeEisenstein2Raw, hderiv_sub]
    change 2 * (μ : ℂ) * (ddj w / dj w) - (2 * (μ : ℂ) - 2) * (dj w / j w) -
        (μ : ℂ) * (dj w / (j w - 1)) = _
    rw [h1, h2]
    ring
  by_cases hnz : Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) z₀ ≠ 0
  · refine ⟨_, ?_, hraw_eq.filter_mono nhdsWithin_le_nhds⟩
    have hdj0 : dj (z₀ : ℂ) ≠ 0 := by simpa [dj, UpperHalfPlane.ofComplex_apply] using hnz
    have horb_nI : Quotient.mk (orbitRel (heckePSLGroup μ) ℍ) z₀ ≠
        Quotient.mk _ UpperHalfPlane.I := fun h ↦ hnz
      ((normalizedDerivOfComplex_heckeHauptmodul_eq_zero_iff hμ z₀).mpr (Or.inl h))
    have horb_nRho : Quotient.mk (orbitRel (heckePSLGroup μ) ℍ) z₀ ≠
        Quotient.mk _ (heckeRho μ hμ) := fun h ↦ hnz
      ((normalizedDerivOfComplex_heckeHauptmodul_eq_zero_iff hμ z₀).mpr (Or.inr h))
    have hj0 : j (z₀ : ℂ) ≠ 0 := by
      simpa [j, UpperHalfPlane.ofComplex_apply, heckeHauptmodul_eq_zero_iff hμ] using horb_nRho
    have hj1 : j (z₀ : ℂ) - 1 ≠ 0 := by
      rw [sub_ne_zero]
      simpa [j, UpperHalfPlane.ofComplex_apply, heckeHauptmodul_eq_one_iff hμ] using horb_nI
    exact analyticAt_const.mul
      (((analyticAt_const.mul (hdj_an.deriv.div hdj_an hdj0)).sub
        (analyticAt_const.mul (hj_an.deriv.div hj_an hj0))).sub
        (analyticAt_const.mul (hj1_an.deriv.div hj1_an hj1)))
  · rw [not_not, normalizedDerivOfComplex_heckeHauptmodul_eq_zero_iff hμ z₀] at hnz
    rcases hnz with horbI | horbRho
    · have hstab : Nat.card (MulAction.stabilizer (heckePSLGroup μ) z₀) = 2 :=
        (stabilizer_card_eq_of_quotientMk_eq horbI).trans (natCard_stabilizer_heckePSLGroup_I hμ)
      have hdj_ord : analyticOrderAt dj (z₀ : ℂ) = (1 : ℕ) := by
        have h1 := analyticOrderAt_normalizedDerivOfComplex_heckeHauptmodul hμ z₀
        rw [hstab] at h1
        exact h1
      have hj1_val : heckeHauptmodul μ hμ z₀ = 1 := (heckeHauptmodul_eq_one_iff hμ).mpr horbI
      have hj1_ord : analyticOrderAt (fun x ↦ j x - 1) (z₀ : ℂ) = (2 : ℕ) := by
        have h1 := analyticOrderAt_heckeHauptmodul_sub hμ z₀
        rw [hj1_val, hstab] at h1
        exact h1
      have hj0_val : j (z₀ : ℂ) = 1 := by simpa [j, UpperHalfPlane.ofComplex_apply] using hj1_val
      have hj0_ne : j (z₀ : ℂ) ≠ 0 := by rw [hj0_val]; exact one_ne_zero
      obtain ⟨r₁, hr₁_an, hr₁_eq⟩ := deriv_div_eq_order_inv_add_analytic 1 hdj_an hdj_ord
      obtain ⟨r₃, hr₃_an, hr₃_eq⟩ := deriv_div_eq_order_inv_add_analytic 2 hj1_an hj1_ord
      let r₂ : ℂ → ℂ := fun w ↦ deriv j w / j w
      have hr₂_an : AnalyticAt ℂ r₂ (z₀ : ℂ) := hj_an.deriv.div hj_an hj0_ne
      let g : ℂ → ℂ := fun w ↦ c2πi⁻¹ * (2 * (μ : ℂ) * r₁ w - (2 * (μ : ℂ) - 2) * r₂ w -
        (μ : ℂ) * r₃ w)
      refine ⟨g, analyticAt_const.mul
        (((analyticAt_const.mul hr₁_an).sub (analyticAt_const.mul hr₂_an)).sub
          (analyticAt_const.mul hr₃_an)), ?_⟩
      filter_upwards [hraw_eq.filter_mono nhdsWithin_le_nhds, hr₁_eq, hr₃_eq] with w hraw h1 h3
      rw [hraw, h1, h3]
      simp only [g, r₂, Nat.cast_one, one_mul, Nat.cast_ofNat]
      ring
    · have hstab : Nat.card (MulAction.stabilizer (heckePSLGroup μ) z₀) = μ :=
        (stabilizer_card_eq_of_quotientMk_eq horbRho).trans
          (natCard_stabilizer_heckePSLGroup_heckeRho hμ)
      have hj_zero : heckeHauptmodul μ hμ z₀ = 0 := (heckeHauptmodul_eq_zero_iff hμ).mpr horbRho
      have hj_ord : analyticOrderAt j (z₀ : ℂ) = (μ : ℕ) := by
        have h1 := analyticOrderAt_heckeHauptmodul_sub hμ z₀
        rw [hj_zero, hstab] at h1
        simpa [j, Function.comp_def, sub_zero] using h1
      have hdj_ord : analyticOrderAt dj (z₀ : ℂ) = (μ - 1 : ℕ) := by
        have h1 := analyticOrderAt_normalizedDerivOfComplex_heckeHauptmodul hμ z₀
        rw [hstab] at h1
        exact h1
      have hj1_val : j (z₀ : ℂ) - 1 = -1 := by
        have hval : j (z₀ : ℂ) = 0 := by simpa [j, UpperHalfPlane.ofComplex_apply] using hj_zero
        rw [hval, zero_sub]
      have hj1_ne : j (z₀ : ℂ) - 1 ≠ 0 := by rw [hj1_val]; exact neg_ne_zero.mpr one_ne_zero
      obtain ⟨r₁, hr₁_an, hr₁_eq⟩ := deriv_div_eq_order_inv_add_analytic (μ - 1) hdj_an hdj_ord
      obtain ⟨r₂, hr₂_an, hr₂_eq⟩ := deriv_div_eq_order_inv_add_analytic μ hj_an hj_ord
      let r₃ : ℂ → ℂ := fun w ↦ deriv (fun x ↦ j x - 1) w / (j w - 1)
      have hr₃_an : AnalyticAt ℂ r₃ (z₀ : ℂ) := hj1_an.deriv.div hj1_an hj1_ne
      let g : ℂ → ℂ := fun w ↦ c2πi⁻¹ * (2 * (μ : ℂ) * r₁ w - (2 * (μ : ℂ) - 2) * r₂ w -
        (μ : ℂ) * r₃ w)
      refine ⟨g, analyticAt_const.mul
        (((analyticAt_const.mul hr₁_an).sub (analyticAt_const.mul hr₂_an)).sub
          (analyticAt_const.mul hr₃_an)), ?_⟩
      filter_upwards [hraw_eq.filter_mono nhdsWithin_le_nhds, hr₁_eq, hr₂_eq] with w hraw h1 h2
      rw [hraw, h1, h2]
      have hcast : ((μ - 1 : ℕ) : ℂ) = (μ : ℂ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ μ), Nat.cast_one]
      rw [hcast]
      simp only [g, r₃]
      ring

/-- Pointwise formula for `heckeEisenstein2 μ hμ` away from the elliptic zeros of `D J_μ`. -/
theorem heckeEisenstein2_eq_of_normalizedDerivOfComplex_ne_zero {μ : ℕ} (hμ : 3 ≤ μ) {z : ℍ}
    (hz : Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) z ≠ 0) :
    heckeEisenstein2 μ hμ z =
      ((PaperLib.UpperHalfPlane.heckeWidth μ : ℂ) / ((μ : ℂ) - 2)) *
        (2 * (μ : ℂ) * (Derivative.normalizedDerivOfComplex
            (Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ)) z /
            Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) z) -
          (2 * (μ : ℂ) - 2) * (Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) z /
            heckeHauptmodul μ hμ z) -
          (μ : ℂ) * (Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) z /
            (heckeHauptmodul μ hμ z - 1))) := by
  have hj_md := heckeHauptmodul_mdifferentiable μ hμ
  have hdj_md := Derivative.normalizedDerivOfComplex_mdifferentiable hj_md
  have hddj_md := Derivative.normalizedDerivOfComplex_mdifferentiable hdj_md
  have hj_an := TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hj_md z.im_pos
  have hdj_an := TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hdj_md z.im_pos
  have hddj_an := TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hddj_md z.im_pos
  have horb_nI : Quotient.mk (orbitRel (heckePSLGroup μ) ℍ) z ≠
      Quotient.mk _ UpperHalfPlane.I := fun h ↦ hz
    ((normalizedDerivOfComplex_heckeHauptmodul_eq_zero_iff hμ z).mpr (Or.inl h))
  have horb_nRho : Quotient.mk (orbitRel (heckePSLGroup μ) ℍ) z ≠
      Quotient.mk _ (heckeRho μ hμ) := fun h ↦ hz
    ((normalizedDerivOfComplex_heckeHauptmodul_eq_zero_iff hμ z).mpr (Or.inr h))
  have hj_ne : heckeHauptmodul μ hμ z ≠ 0 := by
    simpa [heckeHauptmodul_eq_zero_iff hμ] using horb_nRho
  have hj1_ne : heckeHauptmodul μ hμ z - 1 ≠ 0 := by
    rw [sub_ne_zero]
    simpa [heckeHauptmodul_eq_one_iff hμ] using horb_nI
  have han : AnalyticAt ℂ (heckeEisenstein2Raw μ hμ ∘ UpperHalfPlane.ofComplex) (z : ℂ) := by
    have hdj0 : (Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) ∘
        UpperHalfPlane.ofComplex) (z : ℂ) ≠ 0 := by
      simpa [UpperHalfPlane.ofComplex_apply] using hz
    have hj0 : (heckeHauptmodul μ hμ ∘ UpperHalfPlane.ofComplex) (z : ℂ) ≠ 0 := by
      simpa [UpperHalfPlane.ofComplex_apply] using hj_ne
    have hj1 : ((heckeHauptmodul μ hμ ∘ UpperHalfPlane.ofComplex) (z : ℂ) - 1) ≠ 0 := by
      simpa [UpperHalfPlane.ofComplex_apply] using hj1_ne
    dsimp only [Function.comp_def, heckeEisenstein2Raw]
    exact ((analyticAt_const.mul (hddj_an.div hdj_an hdj0)).sub
      (analyticAt_const.mul (hdj_an.div hj_an hj0))).sub
      (analyticAt_const.mul (hdj_an.div (hj_an.sub analyticAt_const) hj1))
  rw [heckeEisenstein2, limUnder_eq_self_of_analytic han]
  rfl

/-- `heckeEisenstein2 μ hμ` is holomorphic on `ℍ`. -/
theorem heckeEisenstein2_mdifferentiable (μ : ℕ) (hμ : 3 ≤ μ) :
    MDiff (heckeEisenstein2 μ hμ) :=
  (mdifferentiable_limUnder_of_local_analytic (heckeEisenstein2Raw_has_removable hμ)).const_smul _

/-- Weight-`2` transformation cocycle of `heckeEisenstein2 μ hμ` under every element
`γ ∈ heckeSLGroup μ`. -/
theorem heckeEisenstein2_slash_heckeSLGroup {μ : ℕ} (hμ : 3 ≤ μ) {γ : SL(2, ℝ)}
    (hγ : γ ∈ heckeSLGroup μ) :
    heckeEisenstein2 μ hμ ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ =
      heckeEisenstein2 μ hμ +
        (2 * Real.pi * Complex.I * heckeEisenstein2Anomaly μ) •
          Derivative.slashConnection (Matrix.SpecialLinearGroup.mapGL ℝ γ) := by
  have hE_md : MDiff (heckeEisenstein2 μ hμ) := heckeEisenstein2_mdifferentiable μ hμ
  have hconn_md : MDiff (Derivative.slashConnection (Matrix.SpecialLinearGroup.mapGL ℝ γ)) :=
    Derivative.slashConnection_mdifferentiable _
  refine eq_of_frequently_atImInfty (hE_md.slash (2 : ℤ) _)
    (hE_md.add (hconn_md.const_smul _)) ?_
  obtain ⟨hDJ_ne, -⟩ := isBoundedAtImInfty_heckeHauptmodul_div_deriv hμ
  filter_upwards [hDJ_ne] with z hz
  set J := heckeHauptmodul μ hμ
  set dJ := Derivative.normalizedDerivOfComplex J
  set ddJ := Derivative.normalizedDerivOfComplex dJ
  set den := UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z
  set Λ := Derivative.slashConnection (Matrix.SpecialLinearGroup.mapGL ℝ γ) z
  have hdet : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ γ).det.val := by simp
  have hdet1 : (Matrix.SpecialLinearGroup.mapGL ℝ γ).det.val = 1 := by simp
  have hden_ne : den ≠ 0 := UpperHalfPlane.denom_ne_zero _ z
  have hsmul : Matrix.SpecialLinearGroup.mapGL ℝ γ • z = γ • z := rfl
  have hDJ_slash := congrFun (normalizedDerivOfComplex_heckeHauptmodul_slash_two hμ hγ) z
  rw [ModularForm.slash_apply, UpperHalfPlane.σ, ite_eq_left hdet, hsmul] at hDJ_slash
  simp only [ContinuousAlgEquiv.refl_apply, hdet1, abs_one, Complex.ofReal_one, Int.reduceSub,
    zpow_one, mul_one] at hDJ_slash
  have hDJ_γ_ne : dJ (γ • z) ≠ 0 := by
    intro h0
    change dJ (γ • z) * den ^ (-2 : ℤ) = dJ z at hDJ_slash
    rw [h0, zero_mul] at hDJ_slash
    exact hz hDJ_slash.symm
  have hDJ_val : dJ (γ • z) = dJ z * den ^ (2 : ℤ) := by
    have this : dJ (γ • z) * (den * den)⁻¹ = dJ z := by
      simpa only [zpow_neg, zpow_two] using hDJ_slash
    rw [← this, zpow_two]
    field_simp [hden_ne]
  have hDDJ_bol := congrFun (Derivative.normalizedDerivOfComplex_slash_eq_slashConnection (k := 2)
    (Derivative.normalizedDerivOfComplex_mdifferentiable (heckeHauptmodul_mdifferentiable μ hμ))
    (by simp : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ γ).val.det)) z
  rw [normalizedDerivOfComplex_heckeHauptmodul_slash_two hμ hγ] at hDDJ_bol
  have hDDJ_slash : ddJ (γ • z) * den ^ (-4 : ℤ) = ddJ z + 2 * Λ * dJ z := by
    have hdet1c : ((Matrix.SpecialLinearGroup.mapGL ℝ γ).val.det : ℂ) = 1 := by simp
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, hdet1c, inv_one, one_mul,
      Int.cast_ofNat] at hDDJ_bol
    have hsl4 : (ddJ ∣[(2 + 2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ) z =
        ddJ (γ • z) * den ^ (-4 : ℤ) := by
      rw [ModularForm.slash_apply, UpperHalfPlane.σ, ite_eq_left hdet, hsmul]
      simp [den]
    rw [← hsl4]
    linear_combination -hDDJ_bol
  have hpow_mul : den ^ (2 : ℤ) * den ^ (-2 : ℤ) = 1 := by
    rw [← zpow_add₀ hden_ne, add_neg_cancel, zpow_zero]
  have hterm1 : ddJ (γ • z) / dJ (γ • z) * den ^ (-2 : ℤ) = ddJ z / dJ z + 2 * Λ := by
    have hpow4 : den ^ (-4 : ℤ) = den ^ (-2 : ℤ) * (den ^ (2 : ℤ))⁻¹ := by
      rw [← zpow_neg, ← zpow_add₀ hden_ne]
      norm_num
    rw [hDJ_val]
    calc ddJ (γ • z) / (dJ z * den ^ (2 : ℤ)) * den ^ (-2 : ℤ)
        = (ddJ (γ • z) * den ^ (-4 : ℤ)) / dJ z := by
          rw [hpow4, zpow_two]
          field_simp [hden_ne]
      _ = _ := by rw [hDDJ_slash]; field_simp [hz]
  have hterm2 : dJ (γ • z) / J (γ • z) * den ^ (-2 : ℤ) = dJ z / J z := by
    rw [show J (γ • z) = J z from heckeHauptmodul_smul_sl hμ hγ z,
      hDJ_val, div_mul_eq_mul_div, mul_assoc, hpow_mul, mul_one]
  have hterm3 : dJ (γ • z) / (J (γ • z) - 1) * den ^ (-2 : ℤ) = dJ z / (J z - 1) := by
    rw [show J (γ • z) = J z from heckeHauptmodul_smul_sl hμ hγ z,
      hDJ_val, div_mul_eq_mul_div, mul_assoc, hpow_mul, mul_one]
  rw [ModularForm.slash_apply, UpperHalfPlane.σ, ite_eq_left hdet, hsmul]
  simp only [ContinuousAlgEquiv.refl_apply, hdet1, abs_one, Complex.ofReal_one, Int.reduceSub,
    zpow_one, mul_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [heckeEisenstein2_eq_of_normalizedDerivOfComplex_ne_zero hμ hDJ_γ_ne,
    heckeEisenstein2_eq_of_normalizedDerivOfComplex_ne_zero hμ hz]
  have hraw_slash :
      (2 * (μ : ℂ) * (ddJ (γ • z) / dJ (γ • z)) -
        (2 * (μ : ℂ) - 2) * (dJ (γ • z) / J (γ • z)) -
        (μ : ℂ) * (dJ (γ • z) / (J (γ • z) - 1))) * den ^ (-2 : ℤ) =
      2 * (μ : ℂ) * (ddJ z / dJ z) - (2 * (μ : ℂ) - 2) * (dJ z / J z) -
        (μ : ℂ) * (dJ z / (J z - 1)) + 4 * (μ : ℂ) * Λ := by
    simp only [sub_mul, mul_assoc]
    rw [hterm1, hterm2, hterm3]
    ring
  rw [mul_assoc ((PaperLib.UpperHalfPlane.heckeWidth μ : ℂ) / ((μ : ℂ) - 2)), hraw_slash,
    mul_add]
  congr 1
  have hμ2 : (μ : ℂ) - 2 ≠ 0 := sub_ne_zero.mpr (mod_cast (by omega : μ ≠ 2))
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [heckeEisenstein2Anomaly_def]
  field_simp [hμ2, hpi, Complex.I_ne_zero]
  rw [Complex.I_sq]
  ring

/-- `heckeEisenstein2 μ hμ` is invariant under `heckeTMatrix μ`. -/
@[simp]
theorem heckeEisenstein2_heckeTMatrix (μ : ℕ) (hμ : 3 ≤ μ) (z : ℍ) :
    heckeEisenstein2 μ hμ (heckeTMatrix μ • z) = heckeEisenstein2 μ hμ z := by
  have hT := congrFun (heckeEisenstein2_slash_heckeSLGroup hμ (heckeTMatrix_mem_heckeSLGroup μ)) z
  have hconn : Derivative.slashConnection
      (Matrix.SpecialLinearGroup.mapGL ℝ (heckeTMatrix μ)) z = 0 := by
    rw [Derivative.slashConnection_apply]
    have h10 : ((Matrix.SpecialLinearGroup.mapGL ℝ (heckeTMatrix μ)) 1 0 : ℝ) = 0 := by
      change ((heckeTMatrix μ).map (algebraMap ℝ ℝ)) 1 0 = 0
      simp
    simp [h10]
  have hdet : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ (heckeTMatrix μ)).det.val := by simp
  have hdet1 : (Matrix.SpecialLinearGroup.mapGL ℝ (heckeTMatrix μ)).det.val = 1 := by simp
  have hden : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ (heckeTMatrix μ)) z = 1 := by
    simp [UpperHalfPlane.denom]
  have hsmul : Matrix.SpecialLinearGroup.mapGL ℝ (heckeTMatrix μ) • z = heckeTMatrix μ • z := rfl
  rw [ModularForm.slash_apply, UpperHalfPlane.σ, ite_eq_left hdet, hsmul, hden, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, hconn] at hT
  simpa [hdet1] using hT

/-- `heckeEisenstein2 μ hμ` is weight-`2` slash-invariant under `mapGL ℝ (heckeTMatrix μ)`. -/
@[simp]
theorem slash_mapGL_heckeTMatrix_heckeEisenstein2 (μ : ℕ) (hμ : 3 ≤ μ) :
    heckeEisenstein2 μ hμ ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ (heckeTMatrix μ) =
      heckeEisenstein2 μ hμ := by
  rw [slash_mapGL_heckeTMatrix_eq_iff]
  exact heckeEisenstein2_heckeTMatrix μ hμ

/-- Weight-`2` inversion law for `heckeEisenstein2 μ hμ` under `heckeSMatrix`:
`(E_{2,μ} ∣[2] mapGL ℝ S) z = E_{2,μ} z + C_{2,μ} / z`. -/
theorem slash_mapGL_heckeSMatrix_heckeEisenstein2 (μ : ℕ) (hμ : 3 ≤ μ) (z : ℍ) :
    (heckeEisenstein2 μ hμ ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ heckeSMatrix) z =
      heckeEisenstein2 μ hμ z + heckeEisenstein2Anomaly μ / (z : ℂ) := by
  have hS := congrFun (heckeEisenstein2_slash_heckeSLGroup hμ (heckeSMatrix_mem_heckeSLGroup μ)) z
  have hconn : Derivative.slashConnection
      (Matrix.SpecialLinearGroup.mapGL ℝ heckeSMatrix) z =
      (2 * Real.pi * Complex.I)⁻¹ * (1 / (z : ℂ)) := by
    rw [Derivative.slashConnection_apply]
    have h10 : ((Matrix.SpecialLinearGroup.mapGL ℝ heckeSMatrix) 1 0 : ℝ) = 1 := by
      change (heckeSMatrix.map (algebraMap ℝ ℝ)) 1 0 = 1
      simp
    have hden : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ heckeSMatrix) z =
        (z : ℂ) := by
      simp [UpperHalfPlane.denom]
    rw [h10, Complex.ofReal_one, hden]
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hconn] at hS
  rw [hS]
  field_simp [h2piI, UpperHalfPlane.ne_zero z]

/-- Pointwise `S`-transformation law `E_{2,μ}(-1 / z) / z^2 = E_{2,μ}(z) + C_{2,μ} / z`. -/
theorem heckeEisenstein2_S_smul (μ : ℕ) (hμ : 3 ≤ μ) (z : ℍ) :
    heckeEisenstein2 μ hμ (heckeSMatrix • z) / (z : ℂ) ^ 2 =
      heckeEisenstein2 μ hμ z + heckeEisenstein2Anomaly μ / (z : ℂ) := by
  have hS := slash_mapGL_heckeSMatrix_heckeEisenstein2 μ hμ z
  have hdet : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ heckeSMatrix).det.val := by simp
  have hsmul : Matrix.SpecialLinearGroup.mapGL ℝ heckeSMatrix • z = heckeSMatrix • z := rfl
  have hden : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ heckeSMatrix) z =
      (z : ℂ) := by
    simp [UpperHalfPlane.denom]
  have hdet1 : (Matrix.SpecialLinearGroup.mapGL ℝ heckeSMatrix).det.val = 1 := by simp
  rw [ModularForm.slash_apply, UpperHalfPlane.σ, ite_eq_left hdet, hsmul, hden] at hS
  simp only [ContinuousAlgEquiv.refl_apply, hdet1, abs_one, Complex.ofReal_one,
    Int.reduceSub, zpow_one, mul_one, zpow_neg] at hS
  rwa [← div_eq_mul_inv] at hS

private theorem tendsto_qParam_mul_deriv_of_cusp_expansion {ϖ : ℝ} (hϖ : 0 < ϖ)
    {f : ℍ → ℂ} {k : ℂ → ℂ} (hk_an : AnalyticAt ℂ k 0)
    (heq : ∀ᶠ z : ℍ in atImInfty,
      f z = (Function.Periodic.qParam ϖ (z : ℂ))⁻¹ *
        k (Function.Periodic.qParam ϖ (z : ℂ))) :
    let m : ℂ → ℂ := fun q ↦ (deriv k q * q - k q) / (ϖ : ℂ)
    AnalyticAt ℂ m 0 ∧ m 0 = -k 0 / (ϖ : ℂ) ∧
      ∀ᶠ z : ℍ in atImInfty,
        Derivative.normalizedDerivOfComplex f z =
          (Function.Periodic.qParam ϖ (z : ℂ))⁻¹ *
            m (Function.Periodic.qParam ϖ (z : ℂ)) := by
  intro m
  have hm_an : AnalyticAt ℂ m 0 := ((hk_an.deriv.mul analyticAt_id).sub hk_an).div_const
  have hm0 : m 0 = -k 0 / (ϖ : ℂ) := by simp [m]
  refine ⟨hm_an, hm0, ?_⟩
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp heq
  obtain ⟨U, hU_sub, hUo, h0U⟩ := eventually_nhds_iff.mp hk_an.eventually_analyticAt
  let qLim : Tendsto (fun z : ℍ ↦ Function.Periodic.qParam ϖ (z : ℂ)) atImInfty (𝓝[≠] 0) :=
    TauCeti.UpperHalfPlane.tendsto_qParam_atImInfty hϖ
  have hU_ev : ∀ᶠ z : ℍ in atImInfty, Function.Periodic.qParam ϖ (z : ℂ) ∈ U :=
    (qLim.mono_right nhdsWithin_le_nhds).eventually (hUo.mem_nhds h0U)
  obtain ⟨B, hB⟩ := (UpperHalfPlane.atImInfty_mem _).mp hU_ev
  refine (UpperHalfPlane.atImInfty_mem _).mpr ⟨max A B + 1, fun z hz ↦ ?_⟩
  dsimp only [Set.mem_ofPred_eq]
  set q : ℂ := Function.Periodic.qParam ϖ (z : ℂ)
  have hq_ne : q ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hnhd_w : {w : ℂ | max A B < w.im} ∈ 𝓝 (z : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds
      (by simpa using (by linarith : max A B < z.im))
  have hloc : (f ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (z : ℂ)]
      fun w ↦ (Function.Periodic.qParam ϖ w)⁻¹ * k (Function.Periodic.qParam ϖ w) := by
    filter_upwards [hnhd_w, isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hwim hwpos
    have hw_coe : ((UpperHalfPlane.ofComplex w : ℍ) : ℂ) = w :=
      congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hwpos)
    have himA : A ≤ (UpperHalfPlane.ofComplex w).im := by
      rw [← UpperHalfPlane.coe_im, hw_coe]
      exact (le_max_left A B).trans (le_of_lt hwim)
    have hfz := hA _ himA
    simpa [Function.comp_apply, hw_coe] using hfz
  have hk_at : AnalyticAt ℂ k q := hU_sub q (hB z ((le_max_right A B).trans (by linarith)))
  have hq_deriv : HasDerivAt (Function.Periodic.qParam ϖ)
      (q * (2 * Real.pi * Complex.I / ϖ)) (z : ℂ) :=
    TauCeti.Periodic.hasDerivAt_qParam ϖ (z : ℂ)
  have hd_inv : HasDerivAt (fun w ↦ (Function.Periodic.qParam ϖ w)⁻¹)
      (-((q ^ 2)⁻¹) * (q * (2 * Real.pi * Complex.I / ϖ))) (z : ℂ) :=
    (hasDerivAt_inv hq_ne).comp (z : ℂ) hq_deriv
  have hd_k : HasDerivAt (fun w ↦ k (Function.Periodic.qParam ϖ w))
      (deriv k q * (q * (2 * Real.pi * Complex.I / ϖ))) (z : ℂ) :=
    hk_at.differentiableAt.hasDerivAt.comp (z : ℂ) hq_deriv
  have hd_prod := hd_inv.mul hd_k
  have hd_f := (hd_prod.congr_of_eventuallyEq hloc).deriv
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hϖc : (ϖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϖ.ne'
  simp only [Derivative.normalizedDerivOfComplex]
  rw [hd_f]
  simp only [m]
  change _ = q⁻¹ * ((deriv k q * q - k q) / (ϖ : ℂ))
  dsimp only [q]
  field_simp [Function.Periodic.qParam_ne_zero _, h2piI, hϖc]
  ring

private theorem tendsto_qParam_mul_normalizedDerivOfComplex_sq_heckeHauptmodul_atImInfty
    (μ : ℕ) (hμ : 3 ≤ μ) :
    Tendsto
      (fun z : ℍ ↦ Function.Periodic.qParam (PaperLib.UpperHalfPlane.heckeWidth μ) (z : ℂ) *
        Derivative.normalizedDerivOfComplex
          (Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ)) z)
      atImInfty
      (𝓝 (heckeHauptmodulCuspLead μ hμ / (PaperLib.UpperHalfPlane.heckeWidth μ : ℂ) ^ 2)) := by
  set ϖ : ℝ := PaperLib.UpperHalfPlane.heckeWidth μ
  have hϖ : 0 < ϖ := PaperLib.UpperHalfPlane.heckeWidth_pos hμ
  have hϖc : (ϖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϖ.ne'
  let cdat := heckeCuspDatumInfty μ hμ
  have hm := meromorphicAt_cuspExtension_heckeHauptmodul μ hμ
  have hord := meromorphicOrderAt_cuspExtension_heckeHauptmodul μ hμ
  obtain ⟨k, hk_an, -, hce_eq⟩ := (_root_.meromorphicOrderAt_eq_int_iff hm).mp hord
  have hq_lim := TauCeti.UpperHalfPlane.tendsto_qParam_atImInfty hϖ
  have hJ_eq : ∀ᶠ z : ℍ in atImInfty,
      heckeHauptmodul μ hμ z =
        (Function.Periodic.qParam ϖ (z : ℂ))⁻¹ * k (Function.Periodic.qParam ϖ (z : ℂ)) := by
    filter_upwards [hq_lim.eventually hce_eq] with z hz
    have hc : cuspExtension cdat (heckeHauptmodul μ hμ) (Function.Periodic.qParam ϖ (z : ℂ)) =
        heckeHauptmodul μ hμ z := by
      have hcoord := cuspExtension_coordinate cdat (heckeHauptmodul μ hμ)
        (fun g w ↦ heckeHauptmodul_smul_psl hμ g.1 w) z
      simpa [cdat, coordinate_apply, heckeCuspDatumInfty_scaling,
        heckeCuspDatumInfty_width, ϖ] using hcoord
    rw [← hc]
    simpa [sub_zero, zpow_neg_one, smul_eq_mul] using hz
  have hk_lead : k 0 = heckeHauptmodulCuspLead μ hμ := by
    have ht1 : Tendsto
        (fun z : ℍ ↦ Function.Periodic.qParam ϖ (z : ℂ) * heckeHauptmodul μ hμ z)
        atImInfty (𝓝 (k 0)) := by
      refine ((hk_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp hq_lim).congr' ?_
      filter_upwards [hJ_eq] with z hz
      have hq0 : Function.Periodic.qParam ϖ (z : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
      simp only [Function.comp_apply]
      rw [hz, ← mul_assoc, mul_inv_cancel₀ hq0, one_mul]
    exact tendsto_nhds_unique ht1 (tendsto_qParam_mul_heckeHauptmodul_atImInfty μ hμ)
  obtain ⟨hm₁_an, -, hDJ_eq⟩ := tendsto_qParam_mul_deriv_of_cusp_expansion hϖ hk_an hJ_eq
  obtain ⟨hm₂_an, hm₂0, hDDJ_eq⟩ := tendsto_qParam_mul_deriv_of_cusp_expansion hϖ hm₁_an hDJ_eq
  let m₂ : ℂ → ℂ := fun q ↦
    (deriv (fun q ↦ (deriv k q * q - k q) / (ϖ : ℂ)) q * q -
      (deriv k q * q - k q) / (ϖ : ℂ)) / (ϖ : ℂ)
  have hm₂_val : m₂ 0 = heckeHauptmodulCuspLead μ hμ / (ϖ : ℂ) ^ 2 := by
    have h0 : m₂ 0 = -((deriv k 0 * 0 - k 0) / (ϖ : ℂ)) / (ϖ : ℂ) := hm₂0
    rw [h0, mul_zero, zero_sub, hk_lead]
    field_simp [hϖc]
  have hq_nhds : Tendsto (fun z : ℍ ↦ Function.Periodic.qParam ϖ (z : ℂ)) atImInfty (𝓝 0) :=
    hq_lim.mono_right nhdsWithin_le_nhds
  have hlim_m₂ : Tendsto (fun z : ℍ ↦ m₂ (Function.Periodic.qParam ϖ (z : ℂ)))
      atImInfty (𝓝 (heckeHauptmodulCuspLead μ hμ / (ϖ : ℂ) ^ 2)) := by
    have ht : Tendsto (fun z : ℍ ↦ m₂ (Function.Periodic.qParam ϖ (z : ℂ)))
        atImInfty (𝓝 (m₂ 0)) := hm₂_an.continuousAt.tendsto.comp hq_nhds
    rwa [hm₂_val] at ht
  refine hlim_m₂.congr' ?_
  filter_upwards [hDDJ_eq] with z hz
  have hq0 : Function.Periodic.qParam ϖ (z : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
  change _ = _ * m₂ (Function.Periodic.qParam ϖ (z : ℂ)) at hz
  rw [hz, ← mul_assoc, mul_inv_cancel₀ hq0, one_mul]

/-- As `Im z → +∞`, `heckeEisenstein2 μ hμ z` converges to `1`. -/
theorem tendsto_heckeEisenstein2_atImInfty (μ : ℕ) (hμ : 3 ≤ μ) :
    Tendsto (heckeEisenstein2 μ hμ) atImInfty (𝓝 1) := by
  set ϖ : ℝ := PaperLib.UpperHalfPlane.heckeWidth μ
  set cJ : ℂ := heckeHauptmodulCuspLead μ hμ
  have hϖ_pos : 0 < ϖ := PaperLib.UpperHalfPlane.heckeWidth_pos hμ
  have hϖc : (ϖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϖ_pos.ne'
  have hcJ : cJ ≠ 0 := heckeHauptmodulCuspLead_ne_zero μ hμ
  have hμ2 : (μ : ℂ) - 2 ≠ 0 := sub_ne_zero.mpr (mod_cast (by omega : μ ≠ 2))
  obtain ⟨hDJ_ne, -⟩ := isBoundedAtImInfty_heckeHauptmodul_div_deriv hμ
  have hlimJ := tendsto_qParam_mul_heckeHauptmodul_atImInfty μ hμ
  have hlimDJ := tendsto_qParam_mul_normalizedDerivOfComplex_heckeHauptmodul_atImInfty μ hμ
  have hlimDDJ := tendsto_qParam_mul_normalizedDerivOfComplex_sq_heckeHauptmodul_atImInfty μ hμ
  have hlim_q : Tendsto (fun z : ℍ ↦ Function.Periodic.qParam ϖ (z : ℂ)) atImInfty (𝓝 0) :=
    (TauCeti.UpperHalfPlane.tendsto_qParam_atImInfty hϖ_pos).mono_right nhdsWithin_le_nhds
  have ht1 : Tendsto (fun z : ℍ ↦
      Derivative.normalizedDerivOfComplex
          (Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ)) z /
        Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) z)
      atImInfty (𝓝 (-1 / (ϖ : ℂ))) := by
    have hdiv := hlimDDJ.div hlimDJ (div_ne_zero (neg_ne_zero.mpr hcJ) hϖc)
    rw [show (cJ / (ϖ : ℂ) ^ 2) / (-cJ / (ϖ : ℂ)) = -1 / (ϖ : ℂ) by field_simp [hcJ, hϖc]]
      at hdiv
    refine hdiv.congr fun z ↦ ?_
    dsimp only [Pi.div_apply]
    exact mul_div_mul_left _ _ (Function.Periodic.qParam_ne_zero _)
  have ht2 : Tendsto (fun z : ℍ ↦
      Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) z / heckeHauptmodul μ hμ z)
      atImInfty (𝓝 (-1 / (ϖ : ℂ))) := by
    have hdiv := hlimDJ.div hlimJ hcJ
    rw [show (-cJ / (ϖ : ℂ)) / cJ = -1 / (ϖ : ℂ) by field_simp [hcJ, hϖc]] at hdiv
    refine hdiv.congr fun z ↦ ?_
    dsimp only [Pi.div_apply]
    exact mul_div_mul_left _ _ (Function.Periodic.qParam_ne_zero _)
  have ht3 : Tendsto (fun z : ℍ ↦
      Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) z /
        (heckeHauptmodul μ hμ z - 1))
      atImInfty (𝓝 (-1 / (ϖ : ℂ))) := by
    have hsub : Tendsto (fun z : ℍ ↦
        Function.Periodic.qParam (PaperLib.UpperHalfPlane.heckeWidth μ) (z : ℂ) *
            heckeHauptmodul μ hμ z -
          Function.Periodic.qParam (PaperLib.UpperHalfPlane.heckeWidth μ) (z : ℂ))
        atImInfty (𝓝 cJ) := by
      simpa using hlimJ.sub hlim_q
    have hdiv := hlimDJ.div hsub hcJ
    rw [show (-cJ / (ϖ : ℂ)) / cJ = -1 / (ϖ : ℂ) by field_simp [hcJ, hϖc]] at hdiv
    refine hdiv.congr fun z ↦ ?_
    dsimp only [Pi.div_apply]
    rw [show Function.Periodic.qParam (PaperLib.UpperHalfPlane.heckeWidth μ) (z : ℂ) *
          heckeHauptmodul μ hμ z -
        Function.Periodic.qParam (PaperLib.UpperHalfPlane.heckeWidth μ) (z : ℂ) =
        Function.Periodic.qParam (PaperLib.UpperHalfPlane.heckeWidth μ) (z : ℂ) *
          (heckeHauptmodul μ hμ z - 1) by ring]
    exact mul_div_mul_left _ _ (Function.Periodic.qParam_ne_zero _)
  have hraw_lim : Tendsto (heckeEisenstein2Raw μ hμ) atImInfty
      (𝓝 (((ϖ : ℂ) / ((μ : ℂ) - 2))⁻¹)) := by
    have hcomb := (((tendsto_const_nhds (x := 2 * (μ : ℂ))).mul ht1).sub
        ((tendsto_const_nhds (x := 2 * (μ : ℂ) - 2)).mul ht2)).sub
      ((tendsto_const_nhds (x := (μ : ℂ))).mul ht3)
    rw [show (2 * (μ : ℂ) * (-1 / (ϖ : ℂ)) - (2 * (μ : ℂ) - 2) * (-1 / (ϖ : ℂ)) -
        (μ : ℂ) * (-1 / (ϖ : ℂ))) = ((ϖ : ℂ) / ((μ : ℂ) - 2))⁻¹ by
      field_simp [hϖc, hμ2]; ring] at hcomb
    exact hcomb
  have hscaled : Tendsto (fun z : ℍ ↦
      ((ϖ : ℂ) / ((μ : ℂ) - 2)) * heckeEisenstein2Raw μ hμ z) atImInfty (𝓝 1) := by
    have hmul := (tendsto_const_nhds (x := (ϖ : ℂ) / ((μ : ℂ) - 2))).mul hraw_lim
    rwa [mul_inv_cancel₀ (div_ne_zero hϖc hμ2)] at hmul
  refine hscaled.congr' ?_
  filter_upwards [hDJ_ne] with z hz
  exact (heckeEisenstein2_eq_of_normalizedDerivOfComplex_ne_zero hμ hz).symm

/-- `heckeEisenstein2 μ hμ` is bounded at `i∞`. -/
theorem isBoundedAtImInfty_heckeEisenstein2 (μ : ℕ) (hμ : 3 ≤ μ) :
    IsBoundedAtImInfty (heckeEisenstein2 μ hμ) := by
  have hdist : ∀ᶠ z : ℍ in atImInfty, dist (heckeEisenstein2 μ hμ z) 1 < 1 :=
    Metric.tendsto_nhds.mp (tendsto_heckeEisenstein2_atImInfty μ hμ) 1 one_pos
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp hdist
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  refine ⟨2, A, fun z hz ↦ ?_⟩
  have hd : ‖heckeEisenstein2 μ hμ z - 1‖ < 1 := by simpa [dist_eq_norm] using hA z hz
  have htri : ‖heckeEisenstein2 μ hμ z‖ ≤ ‖heckeEisenstein2 μ hμ z - 1‖ + ‖(1 : ℂ)‖ :=
    norm_le_norm_sub_add _ _
  linarith [norm_one (α := ℂ) ▸ htri]

/-- **Uniqueness of `E_{2,μ}`**: any holomorphic `T_μ`-invariant function `f : ℍ → ℂ` (`3 ≤ μ`)
bounded at `i∞` with weight-`2` `S`-anomaly `(f ∣[2] mapGL ℝ S) z = f z + C / z` equals
`a₀ • heckeEisenstein2 μ hμ`, where `a₀ = lim_{i∞} f` and `C = a₀ * C_{2,μ}`. -/
theorem heckeEisenstein2_unique {μ : ℕ} (hμ : 3 ≤ μ) {f : ℍ → ℂ} {C a₀ : ℂ} (hf : MDiff f)
    (hT : ∀ z : ℍ, f (heckeTMatrix μ • z) = f z)
    (hS : ∀ z : ℍ,
      (f ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ heckeSMatrix) z = f z + C / (z : ℂ))
    (hbdd : IsBoundedAtImInfty f)
    (hlim : Tendsto f atImInfty (𝓝 a₀)) :
    f = a₀ • heckeEisenstein2 μ hμ ∧ C = a₀ * heckeEisenstein2Anomaly μ := by
  have hC : C = a₀ * heckeEisenstein2Anomaly μ := by
    have hanom := hecke_weightTwo_anomaly_eq hμ hf hT hS hlim
    rw [hanom, heckeEisenstein2Anomaly_def]
    ring
  refine ⟨?_, hC⟩
  let g : ℍ → ℂ := f - a₀ • heckeEisenstein2 μ hμ
  have hg_md : MDiff g := hf.sub ((heckeEisenstein2_mdifferentiable μ hμ).const_smul a₀)
  have hgT : g ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ (heckeTMatrix μ) = g := by
    rw [slash_mapGL_heckeTMatrix_eq_iff]
    intro z
    simp only [g, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hT z,
      heckeEisenstein2_heckeTMatrix μ hμ z]
  have hgS : g ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ heckeSMatrix = g := by
    ext z
    have hdet : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ heckeSMatrix).det.val := by simp
    rw [SlashAction.sub_slash, ModularForm.smul_slash, UpperHalfPlane.σ, ite_eq_left hdet,
      ContinuousAlgEquiv.refl_apply, Pi.sub_apply, Pi.smul_apply, hS z,
      slash_mapGL_heckeSMatrix_heckeEisenstein2 μ hμ z, hC]
    simp only [g, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hg_bdd : IsBoundedAtImInfty g :=
    hbdd.sub ((isBoundedAtImInfty_heckeEisenstein2 μ hμ).const_smul_left a₀)
  let M : ModularForm (heckeGLGroup μ) 2 := mkOfHeckeGenerators hμ hg_md hgT hgS hg_bdd
  have hM0 : M = 0 := modularForm_heckeGLGroup_two_eq_zero hμ M
  ext z
  have hz : M z = 0 := congrArg (fun φ : ModularForm (heckeGLGroup μ) 2 ↦ φ z) hM0
  rw [mkOfHeckeGenerators_apply] at hz
  change f z - a₀ * heckeEisenstein2 μ hμ z = 0 at hz
  exact sub_eq_zero.mp hz

/-- At `μ = 3`, `heckeEisenstein2 3 le_rfl` agrees identically with `EisensteinSeries.E2`. -/
theorem heckeEisenstein2_three :
    heckeEisenstein2 3 le_rfl = EisensteinSeries.E2 := by
  have hT : ∀ z : ℍ, EisensteinSeries.E2 (heckeTMatrix 3 • z) = EisensteinSeries.E2 z := by
    intro z
    rw [heckeTMatrix_three]
    change EisensteinSeries.E2 (_root_.ModularGroup.T • z) = EisensteinSeries.E2 z
    exact EisensteinSeries.E2_T_smul z
  have hS : ∀ z : ℍ,
      (EisensteinSeries.E2 ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ heckeSMatrix) z =
        EisensteinSeries.E2 z + heckeEisenstein2Anomaly 3 / (z : ℂ) := by
    intro z
    have hE2 := congrFun (EisensteinSeries.E2_slash_action _root_.ModularGroup.S) z
    have hmap : Matrix.SpecialLinearGroup.mapGL ℝ heckeSMatrix =
        (_root_.ModularGroup.S : GL (Fin 2) ℝ) := by
      ext i j
      rw [heckeSMatrix_def]
      simp
    rw [hmap]
    change (EisensteinSeries.E2 ∣[(2 : ℤ)] _root_.ModularGroup.S) z = _
    rw [hE2]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, EisensteinSeries.D2_S,
      heckeEisenstein2Anomaly_three, riemannZeta_two]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi, Complex.I_ne_zero, UpperHalfPlane.ne_zero z]
    ring
  have huniq := (heckeEisenstein2_unique (μ := 3) le_rfl E2_mdifferentiable hT hS
    EisensteinSeries.isBoundedAtImInfty_E2 EisensteinSeries.tendsto_E2_atImInfty).1
  simpa using huniq.symm

/-- For every `3 ≤ μ`, `heckeEisenstein2 μ hμ` is not weight-`2` slash-invariant under
`heckeSMatrix`. -/
theorem heckeEisenstein2_not_modularForm (μ : ℕ) (hμ : 3 ≤ μ) :
    heckeEisenstein2 μ hμ ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ heckeSMatrix ≠
      heckeEisenstein2 μ hμ := by
  intro h
  have hS := congrFun h UpperHalfPlane.I
  rw [slash_mapGL_heckeSMatrix_heckeEisenstein2 μ hμ UpperHalfPlane.I] at hS
  rcases div_eq_zero_iff.mp (add_eq_left.mp hS) with hC | hI
  · exact heckeEisenstein2Anomaly_ne_zero hμ hC
  · exact UpperHalfPlane.ne_zero UpperHalfPlane.I hI

end PaperLib.ModularForm

end
