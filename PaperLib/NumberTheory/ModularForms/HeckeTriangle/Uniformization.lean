/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.RiemannUniformization
public import PaperLib.NumberTheory.ModularForms.HeckeTriangle.Automorphic
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Meromorphic
public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Meromorphic.NormalForm
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Conj
import TauCeti.Analysis.Complex.Fuchsian.Compactification.OrbifoldDefect
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere
import TauCeti.Analysis.Complex.Periodic
import TauCeti.Analysis.Complex.RiemannSurface.IdentityTheorem
import TauCeti.Analysis.Complex.RiemannSurface.OpenMapping
import TauCeti.Analysis.Complex.RiemannSurface.SphereMap
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Covering.Convex

/-!
# Uniformization and Hauptmodul of Hecke Triangle Quotients

This module establishes the Riemann-sphere uniformization of the compactified Hecke triangle
quotient $X_\mu = (\overline{G}_\mu \backslash \mathbb{H}) \cup \{[\infty]\}$ for every integer
$\mu \ge 3$, and constructs the canonical normalized Hauptmodul $J_\mu : \mathbb{H} \to \mathbb{C}$.

Specifically, we prove:
1. $X_\mu$ is covering-simply-connected (`TopologicalSpace.IsSimplyConnectedSpace`), by lifting the
   quotient map from the contractible upper half-plane $\mathbb{H}$ and the $q_\mu$-disc at the
   cusp through any connected covering of $X_\mu$.
2. A general Liouville theorem on compact connected Riemann surfaces: every global holomorphic
   function $X \to \mathbb{C}$ on a compact connected $1$-manifold over $\mathbb{C}$ is constant.
3. Three-point rigidity and canonical uniformization: $X_\mu$ admits a unique biholomorphism
   `PaperLib.ModularForm.heckeUniformizationEquiv` to `OnePoint ℂ` carrying
   $([\rho_\mu], [i], [\infty])$ to $(0, 1, \infty)$.
4. The normalized Hauptmodul `PaperLib.ModularForm.heckeHauptmodul` $J_\mu(z)$: its
   $\overline{G}_\mu$- and $G_\mu$-invariance, holomorphy, elliptic values $J_\mu(\rho_\mu) = 0$
   and $J_\mu(i) = 1$, orbit separation, surjectivity onto $\mathbb{C}$, exact interior vanishing
   orders of $J_\mu - J_\mu(z)$ and $D J_\mu$, simple pole at $i\infty$ with nonzero leading
   coefficient $c_\mu$, cusp asymptotics $q_\mu J_\mu \to c_\mu$ and
   $q_\mu D J_\mu \to -c_\mu / \lambda_\mu$, and the level-one identification $J_3 = j / 1728$ with
   $c_3 = 1/1728$.

## Main declarations

* `PaperLib.ModularForm.isSimplyConnectedSpace_compactifiedQuotient_heckePSLGroup`: covering simple
  connectivity of `(heckePSLGroup μ).CompactifiedQuotient` for `3 ≤ μ`.
* `PaperLib.Complex.const_of_mdifferentiable_compact_connected`: global holomorphic functions
  on a compact connected Riemann surface are constant.
* `PaperLib.ModularForm.existsUnique_biholomorph_compactifiedQuotient_heckePSLGroup`,
  `PaperLib.ModularForm.heckeUniformizationEquiv`: the unique normalized biholomorphism
  `(heckePSLGroup μ).CompactifiedQuotient ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ`.
* `PaperLib.ModularForm.heckeHauptmodul`, `PaperLib.ModularForm.heckeHauptmodulCuspLead`: the
  normalized Hauptmodul `J_μ : ℍ → ℂ` and its nonzero cusp leading coefficient `c_J`.
* `PaperLib.ModularForm.analyticOrderAt_heckeHauptmodul_sub`,
  `PaperLib.ModularForm.analyticOrderAt_normalizedDerivOfComplex_heckeHauptmodul`,
  `PaperLib.ModularForm.normalizedDerivOfComplex_heckeHauptmodul_eq_zero_iff`: interior vanishing
  orders of `J_μ - J_μ z` and `D J_μ`.
* `PaperLib.ModularForm.meromorphicOrderAt_cuspExtension_heckeHauptmodul`,
  `PaperLib.ModularForm.tendsto_qParam_mul_heckeHauptmodul_atImInfty`,
  `PaperLib.ModularForm.tendsto_qParam_mul_normalizedDerivOfComplex_heckeHauptmodul_atImInfty`: cusp
  pole order `-1` and asymptotic limits for `q_μ * J_μ` and `q_μ * D J_μ`.
* `PaperLib.ModularForm.heckeHauptmodul_three`,
  `PaperLib.ModularForm.heckeHauptmodulCuspLead_three`: level-one identifications
  `J_3 = j / 1728` and `c_3 = 1728⁻¹`.
-/

public section

noncomputable section

open Complex Filter Function MulAction OnePoint Set Subgroup.CompactifiedQuotient
open TauCeti TauCeti.RiemannSurface TauCeti.Subgroup.CuspDatum Topology UpperHalfPlane
open scoped ContDiff Manifold MatrixGroups Pointwise

namespace PaperLib.Complex

/-- A holomorphic function from a compact connected Riemann surface to `ℂ` is constant. -/
theorem const_of_mdifferentiable_compact_connected {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] [ConnectedSpace X]
    {f : X → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (x y : X) : f x = f y := by
  by_contra hne
  have hsurj : Surjective f :=
    surjective_of_forall_not_eventuallyConst hf (not_eventuallyConst_of_ne hf hne)
  have hcpt : IsCompact (univ : Set ℂ) := by
    rw [← Set.range_eq_univ.mpr hsurj]
    exact isCompact_range hf.continuous
  exact Complex.not_compactSpace_complex ⟨hcpt⟩

end PaperLib.Complex

namespace PaperLib.ModularForm

/-! ### 1. Simple connectivity of `(heckePSLGroup μ).CompactifiedQuotient` -/

private theorem heckeSMatrix_psl_smul_coe (z : ℍ) :
    (((heckeSMatrix : PSL(2, ℝ)) • z : ℍ) : ℂ) = -1 / (z : ℂ) := by
  rw [UpperHalfPlane.pslMk_smul]
  change ((Matrix.SpecialLinearGroup.mapGL ℝ heckeSMatrix • z : ℍ) : ℂ) = -1 / (z : ℂ)
  rw [UpperHalfPlane.coe_smul]
  simp [UpperHalfPlane.σ, UpperHalfPlane.num, UpperHalfPlane.denom]

private theorem heckeSMatrix_psl_smul_I :
    (heckeSMatrix : PSL(2, ℝ)) • UpperHalfPlane.I = UpperHalfPlane.I := by
  apply UpperHalfPlane.ext
  rw [heckeSMatrix_psl_smul_coe]
  simp

private theorem heckeSMatrix_mul_heckeTMatrix_psl_smul_heckeRho {μ : ℕ} (hμ : 3 ≤ μ) :
    ((heckeSMatrix * heckeTMatrix μ : SL(2, ℝ)) : PSL(2, ℝ)) • heckeRho μ hμ =
      heckeRho μ hμ := by
  rw [QuotientGroup.mk_mul, mul_smul, coe_heckeTMatrix_psl,
    TauCeti.UpperHalfPlane.upperRightHom_smul]
  apply UpperHalfPlane.ext
  rw [heckeSMatrix_psl_smul_coe, UpperHalfPlane.coe_vadd]
  have hρ_trig : (heckeRho μ hμ : ℂ) =
      -(Real.cos (Real.pi / μ) : ℂ) + (Real.sin (Real.pi / μ) : ℂ) * Complex.I := by
    rw [← Complex.re_add_im (heckeRho μ hμ : ℂ), UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
      re_heckeRho, im_heckeRho, Complex.ofReal_neg]
  have hadd : (PaperLib.UpperHalfPlane.heckeWidth μ : ℂ) + (heckeRho μ hμ : ℂ) =
      (Real.cos (Real.pi / μ) : ℂ) + (Real.sin (Real.pi / μ) : ℂ) * Complex.I := by
    rw [hρ_trig, PaperLib.UpperHalfPlane.heckeWidth_def]
    push_cast
    ring
  have hne : (PaperLib.UpperHalfPlane.heckeWidth μ : ℂ) + (heckeRho μ hμ : ℂ) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, UpperHalfPlane.coe_im, zero_add,
      Complex.zero_im, im_heckeRho] at him
    have hsin : 0 < Real.sin (Real.pi / μ) := by
      have hμ0 : (0 : ℝ) < μ := by exact_mod_cast (by omega : 0 < μ)
      exact Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hμ0)
        (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < μ)))
    linarith
  rw [div_eq_iff hne, hadd, hρ_trig]
  have htrig : (Real.cos (Real.pi / μ) : ℂ) ^ 2 + (Real.sin (Real.pi / μ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (Real.pi / μ)
  linear_combination htrig - (Real.sin (Real.pi / μ) : ℂ) ^ 2 * Complex.I_sq

private theorem isPreconnected_horodisc_heckeInfty {μ : ℕ} (hμ : 3 ≤ μ) :
    IsPreconnected (horodisc (heckeCuspDatumInfty μ hμ) (heckeCuspDatumInfty μ hμ).width) := by
  let D := heckeCuspDatumInfty μ hμ
  have hsc : D.scaling = 1 := heckeCuspDatumInfty_scaling μ hμ
  have hcoe_img :
      ((↑) : ℍ → ℂ) '' horodisc D D.width = {w : ℂ | D.width < w.im} := by
    ext w
    simp only [Set.mem_image, mem_horodisc, hsc, one_smul, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hw
      have him : 0 < w.im := D.width_pos.trans hw
      refine ⟨⟨w, him⟩, hw, rfl⟩
  have hconv : Convex ℝ {w : ℂ | D.width < w.im} := convex_halfSpace_im_gt D.width
  rw [← UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.isPreconnected_image, hcoe_img]
  exact hconv.isPreconnected

/-- For `3 ≤ μ`, the compactified quotient `(heckePSLGroup μ).CompactifiedQuotient` is covering
simply connected. -/
theorem isSimplyConnectedSpace_compactifiedQuotient_heckePSLGroup {μ : ℕ} (hμ : 3 ≤ μ)
    [DiscreteTopology (heckePSLGroup μ)] :
    TopologicalSpace.IsSimplyConnectedSpace (heckePSLGroup μ).CompactifiedQuotient := by
  have : LocallyPathConnectedSpace (heckePSLGroup μ).CompactifiedQuotient :=
    ChartedSpace.locallyPathConnectedSpace ℂ _
  have : PathConnectedSpace (heckePSLGroup μ).CompactifiedQuotient :=
    PathConnectedSpace.of_locallyPathConnectedSpace
  refine ⟨inferInstance, pathConnectedSpace_iff_univ.mp inferInstance, fun E _ hne hpcE p hp ↦ ?_⟩
  have : PathConnectedSpace E := pathConnectedSpace_iff_univ.mpr hpcE
  have : PreconnectedSpace E := inferInstance
  obtain ⟨e_base, he_base⟩ := hp.surjective (ofQuotient (Quotient.mk _ UpperHalfPlane.I))
  let π : C(ℍ, (heckePSLGroup μ).CompactifiedQuotient) :=
    ⟨fun z ↦ ofQuotient (Quotient.mk (orbitRel (heckePSLGroup μ) ℍ) z),
      continuous_ofQuotient.comp continuous_quotient_mk'⟩
  obtain ⟨f, ⟨_, hfp⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts π UpperHalfPlane.I e_base he_base
  have hS_inv : ∀ z : ℍ, f ((heckeSMatrix : PSL(2, ℝ)) • z) = f z := by
    let gS : C(ℍ, E) :=
      ⟨fun z ↦ f ((heckeSMatrix : PSL(2, ℝ)) • z),
        f.continuous.comp (continuous_const_smul (heckeSMatrix : PSL(2, ℝ)))⟩
    have hcomp : p ∘ gS = p ∘ f := by
      ext z
      change p (f ((heckeSMatrix : PSL(2, ℝ)) • z)) = p (f z)
      have h1 := congrFun hfp ((heckeSMatrix : PSL(2, ℝ)) • z)
      have h2 := congrFun hfp z
      dsimp only [Function.comp_apply, π, ContinuousMap.coe_mk] at h1 h2 ⊢
      rw [h1, h2]
      exact congrArg ofQuotient (Quotient.sound (orbitRel_apply.mpr
        ⟨⟨(heckeSMatrix : PSL(2, ℝ)), coe_heckeSMatrix_mem_heckePSLGroup μ⟩, rfl⟩))
    have hmatch : gS UpperHalfPlane.I = f UpperHalfPlane.I := by
      dsimp only [gS, ContinuousMap.coe_mk]
      rw [heckeSMatrix_psl_smul_I]
    exact fun z ↦
      congrFun (hp.eq_of_comp_eq gS.continuous f.continuous hcomp UpperHalfPlane.I hmatch) z
  have hST_inv : ∀ z : ℍ,
      f (((heckeSMatrix * heckeTMatrix μ : SL(2, ℝ)) : PSL(2, ℝ)) • z) = f z := by
    let gST : C(ℍ, E) :=
      ⟨fun z ↦ f (((heckeSMatrix * heckeTMatrix μ : SL(2, ℝ)) : PSL(2, ℝ)) • z),
        f.continuous.comp (continuous_const_smul _)⟩
    have hmemST :
        ((heckeSMatrix * heckeTMatrix μ : SL(2, ℝ)) : PSL(2, ℝ)) ∈ heckePSLGroup μ := by
      rw [QuotientGroup.mk_mul]
      exact mul_mem (coe_heckeSMatrix_mem_heckePSLGroup μ) (coe_heckeTMatrix_mem_heckePSLGroup μ)
    have hcomp : p ∘ gST = p ∘ f := by
      ext z
      have h1 := congrFun hfp (((heckeSMatrix * heckeTMatrix μ : SL(2, ℝ)) : PSL(2, ℝ)) • z)
      have h2 := congrFun hfp z
      dsimp only [gST, Function.comp_apply, π, ContinuousMap.coe_mk] at h1 h2 ⊢
      rw [h1, h2]
      exact congrArg ofQuotient (Quotient.sound (orbitRel_apply.mpr ⟨⟨_, hmemST⟩, rfl⟩))
    have hmatch : gST (heckeRho μ hμ) = f (heckeRho μ hμ) := by
      dsimp only [gST, ContinuousMap.coe_mk]
      rw [heckeSMatrix_mul_heckeTMatrix_psl_smul_heckeRho hμ]
    exact fun z ↦
      congrFun (hp.eq_of_comp_eq gST.continuous f.continuous hcomp (heckeRho μ hμ) hmatch) z
  have hT_inv : ∀ z : ℍ, f ((heckeTMatrix μ : PSL(2, ℝ)) • z) = f z := by
    intro z
    calc f ((heckeTMatrix μ : PSL(2, ℝ)) • z)
        = f ((heckeSMatrix : PSL(2, ℝ)) • ((heckeTMatrix μ : PSL(2, ℝ)) • z)) :=
          (hS_inv _).symm
      _ = f (((heckeSMatrix * heckeTMatrix μ : SL(2, ℝ)) : PSL(2, ℝ)) • z) := by
          rw [QuotientGroup.mk_mul, mul_smul]
      _ = f z := hST_inv z
  have hG_inv : ∀ γ ∈ heckePSLGroup μ, ∀ z : ℍ, f (γ • z) = f z := by
    intro γ hγ
    rw [heckePSLGroup_eq_closure] at hγ
    induction hγ using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact hT_inv
      · exact hS_inv
    | one => intro z; simp
    | mul x y _ _ hx hy => intro z; rw [mul_smul, hx (y • z), hy z]
    | inv x _ hx => intro z; exact (hx (x⁻¹ • z)).symm.trans (by rw [smul_inv_smul])
  let fbar : orbitRel.Quotient (heckePSLGroup μ) ℍ → E :=
    Quotient.lift f fun z w h ↦ by
      obtain ⟨⟨γ, hγ⟩, rfl⟩ := mem_orbit_iff.mp (orbitRel_apply.mp h)
      rw [Subgroup.smul_def, hG_inv γ hγ w]
  have hfbar_cont : Continuous fbar := f.continuous.quotient_lift _
  let D := heckeCuspDatumInfty μ hμ
  let r : ℝ := cuspRadius D D.width
  have hr : 0 < r := cuspRadius_pos D D.width
  let z₀ : ℍ := ⟨((D.width + 1 : ℝ) : ℂ) * Complex.I,
    by simpa using add_pos D.width_pos one_pos⟩
  have hz₀ : z₀ ∈ horodisc D D.width := by
    rw [mem_horodisc, heckeCuspDatumInfty_scaling, one_smul]
    simp [z₀]
  let q₀ : ℂ := coordinate D z₀
  have hq₀ : q₀ ∈ Metric.ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff]
    exact (norm_coordinate_lt_cuspRadius_iff D D.width z₀).mpr hz₀
  let φ_cusp : C(Metric.ball (0 : ℂ) r, (heckePSLGroup μ).CompactifiedQuotient) :=
    ⟨fun q ↦ (cuspChart D le_rfl).symm q.1,
      ((cuspChart D le_rfl).continuousOn_invFun.mono
        (by rw [cuspChart_target])).comp_continuous continuous_subtype_val fun q ↦ q.2⟩
  have hmatch_cusp : p (f z₀) = φ_cusp ⟨q₀, hq₀⟩ := by
    have h1 := congrFun hfp z₀
    have h2 : φ_cusp ⟨q₀, hq₀⟩ = (cuspChart D le_rfl).symm q₀ := rfl
    have h3 : π z₀ = ofQuotient (Quotient.mk _ z₀) := rfl
    rw [Function.comp_apply, h3] at h1
    rw [h1, h2, cuspChart_symm_coordinate D le_rfl hz₀]
  obtain ⟨g, ⟨hg₀, hgp⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts_of_convex (convex_ball (0 : ℂ) r) φ_cusp ⟨q₀, hq₀⟩
      (f z₀) hmatch_cusp
  classical
  let gExt : ℂ → E := fun q ↦ if hq : q ∈ Metric.ball (0 : ℂ) r then g ⟨q, hq⟩ else e_base
  have hgExt_cont : ContinuousOn gExt (Metric.ball (0 : ℂ) r) := by
    rw [Metric.isOpen_ball.continuousOn_iff]
    intro q hq
    refine (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.continuousAt_iff
      (x := ⟨q, hq⟩)).mp ?_
    exact g.continuous.continuousAt.congr
      (Filter.Eventually.of_forall fun x ↦ by
        dsimp only [Function.comp_apply, gExt]
        rw [dite_eq_left x.2])
  have hgExt_comp : ∀ z ∈ horodisc D D.width, gExt (coordinate D z) = f z := by
    refine hp.eqOn_of_comp_eqOn (isPreconnected_horodisc_heckeInfty hμ) ?_
      f.continuous.continuousOn ?_ hz₀ ?_
    · refine hgExt_cont.comp (mdifferentiable_coordinate D).continuous.continuousOn ?_
      intro w hw
      rw [mem_ball_zero_iff]
      exact (norm_coordinate_lt_cuspRadius_iff D D.width w).mpr hw
    · intro w hw
      have hmem : coordinate D w ∈ Metric.ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff]
        exact (norm_coordinate_lt_cuspRadius_iff D D.width w).mpr hw
      have h1 : p (g ⟨coordinate D w, hmem⟩) = φ_cusp ⟨coordinate D w, hmem⟩ := congrFun hgp _
      have h2 : p (f w) = π w := congrFun hfp w
      have hφ_eq : φ_cusp ⟨coordinate D w, hmem⟩ = (cuspChart D le_rfl).symm (coordinate D w) :=
        rfl
      have hπ_eq : π w = ofQuotient (Quotient.mk _ w) := rfl
      dsimp only [Function.comp_apply, gExt]
      rw [dite_eq_left hmem, h1, hφ_eq, cuspChart_symm_coordinate D le_rfl hw, ← hπ_eq, ← h2]
    · dsimp only [gExt]
      rw [dite_eq_left hq₀]
      exact hg₀
  let s : (heckePSLGroup μ).CompactifiedQuotient → E
    | .ofQuotient q => fbar q
    | .ofCusp _ => g ⟨0, Metric.mem_ball_self hr⟩
  have hps : ∀ x, p (s x) = x := by
    intro x
    cases x with
    | ofQuotient q =>
      induction q using Quotient.inductionOn with
      | h z =>
        have h2 := congrFun hfp z
        dsimp only [Function.comp_apply, π, ContinuousMap.coe_mk] at h2
        simpa [s, fbar] using h2
    | ofCusp C =>
      have := uniqueCuspOrbitHeckePSLGroup μ hμ
      have hC : C = D.cuspOrbit := Subsingleton.elim C D.cuspOrbit
      subst hC
      have h1 := congrFun hgp ⟨0, Metric.mem_ball_self hr⟩
      have h2 : φ_cusp ⟨0, Metric.mem_ball_self hr⟩ = ofCusp D.cuspOrbit :=
        cuspChart_symm_zero D le_rfl
      simpa [s, Function.comp_apply, h2] using h1
  have hs_cont : Continuous s := by
    rw [continuous_iff_continuousAt]
    intro x
    cases x with
    | ofQuotient q =>
      rw [← isOpenEmbedding_ofQuotient.continuousAt_iff]
      have hcomp : s ∘ ofQuotient = fbar := rfl
      rw [hcomp]
      exact hfbar_cont.continuousAt
    | ofCusp C =>
      have := uniqueCuspOrbitHeckePSLGroup μ hμ
      have hC : C = D.cuspOrbit := Subsingleton.elim C D.cuspOrbit
      subst hC
      have hnhd : cuspNhd D D.width ∈ 𝓝 (ofCusp D.cuspOrbit) := cuspNhd_mem_nhds D D.width
      have hc_cont : ContinuousOn (gExt ∘ cuspChart D le_rfl) (cuspNhd D D.width) := by
        rw [← cuspChart_source D le_rfl]
        refine hgExt_cont.comp (cuspChart D le_rfl).continuousOn_toFun ?_
        intro y hy
        rw [← cuspChart_target D le_rfl]
        exact (cuspChart D le_rfl).map_source hy
      have heq : Set.EqOn (gExt ∘ cuspChart D le_rfl) s (cuspNhd D D.width) := by
        intro y hy
        cases y with
        | ofCusp C' =>
          have hC' : C' = D.cuspOrbit := Subsingleton.elim C' D.cuspOrbit
          subst hC'
          simp only [Function.comp_apply, cuspChart_ofCusp, gExt,
            dite_eq_left (Metric.mem_ball_self hr), s]
        | ofQuotient q' =>
          obtain ⟨z, hz, rfl⟩ := (ofQuotient_mem_cuspNhd_iff D D.width).mp hy
          simp only [Function.comp_apply, cuspChart_ofQuotient_mk D le_rfl hz,
            hgExt_comp z hz]
          rfl
      exact (hc_cont.continuousAt hnhd).congr (Filter.eventuallyEq_of_mem hnhd heq)
  let e_fix : E := s (p e_base)
  have hsp : s ∘ p = id := by
    refine hp.eq_of_comp_eq (hs_cont.comp hp.continuous) continuous_id ?_ e_fix ?_
    · ext e
      exact hps (p e)
    · dsimp only [Function.comp_apply, id_eq, e_fix]
      rw [hps (p e_base)]
  refine ⟨hp.continuous, hp.isOpenMap, ⟨fun e₁ e₂ h ↦ ?_, fun x ↦ ⟨s x, hps x⟩⟩⟩
  calc e₁ = (s ∘ p) e₁ := (congrFun hsp e₁).symm
    _ = s (p e₂) := by rw [Function.comp_apply, h]
    _ = e₂ := congrFun hsp e₂

/-! ### 2. Three-point rigidity and canonical sphere uniformization -/

private theorem sphere_biholomorph_eq_id_of_fix_zero_one_infty (φ : OnePoint ℂ ≃ OnePoint ℂ)
    (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hφ_symm : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ.symm)
    (h0 : φ ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ))
    (h1 : φ ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ))
    (hinf : φ (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ)) :
    ∀ p : OnePoint ℂ, φ p = p := by
  have hne_inf : ∀ z : ℂ, φ (z : OnePoint ℂ) ≠ (∞ : OnePoint ℂ) := fun z hz ↦
    OnePoint.coe_ne_infty z (φ.injective (hz.trans hinf.symm))
  have hsymm_inf : φ.symm (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ) := by
    rw [Equiv.symm_apply_eq]
    exact hinf.symm
  let g : ℂ → ℂ := fun z ↦ OnePoint.affineChart (φ (z : OnePoint ℂ))
  have hφ_coe : ∀ z : ℂ, φ (z : OnePoint ℂ) = (g z : OnePoint ℂ) := fun z ↦ by
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp (hne_inf z)
    simp [g, ← hw]
  have hg_diff : Differentiable ℂ g := by
    intro z
    have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ ↦ φ (w : OnePoint ℂ)) z :=
      (hφ (z : OnePoint ℂ)).comp z ((OnePoint.contMDiff_coe (𝕜 := ℂ) z).mdifferentiableAt
        (by simp))
    have hmd' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z :=
      ((OnePoint.mdifferentiableAt_iff_of_ne_infty
        (f := fun w : ℂ ↦ φ (w : OnePoint ℂ)) (x := z) (hne_inf z)).mp hmd).2
    exact mdifferentiableAt_iff_differentiableAt.mp hmd'
  have hg0 : g 0 = 0 := by simp [g, h0]
  have hg1 : g 1 = 1 := by simp [g, h1]
  let F : ℂ → ℂ := dslope g 0
  have hF_diff : Differentiable ℂ F := fun z ↦ ((hg_diff.analyticAt z).dslope 0).differentiableAt
  let h : ℂ → ℂ := fun u ↦ OnePoint.invChart (φ (OnePoint.invChart.symm u))
  let h_inv : ℂ → ℂ := fun v ↦ OnePoint.invChart (φ.symm (OnePoint.invChart.symm v))
  have hh_an : AnalyticAt ℂ h 0 := by
    have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun p ↦ (hφ p).continuousAt
    let S : Set ℂ := (fun u : ℂ ↦ φ (OnePoint.invChart.symm u)) ⁻¹' OnePoint.invChart.source
    have hS_open : IsOpen S := OnePoint.invChart.open_source.preimage
      (hφ_cont.comp (OnePoint.contMDiff_invChart_symm (𝕜 := ℂ)).continuous)
    have h0_S : (0 : ℂ) ∈ S := by
      simp [S, OnePoint.invChart_symm_zero, hinf]
    have hS_diff : DifferentiableOn ℂ h S := fun u hu ↦ by
      have hmd_u : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h u :=
        (mdifferentiableAt_atlas (Or.inr rfl) hu).comp u
          ((hφ _).comp u ((OnePoint.contMDiff_invChart_symm (𝕜 := ℂ) u).mdifferentiableAt
            (by simp)))
      exact (mdifferentiableAt_iff_differentiableAt.mp hmd_u).differentiableWithinAt
    exact hS_diff.analyticAt (hS_open.mem_nhds h0_S)
  have hh_diff : DifferentiableAt ℂ h 0 := hh_an.differentiableAt
  have hhinv_diff : DifferentiableAt ℂ h_inv 0 := by
    have hφs_inf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ.symm (OnePoint.invChart.symm (0 : ℂ)) := by
      rw [OnePoint.invChart_symm_zero]
      exact hφ_symm ∞
    have h1' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun v : ℂ ↦ φ.symm (OnePoint.invChart.symm v)) 0 :=
      hφs_inf.comp 0 ((OnePoint.contMDiff_invChart_symm (𝕜 := ℂ) 0).mdifferentiableAt (by simp))
    have h2' := ((OnePoint.mdifferentiableAt_iff_of_eq_infty (by simp [hsymm_inf])).mp h1').2
    exact mdifferentiableAt_iff_differentiableAt.mp h2'
  have hh0 : h 0 = 0 := by simp [h, hinf]
  have hcomp_id : (fun u : ℂ ↦ h_inv (h u)) =ᶠ[𝓝 0] id := by
    have hφ_inf_c : ContinuousAt φ (OnePoint.invChart.symm (0 : ℂ)) := by
      rw [OnePoint.invChart_symm_zero]
      exact (hφ ∞).continuousAt
    have hcont : ContinuousAt (fun u : ℂ ↦ φ (OnePoint.invChart.symm u)) 0 :=
      hφ_inf_c.comp (OnePoint.contMDiff_invChart_symm (𝕜 := ℂ) 0).continuousAt
    have hne0 : (φ (OnePoint.invChart.symm 0) : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ) := by
      simp [hinf]
    have hsrc : OnePoint.invChart.source ∈ 𝓝 (φ (OnePoint.invChart.symm 0)) :=
      OnePoint.invChart.open_source.mem_nhds (by simpa [OnePoint.invChart_source] using hne0)
    filter_upwards [hcont.eventually hsrc] with u hu1
    dsimp only [h_inv, h, id_eq]
    rw [OnePoint.invChart.left_inv hu1, φ.symm_apply_apply,
      (OnePoint.invChart (𝕜 := ℂ)).right_inv (by simp)]
  have hderiv_mul : deriv h_inv (h 0) * deriv h 0 = 1 := by
    have h1' := (hh0 ▸ hhinv_diff.hasDerivAt).comp 0 hh_diff.hasDerivAt
    have h2' := (h1'.congr_of_eventuallyEq hcomp_id.symm).deriv
    simpa [deriv_id''] using h2'.symm
  have hderiv_ne : deriv h 0 ≠ 0 := fun hd ↦ by
    rw [hd, mul_zero] at hderiv_mul
    exact zero_ne_one hderiv_mul
  have hF_lim : Tendsto F (cocompact ℂ) (𝓝 (deriv h 0)⁻¹) := by
    have h_inv_lim : Tendsto (fun z : ℂ ↦ z⁻¹) (cocompact ℂ) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_inv₀_cobounded.mono_left (Metric.cobounded_eq_cocompact (α := ℂ)).ge,
          by
            rw [← Metric.cobounded_eq_cocompact]
            exact (Bornology.eventually_ne_cobounded (0 : ℂ)).mono fun z hz ↦ inv_ne_zero hz⟩
    have h_dslope_lim : Tendsto (dslope h 0) (𝓝[≠] 0) (𝓝 (deriv h 0)) := by
      have hc := (hh_an.dslope 0).continuousAt.tendsto
      have hd : dslope h 0 0 = deriv h 0 := by simp [dslope]
      rw [hd] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    have h_inv_dslope := h_dslope_lim.inv₀ hderiv_ne
    refine (h_inv_dslope.comp h_inv_lim).congr' ?_
    rw [← Metric.cobounded_eq_cocompact]
    filter_upwards [Bornology.eventually_ne_cobounded (0 : ℂ)] with z hz
    have hgz : g z ≠ 0 := by
      intro hzero
      have h0' : φ (z : OnePoint ℂ) = φ ((0 : ℂ) : OnePoint ℂ) := by
        rw [hφ_coe, hzero, h0]
      exact absurd (OnePoint.coe_injective (φ.injective h0')) hz
    have hhz : h z⁻¹ = (g z)⁻¹ := by
      simp [h, OnePoint.invChart_symm_of_ne_zero (inv_ne_zero hz), hφ_coe]
    dsimp only [Function.comp_apply, F]
    rw [dslope_of_ne _ (inv_ne_zero hz), slope_def_field, hh0, sub_zero, hhz,
      dslope_of_ne _ hz, slope_def_field, hg0, sub_zero, sub_zero]
    field_simp [hz, hgz]
    ring
  have hF_const : ∀ z : ℂ, F z = (deriv h 0)⁻¹ :=
    fun z ↦ hF_diff.apply_eq_of_tendsto_cocompact z hF_lim
  have hF1 : (1 : ℂ) = (deriv h 0)⁻¹ := by
    have hF_eval : F 1 = 1 := by
      simp [F, dslope_of_ne _ one_ne_zero, slope_def_field, hg0, hg1]
    rw [← hF_eval, hF_const 1]
  have hg_id : ∀ z : ℂ, g z = z := fun z ↦ by
    have hz := sub_smul_dslope g 0 z
    have hFz : dslope g 0 z = 1 := (hF_const z).trans hF1.symm
    rw [sub_zero, hg0, hFz, smul_eq_mul, mul_one, sub_zero] at hz
    exact hz.symm
  intro p
  induction p using OnePoint.rec with
  | infty => exact hinf
  | coe z => rw [hφ_coe, hg_id]

/-- For `3 ≤ μ`, there exists a unique biholomorphism `(heckePSLGroup μ).CompactifiedQuotient ≃ₘ^ω
OnePoint ℂ` carrying `[heckeRho μ hμ]`, `[I]`, and `[∞]` to `0`, `1`, and `∞`. -/
theorem existsUnique_biholomorph_compactifiedQuotient_heckePSLGroup (μ : ℕ) (hμ : 3 ≤ μ)
    [DiscreteTopology (heckePSLGroup μ)] :
    ∃! e : (heckePSLGroup μ).CompactifiedQuotient ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ,
      e (ofQuotient (Quotient.mk _ (heckeRho μ hμ))) = ((0 : ℂ) : OnePoint ℂ) ∧
      e (ofQuotient (Quotient.mk _ UpperHalfPlane.I)) = ((1 : ℂ) : OnePoint ℂ) ∧
      e (ofCusp (heckeCuspDatumInfty μ hμ).cuspOrbit) = (∞ : OnePoint ℂ) := by
  have hcpt : CompactSpace (heckePSLGroup μ).CompactifiedQuotient :=
    compactSpace_compactifiedQuotient_heckePSLGroup hμ
  obtain ⟨e₀⟩ := (_root_.Complex.compactSpace_iff_biholomorph_riemannSphere
    (heckePSLGroup μ).CompactifiedQuotient
    (isSimplyConnectedSpace_compactifiedQuotient_heckePSLGroup hμ)).mp hcpt
  let pρ := ofQuotient (Quotient.mk (orbitRel (heckePSLGroup μ) ℍ) (heckeRho μ hμ))
  let pI := ofQuotient (Quotient.mk (orbitRel (heckePSLGroup μ) ℍ) UpperHalfPlane.I)
  let pInfty := ofCusp (heckeCuspDatumInfty μ hμ).cuspOrbit
  have h12 : e₀ pρ ≠ e₀ pI := fun h ↦ quotientMk_heckeRho_ne_I hμ (ofQuotient.inj (e₀.injective h))
  have h13 : e₀ pρ ≠ e₀ pInfty := fun h ↦ by
    have h' := e₀.injective h
    dsimp only [pρ, pInfty] at h'
    cases h'
  have h23 : e₀ pI ≠ e₀ pInfty := fun h ↦ by
    have h' := e₀.injective h
    dsimp only [pI, pInfty] at h'
    cases h'
  obtain ⟨a, b, c, d, hdet, hm0, hm1, hminf⟩ :=
    _root_.Complex.exists_mobius_zero_one_infty_eq h12 h13 h23
  let m := _root_.Complex.riemannSphereMobiusBiholomorph hdet
  let e : (heckePSLGroup μ).CompactifiedQuotient ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ := e₀.trans m.symm
  refine ⟨e, ⟨?_, ?_, ?_⟩, fun e' ⟨h'ρ, h'I, h'Infty⟩ ↦ ?_⟩
  · change m.symm (e₀ pρ) = ((0 : ℂ) : OnePoint ℂ)
    rw [← hm0, ← _root_.Complex.riemannSphereMobiusBiholomorph_apply hdet]
    exact m.symm_apply_apply _
  · change m.symm (e₀ pI) = ((1 : ℂ) : OnePoint ℂ)
    rw [← hm1, ← _root_.Complex.riemannSphereMobiusBiholomorph_apply hdet]
    exact m.symm_apply_apply _
  · change m.symm (e₀ pInfty) = (∞ : OnePoint ℂ)
    rw [← hminf, ← _root_.Complex.riemannSphereMobiusBiholomorph_apply hdet]
    exact m.symm_apply_apply _
  · apply Diffeomorph.ext
    intro x
    let φ := e.symm.trans e'
    have hfix := sphere_biholomorph_eq_id_of_fix_zero_one_infty φ.toEquiv
      (φ.mdifferentiable (by simp)) (φ.symm.mdifferentiable (by simp))
      (by
        have heρ : e pρ = ((0 : ℂ) : OnePoint ℂ) := by
          change m.symm (e₀ pρ) = ((0 : ℂ) : OnePoint ℂ)
          rw [← hm0, ← _root_.Complex.riemannSphereMobiusBiholomorph_apply hdet]
          exact m.symm_apply_apply _
        change e' (e.symm ((0 : ℂ) : OnePoint ℂ)) = ((0 : ℂ) : OnePoint ℂ)
        conv_lhs => rw [← heρ, e.symm_apply_apply]
        exact h'ρ)
      (by
        have heI : e pI = ((1 : ℂ) : OnePoint ℂ) := by
          change m.symm (e₀ pI) = ((1 : ℂ) : OnePoint ℂ)
          rw [← hm1, ← _root_.Complex.riemannSphereMobiusBiholomorph_apply hdet]
          exact m.symm_apply_apply _
        change e' (e.symm ((1 : ℂ) : OnePoint ℂ)) = ((1 : ℂ) : OnePoint ℂ)
        conv_lhs => rw [← heI, e.symm_apply_apply]
        exact h'I)
      (by
        have heInfty : e pInfty = (∞ : OnePoint ℂ) := by
          change m.symm (e₀ pInfty) = (∞ : OnePoint ℂ)
          rw [← hminf, ← _root_.Complex.riemannSphereMobiusBiholomorph_apply hdet]
          exact m.symm_apply_apply _
        change e' (e.symm (∞ : OnePoint ℂ)) = (∞ : OnePoint ℂ)
        conv_lhs => rw [← heInfty, e.symm_apply_apply]
        exact h'Infty)
    have hx := hfix (e x)
    simpa [φ] using hx

/-- The canonical biholomorphism `(heckePSLGroup μ).CompactifiedQuotient ≃ₘ^ω OnePoint ℂ`
normalizing `([heckeRho μ hμ], [I], [∞]) ↦ (0, 1, ∞)`. -/
def heckeUniformizationEquiv (μ : ℕ) (hμ : 3 ≤ μ) [DiscreteTopology (heckePSLGroup μ)] :
    (heckePSLGroup μ).CompactifiedQuotient ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ :=
  Classical.choose (existsUnique_biholomorph_compactifiedQuotient_heckePSLGroup μ hμ).exists

/-- `heckeUniformizationEquiv` sends the order-`μ` elliptic orbit `[heckeRho μ hμ]` to `0`. -/
@[simp]
theorem heckeUniformizationEquiv_heckeRho (μ : ℕ) (hμ : 3 ≤ μ)
    [DiscreteTopology (heckePSLGroup μ)] :
    heckeUniformizationEquiv μ hμ (ofQuotient (Quotient.mk _ (heckeRho μ hμ))) =
      ((0 : ℂ) : OnePoint ℂ) :=
  (Classical.choose_spec
    (existsUnique_biholomorph_compactifiedQuotient_heckePSLGroup μ hμ).exists).1

/-- `heckeUniformizationEquiv` sends the order-`2` elliptic orbit `[I]` to `1`. -/
@[simp]
theorem heckeUniformizationEquiv_I (μ : ℕ) (hμ : 3 ≤ μ)
    [DiscreteTopology (heckePSLGroup μ)] :
    heckeUniformizationEquiv μ hμ (ofQuotient (Quotient.mk _ UpperHalfPlane.I)) =
      ((1 : ℂ) : OnePoint ℂ) :=
  (Classical.choose_spec
    (existsUnique_biholomorph_compactifiedQuotient_heckePSLGroup μ hμ).exists).2.1

/-- `heckeUniformizationEquiv` sends any cusp orbit to `∞`. -/
@[simp]
theorem heckeUniformizationEquiv_ofCusp (μ : ℕ) (hμ : 3 ≤ μ)
    [DiscreteTopology (heckePSLGroup μ)] (C : (heckePSLGroup μ).CuspOrbit) :
    heckeUniformizationEquiv μ hμ (ofCusp C) = (∞ : OnePoint ℂ) := by
  have := uniqueCuspOrbitHeckePSLGroup μ hμ
  rw [Subsingleton.elim C (heckeCuspDatumInfty μ hμ).cuspOrbit]
  exact (Classical.choose_spec
    (existsUnique_biholomorph_compactifiedQuotient_heckePSLGroup μ hμ).exists).2.2

/-- Any normalized biholomorphism `(heckePSLGroup μ).CompactifiedQuotient ≃ₘ^ω OnePoint ℂ`
sending `([ρ_μ], [I], [∞])` to `(0, 1, ∞)` equals `heckeUniformizationEquiv μ hμ`. -/
theorem heckeUniformizationEquiv_unique {μ : ℕ} (hμ : 3 ≤ μ)
    [DiscreteTopology (heckePSLGroup μ)]
    (e : (heckePSLGroup μ).CompactifiedQuotient ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ)
    (hρ : e (ofQuotient (Quotient.mk _ (heckeRho μ hμ))) = ((0 : ℂ) : OnePoint ℂ))
    (hI : e (ofQuotient (Quotient.mk _ UpperHalfPlane.I)) = ((1 : ℂ) : OnePoint ℂ))
    (hInfty : e (ofCusp (heckeCuspDatumInfty μ hμ).cuspOrbit) = (∞ : OnePoint ℂ)) :
    e = heckeUniformizationEquiv μ hμ :=
  (existsUnique_biholomorph_compactifiedQuotient_heckePSLGroup μ hμ).unique ⟨hρ, hI, hInfty⟩
    ⟨heckeUniformizationEquiv_heckeRho μ hμ, heckeUniformizationEquiv_I μ hμ,
      heckeUniformizationEquiv_ofCusp μ hμ (heckeCuspDatumInfty μ hμ).cuspOrbit⟩

/-- `heckeUniformizationEquiv` takes the value `∞` iff its argument is a cusp. -/
@[simp]
theorem heckeUniformizationEquiv_eq_infty_iff {μ : ℕ} (hμ : 3 ≤ μ)
    [DiscreteTopology (heckePSLGroup μ)] (x : (heckePSLGroup μ).CompactifiedQuotient) :
    heckeUniformizationEquiv μ hμ x = (∞ : OnePoint ℂ) ↔
      x = ofCusp (heckeCuspDatumInfty μ hμ).cuspOrbit := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ heckeUniformizationEquiv_ofCusp μ hμ _⟩
  exact (heckeUniformizationEquiv μ hμ).injective
    (h.trans (heckeUniformizationEquiv_ofCusp μ hμ _).symm)

/-! ### 3. The normalized Hauptmodul `J_μ` -/

/-- The normalized Hauptmodul `J_μ : ℍ → ℂ` on the Hecke triangle group (`3 ≤ μ`), uniquely
characterized as the `G_μ`-invariant meromorphic-at-infinity function inducing a biholomorphism
`X_μ ≃ OnePoint ℂ` with `J_μ(ρ_μ) = 0`, `J_μ(I) = 1`, and a simple pole at `i∞`. -/
def heckeHauptmodul (μ : ℕ) (hμ : 3 ≤ μ) (z : ℍ) : ℂ :=
  let _ := discreteTopology_heckePSLGroup hμ
  OnePoint.affineChart (heckeUniformizationEquiv μ hμ (ofQuotient (Quotient.mk _ z)))

/-- Definitional formula for `PaperLib.ModularForm.heckeHauptmodul`. -/
theorem heckeHauptmodul_def (μ : ℕ) (hμ : 3 ≤ μ) [DiscreteTopology (heckePSLGroup μ)] (z : ℍ) :
    heckeHauptmodul μ hμ z =
      OnePoint.affineChart (heckeUniformizationEquiv μ hμ (ofQuotient (Quotient.mk _ z))) := by
  rw [heckeHauptmodul]

/-- Inside `OnePoint ℂ`, `(heckeHauptmodul μ hμ z : OnePoint ℂ)` equals the sphere-valued
uniformization map at `ofQuotient ⟦z⟧`. -/
@[simp]
theorem coe_heckeHauptmodul (μ : ℕ) (hμ : 3 ≤ μ) [DiscreteTopology (heckePSLGroup μ)] (z : ℍ) :
    ((heckeHauptmodul μ hμ z : ℂ) : OnePoint ℂ) =
      heckeUniformizationEquiv μ hμ (ofQuotient (Quotient.mk _ z)) := by
  have hne : heckeUniformizationEquiv μ hμ (ofQuotient (Quotient.mk _ z)) ≠ (∞ : OnePoint ℂ) := by
    intro h
    have h1 := (heckeUniformizationEquiv_eq_infty_iff hμ _).mp h
    cases h1
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp hne
  simp [heckeHauptmodul_def, ← hw]

/-- `heckeHauptmodul μ hμ` is invariant under `heckePSLGroup μ`. -/
@[simp]
theorem heckeHauptmodul_smul_psl {μ : ℕ} (hμ : 3 ≤ μ) (g : heckePSLGroup μ) (z : ℍ) :
    heckeHauptmodul μ hμ (g • z) = heckeHauptmodul μ hμ z := by
  have := discreteTopology_heckePSLGroup hμ
  simp only [heckeHauptmodul_def]
  exact congrArg
    (fun x ↦ OnePoint.affineChart (heckeUniformizationEquiv μ hμ (ofQuotient x)))
    (Quotient.sound (orbitRel_apply.mpr (mem_orbit z g)))

/-- `heckeHauptmodul μ hμ` is invariant under `heckeSLGroup μ`. -/
@[simp]
theorem heckeHauptmodul_smul_sl {μ : ℕ} (hμ : 3 ≤ μ) {γ : SL(2, ℝ)}
    (hγ : γ ∈ heckeSLGroup μ) (z : ℍ) :
    heckeHauptmodul μ hμ (γ • z) = heckeHauptmodul μ hμ z := by
  have hmem : (γ : PSL(2, ℝ)) ∈ heckePSLGroup μ :=
    heckePSLGroup_def μ ▸ Subgroup.mem_map_of_mem _ hγ
  exact heckeHauptmodul_smul_psl hμ ⟨(γ : PSL(2, ℝ)), hmem⟩ z

/-- `heckeHauptmodul μ hμ` is invariant under the translation generator `heckeTMatrix μ`. -/
theorem heckeHauptmodul_heckeTMatrix {μ : ℕ} (hμ : 3 ≤ μ) (z : ℍ) :
    heckeHauptmodul μ hμ (heckeTMatrix μ • z) = heckeHauptmodul μ hμ z :=
  heckeHauptmodul_smul_sl hμ (heckeTMatrix_mem_heckeSLGroup μ) z

/-- `heckeHauptmodul μ hμ` is invariant under the inversion generator `heckeSMatrix`. -/
theorem heckeHauptmodul_heckeSMatrix {μ : ℕ} (hμ : 3 ≤ μ) (z : ℍ) :
    heckeHauptmodul μ hμ (heckeSMatrix • z) = heckeHauptmodul μ hμ z :=
  heckeHauptmodul_smul_sl hμ (heckeSMatrix_mem_heckeSLGroup μ) z

/-- Extended via `ofComplex`, `heckeHauptmodul μ hμ` is periodic with period `heckeWidth μ`. -/
theorem heckeHauptmodul_periodic (μ : ℕ) (hμ : 3 ≤ μ) :
    Function.Periodic (heckeHauptmodul μ hμ ∘ UpperHalfPlane.ofComplex)
      (PaperLib.UpperHalfPlane.heckeWidth μ) := by
  refine UpperHalfPlane.periodic_comp_ofComplex fun z ↦ ?_
  rw [← heckeTMatrix_smul]
  exact heckeHauptmodul_heckeTMatrix hμ z

/-- `heckeHauptmodul μ hμ` is holomorphic on `ℍ`. -/
theorem heckeHauptmodul_mdifferentiable (μ : ℕ) (hμ : 3 ≤ μ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (heckeHauptmodul μ hμ) := by
  have := discreteTopology_heckePSLGroup hμ
  intro z
  have hne : heckeUniformizationEquiv μ hμ (ofQuotient (Quotient.mk _ z)) ≠ (∞ : OnePoint ℂ) := by
    intro h
    have h1 := (heckeUniformizationEquiv_eq_infty_iff hμ _).mp h
    cases h1
  have he_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (fun w : ℍ ↦ heckeUniformizationEquiv μ hμ (ofQuotient (Quotient.mk _ w))) := by
    intro w
    have h1 := ((heckeUniformizationEquiv μ hμ).contMDiff.of_le le_top).mdifferentiable
      one_ne_zero (ofQuotient (Quotient.mk _ w))
    exact (h1.comp _ (mdifferentiable_ofQuotient _)).comp w
      ((heckePSLGroup μ).mdifferentiable_quotientMk w)
  have hm := ((OnePoint.mdifferentiableAt_iff_of_ne_infty
    (f := fun w : ℍ ↦ heckeUniformizationEquiv μ hμ (ofQuotient (Quotient.mk _ w)))
    (x := z) hne).mp (he_md z)).2
  simpa [Function.comp_def, ← heckeHauptmodul_def] using hm

/-- `heckeHauptmodul μ hμ` vanishes at `heckeRho μ hμ`. -/
@[simp]
theorem heckeHauptmodul_heckeRho (μ : ℕ) (hμ : 3 ≤ μ) :
    heckeHauptmodul μ hμ (heckeRho μ hμ) = 0 := by
  have := discreteTopology_heckePSLGroup hμ
  simp [heckeHauptmodul_def]

/-- `heckeHauptmodul μ hμ` takes the value `1` at `I`. -/
@[simp]
theorem heckeHauptmodul_I (μ : ℕ) (hμ : 3 ≤ μ) :
    heckeHauptmodul μ hμ UpperHalfPlane.I = 1 := by
  have := discreteTopology_heckePSLGroup hμ
  simp [heckeHauptmodul_def]

/-- Two points `z, w : ℍ` have the same value of `heckeHauptmodul μ hμ` iff they lie in the same
`heckePSLGroup μ`-orbit. -/
theorem heckeHauptmodul_eq_iff {μ : ℕ} (hμ : 3 ≤ μ) {z w : ℍ} :
    heckeHauptmodul μ hμ z = heckeHauptmodul μ hμ w ↔
      Quotient.mk (orbitRel (heckePSLGroup μ) ℍ) z = Quotient.mk _ w := by
  have := discreteTopology_heckePSLGroup hμ
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcoe : heckeUniformizationEquiv μ hμ (ofQuotient (Quotient.mk _ z)) =
        heckeUniformizationEquiv μ hμ (ofQuotient (Quotient.mk _ w)) := by
      rw [← coe_heckeHauptmodul, ← coe_heckeHauptmodul, h]
    exact ofQuotient.inj ((heckeUniformizationEquiv μ hμ).injective hcoe)
  · simp [heckeHauptmodul_def, h]

/-- `heckeHauptmodul μ hμ z = 0` iff `z` lies in the `heckePSLGroup μ`-orbit of `heckeRho μ hμ`. -/
@[simp]
theorem heckeHauptmodul_eq_zero_iff {μ : ℕ} (hμ : 3 ≤ μ) {z : ℍ} :
    heckeHauptmodul μ hμ z = 0 ↔
      Quotient.mk (orbitRel (heckePSLGroup μ) ℍ) z = Quotient.mk _ (heckeRho μ hμ) := by
  rw [← heckeHauptmodul_heckeRho μ hμ]
  exact heckeHauptmodul_eq_iff hμ

/-- `heckeHauptmodul μ hμ z = 1` iff `z` lies in the `heckePSLGroup μ`-orbit of `I`. -/
@[simp]
theorem heckeHauptmodul_eq_one_iff {μ : ℕ} (hμ : 3 ≤ μ) {z : ℍ} :
    heckeHauptmodul μ hμ z = 1 ↔
      Quotient.mk (orbitRel (heckePSLGroup μ) ℍ) z = Quotient.mk _ UpperHalfPlane.I := by
  rw [← heckeHauptmodul_I μ hμ]
  exact heckeHauptmodul_eq_iff hμ

/-- `heckeHauptmodul μ hμ : ℍ → ℂ` is surjective. -/
theorem heckeHauptmodul_surjective {μ : ℕ} (hμ : 3 ≤ μ) :
    Surjective (heckeHauptmodul μ hμ) := by
  have := discreteTopology_heckePSLGroup hμ
  intro w
  obtain ⟨x, hx⟩ := (heckeUniformizationEquiv μ hμ).surjective (w : OnePoint ℂ)
  change heckeUniformizationEquiv μ hμ x = (w : OnePoint ℂ) at hx
  cases x with
  | ofCusp C =>
    rw [heckeUniformizationEquiv_ofCusp] at hx
    exact absurd hx (OnePoint.infty_ne_coe w)
  | ofQuotient q =>
    induction q using Quotient.inductionOn with
    | h z =>
      refine ⟨z, ?_⟩
      rw [← OnePoint.coe_injective.eq_iff, coe_heckeHauptmodul]
      exact hx

/-! ### 4. Interior vanishing orders of `J_μ - J_μ z` and `D J_μ` -/

private theorem localMultiplicity_heckeUniformizationEquiv {μ : ℕ} (hμ : 3 ≤ μ)
    [DiscreteTopology (heckePSLGroup μ)] (x : (heckePSLGroup μ).CompactifiedQuotient) :
    localMultiplicity (heckeUniformizationEquiv μ hμ) x = 1 :=
  (localMultiplicity_eq_one_iff (.of_forall fun y ↦
    ((heckeUniformizationEquiv μ hμ).contMDiff.of_le le_top).mdifferentiable one_ne_zero y)).mpr
    ⟨univ, univ_mem, (heckeUniformizationEquiv μ hμ).injective.injOn⟩

private theorem not_eventuallyConst_heckeUniformizationEquiv {μ : ℕ} (hμ : 3 ≤ μ)
    [DiscreteTopology (heckePSLGroup μ)] (x : (heckePSLGroup μ).CompactifiedQuotient) :
    ¬ EventuallyConst (heckeUniformizationEquiv μ hμ) (𝓝 x) := by
  have hne_bot : (𝓝[≠] x).NeBot := (TauCeti.tendsto_chartAt_symm_nhdsNE (H := ℂ) x).neBot
  intro hc
  rcases hc.eventuallyEq_const with ⟨c, hc_eq⟩
  have hy_set : ∀ᶠ y in 𝓝[≠] x, y ≠ x := eventually_nhdsWithin_of_forall fun _ hy ↦ hy
  obtain ⟨y, hy_eq, hy_ne⟩ := ((hc_eq.filter_mono nhdsWithin_le_nhds).and hy_set).exists
  exact hy_ne ((heckeUniformizationEquiv μ hμ).injective (hy_eq.trans hc_eq.self_of_nhds.symm))

/-- At every `z : ℍ`, the meromorphic order of `w ↦ heckeHauptmodul μ hμ w - heckeHauptmodul μ hμ z`
at `z` equals the stabilizer order `Nat.card (stabilizer (heckePSLGroup μ) z)`. -/
theorem meromorphicOrderAt_heckeHauptmodul_sub {μ : ℕ} (hμ : 3 ≤ μ) (z : ℍ) :
    TauCeti.RiemannSurface.meromorphicOrderAt
        (fun w : ℍ ↦ heckeHauptmodul μ hμ w - heckeHauptmodul μ hμ z) z =
      (Nat.card (MulAction.stabilizer (heckePSLGroup μ) z) : ℤ) := by
  have := discreteTopology_heckePSLGroup hμ
  let e := heckeUniformizationEquiv μ hμ
  let c := heckeHauptmodul μ hμ z
  let G : OnePoint ℂ → ℂ := fun p ↦ (OnePoint.affineChart p - c) ^ (1 : ℤ)
  let F : (heckePSLGroup μ).CompactifiedQuotient → ℂ := G ∘ e
  have hex₀ : e (ofQuotient (Quotient.mk _ z)) = (c : OnePoint ℂ) :=
    (coe_heckeHauptmodul μ hμ z).symm
  have hsrc : e (ofQuotient (Quotient.mk _ z)) ∈ (OnePoint.affineChart :
      OpenPartialHomeomorph (OnePoint ℂ) ℂ).source := by
    rw [hex₀, OnePoint.affineChart_source]
    exact OnePoint.coe_ne_infty c
  have hG_mero : TauCeti.RiemannSurface.MeromorphicAt G
      (e (ofQuotient (Quotient.mk _ z))) :=
    (OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).meromorphicAt_coordinate_zpow
      (IsManifold.subset_maximalAtlas (OnePoint.mem_atlas_iff.mpr (Or.inl rfl))) c 1 hsrc
  have hG_ord : TauCeti.RiemannSurface.meromorphicOrderAt G
      (e (ofQuotient (Quotient.mk _ z))) = (1 : ℤ) := by
    rw [(OnePoint.affineChart :
      OpenPartialHomeomorph (OnePoint ℂ) ℂ).meromorphicOrderAt_coordinate_zpow
        (IsManifold.subset_maximalAtlas (OnePoint.mem_atlas_iff.mpr (Or.inl rfl))) c 1 hsrc]
    simp [hex₀]
  have hF_ord : TauCeti.RiemannSurface.meromorphicOrderAt F (ofQuotient (Quotient.mk _ z)) =
      (1 : ℤ) := by
    rw [show F = G ∘ e from rfl, TauCeti.RiemannSurface.meromorphicOrderAt_comp hG_mero
      (.of_forall fun y ↦ (e.contMDiff.of_le le_top).mdifferentiable one_ne_zero y)
      (not_eventuallyConst_heckeUniformizationEquiv hμ _),
      hG_ord, localMultiplicity_heckeUniformizationEquiv hμ _, Nat.cast_one, WithTop.coe_one,
      mul_one]
  have hF_pull : (F ∘ ofQuotient ∘ Quotient.mk (orbitRel (heckePSLGroup μ) ℍ)) =
      fun w : ℍ ↦ heckeHauptmodul μ hμ w - c := by
    ext w
    simp [F, G, e, Function.comp_apply, heckeHauptmodul_def, c]
  have hord := Subgroup.CompactifiedQuotient.meromorphicOrderAt_comp_ofQuotient_mk F z
  rw [hF_pull, hF_ord] at hord
  simpa [c] using hord

/-- At every `z : ℍ`, the analytic order of `w ↦ J_μ(ofComplex w) - J_μ z` at `(z : ℂ)` equals
`Nat.card (stabilizer (heckePSLGroup μ) z)`. -/
theorem analyticOrderAt_heckeHauptmodul_sub {μ : ℕ} (hμ : 3 ≤ μ) (z : ℍ) :
    analyticOrderAt
        (fun w : ℂ ↦ heckeHauptmodul μ hμ (UpperHalfPlane.ofComplex w) - heckeHauptmodul μ hμ z)
        (z : ℂ) =
      Nat.card (MulAction.stabilizer (heckePSLGroup μ) z) := by
  have han : AnalyticAt ℂ
      (fun w : ℂ ↦ heckeHauptmodul μ hμ (UpperHalfPlane.ofComplex w) - heckeHauptmodul μ hμ z)
      (z : ℂ) :=
    (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
      (heckeHauptmodul_mdifferentiable μ hμ) z.im_pos).sub analyticAt_const
  have hmero := meromorphicOrderAt_heckeHauptmodul_sub hμ z
  rw [TauCeti.UpperHalfPlane.meromorphicOrderAt_eq_meromorphicOrderAt_comp_ofComplex] at hmero
  change _root_.meromorphicOrderAt
      (fun w : ℂ ↦ heckeHauptmodul μ hμ (UpperHalfPlane.ofComplex w) - heckeHauptmodul μ hμ z)
      (z : ℂ) = _ at hmero
  rw [han.meromorphicOrderAt_eq] at hmero
  cases hord : analyticOrderAt
      (fun w : ℂ ↦ heckeHauptmodul μ hμ (UpperHalfPlane.ofComplex w) - heckeHauptmodul μ hμ z)
      (z : ℂ) with
  | top =>
    rw [hord, ENat.map_top] at hmero
    exact absurd hmero WithTop.top_ne_coe
  | coe m =>
    rw [hord, ENat.map_natCast, WithTop.coe_inj] at hmero
    congr 1
    exact_mod_cast hmero

/-- `heckeHauptmodul μ hμ` vanishes to order exactly `μ` at `heckeRho μ hμ`. -/
@[simp]
theorem analyticOrderAt_heckeHauptmodul_heckeRho {μ : ℕ} (hμ : 3 ≤ μ) :
    analyticOrderAt (heckeHauptmodul μ hμ ∘ UpperHalfPlane.ofComplex) (heckeRho μ hμ : ℂ) = μ := by
  have h := analyticOrderAt_heckeHauptmodul_sub hμ (heckeRho μ hμ)
  rw [heckeHauptmodul_heckeRho, natCard_stabilizer_heckePSLGroup_heckeRho hμ] at h
  simpa only [sub_zero, Function.comp_def] using h

/-- `heckeHauptmodul μ hμ - 1` vanishes to order exactly `2` at `I`. -/
@[simp]
theorem analyticOrderAt_heckeHauptmodul_sub_one_I {μ : ℕ} (hμ : 3 ≤ μ) :
    analyticOrderAt
        (fun w : ℂ ↦ heckeHauptmodul μ hμ (UpperHalfPlane.ofComplex w) - 1) Complex.I = 2 := by
  have h := analyticOrderAt_heckeHauptmodul_sub hμ UpperHalfPlane.I
  rw [heckeHauptmodul_I, natCard_stabilizer_heckePSLGroup_I hμ] at h
  exact h

/-- At every `z : ℍ`, the normalized derivative `D (heckeHauptmodul μ hμ)` has analytic vanishing
order `Nat.card (stabilizer (heckePSLGroup μ) z) - 1` at `(z : ℂ)`. -/
theorem analyticOrderAt_normalizedDerivOfComplex_heckeHauptmodul {μ : ℕ} (hμ : 3 ≤ μ) (z : ℍ) :
    analyticOrderAt
        (Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) ∘ UpperHalfPlane.ofComplex)
        (z : ℂ) =
      Nat.card (MulAction.stabilizer (heckePSLGroup μ) z) - 1 := by
  have := discreteTopology_heckePSLGroup hμ
  have : Finite (MulAction.stabilizer (heckePSLGroup μ) z) :=
    (ProperlyDiscontinuousSMul.finite_stabilizer z).to_subtype
  let g : ℂ → ℂ := fun w ↦ heckeHauptmodul μ hμ (UpperHalfPlane.ofComplex w) -
    heckeHauptmodul μ hμ z
  have hg_an : AnalyticAt ℂ g (z : ℂ) :=
    (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
      (heckeHauptmodul_mdifferentiable μ hμ) z.im_pos).sub analyticAt_const
  have hg0 : g (z : ℂ) = 0 := by simp [g, UpperHalfPlane.ofComplex_apply]
  have hderiv_eq : (Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) ∘
      UpperHalfPlane.ofComplex) =ᶠ[𝓝 (z : ℂ)] fun w ↦ (2 * Real.pi * Complex.I)⁻¹ * deriv g w := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    have hgw : deriv g w = deriv (heckeHauptmodul μ hμ ∘ UpperHalfPlane.ofComplex) w := by
      change deriv (fun u ↦ (heckeHauptmodul μ hμ ∘ UpperHalfPlane.ofComplex) u -
        heckeHauptmodul μ hμ z) w = _
      exact deriv_sub_const _
    simp only [Function.comp_apply, Derivative.normalizedDerivOfComplex,
      UpperHalfPlane.ofComplex_apply_of_im_pos hw, hgw]
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  have hord_smul : analyticOrderAt (fun w ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * deriv g w)
      (z : ℂ) = analyticOrderAt (deriv g) (z : ℂ) := by
    have hconst : analyticOrderAt (fun _ : ℂ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹) (z : ℂ) = 0 :=
      analyticAt_const.analyticOrderAt_eq_zero.mpr h2piI
    have hm := analyticOrderAt_mul
      (analyticAt_const (𝕜 := ℂ) (v := (2 * (Real.pi : ℂ) * Complex.I)⁻¹) (x := (z : ℂ)))
      hg_an.deriv
    rw [Pi.mul_def, hconst, zero_add] at hm
    exact hm
  have hord_add := hg_an.analyticOrderAt_deriv_add_one
  simp only [hg0, sub_zero] at hord_add
  have hg_ord : analyticOrderAt g (z : ℂ) =
      Nat.card (MulAction.stabilizer (heckePSLGroup μ) z) :=
    analyticOrderAt_heckeHauptmodul_sub hμ z
  rw [show (fun x ↦ g x) = g from rfl, hg_ord] at hord_add
  have hderiv_ord : analyticOrderAt (deriv g) (z : ℂ) =
      ((Nat.card (MulAction.stabilizer (heckePSLGroup μ) z) - 1 : ℕ) : ℕ∞) := by
    have hpos : 1 ≤ Nat.card (MulAction.stabilizer (heckePSLGroup μ) z) := Nat.card_pos
    rcases eq_or_ne (analyticOrderAt (deriv g) (z : ℂ)) ⊤ with htop | hne
    · rw [htop, top_add] at hord_add
      exact False.elim (ENat.top_ne_natCast _ hord_add)
    · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
      rw [← hk] at hord_add ⊢
      norm_cast at hord_add ⊢
      omega
  rw [analyticOrderAt_congr hderiv_eq, hord_smul, hderiv_ord, ENat.natCast_sub, Nat.cast_one]

/-- `D (heckeHauptmodul μ hμ)` vanishes to order `μ - 1` at `heckeRho μ hμ`. -/
@[simp]
theorem analyticOrderAt_normalizedDerivOfComplex_heckeHauptmodul_heckeRho
    {μ : ℕ} (hμ : 3 ≤ μ) :
    analyticOrderAt
        (Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) ∘ UpperHalfPlane.ofComplex)
        (heckeRho μ hμ : ℂ) = μ - 1 := by
  have h := analyticOrderAt_normalizedDerivOfComplex_heckeHauptmodul hμ (heckeRho μ hμ)
  rw [natCard_stabilizer_heckePSLGroup_heckeRho hμ] at h
  exact h

/-- `D (heckeHauptmodul μ hμ)` vanishes to order `1` at `I`. -/
@[simp]
theorem analyticOrderAt_normalizedDerivOfComplex_heckeHauptmodul_I {μ : ℕ} (hμ : 3 ≤ μ) :
    analyticOrderAt
        (Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) ∘ UpperHalfPlane.ofComplex)
        Complex.I = 1 := by
  have h := analyticOrderAt_normalizedDerivOfComplex_heckeHauptmodul hμ UpperHalfPlane.I
  rw [natCard_stabilizer_heckePSLGroup_I hμ] at h
  exact h

/-- `D (heckeHauptmodul μ hμ) z = 0` iff `z` lies in the `heckePSLGroup μ`-orbit of `I` or
`heckeRho μ hμ`. -/
theorem normalizedDerivOfComplex_heckeHauptmodul_eq_zero_iff {μ : ℕ} (hμ : 3 ≤ μ) (z : ℍ) :
    Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) z = 0 ↔
      Quotient.mk (orbitRel (heckePSLGroup μ) ℍ) z = Quotient.mk _ UpperHalfPlane.I ∨
        Quotient.mk (orbitRel (heckePSLGroup μ) ℍ) z = Quotient.mk _ (heckeRho μ hμ) := by
  have := discreteTopology_heckePSLGroup hμ
  have : Finite (MulAction.stabilizer (heckePSLGroup μ) z) :=
    (ProperlyDiscontinuousSMul.finite_stabilizer z).to_subtype
  have hdiff : MDiff (Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ)) :=
    Derivative.normalizedDerivOfComplex_mdifferentiable (heckeHauptmodul_mdifferentiable μ hμ)
  have han : AnalyticAt ℂ
      (Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) ∘ UpperHalfPlane.ofComplex)
      (z : ℂ) :=
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hdiff z.im_pos
  have hval : (Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) ∘
      UpperHalfPlane.ofComplex) (z : ℂ) =
      Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) z := by
    simp [UpperHalfPlane.ofComplex_apply]
  have hzero_iff : Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) z = 0 ↔
      analyticOrderAt
        (Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) ∘ UpperHalfPlane.ofComplex)
        (z : ℂ) ≠ 0 := by
    rw [← hval, ne_eq, han.analyticOrderAt_eq_zero, not_not]
  rw [hzero_iff, analyticOrderAt_normalizedDerivOfComplex_heckeHauptmodul hμ z]
  have hstab_ne : ((Nat.card (MulAction.stabilizer (heckePSLGroup μ) z) : ℕ∞) - 1) ≠ 0 ↔
      Nat.card (MulAction.stabilizer (heckePSLGroup μ) z) ≠ 1 := by
    have hpos : 1 ≤ Nat.card (MulAction.stabilizer (heckePSLGroup μ) z) := Nat.card_pos
    have h1 : (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) := rfl
    rw [h1, ← ENat.natCast_sub, ne_eq, Nat.cast_eq_zero]
    omega
  rw [hstab_ne, ne_eq, Subgroup.card_eq_one, ← mem_freeLocus,
    ← Subgroup.quotientMk_mem_ellipticOrbits_iff (Γ := heckePSLGroup μ),
    ellipticOrbits_heckePSLGroup_eq hμ]
  simp

/-! ### 5. Cusp order and asymptotics of `J_μ` and `D J_μ` -/

private theorem meromorphicAt_affineChart_infty :
    TauCeti.RiemannSurface.MeromorphicAt (OnePoint.affineChart : OnePoint ℂ → ℂ) ∞ := by
  rw [TauCeti.RiemannSurface.meromorphicAt_def, OnePoint.chartAt_infty, OnePoint.invChart_infty,
    OnePoint.affineChart_comp_invChart_symm]
  exact (_root_.MeromorphicAt.id (0 : ℂ)).inv

/-- In the normalized cusp coordinate at `∞`, `cuspExtension` of `heckeHauptmodul μ hμ` is
meromorphic at `q = 0`. -/
theorem meromorphicAt_cuspExtension_heckeHauptmodul (μ : ℕ) (hμ : 3 ≤ μ) :
    _root_.MeromorphicAt
      (cuspExtension (heckeCuspDatumInfty μ hμ) (heckeHauptmodul μ hμ)) 0 := by
  have := discreteTopology_heckePSLGroup hμ
  let e := heckeUniformizationEquiv μ hμ
  let D := heckeCuspDatumInfty μ hμ
  let F : (heckePSLGroup μ).CompactifiedQuotient → ℂ := fun x ↦ OnePoint.affineChart (e x)
  have hF_pull : ∀ z : ℍ, F (ofQuotient (Quotient.mk _ z)) = heckeHauptmodul μ hμ z :=
    fun _ ↦ rfl
  rw [← meromorphicAt_ofCusp_iff D hF_pull]
  have he_holo : ∀ᶠ y in 𝓝 (ofCusp D.cuspOrbit), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e y :=
    .of_forall fun y ↦ (e.contMDiff.of_le le_top).mdifferentiable one_ne_zero y
  have he_inf : e (ofCusp D.cuspOrbit) = (∞ : OnePoint ℂ) := heckeUniformizationEquiv_ofCusp μ hμ _
  exact (he_inf ▸ meromorphicAt_affineChart_infty).comp he_holo

/-- In the normalized cusp coordinate at `∞`, `cuspExtension` of `heckeHauptmodul μ hμ` has
order `-1` at `q = 0`. -/
@[simp]
theorem meromorphicOrderAt_cuspExtension_heckeHauptmodul (μ : ℕ) (hμ : 3 ≤ μ) :
    _root_.meromorphicOrderAt
      (cuspExtension (heckeCuspDatumInfty μ hμ) (heckeHauptmodul μ hμ)) 0 = (-1 : ℤ) := by
  have := discreteTopology_heckePSLGroup hμ
  let e := heckeUniformizationEquiv μ hμ
  let D := heckeCuspDatumInfty μ hμ
  let F : (heckePSLGroup μ).CompactifiedQuotient → ℂ := fun x ↦ OnePoint.affineChart (e x)
  have hF_pull : ∀ z : ℍ, F (ofQuotient (Quotient.mk _ z)) = heckeHauptmodul μ hμ z :=
    fun _ ↦ rfl
  rw [← meromorphicOrderAt_ofCusp D hF_pull]
  have he_holo : ∀ᶠ y in 𝓝 (ofCusp D.cuspOrbit), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e y :=
    .of_forall fun y ↦ (e.contMDiff.of_le le_top).mdifferentiable one_ne_zero y
  have he_inf : e (ofCusp D.cuspOrbit) = (∞ : OnePoint ℂ) := heckeUniformizationEquiv_ofCusp μ hμ _
  rw [show F = OnePoint.affineChart ∘ e from rfl,
    TauCeti.RiemannSurface.meromorphicOrderAt_comp (he_inf ▸ meromorphicAt_affineChart_infty)
      he_holo (not_eventuallyConst_heckeUniformizationEquiv hμ _),
    he_inf, OnePoint.meromorphicOrderAt_affineChart_infty,
    localMultiplicity_heckeUniformizationEquiv hμ _, Nat.cast_one, mul_one]

/-- The nonzero leading coefficient `c_J = lim_{q_μ → 0} q_μ * J_μ` at the cusp `∞` of the
normalized Hauptmodul `heckeHauptmodul μ hμ`. -/
def heckeHauptmodulCuspLead (μ : ℕ) (hμ : 3 ≤ μ) : ℂ :=
  limUnder (𝓝[≠] (0 : ℂ)) fun q ↦
    q * cuspExtension (heckeCuspDatumInfty μ hμ) (heckeHauptmodul μ hμ) q

private theorem exists_analyticAt_cuspExtension_heckeHauptmodul (μ : ℕ) (hμ : 3 ≤ μ) :
    ∃ k : ℂ → ℂ, AnalyticAt ℂ k 0 ∧ k 0 ≠ 0 ∧
      cuspExtension (heckeCuspDatumInfty μ hμ) (heckeHauptmodul μ hμ) =ᶠ[𝓝[≠] 0]
        fun q : ℂ ↦ q⁻¹ * k q := by
  have hm := meromorphicAt_cuspExtension_heckeHauptmodul μ hμ
  have hord := meromorphicOrderAt_cuspExtension_heckeHauptmodul μ hμ
  obtain ⟨k, hk_an, hk0, heq⟩ := (_root_.meromorphicOrderAt_eq_int_iff hm).mp hord
  refine ⟨k, hk_an, hk0, heq.mono fun q hq ↦ ?_⟩
  simpa [sub_zero, zpow_neg_one] using hq

private theorem tendsto_q_mul_cuspExtension_eq_k0 {μ : ℕ} {hμ : 3 ≤ μ} {k : ℂ → ℂ}
    (hk_an : AnalyticAt ℂ k 0)
    (heq : cuspExtension (heckeCuspDatumInfty μ hμ) (heckeHauptmodul μ hμ) =ᶠ[𝓝[≠] 0]
      fun q : ℂ ↦ q⁻¹ * k q) :
    Tendsto
      (fun q : ℂ ↦ q * cuspExtension (heckeCuspDatumInfty μ hμ) (heckeHauptmodul μ hμ) q)
      (𝓝[≠] 0) (𝓝 (k 0)) ∧
      heckeHauptmodulCuspLead μ hμ = k 0 := by
  have hlim : Tendsto
      (fun q : ℂ ↦ q * cuspExtension (heckeCuspDatumInfty μ hμ) (heckeHauptmodul μ hμ) q)
      (𝓝[≠] 0) (𝓝 (k 0)) := by
    refine (hk_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [heq, self_mem_nhdsWithin] with q hq (hq0 : q ≠ 0)
    rw [hq]
    field_simp [hq0]
  exact ⟨hlim, hlim.limUnder_eq⟩

private theorem tendsto_q_mul_cuspExtension_heckeHauptmodul (μ : ℕ) (hμ : 3 ≤ μ) :
    Tendsto
      (fun q : ℂ ↦ q * cuspExtension (heckeCuspDatumInfty μ hμ) (heckeHauptmodul μ hμ) q)
      (𝓝[≠] 0) (𝓝 (heckeHauptmodulCuspLead μ hμ)) := by
  obtain ⟨k, hk_an, -, heq⟩ := exists_analyticAt_cuspExtension_heckeHauptmodul μ hμ
  obtain ⟨hlim, hlead⟩ := tendsto_q_mul_cuspExtension_eq_k0 hk_an heq
  rwa [← hlead] at hlim

/-- The leading cusp coefficient `heckeHauptmodulCuspLead μ hμ` of `J_μ` is nonzero. -/
theorem heckeHauptmodulCuspLead_ne_zero (μ : ℕ) (hμ : 3 ≤ μ) :
    heckeHauptmodulCuspLead μ hμ ≠ 0 := by
  obtain ⟨k, hk_an, hk0, heq⟩ := exists_analyticAt_cuspExtension_heckeHauptmodul μ hμ
  obtain ⟨-, hlead⟩ := tendsto_q_mul_cuspExtension_eq_k0 hk_an heq
  rwa [hlead]

private theorem cuspExtension_heckeInfty_eq (μ : ℕ) (hμ : 3 ≤ μ) (f : ℍ → ℂ) :
    cuspExtension (heckeCuspDatumInfty μ hμ) f =
      UpperHalfPlane.cuspFunction (PaperLib.UpperHalfPlane.heckeWidth μ) f := by
  ext q
  simp [cuspExtension_def, heckeCuspDatumInfty_width, heckeCuspDatumInfty_scaling]

private theorem tendsto_qParam_heckeWidth_nhdsNE (μ : ℕ) (hμ : 3 ≤ μ) :
    Tendsto (fun z : ℍ ↦
        Function.Periodic.qParam (PaperLib.UpperHalfPlane.heckeWidth μ) (z : ℂ))
      UpperHalfPlane.atImInfty (𝓝[≠] 0) :=
  TauCeti.UpperHalfPlane.tendsto_qParam_atImInfty (PaperLib.UpperHalfPlane.heckeWidth_pos hμ)

/-- As `Im z → +∞`, `q_μ(z) * heckeHauptmodul μ hμ z` converges to
`heckeHauptmodulCuspLead μ hμ`. -/
theorem tendsto_qParam_mul_heckeHauptmodul_atImInfty (μ : ℕ) (hμ : 3 ≤ μ) :
    Tendsto
      (fun z : ℍ ↦
        Function.Periodic.qParam (PaperLib.UpperHalfPlane.heckeWidth μ) (z : ℂ) *
          heckeHauptmodul μ hμ z)
      UpperHalfPlane.atImInfty (𝓝 (heckeHauptmodulCuspLead μ hμ)) := by
  have hcomp := (tendsto_q_mul_cuspExtension_heckeHauptmodul μ hμ).comp
    (tendsto_qParam_heckeWidth_nhdsNE μ hμ)
  refine hcomp.congr fun z ↦ ?_
  dsimp only [Function.comp_apply]
  have hval : cuspExtension (heckeCuspDatumInfty μ hμ) (heckeHauptmodul μ hμ)
      (Function.Periodic.qParam (PaperLib.UpperHalfPlane.heckeWidth μ) (z : ℂ)) =
      heckeHauptmodul μ hμ z := by
    have hc := cuspExtension_coordinate (heckeCuspDatumInfty μ hμ) (heckeHauptmodul μ hμ)
      (fun g w ↦ heckeHauptmodul_smul_psl hμ g.1 w) z
    simpa [coordinate_apply, heckeCuspDatumInfty_scaling, heckeCuspDatumInfty_width] using hc
  rw [hval]

/-- As `Im z → +∞`, `q_μ(z) * D (heckeHauptmodul μ hμ) z` converges to
`-heckeHauptmodulCuspLead μ hμ / heckeWidth μ`. -/
theorem tendsto_qParam_mul_normalizedDerivOfComplex_heckeHauptmodul_atImInfty
    (μ : ℕ) (hμ : 3 ≤ μ) :
    Tendsto
      (fun z : ℍ ↦
        Function.Periodic.qParam (PaperLib.UpperHalfPlane.heckeWidth μ) (z : ℂ) *
          Derivative.normalizedDerivOfComplex (heckeHauptmodul μ hμ) z)
      UpperHalfPlane.atImInfty
      (𝓝 (-heckeHauptmodulCuspLead μ hμ / (PaperLib.UpperHalfPlane.heckeWidth μ : ℂ))) := by
  set ϖ : ℝ := PaperLib.UpperHalfPlane.heckeWidth μ
  have hϖ_pos : 0 < ϖ := PaperLib.UpperHalfPlane.heckeWidth_pos hμ
  have hϖ_ne : (ϖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϖ_pos.ne'
  obtain ⟨k, hk_an, -, heq⟩ := exists_analyticAt_cuspExtension_heckeHauptmodul μ hμ
  obtain ⟨-, hlead⟩ := tendsto_q_mul_cuspExtension_eq_k0 hk_an heq
  let C : ℂ → ℂ := cuspExtension (heckeCuspDatumInfty μ hμ) (heckeHauptmodul μ hμ)
  have hC_fun : C =
      Function.Periodic.cuspFunction ϖ (heckeHauptmodul μ hμ ∘ UpperHalfPlane.ofComplex) := by
    dsimp only [C]
    rw [cuspExtension_heckeInfty_eq]
    rfl
  have hk_ball : ∀ᶠ q in 𝓝 (0 : ℂ), AnalyticAt ℂ k q := hk_an.eventually_analyticAt
  have heq_nhd : ∀ᶠ q in 𝓝 (0 : ℂ), q ≠ 0 → C q = q⁻¹ * k q :=
    eventually_nhdsWithin_iff.mp heq
  obtain ⟨U, hU_sub, hUo, hU0⟩ := eventually_nhds_iff.mp heq_nhd
  have heq_int : ∀ᶠ q in 𝓝 (0 : ℂ), q ∈ U := hUo.mem_nhds hU0
  have hlim_q : Tendsto (fun q : ℂ ↦ (deriv k q * q - k q) / (ϖ : ℂ)) (𝓝 (0 : ℂ))
      (𝓝 (-k 0 / (ϖ : ℂ))) := by
    have hderiv_cont : ContinuousAt (deriv k) 0 := hk_an.deriv.continuousAt
    simpa using (((hderiv_cont.mul continuousAt_id).sub hk_an.continuousAt).div_const
      (ϖ : ℂ)).tendsto
  have hq_lim := (tendsto_qParam_heckeWidth_nhdsNE μ hμ).mono_right nhdsWithin_le_nhds
  rw [hlead]
  refine (hlim_q.comp hq_lim).congr' ?_
  filter_upwards [hq_lim.eventually (hk_ball.and heq_int)] with z ⟨hk_at, hqU⟩
  set q : ℂ := Function.Periodic.qParam ϖ (z : ℂ)
  have hq0 : q ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hC_loc : C =ᶠ[𝓝 q] fun u ↦ u⁻¹ * k u := by
    filter_upwards [(hUo.sdiff isClosed_singleton).mem_nhds ⟨hqU, hq0⟩] with u ⟨huU, hu0⟩
    exact hU_sub u huU hu0
  have hd_inv : HasDerivAt (fun u : ℂ ↦ u⁻¹ * k u)
      ((- (q ^ 2)⁻¹) * k q + q⁻¹ * deriv k q) q :=
    (hasDerivAt_inv hq0).mul hk_at.differentiableAt.hasDerivAt
  have hdC : HasDerivAt C ((- (q ^ 2)⁻¹) * k q + q⁻¹ * deriv k q) q :=
    hd_inv.congr_of_eventuallyEq hC_loc
  have hJ_comp : (heckeHauptmodul μ hμ ∘ UpperHalfPlane.ofComplex) =
      fun w ↦ C (Function.Periodic.qParam ϖ w) := by
    ext w
    rw [hC_fun]
    exact (Function.Periodic.eq_cuspFunction hϖ_pos.ne' (heckeHauptmodul_periodic μ hμ) w).symm
  have hdJ : HasDerivAt (heckeHauptmodul μ hμ ∘ UpperHalfPlane.ofComplex)
      (((- (q ^ 2)⁻¹) * k q + q⁻¹ * deriv k q) * (q * (2 * Real.pi * Complex.I / ϖ))) (z : ℂ) := by
    rw [hJ_comp]
    exact hdC.comp (z : ℂ) (TauCeti.Periodic.hasDerivAt_qParam ϖ (z : ℂ))
  have h2piI_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  dsimp only [Function.comp_apply]
  change (deriv k q * q - k q) / (ϖ : ℂ) =
    q * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      deriv (heckeHauptmodul μ hμ ∘ UpperHalfPlane.ofComplex) (z : ℂ))
  rw [hdJ.deriv]
  field_simp [hq0, hϖ_ne, h2piI_ne]
  ring

/-! ### 6. Level-one specialization at `μ = 3` -/

/-- At `μ = 3`, `heckeHauptmodul 3 le_rfl` agrees with `TauCeti.ModularForm.j / 1728`. -/
theorem heckeHauptmodul_three (z : ℍ) :
    heckeHauptmodul 3 le_rfl z = TauCeti.ModularForm.j z / 1728 := by
  have := discreteTopology_heckePSLGroup (μ := 3) le_rfl
  have h3 : ConjAct.toConjAct (1 : PSL(2, ℝ)) • heckePSLGroup 3 = psl2zToPSL2R.range := by
    rw [map_one, one_smul, heckePSLGroup_three_eq]
  let c3 := Subgroup.CompactifiedQuotient.conjBiholomorph h3
  let jComp : (heckePSLGroup 3).CompactifiedQuotient ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ :=
    c3.trans TauCeti.ModularGroup.jBiholomorph
  let s1728 := _root_.Complex.riemannSphereMobiusBiholomorph
    (a := 1) (b := 0) (c := 0) (d := 1728) (by norm_num)
  let φ : OnePoint ℂ ≃ OnePoint ℂ :=
    (heckeUniformizationEquiv 3 le_rfl).toEquiv.symm.trans (jComp.toEquiv.trans s1728.toEquiv)
  have hφ_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ := fun p ↦
    ((s1728.contMDiff.of_le le_top).mdifferentiable one_ne_zero _).comp _
      (((jComp.mdifferentiable (by simp)) _).comp p
        (((heckeUniformizationEquiv 3 le_rfl).symm.contMDiff.of_le le_top).mdifferentiable
          one_ne_zero p))
  have hφ_symm_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ.symm := fun p ↦
    (((heckeUniformizationEquiv 3 le_rfl).contMDiff.of_le le_top).mdifferentiable one_ne_zero
      _).comp _ (((jComp.symm.mdifferentiable (by simp)) _).comp p
        ((s1728.symm.contMDiff.of_le le_top).mdifferentiable one_ne_zero p))
  have hfix := sphere_biholomorph_eq_id_of_fix_zero_one_infty φ hφ_md hφ_symm_md
    (by
      have hsymm : (heckeUniformizationEquiv 3 le_rfl).symm ((0 : ℂ) : OnePoint ℂ) =
          ofQuotient (Quotient.mk _ (heckeRho 3 le_rfl)) :=
        (heckeUniformizationEquiv 3 le_rfl).symm_apply_eq.mpr
          (heckeUniformizationEquiv_heckeRho 3 le_rfl).symm
      change s1728 (TauCeti.ModularGroup.jBiholomorph (c3
        ((heckeUniformizationEquiv 3 le_rfl).symm ((0 : ℂ) : OnePoint ℂ)))) =
        ((0 : ℂ) : OnePoint ℂ)
      rw [hsymm]
      have hc : c3 (ofQuotient (Quotient.mk _ (heckeRho 3 le_rfl))) =
          ofQuotient (Quotient.mk _ UpperHalfPlane.ρ) := by
        simp [c3, Subgroup.CompactifiedQuotient.coe_conjBiholomorph,
          Subgroup.compactifiedQuotientConj_ofQuotient]
      rw [hc, TauCeti.ModularGroup.jBiholomorph_ρ]
      simp [s1728])
    (by
      have hsymm : (heckeUniformizationEquiv 3 le_rfl).symm ((1 : ℂ) : OnePoint ℂ) =
          ofQuotient (Quotient.mk _ UpperHalfPlane.I) :=
        (heckeUniformizationEquiv 3 le_rfl).symm_apply_eq.mpr
          (heckeUniformizationEquiv_I 3 le_rfl).symm
      change s1728 (TauCeti.ModularGroup.jBiholomorph (c3
        ((heckeUniformizationEquiv 3 le_rfl).symm ((1 : ℂ) : OnePoint ℂ)))) =
        ((1 : ℂ) : OnePoint ℂ)
      rw [hsymm]
      have hc : c3 (ofQuotient (Quotient.mk _ UpperHalfPlane.I)) =
          ofQuotient (Quotient.mk _ UpperHalfPlane.I) := by
        simp [c3, Subgroup.CompactifiedQuotient.coe_conjBiholomorph,
          Subgroup.compactifiedQuotientConj_ofQuotient]
      rw [hc, TauCeti.ModularGroup.jBiholomorph_I]
      simp [s1728])
    (by
      have hsymm : (heckeUniformizationEquiv 3 le_rfl).symm (∞ : OnePoint ℂ) =
          ofCusp (heckeCuspDatumInfty 3 le_rfl).cuspOrbit :=
        (heckeUniformizationEquiv 3 le_rfl).symm_apply_eq.mpr
          (heckeUniformizationEquiv_ofCusp 3 le_rfl _).symm
      change s1728 (TauCeti.ModularGroup.jBiholomorph (c3
        ((heckeUniformizationEquiv 3 le_rfl).symm (∞ : OnePoint ℂ)))) = (∞ : OnePoint ℂ)
      rw [hsymm]
      have hc : c3 (ofCusp (heckeCuspDatumInfty 3 le_rfl).cuspOrbit) =
          ofCusp (Subgroup.CuspDatum.cuspOrbit
            (TauCeti.ModularGroup.cuspDatumInfty)) := by
        simp only [c3, Subgroup.CompactifiedQuotient.coe_conjBiholomorph,
          Subgroup.compactifiedQuotientConj_ofCusp]
        congr 1
        exact Subsingleton.elim _ _
      rw [hc, TauCeti.ModularGroup.jBiholomorph_ofCusp]
      simp [s1728])
  have hz := hfix (heckeUniformizationEquiv 3 le_rfl (ofQuotient (Quotient.mk _ z)))
  have hc : c3 (ofQuotient (Quotient.mk _ z)) =
      ofQuotient (Quotient.mk _ z) := by
    simp [c3, Subgroup.CompactifiedQuotient.coe_conjBiholomorph,
      Subgroup.compactifiedQuotientConj_ofQuotient]
  have hcoe : ((TauCeti.ModularForm.j z / 1728 : ℂ) : OnePoint ℂ) =
      ((heckeHauptmodul 3 le_rfl z : ℂ) : OnePoint ℂ) := by
    calc ((TauCeti.ModularForm.j z / 1728 : ℂ) : OnePoint ℂ)
        = s1728 ((TauCeti.ModularForm.j z : ℂ) : OnePoint ℂ) := by simp [s1728]
      _ = s1728 (TauCeti.ModularGroup.jBiholomorph (c3 (ofQuotient (Quotient.mk _ z)))) := by
          rw [hc]; simp
      _ = φ (heckeUniformizationEquiv 3 le_rfl (ofQuotient (Quotient.mk _ z))) := by
          simp [φ, jComp]
      _ = heckeUniformizationEquiv 3 le_rfl (ofQuotient (Quotient.mk _ z)) := hz
      _ = ((heckeHauptmodul 3 le_rfl z : ℂ) : OnePoint ℂ) := (coe_heckeHauptmodul 3 le_rfl z).symm
  exact (OnePoint.coe_injective hcoe).symm

/-- At `μ = 3`, `heckeHauptmodulCuspLead 3 le_rfl = 1728⁻¹`. -/
@[simp]
theorem heckeHauptmodulCuspLead_three :
    heckeHauptmodulCuspLead 3 le_rfl = (1728 : ℂ)⁻¹ := by
  have h1 := tendsto_qParam_mul_heckeHauptmodul_atImInfty 3 le_rfl
  have h2 : Tendsto
      (fun z : ℍ ↦ Function.Periodic.qParam (PaperLib.UpperHalfPlane.heckeWidth 3) (z : ℂ) *
        heckeHauptmodul 3 le_rfl z) UpperHalfPlane.atImInfty (𝓝 (1728 : ℂ)⁻¹) := by
    have hj := TauCeti.ModularForm.tendsto_qParam_mul_j_atImInfty.div_const (1728 : ℂ)
    rw [one_div] at hj
    refine hj.congr fun z ↦ ?_
    rw [PaperLib.UpperHalfPlane.heckeWidth_three, heckeHauptmodul_three z, mul_div_assoc]
  exact tendsto_nhds_unique h1 h2

end PaperLib.ModularForm

end
