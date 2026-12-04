module

public import PaperLib.Geometry.Complex.MarkedSurface

import PaperLib.Analysis.CoronaCauchyBeltrami.SmoothPotential
import PaperLib.Topology.Surface.EulerGenus
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.Compactification.OnePoint.Sphere
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import all PaperLib.Geometry.EuclideanConeSurface.ConicalMetric

/-!
# Explicit Marked Riemann Surface Structure on the Riemann Sphere

This module constructs an explicit `PaperLib.RiemannSurface.MarkedRiemannSurface` structure on the
Riemann sphere `OnePoint ℂ` under standard Lean axioms, with trivial surface group, empty
holomorphic `1`-form basis, zero Bergman density, and prime-form metric ratio
`|z - w| / √(ρ(z) ρ(w))` in affine coordinates (extended to `∞` via `OnePoint.invChart`).

## Main definitions

- `PaperLib.ConicalSurface.sphereMarkedRiemannSurface`: explicit canonical marked Riemann surface
  structure on `OnePoint ℂ` with affine/inverted prime-form metric ratio and Verlinde potential.

## References

- J. D. Fay, *Theta Functions on Riemann Surfaces*, Lecture Notes in Mathematics, Vol. 352,
  Springer (1973).
- J. D. Fay, *Kernel Functions, Analytic Torsion, and Moduli Spaces*, Memoirs of the American
  Mathematical Society, Vol. 96, No. 464 (1992).
- E. Verlinde and H. Verlinde, *Chiral bosonization, determinants and the string partition
  function*, Nuclear Phys. B **288** (1987), 357--396.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric PaperLib.RiemannSurface Set Topology
open scoped ENNReal InnerProductSpace Interval Manifold

namespace PaperLib.ConicalSurface

private def finGenusZeroElim {α : Sort*} (j : Fin (TauCeti.surfaceGenus (OnePoint ℂ))) : α :=
  Fin.elim0 (TauCeti.surfaceGenus_onePoint_complex ▸ j)

private def genusZeroPeriodMatrix :
    Matrix.SiegelUpperHalfSpace (Fin (TauCeti.surfaceGenus (OnePoint ℂ))) :=
  Matrix.SiegelUpperHalfSpace.ofIsSiegelUpperHalf
    ((Matrix.isSiegelUpperHalf_iff_dotProduct_mulVec (τ := 0)).mpr ⟨Matrix.isSymm_zero,
      Matrix.isSymm_zero, fun x hx ↦ False.elim (hx (by ext i; exact finGenusZeroElim i))⟩)

private lemma subsingleton_orientable_zero :
    Subsingleton (TauCeti.SurfaceGroup.Orientable (TauCeti.surfaceGenus (OnePoint ℂ)) 0) := by
  have h1 : ∀ z : TauCeti.SurfaceGroup.Orientable (TauCeti.surfaceGenus (OnePoint ℂ)) 0,
      z = 1 := fun z ↦ by
    induction z using PresentedGroup.induction_on with
    | H w =>
      induction w using FreeGroup.induction_on with
      | one => exact map_one _
      | of g => rcases g with i | i | j <;> first | exact finGenusZeroElim i | exact Fin.elim0 j
      | inv_of g _ =>
        rcases g with i | i | j <;> first | exact finGenusZeroElim i | exact Fin.elim0 j
      | mul a b ha hb => rw [map_mul, ha, hb, mul_one]
  exact ⟨fun x y ↦ (h1 x).trans (h1 y).symm⟩

private lemma simplyConnected_onePoint_complex : SimplyConnectedSpace (OnePoint ℂ) :=
  (onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ) (by simp)).toHomotopyEquiv
    |>.simplyConnectedSpace_of_sphere_euclideanSpace le_rfl

private lemma abelPeriodQuadForm_genusZero {X : Type} [TopologicalSpace X]
    (hg : TauCeti.surfaceGenus X = 0)
    (Ω : Matrix.SiegelUpperHalfSpace (Fin (TauCeti.surfaceGenus X)))
    (w : Fin (TauCeti.surfaceGenus X) → ℂ) : abelPeriodQuadForm Ω w = 0 :=
  (abelPeriodQuadForm_eq_zero_iff Ω w).mpr fun j ↦ Fin.elim0 (hg ▸ j)

private lemma abelForm_onePoint_zero (η : HolomorphicOneForm (OnePoint ℂ)) :
    ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ), ∀ x ∈ e.source,
      η.chartForm e (e x) = 0 := by
  have hf_diff : Differentiable ℂ (η.chartForm OnePoint.affineChart) := fun z ↦ by
    have hz : (z : OnePoint ℂ) ∈ OnePoint.affineChart.source := by
      rw [OnePoint.affineChart_source]; exact OnePoint.coe_ne_infty z
    simpa only [OnePoint.affineChart_coe] using η.holomorphic OnePoint.affineChart
      (OnePoint.affineChart_mem_maximalAtlas (n := 1)) (z : OnePoint ℂ) hz
  have hinf_src : (OnePoint.infty : OnePoint ℂ) ∈ OnePoint.invChart.source := by
    rw [OnePoint.invChart_source]; exact OnePoint.infty_ne_coe 0
  have hcont_inv : ContinuousAt (η.chartForm OnePoint.invChart) 0 := by
    have hd := η.holomorphic OnePoint.invChart
      (OnePoint.invChart_mem_maximalAtlas (n := 1)) OnePoint.infty hinf_src
    rw [OnePoint.invChart_infty] at hd; exact hd.continuousAt
  have hf_tendsto : Tendsto (η.chartForm OnePoint.affineChart) (cocompact ℂ) (𝓝 0) := by
    have hinv_tend : Tendsto (fun z : ℂ ↦ z⁻¹) (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]; exact tendsto_inv₀_cobounded
    have hsq_tend : Tendsto (fun z : ℂ ↦ -(z ^ 2)⁻¹) (cocompact ℂ) (𝓝 0) := by
      simpa only [inv_pow, zero_pow (by norm_num : 2 ≠ 0), neg_zero] using (hinv_tend.pow 2).neg
    have hprod : Tendsto (fun z : ℂ ↦ -(z ^ 2)⁻¹ * η.chartForm OnePoint.invChart z⁻¹)
        (cocompact ℂ) (𝓝 0) := by
      simpa only [zero_mul, Function.comp_def] using hsq_tend.mul (hcont_inv.tendsto.comp hinv_tend)
    refine hprod.congr' ?_
    filter_upwards [isCompact_singleton.compl_mem_cocompact] with z hz
    have hsrc : (z : OnePoint ℂ) ∈ OnePoint.affineChart.source ∩ OnePoint.invChart.source := by
      rw [OnePoint.affineChart_source, OnePoint.invChart_source]
      exact ⟨OnePoint.coe_ne_infty z, fun h ↦ hz (OnePoint.coe_injective h)⟩
    have hcc := η.coord_change OnePoint.affineChart (OnePoint.affineChart_mem_maximalAtlas (n := 1))
      OnePoint.invChart (OnePoint.invChart_mem_maximalAtlas (n := 1)) (z : OnePoint ℂ) hsrc
    have hder : deriv (OnePoint.invChart ∘ OnePoint.affineChart.symm) z = -(z ^ 2)⁻¹ := by
      rw [show OnePoint.invChart ∘ OnePoint.affineChart.symm = fun w : ℂ ↦ w⁻¹ by funext w; simp]
      exact (hasDerivAt_inv hz).deriv
    rw [OnePoint.affineChart_coe, OnePoint.invChart_coe, hder] at hcc; exact hcc.symm
  have haff_zero : ∀ z : ℂ, η.chartForm OnePoint.affineChart z = 0 :=
    congrFun (hf_diff.eq_const_of_tendsto_cocompact hf_tendsto)
  have hinv_zero : η.chartForm OnePoint.invChart 0 = 0 := by
    refine tendsto_nhds_unique (hcont_inv.tendsto.mono_left (nhdsWithin_le_nhds
      (s := ({0} : Set ℂ)ᶜ))) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with w (hw0 : w ≠ 0)
    have hsrc : ((w⁻¹ : ℂ) : OnePoint ℂ) ∈
        OnePoint.invChart.source ∩ OnePoint.affineChart.source := by
      rw [OnePoint.invChart_source, OnePoint.affineChart_source]
      exact ⟨fun h ↦ inv_ne_zero hw0 (OnePoint.coe_injective h), OnePoint.coe_ne_infty _⟩
    have hcc := η.coord_change OnePoint.invChart (OnePoint.invChart_mem_maximalAtlas (n := 1))
      OnePoint.affineChart (OnePoint.affineChart_mem_maximalAtlas (n := 1))
      ((w⁻¹ : ℂ) : OnePoint ℂ) hsrc
    rw [OnePoint.invChart_coe, inv_inv, OnePoint.affineChart_coe, haff_zero, mul_zero] at hcc
    exact hcc.symm
  intro e he x hx
  induction x using OnePoint.rec with
  | infty =>
    have hcc := η.coord_change e he OnePoint.invChart
      (OnePoint.invChart_mem_maximalAtlas (n := 1)) OnePoint.infty ⟨hx, hinf_src⟩
    rw [OnePoint.invChart_infty, hinv_zero, mul_zero] at hcc; exact hcc
  | coe z =>
    have hcc := η.coord_change e he OnePoint.affineChart
      (OnePoint.affineChart_mem_maximalAtlas (n := 1)) (z : OnePoint ℂ)
      ⟨hx, by rw [OnePoint.affineChart_source]; exact OnePoint.coe_ne_infty z⟩
    rw [OnePoint.affineChart_coe, haff_zero, mul_zero] at hcc; exact hcc

private lemma isOpen_preimage_inter_target {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X ℂ) {s : Set X} (hs : IsOpen s) :
    IsOpen (e.symm ⁻¹' s ∩ e.target) := by
  rw [inter_comm]; exact e.continuousOn_symm.isOpen_inter_preimage e.open_target hs

private lemma transition_analyticOnNhd {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {e₁ e₂ : OpenPartialHomeomorph X ℂ}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) :
    AnalyticOnNhd ℂ (e₂ ∘ e₁.symm) (e₁.symm ⁻¹' e₂.source ∩ e₁.target) := by
  have hmem := (IsManifold.compatible_of_mem_maximalAtlas he₁ he₂).1
  dsimp [contDiffPregroupoid] at hmem
  have hc : ContDiffOn ℂ 1 (e₂ ∘ e₁.symm) (e₁.symm ⁻¹' e₂.source ∩ e₁.target) := by
    simpa [ContDiffOn, Set.inter_comm, OpenPartialHomeomorph.trans_source, e₁.symm_source]
      using hmem
  exact (hc.differentiableOn one_ne_zero).analyticOnNhd
    (isOpen_preimage_inter_target e₁ e₂.open_source)

private lemma transition_analyticAt {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {e₁ e₂ : OpenPartialHomeomorph X ℂ}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    {p : X} (hp₁ : p ∈ e₁.source) (hp₂ : p ∈ e₂.source) : AnalyticAt ℂ (e₂ ∘ e₁.symm) (e₁ p) :=
  transition_analyticOnNhd he₁ he₂ (e₁ p)
    ⟨by rw [mem_preimage, e₁.left_inv hp₁]; exact hp₂, e₁.map_source hp₁⟩

private lemma deriv_transition_ne_zero {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {e₁ e₂ : OpenPartialHomeomorph X ℂ}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    {p : X} (hp₁ : p ∈ e₁.source) (hp₂ : p ∈ e₂.source) : deriv (e₂ ∘ e₁.symm) (e₁ p) ≠ 0 := by
  have hf : DifferentiableAt ℂ (e₂ ∘ e₁.symm) (e₁ p) :=
    (transition_analyticAt he₁ he₂ hp₁ hp₂).differentiableAt
  have hg : DifferentiableAt ℂ (e₁ ∘ e₂.symm) (e₂ p) :=
    (transition_analyticAt he₂ he₁ hp₂ hp₁).differentiableAt
  have hmem : e₁ p ∈ e₁.symm ⁻¹' e₂.source ∩ e₁.target :=
    ⟨by rw [mem_preimage, e₁.left_inv hp₁]; exact hp₂, e₁.map_source hp₁⟩
  have hid : (e₁ ∘ e₂.symm) ∘ (e₂ ∘ e₁.symm) =ᶠ[𝓝 (e₁ p)] id := by
    filter_upwards [(isOpen_preimage_inter_target e₁ e₂.open_source).mem_nhds hmem] with z hz
    change e₁ (e₂.symm (e₂ (e₁.symm z))) = z
    rw [e₂.left_inv hz.1, e₁.right_inv hz.2]
  have heq : (e₂ ∘ e₁.symm) (e₁ p) = e₂ p := by
    change e₂ (e₁.symm (e₁ p)) = e₂ p; rw [e₁.left_inv hp₁]
  have hcomp := (by rw [← heq] at hg; exact hg.hasDerivAt.comp (e₁ p) hf.hasDerivAt)
  rw [heq] at hcomp
  have h1 : deriv (e₁ ∘ e₂.symm) (e₂ p) * deriv (e₂ ∘ e₁.symm) (e₁ p) = 1 := by
    rw [← hcomp.deriv, hid.deriv_eq, deriv_id (e₁ p)]
  exact right_ne_zero_of_mul_eq_one h1

private lemma contDiffAt_norm_of_analyticAt {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hfz : f z ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) (fun w ↦ ‖f w‖) z := by
  have hnsq (w : ℂ) : (f w).re ^ 2 + (f w).im ^ 2 = ‖f w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hfs : ContDiffAt ℝ (⊤ : ℕ∞) f z := (hf.contDiffAt.restrict_scalars ℝ).of_le le_top
  have hsq : ContDiffAt ℝ (⊤ : ℕ∞) (fun w ↦ (f w).re ^ 2 + (f w).im ^ 2) z :=
    ((Complex.reCLM.contDiff.contDiffAt.comp z hfs).pow 2).add
      ((Complex.imCLM.contDiff.contDiffAt.comp z hfs).pow 2)
  have hpos : (f z).re ^ 2 + (f z).im ^ 2 ≠ 0 := by
    rw [hnsq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hfz)
  refine ((Real.contDiffAt_sqrt hpos).comp z hsq).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ ?_)
  dsimp only [Function.comp_def]; rw [hnsq w, Real.sqrt_sq (norm_nonneg _)]

private lemma contDiffAt_log_norm_of_analyticAt {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hfz : f z ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) (fun w ↦ Real.log ‖f w‖) z :=
  (contDiffAt_norm_of_analyticAt hf hfz).log (norm_ne_zero_iff.mpr hfz)

private lemma chartRho_contDiffAt {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] (g : ConicalConformalMetric X) (hg : g.IsSmoothConicalMetric)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    {p : X} (hp : p ∈ e.source) (hpC : p ∉ g.coneSet) :
    ContDiffAt ℝ (⊤ : ℕ∞) (g.chartRho e) (e p) := by
  obtain ⟨r, e₀, φ, hr, he₀, hp₀, hep₀, htg₀, _, hφ_sm, _, heq₀, h0₀⟩ := hg p
  have hφ_eq : ∀ z ∈ Metric.ball (0 : ℂ) r, g.chartRho e₀ z = φ z := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0; exact h0₀ hpC
    · have h := heq₀ z hz hz0
      rwa [g.coneOrder_eq_zero_of_not_mem hpC, Real.rpow_zero, one_mul] at h
  let tr : ℂ → ℂ := e₀ ∘ e.symm
  have htr_an : AnalyticAt ℂ tr (e p) := transition_analyticAt he he₀ hp hp₀
  have htr_der_ne : deriv tr (e p) ≠ 0 := deriv_transition_ne_zero he he₀ hp hp₀
  have hinv_norm : ContDiffAt ℝ (⊤ : ℕ∞) (fun w ↦ ‖deriv tr w‖⁻¹) (e p) :=
    (contDiffAt_inv ℝ (norm_ne_zero_iff.mpr htr_der_ne)).comp (e p)
      (contDiffAt_norm_of_analyticAt htr_an.deriv htr_der_ne)
  have hφ_at : ContDiffAt ℝ (⊤ : ℕ∞) φ (tr (e p)) := by
    have h0 : tr (e p) = 0 := by dsimp [tr]; rw [e.left_inv hp, hep₀]
    rw [h0]; exact hφ_sm.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hprod : ContDiffAt ℝ (⊤ : ℕ∞) (fun w ↦ ‖deriv tr w‖⁻¹ * φ (tr w)) (e p) :=
    hinv_norm.mul (hφ_at.comp (e p) ((htr_an.contDiffAt.restrict_scalars ℝ).of_le le_top))
  refine hprod.congr_of_eventuallyEq ?_
  have hmem_tr : e p ∈ e.symm ⁻¹' e₀.source ∩ e.target :=
    ⟨by rw [mem_preimage, e.left_inv hp]; exact hp₀, e.map_source hp⟩
  have hmem_cone : e p ∈ e.symm ⁻¹' (g.coneSet : Set X)ᶜ ∩ e.target :=
    ⟨by rw [mem_preimage, e.left_inv hp]; exact hpC, e.map_source hp⟩
  filter_upwards [(isOpen_preimage_inter_target e e₀.open_source).mem_nhds hmem_tr,
    (isOpen_preimage_inter_target e g.isClosed_coneSet.isOpen_compl).mem_nhds hmem_cone,
    htr_an.deriv.continuousAt.eventually_ne htr_der_ne] with w hw_tr hw_cone hw_der
  have hcc := g.chartRho_coord_change e he e₀ he₀ (e.symm w)
    ⟨e.map_target hw_tr.2, hw_tr.1⟩ hw_cone.1
  rw [e.right_inv hw_tr.2] at hcc
  have hw_ball : tr w ∈ Metric.ball (0 : ℂ) r := by rw [← htg₀]; exact e₀.map_source hw_tr.1
  change g.chartRho e w = ‖deriv tr w‖⁻¹ * φ (tr w)
  rw [← hφ_eq (tr w) hw_ball]
  change g.chartRho e w = ‖deriv tr w‖⁻¹ * g.chartRho e₀ (e₀ (e.symm w))
  rw [hcc, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hw_der)]

private lemma fderiv_clm_comp_leftInv {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (Linv : G →L[ℝ] F) (hinv : ∀ y, Linv (L y) = y) (g : E → F) (w v : E) :
    fderiv ℝ (fun t ↦ L (g t)) w v = L (fderiv ℝ g w v) := by
  change fderiv ℝ (L ∘ g) w v = L (fderiv ℝ g w v)
  by_cases hdg : DifferentiableAt ℝ g w
  · rw [(L.hasFDerivAt.comp w hdg.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
  · have hnd : ¬ DifferentiableAt ℝ (L ∘ g) w := fun h ↦ hdg <| by
      have heq : g = Linv ∘ (L ∘ g) := funext fun t ↦ (hinv (g t)).symm
      rw [heq]; exact Linv.differentiableAt.comp w h
    simp [fderiv_zero_of_not_differentiableAt hdg, fderiv_zero_of_not_differentiableAt hnd]

private lemma complexPlanarLaplacian_const_mul (c : ℝ) (u : ℂ → ℝ) (z : ℂ) :
    Complex.planarLaplacian (fun w ↦ c * u w) z = c * Complex.planarLaplacian u z := by
  by_cases hc : c = 0
  · subst hc; simp [Complex.planarLaplacian_def]
  · let L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ c
    let Linv : ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ c⁻¹
    have hinv : ∀ y : ℝ, Linv (L y) = y := fun y ↦ by simp [L, Linv, inv_mul_cancel_left₀ hc]
    have h1 : (fun w : ℂ ↦ fderiv ℝ (fun t ↦ c * u t) w 1) = fun w ↦ L (fderiv ℝ u w 1) :=
      funext fun w ↦ fderiv_clm_comp_leftInv L Linv hinv u w 1
    have h2 : (fun w : ℂ ↦ fderiv ℝ (fun t ↦ c * u t) w Complex.I) =
        fun w ↦ L (fderiv ℝ u w Complex.I) :=
      funext fun w ↦ fderiv_clm_comp_leftInv L Linv hinv u w Complex.I
    rw [Complex.planarLaplacian_def, Complex.planarLaplacian_def, h1, h2,
      fderiv_clm_comp_leftInv L Linv hinv (fun w ↦ fderiv ℝ u w 1) z 1,
      fderiv_clm_comp_leftInv L Linv hinv (fun w ↦ fderiv ℝ u w Complex.I) z Complex.I]
    simp only [L, ContinuousLinearMap.lsmul_apply, smul_eq_mul]; ring

private lemma complexPlanarLaplacian_add_of_contDiffAt {u₁ u₂ : ℂ → ℝ} {z : ℂ}
    (h₁ : ContDiffAt ℝ 2 u₁ z) (h₂ : ContDiffAt ℝ 2 u₂ z) :
    Complex.planarLaplacian (fun w ↦ u₁ w + u₂ w) z =
      Complex.planarLaplacian u₁ z + Complex.planarLaplacian u₂ z := by
  have hnhds : ∀ {u : ℂ → ℝ}, ContDiffAt ℝ 2 u z → ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ u w :=
    fun hu ↦ ((hu.of_le (by simp : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp)).mono
      fun _ hw ↦ hw.differentiableAt (by simp)
  have hddir : ∀ {u : ℂ → ℝ} (v : ℂ), ContDiffAt ℝ 2 u z →
      DifferentiableAt ℝ (fun w ↦ fderiv ℝ u w v) z := fun v hu ↦
    ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp z
      (hu.fderiv_right one_add_one_eq_two.le)).differentiableAt one_ne_zero
  have h1 : (fun w ↦ fderiv ℝ (fun t ↦ u₁ t + u₂ t) w 1) =ᶠ[𝓝 z]
      fun w ↦ fderiv ℝ u₁ w 1 + fderiv ℝ u₂ w 1 :=
    (hnhds h₁).mp ((hnhds h₂).mono fun w hw₂ hw₁ ↦ by
      dsimp only; rw [fderiv_fun_add hw₁ hw₂, add_apply])
  have hI : (fun w ↦ fderiv ℝ (fun t ↦ u₁ t + u₂ t) w Complex.I) =ᶠ[𝓝 z]
      fun w ↦ fderiv ℝ u₁ w Complex.I + fderiv ℝ u₂ w Complex.I :=
    (hnhds h₁).mp ((hnhds h₂).mono fun w hw₂ hw₁ ↦ by
      dsimp only; rw [fderiv_fun_add hw₁ hw₂, add_apply])
  rw [Complex.planarLaplacian_def, Complex.planarLaplacian_def, Complex.planarLaplacian_def,
    h1.fderiv_eq, hI.fderiv_eq, fderiv_fun_add (hddir 1 h₁) (hddir 1 h₂),
    fderiv_fun_add (hddir Complex.I h₁) (hddir Complex.I h₂), add_apply, add_apply]
  ring

private lemma conicalPlanarLaplacian_ofReal_eq (u : ℂ → ℝ) (z : ℂ) :
    (PaperLib.ConicalSurface.planarLaplacian (fun w ↦ (u w : ℂ)) z).re =
      -Complex.planarLaplacian u z := by
  have hinv : ∀ y : ℝ, Complex.reCLM (Complex.ofRealCLM y) = y := fun y ↦ Complex.ofReal_re y
  have h2 : ∀ (g : ℂ → ℝ) (w v : ℂ),
      fderiv ℝ (fun t ↦ (g t : ℂ)) w v = ((fderiv ℝ g w v : ℝ) : ℂ) :=
    fun g w v ↦ fderiv_clm_comp_leftInv Complex.ofRealCLM Complex.reCLM hinv g w v
  have h1 : (fun w ↦ fderiv ℝ (fun t ↦ (u t : ℂ)) w 1) =
      fun w ↦ ((fderiv ℝ u w 1 : ℝ) : ℂ) := funext fun w ↦ h2 u w 1
  have hI : (fun w ↦ fderiv ℝ (fun t ↦ (u t : ℂ)) w Complex.I) =
      fun w ↦ ((fderiv ℝ u w Complex.I : ℝ) : ℂ) := funext fun w ↦ h2 u w Complex.I
  rw [PaperLib.ConicalSurface.planarLaplacian_def, Complex.planarLaplacian_def, h1, hI,
    h2 (fun w ↦ fderiv ℝ u w 1) z 1, h2 (fun w ↦ fderiv ℝ u w Complex.I) z Complex.I]
  simp

private lemma ne_zero_of_coe_mem_invChart {z : ℂ}
    (hz : (z : OnePoint ℂ) ∈ OnePoint.invChart.source) : z ≠ 0 := by
  rw [OnePoint.invChart_source] at hz; exact fun h ↦ hz (by simp [h])

private lemma exists_coe_of_mem_affineChart {x : OnePoint ℂ}
    (hx : x ∈ OnePoint.affineChart.source) : ∃ z : ℂ, x = (z : OnePoint ℂ) := by
  rw [OnePoint.affineChart_source] at hx
  induction x using OnePoint.rec with
  | infty => exact False.elim (hx rfl)
  | coe z => exact ⟨z, rfl⟩

private def spherePrimeFormNorm (g : ConicalConformalMetric (OnePoint ℂ))
    (x y : OnePoint ℂ) : ℝ := by
  classical
  exact if x = y ∨ x ∈ g.coneSet ∨ y ∈ g.coneSet then 0
  else x.elim (y.elim 0 fun w ↦
      1 / Real.sqrt (g.chartRho OnePoint.invChart 0 * g.chartRho OnePoint.affineChart w))
    fun z ↦ y.elim
      (1 / Real.sqrt (g.chartRho OnePoint.affineChart z * g.chartRho OnePoint.invChart 0))
      fun w ↦
        ‖z - w‖ / Real.sqrt (g.chartRho OnePoint.affineChart z * g.chartRho OnePoint.affineChart w)

private lemma spherePrimeFormNorm_eq_zero_of_diag_or_cone
    (g : ConicalConformalMetric (OnePoint ℂ)) (x y : OnePoint ℂ)
    (h : x = y ∨ x ∈ g.coneSet ∨ y ∈ g.coneSet) : spherePrimeFormNorm g x y = 0 := by
  classical
  dsimp only [spherePrimeFormNorm]; split_ifs; exacts [rfl, False.elim (by tauto)]

private lemma spherePrimeFormNorm_coe_coe (g : ConicalConformalMetric (OnePoint ℂ))
    {z w : ℂ} (hne : z ≠ w) (hz : (z : OnePoint ℂ) ∉ g.coneSet)
    (hw : (w : OnePoint ℂ) ∉ g.coneSet) :
    spherePrimeFormNorm g (z : OnePoint ℂ) (w : OnePoint ℂ) = ‖z - w‖ /
      Real.sqrt (g.chartRho OnePoint.affineChart z * g.chartRho OnePoint.affineChart w) := by
  classical
  have hne' : (z : OnePoint ℂ) ≠ (w : OnePoint ℂ) := fun h ↦ hne (OnePoint.coe_injective h)
  dsimp only [spherePrimeFormNorm]; split_ifs; exacts [False.elim (by tauto), rfl]

private lemma spherePrimeFormNorm_coe_infty (g : ConicalConformalMetric (OnePoint ℂ))
    {z : ℂ} (hz : (z : OnePoint ℂ) ∉ g.coneSet) (hi : (OnePoint.infty : OnePoint ℂ) ∉ g.coneSet) :
    spherePrimeFormNorm g (z : OnePoint ℂ) OnePoint.infty =
      1 / Real.sqrt (g.chartRho OnePoint.affineChart z * g.chartRho OnePoint.invChart 0) := by
  classical
  have hne : (z : OnePoint ℂ) ≠ OnePoint.infty := OnePoint.coe_ne_infty z
  dsimp only [spherePrimeFormNorm]; split_ifs; exacts [False.elim (by tauto), rfl]

private lemma spherePrimeFormNorm_infty_coe (g : ConicalConformalMetric (OnePoint ℂ))
    {w : ℂ} (hi : (OnePoint.infty : OnePoint ℂ) ∉ g.coneSet) (hw : (w : OnePoint ℂ) ∉ g.coneSet) :
    spherePrimeFormNorm g OnePoint.infty (w : OnePoint ℂ) =
      1 / Real.sqrt (g.chartRho OnePoint.invChart 0 * g.chartRho OnePoint.affineChart w) := by
  classical
  have hne : (OnePoint.infty : OnePoint ℂ) ≠ (w : OnePoint ℂ) := OnePoint.infty_ne_coe w
  dsimp only [spherePrimeFormNorm]; split_ifs; exacts [False.elim (by tauto), rfl]

private lemma spherePrimeFormNorm_symm (g : ConicalConformalMetric (OnePoint ℂ))
    (x y : OnePoint ℂ) : spherePrimeFormNorm g x y = spherePrimeFormNorm g y x := by
  by_cases h : x = y ∨ x ∈ g.coneSet ∨ y ∈ g.coneSet
  · rw [spherePrimeFormNorm_eq_zero_of_diag_or_cone g x y h,
      spherePrimeFormNorm_eq_zero_of_diag_or_cone g y x (by tauto)]
  · push Not at h; rcases h with ⟨hne, hx, hy⟩
    induction x using OnePoint.rec <;> induction y using OnePoint.rec
    · exact False.elim (hne rfl)
    · rw [spherePrimeFormNorm_infty_coe g hx hy, spherePrimeFormNorm_coe_infty g hy hx, mul_comm]
    · rw [spherePrimeFormNorm_coe_infty g hx hy, spherePrimeFormNorm_infty_coe g hy hx, mul_comm]
    · have hzw : _ ≠ _ := fun heq ↦ hne (congrArg _ heq)
      rw [spherePrimeFormNorm_coe_coe g hzw hx hy, spherePrimeFormNorm_coe_coe g hzw.symm hy hx,
        norm_sub_rev, mul_comm]

private lemma chartRho_affineChart_pos (g : ConicalConformalMetric (OnePoint ℂ)) {z : ℂ}
    (hz : (z : OnePoint ℂ) ∉ g.coneSet) : 0 < g.chartRho OnePoint.affineChart z := by
  have hsrc : (z : OnePoint ℂ) ∈ OnePoint.affineChart.source := by
    rw [OnePoint.affineChart_source]; exact OnePoint.coe_ne_infty z
  simpa only [OnePoint.affineChart_coe] using g.chartRho_pos OnePoint.affineChart
    (OnePoint.affineChart_mem_maximalAtlas (n := 1)) (z : OnePoint ℂ) hsrc hz

private lemma chartRho_invChart_zero_pos (g : ConicalConformalMetric (OnePoint ℂ))
    (hi : (OnePoint.infty : OnePoint ℂ) ∉ g.coneSet) : 0 < g.chartRho OnePoint.invChart 0 := by
  have hsrc : (OnePoint.infty : OnePoint ℂ) ∈ OnePoint.invChart.source := by
    rw [OnePoint.invChart_source]; exact OnePoint.infty_ne_coe 0
  simpa only [OnePoint.invChart_infty] using g.chartRho_pos OnePoint.invChart
    (OnePoint.invChart_mem_maximalAtlas (n := 1)) OnePoint.infty hsrc hi

private lemma spherePrimeFormNorm_pos (g : ConicalConformalMetric (OnePoint ℂ)) (x y : OnePoint ℂ)
    (hx : x ∉ g.coneSet) (hy : y ∉ g.coneSet) (hne : x ≠ y) :
    0 < spherePrimeFormNorm g x y := by
  induction x using OnePoint.rec <;> induction y using OnePoint.rec
  · exact False.elim (hne rfl)
  · rw [spherePrimeFormNorm_infty_coe g hx hy]
    exact one_div_pos.mpr (Real.sqrt_pos.mpr
      (mul_pos (chartRho_invChart_zero_pos g hx) (chartRho_affineChart_pos g hy)))
  · rw [spherePrimeFormNorm_coe_infty g hx hy]
    exact one_div_pos.mpr (Real.sqrt_pos.mpr
      (mul_pos (chartRho_affineChart_pos g hx) (chartRho_invChart_zero_pos g hy)))
  · have hzw : _ ≠ _ := fun h ↦ hne (congrArg _ h)
    rw [spherePrimeFormNorm_coe_coe g hzw hx hy]
    exact div_pos (norm_sub_pos_iff.mpr hzw) (Real.sqrt_pos.mpr
      (mul_pos (chartRho_affineChart_pos g hx) (chartRho_affineChart_pos g hy)))

private lemma chartRho_invChart_coe_eq (g : ConicalConformalMetric (OnePoint ℂ)) {z : ℂ}
    (hz0 : z ≠ 0) (hz_cone : (z : OnePoint ℂ) ∉ g.coneSet) :
    g.chartRho OnePoint.invChart z⁻¹ = (‖z‖ ^ 2)⁻¹ * g.chartRho OnePoint.affineChart z := by
  have hsrc : (z : OnePoint ℂ) ∈ OnePoint.affineChart.source ∩ OnePoint.invChart.source := by
    rw [OnePoint.affineChart_source, OnePoint.invChart_source]
    exact ⟨OnePoint.coe_ne_infty z, fun h ↦ hz0 (OnePoint.coe_injective h)⟩
  have hcc := g.chartRho_coord_change OnePoint.affineChart
    (OnePoint.affineChart_mem_maximalAtlas (n := 1))
    OnePoint.invChart (OnePoint.invChart_mem_maximalAtlas (n := 1)) (z : OnePoint ℂ) hsrc hz_cone
  have hder : deriv (OnePoint.invChart ∘ OnePoint.affineChart.symm) z = -(z ^ 2)⁻¹ := by
    rw [show OnePoint.invChart ∘ OnePoint.affineChart.symm = fun w : ℂ ↦ w⁻¹ by funext w; simp]
    exact (hasDerivAt_inv hz0).deriv
  rwa [OnePoint.affineChart_coe, OnePoint.invChart_coe, hder, norm_neg, norm_inv, norm_pow] at hcc

private lemma spherePrimeFormNorm_invChart_eq (g : ConicalConformalMetric (OnePoint ℂ))
    {x y : OnePoint ℂ} (hx_src : x ∈ OnePoint.invChart.source)
    (hy_src : y ∈ OnePoint.invChart.source) (hne : x ≠ y)
    (hx_cone : x ∉ g.coneSet) (hy_cone : y ∉ g.coneSet) :
    spherePrimeFormNorm g x y = ‖OnePoint.invChart x - OnePoint.invChart y‖ /
      Real.sqrt (g.chartRho OnePoint.invChart (OnePoint.invChart x) *
        g.chartRho OnePoint.invChart (OnePoint.invChart y)) := by
  have hsqrt_inv : ∀ (a b c : ℝ), 0 < a → 0 < b → 0 < c →
      1 / Real.sqrt (a * b) = c⁻¹ / Real.sqrt (a * ((c ^ 2)⁻¹ * b)) := fun a b c ha hb hc ↦ by
    rw [show a * ((c ^ 2)⁻¹ * b) = c⁻¹ ^ 2 * (a * b) by rw [inv_pow]; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hc).le]
    field_simp [hc.ne', (Real.sqrt_pos.mpr (mul_pos ha hb)).ne']
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => exact False.elim (hne rfl)
    | coe w =>
      have hw0 : w ≠ 0 := ne_zero_of_coe_mem_invChart hy_src
      rw [spherePrimeFormNorm_infty_coe g hx_cone hy_cone, OnePoint.invChart_infty,
        OnePoint.invChart_coe, zero_sub, norm_neg, norm_inv,
        chartRho_invChart_coe_eq g hw0 hy_cone]
      exact hsqrt_inv _ _ ‖w‖ (chartRho_invChart_zero_pos g hx_cone)
        (chartRho_affineChart_pos g hy_cone) (norm_pos_iff.mpr hw0)
  | coe z =>
    have hz0 : z ≠ 0 := ne_zero_of_coe_mem_invChart hx_src
    induction y using OnePoint.rec with
    | infty =>
      rw [spherePrimeFormNorm_coe_infty g hx_cone hy_cone, OnePoint.invChart_infty,
        OnePoint.invChart_coe, sub_zero, norm_inv, chartRho_invChart_coe_eq g hz0 hx_cone]
      simpa only [mul_comm (g.chartRho OnePoint.invChart 0)] using
        hsqrt_inv (g.chartRho OnePoint.invChart 0) (g.chartRho OnePoint.affineChart z)
          ‖z‖ (chartRho_invChart_zero_pos g hy_cone) (chartRho_affineChart_pos g hx_cone)
          (norm_pos_iff.mpr hz0)
    | coe w =>
      have hw0 : w ≠ 0 := ne_zero_of_coe_mem_invChart hy_src
      have hzw : z ≠ w := fun h ↦ hne (congrArg _ h)
      rw [spherePrimeFormNorm_coe_coe g hzw hx_cone hy_cone, OnePoint.invChart_coe,
        OnePoint.invChart_coe, chartRho_invChart_coe_eq g hz0 hx_cone,
        chartRho_invChart_coe_eq g hw0 hy_cone,
        show z⁻¹ - w⁻¹ = (w - z) / (z * w) by field_simp [hz0, hw0],
        norm_div, norm_mul, norm_sub_rev, show (‖z‖ ^ 2)⁻¹ * g.chartRho OnePoint.affineChart z *
          ((‖w‖ ^ 2)⁻¹ * g.chartRho OnePoint.affineChart w) = (‖z‖ * ‖w‖)⁻¹ ^ 2 *
          (g.chartRho OnePoint.affineChart z * g.chartRho OnePoint.affineChart w) by
        rw [inv_pow, mul_pow]; ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      have hden_pos := Real.sqrt_pos.mpr
        (mul_pos (chartRho_affineChart_pos g hx_cone) (chartRho_affineChart_pos g hy_cone))
      field_simp [(norm_ne_zero_iff.mpr hz0), (norm_ne_zero_iff.mpr hw0), hden_pos.ne']

private lemma spherePrimeFormNorm_conformal (g₁ g₂ : ConicalConformalMetric (OnePoint ℂ))
    (e₁ e₂ : OpenPartialHomeomorph (OnePoint ℂ) ℂ)
    (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ))
    (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ))
    (x : OnePoint ℂ) (hx : x ∈ e₁.source) (y : OnePoint ℂ) (hy : y ∈ e₂.source)
    (hx₁ : x ∉ g₁.coneSet) (hx₂ : x ∉ g₂.coneSet)
    (hy₁ : y ∉ g₁.coneSet) (hy₂ : y ∉ g₂.coneSet) :
    Real.sqrt (g₁.chartRho e₁ (e₁ x)) * Real.sqrt (g₁.chartRho e₂ (e₂ y)) *
        spherePrimeFormNorm g₁ x y =
      Real.sqrt (g₂.chartRho e₁ (e₁ x)) * Real.sqrt (g₂.chartRho e₂ (e₂ y)) *
        spherePrimeFormNorm g₂ x y := by
  by_cases hxy : x = y
  · rw [spherePrimeFormNorm_eq_zero_of_diag_or_cone g₁ x y (Or.inl hxy),
      spherePrimeFormNorm_eq_zero_of_diag_or_cone g₂ x y (Or.inl hxy), mul_zero, mul_zero]
  · let cPt : OnePoint ℂ → OpenPartialHomeomorph (OnePoint ℂ) ℂ :=
      fun p ↦ p.elim OnePoint.invChart fun _ ↦ OnePoint.affineChart
    have hcPt_atlas : ∀ p, cPt p ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ) := fun p ↦ by
      induction p using OnePoint.rec with
      | infty => exact OnePoint.invChart_mem_maximalAtlas (n := 1)
      | coe _ => exact OnePoint.affineChart_mem_maximalAtlas (n := 1)
    have hcPt_src : ∀ p, p ∈ (cPt p).source := fun p ↦ by
      induction p using OnePoint.rec with
      | infty =>
        change OnePoint.infty ∈ OnePoint.invChart.source
        rw [OnePoint.invChart_source]; exact OnePoint.infty_ne_coe 0
      | coe z =>
        change (z : OnePoint ℂ) ∈ OnePoint.affineChart.source
        rw [OnePoint.affineChart_source]; exact OnePoint.coe_ne_infty z
    have hcPt_pos : ∀ (g : ConicalConformalMetric (OnePoint ℂ)) (p : OnePoint ℂ),
        p ∉ g.coneSet → 0 < g.chartRho (cPt p) (cPt p p) := fun g p hp ↦
      g.chartRho_pos (cPt p) (hcPt_atlas p) p (hcPt_src p) hp
    have hcc : ∀ (g : ConicalConformalMetric (OnePoint ℂ))
        (e : OpenPartialHomeomorph (OnePoint ℂ) ℂ),
        e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ) → ∀ p : OnePoint ℂ,
        p ∈ e.source → p ∉ g.coneSet → g.chartRho e (e p) =
          ‖deriv (e ∘ (cPt p).symm) (cPt p p)‖ * g.chartRho (cPt p) (cPt p p) :=
      fun g e he p hsrc hp ↦
        g.chartRho_coord_change (cPt p) (hcPt_atlas p) e he p ⟨hcPt_src p, hsrc⟩ hp
    let num : OnePoint ℂ → OnePoint ℂ → ℝ :=
      fun a b ↦ a.elim (b.elim 0 fun _ ↦ 1) fun z ↦ b.elim 1 fun w ↦ ‖z - w‖
    have hrepr : ∀ (g : ConicalConformalMetric (OnePoint ℂ)),
        x ∉ g.coneSet → y ∉ g.coneSet → spherePrimeFormNorm g x y =
          num x y / Real.sqrt (g.chartRho (cPt x) (cPt x x) * g.chartRho (cPt y) (cPt y y)) := by
      intro g hxC hyC
      induction x using OnePoint.rec with
      | infty =>
        induction y using OnePoint.rec with
        | infty => exact False.elim (hxy rfl)
        | coe w =>
          rw [spherePrimeFormNorm_infty_coe g hxC hyC]
          change _ = 1 / Real.sqrt (g.chartRho OnePoint.invChart
            (OnePoint.invChart OnePoint.infty) *
            g.chartRho OnePoint.affineChart (OnePoint.affineChart (w : OnePoint ℂ)))
          rw [OnePoint.invChart_infty, OnePoint.affineChart_coe]
      | coe z =>
        induction y using OnePoint.rec with
        | infty =>
          rw [spherePrimeFormNorm_coe_infty g hxC hyC]
          change _ = 1 / Real.sqrt (g.chartRho OnePoint.affineChart
            (OnePoint.affineChart (z : OnePoint ℂ)) *
            g.chartRho OnePoint.invChart (OnePoint.invChart OnePoint.infty))
          rw [OnePoint.affineChart_coe, OnePoint.invChart_infty]
        | coe w =>
          have hzw : z ≠ w := fun h ↦ hxy (congrArg _ h)
          rw [spherePrimeFormNorm_coe_coe g hzw hxC hyC]
          change _ = ‖z - w‖ / Real.sqrt (g.chartRho OnePoint.affineChart
            (OnePoint.affineChart (z : OnePoint ℂ)) *
            g.chartRho OnePoint.affineChart (OnePoint.affineChart (w : OnePoint ℂ)))
          rw [OnePoint.affineChart_coe, OnePoint.affineChart_coe]
    have hcancel : ∀ (g : ConicalConformalMetric (OnePoint ℂ)), x ∉ g.coneSet → y ∉ g.coneSet →
        Real.sqrt (g.chartRho e₁ (e₁ x)) * Real.sqrt (g.chartRho e₂ (e₂ y)) *
          spherePrimeFormNorm g x y = Real.sqrt ‖deriv (e₁ ∘ (cPt x).symm) (cPt x x)‖ *
            Real.sqrt ‖deriv (e₂ ∘ (cPt y).symm) (cPt y y)‖ * num x y := fun g hxC hyC ↦ by
      have hx_pos := hcPt_pos g x hxC
      have hy_pos := hcPt_pos g y hyC
      rw [hcc g e₁ he₁ x hx hxC, hcc g e₂ he₂ y hy hyC, hrepr g hxC hyC,
        Real.sqrt_mul (norm_nonneg _), Real.sqrt_mul (norm_nonneg _), Real.sqrt_mul hx_pos.le]
      have hden : Real.sqrt (g.chartRho (cPt x) (cPt x x)) *
          Real.sqrt (g.chartRho (cPt y) (cPt y y)) ≠ 0 :=
        (mul_pos (Real.sqrt_pos.mpr hx_pos) (Real.sqrt_pos.mpr hy_pos)).ne'
      field_simp [hden]
    exact (hcancel g₁ hx₁ hy₁).trans (hcancel g₂ hx₂ hy₂).symm

private lemma spherePrimeFormNorm_diag (g : ConicalConformalMetric (OnePoint ℂ))
    (hg : g.IsSmoothConicalMetric) {y : OnePoint ℂ} (hy : y ∉ g.coneSet) :
    Tendsto (fun x : OnePoint ℂ ↦ spherePrimeFormNorm g x y / g.geodesicDist x y)
      (𝓝[≠] y) (𝓝 1) := by
  have hdiag_aux : ∀ (c : OpenPartialHomeomorph (OnePoint ℂ) ℂ),
      c ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ) → y ∈ c.source →
      (∀ᶠ x in 𝓝[≠] y, x ∈ c.source ∧ x ∉ g.coneSet ∧ spherePrimeFormNorm g x y =
        ‖c x - c y‖ / Real.sqrt (g.chartRho c (c x) * g.chartRho c (c y))) →
      Tendsto (fun x : OnePoint ℂ ↦ spherePrimeFormNorm g x y / g.geodesicDist x y)
        (𝓝[≠] y) (𝓝 1) := by
    intro c hc hy_src hev
    have hinv_dist : Tendsto (fun x : OnePoint ℂ ↦
        (‖c x - c y‖ / g.chartRho c (c y)) / g.geodesicDist x y) (𝓝[≠] y) (𝓝 1) := by
      simpa only [inv_div, inv_one] using
        (g.geodesicDist_chart_asymp c hc y hy_src hy).inv₀ one_ne_zero
    have hrho_x : Tendsto (fun x : OnePoint ℂ ↦ g.chartRho c (c x))
        (𝓝[≠] y) (𝓝 (g.chartRho c (c y))) :=
      ((chartRho_contDiffAt g hg hc hy_src hy).continuousAt.comp
        (c.continuousAt hy_src)).tendsto.mono_left nhdsWithin_le_nhds
    have hy_pos : 0 < g.chartRho c (c y) := g.chartRho_pos c hc y hy_src hy
    have ht : Tendsto (fun x : OnePoint ℂ ↦
        Real.sqrt (g.chartRho c (c y)) / Real.sqrt (g.chartRho c (c x))) (𝓝[≠] y)
        (𝓝 (Real.sqrt (g.chartRho c (c y)) / Real.sqrt (g.chartRho c (c y)))) :=
      tendsto_const_nhds.div hrho_x.sqrt (Real.sqrt_pos.mpr hy_pos).ne'
    rw [div_self (Real.sqrt_pos.mpr hy_pos).ne'] at ht
    have hmul : Tendsto (fun x : OnePoint ℂ ↦
        (‖c x - c y‖ / g.chartRho c (c y)) / g.geodesicDist x y *
          (Real.sqrt (g.chartRho c (c y)) / Real.sqrt (g.chartRho c (c x))))
        (𝓝[≠] y) (𝓝 1) := by
      simpa only [one_mul] using hinv_dist.mul ht
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hev] with x hx_ne ⟨hx_src, hx_cone, hform⟩
    have hx_pos := g.chartRho_pos c hc x hx_src hx_cone
    have hd_pos := g.geodesicDist_pos_of_ne x y hx_ne
    rw [hform, Real.sqrt_mul hx_pos.le]
    field_simp [(Real.sqrt_pos.mpr hx_pos).ne', (Real.sqrt_pos.mpr hy_pos).ne',
      hd_pos.ne', hy_pos.ne']
    rw [Real.sq_sqrt hy_pos.le]
  induction y using OnePoint.rec with
  | infty =>
    have hinf_src : (OnePoint.infty : OnePoint ℂ) ∈ OnePoint.invChart.source := by
      rw [OnePoint.invChart_source]; exact OnePoint.infty_ne_coe 0
    refine hdiag_aux OnePoint.invChart (OnePoint.invChart_mem_maximalAtlas (n := 1)) hinf_src ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (OnePoint.invChart.open_source.mem_nhds hinf_src),
      nhdsWithin_le_nhds (g.isClosed_coneSet.isOpen_compl.mem_nhds hy)] with x hx_ne hx_src hx_cone
    exact ⟨hx_src, hx_cone, spherePrimeFormNorm_invChart_eq g hx_src hinf_src hx_ne hx_cone hy⟩
  | coe y₀ =>
    have hy_src : (y₀ : OnePoint ℂ) ∈ OnePoint.affineChart.source := by
      rw [OnePoint.affineChart_source]; exact OnePoint.coe_ne_infty y₀
    refine hdiag_aux OnePoint.affineChart (OnePoint.affineChart_mem_maximalAtlas (n := 1)) hy_src ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (OnePoint.affineChart.open_source.mem_nhds hy_src),
      nhdsWithin_le_nhds (g.isClosed_coneSet.isOpen_compl.mem_nhds hy)] with x hx_ne hx_src hx_cone
    obtain ⟨z, rfl⟩ := exists_coe_of_mem_affineChart hx_src
    have hzw : z ≠ y₀ := fun h ↦ hx_ne (by simp [h])
    refine ⟨hx_src, hx_cone, ?_⟩
    rw [spherePrimeFormNorm_coe_coe g hzw hx_cone hy]; simp only [OnePoint.affineChart_coe]

private lemma spherePrimeFormNorm_chart_near (g : ConicalConformalMetric (OnePoint ℂ))
    {x y : OnePoint ℂ} (hyC : y ∉ g.coneSet) (hne : x ≠ y) :
    ∃ (c : OpenPartialHomeomorph (OnePoint ℂ) ℂ) (N : ℂ → ℂ) (C : ℝ),
      c ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ) ∧ x ∈ c.source ∧
      AnalyticOnNhd ℂ N univ ∧ N (c x) ≠ 0 ∧ 0 < C ∧
      ∀ q ∈ c.source, q ∉ g.coneSet → q ≠ y →
        spherePrimeFormNorm g q y = ‖N (c q)‖ / Real.sqrt (g.chartRho c (c q) * C) := by
  induction x using OnePoint.rec with
  | infty =>
    have hinf_src : (OnePoint.infty : OnePoint ℂ) ∈ OnePoint.invChart.source := by
      rw [OnePoint.invChart_source]; exact OnePoint.infty_ne_coe 0
    induction y using OnePoint.rec with
    | infty => exact False.elim (hne rfl)
    | coe y₀ =>
      by_cases hy0 : y₀ = 0
      · subst hy0
        refine ⟨OnePoint.invChart, fun _ ↦ 1, g.chartRho OnePoint.affineChart 0,
          OnePoint.invChart_mem_maximalAtlas (n := 1), hinf_src, analyticOnNhd_const,
          one_ne_zero, chartRho_affineChart_pos g hyC, fun q hq hqC _ ↦ ?_⟩
        rw [norm_one]
        induction q using OnePoint.rec with
        | infty => rw [spherePrimeFormNorm_infty_coe g hqC hyC, OnePoint.invChart_infty]
        | coe z =>
          have hz0 : z ≠ 0 := ne_zero_of_coe_mem_invChart hq
          rw [spherePrimeFormNorm_coe_coe g hz0 hqC hyC, sub_zero, OnePoint.invChart_coe,
            chartRho_invChart_coe_eq g hz0 hqC,
            show (‖z‖ ^ 2)⁻¹ * g.chartRho OnePoint.affineChart z *
                g.chartRho OnePoint.affineChart 0 = (‖z‖⁻¹) ^ 2 *
                (g.chartRho OnePoint.affineChart z * g.chartRho OnePoint.affineChart 0) by
              rw [inv_pow]; ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
          have hden := Real.sqrt_pos.mpr
            (mul_pos (chartRho_affineChart_pos g hqC) (chartRho_affineChart_pos g hyC))
          field_simp [(norm_ne_zero_iff.mpr hz0), hden.ne']
      · have hy_src : (y₀ : OnePoint ℂ) ∈ OnePoint.invChart.source := by
          rw [OnePoint.invChart_source]; exact fun h ↦ hy0 (OnePoint.coe_injective h)
        refine ⟨OnePoint.invChart, fun u ↦ u - y₀⁻¹, g.chartRho OnePoint.invChart y₀⁻¹,
          OnePoint.invChart_mem_maximalAtlas (n := 1), hinf_src,
          analyticOnNhd_id.sub analyticOnNhd_const, ?_, ?_, fun q hq hqC hqy ↦ ?_⟩
        · dsimp only; rw [OnePoint.invChart_infty, zero_sub, neg_ne_zero]; exact inv_ne_zero hy0
        · simpa only [OnePoint.invChart_coe] using
            g.chartRho_pos OnePoint.invChart (OnePoint.invChart_mem_maximalAtlas (n := 1))
              (y₀ : OnePoint ℂ) hy_src hyC
        · simpa only [OnePoint.invChart_coe] using
            spherePrimeFormNorm_invChart_eq g hq hy_src hqy hqC hyC
  | coe x₀ =>
    have hx_src : (x₀ : OnePoint ℂ) ∈ OnePoint.affineChart.source := by
      rw [OnePoint.affineChart_source]; exact OnePoint.coe_ne_infty x₀
    induction y using OnePoint.rec with
    | infty =>
      refine ⟨OnePoint.affineChart, fun _ ↦ 1, g.chartRho OnePoint.invChart 0,
        OnePoint.affineChart_mem_maximalAtlas (n := 1), hx_src, analyticOnNhd_const,
        one_ne_zero, chartRho_invChart_zero_pos g hyC, fun q hq hqC _ ↦ ?_⟩
      obtain ⟨z, rfl⟩ := exists_coe_of_mem_affineChart hq
      simpa only [norm_one, OnePoint.affineChart_coe] using spherePrimeFormNorm_coe_infty g hqC hyC
    | coe y₀ =>
      refine ⟨OnePoint.affineChart, fun u ↦ u - y₀, g.chartRho OnePoint.affineChart y₀,
        OnePoint.affineChart_mem_maximalAtlas (n := 1), hx_src,
        analyticOnNhd_id.sub analyticOnNhd_const, ?_, chartRho_affineChart_pos g hyC,
        fun q hq hqC hqy ↦ ?_⟩
      · dsimp only; rw [OnePoint.affineChart_coe]
        exact sub_ne_zero.mpr fun h ↦ hne (congrArg _ h)
      · obtain ⟨z, rfl⟩ := exists_coe_of_mem_affineChart hq
        have hzw : z ≠ y₀ := fun h ↦ hqy (congrArg _ h)
        simpa only [OnePoint.affineChart_coe] using spherePrimeFormNorm_coe_coe g hzw hqC hyC

private lemma spherePrimeFormNorm_local_repr (g : ConicalConformalMetric (OnePoint ℂ))
    {e : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ))
    {x : OnePoint ℂ} (hx : x ∈ e.source) {y : OnePoint ℂ}
    (hxC : x ∉ g.coneSet) (hyC : y ∉ g.coneSet) (hne : x ≠ y) :
    ∃ (U : Set ℂ) (φ N : ℂ → ℂ) (C : ℝ),
      IsOpen U ∧ e x ∈ U ∧ AnalyticOnNhd ℂ φ U ∧ AnalyticOnNhd ℂ N U ∧
      deriv φ (e x) ≠ 0 ∧ N (e x) ≠ 0 ∧ 0 < C ∧
      ∀ᶠ w in 𝓝 (e x),
        spherePrimeFormNorm g (e.symm w) y =
          ‖N w‖ / Real.sqrt (‖deriv φ w‖ * g.chartRho e w * C) := by
  obtain ⟨c, N₀, C, hc, hx_c, hN₀_an, hN₀_ne, hC_pos, hform⟩ :=
    spherePrimeFormNorm_chart_near g hyC hne
  let U : Set ℂ := e.symm ⁻¹' c.source ∩ e.target
  have hU : IsOpen U := isOpen_preimage_inter_target e c.open_source
  have hexU : e x ∈ U := ⟨by rw [mem_preimage, e.left_inv hx]; exact hx_c, e.map_source hx⟩
  let φ : ℂ → ℂ := c ∘ e.symm
  have hφ_an : AnalyticOnNhd ℂ φ U := transition_analyticOnNhd he hc
  have hN_an : AnalyticOnNhd ℂ (N₀ ∘ φ) U :=
    fun w hw ↦ (hN₀_an (φ w) (mem_univ _)).comp (hφ_an w hw)
  have hN_ne : (N₀ ∘ φ) (e x) ≠ 0 := by
    change N₀ (c (e.symm (e x))) ≠ 0; rwa [e.left_inv hx]
  refine ⟨U, φ, N₀ ∘ φ, C, hU, hexU, hφ_an, hN_an,
    deriv_transition_ne_zero he hc hx hx_c, hN_ne, hC_pos, ?_⟩
  filter_upwards [hU.mem_nhds hexU,
    (isOpen_preimage_inter_target e g.isClosed_coneSet.isOpen_compl).mem_nhds
      ⟨by rw [mem_preimage, e.left_inv hx]; exact hxC, e.map_source hx⟩,
    (isOpen_preimage_inter_target e isOpen_compl_singleton).mem_nhds
      ⟨by rw [mem_preimage, e.left_inv hx]; exact hne, e.map_source hx⟩] with w hwU hwC hwY
  have hcc := g.chartRho_coord_change e he c hc (e.symm w) ⟨e.map_target hwU.2, hwU.1⟩ hwC.1
  rw [e.right_inv hwU.2] at hcc
  rw [hform (e.symm w) hwU.1 hwC.1 hwY.1, hcc]; rfl

private lemma sphere_verlindePhi_local_log_eq (g : ConicalConformalMetric (OnePoint ℂ))
    (hg : g.IsSmoothConicalMetric) {e : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ))
    {x : OnePoint ℂ} (hx : x ∈ e.source) {y : OnePoint ℂ}
    (hxC : x ∉ g.coneSet) (hyC : y ∉ g.coneSet) (hne : x ≠ y) :
    ∃ (U : Set ℂ) (φ N : ℂ → ℂ) (C : ℝ),
      IsOpen U ∧ e x ∈ U ∧ AnalyticOnNhd ℂ φ U ∧ AnalyticOnNhd ℂ N U ∧
      deriv φ (e x) ≠ 0 ∧ N (e x) ≠ 0 ∧ 0 < C ∧
      (fun w : ℂ ↦ -(1 / (2 * Real.pi)) * Real.log (spherePrimeFormNorm g (e.symm w) y)) =ᶠ[𝓝 (e x)]
      fun w ↦ -(1 / (2 * Real.pi)) *
        ((Real.log ‖N w‖ + -(1 / 2 : ℝ) * Real.log ‖deriv φ w‖) +
          (-(1 / 2 : ℝ) * Real.log (g.chartRho e w) + -(1 / 2 : ℝ) * Real.log C)) := by
  obtain ⟨U, φ, N, C, hU, hexU, hφ_an, hN_an, hφ_der, hN_ne, hC_pos, hev⟩ :=
    spherePrimeFormNorm_local_repr g he hx hxC hyC hne
  refine ⟨U, φ, N, C, hU, hexU, hφ_an, hN_an, hφ_der, hN_ne, hC_pos, ?_⟩
  have hrho_cd := chartRho_contDiffAt g hg he hx hxC
  have hrho_pos := g.chartRho_pos e he x hx hxC
  filter_upwards [hev, (hN_an (e x) hexU).continuousAt.eventually_ne hN_ne,
    (hφ_an.deriv (e x) hexU).continuousAt.eventually_ne hφ_der,
    hrho_cd.continuousAt.eventually (Ioi_mem_nhds hrho_pos)] with w hw hNw hderw hrhow
  have hprod_pos : 0 < ‖deriv φ w‖ * g.chartRho e w * C := by positivity
  rw [hw, Real.log_div (norm_ne_zero_iff.mpr hNw) (Real.sqrt_pos.mpr hprod_pos).ne',
    Real.log_sqrt hprod_pos.le,
    Real.log_mul (mul_pos (norm_pos_iff.mpr hderw) hrhow).ne' hC_pos.ne',
    Real.log_mul (norm_ne_zero_iff.mpr hderw) hrhow.ne']
  ring

private lemma sphere_verlindePhi_contDiffAt (g : ConicalConformalMetric (OnePoint ℂ))
    (hg : g.IsSmoothConicalMetric) {e : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ))
    {x : OnePoint ℂ} (hx : x ∈ e.source) {y : OnePoint ℂ}
    (hxC : x ∉ g.coneSet) (hyC : y ∉ g.coneSet) (hne : x ≠ y) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ ↦
      -(1 / (2 * Real.pi)) * Real.log (spherePrimeFormNorm g (e.symm w) y)) (e x) := by
  obtain ⟨U, φ, N, C, _, hexU, hφ_an, hN_an, hφ_der, hN_ne, _, hev_log⟩ :=
    sphere_verlindePhi_local_log_eq g hg he hx hxC hyC hne
  have hlogN := contDiffAt_log_norm_of_analyticAt (hN_an (e x) hexU) hN_ne
  have hlogφ := contDiffAt_log_norm_of_analyticAt (hφ_an.deriv (e x) hexU) hφ_der
  have hlogρ := (chartRho_contDiffAt g hg he hx hxC).log (g.chartRho_pos e he x hx hxC).ne'
  refine (contDiffAt_const.mul ((hlogN.add (contDiffAt_const.mul hlogφ)).add
    ((contDiffAt_const.mul hlogρ).add contDiffAt_const))).congr_of_eventuallyEq hev_log

private lemma sphere_verlindePhi_laplacian_pde (g : ConicalConformalMetric (OnePoint ℂ))
    (hg : g.IsSmoothConicalMetric) {e : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ))
    {x : OnePoint ℂ} (hx : x ∈ e.source) {y : OnePoint ℂ}
    (hxC : x ∉ g.coneSet) (hyC : y ∉ g.coneSet) (hne : x ≠ y) :
    g.chartRho e (e x) ^ 2 * (PaperLib.ConicalSurface.planarLaplacian (fun w : ℂ ↦
      ((-(1 / (2 * Real.pi)) * Real.log (spherePrimeFormNorm g (e.symm w) y) : ℝ) : ℂ))
      (e x)).re = -g.gaussianCurvature x / (4 * Real.pi) := by
  obtain ⟨U, φ, N, C, hU, hexU, hφ_an, hN_an, hφ_der, hN_ne, _, hev_log⟩ :=
    sphere_verlindePhi_local_log_eq g hg he hx hxC hyC hne
  have hlogN_cd : ContDiffAt ℝ 2 (fun w ↦ Real.log ‖N w‖) (e x) :=
    (contDiffAt_log_norm_of_analyticAt (hN_an (e x) hexU) hN_ne).of_le (by simp)
  have hlogφ_cd : ContDiffAt ℝ 2 (fun w ↦ -(1 / 2 : ℝ) * Real.log ‖deriv φ w‖) (e x) :=
    (contDiffAt_const.mul (contDiffAt_log_norm_of_analyticAt
      (hφ_an.deriv (e x) hexU) hφ_der)).of_le (by simp)
  have hlogρ_cd : ContDiffAt ℝ 2 (fun w ↦ -(1 / 2 : ℝ) * Real.log (g.chartRho e w)) (e x) :=
    (contDiffAt_const.mul ((chartRho_contDiffAt g hg he hx hxC).log
      (g.chartRho_pos e he x hx hxC).ne')).of_le (by simp)
  have hΔN := Complex.planarLaplacian_log_norm_holo hU hN_an.differentiableOn hexU hN_ne
  have hΔφ := Complex.planarLaplacian_log_norm_holo hU hφ_an.deriv.differentiableOn hexU hφ_der
  have hΔ_real : Complex.planarLaplacian
      (fun w ↦ -(1 / (2 * Real.pi)) * Real.log (spherePrimeFormNorm g (e.symm w) y)) (e x) =
      (1 / (4 * Real.pi)) * Complex.planarLaplacian (fun w ↦ Real.log (g.chartRho e w)) (e x) := by
    rw [Complex.planarLaplacian_congr_of_eventuallyEq hev_log, complexPlanarLaplacian_const_mul,
      complexPlanarLaplacian_add_of_contDiffAt (hlogN_cd.add hlogφ_cd)
        (hlogρ_cd.add contDiffAt_const),
      complexPlanarLaplacian_add_of_contDiffAt hlogN_cd hlogφ_cd,
      complexPlanarLaplacian_add_of_contDiffAt hlogρ_cd contDiffAt_const,
      complexPlanarLaplacian_const_mul, complexPlanarLaplacian_const_mul,
      hΔN, hΔφ, Complex.planarLaplacian_const]
    ring
  rw [conicalPlanarLaplacian_ofReal_eq, hΔ_real, g.gaussianCurvature_chart_eq e he x hx hxC,
    conicalPlanarLaplacian_ofReal_eq (fun w ↦ Real.log (g.chartRho e w)) (e x)]
  ring

private lemma sphere_verlindePhi_cone_asymp (g : ConicalConformalMetric (OnePoint ℂ))
    (hg : g.IsSmoothConicalMetric) {p : OnePoint ℂ} (hpC : p ∈ g.coneSet)
    {e : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ))
    (hp : p ∈ e.source) (hep : e p = 0) {y : OnePoint ℂ} (hyC : y ∉ g.coneSet) :
    ∃ L : ℝ, Tendsto (fun z : ℂ ↦
      -(1 / (2 * Real.pi)) * Real.log (spherePrimeFormNorm g (e.symm z) y) +
        (g.coneOrder p / (4 * Real.pi)) * Real.log ‖z‖) (𝓝[≠] (0 : ℂ)) (𝓝 L) := by
  have hne_py : p ≠ y := fun h ↦ hyC (h ▸ hpC)
  obtain ⟨c, N₀, C, hc, hp_c, hN₀_an, hN₀_ne, hC_pos, hform⟩ :=
    spherePrimeFormNorm_chart_near g hyC hne_py
  obtain ⟨r, e₀, φ, hr, he₀, hp₀, hep₀, htg₀, hiso₀, hφ_sm, hφ_pos, heq₀, _⟩ := hg p
  let ψ : ℂ → ℂ := e₀ ∘ e.symm
  let χ : ℂ → ℂ := c ∘ e₀.symm
  let N : ℂ → ℂ := fun z ↦ N₀ (c (e.symm z))
  have h0_symm : e.symm 0 = p := by rw [← hep, e.left_inv hp]
  have hψ_an : AnalyticAt ℂ ψ 0 := by simpa only [hep] using transition_analyticAt he he₀ hp hp₀
  have hψ0 : ψ 0 = 0 := by dsimp [ψ]; rw [h0_symm, hep₀]
  have hψ_der_ne : deriv ψ 0 ≠ 0 := by
    simpa only [hep] using deriv_transition_ne_zero he he₀ hp hp₀
  have hχ_an : AnalyticAt ℂ χ 0 := by
    simpa only [hep₀] using transition_analyticAt he₀ hc hp₀ hp_c
  have hχ_der_ne : deriv χ 0 ≠ 0 := by
    simpa only [hep₀] using deriv_transition_ne_zero he₀ hc hp₀ hp_c
  have hφ_cont : ContinuousAt φ 0 :=
    hφ_sm.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hc_tr_an : AnalyticAt ℂ (c ∘ e.symm) 0 := by
    simpa only [hep] using transition_analyticAt he hc hp hp_c
  have hN_cont : ContinuousAt N 0 :=
    (hN₀_an ((c ∘ e.symm) 0) (mem_univ _)).continuousAt.comp
      (hc_tr_an.continuousAt : ContinuousAt (c ∘ e.symm) 0)
  have hN0 : N 0 ≠ 0 := by dsimp [N]; rwa [h0_symm]
  let L : ℝ := -(1 / (2 * Real.pi)) * Real.log ‖N 0‖ +
    (1 / (4 * Real.pi)) * Real.log (‖deriv χ 0‖ * φ 0 * C) -
    (g.coneOrder p / (4 * Real.pi)) * Real.log ‖deriv ψ 0‖
  refine ⟨L, ?_⟩
  have hN_tend : Tendsto (fun z : ℂ ↦ Real.log ‖N z‖) (𝓝[≠] 0) (𝓝 (Real.log ‖N 0‖)) :=
    (hN_cont.norm.log (norm_ne_zero_iff.mpr hN0)).tendsto.mono_left nhdsWithin_le_nhds
  have hφ0 : ContinuousAt φ (ψ 0) := by rw [hψ0]; exact hφ_cont
  have hφψ_cont : ContinuousAt (fun z : ℂ ↦ φ (ψ z)) 0 := hφ0.comp hψ_an.continuousAt
  have hχ0 : ContinuousAt (deriv χ) (ψ 0) := by rw [hψ0]; exact hχ_an.deriv.continuousAt
  have hχψ_cont : ContinuousAt (fun z : ℂ ↦ deriv χ (ψ z)) 0 := hχ0.comp hψ_an.continuousAt
  have hA_cont : ContinuousAt (fun z : ℂ ↦ ‖deriv χ (ψ z)‖ * φ (ψ z) * C) 0 :=
    (hχψ_cont.norm.mul hφψ_cont).mul continuousAt_const
  have hA0_pos : 0 < ‖deriv χ 0‖ * φ 0 * C :=
    mul_pos (mul_pos (norm_pos_iff.mpr hχ_der_ne) hφ_pos) hC_pos
  have hA_tend : Tendsto (fun z : ℂ ↦ Real.log (‖deriv χ (ψ z)‖ * φ (ψ z) * C))
      (𝓝[≠] 0) (𝓝 (Real.log (‖deriv χ 0‖ * φ 0 * C))) := by
    have hA0 : ‖deriv χ (ψ 0)‖ * φ (ψ 0) * C = ‖deriv χ 0‖ * φ 0 * C := by rw [hψ0]
    rw [← hA0]; exact (hA_cont.log (hA0 ▸ hA0_pos.ne')).tendsto.mono_left nhdsWithin_le_nhds
  have hslope_tend : Tendsto (fun z : ℂ ↦ ψ z / z) (𝓝[≠] 0) (𝓝 (deriv ψ 0)) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hψ_an.differentiableAt.hasDerivAt).congr fun z ↦ ?_
    simp [slope, hψ0, div_eq_inv_mul]
  have hlog_slope : Tendsto (fun z : ℂ ↦ Real.log ‖ψ z / z‖)
      (𝓝[≠] 0) (𝓝 (Real.log ‖deriv ψ 0‖)) :=
    hslope_tend.norm.log (norm_ne_zero_iff.mpr hψ_der_ne)
  have hcomb : Tendsto (fun z : ℂ ↦ -(1 / (2 * Real.pi)) * Real.log ‖N z‖ +
      (1 / (4 * Real.pi)) * Real.log (‖deriv χ (ψ z)‖ * φ (ψ z) * C) -
      (g.coneOrder p / (4 * Real.pi)) * Real.log ‖ψ z / z‖) (𝓝[≠] 0) (𝓝 L) :=
    ((hN_tend.const_mul _).add (hA_tend.const_mul _)).sub (hlog_slope.const_mul _)
  refine hcomb.congr' ?_
  have hev_mem : ∀ {s : Set (OnePoint ℂ)}, IsOpen s → p ∈ s →
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ e.symm ⁻¹' s ∩ e.target := fun {s} hs hps ↦ by
    have hmem : (0 : ℂ) ∈ e.symm ⁻¹' s ∩ e.target :=
      ⟨by rw [mem_preimage, h0_symm]; exact hps, by rw [← hep]; exact e.map_source hp⟩
    exact nhdsWithin_le_nhds ((isOpen_preimage_inter_target e hs).mem_nhds hmem)
  have hev_φ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), 0 < φ (ψ z) :=
    nhdsWithin_le_nhds (hφψ_cont.eventually (Ioi_mem_nhds
      (show 0 < (fun z ↦ φ (ψ z)) 0 from by dsimp only; rw [hψ0]; exact hφ_pos)))
  have hev_χ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), deriv χ (ψ z) ≠ 0 :=
    nhdsWithin_le_nhds (hχψ_cont.eventually_ne
      (show (fun z ↦ deriv χ (ψ z)) 0 ≠ 0 from by dsimp only; rw [hψ0]; exact hχ_der_ne))
  filter_upwards [self_mem_nhdsWithin, hev_mem c.open_source hp_c,
    hev_mem e₀.open_source hp₀, hev_mem isOpen_compl_singleton hne_py,
    nhdsWithin_le_nhds (hN_cont.eventually_ne hN0), hev_φ, hev_χ] with
    z (hz0 : z ≠ 0) hwc hwe₀ hwy hNz hφz hχz
  have hne_p : e.symm z ≠ p := fun h ↦ hz0 (by rw [← e.right_inv hwc.2, h, hep])
  have hcone_z : e.symm z ∉ g.coneSet := fun hc' ↦ hne_p (hiso₀ (e.symm z) hwe₀.1 hc')
  have hw_ball : ψ z ∈ Metric.ball (0 : ℂ) r := by rw [← htg₀]; exact e₀.map_source hwe₀.1
  have hψ_ne : ψ z ≠ 0 := fun h0 ↦ hne_p (by
    rw [← e₀.left_inv hwe₀.1, ← e₀.left_inv hp₀, show e₀ (e.symm z) = e₀ p from h0.trans hep₀.symm])
  have hcc := g.chartRho_coord_change e₀ he₀ c hc (e.symm z) ⟨hwe₀.1, hwc.1⟩ hcone_z
  have hrpow_pos := Real.rpow_pos_of_pos (norm_pos_iff.mpr hψ_ne) (g.coneOrder p)
  have hrho_e0 : g.chartRho e₀ (e₀ (e.symm z)) = ‖ψ z‖ ^ (-g.coneOrder p) * φ (ψ z) := by
    rw [Real.rpow_neg (norm_nonneg _)]
    exact (eq_inv_mul_iff_mul_eq₀ hrpow_pos.ne').mpr (heq₀ (ψ z) hw_ball hψ_ne)
  have hrho_c : g.chartRho c (c (e.symm z)) =
      ‖deriv χ (ψ z)‖ * (‖ψ z‖ ^ (-g.coneOrder p) * φ (ψ z)) := by
    change g.chartRho c (c (e.symm z)) =
      ‖deriv (c ∘ e₀.symm) (e₀ (e.symm z))‖ * (‖ψ z‖ ^ (-g.coneOrder p) * φ (ψ z))
    rw [hcc, hrho_e0]
  rw [hform (e.symm z) hwc.1 hcone_z hwy.1, hrho_c]
  have hB_pos := Real.rpow_pos_of_pos (norm_pos_iff.mpr hψ_ne) (-g.coneOrder p)
  have hA_pos : 0 < ‖deriv χ (ψ z)‖ * φ (ψ z) * C :=
    mul_pos (mul_pos (norm_pos_iff.mpr hχz) hφz) hC_pos
  rw [show ‖deriv χ (ψ z)‖ * (‖ψ z‖ ^ (-g.coneOrder p) * φ (ψ z)) * C =
        ‖ψ z‖ ^ (-g.coneOrder p) * (‖deriv χ (ψ z)‖ * φ (ψ z) * C) by ring,
    Real.log_div (norm_ne_zero_iff.mpr hNz) (Real.sqrt_pos.mpr (mul_pos hB_pos hA_pos)).ne',
    Real.log_sqrt (mul_pos hB_pos hA_pos).le, Real.log_mul hB_pos.ne' hA_pos.ne',
    Real.log_rpow (norm_pos_iff.mpr hψ_ne),
    norm_div, Real.log_div (norm_ne_zero_iff.mpr hψ_ne) (norm_ne_zero_iff.mpr hz0)]
  field_simp [Real.pi_ne_zero]; ring


/-- Explicit canonical `MarkedRiemannSurface` structure on the Riemann sphere `OnePoint ℂ`
(constructed under standard Lean axioms), with trivial surface group, empty `1`-form basis, zero
Bergman density, and prime-form metric ratio `|z - w| / √(ρ(z) ρ(w))` (extended to `∞` via
`OnePoint.invChart`). -/
def sphereMarkedRiemannSurface : MarkedRiemannSurface (OnePoint ℂ) := by
  have _ : SimplyConnectedSpace (OnePoint ℂ) := simplyConnected_onePoint_complex
  have _ : Subsingleton (TauCeti.SurfaceGroup.Orientable (TauCeti.surfaceGenus (OnePoint ℂ)) 0) :=
    subsingleton_orientable_zero
  have _ : Subsingleton (FundamentalGroup (OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ)) := inferInstance
  let abelZero : OnePoint ℂ → Fin (TauCeti.surfaceGenus (OnePoint ℂ)) → ℂ :=
    fun _ ↦ finGenusZeroElim
  have hhalf : ∀ (g : ConicalConformalMetric (OnePoint ℂ)) (x y : OnePoint ℂ),
      -(1 / (4 * Real.pi)) * (2 * Real.log (spherePrimeFormNorm g x y) -
        2 * Real.pi * abelPeriodQuadForm genusZeroPeriodMatrix (abelZero x - abelZero y)) =
        -(1 / (2 * Real.pi)) * Real.log (spherePrimeFormNorm g x y) := fun g x y ↦ by
    rw [abelPeriodQuadForm_genusZero TauCeti.surfaceGenus_onePoint_complex]; ring
  exact {
    periodMatrix := genusZeroPeriodMatrix
    basePoint := ((0 : ℂ) : OnePoint ℂ)
    cycleA := finGenusZeroElim
    cycleB := finGenusZeroElim
    fundamentalGroupEquiv :=
      { toFun := fun _ ↦ 1, invFun := fun _ ↦ 1,
        left_inv := fun _ ↦ Subsingleton.elim _ _, right_inv := fun _ ↦ Subsingleton.elim _ _,
        map_mul' := fun _ _ ↦ (mul_one 1).symm }
    fundamentalGroupEquiv_a := fun j ↦ finGenusZeroElim j
    fundamentalGroupEquiv_b := fun j ↦ finGenusZeroElim j
    fundamentalDomain := Set.univ
    fundamentalDomain_eq_compl_cycles := by
      rw [iUnion_eq_empty.mpr fun j ↦ finGenusZeroElim j, compl_empty]
    isOpen_fundamentalDomain := isOpen_univ
    simplyConnectedSpace_fundamentalDomain :=
      (Homeomorph.Set.univ (OnePoint ℂ)).toHomotopyEquiv.simplyConnectedSpace
    measure_compl_fundamentalDomain := fun g ↦ by simp
    abelForm := finGenusZeroElim
    abelForm_spanning := fun η ↦
      ⟨finGenusZeroElim, fun e he x hx ↦ by
        rw [abelForm_onePoint_zero η e he x hx]
        exact (Finset.sum_eq_zero fun j _ ↦ finGenusZeroElim j).symm⟩
    abelForm_a_period := fun j ↦ finGenusZeroElim j
    abelForm_b_period := fun j ↦ finGenusZeroElim j
    abelForm_riemannBilinear := fun _ _ j ↦ finGenusZeroElim j
    abelMapOn := abelZero
    abelMapOn_holomorphic := fun _ _ _ _ j ↦ finGenusZeroElim j
    abelForm_eq_deriv_abelMapOn := fun _ _ _ _ j ↦ finGenusZeroElim j
    abelMapOn_bounded := ⟨0, fun _ j ↦ finGenusZeroElim j⟩
    riemannConstantOn := fun _ ↦ finGenusZeroElim
    riemannConstantOn_sub := fun _ _ _ _ ↦ by ext j; exact finGenusZeroElim j
    riemannTheta_eq_zero_iff := fun hge ↦
      False.elim (by rw [TauCeti.surfaceGenus_onePoint_complex] at hge; omega)
    bergmanDensity := fun _ _ ↦ 0
    bergmanDensity_eq := fun g e _ x _ _ ↦ by
      rw [Finset.sum_eq_zero fun j _ ↦ finGenusZeroElim j, mul_zero]
    integral_bergmanDensity := fun g _ ↦
      ⟨by simpa only using g.integrableOnSurface_const 0, by
        rw [g.integral_const_real, zero_mul, TauCeti.surfaceGenus_onePoint_complex, Nat.cast_zero]⟩
    metricPrimeFormNorm := spherePrimeFormNorm
    metricPrimeFormNorm_symm := spherePrimeFormNorm_symm
    metricPrimeFormNorm_eq_zero_of_diag_or_cone := spherePrimeFormNorm_eq_zero_of_diag_or_cone
    metricPrimeFormNorm_pos := spherePrimeFormNorm_pos
    metricPrimeFormNorm_conformal := spherePrimeFormNorm_conformal
    metricPrimeFormNorm_diag := fun g hg y _ hy ↦ spherePrimeFormNorm_diag g hg hy
    verlindePhi_continuousOn := fun g hg y hy ↦ by
      simp_rw [hhalf]
      intro x hx
      simp only [mem_compl_iff, mem_union, mem_singleton_iff, not_or] at hx
      let e := chartAt ℂ x
      have hc : ContinuousAt (fun z : OnePoint ℂ ↦
          -(1 / (2 * Real.pi)) * Real.log (spherePrimeFormNorm g (e.symm (e z)) y)) x :=
        (sphere_verlindePhi_contDiffAt g hg (IsManifold.chart_mem_maximalAtlas x)
          (mem_chart_source ℂ x) hx.1 hy hx.2).continuousAt.comp
          (e.continuousAt (mem_chart_source ℂ x))
      exact (hc.congr (Filter.mem_of_superset (e.open_source.mem_nhds (mem_chart_source ℂ x))
        fun z hz ↦ by simp [e.left_inv hz])).continuousWithinAt
    verlindePhi_contDiffAt := fun g hg e he x hx y hxC hyC hne ↦ by
      simp_rw [hhalf]; exact (sphere_verlindePhi_contDiffAt g hg he hx hxC hyC hne).of_le (by simp)
    verlinde_laplacian_pde := fun g hg e he x hx y hxC hyC hne ↦ by
      simp_rw [hhalf]; rw [neg_zero, zero_sub]
      exact (sphere_verlindePhi_laplacian_pde g hg he hx hxC hyC hne).trans (neg_div _ _)
    verlindePhi_diag := fun g hg y hy ↦ by
      simp_rw [hhalf]
      have hdiag := spherePrimeFormNorm_diag g hg hy
      have hlog : Tendsto (fun x : OnePoint ℂ ↦ -(1 / (2 * Real.pi)) *
          Real.log (spherePrimeFormNorm g x y / g.geodesicDist x y)) (𝓝[≠] y) (𝓝 0) := by
        simpa only [Real.log_one, mul_zero] using (hdiag.log one_ne_zero).const_mul _
      refine hlog.congr' ?_
      filter_upwards [self_mem_nhdsWithin, hdiag.eventually (Ioi_mem_nhds zero_lt_one)] with
        x hx_ne hquot
      have hd_pos := g.geodesicDist_pos_of_ne x y hx_ne
      have hR_pos : 0 < spherePrimeFormNorm g x y := by
        simpa only [div_mul_cancel₀ _ hd_pos.ne'] using mul_pos hquot hd_pos
      rw [Real.log_div hR_pos.ne' hd_pos.ne']; ring
    verlindePhi_cone_asymp := fun g hg p hpC e he hp hep y hyC ↦ by
      simp_rw [hhalf]; exact sphere_verlindePhi_cone_asymp g hg hpC he hp hep hyC
  }

end PaperLib.ConicalSurface
