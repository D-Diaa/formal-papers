module

public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.Analysis.PDE.SubgraphCalculus.Basic
public import PaperLib.Analysis.PDE.SubgraphCalculus.PlanarIntegral
public import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Moving-Limit Leibniz Rules, Subgraph Divergence Theorem, and Green's Identities

This module establishes one-dimensional, horizontal-spatial, and temporal moving-limit Leibniz
differentiation rules, the vertical-column and global three-dimensional subgraph divergence
theorem over horizontally unbounded subgraphs `subgraphSet h η`, scalar partial-derivative
integrations on subgraphs, and Green's first and second identities on subgraphs.

## Main declarations

* Moving-limit Leibniz differentiation (`SubgraphCalculus`):
  `SubgraphCalculus.hasDerivAt_intervalIntegral_movingUpper`,
  `SubgraphCalculus.deriv_intervalIntegral_movingUpper`,
  `SubgraphCalculus.columnIntegral`, `SubgraphCalculus.columnIntegral_def`,
  `SubgraphCalculus.columnIntegral_apply`, `SubgraphCalculus.hasFDerivAt_columnIntegral`,
  `SubgraphCalculus.partialDeriv_columnIntegral`, `SubgraphCalculus.contDiffOn_columnIntegral`,
  `SubgraphCalculus.hasDerivAt_time_columnIntegral`, `SubgraphCalculus.deriv_time_columnIntegral`.
* Subgraph divergence theorem (`SubgraphCalculus`):
  `SubgraphCalculus.depthFlux`, `SubgraphCalculus.depthFlux_def`,
  `SubgraphCalculus.depthFlux_apply`, `SubgraphCalculus.contDiff_depthFlux`,
  `SubgraphCalculus.integral_spatialDiv_vertical_eq`,
  `SubgraphCalculus.integrableOn_spatialDiv_of_partialDeriv`,
  `SubgraphCalculus.integral_spatialDiv_depthFlux_eq_zero`,
  `SubgraphCalculus.integral_spatialDiv_subgraphSet_eq_combined`,
  `SubgraphCalculus.integral_spatialDiv_subgraphSet_eq_split`,
  `SubgraphCalculus.integral_spatialDiv_subgraphSet_eq_surfaceFlux_of_bottom_zero`,
  `SubgraphCalculus.integral_partialDeriv_horiz_subgraphSet`,
  `SubgraphCalculus.integral_partialDeriv_two_subgraphSet`.
* Subgraph Green's identities (`SubgraphCalculus`):
  `SubgraphCalculus.spatialDiv_smul_spatialGrad_sub`,
  `SubgraphCalculus.spatialDiv_smul_spatialGrad_sub_eq_zero`,
  `SubgraphCalculus.subgraph_green_first_identity`,
  `SubgraphCalculus.subgraph_green_first_identity_of_harmonic`,
  `SubgraphCalculus.subgraph_dirichlet_energy_eq_surfaceFlux`,
  `SubgraphCalculus.subgraph_green_second_identity`,
  `SubgraphCalculus.subgraph_green_second_identity_of_harmonic`.
-/

@[expose] public section

noncomputable section

namespace SubgraphCalculus

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace TauCeti.PDE
open PaperLib.Analysis.PDE
open scoped ContDiff RealInnerProductSpace Topology

/-! ### 1. Moving-Limit Leibniz Rules -/

section MovingLeibniz

private lemma Icc_eps_subset_thickening (a b ε : ℝ) (hε : 0 < ε) :
    Set.Icc (min a b - ε / 2) (max a b + ε / 2) ⊆ Metric.thickening ε (Set.uIcc a b) := by
  intro z hz
  rw [Metric.mem_thickening_iff]
  by_cases hlt : z < min a b
  · refine ⟨min a b, ?_, ?_⟩
    · simp [Set.uIcc]
    · rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)]
      linarith [hz.1, hε]
  · push Not at hlt
    by_cases hgt : max a b < z
    · refine ⟨max a b, ?_, ?_⟩
      · simp [Set.uIcc]
      · rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
        linarith [hz.2, hε]
    · push Not at hgt
      exact ⟨z, ⟨hlt, hgt⟩, by simpa using hε⟩

/-- **1D moving-upper-limit Leibniz rule on open neighborhoods.** If `W ⊆ ℝ × ℝ` is open and
contains `{s₀} × uIcc a (b s₀)`, `g` and `∂₁ g` are jointly continuous on `W`, and `b` is
differentiable at `s₀`, then `s ↦ ∫ z in a..(b s), g s z` has derivative
`(∫ z in a..(b s₀), dg s₀ z) + g s₀ (b s₀) * deriv b s₀` at `s₀`. -/
theorem hasDerivAt_intervalIntegral_movingUpper
    {a s₀ : ℝ} {b : ℝ → ℝ} (hb : DifferentiableAt ℝ b s₀)
    {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hW_mem : ∀ z ∈ Set.uIcc a (b s₀), (s₀, z) ∈ W)
    {g dg : ℝ → ℝ → ℝ}
    (hg_cont : ContinuousOn (Function.uncurry g) W)
    (hdg_cont : ContinuousOn (Function.uncurry dg) W)
    (hdg : ∀ p ∈ W, HasDerivAt (fun s ↦ g s p.2) (dg p.1 p.2) p.1) :
    HasDerivAt (fun s ↦ ∫ z in a..(b s), g s z)
      ((∫ z in a..(b s₀), dg s₀ z) + g s₀ (b s₀) * deriv b s₀) s₀ := by
  have hI_sub : ({s₀} ×ˢ Set.uIcc a (b s₀)) ⊆ W := by
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    rw [Set.mem_singleton_iff] at hs
    change s = s₀ at hs
    rw [hs]; exact hW_mem z hz
  obtain ⟨U, V, hU_open, hV_open, hs₀U, hI_V, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc hW hI_sub
  obtain ⟨δ, hδ_pos, hδU⟩ := Metric.isOpen_iff.mp hU_open s₀ (hs₀U rfl)
  obtain ⟨ε, hε_pos, hεV⟩ := isCompact_uIcc.exists_thickening_subset_open hV_open hI_V
  let δ₁ : ℝ := δ / 2
  have hδ₁_pos : 0 < δ₁ := half_pos hδ_pos
  let A : ℝ := min a (b s₀) - ε / 2
  let B : ℝ := max a (b s₀) + ε / 2
  have hAB_sub := Icc_eps_subset_thickening a (b s₀) ε hε_pos
  have hIcc_U : Set.Icc (s₀ - δ₁) (s₀ + δ₁) ⊆ U := fun s hs ↦ by
    refine hδU ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp only [δ₁] at hs
    exact ⟨by linarith [hs.1, hδ_pos], by linarith [hs.2, hδ_pos]⟩
  have hmem_W : ∀ z ∈ Set.Icc A B, ∀ s ∈ Set.Icc (s₀ - δ₁) (s₀ + δ₁), (s, z) ∈ W :=
    fun z hz s hs ↦ hUV ⟨hIcc_U hs, hεV (hAB_sub hz)⟩
  let F : ℝ → ℝ → ℝ := fun z s ↦ g s z
  let Ft : ℝ → ℝ → ℝ := fun z s ↦ dg s z
  have hF_cont :
      ContinuousOn (Function.uncurry F) (Set.Icc A B ×ˢ Set.Icc (s₀ - δ₁) (s₀ + δ₁)) := by
    have hfun : Function.uncurry F = Function.uncurry g ∘ Prod.swap := rfl
    rw [hfun]
    exact hg_cont.comp continuous_swap.continuousOn fun ⟨z, s⟩ ⟨hz, hs⟩ ↦ hmem_W z hz s hs
  have hFt_cont : ContinuousOn (Function.uncurry Ft)
      (Set.Icc A B ×ˢ Set.Icc (s₀ - δ₁) (s₀ + δ₁)) := by
    have hfun : Function.uncurry Ft = Function.uncurry dg ∘ Prod.swap := rfl
    rw [hfun]
    exact hdg_cont.comp continuous_swap.continuousOn fun ⟨z, s⟩ ⟨hz, hs⟩ ↦ hmem_W z hz s hs
  have hderiv : ∀ z ∈ Set.Icc A B, ∀ s ∈ Set.Icc (s₀ - δ₁) (s₀ + δ₁),
      HasDerivAt (fun τ ↦ F z τ) (Ft z s) s := fun z hz s hs ↦ hdg (s, z) (hmem_W z hz s hs)
  have ha_mem : a ∈ Set.Icc A B := by
    dsimp only [A, B]
    exact ⟨by linarith [min_le_left a (b s₀), hε_pos], by linarith [le_max_left a (b s₀), hε_pos]⟩
  have hbs₀_int : b s₀ ∈ Set.Ioo A B := by
    dsimp only [A, B]
    exact ⟨by linarith [min_le_right a (b s₀), hε_pos],
      by linarith [le_max_right a (b s₀), hε_pos]⟩
  have hb_mem : ∀ᶠ s in 𝓝 s₀, b s ∈ Set.Icc A B :=
    hb.continuousAt.eventually_mem (mem_nhds_iff.mpr ⟨Set.Ioo A B, Set.Ioo_subset_Icc_self,
      isOpen_Ioo, hbs₀_int⟩)
  have hmain := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn hδ₁_pos hF_cont hFt_cont
    hderiv ha_mem hb_mem hb.hasDerivAt
  exact hmain.congr_deriv (by simp [F, Ft, add_comm])

/-- Derivative-value form of `hasDerivAt_intervalIntegral_movingUpper`. -/
theorem deriv_intervalIntegral_movingUpper
    {a s₀ : ℝ} {b : ℝ → ℝ} (hb : DifferentiableAt ℝ b s₀)
    {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hW_mem : ∀ z ∈ Set.uIcc a (b s₀), (s₀, z) ∈ W)
    {g dg : ℝ → ℝ → ℝ}
    (hg_cont : ContinuousOn (Function.uncurry g) W)
    (hdg_cont : ContinuousOn (Function.uncurry dg) W)
    (hdg : ∀ p ∈ W, HasDerivAt (fun s ↦ g s p.2) (dg p.1 p.2) p.1) :
    deriv (fun s ↦ ∫ z in a..(b s), g s z) s₀ =
      (∫ z in a..(b s₀), dg s₀ z) + g s₀ (b s₀) * deriv b s₀ :=
  (hasDerivAt_intervalIntegral_movingUpper hb hW hW_mem hg_cont hdg_cont hdg).deriv

/-- Vertical column integral `I_{h, η}(f)(xy) = ∫ z in (-h)..(η xy), f (xy₀, xy₁, z)`. -/
def columnIntegral (h : ℝ) (η : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (xy : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ z in (-h)..(η xy), f (embedPlanarVertical xy z)

theorem columnIntegral_def (h : ℝ) (η : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    columnIntegral h η f xy = ∫ z in (-h)..(η xy), f (embedPlanarVertical xy z) := rfl

@[simp, grind =]
theorem columnIntegral_apply (h : ℝ) (η : EuclideanSpace ℝ (Fin 2) → ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    columnIntegral h η f xy = ∫ z in (-h)..(η xy), f (embedPlanarVertical xy z) := rfl

private lemma uIcc_tube_compact_nbhd {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ}
    {xy : EuclideanSpace ℝ (Fin 2)} (hη_cont : ContinuousAt η xy)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (hseg : ∀ z ∈ Set.uIcc (-h) (η xy), embedPlanarVertical xy z ∈ U) :
    ∃ r > 0, ∃ A B : ℝ, (-h) ∈ Set.Icc A B ∧ η xy ∈ Set.Ioo A B ∧
      (∀ w ∈ Metric.closedBall xy r, η w ∈ Set.Icc A B) ∧
      ∀ w ∈ Metric.closedBall xy r, ∀ z ∈ Set.Icc A B, embedPlanarVertical w z ∈ U := by
  let S : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := {xy} ×ˢ Set.uIcc (-h) (η xy)
  have hS_sub : S ⊆ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      embedPlanarVertical p.1 p.2) ⁻¹' U := by
    rintro ⟨w, z⟩ ⟨hw, hz⟩
    rw [Set.mem_singleton_iff] at hw
    rw [Set.mem_preimage, hw]
    exact hseg z hz
  have hpre_open : IsOpen ((fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      embedPlanarVertical p.1 p.2) ⁻¹' U) :=
    hU.preimage planarVerticalEquiv.continuous
  obtain ⟨U₀, V₀, hU₀_open, hV₀_open, hxyU₀, hIV₀, hprod⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc hpre_open hS_sub
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.isOpen_iff.mp hU₀_open xy (hxyU₀ rfl)
  obtain ⟨ε, hε_pos, hεV₀⟩ := isCompact_uIcc.exists_thickening_subset_open hV₀_open hIV₀
  let A : ℝ := min (-h) (η xy) - ε / 2
  let B : ℝ := max (-h) (η xy) + ε / 2
  have hAB_sub := Icc_eps_subset_thickening (-h) (η xy) ε hε_pos
  have hη_Ioo : η xy ∈ Set.Ioo A B := by
    dsimp only [A, B]
    exact ⟨by linarith [min_le_right (-h) (η xy), hε_pos],
      by linarith [le_max_right (-h) (η xy), hε_pos]⟩
  have ha_Icc : (-h) ∈ Set.Icc A B := by
    dsimp only [A, B]
    exact ⟨by linarith [min_le_left (-h) (η xy), hε_pos],
      by linarith [le_max_left (-h) (η xy), hε_pos]⟩
  have hmem_Ioo : Set.Ioo A B ∈ 𝓝 (η xy) := isOpen_Ioo.mem_nhds hη_Ioo
  obtain ⟨r₁, hr₁_pos, hr₁_mem⟩ := Metric.mem_nhds_iff.mp (hη_cont.preimage_mem_nhds hmem_Ioo)
  let r : ℝ := min (r₀ / 2) (r₁ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₀_pos) (half_pos hr₁_pos)
  refine ⟨r, hr_pos, A, B, ha_Icc, hη_Ioo, fun w hw ↦ ?_, fun w hw z hz ↦ ?_⟩
  · have hw1 : dist w xy < r₁ :=
      (Metric.mem_closedBall.mp hw).trans_lt
        (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₁_pos))
    exact Set.Ioo_subset_Icc_self (hr₁_mem hw1)
  · have hw0 : dist w xy < r₀ :=
      (Metric.mem_closedBall.mp hw).trans_lt
        (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀_pos))
    have hz_thick : z ∈ Metric.thickening ε (Set.uIcc (-h) (η xy)) := hAB_sub hz
    have hzV : z ∈ V₀ := hεV₀ hz_thick
    have hwU : w ∈ U₀ := hr₀_ball hw0
    exact hprod (Set.mk_mem_prod hwU hzV)

/-- Continuous linear embedding `v ↦ (v₀, v₁, 0)` from `EuclideanSpace ℝ (Fin 2)` into
`EuclideanSpace ℝ (Fin 3)`. -/
def embedPlanarCLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  planarVerticalEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)

theorem embedPlanarCLM_def :
    embedPlanarCLM =
      planarVerticalEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) := rfl

@[simp, grind =]
theorem embedPlanarCLM_apply (v : EuclideanSpace ℝ (Fin 2)) :
    embedPlanarCLM v = embedPlanarVertical v 0 := rfl

private lemma embedPlanarCLM_single (i : Fin 2) :
    embedPlanarCLM (EuclideanSpace.single i (1 : ℝ)) =
      EuclideanSpace.single i.castSucc (1 : ℝ) := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [embedPlanarCLM_apply, EuclideanSpace.single]

private lemma norm_embedPlanarVertical_le (v : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    ‖embedPlanarVertical v z‖ ≤ ‖v‖ + |z| := by
  have hsq : ‖embedPlanarVertical v z‖ ^ 2 ≤ (‖v‖ + |z|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, embedPlanarVertical_apply_zero,
      embedPlanarVertical_apply_one, embedPlanarVertical_apply_two, add_sq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sq_abs]
    nlinarith [norm_nonneg v, abs_nonneg z]
  have h1 : 0 ≤ ‖embedPlanarVertical v z‖ := norm_nonneg _
  have h2 : 0 ≤ ‖v‖ + |z| := by positivity
  nlinarith

private lemma embedPlanarVertical_sub (w xy : EuclideanSpace ℝ (Fin 2)) (z₁ z₂ : ℝ) :
    embedPlanarVertical w z₁ - embedPlanarVertical xy z₂ =
      embedPlanarVertical (w - xy) (z₁ - z₂) := by
  ext j; fin_cases j <;> simp [PiLp.sub_apply]

private lemma dist_embedPlanarVertical_le (w xy : EuclideanSpace ℝ (Fin 2)) (z₁ z₂ : ℝ) :
    dist (embedPlanarVertical w z₁) (embedPlanarVertical xy z₂) ≤ dist w xy + |z₁ - z₂| := by
  rw [dist_eq_norm, embedPlanarVertical_sub, dist_eq_norm]
  exact norm_embedPlanarVertical_le (w - xy) (z₁ - z₂)

private lemma continuousOn_pullback_fderiv_comp
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiffOn ℝ 1 f U)
    {K : Set (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hK : ∀ p ∈ K, embedPlanarVertical p.1 p.2 ∈ U) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      (fderiv ℝ f (embedPlanarVertical p.1 p.2)).comp embedPlanarCLM) K := by
  have hf' : ContinuousOn (fderiv ℝ f) U :=
    (hf.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr fun p hp ↦
      (fderivWithin_of_isOpen hU hp).symm
  have hcomp : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      fderiv ℝ f (embedPlanarVertical p.1 p.2)) K :=
    hf'.comp planarVerticalEquiv.continuous.continuousOn hK
  exact ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 3)) ℝ).flip embedPlanarCLM).continuous.comp_continuousOn hcomp

/-- **Horizontal Fréchet differentiability of the subgraph column integral `columnIntegral h η f`.**
Requires only pointwise Fréchet differentiability of `η` at `xy` and `C¹` regularity of `f` on an
open neighborhood `U` of the vertical segment
`{embedPlanarVertical xy z | z ∈ uIcc (-h) (η xy)}`. -/
theorem hasFDerivAt_columnIntegral
    {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ} {xy : EuclideanSpace ℝ (Fin 2)}
    (hη : DifferentiableAt ℝ η xy)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (hseg : ∀ z ∈ Set.uIcc (-h) (η xy), embedPlanarVertical xy z ∈ U)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiffOn ℝ 1 f U) :
    HasFDerivAt (columnIntegral h η f)
      ((∫ z in (-h)..(η xy), (fderiv ℝ f (embedPlanarVertical xy z)).comp embedPlanarCLM) +
        surfaceEval f η xy • fderiv ℝ η xy) xy := by
  obtain ⟨r, hr_pos, A, B, haAB, hη_Ioo, hη_AB, hK_sub⟩ :=
    uIcc_tube_compact_nbhd hη.continuousAt hU hseg
  let K : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := Metric.closedBall xy r ×ˢ Set.Icc A B
  have hK_comp : IsCompact K := (isCompact_closedBall xy r).prod isCompact_Icc
  let G : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    fun p ↦ (fderiv ℝ f (embedPlanarVertical p.1 p.2)).comp embedPlanarCLM
  have hG_cont : ContinuousOn G K :=
    continuousOn_pullback_fderiv_comp hU hf fun p hp ↦ hK_sub p.1 hp.1 p.2 hp.2
  have hG_unif :=
    Metric.uniformContinuousOn_iff.mp
      (hK_comp.uniformContinuousOn_of_continuous hG_cont)
  have hf_cont_pt : ContinuousAt f (embedPlanarVertical xy (η xy)) :=
    hf.continuousOn.continuousAt (hU.mem_nhds (hseg (η xy) Set.right_mem_uIcc))
  have hη_Icc : η xy ∈ Set.Icc A B := Set.Ioo_subset_Icc_self hη_Ioo
  have hF_int : ∀ w ∈ Metric.closedBall xy r, ∀ a b : ℝ, a ∈ Set.Icc A B → b ∈ Set.Icc A B →
      IntervalIntegrable (fun z ↦ f (embedPlanarVertical w z)) volume a b := by
    intro w hw a b ha hb
    have hcont : ContinuousOn (fun z ↦ f (embedPlanarVertical w z)) (Set.uIcc a b) :=
      hf.continuousOn.comp (planarVerticalEquiv.continuous.continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) (mapsTo_univ _ _))
        fun z hz ↦ hK_sub w hw z (Set.uIcc_subset_Icc ha hb hz)
    exact hcont.intervalIntegrable
  have hG_int : IntervalIntegrable (fun z ↦ G (xy, z)) volume (-h) (η xy) :=
    (hG_cont.comp (continuousOn_const.prodMk continuousOn_id) fun z hz ↦
      ⟨Metric.mem_closedBall_self hr_pos.le, Set.uIcc_subset_Icc haAB hη_Icc hz⟩).intervalIntegrable
  have hG_eval_int : ∀ k : EuclideanSpace ℝ (Fin 2),
      IntervalIntegrable (fun z ↦ G (xy, z) k) volume (-h) (η xy) := fun k ↦
    ((ContinuousLinearMap.apply ℝ ℝ k).continuous.comp_continuousOn
      (hG_cont.comp (continuousOn_const.prodMk continuousOn_id) fun z hz ↦
        ⟨Metric.mem_closedBall_self hr_pos.le,
          Set.uIcc_subset_Icc haAB hη_Icc hz⟩)).intervalIntegrable
  have hint_G_comm : ∀ k : EuclideanSpace ℝ (Fin 2),
      (∫ z in (-h)..(η xy), G (xy, z)) k = ∫ z in (-h)..(η xy), G (xy, z) k := fun k ↦
    ((ContinuousLinearMap.apply ℝ ℝ k).intervalIntegral_comp_comm hG_int).symm
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let ε₁ : ℝ := ε / (3 * (|η xy - (-h)| + 1))
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hG_unif ε₁ hε₁
  have hη_lip : ∀ᶠ w in 𝓝 xy, |η w - η xy| ≤ (‖fderiv ℝ η xy‖ + 1) * ‖w - xy‖ := by
    filter_upwards [Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp hη.hasFDerivAt)
      one_pos] with w hw
    rw [Real.norm_eq_abs, one_mul] at hw
    have hle : |fderiv ℝ η xy (w - xy)| ≤ ‖fderiv ℝ η xy‖ * ‖w - xy‖ :=
      (fderiv ℝ η xy).le_opNorm (w - xy)
    have htri : |η w - η xy| ≤
        |η w - η xy - fderiv ℝ η xy (w - xy)| + |fderiv ℝ η xy (w - xy)| := by
      simpa [sub_add_cancel] using
        abs_add_le (η w - η xy - fderiv ℝ η xy (w - xy)) (fderiv ℝ η xy (w - xy))
    linarith
  have hη_lin : ∀ᶠ w in 𝓝 xy,
      |surfaceEval f η xy * (η w - η xy - fderiv ℝ η xy (w - xy))| ≤ (ε / 3) * ‖w - xy‖ := by
    let ε₃ : ℝ := ε / (3 * (|surfaceEval f η xy| + 1))
    have hε₃ : 0 < ε₃ := by positivity
    filter_upwards [Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp hη.hasFDerivAt)
      hε₃] with w hw
    rw [Real.norm_eq_abs] at hw
    have hne : |surfaceEval f η xy| + 1 ≠ 0 := by positivity
    calc |surfaceEval f η xy * (η w - η xy - fderiv ℝ η xy (w - xy))|
        = |surfaceEval f η xy| * |η w - η xy - fderiv ℝ η xy (w - xy)| := abs_mul _ _
      _ ≤ |surfaceEval f η xy| * (ε₃ * ‖w - xy‖) := mul_le_mul_of_nonneg_left hw (abs_nonneg _)
      _ ≤ (|surfaceEval f η xy| + 1) * (ε₃ * ‖w - xy‖) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hε₃.le (norm_nonneg _))
      _ = (ε / 3) * ‖w - xy‖ := by dsimp [ε₃]; field_simp [hne]
  let ε₂ : ℝ := ε / (3 * (‖fderiv ℝ η xy‖ + 1))
  have hε₂ : 0 < ε₂ := by positivity
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hf_cont_pt ε₂ hε₂
  have hball_r : ∀ᶠ w in 𝓝 xy, w ∈ Metric.closedBall xy r := Metric.closedBall_mem_nhds xy hr_pos
  have hball_d1 : ∀ᶠ w in 𝓝 xy, dist w xy < δ₁ := Metric.ball_mem_nhds xy hδ₁_pos
  have hball_d2 : ∀ᶠ w in 𝓝 xy, dist w xy < δ₂ / 2 :=
    Metric.ball_mem_nhds xy (half_pos hδ₂_pos)
  have hη_close : ∀ᶠ w in 𝓝 xy, |η w - η xy| < δ₂ / 2 := by
    have : ∀ᶠ w in 𝓝 xy, dist (η w) (η xy) < δ₂ / 2 :=
      hη.continuousAt.eventually (Metric.ball_mem_nhds (η xy) (half_pos hδ₂_pos))
    simpa only [Real.dist_eq] using this
  filter_upwards [hball_r, hball_d1, hball_d2, hη_close, hη_lip, hη_lin] with
    w hw_r hw_d1 hw_d2 hη_cl hlip hlin
  have hsplit : columnIntegral h η f w - columnIntegral h η f xy -
      (((∫ z in (-h)..(η xy), G (xy, z)) + surfaceEval f η xy • fderiv ℝ η xy) (w - xy)) =
      (∫ z in (-h)..(η xy),
        (f (embedPlanarVertical w z) - f (embedPlanarVertical xy z) - G (xy, z) (w - xy))) +
      (∫ z in (η xy)..(η w), (f (embedPlanarVertical w z) - surfaceEval f η xy)) +
      surfaceEval f η xy * (η w - η xy - fderiv ℝ η xy (w - xy)) := by
    have hadj := (intervalIntegral.integral_add_adjacent_intervals
      (hF_int w hw_r (-h) (η xy) haAB hη_Icc)
      (hF_int w hw_r (η xy) (η w) hη_Icc (hη_AB w hw_r))).symm
    have hsub₁ := intervalIntegral.integral_sub
      ((hF_int w hw_r (-h) (η xy) haAB hη_Icc).sub
        (hF_int xy (Metric.mem_closedBall_self hr_pos.le) (-h) (η xy) haAB hη_Icc))
      (hG_eval_int (w - xy))
    have hsub₂ := intervalIntegral.integral_sub
      (hF_int w hw_r (-h) (η xy) haAB hη_Icc)
      (hF_int xy (Metric.mem_closedBall_self hr_pos.le) (-h) (η xy) haAB hη_Icc)
    have hsub₃ := intervalIntegral.integral_sub
      (hF_int w hw_r (η xy) (η w) hη_Icc (hη_AB w hw_r))
      (intervalIntegrable_const (c := surfaceEval f η xy))
    have hcst := intervalIntegral.integral_const (a := η xy) (b := η w) (surfaceEval f η xy)
    simp only [columnIntegral_apply, FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, hint_G_comm]
    rw [hadj, hsub₁, hsub₂, hsub₃, hcst, smul_eq_mul, mul_comm (η w - η xy) (surfaceEval f η xy)]
    ring
  have hE₁ : ‖∫ z in (-h)..(η xy),
      (f (embedPlanarVertical w z) - f (embedPlanarVertical xy z) - G (xy, z) (w - xy))‖ ≤
      (ε / 3) * ‖w - xy‖ := by
    have hpt : ∀ z ∈ Set.uIoc (-h) (η xy),
        ‖f (embedPlanarVertical w z) - f (embedPlanarVertical xy z) - G (xy, z) (w - xy)‖ ≤
          ε₁ * ‖w - xy‖ := by
      intro z hz
      have hz_Icc : z ∈ Set.Icc A B := Set.uIcc_subset_Icc haAB hη_Icc (Set.uIoc_subset_uIcc hz)
      let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ xy + t • (w - xy)
      have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall xy r := fun t ht ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm, show γ t - xy = t • (w - xy) by simp [γ],
          norm_smul, Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (Metric.mem_closedBall.mp hw_r)
      let φ : ℝ → ℝ := fun t ↦ f (embedPlanarVertical (γ t) z) - t * G (xy, z) (w - xy)
      have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt φ ((G (γ t, z) - G (xy, z)) (w - xy)) (Set.Icc 0 1) t := by
        intro t ht
        have hγ_d : HasDerivAt γ (w - xy) t := by
          simpa [γ] using ((hasDerivAt_id t).smul_const (w - xy)).const_add xy
        have hemb_d : HasDerivAt (fun τ ↦ embedPlanarVertical (γ τ) z)
            (embedPlanarCLM (w - xy)) t := by
          have hlin : (fun τ ↦ embedPlanarVertical (γ τ) z) =
              fun τ ↦ embedPlanarVertical (γ τ) 0 + embedPlanarVertical 0 z := by
            funext τ; ext j; fin_cases j <;> simp [PiLp.add_apply]
          rw [hlin]
          exact ((embedPlanarCLM.hasFDerivAt.comp_hasDerivAt t hγ_d).add_const _).congr_deriv rfl
        have hptU : embedPlanarVertical (γ t) z ∈ U := hK_sub (γ t) (hγ_mem t ht) z hz_Icc
        have hf_d : HasFDerivAt f (fderiv ℝ f (embedPlanarVertical (γ t) z))
            (embedPlanarVertical (γ t) z) :=
          ((hf.contDiffAt (hU.mem_nhds hptU)).differentiableAt one_ne_zero).hasFDerivAt
        have ht_mul : HasDerivAt (fun τ ↦ τ * G (xy, z) (w - xy)) (G (xy, z) (w - xy)) t := by
          simpa using (hasDerivAt_id t).mul_const (G (xy, z) (w - xy))
        exact ((hf_d.comp_hasDerivAt t hemb_d).sub ht_mul).hasDerivWithinAt.congr_deriv (by
          simp [G])
      have hφ_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖(G (γ t, z) - G (xy, z)) (w - xy)‖ ≤ ε₁ * ‖w - xy‖ := fun t ht ↦ by
        have hdist : dist (γ t, z) (xy, z) < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg), dist_eq_norm,
            show γ t - xy = t • (w - xy) by simp [γ], norm_smul, Real.norm_of_nonneg ht.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (dist_eq_norm w xy ▸ hw_d1)
        have hG_le : ‖G (γ t, z) - G (xy, z)‖ ≤ ε₁ := by
          rw [← dist_eq_norm]
          exact (hδ₁ (γ t, z) ⟨hγ_mem t ht, hz_Icc⟩ (xy, z)
            ⟨Metric.mem_closedBall_self hr_pos.le, hz_Icc⟩ hdist).le
        exact ((G (γ t, z) - G (xy, z)).le_opNorm (w - xy)).trans
          (mul_le_mul_of_nonneg_right hG_le (norm_nonneg _))
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ_deriv hφ_bound
        (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      have hmvt_eq : φ 1 - φ 0 =
          f (embedPlanarVertical w z) - f (embedPlanarVertical xy z) - G (xy, z) (w - xy) := by
        simp only [φ, γ, one_smul, zero_smul, add_zero, add_sub_cancel, one_mul, zero_mul,
          sub_zero]
        ring
      rw [hmvt_eq] at hmvt
      simpa using hmvt
    have hne : |η xy - (-h)| + 1 ≠ 0 := by positivity
    calc ‖∫ z in (-h)..(η xy),
          (f (embedPlanarVertical w z) - f (embedPlanarVertical xy z) - G (xy, z) (w - xy))‖
        ≤ ε₁ * ‖w - xy‖ * |η xy - (-h)| := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ ≤ ε₁ * (|η xy - (-h)| + 1) * ‖w - xy‖ := by nlinarith [norm_nonneg (w - xy), hε₁.le]
      _ = (ε / 3) * ‖w - xy‖ := by dsimp [ε₁]; field_simp [hne]
  have hE₂ : ‖∫ z in (η xy)..(η w), (f (embedPlanarVertical w z) - surfaceEval f η xy)‖ ≤
      (ε / 3) * ‖w - xy‖ := by
    have hpt₂ : ∀ z ∈ Set.uIoc (η xy) (η w), ‖f (embedPlanarVertical w z) - surfaceEval f η xy‖ ≤
        ε₂ := fun z hz ↦ by
      have hz_uIcc : z ∈ Set.uIcc (η xy) (η w) := Set.uIoc_subset_uIcc hz
      have hz_dist : |z - η xy| < δ₂ / 2 :=
        (abs_sub_left_of_mem_uIcc hz_uIcc).trans_lt hη_cl
      have hp_dist : dist (embedPlanarVertical w z) (embedPlanarVertical xy (η xy)) < δ₂ :=
        (dist_embedPlanarVertical_le w xy z (η xy)).trans_lt (by linarith)
      rw [← dist_eq_norm]
      exact (hδ₂ hp_dist).le
    have hne : ‖fderiv ℝ η xy‖ + 1 ≠ 0 := by positivity
    calc ‖∫ z in (η xy)..(η w), (f (embedPlanarVertical w z) - surfaceEval f η xy)‖
        ≤ ε₂ * |η w - η xy| := intervalIntegral.norm_integral_le_of_norm_le_const hpt₂
      _ ≤ ε₂ * ((‖fderiv ℝ η xy‖ + 1) * ‖w - xy‖) := mul_le_mul_of_nonneg_left hlip hε₂.le
      _ = (ε / 3) * ‖w - xy‖ := by dsimp [ε₂]; field_simp [hne]
  rw [Real.norm_eq_abs, hsplit]
  have htri₁ := abs_add_le
    ((∫ z in (-h)..(η xy),
      (f (embedPlanarVertical w z) - f (embedPlanarVertical xy z) - G (xy, z) (w - xy))) +
     (∫ z in (η xy)..(η w), (f (embedPlanarVertical w z) - surfaceEval f η xy)))
    (surfaceEval f η xy * (η w - η xy - fderiv ℝ η xy (w - xy)))
  have htri₂ := abs_add_le
    (∫ z in (-h)..(η xy),
      (f (embedPlanarVertical w z) - f (embedPlanarVertical xy z) - G (xy, z) (w - xy)))
    (∫ z in (η xy)..(η w), (f (embedPlanarVertical w z) - surfaceEval f η xy))
  rw [Real.norm_eq_abs] at hE₁ hE₂
  linarith

/-- **Horizontal spatial Leibniz rule on subgraphs (`partialDeriv` form).** Under the hypotheses of
`hasFDerivAt_columnIntegral`, for `i : Fin 2`, `∂_i (columnIntegral h η f) xy` equals
`(∫ z in (-h)..(η xy), ∂_{i.castSucc} f (xy, z)) + surfaceEval f η xy * ∂_i η xy`. -/
theorem partialDeriv_columnIntegral
    {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ} {xy : EuclideanSpace ℝ (Fin 2)}
    (hη : DifferentiableAt ℝ η xy)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (hseg : ∀ z ∈ Set.uIcc (-h) (η xy), embedPlanarVertical xy z ∈ U)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiffOn ℝ 1 f U) (i : Fin 2) :
    partialDeriv i (columnIntegral h η f) xy =
      (∫ z in (-h)..(η xy), partialDeriv i.castSucc f (embedPlanarVertical xy z)) +
        surfaceEval f η xy * partialDeriv i η xy := by
  have hfd := hasFDerivAt_columnIntegral hη hU hseg hf
  obtain ⟨r, hr_pos, A, B, haAB, hη_Ioo, _, hK_sub⟩ :=
    uIcc_tube_compact_nbhd hη.continuousAt hU hseg
  let G : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    fun p ↦ (fderiv ℝ f (embedPlanarVertical p.1 p.2)).comp embedPlanarCLM
  have hG_cont : ContinuousOn G (Metric.closedBall xy r ×ˢ Set.Icc A B) :=
    continuousOn_pullback_fderiv_comp hU hf fun p hp ↦ hK_sub p.1 hp.1 p.2 hp.2
  have hG_int : IntervalIntegrable (fun z ↦ G (xy, z)) volume (-h) (η xy) :=
    (hG_cont.comp (continuousOn_const.prodMk continuousOn_id) fun z hz ↦
      ⟨Metric.mem_closedBall_self hr_pos.le,
        Set.uIcc_subset_Icc haAB (Set.Ioo_subset_Icc_self hη_Ioo) hz⟩).intervalIntegrable
  have hcomm : (∫ z in (-h)..(η xy), G (xy, z)) (EuclideanSpace.single i (1 : ℝ)) =
      ∫ z in (-h)..(η xy), G (xy, z) (EuclideanSpace.single i (1 : ℝ)) :=
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).intervalIntegral_comp_comm
      hG_int).symm
  rw [partialDeriv_apply, hfd.fderiv]
  change (∫ z in (-h)..(η xy), G (xy, z)) (EuclideanSpace.single i (1 : ℝ)) +
      surfaceEval f η xy * fderiv ℝ η xy (EuclideanSpace.single i (1 : ℝ)) = _
  rw [hcomm, ← partialDeriv_apply i η xy]
  simp only [G, ContinuousLinearMap.comp_apply, embedPlanarCLM_single, ← partialDeriv_apply]

private lemma continuousAt_columnIntegral_fderiv
    {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsOpen Ω) (hη : ContDiffOn ℝ 1 η Ω)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (hseg : ∀ xy ∈ Ω, ∀ z ∈ Set.uIcc (-h) (η xy), embedPlanarVertical xy z ∈ U)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiffOn ℝ 1 f U)
    {xy₀ : EuclideanSpace ℝ (Fin 2)} (hxy₀ : xy₀ ∈ Ω) :
    ContinuousAt (fun w ↦
      (∫ z in (-h)..(η w), (fderiv ℝ f (embedPlanarVertical w z)).comp embedPlanarCLM) +
        surfaceEval f η w • fderiv ℝ η w) xy₀ := by
  have hη_cont : ContinuousAt η xy₀ := hη.continuousOn.continuousAt (hΩ.mem_nhds hxy₀)
  have hsurf_cont : ContinuousAt (surfaceEval f η) xy₀ :=
    ((continuousOn_surfaceEval hf.continuousOn hη.continuousOn
      fun w hw ↦ hseg w hw (η w) Set.right_mem_uIcc).continuousAt (hΩ.mem_nhds hxy₀))
  have hfderiv_η_cont : ContinuousAt (fderiv ℝ η) xy₀ := by
    have hcd : ContinuousOn (fderiv ℝ η) Ω :=
      (hη.continuousOn_fderivWithin hΩ.uniqueDiffOn le_rfl).congr fun w hw ↦
        (fderivWithin_of_isOpen hΩ hw).symm
    exact hcd.continuousAt (hΩ.mem_nhds hxy₀)
  have h_int_cont : ContinuousAt
      (fun w ↦ ∫ z in (-h)..(η w), (fderiv ℝ f (embedPlanarVertical w z)).comp embedPlanarCLM)
      xy₀ := by
    obtain ⟨r, hr_pos, A, B, haAB, hη_Ioo, hη_AB, hK_sub⟩ :=
      uIcc_tube_compact_nbhd hη_cont hU (hseg xy₀ hxy₀)
    let K : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := Metric.closedBall xy₀ r ×ˢ Set.Icc A B
    have hK_comp : IsCompact K := (isCompact_closedBall xy₀ r).prod isCompact_Icc
    let G : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      fun p ↦ (fderiv ℝ f (embedPlanarVertical p.1 p.2)).comp embedPlanarCLM
    have hG_cont : ContinuousOn G K :=
      continuousOn_pullback_fderiv_comp hU hf fun p hp ↦ hK_sub p.1 hp.1 p.2 hp.2
    obtain ⟨p₀, _, hp₀_max⟩ :=
      hK_comp.exists_isMaxOn ⟨(xy₀, -h), Metric.mem_closedBall_self hr_pos.le, haAB⟩
        (continuous_norm.comp_continuousOn hG_cont)
    let M : ℝ := ‖G p₀‖
    have hG_le : ∀ w ∈ Metric.closedBall xy₀ r, ∀ z ∈ Set.Icc A B, ‖G (w, z)‖ ≤ M :=
      fun w hw z hz ↦ isMaxOn_iff.mp hp₀_max (w, z) ⟨hw, hz⟩
    have hG_unif := Metric.uniformContinuousOn_iff.mp
      (hK_comp.uniformContinuousOn_of_continuous hG_cont)
    have hG_int_fn : ∀ w ∈ Metric.closedBall xy₀ r, ∀ a b : ℝ, a ∈ Set.Icc A B → b ∈ Set.Icc A B →
        IntervalIntegrable (fun z ↦ G (w, z)) volume a b := fun w hw a b ha hb ↦
      (hG_cont.comp (continuousOn_const.prodMk continuousOn_id) fun z hz ↦
        ⟨hw, Set.uIcc_subset_Icc ha hb hz⟩).intervalIntegrable
    rw [Metric.continuousAt_iff]
    intro ε hε
    have h_len : 0 < |η xy₀ - (-h)| + 1 := by positivity
    have hM1 : 0 < M + 1 := by positivity
    obtain ⟨δ₁, hδ₁, hunif⟩ := hG_unif (ε / (2 * (|η xy₀ - (-h)| + 1))) (by positivity)
    obtain ⟨δ₂, hδ₂, hη_δ₂⟩ := Metric.continuousAt_iff.mp hη_cont (ε / (2 * (M + 1)))
      (by positivity)
    refine ⟨min (min r δ₁) δ₂, lt_min (lt_min hr_pos hδ₁) hδ₂, fun w hw ↦ ?_⟩
    have hw_r : w ∈ Metric.closedBall xy₀ r :=
      Metric.mem_closedBall.mpr (le_trans hw.le (le_trans (min_le_left _ _) (min_le_left _ _)))
    have hw_d1 : dist w xy₀ < δ₁ :=
      lt_of_lt_of_le hw (le_trans (min_le_left _ _) (min_le_right _ _))
    have hw_d2 : dist w xy₀ < δ₂ := lt_of_lt_of_le hw (min_le_right _ _)
    have hη_Icc : η xy₀ ∈ Set.Icc A B := Set.Ioo_subset_Icc_self hη_Ioo
    have hsplit : (∫ z in (-h)..(η w), G (w, z)) - (∫ z in (-h)..(η xy₀), G (xy₀, z)) =
        (∫ z in (-h)..(η xy₀), (G (w, z) - G (xy₀, z))) + ∫ z in (η xy₀)..(η w), G (w, z) := by
      have hadj := (intervalIntegral.integral_add_adjacent_intervals
        (hG_int_fn w hw_r (-h) (η xy₀) haAB hη_Icc)
        (hG_int_fn w hw_r (η xy₀) (η w) hη_Icc (hη_AB w hw_r))).symm
      have hsub := (intervalIntegral.integral_sub
        (hG_int_fn w hw_r (-h) (η xy₀) haAB hη_Icc)
        (hG_int_fn xy₀ (Metric.mem_closedBall_self hr_pos.le) (-h) (η xy₀) haAB hη_Icc)).symm
      rw [hadj, add_sub_right_comm, hsub]
    have h1 : ‖∫ z in (-h)..(η xy₀), (G (w, z) - G (xy₀, z))‖ ≤
        (ε / (2 * (|η xy₀ - (-h)| + 1))) * |η xy₀ - (-h)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun z hz ↦ by
        have hz_Icc : z ∈ Set.Icc A B := Set.uIcc_subset_Icc haAB hη_Icc (Set.uIoc_subset_uIcc hz)
        rw [← dist_eq_norm]
        exact (hunif (w, z) ⟨hw_r, hz_Icc⟩ (xy₀, z)
          ⟨Metric.mem_closedBall_self hr_pos.le, hz_Icc⟩
          (by simpa [Prod.dist_eq] using hw_d1)).le
    have h2 : ‖∫ z in (η xy₀)..(η w), G (w, z)‖ ≤ M * |η w - η xy₀| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun z hz ↦
        hG_le w hw_r z (Set.uIcc_subset_Icc hη_Icc (hη_AB w hw_r) (Set.uIoc_subset_uIcc hz))
    have hb1 : (ε / (2 * (|η xy₀ - (-h)| + 1))) * |η xy₀ - (-h)| < ε / 2 :=
      calc (ε / (2 * (|η xy₀ - (-h)| + 1))) * |η xy₀ - (-h)|
          < (ε / (2 * (|η xy₀ - (-h)| + 1))) * (|η xy₀ - (-h)| + 1) :=
            mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = ε / 2 := by field_simp [h_len.ne']
    have hb2 : M * |η w - η xy₀| < ε / 2 :=
      calc M * |η w - η xy₀|
          ≤ (M + 1) * |η w - η xy₀| := by nlinarith [abs_nonneg (η w - η xy₀)]
        _ < (M + 1) * (ε / (2 * (M + 1))) :=
            mul_lt_mul_of_pos_left (Real.dist_eq (η w) (η xy₀) ▸ hη_δ₂ hw_d2) hM1
        _ = ε / 2 := by field_simp [hM1.ne']
    rw [dist_eq_norm, hsplit]
    linarith [norm_add_le (∫ z in (-h)..(η xy₀), (G (w, z) - G (xy₀, z)))
      (∫ z in (η xy₀)..(η w), G (w, z))]
  exact h_int_cont.add (hsurf_cont.smul hfderiv_η_cont)

/-- **`C¹` regularity of the subgraph column integral `columnIntegral h η f` on an open planar
set `Ω`.** -/
theorem contDiffOn_columnIntegral
    {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsOpen Ω) (hη : ContDiffOn ℝ 1 η Ω)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (hseg : ∀ xy ∈ Ω, ∀ z ∈ Set.uIcc (-h) (η xy), embedPlanarVertical xy z ∈ U)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiffOn ℝ 1 f U) :
    ContDiffOn ℝ 1 (columnIntegral h η f) Ω := by
  intro xy₀ hxy₀
  refine ContDiffAt.contDiffWithinAt ?_
  rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by rfl,
    contDiffAt_succ_iff_hasFDerivAt]
  let L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    fun w ↦ (∫ z in (-h)..(η w), (fderiv ℝ f (embedPlanarVertical w z)).comp embedPlanarCLM) +
      surfaceEval f η w • fderiv ℝ η w
  refine ⟨L, ⟨Ω, hΩ.mem_nhds hxy₀, fun w hw ↦ hasFDerivAt_columnIntegral
      ((hη.contDiffAt (hΩ.mem_nhds hw)).differentiableAt one_ne_zero) hU (hseg w hw) hf⟩, ?_⟩
  rw [Nat.cast_zero, contDiffAt_zero]
  exact ⟨Ω, hΩ.mem_nhds hxy₀, fun w hw ↦
    (continuousAt_columnIntegral_fderiv hΩ hη hU hseg hf hw).continuousWithinAt⟩

/-- **Temporal moving-surface Leibniz rule.** At fixed planar coordinates `xy`, if `τ ↦ η τ xy` is
differentiable at `t₀` and `(τ, z) ↦ f τ (xy, z)` and `(τ, z) ↦ ft τ (xy, z)` are jointly
continuous on an open neighborhood `W` of `{t₀} × uIcc (-h) (η t₀ xy)` with
`HasDerivAt (f · (xy, z)) (ft t (xy, z)) t` on `W`, then `t ↦ ∫ z in (-h)..(η t xy), f t (xy, z)`
has derivative `(∫ z in (-h)..(η t₀ xy), ft t₀ (xy, z)) + f t₀ (xy, η t₀ xy) * ∂_t η` at `t₀`. -/
theorem hasDerivAt_time_columnIntegral
    {h t₀ : ℝ} {xy : EuclideanSpace ℝ (Fin 2)}
    {η : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hη : DifferentiableAt ℝ (fun τ ↦ η τ xy) t₀)
    {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hW_mem : ∀ z ∈ Set.uIcc (-h) (η t₀ xy), (t₀, z) ∈ W)
    {f ft : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 (embedPlanarVertical xy p.2)) W)
    (hft_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ft p.1 (embedPlanarVertical xy p.2)) W)
    (hft : ∀ p ∈ W, HasDerivAt (fun τ ↦ f τ (embedPlanarVertical xy p.2))
      (ft p.1 (embedPlanarVertical xy p.2)) p.1) :
    HasDerivAt (fun t ↦ ∫ z in (-h)..(η t xy), f t (embedPlanarVertical xy z))
      ((∫ z in (-h)..(η t₀ xy), ft t₀ (embedPlanarVertical xy z)) +
        f t₀ (embedPlanarVertical xy (η t₀ xy)) * deriv (fun τ ↦ η τ xy) t₀) t₀ :=
  hasDerivAt_intervalIntegral_movingUpper hη hW hW_mem
    (g := fun t z ↦ f t (embedPlanarVertical xy z))
    (dg := fun t z ↦ ft t (embedPlanarVertical xy z)) hf_cont hft_cont hft

/-- Derivative-value form of `hasDerivAt_time_columnIntegral`. -/
theorem deriv_time_columnIntegral
    {h t₀ : ℝ} {xy : EuclideanSpace ℝ (Fin 2)}
    {η : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hη : DifferentiableAt ℝ (fun τ ↦ η τ xy) t₀)
    {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hW_mem : ∀ z ∈ Set.uIcc (-h) (η t₀ xy), (t₀, z) ∈ W)
    {f ft : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 (embedPlanarVertical xy p.2)) W)
    (hft_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ft p.1 (embedPlanarVertical xy p.2)) W)
    (hft : ∀ p ∈ W, HasDerivAt (fun τ ↦ f τ (embedPlanarVertical xy p.2))
      (ft p.1 (embedPlanarVertical xy p.2)) p.1) :
    deriv (fun t ↦ ∫ z in (-h)..(η t xy), f t (embedPlanarVertical xy z)) t₀ =
      (∫ z in (-h)..(η t₀ xy), ft t₀ (embedPlanarVertical xy z)) +
        f t₀ (embedPlanarVertical xy (η t₀ xy)) * deriv (fun τ ↦ η τ xy) t₀ :=
  (hasDerivAt_time_columnIntegral hη hW hW_mem hf_cont hft_cont hft).deriv

end MovingLeibniz

/-! ### 2. Subgraph Divergence Theorem and Scalar Specializations -/

section SubgraphDivergence

/-- Depth-integrated horizontal flux vector field `Q_{h, η}(F) : ℝ² → ℝ²`, with `i`-th component
`∫ z in (-h)..(η xy), F (embedPlanarVertical xy z) i.castSucc`. -/
def depthFlux (h : ℝ) (η : EuclideanSpace ℝ (Fin 2) → ℝ)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (xy : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i : Fin 2 ↦
    columnIntegral h η (fun p ↦ F p i.castSucc) xy

theorem depthFlux_def (h : ℝ) (η : EuclideanSpace ℝ (Fin 2) → ℝ)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (xy : EuclideanSpace ℝ (Fin 2)) :
    depthFlux h η F xy = (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i : Fin 2 ↦
      columnIntegral h η (fun p ↦ F p i.castSucc) xy := rfl

@[simp, grind =]
theorem depthFlux_apply (h : ℝ) (η : EuclideanSpace ℝ (Fin 2) → ℝ)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (xy : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    depthFlux h η F xy i = ∫ z in (-h)..(η xy), F (embedPlanarVertical xy z) i.castSucc := rfl

private lemma mem_subgraphClosedSet_of_uIcc {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hη_ge : ∀ xy, -h ≤ η xy) (xy : EuclideanSpace ℝ (Fin 2))
    {z : ℝ} (hz : z ∈ Set.uIcc (-h) (η xy)) :
    embedPlanarVertical xy z ∈ subgraphClosedSet h η := by
  rw [Set.uIcc_of_le (hη_ge xy)] at hz
  simp only [mem_subgraphClosedSet_iff, embedPlanarVertical_apply_two,
    projPlanar_embedPlanarVertical]
  exact hz

/-- Global `C¹` regularity of the depth-integrated horizontal flux `depthFlux h η F` on `ℝ²`. -/
theorem contDiff_depthFlux
    {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : ContDiff ℝ 1 η)
    (hη_ge : ∀ xy, -h ≤ η xy)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hsub : subgraphClosedSet h η ⊆ U)
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hF : ContDiffOn ℝ 1 F U) :
    ContDiff ℝ 1 (depthFlux h η F) := by
  rw [← contDiffOn_univ]
  have hcomp : ∀ i : Fin 2, ContDiffOn ℝ 1 (fun xy ↦ depthFlux h η F xy i) Set.univ := fun i ↦ by
    have hFi : ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) ↦ F p i.castSucc) U :=
      (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).contDiff.contDiffOn.comp hF (mapsTo_univ _ _)
    exact contDiffOn_columnIntegral isOpen_univ hη.contDiffOn hU
      (fun xy _ z hz ↦ hsub (mem_subgraphClosedSet_of_uIcc hη_ge xy hz)) hFi
  have hpi : ContDiffOn ℝ 1 (fun xy ↦ fun i : Fin 2 ↦ depthFlux h η F xy i) Set.univ :=
    contDiffOn_pi.mpr hcomp
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffOn.comp hpi (mapsTo_univ _ _)

/-- **Pointwise vertical-column divergence identity:** at every `xy : EuclideanSpace ℝ (Fin 2)`,
`∫ z in (-h)..(η xy), spatialDiv F (xy, z)` equals
`spatialDiv (depthFlux h η F) xy + surfaceFluxIntegrand F η xy +`
`⟪bottomEval F h xy, bottomNormal⟫_ℝ`. -/
theorem integral_spatialDiv_vertical_eq
    {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : ContDiff ℝ 1 η)
    (hη_ge : ∀ xy, -h ≤ η xy)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hsub : subgraphClosedSet h η ⊆ U)
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hF : ContDiffOn ℝ 1 F U)
    (xy : EuclideanSpace ℝ (Fin 2)) :
    (∫ z in (-h)..(η xy), spatialDiv F (embedPlanarVertical xy z)) =
      spatialDiv (depthFlux h η F) xy + surfaceFluxIntegrand F η xy +
        ⟪bottomEval F h xy, bottomNormal⟫_ℝ := by
  have hFi : ∀ j : Fin 3, ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) ↦ F p j) U := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffOn.comp hF (mapsTo_univ _ _)
  have hd_horiz : ∀ i : Fin 2,
      partialDeriv i (fun w ↦ depthFlux h η F w i) xy =
        (∫ z in (-h)..(η xy), partialDeriv i.castSucc (fun p ↦ F p i.castSucc)
          (embedPlanarVertical xy z)) +
          surfaceEval F η xy i.castSucc * partialDeriv i η xy := fun i ↦
    partialDeriv_columnIntegral (hη.differentiable one_ne_zero xy) hU
      (fun z hz ↦ hsub (mem_subgraphClosedSet_of_uIcc hη_ge xy hz)) (hFi i.castSucc) i
  have hI_vert : (∫ z in (-h)..(η xy), partialDeriv 2 (fun p ↦ F p 2) (embedPlanarVertical xy z)) =
      surfaceEval F η xy 2 - bottomEval F h xy 2 := by
    have hderiv : ∀ z ∈ Set.uIcc (-h) (η xy),
        HasDerivAt (fun t ↦ F (embedPlanarVertical xy t) 2)
          (partialDeriv 2 (fun p ↦ F p 2) (embedPlanarVertical xy z)) z := fun z hz ↦ by
      have hzU : embedPlanarVertical xy z ∈ U := hsub (mem_subgraphClosedSet_of_uIcc hη_ge xy hz)
      have hf2 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) ↦ F p 2)
          (fderiv ℝ (fun p ↦ F p 2) (embedPlanarVertical xy z)) (embedPlanarVertical xy z) :=
        (((hFi 2).contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero).hasFDerivAt
      exact (hf2.comp_hasDerivAt z (hasDerivAt_embedPlanarVertical_vertical xy z)).congr_deriv rfl
    have hint : IntervalIntegrable
        (fun z ↦ partialDeriv 2 (fun p ↦ F p 2) (embedPlanarVertical xy z)) volume (-h) (η xy) :=
      ((ContDiffOn.partialDeriv (hFi 2) (m := 0) hU (by norm_num) 2).continuousOn.comp
        (planarVerticalEquiv.continuous.continuousOn.comp
          (continuousOn_const.prodMk continuousOn_id) (mapsTo_univ _ _))
        fun z hz ↦ hsub (mem_subgraphClosedSet_of_uIcc hη_ge xy hz)).intervalIntegrable
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hI_comp : ∀ j : Fin 3,
      IntervalIntegrable (fun z ↦ partialDeriv j (fun p ↦ F p j) (embedPlanarVertical xy z))
        volume (-h) (η xy) := fun j ↦
    ((ContDiffOn.partialDeriv (hFi j) (m := 0) hU (by norm_num) j).continuousOn.comp
      (planarVerticalEquiv.continuous.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (mapsTo_univ _ _))
      fun z hz ↦ hsub (mem_subgraphClosedSet_of_uIcc hη_ge xy hz)).intervalIntegrable
  have hdiv_sum : (∫ z in (-h)..(η xy), spatialDiv F (embedPlanarVertical xy z)) =
      (∫ z in (-h)..(η xy), partialDeriv 0 (fun p ↦ F p 0) (embedPlanarVertical xy z)) +
        (∫ z in (-h)..(η xy), partialDeriv 1 (fun p ↦ F p 1) (embedPlanarVertical xy z)) +
        (∫ z in (-h)..(η xy), partialDeriv 2 (fun p ↦ F p 2) (embedPlanarVertical xy z)) := by
    have hfun : (fun z ↦ spatialDiv F (embedPlanarVertical xy z)) =
        fun z ↦ partialDeriv 0 (fun p ↦ F p 0) (embedPlanarVertical xy z) +
          partialDeriv 1 (fun p ↦ F p 1) (embedPlanarVertical xy z) +
          partialDeriv 2 (fun p ↦ F p 2) (embedPlanarVertical xy z) := by
      funext z; rw [spatialDiv_apply, Fin.sum_univ_three]
    rw [hfun, intervalIntegral.integral_add ((hI_comp 0).add (hI_comp 1)) (hI_comp 2),
      intervalIntegral.integral_add (hI_comp 0) (hI_comp 1)]
  rw [hdiv_sum, spatialDiv_apply, Fin.sum_univ_two, hd_horiz 0, hd_horiz 1, hI_vert,
    surfaceFluxIntegrand_eq_surfaceEval, inner_bottomNormal_eq]
  simp only [Fin.castSucc_zero, Fin.castSucc_one]
  ring

/-- Integrability of `spatialDiv F` on `subgraphSet h η` from integrability of its three coordinate
partial derivatives. -/
theorem integrableOn_spatialDiv_of_partialDeriv
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hdF_int : ∀ j : Fin 3,
      IntegrableOn (partialDeriv j (fun p ↦ F p j)) (subgraphSet h η) volume) :
    IntegrableOn (spatialDiv F) (subgraphSet h η) volume := by
  have hfn : spatialDiv F = fun p ↦
      partialDeriv 0 (fun q ↦ F q 0) p + partialDeriv 1 (fun q ↦ F q 1) p +
        partialDeriv 2 (fun q ↦ F q 2) p := by
    funext p; rw [spatialDiv_apply, Fin.sum_univ_three]
  rw [hfn]
  exact ((hdF_int 0).add (hdF_int 1)).add (hdF_int 2)

/-- Global planar divergence vanishing of `depthFlux h η F` under subgraph integrability of
`F₀, F₁`, `∂₀ F₀, ∂₁ F₁`, and surface-slope products `(surfaceEval F η · i) * ∂_i η`. -/
theorem integral_spatialDiv_depthFlux_eq_zero
    {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : ContDiff ℝ 1 η)
    (hη_ge : ∀ xy, -h ≤ η xy)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hsub : subgraphClosedSet h η ⊆ U)
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hF : ContDiffOn ℝ 1 F U)
    (hF_int : ∀ i : Fin 2, IntegrableOn (fun p ↦ F p i.castSucc) (subgraphSet h η) volume)
    (hdFh_int : ∀ i : Fin 2,
      IntegrableOn (partialDeriv i.castSucc (fun p ↦ F p i.castSucc)) (subgraphSet h η) volume)
    (hsurf_int : ∀ i : Fin 2,
      Integrable (fun xy ↦ surfaceEval F η xy i.castSucc * partialDeriv i η xy) volume) :
    ∫ xy : EuclideanSpace ℝ (Fin 2), spatialDiv (depthFlux h η F) xy = 0 := by
  have hQ_cd := contDiff_depthFlux hη hη_ge hU hsub hF
  have hQ_int : ∀ i : Fin 2, Integrable (fun xy ↦ depthFlux h η F xy i) volume := fun i ↦
    integrable_planar_intervalIntegral_of_integrableOn_subgraphSet
      hη.continuous.measurable hη_ge (hF_int i)
  have hFi : ∀ i : Fin 2, ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) ↦ F p i.castSucc) U :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).contDiff.contDiffOn.comp hF (mapsTo_univ _ _)
  have hdQ_int : ∀ i : Fin 2,
      Integrable (partialDeriv i (fun xy ↦ depthFlux h η F xy i)) volume := fun i ↦ by
    have hEq : partialDeriv i (fun xy ↦ depthFlux h η F xy i) =
        fun xy ↦ (∫ z in (-h)..(η xy),
            partialDeriv i.castSucc (fun p ↦ F p i.castSucc) (embedPlanarVertical xy z)) +
          surfaceEval F η xy i.castSucc * partialDeriv i η xy :=
      funext fun xy ↦ partialDeriv_columnIntegral (hη.differentiable one_ne_zero xy) hU
        (fun z hz ↦ hsub (mem_subgraphClosedSet_of_uIcc hη_ge xy hz)) (hFi i) i
    rw [hEq]
    exact (integrable_planar_intervalIntegral_of_integrableOn_subgraphSet
      hη.continuous.measurable hη_ge (hdFh_int i)).add (hsurf_int i)
  exact integral_spatialDiv_planar_eq_zero (hQ_cd.differentiable one_ne_zero) hQ_int hdQ_int

/-- **Global 3D subgraph divergence theorem (combined boundary-flux form).**
Requires integrability of `F₀, F₁`, `∂₀ F₀, ∂₁ F₁, ∂₂ F₂` on `subgraphSet h η` and
`surfaceEval F η · i * ∂_i η` on `ℝ²`, without requiring `bottomEval F h · 2` alone to be
integrable on `ℝ²`. -/
theorem integral_spatialDiv_subgraphSet_eq_combined
    {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : ContDiff ℝ 1 η)
    (hη_ge : ∀ xy, -h ≤ η xy)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hsub : subgraphClosedSet h η ⊆ U)
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hF : ContDiffOn ℝ 1 F U)
    (hF_int : ∀ i : Fin 2, IntegrableOn (fun p ↦ F p i.castSucc) (subgraphSet h η) volume)
    (hdF_int : ∀ j : Fin 3,
      IntegrableOn (partialDeriv j (fun p ↦ F p j)) (subgraphSet h η) volume)
    (hsurf_int : ∀ i : Fin 2,
      Integrable (fun xy ↦ surfaceEval F η xy i.castSucc * partialDeriv i η xy) volume) :
    Integrable (fun xy ↦ surfaceFluxIntegrand F η xy + ⟪bottomEval F h xy, bottomNormal⟫_ℝ)
        volume ∧
      ∫ p in subgraphSet h η, spatialDiv F p =
        ∫ xy : EuclideanSpace ℝ (Fin 2),
          (surfaceFluxIntegrand F η xy + ⟪bottomEval F h xy, bottomNormal⟫_ℝ) := by
  have hdiv_int := integrableOn_spatialDiv_of_partialDeriv hdF_int
  have hdiv_col_int : Integrable (fun xy ↦
      ∫ z in (-h)..(η xy), spatialDiv F (embedPlanarVertical xy z)) volume :=
    integrable_planar_intervalIntegral_of_integrableOn_subgraphSet
      hη.continuous.measurable hη_ge hdiv_int
  have hFi : ∀ i : Fin 2, ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) ↦ F p i.castSucc) U :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).contDiff.contDiffOn.comp hF (mapsTo_univ _ _)
  have hdQ_int : ∀ i : Fin 2,
      Integrable (partialDeriv i (fun xy ↦ depthFlux h η F xy i)) volume := fun i ↦ by
    have hEq : partialDeriv i (fun xy ↦ depthFlux h η F xy i) =
        fun xy ↦ (∫ z in (-h)..(η xy),
            partialDeriv i.castSucc (fun p ↦ F p i.castSucc) (embedPlanarVertical xy z)) +
          surfaceEval F η xy i.castSucc * partialDeriv i η xy :=
      funext fun xy ↦ partialDeriv_columnIntegral (hη.differentiable one_ne_zero xy) hU
        (fun z hz ↦ hsub (mem_subgraphClosedSet_of_uIcc hη_ge xy hz)) (hFi i) i
    rw [hEq]
    exact (integrable_planar_intervalIntegral_of_integrableOn_subgraphSet
      hη.continuous.measurable hη_ge (hdF_int i.castSucc)).add (hsurf_int i)
  have hdivQ_int : Integrable (spatialDiv (depthFlux h η F)) volume := by
    have hEq : spatialDiv (depthFlux h η F) =
        fun xy ↦ partialDeriv 0 (fun w ↦ depthFlux h η F w 0) xy +
          partialDeriv 1 (fun w ↦ depthFlux h η F w 1) xy := by
      funext xy; rw [spatialDiv_apply, Fin.sum_univ_two]
    rw [hEq]
    exact (hdQ_int 0).add (hdQ_int 1)
  have hcomb_eq : (fun xy ↦ surfaceFluxIntegrand F η xy + ⟪bottomEval F h xy, bottomNormal⟫_ℝ) =
      fun xy ↦ (∫ z in (-h)..(η xy), spatialDiv F (embedPlanarVertical xy z)) -
        spatialDiv (depthFlux h η F) xy := by
    funext xy
    linarith [integral_spatialDiv_vertical_eq hη hη_ge hU hsub hF xy]
  have hcomb_int : Integrable (fun xy ↦
      surfaceFluxIntegrand F η xy + ⟪bottomEval F h xy, bottomNormal⟫_ℝ) volume := by
    rw [hcomb_eq]; exact hdiv_col_int.sub hdivQ_int
  refine ⟨hcomb_int, ?_⟩
  rw [setIntegral_subgraphSet_eq_integral_planar_interval hη.continuous.measurable hη_ge hdiv_int]
  have hcol_split : (fun xy ↦ ∫ z in (-h)..(η xy), spatialDiv F (embedPlanarVertical xy z)) =
      fun xy ↦ spatialDiv (depthFlux h η F) xy +
        (surfaceFluxIntegrand F η xy + ⟪bottomEval F h xy, bottomNormal⟫_ℝ) := by
    funext xy; rw [integral_spatialDiv_vertical_eq hη hη_ge hU hsub hF xy]; ring
  rw [hcol_split, integral_add hdivQ_int hcomb_int,
    integral_spatialDiv_depthFlux_eq_zero hη hη_ge hU hsub hF hF_int
      (fun i ↦ hdF_int i.castSucc) hsurf_int,
    zero_add]

/-- **Global 3D subgraph divergence theorem (split top-and-bottom form).**
When `bottomEval F h · 2` is also integrable on `ℝ²`, `surfaceFluxIntegrand F η` is integrable on
`ℝ²` and `∫_{Ω} div F = ∫_{ℝ²} surfaceFluxIntegrand F η - ∫_{ℝ²} bottomEval F h xy 2`. -/
theorem integral_spatialDiv_subgraphSet_eq_split
    {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : ContDiff ℝ 1 η)
    (hη_ge : ∀ xy, -h ≤ η xy)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hsub : subgraphClosedSet h η ⊆ U)
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hF : ContDiffOn ℝ 1 F U)
    (hF_int : ∀ i : Fin 2, IntegrableOn (fun p ↦ F p i.castSucc) (subgraphSet h η) volume)
    (hdF_int : ∀ j : Fin 3,
      IntegrableOn (partialDeriv j (fun p ↦ F p j)) (subgraphSet h η) volume)
    (hsurf_int : ∀ i : Fin 2,
      Integrable (fun xy ↦ surfaceEval F η xy i.castSucc * partialDeriv i η xy) volume)
    (hbot_int : Integrable (fun xy ↦ bottomEval F h xy 2) volume) :
    Integrable (surfaceFluxIntegrand F η) volume ∧
      ∫ p in subgraphSet h η, spatialDiv F p =
        (∫ xy : EuclideanSpace ℝ (Fin 2), surfaceFluxIntegrand F η xy) -
          ∫ xy : EuclideanSpace ℝ (Fin 2), bottomEval F h xy 2 := by
  obtain ⟨hcomb_int, hcomb_eq⟩ := integral_spatialDiv_subgraphSet_eq_combined hη hη_ge hU hsub hF
    hF_int hdF_int hsurf_int
  have hflux_eq : surfaceFluxIntegrand F η =
      fun xy ↦ (surfaceFluxIntegrand F η xy + ⟪bottomEval F h xy, bottomNormal⟫_ℝ) +
        bottomEval F h xy 2 := by
    funext xy; simp only [inner_bottomNormal_eq]; ring
  have hflux_int : Integrable (surfaceFluxIntegrand F η) volume := by
    rw [hflux_eq]; exact hcomb_int.add hbot_int
  refine ⟨hflux_int, ?_⟩
  rw [hcomb_eq]
  have hpt : (fun xy ↦ surfaceFluxIntegrand F η xy + ⟪bottomEval F h xy, bottomNormal⟫_ℝ) =
      fun xy ↦ surfaceFluxIntegrand F η xy - bottomEval F h xy 2 := by
    funext xy; simp only [inner_bottomNormal_eq]; ring
  rw [hpt, integral_sub hflux_int hbot_int]

/-- Impermeable-bottom specialization of `integral_spatialDiv_subgraphSet_eq_split`: when
`bottomEval F h xy 2 = 0` everywhere on `ℝ²`, `∫_{Ω} div F = ∫_{ℝ²} surfaceFluxIntegrand F η`. -/
theorem integral_spatialDiv_subgraphSet_eq_surfaceFlux_of_bottom_zero
    {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : ContDiff ℝ 1 η)
    (hη_ge : ∀ xy, -h ≤ η xy)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hsub : subgraphClosedSet h η ⊆ U)
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hF : ContDiffOn ℝ 1 F U)
    (hF_int : ∀ i : Fin 2, IntegrableOn (fun p ↦ F p i.castSucc) (subgraphSet h η) volume)
    (hdF_int : ∀ j : Fin 3,
      IntegrableOn (partialDeriv j (fun p ↦ F p j)) (subgraphSet h η) volume)
    (hsurf_int : ∀ i : Fin 2,
      Integrable (fun xy ↦ surfaceEval F η xy i.castSucc * partialDeriv i η xy) volume)
    (hbot_zero : ∀ xy, bottomEval F h xy 2 = 0) :
    Integrable (surfaceFluxIntegrand F η) volume ∧
      ∫ p in subgraphSet h η, spatialDiv F p =
        ∫ xy : EuclideanSpace ℝ (Fin 2), surfaceFluxIntegrand F η xy := by
  have hbot_int : Integrable (fun xy ↦ bottomEval F h xy 2) volume := by
    have h0 : (fun xy ↦ bottomEval F h xy 2) = 0 := funext hbot_zero
    rw [h0]; exact integrable_zero _ _ _
  obtain ⟨hflux_int, hsplit⟩ := integral_spatialDiv_subgraphSet_eq_split hη hη_ge hU hsub hF
    hF_int hdF_int hsurf_int hbot_int
  refine ⟨hflux_int, ?_⟩
  rw [hsplit]
  have hb0 : ∫ xy : EuclideanSpace ℝ (Fin 2), bottomEval F h xy 2 = 0 := by
    have h0 : (fun xy ↦ bottomEval F h xy 2) = 0 := funext hbot_zero
    rw [h0]; exact integral_zero _ _
  rw [hb0, sub_zero]

/-- Horizontal scalar partial-derivative formula on subgraphs (`i : Fin 2`):
`∫_{Ω} ∂_i f = - ∫_{ℝ²} surfaceEval f η * ∂_i η`. -/
theorem integral_partialDeriv_horiz_subgraphSet
    {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : ContDiff ℝ 1 η)
    (hη_ge : ∀ xy, -h ≤ η xy)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hsub : subgraphClosedSet h η ⊆ U)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiffOn ℝ 1 f U) (i : Fin 2)
    (hf_int : IntegrableOn f (subgraphSet h η) volume)
    (hdf_int : IntegrableOn (partialDeriv i.castSucc f) (subgraphSet h η) volume)
    (hsurf_int : Integrable (fun xy ↦ surfaceEval f η xy * partialDeriv i η xy) volume) :
    ∫ p in subgraphSet h η, partialDeriv i.castSucc f p =
      -∫ xy : EuclideanSpace ℝ (Fin 2), surfaceEval f η xy * partialDeriv i η xy := by
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i.castSucc (1 : ℝ)
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p ↦ f p • e
  have hF_cd : ContDiffOn ℝ 1 F U := hf.smul contDiffOn_const
  have hF_coord : ∀ j : Fin 3, (fun p ↦ F p j) = if j = i.castSucc then f else 0 := fun j ↦ by
    funext p
    by_cases hji : j = i.castSucc
    · subst hji; simp [F, e, PiLp.smul_apply]
    · simp [F, e, PiLp.smul_apply, hji]
  have hF_int : ∀ k : Fin 2, IntegrableOn (fun p ↦ F p k.castSucc) (subgraphSet h η) volume :=
    fun k ↦ by
      rw [hF_coord k.castSucc]
      split_ifs
      · exact hf_int
      · exact integrableOn_zero
  have hdF_int : ∀ j : Fin 3,
      IntegrableOn (partialDeriv j (fun p ↦ F p j)) (subgraphSet h η) volume := fun j ↦ by
    rw [hF_coord j]
    split_ifs with hji
    · subst hji; exact hdf_int
    · exact integrableOn_zero.congr_fun (fun _ _ ↦ by simp)
        (measurableSet_subgraphSet hη.continuous.measurable)
  have hsurf_F : ∀ k : Fin 2,
      Integrable (fun xy ↦ surfaceEval F η xy k.castSucc * partialDeriv k η xy) volume :=
    fun k ↦ by
      have hsub_eq : (fun xy ↦ surfaceEval F η xy k.castSucc * partialDeriv k η xy) =
          if k = i then fun xy ↦ surfaceEval f η xy * partialDeriv i η xy else 0 := by
        funext xy
        fin_cases i <;> fin_cases k <;>
          simp [F, e, surfaceEval_apply, PiLp.smul_apply, EuclideanSpace.single]
      rw [hsub_eq]
      split_ifs
      · exact hsurf_int
      · exact integrable_zero _ _ _
  have hbot0 : ∀ xy, bottomEval F h xy 2 = 0 := fun xy ↦ by
    fin_cases i <;> simp [F, e, bottomEval_apply, PiLp.smul_apply, EuclideanSpace.single]
  have hdiv_eq : spatialDiv F = partialDeriv i.castSucc f := by
    funext p
    rw [spatialDiv_apply, Fin.sum_univ_three]
    fin_cases i <;>
      simp [F, e, PiLp.smul_apply, EuclideanSpace.single, Fin.castSucc_zero, Fin.castSucc_one]
  have hflux_eq : surfaceFluxIntegrand F η =
      fun xy ↦ -(surfaceEval f η xy * partialDeriv i η xy) := by
    funext xy
    rw [surfaceFluxIntegrand_eq_surfaceEval]
    fin_cases i <;>
      simp [F, e, surfaceEval_apply, PiLp.smul_apply, EuclideanSpace.single]
  obtain ⟨_, hmain⟩ := integral_spatialDiv_subgraphSet_eq_surfaceFlux_of_bottom_zero
    hη hη_ge hU hsub hF_cd hF_int hdF_int hsurf_F hbot0
  rw [hdiv_eq, hflux_eq, integral_neg] at hmain
  exact hmain

/-- Vertical scalar partial-derivative formula on subgraphs:
`∫_{Ω} ∂₂ f = ∫_{ℝ²} (surfaceEval f η - bottomEval f h)`. -/
theorem integral_partialDeriv_two_subgraphSet
    {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : ContDiff ℝ 1 η)
    (hη_ge : ∀ xy, -h ≤ η xy)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hsub : subgraphClosedSet h η ⊆ U)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiffOn ℝ 1 f U)
    (hdf_int : IntegrableOn (partialDeriv 2 f) (subgraphSet h η) volume) :
    Integrable (fun xy ↦ surfaceEval f η xy - bottomEval f h xy) volume ∧
      ∫ p in subgraphSet h η, partialDeriv 2 f p =
        ∫ xy : EuclideanSpace ℝ (Fin 2), (surfaceEval f η xy - bottomEval f h xy) := by
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p ↦ f p • e₂
  have hF_cd : ContDiffOn ℝ 1 F U := hf.smul contDiffOn_const
  have hF_horiz : ∀ i : Fin 2, (fun p ↦ F p i.castSucc) = 0 := fun i ↦ by
    funext p
    fin_cases i <;> simp [F, e₂, PiLp.smul_apply, EuclideanSpace.single]
  have hF_two : (fun p ↦ F p 2) = f := by
    funext p; simp [F, e₂, PiLp.smul_apply]
  have hF_int : ∀ i : Fin 2, IntegrableOn (fun p ↦ F p i.castSucc) (subgraphSet h η) volume :=
    fun i ↦ by rw [hF_horiz i]; exact integrableOn_zero
  have hdF_int : ∀ j : Fin 3,
      IntegrableOn (partialDeriv j (fun p ↦ F p j)) (subgraphSet h η) volume := fun j ↦ by
    fin_cases j
    · change IntegrableOn (partialDeriv (0 : Fin 2).castSucc
        (fun p ↦ F p (0 : Fin 2).castSucc)) (subgraphSet h η) volume
      rw [hF_horiz 0]
      exact integrableOn_zero.congr_fun (fun _ _ ↦ by simp)
        (measurableSet_subgraphSet hη.continuous.measurable)
    · change IntegrableOn (partialDeriv (1 : Fin 2).castSucc
        (fun p ↦ F p (1 : Fin 2).castSucc)) (subgraphSet h η) volume
      rw [hF_horiz 1]
      exact integrableOn_zero.congr_fun (fun _ _ ↦ by simp)
        (measurableSet_subgraphSet hη.continuous.measurable)
    · change IntegrableOn (partialDeriv 2 (fun p ↦ F p 2)) (subgraphSet h η) volume
      rw [hF_two]; exact hdf_int
  have hsurf_F : ∀ i : Fin 2,
      Integrable (fun xy ↦ surfaceEval F η xy i.castSucc * partialDeriv i η xy) volume :=
    fun i ↦ by
      have h0 : (fun xy ↦ surfaceEval F η xy i.castSucc * partialDeriv i η xy) = 0 := by
        funext xy; change F (embedPlanarVertical xy (η xy)) i.castSucc * _ = 0
        rw [show F (embedPlanarVertical xy (η xy)) i.castSucc = 0 from
          congrFun (hF_horiz i) _]
        simp
      rw [h0]; exact integrable_zero _ _ _
  obtain ⟨hcomb_int, hcomb_eq⟩ := integral_spatialDiv_subgraphSet_eq_combined hη hη_ge hU hsub
    hF_cd hF_int hdF_int hsurf_F
  have hdiv_eq : spatialDiv F = partialDeriv 2 f := by
    funext p
    rw [spatialDiv_apply, Fin.sum_univ_three]
    have h0 : partialDeriv 0 (fun q ↦ F q 0) p = 0 := by
      change partialDeriv (0 : Fin 2).castSucc (fun q ↦ F q (0 : Fin 2).castSucc) p = 0
      rw [hF_horiz 0]; simp
    have h1 : partialDeriv 1 (fun q ↦ F q 1) p = 0 := by
      change partialDeriv (1 : Fin 2).castSucc (fun q ↦ F q (1 : Fin 2).castSucc) p = 0
      rw [hF_horiz 1]; simp
    have h2 : (fun q ↦ F q 2) = f := hF_two
    rw [h0, h1, h2, zero_add, zero_add]
  have hcomb_fn : (fun xy ↦ surfaceFluxIntegrand F η xy + ⟪bottomEval F h xy, bottomNormal⟫_ℝ) =
      fun xy ↦ surfaceEval f η xy - bottomEval f h xy := by
    funext xy
    rw [surfaceFluxIntegrand_eq_surfaceEval, inner_bottomNormal_eq]
    have hs0 : surfaceEval F η xy 0 = 0 := congrFun (hF_horiz 0) _
    have hs1 : surfaceEval F η xy 1 = 0 := congrFun (hF_horiz 1) _
    have hs2 : surfaceEval F η xy 2 = surfaceEval f η xy := congrFun hF_two _
    have hb2 : bottomEval F h xy 2 = bottomEval f h xy := congrFun hF_two _
    rw [hs0, hs1, hs2, hb2]
    ring
  rw [hcomb_fn] at hcomb_int hcomb_eq
  rw [hdiv_eq] at hcomb_eq
  exact ⟨hcomb_int, hcomb_eq⟩

end SubgraphDivergence

/-! ### 3. Pointwise and Subgraph Green's First and Second Identities -/

section SubgraphGreen

/-- **Pointwise Green's second differential identity on `ℝ^d`:** for `C²` scalar functions
`u, v : ℝ^d → ℝ`, `div (u • ∇v - v • ∇u) = u * Δ v - v * Δ u`. -/
theorem spatialDiv_smul_spatialGrad_sub {d : ℕ} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    spatialDiv (fun y ↦ u y • spatialGrad v y - v y • spatialGrad u y) x =
      u x * Δ v x - v x * Δ u x := by
  have hgu : ContDiffAt ℝ 1 (spatialGrad u) x := by
    have hEq : spatialGrad u =
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap) ∘
          fderiv ℝ u := funext fun y ↦ spatialGrad_eq_gradient u y
    rw [hEq]
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap
      |>.contDiff).contDiffAt.comp x (hu.fderiv_right (by norm_num))
  have hgv : ContDiffAt ℝ 1 (spatialGrad v) x := by
    have hEq : spatialGrad v =
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap) ∘
          fderiv ℝ v := funext fun y ↦ spatialGrad_eq_gradient v y
    rw [hEq]
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap
      |>.contDiff).contDiffAt.comp x (hv.fderiv_right (by norm_num))
  have hu_d : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hv_d : DifferentiableAt ℝ v x := hv.differentiableAt (by norm_num)
  have hgu_d : DifferentiableAt ℝ (spatialGrad u) x := hgu.differentiableAt one_ne_zero
  have hgv_d : DifferentiableAt ℝ (spatialGrad v) x := hgv.differentiableAt one_ne_zero
  have hsub := spatialDiv_sub (u := fun y ↦ u y • spatialGrad v y)
    (v := fun y ↦ v y • spatialGrad u y) (hu_d.smul hgv_d) (hv_d.smul hgu_d)
  change spatialDiv (fun y ↦ u y • spatialGrad v y - v y • spatialGrad u y) x =
    spatialDiv (fun y ↦ u y • spatialGrad v y) x -
      spatialDiv (fun y ↦ v y • spatialGrad u y) x at hsub
  rw [hsub, spatialDiv_smul hu_d hgv_d, spatialDiv_smul hv_d hgu_d,
    spatialDiv_spatialGrad hv, spatialDiv_spatialGrad hu,
    real_inner_comm (spatialGrad v x) (spatialGrad u x)]
  ring

/-- Vanishing of `div (u • ∇v - v • ∇u)` at `x` when `u` and `v` are harmonic at `x`. -/
theorem spatialDiv_smul_spatialGrad_sub_eq_zero {d : ℕ} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (hΔu : Δ u x = 0) (hΔv : Δ v x = 0) :
    spatialDiv (fun y ↦ u y • spatialGrad v y - v y • spatialGrad u y) x = 0 := by
  rw [spatialDiv_smul_spatialGrad_sub hu hv, hΔu, hΔv]; ring

private lemma contDiffOn_spatialGrad_of_isOpen {d : ℕ} {n m : WithTop ℕ∞}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hf : ContDiffOn ℝ n f U) (hU : IsOpen U) (hm : m + 1 ≤ n) :
    ContDiffOn ℝ m (spatialGrad f) U := by
  have hEq : spatialGrad f =
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap) ∘
        fderiv ℝ f := funext fun y ↦ spatialGrad_eq_gradient f y
  rw [hEq]
  intro x hx
  exact (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap
    |>.contDiff).contDiffAt.comp x ((hf.contDiffAt (hU.mem_nhds hx)).fderiv_right hm)
    ).contDiffWithinAt

/-- **Subgraph Green's first identity.** For `u ∈ C¹(U)` and `v ∈ C²(U)` over an open neighborhood
`U ⊇ subgraphClosedSet h η` satisfying the subgraph divergence integrability hypotheses for
`F = u • ∇v` together with integrability of the bottom trace
`(bottomEval u h) * (bottomEval (∂₂ v) h)`, `∫_{Ω} (⟪∇u, ∇v⟫ + u * Δ v)` equals
`∫_{ℝ²} (surfaceEval u η * surfaceFluxIntegrand (spatialGrad v) η)` minus
`∫_{ℝ²} (bottomEval u h * bottomEval (∂₂ v) h)`. -/
theorem subgraph_green_first_identity
    {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : ContDiff ℝ 1 η)
    (hη_ge : ∀ xy, -h ≤ η xy)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hsub : subgraphClosedSet h η ⊆ U)
    {u v : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiffOn ℝ 1 u U) (hv : ContDiffOn ℝ 2 v U)
    (hF_int : ∀ i : Fin 2, IntegrableOn (fun p ↦ u p * partialDeriv i.castSucc v p)
      (subgraphSet h η) volume)
    (hdF_int : ∀ j : Fin 3,
      IntegrableOn (partialDeriv j (fun p ↦ u p * partialDeriv j v p)) (subgraphSet h η) volume)
    (hsurf_int : ∀ i : Fin 2,
      Integrable (fun xy ↦ surfaceEval u η xy * surfaceEval (partialDeriv i.castSucc v) η xy *
        partialDeriv i η xy) volume)
    (hbot_int : Integrable (fun xy ↦ bottomEval u h xy * bottomEval (partialDeriv 2 v) h xy)
      volume) :
    (∫ p in subgraphSet h η, (⟪spatialGrad u p, spatialGrad v p⟫_ℝ + u p * Δ v p)) =
      (∫ xy : EuclideanSpace ℝ (Fin 2),
          surfaceEval u η xy * surfaceFluxIntegrand (spatialGrad v) η xy) -
        ∫ xy : EuclideanSpace ℝ (Fin 2),
          bottomEval u h xy * bottomEval (partialDeriv 2 v) h xy := by
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p ↦ u p • spatialGrad v p
  have hgv : ContDiffOn ℝ 1 (spatialGrad v) U :=
    contDiffOn_spatialGrad_of_isOpen hv hU (by norm_num)
  have hF_cd : ContDiffOn ℝ 1 F U := hu.smul hgv
  have hF_coord : ∀ j : Fin 3, (fun p ↦ F p j) = fun p ↦ u p * partialDeriv j v p := fun j ↦ by
    funext p; simp [F, PiLp.smul_apply, spatialGrad_apply]
  have hF_int' : ∀ i : Fin 2, IntegrableOn (fun p ↦ F p i.castSucc) (subgraphSet h η) volume :=
    fun i ↦ by rw [hF_coord i.castSucc]; exact hF_int i
  have hdF_int' : ∀ j : Fin 3,
      IntegrableOn (partialDeriv j (fun p ↦ F p j)) (subgraphSet h η) volume := fun j ↦ by
    rw [hF_coord j]; exact hdF_int j
  have hsurf_int' : ∀ i : Fin 2,
      Integrable (fun xy ↦ surfaceEval F η xy i.castSucc * partialDeriv i η xy) volume :=
    fun i ↦ by
      have hEq : (fun xy ↦ surfaceEval F η xy i.castSucc * partialDeriv i η xy) =
          fun xy ↦ surfaceEval u η xy * surfaceEval (partialDeriv i.castSucc v) η xy *
            partialDeriv i η xy := by
        funext xy; simp [F, surfaceEval_apply, PiLp.smul_apply, spatialGrad_apply]
      rw [hEq]; exact hsurf_int i
  have hbot_int' : Integrable (fun xy ↦ bottomEval F h xy 2) volume := by
    have hEq : (fun xy ↦ bottomEval F h xy 2) =
        fun xy ↦ bottomEval u h xy * bottomEval (partialDeriv 2 v) h xy := by
      funext xy; simp [F, bottomEval_apply, PiLp.smul_apply, spatialGrad_apply]
    rw [hEq]; exact hbot_int
  obtain ⟨_, hmain⟩ := integral_spatialDiv_subgraphSet_eq_split hη hη_ge hU hsub hF_cd hF_int'
    hdF_int' hsurf_int' hbot_int'
  have hdiv_ae :
      Set.EqOn (spatialDiv F) (fun p ↦ ⟪spatialGrad u p, spatialGrad v p⟫_ℝ + u p * Δ v p)
        (subgraphSet h η) := fun p hp ↦ by
    have hpU : p ∈ U := hsub (subgraphSet_subset_subgraphClosedSet h η hp)
    have hup := hu.contDiffAt (hU.mem_nhds hpU)
    have hvp := hv.contDiffAt (hU.mem_nhds hpU)
    have hgvp := hgv.contDiffAt (hU.mem_nhds hpU)
    exact spatialDiv_smul (hup.differentiableAt one_ne_zero)
      (hgvp.differentiableAt one_ne_zero) |>.trans (by rw [spatialDiv_spatialGrad hvp])
  have hlhs : ∫ p in subgraphSet h η, spatialDiv F p =
      ∫ p in subgraphSet h η, (⟪spatialGrad u p, spatialGrad v p⟫_ℝ + u p * Δ v p) :=
    setIntegral_congr_fun (measurableSet_subgraphSet hη.continuous.measurable) hdiv_ae
  have hflux_eq : surfaceFluxIntegrand F η =
      fun xy ↦ surfaceEval u η xy * surfaceFluxIntegrand (spatialGrad v) η xy := by
    funext xy
    rw [surfaceFluxIntegrand_def, surfaceFluxIntegrand_def]
    simp [F, surfaceEval_apply, real_inner_smul_left]
  have hbot_eq : (fun xy ↦ bottomEval F h xy 2) =
      fun xy ↦ bottomEval u h xy * bottomEval (partialDeriv 2 v) h xy := by
    funext xy; simp [F, bottomEval_apply, PiLp.smul_apply, spatialGrad_apply]
  rw [← hlhs, hmain, hflux_eq, hbot_eq]

/-- **Subgraph Green's first identity for harmonic `v` with homogeneous bottom Neumann condition**
(`Δ v = 0` on `subgraphSet h η` and `∂₂ v = 0` on `z = -h`). -/
theorem subgraph_green_first_identity_of_harmonic
    {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : ContDiff ℝ 1 η)
    (hη_ge : ∀ xy, -h ≤ η xy)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hsub : subgraphClosedSet h η ⊆ U)
    {u v : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiffOn ℝ 1 u U) (hv : ContDiffOn ℝ 2 v U)
    (hΔv : ∀ p ∈ subgraphSet h η, Δ v p = 0)
    (hbot_v : ∀ xy, bottomEval (partialDeriv 2 v) h xy = 0)
    (hF_int : ∀ i : Fin 2, IntegrableOn (fun p ↦ u p * partialDeriv i.castSucc v p)
      (subgraphSet h η) volume)
    (hdF_int : ∀ j : Fin 3,
      IntegrableOn (partialDeriv j (fun p ↦ u p * partialDeriv j v p)) (subgraphSet h η) volume)
    (hsurf_int : ∀ i : Fin 2,
      Integrable (fun xy ↦ surfaceEval u η xy * surfaceEval (partialDeriv i.castSucc v) η xy *
        partialDeriv i η xy) volume) :
    ∫ p in subgraphSet h η, ⟪spatialGrad u p, spatialGrad v p⟫_ℝ =
      ∫ xy : EuclideanSpace ℝ (Fin 2),
        surfaceEval u η xy * surfaceFluxIntegrand (spatialGrad v) η xy := by
  have hbot_int : Integrable (fun xy ↦ bottomEval u h xy * bottomEval (partialDeriv 2 v) h xy)
      volume := by
    have h0 : (fun xy ↦ bottomEval u h xy * bottomEval (partialDeriv 2 v) h xy) = 0 := by
      funext xy; change bottomEval u h xy * bottomEval (partialDeriv 2 v) h xy = 0
      rw [hbot_v xy, mul_zero]
    rw [h0]; exact integrable_zero _ _ _
  have h1 := subgraph_green_first_identity hη hη_ge hU hsub hu hv hF_int hdF_int hsurf_int
    hbot_int
  have hlhs : ∫ p in subgraphSet h η, (⟪spatialGrad u p, spatialGrad v p⟫_ℝ + u p * Δ v p) =
      ∫ p in subgraphSet h η, ⟪spatialGrad u p, spatialGrad v p⟫_ℝ :=
    setIntegral_congr_fun (measurableSet_subgraphSet hη.continuous.measurable) fun p hp ↦ by
      simp [hΔv p hp]
  have hrhs : ∫ xy : EuclideanSpace ℝ (Fin 2),
      bottomEval u h xy * bottomEval (partialDeriv 2 v) h xy = 0 := by
    have h0 : (fun xy ↦ bottomEval u h xy * bottomEval (partialDeriv 2 v) h xy) = 0 := by
      funext xy; change bottomEval u h xy * bottomEval (partialDeriv 2 v) h xy = 0
      rw [hbot_v xy, mul_zero]
    rw [h0]; exact integral_zero _ _
  rw [hlhs, hrhs, sub_zero] at h1
  exact h1

/-- **Dirichlet energy / Dirichlet-to-Neumann pairing identity** for a `C²` harmonic potential `v`
satisfying `∂₂ v = 0` on `z = -h`:
`∫_{Ω} ‖∇v‖² = ∫_{ℝ²} (surfaceEval v η) * (surfaceFluxIntegrand (spatialGrad v) η)`. -/
theorem subgraph_dirichlet_energy_eq_surfaceFlux
    {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : ContDiff ℝ 1 η)
    (hη_ge : ∀ xy, -h ≤ η xy)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hsub : subgraphClosedSet h η ⊆ U)
    {v : EuclideanSpace ℝ (Fin 3) → ℝ} (hv : ContDiffOn ℝ 2 v U)
    (hΔv : ∀ p ∈ subgraphSet h η, Δ v p = 0)
    (hbot_v : ∀ xy, bottomEval (partialDeriv 2 v) h xy = 0)
    (hF_int : ∀ i : Fin 2, IntegrableOn (fun p ↦ v p * partialDeriv i.castSucc v p)
      (subgraphSet h η) volume)
    (hdF_int : ∀ j : Fin 3,
      IntegrableOn (partialDeriv j (fun p ↦ v p * partialDeriv j v p)) (subgraphSet h η) volume)
    (hsurf_int : ∀ i : Fin 2,
      Integrable (fun xy ↦ surfaceEval v η xy * surfaceEval (partialDeriv i.castSucc v) η xy *
        partialDeriv i η xy) volume) :
    ∫ p in subgraphSet h η, ‖spatialGrad v p‖ ^ 2 =
      ∫ xy : EuclideanSpace ℝ (Fin 2),
        surfaceEval v η xy * surfaceFluxIntegrand (spatialGrad v) η xy := by
  have h1 := subgraph_green_first_identity_of_harmonic hη hη_ge hU hsub (hv.of_le (by norm_num))
    hv hΔv hbot_v hF_int hdF_int hsurf_int
  simpa only [real_inner_self_eq_norm_sq] using h1

/-- **Subgraph Green's second identity.** For `u, v ∈ C²(U)` over an open neighborhood
`U ⊇ subgraphClosedSet h η` satisfying the subgraph divergence integrability hypotheses for
`F = u • ∇v - v • ∇u` and bottom-flux integrability, `∫_{Ω} (u * Δ v - v * Δ u)` equals
`∫_{ℝ²} (T_η u * F_η(∇v) - T_η v * F_η(∇u)) - ∫_{ℝ²} (B_h u * B_h(∂₂ v) - B_h v * B_h(∂₂ u))`. -/
theorem subgraph_green_second_identity
    {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : ContDiff ℝ 1 η)
    (hη_ge : ∀ xy, -h ≤ η xy)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hsub : subgraphClosedSet h η ⊆ U)
    {u v : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U)
    (hF_int : ∀ i : Fin 2, IntegrableOn
      (fun p ↦ u p * partialDeriv i.castSucc v p - v p * partialDeriv i.castSucc u p)
      (subgraphSet h η) volume)
    (hdF_int : ∀ j : Fin 3, IntegrableOn
      (partialDeriv j (fun p ↦ u p * partialDeriv j v p - v p * partialDeriv j u p))
      (subgraphSet h η) volume)
    (hsurf_int : ∀ i : Fin 2, Integrable (fun xy ↦
      (surfaceEval u η xy * surfaceEval (partialDeriv i.castSucc v) η xy -
        surfaceEval v η xy * surfaceEval (partialDeriv i.castSucc u) η xy) *
        partialDeriv i η xy) volume)
    (hbot_int : Integrable (fun xy ↦
      bottomEval u h xy * bottomEval (partialDeriv 2 v) h xy -
        bottomEval v h xy * bottomEval (partialDeriv 2 u) h xy) volume) :
    (∫ p in subgraphSet h η, (u p * Δ v p - v p * Δ u p)) =
      (∫ xy : EuclideanSpace ℝ (Fin 2),
        (surfaceEval u η xy * surfaceFluxIntegrand (spatialGrad v) η xy -
          surfaceEval v η xy * surfaceFluxIntegrand (spatialGrad u) η xy)) -
        ∫ xy : EuclideanSpace ℝ (Fin 2),
          (bottomEval u h xy * bottomEval (partialDeriv 2 v) h xy -
            bottomEval v h xy * bottomEval (partialDeriv 2 u) h xy) := by
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun p ↦ u p • spatialGrad v p - v p • spatialGrad u p
  have hgu : ContDiffOn ℝ 1 (spatialGrad u) U :=
    contDiffOn_spatialGrad_of_isOpen hu hU (by norm_num)
  have hgv : ContDiffOn ℝ 1 (spatialGrad v) U :=
    contDiffOn_spatialGrad_of_isOpen hv hU (by norm_num)
  have hF_cd : ContDiffOn ℝ 1 F U := ((hu.of_le (by norm_num)).smul hgv).sub
    ((hv.of_le (by norm_num)).smul hgu)
  have hF_coord : ∀ j : Fin 3,
      (fun p ↦ F p j) = fun p ↦ u p * partialDeriv j v p - v p * partialDeriv j u p := fun j ↦ by
    funext p; simp [F, PiLp.sub_apply, PiLp.smul_apply, spatialGrad_apply]
  have hF_int' : ∀ i : Fin 2, IntegrableOn (fun p ↦ F p i.castSucc) (subgraphSet h η) volume :=
    fun i ↦ by rw [hF_coord i.castSucc]; exact hF_int i
  have hdF_int' : ∀ j : Fin 3,
      IntegrableOn (partialDeriv j (fun p ↦ F p j)) (subgraphSet h η) volume := fun j ↦ by
    rw [hF_coord j]; exact hdF_int j
  have hsurf_int' : ∀ i : Fin 2,
      Integrable (fun xy ↦ surfaceEval F η xy i.castSucc * partialDeriv i η xy) volume :=
    fun i ↦ by
      have hEq : (fun xy ↦ surfaceEval F η xy i.castSucc * partialDeriv i η xy) = fun xy ↦
          (surfaceEval u η xy * surfaceEval (partialDeriv i.castSucc v) η xy -
            surfaceEval v η xy * surfaceEval (partialDeriv i.castSucc u) η xy) *
            partialDeriv i η xy := by
        funext xy; simp [F, surfaceEval_apply, PiLp.sub_apply, PiLp.smul_apply, spatialGrad_apply]
      rw [hEq]; exact hsurf_int i
  have hbot_int' : Integrable (fun xy ↦ bottomEval F h xy 2) volume := by
    have hEq : (fun xy ↦ bottomEval F h xy 2) = fun xy ↦
        bottomEval u h xy * bottomEval (partialDeriv 2 v) h xy -
          bottomEval v h xy * bottomEval (partialDeriv 2 u) h xy := by
      funext xy; simp [F, bottomEval_apply, PiLp.sub_apply, PiLp.smul_apply, spatialGrad_apply]
    rw [hEq]; exact hbot_int
  obtain ⟨_, hmain⟩ := integral_spatialDiv_subgraphSet_eq_split hη hη_ge hU hsub hF_cd hF_int'
    hdF_int' hsurf_int' hbot_int'
  have hdiv_ae : Set.EqOn (spatialDiv F) (fun p ↦ u p * Δ v p - v p * Δ u p)
      (subgraphSet h η) := fun p hp ↦ by
    have hpU : p ∈ U := hsub (subgraphSet_subset_subgraphClosedSet h η hp)
    exact spatialDiv_smul_spatialGrad_sub (hu.contDiffAt (hU.mem_nhds hpU))
      (hv.contDiffAt (hU.mem_nhds hpU))
  have hlhs : ∫ p in subgraphSet h η, spatialDiv F p =
      ∫ p in subgraphSet h η, (u p * Δ v p - v p * Δ u p) :=
    setIntegral_congr_fun (measurableSet_subgraphSet hη.continuous.measurable) hdiv_ae
  have hflux_eq : surfaceFluxIntegrand F η = fun xy ↦
      surfaceEval u η xy * surfaceFluxIntegrand (spatialGrad v) η xy -
        surfaceEval v η xy * surfaceFluxIntegrand (spatialGrad u) η xy := by
    funext xy
    rw [surfaceFluxIntegrand_def, surfaceFluxIntegrand_def, surfaceFluxIntegrand_def]
    simp [F, surfaceEval_apply, inner_sub_left, real_inner_smul_left]
  have hbot_eq : (fun xy ↦ bottomEval F h xy 2) = fun xy ↦
      bottomEval u h xy * bottomEval (partialDeriv 2 v) h xy -
        bottomEval v h xy * bottomEval (partialDeriv 2 u) h xy := by
    funext xy; simp [F, bottomEval_apply, PiLp.sub_apply, PiLp.smul_apply, spatialGrad_apply]
  rw [← hlhs, hmain, hflux_eq, hbot_eq]

/-- **Harmonic reciprocity on subgraphs:** when `Δ u = Δ v = 0` on `subgraphSet h η`, Green's
second identity reduces to pure boundary reciprocity between `z = η(x, y)` and `z = -h`. -/
theorem subgraph_green_second_identity_of_harmonic
    {h : ℝ} {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : ContDiff ℝ 1 η)
    (hη_ge : ∀ xy, -h ≤ η xy)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hsub : subgraphClosedSet h η ⊆ U)
    {u v : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U)
    (hΔu : ∀ p ∈ subgraphSet h η, Δ u p = 0)
    (hΔv : ∀ p ∈ subgraphSet h η, Δ v p = 0)
    (hF_int : ∀ i : Fin 2, IntegrableOn
      (fun p ↦ u p * partialDeriv i.castSucc v p - v p * partialDeriv i.castSucc u p)
      (subgraphSet h η) volume)
    (hdF_int : ∀ j : Fin 3, IntegrableOn
      (partialDeriv j (fun p ↦ u p * partialDeriv j v p - v p * partialDeriv j u p))
      (subgraphSet h η) volume)
    (hsurf_int : ∀ i : Fin 2, Integrable (fun xy ↦
      (surfaceEval u η xy * surfaceEval (partialDeriv i.castSucc v) η xy -
        surfaceEval v η xy * surfaceEval (partialDeriv i.castSucc u) η xy) *
        partialDeriv i η xy) volume)
    (hbot_int : Integrable (fun xy ↦
      bottomEval u h xy * bottomEval (partialDeriv 2 v) h xy -
        bottomEval v h xy * bottomEval (partialDeriv 2 u) h xy) volume) :
    (∫ xy : EuclideanSpace ℝ (Fin 2),
        (surfaceEval u η xy * surfaceFluxIntegrand (spatialGrad v) η xy -
          surfaceEval v η xy * surfaceFluxIntegrand (spatialGrad u) η xy)) -
      ∫ xy : EuclideanSpace ℝ (Fin 2),
        (bottomEval u h xy * bottomEval (partialDeriv 2 v) h xy -
          bottomEval v h xy * bottomEval (partialDeriv 2 u) h xy) = 0 := by
  have h2 := subgraph_green_second_identity hη hη_ge hU hsub hu hv hF_int hdF_int hsurf_int hbot_int
  have hlhs0 : ∫ p in subgraphSet h η, (u p * Δ v p - v p * Δ u p) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ by simp [hΔu p hp, hΔv p hp]
  rw [hlhs0] at h2
  exact h2.symm

end SubgraphGreen

end SubgraphCalculus

end
