module

public import PaperLib.Geometry.StrebelDessinModuli.FourPoleModuli
public import PaperLib.Geometry.StrebelDessinModuli.GluedStrebel

import PaperLib.Geometry.StrebelDessinModuli.ComplexCompactness
import PaperLib.Geometry.StrebelDessinModuli.ExtremalCrossing
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Extremal-Length Lower Bound for Four-Pole Strebel Moduli

Establishes an explicit positive lower bound on `‖w‖` for any Legendre-normalized unit-residue
four-pole Strebel differential `fourPoleQuadDiff w μ` (`‖w‖ ≤ 1`, `1 / 2 ≤ ‖w - 1‖`) whose surface
is biholomorphic to `GluedSurface D` via the extremal-length modulus of the separating annulus
`{2‖w‖ < ‖z‖ < 1 / 2}`:

* `norm_w_ge_of_min_edge_len`: explicit positive lower bound on `‖w‖` depending only on
  `D.G.faceCount` and `D.flatRad = D.minEdgeLen / 4`.
-/

public noncomputable section

open Complex Filter IsManifold MeasureTheory Metric OnePoint Set Topology
open scoped ENNReal Manifold

namespace TauCeti.RiemannSurface

open GluedSurface

section ExtremalMain

private theorem mem_affineChart_source_iff {p : OnePoint ℂ} :
    p ∈ (affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source ↔ p ≠ (∞ : OnePoint ℂ) := by
  rw [OnePoint.affineChart_source]; rfl

private theorem poles_iff_of_pullback_fourPole (D : GluedRibbon) {w μ : ℂ}
    (hw0 : w ≠ 0) (hw1 : w ≠ 1)
    (e : GluedSurface D ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ)
    (he_pb : (fourPoleQuadDiff w μ).pullback e = gluedStrebelDiff D)
    (x : GluedSurface D) :
    e x ∈ fourPoleSet w ↔ x ∈ GluedSurface.polesFinset D := by
  have he_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e := e.contMDiff.mdifferentiable (by simp)
  have he_ev : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e y := Filter.Eventually.of_forall he_md
  have hm : localMultiplicity e x = 1 :=
    (localMultiplicity_eq_one_iff he_ev).mpr ⟨Set.univ, Filter.univ_mem, e.injective.injOn⟩
  have hnc : ¬ EventuallyConst e (𝓝 x) :=
    (localMultiplicity_pos_iff he_ev).mp (by rw [hm]; exact Nat.one_pos)
  have hord_pb : ∀ (_ : (fourPoleQuadDiff w μ).MeromorphicAt (e x)),
      (gluedStrebelDiff D).order x = (fourPoleQuadDiff w μ).order (e x) := fun hm' ↦ by
    rw [← he_pb, QuadraticDifferential.order_pullback hm' he_ev hnc, hm]
    simp
  constructor
  · intro hp
    by_contra hnot
    have hmer : (fourPoleQuadDiff w μ).MeromorphicAt (e x) :=
      (isStrebelRingPole_fourPoleQuadDiff hw0 hw1 μ hp).2.1
    have hord_ge : (0 : WithTop ℤ) ≤ (gluedStrebelDiff D).order x :=
      (GluedSurface.holomorphicAt_gluedStrebelDiff D hnot).order_nonneg
    rw [hord_pb hmer, (isStrebelRingPole_fourPoleQuadDiff hw0 hw1 μ hp).2.2.1] at hord_ge
    exact absurd hord_ge (by decide)
  · intro hp
    rw [GluedSurface.mem_polesFinset_iff] at hp
    obtain ⟨f, rfl⟩ := hp
    by_contra hnot
    have hhol : (fourPoleQuadDiff w μ).HolomorphicAt (e (GluedSurface.polePoint D f)) :=
      holomorphicAt_fourPoleQuadDiff_of_notMem w μ hnot
    have hord_ge : (0 : WithTop ℤ) ≤ (gluedStrebelDiff D).order (GluedSurface.polePoint D f) := by
      rw [hord_pb hhol.meromorphicAt]
      exact hhol.order_nonneg
    rw [(GluedSurface.isStrebelRingPole_gluedStrebelDiff D f).2.2.1] at hord_ge
    exact absurd hord_ge (by decide)

private theorem not_all_mem_convex_chart (D : GluedRibbon)
    (e : GluedSurface D ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ)
    (idx : GluedChartIdx D.G) {Ω : Set ℂ} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩ_sub : Ω ⊆ (chartDom D idx : Set ℂ))
    {r : ℝ} (_hr : 0 < r)
    (hΩ_avoid_inf : ∀ z ∈ Ω, e ((gluedChart D idx).symm z) ≠ (∞ : OnePoint ℂ))
    {a : ℂ} (hΩ_avoid_a : ∀ z ∈ Ω, e ((gluedChart D idx).symm z) ≠ (a : OnePoint ℂ))
    (hint_ne : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (fun t : ℝ ↦ (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) θ /
        ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - a) ≠ 0) :
    ¬ ∀ θ : ℝ, e.symm (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) : ℂ) : OnePoint ℂ) ∈
        (gluedChart D idx).symm '' Ω := by
  intro hall
  let γ : ℝ → ℂ := fun t ↦ (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  let Γ : ℝ → GluedSurface D := fun t ↦ e.symm (γ t : OnePoint ℂ)
  let η : ℝ → ℂ := fun t ↦ gluedChart D idx (Γ t)
  let ψ : ℂ → ℂ := fun z ↦ affineChart (e ((gluedChart D idx).symm z))
  have htgt : (gluedChart D idx).target = (chartDom D idx : Set ℂ) :=
    GluedSurface.gluedChart_target D idx
  have hΩ_tgt : Ω ⊆ (gluedChart D idx).target := htgt.symm ▸ hΩ_sub
  have he_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e := e.contMDiff.mdifferentiable (by simp)
  have hes_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm := e.symm.contMDiff.mdifferentiable (by simp)
  have hψ_diff : DifferentiableOn ℂ ψ Ω := fun z hz ↦ by
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (gluedChart D idx).symm z :=
      mdifferentiableAt_symm_of_mem_maximalAtlas (GluedSurface.gluedChart_mem_maximalAtlas D idx)
        (hΩ_tgt hz)
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e ∘ (gluedChart D idx).symm) z := (he_md _).comp z h1
    have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (affineChart : OnePoint ℂ → ℂ)
        (e ((gluedChart D idx).symm z)) :=
      mdifferentiableAt_of_mem_maximalAtlas affineChart_mem_maxAtlas
        (mem_affineChart_source_iff.mpr (hΩ_avoid_inf z hz))
    exact (h3.comp z h2).differentiableAt.differentiableWithinAt
  have hψ_ne_a : ∀ z ∈ Ω, ψ z ≠ a := fun z hz h0 ↦ by
    apply hΩ_avoid_a z hz
    have hsrc : e ((gluedChart D idx).symm z) ∈ (affineChart : OpenPartialHomeomorph _ _).source :=
      mem_affineChart_source_iff.mpr (hΩ_avoid_inf z hz)
    have := congrArg affineChart.symm h0
    rwa [affineChart.left_inv hsrc, OnePoint.affineChart_symm_apply] at this
  have hg_diff : DifferentiableOn ℂ (fun z ↦ deriv ψ z / (ψ z - a)) Ω :=
    (hψ_diff.deriv hΩ_open).div (hψ_diff.sub (differentiableOn_const a))
      fun z hz ↦ sub_ne_zero.mpr (hψ_ne_a z hz)
  have hη_mem : ∀ θ : ℝ, η θ ∈ Ω := fun θ ↦ by
    rcases hall θ with ⟨w, hw, hwx⟩
    dsimp only [η, Γ]; rw [← hwx, (gluedChart D idx).right_inv (hΩ_tgt hw)]; exact hw
  have hΓ_src : ∀ θ : ℝ, Γ θ ∈ (gluedChart D idx).source := fun θ ↦ by
    rcases hall θ with ⟨w, hw, hwx⟩
    dsimp only [Γ]; rw [← hwx]; exact (gluedChart D idx).map_target (hΩ_tgt hw)
  have hψ_η : ∀ θ : ℝ, ψ (η θ) = γ θ := fun θ ↦ by
    dsimp only [ψ, η, Γ]
    rw [(gluedChart D idx).left_inv (hΓ_src θ), e.apply_symm_apply, OnePoint.affineChart_coe]
  have hγ_diff : Differentiable ℂ (fun z : ℂ ↦ (r : ℂ) * Complex.exp (z * Complex.I)) :=
    (differentiable_const _).mul (Complex.differentiable_exp.comp
      (differentiable_id.mul_const Complex.I))
  let F : ℂ → ℂ := fun z ↦
    gluedChart D idx (e.symm (((r : ℂ) * Complex.exp (z * Complex.I) : ℂ) : OnePoint ℂ))
  let U : Set ℂ := (fun z : ℂ ↦
      e.symm (((r : ℂ) * Complex.exp (z * Complex.I) : ℂ) : OnePoint ℂ)) ⁻¹'
      (gluedChart D idx).source
  have hU_open : IsOpen U :=
    (gluedChart D idx).open_source.preimage
      (e.symm.continuous.comp (OnePoint.continuous_coe.comp hγ_diff.continuous))
  have hF_diff : DifferentiableOn ℂ F U := fun z hz ↦ by
    have hγ_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (fun w : ℂ ↦ ((r : ℂ) * Complex.exp (w * Complex.I) : OnePoint ℂ)) z :=
      (OnePoint.contMDiff_coe.mdifferentiable (by simp) _).comp z (hγ_diff z).mdifferentiableAt
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (fun w : ℂ ↦ e.symm (((r : ℂ) * Complex.exp (w * Complex.I) : ℂ) : OnePoint ℂ)) z :=
      (hes_md _).comp z hγ_md
    have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (gluedChart D idx)
        (e.symm (((r : ℂ) * Complex.exp (z * Complex.I) : ℂ) : OnePoint ℂ)) :=
      mdifferentiableAt_of_mem_maximalAtlas (GluedSurface.gluedChart_mem_maximalAtlas D idx) hz
    exact (h3.comp z h2).differentiableAt.differentiableWithinAt
  have hη_hd : ∀ θ : ℝ, HasDerivAt η (deriv F (θ : ℂ)) θ := fun θ ↦ by
    have h1 : HasDerivAt F (deriv F (θ : ℂ)) (θ : ℂ) :=
      (hF_diff.differentiableAt (hU_open.mem_nhds (hΓ_src θ))).hasDerivAt
    simpa [η, Γ, γ, F] using h1.comp_ofReal
  have hη_cont_deriv : Continuous (deriv η) := by
    have hderiv_eq : deriv η = fun θ : ℝ ↦ deriv F (θ : ℂ) := funext fun θ ↦ (hη_hd θ).deriv
    rw [hderiv_eq]
    exact (hF_diff.deriv hU_open).continuousOn.comp_continuous Complex.continuous_ofReal
      fun θ ↦ hΓ_src θ
  have hint0 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (deriv ψ (η θ) / (ψ (η θ) - a)) * deriv η θ = 0 :=
    integral_comp_deriv_eq_zero_of_convex (by positivity) hΩ_open hΩ_conv hg_diff
      (fun θ _ ↦ hη_mem θ) (fun θ _ ↦ (hη_hd θ).deriv ▸ hη_hd θ) hη_cont_deriv.continuousOn
      (by simp only [η, Γ, γ, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I])
  have hcongr : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (deriv ψ (η θ) / (ψ (η θ) - a)) * deriv η θ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv γ θ / (γ θ - a) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hψ_at : HasDerivAt ψ (deriv ψ (η θ)) (η θ) :=
      (hψ_diff.differentiableAt (hΩ_open.mem_nhds (hη_mem θ))).hasDerivAt
    have hF_at : HasDerivAt F (deriv F (θ : ℂ)) (θ : ℂ) :=
      (hF_diff.differentiableAt (hU_open.mem_nhds (hΓ_src θ))).hasDerivAt
    have hcomp : HasDerivAt (ψ ∘ η) (deriv ψ (η θ) * deriv η θ) θ := by
      have h1 : HasDerivAt (ψ ∘ F) (deriv ψ (F (θ : ℂ)) * deriv F (θ : ℂ)) (θ : ℂ) :=
        hψ_at.comp (θ : ℂ) hF_at
      have h2 := h1.comp_ofReal
      simpa [Function.comp_def, η, Γ, γ, F, (hη_hd θ).deriv] using h2
    have hψ_η_fun : ψ ∘ η = γ := funext hψ_η
    rw [hψ_η_fun] at hcomp
    rw [div_mul_eq_mul_div, ← hcomp.deriv, hψ_η]
  exact hint_ne (hcongr.symm.trans hint0)

private theorem not_all_mem_face_of_pole_infty (D : GluedRibbon)
    (e : GluedSurface D ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ)
    (f : D.G.Face) {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2)
    (havoid0 : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      e ((gluedChart D (.face f)).symm z) ≠ ((0 : ℂ) : OnePoint ℂ))
    (havoid1 : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      e ((gluedChart D (.face f)).symm z) ≠ ((1 : ℂ) : OnePoint ℂ)) :
    ¬ ∀ θ : ℝ, e.symm (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) : ℂ) : OnePoint ℂ) ∈
        (gluedChart D (.face f)).symm '' Metric.ball 0 1 := by
  intro hall
  let γ : ℝ → ℂ := fun t ↦ (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  let u : ℝ → ℂ := fun t ↦ (γ t)⁻¹
  let Γ : ℝ → GluedSurface D := fun t ↦ e.symm (γ t : OnePoint ℂ)
  let η : ℝ → ℂ := fun t ↦ gluedChart D (.face f) (Γ t)
  let ψ : ℂ → ℂ := fun z ↦ invChart (e ((gluedChart D (.face f)).symm z))
  have htgt : (gluedChart D (.face f)).target = Metric.ball 0 1 :=
    GluedSurface.gluedChart_face_target D f
  have he_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e := e.contMDiff.mdifferentiable (by simp)
  have hes_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm := e.symm.contMDiff.mdifferentiable (by simp)
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) := fun z hz ↦ by
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (gluedChart D (.face f)).symm z :=
      mdifferentiableAt_symm_of_mem_maximalAtlas
        (GluedSurface.gluedChart_mem_maximalAtlas D (.face f)) (htgt.symm ▸ hz)
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e ∘ (gluedChart D (.face f)).symm) z :=
      (he_md _).comp z h1
    have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (invChart : OnePoint ℂ → ℂ)
        (e ((gluedChart D (.face f)).symm z)) :=
      mdifferentiableAt_atlas (OnePoint.mem_atlas_iff.mpr (Or.inr rfl))
        (by simp [OnePoint.invChart_source, havoid0 z hz])
    exact (h3.comp z h2).differentiableAt.differentiableWithinAt
  have hψ_ne1 : ∀ z ∈ Metric.ball (0 : ℂ) 1, ψ z ≠ 1 := fun z hz h1 ↦ by
    apply havoid1 z hz
    have hsrc :
        e ((gluedChart D (.face f)).symm z) ∈ (invChart : OpenPartialHomeomorph _ _).source := by
      simp [OnePoint.invChart_source, havoid0 z hz]
    have := congrArg invChart.symm h1
    rw [invChart.left_inv hsrc, OnePoint.invChart_symm_of_ne_zero one_ne_zero, inv_one] at this
    exact this
  have hg_diff : DifferentiableOn ℂ (fun z ↦ deriv ψ z / (ψ z - 1)) (Metric.ball 0 1) :=
    (hψ_diff.deriv Metric.isOpen_ball).div (hψ_diff.sub (differentiableOn_const 1))
      fun z hz ↦ sub_ne_zero.mpr (hψ_ne1 z hz)
  have hη_mem : ∀ θ : ℝ, η θ ∈ Metric.ball (0 : ℂ) 1 := fun θ ↦ by
    rcases hall θ with ⟨w, hw, hwx⟩
    dsimp only [η, Γ]; rw [← hwx, (gluedChart D (.face f)).right_inv (htgt.symm ▸ hw)]; exact hw
  have hΓ_src : ∀ θ : ℝ, Γ θ ∈ (gluedChart D (.face f)).source := fun θ ↦ by
    rcases hall θ with ⟨w, hw, hwx⟩
    dsimp only [Γ]; rw [← hwx]; exact (gluedChart D (.face f)).map_target (htgt.symm ▸ hw)
  have hψ_η : ∀ θ : ℝ, ψ (η θ) = u θ := fun θ ↦ by
    dsimp only [ψ, η, Γ, u]
    rw [(gluedChart D (.face f)).left_inv (hΓ_src θ), e.apply_symm_apply, OnePoint.invChart_coe]
  have hγ_diff : Differentiable ℂ (fun z : ℂ ↦ (r : ℂ) * Complex.exp (z * Complex.I)) :=
    (differentiable_const _).mul (Complex.differentiable_exp.comp
      (differentiable_id.mul_const Complex.I))
  let F : ℂ → ℂ := fun z ↦
    gluedChart D (.face f) (e.symm (((r : ℂ) * Complex.exp (z * Complex.I) : ℂ) : OnePoint ℂ))
  let U : Set ℂ := (fun z : ℂ ↦
      e.symm (((r : ℂ) * Complex.exp (z * Complex.I) : ℂ) : OnePoint ℂ)) ⁻¹'
      (gluedChart D (.face f)).source
  have hU_open : IsOpen U :=
    (gluedChart D (.face f)).open_source.preimage
      (e.symm.continuous.comp (OnePoint.continuous_coe.comp hγ_diff.continuous))
  have hF_diff : DifferentiableOn ℂ F U := fun z hz ↦ by
    have hγ_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (fun w : ℂ ↦ ((r : ℂ) * Complex.exp (w * Complex.I) : OnePoint ℂ)) z :=
      (OnePoint.contMDiff_coe.mdifferentiable (by simp) _).comp z (hγ_diff z).mdifferentiableAt
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (fun w : ℂ ↦ e.symm (((r : ℂ) * Complex.exp (w * Complex.I) : ℂ) : OnePoint ℂ)) z :=
      (hes_md _).comp z hγ_md
    have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (gluedChart D (.face f))
        (e.symm (((r : ℂ) * Complex.exp (z * Complex.I) : ℂ) : OnePoint ℂ)) :=
      mdifferentiableAt_of_mem_maximalAtlas
        (GluedSurface.gluedChart_mem_maximalAtlas D (.face f)) hz
    exact (h3.comp z h2).differentiableAt.differentiableWithinAt
  have hη_hd : ∀ θ : ℝ, HasDerivAt η (deriv F (θ : ℂ)) θ := fun θ ↦ by
    have h1 : HasDerivAt F (deriv F (θ : ℂ)) (θ : ℂ) :=
      (hF_diff.differentiableAt (hU_open.mem_nhds (hΓ_src θ))).hasDerivAt
    simpa [η, Γ, γ, F] using h1.comp_ofReal
  have hη'_cont : Continuous (deriv η) := by
    have hderiv_eq : deriv η = fun θ : ℝ ↦ deriv F (θ : ℂ) := funext fun θ ↦ (hη_hd θ).deriv
    rw [hderiv_eq]
    exact (hF_diff.deriv hU_open).continuousOn.comp_continuous Complex.continuous_ofReal
      fun θ ↦ hΓ_src θ
  have hint0 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (deriv ψ (η θ) / (ψ (η θ) - 1)) * deriv η θ = 0 :=
    integral_comp_deriv_eq_zero_of_convex (by positivity) Metric.isOpen_ball (convex_ball 0 1)
      hg_diff (fun θ _ ↦ hη_mem θ) (fun θ _ ↦ (hη_hd θ).deriv ▸ hη_hd θ) hη'_cont.continuousOn
      (by simp only [η, Γ, γ, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I])
  have hcongr : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (deriv ψ (η θ) / (ψ (η θ) - 1)) * deriv η θ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv u θ / (u θ - 1) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hψ_at : HasDerivAt ψ (deriv ψ (η θ)) (η θ) :=
      (hψ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hη_mem θ))).hasDerivAt
    have hF_at : HasDerivAt F (deriv F (θ : ℂ)) (θ : ℂ) :=
      (hF_diff.differentiableAt (hU_open.mem_nhds (hΓ_src θ))).hasDerivAt
    have hcomp : HasDerivAt (ψ ∘ η) (deriv ψ (η θ) * deriv η θ) θ := by
      have h1 : HasDerivAt (ψ ∘ F) (deriv ψ (F (θ : ℂ)) * deriv F (θ : ℂ)) (θ : ℂ) :=
        hψ_at.comp (θ : ℂ) hF_at
      have h2 := h1.comp_ofReal
      simpa [Function.comp_def, η, Γ, γ, F, (hη_hd θ).deriv] using h2
    have hψ_η_fun : ψ ∘ η = u := funext hψ_η
    rw [hψ_η_fun] at hcomp
    rw [div_mul_eq_mul_div, ← hcomp.deriv, hψ_η]
  exact inv_circle_integral_deriv_div_sub_one hr0 hr (hcongr.symm.trans hint0)

private theorem not_all_mem_face_disk (D : GluedRibbon) {w μ : ℂ}
    (hw0 : w ≠ 0) (hw1 : w ≠ 1)
    (e : GluedSurface D ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ)
    (he_pb : (fourPoleQuadDiff w μ).pullback e = gluedStrebelDiff D)
    (f : D.G.Face) {r : ℝ} (hr0 : 0 < r) (hrw : 2 * ‖w‖ < r) (hrhalf : r < 1 / 2) :
    ¬ ∀ θ : ℝ, e.symm (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) : ℂ) : OnePoint ℂ) ∈
        (gluedChart D (.face f)).symm '' Metric.ball 0 1 := by
  have havoid : ∀ p ∈ fourPoleSet w, e (GluedSurface.polePoint D f) ≠ p →
      ∀ z ∈ Metric.ball (0 : ℂ) 1, e ((gluedChart D (.face f)).symm z) ≠ p := by
    intro p hp hne z hz heq
    have hpole := (poles_iff_of_pullback_fourPole D hw0 hw1 e he_pb _).mp (heq ▸ hp)
    have hz_dom : z ∈ chartDom D (.face f) := by rwa [GluedSurface.mem_chartDom_face]
    rw [GluedSurface.gluedChart_symm_apply D (.face f) hz_dom, GluedSurface.gluedEmbed_face,
      GluedSurface.faceEmbed_apply, GluedSurface.mem_polesFinset_iff] at hpole
    obtain ⟨f', hf'⟩ := hpole
    have hz0 : z = 0 := by cases hf'; rfl
    apply hne
    rw [← heq, GluedSurface.gluedChart_symm_apply D (.face f) hz_dom]
    congr 1; simp only [GluedSurface.gluedEmbed_face, GluedSurface.faceEmbed_apply, hz0]; rfl
  by_cases hinf : e (GluedSurface.polePoint D f) = (∞ : OnePoint ℂ)
  · refine not_all_mem_face_of_pole_infty D e f hr0 hrhalf ?_ ?_
    · exact havoid ((0 : ℂ) : OnePoint ℂ) (by simp)
        (by rw [hinf]; exact (OnePoint.coe_ne_infty _).symm)
    · exact havoid ((1 : ℂ) : OnePoint ℂ) (by simp)
        (by rw [hinf]; exact (OnePoint.coe_ne_infty _).symm)
  · have hav_inf := havoid (∞ : OnePoint ℂ) (by simp) hinf
    by_cases h0 : e (GluedSurface.polePoint D f) = ((0 : ℂ) : OnePoint ℂ)
    · exact not_all_mem_convex_chart D e (.face f) Metric.isOpen_ball (convex_ball 0 1)
        (fun z hz ↦ hz) hr0 hav_inf
        (havoid (w : OnePoint ℂ) (by simp)
          (by rw [h0]; exact fun h ↦ hw0 (OnePoint.coe_injective h).symm))
        (circle_integral_deriv_div_sub hrw)
    · exact not_all_mem_convex_chart D e (.face f) Metric.isOpen_ball (convex_ball 0 1)
        (fun z hz ↦ hz) hr0 hav_inf (a := 0) (havoid ((0 : ℂ) : OnePoint ℂ) (by simp) h0)
        (by simpa only [sub_zero] using circle_integral_deriv_div_self hr0)

private theorem chart_curve_deriv_and_speed (D : GluedRibbon) {w μ : ℂ}
    (e : GluedSurface D ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ)
    (he_pb : (fourPoleQuadDiff w μ).pullback e = gluedStrebelDiff D)
    (idx : GluedChartIdx D.G) {r s₁ s₂ : ℝ} (hr : 0 < r)
    (hsrc : ∀ θ ∈ Set.Icc s₁ s₂,
      e.symm (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) : ℂ) : OnePoint ℂ) ∈
        (gluedChart D idx).source) :
    let γ : ℝ → ℂ := fun θ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let z : ℝ → ℂ := fun θ ↦ gluedChart D idx (e.symm (γ θ : OnePoint ℂ))
    (∀ θ ∈ Set.Icc s₁ s₂, HasDerivAt z (deriv z θ) θ) ∧
    ContinuousOn (deriv z) (Set.Icc s₁ s₂) ∧
    (∀ θ ∈ Set.Icc s₁ s₂,
      Real.sqrt ‖(gluedStrebelDiff D).coeff (gluedChart D idx) (z θ)‖ * ‖deriv z θ‖ =
        Real.sqrt ‖(fourPoleQuadDiff w μ).coeff affineChart (γ θ)‖ * r) := by
  intro γ z
  have he_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e := e.contMDiff.mdifferentiable (by simp)
  have hes_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm := e.symm.contMDiff.mdifferentiable (by simp)
  have he_pb_symm : (gluedStrebelDiff D).pullback e.symm = fourPoleQuadDiff w μ := by
    rw [← he_pb, ← (fourPoleQuadDiff w μ).pullback_comp hes_md he_md,
      show (⇑e ∘ ⇑e.symm) = id from funext e.apply_symm_apply, QuadraticDifferential.pullback_id]
  let W : Set ℂ := {u : ℂ | e.symm (u : OnePoint ℂ) ∈ (gluedChart D idx).source}
  have hW_open : IsOpen W :=
    (gluedChart D idx).open_source.preimage (e.symm.continuous.comp OnePoint.continuous_coe)
  let F : ℂ → ℂ := fun u ↦ gluedChart D idx (e.symm (u : OnePoint ℂ))
  have hF_diff : DifferentiableOn ℂ F W := fun u hu ↦ by
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ((↑) : ℂ → OnePoint ℂ) u :=
      OnePoint.contMDiff_coe.mdifferentiable (by simp) u
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun v : ℂ ↦ e.symm (v : OnePoint ℂ)) u :=
      (hes_md _).comp u h1
    have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (gluedChart D idx) (e.symm (u : OnePoint ℂ)) :=
      mdifferentiableAt_of_mem_maximalAtlas (GluedSurface.gluedChart_mem_maximalAtlas D idx) hu
    exact ((h3.comp u h2).differentiableAt).differentiableWithinAt
  have hγ_hd_C : ∀ θ : ℝ,
      HasDerivAt (fun t : ℂ ↦ (r : ℂ) * Complex.exp (t * Complex.I))
        (γ θ * Complex.I) (θ : ℂ) := fun θ ↦ by
    have h1 : HasDerivAt (fun t : ℂ ↦ t * Complex.I) Complex.I (θ : ℂ) := by
      simpa using (hasDerivAt_id (θ : ℂ)).mul_const Complex.I
    refine (((Complex.hasDerivAt_exp _).comp (θ : ℂ) h1).const_mul (r : ℂ)).congr_deriv ?_
    dsimp only [γ]; ring
  have hz_hd_val : ∀ θ ∈ Set.Icc s₁ s₂,
      HasDerivAt z (deriv F (γ θ) * (γ θ * Complex.I)) θ := fun θ hθ ↦ by
    have hF_hd : HasDerivAt F (deriv F (γ θ)) (γ θ) :=
      (hF_diff.differentiableAt (hW_open.mem_nhds (hsrc θ hθ))).hasDerivAt
    exact (hF_hd.comp (θ : ℂ) (hγ_hd_C θ)).comp_ofReal
  have hγ_cont : Continuous γ :=
    continuous_const.mul (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const))
  refine ⟨fun θ hθ ↦ (hz_hd_val θ hθ).deriv ▸ hz_hd_val θ hθ, ?_, ?_⟩
  · refine ContinuousOn.congr ?_ (fun θ hθ ↦ (hz_hd_val θ hθ).deriv)
    exact ((hF_diff.deriv hW_open).continuousOn.comp hγ_cont.continuousOn hsrc).mul
      (hγ_cont.continuousOn.mul continuousOn_const)
  · intro θ hθ
    have hpb := (gluedStrebelDiff D).coeff_pullback affineChart_mem_maxAtlas
      (GluedSurface.gluedChart_mem_maximalAtlas D idx)
      (mem_affineChart_source_iff.mpr (OnePoint.coe_ne_infty (γ θ)))
      (hsrc θ hθ) (hes_md (γ θ : OnePoint ℂ))
    rw [he_pb_symm, OnePoint.affineChart_coe] at hpb
    have hcomp_F : ((gluedChart D idx ∘ e.symm) ∘ affineChart.symm) = F := funext fun u ↦ by
      simp [F]
    rw [hcomp_F] at hpb
    have hnorm_pb : ‖(fourPoleQuadDiff w μ).coeff affineChart (γ θ)‖ =
        ‖(gluedStrebelDiff D).coeff (gluedChart D idx) (z θ)‖ * ‖deriv F (γ θ)‖ ^ 2 := by
      have := congrArg norm hpb
      simpa [z, norm_mul, norm_pow] using this
    have hnorm_dz : ‖deriv z θ‖ = ‖deriv F (γ θ)‖ * r := by
      rw [(hz_hd_val θ hθ).deriv, norm_mul, norm_mul, Complex.norm_I, mul_one]
      simp only [γ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [hnorm_pb, Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), hnorm_dz]
    ring

/-- **Extremal-length lower bound for Legendre four-pole Strebel differentials**:
if `fourPoleQuadDiff w μ` (`‖w‖ ≤ 1`, `1 / 2 ≤ ‖w - 1‖`) pulls back under a biholomorphism
`e : GluedSurface D ≃ₘ^(⊤) OnePoint ℂ` to `gluedStrebelDiff D` with unit face perimeters, then
`‖w‖` is bounded below by an explicit positive constant depending only on `D.G.faceCount` and
`D.flatRad`. -/
theorem norm_w_ge_of_min_edge_len (D : GluedRibbon)
    (hperim : ∀ f : D.G.Face, D.facePerim f = 1)
    {w μ : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1)
    (e : GluedSurface D ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ)
    (he_pb : (fourPoleQuadDiff w μ).pullback e = gluedStrebelDiff D) :
    min (1 / 4 : ℝ) ((1 / 4 : ℝ) *
      Real.exp (-(D.G.faceCount : ℝ) * Real.log 2 /
        (min (D.flatRad / 4) (Real.log (3 / 2) / (2 * Real.pi))) ^ 2)) ≤ ‖w‖ := by
  by_cases hw_big : (1 / 4 : ℝ) ≤ ‖w‖
  · exact (min_le_left _ _).trans hw_big
  push Not at hw_big
  refine (min_le_right _ _).trans ?_
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have he_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e := e.contMDiff.mdifferentiable (by simp)
  have hes_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm := e.symm.contMDiff.mdifferentiable (by simp)
  let c₁ : ℝ := min (D.flatRad / 4) (Real.log (3 / 2) / (2 * Real.pi))
  have hc₁_pos : 0 < c₁ := lt_min (by linarith [D.flatRad_pos])
    (div_pos (Real.log_pos (by norm_num)) (by positivity))
  -- Truncated complement `V_trunc` avoiding the inner half-disks of every face.
  let V_trunc : Set (GluedSurface D) :=
    (⋃ f : D.G.Face, (gluedChart D (.face f)).symm '' Metric.closedBall (0 : ℂ) (1 / 2))ᶜ
  have hV_open : IsOpen V_trunc := by
    refine isOpen_compl_iff.mpr (isClosed_iUnion_of_finite fun f ↦ ?_)
    have hsub : Metric.closedBall (0 : ℂ) (1 / 2) ⊆ (gluedChart D (.face f)).target := by
      rw [GluedSurface.gluedChart_face_target]
      exact Metric.closedBall_subset_ball (by norm_num)
    exact ((isCompact_closedBall (0 : ℂ) (1 / 2)).image_of_continuousOn
      ((gluedChart D (.face f)).continuousOn_invFun.mono hsub)).isClosed
  let U_trunc : Set ℂ := {u : ℂ | (u : OnePoint ℂ) ∈ e '' V_trunc}
  have hU_open : IsOpen U_trunc :=
    (e.toHomeomorph.isOpenMap V_trunc hV_open).preimage OnePoint.continuous_coe
  classical
  let ρ : ℂ → ℝ := fun u ↦
    if u ∈ U_trunc then Real.sqrt ‖(fourPoleQuadDiff w μ).coeff affineChart u‖ else 0
  have hρ_nonneg : ∀ u, 0 ≤ ρ u := fun u ↦ by dsimp only [ρ]; split_ifs <;> positivity
  have hρ_meas : Measurable ρ := by
    have hcoeff_meas : Measurable (fun u : ℂ ↦ (fourPoleQuadDiff w μ).coeff affineChart u) := by
      simp_rw [coeff_fourPoleQuadDiff_affineChart]
      have hpoly : Continuous (fun u : ℂ ↦ (fourPoleNumerator w μ).eval u) :=
        (fourPoleNumerator w μ).continuous
      exact (continuous_const.mul hpoly).measurable.div
        (((continuous_id.pow 2).mul ((continuous_id.sub continuous_const).pow 2)).mul
          ((continuous_id.sub continuous_const).pow 2)).measurable
    exact Measurable.ite hU_open.measurableSet
      (Real.continuous_sqrt.measurable.comp (continuous_norm.measurable.comp hcoeff_meas))
      measurable_const
  -- Step 1: Area upper bound `∫⁻ u in U_trunc, ofReal (ρ u ^ 2) ≤ ofReal (F * log 2 / (2π))`.
  have harea_le : ∫⁻ u in U_trunc, ENNReal.ofReal (ρ u ^ 2) ≤
      ENNReal.ofReal ((D.G.faceCount : ℝ) * Real.log 2 / (2 * Real.pi)) := by
    let A_f : Set ℂ := {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 1}
    let ψ_f : D.G.Face → ℂ → ℂ := fun f z ↦ affineChart (e ((gluedChart D (.face f)).symm z))
    let S_e : D.G.Edge → Set ℂ := fun ed ↦ {ζ : ℂ | 0 < ζ.re ∧ ζ.re < D.w ed ∧ ζ.im = 0}
    let ψ_e : D.G.Edge → ℂ → ℂ := fun ed ζ ↦ affineChart (e ((gluedChart D (.edge ed)).symm ζ))
    let V_pts : Set ℂ := ⋃ v : D.G.Vertex, {affineChart (e (GluedSurface.vertex v))}
    have hU_sub : U_trunc ⊆ (⋃ f : D.G.Face, ψ_f f '' A_f) ∪
        ((⋃ ed : D.G.Edge, ψ_e ed '' S_e ed) ∪ V_pts) := by
      intro u hu
      obtain ⟨x, hxV, hxu⟩ := hu
      cases x with
      | face f z hz =>
          left
          refine Set.mem_iUnion.mpr ⟨f, z, ⟨?_, hz⟩, ?_⟩
          · by_contra hle; push Not at hle
            apply hxV
            refine Set.mem_iUnion.mpr ⟨f, z, mem_closedBall_zero_iff.mpr hle, ?_⟩
            have hz_dom : z ∈ chartDom D (.face f) := by
              rw [GluedSurface.mem_chartDom_face, mem_ball_zero_iff]; exact hz
            rw [GluedSurface.gluedChart_symm_apply D (.face f) hz_dom]; rfl
          · have hz_dom : z ∈ chartDom D (.face f) := by
              rw [GluedSurface.mem_chartDom_face, mem_ball_zero_iff]; exact hz
            dsimp only [ψ_f]
            rw [GluedSurface.gluedChart_symm_apply D (.face f) hz_dom]
            change affineChart (e (GluedSurface.face f z hz)) = u
            rw [hxu, OnePoint.affineChart_coe]
      | edge ed t ht =>
          right; left
          have hdom : (t : ℂ) ∈ chartDom D (.edge ed) := by
            simpa [GluedSurface.mem_chartDom_edge] using ht
          refine Set.mem_iUnion.mpr
            ⟨ed, (t : ℂ), ⟨by simpa using ht.1, by simpa using ht.2, by simp⟩, ?_⟩
          dsimp only [ψ_e]
          rw [GluedSurface.gluedChart_symm_apply D (.edge ed) hdom, GluedSurface.gluedEmbed_edge,
            GluedSurface.edgeEmbed_of_im_zero D ed ⟨(t : ℂ), hdom⟩ (by simp)]
          simpa using congrArg affineChart hxu
      | vertex v =>
          right; right
          exact Set.mem_iUnion.mpr
            ⟨v, by rw [Set.mem_singleton_iff, hxu, OnePoint.affineChart_coe]⟩
    have hV_pts_zero : volume V_pts = 0 :=
      measure_iUnion_null fun _ ↦ measure_singleton _
    have hS_e_zero : ∀ ed : D.G.Edge, volume (ψ_e ed '' S_e ed) = 0 := by
      intro ed
      have hSe_meas : MeasurableSet (S_e ed) :=
        (isOpen_lt continuous_const Complex.continuous_re).measurableSet.inter
          ((isOpen_lt Complex.continuous_re continuous_const).measurableSet.inter
            (isClosed_eq Complex.continuous_im continuous_const).measurableSet)
      have hSe_vol0 : volume (S_e ed) = 0 := by
        let K : Submodule ℝ ℂ := LinearMap.ker Complex.imCLM.toLinearMap
        have hK_ne : K ≠ ⊤ := by
          intro htop
          have hI : Complex.I ∈ K := htop.symm ▸ Submodule.mem_top
          simp [K] at hI
        have hsub : S_e ed ⊆ (K : Set ℂ) := fun ζ hζ ↦ hζ.2.2
        exact measure_mono_null hsub (Measure.addHaar_submodule volume K hK_ne)
      have havoid_inf : ∀ ζ ∈ S_e ed, e ((gluedChart D (.edge ed)).symm ζ) ≠ (∞ : OnePoint ℂ) := by
        intro ζ hζ hinf
        have hdom : ζ ∈ chartDom D (.edge ed) := ⟨hζ.1, hζ.2.1⟩
        have hpole := (poles_iff_of_pullback_fourPole D hw0 hw1 e he_pb _).mp
          (by rw [hinf, mem_fourPoleSet]; right; right; right; rfl)
        rw [GluedSurface.gluedChart_symm_apply D (.edge ed) hdom, GluedSurface.gluedEmbed_edge,
          GluedSurface.edgeEmbed_of_im_zero D ed ⟨ζ, hdom⟩ hζ.2.2,
          GluedSurface.mem_polesFinset_iff] at hpole
        rcases hpole with ⟨f, hf⟩; cases hf
      have hψ_diff : ∀ ζ ∈ S_e ed, HasFDerivWithinAt (ψ_e ed)
          (fderiv ℝ (ψ_e ed) ζ) (S_e ed) ζ := fun ζ hζ ↦ by
        have hdom : ζ ∈ (gluedChart D (.edge ed)).target := by
          rw [GluedSurface.gluedChart_target]; exact ⟨hζ.1, hζ.2.1⟩
        have h1 := mdifferentiableAt_symm_of_mem_maximalAtlas
          (GluedSurface.gluedChart_mem_maximalAtlas D (.edge ed)) hdom
        have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e ∘ (gluedChart D (.edge ed)).symm) ζ :=
          (he_md _).comp ζ h1
        have h3 := mdifferentiableAt_of_mem_maximalAtlas affineChart_mem_maxAtlas
          (mem_affineChart_source_iff.mpr (havoid_inf ζ hζ))
        exact ((h3.comp ζ h2).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
      have hψ_inj : Set.InjOn (ψ_e ed) (S_e ed) := by
        intro ζ₁ hζ₁ ζ₂ hζ₂ heq
        have h1 : e ((gluedChart D (.edge ed)).symm ζ₁) =
            e ((gluedChart D (.edge ed)).symm ζ₂) := by
          have := congrArg affineChart.symm heq
          rwa [affineChart.left_inv (mem_affineChart_source_iff.mpr (havoid_inf ζ₁ hζ₁)),
            affineChart.left_inv (mem_affineChart_source_iff.mpr (havoid_inf ζ₂ hζ₂))] at this
        have h2 := e.injective h1
        have hdom₁ : ζ₁ ∈ (gluedChart D (.edge ed)).target := by
          rw [GluedSurface.gluedChart_target]; exact ⟨hζ₁.1, hζ₁.2.1⟩
        have hdom₂ : ζ₂ ∈ (gluedChart D (.edge ed)).target := by
          rw [GluedSurface.gluedChart_target]; exact ⟨hζ₂.1, hζ₂.2.1⟩
        have := congrArg (gluedChart D (.edge ed)) h2
        rwa [(gluedChart D (.edge ed)).right_inv hdom₁,
          (gluedChart D (.edge ed)).right_inv hdom₂] at this
      have hvol := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
        hSe_meas hψ_diff hψ_inj (fun _ ↦ 1)
      simp only [setLIntegral_one, mul_one] at hvol
      rw [hvol]
      exact setLIntegral_measure_zero _ _ hSe_vol0
    have hface_area : ∀ f : D.G.Face,
        ∫⁻ u in ψ_f f '' A_f, ENNReal.ofReal (ρ u ^ 2) ≤
          ENNReal.ofReal (Real.log 2 / (2 * Real.pi)) := by
      intro f
      have hAf_open : IsOpen A_f :=
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
      have hAf_tgt : A_f ⊆ (gluedChart D (.face f)).target := fun z hz ↦ by
        rw [GluedSurface.gluedChart_face_target, mem_ball_zero_iff]; exact hz.2
      have havoid_pole : ∀ z ∈ A_f, e ((gluedChart D (.face f)).symm z) ∉ fourPoleSet w := by
        intro z hz hp
        have hpole := (poles_iff_of_pullback_fourPole D hw0 hw1 e he_pb _).mp hp
        have hdom : z ∈ chartDom D (.face f) := by
          rw [GluedSurface.mem_chartDom_face, mem_ball_zero_iff]; exact hz.2
        rw [GluedSurface.gluedChart_symm_apply D (.face f) hdom, GluedSurface.gluedEmbed_face,
          GluedSurface.faceEmbed_apply, GluedSurface.mem_polesFinset_iff] at hpole
        obtain ⟨f', hf'⟩ := hpole
        have hz0 : z = 0 := by cases hf'; rfl
        have := hz.1; rw [hz0, norm_zero] at this; linarith
      have havoid_inf : ∀ z ∈ A_f, e ((gluedChart D (.face f)).symm z) ≠ (∞ : OnePoint ℂ) :=
        fun z hz hinf ↦ havoid_pole z hz (by rw [hinf, mem_fourPoleSet]; right; right; right; rfl)
      have hψ_hd : ∀ z ∈ A_f, HasDerivAt (ψ_f f) (deriv (ψ_f f) z) z := fun z hz ↦ by
        have h1 := mdifferentiableAt_symm_of_mem_maximalAtlas
          (GluedSurface.gluedChart_mem_maximalAtlas D (.face f)) (hAf_tgt hz)
        have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e ∘ (gluedChart D (.face f)).symm) z :=
          (he_md _).comp z h1
        have h3 := mdifferentiableAt_of_mem_maximalAtlas affineChart_mem_maxAtlas
          (mem_affineChart_source_iff.mpr (havoid_inf z hz))
        exact (h3.comp z h2).differentiableAt.hasDerivAt
      have hψ_fderiv : ∀ z ∈ A_f, HasFDerivWithinAt (ψ_f f)
          (fderiv ℝ (ψ_f f) z) A_f z := fun z hz ↦
        ((hψ_hd z hz).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
      have hψ_inj : Set.InjOn (ψ_f f) A_f := by
        intro z₁ hz₁ z₂ hz₂ heq
        have h1 : e ((gluedChart D (.face f)).symm z₁) =
            e ((gluedChart D (.face f)).symm z₂) := by
          have := congrArg affineChart.symm heq
          rwa [affineChart.left_inv (mem_affineChart_source_iff.mpr (havoid_inf z₁ hz₁)),
            affineChart.left_inv (mem_affineChart_source_iff.mpr (havoid_inf z₂ hz₂))] at this
        have h2 := e.injective h1
        have := congrArg (gluedChart D (.face f)) h2
        rwa [(gluedChart D (.face f)).right_inv (hAf_tgt hz₁),
          (gluedChart D (.face f)).right_inv (hAf_tgt hz₂)] at this
      rw [MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
        hAf_open.measurableSet hψ_fderiv hψ_inj]
      have hpt_le : ∀ z ∈ A_f,
          ENNReal.ofReal |(fderiv ℝ (ψ_f f) z).det| * ENNReal.ofReal (ρ (ψ_f f z) ^ 2) ≤
            ENNReal.ofReal (1 / (4 * Real.pi ^ 2 * ‖z‖ ^ 2)) := by
        intro z hz
        have hdet : |(fderiv ℝ (ψ_f f) z).det| = ‖deriv (ψ_f f) z‖ ^ 2 :=
          abs_det_fderiv_of_hasDerivAt (hψ_hd z hz)
        rw [hdet, ← ENNReal.ofReal_mul (sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hρ_le : ρ (ψ_f f z) ^ 2 ≤ ‖(fourPoleQuadDiff w μ).coeff affineChart (ψ_f f z)‖ := by
          dsimp only [ρ]
          split_ifs
          · rw [Real.sq_sqrt (norm_nonneg _)]
          · simp only [sq, mul_zero]; exact norm_nonneg _
        have hpb := (fourPoleQuadDiff w μ).coeff_pullback
          (GluedSurface.gluedChart_mem_maximalAtlas D (.face f)) affineChart_mem_maxAtlas
          ((gluedChart D (.face f)).map_target (hAf_tgt hz))
          (mem_affineChart_source_iff.mpr (havoid_inf z hz)) (he_md _)
        rw [he_pb, (gluedChart D (.face f)).right_inv (hAf_tgt hz)] at hpb
        have hnorm_pb : ‖(gluedStrebelDiff D).coeff (gluedChart D (.face f)) z‖ =
            ‖(fourPoleQuadDiff w μ).coeff affineChart (ψ_f f z)‖ * ‖deriv (ψ_f f) z‖ ^ 2 := by
          have := congrArg norm hpb
          simpa [ψ_f, norm_mul, norm_pow, Function.comp_def] using this
        have hcoeff_f : ‖(gluedStrebelDiff D).coeff (gluedChart D (.face f)) z‖ =
            1 / (4 * Real.pi ^ 2 * ‖z‖ ^ 2) := by
          have hz0 : z ≠ 0 := by intro h0; have := hz.1; rw [h0, norm_zero] at this; linarith
          rw [GluedSurface.coeff_gluedStrebelDiff_face D f (mem_ball_zero_iff.mpr hz.2),
            hperim f]
          simp only [hz0, ↓reduceIte, Complex.ofReal_one, norm_div, norm_neg, norm_pow, norm_one,
            norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
          ring
        calc ‖deriv (ψ_f f) z‖ ^ 2 * ρ (ψ_f f z) ^ 2
            ≤ ‖deriv (ψ_f f) z‖ ^ 2 *
                ‖(fourPoleQuadDiff w μ).coeff affineChart (ψ_f f z)‖ :=
              mul_le_mul_of_nonneg_left hρ_le (sq_nonneg _)
          _ = ‖(gluedStrebelDiff D).coeff (gluedChart D (.face f)) z‖ := by
              rw [hnorm_pb, mul_comm]
          _ = 1 / (4 * Real.pi ^ 2 * ‖z‖ ^ 2) := hcoeff_f
      refine (setLIntegral_mono' hAf_open.measurableSet hpt_le).trans ?_
      -- Evaluate the radial integral over `{1 / 2 < ‖z‖ < 1}` in polar coordinates.
      rw [← lintegral_indicator hAf_open.measurableSet, ← Complex.lintegral_comp_polarCoord_symm]
      have hpol_eq : ∀ p ∈ Complex.polarCoord.target,
          ENNReal.ofReal p.1 •
            A_f.indicator (fun z : ℂ ↦ ENNReal.ofReal (1 / (4 * Real.pi ^ 2 * ‖z‖ ^ 2)))
              (Complex.polarCoord.symm p) =
          (Set.Ioo (1 / 2 : ℝ) 1).indicator
            (fun r : ℝ ↦ ENNReal.ofReal (1 / (4 * Real.pi ^ 2 * r))) p.1 := by
        intro p hp
        have hp1_pos : 0 < p.1 := hp.1
        have hnorm_p : ‖Complex.polarCoord.symm p‖ = p.1 := by
          rw [Complex.polarCoord_symm_apply, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hp1_pos.le]
          have hcs : ‖(Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I‖ = 1 := by
            rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I,
              Complex.norm_exp_ofReal_mul_I]
          rw [hcs, mul_one]
        by_cases hr : p.1 ∈ Set.Ioo (1 / 2 : ℝ) 1
        · have hmem : Complex.polarCoord.symm p ∈ A_f := by
            simp only [A_f, Set.mem_ofPred_eq, hnorm_p]; exact hr
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hr, smul_eq_mul, hnorm_p,
            ← ENNReal.ofReal_mul hp1_pos.le]
          congr 1; field_simp [hp1_pos.ne']
        · have hnot : Complex.polarCoord.symm p ∉ A_f := by
            simp only [A_f, Set.mem_ofPred_eq, hnorm_p]; exact hr
          rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hr, smul_zero]
      rw [polarCoord_target,
        setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hpol_eq,
        show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, ← Measure.prod_restrict]
      have hrad_meas : Measurable ((Set.Ioo (1 / 2 : ℝ) 1).indicator
          (fun r : ℝ ↦ ENNReal.ofReal (1 / (4 * Real.pi ^ 2 * r)))) :=
        Measurable.indicator (ENNReal.continuous_ofReal.measurable.comp
          (measurable_const.div (measurable_const.mul measurable_id))) measurableSet_Ioo
      have hrad_meas_prod : Measurable (fun x : ℝ × ℝ ↦ (Set.Ioo (1 / 2 : ℝ) 1).indicator
          (fun r : ℝ ↦ ENNReal.ofReal (1 / (4 * Real.pi ^ 2 * r))) x.1) :=
        hrad_meas.comp measurable_fst
      rw [MeasureTheory.lintegral_prod _ hrad_meas_prod.aemeasurable]
      simp_rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
      rw [lintegral_mul_const _ hrad_meas]
      have hIoo_sub : Set.Ioo (1 / 2 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) := fun r hr ↦ by
        change 0 < r; linarith [hr.1]
      rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.mpr hIoo_sub]
      have hInt : ∫ r in (1 / 2 : ℝ)..1, (1 / (4 * Real.pi ^ 2 * r)) =
          Real.log 2 / (4 * Real.pi ^ 2) := by
        have hhd : ∀ r ∈ Set.uIcc (1 / 2 : ℝ) 1,
            HasDerivAt (fun t : ℝ ↦ Real.log t / (4 * Real.pi ^ 2))
              (1 / (4 * Real.pi ^ 2 * r)) r := fun r hr ↦ by
          rw [Set.uIcc_of_le (by norm_num)] at hr
          have hr0 : r ≠ 0 := by linarith [hr.1]
          have h := (Real.hasDerivAt_log hr0).div_const (4 * Real.pi ^ 2)
          convert h using 1; field_simp [hr0, Real.pi_ne_zero]
        have hcont : ContinuousOn (fun r : ℝ ↦ 1 / (4 * Real.pi ^ 2 * r))
            (Set.uIcc (1 / 2 : ℝ) 1) := fun r hr ↦ by
          rw [Set.uIcc_of_le (by norm_num)] at hr
          exact (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
            (mul_ne_zero (by positivity) (by change r ≠ 0; linarith [hr.1]))).continuousWithinAt
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhd hcont.intervalIntegrable,
          Real.log_one, zero_div, zero_sub, Real.log_div one_ne_zero two_ne_zero,
          Real.log_one, zero_sub, neg_div, neg_neg]
      have hIoo_eq : ∫⁻ r in Set.Ioo (1 / 2 : ℝ) 1,
          ENNReal.ofReal (1 / (4 * Real.pi ^ 2 * r)) =
          ENNReal.ofReal (Real.log 2 / (4 * Real.pi ^ 2)) := by
        rw [← hInt, intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
          MeasureTheory.integral_Ioc_eq_integral_Ioo,
          MeasureTheory.ofReal_integral_eq_lintegral_ofReal]
        · have hcont : ContinuousOn (fun r : ℝ ↦ 1 / (4 * Real.pi ^ 2 * r))
              (Set.Icc (1 / 2 : ℝ) 1) := fun r hr ↦
            (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
              (mul_ne_zero (by positivity) (by change r ≠ 0; linarith [hr.1]))).continuousWithinAt
          exact (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          have hrpos : 0 < r := by linarith [hr.1]
          positivity
      rw [hIoo_eq, show Real.pi - -Real.pi = 2 * Real.pi by ring,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      field_simp [Real.pi_ne_zero]; ring
    calc ∫⁻ u in U_trunc, ENNReal.ofReal (ρ u ^ 2)
        ≤ ∫⁻ u in (⋃ f : D.G.Face, ψ_f f '' A_f) ∪
            ((⋃ ed : D.G.Edge, ψ_e ed '' S_e ed) ∪ V_pts), ENNReal.ofReal (ρ u ^ 2) :=
          lintegral_mono_set hU_sub
      _ ≤ (∫⁻ u in ⋃ f : D.G.Face, ψ_f f '' A_f, ENNReal.ofReal (ρ u ^ 2)) +
            ((∫⁻ u in ⋃ ed : D.G.Edge, ψ_e ed '' S_e ed, ENNReal.ofReal (ρ u ^ 2)) +
              ∫⁻ u in V_pts, ENNReal.ofReal (ρ u ^ 2)) :=
          (lintegral_union_le _ _ _).trans (add_le_add le_rfl (lintegral_union_le _ _ _))
      _ ≤ (∑ f : D.G.Face, ∫⁻ u in ψ_f f '' A_f, ENNReal.ofReal (ρ u ^ 2)) + (0 + 0) := by
          refine add_le_add ?_ (add_le_add ?_ ?_)
          · exact (lintegral_iUnion_le _ _).trans (by rw [tsum_fintype])
          · exact le_of_eq (setLIntegral_measure_zero _ _ (measure_iUnion_null hS_e_zero))
          · exact le_of_eq (setLIntegral_measure_zero _ _ hV_pts_zero)
      _ ≤ ∑ _ : D.G.Face, ENNReal.ofReal (Real.log 2 / (2 * Real.pi)) := by
          rw [add_zero, add_zero]
          exact Finset.sum_le_sum fun f _ ↦ hface_area f
      _ = ENNReal.ofReal ((D.G.faceCount : ℝ) * Real.log 2 / (2 * Real.pi)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ← PaperLib.RibbonGraph.faceCount_def]
          congr 1; ring
  -- Helper: edge and vertex charts never contain any pole of `GluedSurface D`.
  have hedge_no_pole : ∀ (ed : D.G.Edge) (ζ : ℂ), ζ ∈ chartDom D (.edge ed) →
      (gluedChart D (.edge ed)).symm ζ ∉ GluedSurface.polesFinset D := by
    intro ed ζ hζ hp
    rw [GluedSurface.gluedChart_symm_apply D (.edge ed) hζ, GluedSurface.gluedEmbed_edge,
      GluedSurface.mem_polesFinset_iff] at hp
    obtain ⟨f, hf⟩ := hp
    rcases lt_trichotomy ζ.im 0 with hneg | hzero | hpos
    · rw [GluedSurface.edgeEmbed_of_im_neg D ed ⟨ζ, hζ⟩ hneg] at hf
      have h0 : D.faceCoord (D.G.edgeRev (D.edgeCanonDart ed)) ((D.w ed : ℂ) - ζ) = 0 :=
        (GluedSurface.face.inj hf).2
      rw [GluedSurface.faceCoord_eq, GluedSurface.dartPhase_eq] at h0
      exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) h0
    · rw [GluedSurface.edgeEmbed_of_im_zero D ed ⟨ζ, hζ⟩ hzero] at hf; cases hf
    · rw [GluedSurface.edgeEmbed_of_im_pos D ed ⟨ζ, hζ⟩ hpos] at hf
      have h0 : D.faceCoord (D.edgeCanonDart ed) ζ = 0 := (GluedSurface.face.inj hf).2
      rw [GluedSurface.faceCoord_eq, GluedSurface.dartPhase_eq] at h0
      exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) h0
  have hvert_no_pole : ∀ (v : D.G.Vertex) (z : ℂ), z ∈ chartDom D (.vert v) →
      (gluedChart D (.vert v)).symm z ∉ GluedSurface.polesFinset D := by
    intro v z hz hp
    rw [GluedSurface.gluedChart_symm_apply D (.vert v) hz, GluedSurface.gluedEmbed_vert,
      GluedSurface.mem_polesFinset_iff] at hp
    obtain ⟨f, hf⟩ := hp
    rcases GluedSurface.exists_vert_decomp D v ⟨z, hz⟩ with hz0 | ⟨j, t, ht, hzt⟩ | ⟨j, ζ, hζ, hzζ⟩
    · rw [GluedSurface.vertEmbed_eq_vertex_of_val_zero D hz0] at hf; cases hf
    · rw [GluedSurface.vertEmbed_eq_ray_of_val D j ht hzt] at hf
      exact GluedSurface.dartEdgePoint_ne_face D _ _ _ _ _ hf
    · rw [GluedSurface.vertEmbed_eq_sector_of_val D j hζ hzζ] at hf
      have h0 : D.faceCoord (D.vertDart v j) ζ = 0 := (GluedSurface.face.inj hf).2
      rw [GluedSurface.faceCoord_eq, GluedSurface.dartPhase_eq] at h0
      exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) h0
  -- Step 2: Uniform circle-length lower bound for every `r ∈ Ioo (2 * ‖w‖) (1 / 2)`.
  have hcircle_ge : ∀ r ∈ Set.Ioo (2 * ‖w‖) (1 / 2 : ℝ),
      ENNReal.ofReal c₁ ≤ ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (ρ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * r) := by
    intro r ⟨hr_lo, hr_hi⟩
    have hr0 : 0 < r := by linarith
    let γ : ℝ → ℂ := fun θ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let Γ : ℝ → GluedSurface D := fun θ ↦ e.symm (γ θ : OnePoint ℂ)
    have hγ_per : ∀ θ : ℝ, γ (θ + 2 * Real.pi) = γ θ := fun θ ↦ by
      dsimp only [γ]
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
        show (2 : ℂ) * (Real.pi : ℂ) * Complex.I = 2 * Real.pi * Complex.I by ring,
        Complex.exp_two_pi_mul_I, mul_one]
    have hΓ_per : ∀ θ : ℝ, Γ (θ + 2 * Real.pi) = Γ θ := fun θ ↦ by
      dsimp only [Γ]; rw [hγ_per]
    have hγ_cont : Continuous γ :=
      continuous_const.mul (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const))
    have hΓ_cont : Continuous Γ := e.symm.continuous.comp (OnePoint.continuous_coe.comp hγ_cont)
    have hg_per : ∀ θ : ℝ, ρ (γ (θ + 2 * Real.pi)) * r = ρ (γ θ) * r := fun θ ↦ by
      rw [hγ_per]
    by_cases hhit : ∃ (θ₀ : ℝ) (f : D.G.Face),
        Γ θ₀ ∈ (gluedChart D (.face f)).symm '' Metric.closedBall (0 : ℂ) (1 / 2)
    · -- Case 1: `Γ` hits the inner half-disk of some face `f` and crosses `[1 / 2, 3 / 4]`.
      obtain ⟨θ₀, f, hθ₀⟩ := hhit
      have hnot_all_1 : ¬ ∀ θ : ℝ, Γ θ ∈ (gluedChart D (.face f)).symm '' Metric.ball (0 : ℂ) 1 :=
        not_all_mem_face_disk D hw0 hw1 e he_pb f hr0 hr_lo hr_hi
      push Not at hnot_all_1
      obtain ⟨θ_out, hθ_out⟩ := hnot_all_1
      have hnot_all : ∃ θ_out : ℝ,
          Γ θ_out ∉ (gluedChart D (.face f)).symm '' Metric.ball (0 : ℂ) (3 / 4) :=
        ⟨θ_out, fun h ↦ hθ_out (Set.image_mono (Metric.ball_subset_ball (by norm_num)) h)⟩
      have hR_sub : Metric.closedBall (0 : ℂ) (7 / 8) ⊆ (chartDom D (.face f) : Set ℂ) := by
        intro z hz; change z ∈ chartDom D (.face f); rw [GluedSurface.mem_chartDom_face]
        exact Metric.closedBall_subset_ball (by norm_num) hz
      obtain ⟨s₁, s₂, hθ₀_s₁, hs₁₂, hs₂_le, hsrc, hIoo, hs₁_eq, hs₂_eq⟩ :=
        exists_crossing_interval hΓ_cont hΓ_per (.face f) (by norm_num) (by norm_num)
          hR_sub hθ₀ hnot_all
      simp only [sub_zero] at hIoo hs₁_eq hs₂_eq
      obtain ⟨hz_hd, hz'_cont, hspeed⟩ := chart_curve_deriv_and_speed D e he_pb (.face f) hr0 hsrc
      let z : ℝ → ℂ := fun θ ↦ gluedChart D (.face f) (Γ θ)
      let H : ℝ → ℝ := fun θ ↦ Real.log ‖z θ‖ / (2 * Real.pi)
      have hz_ne : ∀ θ ∈ Set.Icc s₁ s₂, z θ ≠ 0 := fun θ hθ ↦ by
        rcases eq_or_lt_of_le hθ.1 with h1 | h1
        · intro h0; have : ‖z s₁‖ = 0 := by rw [h1, h0, norm_zero]
          dsimp only [z] at this; linarith
        · rcases eq_or_lt_of_le hθ.2 with h2 | h2
          · intro h0; have : ‖z s₂‖ = 0 := by rw [← h2, h0, norm_zero]
            dsimp only [z] at this; linarith
          · exact norm_pos_iff.mp (by linarith [(hIoo θ ⟨h1, h2⟩).1])
      have hH_hd : ∀ θ ∈ Set.Icc s₁ s₂,
          HasDerivAt H ((((z θ).re * (deriv z θ).re + (z θ).im * (deriv z θ).im) / ‖z θ‖ ^ 2) /
            (2 * Real.pi)) θ := fun θ hθ ↦
        (hasDerivAt_log_norm_comp (hz_hd θ hθ) (hz_ne θ hθ)).div_const (2 * Real.pi)
      have hz_cont : ContinuousOn z (Set.Icc s₁ s₂) :=
        fun θ hθ ↦ (hz_hd θ hθ).continuousAt.continuousWithinAt
      have hH'_cont : ContinuousOn (deriv H) (Set.Icc s₁ s₂) := by
        refine ContinuousOn.congr ?_ (fun θ hθ ↦ (hH_hd θ hθ).deriv)
        have hnum : ContinuousOn (fun θ ↦ (z θ).re * (deriv z θ).re +
            (z θ).im * (deriv z θ).im) (Set.Icc s₁ s₂) :=
          ((Complex.continuous_re.comp_continuousOn hz_cont).mul
            (Complex.continuous_re.comp_continuousOn hz'_cont)).add
            ((Complex.continuous_im.comp_continuousOn hz_cont).mul
              (Complex.continuous_im.comp_continuousOn hz'_cont))
        exact (hnum.div (hz_cont.norm.pow 2) fun θ hθ ↦
          pow_ne_zero 2 (norm_ne_zero_iff.mpr (hz_ne θ hθ))).div_const (2 * Real.pi)
      have hH_bd : ∀ θ ∈ Set.Ioo s₁ s₂, |deriv H θ| ≤ ρ (γ θ) * r := by
        intro θ hθ
        have hθc : θ ∈ Set.Icc s₁ s₂ := Set.Ioo_subset_Icc_self hθ
        have hzn_pos : 0 < ‖z θ‖ := by linarith [(hIoo θ hθ).1]
        have hV : Γ θ ∈ V_trunc := by
          intro hmem
          obtain ⟨f', u, hu_cb, hux⟩ := Set.mem_iUnion.mp hmem
          have hz_dom : z θ ∈ chartDom D (.face f) := by
            rw [GluedSurface.mem_chartDom_face, mem_ball_zero_iff]; linarith [(hIoo θ hθ).2]
          have hu_dom : u ∈ chartDom D (.face f') := by
            rw [GluedSurface.mem_chartDom_face]
            exact Metric.closedBall_subset_ball (by norm_num) hu_cb
          have hΓf : Γ θ = GluedSurface.face f (z θ) (by linarith [(hIoo θ hθ).2]) := by
            calc Γ θ = (gluedChart D (.face f)).symm (z θ) :=
                  ((gluedChart D (.face f)).left_inv (hsrc θ hθc)).symm
              _ = GluedSurface.face f (z θ) (by linarith [(hIoo θ hθ).2]) := by
                  rw [GluedSurface.gluedChart_symm_apply D (.face f) hz_dom]; rfl
          rw [GluedSurface.gluedChart_symm_apply D (.face f') hu_dom,
            GluedSurface.gluedEmbed_face, GluedSurface.faceEmbed_apply, hΓf] at hux
          have hu_eq : u = z θ := by cases hux; rfl
          have hle : ‖z θ‖ ≤ 1 / 2 := hu_eq ▸ mem_closedBall_zero_iff.mp hu_cb
          linarith [(hIoo θ hθ).1]
        have hU : γ θ ∈ U_trunc := ⟨Γ θ, hV, e.apply_symm_apply _⟩
        have hρ_eq : ρ (γ θ) = Real.sqrt ‖(fourPoleQuadDiff w μ).coeff affineChart (γ θ)‖ := by
          simp [ρ, hU]
        have hcoeff_f : Real.sqrt ‖(gluedStrebelDiff D).coeff (gluedChart D (.face f)) (z θ)‖ =
            1 / (2 * Real.pi * ‖z θ‖) := by
          rw [GluedSurface.coeff_gluedStrebelDiff_face D f
              (mem_ball_zero_iff.mpr (by linarith [(hIoo θ hθ).2])),
            hperim f]
          simp only [hz_ne θ hθc, ↓reduceIte, Complex.ofReal_one, norm_div, norm_neg, norm_pow,
            norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le]
          rw [show (1 / (2 * Real.pi)) ^ 2 / ‖z θ‖ ^ 2 = (1 / (2 * Real.pi * ‖z θ‖)) ^ 2 by ring,
            Real.sqrt_sq (by positivity)]
        rw [(hH_hd θ hθc).deriv, abs_div, abs_div, abs_of_pos (sq_pos_of_pos hzn_pos),
          abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), hρ_eq, ← hspeed θ hθc, hcoeff_f]
        calc |(z θ).re * (deriv z θ).re + (z θ).im * (deriv z θ).im| / ‖z θ‖ ^ 2 / (2 * Real.pi)
            ≤ (‖z θ‖ * ‖deriv z θ‖) / ‖z θ‖ ^ 2 / (2 * Real.pi) :=
              div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
                (abs_re_mul_add_im_mul_le _ _) (sq_nonneg _)) (by positivity)
          _ = 1 / (2 * Real.pi * ‖z θ‖) * ‖deriv z θ‖ := by
              field_simp [hzn_pos.ne', Real.pi_ne_zero]
      have hH_diff : c₁ ≤ H s₂ - H s₁ := by
        have hsub : H s₂ - H s₁ = Real.log (3 / 2) / (2 * Real.pi) := by
          dsimp only [H]
          rw [hs₂_eq, hs₁_eq, ← sub_div, ← Real.log_div (by norm_num) (by norm_num)]
          norm_num
        rw [hsub]; exact min_le_right _ _
      exact (ENNReal.ofReal_le_ofReal hH_diff).trans
        (crossing_lintegral_ge hg_per hs₁₂ (by linarith)
          (fun θ hθ ↦ (hH_hd θ hθ).deriv ▸ hH_hd θ hθ) hH'_cont hH_bd)
    · -- Case 2: `Γ` stays entirely inside `V_trunc`, so it must hit the critical graph.
      have hV_all : ∀ θ : ℝ, Γ θ ∈ V_trunc := fun θ hmem ↦ by
        obtain ⟨f, hmf⟩ := Set.mem_iUnion.mp hmem
        exact hhit ⟨θ, f, hmf⟩
      have hhit_crit : ∃ θ₀ : ℝ, (∃ v : D.G.Vertex, Γ θ₀ = GluedSurface.vertex v) ∨
          (∃ (ed : D.G.Edge) (t₀ : ℝ) (ht₀ : 0 < t₀ ∧ t₀ < D.w ed),
            Γ θ₀ = GluedSurface.edge ed t₀ ht₀) := by
        by_contra hno
        push Not at hno
        have hall_face : ∀ θ : ℝ, ∃ f : D.G.Face, Γ θ ∈ (gluedChart D (.face f)).source := by
          intro θ
          cases hx : Γ θ with
          | face f z hz =>
              refine ⟨f, ?_⟩
              rw [GluedSurface.gluedChart_source]
              exact ⟨⟨z, mem_ball_zero_iff.mpr hz⟩, rfl⟩
          | edge ed t ht => exact False.elim ((hno θ).2 ed t ht hx)
          | vertex v => exact False.elim ((hno θ).1 v hx)
        obtain ⟨f₀, hf₀⟩ := hall_face 0
        have hU₁_open : IsOpen (Γ ⁻¹' (gluedChart D (.face f₀)).source) :=
          (gluedChart D (.face f₀)).open_source.preimage hΓ_cont
        have hU₂_open : IsOpen (⋃ f : {f : D.G.Face // f ≠ f₀},
            Γ ⁻¹' (gluedChart D (.face f.1)).source) :=
          isOpen_iUnion fun f ↦ (gluedChart D (.face f.1)).open_source.preimage hΓ_cont
        have hcov : (Set.univ : Set ℝ) ⊆ (Γ ⁻¹' (gluedChart D (.face f₀)).source) ∪
            (⋃ f : {f : D.G.Face // f ≠ f₀}, Γ ⁻¹' (gluedChart D (.face f.1)).source) := by
          intro θ _
          obtain ⟨f, hf⟩ := hall_face θ
          by_cases hff : f = f₀
          · left; exact hff ▸ hf
          · right; exact Set.mem_iUnion.mpr ⟨⟨f, hff⟩, hf⟩
        have hdisj : Disjoint (Γ ⁻¹' (gluedChart D (.face f₀)).source)
            (⋃ f : {f : D.G.Face // f ≠ f₀}, Γ ⁻¹' (gluedChart D (.face f.1)).source) := by
          rw [Set.disjoint_left]
          intro θ h1 h2
          obtain ⟨⟨f, hne⟩, hf⟩ := Set.mem_iUnion.mp h2
          rw [Set.mem_preimage, GluedSurface.gluedChart_source] at h1 hf
          obtain ⟨z₀, hz₀⟩ := h1; obtain ⟨z₁, hz₁⟩ := hf
          have heq : GluedSurface.face f₀ z₀.1 (mem_ball_zero_iff.mp z₀.2) =
              GluedSurface.face f z₁.1 (mem_ball_zero_iff.mp z₁.2) := hz₀.trans hz₁.symm
          injection heq with hf_eq
          exact hne hf_eq.symm
        have hU₂_empty : (⋃ f : {f : D.G.Face // f ≠ f₀},
            Γ ⁻¹' (gluedChart D (.face f.1)).source) = ∅ := by
          by_contra hne_e
          obtain ⟨θ₁, hθ₁⟩ := Set.nonempty_iff_ne_empty.mpr hne_e
          obtain ⟨θ, _, h1, h2⟩ := isPreconnected_univ _ _ hU₁_open hU₂_open hcov
            ⟨0, Set.mem_univ _, hf₀⟩ ⟨θ₁, Set.mem_univ _, hθ₁⟩
          exact Set.disjoint_left.mp hdisj h1 h2
        have hall_f₀ : ∀ θ : ℝ, Γ θ ∈ (gluedChart D (.face f₀)).symm '' Metric.ball (0 : ℂ) 1 := by
          intro θ
          have hmem : θ ∈ Γ ⁻¹' (gluedChart D (.face f₀)).source := by
            rcases hcov (Set.mem_univ θ) with h | h
            · exact h
            · rw [hU₂_empty] at h; exact False.elim h
          refine ⟨gluedChart D (.face f₀) (Γ θ), ?_, (gluedChart D (.face f₀)).left_inv hmem⟩
          rw [← GluedSurface.gluedChart_face_target D f₀]
          exact (gluedChart D (.face f₀)).map_source hmem
        exact not_all_mem_face_disk D hw0 hw1 e he_pb f₀ hr0 hr_lo hr_hi hall_f₀
      -- Split into vertex-neighborhood subcase (2a) vs interior-edge subcase (2b).
      have hedge_eq : ∀ {e₁ e₂ : D.G.Edge} {t₁ t₂ : ℝ} {h₁ : 0 < t₁ ∧ t₁ < D.w e₁}
          {h₂ : 0 < t₂ ∧ t₂ < D.w e₂},
          e₁ = e₂ → t₁ = t₂ → GluedSurface.edge e₁ t₁ h₁ = GluedSurface.edge e₂ t₂ h₂ := by
        rintro e₁ _ t₁ _ _ _ rfl rfl; rfl
      have hsub_vert_or_edge :
          (∃ (θ₀ : ℝ) (v : D.G.Vertex),
            Γ θ₀ ∈ (gluedChart D (.vert v)).symm ''
              Metric.closedBall (0 : ℂ) ((D.flatRad / 2) ^ ((2 : ℝ) / (D.G.vertexDegree v : ℝ)))) ∨
          (∃ (θ₀ : ℝ) (ed : D.G.Edge) (t₀ : ℝ) (ht₀ : 0 < t₀ ∧ t₀ < D.w ed),
            D.flatRad / 2 ≤ t₀ ∧ t₀ ≤ D.w ed - D.flatRad / 2 ∧
            Γ θ₀ = GluedSurface.edge ed t₀ ht₀) := by
        obtain ⟨θ₀, ⟨v, hv⟩ | ⟨ed, t₀, ht₀, hed⟩⟩ := hhit_crit
        · left
          refine ⟨θ₀, v, 0,
            Metric.mem_closedBall_self (Real.rpow_nonneg (by linarith [D.flatRad_pos]) _), ?_⟩
          have h0_dom : (0 : ℂ) ∈ chartDom D (.vert v) := by
            rw [GluedSurface.mem_chartDom_vert]; exact Metric.mem_ball_self (D.vertRad_pos v)
          rw [GluedSurface.gluedChart_symm_apply D (.vert v) h0_dom, GluedSurface.gluedEmbed_vert,
            GluedSurface.vertEmbed_eq_vertex_of_val_zero D rfl, hv]
        · by_cases hlo : t₀ < D.flatRad / 2
          · left
            let d := D.edgeCanonDart ed
            let v := D.G.vertexOf d
            obtain ⟨j, hj, _⟩ := D.existsUnique_vertDart d
            have htd : t₀ < D.flatRad := by linarith [D.flatRad_pos]
            have htslit : (t₀ : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using ht₀.1)
            have htnorm : ‖(t₀ : ℂ)‖ < D.flatRad := by
              rw [Complex.norm_real, Real.norm_of_nonneg ht₀.1.le]; exact htd
            let z₀ : ℂ := sectorCoord (D.G.vertexDegree v) j (t₀ : ℂ)
            have hz₀_dom : z₀ ∈ chartDom D (.vert v) :=
              GluedSurface.sectorCoord_mem_vertDom D j htslit htnorm
            have hkpos : (0 : ℝ) < (D.G.vertexDegree v : ℝ) :=
              by exact_mod_cast D.G.vertexDegree_pos v
            refine ⟨θ₀, v, z₀, ?_, ?_⟩
            · rw [mem_closedBall_zero_iff, GluedSurface.norm_sectorCoord_of_slitPlane j htslit,
                Complex.norm_real, Real.norm_of_nonneg ht₀.1.le]
              exact Real.rpow_le_rpow ht₀.1.le hlo.le (by positivity)
            · rw [GluedSurface.gluedChart_symm_apply D (.vert v) hz₀_dom,
                GluedSurface.gluedEmbed_vert, GluedSurface.vertEmbed_eq_ray_of_val D j
                  ⟨ht₀.1, htd⟩ rfl]
              have hde : D.G.edgeOf (D.vertDart v j) = ed := by
                rw [hj]; exact D.edgeOf_edgeCanonDart ed
              have hcanon : D.vertDart v j = D.edgeCanonDart (D.G.edgeOf (D.vertDart v j)) := by
                rw [hde, hj]
              rw [GluedSurface.dartEdgePoint_of_eq D hcanon, hed]
              exact hedge_eq hde rfl
          · by_cases hhi : D.w ed - D.flatRad / 2 < t₀
            · left
              let d := D.G.edgeRev (D.edgeCanonDart ed)
              let v := D.G.vertexOf d
              obtain ⟨j, hj, _⟩ := D.existsUnique_vertDart d
              let s₀ : ℝ := D.w ed - t₀
              have hs₀_pos : 0 < s₀ := by linarith [ht₀.2]
              have hs₀_lt : s₀ < D.flatRad / 2 := by linarith
              have hs₀_f : s₀ < D.flatRad := by linarith [D.flatRad_pos]
              have hslit : (s₀ : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hs₀_pos)
              have hsnorm : ‖(s₀ : ℂ)‖ < D.flatRad := by
                rw [Complex.norm_real, Real.norm_of_nonneg hs₀_pos.le]; exact hs₀_f
              let z₀ : ℂ := sectorCoord (D.G.vertexDegree v) j (s₀ : ℂ)
              have hz₀_dom : z₀ ∈ chartDom D (.vert v) :=
                GluedSurface.sectorCoord_mem_vertDom D j hslit hsnorm
              have hkpos : (0 : ℝ) < (D.G.vertexDegree v : ℝ) :=
                by exact_mod_cast D.G.vertexDegree_pos v
              refine ⟨θ₀, v, z₀, ?_, ?_⟩
              · rw [mem_closedBall_zero_iff, GluedSurface.norm_sectorCoord_of_slitPlane j hslit,
                  Complex.norm_real, Real.norm_of_nonneg hs₀_pos.le]
                exact Real.rpow_le_rpow hs₀_pos.le hs₀_lt.le (by positivity)
              · rw [GluedSurface.gluedChart_symm_apply D (.vert v) hz₀_dom,
                  GluedSurface.gluedEmbed_vert, GluedSurface.vertEmbed_eq_ray_of_val D j
                    ⟨hs₀_pos, hs₀_f⟩ rfl]
                have hde : D.G.edgeOf (D.vertDart v j) = ed := by
                  rw [hj, D.G.edgeOf_edgeRev]; exact D.edgeOf_edgeCanonDart ed
                have hne_c : D.vertDart v j ≠ D.edgeCanonDart (D.G.edgeOf (D.vertDart v j)) := by
                  rw [hde, hj]; exact D.G.edgeRev_ne _
                rw [GluedSurface.dartEdgePoint_of_ne D hne_c, hed]
                have hst : D.w (D.G.edgeOf (D.vertDart v j)) - s₀ = t₀ := by
                  rw [hde]; dsimp only [s₀]; ring
                exact hedge_eq hde hst
            · right
              push Not at hlo hhi
              exact ⟨θ₀, ed, t₀, ht₀, hlo, hhi, hed⟩
      rcases hsub_vert_or_edge with ⟨θ₀, v, hθ₀⟩ | ⟨θ₀, ed, t₀, ht₀, ht₀_lo, ht₀_hi, hθ₀_eq⟩
      · -- Subcase 2a: `Γ θ₀` is in the vertex chart `v` within `r₁ = (flatRad / 2)^(2 / k)`.
        let k : ℕ := D.G.vertexDegree v
        have hk2 : 2 ≤ k := D.hdeg v
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        let r₁ : ℝ := (D.flatRad / 2) ^ ((2 : ℝ) / (k : ℝ))
        let r₂ : ℝ := (3 * D.flatRad / 4) ^ ((2 : ℝ) / (k : ℝ))
        let R : ℝ := (7 * D.flatRad / 8) ^ ((2 : ℝ) / (k : ℝ))
        have hr₁_pos : 0 < r₁ := Real.rpow_pos_of_pos (by linarith [D.flatRad_pos]) _
        have hr₁₂ : r₁ < r₂ :=
          Real.rpow_lt_rpow (by linarith [D.flatRad_pos])
            (by linarith [D.flatRad_pos]) (by positivity)
        have hr₂R : r₂ < R :=
          Real.rpow_lt_rpow (by linarith [D.flatRad_pos])
            (by linarith [D.flatRad_pos]) (by positivity)
        have hR_lt : R < D.vertRad v := by
          rw [GluedSurface.vertRad_eq]
          exact Real.rpow_lt_rpow (by linarith [D.flatRad_pos]) (by linarith [D.flatRad_pos])
            (by positivity)
        have hR_sub : Metric.closedBall (0 : ℂ) R ⊆ (chartDom D (.vert v) : Set ℂ) := fun z hz ↦ by
          change z ∈ chartDom D (.vert v)
          rw [GluedSurface.mem_chartDom_vert]
          exact Metric.closedBall_subset_ball hR_lt hz
        have hnot_all_vert : ¬ ∀ θ : ℝ,
            Γ θ ∈ (gluedChart D (.vert v)).symm '' Metric.ball (0 : ℂ) r₂ := by
          refine not_all_mem_convex_chart D e (.vert v) Metric.isOpen_ball (convex_ball 0 r₂)
            (fun z hz ↦ hR_sub (Metric.ball_subset_closedBall
              (Metric.ball_subset_ball hr₂R.le hz))) hr0 ?_ (a := 0) ?_
            (by simpa only [sub_zero] using circle_integral_deriv_div_self hr0)
          · intro z hz hinf
            have hz_dom : z ∈ chartDom D (.vert v) :=
              hR_sub (Metric.ball_subset_closedBall (Metric.ball_subset_ball hr₂R.le hz))
            exact hvert_no_pole v z hz_dom ((poles_iff_of_pullback_fourPole D hw0 hw1 e he_pb _).mp
              (by rw [hinf, mem_fourPoleSet]; right; right; right; rfl))
          · intro z hz h0
            have hz_dom : z ∈ chartDom D (.vert v) :=
              hR_sub (Metric.ball_subset_closedBall (Metric.ball_subset_ball hr₂R.le hz))
            exact hvert_no_pole v z hz_dom ((poles_iff_of_pullback_fourPole D hw0 hw1 e he_pb _).mp
              (by rw [h0, mem_fourPoleSet]; left; rfl))
        push Not at hnot_all_vert
        obtain ⟨s₁, s₂, hθ₀_s₁, hs₁₂, hs₂_le, hsrc, hIoo, hs₁_eq, hs₂_eq⟩ :=
          exists_crossing_interval hΓ_cont hΓ_per (.vert v) hr₁₂ hr₂R hR_sub hθ₀
            hnot_all_vert
        simp only [sub_zero] at hIoo hs₁_eq hs₂_eq
        obtain ⟨hz_hd, hz'_cont, hspeed⟩ := chart_curve_deriv_and_speed D e he_pb (.vert v) hr0 hsrc
        let z : ℝ → ℂ := fun θ ↦ gluedChart D (.vert v) (Γ θ)
        let H : ℝ → ℝ := fun θ ↦ ‖z θ‖ ^ ((k : ℝ) / 2)
        have hz_ne : ∀ θ ∈ Set.Icc s₁ s₂, z θ ≠ 0 := fun θ hθ ↦ by
          rcases eq_or_lt_of_le hθ.1 with h1 | h1
          · intro h0; have : ‖z s₁‖ = 0 := by rw [h1, h0, norm_zero]
            dsimp only [z] at this; linarith
          · rcases eq_or_lt_of_le hθ.2 with h2 | h2
            · intro h0; have : ‖z s₂‖ = 0 := by rw [← h2, h0, norm_zero]
              dsimp only [z] at this; linarith
            · exact norm_pos_iff.mp (by linarith [(hIoo θ ⟨h1, h2⟩).1])
        have hH_hd : ∀ θ ∈ Set.Icc s₁ s₂,
            HasDerivAt H (((k : ℝ) / 2) * ‖z θ‖ ^ ((k : ℝ) / 2 - 2) *
              ((z θ).re * (deriv z θ).re + (z θ).im * (deriv z θ).im)) θ := fun θ hθ ↦
          hasDerivAt_norm_rpow_comp (hz_hd θ hθ) (hz_ne θ hθ)
        have hz_cont : ContinuousOn z (Set.Icc s₁ s₂) :=
          fun θ hθ ↦ (hz_hd θ hθ).continuousAt.continuousWithinAt
        have hH'_cont : ContinuousOn (deriv H) (Set.Icc s₁ s₂) := by
          refine ContinuousOn.congr ?_ (fun θ hθ ↦ (hH_hd θ hθ).deriv)
          have hpow : ContinuousOn (fun θ ↦ ‖z θ‖ ^ ((k : ℝ) / 2 - 2)) (Set.Icc s₁ s₂) :=
            hz_cont.norm.rpow_const fun θ hθ ↦ Or.inl (norm_ne_zero_iff.mpr (hz_ne θ hθ))
          have hdot : ContinuousOn (fun θ ↦ (z θ).re * (deriv z θ).re +
              (z θ).im * (deriv z θ).im) (Set.Icc s₁ s₂) :=
            ((Complex.continuous_re.comp_continuousOn hz_cont).mul
              (Complex.continuous_re.comp_continuousOn hz'_cont)).add
              ((Complex.continuous_im.comp_continuousOn hz_cont).mul
                (Complex.continuous_im.comp_continuousOn hz'_cont))
          exact (continuousOn_const.mul hpow).mul hdot
        have hH_bd : ∀ θ ∈ Set.Ioo s₁ s₂, |deriv H θ| ≤ ρ (γ θ) * r := by
          intro θ hθ
          have hθc : θ ∈ Set.Icc s₁ s₂ := Set.Ioo_subset_Icc_self hθ
          have hzn_pos : 0 < ‖z θ‖ := by linarith [(hIoo θ hθ).1]
          have hU : γ θ ∈ U_trunc := ⟨Γ θ, hV_all θ, e.apply_symm_apply _⟩
          have hρ_eq : ρ (γ θ) = Real.sqrt ‖(fourPoleQuadDiff w μ).coeff affineChart (γ θ)‖ := by
            simp [ρ, hU]
          have hz_ball : z θ ∈ Metric.ball (0 : ℂ) (D.vertRad v) := by
            rw [mem_ball_zero_iff]; linarith [(hIoo θ hθ).2]
          have hcoeff_v : Real.sqrt ‖(gluedStrebelDiff D).coeff (gluedChart D (.vert v)) (z θ)‖ =
              ((k : ℝ) / 2) * ‖z θ‖ ^ ((k : ℝ) / 2 - 1) := by
            rw [GluedSurface.coeff_gluedStrebelDiff_vert D v hz_ball]
            simp only [norm_mul, norm_pow, norm_div, Complex.norm_natCast, Complex.norm_ofNat]
            have hexp : ‖z θ‖ ^ (k - 2) = (‖z θ‖ ^ ((k : ℝ) / 2 - 1)) ^ 2 := by
              rw [← Real.rpow_natCast ‖z θ‖ (k - 2), ← Real.rpow_natCast _ 2,
                ← Real.rpow_mul hzn_pos.le]
              congr 1; rw [Nat.cast_sub hk2]; push_cast; ring
            rw [hexp, ← mul_pow, Real.sqrt_sq (by positivity)]
          rw [(hH_hd θ hθc).deriv, abs_mul, abs_mul,
            abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) / 2),
            abs_of_pos (Real.rpow_pos_of_pos hzn_pos _), hρ_eq, ← hspeed θ hθc, hcoeff_v]
          have hrp : ‖z θ‖ ^ ((k : ℝ) / 2 - 2) * ‖z θ‖ = ‖z θ‖ ^ ((k : ℝ) / 2 - 1) := by
            conv_lhs => arg 2; rw [← Real.rpow_one ‖z θ‖]
            rw [← Real.rpow_add hzn_pos]; congr 1; ring
          calc ((k : ℝ) / 2) * ‖z θ‖ ^ ((k : ℝ) / 2 - 2) *
                  |(z θ).re * (deriv z θ).re + (z θ).im * (deriv z θ).im|
              ≤ ((k : ℝ) / 2) * ‖z θ‖ ^ ((k : ℝ) / 2 - 2) * (‖z θ‖ * ‖deriv z θ‖) :=
                mul_le_mul_of_nonneg_left (abs_re_mul_add_im_mul_le _ _) (by positivity)
            _ = ((k : ℝ) / 2) * ‖z θ‖ ^ ((k : ℝ) / 2 - 1) * ‖deriv z θ‖ := by
                rw [← hrp]; ring
        have hH_diff : c₁ ≤ H s₂ - H s₁ := by
          have hs1 : H s₁ = D.flatRad / 2 := by
            dsimp only [H]; rw [hs₁_eq]; dsimp only [r₁]
            rw [← Real.rpow_mul (by linarith [D.flatRad_pos]),
              show (2 : ℝ) / (k : ℝ) * ((k : ℝ) / 2) = 1 by field_simp [hk_pos.ne'], Real.rpow_one]
          have hs2 : H s₂ = 3 * D.flatRad / 4 := by
            dsimp only [H]; rw [hs₂_eq]; dsimp only [r₂]
            rw [← Real.rpow_mul (by linarith [D.flatRad_pos]),
              show (2 : ℝ) / (k : ℝ) * ((k : ℝ) / 2) = 1 by field_simp [hk_pos.ne'], Real.rpow_one]
          rw [hs2, hs1, show 3 * D.flatRad / 4 - D.flatRad / 2 = D.flatRad / 4 by ring]
          exact min_le_left _ _
        exact (ENNReal.ofReal_le_ofReal hH_diff).trans
          (crossing_lintegral_ge hg_per hs₁₂ (by linarith)
            (fun θ hθ ↦ (hH_hd θ hθ).deriv ▸ hH_hd θ hθ) hH'_cont hH_bd)
      · -- Subcase 2b: `Γ θ₀ = edge ed t₀` with `flatRad / 2 ≤ t₀ ≤ w ed - flatRad / 2`.
        let r₁ : ℝ := D.flatRad / 8
        let r₂ : ℝ := 3 * D.flatRad / 8
        let R : ℝ := 7 * D.flatRad / 16
        have hr₁_pos : 0 < r₁ := by dsimp only [r₁]; linarith [D.flatRad_pos]
        have hr₁₂ : r₁ < r₂ := by dsimp only [r₁, r₂]; linarith [D.flatRad_pos]
        have hr₂R : r₂ < R := by dsimp only [r₂, R]; linarith [D.flatRad_pos]
        have hR_sub : Metric.closedBall (t₀ : ℂ) R ⊆ (chartDom D (.edge ed) : Set ℂ) := by
          intro ζ hζ
          have hdist : ‖ζ - (t₀ : ℂ)‖ ≤ R := dist_eq_norm ζ (t₀ : ℂ) ▸ Metric.mem_closedBall.mp hζ
          have hre : |ζ.re - t₀| ≤ R := by
            have h1 : (ζ - (t₀ : ℂ)).re = ζ.re - t₀ := by simp
            rw [← h1]; exact (Complex.abs_re_le_norm _).trans hdist
          rw [abs_le] at hre
          change ζ ∈ chartDom D (.edge ed)
          rw [GluedSurface.mem_chartDom_edge]
          dsimp only [R] at hre
          exact ⟨by linarith [D.flatRad_pos], by linarith [D.flatRad_pos]⟩
        have hθ₀_mem : Γ θ₀ ∈ (gluedChart D (.edge ed)).symm '' Metric.closedBall (t₀ : ℂ) r₁ := by
          refine ⟨(t₀ : ℂ), Metric.mem_closedBall_self hr₁_pos.le, ?_⟩
          have ht₀_dom : (t₀ : ℂ) ∈ chartDom D (.edge ed) :=
            hR_sub (Metric.mem_closedBall_self (by linarith))
          rw [GluedSurface.gluedChart_symm_apply D (.edge ed) ht₀_dom,
            GluedSurface.gluedEmbed_edge, GluedSurface.edgeEmbed_of_im_zero D ed ⟨(t₀ : ℂ), ht₀_dom⟩
              (by simp), hθ₀_eq]
          rfl
        have hnot_all_edge : ¬ ∀ θ : ℝ,
            Γ θ ∈ (gluedChart D (.edge ed)).symm '' Metric.ball (t₀ : ℂ) r₂ := by
          refine not_all_mem_convex_chart D e (.edge ed) Metric.isOpen_ball
            (convex_ball (t₀ : ℂ) r₂)
            (fun ζ hζ ↦ hR_sub (Metric.ball_subset_closedBall
              (Metric.ball_subset_ball hr₂R.le hζ))) hr0 ?_ (a := 0) ?_
            (by simpa only [sub_zero] using circle_integral_deriv_div_self hr0)
          · intro ζ hζ hinf
            have hζ_dom : ζ ∈ chartDom D (.edge ed) :=
              hR_sub (Metric.ball_subset_closedBall (Metric.ball_subset_ball hr₂R.le hζ))
            exact hedge_no_pole ed ζ hζ_dom ((poles_iff_of_pullback_fourPole D hw0 hw1 e he_pb _).mp
              (by rw [hinf, mem_fourPoleSet]; right; right; right; rfl))
          · intro ζ hζ h0
            have hζ_dom : ζ ∈ chartDom D (.edge ed) :=
              hR_sub (Metric.ball_subset_closedBall (Metric.ball_subset_ball hr₂R.le hζ))
            exact hedge_no_pole ed ζ hζ_dom ((poles_iff_of_pullback_fourPole D hw0 hw1 e he_pb _).mp
              (by rw [h0, mem_fourPoleSet]; left; rfl))
        push Not at hnot_all_edge
        obtain ⟨s₁, s₂, hθ₀_s₁, hs₁₂, hs₂_le, hsrc, hIoo, hs₁_eq, hs₂_eq⟩ :=
          exists_crossing_interval hΓ_cont hΓ_per (.edge ed) hr₁₂ hr₂R hR_sub hθ₀_mem
            hnot_all_edge
        obtain ⟨hz_hd, hz'_cont, hspeed⟩ :=
          chart_curve_deriv_and_speed D e he_pb (.edge ed) hr0 hsrc
        let z : ℝ → ℂ := fun θ ↦ gluedChart D (.edge ed) (Γ θ)
        let u : ℝ → ℂ := fun θ ↦ z θ - (t₀ : ℂ)
        let H : ℝ → ℝ := fun θ ↦ ‖u θ‖ ^ (1 : ℝ)
        have hu_hd : ∀ θ ∈ Set.Icc s₁ s₂, HasDerivAt u (deriv z θ) θ := fun θ hθ ↦
          (hz_hd θ hθ).sub_const (t₀ : ℂ)
        have hu_ne : ∀ θ ∈ Set.Icc s₁ s₂, u θ ≠ 0 := fun θ hθ ↦ by
          rcases eq_or_lt_of_le hθ.1 with h1 | h1
          · intro h0; have : ‖u s₁‖ = 0 := by rw [h1, h0, norm_zero]
            dsimp only [u, z] at this; linarith
          · rcases eq_or_lt_of_le hθ.2 with h2 | h2
            · intro h0; have : ‖u s₂‖ = 0 := by rw [← h2, h0, norm_zero]
              dsimp only [u, z] at this; linarith
            · exact norm_pos_iff.mp (by linarith [(hIoo θ ⟨h1, h2⟩).1])
        have hH_hd : ∀ θ ∈ Set.Icc s₁ s₂,
            HasDerivAt H (1 * ‖u θ‖ ^ ((1 : ℝ) - 2) *
              ((u θ).re * (deriv z θ).re + (u θ).im * (deriv z θ).im)) θ := fun θ hθ ↦
          hasDerivAt_norm_rpow_comp (hu_hd θ hθ) (hu_ne θ hθ)
        have hu_cont : ContinuousOn u (Set.Icc s₁ s₂) :=
          fun θ hθ ↦ (hu_hd θ hθ).continuousAt.continuousWithinAt
        have hH'_cont : ContinuousOn (deriv H) (Set.Icc s₁ s₂) := by
          refine ContinuousOn.congr ?_ (fun θ hθ ↦ (hH_hd θ hθ).deriv)
          have hpow : ContinuousOn (fun θ ↦ ‖u θ‖ ^ ((1 : ℝ) - 2)) (Set.Icc s₁ s₂) :=
            hu_cont.norm.rpow_const fun θ hθ ↦ Or.inl (norm_ne_zero_iff.mpr (hu_ne θ hθ))
          have hdot : ContinuousOn (fun θ ↦ (u θ).re * (deriv z θ).re +
              (u θ).im * (deriv z θ).im) (Set.Icc s₁ s₂) :=
            ((Complex.continuous_re.comp_continuousOn hu_cont).mul
              (Complex.continuous_re.comp_continuousOn hz'_cont)).add
              ((Complex.continuous_im.comp_continuousOn hu_cont).mul
                (Complex.continuous_im.comp_continuousOn hz'_cont))
          exact (continuousOn_const.mul hpow).mul hdot
        have hH_bd : ∀ θ ∈ Set.Ioo s₁ s₂, |deriv H θ| ≤ ρ (γ θ) * r := by
          intro θ hθ
          have hθc : θ ∈ Set.Icc s₁ s₂ := Set.Ioo_subset_Icc_self hθ
          have hun_pos : 0 < ‖u θ‖ := by linarith [(hIoo θ hθ).1]
          have hU : γ θ ∈ U_trunc := ⟨Γ θ, hV_all θ, e.apply_symm_apply _⟩
          have hρ_eq : ρ (γ θ) = Real.sqrt ‖(fourPoleQuadDiff w μ).coeff affineChart (γ θ)‖ := by
            simp [ρ, hU]
          have hz_dom : z θ ∈ chartDom D (.edge ed) := by
            change z θ ∈ (chartDom D (.edge ed) : Set ℂ)
            rw [← GluedSurface.gluedChart_target]
            exact (gluedChart D (.edge ed)).map_source (hsrc θ hθc)
          have hcoeff_e : Real.sqrt ‖(gluedStrebelDiff D).coeff (gluedChart D (.edge ed)) (z θ)‖ =
              1 := by
            rw [GluedSurface.coeff_gluedStrebelDiff_edge D ed hz_dom, norm_one, Real.sqrt_one]
          rw [(hH_hd θ hθc).deriv, one_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hun_pos _),
            hρ_eq, ← hspeed θ hθc, hcoeff_e, one_mul]
          have hrp : ‖u θ‖ ^ ((1 : ℝ) - 2) * ‖u θ‖ = 1 := by
            conv_lhs => arg 2; rw [← Real.rpow_one ‖u θ‖]
            rw [← Real.rpow_add hun_pos, show (1 : ℝ) - 2 + 1 = 0 by ring, Real.rpow_zero]
          calc ‖u θ‖ ^ ((1 : ℝ) - 2) *
                  |(u θ).re * (deriv z θ).re + (u θ).im * (deriv z θ).im|
              ≤ ‖u θ‖ ^ ((1 : ℝ) - 2) * (‖u θ‖ * ‖deriv z θ‖) :=
                mul_le_mul_of_nonneg_left (abs_re_mul_add_im_mul_le _ _) (by positivity)
            _ = ‖deriv z θ‖ := by rw [← mul_assoc, hrp, one_mul]
        have hH_diff : c₁ ≤ H s₂ - H s₁ := by
          dsimp only [H]
          rw [Real.rpow_one, Real.rpow_one, show u s₂ = z s₂ - (t₀ : ℂ) from rfl,
            show u s₁ = z s₁ - (t₀ : ℂ) from rfl, hs₂_eq, hs₁_eq]
          dsimp only [r₁, r₂]
          have : 3 * D.flatRad / 8 - D.flatRad / 8 = D.flatRad / 4 := by ring
          rw [this]; exact min_le_left _ _
        exact (ENNReal.ofReal_le_ofReal hH_diff).trans
          (crossing_lintegral_ge hg_per hs₁₂ (by linarith)
            (fun θ hθ ↦ (hH_hd θ hθ).deriv ▸ hH_hd θ hθ) hH'_cont hH_bd)
  -- Step 3: AM-GM per circle + radial integration over `2 * ‖w‖ < r < 1 / 2`.
  have hrad_ge : ∀ r ∈ Set.Ioo (2 * ‖w‖) (1 / 2 : ℝ),
      ENNReal.ofReal (c₁ ^ 2 / (2 * Real.pi * r)) ≤
        ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (r * ρ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2) := by
    intro r hr
    have hr0 : 0 < r := by linarith [hr.1]
    let lam : ℝ := c₁ / (2 * Real.pi)
    have hlam_pos : 0 < lam := div_pos hc₁_pos (by positivity)
    have hcircle := hcircle_ge r hr
    have hstep : ENNReal.ofReal (lam ^ 2 * (2 * Real.pi)) +
        ENNReal.ofReal (c₁ ^ 2 / (2 * Real.pi)) ≤
        ENNReal.ofReal (lam ^ 2 * (2 * Real.pi)) +
          ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal ((ρ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * r) ^ 2) := by
      have hsum_eq : lam ^ 2 * (2 * Real.pi) + c₁ ^ 2 / (2 * Real.pi) = 2 * lam * c₁ := by
        dsimp only [lam]; field_simp [Real.pi_ne_zero]; ring
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), hsum_eq,
        ENNReal.ofReal_mul (by positivity)]
      calc ENNReal.ofReal (2 * lam) * ENNReal.ofReal c₁
          ≤ ENNReal.ofReal (2 * lam) * ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal (ρ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * r) := by
            gcongr
        _ = ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal (2 * lam) *
                ENNReal.ofReal (ρ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * r) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
              (ENNReal.ofReal (lam ^ 2) +
                ENNReal.ofReal ((ρ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * r) ^ 2)) := by
            refine setLIntegral_mono' measurableSet_Ioo fun θ _ ↦ ?_
            rw [← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            nlinarith [sq_nonneg (lam - ρ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * r)]
        _ = ENNReal.ofReal (lam ^ 2 * (2 * Real.pi)) +
              ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
                ENNReal.ofReal ((ρ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * r) ^ 2) := by
            rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
              Real.volume_Ioo, show Real.pi - -Real.pi = 2 * Real.pi by ring,
              ← ENNReal.ofReal_mul (sq_nonneg _)]
    have hsq_ge : ENNReal.ofReal (c₁ ^ 2 / (2 * Real.pi)) ≤
        ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal ((ρ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * r) ^ 2) :=
      (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hstep
    have hmul_inv : ENNReal.ofReal r⁻¹ * ENNReal.ofReal (c₁ ^ 2 / (2 * Real.pi)) ≤
        ENNReal.ofReal r⁻¹ * ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal ((ρ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * r) ^ 2) := by
      gcongr
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hr0.le),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hmul_inv
    have hlhs : r⁻¹ * (c₁ ^ 2 / (2 * Real.pi)) = c₁ ^ 2 / (2 * Real.pi * r) := by
      field_simp [hr0.ne', Real.pi_ne_zero]
    rw [hlhs] at hmul_inv
    refine hmul_inv.trans_eq ?_
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hr0.le)]
    congr 1; field_simp [hr0.ne']
  -- Integrate `hrad_ge` over `r ∈ Ioo (2 * ‖w‖) (1 / 2)` and compare to `harea_le`.
  let A_ann : Set ℂ := {u : ℂ | 2 * ‖w‖ < ‖u‖ ∧ ‖u‖ < 1 / 2}
  have hAnn_open : IsOpen A_ann :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hAnn_le : ∫⁻ u in A_ann, ENNReal.ofReal (ρ u ^ 2) ≤
      ENNReal.ofReal ((D.G.faceCount : ℝ) * Real.log 2 / (2 * Real.pi)) := by
    have h1 : ∫⁻ u in A_ann, ENNReal.ofReal (ρ u ^ 2) ≤ ∫⁻ u : ℂ, ENNReal.ofReal (ρ u ^ 2) :=
      setLIntegral_le_lintegral _ _
    have h2 : ∫⁻ u : ℂ, ENNReal.ofReal (ρ u ^ 2) = ∫⁻ u in U_trunc, ENNReal.ofReal (ρ u ^ 2) := by
      rw [← lintegral_indicator hU_open.measurableSet]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : u ∈ U_trunc
      · rw [Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu]; simp [ρ, hu]
    exact h1.trans (h2.le.trans harea_le)
  have hAnn_polar : ∫⁻ u in A_ann, ENNReal.ofReal (ρ u ^ 2) =
      ∫⁻ r in Set.Ioo (2 * ‖w‖) (1 / 2 : ℝ), ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (r * ρ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2) := by
    rw [← lintegral_indicator hAnn_open.measurableSet, ← Complex.lintegral_comp_polarCoord_symm]
    have hpol_eq : ∀ p ∈ Complex.polarCoord.target,
        ENNReal.ofReal p.1 •
          A_ann.indicator (fun u : ℂ ↦ ENNReal.ofReal (ρ u ^ 2)) (Complex.polarCoord.symm p) =
        (Set.Ioo (2 * ‖w‖) (1 / 2 : ℝ)).indicator (fun r ↦ ENNReal.ofReal
          (r * ρ ((r : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ^ 2)) p.1 := by
      intro p hp
      have hp1_pos : 0 < p.1 := hp.1
      have hsymm_eq : Complex.polarCoord.symm p =
          (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := by
        rw [Complex.polarCoord_symm_apply, Complex.ofReal_cos, Complex.ofReal_sin,
          ← Complex.exp_mul_I]
      have hnorm_p : ‖Complex.polarCoord.symm p‖ = p.1 := by
        rw [hsymm_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp1_pos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      by_cases hr : p.1 ∈ Set.Ioo (2 * ‖w‖) (1 / 2 : ℝ)
      · have hmem : Complex.polarCoord.symm p ∈ A_ann := by
          simp only [A_ann, Set.mem_ofPred_eq, hnorm_p]; exact hr
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hr, smul_eq_mul, hsymm_eq,
          ← ENNReal.ofReal_mul hp1_pos.le]
      · have hnot : Complex.polarCoord.symm p ∉ A_ann := by
          simp only [A_ann, Set.mem_ofPred_eq, hnorm_p]; exact hr
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hr, smul_zero]
    rw [polarCoord_target,
      setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hpol_eq,
      show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, ← Measure.prod_restrict]
    have hmeas_int : Measurable (fun p : ℝ × ℝ ↦
        (Set.Ioo (2 * ‖w‖) (1 / 2 : ℝ)).indicator (fun r ↦ ENNReal.ofReal
          (r * ρ ((r : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ^ 2)) p.1) := by
      have h1 : Measurable (fun p : ℝ × ℝ ↦
          ENNReal.ofReal (p.1 * ρ ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ^ 2)) := by
        refine ENNReal.continuous_ofReal.measurable.comp (measurable_fst.mul ?_)
        have harg : Continuous (fun p : ℝ × ℝ ↦
            (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) :=
          (Complex.continuous_ofReal.comp continuous_fst).mul
            (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul
              continuous_const))
        exact (hρ_meas.comp harg.measurable).pow_const 2
      have heq : (fun p : ℝ × ℝ ↦
          (Set.Ioo (2 * ‖w‖) (1 / 2 : ℝ)).indicator (fun r ↦ ENNReal.ofReal
            (r * ρ ((r : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ^ 2)) p.1) =
          (Set.Ioo (2 * ‖w‖) (1 / 2 : ℝ) ×ˢ Set.univ).indicator (fun p : ℝ × ℝ ↦
            ENNReal.ofReal (p.1 * ρ ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ^ 2)) := by
        funext p
        by_cases hp1 : p.1 ∈ Set.Ioo (2 * ‖w‖) (1 / 2 : ℝ)
        · have hp_prod : p ∈ Set.Ioo (2 * ‖w‖) (1 / 2 : ℝ) ×ˢ (Set.univ : Set ℝ) :=
            Set.mem_prod.mpr ⟨hp1, Set.mem_univ _⟩
          rw [Set.indicator_of_mem hp1, Set.indicator_of_mem hp_prod]
        · have hp_not : p ∉ Set.Ioo (2 * ‖w‖) (1 / 2 : ℝ) ×ˢ (Set.univ : Set ℝ) :=
            fun h ↦ hp1 (Set.mem_prod.mp h).1
          rw [Set.indicator_of_notMem hp1, Set.indicator_of_notMem hp_not]
      rw [heq]
      exact h1.indicator (measurableSet_Ioo.prod MeasurableSet.univ)
    rw [MeasureTheory.lintegral_prod _ hmeas_int.aemeasurable]
    have hIoo_sub : Set.Ioo (2 * ‖w‖) (1 / 2 : ℝ) ⊆ Set.Ioi (0 : ℝ) := fun r hr ↦ by
      change 0 < r; linarith [hr.1, hw_pos]
    have hfun_eq : (fun r : ℝ ↦ ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
        (Set.Ioo (2 * ‖w‖) (1 / 2 : ℝ)).indicator (fun r' ↦ ENNReal.ofReal
          (r' * ρ ((r' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)) r) =
        (Set.Ioo (2 * ‖w‖) (1 / 2 : ℝ)).indicator (fun r : ℝ ↦ ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (r * ρ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)) := by
      funext r
      by_cases hr : r ∈ Set.Ioo (2 * ‖w‖) (1 / 2 : ℝ)
      · rw [Set.indicator_of_mem hr]; simp only [Set.indicator_of_mem hr]
      · rw [Set.indicator_of_notMem hr]; simp only [Set.indicator_of_notMem hr, lintegral_zero]
    rw [hfun_eq, lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr hIoo_sub]
  have hlog_int : ∫⁻ r in Set.Ioo (2 * ‖w‖) (1 / 2 : ℝ),
      ENNReal.ofReal (c₁ ^ 2 / (2 * Real.pi * r)) =
      ENNReal.ofReal (c₁ ^ 2 / (2 * Real.pi) * Real.log (1 / (4 * ‖w‖))) := by
    have hInt : ∫ r in (2 * ‖w‖)..(1 / 2 : ℝ), (c₁ ^ 2 / (2 * Real.pi * r)) =
        c₁ ^ 2 / (2 * Real.pi) * Real.log (1 / (4 * ‖w‖)) := by
      have hhd : ∀ r ∈ Set.uIcc (2 * ‖w‖) (1 / 2 : ℝ),
          HasDerivAt (fun t : ℝ ↦ c₁ ^ 2 / (2 * Real.pi) * Real.log t)
            (c₁ ^ 2 / (2 * Real.pi * r)) r := fun r hr ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hr
        have hr0 : r ≠ 0 := by linarith [hr.1]
        have h := (Real.hasDerivAt_log hr0).const_mul (c₁ ^ 2 / (2 * Real.pi))
        convert h using 1; field_simp [hr0, Real.pi_ne_zero]
      have hcont : ContinuousOn (fun r : ℝ ↦ c₁ ^ 2 / (2 * Real.pi * r))
          (Set.uIcc (2 * ‖w‖) (1 / 2 : ℝ)) := fun r hr ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hr
        exact (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
          (mul_ne_zero (by positivity) (by change r ≠ 0; linarith [hr.1]))).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhd hcont.intervalIntegrable,
        ← mul_sub, ← Real.log_div (by norm_num) (by linarith)]
      congr 2; field_simp [hw_pos.ne']; ring
    rw [← hInt, intervalIntegral.integral_of_le (by linarith),
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal]
    · have hcont : ContinuousOn (fun r : ℝ ↦ c₁ ^ 2 / (2 * Real.pi * r))
          (Set.Icc (2 * ‖w‖) (1 / 2 : ℝ)) := fun r hr ↦
        (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
          (mul_ne_zero (by positivity) (by change r ≠ 0; linarith [hr.1]))).continuousWithinAt
      exact (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hrpos : 0 < r := by linarith [hr.1]
      positivity
  have hineq_enn : ENNReal.ofReal (c₁ ^ 2 / (2 * Real.pi) * Real.log (1 / (4 * ‖w‖))) ≤
      ENNReal.ofReal ((D.G.faceCount : ℝ) * Real.log 2 / (2 * Real.pi)) := by
    rw [← hlog_int]
    exact (setLIntegral_mono' measurableSet_Ioo hrad_ge).trans
      (hAnn_polar.symm.le.trans hAnn_le)
  have hlog_pos_arg : 1 < 1 / (4 * ‖w‖) := (one_lt_div (by positivity)).mpr (by linarith)
  have hineq_real : c₁ ^ 2 / (2 * Real.pi) * Real.log (1 / (4 * ‖w‖)) ≤
      (D.G.faceCount : ℝ) * Real.log 2 / (2 * Real.pi) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hineq_enn
  have hlog_le : Real.log (1 / (4 * ‖w‖)) ≤ (D.G.faceCount : ℝ) * Real.log 2 / c₁ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hineq_real
      (show 0 ≤ 2 * Real.pi / c₁ ^ 2 by positivity)
    have hl : 2 * Real.pi / c₁ ^ 2 * (c₁ ^ 2 / (2 * Real.pi) * Real.log (1 / (4 * ‖w‖))) =
        Real.log (1 / (4 * ‖w‖)) := by field_simp [hc₁_pos.ne', Real.pi_ne_zero]
    have hr : 2 * Real.pi / c₁ ^ 2 * ((D.G.faceCount : ℝ) * Real.log 2 / (2 * Real.pi)) =
        (D.G.faceCount : ℝ) * Real.log 2 / c₁ ^ 2 := by field_simp [hc₁_pos.ne', Real.pi_ne_zero]
    rwa [hl, hr] at hmul
  have hneg_le : -(D.G.faceCount : ℝ) * Real.log 2 / c₁ ^ 2 ≤ Real.log (4 * ‖w‖) := by
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub] at hlog_le
    rw [neg_mul, neg_div]
    linarith
  have hexp_le : Real.exp (-(D.G.faceCount : ℝ) * Real.log 2 / c₁ ^ 2) ≤ 4 * ‖w‖ := by
    calc Real.exp (-(D.G.faceCount : ℝ) * Real.log 2 / c₁ ^ 2)
        ≤ Real.exp (Real.log (4 * ‖w‖)) := Real.exp_le_exp.mpr hneg_le
      _ = 4 * ‖w‖ := Real.exp_log (by positivity)
  dsimp only [c₁] at hexp_le
  linarith

end ExtremalMain

end TauCeti.RiemannSurface
