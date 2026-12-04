/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Complex.MandelbrotSet
public import PaperLib.Dynamics.PolynomialLike.Defs
public import PaperLib.Meta.Megatheorem

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.Biholomorph
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence
import TauCeti.Analysis.Contour.Curve.Circle.Basic
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Proximity
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
import TauCeti.Analysis.Contour.Winding.Number.Reparam

/-!
# Douady–Hubbard Straightening for Mandelbrot-Like Families and Degree-2 Polynomial-Like Maps

This module states the single canonical missing-pillar megatheorem of Douady–Hubbard
renormalization theory in degree $2$ — the **Douady–Hubbard Straightening Theorem for
Mandelbrot-Like Families** (Douady–Hubbard 1985, Theorem 4 & Ch. IV) — and derives from it both
the baby-Mandelbrot homeomorphism theorem and the individual degree-$2$ straightening theorem
(Douady–Hubbard 1985, Theorem 1), together with ergonomic `@[megatheorem_corollary]` consequences
and unmarked theorems under standard Lean axioms verifying canonical base cases and hypothesis
sharpness:

1. **Canonical missing-pillar megatheorem**:
   - `PaperLib.Dynamics.douadyHubbard_straightening_mandelbrotLike` (Douady–Hubbard 1985,
     Theorem 4 & Ch. IV): every Mandelbrot-like analytic family of degree $2$ admits a
     straightening map $\chi \colon \Lambda \to \mathbb{C}$ conjugating each fiber $F_\lambda$ on
     $K(F_\lambda, U'_\lambda)$ to $q_{\chi(\lambda)}(z) = z^2 + \chi(\lambda)$ and restricting to
     a homeomorphism $M(F) \simeq_t \mathcal{M}$.
2. **Proved `@[megatheorem_corollary]` theorems**:
   - `PaperLib.Dynamics.douadyHubbard_mandelbrotLike_homeomorph`: extracts the baby-Mandelbrot
     homeomorphism $M(F) \simeq_t \mathcal{M}$.
   - `PaperLib.Dynamics.douadyHubbard_straightening_degTwo`: proved from
     `PaperLib.Dynamics.douadyHubbard_straightening_mandelbrotLike` by Riemann-map normalization
     of the codomain, holomorphic $n$-th root factorization of the conjugated degree-$2$ map,
     shrinking to analytic Jordan domains, and embedding into an explicit exponential-quadratic
     Mandelbrot-like analytic family at $\lambda = 0$.
   - `PaperLib.Dynamics.IsPolynomialLikeDegTwo.exists_filledJulia_homeomorph`,
     `PaperLib.Dynamics.IsMandelbrotLikeFamily.nonempty_homeomorph_mandelbrotSet_critVal`,
     `PaperLib.Dynamics.IsMandelbrotLikeFamily.exists_babyMandelbrot_subset`: ergonomic corollaries.
3. **Unmarked base cases and hypothesis-sharpness witnesses (under standard Lean axioms)**:
   - `PaperLib.Dynamics.isPolynomialLikeDegTwo_sq_ball`: $z \mapsto z^2$ on $B(0, 2) \to B(0, 4)$.
   - `PaperLib.Dynamics.isMandelbrotLikeFamily_quadraticMap`: canonical quadratic family
     $F_\lambda(z) = z^2 + \lambda$ with $M(F) = \mathcal{M}$, plus an unmarked example verifying
     the full coupled conclusion of `PaperLib.Dynamics.douadyHubbard_straightening_mandelbrotLike`
     with $\chi = \mathrm{id}$.
   - `PaperLib.Dynamics.not_exists_filledJulia_homeomorph_of_degOne_dilation`,
     `PaperLib.Dynamics.not_nonempty_homeomorph_mandelbrotSet_of_const_family`: sharpness
     counterexamples.

## Main results

- `PaperLib.Dynamics.douadyHubbard_straightening_mandelbrotLike`
- `PaperLib.Dynamics.douadyHubbard_straightening_degTwo`,
  `PaperLib.Dynamics.douadyHubbard_mandelbrotLike_homeomorph`
- `PaperLib.Dynamics.IsPolynomialLikeDegTwo.exists_filledJulia_homeomorph`,
  `PaperLib.Dynamics.IsMandelbrotLikeFamily.nonempty_homeomorph_mandelbrotSet_critVal`,
  `PaperLib.Dynamics.IsMandelbrotLikeFamily.exists_babyMandelbrot_subset`
- `PaperLib.Dynamics.isPolynomialLikeDegTwo_sq_ball`,
  `PaperLib.Dynamics.isMandelbrotLikeFamily_quadraticMap`,
  `PaperLib.Dynamics.not_exists_filledJulia_homeomorph_of_degOne_dilation`,
  `PaperLib.Dynamics.not_nonempty_homeomorph_mandelbrotSet_of_const_family`

## References

- Adrien Douady and John Hamal Hubbard, *On the dynamics of polynomial-like mappings*,
  Annales scientifiques de l'École normale supérieure (4) **18** (1985), no. 2, 287–343,
  Theorem 1 (p. 296) and Theorem 4 & Ch. IV (pp. 324–326). DOI: `10.24033/asens.1491`,
  MR0816367, zbMATH 0587.30028.
- Curtis T. McMullen, *Complex Dynamics and Renormalization*, Annals of Mathematics Studies
  **135**, Princeton University Press, 1994. ISBN: `978-0-691-02981-8`.
- John Milnor, *Dynamics in One Complex Variable*, 3rd ed., Annals of Mathematics Studies
  **160**, Princeton University Press, 2006. ISBN: `978-0-691-12488-9`, zbMATH 1085.30002.
-/

public section

namespace PaperLib.Dynamics

open Filter Function Metric Polynomial Set Topology
open _root_.Dynamics

/-! ### Canonical Missing-Pillar Megatheorem -/

/-- **Douady–Hubbard Straightening Theorem for Mandelbrot-Like Families**
(A. Douady and J. H. Hubbard, *On the dynamics of polynomial-like mappings*, Ann. Sci. Éc. Norm.
Supér. (4) **18** (1985), no. 2, 287–343, Theorem 4 & Ch. IV, pp. 324–326, and Theorem 1, p. 296;
DOI: `10.24033/asens.1491`, MR0816367, zbMATH 0587.30028): for every Mandelbrot-like analytic
family of degree $2$, there exists a straightening map $\chi \colon \Lambda \to \mathbb{C}$ such
that:
1. for every parameter $\lambda \in \Lambda$, the fiber map $F_\lambda \colon U'_\lambda \to
   U_\lambda$ is topologically conjugate on its filled Julia set $K(F_\lambda, U'_\lambda)$ to the
   complex quadratic map $q_{\chi(\lambda)}(z) = z^2 + \chi(\lambda)$ on $K(Q_{\chi(\lambda)})$;
2. the restriction of $\chi$ to the non-escaping parameter set $M(F, U', W, c)$ is a homeomorphism
   onto the Mandelbrot set `Complex.mandelbrotSet`. -/
megatheorem douadyHubbard_straightening_mandelbrotLike
    {F : ℂ → ℂ → ℂ} {U' U : ℂ → Set ℂ} {Λ W : Set ℂ} {critPt : ℂ → ℂ} {γ : ℝ → ℂ}
    (hF : _root_.Dynamics.IsMandelbrotLikeFamily F U' U Λ W critPt γ) :
    ∃ χ : ℂ → ℂ,
      (∀ lam ∈ Λ,
        ∃ φ : _root_.Dynamics.filledJuliaSetOn (F lam) (U' lam) ≃ₜ
            (Complex.quadraticPoly (χ lam)).filledJuliaSet,
          ∀ z : _root_.Dynamics.filledJuliaSetOn (F lam) (U' lam),
            (φ ⟨F lam z.1,
              _root_.Dynamics.mapsTo_filledJuliaSetOn (F lam) (U' lam) z.2⟩ : ℂ) =
              Complex.quadraticMap (χ lam) (φ z : ℂ)) ∧
      ∃ ψ : _root_.Dynamics.nonEscapingParamSet F U' W critPt ≃ₜ Complex.mandelbrotSet,
        ∀ lam : _root_.Dynamics.nonEscapingParamSet F U' W critPt, (ψ lam : ℂ) = χ lam.1

/-! ### Private Reduction Infrastructure: Degree-2 Polynomial-Like Map to Mandelbrot-Like Family -/

section StraighteningReduction

private lemma circle_reparam_eq (c : ℂ) (R : ℝ) :
    (fun t : ℝ ↦ c + (R : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)) =
      circleMap c R ∘ fun t : ℝ ↦ 2 * Real.pi * t := by
  ext t
  simp only [Function.comp_apply, circleMap]
  congr 2
  apply congrArg Complex.exp
  push_cast
  ring

private lemma circle_boundary_winding (c : ℂ) {R : ℝ} (hR : 0 < R) :
    let W : Set ℂ := closedBall c R
    let γ : ℝ → ℂ := fun t ↦ c + (R : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)
    TauCeti.IsPiecewiseC1On γ 0 1 ∧ γ 0 = γ 1 ∧ γ '' Icc 0 1 = frontier W ∧
      (∀ lam ∈ interior W, TauCeti.Contour.windingNumber γ 0 1 lam = 1) ∧
      (∀ lam ∉ W, TauCeti.Contour.windingNumber γ 0 1 lam = 0) := by
  intro W γ
  have hγ_eq : γ = circleMap c R ∘ fun t : ℝ ↦ 2 * Real.pi * t := circle_reparam_eq c R
  have hγ_wind : ∀ z₀ : ℂ, (∀ θ : ℝ, circleMap c R θ ≠ z₀) →
      TauCeti.Contour.windingNumber γ 0 1 z₀ =
        TauCeti.Contour.windingNumber (circleMap c R) 0 (2 * Real.pi) z₀ := fun z₀ havoid ↦ by
    rw [hγ_eq]
    simpa using TauCeti.Contour.windingNumber_comp_mul_add (γ := circleMap c R) (a := 0) (b := 1)
      (z₀ := z₀) (r := 2 * Real.pi) (s := 0) (fun u _ ↦ differentiable_circleMap c R u)
      (Complex.continuous_deriv_circleMap c R).continuousOn (fun u _ ↦ havoid u)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply TauCeti.IsPiecewiseC1On.of_contDiffOn
    rw [hγ_eq]
    exact ((contDiff_circleMap c R).comp (contDiff_const.mul contDiff_id)).contDiffOn
  · simp only [γ, Complex.ofReal_zero, Complex.ofReal_one, mul_zero, Complex.exp_zero, mul_one,
      Complex.exp_two_pi_mul_I]
  · rw [hγ_eq, image_comp, frontier_closedBall c hR.ne']
    have hmul : (fun t : ℝ ↦ 2 * Real.pi * t) '' Icc 0 1 = uIcc 0 (2 * Real.pi) := by
      rw [uIcc_of_le Real.two_pi_pos.le,
        show Icc (0 : ℝ) 1 = uIcc 0 1 from (uIcc_of_le zero_le_one).symm,
        image_const_mul_uIcc, mul_zero, mul_one, uIcc_of_le Real.two_pi_pos.le]
    rw [hmul, Complex.image_circleMap_uIcc, abs_of_pos hR]
  · intro lam hlam
    rw [interior_closedBall c hR.ne', mem_ball] at hlam
    exact (hγ_wind lam fun θ ↦ circleMap_ne_mem_ball (mem_ball.mpr hlam) θ).trans
      (TauCeti.Contour.windingNumber_circleMap_eq_one_of_dist_lt hlam)
  · intro lam hlam
    have hgt : R < dist lam c := by simpa [W, mem_closedBall] using hlam
    exact (hγ_wind lam fun θ ↦
        ne_of_mem_of_not_mem (circleMap_mem_closedBall c hR.le θ) hlam).trans
      (TauCeti.Contour.windingNumber_circleMap_eq_zero_of_lt_dist hR.le hgt)

private lemma affine_image_ball_closedBall (a s : ℂ) (hs : s ≠ 0) :
    InjOn (fun z : ℂ ↦ a + s * z) (closedBall 0 1) ∧
    (fun z : ℂ ↦ a + s * z) '' ball 0 1 = ball a ‖s‖ ∧
    (fun z : ℂ ↦ a + s * z) '' closedBall 0 1 = closedBall a ‖s‖ := by
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  refine ⟨fun _ _ _ _ hxy ↦ mul_left_cancel₀ hs (add_left_cancel hxy), ?_, ?_⟩
  · ext w; simp only [mem_image, mem_ball, dist_eq_norm, sub_zero]
    exact ⟨by rintro ⟨z, hz, rfl⟩; rw [add_sub_cancel_left, norm_mul]; nlinarith,
      fun hw ↦ ⟨(w - a) / s, by rw [norm_div, div_lt_one hs_pos]; exact hw,
        by rw [mul_div_cancel₀ _ hs, add_sub_cancel]⟩⟩
  · ext w; simp only [mem_image, mem_closedBall, dist_eq_norm, sub_zero]
    exact ⟨by rintro ⟨z, hz, rfl⟩; rw [add_sub_cancel_left, norm_mul]; nlinarith,
      fun hw ↦ ⟨(w - a) / s, by rw [norm_div, div_le_one hs_pos]; exact hw,
        by rw [mul_div_cancel₀ _ hs, add_sub_cancel]⟩⟩

private lemma isSimplyConnected_ball_complex (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsSimplyConnected (Metric.ball c r) :=
  (TauCeti.isJordanDomain_ball c hr).isSimplyConnected

/-- Step 1: Riemann-map normalization sending `f c₀ ∈ U` to `0 ∈ ball 0 1`. -/
private lemma exists_normalized_riemann_map {U : Set ℂ} {w₀ : ℂ}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUsc : IsSimplyConnected U) (hw₀ : w₀ ∈ U) :
    ∃ g₀ h₀ : ℂ → ℂ,
      BijOn g₀ U (ball 0 1) ∧
      DifferentiableOn ℂ g₀ U ∧
      DifferentiableOn ℂ h₀ (ball 0 1) ∧
      LeftInvOn h₀ g₀ U ∧
      RightInvOn h₀ g₀ (ball 0 1) ∧
      g₀ w₀ = 0 := by
  have hUne : U ≠ univ := fun huniv ↦ by
    obtain ⟨C, hC⟩ := hUb.subset_closedBall (0 : ℂ)
    have hmem : ((max C 0 + 1 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) C := hC (huniv ▸ mem_univ _)
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hmem
    linarith [le_max_left C 0]
  obtain ⟨g, hgbij, hgd, hhd, hleft, hright⟩ :=
    TauCeti.exists_bijOn_ball_differentiableOn_invFunOn hUo hUsc hUne
  set h : ℂ → ℂ := Function.invFunOn g U
  set a : ℂ := g w₀
  have ha : ‖a‖ < 1 := mem_ball_zero_iff.mp (hgbij.mapsTo hw₀)
  have hna : ‖-a‖ < 1 := by simpa using ha
  let m : ℂ → ℂ := fun z ↦ (z - a) / (1 - starRingEnd ℂ a * z)
  let minv : ℂ → ℂ := fun z ↦ (z - (-a)) / (1 - starRingEnd ℂ (-a) * z)
  have hm_maps : MapsTo m (ball 0 1) (ball 0 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha
  have hminv_maps : MapsTo minv (ball 0 1) (ball 0 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hna
  have hm_left : LeftInvOn minv m (ball 0 1) :=
    TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha
  have hm_right : RightInvOn minv m (ball 0 1) := fun w hw ↦ by
    simpa [m, minv] using TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hna hw
  refine ⟨m ∘ g, h ∘ minv, ?_,
    (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha).comp hgd hgbij.mapsTo,
    hhd.comp (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hna) hminv_maps,
    fun z hz ↦ by simp only [Function.comp_apply, hm_left (hgbij.mapsTo hz), hleft hz],
    fun w hw ↦ by simp only [Function.comp_apply, hright (hminv_maps hw), hm_right hw],
    by simp [m, a]⟩
  refine ⟨hm_maps.comp hgbij.mapsTo, fun x hx y hy hxy ↦ hgbij.injOn hx hy ?_, fun w hw ↦
    ⟨h (minv w), hgbij.surjOn.mapsTo_invFunOn (hminv_maps hw), by
      simp only [Function.comp_apply, hright (hminv_maps hw), hm_right hw]⟩⟩
  calc g x = minv (m (g x)) := (hm_left (hgbij.mapsTo hx)).symm
    _ = minv (m (g y)) := congrArg minv hxy
    _ = g y := hm_left (hgbij.mapsTo hy)

/-- Step 2: Conjugating a degree-2 polynomial-like map by a normalized Riemann map of `U`. -/
private lemma conj_to_unit_ball {f : ℂ → ℂ} {U' U : Set ℂ} (hf : IsPolynomialLikeDegTwo f U' U) :
    ∃ (f1 : ℂ → ℂ) (W' : Set ℂ) (c1 : ℂ),
      IsPolynomialLikeDegTwo f1 W' (ball 0 1) ∧
      c1 ∈ W' ∧ deriv f1 c1 = 0 ∧ f1 c1 = 0 ∧
      ∃ φ : filledJuliaSetOn f U' ≃ₜ filledJuliaSetOn f1 W',
        ∀ z : filledJuliaSetOn f U',
          (φ ⟨f z.1, mapsTo_filledJuliaSetOn f U' z.2⟩ : ℂ) = f1 (φ z : ℂ) := by
  obtain ⟨c₀, ⟨hc₀, hd₀⟩, huniq⟩ := hf.existsUnique_criticalPt
  have hpl := hf.isPolynomialLike
  obtain ⟨g₀, h₀, hbij, hgd, hhd, hleft, hright, hg₀fc₀⟩ :=
    exists_normalized_riemann_map hpl.isOpen_codomain hpl.isBounded_codomain
      hpl.isSimplyConnected_codomain (hpl.mapsTo hc₀)
  set W' : Set ℂ := g₀ '' U'
  set f1 : ℂ → ℂ := fun w ↦ g₀ (f (h₀ w))
  set c1 : ℂ := g₀ c₀
  have hh₀_U : ∀ w ∈ ball (0 : ℂ) 1, h₀ w ∈ U := fun w hw ↦ by
    obtain ⟨u, huU, hgu⟩ := hbij.surjOn hw; rwa [← hgu, hleft huU]
  have hW'_eq : W' = ball (0 : ℂ) 1 ∩ h₀ ⁻¹' U' := by
    ext w
    exact ⟨by rintro ⟨z, hzU', rfl⟩
              exact ⟨hbij.mapsTo (hpl.subset_codomain hzU'),
                by simpa [hleft (hpl.subset_codomain hzU')]⟩,
      fun ⟨hw, hhw⟩ ↦ ⟨h₀ w, hhw, hright hw⟩⟩
  have hW'_sub_ball : W' ⊆ ball 0 1 := hW'_eq ▸ inter_subset_left
  have hW'_open : IsOpen W' :=
    hW'_eq ▸ hhd.continuousOn.isOpen_inter_preimage isOpen_ball hpl.isOpen_domain
  have hW'_sc : IsSimplyConnected W' := by
    have hbij_U' : BijOn g₀ U' W' :=
      ⟨mapsTo_image g₀ U', hbij.injOn.mono hpl.subset_codomain, surjOn_image g₀ U'⟩
    let _ : SimplyConnectedSpace U' := hpl.isSimplyConnected_domain
    exact ((hgd.mono hpl.subset_codomain).toHomeomorphOfBijOn hpl.isOpen_domain
      hbij_U').symm.toHomotopyEquiv.simplyConnectedSpace
  have hW'_cl_sub : closure W' ⊆ ball 0 1 := by
    have hcl_cpt : IsCompact (g₀ '' closure U') :=
      hpl.isBounded_domain.isCompact_closure.image_of_continuousOn
        (hgd.continuousOn.mono hpl.closure_subset)
    refine (closure_minimal (image_mono subset_closure) hcl_cpt.isClosed).trans ?_
    rintro _ ⟨z, hz, rfl⟩; exact hbij.mapsTo (hpl.closure_subset hz)
  have hh₀_maps : MapsTo h₀ W' U' := fun w hw ↦ (hW'_eq ▸ hw).2
  have hf1_diff : DifferentiableOn ℂ f1 W' :=
    hgd.comp (hpl.differentiableOn.comp (hhd.mono hW'_sub_ball) hh₀_maps)
      fun _ hw ↦ hpl.mapsTo (hh₀_maps hw)
  have hf1_img : f1 '' W' = ball 0 1 := by
    ext y
    refine ⟨by rintro ⟨w, hw, rfl⟩; exact hbij.mapsTo (hpl.mapsTo (hh₀_maps hw)), fun hy ↦ ?_⟩
    have hh₀y : h₀ y ∈ U := hh₀_U y hy
    rw [← hpl.image_eq] at hh₀y
    obtain ⟨z, hzU', hfz⟩ := hh₀y
    exact ⟨g₀ z, mem_image_of_mem g₀ hzU',
      by simp only [f1, hleft (hpl.subset_codomain hzU'), hfz, hright hy]⟩
  have hf1_prop : ∀ K : Set ℂ, IsCompact K → K ⊆ ball 0 1 → IsCompact (W' ∩ f1 ⁻¹' K) := by
    intro K hK hKB
    have hpre_cpt : IsCompact (U' ∩ f ⁻¹' (h₀ '' K)) :=
      hpl.isCompact_inter_preimage (hK.image_of_continuousOn (hhd.continuousOn.mono hKB))
        (by rintro _ ⟨y, hyK, rfl⟩; exact hh₀_U y (hKB hyK))
    have heq : W' ∩ f1 ⁻¹' K = g₀ '' (U' ∩ f ⁻¹' (h₀ '' K)) := by
      ext w
      refine ⟨fun ⟨hwW', hfwK⟩ ↦ ⟨h₀ w, ⟨hh₀_maps hwW', f1 w, hfwK,
          hleft (hpl.mapsTo (hh₀_maps hwW'))⟩, hright (hW'_sub_ball hwW')⟩, ?_⟩
      rintro ⟨z, ⟨hzU', y, hyK, hy⟩, rfl⟩
      have hfz : g₀ (f z) = y := by
        have := congrArg g₀ hy; rw [hright (hKB hyK)] at this; exact this.symm
      exact ⟨mem_image_of_mem g₀ hzU',
        by simpa only [mem_preimage, f1, hleft (hpl.subset_codomain hzU'), hfz] using hyK⟩
    rw [heq]
    exact hpre_cpt.image_of_continuousOn
      (hgd.continuousOn.mono (inter_subset_left.trans hpl.subset_codomain))
  have hf1_pl : IsPolynomialLike f1 W' (ball 0 1) :=
    ⟨⟨hW'_open, isOpen_ball⟩, ⟨isBounded_ball.subset hW'_sub_ball, isBounded_ball⟩,
      ⟨hW'_sc, isSimplyConnected_ball_complex 0 zero_lt_one⟩,
      hW'_cl_sub, hf1_diff, hf1_img, hf1_prop⟩
  have hderiv_g₀_ne : ∀ z ∈ U, deriv g₀ z ≠ 0 := fun z hz ↦ by
    have hcomp := (hhd.differentiableAt (isOpen_ball.mem_nhds (hbij.mapsTo hz))).hasDerivAt.comp z
      (hgd.differentiableAt (hpl.isOpen_codomain.mem_nhds hz)).hasDerivAt
    have hid := (hasDerivAt_id z).congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hpl.isOpen_codomain.mem_nhds hz, hleft⟩)
    exact right_ne_zero_of_mul_eq_one (hcomp.unique hid)
  have hderiv_h₀_ne : ∀ w ∈ ball (0 : ℂ) 1, deriv h₀ w ≠ 0 := fun w hw ↦ by
    have hcomp := (hgd.differentiableAt (hpl.isOpen_codomain.mem_nhds (hh₀_U w hw))).hasDerivAt.comp
      w (hhd.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hid := (hasDerivAt_id w).congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball 0 1, isOpen_ball.mem_nhds hw, hright⟩)
    exact right_ne_zero_of_mul_eq_one (hcomp.unique hid)
  have hderiv_f1 : ∀ w ∈ W',
      deriv f1 w = deriv g₀ (f (h₀ w)) * (deriv f (h₀ w) * deriv h₀ w) := fun w hw ↦
    (((hgd.differentiableAt
      (hpl.isOpen_codomain.mem_nhds (hpl.mapsTo (hh₀_maps hw)))).hasDerivAt).comp w
      (((hpl.differentiableOn.differentiableAt
        (hpl.isOpen_domain.mem_nhds (hh₀_maps hw))).hasDerivAt).comp w
        (hhd.differentiableAt (isOpen_ball.mem_nhds (hW'_sub_ball hw))).hasDerivAt)).deriv
  have hc1_mem : c1 ∈ W' := mem_image_of_mem g₀ hc₀
  have hc1_deriv : deriv f1 c1 = 0 := by
    rw [hderiv_f1 c1 hc1_mem]; simp [c1, hleft (hpl.subset_codomain hc₀), hd₀]
  have hf1_c1 : f1 c1 = 0 := by simp only [f1, c1, hleft (hpl.subset_codomain hc₀), hg₀fc₀]
  have hcrit : ∃! c : ℂ, c ∈ W' ∧ deriv f1 c = 0 := by
    refine ⟨c1, ⟨hc1_mem, hc1_deriv⟩, fun c ⟨hcW', hdc⟩ ↦ ?_⟩
    rw [hderiv_f1 c hcW', mul_eq_zero, mul_eq_zero] at hdc
    have hdf : deriv f (h₀ c) = 0 :=
      (hdc.resolve_left (hderiv_g₀_ne _ (hpl.mapsTo (hh₀_maps hcW')))).resolve_right
        (hderiv_h₀_ne _ (hW'_sub_ball hcW'))
    calc c = g₀ (h₀ c) := (hright (hW'_sub_ball hcW')).symm
      _ = g₀ c₀ := congrArg g₀ (huniq (h₀ c) ⟨hh₀_maps hcW', hdf⟩)
  have hf1_deg2 : IsPolynomialLikeDegTwo f1 W' (ball 0 1) := by
    refine ⟨hf1_pl, hcrit, fun w hw c hcW' hdc ↦ ?_⟩
    rcases hcrit.unique ⟨hcW', hdc⟩ ⟨hc1_mem, hc1_deriv⟩ with rfl
    have hfib_eq : W' ∩ f1 ⁻¹' {w} = g₀ '' (U' ∩ f ⁻¹' {h₀ w}) := by
      ext y
      refine ⟨fun ⟨hyW', hfy⟩ ↦ ⟨h₀ y, ⟨hh₀_maps hyW', ?_⟩, hright (hW'_sub_ball hyW')⟩, ?_⟩
      · simp only [mem_preimage, mem_singleton_iff] at hfy ⊢
        calc f (h₀ y) = h₀ (g₀ (f (h₀ y))) := (hleft (hpl.mapsTo (hh₀_maps hyW'))).symm
          _ = h₀ w := congrArg h₀ hfy
      · rintro ⟨z, ⟨hzU', hfz⟩, rfl⟩
        simp only [mem_preimage, mem_singleton_iff] at hfz
        exact ⟨mem_image_of_mem g₀ hzU', by
          simp only [mem_preimage, mem_singleton_iff, f1, hleft (hpl.subset_codomain hzU'), hfz,
            hright hw]⟩
    refine ⟨fun hwf ↦ ?_, fun hne ↦ ?_⟩
    · have hhw : h₀ w = f c₀ := by rw [hwf, hf1_c1, ← hg₀fc₀, hleft (hpl.mapsTo hc₀)]
      rw [hfib_eq, hhw, hf.fiber_eq_singleton hc₀ hd₀, image_singleton]
    · have hhw_ne : h₀ w ≠ f c₀ := fun h ↦ hne (by
        calc w = g₀ (h₀ w) := (hright hw).symm
          _ = g₀ (f c₀) := congrArg g₀ h
          _ = f1 c1 := by rw [hg₀fc₀, hf1_c1])
      rw [hfib_eq, (hbij.injOn.mono (inter_subset_left.trans hpl.subset_codomain)).ncard_image]
      exact hf.ncard_fiber_eq_two (hh₀_U w hw) hc₀ hd₀ hhw_ne
  have hiter_g₀ : ∀ z ∈ filledJuliaSetOn f U', ∀ k : ℕ, f1^[k] (g₀ z) = g₀ (f^[k] z) := by
    intro z hz k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp only [f1, hleft (hpl.subset_codomain (hz k))]
  have hiter_h₀ : ∀ w ∈ filledJuliaSetOn f1 W', ∀ k : ℕ, f^[k] (h₀ w) = h₀ (f1^[k] w) := by
    intro w hw k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact (hleft (hpl.mapsTo (hh₀_maps (hw k)))).symm
  let φ : filledJuliaSetOn f U' ≃ₜ filledJuliaSetOn f1 W' :=
    { toFun := fun z ↦ ⟨g₀ z.1, fun k ↦ hiter_g₀ z.1 z.2 k ▸ mem_image_of_mem g₀ (z.2 k)⟩
      invFun := fun w ↦ ⟨h₀ w.1, fun k ↦ hiter_h₀ w.1 w.2 k ▸ hh₀_maps (w.2 k)⟩
      left_inv := fun z ↦
        Subtype.ext (hleft (hpl.subset_codomain (filledJuliaSetOn_subset f U' z.2)))
      right_inv := fun w ↦ Subtype.ext (hright (hW'_sub_ball (filledJuliaSetOn_subset f1 W' w.2)))
      continuous_toFun := Continuous.subtype_mk
        ((hgd.continuousOn.mono ((filledJuliaSetOn_subset f U').trans
          hpl.subset_codomain)).comp_continuous continuous_subtype_val fun z ↦ z.2) _
      continuous_invFun := Continuous.subtype_mk
        ((hhd.continuousOn.mono ((filledJuliaSetOn_subset f1 W').trans
          hW'_sub_ball)).comp_continuous continuous_subtype_val fun w ↦ w.2) _ }
  refine ⟨f1, W', c1, hf1_deg2, hc1_mem, hc1_deriv, hf1_c1, φ, fun z ↦ ?_⟩
  change g₀ (f z.1) = g₀ (f (h₀ (g₀ z.1)))
  rw [hleft (hpl.subset_codomain (filledJuliaSetOn_subset f U' z.2))]

/-- Step 3: Holomorphic square-root factorization `Φ ^ 2 = f` giving a biholomorphism `W' ≃ D`. -/
private lemma exists_biholomorph_sq_eq {f : ℂ → ℂ} {W' : Set ℂ} {c₀ : ℂ}
    (hf : IsPolynomialLikeDegTwo f W' (ball 0 1))
    (hc₀ : c₀ ∈ W') (hd₀ : deriv f c₀ = 0) (hf0 : f c₀ = 0) :
    ∃ Φ Ψ : ℂ → ℂ,
      BijOn Φ W' (ball 0 1) ∧ DifferentiableOn ℂ Φ W' ∧ DifferentiableOn ℂ Ψ (ball 0 1) ∧
      MapsTo Ψ (ball 0 1) W' ∧ LeftInvOn Ψ Φ W' ∧ RightInvOn Ψ Φ (ball 0 1) ∧
      ∀ z ∈ W', Φ z ^ 2 = f z := by
  have hpl := hf.isPolynomialLike
  have hf_ne_zero : ∀ z ∈ W', z ≠ c₀ → f z ≠ 0 := fun z hz hne hfz ↦ by
    have hmem : z ∈ W' ∩ f ⁻¹' {f c₀} := ⟨hz, by simp [hfz, hf0]⟩
    rw [hf.fiber_eq_singleton hc₀ hd₀, mem_singleton_iff] at hmem
    exact hne hmem
  have hfa : AnalyticAt ℂ f c₀ := hpl.differentiableOn.analyticAt (hpl.isOpen_domain.mem_nhds hc₀)
  have hord_ne_top : analyticOrderAt f c₀ ≠ ⊤ := by
    rw [ne_eq, analyticOrderAt_eq_top]
    intro hev
    obtain ⟨ε, hε, hball⟩ :=
      Metric.eventually_nhds_iff.mp (hev.and (hpl.isOpen_domain.mem_nhds hc₀))
    have hpt := hball (y := c₀ + (ε / 2 : ℝ)) (by
      rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]; linarith)
    have hne : c₀ + (ε / 2 : ℝ) ≠ c₀ := fun heq ↦ by
      have : ε / 2 = 0 := Complex.ofReal_eq_zero.mp (by linear_combination heq)
      linarith
    exact hf_ne_zero _ hpt.2 hne hpt.1
  set n : ℕ := analyticOrderNatAt f c₀
  obtain ⟨u_loc, hu_loc_an, hu_loc_ne, hev_fac⟩ := hfa.analyticOrderAt_ne_top.mp hord_ne_top
  have hn_ge_two : 2 ≤ n := by
    by_contra hlt
    rcases (by omega : n = 0 ∨ n = 1) with h0 | h1
    · have := hev_fac.self_of_nhds
      simp only [show analyticOrderNatAt f c₀ = 0 from h0, pow_zero, one_smul] at this
      exact hu_loc_ne (this.symm.trans hf0)
    · have hhd : HasDerivAt f (u_loc c₀) c₀ := by
        have hmul := ((hasDerivAt_id c₀).sub_const c₀).mul hu_loc_an.differentiableAt.hasDerivAt
        simp only [id_eq, one_mul, sub_self, zero_mul, add_zero] at hmul
        exact hmul.congr_of_eventuallyEq (by
          filter_upwards [hev_fac] with z hz
          simpa [show analyticOrderNatAt f c₀ = 1 from h1, smul_eq_mul] using hz)
      exact hu_loc_ne (hhd.deriv.symm.trans hd₀)
  let u : ℂ → ℂ := fun z ↦ if z = c₀ then u_loc c₀ else f z / (z - c₀) ^ n
  have hu_eq_loc : u =ᶠ[𝓝 c₀] u_loc := by
    filter_upwards [hev_fac] with z hz
    by_cases hzc : z = c₀
    · subst hzc; simp [u]
    · simp only [u, hzc, ↓reduceIte]
      rw [hz, smul_eq_mul, mul_div_cancel_left₀ _ (pow_ne_zero n (sub_ne_zero.mpr hzc))]
  have hu_diff : DifferentiableOn ℂ u W' := fun z hz ↦ by
    by_cases hzc : z = c₀
    · subst hzc
      exact (hu_loc_an.differentiableAt.congr_of_eventuallyEq hu_eq_loc).differentiableWithinAt
    · have hdiv : DifferentiableAt ℂ (fun w ↦ f w / (w - c₀) ^ n) z :=
        (hpl.differentiableOn.differentiableAt (hpl.isOpen_domain.mem_nhds hz)).div
          ((differentiableAt_id.sub_const c₀).pow n) (pow_ne_zero n (sub_ne_zero.mpr hzc))
      exact (hdiv.congr_of_eventuallyEq (by
        filter_upwards [isOpen_ne.mem_nhds hzc] with w hw; simp [u, hw])).differentiableWithinAt
  have hu_ne : 0 ∉ u '' W' := by
    rintro ⟨z, hz, huz⟩
    by_cases hzc : z = c₀
    · subst hzc; exact hu_loc_ne (by simpa [u] using huz)
    · simp only [u, hzc, ↓reduceIte, div_eq_zero_iff] at huz
      exact huz.elim (hf_ne_zero z hz hzc) (pow_ne_zero n (sub_ne_zero.mpr hzc))
  obtain ⟨v, hvd, hvpow⟩ :=
    TauCeti.exists_differentiableOn_pow_eq hpl.isSimplyConnected_domain hpl.isOpen_domain
      hu_diff hu_ne (by omega : n ≠ 0)
  let Φ : ℂ → ℂ := fun z ↦ (z - c₀) * v z
  have hΦd : DifferentiableOn ℂ Φ W' :=
    (differentiable_id.sub_const c₀).differentiableOn.mul hvd
  have hΦpow : ∀ z ∈ W', Φ z ^ n = f z := fun z hz ↦ by
    simp only [Φ, mul_pow, hvpow hz]
    by_cases hzc : z = c₀
    · subst hzc; rw [sub_self, zero_pow (by omega), zero_mul, hf0]
    · simp only [u, hzc, ↓reduceIte]
      exact mul_div_cancel₀ _ (pow_ne_zero n (sub_ne_zero.mpr hzc))
  have hΦ_maps : MapsTo Φ W' (ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    have hlt : ‖Φ z‖ ^ n < 1 := by
      rw [← norm_pow, hΦpow z hz]; exact mem_ball_zero_iff.mp (hpl.mapsTo hz)
    by_contra hge
    push Not at hge
    linarith [one_le_pow₀ (n := n) hge]
  have hΦ_open : IsOpen (Φ '' W') := by
    have hconn : IsPreconnected W' :=
      hpl.isSimplyConnected_domain.isPathConnected.isConnected.isPreconnected
    rcases (hΦd.analyticOnNhd hpl.isOpen_domain).is_constant_or_isOpen hconn with ⟨a, ha⟩ | hopen
    · exfalso
      have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
      rw [← hpl.image_eq] at hhalf
      obtain ⟨z₁, hz₁, hfz₁⟩ := hhalf
      have ha0 : a = 0 := (ha c₀ hc₀).symm.trans (by simp [Φ])
      have hfz1_0 : f z₁ = 0 := by rw [← hΦpow z₁ hz₁, ha z₁ hz₁, ha0, zero_pow (by omega)]
      rw [hfz1_0] at hfz₁; norm_num at hfz₁
    · exact hopen W' Subset.rfl hpl.isOpen_domain
  have hΦ_closed : closure (Φ '' W') ∩ ball 0 1 ⊆ Φ '' W' := by
    rintro w ⟨hwcl, hwball⟩
    rw [mem_ball_zero_iff] at hwball
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hwcl
    choose z hzW' hzΦ using hseq_mem
    set ρ : ℝ := (‖w‖ + 1) / 2
    have hρ_gt : ‖w‖ < ρ := by dsimp [ρ]; linarith
    have hev_norm : ∀ᶠ k in atTop, ‖Φ (z k)‖ ≤ ρ := by
      filter_upwards [hseq_lim.norm.eventually (gt_mem_nhds hρ_gt)] with k hk
      rw [← hzΦ k] at hk; exact hk.le
    have hρn_lt : ρ ^ n < 1 :=
      pow_lt_one₀ (lt_of_le_of_lt (norm_nonneg w) hρ_gt).le (by dsimp [ρ]; linarith) (by omega)
    have hK_cpt : IsCompact (W' ∩ f ⁻¹' closedBall 0 (ρ ^ n)) :=
      hpl.isCompact_inter_preimage (isCompact_closedBall 0 (ρ ^ n)) (closedBall_subset_ball hρn_lt)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev_norm
    have hshift_mem : ∀ k : ℕ, z (k + N) ∈ W' ∩ f ⁻¹' closedBall 0 (ρ ^ n) := fun k ↦
      ⟨hzW' (k + N), by
        rw [mem_preimage, mem_closedBall_zero_iff, ← hΦpow _ (hzW' (k + N)), norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hN (k + N) (Nat.le_add_left N k)) n⟩
    obtain ⟨z₀, hz₀K, sub, hsub_mono, hsub_lim⟩ := hK_cpt.tendsto_subseq hshift_mem
    have hΦ_lim1 : Tendsto (fun k ↦ Φ (z (sub k + N))) atTop (𝓝 (Φ z₀)) :=
      (hΦd.continuousOn.continuousAt (hpl.isOpen_domain.mem_nhds hz₀K.1)).tendsto.comp hsub_lim
    have hΦ_lim2 : Tendsto (fun k ↦ Φ (z (sub k + N))) atTop (𝓝 w) := by
      rw [show (fun k ↦ Φ (z (sub k + N))) = fun k ↦ seq (sub k + N) from funext fun k ↦ hzΦ _]
      exact hseq_lim.comp ((tendsto_add_atTop_nat N).comp hsub_mono.tendsto_atTop)
    exact ⟨z₀, hz₀K.1, tendsto_nhds_unique hΦ_lim1 hΦ_lim2⟩
  have hΦ_img : Φ '' W' = ball 0 1 := by
    refine Subset.antisymm hΦ_maps.image_subset ?_
    have hclopen : IsClopen ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹' (Φ '' W')) :=
      ⟨isClosed_induced_iff.mpr ⟨closure (Φ '' W'), isClosed_closure, by
        ext ⟨w, hw⟩; exact ⟨fun h ↦ hΦ_closed ⟨h, hw⟩, fun h ↦ subset_closure h⟩⟩,
       hΦ_open.preimage continuous_subtype_val⟩
    have hne : ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹' (Φ '' W')).Nonempty :=
      ⟨⟨0, mem_ball_self zero_lt_one⟩, ⟨c₀, hc₀, by simp [Φ]⟩⟩
    let _ : PreconnectedSpace (ball (0 : ℂ) 1) :=
      isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : ℂ) 1).isPreconnected
    have huniv := (isClopen_iff.mp hclopen).resolve_left hne.ne_empty
    intro w hw
    have : (⟨w, hw⟩ : ball (0 : ℂ) 1) ∈ univ := mem_univ _
    rwa [← huniv] at this
  have hn_eq_two : n = 2 := by
    have hn_le : n ≤ 2 := by
      set w₀ : ℂ := (1 / 2 : ℂ) ^ n
      have hw₀_ball : w₀ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
      have hw₀_ne : w₀ ≠ f c₀ := by rw [hf0]; exact pow_ne_zero n (by norm_num)
      let ζ : Fin n → ℂ := fun k ↦
        (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))
      have hζ_mem : ∀ k : Fin n, ζ k ∈ ball (0 : ℂ) 1 := fun k ↦ by
        rw [mem_ball_zero_iff, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num,
          show 2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ) =
            ((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        norm_num
      have hζ_pow : ∀ k : Fin n, (ζ k) ^ n = w₀ := fun k ↦ by
        have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp [ζ, w₀]
        rw [mul_pow, ← Complex.exp_nat_mul,
          show (n : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) =
            (k : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hn_ne],
          Complex.exp_nat_mul_two_pi_mul_I, mul_one]
      have hζ_inj : Function.Injective ζ := fun j k hjk ↦ by
        have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp
          (mul_left_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0) hjk)
        have hdiv : ((j : ℂ) - (k : ℂ)) / (n : ℂ) = (m : ℂ) :=
          mul_left_cancel₀ hpiI (by linear_combination hm)
        have hint : (j : ℤ) - (k : ℤ) = m * (n : ℤ) := by
          exact_mod_cast (show (j : ℂ) - (k : ℂ) = (m : ℂ) * (n : ℂ) by
            rw [← hdiv, div_mul_cancel₀ _ hn_ne])
        have hlt_j : (j : ℤ) < n := Int.ofNat_lt.mpr j.2
        have hlt_k : (k : ℤ) < n := Int.ofNat_lt.mpr k.2
        have hm0 : m = 0 := by_contra fun hm_ne ↦ by
          rcases lt_or_gt_of_ne hm_ne with hlt | hgt <;>
            nlinarith [Int.natCast_nonneg j.1, Int.natCast_nonneg k.1]
        rw [hm0, zero_mul] at hint
        exact Fin.ext (Int.ofNat_inj.mp (sub_eq_zero.mp hint))
      have hlift : ∀ k : Fin n, ∃ z ∈ W', Φ z = ζ k := fun k ↦ by
        rw [← mem_image, hΦ_img]; exact hζ_mem k
      choose z hzW' hzΦ using hlift
      have hz_inj : Function.Injective z := fun j k hjk ↦
        hζ_inj ((hzΦ j).symm.trans ((congrArg Φ hjk).trans (hzΦ k)))
      have hrange_sub : range z ⊆ W' ∩ f ⁻¹' {w₀} := by
        rintro _ ⟨k, rfl⟩
        exact ⟨hzW' k, by rw [mem_preimage, mem_singleton_iff, ← hΦpow _ (hzW' k), hzΦ k, hζ_pow]⟩
      have hcard2 : (W' ∩ f ⁻¹' {w₀}).ncard = 2 := hf.ncard_fiber_eq_two hw₀_ball hc₀ hd₀ hw₀_ne
      have hle := Set.ncard_le_ncard hrange_sub (Set.finite_of_ncard_pos (by omega))
      rwa [Set.ncard_range_of_injective hz_inj, Nat.card_fin, hcard2] at hle
    omega
  have hΦsq : ∀ z ∈ W', Φ z ^ 2 = f z := fun z hz ↦ by simpa [hn_eq_two] using hΦpow z hz
  have hΦ_inj : InjOn Φ W' := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    by_cases h0 : Φ z₁ = 0
    · have hz1_c : z₁ = c₀ := by_contra fun hne ↦
        hf_ne_zero z₁ hz₁ hne (by rw [← hΦsq z₁ hz₁, h0]; norm_num)
      have hz2_c : z₂ = c₀ := by_contra fun hne ↦
        hf_ne_zero z₂ hz₂ hne (by rw [← hΦsq z₂ hz₂, ← heq, h0]; norm_num)
      exact hz1_c.trans hz2_c.symm
    · by_contra hne12
      have hneg_mem : -Φ z₁ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_neg]; exact mem_ball_zero_iff.mp (hΦ_maps hz₁)
      obtain ⟨z₃, hz₃, hΦz₃⟩ := hΦ_img ▸ hneg_mem
      have hne31 : z₃ ≠ z₁ := fun h ↦ h0 (by
        have : Φ z₁ = -Φ z₁ := h ▸ hΦz₃; linear_combination this / 2)
      have hne32 : z₃ ≠ z₂ := fun h ↦ h0 (by
        have : -Φ z₁ = Φ z₁ := by rw [← hΦz₃, h, heq]
        linear_combination -this / 2)
      set w : ℂ := Φ z₁ ^ 2
      have hw_ball : w ∈ ball (0 : ℂ) 1 := by
        rw [show w = f z₁ from hΦsq z₁ hz₁]; exact hpl.mapsTo hz₁
      have hsub3 : ({z₁, z₂, z₃} : Set ℂ) ⊆ W' ∩ f ⁻¹' {w} := by
        rintro u (hu | hu | hu)
        · rw [hu]; exact ⟨hz₁, by simp [w, hΦsq z₁ hz₁]⟩
        · rw [hu]; exact ⟨hz₂, by simp [w, ← hΦsq z₂ hz₂, heq]⟩
        · rw [hu]; exact ⟨hz₃, by simp [w, ← hΦsq z₃ hz₃, hΦz₃]⟩
      have hcard2 : (W' ∩ f ⁻¹' {w}).ncard = 2 :=
        hf.ncard_fiber_eq_two hw_ball hc₀ hd₀ (by rw [hf0]; exact pow_ne_zero 2 h0)
      have hle := Set.ncard_le_ncard hsub3 (Set.finite_of_ncard_pos (by omega))
      have hcard3 : ({z₁, z₂, z₃} : Set ℂ).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [hne12, hne31.symm]), Set.ncard_pair hne32.symm]
      omega
  have hΦbij : BijOn Φ W' (ball 0 1) := ⟨hΦ_maps, hΦ_inj, hΦ_img.symm.subset⟩
  have hΨd : DifferentiableOn ℂ (Function.invFunOn Φ W') (ball 0 1) := by
    have h := DifferentiableOn.invFunOn hΦd hpl.isOpen_domain hΦ_inj; rwa [hΦ_img] at h
  exact ⟨Φ, Function.invFunOn Φ W', hΦbij, hΦd, hΨd, hΦbij.surjOn.mapsTo_invFunOn,
    hΦ_inj.leftInvOn_invFunOn, hΦbij.surjOn.rightInvOn_invFunOn, hΦsq⟩

/-- Step 4: Shrinking `(W', ball 0 1)` to analytic Jordan domains `(V', ball 0 r)`. -/
private lemma shrink_to_jordan_domains {f : ℂ → ℂ} {W' : Set ℂ} {c₀ : ℂ}
    (hf : IsPolynomialLikeDegTwo f W' (ball 0 1))
    (hc₀ : c₀ ∈ W') (hd₀ : deriv f c₀ = 0) (hf0 : f c₀ = 0) :
    ∃ (r₀ r : ℝ) (V' : Set ℂ) (Φ'₀ : ℂ → ℂ),
      0 < r₀ ∧ r₀ < r ∧ r < 1 ∧
      closure W' ⊆ ball 0 r₀ ∧
      V' ⊆ W' ∧
      IsPolynomialLikeDegTwo f V' (ball 0 r) ∧
      c₀ ∈ V' ∧
      filledJuliaSetOn f V' = filledJuliaSetOn f W' ∧
      ContinuousOn Φ'₀ (closedBall 0 1) ∧
      InjOn Φ'₀ (closedBall 0 1) ∧
      Φ'₀ '' ball 0 1 = V' ∧
      Φ'₀ '' closedBall 0 1 = closure V' := by
  have hpl := hf.isPolynomialLike
  obtain ⟨Φ, Ψ, hΦbij, hΦd, hΨd, hΨ_maps, hleft, hright, hΦsq⟩ :=
    exists_biholomorph_sq_eq hf hc₀ hd₀ hf0
  obtain ⟨zM, hzM, hmax⟩ := hpl.isBounded_domain.isCompact_closure.exists_isMaxOn
    ⟨c₀, subset_closure hc₀⟩ continuous_norm.continuousOn
  have hM_lt : ‖zM‖ < 1 := mem_ball_zero_iff.mp (hpl.closure_subset hzM)
  set r₀ : ℝ := (‖zM‖ + 1) / 2
  set r : ℝ := (r₀ + 1) / 2
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith [norm_nonneg zM]
  have hr₀_lt_r : r₀ < r := by dsimp [r₀, r]; linarith
  have hr_lt_one : r < 1 := by dsimp [r₀, r]; linarith
  have hr_pos : 0 < r := hr₀_pos.trans hr₀_lt_r
  have hsqr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  have hsqr_lt_one : Real.sqrt r < 1 := by rw [Real.sqrt_lt' zero_lt_one]; linarith
  have hcl_sub_r₀ : closure W' ⊆ ball 0 r₀ := fun z hz ↦ by
    rw [mem_ball_zero_iff]; have hzm := hmax hz; dsimp [r₀] at hzm ⊢; linarith
  set V' : Set ℂ := Ψ '' ball 0 (Real.sqrt r)
  have hV'_sub_W' : V' ⊆ W' := by
    rintro _ ⟨w, hw, rfl⟩; exact hΨ_maps (ball_subset_ball hsqr_lt_one.le hw)
  have hV'_eq : V' = W' ∩ f ⁻¹' ball 0 r := by
    ext z
    refine ⟨?_, fun ⟨hzW', hfz⟩ ↦ ⟨Φ z, ?_, hleft hzW'⟩⟩
    · rintro ⟨w, hw, rfl⟩
      have hw1 : w ∈ ball (0 : ℂ) 1 := ball_subset_ball hsqr_lt_one.le hw
      have hzW' : Ψ w ∈ W' := hΨ_maps hw1
      refine ⟨hzW', ?_⟩
      rw [mem_preimage, mem_ball_zero_iff, ← hΦsq _ hzW', hright hw1, norm_pow]
      rw [mem_ball_zero_iff] at hw
      have hsq : ‖w‖ ^ 2 < Real.sqrt r ^ 2 := sq_lt_sq' (by linarith [norm_nonneg w]) hw
      rwa [Real.sq_sqrt hr_pos.le] at hsq
    · rw [mem_ball_zero_iff]
      rw [mem_preimage, mem_ball_zero_iff, ← hΦsq z hzW', norm_pow] at hfz
      have hlt : ‖Φ z‖ ^ 2 < Real.sqrt r ^ 2 := by rwa [Real.sq_sqrt hr_pos.le]
      nlinarith [norm_nonneg (Φ z), hsqr_pos]
  have hc₀_V' : c₀ ∈ V' := by rw [hV'_eq]; exact ⟨hc₀, by simp [hf0, hr_pos]⟩
  have hV'_open : IsOpen V' := by
    rw [hV'_eq]
    exact hpl.differentiableOn.continuousOn.isOpen_inter_preimage hpl.isOpen_domain isOpen_ball
  have hV'_sc : IsSimplyConnected V' := by
    have hΨ_bij : BijOn Ψ (ball 0 (Real.sqrt r)) V' :=
      ⟨mapsTo_image Ψ _, hright.injOn.mono (ball_subset_ball hsqr_lt_one.le), surjOn_image Ψ _⟩
    have hhomeo_V' : (ball (0 : ℂ) (Real.sqrt r) : Type) ≃ₜ (V' : Type) :=
      (hΨd.mono (ball_subset_ball hsqr_lt_one.le)).toHomeomorphOfBijOn isOpen_ball hΨ_bij
    let _ : SimplyConnectedSpace (ball (0 : ℂ) (Real.sqrt r)) :=
      isSimplyConnected_ball_complex 0 hsqr_pos
    exact hhomeo_V'.symm.toHomotopyEquiv.simplyConnectedSpace
  have hf_img : f '' V' = ball 0 r := by
    ext w
    refine ⟨by rintro ⟨z, hz, rfl⟩; exact (hV'_eq ▸ hz).2, fun hw ↦ ?_⟩
    have hw1 : w ∈ ball (0 : ℂ) 1 := ball_subset_ball hr_lt_one.le hw
    rw [← hpl.image_eq] at hw1
    obtain ⟨z, hzW', rfl⟩ := hw1
    exact ⟨z, hV'_eq.symm ▸ ⟨hzW', hw⟩, rfl⟩
  have hf_prop : ∀ K : Set ℂ, IsCompact K → K ⊆ ball 0 r → IsCompact (V' ∩ f ⁻¹' K) := by
    intro K hK hKr
    have heq : V' ∩ f ⁻¹' K = W' ∩ f ⁻¹' K := by
      ext z; rw [hV'_eq]
      exact ⟨fun ⟨⟨hzW', _⟩, hfzK⟩ ↦ ⟨hzW', hfzK⟩, fun ⟨hzW', hfzK⟩ ↦ ⟨⟨hzW', hKr hfzK⟩, hfzK⟩⟩
    rw [heq]
    exact hpl.isCompact_inter_preimage hK (hKr.trans (ball_subset_ball hr_lt_one.le))
  have hf_pl : IsPolynomialLike f V' (ball 0 r) :=
    ⟨⟨hV'_open, isOpen_ball⟩, ⟨hpl.isBounded_domain.subset hV'_sub_W', isBounded_ball⟩,
      ⟨hV'_sc, isSimplyConnected_ball_complex 0 hr_pos⟩,
      (closure_mono hV'_sub_W').trans (hcl_sub_r₀.trans (ball_subset_ball hr₀_lt_r.le)),
      hpl.differentiableOn.mono hV'_sub_W', hf_img, hf_prop⟩
  have hcrit : ∃! c : ℂ, c ∈ V' ∧ deriv f c = 0 :=
    ⟨c₀, ⟨hc₀_V', hd₀⟩, fun c ⟨hcV', hdc⟩ ↦
      hf.existsUnique_criticalPt.unique ⟨hV'_sub_W' hcV', hdc⟩ ⟨hc₀, hd₀⟩⟩
  have hf_deg2 : IsPolynomialLikeDegTwo f V' (ball 0 r) := by
    refine ⟨hf_pl, hcrit, fun w hw c hcV' hdc ↦ ?_⟩
    have hc_eq : c = c₀ := hcrit.unique ⟨hcV', hdc⟩ ⟨hc₀_V', hd₀⟩
    subst c
    have hfib : V' ∩ f ⁻¹' {w} = W' ∩ f ⁻¹' {w} := by
      ext z; rw [hV'_eq]
      exact ⟨fun ⟨⟨hzW', _⟩, hfz⟩ ↦ ⟨hzW', hfz⟩, fun ⟨hzW', hfz⟩ ↦
        ⟨⟨hzW', by rw [mem_preimage]; rw [mem_preimage, mem_singleton_iff] at hfz; rwa [hfz]⟩, hfz⟩⟩
    rw [hfib]
    exact ⟨fun hwf ↦ hwf ▸ hf.fiber_eq_singleton hc₀ hd₀,
      fun hne ↦ hf.ncard_fiber_eq_two (ball_subset_ball hr_lt_one.le hw) hc₀ hd₀ hne⟩
  have hK_eq : filledJuliaSetOn f V' = filledJuliaSetOn f W' :=
    Subset.antisymm (filledJuliaSetOn_subset_of_subset f hV'_sub_W') fun z hz k ↦ by
      rw [hV'_eq]
      refine ⟨hz k, (subset_closure.trans (hcl_sub_r₀.trans (ball_subset_ball hr₀_lt_r.le))) ?_⟩
      simpa only [Function.iterate_succ_apply'] using hz (k + 1)
  let Φ'₀ : ℂ → ℂ := fun z ↦ Ψ (0 + (Real.sqrt r : ℂ) * z)
  have haff := affine_image_ball_closedBall (0 : ℂ) (Real.sqrt r : ℂ)
    (Complex.ofReal_ne_zero.mpr hsqr_pos.ne')
  rw [Complex.norm_real, Real.norm_of_nonneg hsqr_pos.le] at haff
  have hscale_maps : MapsTo (fun z : ℂ ↦ 0 + (Real.sqrt r : ℂ) * z) (closedBall 0 1) (ball 0 1) :=
    fun z hz ↦ (closedBall_subset_ball hsqr_lt_one) (haff.2.2 ▸ mem_image_of_mem _ hz)
  have hΦ'₀_cont : ContinuousOn Φ'₀ (closedBall 0 1) :=
    hΨd.continuousOn.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      hscale_maps
  have hΦ'₀_inj : InjOn Φ'₀ (closedBall 0 1) := fun x hx y hy hxy ↦
    haff.1 hx hy (hright.injOn (hscale_maps hx) (hscale_maps hy) hxy)
  have hΦ'₀_ball : Φ'₀ '' ball 0 1 = V' := by
    change (Ψ ∘ fun z : ℂ ↦ 0 + (Real.sqrt r : ℂ) * z) '' ball 0 1 = V'
    rw [image_comp, haff.2.1]
  have hΦ'₀_cl : Φ'₀ '' closedBall 0 1 = closure V' := by
    have hcomp : Φ'₀ '' closedBall 0 1 = Ψ '' closedBall 0 (Real.sqrt r) := by
      change (Ψ ∘ fun z : ℂ ↦ 0 + (Real.sqrt r : ℂ) * z) '' closedBall 0 1 = _
      rw [image_comp, haff.2.2]
    rw [hcomp]
    refine Subset.antisymm ?_ (closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall 0 (Real.sqrt r)).image_of_continuousOn
        (hΨd.continuousOn.mono (closedBall_subset_ball hsqr_lt_one))).isClosed)
    rw [← closure_ball (0 : ℂ) hsqr_pos.ne']
    exact (hΨd.continuousOn.mono (by
      rw [closure_ball (0 : ℂ) hsqr_pos.ne']
      exact closedBall_subset_ball hsqr_lt_one)).image_closure
  exact ⟨r₀, r, V', Φ'₀, hr₀_pos, hr₀_lt_r, hr_lt_one, hcl_sub_r₀, hV'_sub_W', hf_deg2, hc₀_V',
    hK_eq, hΦ'₀_cont, hΦ'₀_inj, hΦ'₀_ball, hΦ'₀_cl⟩

/-- Step 5: Embedding a shrunk degree-2 polynomial-like map into a Mandelbrot-like family at `0`. -/
private lemma exists_mandelbrotLikeFamily_at_zero {f : ℂ → ℂ} {V' : Set ℂ} {r₀ r : ℝ} {c₀ : ℂ}
    {Φ'₀ : ℂ → ℂ} (hr₀ : 0 < r₀) (hr₀r : r₀ < r) (hr1 : r < 1)
    (hcl_V' : closure V' ⊆ ball 0 r₀) (hc₀_norm : ‖c₀‖ < 1)
    (hf : IsPolynomialLikeDegTwo f V' (ball 0 r))
    (hc₀ : c₀ ∈ V') (hd₀ : deriv f c₀ = 0) (hf0 : f c₀ = 0)
    (hΦ'₀_cont : ContinuousOn Φ'₀ (closedBall 0 1))
    (hΦ'₀_inj : InjOn Φ'₀ (closedBall 0 1))
    (hΦ'₀_ball : Φ'₀ '' ball 0 1 = V')
    (hΦ'₀_cl : Φ'₀ '' closedBall 0 1 = closure V') :
    ∃ (F : ℂ → ℂ → ℂ) (U' U : ℂ → Set ℂ) (Λ W : Set ℂ) (critPt : ℂ → ℂ) (γ : ℝ → ℂ),
      IsMandelbrotLikeFamily F U' U Λ W critPt γ ∧
      (0 : ℂ) ∈ Λ ∧ F 0 = f ∧ U' 0 = V' := by
  have hr_pos : 0 < r := hr₀.trans hr₀r
  let p : ℂ → ℂ := fun lam ↦ 3 * lam ^ 2 + (c₀ / 3 - 9) * lam
  set A : ℝ := 26 / r + max 0 (Real.log (126 / r)) + 1
  have hA_gt_log : Real.log (126 / r) < A := by
    have : (0 : ℝ) < 26 / r := by positivity
    dsimp [A]; linarith [le_max_right (0 : ℝ) (Real.log (126 / r))]
  have hexpA : 126 < Real.exp A * r := (div_lt_iff₀ hr_pos).mp (by
    calc 126 / r = Real.exp (Real.log (126 / r)) := (Real.exp_log (by positivity)).symm
      _ < Real.exp A := Real.exp_lt_exp.mpr hA_gt_log)
  let F : ℂ → ℂ → ℂ := fun lam z ↦ Complex.exp ((A : ℂ) * lam) * f z + p lam
  let U' : ℂ → Set ℂ := fun _ ↦ V'
  let U : ℂ → Set ℂ := fun lam ↦ ball (p lam) (Real.exp (A * lam.re) * r)
  let Λ : Set ℂ := {lam : ℂ | r₀ + ‖p lam‖ < Real.exp (A * lam.re) * r}
  let W : Set ℂ := closedBall 3 2
  let critPt : ℂ → ℂ := fun _ ↦ c₀
  let γ : ℝ → ℂ := fun t ↦ 3 + 2 * Complex.exp (2 * Real.pi * Complex.I * t)
  have hnorm_exp : ∀ lam : ℂ, ‖Complex.exp ((A : ℂ) * lam)‖ = Real.exp (A * lam.re) := fun lam ↦ by
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hp_cont : Continuous p :=
    (continuous_const.mul (continuous_pow 2)).add (continuous_const.mul continuous_id)
  have hp_diff : Differentiable ℂ p :=
    ((differentiable_pow 2).const_mul 3).add (differentiable_id.const_mul (c₀ / 3 - 9))
  have hΛ_open : IsOpen Λ :=
    isOpen_lt (continuous_const.add hp_cont.norm)
      ((Real.continuous_exp.comp (continuous_const.mul Complex.continuous_re)).mul continuous_const)
  have h0_mem : (0 : ℂ) ∈ Λ := by
    change r₀ + ‖p 0‖ < Real.exp (A * (0 : ℂ).re) * r; simpa [p] using hr₀r
  have hW_sub_Λ : W ⊆ Λ := fun lam hlam ↦ by
    rw [mem_closedBall, dist_eq_norm] at hlam
    have hre_ge : 1 ≤ lam.re := by
      have h1 : |lam.re - 3| ≤ 2 := by
        simpa [Complex.sub_re] using (Complex.abs_re_le_norm (lam - 3)).trans hlam
      linarith [(abs_le.mp h1).1]
    have hnorm_le : ‖lam‖ ≤ 5 := by
      have := norm_add_le (lam - 3) 3
      rw [sub_add_cancel, show ‖(3 : ℂ)‖ = 3 by norm_num] at this; linarith
    have hp_le : ‖p lam‖ < 125 := by
      have h1 : ‖p lam‖ ≤ 3 * ‖lam‖ ^ 2 + (‖c₀‖ / 3 + 9) * ‖lam‖ := by
        calc ‖3 * lam ^ 2 + (c₀ / 3 - 9) * lam‖
            ≤ ‖3 * lam ^ 2‖ + ‖(c₀ / 3 - 9) * lam‖ := norm_add_le _ _
          _ = 3 * ‖lam‖ ^ 2 + ‖c₀ / 3 - 9‖ * ‖lam‖ := by
              rw [norm_mul, norm_mul, norm_pow, show ‖(3 : ℂ)‖ = 3 by norm_num]
          _ ≤ 3 * ‖lam‖ ^ 2 + (‖c₀‖ / 3 + 9) * ‖lam‖ := by
              gcongr
              calc ‖c₀ / 3 - 9‖ ≤ ‖c₀ / 3‖ + ‖(9 : ℂ)‖ := norm_sub_le _ _
                _ = ‖c₀‖ / 3 + 9 := by
                    rw [norm_div, show ‖(3 : ℂ)‖ = 3 by norm_num, show ‖(9 : ℂ)‖ = 9 by norm_num]
      nlinarith [norm_nonneg lam]
    have hA_pos : 0 < A := by
      have : (0 : ℝ) < 26 / r := by positivity
      linarith [le_max_left (0 : ℝ) (Real.log (126 / r))]
    have hexp_le : Real.exp A * r ≤ Real.exp (A * lam.re) * r := by gcongr; nlinarith
    change r₀ + ‖p lam‖ < Real.exp (A * lam.re) * r
    linarith
  have hW_int : interior W = ball 3 2 := interior_closedBall 3 (by norm_num)
  have hW_fr : frontier W = sphere 3 2 := frontier_closedBall 3 (by norm_num)
  have hpart1 : IsOpen Λ ∧ IsCompact W ∧ W ⊆ Λ ∧ W = closure (interior W) ∧
      TauCeti.IsJordanDomain (interior W) :=
    ⟨hΛ_open, isCompact_closedBall 3 2, hW_sub_Λ, by rw [hW_int, closure_ball 3 (by norm_num)],
      by rw [hW_int]; exact TauCeti.isJordanDomain_ball 3 (by norm_num)⟩
  have hpart2 : TauCeti.IsPiecewiseC1On γ 0 1 ∧ γ 0 = γ 1 ∧ γ '' Icc 0 1 = frontier W ∧
      (∀ lam ∈ interior W, TauCeti.Contour.windingNumber γ 0 1 lam = 1) ∧
      (∀ lam ∉ W, TauCeti.Contour.windingNumber γ 0 1 lam = 0) :=
    circle_boundary_winding (3 : ℂ) (R := 2) (by norm_num)
  have hpl_f := hf.isPolynomialLike
  have hpart3 : (∀ lam ∈ Λ, IsPolynomialLikeDegTwo (F lam) (U' lam) (U lam)) ∧
      (∀ lam ∈ Λ, critPt lam ∈ U' lam ∧ deriv (F lam) (critPt lam) = 0) ∧
      DifferentiableOn ℂ critPt Λ := by
    have hderiv_F : ∀ lam z, deriv (F lam) z = Complex.exp ((A : ℂ) * lam) * deriv f z :=
      fun lam z ↦ by
        change deriv (fun w ↦ Complex.exp ((A : ℂ) * lam) * f w + p lam) z = _
        rw [deriv_add_const, deriv_const_mul_field]
    refine ⟨fun lam hlam ↦ ?_, fun _ _ ↦ ⟨hc₀, by rw [hderiv_F, hd₀, mul_zero]⟩,
      differentiableOn_const c₀⟩
    set α : ℂ := Complex.exp ((A : ℂ) * lam)
    have hα_ne : α ≠ 0 := Complex.exp_ne_zero _
    have hα_norm : ‖α‖ = Real.exp (A * lam.re) := hnorm_exp lam
    have hrad_pos : 0 < Real.exp (A * lam.re) * r := by positivity
    have hcl_sub : closure V' ⊆ U lam := fun z hz ↦ by
      rw [mem_ball, dist_eq_norm]
      have hz_lt : ‖z‖ < r₀ := mem_ball_zero_iff.mp (hcl_V' hz)
      have hΛm : r₀ + ‖p lam‖ < Real.exp (A * lam.re) * r := hlam
      linarith [norm_sub_le z (p lam)]
    have himg : F lam '' V' = U lam := by
      ext w
      simp only [mem_image, F, U, mem_ball, dist_eq_norm]
      refine ⟨?_, fun hw ↦ ?_⟩
      · rintro ⟨z, hz, rfl⟩
        rw [add_sub_cancel_right, norm_mul, hα_norm]
        have hfz : ‖f z‖ < r := mem_ball_zero_iff.mp (hpl_f.mapsTo hz)
        nlinarith [Real.exp_pos (A * lam.re)]
      · have hdiv : (w - p lam) / α ∈ ball (0 : ℂ) r := by
          rwa [mem_ball_zero_iff, norm_div, hα_norm, div_lt_iff₀ (Real.exp_pos _), mul_comm]
        rw [← hpl_f.image_eq] at hdiv
        obtain ⟨z, hz, hfz⟩ := hdiv
        exact ⟨z, hz, by rw [hfz, mul_div_cancel₀ _ hα_ne, sub_add_cancel]⟩
    have hprop : ∀ K : Set ℂ, IsCompact K → K ⊆ U lam → IsCompact (V' ∩ F lam ⁻¹' K) := by
      intro K hK hKU
      let invT : ℂ → ℂ := fun w ↦ (w - p lam) / α
      have hK'_sub : invT '' K ⊆ ball 0 r := by
        rintro _ ⟨w, hwK, rfl⟩
        have hwU : ‖w - p lam‖ < Real.exp (A * lam.re) * r := by
          simpa [U, mem_ball, dist_eq_norm] using hKU hwK
        rw [mem_ball_zero_iff, norm_div, hα_norm, div_lt_iff₀ (Real.exp_pos _), mul_comm]; exact hwU
      have heq : V' ∩ F lam ⁻¹' K = V' ∩ f ⁻¹' (invT '' K) := by
        ext z; simp only [mem_inter_iff, mem_preimage, mem_image, F, invT]
        exact and_congr_right fun _ ↦
          ⟨fun h ↦ ⟨α * f z + p lam, h, by rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hα_ne]⟩,
           fun ⟨w, hwK, hw⟩ ↦ by
            have : α * f z + p lam = w := by
              simpa [mul_div_cancel₀ _ hα_ne] using (congrArg (fun u ↦ α * u + p lam) hw).symm
            rwa [this]⟩
      rw [heq]
      exact hpl_f.isCompact_inter_preimage
        (hK.image ((continuous_id.sub continuous_const).div_const α)) hK'_sub
    have hF_pl : IsPolynomialLike (F lam) V' (U lam) :=
      ⟨⟨hpl_f.isOpen_domain, isOpen_ball⟩, ⟨hpl_f.isBounded_domain, isBounded_ball⟩,
        ⟨hpl_f.isSimplyConnected_domain, isSimplyConnected_ball_complex (p lam) hrad_pos⟩,
        hcl_sub, (hpl_f.differentiableOn.const_mul α).add_const (p lam), himg, hprop⟩
    have hcrit : ∃! c : ℂ, c ∈ V' ∧ deriv (F lam) c = 0 :=
      ⟨c₀, ⟨hc₀, by rw [hderiv_F, hd₀, mul_zero]⟩, fun c ⟨hcV', hdc⟩ ↦ by
        rw [hderiv_F, mul_eq_zero] at hdc
        exact hf.existsUnique_criticalPt.unique ⟨hcV', hdc.resolve_left hα_ne⟩ ⟨hc₀, hd₀⟩⟩
    refine ⟨hF_pl, hcrit, fun w hw c hcV' hdc ↦ ?_⟩
    rcases (hcrit.unique ⟨hcV', hdc⟩ ⟨hc₀, by rw [hderiv_F, hd₀, mul_zero]⟩).symm with rfl
    set w' : ℂ := (w - p lam) / α
    have hw'_ball : w' ∈ ball (0 : ℂ) r := by
      have hwU : ‖w - p lam‖ < Real.exp (A * lam.re) * r := by
        simpa [U, mem_ball, dist_eq_norm] using hw
      rw [mem_ball_zero_iff, norm_div, hα_norm, div_lt_iff₀ (Real.exp_pos _), mul_comm]; exact hwU
    have hfib : V' ∩ F lam ⁻¹' {w} = V' ∩ f ⁻¹' {w'} := by
      ext z; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, F, w']
      exact and_congr_right fun _ ↦
        ⟨fun h ↦ by rw [← h, add_sub_cancel_right, mul_div_cancel_left₀ _ hα_ne],
         fun h ↦ by rw [h, mul_div_cancel₀ _ hα_ne, sub_add_cancel]⟩
    rw [hfib]
    refine ⟨fun hwf ↦ ?_, fun hne ↦ ?_⟩
    · have hw'_eq : w' = f c₀ := by
        dsimp [w']; rw [hwf]; simp [F, hf0]
      rw [hw'_eq]; exact hf.fiber_eq_singleton hc₀ hd₀
    · have hw'_ne : w' ≠ f c₀ := fun h ↦ hne (by
        have h1 : w - p lam = α * f c₀ := by
          have := congrArg (α * ·) h; rwa [mul_div_cancel₀ _ hα_ne] at this
        dsimp [F]; linear_combination h1)
      exact hf.ncard_fiber_eq_two hw'_ball hc₀ hd₀ hw'_ne
  have hpart4 : IsOpen {q : ℂ × ℂ | q.1 ∈ Λ ∧ q.2 ∈ U' q.1} ∧
      IsOpen {q : ℂ × ℂ | q.1 ∈ Λ ∧ q.2 ∈ U q.1} ∧
      DifferentiableOn ℂ (Function.uncurry F) {q : ℂ × ℂ | q.1 ∈ Λ ∧ q.2 ∈ U' q.1} := by
    refine ⟨(hΛ_open.preimage continuous_fst).inter (hpl_f.isOpen_domain.preimage continuous_snd),
      ?_, ?_⟩
    · have hU_eq : {q : ℂ × ℂ | q.1 ∈ Λ ∧ q.2 ∈ U q.1} =
          (Prod.fst ⁻¹' Λ) ∩ {q : ℂ × ℂ | ‖q.2 - p q.1‖ < Real.exp (A * q.1.re) * r} := by
        ext q; simp [U, mem_ball, dist_eq_norm]
      rw [hU_eq]
      exact (hΛ_open.preimage continuous_fst).inter
        (isOpen_lt (continuous_snd.sub (hp_cont.comp continuous_fst)).norm
          ((Real.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_re.comp continuous_fst))).mul
            continuous_const))
    · exact (((Complex.differentiable_exp.comp
          (differentiable_fst.const_mul (A : ℂ))).differentiableOn).mul
        (hpl_f.differentiableOn.comp differentiable_snd.differentiableOn
          (fun _ (hq : _ ∈ {q : ℂ × ℂ | q.1 ∈ Λ ∧ q.2 ∈ U' q.1}) ↦ hq.2))).add
        (hp_diff.comp differentiable_fst).differentiableOn
  have hpart5 : ∃ Φ' Φ : ℂ → ℂ → ℂ,
      ContinuousOn (Function.uncurry Φ') (Λ ×ˢ closedBall 0 1) ∧
      ContinuousOn (Function.uncurry Φ) (Λ ×ˢ closedBall 0 1) ∧
      (∀ lam ∈ Λ, InjOn (Φ' lam) (closedBall 0 1) ∧
        Φ' lam '' ball 0 1 = U' lam ∧ Φ' lam '' closedBall 0 1 = closure (U' lam)) ∧
      (∀ lam ∈ Λ, InjOn (Φ lam) (closedBall 0 1) ∧
        Φ lam '' ball 0 1 = U lam ∧ Φ lam '' closedBall 0 1 = closure (U lam)) := by
    refine ⟨fun _ z ↦ Φ'₀ z, fun lam z ↦ p lam + Complex.exp ((A : ℂ) * lam) * (r : ℂ) * z,
      hΦ'₀_cont.comp continuous_snd.continuousOn (fun _ hq ↦ hq.2),
      ((hp_cont.comp continuous_fst).add
        (((Complex.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
          continuous_const).mul continuous_snd)).continuousOn,
      fun _ _ ↦ ⟨hΦ'₀_inj, hΦ'₀_ball, hΦ'₀_cl⟩, fun lam _ ↦ ?_⟩
    set s : ℂ := Complex.exp ((A : ℂ) * lam) * (r : ℂ)
    have hs_ne : s ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hr_pos.ne')
    have hs_norm : ‖s‖ = Real.exp (A * lam.re) * r := by
      rw [norm_mul, hnorm_exp, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have h := affine_image_ball_closedBall (p lam) s hs_ne
    rw [hs_norm] at h
    exact ⟨h.1, h.2.1, h.2.2.trans (closure_ball (p lam) (by positivity)).symm⟩
  have hp_fac : ∀ lam : ℂ, p lam - c₀ = 3 * (lam - 3) * (lam + c₀ / 9) := fun lam ↦ by
    dsimp [p]; ring
  have hpart6 : (∀ lam ∈ frontier W, F lam (critPt lam) ∈ U lam \ U' lam) ∧
      TauCeti.Contour.windingNumber (fun t ↦ F (γ t) (critPt (γ t)) - critPt (γ t)) 0 1 0 = 1 := by
    refine ⟨fun lam hlam ↦ ?_, ?_⟩
    · rw [hW_fr, mem_sphere_iff_norm] at hlam
      rw [show F lam (critPt lam) = p lam by simp [F, critPt, hf0]]
      refine ⟨by simp only [U, mem_ball, dist_self]; positivity, fun hpV' ↦ ?_⟩
      have hp_lt : ‖p lam‖ < 1 :=
        (mem_ball_zero_iff.mp (hcl_V' (subset_closure hpV'))).trans (hr₀r.trans hr1)
      have hlam_ge : 1 ≤ ‖lam‖ := by
        have := norm_add_le (3 - lam) lam
        rw [sub_add_cancel, norm_sub_rev, hlam, show ‖(3 : ℂ)‖ = 3 by norm_num] at this; linarith
      have hfac2 : 8 / 9 < ‖lam + c₀ / 9‖ := by
        have := norm_add_le (lam + c₀ / 9) (-(c₀ / 9))
        rw [add_neg_cancel_right, norm_neg, norm_div, show ‖(9 : ℂ)‖ = 9 by norm_num] at this
        linarith
      have hdiff_gt : 16 / 3 < ‖p lam - c₀‖ := by
        rw [hp_fac, norm_mul, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num, hlam]; linarith
      linarith [norm_sub_le (p lam) c₀]
    · rw [show (fun t : ℝ ↦ F (γ t) (critPt (γ t)) - critPt (γ t)) = fun t ↦ p (γ t) - c₀ by
        ext t; simp [F, critPt, hf0]]
      let γ₀ : ℝ → ℂ := fun t ↦ 0 + (18 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)
      let γ₁ : ℝ → ℂ := fun t ↦ p (γ t) - c₀
      have hγ₀_eq : ∀ t : ℝ, γ₀ t = 9 * (γ t - 3) := fun t ↦ by
        simp only [γ₀, γ, zero_add, add_sub_cancel_left]; ring
      have hγ₀_pw : TauCeti.IsPiecewiseC1On γ₀ 0 1 :=
        (circle_boundary_winding (0 : ℂ) (R := 18) (by norm_num)).1
      have hγ₁_pw : TauCeti.IsPiecewiseC1On γ₁ 0 1 := by
        apply TauCeti.IsPiecewiseC1On.of_contDiffOn
        have hγ_cd : ContDiff ℝ 1 γ := by
          have hγ_eq : γ = circleMap 3 2 ∘ fun t : ℝ ↦ 2 * Real.pi * t := by
            simpa [γ] using circle_reparam_eq (3 : ℂ) (2 : ℝ)
          rw [hγ_eq]
          exact (contDiff_circleMap 3 2).comp (contDiff_const.mul contDiff_id)
        exact (((hp_diff.sub_const c₀).contDiff.restrict_scalars ℝ).comp hγ_cd).contDiffOn
      have hprox : ∀ t ∈ uIcc (0 : ℝ) 1, dist (γ₁ t) (γ₀ t) < dist (γ₀ t) 0 := fun t _ ↦ by
        have hnorm_sub : ‖γ t - 3‖ = 2 := by
          simp only [γ, add_sub_cancel_left, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
          rw [show 2 * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [dist_eq_norm, dist_eq_norm, sub_zero, hγ₀_eq t]
        have hdiff : γ₁ t - 9 * (γ t - 3) = 3 * (γ t - 3) * ((γ t - 3) + c₀ / 9) := by
          dsimp [γ₁]; rw [hp_fac]; ring
        rw [hdiff, norm_mul, norm_mul, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num,
          show ‖(9 : ℂ)‖ = 9 by norm_num, hnorm_sub]
        have hsum : ‖(γ t - 3) + c₀ / 9‖ < 2 + 1 / 9 := by
          calc ‖(γ t - 3) + c₀ / 9‖ ≤ ‖γ t - 3‖ + ‖c₀ / 9‖ := norm_add_le _ _
            _ = 2 + ‖c₀‖ / 9 := by rw [hnorm_sub, norm_div, show ‖(9 : ℂ)‖ = 9 by norm_num]
            _ < 2 + 1 / 9 := by linarith
        linarith
      have hwind_eq :
          TauCeti.Contour.windingNumber γ₁ 0 1 0 = TauCeti.Contour.windingNumber γ₀ 0 1 0 :=
        hγ₀_pw.absolutelyContinuousOnInterval.windingNumber_eq_of_dist_lt_dist
          hγ₁_pw.absolutelyContinuousOnInterval
          (circle_boundary_winding (0 : ℂ) (R := 18) (by norm_num)).2.1
          (by simp only [γ₁, hpart2.2.1]) hprox
      change TauCeti.Contour.windingNumber γ₁ 0 1 0 = 1
      rw [hwind_eq]
      exact (circle_boundary_winding (0 : ℂ) (R := 18) (by norm_num)).2.2.2.1 0 (by
        rw [interior_closedBall 0 (by norm_num)]; exact mem_ball_self (by norm_num))
  exact ⟨F, U', U, Λ, W, critPt, γ, ⟨hpart1, hpart2, hpart3, hpart4, hpart5, hpart6⟩,
    h0_mem, funext fun z ↦ by simp [F, p], rfl⟩

end StraighteningReduction

/-! ### Proved Corollaries of the Unified Straightening Megatheorem -/

/-- **Douady–Hubbard Straightening Theorem in Degree 2** (Douady–Hubbard 1985, Theorem 1):
every degree-$2$ polynomial-like map $f \colon U' \to U$ is topologically conjugate on its filled
Julia set `filledJuliaSetOn f U'` to a complex quadratic map $q_c(z) = z^2 + c$ on
`(Complex.quadraticPoly c).filledJuliaSet`. -/
@[megatheorem_corollary]
theorem douadyHubbard_straightening_degTwo
    {f : ℂ → ℂ} {U' U : Set ℂ} (hf : IsPolynomialLikeDegTwo f U' U) :
    ∃ c : ℂ, ∃ φ : filledJuliaSetOn f U' ≃ₜ (Complex.quadraticPoly c).filledJuliaSet,
      ∀ z : filledJuliaSetOn f U',
        (φ ⟨f z.1, mapsTo_filledJuliaSetOn f U' z.2⟩ : ℂ) = Complex.quadraticMap c (φ z : ℂ) := by
  obtain ⟨f1, W', c1, hf1_deg2, hc1, hd1, hf1_0, φ₁, hφ₁⟩ := conj_to_unit_ball hf
  obtain ⟨r₀, r, V', Φ'₀, hr₀, hr₀r, hr1, hcl_W', hV'_sub, hf1_V', hc1_V', hK_eq,
    hΦ'₀_cont, hΦ'₀_inj, hΦ'₀_ball, hΦ'₀_cl⟩ := shrink_to_jordan_domains hf1_deg2 hc1 hd1 hf1_0
  have hcl_V' : closure V' ⊆ ball 0 r₀ := (closure_mono hV'_sub).trans hcl_W'
  have hc1_norm : ‖c1‖ < 1 :=
    (mem_ball_zero_iff.mp (hcl_W' (subset_closure hc1))).trans (hr₀r.trans hr1)
  obtain ⟨F, U'fam, Ufam, Λ, W, critPt, γ, hFam, h0Λ, hF0, hU'0⟩ :=
    exists_mandelbrotLikeFamily_at_zero hr₀ hr₀r hr1 hcl_V' hc1_norm hf1_V' hc1_V' hd1 hf1_0
      hΦ'₀_cont hΦ'₀_inj hΦ'₀_ball hΦ'₀_cl
  obtain ⟨χ, hχ_fiber, _⟩ := PaperLib.Dynamics.douadyHubbard_straightening_mandelbrotLike hFam
  obtain ⟨φ₂, hφ₂⟩ := hχ_fiber 0 h0Λ
  have hK_fam : filledJuliaSetOn (F 0) (U'fam 0) = filledJuliaSetOn f1 W' := by
    rw [hF0, hU'0, hK_eq]
  let φ : filledJuliaSetOn f U' ≃ₜ (Complex.quadraticPoly (χ 0)).filledJuliaSet :=
    (φ₁.trans (Homeomorph.setCongr hK_fam.symm)).trans φ₂
  refine ⟨χ 0, φ, fun z ↦ ?_⟩
  have hstep := hφ₂ ((Homeomorph.setCongr hK_fam.symm) (φ₁ z))
  have heq_arg : (⟨F 0 ((Homeomorph.setCongr hK_fam.symm) (φ₁ z)).1,
      mapsTo_filledJuliaSetOn (F 0) (U'fam 0)
        ((Homeomorph.setCongr hK_fam.symm) (φ₁ z)).2⟩ : filledJuliaSetOn (F 0) (U'fam 0)) =
      (Homeomorph.setCongr hK_fam.symm)
        (φ₁ ⟨f z.1, mapsTo_filledJuliaSetOn f U' z.2⟩) := by
    apply Subtype.ext
    change F 0 (φ₁ z).1 = (φ₁ ⟨f z.1, mapsTo_filledJuliaSetOn f U' z.2⟩ : ℂ)
    rw [hF0, hφ₁ z]
  simpa only [φ, Homeomorph.trans_apply, heq_arg] using hstep

/-- **Douady–Hubbard Baby Mandelbrot Straightening Theorem** (Douady–Hubbard 1985, Theorem 4 &
Ch. IV): for every Mandelbrot-like analytic family of degree $2$, the non-escaping parameter set
`nonEscapingParamSet F U' W critPt` is homeomorphic to the Mandelbrot set
`Complex.mandelbrotSet`. -/
@[megatheorem_corollary]
theorem douadyHubbard_mandelbrotLike_homeomorph
    {F : ℂ → ℂ → ℂ} {U' U : ℂ → Set ℂ} {Λ W : Set ℂ} {critPt : ℂ → ℂ} {γ : ℝ → ℂ}
    (hF : IsMandelbrotLikeFamily F U' U Λ W critPt γ) :
    Nonempty (nonEscapingParamSet F U' W critPt ≃ₜ Complex.mandelbrotSet) := by
  obtain ⟨_, _, ψ, _⟩ := PaperLib.Dynamics.douadyHubbard_straightening_mandelbrotLike hF
  exact ⟨ψ⟩

/-! ### Ergonomic `@[megatheorem_corollary]` Consequences -/

/-- Every degree-$2$ polynomial-like map has filled Julia set homeomorphic to the filled Julia set
of some complex quadratic polynomial $Q_c(X) = X^2 + c$. -/
@[megatheorem_corollary]
theorem IsPolynomialLikeDegTwo.exists_filledJulia_homeomorph
    {f : ℂ → ℂ} {U' U : Set ℂ} (hf : IsPolynomialLikeDegTwo f U' U) :
    ∃ c : ℂ, Nonempty (filledJuliaSetOn f U' ≃ₜ (Complex.quadraticPoly c).filledJuliaSet) := by
  obtain ⟨c, φ, _⟩ := douadyHubbard_straightening_degTwo hf
  exact ⟨c, ⟨φ⟩⟩

/-- In a Mandelbrot-like family, the set of parameters $\lambda \in W$ whose critical value
$F_\lambda(c(\lambda))$ never escapes $U'_\lambda$ is homeomorphic to `Complex.mandelbrotSet`. -/
@[megatheorem_corollary]
theorem IsMandelbrotLikeFamily.nonempty_homeomorph_mandelbrotSet_critVal
    {F : ℂ → ℂ → ℂ} {U' U : ℂ → Set ℂ} {Λ W : Set ℂ} {critPt : ℂ → ℂ} {γ : ℝ → ℂ}
    (hF : IsMandelbrotLikeFamily F U' U Λ W critPt γ) :
    Nonempty ({lam ∈ W | ∀ m : ℕ, (F lam)^[m] (F lam (critPt lam)) ∈ U' lam} ≃ₜ
      Complex.mandelbrotSet) := by
  have heq : nonEscapingParamSet F U' W critPt =
      {lam ∈ W | ∀ m : ℕ, (F lam)^[m] (F lam (critPt lam)) ∈ U' lam} := by
    ext lam
    by_cases hlam : lam ∈ W
    · exact mem_nonEscapingParamSet_iff_critVal (hF.critPt_mem_domain (hF.paramDisc_subset hlam))
    · simp [mem_nonEscapingParamSet_iff, hlam]
  rw [← heq]
  exact douadyHubbard_mandelbrotLike_homeomorph hF

/-- Every Mandelbrot-like analytic family contains a homeomorphic copy of `Complex.mandelbrotSet`
strictly inside $\mathrm{int}(W)$, given by its non-escaping parameter set $M(F)$. -/
@[megatheorem_corollary]
theorem IsMandelbrotLikeFamily.exists_babyMandelbrot_subset
    {F : ℂ → ℂ → ℂ} {U' U : ℂ → Set ℂ} {Λ W : Set ℂ} {critPt : ℂ → ℂ} {γ : ℝ → ℂ}
    (hF : IsMandelbrotLikeFamily F U' U Λ W critPt γ) :
    ∃ M' : Set ℂ, M' ⊆ interior W ∧ M' = nonEscapingParamSet F U' W critPt ∧
      Nonempty (M' ≃ₜ Complex.mandelbrotSet) :=
  ⟨nonEscapingParamSet F U' W critPt, hF.nonEscapingParamSet_subset_interior, rfl,
    douadyHubbard_mandelbrotLike_homeomorph hF⟩

/-! ### Unmarked Base Cases and Hypothesis-Sharpness Witnesses (under standard Lean axioms) -/

section BaseCasesAndSharpness

private lemma isPolynomialLikeDegTwo_quadraticMap_ball (lam : ℂ) {R : ℝ} (hR : 0 < R)
    (hsub : R + ‖lam‖ < R ^ 2) :
    IsPolynomialLikeDegTwo (Complex.quadraticMap lam)
      (Metric.ball 0 R) (Metric.ball lam (R ^ 2)) := by
  have hcl_sub : closure (Metric.ball (0 : ℂ) R) ⊆ Metric.ball lam (R ^ 2) := by
    rw [closure_ball 0 hR.ne']
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball, dist_eq_norm]
    linarith [norm_sub_le z lam]
  have himg : Complex.quadraticMap lam '' Metric.ball 0 R = Metric.ball lam (R ^ 2) := by
    ext w
    simp only [mem_image, mem_ball, dist_eq_norm, sub_zero]
    refine ⟨?_, fun hw ↦ ?_⟩
    · rintro ⟨z, hz, rfl⟩
      rw [Complex.quadraticMap_def, add_sub_cancel_right, norm_pow]; nlinarith [norm_nonneg z]
    · obtain ⟨z, hz_sq⟩ := IsAlgClosed.exists_pow_nat_eq (w - lam) two_pos
      refine ⟨z, ?_, by rw [Complex.quadraticMap_def, hz_sq, sub_add_cancel]⟩
      have hnsq : ‖z‖ ^ 2 < R ^ 2 := by rwa [← norm_pow, hz_sq]
      nlinarith [norm_nonneg z]
  have hprop : ∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball lam (R ^ 2) →
      IsCompact (Metric.ball 0 R ∩ Complex.quadraticMap lam ⁻¹' K) := fun K hK hKU ↦
    isCompact_inter_preimage_of_mapsTo_frontier isOpen_ball isBounded_ball
      (Complex.continuous_quadraticMap lam).continuousOn (fun z hz ↦ by
        rw [frontier_ball (0 : ℂ) hR.ne', mem_sphere_zero_iff_norm] at hz
        simp only [mem_compl_iff, mem_ball, dist_eq_norm, Complex.quadraticMap_def,
          add_sub_cancel_right, norm_pow, hz, lt_irrefl, not_false_eq_true]) hK hKU
  have hpl : IsPolynomialLike (Complex.quadraticMap lam)
      (Metric.ball 0 R) (Metric.ball lam (R ^ 2)) :=
    ⟨⟨isOpen_ball, isOpen_ball⟩, ⟨isBounded_ball, isBounded_ball⟩,
      ⟨isSimplyConnected_ball_complex 0 hR, isSimplyConnected_ball_complex lam (sq_pos_of_pos hR)⟩,
      hcl_sub, (Complex.differentiable_quadraticMap lam).differentiableOn, himg, hprop⟩
  have hcrit : ∃! c₀ : ℂ, c₀ ∈ Metric.ball (0 : ℂ) R ∧ deriv (Complex.quadraticMap lam) c₀ = 0 :=
    ⟨0, ⟨mem_ball_self hR, by simp⟩, fun c₀ ⟨_, hc₀⟩ ↦ by
      rw [Complex.deriv_quadraticMap, mul_eq_zero] at hc₀; exact hc₀.resolve_left two_ne_zero⟩
  refine ⟨hpl, hcrit, fun w hw c₀ _ hc₀d ↦ ?_⟩
  have hc₀0 : c₀ = 0 := by
    rw [Complex.deriv_quadraticMap, mul_eq_zero] at hc₀d; exact hc₀d.resolve_left two_ne_zero
  subst hc₀0
  rw [Complex.quadraticMap_zero_right]
  refine ⟨fun hwlam ↦ ?_, fun hne ↦ ?_⟩
  · subst hwlam
    ext z
    simp only [mem_inter_iff, mem_ball_zero_iff, mem_preimage, mem_singleton_iff,
      Complex.quadraticMap_def]
    exact ⟨fun ⟨_, hsq⟩ ↦ eq_zero_of_pow_eq_zero (n := 2) (by linear_combination hsq),
      fun h ↦ h ▸ ⟨by simpa using hR, by ring⟩⟩
  · obtain ⟨z, hz_sq⟩ := IsAlgClosed.exists_pow_nat_eq (w - lam) two_pos
    have hz_ne : z ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp (by rw [← hz_sq, h0]; norm_num))
    have hz_lt : ‖z‖ < R := by
      have hnsq : ‖z‖ ^ 2 < R ^ 2 := by
        rw [← norm_pow, hz_sq]; simpa [mem_ball, dist_eq_norm] using hw
      nlinarith [norm_nonneg z]
    have hfib : Metric.ball (0 : ℂ) R ∩ Complex.quadraticMap lam ⁻¹' {w} = {z, -z} := by
      ext u
      simp only [mem_inter_iff, mem_ball_zero_iff, mem_preimage, mem_singleton_iff,
        mem_insert_iff, Complex.quadraticMap_def]
      exact ⟨fun ⟨_, hu⟩ ↦ sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hz_sq]; linear_combination hu),
        by rintro (rfl | rfl) <;>
          exact ⟨by simpa using hz_lt, by simp [hz_sq]⟩⟩
    rw [hfib, Set.ncard_pair fun h ↦ hz_ne (by linear_combination h / 2)]

private lemma norm_iterate_sq (z : ℂ) (k : ℕ) :
    ‖(fun w : ℂ ↦ w ^ 2)^[k] z‖ = ‖z‖ ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', norm_pow, ih, ← pow_mul, pow_succ]

/-- **Unmarked Base Case 1 (Squaring Map)**: $z \mapsto z^2$ on $B(0, 2) \to B(0, 4)$ is a
degree-$2$ polynomial-like map whose filled Julia set equals
`(Complex.quadraticPoly 0).filledJuliaSet` (the closed unit disc), yielding an unconditional
topological conjugacy under standard Lean axioms. -/
theorem isPolynomialLikeDegTwo_sq_ball :
    IsPolynomialLikeDegTwo (fun z : ℂ ↦ z ^ 2) (Metric.ball 0 2) (Metric.ball 0 4) ∧
      filledJuliaSetOn (fun z : ℂ ↦ z ^ 2) (Metric.ball 0 2) =
        (Complex.quadraticPoly 0).filledJuliaSet ∧
      ∃ φ : filledJuliaSetOn (fun z : ℂ ↦ z ^ 2) (Metric.ball 0 2) ≃ₜ
          (Complex.quadraticPoly 0).filledJuliaSet,
        ∀ z : filledJuliaSetOn (fun z : ℂ ↦ z ^ 2) (Metric.ball 0 2),
          (φ ⟨z.1 ^ 2, mapsTo_filledJuliaSetOn (fun w : ℂ ↦ w ^ 2) (Metric.ball 0 2) z.2⟩ : ℂ) =
            Complex.quadraticMap 0 (φ z : ℂ) := by
  have hfun : (fun z : ℂ ↦ z ^ 2) = Complex.quadraticMap 0 := funext fun z ↦ by
    simp [Complex.quadraticMap_def]
  have hpl : IsPolynomialLikeDegTwo (fun z : ℂ ↦ z ^ 2) (Metric.ball 0 2) (Metric.ball 0 4) := by
    rw [hfun]
    have h := isPolynomialLikeDegTwo_quadraticMap_ball (0 : ℂ) (R := 2) (by norm_num) (by norm_num)
    rwa [show (2 : ℝ) ^ 2 = 4 by norm_num] at h
  have hK : filledJuliaSetOn (fun z : ℂ ↦ z ^ 2) (Metric.ball 0 2) =
      (Complex.quadraticPoly 0).filledJuliaSet := by
    rw [show Complex.quadraticPoly 0 = (X ^ 2 : ℂ[X]) by simp [Complex.quadraticPoly_def],
      Polynomial.filledJuliaSet_X_pow le_rfl]
    ext z
    simp only [mem_filledJuliaSetOn_iff, mem_ball_zero_iff, mem_closedBall_zero_iff,
      norm_iterate_sq]
    refine ⟨fun hlt ↦ by_contra fun hgt ↦ ?_,
      fun hle k ↦ (pow_le_one₀ (norm_nonneg z) hle).trans_lt one_lt_two⟩
    push Not at hgt
    obtain ⟨k, hk⟩ := (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hgt) 2).exists
    have hpow : ‖z‖ ^ k ≤ ‖z‖ ^ (2 ^ k) :=
      pow_le_pow_right₀ hgt.le (Nat.lt_two_pow_self (n := k)).le
    linarith [hlt k]
  refine ⟨hpl, hK, Homeomorph.setCongr hK, fun z ↦ by change z.1 ^ 2 = z.1 ^ 2 + 0; ring⟩

private lemma quadraticMap_critical_orbit_bounded_iff {lam : ℂ} :
    (∀ k : ℕ, (Complex.quadraticMap lam)^[k] 0 ∈ Metric.ball 0 (5 / 2)) ↔
      lam ∈ Complex.mandelbrotSet := by
  rw [Complex.mem_mandelbrotSet_iff_forall_norm_iterate_le_two]
  refine ⟨fun hball ↦ by_contra fun hnot ↦ ?_, fun hle k ↦ by
    rw [mem_ball_zero_iff]; exact (hle k).trans_lt (by norm_num)⟩
  rw [← Complex.mem_mandelbrotSet_iff_forall_norm_iterate_le_two] at hnot
  have hbdd : Bornology.IsBounded (Set.range fun n : ℕ ↦ (Complex.quadraticPoly lam).eval^[n] 0) :=
    (isBounded_ball (x := (0 : ℂ)) (r := 5 / 2)).subset (by
      rintro _ ⟨n, rfl⟩; rw [Complex.eval_quadraticPoly_eq_quadraticMap]; exact hball n)
  exact hnot (Complex.mem_mandelbrotSet_iff.mpr (Polynomial.mem_filledJuliaSet_iff.mpr hbdd))

/-- **Unmarked Base Case 2 (Canonical Quadratic Family & Joint Intended-Domain Consistency)**:
the quadratic family $F_\lambda(z) = z^2 + \lambda$ on $\Lambda = B(0, 7/2)$,
$W = \overline{B}(0, 3)$, $U'_\lambda = B(0, 5/2)$, $U_\lambda = B(\lambda, 25/4)$,
$c(\lambda) = 0$, $\gamma(t) = 3 e^{2 \pi i t}$ satisfies `Dynamics.IsMandelbrotLikeFamily`, has
non-escaping parameter set equal to `Complex.mandelbrotSet`, and therefore admits an unconditional
homeomorphism `nonEscapingParamSet F U' W critPt ≃ₜ Complex.mandelbrotSet` under standard Lean
axioms. -/
theorem isMandelbrotLikeFamily_quadraticMap :
    let F : ℂ → ℂ → ℂ := Complex.quadraticMap
    let U' : ℂ → Set ℂ := fun _ ↦ Metric.ball 0 (5 / 2)
    let U : ℂ → Set ℂ := fun lam ↦ Metric.ball lam (25 / 4)
    let Λ : Set ℂ := Metric.ball 0 (7 / 2)
    let W : Set ℂ := Metric.closedBall 0 3
    let critPt : ℂ → ℂ := fun _ ↦ 0
    let γ : ℝ → ℂ := fun t ↦ 3 * Complex.exp (2 * Real.pi * Complex.I * t)
    IsMandelbrotLikeFamily F U' U Λ W critPt γ ∧
      nonEscapingParamSet F U' W critPt = Complex.mandelbrotSet ∧
      Nonempty (nonEscapingParamSet F U' W critPt ≃ₜ Complex.mandelbrotSet) := by
  intro F U' U Λ W critPt γ
  have hW_int : interior W = Metric.ball 0 3 := interior_closedBall 0 (by norm_num)
  have hW_fr : frontier W = Metric.sphere 0 3 := frontier_closedBall 0 (by norm_num)
  have hpart1 : IsOpen Λ ∧ IsCompact W ∧ W ⊆ Λ ∧ W = closure (interior W) ∧
      TauCeti.IsJordanDomain (interior W) :=
    ⟨isOpen_ball, isCompact_closedBall 0 3, closedBall_subset_ball (by norm_num),
      by rw [hW_int, closure_ball 0 (by norm_num)],
      by rw [hW_int]; exact TauCeti.isJordanDomain_ball 0 (by norm_num)⟩
  have hpart2 : TauCeti.IsPiecewiseC1On γ 0 1 ∧ γ 0 = γ 1 ∧ γ '' Set.Icc 0 1 = frontier W ∧
      (∀ lam ∈ interior W, TauCeti.Contour.windingNumber γ 0 1 lam = 1) ∧
      (∀ lam ∉ W, TauCeti.Contour.windingNumber γ 0 1 lam = 0) := by
    have h := circle_boundary_winding (0 : ℂ) (R := 3) (by norm_num)
    simpa [γ, W] using h
  have hpart3 : (∀ lam ∈ Λ, IsPolynomialLikeDegTwo (F lam) (U' lam) (U lam)) ∧
      (∀ lam ∈ Λ, critPt lam ∈ U' lam ∧ deriv (F lam) (critPt lam) = 0) ∧
      DifferentiableOn ℂ critPt Λ := by
    refine ⟨fun lam hlam ↦ ?_, fun _ _ ↦ ⟨mem_ball_self (by norm_num), by simp [F, critPt]⟩,
      differentiableOn_const 0⟩
    have hlam_lt : ‖lam‖ < 7 / 2 := mem_ball_zero_iff.mp hlam
    have h := isPolynomialLikeDegTwo_quadraticMap_ball lam (R := 5 / 2) (by norm_num) (by linarith)
    rwa [show (5 / 2 : ℝ) ^ 2 = 25 / 4 by norm_num] at h
  have hpart4 : IsOpen {p : ℂ × ℂ | p.1 ∈ Λ ∧ p.2 ∈ U' p.1} ∧
      IsOpen {p : ℂ × ℂ | p.1 ∈ Λ ∧ p.2 ∈ U p.1} ∧
      DifferentiableOn ℂ (Function.uncurry F) {p : ℂ × ℂ | p.1 ∈ Λ ∧ p.2 ∈ U' p.1} := by
    refine ⟨(isOpen_ball.preimage continuous_fst).inter (isOpen_ball.preimage continuous_snd),
      ?_, ((differentiable_snd.pow 2).add differentiable_fst).differentiableOn⟩
    have hU_eq : {p : ℂ × ℂ | p.1 ∈ Λ ∧ p.2 ∈ U p.1} =
        (Prod.fst ⁻¹' Λ) ∩ {p : ℂ × ℂ | ‖p.2 - p.1‖ < 25 / 4} := by
      ext p; simp [U, mem_ball, dist_eq_norm]
    rw [hU_eq]
    exact (isOpen_ball.preimage continuous_fst).inter
      (isOpen_lt (continuous_snd.sub continuous_fst).norm continuous_const)
  have hpart5 : ∃ Φ' Φ : ℂ → ℂ → ℂ,
      ContinuousOn (Function.uncurry Φ') (Λ ×ˢ Metric.closedBall 0 1) ∧
      ContinuousOn (Function.uncurry Φ) (Λ ×ˢ Metric.closedBall 0 1) ∧
      (∀ lam ∈ Λ, Set.InjOn (Φ' lam) (Metric.closedBall 0 1) ∧
        Φ' lam '' Metric.ball 0 1 = U' lam ∧
        Φ' lam '' Metric.closedBall 0 1 = closure (U' lam)) ∧
      (∀ lam ∈ Λ, Set.InjOn (Φ lam) (Metric.closedBall 0 1) ∧
        Φ lam '' Metric.ball 0 1 = U lam ∧
        Φ lam '' Metric.closedBall 0 1 = closure (U lam)) := by
    refine ⟨fun _ z ↦ 0 + (5 / 2 : ℂ) * z, fun lam z ↦ lam + (25 / 4 : ℂ) * z,
      (continuous_const.add (continuous_const.mul continuous_snd)).continuousOn,
      (continuous_fst.add (continuous_const.mul continuous_snd)).continuousOn,
      fun _ _ ↦ ?_, fun lam _ ↦ ?_⟩
    · have h := affine_image_ball_closedBall (0 : ℂ) (5 / 2 : ℂ) (by norm_num)
      rw [show ‖(5 / 2 : ℂ)‖ = 5 / 2 by norm_num] at h
      exact ⟨h.1, h.2.1, h.2.2.trans (closure_ball 0 (by norm_num)).symm⟩
    · have h := affine_image_ball_closedBall lam (25 / 4 : ℂ) (by norm_num)
      rw [show ‖(25 / 4 : ℂ)‖ = 25 / 4 by norm_num] at h
      exact ⟨h.1, h.2.1, h.2.2.trans (closure_ball lam (by norm_num)).symm⟩
  have hpart6 : (∀ lam ∈ frontier W, F lam (critPt lam) ∈ U lam \ U' lam) ∧
      TauCeti.Contour.windingNumber (fun t ↦ F (γ t) (critPt (γ t)) - critPt (γ t)) 0 1 0 = 1 := by
    refine ⟨fun lam hlam ↦ ?_, ?_⟩
    · rw [hW_fr, mem_sphere_zero_iff_norm] at hlam
      refine ⟨?_, ?_⟩
      · simp only [F, critPt, U, Complex.quadraticMap_zero_right, mem_ball, dist_self]; norm_num
      · simp only [F, critPt, U', Complex.quadraticMap_zero_right, mem_ball_zero_iff, hlam]
        norm_num
    · have heq : (fun t : ℝ ↦ F (γ t) (critPt (γ t)) - critPt (γ t)) = γ := by
        ext t; simp [F, critPt]
      rw [heq]
      exact hpart2.2.2.2.1 0 (by rw [hW_int]; exact mem_ball_self (by norm_num))
  have hM : nonEscapingParamSet F U' W critPt = Complex.mandelbrotSet := by
    ext lam
    rw [mem_nonEscapingParamSet_iff]
    exact ⟨fun ⟨_, horb⟩ ↦ quadraticMap_critical_orbit_bounded_iff.mp horb, fun hlamM ↦
      ⟨(Complex.mandelbrotSet_subset_closedBall.trans
        (closedBall_subset_closedBall (by norm_num))) hlamM,
       quadraticMap_critical_orbit_bounded_iff.mpr hlamM⟩⟩
  exact ⟨⟨hpart1, hpart2, hpart3, hpart4, hpart5, hpart6⟩, hM, ⟨Homeomorph.setCongr hM⟩⟩

/-- Unconditional standard-Lean-axioms base case witnessing the full coupled conclusion of
`PaperLib.Dynamics.douadyHubbard_straightening_mandelbrotLike` for the canonical quadratic family
with straightening map `χ = id`. -/
example :
    let F : ℂ → ℂ → ℂ := Complex.quadraticMap
    let U' : ℂ → Set ℂ := fun _ ↦ Metric.ball 0 (5 / 2)
    let U : ℂ → Set ℂ := fun lam ↦ Metric.ball lam (25 / 4)
    let Λ : Set ℂ := Metric.ball 0 (7 / 2)
    let W : Set ℂ := Metric.closedBall 0 3
    let critPt : ℂ → ℂ := fun _ ↦ 0
    let γ : ℝ → ℂ := fun t ↦ 3 * Complex.exp (2 * Real.pi * Complex.I * t)
    IsMandelbrotLikeFamily F U' U Λ W critPt γ ∧
      ∃ χ : ℂ → ℂ,
        (∀ lam ∈ Λ,
          ∃ φ : filledJuliaSetOn (F lam) (U' lam) ≃ₜ
              (Complex.quadraticPoly (χ lam)).filledJuliaSet,
            ∀ z : filledJuliaSetOn (F lam) (U' lam),
              (φ ⟨F lam z.1, mapsTo_filledJuliaSetOn (F lam) (U' lam) z.2⟩ : ℂ) =
                Complex.quadraticMap (χ lam) (φ z : ℂ)) ∧
        ∃ ψ : nonEscapingParamSet F U' W critPt ≃ₜ Complex.mandelbrotSet,
          ∀ lam : nonEscapingParamSet F U' W critPt, (ψ lam : ℂ) = χ lam.1 := by
  intro F U' U Λ W critPt γ
  obtain ⟨hfam, hM, _⟩ := isMandelbrotLikeFamily_quadraticMap
  refine ⟨hfam, id, fun lam hlam ↦ ?_, Homeomorph.setCongr hM, fun _ ↦ rfl⟩
  have hlam_lt : ‖lam‖ < 7 / 2 := mem_ball_zero_iff.mp hlam
  have hK : filledJuliaSetOn (Complex.quadraticMap lam) (Metric.ball 0 (5 / 2)) =
      (Complex.quadraticPoly lam).filledJuliaSet := by
    ext z
    rw [mem_filledJuliaSetOn_iff, Polynomial.mem_filledJuliaSet_iff,
      Complex.eval_quadraticPoly_eq_quadraticMap]
    refine ⟨fun hball ↦ (isBounded_ball (x := (0 : ℂ)) (r := 5 / 2)).subset (by
      rintro _ ⟨n, rfl⟩; exact hball n), fun hbdd k ↦ by_contra fun hge ↦ ?_⟩
    rw [mem_ball_zero_iff, not_lt] at hge
    have hstep : ∀ w : ℂ, 5 / 2 ≤ ‖w‖ → ‖w‖ + 1 / 4 ≤ ‖Complex.quadraticMap lam w‖ := fun w hw ↦ by
      have h1 : ‖w‖ ^ 2 - ‖lam‖ ≤ ‖w ^ 2 + lam‖ := by
        have := norm_add_le (w ^ 2 + lam) (-lam)
        simp only [add_neg_cancel_right, norm_neg, norm_pow] at this; linarith
      change ‖w‖ + 1 / 4 ≤ ‖w ^ 2 + lam‖; nlinarith
    have hgrow : ∀ m : ℕ, 5 / 2 + (m : ℝ) / 4 ≤ ‖(Complex.quadraticMap lam)^[k + m] z‖ := by
      intro m; induction m with
      | zero => simpa using hge
      | succ m ih =>
        rw [show k + (m + 1) = (k + m) + 1 by omega, Function.iterate_succ_apply']
        have hm0 : (0 : ℝ) ≤ (m : ℝ) / 4 := by positivity
        have := hstep ((Complex.quadraticMap lam)^[k + m] z) (by linarith)
        push_cast; linarith
    obtain ⟨C, hC⟩ := hbdd.subset_closedBall (0 : ℂ)
    obtain ⟨m, hm⟩ := exists_nat_gt (4 * (C - 5 / 2))
    have hmem : ‖(Complex.quadraticMap lam)^[k + m] z‖ ≤ C :=
      mem_closedBall_zero_iff.mp (hC ⟨k + m, rfl⟩)
    linarith [hgrow m]
  exact ⟨Homeomorph.setCongr hK, fun _ ↦ rfl⟩

private lemma exists_two_distinct_mem_filledJuliaSet_quadraticPoly (c : ℂ) :
    ∃ z₁ z₂ : ℂ, z₁ ≠ z₂ ∧ z₁ ∈ (Complex.quadraticPoly c).filledJuliaSet ∧
      z₂ ∈ (Complex.quadraticPoly c).filledJuliaSet := by
  have hmem : ∀ z : ℂ, Function.IsFixedPt (Complex.quadraticMap c) z →
      z ∈ (Complex.quadraticPoly c).filledJuliaSet := fun z hz ↦ by
    rw [Polynomial.mem_filledJuliaSet_iff, Complex.eval_quadraticPoly_eq_quadraticMap]
    exact (Bornology.isBounded_singleton (x := z)).subset (by
      rintro _ ⟨n, rfl⟩; exact mem_singleton_iff.mpr (hz.iterate n))
  by_cases hc : c = 1 / 4
  · subst hc
    have hfix : (1 / 2 : ℂ) ∈ (Complex.quadraticPoly (1 / 4)).filledJuliaSet :=
      hmem (1 / 2) (by change (1 / 2 : ℂ) ^ 2 + 1 / 4 = 1 / 2; ring)
    have hneg : (-1 / 2 : ℂ) ∈ (Complex.quadraticPoly (1 / 4)).filledJuliaSet := by
      rw [← (Complex.quadraticPoly (1 / 4)).preimage_filledJuliaSet, mem_preimage,
        Complex.eval_quadraticPoly, Complex.quadraticMap_def]
      convert hfix using 1; ring
    exact ⟨1 / 2, -1 / 2, by norm_num, hfix, hneg⟩
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (1 - 4 * c) two_pos
    have hr_ne : r ≠ 0 := fun h0 ↦ hc (by
      have h1 : 1 - 4 * c = 0 := by rw [← hr, h0]; norm_num
      linear_combination -h1 / 4)
    exact ⟨(1 + r) / 2, (1 - r) / 2, fun heq ↦ hr_ne (by linear_combination heq),
      hmem _ (by change ((1 + r) / 2) ^ 2 + c = (1 + r) / 2; linear_combination hr / 4),
      hmem _ (by change ((1 - r) / 2) ^ 2 + c = (1 - r) / 2; linear_combination hr / 4)⟩

/-- **Hypothesis-Sharpness Counterexample 1 (Degree-1 Dilation)**: the linear dilation
$f(z) = 2 z$ on $B(0, 1) \to B(0, 2)$ satisfies `Dynamics.IsPolynomialLike` (without the degree-$2$
condition) and has singleton filled Julia set $\{0\}$, which is not homeomorphic to
`(Complex.quadraticPoly c).filledJuliaSet` for any $c \in \mathbb{C}$. Thus the degree-$2$
hypothesis in `PaperLib.Dynamics.douadyHubbard_straightening_degTwo` cannot be dropped. -/
theorem not_exists_filledJulia_homeomorph_of_degOne_dilation :
    IsPolynomialLike (fun z : ℂ ↦ 2 * z) (Metric.ball 0 1) (Metric.ball 0 2) ∧
      filledJuliaSetOn (fun z : ℂ ↦ 2 * z) (Metric.ball 0 1) = {0} ∧
      ∀ c : ℂ, IsEmpty
        (filledJuliaSetOn (fun z : ℂ ↦ 2 * z) (Metric.ball 0 1) ≃ₜ
          (Complex.quadraticPoly c).filledJuliaSet) := by
  have himg : (fun z : ℂ ↦ 2 * z) '' Metric.ball 0 1 = Metric.ball 0 2 := by
    have h := (affine_image_ball_closedBall (0 : ℂ) (2 : ℂ) (by norm_num)).2.1
    simpa [show ‖(2 : ℂ)‖ = 2 by norm_num] using h
  have hprop : ∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball 0 2 →
      IsCompact (Metric.ball 0 1 ∩ (fun z : ℂ ↦ 2 * z) ⁻¹' K) := fun K hK hKU ↦
    isCompact_inter_preimage_of_mapsTo_frontier isOpen_ball isBounded_ball
      (continuous_const.mul continuous_id).continuousOn (fun z hz ↦ by
        rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hz
        rw [mem_compl_iff, mem_ball_zero_iff, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, hz]
        norm_num) hK hKU
  have hpl : IsPolynomialLike (fun z : ℂ ↦ 2 * z) (Metric.ball 0 1) (Metric.ball 0 2) :=
    ⟨⟨isOpen_ball, isOpen_ball⟩, ⟨isBounded_ball, isBounded_ball⟩,
      ⟨isSimplyConnected_ball_complex 0 zero_lt_one,
        isSimplyConnected_ball_complex 0 (by norm_num)⟩,
      by rw [closure_ball 0 one_ne_zero]; exact closedBall_subset_ball one_lt_two,
      (differentiable_id.const_mul 2).differentiableOn, himg, hprop⟩
  have hiter : ∀ (z : ℂ) (k : ℕ), (fun w : ℂ ↦ 2 * w)^[k] z = (2 : ℂ) ^ k * z := fun z k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ']; ring
  have hK : filledJuliaSetOn (fun z : ℂ ↦ 2 * z) (Metric.ball 0 1) = {0} := by
    ext z
    simp only [mem_filledJuliaSetOn_iff, mem_ball_zero_iff, mem_singleton_iff, hiter]
    refine ⟨fun hlt ↦ by_contra fun hz0 ↦ ?_, fun h k ↦ by simp [h]⟩
    have htend : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k * ‖z‖) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (norm_pos_iff.mpr hz0)
    obtain ⟨k, hk⟩ := (tendsto_atTop.mp htend 1).exists
    have hnorm : ‖(2 : ℂ) ^ k * z‖ = (2 : ℝ) ^ k * ‖z‖ := by
      rw [norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith [hlt k]
  refine ⟨hpl, hK, fun c ↦ ⟨fun e ↦ ?_⟩⟩
  obtain ⟨z₁, z₂, hne, hz₁, hz₂⟩ := exists_two_distinct_mem_filledJuliaSet_quadraticPoly c
  have heq : e.symm ⟨z₁, hz₁⟩ = e.symm ⟨z₂, hz₂⟩ := Subtype.ext
    ((by simpa [hK] using (e.symm ⟨z₁, hz₁⟩).2 : (e.symm ⟨z₁, hz₁⟩).1 = 0).trans
      (by simpa [hK] using (e.symm ⟨z₂, hz₂⟩).2 : (e.symm ⟨z₂, hz₂⟩).1 = 0).symm)
  exact hne (congrArg Subtype.val (e.symm.injective heq))

/-- **Hypothesis-Sharpness Counterexample 2 (Zero-Winding Constant Family)**: the constant
degree-$2$ family $F_\lambda(z) = z^2 + 10$ on $W = \overline{B}(0, 3)$ with $U'_\lambda = B(0, 5)$,
$c(\lambda) = 0$, and $\gamma(t) = 3 e^{2 \pi i t}$ has winding number $0$ for the critical
displacement $F_{\gamma(t)}(c(\gamma(t))) - c(\gamma(t)) = 10$ and empty non-escaping parameter
set, which is not homeomorphic to `Complex.mandelbrotSet`. Thus the winding-number-$1$ condition in
`PaperLib.Dynamics.douadyHubbard_straightening_mandelbrotLike` and
`PaperLib.Dynamics.douadyHubbard_mandelbrotLike_homeomorph` cannot be dropped. -/
theorem not_nonempty_homeomorph_mandelbrotSet_of_const_family :
    let F : ℂ → ℂ → ℂ := fun _ z ↦ z ^ 2 + 10
    let U' : ℂ → Set ℂ := fun _ ↦ Metric.ball 0 5
    let W : Set ℂ := Metric.closedBall 0 3
    let critPt : ℂ → ℂ := fun _ ↦ 0
    let γ : ℝ → ℂ := fun t ↦ 3 * Complex.exp (2 * Real.pi * Complex.I * t)
    TauCeti.Contour.windingNumber (fun t ↦ F (γ t) (critPt (γ t)) - critPt (γ t)) 0 1 0 = 0 ∧
      nonEscapingParamSet F U' W critPt = ∅ ∧
      ¬ Nonempty (nonEscapingParamSet F U' W critPt ≃ₜ Complex.mandelbrotSet) := by
  intro F U' W critPt γ
  have hwind : TauCeti.Contour.windingNumber
      (fun t ↦ F (γ t) (critPt (γ t)) - critPt (γ t)) 0 1 0 = 0 := by
    rw [show (fun t ↦ F (γ t) (critPt (γ t)) - critPt (γ t)) = fun _ ↦ (10 : ℂ) by
      ext t; simp [F, critPt]]
    exact TauCeti.Contour.windingNumber_const 10 0 1 0
  have hempty : nonEscapingParamSet F U' W critPt = ∅ := by
    ext lam
    simp only [mem_nonEscapingParamSet_iff, mem_empty_iff_false, iff_false, not_and, not_forall]
    exact fun _ ↦
      ⟨1, by simp only [Function.iterate_one, F, critPt, U', mem_ball_zero_iff]; norm_num⟩
  exact ⟨hwind, hempty, fun ⟨e⟩ ↦
    Set.eq_empty_iff_forall_notMem.mp hempty _ (e.symm ⟨0, Complex.zero_mem_mandelbrotSet⟩).2⟩

end BaseCasesAndSharpness

end PaperLib.Dynamics
