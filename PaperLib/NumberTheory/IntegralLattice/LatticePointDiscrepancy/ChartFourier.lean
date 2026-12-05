module

public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Geometry.SpaceForm.Quermassintegral.Defs
public import PaperLib.NumberTheory.IntegralLattice.LatticePointDiscrepancy.BoundaryGraph

import PaperLib.Analysis.FourierRestriction.StationaryPhase
import PaperLib.Analysis.FourierRestriction.SurfaceFourier
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Local Boundary-Cylinder Fourier Asymptotics

On each local strongly concave boundary-graph cylinder `cylOpenSet p₀ Q η δ` supplied by
`PaperLib.NumberTheory.IntegralLattice.LatticePointDiscrepancy.BoundaryGraph`, this module proves
the localized oscillatory integral asymptotic for `∫_K χ(y) e^{-2πi ⟪y, ξ⟫} dy` with uniform
`O(‖ξ‖^{-3})` remainder.

## Main results

- `PaperLib.LatticePointDiscrepancy.exists_chart_piece_fourier_asymptotic`: uniform `O(‖ξ‖^{-3})`
  stationary-phase asymptotic for a cutoff `χ` supported in a single boundary-graph cylinder.

## References

* E. Hlawka, *Über Integrale auf konvexen Körpern I*, Monatsh. Math. **54** (1950), 1–36.
* C. S. Herz, *Fourier transforms related to convex sets*, Ann. of Math. (2) **75** (1962), 81–92.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Gradient Pointwise RealInnerProductSpace Topology

namespace PaperLib.LatticePointDiscrepancy

/-! ### 1. Cubic One-Dimensional Integration by Parts and Hessian Determinant Bound -/

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private noncomputable def partialS (f : E2 × ℝ → ℂ) : E2 × ℝ → ℂ :=
  fun q ↦ fderiv ℝ f q ((0 : E2), (1 : ℝ))

private lemma contDiff_partialS {f : E2 × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialS f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private lemma hasDerivAt_partialS {f : E2 × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (z : E2) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ f (z, t)) (partialS f (z, s)) s :=
  ((hf.differentiable (by simp)) (z, s)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s z).prodMk (hasDerivAt_id s))

private lemma tsupport_partialS_subset (f : E2 × ℝ → ℂ) :
    tsupport (partialS f) ⊆ tsupport f := by
  refine closure_minimal (fun q hq ↦ by_contra fun hnot ↦ hq ?_) (isClosed_tsupport f)
  have hev : f =ᶠ[𝓝 q] 0 := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hnot] with p hp
    exact image_eq_zero_of_notMem_tsupport hp
  dsimp only [partialS]
  rw [hev.fderiv_eq]; simp

private lemma intervalIntegral_cexp_ibp3 {β : ℂ} (hβ : β ≠ 0) {a b : ℝ} {f : E2 × ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (z : E2)
    (ha0 : f (z, a) = 0) (ha1 : partialS f (z, a) = 0)
    (ha2 : partialS (partialS f) (z, a) = 0) :
    ∫ s in a..b, Complex.exp (β * (s : ℂ)) * f (z, s) =
      β⁻¹ * Complex.exp (β * (b : ℂ)) * f (z, b) -
        (β ^ 2)⁻¹ * Complex.exp (β * (b : ℂ)) * partialS f (z, b) +
        (β ^ 3)⁻¹ * Complex.exp (β * (b : ℂ)) * partialS (partialS f) (z, b) -
        (β ^ 3)⁻¹ * ∫ s in a..b,
          Complex.exp (β * (s : ℂ)) * partialS (partialS (partialS f)) (z, s) := by
  let f₁ := partialS f
  let f₂ := partialS f₁
  let f₃ := partialS f₂
  have hf₁ : ContDiff ℝ ∞ f₁ := contDiff_partialS hf
  have hf₂ : ContDiff ℝ ∞ f₂ := contDiff_partialS hf₁
  have hf₃ : ContDiff ℝ ∞ f₃ := contDiff_partialS hf₂
  let G : ℝ → ℂ := fun s ↦ Complex.exp (β * (s : ℂ)) *
    (β⁻¹ * f (z, s) - (β ^ 2)⁻¹ * f₁ (z, s) + (β ^ 3)⁻¹ * f₂ (z, s))
  have hG_deriv : ∀ s : ℝ, HasDerivAt G
      (Complex.exp (β * (s : ℂ)) * f (z, s) +
        (β ^ 3)⁻¹ * (Complex.exp (β * (s : ℂ)) * f₃ (z, s))) s := fun s ↦ by
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (β * (t : ℂ)))
        (Complex.exp (β * (s : ℂ)) * β) s := by
      have h1 : HasDerivAt (fun t : ℝ ↦ β * (t : ℂ)) β s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul β
      exact (Complex.hasDerivAt_exp (β * (s : ℂ))).comp s h1
    have hpoly : HasDerivAt
        (fun t : ℝ ↦ β⁻¹ * f (z, t) - (β ^ 2)⁻¹ * f₁ (z, t) + (β ^ 3)⁻¹ * f₂ (z, t))
        (β⁻¹ * f₁ (z, s) - (β ^ 2)⁻¹ * f₂ (z, s) + (β ^ 3)⁻¹ * f₃ (z, s)) s :=
      (((hasDerivAt_partialS hf z s).const_mul β⁻¹).sub
        ((hasDerivAt_partialS hf₁ z s).const_mul (β ^ 2)⁻¹)).add
        ((hasDerivAt_partialS hf₂ z s).const_mul (β ^ 3)⁻¹)
    refine (hexp.mul hpoly).congr_deriv ?_
    field_simp [hβ]; ring
  have hcont0 : Continuous (fun s : ℝ ↦ Complex.exp (β * (s : ℂ)) * f (z, s)) :=
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (hf.continuous.comp (continuous_const.prodMk continuous_id)))
  have hcont3 : Continuous (fun s : ℝ ↦ Complex.exp (β * (s : ℂ)) * f₃ (z, s)) :=
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (hf₃.continuous.comp (continuous_const.prodMk continuous_id)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hG_deriv s)
    ((hcont0.add (continuous_const.mul hcont3)).intervalIntegrable a b)
  have hcont3' : Continuous (fun s : ℝ ↦ (β ^ 3)⁻¹ * (Complex.exp (β * (s : ℂ)) * f₃ (z, s))) :=
    continuous_const.mul hcont3
  have hadd := intervalIntegral.integral_add
    (hcont0.intervalIntegrable (μ := volume) a b)
    (hcont3'.intervalIntegrable (μ := volume) a b)
  rw [hadd, intervalIntegral.integral_const_mul] at hftc
  have hGa : G a = 0 := by simp [G, f₁, f₂, ha0, ha1, ha2]
  rw [hGa, sub_zero] at hftc
  dsimp only [G, f₁, f₂, f₃] at hftc
  linear_combination hftc

/-! ### 2. Single-Chart and Global Hlawka–Herz Stationary-Phase Assembly -/

private lemma chart_piece_tangential_le {r η δ B_ϕ A_tan C_nsp : ℝ}
    (hη : η ∈ Ioo 0 r) (hδ : 0 < δ) (hC_nsp_pos : 0 < C_nsp)
    {ϕ ϕ_ext : E2 → ℝ} (hϕ_cd : ContDiffOn ℝ ∞ ϕ (ball 0 r))
    (hslope : ∀ z ∈ ball 0 η, ‖gradient ϕ z‖ ≤ 1 / 4)
    (hϕ_ext_cd : ContDiff ℝ ∞ ϕ_ext)
    (hϕ_ext_eq : ∀ z ∈ ball 0 (3 * η / 4), ϕ_ext z = ϕ z)
    (hϕ_ext_bd : ∀ z : E2, ϕ_ext z ∈ Ioo (-3 * δ / 4) (3 * δ / 4))
    (hϕ_jet : ∀ i ≤ 4, ∀ z ∈ closedBall 0 (3 * η / 4), ‖iteratedFDeriv ℝ i ϕ_ext z‖ ≤ B_ϕ)
    {f : E2 × ℝ → ℂ} (hf_cd : ContDiff ℝ ∞ f)
    (hf_supp : tsupport f ⊆ ball 0 (η / 2) ×ˢ Ioo (-δ / 2) (δ / 2))
    {F_tan : ℝ × E2 → ℂ} (hF_tan_def : ∀ τ z, F_tan (τ, z) = f (z, ϕ_ext z - τ))
    (hF_tan_cd : ContDiff ℝ ∞ F_tan) (hF_tan_cpt : HasCompactSupport F_tan)
    (hF_tan_jet : ∀ i ≤ 3, ∀ y : ℝ × E2, ‖iteratedFDeriv ℝ i F_tan y‖ ≤ A_tan)
    (hC_nsp : ∀ {U : Set E2}, IsOpen U → closedBall 0 (η / 2) ⊆ U →
      ∀ {Φ : E2 → ℝ} {a : E2 → ℂ}, ContDiffOn ℝ ((3 + 1 : ℕ) : WithTop ℕ∞) Φ U →
        (∀ j, 1 ≤ j → j ≤ 3 + 1 → ∀ y ∈ U, ‖iteratedFDeriv ℝ j Φ y‖ ≤ B_ϕ + 2) →
        (∀ y ∈ closedBall 0 (η / 2), 1 / 2 ≤ ‖∇ Φ y‖) →
        ContDiff ℝ (3 : ℕ) a → tsupport a ⊆ closedBall 0 (η / 2) →
        (∀ j ≤ 3, ∀ y : E2, ‖iteratedFDeriv ℝ j a y‖ ≤ A_tan + 1) →
        ∀ w : ℝ, ‖Microlocal.oscillatoryPhaseIntegral Φ a w‖ ≤ C_nsp * (1 + |w|) ^ (-(3 : ℝ)))
    {Λ : ℝ} (hΛ_ge1 : 1 ≤ Λ) {u' : E2} {u₃ : ℝ}
    (hu₀_norm_sq : ‖u'‖ ^ 2 + u₃ ^ 2 = 1) (htan : |u₃| ≤ 1 / 2) :
    ‖∫ z : E2, Complex.exp (-Complex.I * ((Λ * ⟪u', z⟫_ℝ : ℝ) : ℂ)) *
      ∫ s in (-δ)..(ϕ_ext z),
        Complex.exp (-Complex.I * ((Λ * u₃ * s : ℝ) : ℂ)) * f (z, s)‖ ≤
      (2 * δ * C_nsp) / Λ ^ 3 := by
  have hη_pos : 0 < η := hη.1
  have hslice_eq : ∀ z : E2, Complex.exp (-Complex.I * ((Λ * ⟪u', z⟫_ℝ : ℝ) : ℂ)) *
        ∫ s in (-δ)..(ϕ_ext z), Complex.exp (-Complex.I * ((Λ * u₃ * s : ℝ) : ℂ)) * f (z, s) =
      ∫ τ in Ioc (0 : ℝ) (2 * δ), Complex.exp (Complex.I * ((Λ * u₃ * τ : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((-Λ * (⟪u', z⟫_ℝ + u₃ * ϕ_ext z) : ℝ) : ℂ)) *
            F_tan (τ, z)) := fun z ↦ by
    have hsub := intervalIntegral.integral_comp_sub_left (a := 0) (b := ϕ_ext z - (-δ))
      (fun s ↦ Complex.exp (-Complex.I * ((Λ * u₃ * s : ℝ) : ℂ)) * f (z, s)) (ϕ_ext z)
    rw [sub_zero, sub_sub_cancel] at hsub
    have hϕb := hϕ_ext_bd z
    have hext_hi : ∫ τ in (0 : ℝ)..(ϕ_ext z - (-δ)),
          Complex.exp (-Complex.I * ((Λ * u₃ * (ϕ_ext z - τ) : ℝ) : ℂ)) * f (z, ϕ_ext z - τ) =
        ∫ τ in (0 : ℝ)..(2 * δ), Complex.exp (-Complex.I * ((Λ * u₃ * (ϕ_ext z - τ) : ℝ) : ℂ)) *
            f (z, ϕ_ext z - τ) := by
      have hcont_τ : Continuous (fun τ : ℝ ↦
          Complex.exp (-Complex.I * ((Λ * u₃ * (ϕ_ext z - τ) : ℝ) : ℂ)) * f (z, ϕ_ext z - τ)) :=
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_const.sub continuous_id))))).mul
          (hf_cd.continuous.comp (continuous_const.prodMk (continuous_const.sub continuous_id)))
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hcont_τ.intervalIntegrable (μ := volume) 0 (ϕ_ext z - -δ))
        (hcont_τ.intervalIntegrable (μ := volume) (ϕ_ext z - -δ) (2 * δ))
      have hzero_tail : ∫ τ in (ϕ_ext z - -δ)..(2 * δ),
          Complex.exp (-Complex.I * ((Λ * u₃ * (ϕ_ext z - τ) : ℝ) : ℂ)) *
            f (z, ϕ_ext z - τ) = 0 := by
        rw [intervalIntegral.integral_of_le (by linarith [hϕb.2])]
        refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
        have hnot : (z, ϕ_ext z - τ) ∉ tsupport f := fun hm ↦ by
          linarith [(hf_supp hm).2.1, hτ.1]
        simp [image_eq_zero_of_notMem_tsupport hnot]
      rw [hzero_tail, add_zero] at hsplit
      exact hsplit
    rw [← hsub, hext_hi, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by positivity)]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
    rw [hF_tan_def, ← mul_assoc, ← mul_assoc, ← Complex.exp_add]
    have hexp_eq : -Complex.I * ((Λ * ⟪u', z⟫_ℝ : ℝ) : ℂ) +
          (-Complex.I * ((Λ * u₃ * (ϕ_ext z - τ) : ℝ) : ℂ)) =
        Complex.I * ((Λ * u₃ * τ : ℝ) : ℂ) +
          Complex.I * ((-Λ * (⟪u', z⟫_ℝ + u₃ * ϕ_ext z) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hexp_eq, Complex.exp_add, mul_assoc]
  rw [integral_congr_ae (ae_of_all _ hslice_eq)]
  have hprod_int : Integrable (fun p : E2 × ℝ ↦
      Complex.exp (Complex.I * ((Λ * u₃ * p.2 : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((-Λ * (⟪u', p.1⟫_ℝ + u₃ * ϕ_ext p.1) : ℝ) : ℂ)) *
          F_tan (p.2, p.1))) (volume.prod (volume.restrict (Ioc 0 (2 * δ)))) := by
    have hcont : Continuous (fun p : E2 × ℝ ↦
        Complex.exp (Complex.I * ((Λ * u₃ * p.2 : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((-Λ * (⟪u', p.1⟫_ℝ + u₃ * ϕ_ext p.1) : ℝ) : ℂ)) *
            F_tan (p.2, p.1))) :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_snd)))).mul
        ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul ((continuous_const.inner continuous_fst).add
            (continuous_const.mul (hϕ_ext_cd.continuous.comp continuous_fst))))))).mul
          (hF_tan_cd.continuous.comp (continuous_snd.prodMk continuous_fst)))
    refine hcont.integrable_of_hasCompactSupport ?_
    exact (hF_tan_cpt.comp_homeomorph (Homeomorph.prodComm E2 ℝ)).mul_left.mul_left
  rw [MeasureTheory.integral_integral_swap hprod_int]
  let Φ_u : E2 → ℝ := fun z ↦ ⟪u', z⟫_ℝ + u₃ * ϕ_ext z
  have hu'_lb : 5 / 8 ≤ ‖u'‖ := by
    have hsq : u₃ ^ 2 ≤ 1 / 4 := by nlinarith [(abs_le.mp htan).1, (abs_le.mp htan).2]
    nlinarith [norm_nonneg u', hu₀_norm_sq, hsq]
  have hΦ_cd : ContDiff ℝ (4 : ℕ) Φ_u :=
    ((innerSL ℝ u').contDiff (n := (4 : ℕ))).add
      (contDiff_const.mul (hϕ_ext_cd.of_le (by simp)))
  have hΦ_jet : ∀ j, 1 ≤ j → j ≤ 4 → ∀ z ∈ ball (0 : E2) (3 * η / 4),
      ‖iteratedFDeriv ℝ j Φ_u z‖ ≤ B_ϕ + 2 := fun j hj1 hj2 z hz ↦ by
    change ‖iteratedFDeriv ℝ j (⇑(innerSL ℝ u') + fun w ↦ u₃ * ϕ_ext w) z‖ ≤ _
    rw [iteratedFDeriv_add_apply
      (((innerSL ℝ u').contDiff (n := j)).contDiffAt)
      ((contDiff_const.mul (hϕ_ext_cd.of_le (by simp) : ContDiff ℝ (j : ℕ) ϕ_ext)).contDiffAt)]
    have h1 : ‖iteratedFDeriv ℝ j (⇑(innerSL ℝ u')) z‖ ≤ 1 := by
      have hu'_le1 : ‖u'‖ ≤ 1 := by nlinarith [norm_nonneg u', sq_nonneg u₃, hu₀_norm_sq]
      exact ((innerSL ℝ u').norm_iteratedFDeriv_le_norm hj1 z).trans
        (((innerSL ℝ).le_opNorm u').trans
          ((mul_le_of_le_one_left (norm_nonneg u') (norm_innerSL_le ℝ)).trans hu'_le1))
    have h2 : ‖iteratedFDeriv ℝ j (fun w ↦ u₃ * ϕ_ext w) z‖ ≤ B_ϕ := by
      rw [show (fun w ↦ u₃ * ϕ_ext w) = u₃ • ϕ_ext from rfl, iteratedFDeriv_const_smul_apply
          ((hϕ_ext_cd.of_le (by simp) : ContDiff ℝ (j : ℕ) ϕ_ext).contDiffAt)]
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (htan.trans (by norm_num))).trans
        (hϕ_jet j hj2 z (ball_subset_closedBall hz))
    exact (norm_add_le _ _).trans (by linarith)
  have hΦ_grad_lb : ∀ z ∈ closedBall (0 : E2) (η / 2), 1 / 2 ≤ ‖∇ Φ_u z‖ := fun z hz ↦ by
    have hz_34 : z ∈ ball (0 : E2) (3 * η / 4) := (closedBall_subset_ball (by linarith)) hz
    have hz_η : z ∈ ball (0 : E2) η := (closedBall_subset_ball (half_lt_self hη_pos)) hz
    have hg2 : HasGradientAt ϕ_ext (gradient ϕ z) z := by
      have hev : ϕ_ext =ᶠ[𝓝 z] ϕ := by
        filter_upwards [isOpen_ball.mem_nhds hz_34] with w hw using hϕ_ext_eq w hw
      exact (((hϕ_cd.contDiffAt (isOpen_ball.mem_nhds
        (ball_subset_ball hη.2.le hz_η))).differentiableAt (by simp)).hasGradientAt
          |>.congr_of_eventuallyEq hev)
    have hgrad_eq : ∇ Φ_u z = u' + u₃ • gradient ϕ z := by
      change ∇ ((fun w : E2 ↦ ⟪u', w⟫_ℝ) + u₃ • ϕ_ext) z = _
      rw [TauCeti.gradient_add (f := fun w : E2 ↦ ⟪u', w⟫_ℝ) (g := u₃ • ϕ_ext)
        (innerSL ℝ u').differentiableAt ((hϕ_ext_cd.differentiable (by simp) z).const_smul u₃),
        TauCeti.gradient_inner_const_left, TauCeti.gradient_const_smul, starRingEnd_apply,
        star_trivial, hg2.gradient]
    rw [hgrad_eq]
    have htri : ‖u'‖ - ‖u₃ • gradient ϕ z‖ ≤ ‖u' + u₃ • gradient ϕ z‖ := by
      have := norm_sub_norm_le u' (-u₃ • gradient ϕ z)
      simpa [sub_eq_add_neg] using this
    have hsm_le : ‖u₃ • gradient ϕ z‖ ≤ 1 / 8 := by
      rw [norm_smul, Real.norm_eq_abs]
      have := hslope z hz_η
      nlinarith [abs_nonneg u₃, norm_nonneg (gradient ϕ z)]
    linarith
  have hτ_bound : ∀ τ ∈ Ioc (0 : ℝ) (2 * δ),
      ‖∫ z : E2, Complex.exp (Complex.I * ((Λ * u₃ * τ : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((-Λ * Φ_u z : ℝ) : ℂ)) * F_tan (τ, z))‖ ≤
      C_nsp / Λ ^ 3 := fun τ _ ↦ by
    rw [integral_const_mul, norm_mul,
      show ‖Complex.exp (Complex.I * ((Λ * u₃ * τ : ℝ) : ℂ))‖ = 1 by
        rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I], one_mul]
    have ha_cd : ContDiff ℝ (3 : ℕ) (fun z : E2 ↦ F_tan (τ, z)) :=
      (hF_tan_cd.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
    have ha_supp : tsupport (fun z : E2 ↦ F_tan (τ, z)) ⊆ closedBall 0 (η / 2) :=
      (tsupport_comp_subset_preimage F_tan (continuous_const.prodMk continuous_id)).trans
        fun z hz ↦ by
          have hcomp_eq : F_tan = f ∘ fun p : ℝ × E2 ↦ (p.2, ϕ_ext p.2 - p.1) :=
            funext fun ⟨t, w⟩ ↦ hF_tan_def t w
          rw [hcomp_eq] at hz
          exact ball_subset_closedBall
            (hf_supp (tsupport_comp_subset_preimage f
              (continuous_snd.prodMk ((hϕ_ext_cd.continuous.comp continuous_snd).sub
                continuous_fst)) hz)).1
    have ha_jet : ∀ j ≤ 3, ∀ z : E2, ‖iteratedFDeriv ℝ j (fun w ↦ F_tan (τ, w)) z‖ ≤ A_tan + 1 :=
      fun j hj z ↦ by
        let inr : E2 →L[ℝ] ℝ × E2 := ContinuousLinearMap.inr ℝ ℝ E2
        have hinr_le : ‖inr‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
          fun v ↦ by simp [inr]
        let g_τ : ℝ × E2 → ℂ := fun p ↦ F_tan ((τ, 0) + p)
        have hg_cd : ContDiff ℝ (3 : ℕ) g_τ :=
          (hF_tan_cd.of_le (by simp)).comp (contDiff_const.add contDiff_id)
        have hcomp : (fun w : E2 ↦ F_tan (τ, w)) = g_τ ∘ inr := by ext w; simp [g_τ, inr]
        rw [hcomp]
        have h1 := inr.norm_iteratedFDeriv_comp_right_le hg_cd z (by exact_mod_cast hj)
        have h2 : ‖iteratedFDeriv ℝ j g_τ (inr z)‖ =
            ‖iteratedFDeriv ℝ j F_tan ((τ, 0) + inr z)‖ := by
          dsimp only [g_τ]; rw [iteratedFDeriv_comp_add_left]
        rw [h2] at h1
        exact (h1.trans (mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) hinr_le))).trans ((hF_tan_jet j hj _).trans (by linarith))
    have hosc : (∫ z : E2, Complex.exp (Complex.I * ((-Λ * Φ_u z : ℝ) : ℂ)) * F_tan (τ, z)) =
        Microlocal.oscillatoryPhaseIntegral Φ_u (fun z ↦ F_tan (τ, z)) (-Λ) := by
      rw [Microlocal.oscillatoryPhaseIntegral_def]
      congr 1; ext z; simp only [smul_eq_mul]; congr 2; push_cast; ring
    rw [hosc]
    have hbd := hC_nsp isOpen_ball (closedBall_subset_ball (by linarith)) hΦ_cd.contDiffOn
      hΦ_jet hΦ_grad_lb ha_cd ha_supp ha_jet (-Λ)
    have hrpow : (1 + |-Λ|) ^ (-(3 : ℝ)) ≤ 1 / Λ ^ 3 := by
      rw [abs_neg, abs_of_pos (zero_lt_one.trans_le hΛ_ge1),
        Real.rpow_neg (by positivity), Real.rpow_ofNat, one_div]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 3)
    exact (hbd.trans (mul_le_mul_of_nonneg_left hrpow hC_nsp_pos.le)).trans_eq (mul_one_div _ _)
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ C_nsp / Λ ^ 3) (Ioc 0 (2 * δ)) volume :=
    ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ C_nsp / Λ ^ 3) _).integrableOn_compact
      (isCompact_Icc (a := 0) (b := 2 * δ))).mono_set Ioc_subset_Icc_self
  refine ((norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on hprod_int.integral_prod_right.norm hconst_int measurableSet_Ioc
      hτ_bound)).trans_eq ?_
  rw [setIntegral_const, Real.volume_real_Ioc_of_le (by positivity), sub_zero, smul_eq_mul]
  ring

private lemma rem_z_integrable {η δ : ℝ} (hδ : 0 < δ) {ϕ_ext : E2 → ℝ}
    (hϕ_ext_cd : ContDiff ℝ ∞ ϕ_ext)
    (hϕ_ext_bd : ∀ z : E2, ϕ_ext z ∈ Ioo (-3 * δ / 4) (3 * δ / 4))
    {f₃ : E2 × ℝ → ℂ} (hf₃_cd : ContDiff ℝ ∞ f₃)
    (hf₃_cb : ∀ z s, (z, s) ∈ tsupport f₃ → z ∈ closedBall 0 (η / 2))
    {M_f₃ : ℝ} (hMf₃_pos : 0 ≤ M_f₃ + 1)
    (hf₃_bd : ∀ q ∈ closedBall 0 (η / 2) ×ˢ Icc (-δ) δ, ‖f₃ q‖ ≤ M_f₃)
    (Λ u₃ : ℝ) (u' : E2) :
    let β : ℂ := -Complex.I * ((Λ * u₃ : ℝ) : ℂ)
    Integrable (fun z : E2 ↦ Complex.exp (-Complex.I * ((Λ * ⟪u', z⟫_ℝ : ℝ) : ℂ)) *
      ∫ s in (-δ)..(ϕ_ext z), Complex.exp (β * (s : ℂ)) * f₃ (z, s)) volume := by
  intro β
  let rem_z : E2 → ℂ := fun z ↦ ∫ s in (-δ)..(ϕ_ext z), Complex.exp (β * (s : ℂ)) * f₃ (z, s)
  have hrem_eq : rem_z = fun z ↦ ∫ s in (-δ)..(δ), (Ioc (-δ) (ϕ_ext z)).indicator
        (fun t ↦ Complex.exp (β * (t : ℂ)) * f₃ (z, t)) s := by
    ext z; dsimp only [rem_z]
    rw [intervalIntegral.integral_of_le (by linarith [(hϕ_ext_bd z).1]),
      intervalIntegral.integral_of_le (by linarith [hδ]),
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    congr 1; ext s
    by_cases hs : s ∈ Ioc (-δ) (ϕ_ext z)
    · have hs2 : s ∈ Ioc (-δ) δ := ⟨hs.1, hs.2.trans (by linarith [(hϕ_ext_bd z).2])⟩
      simp [hs, hs2]
    · by_cases hs2 : s ∈ Ioc (-δ) δ <;> simp [hs, hs2]
  have hmeas : AEStronglyMeasurable rem_z volume := by
    let P_fn : E2 × ℝ → ℂ := fun q ↦
      if -δ < q.2 ∧ q.2 ≤ ϕ_ext q.1 then Complex.exp (β * (q.2 : ℂ)) * f₃ (q.1, q.2) else 0
    have hP_meas : Measurable P_fn :=
      Measurable.ite
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd
            (hϕ_ext_cd.continuous.measurable.comp measurable_fst)))
        ((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp continuous_snd))).measurable.mul
          hf₃_cd.continuous.measurable) measurable_const
    have hrem_P : rem_z = fun z ↦ ∫ s in Ioc (-δ) δ, P_fn (z, s) := by
      rw [hrem_eq]; ext z; rw [intervalIntegral.integral_of_le (by linarith [hδ])]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      by_cases hc : -δ < s ∧ s ≤ ϕ_ext z <;> simp [P_fn, Set.indicator, mem_Ioc, hc]
    rw [hrem_P]
    exact hP_meas.aestronglyMeasurable.integral_prod_right'
  have hdom_int : Integrable
      ((closedBall (0 : E2) (η / 2)).indicator fun _ : E2 ↦ 2 * δ * (M_f₃ + 1)) volume :=
    (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
      ((continuousOn_const : ContinuousOn
        (fun _ : E2 ↦ 2 * δ * (M_f₃ + 1)) _).integrableOn_compact
        (isCompact_closedBall (0 : E2) (η / 2)))
  refine hdom_int.mono'
    ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_const.inner continuous_id))))).aestronglyMeasurable.mul
      hmeas)
    (ae_of_all _ fun z ↦ ?_)
  by_cases hz : z ∈ closedBall (0 : E2) (η / 2)
  · rw [Set.indicator_of_mem hz, norm_mul,
      show ‖Complex.exp (-Complex.I * ((Λ * ⟪u', z⟫_ℝ : ℝ) : ℂ))‖ = 1 by
        rw [neg_mul, Complex.exp_neg, norm_inv, mul_comm Complex.I,
          Complex.norm_exp_ofReal_mul_I, inv_one],
      one_mul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M_f₃ + 1)
      fun s hs ↦ ?_).trans ?_
    · have hs_le : -δ ≤ ϕ_ext z := by linarith [(hϕ_ext_bd z).1]
      rw [Set.uIoc_of_le hs_le] at hs
      have hβs : ‖Complex.exp (β * (s : ℂ))‖ = 1 := by
        dsimp only [β]
        rw [show -Complex.I * ((Λ * u₃ : ℝ) : ℂ) * (s : ℂ) =
            ((-(Λ * u₃ * s) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hβs, one_mul]
      exact (hf₃_bd (z, s) ⟨hz, hs.1.le, hs.2.trans (by linarith [(hϕ_ext_bd z).2])⟩).trans
        (by linarith)
    · have hlen : |ϕ_ext z - -δ| ≤ 2 * δ := by
        rw [abs_of_nonneg (by linarith [(hϕ_ext_bd z).1])]; linarith [(hϕ_ext_bd z).2]
      nlinarith [hMf₃_pos]
  · rw [Set.indicator_of_notMem hz]
    have h0 : (∫ s in (-δ)..(ϕ_ext z), Complex.exp (β * (s : ℂ)) * f₃ (z, s)) = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith [(hϕ_ext_bd z).1])]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ ?_
      have hnot : (z, s) ∉ tsupport f₃ := fun hm ↦ hz (hf₃_cb z s hm)
      simp [image_eq_zero_of_notMem_tsupport hnot]
    exact le_of_eq (by rw [h0, mul_zero, norm_zero])

private lemma chart_piece_pullback {K : ConvexBody E3}
    (p₀ : E3) (Q : E3 ≃ₗᵢ[ℝ] E3) {r η δ : ℝ} (hη : η ∈ Ioo 0 r) (hδ : 0 < δ)
    {ϕ ϕ_ext : E2 → ℝ} (hϕ_ext_eq : ∀ z ∈ ball 0 (3 * η / 4), ϕ_ext z = ϕ z)
    (hϕ_ext_bd : ∀ z : E2, ϕ_ext z ∈ Ioo (-3 * δ / 4) (3 * δ / 4))
    (hmem : ∀ z ∈ ball 0 r, ∀ s ∈ Ioo (-δ) δ,
      p₀ + Q (EuclideanSpace.appendCoord (N := 3) z s) ∈ K ↔ s ≤ ϕ z)
    {χ : E3 → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    {f : E2 × ℝ → ℂ}
    (hf_def : ∀ z s, f (z, s) = (χ (p₀ + Q (EuclideanSpace.appendCoord (N := 3) z s)) : ℂ))
    (hf_supp : tsupport f ⊆ ball 0 (η / 2) ×ˢ Ioo (-δ / 2) (δ / 2))
    {ξ : E3} (hξ_pos : 0 < ‖ξ‖) :
    let Λ : ℝ := 2 * Real.pi * ‖ξ‖
    let u₀ : E3 := ‖ξ‖⁻¹ • ξ
    let u' : E2 := EuclideanSpace.dropLastCoord (Q.symm u₀)
    let u₃ : ℝ := (Q.symm u₀) 2
    ∫ y in (K : Set E3), (χ y : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) =
      Complex.exp (-Complex.I * ((Λ * ⟪u₀, p₀⟫_ℝ : ℝ) : ℂ)) *
        ∫ z : E2, Complex.exp (-Complex.I * ((Λ * ⟪u', z⟫_ℝ : ℝ) : ℂ)) *
          ∫ s in (-δ)..(ϕ_ext z),
            Complex.exp (-Complex.I * ((Λ * u₃ * s : ℝ) : ℂ)) * f (z, s) := by
  intro Λ u₀ u' u₃
  have hη_pos : 0 < η := hη.1
  let G : E3 → ℂ := (K : Set E3).indicator fun y ↦
    (χ y : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (⟪y, ξ⟫_ℝ : ℂ))
  have hG_int : Integrable G volume := by
    refine (integrable_indicator_iff K.isCompact.isClosed.measurableSet).mpr ?_
    exact ((Complex.continuous_ofReal.comp hχ_cd.continuous).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp
          (continuous_id.inner continuous_const))))).integrable_of_hasCompactSupport
      ((hχ_cpt.comp_left Complex.ofReal_zero).mul_right) |>.integrableOn
  let T_iso : WithLp 2 (ℝ × E2) ≃ₗᵢ[ℝ] E3 :=
    (EuclideanSpace.appendCoordL2 (N := 3) (by decide)).trans Q
  have hshift : ∫ y : E3, G y = ∫ w : E3, G (p₀ + w) := (integral_add_left_eq_self G p₀).symm
  have hG_shift : Integrable (fun w : E3 ↦ G (p₀ + w)) volume := hG_int.comp_add_left p₀
  have hT_int : ∫ w : E3, G (p₀ + w) = ∫ p : WithLp 2 (ℝ × E2), G (p₀ + T_iso p) :=
    (T_iso.measurePreserving.integral_comp T_iso.toHomeomorph.measurableEmbedding
      (fun w ↦ G (p₀ + w))).symm
  have hG_T : Integrable (fun p : WithLp 2 (ℝ × E2) ↦ G (p₀ + T_iso p)) volume :=
    (T_iso.measurePreserving.integrable_comp_emb T_iso.toHomeomorph.measurableEmbedding).2 hG_shift
  have hmp_lp := WithLp.volume_preserving_toLp (U := ℝ) (V := E2)
  have hemb_lp : MeasurableEmbedding (WithLp.toLp 2 : ℝ × E2 → WithLp 2 (ℝ × E2)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E2).symm.toHomeomorph.measurableEmbedding
  have hlp_int : ∫ p : WithLp 2 (ℝ × E2), G (p₀ + T_iso p) =
      ∫ q : ℝ × E2, G (p₀ + T_iso (WithLp.toLp 2 q)) :=
    (hmp_lp.integral_comp hemb_lp (fun p ↦ G (p₀ + T_iso p))).symm
  have hGh_int : Integrable (fun q : ℝ × E2 ↦ G (p₀ + T_iso (WithLp.toLp 2 q)))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact (hmp_lp.integrable_comp_emb hemb_lp).2 hG_T
  let h_homeo : ℝ × E2 → E3 := fun q ↦ p₀ + Q (EuclideanSpace.appendCoord (N := 3) q.2 q.1)
  have hh_apply : ∀ q : ℝ × E2,
      h_homeo q = p₀ + Q (EuclideanSpace.appendCoord (N := 3) q.2 q.1) := fun _ ↦ rfl
  have hT_eq : ∀ q : ℝ × E2, p₀ + T_iso (WithLp.toLp 2 q) = h_homeo q :=
    fun _ ↦ by simp [T_iso, h_homeo, EuclideanSpace.appendCoordL2_toLp (N := 3) (by decide)]
  rw [← integral_indicator K.isCompact.isClosed.measurableSet]
  change ∫ y : E3, G y = _
  rw [hshift, hT_int, hlp_int, Measure.volume_eq_prod, integral_prod_symm _ hGh_int,
    ← integral_const_mul]
  simp_rw [hT_eq]
  congr 1; ext z
  have hinner_eq : ∀ s : ℝ, -2 * Real.pi * Complex.I * (⟪h_homeo (s, z), ξ⟫_ℝ : ℂ) =
      -Complex.I * ((Λ * ⟪u₀, p₀⟫_ℝ : ℝ) : ℂ) + (-Complex.I * ((Λ * ⟪u', z⟫_ℝ : ℝ) : ℂ)) +
        (-Complex.I * ((Λ * u₃ * s : ℝ) : ℂ)) := fun s ↦ by
    have hξ_u₀ : ξ = ‖ξ‖ • u₀ := by dsimp [u₀]; rw [smul_smul, mul_inv_cancel₀ hξ_pos.ne', one_smul]
    have hin := EuclideanSpace.inner_add_linearIsometryEquiv_appendCoord (N := 3) (by decide)
      u₀ p₀ Q z s
    rw [hh_apply, hξ_u₀, real_inner_smul_right,
      real_inner_comm u₀ (p₀ + Q (EuclideanSpace.appendCoord (N := 3) z s)), hin]
    dsimp only [Λ, u', u₃]; push_cast; ring
  have hs_ind : (fun s : ℝ ↦ G (h_homeo (s, z))) =
      (Ioc (-δ) (ϕ_ext z)).indicator fun s ↦
        Complex.exp (-Complex.I * ((Λ * ⟪u₀, p₀⟫_ℝ : ℝ) : ℂ)) *
          (Complex.exp (-Complex.I * ((Λ * ⟪u', z⟫_ℝ : ℝ) : ℂ)) *
            (Complex.exp (-Complex.I * ((Λ * u₃ * s : ℝ) : ℂ)) * f (z, s))) := by
    ext s
    by_cases hzs : (z, s) ∈ tsupport f
    · have hz_half : z ∈ ball (0 : E2) (η / 2) := (hf_supp hzs).1
      have hs_half : s ∈ Ioo (-δ / 2) (δ / 2) := (hf_supp hzs).2
      have hz_34 : z ∈ ball (0 : E2) (3 * η / 4) := ball_subset_ball (by linarith) hz_half
      have hz_r : z ∈ ball (0 : E2) r :=
        ball_subset_ball ((by linarith : η / 2 ≤ η).trans hη.2.le) hz_half
      have hs_δ : s ∈ Ioo (-δ) δ := ⟨by linarith [hs_half.1], by linarith [hs_half.2]⟩
      have hmem_iff : h_homeo (s, z) ∈ (K : Set E3) ↔ s ≤ ϕ_ext z := by
        rw [hh_apply, hϕ_ext_eq z hz_34]; exact hmem z hz_r s hs_δ
      by_cases hs_le : s ≤ ϕ_ext z
      · rw [Set.indicator_of_mem (s := Ioc (-δ) (ϕ_ext z)) ⟨hs_δ.1, hs_le⟩]
        dsimp only [G]
        rw [Set.indicator_of_mem (hmem_iff.mpr hs_le), hinner_eq s, Complex.exp_add,
          Complex.exp_add, hf_def z s, hh_apply]
        ring
      · rw [Set.indicator_of_notMem (s := Ioc (-δ) (ϕ_ext z)) (fun h ↦ hs_le h.2)]
        dsimp only [G]; rw [Set.indicator_of_notMem (mt hmem_iff.mp hs_le)]
    · have hf0 : f (z, s) = 0 := image_eq_zero_of_notMem_tsupport hzs
      have hχ0 : (χ (h_homeo (s, z)) : ℂ) = 0 := by rw [hh_apply, ← hf_def z s, hf0]
      dsimp only [G]
      by_cases h1 : h_homeo (s, z) ∈ (K : Set E3) <;>
        by_cases h2 : s ∈ Ioc (-δ) (ϕ_ext z) <;> simp [h1, h2, hχ0, hf0]
  rw [hs_ind, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [(hϕ_ext_bd z).1]),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_assoc]

private lemma chart_piece_I2_le {r η c₀ C_m₂ M_a₂ C_T2 Λ lam : ℝ}
    (hη : η ∈ Ioo 0 r) (hc₀ : 0 < c₀) (hCm₂_pos : 0 < C_m₂) (hMa₂_pos : 0 ≤ M_a₂ + 1)
    (hCT2_pos : 0 < C_T2) (hCT2_def : C_T2 = C_m₂ + (2 * Real.pi / c₀) * (M_a₂ + 1))
    {ϕ : E2 → ℝ} (hϕ_cd : ContDiffOn ℝ ∞ ϕ (ball 0 r))
    (hHess : ∀ z ∈ ball 0 η, ∀ v : E2, c₀ * ‖v‖ ^ 2 ≤ ⟪(-fderiv ℝ (gradient ϕ) z) v, v⟫)
    {a₂ : E2 → ℂ} (ha₂_supp : tsupport a₂ ⊆ closedBall 0 (η / 2))
    (ha₂_bd : ∀ x ∈ closedBall 0 (η / 2), ‖a₂ x‖ ≤ M_a₂)
    (hCm₂ : ∀ (μ : E2) (σ : ℝ), (σ = 1 ∨ σ = -1) → ∀ ⦃lam : ℝ⦄, 1 ≤ lam →
      (∀ zStar ∈ ball (0 : E2) η, gradient (fun z ↦ -ϕ z) zStar = μ →
        ‖(∫ z : E2, Complex.exp (Complex.I * ((σ * lam * (-ϕ z - ⟪μ, z⟫_ℝ) : ℝ) : ℂ)) * a₂ z) -
          Complex.exp (Complex.I * ((σ * lam * (-ϕ zStar - ⟪μ, zStar⟫_ℝ) : ℝ) : ℂ)) *
            ((2 * Real.pi * Complex.I * (σ : ℂ)) /
              ((lam : ℂ) *
                (Real.sqrt (fderiv ℝ (gradient (fun z ↦ -ϕ z)) zStar).toLinearMap.det : ℂ))) *
            a₂ zStar‖ ≤ C_m₂ / lam ^ 2) ∧
      (μ ∉ (gradient (fun z ↦ -ϕ z)) '' ball 0 η →
        ‖∫ z : E2, Complex.exp (Complex.I * ((σ * lam * (-ϕ z - ⟪μ, z⟫_ℝ) : ℝ) : ℂ)) * a₂ z‖ ≤
          C_m₂ / lam ^ 2))
    {ξ : E3} (hξ_pos : 0 < ‖ξ‖) (hΛ_ge_ξ : ‖ξ‖ ≤ Λ)
    {μ : E2} {σ : ℝ} (hσ_cases : σ = 1 ∨ σ = -1)
    (hlam_ge1 : 1 ≤ lam) (hlam_ge_half : Λ / 2 ≤ lam)
    {E_p₀ β I₂ : ℂ} (hEp₀_norm : ‖E_p₀‖ = 1) (hβ_norm : ‖β‖ = lam)
    (hI₂_def : I₂ = -(E_p₀ * (β ^ 2)⁻¹ *
      ∫ z : E2, Complex.exp (Complex.I * ((σ * lam * (-ϕ z - ⟪μ, z⟫_ℝ) : ℝ) : ℂ)) * a₂ z)) :
    ‖I₂‖ ≤ 8 * C_T2 / ‖ξ‖ ^ 3 := by
  have hΛ_pos : 0 < Λ := hξ_pos.trans_le hΛ_ge_ξ
  have hm2 := hCm₂ μ σ hσ_cases hlam_ge1
  have hz2_le : ‖∫ z : E2,
      Complex.exp (Complex.I * ((σ * lam * (-ϕ z - ⟪μ, z⟫_ℝ) : ℝ) : ℂ)) * a₂ z‖ ≤
      C_T2 / lam := by
    by_cases hμ_im : μ ∈ (gradient (fun z ↦ -ϕ z)) '' ball 0 η
    · rcases hμ_im with ⟨zStar, hzStar, hμ_eq⟩
      have h1 := hm2.1 zStar hzStar hμ_eq
      obtain ⟨L₂, hL₂_def⟩ : ∃ L₂ : ℂ, L₂ = Complex.exp (Complex.I *
          ((σ * lam * (-ϕ zStar - ⟪μ, zStar⟫_ℝ) : ℝ) : ℂ)) *
        ((2 * Real.pi * Complex.I * (σ : ℂ)) /
          ((lam : ℂ) *
            (Real.sqrt (fderiv ℝ (gradient (fun z ↦ -ϕ z)) zStar).toLinearMap.det : ℂ))) *
        a₂ zStar := ⟨_, rfl⟩
      rw [← hL₂_def] at h1
      have hL₂_le : ‖L₂‖ ≤ ((2 * Real.pi / c₀) * (M_a₂ + 1)) / lam := by
        rw [hL₂_def]
        have hexp1 : ‖Complex.exp (Complex.I *
            ((σ * lam * (-ϕ zStar - ⟪μ, zStar⟫_ℝ) : ℝ) : ℂ))‖ = 1 := by
          rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
        have hσ1 : ‖(σ : ℂ)‖ = 1 := by rcases hσ_cases with rfl | rfl <;> simp
        have hdet_lb := sqrt_det_hessian_ge_of_quad_lb hη hc₀ hϕ_cd hHess hzStar
        have ha₂_z : ‖a₂ zStar‖ ≤ M_a₂ + 1 := by
          by_cases hzs : zStar ∈ tsupport a₂
          · exact (ha₂_bd zStar (ha₂_supp hzs)).trans (by linarith)
          · rw [image_eq_zero_of_notMem_tsupport hzs, norm_zero]; exact hMa₂_pos
        rw [norm_mul, norm_mul, hexp1, one_mul, norm_div, norm_mul, norm_mul, norm_mul,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          Complex.norm_I, mul_one, hσ1, mul_one, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (zero_lt_one.trans_le hlam_ge1).le, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm lam _, ← div_div,
          div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ (zero_lt_one.trans_le hlam_ge1).le
        exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) hc₀ hdet_lb) ha₂_z
          (norm_nonneg _) (by positivity)
      have htri : ‖∫ z : E2, Complex.exp (Complex.I *
            ((σ * lam * (-ϕ z - ⟪μ, z⟫_ℝ) : ℝ) : ℂ)) *
            a₂ z‖ ≤ C_m₂ / lam ^ 2 + ‖L₂‖ := by
        have := norm_add_le
          ((∫ z : E2, Complex.exp (Complex.I *
            ((σ * lam * (-ϕ z - ⟪μ, z⟫_ℝ) : ℝ) : ℂ)) *
            a₂ z) - L₂) L₂
        rw [sub_add_cancel] at this
        exact this.trans (add_le_add_left h1 _)
      have hsq_le : C_m₂ / lam ^ 2 ≤ C_m₂ / lam :=
        div_le_div_of_nonneg_left hCm₂_pos.le (by positivity) (by nlinarith [hlam_ge1])
      calc _ ≤ C_m₂ / lam + ((2 * Real.pi / c₀) * (M_a₂ + 1)) / lam :=
            htri.trans (add_le_add hsq_le hL₂_le)
        _ = C_T2 / lam := by rw [hCT2_def]; ring
    · calc _ ≤ C_m₂ / lam ^ 2 := hm2.2 hμ_im
        _ ≤ C_m₂ / lam := div_le_div_of_nonneg_left hCm₂_pos.le (by positivity)
            (by nlinarith [hlam_ge1])
        _ ≤ C_T2 / lam := div_le_div_of_nonneg_right
            (by rw [hCT2_def]
                linarith [mul_nonneg (by positivity : 0 ≤ 2 * Real.pi / c₀) hMa₂_pos])
            (by positivity)
  rw [hI₂_def, norm_neg, norm_mul, norm_mul, hEp₀_norm, one_mul, norm_inv, norm_pow, hβ_norm]
  calc (lam ^ 2)⁻¹ * _ ≤ (lam ^ 2)⁻¹ * (C_T2 / lam) :=
        mul_le_mul_of_nonneg_left hz2_le (by positivity)
    _ = C_T2 / lam ^ 3 := by field_simp [show lam ≠ 0 by positivity]
    _ ≤ C_T2 / (Λ / 2) ^ 3 :=
        div_le_div_of_nonneg_left hCT2_pos.le (by positivity)
          (pow_le_pow_left₀ (by positivity) hlam_ge_half 3)
    _ = 8 * C_T2 / Λ ^ 3 := by ring
    _ ≤ 8 * C_T2 / ‖ξ‖ ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hξ_pos 3)
          (pow_le_pow_left₀ hξ_pos.le hΛ_ge_ξ 3)

private lemma chart_piece_I3_le {η δ M_a₃ M_f₃ vol_z C_T3 Λ u₃ lam : ℝ}
    (hδ : 0 < δ) (hMf₃_pos : 0 ≤ M_f₃ + 1) (hCT3_nn : 0 ≤ C_T3)
    (hCT3_def : C_T3 = (M_a₃ + 1) * vol_z + 2 * δ * (M_f₃ + 1) * vol_z)
    (hvol_z_def : vol_z = (volume : Measure E2).real (closedBall (0 : E2) (η / 2)))
    {ϕ_ext : E2 → ℝ} (hϕ_ext_cd : ContDiff ℝ ∞ ϕ_ext)
    (hϕ_ext_bd : ∀ z : E2, ϕ_ext z ∈ Ioo (-3 * δ / 4) (3 * δ / 4))
    {f f₂ f₃ : E2 × ℝ → ℂ}
    (hf_supp : tsupport f ⊆ ball 0 (η / 2) ×ˢ Ioo (-δ / 2) (δ / 2))
    (hf₂_supp : tsupport f₂ ⊆ tsupport f) (hf₃_supp : tsupport f₃ ⊆ tsupport f)
    {a₃ : E2 → ℂ} (ha₃_def : a₃ = fun z ↦ f₂ (z, ϕ_ext z))
    (ha₃_bd : ∀ x ∈ closedBall 0 (η / 2), ‖a₃ x‖ ≤ M_a₃)
    (hf₃_bd : ∀ x ∈ closedBall 0 (η / 2) ×ˢ Icc (-δ) δ, ‖f₃ x‖ ≤ M_f₃)
    {ξ : E3} (hξ_pos : 0 < ‖ξ‖) (hΛ_ge_ξ : ‖ξ‖ ≤ Λ) (u' : E2)
    (hlam_ge1 : 1 ≤ lam) (hlam_ge_half : Λ / 2 ≤ lam)
    {E_p₀ β I₃ : ℂ} (hEp₀_norm : ‖E_p₀‖ = 1)
    (hβ_def : β = -Complex.I * ((Λ * u₃ : ℝ) : ℂ)) (hβ_norm : ‖β‖ = lam)
    (hI₃_def : I₃ = E_p₀ * (β ^ 3)⁻¹ *
      ∫ z : E2, (Complex.exp (-Complex.I * ((Λ * ⟪u', z⟫_ℝ : ℝ) : ℂ)) *
        Complex.exp (β * (ϕ_ext z : ℂ)) * a₃ z -
        Complex.exp (-Complex.I * ((Λ * ⟪u', z⟫_ℝ : ℝ) : ℂ)) *
          ∫ s in (-δ)..(ϕ_ext z), Complex.exp (β * (s : ℂ)) * f₃ (z, s))) :
    ‖I₃‖ ≤ 8 * C_T3 / ‖ξ‖ ^ 3 := by
  have hΛ_pos : 0 < Λ := hξ_pos.trans_le hΛ_ge_ξ
  have ha₃_supp : tsupport a₃ ⊆ closedBall 0 (η / 2) := by
    rw [ha₃_def]
    change tsupport (f₂ ∘ fun z : E2 ↦ (id z, ϕ_ext z)) ⊆ _
    exact (tsupport_comp_subset_preimage f₂ (continuous_id.prodMk hϕ_ext_cd.continuous)).trans
      fun z hz ↦ ball_subset_closedBall (hf_supp (hf₂_supp hz)).1
  have hpt_bd : ∀ z : E2, ‖Complex.exp (-Complex.I * ((Λ * ⟪u', z⟫_ℝ : ℝ) : ℂ)) *
          Complex.exp (β * (ϕ_ext z : ℂ)) * a₃ z -
        Complex.exp (-Complex.I * ((Λ * ⟪u', z⟫_ℝ : ℝ) : ℂ)) *
          ∫ s in (-δ)..(ϕ_ext z), Complex.exp (β * (s : ℂ)) * f₃ (z, s)‖ ≤
      ((closedBall (0 : E2) (η / 2)).indicator
        (fun _ ↦ (M_a₃ + 1) + 2 * δ * (M_f₃ + 1)) z) := fun z ↦ by
    by_cases hz : z ∈ closedBall (0 : E2) (η / 2)
    · rw [Set.indicator_of_mem hz]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · have he1 : ‖Complex.exp (-Complex.I * ((Λ * ⟪u', z⟫_ℝ : ℝ) : ℂ))‖ = 1 := by
          rw [neg_mul, Complex.exp_neg, norm_inv,
            show ‖Complex.exp (Complex.I * ((Λ * ⟪u', z⟫_ℝ : ℝ) : ℂ))‖ = 1 by
              simpa [mul_comm] using Complex.norm_exp_ofReal_mul_I (Λ * ⟪u', z⟫_ℝ), inv_one]
        have he2 : ‖Complex.exp (β * (ϕ_ext z : ℂ))‖ = 1 := by
          rw [hβ_def, show -Complex.I * ((Λ * u₃ : ℝ) : ℂ) * (ϕ_ext z : ℂ) =
              ((-(Λ * u₃ * ϕ_ext z) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, norm_mul, he1, he2, one_mul, one_mul]
        exact (ha₃_bd z hz).trans (by linarith)
      · have he1 : ‖Complex.exp (-Complex.I * ((Λ * ⟪u', z⟫_ℝ : ℝ) : ℂ))‖ = 1 := by
          rw [neg_mul, Complex.exp_neg, norm_inv,
            show ‖Complex.exp (Complex.I * ((Λ * ⟪u', z⟫_ℝ : ℝ) : ℂ))‖ = 1 by
              simpa [mul_comm] using Complex.norm_exp_ofReal_mul_I (Λ * ⟪u', z⟫_ℝ), inv_one]
        rw [norm_mul, he1, one_mul]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M_f₃ + 1)
          fun s hs ↦ ?_).trans ?_
        · rw [Set.uIoc_of_le (by linarith [(hϕ_ext_bd z).1])] at hs
          have hβs : ‖Complex.exp (β * (s : ℂ))‖ = 1 := by
            rw [hβ_def, show -Complex.I * ((Λ * u₃ : ℝ) : ℂ) * (s : ℂ) =
                ((-(Λ * u₃ * s) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I]
          rw [norm_mul, hβs, one_mul]
          exact (hf₃_bd (z, s) ⟨hz, hs.1.le, hs.2.trans (by linarith [(hϕ_ext_bd z).2])⟩).trans
            (by linarith)
        · rw [abs_of_nonneg (by linarith [(hϕ_ext_bd z).1])]
          nlinarith [(hϕ_ext_bd z).2, hMf₃_pos]
    · rw [Set.indicator_of_notMem hz]
      have ha30 : a₃ z = 0 := image_eq_zero_of_notMem_tsupport (mt (fun h ↦ ha₃_supp h) hz)
      have hrem0 : (∫ s in (-δ)..(ϕ_ext z), Complex.exp (β * (s : ℂ)) * f₃ (z, s)) = 0 := by
        rw [intervalIntegral.integral_of_le (by linarith [(hϕ_ext_bd z).1])]
        refine setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ ?_
        have hnot : (z, s) ∉ tsupport f₃ := fun hm ↦
          hz (ball_subset_closedBall (hf_supp (hf₃_supp hm)).1)
        simp [image_eq_zero_of_notMem_tsupport hnot]
      simp [ha30, hrem0]
  rw [hI₃_def, norm_mul, norm_mul, hEp₀_norm, one_mul, norm_inv, norm_pow, hβ_norm]
  have hz_int_le : ‖∫ z : E2, (Complex.exp (-Complex.I * ((Λ * ⟪u', z⟫_ℝ : ℝ) : ℂ)) *
        Complex.exp (β * (ϕ_ext z : ℂ)) * a₃ z -
      Complex.exp (-Complex.I * ((Λ * ⟪u', z⟫_ℝ : ℝ) : ℂ)) *
        ∫ s in (-δ)..(ϕ_ext z), Complex.exp (β * (s : ℂ)) * f₃ (z, s))‖ ≤ C_T3 := by
    by_cases hint_ok : Integrable (fun z : E2 ↦
        Complex.exp (-Complex.I * ((Λ * ⟪u', z⟫_ℝ : ℝ) : ℂ)) *
          Complex.exp (β * (ϕ_ext z : ℂ)) * a₃ z -
        Complex.exp (-Complex.I * ((Λ * ⟪u', z⟫_ℝ : ℝ) : ℂ)) *
          ∫ s in (-δ)..(ϕ_ext z), Complex.exp (β * (s : ℂ)) * f₃ (z, s)) volume
    · have hdom_cb : Integrable ((closedBall (0 : E2) (η / 2)).indicator
          fun _ : E2 ↦ (M_a₃ + 1) + 2 * δ * (M_f₃ + 1)) volume :=
        (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
          ((continuousOn_const : ContinuousOn
            (fun _ : E2 ↦ (M_a₃ + 1) + 2 * δ * (M_f₃ + 1)) _).integrableOn_compact
            (isCompact_closedBall (0 : E2) (η / 2)))
      refine ((norm_integral_le_integral_norm _).trans
        (integral_mono hint_ok.norm hdom_cb hpt_bd)).trans_eq ?_
      rw [integral_indicator_const _ isClosed_closedBall.measurableSet, smul_eq_mul]
      rw [hCT3_def, hvol_z_def]; ring
    · rw [integral_undef hint_ok, norm_zero]
      exact hCT3_nn
  calc (lam ^ 3)⁻¹ * _ ≤ (lam ^ 3)⁻¹ * C_T3 :=
        mul_le_mul_of_nonneg_left hz_int_le (by positivity)
    _ = C_T3 / lam ^ 3 := by ring
    _ ≤ C_T3 / (Λ / 2) ^ 3 :=
        div_le_div_of_nonneg_left hCT3_nn (by positivity)
          (pow_le_pow_left₀ (by positivity) hlam_ge_half 3)
    _ = 8 * C_T3 / Λ ^ 3 := by ring
    _ ≤ 8 * C_T3 / ‖ξ‖ ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hξ_pos 3)
          (pow_le_pow_left₀ hξ_pos.le hΛ_ge_ξ 3)

private lemma chart_piece_I1_lead_le {K : ConvexBody E3}
    (hsm : SpaceForm.IsSmoothEuclideanDomain (K : Set E3))
    (hpos : ∀ q ∈ frontier (K : Set E3),
      ∀ i : Fin 2, 0 < SpaceForm.euclideanPrincipalCurvatures (K : Set E3) q i)
    {p : E3 → E3} (hp_mem : ∀ u, p u ∈ K) (hp_supp : ∀ u, ⟪p u, u⟫_ℝ = K.innerSupportFun u)
    (p₀ : E3) (Q : E3 ≃ₗᵢ[ℝ] E3) {r η δ c₀ C_m₁ : ℝ}
    (hr : 0 < r) (hη : η ∈ Ioo 0 r) (hδ : 0 < δ) (hc₀ : 0 < c₀) (hCm₁_pos : 0 < C_m₁)
    {ϕ ϕ_ext : E2 → ℝ} (hϕ_cd : ContDiffOn ℝ ∞ ϕ (ball 0 r))
    (hslope : ∀ z ∈ ball 0 η, ‖gradient ϕ z‖ ≤ 1 / 4)
    (hϕ_bd : ∀ z ∈ ball 0 r, ϕ z ∈ Ioo (-3 * δ / 4) (3 * δ / 4))
    (hHess : ∀ z ∈ ball 0 η, ∀ v : E2, c₀ * ‖v‖ ^ 2 ≤ ⟪(-fderiv ℝ (gradient ϕ) z) v, v⟫)
    (hmem : ∀ z ∈ ball 0 r, ∀ s ∈ Ioo (-δ) δ,
      p₀ + Q (EuclideanSpace.appendCoord (N := 3) z s) ∈ K ↔ s ≤ ϕ z)
    (hϕ_ext_eq : ∀ z ∈ ball 0 (3 * η / 4), ϕ_ext z = ϕ z)
    {χ : E3 → ℝ} (hχ_supp : tsupport χ ⊆ cylOpenSet p₀ Q η δ)
    {a₁ : E2 → ℂ}
    (ha₁_def : ∀ z, a₁ z = (χ (p₀ + Q (EuclideanSpace.appendCoord (N := 3) z (ϕ_ext z))) : ℂ))
    (ha₁_supp : tsupport a₁ ⊆ closedBall 0 (η / 2))
    (hCm₁ : ∀ (μ : E2) (σ : ℝ), (σ = 1 ∨ σ = -1) → ∀ ⦃lam : ℝ⦄, 1 ≤ lam →
      (∀ zStar ∈ ball (0 : E2) η, gradient (fun z ↦ -ϕ z) zStar = μ →
        ‖(∫ z : E2, Complex.exp (Complex.I * ((σ * lam * (-ϕ z - ⟪μ, z⟫_ℝ) : ℝ) : ℂ)) * a₁ z) -
          Complex.exp (Complex.I * ((σ * lam * (-ϕ zStar - ⟪μ, zStar⟫_ℝ) : ℝ) : ℂ)) *
            ((2 * Real.pi * Complex.I * (σ : ℂ)) /
              ((lam : ℂ) *
                (Real.sqrt (fderiv ℝ (gradient (fun z ↦ -ϕ z)) zStar).toLinearMap.det : ℂ))) *
            a₁ zStar‖ ≤ C_m₁ / lam ^ 2) ∧
      (μ ∉ (gradient (fun z ↦ -ϕ z)) '' ball 0 η →
        ‖∫ z : E2, Complex.exp (Complex.I * ((σ * lam * (-ϕ z - ⟪μ, z⟫_ℝ) : ℝ) : ℂ)) * a₁ z‖ ≤
          C_m₁ / lam ^ 2))
    {ξ : E3} (hξ_pos : 0 < ‖ξ‖) (hξ_ne : ξ ≠ 0)
    {σ lam : ℝ} (hσ_cases : σ = 1 ∨ σ = -1) (hu₃_ne : (Q.symm (‖ξ‖⁻¹ • ξ)) 2 ≠ 0)
    (hσu₃ : σ * (Q.symm (‖ξ‖⁻¹ • ξ)) 2 = |(Q.symm (‖ξ‖⁻¹ • ξ)) 2|)
    (hlam_def : lam = (2 * Real.pi * ‖ξ‖) * |(Q.symm (‖ξ‖⁻¹ • ξ)) 2|)
    (hlam_ge1 : 1 ≤ lam) (hlam_ge_half : (2 * Real.pi * ‖ξ‖) / 2 ≤ lam)
    {μ : E2} (hμ_def : μ = ((Q.symm (‖ξ‖⁻¹ • ξ)) 2)⁻¹ •
      EuclideanSpace.dropLastCoord (Q.symm (‖ξ‖⁻¹ • ξ)))
    {E_p₀ β I₁ Lead : ℂ}
    (hEp₀_def : E_p₀ = Complex.exp (-Complex.I *
      (((2 * Real.pi * ‖ξ‖) * ⟪‖ξ‖⁻¹ • ξ, p₀⟫_ℝ : ℝ) : ℂ)))
    (hEp₀_norm : ‖E_p₀‖ = 1)
    (hβ_def : β = -Complex.I * (((2 * Real.pi * ‖ξ‖) * (Q.symm (‖ξ‖⁻¹ • ξ)) 2 : ℝ) : ℂ))
    (hβ_norm : ‖β‖ = lam)
    (hI₁_def : I₁ = E_p₀ * β⁻¹ *
      ∫ z : E2, Complex.exp (Complex.I * ((σ * lam * (-ϕ z - ⟪μ, z⟫_ℝ) : ℝ) : ℂ)) * a₁ z)
    (hLead_def : Lead = (-(1 / (4 * Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
      (((χ (p ξ) : ℝ) : ℂ) *
          ((2 / Real.sqrt (∏ i : Fin 2,
            SpaceForm.euclideanPrincipalCurvatures (K : Set E3) (p ξ) i) : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((K.innerSupportFun ξ : ℝ) : ℂ)) +
       ((χ (p (-ξ)) : ℝ) : ℂ) *
          ((2 / Real.sqrt (∏ i : Fin 2,
            SpaceForm.euclideanPrincipalCurvatures (K : Set E3) (p (-ξ)) i) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((K.innerSupportFun (-ξ) : ℝ) : ℂ)))) :
    ‖I₁ - Lead‖ ≤ 8 * C_m₁ / ‖ξ‖ ^ 3 := by
  have hη_pos : 0 < η := hη.1
  let Λ : ℝ := 2 * Real.pi * ‖ξ‖
  have hΛ_ge_ξ : ‖ξ‖ ≤ Λ := by have := Real.two_le_pi; dsimp only [Λ]; nlinarith
  let u₀ : E3 := ‖ξ‖⁻¹ • ξ
  let u' : E2 := EuclideanSpace.dropLastCoord (Q.symm u₀)
  let u₃ : ℝ := (Q.symm u₀) 2
  have hLead_σ : Lead = (-(1 / (4 * Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
      (((χ (p (σ • ξ)) : ℝ) : ℂ) *
        ((2 / Real.sqrt (∏ i : Fin 2,
          SpaceForm.euclideanPrincipalCurvatures (K : Set E3) (p (σ • ξ)) i) : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (σ : ℂ) *
          ((K.innerSupportFun (σ • ξ) : ℝ) : ℂ))) := by
    rcases hσ_cases with rfl | rfl
    · have hu₃_pos : 0 < u₃ := by
        have habs : 0 < |u₃| := abs_pos.mpr hu₃_ne
        have h1 : 1 * u₃ = |u₃| := hσu₃
        linarith
      have hχ_neg0 : χ (p (-ξ)) = 0 := by
        by_contra hne
        have hcyl_neg : (EuclideanSpace.appendCoordEquiv (N := 3) (by decide)).symm
            (Q.symm (p ((-1 : ℝ) • ξ) - p₀)) ∈ ball 0 (η / 2) ×ˢ Ioo (-δ / 2) (δ / 2) := by
          rw [neg_one_smul]
          exact mem_cylOpenSet_iff.mp
            (hχ_supp (subset_tsupport χ (Function.mem_support.mpr hne)))
        have h1 := (chart_critical_point_identities hsm hpos hp_mem hp_supp p₀ Q hr hη hδ hϕ_cd
          hslope hϕ_bd hmem hξ_ne (Or.inr rfl)).1 hcyl_neg
        simp only [neg_one_mul] at h1; linarith [hu₃_pos, h1.1]
      rw [hLead_def, one_smul, hχ_neg0]; push_cast; ring_nf
    · have hu₃_neg : u₃ < 0 := by
        have habs : 0 < |u₃| := abs_pos.mpr hu₃_ne
        have h1 : -1 * u₃ = |u₃| := hσu₃
        linarith
      have hχ_pos0 : χ (p ξ) = 0 := by
        by_contra hne
        have hcyl_pos : (EuclideanSpace.appendCoordEquiv (N := 3) (by decide)).symm
            (Q.symm (p ((1 : ℝ) • ξ) - p₀)) ∈ ball 0 (η / 2) ×ˢ Ioo (-δ / 2) (δ / 2) := by
          rw [one_smul]
          exact mem_cylOpenSet_iff.mp
            (hχ_supp (subset_tsupport χ (Function.mem_support.mpr hne)))
        have h1 := (chart_critical_point_identities hsm hpos hp_mem hp_supp p₀ Q hr hη hδ hϕ_cd
          hslope hϕ_bd hmem hξ_ne (Or.inl rfl)).1 hcyl_pos
        simp only [one_mul] at h1; linarith [hu₃_neg, h1.1]
      rw [hLead_def, neg_one_smul, hχ_pos0]; push_cast; ring_nf
  have hm1 := hCm₁ μ σ hσ_cases hlam_ge1
  have hσu₃_gt : 0 < σ * u₃ := by rw [hσu₃]; positivity
  by_cases hμ_im : μ ∈ (gradient (fun z ↦ -ϕ z)) '' ball 0 η
  · rcases hμ_im with ⟨zStar, hzStar, hμ_eq⟩
    have hcrit := (chart_critical_point_identities hsm hpos hp_mem hp_supp p₀ Q hr hη hδ hϕ_cd
      hslope hϕ_bd hmem hξ_ne hσ_cases).2 hσu₃_gt zStar hzStar (hμ_def ▸ hμ_eq)
    have hLead_eq : Lead = E_p₀ * β⁻¹ *
        (Complex.exp (Complex.I * ((σ * lam * (-ϕ zStar - ⟪μ, zStar⟫_ℝ) : ℝ) : ℂ)) *
          ((2 * Real.pi * Complex.I * (σ : ℂ)) /
            ((lam : ℂ) *
              (Real.sqrt (fderiv ℝ (gradient (fun z ↦ -ϕ z)) zStar).toLinearMap.det : ℂ))) *
          a₁ zStar) := by
      have ha₁_eq : a₁ zStar = ((χ (p (σ • ξ)) : ℝ) : ℂ) := by
        by_cases hχ_ne : χ (p (σ • ξ)) = 0
        · rw [hχ_ne, Complex.ofReal_zero]
          by_cases hzs : zStar ∈ ball (0 : E2) (3 * η / 4)
          · rw [ha₁_def zStar, hϕ_ext_eq zStar hzs, hcrit.1, hχ_ne, Complex.ofReal_zero]
          · have hnot : zStar ∉ tsupport a₁ := fun hm ↦
              hzs ((closedBall_subset_ball (by linarith)) (ha₁_supp hm))
            exact image_eq_zero_of_notMem_tsupport hnot
        · obtain ⟨_, z_p, hz_p_half, hp_eq, _⟩ :=
            (chart_critical_point_identities hsm hpos hp_mem hp_supp p₀ Q hr hη hδ hϕ_cd
              hslope hϕ_bd hmem hξ_ne hσ_cases).1
              (mem_cylOpenSet_iff.mp (hχ_supp (subset_tsupport χ (Function.mem_support.mpr hχ_ne))))
          have hz_eq : zStar = z_p := by
            have h1 := hcrit.1.trans hp_eq
            simpa using congrArg EuclideanSpace.dropLastCoord
              (Q.injective (add_left_cancel h1))
          subst hz_eq
          rw [ha₁_def zStar, hϕ_ext_eq zStar (ball_subset_ball (by linarith) hz_p_half), hcrit.1]
      have hphase_crit : E_p₀ *
          Complex.exp (Complex.I * ((σ * lam * (-ϕ zStar - ⟪μ, zStar⟫_ℝ) : ℝ) : ℂ)) =
          Complex.exp (-2 * Real.pi * Complex.I * (σ : ℂ) *
            ((K.innerSupportFun (σ • ξ) : ℝ) : ℂ)) := by
        rw [hEp₀_def, ← Complex.exp_add]
        congr 1
        have hσ_lam : σ * lam = Λ * u₃ := by
          rw [hlam_def, ← hσu₃]; dsimp only [Λ, u₃, u₀]; rcases hσ_cases with rfl | rfl <;> ring
        have hμ_in : (Λ * u₃) * ⟪μ, zStar⟫_ℝ = Λ * ⟪u', zStar⟫_ℝ := by
          rw [hμ_def, real_inner_smul_left]
          dsimp only [u', u₃, u₀]
          rw [mul_assoc, mul_inv_cancel_left₀ hu₃_ne]
        have hin := EuclideanSpace.inner_add_linearIsometryEquiv_appendCoord (N := 3)
          (by decide) u₀ p₀ Q zStar (ϕ zStar)
        rw [hcrit.1] at hin
        change ⟪u₀, p (σ • ξ)⟫_ℝ = ⟪u₀, p₀⟫_ℝ + ⟪u', zStar⟫_ℝ + u₃ * ϕ zStar at hin
        have hsupp_eq :
            Λ * ⟪u₀, p (σ • ξ)⟫_ℝ = 2 * Real.pi * σ * K.innerSupportFun (σ • ξ) := by
          have h1 := hp_supp (σ • ξ)
          rw [real_inner_smul_right, real_inner_comm ξ (p (σ • ξ))] at h1
          have hξ_u₀ : ⟪u₀, p (σ • ξ)⟫_ℝ = ‖ξ‖⁻¹ * ⟪ξ, p (σ • ξ)⟫_ℝ := by
            dsimp [u₀]; rw [real_inner_smul_left]
          rw [hξ_u₀]; dsimp only [Λ]
          rcases hσ_cases with rfl | rfl
          · simp only [one_smul, one_mul] at h1 ⊢
            rw [← h1]; field_simp [hξ_pos.ne']
          · simp only [neg_one_smul, neg_one_mul] at h1 ⊢
            rw [← h1]; field_simp [hξ_pos.ne']
        have hreal : -(Λ * ⟪u₀, p₀⟫_ℝ) + σ * lam * (-ϕ zStar - ⟪μ, zStar⟫_ℝ) =
            -(2 * Real.pi * σ * K.innerSupportFun (σ • ξ)) := by
          rw [hσ_lam, ← hsupp_eq, hin]; linarith [hμ_in]
        change -Complex.I * ((Λ * ⟪u₀, p₀⟫_ℝ : ℝ) : ℂ) +
            Complex.I * ((σ * lam * (-ϕ zStar - ⟪μ, zStar⟫_ℝ) : ℝ) : ℂ) = _
        calc -Complex.I * ((Λ * ⟪u₀, p₀⟫_ℝ : ℝ) : ℂ) +
              Complex.I * ((σ * lam * (-ϕ zStar - ⟪μ, zStar⟫_ℝ) : ℝ) : ℂ)
            = Complex.I * ((-(Λ * ⟪u₀, p₀⟫_ℝ) +
                σ * lam * (-ϕ zStar - ⟪μ, zStar⟫_ℝ) : ℝ) : ℂ) := by push_cast; ring
          _ = -2 * Real.pi * Complex.I * (σ : ℂ) *
                ((K.innerSupportFun (σ • ξ) : ℝ) : ℂ) := by rw [hreal]; push_cast; ring
      rw [hLead_σ, ha₁_eq]
      have hsqrt_det_pos :
          0 < Real.sqrt (fderiv ℝ (gradient (fun z ↦ -ϕ z)) zStar).toLinearMap.det :=
        hc₀.trans_le (sqrt_det_hessian_ge_of_quad_lb hη hc₀ hϕ_cd hHess hzStar)
      have hpref : β⁻¹ * ((2 * Real.pi * Complex.I * (σ : ℂ)) /
            ((lam : ℂ) *
              (Real.sqrt (fderiv ℝ (gradient (fun z ↦ -ϕ z)) zStar).toLinearMap.det : ℂ))) =
          (-(1 / (4 * Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
            ((2 / Real.sqrt (∏ i : Fin 2,
              SpaceForm.euclideanPrincipalCurvatures (K : Set E3) (p (σ • ξ)) i) : ℝ) : ℂ) := by
        let sd : ℝ := Real.sqrt (fderiv ℝ (gradient (fun z ↦ -ϕ z)) zStar).toLinearMap.det
        let sk : ℝ := Real.sqrt (∏ i : Fin 2,
          SpaceForm.euclideanPrincipalCurvatures (K : Set E3) (p (σ • ξ)) i)
        have hcrit2 : u₃ ^ 2 * sd = sk := hcrit.2
        have hsk_pos : 0 < sk := by rw [← hcrit2]; positivity
        have hmag_real : -(2 * Real.pi / (lam ^ 2 * sd)) =
            -(1 / (4 * Real.pi * ‖ξ‖ ^ 2)) * (2 / sk) := by
          have hdenom : lam ^ 2 * sd = (2 * Real.pi * ‖ξ‖) ^ 2 * sk := by
            calc lam ^ 2 * sd = Λ ^ 2 * (u₃ ^ 2 * sd) := by
                  rw [hlam_def, mul_pow, sq_abs]; ring
              _ = (2 * Real.pi * ‖ξ‖) ^ 2 * sk := by rw [hcrit2]
          rw [hdenom]
          field_simp [Real.pi_pos.ne', hξ_pos.ne', hsk_pos.ne']
          ring
        have hβ_eq : β = -Complex.I * (σ : ℂ) * (lam : ℂ) := by
          have hreal : Λ * u₃ = σ * lam := by
            rw [hlam_def, ← hσu₃]; dsimp only [Λ, u₃, u₀]; rcases hσ_cases with rfl | rfl <;> ring
          rw [hβ_def, show ((Λ * u₃ : ℝ) : ℂ) = (σ : ℂ) * (lam : ℂ) by exact_mod_cast hreal]
          ring
        have hcancel_c : β⁻¹ * ((2 * Real.pi * Complex.I * (σ : ℂ)) /
              ((lam : ℂ) * (sd : ℂ))) =
            ((-(2 * Real.pi / (lam ^ 2 * sd)) : ℝ) : ℂ) := by
          rw [hβ_eq]
          have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
          have hσ_c_ne : (σ : ℂ) ≠ 0 := by rcases hσ_cases with rfl | rfl <;> norm_num
          have hlam_c_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
          have hsd_c_ne : (sd : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_det_pos.ne'
          push_cast
          field_simp [hI_ne, hσ_c_ne, hlam_c_ne, hsd_c_ne]
        change β⁻¹ * ((2 * Real.pi * Complex.I * (σ : ℂ)) / ((lam : ℂ) * (sd : ℂ))) =
          (-(1 / (4 * Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ) * ((2 / sk : ℝ) : ℂ)
        rw [hcancel_c, hmag_real]
        push_cast; ring
      calc (-(1 / (4 * Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
            (((χ (p (σ • ξ)) : ℝ) : ℂ) *
              ((2 / Real.sqrt (∏ i : Fin 2,
                SpaceForm.euclideanPrincipalCurvatures (K : Set E3) (p (σ • ξ)) i) : ℝ) : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * (σ : ℂ) *
                ((K.innerSupportFun (σ • ξ) : ℝ) : ℂ)))
          = (E_p₀ * Complex.exp (Complex.I *
              ((σ * lam * (-ϕ zStar - ⟪μ, zStar⟫_ℝ) : ℝ) : ℂ))) *
            ((-(1 / (4 * Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
              ((2 / Real.sqrt (∏ i : Fin 2,
                SpaceForm.euclideanPrincipalCurvatures (K : Set E3) (p (σ • ξ)) i) : ℝ) : ℂ)) *
            ((χ (p (σ • ξ)) : ℝ) : ℂ) := by rw [hphase_crit]; ring
        _ = E_p₀ * β⁻¹ *
            (Complex.exp (Complex.I * ((σ * lam * (-ϕ zStar - ⟪μ, zStar⟫_ℝ) : ℝ) : ℂ)) *
              ((2 * Real.pi * Complex.I * (σ : ℂ)) /
                ((lam : ℂ) *
                  (Real.sqrt (fderiv ℝ (gradient (fun z ↦ -ϕ z)) zStar).toLinearMap.det :
                    ℂ))) * ((χ (p (σ • ξ)) : ℝ) : ℂ)) := by rw [← hpref]; ring
    rw [hLead_eq, hI₁_def, ← mul_sub, norm_mul, norm_mul, hEp₀_norm, one_mul, norm_inv,
      hβ_norm]
    calc lam⁻¹ * _ ≤ lam⁻¹ * (C_m₁ / lam ^ 2) :=
          mul_le_mul_of_nonneg_left (hm1.1 zStar hzStar hμ_eq) (by positivity)
      _ = C_m₁ / lam ^ 3 := by field_simp [show lam ≠ 0 by positivity]
      _ ≤ C_m₁ / (Λ / 2) ^ 3 :=
          div_le_div_of_nonneg_left hCm₁_pos.le (by positivity)
            (pow_le_pow_left₀ (by positivity) hlam_ge_half 3)
      _ = 8 * C_m₁ / Λ ^ 3 := by ring
      _ ≤ 8 * C_m₁ / ‖ξ‖ ^ 3 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hξ_pos 3)
            (pow_le_pow_left₀ hξ_pos.le hΛ_ge_ξ 3)
  · have hχ_σ0 : χ (p (σ • ξ)) = 0 := by
      by_contra hne
      obtain ⟨_, z_p, hz_p_half, _, hgrad_p⟩ :=
        (chart_critical_point_identities hsm hpos hp_mem hp_supp p₀ Q hr hη hδ hϕ_cd
          hslope hϕ_bd hmem hξ_ne hσ_cases).1
          (mem_cylOpenSet_iff.mp (hχ_supp (subset_tsupport χ (Function.mem_support.mpr hne))))
      exact hμ_im ⟨z_p, ball_subset_ball (half_lt_self hη_pos).le hz_p_half, hμ_def ▸ hgrad_p⟩
    rw [hLead_σ, hχ_σ0]
    simp only [Complex.ofReal_zero, zero_mul, mul_zero, sub_zero]
    rw [hI₁_def, norm_mul, norm_mul, hEp₀_norm, one_mul, norm_inv, hβ_norm]
    calc lam⁻¹ * _ ≤ lam⁻¹ * (C_m₁ / lam ^ 2) :=
          mul_le_mul_of_nonneg_left (hm1.2 hμ_im) (by positivity)
      _ = C_m₁ / lam ^ 3 := by field_simp [show lam ≠ 0 by positivity]
      _ ≤ C_m₁ / (Λ / 2) ^ 3 :=
          div_le_div_of_nonneg_left hCm₁_pos.le (by positivity)
            (pow_le_pow_left₀ (by positivity) hlam_ge_half 3)
      _ = 8 * C_m₁ / Λ ^ 3 := by ring
      _ ≤ 8 * C_m₁ / ‖ξ‖ ^ 3 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hξ_pos 3)
            (pow_le_pow_left₀ hξ_pos.le hΛ_ge_ξ 3)

/-- Localized stationary-phase asymptotic on a single boundary-graph cylinder `cylOpenSet`. -/
theorem exists_chart_piece_fourier_asymptotic {K : ConvexBody (EuclideanSpace ℝ (Fin 3))}
    (hsm : SpaceForm.IsSmoothEuclideanDomain (K : Set (EuclideanSpace ℝ (Fin 3))))
    (hpos : ∀ q ∈ frontier (K : Set (EuclideanSpace ℝ (Fin 3))), ∀ i : Fin 2,
      0 < SpaceForm.euclideanPrincipalCurvatures (K : Set (EuclideanSpace ℝ (Fin 3))) q i)
    {p : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hp_mem : ∀ u, p u ∈ K) (hp_supp : ∀ u, ⟪p u, u⟫_ℝ = K.innerSupportFun u)
    (p₀ : EuclideanSpace ℝ (Fin 3))
    (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) {r η δ c₀ : ℝ}
    (hr : 0 < r) (hη : η ∈ Ioo 0 r) (hδ : 0 < δ) (hc₀ : 0 < c₀)
    {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ} (hϕ_cd : ContDiffOn ℝ ∞ ϕ (ball 0 r))
    (hslope : ∀ z ∈ ball 0 η, ‖gradient ϕ z‖ ≤ 1 / 4)
    (hϕ_bd : ∀ z ∈ ball 0 r, ϕ z ∈ Ioo (-3 * δ / 4) (3 * δ / 4))
    (hHess : ∀ z ∈ ball 0 η,
      ∀ v : EuclideanSpace ℝ (Fin 2), c₀ * ‖v‖ ^ 2 ≤ ⟪(-fderiv ℝ (gradient ϕ) z) v, v⟫)
    (hmem : ∀ z ∈ ball 0 r, ∀ s ∈ Ioo (-δ) δ,
      p₀ + Q (EuclideanSpace.appendCoord (N := 3) z s) ∈ K ↔ s ≤ ϕ z)
    (hMorse : ∀ {a : EuclideanSpace ℝ (Fin 2) → ℂ},
      ContDiff ℝ ∞ a → tsupport a ⊆ closedBall 0 (η / 2) →
      ∃ C_morse > 0, ∀ (μ : EuclideanSpace ℝ (Fin 2)) (σ : ℝ),
        (σ = 1 ∨ σ = -1) → ∀ ⦃lam : ℝ⦄, 1 ≤ lam →
        (∀ zStar ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) η,
          gradient (fun z ↦ -ϕ z) zStar = μ →
          ‖(∫ z : EuclideanSpace ℝ (Fin 2),
              Complex.exp (Complex.I * ((σ * lam * (-ϕ z - ⟪μ, z⟫_ℝ) : ℝ) : ℂ)) * a z) -
            Complex.exp (Complex.I * ((σ * lam * (-ϕ zStar - ⟪μ, zStar⟫_ℝ) : ℝ) : ℂ)) *
              ((2 * Real.pi * Complex.I * (σ : ℂ)) /
                ((lam : ℂ) *
                  (Real.sqrt (fderiv ℝ (gradient (fun z ↦ -ϕ z)) zStar).toLinearMap.det : ℂ))) *
              a zStar‖ ≤ C_morse / lam ^ 2) ∧
        (μ ∉ (gradient (fun z ↦ -ϕ z)) '' ball 0 η →
          ‖∫ z : EuclideanSpace ℝ (Fin 2),
            Complex.exp (Complex.I * ((σ * lam * (-ϕ z - ⟪μ, z⟫_ℝ) : ℝ) : ℂ)) * a z‖ ≤
            C_morse / lam ^ 2))
    {χ : EuclideanSpace ℝ (Fin 3) → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    (hχ_supp : tsupport χ ⊆ cylOpenSet p₀ Q η δ) :
    ∃ C_piece > 0, ∀ ξ : EuclideanSpace ℝ (Fin 3), 1 ≤ ‖ξ‖ →
      let θ_pos : ℝ := 2 / Real.sqrt (∏ i : Fin 2,
        SpaceForm.euclideanPrincipalCurvatures (K : Set (EuclideanSpace ℝ (Fin 3))) (p ξ) i)
      let θ_neg : ℝ := 2 / Real.sqrt (∏ i : Fin 2,
        SpaceForm.euclideanPrincipalCurvatures (K : Set (EuclideanSpace ℝ (Fin 3))) (p (-ξ)) i)
      ‖(∫ y in (K : Set (EuclideanSpace ℝ (Fin 3))),
          (χ y : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (⟪y, ξ⟫_ℝ : ℂ))) -
        (-(1 / (4 * Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
          (((χ (p ξ) : ℝ) : ℂ) * (θ_pos : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * ((K.innerSupportFun ξ : ℝ) : ℂ)) +
           ((χ (p (-ξ)) : ℝ) : ℂ) * (θ_neg : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((K.innerSupportFun (-ξ) : ℝ) : ℂ)))‖ ≤
        C_piece / ‖ξ‖ ^ 3 := by
  have hη_pos : 0 < η := hη.1
  obtain ⟨χ_ϕ, hχ_ϕ_cd, _, hχ_ϕ_supp, hχ_ϕ_01, hχ_ϕ_one⟩ :=
    EuclideanSpace.exists_smooth_cutoff_of_isCompact_subset_isOpen
      (U := ball (0 : E2) η) (isCompact_closedBall (0 : E2) (3 * η / 4)) isOpen_ball
      (closedBall_subset_ball (by linarith))
  let ϕ_ext : E2 → ℝ := fun z ↦ χ_ϕ z * ϕ z
  have hϕ_ext_cd : ContDiff ℝ ∞ ϕ_ext := by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases hz : z ∈ tsupport χ_ϕ
    · exact hχ_ϕ_cd.contDiffAt.mul
        (hϕ_cd.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball hη.2.le (hχ_ϕ_supp hz))))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ_ϕ).isOpen_compl.mem_nhds hz] with w hw
      simp [ϕ_ext, image_eq_zero_of_notMem_tsupport hw]
  have hϕ_ext_eq : ∀ z ∈ ball (0 : E2) (3 * η / 4), ϕ_ext z = ϕ z := fun z hz ↦ by
    simp [ϕ_ext, hχ_ϕ_one z (ball_subset_closedBall hz)]
  have hϕ_ext_bd : ∀ z : E2, ϕ_ext z ∈ Ioo (-3 * δ / 4) (3 * δ / 4) := fun z ↦ by
    by_cases hz : z ∈ tsupport χ_ϕ
    · have hbd := hϕ_bd z (ball_subset_ball hη.2.le (hχ_ϕ_supp hz))
      have h01 := hχ_ϕ_01 z
      exact ⟨by nlinarith [hbd.1, hbd.2, h01.1, h01.2], by nlinarith [hbd.1, hbd.2, h01.1, h01.2]⟩
    · simp [ϕ_ext, image_eq_zero_of_notMem_tsupport hz, neg_div, hδ]
  let f : E2 × ℝ → ℂ := fun q ↦
    (χ (p₀ + Q (EuclideanSpace.appendCoord (N := 3) q.1 q.2)) : ℂ)
  have hf_cd : ContDiff ℝ ∞ f :=
    Complex.ofRealCLM.contDiff.comp (hχ_cd.comp (contDiff_const.add
      (Q.toContinuousLinearEquiv.contDiff.comp
        (EuclideanSpace.appendCoordEquiv (N := 3) (by decide)).contDiff)))
  have hf_supp : tsupport f ⊆ ball (0 : E2) (η / 2) ×ˢ Ioo (-δ / 2) (δ / 2) := by
    refine (tsupport_comp_subset_preimage (fun x ↦ (χ x : ℂ))
      (continuous_const.add (Q.continuous.comp
        (EuclideanSpace.appendCoordEquiv (N := 3) (by decide)).continuous))).trans ?_
    intro q hq
    have hsub : tsupport (fun x ↦ (χ x : ℂ)) ⊆ tsupport χ :=
      closure_minimal
        (fun x (hx : (χ x : ℂ) ≠ 0) ↦ subset_tsupport χ (by exact_mod_cast hx))
        (isClosed_tsupport χ)
    have hcyl := mem_cylOpenSet_iff.mp (hχ_supp (hsub hq))
    simpa using hcyl
  let f₁ := partialS f
  let f₂ := partialS f₁
  let f₃ := partialS f₂
  have hf₁_cd : ContDiff ℝ ∞ f₁ := contDiff_partialS hf_cd
  have hf₂_cd : ContDiff ℝ ∞ f₂ := contDiff_partialS hf₁_cd
  have hf₃_cd : ContDiff ℝ ∞ f₃ := contDiff_partialS hf₂_cd
  have hf₁_supp : tsupport f₁ ⊆ tsupport f := tsupport_partialS_subset f
  have hf₂_supp : tsupport f₂ ⊆ tsupport f := (tsupport_partialS_subset f₁).trans hf₁_supp
  have hf₃_supp : tsupport f₃ ⊆ tsupport f := (tsupport_partialS_subset f₂).trans hf₂_supp
  obtain ⟨B_ϕ, _, hϕ_jet⟩ :=
    ((hϕ_ext_cd.of_le (by simp)).contDiffOn (n := (4 : ℕ))
      (s := univ)).exists_nonneg_bound_iteratedFDeriv_of_isOpen
      isOpen_univ (isCompact_closedBall (0 : E2) (3 * η / 4)) (subset_univ _)
  let F_tan : ℝ × E2 → ℂ := fun p ↦ f (p.2, ϕ_ext p.2 - p.1)
  have hF_tan_cd : ContDiff ℝ ∞ F_tan :=
    hf_cd.comp (contDiff_snd.prodMk ((hϕ_ext_cd.comp contDiff_snd).sub contDiff_fst))
  have hF_tan_cpt : HasCompactSupport F_tan := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := -2 * δ) (b := 2 * δ)).prod
        (isCompact_closedBall (0 : E2) (η / 2))) fun p hp ↦ ?_
    have hmem_p := hf_supp (subset_tsupport f hp)
    have hϕb := hϕ_ext_bd p.2
    exact ⟨⟨by linarith [hmem_p.2.1, hmem_p.2.2, hϕb.1, hϕb.2],
      by linarith [hmem_p.2.1, hmem_p.2.2, hϕb.1, hϕb.2]⟩, ball_subset_closedBall hmem_p.1⟩
  obtain ⟨A_tan, _, hF_tan_jet⟩ :=
    hF_tan_cpt.exists_bound_iteratedFDeriv_of_contDiff (n := (3 : ℕ)) (hF_tan_cd.of_le (by simp))
  obtain ⟨C_nsp, hC_nsp_pos, hC_nsp⟩ :=
    Microlocal.exists_norm_oscillatoryPhaseIntegral_le_of_gradient_lower_bound (E := E2) 3
      (B := B_ϕ + 2) (c₀ := 1 / 2) (R := η / 2) (A := A_tan + 1)
      (by positivity) (by norm_num) (half_pos hη_pos) (by positivity)
  let a₁ : E2 → ℂ := fun z ↦ f (z, ϕ_ext z)
  let a₂ : E2 → ℂ := fun z ↦ f₁ (z, ϕ_ext z)
  let a₃ : E2 → ℂ := fun z ↦ f₂ (z, ϕ_ext z)
  have ha₁_cd : ContDiff ℝ ∞ a₁ := hf_cd.comp (contDiff_id.prodMk hϕ_ext_cd)
  have ha₂_cd : ContDiff ℝ ∞ a₂ := hf₁_cd.comp (contDiff_id.prodMk hϕ_ext_cd)
  have ha₃_cd : ContDiff ℝ ∞ a₃ := hf₂_cd.comp (contDiff_id.prodMk hϕ_ext_cd)
  have ha₁_supp : tsupport a₁ ⊆ closedBall 0 (η / 2) :=
    (tsupport_comp_subset_preimage f (continuous_id.prodMk hϕ_ext_cd.continuous)).trans
      fun z hz ↦ ball_subset_closedBall (hf_supp hz).1
  have ha₂_supp : tsupport a₂ ⊆ closedBall 0 (η / 2) :=
    (tsupport_comp_subset_preimage f₁ (continuous_id.prodMk hϕ_ext_cd.continuous)).trans
      fun z hz ↦ ball_subset_closedBall (hf_supp (hf₁_supp hz)).1
  obtain ⟨C_m₁, hCm₁_pos, hCm₁⟩ := hMorse ha₁_cd ha₁_supp
  obtain ⟨C_m₂, hCm₂_pos, hCm₂⟩ := hMorse ha₂_cd ha₂_supp
  obtain ⟨M_a₂, ha₂_bd⟩ := (isCompact_closedBall (0 : E2)
    (η / 2)).exists_bound_of_continuousOn ha₂_cd.continuous.continuousOn
  obtain ⟨M_a₃, ha₃_bd⟩ := (isCompact_closedBall (0 : E2)
    (η / 2)).exists_bound_of_continuousOn ha₃_cd.continuous.continuousOn
  obtain ⟨M_f₃, hf₃_bd⟩ := ((isCompact_closedBall (0 : E2) (η / 2)).prod
    (isCompact_Icc (a := -δ) (b := δ))).exists_bound_of_continuousOn
      hf₃_cd.continuous.continuousOn
  let vol_z : ℝ := (volume : Measure E2).real (closedBall (0 : E2) (η / 2))
  have hvol_z_nn : 0 ≤ vol_z := MeasureTheory.measureReal_nonneg
  have hMa₂_pos : 0 ≤ M_a₂ + 1 := ((norm_nonneg _).trans
    (ha₂_bd 0 (mem_closedBall_self (half_pos hη_pos).le))).trans (by linarith)
  have hMa₃_pos : 0 ≤ M_a₃ + 1 := ((norm_nonneg _).trans
    (ha₃_bd 0 (mem_closedBall_self (half_pos hη_pos).le))).trans (by linarith)
  have hMf₃_pos : 0 ≤ M_f₃ + 1 :=
    ((norm_nonneg (f₃ (0, 0))).trans
      (hf₃_bd (0, 0) ⟨mem_closedBall_self (half_pos hη_pos).le, by linarith, hδ.le⟩)).trans
      (by linarith)
  obtain ⟨C_T2, hCT2_def⟩ : ∃ C_T2 : ℝ, C_T2 = C_m₂ + (2 * Real.pi / c₀) * (M_a₂ + 1) := ⟨_, rfl⟩
  obtain ⟨C_T3, hCT3_def⟩ :
      ∃ C_T3 : ℝ, C_T3 = (M_a₃ + 1) * vol_z + 2 * δ * (M_f₃ + 1) * vol_z := ⟨_, rfl⟩
  obtain ⟨C_raw, hCraw_def⟩ :
      ∃ C_raw : ℝ, C_raw = 2 * δ * C_nsp + 8 * C_m₁ + 8 * C_T2 + 8 * C_T3 + 1 := ⟨_, rfl⟩
  have hCT2_pos : 0 < C_T2 := by
    rw [hCT2_def]; exact add_pos_of_pos_of_nonneg hCm₂_pos (mul_nonneg (by positivity) hMa₂_pos)
  have hCT3_nn : 0 ≤ C_T3 := by
    rw [hCT3_def]
    exact add_nonneg (mul_nonneg hMa₃_pos hvol_z_nn)
      (mul_nonneg (mul_nonneg (by positivity) hMf₃_pos) hvol_z_nn)
  have hCraw_pos : 0 < C_raw := by
    rw [hCraw_def]
    linarith [mul_pos (by positivity : 0 < 2 * δ) hC_nsp_pos, hCm₁_pos, hCT2_pos, hCT3_nn]
  refine ⟨C_raw, hCraw_pos, fun ξ hξ1 ↦ ?_⟩
  intro θ_pos θ_neg
  have hξ_pos : 0 < ‖ξ‖ := zero_lt_one.trans_le hξ1
  have hξ_ne : ξ ≠ 0 := norm_pos_iff.mp hξ_pos
  let Λ : ℝ := 2 * Real.pi * ‖ξ‖
  have hΛ_ge1 : 1 ≤ Λ := by have := Real.two_le_pi; dsimp only [Λ]; nlinarith
  have hΛ_ge_ξ : ‖ξ‖ ≤ Λ := by have := Real.two_le_pi; dsimp only [Λ]; nlinarith
  let u₀ : E3 := ‖ξ‖⁻¹ • ξ
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hξ_pos.le), inv_mul_cancel₀ hξ_pos.ne']
  let u' : E2 := EuclideanSpace.dropLastCoord (Q.symm u₀)
  let u₃ : ℝ := (Q.symm u₀) 2
  have hpullback := chart_piece_pullback (K := K) p₀ Q hη hδ hϕ_ext_eq hϕ_ext_bd hmem hχ_cd hχ_cpt
    (fun _ _ ↦ rfl) hf_supp hξ_pos
  rw [hpullback]
  by_cases htan : |u₃| ≤ 1 / 2
  · have hχ_pos0 : χ (p ξ) = 0 := by
      by_contra hne
      have hcyl_pos : (EuclideanSpace.appendCoordEquiv (N := 3) (by decide)).symm
          (Q.symm (p ((1 : ℝ) • ξ) - p₀)) ∈ ball 0 (η / 2) ×ˢ Ioo (-δ / 2) (δ / 2) := by
        rw [one_smul]
        exact mem_cylOpenSet_iff.mp
            (hχ_supp (subset_tsupport χ (Function.mem_support.mpr hne)))
      have h1 := (chart_critical_point_identities hsm hpos hp_mem hp_supp p₀ Q hr hη hδ hϕ_cd
        hslope hϕ_bd hmem hξ_ne (Or.inl rfl)).1 hcyl_pos
      simp only [one_mul] at h1
      linarith [(abs_le.mp htan).2, h1.1]
    have hχ_neg0 : χ (p (-ξ)) = 0 := by
      by_contra hne
      have hcyl_neg : (EuclideanSpace.appendCoordEquiv (N := 3) (by decide)).symm
          (Q.symm (p ((-1 : ℝ) • ξ) - p₀)) ∈ ball 0 (η / 2) ×ˢ Ioo (-δ / 2) (δ / 2) := by
        rw [neg_one_smul]
        exact mem_cylOpenSet_iff.mp
            (hχ_supp (subset_tsupport χ (Function.mem_support.mpr hne)))
      have h1 := (chart_critical_point_identities hsm hpos hp_mem hp_supp p₀ Q hr hη hδ hϕ_cd
        hslope hϕ_bd hmem hξ_ne (Or.inr rfl)).1 hcyl_neg
      simp only [neg_one_mul] at h1
      linarith [(abs_le.mp htan).1, h1.1]
    rw [hχ_pos0, hχ_neg0]
    simp only [Complex.ofReal_zero, zero_mul, add_zero, mul_zero, sub_zero]
    have hexp_p0 : ‖Complex.exp (-Complex.I * ((Λ * ⟪u₀, p₀⟫_ℝ : ℝ) : ℂ))‖ = 1 := by
      rw [neg_mul, Complex.exp_neg, norm_inv, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, inv_one]
    rw [norm_mul, hexp_p0, one_mul]
    have hu₀_norm_sq : ‖u'‖ ^ 2 + u₃ ^ 2 = 1 := by
      have h1 : ‖Q.symm u₀‖ ^ 2 = 1 := by rw [Q.symm.norm_map, hu₀_norm, one_pow]
      have h2 := (EuclideanSpace.appendCoord_dropLastCoord (N := 3) (by decide) (Q.symm u₀)).symm
      rw [h2, ← EuclideanSpace.appendCoordL2_toLp (N := 3) (by decide),
        (EuclideanSpace.appendCoordL2 (N := 3) (by decide)).norm_map,
        WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
        Real.norm_eq_abs, sq_abs] at h1
      change u₃ ^ 2 + ‖u'‖ ^ 2 = 1 at h1
      linarith
    have hint_le := chart_piece_tangential_le hη hδ hC_nsp_pos hϕ_cd hslope hϕ_ext_cd
      hϕ_ext_eq hϕ_ext_bd hϕ_jet hf_cd hf_supp (fun _ _ ↦ rfl) hF_tan_cd hF_tan_cpt
      hF_tan_jet hC_nsp hΛ_ge1 hu₀_norm_sq htan
    calc _ ≤ (2 * δ * C_nsp) / Λ ^ 3 := hint_le
      _ ≤ (2 * δ * C_nsp) / ‖ξ‖ ^ 3 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hξ_pos 3)
            (pow_le_pow_left₀ hξ_pos.le hΛ_ge_ξ 3)
      _ ≤ C_raw / ‖ξ‖ ^ 3 :=
          div_le_div_of_nonneg_right
            (by rw [hCraw_def]; linarith [hCm₁_pos, hCT2_pos, hCT3_nn]) (by positivity)
  · push Not at htan
    obtain ⟨σ, hσ_def⟩ : ∃ σ : ℝ, σ = if 0 < u₃ then 1 else -1 := ⟨_, rfl⟩
    have hσ_cases : σ = 1 ∨ σ = -1 := by
      rw [hσ_def]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hu₃_ne : u₃ ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at htan; norm_num at htan
    have hσu₃ : σ * u₃ = |u₃| := by
      rw [hσ_def]; split_ifs with h
      · rw [one_mul, abs_of_pos h]
      · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hu₃_ne)]
    obtain ⟨lam, hlam_def⟩ : ∃ lam : ℝ, lam = Λ * |u₃| := ⟨_, rfl⟩
    have hlam_ge1 : 1 ≤ lam := by
      rw [hlam_def]; dsimp only [Λ]; have := Real.two_le_pi; nlinarith [htan, hξ1]
    have hlam_ge_half : Λ / 2 ≤ lam := by rw [hlam_def]; nlinarith [htan, hΛ_ge1]
    obtain ⟨β, hβ_def⟩ : ∃ β : ℂ, β = -Complex.I * ((Λ * u₃ : ℝ) : ℂ) := ⟨_, rfl⟩
    have hβ_ne : β ≠ 0 := by
      rw [hβ_def]
      exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr (mul_ne_zero (zero_lt_one.trans_le hΛ_ge1).ne' hu₃_ne))
    have hβ_norm : ‖β‖ = lam := by
      rw [hβ_def, hlam_def, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (zero_lt_one.trans_le hΛ_ge1)]
    obtain ⟨μ, hμ_def⟩ : ∃ μ : E2, μ = u₃⁻¹ • u' := ⟨_, rfl⟩
    have hibp_z : ∀ z : E2, ∫ s in (-δ)..(ϕ_ext z),
          Complex.exp (-Complex.I * ((Λ * u₃ * s : ℝ) : ℂ)) * f (z, s) =
        β⁻¹ * Complex.exp (β * (ϕ_ext z : ℂ)) * a₁ z -
          (β ^ 2)⁻¹ * Complex.exp (β * (ϕ_ext z : ℂ)) * a₂ z +
          (β ^ 3)⁻¹ * Complex.exp (β * (ϕ_ext z : ℂ)) * a₃ z -
          (β ^ 3)⁻¹ * ∫ s in (-δ)..(ϕ_ext z), Complex.exp (β * (s : ℂ)) * f₃ (z, s) := fun z ↦ by
      have hnot : (z, -δ) ∉ tsupport f := fun hm ↦ by linarith [(hf_supp hm).2.1, hδ]
      have ha0 : f (z, -δ) = 0 := image_eq_zero_of_notMem_tsupport hnot
      have ha1 : f₁ (z, -δ) = 0 :=
        image_eq_zero_of_notMem_tsupport (mt (fun h ↦ hf₁_supp h) hnot)
      have ha2 : f₂ (z, -δ) = 0 :=
        image_eq_zero_of_notMem_tsupport (mt (fun h ↦ hf₂_supp h) hnot)
      have heq_int : (fun s : ℝ ↦ Complex.exp (-Complex.I * ((Λ * u₃ * s : ℝ) : ℂ)) * f (z, s)) =
          fun s : ℝ ↦ Complex.exp (β * (s : ℂ)) * f (z, s) := by
        ext s; rw [hβ_def]; congr 2; push_cast; ring
      rw [heq_int]
      exact intervalIntegral_cexp_ibp3 hβ_ne hf_cd z ha0 ha1 ha2
    have hphase_morse : ∀ z ∈ closedBall (0 : E2) (η / 2),
        Complex.exp (-Complex.I * ((Λ * ⟪u', z⟫_ℝ : ℝ) : ℂ)) *
          Complex.exp (β * (ϕ_ext z : ℂ)) =
        Complex.exp (Complex.I * ((σ * lam * (-ϕ z - ⟪μ, z⟫_ℝ) : ℝ) : ℂ)) := fun z hz ↦ by
      have hz_34 : z ∈ ball (0 : E2) (3 * η / 4) := (closedBall_subset_ball (by linarith)) hz
      rw [hϕ_ext_eq z hz_34, ← Complex.exp_add]
      congr 1
      have hσ_lam : σ * lam = Λ * u₃ := by
        rw [hlam_def, ← hσu₃]; rcases hσ_cases with rfl | rfl <;> ring
      have hμ_in : (Λ * u₃) * ⟪μ, z⟫_ℝ = Λ * ⟪u', z⟫_ℝ := by
        rw [hμ_def, real_inner_smul_left]; field_simp [hu₃_ne]
      rw [hβ_def]
      have hreal : -Λ * ⟪u', z⟫_ℝ + -(Λ * u₃) * ϕ z = σ * lam * (-ϕ z - ⟪μ, z⟫_ℝ) := by
        rw [hσ_lam]; linarith [hμ_in]
      calc -Complex.I * ((Λ * ⟪u', z⟫_ℝ : ℝ) : ℂ) +
            (-Complex.I * ((Λ * u₃ : ℝ) : ℂ) * (ϕ z : ℂ))
          = Complex.I * ((-Λ * ⟪u', z⟫_ℝ + -(Λ * u₃) * ϕ z : ℝ) : ℂ) := by push_cast; ring
        _ = Complex.I * ((σ * lam * (-ϕ z - ⟪μ, z⟫_ℝ) : ℝ) : ℂ) := by rw [hreal]
    obtain ⟨E_p₀, hEp₀_def⟩ :
        ∃ E_p₀ : ℂ, E_p₀ = Complex.exp (-Complex.I * ((Λ * ⟪u₀, p₀⟫_ℝ : ℝ) : ℂ)) := ⟨_, rfl⟩
    have hEp₀_norm : ‖E_p₀‖ = 1 := by
      rw [hEp₀_def, neg_mul, Complex.exp_neg, norm_inv,
        show ‖Complex.exp (Complex.I * ((Λ * ⟪u₀, p₀⟫_ℝ : ℝ) : ℂ))‖ = 1 by
          simpa [mul_comm] using Complex.norm_exp_ofReal_mul_I (Λ * ⟪u₀, p₀⟫_ℝ), inv_one]
    obtain ⟨I₁, hI₁_def⟩ : ∃ I₁ : ℂ, I₁ = E_p₀ * β⁻¹ *
      ∫ z : E2, Complex.exp (Complex.I * ((σ * lam * (-ϕ z - ⟪μ, z⟫_ℝ) : ℝ) : ℂ)) * a₁ z := ⟨_, rfl⟩
    obtain ⟨I₂, hI₂_def⟩ : ∃ I₂ : ℂ, I₂ = -(E_p₀ * (β ^ 2)⁻¹ *
      ∫ z : E2, Complex.exp (Complex.I * ((σ * lam * (-ϕ z - ⟪μ, z⟫_ℝ) : ℝ) : ℂ)) * a₂ z) :=
      ⟨_, rfl⟩
    obtain ⟨I₃, hI₃_def⟩ : ∃ I₃ : ℂ, I₃ = E_p₀ * (β ^ 3)⁻¹ *
      ∫ z : E2, (Complex.exp (-Complex.I * ((Λ * ⟪u', z⟫_ℝ : ℝ) : ℂ)) *
        Complex.exp (β * (ϕ_ext z : ℂ)) * a₃ z -
        Complex.exp (-Complex.I * ((Λ * ⟪u', z⟫_ℝ : ℝ) : ℂ)) *
          ∫ s in (-δ)..(ϕ_ext z), Complex.exp (β * (s : ℂ)) * f₃ (z, s)) := ⟨_, rfl⟩
    have hsplit_I : E_p₀ * (∫ z : E2, Complex.exp (-Complex.I * ((Λ * ⟪u', z⟫_ℝ : ℝ) : ℂ)) *
          ∫ s in (-δ)..(ϕ_ext z), Complex.exp (-Complex.I * ((Λ * u₃ * s : ℝ) : ℂ)) * f (z, s)) =
        I₁ + I₂ + I₃ := by
      simp_rw [hibp_z]
      have hint_part : ∀ g_z : E2 → ℂ, Continuous g_z → tsupport g_z ⊆ closedBall 0 (η / 2) →
          Integrable (fun z : E2 ↦ Complex.exp (-Complex.I * ((Λ * ⟪u', z⟫_ℝ : ℝ) : ℂ)) *
            Complex.exp (β * (ϕ_ext z : ℂ)) * g_z z) volume := fun g_z hg_c hg_s ↦ by
        have hcont_gz : Continuous (fun z : E2 ↦
            Complex.exp (-Complex.I * ((Λ * ⟪u', z⟫_ℝ : ℝ) : ℂ)) *
              Complex.exp (β * (ϕ_ext z : ℂ)) * g_z z) :=
          ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.mul (continuous_const.inner continuous_id))))).mul
            (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
              hϕ_ext_cd.continuous)))).mul hg_c
        exact hcont_gz.integrable_of_hasCompactSupport
          ((HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (η / 2))
            ((subset_tsupport g_z).trans hg_s)).mul_left)
      have ha₃_supp : tsupport a₃ ⊆ closedBall 0 (η / 2) :=
        (tsupport_comp_subset_preimage f₂ (continuous_id.prodMk hϕ_ext_cd.continuous)).trans
          fun z hz ↦ ball_subset_closedBall (hf_supp (hf₂_supp hz)).1
      let rem_z : E2 → ℂ := fun z ↦ ∫ s in (-δ)..(ϕ_ext z), Complex.exp (β * (s : ℂ)) * f₃ (z, s)
      have hrem_int : Integrable (fun z : E2 ↦
          Complex.exp (-Complex.I * ((Λ * ⟪u', z⟫_ℝ : ℝ) : ℂ)) * rem_z z) volume := by
        have h := rem_z_integrable hδ hϕ_ext_cd hϕ_ext_bd hf₃_cd
          (fun z s hm ↦ ball_subset_closedBall (hf_supp (hf₃_supp hm)).1)
          hMf₃_pos hf₃_bd Λ u₃ u'
        dsimp only at h
        rwa [← hβ_def] at h
      have hrew1 : ∀ g_z : E2 → ℂ, tsupport g_z ⊆ closedBall 0 (η / 2) →
          (∫ z : E2, Complex.exp (-Complex.I * ((Λ * ⟪u', z⟫_ℝ : ℝ) : ℂ)) *
            Complex.exp (β * (ϕ_ext z : ℂ)) * g_z z) =
          ∫ z : E2, Complex.exp (Complex.I * ((σ * lam * (-ϕ z - ⟪μ, z⟫_ℝ) : ℝ) : ℂ)) * g_z z :=
        fun g_z hg_s ↦ integral_congr_ae (ae_of_all _ fun z ↦ by
          dsimp only
          by_cases hz : z ∈ closedBall 0 (η / 2)
          · rw [hphase_morse z hz]
          · have hg0 : g_z z = 0 := image_eq_zero_of_notMem_tsupport (mt (fun h ↦ hg_s h) hz)
            simp [hg0])
      have hi1 := hint_part a₁ ha₁_cd.continuous ha₁_supp
      have hi2 := hint_part a₂ ha₂_cd.continuous ha₂_supp
      have hi3 := hint_part a₃ ha₃_cd.continuous ha₃_supp
      let t1 : E2 → ℂ := fun z ↦ β⁻¹ *
        (Complex.exp (-Complex.I * ((Λ * ⟪u', z⟫_ℝ : ℝ) : ℂ)) *
          Complex.exp (β * (ϕ_ext z : ℂ)) * a₁ z)
      let t2 : E2 → ℂ := fun z ↦ (β ^ 2)⁻¹ *
        (Complex.exp (-Complex.I * ((Λ * ⟪u', z⟫_ℝ : ℝ) : ℂ)) *
          Complex.exp (β * (ϕ_ext z : ℂ)) * a₂ z)
      let t3 : E2 → ℂ := fun z ↦ (β ^ 3)⁻¹ *
        (Complex.exp (-Complex.I * ((Λ * ⟪u', z⟫_ℝ : ℝ) : ℂ)) *
          Complex.exp (β * (ϕ_ext z : ℂ)) * a₃ z -
          Complex.exp (-Complex.I * ((Λ * ⟪u', z⟫_ℝ : ℝ) : ℂ)) * rem_z z)
      have heq_fn : (fun z : E2 ↦ Complex.exp (-Complex.I * ((Λ * ⟪u', z⟫_ℝ : ℝ) : ℂ)) *
            (β⁻¹ * Complex.exp (β * (ϕ_ext z : ℂ)) * a₁ z -
              (β ^ 2)⁻¹ * Complex.exp (β * (ϕ_ext z : ℂ)) * a₂ z +
              (β ^ 3)⁻¹ * Complex.exp (β * (ϕ_ext z : ℂ)) * a₃ z -
              (β ^ 3)⁻¹ * rem_z z)) = fun z ↦ (t1 - t2) z + t3 z := by
        ext z; dsimp only [Pi.sub_apply, t1, t2, t3]; ring
      have hit1 : Integrable t1 volume := hi1.const_mul β⁻¹
      have hit2 : Integrable t2 volume := hi2.const_mul (β ^ 2)⁻¹
      have hit3 : Integrable t3 volume := (hi3.sub hrem_int).const_mul (β ^ 3)⁻¹
      rw [heq_fn, integral_add (hit1.sub hit2) hit3,
        show (t1 - t2 : E2 → ℂ) = fun z ↦ t1 z - t2 z from rfl, integral_sub hit1 hit2]
      dsimp only [t1, t2, t3]
      rw [integral_const_mul, integral_const_mul, integral_const_mul,
        hrew1 a₁ ha₁_supp, hrew1 a₂ ha₂_supp, hI₁_def, hI₂_def, hI₃_def]
      dsimp only [rem_z]; ring
    rw [← hEp₀_def, hsplit_I]
    have hI₂_le : ‖I₂‖ ≤ 8 * C_T2 / ‖ξ‖ ^ 3 :=
      chart_piece_I2_le hη hc₀ hCm₂_pos hMa₂_pos hCT2_pos hCT2_def hϕ_cd hHess ha₂_supp ha₂_bd
        hCm₂ hξ_pos hΛ_ge_ξ hσ_cases hlam_ge1 hlam_ge_half hEp₀_norm hβ_norm hI₂_def
    have hI₃_le : ‖I₃‖ ≤ 8 * C_T3 / ‖ξ‖ ^ 3 :=
      chart_piece_I3_le hδ hMf₃_pos hCT3_nn hCT3_def rfl hϕ_ext_cd hϕ_ext_bd hf_supp hf₂_supp
        hf₃_supp rfl ha₃_bd hf₃_bd hξ_pos hΛ_ge_ξ u' hlam_ge1 hlam_ge_half hEp₀_norm hβ_def
        hβ_norm hI₃_def
    obtain ⟨Lead, hLead_def⟩ : ∃ Lead : ℂ, Lead = (-(1 / (4 * Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ) *
      (((χ (p ξ) : ℝ) : ℂ) * (θ_pos : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((K.innerSupportFun ξ : ℝ) : ℂ)) +
       ((χ (p (-ξ)) : ℝ) : ℂ) * (θ_neg : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((K.innerSupportFun (-ξ) : ℝ) : ℂ))) := ⟨_, rfl⟩
    rw [← hLead_def]
    have hI₁_le : ‖I₁ - Lead‖ ≤ 8 * C_m₁ / ‖ξ‖ ^ 3 :=
      chart_piece_I1_lead_le hsm hpos hp_mem hp_supp p₀ Q hr hη hδ hc₀ hCm₁_pos hϕ_cd hslope
        hϕ_bd hHess hmem hϕ_ext_eq hχ_supp (fun _ ↦ rfl) ha₁_supp hCm₁ hξ_pos hξ_ne
        hσ_cases hu₃_ne hσu₃ hlam_def hlam_ge1 hlam_ge_half hμ_def hEp₀_def hEp₀_norm hβ_def
        hβ_norm hI₁_def hLead_def
    have htri : ‖(I₁ + I₂ + I₃) - Lead‖ ≤ ‖I₁ - Lead‖ + ‖I₂‖ + ‖I₃‖ := by
      calc ‖(I₁ + I₂ + I₃) - Lead‖ = ‖(I₁ - Lead) + I₂ + I₃‖ := by ring_nf
        _ ≤ ‖(I₁ - Lead) + I₂‖ + ‖I₃‖ := norm_add_le _ _
        _ ≤ ‖I₁ - Lead‖ + ‖I₂‖ + ‖I₃‖ := add_le_add_left (norm_add_le _ _) _
    calc ‖(I₁ + I₂ + I₃) - Lead‖
        ≤ 8 * C_m₁ / ‖ξ‖ ^ 3 + 8 * C_T2 / ‖ξ‖ ^ 3 + 8 * C_T3 / ‖ξ‖ ^ 3 :=
          htri.trans (add_le_add (add_le_add hI₁_le hI₂_le) hI₃_le)
      _ = (8 * C_m₁ + 8 * C_T2 + 8 * C_T3) / ‖ξ‖ ^ 3 := by ring
      _ ≤ C_raw / ‖ξ‖ ^ 3 :=
          div_le_div_of_nonneg_right
            (by rw [hCraw_def]; linarith [mul_pos (by positivity : 0 < 2 * δ) hC_nsp_pos])
            (by positivity)

end PaperLib.LatticePointDiscrepancy
