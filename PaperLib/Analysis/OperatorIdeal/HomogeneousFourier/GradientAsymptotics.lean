module

public import PaperLib.Analysis.OperatorIdeal.HomogeneousFourier.Asymptotics

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Gradient Homogeneous Kernel Fourier Asymptotics

Deduces high-frequency Fourier asymptotics for smoothly cut-off gradient homogeneous kernels
$\zeta(x) (\alpha + 1) \|x\|^{\alpha - 1} x_j$ on `EuclideanSpace ℝ (Fin d)` ($d \ge 1$) for all
$\alpha > -d$ from the scalar theorem `exists_bound_norm_fourier_cutoff_norm_rpow_sub` via
$\varepsilon$-regularized integration by parts and dominated convergence.

## Main declarations

- `MeasureTheory.exists_bound_norm_fourier_cutoff_grad_norm_rpow_sub`: gradient homogeneous kernel
  Fourier asymptotics up to $O(\|\xi\|^{-M})$ for every $M \in \mathbb{N}$.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise Real RealInnerProductSpace FourierTransform

namespace MeasureTheory

private lemma norm_cexp_neg_I_inner_mul {d : ℕ} (x ξ : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ‖Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * (r : ℂ)‖ = |r| := by
  rw [norm_mul, show -Complex.I * (inner ℝ x ξ : ℂ) = ((-inner ℝ x ξ : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Rapid decay of the unnormalized Fourier integral of a smooth compactly supported function. -/
private lemma exists_bound_norm_fourier_of_hasCompactSupport_contDiff {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_supp : HasCompactSupport f)
    (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : EuclideanSpace ℝ (Fin d), 1 ≤ ‖ξ‖ →
      ‖∫ x : EuclideanSpace ℝ (Fin d),
          Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * (f x : ℂ)‖ ≤
        C * ‖ξ‖ ^ (-(M : ℝ)) := by
  have hfc_supp : HasCompactSupport (fun x ↦ (f x : ℂ)) := hf_supp.comp_left Complex.ofReal_zero
  have hfc_sm : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (f x : ℂ)) := Complex.ofRealCLM.contDiff.comp hf_smooth
  let ψ : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ := hfc_supp.toSchwartzMap hfc_sm
  let φ : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ := 𝓕 ψ
  refine ⟨(2 * Real.pi) ^ M * SchwartzMap.seminorm ℝ M 0 φ, by positivity, fun ξ hξ ↦ ?_⟩
  have hξ_pos : 0 < ‖ξ‖ := lt_of_lt_of_le one_pos hξ
  have hft : (∫ x : EuclideanSpace ℝ (Fin d),
      Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * (f x : ℂ)) = φ ((2 * Real.pi)⁻¹ • ξ) := by
    rw [show (φ : EuclideanSpace ℝ (Fin d) → ℂ) = 𝓕 (ψ : EuclideanSpace ℝ (Fin d) → ℂ) from
      SchwartzMap.fourier_coe ψ, Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [HasCompactSupport.toSchwartzMap_toFun hfc_supp hfc_sm x, smul_eq_mul]
    congr 2; rw [real_inner_smul_right]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    push_cast; field_simp [hpi]
  rw [hft, Real.rpow_neg hξ_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos hξ_pos M)]
  have hsem := SchwartzMap.norm_pow_mul_le_seminorm ℝ φ M ((2 * Real.pi)⁻¹ • ξ)
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow] at hsem
  have h2pi_pos : 0 < (2 * Real.pi) ^ M := pow_pos (mul_pos two_pos Real.pi_pos) M
  calc ‖φ ((2 * Real.pi)⁻¹ • ξ)‖ * ‖ξ‖ ^ M
      = (2 * Real.pi) ^ M * (((2 * Real.pi) ^ M)⁻¹ * ‖ξ‖ ^ M * ‖φ ((2 * Real.pi)⁻¹ • ξ)‖) := by
        field_simp [h2pi_pos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hsem h2pi_pos.le

private lemma tendsto_integral_cexp_mul_rpow_add_sq {d : ℕ} [NeZero d] {r : ℝ} {k : ℕ}
    (hs : -(d : ℝ) < r + (k : ℝ)) {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw_cont : Continuous w)
    {R : ℝ} (hR : 0 < R) (hw_supp : ∀ x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R → w x = 0)
    {B : ℝ} (hB : 0 ≤ B) (hBw : ∀ x, |w x| ≤ B * ‖x‖ ^ k) (ξ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun ε : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
          ((w x * (‖x‖ ^ 2 + ε ^ 2) ^ (r / 2) : ℝ) : ℂ))
      (nhdsWithin 0 (Ioi 0))
      (nhds (∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * ((w x * ‖x‖ ^ r : ℝ) : ℂ))) := by
  set s : ℝ := r + (k : ℝ)
  have hdom : Integrable ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).indicator
      (fun x ↦ if 0 ≤ s then (R ^ 2 + 1) ^ (s / 2) else ‖x‖ ^ s)) := by
    rw [integrable_indicator_iff Metric.isOpen_ball.measurableSet]
    by_cases hsn : 0 ≤ s
    · simp only [hsn, ↓reduceIte]; exact integrableOn_const (hs := measure_ball_lt_top.ne)
    · simp only [hsn, ↓reduceIte]
      exact TauCeti.integrableOn_norm_rpow_ball (by rwa [finrank_euclideanSpace_fin])
  have h0_ae : ({(0 : EuclideanSpace ℝ (Fin d))} : Set _)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ B * (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).indicator
      (fun y ↦ if 0 ≤ s then (R ^ 2 + 1) ^ (s / 2) else ‖y‖ ^ s) x) ?_ ?_ (hdom.const_mul _) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 < ε := hε
    exact ((by fun_prop : Continuous fun x ↦ Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ))).mul
      (Complex.continuous_ofReal.comp (hw_cont.mul ((by fun_prop : Continuous fun x ↦
        ‖x‖ ^ 2 + ε ^ 2).rpow_const fun x ↦ Or.inl (by positivity))))).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    filter_upwards [h0_ae] with x hx0
    rw [norm_cexp_neg_I_inner_mul]
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R
    · have hxR : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
      have hε0 : 0 < ε := hε.1
      have hpos : 0 < ‖x‖ ^ 2 + ε ^ 2 := by positivity
      rw [Set.indicator_of_mem hx, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
      have hk : ‖x‖ ^ k ≤ (‖x‖ ^ 2 + ε ^ 2) ^ ((k : ℝ) / 2) := by
        calc ‖x‖ ^ k = (‖x‖ ^ 2) ^ ((k : ℝ) / 2) := by
              rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x),
                ← Real.rpow_natCast ‖x‖ k]; congr 1; push_cast; ring
          _ ≤ (‖x‖ ^ 2 + ε ^ 2) ^ ((k : ℝ) / 2) :=
              Real.rpow_le_rpow (sq_nonneg _) (by nlinarith) (by positivity)
      have hbd : (‖x‖ ^ 2 + ε ^ 2) ^ (s / 2) ≤
          if 0 ≤ s then (R ^ 2 + 1) ^ (s / 2) else ‖x‖ ^ s := by
        by_cases hsn : 0 ≤ s
        · simp only [hsn, ↓reduceIte]
          exact Real.rpow_le_rpow hpos.le (by nlinarith [norm_nonneg x, hε.1, hε.2]) (by linarith)
        · simp only [hsn, ↓reduceIte]
          calc (‖x‖ ^ 2 + ε ^ 2) ^ (s / 2) ≤ (‖x‖ ^ 2) ^ (s / 2) :=
                Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos (norm_pos_iff.mpr hx0))
                  (by nlinarith) (by linarith)
            _ = ‖x‖ ^ s := by
                rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]
                congr 1; push_cast; ring
      calc |w x| * (‖x‖ ^ 2 + ε ^ 2) ^ (r / 2)
          ≤ B * (‖x‖ ^ 2 + ε ^ 2) ^ ((k : ℝ) / 2) * (‖x‖ ^ 2 + ε ^ 2) ^ (r / 2) := by
            gcongr; exact (hBw x).trans (by gcongr)
        _ = B * (‖x‖ ^ 2 + ε ^ 2) ^ (s / 2) := by
            rw [mul_assoc, ← Real.rpow_add hpos]; congr 2; dsimp [s]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hbd hB
    · rw [Set.indicator_of_notMem hx, hw_supp x hx]; simp
  · filter_upwards [h0_ae] with x hx0
    have hx2 : ‖x‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hx0)).ne'
    have harg : Tendsto (fun ε : ℝ ↦ ‖x‖ ^ 2 + ε ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds (‖x‖ ^ 2)) := by
      simpa using ((by fun_prop : Continuous fun ε : ℝ ↦ ‖x‖ ^ 2 + ε ^ 2).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    have hc := (Real.continuousAt_rpow_const (‖x‖ ^ 2) (r / 2) (Or.inl hx2)).tendsto.comp harg
    rw [show (‖x‖ ^ 2) ^ (r / 2) = ‖x‖ ^ r by
      rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]
      congr 1; push_cast; ring] at hc
    exact (Complex.continuous_ofReal.tendsto _ |>.comp (hc.const_mul (w x))).const_mul _

/-- Fourier asymptotics of smoothly cut-off gradient homogeneous kernels: for every $\alpha > -d$,
every smooth compactly supported $\zeta$ equal to $1$ on a neighborhood of $0$, every coordinate
$j \in \mathrm{Fin}\,d$, and every $M \in \mathbb{N}$, the unnormalized Fourier integral of
$\zeta(x) (\alpha + 1) \|x\|^{\alpha - 1} x_j$ agrees with
$-i c^{\nabla}_{d,\alpha} \|\xi\|^{-d-\alpha-1} \xi_j$ up to $O(\|\xi\|^{-M})$ for
$\|\xi\| \ge 1$. -/
theorem exists_bound_norm_fourier_cutoff_grad_norm_rpow_sub {d : ℕ} [NeZero d] {α : ℝ}
    (hα : -(d : ℝ) < α) {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_supp : HasCompactSupport ζ) (hζ_smooth : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζ_one : ζ =ᶠ[nhds 0] 1) (j : Fin d) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : EuclideanSpace ℝ (Fin d), 1 ≤ ‖ξ‖ →
      ‖(∫ x : EuclideanSpace ℝ (Fin d),
          Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
            ((ζ x * (α + 1) * ‖x‖ ^ (α - 1) * x j : ℝ) : ℂ)) -
        (-Complex.I * (gradHomogFourierConst d α : ℂ) *
          ((‖ξ‖ ^ (-(d : ℝ) - α - 1) * ξ j : ℝ) : ℂ))‖ ≤
        C * ‖ξ‖ ^ (-(M : ℝ)) := by
  let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
  have hej_inner : ∀ x : EuclideanSpace ℝ (Fin d), inner ℝ x ej = x j := fun x ↦ by
    simp [ej, EuclideanSpace.inner_single_right]
  have hfd_supp : HasCompactSupport (fun x ↦ fderiv ℝ ζ x ej) :=
    (hζ_supp.fderiv ℝ).comp_left (g := fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L ej) rfl
  have hfd_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ fderiv ℝ ζ x ej) :=
    (hζ_smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ fderiv ℝ ζ x ej * ‖x‖ ^ (α + 1)
  have hh_smooth : ContDiff ℝ (⊤ : ℕ∞) h := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx0 : x = 0
    · subst hx0; obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hζ_one
      refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) hδ] with y hy
      have hloc : ζ =ᶠ[nhds y] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
        exact hball (Metric.mem_ball.mp hz)
      simp [h, hloc.fderiv_eq]
    · have hnr : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ (α + 1)) x := by
        rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ (α + 1)) =
          fun y ↦ (inner ℝ y y) ^ ((α + 1) / 2) by
            ext y; rw [real_inner_self_eq_norm_sq, ← Real.rpow_natCast ‖y‖ 2,
              ← Real.rpow_mul (norm_nonneg y)]; congr 1; push_cast; ring]
        exact (Real.contDiffAt_rpow_const_of_ne (p := (α + 1) / 2) (n := (⊤ : ℕ∞))
          (by rw [real_inner_self_eq_norm_sq]
              exact (sq_pos_of_pos (norm_pos_iff.mpr hx0)).ne')).comp x
          (contDiff_inner.comp (contDiff_id.prodMk contDiff_id)).contDiffAt
      exact hfd_smooth.contDiffAt.mul hnr
  obtain ⟨C₁, hC₁, hbd₁⟩ := exists_bound_norm_fourier_cutoff_norm_rpow_sub
    (by linarith : -(d : ℝ) < α + 1) hζ_supp hζ_smooth hζ_one (M + 1)
  obtain ⟨C₂, hC₂, hbd₂⟩ := exists_bound_norm_fourier_of_hasCompactSupport_contDiff
    hfd_supp.mul_right hh_smooth M
  obtain ⟨Bζ, hBζ⟩ := hζ_smooth.continuous.bounded_above_of_compact_support hζ_supp
  obtain ⟨Bfd, hBfd⟩ := hfd_smooth.continuous.bounded_above_of_compact_support hfd_supp
  obtain ⟨R, hR_sub⟩ := hζ_supp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R' : ℝ := max R 0 + 1
  have hR'_pos : 0 < R' := by positivity
  have hsupp_ball : ∀ x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R' →
      ζ x = 0 ∧ fderiv ℝ ζ x ej = 0 := fun x hx ↦ by
    have hnot : x ∉ tsupport ζ := fun hmem ↦ hx (Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp (hR_sub hmem)).trans_lt
        (by dsimp [R']; linarith [le_max_left R 0])))
    exact ⟨image_eq_zero_of_notMem_tsupport hnot, by
      simp [image_eq_zero_of_notMem_tsupport
        (fun hm ↦ hnot (tsupport_fderiv_subset ℝ hm) : x ∉ tsupport (fderiv ℝ ζ))]⟩
  have hibp : ∀ ξ : EuclideanSpace ℝ (Fin d),
      (∫ x : EuclideanSpace ℝ (Fin d),
          Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
            ((ζ x * (α + 1) * ‖x‖ ^ (α - 1) * x j : ℝ) : ℂ)) =
        Complex.I * (ξ j : ℂ) *
          (∫ x : EuclideanSpace ℝ (Fin d),
            Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * ((ζ x * ‖x‖ ^ (α + 1) : ℝ) : ℂ)) -
        ∫ x : EuclideanSpace ℝ (Fin d),
          Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * (h x : ℂ) := fun ξ ↦ by
    have hε_ibp : ∀ ε : ℝ, 0 < ε →
        (∫ x : EuclideanSpace ℝ (Fin d),
            Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
              ((ζ x * (α + 1) * (‖x‖ ^ 2 + ε ^ 2) ^ ((α - 1) / 2) * x j : ℝ) : ℂ)) =
          Complex.I * (ξ j : ℂ) *
            (∫ x : EuclideanSpace ℝ (Fin d),
              Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
                ((ζ x * (‖x‖ ^ 2 + ε ^ 2) ^ ((α + 1) / 2) : ℝ) : ℂ)) -
          ∫ x : EuclideanSpace ℝ (Fin d),
            Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
              ((fderiv ℝ ζ x ej * (‖x‖ ^ 2 + ε ^ 2) ^ ((α + 1) / 2) : ℝ) : ℂ) := fun ε hε ↦ by
      let fε : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦
        ((ζ x * (‖x‖ ^ 2 + ε ^ 2) ^ ((α + 1) / 2) : ℝ) : ℂ)
      let g : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦
        Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ))
      have hpos : ∀ x : EuclideanSpace ℝ (Fin d), 0 < ‖x‖ ^ 2 + ε ^ 2 := fun _ ↦ by positivity
      have hrp_c : ∀ p : ℝ, Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ (‖x‖ ^ 2 + ε ^ 2) ^ p :=
        fun p ↦ (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
          ‖x‖ ^ 2 + ε ^ 2).rpow_const fun x ↦ Or.inl (hpos x).ne'
      have hfε_d : ∀ x, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦
          ζ y * (‖y‖ ^ 2 + ε ^ 2) ^ ((α + 1) / 2))
          ((‖x‖ ^ 2 + ε ^ 2) ^ ((α + 1) / 2) • fderiv ℝ ζ x +
            (ζ x * (α + 1) * (‖x‖ ^ 2 + ε ^ 2) ^ ((α - 1) / 2)) • (innerSL ℝ x)) x := fun x ↦ by
        have h1 : HasFDerivAt ζ (fderiv ℝ ζ x) x :=
          (hζ_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
        have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 + ε ^ 2)
            ((2 : ℝ) • innerSL ℝ x) x := by
          rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 + ε ^ 2) =
            fun y ↦ inner ℝ y y + ε ^ 2 by ext y; rw [real_inner_self_eq_norm_sq]]
          refine (((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).add_const (ε ^ 2)).congr_fderiv ?_
          ext v; simp [real_inner_comm]; ring
        have h3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (‖y‖ ^ 2 + ε ^ 2) ^ ((α + 1) / 2))
            (((α + 1) * (‖x‖ ^ 2 + ε ^ 2) ^ ((α - 1) / 2)) • innerSL ℝ x) x := by
          have hr : HasFDerivAt (fun u : ℝ ↦ u ^ ((α + 1) / 2))
              (((α + 1) / 2 * (‖x‖ ^ 2 + ε ^ 2) ^ ((α + 1) / 2 - 1)) •
                ContinuousLinearMap.id ℝ ℝ) (‖x‖ ^ 2 + ε ^ 2) := by
            convert (Real.hasDerivAt_rpow_const (p := (α + 1) / 2)
              (Or.inl (hpos x).ne')).hasFDerivAt using 1; ext; simp [mul_comm]
          refine (hr.comp x h2).congr_fderiv ?_
          ext v; simp [show (α + 1) / 2 - 1 = (α - 1) / 2 by ring]; ring
        convert h1.mul h3 using 1; ext v; simp; ring
      have hg_d : ∀ x, HasFDerivAt g ((-Complex.I * Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ))) •
          (Complex.ofRealCLM.comp ((innerSL ℝ).flip ξ))) x := fun x ↦ by
        have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ -Complex.I * (inner ℝ y ξ : ℂ))
            ((-Complex.I) • (Complex.ofRealCLM.comp ((innerSL ℝ).flip ξ))) x :=
          (Complex.ofRealCLM.hasFDerivAt.comp x (((innerSL ℝ).flip ξ).hasFDerivAt)).const_mul _
        have hexp : HasFDerivAt Complex.exp
            ((Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ))) • ContinuousLinearMap.id ℂ ℂ)
            (-Complex.I * (inner ℝ x ξ : ℂ)) := by
          convert (Complex.hasDerivAt_exp _).hasFDerivAt using 1; ext; simp [mul_comm]
        refine ((hexp.restrictScalars ℝ).comp x hlin).congr_fderiv ?_; ext v; simp; ring
      have hfε_fd : ∀ x, fderiv ℝ fε x ej =
          ((fderiv ℝ ζ x ej * (‖x‖ ^ 2 + ε ^ 2) ^ ((α + 1) / 2) +
            ζ x * (α + 1) * (‖x‖ ^ 2 + ε ^ 2) ^ ((α - 1) / 2) * x j : ℝ) : ℂ) := fun x ↦ by
        have hd : HasFDerivAt fε (Complex.ofRealCLM.comp _) x :=
          Complex.ofRealCLM.hasFDerivAt.comp x (hfε_d x)
        rw [hd.fderiv]; simp [hej_inner, mul_comm]
      have hg_fd : ∀ x, fderiv ℝ g x ej = -Complex.I * (ξ j : ℂ) * g x := fun x ↦ by
        rw [(hg_d x).fderiv]
        simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.flip_apply, innerSL_apply_apply, Complex.ofRealCLM_apply,
          smul_eq_mul, g]
        rw [← real_inner_comm ej ξ, hej_inner]; ring
      have hint_fg : Integrable (fun x ↦ fε x * g x) :=
        ((Complex.continuous_ofReal.comp (hζ_smooth.continuous.mul (hrp_c _))).mul
          (by fun_prop : Continuous g)).integrable_of_hasCompactSupport
          ((hζ_supp.mul_right).comp_left Complex.ofReal_zero).mul_right
      have hint_t1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
          g x * ((fderiv ℝ ζ x ej * (‖x‖ ^ 2 + ε ^ 2) ^ ((α + 1) / 2) : ℝ) : ℂ)) :=
        ((by fun_prop : Continuous g).mul (Complex.continuous_ofReal.comp
          (hfd_smooth.continuous.mul (hrp_c _)))).integrable_of_hasCompactSupport
          ((hfd_supp.mul_right).comp_left Complex.ofReal_zero).mul_left
      have hint_t2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
          g x * ((ζ x * (α + 1) * (‖x‖ ^ 2 + ε ^ 2) ^ ((α - 1) / 2) * x j : ℝ) : ℂ)) :=
        ((by fun_prop : Continuous g).mul (Complex.continuous_ofReal.comp
          (((hζ_smooth.continuous.mul continuous_const).mul (hrp_c _)).mul
            (PiLp.continuous_apply 2 _ j)))).integrable_of_hasCompactSupport
          ((hζ_supp.mul_right.mul_right.mul_right).comp_left Complex.ofReal_zero).mul_left
      have hint_fg' : Integrable (fun x ↦ fε x * fderiv ℝ g x ej) := by
        simp_rw [hg_fd]
        exact (hint_fg.const_mul (-Complex.I * (ξ j : ℂ))).congr
          (Eventually.of_forall fun _ ↦ by ring)
      have hint_f'g : Integrable (fun x ↦ fderiv ℝ fε x ej * g x) := by
        simp_rw [hfε_fd]
        exact (hint_t1.add hint_t2).congr (Eventually.of_forall fun _ ↦ by
          dsimp only [Pi.add_apply]; push_cast; ring)
      have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hint_f'g hint_fg' hint_fg
        (fun x _ ↦ (Complex.ofRealCLM.hasFDerivAt.comp x (hfε_d x)).differentiableAt)
        (fun x _ ↦ (hg_d x).differentiableAt)
      simp_rw [hg_fd, hfε_fd] at hparts
      rw [show ∫ x, fε x * (-Complex.I * (ξ j : ℂ) * g x) =
          -Complex.I * (ξ j : ℂ) * ∫ x, g x * fε x by
          rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring),
        show ∫ x, ((fderiv ℝ ζ x ej * (‖x‖ ^ 2 + ε ^ 2) ^ ((α + 1) / 2) +
            ζ x * (α + 1) * (‖x‖ ^ 2 + ε ^ 2) ^ ((α - 1) / 2) * x j : ℝ) : ℂ) * g x =
          (∫ x, g x * ((fderiv ℝ ζ x ej * (‖x‖ ^ 2 + ε ^ 2) ^ ((α + 1) / 2) : ℝ) : ℂ)) +
          ∫ x, g x * ((ζ x * (α + 1) * (‖x‖ ^ 2 + ε ^ 2) ^ ((α - 1) / 2) * x j : ℝ) : ℂ) by
          rw [← integral_add hint_t1 hint_t2]
          exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; push_cast; ring)]
        at hparts
      dsimp [fε, g] at hparts; linear_combination hparts
    have hlim_scal := tendsto_integral_cexp_mul_rpow_add_sq (r := α + 1) (k := 0)
      (by norm_num; linarith) hζ_smooth.continuous hR'_pos (fun x hx ↦ (hsupp_ball x hx).1)
      ((norm_nonneg _).trans (hBζ 0)) (fun x ↦ by simpa [Real.norm_eq_abs] using hBζ x) ξ
    have hlim_fd := tendsto_integral_cexp_mul_rpow_add_sq (r := α + 1) (k := 0)
      (by norm_num; linarith) hfd_smooth.continuous hR'_pos (fun x hx ↦ (hsupp_ball x hx).2)
      ((norm_nonneg _).trans (hBfd 0)) (fun x ↦ by simpa [Real.norm_eq_abs] using hBfd x) ξ
    have hlim_grad : Tendsto (fun ε : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
          ((ζ x * (α + 1) * (‖x‖ ^ 2 + ε ^ 2) ^ ((α - 1) / 2) * x j : ℝ) : ℂ))
        (nhdsWithin 0 (Ioi 0))
        (nhds (∫ x : EuclideanSpace ℝ (Fin d),
          Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
            ((ζ x * (α + 1) * ‖x‖ ^ (α - 1) * x j : ℝ) : ℂ))) := by
      have h0 := tendsto_integral_cexp_mul_rpow_add_sq (r := α - 1) (k := 1)
        (by push_cast; linarith) (w := fun x ↦ ζ x * (α + 1) * x j)
        ((hζ_smooth.continuous.mul continuous_const).mul (PiLp.continuous_apply 2 _ j))
        hR'_pos (fun x hx ↦ by simp [(hsupp_ball x hx).1]) (B := Bζ * |α + 1|)
        (mul_nonneg ((norm_nonneg _).trans (hBζ 0)) (abs_nonneg _))
        (fun x ↦ by
          rw [abs_mul, abs_mul, pow_one]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hBζ x)
            (abs_nonneg _)) (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j)
            (abs_nonneg _) (mul_nonneg ((norm_nonneg _).trans (hBζ 0)) (abs_nonneg _))) ξ
      refine (h0.congr' (Eventually.of_forall fun ε ↦ integral_congr_ae
        (Eventually.of_forall fun x ↦ by
        dsimp only; congr 1; push_cast; ring))).trans ?_
      rw [show ∫ x : EuclideanSpace ℝ (Fin d), Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
          ((ζ x * (α + 1) * x j * ‖x‖ ^ (α - 1) : ℝ) : ℂ) =
        ∫ x : EuclideanSpace ℝ (Fin d), Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
          ((ζ x * (α + 1) * ‖x‖ ^ (α - 1) * x j : ℝ) : ℂ) from
        integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; congr 1; push_cast; ring)]
    exact tendsto_nhds_unique hlim_grad
      (((hlim_scal.const_mul (Complex.I * (ξ j : ℂ))).sub hlim_fd).congr'
        (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact (hε_ibp ε hε).symm))
  refine ⟨C₁ + C₂, by positivity, fun ξ hξ ↦ ?_⟩
  have hξ_pos : 0 < ‖ξ‖ := lt_of_lt_of_le one_pos hξ
  rw [hibp ξ, gradHomogFourierConst_eq_neg_homogFourierConst_add_one,
    show Complex.I * (ξ j : ℂ) *
        (∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * ((ζ x * ‖x‖ ^ (α + 1) : ℝ) : ℂ)) -
      (∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * (h x : ℂ)) -
      (-Complex.I * ((-homogFourierConst d (α + 1) : ℝ) : ℂ) *
        ((‖ξ‖ ^ (-(d : ℝ) - α - 1) * ξ j : ℝ) : ℂ)) =
      Complex.I * (ξ j : ℂ) *
        ((∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * ((ζ x * ‖x‖ ^ (α + 1) : ℝ) : ℂ)) -
          ((homogFourierConst d (α + 1) * ‖ξ‖ ^ (-(d : ℝ) - (α + 1)) : ℝ) : ℂ)) -
      ∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * (h x : ℂ) by
        rw [show -(d : ℝ) - (α + 1) = -(d : ℝ) - α - 1 by ring]; push_cast; ring]
  calc _ ≤ ‖Complex.I * (ξ j : ℂ) *
          ((∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * ((ζ x * ‖x‖ ^ (α + 1) : ℝ) : ℂ)) -
            ((homogFourierConst d (α + 1) * ‖ξ‖ ^ (-(d : ℝ) - (α + 1)) : ℝ) : ℂ))‖ +
        ‖∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * (h x : ℂ)‖ := norm_sub_le _ _
    _ ≤ ‖ξ‖ * (C₁ * ‖ξ‖ ^ (-((M + 1 : ℕ) : ℝ))) + C₂ * ‖ξ‖ ^ (-(M : ℝ)) := by
        refine add_le_add ?_ (hbd₂ ξ hξ)
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
        exact mul_le_mul (PiLp.norm_apply_le ξ j) (hbd₁ ξ hξ) (norm_nonneg _) hξ_pos.le
    _ = (C₁ + C₂) * ‖ξ‖ ^ (-(M : ℝ)) := by
        have hxp : ‖ξ‖ * ‖ξ‖ ^ (-((M + 1 : ℕ) : ℝ)) = ‖ξ‖ ^ (-(M : ℝ)) := by
          rw [show ‖ξ‖ * ‖ξ‖ ^ (-((M + 1 : ℕ) : ℝ)) =
            ‖ξ‖ ^ (1 : ℝ) * ‖ξ‖ ^ (-((M + 1 : ℕ) : ℝ)) by rw [Real.rpow_one],
            ← Real.rpow_add hξ_pos]; congr 1; push_cast; ring
        rw [mul_left_comm, hxp]; ring

end MeasureTheory
