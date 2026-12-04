module

public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import PaperLib.NumericalAnalysis.Interpolation.BarycentricChebyshev.LebesgueDecayRates

/-!
# Chebyshev Spectral Decay and Coefficient–Projector Bridges

Unifies the complex Bernstein-ellipse Chebyshev expansion coefficients and Clenshaw–Curtis
projection operator from `PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse` with the
real cosine-integral Chebyshev coefficients and second-kind barycentric Lagrange interpolator from
`PaperLib.NumericalAnalysis.Interpolation.BarycentricChebyshev.LebesgueDecayRates`, and derives
geometric Bernstein-ellipse spectral decay bounds for both representations.

## Main results

* `PaperLib.NumericalAnalysis.Spectral.bernsteinChebyshevCoeff_eq_chebyshevCoeff_of_continuousOn`:
  identifies `Polynomial.Chebyshev.bernsteinChebyshevCoeff F k` with
  `NumericalAnalysis.BarycentricChebyshev.chebyshevCoeff f k` for any continuous function `f` on
  `[-1, 1]` and complex extension `F` agreeing with `f` on `[-1, 1]`.
* `PaperLib.NumericalAnalysis.Spectral.bernsteinChebyshevCoeff_eq_chebyshevCoeff`:
  analytic specialization for complex extensions `F` holomorphic on an open Bernstein ellipse
  `Complex.bernsteinEllipse ρ` (`1 < ρ`).
* `PaperLib.NumericalAnalysis.Spectral.clenshawCurtisProjector_eq_lagrangeInterpC`:
  identifies `Polynomial.Chebyshev.clenshawCurtisProjector` with
  `NumericalAnalysis.BarycentricChebyshev.lagrangeInterpC` at second-kind Chebyshev nodes.
* `PaperLib.NumericalAnalysis.Spectral.chebyshevCoeffs_analyticBernstein_geomDecay`:
  combined geometric $O(\rho^{-N})$ Bernstein-ellipse spectral decay theorem for Chebyshev
  coefficients, partial sums, and Clenshaw–Curtis interpolation, delegating to
  `Polynomial.Chebyshev`.
* `PaperLib.NumericalAnalysis.Spectral.abs_chebyshevCoeff_zero_le` and
  `PaperLib.NumericalAnalysis.Spectral.abs_chebyshevCoeff_le`:
  standalone zeroth-order and geometric $O(\rho^{-k})$ bounds for the real integral Chebyshev
  coefficients `NumericalAnalysis.BarycentricChebyshev.chebyshevCoeff`.
* `PaperLib.NumericalAnalysis.Spectral.chebyshevCoeff_analyticBernstein_geomDecay`:
  bundled geometric $O(\rho^{-k})$ decay for the real integral Chebyshev coefficients
  `NumericalAnalysis.BarycentricChebyshev.chebyshevCoeff`.

## References

* J. C. Mason and D. C. Handscomb, *Chebyshev Polynomials* (2003), Chapman & Hall/CRC, Boca Raton,
  FL, Chapters 4--6, ISBN 978-0-8493-0355-5.
* L. N. Trefethen, *Approximation Theory and Approximation Practice* (2013), Society for Industrial
  and Applied Mathematics (SIAM), Philadelphia, PA, Chapters 3, 7, and 8, ISBN 978-1-61197-239-9.

## Tags

Chebyshev series, Bernstein ellipse, Clenshaw–Curtis interpolation, spectral decay,
barycentric Lagrange interpolation
-/

public section

open scoped Polynomial

namespace PaperLib.NumericalAnalysis.Spectral

open _root_.NumericalAnalysis.BarycentricChebyshev

/-! ### 1. Coefficient and Projector Bridges -/

private lemma circleLaurentCoeff_comp_joukowsky_re {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1) 1)) {F : ℂ → ℂ}
    (hF_ext : ∀ x ∈ Set.Icc (-1 : ℝ) 1, F (x : ℂ) = (f x : ℂ)) (k : ℕ) :
    (TauCeti.circleLaurentCoeff (F ∘ Complex.joukowsky) 0 1 (k : ℤ)).re =
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) * Real.cos ((k : ℝ) * θ) := by
  have hcos_mem : ∀ θ : ℝ, Real.cos θ ∈ Set.Icc (-1 : ℝ) 1 := fun θ ↦
    ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have hf_cos : Continuous (fun θ : ℝ ↦ f (Real.cos θ)) :=
    hf.comp_continuous Real.continuous_cos hcos_mem
  let g : ℝ → ℂ := fun θ ↦
    (f (Real.cos θ) : ℂ) * Complex.exp (-(((k : ℝ) * θ : ℝ) : ℂ) * Complex.I)
  have hg_cont : Continuous g :=
    (Complex.continuous_ofReal.comp hf_cos).mul <|
      Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).neg).mul
          continuous_const)
  -- Step 1: Parametrize the unit-circle integral via θ ↦ exp (θ * I) and J(e^{iθ}) = cos θ.
  have hint_eq : (∮ z in C(0, 1), (z - 0) ^ (-(k : ℤ) - 1) • (F ∘ Complex.joukowsky) z) =
      Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
    rw [← intervalIntegral.integral_const_mul]
    simp only [circleIntegral]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [deriv_circleMap, circleMap_zero, Complex.ofReal_one, one_mul, sub_zero,
      Function.comp_apply, Complex.joukowsky_exp_ofReal_mul_I, hF_ext _ (hcos_mem θ),
      smul_eq_mul, smul_eq_mul]
    have hpow : Complex.exp ((θ : ℂ) * Complex.I) ^ (-(k : ℤ) - 1) *
        Complex.exp ((θ : ℂ) * Complex.I) =
        Complex.exp (-(((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      rw [← zpow_add_one₀ (Complex.exp_ne_zero _), sub_add_cancel, ← Complex.exp_int_mul]
      congr 1
      push_cast
      ring
    dsimp only [g]
    calc Complex.exp ((θ : ℂ) * Complex.I) * Complex.I *
          (Complex.exp ((θ : ℂ) * Complex.I) ^ (-(k : ℤ) - 1) * (f (Real.cos θ) : ℂ))
        = Complex.I * ((f (Real.cos θ) : ℂ) *
            (Complex.exp ((θ : ℂ) * Complex.I) ^ (-(k : ℤ) - 1) *
              Complex.exp ((θ : ℂ) * Complex.I))) := by ring
      _ = Complex.I * ((f (Real.cos θ) : ℂ) *
            Complex.exp (-(((k : ℝ) * θ : ℝ) : ℂ) * Complex.I)) := by rw [hpow]
  have hpref :
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Complex.I = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
    push_cast
    field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [TauCeti.circleLaurentCoeff_def, hint_eq, smul_eq_mul, ← mul_assoc, hpref,
    Complex.re_ofReal_mul]
  -- Step 2: Commute real-part extraction with the interval integral over [0, 2π].
  have hre_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ).re =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f (Real.cos θ) * Real.cos ((k : ℝ) * θ) := by
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))
    rw [Complex.reCLM_apply] at hcomm
    rw [← hcomm]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [Complex.reCLM_apply, g, Complex.re_ofReal_mul]
    rw [show -(((k : ℝ) * θ : ℝ) : ℂ) * Complex.I =
        (((-((k : ℝ) * θ) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  rw [hre_int]
  -- Step 3: Fold the [π, 2π] half-period integral onto [0, π] via θ ↦ 2π - θ.
  let h : ℝ → ℝ := fun θ ↦ f (Real.cos θ) * Real.cos ((k : ℝ) * θ)
  have hh_cont : Continuous h :=
    hf_cos.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hsplit : ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ =
      (∫ θ in (0 : ℝ)..Real.pi, h θ) + ∫ θ in Real.pi..(2 * Real.pi), h θ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable 0 Real.pi)
      (hh_cont.intervalIntegrable Real.pi (2 * Real.pi))).symm
  have hfold : ∫ θ in Real.pi..(2 * Real.pi), h θ = ∫ θ in (0 : ℝ)..Real.pi, h θ := by
    have hsub := intervalIntegral.integral_comp_sub_left h (2 * Real.pi)
      (a := (0 : ℝ)) (b := Real.pi)
    rw [show 2 * Real.pi - Real.pi = Real.pi by ring, sub_zero] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [h]
    rw [Real.cos_two_pi_sub]
    congr 1
    rw [show (k : ℝ) * (2 * Real.pi - θ) = -((k : ℝ) * θ) + (k : ℕ) * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_neg]
  change (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ =
    (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, h θ
  rw [hsplit, hfold]
  field_simp [Real.pi_ne_zero]
  ring

private lemma continuousOn_Icc_of_differentiableOn_bernsteinEllipse {ρ : ℝ} (hρ : 1 < ρ)
    {f : ℝ → ℝ} {F : ℂ → ℂ} (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ x ∈ Set.Icc (-1 : ℝ) 1, F (x : ℂ) = (f x : ℂ)) :
    ContinuousOn f (Set.Icc (-1) 1) := by
  have hre : ContinuousOn (fun x : ℝ ↦ (F (x : ℂ)).re) (Set.Icc (-1) 1) :=
    Complex.continuous_re.comp_continuousOn <|
      hF_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn fun x hx ↦
        Complex.ofReal_Icc_subset_bernsteinEllipse hρ ⟨x, hx, rfl⟩
  exact hre.congr fun x hx ↦ by dsimp only; rw [hF_ext x hx, Complex.ofReal_re]

/-- Identification of the Bernstein–Chebyshev Laurent coefficients
`Polynomial.Chebyshev.bernsteinChebyshevCoeff` with the real cosine-integral Chebyshev coefficients
`NumericalAnalysis.BarycentricChebyshev.chebyshevCoeff` for any continuous function `f` on `[-1, 1]`
and complex extension `F` agreeing with `f` on `[-1, 1]`. -/
theorem bernsteinChebyshevCoeff_eq_chebyshevCoeff_of_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1) 1)) {F : ℂ → ℂ}
    (hF_ext : ∀ x ∈ Set.Icc (-1 : ℝ) 1, F (x : ℂ) = (f x : ℂ)) (k : ℕ) :
    Polynomial.Chebyshev.bernsteinChebyshevCoeff F k = chebyshevCoeff f k := by
  rw [Polynomial.Chebyshev.bernsteinChebyshevCoeff_def, chebyshevCoeff_def]
  split_ifs with hk
  · subst hk
    simpa using circleLaurentCoeff_comp_joukowsky_re hf hF_ext 0
  · rw [circleLaurentCoeff_comp_joukowsky_re hf hF_ext k]
    ring

/-- Identification of `Polynomial.Chebyshev.bernsteinChebyshevCoeff` with
`NumericalAnalysis.BarycentricChebyshev.chebyshevCoeff` under complex differentiability on an open
Bernstein ellipse `Complex.bernsteinEllipse ρ` (`1 < ρ`) extending a real function `f` on
`[-1, 1]`. -/
theorem bernsteinChebyshevCoeff_eq_chebyshevCoeff {ρ : ℝ} (hρ : 1 < ρ) {f : ℝ → ℝ}
    {F : ℂ → ℂ} (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ x ∈ Set.Icc (-1 : ℝ) 1, F (x : ℂ) = (f x : ℂ)) (k : ℕ) :
    Polynomial.Chebyshev.bernsteinChebyshevCoeff F k = chebyshevCoeff f k :=
  bernsteinChebyshevCoeff_eq_chebyshevCoeff_of_continuousOn
    (continuousOn_Icc_of_differentiableOn_bernsteinEllipse hρ hF_diff hF_ext) hF_ext k

/-- Identification of `Polynomial.Chebyshev.clenshawCurtisProjector` with
`NumericalAnalysis.BarycentricChebyshev.lagrangeInterpC` on the second-kind Chebyshev nodes
`NumericalAnalysis.BarycentricChebyshev.chebyshevNodeSecond`. -/
theorem clenshawCurtisProjector_eq_lagrangeInterpC (N : ℕ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    Polynomial.Chebyshev.clenshawCurtisProjector N f =
      lagrangeInterpC (chebyshevNodeSecond N) (chebyshevNodeSecond_mem_Icc N) f := by
  have hnodes : Polynomial.Chebyshev.clenshawCurtisNode N = chebyshevNodeSecond N := by
    funext j
    rw [Polynomial.Chebyshev.clenshawCurtisNode_eq_cos, chebyshevNodeSecond_def]
  rw [Polynomial.Chebyshev.clenshawCurtisProjector_def, Lagrange.nodalProjector_def,
    lagrangeInterpC_def]
  simp only [hnodes]

/-! ### 2. Bernstein-Ellipse Geometric Spectral Decay -/

/-- **Geometric spectral decay on Bernstein ellipses** ($\rho > 1$): if
$f \in C([-1, 1], \mathbb{R})$ extends holomorphically to `Complex.bernsteinEllipse ρ` with
$|F| \le M$, then its Chebyshev coefficients, partial-sum errors, and Clenshaw–Curtis interpolation
errors all decay geometrically as $O(\rho^{-N})$. -/
theorem chebyshevCoeffs_analyticBernstein_geomDecay {ρ M : ℝ} (hρ : 1 < ρ)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ x : Set.Icc (-1 : ℝ) 1, F (x.1 : ℂ) = (f x : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M) :
    |Polynomial.Chebyshev.bernsteinChebyshevCoeff F 0| ≤ M ∧
    (∀ k : ℕ, 1 ≤ k →
      |Polynomial.Chebyshev.bernsteinChebyshevCoeff F k| ≤ 2 * M / ρ ^ k) ∧
    (∀ N : ℕ,
      ‖f - (Polynomial.Chebyshev.bernsteinChebyshevPartialSum F N).toContinuousMapOn
        (Set.Icc (-1 : ℝ) 1)‖ ≤ (2 * M / (ρ - 1)) / ρ ^ N) ∧
    (∀ N : ℕ, 1 ≤ N →
      ‖f - Polynomial.Chebyshev.clenshawCurtisProjector N f‖ ≤ (4 * M / (ρ - 1)) / ρ ^ N) := by
  refine ⟨Polynomial.Chebyshev.abs_bernsteinChebyshevCoeff_zero_le hρ f hF_diff hF_ext hF_bound,
    fun k hk ↦ ?_, fun N ↦ ?_, fun N hN ↦ ?_⟩
  · exact (Polynomial.Chebyshev.abs_bernsteinChebyshevCoeff_le hρ f hF_diff hF_ext hF_bound
      hk).trans_eq (by rw [zpow_neg, zpow_natCast, div_eq_mul_inv])
  · exact (Polynomial.Chebyshev.norm_sub_bernsteinChebyshevPartialSum_le hρ f hF_diff hF_ext
      hF_bound N).trans_eq (by rw [zpow_neg, zpow_natCast]; ring)
  · exact (Polynomial.Chebyshev.norm_sub_clenshawCurtisProjector_le hρ f hF_diff hF_ext
      hF_bound hN).trans_eq (by rw [zpow_neg, zpow_natCast]; ring)

/-- Zeroth-order Bernstein-ellipse bound $|a_0| \le M$ for the real cosine-integral Chebyshev
coefficient `NumericalAnalysis.BarycentricChebyshev.chebyshevCoeff f 0`. -/
theorem abs_chebyshevCoeff_zero_le {ρ M : ℝ} (hρ : 1 < ρ)
    {f : ℝ → ℝ} {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ x ∈ Set.Icc (-1 : ℝ) 1, F (x : ℂ) = (f x : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M) :
    |chebyshevCoeff f 0| ≤ M := by
  have hf_cont : ContinuousOn f (Set.Icc (-1) 1) :=
    continuousOn_Icc_of_differentiableOn_bernsteinEllipse hρ hF_diff hF_ext
  let fc : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ f x.1, hf_cont.comp_continuous continuous_subtype_val fun x ↦ x.2⟩
  rw [← bernsteinChebyshevCoeff_eq_chebyshevCoeff hρ hF_diff hF_ext 0]
  exact Polynomial.Chebyshev.abs_bernsteinChebyshevCoeff_zero_le hρ fc hF_diff
    (fun x ↦ hF_ext x.1 x.2) hF_bound

/-- Geometric $O(\rho^{-k})$ decay $|a_k| \le 2M / \rho^k$ (`1 ≤ k`) for the real cosine-integral
Chebyshev coefficients `NumericalAnalysis.BarycentricChebyshev.chebyshevCoeff f k`. -/
theorem abs_chebyshevCoeff_le {ρ M : ℝ} (hρ : 1 < ρ)
    {f : ℝ → ℝ} {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ x ∈ Set.Icc (-1 : ℝ) 1, F (x : ℂ) = (f x : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M)
    {k : ℕ} (hk : 1 ≤ k) :
    |chebyshevCoeff f k| ≤ 2 * M / ρ ^ k := by
  have hf_cont : ContinuousOn f (Set.Icc (-1) 1) :=
    continuousOn_Icc_of_differentiableOn_bernsteinEllipse hρ hF_diff hF_ext
  let fc : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ f x.1, hf_cont.comp_continuous continuous_subtype_val fun x ↦ x.2⟩
  rw [← bernsteinChebyshevCoeff_eq_chebyshevCoeff hρ hF_diff hF_ext k]
  exact (Polynomial.Chebyshev.abs_bernsteinChebyshevCoeff_le hρ fc hF_diff
    (fun x ↦ hF_ext x.1 x.2) hF_bound hk).trans_eq
    (by rw [zpow_neg, zpow_natCast, div_eq_mul_inv])

/-- Geometric $O(\rho^{-k})$ decay of the real cosine-integral Chebyshev coefficients
`NumericalAnalysis.BarycentricChebyshev.chebyshevCoeff` for any function
$f : \mathbb{R} \to \mathbb{R}$ admitting a bounded holomorphic extension $F$ on
`Complex.bernsteinEllipse ρ` ($\rho > 1$). -/
theorem chebyshevCoeff_analyticBernstein_geomDecay {ρ M : ℝ} (hρ : 1 < ρ)
    {f : ℝ → ℝ} {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ x ∈ Set.Icc (-1 : ℝ) 1, F (x : ℂ) = (f x : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M) :
    |chebyshevCoeff f 0| ≤ M ∧
    (∀ k : ℕ, 1 ≤ k → |chebyshevCoeff f k| ≤ 2 * M / ρ ^ k) :=
  ⟨Spectral.abs_chebyshevCoeff_zero_le hρ hF_diff hF_ext hF_bound,
    fun _ hk ↦ Spectral.abs_chebyshevCoeff_le hρ hF_diff hF_ext hF_bound hk⟩

end PaperLib.NumericalAnalysis.Spectral

end
