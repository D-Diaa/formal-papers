module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra
public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaWolffDuality
public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.Ring

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Analysis.Complex.Conformal.Montel.Basic
import TauCeti.Analysis.Complex.Poisson.Basic
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.Complex.Poisson.Series
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.MeasureTheory.Function.L1Space.Dual

/-!
# Two-Generator Carleson Corona Theorem on the Open Unit Disc (under standard Lean axioms)

Building on Wolff's $H^1$-duality estimate
(`PaperLib.Analysis.CoronaCauchyBeltrami.CoronaWolffDuality`), this module proves the
two-generator Carleson Corona Theorem on the open unit disc under standard Lean axioms (no
`megatheorem` axioms):

1. **Hahn–Banach & $L^1$–$L^\infty$ duality** (`exists_lInfty_agreeing_on_poly_zero`): extracts
   `b̃ ∈ L^∞(0, 2π)` with `‖b̃‖_∞ ≤ C` matching `b₀(e^{iθ})` against every positive Fourier mode
   `e^{i(n+1)θ}`.
2. **Holomorphic Poisson extension** (`exists_holo_poisson_eq_of_moments_zero`): constructs a
   holomorphic function `H` on `ball 0 1` equal to the Poisson integral of `b₀(e^{iθ}) - b̃(θ)`.
3. **Smooth-boundary Corona theorem** (`exists_corona_pair_of_ball_gt_one`): corrects
   `φ_j = conj f_j / (|f₁|^2 + |f₂|^2)` by `b = b₀ - H` and applies the maximum modulus principle.
4. **Montel normal-family exhaustion** (`carleson_corona_ball_pair` and
   `isInvertiblePair_of_coronaPair_lowerBound`): removes the larger-disc hypothesis to yield the
   full two-generator Carleson Corona Theorem for `HInftyBanachAlg (ball (0 : ℂ) 1)`.
-/

public section

open Set Metric Filter MeasureTheory Complex TauCeti Polynomial
open scoped ComplexConjugate Topology Real Interval ENNReal NNReal

namespace Complex

namespace CoronaWolff

/-! ### Section 1: Hahn–Banach / $L^\infty$ duality and holomorphic Poisson correction -/

/-- Auxiliary finite-measure version of the Hahn–Banach / $L^1$–$L^\infty$ duality step. -/
private theorem exists_lInfty_agreeing_on_poly_zero_aux
    {b₀ : ℂ → ℂ} {C : ℝ} (hC_nn : 0 ≤ C)
    (hb₀_cont : ContinuousOn b₀ (closedBall 0 1))
    (hb₀_bound : ∀ P : Polynomial ℂ, P.eval 0 = 0 →
      ‖∫ θ in (0 : ℝ)..(2 * π),
          b₀ (Complex.exp (θ * I)) * P.eval (Complex.exp (θ * I))‖ ≤
        C * ∫ θ in (0 : ℝ)..(2 * π), ‖P.eval (Complex.exp (θ * I))‖)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ_eq : μ = volume.restrict (Ioc (0 : ℝ) (2 * π))) :
    ∃ bt : ℝ → ℂ, AEStronglyMeasurable bt μ ∧ (∀ᵐ θ ∂μ, ‖bt θ‖ ≤ C) ∧
      ∀ n : ℕ, ∫ θ in (0 : ℝ)..(2 * π),
        (b₀ (Complex.exp (θ * I)) - bt θ) * (Complex.exp (θ * I)) ^ (n + 1) = 0 := by
  obtain ⟨Mb, hMb⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hb₀_cont
  have hb₀_c : Continuous (fun θ : ℝ ↦ b₀ (Complex.exp (θ * I))) :=
    hb₀_cont.comp_continuous (by fun_prop) fun θ ↦ by simp
  have hb₀_memLp : MemLp (fun θ : ℝ ↦ b₀ (Complex.exp (θ * I))) ∞ μ :=
    memLp_top_of_bound hb₀_c.aestronglyMeasurable Mb (ae_of_all _ fun θ ↦ hMb _ (by simp))
  let Λ₀ : StrongDual ℂ (Lp ℂ 1 μ) :=
    MeasureTheory.Lp.toDual ℂ μ ∞ 1 (hb₀_memLp.toLp (fun θ ↦ b₀ (Complex.exp (θ * I))))
  let e_fn : ℕ → ℝ → ℂ := fun n θ ↦ (Complex.exp (θ * I)) ^ (n + 1)
  have he_memLp : ∀ n : ℕ, MemLp (e_fn n) 1 μ := fun n ↦ by
    rw [memLp_one_iff_integrable]
    have hcont : Continuous (e_fn n) := by fun_prop
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 (ae_of_all _ fun θ ↦ ?_)
    simp [e_fn]
  let e : ℕ → Lp ℂ 1 μ := fun n ↦ (he_memLp n).toLp (e_fn n)
  let S : Submodule ℂ (Lp ℂ 1 μ) := Submodule.span ℂ (Set.range e)
  have hS_poly : ∀ x ∈ S, ∃ P : Polynomial ℂ, P.eval 0 = 0 ∧
      (x : ℝ → ℂ) =ᵐ[μ] (fun θ ↦ P.eval (Complex.exp (θ * I))) := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨n, rfl⟩
      refine ⟨Polynomial.X ^ (n + 1), by simp, ?_⟩
      filter_upwards [(he_memLp n).coeFn_toLp] with θ hθ
      simpa [e_fn] using hθ
    · refine ⟨0, by simp, ?_⟩
      filter_upwards [Lp.coeFn_zero ℂ 1 μ] with θ hθ
      simp only [Polynomial.eval_zero]
      exact hθ
    · rintro y z _ _ ⟨P, hP0, hPy⟩ ⟨Q, hQ0, hQz⟩
      refine ⟨P + Q, by simp [hP0, hQ0], ?_⟩
      filter_upwards [Lp.coeFn_add y z, hPy, hQz] with θ hadd hy hz
      simp only [Polynomial.eval_add]
      rw [hadd, Pi.add_apply, hy, hz]
    · rintro c y _ ⟨P, hP0, hPy⟩
      refine ⟨Polynomial.C c * P, by simp [hP0], ?_⟩
      filter_upwards [Lp.coeFn_smul c y, hPy] with θ hsmul hy
      simp only [Polynomial.eval_mul, Polynomial.eval_C]
      rw [hsmul, Pi.smul_apply, smul_eq_mul, hy]
  have hS_bound : ∀ x ∈ S, ‖Λ₀ x‖ ≤ C * ‖x‖ := fun x hx ↦ by
    obtain ⟨P, hP0, hPx⟩ := hS_poly x hx
    have hΛ_eq : Λ₀ x = ∫ θ in (0 : ℝ)..(2 * π),
        b₀ (Complex.exp (θ * I)) * P.eval (Complex.exp (θ * I)) := by
      dsimp only [Λ₀]
      rw [MeasureTheory.Lp.toDual_apply, intervalIntegral.integral_of_le (by positivity)]
      rw [← hμ_eq]
      refine integral_congr_ae ?_
      filter_upwards [hb₀_memLp.coeFn_toLp, hPx] with θ hb hxθ
      rw [hb, hxθ]
    have hnorm_eq : ‖x‖ = ∫ θ in (0 : ℝ)..(2 * π), ‖P.eval (Complex.exp (θ * I))‖ := by
      rw [L1.norm_eq_integral_norm, intervalIntegral.integral_of_le (by positivity), ← hμ_eq]
      refine integral_congr_ae ?_
      filter_upwards [hPx] with θ hxθ
      rw [hxθ]
    rw [hΛ_eq, hnorm_eq]
    exact hb₀_bound P hP0
  let ΛS : StrongDual ℂ S := Λ₀.comp S.subtypeL
  have hΛS_norm : ‖ΛS‖ ≤ C :=
    ContinuousLinearMap.opNorm_le_bound ΛS hC_nn fun x ↦ by
      simpa [ΛS] using hS_bound x.1 x.2
  obtain ⟨Λ_ext, hΛ_ext_eq, hΛ_ext_norm⟩ := exists_extension_norm_eq S ΛS
  let b_lp : Lp ℂ ∞ μ := (MeasureTheory.Lp.dualOneEquiv ℂ μ).symm Λ_ext
  have hb_norm : ‖b_lp‖ ≤ C := by
    have heq : ‖b_lp‖ = ‖Λ_ext‖ := (MeasureTheory.Lp.dualOneEquiv ℂ μ).symm.norm_map Λ_ext
    linarith
  have hb_ae : ∀ᵐ θ ∂μ, ‖b_lp θ‖ ≤ C := by
    have hlt : eLpNorm (b_lp : ℝ → ℂ) ∞ μ < ∞ := Lp.eLpNorm_lt_top b_lp
    have hdef : ‖b_lp‖ = (eLpNorm (b_lp : ℝ → ℂ) ∞ μ).toReal := Lp.norm_def b_lp
    have hess : eLpNorm (b_lp : ℝ → ℂ) ∞ μ = eLpNormEssSup (b_lp : ℝ → ℂ) μ :=
      eLpNorm_exponent_top (Lp.aestronglyMeasurable b_lp)
    filter_upwards [eNorm_ae_le_eLpNormEssSup (b_lp : ℝ → ℂ) μ] with θ hθ
    rw [← hess] at hθ
    have hle_ofReal : ‖b_lp θ‖ₑ ≤ ENNReal.ofReal C := by
      calc ‖b_lp θ‖ₑ ≤ eLpNorm (b_lp : ℝ → ℂ) ∞ μ := hθ
        _ = ENNReal.ofReal (eLpNorm (b_lp : ℝ → ℂ) ∞ μ).toReal :=
            (ENNReal.ofReal_toReal hlt.ne).symm
        _ = ENNReal.ofReal ‖b_lp‖ := by rw [hdef]
        _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hb_norm
    rw [← ofReal_norm] at hle_ofReal
    exact (ENNReal.ofReal_le_ofReal_iff hC_nn).mp hle_ofReal
  refine ⟨(b_lp : ℝ → ℂ), Lp.aestronglyMeasurable b_lp, hb_ae, fun n ↦ ?_⟩
  have hen_mem : e n ∈ S := Submodule.subset_span ⟨n, rfl⟩
  have hagree : ∫ θ, b_lp θ * e_fn n θ ∂μ = ∫ θ, b₀ (Complex.exp (θ * I)) * e_fn n θ ∂μ := by
    have h1 : ∫ θ, b_lp θ * (e n) θ ∂μ = Λ_ext (e n) :=
      MeasureTheory.Lp.integral_dualOneEquiv_symm_mul Λ_ext (e n)
    have h2 : Λ_ext (e n) = Λ₀ (e n) := hΛ_ext_eq ⟨e n, hen_mem⟩
    have h3 : Λ₀ (e n) = ∫ θ, b₀ (Complex.exp (θ * I)) * (e n) θ ∂μ := by
      dsimp only [Λ₀]
      rw [MeasureTheory.Lp.toDual_apply]
      refine integral_congr_ae ?_
      filter_upwards [hb₀_memLp.coeFn_toLp] with θ hθ
      rw [hθ]
    calc ∫ θ, b_lp θ * e_fn n θ ∂μ
        = ∫ θ, b_lp θ * (e n) θ ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [(he_memLp n).coeFn_toLp] with θ hθ
          rw [hθ]
      _ = ∫ θ, b₀ (Complex.exp (θ * I)) * (e n) θ ∂μ := by rw [h1, h2, h3]
      _ = ∫ θ, b₀ (Complex.exp (θ * I)) * e_fn n θ ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [(he_memLp n).coeFn_toLp] with θ hθ
          rw [hθ]
  have hint_b₀ : Integrable (fun θ : ℝ ↦ b₀ (Complex.exp (θ * I)) * e_fn n θ) μ := by
    have hcont : Continuous (fun θ : ℝ ↦ b₀ (Complex.exp (θ * I)) * e_fn n θ) :=
      hb₀_c.mul (by fun_prop)
    refine Integrable.of_bound hcont.aestronglyMeasurable Mb (ae_of_all _ fun θ ↦ ?_)
    rw [norm_mul, show ‖e_fn n θ‖ = 1 by simp [e_fn], mul_one]
    exact hMb _ (by simp)
  have hint_blp : Integrable (fun θ : ℝ ↦ b_lp θ * e_fn n θ) μ := by
    refine Integrable.of_bound
      ((Lp.aestronglyMeasurable b_lp).mul (by fun_prop : Continuous (e_fn n)).aestronglyMeasurable)
      C ?_
    filter_upwards [hb_ae] with θ hθ
    rw [norm_mul, show ‖e_fn n θ‖ = 1 by simp [e_fn], mul_one]
    exact hθ
  rw [intervalIntegral.integral_of_le (by positivity), ← hμ_eq]
  have hsub : (fun θ : ℝ ↦ (b₀ (Complex.exp (θ * I)) - b_lp θ) * e_fn n θ) =
      fun θ : ℝ ↦ b₀ (Complex.exp (θ * I)) * e_fn n θ - b_lp θ * e_fn n θ := by
    ext θ; ring
  change ∫ θ, (b₀ (Complex.exp (θ * I)) - b_lp θ) * e_fn n θ ∂μ = 0
  rw [hsub, integral_sub hint_b₀ hint_blp, hagree, sub_self]

/-- Hahn–Banach / $L^1$–$L^\infty$ duality wrapper on `volume.restrict (Ioc 0 (2 * π))`. -/
theorem exists_lInfty_agreeing_on_poly_zero
    {b₀ : ℂ → ℂ} {C : ℝ} (hC_nn : 0 ≤ C)
    (hb₀_cont : ContinuousOn b₀ (closedBall 0 1))
    (hb₀_bound : ∀ P : Polynomial ℂ, P.eval 0 = 0 →
      ‖∫ θ in (0 : ℝ)..(2 * π),
          b₀ (Complex.exp (θ * I)) * P.eval (Complex.exp (θ * I))‖ ≤
        C * ∫ θ in (0 : ℝ)..(2 * π), ‖P.eval (Complex.exp (θ * I))‖) :
    ∃ bt : ℝ → ℂ, AEStronglyMeasurable bt (volume.restrict (Ioc (0 : ℝ) (2 * π))) ∧
      (∀ᵐ θ ∂(volume.restrict (Ioc (0 : ℝ) (2 * π))), ‖bt θ‖ ≤ C) ∧
      ∀ n : ℕ, ∫ θ in (0 : ℝ)..(2 * π),
        (b₀ (Complex.exp (θ * I)) - bt θ) * (Complex.exp (θ * I)) ^ (n + 1) = 0 := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * π))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  exact @exists_lInfty_agreeing_on_poly_zero_aux b₀ C hC_nn hb₀_cont hb₀_bound
    (volume.restrict (Ioc (0 : ℝ) (2 * π))) hfin rfl

/-- Complex Fourier series of the Poisson kernel on the unit circle. -/
private theorem poissonKernel_eq_tsum_add_tsum {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (θ : ℝ) :
    (poissonKernel 0 z (Complex.exp (θ * I)) : ℂ) =
      (∑' n : ℕ, (z * Complex.exp (-(θ * I))) ^ n) +
        (∑' n : ℕ, (conj z * Complex.exp (θ * I)) ^ (n + 1)) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hlt : ‖z - 0‖ < ‖Complex.exp (θ * I) - 0‖ := by
    simpa [Complex.norm_exp_ofReal_mul_I] using hz1
  have hsum := Complex.ofRealCLM.hasSum (TauCeti.hasSum_poissonKernel hlt)
  have hq : z / Complex.exp (θ * I) = z * Complex.exp (-(θ * I)) := by
    rw [div_eq_mul_inv, Complex.exp_neg]
  have hq_conj : conj (z * Complex.exp (-(θ * I))) = conj z * Complex.exp (θ * I) := by
    rw [map_mul, ← Complex.exp_conj]
    congr 2
    simp [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have hterm : ∀ n : ℕ,
      (Complex.ofRealCLM (2 * (((z - 0) / (Complex.exp (θ * I) - 0)) ^ (n + 1)).re)) =
        (z * Complex.exp (-(θ * I))) ^ (n + 1) + (conj z * Complex.exp (θ * I)) ^ (n + 1) := by
    intro n
    simp only [sub_zero, hq, Complex.ofRealCLM_apply]
    have hre := Complex.add_conj ((z * Complex.exp (-(θ * I))) ^ (n + 1))
    rw [map_pow, hq_conj] at hre
    exact hre.symm
  have hq_norm : ‖z * Complex.exp (-(θ * I))‖ < 1 := by
    rw [norm_mul, show -(θ * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hz1
  have hqc_norm : ‖conj z * Complex.exp (θ * I)‖ < 1 := by
    rw [norm_mul, Complex.norm_conj, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hz1
  have hs1 : Summable (fun n : ℕ ↦ (z * Complex.exp (-(θ * I))) ^ n) :=
    summable_geometric_of_norm_lt_one hq_norm
  have hs1' : Summable (fun n : ℕ ↦ (z * Complex.exp (-(θ * I))) ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hs1
  have hs2' : Summable (fun n : ℕ ↦ (conj z * Complex.exp (θ * I)) ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_norm_lt_one hqc_norm)
  have hsum_eq : (poissonKernel 0 z (Complex.exp (θ * I)) : ℂ) - 1 =
      (∑' n : ℕ, (z * Complex.exp (-(θ * I))) ^ (n + 1)) +
        (∑' n : ℕ, (conj z * Complex.exp (θ * I)) ^ (n + 1)) := by
    have h1 := hsum.tsum_eq
    simp_rw [hterm] at h1
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_sub, Complex.ofReal_one] at h1
    rw [← h1]
    exact hs1'.tsum_add hs2'
  have hshift : (∑' n : ℕ, (z * Complex.exp (-(θ * I))) ^ n) =
      1 + ∑' n : ℕ, (z * Complex.exp (-(θ * I))) ^ (n + 1) := by
    simpa [pow_zero] using hs1.tsum_eq_zero_add
  linear_combination hsum_eq - hshift

/-- If a bounded measurable boundary function `h` on `(0, 2π)` has all positive Fourier moments
vanishing, then its Poisson integral on `ball 0 1` is holomorphic. -/
theorem exists_holo_poisson_eq_of_moments_zero {h : ℝ → ℂ} {M : ℝ} (hM_nn : 0 ≤ M)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Ioc (0 : ℝ) (2 * π))))
    (hh_ae : ∀ᵐ θ ∂(volume.restrict (Ioc (0 : ℝ) (2 * π))), ‖h θ‖ ≤ M)
    (hh_mom : ∀ n : ℕ, ∫ θ in (0 : ℝ)..(2 * π), h θ * (Complex.exp (θ * I)) ^ (n + 1) = 0) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        H z = (2 * π : ℝ)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π),
          (poissonKernel 0 z (Complex.exp (θ * I)) : ℂ) * h θ := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  have hμ_univ : μ.real univ = 2 * π := by
    simp [μ, Measure.real, Real.volume_Ioc, Real.pi_nonneg]
  let c : ℕ → ℂ := fun n ↦
    ((2 * π : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), h θ * (Complex.exp (-(θ * I))) ^ n
  have hc_bound : ∀ n : ℕ, ‖c n‖ ≤ M := fun n ↦ by
    dsimp only [c]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      intervalIntegral.integral_of_le (by positivity)]
    have hint_le : ‖∫ θ, h θ * (Complex.exp (-(θ * I))) ^ n ∂μ‖ ≤ M * μ.real univ := by
      refine norm_integral_le_of_norm_le_const ?_
      filter_upwards [hh_ae] with θ hθ
      have hexp1 : ‖Complex.exp (-(θ * I))‖ = 1 := by
        rw [show -(θ * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_pow, hexp1, one_pow, mul_one]
      exact hθ
    rw [hμ_univ] at hint_le
    calc (2 * π)⁻¹ * ‖∫ θ, h θ * (Complex.exp (-(θ * I))) ^ n ∂μ‖
        ≤ (2 * π)⁻¹ * (M * (2 * π)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = M := by field_simp [Real.pi_ne_zero]
  let H : ℂ → ℂ := fun z ↦ ∑' n : ℕ, c n * z ^ n
  have hH_diff : DifferentiableOn ℂ H (ball 0 1) := by
    intro z hz
    let r : ℝ := (‖z‖ + 1) / 2
    have hz_lt : ‖z‖ < r := by dsimp only [r]; linarith [mem_ball_zero_iff.mp hz]
    have hr_lt : r < 1 := by dsimp only [r]; linarith [mem_ball_zero_iff.mp hz]
    have hr_nn : 0 ≤ r := by dsimp only [r]; linarith [norm_nonneg z]
    have hdiff_r : DifferentiableOn ℂ H (ball 0 r) := by
      refine differentiableOn_tsum_of_summable_norm (u := fun n : ℕ ↦ M * r ^ n)
        ((summable_geometric_of_lt_one hr_nn hr_lt).mul_left M)
        (fun n ↦ by fun_prop) isOpen_ball fun n w hw ↦ ?_
      rw [norm_mul, norm_pow]
      exact mul_le_mul (hc_bound n)
        (pow_le_pow_left₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw).le n)
        (by positivity) hM_nn
    exact (hdiff_r.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz_lt))).differentiableWithinAt
  refine ⟨H, hH_diff, fun z hz ↦ ?_⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  -- Swap integral and `tsum` on `μ` for both geometric series.
  let F₁ : ℕ → ℝ → ℂ := fun n θ ↦ h θ * (z * Complex.exp (-(θ * I))) ^ n
  let F₂ : ℕ → ℝ → ℂ := fun n θ ↦ h θ * (conj z * Complex.exp (θ * I)) ^ (n + 1)
  have hF₁_int : ∀ n : ℕ, Integrable (F₁ n) μ := fun n ↦ by
    have hcont : Continuous (fun θ : ℝ ↦ (z * Complex.exp (-(θ * I))) ^ n) := by fun_prop
    refine Integrable.of_bound
      (hh_meas.mul hcont.aestronglyMeasurable) (M * ‖z‖ ^ n) ?_
    filter_upwards [hh_ae] with θ hθ
    have hexp1 : ‖Complex.exp (-(θ * I))‖ = 1 := by
      rw [show -(θ * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    dsimp only [F₁]
    rw [norm_mul, norm_pow, norm_mul, hexp1, mul_one]
    exact mul_le_mul_of_nonneg_right hθ (by positivity)
  have hF₂_int : ∀ n : ℕ, Integrable (F₂ n) μ := fun n ↦ by
    have hcont : Continuous (fun θ : ℝ ↦ (conj z * Complex.exp (θ * I)) ^ (n + 1)) := by fun_prop
    refine Integrable.of_bound
      (hh_meas.mul hcont.aestronglyMeasurable) (M * ‖z‖ ^ (n + 1)) ?_
    filter_upwards [hh_ae] with θ hθ
    dsimp only [F₂]
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_conj, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mul_le_mul_of_nonneg_right hθ (by positivity)
  have hF₁_sum : Summable (fun n : ℕ ↦ ∫ θ, ‖F₁ n θ‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_left (M * (2 * π)))
    have hle : ∫ θ, ‖F₁ n θ‖ ∂μ ≤ (M * ‖z‖ ^ n) * μ.real univ := by
      rw [← Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      refine norm_integral_le_of_norm_le_const ?_
      filter_upwards [hh_ae] with θ hθ
      have hexp1 : ‖Complex.exp (-(θ * I))‖ = 1 := by
        rw [show -(θ * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      dsimp only [F₁]
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_pow, norm_mul, hexp1, mul_one]
      exact mul_le_mul_of_nonneg_right hθ (by positivity)
    rw [hμ_univ] at hle
    linarith
  have hF₂_sum : Summable (fun n : ℕ ↦ ∫ θ, ‖F₂ n θ‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (((summable_nat_add_iff 1).mpr
        (summable_geometric_of_lt_one (norm_nonneg z) hz1)).mul_left (M * (2 * π)))
    have hle : ∫ θ, ‖F₂ n θ‖ ∂μ ≤ (M * ‖z‖ ^ (n + 1)) * μ.real univ := by
      rw [← Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      refine norm_integral_le_of_norm_le_const ?_
      filter_upwards [hh_ae] with θ hθ
      dsimp only [F₂]
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_pow, norm_mul,
        Complex.norm_conj, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact mul_le_mul_of_nonneg_right hθ (by positivity)
    rw [hμ_univ] at hle
    linarith
  have hswap1 := (hasSum_integral_of_summable_integral_norm hF₁_int hF₁_sum).tsum_eq
  have hswap2 := (hasSum_integral_of_summable_integral_norm hF₂_int hF₂_sum).tsum_eq
  have hzero2 : ∑' n : ℕ, ∫ θ, F₂ n θ ∂μ = 0 := by
    have hterm0 : ∀ n : ℕ, ∫ θ, F₂ n θ ∂μ = 0 := fun n ↦ by
      have heq : F₂ n = fun θ : ℝ ↦
          (conj z) ^ (n + 1) * (h θ * (Complex.exp (θ * I)) ^ (n + 1)) := by
        ext θ; dsimp only [F₂]; rw [mul_pow]; ring
      rw [heq, integral_const_mul, ← intervalIntegral.integral_of_le (by positivity), hh_mom n,
        mul_zero]
    simp [hterm0]
  have hsum1_eq : ∑' n : ℕ, ∫ θ, F₁ n θ ∂μ = ((2 * π : ℝ) : ℂ) * H z := by
    dsimp only [H]
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have heq : F₁ n = fun θ : ℝ ↦
        z ^ n * (h θ * (Complex.exp (-(θ * I))) ^ n) := by
      ext θ; dsimp only [F₁]; rw [mul_pow]; ring
    rw [heq, integral_const_mul, ← intervalIntegral.integral_of_le (by positivity)]
    dsimp only [c]
    have hpi0 : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hpi0, one_mul, mul_comm]
  have hpt : ∀ θ : ℝ, (poissonKernel 0 z (Complex.exp (θ * I)) : ℂ) * h θ =
      (∑' n : ℕ, F₁ n θ) + (∑' n : ℕ, F₂ n θ) := fun θ ↦ by
    rw [poissonKernel_eq_tsum_add_tsum hz θ, add_mul, ← tsum_mul_right, ← tsum_mul_right]
    congr 1
    · exact tsum_congr fun n ↦ by dsimp only [F₁]; ring
    · exact tsum_congr fun n ↦ by dsimp only [F₂]; ring
  have hmeas1 : AEStronglyMeasurable (fun θ : ℝ ↦ ∑' n : ℕ, F₁ n θ) μ := by
    refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
      (f := fun N θ ↦ ∑ n ∈ Finset.range N, F₁ n θ)
      (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun n _ ↦ (hF₁_int n).1) ?_
    filter_upwards [hh_ae] with θ _
    have hexp1 : ‖Complex.exp (-(θ * I))‖ = 1 := by
      rw [show -(θ * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have hsum_n : Summable (fun n : ℕ ↦ ‖F₁ n θ‖) :=
      ((summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_left ‖h θ‖).congr fun n ↦ by
        simp [F₁, norm_pow, hexp1]
    exact hsum_n.of_norm.hasSum.tendsto_sum_nat
  have hmeas2 : AEStronglyMeasurable (fun θ : ℝ ↦ ∑' n : ℕ, F₂ n θ) μ := by
    refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
      (f := fun N θ ↦ ∑ n ∈ Finset.range N, F₂ n θ)
      (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun n _ ↦ (hF₂_int n).1) ?_
    filter_upwards [hh_ae] with θ _
    have hsum_n : Summable (fun n : ℕ ↦ ‖F₂ n θ‖) :=
      (((summable_nat_add_iff 1).mpr
        (summable_geometric_of_lt_one (norm_nonneg z) hz1)).mul_left ‖h θ‖).congr fun n ↦ by
        simp [F₂, norm_pow, Complex.norm_exp_ofReal_mul_I]
    exact hsum_n.of_norm.hasSum.tendsto_sum_nat
  have hint_s1 : Integrable (fun θ : ℝ ↦ ∑' n : ℕ, F₁ n θ) μ := by
    refine Integrable.of_bound hmeas1 (M / (1 - ‖z‖)) ?_
    filter_upwards [hh_ae] with θ hθ
    have hexp1 : ‖Complex.exp (-(θ * I))‖ = 1 := by
      rw [show -(θ * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    calc ‖∑' n : ℕ, F₁ n θ‖
        ≤ ∑' n : ℕ, ‖F₁ n θ‖ := norm_tsum_le_tsum_norm
          ((summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_left ‖h θ‖ |>.congr fun n ↦ by
            simp [F₁, norm_pow, hexp1])
      _ = ‖h θ‖ * ∑' n : ℕ, ‖z‖ ^ n := by
          rw [← tsum_mul_left]
          exact tsum_congr fun n ↦ by simp [F₁, norm_pow, hexp1]
      _ = ‖h θ‖ * (1 - ‖z‖)⁻¹ := by rw [tsum_geometric_of_lt_one (norm_nonneg z) hz1]
      _ ≤ M * (1 - ‖z‖)⁻¹ := mul_le_mul_of_nonneg_right hθ (inv_nonneg.mpr (by linarith))
      _ = M / (1 - ‖z‖) := div_eq_mul_inv M (1 - ‖z‖) |>.symm
  have hint_s2 : Integrable (fun θ : ℝ ↦ ∑' n : ℕ, F₂ n θ) μ := by
    refine Integrable.of_bound hmeas2 (M / (1 - ‖z‖)) ?_
    filter_upwards [hh_ae] with θ hθ
    have hs2 : Summable (fun n : ℕ ↦ ‖h θ‖ * ‖z‖ ^ (n + 1)) :=
      ((summable_nat_add_iff 1).mpr
        (summable_geometric_of_lt_one (norm_nonneg z) hz1)).mul_left ‖h θ‖
    calc ‖∑' n : ℕ, F₂ n θ‖
        ≤ ∑' n : ℕ, ‖F₂ n θ‖ := norm_tsum_le_tsum_norm (hs2.congr fun n ↦ by
          simp [F₂, norm_pow, Complex.norm_exp_ofReal_mul_I])
      _ ≤ ∑' n : ℕ, M * ‖z‖ ^ n := by
          refine Summable.tsum_le_tsum (fun n ↦ ?_)
            (hs2.congr fun n ↦ by
              simp [F₂, norm_pow, Complex.norm_exp_ofReal_mul_I])
            ((summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_left M)
          simp only [F₂, norm_mul, norm_pow, Complex.norm_conj, Complex.norm_exp_ofReal_mul_I,
            mul_one]
          have hpow : ‖z‖ ^ (n + 1) ≤ ‖z‖ ^ n := by
            rw [pow_succ]; nlinarith [pow_nonneg (norm_nonneg z) n]
          exact mul_le_mul hθ hpow (by positivity) hM_nn
      _ = M * (1 - ‖z‖)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg z) hz1]
      _ = M / (1 - ‖z‖) := (div_eq_mul_inv M (1 - ‖z‖)).symm
  rw [intervalIntegral.integral_of_le (by positivity)]
  change H z = (2 * π : ℝ)⁻¹ • ∫ θ, (poissonKernel 0 z (Complex.exp (θ * I)) : ℂ) * h θ ∂μ
  simp_rw [hpt]
  rw [integral_add hint_s1 hint_s2, ← hswap1, ← hswap2, hzero2, add_zero, hsum1_eq,
    Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity)), one_mul]

/-- Uniform boundary convergence `b₀(z) - P[b₀](z) → 0` as `‖z‖ → 1⁻` for continuous `b₀` on
`closedBall 0 1`. -/
private theorem exists_radius_sub_poisson_lt {b₀ : ℂ → ℂ}
    (hb₀_cont : ContinuousOn b₀ (closedBall 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ : ℝ, r₀ < 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, r₀ < ‖z‖ →
      ‖b₀ z - (2 * π : ℝ)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π),
          (poissonKernel 0 z (Complex.exp (θ * I)) : ℂ) * b₀ (Complex.exp (θ * I))‖ < ε := by
  let P : ℂ → ℂ := fun z ↦ (2 * π : ℝ)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π),
    (poissonKernel 0 z (Complex.exp (θ * I)) : ℂ) * b₀ (Complex.exp (θ * I))
  have hP_re : ∀ z ∈ ball (0 : ℂ) 1,
      (P z).re = planarPoissonIntegral (fun w ↦ (b₀ w).re) 0 1 z := fun z hz ↦ by
    have hcont : ContinuousOn (fun θ : ℝ ↦
        (poissonKernel 0 z (Complex.exp (θ * I)) : ℂ) * b₀ (Complex.exp (θ * I)))
        [[(0 : ℝ), 2 * π]] := by
      have hK_cont : Continuous (fun θ : ℝ ↦ poissonKernel 0 z (Complex.exp (θ * I))) := by
        have hpos : ∀ θ : ℝ, Complex.exp (θ * I) - z ≠ 0 := fun θ h0 ↦ by
          have : ‖Complex.exp (θ * I)‖ = ‖z‖ := by
            rw [sub_eq_zero.mp h0]
          rw [Complex.norm_exp_ofReal_mul_I] at this
          linarith [mem_ball_zero_iff.mp hz]
        have hK_eq : (fun θ : ℝ ↦ poissonKernel 0 z (Complex.exp (θ * I))) =
            fun θ : ℝ ↦ (1 - ‖z‖ ^ 2) / ‖Complex.exp (θ * I) - z‖ ^ 2 := by
          ext θ
          rw [poissonKernel_def]
          simp [Complex.norm_exp_ofReal_mul_I]
        rw [hK_eq]
        refine continuous_const.div ?_ fun θ ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hpos θ))
        fun_prop
      exact (Complex.continuous_ofReal.comp hK_cont).continuousOn.mul
        (hb₀_cont.comp_continuous (by fun_prop) fun θ ↦ by simp).continuousOn
    dsimp only [P]
    rw [Complex.smul_re, planarPoissonIntegral_def, Real.circleAverage_def, smul_eq_mul]
    congr 1
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable (μ := volume))
    simpa [Function.comp_def, circleMap] using hcomm.symm
  have hP_im : ∀ z ∈ ball (0 : ℂ) 1,
      (P z).im = planarPoissonIntegral (fun w ↦ (b₀ w).im) 0 1 z := fun z hz ↦ by
    have hcont : ContinuousOn (fun θ : ℝ ↦
        (poissonKernel 0 z (Complex.exp (θ * I)) : ℂ) * b₀ (Complex.exp (θ * I)))
        [[(0 : ℝ), 2 * π]] := by
      have hK_cont : Continuous (fun θ : ℝ ↦ poissonKernel 0 z (Complex.exp (θ * I))) := by
        have hpos : ∀ θ : ℝ, Complex.exp (θ * I) - z ≠ 0 := fun θ h0 ↦ by
          have : ‖Complex.exp (θ * I)‖ = ‖z‖ := by rw [sub_eq_zero.mp h0]
          rw [Complex.norm_exp_ofReal_mul_I] at this
          linarith [mem_ball_zero_iff.mp hz]
        have hK_eq : (fun θ : ℝ ↦ poissonKernel 0 z (Complex.exp (θ * I))) =
            fun θ : ℝ ↦ (1 - ‖z‖ ^ 2) / ‖Complex.exp (θ * I) - z‖ ^ 2 := by
          ext θ
          rw [poissonKernel_def]
          simp [Complex.norm_exp_ofReal_mul_I]
        rw [hK_eq]
        refine continuous_const.div ?_ fun θ ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hpos θ))
        fun_prop
      exact (Complex.continuous_ofReal.comp hK_cont).continuousOn.mul
        (hb₀_cont.comp_continuous (by fun_prop) fun θ ↦ by simp).continuousOn
    dsimp only [P]
    rw [Complex.smul_im, planarPoissonIntegral_def, Real.circleAverage_def, smul_eq_mul]
    congr 1
    have hcomm := Complex.imCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable (μ := volume))
    simpa [Function.comp_def, circleMap] using hcomm.symm
  have hlim_bdry : ∀ ζ ∈ sphere (0 : ℂ) 1,
      Tendsto (fun z ↦ b₀ z - P z) (𝓝[ball 0 1] ζ) (𝓝 0) := fun ζ hζ ↦ by
    have hζ_abs : ζ ∈ sphere (0 : ℂ) |(1 : ℝ)| := by simpa using hζ
    have hre_cont : ContinuousOn (fun w ↦ (b₀ w).re) (sphere 0 |(1 : ℝ)|) :=
      Complex.continuous_re.comp_continuousOn
        (hb₀_cont.mono (by simpa using sphere_subset_closedBall))
    have him_cont : ContinuousOn (fun w ↦ (b₀ w).im) (sphere 0 |(1 : ℝ)|) :=
      Complex.continuous_im.comp_continuousOn
        (hb₀_cont.mono (by simpa using sphere_subset_closedBall))
    have hre_lim : Tendsto (fun z ↦ (P z).re) (𝓝[ball 0 1] ζ) (𝓝 (b₀ ζ).re) := by
      have h := TauCeti.tendsto_planarPoissonIntegral hre_cont hζ_abs
      rw [abs_one] at h
      exact h.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ (hP_re z hz).symm)
    have him_lim : Tendsto (fun z ↦ (P z).im) (𝓝[ball 0 1] ζ) (𝓝 (b₀ ζ).im) := by
      have h := TauCeti.tendsto_planarPoissonIntegral him_cont hζ_abs
      rw [abs_one] at h
      exact h.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ (hP_im z hz).symm)
    have hP_lim : Tendsto P (𝓝[ball 0 1] ζ) (𝓝 (b₀ ζ)) := by
      have hre_im := (Complex.continuous_ofReal.tendsto _ |>.comp hre_lim).add
        ((Complex.continuous_ofReal.tendsto _ |>.comp him_lim).mul_const I)
      simpa only [Function.comp_def, Complex.re_add_im] using hre_im
    have hb_lim : Tendsto b₀ (𝓝[ball 0 1] ζ) (𝓝 (b₀ ζ)) :=
      (hb₀_cont ζ (sphere_subset_closedBall hζ)).mono_left
        (nhdsWithin_mono ζ ball_subset_closedBall)
    simpa using hb_lim.sub hP_lim
  by_contra hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ z ∈ ball (0 : ℂ) 1,
      1 - 1 / ((n : ℝ) + 2) < ‖z‖ ∧ ε ≤ ‖b₀ z - P z‖ := fun n ↦ by
    have hlt : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    exact hnot (1 - 1 / ((n : ℝ) + 2)) hlt
  choose z hz_ball hz_norm hz_ge using hex
  obtain ⟨ζ, hζ_cl, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq fun n ↦ ball_subset_closedBall (hz_ball n)
  have hζ_norm : ‖ζ‖ = 1 := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    have h0' : Tendsto (fun n : ℕ ↦ 1 - 1 / ((φ n : ℝ) + 2)) atTop (𝓝 1) := by
      have hsub : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        have h0_eq : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          h0.congr fun n ↦ by push_cast; ring_nf
        simpa using tendsto_const_nhds.sub h0_eq
      exact hsub.comp hφ_mono.tendsto_atTop
    have hle1 : Tendsto (fun n : ℕ ↦ ‖z (φ n)‖) atTop (𝓝 ‖ζ‖) := hφ_lim.norm
    have hge1 : 1 ≤ ‖ζ‖ :=
      le_of_tendsto_of_tendsto h0' hle1 (Eventually.of_forall fun n ↦ (hz_norm (φ n)).le)
    exact le_antisymm (mem_closedBall_zero_iff.mp hζ_cl) hge1
  have hζ_sph : ζ ∈ sphere (0 : ℂ) 1 := by simpa [mem_sphere_zero_iff_norm] using hζ_norm
  have hlim_within : Tendsto (fun n ↦ z (φ n)) atTop (𝓝[ball 0 1] ζ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
      (Eventually.of_forall fun n ↦ hz_ball (φ n))
  have hzero : Tendsto (fun n ↦ ‖b₀ (z (φ n)) - P (z (φ n))‖) atTop (𝓝 0) := by
    simpa using ((hlim_bdry ζ hζ_sph).comp hlim_within).norm
  have hle_zero : ε ≤ 0 :=
    ge_of_tendsto hzero (Eventually.of_forall fun n ↦ hz_ge (φ n))
  linarith

/-! ### Section 2: Smooth-boundary Corona theorem and Montel exhaustion -/

/-- **Smooth-boundary two-generator Corona theorem**: if `f₁, f₂` are holomorphic on `ball 0 R`
(`1 < R`) with `‖f₁‖, ‖f₂‖ ≤ 1` and `δ ≤ ‖f₁‖ + ‖f₂‖` on `closedBall 0 1`, then there exist
holomorphic `g₁, g₂` on `ball 0 1` satisfying `f₁ g₁ + f₂ g₂ = 1` and
`‖g_j z‖ ≤ 2 / δ ^ 2 + 10 ^ 13 / δ ^ 6` on `ball 0 1`. -/
theorem exists_corona_pair_of_ball_gt_one {f₁ f₂ : ℂ → ℂ} {R δ : ℝ}
    (hR : 1 < R) (hδ : 0 < δ)
    (hf₁ : DifferentiableOn ℂ f₁ (ball 0 R)) (hf₂ : DifferentiableOn ℂ f₂ (ball 0 R))
    (hf₁_le : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f₁ z‖ ≤ 1)
    (hf₂_le : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f₂ z‖ ≤ 1)
    (hlow : ∀ z ∈ closedBall (0 : ℂ) 1, δ ≤ ‖f₁ z‖ + ‖f₂ z‖) :
    ∃ g₁ g₂ : ℂ → ℂ, DifferentiableOn ℂ g₁ (ball 0 1) ∧ DifferentiableOn ℂ g₂ (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, f₁ z * g₁ z + f₂ z * g₂ z = 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖g₁ z‖ ≤ 2 / δ ^ 2 + (10 : ℝ) ^ 13 / δ ^ 6) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖g₂ z‖ ≤ 2 / δ ^ 2 + (10 : ℝ) ^ 13 / δ ^ 6) := by
  set C : ℝ := (10 : ℝ) ^ 13 / δ ^ 6
  have hC_nn : 0 ≤ C := by positivity
  obtain ⟨R', hR'1, hR'R, hlow_R', b₀, hb₀_cd, hb₀_dbar, hb₀_bound⟩ :=
    exists_dolbeault_wolff_pairing_le hR hδ hf₁ hf₂ hf₁_le hf₂_le hlow
  have hb₀_cont : ContinuousOn b₀ (closedBall 0 1) :=
    hb₀_cd.continuousOn.mono (closedBall_subset_ball hR'1)
  obtain ⟨bt, hbt_meas, hbt_ae, hbt_mom⟩ :=
    exists_lInfty_agreeing_on_poly_zero hC_nn hb₀_cont hb₀_bound
  obtain ⟨Mb, hMb⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hb₀_cont
  have hMb_nn : 0 ≤ Mb := (norm_nonneg _).trans (hMb 0 (mem_closedBall_self zero_le_one))
  let h : ℝ → ℂ := fun θ ↦ b₀ (Complex.exp (θ * I)) - bt θ
  have hh_meas : AEStronglyMeasurable h (volume.restrict (Ioc (0 : ℝ) (2 * π))) :=
    (hb₀_cont.comp_continuous (by fun_prop) fun θ ↦ by simp).aestronglyMeasurable.sub hbt_meas
  have hh_ae : ∀ᵐ θ ∂(volume.restrict (Ioc (0 : ℝ) (2 * π))), ‖h θ‖ ≤ Mb + C := by
    filter_upwards [hbt_ae] with θ hθ
    exact (norm_sub_le _ _).trans (add_le_add (hMb _ (by simp)) hθ)
  obtain ⟨H, hH_diff, hH_eq⟩ :=
    exists_holo_poisson_eq_of_moments_zero (add_nonneg hMb_nn hC_nn) hh_meas hh_ae hbt_mom
  let D : ℂ → ℂ := fun z ↦ f₁ z * conj (f₁ z) + f₂ z * conj (f₂ z)
  let φ₁ : ℂ → ℂ := fun z ↦ conj (f₁ z) / D z
  let φ₂ : ℂ → ℂ := fun z ↦ conj (f₂ z) / D z
  let b : ℂ → ℂ := fun z ↦ b₀ z - H z
  let g₁ : ℂ → ℂ := fun z ↦ φ₁ z + b z * f₂ z
  let g₂ : ℂ → ℂ := fun z ↦ φ₂ z - b z * f₁ z
  have hD_eq : ∀ z : ℂ, D z = ((‖f₁ z‖ ^ 2 + ‖f₂ z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    dsimp only [D]
    rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  have hD_ne : ∀ z ∈ ball (0 : ℂ) 1, D z ≠ 0 := fun z hz ↦ by
    rw [hD_eq z]
    exact Complex.ofReal_ne_zero.mpr (by nlinarith [hlow_R' z (ball_subset_ball hR'1.le hz)])
  have hbez : ∀ z ∈ ball (0 : ℂ) 1, f₁ z * g₁ z + f₂ z * g₂ z = 1 := fun z hz ↦ by
    have hD0 := hD_ne z hz
    dsimp only [g₁, g₂, φ₁, φ₂]
    have hsum : f₁ z * (conj (f₁ z) / D z) + f₂ z * (conj (f₂ z) / D z) = 1 := by
      have : f₁ z * (conj (f₁ z) / D z) + f₂ z * (conj (f₂ z) / D z) = D z / D z := by
        dsimp only [D]; field_simp [hD0]
      rw [this, div_self hD0]
    linear_combination hsum
  -- Prove `g₁` and `g₂` are holomorphic on `ball 0 1` via `\bar∂ g_j = 0`.
  have hg_diff : DifferentiableOn ℂ g₁ (ball 0 1) ∧ DifferentiableOn ℂ g₂ (ball 0 1) := by
    have hbar_both : ∀ z ∈ ball (0 : ℂ) 1,
        DifferentiableAt ℂ g₁ z ∧ DifferentiableAt ℂ g₂ z := fun z hz ↦ by
      have hz' : z ∈ ball (0 : ℂ) R' := ball_subset_ball hR'1.le hz
      have hzR : z ∈ ball (0 : ℂ) R := ball_subset_ball hR.le hz
      have h1 : DifferentiableAt ℂ f₁ z := hf₁.differentiableAt (isOpen_ball.mem_nhds hzR)
      have h2 : DifferentiableAt ℂ f₂ z := hf₂.differentiableAt (isOpen_ball.mem_nhds hzR)
      have hH : DifferentiableAt ℂ H z := hH_diff.differentiableAt (isOpen_ball.mem_nhds hz)
      have hb₀_d : DifferentiableAt ℝ b₀ z :=
        (hb₀_cd.contDiffAt (isOpen_ball.mem_nhds hz')).differentiableAt (by norm_num)
      have hb_d : DifferentiableAt ℝ b z := hb₀_d.sub (hH.restrictScalars ℝ)
      have hc1 : DifferentiableAt ℝ (fun w ↦ conj (f₁ w)) z :=
        Complex.conjCLE.differentiableAt.comp z (h1.restrictScalars ℝ)
      have hc2 : DifferentiableAt ℝ (fun w ↦ conj (f₂ w)) z :=
        Complex.conjCLE.differentiableAt.comp z (h2.restrictScalars ℝ)
      have hD_d : DifferentiableAt ℝ D z :=
        ((h1.restrictScalars ℝ).mul hc1).add ((h2.restrictScalars ℝ).mul hc2)
      have hD0 := hD_ne z hz
      have hφ₁_d : DifferentiableAt ℝ φ₁ z := by
        have : φ₁ = fun w ↦ conj (f₁ w) * (D w)⁻¹ := by ext w; exact div_eq_mul_inv _ _
        rw [this]; exact hc1.mul (hD_d.inv hD0)
      have hφ₂_d : DifferentiableAt ℝ φ₂ z := by
        have : φ₂ = fun w ↦ conj (f₂ w) * (D w)⁻¹ := by ext w; exact div_eq_mul_inv _ _
        rw [this]; exact hc2.mul (hD_d.inv hD0)
      have hg₁_d : DifferentiableAt ℝ g₁ z := hφ₁_d.add (hb_d.mul (h2.restrictScalars ℝ))
      have hg₂_d : DifferentiableAt ℝ g₂ z := hφ₂_d.sub (hb_d.mul (h1.restrictScalars ℝ))
      have hdbar_D : conjWirtingerDeriv D z 1 =
          f₁ z * conj (deriv f₁ z) + f₂ z * conj (deriv f₂ z) := by
        have hm1 : DifferentiableAt ℝ (fun w ↦ f₁ w * conj (f₁ w)) z :=
          (h1.restrictScalars ℝ).mul hc1
        have hm2 : DifferentiableAt ℝ (fun w ↦ f₂ w * conj (f₂ w)) z :=
          (h2.restrictScalars ℝ).mul hc2
        have hadd := congrArg (fun L ↦ L 1) (conjWirtingerDeriv_add hm1 hm2)
        have hDeq : D = (fun w ↦ f₁ w * conj (f₁ w)) + (fun w ↦ f₂ w * conj (f₂ w)) := rfl
        have hmul1 := congrArg (fun L ↦ L 1)
          (conjWirtingerDeriv_fun_mul (h1.restrictScalars ℝ) hc1)
        have hmul2 := congrArg (fun L ↦ L 1)
          (conjWirtingerDeriv_fun_mul (h2.restrictScalars ℝ) hc2)
        rw [hDeq, hadd]
        simp only [add_apply] at hmul1 hmul2 ⊢
        rw [hmul1, hmul2]
        simp only [smul_apply, smul_eq_mul, h1.conjWirtingerDeriv_eq_zero,
          h2.conjWirtingerDeriv_eq_zero, zero_apply, mul_zero, add_zero,
          conjWirtingerDeriv_conj_comp_one h1, conjWirtingerDeriv_conj_comp_one h2]
      have hdbar_b : conjWirtingerDeriv b z 1 =
          (conj (f₁ z) * conj (deriv f₂ z) - conj (f₂ z) * conj (deriv f₁ z)) / D z ^ 2 := by
        have hsub := congrArg (fun L ↦ L 1)
          (conjWirtingerDeriv_sub hb₀_d (hH.restrictScalars ℝ))
        have hbeq : b = b₀ - H := rfl
        rw [hbeq, hsub, sub_apply, hb₀_dbar z hz', hH.conjWirtingerDeriv_eq_zero, zero_apply,
          sub_zero]
      have hdbar_φ₁ : conjWirtingerDeriv φ₁ z 1 = -conjWirtingerDeriv b z 1 * f₂ z := by
        dsimp only [φ₁]
        rw [conjWirtingerDeriv_fun_div_one hc1 hD_d hD0,
          conjWirtingerDeriv_conj_comp_one h1, hdbar_D, hdbar_b]
        dsimp only [D]
        field_simp [hD0]
        ring
      have hdbar_φ₂ : conjWirtingerDeriv φ₂ z 1 = conjWirtingerDeriv b z 1 * f₁ z := by
        dsimp only [φ₂]
        rw [conjWirtingerDeriv_fun_div_one hc2 hD_d hD0,
          conjWirtingerDeriv_conj_comp_one h2, hdbar_D, hdbar_b]
        dsimp only [D]
        field_simp [hD0]
        ring
      have hdbar_g₁ : conjWirtingerDeriv g₁ z 1 = 0 := by
        have hadd := congrArg (fun L ↦ L 1)
          (conjWirtingerDeriv_add hφ₁_d (hb_d.mul (h2.restrictScalars ℝ)))
        have hmul := congrArg (fun L ↦ L 1)
          (conjWirtingerDeriv_fun_mul hb_d (h2.restrictScalars ℝ))
        have hg1eq : g₁ = φ₁ + b * f₂ := rfl
        have hmeq : b * f₂ = fun y ↦ b y * f₂ y := rfl
        rw [hg1eq, hadd, add_apply, hmeq, hmul]
        simp only [add_apply, smul_apply, smul_eq_mul, h2.conjWirtingerDeriv_eq_zero, zero_apply,
          mul_zero, zero_add, hdbar_φ₁]
        ring
      have hdbar_g₂ : conjWirtingerDeriv g₂ z 1 = 0 := by
        have hsub := congrArg (fun L ↦ L 1)
          (conjWirtingerDeriv_sub hφ₂_d (hb_d.mul (h1.restrictScalars ℝ)))
        have hmul := congrArg (fun L ↦ L 1)
          (conjWirtingerDeriv_fun_mul hb_d (h1.restrictScalars ℝ))
        have hg2eq : g₂ = φ₂ - b * f₁ := rfl
        have hmeq : b * f₁ = fun y ↦ b y * f₁ y := rfl
        rw [hg2eq, hsub, sub_apply, hmeq, hmul]
        simp only [add_apply, smul_apply, smul_eq_mul, h1.conjWirtingerDeriv_eq_zero, zero_apply,
          mul_zero, zero_add, hdbar_φ₂]
        ring
      exact ⟨(TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hg₁_d).mpr hdbar_g₁,
        (TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hg₂_d).mpr hdbar_g₂⟩
    exact ⟨fun z hz ↦ (hbar_both z hz).1.differentiableWithinAt,
      fun z hz ↦ (hbar_both z hz).2.differentiableWithinAt⟩
  -- Bound `‖g₁ z‖` and `‖g₂ z‖` on `ball 0 1` by maximum modulus on `ball 0 r` (`r → 1⁻`).
  have hb_split : ∀ w ∈ ball (0 : ℂ) 1,
      ‖b w‖ ≤ ‖b₀ w - (2 * π : ℝ)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π),
          (poissonKernel 0 w (Complex.exp (θ * I)) : ℂ) * b₀ (Complex.exp (θ * I))‖ + C := by
    intro w hw
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hK_cont : Continuous (fun θ : ℝ ↦ poissonKernel 0 w (Complex.exp (θ * I))) := by
      have hpos : ∀ θ : ℝ, Complex.exp (θ * I) - w ≠ 0 := fun θ h0 ↦ by
        have : ‖Complex.exp (θ * I)‖ = ‖w‖ := by rw [sub_eq_zero.mp h0]
        rw [Complex.norm_exp_ofReal_mul_I] at this; linarith
      have hK_eq : (fun θ : ℝ ↦ poissonKernel 0 w (Complex.exp (θ * I))) =
          fun θ : ℝ ↦ (1 - ‖w‖ ^ 2) / ‖Complex.exp (θ * I) - w‖ ^ 2 := by
        ext θ; rw [poissonKernel_def]; simp [Complex.norm_exp_ofReal_mul_I]
      rw [hK_eq]
      exact continuous_const.div (by fun_prop) fun θ ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hpos θ))
    obtain ⟨MK, hMK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
      hK_cont.continuousOn
    have hK_nn : ∀ θ : ℝ, 0 ≤ poissonKernel 0 w (Complex.exp (θ * I)) := fun θ ↦
      TauCeti.poissonKernel_nonneg (by simpa [Complex.norm_exp_ofReal_mul_I] using hw1.le)
    let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))
    have hint1 : IntervalIntegrable (fun θ : ℝ ↦
        (poissonKernel 0 w (Complex.exp (θ * I)) : ℂ) * b₀ (Complex.exp (θ * I)))
        volume 0 (2 * π) :=
      ((Complex.continuous_ofReal.comp hK_cont).mul
        (hb₀_cont.comp_continuous (by fun_prop) fun θ ↦ by simp)).intervalIntegrable 0 (2 * π)
    have hint2 : IntervalIntegrable (fun θ : ℝ ↦
        (poissonKernel 0 w (Complex.exp (θ * I)) : ℂ) * bt θ) volume 0 (2 * π) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
      refine Integrable.of_bound
        ((Complex.continuous_ofReal.comp hK_cont).aestronglyMeasurable.mul hbt_meas) (MK * C) ?_
      filter_upwards [hbt_ae, ae_restrict_mem measurableSet_Ioc] with θ hθ hθ_mem
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul (hMK θ ⟨hθ_mem.1.le, hθ_mem.2⟩) hθ (norm_nonneg _)
        ((norm_nonneg _).trans (hMK 0 ⟨le_rfl, by positivity⟩))
    have hH_sub : H w =
        ((2 * π : ℝ)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π),
          (poissonKernel 0 w (Complex.exp (θ * I)) : ℂ) * b₀ (Complex.exp (θ * I))) -
        ((2 * π : ℝ)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π),
          (poissonKernel 0 w (Complex.exp (θ * I)) : ℂ) * bt θ) := by
      rw [hH_eq w hw, ← smul_sub, ← intervalIntegral.integral_sub hint1 hint2]
      congr 2; ext θ; dsimp only [h]; ring
    have hPb_le : ‖(2 * π : ℝ)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π),
        (poissonKernel 0 w (Complex.exp (θ * I)) : ℂ) * bt θ‖ ≤ C := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity),
        intervalIntegral.integral_of_le (by positivity)]
      have hdom : Integrable (fun θ : ℝ ↦ poissonKernel 0 w (Complex.exp (θ * I)) * C) μ :=
        (hK_cont.mul continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hle_int : ‖∫ θ, (poissonKernel 0 w (Complex.exp (θ * I)) : ℂ) * bt θ ∂μ‖ ≤
          ∫ θ, poissonKernel 0 w (Complex.exp (θ * I)) * C ∂μ := by
        refine norm_integral_le_of_norm_le hdom ?_
        filter_upwards [hbt_ae] with θ hθ
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hK_nn θ)]
        exact mul_le_mul_of_nonneg_left hθ (hK_nn θ)
      have havg : (2 * π)⁻¹ * ∫ θ, poissonKernel 0 w (Complex.exp (θ * I)) * C ∂μ = C := by
        rw [← intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_mul_const]
        have h1 : (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), poissonKernel 0 w (Complex.exp (θ * I)) =
            1 := by
          have hca := TauCeti.circleAverage_poissonKernel (c := 0) (R := 1) (w := w)
            (by simpa using hw)
          simpa [Real.circleAverage_def, circleMap, smul_eq_mul] using hca
        calc (2 * π)⁻¹ * ((∫ θ in (0 : ℝ)..(2 * π),
              poissonKernel 0 w (Complex.exp (θ * I))) * C)
            = ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
                poissonKernel 0 w (Complex.exp (θ * I))) * C := by ring
          _ = 1 * C := by rw [h1]
          _ = C := one_mul C
      calc (2 * π)⁻¹ * ‖∫ θ, (poissonKernel 0 w (Complex.exp (θ * I)) : ℂ) * bt θ ∂μ‖
          ≤ (2 * π)⁻¹ * ∫ θ, poissonKernel 0 w (Complex.exp (θ * I)) * C ∂μ :=
            mul_le_mul_of_nonneg_left hle_int (by positivity)
        _ = C := havg
    have hbw_eq : b w = (b₀ w - (2 * π : ℝ)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π),
          (poissonKernel 0 w (Complex.exp (θ * I)) : ℂ) * b₀ (Complex.exp (θ * I))) +
        ((2 * π : ℝ)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π),
          (poissonKernel 0 w (Complex.exp (θ * I)) : ℂ) * bt θ) := by
      dsimp only [b]; rw [hH_sub]; ring
    rw [hbw_eq]
    exact (norm_add_le _ _).trans (add_le_add le_rfl hPb_le)
  have hsq_low : ∀ w ∈ closedBall (0 : ℂ) 1, δ ^ 2 / 2 ≤ ‖f₁ w‖ ^ 2 + ‖f₂ w‖ ^ 2 := fun w hw ↦ by
    have h := hlow w hw
    nlinarith [sq_nonneg (‖f₁ w‖ - ‖f₂ w‖), norm_nonneg (f₁ w), norm_nonneg (f₂ w)]
  have hg_bound : ∀ z₀ ∈ ball (0 : ℂ) 1,
      ‖g₁ z₀‖ ≤ 2 / δ ^ 2 + C ∧ ‖g₂ z₀‖ ≤ 2 / δ ^ 2 + C := fun z₀ hz₀ ↦ by
    have hbound_eps : ∀ ε > 0, ‖g₁ z₀‖ ≤ 2 / δ ^ 2 + C + ε ∧ ‖g₂ z₀‖ ≤ 2 / δ ^ 2 + C + ε := by
      intro ε hε
      obtain ⟨r₀, hr₀_lt, hr₀_bd⟩ := exists_radius_sub_poisson_lt hb₀_cont hε
      let m : ℝ := max (max r₀ ‖z₀‖) 0
      have hm_lt : m < 1 := max_lt (max_lt hr₀_lt (mem_ball_zero_iff.mp hz₀)) zero_lt_one
      let r : ℝ := (m + 1) / 2
      have hr_pos : 0 < r := by dsimp only [r, m]; linarith [le_max_right (max r₀ ‖z₀‖) 0]
      have hr_lt1 : r < 1 := by dsimp only [r]; linarith
      have hr0_lt_r : r₀ < r := by
        have : r₀ ≤ m := (le_max_left r₀ ‖z₀‖).trans (le_max_left _ 0)
        dsimp only [r]; linarith
      have hz₀_mem : z₀ ∈ closure (ball (0 : ℂ) r) := by
        refine subset_closure ?_
        rw [mem_ball_zero_iff]
        have : ‖z₀‖ ≤ m := (le_max_right r₀ ‖z₀‖).trans (le_max_left _ 0)
        dsimp only [r]; linarith
      have hcl_sub : closure (ball (0 : ℂ) r) ⊆ ball (0 : ℂ) 1 :=
        (closure_ball_subset_closedBall).trans (closedBall_subset_ball hr_lt1)
      have hfront_bd : ∀ w ∈ frontier (ball (0 : ℂ) r),
          ‖g₁ w‖ ≤ 2 / δ ^ 2 + C + ε ∧ ‖g₂ w‖ ≤ 2 / δ ^ 2 + C + ε := fun w hw ↦ by
        have hw_sph : ‖w‖ = r := by
          have := frontier_ball_subset_sphere (x := (0 : ℂ)) (ε := r) hw
          simpa [mem_sphere_zero_iff_norm] using this
        have hw_ball : w ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hw_sph]; exact hr_lt1
        have hw_cl : w ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hw_ball
        have hbw : ‖b w‖ ≤ C + ε := by
          have h1 := hb_split w hw_ball
          have h2 := hr₀_bd w hw_ball (hw_sph.symm ▸ hr0_lt_r)
          linarith
        have hD_norm : δ ^ 2 / 2 ≤ ‖D w‖ := by
          rw [hD_eq w, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact hsq_low w hw_cl
        have hφ₁_le : ‖φ₁ w‖ ≤ 2 / δ ^ 2 := by
          dsimp only [φ₁]
          rw [norm_div, Complex.norm_conj]
          calc ‖f₁ w‖ / ‖D w‖ ≤ 1 / (δ ^ 2 / 2) :=
                div_le_div₀ zero_le_one (hf₁_le w hw_cl) (by positivity) hD_norm
            _ = 2 / δ ^ 2 := by field_simp [hδ.ne']
        have hφ₂_le : ‖φ₂ w‖ ≤ 2 / δ ^ 2 := by
          dsimp only [φ₂]
          rw [norm_div, Complex.norm_conj]
          calc ‖f₂ w‖ / ‖D w‖ ≤ 1 / (δ ^ 2 / 2) :=
                div_le_div₀ zero_le_one (hf₂_le w hw_cl) (by positivity) hD_norm
            _ = 2 / δ ^ 2 := by field_simp [hδ.ne']
        have hg₁_le : ‖g₁ w‖ ≤ 2 / δ ^ 2 + C + ε := by
          have hmul : ‖b w * f₂ w‖ ≤ (C + ε) * 1 := by
            rw [norm_mul]
            exact mul_le_mul hbw (hf₂_le w hw_cl) (norm_nonneg _) (by positivity)
          have htri : ‖g₁ w‖ ≤ ‖φ₁ w‖ + ‖b w * f₂ w‖ := norm_add_le _ _
          linarith
        have hg₂_le : ‖g₂ w‖ ≤ 2 / δ ^ 2 + C + ε := by
          have hmul : ‖b w * f₁ w‖ ≤ (C + ε) * 1 := by
            rw [norm_mul]
            exact mul_le_mul hbw (hf₁_le w hw_cl) (norm_nonneg _) (by positivity)
          have htri : ‖g₂ w‖ ≤ ‖φ₂ w‖ + ‖b w * f₁ w‖ := norm_sub_le _ _
          linarith
        exact ⟨hg₁_le, hg₂_le⟩
      have hd1 : DiffContOnCl ℂ g₁ (ball 0 r) :=
        ⟨hg_diff.1.mono (ball_subset_ball hr_lt1.le), hg_diff.1.continuousOn.mono hcl_sub⟩
      have hd2 : DiffContOnCl ℂ g₂ (ball 0 r) :=
        ⟨hg_diff.2.mono (ball_subset_ball hr_lt1.le), hg_diff.2.continuousOn.mono hcl_sub⟩
      exact ⟨Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd1
          (fun w hw ↦ (hfront_bd w hw).1) hz₀_mem,
        Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd2
          (fun w hw ↦ (hfront_bd w hw).2) hz₀_mem⟩
    exact ⟨le_of_forall_pos_le_add fun ε hε ↦ (hbound_eps ε hε).1,
      le_of_forall_pos_le_add fun ε hε ↦ (hbound_eps ε hε).2⟩
  exact ⟨g₁, g₂, hg_diff.1, hg_diff.2, hbez,
    fun z hz ↦ (hg_bound z hz).1, fun z hz ↦ (hg_bound z hz).2⟩

/-- **Under standard Lean axioms, two-generator Carleson Corona Theorem** on `ball 0 1`: for
holomorphic `f₁, f₂` on
`ball 0 1` with `‖f₁‖, ‖f₂‖ ≤ 1` and `δ ≤ ‖f₁‖ + ‖f₂‖` (`0 < δ`), there exist holomorphic
`g₁, g₂` on `ball 0 1` with `f₁ g₁ + f₂ g₂ = 1` and `‖g_j z‖ ≤ 2 / δ ^ 2 + 10 ^ 13 / δ ^ 6`. -/
theorem carleson_corona_ball_pair {f₁ f₂ : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hf₁ : DifferentiableOn ℂ f₁ (ball 0 1)) (hf₂ : DifferentiableOn ℂ f₂ (ball 0 1))
    (hf₁_le : ∀ z ∈ ball (0 : ℂ) 1, ‖f₁ z‖ ≤ 1)
    (hf₂_le : ∀ z ∈ ball (0 : ℂ) 1, ‖f₂ z‖ ≤ 1)
    (hlow : ∀ z ∈ ball (0 : ℂ) 1, δ ≤ ‖f₁ z‖ + ‖f₂ z‖) :
    ∃ g₁ g₂ : ℂ → ℂ, DifferentiableOn ℂ g₁ (ball 0 1) ∧ DifferentiableOn ℂ g₂ (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, f₁ z * g₁ z + f₂ z * g₂ z = 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖g₁ z‖ ≤ 2 / δ ^ 2 + (10 : ℝ) ^ 13 / δ ^ 6) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖g₂ z‖ ≤ 2 / δ ^ 2 + (10 : ℝ) ^ 13 / δ ^ 6) := by
  set B : ℝ := 2 / δ ^ 2 + (10 : ℝ) ^ 13 / δ ^ 6
  let r : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by dsimp only [r]; positivity
  have hr_lt1 : ∀ n : ℕ, r n < 1 := fun n ↦ by
    dsimp only [r]
    rw [div_lt_one (by positivity)]
    linarith
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    have h1 : Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      have h0' : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        h0.congr fun n ↦ by push_cast; ring_nf
      simpa using tendsto_const_nhds.sub h0'
    refine h1.congr fun n ↦ ?_
    dsimp only [r]
    have hne : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hne]; ring
  have hex : ∀ n : ℕ, ∃ g₁ g₂ : ℂ → ℂ,
      DifferentiableOn ℂ g₁ (ball 0 1) ∧ DifferentiableOn ℂ g₂ (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, f₁ (r n • z) * g₁ z + f₂ (r n • z) * g₂ z = 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖g₁ z‖ ≤ B) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖g₂ z‖ ≤ B) := fun n ↦ by
    have hRn : 1 < (r n)⁻¹ := one_lt_inv_iff₀.mpr ⟨hr_pos n, hr_lt1 n⟩
    have hmaps : MapsTo (fun z : ℂ ↦ r n • z) (ball 0 (r n)⁻¹) (ball 0 1) := fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hr_pos n).le]
      exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) (hr_pos n)).trans_eq
        (mul_inv_cancel₀ (hr_pos n).ne')
    have hmaps_cl : MapsTo (fun z : ℂ ↦ r n • z) (closedBall 0 1) (ball 0 1) := fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hr_pos n).le]
      calc r n * ‖z‖ ≤ r n * 1 :=
            mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) (hr_pos n).le
        _ = r n := mul_one _
        _ < 1 := hr_lt1 n
    have hdiff_s : DifferentiableOn ℂ (fun z : ℂ ↦ r n • z) (ball 0 (r n)⁻¹) := by
      have : (fun z : ℂ ↦ r n • z) = fun z : ℂ ↦ (r n : ℂ) * z := by
        ext z; exact Complex.real_smul
      rw [this]; fun_prop
    exact exists_corona_pair_of_ball_gt_one hRn hδ
      (hf₁.comp hdiff_s hmaps) (hf₂.comp hdiff_s hmaps)
      (fun z hz ↦ hf₁_le _ (hmaps_cl hz)) (fun z hz ↦ hf₂_le _ (hmaps_cl hz))
      (fun z hz ↦ hlow _ (hmaps_cl hz))
  choose g₁s g₂s hg₁_d hg₂_d hbez_n hg₁_bd hg₂_bd using hex
  let F : ℕ → ℂ → ℂ × ℂ := fun n z ↦ (g₁s n z, g₂s n z)
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) (ball 0 1) := fun n ↦
    (hg₁_d n).prodMk (hg₂_d n)
  have hF_bd : IsLocallyBoundedOn F (ball 0 1) :=
    isLocallyBoundedOn_of_forall_norm_le fun n z hz ↦ by
      rw [Prod.norm_def]
      exact max_le (hg₁_bd n z hz) (hg₂_bd n z hz)
  obtain ⟨φ, G, hφ_mono, hG_diff, hG_lim⟩ := TauCeti.montel isOpen_ball hF_diff hF_bd
  refine ⟨fun z ↦ (G z).1, fun z ↦ (G z).2,
    (ContinuousLinearMap.fst ℂ ℂ ℂ).differentiable.comp_differentiableOn hG_diff,
    (ContinuousLinearMap.snd ℂ ℂ ℂ).differentiable.comp_differentiableOn hG_diff,
    fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hG_pt : Tendsto (fun n ↦ F (φ n) z) atTop (𝓝 (G z)) := hG_lim.tendsto_at hz
    have hg1_pt : Tendsto (fun n ↦ g₁s (φ n) z) atTop (𝓝 (G z).1) :=
      continuous_fst.continuousAt.tendsto.comp hG_pt
    have hg2_pt : Tendsto (fun n ↦ g₂s (φ n) z) atTop (𝓝 (G z).2) :=
      continuous_snd.continuousAt.tendsto.comp hG_pt
    have hrz_lim : Tendsto (fun n ↦ r (φ n) • z) atTop (𝓝 z) := by
      simpa using (hr_lim.comp hφ_mono.tendsto_atTop).smul_const z
    have hf1_pt : Tendsto (fun n ↦ f₁ (r (φ n) • z)) atTop (𝓝 (f₁ z)) :=
      ((hf₁.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)).tendsto).comp hrz_lim
    have hf2_pt : Tendsto (fun n ↦ f₂ (r (φ n) • z)) atTop (𝓝 (f₂ z)) :=
      ((hf₂.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)).tendsto).comp hrz_lim
    have hcomb := (hf1_pt.mul hg1_pt).add (hf2_pt.mul hg2_pt)
    have hconst : (fun n ↦ f₁ (r (φ n) • z) * g₁s (φ n) z + f₂ (r (φ n) • z) * g₂s (φ n) z) =
        fun _ ↦ (1 : ℂ) := by
      ext n; exact hbez_n (φ n) z hz
    rw [hconst] at hcomb
    exact tendsto_nhds_unique hcomb tendsto_const_nhds
  · have hg1_pt : Tendsto (fun n ↦ ‖g₁s (φ n) z‖) atTop (𝓝 ‖(G z).1‖) :=
      (continuous_fst.continuousAt.tendsto.comp (hG_lim.tendsto_at hz)).norm
    exact le_of_tendsto hg1_pt (Eventually.of_forall fun n ↦ hg₁_bd (φ n) z hz)
  · have hg2_pt : Tendsto (fun n ↦ ‖g₂s (φ n) z‖) atTop (𝓝 ‖(G z).2‖) :=
      (continuous_snd.continuousAt.tendsto.comp (hG_lim.tendsto_at hz)).norm
    exact le_of_tendsto hg2_pt (Eventually.of_forall fun n ↦ hg₂_bd (φ n) z hz)

/-- **standard Lean axioms Banach-algebra Carleson Corona Theorem for pairs**: any pair
`f₁, f₂ ∈ HInftyBanachAlg (ball 0 1)` bounded below by `δ > 0` on `ball 0 1` is an invertible
(unimodular) pair in `HInftyBanachAlg (ball 0 1)`. -/
theorem isInvertiblePair_of_coronaPair_lowerBound
    {f₁ f₂ : HInftyBanachAlg (ball (0 : ℂ) 1)} {δ : ℝ} (hδ : 0 < δ)
    (hlow : ∀ z : ball (0 : ℂ) 1, δ ≤ ‖f₁.1 z‖ + ‖f₂.1 z‖) :
    Ring.IsInvertiblePair f₁ f₂ := by
  let M : ℝ := max (max ‖f₁‖ ‖f₂‖) 1
  have hM_ge1 : 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  have hM_ne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_pos.ne'
  have hf₁_M : ‖f₁‖ ≤ M := (le_max_left ‖f₁‖ ‖f₂‖).trans (le_max_left _ 1)
  have hf₂_M : ‖f₂‖ ≤ M := (le_max_right ‖f₁‖ ‖f₂‖).trans (le_max_left _ 1)
  let u₁ : ℂ → ℂ := fun z ↦ (M : ℂ)⁻¹ * bcfZeroExtend f₁.1 z
  let u₂ : ℂ → ℂ := fun z ↦ (M : ℂ)⁻¹ * bcfZeroExtend f₂.1 z
  have hu₁_diff : DifferentiableOn ℂ u₁ (ball 0 1) := f₁.2.const_mul (M : ℂ)⁻¹
  have hu₂_diff : DifferentiableOn ℂ u₂ (ball 0 1) := f₂.2.const_mul (M : ℂ)⁻¹
  have hu₁_le : ∀ z ∈ ball (0 : ℂ) 1, ‖u₁ z‖ ≤ 1 := fun z _ ↦ by
    dsimp only [u₁]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
    calc M⁻¹ * ‖bcfZeroExtend f₁.1 z‖ ≤ M⁻¹ * M :=
          mul_le_mul_of_nonneg_left ((norm_bcfZeroExtend_le_norm f₁ z).trans hf₁_M) (by positivity)
      _ = 1 := inv_mul_cancel₀ hM_pos.ne'
  have hu₂_le : ∀ z ∈ ball (0 : ℂ) 1, ‖u₂ z‖ ≤ 1 := fun z _ ↦ by
    dsimp only [u₂]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
    calc M⁻¹ * ‖bcfZeroExtend f₂.1 z‖ ≤ M⁻¹ * M :=
          mul_le_mul_of_nonneg_left ((norm_bcfZeroExtend_le_norm f₂ z).trans hf₂_M) (by positivity)
      _ = 1 := inv_mul_cancel₀ hM_pos.ne'
  have hu_low : ∀ z ∈ ball (0 : ℂ) 1, δ / M ≤ ‖u₁ z‖ + ‖u₂ z‖ := fun z hz ↦ by
    dsimp only [u₁, u₂]
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM_pos.le,
      bcfZeroExtend_of_mem f₁.1 hz, bcfZeroExtend_of_mem f₂.1 hz, ← mul_add,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hlow ⟨z, hz⟩) (by positivity)
  obtain ⟨v₁, v₂, hv₁_d, hv₂_d, hv_bez, hv₁_bd, hv₂_bd⟩ :=
    carleson_corona_ball_pair (div_pos hδ hM_pos) hu₁_diff hu₂_diff hu₁_le hu₂_le hu_low
  let B : ℝ := 2 / (δ / M) ^ 2 + (10 : ℝ) ^ 13 / (δ / M) ^ 6
  have hg₁_bh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (fun z ↦ (M : ℂ)⁻¹ * v₁ z) := by
    refine isBoundedHolomorphicOn_iff.mpr ⟨hv₁_d.const_mul (M : ℂ)⁻¹, M⁻¹ * B, by positivity,
      fun z hz ↦ ?_⟩
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
    exact mul_le_mul_of_nonneg_left (hv₁_bd z hz) (by positivity)
  have hg₂_bh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (fun z ↦ (M : ℂ)⁻¹ * v₂ z) := by
    refine isBoundedHolomorphicOn_iff.mpr ⟨hv₂_d.const_mul (M : ℂ)⁻¹, M⁻¹ * B, by positivity,
      fun z hz ↦ ?_⟩
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
    exact mul_le_mul_of_nonneg_left (hv₂_bd z hz) (by positivity)
  refine ⟨toHInftyBanachAlg hg₁_bh, toHInftyBanachAlg hg₂_bh, ?_⟩
  apply Subtype.ext
  ext z
  have hz : z.1 ∈ ball (0 : ℂ) 1 := z.2
  have hbz := hv_bez z.1 hz
  dsimp only [u₁, u₂] at hbz
  rw [bcfZeroExtend_of_mem f₁.1 hz, bcfZeroExtend_of_mem f₂.1 hz] at hbz
  change f₁.1 z * ((M : ℂ)⁻¹ * v₁ z.1) + f₂.1 z * ((M : ℂ)⁻¹ * v₂ z.1) = 1
  linear_combination hbz

end CoronaWolff

end Complex
