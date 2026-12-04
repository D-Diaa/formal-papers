module

public import PaperLib.Analysis.FractionalSobolev.CosineGagliardo
public import PaperLib.Analysis.FractionalSobolev.Gagliardo.Seminorm
public import PaperLib.Analysis.FractionalSobolev.PointwiseC11
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Singular-Integral Fractional Laplacian, Dirichlet Form, and Plancherel Identities

For a finite-dimensional real inner product space `E` of dimension `d = Module.finrank ℝ E` and
fractional order `0 < s < 1`, this module develops the canonical singular-integral fractional
Laplacian `(-Δ)^s`, its exact normalization constant `c_{d, s}`, its endpoint asymptotics as
`s → 0⁺` and `s → 1⁻`, its pointwise maximum principle, the associated Gagliardo–Dirichlet bilinear
form with nonlocal integration by parts, the Plancherel and pointwise Fourier-symbol identities on
`H^s(E)` and `𝓢(E, ℝ)`, bridges to `gagliardoSeminorm` / `WspSpace s 2 Set.univ`, and explicit
Gaussian non-vacuity witnesses, all proved under standard Lean axioms.
-/

public section

noncomputable section

namespace FractionalSobolev

open Filter MeasureTheory Metric Set
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real SchwartzMap Topology

/-! ### Section 1: Exact Normalization Constant and Endpoint Asymptotics -/

section NormalizationConstant

/-- The exact normalization constant
`c_{d, s} = 4^s π^{-d/2} s Γ((d + 2s)/2) / Γ(1 - s)` for the fractional Laplacian `(-Δ)^s`
on a `d`-dimensional real inner product space. -/
def fractionalLaplacianConst (d : ℕ) (s : ℝ) : ℝ :=
  (4 : ℝ) ^ s * Real.pi ^ (-(d : ℝ) / 2) * s * Real.Gamma (((d : ℝ) + 2 * s) / 2) /
    Real.Gamma (1 - s)

/-- Definitional formula for `fractionalLaplacianConst`. -/
theorem fractionalLaplacianConst_def (d : ℕ) (s : ℝ) :
    fractionalLaplacianConst d s =
      (4 : ℝ) ^ s * Real.pi ^ (-(d : ℝ) / 2) * s * Real.Gamma (((d : ℝ) + 2 * s) / 2) /
        Real.Gamma (1 - s) := by rfl

/-- Exact identification of `fractionalLaplacianConst d s` with
`MeasureTheory.fractionalKernelConst d (2 * s)`. -/
theorem fractionalLaplacianConst_eq_fractionalKernelConst (d : ℕ) (s : ℝ) :
    fractionalLaplacianConst d s = MeasureTheory.fractionalKernelConst d (2 * s) := by
  rw [fractionalLaplacianConst_def, MeasureTheory.fractionalKernelConst_def]
  have h4 : (4 : ℝ) ^ s = (2 : ℝ) * (2 : ℝ) ^ (2 * s - 1) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
      show (2 : ℝ) ^ (2 * s) = (2 : ℝ) ^ ((2 * s - 1) + 1) by congr 1; ring,
      Real.rpow_add_one two_ne_zero, mul_comm]
  have hpi : Real.pi ^ (-(d : ℝ) / 2) = (Real.pi ^ ((d : ℝ) / 2))⁻¹ := by
    rw [neg_div, Real.rpow_neg Real.pi_pos.le]
  have h1s : 1 - 2 * s / 2 = 1 - s := by ring
  rw [h4, hpi, h1s, div_mul_eq_div_div]
  simp only [div_eq_mul_inv]
  ring

/-- Equivalent Gamma-function form using `|Γ(-s)|` for `0 < s < 1`. -/
theorem fractionalLaplacianConst_eq_abs_gamma_neg (d : ℕ) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    fractionalLaplacianConst d s =
      (4 : ℝ) ^ s * Real.Gamma ((d : ℝ) / 2 + s) /
        (Real.pi ^ ((d : ℝ) / 2) * |Real.Gamma (-s)|) := by
  rw [fractionalLaplacianConst_eq_fractionalKernelConst,
    TauCeti.RealFracSobolev.fractionalKernelConst_two_mul_eq_paper_const d hs₀ hs₁]

/-- Exact bridge between `fractionalLaplacianConst` and
`TauCeti.RealFracSobolev.cosineGagliardoConst`. -/
theorem fractionalLaplacianConst_eq_cosineGagliardoConst {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    fractionalLaplacianConst (Module.finrank ℝ E) s =
      TauCeti.RealFracSobolev.cosineGagliardoConst E s := by
  rw [fractionalLaplacianConst_eq_fractionalKernelConst,
    TauCeti.RealFracSobolev.cosineGagliardoConst_eq_fractionalKernelConst hs₀ hs₁]

/-- Positivity of `fractionalLaplacianConst d s` for all `d : ℕ` and `0 < s < 1`. -/
theorem fractionalLaplacianConst_pos (d : ℕ) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    0 < fractionalLaplacianConst d s := by
  rw [fractionalLaplacianConst_eq_fractionalKernelConst]
  exact MeasureTheory.fractionalKernelConst_pos d (by linarith) (by linarith)

private theorem continuousAt_real_Gamma_of_pos {x : ℝ} (hx : 0 < x) :
    ContinuousAt Real.Gamma x := by
  have hne : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := by
    intro m hm
    have hre := congrArg Complex.re hm
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hC : ContinuousAt (fun t : ℝ ↦ (Complex.Gamma (t : ℂ)).re) x :=
    Complex.continuous_re.continuousAt.comp
      ((Complex.differentiableAt_Gamma _ hne).continuousAt.comp
        Complex.continuous_ofReal.continuousAt)
  refine hC.congr (.of_forall fun t ↦ ?_)
  simp [Complex.Gamma_ofReal]

/-- Small-order asymptotic: `c_{d, s} / s → π^{-d/2} Γ(d/2)` as `s → 0⁺` for `d ≥ 1`. -/
theorem tendsto_fractionalLaplacianConst_div_self_zero {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun s : ℝ ↦ fractionalLaplacianConst d s / s) (𝓝[>] 0)
      (𝓝 (Real.pi ^ (-(d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2))) := by
  have h4 : ContinuousAt (fun s : ℝ ↦ (4 : ℝ) ^ s) 0 :=
    Real.continuousAt_const_rpow (by norm_num)
  have hGnum : ContinuousAt (fun s : ℝ ↦ Real.Gamma (((d : ℝ) + 2 * s) / 2)) 0 :=
    ContinuousAt.comp (g := Real.Gamma) (f := fun s : ℝ ↦ ((d : ℝ) + 2 * s) / 2)
      (by simpa using continuousAt_real_Gamma_of_pos (by positivity : (0 : ℝ) < (d : ℝ) / 2))
      ((by fun_prop : Continuous fun s : ℝ ↦ ((d : ℝ) + 2 * s) / 2).continuousAt)
  have hGden : ContinuousAt (fun s : ℝ ↦ Real.Gamma (1 - s)) 0 :=
    ContinuousAt.comp (g := Real.Gamma) (f := fun s : ℝ ↦ (1 : ℝ) - s)
      (by simpa using continuousAt_real_Gamma_of_pos one_pos)
      ((by fun_prop : Continuous fun s : ℝ ↦ (1 : ℝ) - s).continuousAt)
  have hmain : Tendsto
      (fun s : ℝ ↦ (4 : ℝ) ^ s * Real.pi ^ (-(d : ℝ) / 2) *
        Real.Gamma (((d : ℝ) + 2 * s) / 2) / Real.Gamma (1 - s))
      (𝓝[>] 0) (𝓝 (Real.pi ^ (-(d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2))) := by
    have hc := (((h4.mul (continuousAt_const (y := Real.pi ^ (-(d : ℝ) / 2)))).mul hGnum).div hGden
      (by simp [Real.Gamma_one])).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [Pi.mul_def, Pi.div_def, Real.rpow_zero, Real.Gamma_one] using hc
  refine hmain.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [fractionalLaplacianConst_def]; field_simp [ne_of_gt hs]

/-- Vanishing of `c_{d, s}` as `s → 0⁺` for `d ≥ 1`. -/
theorem tendsto_fractionalLaplacianConst_zero {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fractionalLaplacianConst d) (𝓝[>] 0) (𝓝 0) := by
  have hmul := (tendsto_fractionalLaplacianConst_div_self_zero hd).mul
    ((continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
  rw [id_eq, mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact div_mul_cancel₀ _ (ne_of_gt hs)

/-- Top-order asymptotic: `c_{d, s} / (1 - s) → 4 π^{-d/2} Γ((d + 2)/2)` as `s → 1⁻` for `d ≥ 1`. -/
theorem tendsto_fractionalLaplacianConst_div_one_sub_one {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun s : ℝ ↦ fractionalLaplacianConst d s / (1 - s)) (𝓝[<] 1)
      (𝓝 (4 * Real.pi ^ (-(d : ℝ) / 2) * Real.Gamma (((d : ℝ) + 2) / 2))) := by
  have h4 : ContinuousAt (fun s : ℝ ↦ (4 : ℝ) ^ s) 1 :=
    Real.continuousAt_const_rpow (by norm_num)
  have hGnum : ContinuousAt (fun s : ℝ ↦ Real.Gamma (((d : ℝ) + 2 * s) / 2)) 1 :=
    ContinuousAt.comp (g := Real.Gamma) (f := fun s : ℝ ↦ ((d : ℝ) + 2 * s) / 2)
      (by simpa using continuousAt_real_Gamma_of_pos (by positivity : (0 : ℝ) < ((d : ℝ) + 2) / 2))
      ((by fun_prop : Continuous fun s : ℝ ↦ ((d : ℝ) + 2 * s) / 2).continuousAt)
  have hGden : ContinuousAt (fun s : ℝ ↦ Real.Gamma (2 - s)) 1 :=
    ContinuousAt.comp (g := Real.Gamma) (f := fun s : ℝ ↦ (2 : ℝ) - s)
      (by simpa [show (2 : ℝ) - 1 = 1 by norm_num] using continuousAt_real_Gamma_of_pos one_pos)
      ((by fun_prop : Continuous fun s : ℝ ↦ (2 : ℝ) - s).continuousAt)
  have hmain : Tendsto
      (fun s : ℝ ↦ (4 : ℝ) ^ s * Real.pi ^ (-(d : ℝ) / 2) * s *
        Real.Gamma (((d : ℝ) + 2 * s) / 2) / Real.Gamma (2 - s))
      (𝓝[<] 1) (𝓝 (4 * Real.pi ^ (-(d : ℝ) / 2) * Real.Gamma (((d : ℝ) + 2) / 2))) := by
    have hc := ((((h4.mul (continuousAt_const (y := Real.pi ^ (-(d : ℝ) / 2)))).mul
      continuousAt_id).mul hGnum).div hGden
      (by simp [show (2 : ℝ) - 1 = 1 by norm_num, Real.Gamma_one])).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    simpa [Pi.mul_def, Pi.div_def, Real.rpow_one, show (2 : ℝ) - 1 = 1 by norm_num,
      Real.Gamma_one] using hc
  refine hmain.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hGrel : Real.Gamma (2 - s) = (1 - s) * Real.Gamma (1 - s) := by
    simpa [show (1 - s) + 1 = 2 - s by ring] using
      Real.Gamma_add_one (sub_ne_zero.mpr (ne_of_gt hs))
  rw [fractionalLaplacianConst_def, div_div, mul_comm (Real.Gamma (1 - s)) (1 - s), ← hGrel]

/-- Equivalent top-order asymptotic in terms of `Γ(d/2)`:
`c_{d, s} / (1 - s) → 2 d π^{-d/2} Γ(d/2)` as `s → 1⁻` for `d ≥ 1`. -/
theorem tendsto_fractionalLaplacianConst_div_one_sub_one_eq {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun s : ℝ ↦ fractionalLaplacianConst d s / (1 - s)) (𝓝[<] 1)
      (𝓝 (2 * (d : ℝ) * Real.pi ^ (-(d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2))) := by
  have hG : Real.Gamma (((d : ℝ) + 2) / 2) = ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) := by
    rw [show ((d : ℝ) + 2) / 2 = (d : ℝ) / 2 + 1 by ring, Real.Gamma_add_one (by positivity)]
  rw [show 2 * (d : ℝ) * Real.pi ^ (-(d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) =
    4 * Real.pi ^ (-(d : ℝ) / 2) * Real.Gamma (((d : ℝ) + 2) / 2) by rw [hG]; ring]
  exact tendsto_fractionalLaplacianConst_div_one_sub_one hd

/-- Vanishing of `c_{d, s}` as `s → 1⁻` for `d ≥ 1`. -/
theorem tendsto_fractionalLaplacianConst_one {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fractionalLaplacianConst d) (𝓝[<] 1) (𝓝 0) := by
  have h1s : Tendsto (fun s : ℝ ↦ (1 : ℝ) - s) (𝓝[<] 1) (𝓝 0) := by
    simpa using ((by fun_prop : Continuous fun s : ℝ ↦ (1 : ℝ) - s).continuousAt
      (x := (1 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  have hmul := (tendsto_fractionalLaplacianConst_div_one_sub_one hd).mul h1s
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hs))

end NormalizationConstant

/-! ### Section 2: Singular-Integral / Second-Difference Fractional Laplacian -/

section SingularIntegral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The singular-integral (symmetric second-difference) fractional Laplacian `(-Δ)^s u(x)`:
`(c_{d, s} / 2) * ∫ y, (2 u(x) - u(x + y) - u(x - y)) / ‖y‖^{d + 2s}`. -/
def pvFractionalLaplacian (s : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  (fractionalLaplacianConst (Module.finrank ℝ E) s / 2) *
    ∫ y : E, (2 * u x - u (x + y) - u (x - y)) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)

/-- Definitional formula for `pvFractionalLaplacian`. -/
theorem pvFractionalLaplacian_def (s : ℝ) (u : E → ℝ) (x : E) :
    pvFractionalLaplacian s u x =
      (fractionalLaplacianConst (Module.finrank ℝ E) s / 2) *
        ∫ y : E, (2 * u x - u (x + y) - u (x - y)) /
          ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) := by rfl

/-- Exact agreement between `pvFractionalLaplacian` and
`TauCeti.RealFracSobolev.fracLaplacianPointwise`. -/
theorem pvFractionalLaplacian_eq_fracLaplacianPointwise (s : ℝ) (u : E → ℝ) (x : E) :
    pvFractionalLaplacian s u x = TauCeti.RealFracSobolev.fracLaplacianPointwise s u x := by
  rw [pvFractionalLaplacian_def, TauCeti.RealFracSobolev.fracLaplacianPointwise_def,
    fractionalLaplacianConst_eq_fractionalKernelConst]
  have hfun : (fun y : E ↦ (2 * u x - u (x + y) - u (x - y)) /
      ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) =
      fun y : E ↦ -((u (x + y) + u (x - y) - 2 * u x) /
        ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) := by
    ext y; ring
  rw [hfun, integral_neg]
  ring

/-- Absolute integrability of the symmetric second-difference kernel for Schwartz functions. -/
theorem integrable_secondDiff_schwartz [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (φ : 𝓢(E, ℝ)) (x : E) :
    Integrable (fun y : E ↦
      (2 * φ x - φ (x + y) - φ (x - y)) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) volume := by
  have h := (TauCeti.RealFracSobolev.integrable_second_diff_div_rpow_schwartz hs₀ hs₁ φ x).neg
  refine h.congr (.of_forall fun y ↦ ?_)
  dsimp only [Pi.neg_apply]
  ring

/-- Absolute integrability of the symmetric second-difference kernel on
`C^{1,1}_{loc}(Ω) ∩ L_s(E)`. -/
theorem integrable_secondDiff_of_isLocC11On {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} {u : E → ℝ} (hu_c11 : MeasureTheory.IsLocC11On u Ω)
    (hu_ls : TauCeti.RealFracSobolev.MemWeightedLs s u) {x : E} (hx : x ∈ Ω) :
    Integrable (fun y : E ↦
      (2 * u x - u (x + y) - u (x - y)) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) volume := by
  have h := (MeasureTheory.integrable_second_diff_of_isLocC11On hs₀ hs₁ hu_c11 hu_ls hx).neg
  refine h.congr (.of_forall fun y ↦ ?_)
  dsimp only [Pi.neg_apply]
  ring

private theorem ae_eq_compl_ball_compl_closedBall [Nontrivial E] :
    ((ball (0 : E) 1)ᶜ : Set E) =ᵐ[volume] (closedBall (0 : E) 1)ᶜ := by
  rw [ae_eq_set]
  refine ⟨?_, measure_mono_null (fun y hy ↦ by
    simp only [Set.mem_sdiff, mem_compl_iff, mem_closedBall, mem_ball, not_not] at hy
    linarith [hy.1, hy.2]) measure_empty⟩
  have hsub : (ball (0 : E) 1)ᶜ \ (closedBall (0 : E) 1)ᶜ = sphere (0 : E) 1 := by
    ext y
    simp only [Set.mem_sdiff, mem_compl_iff, mem_ball, mem_closedBall, mem_sphere, not_lt, not_le,
      dist_zero_right]
    exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩
  rw [hsub]
  exact MeasureTheory.Measure.addHaar_sphere volume (0 : E) 1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem abs_secondDiff_le_of_norm_iteratedFDeriv_two_le_ball {u : E → ℝ} {M r : ℝ}
    (hu : ContDiff ℝ 2 u) (x : E)
    (hbd : ∀ z ∈ closedBall x r, ‖iteratedFDeriv ℝ 2 u z‖ ≤ M) {y : E} (hy : ‖y‖ ≤ r) :
    |2 * u x - u (x + y) - u (x - y)| ≤ M * ‖y‖ ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ u (x + t • y) + u (x - t • y) - 2 * u x
  have hg_cont : ContDiff ℝ 2 g := by
    have h1 : ContDiff ℝ 2 (fun t : ℝ ↦ x + t • y) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have h2 : ContDiff ℝ 2 (fun t : ℝ ↦ x - t • y) :=
      contDiff_const.sub (contDiff_id.smul contDiff_const)
    exact ((hu.comp h1).add (hu.comp h2)).sub contDiff_const
  have hg0 : g 0 = 0 := by simp [g]; ring
  have hderiv_g : ∀ t : ℝ, HasDerivAt g
      (fderiv ℝ u (x + t • y) y - fderiv ℝ u (x - t • y) y) t := fun t ↦ by
    have hp : HasDerivAt (fun τ : ℝ ↦ x + τ • y) y t := by
      simpa using ((hasDerivAt_id t).smul_const y).const_add x
    have hm : HasDerivAt (fun τ : ℝ ↦ x - τ • y) (-y) t := by
      convert (hasDerivAt_const t x).sub ((hasDerivAt_id t).smul_const y) using 1
      · ext τ; simp
      · simp
    have hu1 := (hu.differentiable (by decide) (x + t • y)).hasFDerivAt.comp_hasDerivAt t hp
    have hu2 := (hu.differentiable (by decide) (x - t • y)).hasFDerivAt.comp_hasDerivAt t hm
    convert (hu1.add hu2).sub (hasDerivAt_const t (2 * u x)) using 1
    · ext τ; simp [g]
    · simp [sub_eq_add_neg]
  have hdiff_f : Differentiable ℝ (fderiv ℝ u) := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ u) := by
      simpa [show (1 : ℕ∞) + 1 = 2 by rfl] using hu.fderiv_right (m := 1) le_rfl
    exact h1.differentiable (by decide)
  have hderiv_bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv g t‖ ≤ 2 * M * ‖y‖ ^ 2 * t := fun t ht ↦ by
    rw [(hderiv_g t).deriv, Real.norm_eq_abs]
    have hmem_p : x + t • y ∈ closedBall x r := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg y) ht.2).trans hy
    have hmem_m : x - t • y ∈ closedBall x r := by
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg y) ht.2).trans hy
    have hlip : ∀ z ∈ closedBall x r, ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ M := fun z hz ↦ by
      rw [← norm_iteratedFDeriv_one (fderiv ℝ u), norm_iteratedFDeriv_fderiv]
      exact hbd z hz
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ u)
      (fun z _ ↦ hdiff_f z) hlip (convex_closedBall x r) hmem_m hmem_p
    have hstep : ‖(fderiv ℝ u (x + t • y) - fderiv ℝ u (x - t • y)) y‖ ≤
        ‖fderiv ℝ u (x + t • y) - fderiv ℝ u (x - t • y)‖ * ‖y‖ :=
      ContinuousLinearMap.le_opNorm _ y
    have hdiff_pt : (x + t • y) - (x - t • y) = (2 * t) • y := by module
    rw [hdiff_pt, norm_smul, Real.norm_of_nonneg (by linarith [ht.1])] at hmv
    have h1 : |fderiv ℝ u (x + t • y) y - fderiv ℝ u (x - t • y) y| ≤
        M * (2 * t * ‖y‖) * ‖y‖ := by
      simpa [sub_apply, Real.norm_eq_abs] using
        hstep.trans (mul_le_mul_of_nonneg_right hmv (norm_nonneg y))
    nlinarith
  have hle : |g 1 - g 0| ≤ M * ‖y‖ ^ 2 := by
    have hftc : g 1 - g 0 = ∫ t in (0 : ℝ)..1, deriv g t := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hderiv_g t).deriv ▸ hderiv_g t) ?_).symm
      exact (hg_cont.continuous_deriv (by decide)).intervalIntegrable 0 1
    rw [hftc, ← Real.norm_eq_abs]
    calc ‖∫ t in (0 : ℝ)..1, deriv g t‖
        ≤ ∫ t in (0 : ℝ)..1, ‖deriv g t‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, 2 * M * ‖y‖ ^ 2 * t :=
          intervalIntegral.integral_mono_on zero_le_one
            ((hg_cont.continuous_deriv (by decide)).norm.intervalIntegrable 0 1)
            ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
            (fun t ht ↦ hderiv_bound t ht)
      _ = M * ‖y‖ ^ 2 := by
          rw [intervalIntegral.integral_const_mul, integral_id]
          ring
  have hgeq : |2 * u x - u (x + y) - u (x - y)| = |g 1 - g 0| := by
    rw [hg0, sub_zero, ← abs_neg]
    congr 1; simp [g]; ring
  rw [hgeq]
  exact hle

/-- Absolute integrability of the symmetric second-difference kernel for bounded `C²` functions
with bounded second Fréchet derivative (`C_b²(E)`). -/
theorem integrable_secondDiff_of_bounded_contDiff_two {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {u : E → ℝ} (hu : ContDiff ℝ 2 u) (hM : ∃ M : ℝ, ∀ y : E, |u y| ≤ M)
    (hM₂ : ∃ M₂ : ℝ, ∀ y : E, ‖iteratedFDeriv ℝ 2 u y‖ ≤ M₂) (x : E) :
    Integrable (fun y : E ↦
      (2 * u x - u (x + y) - u (x - y)) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) volume := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hzero : (fun y : E ↦ (2 * u x - u (x + y) - u (x - y)) /
        ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) = fun _ ↦ 0 := by
      ext y
      have hy : y = 0 := Subsingleton.elim y 0
      simp only [hy, add_zero, sub_zero]
      rw [show 2 * u x - u x - u x = 0 by ring, zero_div]
    rw [hzero]
    exact integrable_zero E ℝ volume
  obtain ⟨M, hM⟩ := hM
  obtain ⟨M₂, hM₂⟩ := hM₂
  have hM_nn : 0 ≤ M := (abs_nonneg (u x)).trans (hM x)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ x)
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hmeas : AEStronglyMeasurable (fun y : E ↦
      (2 * u x - u (x + y) - u (x - y)) / ‖y‖ ^ (d + 2 * s)) volume := by
    have hcont_num : Continuous (fun y : E ↦ 2 * u x - u (x + y) - u (x - y)) :=
      (continuous_const.sub (hu.continuous.comp (continuous_const.add continuous_id))).sub
        (hu.continuous.comp (continuous_const.sub continuous_id))
    exact (hcont_num.measurable.div
      (continuous_norm.rpow_const
        (fun _ ↦ Or.inr (by positivity))).measurable).aestronglyMeasurable
  have hball : IntegrableOn (fun y : E ↦
      (2 * u x - u (x + y) - u (x - y)) / ‖y‖ ^ (d + 2 * s)) (ball (0 : E) 1) volume := by
    have hdom : IntegrableOn (fun y : E ↦ M₂ * ‖y‖ ^ (-(d + 2 * s - 2)))
        (ball (0 : E) 1) volume :=
      (TauCeti.integrableOn_norm_rpow_ball (E := E) (mu := volume) (R := 1)
        (by linarith : -d < -(d + 2 * s - 2))).const_mul M₂
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
    have hy1 : ‖y‖ < 1 := by simpa [mem_ball, dist_zero_right] using hy
    by_cases hy0 : y = 0
    · subst hy0
      simp only [add_zero, sub_zero, norm_zero,
        Real.zero_rpow (by positivity : d + 2 * s ≠ 0), div_zero, norm_zero]
      positivity
    · have hnp : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hnp _)]
      have hsec := abs_secondDiff_le_of_norm_iteratedFDeriv_two_le_ball hu x
        (fun z _ ↦ hM₂ z) hy1.le
      calc |2 * u x - u (x + y) - u (x - y)| / ‖y‖ ^ (d + 2 * s)
          ≤ (M₂ * ‖y‖ ^ 2) / ‖y‖ ^ (d + 2 * s) := by gcongr
        _ = M₂ * ‖y‖ ^ (-(d + 2 * s - 2)) := by
            rw [mul_div_assoc, ← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_sub hnp]
            congr 2; push_cast; ring
  have hcompl : IntegrableOn (fun y : E ↦
      (2 * u x - u (x + y) - u (x - y)) / ‖y‖ ^ (d + 2 * s)) (closedBall (0 : E) 1)ᶜ volume := by
    have hdom : IntegrableOn (fun y : E ↦ (4 * M) * ‖y‖ ^ (-(d + 2 * s)))
        (closedBall (0 : E) 1)ᶜ volume :=
      ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := E) (mu := volume)
        (R := 1) one_pos).mpr (by linarith : -(d + 2 * s) < -d)).const_mul (4 * M)
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.isOpen_compl.measurableSet] with y hy
    have hy1 : 1 < ‖y‖ := by simpa [mem_closedBall, dist_zero_right] using hy
    have hnp : 0 < ‖y‖ := zero_lt_one.trans hy1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hnp _),
      div_eq_mul_inv, ← Real.rpow_neg hnp.le]
    have hnum : |2 * u x - u (x + y) - u (x - y)| ≤ 4 * M := by
      have h1 := hM x; have h2 := hM (x + y); have h3 := hM (x - y)
      have h2x : |2 * u x| = 2 * |u x| := by rw [abs_mul, abs_of_pos zero_lt_two]
      linarith [abs_sub (2 * u x - u (x + y)) (u (x - y)), abs_sub (2 * u x) (u (x + y))]
    exact mul_le_mul_of_nonneg_right hnum (Real.rpow_nonneg hnp.le _)
  rw [← integrableOn_univ, ← union_compl_self (ball (0 : E) 1)]
  exact hball.union (hcompl.congr_set_ae ae_eq_compl_ball_compl_closedBall)

/-- **Cauchy principal value convergence**: for `u ∈ C^{1,1}_{loc}(Ω) ∩ L_s(E)`, `0 < s < 1`, and
`x ∈ Ω`, the exterior truncated integrals converge to `pvFractionalLaplacian s u x` as `ε → 0⁺`. -/
theorem tendsto_cauchyPV_pvFractionalLaplacian [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set E} {u : E → ℝ} (hu_c11 : MeasureTheory.IsLocC11On u Ω)
    (hu_ls : TauCeti.RealFracSobolev.MemWeightedLs s u) {x : E} (hx : x ∈ Ω) :
    Tendsto (fun ε : ℝ ↦
      fractionalLaplacianConst (Module.finrank ℝ E) s *
        ∫ y in (closedBall x ε)ᶜ, (u x - u y) / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))
      (𝓝[>] 0) (𝓝 (pvFractionalLaplacian s u x)) := by
  rw [pvFractionalLaplacian_eq_fracLaplacianPointwise]
  simpa only [fractionalLaplacianConst_eq_fractionalKernelConst] using
    MeasureTheory.tendsto_cauchyPV_fracLaplacianPointwise hs₀ hs₁ hu_c11 hu_ls hx

@[simp]
theorem pvFractionalLaplacian_zero (s : ℝ) (x : E) :
    pvFractionalLaplacian s (0 : E → ℝ) x = 0 := by
  rw [pvFractionalLaplacian_eq_fracLaplacianPointwise,
    TauCeti.RealFracSobolev.fracLaplacianPointwise_zero]

@[simp]
theorem pvFractionalLaplacian_const (s c : ℝ) (x : E) :
    pvFractionalLaplacian s (fun _ : E ↦ c) x = 0 := by
  rw [pvFractionalLaplacian_eq_fracLaplacianPointwise,
    MeasureTheory.fracLaplacianPointwise_const]

@[simp]
theorem pvFractionalLaplacian_neg (s : ℝ) (u : E → ℝ) (x : E) :
    pvFractionalLaplacian s (-u) x = -pvFractionalLaplacian s u x := by
  rw [pvFractionalLaplacian_eq_fracLaplacianPointwise,
    pvFractionalLaplacian_eq_fracLaplacianPointwise,
    MeasureTheory.fracLaplacianPointwise_neg]

/-- Scalar homogeneity of `pvFractionalLaplacian`. -/
theorem pvFractionalLaplacian_const_mul (s c : ℝ) (u : E → ℝ) (x : E) :
    pvFractionalLaplacian s (fun y ↦ c * u y) x = c * pvFractionalLaplacian s u x := by
  rw [pvFractionalLaplacian_eq_fracLaplacianPointwise,
    pvFractionalLaplacian_eq_fracLaplacianPointwise,
    MeasureTheory.fracLaplacianPointwise_const_mul]

/-- Additivity of `pvFractionalLaplacian` when both second-difference kernels are integrable. -/
theorem pvFractionalLaplacian_add {s : ℝ} {u v : E → ℝ} {x : E}
    (hu : Integrable (fun y : E ↦
      (2 * u x - u (x + y) - u (x - y)) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) volume)
    (hv : Integrable (fun y : E ↦
      (2 * v x - v (x + y) - v (x - y)) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) volume) :
    pvFractionalLaplacian s (u + v) x =
      pvFractionalLaplacian s u x + pvFractionalLaplacian s v x := by
  rw [pvFractionalLaplacian_eq_fracLaplacianPointwise,
    pvFractionalLaplacian_eq_fracLaplacianPointwise,
    pvFractionalLaplacian_eq_fracLaplacianPointwise]
  refine MeasureTheory.fracLaplacianPointwise_add ?_ ?_
  · exact hu.neg.congr (.of_forall fun y ↦ by dsimp only [Pi.neg_apply]; ring)
  · exact hv.neg.congr (.of_forall fun y ↦ by dsimp only [Pi.neg_apply]; ring)

/-- Subtractivity of `pvFractionalLaplacian` when both second-difference kernels are integrable. -/
theorem pvFractionalLaplacian_sub {s : ℝ} {u v : E → ℝ} {x : E}
    (hu : Integrable (fun y : E ↦
      (2 * u x - u (x + y) - u (x - y)) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) volume)
    (hv : Integrable (fun y : E ↦
      (2 * v x - v (x + y) - v (x - y)) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) volume) :
    pvFractionalLaplacian s (u - v) x =
      pvFractionalLaplacian s u x - pvFractionalLaplacian s v x := by
  rw [pvFractionalLaplacian_eq_fracLaplacianPointwise,
    pvFractionalLaplacian_eq_fracLaplacianPointwise,
    pvFractionalLaplacian_eq_fracLaplacianPointwise]
  refine MeasureTheory.fracLaplacianPointwise_sub ?_ ?_
  · exact hu.neg.congr (.of_forall fun y ↦ by dsimp only [Pi.neg_apply]; ring)
  · exact hv.neg.congr (.of_forall fun y ↦ by dsimp only [Pi.neg_apply]; ring)

/-- Right-translation equivariance of `pvFractionalLaplacian`. -/
theorem pvFractionalLaplacian_comp_add_right (s : ℝ) (u : E → ℝ) (a x : E) :
    pvFractionalLaplacian s (fun y ↦ u (y + a)) x = pvFractionalLaplacian s u (x + a) := by
  rw [pvFractionalLaplacian_eq_fracLaplacianPointwise,
    pvFractionalLaplacian_eq_fracLaplacianPointwise,
    MeasureTheory.fracLaplacianPointwise_comp_add_right]

/-- Right-subtraction equivariance of `pvFractionalLaplacian`. -/
theorem pvFractionalLaplacian_comp_sub_right (s : ℝ) (u : E → ℝ) (a x : E) :
    pvFractionalLaplacian s (fun y ↦ u (y - a)) x = pvFractionalLaplacian s u (x - a) := by
  rw [pvFractionalLaplacian_eq_fracLaplacianPointwise,
    pvFractionalLaplacian_eq_fracLaplacianPointwise,
    MeasureTheory.fracLaplacianPointwise_comp_sub_right]

/-- Linear isometry (rotation/reflection) equivariance of `pvFractionalLaplacian`. -/
theorem pvFractionalLaplacian_comp_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] E) (s : ℝ)
    (u : E → ℝ) (x : E) :
    pvFractionalLaplacian s (u ∘ e) x = pvFractionalLaplacian s u (e x) := by
  rw [pvFractionalLaplacian_eq_fracLaplacianPointwise,
    pvFractionalLaplacian_eq_fracLaplacianPointwise,
    MeasureTheory.fracLaplacianPointwise_comp_linearIsometryEquiv]

/-- Full Euclidean isometry equivariance of `pvFractionalLaplacian`. -/
theorem pvFractionalLaplacian_comp_isometryEquiv (e : E ≃ᵢ E) (s : ℝ) (u : E → ℝ) (x : E) :
    pvFractionalLaplacian s (u ∘ e) x = pvFractionalLaplacian s u (e x) := by
  rw [pvFractionalLaplacian_eq_fracLaplacianPointwise,
    pvFractionalLaplacian_eq_fracLaplacianPointwise,
    MeasureTheory.fracLaplacianPointwise_comp_isometryEquiv]

/-- Scaling covariance of `pvFractionalLaplacian`: dilating by `r > 0` scales by `r ^ (2 * s)`. -/
theorem pvFractionalLaplacian_comp_smul (s : ℝ) {r : ℝ} (hr : 0 < r) (u : E → ℝ) (x : E) :
    pvFractionalLaplacian s (fun y ↦ u (r • y)) x =
      r ^ (2 * s) * pvFractionalLaplacian s u (r • x) := by
  rw [pvFractionalLaplacian_eq_fracLaplacianPointwise,
    pvFractionalLaplacian_eq_fracLaplacianPointwise,
    MeasureTheory.fracLaplacianPointwise_comp_smul s hr]

/-- Inverse scaling covariance of `pvFractionalLaplacian`: dilating by `r⁻¹` (`r > 0`) scales by
`r ^ (-2 * s)`. -/
theorem pvFractionalLaplacian_comp_inv_smul (s : ℝ) {r : ℝ} (hr : 0 < r) (u : E → ℝ) (x : E) :
    pvFractionalLaplacian s (fun y ↦ u (r⁻¹ • y)) x =
      r ^ (-2 * s) * pvFractionalLaplacian s u (r⁻¹ • x) := by
  rw [pvFractionalLaplacian_eq_fracLaplacianPointwise,
    pvFractionalLaplacian_eq_fracLaplacianPointwise,
    MeasureTheory.fracLaplacianPointwise_comp_inv_smul s hr]

end SingularIntegral

/-! ### Section 3: Pointwise Maximum Principle -/

section MaximumPrinciple

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Weak global maximum principle**: if `0 < s < 1` and `u` attains a global maximum at `x`,
then `0 ≤ (-Δ)^s u(x)`. -/
theorem pvFractionalLaplacian_nonneg_of_isMax {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {u : E → ℝ} {x : E} (hmax : ∀ y : E, u y ≤ u x) :
    0 ≤ pvFractionalLaplacian s u x := by
  have hmin : ∀ y : E, (-u) x ≤ (-u) y := fun y ↦ neg_le_neg (hmax y)
  have h := MeasureTheory.fracLaplacianPointwise_nonpos_of_le hs₀ hs₁ hmin
  rw [MeasureTheory.fracLaplacianPointwise_neg, ← pvFractionalLaplacian_eq_fracLaplacianPointwise]
    at h
  linarith

/-- **Strong global maximum principle (a.e. rigidity)**: if `0 < s < 1`, `u` attains a global
maximum at `x` with integrable second-difference kernel, and `(-Δ)^s u(x) = 0`, then
`u =ᵐ[volume] fun _ ↦ u x`. -/
theorem ae_eq_const_of_pvFractionalLaplacian_eq_zero_of_isMax {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {u : E → ℝ} {x : E}
    (hint : Integrable (fun y : E ↦
      (2 * u x - u (x + y) - u (x - y)) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) volume)
    (hmax : ∀ y : E, u y ≤ u x) (hzero : pvFractionalLaplacian s u x = 0) :
    u =ᵐ[volume] fun _ ↦ u x := by
  have hmin : ∀ y : E, (-u) x ≤ (-u) y := fun y ↦ neg_le_neg (hmax y)
  have hint' : Integrable (fun h : E ↦
      ((-u) (x + h) + (-u) (x - h) - 2 * (-u) x) /
        ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) volume :=
    hint.congr (.of_forall fun h ↦ by simp only [Pi.neg_apply]; ring)
  have hzero' : TauCeti.RealFracSobolev.fracLaplacianPointwise s (-u) x = 0 := by
    rw [MeasureTheory.fracLaplacianPointwise_neg, ← pvFractionalLaplacian_eq_fracLaplacianPointwise,
      hzero, neg_zero]
  filter_upwards [MeasureTheory.ae_eq_of_fracLaplacianPointwise_eq_zero_of_le hs₀ hs₁ hint' hmin
    hzero'] with y hy
  exact neg_inj.mp hy

/-- **Continuous strong global maximum principle**: if `u` is continuous, attains a global maximum
at `x` with integrable second-difference kernel, and `(-Δ)^s u(x) = 0`, then `u` is identically
constant on `E`. -/
theorem eq_const_of_pvFractionalLaplacian_eq_zero_of_isMax_continuous {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {u : E → ℝ} {x : E} (hu : Continuous u)
    (hint : Integrable (fun y : E ↦
      (2 * u x - u (x + y) - u (x - y)) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) volume)
    (hmax : ∀ y : E, u y ≤ u x) (hzero : pvFractionalLaplacian s u x = 0) :
    ∀ y : E, u y = u x := by
  have hae := ae_eq_const_of_pvFractionalLaplacian_eq_zero_of_isMax hs₀ hs₁ hint hmax hzero
  exact congrFun ((hu.ae_eq_iff_eq (μ := volume) continuous_const).mp hae)

/-- **Weak global minimum principle**: if `0 < s < 1` and `u` attains a global minimum at `x`,
then `(-Δ)^s u(x) ≤ 0`. -/
theorem pvFractionalLaplacian_nonpos_of_isMin {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {u : E → ℝ} {x : E} (hmin : ∀ y : E, u x ≤ u y) :
    pvFractionalLaplacian s u x ≤ 0 := by
  rw [pvFractionalLaplacian_eq_fracLaplacianPointwise]
  exact MeasureTheory.fracLaplacianPointwise_nonpos_of_le hs₀ hs₁ hmin

end MaximumPrinciple

/-! ### Section 4: Fractional Dirichlet Form and Nonlocal Integration by Parts -/

section DirichletForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The unnormalized fractional Gagliardo–Dirichlet bilinear integral
`∫_{E × E} (u(x) - u(y)) (v(x) - v(y)) / ‖x - y‖^{d + 2s} dx dy`. -/
def fractionalDirichletForm (s : ℝ) (u v : E → ℝ) : ℝ :=
  ∫ p : E × E, (u p.1 - u p.2) * (v p.1 - v p.2) /
    ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) ∂((volume : Measure E).prod volume)

/-- Definitional formula for `fractionalDirichletForm`. -/
theorem fractionalDirichletForm_def (s : ℝ) (u v : E → ℝ) :
    fractionalDirichletForm s u v =
      ∫ p : E × E, (u p.1 - u p.2) * (v p.1 - v p.2) /
        ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) ∂((volume : Measure E).prod volume) := by
  rfl

/-- Symmetry of `fractionalDirichletForm`. -/
theorem fractionalDirichletForm_comm (s : ℝ) (u v : E → ℝ) :
    fractionalDirichletForm s u v = fractionalDirichletForm s v u := by
  simp only [fractionalDirichletForm_def, mul_comm (u _ - u _)]

/-- Nonnegativity of `fractionalDirichletForm s u u`. -/
theorem fractionalDirichletForm_self_nonneg (s : ℝ) (u : E → ℝ) :
    0 ≤ fractionalDirichletForm s u u := by
  rw [fractionalDirichletForm_def]
  exact integral_nonneg fun p ↦
    div_nonneg (mul_self_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)

@[simp]
theorem fractionalDirichletForm_zero_left (s : ℝ) (v : E → ℝ) :
    fractionalDirichletForm s (0 : E → ℝ) v = 0 := by
  simp [fractionalDirichletForm_def]

@[simp]
theorem fractionalDirichletForm_zero_right (s : ℝ) (u : E → ℝ) :
    fractionalDirichletForm s u (0 : E → ℝ) = 0 := by
  simp [fractionalDirichletForm_def]

@[simp]
theorem fractionalDirichletForm_const_left (s c : ℝ) (v : E → ℝ) :
    fractionalDirichletForm s (fun _ : E ↦ c) v = 0 := by
  simp [fractionalDirichletForm_def]

@[simp]
theorem fractionalDirichletForm_const_right (s c : ℝ) (u : E → ℝ) :
    fractionalDirichletForm s u (fun _ : E ↦ c) = 0 := by
  simp [fractionalDirichletForm_def]

/-- Left scalar homogeneity of `fractionalDirichletForm`. -/
theorem fractionalDirichletForm_smul_left (s c : ℝ) (u v : E → ℝ) :
    fractionalDirichletForm s (c • u) v = c * fractionalDirichletForm s u v := by
  rw [fractionalDirichletForm_def, fractionalDirichletForm_def]
  have hfun : (fun p : E × E ↦ ((c • u) p.1 - (c • u) p.2) * (v p.1 - v p.2) /
      ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) =
      fun p : E × E ↦ c * ((u p.1 - u p.2) * (v p.1 - v p.2) /
        ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) := by
    ext p; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hfun, integral_const_mul]

/-- Right scalar homogeneity of `fractionalDirichletForm`. -/
theorem fractionalDirichletForm_smul_right (s c : ℝ) (u v : E → ℝ) :
    fractionalDirichletForm s u (c • v) = c * fractionalDirichletForm s u v := by
  rw [fractionalDirichletForm_comm, fractionalDirichletForm_smul_left,
    fractionalDirichletForm_comm]

@[simp]
theorem fractionalDirichletForm_neg_left (s : ℝ) (u v : E → ℝ) :
    fractionalDirichletForm s (-u) v = -fractionalDirichletForm s u v := by
  simpa using fractionalDirichletForm_smul_left s (-1) u v

@[simp]
theorem fractionalDirichletForm_neg_right (s : ℝ) (u v : E → ℝ) :
    fractionalDirichletForm s u (-v) = -fractionalDirichletForm s u v := by
  simpa using fractionalDirichletForm_smul_right s (-1) u v

private theorem fractionalDirichletForm_congr_ae {s : ℝ} {u₁ u₂ v₁ v₂ : E → ℝ}
    (hu : u₁ =ᵐ[volume] u₂) (hv : v₁ =ᵐ[volume] v₂) :
    fractionalDirichletForm s u₁ v₁ = fractionalDirichletForm s u₂ v₂ := by
  rw [fractionalDirichletForm_def, fractionalDirichletForm_def]
  refine integral_congr_ae ?_
  have hu1 : ∀ᵐ p : E × E ∂((volume : Measure E).prod volume), u₁ p.1 = u₂ p.1 :=
    Measure.quasiMeasurePreserving_fst.ae hu
  have hu2 : ∀ᵐ p : E × E ∂((volume : Measure E).prod volume), u₁ p.2 = u₂ p.2 :=
    Measure.quasiMeasurePreserving_snd.ae hu
  have hv1 : ∀ᵐ p : E × E ∂((volume : Measure E).prod volume), v₁ p.1 = v₂ p.1 :=
    Measure.quasiMeasurePreserving_fst.ae hv
  have hv2 : ∀ᵐ p : E × E ∂((volume : Measure E).prod volume), v₁ p.2 = v₂ p.2 :=
    Measure.quasiMeasurePreserving_snd.ae hv
  filter_upwards [hu1, hu2, hv1, hv2] with p h1 h2 h3 h4
  simp only [h1, h2, h3, h4]

/-- **Nonlocal integration by parts on Schwartz functions**: for `[Nontrivial E]`, `0 < s < 1`,
and `φ ψ : 𝓢(E, ℝ)`,
`∫ x, (-Δ)^s φ(x) ψ(x) dx = (c_{d, s} / 2) * fractionalDirichletForm s φ ψ`. -/
theorem integral_pvFractionalLaplacian_mul_eq [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (φ ψ : 𝓢(E, ℝ)) :
    (∫ x : E, pvFractionalLaplacian s φ x * ψ x) =
      (fractionalLaplacianConst (Module.finrank ℝ E) s / 2) * fractionalDirichletForm s φ ψ := by
  have h1 : (∫ x : E, pvFractionalLaplacian s φ x * ψ x) =
      ∫ x : E, TauCeti.RealFracSobolev.fracLaplacianPointwise s φ x * ψ x := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [pvFractionalLaplacian_eq_fracLaplacianPointwise]
  rw [h1, TauCeti.RealFracSobolev.integral_fracLaplacianPointwise_schwartz_mul_eq hs₀ hs₁ φ ψ,
    TauCeti.RealFracSobolev.fracDirichletForm_eq_cosineGagliardoConst_mul_integral hs₀ hs₁,
    ← fractionalLaplacianConst_eq_cosineGagliardoConst hs₀ hs₁]
  congr 1
  exact fractionalDirichletForm_congr_ae
    (TauCeti.RealFracSobolev.ofSchwartz_toLp_ae (s := s) φ)
    (TauCeti.RealFracSobolev.ofSchwartz_toLp_ae (s := s) ψ)

/-- **Symmetry of `(-Δ)^s` on Schwartz functions**:
`∫ x, (-Δ)^s φ(x) ψ(x) dx = ∫ x, φ(x) (-Δ)^s ψ(x) dx`. -/
theorem integral_pvFractionalLaplacian_mul_comm [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (φ ψ : 𝓢(E, ℝ)) :
    (∫ x : E, pvFractionalLaplacian s φ x * ψ x) =
      ∫ x : E, φ x * pvFractionalLaplacian s ψ x := by
  rw [integral_pvFractionalLaplacian_mul_eq hs₀ hs₁ φ ψ, fractionalDirichletForm_comm,
    ← integral_pvFractionalLaplacian_mul_eq hs₀ hs₁ ψ φ]
  exact integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)

/-- **Nonnegativity of the quadratic form of `(-Δ)^s` on Schwartz functions**:
`0 ≤ ∫ x, (-Δ)^s φ(x) φ(x) dx`. -/
theorem integral_pvFractionalLaplacian_mul_self_nonneg [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (φ : 𝓢(E, ℝ)) :
    0 ≤ ∫ x : E, pvFractionalLaplacian s φ x * φ x := by
  rw [integral_pvFractionalLaplacian_mul_eq hs₀ hs₁ φ φ]
  have hc := fractionalLaplacianConst_pos (Module.finrank ℝ E) hs₀ hs₁
  exact mul_nonneg (by positivity) (fractionalDirichletForm_self_nonneg s φ)

/-- **Nonlocal integration by parts for `u ∈ H^s(E)` and smooth compactly supported `φ`**:
`∫ x, u(x) (-Δ)^s φ(x) dx = (c_{d, s} / 2) * fractionalDirichletForm s u φ`. -/
theorem integral_mul_pvFractionalLaplacian_eq_dirichletForm [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (u : PaperLib.RealFracSobolev E s)
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    (∫ x : E, u.toLp x * pvFractionalLaplacian s φ x) =
      (fractionalLaplacianConst (Module.finrank ℝ E) s / 2) *
        fractionalDirichletForm s u.toLp φ := by
  have h1 : (∫ x : E, u.toLp x * pvFractionalLaplacian s φ x) =
      TauCeti.RealFracSobolev.fracLaplacianPairing s u.toLp φ := by
    rw [TauCeti.RealFracSobolev.fracLaplacianPairing_def]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [pvFractionalLaplacian_eq_fracLaplacianPointwise]
  rw [h1, TauCeti.RealFracSobolev.fracLaplacianPairing_eq_fracDirichletForm hs₀ hs₁ u hφ hc,
    TauCeti.RealFracSobolev.fracDirichletForm_eq_cosineGagliardoConst_mul_integral hs₀ hs₁,
    ← fractionalLaplacianConst_eq_cosineGagliardoConst hs₀ hs₁]
  congr 1
  exact fractionalDirichletForm_congr_ae .rfl
    (PaperLib.RealFracSobolev.ofCompactSupport_toLp_ae (s := s) hφ hc)

end DirichletForm

/-! ### Section 5: Plancherel and Fourier-Symbol Identities -/

section FourierAndPlancherel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem integral_complex_ofReal {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : X → ℝ) : (∫ x : X, (f x : ℂ) ∂μ) = ((∫ x : X, f x ∂μ : ℝ) : ℂ) :=
  integral_ofReal (𝕜 := ℂ) (f := f)

/-- **Unitary Plancherel identity for the fractional Dirichlet form on `H^s(E)`**:
`(c_{d, s} / 2) * fractionalDirichletForm s u u = ∫ ξ, (2 π ‖ξ‖)^{2s} ‖𝓕 u(ξ)‖² dξ`. -/
theorem plancherel_fractionalDirichletForm [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (u : PaperLib.RealFracSobolev E s) :
    (fractionalLaplacianConst (Module.finrank ℝ E) s / 2) *
        fractionalDirichletForm s u.toLp u.toLp =
      ∫ ξ : E, (2 * Real.pi * ‖ξ‖) ^ (2 * s) * ‖u.fourierLp ξ‖ ^ 2 := by
  have hlhs : (fractionalLaplacianConst (Module.finrank ℝ E) s / 2) *
      fractionalDirichletForm s u.toLp u.toLp = u.fracSeminormSq := by
    rw [TauCeti.RealFracSobolev.fracSeminormSq_eq_cosineGagliardoConst_mul_integral hs₀ hs₁ u,
      ← fractionalLaplacianConst_eq_cosineGagliardoConst hs₀ hs₁, fractionalDirichletForm_def]
    congr 1
    exact integral_congr_ae (.of_forall fun p ↦ by simp only [sq])
  have hnorm_sq : ‖u.weightedFourier‖ ^ 2 = ∫ ξ : E, ‖u.weightedFourier ξ‖ ^ 2 := by
    have h1 : ‖u.weightedFourier‖ ^ 2 = RCLike.re ⟪u.weightedFourier, u.weightedFourier⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K, ← map_pow, RCLike.ofReal_re]
    rw [h1, MeasureTheory.L2.inner_def]
    have h2 : (∫ ξ : E, ⟪u.weightedFourier ξ, u.weightedFourier ξ⟫_ℂ) =
        ∫ ξ : E, ((‖u.weightedFourier ξ‖ ^ 2 : ℝ) : ℂ) :=
      integral_congr_ae (.of_forall fun ξ ↦ by
        dsimp only
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), ← map_pow]
        rfl)
    rw [h2, integral_complex_ofReal]
    exact Complex.ofReal_re _
  rw [hlhs, PaperLib.RealFracSobolev.fracSeminormSq_eq_norm_sq, hnorm_sq]
  refine integral_congr_ae ?_
  filter_upwards [PaperLib.RealFracSobolev.weightedFourier_ae hs₀.le u] with ξ hξ
  rw [hξ, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) s), mul_pow,
    ← Real.rpow_natCast ((2 * Real.pi * ‖ξ‖) ^ s) 2, ← Real.rpow_mul (by positivity)]
  congr 2; push_cast; ring

/-- **Polarized Plancherel identity for the fractional Dirichlet form on `H^s(E)`**:
`(c_{d, s} / 2) * fractionalDirichletForm s u v = Re ∫ ξ, (2 π ‖ξ‖)^{2s} conj(𝓕 u(ξ)) 𝓕 v(ξ)`. -/
theorem plancherel_fractionalDirichletForm_polarized [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (u v : PaperLib.RealFracSobolev E s) :
    (fractionalLaplacianConst (Module.finrank ℝ E) s / 2) *
        fractionalDirichletForm s u.toLp v.toLp =
      RCLike.re (∫ ξ : E, (((2 * Real.pi * ‖ξ‖) ^ (2 * s) : ℝ) : ℂ) *
        starRingEnd ℂ (u.fourierLp ξ) * v.fourierLp ξ) := by
  have hlhs : (fractionalLaplacianConst (Module.finrank ℝ E) s / 2) *
      fractionalDirichletForm s u.toLp v.toLp = u.fracDirichletForm v := by
    rw [TauCeti.RealFracSobolev.fracDirichletForm_eq_cosineGagliardoConst_mul_integral hs₀ hs₁ u v,
      ← fractionalLaplacianConst_eq_cosineGagliardoConst hs₀ hs₁, fractionalDirichletForm_def]
  rw [hlhs, PaperLib.RealFracSobolev.fracDirichletForm_def, MeasureTheory.L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [PaperLib.RealFracSobolev.weightedFourier_ae hs₀.le u,
    PaperLib.RealFracSobolev.weightedFourier_ae hs₀.le v] with ξ hu hv
  rw [hu, hv, Complex.real_smul, Complex.real_smul, RCLike.inner_apply, map_mul,
    Complex.conj_ofReal]
  have hsq : (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) * (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) =
      (((2 * Real.pi * ‖ξ‖) ^ (2 * s) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add' (by positivity) (by linarith : s + s ≠ 0),
      show s + s = 2 * s by ring]
  calc (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) * v.fourierLp ξ *
        ((((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) * starRingEnd ℂ (u.fourierLp ξ))
      = ((((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) * (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ)) *
          starRingEnd ℂ (u.fourierLp ξ) * v.fourierLp ξ := by ring
    _ = (((2 * Real.pi * ‖ξ‖) ^ (2 * s) : ℝ) : ℂ) *
          starRingEnd ℂ (u.fourierLp ξ) * v.fourierLp ξ := by rw [hsq]

/-- **Angular-frequency Plancherel identity on `H^s(E)`**:
`(c_{d, s} / 2) * fractionalDirichletForm s u u =`
`(2π)^{-d} ∫ ξ, ‖ξ‖^{2s} ‖𝓕 u((2π)⁻¹ ξ)‖² dξ`. -/
theorem plancherel_fractionalDirichletForm_angular [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (u : PaperLib.RealFracSobolev E s) :
    (fractionalLaplacianConst (Module.finrank ℝ E) s / 2) *
        fractionalDirichletForm s u.toLp u.toLp =
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) *
        ∫ ξ : E, ‖ξ‖ ^ (2 * s) * ‖u.fourierLp ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2 := by
  rw [plancherel_fractionalDirichletForm hs₀ hs₁ u]
  set r : ℝ := 2 * Real.pi
  have hr : 0 < r := by positivity
  set g : E → ℝ := fun η ↦ ‖η‖ ^ (2 * s) * ‖u.fourierLp (r⁻¹ • η)‖ ^ 2
  have hcomp : (fun ξ : E ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * s) * ‖u.fourierLp ξ‖ ^ 2) =
      fun ξ : E ↦ g (r • ξ) := by
    ext ξ
    dsimp only [g]
    rw [norm_smul, Real.norm_of_nonneg hr.le, inv_smul_smul₀ hr.ne']
  rw [hcomp, Measure.integral_comp_smul_of_nonneg volume g r (hR := hr.le), smul_eq_mul,
    ← Real.rpow_natCast r (Module.finrank ℝ E), ← Real.rpow_neg hr.le]

private theorem lintegral_dirichlet_eq_gagliardoEnergy {s : ℝ} {u : E → ℝ}
    (hu : AEMeasurable u volume) :
    ∫⁻ p : E × E, ENNReal.ofReal ((u p.1 - u p.2) * (u p.1 - u p.2) /
        ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) ∂((volume : Measure E).prod volume) =
      TauCeti.gagliardoEnergy 2 s Set.univ u := by
  have h1 : ∀ᵐ p : E × E ∂((volume : Measure E).prod volume), u p.1 = hu.mk u p.1 :=
    Measure.quasiMeasurePreserving_fst.ae hu.ae_eq_mk
  have h2 : ∀ᵐ p : E × E ∂((volume : Measure E).prod volume), u p.2 = hu.mk u p.2 :=
    Measure.quasiMeasurePreserving_snd.ae hu.ae_eq_mk
  have hu_res : u =ᵐ[volume.restrict univ] hu.mk u := by
    rw [Measure.restrict_univ]; exact hu.ae_eq_mk
  rw [show (∫⁻ p : E × E, ENNReal.ofReal ((u p.1 - u p.2) * (u p.1 - u p.2) /
      ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) ∂((volume : Measure E).prod volume)) =
    ∫⁻ p : E × E, ENNReal.ofReal ((hu.mk u p.1 - hu.mk u p.2) * (hu.mk u p.1 - hu.mk u p.2) /
      ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) ∂((volume : Measure E).prod volume) from
      lintegral_congr_ae ((h1.and h2).mono fun p ⟨ha, hb⟩ ↦ by simp only [ha, hb]),
    TauCeti.gagliardoEnergy_congr_ae hu_res]
  generalize hu' : hu.mk u = u'
  have hu'_m : Measurable u' := hu' ▸ hu.measurable_mk
  have hf_m : Measurable (fun p : E × E ↦ ENNReal.ofReal ((u' p.1 - u' p.2) * (u' p.1 - u' p.2) /
      ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))) :=
    ((((hu'_m.comp measurable_fst).sub (hu'_m.comp measurable_snd)).mul
      ((hu'_m.comp measurable_fst).sub (hu'_m.comp measurable_snd))).div
      (((continuous_fst.sub continuous_snd).norm.measurable).pow_const _)).ennreal_ofReal
  rw [lintegral_prod _ hf_m.aemeasurable, TauCeti.gagliardoEnergy_def, Measure.restrict_univ]
  refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
  rcases eq_or_ne x y with rfl | hxy
  · simp [ENNReal.zero_rpow_of_pos two_pos]
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    rw [ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hpos _), ← sq, ← sq_abs,
      ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.rpow_natCast, Nat.cast_ofNat,
      ← Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_rpow_of_pos hpos, ofReal_norm]

/-- **Dirichlet–Gagliardo energy identity**: for any `AEMeasurable u volume`,
`fractionalDirichletForm s u u = gagliardoSeminorm s 2 Set.univ u ^ 2`. -/
theorem fractionalDirichletForm_self_eq_gagliardoSeminorm_sq {s : ℝ} {u : E → ℝ}
    (hu : AEMeasurable u volume) :
    fractionalDirichletForm s u u = gagliardoSeminorm s 2 Set.univ u ^ 2 := by
  have hu_eq := hu.ae_eq_mk
  have hu_res : u =ᵐ[volume.restrict univ] hu.mk u := by rw [Measure.restrict_univ]; exact hu_eq
  rw [fractionalDirichletForm_congr_ae hu_eq hu_eq, gagliardoSeminorm_congr_ae hu_res]
  generalize hu' : hu.mk u = u'
  have hu'_m : Measurable u' := hu' ▸ hu.measurable_mk
  have hf_m : Measurable (fun p : E × E ↦ (u' p.1 - u' p.2) * (u' p.1 - u' p.2) /
      ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) :=
    (((hu'_m.comp measurable_fst).sub (hu'_m.comp measurable_snd)).mul
      ((hu'_m.comp measurable_fst).sub (hu'_m.comp measurable_snd))).div
      (((continuous_fst.sub continuous_snd).norm.measurable).pow_const _)
  rw [fractionalDirichletForm_def,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun p ↦
      div_nonneg (mul_self_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
      hf_m.aestronglyMeasurable,
    lintegral_dirichlet_eq_gagliardoEnergy hu'_m.aemeasurable, gagliardoSeminorm_def,
    ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, Nat.cast_ofNat,
    eGagliardoSeminorm_rpow_eq_gagliardoEnergy s two_ne_zero]

/-- On `WspSpace s 2 Set.univ`, the diagonal fractional Dirichlet form equals the squared
Gagliardo–Slobodeckij seminorm. -/
theorem fractionalDirichletForm_wspSpace_self {s : ℝ} (u : WspSpace s 2 (Set.univ : Set E)) :
    fractionalDirichletForm s u.toLp u.toLp = gagliardoSeminorm s 2 Set.univ u.toLp ^ 2 :=
  fractionalDirichletForm_self_eq_gagliardoSeminorm_sq <| by
    simpa [Measure.restrict_univ] using (Lp.aestronglyMeasurable u.toLp).aemeasurable

/-- Every `u : PaperLib.RealFracSobolev E s` (`0 < s < 1`, `[Nontrivial E]`) belongs to
`MemWsp s 2 Set.univ`. -/
theorem memWsp_of_realFracSobolev [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (u : PaperLib.RealFracSobolev E s) : MemWsp s 2 (Set.univ : Set E) u.toLp := by
  rw [memWsp_iff, Measure.restrict_univ, ENNReal.ofReal_ofNat]
  refine ⟨Lp.memLp u.toLp, (eGagliardoSeminorm_ne_top_iff_gagliardoEnergy_ne_top s two_pos _ _).mpr
    ?_⟩
  rw [← lintegral_dirichlet_eq_gagliardoEnergy (Lp.aestronglyMeasurable u.toLp).aemeasurable]
  have hfin := (PaperLib.FractionalSobolev.integrable_gagliardo_sq hs₀ hs₁ u).hasFiniteIntegral
  rw [HasFiniteIntegral] at hfin
  refine (lt_of_eq_of_lt (lintegral_congr fun p ↦ ?_) hfin).ne
  rw [Real.eNorm_eq_ofReal (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)), sq]

/-- **Unitary Plancherel identity for `gagliardoSeminorm` on `H^s(E)`**:
`(c_{d, s} / 2) * gagliardoSeminorm s 2 Set.univ u ^ 2 = ∫ ξ, (2 π ‖ξ‖)^{2s} ‖𝓕 u(ξ)‖² dξ`. -/
theorem plancherel_gagliardoSeminorm_sq [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (u : PaperLib.RealFracSobolev E s) :
    (fractionalLaplacianConst (Module.finrank ℝ E) s / 2) *
        gagliardoSeminorm s 2 Set.univ u.toLp ^ 2 =
      ∫ ξ : E, (2 * Real.pi * ‖ξ‖) ^ (2 * s) * ‖u.fourierLp ξ‖ ^ 2 := by
  rw [← fractionalDirichletForm_self_eq_gagliardoSeminorm_sq
    (Lp.aestronglyMeasurable u.toLp).aemeasurable]
  exact plancherel_fractionalDirichletForm hs₀ hs₁ u

private theorem integrable_secondDiff_prod_schwartz [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (φ : 𝓢(E, ℝ)) :
    Integrable (fun p : E × E ↦
      (2 * φ p.1 - φ (p.1 + p.2) - φ (p.1 - p.2)) /
        ‖p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) ((volume : Measure E).prod volume) := by
  set d : ℕ := Module.finrank ℝ E
  set α : ℝ := (d : ℝ) + 2 * s
  set K : E × E → ℝ := fun p ↦ (2 * φ p.1 - φ (p.1 + p.2) - φ (p.1 - p.2)) / ‖p.2‖ ^ α
  have hK_meas : AEStronglyMeasurable K ((volume : Measure E).prod volume) := by
    have hnum : Continuous (fun p : E × E ↦ 2 * φ p.1 - φ (p.1 + p.2) - φ (p.1 - p.2)) :=
      ((continuous_const.mul (φ.continuous.comp continuous_fst)).sub
        (φ.continuous.comp (continuous_fst.add continuous_snd))).sub
        (φ.continuous.comp (continuous_fst.sub continuous_snd))
    exact (hnum.measurable.div
      (continuous_snd.norm.rpow_const
        (fun _ ↦ Or.inr (by positivity))).measurable).aestronglyMeasurable
  -- Part 1: `p.2 ∈ ball 0 1` using Schwartz decay of the second derivative.
  set k : ℕ := d + 1
  set C₀ : ℝ := SchwartzMap.seminorm ℝ 0 2 φ
  set Ck : ℝ := SchwartzMap.seminorm ℝ k 2 φ
  set C : ℝ := 2 ^ k * (C₀ + Ck)
  have hC₀ : 0 ≤ C₀ := apply_nonneg _ _
  have hCk : 0 ≤ Ck := apply_nonneg _ _
  have hC_nn : 0 ≤ C := by positivity
  have hderiv_decay : ∀ z : E, ‖iteratedFDeriv ℝ 2 φ z‖ ≤ C * (1 + ‖z‖) ^ (-(k : ℝ)) := by
    intro z
    have h0 : ‖iteratedFDeriv ℝ 2 φ z‖ ≤ C₀ := by
      simpa [C₀] using SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ φ 2 z
    have hk : ‖z‖ ^ k * ‖iteratedFDeriv ℝ 2 φ z‖ ≤ Ck := by
      simpa [Ck] using SchwartzMap.le_seminorm ℝ k 2 φ z
    have h1z : (1 + ‖z‖) ^ k ≤ 2 ^ k * (1 + ‖z‖ ^ k) := by
      have hmax : 1 + ‖z‖ ≤ 2 * max 1 ‖z‖ := by
        linarith [le_max_left 1 ‖z‖, le_max_right 1 ‖z‖]
      calc (1 + ‖z‖) ^ k
          ≤ (2 * max 1 ‖z‖) ^ k := pow_le_pow_left₀ (by positivity) hmax k
        _ = 2 ^ k * (max 1 ‖z‖) ^ k := mul_pow _ _ _
        _ ≤ 2 ^ k * (1 + ‖z‖ ^ k) := by
            gcongr
            rcases le_total 1 ‖z‖ with hle | hle
            · rw [max_eq_right hle]; linarith
            · rw [max_eq_left hle, one_pow]; linarith [pow_nonneg (norm_nonneg z) k]
    have hpos : 0 < (1 + ‖z‖) ^ k := pow_pos (by positivity) k
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ hpos]
    calc ‖iteratedFDeriv ℝ 2 φ z‖ * (1 + ‖z‖) ^ k
        ≤ ‖iteratedFDeriv ℝ 2 φ z‖ * (2 ^ k * (1 + ‖z‖ ^ k)) :=
          mul_le_mul_of_nonneg_left h1z (norm_nonneg _)
      _ = 2 ^ k * (‖iteratedFDeriv ℝ 2 φ z‖ + ‖z‖ ^ k * ‖iteratedFDeriv ℝ 2 φ z‖) := by ring
      _ ≤ 2 ^ k * (C₀ + Ck) := by gcongr
  have hinner : IntegrableOn K (univ ×ˢ ball (0 : E) 1) ((volume : Measure E).prod volume) := by
    have hdom_x : Integrable (fun x : E ↦ (2 ^ k * C) * (1 + ‖x‖) ^ (-(k : ℝ))) volume :=
      (integrable_one_add_norm (μ := (volume : Measure E)) (r := (k : ℝ))
        (by dsimp only [d, k]; push_cast; linarith)).const_mul (2 ^ k * C)
    have hdom_h : IntegrableOn (fun h : E ↦ ‖h‖ ^ (-(α - 2))) (ball (0 : E) 1) volume :=
      TauCeti.integrableOn_norm_rpow_ball (E := E) (mu := volume) (R := 1)
        (by dsimp only [α]; linarith)
    have hdom : IntegrableOn (fun p : E × E ↦
        ((2 ^ k * C) * (1 + ‖p.1‖) ^ (-(k : ℝ))) * ‖p.2‖ ^ (-(α - 2)))
        (univ ×ˢ ball (0 : E) 1) ((volume : Measure E).prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]
      exact hdom_x.mul_prod hdom_h
    refine hdom.mono' hK_meas.restrict ?_
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod isOpen_ball.measurableSet)] with p hp
    have hp2 : ‖p.2‖ < 1 := by simpa [mem_ball, dist_zero_right] using hp.2
    by_cases h0 : p.2 = 0
    · simp only [K, h0, add_zero, sub_zero, norm_zero,
        Real.zero_rpow (by positivity : α ≠ 0), div_zero, norm_zero]
      positivity
    · have hnp : 0 < ‖p.2‖ := norm_pos_iff.mpr h0
      have hbd_ball : ∀ z ∈ closedBall p.1 1,
          ‖iteratedFDeriv ℝ 2 φ z‖ ≤ (2 ^ k * C) * (1 + ‖p.1‖) ^ (-(k : ℝ)) := fun z hz ↦ by
        have hzx : ‖z - p.1‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hz
        have h1x : 1 + ‖p.1‖ ≤ 2 * (1 + ‖z‖) := by
          have htri : ‖p.1‖ ≤ ‖z‖ + ‖z - p.1‖ := by
            have := norm_sub_le z (z - p.1)
            simpa [sub_sub_cancel] using this
          linarith [norm_nonneg z]
        have hpow_le : (1 + ‖z‖) ^ (-(k : ℝ)) ≤ 2 ^ k * (1 + ‖p.1‖) ^ (-(k : ℝ)) := by
          have h1 : (2 * (1 + ‖z‖)) ^ (-(k : ℝ)) ≤ (1 + ‖p.1‖) ^ (-(k : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h1x (neg_nonpos.mpr (Nat.cast_nonneg k))
          rw [Real.mul_rpow zero_le_two (by positivity), Real.rpow_neg zero_le_two,
            Real.rpow_natCast] at h1
          calc (1 + ‖z‖) ^ (-(k : ℝ))
              = 2 ^ k * ((2 ^ k)⁻¹ * (1 + ‖z‖) ^ (-(k : ℝ))) := by
                rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
            _ ≤ 2 ^ k * (1 + ‖p.1‖) ^ (-(k : ℝ)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
        calc ‖iteratedFDeriv ℝ 2 φ z‖
            ≤ C * (1 + ‖z‖) ^ (-(k : ℝ)) := hderiv_decay z
          _ ≤ C * (2 ^ k * (1 + ‖p.1‖) ^ (-(k : ℝ))) :=
              mul_le_mul_of_nonneg_left hpow_le hC_nn
          _ = (2 ^ k * C) * (1 + ‖p.1‖) ^ (-(k : ℝ)) := by ring
      have hsec := abs_secondDiff_le_of_norm_iteratedFDeriv_two_le_ball (φ.smooth 2)
        p.1 hbd_ball hp2.le
      rw [Real.norm_eq_abs]
      dsimp only [K]
      rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hnp α)]
      calc |2 * φ p.1 - φ (p.1 + p.2) - φ (p.1 - p.2)| / ‖p.2‖ ^ α
          ≤ (((2 ^ k * C) * (1 + ‖p.1‖) ^ (-(k : ℝ))) * ‖p.2‖ ^ 2) / ‖p.2‖ ^ α := by gcongr
        _ = ((2 ^ k * C) * (1 + ‖p.1‖) ^ (-(k : ℝ))) * ‖p.2‖ ^ (-(α - 2)) := by
            rw [mul_div_assoc, ← Real.rpow_natCast ‖p.2‖ 2, ← Real.rpow_sub hnp]
            congr 2; push_cast; ring
  -- Part 2: `p.2 ∈ (closedBall 0 1)ᶜ` using Tonelli and `φ ∈ L¹(E)`.
  have houter : IntegrableOn K (univ ×ˢ (closedBall (0 : E) 1)ᶜ)
      ((volume : Measure E).prod volume) := by
    have hker_int : IntegrableOn (fun h : E ↦ ‖h‖ ^ (-α)) (closedBall (0 : E) 1)ᶜ volume :=
      (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := E) (mu := volume)
        (R := 1) one_pos).mpr (by dsimp only [α]; linarith)
    have hmeas_res : AEStronglyMeasurable K
        (((volume : Measure E).prod volume).restrict (univ ×ˢ (closedBall (0 : E) 1)ᶜ)) :=
      hK_meas.restrict
    have hfin : HasFiniteIntegral K
        (((volume : Measure E).prod volume).restrict (univ ×ˢ (closedBall (0 : E) 1)ᶜ)) := by
      rw [HasFiniteIntegral, ← Measure.prod_restrict, Measure.restrict_univ,
        lintegral_prod_symm]
      swap
      · exact hK_meas.eNorm.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
      have hbd_inner : ∀ h : E, h ∈ (closedBall (0 : E) 1)ᶜ →
          (∫⁻ x : E, ‖K (x, h)‖ₑ) ≤
            ENNReal.ofReal (4 * ‖h‖ ^ (-α)) * ∫⁻ x : E, ‖φ x‖ₑ := fun h hh ↦ by
        have h1 : 1 < ‖h‖ := by simpa [mem_closedBall, dist_zero_right] using hh
        have hnp : 0 < ‖h‖ := zero_lt_one.trans h1
        have hpt : ∀ x : E, ‖K (x, h)‖ₑ ≤
            ENNReal.ofReal (‖h‖ ^ (-α)) * (2 * ‖φ x‖ₑ + ‖φ (x + h)‖ₑ + ‖φ (x - h)‖ₑ) := fun x ↦ by
          have habs : |K (x, h)| ≤
              ‖h‖ ^ (-α) * (2 * |φ x| + |φ (x + h)| + |φ (x - h)|) := by
            dsimp only [K]
            rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hnp α), div_eq_mul_inv,
              ← Real.rpow_neg hnp.le, mul_comm]
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hnp.le _)
            have h2x : |2 * φ x| = 2 * |φ x| := by rw [abs_mul, abs_of_pos zero_lt_two]
            linarith [abs_sub (2 * φ x - φ (x + h)) (φ (x - h)), abs_sub (2 * φ x) (φ (x + h))]
          calc ‖K (x, h)‖ₑ = ENNReal.ofReal |K (x, h)| := by
                rw [← ofReal_norm, Real.norm_eq_abs]
            _ ≤ ENNReal.ofReal (‖h‖ ^ (-α) * (2 * |φ x| + |φ (x + h)| + |φ (x - h)|)) :=
                ENNReal.ofReal_le_ofReal habs
            _ = ENNReal.ofReal (‖h‖ ^ (-α)) * (2 * ‖φ x‖ₑ + ‖φ (x + h)‖ₑ + ‖φ (x - h)‖ₑ) := by
                rw [ENNReal.ofReal_mul (Real.rpow_nonneg hnp.le _),
                  ENNReal.ofReal_add (by positivity) (abs_nonneg _),
                  ENNReal.ofReal_add (by positivity) (abs_nonneg _),
                  ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
                simp only [← ofReal_norm, Real.norm_eq_abs]
        have hφ_m : Measurable (fun x : E ↦ ‖φ x‖ₑ) := φ.continuous.measurable.eNorm
        have hφ_m2 : Measurable (fun x : E ↦ 2 * ‖φ x‖ₑ) := hφ_m.const_mul 2
        have hφ_mp : Measurable (fun x : E ↦ ‖φ (x + h)‖ₑ) :=
          (φ.continuous.comp (continuous_id.add continuous_const)).measurable.eNorm
        have hφ_m12 : Measurable (fun x : E ↦ 2 * ‖φ x‖ₑ + ‖φ (x + h)‖ₑ) := hφ_m2.add hφ_mp
        have hφ_mm : Measurable (fun x : E ↦ ‖φ (x - h)‖ₑ) :=
          (φ.continuous.comp (continuous_id.sub continuous_const)).measurable.eNorm
        calc (∫⁻ x : E, ‖K (x, h)‖ₑ)
            ≤ ∫⁻ x : E, ENNReal.ofReal (‖h‖ ^ (-α)) *
                (2 * ‖φ x‖ₑ + ‖φ (x + h)‖ₑ + ‖φ (x - h)‖ₑ) := lintegral_mono hpt
          _ = ENNReal.ofReal (‖h‖ ^ (-α)) *
                ∫⁻ x : E, (2 * ‖φ x‖ₑ + ‖φ (x + h)‖ₑ + ‖φ (x - h)‖ₑ) :=
                lintegral_const_mul _ (hφ_m12.add hφ_mm)
          _ = ENNReal.ofReal (‖h‖ ^ (-α)) * (4 * ∫⁻ x : E, ‖φ x‖ₑ) := by
                congr 1
                rw [lintegral_add_left hφ_m12,
                  lintegral_add_left hφ_m2, lintegral_const_mul _ hφ_m,
                  lintegral_add_right_eq_self (fun x : E ↦ ‖φ x‖ₑ) h,
                  lintegral_sub_right_eq_self (fun x : E ↦ ‖φ x‖ₑ) h]
                ring
          _ = ENNReal.ofReal (4 * ‖h‖ ^ (-α)) * ∫⁻ x : E, ‖φ x‖ₑ := by
                rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring
      calc (∫⁻ h in (closedBall (0 : E) 1)ᶜ, ∫⁻ x : E, ‖K (x, h)‖ₑ)
          ≤ ∫⁻ h in (closedBall (0 : E) 1)ᶜ,
              ENNReal.ofReal (4 * ‖h‖ ^ (-α)) * ∫⁻ x : E, ‖φ x‖ₑ := by
            refine setLIntegral_mono_ae (by fun_prop) ?_
            exact .of_forall fun h hh ↦ hbd_inner h hh
        _ = (∫⁻ h in (closedBall (0 : E) 1)ᶜ, ENNReal.ofReal (4 * ‖h‖ ^ (-α))) *
              ∫⁻ x : E, ‖φ x‖ₑ := lintegral_mul_const _ (by fun_prop)
        _ < ⊤ := by
            refine ENNReal.mul_lt_top ?_ (φ.integrable (μ := volume)).2
            have h4ker : IntegrableOn (fun h : E ↦ 4 * ‖h‖ ^ (-α))
                (closedBall (0 : E) 1)ᶜ volume := hker_int.const_mul 4
            have hfin4 := h4ker.2
            rw [HasFiniteIntegral] at hfin4
            refine (lintegral_mono fun h ↦ ?_).trans_lt hfin4
            rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    exact ⟨hmeas_res, hfin⟩
  have houter_ball : IntegrableOn K (univ ×ˢ (ball (0 : E) 1)ᶜ)
      ((volume : Measure E).prod volume) := by
    have hae_prod : (univ ×ˢ (ball (0 : E) 1)ᶜ : Set (E × E)) =ᵐ[(volume : Measure E).prod volume]
        (univ ×ˢ (closedBall (0 : E) 1)ᶜ : Set (E × E)) := by
      have h1 : (univ ×ˢ (ball (0 : E) 1)ᶜ : Set (E × E)) =
          Prod.snd ⁻¹' (ball (0 : E) 1)ᶜ := by ext p; simp
      have h2 : (univ ×ˢ (closedBall (0 : E) 1)ᶜ : Set (E × E)) =
          Prod.snd ⁻¹' (closedBall (0 : E) 1)ᶜ := by ext p; simp
      rw [h1, h2]
      exact Measure.quasiMeasurePreserving_snd.preimage_ae_eq ae_eq_compl_ball_compl_closedBall
    exact houter.congr_set_ae hae_prod
  rw [← integrableOn_univ,
    show (univ : Set (E × E)) = (univ ×ˢ ball (0 : E) 1) ∪ (univ ×ˢ (ball (0 : E) 1)ᶜ) by
      rw [← prod_union, union_compl_self, univ_prod_univ]]
  exact hinner.union houter_ball

/-- **Pointwise Fourier-symbol identity for `(-Δ)^s` on Schwartz functions (unitary convention)**:
for `[Nontrivial E]`, `0 < s < 1`, `φ : 𝓢(E, ℝ)`, and `ξ : E`,
`𝓕 ((-Δ)^s φ)(ξ) = (2 π ‖ξ‖)^{2s} 𝓕 φ(ξ)`. -/
theorem fourier_pvFractionalLaplacian_schwartz [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (φ : 𝓢(E, ℝ)) (ξ : E) :
    𝓕 (fun x : E ↦ (pvFractionalLaplacian s φ x : ℂ)) ξ =
      (((2 * Real.pi * ‖ξ‖) ^ (2 * s) : ℝ) : ℂ) * 𝓕 (fun x : E ↦ (φ x : ℂ)) ξ := by
  set d : ℕ := Module.finrank ℝ E
  set α : ℝ := (d : ℝ) + 2 * s
  set c : ℝ := fractionalLaplacianConst d s
  set K : E × E → ℝ := fun p ↦ (2 * φ p.1 - φ (p.1 + p.2) - φ (p.1 - p.2)) / ‖p.2‖ ^ α
  set F : E × E → ℂ := fun p ↦ Real.fourierChar (-(⟪p.1, ξ⟫_ℝ : ℝ)) • (K p : ℂ)
  have hK_int : Integrable K ((volume : Measure E).prod volume) :=
    integrable_secondDiff_prod_schwartz hs₀ hs₁ φ
  have hF_int : Integrable F ((volume : Measure E).prod volume) := by
    have hF_meas : AEStronglyMeasurable F ((volume : Measure E).prod volume) := by
      have hchar : Continuous (fun p : E × E ↦ Real.fourierChar (-(⟪p.1, ξ⟫_ℝ : ℝ))) :=
        Real.continuous_fourierChar.comp
          (continuous_neg.comp (continuous_fst.inner continuous_const))
      exact hchar.aestronglyMeasurable.smul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hK_int.aestronglyMeasurable)
    refine hK_int.norm.mono' hF_meas (.of_forall fun p ↦ ?_)
    dsimp only [F]
    rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real]
  -- Step 1: Rewrite LHS as `((c / 2 : ℝ) : ℂ) * ∫ x, ∫ h, F (x, h)` and swap integrals by Fubini.
  have hlhs_eq : 𝓕 (fun x : E ↦ (pvFractionalLaplacian s φ x : ℂ)) ξ =
      ((c / 2 : ℝ) : ℂ) * ∫ h : E, ∫ x : E, F (x, h) := by
    rw [Real.fourier_eq]
    have hinner_eq : ∀ x : E,
        Real.fourierChar (-(⟪x, ξ⟫_ℝ : ℝ)) • (pvFractionalLaplacian s φ x : ℂ) =
          ((c / 2 : ℝ) : ℂ) * ∫ h : E, F (x, h) := fun x ↦ by
      rw [pvFractionalLaplacian_def, Complex.ofReal_mul, ← integral_complex_ofReal]
      simp only [F, Circle.smul_def, smul_eq_mul, integral_const_mul]
      dsimp only [K, c, d, α]
      ring
    simp_rw [hinner_eq]
    rw [integral_const_mul, MeasureTheory.integral_integral_swap hF_int]
  -- Step 2: Evaluate the inner `x`-integral for every `h : E`.
  have hinner_eval : ∀ h : E, (∫ x : E, F (x, h)) =
      (((2 * (1 - Real.cos (2 * Real.pi * ⟪h, ξ⟫_ℝ)) / ‖h‖ ^ α : ℝ) : ℂ)) *
        𝓕 (fun x : E ↦ (φ x : ℂ)) ξ := fun h ↦ by
    have hterm_int : ∀ a : E,
        Integrable (fun x : E ↦ Real.fourierChar (-(⟪x, ξ⟫_ℝ : ℝ)) • (φ (x + a) : ℂ)) volume := by
      intro a
      have hmeas : AEStronglyMeasurable
          (fun x : E ↦ Real.fourierChar (-(⟪x, ξ⟫_ℝ : ℝ)) • (φ (x + a) : ℂ)) volume :=
        ((Real.continuous_fourierChar.comp
          (continuous_neg.comp (continuous_id.inner continuous_const))).smul
          (Complex.continuous_ofReal.comp (φ.continuous.comp
            (continuous_id.add continuous_const)))).aestronglyMeasurable
      refine (φ.integrable (μ := volume)).norm.comp_add_right a |>.mono' hmeas
        (.of_forall fun x ↦ ?_)
      rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real]
    have hshift : ∀ a : E,
        (∫ x : E, Real.fourierChar (-(⟪x, ξ⟫_ℝ : ℝ)) • (φ (x + a) : ℂ)) =
          (Real.fourierChar (⟪a, ξ⟫_ℝ) : ℂ) * 𝓕 (fun x : E ↦ (φ x : ℂ)) ξ := fun a ↦ by
      rw [Real.fourier_eq, ← integral_const_mul,
        ← integral_add_right_eq_self (fun x : E ↦
          Real.fourierChar (-(⟪x, ξ⟫_ℝ : ℝ)) • (φ (x + a) : ℂ)) (-a)]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [add_assoc, neg_add_cancel, add_zero]
      simp only [Circle.smul_def, smul_eq_mul, ← mul_assoc]
      congr 1
      rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
      congr 2
      rw [inner_add_left, inner_neg_left]; ring
    have hsplit : (fun x : E ↦ F (x, h)) = fun x : E ↦
        ((‖h‖ ^ α : ℝ) : ℂ)⁻¹ *
          ((2 : ℂ) * (Real.fourierChar (-(⟪x, ξ⟫_ℝ : ℝ)) • (φ (x + 0) : ℂ)) -
            Real.fourierChar (-(⟪x, ξ⟫_ℝ : ℝ)) • (φ (x + h) : ℂ) -
            Real.fourierChar (-(⟪x, ξ⟫_ℝ : ℝ)) • (φ (x + (-h)) : ℂ)) := by
      ext x
      simp only [F, K, add_zero, ← sub_eq_add_neg, Circle.smul_def, smul_eq_mul,
        Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    have hsub1 : Integrable (fun x : E ↦
        (2 : ℂ) * (Real.fourierChar (-(⟪x, ξ⟫_ℝ : ℝ)) • (φ (x + 0) : ℂ)) -
          Real.fourierChar (-(⟪x, ξ⟫_ℝ : ℝ)) • (φ (x + h) : ℂ)) volume :=
      ((hterm_int 0).const_mul (2 : ℂ)).sub (hterm_int h)
    rw [hsplit, integral_const_mul,
      integral_sub hsub1 (hterm_int (-h)),
      integral_sub ((hterm_int 0).const_mul (2 : ℂ)) (hterm_int h),
      integral_const_mul, hshift 0, hshift h, hshift (-h)]
    simp only [inner_zero_left, AddChar.map_zero_eq_one, Circle.coe_one, one_mul, inner_neg_left]
    have hcos : (2 : ℂ) - (Real.fourierChar (⟪h, ξ⟫_ℝ) : ℂ) -
        (Real.fourierChar (-⟪h, ξ⟫_ℝ) : ℂ) =
        ((2 * (1 - Real.cos (2 * Real.pi * ⟪h, ξ⟫_ℝ)) : ℝ) : ℂ) := by
      rw [Real.fourierChar_apply, Real.fourierChar_apply]
      simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_neg,
        Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
      have h2 : (2 : ℂ) * ↑Real.pi * -↑⟪h, ξ⟫_ℝ * Complex.I =
          -(2 * ↑Real.pi * ↑⟪h, ξ⟫_ℝ) * Complex.I := by ring
      rw [h2]
      ring
    calc ((‖h‖ ^ α : ℝ) : ℂ)⁻¹ *
          (2 * 𝓕 (fun x ↦ (φ x : ℂ)) ξ -
            ↑(Real.fourierChar ⟪h, ξ⟫_ℝ) * 𝓕 (fun x ↦ (φ x : ℂ)) ξ -
            ↑(Real.fourierChar (-⟪h, ξ⟫_ℝ)) * 𝓕 (fun x ↦ (φ x : ℂ)) ξ)
        = ((‖h‖ ^ α : ℝ) : ℂ)⁻¹ *
            ((2 - ↑(Real.fourierChar ⟪h, ξ⟫_ℝ) - ↑(Real.fourierChar (-⟪h, ξ⟫_ℝ))) *
              𝓕 (fun x ↦ (φ x : ℂ)) ξ) := by ring
      _ = ((‖h‖ ^ α : ℝ) : ℂ)⁻¹ *
            (((2 * (1 - Real.cos (2 * Real.pi * ⟪h, ξ⟫_ℝ)) : ℝ) : ℂ) *
              𝓕 (fun x ↦ (φ x : ℂ)) ξ) := by rw [hcos]
      _ = (((2 * (1 - Real.cos (2 * Real.pi * ⟪h, ξ⟫_ℝ)) / ‖h‖ ^ α : ℝ) : ℂ)) *
            𝓕 (fun x ↦ (φ x : ℂ)) ξ := by
          rw [Complex.ofReal_div]; ring
  -- Step 3: Pull out `𝓕 φ ξ` and evaluate the cosine integral via `cosineGagliardoConst_eq`.
  rw [hlhs_eq]
  simp_rw [hinner_eval]
  rw [integral_mul_const, integral_complex_ofReal, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [inner_zero_right, mul_zero, Real.cos_zero, sub_self, zero_div, integral_zero,
      mul_zero, norm_zero, Real.zero_rpow (by linarith : 2 * s ≠ 0)]
  · set r : ℝ := 2 * Real.pi * ‖ξ‖
    have hr : 0 < r := by positivity
    set e : E := ‖ξ‖⁻¹ • ξ
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg ξ)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]
    have h2pi : ∀ h : E, 2 * Real.pi * ⟪h, ξ⟫_ℝ = ⟪r • h, e⟫_ℝ := fun h ↦ by
      dsimp only [r, e]
      rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        show 2 * Real.pi * ‖ξ‖ * (‖ξ‖⁻¹ * ⟪h, ξ⟫_ℝ) =
          2 * Real.pi * (‖ξ‖ * ‖ξ‖⁻¹) * ⟪h, ξ⟫_ℝ by ring,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hξ), mul_one]
    have hscale : (∫ h : E, 2 * (1 - Real.cos (2 * Real.pi * ⟪h, ξ⟫_ℝ)) / ‖h‖ ^ α) =
        2 * r ^ (2 * s) *
          ∫ y : E, (1 - Real.cos ⟪y, e⟫_ℝ) / ‖y‖ ^ α := by
      set g : E → ℝ := fun y ↦ (1 - Real.cos ⟪y, e⟫_ℝ) / ‖y‖ ^ α
      have hfun : (fun h : E ↦ 2 * (1 - Real.cos (2 * Real.pi * ⟪h, ξ⟫_ℝ)) / ‖h‖ ^ α) =
          fun h : E ↦ (2 * r ^ α) * g (r • h) := by
        ext h
        dsimp only [g]
        rw [h2pi h, norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg h)]
        have hrp : r ^ α ≠ 0 := (Real.rpow_pos_of_pos hr α).ne'
        field_simp [hrp]
      rw [hfun, integral_const_mul, Measure.integral_comp_smul_of_nonneg volume g r (hR := hr.le),
        smul_eq_mul]
      have hpow : r ^ α * (r ^ d)⁻¹ = r ^ (2 * s) := by
        dsimp only [α]
        rw [Real.rpow_add hr, Real.rpow_natCast]
        have hrd : r ^ d ≠ 0 := pow_ne_zero d hr.ne'
        field_simp [hrd]
      calc 2 * r ^ α * ((r ^ d)⁻¹ * ∫ y : E, g y)
          = 2 * (r ^ α * (r ^ d)⁻¹) * ∫ y : E, g y := by ring
        _ = 2 * r ^ (2 * s) * ∫ y : E, g y := by rw [hpow]
    rw [hscale]
    have hcos_eq : (∫ y : E, (1 - Real.cos ⟪y, e⟫_ℝ) / ‖y‖ ^ α) = c⁻¹ := by
      have hc_eq : c = TauCeti.RealFracSobolev.cosineGagliardoConst E s :=
        fractionalLaplacianConst_eq_cosineGagliardoConst hs₀ hs₁
      rw [hc_eq, TauCeti.RealFracSobolev.cosineGagliardoConst_eq he, inv_inv]
    have hc_pos : 0 < c := fractionalLaplacianConst_pos d hs₀ hs₁
    rw [hcos_eq]
    field_simp [hc_pos.ne']

/-- **Pointwise Fourier-symbol identity for `(-Δ)^s` on Schwartz functions (angular-frequency
convention)**: for `[Nontrivial E]`, `0 < s < 1`, `φ : 𝓢(E, ℝ)`, and `ξ : E`,
`∫ x, exp(-i ⟪x, ξ⟫) (-Δ)^s φ(x) dx = ‖ξ‖^{2s} ∫ x, exp(-i ⟪x, ξ⟫) φ(x) dx`. -/
theorem angularFourier_pvFractionalLaplacian_schwartz [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (φ : 𝓢(E, ℝ)) (ξ : E) :
    (∫ x : E, Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * (pvFractionalLaplacian s φ x : ℂ)) =
      ((‖ξ‖ ^ (2 * s) : ℝ) : ℂ) *
        ∫ x : E, Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * (φ x : ℂ) := by
  have hchar : ∀ x : E,
      (Real.fourierChar (-(⟪x, (2 * Real.pi)⁻¹ • ξ⟫_ℝ : ℝ)) : ℂ) =
        Complex.exp (-Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) := fun x ↦ by
    rw [Real.fourierChar_apply, inner_smul_right]
    congr 1
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
      exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    push_cast
    field_simp [hpi]
  have h := fourier_pvFractionalLaplacian_schwartz hs₀ hs₁ φ ((2 * Real.pi)⁻¹ • ξ)
  rw [Real.fourier_eq, Real.fourier_eq] at h
  simp only [Circle.smul_def, smul_eq_mul, hchar] at h
  have hnorm : 2 * Real.pi * ‖(2 * Real.pi)⁻¹ • ξ‖ = ‖ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
  rwa [hnorm] at h

end FourierAndPlancherel

/-! ### Section 6: Non-Vacuity Witnesses -/

section NonVacuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The standard real Gaussian `x ↦ exp(-‖x‖²)` as a real-valued Schwartz function `𝓢(E, ℝ)`. -/
def gaussianSchwartz : 𝓢(E, ℝ) :=
  SchwartzMap.postcompCLM Complex.reCLM
    (SchwartzMap.gaussian (V := E) (b := (1 : ℂ)) (by norm_num))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise evaluation of `gaussianSchwartz`: `gaussianSchwartz x = exp(-‖x‖²)`. -/
@[simp]
theorem gaussianSchwartz_apply (x : E) :
    (gaussianSchwartz (E := E)) x = Real.exp (-‖x‖ ^ 2) := by
  change ((SchwartzMap.gaussian (V := E) (b := (1 : ℂ)) (by norm_num)) x).re = _
  rw [SchwartzMap.gaussian_apply]
  have h : -(1 : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h, ← Complex.ofReal_exp, Complex.ofReal_re]

/-- Non-vacuity witness for `pvFractionalLaplacian`: at the origin, the Gaussian satisfies
`0 < (-Δ)^s (exp(-‖·‖²))(0)` whenever `[Nontrivial E]` and `0 < s < 1`. -/
theorem pvFractionalLaplacian_gaussianSchwartz_zero_pos [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    0 < pvFractionalLaplacian s (gaussianSchwartz (E := E)) 0 := by
  have hmax : ∀ y : E, (gaussianSchwartz (E := E)) y ≤ (gaussianSchwartz (E := E)) 0 := fun y ↦ by
    simp only [gaussianSchwartz_apply, norm_zero, sq, mul_zero, neg_zero, Real.exp_zero,
      Real.exp_le_one_iff]
    nlinarith [norm_nonneg y]
  have hnn := pvFractionalLaplacian_nonneg_of_isMax hs₀ hs₁ hmax
  refine lt_of_le_of_ne hnn (fun hzero ↦ ?_)
  have hconst := eq_const_of_pvFractionalLaplacian_eq_zero_of_isMax_continuous hs₀ hs₁
    (gaussianSchwartz (E := E)).continuous
    (integrable_secondDiff_schwartz hs₀ hs₁ gaussianSchwartz 0) hmax hzero.symm
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  have heq := hconst y
  simp only [gaussianSchwartz_apply, norm_zero, zero_pow two_ne_zero, neg_zero, Real.exp_zero,
    Real.exp_eq_one_iff] at heq
  have hpos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
  linarith

/-- Non-vacuity witness for `fractionalDirichletForm`: the Gaussian has strictly positive
fractional Dirichlet energy `0 < fractionalDirichletForm s φ φ` whenever `[Nontrivial E]` and
`0 < s < 1`. -/
theorem fractionalDirichletForm_gaussianSchwartz_pos [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    0 < fractionalDirichletForm s (gaussianSchwartz (E := E)) (gaussianSchwartz (E := E)) := by
  have hnn := fractionalDirichletForm_self_nonneg s (gaussianSchwartz (E := E))
  refine lt_of_le_of_ne hnn (fun hzero ↦ ?_)
  set φ : 𝓢(E, ℝ) := gaussianSchwartz (E := E)
  set u : PaperLib.RealFracSobolev E s := TauCeti.RealFracSobolev.ofSchwartz φ
  have hform0 : fractionalDirichletForm s u.toLp u.toLp = 0 := by
    rw [fractionalDirichletForm_congr_ae (TauCeti.RealFracSobolev.ofSchwartz_toLp_ae φ)
      (TauCeti.RealFracSobolev.ofSchwartz_toLp_ae φ)]; exact hzero.symm
  have hwf0 : u.weightedFourier = 0 := by
    have hsemi0 : u.fracSeminormSq = 0 := by
      rw [TauCeti.RealFracSobolev.fracSeminormSq_eq_cosineGagliardoConst_mul_integral hs₀ hs₁ u,
        ← fractionalLaplacianConst_eq_cosineGagliardoConst hs₀ hs₁,
        show (∫ p : E × E, (u.toLp p.1 - u.toLp p.2) ^ 2 /
          ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) ∂((volume : Measure E).prod volume)) =
          fractionalDirichletForm s u.toLp u.toLp from
            integral_congr_ae (.of_forall fun p ↦ by simp only [sq]), hform0, mul_zero]
    rw [PaperLib.RealFracSobolev.fracSeminormSq_eq_norm_sq] at hsemi0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsemi0)
  have hf_zero : u.fourierLp = 0 := Lp.ext <| by
    filter_upwards [PaperLib.RealFracSobolev.weightedFourier_ae hs₀.le u,
      Lp.coeFn_zero ℂ 2 (volume : Measure E),
      compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with ξ h1 h2 hne
    rw [hwf0] at h1; rw [h2, Pi.zero_apply]
    exact (smul_eq_zero.mp (by simpa [h2] using h1.symm)).resolve_left
      (Real.rpow_pos_of_pos (by positivity [norm_pos_iff.mpr hne]) s).ne'
  have htoLp0 : u.toLp = 0 := norm_eq_zero.mp <| by
    rw [← PaperLib.RealFracSobolev.norm_fourierLp, hf_zero, norm_zero]
  have hφ_ae : (φ : E → ℝ) =ᵐ[volume] (0 : E → ℝ) := by
    filter_upwards [TauCeti.RealFracSobolev.ofSchwartz_toLp_ae (s := s) φ,
      Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hx h0; rw [← hx, htoLp0, h0]
  have hφ_eq := congrFun ((φ.continuous.ae_eq_iff_eq (μ := volume) continuous_const).mp hφ_ae) 0
  simp only [φ, gaussianSchwartz_apply, norm_zero, zero_pow two_ne_zero, neg_zero,
    Real.exp_zero] at hφ_eq
  exact one_ne_zero hφ_eq

end NonVacuity

end FractionalSobolev
