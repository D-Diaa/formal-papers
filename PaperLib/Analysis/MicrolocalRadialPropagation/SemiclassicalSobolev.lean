module

public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.Jacobian
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Distribution.TemperateGrowth
public import TauCeti.Analysis.Fourier.ChangeOfVariables

import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic

/-!
# Semiclassical Sobolev Norms and Three-Lines Interpolation on $\mathbb{R}^d$

Weighted Fourier $L^2$ Sobolev spaces on $\mathcal{S}(\mathbb{R}^d; \mathbb{C})$ and Hadamard
three-lines interpolation supporting Vasy's semiclassical boundary $\mathrm{b}$-calculus theorem.

## Main declarations

- `Microlocal.SemiclassicalAnalysis.jWeight`, `semiclassicalSobolevLp`, `sobolevLp`,
  `dilateSchwartz`, `norm_semiclassicalSobolevLp_eq_dilate`: semiclassical Japanese-bracket
  Sobolev $L^2$ norms, unitary dilation, and exact isometry.
- `Microlocal.SemiclassicalAnalysis.coordDerivOp`, `listCoordDerivOp`, `norm_sobolevLp_nat_le`:
  coordinate derivatives on Schwartz space and the integer Sobolev norm bound.
- `Microlocal.SemiclassicalAnalysis.mulBoundedLp`, `sobolev_interpolation_of_int`: bounded
  $L^2$ multipliers and Hadamard three-lines interpolation on $[k, k + 1]$.
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Finset ContinuousLinearMap Metric Set Filter
open scoped SchwartzMap RealInnerProductSpace ENNReal NNReal ContDiff Topology LineDeriv

namespace Microlocal

namespace SemiclassicalAnalysis

/-! ### Section 1: Weighted Sobolev $L^2$ Norms and Unitary Dilation -/

section SobolevDilation

variable {d : ℕ}

/-- Smooth real Japanese-bracket weight `(1 + ‖c • ζ‖ ^ 2) ^ (s / 2)` as a complex function. -/
@[expose] def jWeight (c s : ℝ) (ζ : TauCeti.CoordinateSpace d) : ℂ :=
  (((1 + ‖c • ζ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)

/-- Definitional unfolding of `jWeight c s ζ`. -/
lemma jWeight_def (c s : ℝ) (ζ : TauCeti.CoordinateSpace d) :
    jWeight c s ζ = (((1 + ‖c • ζ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) := rfl

/-- At order zero, `jWeight c 0 ζ` equals `1`. -/
@[simp] lemma jWeight_zero (c : ℝ) (ζ : TauCeti.CoordinateSpace d) :
    jWeight c 0 ζ = 1 := by simp [jWeight]

/-- The Japanese-bracket weight `jWeight c s` has temperate growth. -/
lemma hasTemperateGrowth_jWeight (c s : ℝ) :
    (jWeight (d := d) c s).HasTemperateGrowth :=
  Complex.ofRealCLM.hasTemperateGrowth.comp
    (Function.hasTemperateGrowth_one_add_norm_smul_sq_rpow c (s / 2))

/-- Semiclassical weighted Fourier image of a Schwartz function in `L²(ℝᵈ; ℂ)`:
`ζ ↦ (1 + ‖h • ζ‖ ^ 2) ^ (s / 2) * (𝓕 u) ζ`. -/
@[expose] def semiclassicalSobolevLp (h s : ℝ) (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)) :=
  (SchwartzMap.smulLeftCLM ℂ (jWeight h s) (𝓕 u)).toLp 2

/-- Standard (unscaled, `h = 1`) Sobolev weighted Fourier image in `L²(ℝᵈ; ℂ)`. -/
@[expose] def sobolevLp (s : ℝ) (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)) :=
  semiclassicalSobolevLp 1 s u

/-- Squared `L²` norm of `f` equals the integral of `‖f x‖ ^ 2`. -/
lemma l2_norm_sq_eq_integral_norm_sq
    (f : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d))) :
    ‖f‖ ^ 2 =
      ∫ x : TauCeti.CoordinateSpace d, ‖(f : TauCeti.CoordinateSpace d → ℂ) x‖ ^ 2 := by
  have h1 : ‖f‖ ^ 2 = (inner ℂ f f).re := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [h1, L2.inner_def]
  have hint : Integrable (fun x : TauCeti.CoordinateSpace d ↦
      inner ℂ ((f : TauCeti.CoordinateSpace d → ℂ) x)
        ((f : TauCeti.CoordinateSpace d → ℂ) x)) volume := L2.integrable_inner f f
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]; norm_cast

/-- Almost-everywhere formula for `semiclassicalSobolevLp h s u` as `jWeight h s * 𝓕 u`. -/
lemma semiclassicalSobolevLp_coeFn (h s : ℝ) (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    (semiclassicalSobolevLp h s u : TauCeti.CoordinateSpace d → ℂ) =ᵐ[volume]
      fun ζ ↦ jWeight h s ζ * 𝓕 u ζ := by
  unfold semiclassicalSobolevLp
  filter_upwards [(SchwartzMap.smulLeftCLM ℂ (jWeight h s) (𝓕 u)).coeFn_toLp 2] with ζ hζ
  rw [hζ, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_jWeight h s)]; rfl

/-- Almost-everywhere formula for `sobolevLp s u` as `(1 + ‖ζ‖ ^ 2) ^ (s / 2) * 𝓕 u ζ`. -/
lemma sobolevLp_coeFn (s : ℝ) (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    (sobolevLp s u : TauCeti.CoordinateSpace d → ℂ) =ᵐ[volume]
      fun ζ ↦ (((1 + ‖ζ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * 𝓕 u ζ := by
  unfold sobolevLp
  filter_upwards [semiclassicalSobolevLp_coeFn 1 s u] with ζ hζ
  simpa [jWeight] using hζ

/-- Additivity of `semiclassicalSobolevLp h s` in the Schwartz function argument. -/
lemma semiclassicalSobolevLp_add (h s : ℝ) (u v : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    semiclassicalSobolevLp h s (u + v) =
      semiclassicalSobolevLp h s u + semiclassicalSobolevLp h s v := by
  simp only [semiclassicalSobolevLp, ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ),
    FourierTransform.fourier_add, map_add]

/-- Complex homogeneity of `semiclassicalSobolevLp h s` in the Schwartz function argument. -/
lemma semiclassicalSobolevLp_smul (h s : ℝ) (c : ℂ) (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    semiclassicalSobolevLp h s (c • u) = c • semiclassicalSobolevLp h s u := by
  simp only [semiclassicalSobolevLp, ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ),
    FourierTransform.fourier_smul, map_smul]

/-- Additivity of `sobolevLp s` in the Schwartz function argument. -/
lemma sobolevLp_add (s : ℝ) (u v : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    sobolevLp s (u + v) = sobolevLp s u + sobolevLp s v :=
  semiclassicalSobolevLp_add 1 s u v

/-- Complex homogeneity of `sobolevLp s` in the Schwartz function argument. -/
lemma sobolevLp_smul (s : ℝ) (c : ℂ) (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    sobolevLp s (c • u) = c • sobolevLp s u :=
  semiclassicalSobolevLp_smul 1 s c u

/-- At order zero, `sobolevLp 0 u` equals the `L²` class of `𝓕 u`. -/
lemma sobolevLp_zero_eq_fourier (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    sobolevLp 0 u = (𝓕 u).toLp 2 := by
  apply Lp.ext
  filter_upwards [sobolevLp_coeFn 0 u, (𝓕 u).coeFn_toLp 2] with ζ h1 h2; simp [h1, h2]

/-- Plancherel identity: the `H^0` norm `‖sobolevLp 0 u‖` equals the `L²` norm `‖u.toLp 2‖`. -/
lemma norm_sobolevLp_zero (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    ‖sobolevLp 0 u‖ = ‖u.toLp 2‖ := by
  rw [sobolevLp_zero_eq_fourier, SchwartzMap.norm_fourier_toL2_eq]

/-- Monotonicity of `‖semiclassicalSobolevLp h s u‖` in the Sobolev order `s`. -/
lemma norm_semiclassicalSobolevLp_mono {h s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    ‖semiclassicalSobolevLp h s₁ u‖ ≤ ‖semiclassicalSobolevLp h s₂ u‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [semiclassicalSobolevLp_coeFn h s₁ u, semiclassicalSobolevLp_coeFn h s₂ u]
    with ζ h1 h2
  rw [h1, h2, norm_mul, norm_mul]; gcongr
  have h1h : (1 : ℝ) ≤ 1 + ‖h • ζ‖ ^ 2 := by linarith [sq_nonneg ‖h • ζ‖]
  have h0h : (0 : ℝ) ≤ 1 + ‖h • ζ‖ ^ 2 := by linarith
  simp only [jWeight, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h0h _)]
  exact Real.rpow_le_rpow_of_exponent_le h1h (by linarith)

/-- Monotonicity of `‖sobolevLp s u‖` in the Sobolev order `s`. -/
lemma norm_sobolevLp_mono {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    ‖sobolevLp s₁ u‖ ≤ ‖sobolevLp s₂ u‖ :=
  norm_semiclassicalSobolevLp_mono hs u

/-- Expresses `‖sobolevLp s u‖` as the square root of the weighted Fourier `L²` integral. -/
lemma norm_sobolevLp_eq_sqrt_integral (s : ℝ) (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    ‖sobolevLp s u‖ = √(∫ ζ : TauCeti.CoordinateSpace d,
      (1 + ‖ζ‖ ^ 2) ^ s * ‖𝓕 u ζ‖ ^ 2) := by
  have hnorm := l2_norm_sq_eq_integral_norm_sq (sobolevLp s u)
  have heq : (∫ ζ : TauCeti.CoordinateSpace d,
      ‖(sobolevLp s u : TauCeti.CoordinateSpace d → ℂ) ζ‖ ^ 2) =
      ∫ ζ : TauCeti.CoordinateSpace d, (1 + ‖ζ‖ ^ 2) ^ s * ‖𝓕 u ζ‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [sobolevLp_coeFn s u] with ζ hζ
    rw [hζ, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_natCast ((1 + ‖ζ‖ ^ 2) ^ (s / 2)) 2, ← Real.rpow_mul (by positivity)]
    ring_nf
  rw [← Real.sqrt_sq (norm_nonneg _), hnorm, heq]

/-- Unitary dilation `(S_h u)(z) = h^(d/2) * u(h • z)` on Schwartz space. -/
@[expose] def dilateSchwartz (h : ℝ) (hh : 0 < h) :
    𝓢(TauCeti.CoordinateSpace d, ℂ) →L[ℂ] 𝓢(TauCeti.CoordinateSpace d, ℂ) :=
  ((h ^ ((d : ℝ) / 2) : ℝ) : ℂ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 h hh.ne'))

/-- Pointwise evaluation of the unitary dilation `dilateSchwartz h hh u` at `z`. -/
lemma dilateSchwartz_apply (h : ℝ) (hh : 0 < h) (u : 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (z : TauCeti.CoordinateSpace d) :
    dilateSchwartz h hh u z = ((h ^ ((d : ℝ) / 2) : ℝ) : ℂ) * u (h • z) := by
  simp [dilateSchwartz, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]

/-- Fourier transform of the unitary dilation `dilateSchwartz h hh u`. -/
lemma fourier_dilateSchwartz (h : ℝ) (hh : 0 < h) (u : 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (ζ : TauCeti.CoordinateSpace d) :
    𝓕 (dilateSchwartz h hh u) ζ =
      ((h ^ (-((d : ℝ) / 2)) : ℝ) : ℂ) * 𝓕 u (h⁻¹ • ζ) := by
  have hfn : ∀ z, (dilateSchwartz h hh u : TauCeti.CoordinateSpace d → ℂ) z =
      ((h ^ ((d : ℝ) / 2) : ℝ) : ℂ) * u (h • z) := dilateSchwartz_apply h hh u
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  have hpull : (∫ z : TauCeti.CoordinateSpace d,
        𝐞 (-⟪z, ζ⟫) • (dilateSchwartz h hh u : TauCeti.CoordinateSpace d → ℂ) z) =
      ((h ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
        𝓕 (fun z : TauCeti.CoordinateSpace d ↦ u (h • z)) ζ := by
    rw [Real.fourier_eq, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only; rw [hfn z, Circle.smul_def, Circle.smul_def]; ring
  rw [hpull, TauCeti.fourier_comp_smul (u : TauCeti.CoordinateSpace d → ℂ) h ζ,
    ← SchwartzMap.fourier_coe]
  have hfin : Module.finrank ℝ (TauCeti.CoordinateSpace d) = d := finrank_euclideanSpace_fin
  rw [hfin, abs_of_pos (pow_pos hh d), Complex.real_smul, ← mul_assoc]
  congr 1
  rw [← Complex.ofReal_mul, ← Real.rpow_natCast h d, ← Real.rpow_neg hh.le, ← Real.rpow_add hh]
  congr 2; ring

/-- Exact unitary isometry: `‖u‖_{H_h^s} = ‖S_h u‖_{H^s}` for `h > 0` and `s ∈ ℝ`. -/
theorem norm_semiclassicalSobolevLp_eq_dilate (h : ℝ) (hh : 0 < h) (s : ℝ)
    (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    ‖semiclassicalSobolevLp h s u‖ = ‖sobolevLp s (dilateSchwartz h hh u)‖ := by
  have hfin : Module.finrank ℝ (TauCeti.CoordinateSpace d) = d := finrank_euclideanSpace_fin
  have hL : ‖semiclassicalSobolevLp h s u‖ ^ 2 =
      ∫ ζ : TauCeti.CoordinateSpace d, (1 + ‖h • ζ‖ ^ 2) ^ s * ‖𝓕 u ζ‖ ^ 2 := by
    rw [l2_norm_sq_eq_integral_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [semiclassicalSobolevLp_coeFn h s u] with ζ hζ
    rw [hζ, norm_mul, mul_pow, jWeight, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_natCast ((1 + ‖h • ζ‖ ^ 2) ^ (s / 2)) 2,
      ← Real.rpow_mul (by positivity)]
    ring_nf
  have hR : ‖sobolevLp s (dilateSchwartz h hh u)‖ ^ 2 =
      ∫ ζ : TauCeti.CoordinateSpace d,
        (1 + ‖ζ‖ ^ 2) ^ s * ‖𝓕 (dilateSchwartz h hh u) ζ‖ ^ 2 := by
    rw [norm_sobolevLp_eq_sqrt_integral, Real.sq_sqrt]
    exact integral_nonneg fun _ ↦ by positivity
  have hcov : (∫ ζ : TauCeti.CoordinateSpace d,
      (1 + ‖ζ‖ ^ 2) ^ s * ‖𝓕 (dilateSchwartz h hh u) ζ‖ ^ 2) =
      ∫ ζ : TauCeti.CoordinateSpace d, (1 + ‖h • ζ‖ ^ 2) ^ s * ‖𝓕 u ζ‖ ^ 2 := by
    have hpt : ∀ ζ : TauCeti.CoordinateSpace d,
        (1 + ‖ζ‖ ^ 2) ^ s * ‖𝓕 (dilateSchwartz h hh u) ζ‖ ^ 2 =
          (h ^ d)⁻¹ *
            ((1 + ‖h • (h⁻¹ • ζ)‖ ^ 2) ^ s * ‖𝓕 u (h⁻¹ • ζ)‖ ^ 2) := by
      intro ζ
      rw [fourier_dilateSchwartz h hh u ζ, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hh.le _),
        ← Real.rpow_natCast (h ^ (-((d : ℝ) / 2))) 2, ← Real.rpow_mul hh.le,
        show -((d : ℝ) / 2) * (2 : ℕ) = -(d : ℝ) by push_cast; ring,
        Real.rpow_neg hh.le, Real.rpow_natCast, smul_inv_smul₀ hh.ne']
      ring
    simp_rw [hpt]
    rw [integral_const_mul, Measure.integral_comp_inv_smul volume
      (fun η : TauCeti.CoordinateSpace d ↦ (1 + ‖h • η‖ ^ 2) ^ s * ‖𝓕 u η‖ ^ 2),
      hfin, abs_of_pos (pow_pos hh d), smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (pow_pos hh d).ne', one_mul]
  rw [← Real.sqrt_sq (norm_nonneg (semiclassicalSobolevLp h s u)),
    ← Real.sqrt_sq (norm_nonneg (sobolevLp s (dilateSchwartz h hh u))), hL, hR, hcov]

/-- Coordinate derivative `∂_{e_j}` on Schwartz space. -/
@[expose] def coordDerivOp (j : Fin d) :
    𝓢(TauCeti.CoordinateSpace d, ℂ) →L[ℂ] 𝓢(TauCeti.CoordinateSpace d, ℂ) :=
  LineDeriv.lineDerivOpCLM ℂ (𝓢(TauCeti.CoordinateSpace d, ℂ))
    (EuclideanSpace.single j (1 : ℝ))

/-- Pointwise evaluation of `coordDerivOp j u` as `TauCeti.coordinateDeriv [j] u`. -/
lemma coordDerivOp_apply (j : Fin d) (u : 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (x : TauCeti.CoordinateSpace d) :
    coordDerivOp j u x = TauCeti.coordinateDeriv [j] (u : TauCeti.CoordinateSpace d → ℂ) x := by
  simp [coordDerivOp, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]

/-- Fourier multiplier formula `𝓕 (coordDerivOp j u) ζ = 2π i ζ_j (𝓕 u) ζ`. -/
lemma fourier_coordDerivOp (j : Fin d) (u : 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (ζ : TauCeti.CoordinateSpace d) :
    𝓕 (coordDerivOp j u) ζ = (2 * π * Complex.I * (ζ j : ℂ)) * 𝓕 u ζ := by
  have h := congrFun (congrArg DFunLike.coe
    (SchwartzMap.fourier_lineDerivOp_eq u (EuclideanSpace.single j (1 : ℝ)))) ζ
  have hg : (fun x : TauCeti.CoordinateSpace d ↦
      ⟪x, EuclideanSpace.single j (1 : ℝ)⟫).HasTemperateGrowth := by fun_prop
  change (𝓕 (∂_{EuclideanSpace.single j (1 : ℝ)} u)) ζ = _
  rw [h, smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg]
  simp only [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial,
    Complex.real_smul, smul_eq_mul]
  ring

/-- `coordDerivOp j` maps `H^s` into `H^{s - 1}` with operator bound `2 * π`. -/
lemma norm_sobolevLp_coordDerivOp_le (j : Fin d) (s : ℝ)
    (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    ‖sobolevLp (s - 1) (coordDerivOp j u)‖ ≤ (2 * π) * ‖sobolevLp s u‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul (c := 2 * π) ?_
  filter_upwards [sobolevLp_coeFn (s - 1) (coordDerivOp j u), sobolevLp_coeFn s u] with ζ h1 h2
  have h0ζ : (0 : ℝ) ≤ 1 + ‖ζ‖ ^ 2 := by positivity
  have h2C : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h1, h2, fourier_coordDerivOp]
  simp only [norm_mul, h2C, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_of_nonneg (Real.rpow_nonneg h0ζ _), Real.norm_of_nonneg Real.pi_pos.le,
    Real.norm_eq_abs]
  have hζ : |ζ j| ≤ (1 + ‖ζ‖ ^ 2) ^ ((1 : ℝ) / 2) := by
    have h1j : |ζ j| ≤ ‖ζ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ζ j
    have hsq : |ζ j| ^ 2 ≤ 1 + ‖ζ‖ ^ 2 := by nlinarith [abs_nonneg (ζ j), h1j]
    have hsqrt : |ζ j| ≤ √(1 + ‖ζ‖ ^ 2) := by
      rw [← Real.sqrt_sq (abs_nonneg _)]; exact Real.sqrt_le_sqrt hsq
    simpa [Real.sqrt_eq_rpow] using hsqrt
  have hpow : (1 + ‖ζ‖ ^ 2) ^ ((s - 1) / 2) * (1 + ‖ζ‖ ^ 2) ^ ((1 : ℝ) / 2) =
      (1 + ‖ζ‖ ^ 2) ^ (s / 2) := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
  calc (1 + ‖ζ‖ ^ 2) ^ ((s - 1) / 2) * (2 * π * |ζ j| * ‖𝓕 u ζ‖)
      = 2 * π * ((1 + ‖ζ‖ ^ 2) ^ ((s - 1) / 2) * |ζ j|) * ‖𝓕 u ζ‖ := by ring
    _ ≤ 2 * π * ((1 + ‖ζ‖ ^ 2) ^ ((s - 1) / 2) *
          (1 + ‖ζ‖ ^ 2) ^ ((1 : ℝ) / 2)) * ‖𝓕 u ζ‖ := by gcongr
    _ = 2 * π * ((1 + ‖ζ‖ ^ 2) ^ (s / 2) * ‖𝓕 u ζ‖) := by rw [hpow]; ring

/-- Iterated coordinate derivative along a list of coordinate indices. -/
@[expose] def listCoordDerivOp : List (Fin d) →
    𝓢(TauCeti.CoordinateSpace d, ℂ) →L[ℂ] 𝓢(TauCeti.CoordinateSpace d, ℂ)
  | [] => ContinuousLinearMap.id ℂ _
  | j :: js => (coordDerivOp j).comp (listCoordDerivOp js)

/-- Pointwise evaluation of `listCoordDerivOp α u` as `TauCeti.coordinateDeriv α u`. -/
lemma listCoordDerivOp_apply (α : List (Fin d)) (u : 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (x : TauCeti.CoordinateSpace d) :
    listCoordDerivOp α u x =
      TauCeti.coordinateDeriv α (u : TauCeti.CoordinateSpace d → ℂ) x := by
  induction α generalizing x with
  | nil => simp [listCoordDerivOp, TauCeti.coordinateDeriv_nil]
  | cons j js ih =>
    simp only [listCoordDerivOp, ContinuousLinearMap.comp_apply, coordDerivOp_apply,
      TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
    have hfun : (listCoordDerivOp js u : TauCeti.CoordinateSpace d → ℂ) =
        TauCeti.coordinateDeriv js (u : TauCeti.CoordinateSpace d → ℂ) := funext ih
    rw [hfun]

/-- Fourier multiplier formula for the iterated coordinate derivative `listCoordDerivOp α`. -/
lemma fourier_listCoordDerivOp (α : List (Fin d)) (u : 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (ζ : TauCeti.CoordinateSpace d) :
    𝓕 (listCoordDerivOp α u) ζ =
      (α.map fun j ↦ (2 * π * Complex.I * (ζ j : ℂ))).prod * 𝓕 u ζ := by
  induction α with
  | nil => simp [listCoordDerivOp]
  | cons j js ih =>
    simp only [listCoordDerivOp, ContinuousLinearMap.comp_apply, List.map_cons, List.prod_cons,
      fourier_coordDerivOp, ih]
    ring

/-- `L²` norm bound for `listCoordDerivOp α u` in terms of `‖sobolevLp α.length u‖`. -/
lemma norm_listCoordDerivOp_L2_le (α : List (Fin d)) (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    ‖(listCoordDerivOp α u).toLp 2‖ ≤
      (2 * π) ^ α.length * ‖sobolevLp (α.length : ℝ) u‖ := by
  have hall : ∀ (β : List (Fin d)) (s : ℝ),
      ‖sobolevLp s (listCoordDerivOp β u)‖ ≤
        (2 * π) ^ β.length * ‖sobolevLp (s + β.length) u‖ := by
    intro β
    induction β with
    | nil => intro s; simp [listCoordDerivOp]
    | cons i is ih =>
      intro s
      have h1 := norm_sobolevLp_coordDerivOp_le i (s + 1) (listCoordDerivOp is u)
      have h2 := ih (s + 1)
      rw [show s + 1 - 1 = s by ring] at h1
      calc ‖sobolevLp s (listCoordDerivOp (i :: is) u)‖
          ≤ (2 * π) * ‖sobolevLp (s + 1) (listCoordDerivOp is u)‖ := h1
        _ ≤ (2 * π) * ((2 * π) ^ is.length * ‖sobolevLp (s + 1 + is.length) u‖) :=
            mul_le_mul_of_nonneg_left h2 two_pi_pos.le
        _ = (2 * π) ^ (i :: is).length * ‖sobolevLp (s + ((i :: is).length : ℝ)) u‖ := by
            simp only [List.length_cons, Nat.cast_succ, pow_succ', add_assoc, add_comm (1 : ℝ)]
            ring_nf
  rw [← norm_sobolevLp_zero]; simpa [zero_add] using hall α 0

private lemma sobolev_poly_pointwise_le (r : ℕ) (ζ : TauCeti.CoordinateSpace d) :
    (1 + ‖ζ‖ ^ 2) ^ (r : ℝ) ≤
      ((d + 1 : ℝ) ^ r) *
        (1 + ∑ k ∈ Finset.Icc 1 r, ∑ f : Fin k → Fin d,
          ‖((List.ofFn f).map fun j ↦ (2 * π * Complex.I * (ζ j : ℂ))).prod‖ ^ 2) := by
  have h2pi : (1 : ℝ) ≤ (2 * π) ^ 2 := by nlinarith [two_le_pi]
  have h1 : 1 + ‖ζ‖ ^ 2 ≤ 1 + ∑ j : Fin d, (2 * π * ζ j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [Real.norm_eq_abs, sq_abs, mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) h2pi
  have h2C : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hprod_norm : ∀ (k : ℕ) (f : Fin k → Fin d),
      ‖((List.ofFn f).map fun j ↦ (2 * π * Complex.I * (ζ j : ℂ))).prod‖ ^ 2 =
        ∏ i : Fin k, (2 * π * ζ (f i)) ^ 2 := by
    intro k f
    rw [List.map_ofFn, List.prod_ofFn, norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Function.comp_apply, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      h2C, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, mul_pow, sq_abs]
  have hpow : (1 + ‖ζ‖ ^ 2) ^ (r : ℝ) ≤ (1 + ∑ j : Fin d, (2 * π * ζ j) ^ 2) ^ r := by
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) h1 r
  have hbin : (1 + ∑ j : Fin d, (2 * π * ζ j) ^ 2) ^ r ≤
      2 ^ r * (1 + (∑ j : Fin d, (2 * π * ζ j) ^ 2) ^ r) := by
    set a := ∑ j : Fin d, (2 * π * ζ j) ^ 2
    have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hmax : 1 + a ≤ 2 * max 1 a := by linarith [le_max_left 1 a, le_max_right 1 a]
    calc (1 + a) ^ r ≤ (2 * max 1 a) ^ r := pow_le_pow_left₀ (by positivity) hmax r
      _ = 2 ^ r * (max 1 a) ^ r := mul_pow _ _ _
      _ ≤ 2 ^ r * (1 + a ^ r) := by
          gcongr
          rcases le_total 1 a with h | h
          · rw [max_eq_right h]; linarith [pow_nonneg ha r]
          · rw [max_eq_left h, one_pow]; linarith [pow_nonneg ha r]
  by_cases hr : r = 0
  · subst hr; simp
  · by_cases hd : d = 0
    · subst hd
      have hζ0 : ζ = 0 := Subsingleton.elim _ _
      simp only [hζ0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, Real.one_rpow, Nat.cast_zero, zero_add, one_pow, one_mul]
      have hnn : 0 ≤ ∑ k ∈ Finset.Icc 1 r, ∑ f : Fin k → Fin 0,
          ‖((List.ofFn f).map fun j ↦
            (2 * π * Complex.I * ((0 : TauCeti.CoordinateSpace 0) j : ℂ))).prod‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    · have h2le : (2 : ℝ) ≤ (d + 1 : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.pos_of_ne_zero hd)
      have hr_mem : r ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hr, le_rfl⟩
      have hterm : (∑ j : Fin d, (2 * π * ζ j) ^ 2) ^ r ≤
          ∑ k ∈ Finset.Icc 1 r, ∑ f : Fin k → Fin d,
            ‖((List.ofFn f).map fun j ↦ (2 * π * Complex.I * (ζ j : ℂ))).prod‖ ^ 2 := by
        rw [Fintype.sum_pow]
        calc ∑ f : Fin r → Fin d, ∏ i : Fin r, (2 * π * ζ (f i)) ^ 2
            = ∑ f : Fin r → Fin d,
                ‖((List.ofFn f).map fun j ↦
                  (2 * π * Complex.I * (ζ j : ℂ))).prod‖ ^ 2 :=
              Finset.sum_congr rfl fun f _ ↦ (hprod_norm r f).symm
          _ ≤ _ := Finset.single_le_sum
              (f := fun k ↦ ∑ f : Fin k → Fin d,
                ‖((List.ofFn f).map fun j ↦
                  (2 * π * Complex.I * (ζ j : ℂ))).prod‖ ^ 2)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hr_mem
      calc (1 + ‖ζ‖ ^ 2) ^ (r : ℝ)
          ≤ 2 ^ r * (1 + (∑ j : Fin d, (2 * π * ζ j) ^ 2) ^ r) := hpow.trans hbin
        _ ≤ (d + 1 : ℝ) ^ r *
              (1 + ∑ k ∈ Finset.Icc 1 r, ∑ f : Fin k → Fin d,
                ‖((List.ofFn f).map fun j ↦
                  (2 * π * Complex.I * (ζ j : ℂ))).prod‖ ^ 2) := by
            gcongr

private lemma norm_sobolevLp_nat_sq_le (r : ℕ) (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    ‖sobolevLp (r : ℝ) u‖ ^ 2 ≤
      ((d + 1 : ℝ) ^ r) ^ 2 *
        (‖u.toLp 2‖ ^ 2 + ∑ k ∈ Finset.Icc 1 r, ∑ f : Fin k → Fin d,
          ‖(listCoordDerivOp (List.ofFn f) u).toLp 2‖ ^ 2) := by
  have hint_f : ∀ (k : ℕ) (f : Fin k → Fin d),
      ∫ ζ : TauCeti.CoordinateSpace d,
        ‖((List.ofFn f).map fun j ↦ (2 * π * Complex.I * (ζ j : ℂ))).prod‖ ^ 2 * ‖𝓕 u ζ‖ ^ 2 =
        ‖(listCoordDerivOp (List.ofFn f) u).toLp 2‖ ^ 2 := by
    intro k f
    rw [← norm_sobolevLp_zero, norm_sobolevLp_eq_sqrt_integral,
      Real.sq_sqrt (integral_nonneg fun _ ↦ by positivity)]
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    simp [fourier_listCoordDerivOp, mul_pow]
  have hint_u : ∫ ζ : TauCeti.CoordinateSpace d, ‖𝓕 u ζ‖ ^ 2 = ‖u.toLp 2‖ ^ 2 := by
    rw [← norm_sobolevLp_zero, norm_sobolevLp_eq_sqrt_integral,
      Real.sq_sqrt (integral_nonneg fun _ ↦ by positivity)]
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    simp
  have hIntL : Integrable (fun ζ : TauCeti.CoordinateSpace d ↦
      (1 + ‖ζ‖ ^ 2) ^ (r : ℝ) * ‖𝓕 u ζ‖ ^ 2) := by
    have h := (Lp.memLp (sobolevLp (r : ℝ) u)).integrable_norm_rpow
      two_ne_zero ENNReal.ofNat_ne_top
    refine h.congr ?_
    filter_upwards [sobolevLp_coeFn (r : ℝ) u] with ζ hζ
    have hexp : (r : ℝ) / 2 * (2 : ℕ) = (r : ℝ) := by push_cast; ring
    rw [hζ, ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_natCast ((1 + ‖ζ‖ ^ 2) ^ ((r : ℝ) / 2)) 2,
      ← Real.rpow_mul (by positivity), hexp]
  have hIntTerm : ∀ (k : ℕ) (f : Fin k → Fin d),
      Integrable (fun ζ : TauCeti.CoordinateSpace d ↦
        ‖((List.ofFn f).map fun j ↦ (2 * π * Complex.I * (ζ j : ℂ))).prod‖ ^ 2 *
          ‖𝓕 u ζ‖ ^ 2) := by
    intro k f
    have h :=
      (Lp.memLp ((𝓕 (listCoordDerivOp (List.ofFn f) u)).toLp 2 volume)).integrable_norm_rpow
        two_ne_zero ENNReal.ofNat_ne_top
    refine h.congr ?_
    filter_upwards [(𝓕 (listCoordDerivOp (List.ofFn f) u)).coeFn_toLp 2] with ζ hζ
    simp only [hζ, ENNReal.toReal_ofNat, Real.rpow_two, fourier_listCoordDerivOp,
      norm_mul, mul_pow]
  have hInt0 : Integrable (fun ζ : TauCeti.CoordinateSpace d ↦ ‖𝓕 u ζ‖ ^ 2) := by
    have h := (Lp.memLp ((𝓕 u).toLp 2 volume)).integrable_norm_rpow
      two_ne_zero ENNReal.ofNat_ne_top
    refine h.congr ?_
    filter_upwards [(𝓕 u).coeFn_toLp 2] with ζ hζ
    simp [hζ]
  have hIntSum : Integrable (fun ζ : TauCeti.CoordinateSpace d ↦
      ∑ k ∈ Finset.Icc 1 r, ∑ f : Fin k → Fin d,
        ‖((List.ofFn f).map fun j ↦ (2 * π * Complex.I * (ζ j : ℂ))).prod‖ ^ 2 *
          ‖𝓕 u ζ‖ ^ 2) :=
    MeasureTheory.integrable_finsetSum _ fun k _ ↦
      MeasureTheory.integrable_finsetSum _ fun f _ ↦ hIntTerm k f
  have hIntR : Integrable (fun ζ : TauCeti.CoordinateSpace d ↦
      ((d + 1 : ℝ) ^ r) * (‖𝓕 u ζ‖ ^ 2 +
        ∑ k ∈ Finset.Icc 1 r, ∑ f : Fin k → Fin d,
          ‖((List.ofFn f).map fun j ↦ (2 * π * Complex.I * (ζ j : ℂ))).prod‖ ^ 2 *
            ‖𝓕 u ζ‖ ^ 2)) :=
    (hInt0.add hIntSum).const_mul _
  have hd1 : (1 : ℝ) ≤ (d + 1 : ℝ) ^ r := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hmul : (d + 1 : ℝ) ^ r ≤ ((d + 1 : ℝ) ^ r) ^ 2 := by nlinarith
  rw [norm_sobolevLp_eq_sqrt_integral, Real.sq_sqrt (integral_nonneg fun _ ↦ by positivity)]
  have hstep1 : ∫ ζ : TauCeti.CoordinateSpace d, (1 + ‖ζ‖ ^ 2) ^ (r : ℝ) * ‖𝓕 u ζ‖ ^ 2 ≤
      ∫ ζ : TauCeti.CoordinateSpace d,
        ((d + 1 : ℝ) ^ r) * (‖𝓕 u ζ‖ ^ 2 +
          ∑ k ∈ Finset.Icc 1 r, ∑ f : Fin k → Fin d,
            ‖((List.ofFn f).map fun j ↦
              (2 * π * Complex.I * (ζ j : ℂ))).prod‖ ^ 2 * ‖𝓕 u ζ‖ ^ 2) := by
    refine integral_mono hIntL hIntR fun ζ ↦ ?_
    have h := mul_le_mul_of_nonneg_right (sobolev_poly_pointwise_le r ζ) (sq_nonneg ‖𝓕 u ζ‖)
    simpa only [mul_assoc, add_mul, one_mul, Finset.sum_mul] using h
  have hstep2 : (∫ ζ : TauCeti.CoordinateSpace d,
        ((d + 1 : ℝ) ^ r) * (‖𝓕 u ζ‖ ^ 2 +
          ∑ k ∈ Finset.Icc 1 r, ∑ f : Fin k → Fin d,
            ‖((List.ofFn f).map fun j ↦
              (2 * π * Complex.I * (ζ j : ℂ))).prod‖ ^ 2 * ‖𝓕 u ζ‖ ^ 2)) =
      ((d + 1 : ℝ) ^ r) * (‖u.toLp 2‖ ^ 2 +
        ∑ k ∈ Finset.Icc 1 r, ∑ f : Fin k → Fin d,
          ‖(listCoordDerivOp (List.ofFn f) u).toLp 2‖ ^ 2) := by
    rw [integral_const_mul, integral_add hInt0 hIntSum, hint_u,
      MeasureTheory.integral_finsetSum _ fun k _ ↦
        MeasureTheory.integrable_finsetSum _ fun f _ ↦ hIntTerm k f]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun f _ ↦ hIntTerm k f]
    exact Finset.sum_congr rfl fun f _ ↦ hint_f k f
  set S : ℝ := ‖u.toLp 2‖ ^ 2 + ∑ k ∈ Finset.Icc 1 r, ∑ f : Fin k → Fin d,
    ‖(listCoordDerivOp (List.ofFn f) u).toLp 2‖ ^ 2
  have hSnn : 0 ≤ S := add_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact (hstep1.trans_eq hstep2).trans (mul_le_mul_of_nonneg_right hmul hSnn)

/-- Controlling the `H^r` norm (`r : ℕ`) by `L²` norms of iterated coordinate derivatives of order
at most `r`. -/
theorem norm_sobolevLp_nat_le (r : ℕ) (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    ‖sobolevLp (r : ℝ) u‖ ≤
      ((d + 1 : ℝ) ^ r) *
        (‖u.toLp 2‖ + ∑ k ∈ Finset.Icc 1 r, ∑ f : Fin k → Fin d,
          ‖(listCoordDerivOp (List.ofFn f) u).toLp 2‖) := by
  have hsum_sq_le : ∀ {ι : Type} (s : Finset ι) (a : ι → ℝ), (∀ i ∈ s, 0 ≤ a i) →
      ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
    intro ι s a ha
    induction s using Finset.cons_induction with
    | empty => simp
    | cons x s hx ih =>
      rw [Finset.sum_cons, Finset.sum_cons, add_sq]
      have h1 : 0 ≤ a x := ha x (Finset.mem_cons_self _ _)
      have h2 : 0 ≤ ∑ i ∈ s, a i :=
        Finset.sum_nonneg fun i hi ↦ ha i (Finset.mem_cons_of_mem hi)
      have h3 := ih fun i hi ↦ ha i (Finset.mem_cons_of_mem hi)
      nlinarith
  let c : (k : ℕ) → (Fin k → Fin d) → ℝ := fun _ f ↦ ‖(listCoordDerivOp (List.ofFn f) u).toLp 2‖
  have hinner : ‖u.toLp 2‖ ^ 2 + ∑ k ∈ Finset.Icc 1 r, ∑ f : Fin k → Fin d, (c k f) ^ 2 ≤
      (‖u.toLp 2‖ + ∑ k ∈ Finset.Icc 1 r, ∑ f : Fin k → Fin d, c k f) ^ 2 := by
    have hA : ∑ k ∈ Finset.Icc 1 r, ∑ f : Fin k → Fin d, (c k f) ^ 2 ≤
        (∑ k ∈ Finset.Icc 1 r, ∑ f : Fin k → Fin d, c k f) ^ 2 := by
      calc ∑ k ∈ Finset.Icc 1 r, ∑ f : Fin k → Fin d, (c k f) ^ 2
          ≤ ∑ k ∈ Finset.Icc 1 r, (∑ f : Fin k → Fin d, c k f) ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ hsum_sq_le Finset.univ (c k) fun _ _ ↦ norm_nonneg _
        _ ≤ (∑ k ∈ Finset.Icc 1 r, ∑ f : Fin k → Fin d, c k f) ^ 2 :=
            hsum_sq_le (Finset.Icc 1 r) (fun k ↦ ∑ f : Fin k → Fin d, c k f)
              fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hnn : 0 ≤ ∑ k ∈ Finset.Icc 1 r, ∑ f : Fin k → Fin d, c k f :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    nlinarith [norm_nonneg (u.toLp 2)]
  have htot : ‖sobolevLp (r : ℝ) u‖ ^ 2 ≤
      (((d + 1 : ℝ) ^ r) * (‖u.toLp 2‖ + ∑ k ∈ Finset.Icc 1 r, ∑ f : Fin k → Fin d,
        ‖(listCoordDerivOp (List.ofFn f) u).toLp 2‖)) ^ 2 := by
    rw [mul_pow]
    exact (norm_sobolevLp_nat_sq_le r u).trans (mul_le_mul_of_nonneg_left hinner (sq_nonneg _))
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity)
    (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)))).mp htot

end SobolevDilation

/-! ### Section 2: Weighted $L^2$ Hadamard Three-Lines Interpolation -/

section Interpolation

variable {d : ℕ}

private lemma memLp_mul_of_bdd {m : TauCeti.CoordinateSpace d → ℂ}
    (hm : AEStronglyMeasurable m volume) {C : ℝ} (hb : ∀ x, ‖m x‖ ≤ C)
    (f : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d))) :
    MemLp (fun x ↦ m x * f x) 2 volume :=
  (Lp.memLp f).of_le_mul (hm.mul (Lp.aestronglyMeasurable f))
    (ae_of_all _ fun x ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))

/-- Multiplication operator on `L²(ℝᵈ; ℂ)` by a bounded measurable complex function. -/
def mulBoundedLp (m : TauCeti.CoordinateSpace d → ℂ)
    (hm : AEStronglyMeasurable m volume) {C : ℝ} (hb : ∀ x, ‖m x‖ ≤ C) :
    Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_mul_of_bdd hm hb f).toLp (fun x ↦ m x * f x)
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_mul_of_bdd hm hb (f + g)),
          MemLp.coeFn_toLp (memLp_mul_of_bdd hm hb f),
          MemLp.coeFn_toLp (memLp_mul_of_bdd hm hb g), Lp.coeFn_add f g,
          Lp.coeFn_add ((memLp_mul_of_bdd hm hb f).toLp _)
            ((memLp_mul_of_bdd hm hb g).toLp _)] with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply]; apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_mul_of_bdd hm hb (c • f)),
          MemLp.coeFn_toLp (memLp_mul_of_bdd hm hb f), Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((memLp_mul_of_bdd hm hb f).toLp _)] with x h1 h2 h3 h4
        rw [h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          mul_left_comm] }
    C (fun f ↦ by
      refine Lp.norm_le_mul_norm_of_ae_le_mul (c := C) ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_mul_of_bdd hm hb f)] with x hx
      change ‖((memLp_mul_of_bdd hm hb f).toLp (fun x ↦ m x * f x) :
        TauCeti.CoordinateSpace d → ℂ) x‖ ≤ C * ‖f x‖
      rw [hx, norm_mul]; exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))

/-- Almost-everywhere pointwise formula for `mulBoundedLp m hm hb f`. -/
lemma mulBoundedLp_coeFn (m : TauCeti.CoordinateSpace d → ℂ)
    (hm : AEStronglyMeasurable m volume) {C : ℝ} (hb : ∀ x, ‖m x‖ ≤ C)
    (f : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d))) :
    (mulBoundedLp m hm hb f : TauCeti.CoordinateSpace d → ℂ) =ᵐ[volume]
      fun x ↦ m x * f x :=
  MemLp.coeFn_toLp (memLp_mul_of_bdd hm hb f)

private def l2BilinPairLM :
    Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)) →ₗ[ℂ]
      Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)) →ₗ[ℂ] ℂ where
  toFun f :=
    { toFun := fun g ↦ ∫ x, (f : TauCeti.CoordinateSpace d → ℂ) x * g x
      map_add' := fun g₁ g₂ ↦ by
        rw [← integral_add (f := fun x ↦ (f : TauCeti.CoordinateSpace d → ℂ) x * g₁ x)
          (g := fun x ↦ (f : TauCeti.CoordinateSpace d → ℂ) x * g₂ x)
          ((Lp.memLp f).integrable_mul (Lp.memLp g₁)) ((Lp.memLp f).integrable_mul (Lp.memLp g₂))]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add g₁ g₂] with x hx; rw [hx, Pi.add_apply, mul_add]
      map_smul' := fun c g ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]; rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c g] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul, mul_left_comm] }
  map_add' f₁ f₂ := by
    ext g
    change ∫ x, ((f₁ + f₂ : Lp ℂ 2 volume) : TauCeti.CoordinateSpace d → ℂ) x * g x =
      (∫ x, (f₁ : TauCeti.CoordinateSpace d → ℂ) x * g x) +
        ∫ x, (f₂ : TauCeti.CoordinateSpace d → ℂ) x * g x
    rw [← integral_add (f := fun x ↦ (f₁ : TauCeti.CoordinateSpace d → ℂ) x * g x)
      (g := fun x ↦ (f₂ : TauCeti.CoordinateSpace d → ℂ) x * g x)
      ((Lp.memLp f₁).integrable_mul (Lp.memLp g)) ((Lp.memLp f₂).integrable_mul (Lp.memLp g))]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add f₁ f₂] with x hx; rw [hx, Pi.add_apply, add_mul]
  map_smul' c f := by
    ext g
    change ∫ x, ((c • f : Lp ℂ 2 volume) : TauCeti.CoordinateSpace d → ℂ) x * g x =
      c * ∫ x, (f : TauCeti.CoordinateSpace d → ℂ) x * g x
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c f] with x hx; rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]

private lemma norm_l2BilinPairLM_le
    (f g : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d))) :
    ‖l2BilinPairLM f g‖ ≤ 1 * ‖f‖ * ‖g‖ := by
  rw [one_mul]
  have hcs : ‖∫ x : TauCeti.CoordinateSpace d, (f : TauCeti.CoordinateSpace d → ℂ) x * g x‖ ≤
      ∫ x : TauCeti.CoordinateSpace d, ‖(f : TauCeti.CoordinateSpace d → ℂ) x * g x‖ :=
    norm_integral_le_integral_norm _
  have hholder : ∫ x : TauCeti.CoordinateSpace d,
      ‖(f : TauCeti.CoordinateSpace d → ℂ) x‖ * ‖(g : TauCeti.CoordinateSpace d → ℂ) x‖ ≤
      ‖f‖ * ‖g‖ := by
    have h := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (by simpa using Lp.memLp f) (by simpa using Lp.memLp g)
    have hnorm : ∀ u : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)),
        (∫ x : TauCeti.CoordinateSpace d,
          ‖(u : TauCeti.CoordinateSpace d → ℂ) x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = ‖u‖ := fun u ↦ by
      rw [show (fun x ↦ ‖(u : TauCeti.CoordinateSpace d → ℂ) x‖ ^ (2 : ℝ)) =
            (fun x ↦ ‖(u : TauCeti.CoordinateSpace d → ℂ) x‖ ^ 2) from
            funext fun _ ↦ Real.rpow_two _,
        ← l2_norm_sq_eq_integral_norm_sq, ← Real.rpow_natCast ‖u‖ 2,
        ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    simpa only [hnorm f, hnorm g] using h
  exact hcs.trans (by simpa only [norm_mul] using hholder)

private def l2BilinPair :
    Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)) →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂ l2BilinPairLM 1 norm_l2BilinPairLM_le

private lemma l2BilinPair_apply (f g : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d))) :
    l2BilinPair f g = ∫ x, (f : TauCeti.CoordinateSpace d → ℂ) x * g x := rfl

private lemma continuous_one_add_sq_cpow (z : ℂ) :
    Continuous (fun x : TauCeti.CoordinateSpace d ↦ (((1 + ‖x‖ ^ 2 : ℝ) : ℂ) ^ (z / 2))) :=
  continuous_iff_continuousAt.mpr fun x ↦
    ContinuousAt.comp (g := fun a : ℝ ↦ (a : ℂ) ^ (z / 2))
      (f := fun y : TauCeti.CoordinateSpace d ↦ (1 + ‖y‖ ^ 2 : ℝ))
      (Complex.continuousAt_ofReal_cpow_const (1 + ‖x‖ ^ 2) (z / 2) (Or.inr (by positivity)))
      (continuous_const.add (continuous_norm.pow 2)).continuousAt

private def ballWeightFn (R : ℝ) (z : ℂ) (x : TauCeti.CoordinateSpace d) : ℂ :=
  (closedBall (0 : TauCeti.CoordinateSpace d) R).indicator
    (fun y ↦ (((1 + ‖y‖ ^ 2 : ℝ) : ℂ) ^ (z / 2))) x

private def ballWeightLp (R : ℝ) (z : ℂ)
    (f : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d))) :
    Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)) :=
  mulBoundedLp (ballWeightFn R z)
    (((continuous_one_add_sq_cpow z).measurable.indicator
      measurableSet_closedBall).aestronglyMeasurable)
    (fun x ↦ by
      by_cases hx : x ∈ closedBall (0 : TauCeti.CoordinateSpace d) R
      · rw [ballWeightFn, Set.indicator_of_mem hx,
          Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.div_ofNat_re]
        have hxR : ‖x‖ ≤ max R 0 :=
          (by simpa [mem_closedBall, dist_zero_right] using hx : ‖x‖ ≤ R).trans (le_max_left _ _)
        have hle1 : (1 + ‖x‖ ^ 2) ^ (z.re / 2) ≤ (1 + ‖x‖ ^ 2) ^ (|z.re| / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖x‖])
            (div_le_div_of_nonneg_right (le_abs_self _) zero_le_two)
        have hle2 : (1 + ‖x‖ ^ 2) ^ (|z.re| / 2) ≤ (1 + (max R 0) ^ 2) ^ (|z.re| / 2) :=
          Real.rpow_le_rpow (by positivity) (by gcongr) (div_nonneg (abs_nonneg _) zero_le_two)
        exact hle1.trans hle2
      · rw [ballWeightFn, Set.indicator_of_notMem hx, norm_zero]; positivity)
    f

private lemma ballWeightLp_coeFn (R : ℝ) (z : ℂ)
    (f : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d))) :
    (ballWeightLp R z f : TauCeti.CoordinateSpace d → ℂ) =ᵐ[volume]
      fun x ↦ ballWeightFn R z x * f x :=
  mulBoundedLp_coeFn _ _ _ f

private lemma norm_cexp_sub_one_sub_le (u : ℂ) :
    ‖Complex.exp u - 1 - u‖ ≤ ‖u‖ ^ 2 * Real.exp ‖u‖ := by
  have hderiv : ∀ t : ℝ, HasDerivAt
      (fun s : ℝ ↦ Complex.exp ((s : ℂ) * u) +
        (1 - (s : ℂ)) * u * Complex.exp ((s : ℂ) * u))
      ((1 - (t : ℂ)) * (u ^ 2 * Complex.exp ((t : ℂ) * u))) t := fun t ↦ by
    have he : HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * u))
        (u * Complex.exp ((t : ℂ) * u)) t := by
      simpa [mul_comm] using
        (by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const u :
          HasDerivAt (fun s : ℝ ↦ (s : ℂ) * u) u t).cexp
    have hp : HasDerivAt (fun s : ℝ ↦ (1 - (s : ℂ)) * u) (-u) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 : ℂ) - (s : ℂ)) (-1) t := by
        convert (hasDerivAt_const t (1 : ℂ)).sub (Complex.ofRealCLM.hasDerivAt (x := t)) using 1
        · ext s; rfl
        · simp
      simpa using h1.mul_const u
    convert he.add (hp.mul he) using 1; ring
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (1 - t) • (u ^ 2 * Complex.exp ((t : ℂ) * u))) volume 0 1 :=
    ((continuous_const.sub continuous_id).smul
      (continuous_const.mul (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)))).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hderiv t) (by convert hint using 1; ext t; simp [Complex.real_smul])
  simp only [Complex.ofReal_one, one_mul, sub_self, zero_mul, add_zero,
    Complex.ofReal_zero, Complex.exp_zero, mul_one, sub_zero] at hftc
  have hrep : Complex.exp u - 1 - u =
      ∫ t in (0 : ℝ)..1, (1 - t) • (u ^ 2 * Complex.exp ((t : ℂ) * u)) := by
    calc Complex.exp u - 1 - u = Complex.exp u - (1 + u) := by ring
      _ = ∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) * (u ^ 2 * Complex.exp ((t : ℂ) * u)) := hftc.symm
      _ = ∫ t in (0 : ℝ)..1, (1 - t) • (u ^ 2 * Complex.exp ((t : ℂ) * u)) := by
          congr 1; ext t; simp [Complex.real_smul]
  rw [hrep]
  calc ‖∫ t in (0 : ℝ)..1, (1 - t) • (u ^ 2 * Complex.exp ((t : ℂ) * u))‖
      ≤ ∫ t in (0 : ℝ)..1, ‖(1 - t) • (u ^ 2 * Complex.exp ((t : ℂ) * u))‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _t in (0 : ℝ)..1, ‖u‖ ^ 2 * Real.exp ‖u‖ := by
        refine intervalIntegral.integral_mono_on zero_le_one hint.norm
          intervalIntegrable_const fun t ht ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.2]), norm_mul, norm_pow,
          Complex.norm_exp]
        have hre : ((t : ℂ) * u).re ≤ ‖u‖ := by
          calc ((t : ℂ) * u).re ≤ ‖(t : ℂ) * u‖ := Complex.re_le_norm _
            _ = t * ‖u‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
            _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg u)
            _ = ‖u‖ := one_mul _
        have h1t : 1 - t ≤ 1 := by linarith [ht.1]
        calc (1 - t) * (‖u‖ ^ 2 * Real.exp ((t : ℂ) * u).re)
            ≤ 1 * (‖u‖ ^ 2 * Real.exp ‖u‖) := by gcongr
          _ = ‖u‖ ^ 2 * Real.exp ‖u‖ := one_mul _
    _ = ‖u‖ ^ 2 * Real.exp ‖u‖ := by simp

private lemma differentiable_ballWeightLp (R : ℝ)
    (f : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d))) :
    Differentiable ℂ (fun z : ℂ ↦ ballWeightLp R z f) := by
  intro z₀
  let L : ℝ := Real.log (1 + (max R 0) ^ 2)
  have hL_nonneg : 0 ≤ L := Real.log_nonneg (by nlinarith [sq_nonneg (max R 0)])
  let derivMul : TauCeti.CoordinateSpace d → ℂ :=
    (closedBall (0 : TauCeti.CoordinateSpace d) R).indicator fun x ↦
      (((1 + ‖x‖ ^ 2 : ℝ) : ℂ) ^ (z₀ / 2)) * ((((Real.log (1 + ‖x‖ ^ 2)) / 2 : ℝ) : ℂ))
  have hderivM : AEStronglyMeasurable derivMul volume := by
    have hlog : Continuous (fun x : TauCeti.CoordinateSpace d ↦
        ((((Real.log (1 + ‖x‖ ^ 2)) / 2 : ℝ) : ℂ))) :=
      Complex.continuous_ofReal.comp
        (((continuous_const.add (continuous_norm.pow 2)).log
          fun x ↦ (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2).ne').div_const 2)
    exact (((continuous_one_add_sq_cpow z₀).mul hlog).measurable.indicator
      measurableSet_closedBall).aestronglyMeasurable
  have hderivB : ∀ x, ‖derivMul x‖ ≤ (1 + (max R 0) ^ 2) ^ (|z₀.re| / 2) * (L / 2) := by
    intro x
    by_cases hx : x ∈ closedBall (0 : TauCeti.CoordinateSpace d) R
    · simp only [derivMul, Set.indicator_of_mem hx]
      have hpos : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
      have hxR : ‖x‖ ≤ max R 0 :=
        (by simpa [mem_closedBall, dist_zero_right] using hx : ‖x‖ ≤ R).trans (le_max_left _ _)
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.div_ofNat_re,
        Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (Real.log_nonneg (by linarith [sq_nonneg ‖x‖]))
          (by norm_num))]
      have h1 : (1 + ‖x‖ ^ 2) ^ (z₀.re / 2) ≤ (1 + (max R 0) ^ 2) ^ (|z₀.re| / 2) :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖x‖])
          (div_le_div_of_nonneg_right (le_abs_self _) zero_le_two)).trans
          (Real.rpow_le_rpow hpos.le (by gcongr) (div_nonneg (abs_nonneg _) zero_le_two))
      have h2 : Real.log (1 + ‖x‖ ^ 2) / 2 ≤ L / 2 :=
        div_le_div_of_nonneg_right (Real.log_le_log hpos (by gcongr)) zero_le_two
      exact mul_le_mul h1 h2
        (div_nonneg (Real.log_nonneg (by linarith [sq_nonneg ‖x‖])) zero_le_two) (by positivity)
    · simp only [derivMul, Set.indicator_of_notMem hx, norm_zero]; positivity
  let g₀ := mulBoundedLp derivMul hderivM hderivB f
  have hhas : HasDerivAt (fun z : ℂ ↦ ballWeightLp R z f) g₀ z₀ := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    let K : ℝ :=
      (1 + (max R 0) ^ 2) ^ (|z₀.re| / 2) * (L / 2) ^ 2 * Real.exp (L / 2) * (‖f‖ + 1)
    let δ : ℝ := min 1 (c / (K + 1))
    have hδ : 0 < δ := lt_min one_pos (div_pos hc (by positivity))
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun w hw ↦ ?_⟩
    rw [dist_zero_right] at hw
    have hw1 : ‖w‖ ≤ 1 := hw.le.trans (min_le_left _ _)
    have hwK : K * ‖w‖ ≤ c := by
      have hlt : ‖w‖ < c / (K + 1) := lt_of_lt_of_le hw (min_le_right _ _)
      have hK1 : 0 < K + 1 := by positivity
      have : (K + 1) * ‖w‖ < c := by
        calc (K + 1) * ‖w‖ < (K + 1) * (c / (K + 1)) := mul_lt_mul_of_pos_left hlt hK1
          _ = c := mul_div_cancel₀ c hK1.ne'
      nlinarith [norm_nonneg w]
    set M : ℝ :=
      (1 + (max R 0) ^ 2) ^ (|z₀.re| / 2) * (L / 2) ^ 2 * Real.exp (L / 2) * ‖w‖ ^ 2
    have hpt : ∀ x : TauCeti.CoordinateSpace d,
        ‖ballWeightFn R (z₀ + w) x - ballWeightFn R z₀ x - w * derivMul x‖ ≤ M := by
      intro x
      by_cases hx : x ∈ closedBall (0 : TauCeti.CoordinateSpace d) R
      · simp only [ballWeightFn, derivMul, Set.indicator_of_mem hx]
        have hpos : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
        have hxR : ‖x‖ ≤ max R 0 :=
          (by simpa [mem_closedBall, dist_zero_right] using hx : ‖x‖ ≤ R).trans (le_max_left _ _)
        set a : ℝ := Real.log (1 + ‖x‖ ^ 2) / 2
        have ha0 : 0 ≤ a :=
          div_nonneg (Real.log_nonneg (by linarith [sq_nonneg ‖x‖])) (by norm_num)
        have haL : a ≤ L / 2 :=
          div_le_div_of_nonneg_right (Real.log_le_log hpos (by gcongr)) zero_le_two
        have hcpow_add : (((1 + ‖x‖ ^ 2 : ℝ) : ℂ) ^ ((z₀ + w) / 2)) =
            (((1 + ‖x‖ ^ 2 : ℝ) : ℂ) ^ (z₀ / 2)) * Complex.exp ((a : ℂ) * w) := by
          rw [add_div, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]
          congr 1
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
            ← Complex.ofReal_log hpos.le]
          congr 1; push_cast [a]; ring
        rw [hcpow_add]
        have hfact : (((1 + ‖x‖ ^ 2 : ℝ) : ℂ) ^ (z₀ / 2)) * Complex.exp ((a : ℂ) * w) -
            (((1 + ‖x‖ ^ 2 : ℝ) : ℂ) ^ (z₀ / 2)) -
            w * ((((1 + ‖x‖ ^ 2 : ℝ) : ℂ) ^ (z₀ / 2)) * (a : ℂ)) =
            (((1 + ‖x‖ ^ 2 : ℝ) : ℂ) ^ (z₀ / 2)) *
              (Complex.exp ((a : ℂ) * w) - 1 - (a : ℂ) * w) := by ring
        rw [hfact, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.div_ofNat_re]
        have hrem := norm_cexp_sub_one_sub_le ((a : ℂ) * w)
        have hnorm_aw : ‖(a : ℂ) * w‖ = a * ‖w‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0]
        rw [hnorm_aw, mul_pow] at hrem
        have h1 : (1 + ‖x‖ ^ 2) ^ (z₀.re / 2) ≤ (1 + (max R 0) ^ 2) ^ (|z₀.re| / 2) :=
          (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖x‖])
            (div_le_div_of_nonneg_right (le_abs_self _) zero_le_two)).trans
            (Real.rpow_le_rpow hpos.le (by gcongr) (div_nonneg (abs_nonneg _) zero_le_two))
        have h2 : Real.exp (a * ‖w‖) ≤ Real.exp (L / 2) :=
          Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hw1 ha0).trans (by linarith))
        calc (1 + ‖x‖ ^ 2) ^ (z₀.re / 2) * ‖Complex.exp ((a : ℂ) * w) - 1 - (a : ℂ) * w‖
            ≤ (1 + (max R 0) ^ 2) ^ (|z₀.re| / 2) * (a ^ 2 * ‖w‖ ^ 2 * Real.exp (a * ‖w‖)) :=
              mul_le_mul h1 hrem (norm_nonneg _) (by positivity)
          _ ≤ (1 + (max R 0) ^ 2) ^ (|z₀.re| / 2) *
                ((L / 2) ^ 2 * ‖w‖ ^ 2 * Real.exp (L / 2)) := by gcongr
          _ = M := by simp only [M]; ring
      · simp only [ballWeightFn, derivMul, Set.indicator_of_notMem hx, sub_self, mul_zero,
          norm_zero]
        positivity
    have hnorm_diff : ‖ballWeightLp R (z₀ + w) f - ballWeightLp R z₀ f - w • g₀‖ ≤ M * ‖f‖ := by
      refine Lp.norm_le_mul_norm_of_ae_le_mul (c := M) ?_
      filter_upwards [Lp.coeFn_sub (ballWeightLp R (z₀ + w) f - ballWeightLp R z₀ f) (w • g₀),
        Lp.coeFn_sub (ballWeightLp R (z₀ + w) f) (ballWeightLp R z₀ f),
        Lp.coeFn_smul w g₀, ballWeightLp_coeFn R (z₀ + w) f, ballWeightLp_coeFn R z₀ f,
        mulBoundedLp_coeFn derivMul hderivM hderivB f]
        with x hs1 hs2 hsm hb1 hb2 hg0
      rw [hs1, Pi.sub_apply, hs2, Pi.sub_apply, hsm, Pi.smul_apply, hb1, hb2, hg0, smul_eq_mul]
      have hcomb : ballWeightFn R (z₀ + w) x * f x - ballWeightFn R z₀ x * f x -
          w * (derivMul x * f x) =
          (ballWeightFn R (z₀ + w) x - ballWeightFn R z₀ x - w * derivMul x) * f x := by ring
      rw [hcomb, norm_mul]
      exact mul_le_mul_of_nonneg_right (hpt x) (norm_nonneg _)
    calc ‖ballWeightLp R (z₀ + w) f - ballWeightLp R z₀ f - w • g₀‖
        ≤ M * ‖f‖ := hnorm_diff
      _ ≤ (K * ‖w‖) * ‖w‖ := by
          have : ‖f‖ ≤ ‖f‖ + 1 := le_add_of_nonneg_right zero_le_one
          have hMnn : 0 ≤ M := by positivity
          calc M * ‖f‖ ≤ M * (‖f‖ + 1) := mul_le_mul_of_nonneg_left this hMnn
            _ = (K * ‖w‖) * ‖w‖ := by simp only [M, K]; ring
      _ ≤ c * ‖w‖ := mul_le_mul_of_nonneg_right hwK (norm_nonneg w)
  exact hhas.differentiableAt

private lemma norm_ballWeightLp_le_of_re_eq_zero (R : ℝ) {z : ℂ} (hz : z.re = 0)
    (f : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d))) :
    ‖ballWeightLp R z f‖ ≤ ‖f‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [ballWeightLp_coeFn R z f] with x hx
  rw [hx, norm_mul]
  by_cases hxb : x ∈ closedBall (0 : TauCeti.CoordinateSpace d) R
  · rw [ballWeightFn, Set.indicator_of_mem hxb,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.div_ofNat_re, hz, zero_div,
      Real.rpow_zero, one_mul]
  · rw [ballWeightFn, Set.indicator_of_notMem hxb, norm_zero, zero_mul]
    exact norm_nonneg _

private lemma norm_ballWeightLp_le_of_abs_re_le_one (R : ℝ) {z : ℂ} (hz : |z.re| ≤ 1)
    (f : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d))) :
    ‖ballWeightLp R z f‖ ≤ (1 + (max R 0) ^ 2) ^ ((1 : ℝ) / 2) * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [ballWeightLp_coeFn R z f] with x hx
  rw [hx, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  by_cases hxb : x ∈ closedBall (0 : TauCeti.CoordinateSpace d) R
  · rw [ballWeightFn, Set.indicator_of_mem hxb,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.div_ofNat_re]
    have hxR : ‖x‖ ≤ max R 0 :=
      (by simpa [mem_closedBall, dist_zero_right] using hxb : ‖x‖ ≤ R).trans (le_max_left _ _)
    calc (1 + ‖x‖ ^ 2) ^ (z.re / 2)
        ≤ (1 + ‖x‖ ^ 2) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖x‖])
            (by linarith [(abs_le.mp hz).2])
      _ ≤ (1 + (max R 0) ^ 2) ^ ((1 : ℝ) / 2) := by gcongr
  · rw [ballWeightFn, Set.indicator_of_notMem hxb, norm_zero]; positivity

private lemma weighted_L2_interpolation
    (S₀ S₁ : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)))
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hS₀ : ‖S₀‖ ≤ M₀) (hS₁ : ‖S₁‖ ≤ M₁)
    (hcompat : ∀ (R : ℝ) (f : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d))),
      ∀ᵐ x ∂volume, (S₀ (ballWeightLp R (-1) f) : TauCeti.CoordinateSpace d → ℂ) x =
        (((1 + ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
          (S₁ (ballWeightLp R 0 f) : TauCeti.CoordinateSpace d → ℂ) x)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {u uθ : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d))}
    (huθ : ∀ᵐ x ∂volume, (uθ : TauCeti.CoordinateSpace d → ℂ) x =
      (((1 + ‖x‖ ^ 2) ^ (θ / 2) : ℝ) : ℂ) * (u : TauCeti.CoordinateSpace d → ℂ) x) :
    ∀ R' : ℝ,
      ‖ballWeightLp R' θ (S₀ u)‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖uθ‖ := by
  have hstep : ∀ (R R' : ℝ) (f g : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d))),
      ‖l2BilinPair (S₀ (ballWeightLp R (-θ) f)) (ballWeightLp R' θ g)‖ ≤
        M₀ ^ (1 - θ) * M₁ ^ θ * ‖f‖ * ‖g‖ := by
    intro R R' f g
    let F : ℂ → ℂ := fun z ↦ l2BilinPair (S₀ (ballWeightLp R (-z) f)) (ballWeightLp R' z g)
    have hdiff : Differentiable ℂ F := fun z ↦
      (l2BilinPair.differentiableAt.comp z
        (S₀.differentiableAt.comp z
          ((differentiable_ballWeightLp R f (-z)).comp z differentiableAt_id.neg))).clm_apply
        (differentiable_ballWeightLp R' g z)
    have hpair_bd : ∀ a b, ‖l2BilinPair (d := d) a b‖ ≤ ‖a‖ * ‖b‖ := fun a b ↦ by
      calc ‖l2BilinPair a b‖ ≤ ‖l2BilinPair (d := d)‖ * ‖a‖ * ‖b‖ :=
            ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ 1 * ‖a‖ * ‖b‖ := by gcongr; exact LinearMap.mkContinuous₂_norm_le _ zero_le_one _
        _ = ‖a‖ * ‖b‖ := by rw [one_mul]
    have hstrip_bdd :
        BddAbove ((norm ∘ F) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
      refine ⟨M₀ * ((1 + (max R 0) ^ 2) ^ ((1 : ℝ) / 2) * ‖f‖) *
          ((1 + (max R' 0) ^ 2) ^ ((1 : ℝ) / 2) * ‖g‖), ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have hzre : |z.re| ≤ 1 := abs_le.mpr ⟨by linarith [hz.1], hz.2⟩
      have h1 := norm_ballWeightLp_le_of_abs_re_le_one R (z := -z) (by simpa using hzre) f
      have h2 := norm_ballWeightLp_le_of_abs_re_le_one R' hzre g
      calc ‖F z‖ ≤ ‖S₀ (ballWeightLp R (-z) f)‖ * ‖ballWeightLp R' z g‖ := hpair_bd _ _
        _ ≤ (M₀ * ‖ballWeightLp R (-z) f‖) * ‖ballWeightLp R' z g‖ := by
            gcongr; exact (S₀.le_opNorm _).trans (by gcongr)
        _ ≤ _ := by gcongr
    have hleft : ∀ z ∈ Complex.re ⁻¹' {(0 : ℝ)}, ‖F z‖ ≤ M₀ * ‖f‖ * ‖g‖ := by
      intro z hz
      have hz0 : z.re = 0 := hz
      have h1 := norm_ballWeightLp_le_of_re_eq_zero R (z := -z) (by simp [hz0]) f
      have h2 := norm_ballWeightLp_le_of_re_eq_zero R' hz0 g
      calc ‖F z‖ ≤ ‖S₀ (ballWeightLp R (-z) f)‖ * ‖ballWeightLp R' z g‖ := hpair_bd _ _
        _ ≤ (M₀ * ‖f‖) * ‖g‖ := by
            gcongr; exact (S₀.le_opNorm _).trans (by gcongr)
    have hright : ∀ z ∈ Complex.re ⁻¹' {(1 : ℝ)}, ‖F z‖ ≤ M₁ * ‖f‖ * ‖g‖ := by
      intro z hz
      have hz1 : z.re = 1 := hz
      let w : ℂ := z - 1
      have hw0 : w.re = 0 := by simp [w, hz1]
      have hf_eq : ballWeightLp R (-z) f = ballWeightLp R (-1) (ballWeightLp R (-w) f) := by
        apply Lp.ext
        filter_upwards [ballWeightLp_coeFn R (-z) f,
          ballWeightLp_coeFn R (-1) (ballWeightLp R (-w) f),
          ballWeightLp_coeFn R (-w) f] with x h1 h2 h3
        rw [h1, h2, h3]
        by_cases hx : x ∈ closedBall (0 : TauCeti.CoordinateSpace d) R
        · simp only [ballWeightFn, Set.indicator_of_mem hx, ← mul_assoc]
          congr 1
          rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (by positivity))]
          congr 1; simp only [w]; ring
        · simp [ballWeightFn, Set.indicator_of_notMem hx]
      have hf0_eq : ballWeightLp R 0 (ballWeightLp R (-w) f) = ballWeightLp R (-w) f := by
        apply Lp.ext
        filter_upwards [ballWeightLp_coeFn R 0 (ballWeightLp R (-w) f),
          ballWeightLp_coeFn R (-w) f] with x h1 h2
        rw [h1, h2]
        by_cases hx : x ∈ closedBall (0 : TauCeti.CoordinateSpace d) R
        · simp [ballWeightFn, Set.indicator_of_mem hx]
        · simp [ballWeightFn, Set.indicator_of_notMem hx]
      have hF_eq : F z = l2BilinPair (S₁ (ballWeightLp R (-w) f)) (ballWeightLp R' w g) := by
        simp only [F, hf_eq, l2BilinPair_apply]
        refine integral_congr_ae ?_
        filter_upwards [hcompat R (ballWeightLp R (-w) f),
          ballWeightLp_coeFn R' z g, ballWeightLp_coeFn R' w g] with x hc hgz hgw
        rw [hc, hf0_eq, hgz, hgw]
        by_cases hx : x ∈ closedBall (0 : TauCeti.CoordinateSpace d) R'
        · simp only [ballWeightFn, Set.indicator_of_mem hx]
          have hpos : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
          have hmul : (((1 + ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
              (((1 + ‖x‖ ^ 2 : ℝ) : ℂ) ^ (z / 2)) =
              (((1 + ‖x‖ ^ 2 : ℝ) : ℂ) ^ (w / 2)) := by
            rw [Complex.ofReal_cpow hpos.le,
              ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]
            congr 1; simp only [w]; push_cast; ring
          calc (((1 + ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
                (S₁ (ballWeightLp R (-w) f) : TauCeti.CoordinateSpace d → ℂ) x *
                ((((1 + ‖x‖ ^ 2 : ℝ) : ℂ) ^ (z / 2)) * g x)
              = (S₁ (ballWeightLp R (-w) f) : TauCeti.CoordinateSpace d → ℂ) x *
                (((((1 + ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
                  (((1 + ‖x‖ ^ 2 : ℝ) : ℂ) ^ (z / 2))) * g x) := by ring
            _ = (S₁ (ballWeightLp R (-w) f) : TauCeti.CoordinateSpace d → ℂ) x *
                ((((1 + ‖x‖ ^ 2 : ℝ) : ℂ) ^ (w / 2)) * g x) := by rw [hmul]
        · simp [ballWeightFn, Set.indicator_of_notMem hx]
      rw [hF_eq]
      have h1 := norm_ballWeightLp_le_of_re_eq_zero R (z := -w) (by simp [hw0]) f
      have h2 := norm_ballWeightLp_le_of_re_eq_zero R' hw0 g
      calc ‖l2BilinPair (S₁ (ballWeightLp R (-w) f)) (ballWeightLp R' w g)‖
          ≤ ‖S₁ (ballWeightLp R (-w) f)‖ * ‖ballWeightLp R' w g‖ := hpair_bd _ _
        _ ≤ (M₁ * ‖f‖) * ‖g‖ := by
            gcongr; exact (S₁.le_opNorm _).trans (by gcongr)
    have hH := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
      (f := F) (z := (θ : ℂ)) (a := M₀ * ‖f‖ * ‖g‖) (b := M₁ * ‖f‖ * ‖g‖) (l := 0) (u := 1)
      zero_lt_one (by simp [Complex.HadamardThreeLines.verticalClosedStrip, hθ0, hθ1])
      hdiff.diffContOnCl hstrip_bdd hleft hright
    simp only [Complex.ofReal_re, sub_zero, div_one] at hH
    have hsimp : (M₀ * ‖f‖ * ‖g‖) ^ (1 - θ) * (M₁ * ‖f‖ * ‖g‖) ^ θ =
        M₀ ^ (1 - θ) * M₁ ^ θ * ‖f‖ * ‖g‖ := by
      have hfg : 0 ≤ ‖f‖ * ‖g‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      rw [mul_assoc M₀, mul_assoc M₁, Real.mul_rpow hM₀ hfg, Real.mul_rpow hM₁ hfg]
      calc M₀ ^ (1 - θ) * (‖f‖ * ‖g‖) ^ (1 - θ) * (M₁ ^ θ * (‖f‖ * ‖g‖) ^ θ)
          = M₀ ^ (1 - θ) * M₁ ^ θ * ((‖f‖ * ‖g‖) ^ (1 - θ) * (‖f‖ * ‖g‖) ^ θ) := by ring
        _ = M₀ ^ (1 - θ) * M₁ ^ θ * (‖f‖ * ‖g‖) := by
            rcases eq_or_lt_of_le hfg with heq | hpos
            · rw [← heq]
              by_cases hθ0' : θ = 0
              · subst hθ0'; simp
              · by_cases hθ1' : θ = 1
                · subst hθ1'; simp
                · rw [Real.zero_rpow (sub_ne_zero.mpr (Ne.symm hθ1')), zero_mul, mul_zero]
            · rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
        _ = M₀ ^ (1 - θ) * M₁ ^ θ * ‖f‖ * ‖g‖ := by ring
    simpa [F, hsimp] using hH
  intro R'
  have hlim : Tendsto (fun k : ℕ ↦ ballWeightLp (k : ℝ) (-θ) uθ) atTop (𝓝 u) := by
    rw [Metric.tendsto_atTop]
    have hsq_lim : Tendsto (fun k : ℕ ↦ ∫ x : TauCeti.CoordinateSpace d,
        ‖(ballWeightLp (k : ℝ) (-θ) uθ : TauCeti.CoordinateSpace d → ℂ) x - u x‖ ^ 2)
        atTop (𝓝 0) := by
      have hdom : Integrable (fun x : TauCeti.CoordinateSpace d ↦
          ‖(u : TauCeti.CoordinateSpace d → ℂ) x‖ ^ 2) := by
        simpa [Real.rpow_two] using
          (Lp.memLp u).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
      have hmeas : ∀ k : ℕ, AEStronglyMeasurable (fun x : TauCeti.CoordinateSpace d ↦
          ‖(ballWeightLp (k : ℝ) (-θ) uθ : TauCeti.CoordinateSpace d → ℂ) x - u x‖ ^ 2)
          volume :=
        fun k ↦ ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)).norm.pow 2
      have hcancel : ∀ x : TauCeti.CoordinateSpace d,
          (((1 + ‖x‖ ^ 2 : ℝ) : ℂ) ^ (-(θ : ℂ) / 2)) *
            (((1 + ‖x‖ ^ 2) ^ (θ / 2) : ℝ) : ℂ) = 1 := fun x ↦ by
        have hpos : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
        rw [Complex.ofReal_cpow hpos.le,
          ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]
        have : -(θ : ℂ) / 2 + ((θ / 2 : ℝ) : ℂ) = 0 := by push_cast; ring
        rw [this, Complex.cpow_zero]
      have hbound : ∀ k : ℕ, ∀ᵐ x ∂volume,
          ‖‖(ballWeightLp (k : ℝ) (-θ) uθ : TauCeti.CoordinateSpace d → ℂ) x - u x‖ ^ 2‖ ≤
            ‖(u : TauCeti.CoordinateSpace d → ℂ) x‖ ^ 2 := by
        intro k
        filter_upwards [ballWeightLp_coeFn (k : ℝ) (-θ) uθ, huθ] with x hx1 hx2
        rw [hx1, hx2, Real.norm_of_nonneg (sq_nonneg _)]
        by_cases hxb : x ∈ closedBall (0 : TauCeti.CoordinateSpace d) (k : ℝ)
        · simp only [ballWeightFn, Set.indicator_of_mem hxb, ← mul_assoc, hcancel x, one_mul,
            sub_self, norm_zero, zero_pow two_ne_zero]
          exact sq_nonneg _
        · simp [ballWeightFn, Set.indicator_of_notMem hxb]
      have hpt_lim : ∀ᵐ x ∂volume, Tendsto (fun k : ℕ ↦
          ‖(ballWeightLp (k : ℝ) (-θ) uθ : TauCeti.CoordinateSpace d → ℂ) x - u x‖ ^ 2)
          atTop (𝓝 0) := by
        have hall : ∀ᵐ x ∂volume, ∀ k : ℕ,
            (ballWeightLp (k : ℝ) (-θ) uθ : TauCeti.CoordinateSpace d → ℂ) x =
              ballWeightFn (k : ℝ) (-θ) x * uθ x :=
          ae_all_iff.mpr fun k ↦ ballWeightLp_coeFn (k : ℝ) (-θ) uθ
        filter_upwards [hall, huθ] with x hxk hx2
        refine tendsto_atTop_of_eventually_const (i₀ := ⌈‖x‖⌉₊) fun k hk ↦ ?_
        have hxb : x ∈ closedBall (0 : TauCeti.CoordinateSpace d) (k : ℝ) := by
          rw [mem_closedBall, dist_zero_right]
          exact (Nat.le_ceil ‖x‖).trans (Nat.cast_le.mpr hk)
        simp only [hxk k, ballWeightFn, Set.indicator_of_mem hxb, hx2, ← mul_assoc, hcancel x,
          one_mul, sub_self, norm_zero, zero_pow two_ne_zero]
      simpa using tendsto_integral_of_dominated_convergence _ hmeas hdom hbound hpt_lim
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsq_lim) (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [dist_eq_norm]
    have hsq_eq : ‖ballWeightLp (k : ℝ) (-θ) uθ - u‖ ^ 2 =
        ∫ x : TauCeti.CoordinateSpace d,
          ‖(ballWeightLp (k : ℝ) (-θ) uθ : TauCeti.CoordinateSpace d → ℂ) x - u x‖ ^ 2 := by
      rw [l2_norm_sq_eq_integral_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (ballWeightLp (k : ℝ) (-θ) uθ) u] with x hx
      rw [hx, Pi.sub_apply]
    have hlt : ‖ballWeightLp (k : ℝ) (-θ) uθ - u‖ ^ 2 < ε ^ 2 := by
      rw [hsq_eq]
      have h := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at h
      exact h
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hlt
  have hpair_lim : ∀ g : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)),
      ‖l2BilinPair (S₀ u) (ballWeightLp R' θ g)‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖uθ‖ * ‖g‖ := by
    intro g
    have ht : Tendsto (fun k : ℕ ↦ ‖l2BilinPair (S₀ (ballWeightLp (k : ℝ) (-θ) uθ))
        (ballWeightLp R' θ g)‖) atTop (𝓝 ‖l2BilinPair (S₀ u) (ballWeightLp R' θ g)‖) :=
      ((l2BilinPair.flip (ballWeightLp R' θ g)).continuous.comp S₀.continuous).norm.tendsto u
        |>.comp hlim
    exact le_of_tendsto ht (Eventually.of_forall fun k ↦ hstep (k : ℝ) R' uθ g)
  let v := ballWeightLp R' θ (S₀ u)
  let gMem : MemLp (fun x ↦ starRingEnd ℂ ((v : TauCeti.CoordinateSpace d → ℂ) x)) 2 volume :=
    (Lp.memLp v).continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap
  let g := gMem.toLp (fun x ↦ starRingEnd ℂ ((v : TauCeti.CoordinateSpace d → ℂ) x))
  have hg_norm : ‖g‖ = ‖v‖ := by
    have h1 : ‖g‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [l2_norm_sq_eq_integral_norm_sq, l2_norm_sq_eq_integral_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [gMem.coeFn_toLp] with x hx
      rw [hx]; simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1
  have hpair_eq : l2BilinPair (S₀ u) (ballWeightLp R' θ g) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    have hof : (∫ x : TauCeti.CoordinateSpace d,
          ((‖(v : TauCeti.CoordinateSpace d → ℂ) x‖ ^ 2 : ℝ) : ℂ)) =
        ((∫ x : TauCeti.CoordinateSpace d,
          ‖(v : TauCeti.CoordinateSpace d → ℂ) x‖ ^ 2 : ℝ) : ℂ) := integral_ofReal
    rw [l2BilinPair_apply, l2_norm_sq_eq_integral_norm_sq, ← hof]
    refine integral_congr_ae ?_
    filter_upwards [ballWeightLp_coeFn R' θ g, ballWeightLp_coeFn R' θ (S₀ u), gMem.coeFn_toLp]
      with x hbg hbv hg
    rw [hbg, hg, mul_left_comm, ← mul_assoc, ← hbv]
    change (v : TauCeti.CoordinateSpace d → ℂ) x * starRingEnd ℂ (v x) = ((‖v x‖ ^ 2 : ℝ) : ℂ)
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hbound := hpair_lim g
  rw [hpair_eq, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), hg_norm] at hbound
  rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hvpos
  · rw [← hv0]; positivity
  · nlinarith

private def sobolevInvEmbed (r : ℝ) :
    𝓢(TauCeti.CoordinateSpace d, ℂ) →ₗ[ℂ] 𝓢(TauCeti.CoordinateSpace d, ℂ) where
  toFun v := 𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (jWeight 1 (-r)) v)
  map_add' v₁ v₂ := by rw [map_add, FourierTransform.fourierInv_add]
  map_smul' c v := by rw [map_smul, FourierTransform.fourierInv_smul]; rfl

private lemma sobolevLp_sobolevInvEmbed (r : ℝ) (v : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    sobolevLp r (sobolevInvEmbed r v) = v.toLp 2 := by
  apply Lp.ext
  filter_upwards [sobolevLp_coeFn r (sobolevInvEmbed r v), v.coeFn_toLp 2] with ζ h1 h2
  rw [h1, h2]
  have hf : 𝓕 (sobolevInvEmbed r v) ζ = jWeight 1 (-r) ζ * v ζ := by
    change 𝓕 (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (jWeight 1 (-r)) v)) ζ = _
    rw [FourierTransform.fourier_fourierInv_eq,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_jWeight 1 (-r))]; rfl
  rw [hf, ← mul_assoc]
  have hcancel : (((1 + ‖ζ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) * jWeight 1 (-r) ζ = 1 := by
    simp only [jWeight, one_smul]
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
      show r / 2 + -r / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
  rw [hcancel, one_mul]

private lemma exists_sobolev_extension
    (T : 𝓢(TauCeti.CoordinateSpace d, ℂ) →ₗ[ℂ] (TauCeti.CoordinateSpace d → ℂ))
    (m r M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ v : 𝓢(TauCeti.CoordinateSpace d, ℂ),
      ∃ f : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)),
        (f : TauCeti.CoordinateSpace d → ℂ) =ᵐ[volume]
          (fun ζ ↦ (((1 + ‖ζ‖ ^ 2) ^ ((r - m) / 2) : ℝ) : ℂ) * T v ζ) ∧
        ‖f‖ ≤ M * ‖sobolevLp r v‖) :
    ∃ S : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)) →L[ℂ]
        Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)),
      ‖S‖ ≤ M ∧ ∀ v : 𝓢(TauCeti.CoordinateSpace d, ℂ),
        (S (v.toLp 2) : TauCeti.CoordinateSpace d → ℂ) =ᵐ[volume]
          fun ζ ↦ (((1 + ‖ζ‖ ^ 2) ^ ((r - m) / 2) : ℝ) : ℂ) * T (sobolevInvEmbed r v) ζ := by
  let e : 𝓢(TauCeti.CoordinateSpace d, ℂ) →ₗ[ℂ]
      Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)) :=
    (SchwartzMap.toLpCLM ℂ (E := TauCeti.CoordinateSpace d) ℂ 2 volume).toLinearMap
  have hdense : DenseRange e := by
    change DenseRange (SchwartzMap.toLpCLM ℝ (E := TauCeti.CoordinateSpace d) ℂ 2 volume)
    exact SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  let Ffun : 𝓢(TauCeti.CoordinateSpace d, ℂ) →
      Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)) :=
    fun v ↦ (hb (sobolevInvEmbed r v)).choose
  have hFae : ∀ v, (Ffun v : TauCeti.CoordinateSpace d → ℂ) =ᵐ[volume]
      fun ζ ↦ (((1 + ‖ζ‖ ^ 2) ^ ((r - m) / 2) : ℝ) : ℂ) * T (sobolevInvEmbed r v) ζ :=
    fun v ↦ (hb (sobolevInvEmbed r v)).choose_spec.1
  have hFnorm : ∀ v, ‖Ffun v‖ ≤ M * ‖e v‖ := fun v ↦
    (hb (sobolevInvEmbed r v)).choose_spec.2.trans_eq (by rw [sobolevLp_sobolevInvEmbed r v]; rfl)
  let F : 𝓢(TauCeti.CoordinateSpace d, ℂ) →ₗ[ℂ]
      Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)) :=
    { toFun := Ffun
      map_add' := fun v₁ v₂ ↦ by
        apply Lp.ext
        filter_upwards [hFae (v₁ + v₂), hFae v₁, hFae v₂, Lp.coeFn_add (Ffun v₁) (Ffun v₂)]
          with ζ h1 h2 h3 h4
        rw [h1, h4, Pi.add_apply, h2, h3, map_add, map_add, Pi.add_apply, mul_add]
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply]; apply Lp.ext
        filter_upwards [hFae (c • v), hFae v, Lp.coeFn_smul c (Ffun v)] with ζ h1 h2 h3
        rw [h1, h3, Pi.smul_apply, h2, map_smul, map_smul, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul, mul_left_comm] }
  refine ⟨F.extendOfNorm e, LinearMap.opNorm_extendOfNorm_le hdense hM hFnorm, fun v ↦ ?_⟩
  rw [show F.extendOfNorm e (v.toLp 2 volume) = Ffun v from
    LinearMap.extendOfNorm_eq hdense ⟨M, hFnorm⟩ v]
  exact hFae v

private lemma exists_Lp_of_ballWeightLp_bound
    (gfun : TauCeti.CoordinateSpace d → ℂ) (hgmeas : AEStronglyMeasurable gfun volume)
    (w : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d))) (θ B : ℝ) (hB : 0 ≤ B)
    (hball : ∀ R : ℝ, ‖ballWeightLp R θ w‖ ≤ B)
    (hmatch : ∀ n : ℕ, ∀ᵐ ζ ∂volume,
      (ballWeightLp (n : ℝ) θ w : TauCeti.CoordinateSpace d → ℂ) ζ =
        (closedBall (0 : TauCeti.CoordinateSpace d) (n : ℝ)).indicator gfun ζ) :
    ∃ f : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)),
      (f : TauCeti.CoordinateSpace d → ℂ) =ᵐ[volume] gfun ∧ ‖f‖ ≤ B := by
  have hmono : ∀ n : ℕ,
      ∫⁻ ζ : TauCeti.CoordinateSpace d,
        (closedBall (0 : TauCeti.CoordinateSpace d) (n : ℝ)).indicator
          (fun ζ ↦ ‖gfun ζ‖ₑ ^ (2 : ℝ)) ζ ≤ ENNReal.ofReal (B ^ 2) := by
    intro n
    have hsq : ∫⁻ ζ : TauCeti.CoordinateSpace d,
        ‖(ballWeightLp (n : ℝ) θ w : TauCeti.CoordinateSpace d → ℂ) ζ‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (B ^ 2) := by
      have hle : ‖ballWeightLp (n : ℝ) θ w‖ ^ 2 ≤ B ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hball (n : ℝ)) 2
      rw [l2_norm_sq_eq_integral_norm_sq] at hle
      have hint : Integrable (fun ζ : TauCeti.CoordinateSpace d ↦
          ‖(ballWeightLp (n : ℝ) θ w : TauCeti.CoordinateSpace d → ℂ) ζ‖ ^ 2) := by
        simpa [Real.rpow_two] using
          (Lp.memLp (ballWeightLp (n : ℝ) θ w)).integrable_norm_rpow
            two_ne_zero ENNReal.ofNat_ne_top
      have heq : (∫⁻ ζ : TauCeti.CoordinateSpace d,
          ‖(ballWeightLp (n : ℝ) θ w : TauCeti.CoordinateSpace d → ℂ) ζ‖ₑ ^ (2 : ℝ)) =
          ENNReal.ofReal (∫ ζ : TauCeti.CoordinateSpace d,
            ‖(ballWeightLp (n : ℝ) θ w : TauCeti.CoordinateSpace d → ℂ) ζ‖ ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
        refine lintegral_congr fun ζ ↦ ?_
        rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [heq]
      exact ENNReal.ofReal_le_ofReal hle
    refine (le_of_eq ?_).trans hsq
    refine lintegral_congr_ae ?_
    filter_upwards [hmatch n] with ζ hζ
    rw [hζ]
    by_cases hx : ζ ∈ closedBall (0 : TauCeti.CoordinateSpace d) (n : ℝ)
    · simp only [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx, eNorm_zero, ENNReal.zero_rpow_of_pos zero_lt_two]
  have hlint :
      ∫⁻ ζ : TauCeti.CoordinateSpace d, ‖gfun ζ‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (B ^ 2) := by
    have hsup : (fun ζ : TauCeti.CoordinateSpace d ↦ ‖gfun ζ‖ₑ ^ (2 : ℝ)) =
        fun ζ ↦ ⨆ n : ℕ, (closedBall (0 : TauCeti.CoordinateSpace d) (n : ℝ)).indicator
          (fun ζ ↦ ‖gfun ζ‖ₑ ^ (2 : ℝ)) ζ := by
      ext ζ
      refine le_antisymm ?_ (iSup_le fun n ↦ Set.indicator_le_self _ _ ζ)
      refine le_iSup_of_le ⌈‖ζ‖⌉₊ ?_
      rw [Set.indicator_of_mem (by rw [mem_closedBall, dist_zero_right]; exact Nat.le_ceil ‖ζ‖)]
    rw [hsup, lintegral_iSup']
    · exact iSup_le hmono
    · intro n; exact (hgmeas.eNorm.pow_const _).indicator measurableSet_closedBall
    · refine .of_forall fun ζ n m hnm ↦ ?_
      dsimp only
      by_cases hx : ζ ∈ closedBall (0 : TauCeti.CoordinateSpace d) (n : ℝ)
      · have hx' : ζ ∈ closedBall (0 : TauCeti.CoordinateSpace d) (m : ℝ) := by
          rw [mem_closedBall] at hx ⊢; exact hx.trans (Nat.cast_le.mpr hnm)
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
      · rw [Set.indicator_of_notMem hx]; exact bot_le
  have hmemLp : MemLp gfun 2 volume := by
    rw [memLp_iff,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hgmeas]
    simp only [ENNReal.toReal_ofNat, one_div]
    calc (∫⁻ ζ, ‖gfun ζ‖ₑ ^ (2 : ℝ)) ^ (2⁻¹ : ℝ)
        ≤ (ENNReal.ofReal (B ^ 2)) ^ (2⁻¹ : ℝ) := ENNReal.rpow_le_rpow hlint (by norm_num)
      _ < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  refine ⟨hmemLp.toLp gfun, hmemLp.coeFn_toLp, ?_⟩
  rw [Lp.norm_def, eLpNorm_congr_ae hmemLp.coeFn_toLp,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hgmeas]
  simp only [ENNReal.toReal_ofNat, one_div]
  have h1 : (∫⁻ ζ, ‖gfun ζ‖ₑ ^ (2 : ℝ)) ^ (2⁻¹ : ℝ) ≤ ENNReal.ofReal B := by
    calc (∫⁻ ζ, ‖gfun ζ‖ₑ ^ (2 : ℝ)) ^ (2⁻¹ : ℝ)
        ≤ (ENNReal.ofReal (B ^ 2)) ^ (2⁻¹ : ℝ) := ENNReal.rpow_le_rpow hlint (by norm_num)
      _ = ENNReal.ofReal ((B ^ 2) ^ (2⁻¹ : ℝ)) :=
          ENNReal.ofReal_rpow_of_nonneg (sq_nonneg B) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      _ = ENNReal.ofReal B := by
          rw [← Real.rpow_natCast B 2, ← Real.rpow_mul hB]; norm_num
  exact ((ENNReal.toReal_le_toReal
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (lt_of_le_of_lt hlint ENNReal.ofReal_lt_top).ne).ne
    ENNReal.ofReal_ne_top).mpr h1).trans_eq (ENNReal.toReal_ofReal hB)

/-- Concrete Sobolev interpolation for operators on Schwartz space: if `T` maps `𝓢(ℝᵈ, ℂ)`
linearly into functions with `T u` in `H^{k - m}` and `H^{k + 1 - m}` bounded by `M₀ ‖u‖_{H^k}`
and `M₁ ‖u‖_{H^{k+1}}`, then for every `s ∈ [k, k + 1]` and `u ∈ 𝓢`,
`‖T u‖_{H^{s - m}} ≤ M₀ ^ (k + 1 - s) * M₁ ^ (s - k) * ‖u‖_{H^s}`. -/
theorem sobolev_interpolation_of_int
    (T : 𝓢(TauCeti.CoordinateSpace d, ℂ) →ₗ[ℂ] (TauCeti.CoordinateSpace d → ℂ))
    (k : ℤ) (m : ℝ) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hTmeas : ∀ u, AEStronglyMeasurable (T u) volume)
    (h0 : ∀ u : 𝓢(TauCeti.CoordinateSpace d, ℂ),
      ∃ f : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)),
        (f : TauCeti.CoordinateSpace d → ℂ) =ᵐ[volume]
          (fun ζ ↦ (((1 + ‖ζ‖ ^ 2) ^ (((k : ℝ) - m) / 2) : ℝ) : ℂ) * T u ζ) ∧
        ‖f‖ ≤ M₀ * ‖sobolevLp (k : ℝ) u‖)
    (h1 : ∀ u : 𝓢(TauCeti.CoordinateSpace d, ℂ),
      ∃ f : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)),
        (f : TauCeti.CoordinateSpace d → ℂ) =ᵐ[volume]
          (fun ζ ↦ (((1 + ‖ζ‖ ^ 2) ^ (((k : ℝ) + 1 - m) / 2) : ℝ) : ℂ) * T u ζ) ∧
        ‖f‖ ≤ M₁ * ‖sobolevLp ((k : ℝ) + 1) u‖)
    {s : ℝ} (hs0 : (k : ℝ) ≤ s) (hs1 : s ≤ (k : ℝ) + 1)
    (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    ∃ f : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)),
      (f : TauCeti.CoordinateSpace d → ℂ) =ᵐ[volume]
        (fun ζ ↦ (((1 + ‖ζ‖ ^ 2) ^ ((s - m) / 2) : ℝ) : ℂ) * T u ζ) ∧
      ‖f‖ ≤ M₀ ^ ((k : ℝ) + 1 - s) * M₁ ^ (s - (k : ℝ)) * ‖sobolevLp s u‖ := by
  obtain ⟨S₀, hS₀, hS₀_apply⟩ := exists_sobolev_extension T m (k : ℝ) M₀ hM₀ h0
  obtain ⟨S₁, hS₁, hS₁_apply⟩ := exists_sobolev_extension T m ((k : ℝ) + 1) M₁ hM₁ h1
  let wInvOp := mulBoundedLp
    (fun x : TauCeti.CoordinateSpace d ↦ (((1 + ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ))
    ((Complex.continuous_ofReal.comp ((continuous_const.add (continuous_norm.pow 2)).rpow_const
      fun x ↦ Or.inl (by positivity : (1 + ‖x‖ ^ 2 : ℝ) ≠ 0))).aestronglyMeasurable)
    (fun x ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖x‖]) (by norm_num))
  have hdense : DenseRange (SchwartzMap.toLpCLM ℝ (E := TauCeti.CoordinateSpace d) ℂ 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hglob : S₀.comp wInvOp = wInvOp.comp S₁ := by
    apply DFunLike.coe_injective
    refine hdense.equalizer (S₀.comp wInvOp).continuous (wInvOp.comp S₁).continuous ?_
    funext v
    have hwv : wInvOp (v.toLp 2) = (SchwartzMap.smulLeftCLM ℂ (jWeight 1 (-1)) v).toLp 2 := by
      apply Lp.ext
      filter_upwards [mulBoundedLp_coeFn _ _ _ (v.toLp 2), v.coeFn_toLp 2,
        (SchwartzMap.smulLeftCLM ℂ (jWeight 1 (-1)) v).coeFn_toLp 2] with ζ h1 h2 h3
      rw [h1, h2, h3, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_jWeight 1 (-1))]
      simp [jWeight]
    have hinv_eq : sobolevInvEmbed (k : ℝ) (SchwartzMap.smulLeftCLM ℂ (jWeight 1 (-1)) v) =
        sobolevInvEmbed ((k : ℝ) + 1) v := by
      change 𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (jWeight 1 (-(k : ℝ)))
        (SchwartzMap.smulLeftCLM ℂ (jWeight 1 (-1)) v)) =
        𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (jWeight 1 (-((k : ℝ) + 1))) v)
      congr 1; ext ζ
      simp only [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_jWeight 1 _),
        jWeight, one_smul, smul_eq_mul, ← mul_assoc]
      congr 1
      rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity)]
      congr 2; ring
    change S₀ (wInvOp (v.toLp 2)) = wInvOp (S₁ (v.toLp 2))
    apply Lp.ext
    rw [hwv]
    filter_upwards [hS₀_apply (SchwartzMap.smulLeftCLM ℂ (jWeight 1 (-1)) v),
      mulBoundedLp_coeFn _ _ _ (S₁ (v.toLp 2)), hS₁_apply v] with ζ h1 h2 h3
    rw [h1, h2, h3, hinv_eq, ← mul_assoc]
    congr 1
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity)]
    congr 2; ring
  have hcompat : ∀ (R : ℝ) (f : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d))),
      ∀ᵐ x ∂volume, (S₀ (ballWeightLp R (-1) f) : TauCeti.CoordinateSpace d → ℂ) x =
        (((1 + ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
          (S₁ (ballWeightLp R 0 f) : TauCeti.CoordinateSpace d → ℂ) x := by
    intro R f
    have hbw : ballWeightLp R (-1) f = wInvOp (ballWeightLp R 0 f) := by
      apply Lp.ext
      filter_upwards [ballWeightLp_coeFn R (-1) f,
        mulBoundedLp_coeFn _ _ _ (ballWeightLp R 0 f),
        ballWeightLp_coeFn R 0 f] with x h1 h2 h3
      rw [h1, h2, h3]
      by_cases hx : x ∈ closedBall (0 : TauCeti.CoordinateSpace d) R
      · simp only [ballWeightFn, Set.indicator_of_mem hx, zero_div, Complex.cpow_zero, one_mul]
        rw [show (-1 : ℂ) / 2 = (((-(1 : ℝ) / 2 : ℝ) : ℂ)) by push_cast; ring,
          ← Complex.ofReal_cpow (by positivity)]
      · simp [ballWeightFn, Set.indicator_of_notMem hx]
    have hEq : S₀ (ballWeightLp R (-1) f) = wInvOp (S₁ (ballWeightLp R 0 f)) := by
      rw [hbw]; exact congrFun (congrArg DFunLike.coe hglob) (ballWeightLp R 0 f)
    rw [hEq]
    exact mulBoundedLp_coeFn _ _ _ _
  set θ : ℝ := s - (k : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr hs0
  have hθ1 : θ ≤ 1 := by linarith
  have huθ : ∀ᵐ x ∂volume, (sobolevLp s u : TauCeti.CoordinateSpace d → ℂ) x =
      (((1 + ‖x‖ ^ 2) ^ (θ / 2) : ℝ) : ℂ) *
        (sobolevLp (k : ℝ) u : TauCeti.CoordinateSpace d → ℂ) x := by
    filter_upwards [sobolevLp_coeFn s u, sobolevLp_coeFn (k : ℝ) u] with x h1 h2
    rw [h1, h2, ← mul_assoc]
    congr 1
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity)]
    congr 2; simp only [θ]; ring
  have hball := weighted_L2_interpolation S₀ S₁ hM₀ hM₁ hS₀ hS₁ hcompat hθ0 hθ1 huθ
  have hS0u : (S₀ (sobolevLp (k : ℝ) u) : TauCeti.CoordinateSpace d → ℂ) =ᵐ[volume]
      fun ζ ↦ (((1 + ‖ζ‖ ^ 2) ^ (((k : ℝ) - m) / 2) : ℝ) : ℂ) * T u ζ := by
    let v : 𝓢(TauCeti.CoordinateSpace d, ℂ) :=
      SchwartzMap.smulLeftCLM ℂ (jWeight 1 (k : ℝ)) (𝓕 u)
    have hinv_u : sobolevInvEmbed (k : ℝ) v = u := by
      have h1 : SchwartzMap.smulLeftCLM ℂ (jWeight 1 (-(k : ℝ))) v = 𝓕 u := by
        ext ζ
        simp only [v, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_jWeight 1 _),
          jWeight, one_smul, smul_eq_mul, ← mul_assoc]
        have hcancel : (((1 + ‖ζ‖ ^ 2) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) *
            (((1 + ‖ζ‖ ^ 2) ^ ((k : ℝ) / 2) : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
            show -(k : ℝ) / 2 + (k : ℝ) / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
        rw [hcancel, one_mul]
      change 𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (jWeight 1 (-(k : ℝ))) v) = u
      rw [h1, FourierTransform.fourierInv_fourier_eq]
    have hv : v.toLp 2 = sobolevLp (k : ℝ) u := by
      rw [← sobolevLp_sobolevInvEmbed (k : ℝ) v, hinv_u]
    rw [← hv]
    simpa [hinv_u] using hS₀_apply v
  let gfun : TauCeti.CoordinateSpace d → ℂ :=
    fun ζ ↦ (((1 + ‖ζ‖ ^ 2) ^ ((s - m) / 2) : ℝ) : ℂ) * T u ζ
  have hgmeas : AEStronglyMeasurable gfun volume :=
    (Complex.continuous_ofReal.comp ((continuous_const.add (continuous_norm.pow 2)).rpow_const
      fun ζ ↦ Or.inl (by positivity : (1 + ‖ζ‖ ^ 2 : ℝ) ≠ 0))).aestronglyMeasurable.mul
      (hTmeas u)
  have hmatch : ∀ n : ℕ, ∀ᵐ ζ ∂volume,
      (ballWeightLp (n : ℝ) θ (S₀ (sobolevLp (k : ℝ) u)) : TauCeti.CoordinateSpace d → ℂ) ζ =
        (closedBall (0 : TauCeti.CoordinateSpace d) (n : ℝ)).indicator gfun ζ := by
    intro n
    filter_upwards [ballWeightLp_coeFn (n : ℝ) θ (S₀ (sobolevLp (k : ℝ) u)), hS0u] with ζ h1 h2
    rw [h1, h2]
    by_cases hx : ζ ∈ closedBall (0 : TauCeti.CoordinateSpace d) (n : ℝ)
    · simp only [ballWeightFn, Set.indicator_of_mem hx, ← mul_assoc, gfun]
      congr 1
      rw [show (θ : ℂ) / 2 = (((θ / 2 : ℝ) : ℂ)) by push_cast; ring,
        ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_mul,
        ← Real.rpow_add (by positivity)]
      congr 2; simp only [θ]; ring
    · simp only [ballWeightFn, Set.indicator_of_notMem hx, zero_mul]
  have hexp : 1 - θ = (k : ℝ) + 1 - s := by simp only [θ]; ring
  simpa only [hexp, θ] using exists_Lp_of_ballWeightLp_bound gfun hgmeas
    (S₀ (sobolevLp (k : ℝ) u)) θ (M₀ ^ (1 - θ) * M₁ ^ θ * ‖sobolevLp s u‖) (by positivity)
    hball hmatch

end Interpolation

end SemiclassicalAnalysis

end Microlocal
