module

public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion

import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.L2Multiplier
import TauCeti.Analysis.Sobolev.BesselPotential.Algebra
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# Sobolev Algebra, Conjugation, `L^∞` Embedding, and Complex Power Nonlinearities on `H^s`

This module provides reusable Sobolev-space infrastructure on the Bessel-potential Sobolev spaces
`H^{s}(E, ℂ) = BesselPotentialSpace E ℂ s 2` and complex power nonlinearities:

1. The `H^{s}(E, ℂ) →L[ℂ] L²(E, ℂ)` embedding (`sobolevToLp2`), the quantitative Sobolev
   `L^∞` embedding bound for `s > dim E / 2` (`exists_eLpNorm_top_sobolevToLp2_le`), and the exact
   `H¹(E, ℂ)` norm-squared identity relating `‖u‖_{H¹}²` to `‖sobolevToLp2 u‖_{L²}²` and the
   distributional gradient along any orthonormal basis
   (`norm_sq_eq_sobolevToLp2_add_sum_lineDerivH`).
2. The `H^{s}(E, ℂ)` (`s > dim E / 2`) Banach-algebra multiplication (`sobolevMul`), isometric
   complex conjugation (`sobolevConj`), and odd-power nonlinearities `u ↦ |u|^{2α} u`
   (`sobolevPowerNonlin`) with polynomial growth, local Lipschitz estimates, and continuity.
3. The general real-exponent complex power nonlinearity `complexPowerNonlin p z = ‖z‖^{p - 1} z`
   for `p ≥ 1`, its sharp pointwise Lipschitz estimate
   `‖|z|^{p-1} z - |w|^{p-1} w‖ ≤ p (‖z‖^{p-1} + ‖w‖^{p-1}) ‖z - w‖`, and the spatial Hölder
   nonlinear estimate from `L^{p + 1}` to `L^{(p + 1) / p}` (`eLpNorm_complexPowerNonlin_sub_le`).

## Main declarations (in `PaperLib.Analysis.PDE.SchrodingerSobolev`)

* `sobolevToLp2`, `norm_sobolevToLp2_le`, `toDistr_sobolevToLp2`,
  `exists_eLpNorm_top_sobolevToLp2_le`: `H^s → L²` contraction and `H^s → L^∞` (`s > d / 2`)
  Sobolev embedding bound.
* `lineDerivH`, `toDistr_lineDerivH`, `norm_sq_eq_sobolevToLp2_add_sum_lineDerivH`: directional
  derivative `∂_v : H^{s + 1}(E, F) →L[ℂ] H^{s}(E, F)` and the exact Plancherel `H¹` norm-squared
  identity `‖u‖_{H¹}² = ‖u‖_{L²}² + (2π)⁻² ∑_i ‖∂_{b_i} u‖_{L²}²`.
* `sobolevMul`, `exists_norm_sobolevMul_le`, `sobolevConj`, `norm_sobolevConj`,
  `sobolevPowerNonlin`, `exists_norm_sobolevPowerNonlin_le`,
  `exists_norm_sobolevPowerNonlin_sub_le`, `continuous_sobolevPowerNonlin`: bundled `H^s`
  Banach-algebra product (`s > d / 2`), isometric complex conjugation, and odd-power
  nonlinearities `|u|^{2α} u`.
* `complexPowerNonlin`, `norm_complexPowerNonlin`, `norm_complexPowerNonlin_sub_le`,
  `eLpNorm_complexPowerNonlin_sub_le`: general real-exponent complex power nonlinearity
  `|z|^{p - 1} z`, sharp pointwise Lipschitz estimate, and spatial `L^{p + 1} → L^{(p + 1) / p}`
  Hölder estimate.
-/

public section

noncomputable section

open MeasureTheory Filter Topology FourierTransform TemperedDistribution TauCeti
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace LineDeriv

namespace PaperLib.Analysis.PDE.SchrodingerSobolev

/-! ### Part 1: `H^s → L²` embedding, `L^∞` embedding, and exact `H¹` norm identity -/

section SobolevAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem toLp_toLpₗᵢ_symm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (s : ℝ) (f : Lp F 2 (volume : Measure E)) :
    ((BesselPotentialSpace.toLpₗᵢ E F s 2).symm f).toLp = f := by
  rw [← BesselPotentialSpace.toLpₗᵢ_apply, LinearIsometryEquiv.apply_symm_apply]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_besselWeight (a : ℝ) :
    Continuous fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ a : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp <|
    (by fun_prop : Continuous fun ξ : E ↦ 1 + ‖ξ‖ ^ 2).rpow_const fun ξ ↦
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne'

private theorem memLp_besselWeight_sub {r s : ℝ} (h : r ≤ s) :
    MemLp (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2) : ℝ) : ℂ)) ∞ volume := by
  refine memLp_top_of_bound (continuous_besselWeight ((r - s) / 2)).aestronglyMeasurable 1
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by simp)
    (div_nonpos_of_nonpos_of_nonneg (by linarith) zero_le_two)

private theorem toLp_inclusion_eq_fourierMultiplierCLM {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {r s : ℝ} (h : r ≤ s) (u : H^{s}(E, F)) :
    (BesselPotentialSpace.inclusion h u).toLp =
      Lp.fourierMultiplierCLM F ((memLp_besselWeight_sub (E := E) h).toLp _) u.toLp := by
  have hw : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := F)
    (μ := (volume : Measure E)) (p := 2)) ?_
  simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
  rw [← (BesselPotentialSpace.inclusion h u).bessel_toDistr_eq_toLp,
    BesselPotentialSpace.toDistr_inclusion,
    ← Lp.fourierMultiplierCLM_toTemperedDistribution_eq u.toLp hw (memLp_besselWeight_sub h)]
  change besselPotential E F r u.toDistr = besselPotential E F (r - s) (u.toLp : 𝓢'(E, F))
  rw [← u.bessel_toDistr_eq_toLp, besselPotential_besselPotential_apply, add_sub_cancel]

/-- Continuous embedding `H^{s}(E, ℂ) →L[ℂ] L²(E, ℂ)` for `0 ≤ s`, obtained by composing
`BesselPotentialSpace.inclusion hs : H^{s}(E, ℂ) →L[ℂ] H^{0}(E, ℂ)` with `toLpₗᵢ E ℂ 0 2`. -/
def sobolevToLp2 {s : ℝ} (hs : 0 ≤ s) :
    H^{s}(E, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  ((BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).toContinuousLinearEquiv :
      H^{0}(E, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure E)) ∘L
    BesselPotentialSpace.inclusion hs

/-- Definitional formula for `sobolevToLp2`. -/
theorem sobolevToLp2_def {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E, ℂ)) :
    sobolevToLp2 hs u = (BesselPotentialSpace.inclusion hs u).toLp := by
  simp only [sobolevToLp2, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, BesselPotentialSpace.toLpₗᵢ_apply]

/-- The `L²` norm of `sobolevToLp2 hs u` is bounded by the `H^s` norm of `u`. -/
theorem norm_sobolevToLp2_le {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E, ℂ)) :
    ‖sobolevToLp2 hs u‖ ≤ ‖u‖ := by
  rw [sobolevToLp2_def, BesselPotentialSpace.norm_toLp_eq]
  exact BesselPotentialSpace.norm_inclusion_apply_le hs u

/-- The tempered distribution represented by `sobolevToLp2 hs u` is `u.toDistr`. -/
@[simp]
theorem toDistr_sobolevToLp2 {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E, ℂ)) :
    ((sobolevToLp2 hs u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) = u.toDistr := by
  rw [sobolevToLp2_def, ← (BesselPotentialSpace.inclusion hs u).bessel_toDistr_eq_toLp,
    besselPotential_zero, ContinuousLinearMap.id_apply, BesselPotentialSpace.toDistr_inclusion]

/-- The `L²` representative `sobolevToLp2 hs u` belongs to `MemSobolev s 2`. -/
theorem memSobolev_sobolevToLp2 {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E, ℂ)) :
    MemSobolev s 2 ((sobolevToLp2 hs u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
  rw [toDistr_sobolevToLp2]; exact u.memSobolev_toDistr

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Any order `s` exceeding half the real dimension of `E` is nonnegative. -/
theorem nonneg_of_finrank_lt_two_mul {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) :
    0 ≤ s := by
  have : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
  linarith

/-- **Quantitative Sobolev `H^s → L^∞` embedding bound** (`s > dim E / 2`): there exists `C > 0`
(depending only on `E` and `s`) such that every `u ∈ H^{s}(E, ℂ)` satisfies
`eLpNorm (sobolevToLp2 _ u) ∞ volume ≤ ENNReal.ofReal (C * ‖u‖)`. -/
theorem exists_eLpNorm_top_sobolevToLp2_le {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) :
    ∃ C > 0, ∀ u : H^{s}(E, ℂ),
      eLpNorm (sobolevToLp2 (nonneg_of_finrank_lt_two_mul hs) u) ∞ volume ≤
        ENNReal.ofReal (C * ‖u‖) := by
  obtain ⟨C, hC, hbound⟩ :=
    TemperedDistribution.exists_forall_ae_norm_le_mul_norm_toBesselPotentialSpace (E := E) (F := ℂ)
      hs
  have hs0 := nonneg_of_finrank_lt_two_mul hs
  refine ⟨C + 1, by linarith, fun u ↦ ?_⟩
  have hu : (memSobolev_sobolevToLp2 hs0 u).toBesselPotentialSpace = u :=
    BesselPotentialSpace.ext (by simp)
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [hbound (memSobolev_sobolevToLp2 hs0 u)] with x hx
  rw [hu] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg u))

/-! #### Directional derivative `lineDerivH` and exact `H¹` norm-squared identity -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_lineDerivBesselSymbol_le (v ξ : E) :
    ‖(2 * Real.pi * Complex.I) *
        (((inner ℝ ξ v * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ)‖ ≤
      2 * Real.pi * ‖v‖ := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
    mul_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ))]
  have h1 : |inner ℝ ξ v| ≤ ‖ξ‖ * ‖v‖ := abs_real_inner_le_norm ξ v
  have h2 : ‖ξ‖ * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) ≤ 1 := by
    have hsq : (‖ξ‖ * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) 2,
        ← Real.rpow_mul (by positivity), show (-1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num,
        Real.rpow_neg_one, one_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
      linarith
    exact le_of_sq_le_sq hsq zero_le_one
  calc 2 * Real.pi * (|inner ℝ ξ v| * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ))
      ≤ 2 * Real.pi * ((‖ξ‖ * ‖v‖) * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) := by gcongr
    _ = 2 * Real.pi * ‖v‖ * (‖ξ‖ * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) := by ring
    _ ≤ 2 * Real.pi * ‖v‖ * 1 := by gcongr
    _ = 2 * Real.pi * ‖v‖ := mul_one _

private theorem memLp_lineDerivBesselSymbol (v : E) :
    MemLp (fun ξ : E ↦ (2 * Real.pi * Complex.I) *
      (((inner ℝ ξ v * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ)) ∞ volume := by
  have hcont : Continuous fun ξ : E ↦ (2 * Real.pi * Complex.I) *
      (((inner ℝ ξ v * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ) := by
    refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
    exact (continuous_id.inner continuous_const).mul <|
      (by fun_prop : Continuous fun ξ : E ↦ 1 + ‖ξ‖ ^ 2).rpow_const fun ξ ↦
        Or.inl (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne'
  exact memLp_top_of_bound hcont.aestronglyMeasurable (2 * Real.pi * ‖v‖)
    (Eventually.of_forall (norm_lineDerivBesselSymbol_le v))

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

variable (F) in
/-- The **distributional directional derivative** `∂_v : H^{s}(E, F) →L[ℂ] H^{s - 1}(E, F)`,
realized via the bounded `L²` Fourier multiplier with symbol
`2π i ⟪ξ, v⟫ (1 + ‖ξ‖²)^{-1/2}` conjugated by the Bessel isometries `toLpₗᵢ`. -/
def lineDerivH (s : ℝ) (v : E) : H^{s}(E, F) →L[ℂ] H^{s - 1}(E, F) :=
  ((BesselPotentialSpace.toLpₗᵢ E F (s - 1) 2).symm.toContinuousLinearEquiv :
      Lp F 2 (volume : Measure E) →L[ℂ] H^{s - 1}(E, F)) ∘L
    Lp.fourierMultiplierCLM F ((memLp_lineDerivBesselSymbol v).toLp _) ∘L
      ((BesselPotentialSpace.toLpₗᵢ E F s 2).toContinuousLinearEquiv :
        H^{s}(E, F) →L[ℂ] Lp F 2 (volume : Measure E))

private theorem toLp_lineDerivH (s : ℝ) (v : E) (u : H^{s}(E, F)) :
    (lineDerivH F s v u).toLp =
      Lp.fourierMultiplierCLM F ((memLp_lineDerivBesselSymbol v).toLp _) u.toLp := by
  simp only [lineDerivH, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, BesselPotentialSpace.toLpₗᵢ_apply]
  exact toLp_toLpₗᵢ_symm (s - 1) _

/-- The underlying tempered distribution of `lineDerivH F s v u` is the distributional directional
derivative `∂_{v} u.toDistr`. -/
@[simp]
theorem toDistr_lineDerivH (s : ℝ) (v : E) (u : H^{s}(E, F)) :
    (lineDerivH F s v u).toDistr = ∂_{v} u.toDistr := by
  have hg : (fun x : E ↦ (((inner ℝ x v * (1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ))
      |>.HasTemperateGrowth := by
    fun_prop
  have hsymb : (fun ξ : E ↦ (2 * Real.pi * Complex.I) *
        (((inner ℝ ξ v * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ)) =
      (2 * Real.pi * Complex.I) •
        fun x : E ↦ (((inner ℝ x v * (1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ) := by
    ext ξ; rfl
  have h2 : (fun ξ : E ↦ (2 * Real.pi * Complex.I) *
        (((inner ℝ ξ v * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ)).HasTemperateGrowth := by
    rw [hsymb]; fun_prop
  have hbessel : besselPotential E F (s - 1) (lineDerivH F s v u).toDistr =
      besselPotential E F (s - 1) (∂_{v} u.toDistr) := by
    rw [(lineDerivH F s v u).bessel_toDistr_eq_toLp, toLp_lineDerivH,
      ← Lp.fourierMultiplierCLM_toTemperedDistribution_eq u.toLp h2 (memLp_lineDerivBesselSymbol v),
      ← u.bessel_toDistr_eq_toLp]
    have hcomp : besselPotential E F (s - 1) (∂_{v} u.toDistr) =
        besselPotential E F s (besselPotential E F (-1) (∂_{v} u.toDistr)) := by
      rw [besselPotential_besselPotential_apply, show -1 + s = s - 1 by ring]
    rw [hcomp, besselPotential_neg_one_lineDerivOp_eq, ContinuousLinearMap.map_smul_of_tower]
    have hcomm : besselPotential E F s
        (TemperedDistribution.fourierMultiplierCLM F
          (fun x : E ↦ (((inner ℝ x v * (1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ)) u.toDistr) =
        TemperedDistribution.fourierMultiplierCLM F
          (fun x : E ↦ (((inner ℝ x v * (1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ))
          (besselPotential E F s u.toDistr) := by
      rw [besselPotential, TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply hg
          (by fun_prop),
        mul_comm, ← TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
          (by fun_prop) hg]
    rw [hcomm, hsymb, TemperedDistribution.fourierMultiplierCLM_smul hg, smul_apply]
  simpa using congrArg (besselPotential E F (-(s - 1))) hbessel

/-- **Exact Plancherel `H¹` norm-squared identity**: for any orthonormal basis `b` of `E` and any
`u ∈ H^{1}(E, ℂ)`,
`‖u‖_{H¹}² = ‖sobolevToLp2 u‖_{L²}² + (2π)⁻² ∑_i ‖(lineDerivH ℂ 1 (b i) u).toLp‖_{L²}²`.
The factor `(2π)⁻²` reflects Mathlib's unitary Fourier normalization
`𝓕(∂_{b_i} u)(ξ) = 2π i ⟪ξ, b_i⟫ 𝓕 u(ξ)`. -/
theorem norm_sq_eq_sobolevToLp2_add_sum_lineDerivH {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (u : H^{1}(E, ℂ)) :
    ‖u‖ ^ 2 = ‖sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u‖ ^ 2 +
      (2 * Real.pi) ^ (-2 : ℤ) * ∑ i : ι, ‖(lineDerivH ℂ 1 (b i) u).toLp‖ ^ 2 := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hu_L2 (f : Lp ℂ 2 (volume : Measure E)) :
      ‖f‖ ^ 2 = ∫ ξ : E, ‖(𝓕 f : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
    have hnorm : ‖f‖ = ‖(𝓕 f : Lp ℂ 2 (volume : Measure E))‖ :=
      ((Lp.fourierTransformₗᵢ E ℂ).norm_map f).symm
    have hre (x : ℝ) : (((x : ℂ) ^ 2).re) = x ^ 2 := by norm_cast
    have hin : ((@inner ℂ (Lp ℂ 2 (volume : Measure E)) _ (𝓕 f) (𝓕 f))).re =
        ‖(𝓕 f : Lp ℂ 2 (volume : Measure E))‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, hre]
    rw [hnorm, ← hin, L2.inner_def, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝓕 f) (𝓕 f))]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    simp [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K, hre]
  have hu_norm : ‖u‖ ^ 2 = ∫ ξ : E, ‖(𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
    rw [← BesselPotentialSpace.norm_toLp_eq, hu_L2]
  have hF0 : (𝓕 (sobolevToLp2 h01 u) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((-1 / 2 : ℝ)) : ℝ) : ℂ) *
        (𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ := by
    rw [sobolevToLp2_def, toLp_inclusion_eq_fourierMultiplierCLM h01,
      Lp.fourier_fourierMultiplierCLM]
    filter_upwards [Lp.coeFn_lpSMul (r := 2) ((memLp_besselWeight_sub (E := E) h01).toLp _)
        (𝓕 u.toLp),
      (memLp_besselWeight_sub (E := E) h01).coeFn_toLp] with ξ h1 h2
    rw [h1, Pi.smul_apply', h2, smul_eq_mul, show ((0 : ℝ) - 1) / 2 = -1 / 2 by norm_num]
  have hFd (i : ι) : (𝓕 (lineDerivH ℂ 1 (b i) u).toLp : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ ((2 * Real.pi * Complex.I) *
        (((inner ℝ ξ (b i) * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ)) *
        (𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ := by
    rw [toLp_lineDerivH, Lp.fourier_fourierMultiplierCLM]
    filter_upwards [Lp.coeFn_lpSMul (r := 2) ((memLp_lineDerivBesselSymbol (b i)).toLp _)
        (𝓕 u.toLp),
      (memLp_lineDerivBesselSymbol (b i)).coeFn_toLp] with ξ h1 h2
    rw [h1, Pi.smul_apply', h2, smul_eq_mul]
  have hint_L2 (f : Lp ℂ 2 (volume : Measure E)) : Integrable (fun ξ : E ↦ ‖f ξ‖ ^ 2) :=
    (L2.integrable_inner (𝕜 := ℂ) f f).re.congr (Eventually.of_forall fun ξ ↦ by
      simp [inner_self_eq_norm_sq_to_K, RCLike.re_to_complex]; norm_cast)
  have hint_0 := hint_L2 (𝓕 (sobolevToLp2 h01 u) : Lp ℂ 2 (volume : Measure E))
  have hint_d (i : ι) := hint_L2 (𝓕 (lineDerivH ℂ 1 (b i) u).toLp : Lp ℂ 2 (volume : Measure E))
  rw [hu_norm, hu_L2 (sobolevToLp2 h01 u)]
  simp_rw [hu_L2 (lineDerivH ℂ 1 (b _) u).toLp]
  rw [← integral_finsetSum Finset.univ (fun i _ ↦ hint_d i), ← integral_const_mul,
    ← integral_add hint_0 ((integrable_finsetSum Finset.univ fun i _ ↦ hint_d i).const_mul _)]
  refine integral_congr_ae ?_
  filter_upwards [hF0, ae_all_iff.2 hFd] with ξ h0 hd
  rw [h0]
  simp_rw [hd]
  have hwt_sq : ((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) ^ 2 = (1 + ‖ξ‖ ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
      show (-1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h1_pos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  have hterm (i : ι) :
      ‖(2 * Real.pi * Complex.I) *
          (((inner ℝ ξ (b i) * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) : ℝ) : ℂ) *
          (𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 =
        (2 * Real.pi) ^ 2 * (inner ℝ ξ (b i)) ^ 2 * (1 + ‖ξ‖ ^ 2)⁻¹ *
          ‖(𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real,
      Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)),
      mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, hwt_sq]
    ring
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
  have hsum : ∑ i : ι, (inner ℝ ξ (b i)) ^ 2 = ‖ξ‖ ^ 2 := by
    simpa only [real_inner_comm ξ] using b.sum_sq_inner_right ξ
  rw [hsum, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)),
    hwt_sq, zpow_neg, zpow_two]
  field_simp [h2pi_ne, h1_pos.ne']

/-! ### Part 2: `H^s(E, ℂ)` Banach-algebra product, conjugation, and odd-power nonlinearity -/

/-- Pointwise multiplication on `H^{s}(E, ℂ)` for `s > dim E / 2`, lifting
`TemperedDistribution.MemSobolev.mul` to Mathlib's bundled `BesselPotentialSpace`. -/
def sobolevMul {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) (u v : H^{s}(E, ℂ)) : H^{s}(E, ℂ) :=
  ((memSobolev_sobolevToLp2 (nonneg_of_finrank_lt_two_mul hs) u).mul hs
    (memSobolev_sobolevToLp2 (nonneg_of_finrank_lt_two_mul hs) v)).toBesselPotentialSpace

/-- The underlying `L²` representative of `sobolevMul hs u v` is almost everywhere the pointwise
product of `sobolevToLp2 _ u` and `sobolevToLp2 _ v`. -/
theorem sobolevToLp2_sobolevMul {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) (u v : H^{s}(E, ℂ)) :
    (sobolevToLp2 (nonneg_of_finrank_lt_two_mul hs) (sobolevMul hs u v) : E → ℂ) =ᵐ[volume]
      fun x ↦ sobolevToLp2 (nonneg_of_finrank_lt_two_mul hs) u x *
        sobolevToLp2 (nonneg_of_finrank_lt_two_mul hs) v x := by
  have hs0 := nonneg_of_finrank_lt_two_mul hs
  have hmem := (memSobolev_sobolevToLp2 hs0 u).memLp_mul hs (sobolevToLp2 hs0 v)
  have hEq : sobolevToLp2 hs0 (sobolevMul hs u v) = hmem.toLp _ := by
    refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure E)) (p := 2)) ?_
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
    rw [toDistr_sobolevToLp2, sobolevMul, MemSobolev.toBesselPotentialSpace_toDistr]
  rw [hEq]; exact hmem.coeFn_toLp

private theorem eq_of_sobolevToLp2_ae_eq {s : ℝ} (hs : 0 ≤ s) {u v : H^{s}(E, ℂ)}
    (h : (sobolevToLp2 hs u : E → ℂ) =ᵐ[volume] (sobolevToLp2 hs v : E → ℂ)) : u = v := by
  apply BesselPotentialSpace.ext
  rw [← toDistr_sobolevToLp2 hs u, ← toDistr_sobolevToLp2 hs v, Lp.ext h]

/-- **Banach-algebra norm bound** on `H^{s}(E, ℂ)` for `s > dim E / 2`: there exists `C ≥ 0`
(depending only on `E` and `s`) such that `‖sobolevMul hs u v‖ ≤ C * ‖u‖ * ‖v‖`. -/
theorem exists_norm_sobolevMul_le {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : H^{s}(E, ℂ), ‖sobolevMul hs u v‖ ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨C, hC, hmul⟩ := exists_norm_toBesselPotentialSpace_mul_le (E := E) hs
  have hs0 := nonneg_of_finrank_lt_two_mul hs
  refine ⟨C, hC, fun u v ↦ ?_⟩
  have hu : (memSobolev_sobolevToLp2 hs0 u).toBesselPotentialSpace = u :=
    BesselPotentialSpace.ext (by simp)
  have hv : (memSobolev_sobolevToLp2 hs0 v).toBesselPotentialSpace = v :=
    BesselPotentialSpace.ext (by simp)
  simpa only [sobolevMul, hu, hv] using
    hmul (memSobolev_sobolevToLp2 hs0 u) (memSobolev_sobolevToLp2 hs0 v)

/-- Commutativity of pointwise multiplication on `H^{s}(E, ℂ)`. -/
theorem sobolevMul_comm {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) (u v : H^{s}(E, ℂ)) :
    sobolevMul hs u v = sobolevMul hs v u := by
  refine eq_of_sobolevToLp2_ae_eq (nonneg_of_finrank_lt_two_mul hs) ?_
  filter_upwards [sobolevToLp2_sobolevMul hs u v, sobolevToLp2_sobolevMul hs v u] with x h1 h2
  rw [h1, h2, mul_comm]

/-- Associativity of pointwise multiplication on `H^{s}(E, ℂ)`. -/
theorem sobolevMul_assoc {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) (u v w : H^{s}(E, ℂ)) :
    sobolevMul hs (sobolevMul hs u v) w = sobolevMul hs u (sobolevMul hs v w) := by
  refine eq_of_sobolevToLp2_ae_eq (nonneg_of_finrank_lt_two_mul hs) ?_
  filter_upwards [sobolevToLp2_sobolevMul hs (sobolevMul hs u v) w,
    sobolevToLp2_sobolevMul hs u v, sobolevToLp2_sobolevMul hs u (sobolevMul hs v w),
    sobolevToLp2_sobolevMul hs v w] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, mul_assoc]

@[simp]
theorem sobolevMul_zero_left {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) (v : H^{s}(E, ℂ)) :
    sobolevMul hs 0 v = 0 := by
  refine eq_of_sobolevToLp2_ae_eq (nonneg_of_finrank_lt_two_mul hs) ?_
  filter_upwards [sobolevToLp2_sobolevMul hs 0 v,
    Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x h1 h0
  rw [h1, map_zero, h0, Pi.zero_apply, zero_mul]

@[simp]
theorem sobolevMul_zero_right {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) (u : H^{s}(E, ℂ)) :
    sobolevMul hs u 0 = 0 := by
  rw [sobolevMul_comm, sobolevMul_zero_left]

/-- Left additivity of pointwise multiplication on `H^{s}(E, ℂ)`. -/
theorem sobolevMul_add_left {s : ℝ} (hs : Module.finrank ℝ E < 2 * s)
    (u₁ u₂ v : H^{s}(E, ℂ)) :
    sobolevMul hs (u₁ + u₂) v = sobolevMul hs u₁ v + sobolevMul hs u₂ v := by
  have hs0 := nonneg_of_finrank_lt_two_mul hs
  refine eq_of_sobolevToLp2_ae_eq hs0 ?_
  filter_upwards [sobolevToLp2_sobolevMul hs (u₁ + u₂) v,
    sobolevToLp2_sobolevMul hs u₁ v, sobolevToLp2_sobolevMul hs u₂ v,
    Lp.coeFn_add (sobolevToLp2 hs0 u₁) (sobolevToLp2 hs0 u₂),
    Lp.coeFn_add (sobolevToLp2 hs0 (sobolevMul hs u₁ v))
      (sobolevToLp2 hs0 (sobolevMul hs u₂ v))] with x h12 h1 h2 ha hb
  rw [h12, map_add, ha, Pi.add_apply, map_add, hb, Pi.add_apply, h1, h2, add_mul]

/-- Right additivity of pointwise multiplication on `H^{s}(E, ℂ)`. -/
theorem sobolevMul_add_right {s : ℝ} (hs : Module.finrank ℝ E < 2 * s)
    (u v₁ v₂ : H^{s}(E, ℂ)) :
    sobolevMul hs u (v₁ + v₂) = sobolevMul hs u v₁ + sobolevMul hs u v₂ := by
  rw [sobolevMul_comm, sobolevMul_add_left, sobolevMul_comm hs v₁, sobolevMul_comm hs v₂]

/-- Left scalar linearity of pointwise multiplication on `H^{s}(E, ℂ)`. -/
theorem sobolevMul_smul_left {s : ℝ} (hs : Module.finrank ℝ E < 2 * s)
    (c : ℂ) (u v : H^{s}(E, ℂ)) :
    sobolevMul hs (c • u) v = c • sobolevMul hs u v := by
  have hs0 := nonneg_of_finrank_lt_two_mul hs
  refine eq_of_sobolevToLp2_ae_eq hs0 ?_
  filter_upwards [sobolevToLp2_sobolevMul hs (c • u) v, sobolevToLp2_sobolevMul hs u v,
    Lp.coeFn_smul c (sobolevToLp2 hs0 u),
    Lp.coeFn_smul c (sobolevToLp2 hs0 (sobolevMul hs u v))] with x h1 h2 hs1 hs2
  rw [h1, map_smul, hs1, Pi.smul_apply, map_smul, hs2, Pi.smul_apply, h2, smul_eq_mul, smul_eq_mul,
    mul_assoc]

/-- Right scalar linearity of pointwise multiplication on `H^{s}(E, ℂ)`. -/
theorem sobolevMul_smul_right {s : ℝ} (hs : Module.finrank ℝ E < 2 * s)
    (c : ℂ) (u v : H^{s}(E, ℂ)) :
    sobolevMul hs u (c • v) = c • sobolevMul hs u v := by
  rw [sobolevMul_comm, sobolevMul_smul_left, sobolevMul_comm]

/-- Left subtraction distributivity of pointwise multiplication on `H^{s}(E, ℂ)`. -/
theorem sobolevMul_sub_left {s : ℝ} (hs : Module.finrank ℝ E < 2 * s)
    (u₁ u₂ v : H^{s}(E, ℂ)) :
    sobolevMul hs (u₁ - u₂) v = sobolevMul hs u₁ v - sobolevMul hs u₂ v := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ u₂, sobolevMul_add_left, sobolevMul_smul_left,
    neg_one_smul, ← sub_eq_add_neg]

/-- Right subtraction distributivity of pointwise multiplication on `H^{s}(E, ℂ)`. -/
theorem sobolevMul_sub_right {s : ℝ} (hs : Module.finrank ℝ E < 2 * s)
    (u v₁ v₂ : H^{s}(E, ℂ)) :
    sobolevMul hs u (v₁ - v₂) = sobolevMul hs u v₁ - sobolevMul hs u v₂ := by
  rw [sobolevMul_comm, sobolevMul_sub_left, sobolevMul_comm hs v₁, sobolevMul_comm hs v₂]

/-! #### Complex conjugation on `H^{s}(E, ℂ)` -/

private theorem star_toLp_fourier_schwartz (f : 𝓢(E, ℂ)) :
    𝓕 (star (f.toLp 2 : Lp ℂ 2 (volume : Measure E))) =
      star (Lp.compMeasurePreserving (fun ξ : E ↦ -ξ)
        (Measure.measurePreserving_neg (volume : Measure E)) (𝓕 (f.toLp 2))) := by
  have hstar_f : star (f.toLp 2 : Lp ℂ 2 (volume : Measure E)) =
      (f.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)).toLp 2 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star (f.toLp 2), f.coeFn_toLp 2,
      (f.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)).coeFn_toLp 2] with x h1 h2 h3
    simp [h1, h2, h3, SchwartzMap.postcompCLM_apply]
  rw [hstar_f, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [(𝓕 (f.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ))).coeFn_toLp 2,
    Lp.coeFn_star (Lp.compMeasurePreserving (fun ξ : E ↦ -ξ)
      (Measure.measurePreserving_neg (volume : Measure E)) ((𝓕 f).toLp 2)),
    Lp.coeFn_compMeasurePreserving ((𝓕 f).toLp 2)
      (Measure.measurePreserving_neg (volume : Measure E)),
    ((Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae_eq_comp
      ((𝓕 f).coeFn_toLp 2))] with ξ h1 h2 h3 h4
  have h4' : ((𝓕 f).toLp 2 : E → ℂ) (-ξ) = 𝓕 f (-ξ) := h4
  rw [h1, h2, Pi.star_apply, h3, Function.comp_apply, h4']
  change 𝓕 (f.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ) : E → ℂ) ξ =
    starRingEnd ℂ (𝓕 (f : E → ℂ) (-ξ))
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [SchwartzMap.postcompCLM_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    Circle.smul_def, smul_eq_mul, map_mul, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv,
    inner_neg_right, neg_neg]

private theorem fourier_star_L2 (f : Lp ℂ 2 (volume : Measure E)) :
    𝓕 (star f) =
      star (Lp.compMeasurePreserving (fun ξ : E ↦ -ξ)
        (Measure.measurePreserving_neg (volume : Measure E)) (𝓕 f)) := by
  have hneg := Measure.measurePreserving_neg (volume : Measure E)
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 2) (μ := volume) ENNReal.ofNat_ne_top)
    f ?_ fun φ ↦ star_toLp_fourier_schwartz φ
  exact isClosed_eq ((Lp.fourierTransformₗᵢ E ℂ).continuous.comp continuous_star)
    (continuous_star.comp ((Lp.isometry_compMeasurePreserving hneg).continuous.comp
      (Lp.fourierTransformₗᵢ E ℂ).continuous))

/-- Pointwise complex conjugation on `H^{s}(E, ℂ)` for any `s : ℝ`, defined on the `L²` Bessel
representative `u.toLp = J^s u` by `star u.toLp` (which commutes with the radial real Fourier
multiplier `J^s`). -/
def sobolevConj (s : ℝ) (u : H^{s}(E, ℂ)) : H^{s}(E, ℂ) :=
  (BesselPotentialSpace.toLpₗᵢ E ℂ s 2).symm (star u.toLp)

/-- The `L²` Bessel representative of `sobolevConj s u` is `star u.toLp`. -/
@[simp, grind =]
theorem toLp_sobolevConj (s : ℝ) (u : H^{s}(E, ℂ)) :
    (sobolevConj s u).toLp = star u.toLp :=
  toLp_toLpₗᵢ_symm s (star u.toLp)

/-- `sobolevConj s` is an exact isometry on `H^{s}(E, ℂ)`. -/
@[simp]
theorem norm_sobolevConj (s : ℝ) (u : H^{s}(E, ℂ)) :
    ‖sobolevConj s u‖ = ‖u‖ := by
  rw [← BesselPotentialSpace.norm_toLp_eq, toLp_sobolevConj, norm_star,
    BesselPotentialSpace.norm_toLp_eq]

@[simp]
theorem sobolevConj_zero (s : ℝ) : sobolevConj s (0 : H^{s}(E, ℂ)) = 0 := by
  apply BesselPotentialSpace.injective_toLp E ℂ s 2; simp

@[simp]
theorem sobolevConj_add (s : ℝ) (u v : H^{s}(E, ℂ)) :
    sobolevConj s (u + v) = sobolevConj s u + sobolevConj s v := by
  apply BesselPotentialSpace.injective_toLp E ℂ s 2; simp [star_add]

@[simp]
theorem sobolevConj_neg (s : ℝ) (u : H^{s}(E, ℂ)) :
    sobolevConj s (-u) = -sobolevConj s u := by
  apply BesselPotentialSpace.injective_toLp E ℂ s 2; simp

@[simp]
theorem sobolevConj_sub (s : ℝ) (u v : H^{s}(E, ℂ)) :
    sobolevConj s (u - v) = sobolevConj s u - sobolevConj s v := by
  apply BesselPotentialSpace.injective_toLp E ℂ s 2; simp [star_sub]

@[simp]
theorem sobolevConj_conj (s : ℝ) (u : H^{s}(E, ℂ)) :
    sobolevConj s (sobolevConj s u) = u := by
  apply BesselPotentialSpace.injective_toLp E ℂ s 2; simp

@[simp]
theorem sobolevConj_smul (s : ℝ) (c : ℂ) (u : H^{s}(E, ℂ)) :
    sobolevConj s (c • u) = star c • sobolevConj s u := by
  apply BesselPotentialSpace.injective_toLp E ℂ s 2; simp [star_smul]

/-- Complex conjugation commutes with Sobolev inclusions `H^s ⊆ H^r` (`r ≤ s`). -/
@[simp]
theorem inclusion_sobolevConj {r s : ℝ} (h : r ≤ s) (u : H^{s}(E, ℂ)) :
    BesselPotentialSpace.inclusion h (sobolevConj s u) =
      sobolevConj r (BesselPotentialSpace.inclusion h u) := by
  apply BesselPotentialSpace.injective_toLp E ℂ r 2
  apply (Lp.fourierTransformₗᵢ E ℂ).injective
  have hF : ∀ f : Lp ℂ 2 (volume : Measure E), (Lp.fourierTransformₗᵢ E ℂ) f = 𝓕 f := fun _ ↦ rfl
  rw [hF, hF, toLp_inclusion_eq_fourierMultiplierCLM h, toLp_sobolevConj, toLp_sobolevConj,
    toLp_inclusion_eq_fourierMultiplierCLM h, Lp.fourier_fourierMultiplierCLM,
    fourier_star_L2, fourier_star_L2, Lp.fourier_fourierMultiplierCLM]
  apply Lp.ext
  have hneg := Measure.measurePreserving_neg (volume : Measure E)
  filter_upwards [Lp.coeFn_lpSMul (r := 2) ((memLp_besselWeight_sub (E := E) h).toLp _)
      (star (Lp.compMeasurePreserving (fun ξ : E ↦ -ξ) hneg (𝓕 u.toLp))),
    (memLp_besselWeight_sub (E := E) h).coeFn_toLp,
    Lp.coeFn_star (Lp.compMeasurePreserving (fun ξ : E ↦ -ξ) hneg (𝓕 u.toLp)),
    Lp.coeFn_compMeasurePreserving (𝓕 u.toLp) hneg,
    Lp.coeFn_star (Lp.compMeasurePreserving (fun ξ : E ↦ -ξ) hneg
      (((memLp_besselWeight_sub (E := E) h).toLp _) • 𝓕 u.toLp : Lp ℂ 2 (volume : Measure E))),
    Lp.coeFn_compMeasurePreserving
      (((memLp_besselWeight_sub (E := E) h).toLp _) • 𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) hneg,
    hneg.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_lpSMul (r := 2) ((memLp_besselWeight_sub (E := E) h).toLp _) (𝓕 u.toLp)),
    hneg.quasiMeasurePreserving.ae_eq_comp ((memLp_besselWeight_sub (E := E) h).coeFn_toLp)]
    with ξ h1 h2 h3 h4 h5 h6 h7 h8
  have h7' : ((((memLp_besselWeight_sub (E := E) h).toLp _) • 𝓕 u.toLp :
      Lp ℂ 2 (volume : Measure E)) : E → ℂ) (-ξ) =
      (((memLp_besselWeight_sub (E := E) h).toLp _ : E → ℂ) (-ξ)) •
        ((𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) : E → ℂ) (-ξ) := h7
  have h8' : ((memLp_besselWeight_sub (E := E) h).toLp _ : E → ℂ) (-ξ) =
      (((1 + ‖-ξ‖ ^ 2) ^ ((r - s) / 2) : ℝ) : ℂ) := h8
  simp only [h1, h2, h3, h4, h5, h6, Pi.smul_apply', Pi.star_apply, Function.comp_apply,
    h7', h8', smul_eq_mul, map_mul, Complex.star_def, Complex.conj_ofReal, norm_neg]

/-- For `0 ≤ s`, `sobolevToLp2 hs (sobolevConj s u)` agrees almost everywhere with pointwise
complex conjugation `x ↦ star (sobolevToLp2 hs u x)`. -/
theorem sobolevToLp2_sobolevConj {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E, ℂ)) :
    (sobolevToLp2 hs (sobolevConj s u) : E → ℂ) =ᵐ[volume]
      fun x ↦ star (sobolevToLp2 hs u x) := by
  rw [sobolevToLp2_def, inclusion_sobolevConj, toLp_sobolevConj, ← sobolevToLp2_def]
  exact Lp.coeFn_star (sobolevToLp2 hs u)

/-- Continuity of `sobolevConj s` on `H^{s}(E, ℂ)`. -/
theorem continuous_sobolevConj (s : ℝ) : Continuous (sobolevConj (E := E) s) := by
  refine continuous_iff_continuousAt.2 fun u ↦ Metric.continuousAt_iff.2 fun ε hε ↦ ⟨ε, hε, ?_⟩
  intro v hv
  rwa [dist_eq_norm, ← sobolevConj_sub, norm_sobolevConj, ← dist_eq_norm]

/-! #### Odd-power nonlinearity `|u|^{2α} u` on `H^{s}(E, ℂ)` (`s > d / 2`) -/

/-- Auxiliary power `(u * conj u)^α * u` constructed iteratively via `sobolevMul` and
`sobolevConj`. For `α = 0` this is `u`, and `sobolevPowerNonlin hs (α + 1) u =
sobolevMul hs (sobolevMul hs u (sobolevConj s u)) (sobolevPowerNonlin hs α u)`. -/
def sobolevPowerNonlin {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) :
    ℕ → H^{s}(E, ℂ) → H^{s}(E, ℂ)
  | 0, u => u
  | α + 1, u => sobolevMul hs (sobolevMul hs u (sobolevConj s u)) (sobolevPowerNonlin hs α u)

/-- At `α = 0`, `sobolevPowerNonlin hs 0 u = u`. -/
@[simp, grind =]
theorem sobolevPowerNonlin_zero_exponent {s : ℝ} (hs : Module.finrank ℝ E < 2 * s)
    (u : H^{s}(E, ℂ)) :
    sobolevPowerNonlin hs 0 u = u := by rfl

/-- Recursive step `sobolevPowerNonlin hs (α + 1) u = (u * conj u) * sobolevPowerNonlin hs α u`. -/
theorem sobolevPowerNonlin_succ {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) (α : ℕ)
    (u : H^{s}(E, ℂ)) :
    sobolevPowerNonlin hs (α + 1) u =
      sobolevMul hs (sobolevMul hs u (sobolevConj s u)) (sobolevPowerNonlin hs α u) := by rfl

/-- `sobolevPowerNonlin hs α` vanishes at `0`. -/
@[simp]
theorem sobolevPowerNonlin_zero {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) (α : ℕ) :
    sobolevPowerNonlin hs α (0 : H^{s}(E, ℂ)) = 0 := by
  cases α with
  | zero => exact sobolevPowerNonlin_zero_exponent hs 0
  | succ α => simp [sobolevPowerNonlin_succ]

/-- The `L²` representative of `sobolevPowerNonlin hs α u` agrees almost everywhere with
`x ↦ (‖u(x)‖ ^ 2) ^ α * u(x) = |u(x)|^{2α} u(x)`. -/
theorem sobolevToLp2_sobolevPowerNonlin {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) (α : ℕ)
    (u : H^{s}(E, ℂ)) :
    (sobolevToLp2 (nonneg_of_finrank_lt_two_mul hs) (sobolevPowerNonlin hs α u) : E → ℂ) =ᵐ[volume]
      fun x ↦ (((‖sobolevToLp2 (nonneg_of_finrank_lt_two_mul hs) u x‖ ^ 2 : ℝ) : ℂ) ^ α) *
        sobolevToLp2 (nonneg_of_finrank_lt_two_mul hs) u x := by
  induction α with
  | zero => exact Eventually.of_forall fun x ↦ by simp
  | succ α ih =>
    have hs0 := nonneg_of_finrank_lt_two_mul hs
    filter_upwards [sobolevToLp2_sobolevMul hs (sobolevMul hs u (sobolevConj s u))
        (sobolevPowerNonlin hs α u),
      sobolevToLp2_sobolevMul hs u (sobolevConj s u),
      sobolevToLp2_sobolevConj hs0 u, ih] with x h1 h2 h3 h4
    rw [sobolevPowerNonlin_succ, h1, h2, h3, h4, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← mul_assoc, ← pow_succ']

private theorem norm_sobolevPowerNonlin_le_of_mul_bound {s M : ℝ} (hs : Module.finrank ℝ E < 2 * s)
    (hM : 0 ≤ M) (hmul : ∀ u v : H^{s}(E, ℂ), ‖sobolevMul hs u v‖ ≤ M * ‖u‖ * ‖v‖)
    (α : ℕ) (u : H^{s}(E, ℂ)) :
    ‖sobolevPowerNonlin hs α u‖ ≤ M ^ (2 * α) * ‖u‖ ^ (2 * α + 1) := by
  induction α with
  | zero => simp
  | succ α ih =>
    rw [sobolevPowerNonlin_succ]
    have hmod : ‖sobolevMul hs u (sobolevConj s u)‖ ≤ M * ‖u‖ ^ 2 := by
      calc ‖sobolevMul hs u (sobolevConj s u)‖
          ≤ M * ‖u‖ * ‖sobolevConj s u‖ := hmul u (sobolevConj s u)
        _ = M * ‖u‖ ^ 2 := by rw [norm_sobolevConj]; ring
    calc ‖sobolevMul hs (sobolevMul hs u (sobolevConj s u)) (sobolevPowerNonlin hs α u)‖
        ≤ M * ‖sobolevMul hs u (sobolevConj s u)‖ * ‖sobolevPowerNonlin hs α u‖ := hmul _ _
      _ ≤ M * (M * ‖u‖ ^ 2) * (M ^ (2 * α) * ‖u‖ ^ (2 * α + 1)) := by gcongr
      _ = M ^ (2 * (α + 1)) * ‖u‖ ^ (2 * (α + 1) + 1) := by ring

/-- **Polynomial growth estimate** for `sobolevPowerNonlin hs α` on `H^{s}(E, ℂ)` (`s > d / 2`):
there exists `C ≥ 0` such that `‖F_α(u)‖ ≤ C * ‖u‖ ^ (2 * α + 1)` for all `u ∈ H^{s}(E, ℂ)`. -/
theorem exists_norm_sobolevPowerNonlin_le {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) (α : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H^{s}(E, ℂ), ‖sobolevPowerNonlin hs α u‖ ≤ C * ‖u‖ ^ (2 * α + 1) := by
  obtain ⟨M, hM, hmul⟩ := exists_norm_sobolevMul_le (E := E) hs
  exact ⟨M ^ (2 * α), pow_nonneg hM _, fun u ↦
    norm_sobolevPowerNonlin_le_of_mul_bound hs hM hmul α u⟩

/-- **Local Lipschitz estimate** for `sobolevPowerNonlin hs α` on `H^{s}(E, ℂ)` (`s > d / 2`):
there exists `C ≥ 0` such that
`‖F_α(u) - F_α(v)‖ ≤ C * (max ‖u‖ ‖v‖) ^ (2 * α) * ‖u - v‖` for all `u, v ∈ H^{s}(E, ℂ)`. -/
theorem exists_norm_sobolevPowerNonlin_sub_le {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) (α : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : H^{s}(E, ℂ),
      ‖sobolevPowerNonlin hs α u - sobolevPowerNonlin hs α v‖ ≤
        C * (max ‖u‖ ‖v‖) ^ (2 * α) * ‖u - v‖ := by
  obtain ⟨M, hM, hmul⟩ := exists_norm_sobolevMul_le (E := E) hs
  refine ⟨((2 * α + 1 : ℕ) : ℝ) * M ^ (2 * α), by positivity, fun u v ↦ ?_⟩
  set R := max ‖u‖ ‖v‖
  have huR : ‖u‖ ≤ R := le_max_left _ _
  have hvR : ‖v‖ ≤ R := le_max_right _ _
  induction α with
  | zero => simp
  | succ α ih =>
    rw [sobolevPowerNonlin_succ, sobolevPowerNonlin_succ]
    set a := sobolevMul hs u (sobolevConj s u)
    set b := sobolevMul hs v (sobolevConj s v)
    set p := sobolevPowerNonlin hs α u
    set q := sobolevPowerNonlin hs α v
    have hsplit : sobolevMul hs a p - sobolevMul hs b q =
        sobolevMul hs a (p - q) + sobolevMul hs (a - b) q := by
      rw [sobolevMul_sub_right, sobolevMul_sub_left]; abel
    have ha : ‖a‖ ≤ M * R ^ 2 := by
      calc ‖sobolevMul hs u (sobolevConj s u)‖
          ≤ M * ‖u‖ * ‖sobolevConj s u‖ := hmul u (sobolevConj s u)
        _ = M * ‖u‖ ^ 2 := by rw [norm_sobolevConj]; ring
        _ ≤ M * R ^ 2 := by gcongr
    have hab : ‖a - b‖ ≤ 2 * M * R * ‖u - v‖ := by
      have hsplit_ab : a - b =
          sobolevMul hs (u - v) (sobolevConj s u) + sobolevMul hs v (sobolevConj s (u - v)) := by
        simp only [a, b, sobolevMul_sub_left, sobolevConj_sub, sobolevMul_sub_right]; abel
      rw [hsplit_ab]
      calc ‖sobolevMul hs (u - v) (sobolevConj s u) + sobolevMul hs v (sobolevConj s (u - v))‖
          ≤ ‖sobolevMul hs (u - v) (sobolevConj s u)‖ +
              ‖sobolevMul hs v (sobolevConj s (u - v))‖ := norm_add_le _ _
        _ ≤ M * ‖u - v‖ * ‖sobolevConj s u‖ + M * ‖v‖ * ‖sobolevConj s (u - v)‖ := by
              gcongr <;> exact hmul _ _
        _ = M * ‖u‖ * ‖u - v‖ + M * ‖v‖ * ‖u - v‖ := by simp only [norm_sobolevConj]; ring
        _ ≤ M * R * ‖u - v‖ + M * R * ‖u - v‖ := by gcongr
        _ = 2 * M * R * ‖u - v‖ := by ring
    have hq : ‖q‖ ≤ M ^ (2 * α) * R ^ (2 * α + 1) :=
      (norm_sobolevPowerNonlin_le_of_mul_bound hs hM hmul α v).trans (by gcongr)
    rw [hsplit]
    calc ‖sobolevMul hs a (p - q) + sobolevMul hs (a - b) q‖
        ≤ ‖sobolevMul hs a (p - q)‖ + ‖sobolevMul hs (a - b) q‖ := norm_add_le _ _
      _ ≤ M * ‖a‖ * ‖p - q‖ + M * ‖a - b‖ * ‖q‖ := by gcongr <;> exact hmul _ _
      _ ≤ M * (M * R ^ 2) * (((2 * α + 1 : ℕ) : ℝ) * M ^ (2 * α) * R ^ (2 * α) * ‖u - v‖) +
            M * (2 * M * R * ‖u - v‖) * (M ^ (2 * α) * R ^ (2 * α + 1)) := by gcongr
      _ = ((2 * (α + 1) + 1 : ℕ) : ℝ) * M ^ (2 * (α + 1)) * R ^ (2 * (α + 1)) * ‖u - v‖ := by
            push_cast; ring

/-- **Continuity** of the odd-power nonlinearity `u ↦ |u|^{2α} u` on `H^{s}(E, ℂ)` (`s > d / 2`). -/
theorem continuous_sobolevPowerNonlin {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) (α : ℕ) :
    Continuous (sobolevPowerNonlin (E := E) hs α) := by
  obtain ⟨C, hC, hlip⟩ := exists_norm_sobolevPowerNonlin_sub_le (E := E) hs α
  refine continuous_iff_continuousAt.2 fun u ↦ Metric.continuousAt_iff.2 fun ε hε ↦ ?_
  set K : ℝ := C * (‖u‖ + 1) ^ (2 * α) + 1
  have hK : 0 < K := by positivity
  refine ⟨min 1 (ε / K), lt_min zero_lt_one (div_pos hε hK), fun {v} hv ↦ ?_⟩
  rw [dist_eq_norm] at hv ⊢
  have hv1 : ‖v - u‖ < 1 := hv.trans_le (min_le_left _ _)
  have hvε : ‖v - u‖ < ε / K := hv.trans_le (min_le_right _ _)
  have hmax : max ‖v‖ ‖u‖ ≤ ‖u‖ + 1 := max_le
    (by calc ‖v‖ = ‖(v - u) + u‖ := by rw [sub_add_cancel]
          _ ≤ ‖v - u‖ + ‖u‖ := norm_add_le _ _
          _ ≤ ‖u‖ + 1 := by linarith) (by linarith)
  calc ‖sobolevPowerNonlin hs α v - sobolevPowerNonlin hs α u‖
      ≤ C * (max ‖v‖ ‖u‖) ^ (2 * α) * ‖v - u‖ := hlip v u
    _ ≤ C * (‖u‖ + 1) ^ (2 * α) * ‖v - u‖ := by gcongr
    _ ≤ K * ‖v - u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hvε hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

end SobolevAlgebra

/-! ### Part 3: Complex power nonlinearity `|z|^{p - 1} z` and spatial `L^{r'}` Hölder bound -/

section ComplexPowerNonlin

/-- The gauge-invariant complex power nonlinearity `z ↦ ‖z‖^{p - 1} z` on `ℂ` for real exponent
`p : ℝ` (primarily used for `p ≥ 1`, where `‖complexPowerNonlin p z‖ = ‖z‖ ^ p`). -/
def complexPowerNonlin (p : ℝ) (z : ℂ) : ℂ :=
  ((‖z‖ ^ (p - 1) : ℝ) : ℂ) * z

/-- Definitional formula for `complexPowerNonlin`. -/
theorem complexPowerNonlin_def (p : ℝ) (z : ℂ) :
    complexPowerNonlin p z = ((‖z‖ ^ (p - 1) : ℝ) : ℂ) * z := by rfl

@[simp]
theorem complexPowerNonlin_zero (p : ℝ) : complexPowerNonlin p 0 = 0 := by
  simp [complexPowerNonlin_def]

@[simp]
theorem complexPowerNonlin_one (z : ℂ) : complexPowerNonlin 1 z = z := by
  simp [complexPowerNonlin_def]

/-- Exact modulus identity `‖complexPowerNonlin p z‖ = ‖z‖ ^ p` for every `p ≥ 1`. -/
@[simp]
theorem norm_complexPowerNonlin {p : ℝ} (hp : 1 ≤ p) (z : ℂ) :
    ‖complexPowerNonlin p z‖ = ‖z‖ ^ p := by
  rw [complexPowerNonlin_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
  rcases eq_or_ne z 0 with rfl | hz
  · have hp0 : p ≠ 0 := by linarith
    simp [Real.zero_rpow hp0]
  · have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz
    calc ‖z‖ ^ (p - 1) * ‖z‖
        = ‖z‖ ^ (p - 1) * ‖z‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ‖z‖ ^ ((p - 1) + 1) := (Real.rpow_add hpos (p - 1) 1).symm
      _ = ‖z‖ ^ p := by rw [sub_add_cancel]

/-- Continuity of `z ↦ complexPowerNonlin p z` for every `p ≥ 1`. -/
theorem continuous_complexPowerNonlin {p : ℝ} (hp : 1 ≤ p) :
    Continuous (complexPowerNonlin p) := by
  rcases hp.eq_or_lt with rfl | hp1
  · simpa only [show complexPowerNonlin 1 = id from funext complexPowerNonlin_one] using
      continuous_id
  · refine Continuous.mul ?_ continuous_id
    refine Complex.continuous_ofReal.comp ?_
    exact continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith)

/-- **Sharp pointwise Lipschitz bound for `complexPowerNonlin p`** (`p ≥ 1`):
`‖|z|^{p - 1} z - |w|^{p - 1} w‖ ≤ p * (‖z‖ ^ (p - 1) + ‖w‖ ^ (p - 1)) * ‖z - w‖`. -/
theorem norm_complexPowerNonlin_sub_le {p : ℝ} (hp : 1 ≤ p) (z w : ℂ) :
    ‖complexPowerNonlin p z - complexPowerNonlin p w‖ ≤
      p * (‖z‖ ^ (p - 1) + ‖w‖ ^ (p - 1)) * ‖z - w‖ := by
  rcases hp.eq_or_lt with rfl | hp1
  · simp only [complexPowerNonlin_one, sub_self, Real.rpow_zero, one_mul]
    nlinarith [norm_nonneg (z - w)]
  have h1 : ∀ u v : ℂ, ‖v‖ ≤ ‖u‖ →
      ‖complexPowerNonlin p u - complexPowerNonlin p v‖ ≤
        p * (‖u‖ ^ (p - 1) + ‖v‖ ^ (p - 1)) * ‖u - v‖ := by
    intro u v hvu
    rcases eq_or_ne u 0 with rfl | hu0
    · have hv0 : v = 0 := norm_le_zero_iff.1 (by simpa using hvu)
      simp [hv0]
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu0
    have hsplit : complexPowerNonlin p u - complexPowerNonlin p v =
        ((‖u‖ ^ (p - 1) - ‖v‖ ^ (p - 1) : ℝ) : ℂ) * v +
          ((‖u‖ ^ (p - 1) : ℝ) : ℂ) * (u - v) := by
      simp only [complexPowerNonlin_def, Complex.ofReal_sub]; ring
    rw [hsplit]
    have hpow_le : (‖u‖ ^ (p - 1) - ‖v‖ ^ (p - 1)) * ‖v‖ ≤
        (p - 1) * ‖u‖ ^ (p - 1) * (‖u‖ - ‖v‖) := by
      rcases eq_or_ne v 0 with rfl | hv0
      · simp only [norm_zero, mul_zero, sub_zero]; positivity
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv0
      have hderiv : ∀ x ∈ Set.Icc ‖v‖ ‖u‖,
          HasDerivAt (fun t : ℝ ↦ t ^ (p - 1)) ((p - 1) * x ^ (p - 2)) x := fun x hx ↦ by
        have hx0 : 0 < x := lt_of_lt_of_le hv_pos hx.1
        have hd := Real.hasDerivAt_rpow_const (p := p - 1) (x := x) (Or.inl hx0.ne')
        rwa [show p - 1 - 1 = p - 2 by ring] at hd
      have hmv : ‖u‖ ^ (p - 1) - ‖v‖ ^ (p - 1) ≤
          ((p - 1) * (if p ≥ 2 then ‖u‖ ^ (p - 2) else ‖v‖ ^ (p - 2))) * (‖u‖ - ‖v‖) := by
        have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (p - 1)) (Set.Icc ‖v‖ ‖u‖) :=
          fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
        have hdiff : DifferentiableOn ℝ (fun t : ℝ ↦ t ^ (p - 1)) (Set.Ioo ‖v‖ ‖u‖) :=
          fun x hx ↦ (hderiv x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
        rcases hvu.eq_or_lt with heq | hlt
        · simp [heq]
        obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope (fun t : ℝ ↦ t ^ (p - 1)) hlt hcont hdiff
        rw [(hderiv c ⟨hc.1.le, hc.2.le⟩).deriv] at hce
        have hsub_pos : 0 < ‖u‖ - ‖v‖ := sub_pos.2 hlt
        have hEq : ‖u‖ ^ (p - 1) - ‖v‖ ^ (p - 1) = (p - 1) * c ^ (p - 2) * (‖u‖ - ‖v‖) := by
          field_simp [hsub_pos.ne'] at hce; linarith
        rw [hEq]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith)) hsub_pos.le
        split_ifs with hp2
        · exact Real.rpow_le_rpow (lt_trans hv_pos hc.1).le hc.2.le (by linarith)
        · exact Real.rpow_le_rpow_of_nonpos hv_pos hc.1.le (by linarith)
      split_ifs at hmv with hp2
      · calc (‖u‖ ^ (p - 1) - ‖v‖ ^ (p - 1)) * ‖v‖
            ≤ ((p - 1) * ‖u‖ ^ (p - 2) * (‖u‖ - ‖v‖)) * ‖u‖ := by
                have h1' : 0 ≤ ‖u‖ ^ (p - 1) - ‖v‖ ^ (p - 1) :=
                  sub_nonneg.2 (Real.rpow_le_rpow (norm_nonneg v) hvu (by linarith))
                exact mul_le_mul hmv hvu (norm_nonneg v) (by positivity)
          _ = (p - 1) * (‖u‖ ^ (p - 2) * ‖u‖ ^ (1 : ℝ)) * (‖u‖ - ‖v‖) := by
                rw [Real.rpow_one]; ring
          _ = (p - 1) * ‖u‖ ^ (p - 1) * (‖u‖ - ‖v‖) := by
                rw [← Real.rpow_add hu_pos, show p - 2 + 1 = p - 1 by ring]
      · calc (‖u‖ ^ (p - 1) - ‖v‖ ^ (p - 1)) * ‖v‖
            ≤ ((p - 1) * ‖v‖ ^ (p - 2) * (‖u‖ - ‖v‖)) * ‖v‖ :=
                mul_le_mul_of_nonneg_right hmv (norm_nonneg v)
          _ = (p - 1) * (‖v‖ ^ (p - 2) * ‖v‖ ^ (1 : ℝ)) * (‖u‖ - ‖v‖) := by
                rw [Real.rpow_one]; ring
          _ = (p - 1) * ‖v‖ ^ (p - 1) * (‖u‖ - ‖v‖) := by
                rw [← Real.rpow_add hv_pos, show p - 2 + 1 = p - 1 by ring]
          _ ≤ (p - 1) * ‖u‖ ^ (p - 1) * (‖u‖ - ‖v‖) := by
                gcongr
    have hnonneg : 0 ≤ ‖u‖ ^ (p - 1) - ‖v‖ ^ (p - 1) :=
      sub_nonneg.2 (Real.rpow_le_rpow (norm_nonneg v) hvu (by linarith))
    have hdiff_le : ‖u‖ - ‖v‖ ≤ ‖u - v‖ := norm_sub_norm_le u v
    calc ‖((‖u‖ ^ (p - 1) - ‖v‖ ^ (p - 1) : ℝ) : ℂ) * v + ((‖u‖ ^ (p - 1) : ℝ) : ℂ) * (u - v)‖
        ≤ ‖((‖u‖ ^ (p - 1) - ‖v‖ ^ (p - 1) : ℝ) : ℂ) * v‖ +
            ‖((‖u‖ ^ (p - 1) : ℝ) : ℂ) * (u - v)‖ := norm_add_le _ _
      _ = (‖u‖ ^ (p - 1) - ‖v‖ ^ (p - 1)) * ‖v‖ + ‖u‖ ^ (p - 1) * ‖u - v‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg hnonneg,
              Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg u) _)]
      _ ≤ (p - 1) * ‖u‖ ^ (p - 1) * (‖u‖ - ‖v‖) + ‖u‖ ^ (p - 1) * ‖u - v‖ := by gcongr
      _ ≤ (p - 1) * ‖u‖ ^ (p - 1) * ‖u - v‖ + ‖u‖ ^ (p - 1) * ‖u - v‖ := by gcongr
      _ = p * ‖u‖ ^ (p - 1) * ‖u - v‖ := by ring
      _ ≤ p * (‖u‖ ^ (p - 1) + ‖v‖ ^ (p - 1)) * ‖u - v‖ := by
            have : 0 ≤ ‖v‖ ^ (p - 1) := Real.rpow_nonneg (norm_nonneg v) _
            gcongr; linarith
  rcases le_total ‖w‖ ‖z‖ with h | h
  · exact h1 z w h
  · rw [norm_sub_rev, add_comm, norm_sub_rev z w]
    exact h1 w z h

/-- **Spatial Hölder estimate for `complexPowerNonlin p`** (`p > 1`): with dual exponents
`r = ENNReal.ofReal (p + 1)` and `r' = ENNReal.ofReal ((p + 1) / p)` on any measure space
`(α, μ)`, every pair of measurable functions `u, v : α → ℂ` satisfies
`‖|u|^{p - 1} u - |v|^{p - 1} v‖_{L^{r'}} ≤
p (‖u‖_{L^r}^{p - 1} + ‖v‖_{L^r}^{p - 1}) ‖u - v‖_{L^r}`.
This is the exact spatial Hölder step in `L²`- and `H¹`-subcritical NLS contractions. -/
theorem eLpNorm_complexPowerNonlin_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 1 < p) {u v : α → ℂ}
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ) :
    eLpNorm (fun x ↦ complexPowerNonlin p (u x) - complexPowerNonlin p (v x))
        (ENNReal.ofReal ((p + 1) / p)) μ ≤
      ENNReal.ofReal p *
        (eLpNorm u (ENNReal.ofReal (p + 1)) μ ^ (p - 1) +
          eLpNorm v (ENNReal.ofReal (p + 1)) μ ^ (p - 1)) *
        eLpNorm (u - v) (ENNReal.ofReal (p + 1)) μ := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hp1' : 0 < p + 1 := by linarith
  set r : ℝ≥0∞ := ENNReal.ofReal (p + 1)
  set r' : ℝ≥0∞ := ENNReal.ofReal ((p + 1) / p)
  set s : ℝ≥0∞ := ENNReal.ofReal ((p + 1) / (p - 1))
  have hs_pos : 0 < (p + 1) / (p - 1) := div_pos hp1' hp1
  have hr'_pos : 0 < (p + 1) / p := div_pos hp1' hp0
  have : ENNReal.HolderTriple s r r' := by
    refine ⟨?_⟩
    have h1 : s⁻¹ = ENNReal.ofReal ((p - 1) / (p + 1)) := by
      rw [← ENNReal.ofReal_inv_of_pos hs_pos, inv_div]
    have h2 : r⁻¹ = ENNReal.ofReal (1 / (p + 1)) := by
      rw [← ENNReal.ofReal_inv_of_pos hp1', one_div]
    have h3 : r'⁻¹ = ENNReal.ofReal (p / (p + 1)) := by
      rw [← ENNReal.ofReal_inv_of_pos hr'_pos, inv_div]
    rw [h1, h2, h3, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; field_simp [hp1'.ne']; ring
  let g : α → ℝ := fun x ↦ ‖u x‖ ^ (p - 1) + ‖v x‖ ^ (p - 1)
  have hg_meas : AEStronglyMeasurable g μ :=
    ((hu.norm.aemeasurable.pow_const (p - 1)).add
      (hv.norm.aemeasurable.pow_const (p - 1))).aestronglyMeasurable
  have hsub_meas : AEStronglyMeasurable (u - v) μ := hu.sub hv
  have hfn_meas : AEStronglyMeasurable
      (fun x ↦ complexPowerNonlin p (u x) - complexPowerNonlin p (v x)) μ :=
    ((continuous_complexPowerNonlin hp.le).comp_aestronglyMeasurable hu).sub
      ((continuous_complexPowerNonlin hp.le).comp_aestronglyMeasurable hv)
  have hpt : ∀ᵐ x ∂μ,
      ‖complexPowerNonlin p (u x) - complexPowerNonlin p (v x)‖ₑ ≤
        ‖(p * g x) * ‖(u - v) x‖‖ₑ := by
    refine Eventually.of_forall fun x ↦ ?_
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    exact ENNReal.ofReal_le_ofReal (norm_complexPowerNonlin_sub_le hp.le (u x) (v x))
  have hstep1 :
      eLpNorm (fun x ↦ complexPowerNonlin p (u x) - complexPowerNonlin p (v x)) r' μ ≤
        ENNReal.ofReal p * eLpNorm g s μ * eLpNorm (u - v) r μ := by
    calc eLpNorm (fun x ↦ complexPowerNonlin p (u x) - complexPowerNonlin p (v x)) r' μ
        ≤ eLpNorm (fun x ↦ (p * g x) * ‖(u - v) x‖) r' μ := eLpNorm_mono_eNorm_ae hfn_meas hpt
      _ = eLpNorm (p • fun x ↦ g x * ‖(u - v) x‖) r' μ := by
            congr 1; ext x; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
      _ ≤ ‖p‖ₑ * eLpNorm (fun x ↦ g x * ‖(u - v) x‖) r' μ := eLpNorm_const_smul_le
      _ = ENNReal.ofReal p * eLpNorm (fun x ↦ g x * ‖(u - v) x‖) r' μ := by
            rw [← ofReal_norm, Real.norm_of_nonneg hp0.le]
      _ ≤ ENNReal.ofReal p * (1 * eLpNorm g s μ * eLpNorm (u - v) r μ) := by
            gcongr
            exact eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := s) (q := r) (r := r')
              (fun a (b : ℂ) ↦ a * ‖b‖) 1 (continuous_fst.mul continuous_snd.norm)
              hg_meas hsub_meas (Eventually.of_forall fun x ↦ by
                rw [NNReal.coe_one, one_mul, norm_mul, norm_norm])
      _ = ENNReal.ofReal p * eLpNorm g s μ * eLpNorm (u - v) r μ := by
            rw [one_mul, mul_assoc]
  have hrpow (w : α → ℂ) (hw : AEStronglyMeasurable w μ) :
      eLpNorm (fun x ↦ ‖w x‖ ^ (p - 1)) s μ = eLpNorm w r μ ^ (p - 1) := by
    have hs_ne0 : s ≠ 0 := (ENNReal.ofReal_pos.2 hs_pos).ne'
    have hs_neT : s ≠ ∞ := ENNReal.ofReal_ne_top
    have hr_ne0 : r ≠ 0 := (ENNReal.ofReal_pos.2 hp1').ne'
    have hr_neT : r ≠ ∞ := ENNReal.ofReal_ne_top
    have hw_pow : AEStronglyMeasurable (fun x ↦ ‖w x‖ ^ (p - 1)) μ :=
      (hw.norm.aemeasurable.pow_const (p - 1)).aestronglyMeasurable
    rw [eLpNorm_eq_eLpNorm' hs_ne0 hs_neT hw_pow, eLpNorm_eq_eLpNorm' hr_ne0 hr_neT hw,
      eLpNorm', eLpNorm', ENNReal.toReal_ofReal hs_pos.le, ENNReal.toReal_ofReal hp1'.le,
      ← ENNReal.rpow_mul, show (1 / (p + 1)) * (p - 1) = 1 / ((p + 1) / (p - 1)) by
        field_simp [hp1.ne', hp1'.ne']]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp1.le, ← ENNReal.rpow_mul,
      show (p - 1) * ((p + 1) / (p - 1)) = p + 1 by field_simp [hp1.ne'], ofReal_norm]
  have hs_ge1 : (1 : ℝ≥0∞) ≤ s := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((one_le_div hp1).2 (by linarith))
  have hg_le : eLpNorm g s μ ≤ eLpNorm u r μ ^ (p - 1) + eLpNorm v r μ ^ (p - 1) := by
    calc eLpNorm g s μ
        ≤ eLpNorm (fun x ↦ ‖u x‖ ^ (p - 1)) s μ + eLpNorm (fun x ↦ ‖v x‖ ^ (p - 1)) s μ :=
            eLpNorm_add_le (f := fun x ↦ ‖u x‖ ^ (p - 1)) (g := fun x ↦ ‖v x‖ ^ (p - 1)) hs_ge1
      _ = eLpNorm u r μ ^ (p - 1) + eLpNorm v r μ ^ (p - 1) := by rw [hrpow u hu, hrpow v hv]
  exact hstep1.trans (by gcongr)

end ComplexPowerNonlin

end PaperLib.Analysis.PDE.SchrodingerSobolev
