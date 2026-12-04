module

public import PaperLib.Analysis.PDE.SchrodingerSobolev.WeightedDensity
public import PaperLib.Analysis.PDE.SchrodingerSobolev.NahasPonce

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Fourier.L2Multiplier

/-!
# Galilean Commutator, `r = 1` Weighted Persistence, and Bochner Weighted `L²` Bounds

This module establishes the distributional Galilean commutator identity for the free Schrödinger
group, unconditional `r = 1` persistence in `L²(‖x‖² dx)` on `H¹(E, ℂ)` (combining with the
fractional `0 < r < 1` Nahas--Ponce inequality across the full range `0 < r ≤ 1`), universe-
polymorphic weighted `L²` Minkowski inequalities for Bochner interval integrals, and a Gaussian
non-vacuity witness under standard Lean axioms:

1. **Distributional Galilean identity and pointwise `L²` lift**:
   temperate growth of the free Schrödinger phase `m_t(ξ) = exp(-4π² i t ‖ξ‖²)`, the exact
   commutator identity `⟪x, v⟫ (S(t) T) = S(t) (⟪x, v⟫ T - 2 i t ∂_v T)` on `𝓢'(E, ℂ)`, and its
   almost-everywhere realization `ae_eq_schrodingerPropagator_galilean` for `u ∈ H¹(E, ℂ)`.
2. **Unconditional `r = 1` and `0 < r ≤ 1` weighted `L²` persistence**:
   `weightedL2Norm_one_schrodingerPropagator_sobolevToLp2_le` on general finite-dimensional real
   inner product spaces `E`, the sharp one-dimensional variant
   `weightedL2Norm_one_schrodingerPropagator_sobolevToLp2_real_le`, and the combined `0 < r ≤ 1`
   bound `exists_weightedL2Norm_schrodingerPropagator_sobolevToLp2_le_of_le_one`.
3. **Weighted `L²` Minkowski inequalities for Bochner interval integrals and Gaussian witness**:
   `weightedL2Norm_intervalIntegral_le`, `weightedL2Norm_intervalIntegral_le_of_le`, and
   `weightedL2Norm_intervalIntegral_le_of_forall_le` via bounded spatial cutoff multipliers and
   monotone convergence, together with `exists_gaussian_galileanWeight_witness`.

## Main declarations

* `WeightedSobolev.hasTemperateGrowth_phaseSymbol_laplacianSymbol`,
  `WeightedSobolev.smulLeftCLM_fourierMultiplierCLM_phaseSymbol_laplacianSymbol`,
  `WeightedSobolev.ae_eq_schrodingerPropagator_galilean`.
* `WeightedSobolev.weightedL2Norm_one_schrodingerPropagator_sobolevToLp2_le`,
  `WeightedSobolev.weightedL2Norm_one_schrodingerPropagator_sobolevToLp2_real_le`,
  `WeightedSobolev.exists_weightedL2Norm_schrodingerPropagator_sobolevToLp2_le_of_le_one`.
* `WeightedSobolev.weightedL2Norm_intervalIntegral_le`,
  `WeightedSobolev.weightedL2Norm_intervalIntegral_le_of_le`,
  `WeightedSobolev.weightedL2Norm_intervalIntegral_le_of_forall_le`,
  `WeightedSobolev.exists_gaussian_galileanWeight_witness`.
-/

public noncomputable section

namespace WeightedSobolev

open Filter MeasureTheory Metric Set TemperedDistribution
open PaperLib.Analysis.PDE.SchrodingerSobolev
open scoped BesselPotentialSpace ENNReal FourierTransform InnerProductSpace LineDeriv NNReal Real
  SchwartzMap Topology

/-! ### Internal `ℝ≥0∞` and `eLpNorm` helpers -/

private lemma ennreal_le_of_sq_le {a b : ℝ≥0∞} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra! hlt
  have hsq_lt : b ^ 2 < a ^ 2 := by
    simpa only [ENNReal.rpow_two] using ENNReal.rpow_lt_rpow hlt (by norm_num : (0 : ℝ) < 2)
  exact not_le_of_gt hsq_lt h

private lemma ennreal_eq_of_sq_eq {a b : ℝ≥0∞} (h : a ^ 2 = b ^ 2) : a = b :=
  le_antisymm (ennreal_le_of_sq_le h.le) (ennreal_le_of_sq_le h.ge)

private lemma eLpNorm_two_sq_eq_lintegral {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] {μ : Measure E} {g : E → F} (hg : AEStronglyMeasurable g μ) :
    eLpNorm g 2 μ ^ 2 = ∫⁻ x : E, ‖g x‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg]
  simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-! ### Part 1: Temperate growth and the Galilean commutator identity -/

section GalileanCommutator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The free Schrödinger phase symbol `m_t(ξ) = exp(-4π² i t ‖ξ‖²)` has temperate growth
on `E`. -/
theorem hasTemperateGrowth_phaseSymbol_laplacianSymbol (t : ℝ) :
    (TauCeti.phaseSymbol (E := E) TauCeti.laplacianSymbol t).HasTemperateGrowth := by
  have h_eq : TauCeti.phaseSymbol (E := E) TauCeti.laplacianSymbol t =
      (fun r : ℝ ↦ Complex.exp ((r : ℂ) * Complex.I)) ∘
        fun ξ : E ↦ t * -(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) := by
    ext ξ
    simp [TauCeti.phaseSymbol_apply, TauCeti.laplacianSymbol_apply]
  rw [h_eq]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp (by fun_prop)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Directional Fréchet derivative of the Schrödinger phase symbol
`m_t(ξ) = exp(-4π² i t ‖ξ‖²)`. -/
private lemma fderiv_phaseSymbol_laplacianSymbol_apply (t : ℝ) (ξ v : E) :
    fderiv ℝ (TauCeti.phaseSymbol (E := E) TauCeti.laplacianSymbol t) ξ v =
      ((-8 * Real.pi ^ 2 * t * ⟪ξ, v⟫_ℝ : ℝ) : ℂ) * Complex.I *
        TauCeti.phaseSymbol TauCeti.laplacianSymbol t ξ := by
  let θ : E → ℝ := fun y ↦ t * -(4 * Real.pi ^ 2 * ‖y‖ ^ 2)
  have hθ : HasFDerivAt θ ((-8 * Real.pi ^ 2 * t) • innerSL ℝ ξ) ξ := by
    have hns := (hasFDerivAt_id ξ).norm_sq
    have h1 := hns.const_mul (t * -(4 * Real.pi ^ 2))
    convert h1 using 1
    · ext y; simp only [id_eq, θ]; ring
    · ext w
      simp only [smul_apply, ContinuousLinearMap.comp_id, id_eq, innerSL_apply_apply,
        smul_eq_mul]
      ring
  have hexp : HasDerivAt (fun r : ℝ ↦ Complex.exp ((r : ℂ) * Complex.I))
      (Complex.exp ((θ ξ : ℂ) * Complex.I) * Complex.I) (θ ξ) := by
    have hlin : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * Complex.I) (1 * Complex.I) (θ ξ) :=
      Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
    simpa only [one_mul] using hlin.cexp
  have hcomp : HasFDerivAt (TauCeti.phaseSymbol (E := E) TauCeti.laplacianSymbol t)
      (((1 : ℝ →L[ℝ] ℝ).smulRight (Complex.exp ((θ ξ : ℂ) * Complex.I) * Complex.I)).comp
        ((-8 * Real.pi ^ 2 * t) • innerSL ℝ ξ)) ξ := by
    have heq : TauCeti.phaseSymbol (E := E) TauCeti.laplacianSymbol t =
        (fun r : ℝ ↦ Complex.exp ((r : ℂ) * Complex.I)) ∘ θ := by
      ext y
      simp [θ, TauCeti.phaseSymbol_apply, TauCeti.laplacianSymbol_apply]
    rw [heq]
    exact hexp.hasFDerivAt.comp ξ hθ
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, smul_apply, innerSL_apply_apply, Complex.real_smul,
    TauCeti.phaseSymbol_apply, TauCeti.laplacianSymbol_apply, θ]
  ring_nf

/-- **Distributional Galilean commutator identity** on `𝓢'(E, ℂ)`:
multiplying `S(t) T` by `x ↦ ⟪x, v⟫_ℝ` equals `S(t)` applied to `⟪x, v⟫_ℝ T - 2 i t ∂_v T`. -/
theorem smulLeftCLM_fourierMultiplierCLM_phaseSymbol_laplacianSymbol
    (t : ℝ) (v : E) (T : 𝓢'(E, ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ (fun x : E ↦ (⟪x, v⟫_ℝ : ℂ))
        (TemperedDistribution.fourierMultiplierCLM ℂ
          (TauCeti.phaseSymbol (E := E) TauCeti.laplacianSymbol t) T) =
      TemperedDistribution.fourierMultiplierCLM ℂ
        (TauCeti.phaseSymbol (E := E) TauCeti.laplacianSymbol t)
        (TemperedDistribution.smulLeftCLM ℂ (fun x : E ↦ (⟪x, v⟫_ℝ : ℂ)) T -
          ((2 : ℂ) * Complex.I * (t : ℂ)) • ∂_{v} T) := by
  set m_t : E → ℂ := TauCeti.phaseSymbol (E := E) TauCeti.laplacianSymbol t
  have hm : m_t.HasTemperateGrowth := hasTemperateGrowth_phaseSymbol_laplacianSymbol t
  set w : E → ℂ := fun x ↦ (⟪x, v⟫_ℝ : ℂ)
  have hw : w.HasTemperateGrowth := by fun_prop
  have hF_mult (S : 𝓢'(E, ℂ)) :
      (𝓕 (TemperedDistribution.fourierMultiplierCLM ℂ m_t S) : 𝓢'(E, ℂ)) =
        TemperedDistribution.smulLeftCLM ℂ m_t (𝓕 S) := by
    rw [TemperedDistribution.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
  have hF_sub (A B : 𝓢'(E, ℂ)) :
      (𝓕 (A - B) : 𝓢'(E, ℂ)) = (𝓕 A : 𝓢'(E, ℂ)) - (𝓕 B : 𝓢'(E, ℂ)) := by
    rw [← FourierTransform.fourierCLM_apply (R := ℂ), map_sub,
      FourierTransform.fourierCLM_apply, FourierTransform.fourierCLM_apply]
  set c : ℂ := -(2 * (Real.pi : ℂ) * Complex.I)
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    exact neg_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  have hF_deriv (S : 𝓢'(E, ℂ)) :
      c • (𝓕 (TemperedDistribution.smulLeftCLM ℂ w S) : 𝓢'(E, ℂ)) = ∂_{v} (𝓕 S) := by
    rw [← FourierTransform.fourier_smul]
    exact (TemperedDistribution.lineDerivOp_fourier_eq S v).symm
  set lhs : 𝓢'(E, ℂ) := TemperedDistribution.smulLeftCLM ℂ w
    (TemperedDistribution.fourierMultiplierCLM ℂ m_t T)
  set rhs : 𝓢'(E, ℂ) := TemperedDistribution.fourierMultiplierCLM ℂ m_t
    (TemperedDistribution.smulLeftCLM ℂ w T - ((2 : ℂ) * Complex.I * (t : ℂ)) • ∂_{v} T)
  suffices hF_eq : c • (𝓕 lhs : 𝓢'(E, ℂ)) = c • (𝓕 rhs : 𝓢'(E, ℂ)) by
    have hF_eq' : (𝓕 lhs : 𝓢'(E, ℂ)) = (𝓕 rhs : 𝓢'(E, ℂ)) := (smul_right_inj hc_ne).mp hF_eq
    calc lhs = (𝓕⁻ (𝓕 lhs : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ)) :=
          (FourierTransform.fourierInv_fourier_eq lhs).symm
      _ = (𝓕⁻ (𝓕 rhs : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ)) := by rw [hF_eq']
      _ = rhs := FourierTransform.fourierInv_fourier_eq rhs
  dsimp only [lhs, rhs]
  rw [hF_deriv, hF_mult, TemperedDistribution.lineDerivOp_smulLeftCLM hm (𝓕 T) v,
    hF_mult, hF_sub, FourierTransform.fourier_smul,
    TemperedDistribution.fourier_lineDerivOp_eq T v, ← map_smul, smul_sub, hF_deriv T]
  have h_fderiv_eq : (fun ξ : E ↦ fderiv ℝ m_t ξ v) =
      ((-8 * (Real.pi : ℂ) ^ 2 * (t : ℂ) * Complex.I) • w) * m_t := by
    ext ξ
    simp only [m_t, w, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
      fderiv_phaseSymbol_laplacianSymbol_apply]
    push_cast
    ring
  have hcw : ((-8 * (Real.pi : ℂ) ^ 2 * (t : ℂ) * Complex.I) • w).HasTemperateGrowth := by
    dsimp only [w]
    fun_prop
  have h_lhs_term :
      TemperedDistribution.smulLeftCLM ℂ (fun ξ : E ↦ fderiv ℝ m_t ξ v) (𝓕 T) =
        TemperedDistribution.smulLeftCLM ℂ m_t
          (((-8 * (Real.pi : ℂ) ^ 2 * (t : ℂ) * Complex.I)) •
            TemperedDistribution.smulLeftCLM ℂ w (𝓕 T)) := by
    rw [h_fderiv_eq, ← TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hcw hm (𝓕 T),
      TemperedDistribution.smulLeftCLM_smul hw, smul_apply]
  have h_scalar :
      -(c * ((2 : ℂ) * Complex.I * (t : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I)) =
        -8 * (Real.pi : ℂ) ^ 2 * (t : ℂ) * Complex.I := by
    dsimp only [c]
    calc -(-(2 * (Real.pi : ℂ) * Complex.I) *
            ((2 : ℂ) * Complex.I * (t : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I))
        = 8 * (Real.pi : ℂ) ^ 2 * (t : ℂ) * (Complex.I ^ 2 * Complex.I) := by ring
      _ = -8 * (Real.pi : ℂ) ^ 2 * (t : ℂ) * Complex.I := by rw [Complex.I_sq]; ring
  rw [h_lhs_term, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul, h_scalar, map_add, add_comm]

/-- **Pointwise almost-everywhere Galilean identity** for `u ∈ H^{1}(E, ℂ)`:
if `g ∈ L²(E, ℂ)` represents `x ↦ ⟪x, v⟫_ℝ u₀(x)`, then `S(t)(g - 2 i t ∂_v u)` agrees almost
everywhere with `x ↦ ⟪x, v⟫_ℝ (S(t) u₀)(x)`. -/
theorem ae_eq_schrodingerPropagator_galilean (t : ℝ) (v : E) (u : H^{1}(E, ℂ))
    (g : Lp ℂ 2 (volume : Measure E))
    (hg : (g : E → ℂ) =ᵐ[volume]
      fun x : E ↦ (⟪x, v⟫_ℝ : ℂ) * sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u x) :
    (TauCeti.schrodingerPropagator ℂ t
        (g - ((2 : ℂ) * Complex.I * (t : ℂ)) •
          (lineDerivH ℂ 1 v u).toLp) : E → ℂ) =ᵐ[volume]
      fun x : E ↦ (⟪x, v⟫_ℝ : ℂ) *
        TauCeti.schrodingerPropagator ℂ t
          (sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u) x := by
  set u₀ : Lp ℂ 2 (volume : Measure E) := sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u
  set u_t : Lp ℂ 2 (volume : Measure E) := TauCeti.schrodingerPropagator ℂ t u₀
  set d_v : Lp ℂ 2 (volume : Measure E) := (lineDerivH ℂ 1 v u).toLp
  set lhs : Lp ℂ 2 (volume : Measure E) :=
    TauCeti.schrodingerPropagator ℂ t (g - ((2 : ℂ) * Complex.I * (t : ℂ)) • d_v)
  set w : E → ℂ := fun x ↦ (⟪x, v⟫_ℝ : ℂ)
  have hw : w.HasTemperateGrowth := by fun_prop
  have hm : (TauCeti.phaseSymbol (E := E) TauCeti.laplacianSymbol t).HasTemperateGrowth :=
    hasTemperateGrowth_phaseSymbol_laplacianSymbol t
  have hS_dist (f : Lp ℂ 2 (volume : Measure E)) :
      ((TauCeti.schrodingerPropagator ℂ t f : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
        TemperedDistribution.fourierMultiplierCLM ℂ
          (TauCeti.phaseSymbol (E := E) TauCeti.laplacianSymbol t) (f : 𝓢'(E, ℂ)) := by
    rw [TauCeti.schrodingerPropagator_def, TauCeti.phasePropagator_def,
      ← Lp.fourierMultiplierCLM_toTemperedDistribution_eq f hm
        (TauCeti.memLp_phaseSymbol TauCeti.laplacianSymbol t)]
  have hg_dist : (g : 𝓢'(E, ℂ)) = TemperedDistribution.smulLeftCLM ℂ w (u₀ : 𝓢'(E, ℂ)) := by
    ext φ
    rw [Lp.toTemperedDistribution_apply, Lp.smulLeftCLM_toTemperedDistribution_apply hw u₀ φ]
    refine integral_congr_ae ?_
    filter_upwards [hg] with x hx
    simp only [w, hx, smul_eq_mul]
  have hdv_dist : (d_v : 𝓢'(E, ℂ)) = ∂_{v} (u₀ : 𝓢'(E, ℂ)) := by
    dsimp only [d_v]
    rw [← (lineDerivH ℂ 1 v u).bessel_toDistr_eq_toLp, toDistr_lineDerivH,
      sub_self, besselPotential_zero, ContinuousLinearMap.id_apply,
      toDistr_sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u]
  have hlhs_dist :
      (lhs : 𝓢'(E, ℂ)) = TemperedDistribution.smulLeftCLM ℂ w (u_t : 𝓢'(E, ℂ)) := by
    dsimp only [lhs, u_t]
    rw [hS_dist, Lp.toTemperedDistribution_sub, Lp.toTemperedDistribution_smul,
      hg_dist, hdv_dist,
      ← smulLeftCLM_fourierMultiplierCLM_phaseSymbol_laplacianSymbol t v (u₀ : 𝓢'(E, ℂ)),
      ← hS_dist]
  have hloc : LocallyIntegrable (fun x : E ↦ w x • (u_t : E → ℂ) x) volume :=
    ((Lp.memLp u_t).locallyIntegrable one_le_two).continuous_smul hw.1.continuous
  have hae : (lhs : E → ℂ) =ᵐ[volume] fun x : E ↦ w x • (u_t : E → ℂ) x := by
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq lhs hloc fun φ ↦ ?_
    rw [hlhs_dist, Lp.smulLeftCLM_toTemperedDistribution_apply hw u_t φ]
  filter_upwards [hae] with x hx
  simpa only [w, smul_eq_mul] using hx

end GalileanCommutator

/-! ### Part 2: Unconditional `r = 1` and `0 < r ≤ 1` weighted `L²` persistence -/

section Persistence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- General orthonormal-basis bound for `weightedL2Norm 1 (schrodingerPropagator ℂ t u₀)` on
`u ∈ H^{1}(E, ℂ)`. -/
private lemma weightedL2Norm_one_schrodingerPropagator_le_add_sqrt_sum
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (t : ℝ) (u : H^{1}(E, ℂ)) :
    weightedL2Norm 1
        (TauCeti.schrodingerPropagator ℂ t
          (sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u)) ≤
      weightedL2Norm 1 (sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u) +
        ENNReal.ofReal
          (2 * |t| * Real.sqrt (∑ i : ι, ‖(lineDerivH ℂ 1 (b i) u).toLp‖ ^ 2)) := by
  set u₀ : Lp ℂ 2 (volume : Measure E) := sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u
  set u_t : Lp ℂ 2 (volume : Measure E) := TauCeti.schrodingerPropagator ℂ t u₀
  by_cases htop : weightedL2Norm 1 u₀ = ⊤
  · rw [htop, top_add]
    exact le_top
  · have hmem_coord (i : ι) :
        MemLp (fun x : E ↦ (⟪x, b i⟫_ℝ : ℂ) * (u₀ : E → ℂ) x) 2 volume := by
      have haesm : AEStronglyMeasurable
          (fun x : E ↦ (⟪x, b i⟫_ℝ : ℂ) * (u₀ : E → ℂ) x) volume :=
        (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const))
          |>.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u₀)
      rw [memLp_iff]
      have hle : eLpNorm (fun x : E ↦ (⟪x, b i⟫_ℝ : ℂ) * (u₀ : E → ℂ) x) 2 volume ≤
          weightedL2Norm 1 u₀ := by
        rw [weightedL2Norm_def]
        refine eLpNorm_mono_eNorm_ae haesm (Filter.Eventually.of_forall fun x ↦ ?_)
        rw [eNorm_mul, eNorm_smul, ← ofReal_norm (⟪x, b i⟫_ℝ : ℂ), Complex.norm_real,
          Real.norm_eq_abs, Real.rpow_one, Real.eNorm_eq_ofReal (norm_nonneg x)]
        refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
        calc |⟪x, b i⟫_ℝ| ≤ ‖x‖ * ‖b i‖ := abs_real_inner_le_norm x (b i)
          _ = ‖x‖ := by rw [b.norm_eq_one i, mul_one]
      exact hle.trans_lt (lt_top_iff_ne_top.mpr htop)
    let g : ι → Lp ℂ 2 (volume : Measure E) := fun i ↦ (hmem_coord i).toLp _
    let d : ι → Lp ℂ 2 (volume : Measure E) := fun i ↦ (lineDerivH ℂ 1 (b i) u).toLp
    let h : ι → Lp ℂ 2 (volume : Measure E) := fun i ↦
      TauCeti.schrodingerPropagator ℂ t (g i - ((2 : ℂ) * Complex.I * (t : ℂ)) • d i)
    have h_ae (i : ι) :
        (h i : E → ℂ) =ᵐ[volume] fun x : E ↦ (⟪x, b i⟫_ℝ : ℂ) * (u_t : E → ℂ) x :=
      ae_eq_schrodingerPropagator_galilean t (b i) u (g i) (hmem_coord i).coeFn_toLp
    have h_norm_le (i : ι) : ‖h i‖ ≤ ‖g i‖ + 2 * |t| * ‖d i‖ := by
      dsimp only [h]
      rw [TauCeti.schrodingerPropagator_def, TauCeti.norm_phasePropagator_apply]
      calc ‖g i - ((2 : ℂ) * Complex.I * (t : ℂ)) • d i‖
          ≤ ‖g i‖ + ‖((2 : ℂ) * Complex.I * (t : ℂ)) • d i‖ := norm_sub_le _ _
        _ = ‖g i‖ + 2 * |t| * ‖d i‖ := by
          rw [norm_smul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
            Complex.norm_real, Real.norm_eq_abs, mul_one]
    have h_sum_sq_eq (f : Lp ℂ 2 (volume : Measure E)) (F_i : ι → Lp ℂ 2 (volume : Measure E))
        (hF : ∀ i : ι, (F_i i : E → ℂ) =ᵐ[volume]
          fun x : E ↦ (⟪x, b i⟫_ℝ : ℂ) * (f : E → ℂ) x) :
        weightedL2Norm 1 f ^ 2 = ENNReal.ofReal (∑ i : ι, ‖F_i i‖ ^ 2) := by
      rw [weightedL2Norm_sq_eq_lintegral]
      have h_pt (x : E) :
          ENNReal.ofReal (‖x‖ ^ (2 * (1 : ℝ))) * ‖f x‖ₑ ^ 2 =
            ∑ i : ι, ‖(⟪x, b i⟫_ℝ : ℂ) * f x‖ₑ ^ 2 := by
        have hb_sq : ‖x‖ ^ 2 = ∑ i : ι, ⟪x, b i⟫_ℝ ^ 2 := by
          simpa [Real.norm_eq_abs, sq_abs, real_inner_comm] using
            (b.sum_sq_norm_inner_right x).symm
        rw [mul_one, Real.rpow_two, hb_sq,
          ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ sq_nonneg _), Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [eNorm_mul, mul_pow, ← ofReal_norm (⟪x, b i⟫_ℝ : ℂ), Complex.norm_real,
          Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      simp_rw [h_pt]
      rw [lintegral_finsetSum' Finset.univ (f := fun i x ↦ ‖(⟪x, b i⟫_ℝ : ℂ) * f x‖ₑ ^ 2)
        (fun i _ ↦ (((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const))
          |>.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)).eNorm.pow_const 2)),
        ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ sq_nonneg _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h_lint : (∫⁻ x : E, ‖(⟪x, b i⟫_ℝ : ℂ) * f x‖ₑ ^ 2) =
          ∫⁻ x : E, ‖(F_i i : E → ℂ) x‖ₑ ^ 2 := by
        refine lintegral_congr_ae ?_
        filter_upwards [hF i] with x hx
        rw [hx]
      rw [h_lint, ← eLpNorm_two_sq_eq_lintegral (Lp.aestronglyMeasurable (F_i i)),
        ← Lp.eNorm_def, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    have h_ut_sq : weightedL2Norm 1 u_t ^ 2 = ENNReal.ofReal (∑ i : ι, ‖h i‖ ^ 2) :=
      h_sum_sq_eq u_t h h_ae
    have h_u0_sq : weightedL2Norm 1 u₀ ^ 2 = ENNReal.ofReal (∑ i : ι, ‖g i‖ ^ 2) :=
      h_sum_sq_eq u₀ g (fun i ↦ (hmem_coord i).coeFn_toLp)
    have h_u0_eq : weightedL2Norm 1 u₀ = ENNReal.ofReal (Real.sqrt (∑ i : ι, ‖g i‖ ^ 2)) := by
      refine ennreal_eq_of_sq_eq ?_
      rw [h_u0_sq, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    let α : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ ‖g i‖)
    let β : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ 2 * |t| * ‖d i‖)
    have hα_norm : ‖α‖ = Real.sqrt (∑ i : ι, ‖g i‖ ^ 2) := by
      simp [α, EuclideanSpace.norm_eq]
    have hβ_norm : ‖β‖ = 2 * |t| * Real.sqrt (∑ i : ι, ‖d i‖ ^ 2) := by
      simp only [β, EuclideanSpace.norm_eq, Real.norm_eq_abs]
      have h_factor : ∑ i : ι, |2 * |t| * ‖d i‖| ^ 2 =
          (2 * |t|) ^ 2 * ∑ i : ι, ‖d i‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sq_abs]
        ring
      rw [h_factor, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have h_eucl : Real.sqrt (∑ i : ι, ‖h i‖ ^ 2) ≤ ‖α‖ + ‖β‖ := by
      calc Real.sqrt (∑ i : ι, ‖h i‖ ^ 2)
          ≤ Real.sqrt (∑ i : ι, (‖g i‖ + 2 * |t| * ‖d i‖) ^ 2) := by
            refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
            exact pow_le_pow_left₀ (norm_nonneg _) (h_norm_le i) 2
        _ = ‖α + β‖ := by
            simp only [α, β, EuclideanSpace.norm_eq, PiLp.add_apply, Real.norm_eq_abs, sq_abs]
        _ ≤ ‖α‖ + ‖β‖ := norm_add_le α β
    refine ennreal_le_of_sq_le ?_
    rw [h_ut_sq, h_u0_eq, ← hα_norm, ← hβ_norm,
      ← ENNReal.ofReal_add (norm_nonneg α) (norm_nonneg β),
      ← ENNReal.ofReal_pow (add_nonneg (norm_nonneg α) (norm_nonneg β))]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∑ i : ι, ‖h i‖ ^ 2
        = Real.sqrt (∑ i : ι, ‖h i‖ ^ 2) ^ 2 :=
          (Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)).symm
      _ ≤ (‖α‖ + ‖β‖) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) h_eucl 2

/-- **Unconditional `r = 1` weighted `L²` persistence** for the free Schrödinger propagator on
`H^{1}(E, ℂ)`:
`weightedL2Norm 1 (S(t) u₀) ≤ weightedL2Norm 1 u₀ + ENNReal.ofReal (4 * π * |t| * ‖u‖)`. -/
theorem weightedL2Norm_one_schrodingerPropagator_sobolevToLp2_le
    (t : ℝ) (u : H^{1}(E, ℂ)) :
    weightedL2Norm 1
        (TauCeti.schrodingerPropagator ℂ t
          (sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u)) ≤
      weightedL2Norm 1 (sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u) +
        ENNReal.ofReal (4 * Real.pi * |t| * ‖u‖) := by
  let b := stdOrthonormalBasis ℝ E
  refine (weightedL2Norm_one_schrodingerPropagator_le_add_sqrt_sum b t u).trans ?_
  refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
  have hnorm := norm_sq_eq_sobolevToLp2_add_sum_lineDerivH b u
  set S : ℝ :=
    Real.sqrt (∑ i : Fin (Module.finrank ℝ E), ‖(lineDerivH ℂ 1 (b i) u).toLp‖ ^ 2)
  have h_sum_le :
      ∑ i : Fin (Module.finrank ℝ E), ‖(lineDerivH ℂ 1 (b i) u).toLp‖ ^ 2 ≤
        (2 * Real.pi * ‖u‖) ^ 2 := by
    have hpos : 0 < (2 * Real.pi) ^ (2 : ℕ) := by positivity
    have hinv : (2 * Real.pi) ^ (-2 : ℤ) = ((2 * Real.pi) ^ 2)⁻¹ := by
      rw [zpow_neg, zpow_ofNat]
    rw [hinv] at hnorm
    have hmul : ((2 * Real.pi) ^ 2)⁻¹ *
        ∑ i : Fin (Module.finrank ℝ E), ‖(lineDerivH ℂ 1 (b i) u).toLp‖ ^ 2 ≤
        ‖u‖ ^ 2 := by
      linarith [sq_nonneg ‖sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u‖]
    have hmul2 := mul_le_mul_of_nonneg_left hmul hpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul2
    calc ∑ i : Fin (Module.finrank ℝ E), ‖(lineDerivH ℂ 1 (b i) u).toLp‖ ^ 2
        ≤ (2 * Real.pi) ^ 2 * ‖u‖ ^ 2 := hmul2
      _ = (2 * Real.pi * ‖u‖) ^ 2 := by ring
  have hsqrt_le : S ≤ 2 * Real.pi * ‖u‖ := by
    calc S ≤ Real.sqrt ((2 * Real.pi * ‖u‖) ^ 2) := Real.sqrt_le_sqrt h_sum_le
      _ = 2 * Real.pi * ‖u‖ := Real.sqrt_sq (by positivity)
  calc 2 * |t| * S
      ≤ 2 * |t| * (2 * Real.pi * ‖u‖) := mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    _ = 4 * Real.pi * |t| * ‖u‖ := by ring

/-- **Sharp one-dimensional `r = 1` weighted `L²` persistence** on `H^{1}(ℝ, ℂ)`: `S(t) u₀`
satisfies `weightedL2Norm 1 (S(t) u₀) ≤ weightedL2Norm 1 u₀ + 2 |t| ‖(derivH 1 u).toLp‖`. -/
theorem weightedL2Norm_one_schrodingerPropagator_sobolevToLp2_real_le
    (t : ℝ) (u : H^{1}(ℝ, ℂ)) :
    weightedL2Norm 1
        (TauCeti.schrodingerPropagator ℂ t
          (sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u)) ≤
      weightedL2Norm 1 (sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u) +
        ENNReal.ofReal (2 * |t| * ‖(derivH 1 u).toLp‖) := by
  have h := weightedL2Norm_one_schrodingerPropagator_le_add_sqrt_sum
    (OrthonormalBasis.singleton (Fin 1) ℝ) t u
  simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    OrthonormalBasis.singleton_apply, ← derivH_def, Real.sqrt_sq (norm_nonneg _)] using h

/-- **Unified `0 < r ≤ 1` weighted `L²` persistence** on `H^{1}(E, ℂ)`:
combines the fractional `0 < r < 1` Nahas--Ponce persistence estimate with the `r = 1` Galilean
persistence inequality. -/
theorem exists_weightedL2Norm_schrodingerPropagator_sobolevToLp2_le_of_le_one
    [Nontrivial E] {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (u : H^{1}(E, ℂ)),
      weightedL2Norm r
          (TauCeti.schrodingerPropagator ℂ t
            (sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u)) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal ((|t| ^ (r / 2) + |t| ^ r) * ‖u‖) +
            weightedL2Norm r (sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u)) := by
  rcases hr₁.lt_or_eq with hr_lt | rfl
  · exact exists_weightedL2Norm_schrodingerPropagator_sobolevToLp2_le hr₀ hr_lt
  · set C : ℝ := max 1 (4 * Real.pi)
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨C, hC_pos, fun t u ↦ ?_⟩
    set u₀ : Lp ℂ 2 (volume : Measure E) := sobolevToLp2 (zero_le_one : (0 : ℝ) ≤ 1) u
    have hC1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal C := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    have ht_le : 4 * Real.pi * |t| * ‖u‖ ≤
        C * ((|t| ^ ((1 : ℝ) / 2) + |t| ^ (1 : ℝ)) * ‖u‖) := by
      have ht1 : |t| ≤ |t| ^ ((1 : ℝ) / 2) + |t| ^ (1 : ℝ) := by
        rw [Real.rpow_one]
        linarith [Real.rpow_nonneg (abs_nonneg t) ((1 : ℝ) / 2)]
      calc 4 * Real.pi * |t| * ‖u‖
          ≤ C * |t| * ‖u‖ := by
            gcongr
            exact le_max_right _ _
        _ = C * (|t| * ‖u‖) := by ring
        _ ≤ C * ((|t| ^ ((1 : ℝ) / 2) + |t| ^ (1 : ℝ)) * ‖u‖) := by gcongr
    calc weightedL2Norm 1 (TauCeti.schrodingerPropagator ℂ t u₀)
        ≤ weightedL2Norm 1 u₀ + ENNReal.ofReal (4 * Real.pi * |t| * ‖u‖) :=
          weightedL2Norm_one_schrodingerPropagator_sobolevToLp2_le t u
      _ = ENNReal.ofReal (4 * Real.pi * |t| * ‖u‖) + 1 * weightedL2Norm 1 u₀ := by
          rw [one_mul, add_comm]
      _ ≤ ENNReal.ofReal (C * ((|t| ^ ((1 : ℝ) / 2) + |t| ^ (1 : ℝ)) * ‖u‖)) +
            ENNReal.ofReal C * weightedL2Norm 1 u₀ :=
          add_le_add (ENNReal.ofReal_le_ofReal ht_le)
            (mul_le_mul_of_nonneg_right hC1 zero_le)
      _ = ENNReal.ofReal C *
            (ENNReal.ofReal ((|t| ^ ((1 : ℝ) / 2) + |t| ^ (1 : ℝ)) * ‖u‖) +
              weightedL2Norm 1 u₀) := by
          rw [ENNReal.ofReal_mul hC_pos.le, mul_add]

end Persistence

/-! ### Part 3: Weighted `L²` Minkowski inequalities for Bochner interval integrals -/

section IntervalIntegral

/-- Truncated spatial weight `x ↦ 1_{closedBall 0 n}(x) ‖x‖^r` for `n : ℕ`. -/
private def truncatedWeight {E : Type*} [NormedAddCommGroup E] (r : ℝ) (n : ℕ) (x : E) : ℝ :=
  (Metric.closedBall (0 : E) n).indicator (fun y : E ↦ ‖y‖ ^ r) x

private lemma truncatedWeight_nonneg {E : Type*} [NormedAddCommGroup E] (r : ℝ) (n : ℕ) (x : E) :
    0 ≤ truncatedWeight r n x :=
  Set.indicator_nonneg (fun y _ ↦ Real.rpow_nonneg (norm_nonneg y) r) x

private lemma truncatedWeight_le_rpow {E : Type*} [NormedAddCommGroup E] (r : ℝ) (n : ℕ) (x : E) :
    truncatedWeight r n x ≤ ‖x‖ ^ r :=
  Set.indicator_le_self' (fun y _ ↦ Real.rpow_nonneg (norm_nonneg y) r) x

private lemma truncatedWeight_le_nat_rpow {E : Type*} [NormedAddCommGroup E] {r : ℝ} (hr : 0 ≤ r)
    (n : ℕ) (x : E) :
    truncatedWeight r n x ≤ (n : ℝ) ^ r := by
  dsimp only [truncatedWeight]
  by_cases hx : x ∈ Metric.closedBall (0 : E) n
  · rw [Set.indicator_of_mem hx]
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact Real.rpow_le_rpow (norm_nonneg x) hx hr
  · rw [Set.indicator_of_notMem hx]
    exact Real.rpow_nonneg (Nat.cast_nonneg n) r

private lemma truncatedWeight_mono {E : Type*} [NormedAddCommGroup E] (r : ℝ) {m n : ℕ}
    (hmn : m ≤ n) (x : E) :
    truncatedWeight r m x ≤ truncatedWeight r n x :=
  Set.indicator_le_indicator_of_subset
    (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn))
    (fun y ↦ Real.rpow_nonneg (norm_nonneg y) r) x

private lemma measurable_truncatedWeight {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (r : ℝ) (n : ℕ) :
    Measurable (truncatedWeight (E := E) r n) :=
  (measurable_norm.pow_const r).indicator Metric.isClosed_closedBall.measurableSet

private lemma eLpNorm_truncatedWeight_smul_le {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure E} {r : ℝ} (hr : 0 ≤ r) (n : ℕ) (g : Lp F 2 μ) :
    eLpNorm (fun x : E ↦ truncatedWeight r n x • (g : E → F) x) 2 μ ≤
      ENNReal.ofReal ((n : ℝ) ^ r) * ‖g‖ₑ := by
  calc eLpNorm (fun x : E ↦ truncatedWeight r n x • (g : E → F) x) 2 μ
      ≤ eLpNorm (((n : ℝ) ^ r : ℝ) • (g : E → F)) 2 μ := by
        refine eLpNorm_mono_eNorm_ae
          ((measurable_truncatedWeight r n).aestronglyMeasurable.smul
            (Lp.aestronglyMeasurable g)) ?_
        refine Filter.Eventually.of_forall fun x ↦ ?_
        rw [Pi.smul_apply, eNorm_smul, eNorm_smul,
          Real.eNorm_eq_ofReal (truncatedWeight_nonneg r n x),
          Real.eNorm_eq_ofReal (Real.rpow_nonneg (Nat.cast_nonneg n) r)]
        exact mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal (truncatedWeight_le_nat_rpow hr n x)) zero_le
    _ = ENNReal.ofReal ((n : ℝ) ^ r) * ‖g‖ₑ := by
        rw [eLpNorm_const_smul,
          Real.eNorm_eq_ofReal (Real.rpow_nonneg (Nat.cast_nonneg n) r), ← Lp.eNorm_def]

private lemma memLp_truncatedWeight_smul {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E}
    {r : ℝ} (hr : 0 ≤ r) (n : ℕ) (g : Lp F 2 μ) :
    MemLp (fun x : E ↦ truncatedWeight r n x • (g : E → F) x) 2 μ :=
  memLp_iff.mpr <| (eLpNorm_truncatedWeight_smul_le hr n g).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (Lp.eNorm_def g ▸ (Lp.memLp g).eLpNorm_lt_top))

/-- Bounded `ℝ`-linear multiplication operator on `Lp F 2 μ` by `truncatedWeight r n`. -/
private def truncatedWeightCLM {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E}
    {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : Lp F 2 μ →L[ℝ] Lp F 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_truncatedWeight_smul hr n g).toLp _
      map_add' := fun g₁ g₂ ↦ Lp.ext (by
        filter_upwards [(memLp_truncatedWeight_smul hr n (g₁ + g₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_truncatedWeight_smul hr n g₁).toLp _)
            ((memLp_truncatedWeight_smul hr n g₂).toLp _),
          (memLp_truncatedWeight_smul hr n g₁).coeFn_toLp,
          (memLp_truncatedWeight_smul hr n g₂).coeFn_toLp,
          Lp.coeFn_add g₁ g₂] with x ha hb h1 h2 hadd
        rw [ha, hb, Pi.add_apply, h1, h2, hadd, Pi.add_apply, smul_add])
      map_smul' := fun c g ↦ Lp.ext (by
        filter_upwards [(memLp_truncatedWeight_smul hr n (c • g)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_truncatedWeight_smul hr n g).toLp _),
          (memLp_truncatedWeight_smul hr n g).coeFn_toLp,
          Lp.coeFn_smul c g] with x ha hb h1 hsm
        rw [ha, RingHom.id_apply, hb, Pi.smul_apply, h1, hsm, Pi.smul_apply, smul_comm]) }
    ((n : ℝ) ^ r) fun g ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]
      calc (eLpNorm (fun x : E ↦ truncatedWeight r n x • (g : E → F) x) 2 μ).toReal
          ≤ (ENNReal.ofReal ((n : ℝ) ^ r) * ‖g‖ₑ).toReal :=
            ENNReal.toReal_mono
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
                (Lp.eNorm_def g ▸ (Lp.memLp g).eLpNorm_ne_top))
              (eLpNorm_truncatedWeight_smul_le hr n g)
        _ = (n : ℝ) ^ r * ‖g‖ := by
            rw [ENNReal.toReal_mul,
              ENNReal.toReal_ofReal (Real.rpow_nonneg (Nat.cast_nonneg n) r), toReal_eNorm]

private lemma coeFn_truncatedWeightCLM {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E}
    {r : ℝ} (hr : 0 ≤ r) (n : ℕ) (g : Lp F 2 μ) :
    (truncatedWeightCLM hr n g : E → F) =ᵐ[μ] fun x : E ↦ truncatedWeight r n x • (g : E → F) x :=
  (memLp_truncatedWeight_smul hr n g).coeFn_toLp

private lemma enorm_truncatedWeightCLM_le_weightedL2Norm {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure E} {r : ℝ} (hr : 0 ≤ r) (n : ℕ) (g : Lp F 2 μ) :
    ‖truncatedWeightCLM hr n g‖ₑ ≤ weightedL2Norm r g := by
  rw [Lp.eNorm_def, eLpNorm_congr_ae (coeFn_truncatedWeightCLM hr n g), weightedL2Norm_def]
  refine eLpNorm_mono_eNorm_ae
    ((measurable_truncatedWeight r n).aestronglyMeasurable.smul (Lp.aestronglyMeasurable g)) ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  rw [eNorm_smul, eNorm_smul, Real.eNorm_eq_ofReal (truncatedWeight_nonneg r n x),
    Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg x) r)]
  exact mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (truncatedWeight_le_rpow r n x)) zero_le

private lemma weightedL2Norm_sq_eq_iSup_truncatedWeightCLM {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure E} {r : ℝ} (hr : 0 ≤ r) (g : Lp F 2 μ) :
    weightedL2Norm r g ^ 2 = ⨆ n : ℕ, ‖truncatedWeightCLM hr n g‖ₑ ^ 2 := by
  have h_each (n : ℕ) :
      ‖truncatedWeightCLM hr n g‖ₑ ^ 2 =
        ∫⁻ x : E, ‖truncatedWeight r n x • (g : E → F) x‖ₑ ^ 2 ∂μ := by
    rw [Lp.eNorm_def, eLpNorm_congr_ae (coeFn_truncatedWeightCLM hr n g),
      eLpNorm_two_sq_eq_lintegral (g := fun x : E ↦ truncatedWeight r n x • (g : E → F) x)
        ((measurable_truncatedWeight r n).aestronglyMeasurable.smul (Lp.aestronglyMeasurable g))]
  simp_rw [h_each]
  rw [← lintegral_iSup' (f := fun n x ↦ ‖truncatedWeight r n x • (g : E → F) x‖ₑ ^ 2)
    (fun n ↦ (((measurable_truncatedWeight r n).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable g)).eNorm.pow_const 2))
    (Filter.Eventually.of_forall fun x m n hmn ↦ by
      dsimp only
      rw [eNorm_smul, eNorm_smul, Real.eNorm_eq_ofReal (truncatedWeight_nonneg r m x),
        Real.eNorm_eq_ofReal (truncatedWeight_nonneg r n x)]
      gcongr
      exact truncatedWeight_mono r hmn x)]
  rw [weightedL2Norm_def,
    eLpNorm_two_sq_eq_lintegral (g := fun x : E ↦ (‖x‖ ^ r : ℝ) • (g : E → F) x)
      ((measurable_norm.pow_const r).aestronglyMeasurable.smul (Lp.aestronglyMeasurable g))]
  refine lintegral_congr fun x ↦ ?_
  refine le_antisymm ?_ (iSup_le fun n ↦ ?_)
  · obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
    have hxN : x ∈ Metric.closedBall (0 : E) N := by
      rwa [Metric.mem_closedBall, dist_zero_right]
    have heq : truncatedWeight r N x = ‖x‖ ^ r := by
      simp [truncatedWeight, hxN]
    rw [← heq]
    exact le_iSup (fun n : ℕ ↦ ‖truncatedWeight r n x • (g : E → F) x‖ₑ ^ 2) N
  · rw [eNorm_smul, eNorm_smul, Real.eNorm_eq_ofReal (truncatedWeight_nonneg r n x),
      Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg x) r)]
    gcongr
    exact truncatedWeight_le_rpow r n x

private lemma enorm_intervalIntegral_le_lintegral_uIoc {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (h : ℝ → G) (a b : ℝ) :
    ‖∫ s in a..b, h s‖ₑ ≤ ∫⁻ s in Set.uIoc a b, ‖h s‖ₑ := by
  rcases le_total a b with hab | hba
  · rw [intervalIntegral.integral_of_le hab, Set.uIoc_of_le hab]
    exact eNorm_integral_le_lintegral_eNorm h
  · rw [intervalIntegral.integral_of_ge hba, Set.uIoc_of_ge hba, eNorm_neg]
    exact eNorm_integral_le_lintegral_eNorm h

/-- **Weighted `L²` Minkowski inequality for Bochner interval integrals**:
for any `r ≥ 0` and interval-integrable `f : ℝ → Lp F 2 μ`,
`weightedL2Norm r (∫ s in a..b, f s) ≤ ∫⁻ s in Set.uIoc a b, weightedL2Norm r (f s)`. -/
theorem weightedL2Norm_intervalIntegral_le
    {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {μ : Measure E} {r : ℝ} (hr : 0 ≤ r)
    {f : ℝ → Lp F 2 μ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    weightedL2Norm r (∫ s in a..b, f s) ≤
      ∫⁻ s in Set.uIoc a b, weightedL2Norm r (f s) := by
  set I : Lp F 2 μ := ∫ s in a..b, f s
  set B : ℝ≥0∞ := ∫⁻ s in Set.uIoc a b, weightedL2Norm r (f s)
  have h_trunc (n : ℕ) : ‖truncatedWeightCLM hr n I‖ₑ ≤ B := by
    have hcomm : truncatedWeightCLM hr n I = ∫ s in a..b, truncatedWeightCLM hr n (f s) :=
      ((truncatedWeightCLM hr n).intervalIntegral_comp_comm hf).symm
    rw [hcomm]
    refine (enorm_intervalIntegral_le_lintegral_uIoc _ a b).trans ?_
    exact lintegral_mono fun s ↦ enorm_truncatedWeightCLM_le_weightedL2Norm hr n (f s)
  refine ennreal_le_of_sq_le ?_
  rw [weightedL2Norm_sq_eq_iSup_truncatedWeightCLM hr I]
  exact iSup_le fun n ↦ pow_le_pow_left' (h_trunc n) 2

/-- Ordered-endpoint form (`a ≤ b`) of `weightedL2Norm_intervalIntegral_le`. -/
theorem weightedL2Norm_intervalIntegral_le_of_le
    {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {μ : Measure E} {r : ℝ} (hr : 0 ≤ r)
    {f : ℝ → Lp F 2 μ} {a b : ℝ} (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) :
    weightedL2Norm r (∫ s in a..b, f s) ≤
      ∫⁻ s in Set.Ioc a b, weightedL2Norm r (f s) := by
  simpa only [Set.uIoc_of_le hab] using weightedL2Norm_intervalIntegral_le hr hf

/-- Uniform-bound form of `weightedL2Norm_intervalIntegral_le_of_le`: if `weightedL2Norm r (f s)`
is at most `M` for all `s ∈ Set.Icc a b` (`a ≤ b`), then
`weightedL2Norm r (∫ s in a..b, f s) ≤ ENNReal.ofReal (b - a) * M`. -/
theorem weightedL2Norm_intervalIntegral_le_of_forall_le
    {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {μ : Measure E} {r : ℝ} (hr : 0 ≤ r)
    {f : ℝ → Lp F 2 μ} {a b : ℝ} (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    {M : ℝ≥0∞} (hM : ∀ s ∈ Set.Icc a b, weightedL2Norm r (f s) ≤ M) :
    weightedL2Norm r (∫ s in a..b, f s) ≤ ENNReal.ofReal (b - a) * M := by
  calc weightedL2Norm r (∫ s in a..b, f s)
      ≤ ∫⁻ s in Set.Ioc a b, weightedL2Norm r (f s) :=
        weightedL2Norm_intervalIntegral_le_of_le hr hab hf
    _ ≤ ∫⁻ _s in Set.Ioc a b, M :=
        setLIntegral_mono' measurableSet_Ioc fun s hs ↦ hM s (Set.Ioc_subset_Icc_self hs)
    _ = ENNReal.ofReal (b - a) * M := by
        rw [setLIntegral_const, Real.volume_Ioc, mul_comm]

end IntervalIntegral

/-! ### Part 4: Gaussian non-vacuity witness at `r = 1` -/

section Witness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Non-vacuity witness** on any nontrivial finite-dimensional real inner product space `E`:
the standard Gaussian `g(x) = exp(-‖x‖²)` embedded into `H^{1}(E, ℂ)` has finite and nonzero
`r = 1` weighted `L²` norm along the entire free Schrödinger evolution `t : ℝ`. -/
theorem exists_gaussian_galileanWeight_witness [Nontrivial E] :
    ∃ g : 𝓢(E, ℂ),
      (∀ x : E, g x = Complex.exp (-(‖x‖ ^ 2 : ℝ))) ∧
      ∀ t : ℝ,
        let u := SchwartzMap.toBesselPotentialSpaceCLM 1 2 g
        weightedL2Norm 1
            (TauCeti.schrodingerPropagator ℂ t (sobolevToLp2 zero_le_one u)) < ∞ ∧
          weightedL2Norm 1
            (TauCeti.schrodingerPropagator ℂ t (sobolevToLp2 zero_le_one u)) ≠ 0 := by
  let g : 𝓢(E, ℂ) := SchwartzMap.gaussian (V := E) (b := (1 : ℂ)) (by norm_num)
  refine ⟨g, fun x ↦ by simp [g, SchwartzMap.gaussian_apply], fun t ↦ ?_⟩
  intro u
  have hu₀ : sobolevToLp2 zero_le_one u = g.toLp 2 :=
    sobolevToLp2_toBesselPotentialSpaceCLM zero_le_one g
  have hlt_top :
      weightedL2Norm 1
        (TauCeti.schrodingerPropagator ℂ t (sobolevToLp2 zero_le_one u)) < ∞ := by
    refine (weightedL2Norm_one_schrodingerPropagator_sobolevToLp2_le t u).trans_lt ?_
    rw [hu₀]
    exact ENNReal.add_lt_top.2 ⟨weightedL2Norm_gaussian_lt_top zero_le_one, ENNReal.ofReal_lt_top⟩
  refine ⟨hlt_top, fun hzero ↦ ?_⟩
  rw [hu₀] at hzero
  set u_t : Lp ℂ 2 (volume : Measure E) := TauCeti.schrodingerPropagator ℂ t (g.toLp 2)
  have hinv : TauCeti.schrodingerPropagator ℂ (-t) u_t = g.toLp 2 := by
    simp only [u_t, TauCeti.schrodingerPropagator_def]
    exact TauCeti.phasePropagator_neg_apply_phasePropagator_apply TauCeti.laplacianSymbol t _
  have hu_t_zero : u_t = 0 := by
    apply Lp.ext
    have hae0 := (eLpNorm_eq_zero_iff (two_ne_zero : (2 : ℝ≥0∞) ≠ 0)).1
      (by rwa [weightedL2Norm_def] at hzero)
    have hx_ne : ∀ᵐ x : E ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hae0, hx_ne, Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x hx hne hz
    rw [hz, Pi.zero_apply]
    have hrpow_ne : (‖x‖ ^ (1 : ℝ) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) 1).ne'
    exact (smul_eq_zero.mp hx).resolve_left hrpow_ne
  have hg_zero : g.toLp 2 = 0 := by
    rw [← hinv, hu_t_zero, map_zero]
  have hne := weightedL2Norm_gaussian_ne_zero (E := E) 1
  dsimp only [g] at hg_zero
  rw [hg_zero, weightedL2Norm_zero] at hne
  exact hne rfl

end Witness

end WeightedSobolev
