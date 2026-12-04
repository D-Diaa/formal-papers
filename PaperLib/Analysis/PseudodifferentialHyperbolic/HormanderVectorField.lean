module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.HormanderCommutator
public import PaperLib.Analysis.PseudodifferentialHyperbolic.SobolevOperators
public import Mathlib.Analysis.Calculus.VectorField

import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Sobolev.BesselPotential.Duality
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication

/-!
# Smooth Compactly Supported Vector Fields, Bessel Operators, and Uniform Commutators

This module develops the operator calculus needed for both Kohn's (1973) subelliptic estimates
and the regularized Sobolev bootstrap for Hörmander's sum-of-squares theorem:

1. **Bessel potential operators and Schwartz Sobolev norms/inner products** (`besselWeight`,
   `besselOpSchwartz`, `besselOpCLM`, `hNorm`, `hInner`): exact `H^s` isometry, symmetry in `L²`,
   Sobolev duality `‖hInner u v‖ ≤ hNorm s u * hNorm (-s) v`, integration by parts, and the
   `H^1` norm bound `hNorm (s + 1) u ≤ hNorm s u + ∑ k, hNorm s (∂_{e_k} u)`.
2. **Smooth compactly supported real vector fields** (`SmoothCompactVF`): actions on Schwartz
   space (`vfOpSchwartz`), tempered distributions (`vfOpTD`), and Sobolev spaces (`vfOpCLM`),
   formal `L²` adjoint (`vfAdjointSchwartz`), Leibniz rule, and Lie bracket (`lieBracket`).
3. **Uniform vector-field/multiplier commutators**:
   - First commutator `[m(D), X] : H^t →L[ℂ] H^{t - s}` (`exists_vfCommCLM`)
   - Second commutator `[X, [Y, m(D)]] : H^t →L[ℂ] H^{t - s}` (`exists_vfDoubleCommCLM`)
   - Cutoff-multiplier commutators `[X, M_ψ m(D)]` (`exists_vfCutoffCommCLM`) and
     `[X, [Y, M_ψ m(D)]]` (`exists_vfCutoffDoubleCommCLM`) with norms uniform in `m, C`,
   - Specialized Schwartz-space commutator bounds against `besselOpSchwartz r`.
-/

public section

noncomputable section

universe u

open MeasureTheory Filter Real FourierTransform TemperedDistribution Set
open scoped ENNReal SchwartzMap BesselPotentialSpace RealInnerProductSpace LineDeriv ContDiff
  Topology

namespace Hormander

/-! ### Section 1: Bessel potential operators, `hNorm`, and `hInner` -/

section MultiplierBoundMono

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Monotonicity of `MultiplierBound` in the constant `C`. -/
theorem MultiplierBound.of_le {m : E → ℂ} {s C₁ C₂ : ℝ} {k : ℕ}
    (hm : MultiplierBound m s k C₁) (h : C₁ ≤ C₂) : MultiplierBound m s k C₂ where
  nonneg := hm.nonneg.trans h
  hasTemperateGrowth := hm.hasTemperateGrowth
  deriv_le ξ := (hm.deriv_le ξ).trans (mul_le_mul_of_nonneg_right h (by positivity))

end MultiplierBoundMono

section BesselOperators

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The standard Bessel weight `ξ ↦ (1 + ‖ξ‖²) ^ (r / 2)` as a complex-valued function. -/
def besselWeight (r : ℝ) (ξ : E) : ℂ :=
  (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem besselWeight_eq_besselRegWeight (r : ℝ) :
    besselWeight (E := E) r = besselRegWeight r 0 0 := by
  ext ξ
  simp [besselWeight, besselRegWeight_zero_tau]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem besselWeight_hasTemperateGrowth (r : ℝ) :
    (besselWeight (E := E) r).HasTemperateGrowth := by
  rw [besselWeight_eq_besselRegWeight]
  exact besselRegWeight_hasTemperateGrowth r 0 0

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem exists_multiplierBound_besselWeight (r : ℝ) (k : ℕ) :
    ∃ C : ℝ, MultiplierBound (besselWeight (E := E) r) r k C := by
  obtain ⟨C, hC⟩ := exists_multiplierBound_besselRegWeight (E := E) r 0 k
  refine ⟨C, ?_⟩
  rw [besselWeight_eq_besselRegWeight]
  exact hC 0 (by simp)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem besselWeight_mul (r₁ r₂ : ℝ) :
    besselWeight (E := E) r₁ * besselWeight r₂ = besselWeight (r₁ + r₂) := by
  ext ξ
  simp only [besselWeight, Pi.mul_apply, ← Complex.ofReal_mul,
    ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2)]
  congr 2
  ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem besselWeight_zero : besselWeight (E := E) 0 = fun _ ↦ 1 := by
  ext ξ
  simp [besselWeight]

/-- The Bessel potential operator `Λ^r` on Schwartz space `𝓢(E, ℂ)`. -/
def besselOpSchwartz (r : ℝ) : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (besselWeight r)

@[simp]
theorem fourier_besselOpSchwartz_apply (r : ℝ) (u : 𝓢(E, ℂ)) (ξ : E) :
    𝓕 (besselOpSchwartz r u) ξ = besselWeight r ξ * 𝓕 u ξ := by
  rw [besselOpSchwartz, SchwartzMap.fourierMultiplierCLM_apply, fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (besselWeight_hasTemperateGrowth r), smul_eq_mul]

@[simp]
theorem besselOpSchwartz_comp (r₁ r₂ : ℝ) (u : 𝓢(E, ℂ)) :
    besselOpSchwartz r₁ (besselOpSchwartz r₂ u) = besselOpSchwartz (r₁ + r₂) u := by
  rw [besselOpSchwartz, besselOpSchwartz,
    SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (besselWeight_hasTemperateGrowth r₁) (besselWeight_hasTemperateGrowth r₂),
    besselWeight_mul]
  rfl

@[simp]
theorem besselOpSchwartz_zero (u : 𝓢(E, ℂ)) : besselOpSchwartz 0 u = u := by
  rw [besselOpSchwartz, besselWeight_zero, SchwartzMap.fourierMultiplierCLM_const]
  simp

/-- Any temperate-growth Fourier multiplier commutes with directional differentiation on `𝓢`. -/
theorem fourierMultiplierCLM_lineDerivOp {g : E → ℂ} (hg : g.HasTemperateGrowth)
    (v : E) (u : 𝓢(E, ℂ)) :
    SchwartzMap.fourierMultiplierCLM ℂ g (∂_{v} u) =
      ∂_{v} (SchwartzMap.fourierMultiplierCLM ℂ g u) := by
  have hF : 𝓕 (SchwartzMap.fourierMultiplierCLM ℂ g (∂_{v} u)) =
      𝓕 (∂_{v} (SchwartzMap.fourierMultiplierCLM ℂ g u)) := by
    ext ξ
    rw [SchwartzMap.fourierMultiplierCLM_apply, fourier_fourierInv_eq,
      SchwartzMap.smulLeftCLM_apply_apply hg, SchwartzMap.fourier_lineDerivOp_apply,
      SchwartzMap.fourier_lineDerivOp_apply, SchwartzMap.fourierMultiplierCLM_apply,
      fourier_fourierInv_eq, SchwartzMap.smulLeftCLM_apply_apply hg]
    simp only [smul_eq_mul]
    ring
  have hinv := congrArg (𝓕⁻ · : 𝓢(E, ℂ) → 𝓢(E, ℂ)) hF
  simpa only [FourierTransform.fourierInv_fourier_eq] using hinv

/-- Any temperate-growth Fourier multiplier commutes with directional differentiation on `𝓢'`. -/
theorem td_fourierMultiplierCLM_lineDerivOp {g : E → ℂ} (hg : g.HasTemperateGrowth)
    (v : E) (u : 𝓢'(E, ℂ)) :
    TemperedDistribution.fourierMultiplierCLM ℂ g (∂_{v} u) =
      ∂_{v} (TemperedDistribution.fourierMultiplierCLM ℂ g u) := by
  have hinner : (fun ξ : E ↦ (⟪ξ, v⟫ : ℂ)).HasTemperateGrowth := by fun_prop
  have hF : 𝓕 (TemperedDistribution.fourierMultiplierCLM ℂ g (∂_{v} u)) =
      𝓕 (∂_{v} (TemperedDistribution.fourierMultiplierCLM ℂ g u)) := by
    rw [TemperedDistribution.fourierMultiplierCLM_apply, fourier_fourierInv_eq,
      TemperedDistribution.fourier_lineDerivOp_eq, TemperedDistribution.fourier_lineDerivOp_eq,
      TemperedDistribution.fourierMultiplierCLM_apply, fourier_fourierInv_eq, map_smul,
      TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hinner hg,
      TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hg hinner,
      mul_comm (fun ξ : E ↦ (⟪ξ, v⟫ : ℂ)) g]
  have hinv := congrArg (𝓕⁻ · : 𝓢'(E, ℂ) → 𝓢'(E, ℂ)) hF
  simpa only [FourierTransform.fourierInv_fourier_eq] using hinv

/-- The Bessel potential operator `Λ^r : H^t(E, ℂ) →L[ℂ] H^{t - r}(E, ℂ)` as an exact
isometry preserving `toLp`. -/
def besselOpCLM (t r : ℝ) : H^{t}(E, ℂ) →L[ℂ] H^{t - r}(E, ℂ) :=
  LinearMap.mkContinuous
    { toFun u := ⟨TemperedDistribution.besselPotential E ℂ r u.toDistr, u.toLp, by
        rw [TemperedDistribution.besselPotential_besselPotential_apply, add_sub_cancel]
        exact u.bessel_toDistr_eq_toLp⟩
      map_add' u₁ u₂ := BesselPotentialSpace.ext (by simp)
      map_smul' c u := BesselPotentialSpace.ext (by simp) }
    1 fun u ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, ← BesselPotentialSpace.norm_toLp_eq]
      exact le_rfl

@[simp]
theorem toDistr_besselOpCLM (t r : ℝ) (u : H^{t}(E, ℂ)) :
    (besselOpCLM t r u).toDistr = TemperedDistribution.besselPotential E ℂ r u.toDistr := by
  simp [besselOpCLM]

@[simp]
theorem toLp_besselOpCLM (t r : ℝ) (u : H^{t}(E, ℂ)) :
    (besselOpCLM t r u).toLp = u.toLp := by
  simp [besselOpCLM]

@[simp]
theorem norm_besselOpCLM_apply (t r : ℝ) (u : H^{t}(E, ℂ)) :
    ‖besselOpCLM t r u‖ = ‖u‖ := by
  rw [← BesselPotentialSpace.norm_toLp_eq, ← BesselPotentialSpace.norm_toLp_eq,
    toLp_besselOpCLM]

@[simp]
theorem besselOpCLM_toBesselPotentialSpaceCLM (t r : ℝ) (u : 𝓢(E, ℂ)) :
    besselOpCLM t r (SchwartzMap.toBesselPotentialSpaceCLM t 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM (t - r) 2 (besselOpSchwartz r u) := by
  refine BesselPotentialSpace.ext ?_
  rw [toDistr_besselOpCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    TemperedDistribution.besselPotential_toTemperedDistributionCLM_eq]
  rfl

/-- Finite sums commute with `BesselPotentialSpace.toDistr`. -/
theorem toDistr_sum {ι : Type*} {s : ℝ} (S : Finset ι) (f : ι → H^{s}(E, ℂ)) :
    (∑ i ∈ S, f i).toDistr = ∑ i ∈ S, (f i).toDistr := by
  simpa only [toDistrCLM_apply] using map_sum (toDistrCLM (E := E) s) f S

/-- The `H^s` Sobolev norm of a Schwartz function `u ∈ 𝓢(E, ℂ)`. -/
@[expose] def hNorm (s : ℝ) (u : 𝓢(E, ℂ)) : ℝ :=
  ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖

theorem hNorm_def (s : ℝ) (u : 𝓢(E, ℂ)) :
    hNorm s u = ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := rfl

/-- The `L² = H^0` complex inner product of two Schwartz functions `u, v ∈ 𝓢(E, ℂ)`. -/
@[expose] def hInner (u v : 𝓢(E, ℂ)) : ℂ :=
  inner ℂ (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u)
    (SchwartzMap.toBesselPotentialSpaceCLM 0 2 v)

theorem hInner_def (u v : 𝓢(E, ℂ)) :
    hInner u v = inner ℂ (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u)
      (SchwartzMap.toBesselPotentialSpaceCLM 0 2 v) := rfl

theorem hNorm_nonneg (s : ℝ) (u : 𝓢(E, ℂ)) : 0 ≤ hNorm s u := norm_nonneg _

@[simp]
theorem hNorm_zero (s : ℝ) : hNorm s (0 : 𝓢(E, ℂ)) = 0 := by simp [hNorm]

@[simp]
theorem hNorm_neg (s : ℝ) (u : 𝓢(E, ℂ)) : hNorm s (-u) = hNorm s u := by simp [hNorm]

theorem hNorm_smul (s : ℝ) (c : ℂ) (u : 𝓢(E, ℂ)) :
    hNorm s (c • u) = ‖c‖ * hNorm s u := by
  simp [hNorm, norm_smul]

theorem hNorm_add_le (s : ℝ) (u v : 𝓢(E, ℂ)) :
    hNorm s (u + v) ≤ hNorm s u + hNorm s v := by
  simpa [hNorm] using norm_add_le (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)
    (SchwartzMap.toBesselPotentialSpaceCLM s 2 v)

theorem hNorm_sub_le (s : ℝ) (u v : 𝓢(E, ℂ)) :
    hNorm s (u - v) ≤ hNorm s u + hNorm s v := by
  simpa [hNorm] using norm_sub_le (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)
    (SchwartzMap.toBesselPotentialSpaceCLM s 2 v)

theorem hNorm_sum_le {ι : Type*} (s : ℝ) (S : Finset ι) (f : ι → 𝓢(E, ℂ)) :
    hNorm s (∑ i ∈ S, f i) ≤ ∑ i ∈ S, hNorm s (f i) := by
  simpa [hNorm, map_sum] using
    norm_sum_le S (fun i ↦ SchwartzMap.toBesselPotentialSpaceCLM s 2 (f i))

theorem hNorm_mono {r s : ℝ} (h : r ≤ s) (u : 𝓢(E, ℂ)) : hNorm r u ≤ hNorm s u := by
  rw [hNorm, hNorm, ← BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM h u]
  exact BesselPotentialSpace.norm_inclusion_apply_le h _

@[simp]
theorem hNorm_besselOpSchwartz (t r : ℝ) (u : 𝓢(E, ℂ)) :
    hNorm (t - r) (besselOpSchwartz r u) = hNorm t u := by
  rw [hNorm, hNorm, ← besselOpCLM_toBesselPotentialSpaceCLM t r u, norm_besselOpCLM_apply]

theorem hNorm_besselOpSchwartz_eq (s r : ℝ) (u : 𝓢(E, ℂ)) :
    hNorm s (besselOpSchwartz r u) = hNorm (s + r) u := by
  have h := hNorm_besselOpSchwartz (s + r) r u
  rwa [add_sub_cancel_right] at h

theorem hInner_eq_integral (u v : 𝓢(E, ℂ)) :
    hInner u v = ∫ x : E, inner ℂ (u x) (v x) := by
  rw [hInner, ← BesselPotentialSpace.inner_toLp_toLp,
    SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero,
    SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [u.coeFn_toLp 2 volume, v.coeFn_toLp 2 volume] with x hu hv
  rw [hu, hv]

@[simp]
theorem hInner_self (u : 𝓢(E, ℂ)) : hInner u u = ((hNorm 0 u ^ 2 : ℝ) : ℂ) := by
  rw [hInner, hNorm, inner_self_eq_norm_sq_to_K]
  simp

theorem hInner_self_re (u : 𝓢(E, ℂ)) : (hInner u u).re = hNorm 0 u ^ 2 := by
  rw [hInner_self, Complex.ofReal_re]

theorem hInner_conj_symm (u v : 𝓢(E, ℂ)) : starRingEnd ℂ (hInner u v) = hInner v u :=
  inner_conj_symm _ _

theorem hInner_add_left (u₁ u₂ v : 𝓢(E, ℂ)) :
    hInner (u₁ + u₂) v = hInner u₁ v + hInner u₂ v := by
  simp [hInner, inner_add_left]

theorem hInner_add_right (u v₁ v₂ : 𝓢(E, ℂ)) :
    hInner u (v₁ + v₂) = hInner u v₁ + hInner u v₂ := by
  simp [hInner, inner_add_right]

theorem hInner_sub_left (u₁ u₂ v : 𝓢(E, ℂ)) :
    hInner (u₁ - u₂) v = hInner u₁ v - hInner u₂ v := by
  simp [hInner, inner_sub_left]

theorem hInner_sub_right (u v₁ v₂ : 𝓢(E, ℂ)) :
    hInner u (v₁ - v₂) = hInner u v₁ - hInner u v₂ := by
  simp [hInner, inner_sub_right]

theorem hInner_neg_left (u v : 𝓢(E, ℂ)) : hInner (-u) v = -hInner u v := by
  simp [hInner]

theorem hInner_neg_right (u v : 𝓢(E, ℂ)) : hInner u (-v) = -hInner u v := by
  simp [hInner]

theorem hInner_sum_left {ι : Type*} (S : Finset ι) (f : ι → 𝓢(E, ℂ)) (v : 𝓢(E, ℂ)) :
    hInner (∑ i ∈ S, f i) v = ∑ i ∈ S, hInner (f i) v := by
  simp [hInner, sum_inner]

theorem hInner_sum_right {ι : Type*} (S : Finset ι) (u : 𝓢(E, ℂ)) (f : ι → 𝓢(E, ℂ)) :
    hInner u (∑ i ∈ S, f i) = ∑ i ∈ S, hInner u (f i) := by
  simp [hInner, inner_sum]

theorem norm_hInner_le (u v : 𝓢(E, ℂ)) : ‖hInner u v‖ ≤ hNorm 0 u * hNorm 0 v :=
  norm_inner_le_norm _ _

/-- Symmetry of the Bessel operator `Λ^r` with respect to the `L²` inner product. -/
theorem hInner_besselOpSchwartz_left (r : ℝ) (u v : 𝓢(E, ℂ)) :
    hInner (besselOpSchwartz r u) v = hInner u (besselOpSchwartz r v) := by
  rw [hInner_eq_integral, hInner_eq_integral]
  conv_lhs => rw [← SchwartzMap.integral_inner_fourier_fourier]
  conv_rhs => rw [← SchwartzMap.integral_inner_fourier_fourier]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [fourier_besselOpSchwartz_apply, fourier_besselOpSchwartz_apply]
  simp only [besselWeight, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- `H^s` norm-squared identity: `⟨Λ^{2s} u, u⟩ = ‖u‖_{H^s}²`. -/
theorem hInner_besselOpSchwartz_self (s : ℝ) (u : 𝓢(E, ℂ)) :
    hInner (besselOpSchwartz (2 * s) u) u = ((hNorm s u ^ 2 : ℝ) : ℂ) := by
  have h2 : (2 * s : ℝ) = s + s := by ring
  rw [h2, ← besselOpSchwartz_comp, hInner_besselOpSchwartz_left, hInner_self,
    hNorm_besselOpSchwartz_eq, zero_add]

/-- Sobolev duality Cauchy–Schwarz bound: `|⟨u, v⟩| ≤ ‖u‖_{H^s} ‖v‖_{H^{-s}}`. -/
theorem norm_hInner_le_hNorm (s : ℝ) (u v : 𝓢(E, ℂ)) :
    ‖hInner u v‖ ≤ hNorm s u * hNorm (-s) v := by
  have hu : u = besselOpSchwartz (-s) (besselOpSchwartz s u) := by
    rw [besselOpSchwartz_comp, neg_add_cancel, besselOpSchwartz_zero]
  conv_lhs => rw [hu]
  rw [hInner_besselOpSchwartz_left]
  refine (norm_hInner_le _ _).trans_eq ?_
  rw [hNorm_besselOpSchwartz_eq, hNorm_besselOpSchwartz_eq, zero_add, zero_add]

/-- Adjoint of multiplication by a Schwartz function in `hInner`. -/
theorem hInner_smulLeftCLM_left (g u v : 𝓢(E, ℂ)) :
    hInner (SchwartzMap.smulLeftCLM ℂ (g : E → ℂ) u) v =
      hInner u (SchwartzMap.smulLeftCLM ℂ (fun x ↦ starRingEnd ℂ (g x)) v) := by
  have hgc : (fun x : E ↦ starRingEnd ℂ (g x)).HasTemperateGrowth := by
    change (Complex.conjCLE.toContinuousLinearMap ∘ (g : E → ℂ)).HasTemperateGrowth
    exact Complex.conjCLE.toContinuousLinearMap.hasTemperateGrowth.comp g.hasTemperateGrowth
  rw [hInner_eq_integral, hInner_eq_integral]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [SchwartzMap.smulLeftCLM_apply_apply g.hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply hgc]
  simp only [RCLike.inner_apply, smul_eq_mul, map_mul]
  ring

/-- Integration by parts for directional derivatives in `hInner`:
`⟨∂_v u, w⟩ = -⟨u, ∂_v w⟩`. -/
theorem hInner_lineDerivOp_left (v : E) (u w : 𝓢(E, ℂ)) :
    hInner (∂_{v} u) w = -hInner u (∂_{v} w) := by
  let uc : 𝓢(E, ℂ) := u.postcompCLM Complex.conjCLE.toContinuousLinearMap
  have hduc : ∂_{v} uc = (∂_{v} u).postcompCLM Complex.conjCLE.toContinuousLinearMap :=
    TauCeti.lineDerivOp_postcompCLM v Complex.conjCLE.toContinuousLinearMap u
  have h1 : hInner (∂_{v} u) w = ∫ x : E, (∂_{v} uc) x * w x := by
    rw [hInner_eq_integral]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [hduc, SchwartzMap.postcompCLM_apply]
    simp only [RCLike.inner_apply]
    exact mul_comm _ _
  have h2 : hInner u (∂_{v} w) = ∫ x : E, uc x * (∂_{v} w) x := by
    rw [hInner_eq_integral]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [uc]
    rw [SchwartzMap.postcompCLM_apply]
    simp only [RCLike.inner_apply]
    exact mul_comm _ _
  rw [h1, h2, SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left uc w v, neg_neg]

/-- If `hInner u v = hInner u w` for all `u`, then `v = w`. -/
theorem eq_of_forall_hInner_eq {v w : 𝓢(E, ℂ)}
    (h : ∀ u : 𝓢(E, ℂ), hInner u v = hInner u w) : v = w := by
  have h0 : hNorm 0 (v - w) = 0 := by
    have hsq : hNorm 0 (v - w) ^ 2 = 0 := by
      rw [← hInner_self_re, hInner_sub_right, h (v - w), sub_self, Complex.zero_re]
    exact sq_eq_zero_iff.mp hsq
  have hLp : (v - w).toLp 2 = (0 : Lp ℂ 2 (volume : Measure E)) := by
    rw [hNorm, ← BesselPotentialSpace.norm_toLp_eq,
      SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero] at h0
    exact norm_eq_zero.mp h0
  have hae : (fun x : E ↦ (v - w) x) =ᵐ[volume] fun _ ↦ (0 : ℂ) := by
    filter_upwards [(v - w).coeFn_toLp 2 volume, Lp.coeFn_zero ℂ 2 (volume : Measure E)] with
      x hx h0x
    rw [← hx, hLp, h0x, Pi.zero_apply]
  have hsub : (fun x : E ↦ (v - w) x) = fun _ ↦ (0 : ℂ) :=
    ((v - w).continuous.ae_eq_iff_eq volume continuous_const).mp hae
  ext x
  have hx := congrFun hsub x
  exact sub_eq_zero.mp hx

theorem exists_hNorm_smulLeftCLM_le (s : ℝ) (g : 𝓢(E, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : 𝓢(E, ℂ),
        hNorm s (SchwartzMap.smulLeftCLM ℂ (g : E → ℂ) u) ≤ C * hNorm s u := by
  refine ⟨2 ^ (|s| / 2) * ∫ ζ : E, (1 + ‖ζ‖ ^ 2) ^ (|s| / 2) * ‖𝓕 g ζ‖,
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity), fun u ↦ ?_⟩
  have heq : SchwartzMap.toBesselPotentialSpaceCLM s 2
      (SchwartzMap.smulLeftCLM ℂ (g : E → ℂ) u) =
      BesselPotentialSpace.smulLeftCLM s g (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) := by
    refine BesselPotentialSpace.ext ?_
    rw [BesselPotentialSpace.toDistr_smulLeftCLM,
      SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
  rw [hNorm, hNorm, heq]
  exact BesselPotentialSpace.norm_smulLeftCLM_apply_le s g _

theorem hNorm_lineDerivOp_le (s : ℝ) (v : E) (u : 𝓢(E, ℂ)) :
    hNorm (s - 1) (∂_{v} u) ≤ 2 * π * ‖v‖ * hNorm s u := by
  rw [hNorm, hNorm, ← BesselPotentialSpace.besselLineDerivCLM_toBesselPotentialSpaceCLM s v u]
  exact (BesselPotentialSpace.besselLineDerivCLM s v).le_of_opNorm_le
    (BesselPotentialSpace.norm_besselLineDerivCLM_le s v) _

/-- Uniform commutator bound `[Λ^r, M_g] : H^t → H^{t - r + 1}` on Schwartz space. -/
theorem exists_hNorm_comm_besselOpSchwartz_smulLeftCLM (g : 𝓢(E, ℂ)) (r t : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : 𝓢(E, ℂ),
      hNorm (t - r + 1)
        (besselOpSchwartz r (SchwartzMap.smulLeftCLM ℂ (g : E → ℂ) u) -
          SchwartzMap.smulLeftCLM ℂ (g : E → ℂ) (besselOpSchwartz r u)) ≤
        B * hNorm t u := by
  obtain ⟨C, hC⟩ := exists_multiplierBound_besselWeight (E := E) r 1
  obtain ⟨B, hB0, hB⟩ := exists_norm_iterCommSchwartz_le (E := E) 1 r t ![g]
  refine ⟨C * B, mul_nonneg hC.nonneg hB0, fun u ↦ ?_⟩
  have hcomm : iterCommSchwartz (besselWeight r) 1 ![g] u =
      besselOpSchwartz r (SchwartzMap.smulLeftCLM ℂ (g : E → ℂ) u) -
        SchwartzMap.smulLeftCLM ℂ (g : E → ℂ) (besselOpSchwartz r u) := by
    simp [iterCommSchwartz_succ, iterCommSchwartz_zero, besselOpSchwartz]
  have h1 := hB hC u
  rw [Nat.cast_one, hcomm] at h1
  exact h1

end BesselOperators

/-! ### Section 2: Smooth compactly supported vector fields on `ℝⁿ` -/

/-- Shorthand for `n`-dimensional Euclidean space `ℝⁿ`. -/
abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

section SmoothCompactVectorFields

variable {n : ℕ}

/-- The `i`-th standard Euclidean basis vector in `ℝⁿ`. -/
def eVec (n : ℕ) (i : Fin n) : Rn n :=
  EuclideanSpace.single i (1 : ℝ)

theorem eVec_eq (n : ℕ) (i : Fin n) : eVec n i = EuclideanSpace.single i (1 : ℝ) := by rfl

@[simp]
theorem norm_eVec (n : ℕ) (i : Fin n) : ‖eVec n i‖ = 1 := by
  simp [eVec]

private lemma integrable_weight_sq_fourier (r : ℝ) (f : 𝓢(Rn n, ℂ)) :
    Integrable (fun ξ : Rn n ↦ (1 + ‖ξ‖ ^ 2) ^ r * ‖𝓕 f ξ‖ ^ 2) volume := by
  have hmem := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier r f 2
  refine (hmem.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
    (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofNat, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (r / 2)),
    Real.rpow_two, mul_pow, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2)]
  congr 2
  ring

private lemma hNorm_sq_eq_integral (r : ℝ) (f : 𝓢(Rn n, ℂ)) :
    hNorm r f ^ 2 = ∫ ξ : Rn n, (1 + ‖ξ‖ ^ 2) ^ r * ‖𝓕 f ξ‖ ^ 2 := by
  have hint := integrable_weight_sq_fourier r f
  have hw : Continuous fun ξ : Rn n ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      ((continuous_const.add (continuous_norm.pow 2)).rpow_const
        fun ξ ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne')
  have haesm : AEStronglyMeasurable
      (fun ξ : Rn n ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) • 𝓕 f ξ) volume :=
    (hw.smul (𝓕 f).continuous).aestronglyMeasurable
  have heLp : eLpNorm (fun ξ : Rn n ↦
      (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) • 𝓕 f ξ) 2 volume =
      (∫⁻ ξ : Rn n, ENNReal.ofReal
        ((1 + ‖ξ‖ ^ 2) ^ r * ‖𝓕 f ξ‖ ^ 2)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top haesm]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, ← ofReal_norm, norm_smul,
      Complex.norm_real]
    refine congrArg (· ^ (1 / 2 : ℝ)) (lintegral_congr fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), ← ENNReal.ofReal_pow (by positivity), mul_pow,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    congr 3
    ring
  rw [hNorm, SchwartzMap.norm_toBesselPotentialSpaceCLM, heLp,
    ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ by positivity)
      (by positivity : (0 : ℝ) ≤ 1 / 2),
    ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
  norm_num

/-- On `ℝⁿ`, the `H^{s + 1}` norm is controlled by the `H^s` norm plus the `H^s` norms of all
coordinate partial derivatives: `‖u‖_{s + 1} ≤ ‖u‖_s + ∑ k, ‖∂_{e_k} u‖_s`. -/
theorem hNorm_add_one_le_hNorm_add_sum_lineDerivOp (s : ℝ) (u : 𝓢(Rn n, ℂ)) :
    hNorm (s + 1) u ≤ hNorm s u + ∑ k : Fin n, hNorm s (∂_{eVec n k} u) := by
  have hsq : hNorm (s + 1) u ^ 2 ≤
      hNorm s u ^ 2 + ∑ k : Fin n, hNorm s (∂_{eVec n k} u) ^ 2 := by
    rw [hNorm_sq_eq_integral (s + 1) u, hNorm_sq_eq_integral s u]
    simp_rw [hNorm_sq_eq_integral s]
    have hint_f (f : 𝓢(Rn n, ℂ)) := integrable_weight_sq_fourier s f
    have hint_s1 := integrable_weight_sq_fourier (s + 1) u
    rw [← integral_finsetSum _ (fun k _ ↦ hint_f (∂_{eVec n k} u)),
      ← integral_add (hint_f u) (integrable_finsetSum _ fun k _ ↦ hint_f (∂_{eVec n k} u))]
    refine integral_mono hint_s1 ((hint_f u).add
      (integrable_finsetSum _ fun k _ ↦ hint_f (∂_{eVec n k} u))) fun ξ ↦ ?_
    have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
    rw [Real.rpow_add hpos, Real.rpow_one]
    have hnorm_xi : ‖ξ‖ ^ 2 = ∑ k : Fin n, (ξ k) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    have hderiv_sq (k : Fin n) :
        ‖𝓕 (∂_{eVec n k} u) ξ‖ ^ 2 = (2 * π) ^ 2 * (ξ k) ^ 2 * ‖𝓕 u ξ‖ ^ 2 := by
      rw [SchwartzMap.fourier_lineDerivOp_apply, norm_smul, norm_mul, norm_mul, norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg pi_pos.le, Complex.norm_I,
        mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hinner : ⟪ξ, eVec n k⟫ = ξ k := by
        simp [eVec, EuclideanSpace.inner_single_right]
      rw [hinner, mul_pow, mul_pow, sq_abs]
    have h2pi : (1 : ℝ) ≤ (2 * π) ^ 2 := by
      have : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
      nlinarith
    have hsum_le : ‖ξ‖ ^ 2 * ‖𝓕 u ξ‖ ^ 2 ≤
        ∑ k : Fin n, ‖𝓕 (∂_{eVec n k} u) ξ‖ ^ 2 := by
      rw [hnorm_xi, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [hderiv_sq k, mul_assoc]
      exact le_mul_of_one_le_left (by positivity) h2pi
    have hrhs : (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 u ξ‖ ^ 2 +
        ∑ k : Fin n, (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 (∂_{eVec n k} u) ξ‖ ^ 2 =
        (1 + ‖ξ‖ ^ 2) ^ s *
          (‖𝓕 u ξ‖ ^ 2 + ∑ k : Fin n, ‖𝓕 (∂_{eVec n k} u) ξ‖ ^ 2) := by
      rw [← Finset.mul_sum, ← mul_add]
    rw [hrhs]
    calc (1 + ‖ξ‖ ^ 2) ^ s * (1 + ‖ξ‖ ^ 2) * ‖𝓕 u ξ‖ ^ 2
        = (1 + ‖ξ‖ ^ 2) ^ s *
            (‖𝓕 u ξ‖ ^ 2 + ‖ξ‖ ^ 2 * ‖𝓕 u ξ‖ ^ 2) := by ring
      _ ≤ (1 + ‖ξ‖ ^ 2) ^ s *
            (‖𝓕 u ξ‖ ^ 2 + ∑ k : Fin n, ‖𝓕 (∂_{eVec n k} u) ξ‖ ^ 2) := by
          gcongr
  have hsum_sq : hNorm s u ^ 2 + ∑ k : Fin n, hNorm s (∂_{eVec n k} u) ^ 2 ≤
      (hNorm s u + ∑ k : Fin n, hNorm s (∂_{eVec n k} u)) ^ 2 := by
    have hsum_le_sq : ∑ k : Fin n, hNorm s (∂_{eVec n k} u) ^ 2 ≤
        (∑ k : Fin n, hNorm s (∂_{eVec n k} u)) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg (fun k _ ↦ hNorm_nonneg _ _)
    have hcross : 0 ≤ 2 * hNorm s u * ∑ k : Fin n, hNorm s (∂_{eVec n k} u) :=
      mul_nonneg (mul_nonneg zero_le_two (hNorm_nonneg _ _))
        (Finset.sum_nonneg fun k _ ↦ hNorm_nonneg _ _)
    nlinarith
  nlinarith [hNorm_nonneg (s + 1) u, hNorm_nonneg s u,
    Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ hNorm_nonneg s (∂_{eVec n k} u)]

/-- A smooth compactly supported real vector field on `ℝⁿ`. -/
structure SmoothCompactVF (n : ℕ) where
  /-- The underlying vector-valued function `ℝⁿ → ℝⁿ`. -/
  toFun : Rn n → Rn n
  /-- Smoothness (`C^∞`) of the vector field. -/
  smooth : ContDiff ℝ ∞ toFun
  /-- Compact support of the vector field. -/
  compactSupport : HasCompactSupport toFun

namespace SmoothCompactVF

/-- The `i`-th coordinate of `X` as a complex-valued Schwartz function. -/
def coord (X : SmoothCompactVF n) (i : Fin n) : 𝓢(Rn n, ℂ) :=
  ((X.compactSupport.comp_left (g := fun v : Rn n ↦ (v i : ℂ)) (by simp)).toSchwartzMap
    (show ContDiff ℝ ∞ (fun x : Rn n ↦ ((X.toFun x i : ℝ) : ℂ)) from
      Complex.ofRealCLM.contDiff.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp X.smooth)))

@[simp]
theorem coord_apply (X : SmoothCompactVF n) (i : Fin n) (x : Rn n) :
    X.coord i x = (X.toFun x i : ℂ) := by
  simp [coord]

theorem coord_conj (X : SmoothCompactVF n) (i : Fin n) (x : Rn n) :
    starRingEnd ℂ (X.coord i x) = X.coord i x := by
  simp [coord_apply]

/-- The divergence `div X = ∑ i, ∂_{e_i} X_i` as a real-valued Schwartz function. -/
def div (X : SmoothCompactVF n) : 𝓢(Rn n, ℂ) :=
  ∑ i : Fin n, ∂_{eVec n i} (X.coord i)

theorem div_apply (X : SmoothCompactVF n) (x : Rn n) :
    X.div x = ∑ i : Fin n, (∂_{eVec n i} (X.coord i)) x := by
  change (∑ i : Fin n, ∂_{eVec n i} (X.coord i)) x = _
  rw [FunLike.coe_sum, Finset.sum_apply]

theorem div_conj (X : SmoothCompactVF n) (x : Rn n) :
    starRingEnd ℂ (X.div x) = X.div x := by
  have hreal (i : Fin n) : starRingEnd ℂ ((∂_{eVec n i} (X.coord i)) x) =
      (∂_{eVec n i} (X.coord i)) x := by
    have hpost : (X.coord i).postcompCLM Complex.conjCLE.toContinuousLinearMap = X.coord i := by
      ext y; simp [coord_apply]
    have hd := TauCeti.lineDerivOp_postcompCLM (eVec n i)
      Complex.conjCLE.toContinuousLinearMap (X.coord i)
    rw [hpost] at hd
    simpa [SchwartzMap.postcompCLM_apply] using congrArg (fun f : 𝓢(Rn n, ℂ) ↦ f x) hd.symm
  simp only [div, sum_apply, map_sum, hreal]

/-- Action of `X = ∑_i X_i ∂_{e_i}` on Schwartz space `𝓢(ℝⁿ, ℂ)`. -/
def vfOpSchwartz (X : SmoothCompactVF n) : 𝓢(Rn n, ℂ) →L[ℂ] 𝓢(Rn n, ℂ) :=
  ∑ i : Fin n,
    (SchwartzMap.smulLeftCLM ℂ (X.coord i : Rn n → ℂ)).comp
      (LineDeriv.lineDerivOpCLM ℂ 𝓢(Rn n, ℂ) (eVec n i))

theorem vfOpSchwartz_apply (X : SmoothCompactVF n) (u : 𝓢(Rn n, ℂ)) :
    X.vfOpSchwartz u =
      ∑ i : Fin n,
        SchwartzMap.smulLeftCLM ℂ (X.coord i : Rn n → ℂ) (∂_{eVec n i} u) := by
  simp [vfOpSchwartz, LineDeriv.lineDerivOpCLM_apply]

theorem vfOpSchwartz_apply_apply (X : SmoothCompactVF n) (u : 𝓢(Rn n, ℂ)) (x : Rn n) :
    X.vfOpSchwartz u x = ∑ i : Fin n, (X.toFun x i : ℂ) * (∂_{eVec n i} u) x := by
  rw [vfOpSchwartz_apply, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [SchwartzMap.smulLeftCLM_apply_apply (X.coord i).hasTemperateGrowth, coord_apply, smul_eq_mul]

/-- Action of `X = ∑_i X_i ∂_{e_i}` on tempered distributions `𝓢'(ℝⁿ, ℂ)`. -/
def vfOpTD (X : SmoothCompactVF n) : 𝓢'(Rn n, ℂ) →L[ℂ] 𝓢'(Rn n, ℂ) :=
  ∑ i : Fin n,
    (TemperedDistribution.smulLeftCLM ℂ (X.coord i : Rn n → ℂ)).comp
      (LineDeriv.lineDerivOpCLM ℂ 𝓢'(Rn n, ℂ) (eVec n i))

theorem vfOpTD_apply (X : SmoothCompactVF n) (u : 𝓢'(Rn n, ℂ)) :
    X.vfOpTD u =
      ∑ i : Fin n,
        TemperedDistribution.smulLeftCLM ℂ (X.coord i : Rn n → ℂ) (∂_{eVec n i} u) := by
  simp [vfOpTD, LineDeriv.lineDerivOpCLM_apply]

theorem vfOpTD_toTemperedDistributionCLM (X : SmoothCompactVF n) (u : 𝓢(Rn n, ℂ)) :
    X.vfOpTD (u : 𝓢'(Rn n, ℂ)) = (X.vfOpSchwartz u : 𝓢'(Rn n, ℂ)) := by
  rw [vfOpTD_apply, vfOpSchwartz_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq,
    TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]

/-- Bounded Sobolev action `X : H^s(ℝⁿ, ℂ) →L[ℂ] H^{s - 1}(ℝⁿ, ℂ)`. -/
def vfOpCLM (X : SmoothCompactVF n) (s : ℝ) : H^{s}(Rn n, ℂ) →L[ℂ] H^{s - 1}(Rn n, ℂ) :=
  ∑ i : Fin n,
    (BesselPotentialSpace.smulLeftCLM (s - 1) (X.coord i)).comp
      (BesselPotentialSpace.besselLineDerivCLM s (eVec n i))

@[simp]
theorem toDistr_vfOpCLM (X : SmoothCompactVF n) (s : ℝ) (u : H^{s}(Rn n, ℂ)) :
    (X.vfOpCLM s u).toDistr = X.vfOpTD u.toDistr := by
  rw [vfOpCLM, sum_apply, toDistr_sum, vfOpTD_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_smulLeftCLM,
    BesselPotentialSpace.toDistr_besselLineDerivCLM]

@[simp]
theorem vfOpCLM_toBesselPotentialSpaceCLM (X : SmoothCompactVF n) (s : ℝ) (u : 𝓢(Rn n, ℂ)) :
    X.vfOpCLM s (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 (X.vfOpSchwartz u) := by
  refine BesselPotentialSpace.ext ?_
  rw [toDistr_vfOpCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM, vfOpTD_toTemperedDistributionCLM]

theorem exists_hNorm_vfOpSchwartz_le (X : SmoothCompactVF n) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : 𝓢(Rn n, ℂ), hNorm (s - 1) (X.vfOpSchwartz u) ≤ C * hNorm s u := by
  refine ⟨‖X.vfOpCLM s‖, norm_nonneg _, fun u ↦ ?_⟩
  rw [hNorm, hNorm, ← vfOpCLM_toBesselPotentialSpaceCLM X s u]
  exact (X.vfOpCLM s).le_opNorm _

/-- Formal `L²` adjoint `X^* = -X - M_{div X}` on Schwartz space. -/
def vfAdjointSchwartz (X : SmoothCompactVF n) : 𝓢(Rn n, ℂ) →L[ℂ] 𝓢(Rn n, ℂ) :=
  -X.vfOpSchwartz - SchwartzMap.smulLeftCLM ℂ (X.div : Rn n → ℂ)

theorem vfAdjointSchwartz_apply (X : SmoothCompactVF n) (u : 𝓢(Rn n, ℂ)) :
    X.vfAdjointSchwartz u =
      -X.vfOpSchwartz u - SchwartzMap.smulLeftCLM ℂ (X.div : Rn n → ℂ) u := by
  simp [vfAdjointSchwartz]

theorem exists_hNorm_vfAdjointSchwartz_le (X : SmoothCompactVF n) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : 𝓢(Rn n, ℂ), hNorm (s - 1) (X.vfAdjointSchwartz u) ≤ C * hNorm s u := by
  obtain ⟨C₁, hC₁, hX⟩ := X.exists_hNorm_vfOpSchwartz_le s
  obtain ⟨C₂, hC₂, hdiv⟩ := exists_hNorm_smulLeftCLM_le (s - 1) X.div
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun u ↦ ?_⟩
  rw [vfAdjointSchwartz_apply]
  calc hNorm (s - 1) (-X.vfOpSchwartz u - SchwartzMap.smulLeftCLM ℂ (X.div : _ → ℂ) u)
      ≤ hNorm (s - 1) (-X.vfOpSchwartz u) +
          hNorm (s - 1) (SchwartzMap.smulLeftCLM ℂ (X.div : _ → ℂ) u) :=
        hNorm_sub_le _ _ _
    _ ≤ C₁ * hNorm s u + C₂ * hNorm (s - 1) u := by
        rw [hNorm_neg]; exact add_le_add (hX u) (hdiv u)
    _ ≤ C₁ * hNorm s u + C₂ * hNorm s u := by
        gcongr; exact hNorm_mono (by linarith) u
    _ = (C₁ + C₂) * hNorm s u := by ring

/-- Pairing formula for `X.vfOpTD`: `(X T)(φ) = T(X^* φ)`. -/
theorem vfOpTD_apply_schwartz (X : SmoothCompactVF n) (T : 𝓢'(Rn n, ℂ))
    (φ : 𝓢(Rn n, ℂ)) : X.vfOpTD T φ = T (X.vfAdjointSchwartz φ) := by
  rw [vfOpTD_apply, sum_apply]
  have hterm (i : Fin n) :
      TemperedDistribution.smulLeftCLM ℂ (X.coord i : Rn n → ℂ) (∂_{eVec n i} T) φ =
        -T (SchwartzMap.smulLeftCLM ℂ
            ((∂_{eVec n i} (X.coord i) : 𝓢(Rn n, ℂ)) : Rn n → ℂ) φ) -
          T (SchwartzMap.smulLeftCLM ℂ (X.coord i : Rn n → ℂ) (∂_{eVec n i} φ)) := by
    rw [TemperedDistribution.smulLeftCLM_apply_apply, TemperedDistribution.lineDerivOp_apply_apply,
      SchwartzMap.lineDerivOp_smulLeftCLM (X.coord i).hasTemperateGrowth]
    have hfd : (fun x ↦ fderiv ℝ (X.coord i : Rn n → ℂ) x (eVec n i)) =
        ((∂_{eVec n i} (X.coord i) : 𝓢(Rn n, ℂ)) : Rn n → ℂ) :=
      funext fun x ↦ (SchwartzMap.lineDerivOp_apply_eq_fderiv (eVec n i) (X.coord i) x).symm
    rw [hfd, map_neg, map_add]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← map_sum,
    ← vfOpSchwartz_apply]
  have hdiv_smul :
      ∑ i : Fin n, SchwartzMap.smulLeftCLM ℂ
          ((∂_{eVec n i} (X.coord i) : 𝓢(Rn n, ℂ)) : Rn n → ℂ) φ =
        SchwartzMap.smulLeftCLM ℂ (X.div : Rn n → ℂ) φ := by
    ext x
    rw [sum_apply, SchwartzMap.smulLeftCLM_apply_apply X.div.hasTemperateGrowth]
    simp only [div, sum_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hg := (∂_{eVec n i} (X.coord i) : 𝓢(Rn n, ℂ)).hasTemperateGrowth
    rw [SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul]
  rw [hdiv_smul, vfAdjointSchwartz_apply, map_sub, map_neg]
  ring

/-- Integration by parts for a real smooth compactly supported vector field:
`⟨X u, v⟩ = ⟨u, X^* v⟩`. -/
theorem hInner_vfOpSchwartz_left (X : SmoothCompactVF n) (u v : 𝓢(Rn n, ℂ)) :
    hInner (X.vfOpSchwartz u) v = hInner u (X.vfAdjointSchwartz v) := by
  rw [vfOpSchwartz_apply, hInner_sum_left]
  have hterm (i : Fin n) :
      hInner (SchwartzMap.smulLeftCLM ℂ (X.coord i : Rn n → ℂ) (∂_{eVec n i} u)) v =
        -hInner u (SchwartzMap.smulLeftCLM ℂ (X.coord i : Rn n → ℂ) (∂_{eVec n i} v)) -
          hInner u (SchwartzMap.smulLeftCLM ℂ
            ((∂_{eVec n i} (X.coord i) : 𝓢(Rn n, ℂ)) : Rn n → ℂ) v) := by
    rw [hInner_smulLeftCLM_left]
    have hconj : (fun x ↦ starRingEnd ℂ (X.coord i x)) = (X.coord i : Rn n → ℂ) :=
      funext (X.coord_conj i)
    rw [hconj, hInner_lineDerivOp_left,
      SchwartzMap.lineDerivOp_smulLeftCLM (X.coord i).hasTemperateGrowth]
    have hfd : (fun x ↦ fderiv ℝ (X.coord i : Rn n → ℂ) x (eVec n i)) =
        ((∂_{eVec n i} (X.coord i) : 𝓢(Rn n, ℂ)) : Rn n → ℂ) :=
      funext fun x ↦ (SchwartzMap.lineDerivOp_apply_eq_fderiv (eVec n i) (X.coord i) x).symm
    rw [hfd, hInner_add_right]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← hInner_sum_right, ← vfOpSchwartz_apply]
  have hdiv_smul :
      ∑ i : Fin n, SchwartzMap.smulLeftCLM ℂ
          ((∂_{eVec n i} (X.coord i) : 𝓢(Rn n, ℂ)) : Rn n → ℂ) v =
        SchwartzMap.smulLeftCLM ℂ (X.div : Rn n → ℂ) v := by
    ext x
    rw [sum_apply, SchwartzMap.smulLeftCLM_apply_apply X.div.hasTemperateGrowth]
    simp only [div, sum_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hg := (∂_{eVec n i} (X.coord i) : 𝓢(Rn n, ℂ)).hasTemperateGrowth
    rw [SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul]
  rw [hdiv_smul, vfAdjointSchwartz_apply, hInner_sub_right, hInner_neg_right]

theorem hInner_vfOpSchwartz_right (X : SmoothCompactVF n) (u v : 𝓢(Rn n, ℂ)) :
    hInner u (X.vfOpSchwartz v) = hInner (X.vfAdjointSchwartz u) v := by
  have h := congrArg (starRingEnd ℂ) (X.hInner_vfOpSchwartz_left v u)
  simpa only [hInner_conj_symm] using h

/-- Skew-adjointness up to divergence: `2 Re ⟨X u, u⟩ = -Re ⟨(div X) u, u⟩`. -/
theorem two_mul_re_hInner_vfOpSchwartz_self (X : SmoothCompactVF n) (u : 𝓢(Rn n, ℂ)) :
    2 * (hInner (X.vfOpSchwartz u) u).re =
      -(hInner (SchwartzMap.smulLeftCLM ℂ (X.div : Rn n → ℂ) u) u).re := by
  have h1 := X.hInner_vfOpSchwartz_left u u
  rw [vfAdjointSchwartz_apply, hInner_sub_right, hInner_neg_right] at h1
  have hre : (hInner u (X.vfOpSchwartz u)).re = (hInner (X.vfOpSchwartz u) u).re := by
    rw [← hInner_conj_symm, Complex.conj_re]
  have hre_div : (hInner u (SchwartzMap.smulLeftCLM ℂ (X.div : Rn n → ℂ) u)).re =
      (hInner (SchwartzMap.smulLeftCLM ℂ (X.div : Rn n → ℂ) u) u).re := by
    rw [← hInner_conj_symm, Complex.conj_re]
  have h := congrArg Complex.re h1
  simp only [Complex.sub_re, Complex.neg_re, hre, hre_div] at h
  linarith

theorem exists_abs_re_hInner_vfOpSchwartz_self_le (X : SmoothCompactVF n) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : 𝓢(Rn n, ℂ), |(hInner (X.vfOpSchwartz u) u).re| ≤ C * hNorm 0 u ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_hNorm_smulLeftCLM_le 0 X.div
  refine ⟨C / 2, by positivity, fun u ↦ ?_⟩
  have h2 := X.two_mul_re_hInner_vfOpSchwartz_self u
  have habs : |(hInner (SchwartzMap.smulLeftCLM ℂ (X.div : Rn n → ℂ) u) u).re| ≤
      C * hNorm 0 u ^ 2 :=
    (Complex.abs_re_le_norm _).trans <|
      (norm_hInner_le _ _).trans <| by
        rw [sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hC u) (hNorm_nonneg 0 u)
  have heq : |(hInner (X.vfOpSchwartz u) u).re| =
      |(hInner (SchwartzMap.smulLeftCLM ℂ (X.div : Rn n → ℂ) u) u).re| / 2 := by
    have : (hInner (X.vfOpSchwartz u) u).re =
        -(hInner (SchwartzMap.smulLeftCLM ℂ (X.div : Rn n → ℂ) u) u).re / 2 := by linarith
    rw [this, abs_div, abs_neg, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  rw [heq]
  linarith

/-- Leibniz rule for `X(g u)` on Schwartz space. -/
theorem vfOpSchwartz_smulLeftCLM (X : SmoothCompactVF n) (g u : 𝓢(Rn n, ℂ)) :
    X.vfOpSchwartz (SchwartzMap.smulLeftCLM ℂ (g : Rn n → ℂ) u) =
      SchwartzMap.smulLeftCLM ℂ (X.vfOpSchwartz g : Rn n → ℂ) u +
        SchwartzMap.smulLeftCLM ℂ (g : Rn n → ℂ) (X.vfOpSchwartz u) := by
  ext x
  rw [vfOpSchwartz_apply_apply, add_apply,
    SchwartzMap.smulLeftCLM_apply_apply (X.vfOpSchwartz g).hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply g.hasTemperateGrowth,
    vfOpSchwartz_apply_apply, vfOpSchwartz_apply_apply]
  simp only [smul_eq_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfd : (fun y ↦ fderiv ℝ (g : Rn n → ℂ) y (eVec n i)) =
      ((∂_{eVec n i} g : 𝓢(Rn n, ℂ)) : Rn n → ℂ) :=
    funext fun y ↦ (SchwartzMap.lineDerivOp_apply_eq_fderiv (eVec n i) g y).symm
  rw [SchwartzMap.lineDerivOp_smulLeftCLM g.hasTemperateGrowth, hfd, add_apply,
    SchwartzMap.smulLeftCLM_apply_apply (∂_{eVec n i} g : 𝓢(Rn n, ℂ)).hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply g.hasTemperateGrowth]
  simp only [smul_eq_mul]
  ring

/-- Leibniz rule for `X(g u)` on tempered distributions. -/
theorem vfOpTD_smulLeftCLM (X : SmoothCompactVF n)
    (g : 𝓢(Rn n, ℂ)) (u : 𝓢'(Rn n, ℂ)) :
    X.vfOpTD (TemperedDistribution.smulLeftCLM ℂ (g : Rn n → ℂ) u) =
      TemperedDistribution.smulLeftCLM ℂ (X.vfOpSchwartz g : Rn n → ℂ) u +
        TemperedDistribution.smulLeftCLM ℂ (g : Rn n → ℂ) (X.vfOpTD u) := by
  rw [vfOpTD_apply, vfOpTD_apply, map_sum]
  have h1 : TemperedDistribution.smulLeftCLM ℂ (X.vfOpSchwartz g : Rn n → ℂ) u =
      ∑ i : Fin n, TemperedDistribution.smulLeftCLM ℂ (X.coord i : Rn n → ℂ)
        (TemperedDistribution.smulLeftCLM ℂ
          ((∂_{eVec n i} g : 𝓢(Rn n, ℂ)) : Rn n → ℂ) u) := by
    ext φ
    simp only [TemperedDistribution.smulLeftCLM_apply_apply, sum_apply, ← map_sum]
    congr 1
    ext x
    rw [sum_apply, SchwartzMap.smulLeftCLM_apply_apply (X.vfOpSchwartz g).hasTemperateGrowth,
      vfOpSchwartz_apply_apply]
    simp only [smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [SchwartzMap.smulLeftCLM_apply_apply (∂_{eVec n i} g : 𝓢(Rn n, ℂ)).hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply (X.coord i).hasTemperateGrowth, coord_apply]
    simp only [smul_eq_mul]
    ring
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TemperedDistribution.lineDerivOp_smulLeftCLM g.hasTemperateGrowth, map_add]
  have hfd : (fun x ↦ fderiv ℝ (g : Rn n → ℂ) x (eVec n i)) =
      ((∂_{eVec n i} g : 𝓢(Rn n, ℂ)) : Rn n → ℂ) :=
    funext fun x ↦ (SchwartzMap.lineDerivOp_apply_eq_fderiv (eVec n i) g x).symm
  rw [hfd]
  congr 1
  rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply g.hasTemperateGrowth
      (X.coord i).hasTemperateGrowth,
    TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (X.coord i).hasTemperateGrowth
      g.hasTemperateGrowth, mul_comm]

private lemma fderiv_eq_zero_of_notMem_tsupport {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Rn n → F} {x : Rn n} (hx : x ∉ tsupport f) :
    fderiv ℝ f x = 0 := by
  have hopen : IsOpen (tsupport f)ᶜ := (isClosed_tsupport f).isOpen_compl
  have hev : f =ᶠ[𝓝 x] fun _ ↦ (0 : F) := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [hev.fderiv_eq, fderiv_const_apply]

/-- Lie bracket `[X, Y]` of two smooth compactly supported real vector fields. -/
def lieBracket (X Y : SmoothCompactVF n) : SmoothCompactVF n where
  toFun := VectorField.lieBracket ℝ X.toFun Y.toFun
  smooth := by
    change ContDiff ℝ ∞
      (fun x ↦ fderiv ℝ Y.toFun x (X.toFun x) - fderiv ℝ X.toFun x (Y.toFun x))
    have hY' : ContDiff ℝ ∞ (fderiv ℝ Y.toFun) :=
      Y.smooth.fderiv_right (m := ∞) (by simp)
    have hX' : ContDiff ℝ ∞ (fderiv ℝ X.toFun) :=
      X.smooth.fderiv_right (m := ∞) (by simp)
    exact (hY'.clm_apply X.smooth).sub (hX'.clm_apply Y.smooth)
  compactSupport := by
    refine HasCompactSupport.of_support_subset_isCompact X.compactSupport.isCompact fun x hx ↦ ?_
    by_contra hnot
    apply hx
    simp only [VectorField.lieBracket, image_eq_zero_of_notMem_tsupport hnot,
      fderiv_eq_zero_of_notMem_tsupport hnot, map_zero, zero_apply, sub_self]

theorem lieBracket_toFun (X Y : SmoothCompactVF n) :
    (X.lieBracket Y).toFun = VectorField.lieBracket ℝ X.toFun Y.toFun := by rfl

theorem lieBracket_coord_apply (X Y : SmoothCompactVF n) (i : Fin n) (x : Rn n) :
    (X.lieBracket Y).coord i x =
      X.vfOpSchwartz (Y.coord i) x - Y.vfOpSchwartz (X.coord i) x := by
  have hfderiv (Z W : SmoothCompactVF n) :
      (fderiv ℝ W.toFun x (Z.toFun x) i : ℂ) = Z.vfOpSchwartz (W.coord i) x := by
    have hsum : Z.toFun x = ∑ k : Fin n, Z.toFun x k • eVec n k := by
      ext j; simp [eVec, Pi.single_apply]
    have hproj : ((fderiv ℝ W.toFun x (Z.toFun x)) i : ℂ) =
        fderiv ℝ (W.coord i : Rn n → ℂ) x (Z.toFun x) := by
      have h1 : (W.coord i : Rn n → ℂ) =
          (Complex.ofRealCLM.comp (EuclideanSpace.proj i)) ∘ W.toFun := rfl
      rw [h1, ((Complex.ofRealCLM.comp (EuclideanSpace.proj i)).hasFDerivAt.comp x
        (W.smooth.differentiable (by simp) x).hasFDerivAt).fderiv]
      rfl
    rw [hproj, hsum, map_sum, vfOpSchwartz_apply_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, Complex.real_smul, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rw [coord_apply]
  change ((fderiv ℝ Y.toFun x (X.toFun x) - fderiv ℝ X.toFun x (Y.toFun x)) i : ℂ) = _
  rw [PiLp.sub_apply, Complex.ofReal_sub, hfderiv X Y, hfderiv Y X]

private lemma lineDerivOp_sum {ι : Type*} (v : Rn n) (S : Finset ι) (f : ι → 𝓢(Rn n, ℂ)) :
    ∂_{v} (∑ i ∈ S, f i) = ∑ i ∈ S, ∂_{v} (f i) := by
  simpa only [LineDeriv.lineDerivOpCLM_apply] using
    map_sum (LineDeriv.lineDerivOpCLM ℂ 𝓢(Rn n, ℂ) v) f S

/-- Operator commutator equals the Lie bracket on Schwartz space:
`[X, Y] u = X (Y u) - Y (X u)`. -/
theorem vfOpSchwartz_lieBracket (X Y : SmoothCompactVF n) (u : 𝓢(Rn n, ℂ)) :
    (X.lieBracket Y).vfOpSchwartz u =
      X.vfOpSchwartz (Y.vfOpSchwartz u) - Y.vfOpSchwartz (X.vfOpSchwartz u) := by
  ext x
  rw [vfOpSchwartz_apply_apply, sub_apply, vfOpSchwartz_apply_apply, vfOpSchwartz_apply_apply]
  have hexpand (Z W : SmoothCompactVF n) :
      ∑ k : Fin n, (Z.toFun x k : ℂ) * (∂_{eVec n k} (W.vfOpSchwartz u)) x =
        ∑ i : Fin n, Z.vfOpSchwartz (W.coord i) x * (∂_{eVec n i} u) x +
        ∑ k : Fin n, ∑ i : Fin n,
          (Z.toFun x k : ℂ) * (W.toFun x i : ℂ) * (∂_{eVec n k} (∂_{eVec n i} u)) x := by
    have hstep (k : Fin n) :
        (Z.toFun x k : ℂ) * (∂_{eVec n k} (W.vfOpSchwartz u)) x =
          ∑ i : Fin n,
              (Z.toFun x k : ℂ) * (∂_{eVec n k} (W.coord i)) x * (∂_{eVec n i} u) x +
          ∑ i : Fin n,
            (Z.toFun x k : ℂ) * (W.toFun x i : ℂ) * (∂_{eVec n k} (∂_{eVec n i} u)) x := by
      rw [W.vfOpSchwartz_apply, lineDerivOp_sum, sum_apply, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfd : (fun y ↦ fderiv ℝ (W.coord i : Rn n → ℂ) y (eVec n k)) =
          ((∂_{eVec n k} (W.coord i) : 𝓢(Rn n, ℂ)) : Rn n → ℂ) :=
        funext fun y ↦ (SchwartzMap.lineDerivOp_apply_eq_fderiv (eVec n k) (W.coord i) y).symm
      rw [SchwartzMap.lineDerivOp_smulLeftCLM (W.coord i).hasTemperateGrowth, hfd, add_apply,
        SchwartzMap.smulLeftCLM_apply_apply
          (∂_{eVec n k} (W.coord i) : 𝓢(Rn n, ℂ)).hasTemperateGrowth,
        SchwartzMap.smulLeftCLM_apply_apply (W.coord i).hasTemperateGrowth, coord_apply]
      simp only [smul_eq_mul]
      ring
    simp_rw [hstep, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Z.vfOpSchwartz_apply_apply, Finset.sum_mul]
  rw [hexpand X Y, hexpand Y X]
  have hsymm :
      ∑ k : Fin n, ∑ i : Fin n,
        (X.toFun x k : ℂ) * (Y.toFun x i : ℂ) * (∂_{eVec n k} (∂_{eVec n i} u)) x =
      ∑ k : Fin n, ∑ i : Fin n,
        (Y.toFun x k : ℂ) * (X.toFun x i : ℂ) * (∂_{eVec n k} (∂_{eVec n i} u)) x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [SchwartzMap.lineDerivOp_comm u (eVec n i) (eVec n k)]
    ring
  rw [hsymm, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc := lieBracket_coord_apply X Y i x
  rw [coord_apply] at hc
  rw [hc]
  ring

theorem vfAdjointSchwartz_lieBracket (X Y : SmoothCompactVF n) (φ : 𝓢(Rn n, ℂ)) :
    (X.lieBracket Y).vfAdjointSchwartz φ =
      Y.vfAdjointSchwartz (X.vfAdjointSchwartz φ) -
        X.vfAdjointSchwartz (Y.vfAdjointSchwartz φ) := by
  refine eq_of_forall_hInner_eq fun u ↦ ?_
  rw [← hInner_vfOpSchwartz_left, vfOpSchwartz_lieBracket, hInner_sub_left,
    hInner_vfOpSchwartz_left, hInner_vfOpSchwartz_left, hInner_vfOpSchwartz_left,
    hInner_vfOpSchwartz_left, hInner_sub_right]

/-- Operator commutator equals the Lie bracket on tempered distributions. -/
theorem vfOpTD_lieBracket (X Y : SmoothCompactVF n) (u : 𝓢'(Rn n, ℂ)) :
    (X.lieBracket Y).vfOpTD u = X.vfOpTD (Y.vfOpTD u) - Y.vfOpTD (X.vfOpTD u) := by
  ext φ
  rw [sub_apply, vfOpTD_apply_schwartz, vfOpTD_apply_schwartz, vfOpTD_apply_schwartz,
    vfOpTD_apply_schwartz, vfOpTD_apply_schwartz, vfAdjointSchwartz_lieBracket, map_sub]

end SmoothCompactVF

end SmoothCompactVectorFields

/-! ### Section 3: Uniform Vector-Field and Cutoff-Multiplier Commutator CLMs -/

section UniformVFCommutators

variable {n : ℕ}

/-- **Uniform first commutator `[m(D), X]`**: maps `H^t →L[ℂ] H^{t - s}` with norm `≤ C * B`,
where `B` depends only on `X, s, t` and is independent of `m` and `C`. -/
theorem exists_vfCommCLM (X : SmoothCompactVF n) (s t : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {m : Rn n → ℂ} {C : ℝ}, MultiplierBound m s 1 C →
        ∃ L : H^{t}(Rn n, ℂ) →L[ℂ] H^{t - s}(Rn n, ℂ),
          ‖L‖ ≤ C * B ∧
          ∀ u : H^{t}(Rn n, ℂ),
            (L u).toDistr =
              TemperedDistribution.fourierMultiplierCLM ℂ m (X.vfOpTD u.toDistr) -
                X.vfOpTD (TemperedDistribution.fourierMultiplierCLM ℂ m u.toDistr) := by
  have hB_each : ∀ i : Fin n, ∃ Bᵢ : ℝ, 0 ≤ Bᵢ ∧
      ∀ {m : Rn n → ℂ} {C : ℝ} (hm : MultiplierBound m s 1 C),
        ‖iterCommCLM hm (t - 1) ![X.coord i]‖ ≤ C * Bᵢ := fun i ↦
    exists_norm_iterCommCLM_le 1 s (t - 1) ![X.coord i]
  choose Bᵢ hBᵢ0 hBᵢ using hB_each
  refine ⟨∑ i : Fin n, Bᵢ i * (2 * π),
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hBᵢ0 i) (by positivity), fun {m C} hm ↦ ?_⟩
  have heq_ord : t - 1 - s + (1 : ℕ) = t - s := by push_cast; ring
  let L : H^{t}(Rn n, ℂ) →L[ℂ] H^{t - s}(Rn n, ℂ) :=
    ∑ i : Fin n,
      (BesselPotentialSpace.inclusion (le_of_eq heq_ord.symm)).comp
        ((iterCommCLM hm (t - 1) ![X.coord i]).comp
          (BesselPotentialSpace.besselLineDerivCLM t (eVec n i)))
  refine ⟨L, ?_, fun u ↦ ?_⟩
  · calc ‖L‖
        ≤ ∑ i : Fin n,
            ‖(BesselPotentialSpace.inclusion (le_of_eq heq_ord.symm)).comp
              ((iterCommCLM hm (t - 1) ![X.coord i]).comp
                (BesselPotentialSpace.besselLineDerivCLM t (eVec n i)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i : Fin n, C * (Bᵢ i * (2 * π)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 := ContinuousLinearMap.opNorm_comp_le
            (BesselPotentialSpace.inclusion (le_of_eq heq_ord.symm))
            ((iterCommCLM hm (t - 1) ![X.coord i]).comp
              (BesselPotentialSpace.besselLineDerivCLM t (eVec n i)))
          have h2 := ContinuousLinearMap.opNorm_comp_le
            (iterCommCLM hm (t - 1) ![X.coord i])
            (BesselPotentialSpace.besselLineDerivCLM t (eVec n i))
          have hinc : ‖BesselPotentialSpace.inclusion (E := Rn n) (G := ℂ)
              (le_of_eq heq_ord.symm)‖ ≤ 1 :=
            BesselPotentialSpace.norm_inclusion_le _
          have hd : ‖BesselPotentialSpace.besselLineDerivCLM (E := Rn n) (F := ℂ)
              t (eVec n i)‖ ≤ 2 * π := by
            simpa using BesselPotentialSpace.norm_besselLineDerivCLM_le
              (E := Rn n) (F := ℂ) t (eVec n i)
          calc _ ≤ 1 * (‖iterCommCLM hm (t - 1) ![X.coord i]‖ *
                  ‖BesselPotentialSpace.besselLineDerivCLM (E := Rn n) (F := ℂ)
                    t (eVec n i)‖) :=
                h1.trans (mul_le_mul hinc h2 (norm_nonneg _) zero_le_one)
            _ ≤ 1 * ((C * Bᵢ i) * (2 * π)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul (hBᵢ i hm) hd (norm_nonneg _) (mul_nonneg hm.nonneg (hBᵢ0 i)))
                  zero_le_one
            _ = C * (Bᵢ i * (2 * π)) := by ring
      _ = C * ∑ i : Fin n, Bᵢ i * (2 * π) := by rw [← Finset.mul_sum]
  · simp only [L, sum_apply, toDistr_sum, ContinuousLinearMap.comp_apply,
      BesselPotentialSpace.toDistr_inclusion, toDistr_iterCommCLM_one,
      BesselPotentialSpace.toDistr_besselLineDerivCLM, X.vfOpTD_apply, map_sum,
      Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [td_fourierMultiplierCLM_lineDerivOp hm.hasTemperateGrowth]

/-- **Uniform second commutator `[X, [Y, m(D)]]`**: maps `H^t →L[ℂ] H^{t - s}` with
norm `≤ C * B`, where `B` depends only on `X, Y, s, t` and is independent of `m` and `C`. -/
theorem exists_vfDoubleCommCLM (X Y : SmoothCompactVF n) (s t : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {m : Rn n → ℂ} {C : ℝ},
        MultiplierBound m s 1 C → MultiplierBound m s 2 C →
        ∃ L : H^{t}(Rn n, ℂ) →L[ℂ] H^{t - s}(Rn n, ℂ),
          ‖L‖ ≤ C * B ∧
          ∀ u : H^{t}(Rn n, ℂ),
            (L u).toDistr =
              X.vfOpTD (Y.vfOpTD (TemperedDistribution.fourierMultiplierCLM ℂ m u.toDistr) -
                  TemperedDistribution.fourierMultiplierCLM ℂ m (Y.vfOpTD u.toDistr)) -
                (Y.vfOpTD (TemperedDistribution.fourierMultiplierCLM ℂ m (X.vfOpTD u.toDistr)) -
                  TemperedDistribution.fourierMultiplierCLM ℂ m
                    (Y.vfOpTD (X.vfOpTD u.toDistr))) := by
  have h1 : ∀ (k i : Fin n), ∃ B₁ : ℝ, 0 ≤ B₁ ∧
      ∀ {m : Rn n → ℂ} {C : ℝ} (hm1 : MultiplierBound m s 1 C),
        ‖iterCommCLM hm1 (t - 1) ![∂_{eVec n k} (Y.coord i)]‖ ≤ C * B₁ := fun k i ↦
    exists_norm_iterCommCLM_le 1 s (t - 1) ![∂_{eVec n k} (Y.coord i)]
  have h2 : ∀ (k i : Fin n), ∃ B₂ : ℝ, 0 ≤ B₂ ∧
      ∀ {m : Rn n → ℂ} {C : ℝ} (hm2 : MultiplierBound m s 2 C),
        ‖iterCommCLM hm2 (t - 2) ![X.coord k, Y.coord i]‖ ≤ C * B₂ := fun k i ↦
    exists_norm_iterCommCLM_le 2 s (t - 2) ![X.coord k, Y.coord i]
  have h3 : ∀ (i : Fin n), ∃ B₃ : ℝ, 0 ≤ B₃ ∧
      ∀ {m : Rn n → ℂ} {C : ℝ} (hm1 : MultiplierBound m s 1 C),
        ‖iterCommCLM hm1 (t - 1) ![Y.coord i]‖ ≤ C * B₃ := fun i ↦
    exists_norm_iterCommCLM_le 1 s (t - 1) ![Y.coord i]
  choose B₁ hB₁0 hB₁ using h1
  choose B₂ hB₂0 hB₂ using h2
  choose B₃ hB₃0 hB₃ using h3
  let M_X (k : Fin n) :=
    ‖BesselPotentialSpace.smulLeftCLM (E := Rn n) (F := ℂ) (t - s) (X.coord k)‖
  let M_dX (k i : Fin n) :=
    ‖BesselPotentialSpace.smulLeftCLM (E := Rn n) (F := ℂ) (t - 1)
      (∂_{eVec n i} (X.coord k))‖
  let B : ℝ := ∑ k : Fin n, ∑ i : Fin n,
    (M_X k * B₁ k i * (2 * π) + B₂ k i * (2 * π) ^ 2 + B₃ i * M_dX k i * (2 * π))
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦
    add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (hB₁0 k i)) (by positivity))
      (mul_nonneg (hB₂0 k i) (by positivity)))
      (mul_nonneg (mul_nonneg (hB₃0 i) (norm_nonneg _)) (by positivity))
  refine ⟨B, hB0, fun {m C} hm1 hm2 ↦ ?_⟩
  have heq1 : t - 1 - s + (1 : ℕ) = t - s := by push_cast; ring
  have heq2 : t - 2 - s + (2 : ℕ) = t - s := by push_cast; ring
  have heq_sub : t - 1 - 1 = t - 2 := by ring
  let term (k i : Fin n) : H^{t}(Rn n, ℂ) →L[ℂ] H^{t - s}(Rn n, ℂ) :=
    -(BesselPotentialSpace.smulLeftCLM (t - s) (X.coord k)).comp
        ((BesselPotentialSpace.inclusion (le_of_eq heq1.symm)).comp
          ((iterCommCLM hm1 (t - 1) ![∂_{eVec n k} (Y.coord i)]).comp
            (BesselPotentialSpace.besselLineDerivCLM t (eVec n i)))) +
      (BesselPotentialSpace.inclusion (le_of_eq heq2.symm)).comp
        ((iterCommCLM hm2 (t - 2) ![X.coord k, Y.coord i]).comp
          ((BesselPotentialSpace.inclusion (le_of_eq heq_sub.symm)).comp
            ((BesselPotentialSpace.besselLineDerivCLM (t - 1) (eVec n k)).comp
              (BesselPotentialSpace.besselLineDerivCLM t (eVec n i))))) +
      (BesselPotentialSpace.inclusion (le_of_eq heq1.symm)).comp
        ((iterCommCLM hm1 (t - 1) ![Y.coord i]).comp
          ((BesselPotentialSpace.smulLeftCLM (t - 1) (∂_{eVec n i} (X.coord k))).comp
            (BesselPotentialSpace.besselLineDerivCLM t (eVec n k))))
  let L : H^{t}(Rn n, ℂ) →L[ℂ] H^{t - s}(Rn n, ℂ) := ∑ k : Fin n, ∑ i : Fin n, term k i
  refine ⟨L, ?_, fun u ↦ ?_⟩
  · have hterm_le (k i : Fin n) :
        ‖term k i‖ ≤
          C * (M_X k * B₁ k i * (2 * π) + B₂ k i * (2 * π) ^ 2 +
            B₃ i * M_dX k i * (2 * π)) := by
      have hd (r : ℝ) (j : Fin n) :
          ‖BesselPotentialSpace.besselLineDerivCLM (E := Rn n) (F := ℂ)
            r (eVec n j)‖ ≤ 2 * π := by
        simpa using
          BesselPotentialSpace.norm_besselLineDerivCLM_le (E := Rn n) (F := ℂ) r (eVec n j)
      have hp1 : ‖-(BesselPotentialSpace.smulLeftCLM (t - s) (X.coord k)).comp
          ((BesselPotentialSpace.inclusion (le_of_eq heq1.symm)).comp
            ((iterCommCLM hm1 (t - 1) ![∂_{eVec n k} (Y.coord i)]).comp
              (BesselPotentialSpace.besselLineDerivCLM t (eVec n i))))‖ ≤
          C * (M_X k * B₁ k i * (2 * π)) := by
        rw [norm_neg]
        calc _ ≤ M_X k * (1 * ((C * B₁ k i) * (2 * π))) := by
              refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
              refine mul_le_mul (BesselPotentialSpace.norm_inclusion_le _) ?_
                (norm_nonneg _) zero_le_one
              refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
              exact mul_le_mul (hB₁ k i hm1) (hd t i) (norm_nonneg _)
                (mul_nonneg hm1.nonneg (hB₁0 k i))
          _ = C * (M_X k * B₁ k i * (2 * π)) := by ring
      have hp2 : ‖(BesselPotentialSpace.inclusion (le_of_eq heq2.symm)).comp
          ((iterCommCLM hm2 (t - 2) ![X.coord k, Y.coord i]).comp
            ((BesselPotentialSpace.inclusion (le_of_eq heq_sub.symm)).comp
              ((BesselPotentialSpace.besselLineDerivCLM (t - 1) (eVec n k)).comp
                (BesselPotentialSpace.besselLineDerivCLM t (eVec n i)))))‖ ≤
          C * (B₂ k i * (2 * π) ^ 2) := by
        calc _ ≤ 1 * ((C * B₂ k i) * (1 * ((2 * π) * (2 * π)))) := by
              refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
              refine mul_le_mul (BesselPotentialSpace.norm_inclusion_le _) ?_
                (norm_nonneg _) zero_le_one
              refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
              refine mul_le_mul (hB₂ k i hm2) ?_ (norm_nonneg _)
                (mul_nonneg hm2.nonneg (hB₂0 k i))
              refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
              refine mul_le_mul (BesselPotentialSpace.norm_inclusion_le _) ?_
                (norm_nonneg _) zero_le_one
              refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
              exact mul_le_mul (hd (t - 1) k) (hd t i) (norm_nonneg _) (by positivity)
          _ = C * (B₂ k i * (2 * π) ^ 2) := by ring
      have hp3 : ‖(BesselPotentialSpace.inclusion (le_of_eq heq1.symm)).comp
          ((iterCommCLM hm1 (t - 1) ![Y.coord i]).comp
            ((BesselPotentialSpace.smulLeftCLM (t - 1) (∂_{eVec n i} (X.coord k))).comp
              (BesselPotentialSpace.besselLineDerivCLM t (eVec n k))))‖ ≤
          C * (B₃ i * M_dX k i * (2 * π)) := by
        calc _ ≤ 1 * ((C * B₃ i) * (M_dX k i * (2 * π))) := by
              refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
              refine mul_le_mul (BesselPotentialSpace.norm_inclusion_le _) ?_
                (norm_nonneg _) zero_le_one
              refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
              refine mul_le_mul (hB₃ i hm1) ?_ (norm_nonneg _)
                (mul_nonneg hm1.nonneg (hB₃0 i))
              refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
              exact mul_le_mul_of_nonneg_left (hd t k) (norm_nonneg _)
          _ = C * (B₃ i * M_dX k i * (2 * π)) := by ring
      calc ‖term k i‖ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ C * (M_X k * B₁ k i * (2 * π)) + C * (B₂ k i * (2 * π) ^ 2) +
              C * (B₃ i * M_dX k i * (2 * π)) := add_le_add (add_le_add hp1 hp2) hp3
        _ = _ := by ring
    calc ‖L‖ ≤ ∑ k : Fin n, ∑ i : Fin n, ‖term k i‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ norm_sum_le _ _)
      _ ≤ ∑ k : Fin n, ∑ i : Fin n,
            C * (M_X k * B₁ k i * (2 * π) + B₂ k i * (2 * π) ^ 2 +
              B₃ i * M_dX k i * (2 * π)) :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ hterm_le k i
      _ = C * B := by simp only [B, Finset.mul_sum]
  · let T := TemperedDistribution.fourierMultiplierCLM (E := Rn n) ℂ m
    have hT_D (j : Fin n) (w : 𝓢'(Rn n, ℂ)) : T (∂_{eVec n j} w) = ∂_{eVec n j} (T w) :=
      td_fourierMultiplierCLM_lineDerivOp hm1.hasTemperateGrowth (eVec n j) w
    have hD_sub (j : Fin n) (w₁ w₂ : 𝓢'(Rn n, ℂ)) :
        ∂_{eVec n j} (w₁ - w₂) = ∂_{eVec n j} w₁ - ∂_{eVec n j} w₂ :=
      map_sub (LineDeriv.lineDerivOpCLM ℂ 𝓢'(Rn n, ℂ) (eVec n j)) w₁ w₂
    have hD_sum (j : Fin n) (f : Fin n → 𝓢'(Rn n, ℂ)) :
        ∂_{eVec n j} (∑ i : Fin n, f i) = ∑ i : Fin n, ∂_{eVec n j} (f i) := by
      simpa only [LineDeriv.lineDerivOpCLM_apply] using
        map_sum (LineDeriv.lineDerivOpCLM ℂ 𝓢'(Rn n, ℂ) (eVec n j)) f Finset.univ
    have hD_comm (j l : Fin n) (w : 𝓢'(Rn n, ℂ)) :
        ∂_{eVec n j} (∂_{eVec n l} w) = ∂_{eVec n l} (∂_{eVec n j} w) := by
      ext φ
      simp only [TemperedDistribution.lineDerivOp_apply_apply,
        LineDeriv.lineDerivOp_neg, neg_neg]
      rw [SchwartzMap.lineDerivOp_comm]
    have hD_smul (j : Fin n) (f : 𝓢(Rn n, ℂ)) (w : 𝓢'(Rn n, ℂ)) :
        ∂_{eVec n j} (TemperedDistribution.smulLeftCLM ℂ (f : Rn n → ℂ) w) =
          TemperedDistribution.smulLeftCLM ℂ
              ((∂_{eVec n j} f : 𝓢(Rn n, ℂ)) : Rn n → ℂ) w +
            TemperedDistribution.smulLeftCLM ℂ (f : Rn n → ℂ) (∂_{eVec n j} w) := by
      rw [TemperedDistribution.lineDerivOp_smulLeftCLM f.hasTemperateGrowth]
      have hfd : (fun x ↦ fderiv ℝ (f : Rn n → ℂ) x (eVec n j)) =
          ((∂_{eVec n j} f : 𝓢(Rn n, ℂ)) : Rn n → ℂ) :=
        funext fun x ↦ (SchwartzMap.lineDerivOp_apply_eq_fderiv (eVec n j) f x).symm
      rw [hfd]
    have hterm_distr (k i : Fin n) :
        (term k i u).toDistr =
          TemperedDistribution.smulLeftCLM ℂ (X.coord k : Rn n → ℂ)
            (∂_{eVec n k} (TemperedDistribution.smulLeftCLM ℂ (Y.coord i : Rn n → ℂ)
                (∂_{eVec n i} (T u.toDistr)) -
              T (TemperedDistribution.smulLeftCLM ℂ (Y.coord i : Rn n → ℂ)
                (∂_{eVec n i} u.toDistr)))) -
          (TemperedDistribution.smulLeftCLM ℂ (Y.coord i : Rn n → ℂ)
              (∂_{eVec n i} (T (TemperedDistribution.smulLeftCLM ℂ (X.coord k : Rn n → ℂ)
                (∂_{eVec n k} u.toDistr)))) -
            T (TemperedDistribution.smulLeftCLM ℂ (Y.coord i : Rn n → ℂ)
              (∂_{eVec n i} (TemperedDistribution.smulLeftCLM ℂ (X.coord k : Rn n → ℂ)
                (∂_{eVec n k} u.toDistr))))) := by
      let Mx := TemperedDistribution.smulLeftCLM (E := Rn n) ℂ (X.coord k : Rn n → ℂ)
      let My := TemperedDistribution.smulLeftCLM (E := Rn n) ℂ (Y.coord i : Rn n → ℂ)
      let Mdx := TemperedDistribution.smulLeftCLM (E := Rn n) ℂ
        ((∂_{eVec n i} (X.coord k) : 𝓢(Rn n, ℂ)) : Rn n → ℂ)
      let Mdy := TemperedDistribution.smulLeftCLM (E := Rn n) ℂ
        ((∂_{eVec n k} (Y.coord i) : 𝓢(Rn n, ℂ)) : Rn n → ℂ)
      have hL_eval : (term k i u).toDistr =
          -Mx (T (Mdy (∂_{eVec n i} u.toDistr)) - Mdy (T (∂_{eVec n i} u.toDistr))) +
          ((T (My (Mx (∂_{eVec n k} (∂_{eVec n i} u.toDistr)))) -
              My (T (Mx (∂_{eVec n k} (∂_{eVec n i} u.toDistr))))) -
            Mx (T (My (∂_{eVec n k} (∂_{eVec n i} u.toDistr))) -
              My (T (∂_{eVec n k} (∂_{eVec n i} u.toDistr))))) +
          (T (My (Mdx (∂_{eVec n k} u.toDistr))) - My (T (Mdx (∂_{eVec n k} u.toDistr)))) := by
        simp only [term, add_apply, neg_apply, BesselPotentialSpace.toDistr_add,
          BesselPotentialSpace.toDistr_neg, ContinuousLinearMap.comp_apply,
          BesselPotentialSpace.toDistr_smulLeftCLM, BesselPotentialSpace.toDistr_inclusion,
          toDistr_iterCommCLM_one, toDistr_iterCommCLM_two,
          BesselPotentialSpace.toDistr_besselLineDerivCLM, T, Mx, My, Mdx, Mdy]
      rw [hL_eval]
      change _ = Mx (∂_{eVec n k} (My (∂_{eVec n i} (T u.toDistr)) -
          T (My (∂_{eVec n i} u.toDistr)))) -
        (My (∂_{eVec n i} (T (Mx (∂_{eVec n k} u.toDistr)))) -
          T (My (∂_{eVec n i} (Mx (∂_{eVec n k} u.toDistr)))))
      rw [hD_sub k, hD_smul k (Y.coord i), ← hT_D k (My (∂_{eVec n i} u.toDistr)),
        hD_smul k (Y.coord i), ← hT_D i (Mx (∂_{eVec n k} u.toDistr)),
        hD_smul i (X.coord k), hD_comm i k]
      simp only [map_add, map_sub, hT_D]
      dsimp only [Mx, My, Mdx, Mdy]
      abel
    have hL_sum : (L u).toDistr = ∑ k : Fin n, ∑ i : Fin n, (term k i u).toDistr := by
      simp only [L, sum_apply, toDistr_sum]
    rw [hL_sum]
    simp_rw [hterm_distr, Finset.sum_sub_distrib]
    congr 1
    · rw [X.vfOpTD_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Y.vfOpTD_apply, Y.vfOpTD_apply, map_sum, ← Finset.sum_sub_distrib, hD_sum, map_sum]
    · congr 1
      · rw [Finset.sum_comm, Y.vfOpTD_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [X.vfOpTD_apply, map_sum, hD_sum, map_sum]
      · rw [Finset.sum_comm, Y.vfOpTD_apply, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [X.vfOpTD_apply, hD_sum, map_sum, map_sum]

/-- **Uniform cutoff-multiplier first commutator `[X, M_ψ m(D)]`**: maps
`H^t(ℝⁿ, ℂ) →L[ℂ] H^{t - s}(ℝⁿ, ℂ)` with norm `≤ C * B` (uniform in `m, C`). -/
theorem exists_vfCutoffCommCLM (X : SmoothCompactVF n) (ψ : 𝓢(Rn n, ℂ)) (s t : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {m : Rn n → ℂ} {C : ℝ},
        MultiplierBound m s 0 C → MultiplierBound m s 1 C →
        ∃ L : H^{t}(Rn n, ℂ) →L[ℂ] H^{t - s}(Rn n, ℂ),
          ‖L‖ ≤ C * B ∧
          ∀ u : H^{t}(Rn n, ℂ),
            (L u).toDistr =
              X.vfOpTD (TemperedDistribution.smulLeftCLM ℂ (ψ : Rn n → ℂ)
                  (TemperedDistribution.fourierMultiplierCLM ℂ m u.toDistr)) -
                TemperedDistribution.smulLeftCLM ℂ (ψ : Rn n → ℂ)
                  (TemperedDistribution.fourierMultiplierCLM ℂ m (X.vfOpTD u.toDistr)) := by
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_vfCommCLM X s t
  let M_Xψ :=
    ‖BesselPotentialSpace.smulLeftCLM (E := Rn n) (F := ℂ) (t - s) (X.vfOpSchwartz ψ)‖
  let M_ψ := ‖BesselPotentialSpace.smulLeftCLM (E := Rn n) (F := ℂ) (t - s) ψ‖
  refine ⟨M_Xψ + M_ψ * B₁, add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) hB₁0),
    fun {m C} hm0 hm1 ↦ ?_⟩
  obtain ⟨L₁, hL₁_norm, hL₁_distr⟩ := hB₁ hm1
  have heq0 : t - s + (0 : ℕ) = t - s := by simp
  let L : H^{t}(Rn n, ℂ) →L[ℂ] H^{t - s}(Rn n, ℂ) :=
    (BesselPotentialSpace.smulLeftCLM (t - s) (X.vfOpSchwartz ψ)).comp
        ((BesselPotentialSpace.inclusion (le_of_eq heq0.symm)).comp
          (iterCommCLM hm0 t ![])) -
      (BesselPotentialSpace.smulLeftCLM (t - s) ψ).comp L₁
  refine ⟨L, ?_, fun u ↦ ?_⟩
  · have hp1 : ‖(BesselPotentialSpace.smulLeftCLM (t - s) (X.vfOpSchwartz ψ)).comp
        ((BesselPotentialSpace.inclusion (le_of_eq heq0.symm)).comp
          (iterCommCLM hm0 t ![]))‖ ≤ C * M_Xψ := by
      calc _ ≤ M_Xψ * (1 * C) := by
            refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
            exact mul_le_mul (BesselPotentialSpace.norm_inclusion_le _)
              (norm_iterCommCLM_zero_le hm0 t) (norm_nonneg _) zero_le_one
        _ = C * M_Xψ := by ring
    have hp2 :
        ‖(BesselPotentialSpace.smulLeftCLM (t - s) ψ).comp L₁‖ ≤ C * (M_ψ * B₁) := by
      calc _ ≤ M_ψ * (C * B₁) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left hL₁_norm (norm_nonneg _))
        _ = C * (M_ψ * B₁) := by ring
    calc ‖L‖ ≤ _ := norm_sub_le _ _
      _ ≤ C * M_Xψ + C * (M_ψ * B₁) := add_le_add hp1 hp2
      _ = C * (M_Xψ + M_ψ * B₁) := by ring
  · simp only [L, sub_apply, BesselPotentialSpace.toDistr_sub,
      ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_smulLeftCLM,
      BesselPotentialSpace.toDistr_inclusion, toDistr_iterCommCLM_zero, hL₁_distr,
      X.vfOpTD_smulLeftCLM ψ, map_sub]
    abel

/-- **Uniform cutoff-multiplier double commutator `[X, [Y, M_ψ m(D)]]`**: maps
`H^t(ℝⁿ, ℂ) →L[ℂ] H^{t - s}(ℝⁿ, ℂ)` with norm `≤ C * B` (uniform in `m, C`). -/
theorem exists_vfCutoffDoubleCommCLM (X Y : SmoothCompactVF n) (ψ : 𝓢(Rn n, ℂ)) (s t : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {m : Rn n → ℂ} {C : ℝ},
        MultiplierBound m s 0 C → MultiplierBound m s 1 C → MultiplierBound m s 2 C →
        ∃ L : H^{t}(Rn n, ℂ) →L[ℂ] H^{t - s}(Rn n, ℂ),
          ‖L‖ ≤ C * B ∧
          ∀ u : H^{t}(Rn n, ℂ),
            (L u).toDistr =
              let A : 𝓢'(Rn n, ℂ) →L[ℂ] 𝓢'(Rn n, ℂ) :=
                (TemperedDistribution.smulLeftCLM ℂ (ψ : Rn n → ℂ)).comp
                  (TemperedDistribution.fourierMultiplierCLM ℂ m)
              X.vfOpTD (Y.vfOpTD (A u.toDistr) - A (Y.vfOpTD u.toDistr)) -
                (Y.vfOpTD (A (X.vfOpTD u.toDistr)) - A (Y.vfOpTD (X.vfOpTD u.toDistr))) := by
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_vfCutoffCommCLM X (Y.vfOpSchwartz ψ) s t
  obtain ⟨B₂, hB₂0, hB₂⟩ := exists_vfCommCLM Y s t
  obtain ⟨B₃, hB₃0, hB₃⟩ := exists_vfDoubleCommCLM X Y s t
  let M_Xψ :=
    ‖BesselPotentialSpace.smulLeftCLM (E := Rn n) (F := ℂ) (t - s) (X.vfOpSchwartz ψ)‖
  let M_ψ := ‖BesselPotentialSpace.smulLeftCLM (E := Rn n) (F := ℂ) (t - s) ψ‖
  refine ⟨B₁ + M_Xψ * B₂ + M_ψ * B₃,
    add_nonneg (add_nonneg hB₁0 (mul_nonneg (norm_nonneg _) hB₂0))
      (mul_nonneg (norm_nonneg _) hB₃0),
    fun {m C} hm0 hm1 hm2 ↦ ?_⟩
  obtain ⟨L₁, hL₁_norm, hL₁_distr⟩ := hB₁ hm0 hm1
  obtain ⟨L₂, hL₂_norm, hL₂_distr⟩ := hB₂ hm1
  obtain ⟨L₃, hL₃_norm, hL₃_distr⟩ := hB₃ hm1 hm2
  let L : H^{t}(Rn n, ℂ) →L[ℂ] H^{t - s}(Rn n, ℂ) :=
    L₁ - (BesselPotentialSpace.smulLeftCLM (t - s) (X.vfOpSchwartz ψ)).comp L₂ +
      (BesselPotentialSpace.smulLeftCLM (t - s) ψ).comp L₃
  refine ⟨L, ?_, fun u ↦ ?_⟩
  · have hp2 : ‖(BesselPotentialSpace.smulLeftCLM (t - s) (X.vfOpSchwartz ψ)).comp L₂‖ ≤
        C * (M_Xψ * B₂) := by
      calc _ ≤ M_Xψ * (C * B₂) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left hL₂_norm (norm_nonneg _))
        _ = C * (M_Xψ * B₂) := by ring
    have hp3 :
        ‖(BesselPotentialSpace.smulLeftCLM (t - s) ψ).comp L₃‖ ≤ C * (M_ψ * B₃) := by
      calc _ ≤ M_ψ * (C * B₃) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left hL₃_norm (norm_nonneg _))
        _ = C * (M_ψ * B₃) := by ring
    calc ‖L‖ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ C * B₁ + C * (M_Xψ * B₂) + C * (M_ψ * B₃) :=
          add_le_add (add_le_add hL₁_norm hp2) hp3
      _ = C * (B₁ + M_Xψ * B₂ + M_ψ * B₃) := by ring
  · dsimp only
    simp only [L, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
      BesselPotentialSpace.toDistr_add, BesselPotentialSpace.toDistr_sub,
      BesselPotentialSpace.toDistr_smulLeftCLM, hL₁_distr, hL₂_distr, hL₃_distr]
    rw [Y.vfOpTD_smulLeftCLM ψ, Y.vfOpTD_smulLeftCLM ψ]
    simp only [map_sub, map_add, X.vfOpTD_smulLeftCLM ψ]
    abel

/-- Specialized Schwartz-space first commutator bound `[Λ^r, X] : H^t → H^{t - r}`. -/
theorem exists_hNorm_comm_besselOpSchwartz_vfOpSchwartz (X : SmoothCompactVF n) (r t : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ u : 𝓢(Rn n, ℂ),
        hNorm (t - r)
          (besselOpSchwartz r (X.vfOpSchwartz u) - X.vfOpSchwartz (besselOpSchwartz r u)) ≤
          B * hNorm t u := by
  obtain ⟨C, hC⟩ := exists_multiplierBound_besselWeight (E := Rn n) r 1
  obtain ⟨B, hB0, hB⟩ := exists_vfCommCLM X r t
  obtain ⟨L, hL_norm, hL_distr⟩ := hB hC
  refine ⟨C * B, mul_nonneg hC.nonneg hB0, fun u ↦ ?_⟩
  have heq : L (SchwartzMap.toBesselPotentialSpaceCLM t 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM (t - r) 2
        (besselOpSchwartz r (X.vfOpSchwartz u) - X.vfOpSchwartz (besselOpSchwartz r u)) := by
    refine BesselPotentialSpace.ext ?_
    rw [hL_distr, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      SchwartzMap.toDistr_toBesselPotentialSpaceCLM, map_sub,
      X.vfOpTD_toTemperedDistributionCLM,
      TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq
        (besselWeight_hasTemperateGrowth r),
      TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq
        (besselWeight_hasTemperateGrowth r),
      X.vfOpTD_toTemperedDistributionCLM]
    rfl
  rw [hNorm, hNorm, ← heq]
  exact L.le_of_opNorm_le hL_norm _

/-- Specialized Schwartz-space second commutator bound `[X, [Y, Λ^r]] : H^t → H^{t - r}`. -/
theorem exists_hNorm_doubleComm_besselOpSchwartz_vfOpSchwartz
    (X Y : SmoothCompactVF n) (r t : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ u : 𝓢(Rn n, ℂ),
        hNorm (t - r)
          (X.vfOpSchwartz (Y.vfOpSchwartz (besselOpSchwartz r u) -
              besselOpSchwartz r (Y.vfOpSchwartz u)) -
            (Y.vfOpSchwartz (besselOpSchwartz r (X.vfOpSchwartz u)) -
              besselOpSchwartz r (Y.vfOpSchwartz (X.vfOpSchwartz u)))) ≤
          B * hNorm t u := by
  obtain ⟨C₁, hC₁⟩ := exists_multiplierBound_besselWeight (E := Rn n) r 1
  obtain ⟨C₂, hC₂⟩ := exists_multiplierBound_besselWeight (E := Rn n) r 2
  let C := max C₁ C₂
  have hm1 : MultiplierBound (besselWeight (E := Rn n) r) r 1 C :=
    MultiplierBound.of_le hC₁ (le_max_left _ _)
  have hm2 : MultiplierBound (besselWeight (E := Rn n) r) r 2 C :=
    MultiplierBound.of_le hC₂ (le_max_right _ _)
  obtain ⟨B, hB0, hB⟩ := exists_vfDoubleCommCLM X Y r t
  obtain ⟨L, hL_norm, hL_distr⟩ := hB hm1 hm2
  refine ⟨C * B, mul_nonneg hm1.nonneg hB0, fun u ↦ ?_⟩
  have heq : L (SchwartzMap.toBesselPotentialSpaceCLM t 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM (t - r) 2
        (X.vfOpSchwartz (Y.vfOpSchwartz (besselOpSchwartz r u) -
            besselOpSchwartz r (Y.vfOpSchwartz u)) -
          (Y.vfOpSchwartz (besselOpSchwartz r (X.vfOpSchwartz u)) -
            besselOpSchwartz r (Y.vfOpSchwartz (X.vfOpSchwartz u)))) := by
    refine BesselPotentialSpace.ext ?_
    rw [hL_distr, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      SchwartzMap.toDistr_toBesselPotentialSpaceCLM]
    simp only [map_sub, X.vfOpTD_toTemperedDistributionCLM, Y.vfOpTD_toTemperedDistributionCLM,
      TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq
        (besselWeight_hasTemperateGrowth r)]
    rfl
  rw [hNorm, hNorm, ← heq]
  exact L.le_of_opNorm_le hL_norm _

end UniformVFCommutators

end Hormander
