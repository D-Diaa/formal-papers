module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Analysis.PseudodifferentialHyperbolic.KreissEnergy

import PaperLib.Analysis.PseudodifferentialHyperbolic.FeffermanProof
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.SchwartzSpace.Prod
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The Fefferman–Phong Lower Bound, Base Cases, Corollaries, and Sharpness

Registers the canonical Fefferman–Phong lower bound (1978) for real-valued nonnegative uniform
scalar symbols `a ∈ S²_{\mathrm{unif}}(ℝⁿ)` as a `megatheorem`, derives its standard
`@[megatheorem_corollary]` consequences, and proves base cases under standard Lean axioms and
hypothesis-sharpness
counterexamples including the Brummelhuis–Hörmander `2 × 2` Hermitian system failure.

## Main declarations

* `TauCeti.Symbol.scalar_adjoint_eq_self_iff`: self-adjointness characterization for scalar
  operators `ℂ →L[ℂ] ℂ`.
* `TauCeti.Symbol.feffermanPhong_ofFrequency`, `TauCeti.Symbol.laplacianSymbol`,
  `TauCeti.Symbol.laplacianSymbol_def`, `TauCeti.Symbol.coefficient_laplacianSymbol`,
  `TauCeti.Symbol.isUniform_laplacianSymbol`, `TauCeti.Symbol.adjoint_coefficient_laplacianSymbol`,
  `TauCeti.Symbol.re_coefficient_laplacianSymbol_nonneg`, `TauCeti.Symbol.feffermanPhong_laplacian`,
  `TauCeti.Symbol.feffermanPhong_ofSpatial`, `TauCeti.Symbol.feffermanPhong_of_order_zero`:
  base cases under standard Lean axioms for frequency-only, negative Laplacian, spatial `C^∞_b`,
  and order-`0`
  symbols.
* `TauCeti.Symbol.feffermanPhong_lowerBound`: canonical Fefferman–Phong lower bound `megatheorem`.
* `TauCeti.Symbol.feffermanPhong_re_ge`, `TauCeti.Symbol.feffermanPhong_shifted`,
  `TauCeti.Symbol.feffermanPhong_elliptic_coercive`, `TauCeti.Symbol.feffermanPhong_monotone`,
  `TauCeti.Symbol.feffermanPhong_of_high_freq_nonneg`, `TauCeti.Symbol.feffermanPhong_sharpGarding`:
  `@[megatheorem_corollary]` consequences of the Fefferman–Phong lower bound.
* `TauCeti.Symbol.exists_nonneg_hermitian_system_feffermanPhong_failure`,
  `TauCeti.Symbol.not_feffermanPhong_neg_laplacian`,
  `TauCeti.Symbol.not_feffermanPhong_of_nonSelfAdjoint`: proved under standard Lean axioms,
  hypothesis-sharpness
  counterexamples.
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Finset Metric Set Filter
open scoped ContDiff RealInnerProductSpace InnerProductSpace SchwartzMap BesselPotentialSpace
  ENNReal LineDeriv Topology

namespace TauCeti.Symbol

section ScalarHelpers

/-- A continuous `ℂ`-linear operator `T : ℂ →L[ℂ] ℂ` is self-adjoint iff `T 1` is real. -/
theorem scalar_adjoint_eq_self_iff (T : ℂ →L[ℂ] ℂ) : T.adjoint = T ↔ (T 1).im = 0 := by
  have h1 : T.adjoint 1 = starRingEnd ℂ (T 1) := by
    have h := ContinuousLinearMap.adjoint_inner_left T 1 1
    simp only [RCLike.inner_apply, map_one, one_mul, mul_one] at h
    exact (starRingEnd_self_apply _).symm.trans (congrArg (starRingEnd ℂ) h)
  exact ⟨fun hadj ↦ Complex.conj_eq_iff_im.mp (h1.symm.trans (by rw [hadj])),
    fun him ↦ by ext; rw [h1, Complex.conj_eq_iff_im.mpr him]⟩

private lemma scalar_eq_re_smul_id {T : ℂ →L[ℂ] ℂ} (hadj : T.adjoint = T) :
    T = ((T 1).re : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
  ext; exact Complex.ext (by simp) (by simp [(scalar_adjoint_eq_self_iff T).1 hadj])

private lemma adjoint_ofReal_smul_id (r : ℝ) :
    ((r : ℂ) • ContinuousLinearMap.id ℂ ℂ).adjoint = (r : ℂ) • ContinuousLinearMap.id ℂ ℂ :=
  (scalar_adjoint_eq_self_iff _).2 (by simp)

private lemma re_ofReal_mul_inner_self {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (c : ℝ) (x : U) : ((c : ℂ) * ⟪x, x⟫_ℂ).re = c * ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K, sq, sq]; simp

private lemma re_integral_inner_quantize_eq {n : ℕ} {m : ℝ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {a : Symbol n V V m} (ha : a.IsUniform)
    (u : 𝓢(CoordinateSpace n, V)) :
    (∫ x, ⟪quantizeSchwartzValue a.coefficient u x, u x⟫_ℂ).re =
      ∫ x, (⟪quantizeSchwartzValue a.coefficient u x, u x⟫_ℂ).re :=
  (integral_re ((L2.integrable_inner (𝕜 := ℂ) ((quantizeUniformCLM a ha u).toLp 2 volume)
    (u.toLp 2 volume)).congr (by
      filter_upwards [(quantizeUniformCLM a ha u).coeFn_toLp 2 volume, u.coeFn_toLp 2 volume]
        with x h₁ h₂; rw [h₁, h₂, quantizeUniformCLM_apply]))).symm

private lemma integral_re_inner_const_id {n : ℕ} (c : ℝ) (u : 𝓢(CoordinateSpace n, ℂ)) :
    (∫ x, ⟪quantizeSchwartzValue
      (Symbol.const ((c : ℂ) • ContinuousLinearMap.id ℂ ℂ)).coefficient u x, u x⟫_ℂ).re =
      c * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 := by
  rw [show ∫ x, ⟪quantizeSchwartzValue
      (Symbol.const ((c : ℂ) • ContinuousLinearMap.id ℂ ℂ)).coefficient u x, u x⟫_ℂ =
      (c : ℂ) * ⟪u.toLp 2 volume, u.toLp 2 volume⟫_ℂ by
    rw [SchwartzMap.inner_toL2_toL2_eq (μ := volume), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [← quantizeUniformCLM_apply _ (isUniform_const _), quantizeUniformCLM_const,
        SchwartzMap.postcompCLM_apply, smul_apply, ContinuousLinearMap.id_apply, inner_smul_left,
        Complex.conj_ofReal]), re_ofReal_mul_inner_self]

private lemma fourierTransformₗᵢ_toLp_eq {n : ℕ} (u : 𝓢(CoordinateSpace n, ℂ)) :
    (Lp.fourierTransformₗᵢ (CoordinateSpace n) ℂ) (u.toLp 2 volume) = (𝓕 u).toLp 2 volume :=
  SchwartzMap.toLp_fourier_eq u

private lemma re_integral_inner_quantize_snd_eq {n : ℕ} {m : ℝ} {a : Symbol n ℂ ℂ m}
    {b : CoordinateSpace n → ℂ →L[ℂ] ℂ} (hcoeff : a.coefficient = fun p ↦ b p.2)
    (hb : b.HasTemperateGrowth) (hadj : ∀ ξ, (b ξ).adjoint = b ξ) (u : 𝓢(CoordinateSpace n, ℂ)) :
    (∫ x, ⟪quantizeSchwartzValue a.coefficient u x, u x⟫_ℂ).re =
      ∫ ζ : CoordinateSpace n, (b ((2 * π) • ζ) 1).re * ‖𝓕 u ζ‖ ^ 2 := by
  let Bu := quantizeFrequencyCLM b u
  have hint : Integrable fun ζ : CoordinateSpace n ↦ ⟪𝓕 Bu ζ, 𝓕 u ζ⟫_ℂ :=
    (L2.integrable_inner (𝕜 := ℂ) ((𝓕 Bu).toLp 2 volume) ((𝓕 u).toLp 2 volume)).congr
      (by filter_upwards [(𝓕 Bu).coeFn_toLp 2 volume, (𝓕 u).coeFn_toLp 2 volume] with ζ h₁ h₂
          rw [h₁, h₂])
  rw [show ∫ x, ⟪quantizeSchwartzValue a.coefficient u x, u x⟫_ℂ = ∫ ζ, ⟪𝓕 Bu ζ, 𝓕 u ζ⟫_ℂ by
      rw [show ∫ x, ⟪quantizeSchwartzValue a.coefficient u x, u x⟫_ℂ = ∫ x, ⟪Bu x, u x⟫_ℂ from
          integral_congr_ae (.of_forall fun x ↦ by
            dsimp only [Bu]; rw [hcoeff, quantizeSchwartzValue_comp_snd hb]),
        ← SchwartzMap.inner_toL2_toL2_eq (μ := volume),
        ← (Lp.fourierTransformₗᵢ (CoordinateSpace n) ℂ).inner_map_map, fourierTransformₗᵢ_toLp_eq,
        fourierTransformₗᵢ_toLp_eq, SchwartzMap.inner_toL2_toL2_eq (μ := volume)],
    show (∫ ζ, ⟪𝓕 Bu ζ, 𝓕 u ζ⟫_ℂ).re = RCLike.re (∫ ζ, ⟪𝓕 Bu ζ, 𝓕 u ζ⟫_ℂ) from rfl,
    ← integral_re hint]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_); dsimp only [Bu]
  rw [fourier_quantizeFrequencyCLM_apply hb u ζ]
  conv_lhs => rw [scalar_eq_re_smul_id (hadj _), smul_apply, ContinuousLinearMap.id_apply,
    inner_smul_left, Complex.conj_ofReal]
  exact re_ofReal_mul_inner_self (U := ℂ) _ _

private lemma integral_inner_besselPotential_two {n : ℕ} (u : 𝓢(CoordinateSpace n, ℂ)) :
    (∫ x, ⟪quantizeSchwartzValue (besselPotential 2 : Symbol n ℂ ℂ 2).coefficient u x, u x⟫_ℂ).re =
      ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 u‖ ^ 2 := by
  have hb : (fun ξ : CoordinateSpace n ↦
      (((1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ ((2 : ℝ) / 2) : ℝ) : ℂ) •
        ContinuousLinearMap.id ℂ ℂ).HasTemperateGrowth :=
    (by fun_prop : (fun ξ : CoordinateSpace n ↦
      (((1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ^ ((2 : ℝ) / 2) : ℝ) : ℂ)).HasTemperateGrowth).smul
      (Function.HasTemperateGrowth.const _)
  have hm := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier 1 u 2
  rw [re_integral_inner_quantize_snd_eq (funext (coefficient_besselPotential 2)) hb
    (fun _ ↦ adjoint_ofReal_smul_id _) u, SchwartzMap.norm_toBesselPotentialSpaceCLM,
    ← Lp.norm_toLp _ hm, MemLp.norm_toLp_sq]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_); dsimp only
  have hsq : ((1 + ‖ζ‖ ^ 2) ^ ((1 : ℝ) / 2)) ^ 2 = 1 + ‖ζ‖ ^ 2 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
  rw [inv_smul_smul₀ Real.two_pi_pos.ne', show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one,
    smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one, Complex.ofReal_re,
    smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, hsq]

end ScalarHelpers

/-! ### Base cases (under standard Lean axioms) -/

section BaseCases

/-- **Base Case (under standard Lean axioms) 1**: every frequency-only self-adjoint nonnegative
symbol in `S^m(ℝⁿ)`
satisfies the Fefferman–Phong lower bound with sharp constant `C = 0`. -/
theorem feffermanPhong_ofFrequency {n : ℕ} {m : ℝ} {b : CoordinateSpace n → ℂ →L[ℂ] ℂ}
    (hb : ContDiff ℝ ∞ b)
    (hbound : ∀ k : ℕ, ∃ C, ∀ ξ, ‖iteratedFDeriv ℝ k b ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - k) / 2))
    (hadj : ∀ ξ, (b ξ).adjoint = b ξ) (hnn : ∀ ξ, 0 ≤ (b ξ 1).re)
    (u : 𝓢(CoordinateSpace n, ℂ)) :
    0 ≤ (∫ x, ⟪quantizeSchwartzValue (ofFrequency b hb hbound).coefficient u x, u x⟫_ℂ).re := by
  rw [re_integral_inner_quantize_snd_eq (funext (coefficient_ofFrequency hb hbound))
    (Function.HasTemperateGrowth.of_norm_iteratedFDeriv_le_one_add_norm_sq_rpow hb hbound) hadj u]
  exact integral_nonneg fun ζ ↦ mul_nonneg (hnn _) (sq_nonneg _)

/-- The negative Laplacian symbol `a(x, ξ) = ‖ξ‖² • id_ℂ` in `S²(ℝⁿ)`. -/
def laplacianSymbol (n : ℕ) : Symbol n ℂ ℂ 2 :=
  ∑ j : Fin n, Symbol.inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2)
    ((ofInner (EuclideanSpace.single j 1) : Symbol n ℂ ℂ 1).comp
      (ofInner (EuclideanSpace.single j 1)))

/-- Definitional unfolding of `TauCeti.Symbol.laplacianSymbol`. -/
lemma laplacianSymbol_def (n : ℕ) :
    laplacianSymbol n = ∑ j : Fin n, Symbol.inclusion (by norm_num : (1 : ℝ) + 1 ≤ 2)
      ((ofInner (EuclideanSpace.single j 1) : Symbol n ℂ ℂ 1).comp
        (ofInner (EuclideanSpace.single j 1))) := by rw [laplacianSymbol]

/-- Pointwise coefficient of `laplacianSymbol n`: `‖ξ‖² • id_ℂ`. -/
@[simp, grind =]
theorem coefficient_laplacianSymbol (n : ℕ) (p : CoordinateSpace n × CoordinateSpace n) :
    (laplacianSymbol n).coefficient p = ((‖p.2‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
  rw [laplacianSymbol, coefficient_sum, Finset.sum_apply, EuclideanSpace.norm_sq_eq,
    Complex.ofReal_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [coefficient_inclusion, coefficient_comp, coefficient_ofInner,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, ContinuousLinearMap.id_comp,
    smul_smul, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial,
    Real.norm_eq_abs, sq_abs, ← sq, ← Complex.ofReal_pow]

/-- The negative Laplacian symbol `laplacianSymbol n` is uniform of order `2`. -/
theorem isUniform_laplacianSymbol (n : ℕ) : (laplacianSymbol n).IsUniform :=
  isUniform_sum Finset.univ fun j _ ↦
    ((isUniform_ofInner (EuclideanSpace.single j 1)).comp
      (isUniform_ofInner (EuclideanSpace.single j 1))).inclusion _

/-- The negative Laplacian symbol is pointwise self-adjoint. -/
theorem adjoint_coefficient_laplacianSymbol (n : ℕ) (z : CoordinateSpace n × CoordinateSpace n) :
    ((laplacianSymbol n).coefficient z).adjoint = (laplacianSymbol n).coefficient z := by
  rw [coefficient_laplacianSymbol, adjoint_ofReal_smul_id]

/-- The negative Laplacian symbol is pointwise nonnegative. -/
theorem re_coefficient_laplacianSymbol_nonneg (n : ℕ) (z : CoordinateSpace n × CoordinateSpace n) :
    0 ≤ ((laplacianSymbol n).coefficient z 1).re := by
  rw [coefficient_laplacianSymbol, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one,
    Complex.ofReal_re]; exact sq_nonneg _

/-- **Base Case (under standard Lean axioms) 2**: the negative Laplacian symbol `a(x, ξ) = ‖ξ‖² •
id_ℂ` satisfies the
Fefferman–Phong lower bound with sharp constant `C = 0`. -/
theorem feffermanPhong_laplacian (n : ℕ) (u : 𝓢(CoordinateSpace n, ℂ)) :
    -(∫ x, ⟪quantizeSchwartzValue (laplacianSymbol n).coefficient u x, u x⟫_ℂ).re ≤
      0 * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 := by
  have hb : (fun ξ : CoordinateSpace n ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
      |>.HasTemperateGrowth :=
    (Complex.hasTemperateGrowth_ofReal.comp (Function.hasTemperateGrowth_norm_sq _)).smul
      (Function.HasTemperateGrowth.const _)
  rw [re_integral_inner_quantize_snd_eq (funext (coefficient_laplacianSymbol n)) hb
    (fun _ ↦ adjoint_ofReal_smul_id _) u, zero_mul, neg_nonpos]
  exact integral_nonneg fun ζ ↦ by
    dsimp only; rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one,
      Complex.ofReal_re]; positivity

/-- **Base Case (under standard Lean axioms) 3**: every smooth nonnegative `C^∞_b` spatial
  multiplier
`f(x)` embeds
into `S²_{\mathrm{unif}}(ℝⁿ)` as a self-adjoint nonnegative symbol satisfying Fefferman–Phong
with sharp constant `C = 0`. -/
theorem feffermanPhong_ofSpatial {n : ℕ} {f : CoordinateSpace n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hbd : ∀ α : List (Fin n), ∃ C, ∀ x, ‖coordinateDeriv α f x‖ ≤ C) (hnn : ∀ x, 0 ≤ f x) :
    ∃ a : Symbol n ℂ ℂ 2, a.IsUniform ∧
      (∀ x ξ, a.coefficient (x, ξ) = (f x : ℂ) • ContinuousLinearMap.id ℂ ℂ) ∧
      (∀ z, (a.coefficient z).adjoint = a.coefficient z) ∧ (∀ z, 0 ≤ (a.coefficient z 1).re) ∧
      ∀ u : 𝓢(CoordinateSpace n, ℂ),
        0 ≤ (∫ x, ⟪quantizeSchwartzValue a.coefficient u x, u x⟫_ℂ).re := by
  let L : ℝ →L[ℝ] (ℂ →L[ℂ] ℂ) := Complex.ofRealCLM.smulRight (ContinuousLinearMap.id ℂ ℂ)
  let a₀ : Symbol n ℂ ℂ 0 := ofSpatial (L ∘ f) (L.contDiff.comp hf)
  have ha₀ : a₀.IsUniform := (isUniform_ofSpatial_iff (L.contDiff.comp hf)).2 fun α ↦ by
    obtain ⟨C, hC⟩ := hbd α; refine ⟨‖L‖ * max C 0, fun x ↦ ?_⟩
    rw [L.coordinateDeriv_comp_left α (hf.of_le (by simp))]
    exact (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((hC x).trans (le_max_left _ _)) (norm_nonneg _))
  let a : Symbol n ℂ ℂ 2 := Symbol.inclusion (by norm_num : (0 : ℝ) ≤ 2) a₀
  have hcoeff (x ξ) : a.coefficient (x, ξ) = (f x : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
    simp [a, a₀, L]
  refine ⟨a, ha₀.inclusion _, hcoeff, fun ⟨_, _⟩ ↦ by rw [hcoeff, adjoint_ofReal_smul_id],
    fun ⟨x, _⟩ ↦ by simp [hcoeff, hnn x], fun u ↦ ?_⟩
  rw [re_integral_inner_quantize_eq (ha₀.inclusion _) u]
  refine integral_nonneg fun x ↦ ?_
  rw [show quantizeSchwartzValue a.coefficient u x = (f x : ℂ) * u x by
      rw [show a.coefficient = fun p ↦ (L ∘ f) p.1 from funext fun ⟨_, _⟩ ↦ by simp [hcoeff, L],
        quantizeSchwartzValue_comp_fst (L ∘ f)]; simp [L],
    ← smul_eq_mul, inner_smul_left, Complex.conj_ofReal, re_ofReal_mul_inner_self]
  exact mul_nonneg (hnn x) (sq_nonneg _)

/-- **Base Case (under standard Lean axioms) 4**: every order-`0` uniform scalar symbol included
  into
`S²(ℝⁿ)`
satisfies the Fefferman–Phong lower bound directly from Calderón–Vaillancourt `L²` boundedness. -/
theorem feffermanPhong_of_order_zero {n : ℕ} (a₀ : Symbol n ℂ ℂ 0) (ha₀ : a₀.IsUniform) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, ℂ),
      -(∫ x, ⟪quantizeSchwartzValue
        (Symbol.inclusion (by norm_num : (0 : ℝ) ≤ 2) a₀).coefficient u x, u x⟫_ℂ).re ≤
        C * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := ha₀.exists_abs_re_integral_inner_quantize_order_zero_le
  exact ⟨C, hC0, fun u ↦ by simpa only [coefficient_inclusion] using (neg_le_abs _).trans (hC u)⟩

end BaseCases

/-! ### Canonical Fefferman–Phong megatheorem -/

section Megatheorem

/-- **Fefferman–Phong Lower Bound (1978).** Every real-valued (pointwise self-adjoint),
pointwise nonnegative uniform scalar symbol `a ∈ S²_{\mathrm{unif}}(ℝⁿ)` satisfies the `L²` lower
bound `-(Re ∫ ⟪Op(a) u, u⟫) ≤ C ‖u‖_{L²}²` on Schwartz space.

Reference: C. Fefferman and D. H. Phong, *On positivity of pseudo-differential operators*,
Proc. Nat. Acad. Sci. U.S.A. **75** (1978), 4673–4674. -/
theorem feffermanPhong_lowerBound {n : ℕ} (a : Symbol n ℂ ℂ 2) (ha : a.IsUniform)
    (hadj : ∀ z, (a.coefficient z).adjoint = a.coefficient z)
    (hnn : ∀ z, 0 ≤ (a.coefficient z 1).re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, ℂ),
      -(∫ x, ⟪quantizeSchwartzValue a.coefficient u x, u x⟫_ℂ).re ≤
        C * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 :=
  feffermanPhong_lowerBound_proof a ha hadj hnn

end Megatheorem

/-! ### Corollaries of the Fefferman–Phong lower bound -/

section Corollaries

/-- Lower-bound form `-C ‖u‖_{L²}² ≤ Re ∫ ⟪Op(a) u, u⟫` of the Fefferman–Phong inequality. -/
theorem feffermanPhong_re_ge {n : ℕ} (a : Symbol n ℂ ℂ 2) (ha : a.IsUniform)
    (hadj : ∀ z, (a.coefficient z).adjoint = a.coefficient z)
    (hnn : ∀ z, 0 ≤ (a.coefficient z 1).re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, ℂ),
      -C * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 ≤
        (∫ x, ⟪quantizeSchwartzValue a.coefficient u x, u x⟫_ℂ).re := by
  obtain ⟨C, hC0, hC⟩ := feffermanPhong_lowerBound a ha hadj hnn
  exact ⟨C, hC0, fun u ↦ by linarith [hC u]⟩

/-- Shifted Fefferman–Phong inequality: if `c₀ ≤ Re(a(x, ξ) 1)` everywhere, then
`(c₀ - C) ‖u‖_{L²}² ≤ Re ∫ ⟪Op(a) u, u⟫`. -/
theorem feffermanPhong_shifted {n : ℕ} (a : Symbol n ℂ ℂ 2) (ha : a.IsUniform)
    (hadj : ∀ z, (a.coefficient z).adjoint = a.coefficient z) {c₀ : ℝ}
    (hlb : ∀ z, c₀ ≤ (a.coefficient z 1).re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, ℂ),
      (c₀ - C) * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 ≤
        (∫ x, ⟪quantizeSchwartzValue a.coefficient u x, u x⟫_ℂ).re := by
  let cSym : Symbol n ℂ ℂ 2 := Symbol.inclusion (by norm_num : (0 : ℝ) ≤ 2)
    (Symbol.const ((c₀ : ℂ) • ContinuousLinearMap.id ℂ ℂ))
  have hcSym : cSym.IsUniform := (isUniform_const _).inclusion _
  obtain ⟨C, hC0, hC⟩ := feffermanPhong_lowerBound (a - cSym) (ha.sub hcSym)
    (fun z ↦ by rw [coefficient_sub, Pi.sub_apply, map_sub, hadj z]; simp only [cSym,
      coefficient_inclusion, coefficient_const, adjoint_ofReal_smul_id])
    (fun z ↦ by simp [cSym]; linarith [hlb z])
  exact ⟨C, hC0, fun u ↦ by
    have h1 := hC u; rw [integral_inner_quantize_sub ha hcSym u, Complex.sub_re] at h1
    simp only [cSym, coefficient_inclusion, integral_re_inner_const_id] at h1; linarith⟩

/-- Elliptic coercivity: if `c₀ (1 + ‖(2π)⁻¹ ξ‖²) ≤ Re(a(x, ξ) 1)` everywhere, then
`c₀ ‖u‖_{H¹}² - C ‖u‖_{L²}² ≤ Re ∫ ⟪Op(a) u, u⟫`. -/
theorem feffermanPhong_elliptic_coercive {n : ℕ} (a : Symbol n ℂ ℂ 2) (ha : a.IsUniform)
    (hadj : ∀ z, (a.coefficient z).adjoint = a.coefficient z) {c₀ : ℝ}
    (hell : ∀ x ξ, c₀ * (1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) ≤ (a.coefficient (x, ξ) 1).re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, ℂ),
      c₀ * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 u‖ ^ 2 -
        C * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 ≤
        (∫ x, ⟪quantizeSchwartzValue a.coefficient u x, u x⟫_ℂ).re := by
  let b : Symbol n ℂ ℂ 2 := (c₀ : ℂ) • (besselPotential 2 : Symbol n ℂ ℂ 2)
  have hb : b.IsUniform := (isUniform_besselPotential 2).smul (c₀ : ℂ)
  have hb_coeff (x ξ) : b.coefficient (x, ξ) =
      ((c₀ * (1 + ‖(2 * π)⁻¹ • ξ‖ ^ 2) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
    simp only [b, coefficient_smul, Pi.smul_apply, coefficient_besselPotential,
      show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, smul_smul, Complex.ofReal_mul]
  obtain ⟨C, hC0, hC⟩ := feffermanPhong_lowerBound (a - b) (ha.sub hb)
    (fun ⟨x, ξ⟩ ↦ by rw [coefficient_sub, Pi.sub_apply, map_sub, hadj (x, ξ), hb_coeff,
      adjoint_ofReal_smul_id])
    (fun ⟨x, ξ⟩ ↦ by
      rw [coefficient_sub, Pi.sub_apply, sub_apply, hb_coeff, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re]
      linarith [hell x ξ])
  refine ⟨C, hC0, fun u ↦ ?_⟩
  have hb_int : (∫ x, ⟪quantizeSchwartzValue b.coefficient u x, u x⟫_ℂ).re =
      c₀ * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 u‖ ^ 2 := by
    rw [show ∫ x, ⟪quantizeSchwartzValue b.coefficient u x, u x⟫_ℂ =
        (c₀ : ℂ) * ∫ x, ⟪quantizeSchwartzValue
          (besselPotential 2 : Symbol n ℂ ℂ 2).coefficient u x, u x⟫_ℂ by
      rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun x ↦ by
        dsimp only [b]; rw [coefficient_smul, quantizeSchwartzValue_smul_left, inner_smul_left,
          Complex.conj_ofReal]), Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, integral_inner_besselPotential_two]
  have h1 := hC u; rw [integral_inner_quantize_sub ha hb u, Complex.sub_re, hb_int] at h1; linarith

/-- Monotonicity of quantization modulo `L²`-bounded errors for real-valued symbols in `S²_unif`. -/
theorem feffermanPhong_monotone {n : ℕ} (a b : Symbol n ℂ ℂ 2) (ha : a.IsUniform)
    (hb : b.IsUniform) (hadj_a : ∀ z, (a.coefficient z).adjoint = a.coefficient z)
    (hadj_b : ∀ z, (b.coefficient z).adjoint = b.coefficient z)
    (hle : ∀ z, (a.coefficient z 1).re ≤ (b.coefficient z 1).re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, ℂ),
      (∫ x, ⟪quantizeSchwartzValue a.coefficient u x, u x⟫_ℂ).re ≤
        (∫ x, ⟪quantizeSchwartzValue b.coefficient u x, u x⟫_ℂ).re +
          C * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := feffermanPhong_lowerBound (b - a) (hb.sub ha)
    (fun z ↦ by simp [hadj_a z, hadj_b z]) (fun z ↦ by simp; linarith [hle z])
  exact ⟨C, hC0, fun u ↦ by
    have h1 := hC u; rw [integral_inner_quantize_sub hb ha u, Complex.sub_re] at h1; linarith⟩

/-- High-frequency Fefferman–Phong inequality: if `a ∈ S²_unif` is real-valued and nonnegative for
`‖ξ‖ ≥ R`, then it satisfies the `L²` Fefferman–Phong lower bound. -/
theorem feffermanPhong_of_high_freq_nonneg {n : ℕ} (a : Symbol n ℂ ℂ 2) (ha : a.IsUniform)
    (hadj : ∀ z, (a.coefficient z).adjoint = a.coefficient z) {R : ℝ} (hR : 0 ≤ R)
    (hnn : ∀ x ξ, R ≤ ‖ξ‖ → 0 ≤ (a.coefficient (x, ξ) 1).re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, ℂ),
      -(∫ x, ⟪quantizeSchwartzValue a.coefficient u x, u x⟫_ℂ).re ≤
        C * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 := by
  obtain ⟨M₀, hM₀0, hM₀⟩ := isUniform_iff.1 ha [] []
  let M : ℝ := M₀ * (1 + (R + 1) ^ 2)
  let b_ξ : ContDiffBump (0 : CoordinateSpace n) := ⟨R + 1, R + 2, by positivity, by linarith⟩
  let g : CoordinateSpace n → ℂ →L[ℂ] ℂ :=
    fun ξ ↦ ((M * b_ξ ξ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ
  have hg_smooth : ContDiff ℝ ∞ g :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul b_ξ.contDiff)).smul contDiff_const
  have hg_bound (k : ℕ) : ∃ C, ∀ ξ,
      ‖iteratedFDeriv ℝ k g ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (((0 : ℝ) - k) / 2) := by
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : CoordinateSpace n) (R + 2))
      |>.exists_bound_of_continuousOn
        (hg_smooth.continuous_iteratedFDeriv (m := k) (by simp)).continuousOn
    let w₀ : ℝ := (1 + (R + 2) ^ 2) ^ (((0 : ℝ) - k) / 2); have hw₀ : 0 < w₀ := by positivity
    refine ⟨max B 0 / w₀, fun ξ ↦ ?_⟩
    by_cases hξ : ‖ξ‖ ≤ R + 2
    · exact ((hB ξ (mem_closedBall_zero_iff.2 hξ)).trans (le_max_left B 0)).trans
        ((by field_simp [hw₀.ne'] : max B 0 = (max B 0 / w₀) * w₀).le.trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr)
            (by linarith [Nat.cast_nonneg (α := ℝ) k])) (by positivity)))
    · have hzero : g =ᶠ[𝓝 ξ] (fun _ ↦ 0) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds
          (by simpa [mem_closedBall_zero_iff] using not_le.1 hξ :
            ξ ∈ (closedBall (0 : CoordinateSpace n) (R + 2))ᶜ)] with η hη
        rw [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le] at hη
        simp [g, b_ξ.zero_of_le_dist (by simpa [b_ξ, dist_zero_right] using hη.le)]
      have h0 : iteratedFDeriv ℝ k (fun _ : CoordinateSpace n ↦ (0 : ℂ →L[ℂ] ℂ)) ξ = 0 := by
        cases k with
        | zero => ext; simp
        | succ k => simp [iteratedFDeriv_const_of_ne k.succ_ne_zero]
      rw [(hzero.iteratedFDeriv ℝ k).eq_of_nhds, h0, norm_zero]; positivity
  let ψ : Symbol n ℂ ℂ 0 := ofFrequency g hg_smooth hg_bound
  have hψ_unif : ψ.IsUniform := isUniform_ofFrequency hg_smooth hg_bound
  let ψ₂ : Symbol n ℂ ℂ 2 := Symbol.inclusion (by norm_num : (0 : ℝ) ≤ 2) ψ
  obtain ⟨C₁, hC₁0, hC₁⟩ := feffermanPhong_lowerBound (a + ψ₂) (ha.add (hψ_unif.inclusion _))
    (fun ⟨x, ξ⟩ ↦ by rw [coefficient_add, Pi.add_apply, map_add, hadj (x, ξ)]; simp only [ψ₂, ψ, g,
      coefficient_inclusion, coefficient_ofFrequency, adjoint_ofReal_smul_id])
    (fun ⟨x, ξ⟩ ↦ by
      simp only [ψ₂, ψ, g, coefficient_add, Pi.add_apply, coefficient_inclusion,
        coefficient_ofFrequency, add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        mul_one, Complex.add_re, Complex.ofReal_re]
      by_cases hξ : R ≤ ‖ξ‖
      · exact add_nonneg (hnn x ξ hξ) (mul_nonneg (by positivity) b_ξ.nonneg)
      · have h0 := hM₀ x ξ
        simp only [mixedDeriv_nil_nil, List.length_nil, Nat.cast_zero, sub_zero,
          show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one] at h0
        have ha_le : |(a.coefficient (x, ξ) 1).re| ≤ M :=
          (Complex.abs_re_le_norm _).trans <| ((a.coefficient (x, ξ)).le_opNorm 1).trans <|
            (by simpa using h0 : ‖a.coefficient (x, ξ)‖ * ‖(1 : ℂ)‖ ≤ M₀ * (1 + ‖ξ‖ ^ 2)).trans
              (by dsimp only [M]; gcongr; linarith)
        rw [b_ξ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (by linarith)), mul_one]
        linarith [neg_abs_le (a.coefficient (x, ξ) 1).re])
  obtain ⟨C₂, hC₂0, hC₂⟩ := hψ_unif.exists_abs_re_integral_inner_quantize_order_zero_le
  exact ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun u ↦ by
    have h1 := hC₁ u; rw [integral_inner_quantize_add ha (hψ_unif.inclusion _) u, Complex.add_re]
      at h1
    simp only [coefficient_inclusion] at h1; linarith [(le_abs_self _).trans (hC₂ u)]⟩

/-- Sharp Gårding weakening of Fefferman–Phong: `-(Re ∫ ⟪Op(a) u, u⟫) ≤ C ‖u‖_{H^{1/2}}²`. -/
theorem feffermanPhong_sharpGarding {n : ℕ} (a : Symbol n ℂ ℂ 2) (ha : a.IsUniform)
    (hadj : ∀ z, (a.coefficient z).adjoint = a.coefficient z)
    (hnn : ∀ z, 0 ≤ (a.coefficient z 1).re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, ℂ),
      -(∫ x, ⟪quantizeSchwartzValue a.coefficient u x, u x⟫_ℂ).re ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM (1 / 2) 2 u‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := feffermanPhong_lowerBound a ha hadj hnn
  refine ⟨C, hC0, fun u ↦ (hC u).trans (mul_le_mul_of_nonneg_left ?_ hC0)⟩
  have hL2 : ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 =
      ∫ ζ : CoordinateSpace n, ‖𝓕 u ζ‖ ^ 2 := by
    rw [← (Lp.fourierTransformₗᵢ (CoordinateSpace n) ℂ).norm_map, fourierTransformₗᵢ_toLp_eq,
      ← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae (by filter_upwards [(𝓕 u).coeFn_toLp 2 volume] with ζ hζ; rw [hζ])
  have hm := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier (1 / 2) u 2
  rw [hL2, SchwartzMap.norm_toBesselPotentialSpaceCLM, ← Lp.norm_toLp _ hm, MemLp.norm_toLp_sq]
  refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
    (hm.integrable_norm_pow two_ne_zero) (.of_forall fun ζ ↦ ?_); dsimp only
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
  have h1 : 1 ≤ ((1 + ‖ζ‖ ^ 2) ^ (((1 / 2 : ℝ)) / 2)) ^ 2 :=
    one_le_pow₀ (Real.one_le_rpow (by linarith [sq_nonneg ‖ζ‖]) (by norm_num))
  nlinarith [sq_nonneg ‖𝓕 u ζ‖]

end Corollaries

/-! ### Under standard Lean axioms, hypothesis-sharpness counterexamples -/

section Sharpness

private lemma coordinateDeriv_sin_coord {n : ℕ} (j : Fin n) :
    ∀ α : List (Fin n),
      (∀ x : CoordinateSpace n, coordinateDeriv α (fun y ↦ Real.sin (y j)) x = 0) ∨
      (∀ x : CoordinateSpace n,
        coordinateDeriv α (fun y ↦ Real.sin (y j)) x = iteratedDeriv α.length Real.sin (x j)) := by
  intro α; let pr : CoordinateSpace n →L[ℝ] ℝ := EuclideanSpace.proj j
  let f (y : CoordinateSpace n) : ℝ := Real.sin (y j)
  induction α with
  | nil => exact Or.inr fun _ ↦ by simp
  | cons i α ih =>
    rcases ih with h0 | hval
    · exact Or.inl fun x ↦ by
        rw [coordinateDeriv_cons, show coordinateDeriv α f = fun _ ↦ 0 from funext h0]
        simp [fderiv_const_apply]
    · have hstep (x : CoordinateSpace n) : coordinateDeriv (i :: α) f x =
          deriv (iteratedDeriv α.length Real.sin) (x j) * pr (EuclideanSpace.single i 1) := by
        have hg' := Real.contDiff_sin.differentiable_iteratedDeriv α.length
          (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top _)) (pr x)
        rw [coordinateDeriv_cons, show coordinateDeriv α f = (iteratedDeriv α.length Real.sin) ∘ pr
          from funext hval, (hg'.hasDerivAt.comp_hasFDerivAt x pr.hasFDerivAt).fderiv]
        simp [pr, mul_comm]
      by_cases hij : i = j
      · subst hij; exact Or.inr fun x ↦ by rw [hstep]; simp [pr, iteratedDeriv_succ]
      · exact Or.inl fun x ↦ by rw [hstep]; simp [pr, hij]

private def sinSpatialSymbol {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (j : Fin n) (T : V →L[ℂ] V) : Symbol n V V 0 :=
  ofSpatial (fun x : CoordinateSpace n ↦ (Real.sin (x j) : ℂ) • T)
    ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff)).smul contDiff_const)

private lemma coefficient_sinSpatialSymbol {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (j : Fin n) (T : V →L[ℂ] V) (p : CoordinateSpace n × CoordinateSpace n) :
    (sinSpatialSymbol j T).coefficient p = (Real.sin (p.1 j) : ℂ) • T :=
  coefficient_ofSpatial _ _ p

private lemma isUniform_sinSpatialSymbol {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (j : Fin n) (T : V →L[ℂ] V) : (sinSpatialSymbol j T).IsUniform := by
  let L : ℝ →L[ℝ] (V →L[ℂ] V) := Complex.ofRealCLM.smulRight T
  have hf : ContDiff ℝ ∞ (fun x : CoordinateSpace n ↦ Real.sin (x j)) :=
    Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  refine (isUniform_ofSpatial_iff _).2 fun α ↦ ⟨‖L‖, fun x ↦ ?_⟩
  rw [show (fun x : CoordinateSpace n ↦ (Real.sin (x j) : ℂ) • T) =
      L ∘ (fun x : CoordinateSpace n ↦ Real.sin (x j)) from rfl,
    L.coordinateDeriv_comp_left α (hf.of_le (by simp))]
  refine (L.le_opNorm _).trans ?_
  rcases coordinateDeriv_sin_coord j α with h0 | hval
  · rw [h0 x, norm_zero, mul_zero]; exact norm_nonneg _
  · rw [hval x]; refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rcases Nat.even_or_odd α.length with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hm, ← two_mul, Real.iteratedDeriv_even_sin]; simp [Real.abs_sin_le_one]
    · rw [hm, Real.iteratedDeriv_odd_sin]; simp [Real.abs_cos_le_one]

private lemma quantizeSchwartzValue_comp_ofInner2 {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [CompleteSpace V] {m : ℝ} {s : Symbol n V V m}
    (f : CoordinateSpace n → V →L[ℂ] V) (i j : Fin n)
    (hs : ∀ p, s.coefficient p = (f p.1).comp
      (((ofInner (EuclideanSpace.single i (1 : ℝ)) : Symbol n V V 1).comp
        (ofInner (EuclideanSpace.single j (1 : ℝ)))).coefficient p))
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue s.coefficient u x =
      f x (-(∂_{EuclideanSpace.single i (1 : ℝ)} (∂_{EuclideanSpace.single j (1 : ℝ)} u) x)) := by
  let b (v : CoordinateSpace n) : CoordinateSpace n → V →L[ℂ] V :=
    fun ξ ↦ ((⟪v, ξ⟫ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V
  have htb (v : CoordinateSpace n) : (b v).HasTemperateGrowth :=
    (Complex.ofRealCLM.hasTemperateGrowth.comp (innerSL ℝ v).hasTemperateGrowth).smul
      (Function.HasTemperateGrowth.const _)
  have hD (v : CoordinateSpace n) (w : 𝓢(CoordinateSpace n, V)) :
      quantizeFrequencyCLM (b v) w = -Complex.I • ∂_{v} w := by
    ext y; rw [← quantizeSchwartzValue_comp_snd (htb v),
      show (fun p : CoordinateSpace n × CoordinateSpace n ↦ b v p.2) =
        (ofInner v : Symbol n V V 1).coefficient from
        funext fun ⟨_, _⟩ ↦ by simp [b, coefficient_ofInner, real_inner_comm],
      quantizeSchwartzValue_ofInner]; rfl
  let ei : CoordinateSpace n := EuclideanSpace.single i 1
  let ej : CoordinateSpace n := EuclideanSpace.single j 1
  have htij : (fun ξ ↦ (b ei ξ).comp (b ej ξ)).HasTemperateGrowth :=
    (ContinuousLinearMap.compL ℂ V V V).bilinear_hasTemperateGrowth (htb ei) (htb ej)
  rw [show s.coefficient = fun p ↦ (f p.1).comp ((b ei p.2).comp (b ej p.2)) from
      funext fun ⟨_, _⟩ ↦ by rw [hs]; simp [b, ei, ej],
    ← quantizeSchwartzValue_quantizeFrequencyCLM htij,
    show quantizeFrequencyCLM (fun ξ ↦ (b ei ξ).comp (b ej ξ)) u = -(∂_{ei} (∂_{ej} u)) by
      rw [← quantizeFrequencyCLM_comp (htb ej) (htb ei), ContinuousLinearMap.comp_apply, hD, hD,
        LineDeriv.lineDerivOp_smul, smul_smul]; ext y; simp,
    quantizeSchwartzValue_comp_fst]; rfl

private lemma lineDerivOp_single_eq_deriv {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (u : 𝓢(CoordinateSpace n, V)) (j : Fin n) (x : CoordinateSpace n) {v : V}
    (hv : HasDerivAt (fun t : ℝ ↦ u (x + (t - x j) • EuclideanSpace.single j (1 : ℝ))) v (x j)) :
    ∂_{EuclideanSpace.single j (1 : ℝ)} u x = v := by
  have h := (u.differentiableAt (x := x + (x j - x j) • EuclideanSpace.single j (1 : ℝ)))
    |>.hasFDerivAt.comp_hasDerivAt (x j) (by
      simpa using (((hasDerivAt_id (x j)).sub_const (x j)).smul_const _).const_add x :
        HasDerivAt (fun t : ℝ ↦ x + (t - x j) • EuclideanSpace.single j (1 : ℝ)) _ (x j))
  rw [show x + (x j - x j) • EuclideanSpace.single j (1 : ℝ) = x by simp] at h
  exact (by simpa only [Function.comp_def, SchwartzMap.lineDerivOp_apply_eq_fderiv] using h :
    HasDerivAt _ (∂_{EuclideanSpace.single j (1 : ℝ)} u x) (x j)).unique hv

private lemma hasDerivAt_exp_I_mul_gaussian (k a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp ((k * s : ℝ) * Complex.I) * (Real.exp (-a * s ^ 2) : ℂ))
      (Complex.exp ((k * t : ℝ) * Complex.I) * (Real.exp (-a * t ^ 2) : ℂ) *
        (Complex.I * (k : ℂ) - 2 * (a : ℂ) * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Complex.exp ((k * s : ℝ) * Complex.I))
      (Complex.exp ((k * t : ℝ) * Complex.I) * ((k : ℂ) * Complex.I)) t :=
    (((Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
      (by simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).const_mul k)).mul_const Complex.I :
        HasDerivAt (fun s : ℝ ↦ ((k * s : ℝ) : ℂ) * Complex.I) _ t)).congr_deriv
      (by change ((k : ℂ) * Complex.I) • Complex.exp _ = _; rw [smul_eq_mul, mul_comm])
  have h2r : HasDerivAt (fun s : ℝ ↦ Real.exp (-a * s ^ 2))
      (Real.exp (-a * t ^ 2) * (-a * (2 * t))) t := by
    convert ((hasDerivAt_pow 2 t).const_mul (-a)).exp using 1; ring
  have h2 : HasDerivAt (fun s : ℝ ↦ (Real.exp (-a * s ^ 2) : ℂ))
      ((Real.exp (-a * t ^ 2) * (-a * (2 * t)) : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h2r
  exact (h1.mul h2).congr_deriv (by push_cast; ring)

private lemma hasDerivAt_deriv_exp_I_mul_gaussian (k a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp ((k * s : ℝ) * Complex.I) * (Real.exp (-a * s ^ 2) : ℂ) *
        (Complex.I * (k : ℂ) - 2 * (a : ℂ) * (s : ℂ)))
      (Complex.exp ((k * t : ℝ) * Complex.I) * (Real.exp (-a * t ^ 2) : ℂ) *
        (-((k ^ 2 : ℝ) : ℂ) - 4 * Complex.I * (a : ℂ) * (k : ℂ) * (t : ℂ) +
          4 * (a : ℂ) ^ 2 * (t : ℂ) ^ 2 - 2 * (a : ℂ))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (k : ℂ) - 2 * (a : ℂ) * (s : ℂ))
      (-2 * (a : ℂ)) t := by
    simpa using (hasDerivAt_const t (Complex.I * (k : ℂ))).fun_sub
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).const_mul (2 * (a : ℂ)))
  exact ((hasDerivAt_exp_I_mul_gaussian k a t).mul hlin).congr_deriv (by
    rw [Complex.ofReal_pow]
    linear_combination Complex.exp ((k * t : ℝ) * Complex.I) * (Real.exp (-a * t ^ 2) : ℂ) *
      (k : ℂ) ^ 2 * Complex.I_sq)

private lemma integrable_pow_mul_exp_neg_mul_sq {k : ℝ} (hk : 0 < k) (m : ℕ) :
    Integrable fun x : ℝ ↦ x ^ m * Real.exp (-k * x ^ 2) := by
  simpa only [Real.rpow_natCast] using
    integrable_rpow_mul_exp_neg_mul_sq hk (by linarith [Nat.cast_nonneg (α := ℝ) m] : (-1 : ℝ) < m)

private lemma integral_pow_two_mul_add_two_mul_exp_neg_mul_sq {k : ℝ} (hk : 0 < k) (m : ℕ) :
    ∫ x : ℝ, x ^ (2 * m + 2) * Real.exp (-k * x ^ 2) =
      ((2 * m + 1 : ℝ) / (2 * k)) * ∫ x : ℝ, x ^ (2 * m) * Real.exp (-k * x ^ 2) := by
  let F (x : ℝ) : ℝ := -(x ^ (2 * m + 1) / (2 * k)) * Real.exp (-k * x ^ 2)
  have hderiv (x : ℝ) : HasDerivAt F (x ^ (2 * m + 2) * Real.exp (-k * x ^ 2) -
      ((2 * m + 1 : ℝ) / (2 * k)) * (x ^ (2 * m) * Real.exp (-k * x ^ 2))) x :=
    (((hasDerivAt_pow (2 * m + 1) x).div_const (2 * k)).fun_neg.mul
      (((hasDerivAt_pow 2 x).const_mul (-k)).exp)).congr_deriv (by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, add_tsub_cancel_right]
      field_simp [hk.ne']; ring)
  have hlim : Tendsto F (cocompact ℝ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact hk (2 * m + 1 : ℕ)).const_mul
      (1 / (2 * k)); rw [mul_zero] at h
    exact h.congr fun x ↦ by
      simp only [F, norm_mul, norm_neg, Real.norm_eq_abs, abs_div, abs_pow,
        abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : 0 < 2 * k), Real.rpow_natCast]
      ring
  have htot := integral_of_hasDerivAt_of_tendsto hderiv
    ((integrable_pow_mul_exp_neg_mul_sq hk (2 * m + 2)).sub
      ((integrable_pow_mul_exp_neg_mul_sq hk (2 * m)).const_mul ((2 * m + 1 : ℝ) / (2 * k))))
    (hlim.mono_left atBot_le_cocompact) (hlim.mono_left atTop_le_cocompact)
  rw [sub_self, integral_sub (integrable_pow_mul_exp_neg_mul_sq hk (2 * m + 2))
    ((integrable_pow_mul_exp_neg_mul_sq hk (2 * m)).const_mul _), integral_const_mul] at htot
  linarith

private lemma poly6_mul_exp_props {k : ℝ} (hk : 0 < k) (c₀ c₂ c₄ c₆ : ℝ) :
    (Integrable fun t : ℝ ↦ (c₀ + c₂ * t ^ 2 + c₄ * t ^ 4 + c₆ * t ^ 6) * Real.exp (-k * t ^ 2)) ∧
      ∫ t : ℝ, (c₀ + c₂ * t ^ 2 + c₄ * t ^ 4 + c₆ * t ^ 6) * Real.exp (-k * t ^ 2) =
        (c₀ + c₂ / (2 * k) + 3 * c₄ / (4 * k ^ 2) + 15 * c₆ / (8 * k ^ 3)) * √(π / k) := by
  let g (m : ℕ) (t : ℝ) : ℝ := t ^ m * Real.exp (-k * t ^ 2)
  have h (m : ℕ) (c : ℝ) : Integrable fun t : ℝ ↦ c * g m t :=
    (integrable_pow_mul_exp_neg_mul_sq hk m).const_mul c
  have h02 : Integrable fun t : ℝ ↦ c₀ * g 0 t + c₂ * g 2 t := (h 0 c₀).add (h 2 c₂)
  have h024 : Integrable fun t : ℝ ↦ c₀ * g 0 t + c₂ * g 2 t + c₄ * g 4 t := h02.add (h 4 c₄)
  have hfn : (fun t : ℝ ↦ (c₀ + c₂ * t ^ 2 + c₄ * t ^ 4 + c₆ * t ^ 6) * Real.exp (-k * t ^ 2)) =
      fun t ↦ c₀ * g 0 t + c₂ * g 2 t + c₄ * g 4 t + c₆ * g 6 t := funext fun _ ↦ by dsimp [g]; ring
  refine ⟨by rw [hfn]; exact h024.add (h 6 c₆), ?_⟩
  have hI0 : ∫ t : ℝ, g 0 t = √(π / k) := by simpa [g, neg_mul] using integral_gaussian k
  have hI2 : ∫ t : ℝ, g 2 t = (1 / (2 * k)) * √(π / k) := by
    have h1 := integral_pow_two_mul_add_two_mul_exp_neg_mul_sq hk 0
    change ∫ t, g 2 t = _ * ∫ t, g 0 t at h1; rw [hI0] at h1; simp [h1]
  have hI4 : ∫ t : ℝ, g 4 t = (3 / (4 * k ^ 2)) * √(π / k) := by
    have h1 := integral_pow_two_mul_add_two_mul_exp_neg_mul_sq hk 1
    change ∫ t, g 4 t = _ * ∫ t, g 2 t at h1; rw [h1, hI2]; push_cast; ring
  have hI6 : ∫ t : ℝ, g 6 t = (15 / (8 * k ^ 3)) * √(π / k) := by
    have h1 := integral_pow_two_mul_add_two_mul_exp_neg_mul_sq hk 2
    change ∫ t, g 6 t = _ * ∫ t, g 4 t at h1; rw [h1, hI4]; push_cast; ring
  rw [hfn, integral_add h024 (h 6 c₆), integral_add h02 (h 4 c₄), integral_add (h 0 c₀) (h 2 c₂)]
  simp only [integral_const_mul, hI0, hI2, hI4, hI6]; ring

private lemma mul_sin_mul_exp_props {k : ℝ} (hk : 0 < k) :
    (Integrable fun t : ℝ ↦ t * Real.sin t * Real.exp (-k * t ^ 2)) ∧
      (1 / (2 * k) - 3 / (4 * k ^ 2)) * √(π / k) ≤
        ∫ t : ℝ, t * Real.sin t * Real.exp (-k * t ^ 2) := by
  have hint : Integrable fun t : ℝ ↦ t * Real.sin t * Real.exp (-k * t ^ 2) :=
    (integrable_pow_mul_exp_neg_mul_sq hk 1).norm.mono'
      ((by fun_prop : Continuous fun t : ℝ ↦ t * Real.sin t * Real.exp (-k * t ^ 2))
        |>.aestronglyMeasurable) (.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs, abs_mul, pow_one,
          abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (abs_nonneg t) (Real.abs_sin_le_one t)) (Real.exp_pos _).le)
  refine ⟨hint, (integral_mono (poly6_mul_exp_props hk 0 1 (-1) 0).1 hint fun t ↦ ?_).trans_eq'
    (by rw [(poly6_mul_exp_props hk 0 1 (-1) 0).2]; ring)⟩
  have hsin : t ^ 2 - t ^ 4 ≤ t * Real.sin t := by
    rcases le_total 0 t with ht | ht
    · nlinarith [Real.sin_ge_sub_cube ht, sq_nonneg (t ^ 2)]
    · have h := Real.sin_ge_sub_cube (x := -t) (by linarith)
      rw [Real.sin_neg] at h; nlinarith [sq_nonneg (t ^ 2)]
  have h := mul_le_mul_of_nonneg_right hsin (Real.exp_pos (-k * t ^ 2)).le; linarith

private lemma integral_coord1 (g : ℝ → ℝ) : ∫ x : CoordinateSpace 1, g (x 0) = ∫ t : ℝ, g t := by
  let e : CoordinateSpace 1 ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.piUnique fun _ ↦ ℝ)
  have hmp : MeasurePreserving e volume volume := (volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ))
    |>.comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  exact hmp.integral_comp' (g := g)

private lemma coord2_prod_mul_props (f g : ℝ → ℝ) (hf : Integrable f) (hg : Integrable g) :
    (Integrable fun x : CoordinateSpace 2 ↦ f (x 0) * g (x 1)) ∧
      ∫ x : CoordinateSpace 2, f (x 0) * g (x 1) = (∫ t, f t) * ∫ y, g y := by
  let e : CoordinateSpace 2 ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e volume volume := (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  refine ⟨((Measure.volume_eq_prod ℝ ℝ ▸ hmp).integrable_comp_emb e.measurableEmbedding).2
    (hf.mul_prod hg), ?_⟩
  rw [show ∫ x : CoordinateSpace 2, f (x 0) * g (x 1) = ∫ p : ℝ × ℝ, f p.1 * g p.2 from
    hmp.integral_comp' (g := fun p : ℝ × ℝ ↦ f p.1 * g p.2), Measure.volume_eq_prod,
    integral_prod_mul]

private def mat2CLM (a b c d : ℂ) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  let p0 := EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)
  let p1 := EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)
  let e0 := (ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single 0 (1 : ℂ))
  let e1 := (ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single 1 (1 : ℂ))
  e0.comp (a • p0 + b • p1) + e1.comp (c • p0 + d • p1)

private lemma mat2CLM_apply (a b c d : ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    mat2CLM a b c d v 0 = a * v 0 + b * v 1 ∧ mat2CLM a b c d v 1 = c * v 0 + d * v 1 :=
  ⟨by simp [mat2CLM], by simp [mat2CLM]⟩

private lemma adjoint_mat2CLM_eq_self {a b c d : ℂ} (ha : starRingEnd ℂ a = a)
    (hd : starRingEnd ℂ d = d) (hbc : starRingEnd ℂ b = c) :
    (mat2CLM a b c d).adjoint = mat2CLM a b c d :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun v w ↦ by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [(mat2CLM_apply _ _ _ _ _).1, (mat2CLM_apply _ _ _ _ _).2, RCLike.inner_apply,
      map_add, map_mul, ha, hd, hbc, show starRingEnd ℂ c = b by rw [← hbc, starRingEnd_self_apply]]
    ring).symm

private def brummelhuisMkA (M : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (S : Symbol 2 (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) 0) (i j : Fin 2) :
    Symbol 2 (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) 2 :=
  Symbol.inclusion (by norm_num : ((0 : ℝ) + 0) + (1 + 1) ≤ 2) (((Symbol.const M).comp S).comp
    ((ofInner (EuclideanSpace.single i 1)).comp (ofInner (EuclideanSpace.single j 1))))

private def brummelhuisSymbol :
    Symbol 2 (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) 2 :=
  let S₁ : Symbol 2 (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) 0 :=
    sinSpatialSymbol 0 (.id ℂ (EuclideanSpace ℂ (Fin 2)))
  brummelhuisMkA (mat2CLM 1 1 1 1) (Symbol.const (.id ℂ (EuclideanSpace ℂ (Fin 2)))) 0 0 +
    brummelhuisMkA (mat2CLM 1 (-1) (-1) 1)
      (Symbol.inclusion (by norm_num : (0 : ℝ) + 0 ≤ 0) (S₁.comp S₁)) 1 1 +
    brummelhuisMkA (mat2CLM 0 (2 * Complex.I) (-2 * Complex.I) 0) S₁ 0 1

private lemma brummelhuisSymbol_props :
    brummelhuisSymbol.IsUniform ∧
      (∀ z, (brummelhuisSymbol.coefficient z).adjoint = brummelhuisSymbol.coefficient z) ∧
      (∀ z (v : EuclideanSpace ℂ (Fin 2)),
        0 ≤ (⟪brummelhuisSymbol.coefficient z v, v⟫_ℂ).re) ∧
      ∀ (u : 𝓢(CoordinateSpace 2, EuclideanSpace ℂ (Fin 2))) (x : CoordinateSpace 2),
        quantizeSchwartzValue brummelhuisSymbol.coefficient u x =
          mat2CLM 1 1 1 1 (-(∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}
              (∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} u) x)) +
            (Real.sin (x 0) ^ 2 : ℂ) • mat2CLM 1 (-1) (-1) 1
              (-(∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)}
                (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} u) x)) +
            (Real.sin (x 0) : ℂ) • mat2CLM 0 (2 * Complex.I) (-2 * Complex.I) 0
              (-(∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}
                (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} u) x)) := by
  let M₁ := mat2CLM 1 1 1 1; let M₂ := mat2CLM 1 (-1) (-1) 1
  let M₃ := mat2CLM 0 (2 * Complex.I) (-2 * Complex.I) 0
  let S₁ : Symbol 2 (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) 0 :=
    sinSpatialSymbol 0 (.id ℂ (EuclideanSpace ℂ (Fin 2)))
  have hmkA {M S i j} (hS : S.IsUniform) : (brummelhuisMkA M S i j).IsUniform :=
    (((isUniform_const M).comp hS).comp
      ((isUniform_ofInner _).comp (isUniform_ofInner _))).inclusion _
  let A₁ := brummelhuisMkA M₁ (Symbol.const (.id ℂ (EuclideanSpace ℂ (Fin 2)))) 0 0
  let A₂ := brummelhuisMkA M₂ (Symbol.inclusion (by norm_num : (0 : ℝ) + 0 ≤ 0) (S₁.comp S₁)) 1 1
  let A₃ := brummelhuisMkA M₃ S₁ 0 1
  have hS₁ : S₁.IsUniform := isUniform_sinSpatialSymbol 0 _
  have hA₁ : A₁.IsUniform := hmkA (isUniform_const _)
  have hA₂ : A₂.IsUniform := hmkA ((hS₁.comp hS₁).inclusion _)
  have hA₃ : A₃.IsUniform := hmkA hS₁
  have hA_unif : brummelhuisSymbol.IsUniform := (hA₁.add hA₂).add hA₃
  have hA_coeff (x ξ : CoordinateSpace 2) : brummelhuisSymbol.coefficient (x, ξ) =
      ((ξ 0 ^ 2 : ℝ) : ℂ) • M₁ + (((ξ 1 * Real.sin (x 0)) ^ 2 : ℝ) : ℂ) • M₂ +
        ((ξ 0 * ξ 1 * Real.sin (x 0) : ℝ) : ℂ) • M₃ := by
    simp only [brummelhuisSymbol, brummelhuisMkA, M₁, M₂, M₃, coefficient_add, Pi.add_apply,
      coefficient_inclusion, coefficient_comp, coefficient_const, coefficient_sinSpatialSymbol,
      coefficient_ofInner, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply,
      star_trivial, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, smul_smul,
      Complex.ofReal_mul, Complex.ofReal_pow]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;> (congr 1; ring)
  refine ⟨hA_unif, fun ⟨x, ξ⟩ ↦ by
      rw [hA_coeff]
      simp only [map_add, map_smulₛₗ, Complex.conj_ofReal, M₁, M₂, M₃,
        adjoint_mat2CLM_eq_self (a := 1) (b := 1) (c := 1) (d := 1) (by simp) (by simp) (by simp),
        adjoint_mat2CLM_eq_self (a := 1) (b := -1) (c := -1) (d := 1) (by simp) (by simp) (by simp),
        adjoint_mat2CLM_eq_self (a := 0) (b := 2 * Complex.I) (c := -2 * Complex.I) (d := 0)
          (by simp) (by simp) (by simp [map_ofNat])],
    fun ⟨x, ξ⟩ v ↦ by
      let w : ℂ := ((ξ 0 : ℂ) - Complex.I * ((ξ 1 * Real.sin (x 0) : ℝ) : ℂ)) * v 0 +
        ((ξ 0 : ℂ) + Complex.I * ((ξ 1 * Real.sin (x 0) : ℝ) : ℂ)) * v 1
      rw [show ⟪brummelhuisSymbol.coefficient (x, ξ) v, v⟫_ℂ = starRingEnd ℂ w * w by
        rw [hA_coeff, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, M₁, M₂, M₃,
          (mat2CLM_apply _ _ _ _ _).1, (mat2CLM_apply _ _ _ _ _).2, RCLike.inner_apply, w,
          map_add, map_sub, map_mul, map_neg, map_zero, map_one, map_pow, Complex.conj_ofReal,
          Complex.conj_I, Complex.ofReal_pow, Complex.ofReal_mul, map_ofNat]
        linear_combination (v 0 * starRingEnd ℂ (v 0) - v 1 * starRingEnd ℂ (v 0) -
          v 0 * starRingEnd ℂ (v 1) + v 1 * starRingEnd ℂ (v 1)) *
          ((ξ 1 : ℂ) * (Real.sin (x 0) : ℂ)) ^ 2 * Complex.I_sq,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]; positivity,
    fun u x ↦ ?_⟩
  rw [← quantizeUniformCLM_apply brummelhuisSymbol hA_unif,
    show quantizeUniformCLM brummelhuisSymbol hA_unif u = quantizeUniformCLM A₁ hA₁ u +
      quantizeUniformCLM A₂ hA₂ u + quantizeUniformCLM A₃ hA₃ u by
      simp only [brummelhuisSymbol, A₁, A₂, A₃, M₁, M₂, M₃, S₁,
        quantizeUniformCLM_add (hA₁.add hA₂) hA₃, quantizeUniformCLM_add hA₁ hA₂, add_apply]]
  simp only [add_apply, quantizeUniformCLM_apply]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (quantizeSchwartzValue_comp_ofInner2 (fun _ ↦ M₁) 0 0
      (fun ⟨_, _⟩ ↦ by simp [A₁, brummelhuisMkA]) u x)
    (quantizeSchwartzValue_comp_ofInner2 (fun y ↦ (Real.sin (y 0) ^ 2 : ℂ) • M₂) 1 1
      (fun ⟨_, _⟩ ↦ by
        simp [A₂, brummelhuisMkA, S₁, coefficient_sinSpatialSymbol, smul_smul, sq]) u x))
    (quantizeSchwartzValue_comp_ofInner2 (fun y ↦ (Real.sin (y 0) : ℂ) • M₃) 0 1
      (fun ⟨_, _⟩ ↦ by simp [A₃, brummelhuisMkA, S₁, coefficient_sinSpatialSymbol]) u x)

private def brummelhuisBasisCLM (i : Fin 2) : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single i (1 : ℂ))

private def brummelhuisTestFn (k : ℝ) (hk : 0 < k) :
    𝓢(CoordinateSpace 2, EuclideanSpace ℂ (Fin 2)) :=
  let g_half : 𝓢(ℝ, ℝ) :=
    SchwartzMap.postcompCLM Complex.reCLM (SchwartzMap.gaussian (b := ((k / 2 : ℝ) : ℂ)) (by simpa))
  let χ_k : 𝓢(ℝ, ℂ) :=
    (SchwartzMap.gaussian (b := ((1 / 2 : ℝ) : ℂ)) (by norm_num)).cutoffExponential 1 k 1
  let e₂L : CoordinateSpace 2 ≃L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  let prod1D (ψ : 𝓢(ℝ, ℝ)) : 𝓢(CoordinateSpace 2, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e₂L (SchwartzMap.prodSMul ψ χ_k)
  SchwartzMap.postcompCLM (brummelhuisBasisCLM 0)
      (prod1D (SchwartzMap.smulLeftCLM ℝ (fun t : ℝ ↦ 2 * k * t ^ 2 - 1) g_half)) +
    SchwartzMap.postcompCLM (brummelhuisBasisCLM 1) (prod1D ((4 : ℝ) • g_half))

private lemma brummelhuisTestFn_derivs {k : ℝ} (hk : 0 < k) :
    let u := brummelhuisTestFn k hk
    let E₀ (t : ℝ) : ℝ := Real.exp (-(k / 2) * t ^ 2)
    let f (t : ℝ) : ℝ := (2 * k * t ^ 2 - 1) * E₀ t
    let g (t : ℝ) : ℝ := 4 * E₀ t
    let f' (t : ℝ) : ℝ := (5 * k * t - 2 * k ^ 2 * t ^ 3) * E₀ t
    let g' (t : ℝ) : ℝ := (-4 * k * t) * E₀ t
    let f'' (t : ℝ) : ℝ := (5 * k - 11 * k ^ 2 * t ^ 2 + 2 * k ^ 3 * t ^ 4) * E₀ t
    let g'' (t : ℝ) : ℝ := (-4 * k + 4 * k ^ 2 * t ^ 2) * E₀ t
    let χ (y : ℝ) : ℂ := Complex.exp ((k * y : ℝ) * Complex.I) * (Real.exp (-(1 / 2) * y ^ 2) : ℂ)
    let χ' (y : ℝ) : ℂ := χ y * (Complex.I * (k : ℂ) - (y : ℂ))
    let χ'' (y : ℝ) : ℂ :=
      χ y * (-((k ^ 2 : ℝ) : ℂ) - 2 * Complex.I * (k : ℂ) * (y : ℂ) + (y : ℂ) ^ 2 - 1)
    let e₀ : CoordinateSpace 2 := EuclideanSpace.single 0 1
    let e₁ : CoordinateSpace 2 := EuclideanSpace.single 1 1
    (∀ x, u x = brummelhuisBasisCLM 0 ((f (x 0) : ℂ) * χ (x 1)) +
      brummelhuisBasisCLM 1 ((g (x 0) : ℂ) * χ (x 1))) ∧
    (∀ x, ∂_{e₀} (∂_{e₀} u) x = brummelhuisBasisCLM 0 ((f'' (x 0) : ℂ) * χ (x 1)) +
      brummelhuisBasisCLM 1 ((g'' (x 0) : ℂ) * χ (x 1))) ∧
    (∀ x, ∂_{e₁} (∂_{e₁} u) x = brummelhuisBasisCLM 0 ((f (x 0) : ℂ) * χ'' (x 1)) +
      brummelhuisBasisCLM 1 ((g (x 0) : ℂ) * χ'' (x 1))) ∧
    (∀ x, ∂_{e₀} (∂_{e₁} u) x = brummelhuisBasisCLM 0 ((f' (x 0) : ℂ) * χ' (x 1)) +
      brummelhuisBasisCLM 1 ((g' (x 0) : ℂ) * χ' (x 1))) := by
  intro u E₀ f g f' g' f'' g'' χ χ' χ'' e₀ e₁
  have hu_apply (x : CoordinateSpace 2) : u x =
      brummelhuisBasisCLM 0 ((f (x 0) : ℂ) * χ (x 1)) +
        brummelhuisBasisCLM 1 ((g (x 0) : ℂ) * χ (x 1)) := by
    let g_half : 𝓢(ℝ, ℝ) := SchwartzMap.postcompCLM Complex.reCLM
      (SchwartzMap.gaussian (b := ((k / 2 : ℝ) : ℂ)) (by simpa))
    let χ_k : 𝓢(ℝ, ℂ) :=
      (SchwartzMap.gaussian (b := ((1 / 2 : ℝ) : ℂ)) (by norm_num)).cutoffExponential 1 k 1
    let e₂L : CoordinateSpace 2 ≃L[ℝ] ℝ × ℝ :=
      (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
    have hgh (t : ℝ) : g_half t = E₀ t := by
      simp only [g_half, E₀, SchwartzMap.postcompCLM_apply, SchwartzMap.gaussian_apply,
        Complex.reCLM_apply, Real.norm_eq_abs, sq_abs, neg_mul, ← Complex.ofReal_neg,
        ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_exp, Complex.ofReal_re]
    have hχ (y : ℝ) : χ_k y = χ y := by
      rw [SchwartzMap.cutoffExponential_apply _ one_ne_zero k (1 : ℂ) y]
      simp only [χ, SchwartzMap.gaussian_apply, RCLike.inner_apply, starRingEnd_apply,
        star_trivial, Real.norm_eq_abs, smul_eq_mul, mul_one, Complex.ofReal_exp]
      rw [← Complex.ofReal_pow, sq_abs]; congr 2; push_cast; ring
    have hp (ψ : 𝓢(ℝ, ℝ)) :
        SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e₂L (SchwartzMap.prodSMul ψ χ_k) x =
          (ψ (x 0) : ℂ) * χ (x 1) := by
      rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
        SchwartzMap.prodSMul_apply, show e₂L x = (x 0, x 1) from rfl, hχ, Complex.real_smul]
    change brummelhuisBasisCLM 0 _ + brummelhuisBasisCLM 1 _ = _
    rw [hp, hp, show SchwartzMap.smulLeftCLM ℝ (fun t : ℝ ↦ 2 * k * t ^ 2 - 1) g_half (x 0) =
        f (x 0) by rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), hgh]; rfl,
      show ((4 : ℝ) • g_half) (x 0) = g (x 0) by change 4 * g_half (x 0) = g (x 0); rw [hgh]]
  have hpe {p p' : ℝ → ℝ} (hp : ∀ t, HasDerivAt p (p' t) t) (t : ℝ) :
      HasDerivAt (fun s ↦ p s * E₀ s) ((p' t - k * t * p t) * E₀ t) t :=
    ((hp t).mul (by convert ((hasDerivAt_pow 2 t).const_mul (-(k / 2))).exp using 1; ring :
      HasDerivAt E₀ (-k * t * E₀ t) t)).congr_deriv (by ring)
  have hf_d (t) : HasDerivAt f (f' t) t :=
    (hpe (fun s ↦ ((hasDerivAt_pow 2 s).const_mul (2 * k)).sub_const 1) t).congr_deriv
      (by dsimp [f']; ring)
  have hg_d (t) : HasDerivAt g (g' t) t :=
    (hpe (fun s ↦ hasDerivAt_const s (4 : ℝ)) t).congr_deriv (by dsimp [g']; ring)
  have hf'_d (t) : HasDerivAt f' (f'' t) t :=
    (hpe (fun s ↦ ((hasDerivAt_id s).const_mul (5 * k)).fun_sub
      ((hasDerivAt_pow 3 s).const_mul (2 * k ^ 2))) t).congr_deriv (by dsimp [f'']; ring)
  have hg'_d (t) : HasDerivAt g' (g'' t) t :=
    (hpe (fun s ↦ (hasDerivAt_id s).const_mul (-4 * k)) t).congr_deriv (by dsimp [g'']; ring)
  have hχ_d (y) : HasDerivAt χ (χ' y) y :=
    (hasDerivAt_exp_I_mul_gaussian k (1 / 2) y).congr_deriv (by dsimp [χ, χ']; push_cast; ring)
  have hχ'_d (y) : HasDerivAt χ' (χ'' y) y := by
    convert hasDerivAt_deriv_exp_I_mul_gaussian k (1 / 2) y using 1 <;> [funext s; skip] <;>
      (dsimp [χ, χ', χ'']; push_cast; ring)
  have hderiv0 {F G F' G' : ℝ → ℝ} {Ψ : ℝ → ℂ} (w : 𝓢(CoordinateSpace 2, EuclideanSpace ℂ (Fin 2)))
      (hw : ∀ x, w x = brummelhuisBasisCLM 0 ((F (x 0) : ℂ) * Ψ (x 1)) +
        brummelhuisBasisCLM 1 ((G (x 0) : ℂ) * Ψ (x 1)))
      (hF : ∀ t, HasDerivAt F (F' t) t) (hG : ∀ t, HasDerivAt G (G' t) t) (x : CoordinateSpace 2) :
      ∂_{e₀} w x = brummelhuisBasisCLM 0 ((F' (x 0) : ℂ) * Ψ (x 1)) +
        brummelhuisBasisCLM 1 ((G' (x 0) : ℂ) * Ψ (x 1)) :=
    lineDerivOp_single_eq_deriv w 0 x <| by
      rw [show (fun t : ℝ ↦ w (x + (t - x 0) • e₀)) = fun t ↦
          brummelhuisBasisCLM 0 ((F t : ℂ) * Ψ (x 1)) +
            brummelhuisBasisCLM 1 ((G t : ℂ) * Ψ (x 1)) from funext fun t ↦ by rw [hw]; simp [e₀]]
      exact ((brummelhuisBasisCLM 0).hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt (x 0)
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (x 0) (hF (x 0))).mul_const (Ψ (x 1))))
        |>.fun_add ((brummelhuisBasisCLM 1).hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt (x 0)
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (x 0) (hG (x 0))).mul_const (Ψ (x 1))))
  have hderiv1 {F G : ℝ → ℝ} {Ψ Ψ' : ℝ → ℂ} (w : 𝓢(CoordinateSpace 2, EuclideanSpace ℂ (Fin 2)))
      (hw : ∀ x, w x = brummelhuisBasisCLM 0 ((F (x 0) : ℂ) * Ψ (x 1)) +
        brummelhuisBasisCLM 1 ((G (x 0) : ℂ) * Ψ (x 1)))
      (hΨ : ∀ y, HasDerivAt Ψ (Ψ' y) y) (x : CoordinateSpace 2) :
      ∂_{e₁} w x = brummelhuisBasisCLM 0 ((F (x 0) : ℂ) * Ψ' (x 1)) +
        brummelhuisBasisCLM 1 ((G (x 0) : ℂ) * Ψ' (x 1)) :=
    lineDerivOp_single_eq_deriv w 1 x <| by
      rw [show (fun t : ℝ ↦ w (x + (t - x 1) • e₁)) = fun t ↦
          brummelhuisBasisCLM 0 ((F (x 0) : ℂ) * Ψ t) +
            brummelhuisBasisCLM 1 ((G (x 0) : ℂ) * Ψ t) from funext fun t ↦ by rw [hw]; simp [e₁]]
      exact ((brummelhuisBasisCLM 0).hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt (x 1)
        ((hΨ (x 1)).const_mul (F (x 0) : ℂ))).fun_add
        ((brummelhuisBasisCLM 1).hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt (x 1)
        ((hΨ (x 1)).const_mul (G (x 0) : ℂ)))
  have hdu1 := hderiv1 u hu_apply hχ_d
  exact ⟨hu_apply, hderiv0 (∂_{e₀} u) (hderiv0 u hu_apply hf_d hg_d) hf'_d hg'_d,
    hderiv1 (∂_{e₁} u) hdu1 hχ'_d, hderiv0 (∂_{e₁} u) hdu1 hf_d hg_d⟩

private lemma brummelhuisTestFn_bounds {k : ℝ} (hk : 0 < k) :
    (∫ x : CoordinateSpace 2,
      ⟪quantizeSchwartzValue brummelhuisSymbol.coefficient (brummelhuisTestFn k hk) x,
        brummelhuisTestFn k hk x⟫_ℂ).re ≤
      (-6 * k + 24 + 5 / (2 * k)) * (√(π / k) * √π) ∧
    ‖(brummelhuisTestFn k hk).toLp 2 (volume : Measure (CoordinateSpace 2))‖ ^ 2 =
      18 * (√(π / k) * √π) := by
  let u := brummelhuisTestFn k hk
  let E₀ (t : ℝ) : ℝ := Real.exp (-(k / 2) * t ^ 2)
  let f (t : ℝ) : ℝ := (2 * k * t ^ 2 - 1) * E₀ t; let g (t : ℝ) : ℝ := 4 * E₀ t
  let f' (t : ℝ) : ℝ := (5 * k * t - 2 * k ^ 2 * t ^ 3) * E₀ t
  let g' (t : ℝ) : ℝ := (-4 * k * t) * E₀ t
  let f'' (t : ℝ) : ℝ := (5 * k - 11 * k ^ 2 * t ^ 2 + 2 * k ^ 3 * t ^ 4) * E₀ t
  let g'' (t : ℝ) : ℝ := (-4 * k + 4 * k ^ 2 * t ^ 2) * E₀ t
  let χ (y : ℝ) : ℂ := Complex.exp ((k * y : ℝ) * Complex.I) * (Real.exp (-(1 / 2) * y ^ 2) : ℂ)
  let χ' (y : ℝ) : ℂ := χ y * (Complex.I * (k : ℂ) - (y : ℂ))
  let χ'' (y : ℝ) : ℂ :=
    χ y * (-((k ^ 2 : ℝ) : ℂ) - 2 * Complex.I * (k : ℂ) * (y : ℂ) + (y : ℂ) ^ 2 - 1)
  have hL0 (z : ℂ) : brummelhuisBasisCLM 0 z 0 = z ∧ brummelhuisBasisCLM 0 z 1 = 0 :=
    ⟨by simp [brummelhuisBasisCLM], by simp [brummelhuisBasisCLM]⟩
  have hL1 (z : ℂ) : brummelhuisBasisCLM 1 z 0 = 0 ∧ brummelhuisBasisCLM 1 z 1 = z :=
    ⟨by simp [brummelhuisBasisCLM], by simp [brummelhuisBasisCLM]⟩
  obtain ⟨hA_unif, -, -, hOp_A⟩ := brummelhuisSymbol_props
  obtain ⟨hu_apply, hdu00, hdu11, hdu01⟩ := brummelhuisTestFn_derivs hk
  change ∀ x, u x = brummelhuisBasisCLM 0 ((f (x 0) : ℂ) * χ (x 1)) +
    brummelhuisBasisCLM 1 ((g (x 0) : ℂ) * χ (x 1)) at hu_apply
  change ∀ x, ∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}
      (∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} u) x =
    brummelhuisBasisCLM 0 ((f'' (x 0) : ℂ) * χ (x 1)) +
      brummelhuisBasisCLM 1 ((g'' (x 0) : ℂ) * χ (x 1)) at hdu00
  change ∀ x, ∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)}
      (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} u) x =
    brummelhuisBasisCLM 0 ((f (x 0) : ℂ) * χ'' (x 1)) +
      brummelhuisBasisCLM 1 ((g (x 0) : ℂ) * χ'' (x 1)) at hdu11
  change ∀ x, ∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}
      (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} u) x =
    brummelhuisBasisCLM 0 ((f' (x 0) : ℂ) * χ' (x 1)) +
      brummelhuisBasisCLM 1 ((g' (x 0) : ℂ) * χ' (x 1)) at hdu01
  let P₁ (t : ℝ) : ℝ := (-3 * k + 19 * k ^ 2 * t ^ 2 + 8 * k ^ 3 * t ^ 4 + -4 * k ^ 4 * t ^ 6) *
    Real.exp (-k * t ^ 2)
  let P₂ (t : ℝ) : ℝ := Real.sin t ^ 2 * (25 + -20 * k * t ^ 2 + 4 * k ^ 2 * t ^ 4) *
    Real.exp (-k * t ^ 2)
  let P₃ (t : ℝ) : ℝ := -32 * k ^ 2 * (t * Real.sin t * Real.exp (-k * t ^ 2))
  let Q₂ (y : ℝ) : ℝ := (k ^ 2 + 1 + -1 * y ^ 2 + 0 * y ^ 4 + 0 * y ^ 6) * Real.exp (-1 * y ^ 2)
  have hχ_norm (y : ℝ) : ‖χ y‖ ^ 2 = Real.exp (-y ^ 2) := by
    dsimp only [χ]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, sq, ← Real.exp_add]; congr 1; ring
  have hre_pt (x : CoordinateSpace 2) :
      (⟪quantizeSchwartzValue brummelhuisSymbol.coefficient u x, u x⟫_ℂ).re =
      P₁ (x 0) * Real.exp (-(x 1) ^ 2) + P₂ (x 0) * Q₂ (x 1) +
        P₃ (x 0) * Real.exp (-(x 1) ^ 2) := by
    rw [hOp_A u x, hdu00 x, hdu11 x, hdu01 x, hu_apply x, PiLp.inner_apply, Fin.sum_univ_two]
    have hE0sq : E₀ (x 0) * E₀ (x 0) = Real.exp (-k * (x 0) ^ 2) := by
      dsimp only [E₀]; rw [← Real.exp_add]; congr 1; ring
    have hχc : χ (x 1) * starRingEnd ℂ (χ (x 1)) = (Real.exp (-(x 1) ^ 2) : ℂ) := by
      rw [mul_comm, Complex.conj_mul', ← Complex.ofReal_pow, hχ_norm]
    let Z : ℂ := -(((f'' (x 0) + g'' (x 0)) * (f (x 0) + g (x 0)) : ℝ) : ℂ) +
      ((Real.sin (x 0) ^ 2 * (f (x 0) - g (x 0)) ^ 2 : ℝ) : ℂ) *
        (((k ^ 2 + 1 - (x 1) ^ 2 : ℝ) : ℂ) - 2 * Complex.I * (k : ℂ) * (x 1 : ℂ)) +
      ((Real.sin (x 0) * (g' (x 0) * f (x 0) - f' (x 0) * g (x 0)) : ℝ) : ℂ) *
        ((2 * k : ℝ) - 2 * Complex.I * (x 1 : ℂ))
    rw [show ⟪_, _⟫_ℂ + ⟪_, _⟫_ℂ = Z * (Real.exp (-(x 1) ^ 2) : ℂ) by
      rw [← hχc]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, Z,
        (mat2CLM_apply _ _ _ _ _).1, (mat2CLM_apply _ _ _ _ _).2, (hL0 _).1, (hL0 _).2, (hL1 _).1,
        (hL1 _).2, smul_eq_mul, RCLike.inner_apply, map_add, map_neg, map_mul, map_sub, map_pow,
        map_zero, map_one, Complex.conj_ofReal, Complex.conj_I, map_ofNat, χ', χ'',
        Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_one, Complex.ofReal_ofNat]
      linear_combination -((Real.sin (x 0) : ℂ) *
          ((g' (x 0) : ℂ) * (f (x 0) : ℂ) - (f' (x 0) : ℂ) * (g (x 0) : ℂ))) *
        (2 * (k : ℂ)) * (χ (x 1) * starRingEnd ℂ (χ (x 1))) * Complex.I_sq]
    simp only [Z, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
    dsimp only [P₁, P₂, P₃, Q₂, f, g, f', g', f'', g'']
    rw [show (-1 : ℝ) * (x 1) ^ 2 = -(x 1) ^ 2 by ring, ← hE0sq]; ring
  have hq (t : ℝ) : 0 ≤ 25 + -20 * k * t ^ 2 + 4 * k ^ 2 * t ^ 4 := by
    nlinarith [sq_nonneg (2 * k * t ^ 2 - 5)]
  have hP₂_le (t : ℝ) : P₂ t ≤
      (0 + 25 * t ^ 2 + (-20 * k) * t ^ 4 + (4 * k ^ 2) * t ^ 6) * Real.exp (-k * t ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sq_le_sq.2 (by simpa [abs_abs] using Real.abs_sin_le_abs (x := t)) : Real.sin t ^ 2 ≤ t ^ 2)
      (hq t)) (Real.exp_pos (-k * t ^ 2)).le; dsimp only [P₂]; linarith
  have hP₂_int : Integrable P₂ := (poly6_mul_exp_props hk 0 25 (-20 * k) (4 * k ^ 2)).1.mono'
    ((by fun_prop : Continuous P₂).aestronglyMeasurable) (.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hq t)) (Real.exp_pos _).le)]
      exact hP₂_le t)
  have hE1_int : Integrable fun y : ℝ ↦ Real.exp (-y ^ 2) := by
    simpa using integrable_pow_mul_exp_neg_mul_sq (k := 1) zero_lt_one 0
  have hE1_val : ∫ y : ℝ, Real.exp (-y ^ 2) = √π := by simpa using integral_gaussian (1 : ℝ)
  refine ⟨?_, ?_⟩
  · rw [re_integral_inner_quantize_eq hA_unif u]; simp_rw [hre_pt]
    have hc1 := coord2_prod_mul_props P₁ (fun y ↦ Real.exp (-y ^ 2))
      (poly6_mul_exp_props hk (-3 * k) (19 * k ^ 2) (8 * k ^ 3) (-4 * k ^ 4)).1 hE1_int
    have hc2 := coord2_prod_mul_props P₂ Q₂ hP₂_int
      (poly6_mul_exp_props zero_lt_one (k ^ 2 + 1) (-1) 0 0).1
    have hc3 := coord2_prod_mul_props P₃ (fun y ↦ Real.exp (-y ^ 2))
      ((mul_sin_mul_exp_props hk).1.const_mul (-32 * k ^ 2)) hE1_int
    have hc12 : Integrable fun x : CoordinateSpace 2 ↦
        P₁ (x 0) * Real.exp (-(x 1) ^ 2) + P₂ (x 0) * Q₂ (x 1) := hc1.1.add hc2.1
    rw [integral_add hc12 hc3.1, integral_add hc1.1 hc2.1, hc1.2, hc2.2, hc3.2, hE1_val,
      show ∫ t, P₁ t = 5 * k * √(π / k) by
        rw [(poly6_mul_exp_props hk _ _ _ _).2]; field_simp [hk.ne']; ring,
      show ∫ y, Q₂ y = (k ^ 2 + 1 / 2) * √π by
        rw [(poly6_mul_exp_props zero_lt_one _ _ _ _).2]; simp only [div_one]; ring]
    have hI₂ : ∫ t, P₂ t ≤ (5 / k) * √(π / k) :=
      (integral_mono hP₂_int (poly6_mul_exp_props hk _ _ _ _).1 hP₂_le).trans_eq <| by
        rw [(poly6_mul_exp_props hk _ _ _ _).2]; field_simp [hk.ne']; ring
    have hI₃ : ∫ t, P₃ t ≤ (-16 * k + 24) * √(π / k) := by
      rw [show ∫ t, P₃ t = (-32 * k ^ 2) * ∫ t, t * Real.sin t * Real.exp (-k * t ^ 2) from
        integral_const_mul _ _]
      exact (mul_le_mul_of_nonpos_left (mul_sin_mul_exp_props hk).2
        (by nlinarith [sq_nonneg k] : -32 * k ^ 2 ≤ 0)).trans_eq (by field_simp [hk.ne']; ring)
    have h2 := mul_le_mul_of_nonneg_right hI₂ (by positivity : 0 ≤ (k ^ 2 + 1 / 2) * √π)
    have h3 := mul_le_mul_of_nonneg_right hI₃ (Real.sqrt_nonneg π)
    have halg : 5 * k * √(π / k) * √π + 5 / k * √(π / k) * ((k ^ 2 + 1 / 2) * √π) +
        (-16 * k + 24) * √(π / k) * √π = (-6 * k + 24 + 5 / (2 * k)) * (√(π / k) * √π) := by
      field_simp [hk.ne']; ring
    linarith
  · let N (t : ℝ) : ℝ := (17 + -4 * k * t ^ 2 + 4 * k ^ 2 * t ^ 4 + 0 * t ^ 6) *
      Real.exp (-k * t ^ 2)
    rw [← Lp.integral_norm_sq_eq_norm_sq, show ∫ x : CoordinateSpace 2, ‖(u.toLp 2 volume) x‖ ^ 2 =
        ∫ x : CoordinateSpace 2, N (x 0) * Real.exp (-(x 1) ^ 2) by
      refine integral_congr_ae ?_; filter_upwards [u.coeFn_toLp 2 volume] with x hx
      rw [hx, hu_apply x, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.add_apply, (hL0 _).1, (hL0 _).2, (hL1 _).1, (hL1 _).2, add_zero, zero_add,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hχ_norm]
      change (f (x 0)) ^ 2 * Real.exp (-(x 1) ^ 2) + (g (x 0)) ^ 2 * Real.exp (-(x 1) ^ 2) =
        N (x 0) * Real.exp (-(x 1) ^ 2)
      dsimp only [N, f, g]; rw [mul_pow, mul_pow, show (E₀ (x 0)) ^ 2 = Real.exp (-k * (x 0) ^ 2) by
        dsimp only [E₀]; rw [sq, ← Real.exp_add]; congr 1; ring]; ring,
      (coord2_prod_mul_props N (fun y ↦ Real.exp (-y ^ 2))
        (poly6_mul_exp_props hk _ _ _ _).1 hE1_int).2, hE1_val,
      (poly6_mul_exp_props hk _ _ _ _).2]; field_simp [hk.ne']; ring

/-- **Sharpness 1 — Matrix-valued systems fail Fefferman–Phong (Brummelhuis 1992 / Hörmander)**:
there exists a uniform, pointwise Hermitian, pointwise positive-semidefinite `2 × 2` system symbol
`A ∈ S²_{\mathrm{unif}}(ℝ²; ℂ² → ℂ²)` failing the `L²` Fefferman–Phong lower bound. -/
theorem exists_nonneg_hermitian_system_feffermanPhong_failure :
    ∃ A : Symbol 2 (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) 2,
      A.IsUniform ∧
      (∀ z, (A.coefficient z).adjoint = A.coefficient z) ∧
      (∀ z (v : EuclideanSpace ℂ (Fin 2)), 0 ≤ (⟪A.coefficient z v, v⟫_ℂ).re) ∧
      ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace 2, EuclideanSpace ℂ (Fin 2)),
        -(∫ x, ⟪quantizeSchwartzValue A.coefficient u x, u x⟫_ℂ).re ≤
          C * ‖u.toLp 2 (volume : Measure (CoordinateSpace 2))‖ ^ 2 := by
  obtain ⟨hA_unif, hA_adj, hA_psd, -⟩ := brummelhuisSymbol_props
  refine ⟨brummelhuisSymbol, hA_unif, hA_adj, hA_psd, ?_⟩
  rintro ⟨C, hC0, hC⟩
  let k : ℝ := 3 * C + 5; have hk : 0 < k := by positivity
  obtain ⟨hre_le, hu_L2⟩ := brummelhuisTestFn_bounds hk
  have hbound := hC (brummelhuisTestFn k hk); rw [hu_L2] at hbound
  have hpos : 0 < √(π / k) * √π :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr Real.pi_pos)
  have hcancel : 6 * k - 24 - 5 / (2 * k) ≤ 18 * C := by nlinarith
  have hfrac : 5 / (2 * k) ≤ 1 := by rw [div_le_one (by positivity)]; dsimp only [k]; linarith
  dsimp only [k] at hcancel; linarith

private lemma gaussianExp1D_props (k : ℝ) :
    let e₀ : CoordinateSpace 1 := EuclideanSpace.single 0 1
    let u : 𝓢(CoordinateSpace 1, ℂ) :=
      (SchwartzMap.gaussian (b := (2 : ℂ)) (by norm_num)).cutoffExponential 1 (k • e₀) 1
    (∀ x : CoordinateSpace 1, u x * starRingEnd ℂ (u x) = (Real.exp (-4 * (x 0) ^ 2) : ℂ)) ∧
      ‖u.toLp 2 (volume : Measure (CoordinateSpace 1))‖ ^ 2 = √(π / 4) ∧
      ∀ x : CoordinateSpace 1, ∂_{e₀} (∂_{e₀} u) x =
        u x * (-((k ^ 2 : ℝ) : ℂ) - 8 * Complex.I * (k : ℂ) * (x 0 : ℂ) +
          16 * ((x 0) ^ 2 : ℂ) - 4) := by
  intro e₀ u
  have hu_apply (x : CoordinateSpace 1) :
      u x = Complex.exp ((k * x 0 : ℝ) * Complex.I) * (Real.exp (-2 * (x 0) ^ 2) : ℂ) := by
    rw [SchwartzMap.cutoffExponential_apply _ one_ne_zero (k • e₀) (1 : ℂ) x]
    simp only [SchwartzMap.gaussian_apply, one_smul, inner_smul_right, e₀,
      EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial, smul_eq_mul,
      mul_one, Complex.ofReal_exp]
    rw [← Complex.ofReal_pow, show ‖x‖ ^ 2 = (x 0) ^ 2 by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]]
    congr 2; push_cast; ring
  have hu_norm_sq (x : CoordinateSpace 1) : ‖u x‖ ^ 2 = Real.exp (-4 * (x 0) ^ 2) := by
    rw [hu_apply x, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, sq, ← Real.exp_add]; congr 1; ring
  have hdu1 (x : CoordinateSpace 1) : ∂_{e₀} u x =
      Complex.exp ((k * x 0 : ℝ) * Complex.I) * (Real.exp (-2 * (x 0) ^ 2) : ℂ) *
        (Complex.I * (k : ℂ) - 4 * (x 0 : ℂ)) :=
    lineDerivOp_single_eq_deriv u 0 x <| by
      rw [show (fun t : ℝ ↦ u (x + (t - x 0) • e₀)) = fun t ↦
          Complex.exp ((k * t : ℝ) * Complex.I) * (Real.exp (-2 * t ^ 2) : ℂ) from
        funext fun t ↦ by rw [hu_apply]; simp [e₀]]
      convert hasDerivAt_exp_I_mul_gaussian k 2 (x 0) using 1; push_cast; ring
  refine ⟨fun x ↦ by rw [mul_comm, Complex.conj_mul', ← Complex.ofReal_pow, hu_norm_sq], ?_,
    fun x ↦ ?_⟩
  · rw [← Lp.integral_norm_sq_eq_norm_sq, show ∫ x : CoordinateSpace 1, ‖(u.toLp 2 volume) x‖ ^ 2 =
        ∫ x : CoordinateSpace 1, Real.exp (-4 * (x 0) ^ 2) by
      refine integral_congr_ae ?_; filter_upwards [u.coeFn_toLp 2 volume] with x hx
      rw [hx, hu_norm_sq], integral_coord1 (fun t ↦ Real.exp (-4 * t ^ 2))]
    simpa [neg_mul] using integral_gaussian 4
  · rw [hu_apply x]; refine lineDerivOp_single_eq_deriv (∂_{e₀} u) 0 x ?_
    rw [show (fun t : ℝ ↦ ∂_{e₀} u (x + (t - x 0) • e₀)) = fun t ↦
        Complex.exp ((k * t : ℝ) * Complex.I) * (Real.exp (-2 * t ^ 2) : ℂ) *
          (Complex.I * (k : ℂ) - 4 * (t : ℂ)) from funext fun t ↦ by rw [hdu1]; simp [e₀]]
    convert hasDerivAt_deriv_exp_I_mul_gaussian k 2 (x 0) using 1 <;> [funext s; skip] <;>
      (push_cast; ring)

/-- **Sharpness 2 — Dropping nonnegativity fails**: on `CoordinateSpace 1`, `-laplacianSymbol 1`
is uniform of order `2` and self-adjoint, violates nonnegativity, and fails the Fefferman–Phong
lower bound. -/
theorem not_feffermanPhong_neg_laplacian :
    let a : Symbol 1 ℂ ℂ 2 := -(laplacianSymbol 1)
    a.IsUniform ∧ (∀ z, (a.coefficient z).adjoint = a.coefficient z) ∧
      (∃ z, (a.coefficient z 1).re < 0) ∧
      ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace 1, ℂ),
        -(∫ x, ⟪quantizeSchwartzValue a.coefficient u x, u x⟫_ℂ).re ≤
          C * ‖u.toLp 2 (volume : Measure (CoordinateSpace 1))‖ ^ 2 := by
  intro a
  refine ⟨(isUniform_laplacianSymbol 1).neg, fun z ↦ by
      rw [show a.coefficient z = -(laplacianSymbol 1).coefficient z from rfl, map_neg,
        adjoint_coefficient_laplacianSymbol],
    ⟨(0, EuclideanSpace.single 0 1), by simp [a, coefficient_laplacianSymbol]⟩, ?_⟩
  rintro ⟨C, hC0, hC⟩
  let k : ℝ := C + 1; let e₀ : CoordinateSpace 1 := EuclideanSpace.single 0 1
  let u : 𝓢(CoordinateSpace 1, ℂ) :=
    (SchwartzMap.gaussian (b := (2 : ℂ)) (by norm_num)).cutoffExponential 1 (k • e₀) 1
  obtain ⟨hu_norm, hu_L2, hdu2⟩ := gaussianExp1D_props k
  have hre_pt (x : CoordinateSpace 1) : (⟪quantizeSchwartzValue a.coefficient u x, u x⟫_ℂ).re =
      -((k ^ 2 + 4 + -16 * (x 0) ^ 2 + 0 * (x 0) ^ 4 + 0 * (x 0) ^ 6) *
        Real.exp (-4 * (x 0) ^ 2)) := by
    rw [quantizeSchwartzValue_comp_ofInner2 (fun _ ↦ -.id ℂ ℂ) 0 0
        (fun ⟨_, _⟩ ↦ by simp [a, laplacianSymbol]) u x]
    simp only [neg_apply, ContinuousLinearMap.id_apply, neg_neg]
    rw [show EuclideanSpace.single 0 (1 : ℝ) = e₀ from rfl, hdu2 x, RCLike.inner_apply,
      (starRingEnd ℂ).map_mul, ← mul_assoc, hu_norm x]
    simp only [← Complex.ofReal_pow, map_sub, map_add, map_neg, map_mul, map_ofNat,
      Complex.conj_ofReal, Complex.conj_I, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
      Complex.im_ofNat]
    ring
  have hbound := hC u
  rw [re_integral_inner_quantize_eq (isUniform_laplacianSymbol 1).neg u,
    integral_congr_ae (.of_forall hre_pt), integral_neg,
    integral_coord1 (fun t ↦ (k ^ 2 + 4 + -16 * t ^ 2 + 0 * t ^ 4 + 0 * t ^ 6) *
      Real.exp (-4 * t ^ 2)), (poly6_mul_exp_props (k := 4) (by norm_num) _ _ _ _).2, hu_L2]
    at hbound
  have hsq : 0 < √(π / 4) := Real.sqrt_pos.mpr (by positivity)
  dsimp only [k] at hbound; nlinarith [sq_nonneg C]

/-- **Sharpness 3 — Dropping self-adjointness fails**: on `CoordinateSpace 1`,
`a(x, ξ) = i sin(x₀) ξ₀² • id_ℂ` is uniform of order `2` and satisfies `0 ≤ Re(a(x, ξ) 1)`
everywhere, yet is not self-adjoint and fails the Fefferman–Phong lower bound. -/
theorem not_feffermanPhong_of_nonSelfAdjoint :
    ∃ a : Symbol 1 ℂ ℂ 2, a.IsUniform ∧ (∀ z, 0 ≤ (a.coefficient z 1).re) ∧
      (¬ ∀ z, (a.coefficient z).adjoint = a.coefficient z) ∧
      ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace 1, ℂ),
        -(∫ x, ⟪quantizeSchwartzValue a.coefficient u x, u x⟫_ℂ).re ≤
          C * ‖u.toLp 2 (volume : Measure (CoordinateSpace 1))‖ ^ 2 := by
  let e₀ : CoordinateSpace 1 := EuclideanSpace.single 0 1
  let a : Symbol 1 ℂ ℂ 2 := Symbol.inclusion (by norm_num : (0 : ℝ) + (1 + 1) ≤ 2)
    ((sinSpatialSymbol 0 (Complex.I • .id ℂ ℂ)).comp ((ofInner e₀).comp (ofInner e₀)))
  have ha_unif : a.IsUniform := ((isUniform_sinSpatialSymbol 0 _).comp
    ((isUniform_ofInner e₀).comp (isUniform_ofInner e₀))).inclusion _
  have ha_coeff (x ξ : CoordinateSpace 1) : a.coefficient (x, ξ) =
      (Complex.I * ((Real.sin (x 0) * (ξ 0) ^ 2 : ℝ) : ℂ)) • .id ℂ ℂ := by
    simp only [a, e₀, coefficient_inclusion, coefficient_comp,
      coefficient_sinSpatialSymbol, coefficient_ofInner, EuclideanSpace.inner_single_right, one_mul,
      starRingEnd_apply, star_trivial, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.id_comp, smul_smul, Complex.ofReal_mul, sq]; congr 1; ring
  refine ⟨a, ha_unif, fun ⟨x, ξ⟩ ↦ by
      simp only [ha_coeff, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, mul_zero, sub_zero, le_refl],
    fun hadj ↦ by
      have h := (scalar_adjoint_eq_self_iff _).1 (hadj ((π / 2) • e₀, e₀))
      simp [ha_coeff, e₀] at h, ?_⟩
  rintro ⟨C, hC0, hC⟩
  let k : ℝ := 2 * C + 1; have hk_pos : 0 < k := by positivity
  let u : 𝓢(CoordinateSpace 1, ℂ) :=
    (SchwartzMap.gaussian (b := (2 : ℂ)) (by norm_num)).cutoffExponential 1 (k • e₀) 1
  obtain ⟨hu_norm, hu_L2, hdu2⟩ := gaussianExp1D_props k
  have hre_pt (x : CoordinateSpace 1) : (⟪quantizeSchwartzValue a.coefficient u x, u x⟫_ℂ).re =
      -8 * k * (x 0 * Real.sin (x 0) * Real.exp (-4 * (x 0) ^ 2)) := by
    rw [quantizeSchwartzValue_comp_ofInner2
        (fun y ↦ (Real.sin (y 0) : ℂ) • (Complex.I • .id ℂ ℂ)) 0 0
        (fun ⟨_, _⟩ ↦ by simp [a, coefficient_sinSpatialSymbol, e₀]) u x,
      show EuclideanSpace.single 0 (1 : ℝ) = e₀ from rfl, hdu2 x, RCLike.inner_apply,
      show u x * starRingEnd ℂ (((Real.sin (x 0) : ℂ) •
          (Complex.I • ContinuousLinearMap.id ℂ ℂ))
          (-(u x * (-((k ^ 2 : ℝ) : ℂ) - 8 * Complex.I * (k : ℂ) * (x 0 : ℂ) +
            16 * ((x 0) ^ 2 : ℂ) - 4)))) =
        (Real.exp (-4 * (x 0) ^ 2) : ℂ) * (Complex.I * (Real.sin (x 0) : ℂ) *
          (-((k ^ 2 : ℝ) : ℂ) + 8 * Complex.I * (k : ℂ) * (x 0 : ℂ) +
            16 * ((x 0) ^ 2 : ℂ) - 4)) by
        simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, map_mul, map_neg, map_add,
          map_sub, map_pow, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
        linear_combination (Complex.I * (Real.sin (x 0) : ℂ) *
          (-((k ^ 2 : ℝ) : ℂ) + 8 * Complex.I * (k : ℂ) * (x 0 : ℂ) +
            16 * ((x 0) ^ 2 : ℂ) - 4)) * hu_norm x]
    simp only [← Complex.ofReal_pow, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hbound := hC u
  rw [re_integral_inner_quantize_eq ha_unif u, integral_congr_ae (.of_forall hre_pt),
    integral_coord1 (fun t ↦ -8 * k * (t * Real.sin t * Real.exp (-4 * t ^ 2))),
    integral_const_mul, hu_L2] at hbound
  have hlow := (mul_sin_mul_exp_props (k := 4) (by norm_num)).2
  have hsq : 0 < √(π / 4) := Real.sqrt_pos.mpr (by positivity)
  dsimp only [k] at hbound; nlinarith

end Sharpness

end TauCeti.Symbol
