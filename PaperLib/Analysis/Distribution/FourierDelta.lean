module

public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.MeasureTheory.Group.Integral

/-!
# Conjugation, Plane Waves, and Discrete Dirac Delta Combinations

This module develops complex conjugation on complex-valued Schwartz functions and scalar tempered
distributions, the temperate-growth and `L^∞` plane-wave representations of the Fourier and inverse
Fourier transforms of translated Dirac delta distributions, and the linear independence, exact
distributional support, and conjugation-invariance characterization of finite linear combinations of
Dirac deltas on finite-dimensional real spaces.

All declarations in this module hold under standard Lean axioms.

## Main declarations

* `SchwartzMap.conjMap`: pointwise complex conjugation `φ ↦ (x ↦ star (φ x))` on `𝓢(E, ℂ)`.
* `TemperedDistribution.conjDist`: complex conjugation `u ↦ (φ ↦ star (u (conjMap φ)))` on scalar
  tempered distributions `𝓢'(E, ℂ)`, together with continuity (`continuous_conjDist`), algebraic
  simplification rules, `conjDist_delta`, and the `L^∞` inverse-Fourier intertwining identity
  `conjDist_fourierInv_toLp_top`.
* `TemperedDistribution.planeWave`: the Euclidean plane wave
  `ξ ↦ exp (-2 * π * I * ⟪ξ, x⟫_ℝ)` associated with a spatial frequency `x : E`, with regularity,
  unit-modulus, `L^∞`, and temperate-growth lemmas.
* `TemperedDistribution.fourier_delta`, `TemperedDistribution.fourierInv_delta`,
  `TemperedDistribution.fourierInv_planeWave`, `TemperedDistribution.fourierInv_toLp_top_planeWave`:
  distributional Fourier and inverse Fourier transforms of `delta x` and plane waves.
* `TemperedDistribution.exists_schwartz_eval_one_zero_of_notMem`,
  `TemperedDistribution.sum_smul_delta_eq_zero_iff`, `TemperedDistribution.linearIndependent_delta`:
  smooth Schwartz separation of a point from a finite set and `ℂ`-linear independence of `delta`.
* `TemperedDistribution.dsupport_sum_smul_delta`,
  `TemperedDistribution.dsupport_sum_smul_delta_filter`,
  `TemperedDistribution.dsupport_sum_smul_delta_subset`,
  `TemperedDistribution.conjDist_sum_smul_delta_eq_self_iff`: exact distributional support and
  real-coefficient characterization of finite linear combinations `∑ x ∈ s, c x • delta x`, plus
  planar two-point benchmarks on `EuclideanSpace ℝ (Fin 2)`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

/-! ### Complex conjugation of Schwartz functions and scalar tempered distributions -/

namespace SchwartzMap

section Conjugation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise complex conjugation of a complex-valued Schwartz function, realized by
postcomposing with the continuous `ℝ`-linear equivalence `Complex.conjCLE`. -/
def conjMap (φ : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)

/-- Unapplied definition of `SchwartzMap.conjMap` via postcomposition with `Complex.conjCLE`. -/
theorem conjMap_def (φ : 𝓢(E, ℂ)) :
    conjMap φ = φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by rfl

@[simp]
theorem conjMap_apply (φ : 𝓢(E, ℂ)) (x : E) : conjMap φ x = star (φ x) := by rfl

@[simp]
theorem conjMap_conjMap (φ : 𝓢(E, ℂ)) : conjMap (conjMap φ) = φ := by ext x; simp

end Conjugation

end SchwartzMap

namespace TemperedDistribution

section Conjugation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Complex conjugation of a scalar tempered distribution `u : 𝓢'(E, ℂ)`, defined by
`conjDist u φ = star (u (conjMap φ))`. -/
def conjDist (u : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(E, ℂ) ℂ
    { toFun := fun φ ↦ star (u (SchwartzMap.conjMap φ))
      map_add' := fun φ ψ ↦ by
        have hadd : (φ + ψ).conjMap = φ.conjMap + ψ.conjMap := by ext x; simp
        rw [hadd, map_add, star_add]
      map_smul' := fun c φ ↦ by
        have hsmul : (c • φ).conjMap = star c • φ.conjMap := by ext x; simp
        rw [hsmul, map_smul, smul_eq_mul, star_mul', star_star]
        rfl
      cont := continuous_star.comp
        ((map_continuous u).comp
          (SchwartzMap.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)).continuous) }

@[simp]
theorem conjDist_apply (u : 𝓢'(E, ℂ)) (φ : 𝓢(E, ℂ)) :
    conjDist u φ = star (u (SchwartzMap.conjMap φ)) := by rfl

/-- Complex conjugation is continuous on scalar tempered distributions with respect to the
topology of pointwise convergence. -/
theorem continuous_conjDist : Continuous (conjDist (E := E)) := by
  refine PointwiseConvergenceCLM.continuous_of_continuous_eval fun φ ↦ ?_
  simp_rw [conjDist_apply]
  exact continuous_star.comp (continuous_eval_const (SchwartzMap.conjMap φ))

@[simp]
theorem conjDist_conjDist (u : 𝓢'(E, ℂ)) : conjDist (conjDist u) = u := by ext φ; simp

@[simp]
theorem conjDist_zero : conjDist (0 : 𝓢'(E, ℂ)) = 0 := by ext φ; simp

@[simp]
theorem conjDist_add (u v : 𝓢'(E, ℂ)) : conjDist (u + v) = conjDist u + conjDist v := by
  ext φ; simp

@[simp]
theorem conjDist_neg (u : 𝓢'(E, ℂ)) : conjDist (-u) = -conjDist u := by ext φ; simp

@[simp]
theorem conjDist_sub (u v : 𝓢'(E, ℂ)) : conjDist (u - v) = conjDist u - conjDist v := by
  ext φ; simp

@[simp]
theorem conjDist_smul (c : ℂ) (u : 𝓢'(E, ℂ)) : conjDist (c • u) = star c • conjDist u := by
  ext φ; simp

/-- Distributional complex conjugation commutes with finite sums. -/
theorem conjDist_sum {ι : Type*} (s : Finset ι) (f : ι → 𝓢'(E, ℂ)) :
    conjDist (∑ i ∈ s, f i) = ∑ i ∈ s, conjDist (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => simp [ih]

@[simp]
theorem conjDist_delta (x : E) : conjDist (delta x) = delta x := by ext φ; simp

private theorem sum_apply {ι : Type*} (s : Finset ι) (g : ι → 𝓢'(E, ℂ)) (φ : 𝓢(E, ℂ)) :
    (∑ i ∈ s, g i) φ = ∑ i ∈ s, g i φ :=
  map_sum (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ) g s

end Conjugation

section ConjFourierInv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem star_fourierInv_conjMap_apply (φ : 𝓢(E, ℂ)) (ξ : E) :
    star ((𝓕⁻ φ.conjMap) ξ) = (𝓕⁻ φ) (-ξ) := by
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq',
    Real.fourierInv_eq']
  change (starRingEnd ℂ) (∫ v, cexp (↑(2 * Real.pi * ⟪v, ξ⟫_ℝ) * I) • (φ.conjMap : E → ℂ) v) =
    ∫ v, cexp (↑(2 * Real.pi * ⟪v, -ξ⟫_ℝ) * I) • (φ : E → ℂ) v
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [SchwartzMap.conjMap_apply, smul_eq_mul, smul_eq_mul, map_mul, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, Complex.conj_I]
  change cexp (↑(2 * Real.pi * ⟪v, ξ⟫_ℝ) * -I) * star (star (φ v)) =
    cexp (↑(2 * Real.pi * ⟪v, -ξ⟫_ℝ) * I) * φ v
  rw [star_star, inner_neg_right]
  congr 2
  push_cast
  ring

/-- Complex conjugation of the distributional inverse Fourier transform of an `L^∞` function `f`
coincides with the distributional inverse Fourier transform of `ξ ↦ star (f (-ξ))`. -/
theorem conjDist_fourierInv_toLp_top {f : E → ℂ}
    (hf : MeasureTheory.MemLp f ⊤ (MeasureTheory.volume : MeasureTheory.Measure E))
    (hf_neg : MeasureTheory.MemLp (fun ξ ↦ star (f (-ξ))) ⊤
      (MeasureTheory.volume : MeasureTheory.Measure E)) :
    conjDist (𝓕⁻ ((hf.toLp f :
      MeasureTheory.Lp ℂ ⊤ (MeasureTheory.volume : MeasureTheory.Measure E)) : 𝓢'(E, ℂ))) =
    𝓕⁻ ((hf_neg.toLp (fun ξ ↦ star (f (-ξ))) :
      MeasureTheory.Lp ℂ ⊤ (MeasureTheory.volume : MeasureTheory.Measure E)) : 𝓢'(E, ℂ)) := by
  ext φ
  simp only [conjDist_apply, fourierInv_apply, MeasureTheory.Lp.toTemperedDistribution_apply]
  have hL : ∫ x, (𝓕⁻ φ.conjMap) x • (hf.toLp f : E → ℂ) x = ∫ x, (𝓕⁻ φ.conjMap) x * f x := by
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [smul_eq_mul, hx]
  have hR :
      ∫ x, (𝓕⁻ φ) x • (hf_neg.toLp (fun ξ ↦ star (f (-ξ))) : E → ℂ) x =
        ∫ x, (𝓕⁻ φ) x * star (f (-x)) := by
    refine integral_congr_ae ?_
    filter_upwards [hf_neg.coeFn_toLp] with x hx
    rw [smul_eq_mul, hx]
  rw [hL, hR]
  change (starRingEnd ℂ) (∫ x, (𝓕⁻ φ.conjMap) x * f x) = ∫ x, (𝓕⁻ φ) x * star (f (-x))
  have hneg := MeasureTheory.integral_neg_eq_self
    (fun x : E ↦ (starRingEnd ℂ) ((𝓕⁻ φ.conjMap) x * f x)) MeasureTheory.volume
  rw [← integral_conj, ← hneg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [map_mul]
  change star ((𝓕⁻ φ.conjMap) (-x)) * star (f (-x)) = (𝓕⁻ φ) x * star (f (-x))
  rw [star_fourierInv_conjMap_apply, neg_neg]

end ConjFourierInv

/-! ### Plane waves and the distributional Fourier transform of `delta x` -/

section PlaneWaveBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Euclidean plane wave `ξ ↦ exp (-2 * π * I * ⟪ξ, x⟫_ℝ)` of spatial frequency `x : E`. -/
def planeWave (x : E) : E → ℂ :=
  fun ξ ↦ Complex.exp (-2 * Real.pi * Complex.I * ⟪ξ, x⟫_ℝ)

/-- Unapplied definition of `TemperedDistribution.planeWave`. -/
theorem planeWave_def (x : E) :
    planeWave x = fun ξ ↦ Complex.exp (-2 * Real.pi * Complex.I * ⟪ξ, x⟫_ℝ) := by rfl

@[simp]
theorem planeWave_apply (x ξ : E) :
    planeWave x ξ = Complex.exp (-2 * Real.pi * Complex.I * ⟪ξ, x⟫_ℝ) := by rfl

@[simp]
theorem planeWave_zero : planeWave (0 : E) = fun _ ↦ 1 := by ext ξ; simp

private theorem planeWave_eq_exp_ofReal_mul_I (x ξ : E) :
    planeWave x ξ = Complex.exp (↑(-2 * Real.pi * ⟪ξ, x⟫_ℝ) * Complex.I) := by
  rw [planeWave_apply]
  congr 1
  push_cast
  ring

/-- Every Euclidean plane wave has unit modulus everywhere. -/
theorem norm_planeWave (x ξ : E) : ‖planeWave x ξ‖ = 1 := by
  rw [planeWave_eq_exp_ofReal_mul_I]
  exact Complex.norm_exp_ofReal_mul_I (-2 * Real.pi * ⟪ξ, x⟫_ℝ)

/-- Every Euclidean plane wave `planeWave x` is continuous. -/
theorem continuous_planeWave (x : E) : Continuous (planeWave x) := by
  rw [planeWave_def]
  fun_prop

/-- Every Euclidean plane wave `planeWave x` has temperate growth. -/
theorem hasTemperateGrowth_planeWave (x : E) : (planeWave x).HasTemperateGrowth := by
  have hlin : (fun ξ : E ↦ (-2 * Real.pi) * ⟪ξ, x⟫_ℝ).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (-2 * Real.pi)).mul
      (Function.hasTemperateGrowth_inner_left x)
  have hcomp :
      ((fun t : ℝ ↦ Complex.exp (↑t * Complex.I)) ∘
        fun ξ : E ↦ (-2 * Real.pi) * ⟪ξ, x⟫_ℝ).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_exp_mul_I.comp hlin
  convert hcomp using 1
  ext ξ
  simp only [Function.comp_apply, planeWave_apply]
  congr 1
  push_cast
  ring

end PlaneWaveBasic

section FourierDelta

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every Euclidean plane wave `planeWave x` belongs to `L^∞` with respect to Lebesgue measure. -/
theorem memLp_top_planeWave (x : E) :
    MeasureTheory.MemLp (planeWave x) ⊤ (MeasureTheory.volume : MeasureTheory.Measure E) :=
  MeasureTheory.memLp_top_of_bound (continuous_planeWave x).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ξ ↦ (norm_planeWave x ξ).le)

/-- The tempered distribution induced by `planeWave x` as an `L^∞` class coincides with its
temperate-growth distributional embedding. -/
theorem toLp_top_planeWave_toTemperedDistribution (x : E) :
    (((memLp_top_planeWave x).toLp (planeWave x) :
      MeasureTheory.Lp ℂ ⊤ (MeasureTheory.volume : MeasureTheory.Measure E)) : 𝓢'(E, ℂ)) =
    (hasTemperateGrowth_planeWave x).toTemperedDistribution := by
  ext φ
  simp only [MeasureTheory.Lp.toTemperedDistribution_apply,
    Function.HasTemperateGrowth.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_top_planeWave x).coeFn_toLp] with ξ hξ
  rw [hξ]

/-- Pairing `𝓕 (delta x)` with a Schwartz function `φ` evaluates `𝓕 φ` at `x`. -/
theorem fourier_delta_apply (x : E) (φ : 𝓢(E, ℂ)) : 𝓕 (delta x) φ = 𝓕 φ x := by rfl

/-- The distributional Fourier transform of `delta x` is the temperate-growth tempered distribution
generated by `planeWave x`. -/
theorem fourier_delta (x : E) :
    𝓕 (delta x) = (hasTemperateGrowth_planeWave x).toTemperedDistribution := by
  ext φ
  rw [fourier_delta_apply, SchwartzMap.fourier_coe, Real.fourier_eq']
  simp only [Function.HasTemperateGrowth.toTemperedDistribution_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [← planeWave_eq_exp_ofReal_mul_I, smul_eq_mul, smul_eq_mul, mul_comm]

/-- Pairing `𝓕⁻ (delta x)` with a Schwartz function `φ` evaluates `𝓕⁻ φ` at `x`. -/
theorem fourierInv_delta_apply (x : E) (φ : 𝓢(E, ℂ)) : 𝓕⁻ (delta x) φ = 𝓕⁻ φ x := by rfl

/-- The distributional inverse Fourier transform of `delta x` is the temperate-growth tempered
distribution generated by `planeWave (-x)`. -/
theorem fourierInv_delta (x : E) :
    𝓕⁻ (delta x) = (hasTemperateGrowth_planeWave (-x)).toTemperedDistribution := by
  ext φ
  rw [fourierInv_delta_apply, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  simp only [Function.HasTemperateGrowth.toTemperedDistribution_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [planeWave_eq_exp_ofReal_mul_I, inner_neg_right, smul_eq_mul, smul_eq_mul, mul_comm]
  congr 2
  push_cast
  ring

/-- The distributional inverse Fourier transform of the temperate-growth plane wave `planeWave x`
is the Dirac delta distribution `delta x`. -/
theorem fourierInv_planeWave (x : E) :
    𝓕⁻ ((hasTemperateGrowth_planeWave x).toTemperedDistribution) = delta x := by
  rw [← fourier_delta, FourierTransform.fourierInv_fourier_eq]

/-- The distributional inverse Fourier transform of `planeWave x` viewed in `L^∞` is the Dirac
delta distribution `delta x`. -/
theorem fourierInv_toLp_top_planeWave (x : E) :
    𝓕⁻ (((memLp_top_planeWave x).toLp (planeWave x) :
      MeasureTheory.Lp ℂ ⊤ (MeasureTheory.volume : MeasureTheory.Measure E)) : 𝓢'(E, ℂ)) =
    delta x := by
  rw [toLp_top_planeWave_toTemperedDistribution, fourierInv_planeWave]

end FourierDelta

/-! ### Finite linear combinations of Dirac deltas, linear independence, and support -/

section DiscreteDeltaSums

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem exists_schwartz_tsupport_subset_of_mem_open {U : Set E} (hU : IsOpen U) {x : E}
    (hx : x ∈ U) :
    ∃ φ : 𝓢(E, ℂ), tsupport (φ : E → ℂ) ⊆ U ∧ φ x = 1 := by
  obtain ⟨u, hsupp, hcomp, hsmooth, -, hx1⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (hU.mem_nhds hx)
  have hcomp' : HasCompactSupport (Complex.ofRealCLM ∘ u) := hcomp.comp_left (map_zero _)
  refine ⟨hcomp'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hsmooth), ?_, ?_⟩
  · exact (tsupport_comp_subset (map_zero Complex.ofRealCLM) u).trans hsupp
  · simp [hx1]

/-- Given a finite subset `s` of a finite-dimensional real normed space `E` and a point `x ∉ s`,
there exists a complex Schwartz function `φ` satisfying `φ x = 1` and `φ y = 0` for all `y ∈ s`. -/
theorem exists_schwartz_eval_one_zero_of_notMem {s : Finset E} {x : E} (hx : x ∉ s) :
    ∃ φ : 𝓢(E, ℂ), φ x = 1 ∧ ∀ y ∈ s, φ y = 0 := by
  have hopen : IsOpen (s : Set E)ᶜ := s.finite_toSet.isClosed.isOpen_compl
  obtain ⟨φ, hsupp, hx1⟩ := exists_schwartz_tsupport_subset_of_mem_open hopen hx
  refine ⟨φ, hx1, fun y hy ↦ ?_⟩
  exact image_eq_zero_of_notMem_tsupport fun h ↦ hsupp h hy

/-- A finite linear combination `∑ x ∈ s, c x • delta x` vanishes if and only if every coefficient
`c x` (`x ∈ s`) vanishes. -/
theorem sum_smul_delta_eq_zero_iff (s : Finset E) (c : E → ℂ) :
    ∑ x ∈ s, c x • delta x = 0 ↔ ∀ x ∈ s, c x = 0 := by
  constructor
  · intro h x₀ hx₀
    classical
    obtain ⟨φ, hφx₀, hφs⟩ :=
      exists_schwartz_eval_one_zero_of_notMem (Finset.notMem_erase x₀ s)
    have heval : (∑ x ∈ s, c x • delta x) φ = 0 := by rw [h]; rfl
    rw [sum_apply, Finset.sum_eq_single x₀] at heval
    · simpa [hφx₀] using heval
    · intro y hys hyne
      simp [hφs y (Finset.mem_erase.mpr ⟨hyne, hys⟩)]
    · exact fun hx₀' ↦ absurd hx₀ hx₀'
  · exact fun h ↦ Finset.sum_eq_zero fun x hx ↦ by simp [h x hx]

/-- Two finite linear combinations of Dirac deltas over `s` are equal if and only if their
coefficients agree at every point of `s`. -/
theorem sum_smul_delta_eq_iff (s : Finset E) (c d : E → ℂ) :
    ∑ x ∈ s, c x • delta x = ∑ x ∈ s, d x • delta x ↔ ∀ x ∈ s, c x = d x := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  have hsub : ∀ x ∈ s, c x • delta x - d x • delta x = (c x - d x) • delta x :=
    fun x _ ↦ (sub_smul (c x) (d x) (delta x)).symm
  rw [Finset.sum_congr rfl hsub, sum_smul_delta_eq_zero_iff]
  simp only [sub_eq_zero]

/-- The family of Dirac delta distributions `x ↦ delta x` on a finite-dimensional real normed
space `E` is `ℂ`-linearly independent in `𝓢'(E, ℂ)`. -/
theorem linearIndependent_delta : LinearIndependent ℂ (delta : E → 𝓢'(E, ℂ)) :=
  linearIndependent_iff'.mpr fun s c h ↦ (sum_smul_delta_eq_zero_iff s c).mp h

/-- The distributional support of a finite linear combination `∑ x ∈ s, c x • delta x : 𝓢'(E, ℂ)`
consists precisely of the points `x ∈ s` with nonzero coefficient `c x ≠ 0`. -/
theorem dsupport_coe_sum_smul_delta (s : Finset E) (c : E → ℂ) :
    Distribution.dsupport (∑ x ∈ s, c x • delta x : 𝓢'(E, ℂ)) = {x : E | x ∈ s ∧ c x ≠ 0} := by
  apply Set.Subset.antisymm
  · have hsub : {x : E | x ∈ s ∧ c x ≠ 0} ⊆ (s : Set E) := fun _ h ↦ h.1
    have hT_closed : IsClosed {x : E | x ∈ s ∧ c x ≠ 0} := (s.finite_toSet.subset hsub).isClosed
    have hvan : Distribution.IsVanishingOn (∑ x ∈ s, c x • delta x : 𝓢'(E, ℂ))
        {x : E | x ∈ s ∧ c x ≠ 0}ᶜ := by
      intro φ hφ
      rw [sum_apply]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      by_cases hcx : c x = 0
      · simp [hcx]
      · have hx_notMem : x ∉ tsupport (φ : E → ℂ) := fun h ↦ hφ h ⟨hx, hcx⟩
        simp [image_eq_zero_of_notMem_tsupport hx_notMem]
    exact fun z hz ↦
      (Distribution.mem_dsupport_iff z).mp hz {x : E | x ∈ s ∧ c x ≠ 0} hvan hT_closed
  · rintro x₀ ⟨hx₀s, hcx₀⟩
    rw [Distribution.mem_dsupport_iff_forall_exists_ne]
    intro U hx₀U hU
    have hsub' : {y : E | y ≠ x₀ ∧ y ∈ s} ⊆ (s : Set E) := fun _ h ↦ h.2
    have hS'_closed : IsClosed {y : E | y ≠ x₀ ∧ y ∈ s} := (s.finite_toSet.subset hsub').isClosed
    have hopen : IsOpen (U ∩ {y : E | y ≠ x₀ ∧ y ∈ s}ᶜ) := hU.inter hS'_closed.isOpen_compl
    have hx₀_mem : x₀ ∈ U ∩ {y : E | y ≠ x₀ ∧ y ∈ s}ᶜ := ⟨hx₀U, fun h ↦ h.1 rfl⟩
    obtain ⟨φ, hsupp, hφx₀⟩ := exists_schwartz_tsupport_subset_of_mem_open hopen hx₀_mem
    refine ⟨φ, hsupp.trans Set.inter_subset_left, ?_⟩
    rw [sum_apply, Finset.sum_eq_single x₀]
    · simpa [hφx₀] using hcx₀
    · intro y hys hyne
      have hy_notMem : y ∉ tsupport (φ : E → ℂ) := fun h ↦ (hsupp h).2 ⟨hyne, hys⟩
      simp [image_eq_zero_of_notMem_tsupport hy_notMem]
    · exact fun hx₀' ↦ absurd hx₀s hx₀'

/-- The distributional support of `∑ x ∈ s, c x • delta x` consists precisely of the points
`x ∈ s` with nonzero coefficient `c x ≠ 0`. -/
theorem dsupport_sum_smul_delta (s : Finset E) (c : E → ℂ) :
    Distribution.dsupport (∑ x ∈ s, c x • delta x) = {x : E | x ∈ s ∧ c x ≠ 0} := by
  have hcoe : (∑ x ∈ s, ⇑(c x • delta x)) = ⇑(∑ x ∈ s, c x • delta x : 𝓢'(E, ℂ)) := by
    ext φ; rw [Finset.sum_apply, sum_apply]
  rw [hcoe, dsupport_coe_sum_smul_delta]

/-- `Finset.filter` form of `dsupport_sum_smul_delta` when `c x ≠ 0` is decidable. -/
theorem dsupport_sum_smul_delta_filter (s : Finset E) (c : E → ℂ)
    [DecidablePred fun x ↦ c x ≠ 0] :
    Distribution.dsupport (∑ x ∈ s, c x • delta x) = ↑(s.filter fun x ↦ c x ≠ 0) := by
  rw [dsupport_sum_smul_delta]
  ext x
  simp

/-- The distributional support of `∑ x ∈ s, c x • delta x` is contained in `s`. -/
theorem dsupport_sum_smul_delta_subset (s : Finset E) (c : E → ℂ) :
    Distribution.dsupport (∑ x ∈ s, c x • delta x) ⊆ (s : Set E) := by
  rw [dsupport_sum_smul_delta]
  exact fun _ h ↦ h.1

/-- The distributional support of `∑ x ∈ s, c x • delta x : 𝓢'(E, ℂ)` is contained in `s`. -/
theorem dsupport_coe_sum_smul_delta_subset (s : Finset E) (c : E → ℂ) :
    Distribution.dsupport (∑ x ∈ s, c x • delta x : 𝓢'(E, ℂ)) ⊆ (s : Set E) := by
  rw [dsupport_coe_sum_smul_delta]
  exact fun _ h ↦ h.1

/-- A finite linear combination `∑ x ∈ s, c x • delta x` is fixed by distributional complex
conjugation if and only if every coefficient `c x` (`x ∈ s`) has zero imaginary part. -/
theorem conjDist_sum_smul_delta_eq_self_iff (s : Finset E) (c : E → ℂ) :
    conjDist (∑ x ∈ s, c x • delta x) = ∑ x ∈ s, c x • delta x ↔ ∀ x ∈ s, (c x).im = 0 := by
  rw [conjDist_sum]
  have hterm : (∑ x ∈ s, conjDist (c x • delta x)) = ∑ x ∈ s, star (c x) • delta x :=
    Finset.sum_congr rfl fun x _ ↦ by rw [conjDist_smul, conjDist_delta]
  rw [hterm, sum_smul_delta_eq_iff]
  exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦ Complex.conj_eq_iff_im

end DiscreteDeltaSums

/-! ### Planar benchmarks on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarBenchmarks

/-- For any two distinct points `p ≠ q` in `EuclideanSpace ℝ (Fin 2)` and weights with `c p ≠ 0`
and `c q = 0`, the two-point sum over `{p, q}` has distributional support `{p}`. -/
theorem dsupport_planar_two_point_delta {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q)
    {c : EuclideanSpace ℝ (Fin 2) → ℂ} (hcp : c p ≠ 0) (hcq : c q = 0) :
    Distribution.dsupport
        (∑ x ∈ Finset.cons p {q} (Finset.notMem_singleton.mpr hpq), c x • delta x :
          𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)) = {p} := by
  rw [dsupport_coe_sum_smul_delta]
  ext x
  simp only [Set.mem_ofPred_eq, Finset.mem_cons, Finset.mem_singleton, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl, hcx⟩
    · rfl
    · exact absurd hcq hcx
  · rintro rfl
    exact ⟨Or.inl rfl, hcp⟩

/-- Explicit planar witness on `EuclideanSpace ℝ (Fin 2)` exhibiting distinct points `p ≠ q`, a
two-point `Finset` `s` containing both `p` and `q`, and weights with `c p ≠ 0` and `c q = 0` whose
Dirac delta sum is conjugation-invariant, has distributional support `{p}`, and satisfies Fourier
inversion from `planeWave p`. -/
theorem exists_planar_two_point_delta_dsupport :
    ∃ (p q : EuclideanSpace ℝ (Fin 2)) (s : Finset (EuclideanSpace ℝ (Fin 2)))
      (c : EuclideanSpace ℝ (Fin 2) → ℂ),
      p ≠ q ∧ p ∈ s ∧ q ∈ s ∧ c p ≠ 0 ∧ c q = 0 ∧
      Distribution.dsupport (∑ x ∈ s, c x • delta x : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)) = {p} ∧
      conjDist (∑ x ∈ s, c x • delta x) = ∑ x ∈ s, c x • delta x ∧
      𝓕⁻ ((hasTemperateGrowth_planeWave p).toTemperedDistribution) = delta p := by
  let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let q : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hpq : p ≠ q := fun h ↦ by
    have h0 : p 0 = q 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [p, q] at h0
  let s : Finset (EuclideanSpace ℝ (Fin 2)) :=
    Finset.cons p {q} (Finset.notMem_singleton.mpr hpq)
  let c : EuclideanSpace ℝ (Fin 2) → ℂ := fun v ↦ (v 0 : ℂ)
  have hcp : c p ≠ 0 := by simp [c, p]
  have hcq : c q = 0 := by simp [c, q]
  refine ⟨p, q, s, c, hpq, Finset.mem_cons_self p {q},
    Finset.mem_cons.mpr (Or.inr (Finset.mem_singleton_self q)), hcp, hcq,
    dsupport_planar_two_point_delta hpq hcp hcq, ?_, fourierInv_planeWave p⟩
  rw [conjDist_sum_smul_delta_eq_self_iff]
  exact fun _ _ ↦ by simp [c]

end PlanarBenchmarks

end TemperedDistribution
