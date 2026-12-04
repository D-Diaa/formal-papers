/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Distribution.TemperedDistribution.LaplacianResolvent
public import TauCeti.Analysis.Sobolev.BesselPotential.Duality
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Fourier.L2Multiplier
import TauCeti.Analysis.Sobolev.BesselPotential.Rellich
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import TauCeti.MeasureTheory.Function.Lp.Multiplication
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Weighted Bessel Sobolev spaces $H^k_s(E; F)$

Let `E` be a finite-dimensional real inner product space and `F` a complex Hilbert space. We define
the Japanese bracket `⟨x⟩ = √(1 + ‖x‖²)`, the exact Bessel operator `(1 - Δ)^{k/2}` on tempered
distributions `𝓢'(E, F)` (with Fourier symbol `(1 + (2π)² ‖ξ‖²)^{k/2}`), the polynomial weight
operator `⟨x⟩^s`, and the weighted Sobolev Hilbert spaces `H^k_s(E; F)` consisting of tempered
distributions `u` such that `⟨x⟩^s (1 - Δ)^{k/2} u ∈ L²(E; F)`.

## Main declarations

* `WeightedBessel.japBracket`: the Japanese bracket `⟨x⟩ = √(1 + ‖x‖²)`.
* `WeightedBessel.laplacianPowerOp`: the exact Bessel operator `(1 - Δ)^{k/2}` on `𝓢'(E, F)`,
  forming a one-parameter group with `k = 2` equal to `-Δ + 1` and `k = -2` equal to `(1 - Δ)⁻¹`.
* `WeightedBessel.japWeightOp`: multiplication by `⟨x⟩^s` on `𝓢'(E, F)`, forming a one-parameter
  group.
* `WeightedBessel.MemWeightedSobolev` and `WeightedBessel.WeightedSobolevSpace`: unbundled and
  bundled weighted Sobolev spaces `H^k_s(E; F)` with full Hilbert space structure and linear
  isometry `WeightedSobolevSpace.toLpₗᵢ : H^k_s(E; F) ≃ₗᵢ[ℂ] L²(E; F)`.
* `WeightedBessel.equivBesselPotential`: continuous linear equivalence between `H^k_0(E; F)` and
  Mathlib's Bessel potential space `H^k(E, F)`.
* `WeightedBessel.weightInclusion` and `WeightedBessel.orderInclusionZero`: contractive continuous
  inclusions lowering weight `s` (at fixed `k`) and lowering order `k` (at weight `0`).
* `WeightedBessel.weightedL2Pairing`, `WeightedBessel.weightedL2SesqPairing`,
  `WeightedBessel.zeroWeightPairing`, `WeightedBessel.zeroWeightSesqPairing`: canonical duality
  pairings at order `k = 0` and at weight `s = 0`.
* `WeightedBessel.MemWeightedSobolevInfty`, `WeightedBessel.MemWeightedSobolevNegInfty`,
  `WeightedBessel.MemWeightedSobolevPlus`, `WeightedBessel.MemWeightedSobolevMinus`,
  `WeightedBessel.MemWeightedL2`, `WeightedBessel.MemLocalH1`: intersection, union, and local
  regularity predicates in `𝓢'(E, F)`.
* `WeightedBessel.isCompactOperator_toZero_of_lt`: Rellich-type compact embedding
  `H^{k₁}_s(E; F) → H^{k₂}_0(E; F)` for `k₂ < k₁`, `0 < s`, and finite-dimensional `F`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution Filter Function Set
open scoped ENNReal NNReal Real SchwartzMap BesselPotentialSpace Laplacian ContDiff Topology

namespace WeightedBessel

/-! ### Japanese bracket weight -/

section JapBracket

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The Japanese bracket `⟨x⟩ = √(1 + ‖x‖²)` on a seminormed additive group. -/
def japBracket (x : E) : ℝ :=
  Real.sqrt (1 + ‖x‖ ^ 2)

/-- Definitional formula for the Japanese bracket. -/
theorem japBracket_def (x : E) : japBracket x = Real.sqrt (1 + ‖x‖ ^ 2) := by rfl

/-- The Japanese bracket is strictly positive everywhere. -/
theorem japBracket_pos (x : E) : 0 < japBracket x :=
  Real.sqrt_pos.mpr (by positivity)

/-- The Japanese bracket is bounded below by `1`. -/
theorem one_le_japBracket (x : E) : 1 ≤ japBracket x := by
  rw [japBracket_def, Real.one_le_sqrt]; linarith [sq_nonneg ‖x‖]

/-- The norm is bounded above by the Japanese bracket. -/
theorem norm_le_japBracket (x : E) : ‖x‖ ≤ japBracket x := by
  rw [japBracket_def]; exact Real.le_sqrt_of_sq_le (by linarith)

/-- The square of the Japanese bracket is `1 + ‖x‖²`. -/
@[simp]
theorem japBracket_sq (x : E) : japBracket x ^ 2 = 1 + ‖x‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Real powers of the Japanese bracket: `⟨x⟩ ^ s = (1 + ‖x‖²) ^ (s / 2)`. -/
theorem japBracket_rpow_eq (x : E) (s : ℝ) :
    japBracket x ^ s = (1 + ‖x‖ ^ 2) ^ (s / 2) := by
  rw [japBracket_def, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  congr 1; ring

/-- The Japanese bracket at `0` equals `1`. -/
@[simp]
theorem japBracket_zero : japBracket (0 : E) = 1 := by simp [japBracket_def]

/-- The Japanese bracket is an even function. -/
@[simp]
theorem japBracket_neg (x : E) : japBracket (-x) = japBracket x := by simp [japBracket_def]

/-- The Japanese bracket is continuous. -/
theorem continuous_japBracket : Continuous (japBracket (E := E)) := by
  unfold japBracket; fun_prop

end JapBracket

/-! ### Exact Bessel operator `(1 - Δ)^{k/2}` and Japanese weight operator `⟨x⟩^s` -/

section Operators

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_two_pi_smul_sq (ξ : E) :
    ‖(2 * π) • ξ‖ ^ 2 = (2 * π) ^ 2 * ‖ξ‖ ^ 2 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hasTemperateGrowth_laplacianPowerSymbol (k : ℝ) :
    (fun ξ : E ↦ (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (k / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
  have hreal : (fun ξ : E ↦ (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (k / 2)).HasTemperateGrowth := by
    have h := Function.hasTemperateGrowth_one_add_norm_smul_sq_rpow (H := E) (2 * π) (k / 2)
    have heq : (fun ξ : E ↦ (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (k / 2)) =
        fun ξ : E ↦ (1 + ‖(2 * π) • ξ‖ ^ 2) ^ (k / 2) := by
      ext ξ
      rw [norm_two_pi_smul_sq]
    rwa [heq]
  exact Complex.ofRealCLM.hasTemperateGrowth.comp hreal

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hasTemperateGrowth_japWeightSymbol (s : ℝ) :
    (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
  fun_prop

variable (E F) in
/-- The exact Bessel operator `(1 - Δ)^{k/2}` on tempered distributions `𝓢'(E, F)`, defined as the
Fourier multiplier with symbol `(1 + (2π)² ‖ξ‖²)^{k/2}`. -/
def laplacianPowerOp (k : ℝ) : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  TemperedDistribution.fourierMultiplierCLM F
    (fun ξ : E ↦ (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (k / 2) : ℝ) : ℂ))

variable (E F) in
/-- Definitional characterization of `laplacianPowerOp` as a Fourier multiplier. -/
theorem laplacianPowerOp_def (k : ℝ) :
    laplacianPowerOp E F k =
      TemperedDistribution.fourierMultiplierCLM F
        (fun ξ : E ↦ (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (k / 2) : ℝ) : ℂ)) := by
  rfl

/-- At order `0`, the exact Bessel operator is the identity. -/
@[simp]
theorem laplacianPowerOp_zero :
    laplacianPowerOp E F 0 = ContinuousLinearMap.id ℂ 𝓢'(E, F) := by
  rw [laplacianPowerOp_def]
  have h : (fun ξ : E ↦ (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ ((0 : ℝ) / 2) : ℝ) : ℂ)) =
      fun _ ↦ 1 := by
    ext ξ
    simp
  rw [h]
  ext u φ
  simp

/-- The exact Bessel operators form a one-parameter group under composition. -/
theorem laplacianPowerOp_comp (k₁ k₂ : ℝ) :
    laplacianPowerOp E F k₁ ∘L laplacianPowerOp E F k₂ = laplacianPowerOp E F (k₁ + k₂) := by
  rw [laplacianPowerOp_def, laplacianPowerOp_def, laplacianPowerOp_def,
    TemperedDistribution.fourierMultiplierCLM_compL_fourierMultiplierCLM
      (hasTemperateGrowth_laplacianPowerSymbol k₂) (hasTemperateGrowth_laplacianPowerSymbol k₁)]
  congr 1
  ext ξ
  simp only [Pi.mul_apply, ← Complex.ofReal_mul,
    ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2)]
  congr 2
  ring

/-- Pointwise composition law for `laplacianPowerOp`. -/
@[simp]
theorem laplacianPowerOp_apply_laplacianPowerOp (k₁ k₂ : ℝ) (u : 𝓢'(E, F)) :
    laplacianPowerOp E F k₁ (laplacianPowerOp E F k₂ u) = laplacianPowerOp E F (k₁ + k₂) u := by
  change (laplacianPowerOp E F k₁ ∘L laplacianPowerOp E F k₂) u = _
  rw [laplacianPowerOp_comp]

/-- Inverting `laplacianPowerOp E F k` via `laplacianPowerOp E F (-k)`. -/
theorem laplacianPowerOp_neg_apply_eq_iff (k : ℝ) (u v : 𝓢'(E, F)) :
    laplacianPowerOp E F (-k) u = v ↔ laplacianPowerOp E F k v = u := by
  constructor <;> intro h
  · rw [← h, laplacianPowerOp_apply_laplacianPowerOp, add_neg_cancel, laplacianPowerOp_zero,
      ContinuousLinearMap.id_apply]
  · rw [← h, laplacianPowerOp_apply_laplacianPowerOp, neg_add_cancel, laplacianPowerOp_zero,
      ContinuousLinearMap.id_apply]

/-- At order `2`, `laplacianPowerOp` equals `-Δ + 1`. -/
theorem laplacianPowerOp_two (u : 𝓢'(E, F)) :
    laplacianPowerOp E F 2 u = -Δ u + u := by
  have h1 := TemperedDistribution.neg_laplacian_add_smul_eq_fourierMultiplierCLM (1 : ℝ) u
  rw [one_smul] at h1
  rw [h1, laplacianPowerOp_def]
  congr 2
  ext ξ
  norm_num [add_comm]

/-- At order `-2`, `laplacianPowerOp` equals the Laplacian resolvent `(1 - Δ)⁻¹`. -/
theorem laplacianPowerOp_neg_two (u : 𝓢'(E, F)) :
    laplacianPowerOp E F (-2) u = TemperedDistribution.laplacianResolvent F 1 u := by
  rw [TemperedDistribution.laplacianResolvent_eq_fourierMultiplierCLM, laplacianPowerOp_def]
  congr 2
  ext ξ
  have h : (-2 : ℝ) / 2 = -1 := by norm_num
  rw [h, Real.rpow_neg_one, add_comm]

variable (E F) in
/-- Multiplication by the Japanese weight `⟨x⟩^s = (1 + ‖x‖²)^{s/2}` on tempered distributions
`𝓢'(E, F)`. -/
def japWeightOp (s : ℝ) : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  TemperedDistribution.smulLeftCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
variable (E F) in
/-- Definitional characterization of `japWeightOp` as left multiplication. -/
theorem japWeightOp_def (s : ℝ) :
    japWeightOp E F s =
      TemperedDistribution.smulLeftCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) := by
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- At weight `0`, the Japanese weight operator is the identity. -/
@[simp]
theorem japWeightOp_zero :
    japWeightOp E F 0 = ContinuousLinearMap.id ℂ 𝓢'(E, F) := by
  rw [japWeightOp_def]
  have h : (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ ((0 : ℝ) / 2) : ℝ) : ℂ)) = fun _ ↦ 1 := by
    ext x
    simp
  rw [h]
  ext u φ
  simp [TemperedDistribution.smulLeftCLM_const]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The Japanese weight operators form a one-parameter group under composition. -/
theorem japWeightOp_comp (s₁ s₂ : ℝ) :
    japWeightOp E F s₁ ∘L japWeightOp E F s₂ = japWeightOp E F (s₁ + s₂) := by
  rw [japWeightOp_def, japWeightOp_def, japWeightOp_def,
    TemperedDistribution.smulLeftCLM_compL_smulLeftCLM
      (hasTemperateGrowth_japWeightSymbol s₂) (hasTemperateGrowth_japWeightSymbol s₁)]
  congr 1
  ext x
  simp only [Pi.mul_apply, ← Complex.ofReal_mul,
    ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2)]
  congr 2
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise composition law for `japWeightOp`. -/
@[simp]
theorem japWeightOp_apply_japWeightOp (s₁ s₂ : ℝ) (u : 𝓢'(E, F)) :
    japWeightOp E F s₁ (japWeightOp E F s₂ u) = japWeightOp E F (s₁ + s₂) u := by
  change (japWeightOp E F s₁ ∘L japWeightOp E F s₂) u = _
  rw [japWeightOp_comp]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Inverting `japWeightOp E F s` via `japWeightOp E F (-s)`. -/
theorem japWeightOp_neg_apply_eq_iff (s : ℝ) (u v : 𝓢'(E, F)) :
    japWeightOp E F (-s) u = v ↔ japWeightOp E F s v = u := by
  constructor <;> intro h
  · rw [← h, japWeightOp_apply_japWeightOp, add_neg_cancel, japWeightOp_zero,
      ContinuousLinearMap.id_apply]
  · rw [← h, japWeightOp_apply_japWeightOp, neg_add_cancel, japWeightOp_zero,
      ContinuousLinearMap.id_apply]

end Operators

/-! ### Weighted Sobolev membership and Hilbert spaces `H^k_s(E; F)` -/

section WeightedSobolev

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- Unbundled membership of a tempered distribution `u` in the weighted Sobolev space `H^k_s(E; F)`:
`⟨x⟩^s (1 - Δ)^{k/2} u` is represented by an `L²(E; F)` function. -/
def MemWeightedSobolev (k s : ℝ) (u : 𝓢'(E, F)) : Prop :=
  ∃ v : Lp F 2 (volume : Measure E),
    japWeightOp E F s (laplacianPowerOp E F k u) = (v : 𝓢'(E, F))

/-- Definitional unfolding of `MemWeightedSobolev`. -/
theorem memWeightedSobolev_def (k s : ℝ) (u : 𝓢'(E, F)) :
    MemWeightedSobolev k s u ↔
      ∃ v : Lp F 2 (volume : Measure E),
        japWeightOp E F s (laplacianPowerOp E F k u) = (v : 𝓢'(E, F)) :=
  Iff.rfl

/-- At `(k, s) = (0, 0)`, membership in `H^0_0` is membership in `L²`. -/
theorem memWeightedSobolev_zero_zero_iff {u : 𝓢'(E, F)} :
    MemWeightedSobolev 0 0 u ↔ ∃ v : Lp F 2 (volume : Measure E), u = (v : 𝓢'(E, F)) := by
  simp [memWeightedSobolev_def]

/-- The zero distribution belongs to every weighted Sobolev space. -/
theorem memWeightedSobolev_zero (k s : ℝ) : MemWeightedSobolev k s (0 : 𝓢'(E, F)) :=
  ⟨0, by simp [Lp.toTemperedDistribution_zero]⟩

/-- Weighted Sobolev membership is closed under addition. -/
theorem MemWeightedSobolev.add {k s : ℝ} {u₁ u₂ : 𝓢'(E, F)}
    (h₁ : MemWeightedSobolev k s u₁) (h₂ : MemWeightedSobolev k s u₂) :
    MemWeightedSobolev k s (u₁ + u₂) := by
  rcases h₁ with ⟨v₁, hv₁⟩
  rcases h₂ with ⟨v₂, hv₂⟩
  exact ⟨v₁ + v₂, by simp [map_add, hv₁, hv₂, Lp.toTemperedDistribution_add]⟩

/-- Weighted Sobolev membership is closed under subtraction. -/
theorem MemWeightedSobolev.sub {k s : ℝ} {u₁ u₂ : 𝓢'(E, F)}
    (h₁ : MemWeightedSobolev k s u₁) (h₂ : MemWeightedSobolev k s u₂) :
    MemWeightedSobolev k s (u₁ - u₂) := by
  rcases h₁ with ⟨v₁, hv₁⟩
  rcases h₂ with ⟨v₂, hv₂⟩
  exact ⟨v₁ - v₂, by simp [map_sub, hv₁, hv₂, Lp.toTemperedDistribution_sub]⟩

/-- Weighted Sobolev membership is closed under negation. -/
theorem MemWeightedSobolev.neg {k s : ℝ} {u : 𝓢'(E, F)}
    (h : MemWeightedSobolev k s u) : MemWeightedSobolev k s (-u) := by
  rcases h with ⟨v, hv⟩
  exact ⟨-v, by simp [map_neg, hv, Lp.toTemperedDistribution_neg]⟩

/-- Weighted Sobolev membership is closed under complex scalar multiplication. -/
theorem MemWeightedSobolev.smul {k s : ℝ} (c : ℂ) {u : 𝓢'(E, F)}
    (h : MemWeightedSobolev k s u) : MemWeightedSobolev k s (c • u) := by
  rcases h with ⟨v, hv⟩
  exact ⟨c • v, by simp [map_smul, hv, Lp.toTemperedDistribution_smul]⟩

/-- Applying `(1 - Δ)^{r/2}` shifts the Sobolev regularity order by `r`. -/
theorem memWeightedSobolev_laplacianPowerOp_iff {k r s : ℝ} {u : 𝓢'(E, F)} :
    MemWeightedSobolev k s (laplacianPowerOp E F r u) ↔ MemWeightedSobolev (k + r) s u := by
  simp [memWeightedSobolev_def]

variable (E F) in
/-- The weighted Sobolev space `H^k_s(E; F)` of order `k` and polynomial weight `s`, consisting of
tempered distributions `u : 𝓢'(E, F)` for which `⟨x⟩^s (1 - Δ)^{k/2} u` is represented by an
`L²(E; F)` function. Both `toDistr` and `toLp` are bundled as data. -/
structure WeightedSobolevSpace (k s : ℝ) where
  /-- The underlying tempered distribution. -/
  toDistr : 𝓢'(E, F)
  /-- The `L²` representative of `⟨x⟩^s (1 - Δ)^{k/2} toDistr`. -/
  toLp : Lp F 2 (volume : Measure E)
  /-- Compatibility identity relating `toDistr` and `toLp`. -/
  weight_laplacian_eq : japWeightOp E F s (laplacianPowerOp E F k toDistr) = (toLp : 𝓢'(E, F))

attribute [coe] WeightedSobolevSpace.toDistr

namespace WeightedSobolevSpace

variable {k k' s s' : ℝ}

instance : CoeHead (WeightedSobolevSpace E F k s) 𝓢'(E, F) where
  coe u := u.toDistr

private theorem ext' {u v : WeightedSobolevSpace E F k s}
    (h₁ : u.toDistr = v.toDistr) (h₂ : u.toLp = v.toLp) : u = v := by
  cases u; cases v; congr

/-- The underlying tempered distribution of an element of `H^k_s` satisfies `MemWeightedSobolev`. -/
theorem memWeightedSobolev_toDistr (u : WeightedSobolevSpace E F k s) :
    MemWeightedSobolev k s u.toDistr :=
  ⟨u.toLp, u.weight_laplacian_eq⟩

/-- Recover `toDistr` from `toLp` by inverting `japWeightOp` and `laplacianPowerOp`. -/
@[simp]
theorem laplacianPowerOp_neg_japWeightOp_neg_toLp (u : WeightedSobolevSpace E F k s) :
    laplacianPowerOp E F (-k) (japWeightOp E F (-s) (u.toLp : 𝓢'(E, F))) = u.toDistr := by
  rw [← u.weight_laplacian_eq, japWeightOp_apply_japWeightOp, neg_add_cancel, japWeightOp_zero,
    ContinuousLinearMap.id_apply, laplacianPowerOp_apply_laplacianPowerOp, neg_add_cancel,
    laplacianPowerOp_zero, ContinuousLinearMap.id_apply]

/-- Equality in `WeightedSobolevSpace` is determined by the underlying tempered distribution. -/
@[ext]
theorem ext {u v : WeightedSobolevSpace E F k s} (h : u.toDistr = v.toDistr) : u = v := by
  refine ext' h (LinearMap.ker_eq_bot.mp MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot ?_)
  calc
    (u.toLp : 𝓢'(E, F)) = japWeightOp E F s (laplacianPowerOp E F k u.toDistr) :=
      u.weight_laplacian_eq.symm
    _ = japWeightOp E F s (laplacianPowerOp E F k v.toDistr) := by rw [h]
    _ = (v.toLp : 𝓢'(E, F)) := v.weight_laplacian_eq

variable (E F k s) in
/-- The map `toLp : WeightedSobolevSpace E F k s → Lp F 2 volume` is injective. -/
theorem injective_toLp :
    Function.Injective (toLp (E := E) (F := F) (k := k) (s := s)) := by
  intro u v huv
  refine ext' ?_ huv
  rw [← u.laplacianPowerOp_neg_japWeightOp_neg_toLp, huv,
    v.laplacianPowerOp_neg_japWeightOp_neg_toLp]

/-- Cast an element of `H^k_s` across equal order and weight parameters. -/
def copy (k' s' : ℝ) (u : WeightedSobolevSpace E F k s)
    (hk : k = k' := by grind) (hs : s = s' := by grind) :
    WeightedSobolevSpace E F k' s' where
  toDistr := u.toDistr
  toLp := u.toLp
  weight_laplacian_eq := by
    rw [← hk, ← hs]
    exact u.weight_laplacian_eq

@[simp]
theorem toDistr_copy (u : WeightedSobolevSpace E F k s) (hk : k = k') (hs : s = s') :
    (u.copy k' s' hk hs).toDistr = u.toDistr := by rfl

@[simp]
theorem toLp_copy (u : WeightedSobolevSpace E F k s) (hk : k = k') (hs : s = s') :
    (u.copy k' s' hk hs).toLp = u.toLp := by rfl

instance : Zero (WeightedSobolevSpace E F k s) where
  zero :=
    { toDistr := 0
      toLp := 0
      weight_laplacian_eq := by simp [Lp.toTemperedDistribution_zero] }

@[simp, norm_cast]
theorem toDistr_zero : (0 : WeightedSobolevSpace E F k s).toDistr = 0 := by rfl

@[simp]
theorem toLp_zero : (0 : WeightedSobolevSpace E F k s).toLp = 0 := by rfl

instance : Add (WeightedSobolevSpace E F k s) where
  add u v :=
    { toDistr := u.toDistr + v.toDistr
      toLp := u.toLp + v.toLp
      weight_laplacian_eq := by
        simp [map_add, u.weight_laplacian_eq, v.weight_laplacian_eq,
          Lp.toTemperedDistribution_add] }

@[simp, norm_cast]
theorem toDistr_add (u v : WeightedSobolevSpace E F k s) :
    (u + v).toDistr = u.toDistr + v.toDistr := by rfl

@[simp]
theorem toLp_add (u v : WeightedSobolevSpace E F k s) :
    (u + v).toLp = u.toLp + v.toLp := by rfl

instance : Sub (WeightedSobolevSpace E F k s) where
  sub u v :=
    { toDistr := u.toDistr - v.toDistr
      toLp := u.toLp - v.toLp
      weight_laplacian_eq := by
        simp [map_sub, u.weight_laplacian_eq, v.weight_laplacian_eq,
          Lp.toTemperedDistribution_sub] }

@[simp, norm_cast]
theorem toDistr_sub (u v : WeightedSobolevSpace E F k s) :
    (u - v).toDistr = u.toDistr - v.toDistr := by rfl

@[simp]
theorem toLp_sub (u v : WeightedSobolevSpace E F k s) :
    (u - v).toLp = u.toLp - v.toLp := by rfl

instance : Neg (WeightedSobolevSpace E F k s) where
  neg u :=
    { toDistr := -u.toDistr
      toLp := -u.toLp
      weight_laplacian_eq := by
        simp [map_neg, u.weight_laplacian_eq, Lp.toTemperedDistribution_neg] }

@[simp, norm_cast]
theorem toDistr_neg (u : WeightedSobolevSpace E F k s) : (-u).toDistr = -u.toDistr := by rfl

@[simp]
theorem toLp_neg (u : WeightedSobolevSpace E F k s) : (-u).toLp = -u.toLp := by rfl

instance {R : Type*} [SMul R ℂ] [SMul R 𝓢'(E, F)] [SMul R (Lp F 2 (volume (α := E)))]
    [IsScalarTower R ℂ 𝓢'(E, F)] [IsScalarTower R ℂ (Lp F 2 (volume (α := E)))] :
    SMul R (WeightedSobolevSpace E F k s) where
  smul c u :=
    { toDistr := c • u.toDistr
      toLp := c • u.toLp
      weight_laplacian_eq := by
        simp [← Lp.toTemperedDistributionCLM_apply, u.weight_laplacian_eq] }

@[simp, norm_cast]
theorem toDistr_smul {R : Type*} [SMul R ℂ] [SMul R 𝓢'(E, F)]
    [SMul R (Lp F 2 (volume (α := E)))] [IsScalarTower R ℂ 𝓢'(E, F)]
    [IsScalarTower R ℂ (Lp F 2 (volume (α := E)))]
    (c : R) (u : WeightedSobolevSpace E F k s) :
    (c • u).toDistr = c • u.toDistr := by rfl

@[simp]
theorem toLp_smul {R : Type*} [SMul R ℂ] [SMul R 𝓢'(E, F)]
    [SMul R (Lp F 2 (volume (α := E)))] [IsScalarTower R ℂ 𝓢'(E, F)]
    [IsScalarTower R ℂ (Lp F 2 (volume (α := E)))]
    (c : R) (u : WeightedSobolevSpace E F k s) :
    (c • u).toLp = c • u.toLp := by rfl

instance : AddCommGroup (WeightedSobolevSpace E F k s) :=
  fast_instance% (injective_toLp E F k s).addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

variable (E F k s) in
/-- Coercion to tempered distributions as an additive group homomorphism. -/
def coeAddMonoidHom : WeightedSobolevSpace E F k s →+ 𝓢'(E, F) where
  toFun u := u.toDistr
  map_zero' := by rfl
  map_add' _ _ := by rfl

@[simp]
theorem coeAddMonoidHom_apply (u : WeightedSobolevSpace E F k s) :
    coeAddMonoidHom E F k s u = u.toDistr := by rfl

theorem coeAddMonoidHom_injective : Function.Injective (coeAddMonoidHom E F k s) := by
  intro u v h
  exact ext (by simpa [coeAddMonoidHom_apply] using h)

instance : Module ℂ (WeightedSobolevSpace E F k s) :=
  fast_instance% (coeAddMonoidHom_injective (E := E) (F := F) (k := k) (s := s)).module ℂ
    (coeAddMonoidHom E F k s) (fun _ _ ↦ by simp [coeAddMonoidHom_apply])

variable (E F k s) in
/-- The linear map `u ↦ ⟨x⟩^s (1 - Δ)^{k/2} u` from `H^k_s(E; F)` to `L²(E; F)`. -/
def toLpₗ : WeightedSobolevSpace E F k s →ₗ[ℂ] Lp F 2 (volume : Measure E) where
  toFun := toLp
  map_add' _ _ := by rfl
  map_smul' _ _ := by simp

@[simp]
theorem toLpₗ_apply (u : WeightedSobolevSpace E F k s) : toLpₗ E F k s u = u.toLp := by rfl

variable (k s) in
/-- Construct an element of `H^k_s(E; F)` from its `L²` representative via
`v ↦ (1 - Δ)^{-k/2} ⟨x⟩^{-s} v`. -/
def ofLp (v : Lp F 2 (volume : Measure E)) : WeightedSobolevSpace E F k s where
  toDistr := laplacianPowerOp E F (-k) (japWeightOp E F (-s) (v : 𝓢'(E, F)))
  toLp := v
  weight_laplacian_eq := by
    rw [laplacianPowerOp_apply_laplacianPowerOp, add_neg_cancel, laplacianPowerOp_zero,
      ContinuousLinearMap.id_apply, japWeightOp_apply_japWeightOp, add_neg_cancel,
      japWeightOp_zero, ContinuousLinearMap.id_apply]

@[simp]
theorem toLp_ofLp (v : Lp F 2 (volume : Measure E)) : (ofLp k s v).toLp = v := by rfl

@[simp]
theorem toDistr_ofLp (v : Lp F 2 (volume : Measure E)) :
    (ofLp k s v).toDistr =
      laplacianPowerOp E F (-k) (japWeightOp E F (-s) (v : 𝓢'(E, F))) := by rfl

@[simp]
theorem ofLp_toLp (u : WeightedSobolevSpace E F k s) : ofLp k s u.toLp = u :=
  injective_toLp E F k s (toLp_ofLp u.toLp)

instance : NormedAddCommGroup (WeightedSobolevSpace E F k s) :=
  fast_instance% NormedAddCommGroup.induced (WeightedSobolevSpace E F k s)
    (Lp F 2 (volume : Measure E)) (toLpₗ E F k s)
    (fun _ _ h ↦ injective_toLp E F k s (by simpa [toLpₗ_apply] using h))

@[simp]
theorem norm_toLp_eq (u : WeightedSobolevSpace E F k s) : ‖u.toLp‖ = ‖u‖ := by rfl

instance : NormedSpace ℂ (WeightedSobolevSpace E F k s) where
  norm_smul_le c u := by simp [← norm_toLp_eq, ← norm_smul]

variable (E F k s) in
/-- Canonical linear isometry equivalence `H^k_s(E; F) ≃ₗᵢ[ℂ] L²(E; F)`. -/
def toLpₗᵢ : WeightedSobolevSpace E F k s ≃ₗᵢ[ℂ] Lp F 2 (volume : Measure E) where
  __ := toLpₗ E F k s
  invFun := ofLp k s
  left_inv u := by simp [toLpₗ_apply]
  right_inv v := by simp [toLpₗ_apply]
  norm_map' u := by simp [toLpₗ_apply]

@[simp]
theorem toLpₗᵢ_apply (u : WeightedSobolevSpace E F k s) : toLpₗᵢ E F k s u = u.toLp := by rfl

@[simp]
theorem toLpₗᵢ_symm_apply (v : Lp F 2 (volume : Measure E)) :
    (toLpₗᵢ E F k s).symm v = ofLp k s v := by rfl

instance : CompleteSpace (WeightedSobolevSpace E F k s) :=
  (toLpₗᵢ E F k s).toIsometryEquiv.completeSpace

instance : InnerProductSpace ℂ (WeightedSobolevSpace E F k s) where
  inner u v := inner ℂ u.toLp v.toLp
  norm_sq_eq_re_inner u := by rw [← norm_toLp_eq]; exact norm_sq_eq_re_inner u.toLp
  conj_inner_symm u v := by simp
  add_left u v w := by simp [inner_add_left]
  smul_left u v c := by simp [toLp_smul, inner_smul_left]

/-- The inner product on `H^k_s` is the `L²` inner product of `toLp`. -/
theorem inner_eq_inner_toLp (u v : WeightedSobolevSpace E F k s) :
    inner ℂ u v = inner ℂ u.toLp v.toLp := by rfl

variable (E F) in
/-- Canonical isometric identification `H^0_0(E; F) ≃ₗᵢ[ℂ] L²(E; F)`. -/
def equivLpZero : WeightedSobolevSpace E F 0 0 ≃ₗᵢ[ℂ] Lp F 2 (volume : Measure E) :=
  toLpₗᵢ E F 0 0

@[simp]
theorem equivLpZero_apply (u : WeightedSobolevSpace E F 0 0) :
    equivLpZero E F u = u.toLp := by rfl

@[simp]
theorem toDistr_equivLpZero_symm (v : Lp F 2 (volume : Measure E)) :
    ((equivLpZero E F).symm v).toDistr = (v : 𝓢'(E, F)) := by simp [equivLpZero]

@[simp]
theorem toLp_toDistr_zero_zero (u : WeightedSobolevSpace E F 0 0) :
    (u.toLp : 𝓢'(E, F)) = u.toDistr := by simpa using u.weight_laplacian_eq.symm

end WeightedSobolevSpace

/-- Bundle an unbundled `MemWeightedSobolev k s u` proof into `WeightedSobolevSpace E F k s`. -/
def MemWeightedSobolev.toWeightedSobolevSpace {k s : ℝ} {u : 𝓢'(E, F)}
    (hu : MemWeightedSobolev k s u) : WeightedSobolevSpace E F k s where
  toDistr := u
  toLp := hu.choose
  weight_laplacian_eq := hu.choose_spec

@[simp]
theorem MemWeightedSobolev.toWeightedSobolevSpace_toDistr {k s : ℝ} {u : 𝓢'(E, F)}
    (hu : MemWeightedSobolev k s u) : hu.toWeightedSobolevSpace.toDistr = u := by rfl

theorem MemWeightedSobolev.toWeightedSobolevSpace_injective {k s : ℝ} {u v : 𝓢'(E, F)}
    (hu : MemWeightedSobolev k s u) (hv : MemWeightedSobolev k s v)
    (h : hu.toWeightedSobolevSpace = hv.toWeightedSobolevSpace) : u = v := by
  rw [← hu.toWeightedSobolevSpace_toDistr, ← hv.toWeightedSobolevSpace_toDistr, h]

/-! ### Equivalence with Mathlib's `BesselPotentialSpace` at weight `0` -/

private def besselRatioFwd (k : ℝ) (ξ : E) : ℂ :=
  (((1 + ‖ξ‖ ^ 2) ^ (k / 2) * (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (-k / 2) : ℝ) : ℂ)

private def besselRatioBwd (k : ℝ) (ξ : E) : ℂ :=
  (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (k / 2) * (1 + ‖ξ‖ ^ 2) ^ (-k / 2) : ℝ) : ℂ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hasTemperateGrowth_besselRatioBwd (k : ℝ) :
    (besselRatioBwd (E := E) k).HasTemperateGrowth := by
  have h1 : (fun ξ : E ↦ (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (k / 2) : ℝ) : ℂ)).HasTemperateGrowth :=
    hasTemperateGrowth_laplacianPowerSymbol k
  have h2 : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-k / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
    have := hasTemperateGrowth_japWeightSymbol (E := E) (-k)
    simpa [neg_div] using this
  have hmul : besselRatioBwd (E := E) k =
      (fun ξ : E ↦ (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (k / 2) : ℝ) : ℂ)) *
        (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-k / 2) : ℝ) : ℂ)) := by
    ext ξ
    simp [besselRatioBwd]
  rw [hmul]
  exact h1.mul h2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem besselRatioFwd_eq_besselRatioBwd_neg (k : ℝ) :
    besselRatioFwd (E := E) k = besselRatioBwd (E := E) (-k) := by
  ext ξ
  simp only [besselRatioFwd, besselRatioBwd, neg_neg, mul_comm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hasTemperateGrowth_besselRatioFwd (k : ℝ) :
    (besselRatioFwd (E := E) k).HasTemperateGrowth := by
  rw [besselRatioFwd_eq_besselRatioBwd_neg]
  exact hasTemperateGrowth_besselRatioBwd (-k)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_besselRatioBwd_le (k : ℝ) (ξ : E) :
    ‖besselRatioBwd k ξ‖ ≤ (2 * π) ^ |k| := by
  have h2pi : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
  have hpos1 : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  have hpeetre := TauCeti.one_add_norm_smul_sq_rpow_le h2pi k ξ
  rw [norm_two_pi_smul_sq] at hpeetre
  rw [besselRatioBwd, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (k / 2) * (1 + ‖ξ‖ ^ 2) ^ (-k / 2)
      ≤ ((2 * π) ^ |k| * (1 + ‖ξ‖ ^ 2) ^ (k / 2)) * (1 + ‖ξ‖ ^ 2) ^ (-k / 2) := by
        exact mul_le_mul_of_nonneg_right hpeetre (by positivity)
    _ = (2 * π) ^ |k| * ((1 + ‖ξ‖ ^ 2) ^ (k / 2) * (1 + ‖ξ‖ ^ 2) ^ (-k / 2)) := by ring
    _ = (2 * π) ^ |k| := by
        rw [← Real.rpow_add hpos1, neg_div, add_neg_cancel, Real.rpow_zero, mul_one]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_besselRatioFwd_le (k : ℝ) (ξ : E) :
    ‖besselRatioFwd k ξ‖ ≤ (2 * π) ^ |k| := by
  rw [besselRatioFwd_eq_besselRatioBwd_neg]
  simpa [abs_neg] using norm_besselRatioBwd_le (-k) ξ

private theorem memLp_besselRatioBwd (k : ℝ) :
    MemLp (besselRatioBwd (E := E) k) ∞ (volume : Measure E) :=
  memLp_top_of_bound (hasTemperateGrowth_besselRatioBwd k).1.continuous.aestronglyMeasurable
    ((2 * π) ^ |k|) (.of_forall (norm_besselRatioBwd_le k))

private theorem memLp_besselRatioFwd (k : ℝ) :
    MemLp (besselRatioFwd (E := E) k) ∞ (volume : Measure E) :=
  memLp_top_of_bound (hasTemperateGrowth_besselRatioFwd k).1.continuous.aestronglyMeasurable
    ((2 * π) ^ |k|) (.of_forall (norm_besselRatioFwd_le k))

omit [CompleteSpace F] in
private theorem besselPotential_eq_ratioFwd_comp_laplacianPowerOp (k : ℝ) (u : 𝓢'(E, F)) :
    besselPotential E F k u =
      TemperedDistribution.fourierMultiplierCLM F (besselRatioFwd k)
        (laplacianPowerOp E F k u) := by
  rw [laplacianPowerOp_def, besselPotential,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (hasTemperateGrowth_laplacianPowerSymbol k) (hasTemperateGrowth_besselRatioFwd k)]
  congr 2
  ext ξ
  have hpos : (0 : ℝ) < 1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2 := by positivity
  simp only [Pi.mul_apply, besselRatioFwd, ← Complex.ofReal_mul]
  congr 1
  calc (1 + ‖ξ‖ ^ 2) ^ (k / 2)
      = (1 + ‖ξ‖ ^ 2) ^ (k / 2) *
          ((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (k / 2) * (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (-k / 2)) := by
        rw [← Real.rpow_add hpos, neg_div, add_neg_cancel, Real.rpow_zero, mul_one]
    _ = (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (k / 2) *
          ((1 + ‖ξ‖ ^ 2) ^ (k / 2) * (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (-k / 2)) := by ring

omit [CompleteSpace F] in
private theorem laplacianPowerOp_eq_ratioBwd_comp_besselPotential (k : ℝ) (u : 𝓢'(E, F)) :
    laplacianPowerOp E F k u =
      TemperedDistribution.fourierMultiplierCLM F (besselRatioBwd k)
        (besselPotential E F k u) := by
  rw [laplacianPowerOp_def, besselPotential,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (by fun_prop) (hasTemperateGrowth_besselRatioBwd k)]
  congr 2
  ext ξ
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  simp only [Pi.mul_apply, besselRatioBwd, ← Complex.ofReal_mul]
  congr 1
  calc (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (k / 2)
      = (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (k / 2) *
          ((1 + ‖ξ‖ ^ 2) ^ (k / 2) * (1 + ‖ξ‖ ^ 2) ^ (-k / 2)) := by
        rw [← Real.rpow_add hpos, neg_div, add_neg_cancel, Real.rpow_zero, mul_one]
    _ = (1 + ‖ξ‖ ^ 2) ^ (k / 2) *
          ((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (k / 2) * (1 + ‖ξ‖ ^ 2) ^ (-k / 2)) := by ring

private theorem norm_toLp_top_le {f : E → ℂ} (hf : MemLp f ∞ (volume : Measure E))
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, ‖f x‖ ≤ C) :
    ‖hf.toLp f‖ ≤ C :=
  Lp.norm_top_le_of_ae_bound hC (hf.coeFn_toLp.mono fun x hx ↦ hx ▸ hbound x)

private def equivBesselPotentialFwd (k : ℝ) :
    WeightedSobolevSpace E F k 0 →L[ℂ] H^{k}(E, F) :=
  LinearMap.mkContinuous
    { toFun u :=
        { toDistr := u.toDistr
          toLp := Lp.fourierMultiplierCLM F ((memLp_besselRatioFwd k).toLp _) u.toLp
          bessel_toDistr_eq_toLp := by
            rw [besselPotential_eq_ratioFwd_comp_laplacianPowerOp]
            have hu : laplacianPowerOp E F k u.toDistr = (u.toLp : 𝓢'(E, F)) := by
              simpa using u.weight_laplacian_eq
            rw [hu, Lp.fourierMultiplierCLM_toTemperedDistribution_eq u.toLp
              (hasTemperateGrowth_besselRatioFwd k) (memLp_besselRatioFwd k)] }
      map_add' _ _ := BesselPotentialSpace.ext (by simp)
      map_smul' _ _ := BesselPotentialSpace.ext (by simp) }
    ((2 * π) ^ |k|) fun u ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← BesselPotentialSpace.norm_toLp_eq, ← WeightedSobolevSpace.norm_toLp_eq]
      refine (Lp.norm_fourierMultiplierCLM_apply_le _ _).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact norm_toLp_top_le (memLp_besselRatioFwd k) (by positivity) (norm_besselRatioFwd_le k)

private def equivBesselPotentialBwd (k : ℝ) :
    H^{k}(E, F) →L[ℂ] WeightedSobolevSpace E F k 0 :=
  LinearMap.mkContinuous
    { toFun w :=
        { toDistr := w.toDistr
          toLp := Lp.fourierMultiplierCLM F ((memLp_besselRatioBwd k).toLp _) w.toLp
          weight_laplacian_eq := by
            rw [japWeightOp_zero, ContinuousLinearMap.id_apply,
              laplacianPowerOp_eq_ratioBwd_comp_besselPotential, w.bessel_toDistr_eq_toLp,
              Lp.fourierMultiplierCLM_toTemperedDistribution_eq w.toLp
                (hasTemperateGrowth_besselRatioBwd k) (memLp_besselRatioBwd k)] }
      map_add' _ _ := WeightedSobolevSpace.ext (by simp)
      map_smul' _ _ := WeightedSobolevSpace.ext (by simp) }
    ((2 * π) ^ |k|) fun w ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← WeightedSobolevSpace.norm_toLp_eq, ← BesselPotentialSpace.norm_toLp_eq]
      refine (Lp.norm_fourierMultiplierCLM_apply_le _ _).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact norm_toLp_top_le (memLp_besselRatioBwd k) (by positivity) (norm_besselRatioBwd_le k)

variable (E F) in
/-- Continuous linear equivalence `H^k_0(E; F) ≃L[ℂ] H^k(E, F)` between the zero-weight space
`WeightedSobolevSpace E F k 0` and Mathlib's `BesselPotentialSpace`. Both directions preserve the
underlying tempered distribution. -/
def equivBesselPotential (k : ℝ) :
    WeightedSobolevSpace E F k 0 ≃L[ℂ] H^{k}(E, F) :=
  ContinuousLinearEquiv.equivOfInverse
    (equivBesselPotentialFwd k) (equivBesselPotentialBwd k)
    (fun _ ↦ WeightedSobolevSpace.ext rfl)
    (fun _ ↦ BesselPotentialSpace.ext rfl)

@[simp]
theorem toDistr_equivBesselPotential (k : ℝ) (u : WeightedSobolevSpace E F k 0) :
    (equivBesselPotential E F k u).toDistr = u.toDistr := by rfl

@[simp]
theorem toDistr_equivBesselPotential_symm (k : ℝ) (w : H^{k}(E, F)) :
    ((equivBesselPotential E F k).symm w).toDistr = w.toDistr := by rfl

/-- Operator norm bound for `equivBesselPotential`: at most `(2π)^|k|`. -/
theorem norm_equivBesselPotential_le (k : ℝ) :
    ‖(equivBesselPotential E F k : WeightedSobolevSpace E F k 0 →L[ℂ] H^{k}(E, F))‖ ≤
      (2 * π) ^ |k| := by
  change ‖equivBesselPotentialFwd (E := E) (F := F) k‖ ≤ (2 * π) ^ |k|
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Operator norm bound for `(equivBesselPotential).symm`: at most `(2π)^|k|`. -/
theorem norm_equivBesselPotential_symm_le (k : ℝ) :
    ‖((equivBesselPotential E F k).symm : H^{k}(E, F) →L[ℂ] WeightedSobolevSpace E F k 0)‖ ≤
      (2 * π) ^ |k| := by
  change ‖equivBesselPotentialBwd (E := E) (F := F) k‖ ≤ (2 * π) ^ |k|
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- At weight `0`, `MemWeightedSobolev k 0 u` is equivalent to Mathlib's `MemSobolev k 2 u`. -/
theorem memWeightedSobolev_zero_iff_memSobolev (k : ℝ) (u : 𝓢'(E, F)) :
    MemWeightedSobolev k 0 u ↔ u.MemSobolev k 2 := by
  constructor
  · intro hu
    simpa using (equivBesselPotential E F k hu.toWeightedSobolevSpace).memSobolev_toDistr
  · intro hu
    simpa using
      ((equivBesselPotential E F k).symm hu.toBesselPotentialSpace).memWeightedSobolev_toDistr

/-! ### Continuous weight-lowering and order-lowering inclusions -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_japWeightDiff_le {s₁ s₂ : ℝ} (h : s₂ ≤ s₁) (x : E) :
    ‖(((1 + ‖x‖ ^ 2) ^ ((s₂ - s₁) / 2) : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖x‖])
    (div_nonpos_of_nonpos_of_nonneg (by linarith) zero_le_two)

private theorem memLp_japWeightDiff {s₁ s₂ : ℝ} (h : s₂ ≤ s₁) :
    MemLp (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ ((s₂ - s₁) / 2) : ℝ) : ℂ)) ∞ (volume : Measure E) :=
  memLp_top_of_bound
    (hasTemperateGrowth_japWeightSymbol (s₂ - s₁)).1.continuous.aestronglyMeasurable
    1 (.of_forall (norm_japWeightDiff_le h))

/-- Weight-lowering continuous inclusion `H^k_{s₁}(E; F) →L[ℂ] H^k_{s₂}(E; F)` for `s₂ ≤ s₁`.
It preserves the underlying tempered distribution and has operator norm at most `1`. -/
def weightInclusion {k s₁ s₂ : ℝ} (h : s₂ ≤ s₁) :
    WeightedSobolevSpace E F k s₁ →L[ℂ] WeightedSobolevSpace E F k s₂ :=
  LinearMap.mkContinuous
    { toFun u :=
        { toDistr := u.toDistr
          toLp := ((memLp_japWeightDiff h).toLp _ : Lp ℂ ∞ (volume : Measure E)) • u.toLp
          weight_laplacian_eq := by
            have hs : s₂ = (s₂ - s₁) + s₁ := by ring
            conv_lhs => rw [hs, ← japWeightOp_apply_japWeightOp]
            rw [u.weight_laplacian_eq, japWeightOp_def,
              Lp.toTemperedDistribution_smul_eq (hasTemperateGrowth_japWeightSymbol (s₂ - s₁))
                (memLp_japWeightDiff h) u.toLp] }
      map_add' _ _ := WeightedSobolevSpace.ext (by simp)
      map_smul' _ _ := WeightedSobolevSpace.ext (by simp) }
    1 fun u ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      rw [← WeightedSobolevSpace.norm_toLp_eq, ← WeightedSobolevSpace.norm_toLp_eq]
      refine (Lp.norm_smul_le _ _).trans ?_
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      exact norm_toLp_top_le (memLp_japWeightDiff h) zero_le_one (norm_japWeightDiff_le h)

@[simp]
theorem toDistr_weightInclusion {k s₁ s₂ : ℝ} (h : s₂ ≤ s₁)
    (u : WeightedSobolevSpace E F k s₁) :
    (weightInclusion h u).toDistr = u.toDistr := by rfl

/-- Pointwise formula for `(weightInclusion h u).toLp`. -/
theorem toLp_weightInclusion_ae_eq {k s₁ s₂ : ℝ} (h : s₂ ≤ s₁)
    (u : WeightedSobolevSpace E F k s₁) :
    (weightInclusion h u).toLp =ᵐ[volume]
      fun x ↦ (((1 + ‖x‖ ^ 2) ^ ((s₂ - s₁) / 2) : ℝ) : ℂ) • u.toLp x := by
  have htoLp : (weightInclusion h u).toLp =
      ((memLp_japWeightDiff h).toLp _ : Lp ℂ ∞ (volume : Measure E)) • u.toLp := rfl
  rw [htoLp]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) ((memLp_japWeightDiff h).toLp _) u.toLp,
    (memLp_japWeightDiff h).coeFn_toLp] with x hx hmx
  rw [hx, Pi.smul_apply', hmx]

/-- The weight-lowering inclusion has operator norm at most `1`. -/
theorem norm_weightInclusion_le {k s₁ s₂ : ℝ} (h : s₂ ≤ s₁) :
    ‖(weightInclusion (E := E) (F := F) (k := k) h)‖ ≤ 1 := by
  unfold weightInclusion; exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The weight-lowering inclusion does not increase norms. -/
theorem norm_weightInclusion_apply_le {k s₁ s₂ : ℝ} (h : s₂ ≤ s₁)
    (u : WeightedSobolevSpace E F k s₁) :
    ‖weightInclusion h u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using (weightInclusion h).le_of_opNorm_le (norm_weightInclusion_le h) u

@[simp]
theorem weightInclusion_self {k s : ℝ} (u : WeightedSobolevSpace E F k s) :
    weightInclusion (le_refl s) u = u :=
  WeightedSobolevSpace.ext (by simp)

@[simp]
theorem weightInclusion_comp {k s₁ s₂ s₃ : ℝ} (h₁ : s₂ ≤ s₁) (h₂ : s₃ ≤ s₂)
    (u : WeightedSobolevSpace E F k s₁) :
    weightInclusion h₂ (weightInclusion h₁ u) = weightInclusion (h₂.trans h₁) u :=
  WeightedSobolevSpace.ext (by simp)

/-- Unbundled monotonicity in the polynomial weight `s`. -/
theorem MemWeightedSobolev.mono_weight {k s₁ s₂ : ℝ} (h : s₂ ≤ s₁) {u : 𝓢'(E, F)}
    (hu : MemWeightedSobolev k s₁ u) : MemWeightedSobolev k s₂ u := by
  simpa using (weightInclusion h hu.toWeightedSobolevSpace).memWeightedSobolev_toDistr

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_laplacianDiff_le {k₁ k₂ : ℝ} (h : k₂ ≤ k₁) (ξ : E) :
    ‖(((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ ((k₂ - k₁) / 2) : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 : (1 : ℝ) ≤ 1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2 := by
    have : 0 ≤ (2 * π) ^ 2 * ‖ξ‖ ^ 2 := by positivity
    linarith
  exact Real.rpow_le_one_of_one_le_of_nonpos h1
    (div_nonpos_of_nonpos_of_nonneg (by linarith) zero_le_two)

private theorem memLp_laplacianDiff {k₁ k₂ : ℝ} (h : k₂ ≤ k₁) :
    MemLp (fun ξ : E ↦ (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ ((k₂ - k₁) / 2) : ℝ) : ℂ)) ∞
      (volume : Measure E) :=
  memLp_top_of_bound
    (hasTemperateGrowth_laplacianPowerSymbol (k₂ - k₁)).1.continuous.aestronglyMeasurable
    1 (.of_forall (norm_laplacianDiff_le h))

/-- Order-lowering continuous inclusion `H^{k₁}_0(E; F) →L[ℂ] H^{k₂}_0(E; F)` at weight `0` for
`k₂ ≤ k₁`. It preserves the underlying tempered distribution and has operator norm at most `1`. -/
def orderInclusionZero {k₁ k₂ : ℝ} (h : k₂ ≤ k₁) :
    WeightedSobolevSpace E F k₁ 0 →L[ℂ] WeightedSobolevSpace E F k₂ 0 :=
  LinearMap.mkContinuous
    { toFun u :=
        { toDistr := u.toDistr
          toLp := Lp.fourierMultiplierCLM F ((memLp_laplacianDiff h).toLp _) u.toLp
          weight_laplacian_eq := by
            rw [japWeightOp_zero, ContinuousLinearMap.id_apply]
            have hk : k₂ = (k₂ - k₁) + k₁ := by ring
            conv_lhs => rw [hk, ← laplacianPowerOp_apply_laplacianPowerOp]
            have hu : laplacianPowerOp E F k₁ u.toDistr = (u.toLp : 𝓢'(E, F)) := by
              simpa using u.weight_laplacian_eq
            rw [hu, laplacianPowerOp_def,
              Lp.fourierMultiplierCLM_toTemperedDistribution_eq u.toLp
                (hasTemperateGrowth_laplacianPowerSymbol (k₂ - k₁)) (memLp_laplacianDiff h)] }
      map_add' _ _ := WeightedSobolevSpace.ext (by simp)
      map_smul' _ _ := WeightedSobolevSpace.ext (by simp) }
    1 fun u ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      rw [← WeightedSobolevSpace.norm_toLp_eq, ← WeightedSobolevSpace.norm_toLp_eq]
      refine (Lp.norm_fourierMultiplierCLM_apply_le _ _).trans ?_
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      exact norm_toLp_top_le (memLp_laplacianDiff h) zero_le_one (norm_laplacianDiff_le h)

@[simp]
theorem toDistr_orderInclusionZero {k₁ k₂ : ℝ} (h : k₂ ≤ k₁)
    (u : WeightedSobolevSpace E F k₁ 0) :
    (orderInclusionZero h u).toDistr = u.toDistr := by rfl

/-- The order-lowering inclusion at weight `0` has operator norm at most `1`. -/
theorem norm_orderInclusionZero_le {k₁ k₂ : ℝ} (h : k₂ ≤ k₁) :
    ‖(orderInclusionZero (E := E) (F := F) h)‖ ≤ 1 := by
  unfold orderInclusionZero; exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The order-lowering inclusion at weight `0` does not increase norms. -/
theorem norm_orderInclusionZero_apply_le {k₁ k₂ : ℝ} (h : k₂ ≤ k₁)
    (u : WeightedSobolevSpace E F k₁ 0) :
    ‖orderInclusionZero h u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using
    (orderInclusionZero h).le_of_opNorm_le (norm_orderInclusionZero_le h) u

@[simp]
theorem orderInclusionZero_self {k : ℝ} (u : WeightedSobolevSpace E F k 0) :
    orderInclusionZero (le_refl k) u = u :=
  WeightedSobolevSpace.ext (by simp)

@[simp]
theorem orderInclusionZero_comp {k₁ k₂ k₃ : ℝ} (h₁ : k₂ ≤ k₁) (h₂ : k₃ ≤ k₂)
    (u : WeightedSobolevSpace E F k₁ 0) :
    orderInclusionZero h₂ (orderInclusionZero h₁ u) = orderInclusionZero (h₂.trans h₁) u :=
  WeightedSobolevSpace.ext (by simp)

/-- Unbundled monotonicity in the regularity order `k` at weight `0`. -/
theorem MemWeightedSobolev.mono_order_zero {k₁ k₂ : ℝ} (h : k₂ ≤ k₁) {u : 𝓢'(E, F)}
    (hu : MemWeightedSobolev k₁ 0 u) : MemWeightedSobolev k₂ 0 u := by
  simpa using (orderInclusionZero h hu.toWeightedSobolevSpace).memWeightedSobolev_toDistr

/-! ### Canonical duality pairings at order `0` and at weight `0` -/

section Duality

variable {G K : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [CompleteSpace K]

/-- Canonical bilinear duality pairing between `H^0_s(E; F)` and `H^0_{-s}(E; G)` induced by a
continuous bilinear map `B : F →L[ℂ] G →L[ℂ] K`:
`⟨u, v⟩ = ∫ B ((⟨·⟩^s u) x) ((⟨·⟩^{-s} v) x) dx`, extending `∫ B (φ x) (ψ x) dx`. -/
def weightedL2Pairing (B : F →L[ℂ] G →L[ℂ] K) (s : ℝ) :
    WeightedSobolevSpace E F 0 s →L[ℂ] WeightedSobolevSpace E G 0 (-s) →L[ℂ] K :=
  (B.lpPairing (volume : Measure E) 2 2).bilinearComp
    (WeightedSobolevSpace.toLpₗᵢ E F 0 s).toLinearIsometry.toContinuousLinearMap
    (WeightedSobolevSpace.toLpₗᵢ E G 0 (-s)).toLinearIsometry.toContinuousLinearMap

/-- Integral formula for `weightedL2Pairing`. -/
theorem weightedL2Pairing_apply (B : F →L[ℂ] G →L[ℂ] K) (s : ℝ)
    (u : WeightedSobolevSpace E F 0 s) (v : WeightedSobolevSpace E G 0 (-s)) :
    weightedL2Pairing B s u v = ∫ x, B (u.toLp x) (v.toLp x) := by
  simp [weightedL2Pairing, ContinuousLinearMap.lpPairing_eq_integral]

/-- Cauchy–Schwarz bound for `weightedL2Pairing`. -/
theorem norm_weightedL2Pairing_le (B : F →L[ℂ] G →L[ℂ] K) (s : ℝ)
    (u : WeightedSobolevSpace E F 0 s) (v : WeightedSobolevSpace E G 0 (-s)) :
    ‖weightedL2Pairing B s u v‖ ≤ ‖B‖ * ‖u‖ * ‖v‖ := by
  rw [weightedL2Pairing_apply, ← WeightedSobolevSpace.norm_toLp_eq u,
    ← WeightedSobolevSpace.norm_toLp_eq v]
  calc ‖∫ x, B (u.toLp x) (v.toLp x)‖
      ≤ ∫ x, ‖B (u.toLp x) (v.toLp x)‖ := norm_integral_le_integral_norm _
    _ = ‖B.holder 1 u.toLp v.toLp‖ := by
        rw [L1.norm_eq_integral_norm]
        exact integral_congr_ae
          ((B.coeFn_holder (r := 1) u.toLp v.toLp).mono fun x hx ↦ by simp only [hx])
    _ ≤ ‖B‖ * ‖u.toLp‖ * ‖v.toLp‖ := B.norm_holder_apply_apply_le _ _

/-- Canonical sesquilinear pairing between `H^0_s(E; F)` and `H^0_{-s}(E; F)`:
`⟨u, v⟩ = ∫ ⟪(⟨·⟩^s u) x, (⟨·⟩^{-s} v) x⟫_ℂ dx`, extending the `L²` inner product. -/
def weightedL2SesqPairing (s : ℝ) (u : WeightedSobolevSpace E F 0 s)
    (v : WeightedSobolevSpace E F 0 (-s)) : ℂ :=
  inner ℂ u.toLp v.toLp

/-- Definitional formula for `weightedL2SesqPairing`. -/
theorem weightedL2SesqPairing_def (s : ℝ) (u : WeightedSobolevSpace E F 0 s)
    (v : WeightedSobolevSpace E F 0 (-s)) :
    weightedL2SesqPairing s u v = inner ℂ u.toLp v.toLp := by rfl

/-- Cauchy–Schwarz inequality for `weightedL2SesqPairing`. -/
theorem norm_weightedL2SesqPairing_le (s : ℝ) (u : WeightedSobolevSpace E F 0 s)
    (v : WeightedSobolevSpace E F 0 (-s)) :
    ‖weightedL2SesqPairing s u v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [weightedL2SesqPairing_def, ← WeightedSobolevSpace.norm_toLp_eq u,
    ← WeightedSobolevSpace.norm_toLp_eq v]
  exact norm_inner_le_norm u.toLp v.toLp

/-- Canonical bilinear duality pairing between `H^k_0(E; F)` and `H^{-k}_0(E; G)` induced by a
continuous bilinear map `B : F →L[ℂ] G →L[ℂ] K`:
`⟨u, v⟩ = ∫ B (((1 - Δ)^{k/2} u) x) (((1 - Δ)^{-k/2} v) x) dx`. -/
def zeroWeightPairing (B : F →L[ℂ] G →L[ℂ] K) (k : ℝ) :
    WeightedSobolevSpace E F k 0 →L[ℂ] WeightedSobolevSpace E G (-k) 0 →L[ℂ] K :=
  (B.lpPairing (volume : Measure E) 2 2).bilinearComp
    (WeightedSobolevSpace.toLpₗᵢ E F k 0).toLinearIsometry.toContinuousLinearMap
    (WeightedSobolevSpace.toLpₗᵢ E G (-k) 0).toLinearIsometry.toContinuousLinearMap

/-- Integral formula for `zeroWeightPairing`. -/
@[simp]
theorem zeroWeightPairing_apply (B : F →L[ℂ] G →L[ℂ] K) (k : ℝ)
    (u : WeightedSobolevSpace E F k 0) (v : WeightedSobolevSpace E G (-k) 0) :
    zeroWeightPairing B k u v = ∫ x, B (u.toLp x) (v.toLp x) := by
  simp [zeroWeightPairing, ContinuousLinearMap.lpPairing_eq_integral]

/-- Cauchy–Schwarz bound for `zeroWeightPairing`. -/
theorem norm_zeroWeightPairing_le (B : F →L[ℂ] G →L[ℂ] K) (k : ℝ)
    (u : WeightedSobolevSpace E F k 0) (v : WeightedSobolevSpace E G (-k) 0) :
    ‖zeroWeightPairing B k u v‖ ≤ ‖B‖ * ‖u‖ * ‖v‖ := by
  rw [zeroWeightPairing_apply, ← WeightedSobolevSpace.norm_toLp_eq u,
    ← WeightedSobolevSpace.norm_toLp_eq v]
  calc ‖∫ x, B (u.toLp x) (v.toLp x)‖
      ≤ ∫ x, ‖B (u.toLp x) (v.toLp x)‖ := norm_integral_le_integral_norm _
    _ = ‖B.holder 1 u.toLp v.toLp‖ := by
        rw [L1.norm_eq_integral_norm]
        exact integral_congr_ae
          ((B.coeFn_holder (r := 1) u.toLp v.toLp).mono fun x hx ↦ by simp only [hx])
    _ ≤ ‖B‖ * ‖u.toLp‖ * ‖v.toLp‖ := B.norm_holder_apply_apply_le _ _

/-- Under `equivBesselPotential`, `zeroWeightPairing` coincides with `besselPotentialPairing`. -/
theorem zeroWeightPairing_eq_besselPotentialPairing (B : F →L[ℂ] G →L[ℂ] K) (k : ℝ)
    (u : WeightedSobolevSpace E F k 0) (v : WeightedSobolevSpace E G (-k) 0) :
    zeroWeightPairing B k u v =
      B.besselPotentialPairing k 2 2
        (equivBesselPotential E F k u) (equivBesselPotential E G (-k) v) := by
  let T : H^{k}(E, F) →L[ℂ] H^{-k}(E, G) →L[ℂ] K :=
    (zeroWeightPairing B k).bilinearComp
      ((equivBesselPotential E F k).symm : H^{k}(E, F) →L[ℂ] WeightedSobolevSpace E F k 0)
      ((equivBesselPotential E G (-k)).symm : H^{-k}(E, G) →L[ℂ] WeightedSobolevSpace E G (-k) 0)
  have hT : T = B.besselPotentialPairing k 2 2 := by
    refine ContinuousLinearMap.eq_besselPotentialPairing_of_forall
      ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top B k fun φ ψ ↦ ?_
    simp only [T, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearEquiv.coe_coe,
      zeroWeightPairing_apply]
    set uφ := (equivBesselPotential E F k).symm (SchwartzMap.toBesselPotentialSpaceCLM k 2 φ)
    set vψ := (equivBesselPotential E G (-k)).symm (SchwartzMap.toBesselPotentialSpaceCLM (-k) 2 ψ)
    have hφ : uφ.toLp =
        (SchwartzMap.fourierMultiplierCLM F
          (fun ξ : E ↦ (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (k / 2) : ℝ) : ℂ)) φ).toLp 2 := by
      refine LinearMap.ker_eq_bot.mp MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot ?_
      simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
      rw [← uφ.weight_laplacian_eq, japWeightOp_zero, ContinuousLinearMap.id_apply]
      have hd : uφ.toDistr = (φ : 𝓢'(E, F)) := by
        simp [uφ]
      rw [hd, laplacianPowerOp_def,
        TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq
          (hasTemperateGrowth_laplacianPowerSymbol k),
        Lp.toTemperedDistribution_toLp_eq]
    have hψ : vψ.toLp =
        (SchwartzMap.fourierMultiplierCLM G
          (fun ξ : E ↦ (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (-k / 2) : ℝ) : ℂ)) ψ).toLp 2 := by
      refine LinearMap.ker_eq_bot.mp MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot ?_
      simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
      rw [← vψ.weight_laplacian_eq, japWeightOp_zero, ContinuousLinearMap.id_apply]
      have hd : vψ.toDistr = (ψ : 𝓢'(E, G)) := by
        simp [vψ]
      rw [hd, laplacianPowerOp_def,
        TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq
          (hasTemperateGrowth_laplacianPowerSymbol (-k)),
        Lp.toTemperedDistribution_toLp_eq]
    calc ∫ x, B (uφ.toLp x) (vψ.toLp x)
        = ∫ x, B (SchwartzMap.fourierMultiplierCLM F
            (fun ξ : E ↦ (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (k / 2) : ℝ) : ℂ)) φ x)
          (SchwartzMap.fourierMultiplierCLM G
            (fun ξ : E ↦ (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (-k / 2) : ℝ) : ℂ)) ψ x) := by
          rw [hφ, hψ]
          refine integral_congr_ae ?_
          filter_upwards
            [SchwartzMap.coeFn_toLp (SchwartzMap.fourierMultiplierCLM F
              (fun ξ : E ↦ (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (k / 2) : ℝ) : ℂ)) φ) 2 volume,
             SchwartzMap.coeFn_toLp (SchwartzMap.fourierMultiplierCLM G
              (fun ξ : E ↦ (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (-k / 2) : ℝ) : ℂ)) ψ) 2 volume]
            with x hx₁ hx₂
          rw [hx₁, hx₂]
      _ = ∫ x, B (φ x) (ψ x) := by
          rw [SchwartzMap.integral_bilin_fourierMultiplierCLM_eq
            (hasTemperateGrowth_laplacianPowerSymbol k)]
          simp only [norm_neg]
          have hcomp :
              (SchwartzMap.fourierMultiplierCLM G
                (fun ξ : E ↦ (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (k / 2) : ℝ) : ℂ)) ∘L
              SchwartzMap.fourierMultiplierCLM G
                (fun ξ : E ↦ (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (-k / 2) : ℝ) : ℂ))) ψ = ψ := by
            rw [SchwartzMap.fourierMultiplierCLM_compL_fourierMultiplierCLM
              (hasTemperateGrowth_laplacianPowerSymbol k)
              (hasTemperateGrowth_laplacianPowerSymbol (-k))]
            have hmul :
                (fun ξ : E ↦ (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (k / 2) : ℝ) : ℂ)) *
                  (fun ξ : E ↦ (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (-k / 2) : ℝ) : ℂ)) =
                    fun _ ↦ 1 := by
              ext ξ
              simp only [Pi.mul_apply, ← Complex.ofReal_mul,
                ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2)]
              have : k / 2 + -k / 2 = 0 := by ring
              rw [this, Real.rpow_zero, Complex.ofReal_one]
            rw [hmul]
            simp
          simpa only [ContinuousLinearMap.comp_apply] using congrArg (fun g ↦ ∫ x, B (φ x) (g x))
            hcomp
  have happ := DFunLike.congr_fun
    (DFunLike.congr_fun hT (equivBesselPotential E F k u))
    (equivBesselPotential E G (-k) v)
  simpa [T] using happ

/-- Canonical sesquilinear pairing between `H^k_0(E; F)` and `H^{-k}_0(E; F)`. -/
def zeroWeightSesqPairing (k : ℝ) (u : WeightedSobolevSpace E F k 0)
    (v : WeightedSobolevSpace E F (-k) 0) : ℂ :=
  inner ℂ u.toLp v.toLp

/-- Definitional formula for `zeroWeightSesqPairing`. -/
theorem zeroWeightSesqPairing_def (k : ℝ) (u : WeightedSobolevSpace E F k 0)
    (v : WeightedSobolevSpace E F (-k) 0) :
    zeroWeightSesqPairing k u v = inner ℂ u.toLp v.toLp := by rfl

/-- Cauchy–Schwarz inequality for `zeroWeightSesqPairing`. -/
theorem norm_zeroWeightSesqPairing_le (k : ℝ) (u : WeightedSobolevSpace E F k 0)
    (v : WeightedSobolevSpace E F (-k) 0) :
    ‖zeroWeightSesqPairing k u v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [zeroWeightSesqPairing_def, ← WeightedSobolevSpace.norm_toLp_eq u,
    ← WeightedSobolevSpace.norm_toLp_eq v]
  exact norm_inner_le_norm u.toLp v.toLp

end Duality

/-! ### Intersection, union, and local Sobolev predicates in `𝓢'(E, F)` -/

/-- Rapidly decaying weighted Sobolev space `H^k_∞ = ⋂_s H^k_s`. -/
def MemWeightedSobolevInfty (k : ℝ) (u : 𝓢'(E, F)) : Prop :=
  ∀ s : ℝ, MemWeightedSobolev k s u

/-- Polynomially growing weighted Sobolev space `H^k_{-∞} = ⋃_s H^k_s`. -/
def MemWeightedSobolevNegInfty (k : ℝ) (u : 𝓢'(E, F)) : Prop :=
  ∃ s : ℝ, MemWeightedSobolev k s u

/-- Open union above threshold `t`: `H^k_{t+} = ⋃_{s > t} H^k_s`. -/
def MemWeightedSobolevPlus (k t : ℝ) (u : 𝓢'(E, F)) : Prop :=
  ∃ s : ℝ, t < s ∧ MemWeightedSobolev k s u

/-- Open intersection below threshold `t`: `H^k_{t-} = ⋂_{s < t} H^k_s`. -/
def MemWeightedSobolevMinus (k t : ℝ) (u : 𝓢'(E, F)) : Prop :=
  ∀ s : ℝ, s < t → MemWeightedSobolev k s u

/-- Weighted `L²` membership `L²_s = H^0_s`. -/
def MemWeightedL2 (s : ℝ) (u : 𝓢'(E, F)) : Prop :=
  MemWeightedSobolev 0 s u

/-- Tempered distributions lying in `L²_{-∞}` whose compactly supported smooth cutoffs lie in
`H^1_0`. -/
def MemLocalH1 (u : 𝓢'(E, F)) : Prop :=
  MemWeightedSobolevNegInfty 0 u ∧
    ∀ φ : E → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      MemWeightedSobolev 1 0 (TemperedDistribution.smulLeftCLM F φ u)

theorem memWeightedSobolevInfty_def (k : ℝ) (u : 𝓢'(E, F)) :
    MemWeightedSobolevInfty k u ↔ ∀ s : ℝ, MemWeightedSobolev k s u :=
  Iff.rfl

theorem memWeightedSobolevNegInfty_def (k : ℝ) (u : 𝓢'(E, F)) :
    MemWeightedSobolevNegInfty k u ↔ ∃ s : ℝ, MemWeightedSobolev k s u :=
  Iff.rfl

theorem memWeightedSobolevPlus_def (k t : ℝ) (u : 𝓢'(E, F)) :
    MemWeightedSobolevPlus k t u ↔ ∃ s : ℝ, t < s ∧ MemWeightedSobolev k s u :=
  Iff.rfl

theorem memWeightedSobolevMinus_def (k t : ℝ) (u : 𝓢'(E, F)) :
    MemWeightedSobolevMinus k t u ↔ ∀ s : ℝ, s < t → MemWeightedSobolev k s u :=
  Iff.rfl

theorem memWeightedL2_def (s : ℝ) (u : 𝓢'(E, F)) :
    MemWeightedL2 s u ↔ MemWeightedSobolev 0 s u :=
  Iff.rfl

theorem memLocalH1_def (u : 𝓢'(E, F)) :
    MemLocalH1 u ↔
      MemWeightedSobolevNegInfty 0 u ∧
        ∀ φ : E → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          MemWeightedSobolev 1 0 (TemperedDistribution.smulLeftCLM F φ u) :=
  Iff.rfl

/-- `H^k_∞ ⊆ H^k_{t+}` for every threshold `t`. -/
theorem MemWeightedSobolevInfty.memWeightedSobolevPlus {k : ℝ} (t : ℝ) {u : 𝓢'(E, F)}
    (hu : MemWeightedSobolevInfty k u) : MemWeightedSobolevPlus k t u :=
  ⟨t + 1, by linarith, hu (t + 1)⟩

/-- `H^k_{t+} ⊆ H^k_t` by weight monotonicity. -/
theorem MemWeightedSobolevPlus.memWeightedSobolev {k t : ℝ} {u : 𝓢'(E, F)}
    (hu : MemWeightedSobolevPlus k t u) : MemWeightedSobolev k t u := by
  rcases hu with ⟨s, hts, hs⟩
  exact hs.mono_weight hts.le

/-- `H^k_t ⊆ H^k_{t-}` by weight monotonicity. -/
theorem MemWeightedSobolev.memWeightedSobolevMinus {k t : ℝ} {u : 𝓢'(E, F)}
    (hu : MemWeightedSobolev k t u) : MemWeightedSobolevMinus k t u :=
  fun _ hs ↦ hu.mono_weight hs.le

/-- `H^k_{t-} ⊆ H^k_{-∞}` for every threshold `t`. -/
theorem MemWeightedSobolevMinus.memWeightedSobolevNegInfty {k t : ℝ} {u : 𝓢'(E, F)}
    (hu : MemWeightedSobolevMinus k t u) : MemWeightedSobolevNegInfty k u :=
  ⟨t - 1, hu (t - 1) (by linarith)⟩

/-! ### Rellich-type compact embedding -/

section Rellich

/-- Smooth compactly supported cutoff approximating `⟨x⟩^{-s}` on `closedBall 0 R`. -/
private def cutoffWeightSchwartz (s R : ℝ) (hR : 0 < R) : 𝓢(E, ℂ) :=
  let b : ContDiffBump (0 : E) := ⟨R, 2 * R, hR, by linarith⟩
  let g : E → ℂ := fun x ↦ (((b x : ℝ) * (1 + ‖x‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)
  have hcs : HasCompactSupport g :=
    (b.hasCompactSupport.mul_right).comp_left Complex.ofReal_zero
  have hcd : ContDiff ℝ ∞ g := by
    have hw : ContDiff ℝ ∞ (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (-s / 2)) := by
      have h := Function.hasTemperateGrowth_one_add_norm_sq_rpow E (-s / 2)
      exact h.1
    exact Complex.ofRealCLM.contDiff.comp (b.contDiff.mul hw)
  hcs.toSchwartzMap hcd

omit [MeasurableSpace E] [BorelSpace E] in
private theorem cutoffWeightSchwartz_apply (s R : ℝ) (hR : 0 < R) (x : E) :
    cutoffWeightSchwartz s R hR x =
      ((((⟨R, 2 * R, hR, by linarith⟩ : ContDiffBump (0 : E)) x : ℝ) *
        (1 + ‖x‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) :=
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
private theorem norm_weight_sub_cutoffWeightSchwartz_le {s R : ℝ} (hs : 0 < s) (hR : 0 < R)
    (x : E) :
    ‖(((1 + ‖x‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) - cutoffWeightSchwartz s R hR x‖ ≤
      (1 + R ^ 2) ^ (-s / 2) := by
  let b : ContDiffBump (0 : E) := ⟨R, 2 * R, hR, by linarith⟩
  rw [cutoffWeightSchwartz_apply]
  have hdiff : (((1 + ‖x‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) -
      (((b x : ℝ) * (1 + ‖x‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) =
      (((1 - b x) * (1 + ‖x‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hdiff, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr b.le_one)
    (by positivity))]
  by_cases hx : x ∈ Metric.closedBall (0 : E) R
  · rw [b.one_of_mem_closedBall hx, sub_self, zero_mul]
    positivity
  · have hRx : R < ‖x‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have h1 : (1 - b x) * (1 + ‖x‖ ^ 2) ^ (-s / 2) ≤ (1 + ‖x‖ ^ 2) ^ (-s / 2) :=
      mul_le_of_le_one_left (by positivity) (by linarith [b.nonneg (x := x)])
    refine h1.trans ?_
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by gcongr) (div_nonpos_of_nonpos_of_nonneg (by linarith) zero_le_two)

private theorem isCompactOperator_laplacianDiff_comp_schwartzMul [FiniteDimensional ℂ F]
    {r : ℝ} (hr : r < 0) (φ : 𝓢(E, ℂ)) :
    IsCompactOperator
      (Lp.fourierMultiplierCLM F ((memLp_laplacianDiff (k₁ := 0) (k₂ := r) hr.le).toLp _) ∘L
        Lp.multiplicationOperator (E := F) (φ.toLp ∞ (volume : Measure E))) := by
  let T₁ : Lp F 2 (volume : Measure E) →L[ℂ] H^{0}(E, F) :=
    (BesselPotentialSpace.toLpₗᵢ E F 0 2).symm.toLinearIsometry.toContinuousLinearMap
  let T₂ : H^{0}(E, F) →L[ℂ] H^{r}(E, F) :=
    BesselPotentialSpace.inclusion hr.le ∘L BesselPotentialSpace.smulLeftCLM 0 φ
  let T₃ : H^{r}(E, F) →L[ℂ] WeightedSobolevSpace E F r 0 :=
    ((equivBesselPotential E F r).symm : H^{r}(E, F) →L[ℂ] WeightedSobolevSpace E F r 0)
  let T₄ : WeightedSobolevSpace E F r 0 →L[ℂ] Lp F 2 (volume : Measure E) :=
    (WeightedSobolevSpace.toLpₗᵢ E F r 0).toLinearIsometry.toContinuousLinearMap
  let L : Lp F 2 (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E) :=
    T₄ ∘L T₃ ∘L T₂ ∘L T₁
  have hcomp : IsCompactOperator L := by
    have hR : IsCompactOperator T₂ :=
      BesselPotentialSpace.isCompactOperator_inclusion_comp_smulLeftCLM (E := E) (F := F) φ hr
    simpa only [L, ContinuousLinearMap.coe_comp] using
      ((hR.comp_clm T₁).clm_comp T₃).clm_comp T₄
  have heq :
      Lp.fourierMultiplierCLM F ((memLp_laplacianDiff (k₁ := 0) (k₂ := r) hr.le).toLp _) ∘L
        Lp.multiplicationOperator (E := F) (φ.toLp ∞ (volume : Measure E)) = L := by
    ext1 v
    refine LinearMap.ker_eq_bot.mp MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot ?_
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
      ContinuousLinearMap.comp_apply]
    set w : WeightedSobolevSpace E F r 0 := T₃ (T₂ (T₁ v))
    have hLv : L v = w.toLp := by
      simp [L, T₄, w]
    rw [hLv]
    have hw : (w.toLp : 𝓢'(E, F)) = laplacianPowerOp E F r w.toDistr := by
      have h := w.weight_laplacian_eq
      simpa using h.symm
    have hwd : w.toDistr = TemperedDistribution.smulLeftCLM F (φ : E → ℂ) (v : 𝓢'(E, F)) := by
      simp [w, T₁, T₂, T₃]
    rw [hw, hwd,
      ← Lp.fourierMultiplierCLM_toTemperedDistribution_eq
        (Lp.multiplicationOperator (E := F) (φ.toLp ∞ (volume : Measure E)) v)
        (hasTemperateGrowth_laplacianPowerSymbol (r - 0)) (memLp_laplacianDiff hr.le)]
    have hsub : r - 0 = r := sub_zero r
    rw [hsub, laplacianPowerOp_def]
    congr 1
    rw [Lp.multiplicationOperator_apply]
    have hmem : MemLp (φ : E → ℂ) ∞ (volume : Measure E) := φ.memLp ∞ volume
    have htoLp : (φ.toLp ∞ (volume : Measure E) : Lp ℂ ∞ (volume : Measure E)) =
        hmem.toLp (φ : E → ℂ) := rfl
    rw [htoLp, Lp.toTemperedDistribution_smul_eq φ.hasTemperateGrowth hmem v]
  rw [heq]
  exact hcomp

/-- **Rellich-type compact embedding for weighted Bessel Sobolev spaces.** For finite-dimensional
fiber `F`, `k₂ < k₁`, and `0 < s`, the canonical inclusion `H^{k₁}_s(E; F) →L[ℂ] H^{k₂}_0(E; F)`
is a compact operator. -/
theorem isCompactOperator_toZero_of_lt [FiniteDimensional ℂ F] {k₁ k₂ s : ℝ}
    (hk : k₂ < k₁) (hs : 0 < s) :
    IsCompactOperator
      (orderInclusionZero hk.le ∘L weightInclusion hs.le :
        WeightedSobolevSpace E F k₁ s →L[ℂ] WeightedSobolevSpace E F k₂ 0) := by
  set r : ℝ := k₂ - k₁
  have hr : r < 0 := sub_neg.mpr hk
  let wSym : Lp ℂ ∞ (volume : Measure E) := (memLp_japWeightDiff (s₁ := s) (s₂ := 0) hs.le).toLp _
  let M : Lp F 2 (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E) :=
    Lp.fourierMultiplierCLM F ((memLp_laplacianDiff (k₁ := 0) (k₂ := r) hr.le).toLp _)
  let W : Lp F 2 (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E) :=
    Lp.multiplicationOperator (E := F) wSym
  have hMW : IsCompactOperator (M ∘L W) := by
    refine isClosed_setOfPred_isCompactOperator.closure_subset
      (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
    have htend : Tendsto (fun R : ℝ ↦ (1 + R ^ 2) ^ (-s / 2)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (y := s / 2) (by linarith)).comp
        (tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop two_ne_zero))
      refine h.congr fun R ↦ ?_
      simp only [comp_apply]
      congr 1
      ring
    obtain ⟨R, hRε, hR⟩ := ((htend.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop 0)).exists
    let φ : 𝓢(E, ℂ) := cutoffWeightSchwartz s R hR
    let φLp : Lp ℂ ∞ (volume : Measure E) := φ.toLp ∞ volume
    refine ⟨M ∘L Lp.multiplicationOperator (E := F) φLp,
      isCompactOperator_laplacianDiff_comp_schwartzMul hr φ, ?_⟩
    rw [dist_eq_norm, ← ContinuousLinearMap.comp_sub]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt ?_
    have hM : ‖M‖ ≤ 1 := by
      refine (Lp.norm_fourierMultiplierCLM_le _).trans ?_
      exact norm_toLp_top_le (memLp_laplacianDiff hr.le) zero_le_one (norm_laplacianDiff_le hr.le)
    have hWdiff :
        ‖W - Lp.multiplicationOperator (E := F) φLp‖ ≤ (1 + R ^ 2) ^ (-s / 2) := by
      have hsubOp : W - Lp.multiplicationOperator (E := F) φLp =
          Lp.multiplicationOperator (E := F) (wSym - φLp) := by
        rw [sub_eq_add_neg wSym φLp, Lp.multiplicationOperator_add, ← neg_one_smul ℂ φLp,
          Lp.multiplicationOperator_smul, neg_one_smul ℂ (Lp.multiplicationOperator (E := F) φLp),
          ← sub_eq_add_neg]
      rw [hsubOp]
      refine (Lp.norm_multiplicationOperator_le (E := F) _).trans ?_
      refine Lp.norm_top_le_of_ae_bound (by positivity) ?_
      filter_upwards [Lp.coeFn_sub wSym φLp,
        (memLp_japWeightDiff (s₁ := s) (s₂ := 0) hs.le).coeFn_toLp,
        SchwartzMap.coeFn_toLp φ ∞ volume] with x hsub hw hφ
      rw [hsub, Pi.sub_apply, hw, hφ]
      simpa [zero_sub] using norm_weight_sub_cutoffWeightSchwartz_le hs hR x
    calc ‖M‖ * ‖W - Lp.multiplicationOperator (E := F) φLp‖
        ≤ 1 * (1 + R ^ 2) ^ (-s / 2) :=
          mul_le_mul hM hWdiff (ContinuousLinearMap.opNorm_nonneg _) zero_le_one
      _ = (1 + R ^ 2) ^ (-s / 2) := one_mul _
      _ < ε := hRε
  let I₁ : WeightedSobolevSpace E F k₁ s →L[ℂ] Lp F 2 (volume : Measure E) :=
    (WeightedSobolevSpace.toLpₗᵢ E F k₁ s).toLinearIsometry.toContinuousLinearMap
  let I₂ : Lp F 2 (volume : Measure E) →L[ℂ] WeightedSobolevSpace E F k₂ 0 :=
    (WeightedSobolevSpace.toLpₗᵢ E F k₂ 0).symm.toLinearIsometry.toContinuousLinearMap
  have hfac :
      (orderInclusionZero hk.le ∘L weightInclusion hs.le :
        WeightedSobolevSpace E F k₁ s →L[ℂ] WeightedSobolevSpace E F k₂ 0) =
        I₂ ∘L (M ∘L W) ∘L I₁ := by
    ext1 u
    apply WeightedSobolevSpace.injective_toLp E F k₂ 0
    simp only [I₁, I₂, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, WeightedSobolevSpace.toLpₗᵢ_apply,
      WeightedSobolevSpace.toLpₗᵢ_symm_apply, WeightedSobolevSpace.toLp_ofLp]
    have hmul : (memLp_laplacianDiff (E := E) (k₁ := k₁) (k₂ := k₂) hk.le).toLp _ =
        (memLp_laplacianDiff (E := E) (k₁ := 0) (k₂ := r) hr.le).toLp _ := by
      congr 1
      ext ξ
      simp [r]
    change Lp.fourierMultiplierCLM F ((memLp_laplacianDiff hk.le).toLp _)
        (((memLp_japWeightDiff hs.le).toLp _ : Lp ℂ ∞ (volume : Measure E)) • u.toLp) =
      M (W u.toLp)
    simp only [M, W, wSym, Lp.multiplicationOperator_apply, hmul]
  rw [hfac]
  simpa only [ContinuousLinearMap.coe_comp] using (hMW.comp_clm I₁).clm_comp I₂

/-- **General-weight Rellich-type compact embedding across `0`**: for finite-dimensional fiber `F`,
`k₂ < k₁`, `s₂ ≤ 0 < s₁`, the composite inclusion `H^{k₁}_{s₁}(E; F) →L[ℂ] H^{k₂}_{s₂}(E; F)`
factoring through `H^{k₂}_0(E; F)` is compact. -/
theorem isCompactOperator_weightInclusion_comp_orderInclusionZero_comp_weightInclusion
    [FiniteDimensional ℂ F] {k₁ k₂ s₁ s₂ : ℝ} (hk : k₂ < k₁) (hs₁ : 0 < s₁) (hs₂ : s₂ ≤ 0) :
    IsCompactOperator
      (weightInclusion hs₂ ∘L orderInclusionZero hk.le ∘L weightInclusion hs₁.le :
        WeightedSobolevSpace E F k₁ s₁ →L[ℂ] WeightedSobolevSpace E F k₂ s₂) := by
  simpa only [ContinuousLinearMap.coe_comp] using
    (isCompactOperator_toZero_of_lt (E := E) (F := F) hk hs₁).clm_comp (weightInclusion hs₂)

end Rellich
end WeightedSobolev
end WeightedBessel
