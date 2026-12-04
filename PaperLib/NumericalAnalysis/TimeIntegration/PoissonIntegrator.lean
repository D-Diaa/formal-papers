module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Hilbert-Space Almost-Poisson Brackets and Exact-Quadrature Poisson Integrators

General Hilbert-space formalization of almost-Poisson brackets (`A : W → W →L[ℝ] W →L[ℝ] ℝ`
without assuming the Jacobi identity), skew-adjoint operator realizations `J : W → W →L[ℝ] W`,
the Average Vector Field (AVF) and midpoint-frozen Poisson integrators, exactness of
Gauss–Legendre quadrature along polynomial-gradient chords (`1`-point implicit midpoint
equivalence for quadratic Hamiltonians and `2`-point exactness for cubic Hamiltonians),
Galerkin subspace projection, and Cohen–Hairer conservation of linear and quadratic Casimirs.

## Main declarations

* `NumericalAnalysis.IsSkewSymmetricBracket`, `NumericalAnalysis.bracketOfOp`,
  `NumericalAnalysis.isSkewSymmetricBracket_bracketOfOp_iff`,
  `NumericalAnalysis.isSkewSymmetricBracket_bracketOfOp_iff_adjoint`: skew-symmetric brackets
  and skew-adjoint operator realizations.
* `NumericalAnalysis.IsBracketCasimirVec`, `NumericalAnalysis.IsBracketCasimir`,
  `NumericalAnalysis.hasDerivAt_comp_eq_zero_of_isSkewSymmetricBracket`,
  `NumericalAnalysis.energy_eq_of_poissonFlow`, `NumericalAnalysis.casimir_eq_of_poissonFlow`:
  Casimirs and continuous-time energy/Casimir conservation.
* `NumericalAnalysis.avfGrad`, `NumericalAnalysis.intervalIntegral_gradient_div`,
  `NumericalAnalysis.inner_avfGrad_sub_eq`, `NumericalAnalysis.IsPoissonBracketStep`,
  `NumericalAnalysis.IsPoissonBracketStep.energy_eq`,
  `NumericalAnalysis.energy_eq_of_isPoissonBracketStep_seq`,
  `NumericalAnalysis.avfGrad_comp_subtypeL`, `NumericalAnalysis.isPoissonBracketStep_submodule_iff`,
  `NumericalAnalysis.energy_eq_of_isPoissonBracketStep_submodule`: AVF gradient, chord identity,
  discrete energy conservation, and Hilbert-subspace Galerkin projection.
* `NumericalAnalysis.quadAvfGrad`, `NumericalAnalysis.IsQuadPoissonBracketStep`,
  `NumericalAnalysis.unitRule_eval_sum_pow_smul_eq_integral`,
  `NumericalAnalysis.quadAvfGrad_eq_avfGrad_of_poly`,
  `NumericalAnalysis.IsQuadPoissonBracketStep.energy_eq_of_poly`,
  `NumericalAnalysis.intervalIntegral_bilinear_chord`, `NumericalAnalysis.quad_eval_bilinear_chord`,
  `NumericalAnalysis.intervalIntegral_inner_chord_self`: quadrature-discretized AVF steps and
  vector-valued bilinear/polynomial chord integration.
* `NumericalAnalysis.hasGradientAt_quadratic`, `NumericalAnalysis.quadratic_sub_eq_inner_midpoint`,
  `NumericalAnalysis.quadAvfGrad_gaussLegendre_zero`,
  `NumericalAnalysis.isPoissonBracketStep_iff_gaussLegendre_zero_of_quadratic`,
  `NumericalAnalysis.energy_eq_of_isQuadPoissonBracketStep_gaussLegendre_zero_quadratic`,
  `NumericalAnalysis.quadAvfGrad_gaussLegendre_one_eq_avfGrad_of_deg_two`,
  `NumericalAnalysis.hasGradientAt_cubic_of_symmBilin`,
  `NumericalAnalysis.energy_eq_of_isQuadPoissonBracketStep_gaussLegendre_one_cubic`: quadratic
  midpoint equivalence and `2`-point Gauss–Legendre exactness for cubic Hamiltonians.
* `NumericalAnalysis.inner_eq_of_isPoissonBracketStep`,
  `NumericalAnalysis.inner_eq_of_isQuadPoissonBracketStep`,
  `NumericalAnalysis.quadratic_eq_of_isPoissonBracketStep_of_casimirVec`,
  `NumericalAnalysis.quadratic_eq_of_isQuadPoissonBracketStep_of_casimirVec`,
  `NumericalAnalysis.quadratic_eq_of_isQuadPoissonBracketStep_midpoint_of_isBracketCasimir`,
  `NumericalAnalysis.quadratic_eq_of_isQuadPoissonBracketStep_constBracket_of_isBracketCasimir`:
  Cohen–Hairer linear and quadratic Casimir conservation.
* `NumericalAnalysis.not_isSkewSymmetricBracket_id_plane`,
  `NumericalAnalysis.harmonicOscillator_gaussLegendre_zero_witness`,
  `NumericalAnalysis.cubicHamiltonian_gaussLegendre_one_witness`,
  `NumericalAnalysis.cubicHamiltonian_gaussLegendre_zero_energy_drift`,
  `NumericalAnalysis.nonSkewBracket_energy_drift`,
  `NumericalAnalysis.crossProduct_midpoint_casimir_witness`,
  `NumericalAnalysis.crossProduct_leftFrozen_casimir_drift`: `[Nontrivial]` positive and
  sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)`.
-/

@[expose] public section

open scoped Gradient InnerProduct InnerProductSpace

namespace NumericalAnalysis

/-! ### 1. Almost-Poisson Brackets, Operator Realizations, and Continuous Conservation -/

section AlmostPoissonBrackets

/-- A state-dependent continuous bilinear form family `A : W → W →L[ℝ] W →L[ℝ] ℝ` is a
skew-symmetric (almost-Poisson) bracket if `A z u v = -A z v u` for all `z, u, v : W`. -/
def IsSkewSymmetricBracket {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    (A : W → W →L[ℝ] W →L[ℝ] ℝ) : Prop :=
  ∀ z u v : W, A z u v = -A z v u

lemma isSkewSymmetricBracket_def {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    (A : W → W →L[ℝ] W →L[ℝ] ℝ) :
    IsSkewSymmetricBracket A ↔ ∀ z u v : W, A z u v = -A z v u := Iff.rfl

@[simp, grind =]
lemma isSkewSymmetricBracket_iff {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    (A : W → W →L[ℝ] W →L[ℝ] ℝ) :
    IsSkewSymmetricBracket A ↔ ∀ z u v : W, A z u v = -A z v u := Iff.rfl

/-- Every skew-symmetric bracket vanishes on the diagonal `u = v`. -/
theorem IsSkewSymmetricBracket.self_eq_zero {W : Type*} [SeminormedAddCommGroup W]
    [NormedSpace ℝ W] {A : W → W →L[ℝ] W →L[ℝ] ℝ} (hA : IsSkewSymmetricBracket A) (z u : W) :
    A z u u = 0 := by
  linarith [hA z u u]

/-- The negation of a skew-symmetric bracket is skew-symmetric. -/
theorem IsSkewSymmetricBracket.neg {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    {A : W → W →L[ℝ] W →L[ℝ] ℝ} (hA : IsSkewSymmetricBracket A) :
    IsSkewSymmetricBracket (-A) := fun z u v ↦ by
  simp [hA z u v]

/-- Continuous bilinear bracket family induced by an operator field `J : W → W →L[ℝ] W` via
`(z, u, v) ↦ ⟪u, J z v⟫_ℝ`. -/
noncomputable def bracketOfOp {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (J : W → W →L[ℝ] W) (z : W) : W →L[ℝ] W →L[ℝ] ℝ :=
  ContinuousLinearMap.bilinearComp (innerSL ℝ (E := W)) (ContinuousLinearMap.id ℝ W) (J z)

lemma bracketOfOp_def {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (J : W → W →L[ℝ] W) (z : W) :
    bracketOfOp J z =
      ContinuousLinearMap.bilinearComp (innerSL ℝ (E := W)) (ContinuousLinearMap.id ℝ W) (J z) :=
  rfl

@[simp, grind =]
lemma bracketOfOp_apply {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (J : W → W →L[ℝ] W) (z u v : W) :
    bracketOfOp J z u v = ⟪u, J z v⟫_ℝ := rfl

/-- The operator-induced bracket `bracketOfOp J` is skew-symmetric iff
`⟪u, J z v⟫_ℝ = -⟪v, J z u⟫_ℝ` for all `z, u, v`. -/
theorem isSkewSymmetricBracket_bracketOfOp_iff {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (J : W → W →L[ℝ] W) :
    IsSkewSymmetricBracket (bracketOfOp J) ↔
      ∀ z u v : W, ⟪u, J z v⟫_ℝ = -⟪v, J z u⟫_ℝ := by
  simp [isSkewSymmetricBracket_def, bracketOfOp_apply]

/-- On a real Hilbert space, `bracketOfOp J` is skew-symmetric iff every `J z` is skew-adjoint
(`(J z)† = -(J z)`). -/
theorem isSkewSymmetricBracket_bracketOfOp_iff_adjoint {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] (J : W → W →L[ℝ] W) :
    IsSkewSymmetricBracket (bracketOfOp J) ↔ ∀ z : W, (J z)† = -(J z) := by
  rw [isSkewSymmetricBracket_bracketOfOp_iff]
  refine ⟨fun h z ↦ ?_, fun h z u v ↦ ?_⟩
  · symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro u v
    simp only [neg_apply, inner_neg_left]
    rw [real_inner_comm v (J z u)]
    linarith [h z v u]
  · have hadj := (ContinuousLinearMap.eq_adjoint_iff (-(J z)) (J z)).mp (h z).symm v u
    simp only [neg_apply, inner_neg_left] at hadj
    rw [real_inner_comm u (J z v)] at hadj
    linarith

/-- A vector `c : W` is a Casimir vector of the bracket `A` at reference state `zRef` if
`A zRef w c = 0` for all `w : W`. -/
def IsBracketCasimirVec {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    (A : W → W →L[ℝ] W →L[ℝ] ℝ) (zRef c : W) : Prop :=
  ∀ w : W, A zRef w c = 0

lemma isBracketCasimirVec_def {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    (A : W → W →L[ℝ] W →L[ℝ] ℝ) (zRef c : W) :
    IsBracketCasimirVec A zRef c ↔ ∀ w : W, A zRef w c = 0 := Iff.rfl

@[simp, grind =]
lemma isBracketCasimirVec_iff {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    (A : W → W →L[ℝ] W →L[ℝ] ℝ) (zRef c : W) :
    IsBracketCasimirVec A zRef c ↔ ∀ w : W, A zRef w c = 0 := Iff.rfl

/-- For a skew-symmetric bracket `A`, `IsBracketCasimirVec A zRef c` is equivalent to left
annihilation `∀ w, A zRef c w = 0`. -/
theorem isBracketCasimirVec_iff_left {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    {A : W → W →L[ℝ] W →L[ℝ] ℝ} (hA : IsSkewSymmetricBracket A) (zRef c : W) :
    IsBracketCasimirVec A zRef c ↔ ∀ w : W, A zRef c w = 0 := by
  simp only [isBracketCasimirVec_def]
  exact ⟨fun h w ↦ by rw [hA zRef c w, h w, neg_zero],
    fun h w ↦ by rw [hA zRef w c, h w, neg_zero]⟩

/-- A functional `C : W → ℝ` on a real Hilbert space is a Casimir of `A` if its gradient
`∇ C z` is a Casimir vector of `A` at `z` for every `z : W`. -/
def IsBracketCasimir {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] (A : W → W →L[ℝ] W →L[ℝ] ℝ) (C : W → ℝ) : Prop :=
  ∀ z : W, IsBracketCasimirVec A z (∇ C z)

lemma isBracketCasimir_def {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] (A : W → W →L[ℝ] W →L[ℝ] ℝ) (C : W → ℝ) :
    IsBracketCasimir A C ↔ ∀ z : W, IsBracketCasimirVec A z (∇ C z) := Iff.rfl

@[simp, grind =]
lemma isBracketCasimir_iff {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] (A : W → W →L[ℝ] W →L[ℝ] ℝ) (C : W → ℝ) :
    IsBracketCasimir A C ↔ ∀ z : W, IsBracketCasimirVec A z (∇ C z) := Iff.rfl

/-- **Pointwise continuous-time energy conservation**: if `A` is skew-symmetric and `z` satisfies
`⟪w, z'⟫_ℝ + A (z t) w g = 0` for all `w` where `H` has gradient `g` at `z t`, then `H ∘ z` has
zero time derivative at `t`. -/
theorem hasDerivAt_comp_eq_zero_of_isSkewSymmetricBracket {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] {A : W → W →L[ℝ] W →L[ℝ] ℝ}
    (hA : IsSkewSymmetricBracket A) {H : W → ℝ} {z : ℝ → W} {z' g : W} {t : ℝ}
    (hz : HasDerivAt z z' t) (hH : HasGradientAt H g (z t))
    (hflow : ∀ w : W, ⟪w, z'⟫_ℝ + A (z t) w g = 0) :
    HasDerivAt (fun s ↦ H (z s)) 0 t := by
  have hcomp := hH.hasFDerivAt.comp_hasDerivAt t hz
  have hzero : (InnerProductSpace.toDual ℝ W g) z' = 0 := by
    rw [InnerProductSpace.toDual_apply_apply]
    have hg := hflow g
    rw [hA.self_eq_zero (z t) g] at hg
    linarith
  rw [hzero] at hcomp
  exact hcomp

/-- **Continuous-time energy conservation along an almost-Poisson flow**: if `z` solves the weak
bracket dynamics `∀ w, ⟪w, deriv z t⟫_ℝ + A (z t) w (∇ H (z t)) = 0` for all `t ∈ uIcc t₀ t₁`
with differentiable `z` and `H` along `uIcc t₀ t₁`, then `H (z t₁) = H (z t₀)`. -/
theorem energy_eq_of_poissonFlow {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] {A : W → W →L[ℝ] W →L[ℝ] ℝ} (hA : IsSkewSymmetricBracket A)
    {H : W → ℝ} {z : ℝ → W} {t₀ t₁ : ℝ}
    (hz : ∀ t ∈ Set.uIcc t₀ t₁, DifferentiableAt ℝ z t)
    (hH : ∀ t ∈ Set.uIcc t₀ t₁, DifferentiableAt ℝ H (z t))
    (hflow : ∀ t ∈ Set.uIcc t₀ t₁, ∀ w : W, ⟪w, deriv z t⟫_ℝ + A (z t) w (∇ H (z t)) = 0) :
    H (z t₁) = H (z t₀) := by
  have hderiv : ∀ t ∈ Set.uIcc t₀ t₁, HasDerivAt (fun s ↦ H (z s)) 0 t := fun t ht ↦
    hasDerivAt_comp_eq_zero_of_isSkewSymmetricBracket hA (hz t ht).hasDerivAt
      (hH t ht).hasGradientAt (hflow t ht)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hint
  exact sub_eq_zero.mp hint.symm

/-- **Continuous-time Casimir conservation**: along any trajectory solving the weak bracket dynamics
generated by an arbitrary Hamiltonian `H`, every Casimir functional `C` of `A` is conserved. -/
theorem casimir_eq_of_poissonFlow {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] {A : W → W →L[ℝ] W →L[ℝ] ℝ} (hA : IsSkewSymmetricBracket A)
    {H C : W → ℝ} (hC : IsBracketCasimir A C) {z : ℝ → W} {t₀ t₁ : ℝ}
    (hz : ∀ t ∈ Set.uIcc t₀ t₁, DifferentiableAt ℝ z t)
    (hCdiff : ∀ t ∈ Set.uIcc t₀ t₁, DifferentiableAt ℝ C (z t))
    (hflow : ∀ t ∈ Set.uIcc t₀ t₁, ∀ w : W, ⟪w, deriv z t⟫_ℝ + A (z t) w (∇ H (z t)) = 0) :
    C (z t₁) = C (z t₀) := by
  have hderiv : ∀ t ∈ Set.uIcc t₀ t₁, HasDerivAt (fun s ↦ C (z s)) 0 t := fun t ht ↦ by
    have hcomp := (hCdiff t ht).hasGradientAt.hasFDerivAt.comp_hasDerivAt t (hz t ht).hasDerivAt
    have hzero : (InnerProductSpace.toDual ℝ W (∇ C (z t))) (deriv z t) = 0 := by
      rw [InnerProductSpace.toDual_apply_apply]
      have hf := hflow t ht (∇ C (z t))
      have hcas : A (z t) (∇ C (z t)) (∇ H (z t)) = 0 :=
        (isBracketCasimirVec_iff_left hA (z t) (∇ C (z t))).mp (hC (z t)) (∇ H (z t))
      linarith
    rw [hzero] at hcomp
    exact hcomp
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hint
  exact sub_eq_zero.mp hint.symm

end AlmostPoissonBrackets

/-! ### 2. Average Vector Field (AVF) and Frozen-Bracket Poisson Integrators -/

section AvfPoissonIntegrator

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- The Average Vector Field (AVF) integrated gradient of `H` along the chord from `z₀` to `z₁`:
`∫ s in 0..1, ∇ H (z₀ + s • (z₁ - z₀))`. -/
noncomputable def avfGrad (H : W → ℝ) (z₀ z₁ : W) : W :=
  ∫ s in (0 : ℝ)..1, ∇ H (z₀ + s • (z₁ - z₀))

lemma avfGrad_def (H : W → ℝ) (z₀ z₁ : W) :
    avfGrad H z₀ z₁ = ∫ s in (0 : ℝ)..1, ∇ H (z₀ + s • (z₁ - z₀)) := rfl

@[simp, grind =]
theorem avfGrad_self (H : W → ℝ) (z₀ : W) : avfGrad H z₀ z₀ = ∇ H z₀ := by
  simp [avfGrad_def]

/-- Time-reversal symmetry of the AVF gradient: `avfGrad H z₁ z₀ = avfGrad H z₀ z₁`. -/
theorem avfGrad_symm (H : W → ℝ) (z₀ z₁ : W) : avfGrad H z₁ z₀ = avfGrad H z₀ z₁ := by
  rw [avfGrad_def, avfGrad_def]
  have hsub : ∀ s : ℝ, z₁ + s • (z₀ - z₁) = z₀ + (1 - s) • (z₁ - z₀) := fun s ↦ by
    rw [sub_smul, one_smul, smul_sub, smul_sub]
    abel
  simp_rw [hsub]
  have h := intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ ∇ H (z₀ + s • (z₁ - z₀)))
    (a := (0 : ℝ)) (b := 1) 1
  simpa [sub_zero, sub_self] using h

/-- Reparameterization of the AVF gradient over `[0, Δt]` for `Δt ≠ 0`. -/
theorem intervalIntegral_gradient_div (H : W → ℝ) (z₀ z₁ : W) {Δt : ℝ} (hΔt : Δt ≠ 0) :
    (∫ s in (0 : ℝ)..Δt, ∇ H (z₀ + (s / Δt) • (z₁ - z₀))) = Δt • avfGrad H z₀ z₁ := by
  rw [avfGrad_def]
  have hcomp :=
    intervalIntegral.integral_comp_div (fun s : ℝ ↦ ∇ H (z₀ + s • (z₁ - z₀))) (a := 0) (b := Δt)
      hΔt
  simpa [zero_div, div_self hΔt, smul_eq_mul] using hcomp

/-- **Fundamental chord identity for the AVF gradient**: whenever `H` is differentiable along
the segment `z₀ + s • (z₁ - z₀)` (`s ∈ [0, 1]`) with interval-integrable gradient path,
`H z₁ - H z₀ = ⟪avfGrad H z₀ z₁, z₁ - z₀⟫_ℝ`. -/
theorem inner_avfGrad_sub_eq {H : W → ℝ} {z₀ z₁ : W}
    (hdiff : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ H (z₀ + s • (z₁ - z₀)))
    (hint : IntervalIntegrable (fun s : ℝ ↦ ∇ H (z₀ + s • (z₁ - z₀)))
      MeasureTheory.volume 0 1) :
    H z₁ - H z₀ = ⟪avfGrad H z₀ z₁, z₁ - z₀⟫_ℝ := by
  let γ : ℝ → W := fun s ↦ z₀ + s • (z₁ - z₀)
  have hγ : ∀ s : ℝ, HasDerivAt γ (z₁ - z₀) s := fun s ↦ by
    simpa [γ] using (hasDerivAt_const s z₀).fun_add ((hasDerivAt_id s).smul_const (z₁ - z₀))
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ H (γ t)) (⟪z₁ - z₀, ∇ H (γ s)⟫_ℝ) s := by
    intro s hs
    have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using hs
    have hc := (hdiff s hs').hasGradientAt.hasFDerivAt.comp_hasDerivAt s (hγ s)
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm] at hc
    exact hc
  let L : W →L[ℝ] ℝ := innerSL ℝ (z₁ - z₀)
  have hintL : IntervalIntegrable (fun s : ℝ ↦ ⟪z₁ - z₀, ∇ H (γ s)⟫_ℝ)
      MeasureTheory.volume 0 1 :=
    ⟨L.integrable_comp hint.1, L.integrable_comp hint.2⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hintL
  have hcomm := L.intervalIntegral_comp_comm hint
  simp only [γ, zero_smul, add_zero, one_smul, add_sub_cancel] at hftc
  simp only [L, innerSL_apply_apply] at hcomm
  rw [← hftc, hcomm, avfGrad_def, real_inner_comm]

/-- `ContDiff ℝ 1` specialization of `inner_avfGrad_sub_eq`. -/
theorem inner_avfGrad_sub_eq_of_contDiff {H : W → ℝ} (hH : ContDiff ℝ 1 H) (z₀ z₁ : W) :
    H z₁ - H z₀ = ⟪avfGrad H z₀ z₁, z₁ - z₀⟫_ℝ := by
  have hdiff : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ H (z₀ + s • (z₁ - z₀)) :=
    fun s _ ↦ (hH.differentiable one_ne_zero) _
  have hcont : Continuous (fun s : ℝ ↦ ∇ H (z₀ + s • (z₁ - z₀))) :=
    (hH.continuous_gradient one_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  exact inner_avfGrad_sub_eq hdiff (hcont.intervalIntegrable 0 1)

/-- Frozen-bracket AVF Poisson integrator step: `z₁` is a step from `z₀` of size `Δt` with
bracket frozen at `zRef` if `⟪w, z₁ - z₀⟫_ℝ + Δt * A zRef w (avfGrad H z₀ z₁) = 0` for all
test vectors `w : W`. -/
def IsPoissonBracketStep (A : W → W →L[ℝ] W →L[ℝ] ℝ) (H : W → ℝ)
    (Δt : ℝ) (zRef z₀ z₁ : W) : Prop :=
  ∀ w : W, ⟪w, z₁ - z₀⟫_ℝ + Δt * A zRef w (avfGrad H z₀ z₁) = 0

lemma isPoissonBracketStep_def (A : W → W →L[ℝ] W →L[ℝ] ℝ) (H : W → ℝ)
    (Δt : ℝ) (zRef z₀ z₁ : W) :
    IsPoissonBracketStep A H Δt zRef z₀ z₁ ↔
      ∀ w : W, ⟪w, z₁ - z₀⟫_ℝ + Δt * A zRef w (avfGrad H z₀ z₁) = 0 := Iff.rfl

@[simp, grind =]
lemma isPoissonBracketStep_iff (A : W → W →L[ℝ] W →L[ℝ] ℝ) (H : W → ℝ)
    (Δt : ℝ) (zRef z₀ z₁ : W) :
    IsPoissonBracketStep A H Δt zRef z₀ z₁ ↔
      ∀ w : W, ⟪w, z₁ - z₀⟫_ℝ + Δt * A zRef w (avfGrad H z₀ z₁) = 0 := Iff.rfl

/-- At zero step size `Δt = 0`, `IsPoissonBracketStep` holds iff `z₁ = z₀`. -/
theorem isPoissonBracketStep_zero_dt_iff (A : W → W →L[ℝ] W →L[ℝ] ℝ) (H : W → ℝ)
    (zRef z₀ z₁ : W) :
    IsPoissonBracketStep A H 0 zRef z₀ z₁ ↔ z₁ = z₀ := by
  simp only [isPoissonBracketStep_def, zero_mul, add_zero]
  refine ⟨fun h ↦ ?_, fun h w ↦ by simp [h]⟩
  have hself := h (z₁ - z₀)
  rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hself

/-- Operator-form equivalence for `IsPoissonBracketStep` when `A = bracketOfOp J`. -/
theorem isPoissonBracketStep_bracketOfOp_iff (J : W → W →L[ℝ] W) (H : W → ℝ)
    (Δt : ℝ) (zRef z₀ z₁ : W) :
    IsPoissonBracketStep (bracketOfOp J) H Δt zRef z₀ z₁ ↔
      z₁ - z₀ = -(Δt • J zRef (avfGrad H z₀ z₁)) := by
  simp only [isPoissonBracketStep_def, bracketOfOp_apply]
  refine ⟨fun h ↦ ?_, fun h w ↦ by rw [h, inner_neg_right, real_inner_smul_right]; ring⟩
  rw [← sub_eq_zero, sub_neg_eq_add]
  have h1 : ∀ w : W, ⟪w, z₁ - z₀ + Δt • J zRef (avfGrad H z₀ z₁)⟫_ℝ = 0 := fun w ↦ by
    rw [inner_add_right, real_inner_smul_right]; exact h w
  have hself := h1 (z₁ - z₀ + Δt • J zRef (avfGrad H z₀ z₁))
  rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hself

/-- **Exact discrete energy conservation for the AVF Poisson integrator**: if `A` is
skew-symmetric and `(z₀, z₁)` satisfies `IsPoissonBracketStep A H Δt zRef z₀ z₁` (for arbitrary
`zRef` and `Δt`, with no Jacobi identity assumed), then `H z₁ = H z₀`. -/
theorem IsPoissonBracketStep.energy_eq {A : W → W →L[ℝ] W →L[ℝ] ℝ}
    (hA : IsSkewSymmetricBracket A) {H : W → ℝ} {Δt : ℝ} {zRef z₀ z₁ : W}
    (hstep : IsPoissonBracketStep A H Δt zRef z₀ z₁)
    (hdiff : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ H (z₀ + s • (z₁ - z₀)))
    (hint : IntervalIntegrable (fun s : ℝ ↦ ∇ H (z₀ + s • (z₁ - z₀)))
      MeasureTheory.volume 0 1) :
    H z₁ = H z₀ := by
  have h1 := hstep (avfGrad H z₀ z₁)
  rw [hA.self_eq_zero zRef (avfGrad H z₀ z₁), mul_zero, add_zero] at h1
  have h2 := inner_avfGrad_sub_eq hdiff hint
  rw [h1] at h2
  exact sub_eq_zero.mp h2

/-- `ContDiff ℝ 1` specialization of `IsPoissonBracketStep.energy_eq`. -/
theorem IsPoissonBracketStep.energy_eq_of_contDiff {A : W → W →L[ℝ] W →L[ℝ] ℝ}
    (hA : IsSkewSymmetricBracket A) {H : W → ℝ} (hH : ContDiff ℝ 1 H) {Δt : ℝ}
    {zRef z₀ z₁ : W} (hstep : IsPoissonBracketStep A H Δt zRef z₀ z₁) :
    H z₁ = H z₀ :=
  hstep.energy_eq hA (fun _ _ ↦ (hH.differentiable one_ne_zero) _)
    (((hH.continuous_gradient one_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable 0 1)

/-- **Multi-step discrete energy conservation**: any trajectory `z : ℕ → W` advancing by
`IsPoissonBracketStep` preserves `H (z n) = H (z 0)` for all `n : ℕ`. -/
theorem energy_eq_of_isPoissonBracketStep_seq {A : W → W →L[ℝ] W →L[ℝ] ℝ}
    (hA : IsSkewSymmetricBracket A) {H : W → ℝ} (hH : ContDiff ℝ 1 H) {Δt : ℝ}
    {zRef z : ℕ → W} (hstep : ∀ n : ℕ, IsPoissonBracketStep A H Δt (zRef n) (z n) (z (n + 1)))
    (n : ℕ) :
    H (z n) = H (z 0) := by
  induction n with
  | zero => rfl
  | succ k ih => exact ((hstep k).energy_eq_of_contDiff hA hH).trans ih

end AvfPoissonIntegrator

section SubspaceRestriction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Restricting a skew-symmetric bracket `A` on `E` to a subspace `V : Submodule ℝ E`
preserves skew-symmetry. -/
theorem isSkewSymmetricBracket_restrictSubmodule (V : Submodule ℝ E)
    {A : E → E →L[ℝ] E →L[ℝ] ℝ} (hA : IsSkewSymmetricBracket A) :
    IsSkewSymmetricBracket (fun z : V ↦ (A (z : E)).bilinearComp V.subtypeL V.subtypeL) :=
  fun z u v ↦ by simpa using hA (z : E) (u : E) (v : E)

variable [CompleteSpace E]

/-- Gradient of the restriction `H ∘ V.subtypeL` on a complete subspace `V : Submodule ℝ E`
via orthogonal projection `V.orthogonalProjectionOnto`. -/
theorem hasGradientAt_comp_subtypeL (V : Submodule ℝ E) [CompleteSpace V]
    {H : E → ℝ} {g : E} {v : V} (hH : HasGradientAt H g (v : E)) :
    HasGradientAt (fun x : V ↦ H (x : E)) (V.orthogonalProjectionOnto g) v := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hH.hasFDerivAt.comp v V.subtypeL.hasFDerivAt).congr_fderiv ?_
  ext w
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    InnerProductSpace.toDual_apply_apply, V.inner_orthogonalProjectionOnto_eq_of_mem_right]

/-- `∇ (H ∘ V.subtypeL) v = V.orthogonalProjectionOnto (∇ H (v : E))` wherever `H` is
differentiable at `v`. -/
theorem gradient_comp_subtypeL (V : Submodule ℝ E) [CompleteSpace V]
    {H : E → ℝ} {v : V} (hH : DifferentiableAt ℝ H (v : E)) :
    ∇ (fun x : V ↦ H (x : E)) v = V.orthogonalProjectionOnto (∇ H (v : E)) :=
  (hasGradientAt_comp_subtypeL V hH.hasGradientAt).gradient

/-- Projection identity for the AVF gradient on a complete subspace `V : Submodule ℝ E`:
`avfGrad (fun x : V ↦ H (x : E)) z₀ z₁ = V.orthogonalProjectionOnto (avfGrad H z₀ z₁)`. -/
theorem avfGrad_comp_subtypeL (V : Submodule ℝ E) [CompleteSpace V]
    {H : E → ℝ} {z₀ z₁ : V}
    (hdiff : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℝ H ((z₀ : E) + s • ((z₁ : E) - (z₀ : E))))
    (hint : IntervalIntegrable (fun s : ℝ ↦ ∇ H ((z₀ : E) + s • ((z₁ : E) - (z₀ : E))))
      MeasureTheory.volume 0 1) :
    avfGrad (fun x : V ↦ H (x : E)) z₀ z₁ =
      V.orthogonalProjectionOnto (avfGrad H (z₀ : E) (z₁ : E)) := by
  have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      ∇ (fun x : V ↦ H (x : E)) (z₀ + s • (z₁ - z₀)) =
        V.orthogonalProjectionOnto (∇ H ((z₀ : E) + s • ((z₁ : E) - (z₀ : E)))) := by
    intro s hs
    have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using hs
    have hz : ((z₀ + s • (z₁ - z₀) : V) : E) = (z₀ : E) + s • ((z₁ : E) - (z₀ : E)) := by simp
    have hg := gradient_comp_subtypeL V (hz ▸ hdiff s hs')
    rwa [hz] at hg
  rw [avfGrad_def, intervalIntegral.integral_congr hcongr,
    V.orthogonalProjectionOnto.intervalIntegral_comp_comm hint, ← avfGrad_def]

/-- Galerkin subspace equivalence: `IsPoissonBracketStep` for the restricted bracket and
restricted Hamiltonian on `V` is equivalent to the projected weak Poisson step using
`V.starProjection (avfGrad H z₀ z₁)`. -/
theorem isPoissonBracketStep_submodule_iff (V : Submodule ℝ E) [CompleteSpace V]
    {A : E → E →L[ℝ] E →L[ℝ] ℝ} {H : E → ℝ} {Δt : ℝ} {zRef z₀ z₁ : V}
    (hdiff : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℝ H ((z₀ : E) + s • ((z₁ : E) - (z₀ : E))))
    (hint : IntervalIntegrable (fun s : ℝ ↦ ∇ H ((z₀ : E) + s • ((z₁ : E) - (z₀ : E))))
      MeasureTheory.volume 0 1) :
    IsPoissonBracketStep (fun z : V ↦ (A (z : E)).bilinearComp V.subtypeL V.subtypeL)
        (fun x : V ↦ H (x : E)) Δt zRef z₀ z₁ ↔
      ∀ w : V, ⟪(w : E), (z₁ : E) - (z₀ : E)⟫_ℝ +
        Δt * A (zRef : E) (w : E) (V.starProjection (avfGrad H (z₀ : E) (z₁ : E))) = 0 := by
  simp only [isPoissonBracketStep_def, ContinuousLinearMap.bilinearComp_apply,
    Submodule.subtypeL_apply, avfGrad_comp_subtypeL V hdiff hint, ← Submodule.starProjection_apply,
    Submodule.coe_inner, Submodule.coe_sub]

/-- **Subspace-projected energy conservation**: any Galerkin step in `V` solving the projected
AVF Poisson step preserves `H (z₁ : E) = H (z₀ : E)`. -/
theorem energy_eq_of_isPoissonBracketStep_submodule (V : Submodule ℝ E) [CompleteSpace V]
    {A : E → E →L[ℝ] E →L[ℝ] ℝ} (hA : IsSkewSymmetricBracket A)
    {H : E → ℝ} (hH : ContDiff ℝ 1 H) {Δt : ℝ} {zRef z₀ z₁ : V}
    (hstep : ∀ w : V, ⟪(w : E), (z₁ : E) - (z₀ : E)⟫_ℝ +
      Δt * A (zRef : E) (w : E) (V.starProjection (avfGrad H (z₀ : E) (z₁ : E))) = 0) :
    H (z₁ : E) = H (z₀ : E) := by
  have hdiff : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℝ H ((z₀ : E) + s • ((z₁ : E) - (z₀ : E))) :=
    fun s _ ↦ (hH.differentiable one_ne_zero) _
  have hint : IntervalIntegrable (fun s : ℝ ↦ ∇ H ((z₀ : E) + s • ((z₁ : E) - (z₀ : E))))
      MeasureTheory.volume 0 1 :=
    ((hH.continuous_gradient one_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable 0 1
  have hsub := (isPoissonBracketStep_submodule_iff V hdiff hint).mpr hstep
  have hH_V : ContDiff ℝ 1 (fun x : V ↦ H (x : E)) := hH.comp V.subtypeL.contDiff
  exact hsub.energy_eq_of_contDiff (isSkewSymmetricBracket_restrictSubmodule V hA) hH_V

end SubspaceRestriction

/-! ### 3. Exact-Quadrature Poisson Integrators and Polynomial Hamiltonians -/

section QuadPoissonIntegrator

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Quadrature-discretized AVF gradient `∑ j, Q.weights j • ∇ H (z₀ + Q.nodes j • (z₁ - z₀))`
associated with a unit quadrature rule `Q : Quadrature.UnitRule n`. -/
noncomputable def quadAvfGrad {n : ℕ} (Q : Quadrature.UnitRule n)
    (H : W → ℝ) (z₀ z₁ : W) : W :=
  ∑ j : Fin n, Q.weights j • ∇ H (z₀ + Q.nodes j • (z₁ - z₀))

lemma quadAvfGrad_def {n : ℕ} (Q : Quadrature.UnitRule n) (H : W → ℝ) (z₀ z₁ : W) :
    quadAvfGrad Q H z₀ z₁ = ∑ j : Fin n, Q.weights j • ∇ H (z₀ + Q.nodes j • (z₁ - z₀)) := rfl

@[simp, grind =]
lemma quadAvfGrad_apply {n : ℕ} (Q : Quadrature.UnitRule n) (H : W → ℝ) (z₀ z₁ : W) :
    quadAvfGrad Q H z₀ z₁ = ∑ j : Fin n, Q.weights j • ∇ H (z₀ + Q.nodes j • (z₁ - z₀)) := rfl

/-- `quadAvfGrad Q H z₀ z₁` coincides with `Q.eval` along the chord gradient path. -/
theorem quadAvfGrad_eq_eval {n : ℕ} (Q : Quadrature.UnitRule n) (H : W → ℝ) (z₀ z₁ : W) :
    quadAvfGrad Q H z₀ z₁ = Q.eval (fun s : ℝ ↦ ∇ H (z₀ + s • (z₁ - z₀))) := by
  rw [quadAvfGrad_def, Quadrature.UnitRule.eval_apply]

/-- When the quadrature rule has `0` stages, `quadAvfGrad Q H z₀ z₁ = 0`. -/
theorem quadAvfGrad_zero_stages (Q : Quadrature.UnitRule 0) (H : W → ℝ) (z₀ z₁ : W) :
    quadAvfGrad Q H z₀ z₁ = 0 := by
  simp

/-- On a stationary step `z₁ = z₀`, `quadAvfGrad Q H z₀ z₀ = ∇ H z₀` whenever `Q` integrates
constants exactly (`Q.IsExactOfDegree d`). -/
theorem quadAvfGrad_self {n d : ℕ} {Q : Quadrature.UnitRule n} (hQ : Q.IsExactOfDegree d)
    (H : W → ℝ) (z₀ : W) :
    quadAvfGrad Q H z₀ z₀ = ∇ H z₀ := by
  simp only [quadAvfGrad_def, sub_self, smul_zero, add_zero, ← Finset.sum_smul,
    hQ.sum_weights, one_smul]

/-- Quadrature-discretized frozen-bracket Poisson integrator step:
`⟪w, z₁ - z₀⟫_ℝ + Δt * A zRef w (quadAvfGrad Q H z₀ z₁) = 0` for all `w : W`. -/
def IsQuadPoissonBracketStep {n : ℕ} (Q : Quadrature.UnitRule n)
    (A : W → W →L[ℝ] W →L[ℝ] ℝ) (H : W → ℝ) (Δt : ℝ) (zRef z₀ z₁ : W) : Prop :=
  ∀ w : W, ⟪w, z₁ - z₀⟫_ℝ + Δt * A zRef w (quadAvfGrad Q H z₀ z₁) = 0

lemma isQuadPoissonBracketStep_def {n : ℕ} (Q : Quadrature.UnitRule n)
    (A : W → W →L[ℝ] W →L[ℝ] ℝ) (H : W → ℝ) (Δt : ℝ) (zRef z₀ z₁ : W) :
    IsQuadPoissonBracketStep Q A H Δt zRef z₀ z₁ ↔
      ∀ w : W, ⟪w, z₁ - z₀⟫_ℝ + Δt * A zRef w (quadAvfGrad Q H z₀ z₁) = 0 := Iff.rfl

@[simp, grind =]
lemma isQuadPoissonBracketStep_iff {n : ℕ} (Q : Quadrature.UnitRule n)
    (A : W → W →L[ℝ] W →L[ℝ] ℝ) (H : W → ℝ) (Δt : ℝ) (zRef z₀ z₁ : W) :
    IsQuadPoissonBracketStep Q A H Δt zRef z₀ z₁ ↔
      ∀ w : W, ⟪w, z₁ - z₀⟫_ℝ + Δt * A zRef w (quadAvfGrad Q H z₀ z₁) = 0 := Iff.rfl

/-- Operator-form equivalence for `IsQuadPoissonBracketStep` when `A = bracketOfOp J`. -/
theorem isQuadPoissonBracketStep_bracketOfOp_iff {n : ℕ} (Q : Quadrature.UnitRule n)
    (J : W → W →L[ℝ] W) (H : W → ℝ) (Δt : ℝ) (zRef z₀ z₁ : W) :
    IsQuadPoissonBracketStep Q (bracketOfOp J) H Δt zRef z₀ z₁ ↔
      z₁ - z₀ = -(Δt • J zRef (quadAvfGrad Q H z₀ z₁)) := by
  simp only [isQuadPoissonBracketStep_def, bracketOfOp_apply]
  refine ⟨fun h ↦ ?_, fun h w ↦ by rw [h, inner_neg_right, real_inner_smul_right]; ring⟩
  rw [← sub_eq_zero, sub_neg_eq_add]
  have h1 : ∀ w : W, ⟪w, z₁ - z₀ + Δt • J zRef (quadAvfGrad Q H z₀ z₁)⟫_ℝ = 0 := fun w ↦ by
    rw [inner_add_right, real_inner_smul_right]; exact h w
  have hself := h1 (z₁ - z₀ + Δt • J zRef (quadAvfGrad Q H z₀ z₁))
  rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hself

/-- **Vector-valued quadrature exactness**: every unit quadrature rule exact of degree `d`
integrates any Banach-space polynomial path `s ↦ ∑ k : Fin (d + 1), s ^ (k : ℕ) • c k` on
`[0, 1]` exactly. -/
theorem unitRule_eval_sum_pow_smul_eq_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {n d : ℕ} {Q : Quadrature.UnitRule n} (hQ : Q.IsExactOfDegree d)
    (c : Fin (d + 1) → E) :
    Q.eval (fun s : ℝ ↦ ∑ k : Fin (d + 1), s ^ (k : ℕ) • c k) =
      ∫ s in (0 : ℝ)..1, ∑ k : Fin (d + 1), s ^ (k : ℕ) • c k := by
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin (d + 1))),
      IntervalIntegrable (fun s : ℝ ↦ s ^ (k : ℕ) • c k) MeasureTheory.volume 0 1 :=
    fun k _ ↦ ((continuous_pow (k : ℕ)).smul continuous_const).intervalIntegrable 0 1
  rw [intervalIntegral.integral_finsetSum hint, Quadrature.UnitRule.eval_apply]
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpow := hQ.eval_pow (Nat.lt_succ_iff.mp k.isLt)
  rw [Quadrature.UnitRule.eval_apply] at hpow
  simp_rw [smul_eq_mul] at hpow
  rw [intervalIntegral.integral_smul_const, ← Finset.sum_smul, hpow, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, one_div]

/-- Exact coincidence `quadAvfGrad Q H z₀ z₁ = avfGrad H z₀ z₁` when `Q` is exact of degree `d`
and `∇ H` is polynomial of degree at most `d` along the chord line. -/
theorem quadAvfGrad_eq_avfGrad_of_poly {n d : ℕ} {Q : Quadrature.UnitRule n}
    (hQ : Q.IsExactOfDegree d) {H : W → ℝ} {z₀ z₁ : W}
    (hpoly : ∃ c : Fin (d + 1) → W,
      ∀ s : ℝ, ∇ H (z₀ + s • (z₁ - z₀)) = ∑ k : Fin (d + 1), s ^ (k : ℕ) • c k) :
    quadAvfGrad Q H z₀ z₁ = avfGrad H z₀ z₁ := by
  obtain ⟨c, hc⟩ := hpoly
  rw [quadAvfGrad_eq_eval, avfGrad_def]
  simp_rw [hc]
  exact unitRule_eval_sum_pow_smul_eq_integral hQ c

/-- Interval-restricted variant of `quadAvfGrad_eq_avfGrad_of_poly` when `Q.IsInUnitInterval`. -/
theorem quadAvfGrad_eq_avfGrad_of_poly_on_Icc {n d : ℕ} {Q : Quadrature.UnitRule n}
    (hQ : Q.IsExactOfDegree d) (hQmem : Q.IsInUnitInterval) {H : W → ℝ} {z₀ z₁ : W}
    (hpoly : ∃ c : Fin (d + 1) → W,
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ∇ H (z₀ + s • (z₁ - z₀)) = ∑ k : Fin (d + 1), s ^ (k : ℕ) • c k) :
    quadAvfGrad Q H z₀ z₁ = avfGrad H z₀ z₁ := by
  obtain ⟨c, hc⟩ := hpoly
  rw [quadAvfGrad_def, avfGrad_def]
  have hnodes : ∀ j : Fin n,
      Q.weights j • ∇ H (z₀ + Q.nodes j • (z₁ - z₀)) =
        Q.weights j • ∑ k : Fin (d + 1), Q.nodes j ^ (k : ℕ) • c k :=
    fun j ↦ by rw [hc (Q.nodes j) (hQmem j)]
  have hint_congr : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      ∇ H (z₀ + s • (z₁ - z₀)) = ∑ k : Fin (d + 1), s ^ (k : ℕ) • c k :=
    fun s hs ↦ hc s (by simpa [Set.uIcc_of_le zero_le_one] using hs)
  rw [Finset.sum_congr rfl fun j _ ↦ hnodes j, intervalIntegral.integral_congr hint_congr]
  change Q.eval (fun s : ℝ ↦ ∑ k : Fin (d + 1), s ^ (k : ℕ) • c k) = _
  exact unitRule_eval_sum_pow_smul_eq_integral hQ c

/-- Under `Q.IsExactOfDegree d` and polynomial chord gradient of degree `≤ d`, every
`IsQuadPoissonBracketStep` is an exact `IsPoissonBracketStep`. -/
theorem IsQuadPoissonBracketStep.isPoissonBracketStep_of_poly {n d : ℕ}
    {Q : Quadrature.UnitRule n} (hQ : Q.IsExactOfDegree d)
    {A : W → W →L[ℝ] W →L[ℝ] ℝ} {H : W → ℝ} {Δt : ℝ} {zRef z₀ z₁ : W}
    (hstep : IsQuadPoissonBracketStep Q A H Δt zRef z₀ z₁)
    (hpoly : ∃ c : Fin (d + 1) → W,
      ∀ s : ℝ, ∇ H (z₀ + s • (z₁ - z₀)) = ∑ k : Fin (d + 1), s ^ (k : ℕ) • c k) :
    IsPoissonBracketStep A H Δt zRef z₀ z₁ := fun w ↦ by
  rw [← quadAvfGrad_eq_avfGrad_of_poly hQ hpoly]
  exact hstep w

/-- **Exact energy conservation for exact-quadrature Poisson integrators**: if `A` is
skew-symmetric, `Q.IsExactOfDegree d`, `H` is differentiable along the chord with chord gradient
of degree `≤ d`, then `IsQuadPoissonBracketStep Q A H Δt zRef z₀ z₁` preserves `H z₁ = H z₀`. -/
theorem IsQuadPoissonBracketStep.energy_eq_of_poly {n d : ℕ} {Q : Quadrature.UnitRule n}
    (hQ : Q.IsExactOfDegree d) {A : W → W →L[ℝ] W →L[ℝ] ℝ} (hA : IsSkewSymmetricBracket A)
    {H : W → ℝ} {Δt : ℝ} {zRef z₀ z₁ : W}
    (hstep : IsQuadPoissonBracketStep Q A H Δt zRef z₀ z₁)
    (hdiff : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ H (z₀ + s • (z₁ - z₀)))
    (hpoly : ∃ c : Fin (d + 1) → W,
      ∀ s : ℝ, ∇ H (z₀ + s • (z₁ - z₀)) = ∑ k : Fin (d + 1), s ^ (k : ℕ) • c k) :
    H z₁ = H z₀ := by
  obtain ⟨c, hc⟩ := hpoly
  have hint : IntervalIntegrable (fun s : ℝ ↦ ∇ H (z₀ + s • (z₁ - z₀)))
      MeasureTheory.volume 0 1 := by
    have hcont : Continuous (fun s : ℝ ↦ ∑ k : Fin (d + 1), s ^ (k : ℕ) • c k) := by fun_prop
    exact (hcont.intervalIntegrable 0 1).congr_ae (Filter.Eventually.of_forall fun s ↦ (hc s).symm)
  exact (hstep.isPoissonBracketStep_of_poly hQ ⟨c, hc⟩).energy_eq hA hdiff hint

/-! #### Bilinear Chord Integrals, Quadratic Midpoint Equivalence, and Cubic Hamiltonians -/

private lemma bilinear_chord_expand {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) (a₀ a₁ : E) (b₀ b₁ : F) (s : ℝ) :
    B (a₀ + s • (a₁ - a₀)) (b₀ + s • (b₁ - b₀)) =
      ∑ k : Fin 3, s ^ (k : ℕ) •
        (match k with
          | 0 => B a₀ b₀
          | 1 => B a₀ (b₁ - b₀) + B (a₁ - a₀) b₀
          | 2 => B (a₁ - a₀) (b₁ - b₀)) := by
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    pow_zero, one_smul, pow_one, map_add, map_smul, add_apply, smul_apply]
  rw [smul_add, smul_add, smul_smul, ← sq]
  module

/-- **Exact bilinear chord integral identity**: for any continuous bilinear map
`B : E →L[ℝ] F →L[ℝ] G` into a real Banach space `G`, integrating `B` along the linear chords
`a₀ + s • (a₁ - a₀)` and `b₀ + s • (b₁ - b₀)` over `[0, 1]` yields the symmetric weights
`1/3, 1/6, 1/6, 1/3`. -/
theorem intervalIntegral_bilinear_chord {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (B : E →L[ℝ] F →L[ℝ] G) (a₀ a₁ : E) (b₀ b₁ : F) :
    (∫ s in (0 : ℝ)..1, B (a₀ + s • (a₁ - a₀)) (b₀ + s • (b₁ - b₀))) =
      (1 / 3 : ℝ) • B a₀ b₀ + (1 / 6 : ℝ) • B a₀ b₁ +
        (1 / 6 : ℝ) • B a₁ b₀ + (1 / 3 : ℝ) • B a₁ b₁ := by
  simp_rw [bilinear_chord_expand B a₀ a₁ b₀ b₁]
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin 3)),
      IntervalIntegrable (fun s : ℝ ↦ s ^ (k : ℕ) •
        (match k with
          | 0 => B a₀ b₀
          | 1 => B a₀ (b₁ - b₀) + B (a₁ - a₀) b₀
          | 2 => B (a₁ - a₀) (b₁ - b₀)))
        MeasureTheory.volume 0 1 :=
    fun k _ ↦ ((continuous_pow (k : ℕ)).smul continuous_const).intervalIntegrable 0 1
  rw [intervalIntegral.integral_finsetSum hint]
  simp_rw [intervalIntegral.integral_smul_const, integral_pow]
  simp only [Fin.sum_univ_three, Fin.isValue]
  norm_num
  rw [show (1 / 2 : ℝ) = (1 / 3 : ℝ) + (1 / 6 : ℝ) by norm_num,
    show (1 / 3 : ℝ) = (1 / 6 : ℝ) + (1 / 6 : ℝ) by norm_num]
  module

/-- Exactness of any degree-`2` unit quadrature rule (in particular `2`-point Gauss–Legendre)
for bilinear chord evaluations. -/
theorem quad_eval_bilinear_chord {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {n d : ℕ} {Q : Quadrature.UnitRule n} (hQ : Q.IsExactOfDegree d)
    (hd : 2 ≤ d) (B : E →L[ℝ] F →L[ℝ] G) (a₀ a₁ : E) (b₀ b₁ : F) :
    Q.eval (fun s : ℝ ↦ B (a₀ + s • (a₁ - a₀)) (b₀ + s • (b₁ - b₀))) =
      (1 / 3 : ℝ) • B a₀ b₀ + (1 / 6 : ℝ) • B a₀ b₁ +
        (1 / 6 : ℝ) • B a₁ b₀ + (1 / 3 : ℝ) • B a₁ b₁ := by
  simp_rw [bilinear_chord_expand B a₀ a₁ b₀ b₁]
  rw [unitRule_eval_sum_pow_smul_eq_integral (hQ.mono hd)]
  simp_rw [← bilinear_chord_expand B a₀ a₁ b₀ b₁]
  exact intervalIntegral_bilinear_chord B a₀ a₁ b₀ b₁

/-- Exact quadratic inner-product chord integral:
`∫ s in 0..1, ‖u₀ + s • (u₁ - u₀)‖ ^ 2 = (1 / 3) * (‖u₀‖ ^ 2 + ⟪u₀, u₁⟫_ℝ + ‖u₁‖ ^ 2)`. -/
theorem intervalIntegral_inner_chord_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u₀ u₁ : E) :
    (∫ s in (0 : ℝ)..1, ‖u₀ + s • (u₁ - u₀)‖ ^ 2) =
      (1 / 3 : ℝ) * (‖u₀‖ ^ 2 + ⟪u₀, u₁⟫_ℝ + ‖u₁‖ ^ 2) := by
  have hB : ∀ x y : E, (innerSL ℝ (E := E) : E →L[ℝ] E →L[ℝ] ℝ) x y = ⟪x, y⟫_ℝ :=
    fun _ _ ↦ rfl
  have hnorm : ∀ s : ℝ, ‖u₀ + s • (u₁ - u₀)‖ ^ 2 =
      (innerSL ℝ (E := E) : E →L[ℝ] E →L[ℝ] ℝ) (u₀ + s • (u₁ - u₀)) (u₀ + s • (u₁ - u₀)) :=
    fun s ↦ by rw [hB, real_inner_self_eq_norm_sq]
  simp_rw [hnorm]
  rw [intervalIntegral_bilinear_chord (innerSL ℝ (E := E)) u₀ u₁ u₀ u₁]
  simp_rw [hB]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm u₁ u₀]
  simp only [smul_eq_mul]
  ring

/-- Gradient of a symmetric quadratic-plus-affine functional
`z ↦ (1 / 2) * ⟪z, M z⟫_ℝ + ⟪b, z⟫_ℝ + c` is `M z + b`. -/
theorem hasGradientAt_quadratic {M : W →L[ℝ] W} (hM : (M : W →ₗ[ℝ] W).IsSymmetric)
    (b : W) (c : ℝ) (z : W) :
    HasGradientAt (fun x : W ↦ (1 / 2 : ℝ) * ⟪x, M x⟫_ℝ + ⟪b, x⟫_ℝ + c) (M z + b) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := ((hasFDerivAt_id z).inner ℝ M.hasFDerivAt).const_mul (1 / 2 : ℝ)
  refine ((h1.add (innerSL ℝ b).hasFDerivAt).add_const c).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, innerSL_apply_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, inner_add_left, id_eq]
  have hMv : ⟪z, M v⟫_ℝ = ⟪M z, v⟫_ℝ := by
    rw [real_inner_comm]
    exact (hM v z).trans (real_inner_comm _ _)
  have hvM : ⟪v, M z⟫_ℝ = ⟪M z, v⟫_ℝ := real_inner_comm (M z) v
  rw [hMv, hvM]
  ring

/-- Explicit `gradient` evaluation for a symmetric quadratic-plus-affine functional. -/
theorem gradient_quadratic {M : W →L[ℝ] W} (hM : (M : W →ₗ[ℝ] W).IsSymmetric)
    (b : W) (c : ℝ) (z : W) :
    ∇ (fun x : W ↦ (1 / 2 : ℝ) * ⟪x, M x⟫_ℝ + ⟪b, x⟫_ℝ + c) z = M z + b :=
  (hasGradientAt_quadratic hM b c z).gradient

/-- Purely algebraic midpoint chord identity for any symmetric quadratic-plus-affine functional:
`Q(z₁) - Q(z₀) = ⟪M (midpoint ℝ z₀ z₁) + b, z₁ - z₀⟫_ℝ`. -/
theorem quadratic_sub_eq_inner_midpoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : E →L[ℝ] E} (hM : (M : E →ₗ[ℝ] E).IsSymmetric) (b : E) (c : ℝ) (z₀ z₁ : E) :
    ((1 / 2 : ℝ) * ⟪z₁, M z₁⟫_ℝ + ⟪b, z₁⟫_ℝ + c) -
        ((1 / 2 : ℝ) * ⟪z₀, M z₀⟫_ℝ + ⟪b, z₀⟫_ℝ + c) =
      ⟪M (midpoint ℝ z₀ z₁) + b, z₁ - z₀⟫_ℝ := by
  have hmid : M (midpoint ℝ z₀ z₁) = (1 / 2 : ℝ) • (M z₀ + M z₁) := by
    rw [midpoint_eq_smul_add, map_smul, map_add, invOf_eq_inv, one_div]
  have hMz : ⟪M z₀, z₁⟫_ℝ = ⟪z₀, M z₁⟫_ℝ := hM z₀ z₁
  have hMz' : ⟪z₀, M z₁⟫_ℝ = ⟪M z₁, z₀⟫_ℝ := real_inner_comm (M z₁) z₀
  rw [hmid, inner_add_left, real_inner_smul_left, inner_add_left, inner_sub_right,
    inner_sub_right, inner_sub_right, real_inner_comm (M z₀) z₀, real_inner_comm (M z₁) z₁,
    hMz, hMz']
  ring

/-- The AVF gradient of a symmetric quadratic-plus-affine functional equals its gradient at the
midpoint `midpoint ℝ z₀ z₁`. -/
theorem avfGrad_quadratic {M : W →L[ℝ] W} (hM : (M : W →ₗ[ℝ] W).IsSymmetric)
    (b : W) (c : ℝ) (z₀ z₁ : W) :
    avfGrad (fun x : W ↦ (1 / 2 : ℝ) * ⟪x, M x⟫_ℝ + ⟪b, x⟫_ℝ + c) z₀ z₁ =
      M (midpoint ℝ z₀ z₁) + b := by
  rw [avfGrad_def]
  have hg : ∀ s : ℝ,
      ∇ (fun x : W ↦ (1 / 2 : ℝ) * ⟪x, M x⟫_ℝ + ⟪b, x⟫_ℝ + c) (z₀ + s • (z₁ - z₀)) =
        (M z₀ + b) + s • M (z₁ - z₀) := fun s ↦ by
    rw [gradient_quadratic hM b c, map_add, map_smul]
    abel
  simp_rw [hg]
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ M z₀ + b) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ s • M (z₁ - z₀)) MeasureTheory.volume 0 1 :=
    (continuous_id.smul continuous_const).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const, sub_zero,
    one_smul, intervalIntegral.integral_smul_const, integral_id]
  norm_num
  rw [midpoint_eq_smul_add, invOf_eq_inv, map_smul, map_add]
  module

/-- The `1`-point Gauss–Legendre AVF gradient equals the gradient evaluated at the midpoint. -/
theorem quadAvfGrad_gaussLegendre_zero (H : W → ℝ) (z₀ z₁ : W) :
    quadAvfGrad (Quadrature.gaussLegendreUnitRule 0) H z₀ z₁ = ∇ H (midpoint ℝ z₀ z₁) := by
  rw [quadAvfGrad_def, Fin.sum_univ_one, Quadrature.gaussLegendreUnitRule_weights,
    Quadrature.gaussLegendreUnitRule_nodes, Quadrature.gaussLegendreUnitNodes_zero_zero]
  have hw0 : (Quadrature.gaussLegendreUnitRule 0).weights 0 = 1 :=
    Quadrature.gaussLegendreUnitRule_zero_weights_zero
  rw [Quadrature.gaussLegendreUnitRule_weights] at hw0
  rw [hw0, one_smul]
  have hpt : z₀ + (1 / 2 : ℝ) • (z₁ - z₀) = midpoint ℝ z₀ z₁ := by
    rw [midpoint_eq_smul_add, invOf_eq_inv, one_div]
    module
  rw [hpt]

/-- Characterization of the `1`-point Gauss–Legendre Poisson integrator as the implicit midpoint
method. -/
theorem isQuadPoissonBracketStep_gaussLegendre_zero_iff (A : W → W →L[ℝ] W →L[ℝ] ℝ)
    (H : W → ℝ) (Δt : ℝ) (zRef z₀ z₁ : W) :
    IsQuadPoissonBracketStep (Quadrature.gaussLegendreUnitRule 0) A H Δt zRef z₀ z₁ ↔
      ∀ w : W, ⟪w, z₁ - z₀⟫_ℝ + Δt * A zRef w (∇ H (midpoint ℝ z₀ z₁)) = 0 := by
  rw [isQuadPoissonBracketStep_def]
  simp_rw [quadAvfGrad_gaussLegendre_zero]

/-- **Implicit Midpoint Equivalence for Quadratic Hamiltonians**: for any symmetric
quadratic-plus-affine Hamiltonian, the exact AVF Poisson integrator coincides identically with the
`1`-point Gauss–Legendre (implicit midpoint) Poisson integrator. -/
theorem isPoissonBracketStep_iff_gaussLegendre_zero_of_quadratic
    (A : W → W →L[ℝ] W →L[ℝ] ℝ) {M : W →L[ℝ] W} (hM : (M : W →ₗ[ℝ] W).IsSymmetric)
    (b : W) (c Δt : ℝ) (zRef z₀ z₁ : W) :
    IsPoissonBracketStep A (fun x : W ↦ (1 / 2 : ℝ) * ⟪x, M x⟫_ℝ + ⟪b, x⟫_ℝ + c)
        Δt zRef z₀ z₁ ↔
      IsQuadPoissonBracketStep (Quadrature.gaussLegendreUnitRule 0) A
        (fun x : W ↦ (1 / 2 : ℝ) * ⟪x, M x⟫_ℝ + ⟪b, x⟫_ℝ + c) Δt zRef z₀ z₁ := by
  rw [isPoissonBracketStep_def, isQuadPoissonBracketStep_def]
  simp_rw [quadAvfGrad_gaussLegendre_zero, avfGrad_quadratic hM b c, gradient_quadratic hM b c]

/-- Exact energy conservation of the `1`-point Gauss–Legendre (implicit midpoint) Poisson step
for any symmetric quadratic-plus-affine Hamiltonian under a skew-symmetric bracket. -/
theorem energy_eq_of_isQuadPoissonBracketStep_gaussLegendre_zero_quadratic
    {A : W → W →L[ℝ] W →L[ℝ] ℝ} (hA : IsSkewSymmetricBracket A)
    {M : W →L[ℝ] W} (hM : (M : W →ₗ[ℝ] W).IsSymmetric) (b : W) (c Δt : ℝ) {zRef z₀ z₁ : W}
    (hstep : IsQuadPoissonBracketStep (Quadrature.gaussLegendreUnitRule 0) A
      (fun x : W ↦ (1 / 2 : ℝ) * ⟪x, M x⟫_ℝ + ⟪b, x⟫_ℝ + c) Δt zRef z₀ z₁) :
    (1 / 2 : ℝ) * ⟪z₁, M z₁⟫_ℝ + ⟪b, z₁⟫_ℝ + c =
      (1 / 2 : ℝ) * ⟪z₀, M z₀⟫_ℝ + ⟪b, z₀⟫_ℝ + c := by
  have h1 := hstep (M (midpoint ℝ z₀ z₁) + b)
  rw [quadAvfGrad_gaussLegendre_zero, gradient_quadratic hM b c, hA.self_eq_zero, mul_zero,
    add_zero] at h1
  have h2 := quadratic_sub_eq_inner_midpoint hM b c z₀ z₁
  rw [h1] at h2
  exact sub_eq_zero.mp h2

/-- The `2`-point Gauss–Legendre rule (`gaussLegendreUnitRule 1`) matches the exact `avfGrad`
whenever `s ↦ ∇ H (z₀ + s • (z₁ - z₀))` is quadratic in `s`. -/
theorem quadAvfGrad_gaussLegendre_one_eq_avfGrad_of_deg_two {H : W → ℝ} {z₀ z₁ : W}
    (hquad : ∃ g₀ g₁ g₂ : W,
      ∀ s : ℝ, ∇ H (z₀ + s • (z₁ - z₀)) = g₀ + s • g₁ + s ^ 2 • g₂) :
    quadAvfGrad (Quadrature.gaussLegendreUnitRule 1) H z₀ z₁ = avfGrad H z₀ z₁ := by
  obtain ⟨g₀, g₁, g₂, hg⟩ := hquad
  refine quadAvfGrad_eq_avfGrad_of_poly
    ((Quadrature.isExactOfDegree_gaussLegendreUnitRule 1).mono (by omega : 2 ≤ 2 * 1 + 1)) ?_
  refine ⟨![g₀, g₁, g₂], fun s ↦ ?_⟩
  simp [Fin.sum_univ_three, hg s, add_assoc]

/-- Exact energy conservation of the `2`-point Gauss–Legendre Poisson integrator for any
Hamiltonian whose chord gradient is quadratic in `s`. -/
theorem energy_eq_of_isQuadPoissonBracketStep_gaussLegendre_one_deg_two
    {A : W → W →L[ℝ] W →L[ℝ] ℝ} (hA : IsSkewSymmetricBracket A)
    {H : W → ℝ} {Δt : ℝ} {zRef z₀ z₁ : W}
    (hstep : IsQuadPoissonBracketStep (Quadrature.gaussLegendreUnitRule 1) A H Δt zRef z₀ z₁)
    (hdiff : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ H (z₀ + s • (z₁ - z₀)))
    (hquad : ∃ g₀ g₁ g₂ : W,
      ∀ s : ℝ, ∇ H (z₀ + s • (z₁ - z₀)) = g₀ + s • g₁ + s ^ 2 • g₂) :
    H z₁ = H z₀ := by
  obtain ⟨g₀, g₁, g₂, hg⟩ := hquad
  exact hstep.energy_eq_of_poly
    ((Quadrature.isExactOfDegree_gaussLegendreUnitRule 1).mono (by omega : 2 ≤ 2 * 1 + 1)) hA
    hdiff ⟨![g₀, g₁, g₂], fun s ↦ by simp [Fin.sum_univ_three, hg s, add_assoc]⟩

/-- Gradient of a cubic functional `H z = (1 / 3) * ⟪B z z, z⟫_ℝ + (1 / 2) * ⟪z, M z⟫_ℝ +
⟪b, z⟫_ℝ + c` generated by a symmetric bilinear map `B : W →L[ℝ] W →L[ℝ] W` and symmetric
`M : W →L[ℝ] W`. -/
theorem hasGradientAt_cubic_of_symmBilin {B : W →L[ℝ] W →L[ℝ] W}
    (hB_symm : ∀ x y z : W, ⟪B x y, z⟫_ℝ = ⟪B y x, z⟫_ℝ)
    (hB_adj : ∀ x y z : W, ⟪B x y, z⟫_ℝ = ⟪B x z, y⟫_ℝ)
    {M : W →L[ℝ] W} (hM : (M : W →ₗ[ℝ] W).IsSymmetric) (b : W) (c : ℝ) (z : W) :
    HasGradientAt
      (fun x : W ↦ (1 / 3 : ℝ) * ⟪B x x, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, M x⟫_ℝ + ⟪b, x⟫_ℝ + c)
      (B z z + M z + b) z := by
  have hBdiag := B.hasFDerivAt_of_bilinear (hasFDerivAt_id z) (hasFDerivAt_id z)
  have hcubic : HasFDerivAt (fun x : W ↦ (1 / 3 : ℝ) * ⟪B x x, x⟫_ℝ)
      (InnerProductSpace.toDual ℝ W (B z z)) z := by
    refine ((hBdiag.inner ℝ (hasFDerivAt_id z)).const_mul (1 / 3 : ℝ)).congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, ContinuousLinearMap.precompR_apply,
      ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply, add_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, inner_add_left, id_eq]
    rw [hB_adj z v z, hB_symm v z z, hB_adj z z v]
    ring
  have hquad := (hasGradientAt_quadratic hM b c z).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hcubic.add hquad using 1
  · ext x
    simp only [Pi.add_apply]
    ring
  · simp only [map_add, add_assoc]

/-- Exact AVF gradient formula for a cubic-plus-quadratic Hamiltonian generated by a symmetric
bilinear operator `B` and symmetric `M`. -/
theorem avfGrad_cubic_of_symmBilin {B : W →L[ℝ] W →L[ℝ] W}
    (hB_symm : ∀ x y z : W, ⟪B x y, z⟫_ℝ = ⟪B y x, z⟫_ℝ)
    (hB_adj : ∀ x y z : W, ⟪B x y, z⟫_ℝ = ⟪B x z, y⟫_ℝ)
    {M : W →L[ℝ] W} (hM : (M : W →ₗ[ℝ] W).IsSymmetric) (b : W) (c : ℝ) (z₀ z₁ : W) :
    avfGrad
      (fun x : W ↦ (1 / 3 : ℝ) * ⟪B x x, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, M x⟫_ℝ + ⟪b, x⟫_ℝ + c) z₀ z₁ =
      (1 / 3 : ℝ) • (B z₀ z₀ + B z₀ z₁ + B z₁ z₁) + M (midpoint ℝ z₀ z₁) + b := by
  have hgrad : ∀ x : W,
      ∇ (fun y : W ↦ (1 / 3 : ℝ) * ⟪B y y, y⟫_ℝ + (1 / 2 : ℝ) * ⟪y, M y⟫_ℝ + ⟪b, y⟫_ℝ + c) x =
        B x x + M x + b :=
    fun x ↦ (hasGradientAt_cubic_of_symmBilin hB_symm hB_adj hM b c x).gradient
  have hBcomm : B z₁ z₀ = B z₀ z₁ := ext_inner_right ℝ fun w ↦ hB_symm z₁ z₀ w
  have hintB : IntervalIntegrable (fun s : ℝ ↦ B (z₀ + s • (z₁ - z₀)) (z₀ + s • (z₁ - z₀)))
      MeasureTheory.volume 0 1 :=
    (B.continuous₂.comp ((continuous_const.add (continuous_id.smul continuous_const)).prodMk
      (continuous_const.add (continuous_id.smul continuous_const)))).intervalIntegrable 0 1
  have hintM : IntervalIntegrable (fun s : ℝ ↦ M (z₀ + s • (z₁ - z₀)) + b)
      MeasureTheory.volume 0 1 :=
    ((M.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).add
      continuous_const).intervalIntegrable 0 1
  rw [avfGrad_def]
  simp_rw [hgrad, add_assoc]
  rw [intervalIntegral.integral_add hintB hintM, intervalIntegral_bilinear_chord B z₀ z₁ z₀ z₁,
    hBcomm]
  have havfM := avfGrad_quadratic hM b c z₀ z₁
  rw [avfGrad_def] at havfM
  simp_rw [gradient_quadratic hM b c] at havfM
  have hpart :
      (1 / 3 : ℝ) • B z₀ z₀ + (1 / 6 : ℝ) • B z₀ z₁ + (1 / 6 : ℝ) • B z₀ z₁ +
          (1 / 3 : ℝ) • B z₁ z₁ =
        (1 / 3 : ℝ) • (B z₀ z₀ + B z₀ z₁ + B z₁ z₁) := by
    rw [show (1 / 3 : ℝ) = (1 / 6 : ℝ) + (1 / 6 : ℝ) by norm_num]
    simp only [smul_add]
    module
  rw [havfM, hpart, add_assoc]

/-- Exact energy conservation of the `2`-point Gauss–Legendre Poisson integrator for any cubic
Hamiltonian generated by a symmetric bilinear operator `B` and symmetric `M`. -/
theorem energy_eq_of_isQuadPoissonBracketStep_gaussLegendre_one_cubic
    {A : W → W →L[ℝ] W →L[ℝ] ℝ} (hA : IsSkewSymmetricBracket A)
    {B : W →L[ℝ] W →L[ℝ] W} (hB_symm : ∀ x y z : W, ⟪B x y, z⟫_ℝ = ⟪B y x, z⟫_ℝ)
    (hB_adj : ∀ x y z : W, ⟪B x y, z⟫_ℝ = ⟪B x z, y⟫_ℝ)
    {M : W →L[ℝ] W} (hM : (M : W →ₗ[ℝ] W).IsSymmetric) (b : W) (c Δt : ℝ) {zRef z₀ z₁ : W}
    (hstep : IsQuadPoissonBracketStep (Quadrature.gaussLegendreUnitRule 1) A
      (fun x : W ↦ (1 / 3 : ℝ) * ⟪B x x, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, M x⟫_ℝ + ⟪b, x⟫_ℝ + c)
      Δt zRef z₀ z₁) :
    (1 / 3 : ℝ) * ⟪B z₁ z₁, z₁⟫_ℝ + (1 / 2 : ℝ) * ⟪z₁, M z₁⟫_ℝ + ⟪b, z₁⟫_ℝ + c =
      (1 / 3 : ℝ) * ⟪B z₀ z₀, z₀⟫_ℝ + (1 / 2 : ℝ) * ⟪z₀, M z₀⟫_ℝ + ⟪b, z₀⟫_ℝ + c := by
  let H : W → ℝ :=
    fun x ↦ (1 / 3 : ℝ) * ⟪B x x, x⟫_ℝ + (1 / 2 : ℝ) * ⟪x, M x⟫_ℝ + ⟪b, x⟫_ℝ + c
  have hdiff : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ H (z₀ + s • (z₁ - z₀)) :=
    fun s _ ↦ (hasGradientAt_cubic_of_symmBilin hB_symm hB_adj hM b c _).differentiableAt
  have hquad : ∃ g₀ g₁ g₂ : W,
      ∀ s : ℝ, ∇ H (z₀ + s • (z₁ - z₀)) = g₀ + s • g₁ + s ^ 2 • g₂ := by
    refine ⟨B z₀ z₀ + M z₀ + b, B z₀ (z₁ - z₀) + B (z₁ - z₀) z₀ + M (z₁ - z₀),
      B (z₁ - z₀) (z₁ - z₀), fun s ↦ ?_⟩
    rw [(hasGradientAt_cubic_of_symmBilin hB_symm hB_adj hM b c _).gradient]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_add, smul_smul, ← sq]
    abel
  exact energy_eq_of_isQuadPoissonBracketStep_gaussLegendre_one_deg_two hA hstep hdiff hquad

end QuadPoissonIntegrator

/-! ### 4. Linear and Quadratic Casimir Conservation (Cohen–Hairer) -/

section CasimirConservation

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- **Linear Casimir invariance for the AVF Poisson integrator**: if `c` is a Casimir vector of
`A` at `zRef`, then `⟪c, z₁⟫_ℝ = ⟪c, z₀⟫_ℝ` (regardless of `H` or `Δt`). -/
theorem inner_eq_of_isPoissonBracketStep {A : W → W →L[ℝ] W →L[ℝ] ℝ}
    (hA : IsSkewSymmetricBracket A) {H : W → ℝ} {Δt : ℝ} {zRef z₀ z₁ c : W}
    (hc : IsBracketCasimirVec A zRef c) (hstep : IsPoissonBracketStep A H Δt zRef z₀ z₁) :
    ⟪c, z₁⟫_ℝ = ⟪c, z₀⟫_ℝ := by
  have h1 := hstep c
  have hcas : A zRef c (avfGrad H z₀ z₁) = 0 :=
    (isBracketCasimirVec_iff_left hA zRef c).mp hc (avfGrad H z₀ z₁)
  rw [hcas, mul_zero, add_zero, inner_sub_right] at h1
  linarith

/-- **Unconditional linear Casimir invariance for quadrature Poisson integrators**: for EVERY
unit quadrature rule `Q` (without exactness requirements), if `c` is a Casimir vector of `A` at
`zRef`, then `IsQuadPoissonBracketStep Q A H Δt zRef z₀ z₁` preserves `⟪c, z₁⟫_ℝ = ⟪c, z₀⟫_ℝ`. -/
theorem inner_eq_of_isQuadPoissonBracketStep {n : ℕ} {Q : Quadrature.UnitRule n}
    {A : W → W →L[ℝ] W →L[ℝ] ℝ} (hA : IsSkewSymmetricBracket A) {H : W → ℝ} {Δt : ℝ}
    {zRef z₀ z₁ c : W} (hc : IsBracketCasimirVec A zRef c)
    (hstep : IsQuadPoissonBracketStep Q A H Δt zRef z₀ z₁) :
    ⟪c, z₁⟫_ℝ = ⟪c, z₀⟫_ℝ := by
  have h1 := hstep c
  have hcas : A zRef c (quadAvfGrad Q H z₀ z₁) = 0 :=
    (isBracketCasimirVec_iff_left hA zRef c).mp hc (quadAvfGrad Q H z₀ z₁)
  rw [hcas, mul_zero, add_zero, inner_sub_right] at h1
  linarith

/-- **Quadratic Casimir invariance for the AVF Poisson integrator**: if `M (midpoint ℝ z₀ z₁) + b`
is a Casimir vector of `A` at `zRef`, then `IsPoissonBracketStep A H Δt zRef z₀ z₁` preserves
`(1 / 2) * ⟪z, M z⟫_ℝ + ⟪b, z⟫_ℝ + d₀`. -/
theorem quadratic_eq_of_isPoissonBracketStep_of_casimirVec {A : W → W →L[ℝ] W →L[ℝ] ℝ}
    (hA : IsSkewSymmetricBracket A) {H : W → ℝ} {M : W →L[ℝ] W}
    (hM : (M : W →ₗ[ℝ] W).IsSymmetric) (b : W) (d₀ Δt : ℝ) {zRef z₀ z₁ : W}
    (hc : IsBracketCasimirVec A zRef (M (midpoint ℝ z₀ z₁) + b))
    (hstep : IsPoissonBracketStep A H Δt zRef z₀ z₁) :
    (1 / 2 : ℝ) * ⟪z₁, M z₁⟫_ℝ + ⟪b, z₁⟫_ℝ + d₀ =
      (1 / 2 : ℝ) * ⟪z₀, M z₀⟫_ℝ + ⟪b, z₀⟫_ℝ + d₀ := by
  have h1 := hstep (M (midpoint ℝ z₀ z₁) + b)
  have hcas : A zRef (M (midpoint ℝ z₀ z₁) + b) (avfGrad H z₀ z₁) = 0 :=
    (isBracketCasimirVec_iff_left hA zRef _).mp hc (avfGrad H z₀ z₁)
  rw [hcas, mul_zero, add_zero] at h1
  have h2 := quadratic_sub_eq_inner_midpoint hM b d₀ z₀ z₁
  rw [h1] at h2
  exact sub_eq_zero.mp h2

/-- **Cohen–Hairer quadratic Casimir invariance for quadrature Poisson integrators**: for EVERY
unit quadrature rule `Q`, if `M (midpoint ℝ z₀ z₁) + b` is a Casimir vector of `A` at `zRef`,
then `IsQuadPoissonBracketStep Q A H Δt zRef z₀ z₁` preserves
`(1 / 2) * ⟪z, M z⟫_ℝ + ⟪b, z⟫_ℝ + d₀`. -/
theorem quadratic_eq_of_isQuadPoissonBracketStep_of_casimirVec {n : ℕ}
    {Q : Quadrature.UnitRule n} {A : W → W →L[ℝ] W →L[ℝ] ℝ} (hA : IsSkewSymmetricBracket A)
    {H : W → ℝ} {M : W →L[ℝ] W} (hM : (M : W →ₗ[ℝ] W).IsSymmetric) (b : W) (d₀ Δt : ℝ)
    {zRef z₀ z₁ : W} (hc : IsBracketCasimirVec A zRef (M (midpoint ℝ z₀ z₁) + b))
    (hstep : IsQuadPoissonBracketStep Q A H Δt zRef z₀ z₁) :
    (1 / 2 : ℝ) * ⟪z₁, M z₁⟫_ℝ + ⟪b, z₁⟫_ℝ + d₀ =
      (1 / 2 : ℝ) * ⟪z₀, M z₀⟫_ℝ + ⟪b, z₀⟫_ℝ + d₀ := by
  have h1 := hstep (M (midpoint ℝ z₀ z₁) + b)
  have hcas : A zRef (M (midpoint ℝ z₀ z₁) + b) (quadAvfGrad Q H z₀ z₁) = 0 :=
    (isBracketCasimirVec_iff_left hA zRef _).mp hc (quadAvfGrad Q H z₀ z₁)
  rw [hcas, mul_zero, add_zero] at h1
  have h2 := quadratic_sub_eq_inner_midpoint hM b d₀ z₀ z₁
  rw [h1] at h2
  exact sub_eq_zero.mp h2

/-- **Midpoint-frozen quadratic Casimir invariance**: when a state-dependent bracket `A` is
frozen at `zRef = midpoint ℝ z₀ z₁`, any quadratic Casimir `C` of `A` is preserved exactly by
`IsQuadPoissonBracketStep Q A H Δt (midpoint ℝ z₀ z₁) z₀ z₁`. -/
theorem quadratic_eq_of_isQuadPoissonBracketStep_midpoint_of_isBracketCasimir {n : ℕ}
    {Q : Quadrature.UnitRule n} {A : W → W →L[ℝ] W →L[ℝ] ℝ} (hA : IsSkewSymmetricBracket A)
    {H : W → ℝ} {M : W →L[ℝ] W} (hM : (M : W →ₗ[ℝ] W).IsSymmetric) (b : W) (d₀ Δt : ℝ)
    {z₀ z₁ : W}
    (hC : IsBracketCasimir A (fun x : W ↦ (1 / 2 : ℝ) * ⟪x, M x⟫_ℝ + ⟪b, x⟫_ℝ + d₀))
    (hstep : IsQuadPoissonBracketStep Q A H Δt (midpoint ℝ z₀ z₁) z₀ z₁) :
    (1 / 2 : ℝ) * ⟪z₁, M z₁⟫_ℝ + ⟪b, z₁⟫_ℝ + d₀ =
      (1 / 2 : ℝ) * ⟪z₀, M z₀⟫_ℝ + ⟪b, z₀⟫_ℝ + d₀ := by
  have hc := hC (midpoint ℝ z₀ z₁)
  rw [gradient_quadratic hM b d₀] at hc
  exact quadratic_eq_of_isQuadPoissonBracketStep_of_casimirVec hA hM b d₀ Δt hc hstep

/-- **Constant-bracket quadratic Casimir invariance**: when `A` is state-independent, any
quadratic Casimir of `A` is preserved by `IsQuadPoissonBracketStep Q A H Δt zRef z₀ z₁` for any
reference state `zRef`. -/
theorem quadratic_eq_of_isQuadPoissonBracketStep_constBracket_of_isBracketCasimir {n : ℕ}
    {Q : Quadrature.UnitRule n} {A : W → W →L[ℝ] W →L[ℝ] ℝ} (hA : IsSkewSymmetricBracket A)
    (hconst : ∀ z₁ z₂ : W, A z₁ = A z₂) {H : W → ℝ} {M : W →L[ℝ] W}
    (hM : (M : W →ₗ[ℝ] W).IsSymmetric) (b : W) (d₀ Δt : ℝ) {zRef z₀ z₁ : W}
    (hC : IsBracketCasimir A (fun x : W ↦ (1 / 2 : ℝ) * ⟪x, M x⟫_ℝ + ⟪b, x⟫_ℝ + d₀))
    (hstep : IsQuadPoissonBracketStep Q A H Δt zRef z₀ z₁) :
    (1 / 2 : ℝ) * ⟪z₁, M z₁⟫_ℝ + ⟪b, z₁⟫_ℝ + d₀ =
      (1 / 2 : ℝ) * ⟪z₀, M z₀⟫_ℝ + ⟪b, z₀⟫_ℝ + d₀ := by
  have hc : IsBracketCasimirVec A zRef (M (midpoint ℝ z₀ z₁) + b) := by
    have hcm := hC (midpoint ℝ z₀ z₁)
    rw [gradient_quadratic hM b d₀] at hcm
    intro w
    rw [hconst zRef (midpoint ℝ z₀ z₁)]
    exact hcm w
  exact quadratic_eq_of_isQuadPoissonBracketStep_of_casimirVec hA hM b d₀ Δt hc hstep

end CasimirConservation

/-! ### 5. Concrete `[Nontrivial]` Witnesses and Sharpness Barriers -/

section Witnesses

private noncomputable def planarSymplecticOp :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) 1) -
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 2) 1)

private lemma planarSymplecticOp_apply (v : EuclideanSpace ℝ (Fin 2)) :
    planarSymplecticOp v =
      v 1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
        v 0 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := rfl

private lemma inner_planarSymplecticOp_skew (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, planarSymplecticOp v⟫_ℝ = -⟪v, planarSymplecticOp u⟫_ℝ := by
  simp only [planarSymplecticOp_apply, inner_sub_right, real_inner_smul_right,
    EuclideanSpace.inner_single_right, conj_trivial]
  ring

private theorem isSkewSymmetricBracket_planarSymplecticOp :
    IsSkewSymmetricBracket (bracketOfOp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ planarSymplecticOp)) :=
  fun _ u v ↦ inner_planarSymplecticOp_skew u v

/-- Negative `[Nontrivial]` witness for `IsSkewSymmetricBracket`: the identity inner-product
bracket on `EuclideanSpace ℝ (Fin 2)` fails skew-symmetry. -/
theorem not_isSkewSymmetricBracket_id_plane :
    ¬ IsSkewSymmetricBracket
      (bracketOfOp (fun _ : EuclideanSpace ℝ (Fin 2) ↦
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) := by
  intro h
  have h0 := h 0 (EuclideanSpace.single (0 : Fin 2) 1) (EuclideanSpace.single (0 : Fin 2) 1)
  simp only [bracketOfOp_apply, ContinuousLinearMap.id_apply, EuclideanSpace.inner_single_left,
    map_one, one_mul, PiLp.single_apply, ↓reduceIte] at h0
  linarith

/-- Positive `1`-point Gauss–Legendre (implicit midpoint) witness on the planar harmonic
oscillator `H z = (1 / 2) ‖z‖²`: under the canonical skew-symmetric operator
`J₂(x₀, x₁) = (x₁, -x₀)`, advancing `z₀ = e₀` by `Δt = 2` produces `z₁ = e₁ ≠ z₀` with exact
energy conservation `H z₁ = H z₀`. -/
theorem harmonicOscillator_gaussLegendre_zero_witness :
    let H : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let z₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let z₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    ∃ J₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ v, J₂ v = v 1 • EuclideanSpace.single 0 1 - v 0 • EuclideanSpace.single 1 1) ∧
      IsSkewSymmetricBracket (bracketOfOp (fun _ ↦ J₂)) ∧
      z₁ ≠ z₀ ∧
      IsQuadPoissonBracketStep (Quadrature.gaussLegendreUnitRule 0)
        (bracketOfOp (fun _ ↦ J₂)) H 2 (midpoint ℝ z₀ z₁) z₀ z₁ ∧
      H z₁ = H z₀ := by
  intro H z₀ z₁
  let A := bracketOfOp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ planarSymplecticOp)
  have hne : z₁ ≠ z₀ := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [z₀, z₁] at h0
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 2), ∇ H x = x := fun x ↦ by
    simpa [H] using TauCeti.gradient_mul_norm_sq_add (1 : ℝ) 0 x
  have hstep : IsQuadPoissonBracketStep (Quadrature.gaussLegendreUnitRule 0) A H 2
      (midpoint ℝ z₀ z₁) z₀ z₁ := by
    rw [isQuadPoissonBracketStep_bracketOfOp_iff, quadAvfGrad_gaussLegendre_zero, hgrad]
    ext i
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    fin_cases i <;> simp [z₀, z₁, planarSymplecticOp_apply]
  have hE : H z₁ = H z₀ := by
    simp [H, z₀, z₁, PiLp.norm_single]
  exact ⟨planarSymplecticOp, planarSymplecticOp_apply,
    isSkewSymmetricBracket_planarSymplecticOp, hne, hstep, hE⟩

private lemma hasGradientAt_planarCubic (z : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 3 : ℝ) * (x 0) ^ 3 +
        (1 / 2 : ℝ) * (x 1) ^ 2)
      ((z 0) ^ 2 • EuclideanSpace.single (0 : Fin 2) 1 +
        z 1 • EuclideanSpace.single (1 : Fin 2) 1) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 3 : ℝ) * (x 0) ^ 3)
      ((z 0) ^ 2 • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) z := by
    have hp := (((hasDerivAt_id (z 0)).pow 3).const_mul (1 / 3 : ℝ)).hasFDerivAt.comp z
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    refine hp.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      EuclideanSpace.coe_proj, smul_apply, smul_eq_mul, id_eq]
    ring
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (x 1) ^ 2)
      (z 1 • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) z := by
    have hp := (((hasDerivAt_id (z 1)).pow 2).const_mul (1 / 2 : ℝ)).hasFDerivAt.comp z
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    refine hp.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      EuclideanSpace.coe_proj, smul_apply, smul_eq_mul, id_eq]
    ring
  refine (h0.add h1).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, inner_add_left, real_inner_smul_left,
    EuclideanSpace.inner_single_left, map_one, one_mul]

/-- Positive `2`-point Gauss–Legendre witness on the cubic Hamiltonian
`H(x, y) = (1 / 3) x³ + (1 / 2) y²`: with `Δt = 3`, `z₀ = (0, -5 / 6)`, `z₁ = (1, 1 / 6)`,
the `2`-point Gauss–Legendre Poisson integrator solves the step exactly with `z₁ ≠ z₀` and
preserves energy `H z₁ = H z₀ = 25 / 72`. -/
theorem cubicHamiltonian_gaussLegendre_one_witness :
    let H : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 3 : ℝ) * (z 0) ^ 3 +
      (1 / 2 : ℝ) * (z 1) ^ 2
    let z₀ : EuclideanSpace ℝ (Fin 2) := (-5 / 6 : ℝ) • EuclideanSpace.single 1 1
    let z₁ : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single 0 1 + (1 / 6 : ℝ) • EuclideanSpace.single 1 1
    ∃ J₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ v, J₂ v = v 1 • EuclideanSpace.single 0 1 - v 0 • EuclideanSpace.single 1 1) ∧
      IsSkewSymmetricBracket (bracketOfOp (fun _ ↦ J₂)) ∧
      z₁ ≠ z₀ ∧
      IsQuadPoissonBracketStep (Quadrature.gaussLegendreUnitRule 1)
        (bracketOfOp (fun _ ↦ J₂)) H 3 (midpoint ℝ z₀ z₁) z₀ z₁ ∧
      H z₁ = H z₀ := by
  intro H z₀ z₁
  let A := bracketOfOp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ planarSymplecticOp)
  have hne : z₁ ≠ z₀ := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [z₀, z₁] at h0
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 2),
      ∇ H x = (x 0) ^ 2 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1 :=
    fun x ↦ (hasGradientAt_planarCubic x).gradient
  have hquad_poly : ∃ g₀ g₁ g₂ : EuclideanSpace ℝ (Fin 2),
      ∀ s : ℝ, ∇ H (z₀ + s • (z₁ - z₀)) = g₀ + s • g₁ + s ^ 2 • g₂ := by
    refine ⟨(z₀ 0) ^ 2 • EuclideanSpace.single 0 1 + z₀ 1 • EuclideanSpace.single 1 1,
      (2 * z₀ 0 * (z₁ 0 - z₀ 0)) • EuclideanSpace.single 0 1 +
        (z₁ 1 - z₀ 1) • EuclideanSpace.single 1 1,
      ((z₁ 0 - z₀ 0) ^ 2) • EuclideanSpace.single 0 1, fun s ↦ ?_⟩
    rw [hgrad]
    ext i
    fin_cases i <;> simp only [Fin.isValue, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, PiLp.single_apply] <;> ring
  have hq_eq := quadAvfGrad_gaussLegendre_one_eq_avfGrad_of_deg_two hquad_poly
  have havf : avfGrad H z₀ z₁ =
      (1 / 3 : ℝ) • EuclideanSpace.single 0 1 + (-1 / 3 : ℝ) • EuclideanSpace.single 1 1 := by
    rw [avfGrad_def]
    have hpath : ∀ s : ℝ, ∇ H (z₀ + s • (z₁ - z₀)) =
        s ^ 2 • EuclideanSpace.single 0 1 + ((-5 / 6 : ℝ) + s) • EuclideanSpace.single 1 1 :=
      fun s ↦ by
        rw [hgrad]
        ext i
        fin_cases i <;> simp [z₀, z₁]; ring
    simp_rw [hpath]
    have hint0 : IntervalIntegrable (fun s : ℝ ↦ s ^ 2 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        MeasureTheory.volume 0 1 :=
      ((continuous_pow 2).smul continuous_const).intervalIntegrable 0 1
    have hint1 : IntervalIntegrable
        (fun s : ℝ ↦ ((-5 / 6 : ℝ) + s) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        MeasureTheory.volume 0 1 :=
      ((continuous_const.add continuous_id).smul continuous_const).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add hint0 hint1, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_smul_const, integral_pow,
      intervalIntegral.integral_add (f := fun _ : ℝ ↦ (-5 / 6 : ℝ)) (g := fun s : ℝ ↦ s)
        intervalIntegrable_const (continuous_id.intervalIntegrable 0 1),
      intervalIntegral.integral_const, integral_id]
    norm_num
  have hstep : IsQuadPoissonBracketStep (Quadrature.gaussLegendreUnitRule 1) A H 3
      (midpoint ℝ z₀ z₁) z₀ z₁ := by
    rw [isQuadPoissonBracketStep_bracketOfOp_iff, hq_eq, havf]
    ext i
    fin_cases i <;> simp [z₀, z₁, planarSymplecticOp_apply] <;> norm_num
  have hdiff : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ H (z₀ + s • (z₁ - z₀)) :=
    fun s _ ↦ (hasGradientAt_planarCubic _).differentiableAt
  have hE := energy_eq_of_isQuadPoissonBracketStep_gaussLegendre_one_deg_two
    isSkewSymmetricBracket_planarSymplecticOp hstep hdiff hquad_poly
  exact ⟨planarSymplecticOp, planarSymplecticOp_apply,
    isSkewSymmetricBracket_planarSymplecticOp, hne, hstep, hE⟩

/-- Sharpness counterexample: on the cubic Hamiltonian `H(x, y) = (1 / 3) x³ + (1 / 2) y²`,
the `1`-point Gauss–Legendre (implicit midpoint) integrator advances `z₀ = (0, 0)` to
`z₁ = (-2, 2)` at `Δt = 2`, failing energy conservation (`H z₁ = -2 / 3 ≠ 0 = H z₀`). -/
theorem cubicHamiltonian_gaussLegendre_zero_energy_drift :
    let H : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 3 : ℝ) * (z 0) ^ 3 +
      (1 / 2 : ℝ) * (z 1) ^ 2
    let z₀ : EuclideanSpace ℝ (Fin 2) := 0
    let z₁ : EuclideanSpace ℝ (Fin 2) :=
      (-2 : ℝ) • EuclideanSpace.single 0 1 + (2 : ℝ) • EuclideanSpace.single 1 1
    ∃ J₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ v, J₂ v = v 1 • EuclideanSpace.single 0 1 - v 0 • EuclideanSpace.single 1 1) ∧
      IsSkewSymmetricBracket (bracketOfOp (fun _ ↦ J₂)) ∧
      IsQuadPoissonBracketStep (Quadrature.gaussLegendreUnitRule 0)
        (bracketOfOp (fun _ ↦ J₂)) H 2 (midpoint ℝ z₀ z₁) z₀ z₁ ∧
      H z₁ ≠ H z₀ := by
  intro H z₀ z₁
  let A := bracketOfOp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ planarSymplecticOp)
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 2),
      ∇ H x = (x 0) ^ 2 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1 :=
    fun x ↦ (hasGradientAt_planarCubic x).gradient
  have hstep : IsQuadPoissonBracketStep (Quadrature.gaussLegendreUnitRule 0) A H 2
      (midpoint ℝ z₀ z₁) z₀ z₁ := by
    rw [isQuadPoissonBracketStep_bracketOfOp_iff, quadAvfGrad_gaussLegendre_zero, hgrad]
    ext i
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    fin_cases i <;> simp [z₀, z₁, planarSymplecticOp_apply]
  have hne : H z₁ ≠ H z₀ := by
    have hz0 : H z₀ = 0 := by simp [H, z₀]
    have hz1 : H z₁ = -2 / 3 := by
      simp only [H, z₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        Fin.isValue]
      norm_num
    rw [hz0, hz1]
    norm_num
  exact ⟨planarSymplecticOp, planarSymplecticOp_apply,
    isSkewSymmetricBracket_planarSymplecticOp, hstep, hne⟩

/-- Sharpness counterexample: dropping `IsSkewSymmetricBracket` breaks discrete energy
conservation even for exact `avfGrad` on the quadratic Hamiltonian `H z = (1 / 2) ‖z‖²`. -/
theorem nonSkewBracket_energy_drift :
    let H : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let A := bracketOfOp (fun _ : EuclideanSpace ℝ (Fin 2) ↦
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
    let z₀ : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • EuclideanSpace.single 0 1
    let z₁ : EuclideanSpace ℝ (Fin 2) := 0
    IsPoissonBracketStep A H 2 (midpoint ℝ z₀ z₁) z₀ z₁ ∧ H z₁ ≠ H z₀ := by
  intro H A z₀ z₁
  have hM : ((1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric :=
    fun _ _ ↦ rfl
  have havf : avfGrad H z₀ z₁ = midpoint ℝ z₀ z₁ := by
    simpa [H] using avfGrad_quadratic hM 0 0 z₀ z₁
  have hstep : IsPoissonBracketStep A H 2 (midpoint ℝ z₀ z₁) z₀ z₁ := by
    rw [isPoissonBracketStep_bracketOfOp_iff, havf, ContinuousLinearMap.id_apply,
      midpoint_eq_smul_add, invOf_eq_inv]
    ext i
    fin_cases i <;> simp [z₀, z₁]
  have hne : H z₁ ≠ H z₀ := by
    have hz0 : H z₀ = 2 := by
      simp [H, z₀, norm_smul, PiLp.norm_single]
      norm_num
    have hz1 : H z₁ = 0 := by simp [H, z₁]
    rw [hz0, hz1]
    norm_num
  exact ⟨hstep, hne⟩

private noncomputable def crossProductOp (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((z 1 • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) -
      z 2 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight
        (EuclideanSpace.single (0 : Fin 3) 1)) +
    ((z 2 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) -
      z 0 • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight
        (EuclideanSpace.single (1 : Fin 3) 1)) +
    ((z 0 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) -
      z 1 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight
        (EuclideanSpace.single (2 : Fin 3) 1))

private lemma crossProductOp_apply (z v : EuclideanSpace ℝ (Fin 3)) :
    crossProductOp z v =
      (z 1 * v 2 - z 2 * v 1) • EuclideanSpace.single (0 : Fin 3) 1 +
        (z 2 * v 0 - z 0 * v 2) • EuclideanSpace.single (1 : Fin 3) 1 +
        (z 0 * v 1 - z 1 * v 0) • EuclideanSpace.single (2 : Fin 3) 1 := rfl

private theorem isSkewSymmetricBracket_crossProductOp_and_casimir :
    IsSkewSymmetricBracket (bracketOfOp crossProductOp) ∧
      IsBracketCasimir (bracketOfOp crossProductOp)
        (fun z : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) := by
  have hskew : IsSkewSymmetricBracket (bracketOfOp crossProductOp) := fun z u v ↦ by
    simp only [bracketOfOp_apply, crossProductOp_apply, inner_add_right, real_inner_smul_right,
      EuclideanSpace.inner_single_right, conj_trivial]
    ring
  have hcas : IsBracketCasimir (bracketOfOp crossProductOp)
      (fun z : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) := by
    intro z w
    have hgrad : ∇ (fun x : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) z = z := by
      simpa using TauCeti.gradient_mul_norm_sq_add (1 : ℝ) 0 z
    rw [hgrad, bracketOfOp_apply]
    simp only [crossProductOp_apply, inner_add_right, real_inner_smul_right,
      EuclideanSpace.inner_single_right, conj_trivial]
    ring
  exact ⟨hskew, hcas⟩

private lemma gradient_coordZero_fin3 (x : EuclideanSpace ℝ (Fin 3)) :
    ∇ (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) x = EuclideanSpace.single 0 1 := by
  have hp : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0)
      (EuclideanSpace.single (0 : Fin 3) 1) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt).congr_fderiv ?_
    ext v
    simp [EuclideanSpace.inner_single_left]
  exact hp.gradient

/-- Positive state-dependent `3`-dimensional Casimir witness: under the cross-product bracket
frozen at `zRef = midpoint ℝ z₀ z₁`, `z₀ = e₂` advances to `z₁ = -e₁ ≠ z₀` for `H z = z 0`,
preserving the quadratic Casimir `C z = (1 / 2) ‖z‖²`. -/
theorem crossProduct_midpoint_casimir_witness :
    let H : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ z 0
    let C : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let z₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    let z₁ : EuclideanSpace ℝ (Fin 3) := -EuclideanSpace.single 1 1
    ∃ Jx : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ z v, Jx z v = (z 1 * v 2 - z 2 * v 1) • EuclideanSpace.single 0 1 +
          (z 2 * v 0 - z 0 * v 2) • EuclideanSpace.single 1 1 +
          (z 0 * v 1 - z 1 * v 0) • EuclideanSpace.single 2 1) ∧
      IsSkewSymmetricBracket (bracketOfOp Jx) ∧
      IsBracketCasimir (bracketOfOp Jx) C ∧
      z₁ ≠ z₀ ∧
      IsQuadPoissonBracketStep (Quadrature.gaussLegendreUnitRule 0) (bracketOfOp Jx) H 2
        (midpoint ℝ z₀ z₁) z₀ z₁ ∧
      C z₁ = C z₀ := by
  intro H C z₀ z₁
  let A := bracketOfOp crossProductOp
  have hne : z₁ ≠ z₀ := by
    intro heq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) heq
    simp [z₀, z₁] at h1
  have hstep : IsQuadPoissonBracketStep (Quadrature.gaussLegendreUnitRule 0) A H 2
      (midpoint ℝ z₀ z₁) z₀ z₁ := by
    rw [isQuadPoissonBracketStep_bracketOfOp_iff, quadAvfGrad_gaussLegendre_zero,
      gradient_coordZero_fin3]
    ext i
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    fin_cases i <;> simp [z₀, z₁, crossProductOp_apply]
  have hM : ((1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).IsSymmetric :=
    fun _ _ ↦ rfl
  have hCeq : C z₁ = C z₀ := by
    have hCquad :=
      quadratic_eq_of_isQuadPoissonBracketStep_midpoint_of_isBracketCasimir
        isSkewSymmetricBracket_crossProductOp_and_casimir.1 hM 0 0 2
        (by simpa [C, real_inner_self_eq_norm_sq] using
          isSkewSymmetricBracket_crossProductOp_and_casimir.2)
        hstep
    simpa [C, real_inner_self_eq_norm_sq] using hCquad
  exact ⟨crossProductOp, crossProductOp_apply,
    isSkewSymmetricBracket_crossProductOp_and_casimir.1,
    isSkewSymmetricBracket_crossProductOp_and_casimir.2, hne, hstep, hCeq⟩

/-- Sharpness counterexample for midpoint bracket freezing: freezing the state-dependent
cross-product bracket at `zRef = z₀` instead of `midpoint ℝ z₀ z₁` advances `z₀ = e₂` to
`z₁ = -e₁ + e₂` and violates quadratic Casimir conservation (`C z₁ = 1 ≠ 1 / 2 = C z₀`). -/
theorem crossProduct_leftFrozen_casimir_drift :
    let H : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ z 0
    let C : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let z₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    let z₁ : EuclideanSpace ℝ (Fin 3) := -EuclideanSpace.single 1 1 + EuclideanSpace.single 2 1
    ∃ Jx : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ z v, Jx z v = (z 1 * v 2 - z 2 * v 1) • EuclideanSpace.single 0 1 +
          (z 2 * v 0 - z 0 * v 2) • EuclideanSpace.single 1 1 +
          (z 0 * v 1 - z 1 * v 0) • EuclideanSpace.single 2 1) ∧
      IsSkewSymmetricBracket (bracketOfOp Jx) ∧
      IsBracketCasimir (bracketOfOp Jx) C ∧
      IsPoissonBracketStep (bracketOfOp Jx) H 1 z₀ z₀ z₁ ∧ C z₁ ≠ C z₀ := by
  intro H C z₀ z₁
  let A := bracketOfOp crossProductOp
  have havf : avfGrad H z₀ z₁ = EuclideanSpace.single 0 1 := by
    dsimp only [H]
    rw [avfGrad_def]
    simp_rw [gradient_coordZero_fin3]
    simp
  have hstep : IsPoissonBracketStep A H 1 z₀ z₀ z₁ := by
    rw [isPoissonBracketStep_bracketOfOp_iff, havf]
    ext i
    fin_cases i <;> simp [z₀, z₁, crossProductOp_apply]
  have hne : C z₁ ≠ C z₀ := by
    have hz0 : C z₀ = 1 / 2 := by
      simp [C, z₀, PiLp.norm_single]
    have hz1 : C z₁ = 1 := by
      have hnorm : ‖z₁‖ ^ 2 = 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [Fin.sum_univ_three, z₁, PiLp.single_apply]
        norm_num
      simp only [C, hnorm]
      norm_num
    rw [hz0, hz1]
    norm_num
  exact ⟨crossProductOp, crossProductOp_apply,
    isSkewSymmetricBracket_crossProductOp_and_casimir.1,
    isSkewSymmetricBracket_crossProductOp_and_casimir.2, hstep, hne⟩

end Witnesses

end NumericalAnalysis
