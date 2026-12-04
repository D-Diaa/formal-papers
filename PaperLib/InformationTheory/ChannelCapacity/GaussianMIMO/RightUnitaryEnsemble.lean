module

public import PaperLib.InformationTheory.ChannelCapacity.GaussianMIMO.Channel
public import PaperLib.Probability.FreeConvolution.VoiculescuTransform
public import PaperLib.Probability.RandomMatrix.UnitaryHaar
public import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPastur
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Right Unitarily Invariant MIMO Ensembles and Real-Axis Free $R$-Transforms

This module develops reusable foundations for random matrix ensembles arising in linear inverse
problems and multiple-input multiple-output (MIMO) wireless communications:

1. **Right unitarily invariant matrix ensembles**
   (`PaperLib.InformationTheory.IsRightUnitarilyInvariant`): invariance of a Borel measure on
   `Matrix nR nT ℂ` under right multiplication `H ↦ H * U` by arbitrary unitary matrices
   `U : Matrix.unitaryGroup nT ℂ`, including permutation-matrix invariance, closure under scalar
   rescaling, Haar-SVD ensembles `V ↦ A * Vᴴ`, and concrete witnesses for
   `PaperLib.InformationTheory.complexGaussianMatrixMeasure` and its scaled variants.
2. **Real-axis Cauchy and $R$-transform interface**
   (`PaperLib.InformationTheory.HasRealRTransform`): analytic continuation matching
   `ProbabilityTheory.rTransform` on inverted truncated Stolz cones with real trace `D` around `0`
   and limit `∫ x, x ∂ν` at `0`, uniqueness across overlapping connected components, Dirac
   evaluation, and explicit evaluation `R(ω) = ξ⁻¹ / (1 - ω)` for the `ξ⁻¹`-scaled
   Marchenko–Pastur law.

All theorems in this module are proved under standard Lean axioms.

## Main declarations

* `PaperLib.InformationTheory.IsRightUnitarilyInvariant`,
  `PaperLib.InformationTheory.isRightUnitarilyInvariant_complexGaussianMatrixMeasure`,
  `PaperLib.InformationTheory.isRightUnitarilyInvariant_map_mul_haar`: right unitary invariance
  predicate and Gaussian / Haar-SVD witnesses.
* `PaperLib.InformationTheory.HasRealRTransform`,
  `PaperLib.InformationTheory.HasRealRTransform.eqOn_connectedComponent`,
  `PaperLib.InformationTheory.hasRealRTransform_dirac`,
  `PaperLib.InformationTheory.hasRealRTransform_marchenkoPastur_map_div`: real-axis $R$-transform
  characterization, uniqueness, Dirac case, and `ξ⁻¹`-scaled Marchenko–Pastur law.

## References

* A. M. Tulino and S. Verdú, *Random Matrix Theory and Wireless Communications*, Found. Trends
  Commun. Inf. Theory **1** (2004), no. 1, 1–182.
* F. Hiai and D. Petz, *The Semicircle Law, Free Random Variables and Entropy*, Mathematical
  Surveys and Monographs, vol. 77, Amer. Math. Soc., 2000.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal Matrix NNReal Topology

namespace PaperLib.InformationTheory

/-! ### 1. Right Unitarily Invariant Matrix Ensembles -/

section RightUnitaryInvariance

private lemma measurable_smul_matrix {nR nT : Type*} (c : ℂ) :
    Measurable (fun H : Matrix nR nT ℂ ↦ c • H) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hij : Measurable (fun H : Matrix nR nT ℂ ↦ H i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  exact hij.const_mul c

private lemma measurable_mul_right_matrix {nR nT : Type*} [Fintype nT] (A : Matrix nT nT ℂ) :
    Measurable (fun H : Matrix nR nT ℂ ↦ H * A) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  simp only [Matrix.mul_apply]
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  have hik : Measurable (fun H : Matrix nR nT ℂ ↦ H i k) :=
    (measurable_pi_apply k).comp (measurable_pi_apply i)
  exact hik.mul_const (A k j)

variable {nR nT : Type*} [Fintype nT] [DecidableEq nT]

/-- A Borel measure `μ` on complex `nR × nT` matrices is *right unitarily invariant* if
pushing `μ` forward by right multiplication `H ↦ H * U` leaves `μ` unchanged for every unitary
matrix `U : Matrix.unitaryGroup nT ℂ`. -/
def IsRightUnitarilyInvariant (μ : Measure (Matrix nR nT ℂ)) : Prop :=
  ∀ U : Matrix.unitaryGroup nT ℂ, μ.map (fun H ↦ H * (U : Matrix nT nT ℂ)) = μ

/-- Definitional unfolding of `PaperLib.InformationTheory.IsRightUnitarilyInvariant`. -/
theorem isRightUnitarilyInvariant_def (μ : Measure (Matrix nR nT ℂ)) :
    IsRightUnitarilyInvariant μ =
      ∀ U : Matrix.unitaryGroup nT ℂ, μ.map (fun H ↦ H * (U : Matrix nT nT ℂ)) = μ := by
  rw [IsRightUnitarilyInvariant]

/-- Equivalence characterization of `PaperLib.InformationTheory.IsRightUnitarilyInvariant`. -/
@[grind =]
theorem isRightUnitarilyInvariant_iff (μ : Measure (Matrix nR nT ℂ)) :
    IsRightUnitarilyInvariant μ ↔
      ∀ U : Matrix.unitaryGroup nT ℂ, μ.map (fun H ↦ H * (U : Matrix nT nT ℂ)) = μ := by
  rw [isRightUnitarilyInvariant_def]

/-- Right multiplication by a unitary matrix preserves a right unitarily invariant measure. -/
theorem IsRightUnitarilyInvariant.map_mul_unitary {μ : Measure (Matrix nR nT ℂ)}
    (hμ : IsRightUnitarilyInvariant μ) (U : Matrix.unitaryGroup nT ℂ) :
    μ.map (fun H ↦ H * (U : Matrix nT nT ℂ)) = μ := hμ U

/-- Column permutation by `Matrix.permutationUnitary σ` preserves any right unitarily invariant
matrix measure. -/
theorem IsRightUnitarilyInvariant.map_mul_permutationUnitary {μ : Measure (Matrix nR nT ℂ)}
    (hμ : IsRightUnitarilyInvariant μ) (σ : Equiv.Perm nT) :
    μ.map (fun H ↦ H * (Matrix.permutationUnitary (R := ℂ) σ : Matrix nT nT ℂ)) = μ :=
  hμ (Matrix.permutationUnitary σ)

/-- Scalar multiplication commutes with right matrix multiplication and therefore preserves right
unitary invariance. -/
theorem isRightUnitarilyInvariant_map_smul {μ : Measure (Matrix nR nT ℂ)}
    (hμ : IsRightUnitarilyInvariant μ) (c : ℂ) :
    IsRightUnitarilyInvariant (μ.map (fun H : Matrix nR nT ℂ ↦ c • H)) := by
  intro U
  have hmc : Measurable (fun H : Matrix nR nT ℂ ↦ c • H) := measurable_smul_matrix c
  rw [Measure.map_map (measurable_mul_right_matrix (U : Matrix nT nT ℂ)) hmc]
  have hcomp :
      ((fun H : Matrix nR nT ℂ ↦ H * (U : Matrix nT nT ℂ)) ∘ fun H ↦ c • H) =
        (fun H : Matrix nR nT ℂ ↦ c • H) ∘ fun H ↦ H * (U : Matrix nT nT ℂ) := by
    ext H i j
    simp [Matrix.smul_mul]
  rw [hcomp, ← Measure.map_map hmc (measurable_mul_right_matrix (U : Matrix nT nT ℂ)), hμ U]

/-- For any deterministic `A : Matrix nR nT ℂ`, pushing `Matrix.unitaryHaarMeasure nT` forward
under `V ↦ A * Vᴴ` defines a right unitarily invariant matrix measure. -/
theorem isRightUnitarilyInvariant_map_mul_haar (A : Matrix nR nT ℂ) :
    IsRightUnitarilyInvariant
      ((Matrix.unitaryHaarMeasure nT).map
        (fun V : Matrix.unitaryGroup nT ℂ ↦ A * (V : Matrix nT nT ℂ)ᴴ)) := by
  intro U
  have hsub : Continuous (fun V : Matrix.unitaryGroup nT ℂ ↦ (V : Matrix nT nT ℂ)) :=
    continuous_subtype_val
  have hentry (a b : nT) :
      Continuous (fun V : Matrix.unitaryGroup nT ℂ ↦ (V : Matrix nT nT ℂ) a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp hsub)
  have hmeasV : Measurable
      (fun V : Matrix.unitaryGroup nT ℂ ↦ A * (V : Matrix nT nT ℂ)ᴴ) := by
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.measurable_sum _ fun k _ ↦
      (hentry j k).star.measurable.const_mul (A i k)
  rw [Measure.map_map (measurable_mul_right_matrix (U : Matrix nT nT ℂ)) hmeasV]
  have hUinv : ((U⁻¹ : Matrix.unitaryGroup nT ℂ) : Matrix nT nT ℂ)ᴴ =
      (U : Matrix nT nT ℂ) := by
    have h1 : ((U⁻¹ : Matrix.unitaryGroup nT ℂ) : Matrix nT nT ℂ) =
        star (U : Matrix nT nT ℂ) := rfl
    rw [h1, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  have hcomp :
      ((fun H : Matrix nR nT ℂ ↦ H * (U : Matrix nT nT ℂ)) ∘
        fun V : Matrix.unitaryGroup nT ℂ ↦ A * (V : Matrix nT nT ℂ)ᴴ) =
      (fun V : Matrix.unitaryGroup nT ℂ ↦ A * (V : Matrix nT nT ℂ)ᴴ) ∘
        fun V ↦ U⁻¹ * V := by
    ext V i j
    simp only [Function.comp_apply, Matrix.mul_assoc, Submonoid.coe_mul,
      Matrix.conjTranspose_mul, hUinv]
  rw [hcomp, ← Measure.map_map hmeasV (measurable_const_mul U⁻¹),
    (Matrix.measurePreserving_mul_left_unitaryHaarMeasure U⁻¹).map_eq]

private def matrixOfCurryMeasEquiv (nR nT : ℕ) :
    (Fin nR × Fin nT → ℂ) ≃ᵐ Matrix (Fin nR) (Fin nT) ℂ where
  toFun := Matrix.of ∘ Equiv.curry (Fin nR) (Fin nT) ℂ
  invFun G p := G p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    measurable_pi_apply (i, j)
  measurable_invFun := measurable_pi_iff.mpr fun p ↦
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)

/-- The standard i.i.d. complex Gaussian matrix ensemble
`PaperLib.InformationTheory.complexGaussianMatrixMeasure nR nT` is right unitarily invariant. -/
theorem isRightUnitarilyInvariant_complexGaussianMatrixMeasure (nR nT : ℕ) :
    IsRightUnitarilyInvariant (complexGaussianMatrixMeasure nR nT) := by
  intro U
  rw [complexGaussianMatrixMeasure_def]
  change ((TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin nR × Fin nT → ℂ) 1).map (matrixOfCurryMeasEquiv nR nT)).map
      (fun H ↦ H * (U : Matrix (Fin nT) (Fin nT) ℂ)) =
    (TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin nR × Fin nT → ℂ) 1).map (matrixOfCurryMeasEquiv nR nT)
  rw [Measure.map_map (measurable_mul_right_matrix (U : Matrix (Fin nT) (Fin nT) ℂ))
    (matrixOfCurryMeasEquiv nR nT).measurable]
  let L : Matrix (Fin nR × Fin nT) (Fin nR × Fin nT) ℂ :=
    Matrix.of fun p q ↦ if p.1 = q.1 then (U : Matrix (Fin nT) (Fin nT) ℂ) q.2 p.2 else 0
  have hL_act (z : Fin nR × Fin nT → ℂ) :
      matrixOfCurryMeasEquiv nR nT (L *ᵥ z + 0) =
        matrixOfCurryMeasEquiv nR nT z * (U : Matrix (Fin nT) (Fin nT) ℂ) := by
    ext i j
    simp only [matrixOfCurryMeasEquiv, Equiv.curry_apply, add_zero, Matrix.mul_apply, L]
    change ∑ k : Fin nR × Fin nT,
        (if i = k.1 then (U : Matrix (Fin nT) (Fin nT) ℂ) k.2 j else 0) * z k =
      ∑ x : Fin nT, z (i, x) * (U : Matrix (Fin nT) (Fin nT) ℂ) x j
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro i' _ hi'
      simp [hi'.symm]
    · simp
  have hcov : L * (1 : Matrix (Fin nR × Fin nT) (Fin nR × Fin nT) ℂ) * Lᴴ = 1 := by
    rw [Matrix.mul_one]
    ext p q
    rcases p with ⟨p₁, p₂⟩
    rcases q with ⟨q₁, q₂⟩
    simp only [L, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    by_cases hpq : p₁ = q₁
    · subst hpq
      rw [Finset.sum_eq_single p₁]
      · simp only [↓reduceIte]
        have hUU : ((U : Matrix (Fin nT) (Fin nT) ℂ)ᴴ * (U : Matrix (Fin nT) (Fin nT) ℂ))
            q₂ p₂ = (1 : Matrix (Fin nT) (Fin nT) ℂ) q₂ p₂ := by
          have h := Matrix.mem_unitaryGroup_iff'.mp U.2
          rw [Matrix.star_eq_conjTranspose] at h
          rw [h]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hUU
        have hsum : ∑ x : Fin nT, (U : Matrix (Fin nT) (Fin nT) ℂ) x p₂ *
            star ((U : Matrix (Fin nT) (Fin nT) ℂ) x q₂) =
            ∑ x : Fin nT, star ((U : Matrix (Fin nT) (Fin nT) ℂ) x q₂) *
              (U : Matrix (Fin nT) (Fin nT) ℂ) x p₂ :=
          Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
        rw [hsum, hUU]
        by_cases h2 : p₂ = q₂
        · simp [h2]
        · simp [Ne.symm h2, h2]
      · intro i' _ hi'
        simp [hi'.symm]
      · simp
    · have hne : (p₁, p₂) ≠ (q₁, q₂) := fun h ↦ hpq (congrArg Prod.fst h)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases h1 : p₁ = i
      · subst h1
        have hq : q₁ ≠ p₁ := Ne.symm hpq
        simp [hq]
      · simp [h1]
  have hmeas_aff : Measurable (fun z : Fin nR × Fin nT → ℂ ↦ L *ᵥ z + 0) :=
    measurable_pi_iff.mpr fun p ↦ by
      simp only [add_zero, Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum _ fun q _ ↦ measurable_const.mul (measurable_pi_apply q)
  have hcomp :
      (fun H ↦ H * (U : Matrix (Fin nT) (Fin nT) ℂ)) ∘ matrixOfCurryMeasEquiv nR nT =
        matrixOfCurryMeasEquiv nR nT ∘ fun z ↦ L *ᵥ z + 0 :=
    funext fun z ↦ (hL_act z).symm
  rw [hcomp, ← Measure.map_map (matrixOfCurryMeasEquiv nR nT).measurable hmeas_aff,
    TauCeti.Probability.map_affine_properComplexGaussianMeasure 0 Matrix.PosSemidef.one L 0,
    Matrix.mulVec_zero, add_zero, hcov]

/-- Scaled complex Gaussian channel matrices `c • H` form a right unitarily invariant
ensemble. -/
theorem isRightUnitarilyInvariant_scaledComplexGaussianMatrixMeasure
    (nR nT : ℕ) (c : ℂ) :
    IsRightUnitarilyInvariant
      ((complexGaussianMatrixMeasure nR nT).map (fun H ↦ c • H)) :=
  isRightUnitarilyInvariant_map_smul
    (isRightUnitarilyInvariant_complexGaussianMatrixMeasure nR nT) c

end RightUnitaryInvariance

/-! ### 2. Real-Axis $R$-Transform and Scaled Marchenko–Pastur Evaluation -/

section RealRTransform

/-- `HasRealRTransform ν R D` asserts that `R : ℝ → ℝ` is the real-axis branch on an open
neighborhood `D ⊆ ℝ` of `0` of the free $R$-transform of the probability measure `ν : Measure ℝ`:
1. `0 ∈ D`, `IsOpen D`, `x ↦ x` is `ν`-integrable, and `R ω → ∫ x, x ∂ν` as `ω → 0`;
2. `R` extends to a holomorphic function `Rℂ` on a connected open set `U ⊆ ℂ` with real trace
   `D`, agreeing with `ProbabilityTheory.rTransform ν` on an inverted truncated Stolz cone
   `1 / ω ∈ uhpTruncCone α β`. -/
def HasRealRTransform (ν : Measure ℝ) (R : ℝ → ℝ) (D : Set ℝ) : Prop :=
  (0 : ℝ) ∈ D ∧
  IsOpen D ∧
  Integrable (fun x : ℝ ↦ x) ν ∧
  Tendsto R (𝓝 (0 : ℝ)) (𝓝 (∫ x : ℝ, x ∂ν)) ∧
  ∃ (U : Set ℂ) (Rℂ : ℂ → ℂ),
    IsOpen U ∧ IsPreconnected U ∧
    (fun t : ℝ ↦ (t : ℂ)) ⁻¹' U = D ∧
    DifferentiableOn ℂ Rℂ U ∧
    (∀ ω ∈ D, Rℂ (ω : ℂ) = (R ω : ℂ)) ∧
    ∃ α > 0, ∃ β > 0, ∀ ω : ℂ,
      (1 / ω) ∈ ProbabilityTheory.uhpTruncCone α β →
        ω ∈ U ∧ Rℂ ω = ProbabilityTheory.rTransform ν ω

/-- Definitional unfolding of `PaperLib.InformationTheory.HasRealRTransform`. -/
theorem hasRealRTransform_def (ν : Measure ℝ) (R : ℝ → ℝ) (D : Set ℝ) :
    HasRealRTransform ν R D =
      ((0 : ℝ) ∈ D ∧
      IsOpen D ∧
      Integrable (fun x : ℝ ↦ x) ν ∧
      Tendsto R (𝓝 (0 : ℝ)) (𝓝 (∫ x : ℝ, x ∂ν)) ∧
      ∃ (U : Set ℂ) (Rℂ : ℂ → ℂ),
        IsOpen U ∧ IsPreconnected U ∧
        (fun t : ℝ ↦ (t : ℂ)) ⁻¹' U = D ∧
        DifferentiableOn ℂ Rℂ U ∧
        (∀ ω ∈ D, Rℂ (ω : ℂ) = (R ω : ℂ)) ∧
        ∃ α > 0, ∃ β > 0, ∀ ω : ℂ,
          (1 / ω) ∈ ProbabilityTheory.uhpTruncCone α β →
            ω ∈ U ∧ Rℂ ω = ProbabilityTheory.rTransform ν ω) := by
  rw [HasRealRTransform]

/-- Equivalence characterization of `PaperLib.InformationTheory.HasRealRTransform`. -/
@[grind =]
theorem hasRealRTransform_iff (ν : Measure ℝ) (R : ℝ → ℝ) (D : Set ℝ) :
    HasRealRTransform ν R D ↔
      ((0 : ℝ) ∈ D ∧
      IsOpen D ∧
      Integrable (fun x : ℝ ↦ x) ν ∧
      Tendsto R (𝓝 (0 : ℝ)) (𝓝 (∫ x : ℝ, x ∂ν)) ∧
      ∃ (U : Set ℂ) (Rℂ : ℂ → ℂ),
        IsOpen U ∧ IsPreconnected U ∧
        (fun t : ℝ ↦ (t : ℂ)) ⁻¹' U = D ∧
        DifferentiableOn ℂ Rℂ U ∧
        (∀ ω ∈ D, Rℂ (ω : ℂ) = (R ω : ℂ)) ∧
        ∃ α > 0, ∃ β > 0, ∀ ω : ℂ,
          (1 / ω) ∈ ProbabilityTheory.uhpTruncCone α β →
            ω ∈ U ∧ Rℂ ω = ProbabilityTheory.rTransform ν ω) := by
  rw [hasRealRTransform_def]

private lemma one_div_neg_mul_I_mem_uhpTruncCone {α β t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (htβ : t < β⁻¹) (hβ : 0 < β) :
    (1 / (-(t : ℂ) * Complex.I)) ∈ ProbabilityTheory.uhpTruncCone α β := by
  have h_eq : (1 / (-(t : ℂ) * Complex.I)) = ((t⁻¹ : ℝ) : ℂ) * Complex.I := by
    rw [one_div, neg_mul, inv_neg, mul_inv_rev, Complex.inv_I, neg_mul, neg_neg, mul_comm,
      ← Complex.ofReal_inv]
  rw [h_eq]
  exact ProbabilityTheory.mul_I_mem_uhpTruncCone hα (inv_pos.mpr ht)
    ((lt_inv_comm₀ ht hβ).mp htβ)

/-- Two real-axis $R$-transforms of the same measure `ν` agree on the connected component of `0`
inside `D₁ ∩ D₂`. -/
theorem HasRealRTransform.eqOn_connectedComponent {ν : Measure ℝ} {R₁ R₂ : ℝ → ℝ}
    {D₁ D₂ : Set ℝ} (h₁ : HasRealRTransform ν R₁ D₁) (h₂ : HasRealRTransform ν R₂ D₂) :
    Set.EqOn R₁ R₂ (connectedComponentIn (D₁ ∩ D₂) (0 : ℝ)) := by
  rcases h₁ with ⟨h0₁, _, _, _, U₁, Rℂ₁, hU₁_open, _, htrace₁, hdiff₁, hreal₁, α₁, hα₁, β₁,
    hβ₁, hr₁⟩
  rcases h₂ with ⟨h0₂, _, _, _, U₂, Rℂ₂, hU₂_open, _, htrace₂, hdiff₂, hreal₂, α₂, hα₂, β₂,
    _hβ₂, hr₂⟩
  have h0U : (0 : ℂ) ∈ U₁ ∩ U₂ := ⟨by simpa [← htrace₁] using h0₁, by simpa [← htrace₂] using h0₂⟩
  have hopenU : IsOpen (U₁ ∩ U₂) := hU₁_open.inter hU₂_open
  let V : Set ℂ := connectedComponentIn (U₁ ∩ U₂) (0 : ℂ)
  have hV_open : IsOpen V := hopenU.connectedComponentIn
  have hV_conn : IsPreconnected V := isPreconnected_connectedComponentIn
  have h0V : (0 : ℂ) ∈ V := mem_connectedComponentIn h0U
  have hV_sub : V ⊆ U₁ ∩ U₂ := connectedComponentIn_subset _ _
  let α : ℝ := min α₁ α₂
  let β : ℝ := max β₁ β₂
  have hα : 0 < α := lt_min hα₁ hα₂
  have hβ : 0 < β := lt_max_of_lt_left hβ₁
  have hfreq : ∃ᶠ ω in 𝓝[≠] (0 : ℂ), Rℂ₁ ω = Rℂ₂ ω := by
    rw [Filter.frequently_iff]
    intro S hS
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hS
    let t : ℝ := min (δ / 2) (β⁻¹ / 2)
    have ht_pos : 0 < t := lt_min (half_pos hδ) (half_pos (inv_pos.mpr hβ))
    have ht_lt_δ : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have ht_lt_β : t < β⁻¹ := (min_le_right _ _).trans_lt (half_lt_self (inv_pos.mpr hβ))
    let ω : ℂ := -(t : ℂ) * Complex.I
    have hω_ne : ω ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp only [ω, Complex.mul_im, Complex.neg_re, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.I_re, mul_zero, add_zero,
        Complex.zero_im] at him
      linarith
    have hω_ball : ω ∈ Metric.ball (0 : ℂ) δ := by
      rw [Metric.mem_ball, dist_zero_right,
        show ω = ((-t : ℝ) : ℂ) * Complex.I by simp [ω], norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos, Complex.norm_I, mul_one]
      exact ht_lt_δ
    have hcone : (1 / ω) ∈ ProbabilityTheory.uhpTruncCone α β :=
      one_div_neg_mul_I_mem_uhpTruncCone hα ht_pos ht_lt_β hβ
    have hcone₁ : (1 / ω) ∈ ProbabilityTheory.uhpTruncCone α₁ β₁ :=
      ProbabilityTheory.uhpTruncCone_mono (min_le_left _ _) (le_max_left _ _) hβ.le hcone
    have hcone₂ : (1 / ω) ∈ ProbabilityTheory.uhpTruncCone α₂ β₂ :=
      ProbabilityTheory.uhpTruncCone_mono (min_le_right _ _) (le_max_right _ _) hβ.le hcone
    refine ⟨ω, hball ⟨hω_ball, hω_ne⟩, ?_⟩
    rw [(hr₁ ω hcone₁).2, (hr₂ ω hcone₂).2]
  have heqV : Set.EqOn Rℂ₁ Rℂ₂ V :=
    ((hdiff₁.mono (hV_sub.trans inter_subset_left)).analyticOnNhd
      hV_open).eqOn_of_preconnected_of_frequently_eq
      ((hdiff₂.mono (hV_sub.trans inter_subset_right)).analyticOnNhd hV_open)
      hV_conn h0V hfreq
  intro x hx
  have hx_sub : x ∈ D₁ ∩ D₂ := connectedComponentIn_subset _ _ hx
  have hx_conn :
      IsPreconnected ((fun t : ℝ ↦ (t : ℂ)) '' connectedComponentIn (D₁ ∩ D₂) 0) :=
    (isPreconnected_connectedComponentIn).image _ Complex.continuous_ofReal.continuousOn
  have hx_subU : (fun t : ℝ ↦ (t : ℂ)) '' connectedComponentIn (D₁ ∩ D₂) 0 ⊆ U₁ ∩ U₂ := by
    rintro _ ⟨t, ht, rfl⟩
    have ht' := connectedComponentIn_subset _ _ ht
    exact ⟨by simpa [← htrace₁] using ht'.1, by simpa [← htrace₂] using ht'.2⟩
  have hx_inV : (x : ℂ) ∈ V :=
    hx_conn.subset_connectedComponentIn ⟨0, mem_connectedComponentIn ⟨h0₁, h0₂⟩, rfl⟩ hx_subU
      ⟨x, hx, rfl⟩
  have heqC := heqV hx_inV
  rw [hreal₁ x hx_sub.1, hreal₂ x hx_sub.2] at heqC
  exact_mod_cast heqC

/-- Two real-axis $R$-transforms of the same measure `ν` agree on any open interval `(a, b)`
containing `0` contained in `D₁ ∩ D₂`. -/
theorem HasRealRTransform.eq_of_mem_Ioo {ν : Measure ℝ} {R₁ R₂ : ℝ → ℝ} {D₁ D₂ : Set ℝ}
    (h₁ : HasRealRTransform ν R₁ D₁) (h₂ : HasRealRTransform ν R₂ D₂) {a b : ℝ}
    (ha : a < 0) (hb : 0 < b) (hsub : Ioo a b ⊆ D₁ ∩ D₂) {ω : ℝ} (hω : ω ∈ Ioo a b) :
    R₁ ω = R₂ ω := by
  have hconn : Ioo a b ⊆ connectedComponentIn (D₁ ∩ D₂) (0 : ℝ) :=
    (convex_Ioo a b).isPreconnected.subset_connectedComponentIn ⟨ha, hb⟩ hsub
  exact h₁.eqOn_connectedComponent h₂ (hconn hω)

/-- At `ω = 0`, any real-axis $R$-transform satisfying `HasRealRTransform ν R D` equals
`∫ x, x ∂ν`. -/
theorem HasRealRTransform.apply_zero {ν : Measure ℝ} {R : ℝ → ℝ} {D : Set ℝ}
    (h : HasRealRTransform ν R D) : R 0 = ∫ x : ℝ, x ∂ν := by
  rcases h with ⟨h0, hD_open, _, hlim, U, Rℂ, hU_open, _, htrace, hdiff, hreal, _⟩
  have h0U : (0 : ℂ) ∈ U := by simpa [← htrace] using h0
  have hcontℂ : ContinuousAt Rℂ 0 := (hdiff.differentiableAt (hU_open.mem_nhds h0U)).continuousAt
  have hcontR : ContinuousAt (fun t : ℝ ↦ Rℂ (t : ℂ)) 0 :=
    (by simpa using hcontℂ : ContinuousAt Rℂ ((0 : ℝ) : ℂ)).comp
      Complex.continuous_ofReal.continuousAt
  have hlimC : Tendsto (fun t : ℝ ↦ (R t : ℂ)) (𝓝 0) (𝓝 (R 0 : ℂ)) := by
    have hev : (fun t : ℝ ↦ Rℂ (t : ℂ)) =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ ↦ (R t : ℂ) := by
      filter_upwards [hD_open.mem_nhds h0] with t ht
      exact hreal t ht
    rw [← hreal 0 h0]
    exact hcontR.tendsto.congr' hev
  have hlimC' : Tendsto (fun t : ℝ ↦ (R t : ℂ)) (𝓝 0) (𝓝 ((∫ x : ℝ, x ∂ν : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hlim
  exact_mod_cast tendsto_nhds_unique hlimC hlimC'

/-- The real-axis $R$-transform of the Dirac point mass `Measure.dirac a` is the constant
function `fun _ ↦ a` on `Set.univ`. -/
theorem hasRealRTransform_dirac (a : ℝ) :
    HasRealRTransform (Measure.dirac a) (fun _ ↦ a) Set.univ := by
  refine ⟨mem_univ 0, isOpen_univ, integrable_dirac (by simp), ?_, Set.univ, fun _ ↦ (a : ℂ),
    isOpen_univ, isPreconnected_univ, by ext; simp, differentiableOn_const _, fun _ _ ↦ rfl,
    1, one_pos, 4 * |a| + 1, by positivity, fun ω hω ↦ ⟨mem_univ ω, ?_⟩⟩
  · simp [integral_dirac]
  · have hcone := ProbabilityTheory.mem_uhpTruncCone_iff.mp hω
    rw [ProbabilityTheory.rTransform_def,
      ProbabilityTheory.voiculescuTransform_dirac a (lt_trans (by positivity) hcone.1)
        (by linarith [abs_nonneg a, hcone.1])]

private lemma marchenkoPasturStieltjes_eq_neg_inv_of_large {ξ t : ℝ} (hξ : 0 < ξ)
    (ht : 2 * (1 + ξ⁻¹) < t) :
    ProbabilityTheory.marchenkoPasturStieltjes ξ (ξ * (t + ξ⁻¹ / (1 - t⁻¹))) =
      -(ξ⁻¹ * t⁻¹) := by
  have ht1 : 1 < t := by
    have : 0 < ξ⁻¹ := inv_pos.mpr hξ
    linarith
  have ht_pos : 0 < t := zero_lt_one.trans ht1
  have ht_ne : t ≠ 0 := ht_pos.ne'
  have h1t_pos : 0 < 1 - t⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ ht1)
  set w : ℝ := t⁻¹
  have hw_pos : 0 < w := inv_pos.mpr ht_pos
  have hw_lt : w < (2 * (1 + ξ⁻¹))⁻¹ := by
    change t⁻¹ < (2 * (1 + ξ⁻¹))⁻¹
    exact inv_strictAnti₀ (by positivity) ht
  set z : ℝ := ξ * (t + ξ⁻¹ / (1 - w))
  have hzt : z = (ξ + (1 - ξ) * w) / (w * (1 - w)) := by
    dsimp [z, w]; field_simp [ht_ne, h1t_pos.ne']; ring
  have hrad_poly :
      (z - ProbabilityTheory.marchenkoPasturLowerEdge ξ) *
          (z - ProbabilityTheory.marchenkoPasturUpperEdge ξ) =
        ((1 - 2 * w + (1 - ξ⁻¹) * w ^ 2) * ξ / (w * (1 - w))) ^ 2 := by
    rw [ProbabilityTheory.sub_marchenkoPasturLowerEdge_mul_sub_marchenkoPasturUpperEdge hξ.le, hzt]
    field_simp [w, h1t_pos.ne', hξ.ne']
    ring
  have hnum_pos : 0 < 1 - 2 * w + (1 - ξ⁻¹) * w ^ 2 := by
    have hpos2 : 0 < 2 * (1 + ξ⁻¹) := by positivity
    have h1 : (2 * (1 + ξ⁻¹)) * w < 1 :=
      (mul_lt_mul_of_pos_left hw_lt hpos2).trans_eq (mul_inv_cancel₀ hpos2.ne')
    have h2 : (2 + ξ⁻¹) * w < 1 := by nlinarith [inv_pos.mpr hξ, hw_pos]
    have hw_half : w < 1 / 2 := hw_lt.trans_le (by
      rw [one_div, inv_le_inv₀ (by positivity) (by norm_num)]
      linarith [inv_pos.mpr hξ])
    have hw2 : w ^ 2 ≤ w := by nlinarith [sq_nonneg w]
    nlinarith [inv_pos.mpr hξ, hw_pos, hw2, h2]
  have hrad_pos : 0 ≤ (1 - 2 * w + (1 - ξ⁻¹) * w ^ 2) * ξ / (w * (1 - w)) := by positivity
  have hden : ξ - ξ * w + w ≠ 0 := by nlinarith
  have hden' : ξ + (1 - ξ) * w ≠ 0 := fun h ↦ hden (by linear_combination h)
  rw [ProbabilityTheory.marchenkoPasturStieltjes_of_ne_zero hξ.ne', hrad_poly,
    Real.sqrt_sq hrad_pos, hzt]
  have hw_ne : w ≠ 0 := hw_pos.ne'
  have h1w_ne : 1 - w ≠ 0 := h1t_pos.ne'
  field_simp [hξ.ne', hw_ne, h1w_ne, hden, hden']
  ring

/-- The real-axis $R$-transform of the `ξ⁻¹`-scaled Marchenko–Pastur law
`(ProbabilityTheory.marchenkoPasturMeasure ξ).map (fun x ↦ ξ⁻¹ * x)` is `R(ω) = ξ⁻¹ / (1 - ω)`
on `Set.Iio 1` (`0 < ξ`). -/
theorem hasRealRTransform_marchenkoPastur_map_div {ξ : ℝ} (hξ : 0 < ξ) :
    HasRealRTransform
      ((ProbabilityTheory.marchenkoPasturMeasure ξ).map (fun x : ℝ ↦ ξ⁻¹ * x))
      (fun ω : ℝ ↦ ξ⁻¹ / (1 - ω)) (Set.Iio (1 : ℝ)) := by
  let ν : Measure ℝ :=
    (ProbabilityTheory.marchenkoPasturMeasure ξ).map (fun x : ℝ ↦ ξ⁻¹ * x)
  have hprob_mp : IsProbabilityMeasure (ProbabilityTheory.marchenkoPasturMeasure ξ) :=
    ProbabilityTheory.isProbabilityMeasure_marchenkoPasturMeasure hξ.le
  have hprob_ν : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply (measurable_const_mul ξ⁻¹) .univ]; simp⟩
  have hint_id : Integrable (fun x : ℝ ↦ x) ν := by
    dsimp only [ν]
    rw [integrable_map_measure (by fun_prop) (measurable_const_mul ξ⁻¹).aemeasurable]
    exact (ProbabilityTheory.integrable_id_marchenkoPasturMeasure ξ).const_mul ξ⁻¹
  have hmean : ∫ x : ℝ, x ∂ν = ξ⁻¹ := by
    dsimp only [ν]
    rw [integral_map (measurable_const_mul ξ⁻¹).aemeasurable (by fun_prop), integral_const_mul,
      ProbabilityTheory.integral_id_marchenkoPasturMeasure hξ.le, mul_one]
  have hlim : Tendsto (fun ω : ℝ ↦ ξ⁻¹ / (1 - ω)) (𝓝 (0 : ℝ)) (𝓝 (∫ x : ℝ, x ∂ν)) := by
    rw [hmean]
    have hcont : ContinuousAt (fun ω : ℝ ↦ ξ⁻¹ / (1 - ω)) 0 :=
      continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)
    simpa using hcont.tendsto
  let U : Set ℂ := {ω : ℂ | ω.re < 1}
  let Rℂ : ℂ → ℂ := fun ω ↦ (ξ⁻¹ : ℂ) / (1 - ω)
  have hU_open : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
  have hU_conv : Convex ℝ U := by
    intro z hz w hw a b ha hb hab
    simp only [U, Set.mem_ofPred_eq, Complex.real_smul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hz hw ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab; simp [hab, hw]
    · rcases eq_or_lt_of_le hb with rfl | hb'
      · simp only [add_zero] at hab; simp [hab, hz]
      · have _h1 : a * (1 : ℝ) + b * (1 : ℝ) = 1 := by linear_combination 1 * hab
        nlinarith [mul_lt_mul_of_pos_left hz ha', mul_lt_mul_of_pos_left hw hb']
  have hdiff_Rℂ : DifferentiableOn ℂ Rℂ U := by
    intro ω hω
    refine ((differentiableAt_const _).div ((differentiableAt_const _).sub differentiableAt_id)
      fun h0 ↦ ?_).differentiableWithinAt
    have hre : (1 - ω).re = 0 := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, sub_eq_zero] at hre
    linarith [show ω.re < 1 from hω]
  let H : ℂ → ℂ := fun z ↦ z + (ξ⁻¹ : ℂ) / (1 - z⁻¹)
  let aUpper : ℝ := ξ⁻¹ * ProbabilityTheory.marchenkoPasturUpperEdge ξ
  let B : ℝ := Real.sqrt ξ⁻¹ + 1
  let T : ℝ := 2 * (1 + ξ⁻¹)
  have haUpper_le_T : aUpper ≤ T := by
    have h1 : ProbabilityTheory.marchenkoPasturUpperEdge ξ ≤ 2 * (1 + ξ) := by
      rw [ProbabilityTheory.marchenkoPasturUpperEdge_eq_of_nonneg hξ.le]
      nlinarith [sq_nonneg (1 - Real.sqrt ξ), Real.sq_sqrt hξ.le]
    dsimp [aUpper, T]
    calc ξ⁻¹ * ProbabilityTheory.marchenkoPasturUpperEdge ξ
        ≤ ξ⁻¹ * (2 * (1 + ξ)) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hξ.le)
      _ = 2 * (1 + ξ⁻¹) := by field_simp [hξ.ne']; ring
  have hsupp_sub : ν.support ⊆ Icc 0 aUpper := by
    have hzero : ν (Icc 0 aUpper)ᶜ = 0 := by
      have hae_mp := ProbabilityTheory.ae_mem_Icc_marchenkoPasturMeasure ξ
      rw [ae_iff] at hae_mp
      have hpre : (fun x : ℝ ↦ ξ⁻¹ * x) ⁻¹' (Icc 0 aUpper)ᶜ ⊆
          (Icc 0 (ProbabilityTheory.marchenkoPasturUpperEdge ξ))ᶜ := by
        intro x hx hmem
        apply hx
        exact ⟨mul_nonneg (inv_nonneg.mpr hξ.le) hmem.1,
          mul_le_mul_of_nonneg_left hmem.2 (inv_nonneg.mpr hξ.le)⟩
      dsimp only [ν]
      rw [Measure.map_apply (measurable_const_mul ξ⁻¹) measurableSet_Icc.compl]
      exact le_antisymm ((measure_mono hpre).trans (le_of_eq hae_mp)) bot_le
    intro x hx
    by_contra hxF
    exact (Measure.notMem_support_iff_exists.mpr
      ⟨(Icc 0 aUpper)ᶜ, isClosed_Icc.isOpen_compl.mem_nhds hxF, hzero⟩) hx
  let W : Set ℂ := {w : ℂ | 0 < w.im ∨ aUpper < w.re}
  have hW_sub : W ⊆ (Complex.ofReal '' ν.support)ᶜ := by
    intro w hw ⟨r, hr, hrw⟩
    have hr_icc := hsupp_sub hr
    rw [← hrw] at hw
    rcases hw with him | hre
    · simp at him
    · simp only [Complex.ofReal_re] at hre
      linarith [hr_icc.2]
  let A₁ : Set ℂ := {z : ℂ | B + 1 < z.im}
  let A₂ : Set ℂ := {z : ℂ | T < z.re}
  let Ω₀ : Set ℂ := A₁ ∪ A₂
  have hA₁_open : IsOpen A₁ := isOpen_lt continuous_const Complex.continuous_im
  have hA₂_open : IsOpen A₂ := isOpen_lt continuous_const Complex.continuous_re
  have hΩ₀_open : IsOpen Ω₀ := hA₁_open.union hA₂_open
  have hA₁_conv : Convex ℝ A₁ := by
    intro z hz w hw a b ha hb hab
    simp only [A₁, Set.mem_ofPred_eq, Complex.real_smul, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hz hw ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab; simp [hab, hw]
    · rcases eq_or_lt_of_le hb with rfl | hb'
      · simp only [add_zero] at hab; simp [hab, hz]
      · have hB : a * (B + 1) + b * (B + 1) = B + 1 := by linear_combination (B + 1) * hab
        nlinarith [mul_lt_mul_of_pos_left hz ha', mul_lt_mul_of_pos_left hw hb']
  have hA₂_conv : Convex ℝ A₂ := by
    intro z hz w hw a b ha hb hab
    simp only [A₂, Set.mem_ofPred_eq, Complex.real_smul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hz hw ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab; simp [hab, hw]
    · rcases eq_or_lt_of_le hb with rfl | hb'
      · simp only [add_zero] at hab; simp [hab, hz]
      · have hT : a * T + b * T = T := by linear_combination T * hab
        nlinarith [mul_lt_mul_of_pos_left hz ha', mul_lt_mul_of_pos_left hw hb']
  have hΩ₀_conn : IsPreconnected Ω₀ := by
    refine hA₁_conv.isPreconnected.union' ?_ hA₂_conv.isPreconnected
    refine ⟨((T + 1 : ℝ) : ℂ) + ((B + 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
    · simp [A₁]
    · simp [A₂]
  have hΩ₀_ne : ∀ z ∈ Ω₀, z ≠ 0 ∧ z ≠ 1 ∧ 1 - z⁻¹ ≠ 0 := by
    intro z hz
    have h01 : z ≠ 0 ∧ z ≠ 1 := by
      rcases hz with h1 | h2
      · have him : 1 < z.im := by
          have : 0 ≤ Real.sqrt ξ⁻¹ := Real.sqrt_nonneg _
          linarith [show B + 1 < z.im from h1]
        exact ⟨fun h ↦ by simp [h] at him; linarith, fun h ↦ by simp [h] at him; linarith⟩
      · have hre : 2 < z.re := by
          have : 0 < ξ⁻¹ := inv_pos.mpr hξ
          linarith [show T < z.re from h2]
        exact ⟨fun h ↦ by rw [h, Complex.zero_re] at hre; linarith,
          fun h ↦ by rw [h, Complex.one_re] at hre; linarith⟩
    refine ⟨h01.1, h01.2, fun h0 ↦ h01.2 (inv_eq_one.mp (sub_eq_zero.mp h0).symm)⟩
  have hH_eq_form {z : ℂ} (hz : z ∈ Ω₀) :
      H z = z + (ξ⁻¹ : ℂ) + (ξ⁻¹ : ℂ) * (z - 1)⁻¹ := by
    obtain ⟨hz0, hz1, hsub⟩ := hΩ₀_ne z hz
    dsimp [H]
    field_simp [hz0, sub_ne_zero.mpr hz1, hsub]
    ring
  have hH_mapsTo : MapsTo H Ω₀ W := by
    intro z hz
    rw [hH_eq_form hz]
    obtain ⟨_, hz1, _⟩ := hΩ₀_ne z hz
    have hz1_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hns_pos : 0 < Complex.normSq (z - 1) := Complex.normSq_pos.mpr hz1_ne
    rcases hz with h1 | h2
    · left
      have hBpos : 0 < z.im := by
        have : 0 ≤ Real.sqrt ξ⁻¹ := Real.sqrt_nonneg _
        linarith [show B + 1 < z.im from h1]
      have hsq : ξ⁻¹ < Complex.normSq (z - 1) := by
        have him_lt : Real.sqrt ξ⁻¹ < z.im := by linarith [show B + 1 < z.im from h1]
        have hsq_lt : ξ⁻¹ < z.im ^ 2 := by
          have h1' := Real.sq_sqrt (inv_nonneg.mpr hξ.le)
          nlinarith [Real.sqrt_nonneg ξ⁻¹]
        have hns : Complex.normSq (z - 1) = (z.re - 1) ^ 2 + z.im ^ 2 := by
          simp [Complex.normSq_apply, sq]
        nlinarith [sq_nonneg (z.re - 1)]
      have him_eq : (z + (ξ⁻¹ : ℂ) + (ξ⁻¹ : ℂ) * (z - 1)⁻¹).im =
          z.im * (1 - ξ⁻¹ / Complex.normSq (z - 1)) := by
        rw [← Complex.ofReal_inv, Complex.add_im, Complex.add_im, Complex.ofReal_im, add_zero,
          Complex.im_ofReal_mul, Complex.inv_im, Complex.sub_im, Complex.one_im, sub_zero]
        ring
      rw [him_eq]
      exact mul_pos hBpos (sub_pos.mpr ((div_lt_one hns_pos).mpr hsq))
    · right
      have hz_re_gt : 1 < z.re := by
        have : 0 < ξ⁻¹ := inv_pos.mpr hξ
        linarith [show T < z.re from h2]
      have hre_eq : (z + (ξ⁻¹ : ℂ) + (ξ⁻¹ : ℂ) * (z - 1)⁻¹).re =
          z.re + ξ⁻¹ + ξ⁻¹ * ((z.re - 1) / Complex.normSq (z - 1)) := by
        rw [← Complex.ofReal_inv, Complex.add_re, Complex.add_re, Complex.ofReal_re,
          Complex.re_ofReal_mul, Complex.inv_re, Complex.sub_re, Complex.one_re]
      rw [hre_eq]
      have hinv_pos : 0 < ξ⁻¹ := inv_pos.mpr hξ
      have hterm_pos : 0 < ξ⁻¹ * ((z.re - 1) / Complex.normSq (z - 1)) :=
        mul_pos hinv_pos (div_pos (sub_pos.mpr hz_re_gt) hns_pos)
      have hT_lt : T < z.re := h2
      linarith
  have hH_diff_Ω₀ : DifferentiableOn ℂ H Ω₀ := by
    intro z hz
    obtain ⟨hz0, _, hsub⟩ := hΩ₀_ne z hz
    exact (differentiableAt_id.add ((differentiableAt_const _).div
      ((differentiableAt_const _).sub (differentiableAt_inv hz0))
      hsub)).differentiableWithinAt
  have hG_diff : DifferentiableOn ℂ (PaperLib.ProbabilityTheory.cauchyTransform ν) W := by
    intro w hw
    have hnot : w ∉ algebraMap ℝ ℂ '' ν.support := fun hmem ↦ hW_sub hw (by simpa using hmem)
    have hd := (MeasureTheory.hasDerivAt_resolventTransform (μ := ν) w hnot).neg
    have hEq : PaperLib.ProbabilityTheory.cauchyTransform ν = -MeasureTheory.resolventTransform ν :=
      funext (PaperLib.ProbabilityTheory.cauchyTransform_def ν)
    rw [hEq]
    exact hd.differentiableAt.differentiableWithinAt
  have hLHS_an : AnalyticOnNhd ℂ (fun z ↦ PaperLib.ProbabilityTheory.cauchyTransform ν (H z)) Ω₀ :=
    DifferentiableOn.analyticOnNhd (hG_diff.comp hH_diff_Ω₀ hH_mapsTo) hΩ₀_open
  have hRHS_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ z⁻¹) Ω₀ := by
    refine DifferentiableOn.analyticOnNhd ?_ hΩ₀_open
    intro z hz
    exact (differentiableAt_inv (hΩ₀_ne z hz).1).differentiableWithinAt
  have hreal_match : ∀ t : ℝ, T < t →
      PaperLib.ProbabilityTheory.cauchyTransform ν (H (t : ℂ)) = (t : ℂ)⁻¹ := by
    intro t ht
    have ht_pos : 0 < t := lt_trans (by positivity) ht
    have ht1 : 1 < t := by
      have : 0 < ξ⁻¹ := inv_pos.mpr hξ
      linarith
    have h1t_ne : 1 - t⁻¹ ≠ 0 := (sub_pos.mpr (inv_lt_one_of_one_lt₀ ht1)).ne'
    have hHt_eq : H (t : ℂ) = ((ξ⁻¹ * (ξ * (t + ξ⁻¹ / (1 - t⁻¹))) : ℝ) : ℂ) := by
      dsimp [H]
      have hreal : t + ξ⁻¹ / (1 - t⁻¹) = ξ⁻¹ * (ξ * (t + ξ⁻¹ / (1 - t⁻¹))) := by
        field_simp [hξ.ne', h1t_ne]
      exact_mod_cast hreal
    have harg_gt : ProbabilityTheory.marchenkoPasturUpperEdge ξ <
        ξ * (t + ξ⁻¹ / (1 - t⁻¹)) := by
      have h2 : ProbabilityTheory.marchenkoPasturUpperEdge ξ ≤ 2 * (1 + ξ) := by
        rw [ProbabilityTheory.marchenkoPasturUpperEdge_eq_of_nonneg hξ.le]
        nlinarith [sq_nonneg (1 - Real.sqrt ξ), Real.sq_sqrt hξ.le]
      have hterm : 0 < ξ⁻¹ / (1 - t⁻¹) := div_pos (inv_pos.mpr hξ)
        (sub_pos.mpr (inv_lt_one_of_one_lt₀ ht1))
      have hmul : 2 * (1 + ξ) < ξ * t := by
        have := mul_lt_mul_of_pos_left ht hξ
        calc 2 * (1 + ξ) = ξ * (2 * (1 + ξ⁻¹)) := by field_simp [hξ.ne']; ring
          _ < ξ * t := this
      nlinarith
    rw [hHt_eq]
    dsimp only [ν]
    rw [PaperLib.ProbabilityTheory.cauchyTransform_map_mul _ (inv_ne_zero hξ.ne')]
    have hdiv : ((ξ⁻¹ * (ξ * (t + ξ⁻¹ / (1 - t⁻¹))) : ℝ) : ℂ) / ((ξ⁻¹ : ℝ) : ℂ) =
        ((ξ * (t + ξ⁻¹ / (1 - t⁻¹)) : ℝ) : ℂ) := by
      push_cast
      field_simp [hξ.ne']
    rw [Complex.ofReal_inv, ← Complex.ofReal_inv ξ, hdiv,
      PaperLib.ProbabilityTheory.cauchyTransform_def]
    have hres_real : MeasureTheory.resolventTransform
        (ProbabilityTheory.marchenkoPasturMeasure ξ) ((ξ * (t + ξ⁻¹ / (1 - t⁻¹)) : ℝ) : ℂ) =
        ((MeasureTheory.resolventTransform (ProbabilityTheory.marchenkoPasturMeasure ξ)
          (ξ * (t + ξ⁻¹ / (1 - t⁻¹))) : ℝ) : ℂ) := by
      rw [MeasureTheory.resolventTransform_apply, MeasureTheory.resolventTransform_apply,
        ← integral_complex_ofReal]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [resolvent, Ring.inverse_eq_inv]
      push_cast
      rfl
    rw [hres_real, ProbabilityTheory.resolventTransform_marchenkoPasturMeasure_eq hξ.le harg_gt,
      marchenkoPasturStieltjes_eq_neg_inv_of_large hξ ht]
    push_cast
    field_simp [hξ.ne', ht_pos.ne']
  have hz₀_mem : ((T + 1 : ℝ) : ℂ) ∈ Ω₀ := Or.inr (by simp [A₂])
  have hfreq_Ω₀ :
      ∃ᶠ z in 𝓝[≠] ((T + 1 : ℝ) : ℂ),
        PaperLib.ProbabilityTheory.cauchyTransform ν (H z) = z⁻¹ := by
    rw [Filter.frequently_iff]
    intro S hS
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hS
    let t : ℝ := T + 1 + min (δ / 2) 1
    have ht_gt : T < t := by
      have : 0 < min (δ / 2) 1 := lt_min (half_pos hδ) one_pos
      linarith
    have hne : (t : ℂ) ≠ ((T + 1 : ℝ) : ℂ) := by
      intro h
      have hre := congrArg Complex.re h
      simp only [Complex.ofReal_re] at hre
      have : 0 < min (δ / 2) 1 := lt_min (half_pos hδ) one_pos
      linarith
    have hmem_ball : (t : ℂ) ∈ Metric.ball ((T + 1 : ℝ) : ℂ) δ := by
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, show t - (T + 1) = min (δ / 2) 1 by ring,
        abs_of_pos (lt_min (half_pos hδ) one_pos)]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    exact ⟨(t : ℂ), hball ⟨hmem_ball, hne⟩, hreal_match t ht_gt⟩
  have heq_Ω₀ :
      Set.EqOn (fun z ↦ PaperLib.ProbabilityTheory.cauchyTransform ν (H z)) (fun z ↦ z⁻¹) Ω₀ :=
    hLHS_an.eqOn_of_preconnected_of_frequently_eq hRHS_an hΩ₀_conn hz₀_mem hfreq_Ω₀
  have hH_diff_cone : DifferentiableOn ℂ H (ProbabilityTheory.uhpTruncCone 1 (B + 1)) :=
    hH_diff_Ω₀.mono fun z hz ↦ Or.inl (ProbabilityTheory.mem_uhpTruncCone_iff.mp hz).1
  have hH_recip : ∀ z ∈ ProbabilityTheory.uhpTruncCone 1 (B + 1),
      PaperLib.ProbabilityTheory.recipCauchyTransform ν (H z) = z := by
    intro z hz
    have hzΩ : z ∈ Ω₀ := Or.inl (ProbabilityTheory.mem_uhpTruncCone_iff.mp hz).1
    have hgz : PaperLib.ProbabilityTheory.cauchyTransform ν (H z) = z⁻¹ := heq_Ω₀ hzΩ
    rw [PaperLib.ProbabilityTheory.recipCauchyTransform_def, hgz, inv_inv]
  have hH_lim : Tendsto (fun y : ℝ ↦ H ((y : ℂ) * Complex.I) / ((y : ℂ) * Complex.I))
      atTop (𝓝 1) := by
    have hinv_norm : Tendsto (fun y : ℝ ↦ ‖((y : ℂ) * Complex.I)⁻¹‖) atTop (𝓝 0) := by
      have heq : (fun y : ℝ ↦ ‖((y : ℂ) * Complex.I)⁻¹‖) =ᶠ[atTop] fun y : ℝ ↦ y⁻¹ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy,
          Complex.norm_I, mul_one]
      exact tendsto_inv_atTop_zero.congr' heq.symm
    have hinv_0 : Tendsto (fun y : ℝ ↦ ((y : ℂ) * Complex.I)⁻¹) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hinv_norm
    have hdiv_0 : Tendsto (fun y : ℝ ↦ ((ξ⁻¹ : ℂ) / (1 - ((y : ℂ) * Complex.I)⁻¹)) *
        ((y : ℂ) * Complex.I)⁻¹) atTop (𝓝 (((ξ⁻¹ : ℂ) / (1 - 0)) * 0)) :=
      (tendsto_const_nhds.div (tendsto_const_nhds.sub hinv_0) (by norm_num)).mul hinv_0
    rw [mul_zero] at hdiv_0
    have hlim1 : Tendsto (fun y : ℝ ↦ 1 + ((ξ⁻¹ : ℂ) / (1 - ((y : ℂ) * Complex.I)⁻¹)) *
        ((y : ℂ) * Complex.I)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hdiv_0
    rw [add_zero] at hlim1
    refine hlim1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hyC : (y : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne')
      Complex.I_ne_zero
    dsimp only [H]
    rw [add_div, div_self hyC]
    ring
  obtain ⟨β', _, hβ'_pos, hvoic⟩ :=
    ProbabilityTheory.voiculescuTransform_eq_of_recipCauchyTransform_comp_eq ν one_pos
      hH_diff_cone hH_recip hH_lim
  refine ⟨mem_Iio.mpr zero_lt_one, isOpen_Iio, hint_id, hlim, U, Rℂ, hU_open,
    hU_conv.isPreconnected, by ext t; simp [U], hdiff_Rℂ, fun ω _ ↦ ?_, 1, one_pos, β', hβ'_pos,
    fun ω hω ↦ ?_⟩
  · dsimp only [Rℂ]; push_cast; rfl
  · have hcone := ProbabilityTheory.mem_uhpTruncCone_iff.mp hω
    have h1ω_pos : 1 < (1 / ω).im := by
      have hB1 : 1 ≤ B + 1 := by
        have := Real.sqrt_nonneg ξ⁻¹
        dsimp [B]
        linarith
      linarith
    have hnorm_lt_one : ‖ω‖ < 1 := by
      have hle : (1 / ω).im ≤ ‖1 / ω‖ :=
        (le_abs_self _).trans (Complex.abs_im_le_norm (1 / ω))
      have h1_lt_norm : 1 < ‖1 / ω‖ := lt_of_lt_of_le h1ω_pos hle
      rw [one_div, norm_inv] at h1_lt_norm
      simpa using inv_lt_one_of_one_lt₀ h1_lt_norm
    have hω_memU : ω ∈ U := by
      change ω.re < 1
      exact lt_of_le_of_lt ((le_abs_self _).trans (Complex.abs_re_le_norm ω)) hnorm_lt_one
    refine ⟨hω_memU, ?_⟩
    rw [ProbabilityTheory.rTransform_def, hvoic (1 / ω) hω]
    dsimp only [H, Rℂ]
    rw [add_sub_cancel_left, one_div, inv_inv]

end RealRTransform

end PaperLib.InformationTheory

end
