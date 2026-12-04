module

public import PaperLib.Statistics.Dependence.RadialCosineKernel
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Székely–Rizzo–Bakirov Distance Covariance and Independence Characterization

Fourier-analytic theory of population distance covariance, distance variance, and distance
correlation for random vectors in Euclidean spaces following Székely, Rizzo, and Bakirov (2007)
and Székely and Rizzo (2013), proved under standard Lean axioms on top of the radial singular
kernels in `PaperLib.Statistics.Dependence.RadialCosineKernel`.

## Main declarations

- `ProbabilityTheory.jointCharDeficit`, `ProbabilityTheory.distanceCovSq`,
  `ProbabilityTheory.distanceVarSq`, `ProbabilityTheory.distanceCorrSq`,
  `ProbabilityTheory.scalarVecDistanceCovSq`: characteristic-function deficit and weighted $L^2$
  population distance covariance, variance, correlation, and scalar-against-vector specialization,
  with `@[simp]` zero-frequency and zero-measure lemmas,
  `ProbabilityTheory.scalarVecDistanceCovSq_eq_integral`,
  `ProbabilityTheory.distanceCovSq_symm`, `ProbabilityTheory.distanceCovSq_nonneg`,
  `ProbabilityTheory.distanceVarSq_nonneg`, `ProbabilityTheory.distanceCorrSq_nonneg`, and
  `ProbabilityTheory.scalarVecDistanceCovSq_nonneg`.
- `ProbabilityTheory.integrable_jointCharDeficit_norm_sq_div`,
  `ProbabilityTheory.distanceCovSq_eq_zero_of_indepFun`,
  `ProbabilityTheory.distanceCovSq_eq_zero_iff_indepFun`,
  `ProbabilityTheory.scalarVecDistanceCovSq_eq_zero_iff_indepFun`: finiteness under finite first
  moments and exact independence characterization $\mathcal{V}^2(X, Y) = 0 \iff X \perp Y$.
- `ProbabilityTheory.distanceCovSq_eq_threeCopy`,
  `ProbabilityTheory.scalarVecDistanceCovSq_eq_threeCopy`: three-copy expectation identity
  expressing $\mathcal{V}^2(X, Y)$ in terms of pairwise Euclidean distances of i.i.d. copies.
- `ProbabilityTheory.distanceCovSq_rademacher_indep_eq_zero`,
  `ProbabilityTheory.distanceCovSq_rademacher_self_eq_one`,
  `ProbabilityTheory.distanceCovSq_rademacher_self_pos`,
  `ProbabilityTheory.distanceCorrSq_rademacher_self_eq_one`: concrete independent and identical
  Rademacher witnesses.
-/

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory

/-! ### Fourier distance covariance, variance, correlation, and scalar-vector specialization -/

section Definitions

/-- **Joint characteristic-function deficit.** Measures the pointwise departure
$\varphi_{X, Y}(t, s) - \varphi_X(t)\,\varphi_Y(s)$ of the joint characteristic function of
$(X, Y)$ under `μ` from the product of its marginal characteristic functions at frequencies
`(t, s)`. -/
noncomputable def jointCharDeficit {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → EuclideanSpace ℝ (Fin q))
    (μ : Measure Ω) (t : EuclideanSpace ℝ (Fin p)) (s : EuclideanSpace ℝ (Fin q)) : ℂ :=
  (∫ ω, Complex.exp (Complex.I * ⟪t, X ω⟫_ℝ + Complex.I * ⟪s, Y ω⟫_ℝ) ∂μ) -
    (∫ ω, Complex.exp (Complex.I * ⟪t, X ω⟫_ℝ) ∂μ) *
      (∫ ω, Complex.exp (Complex.I * ⟪s, Y ω⟫_ℝ) ∂μ)

theorem jointCharDeficit_def {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → EuclideanSpace ℝ (Fin q))
    (μ : Measure Ω) (t : EuclideanSpace ℝ (Fin p)) (s : EuclideanSpace ℝ (Fin q)) :
    jointCharDeficit X Y μ t s =
      (∫ ω, Complex.exp (Complex.I * ⟪t, X ω⟫_ℝ + Complex.I * ⟪s, Y ω⟫_ℝ) ∂μ) -
        (∫ ω, Complex.exp (Complex.I * ⟪t, X ω⟫_ℝ) ∂μ) *
          (∫ ω, Complex.exp (Complex.I * ⟪s, Y ω⟫_ℝ) ∂μ) := by
  rfl

/-- Under a probability measure, `jointCharDeficit` vanishes at left frequency `t = 0`. -/
@[simp, grind =]
theorem jointCharDeficit_zero_left {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → EuclideanSpace ℝ (Fin q))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : EuclideanSpace ℝ (Fin q)) :
    jointCharDeficit X Y μ 0 s = 0 := by
  rw [jointCharDeficit_def]
  simp

/-- Under a probability measure, `jointCharDeficit` vanishes at right frequency `s = 0`. -/
@[simp, grind =]
theorem jointCharDeficit_zero_right {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → EuclideanSpace ℝ (Fin q))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t : EuclideanSpace ℝ (Fin p)) :
    jointCharDeficit X Y μ t 0 = 0 := by
  rw [jointCharDeficit_def]
  simp

/-- `jointCharDeficit` under the zero measure vanishes identically. -/
@[simp, grind =]
theorem jointCharDeficit_zero_measure {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → EuclideanSpace ℝ (Fin q))
    (t : EuclideanSpace ℝ (Fin p)) (s : EuclideanSpace ℝ (Fin q)) :
    jointCharDeficit X Y (0 : Measure Ω) t s = 0 := by
  rw [jointCharDeficit_def]
  simp

/-- **Population squared distance covariance (`distanceCovSq`).** Weighted $L^2$ singular-kernel
integral of `jointCharDeficit X Y μ` over `ℝ^p × ℝ^q`, normalized by
`(szekelyConstant p * szekelyConstant q)⁻¹`. -/
noncomputable def distanceCovSq {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → EuclideanSpace ℝ (Fin q))
    (μ : Measure Ω) : ℝ :=
  (szekelyConstant p * szekelyConstant q)⁻¹ *
    ∫ ts : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q),
      ‖jointCharDeficit X Y μ ts.1 ts.2‖ ^ 2 / (‖ts.1‖ ^ (p + 1) * ‖ts.2‖ ^ (q + 1))

theorem distanceCovSq_def {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → EuclideanSpace ℝ (Fin q))
    (μ : Measure Ω) :
    distanceCovSq X Y μ =
      (szekelyConstant p * szekelyConstant q)⁻¹ *
        ∫ ts : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q),
          ‖jointCharDeficit X Y μ ts.1 ts.2‖ ^ 2 / (‖ts.1‖ ^ (p + 1) * ‖ts.2‖ ^ (q + 1)) := by
  rfl

/-- `distanceCovSq` under the zero measure vanishes. -/
@[simp, grind =]
theorem distanceCovSq_zero_measure {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → EuclideanSpace ℝ (Fin q)) :
    distanceCovSq X Y (0 : Measure Ω) = 0 := by
  rw [distanceCovSq_def]
  simp

/-- **Population squared distance variance (`distanceVarSq`).** Self-distance covariance
`distanceCovSq X X μ`. -/
noncomputable def distanceVarSq {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (μ : Measure Ω) : ℝ :=
  distanceCovSq X X μ

theorem distanceVarSq_def {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (μ : Measure Ω) :
    distanceVarSq X μ = distanceCovSq X X μ := by
  rfl

/-- `distanceVarSq` under the zero measure vanishes. -/
@[simp, grind =]
theorem distanceVarSq_zero_measure {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) :
    distanceVarSq X (0 : Measure Ω) = 0 := by
  rw [distanceVarSq_def]
  simp

/-- **Population squared distance correlation (`distanceCorrSq`).** Normalized squared distance
covariance `distanceCovSq X Y μ / √(distanceVarSq X μ * distanceVarSq Y μ)` when both distance
variances are strictly positive, and `0` otherwise. -/
noncomputable def distanceCorrSq {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → EuclideanSpace ℝ (Fin q))
    (μ : Measure Ω) : ℝ :=
  if 0 < distanceVarSq X μ * distanceVarSq Y μ then
    distanceCovSq X Y μ / Real.sqrt (distanceVarSq X μ * distanceVarSq Y μ)
  else 0

theorem distanceCorrSq_def {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → EuclideanSpace ℝ (Fin q))
    (μ : Measure Ω) :
    distanceCorrSq X Y μ =
      if 0 < distanceVarSq X μ * distanceVarSq Y μ then
        distanceCovSq X Y μ / Real.sqrt (distanceVarSq X μ * distanceVarSq Y μ)
      else 0 := by
  rfl

/-- `distanceCorrSq` under the zero measure vanishes. -/
@[simp, grind =]
theorem distanceCorrSq_zero_measure {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → EuclideanSpace ℝ (Fin q)) :
    distanceCorrSq X Y (0 : Measure Ω) = 0 := by
  rw [distanceCorrSq_def]
  simp

/-- **Scalar-against-vector squared distance covariance (`scalarVecDistanceCovSq`).** Population
squared distance covariance between a real-valued random variable `T : Ω → ℝ` (canonically
embedded into `EuclideanSpace ℝ (Fin 1)`) and an `n`-dimensional random vector
`V : Ω → EuclideanSpace ℝ (Fin n)`. -/
noncomputable def scalarVecDistanceCovSq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (T : Ω → ℝ) (V : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω) : ℝ :=
  distanceCovSq (fun ω ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ T ω)) V μ

theorem scalarVecDistanceCovSq_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (T : Ω → ℝ) (V : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω) :
    scalarVecDistanceCovSq T V μ =
      distanceCovSq (fun ω ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ T ω)) V μ := by
  rfl

/-- `scalarVecDistanceCovSq` under the zero measure vanishes. -/
@[simp, grind =]
theorem scalarVecDistanceCovSq_zero_measure {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (T : Ω → ℝ) (V : Ω → EuclideanSpace ℝ (Fin n)) :
    scalarVecDistanceCovSq T V (0 : Measure Ω) = 0 := by
  rw [scalarVecDistanceCovSq_def]
  simp

/-- Symmetry `distanceCovSq X Y μ = distanceCovSq Y X μ`. -/
theorem distanceCovSq_symm {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → EuclideanSpace ℝ (Fin q))
    (μ : Measure Ω) :
    distanceCovSq X Y μ = distanceCovSq Y X μ := by
  rw [distanceCovSq_def, distanceCovSq_def, mul_comm (szekelyConstant p)]
  congr 1
  have hmp : MeasurePreserving (Prod.swap :
      EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) →
        EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)) volume volume :=
    Measure.measurePreserving_swap
  rw [← hmp.integral_comp MeasurableEquiv.prodComm.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ts ↦ ?_)
  dsimp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
  have hdef : jointCharDeficit X Y μ ts.1 ts.2 = jointCharDeficit Y X μ ts.2 ts.1 := by
    simp only [jointCharDeficit_def, add_comm (Complex.I * (⟪ts.1, X _⟫_ℝ : ℂ)),
      mul_comm (∫ ω, Complex.exp (Complex.I * (⟪ts.1, X ω⟫_ℝ : ℂ)) ∂μ)]
  rw [hdef, mul_comm (‖ts.1‖ ^ (p + 1))]

/-- Nonnegativity of `distanceCovSq X Y μ` for `1 ≤ p` and `1 ≤ q`. -/
theorem distanceCovSq_nonneg {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q)
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → EuclideanSpace ℝ (Fin q))
    (μ : Measure Ω) :
    0 ≤ distanceCovSq X Y μ := by
  rw [distanceCovSq_def]
  refine mul_nonneg (inv_nonneg.mpr (mul_pos (szekelyConstant_pos hp) (szekelyConstant_pos hq)).le)
    (integral_nonneg fun _ ↦ div_nonneg (sq_nonneg _)
      (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _)))

/-- Nonnegativity of `distanceVarSq X μ` for `1 ≤ p`. -/
theorem distanceVarSq_nonneg {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (hp : 1 ≤ p)
    (X : Ω → EuclideanSpace ℝ (Fin p)) (μ : Measure Ω) :
    0 ≤ distanceVarSq X μ :=
  distanceCovSq_nonneg hp hp X X μ

/-- Nonnegativity of `distanceCorrSq X Y μ` for `1 ≤ p` and `1 ≤ q`. -/
theorem distanceCorrSq_nonneg {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q)
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → EuclideanSpace ℝ (Fin q))
    (μ : Measure Ω) :
    0 ≤ distanceCorrSq X Y μ := by
  rw [distanceCorrSq_def]
  split_ifs
  · exact div_nonneg (distanceCovSq_nonneg hp hq X Y μ) (Real.sqrt_nonneg _)
  · exact le_rfl

/-- Nonnegativity of `scalarVecDistanceCovSq T V μ` for `1 ≤ n`. -/
theorem scalarVecDistanceCovSq_nonneg {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 1 ≤ n)
    (T : Ω → ℝ) (V : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω) :
    0 ≤ scalarVecDistanceCovSq T V μ :=
  distanceCovSq_nonneg (le_refl 1) hn _ V μ

private noncomputable def finOneLinearIsometryEquiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun r := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ r)
  invFun v := v 0
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i; rfl
  norm_map' _ := by rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

private lemma inner_finOneLinearIsometryEquiv (a b : ℝ) :
    ⟪finOneLinearIsometryEquiv a, finOneLinearIsometryEquiv b⟫_ℝ = a * b := by
  rw [PiLp.inner_apply]; simp [finOneLinearIsometryEquiv, mul_comm]

/-- Direct Fourier-integral representation of `scalarVecDistanceCovSq T V μ` over
`ℝ × EuclideanSpace ℝ (Fin n)` with normalizing factor
`Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 3) / 2)`. -/
theorem scalarVecDistanceCovSq_eq_integral {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (T : Ω → ℝ) (V : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω) :
    scalarVecDistanceCovSq T V μ =
      (Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 3) / 2)) *
        ∫ ts : ℝ × EuclideanSpace ℝ (Fin n),
          ‖(∫ ω, Complex.exp
              (Complex.I * ((ts.1 * T ω : ℝ) : ℂ) + Complex.I * (⟪ts.2, V ω⟫_ℝ : ℂ)) ∂μ) -
            (∫ ω, Complex.exp (Complex.I * ((ts.1 * T ω : ℝ) : ℂ)) ∂μ) *
              (∫ ω, Complex.exp (Complex.I * (⟪ts.2, V ω⟫_ℝ : ℂ)) ∂μ)‖ ^ 2 /
            (ts.1 ^ 2 * ‖ts.2‖ ^ (n + 1)) := by
  rw [scalarVecDistanceCovSq_def, distanceCovSq_def, inv_szekelyConstant_one_mul]
  congr 1
  let eProd : ℝ × EuclideanSpace ℝ (Fin n) ≃ᵐ
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin n) :=
    finOneLinearIsometryEquiv.toHomeomorph.toMeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
  have hmp : MeasurePreserving eProd volume volume :=
    finOneLinearIsometryEquiv.measurePreserving.prod (MeasurePreserving.id volume)
  rw [← hmp.integral_comp eProd.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ts ↦ ?_)
  dsimp only [Function.comp_apply]
  have hnorm : ‖finOneLinearIsometryEquiv ts.1‖ ^ (1 + 1) = ts.1 ^ 2 := by
    rw [finOneLinearIsometryEquiv.norm_map, Real.norm_eq_abs, sq_abs]
  change ‖jointCharDeficit (fun ω ↦ finOneLinearIsometryEquiv (T ω)) V μ
      (finOneLinearIsometryEquiv ts.1) ts.2‖ ^ 2 /
      (‖finOneLinearIsometryEquiv ts.1‖ ^ (1 + 1) * ‖ts.2‖ ^ (n + 1)) = _
  rw [jointCharDeficit_def, hnorm]
  congr 3
  simp_rw [inner_finOneLinearIsometryEquiv ts.1]

end Definitions

/-! ### Integrability and independence characterization -/

section IndependenceCharacterization

private lemma ae_ne_zero_euclideanSpace {p : ℕ} (hp : 1 ≤ p) :
    ∀ᵐ s : EuclideanSpace ℝ (Fin p) ∂volume, s ≠ 0 := by
  have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  rw [ae_iff]
  have hset : {s : EuclideanSpace ℝ (Fin p) | ¬ s ≠ 0} = {(0 : EuclideanSpace ℝ (Fin p))} := by
    ext; simp
  rw [hset]
  exact measure_singleton 0

private lemma norm_exp_I_mul_sub_one_le_min {θ : ℝ} :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ min 2 |θ| := by
  refine le_min ?_ ?_
  · calc
      ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖
          ≤ ‖Complex.exp (Complex.I * (θ : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [Complex.norm_exp_I_mul_ofReal, norm_one]; norm_num
  · simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)

private lemma sq_integral_mul_le_mul_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ}
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ)
    (hfg : Integrable (fun ω ↦ f ω * g ω) μ) :
    (∫ ω, f ω * g ω ∂μ) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂μ) * (∫ ω, g ω ^ 2 ∂μ) := by
  have hpoly : ∀ r : ℝ, 0 ≤ r ^ 2 * (∫ ω, f ω ^ 2 ∂μ) +
      2 * r * (∫ ω, f ω * g ω ∂μ) + (∫ ω, g ω ^ 2 ∂μ) := fun r ↦ by
    have hnn : 0 ≤ ∫ ω, (r * f ω + g ω) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∀ ω, (r * f ω + g ω) ^ 2 =
        (r ^ 2 * f ω ^ 2 + 2 * r * (f ω * g ω)) + g ω ^ 2 := fun _ ↦ by ring
    have heq : (∫ ω, (r * f ω + g ω) ^ 2 ∂μ) =
        r ^ 2 * (∫ ω, f ω ^ 2 ∂μ) + 2 * r * (∫ ω, f ω * g ω ∂μ) + (∫ ω, g ω ^ 2 ∂μ) := by
      rw [integral_congr_ae (Filter.Eventually.of_forall hexp),
        integral_add (f := fun ω ↦ r ^ 2 * f ω ^ 2 + 2 * r * (f ω * g ω)) (g := fun ω ↦ g ω ^ 2)
          ((hf2.const_mul (r ^ 2)).add (hfg.const_mul (2 * r))) hg2,
        integral_add (f := fun ω ↦ r ^ 2 * f ω ^ 2) (g := fun ω ↦ 2 * r * (f ω * g ω))
          (hf2.const_mul (r ^ 2)) (hfg.const_mul (2 * r)),
        integral_const_mul, integral_const_mul]
    linarith
  set A : ℝ := ∫ ω, f ω ^ 2 ∂μ
  set B : ℝ := ∫ ω, f ω * g ω ∂μ
  set C : ℝ := ∫ ω, g ω ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA with hA0 | hA_pos
  · have hB0 : B = 0 := by
      by_contra hB_ne
      have hspec := hpoly (-(C + 1) / (2 * B))
      rw [← hA0] at hspec
      have hsimp : (-(C + 1) / (2 * B)) ^ 2 * 0 + 2 * (-(C + 1) / (2 * B)) * B + C = -1 := by
        field_simp [hB_ne]; ring
      linarith
    rw [hB0, ← hA0]; simp
  · have hspec := hpoly (-B / A)
    have hsimp : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hA_pos.ne']; ring
    rw [hsimp] at hspec
    linarith [(div_nonneg_iff.mp hspec).resolve_right (fun h ↦ not_lt_of_ge h.2 hA_pos) |>.1]

private lemma integrable_min_four_integral_div_norm_pow {Ω : Type*} [MeasurableSpace Ω]
    {p : ℕ} (hp : 1 ≤ p) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin p)} (hX_int : Integrable (fun ω ↦ ‖X ω‖) μ) :
    Integrable (fun t : EuclideanSpace ℝ (Fin p) ↦
      (∫ ω, min (4 : ℝ) (‖t‖ ^ 2 * ‖X ω‖ ^ 2) ∂μ) / ‖t‖ ^ (p + 1)) volume := by
  let G : EuclideanSpace ℝ (Fin p) × Ω → ℝ := fun tω ↦
    min (4 : ℝ) (‖tω.1‖ ^ 2 * ‖X tω.2‖ ^ 2) / ‖tω.1‖ ^ (p + 1)
  have h1 : AEMeasurable (fun tω : EuclideanSpace ℝ (Fin p) × Ω ↦ ‖tω.1‖) (volume.prod μ) :=
    (continuous_norm.measurable.comp measurable_fst).aemeasurable
  have h2 : AEMeasurable (fun tω : EuclideanSpace ℝ (Fin p) × Ω ↦ ‖X tω.2‖) (volume.prod μ) :=
    hX_int.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  have hG_meas : AEStronglyMeasurable G (volume.prod μ) :=
    ((aemeasurable_const.min ((h1.pow_const 2).mul (h2.pow_const 2))).div
      (h1.pow_const (p + 1))).aestronglyMeasurable
  have hG_int : Integrable G (volume.prod μ) := by
    rw [integrable_prod_iff' hG_meas]
    refine ⟨Filter.Eventually.of_forall fun ω ↦
      integrable_min_four_mul_sq_div_norm_pow hp (norm_nonneg (X ω)), ?_⟩
    have hnorm_eq : ∀ ω, (∫ t, ‖G (t, ω)‖) = cappedRadialConstant p * ‖X ω‖ := fun ω ↦ by
      have hnn : ∀ t, ‖G (t, ω)‖ = G (t, ω) := fun _ ↦
        Real.norm_of_nonneg (div_nonneg (le_min (by norm_num) (by positivity))
          (pow_nonneg (norm_nonneg _) _))
      simp_rw [hnn]
      exact integral_min_four_mul_sq_div_norm_pow hp (norm_nonneg (X ω))
    simp_rw [hnorm_eq]
    exact hX_int.const_mul (cappedRadialConstant p)
  refine hG_int.integral_prod_left.congr (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [G, integral_div]

private lemma integrable_exp_I_inner {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin p)} (hX : AEMeasurable X μ)
    (t : EuclideanSpace ℝ (Fin p)) :
    Integrable (fun ω ↦ Complex.exp (Complex.I * (⟪t, X ω⟫_ℝ : ℂ))) μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ Complex.exp (Complex.I * (⟪t, X ω⟫_ℝ : ℂ))) μ :=
    ((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)))).measurable.comp_aemeasurable
        hX).aestronglyMeasurable
  exact (integrable_const (1 : ℝ)).mono' hmeas
    (Filter.Eventually.of_forall fun _ ↦ by rw [Complex.norm_exp_I_mul_ofReal])

private lemma integrable_norm_exp_sub_one_sq_and_le {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → EuclideanSpace ℝ (Fin r)} (hZ : AEMeasurable Z μ)
    (v : EuclideanSpace ℝ (Fin r)) :
    Integrable (fun ω ↦ ‖Complex.exp (Complex.I * (⟪v, Z ω⟫_ℝ : ℂ)) - 1‖ ^ 2) μ ∧
      (∫ ω, ‖Complex.exp (Complex.I * (⟪v, Z ω⟫_ℝ : ℂ)) - 1‖ ^ 2 ∂μ) ≤
        ∫ ω, min (4 : ℝ) (‖v‖ ^ 2 * ‖Z ω‖ ^ 2) ∂μ := by
  have hintZ := integrable_exp_I_inner hZ v
  have hZ1_int : Integrable (fun ω ↦
      ‖Complex.exp (Complex.I * (⟪v, Z ω⟫_ℝ : ℂ)) - 1‖ ^ 2) μ :=
    (integrable_const (4 : ℝ)).mono'
      ((hintZ.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.pow 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        have hle := norm_exp_I_mul_sub_one_le_min (θ := ⟪v, Z ω⟫_ℝ) |>.trans (min_le_left _ _)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [norm_nonneg (Complex.exp (Complex.I * (⟪v, Z ω⟫_ℝ : ℂ)) - 1)])
  have hmin_int : Integrable (fun ω ↦ min (4 : ℝ) (‖v‖ ^ 2 * ‖Z ω‖ ^ 2)) μ :=
    (integrable_const (4 : ℝ)).mono'
      (aemeasurable_const.min (aemeasurable_const.mul (hZ.norm.pow_const 2))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (le_min (by norm_num) (by positivity))]; exact min_le_left _ _)
  refine ⟨hZ1_int, integral_mono hZ1_int hmin_int fun ω ↦ le_min ?_ ?_⟩
  · have h2 := norm_exp_I_mul_sub_one_le_min (θ := ⟪v, Z ω⟫_ℝ) |>.trans (min_le_left _ _)
    nlinarith [norm_nonneg (Complex.exp (Complex.I * (⟪v, Z ω⟫_ℝ : ℂ)) - 1)]
  · have h1 := (norm_exp_I_mul_sub_one_le_min (θ := ⟪v, Z ω⟫_ℝ)).trans
      (min_le_min_left 2 (abs_real_inner_le_norm v (Z ω))) |>.trans (min_le_right _ _)
    linarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, mul_pow ‖v‖ ‖Z ω‖ 2]

private lemma norm_sq_jointCharDeficit_le {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin p)} {Y : Ω → EuclideanSpace ℝ (Fin q)}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (t : EuclideanSpace ℝ (Fin p)) (s : EuclideanSpace ℝ (Fin q)) :
    ‖jointCharDeficit X Y μ t s‖ ^ 2 ≤
      (∫ ω, min (4 : ℝ) (‖t‖ ^ 2 * ‖X ω‖ ^ 2) ∂μ) *
        (4 * ∫ ω, min (4 : ℝ) (‖s‖ ^ 2 * ‖Y ω‖ ^ 2) ∂μ) := by
  have hintX := integrable_exp_I_inner hX t
  have hintY := integrable_exp_I_inner hY s
  have hintXY : Integrable (fun ω ↦
      Complex.exp (Complex.I * (⟪t, X ω⟫_ℝ : ℂ) + Complex.I * (⟪s, Y ω⟫_ℝ : ℂ))) μ := by
    have hmeas := (hintX.aestronglyMeasurable.mul hintY.aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun _ ↦ (Complex.exp_add _ _).symm)
    refine (integrable_const (1 : ℝ)).mono' hmeas (Filter.Eventually.of_forall fun _ ↦ ?_)
    rw [Complex.exp_add, norm_mul, Complex.norm_exp_I_mul_ofReal, Complex.norm_exp_I_mul_ofReal,
      mul_one]
  set φY : ℂ := ∫ ω, Complex.exp (Complex.I * (⟪s, Y ω⟫_ℝ : ℂ)) ∂μ
  have hdef_centered : jointCharDeficit X Y μ t s =
      ∫ ω, (Complex.exp (Complex.I * (⟪t, X ω⟫_ℝ : ℂ)) - 1) *
        (Complex.exp (Complex.I * (⟪s, Y ω⟫_ℝ : ℂ)) - φY) ∂μ := by
    rw [jointCharDeficit_def]
    have h1 := hintX.mul_const φY
    have h2 := hintY.sub (integrable_const φY)
    have hexpand : ∀ ω,
        (Complex.exp (Complex.I * (⟪t, X ω⟫_ℝ : ℂ)) - 1) *
          (Complex.exp (Complex.I * (⟪s, Y ω⟫_ℝ : ℂ)) - φY) =
          (Complex.exp (Complex.I * (⟪t, X ω⟫_ℝ : ℂ) + Complex.I * (⟪s, Y ω⟫_ℝ : ℂ)) -
            Complex.exp (Complex.I * (⟪t, X ω⟫_ℝ : ℂ)) * φY) -
          (Complex.exp (Complex.I * (⟪s, Y ω⟫_ℝ : ℂ)) - φY) := fun _ ↦ by
      rw [Complex.exp_add]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hexpand),
      integral_sub (f := fun ω ↦
          Complex.exp (Complex.I * (⟪t, X ω⟫_ℝ : ℂ) + Complex.I * (⟪s, Y ω⟫_ℝ : ℂ)) -
            Complex.exp (Complex.I * (⟪t, X ω⟫_ℝ : ℂ)) * φY)
        (g := fun ω ↦ Complex.exp (Complex.I * (⟪s, Y ω⟫_ℝ : ℂ)) - φY) (hintXY.sub h1) h2,
      integral_sub (f := fun ω ↦
          Complex.exp (Complex.I * (⟪t, X ω⟫_ℝ : ℂ) + Complex.I * (⟪s, Y ω⟫_ℝ : ℂ)))
        (g := fun ω ↦ Complex.exp (Complex.I * (⟪t, X ω⟫_ℝ : ℂ)) * φY) hintXY h1,
      integral_mul_const, integral_sub hintY (integrable_const φY), integral_const]
    simp [φY]
  let f : Ω → ℝ := fun ω ↦ ‖Complex.exp (Complex.I * (⟪t, X ω⟫_ℝ : ℂ)) - 1‖
  let g : Ω → ℝ := fun ω ↦ ‖Complex.exp (Complex.I * (⟪s, Y ω⟫_ℝ : ℂ)) - φY‖
  have hf_le : ∀ ω, f ω ≤ 2 := fun _ ↦ norm_exp_I_mul_sub_one_le_min.trans (min_le_left _ _)
  have hg_le : ∀ ω, g ω ≤ 2 := fun ω ↦ by
    have hφY_le : ‖φY‖ ≤ 1 :=
      (norm_integral_le_integral_norm _).trans (by simp [Complex.norm_exp_I_mul_ofReal])
    exact (norm_sub_le _ _).trans (by rw [Complex.norm_exp_I_mul_ofReal]; linarith)
  obtain ⟨hf2_int, hf_bound⟩ := integrable_norm_exp_sub_one_sq_and_le hX t
  obtain ⟨hY1_int, hY1_bound⟩ := integrable_norm_exp_sub_one_sq_and_le hY s
  have hg_meas : AEStronglyMeasurable g μ :=
    (hintY.aestronglyMeasurable.sub aestronglyMeasurable_const).norm
  have hg2_int : Integrable (fun ω ↦ g ω ^ 2) μ :=
    (integrable_const (4 : ℝ)).mono' (hg_meas.pow 2) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (Complex.exp (Complex.I * (⟪s, Y ω⟫_ℝ : ℂ)) - φY), hg_le ω])
  have hfg_int : Integrable (fun ω ↦ f ω * g ω) μ :=
    (integrable_const (4 : ℝ)).mono'
      ((hintX.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.mul hg_meas)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        nlinarith [norm_nonneg (Complex.exp (Complex.I * (⟪t, X ω⟫_ℝ : ℂ)) - 1),
          norm_nonneg (Complex.exp (Complex.I * (⟪s, Y ω⟫_ℝ : ℂ)) - φY), hf_le ω, hg_le ω])
  have hnorm_le : ‖jointCharDeficit X Y μ t s‖ ≤ ∫ ω, f ω * g ω ∂μ := by
    rw [hdef_centered]
    exact (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ norm_mul _ _))
  have hcs : ‖jointCharDeficit X Y μ t s‖ ^ 2 ≤ (∫ ω, f ω ^ 2 ∂μ) * (∫ ω, g ω ^ 2 ∂μ) :=
    (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans
      (sq_integral_mul_le_mul_integral_sq hf2_int hg2_int hfg_int)
  have hφY_sub : ‖φY - 1‖ ^ 2 ≤
      ∫ ω, ‖Complex.exp (Complex.I * (⟪s, Y ω⟫_ℝ : ℂ)) - 1‖ ^ 2 ∂μ := by
    have hrew : φY - 1 = ∫ ω, (Complex.exp (Complex.I * (⟪s, Y ω⟫_ℝ : ℂ)) - 1) ∂μ := by
      rw [integral_sub hintY (integrable_const (1 : ℂ)), integral_const]; simp [φY]
    have h1 : ‖φY - 1‖ ≤ ∫ ω, ‖Complex.exp (Complex.I * (⟪s, Y ω⟫_ℝ : ℂ)) - 1‖ ∂μ := by
      rw [hrew]; exact norm_integral_le_integral_norm _
    have hcs1 := sq_integral_mul_le_mul_integral_sq
      (f := fun ω ↦ ‖Complex.exp (Complex.I * (⟪s, Y ω⟫_ℝ : ℂ)) - 1‖)
      (g := fun _ ↦ (1 : ℝ)) hY1_int (by simp)
      (by simpa using (hintY.sub (integrable_const (1 : ℂ))).norm)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (by simpa using hcs1)
  have hpt : ∀ ω, g ω ^ 2 ≤
      2 * ‖Complex.exp (Complex.I * (⟪s, Y ω⟫_ℝ : ℂ)) - 1‖ ^ 2 + 2 * ‖φY - 1‖ ^ 2 := fun ω ↦ by
    have htri : g ω ≤ ‖Complex.exp (Complex.I * (⟪s, Y ω⟫_ℝ : ℂ)) - 1‖ + ‖φY - 1‖ := by
      have hsub : Complex.exp (Complex.I * (⟪s, Y ω⟫_ℝ : ℂ)) - φY =
          (Complex.exp (Complex.I * (⟪s, Y ω⟫_ℝ : ℂ)) - 1) - (φY - 1) := by ring
      dsimp only [g]; rw [hsub]; exact norm_sub_le _ _
    nlinarith [norm_nonneg (Complex.exp (Complex.I * (⟪s, Y ω⟫_ℝ : ℂ)) - φY),
      norm_nonneg (Complex.exp (Complex.I * (⟪s, Y ω⟫_ℝ : ℂ)) - 1), norm_nonneg (φY - 1),
      sq_nonneg (‖Complex.exp (Complex.I * (⟪s, Y ω⟫_ℝ : ℂ)) - 1‖ - ‖φY - 1‖)]
  have hg_bound : (∫ ω, g ω ^ 2 ∂μ) ≤ 4 * ∫ ω, min (4 : ℝ) (‖s‖ ^ 2 * ‖Y ω‖ ^ 2) ∂μ := by
    calc
      (∫ ω, g ω ^ 2 ∂μ)
          ≤ ∫ ω, (2 * ‖Complex.exp (Complex.I * (⟪s, Y ω⟫_ℝ : ℂ)) - 1‖ ^ 2 +
              2 * ‖φY - 1‖ ^ 2) ∂μ :=
            integral_mono hg2_int ((hY1_int.const_mul 2).add (integrable_const _)) hpt
      _ = 2 * (∫ ω, ‖Complex.exp (Complex.I * (⟪s, Y ω⟫_ℝ : ℂ)) - 1‖ ^ 2 ∂μ) +
            2 * ‖φY - 1‖ ^ 2 := by
            rw [integral_add (hY1_int.const_mul 2) (integrable_const _), integral_const_mul,
              integral_const]; simp
      _ ≤ 4 * ∫ ω, min (4 : ℝ) (‖s‖ ^ 2 * ‖Y ω‖ ^ 2) ∂μ := by linarith
  exact hcs.trans (mul_le_mul hf_bound hg_bound
    (integral_nonneg fun _ ↦ sq_nonneg _)
    (by positivity))

private lemma continuous_jointCharDeficit {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin p)} {Y : Ω → EuclideanSpace ℝ (Fin q)}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) :
    Continuous (fun ts : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
      jointCharDeficit X Y μ ts.1 ts.2) := by
  have hcont_X : Continuous (fun t : EuclideanSpace ℝ (Fin p) ↦
      ∫ ω, Complex.exp (Complex.I * (⟪t, X ω⟫_ℝ : ℂ)) ∂μ) :=
    continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
      (fun t ↦ (integrable_exp_I_inner hX t).aestronglyMeasurable)
      (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by rw [Complex.norm_exp_I_mul_ofReal])
      (integrable_const 1) (Filter.Eventually.of_forall fun _ ↦ by fun_prop)
  have hcont_Y : Continuous (fun s : EuclideanSpace ℝ (Fin q) ↦
      ∫ ω, Complex.exp (Complex.I * (⟪s, Y ω⟫_ℝ : ℂ)) ∂μ) :=
    continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
      (fun s ↦ (integrable_exp_I_inner hY s).aestronglyMeasurable)
      (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by rw [Complex.norm_exp_I_mul_ofReal])
      (integrable_const 1) (Filter.Eventually.of_forall fun _ ↦ by fun_prop)
  have hcont_XY : Continuous (fun ts : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
      ∫ ω, Complex.exp (Complex.I * (⟪ts.1, X ω⟫_ℝ : ℂ) +
        Complex.I * (⟪ts.2, Y ω⟫_ℝ : ℂ)) ∂μ) := by
    refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1)
      (Filter.Eventually.of_forall fun _ ↦ by fun_prop)
    · exact fun ts ↦ ((integrable_exp_I_inner hX ts.1).aestronglyMeasurable.mul
        (integrable_exp_I_inner hY ts.2).aestronglyMeasurable).congr
        (Filter.Eventually.of_forall fun _ ↦ (Complex.exp_add _ _).symm)
    · exact fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by
        rw [Complex.exp_add, norm_mul, Complex.norm_exp_I_mul_ofReal,
          Complex.norm_exp_I_mul_ofReal, mul_one]
  have hfun : (fun ts : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
      jointCharDeficit X Y μ ts.1 ts.2) =
      fun ts ↦ (∫ ω, Complex.exp
        (Complex.I * (⟪ts.1, X ω⟫_ℝ : ℂ) + Complex.I * (⟪ts.2, Y ω⟫_ℝ : ℂ)) ∂μ) -
        (∫ ω, Complex.exp (Complex.I * (⟪ts.1, X ω⟫_ℝ : ℂ)) ∂μ) *
          (∫ ω, Complex.exp (Complex.I * (⟪ts.2, Y ω⟫_ℝ : ℂ)) ∂μ) :=
    funext fun ts ↦ jointCharDeficit_def X Y μ ts.1 ts.2
  rw [hfun]
  exact hcont_XY.sub ((hcont_X.comp continuous_fst).mul (hcont_Y.comp continuous_snd))

/-- **Integrability of the Fourier distance-covariance integrand under finite first moments.**
Whenever `1 ≤ p`, `1 ≤ q`, `μ` is a probability measure, `X` and `Y` are a.e.-measurable, and
`‖X‖` and `‖Y‖` are `μ`-integrable, the weighted squared characteristic-function deficit
`(t, s) ↦ ‖jointCharDeficit X Y μ t s‖^2 / (‖t‖^(p+1) * ‖s‖^(q+1))` is Lebesgue integrable on
`ℝ^p × ℝ^q`. -/
theorem integrable_jointCharDeficit_norm_sq_div {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin p)} {Y : Ω → EuclideanSpace ℝ (Fin q)}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hX_int : Integrable (fun ω ↦ ‖X ω‖) μ) (hY_int : Integrable (fun ω ↦ ‖Y ω‖) μ) :
    Integrable (fun ts : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
      ‖jointCharDeficit X Y μ ts.1 ts.2‖ ^ 2 / (‖ts.1‖ ^ (p + 1) * ‖ts.2‖ ^ (q + 1))) volume := by
  have hprod := (integrable_min_four_integral_div_norm_pow hp hX_int).mul_prod
    ((integrable_min_four_integral_div_norm_pow hq hY_int).const_mul 4)
  have hden : Continuous (fun ts : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
      ‖ts.1‖ ^ (p + 1) * ‖ts.2‖ ^ (q + 1)) :=
    ((continuous_norm.comp continuous_fst).pow (p + 1)).mul
      ((continuous_norm.comp continuous_snd).pow (q + 1))
  have hmeas : AEStronglyMeasurable
      (fun ts : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
        ‖jointCharDeficit X Y μ ts.1 ts.2‖ ^ 2 / (‖ts.1‖ ^ (p + 1) * ‖ts.2‖ ^ (q + 1))) volume :=
    (((continuous_jointCharDeficit hX hY).norm.pow 2).measurable.div
      hden.measurable).aestronglyMeasurable
  refine hprod.mono' hmeas (Filter.Eventually.of_forall fun ts ↦ ?_)
  have hden_nn : 0 ≤ ‖ts.1‖ ^ (p + 1) * ‖ts.2‖ ^ (q + 1) :=
    mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _)
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hden_nn)]
  have hrhs : ((∫ ω, min (4 : ℝ) (‖ts.1‖ ^ 2 * ‖X ω‖ ^ 2) ∂μ) / ‖ts.1‖ ^ (p + 1)) *
      (4 * ((∫ ω, min (4 : ℝ) (‖ts.2‖ ^ 2 * ‖Y ω‖ ^ 2) ∂μ) / ‖ts.2‖ ^ (q + 1))) =
      ((∫ ω, min (4 : ℝ) (‖ts.1‖ ^ 2 * ‖X ω‖ ^ 2) ∂μ) *
        (4 * ∫ ω, min (4 : ℝ) (‖ts.2‖ ^ 2 * ‖Y ω‖ ^ 2) ∂μ)) /
        (‖ts.1‖ ^ (p + 1) * ‖ts.2‖ ^ (q + 1)) := by ring
  rw [hrhs]
  exact div_le_div_of_nonneg_right (norm_sq_jointCharDeficit_le hX hY ts.1 ts.2) hden_nn

/-- If `X` and `Y` are independent under `μ`, then `distanceCovSq X Y μ = 0`. -/
theorem distanceCovSq_eq_zero_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    {μ : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin p)} {Y : Ω → EuclideanSpace ℝ (Fin q)}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) (hind : IndepFun X Y μ) :
    distanceCovSq X Y μ = 0 := by
  have hzero : ∀ t s, jointCharDeficit X Y μ t s = 0 := fun t s ↦ by
    rw [jointCharDeficit_def]
    let f : EuclideanSpace ℝ (Fin p) → ℂ := fun x ↦ Complex.exp (Complex.I * (⟪t, x⟫_ℝ : ℂ))
    let g : EuclideanSpace ℝ (Fin q) → ℂ := fun y ↦ Complex.exp (Complex.I * (⟪s, y⟫_ℝ : ℂ))
    have hf : Measurable f := by fun_prop
    have hg : Measurable g := by fun_prop
    have hmul := (hind.comp hf hg).integral_fun_mul_eq_mul_integral
      (hf.comp_aemeasurable hX).aestronglyMeasurable
      (hg.comp_aemeasurable hY).aestronglyMeasurable
    have hrew : (∫ ω, Complex.exp (Complex.I * (⟪t, X ω⟫_ℝ : ℂ) +
        Complex.I * (⟪s, Y ω⟫_ℝ : ℂ)) ∂μ) = ∫ ω, (f ∘ X) ω * (g ∘ Y) ω ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ Complex.exp_add _ _)
    rw [hrew, hmul]; simp [f, g]
  rw [distanceCovSq_def]; simp [hzero]

/-- **Székely–Rizzo–Bakirov independence characterization (`distanceCovSq_eq_zero_iff_indepFun`).**
For a.e.-measurable random vectors `X : Ω → EuclideanSpace ℝ (Fin p)` and
`Y : Ω → EuclideanSpace ℝ (Fin q)` (`1 ≤ p`, `1 ≤ q`) with finite first moments on a probability
space `(Ω, μ)`, `distanceCovSq X Y μ = 0 ↔ IndepFun X Y μ`. -/
theorem distanceCovSq_eq_zero_iff_indepFun {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin p)} {Y : Ω → EuclideanSpace ℝ (Fin q)}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hX_int : Integrable (fun ω ↦ ‖X ω‖) μ) (hY_int : Integrable (fun ω ↦ ‖Y ω‖) μ) :
    distanceCovSq X Y μ = 0 ↔ IndepFun X Y μ := by
  refine ⟨fun hzero ↦ ?_, distanceCovSq_eq_zero_of_indepFun hX hY⟩
  rw [distanceCovSq_def, mul_eq_zero] at hzero
  have hconst_ne : (szekelyConstant p * szekelyConstant q)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_pos (szekelyConstant_pos hp) (szekelyConstant_pos hq)).ne'
  have hint := integrable_jointCharDeficit_norm_sq_div hp hq hX hY hX_int hY_int
  have hae_zero := (integral_eq_zero_iff_of_nonneg (fun _ ↦ div_nonneg (sq_nonneg _)
    (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))) hint).mp
    (hzero.resolve_left hconst_ne)
  have hae_fst := (Measure.quasiMeasurePreserving_fst
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin p))))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin q))))).ae (ae_ne_zero_euclideanSpace hp)
  have hae_snd := (Measure.quasiMeasurePreserving_snd
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin p))))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin q))))).ae (ae_ne_zero_euclideanSpace hq)
  have hae_def_zero : (fun ts : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
      jointCharDeficit X Y μ ts.1 ts.2) =ᵐ[volume] fun _ ↦ (0 : ℂ) := by
    filter_upwards [hae_zero, hae_fst, hae_snd] with ts hts ht0 hs0
    have hden_pos : 0 < ‖ts.1‖ ^ (p + 1) * ‖ts.2‖ ^ (q + 1) :=
      mul_pos (pow_pos (norm_pos_iff.mpr ht0) _) (pow_pos (norm_pos_iff.mpr hs0) _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hts).resolve_right hden_pos.ne'))
  have hdef_all : ∀ ts : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q),
      jointCharDeficit X Y μ ts.1 ts.2 = 0 :=
    congr_fun (Measure.eq_of_ae_eq hae_def_zero (continuous_jointCharDeficit hX hY)
      continuous_const)
  rw [indepFun_iff_map_prod_eq_prod_map_map hX hY, ← MeasureTheory.charFun_eq_prod_iff]
  intro ts
  have hts := hdef_all (WithLp.ofLp ts)
  rw [jointCharDeficit_def, sub_eq_zero] at hts
  have hmap_pair : AEMeasurable (fun ω ↦ WithLp.toLp 2 (X ω, Y ω)) μ :=
    (WithLp.measurable_toLp 2 _).comp_aemeasurable (hX.prodMk hY)
  have hmap_comp : (μ.map (fun ω ↦ (X ω, Y ω))).map (WithLp.toLp 2) =
      μ.map (fun ω ↦ WithLp.toLp 2 (X ω, Y ω)) :=
    AEMeasurable.map_map_of_aemeasurable (WithLp.measurable_toLp 2 _).aemeasurable (hX.prodMk hY)
  rw [hmap_comp, charFun_apply, charFun_apply, charFun_apply,
    integral_map hmap_pair (by fun_prop), integral_map hX (by fun_prop),
    integral_map hY (by fun_prop)]
  have hinner_eq : ∀ ω, (⟪WithLp.toLp 2 (X ω, Y ω), ts⟫_ℝ : ℂ) * Complex.I =
      Complex.I * (⟪(WithLp.ofLp ts).1, X ω⟫_ℝ : ℂ) +
        Complex.I * (⟪(WithLp.ofLp ts).2, Y ω⟫_ℝ : ℂ) := fun ω ↦ by
    rw [WithLp.prod_inner_apply, real_inner_comm (X ω), real_inner_comm (Y ω)]; push_cast; ring
  have h1 : ∀ ω, (⟪X ω, (WithLp.ofLp ts).1⟫_ℝ : ℂ) * Complex.I =
      Complex.I * (⟪(WithLp.ofLp ts).1, X ω⟫_ℝ : ℂ) := fun _ ↦ by rw [real_inner_comm, mul_comm]
  have h2 : ∀ ω, (⟪Y ω, (WithLp.ofLp ts).2⟫_ℝ : ℂ) * Complex.I =
      Complex.I * (⟪(WithLp.ofLp ts).2, Y ω⟫_ℝ : ℂ) := fun _ ↦ by rw [real_inner_comm, mul_comm]
  simp_rw [hinner_eq, h1, h2]
  exact hts

/-- **Independence characterization for scalar-against-vector distance covariance.** For an
a.e.-measurable real random variable `T` and `n`-dimensional random vector `V` (`1 ≤ n`) with
finite first moments on a probability space `(Ω, μ)`,
`scalarVecDistanceCovSq T V μ = 0 ↔ IndepFun T V μ`. -/
theorem scalarVecDistanceCovSq_eq_zero_iff_indepFun {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (hn : 1 ≤ n) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → ℝ} {V : Ω → EuclideanSpace ℝ (Fin n)}
    (hT : AEMeasurable T μ) (hV : AEMeasurable V μ)
    (hT_int : Integrable T μ) (hV_int : Integrable (fun ω ↦ ‖V ω‖) μ) :
    scalarVecDistanceCovSq T V μ = 0 ↔ IndepFun T V μ := by
  let T1 : Ω → EuclideanSpace ℝ (Fin 1) := fun ω ↦ finOneLinearIsometryEquiv (T ω)
  have hT1_meas : AEMeasurable T1 μ :=
    finOneLinearIsometryEquiv.continuous.measurable.comp_aemeasurable hT
  have hT1_int : Integrable (fun ω ↦ ‖T1 ω‖) μ :=
    hT_int.norm.congr (Filter.Eventually.of_forall fun ω ↦
      (finOneLinearIsometryEquiv.norm_map (T ω)).symm)
  have hsc : scalarVecDistanceCovSq T V μ = distanceCovSq T1 V μ := by
    rw [scalarVecDistanceCovSq_def]; rfl
  rw [hsc, distanceCovSq_eq_zero_iff_indepFun (le_refl 1) hn hT1_meas hV hT1_int hV_int]
  refine ⟨fun hind ↦ ?_, fun hind ↦
    hind.comp finOneLinearIsometryEquiv.continuous.measurable measurable_id⟩
  have hcomp := hind.comp finOneLinearIsometryEquiv.symm.continuous.measurable measurable_id
  have heqT : (finOneLinearIsometryEquiv.symm ∘ T1) = T :=
    funext fun ω ↦ finOneLinearIsometryEquiv.symm_apply_apply (T ω)
  rwa [heqT] at hcomp

end IndependenceCharacterization

/-! ### Three-copy expectation identity -/

section ThreeCopyIdentity

private lemma integrable_comp_measurePreserving {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
    {μa : Measure α} {μb : Measure β} {f : α → β} {g : β → E}
    (hf : MeasurePreserving f μa μb) (hg : Integrable g μb) :
    Integrable (fun x ↦ g (f x)) μa := by
  rw [← hf.map_eq] at hg
  exact (integrable_map_measure hg.aestronglyMeasurable hf.measurable.aemeasurable).mp hg

private lemma integral_comp_measurePreserving {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μa : Measure α} {μb : Measure β} {f : α → β} {g : β → E}
    (hf : MeasurePreserving f μa μb) (hg : AEStronglyMeasurable g μb) :
    (∫ x, g (f x) ∂μa) = ∫ y, g y ∂μb := by
  rw [← hf.map_eq] at hg ⊢
  exact (integral_map hf.measurable.aemeasurable hg).symm

private lemma integral_add_sub_add {α G : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f₁ f₂ f₃ f₄ : α → G}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    (∫ x, (f₁ x + f₂ x) - (f₃ x + f₄ x) ∂μ) =
      ((∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ)) - ((∫ x, f₃ x ∂μ) + (∫ x, f₄ x ∂μ)) := by
  have h12 := integral_add h₁ h₂
  have h34 := integral_add h₃ h₄
  have h := integral_sub (h₁.add h₂) (h₃.add h₄)
  dsimp only [Pi.add_apply] at h12 h34 h
  rw [h, h12, h34]

private noncomputable def twoCopyProdFactor {p q : ℕ}
    (t : EuclideanSpace ℝ (Fin p)) (s : EuclideanSpace ℝ (Fin q))
    (w : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
      (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))) : ℂ :=
  (Complex.exp (Complex.I * (⟪t, w.1.1⟫_ℝ : ℂ)) -
    Complex.exp (Complex.I * (⟪t, w.2.1⟫_ℝ : ℂ))) *
  (Complex.exp (Complex.I * (⟪s, w.1.2⟫_ℝ : ℂ)) -
    Complex.exp (Complex.I * (⟪s, w.2.2⟫_ℝ : ℂ)))

private lemma measurable_twoCopyProdFactor {p q : ℕ}
    (t : EuclideanSpace ℝ (Fin p)) (s : EuclideanSpace ℝ (Fin q)) :
    Measurable (twoCopyProdFactor t s) := by
  unfold twoCopyProdFactor; fun_prop

private lemma jointCharDeficit_eq_half_prod_integral {p q : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)))
    [IsProbabilityMeasure ν]
    (t : EuclideanSpace ℝ (Fin p)) (s : EuclideanSpace ℝ (Fin q)) :
    jointCharDeficit Prod.fst Prod.snd ν t s =
      (1 / 2 : ℂ) * ∫ w, twoCopyProdFactor t s w ∂(ν.prod ν) := by
  rw [jointCharDeficit_def]
  have hint_t := integrable_exp_I_inner (μ := ν) measurable_fst.aemeasurable t
  have hint_s := integrable_exp_I_inner (μ := ν) measurable_snd.aemeasurable s
  have hint_ts : Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
      Complex.exp (Complex.I * (⟪t, z.1⟫_ℝ : ℂ) + Complex.I * (⟪s, z.2⟫_ℝ : ℂ))) ν :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun _ ↦ by
      rw [Complex.exp_add, norm_mul, Complex.norm_exp_I_mul_ofReal,
        Complex.norm_exp_I_mul_ofReal, mul_one])
  have h11 := hint_ts.comp_fst ν
  have h22 := hint_ts.comp_snd ν
  have h12 := hint_t.mul_prod hint_s
  have h21 := (hint_s.mul_prod hint_t).congr (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hexpand : ∀ w, twoCopyProdFactor t s w =
      (Complex.exp (Complex.I * (⟪t, w.1.1⟫_ℝ : ℂ) + Complex.I * (⟪s, w.1.2⟫_ℝ : ℂ)) +
        Complex.exp (Complex.I * (⟪t, w.2.1⟫_ℝ : ℂ) + Complex.I * (⟪s, w.2.2⟫_ℝ : ℂ))) -
      (Complex.exp (Complex.I * (⟪t, w.1.1⟫_ℝ : ℂ)) *
          Complex.exp (Complex.I * (⟪s, w.2.2⟫_ℝ : ℂ)) +
        Complex.exp (Complex.I * (⟪t, w.2.1⟫_ℝ : ℂ)) *
          Complex.exp (Complex.I * (⟪s, w.1.2⟫_ℝ : ℂ))) := fun _ ↦ by
    dsimp only [twoCopyProdFactor]; rw [Complex.exp_add, Complex.exp_add]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hexpand),
    integral_add_sub_add h11 h22 h12 h21]
  have hv11 : (∫ w, Complex.exp (Complex.I * (⟪t, w.1.1⟫_ℝ : ℂ) +
      Complex.I * (⟪s, w.1.2⟫_ℝ : ℂ)) ∂(ν.prod ν)) =
      ∫ z, Complex.exp (Complex.I * (⟪t, z.1⟫_ℝ : ℂ) + Complex.I * (⟪s, z.2⟫_ℝ : ℂ)) ∂ν := by
    rw [integral_prod _ h11]; simp
  have hv22 : (∫ w, Complex.exp (Complex.I * (⟪t, w.2.1⟫_ℝ : ℂ) +
      Complex.I * (⟪s, w.2.2⟫_ℝ : ℂ)) ∂(ν.prod ν)) =
      ∫ z, Complex.exp (Complex.I * (⟪t, z.1⟫_ℝ : ℂ) + Complex.I * (⟪s, z.2⟫_ℝ : ℂ)) ∂ν := by
    rw [integral_prod _ h22]; simp
  have hv12 := integral_prod_mul
    (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
      Complex.exp (Complex.I * (⟪t, z.1⟫_ℝ : ℂ)))
    (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
      Complex.exp (Complex.I * (⟪s, z.2⟫_ℝ : ℂ))) (μ := ν) (ν := ν)
  have hv21_raw := integral_prod_mul
    (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
      Complex.exp (Complex.I * (⟪s, z.2⟫_ℝ : ℂ)))
    (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
      Complex.exp (Complex.I * (⟪t, z.1⟫_ℝ : ℂ))) (μ := ν) (ν := ν)
  have hv21 : (∫ w, Complex.exp (Complex.I * (⟪t, w.2.1⟫_ℝ : ℂ)) *
      Complex.exp (Complex.I * (⟪s, w.1.2⟫_ℝ : ℂ)) ∂(ν.prod ν)) =
      (∫ z, Complex.exp (Complex.I * (⟪t, z.1⟫_ℝ : ℂ)) ∂ν) *
        (∫ z, Complex.exp (Complex.I * (⟪s, z.2⟫_ℝ : ℂ)) ∂ν) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _), hv21_raw, mul_comm]
  rw [hv11, hv22, hv12, hv21]
  ring

private lemma distanceCovSq_map_prod {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    {μ : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin p)} {Y : Ω → EuclideanSpace ℝ (Fin q)}
    (hXY : AEMeasurable (fun ω ↦ (X ω, Y ω)) μ) :
    distanceCovSq X Y μ = distanceCovSq Prod.fst Prod.snd (μ.map (fun ω ↦ (X ω, Y ω))) := by
  rw [distanceCovSq_def, distanceCovSq_def]
  congr 2; ext ts; congr 2
  rw [jointCharDeficit_def, jointCharDeficit_def,
    integral_map hXY (by fun_prop), integral_map hXY (by fun_prop),
    integral_map hXY (by fun_prop)]

private lemma norm_sq_jointCharDeficit_eq_quarter_fourCopy {p q : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)))
    [IsProbabilityMeasure ν]
    (ts : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :
    ‖jointCharDeficit Prod.fst Prod.snd ν ts.1 ts.2‖ ^ 2 /
        (‖ts.1‖ ^ (p + 1) * ‖ts.2‖ ^ (q + 1)) =
      (1 / 4 : ℝ) * ∫ f, szekelyFourPointKernel (ts, f)
        ∂(Measure.pi (fun _ : Fin 4 ↦ ν)) := by
  let νpi : Measure (Fin 4 → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :=
    Measure.pi (fun _ : Fin 4 ↦ ν)
  have hexp_conj : ∀ {r : ℕ} (v x : EuclideanSpace ℝ (Fin r)),
      Complex.exp (Complex.I * (⟪-v, x⟫_ℝ : ℂ)) =
        starRingEnd ℂ (Complex.exp (Complex.I * (⟪v, x⟫_ℝ : ℂ))) := fun _ _ ↦ by
    rw [← Complex.exp_conj]; congr 1; simp [inner_neg_left]
  have hconj : jointCharDeficit Prod.fst Prod.snd ν (-ts.1) (-ts.2) =
      starRingEnd ℂ (jointCharDeficit Prod.fst Prod.snd ν ts.1 ts.2) := by
    rw [jointCharDeficit_def, jointCharDeficit_def, map_sub, map_mul,
      ← integral_conj, ← integral_conj, ← integral_conj]
    congr 1
    · refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [Complex.exp_add, Complex.exp_add, map_mul, hexp_conj, hexp_conj]
    · congr 1 <;> exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ hexp_conj _ _)
  have hnorm_sq_c : (‖jointCharDeficit Prod.fst Prod.snd ν ts.1 ts.2‖ ^ 2 : ℝ) =
      (jointCharDeficit Prod.fst Prod.snd ν ts.1 ts.2 *
        jointCharDeficit Prod.fst Prod.snd ν (-ts.1) (-ts.2)).re := by
    rw [hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  let g₀₁ : (Fin 4 → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) → ℂ :=
    fun f ↦ twoCopyProdFactor ts.1 ts.2 (f 0, f 1)
  let g₂₃ : (Fin 4 → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) → ℂ :=
    fun f ↦ twoCopyProdFactor (-ts.1) (-ts.2) (f 2, f 3)
  have hind_g : IndepFun g₀₁ g₂₃ νpi :=
    ((iIndepFun_pi (μ := fun _ : Fin 4 ↦ ν)
      (fun _ ↦ aemeasurable_id)).indepFun_prodMk_prodMk
      (fun _ ↦ measurable_pi_apply _) 0 1 2 3 (by decide) (by decide) (by decide)
      (by decide)).comp (measurable_twoCopyProdFactor ts.1 ts.2)
      (measurable_twoCopyProdFactor (-ts.1) (-ts.2))
  have hg01_eq := integral_comp_measurePreserving
    (TauCeti.measurePreserving_eval_pair (fun _ : Fin 4 ↦ ν) (by decide : (0 : Fin 4) ≠ 1))
    (measurable_twoCopyProdFactor ts.1 ts.2).aestronglyMeasurable
  have hg23_eq := integral_comp_measurePreserving
    (TauCeti.measurePreserving_eval_pair (fun _ : Fin 4 ↦ ν) (by decide : (2 : Fin 4) ≠ 3))
    (measurable_twoCopyProdFactor (-ts.1) (-ts.2)).aestronglyMeasurable
  have hmeas_factor : ∀ {r : ℕ} (v : EuclideanSpace ℝ (Fin r))
      (c₀ c₁ c₂ c₃ : (Fin 4 → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) →
        EuclideanSpace ℝ (Fin r)),
      Measurable c₀ → Measurable c₁ → Measurable c₂ → Measurable c₃ →
      Measurable (fun f ↦ szekelyFourPointFactor v (c₀ f) (c₁ f) (c₂ f) (c₃ f)) := by
    intro r v c₀ c₁ c₂ c₃ h0 h1 h2 h3
    have hfun : (fun f ↦ szekelyFourPointFactor v (c₀ f) (c₁ f) (c₂ f) (c₃ f)) =
        fun f ↦ (Complex.exp (Complex.I * (⟪v, c₀ f⟫_ℝ : ℂ)) -
          Complex.exp (Complex.I * (⟪v, c₁ f⟫_ℝ : ℂ))) *
          (Complex.exp (Complex.I * (⟪-v, c₂ f⟫_ℝ : ℂ)) -
            Complex.exp (Complex.I * (⟪-v, c₃ f⟫_ℝ : ℂ))) :=
      funext fun f ↦ szekelyFourPointFactor_def v (c₀ f) (c₁ f) (c₂ f) (c₃ f)
    rw [hfun]; fun_prop
  have hmul_prod : jointCharDeficit Prod.fst Prod.snd ν ts.1 ts.2 *
      jointCharDeficit Prod.fst Prod.snd ν (-ts.1) (-ts.2) =
      (1 / 4 : ℂ) * ∫ f,
        szekelyFourPointFactor ts.1 (f 0).1 (f 1).1 (f 2).1 (f 3).1 *
          szekelyFourPointFactor ts.2 (f 0).2 (f 1).2 (f 2).2 (f 3).2 ∂νpi := by
    rw [jointCharDeficit_eq_half_prod_integral ν ts.1 ts.2,
      jointCharDeficit_eq_half_prod_integral ν (-ts.1) (-ts.2), ← hg01_eq, ← hg23_eq]
    have hprod_g := hind_g.integral_fun_mul_eq_mul_integral
      ((measurable_twoCopyProdFactor ts.1 ts.2).comp (by fun_prop)).aestronglyMeasurable
      ((measurable_twoCopyProdFactor (-ts.1) (-ts.2)).comp (by fun_prop)).aestronglyMeasurable
    have hpt_g : (fun f ↦ g₀₁ f * g₂₃ f) = fun f ↦
        szekelyFourPointFactor ts.1 (f 0).1 (f 1).1 (f 2).1 (f 3).1 *
          szekelyFourPointFactor ts.2 (f 0).2 (f 1).2 (f 2).2 (f 3).2 :=
      funext fun f ↦ by
        dsimp only [g₀₁, g₂₃, twoCopyProdFactor]
        rw [szekelyFourPointFactor_def, szekelyFourPointFactor_def]; ring
    rw [← hpt_g, hprod_g]; ring
  have hint_u : Integrable (fun f ↦
      szekelyFourPointFactor ts.1 (f 0).1 (f 1).1 (f 2).1 (f 3).1 *
        szekelyFourPointFactor ts.2 (f 0).2 (f 1).2 (f 2).2 (f 3).2) νpi := by
    have hm1 := hmeas_factor ts.1 (fun f ↦ (f 0).1) (fun f ↦ (f 1).1)
      (fun f ↦ (f 2).1) (fun f ↦ (f 3).1)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    have hm2 := hmeas_factor ts.2 (fun f ↦ (f 0).2) (fun f ↦ (f 1).2)
      (fun f ↦ (f 2).2) (fun f ↦ (f 3).2)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    refine (integrable_const (16 : ℝ)).mono' (hm1.mul hm2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun f ↦ ?_)
    rw [norm_mul]
    have h1 := norm_szekelyFourPointFactor_le_four ts.1 (f 0).1 (f 1).1 (f 2).1 (f 3).1
    have h2 := norm_szekelyFourPointFactor_le_four ts.2 (f 0).2 (f 1).2 (f 2).2 (f 3).2
    nlinarith [norm_nonneg (szekelyFourPointFactor ts.1 (f 0).1 (f 1).1 (f 2).1 (f 3).1),
      norm_nonneg (szekelyFourPointFactor ts.2 (f 0).2 (f 1).2 (f 2).2 (f 3).2)]
  rw [hnorm_sq_c, hmul_prod]
  have hre_comm := Complex.reCLM.integral_comp_comm hint_u
  dsimp only [Complex.reCLM_apply] at hre_comm
  have hc : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, Complex.re_ofReal_mul, ← hre_comm]
  have hkern : ∀ f, szekelyFourPointKernel (ts, f) =
      (szekelyFourPointFactor ts.1 (f 0).1 (f 1).1 (f 2).1 (f 3).1 *
        szekelyFourPointFactor ts.2 (f 0).2 (f 1).2 (f 2).2 (f 3).2).re /
        (‖ts.1‖ ^ (p + 1) * ‖ts.2‖ ^ (q + 1)) := fun f ↦ szekelyFourPointKernel_def (ts, f)
  simp_rw [hkern]
  rw [integral_div, mul_div_assoc]

private lemma integrable_pair_diff_norm_sq_prod {p q : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)))
    [IsProbabilityMeasure ν]
    (hX_int : Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦ ‖z.1‖) ν)
    (hY_int : Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦ ‖z.2‖) ν)
    (hXY_int : Integrable
      (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦ ‖z.1‖ * ‖z.2‖) ν) :
    Integrable (fun w : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
        (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ↦ ‖w.1.1 - w.2.1‖) (ν.prod ν) ∧
      Integrable (fun w : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
        (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ↦ ‖w.1.2 - w.2.2‖) (ν.prod ν) ∧
      Integrable (fun w : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
        (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ↦
        ‖w.1.1 - w.2.1‖ * ‖w.1.2 - w.2.2‖) (ν.prod ν) := by
  refine ⟨((hX_int.comp_fst ν).add (hX_int.comp_snd ν)).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_sub_le _ _),
    ((hY_int.comp_fst ν).add (hY_int.comp_snd ν)).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_sub_le _ _), ?_⟩
  have hdom := (((hXY_int.comp_fst ν).add (hX_int.mul_prod hY_int)).add
    ((hY_int.mul_prod hX_int).congr (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _))).add
    (hXY_int.comp_snd ν)
  refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  dsimp only [Pi.add_apply]
  have h1 := norm_sub_le w.1.1 w.2.1
  have h2 := norm_sub_le w.1.2 w.2.2
  nlinarith [norm_nonneg (w.1.1 - w.2.1), norm_nonneg (w.1.2 - w.2.2),
    norm_nonneg w.1.1, norm_nonneg w.2.1, norm_nonneg w.1.2, norm_nonneg w.2.2]

private lemma pi_four_pair_int_and_eq {p q : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)))
    [IsProbabilityMeasure ν]
    (hX_norm : Integrable (fun w : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
      (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ↦ ‖w.1.1 - w.2.1‖) (ν.prod ν))
    (hY_norm : Integrable (fun w : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
      (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ↦ ‖w.1.2 - w.2.2‖) (ν.prod ν))
    (a b c d : Fin 4) (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Integrable (fun f : Fin 4 → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
      ‖(f a).1 - (f b).1‖ * ‖(f c).2 - (f d).2‖) (Measure.pi (fun _ : Fin 4 ↦ ν)) ∧
    (∫ f, ‖(f a).1 - (f b).1‖ * ‖(f c).2 - (f d).2‖ ∂(Measure.pi (fun _ : Fin 4 ↦ ν))) =
      (∫ w, ‖w.1.1 - w.2.1‖ ∂(ν.prod ν)) * (∫ w, ‖w.1.2 - w.2.2‖ ∂(ν.prod ν)) := by
  let νpi : Measure (Fin 4 → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :=
    Measure.pi (fun _ : Fin 4 ↦ ν)
  have hind : IndepFun
      (fun f : Fin 4 → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦ ‖(f a).1 - (f b).1‖)
      (fun f : Fin 4 → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦ ‖(f c).2 - (f d).2‖)
      νpi :=
    ((iIndepFun_pi (μ := fun _ : Fin 4 ↦ ν) (fun _ ↦ aemeasurable_id)).indepFun_prodMk_prodMk
      (fun _ ↦ measurable_pi_apply _) a b c d hac had hbc hbd).comp
      (by fun_prop : Measurable fun w : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
        (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ↦ ‖w.1.1 - w.2.1‖)
      (by fun_prop : Measurable fun w : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
        (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ↦ ‖w.1.2 - w.2.2‖)
  have hmp1 := TauCeti.measurePreserving_eval_pair (fun _ : Fin 4 ↦ ν) hab
  have hmp2 := TauCeti.measurePreserving_eval_pair (fun _ : Fin 4 ↦ ν) hcd
  have hint1 : Integrable (fun f ↦ ‖(f a).1 - (f b).1‖) νpi :=
    integrable_comp_measurePreserving hmp1 (f := fun f : Fin 4 → _ ↦ (f a, f b)) hX_norm
  have hint2 : Integrable (fun f ↦ ‖(f c).2 - (f d).2‖) νpi :=
    integrable_comp_measurePreserving hmp2 (f := fun f : Fin 4 → _ ↦ (f c, f d)) hY_norm
  refine ⟨hind.integrable_mul hint1 hint2, ?_⟩
  rw [hind.integral_fun_mul_eq_mul_integral
      hint1.aestronglyMeasurable hint2.aestronglyMeasurable,
    integral_comp_measurePreserving hmp1 (f := fun f : Fin 4 → _ ↦ (f a, f b))
      hX_norm.aestronglyMeasurable,
    integral_comp_measurePreserving hmp2 (f := fun f : Fin 4 → _ ↦ (f c, f d))
      hY_norm.aestronglyMeasurable]

private lemma integral_fourCopyDistCombo {p q : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)))
    [IsProbabilityMeasure ν]
    (hX_int : Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦ ‖z.1‖) ν)
    (hY_int : Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦ ‖z.2‖) ν)
    (hXY_int : Integrable
      (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦ ‖z.1‖ * ‖z.2‖) ν)
    (hX_norm : Integrable (fun w : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
      (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ↦ ‖w.1.1 - w.2.1‖) (ν.prod ν))
    (hY_norm : Integrable (fun w : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
      (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ↦ ‖w.1.2 - w.2.2‖) (ν.prod ν))
    (hXY_norm : Integrable (fun w : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
      (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ↦
      ‖w.1.1 - w.2.1‖ * ‖w.1.2 - w.2.2‖) (ν.prod ν)) :
    (1 / 4 : ℝ) * ∫ f : Fin 4 → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q),
        (‖(f 0).1 - (f 3).1‖ + ‖(f 1).1 - (f 2).1‖ -
          ‖(f 0).1 - (f 2).1‖ - ‖(f 1).1 - (f 3).1‖) *
        (‖(f 0).2 - (f 3).2‖ + ‖(f 1).2 - (f 2).2‖ -
          ‖(f 0).2 - (f 2).2‖ - ‖(f 1).2 - (f 3).2‖) ∂(Measure.pi (fun _ : Fin 4 ↦ ν)) =
      (∫ w, ‖w.1.1 - w.2.1‖ * ‖w.1.2 - w.2.2‖ ∂(ν.prod ν)) -
      2 * (∫ z, ‖z.1.1 - z.2.1.1‖ * ‖z.1.2 - z.2.2.2‖ ∂(ν.prod (ν.prod ν))) +
      (∫ w, ‖w.1.1 - w.2.1‖ ∂(ν.prod ν)) * (∫ w, ‖w.1.2 - w.2.2‖ ∂(ν.prod ν)) := by
  let ν₂ := ν.prod ν
  let νpi : Measure (Fin 4 → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :=
    Measure.pi (fun _ : Fin 4 ↦ ν)
  have h3_int_val : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      Integrable (fun f : Fin 4 → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
        ‖(f a).1 - (f b).1‖ * ‖(f a).2 - (f c).2‖) νpi ∧
      (∫ f, ‖(f a).1 - (f b).1‖ * ‖(f a).2 - (f c).2‖ ∂νpi) =
        ∫ z, ‖z.1.1 - z.2.1.1‖ * ‖z.1.2 - z.2.2.2‖ ∂(ν.prod (ν.prod ν)) := by
    intro a b c hab hac hbc
    have hmp3 : MeasurePreserving (fun f : Fin 4 → _ ↦ (f a, (f b, f c))) νpi
        (ν.prod (ν.prod ν)) := by
      refine ⟨by fun_prop, ?_⟩
      have hind1 : IndepFun
          (fun f : Fin 4 → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦ f a)
          (fun f : Fin 4 → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦ (f b, f c))
          νpi :=
        ((iIndepFun_pi (μ := fun _ : Fin 4 ↦ ν) (fun _ ↦ aemeasurable_id)).indepFun_prodMk
          (fun _ ↦ measurable_pi_apply _) b c a hab.symm hac.symm).symm
      rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply a).aemeasurable
          ((measurable_pi_apply b).prodMk (measurable_pi_apply c)).aemeasurable).mp hind1,
        (measurePreserving_eval (fun _ : Fin 4 ↦ ν) a).map_eq,
        (TauCeti.measurePreserving_eval_pair (fun _ : Fin 4 ↦ ν) hbc).map_eq]
    have h3_int : Integrable (fun z :
        (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
        ((EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
         (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))) ↦
        ‖z.1.1 - z.2.1.1‖ * ‖z.1.2 - z.2.2.2‖) (ν.prod (ν.prod ν)) := by
      have hdom := (((hXY_int.comp_fst (ν.prod ν)).add
        (hX_int.mul_prod (hY_int.comp_snd ν))).add
        ((hY_int.mul_prod (hX_int.comp_fst ν)).congr
          (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _))).add
        ((hX_int.mul_prod hY_int).comp_snd ν)
      refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      dsimp only [Pi.add_apply]
      have ha' := norm_sub_le z.1.1 z.2.1.1
      have hb' := norm_sub_le z.1.2 z.2.2.2
      nlinarith [norm_nonneg (z.1.1 - z.2.1.1), norm_nonneg (z.1.2 - z.2.2.2),
        norm_nonneg z.1.1, norm_nonneg z.2.1.1, norm_nonneg z.1.2, norm_nonneg z.2.2.2]
    exact ⟨integrable_comp_measurePreserving hmp3 h3_int,
      integral_comp_measurePreserving hmp3 h3_int.aestronglyMeasurable⟩
  have hmp03 :=
    TauCeti.measurePreserving_eval_pair (fun _ : Fin 4 ↦ ν) (by decide : (0 : Fin 4) ≠ 3)
  have hi03_03 := integrable_comp_measurePreserving hmp03 hXY_norm
  have hv03_03 := integral_comp_measurePreserving hmp03 hXY_norm.aestronglyMeasurable
  obtain ⟨hi03_12, hv03_12⟩ := pi_four_pair_int_and_eq ν hX_norm hY_norm
    0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hi03_02, hv03_02⟩ := h3_int_val 0 3 2 (by decide) (by decide) (by decide)
  obtain ⟨hi30_31, hv30_31⟩ := h3_int_val 3 0 1 (by decide) (by decide) (by decide)
  have hi03_13 : Integrable
      (fun f : Fin 4 → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
        ‖(f 0).1 - (f 3).1‖ * ‖(f 1).2 - (f 3).2‖) νpi :=
    hi30_31.congr (Filter.Eventually.of_forall fun f ↦ by
      dsimp only; rw [norm_sub_rev (f 3).1, norm_sub_rev (f 3).2])
  have hv03_13 : (∫ f, ‖(f 0).1 - (f 3).1‖ * ‖(f 1).2 - (f 3).2‖ ∂νpi) =
      ∫ z, ‖z.1.1 - z.2.1.1‖ * ‖z.1.2 - z.2.2.2‖ ∂(ν.prod (ν.prod ν)) := by
    rw [← hv30_31]
    exact integral_congr_ae (Filter.Eventually.of_forall fun f ↦ by
      dsimp only; rw [norm_sub_rev (f 0).1, norm_sub_rev (f 1).2])
  let r0 : (Fin 4 → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) → ℝ := fun f ↦
    (‖(f 0).1 - (f 3).1‖ * ‖(f 0).2 - (f 3).2‖ +
      ‖(f 0).1 - (f 3).1‖ * ‖(f 1).2 - (f 2).2‖) -
    (‖(f 0).1 - (f 3).1‖ * ‖(f 0).2 - (f 2).2‖ +
      ‖(f 0).1 - (f 3).1‖ * ‖(f 1).2 - (f 3).2‖)
  have hr0_int : Integrable r0 νpi := (hi03_03.add hi03_12).sub (hi03_02.add hi03_13)
  have hr0_val : (∫ f, r0 f ∂νpi) =
      (∫ w, ‖w.1.1 - w.2.1‖ * ‖w.1.2 - w.2.2‖ ∂ν₂) -
      2 * (∫ z, ‖z.1.1 - z.2.1.1‖ * ‖z.1.2 - z.2.2.2‖ ∂(ν.prod (ν.prod ν))) +
      (∫ w, ‖w.1.1 - w.2.1‖ ∂ν₂) * (∫ w, ‖w.1.2 - w.2.2‖ ∂ν₂) := by
    dsimp only [r0]
    rw [integral_add_sub_add hi03_03 hi03_12 hi03_02 hi03_13,
      hv03_03, hv03_12, hv03_02, hv03_13]
    ring
  have hperm : ∀ σ : Equiv.Perm (Fin 4),
      Integrable (fun f ↦ r0 (fun i ↦ f (σ i))) νpi ∧
        (∫ f, r0 (fun i ↦ f (σ i)) ∂νpi) = ∫ f, r0 f ∂νpi := fun σ ↦ by
    have hmp : MeasurePreserving (fun f : Fin 4 → _ ↦ fun i ↦ f (σ i)) νpi νpi := by
      refine ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i), ?_⟩
      have hind : iIndepFun (fun i f ↦ f (σ i)) νpi :=
        (iIndepFun_pi (μ := fun _ : Fin 4 ↦ ν) fun _ ↦ aemeasurable_id).precomp σ.injective
      rw [hind.map_fun_eq_pi_map fun i ↦ (measurable_pi_apply (σ i)).aemeasurable]
      congr 1; funext i; exact (measurePreserving_eval (fun _ : Fin 4 ↦ ν) (σ i)).map_eq
    exact ⟨integrable_comp_measurePreserving hmp hr0_int,
      integral_comp_measurePreserving hmp hr0_int.aestronglyMeasurable⟩
  let σ₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  let σ₂ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  let σ₃ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  obtain ⟨hr1_int, hr1_val⟩ := hperm σ₁
  obtain ⟨hr2_int, hr2_val⟩ := hperm σ₂
  obtain ⟨hr3_int, hr3_val⟩ := hperm σ₃
  have hexp4 : (fun f : Fin 4 → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
        (‖(f 0).1 - (f 3).1‖ + ‖(f 1).1 - (f 2).1‖ -
          ‖(f 0).1 - (f 2).1‖ - ‖(f 1).1 - (f 3).1‖) *
        (‖(f 0).2 - (f 3).2‖ + ‖(f 1).2 - (f 2).2‖ -
          ‖(f 0).2 - (f 2).2‖ - ‖(f 1).2 - (f 3).2‖)) =
      fun f ↦ (r0 f + r0 (fun i ↦ f (σ₁ i))) + (r0 (fun i ↦ f (σ₂ i)) +
        r0 (fun i ↦ f (σ₃ i))) := funext fun f ↦ by
    dsimp only [r0, σ₁, σ₂, σ₃, Equiv.Perm.coe_mul, Function.comp_apply]
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 2) (by decide : (0 : Fin 4) ≠ 3),
      Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 3),
      Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 1),
      Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 1)]
    ring
  rw [hexp4]
  change (1 / 4 : ℝ) * ∫ f, (r0 f + r0 (fun i ↦ f (σ₁ i))) +
      (r0 (fun i ↦ f (σ₂ i)) + r0 (fun i ↦ f (σ₃ i))) ∂νpi = _
  have h01 := integral_add hr0_int hr1_int
  have h23 := integral_add hr2_int hr3_int
  have h0123 := integral_add (hr0_int.add hr1_int) (hr2_int.add hr3_int)
  dsimp only [Pi.add_apply] at h01 h23 h0123
  rw [h0123, h01, h23, hr1_val, hr2_val, hr3_val, hr0_val]
  ring

private lemma distanceCovSq_measure_threeCopy {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (ν : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)))
    [IsProbabilityMeasure ν]
    (hX_int : Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦ ‖z.1‖) ν)
    (hY_int : Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦ ‖z.2‖) ν)
    (hXY_int : Integrable
      (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦ ‖z.1‖ * ‖z.2‖) ν) :
    distanceCovSq Prod.fst Prod.snd ν =
      (∫ w, ‖w.1.1 - w.2.1‖ * ‖w.1.2 - w.2.2‖ ∂(ν.prod ν)) -
      2 * (∫ z, ‖z.1.1 - z.2.1.1‖ * ‖z.1.2 - z.2.2.2‖ ∂(ν.prod (ν.prod ν))) +
      (∫ w, ‖w.1.1 - w.2.1‖ ∂(ν.prod ν)) * (∫ w, ‖w.1.2 - w.2.2‖ ∂(ν.prod ν)) := by
  let νpi : Measure (Fin 4 → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :=
    Measure.pi (fun _ : Fin 4 ↦ ν)
  obtain ⟨hX_norm, hY_norm, hXY_norm⟩ := integrable_pair_diff_norm_sq_prod ν hX_int hY_int hXY_int
  have hF_int : Integrable szekelyFourPointKernel (volume.prod νpi) := by
    rw [integrable_prod_iff' measurable_szekelyFourPointKernel.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun f ↦
      integrable_szekelyFourPointKernel_slice hp hq f, ?_⟩
    have hc1 := integrable_comp_measurePreserving
      (TauCeti.measurePreserving_eval_pair (fun _ : Fin 4 ↦ ν) (by decide : (0 : Fin 4) ≠ 1))
      hXY_norm
    have hc2 := (pi_four_pair_int_and_eq ν hX_norm hY_norm
      0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
    have hc3 := (pi_four_pair_int_and_eq ν hX_norm hY_norm
      2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
    have hc4 := integrable_comp_measurePreserving
      (TauCeti.measurePreserving_eval_pair (fun _ : Fin 4 ↦ ν) (by decide : (2 : Fin 4) ≠ 3))
      hXY_norm
    have hdom4 : Integrable
        (fun f : Fin 4 → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
          (cappedRadialConstant p * (‖(f 0).1 - (f 1).1‖ + ‖(f 2).1 - (f 3).1‖) / 2) *
          (cappedRadialConstant q * (‖(f 0).2 - (f 1).2‖ + ‖(f 2).2 - (f 3).2‖) / 2)) νpi :=
      ((((hc1.add hc2).add hc3).add hc4).const_mul
        (cappedRadialConstant p * cappedRadialConstant q / 4)).congr
        (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)
    have hint_right_meas : AEStronglyMeasurable
        (fun f : Fin 4 → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
          ∫ ts : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q),
            ‖szekelyFourPointKernel (ts, f)‖ ∂volume) νpi :=
      measurable_szekelyFourPointKernel.norm.stronglyMeasurable
        |>.integral_prod_left'.aestronglyMeasurable
    refine hdom4.mono' hint_right_meas (Filter.Eventually.of_forall fun f ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact integral_norm_szekelyFourPointKernel_le hp hq f
  rw [distanceCovSq_def, integral_congr_ae (Filter.Eventually.of_forall
      (norm_sq_jointCharDeficit_eq_quarter_fourCopy ν)),
    integral_const_mul, ← integral_prod szekelyFourPointKernel hF_int,
    integral_prod_symm szekelyFourPointKernel hF_int,
    integral_congr_ae (Filter.Eventually.of_forall fun f ↦
      integral_szekelyFourPointKernel_slice hp hq f),
    integral_const_mul]
  have hpos : szekelyConstant p * szekelyConstant q ≠ 0 :=
    (mul_pos (szekelyConstant_pos hp) (szekelyConstant_pos hq)).ne'
  rw [mul_left_comm (szekelyConstant p * szekelyConstant q)⁻¹ (1 / 4 : ℝ),
    ← mul_assoc (szekelyConstant p * szekelyConstant q)⁻¹, inv_mul_cancel₀ hpos, one_mul]
  exact integral_fourCopyDistCombo ν hX_int hY_int hXY_int hX_norm hY_norm hXY_norm


/-- **Székely–Rizzo–Bakirov three-copy expectation identity (`distanceCovSq_eq_threeCopy`).**
Let `(X₀, Y₀)`, `(X₁, Y₁)`, `(X₂, Y₂)` be three independent, identically distributed pairs of
random vectors in `ℝ^p × ℝ^q` (`1 ≤ p`, `1 ≤ q`) on a probability space `(Ω, P)` satisfying
`Integrable (fun ω ↦ ‖X₀ ω‖) P`, `Integrable (fun ω ↦ ‖Y₀ ω‖) P`, and
`Integrable (fun ω ↦ ‖X₀ ω‖ * ‖Y₀ ω‖) P`. Then `distanceCovSq X₀ Y₀ P` equals
`E[‖X₀ - X₁‖ ‖Y₀ - Y₁‖] - 2 E[‖X₀ - X₁‖ ‖Y₀ - Y₂‖] + E[‖X₀ - X₁‖] E[‖Y₀ - Y₁‖]`. -/
theorem distanceCovSq_eq_threeCopy {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {P : Measure Ω} [IsProbabilityMeasure P]
    {X₀ X₁ X₂ : Ω → EuclideanSpace ℝ (Fin p)}
    {Y₀ Y₁ Y₂ : Ω → EuclideanSpace ℝ (Fin q)}
    (hind : iIndepFun ![fun ω ↦ (X₀ ω, Y₀ ω), fun ω ↦ (X₁ ω, Y₁ ω), fun ω ↦ (X₂ ω, Y₂ ω)] P)
    (hid₁ : IdentDistrib (fun ω ↦ (X₁ ω, Y₁ ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    (hid₂ : IdentDistrib (fun ω ↦ (X₂ ω, Y₂ ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    (hX₀_int : Integrable (fun ω ↦ ‖X₀ ω‖) P)
    (hY₀_int : Integrable (fun ω ↦ ‖Y₀ ω‖) P)
    (hXY₀_int : Integrable (fun ω ↦ ‖X₀ ω‖ * ‖Y₀ ω‖) P) :
    distanceCovSq X₀ Y₀ P =
      (∫ ω, ‖X₀ ω - X₁ ω‖ * ‖Y₀ ω - Y₁ ω‖ ∂P) -
      2 * (∫ ω, ‖X₀ ω - X₁ ω‖ * ‖Y₀ ω - Y₂ ω‖ ∂P) +
      (∫ ω, ‖X₀ ω - X₁ ω‖ ∂P) * (∫ ω, ‖Y₀ ω - Y₁ ω‖ ∂P) := by
  let Z : Fin 3 → Ω → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) :=
    ![fun ω ↦ (X₀ ω, Y₀ ω), fun ω ↦ (X₁ ω, Y₁ ω), fun ω ↦ (X₂ ω, Y₂ ω)]
  have hZ0_meas : AEMeasurable (Z 0) P := hid₁.aemeasurable_snd
  have hZ1_meas : AEMeasurable (Z 1) P := hid₁.aemeasurable_fst
  have hZ2_meas : AEMeasurable (Z 2) P := hid₂.aemeasurable_fst
  have hZ_meas : ∀ i : Fin 3, AEMeasurable (Z i) P := fun i ↦ by
    fin_cases i
    · exact hZ0_meas
    · exact hZ1_meas
    · exact hZ2_meas
  let ν : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) := P.map (Z 0)
  have hmap1 : P.map (Z 1) = ν := hid₁.map_eq
  have hmap2 : P.map (Z 2) = ν := hid₂.map_eq
  have hν_X : Integrable (fun z ↦ ‖z.1‖) ν :=
    (integrable_map_measure (by fun_prop) hZ0_meas).mpr hX₀_int
  have hν_Y : Integrable (fun z ↦ ‖z.2‖) ν :=
    (integrable_map_measure (by fun_prop) hZ0_meas).mpr hY₀_int
  have hν_XY : Integrable (fun z ↦ ‖z.1‖ * ‖z.2‖) ν :=
    (integrable_map_measure (by fun_prop) hZ0_meas).mpr hXY₀_int
  rw [distanceCovSq_map_prod hZ0_meas]
  change distanceCovSq Prod.fst Prod.snd ν = _
  rw [distanceCovSq_measure_threeCopy hp hq ν hν_X hν_Y hν_XY]
  have hmap01 : P.map (fun ω ↦ (Z 0 ω, Z 1 ω)) = ν.prod ν := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hZ0_meas hZ1_meas).mp
      (hind.indepFun (by decide : (0 : Fin 3) ≠ 1)), hmap1]
  have hmap12 : P.map (fun ω ↦ (Z 1 ω, Z 2 ω)) = ν.prod ν := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hZ1_meas hZ2_meas).mp
      (hind.indepFun (by decide : (1 : Fin 3) ≠ 2)), hmap1, hmap2]
  have hmap012 : P.map (fun ω ↦ (Z 0 ω, (Z 1 ω, Z 2 ω))) = ν.prod (ν.prod ν) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hZ0_meas (hZ1_meas.prodMk hZ2_meas)).mp
      (hind.indepFun_prodMk₀ hZ_meas 1 2 0 (by decide) (by decide)).symm, hmap12]
  have hterm1 : (∫ w, ‖w.1.1 - w.2.1‖ * ‖w.1.2 - w.2.2‖ ∂(ν.prod ν)) =
      ∫ ω, ‖X₀ ω - X₁ ω‖ * ‖Y₀ ω - Y₁ ω‖ ∂P := by
    rw [← hmap01, integral_map (hZ0_meas.prodMk hZ1_meas) (by fun_prop)]; rfl
  have hterm2 : (∫ z, ‖z.1.1 - z.2.1.1‖ * ‖z.1.2 - z.2.2.2‖ ∂(ν.prod (ν.prod ν))) =
      ∫ ω, ‖X₀ ω - X₁ ω‖ * ‖Y₀ ω - Y₂ ω‖ ∂P := by
    rw [← hmap012, integral_map (hZ0_meas.prodMk (hZ1_meas.prodMk hZ2_meas)) (by fun_prop)]; rfl
  have hterm3 : (∫ w, ‖w.1.1 - w.2.1‖ ∂(ν.prod ν)) = ∫ ω, ‖X₀ ω - X₁ ω‖ ∂P := by
    rw [← hmap01, integral_map (hZ0_meas.prodMk hZ1_meas) (by fun_prop)]; rfl
  have hterm4 : (∫ w, ‖w.1.2 - w.2.2‖ ∂(ν.prod ν)) = ∫ ω, ‖Y₀ ω - Y₁ ω‖ ∂P := by
    rw [← hmap01, integral_map (hZ0_meas.prodMk hZ1_meas) (by fun_prop)]; rfl
  rw [hterm1, hterm2, hterm3, hterm4]

/-- **Three-copy expectation identity for scalar-against-vector distance covariance.**
Let `(T₀, V₀)`, `(T₁, V₁)`, `(T₂, V₂)` be three i.i.d. pairs in `ℝ × EuclideanSpace ℝ (Fin n)`
(`1 ≤ n`) on a probability space `(Ω, P)` with `Integrable T₀ P`,
`Integrable (fun ω ↦ ‖V₀ ω‖) P`, and `Integrable (fun ω ↦ |T₀ ω| * ‖V₀ ω‖) P`. Then
`scalarVecDistanceCovSq T₀ V₀ P` equals
`E[|T₀ - T₁| ‖V₀ - V₁‖] - 2 E[|T₀ - T₁| ‖V₀ - V₂‖] + E[|T₀ - T₁|] E[‖V₀ - V₁‖]`. -/
theorem scalarVecDistanceCovSq_eq_threeCopy {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (hn : 1 ≤ n) {P : Measure Ω} [IsProbabilityMeasure P]
    {T₀ T₁ T₂ : Ω → ℝ} {V₀ V₁ V₂ : Ω → EuclideanSpace ℝ (Fin n)}
    (hind : iIndepFun ![fun ω ↦ (T₀ ω, V₀ ω), fun ω ↦ (T₁ ω, V₁ ω), fun ω ↦ (T₂ ω, V₂ ω)] P)
    (hid₁ : IdentDistrib (fun ω ↦ (T₁ ω, V₁ ω)) (fun ω ↦ (T₀ ω, V₀ ω)) P P)
    (hid₂ : IdentDistrib (fun ω ↦ (T₂ ω, V₂ ω)) (fun ω ↦ (T₀ ω, V₀ ω)) P P)
    (hT₀_int : Integrable T₀ P)
    (hV₀_int : Integrable (fun ω ↦ ‖V₀ ω‖) P)
    (hTV₀_int : Integrable (fun ω ↦ |T₀ ω| * ‖V₀ ω‖) P) :
    scalarVecDistanceCovSq T₀ V₀ P =
      (∫ ω, |T₀ ω - T₁ ω| * ‖V₀ ω - V₁ ω‖ ∂P) -
      2 * (∫ ω, |T₀ ω - T₁ ω| * ‖V₀ ω - V₂ ω‖ ∂P) +
      (∫ ω, |T₀ ω - T₁ ω| ∂P) * (∫ ω, ‖V₀ ω - V₁ ω‖ ∂P) := by
  let φ : ℝ × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin n) :=
    fun p ↦ (finOneLinearIsometryEquiv p.1, p.2)
  have hφ_meas : Measurable φ := by fun_prop
  have hind' : iIndepFun
      ![fun ω ↦ (finOneLinearIsometryEquiv (T₀ ω), V₀ ω),
        fun ω ↦ (finOneLinearIsometryEquiv (T₁ ω), V₁ ω),
        fun ω ↦ (finOneLinearIsometryEquiv (T₂ ω), V₂ ω)] P :=
    (hind.comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)).congr fun i ↦ by fin_cases i <;> rfl
  have hT₀_norm_int : Integrable (fun ω ↦ ‖finOneLinearIsometryEquiv (T₀ ω)‖) P :=
    hT₀_int.norm.congr (Filter.Eventually.of_forall fun ω ↦
      (finOneLinearIsometryEquiv.norm_map (T₀ ω)).symm)
  have hTV₀_norm_int : Integrable
      (fun ω ↦ ‖finOneLinearIsometryEquiv (T₀ ω)‖ * ‖V₀ ω‖) P :=
    hTV₀_int.congr (Filter.Eventually.of_forall fun _ ↦ by
      simp only [finOneLinearIsometryEquiv.norm_map, Real.norm_eq_abs])
  have hsc : scalarVecDistanceCovSq T₀ V₀ P =
      distanceCovSq (fun ω ↦ finOneLinearIsometryEquiv (T₀ ω)) V₀ P := by
    rw [scalarVecDistanceCovSq_def]; rfl
  rw [hsc, distanceCovSq_eq_threeCopy (le_refl 1) hn hind' (hid₁.comp hφ_meas) (hid₂.comp hφ_meas)
    hT₀_norm_int hV₀_int hTV₀_norm_int]
  have hsub : ∀ a b : ℝ,
      ‖finOneLinearIsometryEquiv a - finOneLinearIsometryEquiv b‖ = |a - b| := fun a b ↦ by
    rw [← map_sub, finOneLinearIsometryEquiv.norm_map, Real.norm_eq_abs]
  simp_rw [hsub]

end ThreeCopyIdentity

/-! ### Concrete Rademacher positive and dependent witnesses -/

section RademacherWitnesses

private lemma integral_rademacher_pair {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
    (∫ p, g p ∂(TauCeti.Probability.rademacherMeasure.prod
      TauCeti.Probability.rademacherMeasure)) =
      (g (-1, -1) + g (-1, 1) + g (1, -1) + g (1, 1)) / 4 := by
  have hint : Integrable g (TauCeti.Probability.rademacherMeasure.prod
      TauCeti.Probability.rademacherMeasure) :=
    (integrable_prod_iff hg.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall fun _ ↦ TauCeti.Probability.integrable_rademacherMeasure _,
        TauCeti.Probability.integrable_rademacherMeasure _⟩
  rw [integral_prod _ hint]
  simp only [TauCeti.Probability.integral_rademacherMeasure, smul_eq_mul]
  ring

/-- **Independent Rademacher witness (`distanceCovSq = 0`).** On the product probability space
`(ℝ × ℝ, rademacherMeasure.prod rademacherMeasure)`, the two independent coordinate Rademacher
variables have zero squared distance covariance. -/
theorem distanceCovSq_rademacher_indep_eq_zero :
    scalarVecDistanceCovSq (Prod.fst : ℝ × ℝ → ℝ)
      (fun ω : ℝ × ℝ ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ ω.2))
      (TauCeti.Probability.rademacherMeasure.prod TauCeti.Probability.rademacherMeasure) = 0 := by
  let μ := TauCeti.Probability.rademacherMeasure
  have hind : IndepFun (Prod.fst : ℝ × ℝ → ℝ)
      (fun ω : ℝ × ℝ ↦ finOneLinearIsometryEquiv ω.2) (μ.prod μ) :=
    indepFun_prod (X := id) (Y := finOneLinearIsometryEquiv)
      measurable_id finOneLinearIsometryEquiv.continuous.measurable
  have h1 : Integrable (Prod.fst : ℝ × ℝ → ℝ) (μ.prod μ) :=
    (TauCeti.Probability.integrable_rademacherMeasure (id : ℝ → ℝ)).comp_fst μ
  have h2 : Integrable (fun ω : ℝ × ℝ ↦ ‖finOneLinearIsometryEquiv ω.2‖) (μ.prod μ) :=
    (TauCeti.Probability.integrable_rademacherMeasure
      (fun r : ℝ ↦ ‖finOneLinearIsometryEquiv r‖)).comp_snd μ
  exact (scalarVecDistanceCovSq_eq_zero_iff_indepFun (le_refl 1)
    measurable_fst.aemeasurable
    (finOneLinearIsometryEquiv.continuous.measurable.comp measurable_snd).aemeasurable
    h1 h2).mpr hind

/-- **Identical Rademacher witness (`distanceCovSq = 1`).** Under `rademacherMeasure` on `ℝ`, a
Rademacher random variable embedded in `EuclideanSpace ℝ (Fin 1)` has exact self-distance
covariance (squared distance variance) equal to `1`. -/
theorem distanceCovSq_rademacher_self_eq_one :
    distanceCovSq
      (fun x : ℝ ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ x))
      (fun x : ℝ ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ x))
      TauCeti.Probability.rademacherMeasure = 1 := by
  let e1 : ℝ → EuclideanSpace ℝ (Fin 1) := finOneLinearIsometryEquiv
  let d : ℝ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := fun x ↦ (e1 x, e1 x)
  have hd : Measurable d := by dsimp only [d, e1]; fun_prop
  have hsub_e1 : ∀ x y : ℝ, ‖e1 x - e1 y‖ = |x - y| := fun x y ↦ by
    rw [← map_sub, finOneLinearIsometryEquiv.norm_map, Real.norm_eq_abs]
  let ν := TauCeti.Probability.rademacherMeasure.map d
  have h1 : Integrable (fun z ↦ ‖z.1‖) ν :=
    (integrable_map_measure (by fun_prop) hd.aemeasurable).mpr
      (TauCeti.Probability.integrable_rademacherMeasure _)
  have h2 : Integrable (fun z ↦ ‖z.2‖) ν :=
    (integrable_map_measure (by fun_prop) hd.aemeasurable).mpr
      (TauCeti.Probability.integrable_rademacherMeasure _)
  have h3 : Integrable (fun z ↦ ‖z.1‖ * ‖z.2‖) ν :=
    (integrable_map_measure (by fun_prop) hd.aemeasurable).mpr
      (TauCeti.Probability.integrable_rademacherMeasure _)
  change distanceCovSq e1 e1 TauCeti.Probability.rademacherMeasure = 1
  rw [distanceCovSq_map_prod hd.aemeasurable]
  change distanceCovSq Prod.fst Prod.snd ν = 1
  rw [distanceCovSq_measure_threeCopy (le_refl 1) (le_refl 1) ν h1 h2 h3]
  have hprod2 : ν.prod ν =
      (TauCeti.Probability.rademacherMeasure.prod
        TauCeti.Probability.rademacherMeasure).map (Prod.map d d) :=
    Measure.map_prod_map _ _ hd hd
  have hprod3 : ν.prod (ν.prod ν) =
      (TauCeti.Probability.rademacherMeasure.prod
        (TauCeti.Probability.rademacherMeasure.prod
          TauCeti.Probability.rademacherMeasure)).map (Prod.map d (Prod.map d d)) := by
    rw [hprod2]; exact Measure.map_prod_map _ _ hd (hd.prodMap hd)
  have eval2_sq : (∫ w, ‖w.1.1 - w.2.1‖ * ‖w.1.2 - w.2.2‖ ∂(ν.prod ν)) = 2 := by
    rw [hprod2, integral_map (hd.prodMap hd).aemeasurable (by fun_prop)]
    have hcongr : ∀ p : ℝ × ℝ,
        ‖(Prod.map d d p).1.1 - (Prod.map d d p).2.1‖ *
          ‖(Prod.map d d p).1.2 - (Prod.map d d p).2.2‖ = (p.1 - p.2) ^ 2 := fun p ↦ by
      change ‖e1 p.1 - e1 p.2‖ * ‖e1 p.1 - e1 p.2‖ = (p.1 - p.2) ^ 2
      rw [hsub_e1, ← sq, sq_abs]
    rw [integral_congr_ae (Filter.Eventually.of_forall hcongr),
      integral_rademacher_pair (by fun_prop)]
    norm_num
  have eval2_lin1 : (∫ w, ‖w.1.1 - w.2.1‖ ∂(ν.prod ν)) = 1 := by
    rw [hprod2, integral_map (hd.prodMap hd).aemeasurable (by fun_prop)]
    have hcongr : ∀ p : ℝ × ℝ, ‖(Prod.map d d p).1.1 - (Prod.map d d p).2.1‖ = |p.1 - p.2| :=
      fun p ↦ hsub_e1 p.1 p.2
    rw [integral_congr_ae (Filter.Eventually.of_forall hcongr),
      integral_rademacher_pair (by fun_prop)]
    norm_num
  have eval2_lin2 : (∫ w, ‖w.1.2 - w.2.2‖ ∂(ν.prod ν)) = 1 := by
    rw [hprod2, integral_map (hd.prodMap hd).aemeasurable (by fun_prop)]
    have hcongr : ∀ p : ℝ × ℝ, ‖(Prod.map d d p).1.2 - (Prod.map d d p).2.2‖ = |p.1 - p.2| :=
      fun p ↦ hsub_e1 p.1 p.2
    rw [integral_congr_ae (Filter.Eventually.of_forall hcongr),
      integral_rademacher_pair (by fun_prop)]
    norm_num
  have eval3 : (∫ z, ‖z.1.1 - z.2.1.1‖ * ‖z.1.2 - z.2.2.2‖ ∂(ν.prod (ν.prod ν))) = 1 := by
    rw [hprod3, integral_map (hd.prodMap (hd.prodMap hd)).aemeasurable (by fun_prop)]
    have hcongr : ∀ p : ℝ × (ℝ × ℝ),
        ‖(Prod.map d (Prod.map d d) p).1.1 - (Prod.map d (Prod.map d d) p).2.1.1‖ *
          ‖(Prod.map d (Prod.map d d) p).1.2 - (Prod.map d (Prod.map d d) p).2.2.2‖ =
          |p.1 - p.2.1| * |p.1 - p.2.2| := fun p ↦ by
      change ‖e1 p.1 - e1 p.2.1‖ * ‖e1 p.1 - e1 p.2.2‖ = _
      rw [hsub_e1, hsub_e1]
    have hint2 : ∀ x : ℝ, Integrable (fun q : ℝ × ℝ ↦ |x - q.1| * |x - q.2|)
        (TauCeti.Probability.rademacherMeasure.prod TauCeti.Probability.rademacherMeasure) :=
      fun _ ↦ (integrable_prod_iff (by fun_prop)).mpr
        ⟨Filter.Eventually.of_forall fun _ ↦ TauCeti.Probability.integrable_rademacherMeasure _,
          TauCeti.Probability.integrable_rademacherMeasure _⟩
    have hint3 : Integrable (fun p : ℝ × (ℝ × ℝ) ↦ |p.1 - p.2.1| * |p.1 - p.2.2|)
        (TauCeti.Probability.rademacherMeasure.prod
          (TauCeti.Probability.rademacherMeasure.prod TauCeti.Probability.rademacherMeasure)) :=
      (integrable_prod_iff (by fun_prop)).mpr
        ⟨Filter.Eventually.of_forall hint2, TauCeti.Probability.integrable_rademacherMeasure _⟩
    rw [integral_congr_ae (Filter.Eventually.of_forall hcongr), integral_prod _ hint3,
      TauCeti.Probability.integral_rademacherMeasure]
    simp only [smul_eq_mul, integral_rademacher_pair (by fun_prop :
        Measurable fun q : ℝ × ℝ ↦ |-1 - q.1| * |-1 - q.2|),
      integral_rademacher_pair (by fun_prop :
        Measurable fun q : ℝ × ℝ ↦ |1 - q.1| * |1 - q.2|)]
    norm_num
  rw [eval2_sq, eval3, eval2_lin1, eval2_lin2]
  norm_num

/-- Strict positivity of the identical Rademacher self-distance covariance witness. -/
theorem distanceCovSq_rademacher_self_pos :
    0 < distanceCovSq
      (fun x : ℝ ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ x))
      (fun x : ℝ ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ x))
      TauCeti.Probability.rademacherMeasure := by
  rw [distanceCovSq_rademacher_self_eq_one]
  exact zero_lt_one

/-- Unit squared distance correlation (`distanceCorrSq = 1`) on the identical Rademacher witness. -/
theorem distanceCorrSq_rademacher_self_eq_one :
    distanceCorrSq
      (fun x : ℝ ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ x))
      (fun x : ℝ ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ x))
      TauCeti.Probability.rademacherMeasure = 1 := by
  rw [distanceCorrSq_def, distanceVarSq_def, distanceCovSq_rademacher_self_eq_one]
  norm_num

end RademacherWitnesses

end ProbabilityTheory
