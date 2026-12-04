module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.Moments.SecondMomentMatrix
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Expectation Bounds for Standard Gaussian Euclidean Norms

Jensen upper expectation bound and sharp dimension-explicit lower expectation bounds for the
Euclidean norm `‖g‖` of a standard Gaussian random vector `g ~ stdGaussian (EuclideanSpace ℝ ι)`
over any finite index type `ι`, building on the second and fourth moments from
`PaperLib.Probability.Moments.SecondMomentMatrix`.

## Main declarations

* `ProbabilityTheory.integral_norm_stdGaussian_le_sqrt`: Jensen upper bound
  `𝔼[‖g‖] ≤ √(Fintype.card ι)`.
* `ProbabilityTheory.card_div_sqrt_card_add_two_le_integral_norm_stdGaussian`: sharp moment lower
  bound `d / √(d + 2) ≤ 𝔼[‖g‖]` for `d := Fintype.card ι`.
* `ProbabilityTheory.four_fifths_sqrt_le_integral_norm_stdGaussian`: explicit constant bound
  `(4 / 5) √d ≤ 𝔼[‖g‖]` whenever `4 ≤ Fintype.card ι`.
* `ProbabilityTheory.integral_norm_stdGaussian_fin_zero`,
  `ProbabilityTheory.integral_norm_stdGaussian_fin_one`: boundary evaluations on `Fin 0` and
  `Fin 1` (`√(2 / π) < 4 / 5`), witnessing sharpness of the dimension threshold `4 ≤ d`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal

namespace ProbabilityTheory

section MomentsAndUpper

variable {ι : Type*} [Fintype ι]

/-- **Jensen Euclidean-norm upper bound for standard Gaussians**:
`𝔼_{g ~ N(0, I)}[‖g‖] ≤ √(Fintype.card ι)`. -/
theorem integral_norm_stdGaussian_le_sqrt :
    ∫ g : EuclideanSpace ℝ ι, ‖g‖ ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      Real.sqrt (Fintype.card ι) := by
  have hvar := variance_nonneg (fun g : EuclideanSpace ℝ ι ↦ ‖g‖)
    (stdGaussian (EuclideanSpace ℝ ι))
  rw [variance_eq_sub
      (by simpa using (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ ι))).norm)]
    at hvar
  exact Real.le_sqrt_of_sq_le <| by
    have hsq := integral_norm_sq_stdGaussian (ι := ι)
    dsimp only [Pi.pow_apply] at hvar
    linarith

end MomentsAndUpper

section LowerBounds

variable {ι : Type*} [Fintype ι]

/-- **Sharp second/fourth-moment lower bound on the expected Euclidean norm of a standard Gaussian
vector**: for every finite index type `ι` of cardinality `d`,
`d / √(d + 2) ≤ 𝔼_{g ~ N(0, I)}[‖g‖]`. -/
theorem card_div_sqrt_card_add_two_le_integral_norm_stdGaussian :
    (Fintype.card ι : ℝ) / Real.sqrt ((Fintype.card ι : ℝ) + 2) ≤
      ∫ g : EuclideanSpace ℝ ι, ‖g‖ ∂stdGaussian (EuclideanSpace ℝ ι) := by
  set γ := stdGaussian (EuclideanSpace ℝ ι)
  set N : ℝ := (Fintype.card ι : ℝ)
  set c : ℝ := Real.sqrt (N + 2)
  have hN_nonneg : 0 ≤ N := Nat.cast_nonneg _
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : c ^ 2 = N + 2 := Real.sq_sqrt (by positivity)
  have hc_cub : c ^ 3 = (N + 2) * c := by rw [show c ^ 3 = c ^ 2 * c by ring, hc_sq]
  have hpt (g : EuclideanSpace ℝ ι) :
      3 * c ^ 2 * ‖g‖ ^ 2 ≤ 2 * c ^ 3 * ‖g‖ + ‖g‖ ^ 4 := by
    have hnn : 0 ≤ ‖g‖ * (‖g‖ - c) ^ 2 * (‖g‖ + 2 * c) :=
      mul_nonneg (mul_nonneg (norm_nonneg g) (sq_nonneg _)) (by linarith [norm_nonneg g, hc_pos])
    linarith
  have hm2 : MemLp (fun g : EuclideanSpace ℝ ι ↦ ‖g‖) 2 γ :=
    by simpa using (IsGaussian.memLp_two_id (μ := γ)).norm
  have hm4 : MemLp (fun g : EuclideanSpace ℝ ι ↦ ‖g‖) 4 γ :=
    by simpa using (IsGaussian.memLp_id (μ := γ) 4 ENNReal.ofNat_ne_top).norm
  have hint1 : Integrable (fun g : EuclideanSpace ℝ ι ↦ ‖g‖) γ := hm2.integrable one_le_two
  have hint2 : Integrable (fun g : EuclideanSpace ℝ ι ↦ ‖g‖ ^ 2) γ := hm2.integrable_sq
  have hint4 : Integrable (fun g : EuclideanSpace ℝ ι ↦ ‖g‖ ^ 4) γ := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      hm4.integrable_norm_pow (by norm_num)
  have hint_mono :
      ∫ g : EuclideanSpace ℝ ι, 3 * c ^ 2 * ‖g‖ ^ 2 ∂γ ≤
        ∫ g : EuclideanSpace ℝ ι, (2 * c ^ 3 * ‖g‖ + ‖g‖ ^ 4) ∂γ :=
    integral_mono (hint2.const_mul (3 * c ^ 2))
      ((hint1.const_mul (2 * c ^ 3)).add hint4) hpt
  rw [integral_const_mul, integral_add (hint1.const_mul _) hint4, integral_const_mul,
    integral_norm_sq_stdGaussian (ι := ι), integral_norm_pow_four_stdGaussian (ι := ι)]
    at hint_mono
  rw [hc_sq, hc_cub] at hint_mono
  have hN_eq : (Fintype.card ι : ℝ) = N := rfl
  rw [hN_eq] at hint_mono
  rw [div_le_iff₀ hc_pos]
  nlinarith

/-- **Sharp `4/5`-fraction expected-norm lower bound**: for every finite index type `ι` with
`4 ≤ Fintype.card ι`, `(4 / 5 : ℝ) * √(Fintype.card ι) ≤ 𝔼_{g ~ N(0, I)}[‖g‖]`. -/
theorem four_fifths_sqrt_le_integral_norm_stdGaussian (hι : 4 ≤ Fintype.card ι) :
    (4 / 5 : ℝ) * Real.sqrt (Fintype.card ι) ≤
      ∫ g : EuclideanSpace ℝ ι, ‖g‖ ∂stdGaussian (EuclideanSpace ℝ ι) := by
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN_ge : 4 ≤ N := by dsimp [N]; exact_mod_cast hι
  have hbound : (4 / 5 : ℝ) * Real.sqrt N ≤ N / Real.sqrt (N + 2) := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    refine le_of_sq_le_sq ?_ (by positivity)
    calc ((4 / 5 : ℝ) * Real.sqrt N * Real.sqrt (N + 2)) ^ 2
        = (16 / 25 : ℝ) * (Real.sqrt N ^ 2 * Real.sqrt (N + 2) ^ 2) := by ring
      _ = (16 / 25 : ℝ) * (N * (N + 2)) := by
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      _ ≤ N ^ 2 := by nlinarith
  exact hbound.trans card_div_sqrt_card_add_two_le_integral_norm_stdGaussian

end LowerBounds

section Witnesses

/-- **Zero-dimensional boundary witness**: on `EuclideanSpace ℝ (Fin 0)`, the expected Euclidean
norm is `0`. -/
theorem integral_norm_stdGaussian_fin_zero :
    ∫ g : EuclideanSpace ℝ (Fin 0), ‖g‖ ∂stdGaussian (EuclideanSpace ℝ (Fin 0)) = 0 := by
  simp [Subsingleton.elim _ (0 : EuclideanSpace ℝ (Fin 0))]

/-- **One-dimensional exact witness**: on `EuclideanSpace ℝ (Fin 1)`, the expected norm equals
`√(2 / π) < 4 / 5`, witnessing that the dimension threshold `4 ≤ card ι` in
`ProbabilityTheory.four_fifths_sqrt_le_integral_norm_stdGaussian` fails at `d = 1`. -/
private theorem integral_norm_stdGaussian_fin_one :
    ∫ g : EuclideanSpace ℝ (Fin 1), ‖g‖ ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) =
      Real.sqrt (2 / Real.pi) ∧ Real.sqrt (2 / Real.pi) < 4 / 5 := by
  have hmp_pi : MeasurePreserving (fun x : Fin 1 → ℝ ↦ WithLp.toLp 2 x)
      (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have hmp_ev : MeasurePreserving (fun x : Fin 1 → ℝ ↦ x 0)
      (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) (gaussianReal 0 1) :=
    measurePreserving_eval _ 0
  have hnorm (x : Fin 1 → ℝ) : ‖WithLp.toLp 2 x‖ = |x 0| := by
    rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have hint :
      ∫ g : EuclideanSpace ℝ (Fin 1), ‖g‖ ∂stdGaussian (EuclideanSpace ℝ (Fin 1)) =
        Real.sqrt (2 / Real.pi) := by
    rw [← hmp_pi.map_eq, integral_map (by fun_prop) (by fun_prop)]
    simp_rw [hnorm]
    have h2 := integral_map (μ := Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)
      (f := fun t : ℝ ↦ |t|) hmp_ev.measurable.aemeasurable (by fun_prop)
    rw [hmp_ev.map_eq, TauCeti.Probability.integral_abs_gaussianReal (1 : ℝ≥0)] at h2
    rw [← h2]
    simp only [NNReal.coe_one, mul_one]
  refine ⟨hint, (Real.sqrt_lt' (by positivity)).mpr ?_⟩
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  rw [div_lt_iff₀ Real.pi_pos]
  nlinarith

end Witnesses

end ProbabilityTheory
