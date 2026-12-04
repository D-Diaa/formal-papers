module

public import PaperLib.Probability.StochasticDifferentialEquation.VariationProcess

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.LinearQuadraticGaussian.Picard
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Second Variation Processes of Time-Dependent Itô SDEs

Fiberwise drift/diffusion coupling, strong $L^2$ solution carrier, pathwise uniqueness on compact
horizons, and non-trivial 1D linear (Ornstein–Uhlenbeck) and nonlinear witnesses for the second
variation stochastic differential equation along $(X, Y)$ driven by continuous filtered
pre-Brownian motions $W = (W^{(1)}, \dots, W^{(d)})$ on
$(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \ge 0}, P)$.

## Main declarations

- `ProbabilityTheory.secondVariationDriftFiber`, `secondVariationDriftFiber_def`,
  `secondVariationDriftFiber_apply`
- `ProbabilityTheory.IsSecondVariationSDESolution`, `isSecondVariationSDESolution_def`,
  `isSecondVariationSDESolution_iff`, `.fiber`, `.ae_continuous`, `.isStronglyPredictable`,
  `.memLp_entry`, `.zero_ae_eq`, `.ae_eq_on_Icc_of_ae_eq_init`
- `ProbabilityTheory.exists_variationSDESolution_ornsteinUhlenbeck_fin_one`
- `ProbabilityTheory.exists_nontrivial_secondVariationSDESolution_fin_one`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Second Variation SDE Carrier, Projections, and $L^2$ Uniqueness -/

section SecondVariationSDE

variable {Ω : Type*} {m d : ℕ} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {hW : ∀ k : Fin d, IsFilteredPreBrownianReal ℱ (W k) P}
  {b : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
  {σ : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
  {Y : ℝ≥0 → Ω → Matrix (Fin m) (Fin m) ℝ}
  {Z Z' : ℝ≥0 → Ω → SpatialHessianTensor m}
  {Z₀ Z₀' : Ω → SpatialHessianTensor m}

/-- Fiber `(p, q)` of the second variation drift/diffusion coefficient evaluated at
spatial Hessian `H`, spatial Jacobian `A`, first variation matrix `Y`, and second variation
tensor `Z`. -/
@[expose] def secondVariationDriftFiber {m : ℕ} (H : SpatialHessianTensor m)
    (A : Matrix (Fin m) (Fin m) ℝ) (Y : Matrix (Fin m) (Fin m) ℝ)
    (Z : SpatialHessianTensor m) (p q : Fin m) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ hessianBilinearApply H Y Y i p q + jacobianTensorLeftMul A Z i p q

/-- Definitional unfolding of `ProbabilityTheory.secondVariationDriftFiber`. -/
theorem secondVariationDriftFiber_def {m : ℕ} (H : SpatialHessianTensor m)
    (A : Matrix (Fin m) (Fin m) ℝ) (Y : Matrix (Fin m) (Fin m) ℝ)
    (Z : SpatialHessianTensor m) (p q : Fin m) :
    secondVariationDriftFiber H A Y Z p q =
      WithLp.toLp 2 fun i ↦
        hessianBilinearApply H Y Y i p q + jacobianTensorLeftMul A Z i p q := rfl

/-- Coordinate `i` of `ProbabilityTheory.secondVariationDriftFiber`. -/
@[simp, grind =] theorem secondVariationDriftFiber_apply {m : ℕ} (H : SpatialHessianTensor m)
    (A : Matrix (Fin m) (Fin m) ℝ) (Y : Matrix (Fin m) (Fin m) ℝ)
    (Z : SpatialHessianTensor m) (p q i : Fin m) :
    (secondVariationDriftFiber H A Y Z p q).ofLp i =
      (∑ j : Fin m, ∑ k : Fin m, H i j k * Y j p * Y k q) + ∑ r : Fin m, A i r * Z r p q := by
  rw [secondVariationDriftFiber_def, WithLp.ofLp_toLp, hessianBilinearApply_apply,
    jacobianTensorLeftMul_apply]

/-- `IsSecondVariationSDESolution ℱ W P hW b σ X Y Z Z₀` states that the third-order
tensor-valued process `Z : ℝ≥0 → Ω → SpatialHessianTensor m` is a strong $L^2$ solution of
the second variation equation along `(X, Y)`:
$$dZ^{(i,p,q)}_t = \bigl((D_x^2 b(t, X_t)[Y_t, Y_t] + D_x b(t, X_t) Z_t)^{(i,p,q)}\bigr)\,dt +
\sum_{l=1}^d \bigl((D_x^2 \sigma_{\cdot, l}(t, X_t)[Y_t, Y_t] +
D_x \sigma_{\cdot, l}(t, X_t) Z_t)^{(i,p,q)}\bigr)\,dW^{(l)}_t,$$
defined fiberwise for every `(p, q) : Fin m × Fin m` as an `IsVectorMultiItoProcess`. -/
@[expose] def IsSecondVariationSDESolution (ℱ : Filtration ℝ≥0 mΩ) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hW : ∀ k : Fin d, IsFilteredPreBrownianReal ℱ (W k) P)
    (b : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (σ : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (Y : ℝ≥0 → Ω → Matrix (Fin m) (Fin m) ℝ)
    (Z : ℝ≥0 → Ω → SpatialHessianTensor m)
    (Z₀ : Ω → SpatialHessianTensor m) : Prop :=
  ∀ p q : Fin m, IsVectorMultiItoProcess ℱ W P hW
    (fun t ω ↦ WithLp.toLp 2 fun i ↦ Z t ω i p q)
    (fun ω ↦ WithLp.toLp 2 fun i ↦ Z₀ ω i p q)
    (fun s ω ↦ secondVariationDriftFiber
      (spatialHessian (b (s : ℝ)) (X s ω)) (spatialJacobian (b (s : ℝ)) (X s ω))
      (Y s ω) (Z s ω) p q)
    (fun l s ω ↦ secondVariationDriftFiber
      (spatialColHessian (σ (s : ℝ)) (X s ω) l) (spatialColJacobian (σ (s : ℝ)) (X s ω) l)
      (Y s ω) (Z s ω) p q)

/-- Definitional unfolding of `ProbabilityTheory.IsSecondVariationSDESolution`. -/
theorem isSecondVariationSDESolution_def (ℱ : Filtration ℝ≥0 mΩ) (W : Fin d → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hW : ∀ k : Fin d, IsFilteredPreBrownianReal ℱ (W k) P)
    (b : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (σ : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (Y : ℝ≥0 → Ω → Matrix (Fin m) (Fin m) ℝ)
    (Z : ℝ≥0 → Ω → SpatialHessianTensor m)
    (Z₀ : Ω → SpatialHessianTensor m) :
    IsSecondVariationSDESolution ℱ W P hW b σ X Y Z Z₀ =
      ∀ p q : Fin m, IsVectorMultiItoProcess ℱ W P hW
        (fun t ω ↦ WithLp.toLp 2 fun i ↦ Z t ω i p q)
        (fun ω ↦ WithLp.toLp 2 fun i ↦ Z₀ ω i p q)
        (fun s ω ↦ secondVariationDriftFiber
          (spatialHessian (b (s : ℝ)) (X s ω)) (spatialJacobian (b (s : ℝ)) (X s ω))
          (Y s ω) (Z s ω) p q)
        (fun l s ω ↦ secondVariationDriftFiber
          (spatialColHessian (σ (s : ℝ)) (X s ω) l) (spatialColJacobian (σ (s : ℝ)) (X s ω) l)
          (Y s ω) (Z s ω) p q) := rfl

/-- Fiberwise `IsVectorMultiItoProcess` characterization of
`ProbabilityTheory.IsSecondVariationSDESolution`. -/
@[simp, grind =] theorem isSecondVariationSDESolution_iff :
    IsSecondVariationSDESolution ℱ W P hW b σ X Y Z Z₀ ↔
      ∀ p q : Fin m, IsVectorMultiItoProcess ℱ W P hW
        (fun t ω ↦ WithLp.toLp 2 fun i ↦ Z t ω i p q)
        (fun ω ↦ WithLp.toLp 2 fun i ↦ Z₀ ω i p q)
        (fun s ω ↦ secondVariationDriftFiber
          (spatialHessian (b (s : ℝ)) (X s ω)) (spatialJacobian (b (s : ℝ)) (X s ω))
          (Y s ω) (Z s ω) p q)
        (fun l s ω ↦ secondVariationDriftFiber
          (spatialColHessian (σ (s : ℝ)) (X s ω) l) (spatialColJacobian (σ (s : ℝ)) (X s ω) l)
          (Y s ω) (Z s ω) p q) :=
  Iff.rfl

section SecondVariationProjections

variable (hZ : IsSecondVariationSDESolution ℱ W P hW b σ X Y Z Z₀)
include hZ

/-- Extract the `(p, q)` fiber `IsVectorMultiItoProcess` from
`IsSecondVariationSDESolution`. -/
theorem IsSecondVariationSDESolution.fiber (p q : Fin m) :
    IsVectorMultiItoProcess ℱ W P hW
      (fun t ω ↦ WithLp.toLp 2 fun i ↦ Z t ω i p q)
      (fun ω ↦ WithLp.toLp 2 fun i ↦ Z₀ ω i p q)
      (fun s ω ↦ secondVariationDriftFiber
        (spatialHessian (b (s : ℝ)) (X s ω)) (spatialJacobian (b (s : ℝ)) (X s ω))
        (Y s ω) (Z s ω) p q)
      (fun l s ω ↦ secondVariationDriftFiber
        (spatialColHessian (σ (s : ℝ)) (X s ω) l) (spatialColJacobian (σ (s : ℝ)) (X s ω) l)
        (Y s ω) (Z s ω) p q) :=
  (isSecondVariationSDESolution_iff.mp hZ) p q

/-- Almost every sample path `t ↦ Z t ω` of a second variation SDE solution is continuous. -/
theorem IsSecondVariationSDESolution.ae_continuous :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω) := by
  filter_upwards [ae_all_iff.mpr fun p : Fin m ↦
      ae_all_iff.mpr fun q : Fin m ↦ (hZ.fiber p q).ae_continuous] with ω hω
  refine continuous_pi fun i ↦ continuous_pi fun p ↦ continuous_pi fun q ↦ ?_
  simpa only [Function.comp_def, WithLp.ofLp_toLp] using
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp (hω p q)

/-- The second variation SDE solution `Z` is strongly predictable in `SpatialHessianTensor m`. -/
theorem IsSecondVariationSDESolution.isStronglyPredictable : IsStronglyPredictable ℱ Z := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hm : Measurable (fun u : ℝ≥0 × Ω ↦ fun i p q ↦ Z u.1 u.2 i p q) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun p ↦ Measurable.of_eval fun q ↦
      ((isStronglyPredictable_euclidean_iff.mp (hZ.fiber p q).isStronglyPredictable) i).measurable
  exact (continuous_id : Continuous (id :
    (Fin m → Fin m → Fin m → ℝ) → SpatialHessianTensor m)).comp_stronglyMeasurable
      hm.stronglyMeasurable

/-- At every time `t : ℝ≥0`, each entry `(i, p, q)` of `Z t` belongs to `L²(P; ℝ)`. -/
theorem IsSecondVariationSDESolution.memLp_entry (t : ℝ≥0) (i p q : Fin m) :
    MemLp (fun ω ↦ Z t ω i p q) 2 P :=
  (memLp_two_euclidean_iff.mp ((hZ.fiber p q).memLp t)) i

/-- At `t = 0`, `Z 0 =ᵐ[P] Z₀` in `SpatialHessianTensor m`. -/
theorem IsSecondVariationSDESolution.zero_ae_eq
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) : Z 0 =ᵐ[P] Z₀ := by
  filter_upwards [ae_all_iff.mpr fun p : Fin m ↦
      ae_all_iff.mpr fun q : Fin m ↦ (hZ.fiber p q).zero_ae_eq hW_cont] with ω hω
  ext i p q; exact congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp i) (hω p q)

end SecondVariationProjections

section SecondVariationUniqueness

open scoped Matrix.Norms.Frobenius

private lemma secondVariationDriftFiber_sub_self {m : ℕ} (H : SpatialHessianTensor m)
    (A : Matrix (Fin m) (Fin m) ℝ) (Y : Matrix (Fin m) (Fin m) ℝ)
    (Z Z' : SpatialHessianTensor m) (p q : Fin m) :
    secondVariationDriftFiber H A Y Z p q - secondVariationDriftFiber H A Y Z' p q =
      WithLp.toLp 2 (A *ᵥ ((WithLp.toLp 2 fun r ↦ Z r p q) -
        (WithLp.toLp 2 fun r ↦ Z' r p q)).ofLp) := by
  ext i
  simp only [WithLp.ofLp_sub, Pi.sub_apply, secondVariationDriftFiber_apply,
    Matrix.mulVec, dotProduct]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ (mul_sub _ _ _).symm

/-- **Horizon pathwise uniqueness** for the second variation SDE on `[0, T]`: if
`spatialJacobian (b t)` and `spatialColJacobian (σ t)` are uniformly bounded on `[0, T]`, then
any two `IsSecondVariationSDESolution` processes along `(b, σ, X, Y)` with `Z₀ =ᵐ[P] Z₀'` are
indistinguishable on `[0, T]`. -/
theorem IsSecondVariationSDESolution.ae_eq_on_Icc_of_ae_eq_init [IsProbabilityMeasure P]
    (hZ : IsSecondVariationSDESolution ℱ W P hW b σ X Y Z Z₀)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hZ' : IsSecondVariationSDESolution ℱ W P hW b σ X Y Z' Z₀')
    {T : ℝ≥0} {L_b L_σ : ℝ}
    (hb_bdd : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x, ‖spatialJacobian (b t) x‖ ≤ L_b)
    (hσ_bdd : ∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x, ∀ l : Fin d,
      ‖spatialColJacobian (σ t) x l‖ ≤ L_σ)
    (hZ₀ : Z₀ =ᵐ[P] Z₀') :
    ∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω = Z' t ω := by
  have hfib (p q : Fin m) : ∀ᵐ ω ∂P, ∀ t ≤ T,
      (WithLp.toLp 2 fun i ↦ Z t ω i p q) - (WithLp.toLp 2 fun i ↦ Z' t ω i p q) = 0 := by
    have hΔ := (hZ.fiber p q).sub hW_cont (hZ'.fiber p q)
    have hΔ₀ : (fun ω ↦ WithLp.toLp 2 fun i ↦ Z₀ ω i p q) -
        (fun ω ↦ WithLp.toLp 2 fun i ↦ Z₀' ω i p q) =ᵐ[P] 0 :=
      hZ₀.mono fun ω hω ↦ by simp [Pi.sub_apply, hω]
    refine hΔ.ae_eq_zero_of_linear_bound_on hW_cont hΔ₀ (T := T) (L_b := L_b)
      (L_σ := L_σ) (fun s hs ω ↦ ?_) (fun s hs ω l ↦ ?_)
    · change ‖secondVariationDriftFiber (spatialHessian (b (s : ℝ)) (X s ω))
          (spatialJacobian (b (s : ℝ)) (X s ω)) (Y s ω) (Z s ω) p q -
        secondVariationDriftFiber (spatialHessian (b (s : ℝ)) (X s ω))
          (spatialJacobian (b (s : ℝ)) (X s ω)) (Y s ω) (Z' s ω) p q‖ ≤ _
      rw [secondVariationDriftFiber_sub_self]
      exact (norm_mulVec_le_frobenius _ _).trans (mul_le_mul_of_nonneg_right
        (hb_bdd (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩ (X s ω)) (norm_nonneg _))
    · change ‖secondVariationDriftFiber (spatialColHessian (σ (s : ℝ)) (X s ω) l)
          (spatialColJacobian (σ (s : ℝ)) (X s ω) l) (Y s ω) (Z s ω) p q -
        secondVariationDriftFiber (spatialColHessian (σ (s : ℝ)) (X s ω) l)
          (spatialColJacobian (σ (s : ℝ)) (X s ω) l) (Y s ω) (Z' s ω) p q‖ ≤ _
      rw [secondVariationDriftFiber_sub_self]
      exact (norm_mulVec_le_frobenius _ _).trans (mul_le_mul_of_nonneg_right
        (hσ_bdd (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩ (X s ω) l) (norm_nonneg _))
  filter_upwards [ae_all_iff.mpr fun p ↦ ae_all_iff.mpr fun q ↦ hfib p q] with ω hω t ht
  ext i p q
  simpa only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_zero, Pi.zero_apply, sub_eq_zero,
    WithLp.ofLp_toLp] using congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp i) (hω p q t ht)

end SecondVariationUniqueness

end SecondVariationSDE

/-! ### 2. Positive Ornstein–Uhlenbeck and Nonlinear Second Variation Witnesses -/

section Witnesses

private lemma setIntegral_Ioc_neg_exp_neg (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, -Real.exp (-(s : ℝ)) ∂nnvolume = Real.exp (-(t : ℝ)) - 1 := by
  have h1 : ∫ s in Set.Ioc 0 t, -Real.exp (-(s : ℝ)) ∂nnvolume =
      ∫ r in (0 : ℝ)..(t : ℝ), -Real.exp (-r) := by
    rw [intervalIntegral.integral_of_le t.coe_nonneg, ← show ((↑) : ℝ≥0 → ℝ) ⁻¹'
        Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc 0 t by ext s; simp [Set.mem_Ioc],
      show (fun s : ℝ≥0 ↦ -Real.exp (-(s : ℝ))) = fun s : ℝ≥0 ↦ -Real.exp (-(s : ℝ).toNNReal) by
        ext s; simp,
      ← NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map
        (fun r : ℝ ↦ -Real.exp (-r.toNNReal)) (Set.Ioc 0 (t : ℝ)), map_coe_nnvolume,
      Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr fun r (hr : r ∈ Set.Ioc (0 : ℝ) (t : ℝ)) ↦ hr.1.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    rw [Real.coe_toNNReal r hr.1.le]
  rw [h1, show (fun r : ℝ ↦ -Real.exp (-r)) = fun r ↦ (-1 : ℝ) * Real.exp (-r) by ext; ring,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_neg Real.exp, integral_exp]
  simp

/-- **Ornstein–Uhlenbeck variation witness** in 1D: for $dX_t = -X_t\,dt + dW_t$, $X_0 = 0$
on `MultiWienerSpace (Fin 1)`, the linear SDE solver furnishes a strong $L^2$ solution `X`
(via `exists_isLinearItoSDESolution` and `IsTimeDependentItoSDESolution.of_isLinearItoSDESolution`),
$Y_t = (e^{-t})$ is a nontrivial strong $L^2$ first variation solution starting at $I_1 = 1$,
and $Z_t \equiv 0$ is a strong $L^2$ second variation solution starting at $0$. -/
theorem exists_variationSDESolution_ornsteinUhlenbeck_fin_one :
    let ℱ := multiWienerFiltration (Fin 1)
    let W := multiWienerCoord (κ := Fin 1)
    let P := multiWienerMeasure (Fin 1)
    let hW := fun k : Fin 1 ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 1) k
    let b : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ x ↦ -x
    let σ : ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
    ∃ (X : ℝ≥0 → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (Y : ℝ≥0 → MultiWienerSpace (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (Z : ℝ≥0 → MultiWienerSpace (Fin 1) → SpatialHessianTensor 1),
      IsTimeDependentItoSDESolution ℱ W P hW b σ X 0 ∧
      IsFirstVariationSDESolution ℱ W P hW b σ X Y 1 ∧
      IsSecondVariationSDESolution ℱ W P hW b σ X Y Z 0 ∧
      Y 1 ≠ 0 := by
  intro ℱ W P hW b σ
  have hW_cont : ∀ k : Fin 1, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω) :=
    fun k ↦ .of_forall (continuous_multiWienerCoord k)
  let A : ℝ≥0 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ -1
  let σ_lin : Fin 1 → ℝ≥0 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ WithLp.toLp 2 ![1]
  have hb_bi (i : Fin 1) :
      BrownianIntegrable ℱ P (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 1)).ofLp i) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const _⟩
  have hσ_bi (k i : Fin 1) :
      BrownianIntegrable ℱ P (fun s _ ↦ (σ_lin k s).ofLp i) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const _⟩
  obtain ⟨X, hX_lin, _⟩ := exists_isLinearItoSDESolution hW hW_cont (A := A)
    measurable_const (fun _ i j ↦ ⟨1, by rintro _ ⟨_, _, rfl⟩; fin_cases i; fin_cases j; simp [A]⟩)
    hb_bi (C := fun _ _ ↦ 0) (fun _ ↦ measurable_const)
    (fun _ _ i j ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩) hσ_bi (X₀ := 0)
    stronglyMeasurable_zero (memLp_const 0)
  have hX_sol : IsTimeDependentItoSDESolution ℱ W P hW b σ X 0 := by
    have hl := IsTimeDependentItoSDESolution.of_isLinearItoSDESolution hX_lin
    rwa [show (fun (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) ↦
          WithLp.toLp 2 (A t.toNNReal *ᵥ x.ofLp) + 0) = b by
        ext t x i; fin_cases i; simp [A, b, Matrix.mulVec, dotProduct],
      show (fun (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) ↦
          Matrix.of fun i j ↦ ((0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x.ofLp) i +
            (σ_lin j t.toNNReal).ofLp i) = σ by
        ext t x i j; fin_cases i; fin_cases j; simp [σ, σ_lin]] at hl
  let Y : ℝ≥0 → MultiWienerSpace (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun t _ ↦ !![Real.exp (-(t : ℝ))]
  let Z : ℝ≥0 → MultiWienerSpace (Fin 1) → SpatialHessianTensor 1 := fun _ _ _ _ _ ↦ 0
  have hI0 : (hW 0).itoIntegral (fun _ _ ↦ (0 : ℝ)) ≡ᵐ[P] 0 :=
    (hW 0).itoIntegral_zero_indist (hW_cont 0)
  have hb0 : BrownianIntegrable ℱ P (fun _ _ ↦ (0 : ℝ)) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, memLp_const 0⟩
  have hY_sol : IsFirstVariationSDESolution ℱ W P hW b σ X Y 1 := by
    intro p i; fin_cases p; fin_cases i; rw [isMultiItoProcess_iff]
    have hjac (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : spatialJacobian (b t) x = -1 := by
      rw [show b t = fun y ↦ WithLp.toLp 2 ((-1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ y.ofLp) by
        ext y i; fin_cases i; simp [b, Matrix.mulVec, dotProduct]]
      exact spatialJacobian_linear _ x
    have hdrift (s : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) :
        (spatialJacobian (b (s : ℝ)) (X s ω) *ᵥ (matrixColVec (Y s ω) 0).ofLp) 0 =
          -Real.exp (-(s : ℝ)) := by
      rw [hjac (s : ℝ)]; simp [Y, Matrix.mulVec, dotProduct]
    have hbi_drift : BrownianIntegrable ℱ P (fun (s : ℝ≥0) _ ↦ -Real.exp (-(s : ℝ))) :=
      brownianIntegrable_of_local_bound
        (StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
          fun _ ↦ (Real.continuous_exp.comp NNReal.continuous_coe.neg).neg)
        fun T ↦ ⟨1, fun t _ _ ↦ by
          rw [abs_neg, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
          exact neg_nonpos.mpr t.coe_nonneg⟩
    refine ⟨stronglyMeasurable_const, memLp_const _,
      StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
        fun _ ↦ Real.continuous_exp.comp NNReal.continuous_coe.neg,
      .of_forall (fun _ ↦ Real.continuous_exp.comp NNReal.continuous_coe.neg),
      fun _ ↦ memLp_const _,
      (show (fun (s : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) ↦ (spatialJacobian (b (s : ℝ))
          (X s ω) *ᵥ (matrixColVec (Y s ω) 0).ofLp) 0) = fun (s : ℝ≥0) _ ↦ -Real.exp (-(s : ℝ)) by
        ext s ω; exact hdrift s ω) ▸ hbi_drift,
      fun j ↦ by fin_cases j; exact (show (fun (s : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) ↦
        (spatialColJacobian (σ (s : ℝ)) (X s ω) 0 *ᵥ
          (matrixColVec (Y s ω) 0).ofLp) 0) = 0 by ext s ω; simp [σ, Matrix.mulVec]) ▸ hb0,
      fun t ↦ (hI0.ae_eq_eval t).mono fun ω hω ↦ ?_⟩
    have hI : ∫ s in Set.Ioc 0 t, (spatialJacobian (b (s : ℝ)) (X s ω) *ᵥ
        (matrixColVec (Y s ω) 0).ofLp) 0 ∂nnvolume = Real.exp (-(t : ℝ)) - 1 := by
      simp_rw [hdrift]; exact setIntegral_Ioc_neg_exp_neg t
    have hsum : ∑ l : Fin 1, (hW l).itoIntegral (fun s ω' ↦
        (WithLp.toLp 2 (spatialColJacobian (σ (s : ℝ)) (X s ω') l *ᵥ
          (matrixColVec (Y s ω') 0).ofLp)).ofLp 0) t ω = 0 := by
      rw [Fin.sum_univ_one]
      have hzero : (fun (s : ℝ≥0) (ω' : MultiWienerSpace (Fin 1)) ↦
          (WithLp.toLp 2 (spatialColJacobian (σ (s : ℝ)) (X s ω') 0 *ᵥ
            (matrixColVec (Y s ω') 0).ofLp)).ofLp 0) = fun _ _ ↦ (0 : ℝ) := by
        ext s ω'; simp [σ, Matrix.mulVec]
      rw [hzero]; exact hω
    change (Y t ω 0 0) = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 +
      (∫ s in Set.Ioc 0 t, (spatialJacobian (b (s : ℝ)) (X s ω) *ᵥ
        (matrixColVec (Y s ω) 0).ofLp) 0 ∂nnvolume) + ∑ l : Fin 1, (hW l).itoIntegral
        (fun s ω' ↦ (WithLp.toLp 2 (spatialColJacobian (σ (s : ℝ)) (X s ω') l *ᵥ
          (matrixColVec (Y s ω') 0).ofLp)).ofLp 0) t ω
    rw [Matrix.one_apply_eq, hI, hsum]; simp [Y]
  have hZ_sol : IsSecondVariationSDESolution ℱ W P hW b σ X Y Z 0 := by
    intro p q i; fin_cases p; fin_cases q; fin_cases i; rw [isMultiItoProcess_iff]
    have hhess (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : spatialHessian (b t) x = 0 := by
      rw [show b t = fun y ↦ WithLp.toLp 2 ((-1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ y.ofLp) by
        ext y i; fin_cases i; simp [b, Matrix.mulVec, dotProduct]]
      exact spatialHessian_linear _ x
    refine ⟨stronglyMeasurable_zero, memLp_const 0,
      StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
        (fun _ ↦ continuous_const),
      .of_forall (fun _ ↦ continuous_const), fun _ ↦ memLp_const 0,
      (show (fun (s : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) ↦
          (secondVariationDriftFiber (spatialHessian (b (s : ℝ)) (X s ω))
          (spatialJacobian (b (s : ℝ)) (X s ω)) (Y s ω) (Z s ω) 0 0).ofLp 0) = 0 by
        ext s ω; rw [secondVariationDriftFiber_apply, hhess (s : ℝ)]; simp [Z]) ▸ hb0,
      fun l ↦ by fin_cases l; exact (show (fun (s : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) ↦
        (secondVariationDriftFiber (spatialColHessian (σ (s : ℝ)) (X s ω) 0)
          (spatialColJacobian (σ (s : ℝ)) (X s ω) 0) (Y s ω) (Z s ω) 0 0).ofLp 0) = 0 by
        ext s ω; rw [secondVariationDriftFiber_apply]; simp [σ, Z]) ▸ hb0,
      fun t ↦ (hI0.ae_eq_eval t).mono fun ω hω ↦ ?_⟩
    have hI : ∫ s in Set.Ioc 0 t,
        (secondVariationDriftFiber (spatialHessian (b (s : ℝ)) (X s ω))
          (spatialJacobian (b (s : ℝ)) (X s ω)) (Y s ω) (Z s ω) 0 0).ofLp 0 ∂nnvolume = 0 := by
      have h0 : ∀ (s : ℝ≥0),
          (secondVariationDriftFiber (spatialHessian (b (s : ℝ)) (X s ω))
            (spatialJacobian (b (s : ℝ)) (X s ω)) (Y s ω) (Z s ω) 0 0).ofLp 0 = 0 := fun s ↦ by
        rw [secondVariationDriftFiber_apply, hhess (s : ℝ)]; simp [Z]
      simp_rw [h0]; simp
    have hsum : ∑ l : Fin 1, (hW l).itoIntegral (fun s ω' ↦
        (secondVariationDriftFiber (spatialColHessian (σ (s : ℝ)) (X s ω') l)
          (spatialColJacobian (σ (s : ℝ)) (X s ω') l) (Y s ω') (Z s ω') 0 0).ofLp 0) t ω = 0 := by
      rw [Fin.sum_univ_one]
      have hzero : (fun (s : ℝ≥0) (ω' : MultiWienerSpace (Fin 1)) ↦
          (secondVariationDriftFiber (spatialColHessian (σ (s : ℝ)) (X s ω') 0)
            (spatialColJacobian (σ (s : ℝ)) (X s ω') 0) (Y s ω') (Z s ω') 0 0).ofLp 0) =
          fun _ _ ↦ (0 : ℝ) := by
        ext s ω'; rw [secondVariationDriftFiber_apply]; simp [σ, Z]
      rw [hzero]; exact hω
    change Z t ω 0 0 0 = (0 : SpatialHessianTensor 1) 0 0 0 +
      (∫ s in Set.Ioc 0 t, (secondVariationDriftFiber (spatialHessian (b (s : ℝ)) (X s ω))
        (spatialJacobian (b (s : ℝ)) (X s ω)) (Y s ω) (Z s ω) 0 0).ofLp 0 ∂nnvolume) +
      ∑ l : Fin 1, (hW l).itoIntegral (fun s ω' ↦
        (secondVariationDriftFiber (spatialColHessian (σ (s : ℝ)) (X s ω') l)
          (spatialColJacobian (σ (s : ℝ)) (X s ω') l) (Y s ω') (Z s ω') 0 0).ofLp 0) t ω
    rw [hI, hsum]; simp [Z]
  refine ⟨X, Y, Z, hX_sol, hY_sol, hZ_sol, fun h ↦ ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) (congrFun h default)
  simp [Y] at h00

/-- **Nonlinear second variation witness** in 1D: for $b(t, x) = (\cos(x_0) - 1)$ and
$\sigma \equiv 0$ on `MultiWienerSpace (Fin 1)`, $b$ satisfies `IsBoundedSpatialC2On T b 1 1` for
every $T \ge 0$, $X \equiv 0$ solves the state SDE, $Y \equiv 1$ solves the first variation SDE,
and $Z_t^{(0,0,0)} = -t$ is a nonzero strong $L^2$ solution of the second variation SDE starting
at $Z_0 = 0$. -/
theorem exists_nontrivial_secondVariationSDESolution_fin_one (T : ℝ) :
    let ℱ := multiWienerFiltration (Fin 1)
    let W := multiWienerCoord (κ := Fin 1)
    let P := multiWienerMeasure (Fin 1)
    let hW := fun k : Fin 1 ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 1) k
    let b : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ x ↦ WithLp.toLp 2 ![Real.cos (x.ofLp 0) - 1]
    let σ : ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 0
    ∃ (X : ℝ≥0 → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (Y : ℝ≥0 → MultiWienerSpace (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (Z : ℝ≥0 → MultiWienerSpace (Fin 1) → SpatialHessianTensor 1),
      IsBoundedSpatialC2On T b 1 1 ∧
      IsTimeDependentItoSDESolution ℱ W P hW b σ X 0 ∧
      IsFirstVariationSDESolution ℱ W P hW b σ X Y 1 ∧
      IsSecondVariationSDESolution ℱ W P hW b σ X Y Z 0 ∧
      Z 1 ≠ 0 := by
  intro ℱ W P hW b σ
  let X : ℝ≥0 → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let Y : ℝ≥0 → MultiWienerSpace (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
  let Z : ℝ≥0 → MultiWienerSpace (Fin 1) → SpatialHessianTensor 1 := fun t _ _ _ _ ↦ -(t : ℝ)
  have hW_cont : ∀ k : Fin 1, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω) :=
    fun k ↦ .of_forall (continuous_multiWienerCoord k)
  have hI0 : (hW 0).itoIntegral (fun _ _ ↦ (0 : ℝ)) ≡ᵐ[P] 0 :=
    (hW 0).itoIntegral_zero_indist (hW_cont 0)
  have hb0 : BrownianIntegrable ℱ P (fun _ _ ↦ (0 : ℝ)) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, memLp_const 0⟩
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]; exact PiLp.norm_apply_le x 0
  let v : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hv : ‖v‖ ≤ 1 := by
    rw [← Real.sqrt_sq (norm_nonneg v), EuclideanSpace.norm_sq_eq]; simp [v]
  let Φ : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
    LinearMap.mkContinuous
      { toFun := fun r ↦ (r • L).smulRight v
        map_add' := fun r s ↦ by ext u; simp [add_smul]
        map_smul' := fun a r ↦ by ext u; simp [smul_smul, mul_assoc] } 1 fun r ↦ by
      rw [one_mul, Real.norm_eq_abs]
      refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg r) fun u ↦ ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.smulRight_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_mul]
      calc |r| * |L u| * ‖v‖ ≤ |r| * (1 * ‖u‖) * 1 := by
            gcongr; exact (L.le_opNorm u).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg u))
        _ = |r| * ‖u‖ := by ring
  have hΦ_norm : ‖Φ‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hb_eq : b = fun _ x ↦ (Real.cos (L x)) • v - v := by
    ext _ x i; fin_cases i; simp [b, L, v]
  have hfderiv (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
      fderiv ℝ (b t) x = Φ (-Real.sin (L x)) := by
    have hd : HasFDerivAt (b t) (Φ (-Real.sin (L x))) x := by
      rw [hb_eq]
      have h1 := ((Real.hasDerivAt_cos (L x)).comp_hasFDerivAt x L.hasFDerivAt).smul_const v
      refine (h1.sub_const v).congr_fderiv ?_
      ext y; simp [Φ, ContinuousLinearMap.smulRight_apply]
    exact hd.fderiv
  have hc2 : IsBoundedSpatialC2On T b 1 1 := by
    refine ⟨fun t _ ↦ ?_, fun t _ x ↦ ?_, fun t _ x ↦ ?_⟩
    · rw [hb_eq]
      exact ((Real.contDiff_cos.comp L.contDiff).smul contDiff_const).sub contDiff_const
    · rw [hfderiv t x]
      refine (Φ.le_opNorm _).trans ?_
      rw [Real.norm_eq_abs, abs_neg]
      calc ‖Φ‖ * |Real.sin (L x)| ≤ 1 * 1 := by gcongr; exact Real.abs_sin_le_one _
        _ = 1 := by norm_num
    · have hfun : (fun y ↦ fderiv ℝ (b t) y) = fun y ↦ Φ (-Real.sin (L y)) :=
        funext fun y ↦ hfderiv t y
      rw [hfun]
      have hd2 : HasFDerivAt (fun y ↦ Φ (-Real.sin (L y)))
          (Φ.comp ((-Real.cos (L x)) • L)) x := by
        have h := ((Real.hasDerivAt_sin (L x)).comp_hasFDerivAt x L.hasFDerivAt).neg
        rw [← neg_smul] at h; exact Φ.hasFDerivAt.comp x h
      rw [hd2.fderiv]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hsm : ‖(-Real.cos (L x)) • L‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg]
        calc |Real.cos (L x)| * ‖L‖ ≤ 1 * 1 := by gcongr; exact Real.abs_cos_le_one _
          _ = 1 := by norm_num
      calc ‖Φ‖ * ‖(-Real.cos (L x)) • L‖ ≤ 1 * 1 := by gcongr
        _ = 1 := by norm_num
  have hjac0 (s : ℝ) : spatialJacobian (b s) 0 = 0 := by
    ext i j; fin_cases i; fin_cases j; rw [spatialJacobian_apply, hfderiv s 0]
    simp [Φ, L, v]
  have hhess0 (s : ℝ) : spatialHessian (b s) 0 0 0 0 = -1 := by
    rw [spatialHessian_apply]
    have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦
        (fderiv ℝ (b s) y (EuclideanSpace.single 0 1)).ofLp 0) =
        fun y ↦ -Real.sin (L y) := by
      ext y; rw [hfderiv s y]; simp [Φ, L, v, EuclideanSpace.single]
    rw [hfun]
    have hd := ((Real.hasDerivAt_sin (L 0)).comp_hasFDerivAt 0 L.hasFDerivAt).neg
    rw [show (fun y ↦ -Real.sin (L y)) = -Real.sin ∘ L from rfl, hd.fderiv]
    simp [L, EuclideanSpace.single]
  have hX_sol : IsTimeDependentItoSDESolution ℱ W P hW b σ X 0 := by
    intro i; fin_cases i; rw [isMultiItoProcess_iff]
    refine ⟨stronglyMeasurable_zero, memLp_const 0,
      StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
        (fun _ ↦ continuous_const),
      .of_forall (fun _ ↦ continuous_const), fun _ ↦ memLp_const 0,
      (show (fun (s : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) ↦ (b (s : ℝ) (X s ω)).ofLp 0) = 0 by
        ext s ω; simp [b, X]) ▸ hb0,
      fun j ↦ by fin_cases j; exact (show (fun (s : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) ↦
        (matrixColVec (σ (s : ℝ) (X s ω)) 0).ofLp 0) = 0 by ext s ω; simp [σ]) ▸ hb0,
      fun t ↦ (hI0.ae_eq_eval t).mono fun ω hω ↦ by simp [X, b, σ, hω]⟩
  have hY_sol : IsFirstVariationSDESolution ℱ W P hW b σ X Y 1 := by
    intro p i; fin_cases p; fin_cases i; rw [isMultiItoProcess_iff]
    refine ⟨stronglyMeasurable_const, memLp_const _,
      StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
        (fun _ ↦ continuous_const),
      .of_forall (fun _ ↦ continuous_const), fun _ ↦ memLp_const _,
      (show (fun (s : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) ↦
          (spatialJacobian (b (s : ℝ)) (X s ω) *ᵥ (matrixColVec (Y s ω) 0).ofLp) 0) = 0 by
        ext s ω; simp_rw [X, hjac0]; simp [Matrix.mulVec]) ▸ hb0,
      fun j ↦ by fin_cases j; exact (show (fun (s : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) ↦
        (spatialColJacobian (σ (s : ℝ)) (X s ω) 0 *ᵥ
          (matrixColVec (Y s ω) 0).ofLp) 0) = 0 by ext s ω; simp [σ, Matrix.mulVec]) ▸ hb0,
      fun t ↦ (hI0.ae_eq_eval t).mono fun ω hω ↦ by
        have h0 : (hW 0).itoIntegral (fun _ _ ↦ (0 : ℝ)) t ω = 0 := hω
        simp_rw [X, hjac0]; simp [Y, σ, Matrix.mulVec, h0]⟩
  have hZ_sol : IsSecondVariationSDESolution ℱ W P hW b σ X Y Z 0 := by
    intro p q i; fin_cases p; fin_cases q; fin_cases i; rw [isMultiItoProcess_iff]
    have hdrift (s : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) :
        (secondVariationDriftFiber (spatialHessian (b (s : ℝ)) (X s ω))
          (spatialJacobian (b (s : ℝ)) (X s ω)) (Y s ω) (Z s ω) 0 0).ofLp 0 = -1 := by
      rw [secondVariationDriftFiber_apply]
      dsimp only [X, Y]
      simp only [Fin.sum_univ_one, Fin.isValue, Matrix.one_apply_eq, mul_one, hjac0,
        Matrix.zero_apply, zero_mul, add_zero]
      exact hhess0 (s : ℝ)
    have hbi_drift : BrownianIntegrable ℱ P (fun (_ : ℝ≥0) _ ↦ (-1 : ℝ)) :=
      (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const _⟩
    refine ⟨stronglyMeasurable_zero, memLp_const 0,
      StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
        (fun _ ↦ NNReal.continuous_coe.neg),
      .of_forall (fun _ ↦ NNReal.continuous_coe.neg), fun _ ↦ memLp_const _,
      (show (fun (s : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) ↦
          (secondVariationDriftFiber (spatialHessian (b (s : ℝ)) (X s ω))
          (spatialJacobian (b (s : ℝ)) (X s ω)) (Y s ω) (Z s ω) 0 0).ofLp 0) =
          fun _ _ ↦ -1 by
        ext s ω; exact hdrift s ω) ▸ hbi_drift,
      fun l ↦ by fin_cases l; exact (show (fun (s : ℝ≥0) (ω : MultiWienerSpace (Fin 1)) ↦
        (secondVariationDriftFiber (spatialColHessian (σ (s : ℝ)) (X s ω) 0)
          (spatialColJacobian (σ (s : ℝ)) (X s ω) 0) (Y s ω) (Z s ω) 0 0).ofLp 0) = 0 by
        ext s ω; rw [secondVariationDriftFiber_apply]; simp [σ]) ▸ hb0,
      fun t ↦ (hI0.ae_eq_eval t).mono fun ω hω ↦ ?_⟩
    have hI : ∫ s in Set.Ioc 0 t, (secondVariationDriftFiber (spatialHessian (b (s : ℝ)) (X s ω))
        (spatialJacobian (b (s : ℝ)) (X s ω)) (Y s ω) (Z s ω) 0 0).ofLp 0 ∂nnvolume = -(t : ℝ) := by
      simp_rw [hdrift]
      rw [setIntegral_const, smul_eq_mul, Measure.real, nnvolume_Ioc, tsub_zero,
        ENNReal.coe_toReal]
      ring
    have hsum : ∑ l : Fin 1, (hW l).itoIntegral (fun s ω' ↦
        (secondVariationDriftFiber (spatialColHessian (σ (s : ℝ)) (X s ω') l)
          (spatialColJacobian (σ (s : ℝ)) (X s ω') l) (Y s ω') (Z s ω') 0 0).ofLp 0) t ω = 0 := by
      rw [Fin.sum_univ_one]
      have hzero : (fun (s : ℝ≥0) (ω' : MultiWienerSpace (Fin 1)) ↦
          (secondVariationDriftFiber (spatialColHessian (σ (s : ℝ)) (X s ω') 0)
            (spatialColJacobian (σ (s : ℝ)) (X s ω') 0) (Y s ω') (Z s ω') 0 0).ofLp 0) =
          fun _ _ ↦ (0 : ℝ) := by
        ext s ω'; rw [secondVariationDriftFiber_apply]; simp [σ]
      rw [hzero]; exact hω
    change Z t ω 0 0 0 = (0 : SpatialHessianTensor 1) 0 0 0 +
      (∫ s in Set.Ioc 0 t, (secondVariationDriftFiber (spatialHessian (b (s : ℝ)) (X s ω))
        (spatialJacobian (b (s : ℝ)) (X s ω)) (Y s ω) (Z s ω) 0 0).ofLp 0 ∂nnvolume) +
      ∑ l : Fin 1, (hW l).itoIntegral (fun s ω' ↦
        (secondVariationDriftFiber (spatialColHessian (σ (s : ℝ)) (X s ω') l)
          (spatialColJacobian (σ (s : ℝ)) (X s ω') l) (Y s ω') (Z s ω') 0 0).ofLp 0) t ω
    rw [hI, hsum]; simp [Z]
  refine ⟨X, Y, Z, hc2, hX_sol, hY_sol, hZ_sol, fun h ↦ ?_⟩
  have h000 := congrArg (fun T : SpatialHessianTensor 1 ↦ T 0 0 0) (congrFun h default)
  simp [Z] at h000

end Witnesses

end ProbabilityTheory

end
end
