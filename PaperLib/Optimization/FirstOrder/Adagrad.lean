module

public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import PaperLib.Optimization.FirstOrder.AdaptiveStepsize
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Positivity

/-!
# Coordinate-Wise Smoothness, Orthogonal Invariance, and Deterministic AdaGrad

Coordinate-wise gradient smoothness on `EuclideanSpace ℝ (Fin d)`, second-order Hessian
characterizations, orthogonal reparameterization invariance of Lipschitz Hessians and local
minima, and deterministic coordinate-wise AdaGrad convergence in average gradient $\ell_1$ norm:

1. **Vector $\ell_1$ norm**: `Optimization.vecL1Norm` on `EuclideanSpace ℝ (Fin d)` with
   nonnegativity, Euclidean comparison `‖x‖ ≤ vecL1Norm x`, and Cauchy–Schwarz bound
   `vecL1Norm x ≤ √d * ‖x‖`.
2. **Coordinate-wise smoothness**: `Optimization.IsCoordSmoothOn`, `Optimization.IsCoordSmooth`,
   and `Optimization.coordSmoothSum` measuring quadratic Taylor remainders via coordinate-weighted
   squares `(1 / 2) * ∑ i, L i * (y i - x i) ^ 2`.
3. **Hessian characterizations**: bidirectional equivalence between `IsCoordSmoothOn` /
   `IsCoordSmooth` and quadratic-form bounds `|⟪v, TauCeti.hessianOperator f z v⟫_ℝ| ≤
   ∑ i, L i * (v i) ^ 2` on convex domains (with `Differentiable ℝ (gradient f)` explicitly
   included so `TauCeti.hessianOperator` matches the true Fréchet derivative of `gradient f`).
4. **Orthogonal reparameterization invariance**: invariance of
   `PaperLib.Optimization.HasLipschitzHessian`,
   congruence of `TauCeti.hessianOperator`, preservation of `IsLocalMin` under linear isometry
   equivalences, and second-order necessary conditions (`gradient f x = 0` and PSD Hessian) at
   local minimizers.
5. **Deterministic coordinate-wise AdaGrad**: `Optimization.AdagradParams`,
   `Optimization.AdagradState`, `Optimization.adagradStep`, `Optimization.adagradRollout`,
   `Optimization.adagradEnergyBound`, the cumulative gradient-energy bound, and the $O(1/\sqrt{T})$
   average gradient $\ell_1$-norm rate `Optimization.adagrad_coordSmooth_avg_grad_l1_le`,
   accompanied by concrete `EuclideanSpace ℝ (Fin 2)` non-vacuity and sharpness witnesses.

## Main declarations

- **Vector $\ell_1$ norm**: `Optimization.vecL1Norm`, `Optimization.vecL1Norm_def`,
  `Optimization.vecL1Norm_zero`, `Optimization.vecL1Norm_neg`, `Optimization.vecL1Norm_smul`,
  `Optimization.vecL1Norm_nonneg`, `Optimization.norm_le_vecL1Norm`,
  `Optimization.vecL1Norm_le_sqrt_mul_norm`.
- **Coordinate-wise smoothness**: `Optimization.IsCoordSmoothOn`,
  `Optimization.isCoordSmoothOn_def`, `Optimization.isCoordSmoothOn_iff`,
  `Optimization.IsCoordSmooth`, `Optimization.isCoordSmooth_def`, `Optimization.isCoordSmooth_iff`,
  `Optimization.coordSmoothSum`, `Optimization.coordSmoothSum_def`,
  `Optimization.coordSmoothSum_zero`, `Optimization.coordSmoothSum_const`,
  `Optimization.coordSmoothSum_nonneg`, `Optimization.IsCoordSmoothOn.mono`,
  `Optimization.IsCoordSmoothOn.mono_const`, `Optimization.IsCoordSmooth.mono`.
- **Hessian characterizations**: `Optimization.isCoordSmoothOn_of_hessian_le`,
  `Optimization.isCoordSmoothOn_of_contDiff_two`, `Optimization.hessian_le_of_isCoordSmoothOn`,
  `Optimization.isCoordSmooth_iff_hessian_le`,
  `Optimization.isCoordSmooth_iff_hessian_le_of_contDiff`.
- **Orthogonal reparameterization invariance**:
  `Optimization.hessianOperator_comp_linearIsometryEquiv`,
  `Optimization.hasLipschitzHessian_comp_linearIsometryEquiv`,
  `Optimization.isLocalMin_comp_linearIsometryEquiv`,
  `Optimization.inner_hessianOperator_nonneg_of_isLocalMin`.
- **Deterministic coordinate-wise AdaGrad**: `Optimization.AdagradParams`,
  `Optimization.AdagradParams.IsAdmissible`, `Optimization.adagradDefaultParams`,
  `Optimization.adagradDefaultParams_isAdmissible`, `Optimization.AdagradState`,
  `Optimization.AdagradState.init`, `Optimization.adagradStep`, `Optimization.adagradRollout`,
  `Optimization.adagradEnergyBound`, `Optimization.adagrad_step_descent_le`,
  `Optimization.adagrad_rollout_accum_sum_le`, `Optimization.adagrad_coordSmooth_avg_grad_l1_le`.
- **Witnesses (`EuclideanSpace ℝ (Fin 2)`)**: `Optimization.isCoordSmooth_anisoQuad`,
  `Optimization.not_isCoordSmooth_anisoQuad_of_lt`, `Optimization.adagrad_anisoQuad_fin2_witness`,
  `Optimization.not_adagrad_step_descent_of_large_lr`,
  `Optimization.anisoQuad_swap_hessian_witness`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace Optimization

/-! ### Vector $\ell_1$ norm on Euclidean space -/

/-- Coordinate-wise $\ell_1$ norm `∑ i : Fin d, |x i|` on `EuclideanSpace ℝ (Fin d)`. -/
def vecL1Norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, |x i|

/-- Definitional unfolding of `Optimization.vecL1Norm`. -/
theorem vecL1Norm_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    vecL1Norm x = ∑ i : Fin d, |x i| := by rfl

@[simp, grind =]
theorem vecL1Norm_zero {d : ℕ} : vecL1Norm (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [vecL1Norm]

@[simp]
theorem vecL1Norm_neg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    vecL1Norm (-x) = vecL1Norm x := by
  simp [vecL1Norm]

/-- Scalar homogeneity of `vecL1Norm`. -/
theorem vecL1Norm_smul {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    vecL1Norm (c • x) = |c| * vecL1Norm x := by
  simp only [vecL1Norm, PiLp.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

/-- Nonnegativity of `vecL1Norm`. -/
theorem vecL1Norm_nonneg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ vecL1Norm x :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)

/-- The Euclidean $\ell_2$ norm is bounded above by the coordinate $\ell_1$ norm. -/
theorem norm_le_vecL1Norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ vecL1Norm x := by
  have hsq : ‖x‖ ^ 2 ≤ (vecL1Norm x) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp_rw [Real.norm_eq_abs]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (x i)
  nlinarith [norm_nonneg x, vecL1Norm_nonneg x]

/-- Cauchy–Schwarz upper bound comparing `vecL1Norm` to `√d * ‖x‖`. -/
theorem vecL1Norm_le_sqrt_mul_norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    vecL1Norm x ≤ Real.sqrt d * ‖x‖ := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun i : Fin d ↦ |x i|) (fun _ ↦ (1 : ℝ))
  have hlhs : ∑ i : Fin d, |x i| * (1 : ℝ) = vecL1Norm x := by
    simp [vecL1Norm]
  have hnorm : Real.sqrt (∑ i : Fin d, |x i| ^ 2) = ‖x‖ := by
    rw [← Real.sqrt_sq (norm_nonneg x), PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs]
  have hcard : Real.sqrt (∑ _i : Fin d, (1 : ℝ) ^ 2) = Real.sqrt d := by
    simp
  rw [hlhs, hnorm, hcard, mul_comm] at hcs
  exact hcs

/-! ### Coordinate-wise gradient smoothness -/

/-- Domain-restricted coordinate-wise smoothness with coordinate constants `L : Fin d → ℝ`:
every `L i` is nonnegative and `|f y - f x - ⟪gradient f x, y - x⟫_ℝ| ≤
(1 / 2) * ∑ i, L i * (y i - x i) ^ 2` for all `x, y ∈ S`. -/
def IsCoordSmoothOn {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) (L : Fin d → ℝ) : Prop :=
  (∀ i : Fin d, 0 ≤ L i) ∧
    ∀ x ∈ S, ∀ y ∈ S,
      |f y - f x - ⟪gradient f x, y - x⟫_ℝ| ≤ (1 / 2 : ℝ) * ∑ i : Fin d, L i * (y i - x i) ^ 2

/-- Definitional unfolding of `Optimization.IsCoordSmoothOn`. -/
theorem isCoordSmoothOn_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) (L : Fin d → ℝ) :
    IsCoordSmoothOn f S L =
      ((∀ i : Fin d, 0 ≤ L i) ∧
        ∀ x ∈ S, ∀ y ∈ S,
          |f y - f x - ⟪gradient f x, y - x⟫_ℝ| ≤
            (1 / 2 : ℝ) * ∑ i : Fin d, L i * (y i - x i) ^ 2) := by rfl

@[simp, grind =]
theorem isCoordSmoothOn_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {L : Fin d → ℝ} :
    IsCoordSmoothOn f S L ↔
      (∀ i : Fin d, 0 ≤ L i) ∧
        ∀ x ∈ S, ∀ y ∈ S,
          |f y - f x - ⟪gradient f x, y - x⟫_ℝ| ≤
            (1 / 2 : ℝ) * ∑ i : Fin d, L i * (y i - x i) ^ 2 :=
  Iff.rfl

/-- Global coordinate-wise smoothness `IsCoordSmoothOn f Set.univ L`. -/
def IsCoordSmooth {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : Fin d → ℝ) : Prop :=
  IsCoordSmoothOn f Set.univ L

/-- Definitional unfolding of `Optimization.IsCoordSmooth`. -/
theorem isCoordSmooth_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : Fin d → ℝ) :
    IsCoordSmooth f L = IsCoordSmoothOn f Set.univ L := by rfl

@[simp, grind =]
theorem isCoordSmooth_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : Fin d → ℝ} :
    IsCoordSmooth f L ↔
      (∀ i : Fin d, 0 ≤ L i) ∧
        ∀ x y : EuclideanSpace ℝ (Fin d),
          |f y - f x - ⟪gradient f x, y - x⟫_ℝ| ≤
            (1 / 2 : ℝ) * ∑ i : Fin d, L i * (y i - x i) ^ 2 := by
  simp [IsCoordSmooth]

/-- Sum `∑ i : Fin d, L i` of coordinate-wise smoothness constants. -/
def coordSmoothSum {d : ℕ} (L : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, L i

/-- Definitional unfolding of `Optimization.coordSmoothSum`. -/
theorem coordSmoothSum_def {d : ℕ} (L : Fin d → ℝ) :
    coordSmoothSum L = ∑ i : Fin d, L i := by rfl

@[simp, grind =]
theorem coordSmoothSum_zero {d : ℕ} : coordSmoothSum (0 : Fin d → ℝ) = 0 := by
  simp [coordSmoothSum]

/-- Constant coordinate-wise smoothness sum `coordSmoothSum (fun _ ↦ c) = d * c`. -/
theorem coordSmoothSum_const {d : ℕ} (c : ℝ) :
    coordSmoothSum (fun _ : Fin d ↦ c) = (d : ℝ) * c := by
  simp [coordSmoothSum]

/-- Nonnegativity of `coordSmoothSum` when all coordinate constants are nonnegative. -/
theorem coordSmoothSum_nonneg {d : ℕ} {L : Fin d → ℝ} (hL : ∀ i : Fin d, 0 ≤ L i) :
    0 ≤ coordSmoothSum L :=
  Finset.sum_nonneg fun i _ ↦ hL i

namespace IsCoordSmoothOn

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {S T : Set (EuclideanSpace ℝ (Fin d))} {L L' : Fin d → ℝ}

/-- Nonnegativity of each coordinate smoothness constant `L i`. -/
theorem nonneg (h : IsCoordSmoothOn f S L) (i : Fin d) : 0 ≤ L i := h.1 i

/-- Quadratic Taylor remainder bound between any two points `x, y ∈ S`. -/
theorem abs_sub_sub_inner_le (h : IsCoordSmoothOn f S L)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) (hy : y ∈ S) :
    |f y - f x - ⟪gradient f x, y - x⟫_ℝ| ≤
      (1 / 2 : ℝ) * ∑ i : Fin d, L i * (y i - x i) ^ 2 :=
  h.2 x hx y hy

/-- Coordinate-wise quadratic descent upper bound on `S`. -/
theorem apply_le (h : IsCoordSmoothOn f S L)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) (hy : y ∈ S) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ +
      (1 / 2 : ℝ) * ∑ i : Fin d, L i * (y i - x i) ^ 2 := by
  linarith [(abs_le.mp (h.abs_sub_sub_inner_le hx hy)).2]

/-- Restriction of `IsCoordSmoothOn` to a subset `T ⊆ S`. -/
theorem mono (h : IsCoordSmoothOn f S L) (hTS : T ⊆ S) :
    IsCoordSmoothOn f T L :=
  ⟨h.1, fun _ hx _ hy ↦ h.2 _ (hTS hx) _ (hTS hy)⟩

/-- Monotonicity of `IsCoordSmoothOn` in the coordinate smoothness vector `L ≤ L'`. -/
theorem mono_const (h : IsCoordSmoothOn f S L) (hLL' : ∀ i : Fin d, L i ≤ L' i) :
    IsCoordSmoothOn f S L' := by
  refine ⟨fun i ↦ (h.nonneg i).trans (hLL' i), fun x hx y hy ↦ ?_⟩
  refine (h.abs_sub_sub_inner_le hx hy).trans ?_
  gcongr with i _
  exact hLL' i

end IsCoordSmoothOn

/-- Monotonicity of global `IsCoordSmooth` in the coordinate smoothness vector `L ≤ L'`. -/
theorem IsCoordSmooth.mono {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L L' : Fin d → ℝ}
    (h : IsCoordSmooth f L) (hLL' : ∀ i : Fin d, L i ≤ L' i) :
    IsCoordSmooth f L' :=
  IsCoordSmoothOn.mono_const h hLL'

/-- Restriction of global `IsCoordSmooth` to any domain `S`. -/
theorem IsCoordSmooth.isCoordSmoothOn {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : Fin d → ℝ}
    (h : IsCoordSmooth f L) (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsCoordSmoothOn f S L :=
  IsCoordSmoothOn.mono h (subset_univ S)

/-! ### Hessian characterization of coordinate-wise smoothness -/

private lemma hasDerivAt_seg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (y - x)).const_add x

private lemma hasDerivAt_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x v : E) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
  simpa only [add_sub_cancel_left] using hasDerivAt_seg x (x + v) t

/-- Sufficient second-order Hessian bound for `IsCoordSmoothOn f S L` via two 1D FTC steps
along segments `x + t • (y - x)`. Requires `Differentiable ℝ (gradient f)` so that
`TauCeti.hessianOperator f` agrees everywhere with the Fréchet derivative of `gradient f`. -/
theorem isCoordSmoothOn_of_hessian_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {L : Fin d → ℝ}
    (hS : Convex ℝ S) (hf : Differentiable ℝ f) (hg : Differentiable ℝ (gradient f))
    (hH : Continuous (TauCeti.hessianOperator f)) (hL : ∀ i : Fin d, 0 ≤ L i)
    (hbound : ∀ z ∈ S, ∀ v : EuclideanSpace ℝ (Fin d),
      |⟪v, TauCeti.hessianOperator f z v⟫_ℝ| ≤ ∑ i : Fin d, L i * (v i) ^ 2) :
    IsCoordSmoothOn f S L := by
  refine ⟨hL, fun x hx y hy ↦ ?_⟩
  set v : EuclideanSpace ℝ (Fin d) := y - x
  set M : ℝ := ∑ i : Fin d, L i * (y i - x i) ^ 2
  have hM_nonneg : 0 ≤ M :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hL i) (sq_nonneg (y i - x i))
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • v
  have hf_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ f (γ s)) ⟪gradient f (γ t), v⟫_ℝ t := by
    intro t _
    have hg_at : HasFDerivAt f (innerSL ℝ (gradient f (γ t))) (γ t) :=
      (hasGradientAt_iff_hasFDerivAt.mp (hf (γ t)).hasGradientAt).congr_fderiv (by ext w; simp)
    simpa only [γ, v, Function.comp_def, innerSL_apply_apply] using
      hg_at.comp_hasDerivAt t (hasDerivAt_seg x y t)
  have hint_f : IntervalIntegrable (fun t : ℝ ↦ ⟪gradient f (γ t), v⟫_ℝ) volume 0 1 :=
    ((hg.continuous.comp (by fun_prop)).inner continuous_const).intervalIntegrable 0 1
  have hftc1 : f y - f x - ⟪gradient f x, v⟫_ℝ =
      ∫ t in (0 : ℝ)..1, ⟪gradient f (γ t) - gradient f x, v⟫_ℝ := by
    have hsub : f y - f x = ∫ t in (0 : ℝ)..1, ⟪gradient f (γ t), v⟫_ℝ := by
      simpa [γ, v] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hf_deriv hint_f).symm
    rw [hsub]
    conv_lhs => rw [show ⟪gradient f x, v⟫_ℝ = ∫ _t in (0 : ℝ)..1, ⟪gradient f x, v⟫_ℝ by simp]
    rw [← intervalIntegral.integral_sub hint_f intervalIntegrable_const]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [inner_sub_left]
  have hinner_le : ∀ t ∈ Icc (0 : ℝ) 1,
      |⟪gradient f (γ t) - gradient f x, v⟫_ℝ| ≤ t * M := by
    intro t ht
    have hψ_deriv : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun u ↦ ⟪gradient f (γ u), v⟫_ℝ)
          ⟪v, TauCeti.hessianOperator f (γ s) v⟫_ℝ s := by
      intro s _
      have hg_s : HasFDerivAt (gradient f) (TauCeti.hessianOperator f (γ s)) (γ s) := by
        rw [← TauCeti.fderiv_gradient]
        exact (hg (γ s)).hasFDerivAt
      have hcomp := ((innerSL ℝ v).hasFDerivAt.comp (γ s) hg_s).comp_hasDerivAt s
        (hasDerivAt_ray x v s)
      refine (hcomp.congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ real_inner_comm _ _)).congr_deriv ?_
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    have hint_ψ : IntervalIntegrable
        (fun s : ℝ ↦ ⟪v, TauCeti.hessianOperator f (γ s) v⟫_ℝ) volume 0 t :=
      (continuous_const.inner ((hH.comp (by fun_prop)).clm_apply
        continuous_const)).intervalIntegrable 0 t
    have hftc2 : ⟪gradient f (γ t) - gradient f x, v⟫_ℝ =
        ∫ s in (0 : ℝ)..t, ⟪v, TauCeti.hessianOperator f (γ s) v⟫_ℝ := by
      have hsub : ⟪gradient f (γ t), v⟫_ℝ - ⟪gradient f x, v⟫_ℝ =
          ∫ s in (0 : ℝ)..t, ⟪v, TauCeti.hessianOperator f (γ s) v⟫_ℝ := by
        simpa [γ] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv hint_ψ).symm
      rwa [← inner_sub_left] at hsub
    rw [hftc2]
    calc |∫ s in (0 : ℝ)..t, ⟪v, TauCeti.hessianOperator f (γ s) v⟫_ℝ|
        ≤ ∫ s in (0 : ℝ)..t, |⟪v, TauCeti.hessianOperator f (γ s) v⟫_ℝ| :=
          intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ _s in (0 : ℝ)..t, M := by
          refine intervalIntegral.integral_mono_on ht.1 hint_ψ.abs intervalIntegrable_const
            fun s hs ↦ ?_
          have hγs : γ s ∈ S :=
            hS.add_smul_sub_mem hx hy ⟨hs.1, hs.2.trans ht.2⟩
          simpa [v, PiLp.sub_apply] using hbound (γ s) hγs v
      _ = t * M := by simp
  rw [hftc1]
  have hint_diff : IntervalIntegrable
      (fun t : ℝ ↦ ⟪gradient f (γ t) - gradient f x, v⟫_ℝ) volume 0 1 := by
    simpa only [inner_sub_left] using
      hint_f.sub (intervalIntegrable_const (c := ⟪gradient f x, v⟫_ℝ))
  calc |∫ t in (0 : ℝ)..1, ⟪gradient f (γ t) - gradient f x, v⟫_ℝ|
      ≤ ∫ t in (0 : ℝ)..1, |⟪gradient f (γ t) - gradient f x, v⟫_ℝ| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, t * M :=
        intervalIntegral.integral_mono_on zero_le_one hint_diff.abs
          ((by fun_prop : Continuous fun t : ℝ ↦ t * M).intervalIntegrable 0 1) hinner_le
    _ = (1 / 2 : ℝ) * M := by
        rw [intervalIntegral.integral_mul_const, integral_id]
        ring

/-- `ContDiff ℝ 2` specialization of `Optimization.isCoordSmoothOn_of_hessian_le`. -/
theorem isCoordSmoothOn_of_contDiff_two {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {L : Fin d → ℝ}
    (hS : Convex ℝ S) (hf : ContDiff ℝ 2 f) (hL : ∀ i : Fin d, 0 ≤ L i)
    (hbound : ∀ z ∈ S, ∀ v : EuclideanSpace ℝ (Fin d),
      |⟪v, TauCeti.hessianOperator f z v⟫_ℝ| ≤ ∑ i : Fin d, L i * (v i) ^ 2) :
    IsCoordSmoothOn f S L :=
  isCoordSmoothOn_of_hessian_le hS (hf.differentiable (by norm_num))
    ((hf.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero)
    (hf.contDiff_hessianOperator (m := 0) (by norm_num)).continuous hL hbound

/-- Necessary second-order Hessian quadratic-form bound at interior points of a
coordinate-smooth domain. -/
theorem hessian_le_of_isCoordSmoothOn {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {L : Fin d → ℝ}
    (hS : IsCoordSmoothOn f S L) (hf : Differentiable ℝ f)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior S)
    (v : EuclideanSpace ℝ (Fin d)) :
    |⟪v, TauCeti.hessianOperator f x v⟫_ℝ| ≤ ∑ i : Fin d, L i * (v i) ^ 2 := by
  set M : ℝ := ∑ i : Fin d, L i * (v i) ^ 2
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hS.nonneg i) (sq_nonneg _)
  by_cases hgx : DifferentiableAt ℝ (gradient f) x
  · obtain ⟨H, hH_eq⟩ : ∃ H, TauCeti.hessianOperator f x = H := ⟨_, rfl⟩
    rw [hH_eq]
    have hH_fd : HasFDerivAt (gradient f) H x := by
      rw [← hH_eq, ← TauCeti.fderiv_gradient]
      exact hgx.hasFDerivAt
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set ε' : ℝ := ε / (2 * (‖v‖ ^ 2 + 1))
    have hε' : 0 < ε' := by positivity
    have ho : ∀ᶠ y in 𝓝 x, ‖gradient f y - gradient f x - H (y - x)‖ ≤ ε' * ‖y - x‖ :=
      Asymptotics.isLittleO_iff.mp hH_fd.isLittleO hε'
    have hboth : ∀ᶠ y in 𝓝 x,
        y ∈ S ∧ ‖gradient f y - gradient f x - H (y - x)‖ ≤ ε' * ‖y - x‖ :=
      Filter.eventually_and.mpr ⟨mem_interior_iff_mem_nhds.mp hx, ho⟩
    obtain ⟨r, hr, hr_ball⟩ := Metric.eventually_nhds_iff.mp hboth
    set t : ℝ := r / (2 * (‖v‖ + 1))
    have ht_pos : 0 < t := by positivity
    have hray_ball : ∀ s : ℝ, |s| ≤ t → dist (x + s • v) x < r := by
      intro s hs
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      calc |s| * ‖v‖
          ≤ t * (‖v‖ + 1) := by
            gcongr
            linarith
        _ = r / 2 := by
            dsimp [t]
            field_simp
        _ < r := by linarith
    have hxt_mem : x + t • v ∈ S :=
      (hr_ball (hray_ball t (le_of_eq (abs_of_pos ht_pos)))).1
    let φ : ℝ → ℝ := fun s ↦
      f (x + s • v) - f x - s * ⟪gradient f x, v⟫_ℝ - (s ^ 2 / 2) * ⟪H v, v⟫_ℝ
    have hφ_deriv : ∀ s ∈ Icc (0 : ℝ) t,
        HasDerivWithinAt φ
          ⟪gradient f (x + s • v) - gradient f x - s • H v, v⟫_ℝ (Icc 0 t) s := by
      intro s _
      have hf_at : HasFDerivAt f (innerSL ℝ (gradient f (x + s • v))) (x + s • v) :=
        (hasGradientAt_iff_hasFDerivAt.mp
          (hf (x + s • v)).hasGradientAt).congr_fderiv (by ext w; simp)
      have h1 : HasDerivAt (fun u : ℝ ↦ f (x + u • v)) ⟪gradient f (x + s • v), v⟫_ℝ s := by
        simpa only [Function.comp_def, innerSL_apply_apply] using
          hf_at.comp_hasDerivAt s (hasDerivAt_ray x v s)
      have h2 : HasDerivAt (fun u : ℝ ↦ u * ⟪gradient f x, v⟫_ℝ) ⟪gradient f x, v⟫_ℝ s := by
        simpa only [one_mul] using (hasDerivAt_id' s).mul_const ⟪gradient f x, v⟫_ℝ
      have h3 : HasDerivAt (fun u : ℝ ↦ (u ^ 2 / 2) * ⟪H v, v⟫_ℝ)
          (s * ⟪H v, v⟫_ℝ) s := by
        convert ((hasDerivAt_pow 2 s).div_const 2).mul_const ⟪H v, v⟫_ℝ using 1
        ring
      have hcomb := ((h1.sub_const (f x)).sub h2).sub h3
      refine hcomb.hasDerivWithinAt.congr_deriv ?_
      rw [inner_sub_left, inner_sub_left, real_inner_smul_left]
    have hφ_norm_deriv : ∀ s ∈ Icc (0 : ℝ) t,
        ‖⟪gradient f (x + s • v) - gradient f x - s • H v, v⟫_ℝ‖ ≤ ε' * t * ‖v‖ ^ 2 := by
      intro s hs
      have hs_le : |s| ≤ t := by
        rw [abs_of_nonneg hs.1]
        exact hs.2
      have herr := (hr_ball (hray_ball s hs_le)).2
      rw [add_sub_cancel_left, map_smul, norm_smul, Real.norm_eq_abs] at herr
      calc ‖⟪gradient f (x + s • v) - gradient f x - s • H v, v⟫_ℝ‖
          ≤ ‖gradient f (x + s • v) - gradient f x - s • H v‖ * ‖v‖ :=
            norm_inner_le_norm _ _
        _ ≤ (ε' * (|s| * ‖v‖)) * ‖v‖ :=
            mul_le_mul_of_nonneg_right herr (norm_nonneg v)
        _ ≤ (ε' * (t * ‖v‖)) * ‖v‖ := by gcongr
        _ = ε' * t * ‖v‖ ^ 2 := by ring
    have hmvt := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      hφ_deriv hφ_norm_deriv (left_mem_Icc.mpr ht_pos.le) (right_mem_Icc.mpr ht_pos.le)
    have hφ0 : φ 0 = 0 := by simp [φ]
    rw [hφ0, sub_zero, Real.norm_eq_abs, sub_zero, Real.norm_of_nonneg ht_pos.le] at hmvt
    have hsmooth := hS.abs_sub_sub_inner_le (interior_subset hx) hxt_mem
    have hsub_eq : (x + t • v) - x = t • v := add_sub_cancel_left x (t • v)
    have hcoord_eq : ∑ i : Fin d, L i * ((x + t • v) i - x i) ^ 2 = t ^ 2 * M := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left, mul_pow]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsub_eq, real_inner_smul_right, hcoord_eq] at hsmooth
    have htri : (t ^ 2 / 2) * |⟪v, H v⟫_ℝ| ≤ (t ^ 2 / 2) * M + ε' * t * ‖v‖ ^ 2 * t := by
      have h1 : |(t ^ 2 / 2) * ⟪H v, v⟫_ℝ| ≤
          |f (x + t • v) - f x - t * ⟪gradient f x, v⟫_ℝ| + |φ t| := by
        have hid : (t ^ 2 / 2) * ⟪H v, v⟫_ℝ =
            (f (x + t • v) - f x - t * ⟪gradient f x, v⟫_ℝ) - φ t := by
          simp [φ]
        rw [hid]
        exact abs_sub _ _
      rw [abs_mul, abs_of_nonneg (by positivity), real_inner_comm] at h1
      linarith
    have hdiv : |⟪v, H v⟫_ℝ| ≤ M + 2 * ε' * ‖v‖ ^ 2 := by
      have ht2_pos : 0 < t ^ 2 / 2 := by positivity
      have hmul : (t ^ 2 / 2) * |⟪v, H v⟫_ℝ| ≤ (t ^ 2 / 2) * (M + 2 * ε' * ‖v‖ ^ 2) := by
        have halg : (t ^ 2 / 2) * (M + 2 * ε' * ‖v‖ ^ 2) =
            (t ^ 2 / 2) * M + ε' * t * ‖v‖ ^ 2 * t := by ring
        linarith
      exact le_of_mul_le_mul_left hmul ht2_pos
    have hε_bound : 2 * ε' * ‖v‖ ^ 2 ≤ ε := by
      have h1 : 2 * ε' * ‖v‖ ^ 2 = ε * (‖v‖ ^ 2 / (‖v‖ ^ 2 + 1)) := by
        dsimp [ε']
        field_simp
      have hle1 : ‖v‖ ^ 2 / (‖v‖ ^ 2 + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith) (by positivity)
      rw [h1]
      exact mul_le_of_le_one_right hε.le hle1
    linarith
  · have hH0 : TauCeti.hessianOperator f x = 0 := by
      rw [← TauCeti.fderiv_gradient]
      exact fderiv_zero_of_not_differentiableAt hgx
    simpa [hH0] using hM_nonneg

/-- Global second-order Hessian characterization of `IsCoordSmooth f L` when `∀ i, 0 ≤ L i`. -/
theorem isCoordSmooth_iff_hessian_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {L : Fin d → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ (gradient f))
    (hH : Continuous (TauCeti.hessianOperator f)) (hL : ∀ i : Fin d, 0 ≤ L i) :
    IsCoordSmooth f L ↔
      ∀ z v : EuclideanSpace ℝ (Fin d),
        |⟪v, TauCeti.hessianOperator f z v⟫_ℝ| ≤ ∑ i : Fin d, L i * (v i) ^ 2 :=
  ⟨fun h z v ↦ hessian_le_of_isCoordSmoothOn h hf (by simp) v,
    fun hbound ↦ isCoordSmoothOn_of_hessian_le convex_univ hf hg hH hL
      (fun z _ v ↦ hbound z v)⟩

/-- `ContDiff ℝ 2` global Hessian characterization of `IsCoordSmooth f L`. -/
theorem isCoordSmooth_iff_hessian_le_of_contDiff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {L : Fin d → ℝ} (hf : ContDiff ℝ 2 f) (hL : ∀ i : Fin d, 0 ≤ L i) :
    IsCoordSmooth f L ↔
      ∀ z v : EuclideanSpace ℝ (Fin d),
        |⟪v, TauCeti.hessianOperator f z v⟫_ℝ| ≤ ∑ i : Fin d, L i * (v i) ^ 2 :=
  isCoordSmooth_iff_hessian_le (hf.differentiable (by norm_num))
    ((hf.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero)
    (hf.contDiff_hessianOperator (m := 0) (by norm_num)).continuous hL

/-! ### Orthogonal reparameterization invariance -/

section OrthogonalInvariance

/-- Congruence transformation of `TauCeti.hessianOperator` under right composition with a linear
isometry equivalence `V : E ≃ₗᵢ[ℝ] F`. -/
theorem hessianOperator_comp_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (V : E ≃ₗᵢ[ℝ] F) (f : F → ℝ) (x : E) :
    TauCeti.hessianOperator (f ∘ V) x =
      V.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        TauCeti.hessianOperator f (V x) ∘L
          V.toContinuousLinearEquiv.toContinuousLinearMap := by
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient]
  have hgrad : gradient (f ∘ V) =
      ⇑V.symm.toContinuousLinearEquiv ∘ (gradient f ∘ ⇑V.toContinuousLinearEquiv) := by
    ext y
    exact TauCeti.gradient_comp_linearIsometryEquiv_right V f y
  rw [hgrad, V.symm.toContinuousLinearEquiv.comp_fderiv,
    V.toContinuousLinearEquiv.comp_right_fderiv]
  rfl

private lemma opNorm_linearIsometryEquiv_le_one {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (V : E ≃ₗᵢ[ℝ] F) :
    ‖(V.toContinuousLinearEquiv : E →L[ℝ] F)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by simp

/-- Orthogonal reparameterization invariance of `PaperLib.Optimization.HasLipschitzHessian`. -/
theorem hasLipschitzHessian_comp_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {H : ℝ} {f : F → ℝ} (V : E ≃ₗᵢ[ℝ] F) (hf : PaperLib.Optimization.HasLipschitzHessian H f) :
    PaperLib.Optimization.HasLipschitzHessian H (f ∘ V) := by
  refine ⟨hf.nonneg, fun x ↦ (hf.differentiable (V x)).comp x
    V.toContinuousLinearEquiv.differentiableAt, ?_, fun x y ↦ ?_⟩
  · have hgrad : gradient (f ∘ V) =
        fun y ↦ V.symm (gradient f (V y)) :=
      funext fun y ↦ TauCeti.gradient_comp_linearIsometryEquiv_right V f y
    rw [hgrad]
    exact fun x ↦ V.symm.toContinuousLinearEquiv.differentiableAt.comp x
      ((hf.differentiable_gradient (V x)).comp x V.toContinuousLinearEquiv.differentiableAt)
  · rw [hessianOperator_comp_linearIsometryEquiv, hessianOperator_comp_linearIsometryEquiv]
    set L₁ : F →L[ℝ] E := V.symm.toContinuousLinearEquiv.toContinuousLinearMap
    set L₂ : E →L[ℝ] F := V.toContinuousLinearEquiv.toContinuousLinearMap
    set ΔH : F →L[ℝ] F := TauCeti.hessianOperator f (V x) - TauCeti.hessianOperator f (V y)
    have hdecomp : L₁ ∘L TauCeti.hessianOperator f (V x) ∘L L₂ -
        L₁ ∘L TauCeti.hessianOperator f (V y) ∘L L₂ = L₁ ∘L ΔH ∘L L₂ := by
      ext u
      simp [ΔH]
    rw [hdecomp]
    have h1 : ‖L₁‖ ≤ 1 := opNorm_linearIsometryEquiv_le_one V.symm
    have h2 : ‖L₂‖ ≤ 1 := opNorm_linearIsometryEquiv_le_one V
    calc ‖L₁ ∘L ΔH ∘L L₂‖
        ≤ ‖L₁‖ * ‖ΔH ∘L L₂‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖ΔH‖ * ‖L₂‖) := by
          gcongr
          exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖ΔH‖ * 1) := by gcongr
      _ = ‖ΔH‖ := by ring
      _ ≤ H * ‖V x - V y‖ := hf.lipschitz_hessian (V x) (V y)
      _ = H * ‖x - y‖ := by rw [← map_sub, V.norm_map]

/-- Preservation of `IsLocalMin` under precomposition with a linear isometry equivalence. -/
theorem isLocalMin_comp_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : F → ℝ} {x : F} (V : E ≃ₗᵢ[ℝ] F) (hx : IsLocalMin f x) :
    IsLocalMin (f ∘ V) (V.symm x) := by
  have htend : Tendsto V (𝓝 (V.symm x)) (𝓝 (V (V.symm x))) :=
    (V.continuous.continuousAt (x := V.symm x)).tendsto
  have hx' : IsLocalMin f (V (V.symm x)) := by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using hx
  exact hx'.comp_of_tendsto htend

/-- Second-order necessary stationarity conditions at a local minimizer of a function with
Lipschitz Hessian: `gradient f x = 0` and `0 ≤ ⟪v, TauCeti.hessianOperator f x v⟫_ℝ` for all `v`. -/
theorem inner_hessianOperator_nonneg_of_isLocalMin {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {H : ℝ} {f : E → ℝ} {x : E} (hf : PaperLib.Optimization.HasLipschitzHessian H f)
    (hmin : IsLocalMin f x) :
    gradient f x = 0 ∧ ∀ v : E, 0 ≤ ⟪v, TauCeti.hessianOperator f x v⟫_ℝ := by
  have hgrad0 : gradient f x = 0 :=
    TauCeti.gradient_eq_zero_iff.mpr (hmin.hasFDerivAt_eq_zero (hf.differentiable x).hasFDerivAt)
  refine ⟨hgrad0, fun v ↦ ?_⟩
  by_contra hneg
  push Not at hneg
  set μ : ℝ := -⟪v, TauCeti.hessianOperator f x v⟫_ℝ
  have hμ : 0 < μ := neg_pos.mpr hneg
  obtain ⟨r, hr, hr_min⟩ := Metric.eventually_nhds_iff.mp hmin
  set C : ℝ := H / 6 * ‖v‖ ^ 3
  have hC : 0 ≤ C := mul_nonneg (div_nonneg hf.nonneg (by norm_num)) (pow_nonneg (norm_nonneg v) 3)
  set t : ℝ := min (r / (2 * (‖v‖ + 1))) (μ / (4 * (C + 1)))
  have ht_pos : 0 < t := by positivity
  have hxt_dist : dist (x + t • v) x < r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have ht_le : t ≤ r / (2 * (‖v‖ + 1)) := min_le_left _ _
    calc t * ‖v‖
        ≤ (r / (2 * (‖v‖ + 1))) * (‖v‖ + 1) := by
          gcongr
          linarith
      _ = r / 2 := by
          field_simp
      _ < r := by linarith
  have hle_min : f x ≤ f (x + t • v) := hr_min hxt_dist
  have hcub := hf.apply_le_add_inner_add_half_hessian_add_cubic x (x + t • v)
  rw [add_sub_cancel_left, hgrad0, inner_zero_left, add_zero, map_smul,
    real_inner_smul_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le,
    mul_pow] at hcub
  have hhess_eq : ⟪TauCeti.hessianOperator f x v, v⟫_ℝ = -μ := by
    rw [real_inner_comm]
    dsimp [μ]
    ring
  rw [hhess_eq] at hcub
  have hCt : C * t ≤ μ / 4 := by
    have ht_le : t ≤ μ / (4 * (C + 1)) := min_le_right _ _
    calc C * t
        ≤ (C + 1) * (μ / (4 * (C + 1))) := by
          gcongr
          linarith
      _ = μ / 4 := by
          field_simp
  have halg : (1 / 2 : ℝ) * (t * (t * -μ)) + H / 6 * (t ^ 3 * ‖v‖ ^ 3) =
      t ^ 2 * (C * t - μ / 2) := by
    dsimp [C]
    ring
  have hneg_quad : t ^ 2 * (C * t - μ / 2) < 0 :=
    mul_neg_of_pos_of_neg (sq_pos_of_pos ht_pos) (by linarith)
  linarith

end OrthogonalInvariance

/-! ### Deterministic coordinate-wise AdaGrad -/

/-- Hyperparameters of deterministic coordinate-wise AdaGrad: step size `lr` (`η > 0`) and
denominator stabilization constant `eps` (`ε > 0`). -/
@[ext]
structure AdagradParams where
  /-- Base step size (learning rate) `η`. -/
  lr : ℝ
  /-- Denominator stabilization offset `ε`. -/
  eps : ℝ

/-- Admissibility predicate for AdaGrad hyperparameters: `0 < lr` and `0 < eps`. -/
def AdagradParams.IsAdmissible (cfg : AdagradParams) : Prop :=
  0 < cfg.lr ∧ 0 < cfg.eps

/-- Definitional unfolding of `AdagradParams.IsAdmissible`. -/
theorem AdagradParams.isAdmissible_def (cfg : AdagradParams) :
    cfg.IsAdmissible = (0 < cfg.lr ∧ 0 < cfg.eps) := by rfl

@[simp, grind =]
theorem AdagradParams.isAdmissible_iff (cfg : AdagradParams) :
    cfg.IsAdmissible ↔ 0 < cfg.lr ∧ 0 < cfg.eps := Iff.rfl

/-- Strict positivity of `lr` for admissible AdaGrad hyperparameters. -/
theorem AdagradParams.IsAdmissible.lr_pos {cfg : AdagradParams} (h : cfg.IsAdmissible) :
    0 < cfg.lr := h.1

/-- Strict positivity of `eps` for admissible AdaGrad hyperparameters. -/
theorem AdagradParams.IsAdmissible.eps_pos {cfg : AdagradParams} (h : cfg.IsAdmissible) :
    0 < cfg.eps := h.2

/-- Default AdaGrad hyperparameters `lr = 1 / 100`, `eps = 1 / 100000000`. -/
noncomputable def adagradDefaultParams : AdagradParams where
  lr := 1 / 100
  eps := 1 / 100000000

/-- Definitional unfolding of `adagradDefaultParams`. -/
theorem adagradDefaultParams_def :
    adagradDefaultParams = { lr := 1 / 100, eps := 1 / 100000000 } := by rfl

@[simp, grind =]
theorem adagradDefaultParams_lr : adagradDefaultParams.lr = 1 / 100 := by rfl

@[simp, grind =]
theorem adagradDefaultParams_eps : adagradDefaultParams.eps = 1 / 100000000 := by rfl

/-- The default AdaGrad hyperparameters are admissible. -/
theorem adagradDefaultParams_isAdmissible : adagradDefaultParams.IsAdmissible := by
  rw [AdagradParams.isAdmissible_iff]
  norm_num

/-- State of deterministic coordinate-wise AdaGrad in `EuclideanSpace ℝ (Fin d)`. -/
@[ext]
structure AdagradState (d : ℕ) where
  /-- Current parameter vector `x_t ∈ EuclideanSpace ℝ (Fin d)`. -/
  params : EuclideanSpace ℝ (Fin d)
  /-- Cumulative coordinate-wise squared-gradient accumulator `G_t : Fin d → ℝ`. -/
  accum : Fin d → ℝ

/-- Initial AdaGrad state at parameter vector `x₀` with zero squared-gradient accumulator. -/
def AdagradState.init {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) : AdagradState d :=
  ⟨x₀, 0⟩

/-- Definitional unfolding of `AdagradState.init`. -/
theorem AdagradState.init_def {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) :
    AdagradState.init x₀ = ⟨x₀, 0⟩ := by rfl

@[simp, grind =]
theorem AdagradState.init_params {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) :
    (AdagradState.init x₀).params = x₀ := by rfl

@[simp, grind =]
theorem AdagradState.init_accum {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) :
    (AdagradState.init x₀).accum = 0 := by rfl

/-- Single deterministic coordinate-wise AdaGrad transition from state `st` under gradient `g`:
updates `G_{t+1, i} = G_{t, i} + (g i) ^ 2` and
`x_{t+1, i} = x_{t, i} - lr * g i / √(G_{t+1, i} + eps ^ 2)`. -/
noncomputable def adagradStep {d : ℕ} (cfg : AdagradParams) (st : AdagradState d)
    (g : EuclideanSpace ℝ (Fin d)) : AdagradState d :=
  let nextAccum : Fin d → ℝ := fun i ↦ st.accum i + (g i) ^ 2
  { params := WithLp.toLp 2 fun i ↦
      st.params i - cfg.lr * g i / Real.sqrt (nextAccum i + cfg.eps ^ 2)
    accum := nextAccum }

/-- Definitional unfolding of `adagradStep`. -/
theorem adagradStep_def {d : ℕ} (cfg : AdagradParams) (st : AdagradState d)
    (g : EuclideanSpace ℝ (Fin d)) :
    adagradStep cfg st g =
      { params := WithLp.toLp 2 fun i ↦
          st.params i - cfg.lr * g i / Real.sqrt (st.accum i + (g i) ^ 2 + cfg.eps ^ 2)
        accum := fun i ↦ st.accum i + (g i) ^ 2 } := by rfl

@[simp, grind =]
theorem adagradStep_accum {d : ℕ} (cfg : AdagradParams) (st : AdagradState d)
    (g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (adagradStep cfg st g).accum i = st.accum i + (g i) ^ 2 := by rfl

@[simp, grind =]
theorem adagradStep_params {d : ℕ} (cfg : AdagradParams) (st : AdagradState d)
    (g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (adagradStep cfg st g).params i =
      st.params i - cfg.lr * g i / Real.sqrt (st.accum i + (g i) ^ 2 + cfg.eps ^ 2) := by rfl

/-- Coordinate-wise accumulator nonnegativity preservation across `adagradStep`. -/
theorem adagradStep_accum_nonneg {d : ℕ} (cfg : AdagradParams) (st : AdagradState d)
    (g : EuclideanSpace ℝ (Fin d)) (i : Fin d) (h : 0 ≤ st.accum i) :
    0 ≤ (adagradStep cfg st g).accum i :=
  add_nonneg h (sq_nonneg (g i))

/-- Deterministic `t`-step AdaGrad rollout on objective `f` starting from `AdagradState.init x₀`. -/
noncomputable def adagradRollout {d : ℕ} (cfg : AdagradParams)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → AdagradState d
  | 0 => AdagradState.init x₀
  | t + 1 =>
    let st := adagradRollout cfg f x₀ t
    adagradStep cfg st (gradient f st.params)

@[simp, grind =]
theorem adagradRollout_zero {d : ℕ} (cfg : AdagradParams)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    adagradRollout cfg f x₀ 0 = AdagradState.init x₀ := by rfl

@[simp, grind =]
theorem adagradRollout_succ {d : ℕ} (cfg : AdagradParams)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    adagradRollout cfg f x₀ (t + 1) =
      adagradStep cfg (adagradRollout cfg f x₀ t)
        (gradient f (adagradRollout cfg f x₀ t).params) := by rfl

/-- Closed-form sum representation of the AdaGrad accumulator along `adagradRollout`. -/
theorem adagradRollout_accum_eq_sum {d : ℕ} (cfg : AdagradParams)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    (adagradRollout cfg f x₀ t).accum i =
      ∑ j ∈ Finset.range t, (gradient f (adagradRollout cfg f x₀ j).params i) ^ 2 := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [adagradRollout_succ, adagradStep_accum, ih, Finset.sum_range_succ]

/-- Nonnegativity of all AdaGrad accumulator entries along `adagradRollout`. -/
theorem adagradRollout_accum_nonneg {d : ℕ} (cfg : AdagradParams)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (i : Fin d) :
    0 ≤ (adagradRollout cfg f x₀ t).accum i := by
  rw [adagradRollout_accum_eq_sum]
  exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _

/-- Monotonicity of the AdaGrad accumulator along `adagradRollout`. -/
theorem adagradRollout_accum_mono {d : ℕ} (cfg : AdagradParams)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    {s t : ℕ} (hst : s ≤ t) (i : Fin d) :
    (adagradRollout cfg f x₀ s).accum i ≤ (adagradRollout cfg f x₀ t).accum i := by
  rw [adagradRollout_accum_eq_sum, adagradRollout_accum_eq_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hst)
    fun j _ _ ↦ sq_nonneg _

/-- Uniform cumulative squared-gradient energy bound for deterministic coordinate-wise AdaGrad:
`(2 * Δ / lr + 4 * lr * L_sum + 4 * lr ^ 2 * L_sum ^ 2 / eps + eps / 2) ^ 2`. -/
def adagradEnergyBound (lr eps Δ L_sum : ℝ) : ℝ :=
  (2 * Δ / lr + 4 * lr * L_sum + 4 * lr ^ 2 * L_sum ^ 2 / eps + eps / 2) ^ 2

/-- Definitional unfolding of `Optimization.adagradEnergyBound`. -/
theorem adagradEnergyBound_def (lr eps Δ L_sum : ℝ) :
    adagradEnergyBound lr eps Δ L_sum =
      (2 * Δ / lr + 4 * lr * L_sum + 4 * lr ^ 2 * L_sum ^ 2 / eps + eps / 2) ^ 2 := by rfl

/-- Nonnegativity of `adagradEnergyBound`. -/
theorem adagradEnergyBound_nonneg (lr eps Δ L_sum : ℝ) :
    0 ≤ adagradEnergyBound lr eps Δ L_sum :=
  sq_nonneg _

/-- Single-step coordinate-wise smooth descent inequality for `adagradStep`. -/
theorem adagrad_step_descent_le {d : ℕ} {cfg : AdagradParams} (hcfg : cfg.IsAdmissible)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {L : Fin d → ℝ} (hL : IsCoordSmoothOn f S L)
    {st : AdagradState d} (h_acc : ∀ i : Fin d, 0 ≤ st.accum i)
    (hx : st.params ∈ S) (hx' : (adagradStep cfg st (gradient f st.params)).params ∈ S) :
    f (adagradStep cfg st (gradient f st.params)).params ≤
      f st.params -
        cfg.lr * ∑ i : Fin d,
          (gradient f st.params i) ^ 2 /
            Real.sqrt (cfg.eps ^ 2 + (adagradStep cfg st (gradient f st.params)).accum i) +
        (cfg.lr ^ 2 / 2) * ∑ i : Fin d,
          L i * ((gradient f st.params i) ^ 2 /
            (cfg.eps ^ 2 + (adagradStep cfg st (gradient f st.params)).accum i)) := by
  set g : EuclideanSpace ℝ (Fin d) := gradient f st.params
  set st' : AdagradState d := adagradStep cfg st g
  have hdesc := hL.apply_le hx hx'
  have heps_sq : 0 < cfg.eps ^ 2 := sq_pos_of_pos hcfg.eps_pos
  have hinner : ⟪g, st'.params - st.params⟫_ℝ =
      -cfg.lr * ∑ i : Fin d, (g i) ^ 2 / Real.sqrt (cfg.eps ^ 2 + st'.accum i) := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, st', adagradStep_params,
      adagradStep_accum]
    rw [add_comm (cfg.eps ^ 2)]
    ring
  have hquad : (1 / 2 : ℝ) * ∑ i : Fin d, L i * (st'.params i - st.params i) ^ 2 =
      (cfg.lr ^ 2 / 2) * ∑ i : Fin d, L i * ((g i) ^ 2 / (cfg.eps ^ 2 + st'.accum i)) := by
    conv_lhs => rw [Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [st', adagradStep_params, adagradStep_accum]
    have hrad_pos : 0 < st.accum i + (g i) ^ 2 + cfg.eps ^ 2 := by
      linarith [h_acc i, sq_nonneg (g i), heps_sq]
    have hsq_sqrt : Real.sqrt (st.accum i + (g i) ^ 2 + cfg.eps ^ 2) ^ 2 =
        st.accum i + (g i) ^ 2 + cfg.eps ^ 2 :=
      Real.sq_sqrt hrad_pos.le
    have hdiv_sq :
        (-(cfg.lr * g i / Real.sqrt (st.accum i + (g i) ^ 2 + cfg.eps ^ 2))) ^ 2 =
          cfg.lr ^ 2 * ((g i) ^ 2 / (cfg.eps ^ 2 + (st.accum i + (g i) ^ 2))) := by
      rw [neg_sq, div_pow, mul_pow, hsq_sqrt]
      ring
    rw [show st.params i - cfg.lr * g i / Real.sqrt (st.accum i + (g i) ^ 2 + cfg.eps ^ 2) -
        st.params i = -(cfg.lr * g i / Real.sqrt (st.accum i + (g i) ^ 2 + cfg.eps ^ 2)) by ring,
      hdiv_sq]
    ring
  rw [hinner, hquad] at hdesc
  linarith

private lemma sqrt_le_div_sqrt_add_half {S eps : ℝ} (hS : 0 ≤ S) (heps : 0 < eps) :
    Real.sqrt S ≤ S / Real.sqrt (S + eps ^ 2) + eps / 2 := by
  set y : ℝ := Real.sqrt S
  have hy_nonneg : 0 ≤ y := Real.sqrt_nonneg S
  have hy_sq : y ^ 2 = S := Real.sq_sqrt hS
  rw [← hy_sq]
  by_cases hy : y ≤ eps / 2
  · have hdiv_nonneg : 0 ≤ y ^ 2 / Real.sqrt (y ^ 2 + eps ^ 2) := by positivity
    linarith
  · push Not at hy
    have h2y : 0 < 2 * y - eps := by linarith
    have hdenom_pos : 0 < Real.sqrt (y ^ 2 + eps ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    rw [← sub_le_iff_le_add, le_div_iff₀ hdenom_pos]
    have hsq_le : ((y - eps / 2) * Real.sqrt (y ^ 2 + eps ^ 2)) ^ 2 ≤ (y ^ 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hpoly : (y ^ 2) ^ 2 - (y - eps / 2) ^ 2 * (y ^ 2 + eps ^ 2) =
          (eps / 4) * ((2 * y - eps) * (2 * (y - 3 / 8 * eps) ^ 2 + 23 / 32 * eps ^ 2) +
            1 / 2 * eps ^ 2 * y) := by ring
      have hpos_rhs : 0 ≤ (eps / 4) *
          ((2 * y - eps) * (2 * (y - 3 / 8 * eps) ^ 2 + 23 / 32 * eps ^ 2) +
            1 / 2 * eps ^ 2 * y) := by positivity
      linarith
    nlinarith [sq_nonneg y]

private lemma dimensionless_adagrad_energy_bound {t δ α : ℝ}
    (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hα : 0 ≤ α)
    (hineq : t ^ 2 / Real.sqrt (t ^ 2 + 1) ≤ δ + α * Real.log (1 + t ^ 2)) :
    t ≤ 2 * δ + 8 * α + 16 * α ^ 2 + 1 / 2 := by
  by_cases ht_small : t ≤ 1 / 2
  · have hα_sq : 0 ≤ 16 * α ^ 2 := by positivity
    linarith
  · push Not at ht_small
    set x : ℝ := t - 1 / 4
    have hx_pos : 0 < x := by dsimp [x]; linarith
    have hfrac_ge : x - 1 / 8 ≤ t ^ 2 / Real.sqrt (t ^ 2 + 1) := by
      have hsqrt_pos : 0 < Real.sqrt (t ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
      rw [le_div_iff₀ hsqrt_pos]
      by_cases hx18 : x - 1 / 8 ≤ 0
      · exact (mul_nonpos_of_nonpos_of_nonneg hx18 hsqrt_pos.le).trans (sq_nonneg t)
      · push Not at hx18
        have ht38 : 3 / 8 < t := by dsimp [x] at hx18; linarith
        have hsq : ((x - 1 / 8) * Real.sqrt (t ^ 2 + 1)) ^ 2 ≤ (t ^ 2) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          have hxt : x - 1 / 8 = t - 3 / 8 := by dsimp [x]; ring
          rw [hxt]
          have hpoly : (t ^ 2) ^ 2 - (t - 3 / 8) ^ 2 * (t ^ 2 + 1) =
              ((3 * t - 1) * ((4 * t - 19 / 8) ^ 2 + 215 / 64) + 2 * t) / 64 := by ring
          have hpos_num : 0 ≤ (3 * t - 1) * ((4 * t - 19 / 8) ^ 2 + 215 / 64) + 2 * t := by
            nlinarith
          linarith
        nlinarith [sq_nonneg t]
    have hlog_rpow : Real.log (1 + t ^ 2) ≤ 4 * (1 + t ^ 2) ^ ((1 : ℝ) / 4) - 1 := by
      have h := log_one_add_div_le_rpow_sub_one (c := 1) (s := t ^ 2) (p := 1 / 4)
        one_pos (sq_nonneg t) (by norm_num) (by norm_num)
      simp only [div_one, Real.one_rpow, mul_one] at h
      have hdiv4 : (1 + t ^ 2) ^ ((1 : ℝ) / 4) / (1 / 4 : ℝ) =
          4 * (1 + t ^ 2) ^ ((1 : ℝ) / 4) := by ring
      linarith
    have hrpow_le : (1 + t ^ 2) ^ ((1 : ℝ) / 4) ≤ 5 / 4 + Real.sqrt x := by
      have hrhs_nn : 0 ≤ 5 / 4 + Real.sqrt x := by positivity
      have hpow4 : 1 + t ^ 2 ≤ (5 / 4 + Real.sqrt x) ^ 4 := by
        have htx : t = x + 1 / 4 := by dsimp [x]; ring
        rw [htx]
        have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_pos.le
        have hsx_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
        nlinarith [sq_nonneg (Real.sqrt x), sq_nonneg x]
      have hpow4_cast : (5 / 4 + Real.sqrt x) ^ 4 = (5 / 4 + Real.sqrt x) ^ (4 : ℝ) := by
        norm_cast
      calc (1 + t ^ 2) ^ ((1 : ℝ) / 4)
          ≤ ((5 / 4 + Real.sqrt x) ^ 4) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (by positivity) hpow4 (by norm_num)
        _ = ((5 / 4 + Real.sqrt x) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
            rw [hpow4_cast]
        _ = (5 / 4 + Real.sqrt x) ^ ((4 : ℝ) * ((1 : ℝ) / 4)) := by
            rw [← Real.rpow_mul hrhs_nn]
        _ = 5 / 4 + Real.sqrt x := by
            norm_num
    have hlog_sqrt : Real.log (1 + t ^ 2) ≤ 4 + 4 * Real.sqrt x := by linarith
    have hx_quad : x ≤ (δ + 4 * α + 1 / 8) + (4 * α) * Real.sqrt x := by
      have hmul : α * Real.log (1 + t ^ 2) ≤ α * (4 + 4 * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left hlog_sqrt hα
      linarith
    have hdec := sqrt_sub_quad_bound hx_pos.le hx_quad
    have hfin : x ≤ 2 * δ + 8 * α + 16 * α ^ 2 + 1 / 4 := by linarith
    dsimp [x] at hfin
    linarith

private lemma adagrad_energy_le {E lr eps Δ L_sum : ℝ}
    (hE : 0 ≤ E) (hlr : 0 < lr) (heps : 0 < eps) (hΔ : 0 ≤ Δ) (hL : 0 ≤ L_sum)
    (hineq : E / Real.sqrt (E + eps ^ 2) ≤
      Δ / lr + (lr * L_sum / 2) * Real.log (1 + E / eps ^ 2)) :
    E ≤ adagradEnergyBound lr eps Δ L_sum := by
  set t : ℝ := Real.sqrt E / eps
  have ht_nonneg : 0 ≤ t := by positivity
  have hE_eq : E = (t * eps) ^ 2 := by
    have hteps : t * eps = Real.sqrt E := div_mul_cancel₀ (Real.sqrt E) heps.ne'
    rw [hteps, Real.sq_sqrt hE]
  have hdiv_eps2 : E / eps ^ 2 = t ^ 2 := by
    rw [hE_eq]
    field_simp [heps.ne']
  have hsqrt_eq : Real.sqrt (E + eps ^ 2) = eps * Real.sqrt (t ^ 2 + 1) := by
    have h1 : E + eps ^ 2 = eps ^ 2 * (t ^ 2 + 1) := by
      rw [hE_eq]
      ring
    rw [h1, Real.sqrt_mul (sq_nonneg eps), Real.sqrt_sq heps.le]
  have hlhs_eq : E / Real.sqrt (E + eps ^ 2) = eps * (t ^ 2 / Real.sqrt (t ^ 2 + 1)) := by
    rw [hsqrt_eq]
    conv_lhs => rw [hE_eq]
    field_simp [heps.ne']
  set δ : ℝ := Δ / (lr * eps)
  set α : ℝ := lr * L_sum / (2 * eps)
  have hδ : 0 ≤ δ := by positivity
  have hα : 0 ≤ α := by positivity
  have hdim : t ^ 2 / Real.sqrt (t ^ 2 + 1) ≤ δ + α * Real.log (1 + t ^ 2) := by
    have hmul : eps * (t ^ 2 / Real.sqrt (t ^ 2 + 1)) ≤
        eps * (δ + α * Real.log (1 + t ^ 2)) := by
      have hrhs_eq : eps * (δ + α * Real.log (1 + t ^ 2)) =
          Δ / lr + (lr * L_sum / 2) * Real.log (1 + E / eps ^ 2) := by
        rw [hdiv_eps2]
        dsimp [δ, α]
        field_simp [heps.ne', hlr.ne']
      linarith
    exact le_of_mul_le_mul_left hmul heps
  have ht_le := dimensionless_adagrad_energy_bound ht_nonneg hδ hα hdim
  have hsqrtE_le : Real.sqrt E ≤
      2 * Δ / lr + 4 * lr * L_sum + 4 * lr ^ 2 * L_sum ^ 2 / eps + eps / 2 := by
    have hmul : t * eps ≤ (2 * δ + 8 * α + 16 * α ^ 2 + 1 / 2) * eps :=
      mul_le_mul_of_nonneg_right ht_le heps.le
    have hteps : t * eps = Real.sqrt E := div_mul_cancel₀ (Real.sqrt E) heps.ne'
    have hrhs_eq : (2 * δ + 8 * α + 16 * α ^ 2 + 1 / 2) * eps =
        2 * Δ / lr + 4 * lr * L_sum + 4 * lr ^ 2 * L_sum ^ 2 / eps + eps / 2 := by
      dsimp [δ, α]
      field_simp [heps.ne', hlr.ne']
      ring
    linarith
  rw [adagradEnergyBound_def, ← Real.sq_sqrt hE]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg E) hsqrtE_le 2

private lemma adagrad_sum_sq_div_sqrt_le {d T : ℕ}
    {cfg : AdagradParams} (hcfg : cfg.IsAdmissible)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {L : Fin d → ℝ}
    (hL : IsCoordSmoothOn f S L)
    {x₀ : EuclideanSpace ℝ (Fin d)} {Δ : ℝ}
    (hxS : ∀ t ≤ T, (adagradRollout cfg f x₀ t).params ∈ S)
    (hdrop : f x₀ - f (adagradRollout cfg f x₀ T).params ≤ Δ) :
    ∑ i : Fin d, ∑ t ∈ Finset.range T,
        (gradient f (adagradRollout cfg f x₀ t).params i) ^ 2 /
          Real.sqrt (cfg.eps ^ 2 + (adagradRollout cfg f x₀ (t + 1)).accum i) ≤
      Δ / cfg.lr + (cfg.lr / 2) * ∑ i : Fin d,
        L i * Real.log (1 + (adagradRollout cfg f x₀ T).accum i / cfg.eps ^ 2) := by
  have heps_sq : 0 < cfg.eps ^ 2 := sq_pos_of_pos hcfg.eps_pos
  have hstep : ∀ t ∈ Finset.range T,
      cfg.lr * ∑ i : Fin d,
          (gradient f (adagradRollout cfg f x₀ t).params i) ^ 2 /
            Real.sqrt (cfg.eps ^ 2 + (adagradRollout cfg f x₀ (t + 1)).accum i) ≤
        f (adagradRollout cfg f x₀ t).params - f (adagradRollout cfg f x₀ (t + 1)).params +
          (cfg.lr ^ 2 / 2) * ∑ i : Fin d,
            L i * ((gradient f (adagradRollout cfg f x₀ t).params i) ^ 2 /
              (cfg.eps ^ 2 + (adagradRollout cfg f x₀ (t + 1)).accum i)) := by
    intro t ht
    have ht_lt : t < T := Finset.mem_range.mp ht
    have hd := adagrad_step_descent_le hcfg hL
      (adagradRollout_accum_nonneg cfg f x₀ t)
      (hxS t ht_lt.le) (hxS (t + 1) ht_lt)
    rw [← adagradRollout_succ] at hd
    linarith
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have htel : ∑ t ∈ Finset.range T,
      (f (adagradRollout cfg f x₀ t).params - f (adagradRollout cfg f x₀ (t + 1)).params) =
      f x₀ - f (adagradRollout cfg f x₀ T).params := by
    simpa using Finset.sum_range_sub' (fun t ↦ f (adagradRollout cfg f x₀ t).params) T
  rw [htel] at hsum
  have hswap_lhs :
      ∑ t ∈ Finset.range T, ∑ i : Fin d,
          (gradient f (adagradRollout cfg f x₀ t).params i) ^ 2 /
            Real.sqrt (cfg.eps ^ 2 + (adagradRollout cfg f x₀ (t + 1)).accum i) =
        ∑ i : Fin d, ∑ t ∈ Finset.range T,
          (gradient f (adagradRollout cfg f x₀ t).params i) ^ 2 /
            Real.sqrt (cfg.eps ^ 2 + (adagradRollout cfg f x₀ (t + 1)).accum i) :=
    Finset.sum_comm
  have hswap_rhs :
      ∑ t ∈ Finset.range T, ∑ i : Fin d,
          L i * ((gradient f (adagradRollout cfg f x₀ t).params i) ^ 2 /
            (cfg.eps ^ 2 + (adagradRollout cfg f x₀ (t + 1)).accum i)) =
        ∑ i : Fin d, L i * ∑ t ∈ Finset.range T,
          (gradient f (adagradRollout cfg f x₀ t).params i) ^ 2 /
            (cfg.eps ^ 2 + (adagradRollout cfg f x₀ (t + 1)).accum i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum]
  rw [hswap_lhs, hswap_rhs] at hsum
  have hlog_sum :
      ∑ i : Fin d, L i * ∑ t ∈ Finset.range T,
          (gradient f (adagradRollout cfg f x₀ t).params i) ^ 2 /
            (cfg.eps ^ 2 + (adagradRollout cfg f x₀ (t + 1)).accum i) ≤
        ∑ i : Fin d, L i * Real.log (1 + (adagradRollout cfg f x₀ T).accum i / cfg.eps ^ 2) := by
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hL.nonneg i)
    have hlog := sum_range_div_add_partialSum_le_log heps_sq
      (a := fun t ↦ (gradient f (adagradRollout cfg f x₀ t).params i) ^ 2)
      (fun t ↦ sq_nonneg _) T
    have hcongr : ∀ t ∈ Finset.range T,
        (gradient f (adagradRollout cfg f x₀ t).params i) ^ 2 /
          (cfg.eps ^ 2 + (adagradRollout cfg f x₀ (t + 1)).accum i) =
        (gradient f (adagradRollout cfg f x₀ t).params i) ^ 2 /
          (cfg.eps ^ 2 + ∑ j ∈ Finset.range (t + 1),
            (gradient f (adagradRollout cfg f x₀ j).params i) ^ 2) := fun t _ ↦ by
      rw [adagradRollout_accum_eq_sum]
    rw [adagradRollout_accum_eq_sum, Finset.sum_congr rfl hcongr]
    exact hlog
  have hmul_lr :
      cfg.lr * ∑ i : Fin d, ∑ t ∈ Finset.range T,
          (gradient f (adagradRollout cfg f x₀ t).params i) ^ 2 /
            Real.sqrt (cfg.eps ^ 2 + (adagradRollout cfg f x₀ (t + 1)).accum i) ≤
        cfg.lr * (Δ / cfg.lr + (cfg.lr / 2) * ∑ i : Fin d,
          L i * Real.log (1 + (adagradRollout cfg f x₀ T).accum i / cfg.eps ^ 2)) := by
    have halg : cfg.lr * (Δ / cfg.lr + (cfg.lr / 2) * ∑ i : Fin d,
        L i * Real.log (1 + (adagradRollout cfg f x₀ T).accum i / cfg.eps ^ 2)) =
        Δ + (cfg.lr ^ 2 / 2) * ∑ i : Fin d,
          L i * Real.log (1 + (adagradRollout cfg f x₀ T).accum i / cfg.eps ^ 2) := by
      field_simp [hcfg.lr_pos.ne']
    rw [halg]
    have hquad_nonneg : 0 ≤ cfg.lr ^ 2 / 2 := by positivity
    nlinarith
  exact le_of_mul_le_mul_left hmul_lr hcfg.lr_pos

/-- Cumulative squared-gradient energy bound for deterministic coordinate-wise AdaGrad:
`∑ i, (adagradRollout cfg f x₀ T).accum i` is bounded by
`adagradEnergyBound cfg.lr cfg.eps Δ (coordSmoothSum L)`. -/
theorem adagrad_rollout_accum_sum_le {d T : ℕ}
    {cfg : AdagradParams} (hcfg : cfg.IsAdmissible)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {L : Fin d → ℝ}
    (hL : IsCoordSmoothOn f S L)
    {x₀ : EuclideanSpace ℝ (Fin d)} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hxS : ∀ t ≤ T, (adagradRollout cfg f x₀ t).params ∈ S)
    (hdrop : f x₀ - f (adagradRollout cfg f x₀ T).params ≤ Δ) :
    ∑ i : Fin d, (adagradRollout cfg f x₀ T).accum i ≤
      adagradEnergyBound cfg.lr cfg.eps Δ (coordSmoothSum L) := by
  set E : ℝ := ∑ i : Fin d, (adagradRollout cfg f x₀ T).accum i
  have hE_nonneg : 0 ≤ E := Finset.sum_nonneg fun i _ ↦ adagradRollout_accum_nonneg cfg f x₀ T i
  have hbase := adagrad_sum_sq_div_sqrt_le hcfg hL hxS hdrop
  have hlhs_ge : E / Real.sqrt (E + cfg.eps ^ 2) ≤
      ∑ i : Fin d, ∑ t ∈ Finset.range T,
        (gradient f (adagradRollout cfg f x₀ t).params i) ^ 2 /
          Real.sqrt (cfg.eps ^ 2 + (adagradRollout cfg f x₀ (t + 1)).accum i) := by
    have hsqrt_pos : 0 < Real.sqrt (E + cfg.eps ^ 2) :=
      Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos hE_nonneg (sq_pos_of_pos hcfg.eps_pos))
    have hterm : ∑ i : Fin d, ∑ t ∈ Finset.range T,
        (gradient f (adagradRollout cfg f x₀ t).params i) ^ 2 / Real.sqrt (E + cfg.eps ^ 2) ≤
        ∑ i : Fin d, ∑ t ∈ Finset.range T,
          (gradient f (adagradRollout cfg f x₀ t).params i) ^ 2 /
            Real.sqrt (cfg.eps ^ 2 + (adagradRollout cfg f x₀ (t + 1)).accum i) := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t ht ↦ ?_
      have ht_lt : t < T := Finset.mem_range.mp ht
      have hle_accum : (adagradRollout cfg f x₀ (t + 1)).accum i ≤ E :=
        (adagradRollout_accum_mono cfg f x₀ ht_lt i).trans
          (Finset.single_le_sum (fun j _ ↦ adagradRollout_accum_nonneg cfg f x₀ T j)
            (Finset.mem_univ i))
      have hdenom_pos : 0 < Real.sqrt (cfg.eps ^ 2 + (adagradRollout cfg f x₀ (t + 1)).accum i) :=
        Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hcfg.eps_pos)
          (adagradRollout_accum_nonneg cfg f x₀ (t + 1) i))
      exact div_le_div_of_nonneg_left (sq_nonneg _) hdenom_pos
        (Real.sqrt_le_sqrt (by linarith))
    have heq : ∑ i : Fin d, ∑ t ∈ Finset.range T,
        (gradient f (adagradRollout cfg f x₀ t).params i) ^ 2 / Real.sqrt (E + cfg.eps ^ 2) =
        E / Real.sqrt (E + cfg.eps ^ 2) := by
      simp_rw [← Finset.sum_div, ← adagradRollout_accum_eq_sum]
      rfl
    exact heq ▸ hterm
  have hrhs_le :
      Δ / cfg.lr + (cfg.lr / 2) * ∑ i : Fin d,
        L i * Real.log (1 + (adagradRollout cfg f x₀ T).accum i / cfg.eps ^ 2) ≤
      Δ / cfg.lr + (cfg.lr * coordSmoothSum L / 2) * Real.log (1 + E / cfg.eps ^ 2) := by
    have hlog_le : ∑ i : Fin d,
        L i * Real.log (1 + (adagradRollout cfg f x₀ T).accum i / cfg.eps ^ 2) ≤
        coordSmoothSum L * Real.log (1 + E / cfg.eps ^ 2) := by
      rw [coordSmoothSum_def, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hL.nonneg i)
      have hi_le : (adagradRollout cfg f x₀ T).accum i ≤ E :=
        Finset.single_le_sum (fun j _ ↦ adagradRollout_accum_nonneg cfg f x₀ T j)
          (Finset.mem_univ i)
      have heps_sq : 0 < cfg.eps ^ 2 := sq_pos_of_pos hcfg.eps_pos
      have hpos1 : 0 < 1 + (adagradRollout cfg f x₀ T).accum i / cfg.eps ^ 2 :=
        add_pos_of_pos_of_nonneg zero_lt_one
          (div_nonneg (adagradRollout_accum_nonneg cfg f x₀ T i) heps_sq.le)
      exact Real.log_le_log hpos1
        (add_le_add le_rfl (div_le_div_of_nonneg_right hi_le heps_sq.le))
    have hmul := mul_le_mul_of_nonneg_left hlog_le (div_nonneg hcfg.lr_pos.le zero_le_two)
    have hassoc : (cfg.lr / 2) * (coordSmoothSum L * Real.log (1 + E / cfg.eps ^ 2)) =
        (cfg.lr * coordSmoothSum L / 2) * Real.log (1 + E / cfg.eps ^ 2) := by ring
    linarith
  exact adagrad_energy_le hE_nonneg hcfg.lr_pos hcfg.eps_pos hΔ
    (coordSmoothSum_nonneg hL.nonneg) (hlhs_ge.trans (hbase.trans hrhs_le))

/-- $O(1/\sqrt{T})$ average gradient $\ell_1$-norm convergence bound for deterministic
coordinate-wise AdaGrad on coordinate-smooth objectives. -/
theorem adagrad_coordSmooth_avg_grad_l1_le {d T : ℕ} (hT : 0 < T)
    {cfg : AdagradParams} (hcfg : cfg.IsAdmissible)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))}
    {L : Fin d → ℝ} (hL : IsCoordSmoothOn f S L)
    {x₀ : EuclideanSpace ℝ (Fin d)} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hxS : ∀ t ≤ T, (adagradRollout cfg f x₀ t).params ∈ S)
    (hdrop : f x₀ - f (adagradRollout cfg f x₀ T).params ≤ Δ) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        vecL1Norm (gradient f (adagradRollout cfg f x₀ t).params) ≤
      (1 / Real.sqrt T) * (Δ / cfg.lr +
        (cfg.lr * coordSmoothSum L / 2) * Real.log (1 +
          adagradEnergyBound cfg.lr cfg.eps Δ (coordSmoothSum L) / cfg.eps ^ 2) +
        (d : ℝ) * cfg.eps / 2) := by
  have heps_sq : 0 < cfg.eps ^ 2 := sq_pos_of_pos hcfg.eps_pos
  have henergy := adagrad_rollout_accum_sum_le hcfg hL hΔ hxS hdrop
  have hbase := adagrad_sum_sq_div_sqrt_le hcfg hL hxS hdrop
  have hlog_bound :
      ∑ i : Fin d, L i * Real.log (1 + (adagradRollout cfg f x₀ T).accum i / cfg.eps ^ 2) ≤
        coordSmoothSum L * Real.log (1 +
          adagradEnergyBound cfg.lr cfg.eps Δ (coordSmoothSum L) / cfg.eps ^ 2) := by
    rw [coordSmoothSum_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hL.nonneg i)
    have hi_le : (adagradRollout cfg f x₀ T).accum i ≤
        adagradEnergyBound cfg.lr cfg.eps Δ (coordSmoothSum L) :=
      (Finset.single_le_sum (fun j _ ↦ adagradRollout_accum_nonneg cfg f x₀ T j)
        (Finset.mem_univ i)).trans henergy
    have hpos1 : 0 < 1 + (adagradRollout cfg f x₀ T).accum i / cfg.eps ^ 2 :=
      add_pos_of_pos_of_nonneg zero_lt_one
        (div_nonneg (adagradRollout_accum_nonneg cfg f x₀ T i) heps_sq.le)
    exact Real.log_le_log hpos1
      (add_le_add le_rfl (div_le_div_of_nonneg_right hi_le heps_sq.le))
  have hsqrt_sum :
      ∑ i : Fin d, Real.sqrt ((adagradRollout cfg f x₀ T).accum i) ≤
        Δ / cfg.lr + (cfg.lr * coordSmoothSum L / 2) * Real.log (1 +
          adagradEnergyBound cfg.lr cfg.eps Δ (coordSmoothSum L) / cfg.eps ^ 2) +
          (d : ℝ) * cfg.eps / 2 := by
    have h1 :
        ∑ i : Fin d, Real.sqrt ((adagradRollout cfg f x₀ T).accum i) ≤
          (∑ i : Fin d, (adagradRollout cfg f x₀ T).accum i /
            Real.sqrt ((adagradRollout cfg f x₀ T).accum i + cfg.eps ^ 2)) +
            (d : ℝ) * cfg.eps / 2 := by
      calc ∑ i : Fin d, Real.sqrt ((adagradRollout cfg f x₀ T).accum i)
          ≤ ∑ i : Fin d, ((adagradRollout cfg f x₀ T).accum i /
              Real.sqrt ((adagradRollout cfg f x₀ T).accum i + cfg.eps ^ 2) + cfg.eps / 2) :=
            Finset.sum_le_sum fun i _ ↦
              sqrt_le_div_sqrt_add_half (adagradRollout_accum_nonneg cfg f x₀ T i) hcfg.eps_pos
        _ = (∑ i : Fin d, (adagradRollout cfg f x₀ T).accum i /
              Real.sqrt ((adagradRollout cfg f x₀ T).accum i + cfg.eps ^ 2)) +
              (d : ℝ) * cfg.eps / 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            ring
    have h2 :
        ∑ i : Fin d, (adagradRollout cfg f x₀ T).accum i /
            Real.sqrt ((adagradRollout cfg f x₀ T).accum i + cfg.eps ^ 2) ≤
          ∑ i : Fin d, ∑ t ∈ Finset.range T,
            (gradient f (adagradRollout cfg f x₀ t).params i) ^ 2 /
              Real.sqrt (cfg.eps ^ 2 + (adagradRollout cfg f x₀ (t + 1)).accum i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hterm : ∑ t ∈ Finset.range T,
          (gradient f (adagradRollout cfg f x₀ t).params i) ^ 2 /
            Real.sqrt ((adagradRollout cfg f x₀ T).accum i + cfg.eps ^ 2) ≤
          ∑ t ∈ Finset.range T,
            (gradient f (adagradRollout cfg f x₀ t).params i) ^ 2 /
              Real.sqrt (cfg.eps ^ 2 + (adagradRollout cfg f x₀ (t + 1)).accum i) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have ht_lt : t < T := Finset.mem_range.mp ht
        have hsub_pos :
            0 < Real.sqrt (cfg.eps ^ 2 + (adagradRollout cfg f x₀ (t + 1)).accum i) :=
          Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg heps_sq
            (adagradRollout_accum_nonneg cfg f x₀ (t + 1) i))
        exact div_le_div_of_nonneg_left (sq_nonneg _) hsub_pos
          (Real.sqrt_le_sqrt (by linarith [adagradRollout_accum_mono cfg f x₀ ht_lt i]))
      have heq : ∑ t ∈ Finset.range T,
          (gradient f (adagradRollout cfg f x₀ t).params i) ^ 2 /
            Real.sqrt ((adagradRollout cfg f x₀ T).accum i + cfg.eps ^ 2) =
          (adagradRollout cfg f x₀ T).accum i /
            Real.sqrt ((adagradRollout cfg f x₀ T).accum i + cfg.eps ^ 2) := by
        rw [← Finset.sum_div, ← adagradRollout_accum_eq_sum]
      exact heq ▸ hterm
    have h3 : (cfg.lr / 2) * ∑ i : Fin d,
        L i * Real.log (1 + (adagradRollout cfg f x₀ T).accum i / cfg.eps ^ 2) ≤
        (cfg.lr * coordSmoothSum L / 2) * Real.log (1 +
          adagradEnergyBound cfg.lr cfg.eps Δ (coordSmoothSum L) / cfg.eps ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_bound (div_nonneg hcfg.lr_pos.le zero_le_two)
      have hassoc : (cfg.lr / 2) * (coordSmoothSum L * Real.log (1 +
          adagradEnergyBound cfg.lr cfg.eps Δ (coordSmoothSum L) / cfg.eps ^ 2)) =
          (cfg.lr * coordSmoothSum L / 2) * Real.log (1 +
            adagradEnergyBound cfg.lr cfg.eps Δ (coordSmoothSum L) / cfg.eps ^ 2) := by ring
      linarith
    have h4 :
        (∑ i : Fin d, ∑ t ∈ Finset.range T,
            (gradient f (adagradRollout cfg f x₀ t).params i) ^ 2 /
              Real.sqrt (cfg.eps ^ 2 + (adagradRollout cfg f x₀ (t + 1)).accum i)) +
          (d : ℝ) * cfg.eps / 2 ≤
        Δ / cfg.lr + (cfg.lr * coordSmoothSum L / 2) * Real.log (1 +
          adagradEnergyBound cfg.lr cfg.eps Δ (coordSmoothSum L) / cfg.eps ^ 2) +
          (d : ℝ) * cfg.eps / 2 :=
      add_le_add (hbase.trans (add_le_add le_rfl h3)) le_rfl
    exact (h1.trans (add_le_add h2 le_rfl)).trans h4
  have hl1_sum :
      ∑ t ∈ Finset.range T, vecL1Norm (gradient f (adagradRollout cfg f x₀ t).params) ≤
        Real.sqrt T * ∑ i : Fin d, Real.sqrt ((adagradRollout cfg f x₀ T).accum i) := by
    simp_rw [vecL1Norm]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range T)
      (fun t ↦ |gradient f (adagradRollout cfg f x₀ t).params i|) (fun _ ↦ (1 : ℝ))
    have hlhs : ∑ t ∈ Finset.range T,
        |gradient f (adagradRollout cfg f x₀ t).params i| * (1 : ℝ) =
        ∑ t ∈ Finset.range T, |gradient f (adagradRollout cfg f x₀ t).params i| := by simp
    have hacc : Real.sqrt (∑ t ∈ Finset.range T,
        |gradient f (adagradRollout cfg f x₀ t).params i| ^ 2) =
        Real.sqrt ((adagradRollout cfg f x₀ T).accum i) := by
      simp only [sq_abs]
      rw [← adagradRollout_accum_eq_sum]
    have hcard : Real.sqrt (∑ _t ∈ Finset.range T, (1 : ℝ) ^ 2) = Real.sqrt T := by simp
    rw [hlhs, hacc, hcard, mul_comm] at hcs
    exact hcs
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hmul_T := mul_le_mul_of_nonneg_left
    (hl1_sum.trans (mul_le_mul_of_nonneg_left hsqrt_sum hsqrtT_pos.le))
    (div_nonneg zero_le_one (Nat.cast_nonneg T))
  have hcoef : (1 / (T : ℝ)) * Real.sqrt T = 1 / Real.sqrt T := by
    rw [one_div_mul_eq_div, div_eq_div_iff hT_pos.ne' hsqrtT_pos.ne', one_mul,
      Real.mul_self_sqrt hT_pos.le]
  rwa [← mul_assoc, hcoef] at hmul_T

/-! ### Concrete `EuclideanSpace ℝ (Fin 2)` non-vacuity and sharpness witnesses -/

section Witnesses

/-- Anisotropic convex quadratic `f(x) = (1 / 2) * x₀² + 2 * x₁²` on `EuclideanSpace ℝ (Fin 2)`. -/
def anisoQuad (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (x 0) ^ 2 + 2 * (x 1) ^ 2

private lemma hasGradientAt_anisoQuad (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt anisoQuad (WithLp.toLp 2 ![x 0, 4 * x 1]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt
  have hcomb := ((h0.pow 2).const_mul (1 / 2 : ℝ)).add ((h1.pow 2).const_mul 2)
  refine hcomb.congr_fderiv ?_
  ext v
  change ((1 / 2 : ℝ) • (2 • x 0 ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
      (2 : ℝ) • (2 • x 1 ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) v =
    ⟪WithLp.toLp 2 ![x 0, 4 * x 1], v⟫_ℝ
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply]
  ring

private lemma gradient_anisoQuad (x : EuclideanSpace ℝ (Fin 2)) :
    gradient anisoQuad x = WithLp.toLp 2 ![x 0, 4 * x 1] :=
  (hasGradientAt_anisoQuad x).gradient

/-- Positive witness: `anisoQuad` is globally coordinate-wise smooth with constants `![1, 4]`
(whose sum `5` is strictly smaller than `2 * 4 = 8` from isotropic `4`-smoothness). -/
theorem isCoordSmooth_anisoQuad : IsCoordSmooth anisoQuad ![1, 4] := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun x _ y _ ↦ ?_⟩
  have hinner : ⟪gradient anisoQuad x, y - x⟫_ℝ =
      x 0 * (y 0 - x 0) + 4 * x 1 * (y 1 - x 1) := by
    rw [gradient_anisoQuad, PiLp.inner_apply, Fin.sum_univ_two]
    simp [RCLike.inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hdiff : anisoQuad y - anisoQuad x - ⟪gradient anisoQuad x, y - x⟫_ℝ =
      (1 / 2 : ℝ) * (1 * (y 0 - x 0) ^ 2 + 4 * (y 1 - x 1) ^ 2) := by
    rw [hinner]; dsimp [anisoQuad]; ring
  have hsum : ∑ i : Fin 2, (![1, 4] : Fin 2 → ℝ) i * (y i - x i) ^ 2 =
      1 * (y 0 - x 0) ^ 2 + 4 * (y 1 - x 1) ^ 2 := by
    rw [Fin.sum_univ_two]; simp
  rw [hdiff, hsum, abs_of_nonneg (by positivity)]

/-- Sharpness witness: neither coordinate constant in `![1, 4]` for `anisoQuad` can be
strictly decreased without violating `IsCoordSmooth`. -/
theorem not_isCoordSmooth_anisoQuad_of_lt {L : Fin 2 → ℝ} (h : L 0 < 1 ∨ L 1 < 4) :
    ¬ IsCoordSmooth anisoQuad L := by
  intro hsm
  rcases h with h0 | h1
  · have hrem := hsm.abs_sub_sub_inner_le (mem_univ 0) (mem_univ (WithLp.toLp 2 ![1, 0]))
    rw [gradient_anisoQuad, Fin.sum_univ_two] at hrem
    simp [anisoQuad, PiLp.inner_apply] at hrem; linarith
  · have hrem := hsm.abs_sub_sub_inner_le (mem_univ 0) (mem_univ (WithLp.toLp 2 ![0, 1]))
    rw [gradient_anisoQuad, Fin.sum_univ_two] at hrem
    simp [anisoQuad, PiLp.inner_apply] at hrem; linarith

/-- Non-vacuous `EuclideanSpace ℝ (Fin 2)` witness for `adagrad_coordSmooth_avg_grad_l1_le`:
running one step of AdaGrad (`lr = 1`, `eps = 1`) from `x₀ = (1, 1)` on `anisoQuad` makes
strictly nonzero progress and satisfies the $O(1/\sqrt{T})$ gradient $\ell_1$-norm bound. -/
theorem adagrad_anisoQuad_fin2_witness :
    let cfg : AdagradParams := ⟨1, 1⟩
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let L : Fin 2 → ℝ := ![1, 4]
    cfg.IsAdmissible ∧
      (adagradRollout cfg anisoQuad x₀ 1).params ≠ x₀ ∧
      (1 / (1 : ℝ)) * ∑ t ∈ Finset.range 1,
          vecL1Norm (gradient anisoQuad (adagradRollout cfg anisoQuad x₀ t).params) ≤
        (1 / Real.sqrt 1) * ((5 / 2 : ℝ) / cfg.lr +
          (cfg.lr * coordSmoothSum L / 2) * Real.log (1 +
            adagradEnergyBound cfg.lr cfg.eps (5 / 2) (coordSmoothSum L) / cfg.eps ^ 2) +
          ((2 : ℕ) : ℝ) * cfg.eps / 2) := by
  intro cfg x₀ L
  have hcfg : cfg.IsAdmissible := by rw [AdagradParams.isAdmissible_iff]; norm_num
  have hprog : (adagradRollout cfg anisoQuad x₀ 1).params ≠ x₀ := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    rw [adagradRollout_succ, adagradRollout_zero, adagradStep_params,
      AdagradState.init_params, AdagradState.init_accum, gradient_anisoQuad] at h0
    simp only [cfg, x₀, Pi.zero_apply, zero_add, Matrix.cons_val_zero] at h0
    have hdiv_pos : 0 < (1 : ℝ) * 1 / Real.sqrt (1 ^ 2 + 1 ^ 2) := by positivity
    linarith
  have hdrop : anisoQuad x₀ - anisoQuad (adagradRollout cfg anisoQuad x₀ 1).params ≤ 5 / 2 := by
    have hx0 : anisoQuad x₀ = 5 / 2 := by
      simp [anisoQuad, x₀, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    have hx1 : 0 ≤ anisoQuad (adagradRollout cfg anisoQuad x₀ 1).params := by
      dsimp [anisoQuad]; positivity
    linarith
  have hrate := adagrad_coordSmooth_avg_grad_l1_le (T := 1) zero_lt_one hcfg
    (isCoordSmooth_anisoQuad.isCoordSmoothOn univ)
    (by norm_num : (0 : ℝ) ≤ 5 / 2) (fun _ _ ↦ mem_univ _) hdrop
  have hLeq : L = ![1, 4] := rfl
  rw [hLeq]
  exact ⟨hcfg, hprog, by simpa only [Nat.cast_one] using hrate⟩

/-- Sharpness witness for `adagrad_step_descent_le`: when the step size `lr` is too large
(`lr = 3`, `eps = 1`) at `x₀ = (1, 0)` on `anisoQuad`, a single AdaGrad step strictly increases
the objective (`anisoQuad x₀ < anisoQuad x₁`), showing the curvature penalty term in
`adagrad_step_descent_le` is essential. -/
theorem not_adagrad_step_descent_of_large_lr :
    let cfg : AdagradParams := ⟨3, 1⟩
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let x₁ := (adagradStep cfg (AdagradState.init x₀) (gradient anisoQuad x₀)).params
    anisoQuad x₀ < anisoQuad x₁ := by
  intro cfg x₀ x₁
  have hval0 : anisoQuad x₀ = 1 / 2 := by simp [anisoQuad, x₀]
  have hgrad0 : gradient anisoQuad x₀ = WithLp.toLp 2 ![1, 0] := by
    rw [gradient_anisoQuad]; simp [x₀]
  have hstep0 : x₁ 0 = 1 - 3 / Real.sqrt 2 := by
    simp only [x₁, adagradStep_params, hgrad0, cfg, x₀]; norm_num
  have hstep1 : x₁ 1 = 0 := by simp [x₁, adagradStep_params, hgrad0, cfg, x₀]
  have hval1 : anisoQuad x₁ = (1 / 2 : ℝ) * (1 - 3 / Real.sqrt 2) ^ 2 := by
    rw [anisoQuad, hstep0, hstep1]; ring
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrat : 3 / Real.sqrt 2 = (3 / 2 : ℝ) * Real.sqrt 2 := by
    rw [div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num))]
    calc (3 : ℝ) = (3 / 2 : ℝ) * Real.sqrt 2 ^ 2 := by rw [hsq2]; norm_num
      _ = (3 / 2 : ℝ) * Real.sqrt 2 * Real.sqrt 2 := by ring
  have hval1' : anisoQuad x₁ = 11 / 4 - (3 / 2 : ℝ) * Real.sqrt 2 := by
    rw [hval1, hrat]
    have h1 : (1 - (3 / 2 : ℝ) * Real.sqrt 2) ^ 2 =
        1 - 3 * Real.sqrt 2 + (9 / 4 : ℝ) * Real.sqrt 2 ^ 2 := by ring
    rw [h1, hsq2]; ring
  have hsqrt_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- Orthogonal reparameterization witness on `EuclideanSpace ℝ (Fin 2)`: swapping the two
coordinates via the linear isometry equivalence `V(x₀, x₁) = (x₁, x₀)` preserves the local
minimizer `0` and transforms the Hessian quadratic form of `anisoQuad` from `v₀² + 4 v₁²` to
`4 v₀² + v₁²`. -/
theorem anisoQuad_swap_hessian_witness :
    let swap : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1))
    IsLocalMin (anisoQuad ∘ swap) (swap.symm 0) ∧
      IsCoordSmooth (anisoQuad ∘ swap) ![4, 1] := by
  intro swap
  have hmin0 : IsLocalMin anisoQuad 0 := by
    refine Eventually.of_forall fun y ↦ ?_
    have h0 : anisoQuad 0 = 0 := by simp [anisoQuad]
    rw [h0]; dsimp [anisoQuad]; positivity
  refine ⟨isLocalMin_comp_linearIsometryEquiv swap hmin0,
    ⟨fun i ↦ by fin_cases i <;> norm_num, fun x _ y _ ↦ ?_⟩⟩
  have hcomp : ∀ z : EuclideanSpace ℝ (Fin 2),
      (anisoQuad ∘ swap) z = (1 / 2 : ℝ) * (z 1) ^ 2 + 2 * (z 0) ^ 2 := by
    intro z; simp [anisoQuad, swap]
  have hgrad : ∀ z : EuclideanSpace ℝ (Fin 2),
      gradient (anisoQuad ∘ swap) z = WithLp.toLp 2 ![4 * z 0, z 1] := by
    intro z; rw [TauCeti.gradient_comp_linearIsometryEquiv_right, gradient_anisoQuad]
    ext i; fin_cases i <;> simp [swap]
  rw [hcomp y, hcomp x, hgrad x, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue]
  have halg : (1 / 2 : ℝ) * (y 1) ^ 2 + 2 * (y 0) ^ 2 -
      ((1 / 2 : ℝ) * (x 1) ^ 2 + 2 * (x 0) ^ 2) -
      ((y 0 - x 0) * (4 * x 0) + (y 1 - x 1) * x 1) =
      (1 / 2 : ℝ) * (4 * (y 0 - x 0) ^ 2 + 1 * (y 1 - x 1) ^ 2) := by ring
  rw [halg, abs_of_nonneg (by positivity)]

end Witnesses

end Optimization

end
