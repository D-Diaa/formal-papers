module

public import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.PositiveDefinite.Kernel.Universal

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Lipschitz Kernels, Taylor Power-Series Universal Kernels, and Vector-Valued Ridge Regression

This module develops Lipschitz regularity, Christmann--Steinwart power-series universality,
Gaussian RBF universality, vector-valued density, and finite-sample kernel ridge regression on top
of Mathlib's `RKHS` interface (`Mathlib.Analysis.InnerProductSpace.Reproducing`),
`TauCeti.IsUniversalKernel`, and `PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge`:

1. **Lipschitz kernels and RKHS functional Lipschitz continuity**: `RKHS.IsLipschitzKernel`
   bound `|k u u - 2 * k u v + k v v| ≤ r ^ 2 * dist u v ^ 2` (`0 ≤ r`), monotonicity in `r`,
   and the sharp `(r * ‖f‖)`-Lipschitz bound (`RKHS.IsLipschitzKernel.lipschitzWith`,
   `RKHS.IsLipschitzKernel.dist_le`, `RKHS.IsLipschitzKernel.lipschitzWith_scalar`) for elements
   of separable (`IsScalarIdKernel`) and scalar RKHSs.
2. **Gaussian RBF kernel**: `RKHS.gaussianRBF`, positive semidefiniteness
   (`RKHS.posSemidef_gaussianRBF`), and sharp `(1 / |σ|)`- and `(1 / σ ^ 2)`-Lipschitz
   regularity (`RKHS.isLipschitzKernel_gaussianRBF`, `RKHS.isLipschitzKernel_gaussianRBF_sq`).
3. **Christmann--Steinwart Taylor power-series universal kernel theorem**: `RKHS.taylorInnerKernel`,
   positive semidefiniteness (`RKHS.posSemidef_taylorInnerKernel`), elementary ℓ²-tensor
   feature map and Stone--Weierstrass universality on arbitrary compact subsets of arbitrary real
   Hilbert spaces (`RKHS.isUniversalKernel_taylorInnerKernel`), and Gaussian RBF universality
   (`RKHS.isUniversalKernel_gaussianRBF`).
4. **Vector-valued scalar-times-identity universal kernels**: density of separable kernel sections
   `x ↦ k u x • α` in `C(X, V)` for finite-dimensional `V`
   (`RKHS.dense_span_scalarId_continuousMap`) and dense range of the continuous embedding
   `RKHS.toContinuousMap : H →L[ℝ] C(X, V)`
   (`RKHS.denseRange_toContinuousMap_of_isScalarIdKernel`).
5. **Unnormalized squared-norm kernel ridge regression and matrix representer theorem**:
   `RKHS.ridgeObjective`, `RKHS.ridgeMinimizer`, global optimality (`RKHS.isLeast_ridgeObjective`,
   `RKHS.ridgeObjective_lt_of_ne`, `RKHS.eq_ridgeMinimizer_of_isMinOn`), separable representer
   system (`RKHS.ridgeMinimizer_scalarId_representer`), invertibility of `K + γ • 1`
   (`RKHS.isUnit_gramMatrix_add_smul`), and closed-form matrix inversion
   (`RKHS.ridgeMinimizer_scalar_inv_eq`).
6. **Non-vacuity and sharpness witnesses**: concrete Gaussian RBF RKHS witness on the compact unit
   ball of `EuclideanSpace ℝ (Fin 2)` (`RKHS.exists_universal_lipschitz_gaussianRBF_finTwo`) and
   non-universality of the constant kernel `1` on `Fin 2`
   (`RKHS.not_isUniversalKernel_const_finTwo`).

## Main declarations

* `RKHS.IsLipschitzKernel`, `RKHS.isLipschitzKernel_def`, `RKHS.isLipschitzKernel_iff`,
  `RKHS.IsLipschitzKernel.nonneg`, `RKHS.IsLipschitzKernel.mono`, `RKHS.IsLipschitzKernel.dist_le`,
  `RKHS.IsLipschitzKernel.lipschitzWith`, `RKHS.IsLipschitzKernel.lipschitzWith_scalar`.
* `RKHS.gaussianRBF`, `RKHS.gaussianRBF_def`, `RKHS.gaussianRBF_self`,
  `RKHS.continuous_gaussianRBF`, `RKHS.posSemidef_gaussianRBF`,
  `RKHS.isLipschitzKernel_gaussianRBF`, `RKHS.isLipschitzKernel_gaussianRBF_sq`.
* `RKHS.taylorInnerKernel`, `RKHS.taylorInnerKernel_def`, `RKHS.posSemidef_taylorInnerKernel`,
  `RKHS.isUniversalKernel_taylorInnerKernel`, `RKHS.isUniversalKernel_gaussianRBF`.
* `RKHS.toContinuousMap`, `RKHS.toContinuousMap_def`, `RKHS.toContinuousMap_apply`,
  `RKHS.IsScalarIdKernel.continuous_kernel`, `RKHS.dense_span_scalarId_continuousMap`,
  `RKHS.denseRange_toContinuousMap_of_isScalarIdKernel`.
* `RKHS.ridgeObjective`, `RKHS.ridgeObjective_def`, `RKHS.ridgeMinimizer`,
  `RKHS.ridgeMinimizer_def`, `RKHS.isLeast_ridgeObjective`, `RKHS.ridgeObjective_lt_of_ne`,
  `RKHS.eq_ridgeMinimizer_of_isMinOn`, `RKHS.ridgeMinimizer_scalarId_representer`,
  `RKHS.isUnit_gramMatrix_add_smul`, `RKHS.ridgeMinimizer_scalar_inv_eq`.
* `RKHS.exists_universal_lipschitz_gaussianRBF_finTwo`, `RKHS.not_isUniversalKernel_const_finTwo`.
-/

public section

noncomputable section

open ContinuousLinearMap InnerProductSpace Matrix
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal Topology lp

namespace RKHS

/-! ### Lipschitz kernels and RKHS functional Lipschitz continuity -/

section LipschitzKernel

/-- A scalar kernel `k : X → X → ℝ` on a pseudometric space `X` is **`r`-Lipschitz**
(`IsLipschitzKernel k r`) when `0 ≤ r` and `|k u u - 2 * k u v + k v v| ≤ r ^ 2 * dist u v ^ 2`
for all `u, v : X`. -/
def IsLipschitzKernel {X : Type*} [PseudoMetricSpace X] (k : X → X → ℝ) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ u v : X, |k u u - 2 * k u v + k v v| ≤ r ^ 2 * dist u v ^ 2

/-- Definitional formula for `RKHS.IsLipschitzKernel`. -/
theorem isLipschitzKernel_def {X : Type*} [PseudoMetricSpace X] (k : X → X → ℝ) (r : ℝ) :
    IsLipschitzKernel k r =
      (0 ≤ r ∧ ∀ u v : X, |k u u - 2 * k u v + k v v| ≤ r ^ 2 * dist u v ^ 2) := by
  rfl

/-- Characterization of `RKHS.IsLipschitzKernel`. -/
theorem isLipschitzKernel_iff {X : Type*} [PseudoMetricSpace X] (k : X → X → ℝ) (r : ℝ) :
    IsLipschitzKernel k r ↔
      0 ≤ r ∧ ∀ u v : X, |k u u - 2 * k u v + k v v| ≤ r ^ 2 * dist u v ^ 2 :=
  Iff.rfl

/-- The Lipschitz constant `r` of an `IsLipschitzKernel k r` kernel is nonnegative. -/
theorem IsLipschitzKernel.nonneg {X : Type*} [PseudoMetricSpace X] {k : X → X → ℝ} {r : ℝ}
    (hr : IsLipschitzKernel k r) : 0 ≤ r :=
  hr.1

/-- Monotonicity of `IsLipschitzKernel` in the Lipschitz constant `r`. -/
theorem IsLipschitzKernel.mono {X : Type*} [PseudoMetricSpace X] {k : X → X → ℝ} {r r' : ℝ}
    (hrr' : r ≤ r') (hr : IsLipschitzKernel k r) : IsLipschitzKernel k r' := by
  refine ⟨hr.1.trans hrr', fun u v ↦ (hr.2 u v).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.1 hrr' 2) (sq_nonneg (dist u v))

/-- Pointwise distance bound `dist (f u) (f v) ≤ r * ‖f‖ * dist u v` for any `f : H` in a
separable (`IsScalarIdKernel`) vector-valued RKHS with an `r`-Lipschitz scalar kernel. -/
theorem IsLipschitzKernel.dist_le {X V H : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [Nontrivial V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X V]
    {k : X → X → ℝ} {r : ℝ} (hk : IsScalarIdKernel H k) (hr : IsLipschitzKernel k r)
    (f : H) : ∀ u v : X, dist (f u) (f v) ≤ r * ‖f‖ * dist u v := by
  intro u v
  have heval : f u - f v = (eval H u - eval H v) f := by
    simp only [sub_apply, eval_apply]
  have hop : ‖eval H u - eval H v‖ = ‖kerFun H u - kerFun H v‖ := by
    rw [← LinearIsometryEquiv.norm_map adjoint (eval H u - eval H v), map_sub,
      ← kerFun_eq_adjoint_eval, ← kerFun_eq_adjoint_eval]
  have hker_le : ‖kerFun H u - kerFun H v‖ ≤ r * dist u v := by
    rw [hk.norm_kerFun_sub u v]
    have hsq : k u u - 2 * k u v + k v v ≤ (r * dist u v) ^ 2 := by
      calc k u u - 2 * k u v + k v v
          ≤ |k u u - 2 * k u v + k v v| := le_abs_self _
        _ ≤ r ^ 2 * dist u v ^ 2 := hr.2 u v
        _ = (r * dist u v) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt hsq).trans_eq
      (Real.sqrt_sq (mul_nonneg hr.nonneg dist_nonneg))
  rw [dist_eq_norm, heval]
  calc ‖(eval H u - eval H v) f‖
      ≤ ‖eval H u - eval H v‖ * ‖f‖ := le_opNorm _ f
    _ = ‖kerFun H u - kerFun H v‖ * ‖f‖ := by rw [hop]
    _ ≤ (r * dist u v) * ‖f‖ := mul_le_mul_of_nonneg_right hker_le (norm_nonneg f)
    _ = r * ‖f‖ * dist u v := by ring

/-- Every element `f` of a separable (`IsScalarIdKernel`) vector-valued RKHS with an `r`-Lipschitz
scalar kernel is `(r * ‖f‖)`-Lipschitz continuous. -/
theorem IsLipschitzKernel.lipschitzWith {X V H : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [Nontrivial V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X V]
    {k : X → X → ℝ} {r : ℝ} (hk : IsScalarIdKernel H k) (hr : IsLipschitzKernel k r)
    (f : H) : LipschitzWith ⟨r * ‖f‖, mul_nonneg hr.nonneg (norm_nonneg f)⟩ f :=
  lipschitzWith_iff_dist_le_mul.mpr (hr.dist_le hk f)

/-- Scalar RKHS specialization of `IsLipschitzKernel.lipschitzWith`: when `V = ℝ` and
`∀ x y, kernel H x y 1 = k x y`, every `f : H` satisfies `|f u - f v| ≤ r * ‖f‖ * dist u v`. -/
theorem IsLipschitzKernel.lipschitzWith_scalar {X H : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {k : X → X → ℝ} {r : ℝ} (hk : ∀ x y : X, kernel H x y 1 = k x y)
    (hr : IsLipschitzKernel k r) (f : H) :
    ∀ u v : X, |f u - f v| ≤ r * ‖f‖ * dist u v := by
  have hk_id : IsScalarIdKernel H k := (isScalarIdKernel_iff H k).mpr fun x y ↦
    ContinuousLinearMap.ext_ring (by simp [hk x y])
  intro u v
  simpa only [Real.dist_eq] using hr.dist_le hk_id f u v

end LipschitzKernel

/-! ### Gaussian RBF kernel -/

section GaussianRBF

/-- The Gaussian radial basis function (RBF) kernel with bandwidth `σ : ℝ` on a seminormed
additive commutative group `E`: `gaussianRBF σ u v = Real.exp (- ‖u - v‖ ^ 2 / (2 * σ ^ 2))`.
At the degenerate value `σ = 0`, division by zero gives `0`, so `gaussianRBF 0` is the constant
kernel `1`. -/
def gaussianRBF {E : Type*} [SeminormedAddCommGroup E] (σ : ℝ) (u v : E) : ℝ :=
  Real.exp (- ‖u - v‖ ^ 2 / (2 * σ ^ 2))

/-- Definitional formula for `RKHS.gaussianRBF`. -/
theorem gaussianRBF_def {E : Type*} [SeminormedAddCommGroup E] (σ : ℝ) (u v : E) :
    gaussianRBF σ u v = Real.exp (- ‖u - v‖ ^ 2 / (2 * σ ^ 2)) := by
  rfl

/-- Diagonal evaluation of the Gaussian RBF kernel: `gaussianRBF σ u u = 1`. -/
@[simp]
theorem gaussianRBF_self {E : Type*} [SeminormedAddCommGroup E] (σ : ℝ) (u : E) :
    gaussianRBF σ u u = 1 := by
  simp [gaussianRBF]

/-- Joint continuity of `(u, v) ↦ gaussianRBF σ u v` on `E × E`. -/
@[fun_prop]
theorem continuous_gaussianRBF {E : Type*} [SeminormedAddCommGroup E] (σ : ℝ) :
    Continuous (fun p : E × E ↦ gaussianRBF σ p.1 p.2) := by
  unfold gaussianRBF
  fun_prop

/-- The Gaussian RBF kernel `gaussianRBF σ` is positive semidefinite on any real inner-product
space `E` (at the degenerate value `σ = 0`, `gaussianRBF 0` is the constant kernel `1`). -/
theorem posSemidef_gaussianRBF {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (σ : ℝ) : Matrix.PosSemidef (gaussianRBF (E := E) σ) := by
  by_cases hσ : σ = 0
  · subst hσ
    have h1 : gaussianRBF (E := E) 0 = fun _ _ : E ↦ (1 : ℝ) := by
      ext u v
      simp [gaussianRBF]
    rw [h1]
    exact TauCeti.posSemidef_const_one
  · let φ : E → ℝ := fun u ↦ Real.exp (- ‖u‖ ^ 2 / (2 * σ ^ 2))
    have hrank : Matrix.PosSemidef (fun u v : E ↦ φ u * φ v) := by
      simpa using TauCeti.posSemidef_rankOne φ
    have hexp : Matrix.PosSemidef (fun u v : E ↦ Real.exp ⟪σ⁻¹ • u, σ⁻¹ • v⟫_ℝ) :=
      (TauCeti.posSemidef_gram ℝ (fun u : E ↦ σ⁻¹ • u)).real_exp
    have hprod : Matrix.PosSemidef (fun u v : E ↦ (φ u * φ v) * Real.exp ⟪σ⁻¹ • u, σ⁻¹ • v⟫_ℝ) :=
      hrank.hadamard hexp
    have heq :
        (fun u v : E ↦ (φ u * φ v) * Real.exp ⟪σ⁻¹ • u, σ⁻¹ • v⟫_ℝ) = gaussianRBF (E := E) σ := by
      ext u v
      simp only [φ, gaussianRBF, ← Real.exp_add, real_inner_smul_left, real_inner_smul_right,
        norm_sub_sq_real]
      congr 1
      have h2σ : 2 * σ ^ 2 ≠ 0 := by positivity
      field_simp
      ring
    exact heq ▸ hprod

/-- For `σ ≠ 0`, the Gaussian RBF kernel `gaussianRBF σ` is `(1 / |σ|)`-Lipschitz. -/
theorem isLipschitzKernel_gaussianRBF {E : Type*} [SeminormedAddCommGroup E]
    {σ : ℝ} (hσ : σ ≠ 0) : IsLipschitzKernel (gaussianRBF (E := E) σ) (1 / |σ|) := by
  refine ⟨by positivity, fun u v ↦ ?_⟩
  let x : ℝ := ‖u - v‖ ^ 2 / (2 * σ ^ 2)
  have hx_nonneg : 0 ≤ x := by positivity
  have hexp_le_one : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx_nonneg)
  have h1_sub_le : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
  have hdiff : gaussianRBF σ u u - 2 * gaussianRBF σ u v + gaussianRBF σ v v =
      2 * (1 - Real.exp (-x)) := by
    rw [gaussianRBF_self, gaussianRBF_self, gaussianRBF_def, neg_div]
    change 1 - 2 * Real.exp (-x) + 1 = 2 * (1 - Real.exp (-x))
    ring
  rw [hdiff, abs_of_nonneg (by linarith)]
  calc 2 * (1 - Real.exp (-x))
      ≤ 2 * x := by linarith
    _ = (1 / |σ|) ^ 2 * dist u v ^ 2 := by
        rw [dist_eq_norm, div_pow, one_pow, sq_abs]
        dsimp [x]
        ring

/-- For `0 < |σ| ≤ 1`, the Gaussian RBF kernel `gaussianRBF σ` is `(1 / σ ^ 2)`-Lipschitz. -/
theorem isLipschitzKernel_gaussianRBF_sq {E : Type*} [SeminormedAddCommGroup E]
    {σ : ℝ} (hσ0 : 0 < |σ|) (hσ1 : |σ| ≤ 1) :
    IsLipschitzKernel (gaussianRBF (E := E) σ) (1 / σ ^ 2) := by
  have hle : 1 / |σ| ≤ 1 / σ ^ 2 := by
    refine one_div_le_one_div_of_le (sq_pos_iff.mpr (abs_pos.mp hσ0)) ?_
    rw [← sq_abs]
    nlinarith
  exact (isLipschitzKernel_gaussianRBF (E := E) (abs_pos.mp hσ0)).mono hle

end GaussianRBF

/-! ### Christmann--Steinwart Taylor power-series universal kernel theorem -/

section TaylorUniversal

/-- The Taylor inner-product power-series kernel `k(u, v) = ∑' n : ℕ, c n * ⟪u, v⟫_ℝ ^ n` on a
real inner-product space `E`. -/
def taylorInnerKernel {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ℕ → ℝ) (u v : E) : ℝ :=
  ∑' n : ℕ, c n * ⟪u, v⟫_ℝ ^ n

/-- Definitional formula for `RKHS.taylorInnerKernel`. -/
theorem taylorInnerKernel_def {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ℕ → ℝ) (u v : E) :
    taylorInnerKernel c u v = ∑' n : ℕ, c n * ⟪u, v⟫_ℝ ^ n := by
  rfl

/-- If `c n ≥ 0` for all `n` and `∑' n, c n * t ^ n` converges for every `t : ℝ`, then
`taylorInnerKernel c` is positive semidefinite on any real inner-product space `E`. -/
theorem posSemidef_taylorInnerKernel {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : ℕ → ℝ} (hc_nonneg : ∀ n, 0 ≤ c n) (hc_sum : ∀ t : ℝ, Summable (fun n ↦ c n * t ^ n)) :
    Matrix.PosSemidef (taylorInnerKernel (E := E) c) := by
  have heq : taylorInnerKernel (E := E) c =
      TauCeti.powerSeriesKernel c (fun u v : E ↦ ⟪u, v⟫_ℝ) := by
    ext u v
    simp only [taylorInnerKernel_def, TauCeti.powerSeriesKernel_def,
      RCLike.ofReal_real_eq_id, id_eq]
  rw [heq]
  exact TauCeti.posSemidef_powerSeriesKernel hc_nonneg (TauCeti.posSemidef_gram ℝ id)
    fun u v ↦ hc_sum ⟪u, v⟫_ℝ

private def finSuccProdEquiv (ι : Type*) (n : ℕ) : (Fin (n + 1) → ι) ≃ ι × (Fin n → ι) where
  toFun f := (f 0, fun r ↦ f r.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := funext fun r ↦ by
    cases r using Fin.cases with
    | zero => rfl
    | succ _ => rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

private lemma hasSum_prod_inner_pow {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) (x y : H) (n : ℕ) :
    HasSum (fun α : Fin n → ι ↦ ∏ r : Fin n, ⟪x, b (α r)⟫_ℝ * ⟪y, b (α r)⟫_ℝ)
      (⟪x, y⟫_ℝ ^ n) ∧
    Summable (fun α : Fin n → ι ↦ ‖∏ r : Fin n, ⟪x, b (α r)⟫_ℝ * ⟪y, b (α r)⟫_ℝ‖) := by
  induction n with
  | zero =>
    have h0 : HasSum (fun α : Fin 0 → ι ↦ ∏ r : Fin 0, ⟪x, b (α r)⟫_ℝ * ⟪y, b (α r)⟫_ℝ)
        (⟪x, y⟫_ℝ ^ 0) := by
      simp
    exact ⟨h0, h0.summable.norm⟩
  | succ n ih =>
    let F : ι → ℝ := fun i ↦ ⟪x, b i⟫_ℝ * ⟪y, b i⟫_ℝ
    let G : (Fin n → ι) → ℝ := fun α ↦ ∏ r : Fin n, F (α r)
    have hF_sum : HasSum F ⟪x, y⟫_ℝ := by
      simpa only [F, real_inner_comm (b _) y] using b.hasSum_inner_mul_inner x y
    have hF_norm : Summable (fun i ↦ ‖F i‖) := by
      have hx_sq : Summable (fun i ↦ ⟪x, b i⟫_ℝ ^ 2) := by
        simpa only [sq, real_inner_comm (b _) x] using b.summable_inner_mul_inner x x
      have hy_sq : Summable (fun i ↦ ⟪y, b i⟫_ℝ ^ 2) := by
        simpa only [sq, real_inner_comm (b _) y] using b.summable_inner_mul_inner y y
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
        ((hx_sq.add hy_sq).div_const 2)
      have hsq : 0 ≤ (|⟪x, b i⟫_ℝ| - |⟪y, b i⟫_ℝ|) ^ 2 := sq_nonneg _
      rw [Real.norm_eq_abs, abs_mul]
      linarith [sq_abs ⟪x, b i⟫_ℝ, sq_abs ⟪y, b i⟫_ℝ]
    have hprod_sum : Summable (fun p : ι × (Fin n → ι) ↦ F p.1 * G p.2) :=
      summable_mul_of_summable_norm hF_norm ih.2
    have hprod_norm : Summable (fun p : ι × (Fin n → ι) ↦ ‖F p.1 * G p.2‖) := by
      simpa only [norm_mul] using summable_mul_of_summable_norm hF_norm.norm ih.2.norm
    have hmul_sum : HasSum (fun p : ι × (Fin n → ι) ↦ F p.1 * G p.2) (⟪x, y⟫_ℝ ^ (n + 1)) := by
      rw [pow_succ']
      exact hF_sum.mul ih.1 hprod_sum
    have hcomp :
        (fun α : Fin (n + 1) → ι ↦ ∏ r : Fin (n + 1), F (α r)) =
          (fun p : ι × (Fin n → ι) ↦ F p.1 * G p.2) ∘ finSuccProdEquiv ι n := by
      ext α
      exact Fin.prod_univ_succ (fun r : Fin (n + 1) ↦ F (α r))
    have hcomp_norm :
        (fun α : Fin (n + 1) → ι ↦ ‖∏ r : Fin (n + 1), F (α r)‖) =
          (fun p : ι × (Fin n → ι) ↦ ‖F p.1 * G p.2‖) ∘ finSuccProdEquiv ι n :=
      funext fun α ↦ congrArg norm (congrFun hcomp α)
    refine ⟨?_, ?_⟩
    · rw [hcomp]
      exact (finSuccProdEquiv ι n).hasSum_iff.mpr hmul_sum
    · rw [hcomp_norm]
      exact (finSuccProdEquiv ι n).summable_iff.mpr hprod_norm

private lemma isUniversalKernel_taylorInnerKernel_of_basis {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) {X : Set H} (hX : IsCompact X) {c : ℕ → ℝ}
    (hc_pos : ∀ n, 0 < c n) (hc_sum : ∀ t : ℝ, Summable (fun n ↦ c n * t ^ n)) :
    TauCeti.IsUniversalKernel (fun u v : X ↦ taylorInnerKernel c (u : H) (v : H)) := by
  rw [TauCeti.isUniversalKernel_def, Submodule.dense_iff_topologicalClosure_eq_top]
  by_cases hne : IsEmpty X
  · have : Subsingleton C(X, ℝ) := DFunLike.coe_injective.subsingleton
    exact Submodule.eq_top_iff'.2 fun f ↦ Subsingleton.elim f 0 ▸ Submodule.zero_mem _
  rw [not_isEmpty_iff] at hne
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX
  let Idx := (n : ℕ) × (Fin n → ι)
  let E := lp (fun _ : Idx ↦ ℝ) 2
  let φ : Idx → H → ℝ := fun s x ↦ Real.sqrt (c s.1) * ∏ r : Fin s.1, ⟪x, b (s.2 r)⟫_ℝ
  have hmem (x : H) : Memℓp (fun s : Idx ↦ φ s x) 2 := by
    refine memℓp_gen ?_
    have hnorm_sq : (fun s : Idx ↦ ‖φ s x‖ ^ (2 : ℝ≥0∞).toReal) = fun s : Idx ↦ φ s x ^ 2 := by
      ext s
      simp
    rw [hnorm_sq, summable_sigma_of_nonneg (fun s ↦ sq_nonneg (φ s x))]
    have hslice (n : ℕ) :
        HasSum (fun α : Fin n → ι ↦ φ ⟨n, α⟩ x ^ 2) (c n * ⟪x, x⟫_ℝ ^ n) := by
      have heq : (fun α : Fin n → ι ↦ φ ⟨n, α⟩ x ^ 2) =
          fun α : Fin n → ι ↦ c n * ∏ r : Fin n, ⟪x, b (α r)⟫_ℝ * ⟪x, b (α r)⟫_ℝ := by
        ext α
        dsimp only [φ]
        rw [mul_pow, Real.sq_sqrt (hc_pos n).le, sq, ← Finset.prod_mul_distrib]
      rw [heq]
      exact (hasSum_prod_inner_pow b x x n).1.mul_left (c n)
    refine ⟨fun n ↦ (hslice n).summable, ?_⟩
    simpa only [(hslice _).tsum_eq] using hc_sum ⟪x, x⟫_ℝ
  let Φ : H → E := fun x ↦ ⟨fun s : Idx ↦ φ s x, hmem x⟩
  have hinner_Φ (x y : H) : ⟪Φ x, Φ y⟫_ℝ = taylorInnerKernel c x y := by
    have hsum_all : Summable (fun s : Idx ↦ φ s x * φ s y) := by
      simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
        lp.summable_inner (𝕜 := ℝ) (Φ x) (Φ y)
    have hslice (n : ℕ) :
        HasSum (fun α : Fin n → ι ↦ φ ⟨n, α⟩ x * φ ⟨n, α⟩ y) (c n * ⟪x, y⟫_ℝ ^ n) := by
      have heq : (fun α : Fin n → ι ↦ φ ⟨n, α⟩ x * φ ⟨n, α⟩ y) =
          fun α : Fin n → ι ↦ c n * ∏ r : Fin n, ⟪x, b (α r)⟫_ℝ * ⟪y, b (α r)⟫_ℝ := by
        ext α
        dsimp only [φ]
        rw [mul_mul_mul_comm, Real.mul_self_sqrt (hc_pos n).le, ← Finset.prod_mul_distrib]
      rw [heq]
      exact (hasSum_prod_inner_pow b x y n).1.mul_left (c n)
    have hsigma : HasSum (fun s : Idx ↦ φ s x * φ s y) (taylorInnerKernel c x y) :=
      HasSum.sigma_of_hasSum (hc_sum ⟪x, y⟫_ℝ).hasSum hslice hsum_all
    rw [lp.inner_eq_tsum]
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using hsigma.tsum_eq
  have hcont_Φ : Continuous Φ := by
    rw [continuous_iff_continuousAt]
    intro x₀
    let R' : ℝ := ‖x₀‖ + 1
    let U := Metric.ball (0 : H) R'
    let KU : U → U → ℝ := fun a b ↦ ⟪(a : H), (b : H)⟫_ℝ
    have hKU_cont : Continuous (Function.uncurry KU) := by
      change Continuous (fun p : U × U ↦ ⟪(p.1 : H), (p.2 : H)⟫_ℝ)
      fun_prop
    have hKU_psd : Matrix.PosSemidef KU := TauCeti.posSemidef_gram ℝ Subtype.val
    have hKU_diag (z : U) : RCLike.re (KU z z) ≤ R' ^ 2 := by
      simp only [RCLike.re_to_real, KU, real_inner_self_eq_norm_sq]
      have hz : ‖(z : H)‖ < R' := by
        have hmem_ball : (z : H) ∈ Metric.ball (0 : H) R' := z.2
        simpa only [Metric.mem_ball, dist_zero_right] using hmem_ball
      exact pow_le_pow_left₀ (norm_nonneg _) hz.le 2
    have hPS := (TauCeti.continuous_and_posSemidef_powerSeriesKernel
      (fun n ↦ (hc_pos n).le) hKU_cont hKU_psd hKU_diag (hc_sum (R' ^ 2))).1
    have hx₀_mem : x₀ ∈ U := by
      simp [U, R']
    let x₀U : U := ⟨x₀, hx₀_mem⟩
    have hsq_contU : Continuous (fun z : U ↦
        taylorInnerKernel c (z : H) (z : H) - 2 * taylorInnerKernel c (z : H) x₀ +
          taylorInnerKernel c x₀ x₀) := by
      have hdiag_cont : Continuous (fun z : U ↦ TauCeti.powerSeriesKernel c KU z z) :=
        hPS.comp (continuous_id.prodMk continuous_id)
      have hcross_cont : Continuous (fun z : U ↦ TauCeti.powerSeriesKernel c KU z x₀U) :=
        hPS.comp (continuous_id.prodMk continuous_const)
      have heq_sub :
          (fun z : U ↦ taylorInnerKernel c (z : H) (z : H) -
            2 * taylorInnerKernel c (z : H) x₀ + taylorInnerKernel c x₀ x₀) =
          fun z : U ↦ TauCeti.powerSeriesKernel c KU z z -
            2 * TauCeti.powerSeriesKernel c KU z x₀U +
            TauCeti.powerSeriesKernel c KU x₀U x₀U := by
        ext z
        simp only [taylorInnerKernel_def, TauCeti.powerSeriesKernel_def, KU, x₀U,
          RCLike.ofReal_real_eq_id, id_eq]
      rw [heq_sub]
      exact (hdiag_cont.sub (hcross_cont.const_mul 2)).add continuous_const
    have hsq_contOn : ContinuousOn
        (fun z : H ↦ taylorInnerKernel c z z - 2 * taylorInnerKernel c z x₀ +
          taylorInnerKernel c x₀ x₀) U :=
      continuousOn_iff_continuous_domRestrict.mpr hsq_contU
    have hsq_at : ContinuousAt (fun z : H ↦ ‖Φ z - Φ x₀‖ ^ 2) x₀ := by
      have heq_fn : (fun z : H ↦ ‖Φ z - Φ x₀‖ ^ 2) =
          fun z : H ↦ taylorInnerKernel c z z - 2 * taylorInnerKernel c z x₀ +
            taylorInnerKernel c x₀ x₀ := by
        ext z
        rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          hinner_Φ z z, hinner_Φ z x₀, hinner_Φ x₀ x₀]
      rw [heq_fn]
      exact hsq_contOn.continuousAt (Metric.isOpen_ball.mem_nhds hx₀_mem)
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have htend := (ContinuousAt.sqrt hsq_at).tendsto
    simpa only [Real.sqrt_sq (norm_nonneg _), sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Real.sqrt_zero] using htend
  obtain ⟨R₀, hR₀⟩ := hX.isBounded.subset_closedBall (0 : H)
  let R : ℝ := max R₀ 0
  let M : ℝ := Real.sqrt (∑' n : ℕ, c n * (R ^ 2) ^ n)
  have hM_nonneg : 0 ≤ M := Real.sqrt_nonneg _
  have hΦ_bound (x : X) : ‖Φ (x : H)‖ ≤ M := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← real_inner_self_eq_norm_sq, hinner_Φ (x : H) (x : H), taylorInnerKernel_def]
    have hxR : ‖(x : H)‖ ≤ R := by
      have hm : dist (x : H) 0 ≤ R₀ := Metric.mem_closedBall.mp (hR₀ x.2)
      rw [dist_zero_right] at hm
      exact hm.trans (le_max_left R₀ 0)
    have hinner_le : ⟪(x : H), (x : H)⟫_ℝ ≤ R ^ 2 := by
      rw [real_inner_self_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hxR 2
    refine Summable.tsum_le_tsum (fun n ↦ ?_) (hc_sum ⟪(x : H), (x : H)⟫_ℝ) (hc_sum (R ^ 2))
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (real_inner_self_nonneg) hinner_le n) (hc_pos n).le
  let T₀ : E →ₗ[ℝ] C(X, ℝ) :=
    { toFun := fun v ↦
        ⟨fun x : X ↦ ⟪v, Φ (x : H)⟫_ℝ,
          (innerSL ℝ v).continuous.comp (hcont_Φ.comp continuous_subtype_val)⟩
      map_add' := fun v₁ v₂ ↦ ContinuousMap.ext fun x ↦ inner_add_left v₁ v₂ (Φ (x : H))
      map_smul' := fun r v ↦ ContinuousMap.ext fun x ↦ real_inner_smul_left v (Φ (x : H)) r }
  let T : E →L[ℝ] C(X, ℝ) := LinearMap.mkContinuous T₀ M fun v ↦ by
    rw [ContinuousMap.norm_le _ (mul_nonneg hM_nonneg (norm_nonneg v))]
    intro x
    change |⟪v, Φ (x : H)⟫_ℝ| ≤ M * ‖v‖
    calc |⟪v, Φ (x : H)⟫_ℝ|
        ≤ ‖v‖ * ‖Φ (x : H)‖ := by
          simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm v (Φ (x : H))
      _ ≤ ‖v‖ * M := mul_le_mul_of_nonneg_left (hΦ_bound x) (norm_nonneg v)
      _ = M * ‖v‖ := mul_comm _ _
  let S : Submodule ℝ C(X, ℝ) :=
    Submodule.span ℝ {f : C(X, ℝ) | ∃ u : X, ⇑f = fun v : X ↦ taylorInnerKernel c (u : H) (v : H)}
  let M_sub : Submodule ℝ E :=
    (Submodule.span ℝ (Set.range (fun u : X ↦ Φ (u : H)))).topologicalClosure
  have hM_sub_map : ∀ w ∈ M_sub, T w ∈ S.topologicalClosure := by
    have hle : M_sub ≤ S.topologicalClosure.comap T.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ ?_
        (S.isClosed_topologicalClosure.preimage T.continuous)
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨u, rfl⟩
      refine Submodule.le_topologicalClosure S (Submodule.subset_span ⟨u, ?_⟩)
      ext v
      exact hinner_Φ (u : H) (v : H)
    exact fun w hw ↦ hle hw
  have hM_sub_orth : ∀ w ∈ M_subᗮ, T w = 0 := by
    intro w hw
    ext u
    have hu : Φ (u : H) ∈ M_sub :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, rfl⟩)
    exact (Submodule.mem_orthogonal' M_sub w).mp hw (Φ (u : H)) hu
  have hT_range : ∀ v : E, T v ∈ S.topologicalClosure := by
    intro v
    have : CompleteSpace M_sub := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    have hv : v = (M_sub.starProjection v : E) + (M_subᗮ.starProjection v : E) :=
      (M_sub.starProjection_add_starProjection_orthogonal v).symm
    have hmem_orth : (M_subᗮ.starProjection v : E) ∈ M_subᗮ := Submodule.coe_mem _
    have hmem_sub : (M_sub.starProjection v : E) ∈ M_sub := Submodule.coe_mem _
    rw [hv, map_add, hM_sub_orth _ hmem_orth, add_zero]
    exact hM_sub_map _ hmem_sub
  have hmonom_mem (n : ℕ) (α : Fin n → ι) :
      (⟨fun x : X ↦ ∏ r : Fin n, ⟪(x : H), b (α r)⟫_ℝ, by fun_prop⟩ : C(X, ℝ)) ∈
        S.topologicalClosure := by
    classical
    let s : Idx := ⟨n, α⟩
    have hsingle := hT_range (lp.single 2 s 1)
    have hscaled := S.topologicalClosure.smul_mem (Real.sqrt (c n))⁻¹ hsingle
    have heq_fn :
        (⟨fun x : X ↦ ∏ r : Fin n, ⟪(x : H), b (α r)⟫_ℝ, by fun_prop⟩ : C(X, ℝ)) =
          (Real.sqrt (c n))⁻¹ • T (lp.single 2 s 1) := by
      ext x
      change (∏ r : Fin n, ⟪(x : H), b (α r)⟫_ℝ) =
        (Real.sqrt (c n))⁻¹ * ⟪lp.single 2 s (1 : ℝ), Φ (x : H)⟫_ℝ
      rw [lp.inner_single_left s (1 : ℝ) (Φ (x : H))]
      simp only [RCLike.inner_apply, conj_trivial, mul_one, Φ, φ, s]
      have hsqrt_ne : Real.sqrt (c n) ≠ 0 := (Real.sqrt_pos.mpr (hc_pos n)).ne'
      rw [inv_mul_cancel_left₀ hsqrt_ne]
    rwa [heq_fn]
  let coordMap : ι → C(X, ℝ) := fun i ↦ ⟨fun x : X ↦ ⟪(x : H), b i⟫_ℝ, by fun_prop⟩
  let A : Subalgebra ℝ C(X, ℝ) := Algebra.adjoin ℝ (Set.range coordMap)
  have hA_sub : (A : Set C(X, ℝ)) ⊆ S.topologicalClosure := by
    change (A.toSubmodule : Set C(X, ℝ)) ⊆ S.topologicalClosure
    rw [Algebra.adjoin_eq_span]
    refine Submodule.span_le.mpr ?_
    intro f hf
    induction hf using Submonoid.closure_induction with
    | one =>
      have h1 : (1 : C(X, ℝ)) =
          ⟨fun x : X ↦ ∏ r : Fin 0, ⟪(x : H), b (Fin.elim0 r)⟫_ℝ, by fun_prop⟩ :=
        ContinuousMap.ext fun _ ↦ by simp
      rw [h1]
      exact hmonom_mem 0 Fin.elim0
    | mem g hg =>
      rcases hg with ⟨i, rfl⟩
      have hi : coordMap i =
          ⟨fun x : X ↦ ∏ r : Fin 1, ⟪(x : H), b i⟫_ℝ, by fun_prop⟩ :=
        ContinuousMap.ext fun _ ↦ by simp [coordMap]
      rw [hi]
      exact hmonom_mem 1 (fun _ ↦ i)
    | mul f₁ f₂ _ _ _ _ =>
      have hmul_monom : ∀ g ∈ Submonoid.closure (Set.range coordMap),
          ∃ (n : ℕ) (α : Fin n → ι),
            g = ⟨fun x : X ↦ ∏ r : Fin n, ⟪(x : H), b (α r)⟫_ℝ, by fun_prop⟩ := by
        intro g hg
        induction hg using Submonoid.closure_induction with
        | one => exact ⟨0, Fin.elim0, ContinuousMap.ext fun _ ↦ by simp⟩
        | mem h hh =>
          rcases hh with ⟨i, rfl⟩
          exact ⟨1, fun _ ↦ i, ContinuousMap.ext fun _ ↦ by simp [coordMap]⟩
        | mul g₁ g₂ _ _ ig₁ ig₂ =>
          rcases ig₁ with ⟨n₁, α₁, rfl⟩
          rcases ig₂ with ⟨n₂, α₂, rfl⟩
          refine ⟨n₁ + n₂, Fin.append α₁ α₂, ContinuousMap.ext fun x ↦ ?_⟩
          simp only [ContinuousMap.mul_apply, ContinuousMap.coe_mk]
          rw [Fin.prod_univ_add]
          congr 1 <;> refine Finset.prod_congr rfl fun r _ ↦ ?_
          · simp [Fin.append_left]
          · simp [Fin.append_right]
      rcases hmul_monom f₁ ‹_› with ⟨n₁, α₁, rfl⟩
      rcases hmul_monom f₂ ‹_› with ⟨n₂, α₂, rfl⟩
      have hprod_eq :
          (⟨fun x : X ↦ ∏ r : Fin n₁, ⟪(x : H), b (α₁ r)⟫_ℝ, by fun_prop⟩ : C(X, ℝ)) *
            ⟨fun x : X ↦ ∏ r : Fin n₂, ⟪(x : H), b (α₂ r)⟫_ℝ, by fun_prop⟩ =
          ⟨fun x : X ↦ ∏ r : Fin (n₁ + n₂), ⟪(x : H), b (Fin.append α₁ α₂ r)⟫_ℝ, by fun_prop⟩ := by
        ext x
        simp only [ContinuousMap.mul_apply, ContinuousMap.coe_mk]
        rw [Fin.prod_univ_add]
        congr 1 <;> refine Finset.prod_congr rfl fun r _ ↦ ?_
        · simp [Fin.append_left]
        · simp [Fin.append_right]
      rw [hprod_eq]
      exact hmonom_mem (n₁ + n₂) (Fin.append α₁ α₂)
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hxyH : (x : H) ≠ (y : H) := Subtype.coe_injective.ne hxy
    have hrepr : b.repr (x : H) ≠ b.repr (y : H) := b.repr.injective.ne hxyH
    have hex_i : ∃ i : ι, b.repr (x : H) i ≠ b.repr (y : H) i := by
      by_contra! hall
      exact hrepr (lp.ext (funext hall))
    rcases hex_i with ⟨i, hi⟩
    have hmem_A : coordMap i ∈ A := Algebra.subset_adjoin (Set.mem_range_self i)
    exact ⟨coordMap i, ⟨coordMap i, hmem_A, rfl⟩, by
      simpa only [coordMap, ContinuousMap.coe_mk, b.repr_apply_apply,
        real_inner_comm (b i)] using hi⟩
  have hA_top : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hclosure_sub : closure (A : Set C(X, ℝ)) ⊆ S.topologicalClosure :=
    closure_minimal hA_sub S.isClosed_topologicalClosure
  rw [eq_top_iff]
  intro f _
  have hfA : f ∈ (A.topologicalClosure : Set C(X, ℝ)) := hA_top ▸ Set.mem_univ f
  exact hclosure_sub hfA

/-- **Christmann--Steinwart Taylor power-series universal kernel theorem**: if `c : ℕ → ℝ` has
strictly positive coefficients (`∀ n, 0 < c n`) and `∑' n, c n * t ^ n` converges for every
`t : ℝ`, then `(u, v) ↦ taylorInnerKernel c u v` is a universal kernel on every compact subset
`X ⊆ H` of any real Hilbert space `H`. -/
theorem isUniversalKernel_taylorInnerKernel {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : Set H} (hX : IsCompact X) {c : ℕ → ℝ}
    (hc_pos : ∀ n, 0 < c n) (hc_sum : ∀ t : ℝ, Summable (fun n ↦ c n * t ^ n)) :
    TauCeti.IsUniversalKernel (fun u v : X ↦ taylorInnerKernel c (u : H) (v : H)) := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℝ H
  exact isUniversalKernel_taylorInnerKernel_of_basis b hX hc_pos hc_sum

/-- **Gaussian RBF universality theorem**: for any nonzero bandwidth `σ ≠ 0` and any compact
subset `X ⊆ H` of a real Hilbert space `H`, the Gaussian RBF kernel `gaussianRBF σ` is universal
on `X`. -/
theorem isUniversalKernel_gaussianRBF {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : Set H} (hX : IsCompact X) {σ : ℝ} (hσ : σ ≠ 0) :
    TauCeti.IsUniversalKernel (fun u v : X ↦ gaussianRBF σ (u : H) (v : H)) := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX
  let c : ℕ → ℝ := fun n ↦ (Nat.factorial n : ℝ)⁻¹ * (σ ^ 2)⁻¹ ^ n
  have hc_pos : ∀ n, 0 < c n := fun n ↦ by positivity
  have hc_sum : ∀ t : ℝ, Summable (fun n ↦ c n * t ^ n) := fun t ↦ by
    have heq :
        (fun n : ℕ ↦ c n * t ^ n) = fun n : ℕ ↦ ((σ ^ 2)⁻¹ * t) ^ n / (Nat.factorial n : ℝ) := by
      ext n
      dsimp [c]
      rw [mul_pow, div_eq_inv_mul]
      ring
    rw [heq]
    exact Real.summable_pow_div_factorial ((σ ^ 2)⁻¹ * t)
  have hT_univ : TauCeti.IsUniversalKernel (fun u v : X ↦ taylorInnerKernel c (u : H) (v : H)) :=
    isUniversalKernel_taylorInnerKernel hX hc_pos hc_sum
  have hT_eq (u v : H) : taylorInnerKernel c u v = Real.exp (⟪u, v⟫_ℝ / σ ^ 2) := by
    rw [taylorInnerKernel_def, Real.exp_eq_exp_ℝ]
    have hseries := NormedSpace.expSeries_div_hasSum_exp (⟪u, v⟫_ℝ / σ ^ 2)
    have heq : (fun n : ℕ ↦ (⟪u, v⟫_ℝ / σ ^ 2) ^ n / (Nat.factorial n : ℝ)) =
        fun n : ℕ ↦ c n * ⟪u, v⟫_ℝ ^ n := by
      ext n
      dsimp [c]
      rw [div_pow, div_eq_mul_inv]
      ring
    rw [heq] at hseries
    exact hseries.tsum_eq
  let ψ : X → ℝ := fun u ↦ Real.exp (- ‖(u : H)‖ ^ 2 / (2 * σ ^ 2))
  have hψ_pos (u : X) : 0 < ψ u := Real.exp_pos _
  have hψ_cont : Continuous ψ := by fun_prop
  have hgauss_eq (u v : X) :
      gaussianRBF σ (u : H) (v : H) = ψ u * taylorInnerKernel c (u : H) (v : H) * ψ v := by
    rw [hT_eq (u : H) (v : H)]
    simp only [ψ, gaussianRBF, ← Real.exp_add, norm_sub_sq_real]
    congr 1
    have h2σ : 2 * σ ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [TauCeti.isUniversalKernel_def] at hT_univ ⊢
  let S_T : Submodule ℝ C(X, ℝ) :=
    Submodule.span ℝ {f : C(X, ℝ) | ∃ u : X, ⇑f = fun v : X ↦ taylorInnerKernel c (u : H) (v : H)}
  let S_G : Submodule ℝ C(X, ℝ) :=
    Submodule.span ℝ {f : C(X, ℝ) | ∃ u : X, ⇑f = fun v : X ↦ gaussianRBF σ (u : H) (v : H)}
  let ψMap : C(X, ℝ) := ⟨ψ, hψ_cont⟩
  let ψInvMap : C(X, ℝ) := ⟨fun x ↦ (ψ x)⁻¹, hψ_cont.inv₀ fun x ↦ (hψ_pos x).ne'⟩
  let M_ψ : C(X, ℝ) → C(X, ℝ) := fun f ↦ ψMap * f
  have hM_cont : Continuous M_ψ := continuous_const.mul continuous_id
  have hM_surj : Function.Surjective M_ψ := fun g ↦
    ⟨ψInvMap * g, ContinuousMap.ext fun x ↦ mul_inv_cancel_left₀ (hψ_pos x).ne' (g x)⟩
  have hM_image : M_ψ '' (S_T : Set C(X, ℝ)) ⊆ (S_G : Set C(X, ℝ)) := by
    rintro _ ⟨f, hf, rfl⟩
    induction hf using Submodule.span_induction with
    | mem g hg =>
      rcases hg with ⟨u, hu⟩
      have hsec_cont : Continuous (fun v : X ↦ gaussianRBF σ (u : H) (v : H)) :=
        (continuous_gaussianRBF σ).comp (continuous_const.prodMk continuous_subtype_val)
      let g' : C(X, ℝ) := ⟨fun v : X ↦ gaussianRBF σ (u : H) (v : H), hsec_cont⟩
      have hg' : g' ∈ S_G := Submodule.subset_span ⟨u, rfl⟩
      have heq : M_ψ g = (ψ u)⁻¹ • g' := by
        ext v
        simp only [M_ψ, ContinuousMap.mul_apply, ψMap, ContinuousMap.coe_mk,
          ContinuousMap.smul_apply, smul_eq_mul, g', congrFun hu v, hgauss_eq u v]
        rw [mul_assoc (ψ u), inv_mul_cancel_left₀ (hψ_pos u).ne', mul_comm]
      rw [heq]
      exact S_G.smul_mem (ψ u)⁻¹ hg'
    | zero =>
      have h0 : M_ψ 0 = 0 := ContinuousMap.ext fun x ↦ mul_zero (ψ x)
      rw [h0]
      exact S_G.zero_mem
    | add f₁ f₂ _ _ ih₁ ih₂ =>
      have hadd : M_ψ (f₁ + f₂) = M_ψ f₁ + M_ψ f₂ :=
        ContinuousMap.ext fun x ↦ mul_add (ψ x) (f₁ x) (f₂ x)
      rw [hadd]
      exact S_G.add_mem ih₁ ih₂
    | smul r f₁ _ ih₁ =>
      have hsmul : M_ψ (r • f₁) = r • M_ψ f₁ :=
        ContinuousMap.ext fun x ↦ by simp [M_ψ, ψMap]
      rw [hsmul]
      exact S_G.smul_mem r ih₁
  refine Dense.mono hM_image ?_
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨y, hyU⟩ := hUne
  obtain ⟨x, rfl⟩ := hM_surj y
  obtain ⟨f, hfU, hfST⟩ :=
    Dense.inter_open_nonempty hT_univ (M_ψ ⁻¹' U) (hU.preimage hM_cont) ⟨x, hyU⟩
  exact ⟨M_ψ f, hfU, ⟨f, hfST, rfl⟩⟩

end TaylorUniversal

/-! ### Vector-valued scalar-times-identity universal kernels -/

section VectorUniversal

/-- If `k : X → X → ℝ` is universal on a compact space `X`, and `V` is a
finite-dimensional real normed space, then the vector-valued kernel sections `x ↦ k u x • α`
span a dense subspace of `C(X, V)`. -/
theorem dense_span_scalarId_continuousMap {X V : Type*}
    [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {k : X → X → ℝ}
    (hk_univ : TauCeti.IsUniversalKernel k) :
    Dense (Submodule.span ℝ {h : C(X, V) | ∃ (u : X) (α : V), ⇑h = fun x ↦ k u x • α} :
      Set C(X, V)) := by
  rw [TauCeti.isUniversalKernel_def] at hk_univ
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  let S : Submodule ℝ C(X, V) :=
    Submodule.span ℝ {h : C(X, V) | ∃ (u : X) (α : V), ⇑h = fun x ↦ k u x • α}
  let S₀ : Submodule ℝ C(X, ℝ) :=
    Submodule.span ℝ {f : C(X, ℝ) | ∃ u : X, ⇑f = k u}
  have hS₀_top : S₀.topologicalClosure = ⊤ :=
    Submodule.dense_iff_topologicalClosure_eq_top.mp hk_univ
  have hsmul_mem (f : C(X, ℝ)) (α : V) :
      ContinuousLinearMap.compLeftContinuous ℝ X ((ContinuousLinearMap.id ℝ ℝ).smulRight α) f ∈
        S.topologicalClosure := by
    let Φ : C(X, ℝ) →L[ℝ] C(X, V) :=
      ContinuousLinearMap.compLeftContinuous ℝ X ((ContinuousLinearMap.id ℝ ℝ).smulRight α)
    have hle : S₀.topologicalClosure ≤ S.topologicalClosure.comap Φ.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ ?_
        (S.isClosed_topologicalClosure.preimage Φ.continuous)
      refine Submodule.span_le.mpr ?_
      rintro g ⟨u, hu⟩
      refine Submodule.le_topologicalClosure S (Submodule.subset_span ⟨u, α, ?_⟩)
      ext x
      simp [Φ, hu]
    exact hle (hS₀_top ▸ Submodule.mem_top)
  let b := Module.finBasis ℝ V
  intro g _
  have hg_eq : g = ∑ i, ContinuousLinearMap.compLeftContinuous ℝ X
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (b i))
      ⟨fun x : X ↦ b.coord i (g x),
        (LinearMap.continuous_of_finiteDimensional (b.coord i)).comp g.continuous⟩ := by
    ext x
    simp only [ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.compLeftContinuous_apply]
    exact (b.sum_repr (g x)).symm
  rw [hg_eq]
  exact S.topologicalClosure.sum_mem fun i _ ↦ hsmul_mem _ (b i)

/-- Continuity of the operator-valued kernel `(p₁, p₂) ↦ kernel H p₁ p₂` for a separable
(`IsScalarIdKernel`) kernel with jointly continuous scalar kernel `k`. -/
theorem IsScalarIdKernel.continuous_kernel {X V H : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X V]
    {k : X → X → ℝ} (hk : IsScalarIdKernel H k)
    (hk_cont : Continuous (fun p : X × X ↦ k p.1 p.2)) :
    Continuous (fun p : X × X ↦ kernel H p.1 p.2) := by
  have heq : (fun p : X × X ↦ kernel H p.1 p.2) =
      fun p : X × X ↦ k p.1 p.2 • ContinuousLinearMap.id ℝ V := by
    ext p v
    rw [(isScalarIdKernel_iff H k).mp hk p.1 p.2]
  rw [heq]
  exact hk_cont.smul continuous_const

/-- Continuous linear embedding `toContinuousMap H hk : H →L[𝕜] C(X, V)` of a reproducing kernel
Hilbert space `H` with jointly continuous kernel into `C(X, V)` over a compact space `X`. -/
def toContinuousMap {𝕜 X V : Type*} [RCLike 𝕜] [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [RKHS 𝕜 H X V] (hk : Continuous (fun p : X × X ↦ kernel H p.1 p.2)) :
    H →L[𝕜] C(X, V) := by
  by_cases hne : IsEmpty X
  · refine LinearMap.mkContinuous
      { toFun := fun f ↦ ⟨f, continuous_of_continuous_kernel hk f⟩
        map_add' := fun f g ↦ ContinuousMap.ext fun _ ↦ by simp
        map_smul' := fun c f ↦ ContinuousMap.ext fun _ ↦ by simp } 0 fun f ↦ ?_
    rw [zero_mul, ContinuousMap.norm_le _ le_rfl]
    intro x
    exact isEmptyElim x
  · rw [not_isEmpty_iff] at hne
    have hker_cont : Continuous (kerFun H) := (continuous_kernel_iff_continuous_kerFun H).mp hk
    have hex := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (continuous_norm.comp hker_cont).continuousOn
    let x₀ : X := Classical.choose hex
    have hx₀ : ∀ x ∈ Set.univ, ‖kerFun H x‖ ≤ ‖kerFun H x₀‖ :=
      (Classical.choose_spec hex).2
    refine LinearMap.mkContinuous
      { toFun := fun f ↦ ⟨f, continuous_of_continuous_kernel hk f⟩
        map_add' := fun f g ↦ ContinuousMap.ext fun _ ↦ by simp
        map_smul' := fun c f ↦ ContinuousMap.ext fun _ ↦ by simp } ‖kerFun H x₀‖ fun f ↦ ?_
    rw [ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    intro x
    calc ‖f x‖
        ≤ ‖f‖ * √‖kernel H x x‖ := RKHS.norm_apply_le f x
      _ = ‖f‖ * ‖kerFun H x‖ := by rw [norm_kerFun_eq_sqrt_norm_kernel]
      _ ≤ ‖f‖ * ‖kerFun H x₀‖ :=
          mul_le_mul_of_nonneg_left (hx₀ x (Set.mem_univ x)) (norm_nonneg f)
      _ = ‖kerFun H x₀‖ * ‖f‖ := mul_comm _ _

/-- Definitional formula for `RKHS.toContinuousMap`. -/
theorem toContinuousMap_def {𝕜 X V : Type*} [RCLike 𝕜] [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [RKHS 𝕜 H X V] (hk : Continuous (fun p : X × X ↦ kernel H p.1 p.2)) (f : H) :
    (toContinuousMap H hk f : X → V) = f := by
  by_cases hne : IsEmpty X
  · ext x
    exact isEmptyElim x
  · simp [toContinuousMap, hne]

/-- Pointwise evaluation of `RKHS.toContinuousMap`. -/
@[simp, grind =]
theorem toContinuousMap_apply {𝕜 X V : Type*} [RCLike 𝕜] [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [RKHS 𝕜 H X V] (hk : Continuous (fun p : X × X ↦ kernel H p.1 p.2)) (f : H) (x : X) :
    toContinuousMap H hk f x = f x :=
  congrFun (toContinuousMap_def H hk f) x

/-- **Vector-valued universal RKHS density**: if `H` is a separable (`IsScalarIdKernel`)
vector-valued RKHS on a compact space `X` into a finite-dimensional real Hilbert space `V` whose
scalar kernel `k` is jointly continuous and universal, then `toContinuousMap H _ : H →L[ℝ] C(X, V)`
has dense range. -/
theorem denseRange_toContinuousMap_of_isScalarIdKernel {X V H : Type*}
    [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X V]
    {k : X → X → ℝ} (hk : IsScalarIdKernel H k)
    (hk_cont : Continuous (fun p : X × X ↦ k p.1 p.2))
    (hk_univ : TauCeti.IsUniversalKernel k) :
    DenseRange (toContinuousMap H (hk.continuous_kernel hk_cont)) := by
  let T := toContinuousMap H (hk.continuous_kernel hk_cont)
  let S : Submodule ℝ C(X, V) :=
    Submodule.span ℝ {h : C(X, V) | ∃ (u : X) (α : V), ⇑h = fun x ↦ k u x • α}
  have hle : S ≤ LinearMap.range T.toLinearMap := by
    rw [Submodule.span_le]
    rintro h ⟨u, α, hh⟩
    refine ⟨kerFun H u α, ContinuousMap.ext fun x ↦ ?_⟩
    change toContinuousMap H (hk.continuous_kernel hk_cont) (kerFun H u α) x = h x
    rw [toContinuousMap_apply, kerFun_apply, (isScalarIdKernel_iff H k).mp hk x u,
      smul_apply, id_apply, hh]
    by_cases hV : Nontrivial V
    · rw [hk.symm x u]
    · rw [not_nontrivial_iff_subsingleton] at hV
      exact Subsingleton.elim _ _
  exact (dense_span_scalarId_continuousMap hk_univ).mono hle

end VectorUniversal

/-! ### Unnormalized squared-norm kernel ridge regression and matrix representer theorem -/

section RidgeRegression

/-- Unnormalized squared-norm kernel ridge regression objective:
`R_{u, y, γ}(f) = ∑ i, ‖f (u i) - y i‖ ^ 2 + γ * ‖f‖ ^ 2`. -/
def ridgeObjective {X V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X V]
    {l : ℕ} (u : Fin (l + 1) → X) (y : Fin (l + 1) → V) (γ : ℝ) (f : H) : ℝ :=
  (∑ i : Fin (l + 1), ‖f (u i) - y i‖ ^ 2) + γ * ‖f‖ ^ 2

/-- Definitional formula for `RKHS.ridgeObjective`. -/
theorem ridgeObjective_def {X V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X V]
    {l : ℕ} (u : Fin (l + 1) → X) (y : Fin (l + 1) → V) (γ : ℝ) (f : H) :
    ridgeObjective H u y γ f = (∑ i : Fin (l + 1), ‖f (u i) - y i‖ ^ 2) + γ * ‖f‖ ^ 2 := by
  rfl

private lemma ridgeObjective_eq_mul_krrObjective {X V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X V]
    {l : ℕ} (u : Fin (l + 1) → X) (y : Fin (l + 1) → V) (γ : ℝ) (f : H) :
    ridgeObjective H u y γ f = (l + 1 : ℝ) * krrObjective H u y (γ / (l + 1 : ℝ)) f := by
  have hN : (l + 1 : ℝ) ≠ 0 := (Nat.cast_add_one_pos l).ne'
  rw [ridgeObjective_def, krrObjective_def]
  push_cast
  field_simp [hN]

/-- Unique global minimizer `ridgeMinimizer H u y hγ : H` of the unnormalized squared-norm kernel
ridge regression objective `ridgeObjective H u y γ` for `γ > 0`. -/
def ridgeMinimizer {X V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X V] {l : ℕ} (u : Fin (l + 1) → X) (y : Fin (l + 1) → V)
    {γ : ℝ} (hγ : 0 < γ) : H :=
  krrEstimator H u y (div_pos hγ (Nat.cast_add_one_pos l))

/-- Definitional formula for `RKHS.ridgeMinimizer`. -/
theorem ridgeMinimizer_def {X V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X V] {l : ℕ} (u : Fin (l + 1) → X) (y : Fin (l + 1) → V)
    {γ : ℝ} (hγ : 0 < γ) :
    ridgeMinimizer H u y hγ = krrEstimator H u y (div_pos hγ (Nat.cast_add_one_pos l)) := by
  rfl

/-- Global `IsLeast` optimality of `ridgeMinimizer H u y hγ` for `ridgeObjective H u y γ`. -/
theorem isLeast_ridgeObjective {X V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X V] {l : ℕ} (u : Fin (l + 1) → X) (y : Fin (l + 1) → V)
    {γ : ℝ} (hγ : 0 < γ) :
    IsLeast (Set.range (ridgeObjective H u y γ))
      (ridgeObjective H u y γ (ridgeMinimizer H u y hγ)) := by
  have hleast := isLeast_krrObjective H u y (div_pos hγ (Nat.cast_add_one_pos l))
  refine ⟨⟨ridgeMinimizer H u y hγ, rfl⟩, ?_⟩
  rintro _ ⟨f, rfl⟩
  rw [ridgeObjective_eq_mul_krrObjective, ridgeObjective_eq_mul_krrObjective]
  exact mul_le_mul_of_nonneg_left (hleast.2 ⟨f, rfl⟩) (Nat.cast_add_one_pos l).le

/-- Strict global optimality of `ridgeMinimizer H u y hγ`: any `f ≠ ridgeMinimizer H u y hγ`
strictly increases `ridgeObjective H u y γ`. -/
theorem ridgeObjective_lt_of_ne {X V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X V] {l : ℕ} (u : Fin (l + 1) → X) (y : Fin (l + 1) → V)
    {γ : ℝ} (hγ : 0 < γ) {f : H} (hf : f ≠ ridgeMinimizer H u y hγ) :
    ridgeObjective H u y γ (ridgeMinimizer H u y hγ) < ridgeObjective H u y γ f := by
  rw [ridgeObjective_eq_mul_krrObjective, ridgeObjective_eq_mul_krrObjective]
  exact mul_lt_mul_of_pos_left
    (krrObjective_lt_of_ne_krrEstimator H u y (div_pos hγ (Nat.cast_add_one_pos l)) hf)
    (Nat.cast_add_one_pos l)

/-- Uniqueness of global minimizers of `ridgeObjective H u y γ`. -/
theorem eq_ridgeMinimizer_of_isMinOn {X V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X V] {l : ℕ} (u : Fin (l + 1) → X) (y : Fin (l + 1) → V)
    {γ : ℝ} (hγ : 0 < γ) {f : H} (hmin : IsMinOn (ridgeObjective H u y γ) Set.univ f) :
    f = ridgeMinimizer H u y hγ := by
  by_contra hne
  exact (ridgeObjective_lt_of_ne H u y hγ hne).not_ge (hmin (Set.mem_univ _))

/-- **Vector-valued representer theorem for separable kernels**: when `IsScalarIdKernel H k`,
there exist coefficients `α : Fin (l + 1) → V` such that
`ridgeMinimizer H u y hγ = ∑ j, kerFun H (u j) (α j)` and
`(∑ j, k (u i) (u j) • α j) + γ • α i = y i` for every `i : Fin (l + 1)`. -/
theorem ridgeMinimizer_scalarId_representer {X V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X V] {k : X → X → ℝ} (hk : IsScalarIdKernel H k)
    {l : ℕ} (u : Fin (l + 1) → X) (y : Fin (l + 1) → V) {γ : ℝ} (hγ : 0 < γ) :
    ∃ α : Fin (l + 1) → V,
      ridgeMinimizer H u y hγ = ∑ j : Fin (l + 1), kerFun H (u j) (α j) ∧
      ∀ i : Fin (l + 1), (∑ j : Fin (l + 1), k (u i) (u j) • α j) + γ • α i = y i := by
  obtain ⟨α, hrep, hsys⟩ :=
    krrEstimator_scalarId_gram_representer H hk u y (div_pos hγ (Nat.cast_add_one_pos l))
  refine ⟨α, hrep, fun i ↦ ?_⟩
  have hN : (l + 1 : ℝ) ≠ 0 := (Nat.cast_add_one_pos l).ne'
  have hscaled := congrArg ((l + 1 : ℝ) • ·) (hsys i)
  simp only [smul_add, smul_smul] at hscaled
  push_cast at hscaled
  simp only [mul_inv_cancel₀ hN, one_smul, mul_div_cancel₀ _ hN] at hscaled
  exact hscaled

/-- **Invertibility of the regularized scalar Gram matrix**: if `k : X → X → ℝ` is positive
semidefinite and `γ > 0`, then `(Matrix.of fun i j : Fin n ↦ k (u i) (u j)) + γ • 1` is
positive definite and hence invertible (`IsUnit`). -/
theorem isUnit_gramMatrix_add_smul {X : Type*} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) {n : ℕ} (u : Fin n → X) {γ : ℝ} (hγ : 0 < γ) :
    IsUnit ((Matrix.of fun i j : Fin n ↦ k (u i) (u j)) +
      γ • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  (Matrix.PosDef.posSemidef_add (hk.submatrix u) (Matrix.PosDef.one.smul hγ)).isUnit

/-- **Closed-form matrix inversion formula for scalar kernel ridge regression**: when `V = ℝ` and
`∀ x y, kernel H x y 1 = k x y`, the ridge minimizer has explicit representer expansion
`ridgeMinimizer H u y hγ = ∑ j, ((K + γ • 1)⁻¹ *ᵥ y) j • kerFun H (u j) 1` where
`K = Matrix.of fun i j ↦ k (u i) (u j)`. -/
theorem ridgeMinimizer_scalar_inv_eq {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {k : X → X → ℝ} (hk : ∀ x y : X, kernel H x y 1 = k x y)
    {l : ℕ} (u : Fin (l + 1) → X) (y : Fin (l + 1) → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ridgeMinimizer H u y hγ =
      ∑ j : Fin (l + 1),
        (((Matrix.of fun i j : Fin (l + 1) ↦ k (u i) (u j)) +
          γ • (1 : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ))⁻¹ *ᵥ y) j •
        kerFun H (u j) 1 := by
  have hk_id : IsScalarIdKernel H k := (isScalarIdKernel_iff H k).mpr fun x y ↦
    ContinuousLinearMap.ext_ring (by simp [hk x y])
  obtain ⟨α, hrep, hsys⟩ := ridgeMinimizer_scalarId_representer H hk_id u y hγ
  let K : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ := Matrix.of fun i j ↦ k (u i) (u j)
  let A : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ := K + γ • 1
  have hA_unit : IsUnit A :=
    isUnit_gramMatrix_add_smul (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hk).1 u hγ
  have hmulVec : A *ᵥ α = y := by
    ext i
    simp only [A, K, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simpa only [smul_eq_mul] using hsys i
  have hα_eq : A⁻¹ *ᵥ y = α := by
    let : Invertible A := hA_unit.invertible
    rw [← hmulVec, Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
  rw [hrep]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hαj : (A⁻¹ *ᵥ y) j = α j := congrFun hα_eq j
  rw [hαj, ← map_smul, smul_eq_mul, mul_one]

end RidgeRegression

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma posSemidef_scalarId_opKernel {X V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {k : X → X → ℝ} (hk : Matrix.PosSemidef k) :
    (Matrix.of fun x y : X ↦ k x y • ContinuousLinearMap.id ℝ V).PosSemidef := by
  rw [posSemidef_iff_re_sum_kernel']
  have hsym : ∀ a b : X, k a b = k b a := fun a b ↦ by
    simpa using (hk.isHermitian.apply b a)
  refine ⟨?_, fun vv ↦ ?_⟩
  · ext x y v
    refine ext_inner_right ℝ fun w ↦ ?_
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_eq_adjoint, adjoint_inner_left,
      smul_apply, id_apply, real_inner_smul_left, real_inner_smul_right, hsym y x]
  · classical
    simp only [RCLike.re_to_real, Matrix.of_apply, smul_apply, id_apply, real_inner_smul_left]
    let W : Submodule ℝ V := Submodule.span ℝ (vv.support.image fun x ↦ vv x : Set V)
    have : FiniteDimensional ℝ W :=
      FiniteDimensional.span_of_finite ℝ (Finset.finite_toSet _)
    let b := stdOrthonormalBasis ℝ W
    have hinner (x x' : X) (hx : x ∈ vv.support) (hx' : x' ∈ vv.support) :
        ⟪vv x, vv x'⟫_ℝ = ∑ r, ⟪(b r : V), vv x⟫_ℝ * ⟪(b r : V), vv x'⟫_ℝ := by
      let wx : W := ⟨vv x, Submodule.subset_span (Finset.mem_image_of_mem _ hx)⟩
      let wx' : W := ⟨vv x', Submodule.subset_span (Finset.mem_image_of_mem _ hx')⟩
      have h := b.sum_inner_mul_inner wx wx'
      simpa [wx, wx', real_inner_comm] using h.symm
    have hsum_eq :
        (vv.sum fun x w ↦ vv.sum fun x' w' ↦ k x' x * ⟪w, w'⟫_ℝ) =
          ∑ r, vv.support.sum fun x ↦ vv.support.sum fun x' ↦
            (⟪(b r : V), vv x⟫_ℝ * k x' x * ⟪(b r : V), vv x'⟫_ℝ) := by
      simp only [Finsupp.sum]
      calc ∑ x ∈ vv.support, ∑ x' ∈ vv.support, k x' x * ⟪vv x, vv x'⟫_ℝ
          = ∑ x ∈ vv.support, ∑ x' ∈ vv.support,
              ∑ r, ⟪(b r : V), vv x⟫_ℝ * k x' x * ⟪(b r : V), vv x'⟫_ℝ := by
            refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun x' hx' ↦ ?_
            rw [hinner x x' hx hx', Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ ↦ by ring
        _ = ∑ x ∈ vv.support, ∑ r, ∑ x' ∈ vv.support,
              ⟪(b r : V), vv x⟫_ℝ * k x' x * ⟪(b r : V), vv x'⟫_ℝ :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ r, ∑ x ∈ vv.support, ∑ x' ∈ vv.support,
              ⟪(b r : V), vv x⟫_ℝ * k x' x * ⟪(b r : V), vv x'⟫_ℝ := Finset.sum_comm
    rw [hsum_eq]
    refine Finset.sum_nonneg fun r _ ↦ ?_
    let c : X →₀ ℝ := Finsupp.onFinset vv.support
      (fun x ↦ if x ∈ vv.support then ⟪(b r : V), vv x⟫_ℝ else 0)
      (fun x hx ↦ by by_contra h; exact hx (ite_eq_right_iff.mpr fun hm ↦ (h hm).elim))
    have hcr := hk.2 c
    have hc_eq : (c.sum fun x a ↦ c.sum fun x' b' ↦ star a * k x x' * b') =
        ∑ x ∈ vv.support, ∑ x' ∈ vv.support,
          ⟪(b r : V), vv x⟫_ℝ * k x' x * ⟪(b r : V), vv x'⟫_ℝ := by
      have hsub : c.support ⊆ vv.support := Finsupp.support_onFinset_subset
      rw [Finsupp.sum_of_support_subset c hsub _ (fun _ _ ↦ by simp)]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finsupp.sum_of_support_subset c hsub _ (fun _ _ ↦ by simp)]
      refine Finset.sum_congr rfl fun x' hx' ↦ ?_
      have hcx : c x = ⟪(b r : V), vv x⟫_ℝ := by
        simp only [c, Finsupp.onFinset_apply, ite_eq_left_iff]
        intro h; exact (h hx).elim
      have hcx' : c x' = ⟪(b r : V), vv x'⟫_ℝ := by
        simp only [c, Finsupp.onFinset_apply, ite_eq_left_iff]
        intro h; exact (h hx').elim
      rw [hcx, hcx', star_trivial, hsym x' x]
    linarith [hcr]

private lemma exists_witness_of_opKernel {X V : Type} [PseudoMetricSpace X] [CompactSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    [Nontrivial V]
    {k : X → X → ℝ} (K : Matrix X X (V →L[ℝ] V)) (hK : K.PosSemidef)
    (hK_eq : ∀ x y, K x y = k x y • ContinuousLinearMap.id ℝ V)
    (hk_lip : IsLipschitzKernel k 1)
    (hk_univ : TauCeti.IsUniversalKernel k)
    (hcont_k : Continuous (fun p : X × X ↦ k p.1 p.2)) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H X V),
      IsScalarIdKernel H k ∧
      IsLipschitzKernel k 1 ∧
      TauCeti.IsUniversalKernel k ∧
      (∀ f : H, LipschitzWith ⟨‖f‖, norm_nonneg f⟩ f) ∧
      ∃ hk_cont : Continuous (fun p : X × X ↦ kernel H p.1 p.2),
        DenseRange (toContinuousMap H hk_cont) := by
  have : Fact K.PosSemidef := ⟨hK⟩
  have hk_id : IsScalarIdKernel (OfKernel K) k :=
    (isScalarIdKernel_iff (OfKernel K) k).mpr fun x y ↦ by
      rw [OfKernel.kernel_ofKernel]
      exact hK_eq x y
  have hk_ker_cont : Continuous (fun p : X × X ↦ kernel (OfKernel K) p.1 p.2) :=
    hk_id.continuous_kernel hcont_k
  refine ⟨OfKernel K, inferInstance, inferInstance, inferInstance, inferInstance,
    hk_id, hk_lip, hk_univ, fun f ↦ ?_, hk_ker_cont,
    denseRange_toContinuousMap_of_isScalarIdKernel hk_id hcont_k hk_univ⟩
  simpa only [one_mul] using hk_lip.lipschitzWith hk_id f

private lemma exists_witness_on_compact {X V : Type} [PseudoMetricSpace X] [CompactSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    [Nontrivial V]
    {k : X → X → ℝ} (hk_psd : Matrix.PosSemidef k) (hk_lip : IsLipschitzKernel k 1)
    (hk_univ : TauCeti.IsUniversalKernel k)
    (hcont_k : Continuous (fun p : X × X ↦ k p.1 p.2)) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H X V),
      IsScalarIdKernel H k ∧
      IsLipschitzKernel k 1 ∧
      TauCeti.IsUniversalKernel k ∧
      (∀ f : H, LipschitzWith ⟨‖f‖, norm_nonneg f⟩ f) ∧
      ∃ hk_cont : Continuous (fun p : X × X ↦ kernel H p.1 p.2),
        DenseRange (toContinuousMap H hk_cont) :=
  exists_witness_of_opKernel
    (Matrix.of fun x y : X ↦ k x y • ContinuousLinearMap.id ℝ V)
    (posSemidef_scalarId_opKernel hk_psd)
    (fun _ _ ↦ rfl) hk_lip hk_univ hcont_k

private lemma exists_witness_subset
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (S : Set E) [CompactSpace S] :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H S E),
      let k : S → S → ℝ := fun u v ↦ gaussianRBF (1 : ℝ) (u : E) (v : E)
      IsScalarIdKernel H k ∧
      IsLipschitzKernel k 1 ∧
      TauCeti.IsUniversalKernel k ∧
      (∀ f : H, LipschitzWith ⟨‖f‖, norm_nonneg f⟩ f) ∧
      ∃ hk_cont : Continuous (fun p : S × S ↦ kernel H p.1 p.2),
        DenseRange (toContinuousMap H hk_cont) := by
  have hS : IsCompact S := isCompact_iff_compactSpace.mpr inferInstance
  have hk_psd : Matrix.PosSemidef (fun u v : S ↦ gaussianRBF (1 : ℝ) (u : E) (v : E)) :=
    (posSemidef_gaussianRBF (E := E) 1).submatrix Subtype.val
  have hk_lip : IsLipschitzKernel (fun u v : S ↦ gaussianRBF (1 : ℝ) (u : E) (v : E)) 1 := by
    have h1 : IsLipschitzKernel (gaussianRBF (E := E) 1) (1 / |(1 : ℝ)|) :=
      isLipschitzKernel_gaussianRBF one_ne_zero
    rw [abs_one, div_one] at h1
    exact ⟨h1.1, fun u v ↦ h1.2 u v⟩
  have hk_univ : TauCeti.IsUniversalKernel (fun u v : S ↦ gaussianRBF (1 : ℝ) (u : E) (v : E)) :=
    isUniversalKernel_gaussianRBF hS one_ne_zero
  have hcont_k : Continuous (fun p : S × S ↦ gaussianRBF (1 : ℝ) (p.1 : E) (p.2 : E)) :=
    (continuous_gaussianRBF (E := E) 1).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  exact exists_witness_on_compact (V := E) hk_psd hk_lip hk_univ hcont_k

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: on the compact closed unit ball
`X = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` with target `EuclideanSpace ℝ (Fin 2)`,
the unit-bandwidth Gaussian RBF kernel `gaussianRBF 1` induces a complete separable vector-valued
RKHS `H` whose scalar kernel is `1`-Lipschitz and universal, whose elements are `‖f‖`-Lipschitz,
and whose continuous-map embedding `toContinuousMap` has dense range. -/
theorem exists_universal_lipschitz_gaussianRBF_finTwo :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (EuclideanSpace ℝ (Fin 2))),
      let X := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
      let k : X → X → ℝ := fun u v ↦
        gaussianRBF (1 : ℝ) (u : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2))
      IsScalarIdKernel H k ∧
      IsLipschitzKernel k 1 ∧
      TauCeti.IsUniversalKernel k ∧
      (∀ f : H, LipschitzWith ⟨‖f‖, norm_nonneg f⟩ f) ∧
      ∃ hk_cont : Continuous (fun p : X × X ↦ kernel H p.1 p.2),
        DenseRange (toContinuousMap H hk_cont) :=
  exists_witness_subset (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)

/-- Sharpness witness: the constant kernel `(u, v) ↦ (1 : ℝ)` on `Fin 2` is positive semidefinite
and `0`-Lipschitz, yet is *not* universal. -/
theorem not_isUniversalKernel_const_finTwo :
    ¬ TauCeti.IsUniversalKernel (fun _ _ : Fin 2 ↦ (1 : ℝ)) := by
  rw [TauCeti.isUniversalKernel_def]
  let S : Submodule ℝ C(Fin 2, ℝ) :=
    Submodule.span ℝ {f : C(Fin 2, ℝ) | ∃ _u : Fin 2, ⇑f = fun _ ↦ (1 : ℝ)}
  have hconst_mem : ∀ g ∈ S, g 0 = g 1 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem f hf =>
      rcases hf with ⟨_, hf_eq⟩
      have h0 : f 0 = 1 := congrFun hf_eq 0
      have h1 : f 1 = 1 := congrFun hf_eq 1
      exact h0.trans h1.symm
    | zero => rfl
    | add f₁ f₂ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | smul r f₁ _ ih₁ => simp [ih₁]
  have hclosed : IsClosed {g : C(Fin 2, ℝ) | g 0 = g 1} :=
    isClosed_eq (ContinuousMap.evalCLM ℝ (0 : Fin 2)).continuous
      (ContinuousMap.evalCLM ℝ (1 : Fin 2)).continuous
  have hsub : closure (S : Set C(Fin 2, ℝ)) ⊆ {g : C(Fin 2, ℝ) | g 0 = g 1} :=
    closure_minimal hconst_mem hclosed
  intro hdense
  let h : C(Fin 2, ℝ) := ⟨fun i : Fin 2 ↦ (i : ℝ), continuous_of_discreteTopology⟩
  have hh : h ∈ ({g : C(Fin 2, ℝ) | g 0 = g 1} : Set C(Fin 2, ℝ)) :=
    hsub (hdense.closure_eq ▸ Set.mem_univ h)
  rw [Set.mem_ofPred_eq] at hh
  norm_num [h] at hh

end Witnesses

end RKHS

end
