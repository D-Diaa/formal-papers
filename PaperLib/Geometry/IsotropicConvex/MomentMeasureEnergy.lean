module

public import PaperLib.Geometry.IsotropicConvex.MomentMeasureGenerator

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# Moment-Measure Energy Identity, Global Bound, and Explicit 1D Witness

Coordinate-free, 100% theory (under standard Lean axioms) building on
`PaperLib.Geometry.IsotropicConvex.MomentMeasureGenerator` for the global Chen–Klartag energy
identity and Hilbert–Schmidt Stein-kernel energy bound:

1. **Symmetric 3-tensor energy algebra** (`MeasureTheory.chenKlartagD2`,
   `MeasureTheory.chenKlartagQ2`, `MeasureTheory.chenKlartagQ2_sub_chenKlartagD2`,
   `MeasureTheory.chenKlartagD2_le_chenKlartagQ2`): exact identity
   $$q_2(\lambda, T) - d_2(\lambda, T) = \frac{1}{6} \sum_{a, i, j}
     \frac{T_{aij}^2}{\lambda_a \lambda_i \lambda_j}
     \bigl((\lambda_a - \lambda_i)^2 + (\lambda_i - \lambda_j)^2 + (\lambda_j - \lambda_a)^2\bigr)
     \ge 0.$$
2. **Global energy identity and bounds**: combining `chenKlartagPDE` and
   `integral_mul_potentialGenerator` against `momentMeasureCutoff` via Fatou's lemma and dominated
   convergence to establish $L^1(\nu_\psi)$ integrability and $N_2 = D_2 + A_2 + Q_2$ with
   $A_2 \ge 0$ and $D_2 \le Q_2$ (`MeasureTheory.momentMeasure_energy_identity`), then applying the
   multidimensional Hessian Brascamp–Lieb inequality (`variance_le_integral_potentialCarreDuChamp`)
   to every coordinate entry of $\nabla^2\psi$ to obtain $N_2 \le 2\|\Sigma_\mu\|_{\mathrm{HS}}^2$
   (`MeasureTheory.momentMeasure_energy_le`), the Stein-kernel energy bound
   $\int \|\tau_M\|_{\mathrm{HS}}^2\,\mathrm{d}\mu \le 2\|\Sigma_\mu\|_{\mathrm{HS}}^2$
   (`MeasureTheory.momentMeasure_steinKernel_energy_le`), and the isotropic specialization
   $N_2 \le 2\dim_{\mathbb{R}} E$ (`MeasureTheory.momentMeasure_isotropic_energy_le`).
3. **Explicit 1D non-vacuity witness**: $\psi(y) = 2\log(\mathrm{e}^{y/2} + \mathrm{e}^{-y/2})$
   mapping $\mathbb{R}$ bijectively onto $K = (-1, 1)$ with constant potential $V \equiv \log 2$ on
   $U = \mathbb{R}$, jointly satisfying every hypothesis of `MeasureTheory.momentMeasure_energy_le`
   (`MeasureTheory.momentMeasure_energy_le_witness1D`).

## Main declarations

- `MeasureTheory.chenKlartagD2`, `MeasureTheory.chenKlartagD2_def`,
  `MeasureTheory.chenKlartagD2_zero`, `MeasureTheory.chenKlartagD2_nonneg`,
  `MeasureTheory.chenKlartagQ2`, `MeasureTheory.chenKlartagQ2_def`,
  `MeasureTheory.chenKlartagQ2_zero`, `MeasureTheory.chenKlartagQ2_nonneg`,
  `MeasureTheory.chenKlartagQ2_sub_chenKlartagD2`,
  `MeasureTheory.chenKlartagD2_le_chenKlartagQ2`.
- `MeasureTheory.isProbabilityMeasure_potentialMeasure_of_map`,
  `MeasureTheory.momentMeasure_energy_identity`,
  `MeasureTheory.momentMeasure_energy_le`,
  `MeasureTheory.momentMeasure_steinKernel_energy_le`,
  `MeasureTheory.momentMeasure_isotropic_energy_le`.
- `MeasureTheory.momentMeasure1DPotential`, `MeasureTheory.momentMeasure1DPotential_def`,
  `MeasureTheory.momentMeasure_energy_le_witness1D`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Symmetric 3-Tensor Energy Algebra -/

section TensorAlgebra

/-- The Dirichlet 3-tensor quadratic form $d_2(\lambda, T) = \sum_{a,i,j} T_{aij}^2 / \lambda_a$
appearing in the moment-measure Brascamp–Lieb bound. -/
def chenKlartagD2 {n : ℕ} (lam : Fin n → ℝ) (T : Fin n → Fin n → Fin n → ℝ) : ℝ :=
  ∑ a : Fin n, ∑ i : Fin n, ∑ j : Fin n, (T a i j) ^ 2 / lam a

/-- Definitional unfolding of `MeasureTheory.chenKlartagD2`. -/
theorem chenKlartagD2_def {n : ℕ} (lam : Fin n → ℝ) (T : Fin n → Fin n → Fin n → ℝ) :
    chenKlartagD2 lam T = ∑ a : Fin n, ∑ i : Fin n, ∑ j : Fin n, (T a i j) ^ 2 / lam a := rfl

/-- The curvature-drift 3-tensor quadratic form
$q_2(\lambda, T) = \sum_{a,i,j} (\lambda_a / (\lambda_i \lambda_j)) T_{aij}^2$. -/
def chenKlartagQ2 {n : ℕ} (lam : Fin n → ℝ) (T : Fin n → Fin n → Fin n → ℝ) : ℝ :=
  ∑ a : Fin n, ∑ i : Fin n, ∑ j : Fin n, (lam a / (lam i * lam j)) * (T a i j) ^ 2

/-- Definitional unfolding of `MeasureTheory.chenKlartagQ2`. -/
theorem chenKlartagQ2_def {n : ℕ} (lam : Fin n → ℝ) (T : Fin n → Fin n → Fin n → ℝ) :
    chenKlartagQ2 lam T =
      ∑ a : Fin n, ∑ i : Fin n, ∑ j : Fin n, (lam a / (lam i * lam j)) * (T a i j) ^ 2 := rfl

@[simp, grind =]
theorem chenKlartagD2_zero {n : ℕ} (lam : Fin n → ℝ) :
    chenKlartagD2 lam (0 : Fin n → Fin n → Fin n → ℝ) = 0 := by
  simp [chenKlartagD2_def]

@[simp, grind =]
theorem chenKlartagQ2_zero {n : ℕ} (lam : Fin n → ℝ) :
    chenKlartagQ2 lam (0 : Fin n → Fin n → Fin n → ℝ) = 0 := by
  simp [chenKlartagQ2_def]

/-- `chenKlartagD2` is nonnegative whenever all eigenvalues are positive. -/
theorem chenKlartagD2_nonneg {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    (T : Fin n → Fin n → Fin n → ℝ) : 0 ≤ chenKlartagD2 lam T := by
  rw [chenKlartagD2_def]
  exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    div_nonneg (sq_nonneg _) (hlam a).le

/-- `chenKlartagQ2` is nonnegative whenever all eigenvalues are positive. -/
theorem chenKlartagQ2_nonneg {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    (T : Fin n → Fin n → Fin n → ℝ) : 0 ≤ chenKlartagQ2 lam T := by
  rw [chenKlartagQ2_def]
  exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (div_nonneg (hlam a).le (mul_pos (hlam i) (hlam j)).le) (sq_nonneg _)

private lemma sum_triple_cyclic {n : ℕ} (f : Fin n → Fin n → Fin n → ℝ) :
    ∑ a : Fin n, ∑ i : Fin n, ∑ j : Fin n, f a i j =
      ∑ a : Fin n, ∑ i : Fin n, ∑ j : Fin n, f j a i := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Exact symmetric 3-tensor identity:
$$q_2(\lambda, T) - d_2(\lambda, T) = \frac{1}{6} \sum_{a, i, j}
  \frac{T_{aij}^2}{\lambda_a \lambda_i \lambda_j}
  \bigl((\lambda_a - \lambda_i)^2 + (\lambda_i - \lambda_j)^2 + (\lambda_j - \lambda_a)^2\bigr).$$
-/
theorem chenKlartagQ2_sub_chenKlartagD2 {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    {T : Fin n → Fin n → Fin n → ℝ}
    (h12 : ∀ a i j, T a i j = T i a j) (h23 : ∀ a i j, T a i j = T a j i) :
    chenKlartagQ2 lam T - chenKlartagD2 lam T =
      (1 / 6 : ℝ) * ∑ a : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        (T a i j) ^ 2 / (lam a * lam i * lam j) *
          ((lam a - lam i) ^ 2 + (lam i - lam j) ^ 2 + (lam j - lam a) ^ 2) := by
  let f : Fin n → Fin n → Fin n → ℝ :=
    fun a i j ↦ (lam a / (lam i * lam j)) * (T a i j) ^ 2 - (T a i j) ^ 2 / lam a
  have hdiff : chenKlartagQ2 lam T - chenKlartagD2 lam T =
      ∑ a : Fin n, ∑ i : Fin n, ∑ j : Fin n, f a i j := by
    rw [chenKlartagQ2_def, chenKlartagD2_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_sub_distrib _ _).symm
  have hcyc1 (a i j : Fin n) : T j a i = T a i j := by rw [h12 j a i, ← h23 a i j]
  have hcyc2 (a i j : Fin n) : T i j a = T a i j := by rw [h23 i j a, ← h12 a i j]
  have hS1 : ∑ a, ∑ i, ∑ j, f a i j = ∑ a, ∑ i, ∑ j, f j a i := sum_triple_cyclic f
  have hS2 : ∑ a, ∑ i, ∑ j, f a i j = ∑ a, ∑ i, ∑ j, f i j a :=
    hS1.trans (sum_triple_cyclic fun a i j ↦ f j a i)
  have hsum6 : 6 * (∑ a, ∑ i, ∑ j, f a i j) =
      ∑ a : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        (T a i j) ^ 2 / (lam a * lam i * lam j) *
          ((lam a - lam i) ^ 2 + (lam i - lam j) ^ 2 + (lam j - lam a) ^ 2) := by
    have h3 : 3 * (∑ a, ∑ i, ∑ j, f a i j) =
        ∑ a : Fin n, ∑ i : Fin n, ∑ j : Fin n, (f a i j + f j a i + f i j a) := by
      calc 3 * (∑ a, ∑ i, ∑ j, f a i j)
          = (∑ a, ∑ i, ∑ j, f a i j) + (∑ a, ∑ i, ∑ j, f j a i) +
              (∑ a, ∑ i, ∑ j, f i j a) := by linarith [hS1, hS2]
        _ = ∑ a, ∑ i, ∑ j, (f a i j + f j a i + f i j a) := by
            simp only [← Finset.sum_add_distrib]
    rw [show (6 : ℝ) * (∑ a, ∑ i, ∑ j, f a i j) = 2 * (3 * (∑ a, ∑ i, ∑ j, f a i j)) by ring,
      h3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have ha : lam a ≠ 0 := (hlam a).ne'
    have hi : lam i ≠ 0 := (hlam i).ne'
    have hj : lam j ≠ 0 := (hlam j).ne'
    dsimp only [f]; rw [hcyc1 a i j, hcyc2 a i j]; field_simp; ring
  rw [hdiff]; linarith

/-- Symmetric 3-tensor inequality $d_2(\lambda, T) \le q_2(\lambda, T)$ for positive eigenvalues. -/
theorem chenKlartagD2_le_chenKlartagQ2 {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    {T : Fin n → Fin n → Fin n → ℝ}
    (h12 : ∀ a i j, T a i j = T i a j) (h23 : ∀ a i j, T a i j = T a j i) :
    chenKlartagD2 lam T ≤ chenKlartagQ2 lam T := by
  have hnn : 0 ≤ chenKlartagQ2 lam T - chenKlartagD2 lam T := by
    rw [chenKlartagQ2_sub_chenKlartagD2 hlam h12 h23]
    refine mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    have hden : 0 < lam a * lam i * lam j := mul_pos (mul_pos (hlam a) (hlam i)) (hlam j)
    refine mul_nonneg (div_nonneg (sq_nonneg _) hden.le) (by positivity)
  linarith

end TensorAlgebra

/-! ### 2. Global Energy Identity and Hilbert–Schmidt Moment-Measure Bounds -/

section GlobalEnergy

section Helpers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def hEntry (ψ : E → ℝ) (u v y : E) : ℝ := ⟪potentialHessian ψ y u, v⟫

private lemma hEntry_eq_fun (ψ : E → ℝ) (u v : E) :
    hEntry ψ u v = fun z ↦ ⟪potentialHessian ψ z u, v⟫ := rfl

private def d2Pt {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (ψ : E → ℝ) (y : E) : ℝ :=
  ∑ i : ι, ∑ j : ι, potentialCarreDuChamp ψ (hEntry ψ (b i) (b j)) (hEntry ψ (b i) (b j)) y

private def a2Pt (V ψ : E → ℝ) (y : E) : ℝ :=
  LinearMap.trace ℝ E (potentialHessian ψ y ∘ₗ momentMeasureA V ψ y)

private def q2Pt (ψ : E → ℝ) (y : E) : ℝ :=
  LinearMap.trace ℝ E (potentialHessian ψ y ∘ₗ momentMeasureQ ψ y)

private lemma contDiff_gradient_of_succ {ψ : E → ℝ} {k : ℕ}
    (hψ : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞ω) ψ) : ContDiff ℝ k (gradient ψ) :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.contDiff.comp
    (hψ.fderiv_right (by exact_mod_cast (by omega : k + 1 ≤ k + 1)))

private lemma linearMap_trace_eq_sum_inner'' {ι : Type*} [Fintype ι]
    (A : E →ₗ[ℝ] E) (b : OrthonormalBasis ι ℝ E) :
    LinearMap.trace ℝ E A = ∑ i : ι, ⟪b i, A (b i)⟫ := by
  simpa using LinearMap.trace_adjoint_comp_eq_sum_inner LinearMap.id A b

private lemma linearMap_trace_comp_eq_sum_inner' {ι : Type*} [Fintype ι]
    (A B : E →ₗ[ℝ] E) (b : OrthonormalBasis ι ℝ E) :
    LinearMap.trace ℝ E (A ∘ₗ B) = ∑ i : ι, ∑ j : ι, ⟪b i, A (b j)⟫ * ⟪b j, B (b i)⟫ := by
  rw [linearMap_trace_eq_sum_inner'' _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hB : B (b i) = ∑ j : ι, ⟪b j, B (b i)⟫ • b j := by
    simpa only [real_inner_comm] using (b.sum_repr' (B (b i))).symm
  conv_lhs => rw [LinearMap.comp_apply, hB, map_sum, inner_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, inner_smul_right, mul_comm]

private lemma contDiff_hEntry {ψ : E → ℝ} {k : ℕ}
    (hψ : ContDiff ℝ ((k + 2 : ℕ) : ℕ∞ω) ψ) (u v : E) :
    ContDiff ℝ k (hEntry ψ u v) := by
  have hHu : ContDiff ℝ k (fun z : E ↦ potentialHessian ψ z u) := by
    have hH : ContDiff ℝ k (fderiv ℝ (gradient ψ)) :=
      (contDiff_gradient_of_succ hψ).fderiv_right (by exact_mod_cast (by omega : k + 1 ≤ k + 1))
    exact hH.clm_apply contDiff_const
  exact hHu.inner ℝ contDiff_const

private lemma fderiv_hessCLM_symm {ψ : E → ℝ} (hψ : ContDiff ℝ 3 ψ) (y w u v : E) :
    ⟪fderiv ℝ (fderiv ℝ (gradient ψ)) y w u, v⟫ =
      ⟪fderiv ℝ (fderiv ℝ (gradient ψ)) y w v, u⟫ ∧
    ⟪fderiv ℝ (fderiv ℝ (gradient ψ)) y w u, v⟫ =
      ⟪fderiv ℝ (fderiv ℝ (gradient ψ)) y u w, v⟫ := by
  have hH1 : ContDiff ℝ 1 (fderiv ℝ (gradient ψ)) :=
    (contDiff_gradient_of_succ hψ).fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hd : DifferentiableAt ℝ (fderiv ℝ (gradient ψ)) y := hH1.differentiable one_ne_zero y
  have hfd (x x' : E) :
      fderiv ℝ (fun z ↦ ⟪fderiv ℝ (gradient ψ) z x, x'⟫) y w =
        ⟪fderiv ℝ (fderiv ℝ (gradient ψ)) y w x, x'⟫ := by
    rw [fderiv_inner_apply ℝ (hd.clm_apply (differentiableAt_const x))
        (differentiableAt_const x') w,
      fderiv_fun_const, Pi.zero_apply, zero_apply, inner_zero_right, zero_add,
      TauCeti.fderiv_clm_apply_const_apply hd x w]
  have hfun : (fun z ↦ ⟪fderiv ℝ (gradient ψ) z u, v⟫) =
      fun z ↦ ⟪fderiv ℝ (gradient ψ) z v, u⟫ := funext fun z ↦ by
    rw [← potentialHessian_apply, ← potentialHessian_apply,
      potentialHessian_isSymmetric (hψ.of_le (by norm_num)) z u v, real_inner_comm]
  have h1 : ⟪fderiv ℝ (fderiv ℝ (gradient ψ)) y w u, v⟫ =
      ⟪fderiv ℝ (fderiv ℝ (gradient ψ)) y w v, u⟫ := by
    have heq := congrArg (fun g : E → ℝ ↦ fderiv ℝ g y w) hfun
    rwa [hfd u v, hfd v u] at heq
  have h2 : ⟪fderiv ℝ (fderiv ℝ (gradient ψ)) y w u, v⟫ =
      ⟪fderiv ℝ (fderiv ℝ (gradient ψ)) y u w, v⟫ :=
    congrArg (⟪·, v⟫) (((contDiff_gradient_of_succ (k := 2) hψ).contDiffAt
      (x := y)).isSymmSndFDerivAt (by norm_num) w u)
  exact ⟨h1, h2⟩

private lemma gradient_hEntry {ψ : E → ℝ} (hψ : ContDiff ℝ 3 ψ) (u v y : E) :
    gradient (hEntry ψ u v) y = fderiv ℝ (fderiv ℝ (gradient ψ)) y u v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (gradient ψ)) y :=
    ((contDiff_gradient_of_succ hψ).fderiv_right
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiable one_ne_zero y
  apply ext_inner_right ℝ; intro w
  rw [inner_gradient_left]
  have hfd : fderiv ℝ (hEntry ψ u v) y w = ⟪fderiv ℝ (fderiv ℝ (gradient ψ)) y w u, v⟫ := by
    change fderiv ℝ (fun z ↦ ⟪fderiv ℝ (gradient ψ) z u, v⟫) y w = _
    rw [fderiv_inner_apply ℝ (hd.clm_apply (differentiableAt_const u))
        (differentiableAt_const v) w, fderiv_fun_const, Pi.zero_apply, zero_apply,
      inner_zero_right, zero_add, TauCeti.fderiv_clm_apply_const_apply hd u w]
  rw [hfd]
  exact ((fderiv_hessCLM_symm hψ y w u v).2).trans ((fderiv_hessCLM_symm hψ y u w v).1)

private lemma continuous_d2Pt {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {ψ : E → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫) :
    Continuous (d2Pt b ψ) := by
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  have hgr : Continuous (gradient (hEntry ψ (b i) (b j))) :=
    (contDiff_gradient_of_succ (contDiff_hEntry (k := 1) hψ (b i) (b j))).continuous
  exact continuous_inner_potentialHessianInv hψ2 hpd hgr hgr

private lemma continuous_a2Pt {K U : Set E} {V ψ : E → ℝ}
    (hU_open : IsOpen U) (hKU : K ⊆ U) (hV_diff : ContDiffOn ℝ 2 V U) (hψ : ContDiff ℝ 2 ψ)
    (hmaps : MapsTo (gradient ψ) univ K) :
    Continuous (a2Pt V ψ) := by
  let b := stdOrthonormalBasis ℝ E
  have hV_contOn : ContinuousOn (fderiv ℝ (gradient V)) U := fun x hx ↦ by
    have hV2 : ContDiffAt ℝ 2 V x := hV_diff.contDiffAt (hU_open.mem_nhds hx)
    have hgrV1 : ContDiffAt ℝ 1 (gradient V) x :=
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.contDiff.contDiffAt.comp x
        (hV2.fderiv_right (by norm_num))
    exact (hgrV1.fderiv_right (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).continuousAt.continuousWithinAt
  have hHV_cont : Continuous (fun y : E ↦ fderiv ℝ (gradient V) (gradient ψ y)) :=
    hV_contOn.comp_continuous (contDiff_gradient_of_succ hψ).continuous fun y ↦
      hKU (hmaps (mem_univ y))
  have hH_cont : Continuous (fderiv ℝ (gradient ψ)) :=
    (contDiff_gradient_of_succ hψ).continuous_fderiv one_ne_zero
  have ha_eq : a2Pt V ψ = fun y ↦
      ∑ i, ∑ j, ⟪b i, potentialHessian ψ y (b j)⟫ *
        ⟪b j, potentialHessian ψ y (potentialHessian V (gradient ψ y)
          (potentialHessian ψ y (b i)))⟫ := funext fun y ↦ by
    rw [a2Pt, linearMap_trace_comp_eq_sum_inner' _ _ b]
    simp_rw [momentMeasureA_def, LinearMap.comp_apply]
  rw [ha_eq]
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    (continuous_const.inner (hH_cont.clm_apply continuous_const)).mul ?_
  have hinner : Continuous (fun y : E ↦
      potentialHessian ψ y (potentialHessian V (gradient ψ y) (potentialHessian ψ y (b i)))) :=
    hH_cont.clm_apply (hHV_cont.clm_apply (hH_cont.clm_apply continuous_const))
  exact continuous_const.inner hinner

private lemma continuous_q2Pt {ψ : E → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫) :
    Continuous (q2Pt ψ) := by
  let b := stdOrthonormalBasis ℝ E
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hH_cont : Continuous (fderiv ℝ (gradient ψ)) :=
    (contDiff_gradient_of_succ hψ2).continuous_fderiv one_ne_zero
  have hD2H_cont : Continuous (fderiv ℝ (fderiv ℝ (gradient ψ))) :=
    ((contDiff_gradient_of_succ hψ).fderiv_right
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuous_fderiv one_ne_zero
  have hq_eq : q2Pt ψ = fun y ↦ ∑ i, ∑ j, ⟪b i, potentialHessian ψ y (b j)⟫ *
      ∑ p, ∑ q,
        ⟪potentialHessianInv ψ y (fderiv ℝ (fderiv ℝ (gradient ψ)) y (b i) (b q)), b p⟫ *
        ⟪potentialHessianInv ψ y (fderiv ℝ (fderiv ℝ (gradient ψ)) y (b j) (b p)), b q⟫ :=
    funext fun y ↦ by
      rw [q2Pt, linearMap_trace_comp_eq_sum_inner' _ _ b]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hmq : ⟪b j, momentMeasureQ ψ y (b i)⟫ =
          LinearMap.trace ℝ E
            ((potentialHessianInv ψ y ∘ₗ (fderiv ℝ (fderiv ℝ (gradient ψ)) y (b i)).toLinearMap) ∘ₗ
              (potentialHessianInv ψ y ∘ₗ
                (fderiv ℝ (fderiv ℝ (gradient ψ)) y (b j)).toLinearMap)) := by
        rw [real_inner_comm, momentMeasureQ_def, LinearMap.comp_assoc]
      rw [hmq, linearMap_trace_comp_eq_sum_inner' _ _ b]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
      rw [real_inner_comm (b p), real_inner_comm (b q)]
  rw [hq_eq]
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    (continuous_const.inner (hH_cont.clm_apply continuous_const)).mul
      (continuous_finsetSum _ fun p _ ↦ continuous_finsetSum _ fun q _ ↦ ?_)
  have hf1 : Continuous (fun y : E ↦ fderiv ℝ (fderiv ℝ (gradient ψ)) y (b i) (b q)) :=
    (hD2H_cont.clm_apply continuous_const).clm_apply continuous_const
  have hf2 : Continuous (fun y : E ↦ fderiv ℝ (fderiv ℝ (gradient ψ)) y (b j) (b p)) :=
    (hD2H_cont.clm_apply continuous_const).clm_apply continuous_const
  exact (continuous_inner_potentialHessianInv hψ2 hpd hf1 continuous_const).mul
    (continuous_inner_potentialHessianInv hψ2 hpd hf2 continuous_const)

private lemma pointwise_a2Pt_d2Pt_q2Pt {K U : Set E} {V ψ : E → ℝ}
    (hU_open : IsOpen U) (hKU : K ⊆ U) (hV_conv : ConvexOn ℝ U V) (hV_diff : ContDiffOn ℝ 2 V U)
    (hψ : ContDiff ℝ 3 ψ) (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫)
    (hmaps : MapsTo (gradient ψ) univ K) (y : E) :
    0 ≤ a2Pt V ψ y ∧ 0 ≤ d2Pt (stdOrthonormalBasis ℝ E) ψ y ∧
      d2Pt (stdOrthonormalBasis ℝ E) ψ y ≤ q2Pt ψ y := by
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hsym := potentialHessian_isSymmetric hψ2 y
  have hinj := injective_potentialHessian_of_pos (hpd y)
  have hsymInv := potentialHessianInv_isSymmetric hψ2 y
  let m := Module.finrank ℝ E
  let b' : OrthonormalBasis (Fin m) ℝ E := hsym.eigenvectorBasis rfl
  let ev : Fin m → ℝ := fun i ↦ (hsym.eigenvalues rfl i : ℝ)
  have hev_pos (i : Fin m) : 0 < ev i := by
    have hne : b' i ≠ 0 := fun h0 ↦ by
      have h1 := b'.orthonormal.1 i; rw [h0, norm_zero] at h1; exact zero_ne_one h1
    have hp := hpd y (b' i) hne
    rwa [hsym.apply_eigenvectorBasis rfl i, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, b'.orthonormal.1 i, one_pow, mul_one] at hp
  have hH_b' (i : Fin m) : potentialHessian ψ y (b' i) = ev i • b' i :=
    hsym.apply_eigenvectorBasis rfl i
  have hHinv_b' (i : Fin m) : potentialHessianInv ψ y (b' i) = (ev i)⁻¹ • b' i := by
    have h1 := LinearMap.congr_fun (potentialHessianInv_comp_potentialHessian hinj) (b' i)
    rw [LinearMap.comp_apply, LinearMap.id_apply, hH_b', map_smul] at h1
    calc potentialHessianInv ψ y (b' i)
        = (ev i)⁻¹ • (ev i • potentialHessianInv ψ y (b' i)) := by
            rw [smul_smul, inv_mul_cancel₀ (hev_pos i).ne', one_smul]
      _ = (ev i)⁻¹ • b' i := by rw [h1]
  have ha_nn : 0 ≤ a2Pt V ψ y := by
    rw [a2Pt, linearMap_trace_eq_sum_inner'' _ b']
    refine Finset.sum_nonneg fun a _ ↦ ?_
    rw [LinearMap.comp_apply, ← hsym (b' a) _, hH_b', inner_smul_left, RCLike.conj_to_real,
      real_inner_comm]
    exact mul_nonneg (hev_pos a).le (inner_momentMeasureA_nonneg hU_open hV_conv
      hV_diff hψ2 (hKU (hmaps (mem_univ y))) (b' a))
  let T : Fin m → Fin m → Fin m → ℝ :=
    fun a i j ↦ ⟪fderiv ℝ (fderiv ℝ (gradient ψ)) y (b' a) (b' i), b' j⟫
  have hT12 (a i j : Fin m) : T a i j = T i a j := (fderiv_hessCLM_symm hψ y (b' a) (b' i) (b' j)).2
  have hT23 (a i j : Fin m) : T a i j = T a j i := (fderiv_hessCLM_symm hψ y (b' a) (b' i) (b' j)).1
  have hq_eq : q2Pt ψ y = chenKlartagQ2 ev T := by
    rw [q2Pt, linearMap_trace_eq_sum_inner'' _ b', chenKlartagQ2_def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [LinearMap.comp_apply, ← hsym (b' a) _, hH_b', inner_smul_left, RCLike.conj_to_real,
      real_inner_comm (momentMeasureQ ψ y (b' a)) (b' a), momentMeasureQ_def,
      ← LinearMap.comp_assoc, linearMap_trace_comp_eq_sum_inner' _ _ b', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    rw [← hsymInv (b' i) _, ← hsymInv (b' j) _, hHinv_b' i, hHinv_b' j,
      inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
    have hi : ⟪b' i, fderiv ℝ (fderiv ℝ (gradient ψ)) y (b' a) (b' j)⟫ = T a j i :=
      real_inner_comm _ _
    have hj : ⟪b' j, fderiv ℝ (fderiv ℝ (gradient ψ)) y (b' a) (b' i)⟫ = T a i j :=
      real_inner_comm _ _
    rw [hi, hj, hT23 a j i]; ring
  let b := stdOrthonormalBasis ℝ E
  have hd_eq : d2Pt b ψ y = chenKlartagD2 ev T := by
    have hpt (p q : Fin m) :
        potentialCarreDuChamp ψ (hEntry ψ (b p) (b q)) (hEntry ψ (b p) (b q)) y =
          ∑ a : Fin m, (ev a)⁻¹ *
            ⟪fderiv ℝ (fderiv ℝ (gradient ψ)) y (b' a) (b p), b q⟫ ^ 2 := by
      rw [potentialCarreDuChamp_def, gradient_hEntry hψ]
      set w := fderiv ℝ (fderiv ℝ (gradient ψ)) y (b p) (b q)
      rw [← b'.sum_repr' w]
      simp_rw [map_sum, map_smul, sum_inner, inner_sum, hHinv_b', inner_smul_left,
        inner_smul_right, RCLike.conj_to_real]
      have horth (a c : Fin m) : ⟪b' a, b' c⟫ = if a = c then 1 else 0 := by
        split_ifs with h
        · subst h; exact b'.inner_eq_one a
        · exact b'.orthonormal.2 h
      calc ∑ a, ∑ c, ⟪b' a, w⟫ * ((ev a)⁻¹ * (⟪b' c, w⟫ * ⟪b' a, b' c⟫))
          = ∑ a, (ev a)⁻¹ * ⟪b' a, w⟫ ^ 2 := Finset.sum_congr rfl fun a _ ↦ by
            rw [Finset.sum_eq_single a (fun c _ hca ↦ by simp [horth a c, hca.symm])
              (fun ha ↦ absurd (Finset.mem_univ a) ha), b'.inner_eq_one a]
            ring
        _ = ∑ a, (ev a)⁻¹ * ⟪fderiv ℝ (fderiv ℝ (gradient ψ)) y (b' a) (b p), b q⟫ ^ 2 :=
            Finset.sum_congr rfl fun a _ ↦ by
              dsimp only [w]
              rw [real_inner_comm,
                (fderiv_hessCLM_symm hψ y (b p) (b q) (b' a)).1,
                (fderiv_hessCLM_symm hψ y (b p) (b' a) (b q)).2]
    rw [d2Pt]
    simp_rw [hpt]
    have hswap (p : Fin m) :
        ∑ q, ∑ a, (ev a)⁻¹ * ⟪fderiv ℝ (fderiv ℝ (gradient ψ)) y (b' a) (b p), b q⟫ ^ 2 =
          ∑ a, ∑ q, (ev a)⁻¹ * ⟪fderiv ℝ (fderiv ℝ (gradient ψ)) y (b' a) (b p), b q⟫ ^ 2 :=
      Finset.sum_comm
    simp_rw [hswap]
    calc ∑ p, ∑ a, ∑ q, (ev a)⁻¹ *
          ⟪fderiv ℝ (fderiv ℝ (gradient ψ)) y (b' a) (b p), b q⟫ ^ 2
        = ∑ a, (ev a)⁻¹ * ∑ p, ∑ q,
            ⟪fderiv ℝ (fderiv ℝ (gradient ψ)) y (b' a) (b p), b q⟫ ^ 2 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ by simp_rw [← Finset.mul_sum]
      _ = ∑ a, (ev a)⁻¹ * ∑ p,
            ‖fderiv ℝ (fderiv ℝ (gradient ψ)) y (b' a) (b p)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun a _ ↦ congrArg ((ev a)⁻¹ * ·)
            (Finset.sum_congr rfl fun p _ ↦ ?_)
          conv_lhs => arg 2; ext q; rw [real_inner_comm]
          exact b.sum_sq_inner_right _
      _ = ∑ a, (ev a)⁻¹ * ∑ i, ‖fderiv ℝ (fderiv ℝ (gradient ψ)) y (b' a) (b' i)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun a _ ↦ congrArg ((ev a)⁻¹ * ·) ?_
          let L : E →ₗ[ℝ] E := (fderiv ℝ (fderiv ℝ (gradient ψ)) y (b' a)).toLinearMap
          simpa only [L, ContinuousLinearMap.coe_coe] using
            (L.hsNormSq_eq_sum_sq_basis b).symm.trans (L.hsNormSq_eq_sum_sq_basis b')
      _ = ∑ a, (ev a)⁻¹ * ∑ i, ∑ j, (T a i j) ^ 2 := by
          refine Finset.sum_congr rfl fun a _ ↦ congrArg ((ev a)⁻¹ * ·)
            (Finset.sum_congr rfl fun i _ ↦ ?_)
          simp only [T]
          conv_rhs => arg 2; ext j; rw [real_inner_comm]
          exact (b'.sum_sq_inner_right _).symm
      _ = chenKlartagD2 ev T := by
          rw [chenKlartagD2_def]
          exact Finset.sum_congr rfl fun a _ ↦ by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨ha_nn, ?_, ?_⟩
  · rw [hd_eq]; exact chenKlartagD2_nonneg hev_pos T
  · rw [hd_eq, hq_eq]; exact chenKlartagD2_le_chenKlartagQ2 hev_pos hT12 hT23

private lemma two_abs_mul_inner_Hinv_le {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) {y : E}
    (hpd : ∀ v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫)
    {η : ℝ} (hη : 0 < η) (s : ℝ) (u v : E) :
    2 * |s * ⟪potentialHessianInv ψ y u, v⟫| ≤
      η * ⟪potentialHessianInv ψ y u, u⟫ + η⁻¹ * (s ^ 2 * ⟪potentialHessianInv ψ y v, v⟫) := by
  have hsym := potentialHessianInv_isSymmetric hψ y
  have hnn := inner_potentialHessianInv_nonneg_of_pos hψ hpd
  have hp := hnn (η • u + s • v)
  have hm := hnn (η • u - s • v)
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real] at hp hm
  have huv : ⟪potentialHessianInv ψ y v, u⟫ = ⟪potentialHessianInv ψ y u, v⟫ := by
    rw [real_inner_comm, hsym u v]
  rw [huv] at hp hm
  have hbound : 2 * η * |s * ⟪potentialHessianInv ψ y u, v⟫| ≤
      η ^ 2 * ⟪potentialHessianInv ψ y u, u⟫ + s ^ 2 * ⟪potentialHessianInv ψ y v, v⟫ := by
    rcases le_total 0 (s * ⟪potentialHessianInv ψ y u, v⟫) with hs | hs
    · rw [abs_of_nonneg hs]; nlinarith
    · rw [abs_of_nonpos hs]; nlinarith
  have hle : η⁻¹ * (2 * η * |s * ⟪potentialHessianInv ψ y u, v⟫|) ≤
      η⁻¹ * (η ^ 2 * ⟪potentialHessianInv ψ y u, u⟫ +
        s ^ 2 * ⟪potentialHessianInv ψ y v, v⟫) :=
    mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hη.le)
  have heqL : η⁻¹ * (2 * η * |s * ⟪potentialHessianInv ψ y u, v⟫|) =
      2 * |s * ⟪potentialHessianInv ψ y u, v⟫| := by
    field_simp [hη.ne']
  have heqR : η⁻¹ * (η ^ 2 * ⟪potentialHessianInv ψ y u, u⟫ +
        s ^ 2 * ⟪potentialHessianInv ψ y v, v⟫) =
      η * ⟪potentialHessianInv ψ y u, u⟫ +
        η⁻¹ * (s ^ 2 * ⟪potentialHessianInv ψ y v, v⟫) := by
    field_simp [hη.ne']
  linarith

end Helpers

section MeasureEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hasCompactSupport_cutoff_sq {χ : E → ℝ} (hχ : HasCompactSupport χ) :
    HasCompactSupport (fun y ↦ (χ y) ^ 2) := by
  refine HasCompactSupport.of_support_subset_isCompact hχ.isCompact fun y hy ↦ ?_
  by_contra hny
  simp [image_eq_zero_of_notMem_tsupport hny] at hy

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma integrable_cutoff_sq_mul (ν : Measure E) (hν : IsFiniteMeasure ν)
    {χ fn : E → ℝ} (hχ_c : Continuous χ) (hχ_s : HasCompactSupport χ) (hfn : Continuous fn) :
    Integrable (fun y ↦ (χ y) ^ 2 * fn y) ν := by
  have hc := (hχ_c.pow 2).mul hfn
  obtain ⟨B, hB⟩ := ((hasCompactSupport_cutoff_sq hχ_s).mul_right).exists_bound_of_continuous hc
  exact Integrable.of_bound hc.aestronglyMeasurable B (ae_of_all _ hB)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma integrable_cutoff_mul (ν : Measure E) (hν : IsFiniteMeasure ν)
    {χ fn : E → ℝ} (hχ_c : Continuous χ) (hχ_s : HasCompactSupport χ) (hfn : Continuous fn) :
    Integrable (fun y ↦ χ y * fn y) ν := by
  have hc := hχ_c.mul hfn
  obtain ⟨B, hB⟩ := (hχ_s.mul_right).exists_bound_of_continuous hc
  exact Integrable.of_bound hc.aestronglyMeasurable B (ae_of_all _ hB)

private lemma tendsto_finset_sum_univ {α : Type*} {f : α → ℕ → ℝ} (s : Finset α)
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ a ∈ s, f a k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
      simp_rw [Finset.sum_insert has]
      simpa only [zero_add] using
        (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- If $\nabla\psi$ pushes $\nu_\psi$ forward to a probability measure $\mu$ and $\psi \in C^2(E)$,
then $\nu_\psi$ is itself a probability measure. -/
theorem isProbabilityMeasure_potentialMeasure_of_map {ψ : E → ℝ} {μ : Measure E}
    (hψ : ContDiff ℝ 2 ψ) (hμ_prob : IsProbabilityMeasure μ)
    (hpush : (potentialMeasure ψ).map (gradient ψ) = μ) :
    IsProbabilityMeasure (potentialMeasure ψ) := by
  have hm : AEMeasurable (gradient ψ) (potentialMeasure ψ) :=
    ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp
      (hψ.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2))).continuous.measurable.aemeasurable
  refine ⟨?_⟩
  rw [← preimage_univ (f := gradient ψ), ← Measure.map_apply_of_aemeasurable hm MeasurableSet.univ,
    hpush, measure_univ]

/-- **Global Chen–Klartag moment-measure energy identity**: under the moment-map hypotheses for a
bounded open set $K$, open $U \supseteq \overline{K}$, convex $V \in C^2(U)$, and $C^4$ potential
$\psi$ with $\nabla^2\psi \succ 0$ bounded in operator norm, the four energy integrands lie in
$L^1(\nu_\psi)$ and satisfy $N_2 = D_2 + A_2 + Q_2$ with $0 \le A_2$ and $D_2 \le Q_2$. -/
theorem momentMeasure_energy_identity {K U : Set E} {V ψ : E → ℝ} {M_H : ℝ}
    (hK_open : IsOpen K) (hK_bdd : Bornology.IsBounded K)
    (hU_open : IsOpen U) (hKU : closure K ⊆ U)
    (hV_conv : ConvexOn ℝ U V) (hV_diff : ContDiffOn ℝ 2 V U)
    (hψ : ContDiff ℝ 4 ψ) (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫)
    (hH_bdd : ∀ y : E, ‖fderiv ℝ (gradient ψ) y‖ ≤ M_H)
    (hprob : IsProbabilityMeasure (potentialMeasure ψ))
    (hbij : BijOn (gradient ψ) univ K)
    (hpush : (potentialMeasure ψ).map (gradient ψ) =
      (volume.restrict K).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))) :
    let b := stdOrthonormalBasis ℝ E
    let ν := potentialMeasure ψ
    let D₂ := ∑ i, ∑ j, ∫ y, potentialCarreDuChamp ψ
      (fun z ↦ ⟪potentialHessian ψ z (b i), b j⟫)
      (fun z ↦ ⟪potentialHessian ψ z (b i), b j⟫) y ∂ν
    let A₂ := ∫ y, LinearMap.trace ℝ E (potentialHessian ψ y ∘ₗ momentMeasureA V ψ y) ∂ν
    let Q₂ := ∫ y, LinearMap.trace ℝ E (potentialHessian ψ y ∘ₗ momentMeasureQ ψ y) ∂ν
    Integrable (fun y ↦ (potentialHessian ψ y).hsNormSq) ν ∧
      (∀ i j, Integrable (fun y ↦ potentialCarreDuChamp ψ
        (fun z ↦ ⟪potentialHessian ψ z (b i), b j⟫)
        (fun z ↦ ⟪potentialHessian ψ z (b i), b j⟫) y) ν) ∧
      Integrable (fun y ↦ LinearMap.trace ℝ E (potentialHessian ψ y ∘ₗ momentMeasureA V ψ y)) ν ∧
      Integrable (fun y ↦ LinearMap.trace ℝ E (potentialHessian ψ y ∘ₗ momentMeasureQ ψ y)) ν ∧
      ∫ y, (potentialHessian ψ y).hsNormSq ∂ν = D₂ + A₂ + Q₂ ∧ 0 ≤ A₂ ∧ D₂ ≤ Q₂ := by
  let b := stdOrthonormalBasis ℝ E
  let ν := potentialMeasure ψ
  have hψ3 : ContDiff ℝ 3 ψ := hψ.of_le (by norm_num)
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hKU0 : K ⊆ U := subset_closure.trans hKU
  let M₀ : ℝ := max M_H 0
  have hf_le (i j : Fin (Module.finrank ℝ E)) (y : E) : |hEntry ψ (b i) (b j) y| ≤ M₀ := by
    rw [hEntry, potentialHessian_apply]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hnb : ‖b i‖ = 1 := b.orthonormal.1 i
    have hnb' : ‖b j‖ = 1 := b.orthonormal.1 j
    calc ‖fderiv ℝ (gradient ψ) y (b i)‖ * ‖b j‖
        ≤ (‖fderiv ℝ (gradient ψ) y‖ * ‖b i‖) * ‖b j‖ :=
          mul_le_mul_of_nonneg_right ((fderiv ℝ (gradient ψ) y).le_opNorm _) (norm_nonneg _)
      _ ≤ M₀ := by rw [hnb, hnb', mul_one, mul_one]; exact (hH_bdd y).trans (le_max_left _ _)
  have hf_diff (i j : Fin (Module.finrank ℝ E)) : ContDiff ℝ 2 (hEntry ψ (b i) (b j)) :=
    contDiff_hEntry (k := 2) hψ (b i) (b j)
  have hhs_cont : Continuous (fun y : E ↦ (potentialHessian ψ y).hsNormSq) := by
    have heq : (fun y : E ↦ (potentialHessian ψ y).hsNormSq) =
        fun y ↦ ∑ i, ‖potentialHessian ψ y (b i)‖ ^ 2 :=
      funext fun y ↦ (potentialHessian ψ y).hsNormSq_eq_sum_sq_basis b
    rw [heq]
    have hHc : Continuous (fderiv ℝ (gradient ψ)) :=
      (contDiff_gradient_of_succ hψ2).continuous_fderiv one_ne_zero
    exact continuous_finsetSum _ fun i _ ↦ (hHc.clm_apply continuous_const).norm.pow 2
  have hhs_int : Integrable (fun y : E ↦ (potentialHessian ψ y).hsNormSq) ν := by
    refine Integrable.of_bound hhs_cont.aestronglyMeasurable
      ((Module.finrank ℝ E : ℝ) * M₀ ^ 2) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (LinearMap.hsNormSq_nonneg _),
      (potentialHessian ψ y).hsNormSq_eq_sum_sq_basis b]
    calc ∑ i, ‖potentialHessian ψ y (b i)‖ ^ 2
        ≤ ∑ _i : Fin (Module.finrank ℝ E), M₀ ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (((fderiv ℝ (gradient ψ) y).le_opNorm (b i)).trans
            (by rw [b.orthonormal.1 i, mul_one]; exact (hH_bdd y).trans (le_max_left _ _))) 2
      _ = (Module.finrank ℝ E : ℝ) * M₀ ^ 2 := by simp
  have hd_cont : Continuous (d2Pt b ψ) := continuous_d2Pt b hψ3 hpd
  have ha_cont : Continuous (a2Pt V ψ) :=
    continuous_a2Pt hU_open hKU0 hV_diff hψ2 hbij.mapsTo
  have hq_cont : Continuous (q2Pt ψ) := continuous_q2Pt hψ3 hpd
  have hpw (y : E) : 0 ≤ a2Pt V ψ y ∧ 0 ≤ d2Pt b ψ y ∧ d2Pt b ψ y ≤ q2Pt ψ y :=
    pointwise_a2Pt_d2Pt_q2Pt hU_open hKU0 hV_conv hV_diff hψ3 hpd hbij.mapsTo y
  have hχ_c (k : ℕ) : Continuous (momentMeasureCutoff k : E → ℝ) :=
    (contDiff_momentMeasureCutoff k (n := 2)).continuous
  have hχ_s (k : ℕ) : HasCompactSupport (momentMeasureCutoff k : E → ℝ) :=
    hasCompactSupport_momentMeasureCutoff k
  have hχ2_le (k : ℕ) (y : E) : (momentMeasureCutoff k y) ^ 2 ≤ 1 := by
    simpa only [one_pow] using
      pow_le_pow_left₀ (momentMeasureCutoff_nonneg k y) (momentMeasureCutoff_le_one k y) 2
  have hχ_grad_c (k : ℕ) : Continuous (gradient (momentMeasureCutoff k : E → ℝ)) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((contDiff_momentMeasureCutoff k (n := 1)).continuous_fderiv one_ne_zero)
  have hgr_ij_c (i j : Fin (Module.finrank ℝ E)) :
      Continuous (gradient (hEntry ψ (b i) (b j))) :=
    (contDiff_gradient_of_succ (contDiff_hEntry (k := 1) hψ3 (b i) (b j))).continuous
  have hν_fin : IsFiniteMeasure (potentialMeasure ψ) := ⟨by simp [hprob.measure_univ]⟩
  have hint_d_ij (k : ℕ) (i j : Fin (Module.finrank ℝ E)) :
      Integrable (fun y ↦ (momentMeasureCutoff k y) ^ 2 * potentialCarreDuChamp ψ
        (hEntry ψ (b i) (b j)) (hEntry ψ (b i) (b j)) y) (potentialMeasure ψ) :=
    integrable_cutoff_sq_mul (potentialMeasure ψ) hν_fin (hχ_c k) (hχ_s k)
      (continuous_inner_potentialHessianInv hψ2 hpd (hgr_ij_c i j) (hgr_ij_c i j))
  have hsum_d_ij (k : ℕ) :
      (∑ i, ∑ j, ∫ y, (momentMeasureCutoff k y) ^ 2 * potentialCarreDuChamp ψ
        (hEntry ψ (b i) (b j)) (hEntry ψ (b i) (b j)) y ∂(potentialMeasure ψ)) =
        ∫ y, (momentMeasureCutoff k y) ^ 2 * d2Pt b ψ y ∂(potentialMeasure ψ) := by
    simp_rw [d2Pt, Finset.mul_sum,
      ← integral_finsetSum _ fun j _ ↦ hint_d_ij k _ j]
    exact (integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      hint_d_ij k i j).symm
  have hcutoff_eq (k : ℕ) :
      ∫ y, (momentMeasureCutoff k y) ^ 2 * (d2Pt b ψ y + a2Pt V ψ y + q2Pt ψ y)
          ∂(potentialMeasure ψ) =
        ∫ y, (momentMeasureCutoff k y) ^ 2 * (potentialHessian ψ y).hsNormSq
            ∂(potentialMeasure ψ) -
          2 * ∑ i, ∑ j, ∫ y, (momentMeasureCutoff k y * hEntry ψ (b i) (b j) y) *
            potentialCarreDuChamp ψ (hEntry ψ (b i) (b j)) (momentMeasureCutoff k) y
              ∂(potentialMeasure ψ) := by
    let χ := (momentMeasureCutoff k : E → ℝ)
    have hχ2 : ContDiff ℝ 2 χ := contDiff_momentMeasureCutoff k
    have hibp_ij (i j : Fin (Module.finrank ℝ E)) :
        ∫ y, (χ y) ^ 2 * (hEntry ψ (b i) (b j) y *
            potentialGenerator ψ (hEntry ψ (b i) (b j)) y) ∂(potentialMeasure ψ) =
          -(∫ y, (χ y) ^ 2 * potentialCarreDuChamp ψ (hEntry ψ (b i) (b j))
              (hEntry ψ (b i) (b j)) y ∂(potentialMeasure ψ)) -
            2 * ∫ y, (χ y * hEntry ψ (b i) (b j) y) *
              potentialCarreDuChamp ψ (hEntry ψ (b i) (b j)) χ y ∂(potentialMeasure ψ) := by
      let g : E → ℝ := fun y ↦ (χ y) ^ 2 * hEntry ψ (b i) (b j) y
      have hg2 : ContDiff ℝ 2 g := (hχ2.pow 2).mul (hf_diff i j)
      have hg_supp : HasCompactSupport g := (hasCompactSupport_cutoff_sq (hχ_s k)).mul_right
      have hibp := integral_mul_potentialGenerator hψ3 hpd (hf_diff i j) hg2 hg_supp
      have hLHS : ∫ y, g y * potentialGenerator ψ (hEntry ψ (b i) (b j)) y ∂(potentialMeasure ψ) =
          ∫ y, (χ y) ^ 2 * (hEntry ψ (b i) (b j) y *
            potentialGenerator ψ (hEntry ψ (b i) (b j)) y) ∂(potentialMeasure ψ) :=
        integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only [g]; ring)
      have hgrad_g (y : E) :
          gradient g y =
            (χ y) ^ 2 • gradient (hEntry ψ (b i) (b j)) y +
              (2 * χ y * hEntry ψ (b i) (b j) y) • gradient χ y := by
        have hχ_fd : HasFDerivAt χ (InnerProductSpace.toDual ℝ E (gradient χ y)) y := by
          simpa [gradient] using (hχ2.differentiable (by norm_num) y).hasFDerivAt
        have hf_fd : HasFDerivAt (hEntry ψ (b i) (b j))
            (InnerProductSpace.toDual ℝ E (gradient (hEntry ψ (b i) (b j)) y)) y := by
          simpa [gradient] using ((hf_diff i j).differentiable (by norm_num) y).hasFDerivAt
        have hg_fd : HasFDerivAt g
            (((χ y) ^ 2) • InnerProductSpace.toDual ℝ E (gradient (hEntry ψ (b i) (b j)) y) +
              (2 * χ y * hEntry ψ (b i) (b j) y) •
                InnerProductSpace.toDual ℝ E (gradient χ y)) y := by
          convert (hχ_fd.pow 2).mul hf_fd using 1
          ext w; simp; ring
        apply ext_inner_right ℝ; intro w
        rw [inner_gradient_left, hg_fd.fderiv]
        simp [inner_add_left, inner_smul_left]
      have hpt_Γ (y : E) : potentialCarreDuChamp ψ (hEntry ψ (b i) (b j)) g y =
          (χ y) ^ 2 * potentialCarreDuChamp ψ (hEntry ψ (b i) (b j)) (hEntry ψ (b i) (b j)) y +
            2 * ((χ y * hEntry ψ (b i) (b j) y) *
              potentialCarreDuChamp ψ (hEntry ψ (b i) (b j)) χ y) := by
        rw [potentialCarreDuChamp_def, hgrad_g y, inner_add_right, inner_smul_right,
          inner_smul_right, ← potentialCarreDuChamp_def, ← potentialCarreDuChamp_def]
        ring
      have hint1 : Integrable (fun y ↦ (χ y) ^ 2 *
          potentialCarreDuChamp ψ (hEntry ψ (b i) (b j)) (hEntry ψ (b i) (b j)) y)
          (potentialMeasure ψ) := hint_d_ij k i j
      have hint2 : Integrable (fun y ↦ 2 * ((χ y * hEntry ψ (b i) (b j) y) *
          potentialCarreDuChamp ψ (hEntry ψ (b i) (b j)) χ y)) (potentialMeasure ψ) :=
        ((integrable_cutoff_mul (potentialMeasure ψ) hν_fin (hχ_c k) (hχ_s k)
          ((hf_diff i j).continuous.mul
            (continuous_inner_potentialHessianInv hψ2 hpd (hgr_ij_c i j)
              (hχ_grad_c k)))).const_mul 2).congr
          (ae_of_all _ fun y ↦ by
            dsimp only [χ]; simp only [Pi.mul_apply, ← potentialCarreDuChamp_def]; ring)
      rw [← hLHS, hibp]
      simp_rw [hpt_Γ]
      rw [integral_add hint1 hint2, integral_const_mul]; ring
    have hint_ij (i j : Fin (Module.finrank ℝ E)) : Integrable
        (fun y ↦ (χ y) ^ 2 * (hEntry ψ (b i) (b j) y *
          potentialGenerator ψ (hEntry ψ (b i) (b j)) y)) (potentialMeasure ψ) :=
      integrable_cutoff_sq_mul (potentialMeasure ψ) hν_fin (hχ_c k) (hχ_s k)
        ((hf_diff i j).continuous.mul (continuous_potentialGenerator hψ3 hpd (hf_diff i j)))
    have hsum_pde (y : E) :
        ∑ i, ∑ j, (hEntry ψ (b i) (b j) y *
            potentialGenerator ψ (hEntry ψ (b i) (b j)) y) =
          a2Pt V ψ y + q2Pt ψ y - (potentialHessian ψ y).hsNormSq := by
      have hpde (i j : Fin (Module.finrank ℝ E)) :
          hEntry ψ (b i) (b j) y * potentialGenerator ψ (hEntry ψ (b i) (b j)) y =
            hEntry ψ (b i) (b j) y * ⟪momentMeasureA V ψ y (b i), b j⟫ +
            hEntry ψ (b i) (b j) y * ⟪momentMeasureQ ψ y (b i), b j⟫ -
            hEntry ψ (b i) (b j) y ^ 2 := by
        have hma := chenKlartagPDE hK_open hU_open hKU0 hV_diff hψ hpd hbij hpush (b i) (b j) y
        have hgen : potentialGenerator ψ (hEntry ψ (b i) (b j)) y =
            ⟪momentMeasureA V ψ y (b i), b j⟫ + ⟪momentMeasureQ ψ y (b i), b j⟫ -
              hEntry ψ (b i) (b j) y := by
          have hma' : potentialGenerator ψ (hEntry ψ (b i) (b j)) y + hEntry ψ (b i) (b j) y =
              ⟪momentMeasureA V ψ y (b i), b j⟫ + ⟪momentMeasureQ ψ y (b i), b j⟫ := hma
          linarith
        rw [hgen]; ring
      simp_rw [hpde, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hA : ∑ i, ∑ j, hEntry ψ (b i) (b j) y * ⟪momentMeasureA V ψ y (b i), b j⟫ =
          a2Pt V ψ y := by
        rw [a2Pt, linearMap_trace_comp_eq_sum_inner' _ _ b]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hEntry, potentialHessian_isSymmetric hψ2 y (b i) (b j),
          real_inner_comm (momentMeasureA V ψ y (b i)) (b j)]
      have hQ : ∑ i, ∑ j, hEntry ψ (b i) (b j) y * ⟪momentMeasureQ ψ y (b i), b j⟫ = q2Pt ψ y := by
        rw [q2Pt, linearMap_trace_comp_eq_sum_inner' _ _ b]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hEntry, potentialHessian_isSymmetric hψ2 y (b i) (b j),
          real_inner_comm (momentMeasureQ ψ y (b i)) (b j)]
      have hH : ∑ i, ∑ j, hEntry ψ (b i) (b j) y ^ 2 = (potentialHessian ψ y).hsNormSq := by
        rw [(potentialHessian ψ y).hsNormSq_eq_sum_sq_basis b]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [hEntry]
        conv_lhs => arg 2; ext j; rw [real_inner_comm]
        exact b.sum_sq_inner_right (potentialHessian ψ y (b i))
      rw [hA, hQ, hH]
    have hsum_eq :
        ∫ y, (χ y) ^ 2 * (a2Pt V ψ y + q2Pt ψ y - (potentialHessian ψ y).hsNormSq)
            ∂(potentialMeasure ψ) =
          -(∫ y, (χ y) ^ 2 * d2Pt b ψ y ∂(potentialMeasure ψ)) -
            2 * ∑ i, ∑ j, ∫ y, (χ y * hEntry ψ (b i) (b j) y) *
              potentialCarreDuChamp ψ (hEntry ψ (b i) (b j)) χ y ∂(potentialMeasure ψ) := by
      have h1 :
          ∫ y, (χ y) ^ 2 * (a2Pt V ψ y + q2Pt ψ y - (potentialHessian ψ y).hsNormSq)
              ∂(potentialMeasure ψ) =
            ∑ i, ∑ j, ∫ y, (χ y) ^ 2 * (hEntry ψ (b i) (b j) y *
              potentialGenerator ψ (hEntry ψ (b i) (b j)) y) ∂(potentialMeasure ψ) := by
        simp_rw [← hsum_pde, Finset.mul_sum]
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
        exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint_ij i j
      rw [h1]
      simp_rw [hibp_ij, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
      rw [hsum_d_ij k]
    have haq : Integrable (fun y ↦ (χ y) ^ 2 * (a2Pt V ψ y + q2Pt ψ y)) (potentialMeasure ψ) :=
      integrable_cutoff_sq_mul (potentialMeasure ψ) hν_fin (hχ_c k) (hχ_s k) (ha_cont.add hq_cont)
    have hh : Integrable (fun y ↦ (χ y) ^ 2 * (potentialHessian ψ y).hsNormSq)
        (potentialMeasure ψ) :=
      integrable_cutoff_sq_mul (potentialMeasure ψ) hν_fin (hχ_c k) (hχ_s k) hhs_cont
    have hd : Integrable (fun y ↦ (χ y) ^ 2 * d2Pt b ψ y) (potentialMeasure ψ) :=
      integrable_cutoff_sq_mul (potentialMeasure ψ) hν_fin (hχ_c k) (hχ_s k) hd_cont
    have hpt1 : (fun y ↦ (χ y) ^ 2 * (a2Pt V ψ y + q2Pt ψ y - (potentialHessian ψ y).hsNormSq)) =
        fun y ↦ (χ y) ^ 2 * (a2Pt V ψ y + q2Pt ψ y) -
          (χ y) ^ 2 * (potentialHessian ψ y).hsNormSq := funext fun y ↦ by ring
    have hpt2 : (fun y ↦ (χ y) ^ 2 * (d2Pt b ψ y + a2Pt V ψ y + q2Pt ψ y)) =
        fun y ↦ (χ y) ^ 2 * d2Pt b ψ y +
          (χ y) ^ 2 * (a2Pt V ψ y + q2Pt ψ y) := funext fun y ↦ by ring
    rw [hpt1, integral_sub haq hh] at hsum_eq
    rw [hpt2, integral_add hd haq]
    linarith
  let errTerm : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℕ → ℝ := fun i j k ↦
    ∫ y, (hEntry ψ (b i) (b j) y) ^ 2 *
      potentialCarreDuChamp ψ (momentMeasureCutoff k) (momentMeasureCutoff k) y
        ∂(potentialMeasure ψ)
  have herr_tend (i j : Fin (Module.finrank ℝ E)) :
      Tendsto (errTerm i j) atTop (𝓝 0) :=
    tendsto_integral_mul_sq_potentialCarreDuChamp_momentMeasureCutoff hK_open hK_bdd
      (hV_diff.continuousOn.mono hKU) hψ2 hpd hbij hpush
      (hf_diff i j).continuous.aestronglyMeasurable (hf_le i j)
  have hsum_err_tend : Tendsto (fun k ↦ ∑ i, ∑ j, errTerm i j k) atTop (𝓝 0) :=
    tendsto_finset_sum_univ Finset.univ fun i _ ↦
      tendsto_finset_sum_univ Finset.univ fun j _ ↦ herr_tend i j
  have herr_bound (i j : Fin (Module.finrank ℝ E)) (k : ℕ) {η : ℝ} (hη : 0 < η) :
      2 * |∫ y, (momentMeasureCutoff k y * hEntry ψ (b i) (b j) y) *
          potentialCarreDuChamp ψ (hEntry ψ (b i) (b j)) (momentMeasureCutoff k) y
            ∂(potentialMeasure ψ)| ≤
        η * ∫ y, (momentMeasureCutoff k y) ^ 2 *
            potentialCarreDuChamp ψ (hEntry ψ (b i) (b j)) (hEntry ψ (b i) (b j)) y
              ∂(potentialMeasure ψ) +
          η⁻¹ * errTerm i j k := by
    let χ := (momentMeasureCutoff k : E → ℝ)
    let f := hEntry ψ (b i) (b j)
    have hint1 : Integrable (fun y ↦ (χ y) ^ 2 * potentialCarreDuChamp ψ f f y)
        (potentialMeasure ψ) := hint_d_ij k i j
    have hint2 : Integrable (fun y ↦ (f y) ^ 2 * potentialCarreDuChamp ψ χ χ y)
        (potentialMeasure ψ) := by
      have hc := ((hf_diff i j).continuous.pow 2).mul
        (continuous_inner_potentialHessianInv hψ2 hpd (hχ_grad_c k) (hχ_grad_c k))
      have hs : HasCompactSupport (fun y ↦ (f y) ^ 2 * potentialCarreDuChamp ψ χ χ y) :=
        HasCompactSupport.of_support_subset_isCompact (hχ_s k).isCompact fun y hy ↦ by
          by_contra hny
          have h0 : gradient χ y = 0 := by rw [gradient, fderiv_of_notMem_tsupport ℝ hny, map_zero]
          simp [potentialCarreDuChamp_def, h0] at hy
      obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hc
      exact Integrable.of_bound hc.aestronglyMeasurable B (ae_of_all _ hB)
    have hint_abs : Integrable (fun y ↦ |(χ y * f y) * potentialCarreDuChamp ψ f χ y|)
        (potentialMeasure ψ) :=
      (integrable_cutoff_mul (potentialMeasure ψ) hν_fin (hχ_c k) (hχ_s k)
        ((hf_diff i j).continuous.mul (continuous_inner_potentialHessianInv hψ2 hpd
          (hgr_ij_c i j) (hχ_grad_c k)))).abs.congr
        (ae_of_all _ fun y ↦ by
          dsimp only [f, χ]; simp only [Pi.mul_apply, ← potentialCarreDuChamp_def, mul_assoc])
    have hpw_le (y : E) : 2 * |(χ y * f y) * potentialCarreDuChamp ψ f χ y| ≤
        η * ((χ y) ^ 2 * potentialCarreDuChamp ψ f f y) +
          η⁻¹ * ((f y) ^ 2 * potentialCarreDuChamp ψ χ χ y) := by
      have h := two_abs_mul_inner_Hinv_le hψ2 (hpd y) hη (f y) (χ y • gradient f y) (gradient χ y)
      have hlhs : |(χ y * f y) * potentialCarreDuChamp ψ f χ y| =
          |f y * ⟪potentialHessianInv ψ y (χ y • gradient f y), gradient χ y⟫| := by
        rw [map_smul, inner_smul_left, RCLike.conj_to_real, potentialCarreDuChamp_def]
        congr 1; ring
      have hr1 : ⟪potentialHessianInv ψ y (χ y • gradient f y), χ y • gradient f y⟫ =
          (χ y) ^ 2 * potentialCarreDuChamp ψ f f y := by
        rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          potentialCarreDuChamp_def]; ring
      rw [← hlhs, hr1, ← potentialCarreDuChamp_def] at h
      exact h
    have hint_le := integral_mono (hint_abs.const_mul 2)
      ((hint1.const_mul η).add (hint2.const_mul η⁻¹)) hpw_le
    dsimp only [Pi.add_apply] at hint_le
    rw [integral_const_mul, integral_add (hint1.const_mul η) (hint2.const_mul η⁻¹),
      integral_const_mul, integral_const_mul] at hint_le
    exact (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity)).trans hint_le
  have herr_sum_le (k : ℕ) {η : ℝ} (hη : 0 < η) :
      2 * |∑ i, ∑ j, ∫ y, (momentMeasureCutoff k y * hEntry ψ (b i) (b j) y) *
          potentialCarreDuChamp ψ (hEntry ψ (b i) (b j)) (momentMeasureCutoff k) y
            ∂(potentialMeasure ψ)| ≤
        η * ∫ y, (momentMeasureCutoff k y) ^ 2 * d2Pt b ψ y ∂(potentialMeasure ψ) +
          η⁻¹ * ∑ i, ∑ j, errTerm i j k := by
    have htri : |∑ i, ∑ j, ∫ y, (momentMeasureCutoff k y * hEntry ψ (b i) (b j) y) *
          potentialCarreDuChamp ψ (hEntry ψ (b i) (b j)) (momentMeasureCutoff k) y
            ∂(potentialMeasure ψ)| ≤
        ∑ i, ∑ j, |∫ y, (momentMeasureCutoff k y * hEntry ψ (b i) (b j) y) *
          potentialCarreDuChamp ψ (hEntry ψ (b i) (b j)) (momentMeasureCutoff k) y
            ∂(potentialMeasure ψ)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
    calc 2 * |∑ i, ∑ j, _|
        ≤ ∑ i, ∑ j, 2 * |∫ y, (momentMeasureCutoff k y * hEntry ψ (b i) (b j) y) *
            potentialCarreDuChamp ψ (hEntry ψ (b i) (b j)) (momentMeasureCutoff k) y
              ∂(potentialMeasure ψ)| :=
          (mul_le_mul_of_nonneg_left htri (by positivity)).trans_eq
            (by simp_rw [Finset.mul_sum])
      _ ≤ ∑ i, ∑ j, (η * ∫ y, (momentMeasureCutoff k y) ^ 2 *
              potentialCarreDuChamp ψ (hEntry ψ (b i) (b j)) (hEntry ψ (b i) (b j)) y
                ∂(potentialMeasure ψ) +
            η⁻¹ * errTerm i j k) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ herr_bound i j k hη
      _ = η * ∫ y, (momentMeasureCutoff k y) ^ 2 * d2Pt b ψ y ∂(potentialMeasure ψ) +
            η⁻¹ * ∑ i, ∑ j, errTerm i j k := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_d_ij k]
  have hsum_err_unif : ∃ E₀ : ℝ, 0 ≤ E₀ ∧ ∀ k : ℕ,
      2 * ∑ i, ∑ j, errTerm i j k ≤ E₀ := by
    obtain ⟨E₀, hE₀⟩ := (hsum_err_tend.const_mul 2).bddAbove_range
    refine ⟨max E₀ 0, le_max_right _ _, fun k ↦ (hE₀ ⟨k, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨E₀, _, hE₀⟩ := hsum_err_unif
  have hunif_int (k : ℕ) :
      ∫ y, (momentMeasureCutoff k y) ^ 2 * (d2Pt b ψ y + a2Pt V ψ y + q2Pt ψ y)
          ∂(potentialMeasure ψ) ≤
        2 * ∫ y, (potentialHessian ψ y).hsNormSq ∂(potentialMeasure ψ) + 2 * E₀ := by
    have h1 := hcutoff_eq k
    have h_err := herr_sum_le k (by norm_num : (0 : ℝ) < 1 / 2)
    rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at h_err
    have hneg : -(2 * ∑ i, ∑ j, ∫ y, (momentMeasureCutoff k y * hEntry ψ (b i) (b j) y) *
          potentialCarreDuChamp ψ (hEntry ψ (b i) (b j)) (momentMeasureCutoff k) y
            ∂(potentialMeasure ψ)) ≤
        (1 / 2 : ℝ) * ∫ y, (momentMeasureCutoff k y) ^ 2 * d2Pt b ψ y ∂(potentialMeasure ψ) +
          2 * ∑ i, ∑ j, errTerm i j k := by
      have habs : |2 * ∑ i, ∑ j, ∫ y, (momentMeasureCutoff k y * hEntry ψ (b i) (b j) y) *
            potentialCarreDuChamp ψ (hEntry ψ (b i) (b j)) (momentMeasureCutoff k) y
              ∂(potentialMeasure ψ)| ≤
          (1 / 2 : ℝ) * ∫ y, (momentMeasureCutoff k y) ^ 2 * d2Pt b ψ y ∂(potentialMeasure ψ) +
            2 * ∑ i, ∑ j, errTerm i j k := by
        rwa [abs_mul, abs_of_pos two_pos]
      linarith [(abs_le.mp habs).1]
    have hd_le_sum :
        ∫ y, (momentMeasureCutoff k y) ^ 2 * d2Pt b ψ y ∂(potentialMeasure ψ) ≤
          ∫ y, (momentMeasureCutoff k y) ^ 2 * (d2Pt b ψ y + a2Pt V ψ y + q2Pt ψ y)
            ∂(potentialMeasure ψ) := by
      refine integral_mono
        (integrable_cutoff_sq_mul (potentialMeasure ψ) hν_fin (hχ_c k) (hχ_s k) hd_cont)
        (integrable_cutoff_sq_mul (potentialMeasure ψ) hν_fin (hχ_c k) (hχ_s k)
          ((hd_cont.add ha_cont).add hq_cont))
        fun y ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hq_nn : 0 ≤ q2Pt ψ y := (hpw y).2.1.trans (hpw y).2.2
      linarith [(hpw y).1]
    have hhs_k :
        ∫ y, (momentMeasureCutoff k y) ^ 2 * (potentialHessian ψ y).hsNormSq
            ∂(potentialMeasure ψ) ≤
          ∫ y, (potentialHessian ψ y).hsNormSq ∂(potentialMeasure ψ) := by
      have hint_k : Integrable
          (fun y ↦ (momentMeasureCutoff k y) ^ 2 * (potentialHessian ψ y).hsNormSq)
          (potentialMeasure ψ) :=
        hhs_int.bdd_mul ((hχ_c k).pow 2).aestronglyMeasurable
          (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hχ2_le k y)
      refine integral_mono hint_k hhs_int fun y ↦ ?_
      exact (mul_le_mul_of_nonneg_right (hχ2_le k y) (LinearMap.hsNormSq_nonneg _)).trans_eq
        (one_mul _)
    linarith [hE₀ k]
  let totPt : E → ℝ := fun y ↦ d2Pt b ψ y + a2Pt V ψ y + q2Pt ψ y
  have htot_nn (y : E) : 0 ≤ totPt y := by
    have := (hpw y).2.1.trans (hpw y).2.2
    linarith [(hpw y).1, (hpw y).2.1]
  have htot_cont : Continuous totPt := (hd_cont.add ha_cont).add hq_cont
  have htot_lint : ∫⁻ y, ENNReal.ofReal (totPt y) ∂(potentialMeasure ψ) < ⊤ := by
    let F : ℕ → E → ℝ≥0∞ := fun k y ↦ ENNReal.ofReal ((momentMeasureCutoff k y) ^ 2 * totPt y)
    have hF_meas (k : ℕ) : Measurable (F k) :=
      (((hχ_c k).pow 2).mul htot_cont).measurable.ennreal_ofReal
    have hF_lim (y : E) : ENNReal.ofReal (totPt y) = liminf (fun k ↦ F k y) atTop := by
      have ht : Tendsto (fun k ↦ F k y) atTop (𝓝 (ENNReal.ofReal (totPt y))) := by
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        simpa using ((tendsto_momentMeasureCutoff y).pow 2).mul_const (totPt y)
      exact ht.liminf_eq.symm
    have hfat : ∫⁻ y, liminf (fun k ↦ F k y) atTop ∂(potentialMeasure ψ) ≤
        liminf (fun k ↦ ∫⁻ y, F k y ∂(potentialMeasure ψ)) atTop :=
      lintegral_liminf_le hF_meas
    simp_rw [← hF_lim] at hfat
    let B := 2 * ∫ y, (potentialHessian ψ y).hsNormSq ∂(potentialMeasure ψ) + 2 * E₀
    have hFk_le (k : ℕ) : ∫⁻ y, F k y ∂(potentialMeasure ψ) ≤ ENNReal.ofReal B := by
      have hint_k : Integrable (fun y ↦ (momentMeasureCutoff k y) ^ 2 * totPt y)
          (potentialMeasure ψ) :=
        integrable_cutoff_sq_mul (potentialMeasure ψ) hν_fin (hχ_c k) (hχ_s k) htot_cont
      rw [← ofReal_integral_eq_lintegral_ofReal hint_k (ae_of_all _ fun y ↦
        mul_nonneg (sq_nonneg _) (htot_nn y))]
      exact ENNReal.ofReal_le_ofReal (hunif_int k)
    have hlim : liminf (fun k ↦ ∫⁻ y, F k y ∂(potentialMeasure ψ)) atTop ≤ ENNReal.ofReal B :=
      liminf_le_of_frequently_le' ((Eventually.of_forall hFk_le).frequently)
    exact (hfat.trans hlim).trans_lt ENNReal.ofReal_lt_top
  have htot_int : Integrable totPt (potentialMeasure ψ) :=
    ⟨htot_cont.aestronglyMeasurable, by
      simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (htot_nn _)] using htot_lint⟩
  have hd_int : Integrable (d2Pt b ψ) (potentialMeasure ψ) :=
    htot_int.mono' hd_cont.aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (hpw y).2.1]
      have hq_nn : 0 ≤ q2Pt ψ y := (hpw y).2.1.trans (hpw y).2.2
      linarith [(hpw y).1])
  have ha_int : Integrable (a2Pt V ψ) (potentialMeasure ψ) :=
    htot_int.mono' ha_cont.aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (hpw y).1]
      have hq_nn : 0 ≤ q2Pt ψ y := (hpw y).2.1.trans (hpw y).2.2
      linarith [(hpw y).2.1])
  have hq_int : Integrable (q2Pt ψ) (potentialMeasure ψ) :=
    htot_int.mono' hq_cont.aestronglyMeasurable (ae_of_all _ fun y ↦ by
      have hq_nn : 0 ≤ q2Pt ψ y := (hpw y).2.1.trans (hpw y).2.2
      rw [Real.norm_of_nonneg hq_nn]
      linarith [(hpw y).1, (hpw y).2.1])
  have hd_ij_int (i j : Fin (Module.finrank ℝ E)) :
      Integrable (fun y ↦ potentialCarreDuChamp ψ (hEntry ψ (b i) (b j))
        (hEntry ψ (b i) (b j)) y) (potentialMeasure ψ) := by
    have hc := continuous_inner_potentialHessianInv hψ2 hpd (hgr_ij_c i j) (hgr_ij_c i j)
    refine hd_int.mono' hc.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    have hnn := potentialCarreDuChamp_self_nonneg hψ2 (hpd y) (hEntry ψ (b i) (b j))
    rw [Real.norm_of_nonneg hnn, d2Pt]
    exact (Finset.single_le_sum (fun j' _ ↦
        potentialCarreDuChamp_self_nonneg hψ2 (hpd y) (hEntry ψ (b i) (b j')))
      (Finset.mem_univ j)).trans (Finset.single_le_sum (fun i' _ ↦
        Finset.sum_nonneg fun j' _ ↦
          potentialCarreDuChamp_self_nonneg hψ2 (hpd y) (hEntry ψ (b i') (b j')))
      (Finset.mem_univ i))
  have htot_lim :
      Tendsto (fun k : ℕ ↦ ∫ y, (momentMeasureCutoff k y) ^ 2 * totPt y ∂(potentialMeasure ψ))
        atTop (𝓝 (∫ y, totPt y ∂(potentialMeasure ψ))) := by
    refine tendsto_integral_of_dominated_convergence totPt
      (fun k ↦ (((hχ_c k).pow 2).mul htot_cont).aestronglyMeasurable) htot_int
      (fun k ↦ ae_of_all _ fun y ↦ ?_)
      (ae_of_all _ fun y ↦ by simpa using ((tendsto_momentMeasureCutoff y).pow 2).mul_const _)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (htot_nn y))]
    exact (mul_le_mul_of_nonneg_right (hχ2_le k y) (htot_nn y)).trans_eq (one_mul _)
  have hhs_lim :
      Tendsto (fun k : ℕ ↦ ∫ y, (momentMeasureCutoff k y) ^ 2 * (potentialHessian ψ y).hsNormSq
          ∂(potentialMeasure ψ))
        atTop (𝓝 (∫ y, (potentialHessian ψ y).hsNormSq ∂(potentialMeasure ψ))) := by
    refine tendsto_integral_of_dominated_convergence (fun y ↦ (potentialHessian ψ y).hsNormSq)
      (fun k ↦ (((hχ_c k).pow 2).mul hhs_cont).aestronglyMeasurable) hhs_int
      (fun k ↦ ae_of_all _ fun y ↦ ?_)
      (ae_of_all _ fun y ↦ by simpa using ((tendsto_momentMeasureCutoff y).pow 2).mul_const _)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (LinearMap.hsNormSq_nonneg _))]
    exact (mul_le_mul_of_nonneg_right (hχ2_le k y) (LinearMap.hsNormSq_nonneg _)).trans_eq
      (one_mul _)
  have hdiff_tend :
      Tendsto (fun k : ℕ ↦
        (∫ y, (momentMeasureCutoff k y) ^ 2 * (potentialHessian ψ y).hsNormSq
            ∂(potentialMeasure ψ)) -
          ∫ y, (momentMeasureCutoff k y) ^ 2 * totPt y ∂(potentialMeasure ψ))
        atTop (𝓝 ((∫ y, (potentialHessian ψ y).hsNormSq ∂(potentialMeasure ψ)) -
          ∫ y, totPt y ∂(potentialMeasure ψ))) :=
    hhs_lim.sub htot_lim
  have heq_eta {η : ℝ} (hη : 0 < η) :
      |(∫ y, (potentialHessian ψ y).hsNormSq ∂(potentialMeasure ψ)) -
          ∫ y, totPt y ∂(potentialMeasure ψ)| ≤
        η * ∫ y, d2Pt b ψ y ∂(potentialMeasure ψ) := by
    let errSeq : ℕ → ℝ := fun k ↦
      η * ∫ y, d2Pt b ψ y ∂(potentialMeasure ψ) + η⁻¹ * ∑ i, ∑ j, errTerm i j k
    have herr_lim : Tendsto errSeq atTop
        (𝓝 (η * ∫ y, d2Pt b ψ y ∂(potentialMeasure ψ))) := by
      simpa [errSeq] using tendsto_const_nhds.add (hsum_err_tend.const_mul η⁻¹)
    refine le_of_tendsto_of_tendsto hdiff_tend.abs herr_lim (Eventually.of_forall fun k ↦ ?_)
    dsimp only [errSeq]
    have hdiff_k :
        (∫ y, (momentMeasureCutoff k y) ^ 2 * (potentialHessian ψ y).hsNormSq
            ∂(potentialMeasure ψ)) -
          ∫ y, (momentMeasureCutoff k y) ^ 2 * totPt y ∂(potentialMeasure ψ) =
        2 * ∑ i, ∑ j, ∫ y, (momentMeasureCutoff k y * hEntry ψ (b i) (b j) y) *
          potentialCarreDuChamp ψ (hEntry ψ (b i) (b j)) (momentMeasureCutoff k) y
            ∂(potentialMeasure ψ) := by
      have := hcutoff_eq k; change _ = _ - _ at this; linarith
    rw [hdiff_k, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hd_le :
        ∫ y, (momentMeasureCutoff k y) ^ 2 * d2Pt b ψ y ∂(potentialMeasure ψ) ≤
          ∫ y, d2Pt b ψ y ∂(potentialMeasure ψ) := by
      have hint_kd : Integrable (fun y ↦ (momentMeasureCutoff k y) ^ 2 * d2Pt b ψ y)
          (potentialMeasure ψ) :=
        hd_int.bdd_mul ((hχ_c k).pow 2).aestronglyMeasurable
          (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hχ2_le k y)
      refine integral_mono hint_kd hd_int fun y ↦ ?_
      exact (mul_le_mul_of_nonneg_right (hχ2_le k y) (hpw y).2.1).trans_eq (one_mul _)
    exact (herr_sum_le k hη).trans (add_le_add (mul_le_mul_of_nonneg_left hd_le hη.le) le_rfl)
  have hdiff_zero : (∫ y, (potentialHessian ψ y).hsNormSq ∂(potentialMeasure ψ)) -
      ∫ y, totPt y ∂(potentialMeasure ψ) = 0 := by
    by_contra hne
    have hpos : 0 < |(∫ y, (potentialHessian ψ y).hsNormSq ∂(potentialMeasure ψ)) -
        ∫ y, totPt y ∂(potentialMeasure ψ)| := abs_pos.mpr hne
    have hD_nn : 0 ≤ ∫ y, d2Pt b ψ y ∂(potentialMeasure ψ) :=
      integral_nonneg fun y ↦ (hpw y).2.1
    let η : ℝ := |(∫ y, (potentialHessian ψ y).hsNormSq ∂(potentialMeasure ψ)) -
        ∫ y, totPt y ∂(potentialMeasure ψ)| /
      (2 * ((∫ y, d2Pt b ψ y ∂(potentialMeasure ψ)) + 1))
    have hη : 0 < η := div_pos hpos (by positivity)
    have hlt := heq_eta hη
    have : η * ∫ y, d2Pt b ψ y ∂(potentialMeasure ψ) <
        |(∫ y, (potentialHessian ψ y).hsNormSq ∂(potentialMeasure ψ)) -
          ∫ y, totPt y ∂(potentialMeasure ψ)| := by
      dsimp only [η]
      calc (|(∫ y, (potentialHessian ψ y).hsNormSq ∂(potentialMeasure ψ)) -
              ∫ y, totPt y ∂(potentialMeasure ψ)| /
              (2 * ((∫ y, d2Pt b ψ y ∂(potentialMeasure ψ)) + 1))) *
            ∫ y, d2Pt b ψ y ∂(potentialMeasure ψ)
          < (|(∫ y, (potentialHessian ψ y).hsNormSq ∂(potentialMeasure ψ)) -
              ∫ y, totPt y ∂(potentialMeasure ψ)| /
              (2 * ((∫ y, d2Pt b ψ y ∂(potentialMeasure ψ)) + 1))) *
              (2 * ((∫ y, d2Pt b ψ y ∂(potentialMeasure ψ)) + 1)) := by
            refine mul_lt_mul_of_pos_left (by linarith) (div_pos hpos (by positivity))
        _ = _ := by field_simp
    linarith
  have htot_split : ∫ y, totPt y ∂(potentialMeasure ψ) =
      (∫ y, d2Pt b ψ y ∂(potentialMeasure ψ)) + (∫ y, a2Pt V ψ y ∂(potentialMeasure ψ)) +
        (∫ y, q2Pt ψ y ∂(potentialMeasure ψ)) := by
    have hda : Integrable (fun y ↦ d2Pt b ψ y + a2Pt V ψ y) (potentialMeasure ψ) :=
      hd_int.add ha_int
    dsimp only [totPt]
    rw [integral_add hda hq_int, integral_add hd_int ha_int]
  have hd_sum : ∫ y, d2Pt b ψ y ∂(potentialMeasure ψ) = ∑ i, ∑ j, ∫ y, potentialCarreDuChamp ψ
      (fun z ↦ ⟪potentialHessian ψ z (b i), b j⟫)
      (fun z ↦ ⟪potentialHessian ψ z (b i), b j⟫) y ∂(potentialMeasure ψ) := by
    simp only [d2Pt]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hd_ij_int i j]
    exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hd_ij_int i j
  refine ⟨hhs_int, hd_ij_int, ha_int, hq_int, ?_, integral_nonneg fun y ↦ (hpw y).1, ?_⟩
  · dsimp only [a2Pt, q2Pt] at htot_split
    rw [← hd_sum, ← htot_split]
    linarith [hdiff_zero]
  · rw [← hd_sum]; exact integral_mono hd_int hq_int fun y ↦ (hpw y).2.2

/-- **Global anisotropic moment-measure energy bound**: under the moment-map hypotheses for a
bounded open set $K$, open $U \supseteq \overline{K}$, convex $V \in C^2(U)$, and $C^4$ potential
$\psi$ with $\nabla^2\psi \succ 0$ bounded in operator norm,
$$\int_E \|\nabla^2\psi(y)\|_{\mathrm{HS}}^2\,\mathrm{d}\nu_\psi(y) \le
  2\,\|\Sigma_\mu\|_{\mathrm{HS}}^2.$$ -/
theorem momentMeasure_energy_le {K U : Set E} {V ψ : E → ℝ} {μ : Measure E} {M_H : ℝ}
    (hK_open : IsOpen K) (hK_bdd : Bornology.IsBounded K)
    (hU_open : IsOpen U) (hKU : closure K ⊆ U)
    (hV_conv : ConvexOn ℝ U V) (hV_diff : ContDiffOn ℝ 2 V U)
    (hψ : ContDiff ℝ 4 ψ) (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫)
    (hH_bdd : ∀ y : E, ‖fderiv ℝ (gradient ψ) y‖ ≤ M_H)
    (hprob : IsProbabilityMeasure (potentialMeasure ψ))
    (hbij : BijOn (gradient ψ) univ K)
    (hpush : (potentialMeasure ψ).map (gradient ψ) = μ)
    (hμ_eq : μ = (volume.restrict K).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))) :
    ∫ y, (potentialHessian ψ y).hsNormSq ∂(potentialMeasure ψ) ≤
      2 * (measureCovarianceOp μ).hsNormSq := by
  let b := stdOrthonormalBasis ℝ E
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  obtain ⟨_, hd_ij_int, _, _, hN_eq, hA_nn, hDQ⟩ := momentMeasure_energy_identity hK_open hK_bdd
    hU_open hKU hV_conv hV_diff hψ hpd hH_bdd hprob hbij (hpush.trans hμ_eq)
  let M₀ := max M_H 0
  have hf_le (i j : Fin (Module.finrank ℝ E)) (y : E) : |hEntry ψ (b i) (b j) y| ≤ M₀ := by
    rw [hEntry, potentialHessian_apply]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hnb : ‖b i‖ = 1 := b.orthonormal.1 i
    have hnb' : ‖b j‖ = 1 := b.orthonormal.1 j
    calc ‖fderiv ℝ (gradient ψ) y (b i)‖ * ‖b j‖
        ≤ (‖fderiv ℝ (gradient ψ) y‖ * ‖b i‖) * ‖b j‖ :=
          mul_le_mul_of_nonneg_right ((fderiv ℝ (gradient ψ) y).le_opNorm _) (norm_nonneg _)
      _ ≤ M₀ := by rw [hnb, hnb', mul_one, mul_one]; exact (hH_bdd y).trans (le_max_left _ _)
  have hf_mem (i j : Fin (Module.finrank ℝ E)) :
      MemLp (hEntry ψ (b i) (b j)) 2 (potentialMeasure ψ) :=
    MemLp.of_bound (contDiff_hEntry (k := 2) hψ (b i) (b j)).continuous.aestronglyMeasurable
      M₀ (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hf_le i j y)
  have hbl_ij (i j : Fin (Module.finrank ℝ E)) :
      variance (hEntry ψ (b i) (b j)) (potentialMeasure ψ) ≤
        ∫ y, potentialCarreDuChamp ψ (hEntry ψ (b i) (b j)) (hEntry ψ (b i) (b j)) y
          ∂(potentialMeasure ψ) :=
    variance_le_integral_potentialCarreDuChamp (χ := momentMeasureCutoff) hψ2 (fun y v ↦ hpd y v)
      hprob (contDiff_hEntry (k := 2) hψ (b i) (b j)) (hf_mem i j) (hd_ij_int i j)
      (fun k ↦ contDiff_momentMeasureCutoff k) hasCompactSupport_momentMeasureCutoff
      (fun k y ↦ by rw [abs_of_nonneg (momentMeasureCutoff_nonneg k y)]
                    exact momentMeasureCutoff_le_one k y)
      tendsto_momentMeasureCutoff
      (tendsto_integral_mul_sq_potentialCarreDuChamp_momentMeasureCutoff hK_open hK_bdd
        (hV_diff.continuousOn.mono hKU) hψ2 hpd hbij (hpush.trans hμ_eq)
        (contDiff_hEntry (k := 2) hψ (b i) (b j)).continuous.aestronglyMeasurable (hf_le i j))
  have hmean_ij (i j : Fin (Module.finrank ℝ E)) :
      ∫ y, hEntry ψ (b i) (b j) y ∂(potentialMeasure ψ) = ⟪measureCovarianceOp μ (b i), b j⟫ := by
    have hcov := integral_potentialHessian_eq_measureCovarianceOp hK_bdd hψ2 hH_bdd hprob
      hbij.mapsTo hpush (b i)
    have hint_Hi : Integrable (fun y ↦ potentialHessian ψ y (b i)) (potentialMeasure ψ) := by
      have hc : Continuous (fun y ↦ potentialHessian ψ y (b i)) :=
        ((contDiff_gradient_of_succ hψ2).continuous_fderiv one_ne_zero).clm_apply continuous_const
      refine Integrable.of_bound hc.aestronglyMeasurable M₀ (ae_of_all _ fun y ↦ ?_)
      rw [potentialHessian_apply]
      exact ((fderiv ℝ (gradient ψ) y).le_opNorm _).trans
        (by rw [b.orthonormal.1 i, mul_one]; exact (hH_bdd y).trans (le_max_left _ _))
    have hcomm := (innerSL ℝ (b j)).integral_comp_comm hint_Hi
    simp only [innerSL_apply_apply] at hcomm
    have heq : (fun y ↦ hEntry ψ (b i) (b j) y) = fun y ↦ ⟪b j, potentialHessian ψ y (b i)⟫ :=
      funext fun y ↦ by rw [hEntry, real_inner_comm]
    rw [heq, hcomm, hcov, real_inner_comm]
  have hN_sub :
      (∫ y, (potentialHessian ψ y).hsNormSq ∂(potentialMeasure ψ)) -
          (measureCovarianceOp μ).hsNormSq ≤
        ∑ i, ∑ j, ∫ y, potentialCarreDuChamp ψ (hEntry ψ (b i) (b j))
          (hEntry ψ (b i) (b j)) y ∂(potentialMeasure ψ) := by
    have hsum_var :
        ∑ i, ∑ j, variance (hEntry ψ (b i) (b j)) (potentialMeasure ψ) =
          (∫ y, (potentialHessian ψ y).hsNormSq ∂(potentialMeasure ψ)) -
            (measureCovarianceOp μ).hsNormSq := by
      have hvar_eq (i j : Fin (Module.finrank ℝ E)) :
          variance (hEntry ψ (b i) (b j)) (potentialMeasure ψ) =
            (∫ y, hEntry ψ (b i) (b j) y ^ 2 ∂(potentialMeasure ψ)) -
              ⟪measureCovarianceOp μ (b i), b j⟫ ^ 2 := by
        rw [variance_eq_sub (hf_mem i j), hmean_ij i j]; rfl
      simp_rw [hvar_eq, Finset.sum_sub_distrib]
      have h1 : ∑ i, ∑ j, ∫ y, hEntry ψ (b i) (b j) y ^ 2 ∂(potentialMeasure ψ) =
          ∫ y, (potentialHessian ψ y).hsNormSq ∂(potentialMeasure ψ) := by
        have hint_sq (i j : Fin (Module.finrank ℝ E)) :
            Integrable (fun y ↦ hEntry ψ (b i) (b j) y ^ 2) (potentialMeasure ψ) :=
          (hf_mem i j).integrable_sq
        have hsum_in :
            ∑ i, ∑ j, ∫ y, hEntry ψ (b i) (b j) y ^ 2 ∂(potentialMeasure ψ) =
              ∫ y, ∑ i, ∑ j, hEntry ψ (b i) (b j) y ^ 2 ∂(potentialMeasure ψ) := by
          simp_rw [← integral_finsetSum _ fun j _ ↦ hint_sq _ j]
          exact (integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_sq i j).symm
        rw [hsum_in]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [(potentialHessian ψ y).hsNormSq_eq_sum_sq_basis b]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [hEntry]
        conv_lhs => arg 2; ext j; rw [real_inner_comm]
        exact b.sum_sq_inner_right (potentialHessian ψ y (b i))
      have h2 : ∑ i, ∑ j, ⟪measureCovarianceOp μ (b i), b j⟫ ^ 2 =
          (measureCovarianceOp μ).hsNormSq := by
        rw [(measureCovarianceOp μ).hsNormSq_eq_sum_sq_basis b]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        conv_lhs => arg 2; ext j; rw [real_inner_comm]
        exact b.sum_sq_inner_right (measureCovarianceOp μ (b i))
      rw [h1, h2]
    rw [← hsum_var]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hbl_ij i j
  dsimp only [b] at hN_sub
  simp_rw [hEntry_eq_fun] at hN_sub
  linarith [hN_eq, hA_nn, hDQ, hN_sub]

/-- **Moment-measure Stein-kernel existence and Hilbert–Schmidt energy bound**:
under the moment-map hypotheses for $(K, U, V, \psi, \mu)$, `momentSteinKernel ψ` is a Stein kernel
for $\mu$ satisfying $\int_E \|\tau_M(x)\|_{\mathrm{HS}}^2\,\mathrm{d}\mu(x) \le
2\|\Sigma_\mu\|_{\mathrm{HS}}^2$. -/
theorem momentMeasure_steinKernel_energy_le {K U : Set E} {V ψ : E → ℝ} {μ : Measure E} {M_H : ℝ}
    (hK_open : IsOpen K) (hK_bdd : Bornology.IsBounded K) (hU_open : IsOpen U)
    (hKU : closure K ⊆ U) (hV_conv : ConvexOn ℝ U V) (hV_diff : ContDiffOn ℝ 2 V U)
    (hψ : ContDiff ℝ 4 ψ) (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫)
    (hH_bdd : ∀ y : E, ‖fderiv ℝ (gradient ψ) y‖ ≤ M_H)
    (hprob : IsProbabilityMeasure (potentialMeasure ψ)) (hbij : BijOn (gradient ψ) univ K)
    (hpush : (potentialMeasure ψ).map (gradient ψ) = μ)
    (hμ_eq : μ = (volume.restrict K).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))) :
    IsSteinKernel μ (momentSteinKernel ψ) ∧
      ∫ x, (momentSteinKernel ψ x).hsNormSq ∂μ ≤ 2 * (measureCovarianceOp μ).hsNormSq := by
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  refine ⟨isSteinKernel_momentSteinKernel hK_bdd hψ2 hpd hH_bdd hprob hbij hpush, ?_⟩
  rw [integral_hsNormSq_momentSteinKernel hψ2 hpd hpush]
  exact momentMeasure_energy_le hK_open hK_bdd hU_open hKU hV_conv hV_diff hψ hpd hH_bdd hprob
    hbij hpush hμ_eq

/-- **Isotropic Chen–Klartag moment-measure energy bound**: when $\mu$ is probabilistically
isotropic, $\int_E \|\tau_M\|_{\mathrm{HS}}^2\,\mathrm{d}\mu =
\int_E \|\nabla^2\psi\|_{\mathrm{HS}}^2\,\mathrm{d}\nu_\psi \le 2\dim_{\mathbb{R}} E$. -/
theorem momentMeasure_isotropic_energy_le {K U : Set E} {V ψ : E → ℝ} {μ : Measure E} {M_H : ℝ}
    (hiso : IsProbIsotropicMeasure μ) (hK_open : IsOpen K) (hK_bdd : Bornology.IsBounded K)
    (hU_open : IsOpen U) (hKU : closure K ⊆ U) (hV_conv : ConvexOn ℝ U V)
    (hV_diff : ContDiffOn ℝ 2 V U) (hψ : ContDiff ℝ 4 ψ)
    (hpd : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫)
    (hH_bdd : ∀ y : E, ‖fderiv ℝ (gradient ψ) y‖ ≤ M_H)
    (hprob : IsProbabilityMeasure (potentialMeasure ψ)) (hbij : BijOn (gradient ψ) univ K)
    (hpush : (potentialMeasure ψ).map (gradient ψ) = μ)
    (hμ_eq : μ = (volume.restrict K).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))) :
    ∫ x, (momentSteinKernel ψ x).hsNormSq ∂μ =
        ∫ y, (potentialHessian ψ y).hsNormSq ∂(potentialMeasure ψ) ∧
      ∫ y, (potentialHessian ψ y).hsNormSq ∂(potentialMeasure ψ) ≤
        2 * (Module.finrank ℝ E : ℝ) := by
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  refine ⟨integral_hsNormSq_momentSteinKernel hψ2 hpd hpush, ?_⟩
  have hle := momentMeasure_energy_le hK_open hK_bdd hU_open hKU hV_conv hV_diff hψ hpd hH_bdd
    hprob hbij hpush hμ_eq
  rwa [hiso.measureCovarianceOp_eq_id, LinearMap.hsNormSq_id] at hle

end MeasureEnergy
end GlobalEnergy

/-! ### 3. Explicit 1D Non-Vacuity Witness -/

section Witness1D

/-- The explicit smooth 1D moment-measure potential
$\psi(y) = 2\log(\mathrm{e}^{y/2} + \mathrm{e}^{-y/2})$ mapping $\mathbb{R}$ bijectively onto
$K = (-1, 1)$ for the uniform measure $\mu$ on $(-1, 1)$. -/
def momentMeasure1DPotential (y : ℝ) : ℝ :=
  2 * Real.log (Real.exp (y / 2) + Real.exp (-y / 2))

/-- Definitional unfolding of `MeasureTheory.momentMeasure1DPotential`. -/
theorem momentMeasure1DPotential_def (y : ℝ) :
    momentMeasure1DPotential y = 2 * Real.log (Real.exp (y / 2) + Real.exp (-y / 2)) := rfl

private lemma exp_half_hasDerivAt (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (t / 2)) (Real.exp (y / 2) * (1 / 2)) y := by
  simpa [Function.comp_def] using
    (Real.hasDerivAt_exp (y / 2)).comp y ((hasDerivAt_id y).div_const 2)

private lemma exp_negHalf_hasDerivAt (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t / 2)) (Real.exp (-y / 2) * (-1 / 2)) y := by
  have ht : HasDerivAt (fun t : ℝ ↦ -t / 2) (-1 / 2) y := by
    simpa using ((hasDerivAt_id y).neg.div_const 2)
  simpa [Function.comp_def, neg_div] using (Real.hasDerivAt_exp (-y / 2)).comp y ht

private lemma tanhHalf_hasDerivAt (y : ℝ) :
    HasDerivAt momentMeasure1DPotential
      ((Real.exp (y / 2) - Real.exp (-y / 2)) / (Real.exp (y / 2) + Real.exp (-y / 2))) y := by
  have hden_pos : 0 < Real.exp (y / 2) + Real.exp (-y / 2) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hlog :=
    (((exp_half_hasDerivAt y).add (exp_negHalf_hasDerivAt y)).log hden_pos.ne').const_mul 2
  refine hlog.congr_deriv ?_
  set a := Real.exp (y / 2)
  set b := Real.exp (-y / 2)
  have hne : a + b ≠ 0 := hden_pos.ne'
  change 2 * ((a * (1 / 2) + b * (-1 / 2)) / (a + b)) = (a - b) / (a + b)
  field_simp [hne]; ring

private lemma deriv_tanhHalf_hasDerivAt (y : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ (Real.exp (t / 2) - Real.exp (-t / 2)) /
        (Real.exp (t / 2) + Real.exp (-t / 2)))
      (2 / (Real.exp (y / 2) + Real.exp (-y / 2)) ^ 2) y := by
  have hden_pos : 0 < Real.exp (y / 2) + Real.exp (-y / 2) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hq := ((exp_half_hasDerivAt y).sub (exp_negHalf_hasDerivAt y)).div
    ((exp_half_hasDerivAt y).add (exp_negHalf_hasDerivAt y)) hden_pos.ne'
  refine hq.congr_deriv ?_
  have hcross : Real.exp (y / 2) * Real.exp (-y / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  set a := Real.exp (y / 2)
  set b := Real.exp (-y / 2)
  have hne : a + b ≠ 0 := hden_pos.ne'
  change ((a * (1 / 2) - b * (-1 / 2)) * (a + b) - (a - b) * (a * (1 / 2) + b * (-1 / 2))) /
      (a + b) ^ 2 = 2 / (a + b) ^ 2
  field_simp [hne]; linarith [hcross]

private lemma exp_neg_witness1D (y : ℝ) :
    Real.exp (-momentMeasure1DPotential y) = 1 / (Real.exp (y / 2) + Real.exp (-y / 2)) ^ 2 := by
  have hpos : 0 < Real.exp (y / 2) + Real.exp (-y / 2) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  rw [momentMeasure1DPotential_def, Real.exp_neg, two_mul,
    ← Real.log_mul hpos.ne' hpos.ne', ← sq, Real.exp_log (pow_pos hpos 2), one_div]

/-- **Explicit joint 1D non-vacuity witness for `MeasureTheory.momentMeasure_energy_le`**:
with $K = (-1, 1)$, $U = \mathbb{R}$, constant potential $V \equiv \log 2$ (density $1/2$ on
$(-1, 1)$), $\psi(y) = 2\log(\mathrm{e}^{y/2} + \mathrm{e}^{-y/2})$, and $M_H = 1/2$, every
hypothesis of `momentMeasure_energy_le` holds jointly together with `IsCenteredMeasure μ` and the
conclusion $N_2 \le 2\|\Sigma_\mu\|_{\mathrm{HS}}^2$. -/
theorem momentMeasure_energy_le_witness1D :
    let K : Set ℝ := Ioo (-1) 1
    let U : Set ℝ := univ
    let V : ℝ → ℝ := fun _ ↦ Real.log 2
    let ψ := momentMeasure1DPotential
    let μ : Measure ℝ := (volume.restrict K).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))
    IsOpen K ∧ Bornology.IsBounded K ∧ IsOpen U ∧ closure K ⊆ U ∧
      ConvexOn ℝ U V ∧ ContDiffOn ℝ 2 V U ∧ ContDiff ℝ 4 ψ ∧
      (∀ y v : ℝ, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫) ∧
      (∀ y : ℝ, ‖fderiv ℝ (gradient ψ) y‖ ≤ (1 / 2 : ℝ)) ∧
      IsCenteredMeasure μ ∧
      IsProbabilityMeasure (potentialMeasure ψ) ∧
      BijOn (gradient ψ) univ K ∧
      (potentialMeasure ψ).map (gradient ψ) = μ ∧
      ∫ y, (potentialHessian ψ y).hsNormSq ∂(potentialMeasure ψ) ≤
        2 * (measureCovarianceOp μ).hsNormSq := by
  intro K U V ψ μ
  have hK_open : IsOpen K := isOpen_Ioo
  have hK_bdd : Bornology.IsBounded K := Metric.isBounded_Ioo (-1) 1
  have hU_open : IsOpen U := isOpen_univ
  have hKU : closure K ⊆ U := subset_univ _
  have hV_conv : ConvexOn ℝ U V := convexOn_const (Real.log 2) convex_univ
  have hV_diff : ContDiffOn ℝ 2 V U := contDiff_const.contDiffOn
  have hψ_smooth : ContDiff ℝ ∞ ψ := by
    have h1 : ContDiff ℝ ∞ (fun y : ℝ ↦ Real.exp (y / 2) + Real.exp (-y / 2)) :=
      (Real.contDiff_exp.comp (contDiff_id.div_const 2)).add
        (Real.contDiff_exp.comp (contDiff_id.neg.div_const 2))
    exact (contDiff_const (c := (2 : ℝ))).mul
      (h1.log fun y ↦ (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne')
  have hψ : ContDiff ℝ 4 ψ := hψ_smooth.of_le (by norm_num)
  have hgrad_eq (y : ℝ) :
      gradient ψ y =
        (Real.exp (y / 2) - Real.exp (-y / 2)) / (Real.exp (y / 2) + Real.exp (-y / 2)) := by
    apply ext_inner_right ℝ; intro w
    rw [inner_gradient_left, (tanhHalf_hasDerivAt y).hasFDerivAt.fderiv]
    simp [smul_eq_mul]
  have hhess_eq (y v : ℝ) :
      potentialHessian ψ y v = (2 / (Real.exp (y / 2) + Real.exp (-y / 2)) ^ 2) * v := by
    rw [potentialHessian_apply, show gradient ψ = fun t : ℝ ↦
      (Real.exp (t / 2) - Real.exp (-t / 2)) / (Real.exp (t / 2) + Real.exp (-t / 2)) from
      funext hgrad_eq, (deriv_tanhHalf_hasDerivAt y).hasFDerivAt.fderiv]
    simp [smul_eq_mul]; ring
  have hden_ge (y : ℝ) : (4 : ℝ) ≤ (Real.exp (y / 2) + Real.exp (-y / 2)) ^ 2 := by
    have h1 : Real.exp (y / 2) * Real.exp (-y / 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    nlinarith [sq_nonneg (Real.exp (y / 2) - Real.exp (-y / 2)), h1]
  have hpd (y v : ℝ) (hv : v ≠ 0) : 0 < ⟪potentialHessian ψ y v, v⟫ := by
    rw [hhess_eq y v, ← smul_eq_mul, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
    exact mul_pos (div_pos two_pos (sq_pos_of_pos (add_pos (Real.exp_pos _) (Real.exp_pos _))))
      (sq_pos_of_pos (norm_pos_iff.mpr hv))
  have hH_bdd (y : ℝ) : ‖fderiv ℝ (gradient ψ) y‖ ≤ (1 / 2 : ℝ) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    change ‖potentialHessian ψ y v‖ ≤ (1 / 2 : ℝ) * ‖v‖
    rw [hhess_eq y v, norm_mul, Real.norm_of_nonneg (by positivity)]
    have hcoe : 2 / (Real.exp (y / 2) + Real.exp (-y / 2)) ^ 2 ≤ (1 / 2 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; linarith [hden_ge y]
    exact mul_le_mul_of_nonneg_right hcoe (norm_nonneg v)
  have hgrad_tanh (y : ℝ) : gradient ψ y = (Real.exp y - 1) / (Real.exp y + 1) := by
    rw [hgrad_eq y]
    have h1 : Real.exp (y / 2) * Real.exp (y / 2) = Real.exp y := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-y / 2) * Real.exp (y / 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    set a := Real.exp (y / 2)
    set b := Real.exp (-y / 2)
    have hden1 : a + b ≠ 0 := (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
    have hden2 : Real.exp y + 1 ≠ 0 := (add_pos (Real.exp_pos _) one_pos).ne'
    field_simp [hden1, hden2]; rw [← h1]
    have hdiff : (a - b) * (a * a + 1) - (Real.exp y - 1) * (a + b) = 0 := by
      rw [← h1]
      have hid : (a - b) * (a * a + 1) - (a * a - 1) * (a + b) = 2 * a * (1 - b * a) := by ring
      rw [hid, h2]; ring
    rw [← h1] at hdiff; linarith
  have hbij : BijOn (gradient ψ) univ K := by
    refine ⟨fun y _ ↦ ?_, fun y₁ _ y₂ _ heq ↦ ?_, fun x hx ↦ ?_⟩
    · rw [hgrad_tanh y]
      have hp : 0 < Real.exp y := Real.exp_pos y
      exact ⟨(lt_div_iff₀ (by linarith)).mpr (by linarith),
        (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩
    · rw [hgrad_tanh y₁, hgrad_tanh y₂] at heq
      have h1 : (Real.exp y₁ - 1) * (Real.exp y₂ + 1) = (Real.exp y₂ - 1) * (Real.exp y₁ + 1) :=
        (div_eq_div_iff (add_pos (Real.exp_pos _) one_pos).ne'
          (add_pos (Real.exp_pos _) one_pos).ne').mp heq
      exact Real.exp_injective (by linarith)
    · refine ⟨Real.log ((1 + x) / (1 - x)), mem_univ _, ?_⟩
      rw [hgrad_tanh]
      have hp : 0 < (1 + x) / (1 - x) := div_pos (by linarith [hx.1]) (by linarith [hx.2])
      rw [Real.exp_log hp]
      have h1mx : 1 - x ≠ 0 := by linarith [hx.2]
      field_simp [h1mx]; ring
  have hV_dens (x : ℝ) : ENNReal.ofReal (Real.exp (-V x)) = ENNReal.ofReal (1 / 2 : ℝ) := by
    dsimp only [V]; rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  have hpush : (potentialMeasure ψ).map (gradient ψ) = μ := by
    have hm_grad : Measurable (gradient ψ) :=
      (contDiff_gradient_of_succ (k := 1)
        (hψ.of_le (by norm_num : (2 : ℕ∞ω) ≤ 4))).continuous.measurable
    ext s hs; rw [Measure.map_apply hm_grad hs]
    have himg_eq : gradient ψ '' (gradient ψ ⁻¹' s) = s ∩ K := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨hy, hbij.mapsTo (mem_univ y)⟩
      · rintro ⟨hx, hxK⟩; obtain ⟨y, _, rfl⟩ := hbij.surjOn hxK; exact ⟨y, hx, rfl⟩
    have hpre_meas : MeasurableSet (gradient ψ ⁻¹' s) := hs.preimage hm_grad
    have hderiv_at (y : ℝ) (_ : y ∈ gradient ψ ⁻¹' s) :
        HasDerivWithinAt (gradient ψ) (2 * Real.exp (-ψ y)) (gradient ψ ⁻¹' s) y := by
      have hd : HasDerivAt (gradient ψ) (2 / (Real.exp (y / 2) + Real.exp (-y / 2)) ^ 2) y := by
        simpa [funext hgrad_eq] using deriv_tanhHalf_hasDerivAt y
      rw [show 2 / (Real.exp (y / 2) + Real.exp (-y / 2)) ^ 2 = 2 * Real.exp (-ψ y) by
        rw [exp_neg_witness1D y]; ring] at hd
      exact hd.hasDerivWithinAt
    have hjac := lintegral_image_eq_lintegral_abs_deriv_mul hpre_meas hderiv_at
      (hbij.injOn.mono (subset_univ _)) (fun _ ↦ ENNReal.ofReal (1 / 2 : ℝ))
    rw [himg_eq] at hjac
    have hLHS_eq : potentialMeasure ψ (gradient ψ ⁻¹' s) =
        ∫⁻ y in gradient ψ ⁻¹' s, ENNReal.ofReal |2 * Real.exp (-ψ y)| *
          ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [potentialMeasure_def, withDensity_apply _ hpre_meas]
      refine setLIntegral_congr_fun hpre_meas fun y _ ↦ ?_
      rw [abs_of_pos (mul_pos two_pos (Real.exp_pos _)), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have hRHS_eq : μ s = ∫⁻ _ in s ∩ K, ENNReal.ofReal (1 / 2 : ℝ) := by
      dsimp only [μ]; rw [withDensity_apply _ hs, Measure.restrict_restrict hs]
      exact lintegral_congr (fun x ↦ hV_dens x)
    rw [hLHS_eq, ← hjac, hRHS_eq]
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩; dsimp only [μ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_restrict MeasurableSet.univ,
      univ_inter, (lintegral_congr hV_dens : ∫⁻ x in K, ENNReal.ofReal (Real.exp (-V x)) =
        ∫⁻ _ in K, ENNReal.ofReal (1 / 2 : ℝ)),
      setLIntegral_const, show volume K = ENNReal.ofReal 2 by rw [Real.volume_Ioo]; norm_num,
      ← ENNReal.ofReal_mul (by positivity)]
    norm_num
  have hprob := isProbabilityMeasure_potentialMeasure_of_map (hψ.of_le (by norm_num)) hμ_prob hpush
  have hcent :=
    isCenteredMeasure_of_momentMap hK_bdd (hψ.of_le (by norm_num)) hprob hbij.mapsTo hpush
  refine ⟨hK_open, hK_bdd, hU_open, hKU, hV_conv, hV_diff, hψ, hpd, hH_bdd, hcent, hprob, hbij,
    hpush, ?_⟩
  exact momentMeasure_energy_le hK_open hK_bdd hU_open hKU hV_conv hV_diff hψ hpd hH_bdd hprob hbij
    hpush rfl

end Witness1D

end MeasureTheory
