module

public import PaperLib.Geometry.MeanCurvatureBernstein.GraphJacobiOperator
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Simons's Bochner Identity and Conical Radial Excess on `C⁴` Minimal Graphs

This module proves the two key pointwise differential identities at a critical point `∇u(x₀) = 0`
of a `C⁴` minimal graph `u : ℝⁿ → ℝ`:

1. **`simons_bochner_at_grad_zero`**: Simons's Bochner identity
   `Δ_g (|A_u|²)(x₀) = 2 ∑_{a,b,k} (∂_k u_{ab}(x₀))² - 2 |A_u(x₀)|⁴`.
2. **`conical_simons_radial_excess_at_grad_zero`**: for a locally 1-homogeneous `C⁴` minimal graph
   at a radial point `x₀ = R₀ • e_{i₀}` (`R₀ > 0`) with `∇u(x₀) = 0`, and any `ε > 0`, the
   regularized norm `f_ε = √(|A_u|² + ε²)` satisfies the exact Simons radial excess inequality
   `2 R₀⁻² |A_u(x₀)|² ≤ f_ε(x₀) Δ_g f_ε(x₀) + |A_u(x₀)|² f_ε(x₀)²`.
-/

public section

open Filter Function InnerProductSpace Matrix Metric Module Set Topology
open scoped ContDiff ENNReal Gradient Matrix NNReal RealInnerProductSpace

namespace TauCeti

section SimonsBochner

/-! ### Higher-derivative symmetry and elementary Hessian calculus -/

lemma hessian_grad_symm_outer {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 3 u x) (i j k : Fin n) :
    graphHessianMatrix (fun y ↦ (∇ u y) k) x i j =
      graphHessianMatrix (fun y ↦ (∇ u y) i) x k j := by
  rw [← fderiv_graphHessianMatrix_eq_hessian_grad hu i j k]
  have hev : (fun y ↦ graphHessianMatrix u y i j) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ (fun z ↦ (∇ u z) i) y (EuclideanSpace.single j 1) := by
    filter_upwards [hu.eventually (by simp)] with y hy
    have hy2 : ContDiffAt ℝ 2 u y := hy.of_le (by norm_num)
    rw [fderiv_grad_coord_eq_graphHessianMatrix hy2 j i]
    exact graphHessianMatrix_symm_apply hy2 i j
  rw [hev.fderiv_eq]
  have hgi : ContDiffAt ℝ 2 (fun y ↦ (∇ u y) i) x :=
    contDiffAt_grad_coord (k := 2) (by simpa using hu) i
  rw [(hgi.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)).fderiv,
    ContinuousLinearMap.flip_apply, graphHessianMatrix_apply]

lemma graphHessianMatrix_congr_of_eventuallyEq {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : f =ᶠ[𝓝 x] g) (a b : Fin n) :
    graphHessianMatrix f x a b = graphHessianMatrix g x a b := by
  have hf : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g := h.eventuallyEq_nhds.mono fun _ hy ↦ hy.fderiv_eq
  rw [graphHessianMatrix_apply, graphHessianMatrix_apply, hf.fderiv_eq]

lemma hessian_graphHessianMatrix_comm {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 4 u x) (a b c d : Fin n) :
    graphHessianMatrix (fun y ↦ graphHessianMatrix u y a b) x c d =
      graphHessianMatrix (fun y ↦ graphHessianMatrix u y c d) x a b := by
  have hH_ab : ContDiffAt ℝ 2 (fun y ↦ graphHessianMatrix u y a b) x :=
    contDiffAt_graphHessianMatrix_entry (k := 2) (by simpa using hu) a b
  have h1 : graphHessianMatrix (fun y ↦ graphHessianMatrix u y a b) x c d =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ graphHessianMatrix u z a b) y
        (EuclideanSpace.single d 1)) x (EuclideanSpace.single c 1) := by
    rw [(hH_ab.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single d 1)).fderiv,
      ContinuousLinearMap.flip_apply, graphHessianMatrix_apply]
  have hev1 : (fun y ↦ fderiv ℝ (fun z ↦ graphHessianMatrix u z a b) y
        (EuclideanSpace.single d 1)) =ᶠ[𝓝 x]
      fun y ↦ graphHessianMatrix (fun z ↦ (∇ u z) d) y a b := by
    filter_upwards [hu.eventually (by simp)] with y hy
    exact fderiv_graphHessianMatrix_eq_hessian_grad (hy.of_le (by norm_num)) a b d
  have hud : ContDiffAt ℝ 3 (fun z ↦ (∇ u z) d) x :=
    contDiffAt_grad_coord (k := 3) (by simpa using hu) d
  have hev2 : (fun y ↦ (∇ (fun z ↦ (∇ u z) d) y) c) =ᶠ[𝓝 x]
      fun y ↦ graphHessianMatrix u y c d := by
    filter_upwards [hu.eventually (by simp)] with y hy
    rw [gradient_euclidean_apply, fderiv_grad_coord_eq_graphHessianMatrix (hy.of_le (by norm_num))]
  rw [h1, hev1.fderiv_eq, fderiv_graphHessianMatrix_eq_hessian_grad hud a b c,
    graphHessianMatrix_congr_of_eventuallyEq hev2 a b]

lemma graphHessianMatrix_add {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (a b : Fin n) :
    graphHessianMatrix (fun y ↦ f y + g y) x a b =
      graphHessianMatrix f x a b + graphHessianMatrix g x a b := by
  have hev : (fun y ↦ fderiv ℝ (fun z ↦ f z + g z) y (EuclideanSpace.single b 1)) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ f y (EuclideanSpace.single b 1) +
        fderiv ℝ g y (EuclideanSpace.single b 1) := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hyf hyg
    rw [((hyf.differentiableAt (by norm_num)).hasFDerivAt.fun_add
      (hyg.differentiableAt (by norm_num)).hasFDerivAt).fderiv, add_apply]
  have hrhs := (hf.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single b 1)).fun_add
    (hg.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single b 1))
  have hlhs := (hf.add hg).hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single b 1)
  have heq := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (EuclideanSpace.single a 1))
    ((hlhs.congr_of_eventuallyEq hev.symm).unique hrhs)
  simpa only [ContinuousLinearMap.flip_apply, add_apply, ← graphHessianMatrix_apply] using heq

lemma graphHessianMatrix_sub {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (a b : Fin n) :
    graphHessianMatrix (fun y ↦ f y - g y) x a b =
      graphHessianMatrix f x a b - graphHessianMatrix g x a b := by
  have hev : (fun y ↦ fderiv ℝ (fun z ↦ f z - g z) y (EuclideanSpace.single b 1)) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ f y (EuclideanSpace.single b 1) -
        fderiv ℝ g y (EuclideanSpace.single b 1) := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hyf hyg
    rw [((hyf.differentiableAt (by norm_num)).hasFDerivAt.fun_sub
      (hyg.differentiableAt (by norm_num)).hasFDerivAt).fderiv, sub_apply]
  have hrhs := (hf.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single b 1)).fun_sub
    (hg.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single b 1))
  have hlhs := (hf.sub hg).hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single b 1)
  have heq := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (EuclideanSpace.single a 1))
    ((hlhs.congr_of_eventuallyEq hev.symm).unique hrhs)
  simpa only [ContinuousLinearMap.flip_apply, sub_apply, ← graphHessianMatrix_apply] using heq

lemma graphHessianMatrix_const_mul {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) (c : ℝ) (a b : Fin n) :
    graphHessianMatrix (fun y ↦ c * f y) x a b = c * graphHessianMatrix f x a b := by
  have hev : (fun y ↦ fderiv ℝ (fun z ↦ c * f z) y (EuclideanSpace.single b 1)) =ᶠ[𝓝 x]
      fun y ↦ c * fderiv ℝ f y (EuclideanSpace.single b 1) := by
    filter_upwards [hf.eventually (by simp)] with y hyf
    rw [((hyf.differentiableAt (by norm_num)).hasFDerivAt.const_mul c).fderiv, smul_apply,
      smul_eq_mul]
  have hrhs := (hf.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single b 1)).const_mul c
  have hlhs := ((contDiffAt_const (c := c)).mul hf).hasFDerivAt_fderiv_apply le_rfl
    (EuclideanSpace.single b 1)
  have heq := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (EuclideanSpace.single a 1))
    ((hlhs.congr_of_eventuallyEq hev.symm).unique hrhs)
  simpa only [ContinuousLinearMap.flip_apply, smul_apply, smul_eq_mul,
    ← graphHessianMatrix_apply] using heq

lemma graphHessianMatrix_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) (a b : Fin n) :
    graphHessianMatrix (fun y ↦ ∑ i ∈ s, f i y) x a b =
      ∑ i ∈ s, graphHessianMatrix (f i) x a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [graphHessianMatrix_apply]
  | insert i s his ih =>
    have hfi : ContDiffAt ℝ 2 (f i) x := hf i (Finset.mem_insert_self i s)
    have hfs : ContDiffAt ℝ 2 (fun y ↦ ∑ j ∈ s, f j y) x :=
      ContDiffAt.sum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hfun : (fun y ↦ ∑ j ∈ insert i s, f j y) = fun y ↦ f i y + ∑ j ∈ s, f j y :=
      funext fun y ↦ Finset.sum_insert his
    rw [hfun, graphHessianMatrix_add hfi hfs a b, Finset.sum_insert his,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

lemma graphHessianMatrix_mul {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (a b : Fin n) :
    graphHessianMatrix (fun y ↦ f y * g y) x a b =
      g x * graphHessianMatrix f x a b + f x * graphHessianMatrix g x a b +
        (∇ f x) a * (∇ g x) b + (∇ f x) b * (∇ g x) a := by
  have hev : (fun y ↦ fderiv ℝ (fun z ↦ f z * g z) y (EuclideanSpace.single b 1)) =ᶠ[𝓝 x]
      fun y ↦ g y * (∇ f y) b + f y * (∇ g y) b := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hyf hyg
    rw [((hyf.differentiableAt (by norm_num)).hasFDerivAt.fun_mul
      (hyg.differentiableAt (by norm_num)).hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, ← gradient_euclidean_apply]; ring
  have hdf_b : HasFDerivAt (fun y ↦ (∇ f y) b)
      ((fderiv ℝ (fderiv ℝ f) x).flip (EuclideanSpace.single b 1)) x := by
    rw [funext fun y ↦ gradient_euclidean_apply f y b]
    exact hf.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single b 1)
  have hdg_b : HasFDerivAt (fun y ↦ (∇ g y) b)
      ((fderiv ℝ (fderiv ℝ g) x).flip (EuclideanSpace.single b 1)) x := by
    rw [funext fun y ↦ gradient_euclidean_apply g y b]
    exact hg.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single b 1)
  have hrhs := ((hg.differentiableAt (by norm_num)).hasFDerivAt.fun_mul hdf_b).fun_add
    ((hf.differentiableAt (by norm_num)).hasFDerivAt.fun_mul hdg_b)
  have hlhs := (hf.mul hg).hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single b 1)
  have heq := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (EuclideanSpace.single a 1))
    ((hlhs.congr_of_eventuallyEq hev.symm).unique hrhs)
  simp only [ContinuousLinearMap.flip_apply, add_apply, smul_apply, smul_eq_mul,
    ← gradient_euclidean_apply, ← graphHessianMatrix_apply] at heq
  rw [heq]; ring

lemma graphHessianMatrix_sq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) (a b : Fin n) :
    graphHessianMatrix (fun y ↦ (f y) ^ 2) x a b =
      2 * (∇ f x) a * (∇ f x) b + 2 * f x * graphHessianMatrix f x a b := by
  have heq : (fun y ↦ (f y) ^ 2) = fun y ↦ f y * f y := funext fun y ↦ sq (f y)
  rw [heq, graphHessianMatrix_mul hf hf a b]; ring

lemma graphHessianMatrix_invGraphMetricMatrix_at_grad_zero {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 3 u x) (hp : ∇ u x = 0) (i j a b : Fin n) :
    graphHessianMatrix (fun y ↦ invGraphMetricMatrix (∇ u y) i j) x a b =
      -(graphHessianMatrix u x a i * graphHessianMatrix u x b j +
        graphHessianMatrix u x b i * graphHessianMatrix u x a j) := by
  have hu2 : ContDiffAt ℝ 2 u x := hu.of_le (by norm_num)
  have hg (l : Fin n) : ContDiffAt ℝ 2 (fun y ↦ (∇ u y) l) x :=
    contDiffAt_grad_coord (k := 2) (by simpa using hu) l
  have hden_cd : ContDiffAt ℝ 2 (fun y ↦ 1 + ‖∇ u y‖ ^ 2) x := by
    have heq : (fun y ↦ 1 + ‖∇ u y‖ ^ 2) = fun y ↦ 1 + ∑ l : Fin n, ((∇ u y) l) ^ 2 :=
      funext fun y ↦ by rw [EuclideanSpace.real_norm_sq_eq]
    rw [heq]; exact contDiffAt_const.add (ContDiffAt.sum fun l _ ↦ (hg l).pow 2)
  have hinv_cd : ContDiffAt ℝ 2 (fun y ↦ (1 + ‖∇ u y‖ ^ 2)⁻¹) x :=
    hden_cd.inv (by positivity)
  have hfun : (fun y ↦ invGraphMetricMatrix (∇ u y) i j) =
      fun y ↦ (if i = j then (1 : ℝ) else 0) -
        ((∇ u y) i * (∇ u y) j) * (1 + ‖∇ u y‖ ^ 2)⁻¹ :=
    funext fun y ↦ by rw [invGraphMetricMatrix_apply, div_eq_mul_inv]
  rw [hfun, graphHessianMatrix_sub contDiffAt_const (((hg i).mul (hg j)).mul hinv_cd) a b]
  have hconst : graphHessianMatrix (fun _ : EuclideanSpace ℝ (Fin n) ↦
      if i = j then (1 : ℝ) else 0) x a b = 0 := by
    simp [graphHessianMatrix_apply]
  have hpipj_val : (∇ u x) i * (∇ u x) j = 0 := by simp [hp]
  have hpipj_grad (k : Fin n) : (∇ (fun y ↦ (∇ u y) i * (∇ u y) j) x) k = 0 := by
    rw [gradient_euclidean_apply,
      (((hg i).differentiableAt (by norm_num)).hasFDerivAt.fun_mul
        ((hg j).differentiableAt (by norm_num)).hasFDerivAt).fderiv]
    simp [hp]
  have hpipj_hess : graphHessianMatrix (fun y ↦ (∇ u y) i * (∇ u y) j) x a b =
      graphHessianMatrix u x a i * graphHessianMatrix u x b j +
        graphHessianMatrix u x b i * graphHessianMatrix u x a j := by
    have hgk (l k : Fin n) : (∇ (fun y ↦ (∇ u y) l) x) k = graphHessianMatrix u x k l := by
      rw [gradient_euclidean_apply, fderiv_grad_coord_eq_graphHessianMatrix hu2 k l]
    rw [graphHessianMatrix_mul (hg i) (hg j) a b, hgk, hgk, hgk, hgk]
    simp [hp]
  rw [hconst, zero_sub, graphHessianMatrix_mul ((hg i).mul (hg j)) hinv_cd a b,
    hpipj_val, hpipj_grad a, hpipj_grad b, hpipj_hess, hp]
  simp

/-- Second-order differentiation of the minimal surface equation at a critical point `∇u(x₀) = 0`:
`∑_k ∂_k² (u_{ab})(x₀) = 2 (H³)_{ab}`. -/
lemma sum_hessian_graphHessianMatrix_at_grad_zero {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 4 u x₀) (hH : ∀ᶠ y in 𝓝 x₀, graphMeanCurvature u y = 0)
    (hp : ∇ u x₀ = 0) (a b : Fin n) :
    (∑ k : Fin n, graphHessianMatrix (fun y ↦ graphHessianMatrix u y a b) x₀ k k) =
      2 * ∑ i : Fin n, ∑ j : Fin n,
        graphHessianMatrix u x₀ a i * graphHessianMatrix u x₀ i j *
          graphHessianMatrix u x₀ j b := by
  have hu3 : ContDiffAt ℝ 3 u x₀ := hu.of_le (by norm_num)
  have hu2 : ContDiffAt ℝ 2 u x₀ := hu.of_le (by norm_num)
  have hev_zero : (fun y ↦ ∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix (∇ u y) i j * graphHessianMatrix u y i j) =ᶠ[𝓝 x₀]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hu.eventually (by simp), hH] with y hy hyH
    have h := graphMeanCurvature_eq_sum (hy.of_le (by norm_num))
    rw [hyH] at h
    simpa only [graphHessianMatrix_apply] using
      (mul_eq_zero.mp h.symm).resolve_left (inv_ne_zero (graphAreaElement_ne_zero u y))
  have hg_cd (i j : Fin n) : ContDiffAt ℝ 2 (fun y ↦ invGraphMetricMatrix (∇ u y) i j) x₀ := by
    have heq : (fun y ↦ invGraphMetricMatrix (∇ u y) i j) =
        fun y ↦ (if i = j then (1 : ℝ) else 0) -
          (∇ u y) i * (∇ u y) j / (1 + ∑ l : Fin n, ((∇ u y) l) ^ 2) :=
      funext fun y ↦ by rw [invGraphMetricMatrix_apply, EuclideanSpace.real_norm_sq_eq]
    rw [heq]
    refine contDiffAt_const.sub
      (((contDiffAt_grad_coord (k := 2) (by simpa using hu3) i).mul
        (contDiffAt_grad_coord (k := 2) (by simpa using hu3) j)).div
        (contDiffAt_const.add (ContDiffAt.sum fun l _ ↦
          (contDiffAt_grad_coord (k := 2) (by simpa using hu3) l).pow 2)) ?_)
    rw [← EuclideanSpace.real_norm_sq_eq]; positivity
  have hH_cd (i j : Fin n) : ContDiffAt ℝ 2 (fun y ↦ graphHessianMatrix u y i j) x₀ :=
    contDiffAt_graphHessianMatrix_entry (k := 2) (by simpa using hu) i j
  have h0 : graphHessianMatrix (fun y ↦ ∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix (∇ u y) i j * graphHessianMatrix u y i j) x₀ a b = 0 := by
    rw [graphHessianMatrix_congr_of_eventuallyEq hev_zero a b]
    simp [graphHessianMatrix_apply]
  rw [graphHessianMatrix_sum Finset.univ (fun i _ ↦ ContDiffAt.sum fun j _ ↦
    (hg_cd i j).mul (hH_cd i j)) a b] at h0
  simp_rw [graphHessianMatrix_sum Finset.univ (fun j _ ↦ (hg_cd _ j).mul (hH_cd _ j)) a b,
    graphHessianMatrix_mul (hg_cd _ _) (hH_cd _ _) a b] at h0
  have hg_grad0 (i j k : Fin n) :
      (∇ (fun y ↦ invGraphMetricMatrix (∇ u y) i j) x₀) k = 0 := by
    rw [gradient_euclidean_apply, fderiv_invGraphMetricMatrix_entry hu2 i j k]
    simp [hp]
  simp_rw [hg_grad0, zero_mul, add_zero,
    graphHessianMatrix_invGraphMetricMatrix_at_grad_zero hu3 hp, hp, invGraphMetricMatrix_apply,
    PiLp.zero_apply, zero_mul, zero_div, sub_zero, Finset.sum_add_distrib] at h0
  have hdiag : (∑ i : Fin n, ∑ j : Fin n,
      (if i = j then (1 : ℝ) else 0) *
        graphHessianMatrix (fun y ↦ graphHessianMatrix u y i j) x₀ a b) =
      ∑ k : Fin n, graphHessianMatrix (fun y ↦ graphHessianMatrix u y a b) x₀ k k := by
    simp_rw [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun k _ ↦ hessian_graphHessianMatrix_comm hu k k a b
  have hcubic : (∑ i : Fin n, ∑ j : Fin n,
      graphHessianMatrix u x₀ i j *
        -(graphHessianMatrix u x₀ a i * graphHessianMatrix u x₀ b j +
          graphHessianMatrix u x₀ b i * graphHessianMatrix u x₀ a j)) =
      -(2 * ∑ i : Fin n, ∑ j : Fin n,
        graphHessianMatrix u x₀ a i * graphHessianMatrix u x₀ i j *
          graphHessianMatrix u x₀ j b) := by
    have hsym (p q : Fin n) : graphHessianMatrix u x₀ p q = graphHessianMatrix u x₀ q p :=
      graphHessianMatrix_symm_apply hu2 p q
    have hterm (i j : Fin n) :
        graphHessianMatrix u x₀ i j *
          -(graphHessianMatrix u x₀ a i * graphHessianMatrix u x₀ b j +
            graphHessianMatrix u x₀ b i * graphHessianMatrix u x₀ a j) =
          -(graphHessianMatrix u x₀ a i * graphHessianMatrix u x₀ i j *
            graphHessianMatrix u x₀ j b) +
          -(graphHessianMatrix u x₀ a j * graphHessianMatrix u x₀ j i *
            graphHessianMatrix u x₀ i b) := by
      rw [hsym b j, hsym b i, hsym i j]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hswap : (∑ i : Fin n, ∑ j : Fin n,
        graphHessianMatrix u x₀ a j * graphHessianMatrix u x₀ j i *
          graphHessianMatrix u x₀ i b) =
        ∑ i : Fin n, ∑ j : Fin n,
          graphHessianMatrix u x₀ a i * graphHessianMatrix u x₀ i j *
            graphHessianMatrix u x₀ j b := Finset.sum_comm
    rw [hswap]; ring
  rw [hdiag, hcubic] at h0
  linarith

/-- **Simons's Bochner identity at a critical point `∇u(x₀) = 0`**: on any `C⁴` minimal graph `u`,
`Δ_g (|A_u|²)(x₀) = 2 ∑_{a,b,k} (∂_k u_{ab}(x₀))² - 2 |A_u(x₀)|⁴`. -/
theorem simons_bochner_at_grad_zero {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 4 u x₀)
    (hH : ∀ᶠ y in 𝓝 x₀, graphMeanCurvature u y = 0) (hp : ∇ u x₀ = 0) :
    graphLaplacian u (graphSecondFFNormSq u) x₀ =
      2 * (∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin n,
            graphHessianMatrix (fun y ↦ (∇ u y) k) x₀ a b ^ 2) -
        2 * graphSecondFFNormSq u x₀ ^ 2 := by
  have hu3 : ContDiffAt ℝ 3 u x₀ := hu.of_le (by norm_num)
  have hu2 : ContDiffAt ℝ 2 u x₀ := hu.of_le (by norm_num)
  let D : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ 1 + ‖∇ u y‖ ^ 2
  let q (j : Fin n) : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ ∑ l : Fin n, (∇ u y) l * graphHessianMatrix u y l j
  let γ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ ∑ a : Fin n, ∑ b : Fin n, graphHessianMatrix u y a b ^ 2
  let β : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∑ a : Fin n, q a y ^ 2
  let α : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∑ a : Fin n, (∇ u y) a * q a y
  have hg_cd (l : Fin n) : ContDiffAt ℝ 2 (fun y ↦ (∇ u y) l) x₀ :=
    contDiffAt_grad_coord (k := 2) (by simpa using hu3) l
  have hH_cd (a b : Fin n) : ContDiffAt ℝ 2 (fun y ↦ graphHessianMatrix u y a b) x₀ :=
    contDiffAt_graphHessianMatrix_entry (k := 2) (by simpa using hu) a b
  have hD_cd : ContDiffAt ℝ 2 D x₀ := by
    have heq : D = fun y ↦ 1 + ∑ l : Fin n, ((∇ u y) l) ^ 2 :=
      funext fun y ↦ by dsimp only [D]; rw [EuclideanSpace.real_norm_sq_eq]
    rw [heq]; exact contDiffAt_const.add (ContDiffAt.sum fun l _ ↦ (hg_cd l).pow 2)
  have hD_inv_cd : ContDiffAt ℝ 2 (fun y ↦ (D y)⁻¹) x₀ := hD_cd.inv (by positivity)
  have hq_cd (j : Fin n) : ContDiffAt ℝ 2 (q j) x₀ :=
    ContDiffAt.sum fun l _ ↦ (hg_cd l).mul (hH_cd l j)
  have hγ_cd : ContDiffAt ℝ 2 γ x₀ :=
    ContDiffAt.sum fun a _ ↦ ContDiffAt.sum fun b _ ↦ (hH_cd a b).pow 2
  have hβ_cd : ContDiffAt ℝ 2 β x₀ := ContDiffAt.sum fun a _ ↦ (hq_cd a).pow 2
  have hα_cd : ContDiffAt ℝ 2 α x₀ := ContDiffAt.sum fun a _ ↦ (hg_cd a).mul (hq_cd a)
  let T1 : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (D y)⁻¹ * γ y
  let T2 : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ -2 * ((D y)⁻¹ ^ 2 * β y)
  let T3 : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (D y)⁻¹ ^ 3 * α y ^ 2
  have hT1_cd : ContDiffAt ℝ 2 T1 x₀ := hD_inv_cd.mul hγ_cd
  have hT2_cd : ContDiffAt ℝ 2 T2 x₀ := contDiffAt_const.mul ((hD_inv_cd.pow 2).mul hβ_cd)
  have hT3_cd : ContDiffAt ℝ 2 T3 x₀ := (hD_inv_cd.pow 3).mul (hα_cd.pow 2)
  have hev_A2 : graphSecondFFNormSq u =ᶠ[𝓝 x₀] fun y ↦ T1 y + T2 y + T3 y := by
    filter_upwards [hu.eventually (by simp)] with y hy
    rw [graphSecondFFNormSq_eq_expanded (hy.of_le (by norm_num))]
    dsimp only [T1, T2, T3, D, γ, β, α, q]; ring
  have hA2_cd : ContDiffAt ℝ 2 (graphSecondFFNormSq u) x₀ :=
    ((hT1_cd.add hT2_cd).add hT3_cd).congr_of_eventuallyEq hev_A2
  rw [graphLaplacian_at_grad_zero hu2 hA2_cd hp]
  have hhess_A2 (k : Fin n) :
      graphHessianMatrix (graphSecondFFNormSq u) x₀ k k =
        graphHessianMatrix T1 x₀ k k + graphHessianMatrix T2 x₀ k k +
          graphHessianMatrix T3 x₀ k k := by
    rw [graphHessianMatrix_congr_of_eventuallyEq hev_A2 k k,
      graphHessianMatrix_add (hT1_cd.add hT2_cd) hT3_cd k k,
      graphHessianMatrix_add hT1_cd hT2_cd k k]
  simp_rw [hhess_A2, Finset.sum_add_distrib]
  -- Evaluate derivatives of `D⁻¹`, `γ`, `q`, `β`, `α` at `x₀`.
  have hD_val : D x₀ = 1 := by simp [D, hp]
  have hD_grad0 (k : Fin n) : (∇ D x₀) k = 0 := by
    have heq : D = fun y ↦ 1 + ∑ l : Fin n, ((∇ u y) l) ^ 2 :=
      funext fun y ↦ by dsimp only [D]; rw [EuclideanSpace.real_norm_sq_eq]
    rw [gradient_euclidean_apply, heq]
    have hfd : HasFDerivAt (fun y ↦ 1 + ∑ l : Fin n, ((∇ u y) l) ^ 2)
        (∑ l : Fin n, (2 * (∇ u x₀) l) • fderiv ℝ (fun y ↦ (∇ u y) l) x₀) x₀ :=
      (HasFDerivAt.fun_sum fun l _ ↦ by
        have hd := (hg_cd l).differentiableAt (by norm_num)
        simpa [sq, two_mul, add_smul] using hd.hasFDerivAt.fun_mul hd.hasFDerivAt).const_add 1
    rw [hfd.fderiv]; simp [hp]
  have hD_inv_grad0 (k : Fin n) : (∇ (fun y ↦ (D y)⁻¹) x₀) k = 0 := by
    rw [gradient_euclidean_apply]
    have hfd := (hasDerivAt_inv (by positivity : D x₀ ≠ 0)).comp_hasFDerivAt x₀
      (hD_cd.differentiableAt (by norm_num)).hasFDerivAt
    have hfd' : HasFDerivAt (fun y ↦ (D y)⁻¹) (-(D x₀ ^ 2)⁻¹ • fderiv ℝ D x₀) x₀ := hfd
    rw [hfd'.fderiv, smul_apply, smul_eq_mul, ← gradient_euclidean_apply, hD_grad0 k, mul_zero]
  have hD_hess (k : Fin n) :
      graphHessianMatrix D x₀ k k = 2 * ∑ l : Fin n, graphHessianMatrix u x₀ k l ^ 2 := by
    have heq : D = fun y ↦ 1 + ∑ l : Fin n, ((∇ u y) l) ^ 2 :=
      funext fun y ↦ by dsimp only [D]; rw [EuclideanSpace.real_norm_sq_eq]
    rw [heq, graphHessianMatrix_add contDiffAt_const
      (ContDiffAt.sum fun l _ ↦ (hg_cd l).pow 2) k k]
    have hc0 : graphHessianMatrix (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) x₀ k k = 0 := by
      simp [graphHessianMatrix_apply]
    rw [hc0, zero_add, graphHessianMatrix_sum Finset.univ (fun l _ ↦ (hg_cd l).pow 2) k k,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [graphHessianMatrix_sq (hg_cd l) k k, gradient_euclidean_apply,
      fderiv_grad_coord_eq_graphHessianMatrix hu2 k l]
    simp [hp]; ring
  have hD_inv_hess (k : Fin n) :
      graphHessianMatrix (fun y ↦ (D y)⁻¹) x₀ k k =
        -2 * ∑ l : Fin n, graphHessianMatrix u x₀ k l ^ 2 := by
    have h1 : graphHessianMatrix (fun y ↦ (D y)⁻¹ * D y) x₀ k k = 0 := by
      have hev : (fun y ↦ (D y)⁻¹ * D y) =ᶠ[𝓝 x₀] fun _ ↦ (1 : ℝ) :=
        Eventually.of_forall fun y ↦ inv_mul_cancel₀ (by positivity)
      rw [graphHessianMatrix_congr_of_eventuallyEq hev k k]; simp [graphHessianMatrix_apply]
    rw [graphHessianMatrix_mul hD_inv_cd hD_cd k k, hD_val, inv_one, one_mul, one_mul,
      hD_grad0 k, hD_inv_grad0 k, mul_zero, add_zero, add_zero, hD_hess k] at h1
    linarith
  have hA2_eq_γ : graphSecondFFNormSq u x₀ = γ x₀ := by
    rw [graphSecondFFNormSq_at_grad_zero hu2 hp]
  have hsum_T1 : (∑ k : Fin n, graphHessianMatrix T1 x₀ k k) =
      -2 * graphSecondFFNormSq u x₀ ^ 2 +
        2 * (∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin n,
          graphHessianMatrix (fun y ↦ (∇ u y) k) x₀ a b ^ 2) +
        4 * ∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          graphHessianMatrix u x₀ a b * graphHessianMatrix u x₀ a i *
            graphHessianMatrix u x₀ i j * graphHessianMatrix u x₀ j b := by
    have hterm (k : Fin n) : graphHessianMatrix T1 x₀ k k =
        γ x₀ * (-2 * ∑ l : Fin n, graphHessianMatrix u x₀ k l ^ 2) +
          ∑ a : Fin n, ∑ b : Fin n,
            (2 * graphHessianMatrix (fun y ↦ (∇ u y) k) x₀ a b ^ 2 +
             2 * graphHessianMatrix u x₀ a b *
               graphHessianMatrix (fun y ↦ graphHessianMatrix u y a b) x₀ k k) := by
      rw [graphHessianMatrix_mul hD_inv_cd hγ_cd k k, hD_val, inv_one, one_mul,
        hD_inv_grad0 k, zero_mul, add_zero, add_zero, hD_inv_hess k]
      congr 1
      rw [graphHessianMatrix_sum Finset.univ (fun a _ ↦ ContDiffAt.sum fun b _ ↦ (hH_cd a b).pow 2)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [graphHessianMatrix_sum Finset.univ (fun b _ ↦ (hH_cd a b).pow 2)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [graphHessianMatrix_sq (hH_cd a b) k k, gradient_euclidean_apply,
        fderiv_graphHessianMatrix_eq_hessian_grad hu3 a b k]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hp1 : (∑ k : Fin n, γ x₀ * (-2 * ∑ l : Fin n, graphHessianMatrix u x₀ k l ^ 2)) =
        -2 * graphSecondFFNormSq u x₀ ^ 2 := by
      rw [hA2_eq_γ, ← Finset.mul_sum, ← Finset.mul_sum]; change γ x₀ * (-2 * γ x₀) = _; ring
    have hp2 : (∑ k : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        2 * graphHessianMatrix (fun y ↦ (∇ u y) k) x₀ a b ^ 2) =
        2 * ∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin n,
          graphHessianMatrix (fun y ↦ (∇ u y) k) x₀ a b ^ 2 := by
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum]
    have hp3 : (∑ k : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        2 * graphHessianMatrix u x₀ a b *
          graphHessianMatrix (fun y ↦ graphHessianMatrix u y a b) x₀ k k) =
        4 * ∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          graphHessianMatrix u x₀ a b * graphHessianMatrix u x₀ a i *
            graphHessianMatrix u x₀ i j * graphHessianMatrix u x₀ j b := by
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Finset.mul_sum, sum_hessian_graphHessianMatrix_at_grad_zero hu hH hp a b]
      conv_lhs => rw [Finset.mul_sum, Finset.mul_sum]
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs => rw [Finset.mul_sum, Finset.mul_sum]
      conv_rhs => rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hp1, hp2, hp3]; ring
  -- Evaluate `∑_k ∂_k² T2 = -4 Tr(H⁴)`.
  have hq_val (a : Fin n) : q a x₀ = 0 := by simp [q, hp]
  have hq_grad (a k : Fin n) :
      (∇ (q a) x₀) k = ∑ l : Fin n, graphHessianMatrix u x₀ k l * graphHessianMatrix u x₀ l a := by
    rw [gradient_euclidean_apply]
    have hfd : HasFDerivAt (q a)
        (∑ l : Fin n,
          ((∇ u x₀) l • fderiv ℝ (fun y ↦ graphHessianMatrix u y l a) x₀ +
           graphHessianMatrix u x₀ l a • fderiv ℝ (fun y ↦ (∇ u y) l) x₀)) x₀ :=
      HasFDerivAt.fun_sum fun l _ ↦
        ((hg_cd l).differentiableAt (by norm_num)).hasFDerivAt.fun_mul
          ((hH_cd l a).differentiableAt (by norm_num)).hasFDerivAt
    rw [hfd.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, smul_eq_mul,
      hp, PiLp.zero_apply, zero_mul, zero_add, fderiv_grad_coord_eq_graphHessianMatrix hu2]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  have hβ_val : β x₀ = 0 := by simp [β, hq_val]
  have hβ_grad0 (k : Fin n) : (∇ β x₀) k = 0 := by
    rw [gradient_euclidean_apply]
    have hfd : HasFDerivAt β (∑ a : Fin n, (2 * q a x₀) • fderiv ℝ (q a) x₀) x₀ :=
      HasFDerivAt.fun_sum fun a _ ↦ by
        have hd := (hq_cd a).differentiableAt (by norm_num)
        simpa [sq, two_mul, add_smul] using hd.hasFDerivAt.fun_mul hd.hasFDerivAt
    rw [hfd.fderiv]; simp [hq_val]
  have hsum_T2 : (∑ k : Fin n, graphHessianMatrix T2 x₀ k k) =
      -(4 * ∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        graphHessianMatrix u x₀ a b * graphHessianMatrix u x₀ a i *
          graphHessianMatrix u x₀ i j * graphHessianMatrix u x₀ j b) := by
    have hterm (k : Fin n) : graphHessianMatrix T2 x₀ k k =
        -4 * ∑ a : Fin n, (∑ l : Fin n,
          graphHessianMatrix u x₀ k l * graphHessianMatrix u x₀ l a) ^ 2 := by
      rw [graphHessianMatrix_const_mul ((hD_inv_cd.pow 2).mul hβ_cd) (-2) k k,
        graphHessianMatrix_mul (hD_inv_cd.pow 2) hβ_cd k k, hβ_val, hβ_grad0 k, hD_val]
      simp only [zero_mul, mul_zero, add_zero, zero_add, inv_one, one_pow, one_mul]
      rw [graphHessianMatrix_sum Finset.univ (fun a _ ↦ (hq_cd a).pow 2) k k, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [graphHessianMatrix_sq (hq_cd a) k k, hq_val a, hq_grad a k]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    have htr4 : (∑ k : Fin n, ∑ a : Fin n,
        (∑ l : Fin n, graphHessianMatrix u x₀ k l * graphHessianMatrix u x₀ l a) ^ 2) =
        ∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          graphHessianMatrix u x₀ a b * graphHessianMatrix u x₀ a i *
            graphHessianMatrix u x₀ i j * graphHessianMatrix u x₀ j b := by
      have hsym (p q : Fin n) : graphHessianMatrix u x₀ p q = graphHessianMatrix u x₀ q p :=
        graphHessianMatrix_symm_apply hu2 p q
      have hexp (k a : Fin n) :
          (∑ l : Fin n, graphHessianMatrix u x₀ k l * graphHessianMatrix u x₀ l a) ^ 2 =
            ∑ i : Fin n, ∑ j : Fin n,
              graphHessianMatrix u x₀ a j * graphHessianMatrix u x₀ a i *
                graphHessianMatrix u x₀ i k * graphHessianMatrix u x₀ k j := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hsym a j, hsym a i, hsym i k, hsym k j]; ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_comm]
    rw [htr4]; ring
  -- Evaluate `∑_k ∂_k² T3 = 0`.
  have hα_val : α x₀ = 0 := by simp [α, hp]
  have hα_grad0 (k : Fin n) : (∇ α x₀) k = 0 := by
    rw [gradient_euclidean_apply]
    have hfd : HasFDerivAt α
        (∑ a : Fin n,
          ((∇ u x₀) a • fderiv ℝ (q a) x₀ + q a x₀ • fderiv ℝ (fun y ↦ (∇ u y) a) x₀)) x₀ :=
      HasFDerivAt.fun_sum fun a _ ↦
        ((hg_cd a).differentiableAt (by norm_num)).hasFDerivAt.fun_mul
          ((hq_cd a).differentiableAt (by norm_num)).hasFDerivAt
    rw [hfd.fderiv]; simp [hp, hq_val]
  have hsum_T3 : (∑ k : Fin n, graphHessianMatrix T3 x₀ k k) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [graphHessianMatrix_mul (hD_inv_cd.pow 3) (hα_cd.pow 2) k k]
    have hα2_val : α x₀ ^ 2 = 0 := by simp [hα_val]
    have hα2_grad0 : (∇ (fun y ↦ α y ^ 2) x₀) k = 0 := by
      rw [gradient_euclidean_apply]
      have hd := hα_cd.differentiableAt (by norm_num)
      have hfd : HasFDerivAt (fun y ↦ α y ^ 2) ((2 * α x₀) • fderiv ℝ α x₀) x₀ := by
        simpa [sq, two_mul, add_smul] using hd.hasFDerivAt.fun_mul hd.hasFDerivAt
      rw [hfd.fderiv]; simp [hα_val]
    have hα2_hess0 : graphHessianMatrix (fun y ↦ α y ^ 2) x₀ k k = 0 := by
      rw [graphHessianMatrix_sq hα_cd k k, hα_val, hα_grad0 k]; ring
    rw [hα2_val, hα2_grad0, hα2_hess0]; ring
  rw [hsum_T1, hsum_T2, hsum_T3]; ring

/-- **Direct pointwise Jacobi equation for the Gauss map `ν_u`**: for any `C³` minimal graph `u`
and any constant direction `w ∈ ℝ^{n+1}`,
`Δ_g ⟪ν_u, w⟫ + |A_u|² ⟪ν_u, w⟫ = 0`. -/
theorem graphLaplacian_inner_graphUpwardNormal {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 3 u x)
    (hH : ∀ᶠ y in 𝓝 x, graphMeanCurvature u y = 0) (w : EuclideanSpace ℝ (Fin (n + 1))) :
    graphLaplacian u (fun y ↦ ⟪graphUpwardNormal u y, w⟫) x +
      graphSecondFFNormSq u x * ⟪graphUpwardNormal u x, w⟫ = 0 := by
  have hu2 : ContDiffAt ℝ 2 u x := hu.of_le (by norm_num)
  have hH_x : graphMeanCurvature u x = 0 := hH.self_of_nhds
  let f₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (graphAreaElement u y)⁻¹
  let fk (k : Fin n) : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ (graphAreaElement u y)⁻¹ * (∇ u y) k
  have hf₀_cd : ContDiffAt ℝ 2 f₀ x :=
    (contDiffAt_graphAreaElement (k := 2) (by simpa using hu)).inv (graphAreaElement_ne_zero u x)
  have hfk_cd (k : Fin n) : ContDiffAt ℝ 2 (fk k) x :=
    hf₀_cd.mul (contDiffAt_grad_coord (k := 2) (by simpa using hu) k)
  have hfun : (fun y ↦ ⟪graphUpwardNormal u y, w⟫) =
      fun y ↦ w (Fin.last n) * f₀ y + ∑ k : Fin n, (-w k.castSucc) * fk k y := by
    ext y; rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp only [graphUpwardNormal_castSucc, graphUpwardNormal_last, RCLike.inner_apply,
      conj_trivial, f₀, fk]
    rw [add_comm]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hcd_w : ContDiffAt ℝ 2 (fun y ↦ ⟪graphUpwardNormal u y, w⟫) x := by
    rw [hfun]; exact ((contDiffAt_const (c := w (Fin.last n))).mul hf₀_cd).add
      (ContDiffAt.sum fun k _ ↦ (contDiffAt_const (c := -w k.castSucc)).mul (hfk_cd k))
  have hH_lin (i j : Fin n) :
      graphHessianMatrix (fun y ↦ ⟪graphUpwardNormal u y, w⟫) x i j =
        w (Fin.last n) * graphHessianMatrix f₀ x i j +
          ∑ k : Fin n, (-w k.castSucc) * graphHessianMatrix (fk k) x i j := by
    rw [hfun, graphHessianMatrix_add ((contDiffAt_const (c := w (Fin.last n))).mul hf₀_cd)
      (ContDiffAt.sum fun k _ ↦ (contDiffAt_const (c := -w k.castSucc)).mul (hfk_cd k)) i j,
      graphHessianMatrix_const_mul hf₀_cd (w (Fin.last n)) i j,
      graphHessianMatrix_sum Finset.univ
        (fun k _ ↦ (contDiffAt_const (c := -w k.castSucc)).mul (hfk_cd k)) i j]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ graphHessianMatrix_const_mul (hfk_cd k) _ i j
  have hlap_lin : graphLaplacian u (fun y ↦ ⟪graphUpwardNormal u y, w⟫) x =
      w (Fin.last n) * graphLaplacian u f₀ x +
        ∑ k : Fin n, (-w k.castSucc) * graphLaplacian u (fk k) x := by
    rw [graphLaplacian_eq_sum_of_minimal hu2 hcd_w hH_x,
      graphLaplacian_eq_sum_of_minimal hu2 hf₀_cd hH_x]
    simp_rw [graphLaplacian_eq_sum_of_minimal hu2 (hfk_cd _) hH_x, hH_lin, mul_add,
      Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    · have h1 : (∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u x) i j *
          ∑ k : Fin n, (-w k.castSucc) * graphHessianMatrix (fk k) x i j) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            invGraphMetricMatrix (∇ u x) i j *
              ((-w k.castSucc) * graphHessianMatrix (fk k) x i j) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
      rw [h1]; conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_rhs => rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hfk_lap (k : Fin n) : graphLaplacian u (fk k) x = -fk k x * graphSecondFFNormSq u x :=
    graphLaplacian_inv_graphAreaElement_mul_grad hu hH k
  rw [hlap_lin, graphLaplacian_inv_graphAreaElement hu hH]
  simp_rw [hfk_lap, congrFun hfun x, mul_add, Finset.mul_sum]
  have hsum_eq : (∑ k : Fin n, -w k.castSucc * (-fk k x * graphSecondFFNormSq u x)) =
      -(∑ k : Fin n, graphSecondFFNormSq u x * (-w k.castSucc * fk k x)) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum_eq]; ring

/-- Local `C^k` regularity of `graphSecondFFNormSq u` when `u` is `C^{k+2}` at `x₀`. -/
lemma contDiffAt_graphSecondFFNormSq {n k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ (k + 2 : ℕ) u x₀) :
    ContDiffAt ℝ (k : ℕ) (graphSecondFFNormSq u) x₀ := by
  have hu_g : ContDiffAt ℝ ((k : ℕ) + 1 : ℕ) u x₀ := hu.of_le (by norm_cast; omega)
  have hg_cd (l : Fin n) : ContDiffAt ℝ (k : ℕ) (fun y ↦ (∇ u y) l) x₀ :=
    contDiffAt_grad_coord (k := k) (by simpa using hu_g) l
  have hH_cd (a b : Fin n) : ContDiffAt ℝ (k : ℕ) (fun y ↦ graphHessianMatrix u y a b) x₀ :=
    contDiffAt_graphHessianMatrix_entry (k := k) (by simpa using hu) a b
  have hD_cd : ContDiffAt ℝ (k : ℕ) (fun y ↦ 1 + ‖∇ u y‖ ^ 2) x₀ := by
    have heq : (fun y ↦ 1 + ‖∇ u y‖ ^ 2) = fun y ↦ 1 + ∑ l : Fin n, ((∇ u y) l) ^ 2 :=
      funext fun y ↦ by rw [EuclideanSpace.real_norm_sq_eq]
    rw [heq]; exact contDiffAt_const.add (ContDiffAt.sum fun l _ ↦ (hg_cd l).pow 2)
  have hD_inv : ContDiffAt ℝ (k : ℕ) (fun y ↦ (1 + ‖∇ u y‖ ^ 2)⁻¹) x₀ :=
    hD_cd.inv (by positivity)
  have hq_cd (j : Fin n) :
      ContDiffAt ℝ (k : ℕ) (fun y ↦ ∑ l : Fin n, (∇ u y) l * graphHessianMatrix u y l j) x₀ :=
    ContDiffAt.sum fun l _ ↦ (hg_cd l).mul (hH_cd l j)
  have hγ_cd : ContDiffAt ℝ (k : ℕ)
      (fun y ↦ ∑ a : Fin n, ∑ b : Fin n, graphHessianMatrix u y a b ^ 2) x₀ :=
    ContDiffAt.sum fun a _ ↦ ContDiffAt.sum fun b _ ↦ (hH_cd a b).pow 2
  have hβ_cd : ContDiffAt ℝ (k : ℕ)
      (fun y ↦ ∑ a : Fin n, (∑ l : Fin n, (∇ u y) l * graphHessianMatrix u y l a) ^ 2) x₀ :=
    ContDiffAt.sum fun a _ ↦ (hq_cd a).pow 2
  have hα_cd : ContDiffAt ℝ (k : ℕ)
      (fun y ↦ ∑ a : Fin n, (∇ u y) a *
        (∑ l : Fin n, (∇ u y) l * graphHessianMatrix u y l a)) x₀ :=
    ContDiffAt.sum fun a _ ↦ (hg_cd a).mul (hq_cd a)
  have hev : graphSecondFFNormSq u =ᶠ[𝓝 x₀] fun y ↦
      (1 + ‖∇ u y‖ ^ 2)⁻¹ *
        ((∑ a : Fin n, ∑ b : Fin n, graphHessianMatrix u y a b ^ 2) -
          2 * (1 + ‖∇ u y‖ ^ 2)⁻¹ *
            (∑ a : Fin n, (∑ l : Fin n, (∇ u y) l * graphHessianMatrix u y l a) ^ 2) +
          (1 + ‖∇ u y‖ ^ 2)⁻¹ ^ 2 *
            (∑ a : Fin n, (∇ u y) a *
              (∑ l : Fin n, (∇ u y) l * graphHessianMatrix u y l a)) ^ 2) := by
    filter_upwards [hu.eventually (by
      intro h; exact ENat.natCast_ne_top (k + 2) (WithTop.coe_injective h))] with y hy
    exact graphSecondFFNormSq_eq_expanded (hy.of_le (by norm_cast; omega))
  exact (hD_inv.mul ((hγ_cd.sub (((contDiffAt_const (c := (2 : ℝ))).mul hD_inv).mul hβ_cd)).add
    ((hD_inv.pow 2).mul (hα_cd.pow 2)))).congr_of_eventuallyEq hev

/-- First derivative of `|A_u|²` at a critical point `∇u(x₀) = 0`:
`∂_k (|A_u|²)(x₀) = 2 ∑_{a,b} u_{ab}(x₀) ∂_k u_{ab}(x₀)`. -/
lemma fderiv_graphSecondFFNormSq_at_grad_zero {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 3 u x₀) (hp : ∇ u x₀ = 0) (k : Fin n) :
    fderiv ℝ (graphSecondFFNormSq u) x₀ (EuclideanSpace.single k 1) =
      2 * ∑ a : Fin n, ∑ b : Fin n,
        graphHessianMatrix u x₀ a b * graphHessianMatrix (fun y ↦ (∇ u y) k) x₀ a b := by
  let D : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ 1 + ‖∇ u y‖ ^ 2
  let q (j : Fin n) : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ ∑ l : Fin n, (∇ u y) l * graphHessianMatrix u y l j
  let γ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ ∑ a : Fin n, ∑ b : Fin n, graphHessianMatrix u y a b ^ 2
  let β : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∑ a : Fin n, q a y ^ 2
  let α : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∑ a : Fin n, (∇ u y) a * q a y
  have hg_d (l : Fin n) : DifferentiableAt ℝ (fun y ↦ (∇ u y) l) x₀ :=
    (contDiffAt_grad_coord (k := 1) (by simpa using hu.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))
      l).differentiableAt one_ne_zero
  have hH_d (a b : Fin n) : DifferentiableAt ℝ (fun y ↦ graphHessianMatrix u y a b) x₀ :=
    (contDiffAt_graphHessianMatrix_entry (k := 1) (by simpa using hu) a b).differentiableAt
      one_ne_zero
  let Z : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := 0
  have hD_fd : HasFDerivAt D Z x₀ := by
    have heq : D = fun y ↦ 1 + ∑ l : Fin n, ((∇ u y) l) ^ 2 :=
      funext fun y ↦ by dsimp only [D]; rw [EuclideanSpace.real_norm_sq_eq]
    rw [heq]
    have hsum : HasFDerivAt (fun y ↦ ∑ l : Fin n, ((∇ u y) l) ^ 2)
        (∑ l : Fin n, (2 * (∇ u x₀) l) • fderiv ℝ (fun y ↦ (∇ u y) l) x₀) x₀ :=
      HasFDerivAt.fun_sum fun l _ ↦ by
        simpa [sq, two_mul, add_smul] using (hg_d l).hasFDerivAt.fun_mul (hg_d l).hasFDerivAt
    simpa [Z, hp] using hsum.const_add (1 : ℝ)
  have hD_inv_fd : HasFDerivAt (fun y ↦ (D y)⁻¹) Z x₀ := by
    have h := (hasDerivAt_inv (by positivity : D x₀ ≠ 0)).comp_hasFDerivAt x₀ hD_fd
    rw [show (-(D x₀ ^ 2)⁻¹) • Z = Z by simp [Z]] at h
    exact h
  have hD_val : D x₀ = 1 := by simp [D, hp]
  have hq_val (a : Fin n) : q a x₀ = 0 := by simp [q, hp]
  have hq_d (a : Fin n) : DifferentiableAt ℝ (q a) x₀ :=
    DifferentiableAt.fun_sum fun l _ ↦ (hg_d l).mul (hH_d l a)
  have hβ_val : β x₀ = 0 := by simp [β, hq_val]
  have hβ_fd : HasFDerivAt β Z x₀ := by
    have h : HasFDerivAt β (∑ a : Fin n, (2 * q a x₀) • fderiv ℝ (q a) x₀) x₀ :=
      HasFDerivAt.fun_sum fun a _ ↦ by
        simpa [sq, two_mul, add_smul] using (hq_d a).hasFDerivAt.fun_mul (hq_d a).hasFDerivAt
    simpa [Z, hq_val] using h
  have hα_val : α x₀ = 0 := by simp [α, hp]
  have hα_d : DifferentiableAt ℝ α x₀ :=
    DifferentiableAt.fun_sum fun a _ ↦ (hg_d a).mul (hq_d a)
  have hα2_fd : HasFDerivAt (fun y ↦ α y ^ 2) Z x₀ := by
    simpa [Z, sq, hα_val] using hα_d.hasFDerivAt.fun_mul hα_d.hasFDerivAt
  have hγ_fd : HasFDerivAt γ
      (∑ a : Fin n, ∑ b : Fin n,
        (2 * graphHessianMatrix u x₀ a b) •
          fderiv ℝ (fun y ↦ graphHessianMatrix u y a b) x₀) x₀ :=
    HasFDerivAt.fun_sum fun a _ ↦ HasFDerivAt.fun_sum fun b _ ↦ by
      simpa [sq, two_mul, add_smul] using (hH_d a b).hasFDerivAt.fun_mul (hH_d a b).hasFDerivAt
  have hT1_fd : HasFDerivAt (fun y ↦ (D y)⁻¹ * γ y)
      (∑ a : Fin n, ∑ b : Fin n,
        (2 * graphHessianMatrix u x₀ a b) •
          fderiv ℝ (fun y ↦ graphHessianMatrix u y a b) x₀) x₀ := by
    simpa [Z, hD_val] using hD_inv_fd.fun_mul hγ_fd
  have hD2_fd : HasFDerivAt (fun y ↦ (D y)⁻¹ ^ 2) Z x₀ := by
    simpa [Z, sq] using hD_inv_fd.fun_mul hD_inv_fd
  have hT2_fd : HasFDerivAt (fun y ↦ -2 * ((D y)⁻¹ ^ 2 * β y)) Z x₀ := by
    simpa [Z, hβ_val] using (hD2_fd.fun_mul hβ_fd).const_mul (-2 : ℝ)
  have hT3_fd : HasFDerivAt (fun y ↦ (D y)⁻¹ ^ 3 * α y ^ 2) Z x₀ := by
    have hD3 : HasFDerivAt (fun y ↦ (D y)⁻¹ ^ 3) Z x₀ := by
      simpa [Z, pow_succ] using hD2_fd.fun_mul hD_inv_fd
    simpa [Z, hα_val] using hD3.fun_mul hα2_fd
  have hev_A2 : graphSecondFFNormSq u =ᶠ[𝓝 x₀]
      fun y ↦ (D y)⁻¹ * γ y + -2 * ((D y)⁻¹ ^ 2 * β y) + (D y)⁻¹ ^ 3 * α y ^ 2 := by
    filter_upwards [hu.eventually (by simp)] with y hy
    rw [graphSecondFFNormSq_eq_expanded (hy.of_le (by norm_num))]
    dsimp only [D, γ, β, α, q]; ring
  have hA2_fd : HasFDerivAt (graphSecondFFNormSq u)
      (∑ a : Fin n, ∑ b : Fin n,
        (2 * graphHessianMatrix u x₀ a b) •
          fderiv ℝ (fun y ↦ graphHessianMatrix u y a b) x₀) x₀ := by
    have hsum := (hT1_fd.fun_add hT2_fd).fun_add hT3_fd
    simp only [Z, add_zero] at hsum
    exact hsum.congr_of_eventuallyEq hev_A2
  rw [hA2_fd.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    fderiv_graphHessianMatrix_eq_hessian_grad hu]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- **Simons conical radial excess inequality at a critical point `∇u(x₀) = 0`**:
for a locally 1-homogeneous `C⁴` minimal graph `u` near a radial point `x₀ = R₀ • e_{i₀}` (`R₀ > 0`)
with `∇u(x₀) = 0`, and any `ε > 0`, the regularized norm `f_ε = √(|A_u|² + ε²)` satisfies
`2 R₀⁻² |A_u(x₀)|² ≤ f_ε(x₀) Δ_g f_ε(x₀) + |A_u(x₀)|² f_ε(x₀)²` with exact constant `2` and zero
`ε`-loss. -/
theorem conical_simons_radial_excess_at_grad_zero {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {i₀ : Fin n} {R₀ ε : ℝ} (hR₀ : 0 < R₀) (hε : 0 < ε)
    (hu : ContDiffAt ℝ 4 u (R₀ • EuclideanSpace.single i₀ 1))
    (hH : ∀ᶠ y in 𝓝 (R₀ • EuclideanSpace.single i₀ 1), graphMeanCurvature u y = 0)
    (hp : ∇ u (R₀ • EuclideanSpace.single i₀ 1) = 0)
    (hhom : ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin n) in 𝓝 (1, R₀ • EuclideanSpace.single i₀ 1),
      u (p.1 • p.2) = p.1 * u p.2) :
    let x₀ := R₀ • EuclideanSpace.single i₀ 1
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ √(graphSecondFFNormSq u y + ε ^ 2)
    2 * R₀⁻¹ ^ 2 * graphSecondFFNormSq u x₀ ≤
      f x₀ * graphLaplacian u f x₀ + graphSecondFFNormSq u x₀ * f x₀ ^ 2 := by
  intro x₀ f
  have hu3 : ContDiffAt ℝ 3 u x₀ := hu.of_le (by norm_num)
  have hu2 : ContDiffAt ℝ 2 u x₀ := hu.of_le (by norm_num)
  have hR₀_ne : R₀ ≠ 0 := hR₀.ne'
  have hproj_single (j a : Fin n) :
      (EuclideanSpace.proj j) (EuclideanSpace.single a (1 : ℝ)) = if j = a then 1 else 0 := by
    change (EuclideanSpace.single a (1 : ℝ)) j = _
    simp
  -- Step 1: Euler's identity `∑ j, y j * (∇ u y) j = u y` near `x₀`.
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hhom
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := hhom
  have heuler : (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, y j * (∇ u y) j) =ᶠ[𝓝 x₀] u := by
    filter_upwards [hQ, hu.eventually (by simp)] with y hyQ hy_cd
    have hy1 : DifferentiableAt ℝ u y := hy_cd.differentiableAt (by norm_num)
    have hd_lhs : HasDerivAt (fun t : ℝ ↦ u (t • y)) (fderiv ℝ u y y) 1 := by
      have hline : HasDerivAt (fun t : ℝ ↦ t • y) y 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const y
      have hy_at : HasFDerivAt u (fderiv ℝ u y) ((1 : ℝ) • y) := by
        simpa [one_smul] using hy1.hasFDerivAt
      exact hy_at.comp_hasDerivAt 1 hline
    have hd_rhs : HasDerivAt (fun t : ℝ ↦ t * u y) (u y) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const (u y)
    have hev_t : (fun t : ℝ ↦ u (t • y)) =ᶠ[𝓝 (1 : ℝ)] fun t ↦ t * u y :=
      hP.mono fun t ht ↦ hPQ ht hyQ
    have hval : fderiv ℝ u y y = u y := (hd_lhs.congr_of_eventuallyEq hev_t.symm).unique hd_rhs
    have hy_sum : y = ∑ j : Fin n, y j • EuclideanSpace.single j (1 : ℝ) := by
      ext i; simp [Pi.single_apply]
    rw [← hval]; conv_rhs => arg 2; rw [hy_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, ← gradient_euclidean_apply]
  -- Step 2: Differentiate Euler's identity: `∑ j, y j * H_{a, j}(y) = 0` near `x₀`.
  have hrad_H (a : Fin n) :
      (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, y j * graphHessianMatrix u y a j) =ᶠ[𝓝 x₀]
        fun _ ↦ (0 : ℝ) := by
    filter_upwards [heuler.eventuallyEq_nhds, hu.eventually (by simp)] with y hy_eq hy_cd
    have hy2 : ContDiffAt ℝ 2 u y := hy_cd.of_le (by norm_num)
    have hfd_lhs : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, z j * (∇ u z) j)
        (∑ j : Fin n,
          (y j • fderiv ℝ (fun z ↦ (∇ u z) j) y +
           (∇ u y) j • EuclideanSpace.proj j)) y :=
      HasFDerivAt.fun_sum fun j _ ↦
        (EuclideanSpace.proj j).hasFDerivAt.fun_mul
          ((contDiffAt_grad_coord (k := 1) (by simpa using hy2) j).differentiableAt
            one_ne_zero).hasFDerivAt
    have heq := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (EuclideanSpace.single a 1))
      ((hfd_lhs.congr_of_eventuallyEq hy_eq.symm).unique
        (hy2.differentiableAt (by norm_num)).hasFDerivAt)
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, smul_eq_mul,
      fderiv_grad_coord_eq_graphHessianMatrix hy2, hproj_single, Finset.sum_add_distrib,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ← gradient_euclidean_apply] at heq
    linarith
  -- Step 3: Evaluate `H_{a, i₀} = 0` and `T_{a, b, i₀} = -R₀⁻¹ H_{a, b}` at `x₀`.
  let H : Matrix (Fin n) (Fin n) ℝ := graphHessianMatrix u x₀
  let T : Fin n → Fin n → Fin n → ℝ :=
    fun a b k ↦ graphHessianMatrix (fun y ↦ (∇ u y) k) x₀ a b
  have hH_sym (a b : Fin n) : H a b = H b a := graphHessianMatrix_symm_apply hu2 a b
  have hT_sym12 (a b k : Fin n) : T a b k = T b a k :=
    graphHessianMatrix_symm_apply (contDiffAt_grad_coord (k := 2) (by simpa using hu3) k) a b
  have hT_sym13 (a b k : Fin n) : T a b k = T k b a := hessian_grad_symm_outer hu3 a b k
  have hT_sym23 (a b k : Fin n) : T a b k = T a k b := by
    rw [hT_sym12 a b k, hT_sym13 b a k, hT_sym12 k a b]
  have hx₀_coord (j : Fin n) : x₀ j = if j = i₀ then R₀ else 0 := by
    simp [x₀]
  have hH_i0 (a : Fin n) : H a i₀ = 0 := by
    have h0 := (hrad_H a).self_of_nhds
    simp only [hx₀_coord, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
    exact (mul_eq_zero.mp h0).resolve_left hR₀_ne
  have hH_i0' (a : Fin n) : H i₀ a = 0 := by rw [hH_sym, hH_i0]
  have hT_i0_mid (a b : Fin n) : T a i₀ b = -R₀⁻¹ * H a b := by
    have hfd_lhs : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, y j * graphHessianMatrix u y a j)
        (∑ j : Fin n,
          (x₀ j • fderiv ℝ (fun y ↦ graphHessianMatrix u y a j) x₀ +
           H a j • EuclideanSpace.proj j)) x₀ :=
      HasFDerivAt.fun_sum fun j _ ↦
        (EuclideanSpace.proj j).hasFDerivAt.fun_mul
          ((contDiffAt_graphHessianMatrix_entry (k := 1) (by simpa using hu3) a j).differentiableAt
            one_ne_zero).hasFDerivAt
    have heq := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (EuclideanSpace.single b 1))
      ((hfd_lhs.congr_of_eventuallyEq (hrad_H a).symm).unique (hasFDerivAt_const (0 : ℝ) x₀))
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, smul_eq_mul,
      fderiv_graphHessianMatrix_eq_hessian_grad hu3, hproj_single, Finset.sum_add_distrib,
      hx₀_coord, ite_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, zero_apply] at heq
    have hlin : R₀ * T a i₀ b + H a b = 0 := heq
    field_simp [hR₀_ne]; linarith
  have hT_i0_last (a b : Fin n) : T a b i₀ = -R₀⁻¹ * H a b := by
    rw [hT_sym23, hT_i0_mid]
  have hT_i0_first (a b : Fin n) : T i₀ a b = -R₀⁻¹ * H a b := by
    rw [hT_sym12, hT_i0_mid, hH_sym]
  -- Step 4: Relate `f(x₀) Δ_g f(x₀)` to `Δ_g(|A|²)(x₀)` and `|∇(|A|²)(x₀)|²` via `f² = |A|² + ε²`.
  let A2 : ℝ := graphSecondFFNormSq u x₀
  let F : ℝ := f x₀
  have hA2_nn : 0 ≤ A2 := graphSecondFFNormSq_nonneg hu2
  have hF_sq : F ^ 2 = A2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hF_pos : 0 < F := Real.sqrt_pos.mpr (by positivity)
  have hA2_cd : ContDiffAt ℝ 2 (graphSecondFFNormSq u) x₀ := contDiffAt_graphSecondFFNormSq hu
  have hf_cd : ContDiffAt ℝ 2 f x₀ :=
    (Real.contDiffAt_sqrt (by positivity : A2 + ε ^ 2 ≠ 0)).comp x₀
      (hA2_cd.add contDiffAt_const)
  have hf_sq_ev : (fun y ↦ f y ^ 2) =ᶠ[𝓝 x₀] fun y ↦ graphSecondFFNormSq u y + ε ^ 2 := by
    filter_upwards [hu.eventually (by simp)] with y hy
    exact Real.sq_sqrt (add_nonneg (graphSecondFFNormSq_nonneg (hy.of_le (by norm_num)))
      (sq_nonneg ε))
  have hf_grad (k : Fin n) :
      (∇ f x₀) k =
        (2 * F)⁻¹ * (fderiv ℝ (graphSecondFFNormSq u) x₀ (EuclideanSpace.single k 1)) := by
    have hfd_sq : HasFDerivAt (fun y ↦ f y ^ 2) ((2 * F) • fderiv ℝ f x₀) x₀ := by
      have hd := hf_cd.differentiableAt (by norm_num)
      simpa [sq, two_mul, add_smul] using hd.hasFDerivAt.fun_mul hd.hasFDerivAt
    have hfd_rhs : HasFDerivAt (fun y ↦ graphSecondFFNormSq u y + ε ^ 2)
        (fderiv ℝ (graphSecondFFNormSq u) x₀) x₀ :=
      (hA2_cd.differentiableAt (by norm_num)).hasFDerivAt.add_const (ε ^ 2)
    have heq := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (EuclideanSpace.single k 1))
      ((hfd_sq.congr_of_eventuallyEq hf_sq_ev.symm).unique hfd_rhs)
    simp only [smul_apply, smul_eq_mul] at heq
    rw [← gradient_euclidean_apply f x₀ k] at heq
    have h2F : 2 * F ≠ 0 := by positivity
    field_simp [h2F]; linarith
  have hlap_sq : graphLaplacian u (graphSecondFFNormSq u) x₀ =
      2 * (∑ k : Fin n, (∇ f x₀) k ^ 2) + 2 * F * graphLaplacian u f x₀ := by
    rw [graphLaplacian_at_grad_zero hu2 hA2_cd hp, graphLaplacian_at_grad_zero hu2 hf_cd hp]
    have hH_eq (k : Fin n) :
        graphHessianMatrix (graphSecondFFNormSq u) x₀ k k =
          2 * (∇ f x₀) k ^ 2 + 2 * F * graphHessianMatrix f x₀ k k := by
      have h1 : graphHessianMatrix (fun y ↦ f y ^ 2) x₀ k k =
          graphHessianMatrix (graphSecondFFNormSq u) x₀ k k := by
        rw [graphHessianMatrix_congr_of_eventuallyEq hf_sq_ev k k,
          graphHessianMatrix_add hA2_cd contDiffAt_const k k]
        simp [graphHessianMatrix_apply]
      rw [← h1, graphHessianMatrix_sq hf_cd k k]; ring
    simp_rw [hH_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Step 5: Four-bucket decomposition of `S = ∑_{a,b,k} T_{abk}²` and Cauchy–Schwarz on `G`.
  let U : Finset (Fin n) := Finset.univ.erase i₀
  let S : ℝ := ∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin n, T a b k ^ 2
  let S₀ : ℝ := ∑ a ∈ U, ∑ b ∈ U, ∑ k ∈ U, T a b k ^ 2
  let G : ℝ := ∑ k : Fin n, (fderiv ℝ (graphSecondFFNormSq u) x₀ (EuclideanSpace.single k 1)) ^ 2
  have hA2_U : A2 = ∑ a ∈ U, ∑ b ∈ U, H a b ^ 2 := by
    have h1 : A2 = ∑ a : Fin n, ∑ b : Fin n, H a b ^ 2 :=
      graphSecondFFNormSq_at_grad_zero hu2 hp
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hrow0 : (∑ b : Fin n, H i₀ b ^ 2) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by simp [hH_i0']
    rw [hrow0, zero_add]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hH_i0 a]; ring
  have hS_eq : S = S₀ + 3 * R₀⁻¹ ^ 2 * A2 := by
    have hsplit (φ : Fin n → ℝ) : (∑ x : Fin n, φ x) = φ i₀ + ∑ x ∈ U, φ x :=
      (Finset.add_sum_erase Finset.univ φ (Finset.mem_univ i₀)).symm
    have hA2_R0 : (∑ a ∈ U, ∑ b ∈ U, (-R₀⁻¹ * H a b) ^ 2) = R₀⁻¹ ^ 2 * A2 := by
      rw [hA2_U, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    change (∑ a : Fin n, ∑ b : Fin n, ∑ k : Fin n, T a b k ^ 2) = _
    rw [hsplit]
    have hpart_i0 : (∑ b : Fin n, ∑ k : Fin n, T i₀ b k ^ 2) = R₀⁻¹ ^ 2 * A2 := by
      rw [hsplit]
      have h00 : (∑ k : Fin n, T i₀ i₀ k ^ 2) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [hT_i0_first, hH_i0']; ring
      rw [h00, zero_add]
      have h0U : (∑ b ∈ U, ∑ k : Fin n, T i₀ b k ^ 2) = ∑ b ∈ U, ∑ k ∈ U, (-R₀⁻¹ * H b k) ^ 2 := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [hsplit, hT_i0_first, hH_i0, mul_zero, zero_pow two_ne_zero, zero_add]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hT_i0_first]
      rw [h0U, hA2_R0]
    have hpart_U : (∑ a ∈ U, ∑ b : Fin n, ∑ k : Fin n, T a b k ^ 2) =
        S₀ + 2 * R₀⁻¹ ^ 2 * A2 := by
      have hinner (a : Fin n) : (∑ b : Fin n, ∑ k : Fin n, T a b k ^ 2) =
          (∑ k ∈ U, (-R₀⁻¹ * H a k) ^ 2) +
            ((∑ b ∈ U, (-R₀⁻¹ * H a b) ^ 2) + ∑ b ∈ U, ∑ k ∈ U, T a b k ^ 2) := by
        rw [hsplit]; congr 1
        · rw [hsplit, hT_i0_mid, hH_i0, mul_zero, zero_pow two_ne_zero, zero_add]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [hT_i0_mid]
        · have hb (b : Fin n) : (∑ k : Fin n, T a b k ^ 2) =
              (-R₀⁻¹ * H a b) ^ 2 + ∑ k ∈ U, T a b k ^ 2 := by
            rw [hsplit, hT_i0_last]
          simp_rw [hb, Finset.sum_add_distrib]
      have hsum_U : (∑ a ∈ U, ∑ b : Fin n, ∑ k : Fin n, T a b k ^ 2) =
          (∑ a ∈ U, ∑ k ∈ U, (-R₀⁻¹ * H a k) ^ 2) +
            ((∑ a ∈ U, ∑ b ∈ U, (-R₀⁻¹ * H a b) ^ 2) + S₀) := by
        calc (∑ a ∈ U, ∑ b : Fin n, ∑ k : Fin n, T a b k ^ 2)
            = ∑ a ∈ U, ((∑ k ∈ U, (-R₀⁻¹ * H a k) ^ 2) +
                ((∑ b ∈ U, (-R₀⁻¹ * H a b) ^ 2) + ∑ b ∈ U, ∑ k ∈ U, T a b k ^ 2)) :=
              Finset.sum_congr rfl fun a _ ↦ hinner a
          _ = _ := by simp only [Finset.sum_add_distrib, S₀]
      rw [hsum_U, hA2_R0]; ring
    rw [hpart_i0, hpart_U]; ring
  have hG_le : (1 / 2 : ℝ) * G ≤ 2 * R₀⁻¹ ^ 2 * A2 ^ 2 + 2 * A2 * S₀ := by
    have hd_U (k : Fin n) :
        fderiv ℝ (graphSecondFFNormSq u) x₀ (EuclideanSpace.single k 1) =
          2 * ∑ a ∈ U, ∑ b ∈ U, H a b * T a b k := by
      rw [fderiv_graphSecondFFNormSq_at_grad_zero hu3 hp k]
      congr 1
      change (∑ a : Fin n, ∑ b : Fin n, H a b * T a b k) = _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have h0 : (∑ b : Fin n, H i₀ b * T i₀ b k) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by simp [hH_i0']
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hH_i0, zero_mul, zero_add]
    have hG_split : G =
        (2 * ∑ a ∈ U, ∑ b ∈ U, H a b * T a b i₀) ^ 2 +
          ∑ k ∈ U, (2 * ∑ a ∈ U, ∑ b ∈ U, H a b * T a b k) ^ 2 := by
      dsimp only [G]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      rw [hd_U i₀]; congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hd_U k]
    have hG_i0 : (2 * ∑ a ∈ U, ∑ b ∈ U, H a b * T a b i₀) ^ 2 = 4 * R₀⁻¹ ^ 2 * A2 ^ 2 := by
      have hsum : (∑ a ∈ U, ∑ b ∈ U, H a b * T a b i₀) = -R₀⁻¹ * A2 := by
        rw [hA2_U, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by rw [hT_i0_last]; ring
      rw [hsum]; ring
    have hG_U : (∑ k ∈ U, (2 * ∑ a ∈ U, ∑ b ∈ U, H a b * T a b k) ^ 2) ≤ 4 * A2 * S₀ := by
      have hcs (k : Fin n) :
          (2 * ∑ a ∈ U, ∑ b ∈ U, H a b * T a b k) ^ 2 ≤
            4 * A2 * (∑ a ∈ U, ∑ b ∈ U, T a b k ^ 2) := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (U ×ˢ U)
          (fun p : Fin n × Fin n ↦ H p.1 p.2) (fun p : Fin n × Fin n ↦ T p.1 p.2 k)
        simp only [Finset.sum_product] at h1
        rw [← hA2_U] at h1
        nlinarith
      calc (∑ k ∈ U, (2 * ∑ a ∈ U, ∑ b ∈ U, H a b * T a b k) ^ 2)
          ≤ ∑ k ∈ U, 4 * A2 * (∑ a ∈ U, ∑ b ∈ U, T a b k ^ 2) :=
            Finset.sum_le_sum fun k _ ↦ hcs k
        _ = 4 * A2 * ∑ k ∈ U, ∑ a ∈ U, ∑ b ∈ U, T a b k ^ 2 := by rw [← Finset.mul_sum]
        _ = 4 * A2 * S₀ := by
            congr 1; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    rw [hG_split, hG_i0]; linarith
  -- Step 6: Combine `simons_bochner_at_grad_zero`, `hlap_sq`, `hS_eq`, and `hG_le`.
  have hboch : graphLaplacian u (graphSecondFFNormSq u) x₀ = 2 * S - 2 * A2 ^ 2 :=
    simons_bochner_at_grad_zero hu hH hp
  have hgrad_sum : 2 * (∑ k : Fin n, (∇ f x₀) k ^ 2) = (1 / (2 * F ^ 2)) * G := by
    have hterm (k : Fin n) : (∇ f x₀) k ^ 2 =
        (1 / (4 * F ^ 2)) *
          (fderiv ℝ (graphSecondFFNormSq u) x₀ (EuclideanSpace.single k 1)) ^ 2 := by
      rw [hf_grad k]; field_simp [hF_pos.ne']; ring
    simp_rw [hterm, ← Finset.mul_sum]; field_simp [hF_pos.ne']; ring
  have hmaster : 2 * F ^ 2 * (F * graphLaplacian u f x₀ + A2 * F ^ 2) =
      2 * (A2 + ε ^ 2) * S - (1 / 2 : ℝ) * G + 2 * A2 * ε ^ 2 * F ^ 2 := by
    have h2 : 2 * F * graphLaplacian u f x₀ = 2 * S - 2 * A2 ^ 2 - (1 / (2 * F ^ 2)) * G := by
      linarith [hlap_sq, hboch, hgrad_sum]
    have h3 : 2 * F ^ 3 * graphLaplacian u f x₀ =
        F ^ 2 * (2 * S - 2 * A2 ^ 2) - (1 / 2 : ℝ) * G := by
      have hmul := congrArg (F ^ 2 * ·) h2
      have hne : F ≠ 0 := hF_pos.ne'
      field_simp [hne] at hmul ⊢; linarith
    have h4 : 2 * F ^ 2 * (F * graphLaplacian u f x₀ + A2 * F ^ 2) =
        2 * F ^ 3 * graphLaplacian u f x₀ + 2 * A2 * (F ^ 2) ^ 2 := by ring
    rw [h4, h3, hF_sq]; ring
  have hS₀_nn : 0 ≤ S₀ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hineq : 4 * R₀⁻¹ ^ 2 * A2 * F ^ 2 ≤
      2 * F ^ 2 * (F * graphLaplacian u f x₀ + A2 * F ^ 2) := by
    rw [hmaster, hS_eq, hF_sq]
    have hrem : 0 ≤ 2 * ε ^ 2 * R₀⁻¹ ^ 2 * A2 + 2 * ε ^ 2 * S₀ +
        2 * A2 * ε ^ 2 * (A2 + ε ^ 2) := by positivity
    have hring : 2 * (A2 + ε ^ 2) * (S₀ + 3 * R₀⁻¹ ^ 2 * A2) - 4 * R₀⁻¹ ^ 2 * A2 * (A2 + ε ^ 2) =
        (2 * R₀⁻¹ ^ 2 * A2 ^ 2 + 2 * A2 * S₀) + (2 * ε ^ 2 * R₀⁻¹ ^ 2 * A2 + 2 * ε ^ 2 * S₀) := by
      ring
    linarith [hring, hG_le, hrem]
  have h2F2_pos : 0 < 2 * F ^ 2 := by positivity
  nlinarith

end SimonsBochner

end TauCeti
