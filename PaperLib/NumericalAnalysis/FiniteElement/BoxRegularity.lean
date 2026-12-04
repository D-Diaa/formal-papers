module

public import PaperLib.Analysis.PDE.BoxSineBasis
public import PaperLib.Analysis.Sobolev.Duality.Riesz
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Open-Box Dirichlet $H^2$ Elliptic Regularity and Sine Basis Density

This module establishes $H^2$ elliptic regularity for the homogeneous Dirichlet Poisson problem
$-\Delta u = g$ and proves the density of finite Fourier sine sums in
$H^2(\Omega) \cap H^1_0(\Omega)$ on an arbitrary $(n + 1)$-dimensional open coordinate box
$\Omega = \prod_{i=0}^n (a_i, b_i) \subset \mathbb{R}^{n+1}$ (`TauCeti.PDE.openBox a b` with
$\forall i,\, a_i < b_i$).

## Main declarations

All public declarations live in `namespace PaperLib.FiniteElement`:

* `openBox_subset_slab`, `isCoercive_dirichletForm_openBox`, `openBox_subset_ball`: slab
  containment, Poincaré–Lax–Milgram coercivity of `TauCeti.W1p0.dirichletForm` on `openBox a b`,
  and explicit ball enclosure.
* `coordSecondDerivL`, `norm_iteratedGradient_one_sq_le_sum_coordSecondDeriv`, `weakLaplacianL`,
  `norm_weakLaplacianL_le`, `dirichletForm_eq_inner_neg_weakLaplacianL`: continuous linear
  coordinate weak second partial derivatives $\partial_{x_j}\partial_{x_m}$ and weak Laplacian
  $\Delta_w$ on `Wkp volume (openBox a b) 2 2`, Frobenius domination of the operator-norm Hessian
  seminorm, and weak Green's first identity against $H^1_0(\Omega)$.
* `openBoxSineH2`, `firstOrder_openBoxSineH2_mem_w1p0`, `weakLaplacianL_openBoxSineH2`,
  `inner_coordSecondDerivL_openBoxSineH2_eq_zero`, `norm_coordSecondDerivL_openBoxSineH2_sq_le`,
  `boxH2RegConst`, `norm_sq_sineSum_le`: canonical $H^2(\Omega) \cap H^1_0(\Omega)$ lifts of the
  normalized Dirichlet sine modes, coordinatewise $L^2$-orthogonality of all pure and mixed weak
  second derivatives $\partial_{x_j}\partial_{x_m}\hat{\varphi}_k$, and uniform $H^2$ energy
  bounds for finite spectral Poisson sums.
* `dirichletPoissonH2`, `norm_dirichletPoissonH2_le`, `firstOrder_dirichletPoissonH2_mem_w1p0`,
  `dirichletForm_dirichletPoissonH2_eq`, `eq_dirichletPoissonH2_of_mem_w1p0`,
  `tendsto_sinePartialSum_of_mem_w1p0`: the continuous linear Dirichlet Poisson solution operator
  $L^2(\Omega) \to H^2(\Omega)$, elliptic $H^2$ reconstruction on
  $H^2(\Omega) \cap H^1_0(\Omega)$, and $H^2$-norm convergence of finite Fourier sine partial
  sums (accompanied by a private 1D non-vacuity witness on $(0, \pi)$).
-/

public section

noncomputable section

namespace PaperLib.FiniteElement

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TauCeti.PDE
  TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Real Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Box geometry and slab coercivity -/

section BoxGeometry

variable {n : ℕ}

/-- Every point of `TauCeti.PDE.openBox a b` has coordinate `0` in `Set.Icc (a 0) (b 0)`. -/
theorem openBox_subset_slab {a b : Fin (n + 1) → ℝ} :
    ∀ x ∈ (openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      x 0 ∈ Icc (a 0) (b 0) :=
  fun x hx ↦ ⟨((mem_openBox_iff a b x).mp hx 0).1.le, ((mem_openBox_iff a b x).mp hx 0).2.le⟩

/-- On any open coordinate box `openBox a b` in `ℝ^{n + 1}`, the Dirichlet gradient bilinear form
`TauCeti.W1p0.dirichletForm` is coercive on `H^1_0(openBox a b)`. -/
theorem isCoercive_dirichletForm_openBox (a b : Fin (n + 1) → ℝ) :
    IsCoercive (W1p0.dirichletForm volume (openBox a b)) :=
  W1p0.isCoercive_dirichletForm_of_subset_slab openBox_subset_slab

/-- Explicit open Euclidean ball around the origin containing `TauCeti.PDE.openBox a b`. -/
theorem openBox_subset_ball (a b : Fin (n + 1) → ℝ) :
    (openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      ball 0 (1 + ∑ i : Fin (n + 1), (|a i| + |b i|)) := by
  intro x hx
  rw [mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
  have hsum_nn : 0 ≤ ∑ i : Fin (n + 1), (|a i| + |b i|) :=
    Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hle : Real.sqrt (∑ i : Fin (n + 1), ‖x i‖ ^ 2) ≤ ∑ i : Fin (n + 1), (|a i| + |b i|) := by
    refine Real.sqrt_le_iff.mpr ⟨hsum_nn, (Finset.sum_le_sum fun i _ ↦ ?_).trans
      (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))⟩
    have hxi := (mem_openBox_iff a b x).mp hx i
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
      ⟨by linarith [hxi.1, neg_abs_le (a i), abs_nonneg (b i)],
       by linarith [hxi.2, le_abs_self (b i), abs_nonneg (a i)]⟩) 2
  linarith

end BoxGeometry

/-! ### Coordinate second partial derivatives and weak Laplacian on `H^2` -/

section WeakLaplacian

variable {n : ℕ} {a b : Fin (n + 1) → ℝ}

private lemma norm_coordEntryCLM_le (j m : Fin (n + 1)) :
    ‖(innerSL ℝ (EuclideanSpace.basisFun (Fin (n + 1)) ℝ m)).comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (n + 1)))
          (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun H ↦ ?_
  rw [one_mul, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.apply_apply]
  have hm : ‖EuclideanSpace.basisFun (Fin (n + 1)) ℝ m‖ = 1 :=
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).orthonormal.norm_eq_one m
  have hj : ‖EuclideanSpace.basisFun (Fin (n + 1)) ℝ j‖ = 1 :=
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).orthonormal.norm_eq_one j
  calc ‖⟪EuclideanSpace.basisFun (Fin (n + 1)) ℝ m,
          H (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j)⟫_ℝ‖
      ≤ ‖EuclideanSpace.basisFun (Fin (n + 1)) ℝ m‖ *
          ‖H (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j)‖ := norm_inner_le_norm _ _
    _ = ‖H (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j)‖ := by rw [hm, one_mul]
    _ ≤ ‖H‖ * ‖EuclideanSpace.basisFun (Fin (n + 1)) ℝ j‖ := H.le_opNorm _
    _ = ‖H‖ := by rw [hj, mul_one]

/-- Continuous linear weak second partial derivative operator
`∂_{x_j} ∂_{x_m} : H^2(openBox a b) →L[ℝ] L^2(openBox a b)` sending `u` to the `L^2` equivalence
class of `x ↦ ⟪(Wkp.iteratedGradient 1 u x) (e j), e m⟫_ℝ`. -/
def coordSecondDerivL (j m : Fin (n + 1)) :
    Wkp volume (openBox a b) 2 2 →L[ℝ]
      Lp ℝ 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
  (((innerSL ℝ (EuclideanSpace.basisFun (Fin (n + 1)) ℝ m)).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (n + 1)))
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j))).compLpL 2
    (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1)))))).comp
    (Wkp.iteratedGradientL 1)

/-- Definitional composition formula for `PaperLib.FiniteElement.coordSecondDerivL`. -/
theorem coordSecondDerivL_def (j m : Fin (n + 1)) :
    coordSecondDerivL (a := a) (b := b) j m =
      (((innerSL ℝ (EuclideanSpace.basisFun (Fin (n + 1)) ℝ m)).comp
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (n + 1)))
            (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j))).compLpL 2
        (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1)))))).comp
        (Wkp.iteratedGradientL 1) := by rfl

/-- Almost-everywhere evaluation of `PaperLib.FiniteElement.coordSecondDerivL j m u`. -/
theorem coordSecondDerivL_apply_ae (j m : Fin (n + 1)) (u : Wkp volume (openBox a b) 2 2) :
    ∀ᵐ x ∂volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      coordSecondDerivL j m u x =
        ⟪(Wkp.iteratedGradient 1 u x) (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j),
          EuclideanSpace.basisFun (Fin (n + 1)) ℝ m⟫_ℝ := by
  let L := (innerSL ℝ (EuclideanSpace.basisFun (Fin (n + 1)) ℝ m)).comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (n + 1)))
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j))
  rw [coordSecondDerivL_def, ContinuousLinearMap.comp_apply, Wkp.iteratedGradientL_apply]
  filter_upwards [L.coeFn_compLpL (Wkp.iteratedGradient 1 u)] with x hx
  rw [hx, ContinuousLinearMap.comp_apply, innerSL_apply_apply, ContinuousLinearMap.apply_apply,
    real_inner_comm]

/-- Each coordinate weak second partial derivative is a norm contraction on `H^2(openBox a b)`. -/
theorem norm_coordSecondDerivL_apply_le (j m : Fin (n + 1))
    (u : Wkp volume (openBox a b) 2 2) :
    ‖coordSecondDerivL j m u‖ ≤ ‖u‖ := by
  let L := (innerSL ℝ (EuclideanSpace.basisFun (Fin (n + 1)) ℝ m)).comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (n + 1)))
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j))
  rw [coordSecondDerivL_def, ContinuousLinearMap.comp_apply, Wkp.iteratedGradientL_apply]
  have h1 : ‖L.compLpL 2
      (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1)))))
      (Wkp.iteratedGradient 1 u)‖ ≤
      ‖L‖ * ‖Wkp.iteratedGradient 1 u‖ :=
    ContinuousLinearMap.norm_compLp_le L (Wkp.iteratedGradient 1 u)
  calc ‖(L.compLpL 2 _) (Wkp.iteratedGradient 1 u)‖
      ≤ ‖L‖ * ‖Wkp.iteratedGradient 1 u‖ := h1
    _ ≤ 1 * ‖Wkp.iteratedGradient 1 u‖ :=
        mul_le_mul_of_nonneg_right (norm_coordEntryCLM_le j m) (norm_nonneg _)
    _ = ‖Wkp.iteratedGradient 1 u‖ := one_mul _
    _ ≤ ‖u‖ := Wkp.norm_iteratedGradient_le 1 u

private lemma opNorm_sq_le_sum_coordEntry_sq
    (H : IteratedGradient (EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ‖H‖ ^ 2 ≤ ∑ j : Fin (n + 1), ∑ m : Fin (n + 1),
      ⟪H (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j),
        EuclideanSpace.basisFun (Fin (n + 1)) ℝ m⟫_ℝ ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let S := ∑ j : Fin (n + 1), ∑ m : Fin (n + 1), ⟪H (e j), e m⟫_ℝ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hop : ‖H‖ ≤ Real.sqrt S := by
    refine ContinuousLinearMap.opNorm_le_bound H (Real.sqrt_nonneg S) fun v ↦ ?_
    have hv_exp : H v = ∑ j : Fin (n + 1), ⟪e j, v⟫_ℝ • H (e j) := by
      conv_lhs => rw [← e.sum_repr v]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, e.repr_apply_apply]
    have hnorm_Hv : ‖H v‖ ^ 2 =
        ∑ m : Fin (n + 1), (∑ j : Fin (n + 1), ⟪e j, v⟫_ℝ * ⟪H (e j), e m⟫_ℝ) ^ 2 := by
      rw [← e.sum_sq_inner_left (H v)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hv_exp, sum_inner]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_left, RCLike.conj_to_real]
    have hcs : ∀ m : Fin (n + 1),
        (∑ j : Fin (n + 1), ⟪e j, v⟫_ℝ * ⟪H (e j), e m⟫_ℝ) ^ 2 ≤
          (∑ j : Fin (n + 1), ⟪e j, v⟫_ℝ ^ 2) * ∑ j : Fin (n + 1), ⟪H (e j), e m⟫_ℝ ^ 2 :=
      fun m ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hv_sq : ∑ j : Fin (n + 1), ⟪e j, v⟫_ℝ ^ 2 = ‖v‖ ^ 2 := e.sum_sq_inner_right v
    have hsq_le : ‖H v‖ ^ 2 ≤ S * ‖v‖ ^ 2 := by
      calc ‖H v‖ ^ 2
          = ∑ m : Fin (n + 1), (∑ j : Fin (n + 1), ⟪e j, v⟫_ℝ * ⟪H (e j), e m⟫_ℝ) ^ 2 :=
            hnorm_Hv
        _ ≤ ∑ m : Fin (n + 1),
              (∑ j : Fin (n + 1), ⟪e j, v⟫_ℝ ^ 2) * ∑ j : Fin (n + 1), ⟪H (e j), e m⟫_ℝ ^ 2 :=
            Finset.sum_le_sum fun m _ ↦ hcs m
        _ = ‖v‖ ^ 2 * ∑ m : Fin (n + 1), ∑ j : Fin (n + 1), ⟪H (e j), e m⟫_ℝ ^ 2 := by
            rw [hv_sq, ← Finset.mul_sum]
        _ = S * ‖v‖ ^ 2 := by dsimp [S]; rw [Finset.sum_comm, mul_comm]
    exact (Real.le_sqrt_of_sq_le hsq_le).trans_eq
      (by rw [Real.sqrt_mul hS_nn, Real.sqrt_sq (norm_nonneg v)])
  exact (pow_le_pow_left₀ (norm_nonneg H) hop 2).trans_eq (Real.sq_sqrt hS_nn)

/-- Pointwise operator-norm domination yields the global Frobenius-over-operator bound
`‖Wkp.iteratedGradient 1 u‖ ^ 2 ≤ ∑ j, ∑ m, ‖coordSecondDerivL j m u‖ ^ 2` on `H^2(openBox a b)`. -/
theorem norm_iteratedGradient_one_sq_le_sum_coordSecondDeriv
    (u : Wkp volume (openBox a b) 2 2) :
    ‖Wkp.iteratedGradient 1 u‖ ^ 2 ≤
      ∑ j : Fin (n + 1), ∑ m : Fin (n + 1), ‖coordSecondDerivL j m u‖ ^ 2 := by
  let μ := volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1))))
  rw [← Lp.integral_norm_sq_eq_norm_sq (Wkp.iteratedGradient 1 u)]
  have hterm : ∀ j m : Fin (n + 1),
      ‖coordSecondDerivL j m u‖ ^ 2 = ∫ x, (coordSecondDerivL j m u x) ^ 2 ∂μ := by
    intro j m
    rw [← Lp.integral_norm_sq_eq_norm_sq (coordSecondDerivL j m u)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
  simp_rw [hterm]
  have hint : ∀ j m : Fin (n + 1), Integrable (fun x ↦ (coordSecondDerivL j m u x) ^ 2) μ := by
    intro j m
    have h1 := (Lp.memLp (coordSecondDerivL j m u)).norm.integrable_sq
    exact h1.congr (Eventually.of_forall fun x ↦ by simp only [Real.norm_eq_abs, sq_abs])
  have hsum_int :
      (∑ j : Fin (n + 1), ∑ m : Fin (n + 1), ∫ x, (coordSecondDerivL j m u x) ^ 2 ∂μ) =
        ∫ x, (∑ j : Fin (n + 1), ∑ m : Fin (n + 1), (coordSecondDerivL j m u x) ^ 2) ∂μ := by
    rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun m _ ↦ hint j m]
    exact Finset.sum_congr rfl fun j _ ↦
      (integral_finsetSum Finset.univ fun m _ ↦ hint j m).symm
  rw [hsum_int]
  refine integral_mono_ae (Lp.memLp (Wkp.iteratedGradient 1 u)).norm.integrable_sq
    (integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun m _ ↦ hint j m) ?_
  have hae : ∀ᵐ x ∂μ, ∀ j m : Fin (n + 1),
      coordSecondDerivL j m u x =
        ⟪(Wkp.iteratedGradient 1 u x) (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j),
          EuclideanSpace.basisFun (Fin (n + 1)) ℝ m⟫_ℝ := by
    rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro m
    exact coordSecondDerivL_apply_ae j m u
  filter_upwards [hae] with x hx
  simp_rw [hx]
  exact opNorm_sq_le_sum_coordEntry_sq (Wkp.iteratedGradient 1 u x)

/-- Continuous linear weak Laplacian operator
`Δ_w = ∑ i, ∂_{x_i}^2 : H^2(openBox a b) →L[ℝ] L^2(openBox a b)`. -/
def weakLaplacianL :
    Wkp volume (openBox a b) 2 2 →L[ℝ]
      Lp ℝ 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
  ∑ i : Fin (n + 1), coordSecondDerivL i i

/-- Definitional sum expansion of `PaperLib.FiniteElement.weakLaplacianL`. -/
theorem weakLaplacianL_def :
    weakLaplacianL (a := a) (b := b) = ∑ i : Fin (n + 1), coordSecondDerivL i i := by rfl

/-- Evaluation of `PaperLib.FiniteElement.weakLaplacianL` as the finite sum of diagonal
coordinate weak second derivatives. -/
theorem weakLaplacianL_apply (u : Wkp volume (openBox a b) 2 2) :
    weakLaplacianL u = ∑ i : Fin (n + 1), coordSecondDerivL i i u := by
  rw [weakLaplacianL_def, sum_apply]

/-- Almost-everywhere identification of `weakLaplacianL u` with the trace of `iteratedGradient 1 u`.
-/
theorem weakLaplacianL_ae_eq_trace (u : Wkp volume (openBox a b) 2 2) :
    ∀ᵐ x ∂volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      weakLaplacianL u x =
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Wkp.iteratedGradient 1 u x) := by
  let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  rw [weakLaplacianL_apply]
  have hae : ∀ᵐ x ∂volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∀ i : Fin (n + 1), coordSecondDerivL i i u x =
        ⟪e i, (Wkp.iteratedGradient 1 u x) (e i)⟫_ℝ := by
    rw [ae_all_iff]
    intro i
    filter_upwards [coordSecondDerivL_apply_ae i i u] with x hx
    rw [hx, real_inner_comm]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i ↦ coordSecondDerivL i i u), hae]
    with x hsum hx
  rw [hsum, LinearMap.trace_eq_sum_inner _ e]
  exact Finset.sum_congr rfl fun i _ ↦ hx i

/-- Operator bound `‖weakLaplacianL u‖ ≤ (n + 1) ‖u‖` on `H^2(openBox a b)`. -/
theorem norm_weakLaplacianL_le (u : Wkp volume (openBox a b) 2 2) :
    ‖weakLaplacianL u‖ ≤ (n + 1 : ℝ) * ‖u‖ := by
  rw [weakLaplacianL_apply]
  calc ‖∑ i : Fin (n + 1), coordSecondDerivL i i u‖
      ≤ ∑ i : Fin (n + 1), ‖coordSecondDerivL i i u‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (n + 1), ‖u‖ :=
        Finset.sum_le_sum fun i _ ↦ norm_coordSecondDerivL_apply_le i i u
    _ = (n + 1 : ℝ) * ‖u‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one]

private lemma dirichletForm_eq_inner_neg_of_ae_eq_trace
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (u : Wkp volume Ω 2 2)
    (hu0 : Wkp.firstOrder 1 u ∈ w1p0Submodule volume Ω 2)
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      g x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Wkp.iteratedGradient 1 u x))
    (v : W1p0 volume Ω 2) :
    W1p0.dirichletForm volume Ω ⟨Wkp.firstOrder 1 u, hu0⟩ v =
      ⟪-g, W1p0.valueL v⟫_ℝ := by
  let L : W1p volume Ω 2 →L[ℝ] ℝ :=
    (innerSL ℝ (W1p.gradient (Wkp.firstOrder 1 u))).comp W1p.gradientL -
      (innerSL ℝ (-g)).comp W1p.valueL
  have hL_apply : ∀ w : W1p volume Ω 2, L w =
      ⟪W1p.gradient (Wkp.firstOrder 1 u), W1p.gradient w⟫_ℝ - ⟪-g, W1p.value w⟫_ℝ := fun w ↦ by
    simp only [L, sub_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, W1p.gradientL_apply, W1p.valueL_apply]
  have hclosed : IsClosed {w : W1p volume Ω 2 | L w = 0} :=
    isClosed_eq L.continuous continuous_const
  have htest : ∀ φ : 𝓓(Ω, ℝ), L (W1p.ofTestFunctionₗ volume Ω 2 φ) = 0 := by
    intro φ
    rw [hL_apply, sub_eq_zero, L2.inner_def, L2.inner_def]
    have hgrad : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        ⟪W1p.gradient (Wkp.firstOrder 1 u) x,
          W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ) x⟫_ℝ =
        ∫ x, ⟪gradient (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x,
          W1p.gradient (Wkp.firstOrder 1 u) x⟫_ℝ := by
      refine (integral_congr_ae ?_).trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_)
      · filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
        rw [W1p.gradient_ofTestFunctionₗ, hx, real_inner_comm]
      · have hφ0 : gradient (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x = 0 :=
          gradient_of_notMem_tsupport fun hx' ↦ hx (φ.tsupport_subset hx')
        rw [hφ0, inner_zero_left]
    rw [hgrad]
    have hdiv := (Wkp.hasWeakFDerivOn_iteratedGradient 0 u)
      |>.integral_inner_gradient_eq_neg_integral_smul_trace φ
    rw [← Wkp.gradient_firstOrder_one u] at hdiv
    rw [hdiv, ← setIntegral_smul_eq_integral_smul, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hg, Lp.coeFn_neg g, W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ]
      with x htr hneg hval
    rw [hneg, Pi.neg_apply, ← htr, hval, RCLike.inner_apply, conj_trivial, smul_eq_mul]
    ring
  have hv0 : L (v : W1p volume Ω 2) = 0 :=
    w1p0Submodule_subset_of_isClosed hclosed htest v.2
  rw [hL_apply, sub_eq_zero] at hv0
  let u₀ : W1p0 volume Ω 2 := ⟨Wkp.firstOrder 1 u, (ClosedSubmodule.mem_toSubmodule_iff _ _).2 hu0⟩
  have h1 : W1p0.dirichletForm volume Ω ⟨Wkp.firstOrder 1 u, hu0⟩ v =
      W1p0.dirichletForm volume Ω u₀ v :=
    congrArg (fun z : W1p0 volume Ω 2 ↦ W1p0.dirichletForm volume Ω z v) (Subtype.ext rfl)
  have h2 : W1p0.dirichletForm volume Ω u₀ v =
      ∫ x in Ω, ⟪W1p.gradient (u₀ : W1p volume Ω 2) x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ :=
    W1p0.dirichletForm_apply u₀ v
  have h3 : ∫ x in Ω, ⟪W1p.gradient (u₀ : W1p volume Ω 2) x,
        W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ =
      ⟪W1p.gradient (Wkp.firstOrder 1 u), W1p.gradient (v : W1p volume Ω 2)⟫_ℝ := by
    rw [← L2.inner_def]
  have h4 : ⟪-g, W1p.value (v : W1p volume Ω 2)⟫_ℝ = ⟪-g, W1p0.valueL v⟫_ℝ :=
    congrArg (fun z ↦ ⟪-g, z⟫_ℝ) (W1p0.valueL_apply v).symm
  exact h1.trans (h2.trans (h3.trans (hv0.trans h4)))

/-- **Weak Green's first identity on `H^2(openBox a b)`.** For any `u ∈ H^2(openBox a b)` with
`Wkp.firstOrder 1 u ∈ H^1_0(openBox a b)` and any `v ∈ H^1_0(openBox a b)`,
`∫ ⟪∇u, ∇v⟫ = ⟪-weakLaplacianL u, v⟫_{L^2}`. -/
theorem dirichletForm_eq_inner_neg_weakLaplacianL (u : Wkp volume (openBox a b) 2 2)
    (hu0 : Wkp.firstOrder 1 u ∈ w1p0Submodule volume (openBox a b) 2)
    (v : W1p0 volume (openBox a b) 2) :
    W1p0.dirichletForm volume (openBox a b) ⟨Wkp.firstOrder 1 u, hu0⟩ v =
      ⟪-(weakLaplacianL u), W1p0.valueL v⟫_ℝ :=
  dirichletForm_eq_inner_neg_of_ae_eq_trace u hu0 (weakLaplacianL u)
    (weakLaplacianL_ae_eq_trace u) v

end WeakLaplacian

/-! ### Dirichlet sine `H^2` modes and second-derivative orthogonality -/

section SineH2Modes

private lemma integral_cos_succ_mul_cos_succ (m n : ℕ) :
    ∫ θ in (0 : ℝ)..π, Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.cos (((n + 1 : ℕ) : ℝ) * θ) =
      if m = n then π / 2 else 0 := by
  have hprod : ∀ θ : ℝ,
      Real.cos (((m + 1 : ℕ) : ℝ) * θ) * Real.cos (((n + 1 : ℕ) : ℝ) * θ) =
        Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ) / 2 +
          Real.cos ((((m : ℤ) + (n : ℤ) + 2 : ℤ) : ℝ) * θ) / 2 := fun θ ↦ by
    have h := Real.two_mul_cos_mul_cos (((m + 1 : ℕ) : ℝ) * θ) (((n + 1 : ℕ) : ℝ) * θ)
    have h1 : ((m + 1 : ℕ) : ℝ) * θ - ((n + 1 : ℕ) : ℝ) * θ =
        ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ) := by push_cast; ring
    have h2 : ((m + 1 : ℕ) : ℝ) * θ + ((n + 1 : ℕ) : ℝ) * θ =
        ((((m : ℤ) + (n : ℤ) + 2 : ℤ) : ℝ) * θ) := by push_cast; ring
    rw [h1, h2] at h
    linarith
  simp_rw [hprod]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    TauCeti.integral_cos_int_mul ((m : ℤ) - (n : ℤ)),
    TauCeti.integral_cos_int_mul ((m : ℤ) + (n : ℤ) + 2),
    ite_eq_right (by omega : ¬((m : ℤ) + (n : ℤ) + 2 = 0)), zero_div, add_zero]
  by_cases hmn : m = n
  · subst hmn; simp
  · rw [ite_eq_right (by omega : ¬((m : ℤ) - (n : ℤ) = 0)), ite_eq_right hmn, zero_div]

private lemma setIntegral_Ioo_trig_mul {a₀ b₀ : ℝ} (hab : a₀ < b₀) (G : ℝ → ℝ) (m n : ℕ)
    (h0pi : ∫ θ in (0 : ℝ)..π, G (((m + 1 : ℕ) : ℝ) * θ) * G (((n + 1 : ℕ) * θ : ℝ)) =
      if m = n then π / 2 else 0) :
    ∫ t in Ioo a₀ b₀,
        G (((m + 1 : ℕ) : ℝ) * π * (t - a₀) / (b₀ - a₀)) *
          G (((n + 1 : ℕ) : ℝ) * π * (t - a₀) / (b₀ - a₀)) =
      if m = n then (b₀ - a₀) / 2 else 0 := by
  have hba : 0 < b₀ - a₀ := sub_pos.2 hab
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  let g : ℝ → ℝ := fun θ ↦ G (((m + 1 : ℕ) : ℝ) * θ) * G (((n + 1 : ℕ) : ℝ) * θ)
  have hrew : (fun t : ℝ ↦ G (((m + 1 : ℕ) : ℝ) * π * (t - a₀) / (b₀ - a₀)) *
      G (((n + 1 : ℕ) : ℝ) * π * (t - a₀) / (b₀ - a₀))) =
      fun t : ℝ ↦ g ((π / (b₀ - a₀)) * t + (-(π * a₀ / (b₀ - a₀)))) := by
    ext t; simp only [g]; congr 2 <;> field_simp [hba.ne'] <;> ring
  rw [hrew, intervalIntegral.integral_comp_mul_add g (div_ne_zero Real.pi_ne_zero hba.ne'),
    show π / (b₀ - a₀) * a₀ + -(π * a₀ / (b₀ - a₀)) = 0 by field_simp [hba.ne']; ring,
    show π / (b₀ - a₀) * b₀ + -(π * a₀ / (b₀ - a₀)) = π by field_simp [hba.ne']; ring,
    smul_eq_mul, show ∫ θ in (0 : ℝ)..π, g θ = if m = n then π / 2 else 0 from h0pi]
  by_cases hmn : m = n
  · subst hmn; simp only [↓reduceIte]; field_simp [hba.ne']
  · simp [hmn]

private lemma setIntegral_Ioo_sin_mul_sin {a₀ b₀ : ℝ} (hab : a₀ < b₀) (m n : ℕ) :
    ∫ t in Ioo a₀ b₀,
        Real.sin (((m + 1 : ℕ) : ℝ) * π * (t - a₀) / (b₀ - a₀)) *
          Real.sin (((n + 1 : ℕ) : ℝ) * π * (t - a₀) / (b₀ - a₀)) =
      if m = n then (b₀ - a₀) / 2 else 0 :=
  setIntegral_Ioo_trig_mul hab Real.sin m n
    (by simpa [Nat.cast_succ] using TauCeti.integral_sin_succ_mul_sin_succ m n)

private lemma setIntegral_Ioo_cos_mul_cos {a₀ b₀ : ℝ} (hab : a₀ < b₀) (m n : ℕ) :
    ∫ t in Ioo a₀ b₀,
        Real.cos (((m + 1 : ℕ) : ℝ) * π * (t - a₀) / (b₀ - a₀)) *
          Real.cos (((n + 1 : ℕ) : ℝ) * π * (t - a₀) / (b₀ - a₀)) =
      if m = n then (b₀ - a₀) / 2 else 0 :=
  setIntegral_Ioo_trig_mul hab Real.cos m n (integral_cos_succ_mul_cos_succ m n)

private lemma setIntegral_openBox_prod {ι : Type*} [Fintype ι] (a b : ι → ℝ) (f : ι → ℝ → ℝ) :
    ∫ x in (openBox a b : Set (EuclideanSpace ℝ ι)), ∏ i : ι, f i (x i) =
      ∏ i : ι, ∫ t in Ioo (a i) (b i), f i t := by
  have hpre : (MeasurableEquiv.toLp 2 (ι → ℝ)).symm ⁻¹' (univ.pi fun i ↦ Ioo (a i) (b i)) =
      (openBox a b : Set (EuclideanSpace ℝ ι)) := by ext x; simp
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (ι → ℝ)).symm
      (volume.restrict (openBox a b : Set (EuclideanSpace ℝ ι)))
      (Measure.pi fun i : ι ↦ volume.restrict (Ioo (a i) (b i))) := by
    rw [← Measure.restrict_pi_pi, ← volume_pi, ← hpre]
    exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι).restrict_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
  rw [← integral_fintype_prod_eq_prod (μ := fun i ↦ volume.restrict (Ioo (a i) (b i))) f,
    ← hmp.integral_comp (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurableEmbedding]
  rfl

variable {n : ℕ} {a b : Fin (n + 1) → ℝ}

private def smoothModeSecondDeriv (a b : Fin (n + 1) → ℝ) (k : Fin (n + 1) → ℕ)
    (j m : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  if j = m then
    -(((k j + 1 : ℕ) : ℝ) * π / (b j - a j)) ^ 2 *
      normalizedBoxSineMode a b (fun i ↦ k i + 1) x
  else
    (∏ i : Fin (n + 1), Real.sqrt (2 / (b i - a i))) *
      ((((k j + 1 : ℕ) : ℝ) * π / (b j - a j)) * (((k m + 1 : ℕ) : ℝ) * π / (b m - a m))) *
      ∏ i : Fin (n + 1),
        if i = j ∨ i = m then
          Real.cos (((k i + 1 : ℕ) : ℝ) * π * (x i - a i) / (b i - a i))
        else
          Real.sin (((k i + 1 : ℕ) : ℝ) * π * (x i - a i) / (b i - a i))

private lemma fderiv_boxSineMode_basis (a b : Fin (n + 1) → ℝ) (q : Fin (n + 1) → ℕ)
    (m : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    fderiv ℝ (boxSineMode a b q) y (EuclideanSpace.basisFun (Fin (n + 1)) ℝ m) =
      (∏ i ∈ Finset.univ.erase m, Real.sin ((q i : ℝ) * π * (y i - a i) / (b i - a i))) *
        (Real.cos ((q m : ℝ) * π * (y m - a m) / (b m - a m)) *
          ((q m : ℝ) * π / (b m - a m))) := by
  let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let C_m : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦
    ∏ i ∈ Finset.univ.erase m, Real.sin ((q i : ℝ) * π * (z i - a i) / (b i - a i))
  have hsplit : ∀ z, boxSineMode a b q z =
      C_m z * Real.sin ((q m : ℝ) * π * (z m - a m) / (b m - a m)) := fun z ↦ by
    rw [boxSineMode_apply, mul_comm, ← Finset.mul_prod_erase _ _ (Finset.mem_univ m)]
  have hCm : ∀ t : ℝ, C_m (y + t • e m) = C_m y := fun t ↦
    Finset.prod_congr rfl fun i hi ↦ by
      simp [e, EuclideanSpace.basisFun_apply, Finset.ne_of_mem_erase hi]
  have hcm : ∀ t : ℝ, (y + t • e m) m = y m + t := fun t ↦ by
    simp [e, EuclideanSpace.basisFun_apply]
  have hline : HasDerivAt (fun t : ℝ ↦ y + t • e m) (e m) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e m)).const_add y
  have hshift : HasDerivAt (fun t : ℝ ↦ y m + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (y m)
  have hd1 : HasDerivAt (fun s : ℝ ↦ Real.sin ((q m : ℝ) * π * (s - a m) / (b m - a m)))
      (Real.cos ((q m : ℝ) * π * (y m - a m) / (b m - a m)) *
        ((q m : ℝ) * π / (b m - a m))) (y m) := by
    convert ((((hasDerivAt_id' (y m)).sub_const (a m)).const_mul ((q m : ℝ) * π)).div_const
      (b m - a m)).sin using 1; ring
  have h1 := HasFDerivAt.comp_hasDerivAt_of_eq 0
    ((contDiff_boxSineMode a b q).differentiable (by simp) y).hasFDerivAt hline (by simp)
  have h2 := (HasDerivAt.comp_of_eq 0 hd1 hshift (by simp)).const_mul (C_m y)
  rw [mul_one] at h2
  exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
    change C_m y * Real.sin ((q m : ℝ) * π * (y m + t - a m) / (b m - a m)) =
      boxSineMode a b q (y + t • e m)
    rw [hsplit, hCm, hcm])).unique h2

private lemma inner_iteratedGradientChain_normalizedBoxSineMode
    (a b : Fin (n + 1) → ℝ) (k : Fin (n + 1) → ℕ) (j m : Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪iteratedGradientChain (normalizedBoxSineMode a b (fun i ↦ k i + 1)) 1 x
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j),
      EuclideanSpace.basisFun (Fin (n + 1)) ℝ m⟫_ℝ =
      smoothModeSecondDeriv a b k j m x := by
  let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let q : Fin (n + 1) → ℕ := fun i ↦ k i + 1
  let c : ℝ := ∏ i : Fin (n + 1), Real.sqrt (2 / (b i - a i))
  let F := normalizedBoxSineMode a b q
  have hF_smooth : ContDiff ℝ ⊤ F := contDiff_normalizedBoxSineMode a b q
  have hgrad_inner : ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
      ⟪gradient F y, e m⟫_ℝ = fderiv ℝ F y (e m) := fun y ↦ inner_gradient_left
  have hgrad_diff : DifferentiableAt ℝ (gradient F) x :=
    ((hF_smooth.of_le le_top : ContDiff ℝ 2 F).gradient_right (m := 1) le_rfl).differentiable
      one_ne_zero x
  have hchain : ⟪iteratedGradientChain F 1 x (e j), e m⟫_ℝ =
      fderiv ℝ (fun y ↦ fderiv ℝ F y (e m)) x (e j) := by
    have hlhs : HasFDerivAt (fun y ↦ ⟪gradient F y, e m⟫_ℝ)
        ((innerSL ℝ (e m)).comp (fderiv ℝ (gradient F) x)) x := by
      have h := ((innerSL ℝ (e m)).hasFDerivAt.comp x hgrad_diff.hasFDerivAt)
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using h
    rw [funext hgrad_inner] at hlhs
    have hfd := hlhs.fderiv
    have hap := congrArg (fun L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ ↦ L (e j)) hfd
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at hap
    rw [iteratedGradientChain_succ, iteratedGradientChain_zero, real_inner_comm]
    exact hap.symm
  rw [hchain]
  have hF_apply : ∀ y, fderiv ℝ F y (e m) = c * fderiv ℝ (boxSineMode a b q) y (e m) := fun y ↦ by
    have hsmul : F = c • boxSineMode a b q := by
      ext z; simp [F, c, normalizedBoxSineMode_apply]
    rw [hsmul, fderiv_const_smul ((contDiff_boxSineMode a b q).differentiable (by simp) y),
      smul_apply, smul_eq_mul]
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • e j) (e j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e j)).const_add x
  have hshift : HasDerivAt (fun t : ℝ ↦ x j + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (x j)
  have hfm_diff : DifferentiableAt ℝ (fun y ↦ fderiv ℝ F y (e m)) x :=
    (((hF_smooth.of_le le_top : ContDiff ℝ 2 F).fderiv_right (m := 1) le_rfl).differentiable
      one_ne_zero x).clm_apply (differentiableAt_const (e m))
  have h1 := HasFDerivAt.comp_hasDerivAt_of_eq 0 hfm_diff.hasFDerivAt hline (by simp)
  by_cases hjm : j = m
  · subst hjm
    dsimp [smoothModeSecondDeriv]
    rw [ite_eq_left rfl]
    let C_j : ℝ := ∏ i ∈ Finset.univ.erase j,
      Real.sin ((q i : ℝ) * π * (x i - a i) / (b i - a i))
    have hd2 : HasDerivAt
        (fun s : ℝ ↦ Real.cos ((q j : ℝ) * π * (s - a j) / (b j - a j)) *
          ((q j : ℝ) * π / (b j - a j)))
        (-((q j : ℝ) * π / (b j - a j)) ^ 2 *
          Real.sin ((q j : ℝ) * π * (x j - a j) / (b j - a j))) (x j) := by
      convert (((((hasDerivAt_id' (x j)).sub_const (a j)).const_mul ((q j : ℝ) * π)).div_const
        (b j - a j)).cos).mul_const ((q j : ℝ) * π / (b j - a j)) using 1; ring
    have h2 := (HasDerivAt.comp_of_eq 0 hd2 hshift (by simp)).const_mul (c * C_j)
    rw [mul_one] at h2
    have hev : ∀ t : ℝ,
        c * C_j * (Real.cos ((q j : ℝ) * π * ((x j + t) - a j) / (b j - a j)) *
          ((q j : ℝ) * π / (b j - a j))) =
        fderiv ℝ F (x + t • e j) (e j) := fun t ↦ by
      rw [hF_apply, fderiv_boxSineMode_basis]
      have hCj : (∏ i ∈ Finset.univ.erase j,
          Real.sin ((q i : ℝ) * π * ((x + t • e j) i - a i) / (b i - a i))) = C_j :=
        Finset.prod_congr rfl fun i hi ↦ by
          simp [e, EuclideanSpace.basisFun_apply, Finset.ne_of_mem_erase hi]
      have hxj : (x + t • e j) j = x j + t := by simp [e, EuclideanSpace.basisFun_apply]
      rw [hCj, hxj, mul_assoc]
    rw [(h1.congr_of_eventuallyEq (Eventually.of_forall hev)).unique h2]
    have hprod_x : C_j * Real.sin ((q j : ℝ) * π * (x j - a j) / (b j - a j)) =
        boxSineMode a b q x := by
      rw [boxSineMode_apply, mul_comm, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    calc (c * C_j) * (-((q j : ℝ) * π / (b j - a j)) ^ 2 *
            Real.sin ((q j : ℝ) * π * (x j - a j) / (b j - a j)))
        = -((q j : ℝ) * π / (b j - a j)) ^ 2 *
            (c * (C_j * Real.sin ((q j : ℝ) * π * (x j - a j) / (b j - a j)))) := by ring
      _ = -(((k j + 1 : ℕ) : ℝ) * π / (b j - a j)) ^ 2 *
            normalizedBoxSineMode a b (fun i ↦ k i + 1) x := by
          rw [hprod_x, normalizedBoxSineMode_apply]
  · dsimp [smoothModeSecondDeriv]
    rw [ite_eq_right hjm]
    let R : ℝ := ∏ i ∈ (Finset.univ.erase m).erase j,
      Real.sin ((q i : ℝ) * π * (x i - a i) / (b i - a i))
    have hdj : HasDerivAt (fun s : ℝ ↦ Real.sin ((q j : ℝ) * π * (s - a j) / (b j - a j)))
        (Real.cos ((q j : ℝ) * π * (x j - a j) / (b j - a j)) *
          ((q j : ℝ) * π / (b j - a j))) (x j) := by
      convert ((((hasDerivAt_id' (x j)).sub_const (a j)).const_mul ((q j : ℝ) * π)).div_const
        (b j - a j)).sin using 1; ring
    let K : ℝ := c * R * (Real.cos ((q m : ℝ) * π * (x m - a m) / (b m - a m)) *
      ((q m : ℝ) * π / (b m - a m)))
    have h2 := (HasDerivAt.comp_of_eq 0 hdj hshift (by simp)).const_mul K
    rw [mul_one] at h2
    have hj_mem : j ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨hjm, Finset.mem_univ j⟩
    have hev : ∀ t : ℝ,
        K * Real.sin ((q j : ℝ) * π * ((x j + t) - a j) / (b j - a j)) =
        fderiv ℝ F (x + t • e j) (e m) := fun t ↦ by
      rw [hF_apply, fderiv_boxSineMode_basis]
      have hsplit_j : (∏ i ∈ Finset.univ.erase m,
          Real.sin ((q i : ℝ) * π * ((x + t • e j) i - a i) / (b i - a i))) =
          Real.sin ((q j : ℝ) * π * ((x j + t) - a j) / (b j - a j)) * R := by
        rw [← Finset.mul_prod_erase (Finset.univ.erase m) _ hj_mem]
        have hxj : (x + t • e j) j = x j + t := by simp [e, EuclideanSpace.basisFun_apply]
        have hR_eq : (∏ i ∈ (Finset.univ.erase m).erase j,
            Real.sin ((q i : ℝ) * π * ((x + t • e j) i - a i) / (b i - a i))) = R :=
          Finset.prod_congr rfl fun i hi ↦ by
            have hij : i ≠ j := (Finset.mem_erase.mp hi).1
            simp [e, EuclideanSpace.basisFun_apply, hij]
        rw [hxj, hR_eq]
      have hxm : (x + t • e j) m = x m := by
        simp [e, EuclideanSpace.basisFun_apply, Ne.symm hjm]
      rw [hsplit_j, hxm]; dsimp [K]; ring
    rw [(h1.congr_of_eventuallyEq (Eventually.of_forall hev)).unique h2]
    have hprod_ite : (∏ i : Fin (n + 1),
        if i = j ∨ i = m then
          Real.cos ((q i : ℝ) * π * (x i - a i) / (b i - a i))
        else
          Real.sin ((q i : ℝ) * π * (x i - a i) / (b i - a i))) =
        Real.cos ((q m : ℝ) * π * (x m - a m) / (b m - a m)) *
          (Real.cos ((q j : ℝ) * π * (x j - a j) / (b j - a j)) * R) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
        ← Finset.mul_prod_erase (Finset.univ.erase m) _ hj_mem]
      simp only [or_true, ↓reduceIte, true_or]
      congr 2
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      have him : i ≠ m := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [hij, him]
    change K * (Real.cos ((q j : ℝ) * π * (x j - a j) / (b j - a j)) *
        ((q j : ℝ) * π / (b j - a j))) =
      c * (((q j : ℝ) * π / (b j - a j)) * ((q m : ℝ) * π / (b m - a m))) *
        ∏ i : Fin (n + 1),
          if i = j ∨ i = m then Real.cos ((q i : ℝ) * π * (x i - a i) / (b i - a i))
          else Real.sin ((q i : ℝ) * π * (x i - a i) / (b i - a i))
    rw [hprod_ite]; dsimp [K]; ring

/-- Existence of an `H^2(openBox a b)` lift of the `k`-th normalized Dirichlet sine mode. -/
theorem exists_openBoxSineH2 (hab : ∀ i, a i < b i) (k : Fin (n + 1) → ℕ) :
    ∃ u : Wkp volume (openBox a b) 2 2,
      Wkp.value 2 u = openBoxSineHilbertBasis hab k := by
  let f := normalizedBoxSineMode a b (fun i ↦ k i + 1)
  have hf : ContDiff ℝ 2 f := (contDiff_normalizedBoxSineMode a b (fun i ↦ k i + 1)).of_le le_top
  obtain ⟨u, hu⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := openBox a b) (p := 2) 2 isOpen_univ hf.contDiffOn
    (isBounded_openBox a b).isCompact_closure subset_closure (subset_univ _)
  refine ⟨u, Lp.ext ?_⟩
  exact hu.trans (coeFn_openBoxSineHilbertBasis hab k).symm

/-- The `k`-th normalized Dirichlet sine mode lifted canonically into `H^2(openBox a b)`. -/
def openBoxSineH2 (hab : ∀ i, a i < b i) (k : Fin (n + 1) → ℕ) :
    Wkp volume (openBox a b) 2 2 :=
  (exists_openBoxSineH2 hab k).choose

/-- Definitional `Exists.choose` specification of `PaperLib.FiniteElement.openBoxSineH2`. -/
theorem openBoxSineH2_def (hab : ∀ i, a i < b i) (k : Fin (n + 1) → ℕ) :
    openBoxSineH2 hab k = (exists_openBoxSineH2 hab k).choose := by rfl

/-- The `L^2` value of `PaperLib.FiniteElement.openBoxSineH2 hab k` is
`openBoxSineHilbertBasis hab k`. -/
@[simp, grind =]
theorem value_openBoxSineH2 (hab : ∀ i, a i < b i) (k : Fin (n + 1) → ℕ) :
    Wkp.value 2 (openBoxSineH2 hab k) = openBoxSineHilbertBasis hab k :=
  (exists_openBoxSineH2 hab k).choose_spec

/-- Almost-everywhere pointwise formula for `PaperLib.FiniteElement.openBoxSineH2`. -/
theorem value_openBoxSineH2_ae (hab : ∀ i, a i < b i) (k : Fin (n + 1) → ℕ) :
    (Wkp.value 2 (openBoxSineH2 hab k) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1))))]
        normalizedBoxSineMode a b (fun i ↦ k i + 1) := by
  rw [value_openBoxSineH2]
  exact coeFn_openBoxSineHilbertBasis hab k

/-- Every Dirichlet sine `H^2` mode has zero trace on `∂(openBox a b)`, i.e. its first-order jet
lies in `w1p0Submodule volume (openBox a b) 2`. -/
theorem firstOrder_openBoxSineH2_mem_w1p0 (hab : ∀ i, a i < b i) (k : Fin (n + 1) → ℕ) :
    Wkp.firstOrder 1 (openBoxSineH2 hab k) ∈ w1p0Submodule volume (openBox a b) 2 := by
  refine W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.ofNat_ne_top
    (isBounded_openBox a b)
    (contDiff_normalizedBoxSineMode a b (fun i ↦ k i + 1)).continuous.continuousOn
    (fun _ hx ↦ normalizedBoxSineMode_eq_zero_on_frontier hab (fun i ↦ k i + 1) hx) ?_
  rw [Wkp.value_firstOrder]
  exact value_openBoxSineH2_ae hab k

private lemma coordSecondDerivL_openBoxSineH2_ae (hab : ∀ i, a i < b i)
    (k : Fin (n + 1) → ℕ) (j m : Fin (n + 1)) :
    (coordSecondDerivL j m (openBoxSineH2 hab k) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1))))]
        smoothModeSecondDeriv a b k j m := by
  have hchain := Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 (openBoxSineH2 hab k)
    ((contDiff_normalizedBoxSineMode a b (fun i ↦ k i + 1)).of_le le_top).contDiffOn
    (value_openBoxSineH2_ae hab k)
  filter_upwards [coordSecondDerivL_apply_ae j m (openBoxSineH2 hab k), hchain] with x hx hcx
  rw [hx, hcx, inner_iteratedGradientChain_normalizedBoxSineMode]

/-- Exact weak Laplacian eigenfunction identity on `H^2(openBox a b)`:
`weakLaplacianL (openBoxSineH2 hab k) = -λ_k • openBoxSineHilbertBasis hab k`. -/
theorem weakLaplacianL_openBoxSineH2 (hab : ∀ i, a i < b i) (k : Fin (n + 1) → ℕ) :
    weakLaplacianL (openBoxSineH2 hab k) =
      -(openBoxDirichletEigenvalue a b k) • openBoxSineHilbertBasis hab k := by
  apply Lp.ext
  have hchain := Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 (openBoxSineH2 hab k)
    ((contDiff_normalizedBoxSineMode a b (fun i ↦ k i + 1)).of_le le_top).contDiffOn
    (value_openBoxSineH2_ae hab k)
  filter_upwards [weakLaplacianL_ae_eq_trace (openBoxSineH2 hab k), hchain,
    Lp.coeFn_smul (-(openBoxDirichletEigenvalue a b k)) (openBoxSineHilbertBasis hab k),
    coeFn_openBoxSineHilbertBasis hab k] with x htr hcx hsmul hB
  rw [htr, hcx, ← laplacian_eq_trace_iteratedGradientChain_one, laplacian_normalizedBoxSineMode,
    hsmul, Pi.smul_apply, smul_eq_mul, hB, openBoxDirichletEigenvalue_def]

/-- **Coordinatewise `L^2`-orthogonality of second partial derivatives of Dirichlet sine modes.**
For every coordinate pair `(j, m)` and distinct multi-indices `k ≠ k'`,
`⟪∂_j ∂_m φ_k, ∂_j ∂_m φ_{k'}⟫_{L^2(Ω)} = 0`. -/
theorem inner_coordSecondDerivL_openBoxSineH2_eq_zero (hab : ∀ i, a i < b i)
    (j m : Fin (n + 1)) {k k' : Fin (n + 1) → ℕ} (hne : k ≠ k') :
    ⟪coordSecondDerivL j m (openBoxSineH2 hab k),
      coordSecondDerivL j m (openBoxSineH2 hab k')⟫_ℝ = 0 := by
  rw [L2.inner_def]
  have hcongr : ∫ x in (openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      inner ℝ (coordSecondDerivL j m (openBoxSineH2 hab k) x)
        (coordSecondDerivL j m (openBoxSineH2 hab k') x) =
      ∫ x in (openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        smoothModeSecondDeriv a b k j m x * smoothModeSecondDeriv a b k' j m x := by
    refine integral_congr_ae ?_
    filter_upwards [coordSecondDerivL_openBoxSineH2_ae hab k j m,
      coordSecondDerivL_openBoxSineH2_ae hab k' j m] with x hx hx'
    rw [RCLike.inner_apply, conj_trivial, hx, hx', mul_comm]
  rw [hcongr]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, k i₀ ≠ k' i₀ := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  by_cases hjm : j = m
  · subst hjm
    have hmul : ∀ x, smoothModeSecondDeriv a b k j j x * smoothModeSecondDeriv a b k' j j x =
        ((-(((k j + 1 : ℕ) : ℝ) * π / (b j - a j)) ^ 2) *
          (-(((k' j + 1 : ℕ) : ℝ) * π / (b j - a j)) ^ 2)) *
          (normalizedBoxSineMode a b (fun i ↦ k i + 1) x *
            normalizedBoxSineMode a b (fun i ↦ k' i + 1) x) := fun x ↦ by
      simp only [smoothModeSecondDeriv, ↓reduceIte]; ring
    simp_rw [hmul, integral_const_mul]
    rw [setIntegral_normalizedBoxSineMode_mul_eq_zero hab (fun _ ↦ Nat.succ_pos _)
      (fun _ ↦ Nat.succ_pos _) (fun h ↦ hne (funext fun i ↦ Nat.succ.inj (congrFun h i))),
      mul_zero]
  · let C : ℝ := ((∏ i : Fin (n + 1), Real.sqrt (2 / (b i - a i))) *
        ((((k j + 1 : ℕ) : ℝ) * π / (b j - a j)) * (((k m + 1 : ℕ) : ℝ) * π / (b m - a m)))) *
      ((∏ i : Fin (n + 1), Real.sqrt (2 / (b i - a i))) *
        ((((k' j + 1 : ℕ) : ℝ) * π / (b j - a j)) * (((k' m + 1 : ℕ) : ℝ) * π / (b m - a m))))
    let g : Fin (n + 1) → ℝ → ℝ := fun i t ↦
      if i = j ∨ i = m then
        Real.cos (((k i + 1 : ℕ) : ℝ) * π * (t - a i) / (b i - a i)) *
          Real.cos (((k' i + 1 : ℕ) : ℝ) * π * (t - a i) / (b i - a i))
      else
        Real.sin (((k i + 1 : ℕ) : ℝ) * π * (t - a i) / (b i - a i)) *
          Real.sin (((k' i + 1 : ℕ) : ℝ) * π * (t - a i) / (b i - a i))
    have hmul : ∀ x, smoothModeSecondDeriv a b k j m x * smoothModeSecondDeriv a b k' j m x =
        C * ∏ i : Fin (n + 1), g i (x i) := fun x ↦ by
      dsimp only [smoothModeSecondDeriv]
      rw [ite_eq_right hjm, ite_eq_right hjm]
      let P₁ : ℝ := ∏ i : Fin (n + 1),
        if i = j ∨ i = m then Real.cos (((k i + 1 : ℕ) : ℝ) * π * (x i - a i) / (b i - a i))
        else Real.sin (((k i + 1 : ℕ) : ℝ) * π * (x i - a i) / (b i - a i))
      let P₂ : ℝ := ∏ i : Fin (n + 1),
        if i = j ∨ i = m then Real.cos (((k' i + 1 : ℕ) : ℝ) * π * (x i - a i) / (b i - a i))
        else Real.sin (((k' i + 1 : ℕ) * π * (x i - a i) / (b i - a i)))
      have hprod : P₁ * P₂ = ∏ i : Fin (n + 1), g i (x i) := by
        dsimp only [P₁, P₂]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hijm : i = j ∨ i = m <;> simp [g, hijm]
      change ((∏ i : Fin (n + 1), Real.sqrt (2 / (b i - a i))) *
            ((((k j + 1 : ℕ) : ℝ) * π / (b j - a j)) *
              (((k m + 1 : ℕ) : ℝ) * π / (b m - a m))) * P₁) *
          ((∏ i : Fin (n + 1), Real.sqrt (2 / (b i - a i))) *
            ((((k' j + 1 : ℕ) : ℝ) * π / (b j - a j)) *
              (((k' m + 1 : ℕ) : ℝ) * π / (b m - a m))) * P₂) =
        C * ∏ i : Fin (n + 1), g i (x i)
      calc _ = C * (P₁ * P₂) := by dsimp only [C]; ring
        _ = C * ∏ i : Fin (n + 1), g i (x i) := by rw [hprod]
    simp_rw [hmul, integral_const_mul, setIntegral_openBox_prod a b g]
    have hi₀_zero : ∫ t in Ioo (a i₀) (b i₀), g i₀ t = 0 := by
      by_cases hijm : i₀ = j ∨ i₀ = m
      · simp only [g, hijm, ↓reduceIte]
        rw [setIntegral_Ioo_cos_mul_cos (hab i₀), ite_eq_right hi₀]
      · simp only [g, hijm, ↓reduceIte]
        rw [setIntegral_Ioo_sin_mul_sin (hab i₀), ite_eq_right hi₀]
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀_zero, mul_zero]

/-- Squared `L^2` norm bound `‖∂_j ∂_m φ_k‖_{L^2}^2 ≤ λ_k^2` for every sine mode and coordinate
pair `(j, m)`. -/
theorem norm_coordSecondDerivL_openBoxSineH2_sq_le (hab : ∀ i, a i < b i)
    (j m : Fin (n + 1)) (k : Fin (n + 1) → ℕ) :
    ‖coordSecondDerivL j m (openBoxSineH2 hab k)‖ ^ 2 ≤
      (openBoxDirichletEigenvalue a b k) ^ 2 := by
  let μk : Fin (n + 1) → ℝ := fun i ↦ (((k i + 1 : ℕ) : ℝ) * π / (b i - a i)) ^ 2
  have hμk_le : ∀ i : Fin (n + 1), μk i ≤ openBoxDirichletEigenvalue a b k := fun i ↦ by
    rw [openBoxDirichletEigenvalue_def]
    exact Finset.single_le_sum
      (f := fun r : Fin (n + 1) ↦ (((k r + 1 : ℕ) : ℝ) * π / (b r - a r)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hcongr : ∫ x in (openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      inner ℝ (coordSecondDerivL j m (openBoxSineH2 hab k) x)
        (coordSecondDerivL j m (openBoxSineH2 hab k) x) =
      ∫ x in (openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        (smoothModeSecondDeriv a b k j m x) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [coordSecondDerivL_openBoxSineH2_ae hab k j m] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx, sq]
  rw [hcongr]
  by_cases hjm : j = m
  · subst hjm
    have hsq : ∀ x, (smoothModeSecondDeriv a b k j j x) ^ 2 =
        (μk j) ^ 2 * (normalizedBoxSineMode a b (fun i ↦ k i + 1) x) ^ 2 := fun x ↦ by
      simp only [smoothModeSecondDeriv, ↓reduceIte, μk]; ring
    simp_rw [hsq, integral_const_mul, setIntegral_sq_normalizedBoxSineMode hab
      (fun _ ↦ Nat.succ_pos _), mul_one]
    exact pow_le_pow_left₀ (sq_nonneg _) (hμk_le j) 2
  · let g : Fin (n + 1) → ℝ → ℝ := fun i t ↦
      if i = j ∨ i = m then
        (Real.cos (((k i + 1 : ℕ) : ℝ) * π * (t - a i) / (b i - a i))) ^ 2
      else
        (Real.sin (((k i + 1 : ℕ) : ℝ) * π * (t - a i) / (b i - a i))) ^ 2
    have hsq : ∀ x, (smoothModeSecondDeriv a b k j m x) ^ 2 =
        ((∏ i : Fin (n + 1), (2 / (b i - a i))) * (μk j * μk m)) *
          ∏ i : Fin (n + 1), g i (x i) := fun x ↦ by
      dsimp only [smoothModeSecondDeriv]
      rw [ite_eq_right hjm]
      let P : ℝ := ∏ i : Fin (n + 1),
        if i = j ∨ i = m then Real.cos (((k i + 1 : ℕ) : ℝ) * π * (x i - a i) / (b i - a i))
        else Real.sin (((k i + 1 : ℕ) : ℝ) * π * (x i - a i) / (b i - a i))
      have hc : (∏ i : Fin (n + 1), Real.sqrt (2 / (b i - a i))) ^ 2 =
          ∏ i : Fin (n + 1), (2 / (b i - a i)) := by
        rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl fun i _ ↦
          Real.sq_sqrt (div_nonneg zero_le_two (sub_pos.2 (hab i)).le)
      have hp : P ^ 2 = ∏ i : Fin (n + 1), g i (x i) := by
        dsimp only [P]
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hijm : i = j ∨ i = m <;> simp [g, hijm]
      change ((∏ i : Fin (n + 1), Real.sqrt (2 / (b i - a i))) *
          ((((k j + 1 : ℕ) : ℝ) * π / (b j - a j)) *
            (((k m + 1 : ℕ) : ℝ) * π / (b m - a m))) * P) ^ 2 =
        ((∏ i : Fin (n + 1), (2 / (b i - a i))) * (μk j * μk m)) *
          ∏ i : Fin (n + 1), g i (x i)
      calc _ = ((∏ i : Fin (n + 1), Real.sqrt (2 / (b i - a i))) ^ 2 * (μk j * μk m)) * P ^ 2 := by
            dsimp only [μk]; ring
        _ = _ := by rw [hc, hp]
    simp_rw [hsq, integral_const_mul, setIntegral_openBox_prod a b g]
    have hprod_int : (∏ i : Fin (n + 1), ∫ t in Ioo (a i) (b i), g i t) =
        ∏ i : Fin (n + 1), (b i - a i) / 2 := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hijm : i = j ∨ i = m
      · simp only [g, hijm, ↓reduceIte, sq]
        rw [setIntegral_Ioo_cos_mul_cos (hab i), ite_eq_left rfl]
      · simp only [g, hijm, ↓reduceIte, sq]
        rw [setIntegral_Ioo_sin_mul_sin (hab i), ite_eq_left rfl]
    rw [hprod_int, mul_right_comm, ← Finset.prod_mul_distrib]
    have hprod_one : (∏ i : Fin (n + 1), (2 / (b i - a i)) * ((b i - a i) / 2)) = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have hba : b i - a i ≠ 0 := (sub_pos.2 (hab i)).ne'
      field_simp
    rw [hprod_one, one_mul, sq]
    exact mul_le_mul (hμk_le j) (hμk_le m) (sq_nonneg _) (openBoxDirichletEigenvalue_nonneg a b k)

/-- Explicit positive `H^2` elliptic regularity constant on `openBox a b`:
`C_{reg}(a, b) = √((λ_1(a, b))^{-2} + (λ_1(a, b))^{-1} + (n + 1)^2)`. -/
def boxH2RegConst (a b : Fin (n + 1) → ℝ) : ℝ :=
  let lam₁ := ∑ i : Fin (n + 1), (π / (b i - a i)) ^ 2
  Real.sqrt ((lam₁ ^ 2)⁻¹ + lam₁⁻¹ + ((n + 1 : ℝ) ^ 2))

/-- Definitional expansion of `PaperLib.FiniteElement.boxH2RegConst`. -/
theorem boxH2RegConst_def (a b : Fin (n + 1) → ℝ) :
    boxH2RegConst a b =
      Real.sqrt (((∑ i : Fin (n + 1), (π / (b i - a i)) ^ 2) ^ 2)⁻¹ +
        (∑ i : Fin (n + 1), (π / (b i - a i)) ^ 2)⁻¹ + ((n + 1 : ℝ) ^ 2)) := by rfl

/-- `PaperLib.FiniteElement.boxH2RegConst a b` is strictly positive for all
`a, b : Fin (n + 1) → ℝ`. -/
theorem boxH2RegConst_pos (a b : Fin (n + 1) → ℝ) : 0 < boxH2RegConst a b := by
  rw [boxH2RegConst_def]
  have hlam : 0 ≤ ∑ i : Fin (n + 1), (π / (b i - a i)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos
    (add_nonneg (inv_nonneg.2 (sq_nonneg _)) (inv_nonneg.2 hlam)) (by positivity))

private lemma firstEigenvalue_le_openBoxDirichletEigenvalue (hab : ∀ i, a i < b i)
    (k : Fin (n + 1) → ℕ) :
    (∑ i : Fin (n + 1), (π / (b i - a i)) ^ 2) ≤ openBoxDirichletEigenvalue a b k := by
  rw [openBoxDirichletEigenvalue_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hba : 0 < b i - a i := sub_pos.2 (hab i)
  have h1 : (1 : ℝ) ≤ ((k i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (k i)
  gcongr
  exact le_mul_of_one_le_left Real.pi_pos.le h1

private lemma neg_weakLaplacianL_sineSum (hab : ∀ i, a i < b i) (s : Finset (Fin (n + 1) → ℕ))
    (c : (Fin (n + 1) → ℕ) → ℝ) :
    -(weakLaplacianL
        (∑ k ∈ s, (c k / openBoxDirichletEigenvalue a b k) • openBoxSineH2 hab k)) =
      ∑ k ∈ s, c k • openBoxSineHilbertBasis hab k := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro k₀ t hk₀ ih
    rw [Finset.sum_insert hk₀, Finset.sum_insert hk₀, map_add, map_smul,
      weakLaplacianL_openBoxSineH2, neg_add, ← ih]
    congr 1
    have hk_ne : openBoxDirichletEigenvalue a b k₀ ≠ 0 :=
      (openBoxDirichletEigenvalue_pos hab k₀).ne'
    rw [smul_smul, ← neg_smul]
    congr 1
    field_simp [hk_ne]

private lemma norm_coordSecondDerivL_sineSum_sq_le (hab : ∀ i, a i < b i) (j m : Fin (n + 1))
    (s : Finset (Fin (n + 1) → ℕ)) (c : (Fin (n + 1) → ℕ) → ℝ) :
    ‖coordSecondDerivL j m
        (∑ k ∈ s, (c k / openBoxDirichletEigenvalue a b k) • openBoxSineH2 hab k)‖ ^ 2 ≤
      ∑ k ∈ s, (c k) ^ 2 := by
  classical
  let d : (Fin (n + 1) → ℕ) → ℝ := fun k ↦ c k / openBoxDirichletEigenvalue a b k
  have hmap : coordSecondDerivL j m (∑ k ∈ s, d k • openBoxSineH2 hab k) =
      ∑ k ∈ s, d k • coordSecondDerivL j m (openBoxSineH2 hab k) := by
    refine Finset.induction_on s (by simp) fun k₀ t hk₀ ih ↦ ?_
    rw [Finset.sum_insert hk₀, Finset.sum_insert hk₀, map_add, map_smul, ih]
  have hpwise : Pairwise fun k k' ↦
      ⟪d k • coordSecondDerivL j m (openBoxSineH2 hab k),
        d k' • coordSecondDerivL j m (openBoxSineH2 hab k')⟫_ℝ = 0 := by
    intro k k' hne; rw [real_inner_smul_left, real_inner_smul_right,
      inner_coordSecondDerivL_openBoxSineH2_eq_zero hab j m hne, mul_zero, mul_zero]
  have hpyth := (congrArg (fun z ↦ ‖z‖ ^ 2) hmap).trans
    (norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (hpwise.set_pairwise ↑s))
  refine hpyth.trans_le (Finset.sum_le_sum fun k _ ↦ ?_)
  have hk_ne : openBoxDirichletEigenvalue a b k ≠ 0 := (openBoxDirichletEigenvalue_pos hab k).ne'
  have h1 := norm_coordSecondDerivL_openBoxSineH2_sq_le hab j m k
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  calc (d k) ^ 2 * ‖coordSecondDerivL j m (openBoxSineH2 hab k)‖ ^ 2
      ≤ (d k) ^ 2 * (openBoxDirichletEigenvalue a b k) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = (c k) ^ 2 := by dsimp only [d]; field_simp [hk_ne]

private lemma norm_grad_sineSum_sq_le (hab : ∀ i, a i < b i)
    (s : Finset (Fin (n + 1) → ℕ)) (c : (Fin (n + 1) → ℕ) → ℝ) :
    ‖W1p.gradient (Wkp.firstOrder 1
      (∑ k ∈ s, (c k / openBoxDirichletEigenvalue a b k) • openBoxSineH2 hab k))‖ ^ 2 ≤
      (∑ i : Fin (n + 1), (π / (b i - a i)) ^ 2)⁻¹ * ∑ k ∈ s, (c k) ^ 2 := by
  let B := openBoxSineHilbertBasis hab
  let lam := openBoxDirichletEigenvalue a b
  let lam₁ : ℝ := ∑ i : Fin (n + 1), (π / (b i - a i)) ^ 2
  have hlam₁_pos : 0 < lam₁ := Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨0, Finset.mem_univ 0,
    sq_pos_of_pos (div_pos Real.pi_pos (sub_pos.2 (hab 0)))⟩
  let d : (Fin (n + 1) → ℕ) → ℝ := fun k ↦ c k / lam k
  let us : Wkp volume (openBox a b) 2 2 := ∑ k ∈ s, d k • openBoxSineH2 hab k
  have hval_eq : Wkp.value 2 us = ∑ k ∈ s, d k • B k := by
    rw [← Wkp.valueL_apply 2 us]; dsimp only [us]; rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, Wkp.valueL_apply, value_openBoxSineH2]
  have hus0 : Wkp.firstOrder 1 us ∈ w1p0Submodule volume (openBox a b) 2 := by
    have hsum : Wkp.firstOrder 1 us = ∑ k ∈ s, d k • Wkp.firstOrder 1 (openBoxSineH2 hab k) := by
      rw [← Wkp.firstOrderL_apply 1 us]; dsimp only [us]; rw [map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, Wkp.firstOrderL_apply]
    rw [hsum]
    exact (w1p0Submodule volume (openBox a b) 2).toSubmodule.sum_mem fun k _ ↦
      (w1p0Submodule volume (openBox a b) 2).toSubmodule.smul_mem (d k)
        (firstOrder_openBoxSineH2_mem_w1p0 hab k)
  have hlap_us : -(weakLaplacianL us) = ∑ k ∈ s, c k • B k := neg_weakLaplacianL_sineSum hab s c
  change ‖W1p.gradient (Wkp.firstOrder 1 us)‖ ^ 2 ≤ lam₁⁻¹ * ∑ k ∈ s, (c k) ^ 2
  clear_value us B
  let u₀ : W1p0 volume (openBox a b) 2 :=
    ⟨Wkp.firstOrder 1 us, (ClosedSubmodule.mem_toSubmodule_iff _ _).2 hus0⟩
  have hself := W1p0.dirichletForm_apply_self u₀
  have hgreen := dirichletForm_eq_inner_neg_weakLaplacianL us hus0 u₀
  have h1 : W1p0.dirichletForm volume (openBox a b) ⟨Wkp.firstOrder 1 us, hus0⟩ u₀ =
      W1p0.dirichletForm volume (openBox a b) u₀ u₀ :=
    congrArg (fun z ↦ W1p0.dirichletForm volume (openBox a b) z u₀) (Subtype.ext rfl)
  have hval_u0 : W1p0.valueL u₀ = Wkp.value 2 us :=
    (W1p0.valueL_apply u₀).trans (Wkp.value_firstOrder 1 us)
  have hgrad_u0 : ‖W1p.gradient (Wkp.firstOrder 1 us)‖ ^ 2 =
      ‖W1p.gradient (u₀ : W1p volume (openBox a b) 2)‖ ^ 2 := rfl
  clear_value u₀
  have hinner_eq : ⟪-(weakLaplacianL us), W1p0.valueL u₀⟫_ℝ =
      ⟪∑ k ∈ s, c k • B k, ∑ k' ∈ s, d k' • B k'⟫_ℝ :=
    congrArg₂ (inner ℝ) hlap_us (hval_u0.trans hval_eq)
  have heq_inner : ‖W1p.gradient (Wkp.firstOrder 1 us)‖ ^ 2 =
      ∑ k ∈ s, ⟪c k • B k, ∑ k' ∈ s, d k' • B k'⟫_ℝ :=
    hgrad_u0.trans (hself.symm.trans (h1.symm.trans (hgreen.trans
      (hinner_eq.trans (sum_inner s _ _)))))
  have hinner_sum : (∑ k ∈ s, ⟪c k • B k, ∑ k' ∈ s, d k' • B k'⟫_ℝ) = ∑ k ∈ s, c k * d k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [real_inner_smul_left, inner_sum]
    have hterm : (∑ k' ∈ s, ⟪B k, d k' • B k'⟫_ℝ) = d k := by
      rw [Finset.sum_eq_single k]
      · rw [real_inner_smul_right, orthonormal_iff_ite.mp B.orthonormal k k, ite_eq_left rfl,
          mul_one]
      · intro k' _ hne
        rw [real_inner_smul_right, orthonormal_iff_ite.mp B.orthonormal k k',
          ite_eq_right hne.symm, mul_zero]
      · intro hns; exact absurd hk hns
    rw [hterm]
  rw [heq_inner, hinner_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hinv : (lam k)⁻¹ ≤ lam₁⁻¹ :=
    inv_anti₀ hlam₁_pos (firstEigenvalue_le_openBoxDirichletEigenvalue hab k)
  dsimp only [d]; rw [mul_div_assoc', ← sq, div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)

/-- **Uniform `H^2` energy bound for finite Dirichlet sine spectral sums.** For any finite set `s`
of modes and coefficients `c`, the Poisson spectral sum
`u_s = ∑ k ∈ s, (c k / λ_k) • openBoxSineH2 hab k` satisfies
`‖u_s‖_{H^2(Ω)}^2 ≤ boxH2RegConst a b ^ 2 * ∑ k ∈ s, (c k)^2`. -/
theorem norm_sq_sineSum_le (hab : ∀ i, a i < b i) (s : Finset (Fin (n + 1) → ℕ))
    (c : (Fin (n + 1) → ℕ) → ℝ) :
    ‖∑ k ∈ s, (c k / openBoxDirichletEigenvalue a b k) • openBoxSineH2 hab k‖ ^ 2 ≤
      (boxH2RegConst a b) ^ 2 * ∑ k ∈ s, (c k) ^ 2 := by
  let B := openBoxSineHilbertBasis hab
  let lam := openBoxDirichletEigenvalue a b
  let lam₁ : ℝ := ∑ i : Fin (n + 1), (π / (b i - a i)) ^ 2
  have hlam₁_pos : 0 < lam₁ := Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨0, Finset.mem_univ 0,
    sq_pos_of_pos (div_pos Real.pi_pos (sub_pos.2 (hab 0)))⟩
  let d : (Fin (n + 1) → ℕ) → ℝ := fun k ↦ c k / lam k
  let us : Wkp volume (openBox a b) 2 2 := ∑ k ∈ s, d k • openBoxSineH2 hab k
  have hus_norm : ‖us‖ ^ 2 =
      ‖Wkp.value 2 us‖ ^ 2 + ‖W1p.gradient (Wkp.firstOrder 1 us)‖ ^ 2 +
        ‖Wkp.iteratedGradient 1 us‖ ^ 2 := by
    rw [Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 us,
      Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 (Wkp.lowerOrder 1 us),
      Wkp.lowerOrder_zero, Wkp.value_lowerOrder_one, ← Wkp.gradient_firstOrder_one]
  have hval_eq : Wkp.value 2 us = ∑ k ∈ s, d k • B k := by
    rw [← Wkp.valueL_apply 2 us]; dsimp only [us]; rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, Wkp.valueL_apply, value_openBoxSineH2]
  have hval_sq : ‖Wkp.value 2 us‖ ^ 2 ≤ (lam₁ ^ 2)⁻¹ * ∑ k ∈ s, (c k) ^ 2 := by
    clear_value us B
    have hpwise_B : Pairwise fun k k' ↦ ⟪d k • B k, d k' • B k'⟫_ℝ = 0 := by
      intro k k' hne; rw [real_inner_smul_left, real_inner_smul_right,
        orthonormal_iff_ite.mp B.orthonormal k k', ite_eq_right hne, mul_zero, mul_zero]
    have hpyth := (congrArg (fun z ↦ ‖z‖ ^ 2) hval_eq).trans
      (norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (hpwise_B.set_pairwise ↑s))
    rw [hpyth, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk_le : lam₁ ≤ lam k := firstEigenvalue_le_openBoxDirichletEigenvalue hab k
    have hinv_sq : ((lam k) ^ 2)⁻¹ ≤ (lam₁ ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hlam₁_pos) (pow_le_pow_left₀ hlam₁_pos.le hk_le 2)
    rw [norm_smul, B.orthonormal.norm_eq_one k, mul_one, Real.norm_eq_abs, sq_abs]
    dsimp [d]; rw [div_pow, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right hinv_sq (sq_nonneg _)
  have hgrad_sq : ‖W1p.gradient (Wkp.firstOrder 1 us)‖ ^ 2 ≤ lam₁⁻¹ * ∑ k ∈ s, (c k) ^ 2 :=
    norm_grad_sineSum_sq_le hab s c
  have hhess_sq : ‖Wkp.iteratedGradient 1 us‖ ^ 2 ≤
      ((n + 1 : ℝ) ^ 2) * ∑ k ∈ s, (c k) ^ 2 := by
    refine (norm_iteratedGradient_one_sq_le_sum_coordSecondDeriv us).trans ?_
    calc ∑ j : Fin (n + 1), ∑ m : Fin (n + 1), ‖coordSecondDerivL j m us‖ ^ 2
        ≤ ∑ _j : Fin (n + 1), ∑ _m : Fin (n + 1), ∑ k ∈ s, (c k) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun m _ ↦
            norm_coordSecondDerivL_sineSum_sq_le hab j m s c
      _ = ((n + 1 : ℝ) ^ 2) * ∑ k ∈ s, (c k) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]; ring
  have hreg_sq : (boxH2RegConst a b) ^ 2 = (lam₁ ^ 2)⁻¹ + lam₁⁻¹ + ((n + 1 : ℝ) ^ 2) := by
    rw [boxH2RegConst_def]; exact Real.sq_sqrt (by positivity)
  change ‖us‖ ^ 2 ≤ (boxH2RegConst a b) ^ 2 * ∑ k ∈ s, (c k) ^ 2
  exact hus_norm.trans_le ((add_le_add (add_le_add hval_sq hgrad_sq) hhess_sq).trans_eq
    (by rw [hreg_sq]; ring))

end SineH2Modes

/-! ### Dirichlet Poisson $H^2$ regularity and Fourier sine density -/

section PoissonRegularity

variable {n : ℕ} {a b : Fin (n + 1) → ℝ}

/-- Summability in `H^2(openBox a b)` of the Dirichlet sine Poisson series
`∑' k, ((B.repr g k) / λ_k) • openBoxSineH2 hab k` for every `g ∈ L^2(openBox a b)`. -/
theorem summable_dirichletPoissonMode (hab : ∀ i, a i < b i)
    (g : Lp ℝ 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    Summable fun k : Fin (n + 1) → ℕ ↦
      (((openBoxSineHilbertBasis hab).repr g k) / openBoxDirichletEigenvalue a b k) •
        openBoxSineH2 hab k := by
  classical
  let B := openBoxSineHilbertBasis hab
  let c : (Fin (n + 1) → ℕ) → ℝ := fun k ↦ B.repr g k
  have hc_sum : Summable fun k ↦ (c k) ^ 2 := by
    simpa [c, Real.norm_eq_abs, sq_abs] using (lp.memℓp (B.repr g)).summable two_pos
  rw [summable_iff_cauchySeq_finset, cauchySeq_finset_iff_sum_vanishing]
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hC_pos : 0 < boxH2RegConst a b := boxH2RegConst_pos a b
  have hδ : 0 < (ε / (2 * boxH2RegConst a b)) ^ 2 := by positivity
  obtain ⟨s, hs⟩ := cauchySeq_finset_iff_sum_vanishing.mp
    (summable_iff_cauchySeq_finset.mp hc_sum) _ (Metric.ball_mem_nhds 0 hδ)
  refine ⟨s, fun t hts ↦ hball ?_⟩
  rw [mem_ball_zero_iff]
  have ht_lt : ∑ k ∈ t, (c k) ^ 2 < (ε / (2 * boxH2RegConst a b)) ^ 2 := by
    have hmem := hs t hts
    rw [mem_ball_zero_iff, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hmem
    exact hmem
  have hnorm_sq := norm_sq_sineSum_le hab t c
  have hle : ‖∑ k ∈ t, (c k / openBoxDirichletEigenvalue a b k) • openBoxSineH2 hab k‖ ≤
      ε / 2 := by
    have hmul : (boxH2RegConst a b) ^ 2 * ∑ k ∈ t, (c k) ^ 2 ≤ (ε / 2) ^ 2 := by
      calc (boxH2RegConst a b) ^ 2 * ∑ k ∈ t, (c k) ^ 2
          ≤ (boxH2RegConst a b) ^ 2 * (ε / (2 * boxH2RegConst a b)) ^ 2 :=
            mul_le_mul_of_nonneg_left ht_lt.le (sq_nonneg _)
        _ = (ε / 2) ^ 2 := by field_simp [hC_pos.ne']
    exact (Real.le_sqrt_of_sq_le (hnorm_sq.trans hmul)).trans_eq (Real.sqrt_sq (by positivity))
  linarith

/-- Norm bound `‖∑' k, ((B.repr g k) / λ_k) • φ_k‖_{H^2} ≤ boxH2RegConst a b * ‖g‖_{L^2}` on
the `H^2`-convergent Dirichlet sine Poisson series. -/
theorem norm_tsum_dirichletPoissonMode_le (hab : ∀ i, a i < b i)
    (g : Lp ℝ 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ‖∑' k : Fin (n + 1) → ℕ,
        (((openBoxSineHilbertBasis hab).repr g k) / openBoxDirichletEigenvalue a b k) •
          openBoxSineH2 hab k‖ ≤
      boxH2RegConst a b * ‖g‖ := by
  let B := openBoxSineHilbertBasis hab
  let c : (Fin (n + 1) → ℕ) → ℝ := fun k ↦ B.repr g k
  have hsum := (summable_dirichletPoissonMode hab g).hasSum
  have hclosed : IsClosed {u : Wkp volume (openBox a b) 2 2 |
      ‖u‖ ≤ boxH2RegConst a b * ‖g‖} :=
    isClosed_le continuous_norm continuous_const
  refine hclosed.mem_of_tendsto hsum (Eventually.of_forall fun s ↦ ?_)
  have hc_le : ∑ k ∈ s, (c k) ^ 2 ≤ ‖g‖ ^ 2 := by
    have h1 := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) (B.repr g) s
    simpa [c, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, B.repr.norm_map g]
      using h1
  have hsq : ‖∑ k ∈ s, (c k / openBoxDirichletEigenvalue a b k) • openBoxSineH2 hab k‖ ^ 2 ≤
      (boxH2RegConst a b * ‖g‖) ^ 2 := by
    calc ‖∑ k ∈ s, (c k / openBoxDirichletEigenvalue a b k) • openBoxSineH2 hab k‖ ^ 2
        ≤ (boxH2RegConst a b) ^ 2 * ∑ k ∈ s, (c k) ^ 2 := norm_sq_sineSum_le hab s c
      _ ≤ (boxH2RegConst a b) ^ 2 * ‖g‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hc_le (sq_nonneg _)
      _ = (boxH2RegConst a b * ‖g‖) ^ 2 := (mul_pow _ _ 2).symm
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq
    (Real.sqrt_sq (mul_nonneg (boxH2RegConst_pos a b).le (norm_nonneg g)))

/-- Underlying linear map for the Dirichlet Poisson `H^2` solution operator on `openBox a b`. -/
def dirichletPoissonH2LM (hab : ∀ i, a i < b i) :
    Lp ℝ 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1))))) →ₗ[ℝ]
      Wkp volume (openBox a b) 2 2 where
  toFun g := ∑' k : Fin (n + 1) → ℕ,
    (((openBoxSineHilbertBasis hab).repr g k) / openBoxDirichletEigenvalue a b k) •
      openBoxSineH2 hab k
  map_add' g₁ g₂ := by
    have hs₁ := (summable_dirichletPoissonMode hab g₁).hasSum
    have hs₂ := (summable_dirichletPoissonMode hab g₂).hasSum
    have hs₁₂ := (summable_dirichletPoissonMode hab (g₁ + g₂)).hasSum
    have hcongr : ∀ k : Fin (n + 1) → ℕ,
        (((openBoxSineHilbertBasis hab).repr (g₁ + g₂) k) / openBoxDirichletEigenvalue a b k) •
            openBoxSineH2 hab k =
          (((openBoxSineHilbertBasis hab).repr g₁ k) / openBoxDirichletEigenvalue a b k) •
              openBoxSineH2 hab k +
            (((openBoxSineHilbertBasis hab).repr g₂ k) / openBoxDirichletEigenvalue a b k) •
              openBoxSineH2 hab k := fun k ↦ by
      have hc : (openBoxSineHilbertBasis hab).repr (g₁ + g₂) k =
          (openBoxSineHilbertBasis hab).repr g₁ k + (openBoxSineHilbertBasis hab).repr g₂ k := by
        rw [map_add, lp.coeFn_add, Pi.add_apply]
      rw [hc, add_div, add_smul]
    exact hs₁₂.unique (HasSum.congr_fun (hs₁.add hs₂) hcongr)
  map_smul' r g := by
    have hs := (summable_dirichletPoissonMode hab g).hasSum
    have hsr := (summable_dirichletPoissonMode hab (r • g)).hasSum
    have hcongr : ∀ k : Fin (n + 1) → ℕ,
        (((openBoxSineHilbertBasis hab).repr (r • g) k) / openBoxDirichletEigenvalue a b k) •
            openBoxSineH2 hab k =
          r • ((((openBoxSineHilbertBasis hab).repr g k) /
              openBoxDirichletEigenvalue a b k) • openBoxSineH2 hab k) := fun k ↦ by
      have hc : (openBoxSineHilbertBasis hab).repr (r • g) k =
          r * (openBoxSineHilbertBasis hab).repr g k := by
        rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      rw [hc, mul_div_assoc, mul_smul]
    rw [RingHom.id_apply]
    exact hsr.unique (HasSum.congr_fun (hs.const_smul r) hcongr)

/-- **Dirichlet Poisson `H^2` solution operator on `openBox a b`.** Maps every forcing
`g ∈ L^2(openBox a b)` continuously to the unique `u ∈ H^2(openBox a b) ∩ H^1_0(openBox a b)`
solving `-Δ u = g`, constructed as the `H^2`-convergent Fourier sine series. -/
def dirichletPoissonH2 (hab : ∀ i, a i < b i) :
    Lp ℝ 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
      Wkp volume (openBox a b) 2 2 :=
  (dirichletPoissonH2LM hab).mkContinuous (boxH2RegConst a b)
    (norm_tsum_dirichletPoissonMode_le hab)

/-- Evaluation of `PaperLib.FiniteElement.dirichletPoissonH2 hab g` as the Fourier sine `tsum`
in `H^2(openBox a b)`. -/
theorem dirichletPoissonH2_apply (hab : ∀ i, a i < b i)
    (g : Lp ℝ 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    dirichletPoissonH2 hab g =
      ∑' k : Fin (n + 1) → ℕ,
        (((openBoxSineHilbertBasis hab).repr g k) / openBoxDirichletEigenvalue a b k) •
          openBoxSineH2 hab k := by rfl

/-- Unconditional `HasSum` expansion of `PaperLib.FiniteElement.dirichletPoissonH2 hab g` in
`H^2(openBox a b)`. -/
theorem hasSum_dirichletPoissonH2 (hab : ∀ i, a i < b i)
    (g : Lp ℝ 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    HasSum (fun k : Fin (n + 1) → ℕ ↦
      (((openBoxSineHilbertBasis hab).repr g k) / openBoxDirichletEigenvalue a b k) •
        openBoxSineH2 hab k) (dirichletPoissonH2 hab g) := by
  rw [dirichletPoissonH2_apply]
  exact (summable_dirichletPoissonMode hab g).hasSum

/-- **Open-box `H^2` elliptic regularity estimate.** For every `g ∈ L^2(openBox a b)`,
`‖dirichletPoissonH2 hab g‖_{H^2(Ω)} ≤ boxH2RegConst a b * ‖g‖_{L^2(Ω)}`. -/
theorem norm_dirichletPoissonH2_le (hab : ∀ i, a i < b i)
    (g : Lp ℝ 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ‖dirichletPoissonH2 hab g‖ ≤ boxH2RegConst a b * ‖g‖ := by
  rw [dirichletPoissonH2_apply]
  exact norm_tsum_dirichletPoissonMode_le hab g

/-- Homogeneous Dirichlet boundary condition for `dirichletPoissonH2 hab g`: its first-order jet
lies in `w1p0Submodule volume (openBox a b) 2`. -/
theorem firstOrder_dirichletPoissonH2_mem_w1p0 (hab : ∀ i, a i < b i)
    (g : Lp ℝ 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    Wkp.firstOrder 1 (dirichletPoissonH2 hab g) ∈ w1p0Submodule volume (openBox a b) 2 := by
  have hlim : Tendsto (fun s : Finset (Fin (n + 1) → ℕ) ↦
      Wkp.firstOrderL 1 (∑ k ∈ s,
        (((openBoxSineHilbertBasis hab).repr g k) / openBoxDirichletEigenvalue a b k) •
          openBoxSineH2 hab k))
      atTop (𝓝 (Wkp.firstOrder 1 (dirichletPoissonH2 hab g))) := by
    rw [← Wkp.firstOrderL_apply 1 (dirichletPoissonH2 hab g)]
    exact ((Wkp.firstOrderL 1).continuous.tendsto _).comp (hasSum_dirichletPoissonH2 hab g)
  refine (w1p0Submodule volume (openBox a b) 2).isClosed.mem_of_tendsto hlim
    (Eventually.of_forall fun s ↦ ?_)
  rw [map_sum]
  refine (w1p0Submodule volume (openBox a b) 2).toSubmodule.sum_mem fun k _ ↦ ?_
  rw [map_smul, Wkp.firstOrderL_apply]
  exact (w1p0Submodule volume (openBox a b) 2).toSubmodule.smul_mem _
    (firstOrder_openBoxSineH2_mem_w1p0 hab k)

/-- Exact strong-form PDE identity `-weakLaplacianL (dirichletPoissonH2 hab g) = g` in
`L^2(openBox a b)`. -/
theorem neg_weakLaplacianL_dirichletPoissonH2 (hab : ∀ i, a i < b i)
    (g : Lp ℝ 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    -(weakLaplacianL (dirichletPoissonH2 hab g)) = g := by
  let B := openBoxSineHilbertBasis hab
  let c : (Fin (n + 1) → ℕ) → ℝ := fun k ↦ (B.repr g k) / openBoxDirichletEigenvalue a b k
  have h1 := (-weakLaplacianL).hasSum (hasSum_dirichletPoissonH2 hab g)
  have hcongr : ∀ k, (B.repr g k) • B k = -(weakLaplacianL (c k • openBoxSineH2 hab k)) :=
    fun k ↦ by
      have hk_ne := (openBoxDirichletEigenvalue_pos hab k).ne'
      have ha := congrArg Neg.neg (map_smul weakLaplacianL (c k) (openBoxSineH2 hab k))
      have hb := congrArg (fun z ↦ -(c k • z)) (weakLaplacianL_openBoxSineH2 hab k)
      have hc : -(c k • (-(openBoxDirichletEigenvalue a b k) • B k)) =
          (-(c k * -(openBoxDirichletEigenvalue a b k))) • B k := by rw [smul_smul, neg_smul]
      have hd : -(c k * -(openBoxDirichletEigenvalue a b k)) = B.repr g k := by
        dsimp [c]; field_simp [hk_ne]
      exact (ha.trans (hb.trans (hc.trans (congrArg (· • B k) hd)))).symm
  exact (HasSum.congr_fun h1 hcongr).unique (B.hasSum_repr g)

/-- Exact weak Laplacian evaluation `weakLaplacianL (dirichletPoissonH2 hab g) = -g`. -/
theorem weakLaplacianL_dirichletPoissonH2 (hab : ∀ i, a i < b i)
    (g : Lp ℝ 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    weakLaplacianL (dirichletPoissonH2 hab g) = -g :=
  (neg_neg (weakLaplacianL (dirichletPoissonH2 hab g))).symm.trans
    (congrArg Neg.neg (neg_weakLaplacianL_dirichletPoissonH2 hab g))

/-- **Variational Dirichlet formulation for `dirichletPoissonH2 hab g`.** For every test function
`v ∈ H^1_0(openBox a b)`, `∫_Ω ⟪∇(dirichletPoissonH2 hab g), ∇v⟫ = ⟪g, v⟫_{L^2(Ω)}`. -/
theorem dirichletForm_dirichletPoissonH2_eq (hab : ∀ i, a i < b i)
    (g : Lp ℝ 2 (volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (v : W1p0 volume (openBox a b) 2) :
    W1p0.dirichletForm volume (openBox a b)
        ⟨Wkp.firstOrder 1 (dirichletPoissonH2 hab g),
          firstOrder_dirichletPoissonH2_mem_w1p0 hab g⟩ v =
      ⟪g, W1p0.valueL v⟫_ℝ :=
  (dirichletForm_eq_inner_neg_weakLaplacianL (dirichletPoissonH2 hab g)
    (firstOrder_dirichletPoissonH2_mem_w1p0 hab g) v).trans
    (congrArg (fun z ↦ ⟪z, W1p0.valueL v⟫_ℝ) (neg_weakLaplacianL_dirichletPoissonH2 hab g))

/-- **Surjectivity / Elliptic `H^2` Reconstruction on `H^2(Ω) ∩ H^1_0(Ω)`.** Every
`w ∈ H^2(openBox a b)` whose first-order part lies in `H^1_0(openBox a b)` is uniquely recovered
from its weak Laplacian as `w = dirichletPoissonH2 hab (-weakLaplacianL w)`. -/
theorem eq_dirichletPoissonH2_of_mem_w1p0 (hab : ∀ i, a i < b i)
    (w : Wkp volume (openBox a b) 2 2)
    (hw0 : Wkp.firstOrder 1 w ∈ w1p0Submodule volume (openBox a b) 2) :
    w = dirichletPoissonH2 hab (-(weakLaplacianL w)) := by
  let g := -(weakLaplacianL w)
  let u := dirichletPoissonH2 hab g
  let w₀ : W1p0 volume (openBox a b) 2 :=
    ⟨Wkp.firstOrder 1 w, (ClosedSubmodule.mem_toSubmodule_iff _ _).2 hw0⟩
  let u₀ : W1p0 volume (openBox a b) 2 :=
    ⟨Wkp.firstOrder 1 u,
      (ClosedSubmodule.mem_toSubmodule_iff _ _).2 (firstOrder_dirichletPoissonH2_mem_w1p0 hab g)⟩
  have hcoercive := isCoercive_dirichletForm_openBox a b
  have hform_eq : ∀ v : W1p0 volume (openBox a b) 2,
      W1p0.dirichletForm volume (openBox a b) (w₀ - u₀) v = 0 := by
    intro v
    have hw_v : W1p0.dirichletForm volume (openBox a b) w₀ v = ⟪g, W1p0.valueL v⟫_ℝ := by
      have h1 : W1p0.dirichletForm volume (openBox a b) w₀ v =
          W1p0.dirichletForm volume (openBox a b) ⟨Wkp.firstOrder 1 w, hw0⟩ v :=
        congrArg (fun z : W1p0 volume (openBox a b) 2 ↦
          W1p0.dirichletForm volume (openBox a b) z v) (Subtype.ext rfl)
      exact h1.trans (dirichletForm_eq_inner_neg_weakLaplacianL w hw0 v)
    have hu_v : W1p0.dirichletForm volume (openBox a b) u₀ v = ⟪g, W1p0.valueL v⟫_ℝ := by
      have h1 : W1p0.dirichletForm volume (openBox a b) u₀ v =
          W1p0.dirichletForm volume (openBox a b)
            ⟨Wkp.firstOrder 1 u, firstOrder_dirichletPoissonH2_mem_w1p0 hab g⟩ v :=
        congrArg (fun z : W1p0 volume (openBox a b) 2 ↦
          W1p0.dirichletForm volume (openBox a b) z v) (Subtype.ext rfl)
      exact h1.trans (dirichletForm_dirichletPoissonH2_eq hab g v)
    have hsub : W1p0.dirichletForm volume (openBox a b) (w₀ - u₀) v =
        W1p0.dirichletForm volume (openBox a b) w₀ v -
          W1p0.dirichletForm volume (openBox a b) u₀ v := by
      let B := W1p0.dirichletForm volume (openBox a b)
      exact congrArg (fun f : W1p0 volume (openBox a b) 2 →L[ℝ] ℝ ↦ f v) (map_sub B w₀ u₀)
    exact hsub.trans ((congrArg₂ Sub.sub hw_v hu_v).trans (sub_self _))
  obtain ⟨C, hC_pos, hC_bound⟩ := hcoercive
  have hself0 := hform_eq (w₀ - u₀)
  have hle0 : C * ‖w₀ - u₀‖ * ‖w₀ - u₀‖ ≤ 0 := (hC_bound (w₀ - u₀)).trans_eq hself0
  have hnorm0 : ‖w₀ - u₀‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖w₀ - u₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    linarith [mul_pos (mul_pos hC_pos hpos) hpos]
  have hw₀_eq : w₀ = u₀ := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have h1 : Wkp.value 2 w = W1p0.valueL w₀ :=
    (Wkp.value_firstOrder 1 w).symm.trans (W1p0.valueL_apply w₀).symm
  have h2 : W1p0.valueL w₀ = W1p0.valueL u₀ := congrArg W1p0.valueL hw₀_eq
  have h3 : W1p0.valueL u₀ = Wkp.value 2 u :=
    (W1p0.valueL_apply u₀).trans (Wkp.value_firstOrder 1 u)
  exact Wkp.ext 2 (h1.trans (h2.trans h3))

/-- Fourier sine coefficient relation for any `w ∈ H^2(openBox a b) ∩ H^1_0(openBox a b)`:
`⟪φ_k, -weakLaplacianL w⟫_{L^2} = λ_k * ⟪φ_k, w⟫_{L^2}`. -/
theorem repr_neg_weakLaplacianL_of_mem_w1p0 (hab : ∀ i, a i < b i)
    (w : Wkp volume (openBox a b) 2 2)
    (hw0 : Wkp.firstOrder 1 w ∈ w1p0Submodule volume (openBox a b) 2)
    (k : Fin (n + 1) → ℕ) :
    (openBoxSineHilbertBasis hab).repr (-(weakLaplacianL w)) k =
      openBoxDirichletEigenvalue a b k *
        (openBoxSineHilbertBasis hab).repr (Wkp.value 2 w) k := by
  let B := openBoxSineHilbertBasis hab
  let φk := openBoxSineH2 hab k
  have hφ0 := firstOrder_openBoxSineH2_mem_w1p0 hab k
  let w₀ : W1p0 volume (openBox a b) 2 :=
    ⟨Wkp.firstOrder 1 w, (ClosedSubmodule.mem_toSubmodule_iff _ _).2 hw0⟩
  let φ₀ : W1p0 volume (openBox a b) 2 :=
    ⟨Wkp.firstOrder 1 φk, (ClosedSubmodule.mem_toSubmodule_iff _ _).2 hφ0⟩
  have hsymm : W1p0.dirichletForm volume (openBox a b) w₀ φ₀ =
      W1p0.dirichletForm volume (openBox a b) φ₀ w₀ := by
    have h1 := W1p0.dirichletForm_apply w₀ φ₀
    have h2 := W1p0.dirichletForm_apply φ₀ w₀
    have h3 : ∫ x in openBox a b, ⟪W1p.gradient (w₀ : W1p volume (openBox a b) 2) x,
          W1p.gradient (φ₀ : W1p volume (openBox a b) 2) x⟫_ℝ =
        ∫ x in openBox a b, ⟪W1p.gradient (φ₀ : W1p volume (openBox a b) 2) x,
          W1p.gradient (w₀ : W1p volume (openBox a b) 2) x⟫_ℝ :=
      integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
    exact h1.trans (h3.trans h2.symm)
  have hw_φ : W1p0.dirichletForm volume (openBox a b) w₀ φ₀ = ⟪-(weakLaplacianL w), B k⟫_ℝ :=
    (congrArg (fun z ↦ W1p0.dirichletForm volume (openBox a b) z φ₀) (Subtype.ext rfl)).trans
      ((dirichletForm_eq_inner_neg_weakLaplacianL w hw0 φ₀).trans
        (congrArg (inner ℝ (-(weakLaplacianL w)))
          ((W1p0.valueL_apply φ₀).trans
            ((Wkp.value_firstOrder 1 φk).trans (value_openBoxSineH2 hab k)))))
  have hφ_w : W1p0.dirichletForm volume (openBox a b) φ₀ w₀ =
      openBoxDirichletEigenvalue a b k * ⟪B k, Wkp.value 2 w⟫_ℝ := by
    have hlap_φ : -(weakLaplacianL φk) = openBoxDirichletEigenvalue a b k • B k :=
      (congrArg Neg.neg (weakLaplacianL_openBoxSineH2 hab k)).trans
        ((neg_smul _ _).symm.trans (congrArg (· • B k) (neg_neg _)))
    exact (congrArg (fun z ↦ W1p0.dirichletForm volume (openBox a b) z w₀) (Subtype.ext rfl)).trans
      ((dirichletForm_eq_inner_neg_weakLaplacianL φk hφ0 w₀).trans
        ((congrArg₂ (inner ℝ) hlap_φ
            ((W1p0.valueL_apply w₀).trans (Wkp.value_firstOrder 1 w))).trans
          (real_inner_smul_left _ _ _)))
  have hlhs : B.repr (-(weakLaplacianL w)) k = ⟪-(weakLaplacianL w), B k⟫_ℝ :=
    (HilbertBasis.repr_apply_apply B (-(weakLaplacianL w)) k).trans (real_inner_comm _ _)
  have hrhs : openBoxDirichletEigenvalue a b k * ⟪B k, Wkp.value 2 w⟫_ℝ =
      openBoxDirichletEigenvalue a b k * B.repr (Wkp.value 2 w) k :=
    congrArg (openBoxDirichletEigenvalue a b k * ·)
      (HilbertBasis.repr_apply_apply B (Wkp.value 2 w) k).symm
  exact hlhs.trans (hw_φ.symm.trans (hsymm.trans (hφ_w.trans hrhs)))

/-- **Density of finite Fourier sine sums in `H^2(openBox a b) ∩ H^1_0(openBox a b)`.** For every
`w ∈ H^2(openBox a b)` with `Wkp.firstOrder 1 w ∈ w1p0Submodule volume (openBox a b) 2`, its
finite Fourier sine partial sums converge to `w` in the `H^2` norm along `Filter.atTop`. -/
theorem tendsto_sinePartialSum_of_mem_w1p0 (hab : ∀ i, a i < b i)
    (w : Wkp volume (openBox a b) 2 2)
    (hw0 : Wkp.firstOrder 1 w ∈ w1p0Submodule volume (openBox a b) 2) :
    Tendsto (fun s : Finset (Fin (n + 1) → ℕ) ↦
      ∑ k ∈ s, ((openBoxSineHilbertBasis hab).repr (Wkp.value 2 w) k) • openBoxSineH2 hab k)
      atTop (𝓝 w) := by
  have hw_eq := eq_dirichletPoissonH2_of_mem_w1p0 hab w hw0
  have hsum := hasSum_dirichletPoissonH2 hab (-(weakLaplacianL w))
  have hterm : ∀ k : Fin (n + 1) → ℕ,
      ((openBoxSineHilbertBasis hab).repr (Wkp.value 2 w) k) • openBoxSineH2 hab k =
        (((openBoxSineHilbertBasis hab).repr (-(weakLaplacianL w)) k) /
          openBoxDirichletEigenvalue a b k) • openBoxSineH2 hab k := fun k ↦ by
    have hk_ne : openBoxDirichletEigenvalue a b k ≠ 0 :=
      (openBoxDirichletEigenvalue_pos hab k).ne'
    have hc : (openBoxSineHilbertBasis hab).repr (Wkp.value 2 w) k =
        ((openBoxSineHilbertBasis hab).repr (-(weakLaplacianL w)) k) /
          openBoxDirichletEigenvalue a b k := by
      rw [repr_neg_weakLaplacianL_of_mem_w1p0 hab w hw0 k, mul_div_cancel_left₀ _ hk_ne]
    exact congrArg (· • openBoxSineH2 hab k) hc
  have hsum' : Tendsto (fun s : Finset (Fin (n + 1) → ℕ) ↦
      ∑ k ∈ s, ((openBoxSineHilbertBasis hab).repr (Wkp.value 2 w) k) • openBoxSineH2 hab k)
      atTop (𝓝 (dirichletPoissonH2 hab (-(weakLaplacianL w)))) :=
    HasSum.congr_fun hsum hterm
  exact hsum'.trans_eq (congrArg 𝓝 hw_eq.symm)

end PoissonRegularity

/-! ### Concrete 1D witness on `(0, π)` -/

section Witness1D

/-- **Concrete 1D Dirichlet Poisson `H^2` witness on `(0, π)` (`n = 0`).** The principal normalized
sine mode `φ_0(x) = √(2/π) sin(x_0)` on `openBox (fun _ : Fin 1 ↦ 0) (fun _ ↦ π)` is nonzero in
`H^2`, satisfies `λ_0 = 1`, `-Δ_w φ_0 = φ_0`, and `dirichletPoissonH2 _ φ_0 = φ_0`. -/
private theorem dirichletPoissonH2_zero_pi_finOne_witness :
    let a : Fin 1 → ℝ := fun _ ↦ 0
    let b : Fin 1 → ℝ := fun _ ↦ π
    let hab : ∀ i : Fin 1, a i < b i := fun _ ↦ Real.pi_pos
    let k₀ : Fin 1 → ℕ := fun _ ↦ 0
    openBoxDirichletEigenvalue a b k₀ = 1 ∧
      openBoxSineH2 hab k₀ ≠ 0 ∧
      dirichletPoissonH2 hab (openBoxSineHilbertBasis hab k₀) = openBoxSineH2 hab k₀ ∧
      weakLaplacianL (openBoxSineH2 hab k₀) = -(openBoxSineHilbertBasis hab k₀) := by
  intro a b hab k₀
  let B := openBoxSineHilbertBasis hab
  have hlam : openBoxDirichletEigenvalue a b k₀ = 1 := by
    rw [openBoxDirichletEigenvalue_def, Fin.sum_univ_one]
    simp only [a, b, k₀, Nat.zero_add, Nat.cast_one, one_mul, sub_zero, div_self Real.pi_ne_zero,
      one_pow]
  have hne : openBoxSineH2 hab k₀ ≠ 0 := by
    intro h0
    have hv : B k₀ = 0 :=
      (value_openBoxSineH2 hab k₀).symm.trans
        ((Wkp.valueL_apply 2 (openBoxSineH2 hab k₀)).symm.trans
          ((congrArg (Wkp.valueL 2) h0).trans (map_zero (Wkp.valueL 2))))
    have hn : ‖B k₀‖ = 1 := B.orthonormal.norm_eq_one k₀
    have hn0 : ‖B k₀‖ = 0 := (congrArg norm hv).trans norm_zero
    exact zero_ne_one (hn0.symm.trans hn)
  have hlap : weakLaplacianL (openBoxSineH2 hab k₀) = -(B k₀) :=
    (weakLaplacianL_openBoxSineH2 hab k₀).trans
      ((congrArg (fun r : ℝ ↦ (-r) • B k₀) hlam).trans (neg_one_smul ℝ (B k₀)))
  have hsol : dirichletPoissonH2 hab (B k₀) = openBoxSineH2 hab k₀ := by
    have heq := eq_dirichletPoissonH2_of_mem_w1p0 hab (openBoxSineH2 hab k₀)
      (firstOrder_openBoxSineH2_mem_w1p0 hab k₀)
    have hneg : -(weakLaplacianL (openBoxSineH2 hab k₀)) = B k₀ :=
      (congrArg Neg.neg hlap).trans (neg_neg (B k₀))
    exact (congrArg (dirichletPoissonH2 hab) hneg.symm).trans heq.symm
  exact ⟨hlam, hne, hsol, hlap⟩

end Witness1D

end PaperLib.FiniteElement

end
