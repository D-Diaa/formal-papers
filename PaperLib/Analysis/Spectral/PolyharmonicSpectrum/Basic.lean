module

public import PaperLib.Analysis.PDE.PolyharmonicGreen
public import PaperLib.Analysis.Spectral.VariationalInertia
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Polyharmonic Sobolev Spaces $H^p_0(\Omega)$ and Higher-Order Coercivity

Polyharmonic bilinear forms $B_k$ on $\mathcal{D}(\Omega) = C^\infty_c(\Omega)$ over an open
subset $\Omega \subseteq E$ ($E$ finite-dimensional real inner product space), Hilbert completions
$H^p_0(\Omega)$ (`PaperLib.PDE.PolySobolevH0`), forgetful embeddings, $L^2(\Omega)$ and
$W^{1,2}_0(\Omega)$ identifications, extended forms $\mathcal{B}_r$ ($0 \le r \le p$),
directional derivatives $\partial_v$, Bochner identities, Cauchy--Schwarz interpolation, and
higher-order Poincaré coercivity on bounded domains.

## Main definitions

* `PaperLib.PDE.negIteratedLaplacian`, `PaperLib.PDE.negIteratedLaplacianTest`,
  `PaperLib.PDE.polyharmonicTestForm`.
* `PaperLib.PDE.PrePolySobolev`, `PaperLib.PDE.PolySobolevH0`,
  `PaperLib.PDE.PolySobolevH0.ofTestFunctionₗ`, `PaperLib.PDE.PolySobolevH0.toLowerL`,
  `PaperLib.PDE.PolySobolevH0.toLowerLeL`, `PaperLib.PDE.PolySobolevH0.toLpL`,
  `PaperLib.PDE.PolySobolevH0.toW1p0L`, `PaperLib.PDE.PolySobolevH0.equivW1p0`,
  `PaperLib.PDE.PolySobolevH0.energyForm`, `PaperLib.PDE.PolySobolevH0.partialDerivL`,
  `PaperLib.PDE.PolySobolevH0.partialDerivLeL`.

## Main results

* `PaperLib.PDE.lineDerivCLM_negIteratedLaplacianTest`,
  `PaperLib.PDE.polyharmonicTestForm_zero_isPosDefOn`,
  `PaperLib.PDE.polyharmonicTestForm_isPosDefOn`,
  `PaperLib.PDE.polyharmonicTestForm_eq_integral_mul_negIteratedLaplacian`,
  `PaperLib.PDE.sum_polyharmonicTestForm_lineDerivCLM`,
  `PaperLib.PDE.polyharmonicTestForm_sq_le`.
* `PaperLib.PDE.PolySobolevH0.induction_on`,
  `PaperLib.PDE.PolySobolevH0.denseRange_ofTestFunctionₗ`,
  `PaperLib.PDE.PolySobolevH0.toLpL_injective`,
  `PaperLib.PDE.PolySobolevH0.toLowerL_injective`,
  `PaperLib.PDE.PolySobolevH0.toLowerLeL_injective`,
  `PaperLib.PDE.PolySobolevH0.sum_energyForm_partialDerivL`,
  `PaperLib.PDE.PolySobolevH0.sum_energyForm_partialDerivLeL`,
  `PaperLib.PDE.PolySobolevH0.energyForm_sq_le_pred_mul_succ`,
  `PaperLib.PDE.PolySobolevH0.energyForm_zero_le_mul_one_of_subset_ball`,
  `PaperLib.PDE.PolySobolevH0.energyForm_le_pow_mul_of_subset_ball`,
  `PaperLib.PDE.PolySobolevH0.isCoercive_energyForm_top`,
  `PaperLib.PDE.PolySobolevH0.isPosDefOn_energyForm_of_isBounded`.

## References

* Vladimir G. Maz'ja, *Sobolev Spaces*, Springer, 1985, DOI `10.1007/978-3-662-09922-3`.
* Giovanni Leoni, *A First Course in Sobolev Spaces*, American Mathematical Society, 2017,
  DOI `10.1090/gsm/181`.
* Thomas Bartsch, Tobias Weth, and Michel Willem, "A Sobolev inequality with remainder term and
  critical equations on domains with topology for the polyharmonic operator", *Calculus of
  Variations and Partial Differential Equations*, 18(3), 253--268, 2003,
  DOI `10.1007/s00526-003-0198-9`.
* Jürgen Jost, Xianqing Li-Jost, Qiaoling Wang, and Changyu Xia, "Universal bounds for eigenvalues
  of the polyharmonic operators", *Transactions of the American Mathematical Society*, 363(4),
  1821--1854, 2010, DOI `10.1090/s0002-9947-2010-05147-5`.
-/

public section
noncomputable section

namespace PaperLib.PDE

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TauCeti.PDE
open TopologicalSpace UniformSpace
open scoped ContDiff Distributions ENNReal Gradient RealInnerProductSpace Topology

/-! ### 1. Signed Iterated Laplacian and Test-Function Operator -/

section NegIteratedLaplacian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
/-- Signed iterated Laplacian `(-Δ)^m u(x) = (-1)^m Δ^m u(x)` on `E`. -/
def negIteratedLaplacian (m : ℕ) (u : E → ℝ) (x : E) : ℝ := (-1 : ℝ) ^ m * iteratedLaplacian m u x

/-- Definitional expansion of `negIteratedLaplacian`. -/
theorem negIteratedLaplacian_def (m : ℕ) (u : E → ℝ) (x : E) :
    negIteratedLaplacian m u x = (-1 : ℝ) ^ m * iteratedLaplacian m u x := by
  rw [negIteratedLaplacian]

/-- The zeroth signed iterated Laplacian is evaluation at `x`. -/
@[simp, grind =] theorem negIteratedLaplacian_zero (u : E → ℝ) (x : E) :
    negIteratedLaplacian 0 u x = u x := by simp [negIteratedLaplacian]

/-- The first signed iterated Laplacian is `-Δ u x`. -/
@[simp, grind =] theorem negIteratedLaplacian_one (u : E → ℝ) (x : E) :
    negIteratedLaplacian 1 u x = -Δ u x := by simp [negIteratedLaplacian]

/-- Outside stepping law: `(-Δ)^{m+1} u = -Δ ((-Δ)^m u)`. -/
theorem negIteratedLaplacian_succ (m : ℕ) (u : E → ℝ) (x : E) :
    negIteratedLaplacian (m + 1) u x = -Δ (negIteratedLaplacian m u) x := by
  rw [negIteratedLaplacian_def, iteratedLaplacian_succ, pow_succ', neg_one_mul, neg_mul]
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h : (-1 : ℝ) ^ (k + k) = 1 := Even.neg_one_pow ⟨k, rfl⟩
    rw [show negIteratedLaplacian (k + k) u = iteratedLaplacian (k + k) u from
      funext fun y ↦ by simp [negIteratedLaplacian_def, h], h, one_mul]
  · have h : (-1 : ℝ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow (odd_two_mul_add_one k)
    rw [show negIteratedLaplacian (2 * k + 1) u = -iteratedLaplacian (2 * k + 1) u from funext
      fun y ↦ by simp [negIteratedLaplacian_def, h], laplacian_neg, Pi.neg_apply, h, neg_one_mul]

/-- Inside stepping law: `(-Δ)^{m+1} u = (-Δ)^m (-Δ u)`. -/
theorem negIteratedLaplacian_succ' (m : ℕ) (u : E → ℝ) (x : E) :
    negIteratedLaplacian (m + 1) u x = negIteratedLaplacian m (-Δ u) x := by
  rw [negIteratedLaplacian_def, negIteratedLaplacian_def, iteratedLaplacian_succ',
    iteratedLaplacian_neg, Pi.neg_apply, mul_neg, pow_succ', neg_one_mul, neg_mul]
variable {Ω : Opens E}
private lemma coe_iterate_laplacianCLM (m : ℕ) (φ : 𝓓(Ω, ℝ)) :
    (((LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ))^[m] φ : 𝓓(Ω, ℝ)) : E → ℝ) =
      iteratedLaplacian m (φ : E → ℝ) := by
  induction m with
  | zero => rfl
  | succ m ih => ext x; rw [Function.iterate_succ_apply', TestFunction.laplacianCLM_apply, ih,
      ← iteratedLaplacian_succ]

private lemma iterate_clm_add_smul {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (T : V →L[ℝ] V) (k : ℕ) : (∀ x y : V, T^[k] (x + y) = T^[k] x + T^[k] y) ∧
      (∀ (c : ℝ) (x : V), T^[k] (c • x) = c • T^[k] x) := by
  induction k with
  | zero => exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  | succ k ih => exact ⟨fun x y ↦ by simp only [Function.iterate_succ_apply', ih.1, map_add],
      fun c x ↦ by simp only [Function.iterate_succ_apply', ih.2, map_smul]⟩

/-- The `m`-fold signed iterated Laplacian `(-Δ)^m` acting on `𝓓(Ω, ℝ)`. -/
def negIteratedLaplacianTest (m : ℕ) : 𝓓(Ω, ℝ) →ₗ[ℝ] 𝓓(Ω, ℝ) where
  toFun φ := (-1 : ℝ) ^ m • ((LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ))^[m] φ)
  map_add' φ ψ := by rw [(iterate_clm_add_smul _ m).1, smul_add]
  map_smul' c φ := by rw [(iterate_clm_add_smul _ m).2, smul_comm, RingHom.id_apply]

/-- Pointwise evaluation of `negIteratedLaplacianTest m φ` equals `negIteratedLaplacian m ⇑φ`. -/
@[simp, grind =] theorem negIteratedLaplacianTest_apply (m : ℕ) (φ : 𝓓(Ω, ℝ)) (x : E) :
    negIteratedLaplacianTest m φ x = negIteratedLaplacian m (φ : E → ℝ) x := by
  change (-1 : ℝ) ^ m * ((LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ))^[m] φ) x = _
  rw [coe_iterate_laplacianCLM, negIteratedLaplacian_def]

/-- Coercion of `negIteratedLaplacianTest m φ` as a function `E → ℝ`. -/
theorem coe_negIteratedLaplacianTest (m : ℕ) (φ : 𝓓(Ω, ℝ)) :
    (negIteratedLaplacianTest m φ : E → ℝ) = negIteratedLaplacian m (φ : E → ℝ) :=
  funext (negIteratedLaplacianTest_apply m φ)

/-- Directional derivatives on `𝓓(Ω, ℝ)` commute with `negIteratedLaplacianTest m`. -/
theorem lineDerivCLM_negIteratedLaplacianTest (m : ℕ) (v : E) (φ : 𝓓(Ω, ℝ)) :
    TestFunction.lineDerivCLM ℝ v (negIteratedLaplacianTest m φ) =
      negIteratedLaplacianTest m (TestFunction.lineDerivCLM ℝ v φ) := by
  have hiter : ∀ k (ψ : 𝓓(Ω, ℝ)), TestFunction.lineDerivCLM ℝ v
      ((LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ))^[k] ψ) =
        (LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ))^[k] (TestFunction.lineDerivCLM ℝ v ψ) := fun k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro ψ; simp only [Function.iterate_succ_apply']; rw [←
        TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, TestFunction.lineDerivOp_laplacianCLM,
        TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, ih]
  rw [show negIteratedLaplacianTest m φ = (-1 : ℝ) ^ m •
    ((LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ))^[m] φ) from rfl, map_smul, hiter m φ]; rfl
end NegIteratedLaplacian

/-! ### 2. Polyharmonic Bilinear Forms on Test Functions `𝓓(Ω, ℝ)` -/

section NontrivialSupport
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma eq_zero_of_fderiv_eq_zero_test {Ω : Opens E} [Nontrivial E] (ψ : 𝓓(Ω, ℝ))
    (h : ∀ x : E, fderiv ℝ (ψ : E → ℝ) x = 0) : ψ = 0 := by
  obtain ⟨R, hR⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_ball (0 : E)
  obtain ⟨y, hy⟩ := exists_ne (0 : E); let x₀ : E := (max R 1 / ‖y‖) • y
  have hx₀ : x₀ ∉ tsupport (ψ : E → ℝ) := fun hmem ↦ by
    have hb := Metric.mem_ball.mp (hR hmem); rw [dist_zero_right, norm_smul,
      Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hy)] at hb
    linarith [le_max_left R 1]
  ext x; rw [is_const_of_fderiv_eq_zero (ψ.contDiff.differentiable (by simp)) h x x₀,
    image_eq_zero_of_notMem_tsupport hx₀, FunLike.coe_zero, Pi.zero_apply]
end NontrivialSupport

section PolyharmonicTestForm
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]
private lemma integrable_polyharmonicGradInner {Ω : Opens E} (k : ℕ) (φ ψ : 𝓓(Ω, ℝ)) :
    Integrable (polyharmonicGradInner k (φ : E → ℝ) (ψ : E → ℝ)) volume := by
  refine (continuousOn_univ.mp <| continuousOn_polyharmonicGradInner k isOpen_univ
    (φ.contDiff.contDiffOn.of_le (WithTop.coe_le_coe.2 le_top)) (ψ.contDiff.contDiffOn.of_le
      (WithTop.coe_le_coe.2 le_top))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact fun x hx ↦ ?_)
  by_contra hnot
  have hq : ∀ q, iteratedLaplacian q (φ : E → ℝ) =ᶠ[𝓝 x] 0 := fun q ↦ by
    simpa only [iteratedLaplacian_zero_fun] using
      iteratedLaplacian_congr_nhds q (notMem_tsupport_iff_eventuallyEq.mp hnot)
  apply hx; rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
  · rw [polyharmonicGradInner_two_mul, (hq q).self_of_nhds, Pi.zero_apply, zero_mul]
  · rw [polyharmonicGradInner_two_mul_add_one, show ∇ (iteratedLaplacian q (φ : E → ℝ)) x = 0 by
      rw [gradient, (hq q).fderiv_eq]; simp, inner_zero_left]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma polyharmonicGradInner_smul_left {Ω : Opens E} (k : ℕ) (c : ℝ) (φ ψ : 𝓓(Ω, ℝ))
    (x : E) : polyharmonicGradInner k (⇑(c • φ)) (ψ : E → ℝ) x =
      c * polyharmonicGradInner k (φ : E → ℝ) (ψ : E → ℝ) x := by
  have hsmul := iteratedLaplacian_smul_nhds c ((φ.contDiff.contDiffAt :
    ContDiffAt ℝ (⊤ : ℕ∞) (φ : E → ℝ) x).of_le (WithTop.coe_le_coe.2 le_top) :
    ContDiffAt ℝ (2 * (k / 2) : ℕ) _ x)
  rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
  · rw [show 2 * q / 2 = q by omega] at hsmul; rw [polyharmonicGradInner_two_mul,
      polyharmonicGradInner_two_mul, FunLike.coe_smul, hsmul.self_of_nhds, Pi.smul_apply,
      smul_eq_mul, mul_assoc]
  · rw [show (2 * q + 1) / 2 = q by omega] at hsmul
    have hg := _root_.TauCeti.gradient_const_smul (f := iteratedLaplacian q (φ : E → ℝ)) (x := x) c
    simp only [gradient, conj_trivial] at hg
    rw [polyharmonicGradInner_two_mul_add_one, polyharmonicGradInner_two_mul_add_one, show
      ∇ (iteratedLaplacian q (⇑(c • φ))) x = c • ∇ (iteratedLaplacian q (φ : E → ℝ)) x by
      rw [gradient, FunLike.coe_smul, hsmul.fderiv_eq, hg]; rfl, inner_smul_left, conj_trivial]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma polyharmonicGradInner_add_left_test {Ω : Opens E} (k : ℕ) (φ₁ φ₂ ψ : 𝓓(Ω, ℝ)) :
    (fun x ↦ polyharmonicGradInner k (⇑(φ₁ + φ₂)) (ψ : E → ℝ) x) = fun x ↦
      polyharmonicGradInner k (φ₁ : E → ℝ) (ψ : E → ℝ) x +
        polyharmonicGradInner k (φ₂ : E → ℝ) (ψ : E → ℝ) x := funext fun x ↦ by
  rw [FunLike.coe_add]; exact polyharmonicGradInner_add_left k
    (φ₁.contDiff.of_le (by simp)).contDiffAt (φ₂.contDiff.of_le (by simp)).contDiffAt

/-- Order-`k` polyharmonic bilinear form `B_k(φ, ψ) = ∫ ⟨∇^k φ, ∇^k ψ⟩ dx` on `𝓓(Ω, ℝ)`. -/
def polyharmonicTestForm (Ω : Opens E) (k : ℕ) : LinearMap.BilinForm ℝ 𝓓(Ω, ℝ) :=
  LinearMap.mk₂ ℝ (fun φ ψ ↦ ∫ x, polyharmonicGradInner k (φ : E → ℝ) (ψ : E → ℝ) x ∂volume)
    (fun φ₁ φ₂ ψ ↦ by
      rw [polyharmonicGradInner_add_left_test k φ₁ φ₂ ψ]; exact integral_add
        (integrable_polyharmonicGradInner k φ₁ ψ) (integrable_polyharmonicGradInner k φ₂ ψ))
    (fun c φ ψ ↦ by simp_rw [polyharmonicGradInner_smul_left k c φ ψ]; exact integral_const_mul c _)
    (fun φ ψ₁ ψ₂ ↦ by
      rw [show (fun x ↦ polyharmonicGradInner k (φ : E → ℝ) (⇑(ψ₁ + ψ₂)) x) = fun x ↦
        polyharmonicGradInner k (φ : E → ℝ) (ψ₁ : E → ℝ) x +
          polyharmonicGradInner k (φ : E → ℝ) (ψ₂ : E → ℝ) x from funext fun x ↦ by
        simp only [polyharmonicGradInner_comm k (φ : E → ℝ)]
        exact congrFun (polyharmonicGradInner_add_left_test k ψ₁ ψ₂ φ) x]
      exact integral_add (integrable_polyharmonicGradInner k φ ψ₁)
        (integrable_polyharmonicGradInner k φ ψ₂))
    (fun c φ ψ ↦ by
      rw [show (fun x ↦ polyharmonicGradInner k (φ : E → ℝ) (⇑(c • ψ)) x) = fun x ↦
        c * polyharmonicGradInner k (φ : E → ℝ) (ψ : E → ℝ) x from funext fun x ↦ by
        rw [polyharmonicGradInner_comm, polyharmonicGradInner_smul_left k c ψ φ,
          polyharmonicGradInner_comm]]; exact integral_const_mul c _)

/-- Definitional expansion of `polyharmonicTestForm`. -/
theorem polyharmonicTestForm_def (Ω : Opens E) (k : ℕ) (φ ψ : 𝓓(Ω, ℝ)) : polyharmonicTestForm Ω k
    φ ψ = ∫ x, polyharmonicGradInner k (φ : E → ℝ) (ψ : E → ℝ) x ∂volume := by
  rw [polyharmonicTestForm]; rfl

/-- Evaluation of `polyharmonicTestForm`. -/
@[simp, grind =] theorem polyharmonicTestForm_apply (Ω : Opens E) (k : ℕ) (φ ψ : 𝓓(Ω, ℝ)) :
    polyharmonicTestForm Ω k φ ψ =
      ∫ x, polyharmonicGradInner k (φ : E → ℝ) (ψ : E → ℝ) x ∂volume :=
  polyharmonicTestForm_def Ω k φ ψ

/-- Symmetry of `polyharmonicTestForm`. -/
theorem polyharmonicTestForm_comm (Ω : Opens E) (k : ℕ) (φ ψ : 𝓓(Ω, ℝ)) :
    polyharmonicTestForm Ω k φ ψ = polyharmonicTestForm Ω k ψ φ :=
  integral_congr_ae (Eventually.of_forall fun x ↦ polyharmonicGradInner_comm k _ _ x)

/-- Nonnegativity of the diagonal of `polyharmonicTestForm`. -/
theorem polyharmonicTestForm_self_nonneg (Ω : Opens E) (k : ℕ) (φ : 𝓓(Ω, ℝ)) :
    0 ≤ polyharmonicTestForm Ω k φ φ := integral_nonneg fun x ↦ by
  rw [polyharmonicGradInner_self]; exact polyharmonicGradSq_nonneg k (φ : E → ℝ) x

private lemma eq_zero_of_polyharmonicTestForm_zero {Ω : Opens E} (k : ℕ) (φ : 𝓓(Ω, ℝ))
    (h : polyharmonicTestForm Ω k φ φ = 0) : ∀ x : E, polyharmonicGradSq k (φ : E → ℝ) x = 0 := by
  have hint := (integrable_polyharmonicGradInner k φ φ).congr
    (Eventually.of_forall fun x ↦ polyharmonicGradInner_self k (φ : E → ℝ) x)
  have hcont : Continuous (polyharmonicGradSq k (φ : E → ℝ)) := continuousOn_univ.mp <|
    continuousOn_polyharmonicGradSq k isOpen_univ
      (φ.contDiff.contDiffOn.of_le (WithTop.coe_le_coe.2 le_top))
  exact congrFun ((hcont.ae_eq_iff_eq volume continuous_const).mp ((integral_eq_zero_iff_of_nonneg
    (fun x ↦ polyharmonicGradSq_nonneg k _ x) hint).mp <| by
      simpa only [polyharmonicTestForm_apply, ← polyharmonicGradInner_self] using h))

/-- The order-`0` polyharmonic form `B₀` is strictly positive definite on `𝓓(Ω, ℝ)`. -/
theorem polyharmonicTestForm_zero_isPosDefOn (Ω : Opens E) :
    (polyharmonicTestForm Ω 0).IsPosDefOn ⊤ := fun φ _ hφne ↦
  lt_of_le_of_ne (polyharmonicTestForm_self_nonneg Ω 0 φ) (Ne.symm fun h0 ↦ hφne <| by
    ext x; have hx := eq_zero_of_polyharmonicTestForm_zero 0 φ h0 x
    rw [show (0 : ℕ) = 2 * 0 from rfl, polyharmonicGradSq_two_mul, iteratedLaplacian_zero] at hx
    exact sq_eq_zero_iff.mp hx)

private lemma integral_laplacian_mul_test {Ω : Opens E} (α β : 𝓓(Ω, ℝ)) :
    ∫ x, Δ (α : E → ℝ) x * (β : E → ℝ) x ∂volume =
      ∫ x, (α : E → ℝ) x * Δ (β : E → ℝ) x ∂volume := by
  simpa only [smul_eq_mul] using (β.contDiff.contDiffOn.of_le (WithTop.coe_le_coe.2 le_top)
    ).integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) α

private lemma integral_iteratedLaplacian_mul_test {Ω : Opens E} (q : ℕ) (α β : 𝓓(Ω, ℝ)) :
    ∫ x, iteratedLaplacian q (α : E → ℝ) x * (β : E → ℝ) x ∂volume =
      ∫ x, (α : E → ℝ) x * iteratedLaplacian q (β : E → ℝ) x ∂volume := by
  induction q generalizing α β with
  | zero => simp
  | succ q ih =>
    let Δα := (LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ))^[q] α
    let Δβ := LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ) β
    rw [show (fun x ↦ iteratedLaplacian (q + 1) (α : E → ℝ) x * (β : E → ℝ) x) = fun x ↦
        Δ (Δα : E → ℝ) x * (β : E → ℝ) x by rw [coe_iterate_laplacianCLM, ← iteratedLaplacian_succ],
      integral_laplacian_mul_test Δα β, show (fun x ↦ (Δα : E → ℝ) x * Δ (β : E → ℝ) x) =
        fun x ↦ iteratedLaplacian q (α : E → ℝ) x * (Δβ : E → ℝ) x from funext fun x ↦ by
        rw [coe_iterate_laplacianCLM, TestFunction.laplacianCLM_apply], ih α Δβ]
    simp_rw [show (Δβ : E → ℝ) = Δ (β : E → ℝ) from funext (TestFunction.laplacianCLM_apply β),
      ← iteratedLaplacian_succ']

/-- **Integration by parts**: `B_k(φ, ψ) = ∫ φ(x) (-Δ)^k ψ(x) dx`. -/
theorem polyharmonicTestForm_eq_integral_mul_negIteratedLaplacian (Ω : Opens E) (k : ℕ)
    (φ ψ : 𝓓(Ω, ℝ)) : polyharmonicTestForm Ω k φ ψ =
      ∫ x, (φ : E → ℝ) x * negIteratedLaplacian k (ψ : E → ℝ) x ∂volume := by
  rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
  · rw [polyharmonicTestForm_apply]; simp_rw [polyharmonicGradInner_two_mul]
    have h := integral_iteratedLaplacian_mul_test q φ ((LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ))^[q] ψ)
    rw [coe_iterate_laplacianCLM] at h; rw [h]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
    rw [← iteratedLaplacian_add, show q + q = 2 * q by omega, negIteratedLaplacian_def,
      Even.neg_one_pow (even_two_mul q), one_mul]
  · let Δφ := (LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ))^[q] φ
    let Δψ := (LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ))^[q] ψ
    have hweak := (hasWeakFDerivOn_testFunction
      (μ := volume) Δψ).integral_laplacian_smul_eq_neg_integral_inner Δφ
    rw [show polyharmonicTestForm Ω (2 * q + 1) φ ψ =
        -∫ x, Δ (Δφ : E → ℝ) x * (Δψ : E → ℝ) x ∂volume by
      rw [polyharmonicTestForm_apply]; simp_rw [polyharmonicGradInner_two_mul_add_one,
        ← coe_iterate_laplacianCLM q φ, ← coe_iterate_laplacianCLM q ψ, smul_eq_mul] at hweak ⊢
      linarith, integral_laplacian_mul_test Δφ Δψ, ← integral_neg, show (fun x ↦ -((Δφ : E → ℝ) x
      * Δ (Δψ : E → ℝ) x)) = fun x ↦ iteratedLaplacian q (φ : E → ℝ) x *
        ((negIteratedLaplacianTest 1 Δψ : 𝓓(Ω, ℝ)) : E → ℝ) x from funext fun x ↦ by
      rw [← coe_iterate_laplacianCLM q φ, negIteratedLaplacianTest_apply, negIteratedLaplacian_one]
      ring, integral_iteratedLaplacian_mul_test q φ (negIteratedLaplacianTest 1 Δψ)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
    rw [coe_negIteratedLaplacianTest, show negIteratedLaplacian 1 (Δψ : E → ℝ) =
      -(Δ (iteratedLaplacian q (ψ : E → ℝ))) from funext fun y ↦ by
        rw [negIteratedLaplacian_one, coe_iterate_laplacianCLM, Pi.neg_apply],
      iteratedLaplacian_neg, Pi.neg_apply, ← iteratedLaplacian_succ, ← iteratedLaplacian_add,
      show q + (q + 1) = 2 * q + 1 by omega, negIteratedLaplacian_def,
      Odd.neg_one_pow (odd_two_mul_add_one q), neg_one_mul]

/-- For `1 ≤ Module.finrank ℝ E`, `polyharmonicTestForm Ω k` is positive definite on `𝓓(Ω, ℝ)`. -/
theorem polyharmonicTestForm_isPosDefOn (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens E) (k : ℕ) :
    (polyharmonicTestForm Ω k).IsPosDefOn ⊤ := by
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.lt_of_lt_of_le zero_lt_one hdim)
  have hgrad_zero : ∀ ψ : 𝓓(Ω, ℝ), (∀ x : E, ∇ (ψ : E → ℝ) x = 0) → ψ = 0 := fun ψ h ↦
    eq_zero_of_fderiv_eq_zero_test ψ fun x ↦ _root_.TauCeti.gradient_eq_zero_iff.mp (h x)
  have hdown : ∀ ψ : 𝓓(Ω, ℝ), (∀ x : E, Δ (ψ : E → ℝ) x = 0) → ψ = 0 := fun ψ hΔ ↦ by
    have h1 : polyharmonicTestForm Ω 1 ψ ψ = 0 := by
      rw [polyharmonicTestForm_eq_integral_mul_negIteratedLaplacian]
      exact integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ by
        simp [negIteratedLaplacian_one, hΔ x])
    exact hgrad_zero ψ fun x ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp <| by
      have hx := eq_zero_of_polyharmonicTestForm_zero 1 ψ h1 x
      rwa [show (1 : ℕ) = 2 * 0 + 1 from rfl, polyharmonicGradSq_two_mul_add_one,
        iteratedLaplacian_zero] at hx)
  have hiter_zero : ∀ (m : ℕ) (ψ : 𝓓(Ω, ℝ)),
      (∀ x : E, iteratedLaplacian m (ψ : E → ℝ) x = 0) → ψ = 0 := by
    intro m; induction m with
    | zero => intro ψ h; ext x; exact h x
    | succ m ih =>
      intro ψ h; have hm0 := hdown ((LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ))^[m] ψ) fun x ↦ by
        rw [coe_iterate_laplacianCLM, ← iteratedLaplacian_succ]; exact h x
      exact ih ψ fun x ↦ by
        rw [← coe_iterate_laplacianCLM m ψ, hm0, FunLike.coe_zero, Pi.zero_apply]
  intro φ _ hφne
  refine lt_of_le_of_ne (polyharmonicTestForm_self_nonneg Ω k φ) (Ne.symm fun h0 ↦ hφne ?_)
  have hpt := eq_zero_of_polyharmonicTestForm_zero k φ h0
  rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
  · exact hiter_zero q φ fun x ↦ sq_eq_zero_iff.mp <| by
      have hx := hpt x; rwa [polyharmonicGradSq_two_mul] at hx
  · have hq0 : (LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ))^[q] φ = 0 := hgrad_zero _ fun x ↦ by
      rw [coe_iterate_laplacianCLM]; have hx := hpt x; rw [polyharmonicGradSq_two_mul_add_one] at hx
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
    exact hiter_zero q φ fun x ↦ by
      rw [← coe_iterate_laplacianCLM q φ, hq0, FunLike.coe_zero, Pi.zero_apply]

/-- **Orthonormal-basis Bochner identity**: `∑ i, B_k(∂_{b_i} φ, ∂_{b_i} ψ) = B_{k+1}(φ, ψ)`. -/
theorem sum_polyharmonicTestForm_lineDerivCLM {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (Ω : Opens E) (k : ℕ) (φ ψ : 𝓓(Ω, ℝ)) :
    ∑ i : ι, polyharmonicTestForm Ω k (TestFunction.lineDerivCLM ℝ (b i) φ)
        (TestFunction.lineDerivCLM ℝ (b i) ψ) = polyharmonicTestForm Ω (k + 1) φ ψ := by
  let χ : 𝓓(Ω, ℝ) := negIteratedLaplacianTest k ψ
  have hint : ∀ i : ι, Integrable (fun x ↦
      (φ : E → ℝ) x * fderiv ℝ (fun y ↦ fderiv ℝ (χ : E → ℝ) y (b i)) x (b i)) volume :=
    fun i ↦ (φ.continuous.mul ((((χ.contDiff.fderiv_right (m := 1) (by simp)).clm_apply
      contDiff_const).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      ).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right
  have hibp : ∀ i : ι, polyharmonicTestForm Ω k (TestFunction.lineDerivCLM ℝ (b i) φ)
      (TestFunction.lineDerivCLM ℝ (b i) ψ) =
        -∫ x, (φ : E → ℝ) x * fderiv ℝ (fun y ↦ fderiv ℝ (χ : E → ℝ) y (b i)) x (b i) ∂volume := by
    intro i; rw [polyharmonicTestForm_eq_integral_mul_negIteratedLaplacian]
    let η : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ (b i) χ
    have hη_eq : (η : E → ℝ) = fun x ↦ fderiv ℝ (χ : E → ℝ) x (b i) := funext fun x ↦ by
      dsimp only [η]; rw [TestFunction.lineDerivCLM_apply_of_le le_top]
      exact (χ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
    have hweak : HasWeakLineDerivOn volume Ω (η : E → ℝ)
        (fun x ↦ fderiv ℝ (η : E → ℝ) x (b i)) (b i) := by
      refine ((hasWeakFDerivOn_testFunction (μ := volume) η).hasWeakLineDerivOn (b i)
        ).congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
      change innerSL ℝ (∇ (η : E → ℝ) x) (b i) = fderiv ℝ (η : E → ℝ) x (b i)
      rw [innerSL_apply_apply, inner_gradient_left]
    have hstep := hweak.integral_lineDeriv_smul_eq_neg_integral_smul φ
    simp only [smul_eq_mul, hη_eq] at hstep; rw [← hstep]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
    rw [TestFunction.coe_lineDerivCLM, ← negIteratedLaplacianTest_apply,
      ← lineDerivCLM_negIteratedLaplacianTest k (b i) ψ]
    exact congrArg (lineDeriv ℝ (φ : E → ℝ) x (b i) * ·) (congrFun hη_eq x)
  simp_rw [hibp, Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ ↦ hint i]
  rw [← integral_neg, polyharmonicTestForm_eq_integral_mul_negIteratedLaplacian]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
  rw [← Finset.mul_sum, ← _root_.TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      ((χ.contDiff.fderiv_right (by simp)).differentiable one_ne_zero x), neg_mul_eq_mul_neg,
    coe_negIteratedLaplacianTest, ← negIteratedLaplacian_succ]

private lemma norm_sq_memLp_eq_integral {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {g : E → G} (hg : MemLp g 2 (volume : Measure E)) :
    ‖hg.toLp g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂volume := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]; exact integral_congr_ae (hg.coeFn_toLp.mono
    fun x hx ↦ by dsimp only; rw [hx, real_inner_self_eq_norm_sq])

private lemma sq_integral_inner_le_of_memLp {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] {f g : E → G} (hf : MemLp f 2 (volume : Measure E))
    (hg : MemLp g 2 (volume : Measure E)) :
    (∫ x, ⟪f x, g x⟫_ℝ ∂volume) ^ 2 ≤ (∫ x, ‖f x‖ ^ 2 ∂volume) * ∫ x, ‖g x‖ ^ 2 ∂volume := by
  have hfg : ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x, ⟪f x, g x⟫_ℝ ∂volume := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy; rw [hx, hy]
  have hsq : |∫ x, ⟪f x, g x⟫_ℝ ∂volume| ^ 2 ≤ (‖hf.toLp f‖ * ‖hg.toLp g‖) ^ 2 := pow_le_pow_left₀
    (abs_nonneg _) (hfg ▸ abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)) 2
  rwa [sq_abs, mul_pow, norm_sq_memLp_eq_integral hf, norm_sq_memLp_eq_integral hg] at hsq

/-- **Cauchy--Schwarz interpolation**:
for `1 ≤ r`, `B_r(φ, φ)^2 ≤ B_{r-1}(φ, φ) * B_{r+1}(φ, φ)`. -/
theorem polyharmonicTestForm_sq_le {Ω : Opens E} {r : ℕ} (hr : 1 ≤ r) (φ : 𝓓(Ω, ℝ)) :
    polyharmonicTestForm Ω r φ φ ^ 2 ≤
      polyharmonicTestForm Ω (r - 1) φ φ * polyharmonicTestForm Ω (r + 1) φ φ := by
  rcases Nat.even_or_odd' r with ⟨m, rfl | rfl⟩
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [show 2 * (q + 1) - 1 = 2 * q + 1 by omega]; simp only [polyharmonicTestForm_apply,
      polyharmonicGradInner_self, polyharmonicGradSq_two_mul, polyharmonicGradSq_two_mul_add_one]
    let α := (LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ))^[q] φ
    let β := (LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ))^[q + 1] φ
    have hweak := (hasWeakFDerivOn_testFunction
      (μ := volume) β).integral_laplacian_smul_eq_neg_integral_inner α
    rw [show Δ (α : E → ℝ) = (β : E → ℝ) by
      rw [coe_iterate_laplacianCLM, coe_iterate_laplacianCLM, iteratedLaplacian_succ]] at hweak
    rw [show ∫ x, iteratedLaplacian (q + 1) (φ : E → ℝ) x ^ 2 ∂volume =
      (-∫ x, ⟪∇ (α : E → ℝ) x, ∇ (β : E → ℝ) x⟫_ℝ ∂volume) by
      rw [← coe_iterate_laplacianCLM (q + 1) φ]; simpa only [sq, smul_eq_mul] using hweak,
      neg_sq, ← coe_iterate_laplacianCLM q φ, ← coe_iterate_laplacianCLM (q + 1) φ]
    exact sq_integral_inner_le_of_memLp ((contDiff_gradient_testFunction
      α).continuous.memLp_of_hasCompactSupport α.hasCompactSupport.gradient)
      ((contDiff_gradient_testFunction β).continuous.memLp_of_hasCompactSupport
        β.hasCompactSupport.gradient)
  · rw [show 2 * m + 1 - 1 = 2 * m by omega, show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
    simp only [polyharmonicTestForm_apply, polyharmonicGradInner_self,
      polyharmonicGradSq_two_mul_add_one, polyharmonicGradSq_two_mul]
    let α := (LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ))^[m] φ
    let β := (LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ))^[m + 1] φ
    have hweak := (hasWeakFDerivOn_testFunction
      (μ := volume) α).integral_laplacian_smul_eq_neg_integral_inner α
    have hα : (α : E → ℝ) = iteratedLaplacian m (φ : E → ℝ) := coe_iterate_laplacianCLM m φ
    rw [hα, ← iteratedLaplacian_succ] at hweak
    rw [show ∫ x, ‖∇ (iteratedLaplacian m (φ : E → ℝ)) x‖ ^ 2 ∂volume = -∫ x, iteratedLaplacian
        (m + 1) (φ : E → ℝ) x * iteratedLaplacian m (φ : E → ℝ) x ∂volume by
      simp_rw [← real_inner_self_eq_norm_sq, smul_eq_mul] at hweak ⊢; linarith,
      neg_sq, ← hα, ← coe_iterate_laplacianCLM (m + 1) φ]
    simpa only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs] using
      sq_integral_inner_le_of_memLp (α.continuous.memLp_of_hasCompactSupport α.hasCompactSupport)
        (β.continuous.memLp_of_hasCompactSupport β.hasCompactSupport)
end PolyharmonicTestForm

/-! ### 3. Pre-Completion and Hilbert Completion `PolySobolevH0 Ω p` -/

section PrePolySobolevBase
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Pre-completion inner product space for `H^p_0(Ω)`, carrying `𝓓(Ω, ℝ)`. -/
def PrePolySobolev (Ω : Opens E) (_p : ℕ) : Type _ := 𝓓(Ω, ℝ)

/-- Pointwise addition group structure on `PrePolySobolev Ω p` inherited from `𝓓(Ω, ℝ)`. -/
instance (Ω : Opens E) (p : ℕ) : AddCommGroup (PrePolySobolev Ω p) :=
  inferInstanceAs (AddCommGroup 𝓓(Ω, ℝ))

/-- Real scalar multiplication on `PrePolySobolev Ω p` inherited from `𝓓(Ω, ℝ)`. -/
instance (Ω : Opens E) (p : ℕ) : Module ℝ (PrePolySobolev Ω p) :=
  inferInstanceAs (Module ℝ 𝓓(Ω, ℝ))
namespace PrePolySobolev
variable {Ω : Opens E}
/-- Identification of `𝓓(Ω, ℝ)` with `PrePolySobolev Ω p`. -/
def toPre (p : ℕ) : 𝓓(Ω, ℝ) ≃ₗ[ℝ] PrePolySobolev Ω p := LinearEquiv.refl ℝ _

/-- Identification of `PrePolySobolev Ω p` with `𝓓(Ω, ℝ)`. -/
def ofPre (p : ℕ) : PrePolySobolev Ω p ≃ₗ[ℝ] 𝓓(Ω, ℝ) := (toPre p).symm

@[simp] lemma toPre_ofPre (p : ℕ) (u : PrePolySobolev Ω p) : toPre p (ofPre p u) = u := by
  exact (toPre p).apply_symm_apply u

@[simp] lemma ofPre_toPre (p : ℕ) (φ : 𝓓(Ω, ℝ)) : ofPre p (toPre p φ) = φ := by
  exact (toPre p).symm_apply_apply φ
end PrePolySobolev
end PrePolySobolevBase

section PolySobolevSpace
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]
namespace PrePolySobolev
variable {Ω : Opens E} {p : ℕ}
/-- The `H^p` pre-inner product `∑_{r=0}^p B_r(φ, ψ)` on `PrePolySobolev Ω p`. -/
abbrev preInner : PreInnerProductSpace.Core ℝ (PrePolySobolev Ω p) where
  inner u v := ∑ r ∈ Finset.range (p + 1), polyharmonicTestForm Ω r (ofPre p u) (ofPre p v)
  conj_inner_symm u v := by
    simp only [conj_trivial]; exact Finset.sum_congr rfl fun r _ ↦ polyharmonicTestForm_comm Ω r _ _
  re_inner_nonneg u := by simp only [RCLike.re_to_real]; exact Finset.sum_nonneg fun r _ ↦
    polyharmonicTestForm_self_nonneg Ω r _
  add_left u v w := by simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib]
  smul_left u v c := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, conj_trivial, Finset.mul_sum]

/-- Seminormed additive group structure on `PrePolySobolev Ω p` induced by `preInner`. -/
instance : SeminormedAddCommGroup (PrePolySobolev Ω p) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := preInner)

/-- Real inner product space structure on `PrePolySobolev Ω p` induced by `preInner`. -/
instance : InnerProductSpace ℝ (PrePolySobolev Ω p) := InnerProductSpace.ofCore preInner

/-- Evaluation of the inner product on `PrePolySobolev Ω p`. -/
theorem inner_toPre (φ ψ : 𝓓(Ω, ℝ)) :
    ⟪toPre p φ, toPre p ψ⟫_ℝ = ∑ r ∈ Finset.range (p + 1), polyharmonicTestForm Ω r φ ψ := by
  change ∑ r ∈ Finset.range (p + 1), polyharmonicTestForm Ω r (ofPre p (toPre p φ))
    (ofPre p (toPre p ψ)) = _
  simp only [ofPre_toPre]

private lemma norm_toPre_sq (φ : 𝓓(Ω, ℝ)) :
    ‖toPre p φ‖ ^ 2 = ∑ r ∈ Finset.range (p + 1), polyharmonicTestForm Ω r φ φ := by
  rw [← real_inner_self_eq_norm_sq, inner_toPre]
end PrePolySobolev
/-- Polyharmonic Sobolev space `H^p_0(Ω)` as the Hilbert completion of `PrePolySobolev Ω p`. -/
abbrev PolySobolevH0 (Ω : Opens E) (p : ℕ) :=
  UniformSpace.Completion (PrePolySobolev Ω p)
namespace PolySobolevH0
variable {Ω : Opens E}
/-- Canonical dense linear inclusion `𝓓(Ω, ℝ) →ₗ[ℝ] H^p_0(Ω)`. -/
def ofTestFunctionₗ (p : ℕ) : 𝓓(Ω, ℝ) →ₗ[ℝ] PolySobolevH0 Ω p :=
  UniformSpace.Completion.toComplL.toLinearMap ∘ₗ (PrePolySobolev.toPre p).toLinearMap

/-- Evaluation of `ofTestFunctionₗ p` as a coercion into `UniformSpace.Completion`. -/
theorem ofTestFunctionₗ_apply (p : ℕ) (φ : 𝓓(Ω, ℝ)) :
    ofTestFunctionₗ p φ = (PrePolySobolev.toPre p φ : PolySobolevH0 Ω p) := by
  rw [ofTestFunctionₗ]; rfl

/-- Inner product of two test functions embedded in `H^p_0(Ω)`. -/
@[simp] theorem inner_ofTestFunctionₗ (p : ℕ) (φ ψ : 𝓓(Ω, ℝ)) : ⟪ofTestFunctionₗ p φ,
    ofTestFunctionₗ p ψ⟫_ℝ = ∑ r ∈ Finset.range (p + 1), polyharmonicTestForm Ω r φ ψ := by
  rw [ofTestFunctionₗ_apply, ofTestFunctionₗ_apply, UniformSpace.Completion.inner_coe,
    PrePolySobolev.inner_toPre]

/-- Squared `H^p_0(Ω)` norm of an embedded test function. -/
theorem norm_ofTestFunctionₗ_sq (p : ℕ) (φ : 𝓓(Ω, ℝ)) :
    ‖ofTestFunctionₗ p φ‖ ^ 2 = ∑ r ∈ Finset.range (p + 1), polyharmonicTestForm Ω r φ φ := by
  rw [← real_inner_self_eq_norm_sq, inner_ofTestFunctionₗ]

/-- Test functions have dense range in `H^p_0(Ω)`. -/
theorem denseRange_ofTestFunctionₗ (Ω : Opens E) (p : ℕ) :
    DenseRange (ofTestFunctionₗ (Ω := Ω) p) := UniformSpace.Completion.denseRange_coe.comp
  (PrePolySobolev.toPre p).surjective.denseRange (UniformSpace.Completion.continuous_coe _)

/-- Induction principle on `H^p_0(Ω)`. -/
@[elab_as_elim] theorem induction_on {p : ℕ} {P : PolySobolevH0 Ω p → Prop} (w : PolySobolevH0 Ω p)
    (hp : IsClosed {w | P w}) (h : ∀ φ : 𝓓(Ω, ℝ), P (ofTestFunctionₗ p φ)) : P w :=
  (denseRange_ofTestFunctionₗ Ω p).induction_on w hp h

/-- Canonical inclusion `𝓓(Ω, ℝ) →ₗ[ℝ] H^p_0(Ω)` is injective. -/
theorem ofTestFunctionₗ_injective (p : ℕ) : Function.Injective (ofTestFunctionₗ (Ω := Ω) p) := by
  rw [injective_iff_map_eq_zero]; intro φ hφ
  have hnorm : ‖ofTestFunctionₗ p φ‖ ^ 2 = 0 := by rw [hφ, norm_zero, sq, mul_zero]
  rw [norm_ofTestFunctionₗ_sq] at hnorm
  by_contra hne; exact (polyharmonicTestForm_zero_isPosDefOn Ω φ trivial hne).ne' (by
    linarith [Finset.single_le_sum (fun r _ ↦ polyharmonicTestForm_self_nonneg Ω r φ)
      (Finset.mem_range.mpr (Nat.zero_lt_succ p)), polyharmonicTestForm_self_nonneg Ω 0 φ])

/-! ### 4. Forgetful Embeddings and Canonical `L²(Ω)` and `W^{1,2}_0(Ω)` Maps -/

/-- Continuous forgetful embedding `π_{r, p} : H^p_0(Ω) →L[ℝ] H^r_0(Ω)` for `r ≤ p`. -/
def toLowerLeL {r p : ℕ} (h : r ≤ p) : PolySobolevH0 Ω p →L[ℝ] PolySobolevH0 Ω r :=
  (LinearMap.mkContinuous ((ofTestFunctionₗ r).comp (PrePolySobolev.ofPre p).toLinearMap) 1
    fun u ↦ by
      obtain ⟨φ, rfl⟩ := (PrePolySobolev.toPre p).surjective u
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, PrePolySobolev.ofPre_toPre, norm_ofTestFunctionₗ_sq,
        PrePolySobolev.norm_toPre_sq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h))
        fun k _ _ ↦ polyharmonicTestForm_self_nonneg Ω k φ).fromCompletion

/-- Continuous one-step forgetful embedding `H^{r+1}_0(Ω) →L[ℝ] H^r_0(Ω)`. -/
def toLowerL (r : ℕ) : PolySobolevH0 Ω (r + 1) →L[ℝ] PolySobolevH0 Ω r := toLowerLeL (Nat.le_succ r)

/-- Evaluation of `toLowerLeL` on embedded test functions. -/
@[simp] theorem toLowerLeL_ofTestFunctionₗ {r p : ℕ} (h : r ≤ p) (φ : 𝓓(Ω, ℝ)) :
    toLowerLeL h (ofTestFunctionₗ p φ) = ofTestFunctionₗ r φ := by
  rw [toLowerLeL, ofTestFunctionₗ_apply, ContinuousLinearMap.fromCompletion_apply_coe]; rfl

/-- Evaluation of `toLowerL` on embedded test functions. -/
@[simp] theorem toLowerL_ofTestFunctionₗ (r : ℕ) (φ : 𝓓(Ω, ℝ)) :
    toLowerL r (ofTestFunctionₗ (r + 1) φ) = ofTestFunctionₗ r φ :=
  toLowerLeL_ofTestFunctionₗ (Nat.le_succ r) φ

/-- Contractivity of `toLowerLeL`: `‖π_{r, p} w‖ ≤ ‖w‖`. -/
theorem norm_toLowerLeL_le {r p : ℕ} (h : r ≤ p) (w : PolySobolevH0 Ω p) :
    ‖toLowerLeL h w‖ ≤ ‖w‖ := by
  refine w.induction_on (isClosed_le (by fun_prop) (by fun_prop)) fun φ ↦ ?_
  rw [toLowerLeL_ofTestFunctionₗ, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_ofTestFunctionₗ_sq, norm_ofTestFunctionₗ_sq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h))
    fun k _ _ ↦ polyharmonicTestForm_self_nonneg Ω k φ

/-- Contractivity of `toLowerL`: `‖toLowerL r w‖ ≤ ‖w‖`. -/
theorem norm_toLowerL_le (r : ℕ) (w : PolySobolevH0 Ω (r + 1)) : ‖toLowerL r w‖ ≤ ‖w‖ :=
  norm_toLowerLeL_le (Nat.le_succ r) w

/-- Reflexivity of `toLowerLeL`: `toLowerLeL (le_refl p) = id`. -/
@[simp] theorem toLowerLeL_refl (p : ℕ) :
    toLowerLeL (Ω := Ω) (le_refl p) = ContinuousLinearMap.id ℝ (PolySobolevH0 Ω p) := by
  ext w; refine w.induction_on (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ by simp

/-- Transitivity of `toLowerLeL`: `toLowerLeL h₁ (toLowerLeL h₂ w) = toLowerLeL (h₁.trans h₂) w`. -/
theorem toLowerLeL_trans {r q p : ℕ} (h₁ : r ≤ q) (h₂ : q ≤ p) (w : PolySobolevH0 Ω p) :
    toLowerLeL h₁ (toLowerLeL h₂ w) = toLowerLeL (h₁.trans h₂) w :=
  w.induction_on (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ by simp

private lemma integral_testFunctionLp_two_mul (φ ψ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set E), ⟪testFunctionLp (mu := volume) (Omega := Ω) 2 φ x,
        testFunctionLp (mu := volume) (Omega := Ω) 2 ψ x⟫_ℝ ∂volume =
      ∫ x, (φ : E → ℝ) x * (ψ : E → ℝ) x ∂volume := by
  refine (integral_congr_ae ?_).trans (setIntegral_eq_integral_of_forall_compl_eq_zero
    fun x hx ↦ by simp [φ.zero_on_compl hx])
  filter_upwards [testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ,
    testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 ψ] with x hx hy
  rw [hx, hy, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma integral_sq_test (φ : 𝓓(Ω, ℝ)) :
    ∫ x, (φ : E → ℝ) x ^ 2 ∂volume = polyharmonicTestForm Ω 0 φ φ := by
  rw [polyharmonicTestForm_apply]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [polyharmonicGradInner_self, show (0 : ℕ) = 2 * 0 from rfl,
      polyharmonicGradSq_two_mul, iteratedLaplacian_zero])

private lemma integral_norm_grad_sq_test (φ : 𝓓(Ω, ℝ)) :
    ∫ x, ‖∇ (φ : E → ℝ) x‖ ^ 2 ∂volume = polyharmonicTestForm Ω 1 φ φ := by
  rw [polyharmonicTestForm_apply]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [polyharmonicGradInner_self, show (1 : ℕ) = 2 * 0 + 1 from rfl,
      polyharmonicGradSq_two_mul_add_one, iteratedLaplacian_zero])

private lemma inner_testFunctionLp_two (φ ψ : 𝓓(Ω, ℝ)) :
    ⟪testFunctionLp (mu := volume) (Omega := Ω) 2 φ,
      testFunctionLp (mu := volume) (Omega := Ω) 2 ψ⟫_ℝ = polyharmonicTestForm Ω 0 φ ψ := by
  rw [L2.inner_def, polyharmonicTestForm_apply, integral_testFunctionLp_two_mul]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    rw [show (0 : ℕ) = 2 * 0 from rfl, polyharmonicGradInner_two_mul, iteratedLaplacian_zero,
      iteratedLaplacian_zero])

/-- Continuous value embedding `j_p : H^p_0(Ω) →L[ℝ] L²(Ω)`. -/
def toLpL {p : ℕ} : PolySobolevH0 Ω p →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E)) :=
  (LinearMap.mkContinuous
    ((testFunctionLpₗ (volume : Measure E) Ω 2).comp (PrePolySobolev.ofPre p).toLinearMap) 1
    fun u ↦ by
      obtain ⟨φ, rfl⟩ := (PrePolySobolev.toPre p).surjective u
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, PrePolySobolev.ofPre_toPre, testFunctionLpₗ_apply,
        ← real_inner_self_eq_norm_sq, inner_testFunctionLp_two, PrePolySobolev.norm_toPre_sq]
      exact Finset.single_le_sum (fun r _ ↦ polyharmonicTestForm_self_nonneg Ω r φ)
        (Finset.mem_range.mpr (Nat.zero_lt_succ p))).fromCompletion

private lemma toLpL_ofTestFunctionₗ_eq (p : ℕ) (φ : 𝓓(Ω, ℝ)) :
    toLpL (ofTestFunctionₗ p φ) = testFunctionLp (mu := volume) (Omega := Ω) 2 φ := by
  simp only [toLpL, ofTestFunctionₗ_apply, ContinuousLinearMap.fromCompletion_apply_coe,
    LinearMap.mkContinuous_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    PrePolySobolev.ofPre_toPre, testFunctionLpₗ_apply]

/-- Contractivity of `toLpL`: `‖j_p w‖ ≤ ‖w‖`. -/
theorem norm_toLpL_le {p : ℕ} (w : PolySobolevH0 Ω p) : ‖toLpL w‖ ≤ ‖w‖ := by
  refine w.induction_on (isClosed_le (by fun_prop) (by fun_prop)) fun φ ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, toLpL_ofTestFunctionₗ_eq, inner_testFunctionLp_two,
    inner_ofTestFunctionₗ]
  exact Finset.single_le_sum (fun r _ ↦ polyharmonicTestForm_self_nonneg Ω r φ)
    (Finset.mem_range.mpr (Nat.zero_lt_succ p))

/-- On `φ : 𝓓(Ω, ℝ)`, `toLpL (ofTestFunctionₗ p φ)` agrees a.e. on `Ω` with `φ`. -/
theorem toLpL_ofTestFunctionₗ_ae_eq (p : ℕ) (φ : 𝓓(Ω, ℝ)) :
    toLpL (ofTestFunctionₗ p φ) =ᵐ[volume.restrict (Ω : Set E)] (φ : E → ℝ) := by
  rw [toLpL_ofTestFunctionₗ_eq]; exact testFunctionLp_apply_ae 2 φ

/-- The `L²` inner product of two test functions via `toLpL` equals `B₀(φ, ψ)`. -/
@[simp] theorem inner_toLpL_ofTestFunctionₗ (p : ℕ) (φ ψ : 𝓓(Ω, ℝ)) :
    ⟪toLpL (ofTestFunctionₗ p φ), toLpL (ofTestFunctionₗ p ψ)⟫_ℝ =
      polyharmonicTestForm Ω 0 φ ψ := by
  rw [toLpL_ofTestFunctionₗ_eq, toLpL_ofTestFunctionₗ_eq, inner_testFunctionLp_two]

/-- Compatibility of `toLpL` with forgetful maps `toLowerLeL`: `j_r (π_{r, p} w) = j_p w`. -/
@[simp] theorem toLpL_toLowerLeL {r p : ℕ} (h : r ≤ p) (w : PolySobolevH0 Ω p) :
    toLpL (toLowerLeL h w) = toLpL w := w.induction_on (isClosed_eq (by fun_prop) (by fun_prop))
  fun φ ↦ by rw [toLowerLeL_ofTestFunctionₗ, toLpL_ofTestFunctionₗ_eq, toLpL_ofTestFunctionₗ_eq]

private lemma exists_inner_ofTestFunctionₗ_right (p : ℕ) (φ : 𝓓(Ω, ℝ)) :
    ∃ ψLp : Lp ℝ 2 (volume.restrict (Ω : Set E)), ∀ w : PolySobolevH0 Ω p,
      ⟪w, ofTestFunctionₗ p φ⟫_ℝ = ⟪toLpL w, ψLp⟫_ℝ := by
  let ψ : 𝓓(Ω, ℝ) := ∑ r ∈ Finset.range (p + 1), negIteratedLaplacianTest r φ
  refine ⟨testFunctionLp (mu := volume) (Omega := Ω) 2 ψ, fun w ↦
    w.induction_on (isClosed_eq (by fun_prop) (by fun_prop)) fun η ↦ ?_⟩
  rw [inner_ofTestFunctionₗ, toLpL_ofTestFunctionₗ_eq, L2.inner_def,
    integral_testFunctionLp_two_mul]
  simp_rw [polyharmonicTestForm_eq_integral_mul_negIteratedLaplacian]
  rw [← integral_finsetSum _ fun r _ ↦ by
    rw [← coe_negIteratedLaplacianTest]; exact (η.continuous.mul
      (negIteratedLaplacianTest r φ).continuous).integrable_of_hasCompactSupport
        η.hasCompactSupport.mul_right]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
  rw [← Finset.mul_sum, show (ψ : E → ℝ) x = ∑ r ∈ Finset.range (p + 1),
    negIteratedLaplacian r (φ : E → ℝ) x by dsimp only [ψ]; simp [sum_apply]]

/-- **Injectivity of `toLpL`**: `j_p : H^p_0(Ω) →L[ℝ] L²(Ω)` is injective. -/
theorem toLpL_injective {p : ℕ} : Function.Injective (toLpL (Ω := Ω) (p := p)) := by
  refine (injective_iff_map_eq_zero toLpL).2 fun w hw ↦ ?_
  refine (denseRange_ofTestFunctionₗ Ω p).eq_zero_of_inner_left ℝ fun φ ↦ ?_
  obtain ⟨ψLp, hψ⟩ := exists_inner_ofTestFunctionₗ_right p φ; rw [hψ w, hw, inner_zero_left]

/-- **Injectivity of `toLowerLeL`**: `π_{r, p} : H^p_0(Ω) →L[ℝ] H^r_0(Ω)` is injective. -/
theorem toLowerLeL_injective {r p : ℕ} (h : r ≤ p) :
    Function.Injective (toLowerLeL (Ω := Ω) h) := fun _ _ huv ↦
  toLpL_injective (by rw [← toLpL_toLowerLeL h, huv, toLpL_toLowerLeL h])

/-- **Injectivity of `toLowerL`**: `H^{r+1}_0(Ω) →L[ℝ] H^r_0(Ω)` is injective. -/
theorem toLowerL_injective (r : ℕ) : Function.Injective (toLowerL (Ω := Ω) r) :=
  toLowerLeL_injective (Nat.le_succ r)

section W1p0Equiv
attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace
private lemma norm_w1p_ofTestFunctionₗ_sq (φ : 𝓓(Ω, ℝ)) :
    ‖W1p.ofTestFunctionₗ (volume : Measure E) Ω 2 φ‖ ^ 2 =
      polyharmonicTestForm Ω 0 φ φ + polyharmonicTestForm Ω 1 φ φ := by
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    ← W1p.integral_value_sq_eq_norm_value_sq _,
    ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq _,
    show ∫ x in (Ω : Set E), W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ) x ^ 2 ∂volume =
      polyharmonicTestForm Ω 0 φ φ from by
      have hset : ∫ x in (Ω : Set E), W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ) x ^ 2 ∂volume =
          ∫ x in (Ω : Set E), (φ : E → ℝ) x ^ 2 ∂volume := integral_congr_ae <|
        (W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ).mono fun x hx ↦ by
          dsimp only; rw [hx]
      rw [hset, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [φ.zero_on_compl hx], integral_sq_test],
    show ∫ x in (Ω : Set E), ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ) x‖ ^ 2 ∂volume =
      polyharmonicTestForm Ω 1 φ φ from by
      have hset : ∫ x in (Ω : Set E), ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ) x‖ ^ 2
          ∂volume = ∫ x in (Ω : Set E), ‖∇ (φ : E → ℝ) x‖ ^ 2 ∂volume := by
        rw [W1p.gradient_ofTestFunctionₗ]; exact integral_congr_ae <|
          (gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ).mono fun x hx ↦ by
            dsimp only; rw [hx]
      rw [hset, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [_root_.TauCeti.gradient_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)],
        integral_norm_grad_sq_test]]

private def toW1pOneCLM : PolySobolevH0 Ω 1 →L[ℝ] W1p (volume : Measure E) Ω 2 :=
  (LinearMap.mkContinuous ((W1p.ofTestFunctionₗ (volume : Measure E) Ω 2).comp
    (PrePolySobolev.ofPre 1).toLinearMap) 1 fun u ↦ by
      obtain ⟨φ, rfl⟩ := (PrePolySobolev.toPre 1).surjective u
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, PrePolySobolev.ofPre_toPre, PrePolySobolev.norm_toPre_sq,
        Finset.sum_range_succ, Finset.sum_range_one]
      exact (norm_w1p_ofTestFunctionₗ_sq φ).le).fromCompletion

private lemma toW1pOneCLM_ofTestFunctionₗ (φ : 𝓓(Ω, ℝ)) :
    toW1pOneCLM (ofTestFunctionₗ 1 φ) = W1p.ofTestFunctionₗ (volume : Measure E) Ω 2 φ := by
  simp only [toW1pOneCLM, ofTestFunctionₗ_apply, ContinuousLinearMap.fromCompletion_apply_coe,
    LinearMap.mkContinuous_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    PrePolySobolev.ofPre_toPre]

/-- **Isometric isomorphism `H^1_0(Ω) ≃ₗᵢ[ℝ] W^{1,2}_0(Ω)`**. -/
def equivW1p0 : PolySobolevH0 Ω 1 ≃ₗᵢ[ℝ] W1p0 (volume : Measure E) Ω 2 :=
  let toW1p0One : PolySobolevH0 Ω 1 →L[ℝ] W1p0 (volume : Measure E) Ω 2 :=
    (toW1pOneCLM (Ω := Ω)).codRestrict (w1p0Submodule (volume : Measure E) Ω 2).toSubmodule
      fun w ↦ w.induction_on ((w1p0Submodule (volume : Measure E) Ω 2).isClosed.preimage
        (toW1pOneCLM (Ω := Ω)).continuous) fun φ ↦ by
        rw [toW1pOneCLM_ofTestFunctionₗ]; exact W1p.ofTestFunctionₗ_mem_w1p0Submodule φ
  have hto0 (φ : 𝓓(Ω, ℝ)) : toW1p0One (ofTestFunctionₗ 1 φ) = ⟨W1p.ofTestFunctionₗ (volume :
      Measure E) Ω 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ := by
    apply Subtype.ext; exact toW1pOneCLM_ofTestFunctionₗ φ
  have hnorm (w : PolySobolevH0 Ω 1) : ‖toW1p0One w‖ = ‖w‖ :=
    w.induction_on (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ by
      rw [hto0 φ, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_ofTestFunctionₗ_sq,
        Finset.sum_range_succ, Finset.sum_range_one]; exact norm_w1p_ofTestFunctionₗ_sq φ
  let f : PolySobolevH0 Ω 1 →ₗᵢ[ℝ] W1p0 (volume : Measure E) Ω 2 := ⟨toW1p0One.toLinearMap, hnorm⟩
  LinearIsometryEquiv.ofSurjective f <| by
    have hclosed : IsClosed (Set.range f) := f.isometry.isClosedEmbedding.isClosed_range
    intro ⟨u, hu⟩; change (⟨u, hu⟩ : W1p0 (volume : Measure E) Ω 2) ∈ Set.range f
    have hu' : u ∈ (w1p0Submodule (volume : Measure E) Ω 2 : Set (W1p volume Ω 2)) := hu
    rw [coe_w1p0Submodule, Metric.mem_closure_iff] at hu'
    rw [← hclosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε; obtain ⟨_, ⟨φ, rfl⟩, hdist⟩ := hu' ε hε
    exact ⟨⟨W1p.ofTestFunctionₗ volume Ω 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩,
      ⟨ofTestFunctionₗ 1 φ, hto0 φ⟩, hdist⟩

/-- Evaluation of `equivW1p0` on embedded test functions in `H^1_0(Ω)`. -/
@[simp] theorem equivW1p0_ofTestFunctionₗ (φ : 𝓓(Ω, ℝ)) : equivW1p0 (ofTestFunctionₗ 1 φ) =
    ⟨W1p.ofTestFunctionₗ (volume : Measure E) Ω 2 φ,
      W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ := by
  apply Subtype.ext; rw [equivW1p0]; exact toW1pOneCLM_ofTestFunctionₗ φ

/-- Canonical continuous embedding `H^p_0(Ω) →L[ℝ] W^{1,2}_0(Ω)` for `1 ≤ p`. -/
def toW1p0L {p : ℕ} (hp : 1 ≤ p) : PolySobolevH0 Ω p →L[ℝ] W1p0 (volume : Measure E) Ω 2 :=
  equivW1p0.toLinearIsometry.toContinuousLinearMap.comp (toLowerLeL hp)

/-- Evaluation of `toW1p0L` on embedded test functions. -/
@[simp] theorem toW1p0L_ofTestFunctionₗ {p : ℕ} (hp : 1 ≤ p) (φ : 𝓓(Ω, ℝ)) :
    toW1p0L hp (ofTestFunctionₗ p φ) = ⟨W1p.ofTestFunctionₗ (volume : Measure E) Ω 2 φ,
      W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ := by
  rw [toW1p0L, ContinuousLinearMap.comp_apply, toLowerLeL_ofTestFunctionₗ]
  exact equivW1p0_ofTestFunctionₗ φ

/-- Contractivity of `toW1p0L`: `‖toW1p0L hp w‖ ≤ ‖w‖`. -/
theorem norm_toW1p0L_le {p : ℕ} (hp : 1 ≤ p) (w : PolySobolevH0 Ω p) : ‖toW1p0L hp w‖ ≤ ‖w‖ := by
  rw [toW1p0L, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, equivW1p0.norm_map]; exact norm_toLowerLeL_le hp w

/-- Injectivity of `toW1p0L` for `1 ≤ p`. -/
theorem toW1p0L_injective {p : ℕ} (hp : 1 ≤ p) : Function.Injective (toW1p0L (Ω := Ω) hp) :=
  fun _ _ huv ↦ toLowerLeL_injective hp (equivW1p0.injective huv)

/-- Compatibility of `toW1p0L` with `L²(Ω)`: `W1p0.valueL (toW1p0L hp w) = j_p w`. -/
theorem valueL_toW1p0L {p : ℕ} (hp : 1 ≤ p) (w : PolySobolevH0 Ω p) :
    W1p0.valueL (toW1p0L hp w) = toLpL w := w.induction_on (isClosed_eq (by fun_prop) (by fun_prop))
  fun φ ↦ by rw [toW1p0L_ofTestFunctionₗ, W1p0.valueL_apply, W1p.value_ofTestFunctionₗ,
    toLpL_ofTestFunctionₗ_eq]

/-- Simp-normal compatibility of `toW1p0L` with `L²(Ω)`. -/
@[simp] theorem value_toW1p0L {p : ℕ} (hp : 1 ≤ p) (w : PolySobolevH0 Ω p) :
    W1p.value (toW1p0L hp w : W1p (volume : Measure E) Ω 2) = toLpL w := by
  rw [← W1p0.valueL_apply]; exact valueL_toW1p0L hp w
end W1p0Equiv

/-! ### 5. Continuous Energy Forms `energyForm` on `H^p_0(Ω)` -/

/-- Continuous order-`r` polyharmonic bilinear form `B_r` on `H^p_0(Ω)` for `r ≤ p`. -/
def energyForm {r p : ℕ} (hrp : r ≤ p) : PolySobolevH0 Ω p →L[ℝ] PolySobolevH0 Ω p →L[ℝ] ℝ :=
  match r with
  | 0 => (innerSL ℝ (E := PolySobolevH0 Ω 0)).bilinearComp
      (toLowerLeL (Ω := Ω) hrp) (toLowerLeL (Ω := Ω) hrp)
  | m + 1 => (innerSL ℝ (E := PolySobolevH0 Ω (m + 1))).bilinearComp
      (toLowerLeL (Ω := Ω) hrp) (toLowerLeL (Ω := Ω) hrp) -
    (innerSL ℝ (E := PolySobolevH0 Ω m)).bilinearComp
      (toLowerLeL (Ω := Ω) (Nat.le_of_succ_le hrp)) (toLowerLeL (Ω := Ω) (Nat.le_of_succ_le hrp))

/-- Evaluation of `energyForm` on embedded test functions recovers `polyharmonicTestForm`. -/
@[simp] theorem energyForm_ofTestFunctionₗ {r p : ℕ} (hrp : r ≤ p) (φ ψ : 𝓓(Ω, ℝ)) :
    energyForm hrp (ofTestFunctionₗ p φ) (ofTestFunctionₗ p ψ) = polyharmonicTestForm Ω r φ ψ := by
  cases r <;> simp [energyForm, Finset.sum_range_succ]

/-- Symmetry of `energyForm`. -/
theorem energyForm_comm {r p : ℕ} (hrp : r ≤ p) (u v : PolySobolevH0 Ω p) :
    energyForm hrp u v = energyForm hrp v u := by cases r <;> simp [energyForm, real_inner_comm]

/-- Nonnegativity of `energyForm` on the diagonal. -/
theorem energyForm_self_nonneg {r p : ℕ} (hrp : r ≤ p) (u : PolySobolevH0 Ω p) :
    0 ≤ energyForm hrp u u := u.induction_on (isClosed_le continuous_const (by fun_prop))
  fun φ ↦ by rw [energyForm_ofTestFunctionₗ]; exact polyharmonicTestForm_self_nonneg Ω r φ

/-- `energyForm hrp` is nonnegative on `⊤ : Submodule ℝ (PolySobolevH0 Ω p)`. -/
theorem energyForm_isNonnegOn {r p : ℕ} (hrp : r ≤ p) :
    (energyForm (Ω := Ω) hrp).toBilinForm.IsNonnegOn ⊤ := fun u _ ↦ energyForm_self_nonneg hrp u

/-- Compatibility of `energyForm` with forgetful maps `toLowerLeL`. -/
@[simp] theorem energyForm_toLowerLeL {r q p : ℕ} (h : r ≤ q) (hq : q ≤ p)
    (u v : PolySobolevH0 Ω p) :
    energyForm h (toLowerLeL hq u) (toLowerLeL hq v) = energyForm (h.trans hq) u v := by
  cases r <;> simp only [energyForm, sub_apply, ContinuousLinearMap.bilinearComp_apply,
    toLowerLeL_trans]

/-- The order-`0` energy form is the `L²(Ω)` inner product via `toLpL`. -/
theorem energyForm_zero_eq_inner_toLpL {p : ℕ} (u v : PolySobolevH0 Ω p) :
    energyForm (Nat.zero_le p) u v = ⟪toLpL u, toLpL v⟫_ℝ :=
  u.induction_on (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦
    v.induction_on (isClosed_eq (by fun_prop) (by fun_prop)) fun ψ ↦ by simp

/-- The order-`0` energy form is strictly positive definite on `H^p_0(Ω)`. -/
theorem energyForm_zero_isPosDefOn (Ω : Opens E) (p : ℕ) :
    (energyForm (Ω := Ω) (Nat.zero_le p)).toBilinForm.IsPosDefOn ⊤ := by
  intro u _ hune; change 0 < energyForm (Nat.zero_le p) u u; rw [energyForm_zero_eq_inner_toLpL]
  exact real_inner_self_pos.mpr fun h0 ↦ hune (toLpL_injective (by simpa using h0))

/-- Decomposition of the `H^p_0(Ω)` inner product as the sum of the energy forms `B_r`. -/
theorem inner_eq_sum_energyForm {p : ℕ} (u v : PolySobolevH0 Ω p) :
    ⟪u, v⟫_ℝ = ∑ r : Fin (p + 1), energyForm (Nat.le_of_lt_succ r.2) u v :=
  u.induction_on (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦
    v.induction_on (isClosed_eq (by fun_prop) (by fun_prop)) fun ψ ↦ by
      simp only [inner_ofTestFunctionₗ, energyForm_ofTestFunctionₗ]
      exact (Fin.sum_univ_eq_sum_range (fun r ↦ polyharmonicTestForm Ω r φ ψ) (p + 1)).symm

/-- Decomposition of `‖u‖^2` in `H^p_0(Ω)` as the sum of diagonal energies `B_r(u, u)`. -/
theorem norm_sq_eq_sum_energyForm {p : ℕ} (u : PolySobolevH0 Ω p) :
    ‖u‖ ^ 2 = ∑ r : Fin (p + 1), energyForm (Nat.le_of_lt_succ r.2) u u := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_energyForm]

/-! ### 6. Directional Derivative Operators `partialDerivL` on `H^p_0(Ω)` -/

private lemma polyharmonicTestForm_lineDerivCLM_le (k : ℕ) (v : E) (φ : 𝓓(Ω, ℝ)) :
    polyharmonicTestForm Ω k (TestFunction.lineDerivCLM ℝ v φ) (TestFunction.lineDerivCLM ℝ v φ) ≤
      ‖v‖ ^ 2 * polyharmonicTestForm Ω (k + 1) φ φ := by
  by_cases hv : v = 0
  · subst hv; simp [show (TestFunction.lineDerivCLM ℝ (0 : E) : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ)) φ = 0 by
      rw [← TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, LineDeriv.lineDerivOp_left_zero]]
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv; let e : E := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvpos), inv_mul_cancel₀ hvpos.ne']
  have horth : Orthonormal ℝ ((↑) : ({e} : Set E) → E) := ⟨fun x ↦ by
    simp [Set.mem_singleton_iff.mp x.2, he], fun x y hxy ↦ absurd (Subtype.ext (x.2.trans y.2.symm))
    hxy⟩
  obtain ⟨u, b, hsu, hb⟩ := horth.exists_orthonormalBasis_extension
  have hsingle : polyharmonicTestForm Ω k (TestFunction.lineDerivCLM ℝ e φ)
      (TestFunction.lineDerivCLM ℝ e φ) ≤ polyharmonicTestForm Ω (k + 1) φ φ := by
    rw [← sum_polyharmonicTestForm_lineDerivCLM b Ω k φ φ, ← show b ⟨e, hsu rfl⟩ = e by simp [hb]]
    exact Finset.single_le_sum (fun i _ ↦ polyharmonicTestForm_self_nonneg Ω k
      (TestFunction.lineDerivCLM ℝ (b i) φ)) (Finset.mem_univ (⟨e, hsu rfl⟩ : u))
  have hmul : polyharmonicTestForm Ω k (TestFunction.lineDerivCLM ℝ v φ)
      (TestFunction.lineDerivCLM ℝ v φ) = ‖v‖ ^ 2 * polyharmonicTestForm Ω k
        (TestFunction.lineDerivCLM ℝ e φ) (TestFunction.lineDerivCLM ℝ e φ) := by
    nth_rw 1 2 [show v = ‖v‖ • e by simp [e, smul_smul, mul_inv_cancel₀ hvpos.ne']]
    simp only [TestFunction.lineDerivCLM_smul, smul_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul]; ring
  exact hmul.le.trans (mul_le_mul_of_nonneg_left hsingle (sq_nonneg _))

private lemma norm_ofTestFunctionₗ_lineDerivCLM_le (v : E) (r : ℕ) (φ : 𝓓(Ω, ℝ)) :
    ‖ofTestFunctionₗ r (TestFunction.lineDerivCLM ℝ v φ)‖ ≤ ‖v‖ * ‖ofTestFunctionₗ (r + 1) φ‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg v) (norm_nonneg _)), mul_pow,
    norm_ofTestFunctionₗ_sq, norm_ofTestFunctionₗ_sq]
  refine (Finset.sum_le_sum fun k _ ↦ polyharmonicTestForm_lineDerivCLM_le k v φ).trans ?_
  rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  conv_rhs => rw [Finset.sum_range_succ']
  exact le_add_of_nonneg_right (polyharmonicTestForm_self_nonneg Ω 0 φ)

/-- Continuous directional derivative `∂_v : H^{r+1}_0(Ω) →L[ℝ] H^r_0(Ω)`. -/
def partialDerivL (v : E) (r : ℕ) : PolySobolevH0 Ω (r + 1) →L[ℝ] PolySobolevH0 Ω r :=
  (LinearMap.mkContinuous ((ofTestFunctionₗ r).comp ((TestFunction.lineDerivCLM ℝ
    v).toLinearMap.comp (PrePolySobolev.ofPre (r + 1)).toLinearMap)) ‖v‖ fun u ↦ by
      obtain ⟨φ, rfl⟩ := (PrePolySobolev.toPre (r + 1)).surjective u
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        ContinuousLinearMap.coe_coe, PrePolySobolev.ofPre_toPre,
        ← UniformSpace.Completion.norm_coe (PrePolySobolev.toPre (r + 1) φ),
        ← ofTestFunctionₗ_apply (r + 1) φ]
      exact norm_ofTestFunctionₗ_lineDerivCLM_le v r φ).fromCompletion

/-- Evaluation of `partialDerivL` on embedded test functions. -/
@[simp] theorem partialDerivL_ofTestFunctionₗ (v : E) (r : ℕ) (φ : 𝓓(Ω, ℝ)) :
    partialDerivL v r (ofTestFunctionₗ (r + 1) φ) =
      ofTestFunctionₗ r (TestFunction.lineDerivCLM ℝ v φ) := by
  rw [partialDerivL, ofTestFunctionₗ_apply, ContinuousLinearMap.fromCompletion_apply_coe]; rfl

/-- Norm bound `‖∂_v w‖_{H^r} ≤ ‖v‖ ‖w‖_{H^{r+1}}`. -/
theorem norm_partialDerivL_le (v : E) (r : ℕ) (w : PolySobolevH0 Ω (r + 1)) :
    ‖partialDerivL v r w‖ ≤ ‖v‖ * ‖w‖ := w.induction_on (isClosed_le (by fun_prop) (by fun_prop))
  fun φ ↦ by rw [partialDerivL_ofTestFunctionₗ]; exact norm_ofTestFunctionₗ_lineDerivCLM_le v r φ

/-- Continuous directional derivative `∂_v : H^p_0(Ω) →L[ℝ] H^r_0(Ω)` for `r + 1 ≤ p`. -/
def partialDerivLeL {r p : ℕ} (hp : r + 1 ≤ p) (v : E) :
    PolySobolevH0 Ω p →L[ℝ] PolySobolevH0 Ω r := (partialDerivL v r).comp (toLowerLeL hp)

/-- Evaluation of `partialDerivLeL` on embedded test functions. -/
@[simp] theorem partialDerivLeL_ofTestFunctionₗ {r p : ℕ} (hp : r + 1 ≤ p) (v : E)
    (φ : 𝓓(Ω, ℝ)) : partialDerivLeL hp v (ofTestFunctionₗ p φ) =
      ofTestFunctionₗ r (TestFunction.lineDerivCLM ℝ v φ) := by
  rw [partialDerivLeL, ContinuousLinearMap.comp_apply, toLowerLeL_ofTestFunctionₗ,
    partialDerivL_ofTestFunctionₗ]

/-- Norm bound `‖partialDerivLeL hp v w‖_{H^r} ≤ ‖v‖ ‖w‖_{H^p}`. -/
theorem norm_partialDerivLeL_le {r p : ℕ} (hp : r + 1 ≤ p) (v : E) (w : PolySobolevH0 Ω p) :
    ‖partialDerivLeL hp v w‖ ≤ ‖v‖ * ‖w‖ := by
  rw [partialDerivLeL, ContinuousLinearMap.comp_apply]; exact (norm_partialDerivL_le v r _).trans
    (mul_le_mul_of_nonneg_left (norm_toLowerLeL_le hp w) (norm_nonneg v))

/-- **Orthonormal-basis Bochner identity on `H^{r+1}_0(Ω)`**:
for `k ≤ r`, `∑ i, B_k(∂_{b_i} u, ∂_{b_i} w) = B_{k+1}(u, w)`. -/
theorem sum_energyForm_partialDerivL {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {k r : ℕ} (hk : k ≤ r) (u w : PolySobolevH0 Ω (r + 1)) :
    ∑ i : ι, energyForm hk (partialDerivL (b i) r u) (partialDerivL (b i) r w) =
      energyForm (Nat.succ_le_succ hk) u w :=
  u.induction_on (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦
    w.induction_on (isClosed_eq (by fun_prop) (by fun_prop)) fun ψ ↦ by
      simp only [partialDerivL_ofTestFunctionₗ, energyForm_ofTestFunctionₗ]
      exact sum_polyharmonicTestForm_lineDerivCLM b Ω k φ ψ

/-- **Orthonormal-basis Bochner identity on `H^p_0(Ω)`**:
for `k ≤ r` and `r + 1 ≤ p`, `∑ i, B_k(∂_{b_i} u, ∂_{b_i} w) = B_{k+1}(u, w)`. -/
theorem sum_energyForm_partialDerivLeL {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {k r p : ℕ} (hkr : k ≤ r) (hrp : r + 1 ≤ p) (u w : PolySobolevH0 Ω p) :
    ∑ i : ι, energyForm hkr (partialDerivLeL hrp (b i) u) (partialDerivLeL hrp (b i) w) =
      energyForm (Nat.le_trans (Nat.succ_le_succ hkr) hrp) u w := by
  simp only [partialDerivLeL, ContinuousLinearMap.comp_apply]
  rw [sum_energyForm_partialDerivL b hkr (toLowerLeL hrp u) (toLowerLeL hrp w),
    energyForm_toLowerLeL]

/-! ### 7. Higher-Order Interpolation and Poincaré Coercivity on Bounded Domains -/

/-- **Cauchy--Schwarz interpolation on `H^p_0(Ω)`**:
for `1 ≤ r` and `r + 1 ≤ p`, `B_r(u, u)^2 ≤ B_{r-1}(u, u) * B_{r+1}(u, u)`. -/
theorem energyForm_sq_le_pred_mul_succ {r p : ℕ} (hr : 1 ≤ r) (hrp : r + 1 ≤ p)
    (u : PolySobolevH0 Ω p) : energyForm (by omega : r ≤ p) u u ^ 2 ≤
      energyForm (by omega : r - 1 ≤ p) u u * energyForm hrp u u :=
  u.induction_on (isClosed_le (by fun_prop) (by fun_prop)) fun φ ↦ by
    simp only [energyForm_ofTestFunctionₗ]; exact polyharmonicTestForm_sq_le hr φ

private lemma polyharmonicTestForm_zero_le_mul_one_of_subset_ball (hdim : 1 ≤ Module.finrank ℝ E)
    {c : E} {R : ℝ} (hΩ : (Ω : Set E) ⊆ Metric.ball c R) (φ : 𝓓(Ω, ℝ)) :
    polyharmonicTestForm Ω 0 φ φ ≤ (2 * R) ^ 2 * polyharmonicTestForm Ω 1 φ φ := by
  set n : ℕ := Module.finrank ℝ E - 1; have hn : Module.finrank ℝ E = n + 1 := by omega
  let b : OrthonormalBasis (Fin (n + 1)) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hn)
  let e := b.repr; let ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := (φ : E → ℝ) ∘ e.symm
  have hψ : ContDiff ℝ 1 ψ := (φ.contDiff.of_le (by simp)).comp e.symm.contDiff
  have hpoinc := eLpNorm_le_eLpNorm_fderiv_of_support_subset_ball hψ (fun y hy ↦ by
    rw [Metric.mem_ball, ← e.symm.dist_map y (e c), e.symm_apply_apply]
    exact Metric.mem_ball.mp (hΩ (φ.tsupport_subset (subset_tsupport _ hy))))
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have he1 : eLpNorm (fderiv ℝ ψ) 2 volume = eLpNorm (∇ (φ : E → ℝ)) 2 volume := by
    rw [eLpNorm_congr_norm_ae (hψ.continuous_fderiv one_ne_zero).aestronglyMeasurable
      ((contDiff_gradient_testFunction φ).continuous.comp e.symm.continuous).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        dsimp only [ψ]; rw [← LinearIsometryEquiv.coe_toContinuousLinearEquiv e.symm,
          e.symm.toContinuousLinearEquiv.comp_right_fderiv,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv,
          ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
        change ‖fderiv ℝ (φ : E → ℝ) (e.symm y)‖ = ‖∇ (φ : E → ℝ) (e.symm y)‖
        exact (_root_.TauCeti.norm_gradient_eq_norm_fderiv (φ : E → ℝ) (e.symm y)).symm)]
    exact eLpNorm_comp_measurePreserving
      (contDiff_gradient_testFunction φ).continuous.aestronglyMeasurable
      b.measurePreserving_repr_symm
  rw [eLpNorm_comp_measurePreserving φ.continuous.aestronglyMeasurable
    b.measurePreserving_repr_symm, he1] at hpoinc
  have hmem0 : MemLp (φ : E → ℝ) 2 (volume : Measure E) :=
    φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  have hmem1 : MemLp (∇ (φ : E → ℝ)) 2 (volume : Measure E) :=
    (contDiff_gradient_testFunction φ).continuous.memLp_of_hasCompactSupport
      φ.hasCompactSupport.gradient
  have hsq : ‖hmem0.toLp _‖ ^ 2 ≤ (max (2 * R) 0) ^ 2 * ‖hmem1.toLp _‖ ^ 2 := by
    rw [← mul_pow]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [Lp.norm_toLp, Lp.norm_toLp, ← ENNReal.toReal_ofReal (le_max_right (2 * R) 0),
      ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmem1.eLpNorm_lt_top.ne) ?_
    rcases le_or_gt (2 * R) 0 with hR | hR
    · simpa [ENNReal.ofReal_of_nonpos hR, max_eq_right hR] using hpoinc
    · simpa [max_eq_left hR.le] using hpoinc
  rw [norm_sq_memLp_eq_integral hmem0, norm_sq_memLp_eq_integral hmem1,
    show ∫ x, ‖(φ : E → ℝ) x‖ ^ 2 ∂volume = polyharmonicTestForm Ω 0 φ φ from by
      simpa only [Real.norm_eq_abs, sq_abs] using integral_sq_test φ,
    integral_norm_grad_sq_test] at hsq
  exact hsq.trans (mul_le_mul_of_nonneg_right (by
    rcases le_or_gt (2 * R) 0 with hR | hR
    · rw [max_eq_right hR, zero_pow two_ne_zero]; exact sq_nonneg _
    · rw [max_eq_left hR.le]) (polyharmonicTestForm_self_nonneg Ω 1 φ))

/-- **First-order Poincaré inequality on `H^p_0(Ω)`** (`p ≥ 1`) for `Ω ⊆ Metric.ball c R`. -/
theorem energyForm_zero_le_mul_one_of_subset_ball (hdim : 1 ≤ Module.finrank ℝ E)
    {c : E} {R : ℝ} (hΩ : (Ω : Set E) ⊆ Metric.ball c R) {p : ℕ} (hp : 1 ≤ p)
    (u : PolySobolevH0 Ω p) : energyForm (Nat.zero_le p) u u ≤ (2 * R) ^ 2 * energyForm hp u u :=
  u.induction_on (isClosed_le (by fun_prop) (by fun_prop)) fun φ ↦ by
    simp only [energyForm_ofTestFunctionₗ]; exact
      polyharmonicTestForm_zero_le_mul_one_of_subset_ball hdim hΩ φ

private lemma energyForm_le_mul_succ_of_subset_ball (hdim : 1 ≤ Module.finrank ℝ E) {c : E} {R : ℝ}
    (hΩ : (Ω : Set E) ⊆ Metric.ball c R) {k p : ℕ} (hk : k + 1 ≤ p) (u : PolySobolevH0 Ω p) :
    energyForm (by omega : k ≤ p) u u ≤ (2 * R) ^ 2 * energyForm hk u u := by
  induction k with
  | zero => exact energyForm_zero_le_mul_one_of_subset_ball hdim hΩ hk u
  | succ m ih =>
    have hnn_succ := energyForm_self_nonneg hk u
    rcases eq_or_lt_of_le (energyForm_self_nonneg (by omega : m + 1 ≤ p) u) with h0 | _
    · rw [← h0]; exact mul_nonneg (sq_nonneg _) hnn_succ
    · have hmul := (energyForm_sq_le_pred_mul_succ (by omega : 1 ≤ m + 1) hk u).trans
        (mul_le_mul_of_nonneg_right (ih (by omega : m + 1 ≤ p)) hnn_succ); nlinarith

private lemma energyForm_le_pow_add_mul_of_subset_ball (hdim : 1 ≤ Module.finrank ℝ E) {c : E}
    {R : ℝ} (hΩ : (Ω : Set E) ⊆ Metric.ball c R) {s d p : ℕ} (hsd : s + d ≤ p)
    (u : PolySobolevH0 Ω p) : energyForm (by omega : s ≤ p) u u ≤ (2 * R) ^ (2 * d) *
      energyForm hsd u u := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [mul_add, mul_one, pow_add, mul_assoc]; exact (ih (by omega : s + d ≤ p)).trans
      (mul_le_mul_of_nonneg_left (energyForm_le_mul_succ_of_subset_ball hdim hΩ hsd u)
        (by simpa only [pow_mul] using pow_nonneg (sq_nonneg (2 * R)) d))

/-- **Higher-order Poincaré inequality on `H^p_0(Ω)`** for `Ω ⊆ Metric.ball c R`. -/
theorem energyForm_le_pow_mul_of_subset_ball (hdim : 1 ≤ Module.finrank ℝ E) {c : E} {R : ℝ}
    (hΩ : (Ω : Set E) ⊆ Metric.ball c R) {r p : ℕ} (hrp : r ≤ p) (u : PolySobolevH0 Ω p) :
    energyForm hrp u u ≤ (2 * R) ^ (2 * (p - r)) * energyForm (le_refl p) u u := by
  have h := energyForm_le_pow_add_mul_of_subset_ball hdim hΩ (s := r) (d := p - r) (by omega) u
  have hcast : ∀ {a b : ℕ} (_ : a = b) (ha : a ≤ p) (hb : b ≤ p),
      energyForm ha u u = energyForm hb u u := by rintro a _ rfl ha _; rfl
  rwa [hcast (Nat.add_sub_of_le hrp) (by omega) (le_refl p)] at h

/-- **Coercivity of `B_p` on `H^p_0(Ω)`** for bounded `Ω` when `1 ≤ dim E` and `1 ≤ p`. -/
theorem isCoercive_energyForm_top {p : ℕ} (hp : 1 ≤ p) (hdim : 1 ≤ Module.finrank ℝ E)
    (hΩ : Bornology.IsBounded (Ω : Set E)) : IsCoercive (energyForm (Ω := Ω) (le_refl p)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp; obtain ⟨R, hR⟩ := hΩ.subset_ball (0 : E)
  let R₀ : ℝ := max R 1; let C : ℝ := ∑ r : Fin (m + 2), (2 * R₀) ^ (2 * (m + 1 - (r : ℕ)))
  have hC_pos : 0 < C := Finset.sum_pos (fun _ _ ↦ pow_pos (by
    linarith [lt_of_lt_of_le zero_lt_one (le_max_right R 1)]) _) Finset.univ_nonempty
  refine ⟨C⁻¹, inv_pos.mpr hC_pos, fun u ↦ ?_⟩
  rw [mul_assoc, ← sq, inv_mul_le_iff₀ hC_pos, norm_sq_eq_sum_energyForm, Finset.sum_mul]
  exact Finset.sum_le_sum fun r _ ↦ energyForm_le_pow_mul_of_subset_ball hdim
    (hR.trans (Metric.ball_subset_ball (le_max_left R 1))) (Nat.le_of_lt_succ r.2) u

/-- **Strict positive definiteness of `B_r` on `H^p_0(Ω)`** (`r ≤ p`) on bounded domains. -/
theorem isPosDefOn_energyForm_of_isBounded {r p : ℕ} (hrp : r ≤ p)
    (hdim : 1 ≤ Module.finrank ℝ E) (hΩ : Bornology.IsBounded (Ω : Set E)) :
    (energyForm (Ω := Ω) hrp).toBilinForm.IsPosDefOn ⊤ := by
  obtain ⟨R, hR⟩ := hΩ.subset_ball (0 : E); intro u _ hune; change 0 < energyForm hrp u u
  have hpos₀ : 0 < energyForm (Nat.zero_le p) u u := energyForm_zero_isPosDefOn Ω p u trivial hune
  have hpoinc := energyForm_le_pow_add_mul_of_subset_ball hdim hR (s := 0) (d := r)
    (by omega : 0 + r ≤ p) u
  by_contra hle; push Not at hle
  have hzero' : energyForm (by omega : 0 + r ≤ p) u u = 0 := by
    simpa [Nat.zero_add] using le_antisymm hle (energyForm_self_nonneg hrp u)
  rw [hzero', mul_zero] at hpoinc; linarith
end PolySobolevH0
end PolySobolevSpace
end PaperLib.PDE
