module

public import PaperLib.Analysis.Complex.LogarithmicPotential.Energy
public import PaperLib.Analysis.Complex.LogarithmicPotential.Extended
public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.MonicOrthogonal
public import PaperLib.Analysis.OrthogonalPolynomials.SturmLiouvilleDarboux
public import PaperLib.Probability.RandomMatrixUniversality.DysonAiryEdge
public import PaperLib.Probability.RandomMatrixUniversality.HermiteSineLimit
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convex.Strict

import all PaperLib.Probability.RandomMatrixUniversality.HermiteEdgeLimit
import PaperLib.Analysis.Complex.LogarithmicPotential.SpecialMeasures
import PaperLib.Probability.RandomMatrixUniversality.AiryIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.Probability.Distributions.Semicircle.ResolventTransform

/-!
# Varying Exponential Weights, External-Field Equilibrium, and the Gaussian Benchmark

This module develops under standard Lean axioms the continuous varying-weight foundation for
orthogonal polynomial ensembles $w_n(x) = \mathrm{e}^{-n V(x)}$ on $\mathbb{R}$:

1. **Continuous varying exponential weights and Christoffel--Darboux kernels**: admissible
   confining potentials (`Polynomial.IsAdmissibleConfiningPotential`), varying exponential weights
   (`Polynomial.varyingExpWeight`), varying exponential measures (`MeasureTheory.varyingExpMeasure`)
   with moment finiteness and strict polynomial inner-product positivity, Gram--Schmidt monic and
   orthonormal polynomial existence, the weighted varying Christoffel--Darboux kernel
   (`Polynomial.varyingExpKernel`), symmetry, Cauchy--Schwarz, weighted polynomial reproduction,
   $L^2(\mathbb{R})$ projection idempotence, and the trace identity $\int \mathsf{k}_n(x, x) = n$,
   together with a flat potential sharpness counterexample ($V = 0$).
2. **External-field equilibrium and the Gaussian--Hermite benchmark**: the regular Saff--Totik
   Euler--Lagrange equilibrium characterization (`MeasureTheory.IsExternalFieldEquilibrium`),
   variational minimality and bounded-density uniqueness, and the complete unconditional Gaussian
   witness $V(x) = x^2 / 2$: $C^\infty$ / real-analytic / strictly convex / admissible regularity,
   external-field equilibrium of `TauCeti.Probability.semicircleReal 0 1`, exact kernel reduction
   to `ProbabilityTheory.hermiteKernel`, locally uniform bulk Dyson sine-kernel convergence, and
   soft-edge Airy-kernel convergence at $x^+ = 2$ with exact edge behavior
   $\kappa_V(x) \sim \pi^{-1}\sqrt{2 - x}$ ($C = \pi^{-1}$) and exact rescaling constant
   $c = (\pi C)^{2/3} = 1$.

Quantized node lattices, $(\beta, \rho)$-constrained Coulomb equilibrium, and discrete Coulomb
correlation kernels are developed in the companion module
`PaperLib.Analysis.OrthogonalPolynomials.VaryingWeights.DiscreteCoulomb`.

## Main declarations

* `Polynomial.IsAdmissibleConfiningPotential`, `Polynomial.varyingExpWeight`,
  `MeasureTheory.varyingExpMeasure`, `MeasureTheory.hasFiniteMoments_varyingExpMeasure`,
  `Polynomial.isMonicOrthogonalOn_varyingExpWeight`, `Polynomial.varyingExpOrthonormalPoly`,
  `MeasureTheory.isOrthonormalPolySystem_varyingExpOrthonormalPoly`,
  `Polynomial.not_isAdmissibleConfiningPotential_zero`,
  `MeasureTheory.not_hasFiniteMoments_varyingExpMeasure_zero`.
* `Polynomial.varyingExpKernel`, `Polynomial.varyingExpKernel_symm`,
  `Polynomial.varyingExpKernel_diag_nonneg`, `Polynomial.abs_varyingExpKernel_le`,
  `Polynomial.integral_varyingExpKernel_mul_sqrt_eval`,
  `Polynomial.integral_varyingExpKernel_mul_self`, `Polynomial.integral_varyingExpKernel_diag`.
* `MeasureTheory.IsExternalFieldEquilibrium`,
  `MeasureTheory.externalFieldEnergy_lt_of_isExternalFieldEquilibrium`,
  `MeasureTheory.eq_of_isExternalFieldEquilibrium`,
  `Polynomial.isAdmissibleConfiningPotential_half_sq`,
  `MeasureTheory.isExternalFieldEquilibrium_half_sq_semicircle`,
  `Polynomial.varyingExpKernel_half_sq_eq_hermiteKernel`,
  `Polynomial.tendstoUniformlyOn_varyingExpKernel_half_sq_sineKernel`,
  `Polynomial.tendsto_stdSemicircleDensity_div_sqrt_two_sub`,
  `Polynomial.tendsto_varyingExpKernel_half_sq_airyKernel`,
  `Polynomial.tendsto_varyingExpKernel_half_sq_half_pi_scale_ne_airyKernel`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ContDiff ENNReal NNReal Polynomial Topology

/-! ### Part 1: Continuous Varying Exponential Weights and Moment Finiteness -/

namespace Polynomial

/-- A real external field `V : ℝ → ℝ` is an *admissible confining potential* if `V` is continuous
and satisfies the superlogarithmic growth condition `V(x) / log(1 + x^2) → +∞` as `|x| → ∞`. -/
def IsAdmissibleConfiningPotential (V : ℝ → ℝ) : Prop :=
  Continuous V ∧ Tendsto (fun x : ℝ ↦ V x / Real.log (1 + x ^ 2)) (cocompact ℝ) atTop

/-- Definitional unfolding of `Polynomial.IsAdmissibleConfiningPotential`. -/
theorem isAdmissibleConfiningPotential_def (V : ℝ → ℝ) :
    IsAdmissibleConfiningPotential V =
      (Continuous V ∧ Tendsto (fun x : ℝ ↦ V x / Real.log (1 + x ^ 2)) (cocompact ℝ) atTop) := rfl

/-- Logical characterization of `Polynomial.IsAdmissibleConfiningPotential`. -/
@[simp, grind =] theorem isAdmissibleConfiningPotential_iff {V : ℝ → ℝ} :
    IsAdmissibleConfiningPotential V ↔
      Continuous V ∧ Tendsto (fun x : ℝ ↦ V x / Real.log (1 + x ^ 2)) (cocompact ℝ) atTop := Iff.rfl

/-- Continuity of an admissible confining potential. -/
theorem IsAdmissibleConfiningPotential.continuous {V : ℝ → ℝ}
    (hV : IsAdmissibleConfiningPotential V) : Continuous V := hV.1

/-- Superlogarithmic growth of an admissible confining potential at infinity. -/
theorem IsAdmissibleConfiningPotential.tendsto_div_log {V : ℝ → ℝ}
    (hV : IsAdmissibleConfiningPotential V) :
    Tendsto (fun x : ℝ ↦ V x / Real.log (1 + x ^ 2)) (cocompact ℝ) atTop := hV.2

/-- The `n`-th varying exponential weight `w_n(x) = exp (-n * V(x))` associated with an external
potential `V : ℝ → ℝ`. -/
def varyingExpWeight (V : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-(n : ℝ) * V x)

/-- Definitional unfolding of `Polynomial.varyingExpWeight`. -/
theorem varyingExpWeight_def (V : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    varyingExpWeight V n x = Real.exp (-(n : ℝ) * V x) := rfl

/-- At `n = 0`, `varyingExpWeight V 0` is identically `1`. -/
@[simp, grind =] theorem varyingExpWeight_zero (V : ℝ → ℝ) (x : ℝ) :
    varyingExpWeight V 0 x = 1 := by simp [varyingExpWeight_def]

/-- At `n = 1`, `varyingExpWeight V 1 x = exp (-V x)`. -/
@[simp, grind =] theorem varyingExpWeight_one (V : ℝ → ℝ) (x : ℝ) :
    varyingExpWeight V 1 x = Real.exp (-V x) := by simp [varyingExpWeight_def]

/-- Multiplicativity of `varyingExpWeight` in the particle count `n`. -/
theorem varyingExpWeight_add (V : ℝ → ℝ) (m n : ℕ) (x : ℝ) :
    varyingExpWeight V (m + n) x = varyingExpWeight V m x * varyingExpWeight V n x := by
  rw [varyingExpWeight_def, varyingExpWeight_def, varyingExpWeight_def, ← Real.exp_add]
  congr 1; push_cast; ring

/-- For the zero potential `V = 0`, `varyingExpWeight 0 n` is identically `1`. -/
@[simp, grind =] theorem varyingExpWeight_zero_potential (n : ℕ) (x : ℝ) :
    varyingExpWeight 0 n x = 1 := by simp [varyingExpWeight_def]

/-- Strict positivity of `varyingExpWeight`. -/
theorem varyingExpWeight_pos (V : ℝ → ℝ) (n : ℕ) (x : ℝ) : 0 < varyingExpWeight V n x :=
  Real.exp_pos _

/-- Nonnegativity of `varyingExpWeight`. -/
theorem varyingExpWeight_nonneg (V : ℝ → ℝ) (n : ℕ) (x : ℝ) : 0 ≤ varyingExpWeight V n x :=
  (varyingExpWeight_pos V n x).le

/-- Nonvanishing of `varyingExpWeight`. -/
theorem varyingExpWeight_ne_zero (V : ℝ → ℝ) (n : ℕ) (x : ℝ) : varyingExpWeight V n x ≠ 0 :=
  (varyingExpWeight_pos V n x).ne'

/-- Continuity of `varyingExpWeight V n` when `V` is continuous. -/
@[fun_prop] theorem continuous_varyingExpWeight {V : ℝ → ℝ} (hV : Continuous V) (n : ℕ) :
    Continuous (varyingExpWeight V n) := by unfold varyingExpWeight; fun_prop

/-- Diagonal square-root simplification `√(w_n(x) * w_n(x)) = w_n(x)`. -/
theorem sqrt_varyingExpWeight_mul_self (V : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    Real.sqrt (varyingExpWeight V n x * varyingExpWeight V n x) = varyingExpWeight V n x :=
  Real.sqrt_mul_self (varyingExpWeight_nonneg V n x)

/-- Every monomial `x ^ k * varyingExpWeight V n x` is Lebesgue integrable on `ℝ` when `V` is an
admissible confining potential and `1 ≤ n`. -/
theorem integrable_pow_mul_varyingExpWeight {V : ℝ → ℝ} (hV : IsAdmissibleConfiningPotential V)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k * varyingExpWeight V n x) volume := by
  have hev : ∀ᶠ x : ℝ in cocompact ℝ, ((k + 1 : ℕ) : ℝ) ≤ V x / Real.log (1 + x ^ 2) :=
    hV.tendsto_div_log.eventually_ge_atTop ((k + 1 : ℕ) : ℝ)
  obtain ⟨K, hK, hK_sub⟩ := mem_cocompact.mp hev
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max R₀ 1
  have hK_Icc : K ⊆ Icc (-R) R := fun x hx ↦ by
    have hb : dist x 0 ≤ R₀ := hR₀ hx
    rw [Real.dist_eq, sub_zero] at hb
    exact abs_le.mp (hb.trans (le_max_left _ _))
  have hcont : Continuous (fun x : ℝ ↦ x ^ k * varyingExpWeight V n x) :=
    (continuous_pow k).mul (continuous_varyingExpWeight hV.continuous n)
  have hint_out :
      IntegrableOn (fun x : ℝ ↦ x ^ k * varyingExpWeight V n x) (Icc (-R) R)ᶜ volume := by
    refine integrable_inv_one_add_sq.integrableOn.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with x hx
    have hdiv : ((k + 1 : ℕ) : ℝ) ≤ V x / Real.log (1 + x ^ 2) :=
      hK_sub fun hmem ↦ hx (hK_Icc hmem)
    have habs_gt : R < |x| := by by_contra hle; push Not at hle; exact hx (abs_le.mp hle)
    have hx2_gt : 1 < 1 + x ^ 2 := by
      have h1 : 1 < |x| := lt_of_le_of_lt (le_max_right _ _) habs_gt
      have hsq : 1 < |x| ^ 2 := by nlinarith
      rw [sq_abs] at hsq; linarith
    have hlog_pos : 0 < Real.log (1 + x ^ 2) := Real.log_pos hx2_gt
    have hVx : ((k + 1 : ℕ) : ℝ) * Real.log (1 + x ^ 2) ≤ V x := (le_div_iff₀ hlog_pos).mp hdiv
    have hVx_nn : 0 ≤ V x := le_trans (by positivity) hVx
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnVx : ((k + 1 : ℕ) : ℝ) * Real.log (1 + x ^ 2) ≤ (n : ℝ) * V x :=
      hVx.trans (by nlinarith)
    have hexp_le : varyingExpWeight V n x ≤ ((1 + x ^ 2) ^ (k + 1))⁻¹ := by
      rw [varyingExpWeight_def, ← Real.exp_log (by positivity : 0 < (1 + x ^ 2) ^ (k + 1)),
        ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by rw [Real.log_pow]; linarith)
    have habs_le : |x| ≤ 1 + x ^ 2 := by
      have : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      nlinarith [sq_nonneg (|x| - 1)]
    have hpow_le : |x| ^ k ≤ (1 + x ^ 2) ^ k := pow_le_pow_left₀ (abs_nonneg x) habs_le k
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (varyingExpWeight_pos V n x)]
    calc |x| ^ k * varyingExpWeight V n x
        ≤ (1 + x ^ 2) ^ k * ((1 + x ^ 2) ^ (k + 1))⁻¹ :=
          mul_le_mul hpow_le hexp_le (varyingExpWeight_nonneg V n x) (by positivity)
      _ = (1 + x ^ 2)⁻¹ := by
          set b : ℝ := 1 + x ^ 2
          have hb : b ≠ 0 := by positivity
          rw [pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hb), one_mul]
  rw [← integrableOn_univ, ← Set.union_compl_self (Icc (-R) R)]
  exact hcont.integrableOn_Icc.union hint_out

/-- Strict positivity of weighted polynomial norms: for any admissible confining potential `V`,
`1 ≤ n`, and `P ≠ 0`, `0 < ∫ x, (P.eval x)^2 * varyingExpWeight V n x`. -/
theorem integral_sq_mul_varyingExpWeight_pos {V : ℝ → ℝ} (hV : IsAdmissibleConfiningPotential V)
    {n : ℕ} (hn : 1 ≤ n) {P : ℝ[X]} (hP : P ≠ 0) :
    0 < ∫ x : ℝ, (P.eval x) ^ 2 * varyingExpWeight V n x := by
  have hint_poly : ∀ Q : ℝ[X], Integrable (fun x : ℝ ↦ Q.eval x * varyingExpWeight V n x) := by
    intro Q
    have hfun : (fun x : ℝ ↦ Q.eval x * varyingExpWeight V n x) =
        fun x : ℝ ↦ ∑ k ∈ range (Q.natDegree + 1),
          Q.coeff k * (x ^ k * varyingExpWeight V n x) := by
      ext x; rw [Q.eval_eq_sum_range, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfun]
    exact integrable_finsetSum _ fun k _ ↦
      (integrable_pow_mul_varyingExpWeight hV hn k).const_mul (Q.coeff k)
  have hint : Integrable (fun x : ℝ ↦ (P.eval x) ^ 2 * varyingExpWeight V n x) := by
    simpa only [sq, eval_mul] using hint_poly (P * P)
  obtain ⟨x₀, hx₀_mem, hx₀_not_root⟩ :=
    ((Set.Ioo_infinite zero_lt_one).sdiff P.roots.toFinset.finite_toSet).nonempty
  have hx₀_ne : P.eval x₀ ≠ 0 := fun heval ↦
    hx₀_not_root (by simp [Multiset.mem_toFinset, mem_roots hP, heval])
  have hcont : Continuous (fun x : ℝ ↦ (P.eval x) ^ 2 * varyingExpWeight V n x) :=
    (P.continuous.pow 2).mul (continuous_varyingExpWeight hV.continuous n)
  have hint_pos : 0 < ∫ x in (0 : ℝ)..1, (P.eval x) ^ 2 * varyingExpWeight V n x :=
    intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
      (fun x _ ↦ mul_nonneg (sq_nonneg _) (varyingExpWeight_nonneg V n x))
      ⟨x₀, Ioo_subset_Icc_self hx₀_mem,
        mul_pos (sq_pos_of_ne_zero hx₀_ne) (varyingExpWeight_pos V n x₀)⟩
  rw [intervalIntegral.integral_of_le zero_le_one] at hint_pos
  exact hint_pos.trans_le (setIntegral_le_integral hint (Eventually.of_forall fun x ↦
    mul_nonneg (sq_nonneg _) (varyingExpWeight_nonneg V n x)))

/-- Existence of Gram--Schmidt monic orthogonal polynomials on `Set.univ` for any admissible
confining potential `V` and `1 ≤ n`. -/
theorem isMonicOrthogonalOn_varyingExpWeight {V : ℝ → ℝ} (hV : IsAdmissibleConfiningPotential V)
    {n : ℕ} (hn : 1 ≤ n) :
    IsMonicOrthogonalOn Set.univ (varyingExpWeight V n)
      (gramSchmidtMonicPoly Set.univ (varyingExpWeight V n))
      (gramSchmidtNormSq Set.univ (varyingExpWeight V n)) := by
  refine isMonicOrthogonalOn_gramSchmidt Set.univ (varyingExpWeight V n)
    (fun k ↦ (integrable_pow_mul_varyingExpWeight hV hn k).integrableOn) fun Q hQ ↦ ?_
  rw [setIntegral_univ]; exact integral_sq_mul_varyingExpWeight_pos hV hn hQ

/-- The `k`-th orthonormal polynomial with respect to `varyingExpWeight V n` on `ℝ`, normalized
from `gramSchmidtMonicPoly Set.univ (varyingExpWeight V n) k`. -/
def varyingExpOrthonormalPoly (V : ℝ → ℝ) (n k : ℕ) : ℝ[X] :=
  C (Real.sqrt (gramSchmidtNormSq Set.univ (varyingExpWeight V n) k))⁻¹ *
    gramSchmidtMonicPoly Set.univ (varyingExpWeight V n) k

/-- Definitional unfolding of `Polynomial.varyingExpOrthonormalPoly`. -/
theorem varyingExpOrthonormalPoly_def (V : ℝ → ℝ) (n k : ℕ) :
    varyingExpOrthonormalPoly V n k =
      C (Real.sqrt (gramSchmidtNormSq Set.univ (varyingExpWeight V n) k))⁻¹ *
        gramSchmidtMonicPoly Set.univ (varyingExpWeight V n) k := rfl

/-- Sharpness witness: the constant zero potential `V = 0` is smooth, real-analytic, and convex on
`ℝ`, yet fails `IsAdmissibleConfiningPotential`. -/
theorem not_isAdmissibleConfiningPotential_zero :
    ContDiff ℝ ⊤ (fun _ : ℝ ↦ (0 : ℝ)) ∧
      AnalyticOnNhd ℝ (fun _ : ℝ ↦ (0 : ℝ)) Set.univ ∧
      ConvexOn ℝ Set.univ (fun _ : ℝ ↦ (0 : ℝ)) ∧
      ¬ IsAdmissibleConfiningPotential (fun _ : ℝ ↦ (0 : ℝ)) := by
  refine ⟨contDiff_const, analyticOnNhd_const, convexOn_const 0 convex_univ, fun hV ↦ ?_⟩
  obtain ⟨K, hK, hK_sub⟩ := mem_cocompact.mp (hV.tendsto_div_log.eventually_ge_atTop (1 : ℝ))
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  let x : ℝ := max R 0 + 1
  have hx_not : x ∉ K := fun hxK ↦ by
    have hb : dist x 0 ≤ R := hR hxK
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hb
    linarith [le_max_left R 0]
  have h1 : (1 : ℝ) ≤ (0 : ℝ) / Real.log (1 + x ^ 2) := hK_sub hx_not
  simp at h1; linarith

end Polynomial

namespace MeasureTheory

/-- The `n`-th varying exponential measure `dμ_{V, n}(x) = exp(-n V(x)) dx` on `ℝ`. -/
def varyingExpMeasure (V : ℝ → ℝ) (n : ℕ) : Measure ℝ :=
  (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (Polynomial.varyingExpWeight V n x))

/-- Definitional unfolding of `MeasureTheory.varyingExpMeasure`. -/
theorem varyingExpMeasure_def (V : ℝ → ℝ) (n : ℕ) :
    varyingExpMeasure V n =
      (volume : Measure ℝ).withDensity
        (fun x ↦ ENNReal.ofReal (Polynomial.varyingExpWeight V n x)) := rfl

/-- At `V = 0`, `varyingExpMeasure 0 n` reduces to Lebesgue measure on `ℝ`. -/
@[simp, grind =] theorem varyingExpMeasure_zero_potential (n : ℕ) :
    varyingExpMeasure 0 n = volume := by simp [varyingExpMeasure_def]

/-- Integral against `varyingExpMeasure V n` for a continuous potential `V` reduces to the
Lebesgue integral against `varyingExpWeight V n`. -/
theorem integral_varyingExpMeasure {V : ℝ → ℝ} (hV : Continuous V) (n : ℕ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(varyingExpMeasure V n) = ∫ x, f x * Polynomial.varyingExpWeight V n x := by
  rw [varyingExpMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (Polynomial.continuous_varyingExpWeight hV n).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (Polynomial.varyingExpWeight_nonneg V n x), mul_comm]

/-- For an admissible confining potential `V` and `1 ≤ n`, `varyingExpMeasure V n` has finite
moments of all orders. -/
theorem hasFiniteMoments_varyingExpMeasure {V : ℝ → ℝ}
    (hV : Polynomial.IsAdmissibleConfiningPotential V) {n : ℕ} (hn : 1 ≤ n) :
    HasFiniteMoments (varyingExpMeasure V n) := by
  rw [hasFiniteMoments_iff]; intro k
  rw [varyingExpMeasure_def, integrable_withDensity_iff
    (Polynomial.continuous_varyingExpWeight hV.continuous n).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (Polynomial.integrable_pow_mul_varyingExpWeight hV hn k).congr
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Polynomial.varyingExpWeight_nonneg V n x)]

/-- The polynomials `Polynomial.varyingExpOrthonormalPoly V n` form an orthonormal polynomial
system with respect to `varyingExpMeasure V n` whenever `V` is admissible and `1 ≤ n`. -/
theorem isOrthonormalPolySystem_varyingExpOrthonormalPoly {V : ℝ → ℝ}
    (hV : Polynomial.IsAdmissibleConfiningPotential V) {n : ℕ} (hn : 1 ≤ n) :
    IsOrthonormalPolySystem (varyingExpMeasure V n) (Polynomial.varyingExpOrthonormalPoly V n) := by
  have hμ := hasFiniteMoments_varyingExpMeasure hV hn
  have hO := Polynomial.isMonicOrthogonalOn_varyingExpWeight hV hn
  refine isOrthonormalPolySystem_iff.mpr ⟨fun k ↦ memLp_two_eval_of_hasFiniteMoments hμ _,
    fun j k ↦ ?_⟩
  rw [polyInner_def, integral_varyingExpMeasure hV.continuous]
  set P := Polynomial.gramSchmidtMonicPoly Set.univ (Polynomial.varyingExpWeight V n)
  set h := Polynomial.gramSchmidtNormSq Set.univ (Polynomial.varyingExpWeight V n)
  have hfun : (fun x : ℝ ↦ (Polynomial.varyingExpOrthonormalPoly V n j).eval x *
      (Polynomial.varyingExpOrthonormalPoly V n k).eval x * Polynomial.varyingExpWeight V n x) =
      fun x : ℝ ↦ ((Real.sqrt (h j))⁻¹ * (Real.sqrt (h k))⁻¹) *
        ((P j).eval x * (P k).eval x * Polynomial.varyingExpWeight V n x) := by
    ext x
    simp only [Polynomial.varyingExpOrthonormalPoly_def, Polynomial.eval_mul, Polynomial.eval_C]
    ring
  rw [hfun, integral_const_mul, ← setIntegral_univ, hO.ortho j k]
  split_ifs with hjk
  · subst hjk
    have hpos : 0 < h j := hO.normSq_pos j
    rw [← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · simp

/-- Sharpness witness: at `V = 0`, `varyingExpMeasure 0 n` fails `HasFiniteMoments` for all `n`. -/
theorem not_hasFiniteMoments_varyingExpMeasure_zero (n : ℕ) :
    ¬ HasFiniteMoments (varyingExpMeasure 0 n) := by
  rw [varyingExpMeasure_zero_potential]; exact not_hasFiniteMoments_volume

end MeasureTheory

/-! ### Part 2: Weighted Varying Christoffel--Darboux Kernel -/

namespace Polynomial

/-- The `n`-th weighted varying Christoffel--Darboux kernel
`k_n(x, y) = √(w_n(x) w_n(y)) ∑_{j=0}^{n-1} P_j^{(n)}(x) P_j^{(n)}(y) / h_j^{(n)}`. -/
def varyingExpKernel (V : ℝ → ℝ) (n : ℕ) (x y : ℝ) : ℝ :=
  Real.sqrt (varyingExpWeight V n x * varyingExpWeight V n y) *
    christoffelDarbouxKernel
      (gramSchmidtMonicPoly Set.univ (varyingExpWeight V n))
      (gramSchmidtNormSq Set.univ (varyingExpWeight V n)) n x y

/-- Definitional unfolding of `Polynomial.varyingExpKernel`. -/
theorem varyingExpKernel_def (V : ℝ → ℝ) (n : ℕ) (x y : ℝ) :
    varyingExpKernel V n x y =
      Real.sqrt (varyingExpWeight V n x * varyingExpWeight V n y) *
        christoffelDarbouxKernel
          (gramSchmidtMonicPoly Set.univ (varyingExpWeight V n))
          (gramSchmidtNormSq Set.univ (varyingExpWeight V n)) n x y := rfl

/-- `varyingExpKernel` vanishes at `n = 0`. -/
@[simp, grind =] theorem varyingExpKernel_zero (V : ℝ → ℝ) (x y : ℝ) :
    varyingExpKernel V 0 x y = 0 := by simp [varyingExpKernel_def]

/-- Symmetry of `varyingExpKernel` in `(x, y)`. -/
theorem varyingExpKernel_symm (V : ℝ → ℝ) (n : ℕ) (x y : ℝ) :
    varyingExpKernel V n x y = varyingExpKernel V n y x := by
  rw [varyingExpKernel_def, varyingExpKernel_def,
    mul_comm (varyingExpWeight V n x) (varyingExpWeight V n y), christoffelDarbouxKernel_comm]

private lemma gramSchmidtNormSq_varyingExpWeight_nonneg (V : ℝ → ℝ) (n j : ℕ) :
    0 ≤ gramSchmidtNormSq Set.univ (varyingExpWeight V n) j := by
  rw [gramSchmidtNormSq_eq]
  exact integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (varyingExpWeight_nonneg V n x)

private lemma varyingExpKernel_eq_sum_factor (V : ℝ → ℝ) (n : ℕ) (x y : ℝ) :
    varyingExpKernel V n x y =
      ∑ j ∈ range n,
        (Real.sqrt (varyingExpWeight V n x) *
            (gramSchmidtMonicPoly Set.univ (varyingExpWeight V n) j).eval x /
            Real.sqrt (gramSchmidtNormSq Set.univ (varyingExpWeight V n) j)) *
          (Real.sqrt (varyingExpWeight V n y) *
            (gramSchmidtMonicPoly Set.univ (varyingExpWeight V n) j).eval y /
            Real.sqrt (gramSchmidtNormSq Set.univ (varyingExpWeight V n) j)) := by
  rw [varyingExpKernel_def, christoffelDarbouxKernel_def,
    Real.sqrt_mul (varyingExpWeight_nonneg V n x), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set hj := gramSchmidtNormSq Set.univ (varyingExpWeight V n) j
  have hnn : 0 ≤ hj := gramSchmidtNormSq_varyingExpWeight_nonneg V n j
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · simp [← h0]
  · rw [div_mul_div_comm, Real.mul_self_sqrt hpos.le]; ring

/-- Unconditional diagonal nonnegativity `0 ≤ varyingExpKernel V n x x`. -/
theorem varyingExpKernel_diag_nonneg (V : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ varyingExpKernel V n x x := by
  rw [varyingExpKernel_eq_sum_factor]; exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Cauchy--Schwarz inequality for `varyingExpKernel`:
`|varyingExpKernel V n x y| ≤ √(varyingExpKernel V n x x * varyingExpKernel V n y y)`. -/
theorem abs_varyingExpKernel_le (V : ℝ → ℝ) (n : ℕ) (x y : ℝ) :
    |varyingExpKernel V n x y| ≤
      Real.sqrt (varyingExpKernel V n x x * varyingExpKernel V n y y) := by
  let a : ℕ → ℝ := fun j ↦ Real.sqrt (varyingExpWeight V n x) *
    (gramSchmidtMonicPoly Set.univ (varyingExpWeight V n) j).eval x /
    Real.sqrt (gramSchmidtNormSq Set.univ (varyingExpWeight V n) j)
  let b : ℕ → ℝ := fun j ↦ Real.sqrt (varyingExpWeight V n y) *
    (gramSchmidtMonicPoly Set.univ (varyingExpWeight V n) j).eval y /
    Real.sqrt (gramSchmidtNormSq Set.univ (varyingExpWeight V n) j)
  have hxx : varyingExpKernel V n x x = ∑ j ∈ range n, a j ^ 2 := by
    rw [varyingExpKernel_eq_sum_factor]; exact Finset.sum_congr rfl fun j _ ↦ (sq (a j)).symm
  have hyy : varyingExpKernel V n y y = ∑ j ∈ range n, b j ^ 2 := by
    rw [varyingExpKernel_eq_sum_factor]; exact Finset.sum_congr rfl fun j _ ↦ (sq (b j)).symm
  rw [varyingExpKernel_eq_sum_factor V n x y, hxx, hyy]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (range n) (fun j ↦ |a j|) (fun j ↦ |b j|)
  simp_rw [sq_abs] at hcs
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun j _ ↦ sq_nonneg (a j))] at hcs
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by simpa only [abs_mul] using hcs)

/-- Reproducing identity of `varyingExpKernel` against weighted polynomials of degree `< n`. -/
theorem integral_varyingExpKernel_mul_sqrt_eval {V : ℝ → ℝ}
    (hV : IsAdmissibleConfiningPotential V) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) {Q : ℝ[X]}
    (hQ : Q = 0 ∨ Q.natDegree < n) :
    ∫ y : ℝ, varyingExpKernel V n x y * (Real.sqrt (varyingExpWeight V n y) * Q.eval y) =
      Real.sqrt (varyingExpWeight V n x) * Q.eval x := by
  rcases hQ with rfl | hdeg
  · simp
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hO := isMonicOrthogonalOn_varyingExpWeight hV hn
  let P := gramSchmidtMonicPoly Set.univ (varyingExpWeight V (m + 1))
  let h := gramSchmidtNormSq Set.univ (varyingExpWeight V (m + 1))
  have hrew : (fun y : ℝ ↦
      varyingExpKernel V (m + 1) x y * (Real.sqrt (varyingExpWeight V (m + 1) y) * Q.eval y)) =
      fun y : ℝ ↦ ∑ j ∈ range (m + 1),
        (Real.sqrt (varyingExpWeight V (m + 1) x) * (P j).eval x / h j) *
          (Q.eval y * (P j).eval y * varyingExpWeight V (m + 1) y) := by
    ext y
    rw [varyingExpKernel_def, christoffelDarbouxKernel_def,
      Real.sqrt_mul (varyingExpWeight_nonneg V (m + 1) x), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsq := Real.mul_self_sqrt (varyingExpWeight_nonneg V (m + 1) y)
    dsimp only [P, h]
    linear_combination (Real.sqrt (varyingExpWeight V (m + 1) x) * (P j).eval x / h j) *
      (Q.eval y * (P j).eval y) * hsq
  rw [hrew, integral_finsetSum _ fun j _ ↦ by
    have hint := hO.integrableOn_eval_mul_eval_mul_weight Q (P j)
    rw [integrableOn_univ] at hint
    exact hint.const_mul _]
  simp_rw [integral_const_mul]
  have hproj := hO.eq_sum_proj Q m (Nat.lt_succ_iff.mp hdeg)
  symm
  conv_lhs => rw [hproj]
  simp only [eval_finsetSum, eval_mul, eval_C, Finset.mul_sum, setIntegral_univ]
  exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [P, h]; ring

/-- Reproducing projection idempotence of `varyingExpKernel` in `L^2(ℝ)`:
`∫ z, varyingExpKernel V n x z * varyingExpKernel V n z y = varyingExpKernel V n x y`. -/
theorem integral_varyingExpKernel_mul_self {V : ℝ → ℝ}
    (hV : IsAdmissibleConfiningPotential V) {n : ℕ} (hn : 1 ≤ n) (x y : ℝ) :
    ∫ z : ℝ, varyingExpKernel V n x z * varyingExpKernel V n z y = varyingExpKernel V n x y := by
  set P := gramSchmidtMonicPoly Set.univ (varyingExpWeight V n)
  set h := gramSchmidtNormSq Set.univ (varyingExpWeight V n)
  let Qy : ℝ[X] := ∑ j ∈ range n, C ((P j).eval y / h j) * P j
  have hQy_deg : Qy = 0 ∨ Qy.natDegree < n := by
    by_cases h0 : Qy = 0
    · exact Or.inl h0
    · refine Or.inr ((natDegree_sum_le (range n) _).trans_lt ?_)
      rw [Finset.fold_max_lt]
      refine ⟨by omega, fun j hj ↦ ?_⟩
      calc (C ((P j).eval y / h j) * P j).natDegree
          ≤ (C ((P j).eval y / h j)).natDegree + (P j).natDegree := natDegree_mul_le
        _ = j := by simp [P, gramSchmidtMonicPoly_natDegree]
        _ < n := Finset.mem_range.mp hj
  have heval : ∀ z : ℝ, Qy.eval z = christoffelDarbouxKernel P h n z y := fun z ↦ by
    simp only [Qy, christoffelDarbouxKernel_def, eval_finsetSum, eval_mul, eval_C]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hfun : (fun z : ℝ ↦ varyingExpKernel V n x z * varyingExpKernel V n z y) =
      fun z : ℝ ↦ Real.sqrt (varyingExpWeight V n y) *
        (varyingExpKernel V n x z * (Real.sqrt (varyingExpWeight V n z) * Qy.eval z)) := by
    ext z; rw [heval z, varyingExpKernel_def V n z y, Real.sqrt_mul (varyingExpWeight_nonneg V n z)]
    ring
  rw [hfun, integral_const_mul, integral_varyingExpKernel_mul_sqrt_eval hV hn x hQy_deg, heval x,
    varyingExpKernel_def, Real.sqrt_mul (varyingExpWeight_nonneg V n x)]
  ring

/-- Total diagonal trace identity: `∫ x, varyingExpKernel V n x x = n` for every `n : ℕ`. -/
theorem integral_varyingExpKernel_diag {V : ℝ → ℝ} (hV : IsAdmissibleConfiningPotential V)
    (n : ℕ) :
    ∫ x : ℝ, varyingExpKernel V n x x = (n : ℝ) := by
  cases n with
  | zero => simp
  | succ m =>
    have hO := isMonicOrthogonalOn_varyingExpWeight hV (Nat.succ_pos m)
    let P := gramSchmidtMonicPoly Set.univ (varyingExpWeight V (m + 1))
    let h := gramSchmidtNormSq Set.univ (varyingExpWeight V (m + 1))
    have hfun : (fun x : ℝ ↦ varyingExpKernel V (m + 1) x x) =
        fun x : ℝ ↦ ∑ j ∈ range (m + 1),
          (h j)⁻¹ * (((P j).eval x) ^ 2 * varyingExpWeight V (m + 1) x) := by
      ext x
      rw [varyingExpKernel_def, sqrt_varyingExpWeight_mul_self, christoffelDarbouxKernel_def,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [P, h]; rw [sq]; ring
    rw [hfun, integral_finsetSum _ fun j _ ↦ by
      have hint := hO.integrable j j
      rw [integrableOn_univ] at hint
      simpa only [sq] using hint.const_mul (h j)⁻¹]
    have hterm : ∀ j ∈ range (m + 1),
        ∫ x : ℝ, (h j)⁻¹ * (((P j).eval x) ^ 2 * varyingExpWeight V (m + 1) x) = 1 := fun j _ ↦ by
      rw [integral_const_mul, ← setIntegral_univ, hO.integral_sq_eq j,
        inv_mul_cancel₀ (hO.normSq_ne_zero j)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

end Polynomial

/-! ### Part 3: External-Field Equilibrium and the Gaussian--Semicircle Benchmark -/

namespace MeasureTheory

/-- A Borel measure `μ` on `ℝ` is a (regular) *external-field equilibrium measure* for `V : ℝ → ℝ`
if `μ` is a compactly supported probability measure with finite positive logarithmic energy and
admits a Robin constant `ℓ : ℝ` such that `2 U_*^μ(x) + V(x) ≥ ℓ` everywhere on `ℝ` and
`2 U_*^μ(x) + V(x) = ℓ` on `Measure.support μ`. -/
def IsExternalFieldEquilibrium (V : ℝ → ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
    (∃ R : ℝ, μ (Icc (-R) R)ᶜ = 0) ∧
    (∫⁻ p : ℝ × ℝ, extLogPosKernel (p.1 : ℂ) (p.2 : ℂ) ∂(μ.prod μ) < ⊤) ∧
    ∃ ℓ : ℝ,
      (∀ x : ℝ, (ℓ : EReal) ≤
        extLogPotential μ (x : ℂ) + extLogPotential μ (x : ℂ) + (V x : EReal)) ∧
      (∀ x ∈ μ.support,
        extLogPotential μ (x : ℂ) + extLogPotential μ (x : ℂ) + (V x : EReal) = (ℓ : EReal))

/-- Definitional unfolding of `MeasureTheory.IsExternalFieldEquilibrium`. -/
theorem isExternalFieldEquilibrium_def (V : ℝ → ℝ) (μ : Measure ℝ) :
    IsExternalFieldEquilibrium V μ =
      (IsProbabilityMeasure μ ∧
        (∃ R : ℝ, μ (Icc (-R) R)ᶜ = 0) ∧
        (∫⁻ p : ℝ × ℝ, extLogPosKernel (p.1 : ℂ) (p.2 : ℂ) ∂(μ.prod μ) < ⊤) ∧
        ∃ ℓ : ℝ,
          (∀ x : ℝ, (ℓ : EReal) ≤
            extLogPotential μ (x : ℂ) + extLogPotential μ (x : ℂ) + (V x : EReal)) ∧
          (∀ x ∈ μ.support,
            extLogPotential μ (x : ℂ) + extLogPotential μ (x : ℂ) + (V x : EReal) = (ℓ : EReal))) :=
  rfl

/-- Logical characterization of `MeasureTheory.IsExternalFieldEquilibrium`. -/
@[simp, grind =] theorem isExternalFieldEquilibrium_iff {V : ℝ → ℝ} {μ : Measure ℝ} :
    IsExternalFieldEquilibrium V μ ↔
      IsProbabilityMeasure μ ∧
        (∃ R : ℝ, μ (Icc (-R) R)ᶜ = 0) ∧
        (∫⁻ p : ℝ × ℝ, extLogPosKernel (p.1 : ℂ) (p.2 : ℂ) ∂(μ.prod μ) < ⊤) ∧
        ∃ ℓ : ℝ,
          (∀ x : ℝ, (ℓ : EReal) ≤
            extLogPotential μ (x : ℂ) + extLogPotential μ (x : ℂ) + (V x : EReal)) ∧
          (∀ x ∈ μ.support,
            extLogPotential μ (x : ℂ) + extLogPotential μ (x : ℂ) + (V x : EReal) = (ℓ : EReal)) :=
  Iff.rfl

private lemma eq_map_mul_of_R {μ : Measure ℝ} {R : ℝ} (hR : 0 < R) :
    (μ.map (fun x : ℝ ↦ x / R)).map (fun t : ℝ ↦ R * t) = μ := by
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have hid : (fun t : ℝ ↦ R * t) ∘ (fun x : ℝ ↦ x / R) = id := by
    ext x; dsimp only [Function.comp_apply, id_eq]; exact mul_div_cancel₀ x hR.ne'
  rw [hid, Measure.map_id]

private lemma ae_ne_of_le_smul_uniformMeasure {ν : Measure ℝ} {c : ℝ≥0}
    (hν : ν ≤ (c : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1) (r₀ : ℝ) :
    ∀ᵐ u : ℝ ∂ν, u ≠ r₀ := by
  have hac : ν ≪ volume := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_
    have h1 : ((c : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1) s = 0 := by
      rw [uniformMeasure_neg_one_one_eq_smul_Icc, smul_apply, smul_apply,
        Measure.restrict_apply hs, measure_mono_null Set.inter_subset_left hvol, smul_zero,
        smul_zero]
    exact le_antisymm ((hν s).trans h1.le) zero_le
  rw [ae_iff]
  simp only [Classical.not_not, Set.ofPred_eq_eq_singleton]
  exact hac (measure_singleton r₀)

private lemma ae_ofReal_ne_of_map_div_le {μ : Measure ℝ} {R : ℝ} {c : ℝ≥0} (hR : 0 < R)
    (hμ : μ.map (fun x : ℝ ↦ x / R) ≤ (c : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1) (x : ℝ) :
    ∀ᵐ t : ℝ ∂μ, (x : ℂ) ≠ (t : ℂ) := by
  have hmeas_s : MeasurableSet {t : ℝ | (t : ℂ) ≠ (x : ℂ)} :=
    (measurableSet_singleton (x : ℂ)).compl.preimage Complex.measurable_ofReal
  have hae : ∀ᵐ t : ℝ ∂μ, (t : ℂ) ≠ (x : ℂ) := by
    rw [← eq_map_mul_of_R (μ := μ) hR]
    refine (ae_map_iff (by fun_prop) hmeas_s).mpr ?_
    filter_upwards [ae_ne_of_le_smul_uniformMeasure hμ (x / R)] with u hu heq
    have hre : R * u = x := Complex.ofReal_injective heq
    exact hu (by field_simp [hR.ne']; linarith)
  filter_upwards [hae] with t ht using ht.symm

private lemma integrable_neg_log_of_map_div_le {μ : Measure ℝ} {R : ℝ} {c : ℝ≥0} (hR : 0 < R)
    [IsProbabilityMeasure μ]
    (hμ : μ.map (fun x : ℝ ↦ x / R) ≤ (c : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1) (x : ℝ) :
    Integrable (fun t : ℝ ↦ -Real.log ‖(x : ℂ) - (t : ℂ)‖) μ := by
  rw [← eq_map_mul_of_R (μ := μ) hR, integrable_map_measure
    ((by fun_prop : Measurable fun t : ℝ ↦ -Real.log ‖(x : ℂ) - (t : ℂ)‖).aestronglyMeasurable)
    (by fun_prop)]
  have hint' := integrable_neg_log_norm_sub_of_le_smul_uniformMeasure hμ ((x : ℂ) / (R : ℂ))
  refine ((integrable_const (-Real.log R)).add hint').congr ?_
  filter_upwards [ae_ne_of_le_smul_uniformMeasure hμ (x / R)] with u hu
  change -Real.log R + (-Real.log ‖(x : ℂ) / (R : ℂ) - (u : ℂ)‖) =
    -Real.log ‖(x : ℂ) - ((R * u : ℝ) : ℂ)‖
  have hsub_ne : x / R - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  have hfac : x - R * u = R * (x / R - u) := by field_simp [hR.ne']
  have hc1 : ‖(x : ℂ) / (R : ℂ) - (u : ℂ)‖ = |x / R - u| := by
    rw [← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hc2 : ‖(x : ℂ) - ((R * u : ℝ) : ℂ)‖ = |x - R * u| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hc1, hc2, hfac, abs_mul, abs_of_pos hR, Real.log_mul hR.ne' (abs_ne_zero.mpr hsub_ne)]
  ring

private lemma logPotential_map_div_eq {μ : Measure ℝ} {R : ℝ} (hR : 0 < R)
    [IsProbabilityMeasure μ] {c : ℝ≥0}
    (hμ : μ.map (fun x : ℝ ↦ x / R) ≤ (c : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1) (z : ℂ) :
    logPotential μ z = -Real.log R + logPotential (μ.map (fun x : ℝ ↦ x / R)) (z / (R : ℂ)) := by
  have hint := integrable_neg_log_norm_sub_of_le_smul_uniformMeasure hμ (z / (R : ℂ))
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hnorm_R : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  have hae_ne : ∀ᵐ u : ℝ ∂(μ.map (fun x : ℝ ↦ x / R)), z / (R : ℂ) - (u : ℂ) ≠ 0 := by
    by_cases him : (z / (R : ℂ)).im = 0
    · filter_upwards [ae_ne_of_le_smul_uniformMeasure hμ (z / (R : ℂ)).re] with u hu heq
      exact hu (by simpa using (congrArg Complex.re (sub_eq_zero.mp heq)).symm)
    · exact Eventually.of_forall fun u heq ↦
        him (by simpa using congrArg Complex.im (sub_eq_zero.mp heq))
  conv_lhs => rw [← eq_map_mul_of_R (μ := μ) hR, logPotential_def, integral_map (by fun_prop)
    ((by fun_prop : Measurable fun t : ℝ ↦ -Real.log ‖z - (t : ℂ)‖).aestronglyMeasurable)]
  have hae_eq : (fun u : ℝ ↦ -Real.log ‖z - ((R * u : ℝ) : ℂ)‖) =ᵐ[μ.map (fun x : ℝ ↦ x / R)]
      fun u : ℝ ↦ -Real.log R + (-Real.log ‖z / (R : ℂ) - (u : ℂ)‖) := by
    filter_upwards [hae_ne] with u hu
    have hfac : z - ((R * u : ℝ) : ℂ) = (R : ℂ) * (z / (R : ℂ) - (u : ℂ)) := by
      push_cast; field_simp [hR_ne]
    rw [hfac, norm_mul, hnorm_R, Real.log_mul hR.ne' (norm_ne_zero_iff.mpr hu)]; ring
  rw [integral_congr_ae hae_eq, integral_add (integrable_const _) hint, integral_const,
    probReal_univ, one_smul, logPotential_def]

/-- Variational minimality of an external-field equilibrium measure among probability measures
dominated by a rescaled uniform measure on `[-R, R]`. -/
theorem externalFieldEnergy_lt_of_isExternalFieldEquilibrium {V : ℝ → ℝ} (hV : Continuous V)
    {μ ν : Measure ℝ} {R : ℝ} {c₁ c₂ : ℝ≥0} (hR : 0 < R)
    (heq : IsExternalFieldEquilibrium V μ) [IsProbabilityMeasure ν]
    (hμ : μ.map (fun x : ℝ ↦ x / R) ≤ (c₁ : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1)
    (hν : ν.map (fun x : ℝ ↦ x / R) ≤ (c₂ : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1)
    (hne : μ ≠ ν) :
    logEnergy μ + ∫ x : ℝ, V x ∂μ < logEnergy ν + ∫ x : ℝ, V x ∂ν := by
  have : IsProbabilityMeasure μ := heq.1
  let μ' := μ.map (fun x : ℝ ↦ x / R)
  let ν' := ν.map (fun x : ℝ ↦ x / R)
  have hne' : μ' ≠ ν' := fun h ↦ hne (by
    rw [← eq_map_mul_of_R (μ := μ) hR, ← eq_map_mul_of_R (μ := ν) hR]
    exact congrArg (Measure.map fun t : ℝ ↦ R * t) h)
  have hpos_diff : 0 < logEnergy μ' + logEnergy ν' - 2 * logMutualEnergy μ' ν' :=
    logEnergy_add_sub_two_mul_pos hμ hν hne' (by simp)
  have hsupp_zero : ∀ {σ : Measure ℝ} {c : ℝ≥0},
      σ.map (fun x : ℝ ↦ x / R) ≤ (c : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1 →
      σ (Icc (-R) R)ᶜ = 0 := fun {σ c} hσ ↦ by
    have hc' := compl_Icc_eq_zero_of_le_smul_uniformMeasure hσ
    rw [Measure.map_apply (by fun_prop) measurableSet_Icc.compl] at hc'
    refine measure_mono_null (fun x hx ↦ ?_) hc'
    intro (hmem : x / R ∈ Icc (-1 : ℝ) 1)
    exact hx ⟨by have := (le_div_iff₀ hR).mp hmem.1; linarith,
      by have := (div_le_iff₀ hR).mp hmem.2; linarith⟩
  have hμR := hsupp_zero hμ
  have hνR := hsupp_zero hν
  have hint_on : ∀ {f : ℝ → ℝ} {σ : Measure ℝ} [IsFiniteMeasure σ],
      Continuous f → σ (Icc (-R) R)ᶜ = 0 → Integrable f σ := fun {f σ _} hf hσR ↦ by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-R) R) hf.continuousOn
    refine Integrable.of_bound hf.aestronglyMeasurable M ?_
    filter_upwards [mem_ae_iff.mpr hσR] with x hx using hM x hx
  have hcont_U : Continuous (fun x : ℝ ↦ logPotential μ (x : ℂ)) := by
    have hfun : (fun x : ℝ ↦ logPotential μ (x : ℂ)) =
        fun x : ℝ ↦ -Real.log R + logPotential μ' ((x : ℂ) / (R : ℂ)) :=
      funext fun x ↦ logPotential_map_div_eq hR hμ (x : ℂ)
    rw [hfun]
    exact continuous_const.add ((continuous_logPotential_of_le_smul_uniformMeasure hμ).comp
      (Complex.continuous_ofReal.div_const (R : ℂ)))
  have hmut : ∀ {σ : Measure ℝ} [IsProbabilityMeasure σ] {c : ℝ≥0}
      {τ : Measure ℝ} [IsProbabilityMeasure τ] {d : ℝ≥0},
      σ.map (fun x : ℝ ↦ x / R) ≤ (c : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1 →
      τ.map (fun x : ℝ ↦ x / R) ≤ (d : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1 →
      logMutualEnergy σ τ =
        -Real.log R + logMutualEnergy (σ.map (fun x : ℝ ↦ x / R)) (τ.map (fun x : ℝ ↦ x / R)) := by
    intro σ _ c τ _ d hσ hτ
    have hcont_τ : Continuous (fun x : ℝ ↦ logPotential τ (x : ℂ)) := by
      have hfun : (fun x : ℝ ↦ logPotential τ (x : ℂ)) =
          fun x : ℝ ↦ -Real.log R + logPotential (τ.map (fun y ↦ y / R)) ((x : ℂ) / (R : ℂ)) :=
        funext fun x ↦ logPotential_map_div_eq hR hτ (x : ℂ)
      rw [hfun]
      exact continuous_const.add ((continuous_logPotential_of_le_smul_uniformMeasure hτ).comp
        (Complex.continuous_ofReal.div_const (R : ℂ)))
    conv_lhs => rw [logMutualEnergy_def, ← eq_map_mul_of_R (μ := σ) hR,
      integral_map (by fun_prop) hcont_τ.aestronglyMeasurable]
    have hpt : ∀ u : ℝ,
        logPotential τ (((R * u : ℝ) : ℂ)) =
          -Real.log R + logPotential (τ.map (fun y ↦ y / R)) (u : ℂ) := fun u ↦ by
      rw [logPotential_map_div_eq hR hτ]
      have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      congr 2; push_cast; field_simp [hR_ne]
    simp_rw [hpt]
    rw [integral_add (integrable_const _)
      (integrable_logPotential_of_le_smul_uniformMeasure hσ hτ),
      integral_const, probReal_univ, one_smul, logMutualEnergy_def]
  have hE_μ : logEnergy μ = -Real.log R + logEnergy μ' := hmut hμ hμ
  have hE_ν : logEnergy ν = -Real.log R + logEnergy ν' := hmut hν hν
  have hM_νμ : logMutualEnergy ν μ = -Real.log R + logMutualEnergy ν' μ' := hmut hν hμ
  obtain ⟨ℓ, hge, heq_supp⟩ := heq.2.2.2
  have hext_eq : ∀ x : ℝ, extLogPotential μ (x : ℂ) = (logPotential μ (x : ℂ) : EReal) := fun x ↦
    extLogPotential_eq_coe_logPotential_of_integrable isCompact_Icc hμR
      (ae_ofReal_ne_of_map_div_le hR hμ x) (integrable_neg_log_of_map_div_le hR hμ x)
  have hge_real : ∀ x : ℝ, 0 ≤ 2 * logPotential μ (x : ℂ) + V x - ℓ := fun x ↦ by
    have h1 := hge x
    rw [hext_eq x, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1; linarith
  have heq_real : ∀ x ∈ μ.support, 2 * logPotential μ (x : ℂ) + V x - ℓ = 0 := fun x hx ↦ by
    have h1 := heq_supp x hx
    rw [hext_eq x, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h1; linarith
  have hint_U_μ := hint_on hcont_U hμR
  have hint_U_ν := hint_on hcont_U hνR
  have hint_ν_ge : 0 ≤ ∫ x : ℝ, (2 * logPotential μ (x : ℂ) + V x - ℓ) ∂ν :=
    integral_nonneg hge_real
  have hint_μ_eq : ∫ x : ℝ, (2 * logPotential μ (x : ℂ) + V x - ℓ) ∂μ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Measure.support_mem_ae] with x hx using heq_real x hx
  have hexp_ν : ∫ x : ℝ, (2 * logPotential μ (x : ℂ) + V x - ℓ) ∂ν =
      2 * logMutualEnergy ν μ + (∫ x : ℝ, V x ∂ν) - ℓ := by
    have h1 := integral_sub ((hint_U_ν.const_mul 2).add (hint_on hV hνR)) (integrable_const ℓ)
    have h2 := integral_add (hint_U_ν.const_mul 2) (hint_on hV hνR)
    dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2
    rw [h1, h2, integral_const_mul, integral_const, probReal_univ, one_smul, logMutualEnergy_def]
  have hexp_μ : ∫ x : ℝ, (2 * logPotential μ (x : ℂ) + V x - ℓ) ∂μ =
      2 * logEnergy μ + (∫ x : ℝ, V x ∂μ) - ℓ := by
    have h1 := integral_sub ((hint_U_μ.const_mul 2).add (hint_on hV hμR)) (integrable_const ℓ)
    have h2 := integral_add (hint_U_μ.const_mul 2) (hint_on hV hμR)
    dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2
    rw [h1, h2, integral_const_mul, integral_const, probReal_univ, one_smul, logEnergy_def,
      logMutualEnergy_def]
  have hcomm' : logMutualEnergy ν' μ' = logMutualEnergy μ' ν' := logMutualEnergy_comm hν hμ
  linarith

/-- Uniqueness of external-field equilibrium among measures dominated by a rescaled uniform
measure on `[-R, R]`. -/
theorem eq_of_isExternalFieldEquilibrium {V : ℝ → ℝ} (hV : Continuous V)
    {μ₁ μ₂ : Measure ℝ} {R : ℝ} {c₁ c₂ : ℝ≥0} (hR : 0 < R)
    (heq₁ : IsExternalFieldEquilibrium V μ₁) (heq₂ : IsExternalFieldEquilibrium V μ₂)
    (h₁ : μ₁.map (fun x : ℝ ↦ x / R) ≤ (c₁ : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1)
    (h₂ : μ₂.map (fun x : ℝ ↦ x / R) ≤ (c₂ : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1) :
    μ₁ = μ₂ := by
  by_contra hne
  have : IsProbabilityMeasure μ₁ := heq₁.1
  have : IsProbabilityMeasure μ₂ := heq₂.1
  linarith [externalFieldEnergy_lt_of_isExternalFieldEquilibrium hV hR heq₁ h₁ h₂ hne,
    externalFieldEnergy_lt_of_isExternalFieldEquilibrium hV hR heq₂ h₂ h₁ (Ne.symm hne)]

end MeasureTheory

namespace Polynomial

/-- The Gaussian confining potential `V(x) = x^2 / 2` is smooth (`C^∞`), real-analytic on `ℝ`,
strictly convex on `ℝ`, and an admissible confining potential. -/
theorem isAdmissibleConfiningPotential_half_sq :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ x ^ 2 / 2) ∧
      AnalyticOnNhd ℝ (fun x : ℝ ↦ x ^ 2 / 2) Set.univ ∧
      StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2 / 2) ∧
      IsAdmissibleConfiningPotential (fun x : ℝ ↦ x ^ 2 / 2) := by
  have hcd : ContDiff ℝ ⊤ (fun x : ℝ ↦ x ^ 2 / 2) := (contDiff_id.pow 2).div_const 2
  have hana : AnalyticOnNhd ℝ (fun x : ℝ ↦ x ^ 2 / 2) Set.univ :=
    (analyticOnNhd_id.pow 2).mul analyticOnNhd_const
  have hsc : StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2 / 2) := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    have hdiff : a * (x ^ 2 / 2) + b * (y ^ 2 / 2) - (a * x + b * y) ^ 2 / 2 =
        a * b * (x - y) ^ 2 / 2 := by rw [show b = 1 - a by linarith]; ring
    have hpos : 0 < a * b * (x - y) ^ 2 / 2 := by
      have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy; positivity
    dsimp only; simp only [smul_eq_mul]; linarith
  refine ⟨hcd, hana, hsc, hcd.continuous, tendsto_atTop.mpr fun B ↦ ?_⟩
  let R : ℝ := max (4 * max B 0) 1
  refine mem_cocompact.mpr ⟨Icc (-R) R, isCompact_Icc, fun x hx ↦ ?_⟩
  have habs : R < |x| := by by_contra hle; push Not at hle; exact hx (abs_le.mp hle)
  have hx1 : 1 < |x| := lt_of_le_of_lt (le_max_right _ _) habs
  have hx_pos : 0 < |x| := lt_trans zero_lt_one hx1
  have hlog_pos : 0 < Real.log (1 + x ^ 2) := Real.log_pos (by
    have hsq : 1 < |x| ^ 2 := by nlinarith
    rw [sq_abs] at hsq; linarith)
  have hlog_le : Real.log (1 + x ^ 2) ≤ 2 * |x| := by
    have h1 : Real.log (1 + x ^ 2) ≤ Real.log ((1 + |x|) ^ 2) :=
      Real.log_le_log (by positivity) (by rw [← sq_abs x]; nlinarith)
    rw [Real.log_pow, Nat.cast_ofNat] at h1
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + |x|)]
  calc B ≤ max B 0 := le_max_left B 0
    _ ≤ R / 4 := by have := le_max_left (4 * max B 0) 1; linarith
    _ ≤ |x| / 4 := by linarith
    _ = (|x| ^ 2 / 2) / (2 * |x|) := by field_simp [hx_pos.ne']; ring
    _ ≤ (x ^ 2 / 2) / Real.log (1 + x ^ 2) := by
        rw [sq_abs]; exact div_le_div_of_nonneg_left (by positivity) hlog_pos hlog_le

end Polynomial

namespace MeasureTheory

private lemma semicircleReal_compl_Icc_eq_zero :
    (semicircleReal 0 1) (Icc (-2 : ℝ) 2)ᶜ = 0 := by
  have h := Measure.measure_compl_support (μ := semicircleReal 0 1)
  rw [support_semicircleReal] at h; simpa using h

private lemma semicircleReal_map_div_two_le :
    (semicircleReal 0 1).map (fun x : ℝ ↦ x / 2) ≤
      (((4 / Real.pi).toNNReal : ℝ≥0∞)) • uniformMeasure (-1 : ℝ) 1 := by
  rw [semicircleReal_zero_one_eq_withDensity, Measure.le_iff]
  intro s hs
  rw [Measure.map_apply (by fun_prop) hs, withDensity_apply _ (hs.preimage (by fun_prop)),
    uniformMeasure_neg_one_one_eq_smul_Icc, smul_apply, smul_apply, Measure.restrict_apply hs]
  have hsupp : ∀ x : ℝ, x ∉ Icc (-2 : ℝ) 2 → stdSemicircleDensity x = 0 := fun x hx ↦ by
    rw [stdSemicircleDensity_def, Real.sqrt_eq_zero_of_nonpos, mul_zero]
    by_contra hpos; push Not at hpos; exact hx ⟨by nlinarith, by nlinarith⟩
  have hle_pt : ∀ x : ℝ,
      ((fun y : ℝ ↦ y / 2) ⁻¹' s).indicator
        (fun y ↦ ENNReal.ofReal (stdSemicircleDensity y)) x ≤
      ENNReal.ofReal (Real.pi⁻¹) *
        ((fun x : ℝ ↦ 2⁻¹ * x) ⁻¹' (s ∩ Icc (-1 : ℝ) 1)).indicator 1 x := fun x ↦ by
    by_cases hx_s : x / 2 ∈ s
    · by_cases hx2 : x ∈ Icc (-2 : ℝ) 2
      · have hmem : x ∈ (fun y : ℝ ↦ 2⁻¹ * y) ⁻¹' (s ∩ Icc (-1 : ℝ) 1) := by
          change 2⁻¹ * x ∈ s ∩ Icc (-1 : ℝ) 1
          rw [show 2⁻¹ * x = x / 2 by ring]
          exact ⟨hx_s, by linarith [hx2.1], by linarith [hx2.2]⟩
        have hxs' : x ∈ (fun y : ℝ ↦ y / 2) ⁻¹' s := hx_s
        rw [indicator_of_mem hxs', indicator_of_mem hmem, Pi.one_apply, mul_one]
        exact ENNReal.ofReal_le_ofReal (stdSemicircleDensity_le_inv_pi x)
      · simp [Set.mem_preimage, hx_s, hsupp x hx2]
    · simp [Set.mem_preimage, hx_s]
  have hmeas_pre : MeasurableSet ((fun x : ℝ ↦ 2⁻¹ * x) ⁻¹' (s ∩ Icc (-1 : ℝ) 1)) :=
    (hs.inter measurableSet_Icc).preimage (by fun_prop)
  rw [← lintegral_indicator (hs.preimage (by fun_prop))]
  calc ∫⁻ x, ((fun y : ℝ ↦ y / 2) ⁻¹' s).indicator
          (fun y ↦ ENNReal.ofReal (stdSemicircleDensity y)) x ∂volume
      ≤ ∫⁻ x, ENNReal.ofReal (Real.pi⁻¹) *
          ((fun x : ℝ ↦ 2⁻¹ * x) ⁻¹' (s ∩ Icc (-1 : ℝ) 1)).indicator 1 x ∂volume :=
        lintegral_mono hle_pt
    _ = ENNReal.ofReal (Real.pi⁻¹) *
          volume ((fun x : ℝ ↦ 2⁻¹ * x) ⁻¹' (s ∩ Icc (-1 : ℝ) 1)) := by
        rw [lintegral_const_mul _ (measurable_one.indicator hmeas_pre),
          lintegral_indicator_one hmeas_pre]
    _ = ENNReal.ofReal (Real.pi⁻¹) * (ENNReal.ofReal 2 * volume (s ∩ Icc (-1 : ℝ) 1)) := by
        rw [Real.volume_preimage_mul_left (inv_ne_zero two_ne_zero), inv_inv, abs_of_pos two_pos]
    _ = (((4 / Real.pi).toNNReal : ℝ≥0∞)) •
          ((2 : ℝ≥0∞)⁻¹ • volume (s ∩ Icc (-1 : ℝ) 1)) := by
        simp only [smul_eq_mul]
        rw [← mul_assoc, ← mul_assoc]; congr 1
        have hcoe : (((4 / Real.pi).toNNReal : ℝ≥0∞)) = ENNReal.ofReal (4 / Real.pi) := rfl
        have h2inv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ENNReal.ofReal_inv_of_pos two_pos]
        rw [hcoe, h2inv, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

private lemma norm_resolventTransform_semicircleReal_le_one {z : ℂ} (hz : 0 < z.im) :
    ‖resolventTransform (semicircleReal 0 1) z‖ ≤ 1 := by
  set m := resolventTransform (semicircleReal 0 1) z
  obtain ⟨hm_im, hm_quad⟩ := (eq_resolventTransform_semicircleReal_iff (a := 0) (v := 1) hz).mp rfl
  simp only [NNReal.coe_one, Complex.ofReal_one, one_mul, Complex.ofReal_zero, sub_zero] at hm_quad
  have hm_ne : m ≠ 0 := fun h0 ↦ by
    have : m * m + z * m + 1 = 0 := hm_quad
    rw [h0] at this; norm_num at this
  have hz_eq : z = -m - m⁻¹ := by
    have h2 : m + z = -1 / m := (eq_div_iff hm_ne).mpr (by linear_combination hm_quad)
    rw [neg_div, one_div] at h2; linear_combination h2
  have him_eq : z.im = m.im * ((Complex.normSq m)⁻¹ - 1) := by
    rw [hz_eq, Complex.sub_im, Complex.neg_im, Complex.inv_im]; ring
  have hpos_fac : 0 < (Complex.normSq m)⁻¹ - 1 := by
    by_contra hle; push Not at hle
    have : z.im ≤ 0 := by rw [him_eq]; exact mul_nonpos_of_nonneg_of_nonpos hm_im.le hle
    linarith
  have hns_pos : 0 < Complex.normSq m := Complex.normSq_pos.mpr hm_ne
  have hns_lt : Complex.normSq m < 1 := by
    have h2 : Complex.normSq m < Complex.normSq m * (Complex.normSq m)⁻¹ := by nlinarith
    rwa [mul_inv_cancel₀ hns_pos.ne'] at h2
  rw [Complex.normSq_eq_norm_sq] at hns_lt
  nlinarith [norm_nonneg m]

private lemma tendsto_re_resolventTransform_semicircle_Ioo {s : ℝ} (hs : s ∈ Ioo (-2 : ℝ) 2) :
    Tendsto (fun k : ℕ ↦
      (resolventTransform (semicircleReal 0 1)
        ((s : ℂ) + (((((k + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) * Complex.I)).re)
      atTop (𝓝 (-s / 2)) := by
  have hsq4s : 0 < Real.sqrt (4 - s ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hs.1, hs.2])
  let y : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ)⁻¹
  have hy_pos : ∀ k, 0 < y k := fun k ↦ by dsimp only [y]; positivity
  let z : ℕ → ℂ := fun k ↦ (s : ℂ) + (y k : ℂ) * Complex.I
  let w : ℕ → ℂ := fun k ↦ 2 * resolventTransform (semicircleReal 0 1) (z k) + z k
  have hw_sq : ∀ k, w k * w k = (z k) ^ 2 - 4 := fun k ↦ by
    have hz_im : 0 < (z k).im := by simp [z, hy_pos k]
    obtain ⟨_, hq⟩ := (eq_resolventTransform_semicircleReal_iff (a := 0) (v := 1) hz_im).mp rfl
    simp only [NNReal.coe_one, Complex.ofReal_one, one_mul, Complex.ofReal_zero, sub_zero] at hq
    dsimp only [w]; linear_combination 4 * hq
  have hw_re_le : ∀ k, |(w k).re| ≤ |s| * y k / Real.sqrt (4 - s ^ 2) := fun k ↦ by
    have hre := congrArg Complex.re (hw_sq k)
    have him := congrArg Complex.im (hw_sq k)
    have h4re : ((4 : ℂ)).re = 4 := by norm_num
    have h4im : ((4 : ℂ)).im = 0 := by norm_num
    simp only [z, sq, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, h4re, h4im, mul_zero, mul_one, add_zero, zero_add, sub_zero] at hre him
    have him_abs : Real.sqrt (4 - s ^ 2) ≤ |(w k).im| := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (w k).re, sq_nonneg (y k)])
    rw [le_div_iff₀ hsq4s]
    calc |(w k).re| * Real.sqrt (4 - s ^ 2)
        ≤ |(w k).re| * |(w k).im| := mul_le_mul_of_nonneg_left him_abs (abs_nonneg _)
      _ = |s| * y k := by
          rw [← abs_mul, show (w k).re * (w k).im = s * y k by linarith, abs_mul,
            abs_of_pos (hy_pos k)]
  have hy_tend : Tendsto y atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hw_re_zero : Tendsto (fun k ↦ (w k).re) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using (hy_tend.const_mul |s|).div_const (Real.sqrt (4 - s ^ 2)))
    rw [Real.norm_eq_abs]; exact hw_re_le k
  have hrel : ∀ k,
      (resolventTransform (semicircleReal 0 1) (z k)).re = ((w k).re - s) / 2 := fun k ↦ by
    have h2re : ((2 : ℂ)).re = 2 := by norm_num
    have h2im : ((2 : ℂ)).im = 0 := by norm_num
    have hw_re : (w k).re = 2 * (resolventTransform (semicircleReal 0 1) (z k)).re + s := by
      simp only [w, z, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, h2re, h2im]; ring
    linarith
  have ht : Tendsto (fun k ↦ ((w k).re - s) / 2) atTop (𝓝 (-s / 2)) := by
    convert (hw_re_zero.sub_const s).div_const 2 using 2; ring
  exact ht.congr fun k ↦ (hrel k).symm

private lemma re_resolventTransform_semicircle_eq {y : ℝ} (hy : 0 < y) (s : ℝ) :
    (resolventTransform (semicircleReal 0 1) ((s : ℂ) + (y : ℂ) * Complex.I)).re =
      ∫ t : ℝ, -(s - t) / ((s - t) ^ 2 + y ^ 2) ∂(semicircleReal 0 1) := by
  have hz : ((s : ℂ) + (y : ℂ) * Complex.I).im ≠ 0 := by simp [hy.ne']
  have hint := integrable_resolvent_of_im_ne_zero (μ := semicircleReal 0 1) hz
  rw [resolventTransform_apply]
  change Complex.reCLM (∫ t : ℝ, resolvent (R := ℝ) ((s : ℂ) + (y : ℂ) * Complex.I) t
      ∂(semicircleReal 0 1)) = _
  rw [← Complex.reCLM.integral_comp_comm hint]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only [Function.comp_apply, Complex.reCLM_apply]
  have hres : resolvent (R := ℝ) ((s : ℂ) + (y : ℂ) * Complex.I) t =
      ((t : ℂ) - ((s : ℂ) + (y : ℂ) * Complex.I))⁻¹ := by simp [resolvent, Ring.inverse_eq_inv']
  rw [hres, Complex.inv_re,
    show Complex.normSq ((t : ℂ) - ((s : ℂ) + (y : ℂ) * Complex.I)) = (s - t) ^ 2 + y ^ 2 by
      simp [Complex.normSq_apply]; ring]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, mul_zero]
  ring

private lemma hasDerivAt_logPotential_semicircle_shift {y : ℝ} (hy : 0 < y) (s : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ logPotential (semicircleReal 0 1) ((u : ℂ) + (y : ℂ) * Complex.I))
      (resolventTransform (semicircleReal 0 1) ((s : ℂ) + (y : ℂ) * Complex.I)).re s := by
  let F : ℝ → ℝ → ℝ := fun u t ↦ -(1 / 2 : ℝ) * Real.log ((u - t) ^ 2 + y ^ 2)
  let F' : ℝ → ℝ → ℝ := fun u t ↦ -(u - t) / ((u - t) ^ 2 + y ^ 2)
  have hF_eq : ∀ u : ℝ,
      logPotential (semicircleReal 0 1) ((u : ℂ) + (y : ℂ) * Complex.I) =
        ∫ t : ℝ, F u t ∂(semicircleReal 0 1) := fun u ↦ by
    rw [logPotential_def]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only [F]
    have hns : ‖((u : ℂ) + (y : ℂ) * Complex.I) - (t : ℂ)‖ ^ 2 = (u - t) ^ 2 + y ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply]; ring
    rw [← hns, Real.log_pow]; push_cast; ring
  have hF_deriv : ∀ u t : ℝ, HasDerivAt (fun v ↦ F v t) (F' u t) u := fun u t ↦ by
    have hd1 : HasDerivAt (fun v : ℝ ↦ (v - t) ^ 2 + y ^ 2) (2 * (u - t)) u := by
      simpa using (((hasDerivAt_id u).sub_const t).pow 2).add_const (y ^ 2)
    refine ((hd1.log (by positivity)).const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
    dsimp only [F']; have hne : (u - t) ^ 2 + y ^ 2 ≠ 0 := by positivity
    field_simp [hne]
  have hF'_bd : ∀ u t : ℝ, ‖F' u t‖ ≤ y⁻¹ := fun u t ↦ by
    dsimp only [F']
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by positivity : 0 < (u - t) ^ 2 + y ^ 2),
      div_le_iff₀ (by positivity)]
    have h2 : 2 * |u - t| * y ≤ (u - t) ^ 2 + y ^ 2 := by
      have : |u - t| ^ 2 = (u - t) ^ 2 := sq_abs _; nlinarith [sq_nonneg (|u - t| - y)]
    have hy_inv := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hy.le)
    have hcancel : y⁻¹ * (2 * |u - t| * y) = 2 * |u - t| := by field_simp [hy.ne']
    linarith [abs_nonneg (u - t)]
  have hF_cont : ∀ u : ℝ, Continuous (F u) := fun u ↦ by
    dsimp only [F]; exact continuous_const.mul (Continuous.log (by fun_prop) fun _ ↦ by positivity)
  have hF'_cont : ∀ u : ℝ, Continuous (F' u) := fun u ↦ by
    dsimp only [F']; exact Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity
  have hF_int : Integrable (F s) (semicircleReal 0 1) := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-2 : ℝ) 2)
      (hF_cont s).continuousOn
    refine Integrable.of_bound (hF_cont s).aestronglyMeasurable B ?_
    filter_upwards [mem_ae_iff.mpr semicircleReal_compl_Icc_eq_zero] with t ht using hB t ht
  obtain ⟨_, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (Metric.ball_mem_nhds s one_pos)
    (Eventually.of_forall fun u ↦ (hF_cont u).aestronglyMeasurable) hF_int
    (hF'_cont s).aestronglyMeasurable (Eventually.of_forall fun t u _ ↦ hF'_bd u t)
    (integrable_const y⁻¹) (Eventually.of_forall fun t u _ ↦ hF_deriv u t)
  simp_rw [← hF_eq] at hd
  exact hd.congr_deriv (re_resolventTransform_semicircle_eq hy s).symm

/-- The standard Wigner semicircle law `TauCeti.Probability.semicircleReal 0 1` is an
external-field equilibrium measure for the Gaussian confining potential `V(x) = x^2 / 2`. -/
theorem isExternalFieldEquilibrium_half_sq_semicircle :
    IsExternalFieldEquilibrium (fun x : ℝ ↦ x ^ 2 / 2) (semicircleReal 0 1) := by
  let μ := semicircleReal 0 1
  have hsupp : μ (Icc (-2 : ℝ) 2)ᶜ = 0 := semicircleReal_compl_Icc_eq_zero
  have hμ_le := semicircleReal_map_div_two_le
  have hcont_U : Continuous (logPotential μ) := by
    have hfun : logPotential μ =
        fun z : ℂ ↦ -Real.log 2 + logPotential (μ.map (fun x ↦ x / 2)) (z / 2) :=
      funext fun z ↦ logPotential_map_div_eq two_pos hμ_le z
    rw [hfun]
    exact continuous_const.add ((continuous_logPotential_of_le_smul_uniformMeasure hμ_le).comp
      (continuous_id.div_const (2 : ℂ)))
  have hnoatom := ae_ofReal_ne_of_map_div_le two_pos hμ_le
  have hint_log := integrable_neg_log_of_map_div_le two_pos hμ_le
  have hfin_pos : ∫⁻ p : ℝ × ℝ, extLogPosKernel (p.1 : ℂ) (p.2 : ℂ) ∂(μ.prod μ) < ⊤ := by
    have hmeas_K : Measurable (fun p : ℝ × ℝ ↦ extLogPosKernel (p.1 : ℂ) (p.2 : ℂ)) :=
      measurable_extLogPosKernel_prod.comp
        (Complex.measurable_ofReal.prodMap Complex.measurable_ofReal)
    rw [MeasureTheory.lintegral_prod _ hmeas_K.aemeasurable]
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-2 : ℝ) 2)
      (hcont_U.comp Complex.continuous_ofReal).continuousOn
    let M : ℝ := Real.log 4 + max B 0
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hle : ∀ᵐ x : ℝ ∂μ,
        ∫⁻ y : ℝ, extLogPosKernel (x : ℂ) (y : ℂ) ∂μ ≤ ENNReal.ofReal M := by
      filter_upwards [mem_ae_iff.mpr hsupp] with x hx
      have hae_y : (fun y : ℝ ↦ extLogPosKernel (x : ℂ) (y : ℂ)) =ᵐ[μ]
          fun y : ℝ ↦ ENNReal.ofReal (Real.posLog ‖(x : ℂ) - (y : ℂ)‖⁻¹) := by
        filter_upwards [hnoatom x] with y hy using extLogPosKernel_of_ne hy
      have hnonneg_y : ∀ᵐ y : ℝ ∂μ,
          0 ≤ Real.log 4 + (-Real.log ‖(x : ℂ) - (y : ℂ)‖) := by
        filter_upwards [mem_ae_iff.mpr hsupp, hnoatom x] with y hy hxy
        have hd_pos : 0 < ‖(x : ℂ) - (y : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        have hd_le : ‖(x : ℂ) - (y : ℂ)‖ ≤ 4 := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
        linarith [Real.log_le_log hd_pos hd_le]
      have hdom_y : ∀ᵐ y : ℝ ∂μ,
          ENNReal.ofReal (Real.posLog ‖(x : ℂ) - (y : ℂ)‖⁻¹) ≤
            ENNReal.ofReal (Real.log 4 + (-Real.log ‖(x : ℂ) - (y : ℂ)‖)) := by
        filter_upwards [hnonneg_y] with y hy_nn
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.posLog_apply, Real.log_inv]
        exact max_le (by linarith) (by linarith)
      calc ∫⁻ y : ℝ, extLogPosKernel (x : ℂ) (y : ℂ) ∂μ
          = ∫⁻ y : ℝ, ENNReal.ofReal (Real.posLog ‖(x : ℂ) - (y : ℂ)‖⁻¹) ∂μ :=
            lintegral_congr_ae hae_y
        _ ≤ ∫⁻ y : ℝ, ENNReal.ofReal (Real.log 4 + (-Real.log ‖(x : ℂ) - (y : ℂ)‖)) ∂μ :=
            lintegral_mono_ae hdom_y
        _ = ENNReal.ofReal (∫ y : ℝ, (Real.log 4 + (-Real.log ‖(x : ℂ) - (y : ℂ)‖)) ∂μ) :=
            (ofReal_integral_eq_lintegral_ofReal
              ((integrable_const _).add (hint_log x)) hnonneg_y).symm
        _ ≤ ENNReal.ofReal M := by
            rw [integral_add (integrable_const _) (hint_log x), integral_const, probReal_univ,
              one_smul, ← logPotential_def]
            refine ENNReal.ofReal_le_ofReal ?_
            have hBx : |logPotential μ (x : ℂ)| ≤ B := by
              simpa [Real.norm_eq_abs] using hB x hx
            linarith [le_abs_self (logPotential μ (x : ℂ)), le_max_left B 0]
    calc ∫⁻ x : ℝ, ∫⁻ y : ℝ, extLogPosKernel (x : ℂ) (y : ℂ) ∂μ ∂μ
        ≤ ∫⁻ _x : ℝ, ENNReal.ofReal M ∂μ := lintegral_mono_ae hle
      _ = ENNReal.ofReal M := by simp [μ]
      _ < ⊤ := ENNReal.ofReal_lt_top
  have heven : ∀ x : ℝ, logPotential μ ((-x : ℝ) : ℂ) = logPotential μ (x : ℂ) := fun x ↦ by
    have hneg_μ : μ.map Neg.neg = μ := by
      have h := map_affine_semicircleReal 0 0 (-1) 1
      simp only [mul_zero, add_zero] at h
      have hnn : Real.toNNReal ((-1 : ℝ) ^ 2) = 1 := by ext; simp
      rw [show (Neg.neg : ℝ → ℝ) = fun t ↦ 0 + (-1 : ℝ) * t by ext t; ring, h, hnn, one_mul]
    conv_lhs => rw [← hneg_μ, logPotential_def, integral_map (by fun_prop)
      ((by fun_prop :
        Measurable fun t : ℝ ↦ -Real.log ‖((-x : ℝ) : ℂ) - (t : ℂ)‖).aestronglyMeasurable)]
    rw [logPotential_def]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only; congr 2
    rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, ← abs_neg]
    congr 1; ring
  have hcont_re_shift : ∀ {y : ℝ}, 0 < y →
      Continuous (fun s : ℝ ↦ (resolventTransform μ ((s : ℂ) + (y : ℂ) * Complex.I)).re) :=
    fun {y} hy ↦ (continuous_of_dominated
      (F := fun s t ↦ -(s - t) / ((s - t) ^ 2 + y ^ 2))
      (fun s ↦ (Continuous.div (by fun_prop) (by fun_prop)
        fun _ ↦ by positivity).aestronglyMeasurable)
      (fun s ↦ Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_div, abs_neg,
          abs_of_pos (by positivity : 0 < (s - t) ^ 2 + y ^ 2), div_le_iff₀ (by positivity)]
        have h2 : 2 * |s - t| * y ≤ (s - t) ^ 2 + y ^ 2 := by
          have : |s - t| ^ 2 = (s - t) ^ 2 := sq_abs _; nlinarith [sq_nonneg (|s - t| - y)]
        have hy_inv := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hy.le)
        have hcancel : y⁻¹ * (2 * |s - t| * y) = 2 * |s - t| := by field_simp [hy.ne']
        linarith [abs_nonneg (s - t)])
      (integrable_const y⁻¹)
      (Eventually.of_forall fun t ↦ Continuous.div (by fun_prop) (by fun_prop)
        fun _ ↦ by positivity)).congr fun s ↦ (re_resolventTransform_semicircle_eq hy s).symm
  have hftc_shift : ∀ (a b y : ℝ), 0 < y →
      ∫ s in a..b, (resolventTransform μ ((s : ℂ) + (y : ℂ) * Complex.I)).re =
        logPotential μ ((b : ℂ) + (y : ℂ) * Complex.I) -
          logPotential μ ((a : ℂ) + (y : ℂ) * Complex.I) := fun a b y hy ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_logPotential_semicircle_shift hy s)
      ((hcont_re_shift hy).intervalIntegrable a b)
  let yk : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ)⁻¹
  have hyk_pos : ∀ k, 0 < yk k := fun k ↦ by dsimp only [yk]; positivity
  have hyk_zero : Tendsto yk atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hshift_tend : ∀ x : ℝ,
      Tendsto (fun k ↦ logPotential μ ((x : ℂ) + (yk k : ℂ) * Complex.I))
        atTop (𝓝 (logPotential μ (x : ℂ))) := fun x ↦ by
    have hz : Tendsto (fun k ↦ (x : ℂ) + (yk k : ℂ) * Complex.I) atTop (𝓝 (x : ℂ)) := by
      simpa using tendsto_const_nhds.add
        ((Complex.continuous_ofReal.tendsto 0).comp hyk_zero |>.mul_const Complex.I)
    exact (hcont_U.tendsto (x : ℂ)).comp hz
  have h_on_nonneg_two : ∀ x ∈ Icc (0 : ℝ) 2,
      logPotential μ (x : ℂ) - logPotential μ 0 = -x ^ 2 / 4 := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | _
    · simp
    have hlim_rhs : Tendsto
        (fun k ↦ logPotential μ ((x : ℂ) + (yk k : ℂ) * Complex.I) -
          logPotential μ ((0 : ℂ) + (yk k : ℂ) * Complex.I))
        atTop (𝓝 (logPotential μ (x : ℂ) - logPotential μ 0)) := by
      simpa using (hshift_tend x).sub (hshift_tend 0)
    have hae_lim : ∀ᵐ s : ℝ ∂volume, s ∈ Set.uIoc 0 x →
        Tendsto (fun k ↦ (resolventTransform μ ((s : ℂ) + (yk k : ℂ) * Complex.I)).re)
          atTop (𝓝 (-s / 2)) := by
      have hae_ne_x : ∀ᵐ s : ℝ ∂(volume : Measure ℝ), s ≠ x := by
        rw [ae_iff]; simp [Set.ofPred_eq_eq_singleton]
      filter_upwards [hae_ne_x] with s hs_ne hs_mem
      rw [Set.uIoc_of_le hx.1] at hs_mem
      have hs_lt : s < x := lt_of_le_of_ne hs_mem.2 hs_ne
      exact tendsto_re_resolventTransform_semicircle_Ioo
        ⟨by linarith [hs_mem.1], lt_of_lt_of_le hs_lt hx.2⟩
    have hlim_lhs : Tendsto
        (fun k ↦ ∫ s in (0 : ℝ)..x,
          (resolventTransform μ ((s : ℂ) + (yk k : ℂ) * Complex.I)).re)
        atTop (𝓝 (∫ s in (0 : ℝ)..x, (-s / 2))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (Eventually.of_forall fun k ↦ (hcont_re_shift (hyk_pos k)).aestronglyMeasurable)
        (Eventually.of_forall fun k ↦ Eventually.of_forall fun s _ ↦ ?_)
        intervalIntegrable_const hae_lim
      rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans
        (norm_resolventTransform_semicircleReal_le_one (by simp [hyk_pos k]))
    have hval : ∫ s in (0 : ℝ)..x, (-s / 2) = -x ^ 2 / 4 := by
      have hd : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ -u ^ 2 / 4) (-s / 2) s := fun s ↦ by
        convert ((hasDerivAt_pow 2 s).neg).div_const 4 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
        ((continuous_id.neg.div_const 2).intervalIntegrable 0 x)]; ring
    rw [← hval]
    exact tendsto_nhds_unique
      (hlim_rhs.congr fun k ↦ (hftc_shift 0 x (yk k) (hyk_pos k)).symm) hlim_lhs
  have h_gt_two : ∀ x : ℝ, 2 < x →
      -(x - 2) ≤ logPotential μ (x : ℂ) - logPotential μ ((2 : ℝ) : ℂ) := fun x hx ↦ by
    refine ge_of_tendsto ((hshift_tend x).sub (hshift_tend 2)) (Eventually.of_forall fun k ↦ ?_)
    rw [← hftc_shift 2 x (yk k) (hyk_pos k)]
    have hge_pt : ∀ s ∈ Icc (2 : ℝ) x,
        (-1 : ℝ) ≤ (resolventTransform μ ((s : ℂ) + (yk k : ℂ) * Complex.I)).re := fun s _ ↦ by
      have habs : |(resolventTransform μ ((s : ℂ) + (yk k : ℂ) * Complex.I)).re| ≤ 1 :=
        (Complex.abs_re_le_norm _).trans
          (norm_resolventTransform_semicircleReal_le_one (by simp [hyk_pos k]))
      linarith [(abs_le.mp habs).1]
    have hmono : ∫ _s in (2 : ℝ)..x, (-1 : ℝ) ≤
        ∫ s in (2 : ℝ)..x, (resolventTransform μ ((s : ℂ) + (yk k : ℂ) * Complex.I)).re :=
      intervalIntegral.integral_mono_on hx.le intervalIntegrable_const
        ((hcont_re_shift (hyk_pos k)).intervalIntegrable 2 x) hge_pt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono; linarith
  let ℓ : ℝ := 2 * logPotential μ 0
  have hext_eq : ∀ x : ℝ, extLogPotential μ (x : ℂ) = (logPotential μ (x : ℂ) : EReal) := fun x ↦
    extLogPotential_eq_coe_logPotential_of_integrable isCompact_Icc hsupp (hnoatom x) (hint_log x)
  have h_nonneg : ∀ x : ℝ, 0 ≤ x → ℓ ≤ 2 * logPotential μ (x : ℂ) + x ^ 2 / 2 := fun x hx0 ↦ by
    rcases le_or_gt x 2 with hx2 | hx2
    · have h := h_on_nonneg_two x ⟨hx0, hx2⟩; dsimp only [ℓ]; linarith
    · have h2 := h_on_nonneg_two 2 ⟨by norm_num, le_rfl⟩
      have hgt := h_gt_two x hx2
      dsimp only [ℓ]; nlinarith [sq_nonneg (x - 2)]
  refine ⟨inferInstance, ⟨2, hsupp⟩, hfin_pos, ℓ, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hext_eq x, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    rcases le_total 0 x with hx0 | hx0
    · linarith [h_nonneg x hx0]
    · have := h_nonneg (-x) (neg_nonneg.mpr hx0)
      rw [heven x] at this; linarith [show (-x) ^ 2 = x ^ 2 by ring]
  · rw [support_semicircleReal] at hx
    simp only [NNReal.coe_one, Real.sqrt_one, mul_one, zero_sub, zero_add] at hx
    rw [hext_eq x, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    rcases le_total 0 x with hx0 | hx0
    · have h := h_on_nonneg_two x ⟨hx0, hx.2⟩; dsimp only [ℓ]; linarith
    · have h := h_on_nonneg_two (-x) ⟨neg_nonneg.mpr hx0, by linarith [hx.1]⟩
      rw [heven x] at h; dsimp only [ℓ]; nlinarith

end MeasureTheory

/-! ### Part 4: Exact Gaussian--Hermite Kernel Bridge and Bulk / Soft-Edge Limits -/

namespace Polynomial

private def scaledProbHermitePoly (N j : ℕ) : ℝ[X] :=
  C ((Real.sqrt (N : ℝ))⁻¹ ^ j) *
    ((Polynomial.hermite j).map (Int.castRingHom ℝ)).comp (C (Real.sqrt (N : ℝ)) * X)

private lemma eval_scaledProbHermitePoly (N j : ℕ) (x : ℝ) :
    (scaledProbHermitePoly N j).eval x =
      (Real.sqrt (N : ℝ))⁻¹ ^ j * aeval (Real.sqrt (N : ℝ) * x) (Polynomial.hermite j) := by
  simp [scaledProbHermitePoly, eval_comp, aeval_def, eval₂_eq_eval_map]

private lemma isMonicOrthogonalOn_scaledProbHermitePoly {N : ℕ} (hN : 1 ≤ N) :
    IsMonicOrthogonalOn Set.univ (varyingExpWeight (fun x : ℝ ↦ x ^ 2 / 2) N)
      (scaledProbHermitePoly N)
      (fun j ↦
        (Real.sqrt (N : ℝ))⁻¹ ^ (2 * j + 1) * ((j.factorial : ℝ) * Real.sqrt (2 * Real.pi))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hV := isAdmissibleConfiningPotential_half_sq.2.2.2
  have hmonic_deg : ∀ j : ℕ,
      (scaledProbHermitePoly N j).Monic ∧ (scaledProbHermitePoly N j).natDegree = j := fun j ↦ by
    have hmH : ((Polynomial.hermite j).map (Int.castRingHom ℝ)).Monic :=
      (Polynomial.hermite_monic j).map _
    have hdH : ((Polynomial.hermite j).map (Int.castRingHom ℝ)).natDegree = j := by
      rw [(Polynomial.hermite_monic j).natDegree_map, Polynomial.natDegree_hermite]
    have hcomp_deg :
        (((Polynomial.hermite j).map (Int.castRingHom ℝ)).comp
          (C (Real.sqrt (N : ℝ)) * X)).natDegree = j := by
      rw [natDegree_comp, hdH, natDegree_C_mul_X _ hsN.ne', mul_one]
    have hcomp_lc :
        (((Polynomial.hermite j).map (Int.castRingHom ℝ)).comp
          (C (Real.sqrt (N : ℝ)) * X)).leadingCoeff = (Real.sqrt (N : ℝ)) ^ j := by
      rw [leadingCoeff_comp (by rw [natDegree_C_mul_X _ hsN.ne']; exact one_ne_zero),
        hmH.leadingCoeff, one_mul, leadingCoeff_C_mul_X, hdH]
    have hdeg_full : (scaledProbHermitePoly N j).natDegree = j := by
      dsimp only [scaledProbHermitePoly]
      rw [natDegree_C_mul (pow_ne_zero j (inv_ne_zero hsN.ne')), hcomp_deg]
    exact ⟨by
      dsimp only [scaledProbHermitePoly]
      rw [Monic, leadingCoeff_mul, leadingCoeff_C, hcomp_lc, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero j hsN.ne')], hdeg_full⟩
  have hint_poly : ∀ Q : ℝ[X],
      IntegrableOn (fun x : ℝ ↦ Q.eval x * varyingExpWeight (fun y ↦ y ^ 2 / 2) N x) Set.univ := by
    intro Q; rw [integrableOn_univ]
    have hfun : (fun x : ℝ ↦ Q.eval x * varyingExpWeight (fun y ↦ y ^ 2 / 2) N x) =
        fun x : ℝ ↦ ∑ k ∈ range (Q.natDegree + 1),
          Q.coeff k * (x ^ k * varyingExpWeight (fun y ↦ y ^ 2 / 2) N x) := by
      ext x; rw [Q.eval_eq_sum_range, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfun]
    exact integrable_finsetSum _ fun k _ ↦
      (integrable_pow_mul_varyingExpWeight hV hN k).const_mul _
  refine
    { monic := fun j ↦ (hmonic_deg j).1
      natDegree := fun j ↦ (hmonic_deg j).2
      integrable := fun m k ↦ by
        simpa only [eval_mul] using
          hint_poly (scaledProbHermitePoly N m * scaledProbHermitePoly N k)
      integrable_mul_x := fun m k ↦ by
        refine (hint_poly (X * scaledProbHermitePoly N m * scaledProbHermitePoly N k)).congr_fun
          (fun x _ ↦ ?_) MeasurableSet.univ
        simp only [eval_mul, eval_X]
      normSq_pos := fun j ↦ by positivity
      ortho := fun m k ↦ ?_ }
  rw [setIntegral_univ]
  have hrew : (fun x : ℝ ↦ (scaledProbHermitePoly N m).eval x *
      (scaledProbHermitePoly N k).eval x * varyingExpWeight (fun y ↦ y ^ 2 / 2) N x) =
      fun x : ℝ ↦ ((Real.sqrt (N : ℝ))⁻¹ ^ m * (Real.sqrt (N : ℝ))⁻¹ ^ k) *
        (aeval (Real.sqrt (N : ℝ) * x) (Polynomial.hermite m) *
          aeval (Real.sqrt (N : ℝ) * x) (Polynomial.hermite k) *
          Real.exp (-((Real.sqrt (N : ℝ) * x) ^ 2 / 2))) := by
    ext x
    rw [eval_scaledProbHermitePoly, eval_scaledProbHermitePoly, varyingExpWeight_def]
    have hexp_eq : -(N : ℝ) * (x ^ 2 / 2) = -((Real.sqrt (N : ℝ) * x) ^ 2 / 2) := by
      rw [mul_pow, Real.sq_sqrt hNpos.le]; ring
    rw [hexp_eq]; ring
  rw [hrew, integral_const_mul,
    Measure.integral_comp_mul_left (fun t : ℝ ↦ aeval t (Polynomial.hermite m) *
      aeval t (Polynomial.hermite k) * Real.exp (-(t ^ 2 / 2))) (Real.sqrt (N : ℝ)),
    abs_inv, abs_of_pos hsN, smul_eq_mul, TauCeti.integral_hermite_mul_hermite_mul_gaussian]
  split_ifs with hmk
  · subst hmk
    have hp : (Real.sqrt (N : ℝ))⁻¹ ^ m * (Real.sqrt (N : ℝ))⁻¹ ^ m * (Real.sqrt (N : ℝ))⁻¹ =
        (Real.sqrt (N : ℝ))⁻¹ ^ (2 * m + 1) := by rw [← pow_add, ← two_mul, ← pow_succ]
    linarith [congrArg (· * ((m.factorial : ℝ) * Real.sqrt (2 * Real.pi))) hp]
  · simp

/-- Exact identity between `varyingExpKernel (fun x ↦ x ^ 2 / 2) N` and the rescaled GUE Hermite
correlation kernel `ProbabilityTheory.hermiteKernel N`:
`k_N(x, y) = √(N / 2) * hermiteKernel N (√(N / 2) * x) (√(N / 2) * y)` for all `N ≥ 1`. -/
theorem varyingExpKernel_half_sq_eq_hermiteKernel {N : ℕ} (hN : 1 ≤ N) (x y : ℝ) :
    varyingExpKernel (fun t : ℝ ↦ t ^ 2 / 2) N x y =
      Real.sqrt ((N : ℝ) / 2) *
        hermiteKernel N (Real.sqrt ((N : ℝ) / 2) * x) (Real.sqrt ((N : ℝ) / 2) * y) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  obtain ⟨hP_eq, hh_eq⟩ := (isMonicOrthogonalOn_varyingExpWeight
    isAdmissibleConfiningPotential_half_sq.2.2.2 hN).eq_of_isMonicOrthogonalOn
      (isMonicOrthogonalOn_scaledProbHermitePoly hN)
  rw [varyingExpKernel_def, hP_eq, hh_eq, hermiteKernel_def, christoffelDarbouxKernel_def,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eval_scaledProbHermitePoly, eval_scaledProbHermitePoly, TauCeti.hermiteFunction_def,
    TauCeti.hermiteFunction_def, varyingExpWeight_def, varyingExpWeight_def]
  have harg : ∀ z : ℝ, Real.sqrt ((N : ℝ) / 2) * z * Real.sqrt 2 = Real.sqrt (N : ℝ) * z := by
    intro z; rw [Real.sqrt_div hNpos.le]; field_simp [hs2.ne']
  rw [harg x, harg y]
  have hexp_half : ∀ z : ℝ,
      Real.sqrt (Real.exp (-(N : ℝ) * (z ^ 2 / 2))) =
        Real.exp (-((Real.sqrt ((N : ℝ) / 2) * z) ^ 2 / 2)) := fun z ↦ by
    refine (Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
    rw [← Real.exp_nat_mul, mul_pow, Real.sq_sqrt (by positivity)]
    congr 1; push_cast; ring
  rw [Real.sqrt_mul (Real.exp_pos _).le, hexp_half x, hexp_half y]
  have hden := Real.mul_self_sqrt (by positivity : 0 ≤ (j.factorial : ℝ) * Real.sqrt Real.pi)
  have hden_ne := TauCeti.sqrt_factorial_mul_sqrt_pi_ne_zero j
  have hpow : (Real.sqrt (N : ℝ))⁻¹ ^ (2 * j + 1) =
      (Real.sqrt (N : ℝ))⁻¹ ^ j * (Real.sqrt (N : ℝ))⁻¹ ^ j * (Real.sqrt (N : ℝ))⁻¹ := by
    rw [← pow_add, ← two_mul, ← pow_succ]
  rw [Real.sqrt_div hNpos.le, Real.sqrt_mul two_pos.le Real.pi, hpow]
  have hfac_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hspi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsN.ne', hs2.ne', hden_ne, hfac_ne, hspi_ne]
  rw [sq, hden]; ring

/-- **Bulk Dyson sine-kernel universality for the Gaussian varying weight `V(x) = x^2 / 2`**:
around every bulk point `xStar ∈ (-2, 2)`, the bulk-rescaled kernel converges uniformly on compact
subsets of `ℝ × ℝ` to `ProbabilityTheory.sineKernel`. -/
theorem tendstoUniformlyOn_varyingExpKernel_half_sq_sineKernel {xStar : ℝ}
    (hx : xStar ∈ Ioo (-2 : ℝ) 2) {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun (n : ℕ) (p : ℝ × ℝ) ↦
        (stdSemicircleDensity xStar * (n : ℝ))⁻¹ *
          varyingExpKernel (fun t : ℝ ↦ t ^ 2 / 2) n
            (xStar + p.1 / (stdSemicircleDensity xStar * (n : ℝ)))
            (xStar + p.2 / (stdSemicircleDensity xStar * (n : ℝ))))
      (Function.uncurry sineKernel) atTop K := by
  have hρ : 0 < stdSemicircleDensity xStar := stdSemicircleDensity_pos_iff.mpr hx
  have hunif := tendstoUniformlyOn_rescaledGueBulkKernel_sineKernel hx hK
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hunif ε hε)
  refine eventually_atTop.mpr ⟨N₀ + 1, fun n hn p hp ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  let N : ℕ := m + 1
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hsN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have heq : (stdSemicircleDensity xStar * (N : ℝ))⁻¹ *
      varyingExpKernel (fun t : ℝ ↦ t ^ 2 / 2) N
        (xStar + p.1 / (stdSemicircleDensity xStar * (N : ℝ)))
        (xStar + p.2 / (stdSemicircleDensity xStar * (N : ℝ))) =
      rescaledGueBulkKernel N xStar p.1 p.2 := by
    rw [varyingExpKernel_half_sq_eq_hermiteKernel (Nat.succ_pos m), rescaledGueBulkKernel_def]
    have hcoord : ∀ u : ℝ,
        Real.sqrt ((N : ℝ) / 2) * (xStar + u / (stdSemicircleDensity xStar * (N : ℝ))) =
          Real.sqrt ((N : ℝ) / 2) * xStar +
            u / (Real.sqrt (2 * (N : ℝ)) * stdSemicircleDensity xStar) := fun u ↦ by
      rw [mul_add]; congr 1
      rw [Real.sqrt_div hNpos.le, Real.sqrt_mul two_pos.le]
      field_simp [hρ.ne', hNpos.ne', hs2.ne', hsN.ne']
      rw [Real.sq_sqrt hNpos.le]; ring
    rw [hcoord p.1, hcoord p.2, ← mul_assoc]; congr 1
    rw [Real.sqrt_div hNpos.le, Real.sqrt_mul two_pos.le]
    field_simp [hρ.ne', hNpos.ne', hs2.ne', hsN.ne']
    rw [Real.sq_sqrt hNpos.le]
  rw [heq]; exact hN₀ m (by omega) p hp

/-- Square-root edge behavior of `stdSemicircleDensity` at the right soft edge `x⁺ = 2`:
`stdSemicircleDensity x / √(2 - x) → π⁻¹` as `x → 2⁻`, so `C = π⁻¹` and `(π C)^{2/3} = 1`. -/
theorem tendsto_stdSemicircleDensity_div_sqrt_two_sub :
    Tendsto (fun x : ℝ ↦ stdSemicircleDensity x / Real.sqrt (2 - x))
      (𝓝[<] (2 : ℝ)) (𝓝 (Real.pi⁻¹)) := by
  have hcont : Continuous (fun x : ℝ ↦ (2 * Real.pi)⁻¹ * Real.sqrt (2 + x)) := by fun_prop
  have hlim0 : Tendsto (fun x : ℝ ↦ (2 * Real.pi)⁻¹ * Real.sqrt (2 + x))
      (𝓝[<] (2 : ℝ)) (𝓝 (Real.pi⁻¹)) := by
    have hval : (2 * Real.pi)⁻¹ * Real.sqrt (2 + 2) = Real.pi⁻¹ := by
      rw [show (2 + 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
      field_simp [Real.pi_ne_zero]
    rw [← hval]; exact (hcont.tendsto 2).mono_left nhdsWithin_le_nhds
  refine hlim0.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3))]
    with x hx2 hx0
  have hpos2x : 0 < 2 - x := sub_pos.mpr hx2
  rw [stdSemicircleDensity_def, show 4 - x ^ 2 = (2 + x) * (2 - x) by ring,
    Real.sqrt_mul (by linarith [hx0.1])]
  field_simp [(Real.sqrt_pos.mpr hpos2x).ne']

/-- **Soft-edge Airy-kernel limit for the Gaussian varying weight `V(x) = x^2 / 2`** at `x⁺ = 2`
with the exact edge scaling constant `c = (π C)^{2/3} = (π · π⁻¹)^{2/3} = 1`. -/
theorem tendsto_varyingExpKernel_half_sq_airyKernel (u v : ℝ) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ ((2 : ℝ) / 3))⁻¹ *
        varyingExpKernel (fun t : ℝ ↦ t ^ 2 / 2) N
          (2 + u / (N : ℝ) ^ ((2 : ℝ) / 3)) (2 + v / (N : ℝ) ^ ((2 : ℝ) / 3)))
      atTop (𝓝 ((airyKernel (u : ℂ) (v : ℂ)).re)) := by
  have hAi_eq : airyEdgeKernel u v = (airyKernel (u : ℂ) (v : ℂ)).re := by
    change (∫ w in Set.Ioi (0 : ℝ), airyEdgeFunc (u + w) * airyEdgeFunc (v + w)) = _
    rw [re_gueAiryKern_eq_int_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    have heq : ∀ z : ℝ, airyEdgeFunc z = Real.airyAi z := fun z ↦ by
      rw [airyAi_eq_contourIntegral one_pos z]
      change (2 * Real.pi)⁻¹ * (∫ w : ℝ, Complex.exp
        (Complex.I * (((w : ℂ) + Complex.I) ^ 3 / 3 + (z : ℂ) * ((w : ℂ) + Complex.I)))).re = _
      simp [gueAiryContourInt_def]
    simp only [heq]
  rw [← hAi_eq]; refine (tendsto_rescaledHermiteKernel u v).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  rw [varyingExpKernel_half_sq_eq_hermiteKernel hN]
  change (1 / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))) *
      hermiteKernel N (gueEdgeScale N u) (gueEdgeScale N v) = _
  have hcoord : ∀ w : ℝ,
      Real.sqrt ((N : ℝ) / 2) * (2 + w / (N : ℝ) ^ ((2 : ℝ) / 3)) = gueEdgeScale N w := fun w ↦ by
    change _ = Real.sqrt (2 * (N : ℝ)) + w / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6))
    rw [mul_add]
    have h1 : Real.sqrt ((N : ℝ) / 2) * 2 = Real.sqrt (2 * (N : ℝ)) := by
      rw [Real.sqrt_div hNpos.le, Real.sqrt_mul two_pos.le]
      field_simp [hs2.ne']; rw [Real.sq_sqrt two_pos.le]
    have h2 : Real.sqrt ((N : ℝ) / 2) * (w / (N : ℝ) ^ ((2 : ℝ) / 3)) =
        w / (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 6)) := by
      rw [Real.sqrt_div hNpos.le, Real.sqrt_eq_rpow (N : ℝ),
        show (N : ℝ) ^ ((2 : ℝ) / 3) = (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 6) by
          rw [← Real.rpow_add hNpos]; congr 1; norm_num]
      have hp1 : (N : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
      have hp2 : (N : ℝ) ^ ((1 : ℝ) / 6) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
      field_simp [hs2.ne', hp1, hp2]
    rw [h1, h2]
  rw [hcoord u, hcoord v, ← mul_assoc]; congr 1
  rw [Real.sqrt_div hNpos.le, Real.sqrt_eq_rpow (N : ℝ),
    show (N : ℝ) ^ ((2 : ℝ) / 3) = (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 6) by
      rw [← Real.rpow_add hNpos]; congr 1; norm_num]
  have hp1 : (N : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
  have hp2 : (N : ℝ) ^ ((1 : ℝ) / 6) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
  field_simp [hs2.ne', hp1, hp2]

/-- Scaling-constant witness: replacing `c = (π C)^{2/3} = 1` with `c̃ = (π C / 2)^{2/3} = 2^{-2/3}`
at `(u, v) = (0, 0)` converges to `2^{2/3} K_{Airy}(0, 0) ≠ K_{Airy}(0, 0)`. -/
theorem tendsto_varyingExpKernel_half_sq_half_pi_scale_ne_airyKernel :
    let cTilde : ℝ := ((Real.pi / 2) * Real.pi⁻¹) ^ ((2 : ℝ) / 3)
    Tendsto (fun N : ℕ ↦ (cTilde * (N : ℝ) ^ ((2 : ℝ) / 3))⁻¹ *
        varyingExpKernel (fun t : ℝ ↦ t ^ 2 / 2) N
          (2 + 0 / (cTilde * (N : ℝ) ^ ((2 : ℝ) / 3)))
          (2 + 0 / (cTilde * (N : ℝ) ^ ((2 : ℝ) / 3))))
      atTop (𝓝 (cTilde⁻¹ * (airyKernel 0 0).re)) ∧
      cTilde⁻¹ * (airyKernel 0 0).re ≠ (airyKernel 0 0).re := by
  intro cTilde
  have hc_val : cTilde = (2⁻¹ : ℝ) ^ ((2 : ℝ) / 3) := by
    dsimp only [cTilde]; congr 1; field_simp [Real.pi_ne_zero]
  have hc_pos : 0 < cTilde := by rw [hc_val]; positivity
  have hc_lt_one : cTilde < 1 := by
    rw [hc_val]; exact Real.rpow_lt_one (by positivity) (by norm_num) (by norm_num)
  refine ⟨((tendsto_varyingExpKernel_half_sq_airyKernel 0 0).const_mul cTilde⁻¹).congr
    fun N ↦ ?_, ?_⟩
  · simp only [zero_div, mul_inv_rev]; ring
  · have hpos_K : 0 < (airyKernel (0 : ℂ) (0 : ℂ)).re := by
      simpa using re_airyKernel_diag_pos_of_nonpos (le_rfl : (0 : ℝ) ≤ 0)
    have hinv_gt : 1 < cTilde⁻¹ := (one_lt_inv₀ hc_pos).mpr hc_lt_one
    intro heq; nlinarith

end Polynomial

end

