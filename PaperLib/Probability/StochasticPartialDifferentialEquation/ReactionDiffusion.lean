module

public import PaperLib.Probability.VariationalSPDE.Solution
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import PaperLib.Probability.VariationalSPDE.CylindricalWiener
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# One-Dimensional Dirichlet Reaction–Diffusion State Spaces, Dissipative Coefficients, and Solutions

Functional-analytic state spaces, contractive $L^2$ embedding, Dirichlet sine-series heat semigroup,
Nemytskii composition operators, dissipative polynomial-growth and local/global state-Lipschitz
coefficient predicates (following Cerrai, *Stochastic Reaction–Diffusion Systems*, 2003), damped
mild stochastic convolutions, weak mild solution predicates, and cubic FitzHugh–Nagumo /
Ginzburg–Landau and superlinear sharpness witnesses for 1D $r$-component stochastic
reaction–diffusion systems with homogeneous Dirichlet boundary conditions on $[0, 1]$, proved under
standard Lean axioms.

## Main declarations

- State spaces, $L^2$ embedding, Dirichlet heat semigroup, and Nemytskii operators:
  `ProbabilityTheory.RDStateSpace`, `ProbabilityTheory.RDL2Space`,
  `ProbabilityTheory.norm_rdStateSpace_eq`, `ProbabilityTheory.completeSpace_rdStateSpace`,
  `ProbabilityTheory.secondCountableTopology_rdStateSpace`,
  `ProbabilityTheory.separableSpace_rdStateSpace`, `ProbabilityTheory.rdEmbedL2`,
  `ProbabilityTheory.rdEmbedL2_ae_eq`, `ProbabilityTheory.norm_rdEmbedL2_apply_le`,
  `ProbabilityTheory.norm_rdEmbedL2_le`, `ProbabilityTheory.injective_rdEmbedL2`,
  `ProbabilityTheory.dirichletSineMode`, `ProbabilityTheory.integral_dirichletSineMode_mul`,
  `ProbabilityTheory.dirichletEigenvalue`, `ProbabilityTheory.dirichletHeatKernel`,
  `ProbabilityTheory.rdHeatSemigroup`, `ProbabilityTheory.rdHeatSemigroupMap`,
  `ProbabilityTheory.rdNemytskiiEval`, `ProbabilityTheory.rdNemytskiiMap`.
- Dissipative polynomial-growth and state-Lipschitz coefficient predicates:
  `ProbabilityTheory.IsDissipativePolyRDCoeffs`,
  `ProbabilityTheory.IsLocallyLipschitzRDCoeffs`,
  `ProbabilityTheory.IsGloballyLipschitzRDCoeffs`,
  `ProbabilityTheory.IsGloballyLipschitzRDCoeffs.isLocallyLipschitzRDCoeffs`.
- Mild stochastic convolutions, weak mild solutions, and cubic/sharpness witnesses:
  `ProbabilityTheory.memℓp_rdSineCouplingSeq`,
  `ProbabilityTheory.rdSineCouplingVec`,
  `ProbabilityTheory.IsReactionDiffusionMildConv`,
  `ProbabilityTheory.isReactionDiffusionMildConv_zero`,
  `ProbabilityTheory.isReactionDiffusionMildConv_sub`,
  `ProbabilityTheory.IsReactionDiffusionFeedbackSolution`,
  `ProbabilityTheory.continuous_sub_of_isReactionDiffusionFeedbackSolution`,
  `ProbabilityTheory.tendsto_rdExitProb_zero`,
  `ProbabilityTheory.IsReactionDiffusionMildSolution`,
  `ProbabilityTheory.exists_isDissipativePolyRDCoeffs_cubic`,
  `ProbabilityTheory.not_isDissipativePolyRDCoeffs_superlinear_pos`. -/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology lp

namespace ProbabilityTheory

/-! ### 1. 1D Dirichlet Reaction–Diffusion State Spaces, Embedding, and Heat Semigroup -/

section StateSpacesAndSemigroup

/-- Canonical Banach state space $H_0 = C([0, 1]; \mathbb{R}^r)$ with $\ell^2$-supremum norm. -/
abbrev RDStateSpace (r : ℕ) : Type := WithLp 2 (Fin r → C(unitInterval, ℝ))

/-- Canonical ambient Hilbert space $H = L^2([0, 1]; \mathbb{R}^r)$. -/
abbrev RDL2Space (r : ℕ) : Type :=
  Lp (EuclideanSpace ℝ (Fin r)) 2 (volume.restrict (Set.Icc (0 : ℝ) 1))

/-- Explicit $\ell^2$-product supremum norm formula on `RDStateSpace r`. -/
theorem norm_rdStateSpace_eq {r : ℕ} (x : RDStateSpace r) :
    ‖x‖ = (∑ i : Fin r, ‖x.ofLp i‖ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow]

/-- `RDStateSpace r` is a complete Banach space. -/
theorem completeSpace_rdStateSpace (r : ℕ) : CompleteSpace (RDStateSpace r) := inferInstance

/-- `RDStateSpace r` has second-countable topology. -/
theorem secondCountableTopology_rdStateSpace (r : ℕ) :
    SecondCountableTopology (RDStateSpace r) :=
  (PiLp.homeomorph 2 (fun _ : Fin r ↦ C(unitInterval, ℝ))).secondCountableTopology

/-- `RDStateSpace r` is a separable Banach space. -/
theorem separableSpace_rdStateSpace (r : ℕ) :
    TopologicalSpace.SeparableSpace (RDStateSpace r) := by
  have : SecondCountableTopology (RDStateSpace r) := secondCountableTopology_rdStateSpace r
  exact TopologicalSpace.SecondCountableTopology.to_separableSpace

private noncomputable def rdEmbedFun {r : ℕ} (x : RDStateSpace r) (ξ : ℝ) :
    EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 fun i : Fin r ↦ x.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)

private lemma continuous_rdEmbedFun {r : ℕ} (x : RDStateSpace r) : Continuous (rdEmbedFun x) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    (x.ofLp i).continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)))

private lemma norm_rdEmbedFun_le {r : ℕ} (x : RDStateSpace r) (ξ : ℝ) :
    ‖rdEmbedFun x ξ‖ ≤ ‖x‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg x) ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; exact Finset.sum_le_sum fun i _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm (x.ofLp i) _) 2

private lemma memLp_rdEmbedFun {r : ℕ} (x : RDStateSpace r) :
    MemLp (rdEmbedFun x) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have : Fact (volume (Set.Icc (0 : ℝ) 1) < ⊤) := ⟨by simp⟩
  exact MemLp.of_bound (continuous_rdEmbedFun x).aestronglyMeasurable ‖x‖
    (Filter.Eventually.of_forall (norm_rdEmbedFun_le x))

private lemma norm_toLp_rdEmbedFun_le {r : ℕ} (x : RDStateSpace r) :
    ‖(memLp_rdEmbedFun x).toLp (rdEmbedFun x)‖ ≤ ‖x‖ := by
  rw [Lp.norm_toLp]; refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg x)
    ((eLpNorm_le_of_ae_bound (continuous_rdEmbedFun x).aestronglyMeasurable
      (Filter.Eventually.of_forall (norm_rdEmbedFun_le x))).trans_eq ?_)
  rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp

/-- Continuous linear embedding
$C([0, 1]; \mathbb{R}^r) \hookrightarrow L^2([0, 1]; \mathbb{R}^r)$. -/
noncomputable def rdEmbedL2 (r : ℕ) : RDStateSpace r →L[ℝ] RDL2Space r :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ (memLp_rdEmbedFun x).toLp (rdEmbedFun x)
      map_add' := fun x y ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_rdEmbedFun (x + y)).coeFn_toLp,
          Lp.coeFn_add ((memLp_rdEmbedFun x).toLp _) ((memLp_rdEmbedFun y).toLp _),
          (memLp_rdEmbedFun x).coeFn_toLp, (memLp_rdEmbedFun y).coeFn_toLp] with ξ hxy hadd hx hy
        rw [hxy, hadd, Pi.add_apply, hx, hy]; ext i; simp [rdEmbedFun]
      map_smul' := fun c x ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_rdEmbedFun (c • x)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_rdEmbedFun x).toLp _),
          (memLp_rdEmbedFun x).coeFn_toLp] with ξ hcx hsmul hx
        rw [hcx, RingHom.id_apply, hsmul, Pi.smul_apply, hx]; ext i; simp [rdEmbedFun] }
    1 (fun x ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using norm_toLp_rdEmbedFun_le x)

/-- Almost-everywhere evaluation formula for `rdEmbedL2 r x` on $[0, 1]$. -/
theorem rdEmbedL2_ae_eq (r : ℕ) (x : RDStateSpace r) :
    (rdEmbedL2 r x : ℝ → EuclideanSpace ℝ (Fin r)) =ᶠ[ae (volume.restrict (Set.Icc (0 : ℝ) 1))]
      fun ξ ↦ WithLp.toLp 2 fun i : Fin r ↦ x.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) :=
  (memLp_rdEmbedFun x).coeFn_toLp

/-- Contractive norm bound `‖rdEmbedL2 r x‖ ≤ ‖x‖`. -/
theorem norm_rdEmbedL2_apply_le {r : ℕ} (x : RDStateSpace r) : ‖rdEmbedL2 r x‖ ≤ ‖x‖ :=
  norm_toLp_rdEmbedFun_le x

/-- Operator-norm bound `‖rdEmbedL2 r‖ ≤ 1`. -/
theorem norm_rdEmbedL2_le (r : ℕ) : ‖rdEmbedL2 r‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The embedding `rdEmbedL2 r : RDStateSpace r →L[ℝ] RDL2Space r` is injective. -/
theorem injective_rdEmbedL2 {r : ℕ} : Function.Injective (rdEmbedL2 r) := by
  intro x y hxy; have hcoe : (rdEmbedL2 r x : ℝ → EuclideanSpace ℝ (Fin r)) = rdEmbedL2 r y :=
    congr_arg (fun z : RDL2Space r ↦ (z : ℝ → EuclideanSpace ℝ (Fin r))) hxy
  have hae := (rdEmbedL2_ae_eq r x).symm.trans (hcoe ▸ rdEmbedL2_ae_eq r y)
  have heq_open : Set.EqOn (rdEmbedFun x) (rdEmbedFun y) (Set.Ioo (0 : ℝ) 1) :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hae)
      isOpen_Ioo (continuous_rdEmbedFun x).continuousOn (continuous_rdEmbedFun y).continuousOn
  have heq_closed : Set.EqOn (rdEmbedFun x) (rdEmbedFun y) (Set.Icc (0 : ℝ) 1) := by
    rw [← closure_Ioo (zero_ne_one' ℝ)]
    exact heq_open.closure (continuous_rdEmbedFun x) (continuous_rdEmbedFun y)
  ext i ξ; simpa [rdEmbedFun, Set.projIcc_of_mem zero_le_one ξ.2] using
    congr_fun (congr_arg WithLp.ofLp (heq_closed ξ.2)) i

/-- 1D Dirichlet sine eigenfunctions $e_k(\xi) = \sqrt{2} \sin((k + 1)\pi \xi)$ on $[0, 1]$. -/
noncomputable def dirichletSineMode (k : ℕ) (ξ : unitInterval) : ℝ :=
  Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * (ξ : ℝ))

theorem dirichletSineMode_def (k : ℕ) : dirichletSineMode k =
    fun ξ : unitInterval ↦ Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * (ξ : ℝ)) := by rfl

@[simp, grind =]
theorem dirichletSineMode_apply (k : ℕ) (ξ : unitInterval) :
    dirichletSineMode k ξ = Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * (ξ : ℝ)) := by rfl

/-- Homogeneous Dirichlet vanishing at $\xi = 0$. -/
theorem dirichletSineMode_zero_left (k : ℕ) : dirichletSineMode k 0 = 0 := by
  simp [dirichletSineMode]

/-- Homogeneous Dirichlet vanishing at $\xi = 1$. -/
theorem dirichletSineMode_one_left (k : ℕ) : dirichletSineMode k 1 = 0 := by
  rw [dirichletSineMode_apply, show ((k : ℝ) + 1) * Real.pi * ((1 : unitInterval) : ℝ) =
    ((k + 1 : ℤ) : ℝ) * Real.pi by push_cast; ring, Real.sin_int_mul_pi, mul_zero]

/-- Uniform pointwise bound `|dirichletSineMode k ξ| ≤ √2` on $[0, 1]$. -/
theorem abs_dirichletSineMode_le (k : ℕ) (ξ : unitInterval) :
    |dirichletSineMode k ξ| ≤ Real.sqrt 2 := by
  rw [dirichletSineMode_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_sin_le_one _)

/-- Continuity of `ξ ↦ dirichletSineMode k ξ` on `unitInterval`. -/
theorem continuous_dirichletSineMode (k : ℕ) : Continuous (dirichletSineMode k) :=
  continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val))

private lemma integral_cos_int_mul_pi (m : ℤ) :
    ∫ ξ in (0 : ℝ)..1, Real.cos ((m : ℝ) * Real.pi * ξ) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · simp [hm]
  · have hc_ne : (m : ℝ) * Real.pi ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_ne_zero
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun ξ : ℝ ↦ Real.sin ((m : ℝ) * Real.pi * ξ) / ((m : ℝ) * Real.pi))
          (Real.cos ((m : ℝ) * Real.pi * x)) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun ξ : ℝ ↦ (m : ℝ) * Real.pi * ξ) ((m : ℝ) * Real.pi) x := by
        simpa only [mul_one] using (hasDerivAt_id' x).const_mul ((m : ℝ) * Real.pi)
      have h2 := (Real.hasDerivAt_sin ((m : ℝ) * Real.pi * x)).comp x h1
      exact (h2.div_const ((m : ℝ) * Real.pi)).congr_deriv (mul_div_cancel_right₀ _ hc_ne)
    have hcont : Continuous (fun ξ : ℝ ↦ Real.cos ((m : ℝ) * Real.pi * ξ)) := by fun_prop
    simp only [hm, ↓reduceIte]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    simp [Real.sin_int_mul_pi]

/-- $L^2(0, 1)$-orthonormality of the 1D Dirichlet sine eigenbasis $\{e_j\}_{j \in \mathbb{N}}$. -/
theorem integral_dirichletSineMode_mul (j k : ℕ) :
    (∫ ξ in Ioo (0 : ℝ) 1,
      dirichletSineMode j (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
        dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)) =
      if j = k then 1 else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hcongr : ∫ ξ in (0 : ℝ)..1,
      dirichletSineMode j (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
        dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) =
      ∫ ξ in (0 : ℝ)..1,
        (Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * ξ) -
          Real.cos ((((j : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) * Real.pi * ξ)) := by
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le zero_le_one] at hξ
    have hcoe : ((Set.projIcc (0 : ℝ) 1 zero_le_one ξ : unitInterval) : ℝ) = ξ :=
      congr_arg Subtype.val (Set.projIcc_of_mem zero_le_one hξ)
    rw [dirichletSineMode_apply, dirichletSineMode_apply, hcoe]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have hdiff : (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * ξ =
        (((j : ℝ) + 1) * Real.pi * ξ) - (((k : ℝ) + 1) * Real.pi * ξ) := by push_cast; ring
    have hsum : (((j : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) * Real.pi * ξ =
        (((j : ℝ) + 1) * Real.pi * ξ) + (((k : ℝ) + 1) * Real.pi * ξ) := by push_cast; ring
    rw [hdiff, hsum, Real.cos_sub, Real.cos_add]
    calc (Real.sqrt 2 * Real.sin (((j : ℝ) + 1) * Real.pi * ξ)) *
            (Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * ξ))
        = (Real.sqrt 2 * Real.sqrt 2) * (Real.sin (((j : ℝ) + 1) * Real.pi * ξ) *
            Real.sin (((k : ℝ) + 1) * Real.pi * ξ)) := by ring
      _ = 2 * (Real.sin (((j : ℝ) + 1) * Real.pi * ξ) *
            Real.sin (((k : ℝ) + 1) * Real.pi * ξ)) := by rw [hsq]
      _ = _ := by ring
  have hc1 : Continuous (fun ξ : ℝ ↦ Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi * ξ)) :=
    by fun_prop
  have hc2 : Continuous (fun ξ : ℝ ↦
      Real.cos ((((j : ℤ) + (k : ℤ) + 2 : ℤ) : ℝ) * Real.pi * ξ)) := by fun_prop
  have hsum_ne : ((j : ℤ) + (k : ℤ) + 2 : ℤ) ≠ 0 := by omega
  rw [hcongr, intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1)
    (hc2.intervalIntegrable 0 1), integral_cos_int_mul_pi, integral_cos_int_mul_pi]
  simp only [hsum_ne, ↓reduceIte, sub_zero]
  by_cases hjk : j = k
  · simp [hjk]
  · have hdiff_ne : ((j : ℤ) - (k : ℤ)) ≠ 0 := by omega
    simp [hjk, hdiff_ne]

/-- 1D Dirichlet Laplacian eigenvalues $\lambda_k = ((k + 1)\pi)^2$. -/
noncomputable def dirichletEigenvalue (k : ℕ) : ℝ := (((k : ℝ) + 1) * Real.pi) ^ 2

theorem dirichletEigenvalue_def :
    dirichletEigenvalue = fun k : ℕ ↦ (((k : ℝ) + 1) * Real.pi) ^ 2 := by rfl

@[simp, grind =]
theorem dirichletEigenvalue_apply (k : ℕ) :
    dirichletEigenvalue k = (((k : ℝ) + 1) * Real.pi) ^ 2 := by rfl

/-- Strict positivity `0 < dirichletEigenvalue k` for all $k \in \mathbb{N}$. -/
theorem dirichletEigenvalue_pos (k : ℕ) : 0 < dirichletEigenvalue k := by
  rw [dirichletEigenvalue_apply]; exact pow_pos (mul_pos (by positivity) Real.pi_pos) 2

/-- 1D Dirichlet heat kernel
$G_D(t, \xi, \eta) = \sum_{k=0}^\infty e^{-\lambda_k t} e_k(\xi) e_k(\eta)$. -/
noncomputable def dirichletHeatKernel (t : ℝ) (ξ η : unitInterval) : ℝ :=
  ∑' k : ℕ, Real.exp (-dirichletEigenvalue k * t) * dirichletSineMode k ξ * dirichletSineMode k η

theorem dirichletHeatKernel_def (t : ℝ) (ξ η : unitInterval) : dirichletHeatKernel t ξ η =
    ∑' k : ℕ, Real.exp (-dirichletEigenvalue k * t) * dirichletSineMode k ξ *
      dirichletSineMode k η := by rfl

private lemma dirichletHeatKernel_term_bound {t : ℝ} (ht : 0 < t) (k : ℕ) (ξ η : unitInterval) :
    ‖Real.exp (-dirichletEigenvalue k * t) * dirichletSineMode k ξ * dirichletSineMode k η‖ ≤
      2 * (Real.exp (-(Real.pi ^ 2 * t))) ^ k := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hmode : |dirichletSineMode k ξ| * |dirichletSineMode k η| ≤ 2 :=
    (mul_le_mul (abs_dirichletSineMode_le k ξ) (abs_dirichletSineMode_le k η)
      (abs_nonneg _) (Real.sqrt_nonneg 2)).trans_eq (Real.mul_self_sqrt zero_le_two)
  have hexp : Real.exp (-dirichletEigenvalue k * t) ≤ (Real.exp (-(Real.pi ^ 2 * t))) ^ k := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp, dirichletEigenvalue_apply]
    have hk : (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    linarith [mul_le_mul_of_nonneg_right hk (mul_nonneg (sq_nonneg Real.pi) ht.le)]
  linarith [mul_le_mul hexp hmode (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)]

private lemma summable_dirichletHeatKernel_majorant {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℕ ↦ 2 * (Real.exp (-(Real.pi ^ 2 * t))) ^ k) :=
  Summable.mul_left 2 (summable_geometric_of_lt_one (Real.exp_nonneg _)
    (Real.exp_lt_one_iff.mpr (by linarith [mul_pos (sq_pos_of_pos Real.pi_pos) ht])))

/-- Uniform convergence on $[0, 1]^2$ of `dirichletHeatKernel t` for $t > 0$. -/
theorem tendstoUniformly_dirichletHeatKernel_of_pos {t : ℝ} (ht : 0 < t) :
    TendstoUniformly
      (fun (N : ℕ) (p : unitInterval × unitInterval) ↦ ∑ k ∈ Finset.range N,
        Real.exp (-dirichletEigenvalue k * t) * dirichletSineMode k p.1 * dirichletSineMode k p.2)
      (fun p : unitInterval × unitInterval ↦ dirichletHeatKernel t p.1 p.2) atTop :=
  tendstoUniformly_tsum_nat (summable_dirichletHeatKernel_majorant ht)
    fun k p ↦ dirichletHeatKernel_term_bound ht k p.1 p.2

/-- Joint spatial continuity of `(ξ, η) ↦ dirichletHeatKernel t ξ η` on $[0, 1]^2$ for $t > 0$. -/
theorem continuous_dirichletHeatKernel_of_pos {t : ℝ} (ht : 0 < t) :
    Continuous (fun p : unitInterval × unitInterval ↦ dirichletHeatKernel t p.1 p.2) :=
  continuous_tsum
    (fun k ↦ (continuous_const.mul ((continuous_dirichletSineMode k).comp continuous_fst)).mul
      ((continuous_dirichletSineMode k).comp continuous_snd))
    (summable_dirichletHeatKernel_majorant ht)
    (fun k p ↦ dirichletHeatKernel_term_bound ht k p.1 p.2)

/-- Homogeneous Dirichlet boundary condition `dirichletHeatKernel t 0 η = 0`. -/
@[simp, grind =]
theorem dirichletHeatKernel_zero_left (t : ℝ) (η : unitInterval) :
    dirichletHeatKernel t 0 η = 0 := by
  rw [dirichletHeatKernel_def]; simp_rw [dirichletSineMode_zero_left, mul_zero, zero_mul, tsum_zero]

/-- Homogeneous Dirichlet boundary condition `dirichletHeatKernel t 1 η = 0`. -/
@[simp, grind =]
theorem dirichletHeatKernel_one_left (t : ℝ) (η : unitInterval) :
    dirichletHeatKernel t 1 η = 0 := by
  rw [dirichletHeatKernel_def]; simp_rw [dirichletSineMode_one_left, mul_zero, zero_mul, tsum_zero]

private noncomputable def rdHeatSemigroupConst (t : ℝ) : ℝ :=
  if 0 < t then ∑' k : ℕ, 2 * (Real.exp (-(Real.pi ^ 2 * t))) ^ k else 1

private lemma rdHeatSemigroupConst_nonneg (t : ℝ) : 0 ≤ rdHeatSemigroupConst t := by
  dsimp [rdHeatSemigroupConst]; split_ifs
  · exact tsum_nonneg fun _ ↦ by positivity
  · exact zero_le_one

private lemma abs_dirichletHeatKernel_le_of_pos {t : ℝ} (ht : 0 < t) (ξ η : unitInterval) :
    |dirichletHeatKernel t ξ η| ≤ rdHeatSemigroupConst t := by
  simp only [rdHeatSemigroupConst, ht, ↓reduceIte, dirichletHeatKernel_def, ← Real.norm_eq_abs]
  have hs := (summable_dirichletHeatKernel_majorant ht).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun k ↦ dirichletHeatKernel_term_bound ht k ξ η)
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum
    (fun k ↦ dirichletHeatKernel_term_bound ht k ξ η) (summable_dirichletHeatKernel_majorant ht))

/-- Componentwise 1D Dirichlet heat semigroup action on `RDStateSpace r`. -/
noncomputable def rdHeatSemigroup (r : ℕ) (t : ℝ) (x : RDStateSpace r) (i : Fin r)
    (ξ : unitInterval) : ℝ :=
  if 0 < t then
    ∫ η in Ioo (0 : ℝ) 1, dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
      x.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one η)
  else x.ofLp i ξ

theorem rdHeatSemigroup_def (r : ℕ) (t : ℝ) (x : RDStateSpace r) (i : Fin r) (ξ : unitInterval) :
    rdHeatSemigroup r t x i ξ = if 0 < t then
      ∫ η in Ioo (0 : ℝ) 1, dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
        x.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one η)
    else x.ofLp i ξ := by rfl

private lemma continuous_rdHeatIntegrand {r : ℕ} {t : ℝ} (ht : 0 < t)
    (x : RDStateSpace r) (i : Fin r) (ξ : unitInterval) :
    Continuous (fun η : ℝ ↦ dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
      x.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one η)) :=
  ((continuous_dirichletHeatKernel_of_pos ht).comp (continuous_const.prodMk
    (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)))).mul
    ((x.ofLp i).continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)))

private lemma norm_rdHeatIntegrand_le {r : ℕ} {t : ℝ} (ht : 0 < t) (x : RDStateSpace r)
    (i : Fin r) (ξ : unitInterval) (η : ℝ) :
    ‖dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
        x.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one η)‖ ≤
      rdHeatSemigroupConst t * ‖x.ofLp i‖ := by
  rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (abs_dirichletHeatKernel_le_of_pos ht ξ _)
    (ContinuousMap.norm_coe_le_norm (x.ofLp i) _) (abs_nonneg _) (rdHeatSemigroupConst_nonneg t)

/-- Spatial continuity of `ξ ↦ rdHeatSemigroup r t x i ξ` on `unitInterval` for every `t : ℝ`. -/
theorem continuous_rdHeatSemigroup (r : ℕ) (t : ℝ) (x : RDStateSpace r) (i : Fin r) :
    Continuous (rdHeatSemigroup r t x i) := by
  by_cases ht : 0 < t
  · have : Fact (volume (Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp⟩
    rw [show rdHeatSemigroup r t x i = fun ξ : unitInterval ↦ ∫ η in Ioo (0 : ℝ) 1,
        dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
          x.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one η) by ext ξ; simp [rdHeatSemigroup_def, ht]]
    exact continuous_of_dominated (bound := fun _ : ℝ ↦ rdHeatSemigroupConst t * ‖x.ofLp i‖)
      (fun ξ ↦ (continuous_rdHeatIntegrand ht x i ξ).aestronglyMeasurable)
      (fun ξ ↦ Filter.Eventually.of_forall (norm_rdHeatIntegrand_le ht x i ξ)) (integrable_const _)
      (Filter.Eventually.of_forall fun _ ↦ ((continuous_dirichletHeatKernel_of_pos ht).comp
        (continuous_id.prodMk continuous_const)).mul continuous_const)
  · exact (by ext ξ; simp [rdHeatSemigroup_def, ht] : rdHeatSemigroup r t x i = x.ofLp i) ▸
      (x.ofLp i).continuous

private lemma integrableOn_rdHeatKernel_mul {r : ℕ} {t : ℝ} (ht : 0 < t)
    (x : RDStateSpace r) (i : Fin r) (ξ : unitInterval) :
    IntegrableOn (fun η : ℝ ↦ dirichletHeatKernel t ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
      x.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one η)) (Ioo (0 : ℝ) 1) := by
  have : Fact (volume (Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp⟩
  exact Integrable.mono' (integrable_const _)
    (continuous_rdHeatIntegrand ht x i ξ).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_rdHeatIntegrand_le ht x i ξ))

private lemma abs_rdHeatSemigroup_le {r : ℕ} (t : ℝ) (x : RDStateSpace r) (i : Fin r)
    (ξ : unitInterval) : |rdHeatSemigroup r t x i ξ| ≤ rdHeatSemigroupConst t * ‖x.ofLp i‖ := by
  by_cases ht : 0 < t
  · have : Fact (volume (Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp⟩
    simp only [rdHeatSemigroup_def, ht, ↓reduceIte, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const _)
      (Filter.Eventually.of_forall (norm_rdHeatIntegrand_le ht x i ξ))).trans_eq ?_
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo]; simp
  · simp only [rdHeatSemigroup_def, rdHeatSemigroupConst, ht, ↓reduceIte, one_mul]
    exact ContinuousMap.norm_coe_le_norm (x.ofLp i) ξ

/-- Continuous linear operator realization `RDStateSpace r →L[ℝ] RDStateSpace r` of the
1D Dirichlet heat semigroup at time `t : ℝ`. -/
noncomputable def rdHeatSemigroupMap (r : ℕ) (t : ℝ) : RDStateSpace r →L[ℝ] RDStateSpace r :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin r ↦
        ⟨rdHeatSemigroup r t x i, continuous_rdHeatSemigroup r t x i⟩
      map_add' := fun x y ↦ by
        ext i ξ; by_cases ht : 0 < t
        · simp only [ContinuousMap.coe_mk, WithLp.ofLp_add, Pi.add_apply,
            ContinuousMap.add_apply, rdHeatSemigroup_def, ht, ↓reduceIte, mul_add]
          exact integral_add (integrableOn_rdHeatKernel_mul ht x i ξ)
            (integrableOn_rdHeatKernel_mul ht y i ξ)
        · simp [rdHeatSemigroup_def, ht]
      map_smul' := fun c x ↦ by
        ext i ξ; by_cases ht : 0 < t
        · simp only [ContinuousMap.coe_mk, RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply,
            ContinuousMap.smul_apply, smul_eq_mul, rdHeatSemigroup_def, ht, ↓reduceIte]
          simp_rw [mul_left_comm _ c, integral_const_mul]
        · simp [rdHeatSemigroup_def, ht] }
    (rdHeatSemigroupConst t) (fun x ↦ by
      have hC := rdHeatSemigroupConst_nonneg t
      refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hC (norm_nonneg x)) ?_
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi : ‖(⟨rdHeatSemigroup r t x i, continuous_rdHeatSemigroup r t x i⟩ :
          C(unitInterval, ℝ))‖ ≤ rdHeatSemigroupConst t * ‖x.ofLp i‖ :=
        (ContinuousMap.norm_le _ (mul_nonneg hC (norm_nonneg _))).mpr (abs_rdHeatSemigroup_le t x i)
      exact (pow_le_pow_left₀ (norm_nonneg _) hi 2).trans_eq (mul_pow _ _ 2))

theorem rdHeatSemigroupMap_def (r : ℕ) (t : ℝ) (x : RDStateSpace r) :
    rdHeatSemigroupMap r t x = WithLp.toLp 2 fun i : Fin r ↦
      ⟨rdHeatSemigroup r t x i, continuous_rdHeatSemigroup r t x i⟩ := by rfl

@[simp, grind =]
theorem rdHeatSemigroupMap_apply (r : ℕ) (t : ℝ) (x : RDStateSpace r) (i : Fin r)
    (ξ : unitInterval) :
    (rdHeatSemigroupMap r t x).ofLp i ξ = rdHeatSemigroup r t x i ξ := by rfl

/-- Nonpositive-time identity `rdHeatSemigroupMap r t = id` for $t \le 0$. -/
theorem rdHeatSemigroupMap_of_nonpos {r : ℕ} {t : ℝ} (ht : t ≤ 0) :
    rdHeatSemigroupMap r t = ContinuousLinearMap.id ℝ (RDStateSpace r) := by
  ext x i ξ; simp [rdHeatSemigroup_def, not_lt.mpr ht]

/-- Initial-time identity `rdHeatSemigroupMap r 0 = id`. -/
@[simp, grind =]
theorem rdHeatSemigroupMap_zero (r : ℕ) :
    rdHeatSemigroupMap r 0 = ContinuousLinearMap.id ℝ (RDStateSpace r) :=
  rdHeatSemigroupMap_of_nonpos le_rfl

/-- Homogeneous Dirichlet vanishing of `rdHeatSemigroupMap r t x` at $\xi = 0$ for $t > 0$. -/
theorem rdHeatSemigroupMap_eval_zero_of_pos {r : ℕ} {t : ℝ} (ht : 0 < t)
    (x : RDStateSpace r) (i : Fin r) : (rdHeatSemigroupMap r t x).ofLp i 0 = 0 := by
  simp [rdHeatSemigroup_def, ht]

/-- Homogeneous Dirichlet vanishing of `rdHeatSemigroupMap r t x` at $\xi = 1$ for $t > 0$. -/
theorem rdHeatSemigroupMap_eval_one_of_pos {r : ℕ} {t : ℝ} (ht : 0 < t)
    (x : RDStateSpace r) (i : Fin r) : (rdHeatSemigroupMap r t x).ofLp i 1 = 0 := by
  simp [rdHeatSemigroup_def, ht]

/-- Pointwise evaluation of a Nemytskii coefficient `f` on `x : RDStateSpace r`. -/
noncomputable def rdNemytskiiEval {r : ℕ}
    (f : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ)
    (t : ℝ) (x : RDStateSpace r) (i : Fin r) (ξ : unitInterval) : ℝ :=
  f i t ξ (WithLp.toLp 2 fun j : Fin r ↦ x.ofLp j ξ)

theorem rdNemytskiiEval_def {r : ℕ} (f : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ)
    (t : ℝ) (x : RDStateSpace r) (i : Fin r) :
    rdNemytskiiEval f t x i = fun ξ ↦ f i t ξ (WithLp.toLp 2 fun j : Fin r ↦ x.ofLp j ξ) := by rfl

@[simp, grind =]
theorem rdNemytskiiEval_apply {r : ℕ} (f : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ)
    (t : ℝ) (x : RDStateSpace r) (i : Fin r) (ξ : unitInterval) :
    rdNemytskiiEval f t x i ξ = f i t ξ (WithLp.toLp 2 fun j : Fin r ↦ x.ofLp j ξ) := by rfl

/-- Spatial continuity of `ξ ↦ rdNemytskiiEval f t x i ξ` under joint continuity of `f i t`. -/
theorem continuous_rdNemytskiiEval {r : ℕ}
    {f : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ} {t : ℝ} {i : Fin r}
    (hf : Continuous fun p : unitInterval × EuclideanSpace ℝ (Fin r) ↦ f i t p.1 p.2)
    (x : RDStateSpace r) : Continuous (rdNemytskiiEval f t x i) :=
  hf.comp (continuous_id.prodMk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ (x.ofLp j).continuous)))

/-- Bundled Nemytskii operator `RDStateSpace r → RDStateSpace r` at time `t`. -/
noncomputable def rdNemytskiiMap {r : ℕ}
    (f : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ) (t : ℝ)
    (hf : ∀ i, Continuous fun p : unitInterval × EuclideanSpace ℝ (Fin r) ↦ f i t p.1 p.2)
    (x : RDStateSpace r) : RDStateSpace r :=
  WithLp.toLp 2 fun i : Fin r ↦ ⟨rdNemytskiiEval f t x i, continuous_rdNemytskiiEval (hf i) x⟩

theorem rdNemytskiiMap_def {r : ℕ} (f : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ)
    (t : ℝ)
    (hf : ∀ i, Continuous fun p : unitInterval × EuclideanSpace ℝ (Fin r) ↦ f i t p.1 p.2)
    (x : RDStateSpace r) : rdNemytskiiMap f t hf x = WithLp.toLp 2 fun i : Fin r ↦
      ⟨rdNemytskiiEval f t x i, continuous_rdNemytskiiEval (hf i) x⟩ := by rfl

@[simp, grind =]
theorem rdNemytskiiMap_apply {r : ℕ} (f : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ)
    (t : ℝ)
    (hf : ∀ i, Continuous fun p : unitInterval × EuclideanSpace ℝ (Fin r) ↦ f i t p.1 p.2)
    (x : RDStateSpace r) (i : Fin r) (ξ : unitInterval) :
    (rdNemytskiiMap f t hf x).ofLp i ξ = rdNemytskiiEval f t x i ξ := by rfl

/-- Norm bound `‖rdNemytskiiMap f t hf x‖ ≤ √r * M` from a pointwise bound `M ≥ 0`. -/
theorem norm_rdNemytskiiMap_le {r : ℕ}
    {f : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ} {t : ℝ}
    (hf : ∀ i, Continuous fun p : unitInterval × EuclideanSpace ℝ (Fin r) ↦ f i t p.1 p.2)
    {x : RDStateSpace r} {M : ℝ} (hM0 : 0 ≤ M)
    (hbound : ∀ (i : Fin r) (ξ : unitInterval), |rdNemytskiiEval f t x i ξ| ≤ M) :
    ‖rdNemytskiiMap f t hf x‖ ≤ Real.sqrt r * M := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) hM0) ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
  calc ∑ i : Fin r, ‖(rdNemytskiiMap f t hf x).ofLp i‖ ^ 2
      ≤ ∑ _i : Fin r, M ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _) ((ContinuousMap.norm_le _ hM0).mpr (hbound i)) 2
    _ = (r : ℝ) * M ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Polynomial-growth norm bound `‖rdNemytskiiMap f t hf x‖ ≤ √r * (C * (1 + ‖x‖ ^ m))`. -/
theorem norm_rdNemytskiiMap_le_of_polyGrowth {r : ℕ}
    {f : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ} {t C : ℝ} {m : ℕ}
    (hf : ∀ i, Continuous fun p : unitInterval × EuclideanSpace ℝ (Fin r) ↦ f i t p.1 p.2)
    (hC : 0 ≤ C) (hgrow : ∀ i ξ σ, |f i t ξ σ| ≤ C * (1 + ‖σ‖ ^ m)) (x : RDStateSpace r) :
    ‖rdNemytskiiMap f t hf x‖ ≤ Real.sqrt r * (C * (1 + ‖x‖ ^ m)) := by
  refine norm_rdNemytskiiMap_le hf (mul_nonneg hC (by positivity)) fun i ξ ↦ ?_
  have hslice : ‖(WithLp.toLp 2 fun j : Fin r ↦ x.ofLp j ξ : EuclideanSpace ℝ (Fin r))‖ ≤ ‖x‖ := by
    simpa [rdEmbedFun, Set.projIcc_of_mem zero_le_one ξ.2] using norm_rdEmbedFun_le x (ξ : ℝ)
  exact (hgrow i ξ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hslice m) 1) hC)

end StateSpacesAndSemigroup

/-! ### 2. Dissipative Polynomial-Growth and State-Lipschitz Coefficient Predicates -/

section CoefficientPredicates

/-- Dissipative polynomial-growth reaction–diffusion coefficient hypotheses (Cerrai, 2003) for a
1D $r$-component Dirichlet reaction–diffusion SPDE: bounded diffusion $|g_i| \le C_2$, additive
drift decomposition $f_i(t, \xi, \sigma) = h_i(t, \xi, \sigma) + k_i(t, \xi, \sigma_i)$ into a
linear-growth cross-coupling $h_i$ and a degree-$m$ polynomial-growth self-reaction $k_i$ with
one-sided dissipative difference-quotient bound $< C_5$, together with joint Borel measurability
and positive-time joint spatial-state continuity. -/
def IsDissipativePolyRDCoeffs {r : ℕ}
    (f g h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ)
    (k : Fin r → ℝ → unitInterval → ℝ → ℝ)
    (C₂ C₃ C₄ : ℝ) (m : ℕ) (C₅ : ℝ) : Prop :=
  0 < r ∧ 0 < C₂ ∧ 0 < C₃ ∧ 0 < C₄ ∧ 1 ≤ m ∧ 0 < C₅ ∧
    (∀ i, Measurable fun p : ℝ × unitInterval × EuclideanSpace ℝ (Fin r) ↦ h i p.1 p.2.1 p.2.2) ∧
    (∀ i, Measurable fun p : ℝ × unitInterval × ℝ ↦ k i p.1 p.2.1 p.2.2) ∧
    (∀ i, Measurable fun p : ℝ × unitInterval × EuclideanSpace ℝ (Fin r) ↦ g i p.1 p.2.1 p.2.2) ∧
    (∀ i, ∀ t > 0, Continuous fun p : unitInterval × EuclideanSpace ℝ (Fin r) ↦ h i t p.1 p.2) ∧
    (∀ i, ∀ t > 0, Continuous fun p : unitInterval × ℝ ↦ k i t p.1 p.2) ∧
    (∀ i, ∀ t > 0, Continuous fun p : unitInterval × EuclideanSpace ℝ (Fin r) ↦ g i t p.1 p.2) ∧
    (∀ i t ξ σ, 0 < t → |g i t ξ σ| ≤ C₂) ∧
    (∀ i t ξ (σ : EuclideanSpace ℝ (Fin r)), f i t ξ σ = h i t ξ σ + k i t ξ (σ.ofLp i)) ∧
    (∀ i t ξ σ, 0 < t → |h i t ξ σ| ≤ C₃ * (1 + ‖σ‖)) ∧
    (∀ i t ξ (σ : EuclideanSpace ℝ (Fin r)), 0 < t → |k i t ξ (σ.ofLp i)| ≤ C₄ * (1 + ‖σ‖ ^ m)) ∧
    (∀ i t ξ a b, 0 < t → ∃ lam : ℝ, lam < C₅ ∧ k i t ξ a - k i t ξ b = lam * (a - b))

theorem isDissipativePolyRDCoeffs_def {r : ℕ}
    (f g h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ)
    (k : Fin r → ℝ → unitInterval → ℝ → ℝ) (C₂ C₃ C₄ : ℝ) (m : ℕ) (C₅ : ℝ) :
    IsDissipativePolyRDCoeffs f g h k C₂ C₃ C₄ m C₅ = (0 < r ∧ 0 < C₂ ∧ 0 < C₃ ∧ 0 < C₄ ∧
      1 ≤ m ∧ 0 < C₅ ∧
      (∀ i, Measurable fun p : ℝ × unitInterval × EuclideanSpace ℝ (Fin r) ↦ h i p.1 p.2.1 p.2.2) ∧
      (∀ i, Measurable fun p : ℝ × unitInterval × ℝ ↦ k i p.1 p.2.1 p.2.2) ∧
      (∀ i, Measurable fun p : ℝ × unitInterval × EuclideanSpace ℝ (Fin r) ↦ g i p.1 p.2.1 p.2.2) ∧
      (∀ i, ∀ t > 0, Continuous fun p : unitInterval × EuclideanSpace ℝ (Fin r) ↦ h i t p.1 p.2) ∧
      (∀ i, ∀ t > 0, Continuous fun p : unitInterval × ℝ ↦ k i t p.1 p.2) ∧
      (∀ i, ∀ t > 0, Continuous fun p : unitInterval × EuclideanSpace ℝ (Fin r) ↦ g i t p.1 p.2) ∧
      (∀ i t ξ σ, 0 < t → |g i t ξ σ| ≤ C₂) ∧
      (∀ i t ξ (σ : EuclideanSpace ℝ (Fin r)), f i t ξ σ = h i t ξ σ + k i t ξ (σ.ofLp i)) ∧
      (∀ i t ξ σ, 0 < t → |h i t ξ σ| ≤ C₃ * (1 + ‖σ‖)) ∧
      (∀ i t ξ (σ : EuclideanSpace ℝ (Fin r)), 0 < t → |k i t ξ (σ.ofLp i)| ≤ C₄ * (1 + ‖σ‖ ^ m)) ∧
      (∀ i t ξ a b, 0 < t → ∃ lam : ℝ, lam < C₅ ∧ k i t ξ a - k i t ξ b = lam * (a - b))) := by rfl

@[simp, grind =]
theorem isDissipativePolyRDCoeffs_iff {r : ℕ}
    {f g h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {k : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ : ℝ} :
    IsDissipativePolyRDCoeffs f g h k C₂ C₃ C₄ m C₅ ↔ 0 < r ∧ 0 < C₂ ∧ 0 < C₃ ∧ 0 < C₄ ∧
      1 ≤ m ∧ 0 < C₅ ∧
      (∀ i, Measurable fun p : ℝ × unitInterval × EuclideanSpace ℝ (Fin r) ↦ h i p.1 p.2.1 p.2.2) ∧
      (∀ i, Measurable fun p : ℝ × unitInterval × ℝ ↦ k i p.1 p.2.1 p.2.2) ∧
      (∀ i, Measurable fun p : ℝ × unitInterval × EuclideanSpace ℝ (Fin r) ↦ g i p.1 p.2.1 p.2.2) ∧
      (∀ i, ∀ t > 0, Continuous fun p : unitInterval × EuclideanSpace ℝ (Fin r) ↦ h i t p.1 p.2) ∧
      (∀ i, ∀ t > 0, Continuous fun p : unitInterval × ℝ ↦ k i t p.1 p.2) ∧
      (∀ i, ∀ t > 0, Continuous fun p : unitInterval × EuclideanSpace ℝ (Fin r) ↦ g i t p.1 p.2) ∧
      (∀ i t ξ σ, 0 < t → |g i t ξ σ| ≤ C₂) ∧
      (∀ i t ξ (σ : EuclideanSpace ℝ (Fin r)), f i t ξ σ = h i t ξ σ + k i t ξ (σ.ofLp i)) ∧
      (∀ i t ξ σ, 0 < t → |h i t ξ σ| ≤ C₃ * (1 + ‖σ‖)) ∧
      (∀ i t ξ (σ : EuclideanSpace ℝ (Fin r)), 0 < t → |k i t ξ (σ.ofLp i)| ≤ C₄ * (1 + ‖σ‖ ^ m)) ∧
      (∀ i t ξ a b, 0 < t → ∃ lam : ℝ, lam < C₅ ∧ k i t ξ a - k i t ξ b = lam * (a - b)) := by rfl

/-- Local state-Lipschitz predicate on bounded Euclidean balls of radius `n : ℕ` for `(f, g)` at
positive times `t > 0`. -/
def IsLocallyLipschitzRDCoeffs {r : ℕ}
    (f g : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ) : Prop :=
  ∀ n : ℕ, ∃ L : ℝ, 0 ≤ L ∧
    ∀ (i : Fin r) (t : ℝ) (ξ : unitInterval) (σ σ' : EuclideanSpace ℝ (Fin r)),
      0 < t → ‖σ‖ ≤ (n : ℝ) → ‖σ'‖ ≤ (n : ℝ) →
        |f i t ξ σ - f i t ξ σ'| ≤ L * ‖σ - σ'‖ ∧ |g i t ξ σ - g i t ξ σ'| ≤ L * ‖σ - σ'‖

theorem isLocallyLipschitzRDCoeffs_def {r : ℕ}
    (f g : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ) :
    IsLocallyLipschitzRDCoeffs f g = (∀ n : ℕ, ∃ L : ℝ, 0 ≤ L ∧
      ∀ (i : Fin r) (t : ℝ) (ξ : unitInterval) (σ σ' : EuclideanSpace ℝ (Fin r)),
        0 < t → ‖σ‖ ≤ (n : ℝ) → ‖σ'‖ ≤ (n : ℝ) →
          |f i t ξ σ - f i t ξ σ'| ≤ L * ‖σ - σ'‖ ∧ |g i t ξ σ - g i t ξ σ'| ≤ L * ‖σ - σ'‖) := by
  rfl

@[simp, grind =]
theorem isLocallyLipschitzRDCoeffs_iff {r : ℕ}
    {f g : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ} :
    IsLocallyLipschitzRDCoeffs f g ↔ ∀ n : ℕ, ∃ L : ℝ, 0 ≤ L ∧
      ∀ (i : Fin r) (t : ℝ) (ξ : unitInterval) (σ σ' : EuclideanSpace ℝ (Fin r)),
        0 < t → ‖σ‖ ≤ (n : ℝ) → ‖σ'‖ ≤ (n : ℝ) →
          |f i t ξ σ - f i t ξ σ'| ≤ L * ‖σ - σ'‖ ∧ |g i t ξ σ - g i t ξ σ'| ≤ L * ‖σ - σ'‖ := by
  rfl

/-- Uniform global state-Lipschitz predicate with constant `L ≥ 0` on `(f, g)` for `t > 0`. -/
def IsGloballyLipschitzRDCoeffs {r : ℕ}
    (f g : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ (i : Fin r) (t : ℝ) (ξ : unitInterval) (σ σ' : EuclideanSpace ℝ (Fin r)),
    0 < t → |f i t ξ σ - f i t ξ σ'| ≤ L * ‖σ - σ'‖ ∧ |g i t ξ σ - g i t ξ σ'| ≤ L * ‖σ - σ'‖

theorem isGloballyLipschitzRDCoeffs_def {r : ℕ}
    (f g : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ) (L : ℝ) :
    IsGloballyLipschitzRDCoeffs f g L = (0 ≤ L ∧
      ∀ (i : Fin r) (t : ℝ) (ξ : unitInterval) (σ σ' : EuclideanSpace ℝ (Fin r)),
        0 < t → |f i t ξ σ - f i t ξ σ'| ≤ L * ‖σ - σ'‖ ∧
          |g i t ξ σ - g i t ξ σ'| ≤ L * ‖σ - σ'‖) := by rfl

@[simp, grind =]
theorem isGloballyLipschitzRDCoeffs_iff {r : ℕ}
    {f g : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ} {L : ℝ} :
    IsGloballyLipschitzRDCoeffs f g L ↔ 0 ≤ L ∧
      ∀ (i : Fin r) (t : ℝ) (ξ : unitInterval) (σ σ' : EuclideanSpace ℝ (Fin r)),
        0 < t → |f i t ξ σ - f i t ξ σ'| ≤ L * ‖σ - σ'‖ ∧
          |g i t ξ σ - g i t ξ σ'| ≤ L * ‖σ - σ'‖ := by rfl

/-- Globally state-Lipschitz reaction–diffusion coefficients are locally state-Lipschitz on every
bounded ball. -/
theorem IsGloballyLipschitzRDCoeffs.isLocallyLipschitzRDCoeffs {r : ℕ}
    {f g : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ} {L : ℝ}
    (h : IsGloballyLipschitzRDCoeffs f g L) : IsLocallyLipschitzRDCoeffs f g :=
  fun _ ↦ ⟨L, h.1, fun i t ξ σ σ' ht _ _ ↦ h.2 i t ξ σ σ' ht⟩

end CoefficientPredicates

/-! ### 3. Reaction–Diffusion Mild Convolutions and Weak Mild Solutions -/

section MildSolutions

private lemma integrableOn_projIcc_of_continuous {φ : unitInterval → ℝ} (hφ : Continuous φ) :
    IntegrableOn (fun ξ : ℝ ↦ φ (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)) (Ioo (0 : ℝ) 1) := by
  have : Fact (volume (Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp⟩
  let f : C(unitInterval, ℝ) := ⟨φ, hφ⟩
  refine Integrable.mono' (integrable_const ‖f‖)
    (hφ.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs]
  exact ContinuousMap.norm_coe_le_norm f (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)

private lemma memℓp_sineCoupling_of_continuous {w : unitInterval → ℝ} (hw : Continuous w) :
    Memℓp (fun j : ℕ ↦ ∫ ξ in Ioo (0 : ℝ) 1,
      w (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
        dirichletSineMode j (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)) 2 := by
  set c : ℕ → ℝ := fun j ↦ ∫ ξ in Ioo (0 : ℝ) 1,
    w (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
      dirichletSineMode j (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)
  let R : Finset ℕ → unitInterval → ℝ := fun s x ↦
    w x - ∑ j ∈ s, c j * dirichletSineMode j x
  have hstep : ∀ s : Finset ℕ, Continuous (R s) ∧
      (∀ {k : ℕ}, k ∉ s →
        (∫ ξ in Ioo (0 : ℝ) 1,
          R s (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
            dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)) = c k) ∧
      (∫ ξ in Ioo (0 : ℝ) 1, R s (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) ^ 2) =
        (∫ ξ in Ioo (0 : ℝ) 1, w (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) ^ 2) -
          ∑ j ∈ s, c j ^ 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨?_, fun {_} _ ↦ ?_, ?_⟩
      · simpa only [R, Finset.sum_empty, sub_zero] using hw
      · simp only [R, Finset.sum_empty, sub_zero]; rfl
      · simp only [R, Finset.sum_empty, sub_zero]
    | @insert m s hms ih =>
      obtain ⟨hRc, horth, hpyth⟩ := ih
      have hR_ins : R (insert m s) = fun x ↦ R s x - c m * dirichletSineMode m x := by
        ext x; simp only [R, Finset.sum_insert hms]; ring
      have hRc_ins : Continuous (R (insert m s)) := by
        rw [hR_ins]; exact hRc.sub (continuous_const.mul (continuous_dirichletSineMode m))
      refine ⟨hRc_ins, fun {k} hk_ins ↦ ?_, ?_⟩
      · have hmk : m ≠ k := fun h ↦ hk_ins (h ▸ Finset.mem_insert_self m s)
        have hks : k ∉ s := fun h ↦ hk_ins (Finset.mem_insert_of_mem h)
        have hpt1 : (fun ξ : ℝ ↦
            R (insert m s) (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
              dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)) =
            (fun ξ : ℝ ↦
              R s (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
                dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) -
              c m * (dirichletSineMode m (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
                dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one ξ))) := by
          ext ξ; rw [hR_ins]; ring
        have hint_a : IntegrableOn (fun ξ : ℝ ↦
            R s (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
              dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)) (Ioo (0 : ℝ) 1) :=
          integrableOn_projIcc_of_continuous (φ := fun x ↦ R s x * dirichletSineMode k x)
            (hRc.mul (continuous_dirichletSineMode k))
        have hint_b : IntegrableOn (fun ξ : ℝ ↦ c m *
            (dirichletSineMode m (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
              dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one ξ))) (Ioo (0 : ℝ) 1) :=
          integrableOn_projIcc_of_continuous
            (φ := fun x ↦ c m * (dirichletSineMode m x * dirichletSineMode k x))
            (continuous_const.mul
              ((continuous_dirichletSineMode m).mul (continuous_dirichletSineMode k)))
        rw [hpt1, integral_sub hint_a hint_b, horth hks, integral_const_mul,
          integral_dirichletSineMode_mul]
        simp [hmk]
      · have hpt2 : (fun ξ : ℝ ↦ R (insert m s) (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) ^ 2) =
            (fun ξ : ℝ ↦
              (R s (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) ^ 2 -
                (2 * c m) * (R s (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
                  dirichletSineMode m (Set.projIcc (0 : ℝ) 1 zero_le_one ξ))) +
              c m ^ 2 * (dirichletSineMode m (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
                dirichletSineMode m (Set.projIcc (0 : ℝ) 1 zero_le_one ξ))) := by
          ext ξ; rw [hR_ins]; ring
        have hint1 : IntegrableOn
            (fun ξ : ℝ ↦ R s (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) ^ 2) (Ioo (0 : ℝ) 1) :=
          integrableOn_projIcc_of_continuous (φ := fun x ↦ R s x ^ 2) (hRc.pow 2)
        have hint2 : IntegrableOn (fun ξ : ℝ ↦ (2 * c m) *
            (R s (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
              dirichletSineMode m (Set.projIcc (0 : ℝ) 1 zero_le_one ξ))) (Ioo (0 : ℝ) 1) :=
          integrableOn_projIcc_of_continuous
            (φ := fun x ↦ (2 * c m) * (R s x * dirichletSineMode m x))
            (continuous_const.mul (hRc.mul (continuous_dirichletSineMode m)))
        have hint12 : IntegrableOn (fun ξ : ℝ ↦
            R s (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) ^ 2 - (2 * c m) *
              (R s (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
                dirichletSineMode m (Set.projIcc (0 : ℝ) 1 zero_le_one ξ))) (Ioo (0 : ℝ) 1) :=
          hint1.sub hint2
        have hint3 : IntegrableOn (fun ξ : ℝ ↦ c m ^ 2 *
            (dirichletSineMode m (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
              dirichletSineMode m (Set.projIcc (0 : ℝ) 1 zero_le_one ξ))) (Ioo (0 : ℝ) 1) :=
          integrableOn_projIcc_of_continuous
            (φ := fun x ↦ c m ^ 2 * (dirichletSineMode m x * dirichletSineMode m x))
            (continuous_const.mul
              ((continuous_dirichletSineMode m).mul (continuous_dirichletSineMode m)))
        rw [hpt2, integral_add hint12 hint3, integral_sub hint1 hint2,
          integral_const_mul, integral_const_mul, hpyth, horth hms,
          integral_dirichletSineMode_mul, Finset.sum_insert hms]
        simp only [↓reduceIte, mul_one]
        ring
  rw [memℓp_gen_iff'' (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  refine ⟨∫ ξ in Ioo (0 : ℝ) 1, w (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) ^ 2,
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _, fun s ↦ ?_⟩
  have hnonneg : 0 ≤ ∫ ξ in Ioo (0 : ℝ) 1, R s (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  have hsum_eq : (∑ j ∈ s, ‖c j‖ ^ (2 : ℝ≥0∞).toReal) = ∑ j ∈ s, c j ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [hsum_eq]; linarith [(hstep s).2.2]

/-- Square-summability in $\ell^2(\mathbb{N})$ of the 1D space-time white-noise Fourier-sine
coupling coefficients
$j \mapsto \int_{(0, 1)} u_i(\pi_I(\xi)) e_k(\pi_I(\xi)) e_j(\pi_I(\xi))\,d\xi$. -/
theorem memℓp_rdSineCouplingSeq {r : ℕ} (u : RDStateSpace r) (i : Fin r) (k : ℕ) :
    Memℓp (fun j : ℕ ↦ ∫ ξ in Ioo (0 : ℝ) 1,
      u.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
        dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
        dirichletSineMode j (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)) 2 :=
  memℓp_sineCoupling_of_continuous (w := fun x ↦ u.ofLp i x * dirichletSineMode k x)
    ((u.ofLp i).continuous.mul (continuous_dirichletSineMode k))

/-- $\ell^2(\mathbb{N})$ Fourier-sine coupling vector of the 1D space-time white-noise
multiplication operator $(u_i \, dW_i, e_k)_{L^2(0, 1)}$. -/
noncomputable def rdSineCouplingVec {r : ℕ} (u : RDStateSpace r) (i : Fin r) (k : ℕ) :
    lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun j : ℕ ↦ ∫ ξ in Ioo (0 : ℝ) 1,
    u.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
      dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
      dirichletSineMode j (Set.projIcc (0 : ℝ) 1 zero_le_one ξ),
    memℓp_rdSineCouplingSeq u i k⟩

theorem rdSineCouplingVec_def {r : ℕ} (u : RDStateSpace r) (i : Fin r) (k : ℕ) :
    rdSineCouplingVec u i k = ⟨fun j : ℕ ↦ ∫ ξ in Ioo (0 : ℝ) 1,
      u.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
        dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
        dirichletSineMode j (Set.projIcc (0 : ℝ) 1 zero_le_one ξ),
      memℓp_rdSineCouplingSeq u i k⟩ := by rfl

@[simp, grind =]
theorem rdSineCouplingVec_apply {r : ℕ} (u : RDStateSpace r) (i : Fin r) (k j : ℕ) :
    (rdSineCouplingVec u i k : ℕ → ℝ) j = ∫ ξ in Ioo (0 : ℝ) 1,
      u.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
        dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
        dirichletSineMode j (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) := by rfl

private lemma rdSineCouplingVec_zero {r : ℕ} (i : Fin r) (k : ℕ) :
    rdSineCouplingVec (0 : RDStateSpace r) i k = 0 := by
  ext j; simp

private lemma rdSineCouplingVec_sub {r : ℕ} (u v : RDStateSpace r) (i : Fin r) (k : ℕ) :
    rdSineCouplingVec (u - v) i k = rdSineCouplingVec u i k - rdSineCouplingVec v i k := by
  ext j
  rw [lp.coeFn_sub, Pi.sub_apply, rdSineCouplingVec_apply, rdSineCouplingVec_apply,
    rdSineCouplingVec_apply]
  have hpt : (fun ξ : ℝ ↦
      (u - v).ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
        dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
        dirichletSineMode j (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)) =
      (fun ξ : ℝ ↦
        u.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
          dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
          dirichletSineMode j (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) -
        v.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
          dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
          dirichletSineMode j (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)) := by
    ext ξ
    simp only [WithLp.ofLp_sub, Pi.sub_apply, ContinuousMap.sub_apply]
    ring
  rw [hpt, integral_sub
    (integrableOn_projIcc_of_continuous
      (φ := fun x ↦ u.ofLp i x * dirichletSineMode k x * dirichletSineMode j x)
      (((u.ofLp i).continuous.mul (continuous_dirichletSineMode k)).mul
        (continuous_dirichletSineMode j)))
    (integrableOn_projIcc_of_continuous
      (φ := fun x ↦ v.ofLp i x * dirichletSineMode k x * dirichletSineMode j x)
      (((v.ofLp i).continuous.mul (continuous_dirichletSineMode k)).mul
        (continuous_dirichletSineMode j)))]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma isNormalCylindricalBrownian_coord {r : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : Fin r → ℕ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ (fun p : Fin r × ℕ ↦ β p.1 p.2) P) (i : Fin r) :
    IsNormalCylindricalBrownian ℱ (β i) P :=
  ⟨hβ.isProbabilityMeasure,
    hβ.isCylindricalPreBrownian.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2,
    fun k ω ↦ hβ.continuous_path (i, k) ω, hβ.iIndepFun.precomp fun _ _ h ↦ (Prod.mk.inj h).2,
    fun _ h1 h2 ↦ hβ.measurableSet_zero_of_null h1 h2, hβ.isRightContinuous⟩

/-- Damped 1D Dirichlet mild stochastic convolution in `RDStateSpace r`, characterized via sine
Fourier projections against `dirichletSineMode k` and `IsCylindricalHSWienerIntegral` with full
off-diagonal $\ell^2(\mathbb{N})$ Fourier-sine coupling `rdSineCouplingVec`. -/
def IsReactionDiffusionMildConv {r : ℕ} (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (β : Fin r → ℕ → ℝ≥0 → Ω → ℝ) (lam : ℝ) (Φ Γ : ℝ≥0 → Ω → RDStateSpace r) : Prop :=
  StronglyAdapted ℱ Γ ∧ (∀ ω, Continuous fun t : ℝ≥0 ↦ Γ t ω) ∧ (∀ ω, Γ 0 ω = 0) ∧
    ∀ (i : Fin r) (t : ℝ≥0) (k : ℕ), ∃ J : ℝ≥0 → Ω → ℝ,
      (∀ᵐ ω ∂P, (∫ ξ in Ioo (0 : ℝ) 1, (Γ t ω).ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
        dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)) = J t ω) ∧
      IsCylindricalHSWienerIntegral ℱ P (β i)
        (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (lp (fun _ : ℕ ↦ ℝ) 2))) t
        (fun s ω ↦ Real.exp (-(dirichletEigenvalue k + lam) * ((t : ℝ) - (s : ℝ))) •
          innerSL ℝ (rdSineCouplingVec (Φ s ω) i k)) J

theorem isReactionDiffusionMildConv_def {r : ℕ} (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (β : Fin r → ℕ → ℝ≥0 → Ω → ℝ) (lam : ℝ) (Φ Γ : ℝ≥0 → Ω → RDStateSpace r) :
    IsReactionDiffusionMildConv ℱ P β lam Φ Γ =
      (StronglyAdapted ℱ Γ ∧ (∀ ω, Continuous fun t : ℝ≥0 ↦ Γ t ω) ∧ (∀ ω, Γ 0 ω = 0) ∧
        ∀ (i : Fin r) (t : ℝ≥0) (k : ℕ), ∃ J : ℝ≥0 → Ω → ℝ,
          (∀ᵐ ω ∂P, (∫ ξ in Ioo (0 : ℝ) 1,
            (Γ t ω).ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
              dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)) = J t ω) ∧
          IsCylindricalHSWienerIntegral ℱ P (β i)
            (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (lp (fun _ : ℕ ↦ ℝ) 2))) t
            (fun s ω ↦ Real.exp (-(dirichletEigenvalue k + lam) * ((t : ℝ) - (s : ℝ))) •
              innerSL ℝ (rdSineCouplingVec (Φ s ω) i k)) J) := by rfl

@[simp, grind =]
theorem isReactionDiffusionMildConv_iff {r : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : Fin r → ℕ → ℝ≥0 → Ω → ℝ} {lam : ℝ} {Φ Γ : ℝ≥0 → Ω → RDStateSpace r} :
    IsReactionDiffusionMildConv ℱ P β lam Φ Γ ↔
      StronglyAdapted ℱ Γ ∧ (∀ ω, Continuous fun t : ℝ≥0 ↦ Γ t ω) ∧ (∀ ω, Γ 0 ω = 0) ∧
        ∀ (i : Fin r) (t : ℝ≥0) (k : ℕ), ∃ J : ℝ≥0 → Ω → ℝ,
          (∀ᵐ ω ∂P, (∫ ξ in Ioo (0 : ℝ) 1,
            (Γ t ω).ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) *
              dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)) = J t ω) ∧
          IsCylindricalHSWienerIntegral ℱ P (β i)
            (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (lp (fun _ : ℕ ↦ ℝ) 2))) t
            (fun s ω ↦ Real.exp (-(dirichletEigenvalue k + lam) * ((t : ℝ) - (s : ℝ))) •
              innerSL ℝ (rdSineCouplingVec (Φ s ω) i k)) J := by rfl

private lemma integrableOn_rdSineWeight {r : ℕ} (u : RDStateSpace r) (i : Fin r)
    {φ : unitInterval → ℝ} (hφ : Continuous φ) :
    IntegrableOn (fun ξ : ℝ ↦
      u.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) * φ (Set.projIcc (0 : ℝ) 1 zero_le_one ξ))
      (Ioo (0 : ℝ) 1) := by
  have : Fact (volume (Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp⟩
  have hproj := continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)
  let c : C(unitInterval, ℝ) := ⟨φ, hφ⟩
  refine Integrable.mono' (integrable_const (‖u.ofLp i‖ * ‖c‖))
    (((u.ofLp i).continuous.comp hproj).mul (hφ.comp hproj)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (ContinuousMap.norm_coe_le_norm (u.ofLp i) _)
    (ContinuousMap.norm_coe_le_norm c _) (abs_nonneg _) (norm_nonneg _)

/-- The zero process is the reaction–diffusion mild stochastic convolution of `0`. -/
theorem isReactionDiffusionMildConv_zero {r : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : Fin r → ℕ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ (fun p : Fin r × ℕ ↦ β p.1 p.2) P) (lam : ℝ) :
    IsReactionDiffusionMildConv ℱ P β lam
      (0 : ℝ≥0 → Ω → RDStateSpace r) (0 : ℝ≥0 → Ω → RDStateSpace r) := by
  refine ⟨fun _ ↦ stronglyMeasurable_zero, fun _ ↦ continuous_const, fun _ ↦ rfl, fun i t _ ↦ ?_⟩
  exact ⟨0, Filter.Eventually.of_forall fun _ ↦ by simp, (isCylindricalHSWienerIntegral_zero
    (H := ℝ) (isNormalCylindricalBrownian_coord hβ i).isCylindricalPreBrownian
    (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (lp (fun _ : ℕ ↦ ℝ) 2))) t).congr_integrand
      fun _ _ _ ↦ by simp [rdSineCouplingVec_zero]⟩

/-- Linearity under subtraction for `IsReactionDiffusionMildConv`. -/
theorem isReactionDiffusionMildConv_sub {r : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : Fin r → ℕ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ (fun p : Fin r × ℕ ↦ β p.1 p.2) P) {lam : ℝ}
    {Φ₁ Φ₂ Γ₁ Γ₂ : ℝ≥0 → Ω → RDStateSpace r}
    (h₁ : IsReactionDiffusionMildConv ℱ P β lam Φ₁ Γ₁)
    (h₂ : IsReactionDiffusionMildConv ℱ P β lam Φ₂ Γ₂) :
    IsReactionDiffusionMildConv ℱ P β lam
      (fun s ω ↦ Φ₁ s ω - Φ₂ s ω) (fun t ω ↦ Γ₁ t ω - Γ₂ t ω) := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := lp.separableSpace (by norm_num)
  refine ⟨fun t ↦ (h₁.1 t).sub (h₂.1 t), fun ω ↦ (h₁.2.1 ω).sub (h₂.2.1 ω),
    fun ω ↦ by simp [h₁.2.2.1 ω, h₂.2.2.1 ω], fun i t k ↦ ?_⟩
  obtain ⟨J₁, hae₁, hJ₁⟩ := h₁.2.2.2 i t k; obtain ⟨J₂, hae₂, hJ₂⟩ := h₂.2.2.2 i t k
  refine ⟨fun s ω ↦ J₁ s ω - J₂ s ω, ?_, ?_⟩
  · filter_upwards [hae₁, hae₂] with ω hω₁ hω₂
    simp_rw [WithLp.ofLp_sub, Pi.sub_apply, ContinuousMap.sub_apply, sub_mul]
    rw [integral_sub (integrableOn_rdSineWeight (Γ₁ t ω) i (continuous_dirichletSineMode k))
      (integrableOn_rdSineWeight (Γ₂ t ω) i (continuous_dirichletSineMode k)), hω₁, hω₂]
  · refine (hJ₁.wSub (isNormalCylindricalBrownian_coord hβ i) hJ₂).congr_integrand fun s _ ω ↦ ?_
    dsimp only
    rw [rdSineCouplingVec_sub, map_sub, smul_sub]

/-- Weak feedback mild solution of the 1D Dirichlet reaction–diffusion SPDE in `RDStateSpace r`,
formulated soundly at $t = 0$ for arbitrary $x_0 \in C([0, 1]; \mathbb{R}^r)$. -/
def IsReactionDiffusionFeedbackSolution {r : ℕ} (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (β : Fin r → ℕ → ℝ≥0 → Ω → ℝ)
    (f g : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ)
    (fb : ℝ≥0 → Ω → RDStateSpace r) (x₀ : RDStateSpace r)
    (X : ℝ≥0 → Ω → RDStateSpace r) : Prop :=
  IsNormalCylindricalBrownian ℱ (fun p : Fin r × ℕ ↦ β p.1 p.2) P ∧ StronglyAdapted ℱ X ∧
    (∀ ω, Continuous fun t : ℝ≥0 ↦ rdEmbedL2 r (X t ω)) ∧
    (∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Ioi 0)) ∧
    (∀ ω, Continuous fun t : ℝ≥0 ↦ X t ω - rdHeatSemigroupMap r (t : ℝ) x₀) ∧
    (∀ ω (T : ℝ≥0), ∃ B : ℝ, ∀ t ≤ T, ‖X t ω‖ ≤ B) ∧ ∃ (G_proc Γ : ℝ≥0 → Ω → RDStateSpace r),
      (∀ (s : ℝ≥0) ω i ξ, 0 < (s : ℝ) →
        (G_proc s ω).ofLp i ξ = rdNemytskiiEval g (s : ℝ) (X s ω) i ξ) ∧
      IsReactionDiffusionMildConv ℱ P β 0 G_proc Γ ∧
      ∀ t : ℝ≥0, ∀ᵐ ω ∂P, ∀ (i : Fin r) (ξ : unitInterval),
        (X t ω).ofLp i ξ = rdHeatSemigroup r (t : ℝ) x₀ i ξ +
          (∫ s in Ioo (0 : ℝ) (t : ℝ), ∫ η in Ioo (0 : ℝ) 1,
            dirichletHeatKernel ((t : ℝ) - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
              (rdNemytskiiEval f s (X s.toNNReal ω) i (Set.projIcc (0 : ℝ) 1 zero_le_one η) +
                (fb s.toNNReal ω).ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one η))) +
          (Γ t ω).ofLp i ξ

theorem isReactionDiffusionFeedbackSolution_def {r : ℕ} (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (β : Fin r → ℕ → ℝ≥0 → Ω → ℝ)
    (f g : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ)
    (fb : ℝ≥0 → Ω → RDStateSpace r) (x₀ : RDStateSpace r) (X : ℝ≥0 → Ω → RDStateSpace r) :
    IsReactionDiffusionFeedbackSolution ℱ P β f g fb x₀ X =
      (IsNormalCylindricalBrownian ℱ (fun p : Fin r × ℕ ↦ β p.1 p.2) P ∧ StronglyAdapted ℱ X ∧
        (∀ ω, Continuous fun t : ℝ≥0 ↦ rdEmbedL2 r (X t ω)) ∧
        (∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Ioi 0)) ∧
        (∀ ω, Continuous fun t : ℝ≥0 ↦ X t ω - rdHeatSemigroupMap r (t : ℝ) x₀) ∧
        (∀ ω (T : ℝ≥0), ∃ B : ℝ, ∀ t ≤ T, ‖X t ω‖ ≤ B) ∧
        ∃ (G_proc Γ : ℝ≥0 → Ω → RDStateSpace r),
          (∀ (s : ℝ≥0) ω i ξ, 0 < (s : ℝ) →
            (G_proc s ω).ofLp i ξ = rdNemytskiiEval g (s : ℝ) (X s ω) i ξ) ∧
          IsReactionDiffusionMildConv ℱ P β 0 G_proc Γ ∧
          ∀ t : ℝ≥0, ∀ᵐ ω ∂P, ∀ (i : Fin r) (ξ : unitInterval),
            (X t ω).ofLp i ξ = rdHeatSemigroup r (t : ℝ) x₀ i ξ +
              (∫ s in Ioo (0 : ℝ) (t : ℝ), ∫ η in Ioo (0 : ℝ) 1,
                dirichletHeatKernel ((t : ℝ) - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
                  (rdNemytskiiEval f s (X s.toNNReal ω) i (Set.projIcc (0 : ℝ) 1 zero_le_one η) +
                    (fb s.toNNReal ω).ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one η))) +
              (Γ t ω).ofLp i ξ) := by rfl

@[simp, grind =]
theorem isReactionDiffusionFeedbackSolution_iff {r : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : Fin r → ℕ → ℝ≥0 → Ω → ℝ}
    {f g : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {fb : ℝ≥0 → Ω → RDStateSpace r} {x₀ : RDStateSpace r} {X : ℝ≥0 → Ω → RDStateSpace r} :
    IsReactionDiffusionFeedbackSolution ℱ P β f g fb x₀ X ↔
      IsNormalCylindricalBrownian ℱ (fun p : Fin r × ℕ ↦ β p.1 p.2) P ∧ StronglyAdapted ℱ X ∧
        (∀ ω, Continuous fun t : ℝ≥0 ↦ rdEmbedL2 r (X t ω)) ∧
        (∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Ioi 0)) ∧
        (∀ ω, Continuous fun t : ℝ≥0 ↦ X t ω - rdHeatSemigroupMap r (t : ℝ) x₀) ∧
        (∀ ω (T : ℝ≥0), ∃ B : ℝ, ∀ t ≤ T, ‖X t ω‖ ≤ B) ∧
        ∃ (G_proc Γ : ℝ≥0 → Ω → RDStateSpace r),
          (∀ (s : ℝ≥0) ω i ξ, 0 < (s : ℝ) →
            (G_proc s ω).ofLp i ξ = rdNemytskiiEval g (s : ℝ) (X s ω) i ξ) ∧
          IsReactionDiffusionMildConv ℱ P β 0 G_proc Γ ∧
          ∀ t : ℝ≥0, ∀ᵐ ω ∂P, ∀ (i : Fin r) (ξ : unitInterval),
            (X t ω).ofLp i ξ = rdHeatSemigroup r (t : ℝ) x₀ i ξ +
              (∫ s in Ioo (0 : ℝ) (t : ℝ), ∫ η in Ioo (0 : ℝ) 1,
                dirichletHeatKernel ((t : ℝ) - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
                  (rdNemytskiiEval f s (X s.toNNReal ω) i (Set.projIcc (0 : ℝ) 1 zero_le_one η) +
                    (fb s.toNNReal ω).ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one η))) +
              (Γ t ω).ofLp i ξ := by rfl

/-- Any two feedback mild solutions sharing the same initial datum `x₀` have an everywhere
continuous difference `t ↦ X t ω - Y t ω` on all of `[0, ∞)` in `RDStateSpace r`. -/
theorem continuous_sub_of_isReactionDiffusionFeedbackSolution {r : ℕ}
    {ℱ₁ ℱ₂ : Filtration ℝ≥0 mΩ} {P₁ P₂ : Measure Ω} {β₁ β₂ : Fin r → ℕ → ℝ≥0 → Ω → ℝ}
    {f₁ g₁ f₂ g₂ : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {fb₁ fb₂ : ℝ≥0 → Ω → RDStateSpace r} {x₀ : RDStateSpace r} {X Y : ℝ≥0 → Ω → RDStateSpace r}
    (hX : IsReactionDiffusionFeedbackSolution ℱ₁ P₁ β₁ f₁ g₁ fb₁ x₀ X)
    (hY : IsReactionDiffusionFeedbackSolution ℱ₂ P₂ β₂ f₂ g₂ fb₂ x₀ Y) (ω : Ω) :
    Continuous (fun t : ℝ≥0 ↦ X t ω - Y t ω) := by
  have heq : (fun t : ℝ≥0 ↦ X t ω - Y t ω) = fun t ↦ (X t ω - rdHeatSemigroupMap r (t : ℝ) x₀) -
      (Y t ω - rdHeatSemigroupMap r (t : ℝ) x₀) :=
    funext fun t ↦ (sub_sub_sub_cancel_right _ _ _).symm
  exact heq ▸ (hX.2.2.2.2.1 ω).sub (hY.2.2.2.2.1 ω)

/-- Vanishing at infinity of finite-horizon ball-exit probabilities for any reaction–diffusion
feedback mild solution `X`: `P.real {ω | ∃ t ≤ T, m ≤ ‖X t ω‖} → 0` as `m → ∞`. -/
theorem tendsto_rdExitProb_zero {r : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : Fin r → ℕ → ℝ≥0 → Ω → ℝ}
    {f g : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {fb : ℝ≥0 → Ω → RDStateSpace r} {x₀ : RDStateSpace r} {X : ℝ≥0 → Ω → RDStateSpace r}
    (hX : IsReactionDiffusionFeedbackSolution ℱ P β f g fb x₀ X) (T : ℝ≥0) :
    Tendsto (fun m : ℕ ↦ P.real {ω | ∃ t ≤ T, (m : ℝ) ≤ ‖X t ω‖}) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hX.1.isProbabilityMeasure
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense (Ioc (0 : ℝ≥0) T)
  have : Countable D := hD_cnt.to_subtype
  have hmeas_norm : ∀ s : ℝ≥0, Measurable fun ω ↦ ‖X s ω‖ := fun s ↦
    ((hX.2.1 s).norm.mono (ℱ.le s)).measurable
  let E : ℕ → Set Ω := fun k ↦ {ω | (k : ℝ) < ‖X 0 ω‖} ∪ ⋃ q : D, {ω | (k : ℝ) < ‖X q.1.1 ω‖}
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦
    (measurableSet_lt measurable_const (hmeas_norm 0)).union
      (MeasurableSet.iUnion fun q ↦ measurableSet_lt measurable_const (hmeas_norm q.1.1))
  have hE_anti : Antitone E := fun k₁ k₂ hk ω hω ↦ by
    have hle : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hk; rcases hω with h0 | hq
    · exact Or.inl (hle.trans_lt h0)
    · obtain ⟨q, hq⟩ := mem_iUnion.mp hq; exact Or.inr (mem_iUnion.mpr ⟨q, hle.trans_lt hq⟩)
  have hE_inter : (⋂ k : ℕ, E k) = ∅ := by
    ext ω; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨B, hB⟩ := hX.2.2.2.2.2.1 ω T; obtain ⟨k, hk⟩ := exists_nat_ge B
    refine ⟨k, fun hmem ↦ ?_⟩; rcases hmem with h0 | hq
    · exact not_lt_of_ge ((hB 0 zero_le).trans hk) h0
    · obtain ⟨q, hq⟩ := mem_iUnion.mp hq; exact not_lt_of_ge ((hB q.1.1 q.1.2.2).trans hk) hq
  have hsub : ∀ k : ℕ, {ω | ∃ t ≤ T, ((k + 1 : ℕ) : ℝ) ≤ ‖X t ω‖} ⊆ E k := by
    rintro k ω ⟨t, htT, ht⟩; have hlt : (k : ℝ) < ‖X t ω‖ :=
      (by push_cast; linarith : (k : ℝ) < ((k + 1 : ℕ) : ℝ)).trans_le ht
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht0
    · exact Or.inl hlt
    · have hcont : Continuous fun s : Ioc (0 : ℝ≥0) T ↦ ‖X s.1 ω‖ :=
        ((hX.2.2.2.1 ω).mono Ioc_subset_Ioi_self).domRestrict.norm
      obtain ⟨s, hs_open, hsD⟩ := hD_dense.inter_open_nonempty _
        (isOpen_lt continuous_const hcont) ⟨⟨t, ht0, htT⟩, hlt⟩
      exact Or.inr (mem_iUnion.mpr ⟨⟨s, hsD⟩, hs_open⟩)
  have hlim_E : Tendsto (fun k : ℕ ↦ P.real (E k)) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop (fun k ↦ (hE_meas k).nullMeasurableSet) hE_anti
      ⟨0, measure_ne_top P _⟩
    rw [hE_inter, measure_empty] at h1
    simpa only [Function.comp_def, Measure.real_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  exact (tendsto_add_atTop_iff_nat 1).mp (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim_E (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Filter.Eventually.of_forall fun k ↦
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono (hsub k))))

/-- Unperturbed weak mild solution of the 1D Dirichlet reaction–diffusion SPDE (`fb = 0`). -/
def IsReactionDiffusionMildSolution {r : ℕ} (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (β : Fin r → ℕ → ℝ≥0 → Ω → ℝ)
    (f g : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ)
    (x₀ : RDStateSpace r) (X : ℝ≥0 → Ω → RDStateSpace r) : Prop :=
  IsReactionDiffusionFeedbackSolution ℱ P β f g 0 x₀ X

theorem isReactionDiffusionMildSolution_def {r : ℕ} (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (β : Fin r → ℕ → ℝ≥0 → Ω → ℝ)
    (f g : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ)
    (x₀ : RDStateSpace r) (X : ℝ≥0 → Ω → RDStateSpace r) :
    IsReactionDiffusionMildSolution ℱ P β f g x₀ X =
      IsReactionDiffusionFeedbackSolution ℱ P β f g 0 x₀ X := by rfl

@[simp, grind =]
theorem isReactionDiffusionMildSolution_iff {r : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : Fin r → ℕ → ℝ≥0 → Ω → ℝ}
    {f g : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {x₀ : RDStateSpace r} {X : ℝ≥0 → Ω → RDStateSpace r} :
    IsReactionDiffusionMildSolution ℱ P β f g x₀ X ↔
      IsReactionDiffusionFeedbackSolution ℱ P β f g 0 x₀ X := by rfl

end MildSolutions

/-! ### 4. Cubic FitzHugh–Nagumo / Ginzburg–Landau and Superlinear Sharpness Witnesses -/

section CubicAndSharpnessWitnesses

private noncomputable def rdSingle {r : ℕ} (i : Fin r) (a : ℝ) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (Function.update (0 : Fin r → ℝ) i a)

private lemma rdSingle_ofLp_self {r : ℕ} (i : Fin r) (a : ℝ) : (rdSingle i a).ofLp i = a := by
  simp [rdSingle]

private lemma norm_rdSingle {r : ℕ} (i : Fin r) (a : ℝ) : ‖rdSingle i a‖ = |a| := by
  rw [← Real.sqrt_sq_eq_abs, PiLp.norm_eq_of_L2]; congr 1
  rw [Finset.sum_eq_single i (fun _ _ hj ↦ by simp [rdSingle, hj])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp [rdSingle]

/-- Cubic FitzHugh–Nagumo / Ginzburg–Landau dissipative witness: for every dimension `r ≥ 1`, the
non-globally-Lipschitz cubic reaction–diffusion system with unit diffusion `g_i ≡ 1`, zero
cross-coupling `h_i ≡ 0`, and cubic reaction `k_i(t, ξ, u) = u - u^3` (`m = 3`) satisfies both
`IsDissipativePolyRDCoeffs` and `IsLocallyLipschitzRDCoeffs`, while failing
`IsGloballyLipschitzRDCoeffs` for every `L : ℝ`. -/
theorem exists_isDissipativePolyRDCoeffs_cubic {r : ℕ} (hr : 0 < r) :
    let f : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ :=
      fun i _ _ σ ↦ σ.ofLp i - (σ.ofLp i) ^ 3
    let g : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ := fun _ _ _ _ ↦ 1
    let h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ := fun _ _ _ _ ↦ 0
    let k : Fin r → ℝ → unitInterval → ℝ → ℝ := fun _ _ _ u ↦ u - u ^ 3
    IsDissipativePolyRDCoeffs f g h k 1 1 2 3 2 ∧
      IsLocallyLipschitzRDCoeffs f g ∧
      ∀ L : ℝ, ¬ IsGloballyLipschitzRDCoeffs f g L := by
  intro f g h k
  refine ⟨⟨hr, zero_lt_one, zero_lt_one, zero_lt_two, by omega, zero_lt_two,
      fun _ ↦ measurable_const,
      fun _ ↦ (measurable_snd.comp measurable_snd).sub
        ((measurable_snd.comp measurable_snd).pow_const 3),
      fun _ ↦ measurable_const, fun _ _ _ ↦ continuous_const,
      fun _ _ _ ↦ continuous_snd.sub (continuous_snd.pow 3), fun _ _ _ ↦ continuous_const,
      fun _ _ _ _ _ ↦ by norm_num [g], fun _ _ _ _ ↦ by simp [f, h, k],
      fun _ _ _ σ _ ↦ by simp [h]; linarith [norm_nonneg σ],
      fun i _ _ σ _ ↦ ?_, fun _ _ _ a b _ ↦ ?_⟩, ?_, ?_⟩
  · set u := σ.ofLp i
    have hu_le : |u| ≤ ‖σ‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le σ i
    have hu1 : |u| ≤ 1 + |u| ^ 3 := by
      rcases le_total |u| 1 with h1 | h1
      · linarith [pow_nonneg (abs_nonneg u) 3]
      · linarith [pow_le_pow_right₀ h1 (by omega : 1 ≤ 3)]
    calc |u - u ^ 3| ≤ |u| + |u| ^ 3 := (abs_sub u (u ^ 3)).trans_eq (by rw [abs_pow])
      _ ≤ 2 * (1 + |u| ^ 3) := by linarith
      _ ≤ 2 * (1 + ‖σ‖ ^ 3) := mul_le_mul_of_nonneg_left
          (add_le_add_right (pow_le_pow_left₀ (abs_nonneg u) hu_le 3) 1) zero_le_two
  · refine ⟨1 - (a ^ 2 + a * b + b ^ 2), ?_, by ring⟩
    have hnn : 0 ≤ a ^ 2 + a * b + b ^ 2 := by
      rw [show a ^ 2 + a * b + b ^ 2 = (a + b / 2) ^ 2 + (3 / 4) * b ^ 2 by ring]; positivity
    linarith
  · intro n
    refine ⟨1 + 3 * (n : ℝ) ^ 2, by positivity, fun i _ _ σ σ' _ hσ hσ' ↦ ⟨?_, ?_⟩⟩
    · set u := σ.ofLp i; set v := σ'.ofLp i
      have hu : |u| ≤ (n : ℝ) := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le σ i).trans hσ
      have hv : |v| ≤ (n : ℝ) := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le σ' i).trans hσ'
      have huv_le : |u - v| ≤ ‖σ - σ'‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (σ - σ') i
      have hfac : |(u - u ^ 3) - (v - v ^ 3)| ≤ (1 + 3 * (n : ℝ) ^ 2) * |u - v| := by
        rw [show (u - u ^ 3) - (v - v ^ 3) = (1 - (u ^ 2 + u * v + v ^ 2)) * (u - v) by ring,
          abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hu2 : u ^ 2 ≤ (n : ℝ) ^ 2 := sq_abs u ▸ pow_le_pow_left₀ (abs_nonneg _) hu 2
        have hv2 : v ^ 2 ≤ (n : ℝ) ^ 2 := sq_abs v ▸ pow_le_pow_left₀ (abs_nonneg _) hv 2
        have huv2 : |u * v| ≤ (n : ℝ) ^ 2 := by
          rw [abs_mul, sq]; exact mul_le_mul hu hv (abs_nonneg _) (Nat.cast_nonneg n)
        rw [abs_le]; constructor
        · linarith [le_abs_self (u * v)]
        · linarith [neg_abs_le (u * v), sq_nonneg u, sq_nonneg v]
      exact hfac.trans (mul_le_mul_of_nonneg_left huv_le (by positivity))
    · simp only [g, sub_self, abs_zero]; positivity
  · rintro L ⟨hL0, hLip⟩
    let i₀ : Fin r := ⟨0, hr⟩; let σ : EuclideanSpace ℝ (Fin r) := rdSingle i₀ (L + 2)
    have h1 := (hLip i₀ 1 0 σ 0 zero_lt_one).1
    have hval : f i₀ 1 0 σ - f i₀ 1 0 0 = (L + 2) - (L + 2) ^ 3 := by
      simp [f, σ, rdSingle_ofLp_self]
    have hnorm : ‖σ - 0‖ = L + 2 := by rw [sub_zero, norm_rdSingle, abs_of_pos (by linarith)]
    have h4 : (4 : ℝ) ≤ (L + 2) ^ 2 := by nlinarith
    have hneg : (L + 2) - (L + 2) ^ 3 < 0 := by nlinarith
    rw [hval, hnorm, abs_of_neg hneg] at h1; nlinarith

/-- Explosive superlinear sharpness witness: the positive-sign cubic reaction
`k_i(t, ξ, u) = u^3` violates the dissipative slope condition for every `C₅ : ℝ`. -/
theorem not_isDissipativePolyRDCoeffs_superlinear_pos {r : ℕ}
    (f g h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ)
    (C₂ C₃ C₄ : ℝ) (m : ℕ) (C₅ : ℝ) :
    ¬ IsDissipativePolyRDCoeffs f g h (fun _ _ _ u ↦ u ^ 3) C₂ C₃ C₄ m C₅ := by
  intro hadm
  rcases hadm with ⟨hr, -, -, -, -, hC₅, -, -, -, -, -, -, -, -, -, -, hdiss⟩
  obtain ⟨lam, hlam_lt, heq⟩ := hdiss ⟨0, hr⟩ 1 0 (C₅ + 1) 0 zero_lt_one
  have hpos : 0 < C₅ + 1 := by linarith
  have hmul : lam * (C₅ + 1) = (C₅ + 1) ^ 2 * (C₅ + 1) := by linear_combination -heq
  have hlam_eq : lam = (C₅ + 1) ^ 2 := mul_right_cancel₀ hpos.ne' hmul
  nlinarith

end CubicAndSharpnessWitnesses

end ProbabilityTheory
