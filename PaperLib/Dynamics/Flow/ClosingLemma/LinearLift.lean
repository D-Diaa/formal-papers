module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Radial Push Diffeomorphisms, Parallelogram Selection, and the Pugh–Mai Linear Lift

This module develops the linear-algebraic and local-perturbation core of Pugh's $C^1$ Closing
Lemma in finite-dimensional Euclidean space `EuclideanSpace ℝ (Fin d)` (and, for radial pushes
and parallelogram selection, arbitrary real inner product spaces):

1. **Radial $C^\infty$ push diffeomorphisms (`Dynamics.radialPush`)**:
   composing a scalar smooth bump function `Dynamics.radialBump` with $x \mapsto \|x - c\|^2 / r^2$
   yields $h_{c,r,v}(x) = x + \beta(\|x - c\|^2 / r^2) v$, which is $C^\infty$, sends $c$ to
   $c + v$, equals the identity outside $B(c, r)$, acts as the pure translation $x \mapsto x + v$
   on $\overline{B}(c, r / 2)$, satisfies
   $\|\mathrm{D}h_{c,r,v}(x) - \mathrm{id}\| \le C_{\mathrm{push}} \|v\| / r$ for a universal
   constant `Dynamics.pushConst > 0`, and is a global $C^\infty$ diffeomorphism whenever
   $C_{\mathrm{push}} \|v\| / r < 1$.
2. **Parallelogram selection lemma (`Dynamics.exists_clean_closest_pair`)**:
   in any real inner product space, given an invertible linear map $T$ and a finite sequence
   $a_0, \dots, a_{m-1}$ with at least two distinct values, choosing $i < j$ minimizing
   $\|T^{-1}(a_j - a_i)\|$ among distinct pairs and then minimizing $j - i$ ensures that every
   intermediate point $a_l$ ($i < l < j$) satisfies
   $\|T^{-1}(a_l - \frac{1}{2}(a_i + a_j))\| \ge \frac{\sqrt{3}}{2}\|T^{-1}(a_j - a_i)\|$.
3. **Pugh–Mai balanced frame lemma (`Dynamics.exists_pugh_balanced_frame`)**:
   for $d \ge 1$ and any invertible matrices $L_0, \dots, L_N \in \mathrm{GL}_d(\mathbb{R})$,
   minimizing $\sum_{k=0}^N \log \mathrm{tr}((L_k L_k^\top)^{-1} X)$ over
   $\{X \succ 0 \mid \det X = 1\}$ produces a symmetric positive-definite
   $T \in \mathrm{GL}_d(\mathbb{R})$ such that $C_k = ((L_k T)^\top)^{-1}$ satisfies
   $\sum_{k=0}^N \|C_k\|_F^{-2} C_k^\top C_k = \frac{N + 1}{d} I_d$.
4. **Pugh linear lift (`Dynamics.pughStepCount`, `Dynamics.exists_pugh_linear_lift`)**:
   given $d \ge 1$ and $\eta > 0$, for $N = N(d, \eta)$ steps and any $A_0, \dots, A_{N-1} \in
   \mathrm{GL}(\mathbb{R}^d)$ with prefix compositions $L_k$, a single linear equivalence $T$
   lifts any pair of points $u, v$ in the $T$-ellipsoid via $N + 1$ radial pushes $h_k$ with
   $\|\mathrm{D}h_k(x) - \mathrm{id}\| \le \eta$ whose support balls stay inside
   $L_k(c + T(B(0, \frac{3}{4} r)))$ (and inside $L_k(c + T(B(0, \frac{7}{10} r)))$ whenever
   $u, v$ lie within $\frac{1}{20} r$ of antipodal points $p, q$).
5. **Dimension-two witnesses**: positive and sharpness counterexamples in
   `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Dynamics.radialBump`, `Dynamics.pushConst`, `Dynamics.pushConst_pos`, `Dynamics.radialPush`,
  `Dynamics.radialPush_contDiff`, `Dynamics.radialPush_center`,
  `Dynamics.radialPush_eq_add_of_norm_le`, `Dynamics.radialPush_eq_self`,
  `Dynamics.radialPush_norm_sub_le`, `Dynamics.radialPush_fderiv_sub_id_norm_le`,
  `Dynamics.radialPush_bijective`, `Dynamics.radialPush_contDiff_symm`.
* `Dynamics.exists_clean_closest_pair`.
* `Dynamics.frobeniusNormSq`, `Dynamics.exists_pugh_balanced_frame`.
* `Dynamics.prefixCLE`, `Dynamics.pughStepCount`, `Dynamics.exists_pugh_linear_lift`,
  `Dynamics.exists_pugh_linear_lift_ball`, `Dynamics.exists_pugh_linear_lift_near_pair`.
* `Dynamics.radialPush_witness_finTwo`, `Dynamics.radialPush_not_bijective_witness_finTwo`,
  `Dynamics.pugh_linear_lift_witness_finTwo`, `Dynamics.closest_pair_witness_finTwo`,
  `Dynamics.not_exists_clean_closest_pair_const_finTwo`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff InnerProductSpace Matrix NNReal RealInnerProductSpace MatrixOrder Topology

namespace Dynamics

/-! ### 1. Radial $C^\infty$ Push Diffeomorphisms -/

section RadialPush

/-- Canonical smooth scalar bump function equal to `1` on `[-1/4, 1/4]` and supported in
`(-1, 1)`. -/
def radialBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1, by norm_num, by norm_num⟩

/-- `radialBump` evaluates to `1` at `0`. -/
@[simp]
theorem radialBump_zero : radialBump (0 : ℝ) = 1 :=
  radialBump.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_zero]
    norm_num [radialBump])

/-- `radialBump` evaluates to `1` on `[0, 1/4]`. -/
theorem radialBump_eq_one_of_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) :
    radialBump t = 1 :=
  radialBump.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg ht0]
    exact ht1)

/-- `radialBump` vanishes for `t ≥ 1`. -/
theorem radialBump_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : radialBump t = 0 :=
  radialBump.zero_of_le_dist (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (zero_le_one.trans ht)]
    exact ht)

private theorem deriv_radialBump_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    deriv (fun s : ℝ ↦ radialBump s) t = 0 := by
  have hwithin : HasDerivWithinAt (fun s : ℝ ↦ radialBump s) 0 (Set.Ici t) t := by
    refine (hasDerivWithinAt_const t (Set.Ici t) 0).congr_of_eventuallyEq_of_mem ?_
      Set.self_mem_Ici
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact radialBump_eq_zero_of_one_le (ht.trans hs)
  have hdiff : HasDerivAt (fun s : ℝ ↦ radialBump s)
      (deriv (fun s : ℝ ↦ radialBump s) t) t :=
    ((radialBump.contDiff (n := (1 : ℕ∞))).differentiable (by simp)).differentiableAt.hasDerivAt
  simpa using congrArg (fun φ : ℝ →L[ℝ] ℝ ↦ φ 1)
    ((uniqueDiffWithinAt_Ici t).eq hdiff.hasDerivWithinAt hwithin)

private theorem deriv_radialBump_eq_zero_of_le_neg_one {t : ℝ} (ht : t ≤ -1) :
    deriv (fun s : ℝ ↦ radialBump s) t = 0 := by
  have hwithin : HasDerivWithinAt (fun s : ℝ ↦ radialBump s) 0 (Set.Iic t) t := by
    refine (hasDerivWithinAt_const t (Set.Iic t) 0).congr_of_eventuallyEq_of_mem ?_
      Set.self_mem_Iic
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact radialBump.zero_of_le_dist (by
      have hs0 : s ≤ 0 := hs.trans (ht.trans (by norm_num))
      rw [Real.dist_eq, sub_zero, abs_of_nonpos hs0]
      change (1 : ℝ) ≤ -s
      linarith [show s ≤ -1 from hs.trans ht])
  have hdiff : HasDerivAt (fun s : ℝ ↦ radialBump s)
      (deriv (fun s : ℝ ↦ radialBump s) t) t :=
    ((radialBump.contDiff (n := (1 : ℕ∞))).differentiable (by simp)).differentiableAt.hasDerivAt
  simpa using congrArg (fun φ : ℝ →L[ℝ] ℝ ↦ φ 1)
    ((uniqueDiffWithinAt_Iic t).eq hdiff.hasDerivWithinAt hwithin)

private theorem bddAbove_range_norm_deriv_radialBump :
    BddAbove (Set.range fun t : ℝ ↦ ‖deriv (fun s : ℝ ↦ radialBump s) t‖) := by
  have hcont : Continuous fun t : ℝ ↦ ‖deriv (fun s : ℝ ↦ radialBump s) t‖ := by
    have hcd : ContDiff ℝ 1 (fun s : ℝ ↦ radialBump s) :=
      radialBump.contDiff (n := (1 : ℕ∞))
    exact (hcd.continuous_deriv (by simp)).norm
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont.continuousOn
  refine ⟨max M 0, ?_⟩
  rintro _ ⟨t, rfl⟩
  by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
  · exact (hM (Set.mem_image_of_mem _ ht)).trans (le_max_left _ _)
  · rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · simp [deriv_radialBump_eq_zero_of_le_neg_one ht.le]
    · simp [deriv_radialBump_eq_zero_of_one_le ht.le]

/-- Universal Lipschitz constant for the derivative of `radialPush` relative to `‖v‖ / r`. -/
def pushConst : ℝ :=
  2 * (sSup (Set.range fun t : ℝ ↦ ‖deriv (fun s : ℝ ↦ radialBump s) t‖) + 1)

/-- `pushConst` is strictly positive. -/
theorem pushConst_pos : 0 < pushConst := by
  have hnonneg :
      0 ≤ sSup (Set.range fun t : ℝ ↦ ‖deriv (fun s : ℝ ↦ radialBump s) t‖) :=
    Real.sSup_nonneg (by rintro _ ⟨t, rfl⟩; exact norm_nonneg _)
  rw [pushConst]; linarith

/-- Pointwise bound on `‖deriv radialBump t‖` in terms of `pushConst`. -/
theorem norm_deriv_radialBump_le (t : ℝ) :
    ‖deriv (fun s : ℝ ↦ radialBump s) t‖ ≤ pushConst / 2 := by
  have hle : ‖deriv (fun s : ℝ ↦ radialBump s) t‖ ≤
      sSup (Set.range fun s : ℝ ↦ ‖deriv (fun u : ℝ ↦ radialBump u) s‖) :=
    le_csSup bddAbove_range_norm_deriv_radialBump (Set.mem_range_self t)
  rw [pushConst]; linarith

/-- Radial $C^\infty$ push map centered at `c` with support radius `r` and center displacement `v`:
`radialPush c r v x = x + radialBump (‖x - c‖^2 / r^2) • v`. -/
def radialPush {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : E) (r : ℝ) (v x : E) : E :=
  x + radialBump (‖x - c‖ ^ 2 / r ^ 2) • v

/-- Definitional unfolding lemma for `radialPush`. -/
theorem radialPush_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : E) (r : ℝ) (v x : E) :
    radialPush c r v x = x + radialBump (‖x - c‖ ^ 2 / r ^ 2) • v :=
  rfl

section InnerProductPush

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `radialPush c r v` is infinitely smooth ($C^\infty$) on `E`. -/
theorem radialPush_contDiff (c : E) (r : ℝ) (v : E) :
    ContDiff ℝ ∞ (radialPush c r v) := by
  have hg : ContDiff ℝ ∞ (fun x : E ↦ ‖x - c‖ ^ 2 / r ^ 2) :=
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const (r ^ 2)
  have hb : ContDiff ℝ ∞ (fun x : E ↦ radialBump (‖x - c‖ ^ 2 / r ^ 2)) :=
    (radialBump.contDiff (n := (⊤ : ℕ∞))).comp hg
  exact contDiff_id.add (hb.smul contDiff_const)

/-- `radialPush c r v` sends the center `c` to `c + v`. -/
@[simp]
theorem radialPush_center (c : E) (r : ℝ) (v : E) :
    radialPush c r v c = c + v := by
  simp [radialPush_def]

/-- `radialPush c r v` acts as `x ↦ x + v` on `Metric.closedBall c (r / 2)`. -/
theorem radialPush_eq_add_of_norm_le {c v x : E} {r : ℝ} (hr : 0 < r)
    (hx : ‖x - c‖ ≤ r / 2) :
    radialPush c r v x = x + v := by
  rw [radialPush_def, radialBump_eq_one_of_le (by positivity) ?_, one_smul]
  rw [div_le_iff₀ (sq_pos_of_pos hr)]
  nlinarith [norm_nonneg (x - c)]

/-- `radialPush c r v` equals the identity outside the open ball `Metric.ball c r`. -/
theorem radialPush_eq_self {c v x : E} {r : ℝ} (hr : 0 < r) (hx : r ≤ ‖x - c‖) :
    radialPush c r v x = x := by
  rw [radialPush_def, radialBump_eq_zero_of_one_le ?_, zero_smul, add_zero]
  rw [one_le_div (sq_pos_of_pos hr)]
  exact sq_le_sq' (by linarith) hx

/-- The displacement of `radialPush c r v` from the identity is bounded by `‖v‖`. -/
theorem radialPush_norm_sub_le (c : E) (r : ℝ) (v x : E) :
    ‖radialPush c r v x - x‖ ≤ ‖v‖ := by
  rw [radialPush_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg radialBump.nonneg]
  exact mul_le_of_le_one_left (norm_nonneg v) radialBump.le_one

private theorem hasFDerivAt_radialPush_sub_id (c : E) (r : ℝ) (v x : E) :
    HasFDerivAt (fun y : E ↦ radialPush c r v y - y)
      ((deriv (fun s : ℝ ↦ radialBump s) (‖x - c‖ ^ 2 / r ^ 2) •
        ((2 / r ^ 2 : ℝ) • innerSL ℝ (x - c))).smulRight v) x := by
  have heq : (fun y : E ↦ radialPush c r v y - y) =
      fun y ↦ radialBump (‖y - c‖ ^ 2 / r ^ 2) • v := by
    ext y; simp [radialPush_def]
  rw [heq]
  have hnorm : HasFDerivAt (fun y : E ↦ ‖y - c‖ ^ 2) (2 • innerSL ℝ (x - c)) x := by
    simpa using ((hasFDerivAt_id x).sub_const c).norm_sq
  have hg : HasFDerivAt (fun y : E ↦ ‖y - c‖ ^ 2 / r ^ 2)
      ((2 / r ^ 2 : ℝ) • innerSL ℝ (x - c)) x := by
    have h1 : (r ^ 2)⁻¹ • (2 • innerSL ℝ (x - c)) =
        (2 / r ^ 2 : ℝ) • innerSL ℝ (x - c) := by
      ext w; simp [div_eq_inv_mul]; ring
    rw [← h1]
    simpa only [div_eq_inv_mul, smul_eq_mul] using hnorm.const_mul (r ^ 2)⁻¹
  have hb_deriv : HasDerivAt (fun s : ℝ ↦ radialBump s)
      (deriv (fun s : ℝ ↦ radialBump s) (‖x - c‖ ^ 2 / r ^ 2)) (‖x - c‖ ^ 2 / r ^ 2) :=
    ((radialBump.contDiff (n := (1 : ℕ∞))).differentiable (by simp)).differentiableAt.hasDerivAt
  exact (hb_deriv.comp_hasFDerivAt x hg).smul_const v

private theorem opNorm_smulRight_le (f : E →L[ℝ] ℝ) (v : E) :
    ‖f.smulRight v‖ ≤ ‖f‖ * ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg f) (norm_nonneg v)) fun y ↦ by
    rw [ContinuousLinearMap.smulRight_apply, norm_smul]
    calc ‖f y‖ * ‖v‖ ≤ (‖f‖ * ‖y‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (f.le_opNorm y) (norm_nonneg v)
      _ = ‖f‖ * ‖v‖ * ‖y‖ := by ring

/-- Explicit $C^1$ proximity bound for `radialPush`: `‖fderiv - id‖ ≤ pushConst * ‖v‖ / r`. -/
theorem radialPush_fderiv_sub_id_norm_le (c : E) {r : ℝ} (hr : 0 < r) (v x : E) :
    ‖fderiv ℝ (radialPush c r v) x - ContinuousLinearMap.id ℝ E‖ ≤
      pushConst * ‖v‖ / r := by
  have hdiff : DifferentiableAt ℝ (radialPush c r v) x :=
    ((radialPush_contDiff c r v).differentiable (by simp)).differentiableAt
  have hid : DifferentiableAt ℝ (fun y : E ↦ y) x := differentiableAt_id
  have hsub : fderiv ℝ (fun y : E ↦ radialPush c r v y - y) x =
      fderiv ℝ (radialPush c r v) x - ContinuousLinearMap.id ℝ E := by
    rw [fderiv_fun_sub hdiff hid, fderiv_fun_id]
  rw [← hsub, (hasFDerivAt_radialPush_sub_id c r v x).fderiv]
  by_cases hx : ‖x - c‖ < r
  · refine (opNorm_smulRight_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / r ^ 2), innerSL_apply_norm]
    have hbump := norm_deriv_radialBump_le (‖x - c‖ ^ 2 / r ^ 2)
    have hxc : ‖x - c‖ ≤ r := hx.le
    calc ‖deriv (fun s : ℝ ↦ radialBump s) (‖x - c‖ ^ 2 / r ^ 2)‖ *
          ((2 / r ^ 2) * ‖x - c‖) * ‖v‖
        ≤ (pushConst / 2) * ((2 / r ^ 2) * r) * ‖v‖ := by
          gcongr; exact div_nonneg pushConst_pos.le (by norm_num)
      _ = pushConst * ‖v‖ / r := by field_simp [hr.ne']
  · have hge : 1 ≤ ‖x - c‖ ^ 2 / r ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hr)]
      exact sq_le_sq' (by linarith [norm_nonneg (x - c)]) (not_lt.mp hx)
    rw [deriv_radialBump_eq_zero_of_one_le hge, zero_smul]
    have h0 : ((0 : E →L[ℝ] ℝ).smulRight v) = 0 := by ext y; simp
    rw [h0, norm_zero]
    exact div_nonneg (mul_nonneg pushConst_pos.le (norm_nonneg v)) hr.le

/-- When `pushConst * ‖v‖ / r < 1` and `E` is complete, `radialPush c r v` is a global
bijection on `E`. -/
theorem radialPush_bijective [CompleteSpace E] {c v : E} {r : ℝ} (hr : 0 < r)
    (hκ : pushConst * ‖v‖ / r < 1) :
    Function.Bijective (radialPush c r v) := by
  let K : ℝ≥0 := ⟨pushConst * ‖v‖ / r,
    div_nonneg (mul_nonneg pushConst_pos.le (norm_nonneg v)) hr.le⟩
  have hK : K < 1 := by exact_mod_cast hκ
  have hlip : ∀ y : E, ContractingWith K (fun x : E ↦ y - (radialPush c r v x - x)) := by
    intro y
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
    let φ : E → E := fun x ↦ y - (radialPush c r v x - x)
    have hdiff : ∀ x : E, DifferentiableAt ℝ φ x := fun x ↦ by
      have h1 : DifferentiableAt ℝ (radialPush c r v) x :=
        ((radialPush_contDiff c r v).differentiable (by simp)).differentiableAt
      have hid : DifferentiableAt ℝ (fun z : E ↦ z) x := differentiableAt_id
      exact (differentiableAt_const y).sub (h1.sub hid)
    have hderiv : ∀ x ∈ (Set.univ : Set E), ‖fderiv ℝ φ x‖ ≤ (K : ℝ) := by
      intro x _
      have h1 : DifferentiableAt ℝ (radialPush c r v) x :=
        ((radialPush_contDiff c r v).differentiable (by simp)).differentiableAt
      have hid : DifferentiableAt ℝ (fun z : E ↦ z) x := differentiableAt_id
      have hfd : fderiv ℝ φ x =
          -(fderiv ℝ (radialPush c r v) x - ContinuousLinearMap.id ℝ E) := by
        change fderiv ℝ (fun z ↦ y - (radialPush c r v z - z)) x = _
        rw [fderiv_const_sub, fderiv_fun_sub h1 hid, fderiv_fun_id]
      rw [hfd, norm_neg]
      exact radialPush_fderiv_sub_id_norm_le c hr v x
    have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hdiff x) hderiv
      (Set.mem_univ x₂) (Set.mem_univ x₁)
    simpa only [dist_eq_norm] using hmv
  constructor
  · intro x₁ x₂ hx
    have hfix₁ : x₁ = (radialPush c r v x₁) - (radialPush c r v x₁ - x₁) := by abel
    have hfix₂ : x₂ = (radialPush c r v x₁) - (radialPush c r v x₂ - x₂) := by
      rw [hx]; abel
    exact ((hlip (radialPush c r v x₁)).fixedPoint_unique hfix₁.symm).trans
      ((hlip (radialPush c r v x₁)).fixedPoint_unique hfix₂.symm).symm
  · intro y
    obtain ⟨x, hx, -⟩ := (hlip y).exists_fixedPoint 0 (edist_ne_top _ _)
    refine ⟨x, ?_⟩
    have hx' : radialPush c r v x = x + (y - x) := by
      have : y - (radialPush c r v x - x) = x := hx
      calc radialPush c r v x = x + (y - (y - (radialPush c r v x - x))) := by abel
        _ = x + (y - x) := by rw [this]
    rw [hx']; abel

/-- When `pushConst * ‖v‖ / r < 1` and `E` is complete, the global inverse of `radialPush c r v`
is also $C^\infty$. -/
theorem radialPush_contDiff_symm [CompleteSpace E] {c v : E} {r : ℝ} (hr : 0 < r)
    (hκ : pushConst * ‖v‖ / r < 1) :
    ContDiff ℝ ∞ (Equiv.ofBijective (radialPush c r v) (radialPush_bijective hr hκ)).symm := by
  let e := Equiv.ofBijective (radialPush c r v) (radialPush_bijective hr hκ)
  rw [contDiff_iff_contDiffAt]
  intro y
  let x := e.symm y
  have hnorm : ‖(1 : E →L[ℝ] E) - fderiv ℝ (radialPush c r v) x‖ < 1 := by
    rw [norm_sub_rev]
    exact (radialPush_fderiv_sub_id_norm_le c hr v x).trans_lt hκ
  have hunit : IsUnit (fderiv ℝ (radialPush c r v) x) := by
    have heq : fderiv ℝ (radialPush c r v) x =
        (1 : E →L[ℝ] E) - ((1 : E →L[ℝ] E) - fderiv ℝ (radialPush c r v) x) := by abel
    rw [heq]
    exact isUnit_one_sub_of_norm_lt_one hnorm
  obtain ⟨f', hf'⟩ := hunit
  let f'_cle : E ≃L[ℝ] E := ContinuousLinearEquiv.ofUnit f'
  have hcd : ContDiffAt ℝ ∞ (radialPush c r v) x := (radialPush_contDiff c r v).contDiffAt
  have hfderiv : HasFDerivAt (radialPush c r v) (f'_cle : E →L[ℝ] E) x := by
    change HasFDerivAt (radialPush c r v) (f' : E →L[ℝ] E) x
    rw [hf']
    exact (hcd.differentiableAt (by simp)).hasFDerivAt
  have heq : (e.symm : E → E) =ᶠ[𝓝 y] ContDiffAt.localInverse hcd hfderiv (by simp) := by
    have hmem : radialPush c r v x = y := e.apply_symm_apply y
    have hopen : ∀ᶠ z in 𝓝 y,
        radialPush c r v (ContDiffAt.localInverse hcd hfderiv (by simp) z) = z := by
      simpa [hmem, ContDiffAt.localInverse] using
        (ContDiffAt.hasStrictFDerivAt hcd hfderiv (by simp)).eventually_right_inverse
    filter_upwards [hopen] with z hz
    exact e.injective (by simpa [e] using hz.symm)
  have hinv_cd : ContDiffAt ℝ ∞ (ContDiffAt.localInverse hcd hfderiv (by simp)) y := by
    have hmem : radialPush c r v x = y := e.apply_symm_apply y
    simpa [hmem] using ContDiffAt.to_localInverse hcd hfderiv (by simp)
  exact hinv_cd.congr_of_eventuallyEq heq

end InnerProductPush

end RadialPush

/-! ### 2. Parallelogram Selection Lemma -/

section ParallelogramSelection

/-- **Parallelogram selection lemma**: given an invertible continuous linear map `T` on a real
inner product space `E` and a finite sequence `a : Fin m → E` taking at least two distinct values,
there exist indices `i < j` with `a i ≠ a j` minimizing `‖T.symm (a j - a i)‖` such that every
intermediate point `a l` (`i < l < j`) satisfies
`(Real.sqrt 3 / 2) * ‖T.symm (a j - a i)‖ ≤ ‖T.symm (a l - (1 / 2 : ℝ) • (a i + a j))‖`. -/
theorem exists_clean_closest_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E ≃L[ℝ] E) {m : ℕ} (a : Fin m → E) (hne : ∃ p q : Fin m, a p ≠ a q) :
    ∃ i j : Fin m, i < j ∧ a i ≠ a j ∧
      (∀ i' j' : Fin m, i' < j' → a i' ≠ a j' →
        ‖T.symm (a j - a i)‖ ≤ ‖T.symm (a j' - a i')‖) ∧
      ∀ l : Fin m, i < l → l < j →
        (Real.sqrt 3 / 2) * ‖T.symm (a j - a i)‖ ≤
          ‖T.symm (a l - ((1 / 2 : ℝ) • (a i + a j)))‖ := by
  classical
  let b : Fin m → E := fun k ↦ T.symm (a k)
  let S : Finset (Fin m × Fin m) :=
    Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ a p.1 ≠ a p.2
  have hS_ne : S.Nonempty := by
    obtain ⟨p, q, hpq⟩ := hne
    rcases lt_trichotomy p q with h | rfl | h
    · exact ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hpq⟩⟩
    · exact (hpq rfl).elim
    · exact ⟨(q, p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hpq.symm⟩⟩
  obtain ⟨⟨i₀, j₀⟩, hS₀, hmin_dist⟩ :=
    S.exists_min_image (fun p ↦ ‖b p.2 - b p.1‖) hS_ne
  let r : ℝ := ‖b j₀ - b i₀‖
  let Smin : Finset (Fin m × Fin m) :=
    S.filter fun p : Fin m × Fin m ↦ ‖b p.2 - b p.1‖ = r
  have hSmin_ne : Smin.Nonempty := ⟨(i₀, j₀), Finset.mem_filter.mpr ⟨hS₀, rfl⟩⟩
  obtain ⟨⟨i, j⟩, hSmin, hmin_span⟩ :=
    Smin.exists_min_image (fun p : Fin m × Fin m ↦ (p.2 : ℕ) - (p.1 : ℕ)) hSmin_ne
  rw [Finset.mem_filter] at hSmin
  obtain ⟨hS_ij, hr_ij⟩ := hSmin
  rw [Finset.mem_filter] at hS_ij
  obtain ⟨_, hij, haij⟩ := hS_ij
  refine ⟨i, j, hij, haij, ?_, ?_⟩
  · intro i' j' hi'j' hai'j'
    have hmem : (i', j') ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'j', hai'j'⟩
    simpa [b, hr_ij, r, map_sub] using hmin_dist (i', j') hmem
  · intro l hil hlj
    have hli : a l ≠ a i := fun hEq ↦ by
      have hmemS : (l, j) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlj, hEq.symm ▸ haij⟩
      have hdist : ‖b j - b l‖ = r := by simpa [b, hEq] using hr_ij
      have hspan := hmin_span (l, j) (Finset.mem_filter.mpr ⟨hmemS, hdist⟩)
      dsimp at hspan
      have h1 : (i : ℕ) < (l : ℕ) := hil
      have h2 : (l : ℕ) < (j : ℕ) := hlj
      omega
    have hjl : a j ≠ a l := fun hEq ↦ by
      have hmemS : (i, l) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hil, hEq ▸ haij⟩
      have hdist : ‖b l - b i‖ = r := by simpa [b, hEq] using hr_ij
      have hspan := hmin_span (i, l) (Finset.mem_filter.mpr ⟨hmemS, hdist⟩)
      dsimp at hspan
      have h1 : (i : ℕ) < (l : ℕ) := hil
      have h2 : (l : ℕ) < (j : ℕ) := hlj
      omega
    have h1 : r ≤ ‖b l - b i‖ :=
      hmin_dist (i, l) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hil, hli.symm⟩)
    have h2 : r ≤ ‖b j - b l‖ :=
      hmin_dist (l, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlj, hjl.symm⟩)
    have hpara := parallelogram_law_with_norm ℝ (b l - b i) (b l - b j)
    have hsub : (b l - b i) - (b l - b j) = b j - b i := by abel
    have hadd : (b l - b i) + (b l - b j) =
        (2 : ℝ) • T.symm (a l - ((1 / 2 : ℝ) • (a i + a j))) := by
      simp only [b, map_sub, map_smul, map_add]; module
    rw [hsub, hadd, hr_ij, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos] at hpara
    have hr_nn : 0 ≤ r := norm_nonneg _
    have h2' : r ≤ ‖b l - b j‖ := by simpa only [norm_sub_rev] using h2
    have hsq1 : r ^ 2 ≤ ‖b l - b i‖ ^ 2 := by nlinarith
    have hsq2 : r ^ 2 ≤ ‖b l - b j‖ ^ 2 := by nlinarith
    have h4 : 3 * r ^ 2 ≤ 4 * ‖T.symm (a l - ((1 / 2 : ℝ) • (a i + a j)))‖ ^ 2 := by nlinarith
    have hgoal_sq : ((Real.sqrt 3 / 2) * r) ^ 2 ≤
        ‖T.symm (a l - ((1 / 2 : ℝ) • (a i + a j)))‖ ^ 2 := by
      calc ((Real.sqrt 3 / 2) * r) ^ 2 = (Real.sqrt 3 ^ 2 / 4) * r ^ 2 := by ring
        _ = (3 / 4) * r ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
        _ ≤ ‖T.symm (a l - ((1 / 2 : ℝ) • (a i + a j)))‖ ^ 2 := by linarith
    have hr_eq : ‖T.symm (a j - a i)‖ = r := by simpa [b, map_sub] using hr_ij
    rw [hr_eq]
    nlinarith [norm_nonneg (T.symm (a l - ((1 / 2 : ℝ) • (a i + a j)))),
      show 0 ≤ (Real.sqrt 3 / 2) * r by positivity]

end ParallelogramSelection

/-! ### 3. Pugh–Mai Balanced Frame Lemma -/

section BalancedFrame

/-- Squared Frobenius norm `(Mᵀ * M).trace` of a real square matrix `M`. -/
def frobeniusNormSq {n : Type*} [Fintype n] (M : Matrix n n ℝ) : ℝ :=
  (Mᵀ * M).trace

/-- Definitional unfolding lemma for `frobeniusNormSq`. -/
theorem frobeniusNormSq_def {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    frobeniusNormSq M = (Mᵀ * M).trace :=
  rfl

/-- `frobeniusNormSq M` equals the sum of the squares of all entries of `M`. -/
theorem frobeniusNormSq_eq_sum_sq {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    frobeniusNormSq M = ∑ i, ∑ j, M i j ^ 2 := by
  simp only [frobeniusNormSq_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, sq]
  exact Finset.sum_comm

/-- `frobeniusNormSq M` is always nonnegative. -/
theorem frobeniusNormSq_nonneg {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    0 ≤ frobeniusNormSq M := by
  rw [frobeniusNormSq_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `frobeniusNormSq M = 0` if and only if `M = 0`. -/
@[simp]
theorem frobeniusNormSq_eq_zero_iff {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    frobeniusNormSq M = 0 ↔ M = 0 := by
  rw [frobeniusNormSq_eq_sum_sq]
  constructor
  · intro h
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j
      (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hj
  · rintro rfl; simp

/-- An invertible matrix on a nonempty finite index type has strictly positive squared Frobenius
norm. -/
theorem frobeniusNormSq_pos_of_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.det ≠ 0) :
    0 < frobeniusNormSq M := by
  refine (frobeniusNormSq_nonneg M).lt_of_ne' fun h0 ↦ ?_
  rw [frobeniusNormSq_eq_zero_iff] at h0; exact hM (h0 ▸ Matrix.det_zero)

/-- Operator norm bound by the Frobenius norm on `EuclideanSpace ℝ n`. -/
theorem norm_toEuclideanLin_le_sqrt_frobeniusNormSq {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    ‖M.toEuclideanLin x‖ ≤ Real.sqrt (frobeniusNormSq M) * ‖x‖ := by
  have hsq : ‖M.toEuclideanLin x‖ ^ 2 ≤ frobeniusNormSq M * ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, frobeniusNormSq_eq_sum_sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) (fun j ↦ x j)
  have hsq' : ‖M.toEuclideanLin x‖ ^ 2 ≤ (Real.sqrt (frobeniusNormSq M) * ‖x‖) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt (frobeniusNormSq_nonneg M)]
  nlinarith [norm_nonneg (M.toEuclideanLin x),
    show 0 ≤ Real.sqrt (frobeniusNormSq M) * ‖x‖ by positivity]

private theorem isSymm_of_isHermitian_real {n : Type*} {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    Aᵀ = A := by simpa using hA.eq

private theorem posSemidef_of_eigenvalues_ge {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {c : ℝ} (hc : ∀ i, c ≤ hA.eigenvalues i) :
    c • (1 : Matrix n n ℝ) ≤ A := by
  rw [Matrix.le_iff]
  have hdiag : (Matrix.diagonal fun i ↦ hA.eigenvalues i - c) =
      Matrix.diagonal hA.eigenvalues - c • (1 : Matrix n n ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  have hspec : A = Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hA.eigenvectorUnitary
      (Matrix.diagonal hA.eigenvalues) := by
    simpa [RCLike.ofReal_real_eq_id] using hA.spectral_theorem
  have hsub : A - c • (1 : Matrix n n ℝ) = Unitary.conjStarAlgAut ℝ (Matrix n n ℝ)
      hA.eigenvectorUnitary (Matrix.diagonal fun i ↦ hA.eigenvalues i - c) := by
    rw [hdiag, map_sub, map_smul, map_one, ← hspec]
  rw [hsub, Unitary.conjStarAlgAut_apply,
    Matrix.IsUnit.posSemidef_star_right_conjugate_iff Unitary.isUnit_coe,
    Matrix.posSemidef_diagonal_iff]
  intro i; linarith [hc i]

private theorem le_smul_one_of_eigenvalues_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {b : ℝ} (hb : ∀ i, hA.eigenvalues i ≤ b) :
    A ≤ b • (1 : Matrix n n ℝ) := by
  rw [Matrix.le_iff]
  have hdiag : (Matrix.diagonal fun i ↦ b - hA.eigenvalues i) =
      b • (1 : Matrix n n ℝ) - Matrix.diagonal hA.eigenvalues := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  have hspec : A = Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hA.eigenvectorUnitary
      (Matrix.diagonal hA.eigenvalues) := by
    simpa [RCLike.ofReal_real_eq_id] using hA.spectral_theorem
  have hsub : b • (1 : Matrix n n ℝ) - A = Unitary.conjStarAlgAut ℝ (Matrix n n ℝ)
      hA.eigenvectorUnitary (Matrix.diagonal fun i ↦ b - hA.eigenvalues i) := by
    rw [hdiag, map_sub, map_smul, map_one, ← hspec]
  rw [hsub, Unitary.conjStarAlgAut_apply,
    Matrix.IsUnit.posSemidef_star_right_conjugate_iff Unitary.isUnit_coe,
    Matrix.posSemidef_diagonal_iff]
  intro i; linarith [hb i]

private theorem posSemidef_trace_mul_nonneg {n : Type*} [Fintype n]
    {P X : Matrix n n ℝ} (hP : P.PosSemidef) (hX : X.PosSemidef) : 0 ≤ (P * X).trace := by
  classical
  have htr : (P * X).trace = ((CFC.sqrt X)ᴴ * P * CFC.sqrt X).trace := by
    calc (P * X).trace = (P * (CFC.sqrt X * (CFC.sqrt X)ᵀ)).trace := by
          rw [hX.sqrt_mul_transpose_sqrt]
      _ = ((CFC.sqrt X)ᵀ * (P * CFC.sqrt X)).trace := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = ((CFC.sqrt X)ᴴ * P * CFC.sqrt X).trace := by
          rw [Matrix.mul_assoc, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [htr]
  exact (Matrix.PosSemidef.conjTranspose_mul_mul_same hP (CFC.sqrt X)).trace_nonneg

private theorem posDef_trace_mul_ge {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {G X : Matrix n n ℝ} (hG : G.PosDef) (hX : X.PosDef) :
    (Finset.univ.inf' Finset.univ_nonempty hG.1.eigenvalues) * X.trace ≤ (G * X).trace := by
  set c := Finset.univ.inf' Finset.univ_nonempty hG.1.eigenvalues
  have hP : (G - c • (1 : Matrix n n ℝ)).PosSemidef := Matrix.nonneg_iff_posSemidef.mp
    (sub_nonneg.mpr
      (posSemidef_of_eigenvalues_ge hG.1 fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)))
  have htr : 0 ≤ ((G - c • (1 : Matrix n n ℝ)) * X).trace :=
    posSemidef_trace_mul_nonneg hP hX.posSemidef
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
    smul_eq_mul] at htr
  linarith

private theorem posDef_trace_mul_pos {n : Type*} [Fintype n] [Nonempty n]
    {G X : Matrix n n ℝ} (hG : G.PosDef) (hX : X.PosDef) : 0 < (G * X).trace := by
  classical
  have hc_pos : 0 < Finset.univ.inf' Finset.univ_nonempty hG.1.eigenvalues :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hG.eigenvalues_pos i
  exact (mul_pos hc_pos hX.trace_pos).trans_le (posDef_trace_mul_ge hG hX)

private theorem trace_ge_card_of_posDef_det_one {d : ℕ} [NeZero d]
    {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef) (hdet : X.det = 1) : (d : ℝ) ≤ X.trace := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  let w : Fin d → ℝ := fun _ ↦ (d : ℝ)⁻¹
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ w i := fun _ _ ↦ by positivity
  have hw1 : ∑ i ∈ (Finset.univ : Finset (Fin d)), w i = 1 := by
    simp [w, Finset.sum_const, hd_pos.ne']
  have hlam0 : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ hX.1.eigenvalues i :=
    fun i _ ↦ (hX.eigenvalues_pos i).le
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w hX.1.eigenvalues hw0 hw1 hlam0
  have hprod : ∏ i : Fin d, hX.1.eigenvalues i ^ w i = 1 := by
    have hdet' : ∏ i : Fin d, hX.1.eigenvalues i = 1 := by
      simpa using hX.1.det_eq_prod_eigenvalues.symm.trans hdet
    change ∏ i : Fin d, hX.1.eigenvalues i ^ (d : ℝ)⁻¹ = 1
    rw [Real.finsetProd_rpow Finset.univ hX.1.eigenvalues hlam0 (d : ℝ)⁻¹, hdet', Real.one_rpow]
  have hsum : ∑ i : Fin d, w i * hX.1.eigenvalues i = (d : ℝ)⁻¹ * X.trace := by
    simp only [w, ← Finset.mul_sum]; congr 1; simpa using hX.1.trace_eq_sum_eigenvalues.symm
  rw [hprod, hsum, ← div_eq_inv_mul, one_le_div hd_pos] at hamgm; exact hamgm

private theorem continuousOn_sum {α ι : Type*} [TopologicalSpace α] {s : Set α}
    (t : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem exists_min_log_trace_posDef_det_one {d : ℕ} [NeZero d] {N : ℕ}
    (G : Fin (N + 1) → Matrix (Fin d) (Fin d) ℝ) (hG : ∀ k, (G k).PosDef) :
    ∃ X : Matrix (Fin d) (Fin d) ℝ, X.PosDef ∧ X.det = 1 ∧
      ∀ Y : Matrix (Fin d) (Fin d) ℝ, Y.PosDef → Y.det = 1 →
        ∑ k, Real.log (G k * X).trace ≤ ∑ k, Real.log (G k * Y).trace := by
  let F : Matrix (Fin d) (Fin d) ℝ → ℝ := fun X ↦ ∑ k, Real.log (G k * X).trace
  let c : Fin (N + 1) → ℝ := fun k ↦
    Finset.univ.inf' Finset.univ_nonempty (hG k).1.eigenvalues
  have hc_pos : ∀ k, 0 < c k := fun k ↦
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ (hG k).eigenvalues_pos i
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  let B₀ : ℝ := F 1 - ∑ k ∈ Finset.univ.erase (0 : Fin (N + 1)), Real.log (c k * d)
  let M : ℝ := max 1 (Real.exp B₀ / c 0)
  let a : ℝ := (M ^ (d - 1))⁻¹
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ha_pos : 0 < a := by positivity
  let K : Set (Matrix (Fin d) (Fin d) ℝ) := Set.Icc (a • (1 : Matrix (Fin d) (Fin d) ℝ))
    (M • (1 : Matrix (Fin d) (Fin d) ℝ))
  have hK_posDef : ∀ X ∈ K, X.PosDef := fun X hX ↦ by
    have ha_pd : (a • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
      (Matrix.PosDef.one (n := Fin d) (R := ℝ)).smul ha_pos
    have hdiff : (X - a • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hX.1)
    convert ha_pd.add_posSemidef hdiff using 1
    abel
  let S : Set (Matrix (Fin d) (Fin d) ℝ) := {X ∈ K | X.det = 1 ∧ F X ≤ F 1}
  have hF_cont : ContinuousOn F K :=
    continuousOn_sum Finset.univ (fun k X ↦ Real.log (G k * X).trace) fun k _ ↦
      ContinuousOn.log (f := fun X ↦ (G k * X).trace)
        ((continuous_const.matrix_mul continuous_id).matrix_trace.continuousOn)
        fun X hX ↦ (posDef_trace_mul_pos (hG k) (hK_posDef X hX)).ne'
  have hS_closed : IsClosed S := by
    have h1 := hF_cont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := F 1))
    have h2 : IsClosed {X : Matrix (Fin d) (Fin d) ℝ | X.det = 1} :=
      isClosed_eq continuous_id.matrix_det continuous_const
    have hEq : S = (K ∩ {X | F X ≤ F 1}) ∩ {X | X.det = 1} := by
      ext X; simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    rw [hEq]; exact h1.inter h2
  have h_sublevel_mem : ∀ {X : Matrix (Fin d) (Fin d) ℝ},
      X.PosDef → X.det = 1 → F X ≤ F 1 → X ∈ K := by
    intro X hX hdet hFX
    have htr_ge : (d : ℝ) ≤ X.trace := trace_ge_card_of_posDef_det_one hX hdet
    have hterm_ge : ∀ k, Real.log (c k * d) ≤ Real.log (G k * X).trace := fun k ↦
      Real.log_le_log (mul_pos (hc_pos k) hd_pos)
        ((mul_le_mul_of_nonneg_left htr_ge (hc_pos k).le).trans (posDef_trace_mul_ge (hG k) hX))
    have h0_le : Real.log (G 0 * X).trace ≤ B₀ := by
      have hsplit : F X = Real.log (G 0 * X).trace +
          ∑ k ∈ Finset.univ.erase (0 : Fin (N + 1)), Real.log (G k * X).trace :=
        (Finset.add_sum_erase Finset.univ (fun k ↦ Real.log (G k * X).trace)
          (Finset.mem_univ 0)).symm
      have hsum_ge : ∑ k ∈ Finset.univ.erase (0 : Fin (N + 1)), Real.log (c k * d) ≤
          ∑ k ∈ Finset.univ.erase (0 : Fin (N + 1)), Real.log (G k * X).trace :=
        Finset.sum_le_sum fun k _ ↦ hterm_ge k
      linarith
    have htr_le : X.trace ≤ M := by
      have hexp : (G 0 * X).trace ≤ Real.exp B₀ := by
        rw [← Real.exp_log (posDef_trace_mul_pos (hG 0) hX)]
        exact Real.exp_le_exp.mpr h0_le
      exact ((le_div_iff₀' (hc_pos 0)).mpr
        ((posDef_trace_mul_ge (hG 0) hX).trans hexp)).trans (le_max_right _ _)
    have heig_le : ∀ i, hX.1.eigenvalues i ≤ M := fun i ↦ by
      have hsum_eig : ∑ j : Fin d, hX.1.eigenvalues j = X.trace := by
        simpa using hX.1.trace_eq_sum_eigenvalues.symm
      exact (Finset.single_le_sum (fun j _ ↦ (hX.eigenvalues_pos j).le)
        (Finset.mem_univ i)).trans (hsum_eig.le.trans htr_le)
    have heig_ge : ∀ i, a ≤ hX.1.eigenvalues i := fun i ↦ by
      have hprod_eig : ∏ j : Fin d, hX.1.eigenvalues j = 1 := by
        simpa using hX.1.det_eq_prod_eigenvalues.symm.trans hdet
      have hsplit : hX.1.eigenvalues i * ∏ j ∈ Finset.univ.erase i, hX.1.eigenvalues j = 1 := by
        rwa [Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hprod_pos : 0 < ∏ j ∈ Finset.univ.erase i, hX.1.eigenvalues j :=
        Finset.prod_pos fun j _ ↦ hX.eigenvalues_pos j
      have hprod_le : ∏ j ∈ Finset.univ.erase i, hX.1.eigenvalues j ≤ M ^ (d - 1) := by
        calc ∏ j ∈ Finset.univ.erase i, hX.1.eigenvalues j
            ≤ ∏ _j ∈ Finset.univ.erase i, M := Finset.prod_le_prod₀
              (fun j _ ↦ (hX.eigenvalues_pos j).le) (fun j _ ↦ heig_le j)
          _ = M ^ (d - 1) := by
              rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      rw [eq_inv_of_mul_eq_one_left hsplit]
      exact inv_anti₀ hprod_pos hprod_le
    exact ⟨posSemidef_of_eigenvalues_ge hX.1 heig_ge, le_smul_one_of_eigenvalues_le hX.1 heig_le⟩
  have h1_mem : (1 : Matrix (Fin d) (Fin d) ℝ) ∈ S :=
    ⟨h_sublevel_mem Matrix.PosDef.one Matrix.det_one le_rfl, Matrix.det_one, le_rfl⟩
  have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed fun X hX ↦ hX.1
  obtain ⟨Xstar, hXstar_mem, hXstar_min⟩ :=
    hS_compact.exists_isMinOn ⟨1, h1_mem⟩ (hF_cont.mono fun X hX ↦ hX.1)
  refine ⟨Xstar, hK_posDef Xstar hXstar_mem.1, hXstar_mem.2.1, fun Y hY hYdet ↦ ?_⟩
  by_cases hFY : F Y ≤ F 1
  · exact hXstar_min ⟨h_sublevel_mem hY hYdet hFY, hYdet, hFY⟩
  · exact hXstar_mem.2.2.trans (le_of_not_ge hFY)

/-- **Pugh–Mai balanced frame lemma**: for `d ≥ 1` and any finite family of invertible matrices
`L : Fin (N + 1) → GL (Fin d) ℝ`, there exists a symmetric positive-definite matrix
`T : GL (Fin d) ℝ` such that setting
`C k := ((L k * T : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)⁻¹ᵀ`,
we have `∑ k, (frobeniusNormSq (C k))⁻¹ • ((C k)ᵀ * C k) = ((N + 1 : ℝ) / (d : ℝ)) • 1`. -/
theorem exists_pugh_balanced_frame {d : ℕ} [NeZero d] {N : ℕ}
    (L : Fin (N + 1) → Matrix.GeneralLinearGroup (Fin d) ℝ) :
    ∃ T : Matrix.GeneralLinearGroup (Fin d) ℝ, (T : Matrix (Fin d) (Fin d) ℝ).PosDef ∧
      let C : Fin (N + 1) → Matrix (Fin d) (Fin d) ℝ :=
        fun k ↦ (((L k * T : Matrix.GeneralLinearGroup (Fin d) ℝ) :
          Matrix (Fin d) (Fin d) ℝ)⁻¹)ᵀ
      (∀ k, (C k).det ≠ 0 ∧ 0 < frobeniusNormSq (C k)) ∧
      ∑ k : Fin (N + 1), (frobeniusNormSq (C k))⁻¹ • ((C k)ᵀ * C k) =
        (((N + 1 : ℝ) / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  let B : Fin (N + 1) → Matrix (Fin d) (Fin d) ℝ :=
    fun k ↦ (((L k : Matrix (Fin d) (Fin d) ℝ)⁻¹)ᵀ)
  have hB_unit : ∀ k, IsUnit (B k) := fun k ↦ by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv]
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero (L k).det_ne_zero)
  let G : Fin (N + 1) → Matrix (Fin d) (Fin d) ℝ := fun k ↦ (B k)ᵀ * B k
  have hG_posDef : ∀ k, (G k).PosDef := fun k ↦ by
    simpa [G] using Matrix.PosDef.conjTranspose_mul_self (B k)
      (Matrix.mulVec_injective_iff_isUnit.mpr (hB_unit k))
  obtain ⟨Xstar, hXstar_posDef, hXstar_det, hXstar_min⟩ :=
    exists_min_log_trace_posDef_det_one G hG_posDef
  let Q : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt Xstar
  have hQ_posSemidef : Q.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Xstar)
  have hQ_symm : Qᵀ = Q := isSymm_of_isHermitian_real hQ_posSemidef.isHermitian
  have hQQ : Q * Q = Xstar := CFC.sqrt_mul_sqrt_self Xstar hXstar_posDef.posSemidef.nonneg
  have hQ_det_ne : Q.det ≠ 0 := fun h0 ↦ by
    have := hXstar_posDef.det_pos
    rw [← hQQ, Matrix.det_mul, h0, mul_zero] at this
    exact lt_irrefl 0 this
  have hQ_unit : IsUnit Q :=
    (Matrix.isUnit_iff_isUnit_det Q).mpr (isUnit_iff_ne_zero.mpr hQ_det_ne)
  have hQ_posDef : Q.PosDef := by
    rw [hQ_posSemidef.isHermitian.posDef_iff_eigenvalues_pos]
    intro i
    refine (hQ_posSemidef.eigenvalues_nonneg i).lt_of_ne' fun hi0 ↦ hQ_det_ne ?_
    rw [hQ_posSemidef.isHermitian.det_eq_prod_eigenvalues]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi0
  let Qgl : Matrix.GeneralLinearGroup (Fin d) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero Q hQ_det_ne
  let T : Matrix.GeneralLinearGroup (Fin d) ℝ := Qgl⁻¹
  have hT_coe : (T : Matrix (Fin d) (Fin d) ℝ) = Q⁻¹ := by
    simp [T, Qgl]
  have hT_posDef : (T : Matrix (Fin d) (Fin d) ℝ).PosDef := by
    rw [hT_coe]; exact hQ_posDef.inv
  let C : Fin (N + 1) → Matrix (Fin d) (Fin d) ℝ :=
    fun k ↦ (((L k * T : Matrix.GeneralLinearGroup (Fin d) ℝ) :
      Matrix (Fin d) (Fin d) ℝ)⁻¹)ᵀ
  have hC_eq : ∀ k, C k = B k * Q := fun k ↦ by
    have hLT_inv : (((L k * T : Matrix.GeneralLinearGroup (Fin d) ℝ) :
        Matrix (Fin d) (Fin d) ℝ)⁻¹) = Q * (L k : Matrix (Fin d) (Fin d) ℝ)⁻¹ := by
      rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_inv_rev, hT_coe,
        Matrix.nonsing_inv_nonsing_inv Q (isUnit_iff_ne_zero.mpr hQ_det_ne)]
    rw [show C k = (((L k * T : Matrix.GeneralLinearGroup (Fin d) ℝ) :
        Matrix (Fin d) (Fin d) ℝ)⁻¹)ᵀ from rfl, hLT_inv, Matrix.transpose_mul, hQ_symm]
  have hC_det : ∀ k, (C k).det ≠ 0 := fun k ↦ by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero (L k * T).det_ne_zero
  have hC_norm_pos : ∀ k, 0 < frobeniusNormSq (C k) :=
    fun k ↦ frobeniusNormSq_pos_of_det_ne_zero (hC_det k)
  let Sstar : Matrix (Fin d) (Fin d) ℝ :=
    ∑ k : Fin (N + 1), (frobeniusNormSq (C k))⁻¹ • ((C k)ᵀ * C k)
  have hSstar_symm : Sstarᵀ = Sstar := by
    simp only [Sstar, Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hSstar_trace : Sstar.trace = (N + 1 : ℝ) := by
    simp only [Sstar, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    have hterm : ∀ k : Fin (N + 1), (frobeniusNormSq (C k))⁻¹ * ((C k)ᵀ * C k).trace = 1 :=
      fun k ↦ by rw [← frobeniusNormSq_def]; exact inv_mul_cancel₀ (hC_norm_pos k).ne'
    simp [hterm]
  have h_orth : ∀ H : Matrix (Fin d) (Fin d) ℝ, Hᵀ = H → H.trace = 0 →
      (Sstar * H).trace = 0 := by
    intro H hH_symm hH_trace
    open scoped Matrix.Norms.L2Operator in
    let := Matrix.l2OpNormedAlgebraReal (n := Fin d) (𝕜 := ℝ)
    let X : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ Q * NormedSpace.exp (t • H) * Q
    have htH : ∀ t : ℝ, (t • H).IsHermitian := fun t ↦ by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
        Matrix.conjTranspose_eq_transpose_of_trivial, hH_symm]
    have hX_posDef : ∀ t : ℝ, (X t).PosDef := fun t ↦ by
      have hQ_inj : Function.Injective Q.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hQ_unit
      simpa only [X, Matrix.conjTranspose_eq_transpose_of_trivial, hQ_symm] using
        (htH t).posDef_exp.conjTranspose_mul_mul_same hQ_inj
    have hX_det : ∀ t : ℝ, (X t).det = 1 := fun t ↦ by
      have hexp_det : (NormedSpace.exp (t • H)).det = 1 :=
        (htH t).det_exp_eq_one_iff.mpr (by simp [hH_trace])
      calc (X t).det = Q.det * (NormedSpace.exp (t • H)).det * Q.det := by
            simp [X, Matrix.det_mul]
        _ = (Q * Q).det := by rw [hexp_det, mul_one, Matrix.det_mul]
        _ = 1 := by rw [hQQ, hXstar_det]
    have hX0 : X 0 = Xstar := by simp [X, hQQ]
    let g : ℝ → ℝ := fun t ↦ ∑ k, Real.log (G k * X t).trace
    have hg_min : IsMinOn g Set.univ 0 := fun t _ ↦ by
      dsimp only [g]; rw [hX0]; exact hXstar_min (X t) (hX_posDef t) (hX_det t)
    have hX_deriv : HasDerivAt X (Q * H * Q) 0 := by
      have hexp : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • H)) H 0 := by
        simpa using hasDerivAt_exp_smul_const H (0 : ℝ)
      exact ((hasDerivAt_const (0 : ℝ) Q).mul hexp).mul (hasDerivAt_const (0 : ℝ) Q)
        |>.congr_deriv (by simp)
    have hg_deriv : HasDerivAt g (Sstar * H).trace 0 := by
      have hterm_deriv : ∀ k, HasDerivAt (fun t : ℝ ↦ Real.log (G k * X t).trace)
          ((frobeniusNormSq (C k))⁻¹ * ((C k)ᵀ * C k * H).trace) 0 := fun k ↦ by
        have hGX : HasDerivAt (fun t : ℝ ↦ (G k * X t).trace) (G k * (Q * H * Q)).trace 0 :=
          (Matrix.traceLinearMap (Fin d) ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
            ((hasDerivAt_const (0 : ℝ) (G k)).mul hX_deriv |>.congr_deriv (by simp))
        have hGX0_pos : 0 < (G k * X 0).trace := by
          rw [hX0]; exact posDef_trace_mul_pos (hG_posDef k) hXstar_posDef
        have hlog := hGX.log hGX0_pos.ne'
        have h0_eq : (G k * X 0).trace = frobeniusNormSq (C k) := by
          calc (G k * X 0).trace = ((B k)ᵀ * B k * (Q * Q)).trace := by rw [hX0, ← hQQ]
            _ = (Q * ((B k)ᵀ * B k * Q)).trace := by
                rw [← Matrix.mul_assoc ((B k)ᵀ * B k) Q Q, Matrix.trace_mul_comm]
            _ = (Q * (B k)ᵀ * (B k * Q)).trace := by simp only [Matrix.mul_assoc]
            _ = frobeniusNormSq (C k) := by
                rw [frobeniusNormSq_def, hC_eq k, Matrix.transpose_mul, hQ_symm]
        have h1_eq : (G k * (Q * H * Q)).trace = ((C k)ᵀ * C k * H).trace := by
          rw [hC_eq k, Matrix.transpose_mul, hQ_symm]
          simp only [G]
          calc ((B k)ᵀ * B k * (Q * H * Q)).trace
              = (Q * ((B k)ᵀ * B k * (Q * H))).trace := by
                  rw [← Matrix.mul_assoc ((B k)ᵀ * B k) (Q * H) Q,
                    Matrix.trace_mul_comm ((B k)ᵀ * B k * (Q * H)) Q]
            _ = (Q * (B k)ᵀ * (B k * Q) * H).trace := by simp only [Matrix.mul_assoc]
        rwa [h0_eq, h1_eq, div_eq_inv_mul] at hlog
      have hsum_deriv := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm_deriv k
      convert hsum_deriv using 1
      simp only [Sstar, Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul]
    exact (hg_min.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero hg_deriv
  let H₀ : Matrix (Fin d) (Fin d) ℝ :=
    Sstar - ((N + 1 : ℝ) / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hH₀_symm : H₀ᵀ = H₀ := by simp [H₀, hSstar_symm]
  have hH₀_trace : H₀.trace = 0 := by
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    simp [H₀, hSstar_trace, Matrix.trace_one, Fintype.card_fin]
  have hH₀_sq : frobeniusNormSq H₀ = 0 := by
    rw [frobeniusNormSq_def, hH₀_symm]
    calc (H₀ * H₀).trace
        = (Sstar * H₀).trace - ((N + 1 : ℝ) / (d : ℝ)) * H₀.trace := by
          simp [H₀, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_smul]
      _ = 0 := by rw [h_orth H₀ hH₀_symm hH₀_trace, hH₀_trace, mul_zero, sub_zero]
  have hSstar_eq : Sstar = ((N + 1 : ℝ) / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    sub_eq_zero.mp ((frobeniusNormSq_eq_zero_iff H₀).mp hH₀_sq)
  exact ⟨T, hT_posDef, fun k ↦ ⟨hC_det k, hC_norm_pos k⟩, hSstar_eq⟩

end BalancedFrame

/-! ### 4. Pugh Linear Lift Theorem -/

section LinearLift

/-- Auxiliary recursive definition for `prefixCLE`. -/
def prefixCLEAux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (A : Fin N → E ≃L[ℝ] E) : (k : ℕ) → k ≤ N → E ≃L[ℝ] E
  | 0, _ => ContinuousLinearEquiv.refl ℝ E
  | k + 1, hk => (prefixCLEAux A k (Nat.le_of_succ_le hk)).trans (A ⟨k, hk⟩)

/-- Prefix composition of a finite sequence of continuous linear equivalences
`A : Fin N → E ≃L[ℝ] E`, giving `prefixCLE A 0 = id` and
`prefixCLE A k.succ x = A k (prefixCLE A k.castSucc x)`. -/
def prefixCLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (A : Fin N → E ≃L[ℝ] E) (k : Fin (N + 1)) : E ≃L[ℝ] E :=
  prefixCLEAux A k.1 (Nat.lt_succ_iff.mp k.2)

@[simp]
theorem prefixCLE_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (A : Fin N → E ≃L[ℝ] E) :
    prefixCLE A 0 = ContinuousLinearEquiv.refl ℝ E :=
  rfl

@[simp]
theorem prefixCLE_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (A : Fin N → E ≃L[ℝ] E) (k : Fin N) (x : E) :
    prefixCLE A k.succ x = A k (prefixCLE A k.castSucc x) :=
  rfl

/-- Explicit step count `N(d, η)` for the Pugh linear lift theorem. -/
def pughStepCount (d : ℕ) (η : ℝ) : ℕ :=
  max 1 (Nat.ceil (80 * (d : ℝ) * pushConst / min η (1 / 2)))

/-- `pughStepCount d η` is always positive. -/
theorem pughStepCount_pos (d : ℕ) (η : ℝ) : 0 < pughStepCount d η :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

/-- Step count bound: `80 * d * pushConst / (pughStepCount d η + 1) ≤ min η (1 / 2)` for
`η > 0`. -/
theorem pughStepCount_bound {d : ℕ} {η : ℝ} (hη : 0 < η) :
    80 * (d : ℝ) * pushConst / ((pughStepCount d η : ℝ) + 1) ≤ min η (1 / 2) := by
  have hη'_pos : 0 < min η (1 / 2) := lt_min hη (by norm_num)
  have hceil : 80 * (d : ℝ) * pushConst / min η (1 / 2) ≤ (pughStepCount d η : ℝ) + 1 := by
    have h1 : 80 * (d : ℝ) * pushConst / min η (1 / 2) ≤
        Nat.ceil (80 * (d : ℝ) * pushConst / min η (1 / 2)) := Nat.le_ceil _
    have h2 : (Nat.ceil (80 * (d : ℝ) * pushConst / min η (1 / 2)) : ℝ) ≤
        (pughStepCount d η : ℝ) :=
      Nat.cast_le.mpr (le_max_right 1 _)
    linarith
  have hden : 0 < (pughStepCount d η : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hden]
  calc 80 * (d : ℝ) * pushConst
      = (80 * (d : ℝ) * pushConst / min η (1 / 2)) * min η (1 / 2) := by
        field_simp [hη'_pos.ne']
    _ ≤ min η (1 / 2) * ((pughStepCount d η : ℝ) + 1) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hceil hη'_pos.le

private theorem toEuclideanLin_one_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x = x := by
  ext i; simp

private theorem toEuclideanLin_eigenvectorBasis {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) (i : Fin d) :
    A.toEuclideanLin (hA.eigenvectorBasis i) = hA.eigenvalues i • hA.eigenvectorBasis i := by
  ext j
  simpa [Matrix.toLpLin_apply] using congrFun (hA.mulVec_eigenvectorBasis i) j

private theorem eigenvalues_le_one_of_one_sub_posSemidef {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsHermitian) (hIQ : (1 - Q).PosSemidef) (i : Fin d) :
    hQ.eigenvalues i ≤ 1 := by
  let e := hQ.eigenvectorBasis
  have hnn := hIQ.re_dotProduct_nonneg (e i)
  have hlin : (1 - Q).toEuclideanLin (e i) = (1 - hQ.eigenvalues i) • e i := by
    rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply,
      toEuclideanLin_eigenvectorBasis hQ i, sub_smul, one_smul]
  have hinner : 0 ≤ ⟪e i, (1 - Q).toEuclideanLin (e i)⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    change 0 ≤ (e i).ofLp ⬝ᵥ (1 - Q) *ᵥ (e i).ofLp
    exact hnn
  rw [hlin, real_inner_smul_right, e.inner_eq_one i, mul_one] at hinner
  linarith

private theorem norm_symm_sub_two_smul_le {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ_psd : Q.PosSemidef) (hIQ_psd : (1 - Q).PosSemidef)
    (a : EuclideanSpace ℝ (Fin d)) :
    ‖((1 : Matrix (Fin d) (Fin d) ℝ) - (2 : ℝ) • Q).toEuclideanLin a‖ ≤ ‖a‖ := by
  have hQ_herm := hQ_psd.isHermitian
  let e := hQ_herm.eigenvectorBasis
  have hsymm : LinearMap.IsSymmetric
      ((1 : Matrix (Fin d) (Fin d) ℝ) - (2 : ℝ) • Q).toEuclideanLin :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_one.sub (hQ_herm.smul (IsSelfAdjoint.all (2 : ℝ))))
  have hsq : ‖((1 : Matrix (Fin d) (Fin d) ℝ) - (2 : ℝ) • Q).toEuclideanLin a‖ ^ 2 ≤ ‖a‖ ^ 2 := by
    rw [← e.sum_sq_norm_inner_right, ← e.sum_sq_norm_inner_right]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hev : ((1 : Matrix (Fin d) (Fin d) ℝ) - (2 : ℝ) • Q).toEuclideanLin (e i) =
        (1 - 2 * hQ_herm.eigenvalues i) • e i := by
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, toEuclideanLin_one_apply,
        toEuclideanLin_eigenvectorBasis hQ_herm i, smul_smul, sub_smul, one_smul]
    have hinner : ⟪e i, ((1 : Matrix (Fin d) (Fin d) ℝ) - (2 : ℝ) • Q).toEuclideanLin a⟫_ℝ =
        (1 - 2 * hQ_herm.eigenvalues i) * ⟪e i, a⟫_ℝ := by
      rw [real_inner_comm, hsymm a (e i), hev, real_inner_smul_right, real_inner_comm]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hinner, mul_pow]
    have h0 := hQ_psd.eigenvalues_nonneg i
    have h1 := eigenvalues_le_one_of_one_sub_posSemidef hQ_herm hIQ_psd i
    have h12 : (1 - 2 * hQ_herm.eigenvalues i) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg ⟪e i, a⟫_ℝ]
  have h1 : 0 ≤ ‖((1 : Matrix (Fin d) (Fin d) ℝ) - (2 : ℝ) • Q).toEuclideanLin a‖ := norm_nonneg _
  have h2 : 0 ≤ ‖a‖ := norm_nonneg _
  nlinarith

private theorem norm_convex_matrix_combo_le {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ_psd : Q.PosSemidef) (hIQ_psd : (1 - Q).PosSemidef)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ‖(1 - Q).toEuclideanLin u + Q.toEuclideanLin v‖ ≤ Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have hQ_herm := hQ_psd.isHermitian
  let e := hQ_herm.eigenvectorBasis
  have hsymmQ := Matrix.isSymmetric_toEuclideanLin_iff.mpr hQ_herm
  have hsymmIQ := Matrix.isSymmetric_toEuclideanLin_iff.mpr hIQ_psd.isHermitian
  have hsq : ‖(1 - Q).toEuclideanLin u + Q.toEuclideanLin v‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [← e.sum_sq_norm_inner_right, ← e.sum_sq_norm_inner_right, ← e.sum_sq_norm_inner_right,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hIQ_eig : (1 - Q).toEuclideanLin (e i) = (1 - hQ_herm.eigenvalues i) • e i := by
      rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply,
        toEuclideanLin_eigenvectorBasis hQ_herm i, sub_smul, one_smul]
    have h1 : ⟪e i, (1 - Q).toEuclideanLin u⟫_ℝ = (1 - hQ_herm.eigenvalues i) * ⟪e i, u⟫_ℝ := by
      rw [real_inner_comm, hsymmIQ u (e i), hIQ_eig, real_inner_smul_right, real_inner_comm]
    have h2 : ⟪e i, Q.toEuclideanLin v⟫_ℝ = hQ_herm.eigenvalues i * ⟪e i, v⟫_ℝ := by
      rw [real_inner_comm, hsymmQ v (e i),
        toEuclideanLin_eigenvectorBasis hQ_herm i, real_inner_smul_right, real_inner_comm]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_abs,
      inner_add_right, h1, h2]
    have h0 := hQ_psd.eigenvalues_nonneg i
    have h1' := eigenvalues_le_one_of_one_sub_posSemidef hQ_herm hIQ_psd i
    have hprod : 0 ≤ hQ_herm.eigenvalues i * (1 - hQ_herm.eigenvalues i) :=
      mul_nonneg h0 (sub_nonneg.mpr h1')
    nlinarith [mul_nonneg hprod (sq_nonneg (⟪e i, u⟫_ℝ - ⟪e i, v⟫_ℝ)),
      mul_nonneg h0 (sq_nonneg ⟪e i, v⟫_ℝ),
      mul_nonneg (sub_nonneg.mpr h1') (sq_nonneg ⟪e i, u⟫_ℝ)]
  exact Real.le_sqrt_of_sq_le hsq

private theorem partialSum_posSemidef_pair {d N : ℕ}
    (P : Fin (N + 1) → Matrix (Fin d) (Fin d) ℝ) (hP_psd : ∀ k, (P k).PosSemidef)
    (hP_sum : ∑ k, P k = 1) (k : Fin (N + 1)) :
    let Q := ∑ j : Fin (N + 1), if j < k then P j else 0
    Q.PosSemidef ∧ (1 - Q).PosSemidef := by
  intro Q
  refine ⟨Matrix.posSemidef_sum Finset.univ fun j _ ↦ ?_, ?_⟩
  · split_ifs
    · exact hP_psd j
    · exact Matrix.PosSemidef.zero
  · have hIQ_eq : 1 - Q = ∑ j : Fin (N + 1), if j < k then 0 else P j := by
      have hsplit : ∑ j : Fin (N + 1), P j =
          (∑ j : Fin (N + 1), if j < k then P j else 0) +
            (∑ j : Fin (N + 1), if j < k then 0 else P j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp
      rw [← hP_sum, hsplit]
      change (Q + ∑ j : Fin (N + 1), if j < k then 0 else P j) - Q = _
      abel
    rw [hIQ_eq]
    exact Matrix.posSemidef_sum Finset.univ fun j _ ↦ by
      split_ifs
      · exact Matrix.PosSemidef.zero
      · exact hP_psd j

/-- **Pugh Linear Lift Theorem**: for `d ≥ 1` and `η > 0`, with `N = pughStepCount d η` steps,
any sequence `A : Fin N → E_d ≃L[ℝ] E_d` admits a single continuous linear automorphism `T`
such that for any center `c`, scale `r > 0`, and endpoints `u, v` with `‖T.symm (v - u)‖ ≤ 2 * r`,
there exist `N + 1` smooth radial pushes `h k = radialPush (y k) (ρ k) (Δ k)` transporting `u`
along `y k = L_k(z k)` to `L_N(v)` with `‖fderiv ℝ (h k) x - id‖ ≤ η`, global bijectivity, and
sharp support control in `T`-coordinates. -/
theorem exists_pugh_linear_lift {d : ℕ} [NeZero d] {η : ℝ} (hη : 0 < η)
    (A : Fin (pughStepCount d η) → EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ∃ T : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ c u v : EuclideanSpace ℝ (Fin d), ∀ r : ℝ, 0 < r → ‖T.symm (v - u)‖ ≤ 2 * r →
        ∃ (z y w Δ : Fin (pughStepCount d η + 1) → EuclideanSpace ℝ (Fin d))
          (ρ : Fin (pughStepCount d η + 1) → ℝ)
          (h : Fin (pughStepCount d η + 1) →
            EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
          z 0 = u ∧
          y 0 = u ∧
          (∀ k, y k = prefixCLE A k (z k)) ∧
          (∀ k, Δ k = prefixCLE A k (T (w k))) ∧
          (∀ k : Fin (pughStepCount d η), z k.succ = z k.castSucc + T (w k.castSucc)) ∧
          (∀ k : Fin (pughStepCount d η), A k (h k.castSucc (y k.castSucc)) = y k.succ) ∧
          z (Fin.last (pughStepCount d η)) + T (w (Fin.last (pughStepCount d η))) = v ∧
          h (Fin.last (pughStepCount d η)) (y (Fin.last (pughStepCount d η))) =
            prefixCLE A (Fin.last (pughStepCount d η)) v ∧
          (∀ k, h k = radialPush (y k) (ρ k) (Δ k)) ∧
          (∀ k, h k (y k) = y k + Δ k) ∧
          (∀ k, 0 < ρ k) ∧
          (∀ k, pushConst * ‖Δ k‖ / ρ k ≤ min η (1 / 2)) ∧
          (∀ k x, ‖fderiv ℝ (h k) x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤ η) ∧
          (∀ k, Function.Bijective (h k)) ∧
          (∀ k x, ρ k ≤ ‖x - y k‖ → h k x = x) ∧
          (∀ k x, ‖x - y k‖ ≤ ρ k / 2 → h k x = x + Δ k) ∧
          (∀ k x, ‖x - y k‖ < ρ k →
            ‖(T.trans (prefixCLE A k)).symm x - T.symm c‖ <
              ‖T.symm ((1 / 2 : ℝ) • (u + v) - c)‖ + (1 / 2) * ‖T.symm (v - u)‖ +
                (1 / 40) * r) ∧
          (∀ k x, ‖x - y k‖ < ρ k →
            ‖(T.trans (prefixCLE A k)).symm x - T.symm c‖ <
              Real.sqrt (‖T.symm (u - c)‖ ^ 2 + ‖T.symm (v - c)‖ ^ 2) + (1 / 40) * r)) := by
  let N := pughStepCount d η
  let L_gl : Fin (N + 1) → Matrix.GeneralLinearGroup (Fin d) ℝ :=
    fun k ↦ Matrix.GeneralLinearGroup.ofEuclideanCLE (prefixCLE A k)
  obtain ⟨T_gl, _hT_posDef, hC_prop, h_bal⟩ := exists_pugh_balanced_frame L_gl
  let T : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (T_gl : Matrix (Fin d) (Fin d) ℝ).toEuclideanCLE T_gl.det_ne_zero
  let C : Fin (N + 1) → Matrix (Fin d) (Fin d) ℝ :=
    fun k ↦ (((L_gl k * T_gl : Matrix.GeneralLinearGroup (Fin d) ℝ) :
      Matrix (Fin d) (Fin d) ℝ)⁻¹)ᵀ
  have hLT_mat : ∀ k, (T.trans (prefixCLE A k) :
      EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) =
      ((L_gl k * T_gl : Matrix.GeneralLinearGroup (Fin d) ℝ) :
        Matrix (Fin d) (Fin d) ℝ).toEuclideanCLE (L_gl k * T_gl).det_ne_zero := fun k ↦ by
    ext x
    have hL_apply : ∀ z : EuclideanSpace ℝ (Fin d),
        prefixCLE A k z = (L_gl k : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin z := fun z ↦ by
      rw [← Matrix.toEuclideanCLE_apply _ (L_gl k).det_ne_zero]
      dsimp only [L_gl]
      rw [Matrix.GeneralLinearGroup.toEuclideanCLE_ofEuclideanCLE]
    simp only [ContinuousLinearEquiv.trans_apply, T, Matrix.toEuclideanCLE_apply,
      Matrix.GeneralLinearGroup.coe_mul]
    rw [hL_apply]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  have hC_symm : ∀ k (x : EuclideanSpace ℝ (Fin d)),
      (T.trans (prefixCLE A k)).symm x = (C k)ᵀ.toEuclideanLin x := fun k x ↦ by
    rw [hLT_mat k, Matrix.toEuclideanCLE_symm_apply]; simp [C]
  have hC_fwd : ∀ k (x : EuclideanSpace ℝ (Fin d)),
      (T.trans (prefixCLE A k)) ((C k)ᵀ.toEuclideanLin x) = x := fun k x ↦ by
    rw [← hC_symm k x, ContinuousLinearEquiv.apply_symm_apply]
  let P : Fin (N + 1) → Matrix (Fin d) (Fin d) ℝ :=
    fun k ↦ ((d : ℝ) / ((N : ℝ) + 1)) • ((frobeniusNormSq (C k))⁻¹ • ((C k)ᵀ * C k))
  have hP_psd : ∀ k, (P k).PosSemidef := fun k ↦
    ((Matrix.posSemidef_conjTranspose_mul_self (C k)).smul
      (inv_nonneg.mpr (hC_prop k).2.le)).smul (by positivity)
  have hP_sum : ∑ k : Fin (N + 1), P k = 1 := by
    have hscale : (d : ℝ) / ((N : ℝ) + 1) * (((N : ℝ) + 1) / (d : ℝ)) = 1 := by
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
      have hN_ne : (N : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hd_ne, hN_ne]
    calc ∑ k : Fin (N + 1), P k
        = ((d : ℝ) / ((N : ℝ) + 1)) •
            ∑ k : Fin (N + 1), (frobeniusNormSq (C k))⁻¹ • ((C k)ᵀ * C k) := by
          rw [← Finset.smul_sum]
      _ = ((d : ℝ) / ((N : ℝ) + 1)) •
            ((((N : ℝ) + 1) / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by rw [h_bal]
      _ = 1 := by rw [smul_smul, hscale, one_smul]
  refine ⟨T, ?_⟩
  intro c u v r hr hvu
  let dvec : EuclideanSpace ℝ (Fin d) := T.symm (v - u)
  let w : Fin (N + 1) → EuclideanSpace ℝ (Fin d) := fun k ↦ (P k).toEuclideanLin dvec
  let z : Fin (N + 1) → EuclideanSpace ℝ (Fin d) :=
    fun k ↦ u + T (∑ j : Fin (N + 1), if j < k then w j else 0)
  let y : Fin (N + 1) → EuclideanSpace ℝ (Fin d) := fun k ↦ prefixCLE A k (z k)
  let Δ : Fin (N + 1) → EuclideanSpace ℝ (Fin d) := fun k ↦ prefixCLE A k (T (w k))
  let ρ : Fin (N + 1) → ℝ := fun k ↦ r / (40 * Real.sqrt (frobeniusNormSq (C k)))
  let h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun k ↦ radialPush (y k) (ρ k) (Δ k)
  have hρ_pos : ∀ k, 0 < ρ k := fun k ↦ by
    have hsqrt_pos : 0 < Real.sqrt (frobeniusNormSq (C k)) := Real.sqrt_pos.mpr (hC_prop k).2
    positivity
  have hΔ_eq : ∀ k, Δ k = (((d : ℝ) / ((N : ℝ) + 1)) * (frobeniusNormSq (C k))⁻¹) •
      (C k).toEuclideanLin dvec := fun k ↦ by
    change (T.trans (prefixCLE A k)) (w k) = _
    simp only [w, P, map_smul, LinearMap.smul_apply, smul_smul]; congr 1
    have hmul : ((C k)ᵀ * C k).toEuclideanLin dvec =
        (C k)ᵀ.toEuclideanLin ((C k).toEuclideanLin dvec) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hmul, hC_fwd k]
  have hΔ_norm : ∀ k, ‖Δ k‖ ≤
      ((d : ℝ) / ((N : ℝ) + 1)) * ‖dvec‖ / Real.sqrt (frobeniusNormSq (C k)) := fun k ↦ by
    have hfr_pos : 0 < frobeniusNormSq (C k) := (hC_prop k).2
    have hsqrt_pos : 0 < Real.sqrt (frobeniusNormSq (C k)) := Real.sqrt_pos.mpr hfr_pos
    have hc_nn : 0 ≤ (d : ℝ) / ((N : ℝ) + 1) * (frobeniusNormSq (C k))⁻¹ :=
      mul_nonneg (by positivity) (inv_nonneg.mpr hfr_pos.le)
    rw [hΔ_eq k, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_nn]
    have hnorm := norm_toEuclideanLin_le_sqrt_frobeniusNormSq (C k) dvec
    calc ((d : ℝ) / ((N : ℝ) + 1) * (frobeniusNormSq (C k))⁻¹) * ‖(C k).toEuclideanLin dvec‖
        ≤ ((d : ℝ) / ((N : ℝ) + 1) * (frobeniusNormSq (C k))⁻¹) *
            (Real.sqrt (frobeniusNormSq (C k)) * ‖dvec‖) := by gcongr
      _ = ((d : ℝ) / ((N : ℝ) + 1) * ‖dvec‖) *
            (Real.sqrt (frobeniusNormSq (C k)) / (Real.sqrt (frobeniusNormSq (C k)) ^ 2)) := by
          rw [Real.sq_sqrt hfr_pos.le, div_eq_mul_inv]; ring
      _ = (d : ℝ) / ((N : ℝ) + 1) * ‖dvec‖ / Real.sqrt (frobeniusNormSq (C k)) := by
          field_simp [hsqrt_pos.ne']
  have hpush_bound : ∀ k, pushConst * ‖Δ k‖ / ρ k ≤ min η (1 / 2) := fun k ↦ by
    have hsqrt_pos : 0 < Real.sqrt (frobeniusNormSq (C k)) := Real.sqrt_pos.mpr (hC_prop k).2
    have hnum : pushConst * ‖Δ k‖ ≤ pushConst * (((d : ℝ) / ((N : ℝ) + 1)) * (2 * r) /
        Real.sqrt (frobeniusNormSq (C k))) :=
      mul_le_mul_of_nonneg_left ((hΔ_norm k).trans (by gcongr)) pushConst_pos.le
    calc pushConst * ‖Δ k‖ / ρ k
        ≤ pushConst * (((d : ℝ) / ((N : ℝ) + 1)) * (2 * r) /
            Real.sqrt (frobeniusNormSq (C k))) / ρ k :=
          div_le_div_of_nonneg_right hnum (hρ_pos k).le
      _ = 80 * (d : ℝ) * pushConst / ((N : ℝ) + 1) := by
          simp only [ρ]; field_simp [hr.ne', hsqrt_pos.ne']; ring
      _ ≤ min η (1 / 2) := pughStepCount_bound hη
  have hz_succ : ∀ k : Fin N, z k.succ = z k.castSucc + T (w k.castSucc) := fun k ↦ by
    simp only [z, add_assoc, ← map_add]; congr 2
    have hsplit : (∑ j : Fin (N + 1), if j < k.succ then w j else 0) =
        ∑ j : Fin (N + 1), ((if j < k.castSucc then w j else 0) +
          (if j = k.castSucc then w j else 0)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjk : j < k.castSucc
      · simp [hjk, lt_trans hjk Fin.castSucc_lt_succ, hjk.ne]
      · by_cases heq : j = k.castSucc
        · subst heq; simp
        · have hnot : ¬ (j < k.succ) := fun hlt ↦ hjk (Fin.lt_def.mpr
            (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) fun hv ↦ heq (Fin.ext hv)))
          simp [hjk, hnot, heq]
    rw [hsplit, Finset.sum_add_distrib]; simp
  have hy_succ : ∀ k : Fin N, A k (h k.castSucc (y k.castSucc)) = y k.succ := fun k ↦ by
    dsimp only [h]; rw [radialPush_center]; simp only [y, Δ, ← map_add, ← prefixCLE_succ, hz_succ k]
  have hz_last : z (Fin.last N) + T (w (Fin.last N)) = v := by
    simp only [z, add_assoc, ← map_add]
    have herase : ∑ j ∈ Finset.univ.erase (Fin.last N), w j =
        ∑ j : Fin (N + 1), if j < Fin.last N then w j else 0 := by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext j; simp [Fin.lt_last_iff_ne_last]
    have hsum_eq : (∑ j : Fin (N + 1), if j < Fin.last N then w j else 0) + w (Fin.last N) =
        ∑ j : Fin (N + 1), w j := by
      rw [← herase, add_comm]
      exact Finset.add_sum_erase Finset.univ w (Finset.mem_univ (Fin.last N))
    have hsum_w : ∑ j : Fin (N + 1), w j = dvec := by
      simp only [w, ← map_sum, ← LinearMap.sum_apply, hP_sum, toEuclideanLin_one_apply]
    rw [hsum_eq, hsum_w]; simp only [dvec, ContinuousLinearEquiv.apply_symm_apply]; abel
  have hh_last : h (Fin.last N) (y (Fin.last N)) = prefixCLE A (Fin.last N) v := by
    dsimp only [h]; rw [radialPush_center]; simp only [y, Δ, ← map_add, hz_last]
  have hsum_Q : ∀ k (Q : Matrix (Fin d) (Fin d) ℝ),
      Q = (∑ j : Fin (N + 1), if j < k then P j else 0) →
      T.symm (z k - c) = T.symm (u - c) + Q.toEuclideanLin dvec := by
    intro k Q rfl
    have hz_diff : z k - c = (u - c) + T (∑ j : Fin (N + 1), if j < k then w j else 0) := by
      simp only [z]; abel
    rw [hz_diff, map_add, ContinuousLinearEquiv.symm_apply_apply]
    congr 1; rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp [w]
  have hQ_bound1 : ∀ k : Fin (N + 1),
      ‖T.symm (z k - c)‖ ≤ ‖T.symm ((1 / 2 : ℝ) • (u + v) - c)‖ + (1 / 2) * ‖dvec‖ := fun k ↦ by
    let Q := ∑ j : Fin (N + 1), if j < k then P j else 0
    obtain ⟨hQ_psd, hIQ_psd⟩ := partialSum_posSemidef_pair P hP_psd hP_sum k
    have hlin : ((1 : Matrix (Fin d) (Fin d) ℝ) - (2 : ℝ) • Q).toEuclideanLin
        ((-1 / 2 : ℝ) • dvec) = (-1 / 2 : ℝ) • dvec + Q.toEuclideanLin dvec := by
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        toEuclideanLin_one_apply]; module
    have hTz : T.symm (z k - c) = T.symm ((1 / 2 : ℝ) • (u + v) - c) +
        ((1 : Matrix (Fin d) (Fin d) ℝ) - (2 : ℝ) • Q).toEuclideanLin ((-1 / 2 : ℝ) • dvec) := by
      rw [hsum_Q k Q rfl, hlin]
      have hid : T.symm (u - c) = T.symm ((1 / 2 : ℝ) • (u + v) - c) + (-1 / 2 : ℝ) • dvec := by
        simp only [dvec, ← map_smul, ← map_add]; congr 1; module
      rw [hid]; abel
    rw [hTz]
    refine (norm_add_le _ _).trans ?_
    have h2 := norm_symm_sub_two_smul_le hQ_psd hIQ_psd ((-1 / 2 : ℝ) • dvec)
    rw [norm_smul, Real.norm_eq_abs, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num] at h2
    linarith
  have hQ_bound2 : ∀ k : Fin (N + 1),
      ‖T.symm (z k - c)‖ ≤ Real.sqrt (‖T.symm (u - c)‖ ^ 2 + ‖T.symm (v - c)‖ ^ 2) := fun k ↦ by
    let Q := ∑ j : Fin (N + 1), if j < k then P j else 0
    obtain ⟨hQ_psd, hIQ_psd⟩ := partialSum_posSemidef_pair P hP_psd hP_sum k
    have hlin : (1 - Q).toEuclideanLin (T.symm (u - c)) =
        T.symm (u - c) - Q.toEuclideanLin (T.symm (u - c)) := by
      rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply]
    have hTz : T.symm (z k - c) =
        (1 - Q).toEuclideanLin (T.symm (u - c)) + Q.toEuclideanLin (T.symm (v - c)) := by
      rw [hsum_Q k Q rfl, hlin]
      have hdvec : dvec = T.symm (v - c) - T.symm (u - c) := by
        simp only [dvec, ← map_sub, sub_sub_sub_cancel_right]
      rw [hdvec]; simp only [map_sub]; abel
    rw [hTz]; exact norm_convex_matrix_combo_le hQ_psd hIQ_psd (T.symm (u - c)) (T.symm (v - c))
  have hball_err : ∀ k x, ‖x - y k‖ < ρ k →
      ‖(T.trans (prefixCLE A k)).symm x - T.symm (z k)‖ < (1 / 40) * r := fun k x hx ↦ by
    have hdiff : (T.trans (prefixCLE A k)).symm x - T.symm (z k) =
        (T.trans (prefixCLE A k)).symm (x - y k) := by
      rw [map_sub]; congr 1
      have hyk : y k = (T.trans (prefixCLE A k)) (T.symm (z k)) := by simp [y]
      rw [hyk, ContinuousLinearEquiv.symm_apply_apply]
    rw [hdiff, hC_symm k]
    have hnorm := norm_toEuclideanLin_le_sqrt_frobeniusNormSq (C k)ᵀ (x - y k)
    have hfr : frobeniusNormSq (C k)ᵀ = frobeniusNormSq (C k) := by
      simp only [frobeniusNormSq_eq_sum_sq, Matrix.transpose_apply]; exact Finset.sum_comm
    rw [hfr] at hnorm
    have hsqrt_pos : 0 < Real.sqrt (frobeniusNormSq (C k)) := Real.sqrt_pos.mpr (hC_prop k).2
    calc ‖(C k)ᵀ.toEuclideanLin (x - y k)‖
        ≤ Real.sqrt (frobeniusNormSq (C k)) * ‖x - y k‖ := hnorm
      _ < Real.sqrt (frobeniusNormSq (C k)) * ρ k := mul_lt_mul_of_pos_left hx hsqrt_pos
      _ = (1 / 40) * r := by simp only [ρ]; field_simp [hsqrt_pos.ne']
  have htri_ball : ∀ k x, ‖(T.trans (prefixCLE A k)).symm x - T.symm c‖ ≤
      ‖(T.trans (prefixCLE A k)).symm x - T.symm (z k)‖ + ‖T.symm (z k - c)‖ := fun k x ↦ by
    rw [map_sub]; exact norm_sub_le_norm_sub_add_norm_sub _ (T.symm (z k)) (T.symm c)
  refine ⟨z, y, w, Δ, ρ, h, by simp [z], by simp [y, z], fun _ ↦ rfl, fun _ ↦ rfl, hz_succ,
    hy_succ, hz_last, hh_last, fun _ ↦ rfl, fun k ↦ radialPush_center _ _ _, hρ_pos,
    hpush_bound,
    fun k x ↦ (radialPush_fderiv_sub_id_norm_le (y k) (hρ_pos k) (Δ k) x).trans
      ((hpush_bound k).trans (min_le_left _ _)),
    fun k ↦ radialPush_bijective (hρ_pos k)
      ((hpush_bound k).trans_lt (lt_of_le_of_lt (min_le_right _ _) (by norm_num))),
    fun k x hx ↦ radialPush_eq_self (hρ_pos k) hx,
    fun k x hx ↦ radialPush_eq_add_of_norm_le (hρ_pos k) hx,
    fun k x hx ↦ by linarith [htri_ball k x, hball_err k x hx, hQ_bound1 k],
    fun k x hx ↦ by linarith [htri_ball k x, hball_err k x hx, hQ_bound2 k]⟩

/-- Specialization of `exists_pugh_linear_lift` when `u, v` lie in the `T`-ball of radius
`r / 2` around `c`: all radial push supports stay strictly inside the `T`-ball of radius
`(3 / 4) * r` (and hence `< (Real.sqrt 3 / 2) * r`). -/
theorem exists_pugh_linear_lift_ball {d : ℕ} [NeZero d] {η : ℝ} (hη : 0 < η)
    (A : Fin (pughStepCount d η) → EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ∃ T : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ c u v : EuclideanSpace ℝ (Fin d), ∀ r : ℝ, 0 < r →
        ‖T.symm (u - c)‖ ≤ (1 / 2) * r → ‖T.symm (v - c)‖ ≤ (1 / 2) * r →
        ∃ (y Δ : Fin (pughStepCount d η + 1) → EuclideanSpace ℝ (Fin d))
          (ρ : Fin (pughStepCount d η + 1) → ℝ)
          (h : Fin (pughStepCount d η + 1) →
            EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
          y 0 = u ∧
          (∀ k : Fin (pughStepCount d η), A k (h k.castSucc (y k.castSucc)) = y k.succ) ∧
          h (Fin.last (pughStepCount d η)) (y (Fin.last (pughStepCount d η))) =
            prefixCLE A (Fin.last (pughStepCount d η)) v ∧
          (∀ k, h k = radialPush (y k) (ρ k) (Δ k)) ∧ (∀ k, 0 < ρ k) ∧
          (∀ k x, ‖fderiv ℝ (h k) x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤ η) ∧
          (∀ k, Function.Bijective (h k)) ∧ (∀ k x, ‖x - y k‖ ≥ ρ k → h k x = x) ∧
          (∀ k x, ‖x - y k‖ < ρ k →
            ‖(T.trans (prefixCLE A k)).symm x - T.symm c‖ < (3 / 4) * r)) := by
  obtain ⟨T, hT⟩ := exists_pugh_linear_lift hη A
  refine ⟨T, fun c u v r hr hu hv ↦ ?_⟩
  have hvu : ‖T.symm (v - u)‖ ≤ 2 * r := by
    have hsub : T.symm (v - u) = T.symm (v - c) - T.symm (u - c) := by
      rw [← map_sub]; congr 1; abel
    rw [hsub]; exact (norm_sub_le _ _).trans (by linarith)
  obtain ⟨_z, y, _w, Δ, ρ, h, _, hy0, _, _, _, hy_succ, _, hh_last, hh_def, _, hρ_pos, _,
    hfd, hbij, hsupp, _, _, hball2⟩ := hT c u v r hr hvu
  refine ⟨y, Δ, ρ, h, hy0, hy_succ, hh_last, hh_def, hρ_pos, hfd, hbij, hsupp, fun k x hx ↦ ?_⟩
  have h1 := hball2 k x hx
  have hsq : ‖T.symm (u - c)‖ ^ 2 + ‖T.symm (v - c)‖ ^ 2 ≤ (1 / 2 : ℝ) * r ^ 2 := by
    nlinarith [norm_nonneg (T.symm (u - c)), norm_nonneg (T.symm (v - c))]
  have hsqrt : Real.sqrt (‖T.symm (u - c)‖ ^ 2 + ‖T.symm (v - c)‖ ^ 2) < (71 / 100 : ℝ) * r := by
    refine (Real.sqrt_le_sqrt hsq).trans_lt ?_
    have h71 : 0 ≤ (71 / 100 : ℝ) * r := by positivity
    rw [← Real.sqrt_sq h71]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith [sq_pos_of_pos hr])
  linarith

/-- Specialization of `exists_pugh_linear_lift` for perturbed endpoints `u, v` within `r / 20` of
an antipodal pair `p, q` with `c = (p + q) / 2` and `r = ‖T.symm (q - p)‖ > 0`: all radial push
supports stay strictly inside the `T`-ball of radius `(7 / 10) * r`. -/
theorem exists_pugh_linear_lift_near_pair {d : ℕ} [NeZero d] {η : ℝ} (hη : 0 < η)
    (A : Fin (pughStepCount d η) → EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ∃ T : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ p q u v : EuclideanSpace ℝ (Fin d),
        0 < ‖T.symm (q - p)‖ →
        ‖T.symm (u - p)‖ ≤ (1 / 20) * ‖T.symm (q - p)‖ →
        ‖T.symm (v - q)‖ ≤ (1 / 20) * ‖T.symm (q - p)‖ →
        ∃ (y Δ : Fin (pughStepCount d η + 1) → EuclideanSpace ℝ (Fin d))
          (ρ : Fin (pughStepCount d η + 1) → ℝ)
          (h : Fin (pughStepCount d η + 1) →
            EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
          y 0 = u ∧
          (∀ k : Fin (pughStepCount d η), A k (h k.castSucc (y k.castSucc)) = y k.succ) ∧
          h (Fin.last (pughStepCount d η)) (y (Fin.last (pughStepCount d η))) =
            prefixCLE A (Fin.last (pughStepCount d η)) v ∧
          (∀ k, h k = radialPush (y k) (ρ k) (Δ k)) ∧ (∀ k, 0 < ρ k) ∧
          (∀ k x, ‖fderiv ℝ (h k) x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤ η) ∧
          (∀ k, Function.Bijective (h k)) ∧ (∀ k x, ‖x - y k‖ ≥ ρ k → h k x = x) ∧
          (∀ k x, ‖x - y k‖ < ρ k →
            ‖(T.trans (prefixCLE A k)).symm x - T.symm ((1 / 2 : ℝ) • (p + q))‖ <
              (7 / 10) * ‖T.symm (q - p)‖)) := by
  obtain ⟨T, hT⟩ := exists_pugh_linear_lift hη A
  refine ⟨T, fun p q u v hr hu hv ↦ ?_⟩
  let c : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • (p + q)
  let r : ℝ := ‖T.symm (q - p)‖
  have hvu : ‖T.symm (v - u)‖ ≤ (11 / 10) * r := by
    have hsub : T.symm (v - u) = T.symm (v - q) + T.symm (q - p) - T.symm (u - p) := by
      rw [← map_add, ← map_sub]; congr 1; abel
    have htri : ‖T.symm (v - u)‖ ≤
        ‖T.symm (v - q)‖ + ‖T.symm (q - p)‖ + ‖T.symm (u - p)‖ := by
      rw [hsub]
      calc ‖T.symm (v - q) + T.symm (q - p) - T.symm (u - p)‖
          ≤ ‖T.symm (v - q) + T.symm (q - p)‖ + ‖T.symm (u - p)‖ := norm_sub_le _ _
        _ ≤ ‖T.symm (v - q)‖ + ‖T.symm (q - p)‖ + ‖T.symm (u - p)‖ :=
            add_le_add (norm_add_le _ _) le_rfl
    linarith
  obtain ⟨_z, y, _w, Δ, ρ, h, _, hy0, _, _, _, hy_succ, _, hh_last, hh_def, _, hρ_pos, _,
    hfd, hbij, hsupp, _, hball1, _⟩ := hT c u v r hr (by linarith)
  refine ⟨y, Δ, ρ, h, hy0, hy_succ, hh_last, hh_def, hρ_pos, hfd, hbij, hsupp, fun k x hx ↦ ?_⟩
  have h1 := hball1 k x hx
  have hmid : ‖T.symm ((1 / 2 : ℝ) • (u + v) - c)‖ ≤ (1 / 20) * r := by
    have heq : (1 / 2 : ℝ) • (u + v) - c = (1 / 2 : ℝ) • ((u - p) + (v - q)) := by
      simp only [c]; module
    rw [heq, map_smul, map_add, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans (by linarith)
  linarith

end LinearLift

/-! ### 5. Dimension-Two Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Concrete `d = 2` witness: a smooth radial push at `0` of radius `1` and size `1/(4*pushConst)`
is `C^∞`, globally bijective, `1/4`-close to `id` in `C^1`, nontrivial at `0`, and fixes
`‖x‖ ≥ 1`. -/
theorem radialPush_witness_finTwo :
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / (4 * pushConst))
    let f := radialPush (0 : EuclideanSpace ℝ (Fin 2)) 1 v
    ContDiff ℝ ∞ f ∧ Function.Bijective f ∧ f 0 ≠ 0 ∧ (∀ x, 1 ≤ ‖x‖ → f x = x) ∧
      ∀ x, ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ ≤ 1 / 4 := by
  intro v f
  have hv_norm : ‖v‖ = 1 / (4 * pushConst) := by
    simp only [v, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]
    exact abs_of_pos (div_pos one_pos (mul_pos (by norm_num) pushConst_pos))
  have hκ : pushConst * ‖v‖ / 1 < 1 := by
    rw [hv_norm, div_one]; field_simp [pushConst_pos.ne']; norm_num
  refine ⟨radialPush_contDiff 0 1 v, radialPush_bijective one_pos hκ, ?_,
    fun x hx ↦ radialPush_eq_self one_pos (by simpa using hx), fun x ↦ ?_⟩
  · simp only [f, radialPush_center, zero_add]
    intro h0; have := congrArg norm h0; rw [hv_norm, norm_zero] at this
    exact (div_pos one_pos (mul_pos (by norm_num) pushConst_pos)).ne' this
  · refine (radialPush_fderiv_sub_id_norm_le 0 one_pos v x).trans ?_
    rw [hv_norm, div_one]; field_simp [pushConst_pos.ne']; rfl

/-- Sharpness counterexample for `radialPush_bijective` in `EuclideanSpace ℝ (Fin 2)`: when
`‖v‖ = 2 ≥ r = 1`, `radialPush 0 1 v` maps both `0` and `v` to `v` and is not bijective. -/
theorem radialPush_not_bijective_witness_finTwo :
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (-2 : ℝ)
    ¬ Function.Bijective (radialPush (0 : EuclideanSpace ℝ (Fin 2)) 1 v) := by
  intro v hbij
  have hv_norm : ‖v‖ = 2 := by simp [v, EuclideanSpace.single, PiLp.norm_single]
  have h0 : radialPush (0 : EuclideanSpace ℝ (Fin 2)) 1 v 0 = v := by simp
  have hv : radialPush (0 : EuclideanSpace ℝ (Fin 2)) 1 v v = v :=
    radialPush_eq_self one_pos (by simp [hv_norm])
  have : (0 : ℝ) = 2 := by simpa [hv_norm] using congrArg norm (hbij.1 (h0.trans hv.symm))
  norm_num at this

/-- Concrete `d = 2` application of `exists_pugh_linear_lift_near_pair` to `diag(2, 1/2)`. -/
theorem pugh_linear_lift_witness_finTwo :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, (1 / 2 : ℝ)]
    have hM : M.det ≠ 0 := by simp [M, Matrix.det_diagonal]
    let A0 := Matrix.toEuclideanCLE M hM
    let N := pughStepCount 2 (1 / 4)
    let A : Fin N → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := fun _ ↦ A0
    let q : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    ∃ T : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
      ∃ (y Δ : Fin (N + 1) → EuclideanSpace ℝ (Fin 2)) (ρ : Fin (N + 1) → ℝ)
        (h : Fin (N + 1) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        y 0 = 0 ∧ (∀ k : Fin N, A k (h k.castSucc (y k.castSucc)) = y k.succ) ∧
        h (Fin.last N) (y (Fin.last N)) = prefixCLE A (Fin.last N) q ∧
        (∀ k, h k = radialPush (y k) (ρ k) (Δ k)) ∧ (∀ k, 0 < ρ k) ∧
        (∀ k x, ‖fderiv ℝ (h k) x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ ≤ 1 / 4) ∧
        (∀ k, Function.Bijective (h k)) ∧
        (∀ k x, ‖x - y k‖ < ρ k →
          ‖(T.trans (prefixCLE A k)).symm x - T.symm ((1 / 2 : ℝ) • q)‖ <
            (7 / 10) * ‖T.symm q‖) := by
  intro M hM A0 N A q
  obtain ⟨T, hT⟩ := exists_pugh_linear_lift_near_pair (d := 2) (η := 1 / 4) (by norm_num) A
  have hq : q ≠ 0 := by
    intro h0; have := congrArg norm h0; simp [q, EuclideanSpace.single, PiLp.norm_single] at this
  have hr : 0 < ‖T.symm (q - 0)‖ := by
    simpa using norm_pos_iff.mpr (T.symm.map_ne_zero_iff.mpr hq)
  obtain ⟨y, Δ, ρ, h, hy0, hy_succ, hh_last, hh_def, hρ_pos, hfd, hbij, _, hball⟩ :=
    hT 0 q 0 q hr (by simp) (by simp)
  exact ⟨T, y, Δ, ρ, h, hy0, hy_succ, hh_last, hh_def, hρ_pos, hfd, hbij, by simpa using hball⟩

/-- Positive `d = 2` witness for `exists_clean_closest_pair` on a 3-point sequence. -/
theorem closest_pair_witness_finTwo :
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let a : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![0, (2 : ℝ) • e0, e0]
    ∃ i j : Fin 3, i < j ∧ a i ≠ a j ∧
      (∀ i' j' : Fin 3, i' < j' → a i' ≠ a j' → ‖a j - a i‖ ≤ ‖a j' - a i'‖) ∧
      ∀ l : Fin 3, i < l → l < j →
        (Real.sqrt 3 / 2) * ‖a j - a i‖ ≤ ‖a l - ((1 / 2 : ℝ) • (a i + a j))‖ := by
  intro e0 a
  have hne : ∃ p q : Fin 3, a p ≠ a q := ⟨0, 2, by
    intro h0; have := congrArg norm h0
    simp [a, e0, EuclideanSpace.single, PiLp.norm_single] at this⟩
  simpa using exists_clean_closest_pair (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) a
    hne

/-- Negative witness for `exists_clean_closest_pair`: a constant sequence has no distinct pair. -/
theorem not_exists_clean_closest_pair_const_finTwo :
    let a : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 1
    ¬ ∃ i j : Fin 3, i < j ∧ a i ≠ a j := by
  intro a; rintro ⟨i, j, _, hij⟩; exact hij rfl

end Witnesses
end Dynamics
