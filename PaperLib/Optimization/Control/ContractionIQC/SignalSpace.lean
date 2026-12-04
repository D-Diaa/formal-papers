module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt

import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Discrete-Time Euclidean Signal Spaces, Truncated Bi-Lipschitzness, and Strong I/O Monotonicity

Foundational theory of discrete-time signal spaces
$\ell^m = \mathbb{N} \to \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,m)$, truncated $\ell^2$
inner products and norms, causal and truncated (bi-)Lipschitz operators, shift operators,
$(\sigma, \eta)$-strongly input-output (I/O) monotone operators, Minty-based bijectivity and
inverse monotonicity, and positive/sharpness witnesses:

1. **Truncated inner product and norm (`PaperLib.Optimization.truncInner`,
   `PaperLib.Optimization.truncNorm`)**:
   bilinear/norm identities, homogeneity, truncated Cauchy–Schwarz, triangle inequalities, and
   pointwise vanishing characterizations.
2. **Causality, truncated Lipschitzness, and bi-Lipschitzness**:
   `PaperLib.Optimization.IsCausalOperator`, `PaperLib.Optimization.IsTruncLipschitz`,
   `PaperLib.Optimization.IsTruncInvLipschitz`, `PaperLib.Optimization.IsTruncBiLipschitz`,
   composition laws, injectivity, automatic causality of truncated Lipschitz operators, and shift
   witnesses (`PaperLib.Optimization.rightShift`, `PaperLib.Optimization.leftShift`). Note that on
   truncated norms, `rightShift` is causal and $1$-Lipschitz
   (`truncNorm (rightShift u) (T + 1) = truncNorm u T` and `truncNorm (rightShift u) 0 = 0`),
   while failing truncated inverse-Lipschitzness at $T = 0$ whenever $m > 0$.
3. **Strongly I/O monotone operators and bijectivity**:
   `PaperLib.Optimization.IsVecStronglyIOMonotone` on $\mathbb{R}^m$ and
   `PaperLib.Optimization.IsStronglyIOMonotone` on $\ell^m$, algebraic parameter conversions
   (`PaperLib.Optimization.ioLowerLip`, `PaperLib.Optimization.ioUpperLip`), automatic causality
   and $(\mu, \nu)$-truncated bi-Lipschitzness, Minty-based bijectivity on $\mathbb{R}^m$ and
   step-by-step causal prefix bijectivity on $\ell^m$, the bundled equivalence
   `PaperLib.Optimization.stronglyIOMonotoneEquiv` with $(\eta, \sigma)$-strong I/O monotonicity of
   its inverse, positive scalar-scaling witnesses, and impossibility when $\sigma \eta > 1$ for
   $m > 0$.

## Main declarations

- `PaperLib.Optimization.truncInner`, `PaperLib.Optimization.truncInner_def`,
  `PaperLib.Optimization.truncInner_zero`, `PaperLib.Optimization.truncInner_zero_right`,
  `PaperLib.Optimization.truncNorm`, `PaperLib.Optimization.truncNorm_def`,
  `PaperLib.Optimization.truncNorm_zero`, `PaperLib.Optimization.sq_truncNorm`,
  `PaperLib.Optimization.truncInner_self_eq_sq_truncNorm`,
  `PaperLib.Optimization.truncNorm_nonneg`, `PaperLib.Optimization.truncInner_comm`,
  `PaperLib.Optimization.truncInner_add_left`, `PaperLib.Optimization.truncInner_smul_left`,
  `PaperLib.Optimization.truncNorm_smul`,
  `PaperLib.Optimization.abs_truncInner_le_truncNorm_mul`,
  `PaperLib.Optimization.truncNorm_add_le`, `PaperLib.Optimization.truncNorm_sub_le`,
  `PaperLib.Optimization.truncNorm_eq_zero_iff`,
  `PaperLib.Optimization.eq_of_forall_truncNorm_sub_eq_zero`
- `PaperLib.Optimization.IsCausalOperator`, `PaperLib.Optimization.isCausalOperator_def`,
  `PaperLib.Optimization.isCausalOperator_iff`, `PaperLib.Optimization.IsTruncLipschitz`,
  `PaperLib.Optimization.isTruncLipschitz_def`, `PaperLib.Optimization.isTruncLipschitz_iff`,
  `PaperLib.Optimization.IsTruncInvLipschitz`, `PaperLib.Optimization.isTruncInvLipschitz_def`,
  `PaperLib.Optimization.isTruncInvLipschitz_iff`, `PaperLib.Optimization.IsTruncBiLipschitz`,
  `PaperLib.Optimization.isTruncBiLipschitz_def`, `PaperLib.Optimization.isTruncBiLipschitz_iff`,
  `PaperLib.Optimization.IsTruncLipschitz.isCausalOperator`,
  `PaperLib.Optimization.IsCausalOperator.comp`, `PaperLib.Optimization.IsTruncLipschitz.comp`,
  `PaperLib.Optimization.IsTruncInvLipschitz.comp`,
  `PaperLib.Optimization.IsTruncBiLipschitz.comp`,
  `PaperLib.Optimization.IsTruncInvLipschitz.injective`,
  `PaperLib.Optimization.rightShift`, `PaperLib.Optimization.leftShift`,
  `PaperLib.Optimization.leftShift_rightShift`,
  `PaperLib.Optimization.isCausalOperator_rightShift`,
  `PaperLib.Optimization.isTruncLipschitz_one_rightShift`,
  `PaperLib.Optimization.truncNorm_rightShift_succ`,
  `PaperLib.Optimization.not_isTruncInvLipschitz_rightShift`,
  `PaperLib.Optimization.not_isTruncBiLipschitz_rightShift`,
  `PaperLib.Optimization.not_surjective_rightShift`,
  `PaperLib.Optimization.not_isCausalOperator_leftShift`
- `PaperLib.Optimization.IsVecStronglyIOMonotone`,
  `PaperLib.Optimization.isVecStronglyIOMonotone_def`,
  `PaperLib.Optimization.isVecStronglyIOMonotone_iff`,
  `PaperLib.Optimization.IsStronglyIOMonotone`,
  `PaperLib.Optimization.isStronglyIOMonotone_def`,
  `PaperLib.Optimization.isStronglyIOMonotone_iff`,
  `PaperLib.Optimization.ioLowerLip`, `PaperLib.Optimization.ioUpperLip`,
  `PaperLib.Optimization.ioLowerLip_pos`, `PaperLib.Optimization.ioLowerLip_le_ioUpperLip`,
  `PaperLib.Optimization.two_mul_ioLowerLip_mul_ioUpperLip_div`,
  `PaperLib.Optimization.two_div_ioLowerLip_add_ioUpperLip`,
  `PaperLib.Optimization.IsStronglyIOMonotone.isCausal`,
  `PaperLib.Optimization.IsStronglyIOMonotone.isTruncBiLipschitz`,
  `PaperLib.Optimization.IsVecStronglyIOMonotone.bijective`,
  `PaperLib.Optimization.IsStronglyIOMonotone.bijective`,
  `PaperLib.Optimization.stronglyIOMonotoneEquiv`,
  `PaperLib.Optimization.IsStronglyIOMonotone.symm`,
  `PaperLib.Optimization.isStronglyIOMonotone_smul`,
  `PaperLib.Optimization.exists_not_isStronglyIOMonotone_of_one_lt_mul`
-/

public section

open scoped InnerProductSpace

namespace PaperLib.Optimization

/-! ### Truncated Inner Product and Norm -/

section TruncatedInnerNorm

/-- Truncated $\ell^2$ inner product
$\langle u, v \rangle_T = \sum_{t=0}^T \langle u_t, v_t \rangle$ for discrete-time signals
$u, v : \mathbb{N} \to \mathbb{R}^m$. -/
noncomputable def truncInner {m : ℕ} (u v : ℕ → EuclideanSpace ℝ (Fin m)) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (T + 1), ⟪u t, v t⟫_ℝ

/-- Definitional unfolding of `PaperLib.Optimization.truncInner`. -/
theorem truncInner_def {m : ℕ} (u v : ℕ → EuclideanSpace ℝ (Fin m)) (T : ℕ) :
    truncInner u v T = ∑ t ∈ Finset.range (T + 1), ⟪u t, v t⟫_ℝ := by
  rfl

/-- Truncated $\ell^2$ norm $\|u\|_T = \sqrt{\sum_{t=0}^T \|u_t\|^2}$ for discrete-time signals
$u : \mathbb{N} \to \mathbb{R}^m$. -/
noncomputable def truncNorm {m : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin m)) (T : ℕ) : ℝ :=
  Real.sqrt (∑ t ∈ Finset.range (T + 1), ‖u t‖ ^ 2)

/-- Definitional unfolding of `PaperLib.Optimization.truncNorm`. -/
theorem truncNorm_def {m : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin m)) (T : ℕ) :
    truncNorm u T = Real.sqrt (∑ t ∈ Finset.range (T + 1), ‖u t‖ ^ 2) := by
  rfl

/-- The truncated inner product with `0` on the left vanishes. -/
@[simp, grind =]
theorem truncInner_zero {m : ℕ} (v : ℕ → EuclideanSpace ℝ (Fin m)) (T : ℕ) :
    truncInner 0 v T = 0 := by
  simp [truncInner]

/-- The truncated inner product with `0` on the right vanishes. -/
@[simp, grind =]
theorem truncInner_zero_right {m : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin m)) (T : ℕ) :
    truncInner u 0 T = 0 := by
  simp [truncInner]

/-- The truncated norm of the zero signal vanishes. -/
@[simp, grind =]
theorem truncNorm_zero {m : ℕ} (T : ℕ) :
    truncNorm (0 : ℕ → EuclideanSpace ℝ (Fin m)) T = 0 := by
  simp [truncNorm]

/-- Nonnegativity of `PaperLib.Optimization.truncNorm`. -/
theorem truncNorm_nonneg {m : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin m)) (T : ℕ) :
    0 ≤ truncNorm u T :=
  Real.sqrt_nonneg _

/-- Squared truncated norm formula: `truncNorm u T ^ 2 = ∑ t ∈ Finset.range (T + 1), ‖u t‖ ^ 2`. -/
@[simp, grind =]
theorem sq_truncNorm {m : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin m)) (T : ℕ) :
    truncNorm u T ^ 2 = ∑ t ∈ Finset.range (T + 1), ‖u t‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Self truncated inner product equals squared truncated norm. -/
@[simp, grind =]
theorem truncInner_self_eq_sq_truncNorm {m : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin m)) (T : ℕ) :
    truncInner u u T = truncNorm u T ^ 2 := by
  rw [truncInner_def, sq_truncNorm]
  refine Finset.sum_congr rfl fun t _ ↦ real_inner_self_eq_norm_sq (u t)

/-- Symmetry of `PaperLib.Optimization.truncInner`. -/
theorem truncInner_comm {m : ℕ} (u v : ℕ → EuclideanSpace ℝ (Fin m)) (T : ℕ) :
    truncInner u v T = truncInner v u T := by
  simp only [truncInner_def]
  exact Finset.sum_congr rfl fun t _ ↦ real_inner_comm (v t) (u t)

/-- Left additivity of `PaperLib.Optimization.truncInner`. -/
theorem truncInner_add_left {m : ℕ} (u₁ u₂ v : ℕ → EuclideanSpace ℝ (Fin m)) (T : ℕ) :
    truncInner (u₁ + u₂) v T = truncInner u₁ v T + truncInner u₂ v T := by
  simp only [truncInner_def, Pi.add_apply, inner_add_left, Finset.sum_add_distrib]

/-- Right additivity of `PaperLib.Optimization.truncInner`. -/
theorem truncInner_add_right {m : ℕ} (u v₁ v₂ : ℕ → EuclideanSpace ℝ (Fin m)) (T : ℕ) :
    truncInner u (v₁ + v₂) T = truncInner u v₁ T + truncInner u v₂ T := by
  simp only [truncInner_def, Pi.add_apply, inner_add_right, Finset.sum_add_distrib]

/-- Left subtraction linearity of `PaperLib.Optimization.truncInner`. -/
theorem truncInner_sub_left {m : ℕ} (u₁ u₂ v : ℕ → EuclideanSpace ℝ (Fin m)) (T : ℕ) :
    truncInner (u₁ - u₂) v T = truncInner u₁ v T - truncInner u₂ v T := by
  simp only [truncInner_def, Pi.sub_apply, inner_sub_left, Finset.sum_sub_distrib]

/-- Right subtraction linearity of `PaperLib.Optimization.truncInner`. -/
theorem truncInner_sub_right {m : ℕ} (u v₁ v₂ : ℕ → EuclideanSpace ℝ (Fin m)) (T : ℕ) :
    truncInner u (v₁ - v₂) T = truncInner u v₁ T - truncInner u v₂ T := by
  simp only [truncInner_def, Pi.sub_apply, inner_sub_right, Finset.sum_sub_distrib]

/-- Left scalar homogeneity of `PaperLib.Optimization.truncInner`. -/
theorem truncInner_smul_left {m : ℕ} (c : ℝ) (u v : ℕ → EuclideanSpace ℝ (Fin m)) (T : ℕ) :
    truncInner (c • u) v T = c * truncInner u v T := by
  simp only [truncInner_def, Pi.smul_apply, real_inner_smul_left, ← Finset.mul_sum]

/-- Right scalar homogeneity of `PaperLib.Optimization.truncInner`. -/
theorem truncInner_smul_right {m : ℕ} (c : ℝ) (u v : ℕ → EuclideanSpace ℝ (Fin m)) (T : ℕ) :
    truncInner u (c • v) T = c * truncInner u v T := by
  simp only [truncInner_def, Pi.smul_apply, real_inner_smul_right, ← Finset.mul_sum]

/-- Absolute homogeneity of `PaperLib.Optimization.truncNorm`. -/
theorem truncNorm_smul {m : ℕ} (c : ℝ) (u : ℕ → EuclideanSpace ℝ (Fin m)) (T : ℕ) :
    truncNorm (c • u) T = |c| * truncNorm u T := by
  rw [truncNorm_def, truncNorm_def, ← Real.sqrt_sq (abs_nonneg c),
    ← Real.sqrt_mul (sq_nonneg |c|), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Negation invariance of `PaperLib.Optimization.truncNorm`. -/
theorem truncNorm_neg {m : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin m)) (T : ℕ) :
    truncNorm (-u) T = truncNorm u T := by
  simp only [truncNorm_def, Pi.neg_apply, norm_neg]

/-- Monotonicity of `PaperLib.Optimization.truncNorm` in the truncation horizon $T$. -/
theorem truncNorm_mono {m : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin m)) {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) :
    truncNorm u T₁ ≤ truncNorm u T₂ := by
  rw [truncNorm_def, truncNorm_def]
  exact Real.sqrt_le_sqrt
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hT 1))
      fun _ _ _ ↦ sq_nonneg _)

/-- Truncated Cauchy–Schwarz inequality: `|truncInner u v T| ≤ truncNorm u T * truncNorm v T`. -/
theorem abs_truncInner_le_truncNorm_mul {m : ℕ}
    (u v : ℕ → EuclideanSpace ℝ (Fin m)) (T : ℕ) :
    |truncInner u v T| ≤ truncNorm u T * truncNorm v T := by
  rw [truncInner_def]
  have h1 : |∑ t ∈ Finset.range (T + 1), ⟪u t, v t⟫_ℝ| ≤
      ∑ t ∈ Finset.range (T + 1), ‖u t‖ * ‖v t‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun t _ ↦ abs_real_inner_le_norm (u t) (v t))
  have h2 : (∑ t ∈ Finset.range (T + 1), ‖u t‖ * ‖v t‖) ^ 2 ≤
      (truncNorm u T * truncNorm v T) ^ 2 := by
    rw [mul_pow, sq_truncNorm, sq_truncNorm]
    exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (T + 1)) (fun t ↦ ‖u t‖) (fun t ↦ ‖v t‖)
  have h3 : ∑ t ∈ Finset.range (T + 1), ‖u t‖ * ‖v t‖ ≤ truncNorm u T * truncNorm v T := by
    rw [← Real.sqrt_sq (mul_nonneg (truncNorm_nonneg u T) (truncNorm_nonneg v T))]
    exact Real.le_sqrt_of_sq_le h2
  exact h1.trans h3

/-- Truncated triangle inequality for addition:
`truncNorm (u + v) T ≤ truncNorm u T + truncNorm v T`. -/
theorem truncNorm_add_le {m : ℕ} (u v : ℕ → EuclideanSpace ℝ (Fin m)) (T : ℕ) :
    truncNorm (u + v) T ≤ truncNorm u T + truncNorm v T := by
  have hsq : truncNorm (u + v) T ^ 2 ≤ (truncNorm u T + truncNorm v T) ^ 2 := by
    rw [← truncInner_self_eq_sq_truncNorm, truncInner_add_left, truncInner_add_right,
      truncInner_add_right, truncInner_self_eq_sq_truncNorm, truncInner_self_eq_sq_truncNorm,
      truncInner_comm v u T]
    linarith [(le_abs_self (truncInner u v T)).trans (abs_truncInner_le_truncNorm_mul u v T)]
  rw [← Real.sqrt_sq (add_nonneg (truncNorm_nonneg u T) (truncNorm_nonneg v T))]
  exact Real.le_sqrt_of_sq_le hsq

/-- Truncated triangle inequality for subtraction:
`truncNorm (u - v) T ≤ truncNorm u T + truncNorm v T`. -/
theorem truncNorm_sub_le {m : ℕ} (u v : ℕ → EuclideanSpace ℝ (Fin m)) (T : ℕ) :
    truncNorm (u - v) T ≤ truncNorm u T + truncNorm v T := by
  simpa only [sub_eq_add_neg, truncNorm_neg] using truncNorm_add_le u (-v) T

/-- Vanishing of the truncated norm at horizon $T$ is equivalent to vanishing on all $t \le T$. -/
theorem truncNorm_eq_zero_iff {m : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin m)) (T : ℕ) :
    truncNorm u T = 0 ↔ ∀ t ≤ T, u t = 0 := by
  rw [truncNorm_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp

/-- Signal extensionality from vanishing truncated difference norms across all horizons $T$. -/
theorem eq_of_forall_truncNorm_sub_eq_zero {m : ℕ} {u v : ℕ → EuclideanSpace ℝ (Fin m)}
    (h : ∀ T : ℕ, truncNorm (u - v) T = 0) : u = v := by
  funext t
  exact sub_eq_zero.mp ((truncNorm_eq_zero_iff (u - v) t).mp (h t) t le_rfl)

end TruncatedInnerNorm

/-! ### Causality, Truncated Lipschitzness, Bi-Lipschitzness, and Shift Operators -/

section CausalBiLipschitz

/-- A discrete-time signal operator $G : \ell^m \to \ell^n$ is *causal* if whenever $u'_t = u_t$
for all $t \le T$, we have $G(u')_t = G(u)_t$ for all $t \le T$. -/
@[expose] def IsCausalOperator {m n : ℕ}
    (G : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ u u' T, (∀ t ≤ T, u' t = u t) → ∀ t ≤ T, G u' t = G u t

/-- Definitional unfolding of `PaperLib.Optimization.IsCausalOperator`. -/
theorem isCausalOperator_def {m n : ℕ}
    (G : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin n))) :
    IsCausalOperator G ↔ ∀ u u' T, (∀ t ≤ T, u' t = u t) → ∀ t ≤ T, G u' t = G u t :=
  Iff.rfl

/-- Characterization of `PaperLib.Optimization.IsCausalOperator`. -/
@[grind =]
theorem isCausalOperator_iff {m n : ℕ}
    {G : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin n))} :
    IsCausalOperator G ↔ ∀ u u' T, (∀ t ≤ T, u' t = u t) → ∀ t ≤ T, G u' t = G u t :=
  Iff.rfl

/-- A discrete-time signal operator $G : \ell^m \to \ell^n$ is *$\nu$-truncated Lipschitz*
($\nu > 0$) if $\|G(u') - G(u)\|_T \le \nu \|u' - u\|_T$ for all $u, u' \in \ell^m$ and
$T \in \mathbb{N}$. -/
@[expose] def IsTruncLipschitz {m n : ℕ}
    (G : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin n))) (ν : ℝ) : Prop :=
  0 < ν ∧ ∀ u u' T, truncNorm (G u' - G u) T ≤ ν * truncNorm (u' - u) T

/-- Definitional unfolding of `PaperLib.Optimization.IsTruncLipschitz`. -/
theorem isTruncLipschitz_def {m n : ℕ}
    (G : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin n))) (ν : ℝ) :
    IsTruncLipschitz G ν ↔
      0 < ν ∧ ∀ u u' T, truncNorm (G u' - G u) T ≤ ν * truncNorm (u' - u) T :=
  Iff.rfl

/-- Characterization of `PaperLib.Optimization.IsTruncLipschitz`. -/
@[grind =]
theorem isTruncLipschitz_iff {m n : ℕ}
    {G : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin n))} {ν : ℝ} :
    IsTruncLipschitz G ν ↔
      0 < ν ∧ ∀ u u' T, truncNorm (G u' - G u) T ≤ ν * truncNorm (u' - u) T :=
  Iff.rfl

/-- A discrete-time signal operator $G : \ell^m \to \ell^n$ is *$\mu$-truncated inverse
Lipschitz* ($\mu > 0$) if $\mu \|u' - u\|_T \le \|G(u') - G(u)\|_T$ for all $u, u' \in \ell^m$ and
$T \in \mathbb{N}$. -/
@[expose] def IsTruncInvLipschitz {m n : ℕ}
    (G : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin n))) (μ : ℝ) : Prop :=
  0 < μ ∧ ∀ u u' T, μ * truncNorm (u' - u) T ≤ truncNorm (G u' - G u) T

/-- Definitional unfolding of `PaperLib.Optimization.IsTruncInvLipschitz`. -/
theorem isTruncInvLipschitz_def {m n : ℕ}
    (G : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin n))) (μ : ℝ) :
    IsTruncInvLipschitz G μ ↔
      0 < μ ∧ ∀ u u' T, μ * truncNorm (u' - u) T ≤ truncNorm (G u' - G u) T :=
  Iff.rfl

/-- Characterization of `PaperLib.Optimization.IsTruncInvLipschitz`. -/
@[grind =]
theorem isTruncInvLipschitz_iff {m n : ℕ}
    {G : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin n))} {μ : ℝ} :
    IsTruncInvLipschitz G μ ↔
      0 < μ ∧ ∀ u u' T, μ * truncNorm (u' - u) T ≤ truncNorm (G u' - G u) T :=
  Iff.rfl

/-- A discrete-time signal operator $G : \ell^m \to \ell^n$ is *$(\mu, \nu)$-truncated
bi-Lipschitz* ($0 < \mu \le \nu$) if it is both $\nu$-truncated Lipschitz and $\mu$-truncated
inverse Lipschitz. -/
@[expose] def IsTruncBiLipschitz {m n : ℕ}
    (G : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin n))) (μ ν : ℝ) : Prop :=
  0 < μ ∧ μ ≤ ν ∧ IsTruncLipschitz G ν ∧ IsTruncInvLipschitz G μ

/-- Definitional unfolding of `PaperLib.Optimization.IsTruncBiLipschitz`. -/
theorem isTruncBiLipschitz_def {m n : ℕ}
    (G : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin n))) (μ ν : ℝ) :
    IsTruncBiLipschitz G μ ν ↔
      0 < μ ∧ μ ≤ ν ∧ IsTruncLipschitz G ν ∧ IsTruncInvLipschitz G μ :=
  Iff.rfl

/-- Characterization of `PaperLib.Optimization.IsTruncBiLipschitz`. -/
@[grind =]
theorem isTruncBiLipschitz_iff {m n : ℕ}
    {G : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin n))} {μ ν : ℝ} :
    IsTruncBiLipschitz G μ ν ↔
      0 < μ ∧ μ ≤ ν ∧ IsTruncLipschitz G ν ∧ IsTruncInvLipschitz G μ :=
  Iff.rfl

/-- Every truncated Lipschitz operator on $\ell^m$ is automatically causal. -/
theorem IsTruncLipschitz.isCausalOperator {m n : ℕ}
    {G : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin n))}
    {ν : ℝ} (hG : IsTruncLipschitz G ν) : IsCausalOperator G := by
  intro u u' T hu
  have hu0 : truncNorm (u' - u) T = 0 :=
    (truncNorm_eq_zero_iff (u' - u) T).mpr fun t ht ↦ sub_eq_zero.mpr (hu t ht)
  have hle : truncNorm (G u' - G u) T ≤ 0 := by
    have h := hG.2 u u' T
    rwa [hu0, mul_zero] at h
  have hG0 : truncNorm (G u' - G u) T = 0 :=
    le_antisymm hle (truncNorm_nonneg _ _)
  intro t ht
  exact sub_eq_zero.mp ((truncNorm_eq_zero_iff (G u' - G u) T).mp hG0 t ht)

/-- Composition of causal operators is causal. -/
theorem IsCausalOperator.comp {m n p : ℕ}
    {G₂ : (ℕ → EuclideanSpace ℝ (Fin n)) → (ℕ → EuclideanSpace ℝ (Fin p))}
    {G₁ : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin n))}
    (h₂ : IsCausalOperator G₂) (h₁ : IsCausalOperator G₁) :
    IsCausalOperator (G₂ ∘ G₁) :=
  fun u u' T h t ht ↦ h₂ (G₁ u) (G₁ u') T (h₁ u u' T h) t ht

/-- Composition of truncated Lipschitz operators is truncated Lipschitz with product constant. -/
theorem IsTruncLipschitz.comp {m n p : ℕ}
    {G₂ : (ℕ → EuclideanSpace ℝ (Fin n)) → (ℕ → EuclideanSpace ℝ (Fin p))}
    {G₁ : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin n))}
    {ν₂ ν₁ : ℝ} (h₂ : IsTruncLipschitz G₂ ν₂) (h₁ : IsTruncLipschitz G₁ ν₁) :
    IsTruncLipschitz (G₂ ∘ G₁) (ν₂ * ν₁) := by
  refine ⟨mul_pos h₂.1 h₁.1, fun u u' T ↦ ?_⟩
  calc truncNorm ((G₂ ∘ G₁) u' - (G₂ ∘ G₁) u) T
      = truncNorm (G₂ (G₁ u') - G₂ (G₁ u)) T := rfl
    _ ≤ ν₂ * truncNorm (G₁ u' - G₁ u) T := h₂.2 (G₁ u) (G₁ u') T
    _ ≤ ν₂ * (ν₁ * truncNorm (u' - u) T) :=
        mul_le_mul_of_nonneg_left (h₁.2 u u' T) h₂.1.le
    _ = (ν₂ * ν₁) * truncNorm (u' - u) T := (mul_assoc _ _ _).symm

/-- Composition of truncated inverse-Lipschitz operators is truncated inverse-Lipschitz with product
constant. -/
theorem IsTruncInvLipschitz.comp {m n p : ℕ}
    {G₂ : (ℕ → EuclideanSpace ℝ (Fin n)) → (ℕ → EuclideanSpace ℝ (Fin p))}
    {G₁ : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin n))}
    {μ₂ μ₁ : ℝ} (h₂ : IsTruncInvLipschitz G₂ μ₂) (h₁ : IsTruncInvLipschitz G₁ μ₁) :
    IsTruncInvLipschitz (G₂ ∘ G₁) (μ₂ * μ₁) := by
  refine ⟨mul_pos h₂.1 h₁.1, fun u u' T ↦ ?_⟩
  calc (μ₂ * μ₁) * truncNorm (u' - u) T
      = μ₂ * (μ₁ * truncNorm (u' - u) T) := mul_assoc _ _ _
    _ ≤ μ₂ * truncNorm (G₁ u' - G₁ u) T :=
        mul_le_mul_of_nonneg_left (h₁.2 u u' T) h₂.1.le
    _ ≤ truncNorm (G₂ (G₁ u') - G₂ (G₁ u)) T := h₂.2 (G₁ u) (G₁ u') T

/-- Composition of truncated bi-Lipschitz operators is truncated bi-Lipschitz with product
bounds. -/
theorem IsTruncBiLipschitz.comp {m n p : ℕ}
    {G₂ : (ℕ → EuclideanSpace ℝ (Fin n)) → (ℕ → EuclideanSpace ℝ (Fin p))}
    {G₁ : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin n))}
    {μ₂ ν₂ μ₁ ν₁ : ℝ} (h₂ : IsTruncBiLipschitz G₂ μ₂ ν₂) (h₁ : IsTruncBiLipschitz G₁ μ₁ ν₁) :
    IsTruncBiLipschitz (G₂ ∘ G₁) (μ₂ * μ₁) (ν₂ * ν₁) :=
  ⟨mul_pos h₂.1 h₁.1,
    mul_le_mul h₂.2.1 h₁.2.1 h₁.1.le (h₂.1.trans_le h₂.2.1).le,
    h₂.2.2.1.comp h₁.2.2.1, h₂.2.2.2.comp h₁.2.2.2⟩

/-- Every truncated inverse-Lipschitz operator is injective. -/
theorem IsTruncInvLipschitz.injective {m n : ℕ}
    {G : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin n))}
    {μ : ℝ} (hG : IsTruncInvLipschitz G μ) : Function.Injective G := by
  intro u u' hu
  refine (eq_of_forall_truncNorm_sub_eq_zero fun T ↦ ?_).symm
  have hle : μ * truncNorm (u' - u) T ≤ 0 := by
    have h := hG.2 u u' T
    rwa [hu, sub_self, truncNorm_zero] at h
  nlinarith [hG.1, truncNorm_nonneg (u' - u) T]

/-- Every truncated bi-Lipschitz operator is injective. -/
theorem IsTruncBiLipschitz.injective {m n : ℕ}
    {G : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin n))}
    {μ ν : ℝ} (hG : IsTruncBiLipschitz G μ ν) : Function.Injective G :=
  hG.2.2.2.injective

/-- The identity operator on $\ell^m$ is $(1, 1)$-truncated bi-Lipschitz. -/
theorem isTruncBiLipschitz_one_id {m : ℕ} :
    IsTruncBiLipschitz
      (id : (ℕ → EuclideanSpace ℝ (Fin m)) → ℕ → EuclideanSpace ℝ (Fin m)) 1 1 :=
  ⟨zero_lt_one, le_rfl, ⟨zero_lt_one, fun u u' T ↦ by simp⟩,
    ⟨zero_lt_one, fun u u' T ↦ by simp⟩⟩

/-- Right-shift operator $\mathcal{S}_R(u) = (0, u_0, u_1, \dots)$ on $\ell^m$. -/
def rightShift {m : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    ℕ → EuclideanSpace ℝ (Fin m)
  | 0 => 0
  | t + 1 => u t

/-- At time `0`, `PaperLib.Optimization.rightShift u 0 = 0`. -/
@[simp, grind =]
theorem rightShift_zero {m : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    rightShift u 0 = 0 := by
  rfl

/-- At successor time `t + 1`, `PaperLib.Optimization.rightShift u (t + 1) = u t`. -/
@[simp, grind =]
theorem rightShift_succ {m : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    rightShift u (t + 1) = u t := by
  rfl

/-- Left-shift operator $\mathcal{S}_L(u) = (u_1, u_2, \dots)$ on $\ell^m$. -/
def leftShift {m : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    EuclideanSpace ℝ (Fin m) :=
  u (t + 1)

/-- Definitional unfolding of `PaperLib.Optimization.leftShift`. -/
theorem leftShift_def {m : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    leftShift u = fun t ↦ u (t + 1) := by
  rfl

/-- Pointwise evaluation of `PaperLib.Optimization.leftShift`. -/
@[simp, grind =]
theorem leftShift_apply {m : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    leftShift u t = u (t + 1) := by
  rfl

/-- `PaperLib.Optimization.leftShift` is a left inverse of `PaperLib.Optimization.rightShift`. -/
@[simp, grind =]
theorem leftShift_rightShift {m : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    leftShift (rightShift u) = u := by
  funext t; rfl

/-- The right-shift operator `PaperLib.Optimization.rightShift` is causal. -/
theorem isCausalOperator_rightShift {m : ℕ} :
    IsCausalOperator (rightShift (m := m)) := by
  intro u u' T h t ht
  cases t with
  | zero => rfl
  | succ k => exact h k (Nat.le_of_succ_le ht)

/-- At horizon `0`, the truncated norm of `PaperLib.Optimization.rightShift u` is `0`. -/
@[simp]
theorem truncNorm_rightShift_zero {m : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    truncNorm (rightShift u) 0 = 0 := by
  simp [truncNorm]

/-- At horizon `T + 1`, the truncated norm of `PaperLib.Optimization.rightShift u` equals
`truncNorm u T`. -/
@[simp]
theorem truncNorm_rightShift_succ {m : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin m)) (T : ℕ) :
    truncNorm (rightShift u) (T + 1) = truncNorm u T := by
  rw [truncNorm_def, truncNorm_def, Finset.sum_range_succ']
  simp

private lemma rightShift_sub {m : ℕ} (u' u : ℕ → EuclideanSpace ℝ (Fin m)) :
    rightShift u' - rightShift u = rightShift (u' - u) := by
  funext t; cases t <;> simp

/-- The right-shift operator `PaperLib.Optimization.rightShift` is $1$-truncated Lipschitz. -/
theorem isTruncLipschitz_one_rightShift {m : ℕ} :
    IsTruncLipschitz (rightShift (m := m)) 1 := by
  refine ⟨zero_lt_one, fun u u' T ↦ ?_⟩
  rw [one_mul, rightShift_sub]
  cases T with
  | zero =>
    rw [truncNorm_rightShift_zero]
    exact truncNorm_nonneg _ 0
  | succ k =>
    rw [truncNorm_rightShift_succ]
    exact truncNorm_mono (u' - u) (Nat.le_succ k)

private lemma exists_ne_zero_euclideanSpace {m : ℕ} (hm : 0 < m) :
    ∃ v : EuclideanSpace ℝ (Fin m), v ≠ 0 := by
  let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ))
  refine ⟨v, fun h ↦ ?_⟩
  have h0 : v ⟨0, hm⟩ = (0 : EuclideanSpace ℝ (Fin m)) ⟨0, hm⟩ := congrArg (fun x ↦ x ⟨0, hm⟩) h
  norm_num [v] at h0

private lemma truncNorm_const_sub_zero_pos {m : ℕ} {v₀ : EuclideanSpace ℝ (Fin m)}
    (hv₀ : v₀ ≠ 0) :
    0 < truncNorm ((fun _ : ℕ ↦ v₀) - (0 : ℕ → EuclideanSpace ℝ (Fin m))) 0 := by
  by_contra! hle
  have heq : truncNorm ((fun _ : ℕ ↦ v₀) - (0 : ℕ → EuclideanSpace ℝ (Fin m))) 0 = 0 :=
    le_antisymm hle (truncNorm_nonneg _ _)
  have hv0' : ((fun _ : ℕ ↦ v₀) - (0 : ℕ → EuclideanSpace ℝ (Fin m))) 0 = 0 :=
    (truncNorm_eq_zero_iff _ 0).mp heq 0 le_rfl
  simp only [Pi.sub_apply, Pi.zero_apply, sub_zero] at hv0'
  exact hv₀ hv0'

/-- For `0 < m`, `PaperLib.Optimization.rightShift` is not $\mu$-truncated inverse Lipschitz for
any $\mu > 0$ (witnessed at $T = 0$). -/
theorem not_isTruncInvLipschitz_rightShift {m : ℕ} (hm : 0 < m) {μ : ℝ} (hμ : 0 < μ) :
    ¬ IsTruncInvLipschitz (rightShift (m := m)) μ := by
  intro h
  obtain ⟨v₀, hv₀⟩ := exists_ne_zero_euclideanSpace hm
  have h0 := h.2 0 (fun _ ↦ v₀) 0
  rw [rightShift_sub, truncNorm_rightShift_zero] at h0
  linarith [mul_pos hμ (truncNorm_const_sub_zero_pos hv₀)]

/-- For `0 < m`, `PaperLib.Optimization.rightShift` is not $(\mu, \nu)$-truncated bi-Lipschitz for
any $\mu, \nu \in \mathbb{R}$. -/
theorem not_isTruncBiLipschitz_rightShift {m : ℕ} (hm : 0 < m) {μ ν : ℝ} :
    ¬ IsTruncBiLipschitz (rightShift (m := m)) μ ν :=
  fun h ↦ not_isTruncInvLipschitz_rightShift hm h.1 h.2.2.2

/-- In the degenerate zero-dimensional case `m = 0`, `PaperLib.Optimization.rightShift` is
$(1, 1)$-truncated bi-Lipschitz. -/
theorem isTruncBiLipschitz_one_rightShift_of_eq_zero {m : ℕ} (hm : m = 0) :
    IsTruncBiLipschitz (rightShift (m := m)) 1 1 := by
  subst hm
  refine ⟨zero_lt_one, le_rfl, isTruncLipschitz_one_rightShift, ⟨zero_lt_one, fun u u' T ↦ ?_⟩⟩
  have h0 : u' - u = 0 := funext fun t ↦ Subsingleton.elim _ _
  have h1 : rightShift u' - rightShift u = 0 := funext fun t ↦ Subsingleton.elim _ _
  rw [h0, h1, truncNorm_zero]
  norm_num

/-- For `0 < m`, `PaperLib.Optimization.rightShift` is not surjective. -/
theorem not_surjective_rightShift {m : ℕ} (hm : 0 < m) :
    ¬ Function.Surjective (rightShift (m := m)) := by
  intro hsurj
  obtain ⟨v₀, hv₀⟩ := exists_ne_zero_euclideanSpace hm
  obtain ⟨u, hu⟩ := hsurj (fun _ ↦ v₀)
  have h0 : rightShift u 0 = v₀ := congrArg (fun f ↦ f 0) hu
  rw [rightShift_zero] at h0
  exact hv₀ h0.symm

/-- For `0 < m`, `PaperLib.Optimization.leftShift` is not causal. -/
theorem not_isCausalOperator_leftShift {m : ℕ} (hm : 0 < m) :
    ¬ IsCausalOperator (leftShift (m := m)) := by
  classical
  intro hcausal
  obtain ⟨v₀, hv₀⟩ := exists_ne_zero_euclideanSpace hm
  let u' : ℕ → EuclideanSpace ℝ (Fin m) := fun t ↦ if t = 1 then v₀ else 0
  have hagree : ∀ t ≤ 0, u' t = (0 : ℕ → EuclideanSpace ℝ (Fin m)) t := fun t ht ↦ by
    have ht0 : t = 0 := Nat.le_zero.mp ht
    simp [u', ht0]
  have h0 := hcausal 0 u' 0 hagree 0 le_rfl
  simp only [leftShift_apply, zero_add, ↓reduceIte, Pi.zero_apply, u'] at h0
  exact hv₀ h0

end CausalBiLipschitz

/-! ### Strongly I/O Monotone Operators, Bijectivity, and Witnesses -/

section StronglyIOMonotone

/-- A vector map $g : \mathbb{R}^m \to \mathbb{R}^m$ is *$(\sigma, \eta)$-strongly I/O monotone*
($\sigma > 0$, $\eta > 0$, $\sigma \eta \le 1$) if
$2 \langle g(u') - g(u), u' - u \rangle \ge \sigma \|u' - u\|^2 + \eta \|g(u') - g(u)\|^2$
for all $u, u' \in \mathbb{R}^m$. -/
@[expose] def IsVecStronglyIOMonotone {m : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (σ η : ℝ) : Prop :=
  0 < σ ∧ 0 < η ∧ σ * η ≤ 1 ∧
    ∀ u u', 2 * ⟪g u' - g u, u' - u⟫_ℝ ≥ σ * ‖u' - u‖ ^ 2 + η * ‖g u' - g u‖ ^ 2

/-- Definitional unfolding of `PaperLib.Optimization.IsVecStronglyIOMonotone`. -/
theorem isVecStronglyIOMonotone_def {m : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (σ η : ℝ) :
    IsVecStronglyIOMonotone g σ η ↔
      0 < σ ∧ 0 < η ∧ σ * η ≤ 1 ∧
        ∀ u u', 2 * ⟪g u' - g u, u' - u⟫_ℝ ≥ σ * ‖u' - u‖ ^ 2 + η * ‖g u' - g u‖ ^ 2 :=
  Iff.rfl

/-- Characterization of `PaperLib.Optimization.IsVecStronglyIOMonotone`. -/
@[grind =]
theorem isVecStronglyIOMonotone_iff {m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {σ η : ℝ} :
    IsVecStronglyIOMonotone g σ η ↔
      0 < σ ∧ 0 < η ∧ σ * η ≤ 1 ∧
        ∀ u u', 2 * ⟪g u' - g u, u' - u⟫_ℝ ≥ σ * ‖u' - u‖ ^ 2 + η * ‖g u' - g u‖ ^ 2 :=
  Iff.rfl

/-- A discrete-time signal operator $M : \ell^m \to \ell^m$ is *$(\sigma, \eta)$-strongly I/O
monotone* ($\sigma > 0$, $\eta > 0$, $\sigma \eta \le 1$) if
$2 \langle M(u') - M(u), u' - u \rangle_T \ge \sigma \|u' - u\|_T^2 + \eta \|M(u') - M(u)\|_T^2$
for all $u, u' \in \ell^m$ and $T \in \mathbb{N}$. -/
@[expose] def IsStronglyIOMonotone {m : ℕ}
    (M : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin m))) (σ η : ℝ) : Prop :=
  0 < σ ∧ 0 < η ∧ σ * η ≤ 1 ∧
    ∀ u u' T, 2 * truncInner (M u' - M u) (u' - u) T ≥
      σ * truncNorm (u' - u) T ^ 2 + η * truncNorm (M u' - M u) T ^ 2

/-- Definitional unfolding of `PaperLib.Optimization.IsStronglyIOMonotone`. -/
theorem isStronglyIOMonotone_def {m : ℕ}
    (M : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin m))) (σ η : ℝ) :
    IsStronglyIOMonotone M σ η ↔
      0 < σ ∧ 0 < η ∧ σ * η ≤ 1 ∧
        ∀ u u' T, 2 * truncInner (M u' - M u) (u' - u) T ≥
          σ * truncNorm (u' - u) T ^ 2 + η * truncNorm (M u' - M u) T ^ 2 :=
  Iff.rfl

/-- Characterization of `PaperLib.Optimization.IsStronglyIOMonotone`. -/
@[grind =]
theorem isStronglyIOMonotone_iff {m : ℕ}
    {M : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin m))} {σ η : ℝ} :
    IsStronglyIOMonotone M σ η ↔
      0 < σ ∧ 0 < η ∧ σ * η ≤ 1 ∧
        ∀ u u' T, 2 * truncInner (M u' - M u) (u' - u) T ≥
          σ * truncNorm (u' - u) T ^ 2 + η * truncNorm (M u' - M u) T ^ 2 :=
  Iff.rfl

/-- Lower bi-Lipschitz modulus $\mu = \frac{1 - \sqrt{1 - \sigma \eta}}{\eta}$ associated with
$(\sigma, \eta)$-strong I/O monotonicity. -/
noncomputable def ioLowerLip (σ η : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - σ * η)) / η

/-- Definitional unfolding of `PaperLib.Optimization.ioLowerLip`. -/
theorem ioLowerLip_def (σ η : ℝ) :
    ioLowerLip σ η = (1 - Real.sqrt (1 - σ * η)) / η := by
  rfl

/-- Upper bi-Lipschitz modulus $\nu = \frac{1 + \sqrt{1 - \sigma \eta}}{\eta}$ associated with
$(\sigma, \eta)$-strong I/O monotonicity. -/
noncomputable def ioUpperLip (σ η : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - σ * η)) / η

/-- Definitional unfolding of `PaperLib.Optimization.ioUpperLip`. -/
theorem ioUpperLip_def (σ η : ℝ) :
    ioUpperLip σ η = (1 + Real.sqrt (1 - σ * η)) / η := by
  rfl

/-- Positivity of `PaperLib.Optimization.ioLowerLip` when $\sigma > 0$, $\eta > 0$, and
$\sigma \eta \le 1$. -/
theorem ioLowerLip_pos {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (hση : σ * η ≤ 1) :
    0 < ioLowerLip σ η := by
  rw [ioLowerLip_def]
  have hlt : Real.sqrt (1 - σ * η) < 1 :=
    (Real.sqrt_lt (sub_nonneg.mpr hση) zero_le_one).mpr (by nlinarith [mul_pos hσ hη])
  exact div_pos (sub_pos.mpr hlt) hη

/-- Ordering `ioLowerLip σ η ≤ ioUpperLip σ η` when $\eta > 0$. -/
theorem ioLowerLip_le_ioUpperLip {σ η : ℝ} (hη : 0 < η) :
    ioLowerLip σ η ≤ ioUpperLip σ η := by
  rw [ioLowerLip_def, ioUpperLip_def]
  exact div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg (1 - σ * η)]) hη.le

/-- Algebraic recovery of $\sigma$ from $\mu = \mathrm{ioLowerLip}(\sigma, \eta)$ and
$\nu = \mathrm{ioUpperLip}(\sigma, \eta)$: $\frac{2 \mu \nu}{\mu + \nu} = \sigma$. -/
theorem two_mul_ioLowerLip_mul_ioUpperLip_div {σ η : ℝ} (hη : 0 < η) (hση : σ * η ≤ 1) :
    2 * ioLowerLip σ η * ioUpperLip σ η / (ioLowerLip σ η + ioUpperLip σ η) = σ := by
  rw [ioLowerLip_def, ioUpperLip_def]
  set s := Real.sqrt (1 - σ * η)
  have hs : s ^ 2 = 1 - σ * η := Real.sq_sqrt (sub_nonneg.mpr hση)
  have hnum : 2 * ((1 - s) / η) * ((1 + s) / η) = 2 * σ / η := by
    have h1 : (1 - s) * (1 + s) = σ * η := by linear_combination -hs
    calc 2 * ((1 - s) / η) * ((1 + s) / η)
        = 2 * ((1 - s) * (1 + s)) / (η * η) := by ring
      _ = 2 * (σ * η) / (η * η) := by rw [h1]
      _ = 2 * σ / η := by field_simp [hη.ne']
  have hden : (1 - s) / η + (1 + s) / η = 2 / η := by
    rw [← add_div]; ring_nf
  rw [hnum, hden]
  field_simp [hη.ne']

/-- Algebraic recovery of $\eta$ from $\mu = \mathrm{ioLowerLip}(\sigma, \eta)$ and
$\nu = \mathrm{ioUpperLip}(\sigma, \eta)$: $\frac{2}{\mu + \nu} = \eta$. -/
theorem two_div_ioLowerLip_add_ioUpperLip {σ η : ℝ} (hη : 0 < η) :
    2 / (ioLowerLip σ η + ioUpperLip σ η) = η := by
  rw [ioLowerLip_def, ioUpperLip_def, ← add_div]
  have hsum : 1 - Real.sqrt (1 - σ * η) + (1 + Real.sqrt (1 - σ * η)) = 2 := by ring
  rw [hsum, div_div_eq_mul_div]
  field_simp [hη.ne']

private lemma io_quad_bounds {σ η a b c : ℝ} (hσ : 0 < σ) (hη : 0 < η) (hση : σ * η ≤ 1)
    (ha : 0 ≤ a) (hc : c ≤ b * a) (hineq : σ * a ^ 2 + η * b ^ 2 ≤ 2 * c) :
    ioLowerLip σ η * a ≤ b ∧ b ≤ ioUpperLip σ η * a := by
  set μ := ioLowerLip σ η
  set ν := ioUpperLip σ η
  have hμ_pos : 0 < μ := ioLowerLip_pos hσ hη hση
  have hμν : μ ≤ ν := ioLowerLip_le_ioUpperLip hη
  have hsum_pos : 0 < μ + ν := add_pos hμ_pos (hμ_pos.trans_le hμν)
  have hσ_eq : σ = 2 * μ * ν / (μ + ν) := (two_mul_ioLowerLip_mul_ioUpperLip_div hη hση).symm
  have hη_eq : η = 2 / (μ + ν) := (two_div_ioLowerLip_add_ioUpperLip hη).symm
  have hprod_nonneg : 0 ≤ (b - μ * a) * (ν * a - b) := by
    have hcomb : (μ + ν) * (σ * a ^ 2 + η * b ^ 2) ≤ (μ + ν) * (2 * (b * a)) :=
      mul_le_mul_of_nonneg_left (hineq.trans (by linarith)) hsum_pos.le
    have hleft : (μ + ν) * (σ * a ^ 2 + η * b ^ 2) = 2 * (μ * ν * a ^ 2 + b ^ 2) := by
      rw [hσ_eq, hη_eq]
      field_simp [hsum_pos.ne']
    linarith
  constructor
  · by_contra! hlt
    have hlt2 : b < ν * a := hlt.trans_le (mul_le_mul_of_nonneg_right hμν ha)
    have hneg : (b - μ * a) * (ν * a - b) < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr hlt2)
    linarith
  · by_contra! hlt
    have hlt2 : μ * a < b := (mul_le_mul_of_nonneg_right hμν ha).trans_lt hlt
    have hneg : (b - μ * a) * (ν * a - b) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr hlt2) (sub_neg.mpr hlt)
    linarith

/-- Every $(\sigma, \eta)$-strongly I/O monotone signal operator is causal. -/
theorem IsStronglyIOMonotone.isCausal {m : ℕ}
    {M : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin m))}
    {σ η : ℝ} (hM : IsStronglyIOMonotone M σ η) : IsCausalOperator M := by
  intro u u' T hu
  have hinner : truncInner (M u' - M u) (u' - u) T = 0 := by
    rw [truncInner_def]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have hsub : (u' - u) t = 0 :=
      sub_eq_zero.mpr (hu t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)))
    simp [hsub]
  have hu0 : truncNorm (u' - u) T = 0 :=
    (truncNorm_eq_zero_iff (u' - u) T).mpr fun t ht ↦ sub_eq_zero.mpr (hu t ht)
  have hineq := hM.2.2.2 u u' T
  rw [hinner, hu0] at hineq
  have hle : η * truncNorm (M u' - M u) T ^ 2 ≤ 0 := by linarith
  have hnorm0 : truncNorm (M u' - M u) T = 0 := by
    by_contra! hne
    have hpos : 0 < truncNorm (M u' - M u) T :=
      lt_of_le_of_ne (truncNorm_nonneg _ _) (Ne.symm hne)
    linarith [hle, mul_pos hM.2.1 (sq_pos_of_pos hpos)]
  intro t ht
  exact sub_eq_zero.mp ((truncNorm_eq_zero_iff (M u' - M u) T).mp hnorm0 t ht)

/-- Every $(\sigma, \eta)$-strongly I/O monotone signal operator is
$(\mathrm{ioLowerLip}\,\sigma\,\eta, \mathrm{ioUpperLip}\,\sigma\,\eta)$-truncated bi-Lipschitz.
-/
theorem IsStronglyIOMonotone.isTruncBiLipschitz {m : ℕ}
    {M : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin m))}
    {σ η : ℝ} (hM : IsStronglyIOMonotone M σ η) :
    IsTruncBiLipschitz M (ioLowerLip σ η) (ioUpperLip σ η) := by
  have hμ : 0 < ioLowerLip σ η := ioLowerLip_pos hM.1 hM.2.1 hM.2.2.1
  have hμν : ioLowerLip σ η ≤ ioUpperLip σ η := ioLowerLip_le_ioUpperLip hM.2.1
  have hbounds : ∀ u u' T,
      ioLowerLip σ η * truncNorm (u' - u) T ≤ truncNorm (M u' - M u) T ∧
        truncNorm (M u' - M u) T ≤ ioUpperLip σ η * truncNorm (u' - u) T :=
    fun u u' T ↦ io_quad_bounds hM.1 hM.2.1 hM.2.2.1 (truncNorm_nonneg (u' - u) T)
      ((le_abs_self _).trans (abs_truncInner_le_truncNorm_mul (M u' - M u) (u' - u) T))
      (hM.2.2.2 u u' T)
  exact ⟨hμ, hμν, ⟨hμ.trans_le hμν, fun u u' T ↦ (hbounds u u' T).2⟩,
    ⟨hμ, fun u u' T ↦ (hbounds u u' T).1⟩⟩

private lemma IsVecStronglyIOMonotone.bounds {m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ η : ℝ} (hg : IsVecStronglyIOMonotone g σ η) (u u' : EuclideanSpace ℝ (Fin m)) :
    ioLowerLip σ η * ‖u' - u‖ ≤ ‖g u' - g u‖ ∧ ‖g u' - g u‖ ≤ ioUpperLip σ η * ‖u' - u‖ :=
  io_quad_bounds hg.1 hg.2.1 hg.2.2.1 (norm_nonneg (u' - u))
    (real_inner_le_norm (g u' - g u) (u' - u)) (hg.2.2.2 u u')

/-- Every $(\sigma, \eta)$-strongly I/O monotone map on $\mathbb{R}^m$ is injective. -/
theorem IsVecStronglyIOMonotone.injective {m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ η : ℝ} (hg : IsVecStronglyIOMonotone g σ η) : Function.Injective g := by
  intro u u' hu
  have hle : ioLowerLip σ η * ‖u' - u‖ ≤ ‖g u' - g u‖ := (hg.bounds u u').1
  rw [hu, sub_self, norm_zero] at hle
  have hnorm0 : ‖u' - u‖ = 0 := by
    nlinarith [ioLowerLip_pos hg.1 hg.2.1 hg.2.2.1, norm_nonneg (u' - u)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm

/-- Every $(\sigma, \eta)$-strongly I/O monotone map on $\mathbb{R}^m$ is continuous. -/
theorem IsVecStronglyIOMonotone.continuous {m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ η : ℝ} (hg : IsVecStronglyIOMonotone g σ η) : Continuous g := by
  have hν_nonneg : 0 ≤ ioUpperLip σ η :=
    (ioLowerLip_pos hg.1 hg.2.1 hg.2.2.1).le.trans (ioLowerLip_le_ioUpperLip hg.2.1)
  refine LipschitzWith.continuous
    (LipschitzWith.of_dist_le_mul (K := ⟨ioUpperLip σ η, hν_nonneg⟩) fun u' u ↦ ?_)
  rw [dist_eq_norm, dist_eq_norm]
  exact (hg.bounds u u').2

/-- Every $(\sigma, \eta)$-strongly I/O monotone map on $\mathbb{R}^m$ is surjective (via Minty's
theorem applied to $x \mapsto g(x) - \frac{\sigma}{2} x$). -/
theorem IsVecStronglyIOMonotone.surjective {m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ η : ℝ} (hg : IsVecStronglyIOMonotone g σ η) : Function.Surjective g := by
  intro y
  let B : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun x ↦ g x - (σ / 2) • x
  have hB_mono : IsMonotoneOperator B := by
    intro u' u
    have hsub : B u' - B u = (g u' - g u) - (σ / 2) • (u' - u) := by
      simp only [B, smul_sub]; abel
    rw [hsub, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hineq := hg.2.2.2 u u'
    have hη_nonneg : 0 ≤ η * ‖g u' - g u‖ ^ 2 := mul_nonneg hg.2.1.le (sq_nonneg _)
    linarith
  have hB_cont : Continuous B :=
    hg.continuous.sub (continuous_id.const_smul (σ / 2))
  have hB_max : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun B) :=
    MonotoneOperator.isMaximalMonotone_ofFun_of_continuous hB_mono hB_cont
  have hσ2 : 0 < σ / 2 := half_pos hg.1
  have hγ : 0 < (σ / 2)⁻¹ := inv_pos.mpr hσ2
  obtain ⟨x, ⟨u, hu, hx_eq⟩, _⟩ := hB_max.existsUnique_resolvent_eq hγ ((σ / 2)⁻¹ • y)
  rw [MonotoneOperator.mem_ofFun_iff] at hu
  rw [hu] at hx_eq
  have hgx : (σ / 2)⁻¹ • g x = (σ / 2)⁻¹ • y := by
    calc (σ / 2)⁻¹ • g x
        = x + (σ / 2)⁻¹ • (g x - (σ / 2) • x) := by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hσ2.ne', one_smul]; abel
      _ = (σ / 2)⁻¹ • y := hx_eq
  exact ⟨x, (smul_right_inj hγ.ne').mp hgx⟩

/-- Every $(\sigma, \eta)$-strongly I/O monotone map on $\mathbb{R}^m$ is bijective. -/
theorem IsVecStronglyIOMonotone.bijective {m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ η : ℝ} (hg : IsVecStronglyIOMonotone g σ η) : Function.Bijective g :=
  ⟨hg.injective, hg.surjective⟩

private def extendPrefix {m t : ℕ} (p : Fin t → EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin m)) (k : ℕ) : EuclideanSpace ℝ (Fin m) :=
  if hk : k < t then p ⟨k, hk⟩ else v

private lemma isVecStronglyIOMonotone_slice {m : ℕ}
    {M : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin m))}
    {σ η : ℝ} (hM : IsStronglyIOMonotone M σ η) (t : ℕ)
    (p : Fin t → EuclideanSpace ℝ (Fin m)) :
    IsVecStronglyIOMonotone (fun v ↦ M (extendPrefix p v) t) σ η := by
  refine ⟨hM.1, hM.2.1, hM.2.2.1, fun v v' ↦ ?_⟩
  let u := extendPrefix p v
  let u' := extendPrefix p v'
  have hu_lt : ∀ k < t, u' k = u k := fun k hk ↦ by simp [u, u', extendPrefix, hk]
  have hMu_lt : ∀ k < t, M u' k = M u k := fun k hk ↦
    hM.isCausal u u' k (fun s hs ↦ hu_lt s (lt_of_le_of_lt hs hk)) k le_rfl
  have hut : u' t - u t = v' - v := by simp [u, u', extendPrefix]
  have hinner : truncInner (M u' - M u) (u' - u) t = ⟪M u' t - M u t, v' - v⟫_ℝ := by
    rw [truncInner_def, Finset.sum_range_succ]
    have hsum0 : ∑ k ∈ Finset.range t, ⟪(M u' - M u) k, (u' - u) k⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        simp [Pi.sub_apply, hu_lt k (Finset.mem_range.mp hk)]
    rw [hsum0, zero_add]
    simp [Pi.sub_apply, hut]
  have hnorm_u : truncNorm (u' - u) t ^ 2 = ‖v' - v‖ ^ 2 := by
    rw [sq_truncNorm, Finset.sum_range_succ]
    have hsum0 : ∑ k ∈ Finset.range t, ‖(u' - u) k‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        simp [Pi.sub_apply, hu_lt k (Finset.mem_range.mp hk)]
    rw [hsum0, zero_add]
    simp [Pi.sub_apply, hut]
  have hnorm_y : truncNorm (M u' - M u) t ^ 2 = ‖M u' t - M u t‖ ^ 2 := by
    rw [sq_truncNorm, Finset.sum_range_succ]
    have hsum0 : ∑ k ∈ Finset.range t, ‖(M u' - M u) k‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        simp [Pi.sub_apply, hMu_lt k (Finset.mem_range.mp hk)]
    rw [hsum0, zero_add]
    simp [Pi.sub_apply]
  have hineq := hM.2.2.2 u u' t
  rwa [hinner, hnorm_u, hnorm_y] at hineq

private noncomputable def buildPrefix {m : ℕ}
    (next : (t : ℕ) → (Fin t → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m)) :
    (t : ℕ) → Fin t → EuclideanSpace ℝ (Fin m)
  | 0 => Fin.elim0
  | t + 1 => Fin.snoc (buildPrefix next t) (next t (buildPrefix next t))

private lemma buildPrefix_lt {m : ℕ}
    (next : (t : ℕ) → (Fin t → EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m))
    (t k : ℕ) (hk : k < t) :
    buildPrefix next t ⟨k, hk⟩ = next k (buildPrefix next k) := by
  induction t with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
    · have hcast : (⟨k, hk⟩ : Fin (n + 1)) = (⟨k, hlt⟩ : Fin n).castSucc := rfl
      rw [hcast, buildPrefix, Fin.snoc_castSucc]
      exact ih hlt
    · subst heq
      have hlast : (⟨k, hk⟩ : Fin (k + 1)) = Fin.last k := rfl
      rw [hlast, buildPrefix, Fin.snoc_last]

/-- Every $(\sigma, \eta)$-strongly I/O monotone signal operator on $\ell^m$ is injective. -/
theorem IsStronglyIOMonotone.injective {m : ℕ}
    {M : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin m))}
    {σ η : ℝ} (hM : IsStronglyIOMonotone M σ η) : Function.Injective M :=
  hM.isTruncBiLipschitz.injective

/-- Every $(\sigma, \eta)$-strongly I/O monotone signal operator on $\ell^m$ is surjective,
constructed step-by-step via causality and finite-dimensional Minty surjectivity on each time
slice. -/
theorem IsStronglyIOMonotone.surjective {m : ℕ}
    {M : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin m))}
    {σ η : ℝ} (hM : IsStronglyIOMonotone M σ η) : Function.Surjective M := by
  intro y
  have hstep : ∀ (t : ℕ) (p : Fin t → EuclideanSpace ℝ (Fin m)),
      ∃ v : EuclideanSpace ℝ (Fin m), M (extendPrefix p v) t = y t :=
    fun t p ↦ (isVecStronglyIOMonotone_slice hM t p).surjective (y t)
  choose next hnext using hstep
  let pref := buildPrefix next
  let u : ℕ → EuclideanSpace ℝ (Fin m) := fun t ↦ next t (pref t)
  refine ⟨u, funext fun t ↦ ?_⟩
  have hagree : ∀ s ≤ t, u s = extendPrefix (pref t) (u t) s := by
    intro s hs
    rcases Nat.lt_or_eq_of_le hs with hlt | rfl
    · simp [extendPrefix, hlt, pref, u, buildPrefix_lt next t s hlt]
    · simp [extendPrefix]
  rw [hM.isCausal (extendPrefix (pref t) (u t)) u t hagree t le_rfl]
  exact hnext t (pref t)

/-- Every $(\sigma, \eta)$-strongly I/O monotone signal operator on $\ell^m$ is bijective. -/
theorem IsStronglyIOMonotone.bijective {m : ℕ}
    {M : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin m))}
    {σ η : ℝ} (hM : IsStronglyIOMonotone M σ η) : Function.Bijective M :=
  ⟨hM.injective, hM.surjective⟩

/-- Equivalence $\ell^m \simeq \ell^m$ induced by a $(\sigma, \eta)$-strongly I/O monotone
signal operator. -/
noncomputable def stronglyIOMonotoneEquiv {m : ℕ}
    (M : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin m)))
    {σ η : ℝ} (hM : IsStronglyIOMonotone M σ η) :
    (ℕ → EuclideanSpace ℝ (Fin m)) ≃ (ℕ → EuclideanSpace ℝ (Fin m)) :=
  Equiv.ofBijective M hM.bijective

/-- Forward evaluation of `PaperLib.Optimization.stronglyIOMonotoneEquiv`. -/
@[simp, grind =]
theorem stronglyIOMonotoneEquiv_apply {m : ℕ}
    (M : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin m)))
    {σ η : ℝ} (hM : IsStronglyIOMonotone M σ η) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    stronglyIOMonotoneEquiv M hM u = M u := by
  rfl

/-- Left inverse identity for `PaperLib.Optimization.stronglyIOMonotoneEquiv`. -/
theorem stronglyIOMonotoneEquiv_symm_apply_self {m : ℕ}
    (M : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin m)))
    {σ η : ℝ} (hM : IsStronglyIOMonotone M σ η) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    (stronglyIOMonotoneEquiv M hM).symm (M u) = u :=
  (stronglyIOMonotoneEquiv M hM).symm_apply_apply u

/-- Right inverse identity for `PaperLib.Optimization.stronglyIOMonotoneEquiv`. -/
theorem apply_stronglyIOMonotoneEquiv_symm {m : ℕ}
    (M : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin m)))
    {σ η : ℝ} (hM : IsStronglyIOMonotone M σ η) (y : ℕ → EuclideanSpace ℝ (Fin m)) :
    M ((stronglyIOMonotoneEquiv M hM).symm y) = y :=
  (stronglyIOMonotoneEquiv M hM).apply_symm_apply y

/-- The inverse of a $(\sigma, \eta)$-strongly I/O monotone signal operator is
$(\eta, \sigma)$-strongly I/O monotone. -/
theorem IsStronglyIOMonotone.symm {m : ℕ}
    {M : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin m))}
    {σ η : ℝ} (hM : IsStronglyIOMonotone M σ η) :
    IsStronglyIOMonotone (stronglyIOMonotoneEquiv M hM).symm η σ := by
  refine ⟨hM.2.1, hM.1, mul_comm η σ ▸ hM.2.2.1, fun y y' T ↦ ?_⟩
  let e := stronglyIOMonotoneEquiv M hM
  have hineq := hM.2.2.2 (e.symm y) (e.symm y') T
  have hy : M (e.symm y) = y := e.apply_symm_apply y
  have hy' : M (e.symm y') = y' := e.apply_symm_apply y'
  rw [hy, hy', truncInner_comm (y' - y) (e.symm y' - e.symm y) T] at hineq
  linarith

/-- The inverse of a $(\sigma, \eta)$-strongly I/O monotone signal operator is causal. -/
theorem isCausalOperator_stronglyIOMonotoneEquiv_symm {m : ℕ}
    {M : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin m))}
    {σ η : ℝ} (hM : IsStronglyIOMonotone M σ η) :
    IsCausalOperator (stronglyIOMonotoneEquiv M hM).symm :=
  hM.symm.isCausal

/-- The inverse of a $(\sigma, \eta)$-strongly I/O monotone signal operator is
$(\mathrm{ioLowerLip}\,\eta\,\sigma, \mathrm{ioUpperLip}\,\eta\,\sigma)$-truncated bi-Lipschitz.
-/
theorem isTruncBiLipschitz_stronglyIOMonotoneEquiv_symm {m : ℕ}
    {M : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin m))}
    {σ η : ℝ} (hM : IsStronglyIOMonotone M σ η) :
    IsTruncBiLipschitz (stronglyIOMonotoneEquiv M hM).symm
      (ioLowerLip η σ) (ioUpperLip η σ) :=
  hM.symm.isTruncBiLipschitz

/-- Positive vector witness: scalar multiplication $u \mapsto c \cdot u$ ($c > 0$) on $\mathbb{R}^m$
is $(\sigma, \eta)$-strongly I/O monotone whenever $\sigma + \eta c^2 \le 2 c$. -/
theorem isVecStronglyIOMonotone_smul {m : ℕ} {c σ η : ℝ}
    (hc : 0 < c) (hσ : 0 < σ) (hη : 0 < η) (hle : σ + η * c ^ 2 ≤ 2 * c) :
    IsVecStronglyIOMonotone (fun u : EuclideanSpace ℝ (Fin m) ↦ c • u) σ η := by
  have hση : σ * η ≤ 1 := by nlinarith [sq_nonneg (1 - η * c)]
  refine ⟨hσ, hη, hση, fun u u' ↦ ?_⟩
  have hsub : c • u' - c • u = c • (u' - u) := (smul_sub c u' u).symm
  rw [hsub, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_eq_abs, abs_of_pos hc, mul_pow]
  have hmul : (σ + η * c ^ 2) * ‖u' - u‖ ^ 2 ≤ (2 * c) * ‖u' - u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  linarith

/-- Positive witness: scalar multiplication $u \mapsto c \cdot u$ ($c > 0$) is
$(\sigma, \eta)$-strongly I/O monotone whenever $\sigma + \eta c^2 \le 2 c$. -/
theorem isStronglyIOMonotone_smul {m : ℕ} {c σ η : ℝ}
    (hc : 0 < c) (hσ : 0 < σ) (hη : 0 < η) (hle : σ + η * c ^ 2 ≤ 2 * c) :
    IsStronglyIOMonotone (fun u : ℕ → EuclideanSpace ℝ (Fin m) ↦ c • u) σ η := by
  have hση : σ * η ≤ 1 := by nlinarith [sq_nonneg (1 - η * c)]
  refine ⟨hσ, hη, hση, fun u u' T ↦ ?_⟩
  have hsub : c • u' - c • u = c • (u' - u) := (smul_sub c u' u).symm
  rw [hsub, truncInner_smul_left, truncInner_self_eq_sq_truncNorm, truncNorm_smul,
    abs_of_pos hc, mul_pow]
  have hmul : (σ + η * c ^ 2) * truncNorm (u' - u) T ^ 2 ≤
      (2 * c) * truncNorm (u' - u) T ^ 2 :=
    mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  linarith

/-- Sharpness witness: for any $m > 0$ and $\sigma, \eta > 0$ with $\sigma \eta > 1$, every
operator $M$ on $\ell^m$ violates the $(\sigma, \eta)$-strong I/O monotonicity inequality at some
pair of signals and horizon $T = 0$. -/
theorem not_ioMonotoneQuad_of_one_lt_mul {m : ℕ} (hm : 0 < m)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (h : 1 < σ * η)
    (M : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin m))) :
    ∃ u u' : ℕ → EuclideanSpace ℝ (Fin m), ∃ T : ℕ,
      2 * truncInner (M u' - M u) (u' - u) T <
        σ * truncNorm (u' - u) T ^ 2 + η * truncNorm (M u' - M u) T ^ 2 := by
  obtain ⟨v₀, hv₀⟩ := exists_ne_zero_euclideanSpace hm
  refine ⟨0, fun _ ↦ v₀, 0, ?_⟩
  by_contra! hge
  have hcs : truncInner (M (fun _ ↦ v₀) - M 0) ((fun _ ↦ v₀) - 0) 0 ≤
      truncNorm (M (fun _ ↦ v₀) - M 0) 0 * truncNorm ((fun _ ↦ v₀) - 0) 0 :=
    (le_abs_self _).trans (abs_truncInner_le_truncNorm_mul _ _ 0)
  set a := truncNorm ((fun _ : ℕ ↦ v₀) - (0 : ℕ → EuclideanSpace ℝ (Fin m))) 0
  set b := truncNorm (M (fun _ ↦ v₀) - M 0) 0
  have ha_pos : 0 < a := truncNorm_const_sub_zero_pos hv₀
  have hquad : (σ * η - 1) * a ^ 2 + (a - η * b) ^ 2 ≤ 0 := by
    have h1 : η * (σ * a ^ 2 + η * b ^ 2) ≤ η * (2 * (b * a)) :=
      mul_le_mul_of_nonneg_left (hge.trans (by linarith)) hη.le
    linear_combination h1
  have hση : 0 < σ * η := mul_pos hσ hη
  have hdiv : 1 / (σ * η) < 1 := (div_lt_one hση).mpr h
  have hpos1 : 0 < (σ * η - 1) * a ^ 2 := by
    have hmul : 0 < (σ * η) * (1 - 1 / (σ * η)) * a ^ 2 :=
      mul_pos (mul_pos hση (sub_pos.mpr hdiv)) (sq_pos_of_pos ha_pos)
    have heq : (σ * η) * (1 - 1 / (σ * η)) * a ^ 2 = (σ * η - 1) * a ^ 2 := by
      field_simp [hση.ne']
    rwa [heq] at hmul
  linarith [sq_nonneg (a - η * b)]

/-- When $m > 0$, $\sigma > 0$, $\eta > 0$, and $\sigma \eta > 1$, no operator on $\ell^m$ is
$(\sigma, \eta)$-strongly I/O monotone. -/
theorem not_isStronglyIOMonotone_of_one_lt_mul {m : ℕ} (hm : 0 < m)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (h : 1 < σ * η)
    (M : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin m))) :
    ¬ IsStronglyIOMonotone M σ η := by
  intro hM
  obtain ⟨u, u', T, hlt⟩ := not_ioMonotoneQuad_of_one_lt_mul hm hσ hη h M
  exact not_le_of_gt hlt (hM.2.2.2 u u' T)

/-- Sharpness witness: when $m > 0$, $\sigma > 0$, $\eta > 0$, and $\sigma \eta > 1$, there exists
an operator on $\ell^m$ that is not $(\sigma, \eta)$-strongly I/O monotone. -/
theorem exists_not_isStronglyIOMonotone_of_one_lt_mul {m : ℕ} (hm : 0 < m)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (h : 1 < σ * η) :
    ∃ M : (ℕ → EuclideanSpace ℝ (Fin m)) → (ℕ → EuclideanSpace ℝ (Fin m)),
      ¬ IsStronglyIOMonotone M σ η :=
  ⟨id, not_isStronglyIOMonotone_of_one_lt_mul hm hσ hη h id⟩

end StronglyIOMonotone

end PaperLib.Optimization
