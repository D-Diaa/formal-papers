module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Simple Bivector Norm, Planar Wedge Calculus, Swept Areal Velocity, and Equants

This module develops reusable real inner-product geometry and integral-variance infrastructure for
swept areal velocity, orthogonal dimension augmentation, and areal-uniformity equants in
`Dynamics`:

1. **Simple bivector norm and 2D planar wedge**: Lagrange's simple-bivector squared norm
   $\|u \wedge v\|^2 = \|u\|^2 \|v\|^2 - \langle u, v \rangle^2$ and norm $\|u \wedge v\|$ on real
   inner-product spaces, orthogonal $L^2$-product augmentation on `WithLp 2 (E × F)`, the signed
   planar wedge $u \wedge v = u_1 v_2 - u_2 v_1$ on $\mathbb{R} \times \mathbb{R}$, and planar
   Leibniz differentiation and central-force vanishing rules.
2. **Swept areal velocity, mean, variance, and normalized variance**: pointwise swept areal
   velocity $A(t) = \frac{1}{2} \|(x^* - x(t)) \wedge v(t)\|$, time-averaged mean $\bar{A}_T$,
   variance $\mathrm{Var}_T(A)$, normalized areal variance $V_T(x^*) = \mathrm{Var}_T(A) /
   \bar{A}_T^2$, orthogonal augmentation identities, and strict positivity of variance for
   non-constant continuous swept areal velocity.
3. **Areal-uniformity equants and optimal non-uniformity**: global minimizers `IsEquantOn`,
   zero-variance positive-mean optimal equants `IsOptimalEquant`, optimal non-uniformity
   $\inf_{x^* \in S} V_T(x^*)$, compact and finite-set existence, subsingleton uniqueness, and
   nontrivial unit-circle witnesses on `WithLp 2 (ℝ × ℝ)`.

## Main declarations

* `Dynamics.bivectorNormSq`, `Dynamics.bivectorNorm`, `Dynamics.bivectorNormSq_nonneg`,
  `Dynamics.bivectorNormSq_prodL2_zero_right`, `Dynamics.bivectorNormSq_sub_prodL2_zero_right`.
* `Dynamics.planarWedge`, `Dynamics.sq_planarWedge`,
  `Dynamics.bivectorNormSq_toLp_prod_eq_sq_planarWedge`,
  `Dynamics.bivectorNorm_toLp_prod_eq_abs_planarWedge`, `HasDerivAt.planarWedge`,
  `HasDerivAt.planarWedge_sub_left`, `Dynamics.planarWedge_sub_accel_eq_zero_of_const`,
  `Dynamics.planarWedge_sub_eq_zero_of_smul`, `Dynamics.planarWedge_sub_const_of_accel_eq_zero`.
* `Dynamics.sweptArealVelocity`, `Dynamics.meanArealVelocity`, `Dynamics.arealVelocityVariance`,
  `Dynamics.normalizedArealVariance`,
  `Dynamics.four_mul_sq_sweptArealVelocity_prodL2_zero_right`,
  `Dynamics.sweptArealVelocity_toLp_eq_half_abs_planarWedge`,
  `Dynamics.arealVelocityVariance_pos_of_continuousOn_of_ne`,
  `Dynamics.normalizedArealVariance_pos_of_continuousOn_of_ne`.
* `Dynamics.IsEquantOn`, `Dynamics.IsOptimalEquant`, `Dynamics.optimalEquantNonUniformity`,
  `Dynamics.IsEquantOn.normalizedArealVariance_eq`, `Dynamics.IsOptimalEquant.isEquantOn`,
  `Dynamics.isOptimalEquant_of_sweptArealVelocity_eq_const`,
  `Dynamics.exists_isEquantOn_of_isCompact`, `Dynamics.exists_isEquantOn_coe_finset`,
  `Dynamics.unique_isEquantOn_of_subsingleton`, `Dynamics.existsUnique_isEquantOn_of_isCompact`.
* `Dynamics.isOptimalEquant_unitCircle_zero`, `Dynamics.isEquantOn_unitCircle_zero`,
  `Dynamics.normalizedArealVariance_unitCircle_one_zero`,
  `Dynamics.not_isOptimalEquant_unitCircle_one_zero`,
  `Dynamics.not_isEquantOn_unitCircle_one_zero`, `Dynamics.exists_isOptimalEquant_witness`,
  `Dynamics.exists_not_isOptimalEquant_witness`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Dynamics

/-! ### Simple bivector norm and orthogonal augmentation -/

section BivectorNorm

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Squared simple-bivector norm $\|u \wedge v\|^2 = \|u\|^2 \|v\|^2 - \langle u, v \rangle^2$
on a real inner-product space. -/
noncomputable def bivectorNormSq (u v : E) : ℝ :=
  ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2

/-- Simple-bivector norm $\|u \wedge v\| = \sqrt{\|u\|^2 \|v\|^2 - \langle u, v \rangle^2}$ on a
real inner-product space. -/
noncomputable def bivectorNorm (u v : E) : ℝ :=
  Real.sqrt (bivectorNormSq u v)

/-- Definitional unfolding of `Dynamics.bivectorNormSq`. -/
lemma bivectorNormSq_def (u v : E) :
    bivectorNormSq u v = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := rfl

/-- Definitional unfolding of `Dynamics.bivectorNorm`. -/
lemma bivectorNorm_def (u v : E) :
    bivectorNorm u v = Real.sqrt (bivectorNormSq u v) := rfl

/-- The squared simple-bivector norm is nonnegative by the Cauchy–Schwarz inequality. -/
theorem bivectorNormSq_nonneg (u v : E) : 0 ≤ bivectorNormSq u v := by
  rw [bivectorNormSq_def, sub_nonneg]
  have hcs : |⟪u, v⟫| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
  have hsq : |⟪u, v⟫| ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hcs 2
  simpa only [sq_abs, mul_pow] using hsq

/-- The simple-bivector norm is nonnegative. -/
theorem bivectorNorm_nonneg (u v : E) : 0 ≤ bivectorNorm u v :=
  Real.sqrt_nonneg _

/-- Squaring `Dynamics.bivectorNorm` recovers `Dynamics.bivectorNormSq`. -/
@[simp]
theorem sq_bivectorNorm (u v : E) : bivectorNorm u v ^ 2 = bivectorNormSq u v :=
  Real.sq_sqrt (bivectorNormSq_nonneg u v)

/-- Symmetry of the squared simple-bivector norm. -/
theorem bivectorNormSq_comm (u v : E) : bivectorNormSq u v = bivectorNormSq v u := by
  rw [bivectorNormSq_def, bivectorNormSq_def, mul_comm, real_inner_comm]

/-- Symmetry of the simple-bivector norm. -/
theorem bivectorNorm_comm (u v : E) : bivectorNorm u v = bivectorNorm v u := by
  rw [bivectorNorm_def, bivectorNorm_def, bivectorNormSq_comm]

@[simp]
theorem bivectorNormSq_self (u : E) : bivectorNormSq u u = 0 := by
  rw [bivectorNormSq_def, real_inner_self_eq_norm_sq]
  ring

@[simp]
theorem bivectorNorm_self (u : E) : bivectorNorm u u = 0 := by
  rw [bivectorNorm_def, bivectorNormSq_self, Real.sqrt_zero]

@[simp]
theorem bivectorNormSq_zero_left (v : E) : bivectorNormSq 0 v = 0 := by
  simp [bivectorNormSq_def]

@[simp]
theorem bivectorNormSq_zero_right (u : E) : bivectorNormSq u 0 = 0 := by
  simp [bivectorNormSq_def]

@[simp]
theorem bivectorNorm_zero_left (v : E) : bivectorNorm 0 v = 0 := by
  simp [bivectorNorm_def]

@[simp]
theorem bivectorNorm_zero_right (u : E) : bivectorNorm u 0 = 0 := by
  simp [bivectorNorm_def]

@[simp]
theorem bivectorNormSq_neg_left (u v : E) : bivectorNormSq (-u) v = bivectorNormSq u v := by
  simp [bivectorNormSq_def]

@[simp]
theorem bivectorNormSq_neg_right (u v : E) : bivectorNormSq u (-v) = bivectorNormSq u v := by
  simp [bivectorNormSq_def]

@[simp]
theorem bivectorNorm_neg_left (u v : E) : bivectorNorm (-u) v = bivectorNorm u v := by
  simp [bivectorNorm_def]

@[simp]
theorem bivectorNorm_neg_right (u v : E) : bivectorNorm u (-v) = bivectorNorm u v := by
  simp [bivectorNorm_def]

@[simp]
theorem bivectorNormSq_smul_left (c : ℝ) (u v : E) :
    bivectorNormSq (c • u) v = c ^ 2 * bivectorNormSq u v := by
  rw [bivectorNormSq_def, bivectorNormSq_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, mul_pow]
  ring

@[simp]
theorem bivectorNormSq_smul_right (c : ℝ) (u v : E) :
    bivectorNormSq u (c • v) = c ^ 2 * bivectorNormSq u v := by
  rw [bivectorNormSq_comm, bivectorNormSq_smul_left, bivectorNormSq_comm]

@[simp]
theorem bivectorNorm_smul_left (c : ℝ) (u v : E) :
    bivectorNorm (c • u) v = |c| * bivectorNorm u v := by
  rw [bivectorNorm_def, bivectorNorm_def, bivectorNormSq_smul_left, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs]

@[simp]
theorem bivectorNorm_smul_right (c : ℝ) (u v : E) :
    bivectorNorm u (c • v) = |c| * bivectorNorm u v := by
  rw [bivectorNorm_comm, bivectorNorm_smul_left, bivectorNorm_comm]

end BivectorNorm

section OrthogonalAugmentation

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Orthogonal dimension augmentation for `Dynamics.bivectorNormSq`: lifting $(u, w)$ against a
base-space vector $(v, 0)$ in `WithLp 2 (E × F)` adds $\|w\|^2 \|v\|^2$. -/
theorem bivectorNormSq_prodL2_zero_right (u v : E) (w : F) :
    bivectorNormSq (WithLp.toLp 2 (u, w)) (WithLp.toLp 2 (v, (0 : F))) =
      bivectorNormSq u v + ‖w‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [bivectorNormSq_def, bivectorNormSq_def, WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_inner_apply]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, inner_zero_right]
  ring

/-- Orthogonal augmentation for displaced vectors $(a, b) - (x, 0)$ and $(v, 0)$ in
`WithLp 2 (E × F)`. -/
theorem bivectorNormSq_sub_prodL2_zero_right (a x v : E) (b : F) :
    bivectorNormSq (WithLp.toLp 2 (a, b) - WithLp.toLp 2 (x, (0 : F)))
        (WithLp.toLp 2 (v, (0 : F))) =
      bivectorNormSq (a - x) v + ‖b‖ ^ 2 * ‖v‖ ^ 2 := by
  have hsub : WithLp.toLp 2 (a, b) - WithLp.toLp 2 (x, (0 : F)) = WithLp.toLp 2 (a - x, b) := by
    rw [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_zero]
  rw [hsub, bivectorNormSq_prodL2_zero_right]

end OrthogonalAugmentation

/-! ### Two-dimensional planar wedge and Leibniz calculus -/

section PlanarWedge

/-- Signed 2D planar wedge (determinant) $u \wedge v = u_1 v_2 - u_2 v_1$ on
$\mathbb{R} \times \mathbb{R}$. -/
def planarWedge (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.2 - u.2 * v.1

/-- Definitional unfolding of `Dynamics.planarWedge`. -/
lemma planarWedge_def (u v : ℝ × ℝ) :
    planarWedge u v = u.1 * v.2 - u.2 * v.1 := rfl

@[simp]
theorem planarWedge_self (u : ℝ × ℝ) : planarWedge u u = 0 := by
  rw [planarWedge_def]
  ring

@[simp]
theorem planarWedge_zero_left (v : ℝ × ℝ) : planarWedge 0 v = 0 := by
  simp [planarWedge_def]

@[simp]
theorem planarWedge_zero_right (u : ℝ × ℝ) : planarWedge u 0 = 0 := by
  simp [planarWedge_def]

/-- Antisymmetry of `Dynamics.planarWedge`. -/
theorem planarWedge_anticomm (u v : ℝ × ℝ) : planarWedge u v = -planarWedge v u := by
  rw [planarWedge_def, planarWedge_def]
  ring

@[simp]
theorem planarWedge_neg_left (u v : ℝ × ℝ) : planarWedge (-u) v = -planarWedge u v := by
  simp only [planarWedge_def, Prod.fst_neg, Prod.snd_neg]
  ring

@[simp]
theorem planarWedge_neg_right (u v : ℝ × ℝ) : planarWedge u (-v) = -planarWedge u v := by
  simp only [planarWedge_def, Prod.fst_neg, Prod.snd_neg]
  ring

@[simp]
theorem planarWedge_add_left (u₁ u₂ v : ℝ × ℝ) :
    planarWedge (u₁ + u₂) v = planarWedge u₁ v + planarWedge u₂ v := by
  simp only [planarWedge_def, Prod.fst_add, Prod.snd_add]
  ring

@[simp]
theorem planarWedge_add_right (u v₁ v₂ : ℝ × ℝ) :
    planarWedge u (v₁ + v₂) = planarWedge u v₁ + planarWedge u v₂ := by
  simp only [planarWedge_def, Prod.fst_add, Prod.snd_add]
  ring

@[simp]
theorem planarWedge_sub_left (u₁ u₂ v : ℝ × ℝ) :
    planarWedge (u₁ - u₂) v = planarWedge u₁ v - planarWedge u₂ v := by
  simp only [planarWedge_def, Prod.fst_sub, Prod.snd_sub]
  ring

@[simp]
theorem planarWedge_sub_right (u v₁ v₂ : ℝ × ℝ) :
    planarWedge u (v₁ - v₂) = planarWedge u v₁ - planarWedge u v₂ := by
  simp only [planarWedge_def, Prod.fst_sub, Prod.snd_sub]
  ring

@[simp]
theorem planarWedge_smul_left (c : ℝ) (u v : ℝ × ℝ) :
    planarWedge (c • u) v = c * planarWedge u v := by
  simp only [planarWedge_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

@[simp]
theorem planarWedge_smul_right (c : ℝ) (u v : ℝ × ℝ) :
    planarWedge u (c • v) = c * planarWedge u v := by
  simp only [planarWedge_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Two-dimensional Lagrange identity relating the squared planar wedge to Euclidean norms and dot
product. -/
theorem sq_planarWedge (u v : ℝ × ℝ) :
    planarWedge u v ^ 2 = (u.1 ^ 2 + u.2 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) - (u.1 * v.1 + u.2 * v.2) ^ 2 :=
  by rw [planarWedge_def]; ring

/-- On `WithLp 2 (ℝ × ℝ)`, `Dynamics.bivectorNormSq` agrees with the square of
`Dynamics.planarWedge`. -/
theorem bivectorNormSq_toLp_prod_eq_sq_planarWedge (u v : ℝ × ℝ) :
    bivectorNormSq (WithLp.toLp 2 u) (WithLp.toLp 2 v) = planarWedge u v ^ 2 := by
  rw [bivectorNormSq_def, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_inner_apply, sq_planarWedge]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, RCLike.inner_apply,
    conj_trivial]
  ring

/-- On `WithLp 2 (ℝ × ℝ)`, `Dynamics.bivectorNorm` agrees with the absolute value of
`Dynamics.planarWedge`. -/
theorem bivectorNorm_toLp_prod_eq_abs_planarWedge (u v : ℝ × ℝ) :
    bivectorNorm (WithLp.toLp 2 u) (WithLp.toLp 2 v) = |planarWedge u v| := by
  rw [bivectorNorm_def, bivectorNormSq_toLp_prod_eq_sq_planarWedge, Real.sqrt_sq_eq_abs]

/-- Leibniz rule for differentiating `Dynamics.planarWedge` along two differentiable planar
curves. -/
theorem _root_.HasDerivAt.planarWedge {f g : ℝ → ℝ × ℝ} {f' g' : ℝ × ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ planarWedge (f s) (g s))
      (planarWedge f' (g t) + planarWedge (f t) g') t := by
  have hf1 : HasDerivAt (fun s ↦ (f s).1) f'.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hf
  have hf2 : HasDerivAt (fun s ↦ (f s).2) f'.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hf
  have hg1 : HasDerivAt (fun s ↦ (g s).1) g'.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hg
  have hg2 : HasDerivAt (fun s ↦ (g s).2) g'.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hg
  refine ((hf1.mul hg2).sub (hf2.mul hg1)).congr_deriv ?_
  rw [planarWedge_def, planarWedge_def]
  ring

/-- Kinematic Leibniz identity: for a planar curve $x$ with velocity $v(t)$ and acceleration $a$ at
$t$, the derivative of $(x^* - x(s)) \wedge v(s)$ at $t$ is $(x^* - x(t)) \wedge a$. -/
theorem _root_.HasDerivAt.planarWedge_sub_left {x v : ℝ → ℝ × ℝ} {a : ℝ × ℝ} {t : ℝ}
    (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v a t) (xStar : ℝ × ℝ) :
    HasDerivAt (fun s ↦ planarWedge (xStar - x s) (v s))
      (planarWedge (xStar - x t) a) t := by
  have hsub : HasDerivAt (fun s ↦ xStar - x s) (-(v t)) t := hx.const_sub xStar
  simpa only [planarWedge_neg_left, planarWedge_self, neg_zero, zero_add] using
    hsub.planarWedge hv

/-- If $(x^* - x(s)) \wedge v(s)$ is locally constant near $t$, then $(x^* - x(t)) \wedge a = 0$. -/
theorem planarWedge_sub_accel_eq_zero_of_eventually_const {x v : ℝ → ℝ × ℝ} {a xStar : ℝ × ℝ}
    {t c : ℝ} (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v a t)
    (hconst : ∀ᶠ s in nhds t, planarWedge (xStar - x s) (v s) = c) :
    planarWedge (xStar - x t) a = 0 := by
  have h0 : HasDerivAt (fun s ↦ planarWedge (xStar - x s) (v s)) 0 t :=
    (hasDerivAt_const t c).congr_of_eventuallyEq hconst
  exact (hx.planarWedge_sub_left hv xStar).unique h0

/-- If $(x^* - x(s)) \wedge v(s)$ is globally constant, then $(x^* - x(t)) \wedge a = 0$. -/
theorem planarWedge_sub_accel_eq_zero_of_const {x v : ℝ → ℝ × ℝ} {a xStar : ℝ × ℝ} {t c : ℝ}
    (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v a t)
    (hconst : ∀ s, planarWedge (xStar - x s) (v s) = c) :
    planarWedge (xStar - x t) a = 0 :=
  planarWedge_sub_accel_eq_zero_of_eventually_const hx hv (Filter.Eventually.of_forall hconst)

/-- Collinearity vanishing: if $w = c \cdot u$, then $u \wedge w = 0$. -/
theorem planarWedge_eq_zero_of_smul {u w : ℝ × ℝ} {c : ℝ} (h : w = c • u) :
    planarWedge u w = 0 := by
  rw [h, planarWedge_smul_right, planarWedge_self, mul_zero]

/-- Central-force vanishing: if $w = c \cdot (x - x^*)$, then $(x^* - x) \wedge w = 0$. -/
theorem planarWedge_sub_eq_zero_of_smul {xStar x w : ℝ × ℝ} {c : ℝ} (h : w = c • (x - xStar)) :
    planarWedge (xStar - x) w = 0 := by
  rw [h, planarWedge_smul_right, ← neg_sub xStar x, planarWedge_neg_right, planarWedge_self,
    neg_zero, mul_zero]

/-- Conservation of planar areal angular momentum under central acceleration: if
$(x^* - x(t)) \wedge a(t) = 0$ for all $t$, then $(x^* - x(t)) \wedge v(t)$ is constant. -/
theorem planarWedge_sub_const_of_accel_eq_zero {x v a : ℝ → ℝ × ℝ} {xStar : ℝ × ℝ}
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (a t) t)
    (hcentral : ∀ t, planarWedge (xStar - x t) (a t) = 0) (t : ℝ) :
    planarWedge (xStar - x t) (v t) = planarWedge (xStar - x 0) (v 0) := by
  have hderiv : ∀ s, deriv (fun u ↦ planarWedge (xStar - x u) (v u)) s = 0 := fun s ↦ by
    rw [((hx s).planarWedge_sub_left (hv s) xStar).deriv, hcentral s]
  exact is_const_of_deriv_eq_zero
    (fun s ↦ ((hx s).planarWedge_sub_left (hv s) xStar).differentiableAt) hderiv t 0

end PlanarWedge

/-! ### Swept areal velocity, mean, variance, and normalized variance -/

section SweptArealVelocity

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise swept areal velocity $A(t) = \frac{1}{2} \|(x^* - x(t)) \wedge v(t)\|$ of a curve
$(x, v)$ relative to reference point $x^*$. -/
noncomputable def sweptArealVelocity (x v : ℝ → E) (xStar : E) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * bivectorNorm (xStar - x t) (v t)

/-- Time-averaged mean swept areal velocity
$\bar{A}_T(x^*) = T^{-1} \int_0^T A_{x^*}(t)\,dt$. -/
noncomputable def meanArealVelocity (T : ℝ) (x v : ℝ → E) (xStar : E) : ℝ :=
  T⁻¹ * ∫ t in (0 : ℝ)..T, sweptArealVelocity x v xStar t

/-- Time-averaged variance of swept areal velocity
$\mathrm{Var}_T(A_{x^*}) = T^{-1} \int_0^T (A_{x^*}(t) - \bar{A}_T(x^*))^2\,dt$. -/
noncomputable def arealVelocityVariance (T : ℝ) (x v : ℝ → E) (xStar : E) : ℝ :=
  T⁻¹ * ∫ t in (0 : ℝ)..T, (sweptArealVelocity x v xStar t - meanArealVelocity T x v xStar) ^ 2

/-- Normalized areal variance (squared coefficient of variation)
$V_T(x^*) = \mathrm{Var}_T(A_{x^*}) / \bar{A}_T(x^*)^2$. -/
noncomputable def normalizedArealVariance (T : ℝ) (x v : ℝ → E) (xStar : E) : ℝ :=
  arealVelocityVariance T x v xStar / meanArealVelocity T x v xStar ^ 2

/-- Definitional unfolding of `Dynamics.sweptArealVelocity`. -/
lemma sweptArealVelocity_def (x v : ℝ → E) (xStar : E) (t : ℝ) :
    sweptArealVelocity x v xStar t = (1 / 2 : ℝ) * bivectorNorm (xStar - x t) (v t) := rfl

/-- Definitional unfolding of `Dynamics.meanArealVelocity`. -/
lemma meanArealVelocity_def (T : ℝ) (x v : ℝ → E) (xStar : E) :
    meanArealVelocity T x v xStar = T⁻¹ * ∫ t in (0 : ℝ)..T, sweptArealVelocity x v xStar t := rfl

/-- Definitional unfolding of `Dynamics.arealVelocityVariance`. -/
lemma arealVelocityVariance_def (T : ℝ) (x v : ℝ → E) (xStar : E) :
    arealVelocityVariance T x v xStar =
      T⁻¹ * ∫ t in (0 : ℝ)..T,
        (sweptArealVelocity x v xStar t - meanArealVelocity T x v xStar) ^ 2 := rfl

/-- Definitional unfolding of `Dynamics.normalizedArealVariance`. -/
lemma normalizedArealVariance_def (T : ℝ) (x v : ℝ → E) (xStar : E) :
    normalizedArealVariance T x v xStar =
      arealVelocityVariance T x v xStar / meanArealVelocity T x v xStar ^ 2 := rfl

/-- Pointwise swept areal velocity is nonnegative. -/
theorem sweptArealVelocity_nonneg (x v : ℝ → E) (xStar : E) (t : ℝ) :
    0 ≤ sweptArealVelocity x v xStar t :=
  mul_nonneg (by norm_num) (bivectorNorm_nonneg _ _)

/-- Algebraic identity $4 A_{x^*}(t)^2 = \|(x^* - x(t)) \wedge v(t)\|^2$. -/
theorem four_mul_sq_sweptArealVelocity (x v : ℝ → E) (xStar : E) (t : ℝ) :
    4 * sweptArealVelocity x v xStar t ^ 2 = bivectorNormSq (xStar - x t) (v t) := by
  rw [sweptArealVelocity_def, mul_pow, sq_bivectorNorm]
  ring

/-- Mean swept areal velocity over $[0, T]$ ($T \ge 0$) is nonnegative. -/
theorem meanArealVelocity_nonneg {T : ℝ} (hT : 0 ≤ T) (x v : ℝ → E) (xStar : E) :
    0 ≤ meanArealVelocity T x v xStar :=
  mul_nonneg (inv_nonneg.mpr hT)
    (intervalIntegral.integral_nonneg hT fun t _ ↦ sweptArealVelocity_nonneg x v xStar t)

/-- Variance of swept areal velocity over $[0, T]$ ($T \ge 0$) is nonnegative. -/
theorem arealVelocityVariance_nonneg {T : ℝ} (hT : 0 ≤ T) (x v : ℝ → E) (xStar : E) :
    0 ≤ arealVelocityVariance T x v xStar :=
  mul_nonneg (inv_nonneg.mpr hT) (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)

/-- Normalized areal variance over $[0, T]$ ($T \ge 0$) is nonnegative. -/
theorem normalizedArealVariance_nonneg {T : ℝ} (hT : 0 ≤ T) (x v : ℝ → E) (xStar : E) :
    0 ≤ normalizedArealVariance T x v xStar :=
  div_nonneg (arealVelocityVariance_nonneg hT x v xStar) (sq_nonneg _)

/-- If swept areal velocity equals $c$ on $[0, T]$ ($T > 0$), then its mean over $[0, T]$ is $c$. -/
theorem meanArealVelocity_of_eq_const {T c : ℝ} (hT : 0 < T) {x v : ℝ → E} {xStar : E}
    (hconst : ∀ t ∈ Set.Icc 0 T, sweptArealVelocity x v xStar t = c) :
    meanArealVelocity T x v xStar = c := by
  rw [meanArealVelocity_def]
  have hint : (∫ t in (0 : ℝ)..T, sweptArealVelocity x v xStar t) = ∫ _ in (0 : ℝ)..T, c := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT.le] at ht
    exact hconst t ht
  rw [hint, intervalIntegral.integral_const, sub_zero, smul_eq_mul, inv_mul_cancel_left₀ hT.ne']

/-- If swept areal velocity is constant on $[0, T]$ ($T > 0$), then its variance vanishes. -/
theorem arealVelocityVariance_eq_zero_of_eq_const {T c : ℝ} (hT : 0 < T) {x v : ℝ → E} {xStar : E}
    (hconst : ∀ t ∈ Set.Icc 0 T, sweptArealVelocity x v xStar t = c) :
    arealVelocityVariance T x v xStar = 0 := by
  rw [arealVelocityVariance_def, meanArealVelocity_of_eq_const hT hconst]
  have hint : (∫ t in (0 : ℝ)..T, (sweptArealVelocity x v xStar t - c) ^ 2) =
      ∫ _ in (0 : ℝ)..T, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT.le] at ht
    rw [hconst t ht, sub_self, zero_pow two_ne_zero]
  rw [hint, intervalIntegral.integral_zero, mul_zero]

/-- If swept areal velocity is constant on $[0, T]$ ($T > 0$), then its normalized variance
vanishes. -/
theorem normalizedArealVariance_eq_zero_of_eq_const {T c : ℝ} (hT : 0 < T) {x v : ℝ → E}
    {xStar : E} (hconst : ∀ t ∈ Set.Icc 0 T, sweptArealVelocity x v xStar t = c) :
    normalizedArealVariance T x v xStar = 0 := by
  rw [normalizedArealVariance_def, arealVelocityVariance_eq_zero_of_eq_const hT hconst, zero_div]

/-- Strict positivity of areal velocity variance for any non-constant continuous swept areal
velocity on $[0, T]$ ($T > 0$). -/
theorem arealVelocityVariance_pos_of_continuousOn_of_ne {T : ℝ} (hT : 0 < T) {x v : ℝ → E}
    {xStar : E} (hcont : ContinuousOn (sweptArealVelocity x v xStar) (Set.Icc 0 T))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T)
    (hne : sweptArealVelocity x v xStar t₁ ≠ sweptArealVelocity x v xStar t₂) :
    0 < arealVelocityVariance T x v xStar := by
  rw [arealVelocityVariance_def]
  refine mul_pos (inv_pos.mpr hT) ?_
  have hfc : ContinuousOn
      (fun t ↦ (sweptArealVelocity x v xStar t - meanArealVelocity T x v xStar) ^ 2)
      (Set.Icc 0 T) :=
    (hcont.sub continuousOn_const).pow 2
  have hex : ∃ c ∈ Set.Icc 0 T,
      0 < (sweptArealVelocity x v xStar c - meanArealVelocity T x v xStar) ^ 2 := by
    by_cases h1 : sweptArealVelocity x v xStar t₁ = meanArealVelocity T x v xStar
    · refine ⟨t₂, ht₂, sq_pos_of_ne_zero (sub_ne_zero.mpr ?_)⟩
      intro h2
      exact hne (h1.trans h2.symm)
    · exact ⟨t₁, ht₁, sq_pos_of_ne_zero (sub_ne_zero.mpr h1)⟩
  exact intervalIntegral.integral_pos hT hfc (fun _ _ ↦ sq_nonneg _) hex

/-- Strict positivity of normalized areal variance for any non-constant continuous swept areal
velocity on $[0, T]$ ($T > 0$) with positive mean. -/
theorem normalizedArealVariance_pos_of_continuousOn_of_ne {T : ℝ} (hT : 0 < T) {x v : ℝ → E}
    {xStar : E} (hcont : ContinuousOn (sweptArealVelocity x v xStar) (Set.Icc 0 T))
    (hmean : 0 < meanArealVelocity T x v xStar) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T)
    (ht₂ : t₂ ∈ Set.Icc 0 T)
    (hne : sweptArealVelocity x v xStar t₁ ≠ sweptArealVelocity x v xStar t₂) :
    0 < normalizedArealVariance T x v xStar :=
  div_pos (arealVelocityVariance_pos_of_continuousOn_of_ne hT hcont ht₁ ht₂ hne)
    (sq_pos_of_pos hmean)

end SweptArealVelocity

section SweptArealVelocityAugmentation

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Orthogonal dimension augmentation for swept areal velocity: embedding a curve $(x, v)$ in
$E \times \{0\} \subset \mathrm{WithLp}\;2\;(E \times F)$ relative to $(a, b)$ satisfies
$4 A_{(a, b)}(t)^2 = 4 A_a(t)^2 + \|b\|^2 \|v(t)\|^2$. -/
theorem four_mul_sq_sweptArealVelocity_prodL2_zero_right (x v : ℝ → E) (a : E) (b : F) (t : ℝ) :
    4 * sweptArealVelocity (fun s ↦ WithLp.toLp 2 (x s, (0 : F)))
        (fun s ↦ WithLp.toLp 2 (v s, (0 : F))) (WithLp.toLp 2 (a, b)) t ^ 2 =
      4 * sweptArealVelocity x v a t ^ 2 + ‖b‖ ^ 2 * ‖v t‖ ^ 2 := by
  rw [four_mul_sq_sweptArealVelocity, four_mul_sq_sweptArealVelocity,
    bivectorNormSq_sub_prodL2_zero_right]

/-- In the Euclidean plane `WithLp 2 (ℝ × ℝ)`, swept areal velocity equals
$\frac{1}{2} |(x^* - x(t)) \wedge v(t)|$. -/
theorem sweptArealVelocity_toLp_eq_half_abs_planarWedge (x v : ℝ → ℝ × ℝ) (xStar : ℝ × ℝ)
    (t : ℝ) :
    sweptArealVelocity (fun s ↦ WithLp.toLp 2 (x s)) (fun s ↦ WithLp.toLp 2 (v s))
        (WithLp.toLp 2 xStar) t =
      (1 / 2 : ℝ) * |planarWedge (xStar - x t) (v t)| := by
  rw [sweptArealVelocity_def, ← WithLp.toLp_sub, bivectorNorm_toLp_prod_eq_abs_planarWedge]

end SweptArealVelocityAugmentation

/-! ### Areal-uniformity equants and optimal non-uniformity -/

section Equants

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An areal-uniformity equant on $S$: a point $x^* \in S$ minimizing
`Dynamics.normalizedArealVariance` over $S$. -/
def IsEquantOn (T : ℝ) (x v : ℝ → E) (S : Set E) (xStar : E) : Prop :=
  xStar ∈ S ∧ IsMinOn (normalizedArealVariance T x v) S xStar

/-- An optimal areal-uniformity equant: a point $x^*$ with strictly positive mean swept areal
velocity and zero normalized areal variance. -/
def IsOptimalEquant (T : ℝ) (x v : ℝ → E) (xStar : E) : Prop :=
  0 < meanArealVelocity T x v xStar ∧ normalizedArealVariance T x v xStar = 0

/-- Optimal areal non-uniformity $\inf_{x^* \in S} V_T(x^*)$ over a candidate set $S$. -/
noncomputable def optimalEquantNonUniformity (T : ℝ) (x v : ℝ → E) (S : Set E) : ℝ :=
  sInf (normalizedArealVariance T x v '' S)

/-- Definitional unfolding of `Dynamics.IsEquantOn`. -/
lemma isEquantOn_def (T : ℝ) (x v : ℝ → E) (S : Set E) (xStar : E) :
    IsEquantOn T x v S xStar = (xStar ∈ S ∧ IsMinOn (normalizedArealVariance T x v) S xStar) := rfl

/-- Characterization of `Dynamics.IsEquantOn`. -/
@[simp]
theorem isEquantOn_iff (T : ℝ) (x v : ℝ → E) (S : Set E) (xStar : E) :
    IsEquantOn T x v S xStar ↔
      xStar ∈ S ∧ ∀ y ∈ S, normalizedArealVariance T x v xStar ≤ normalizedArealVariance T x v y :=
  Iff.rfl

/-- Definitional unfolding of `Dynamics.IsOptimalEquant`. -/
lemma isOptimalEquant_def (T : ℝ) (x v : ℝ → E) (xStar : E) :
    IsOptimalEquant T x v xStar =
      (0 < meanArealVelocity T x v xStar ∧ normalizedArealVariance T x v xStar = 0) := rfl

/-- Characterization of `Dynamics.IsOptimalEquant`. -/
@[simp]
theorem isOptimalEquant_iff (T : ℝ) (x v : ℝ → E) (xStar : E) :
    IsOptimalEquant T x v xStar ↔
      0 < meanArealVelocity T x v xStar ∧ normalizedArealVariance T x v xStar = 0 := Iff.rfl

/-- Definitional unfolding of `Dynamics.optimalEquantNonUniformity`. -/
lemma optimalEquantNonUniformity_def (T : ℝ) (x v : ℝ → E) (S : Set E) :
    optimalEquantNonUniformity T x v S = sInf (normalizedArealVariance T x v '' S) := rfl

/-- For $T \ge 0$, the image of `Dynamics.normalizedArealVariance` over any set is bounded below
by $0$. -/
theorem bddBelow_image_normalizedArealVariance {T : ℝ} (hT : 0 ≤ T) (x v : ℝ → E) (S : Set E) :
    BddBelow (normalizedArealVariance T x v '' S) :=
  ⟨0, by rintro _ ⟨y, _, rfl⟩; exact normalizedArealVariance_nonneg hT x v y⟩

/-- For $T \ge 0$ and nonempty $S$, `Dynamics.optimalEquantNonUniformity` is nonnegative. -/
theorem optimalEquantNonUniformity_nonneg {T : ℝ} (hT : 0 ≤ T) {x v : ℝ → E} {S : Set E}
    (hS : S.Nonempty) : 0 ≤ optimalEquantNonUniformity T x v S :=
  le_csInf (hS.image _) (by rintro _ ⟨y, _, rfl⟩; exact normalizedArealVariance_nonneg hT x v y)

/-- For $T \ge 0$, optimal non-uniformity on $S$ is bounded above by the normalized variance at any
$x^* \in S$. -/
theorem optimalEquantNonUniformity_le {T : ℝ} (hT : 0 ≤ T) {x v : ℝ → E} {S : Set E} {xStar : E}
    (hx : xStar ∈ S) :
    optimalEquantNonUniformity T x v S ≤ normalizedArealVariance T x v xStar :=
  csInf_le (bddBelow_image_normalizedArealVariance hT x v S) ⟨xStar, hx, rfl⟩

/-- Enlarging the candidate set $S_1 \subseteq S_2$ (with $S_1$ nonempty and $T \ge 0$) cannot
increase `Dynamics.optimalEquantNonUniformity`. -/
theorem optimalEquantNonUniformity_anti {T : ℝ} (hT : 0 ≤ T) {x v : ℝ → E} {S₁ S₂ : Set E}
    (hS₁ : S₁.Nonempty) (hsub : S₁ ⊆ S₂) :
    optimalEquantNonUniformity T x v S₂ ≤ optimalEquantNonUniformity T x v S₁ :=
  csInf_le_csInf (bddBelow_image_normalizedArealVariance hT x v S₂) (hS₁.image _)
    (Set.image_mono hsub)

/-- Any equant on $S$ attains `Dynamics.optimalEquantNonUniformity`. -/
theorem IsEquantOn.normalizedArealVariance_eq {T : ℝ} {x v : ℝ → E} {S : Set E} {xStar : E}
    (h : IsEquantOn T x v S xStar) :
    normalizedArealVariance T x v xStar = optimalEquantNonUniformity T x v S := by
  have hleast : IsLeast (normalizedArealVariance T x v '' S)
      (normalizedArealVariance T x v xStar) :=
    ⟨⟨xStar, h.1, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact h.2 hy⟩
  exact hleast.csInf_eq.symm

/-- Every optimal equant belonging to $S$ is an equant on $S$ (for $T \ge 0$). -/
theorem IsOptimalEquant.isEquantOn {T : ℝ} (hT : 0 ≤ T) {x v : ℝ → E} {S : Set E} {xStar : E}
    (hopt : IsOptimalEquant T x v xStar) (hx : xStar ∈ S) :
    IsEquantOn T x v S xStar :=
  ⟨hx, fun y _ ↦ by rw [hopt.2]; exact normalizedArealVariance_nonneg hT x v y⟩

/-- If $S$ contains an optimal equant (with $T \ge 0$), then the optimal non-uniformity on $S$ is
zero. -/
theorem IsOptimalEquant.optimalEquantNonUniformity_eq_zero {T : ℝ} (hT : 0 ≤ T) {x v : ℝ → E}
    {S : Set E} {xStar : E} (hopt : IsOptimalEquant T x v xStar) (hx : xStar ∈ S) :
    optimalEquantNonUniformity T x v S = 0 := by
  rw [← (hopt.isEquantOn hT hx).normalizedArealVariance_eq, hopt.2]

/-- Constant positive swept areal velocity on $[0, T]$ ($T > 0$) yields an optimal equant. -/
theorem isOptimalEquant_of_sweptArealVelocity_eq_const {T c : ℝ} (hT : 0 < T) (hc : 0 < c)
    {x v : ℝ → E} {xStar : E}
    (hconst : ∀ t ∈ Set.Icc 0 T, sweptArealVelocity x v xStar t = c) :
    IsOptimalEquant T x v xStar :=
  ⟨by rw [meanArealVelocity_of_eq_const hT hconst]; exact hc,
    normalizedArealVariance_eq_zero_of_eq_const hT hconst⟩

/-- Existence of an equant on any nonempty compact set $S$ where `Dynamics.normalizedArealVariance`
is continuous. -/
theorem exists_isEquantOn_of_isCompact {T : ℝ} {x v : ℝ → E} {S : Set E} (hK : IsCompact S)
    (hS : S.Nonempty) (hcont : ContinuousOn (normalizedArealVariance T x v) S) :
    ∃ xStar, IsEquantOn T x v S xStar :=
  hK.exists_isMinOn hS hcont

/-- Existence of an equant on any nonempty finite candidate set without continuity assumptions. -/
theorem exists_isEquantOn_coe_finset {T : ℝ} {x v : ℝ → E} {S : Finset E} (hS : S.Nonempty) :
    ∃ xStar, IsEquantOn T x v (S : Set E) xStar := by
  obtain ⟨xStar, hxS, hmin⟩ := Finset.exists_min_image S (normalizedArealVariance T x v) hS
  exact ⟨xStar, hxS, fun y hy ↦ hmin y hy⟩

/-- Uniqueness of equants on $S$ when the minimizing level set is subsingleton. -/
theorem unique_isEquantOn_of_subsingleton {T : ℝ} {x v : ℝ → E} {S : Set E}
    (hsub : {y ∈ S | normalizedArealVariance T x v y =
      optimalEquantNonUniformity T x v S}.Subsingleton)
    {x₁ x₂ : E} (h₁ : IsEquantOn T x v S x₁) (h₂ : IsEquantOn T x v S x₂) :
    x₁ = x₂ :=
  hsub ⟨h₁.1, h₁.normalizedArealVariance_eq⟩ ⟨h₂.1, h₂.normalizedArealVariance_eq⟩

/-- Existence and uniqueness of an equant on a nonempty compact set with subsingleton minimizing
level set. -/
theorem existsUnique_isEquantOn_of_isCompact {T : ℝ} {x v : ℝ → E} {S : Set E} (hK : IsCompact S)
    (hS : S.Nonempty) (hcont : ContinuousOn (normalizedArealVariance T x v) S)
    (hsub : {y ∈ S | normalizedArealVariance T x v y =
      optimalEquantNonUniformity T x v S}.Subsingleton) :
    ∃! xStar, IsEquantOn T x v S xStar := by
  obtain ⟨xStar, hx⟩ := exists_isEquantOn_of_isCompact hK hS hcont
  exact ⟨xStar, hx, fun y hy ↦ unique_isEquantOn_of_subsingleton hsub hy hx⟩

end Equants

/-! ### Domain-authentic unit-circle witnesses on `WithLp 2 (ℝ × ℝ)` -/

section UnitCircleWitnesses

private lemma sweptArealVelocity_unitCircle_zero (t : ℝ) :
    sweptArealVelocity (fun s ↦ WithLp.toLp 2 (Real.cos s, Real.sin s))
      (fun s ↦ WithLp.toLp 2 (-Real.sin s, Real.cos s)) 0 t = 1 / 2 := by
  have h0 : (0 : WithLp 2 (ℝ × ℝ)) = WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) :=
    (WithLp.toLp_zero 2).symm
  rw [h0, sweptArealVelocity_toLp_eq_half_abs_planarWedge]
  have hw : planarWedge ((0, 0) - (Real.cos t, Real.sin t)) (-Real.sin t, Real.cos t) = -1 := by
    rw [planarWedge_def]
    simp only [Prod.fst_sub, Prod.snd_sub, zero_sub]
    have hcs := Real.cos_sq_add_sin_sq t
    nlinarith
  rw [hw, abs_neg, abs_one, mul_one]

private lemma sweptArealVelocity_unitCircle_one_zero (t : ℝ) :
    sweptArealVelocity (fun s ↦ WithLp.toLp 2 (Real.cos s, Real.sin s))
      (fun s ↦ WithLp.toLp 2 (-Real.sin s, Real.cos s))
      (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))) t = (1 / 2 : ℝ) * (1 - Real.cos t) := by
  rw [sweptArealVelocity_toLp_eq_half_abs_planarWedge]
  have hw : planarWedge ((1, 0) - (Real.cos t, Real.sin t)) (-Real.sin t, Real.cos t) =
      Real.cos t - 1 := by
    rw [planarWedge_def]
    simp only [Prod.fst_sub, Prod.snd_sub, zero_sub]
    have hcs := Real.cos_sq_add_sin_sq t
    nlinarith
  rw [hw, abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one t)), neg_sub]

/-- On the unit circle $x(t) = (\cos t, \sin t)$ with velocity $v(t) = (-\sin t, \cos t)$ over
$T = 2\pi$, the origin $0 \in \mathrm{WithLp}\;2\;(\mathbb{R} \times \mathbb{R})$ is an optimal
equant. -/
theorem isOptimalEquant_unitCircle_zero :
    IsOptimalEquant (2 * Real.pi)
      (fun t ↦ WithLp.toLp 2 (Real.cos t, Real.sin t))
      (fun t ↦ WithLp.toLp 2 (-Real.sin t, Real.cos t)) 0 :=
  isOptimalEquant_of_sweptArealVelocity_eq_const Real.two_pi_pos (by norm_num)
    fun t _ ↦ sweptArealVelocity_unitCircle_zero t

/-- On the unit circle over $T = 2\pi$, the origin $0$ is an equant on any set $S$ containing
$0$. -/
theorem isEquantOn_unitCircle_zero {S : Set (WithLp 2 (ℝ × ℝ))} (h0 : (0 : WithLp 2 (ℝ × ℝ)) ∈ S) :
    IsEquantOn (2 * Real.pi)
      (fun t ↦ WithLp.toLp 2 (Real.cos t, Real.sin t))
      (fun t ↦ WithLp.toLp 2 (-Real.sin t, Real.cos t)) S 0 :=
  isOptimalEquant_unitCircle_zero.isEquantOn Real.two_pi_pos.le h0

/-- On the unit circle over $T = 2\pi$, the boundary point $(1, 0)$ has normalized areal variance
$1 / 2$. -/
theorem normalizedArealVariance_unitCircle_one_zero :
    normalizedArealVariance (2 * Real.pi)
      (fun t ↦ WithLp.toLp 2 (Real.cos t, Real.sin t))
      (fun t ↦ WithLp.toLp 2 (-Real.sin t, Real.cos t))
      (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))) = 1 / 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hmean : meanArealVelocity (2 * Real.pi)
      (fun t ↦ WithLp.toLp 2 (Real.cos t, Real.sin t))
      (fun t ↦ WithLp.toLp 2 (-Real.sin t, Real.cos t))
      (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))) = 1 / 2 := by
    rw [meanArealVelocity_def]
    simp_rw [sweptArealVelocity_unitCircle_one_zero]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const
        (Real.continuous_cos.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_cos]
    simp only [sub_zero, smul_eq_mul, mul_one, Real.sin_two_pi, Real.sin_zero]
    field_simp [hpi]
  have hvar : arealVelocityVariance (2 * Real.pi)
      (fun t ↦ WithLp.toLp 2 (Real.cos t, Real.sin t))
      (fun t ↦ WithLp.toLp 2 (-Real.sin t, Real.cos t))
      (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))) = 1 / 8 := by
    rw [arealVelocityVariance_def, hmean]
    have hfn : (fun t ↦ (sweptArealVelocity
        (fun s ↦ WithLp.toLp 2 (Real.cos s, Real.sin s))
        (fun s ↦ WithLp.toLp 2 (-Real.sin s, Real.cos s))
        (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))) t - 1 / 2) ^ 2) =
        fun t ↦ (1 / 4 : ℝ) * Real.cos t ^ 2 := by
      ext t
      rw [sweptArealVelocity_unitCircle_one_zero]
      ring
    rw [hfn, intervalIntegral.integral_const_mul, integral_cos_sq]
    simp only [Real.sin_two_pi, Real.sin_zero, mul_zero, sub_zero, zero_add]
    field_simp [hpi]
    ring
  rw [normalizedArealVariance_def, hvar, hmean]
  norm_num

/-- On the unit circle over $T = 2\pi$, $(1, 0)$ is not an optimal equant. -/
theorem not_isOptimalEquant_unitCircle_one_zero :
    ¬ IsOptimalEquant (2 * Real.pi)
      (fun t ↦ WithLp.toLp 2 (Real.cos t, Real.sin t))
      (fun t ↦ WithLp.toLp 2 (-Real.sin t, Real.cos t))
      (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))) := by
  intro hopt
  have h := hopt.2
  rw [normalizedArealVariance_unitCircle_one_zero] at h
  norm_num at h

/-- On the unit circle over $T = 2\pi$, $(1, 0)$ is not an equant on any set $S$ containing $0$. -/
theorem not_isEquantOn_unitCircle_one_zero {S : Set (WithLp 2 (ℝ × ℝ))}
    (h0 : (0 : WithLp 2 (ℝ × ℝ)) ∈ S) :
    ¬ IsEquantOn (2 * Real.pi)
      (fun t ↦ WithLp.toLp 2 (Real.cos t, Real.sin t))
      (fun t ↦ WithLp.toLp 2 (-Real.sin t, Real.cos t)) S
      (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))) := by
  intro heq
  have hle : normalizedArealVariance (2 * Real.pi)
      (fun t ↦ WithLp.toLp 2 (Real.cos t, Real.sin t))
      (fun t ↦ WithLp.toLp 2 (-Real.sin t, Real.cos t))
      (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))) ≤
      normalizedArealVariance (2 * Real.pi)
      (fun t ↦ WithLp.toLp 2 (Real.cos t, Real.sin t))
      (fun t ↦ WithLp.toLp 2 (-Real.sin t, Real.cos t)) 0 := heq.2 h0
  rw [normalizedArealVariance_unitCircle_one_zero, isOptimalEquant_unitCircle_zero.2] at hle
  norm_num at hle

/-- Non-vacuity witness on the nontrivial Euclidean plane `WithLp 2 (ℝ × ℝ)`: there exists an
optimal equant (which is also an equant on `Set.univ`). -/
theorem exists_isOptimalEquant_witness :
    ∃ (T : ℝ) (x v : ℝ → WithLp 2 (ℝ × ℝ)) (xStar : WithLp 2 (ℝ × ℝ)),
      0 < T ∧ IsOptimalEquant T x v xStar ∧ IsEquantOn T x v Set.univ xStar :=
  ⟨2 * Real.pi, fun t ↦ WithLp.toLp 2 (Real.cos t, Real.sin t),
    fun t ↦ WithLp.toLp 2 (-Real.sin t, Real.cos t), 0, Real.two_pi_pos,
    isOptimalEquant_unitCircle_zero, isEquantOn_unitCircle_zero trivial⟩

/-- Non-tautology witness on `WithLp 2 (ℝ × ℝ)`: there exists a candidate point with positive
normalized areal variance that is neither an optimal equant nor an equant on `Set.univ`. -/
theorem exists_not_isOptimalEquant_witness :
    ∃ (T : ℝ) (x v : ℝ → WithLp 2 (ℝ × ℝ)) (xStar : WithLp 2 (ℝ × ℝ)),
      0 < T ∧ 0 < normalizedArealVariance T x v xStar ∧
      ¬ IsOptimalEquant T x v xStar ∧ ¬ IsEquantOn T x v Set.univ xStar :=
  ⟨2 * Real.pi, fun t ↦ WithLp.toLp 2 (Real.cos t, Real.sin t),
    fun t ↦ WithLp.toLp 2 (-Real.sin t, Real.cos t), WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)),
    Real.two_pi_pos, by rw [normalizedArealVariance_unitCircle_one_zero]; norm_num,
    not_isOptimalEquant_unitCircle_one_zero, not_isEquantOn_unitCircle_one_zero trivial⟩

end UnitCircleWitnesses

end Dynamics
