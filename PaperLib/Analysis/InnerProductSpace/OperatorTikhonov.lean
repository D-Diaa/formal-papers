module

public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Operator-Level Tikhonov Regularization on Hilbert Spaces

Operator-level Tikhonov regularization for bounded linear operators `T : H →L[𝕜] K` between
complete inner product spaces over `𝕜` (`[RCLike 𝕜]`). For a regularization parameter `lam > 0`,
the normal operator `T^* T + lam • id_H` is self-adjoint, positive, and `lam`-coercive, hence a
topological linear isomorphism `tikhonovNormalEquiv T hlam : H ≃L[𝕜] H` with inverse norm at most
`lam⁻¹`. Composing its inverse with `T^*` produces the bounded linear Tikhonov regularization
operator `tikhonovOp T hlam : K →L[𝕜] H`, which maps every datum `y : K` to the unique global
minimizer of the quadratic objective `g ↦ ‖T g - y‖ ^ 2 + lam * ‖g‖ ^ 2` and satisfies the
operator-independent universal norm bound `‖tikhonovOp T hlam‖ ≤ (2 * √lam)⁻¹`, sharp on `ℂ`.

## Main declarations

- Normal operator & isomorphism (`ContinuousLinearMap`): `tikhonovNormalOp`,
  `tikhonovNormalOp_def`, `tikhonovNormalOp_apply`, `isSelfAdjoint_tikhonovNormalOp`,
  `re_inner_tikhonovNormalOp_self`, `mul_norm_sq_le_re_inner_tikhonovNormalOp_self`,
  `isPositive_tikhonovNormalOp`, `tikhonovNormalEquiv`, `norm_tikhonovNormalEquiv_symm_le`.
- Regularization operator (`ContinuousLinearMap`): `tikhonovOp`, `tikhonovOp_def`,
  `tikhonovOp_apply`, `tikhonovNormalOp_tikhonovOp`, `eq_tikhonovOp_iff_normal_eq`.
- Variational optimality (`ContinuousLinearMap`): `tikhonovQuadObjective`,
  `tikhonovQuadObjective_def`, `tikhonovQuadObjective_sub_tikhonovOp`,
  `isMinOn_tikhonovQuadObjective`, `eq_tikhonovOp_of_isMinOn`,
  `existsUnique_isMinOn_tikhonovQuadObjective`.
- Universal norm bound & sharpness (`ContinuousLinearMap`): `norm_tikhonovOp_apply_le`,
  `norm_tikhonovOp_le`, `norm_tikhonovOp_smul_id_complex`, `exists_sharp_tikhonovOp_complex`,
  `not_isMinOn_tikhonovQuadObjective_zero_id_complex`.
-/

public noncomputable section

open Set
open scoped InnerProductSpace NNReal ComplexConjugate

namespace ContinuousLinearMap

/-! ### Tikhonov quadratic objective -/

section Objective

variable {𝕜 H K : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

/-- Quadratic Tikhonov regularization objective `g ↦ ‖T g - y‖ ^ 2 + lam * ‖g‖ ^ 2` for a bounded
linear operator `T : H →L[𝕜] K`, regularization weight `lam : ℝ`, and target datum `y : K`. -/
def tikhonovQuadObjective (T : H →L[𝕜] K) (lam : ℝ) (y : K) (g : H) : ℝ :=
  ‖T g - y‖ ^ 2 + lam * ‖g‖ ^ 2

/-- Definitional equation for `ContinuousLinearMap.tikhonovQuadObjective`. -/
theorem tikhonovQuadObjective_def (T : H →L[𝕜] K) (lam : ℝ) (y : K) (g : H) :
    T.tikhonovQuadObjective lam y g = ‖T g - y‖ ^ 2 + lam * ‖g‖ ^ 2 := by rfl

@[simp, grind =]
theorem tikhonovQuadObjective_zero (T : H →L[𝕜] K) (lam : ℝ) (y : K) :
    T.tikhonovQuadObjective lam y 0 = ‖y‖ ^ 2 := by
  simp [tikhonovQuadObjective_def]

/-- Nonnegativity of `T.tikhonovQuadObjective lam y g` when `0 ≤ lam`. -/
theorem tikhonovQuadObjective_nonneg (T : H →L[𝕜] K) {lam : ℝ} (hlam : 0 ≤ lam) (y : K) (g : H) :
    0 ≤ T.tikhonovQuadObjective lam y g := by
  rw [tikhonovQuadObjective_def]; positivity

end Objective

/-! ### Tikhonov normal operator, isomorphism, and regularization operator -/

section Operator

variable {𝕜 H K : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-- The regularized normal operator `T^* T + lam • id_H : H →L[𝕜] H` associated with a bounded
linear operator `T : H →L[𝕜] K` and real parameter `lam : ℝ`. -/
def tikhonovNormalOp (T : H →L[𝕜] K) (lam : ℝ) : H →L[𝕜] H :=
  T.adjoint.comp T + (lam : 𝕜) • ContinuousLinearMap.id 𝕜 H

/-- Definitional equation for `ContinuousLinearMap.tikhonovNormalOp`. -/
theorem tikhonovNormalOp_def (T : H →L[𝕜] K) (lam : ℝ) :
    T.tikhonovNormalOp lam = T.adjoint.comp T + (lam : 𝕜) • ContinuousLinearMap.id 𝕜 H := by rfl

@[simp, grind =]
theorem tikhonovNormalOp_apply (T : H →L[𝕜] K) (lam : ℝ) (g : H) :
    T.tikhonovNormalOp lam g = T.adjoint (T g) + (lam : 𝕜) • g := by rfl

/-- Sesquilinear form identity `⟪(T^* T + lam I) g, h⟫ = ⟪T g, T h⟫ + lam * ⟪g, h⟫`. -/
theorem inner_tikhonovNormalOp_left (T : H →L[𝕜] K) (lam : ℝ) (g h : H) :
    ⟪T.tikhonovNormalOp lam g, h⟫_𝕜 = ⟪T g, T h⟫_𝕜 + (lam : 𝕜) * ⟪g, h⟫_𝕜 := by
  rw [tikhonovNormalOp_apply, inner_add_left, T.adjoint_inner_left, inner_smul_left,
    RCLike.conj_ofReal]

/-- Self-adjointness of the Tikhonov normal operator `T^* T + lam • id_H` for any `lam : ℝ`. -/
theorem isSelfAdjoint_tikhonovNormalOp (T : H →L[𝕜] K) (lam : ℝ) :
    IsSelfAdjoint (T.tikhonovNormalOp lam) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro g h
  change ⟪T.tikhonovNormalOp lam g, h⟫_𝕜 = ⟪g, T.tikhonovNormalOp lam h⟫_𝕜
  rw [inner_tikhonovNormalOp_left, tikhonovNormalOp_apply, inner_add_right, T.adjoint_inner_right,
    inner_smul_right]

/-- Scalar quadratic form identity `⟪(T^* T + lam I) g, g⟫ = ‖T g‖ ^ 2 + lam * ‖g‖ ^ 2`. -/
theorem inner_tikhonovNormalOp_self (T : H →L[𝕜] K) (lam : ℝ) (g : H) :
    ⟪T.tikhonovNormalOp lam g, g⟫_𝕜 = ((‖T g‖ ^ 2 + lam * ‖g‖ ^ 2 : ℝ) : 𝕜) := by
  rw [inner_tikhonovNormalOp_left, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- Real quadratic form identity `Re ⟪(T^* T + lam I) g, g⟫ = ‖T g‖ ^ 2 + lam * ‖g‖ ^ 2`. -/
theorem re_inner_tikhonovNormalOp_self (T : H →L[𝕜] K) (lam : ℝ) (g : H) :
    RCLike.re ⟪T.tikhonovNormalOp lam g, g⟫_𝕜 = ‖T g‖ ^ 2 + lam * ‖g‖ ^ 2 := by
  rw [inner_tikhonovNormalOp_self, RCLike.ofReal_re]

/-- Coercivity lower bound `lam * ‖g‖ ^ 2 ≤ Re ⟪(T^* T + lam I) g, g⟫` for every `lam : ℝ`. -/
theorem mul_norm_sq_le_re_inner_tikhonovNormalOp_self (T : H →L[𝕜] K) (lam : ℝ) (g : H) :
    lam * ‖g‖ ^ 2 ≤ RCLike.re ⟪T.tikhonovNormalOp lam g, g⟫_𝕜 := by
  rw [re_inner_tikhonovNormalOp_self]
  linarith [sq_nonneg ‖T g‖]

/-- Positivity of `T^* T + lam • id_H` for `0 ≤ lam`. -/
theorem isPositive_tikhonovNormalOp (T : H →L[𝕜] K) {lam : ℝ} (hlam : 0 ≤ lam) :
    ContinuousLinearMap.IsPositive (T.tikhonovNormalOp lam) :=
  ContinuousLinearMap.isPositive_def'.mpr ⟨T.isSelfAdjoint_tikhonovNormalOp lam, fun g ↦ by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, re_inner_tikhonovNormalOp_self]; positivity⟩

/-- Topological linear isomorphism `H ≃L[𝕜] H` induced by `T^* T + lam • id_H` for `0 < lam`. -/
def tikhonovNormalEquiv (T : H →L[𝕜] K) {lam : ℝ} (hlam : 0 < lam) : H ≃L[𝕜] H := by
  have hu : IsUnit (T.tikhonovNormalOp lam) :=
    ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map (T.tikhonovNormalOp lam)
      (c := ⟨lam, hlam.le⟩) (by exact_mod_cast hlam) fun g ↦ by
      calc ‖g‖ ^ 2 * (⟨lam, hlam.le⟩ : ℝ≥0) = lam * ‖g‖ ^ 2 := by simp [mul_comm]
        _ ≤ RCLike.re ⟪T.tikhonovNormalOp lam g, g⟫_𝕜 :=
          T.mul_norm_sq_le_re_inner_tikhonovNormalOp_self lam g
        _ ≤ ‖⟪T.tikhonovNormalOp lam g, g⟫_𝕜‖ := RCLike.re_le_norm _
  have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp hu
  exact ContinuousLinearEquiv.ofBijective (T.tikhonovNormalOp lam)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)

@[simp]
theorem coe_tikhonovNormalEquiv (T : H →L[𝕜] K) {lam : ℝ} (hlam : 0 < lam) :
    (T.tikhonovNormalEquiv hlam : H →L[𝕜] H) = T.tikhonovNormalOp lam := by
  ext g; rfl

@[simp]
theorem tikhonovNormalEquiv_apply (T : H →L[𝕜] K) {lam : ℝ} (hlam : 0 < lam) (g : H) :
    T.tikhonovNormalEquiv hlam g = T.tikhonovNormalOp lam g := by rfl

theorem tikhonovNormalEquiv_symm_tikhonovNormalOp (T : H →L[𝕜] K) {lam : ℝ} (hlam : 0 < lam)
    (g : H) : (T.tikhonovNormalEquiv hlam).symm (T.tikhonovNormalOp lam g) = g :=
  (T.tikhonovNormalEquiv hlam).symm_apply_apply g

theorem tikhonovNormalOp_tikhonovNormalEquiv_symm (T : H →L[𝕜] K) {lam : ℝ} (hlam : 0 < lam)
    (g : H) : T.tikhonovNormalOp lam ((T.tikhonovNormalEquiv hlam).symm g) = g :=
  (T.tikhonovNormalEquiv hlam).apply_symm_apply g

/-- Self-adjointness of `(T^* T + lam • id_H)⁻¹` for `0 < lam`. -/
theorem isSelfAdjoint_tikhonovNormalEquiv_symm (T : H →L[𝕜] K) {lam : ℝ} (hlam : 0 < lam) :
    IsSelfAdjoint ((T.tikhonovNormalEquiv hlam).symm : H →L[𝕜] H) := by
  let e := T.tikhonovNormalEquiv hlam
  have hS := T.isSelfAdjoint_tikhonovNormalOp lam
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  have hx : T.tikhonovNormalOp lam (e.symm x) = x := e.apply_symm_apply x
  have hy : T.tikhonovNormalOp lam (e.symm y) = y := e.apply_symm_apply y
  calc ⟪e.symm x, y⟫_𝕜 = ⟪e.symm x, T.tikhonovNormalOp lam (e.symm y)⟫_𝕜 := by rw [hy]
    _ = ⟪T.tikhonovNormalOp lam (e.symm x), e.symm y⟫_𝕜 := (hS.isSymmetric _ _).symm
    _ = ⟪x, e.symm y⟫_𝕜 := by rw [hx]

/-- Operator norm bound `‖(T^* T + lam • id_H)⁻¹‖ ≤ lam⁻¹` for `0 < lam`. -/
theorem norm_tikhonovNormalEquiv_symm_le (T : H →L[𝕜] K) {lam : ℝ} (hlam : 0 < lam) :
    ‖(T.tikhonovNormalEquiv hlam).symm.toContinuousLinearMap‖ ≤ lam⁻¹ := by
  let e := T.tikhonovNormalEquiv hlam
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hlam.le) fun x ↦ ?_
  change ‖e.symm x‖ ≤ lam⁻¹ * ‖x‖
  set y := e.symm x
  by_cases hy : y = 0
  · rw [hy, norm_zero]; exact mul_nonneg (inv_nonneg.mpr hlam.le) (norm_nonneg x)
  have hxy : T.tikhonovNormalOp lam y = x := e.apply_symm_apply x
  have h1 : lam * ‖y‖ * ‖y‖ ≤ ‖x‖ * ‖y‖ := by
    calc lam * ‖y‖ * ‖y‖ = lam * ‖y‖ ^ 2 := by ring
      _ ≤ RCLike.re ⟪T.tikhonovNormalOp lam y, y⟫_𝕜 :=
        T.mul_norm_sq_le_re_inner_tikhonovNormalOp_self lam y
      _ = RCLike.re ⟪x, y⟫_𝕜 := by rw [hxy]
      _ ≤ ‖x‖ * ‖y‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm x y)
  exact (le_inv_mul_iff₀ hlam).mpr (le_of_mul_le_mul_right h1 (norm_pos_iff.mpr hy))

/-- Bounded linear Tikhonov regularization operator `(T^* T + lam • id_H)⁻¹ ∘ T^* : K →L[𝕜] H`
for `0 < lam`. -/
def tikhonovOp (T : H →L[𝕜] K) {lam : ℝ} (hlam : 0 < lam) : K →L[𝕜] H :=
  (T.tikhonovNormalEquiv hlam).symm.toContinuousLinearMap.comp T.adjoint

/-- Definitional equation for `ContinuousLinearMap.tikhonovOp`. -/
theorem tikhonovOp_def (T : H →L[𝕜] K) {lam : ℝ} (hlam : 0 < lam) :
    T.tikhonovOp hlam =
      (T.tikhonovNormalEquiv hlam).symm.toContinuousLinearMap.comp T.adjoint := by rfl

@[simp, grind =]
theorem tikhonovOp_apply (T : H →L[𝕜] K) {lam : ℝ} (hlam : 0 < lam) (y : K) :
    T.tikhonovOp hlam y = (T.tikhonovNormalEquiv hlam).symm (T.adjoint y) := by rfl

/-- Normal equation `(T^* T + lam • id_H) (tikhonovOp T hlam y) = T^* y`. -/
theorem tikhonovNormalOp_tikhonovOp (T : H →L[𝕜] K) {lam : ℝ} (hlam : 0 < lam) (y : K) :
    T.tikhonovNormalOp lam (T.tikhonovOp hlam y) = T.adjoint y :=
  T.tikhonovNormalOp_tikhonovNormalEquiv_symm hlam (T.adjoint y)

/-- Characterization of `T.tikhonovOp hlam y` as the unique solution to the normal equation. -/
theorem eq_tikhonovOp_iff_normal_eq (T : H →L[𝕜] K) {lam : ℝ} (hlam : 0 < lam) (y : K) (g : H) :
    g = T.tikhonovOp hlam y ↔ T.tikhonovNormalOp lam g = T.adjoint y := by
  refine ⟨fun h ↦ h ▸ T.tikhonovNormalOp_tikhonovOp hlam y, fun h ↦ ?_⟩
  rw [tikhonovOp_apply, ← h, T.tikhonovNormalEquiv_symm_tikhonovNormalOp hlam]

/-- First-order Euler–Lagrange orthogonality for `g₀ = T.tikhonovOp hlam y`. -/
theorem inner_sub_add_tikhonovOp_eq_zero (T : H →L[𝕜] K) {lam : ℝ} (hlam : 0 < lam) (y : K)
    (h : H) :
    ⟪T (T.tikhonovOp hlam y) - y, T h⟫_𝕜 + (lam : 𝕜) * ⟪T.tikhonovOp hlam y, h⟫_𝕜 = 0 := by
  have hnorm : T.tikhonovNormalOp lam (T.tikhonovOp hlam y) - T.adjoint y = 0 :=
    sub_eq_zero.mpr (T.tikhonovNormalOp_tikhonovOp hlam y)
  have h1 : ⟪T (T.tikhonovOp hlam y) - y, T h⟫_𝕜 =
      ⟪T.adjoint (T (T.tikhonovOp hlam y)) - T.adjoint y, h⟫_𝕜 := by
    rw [← map_sub, T.adjoint_inner_left]
  rw [h1, ← RCLike.conj_ofReal lam, ← inner_smul_left, ← inner_add_left,
    show T.adjoint (T (T.tikhonovOp hlam y)) - T.adjoint y + (lam : 𝕜) • T.tikhonovOp hlam y =
      T.tikhonovNormalOp lam (T.tikhonovOp hlam y) - T.adjoint y by
      rw [tikhonovNormalOp_apply]; abel,
    hnorm, inner_zero_left]

/-! ### Variational optimality -/

/-- Exact quadratic excess identity around `g₀ = T.tikhonovOp hlam y`:
`J_lam(g) - J_lam(g₀) = ‖T (g - g₀)‖ ^ 2 + lam * ‖g - g₀‖ ^ 2`. -/
theorem tikhonovQuadObjective_sub_tikhonovOp (T : H →L[𝕜] K) {lam : ℝ} (hlam : 0 < lam) (y : K)
    (g : H) :
    T.tikhonovQuadObjective lam y g - T.tikhonovQuadObjective lam y (T.tikhonovOp hlam y) =
      ‖T (g - T.tikhonovOp hlam y)‖ ^ 2 + lam * ‖g - T.tikhonovOp hlam y‖ ^ 2 := by
  set g₀ := T.tikhonovOp hlam y
  set d := g - g₀
  have hsplit_g : g = g₀ + d := by simp [d]
  have hsplit_T : T g - y = (T g₀ - y) + T d := by rw [hsplit_g, map_add]; abel
  have h1 : ‖T g - y‖ ^ 2 = ‖T g₀ - y‖ ^ 2 + 2 * RCLike.re ⟪T g₀ - y, T d⟫_𝕜 + ‖T d‖ ^ 2 := by
    rw [hsplit_T, norm_add_sq (𝕜 := 𝕜)]
  have h2 : ‖g‖ ^ 2 = ‖g₀‖ ^ 2 + 2 * RCLike.re ⟪g₀, d⟫_𝕜 + ‖d‖ ^ 2 := by
    nth_rw 1 [hsplit_g]; rw [norm_add_sq (𝕜 := 𝕜)]
  have horth : RCLike.re ⟪T g₀ - y, T d⟫_𝕜 + lam * RCLike.re ⟪g₀, d⟫_𝕜 = 0 := by
    have h0 := congrArg RCLike.re (T.inner_sub_add_tikhonovOp_eq_zero hlam y d)
    simpa [g₀, map_add, RCLike.re_ofReal_mul] using h0
  rw [tikhonovQuadObjective_def, tikhonovQuadObjective_def, h1, h2]
  linarith

/-- Global optimality inequality `J_lam(tikhonovOp T hlam y) ≤ J_lam(g)`. -/
theorem tikhonovQuadObjective_tikhonovOp_le (T : H →L[𝕜] K) {lam : ℝ} (hlam : 0 < lam) (y : K)
    (g : H) :
    T.tikhonovQuadObjective lam y (T.tikhonovOp hlam y) ≤ T.tikhonovQuadObjective lam y g := by
  have hex := T.tikhonovQuadObjective_sub_tikhonovOp hlam y g
  have hnonneg : 0 ≤ ‖T (g - T.tikhonovOp hlam y)‖ ^ 2 + lam * ‖g - T.tikhonovOp hlam y‖ ^ 2 := by
    positivity
  linarith

/-- `T.tikhonovOp hlam y` is a global minimizer of `T.tikhonovQuadObjective lam y` on `Set.univ`. -/
theorem isMinOn_tikhonovQuadObjective (T : H →L[𝕜] K) {lam : ℝ} (hlam : 0 < lam) (y : K) :
    IsMinOn (T.tikhonovQuadObjective lam y) Set.univ (T.tikhonovOp hlam y) :=
  fun g _ ↦ T.tikhonovQuadObjective_tikhonovOp_le hlam y g

/-- Uniqueness of the global minimizer of `T.tikhonovQuadObjective lam y` on `Set.univ`. -/
theorem eq_tikhonovOp_of_isMinOn (T : H →L[𝕜] K) {lam : ℝ} (hlam : 0 < lam) (y : K) {g : H}
    (hg : IsMinOn (T.tikhonovQuadObjective lam y) Set.univ g) : g = T.tikhonovOp hlam y := by
  have hle : T.tikhonovQuadObjective lam y g ≤
      T.tikhonovQuadObjective lam y (T.tikhonovOp hlam y) := hg (Set.mem_univ _)
  have hex := T.tikhonovQuadObjective_sub_tikhonovOp hlam y g
  have hzero : lam * ‖g - T.tikhonovOp hlam y‖ ^ 2 ≤ 0 := by
    linarith [sq_nonneg ‖T (g - T.tikhonovOp hlam y)‖]
  have hnorm : ‖g - T.tikhonovOp hlam y‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hzero hlam) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

/-- Existence and uniqueness of the global minimizer of `T.tikhonovQuadObjective lam y`. -/
theorem existsUnique_isMinOn_tikhonovQuadObjective (T : H →L[𝕜] K) {lam : ℝ} (hlam : 0 < lam)
    (y : K) : ∃! g : H, IsMinOn (T.tikhonovQuadObjective lam y) Set.univ g :=
  ⟨T.tikhonovOp hlam y, T.isMinOn_tikhonovQuadObjective hlam y,
    fun _ hg ↦ T.eq_tikhonovOp_of_isMinOn hlam y hg⟩

/-! ### Universal operator-norm bound -/

/-- Universal pointwise norm bound `‖T.tikhonovOp hlam y‖ ≤ (2 * √lam)⁻¹ * ‖y‖`, independent of
the operator `T`. -/
theorem norm_tikhonovOp_apply_le (T : H →L[𝕜] K) {lam : ℝ} (hlam : 0 < lam) (y : K) :
    ‖T.tikhonovOp hlam y‖ ≤ (2 * √lam)⁻¹ * ‖y‖ := by
  set g := T.tikhonovOp hlam y
  have hquad : ‖T g‖ ^ 2 + lam * ‖g‖ ^ 2 ≤ ‖y‖ * ‖T g‖ := by
    calc ‖T g‖ ^ 2 + lam * ‖g‖ ^ 2
        = RCLike.re ⟪T.tikhonovNormalOp lam g, g⟫_𝕜 := (T.re_inner_tikhonovNormalOp_self lam g).symm
      _ = RCLike.re ⟪T.adjoint y, g⟫_𝕜 := by rw [T.tikhonovNormalOp_tikhonovOp hlam y]
      _ = RCLike.re ⟪y, T g⟫_𝕜 := by rw [T.adjoint_inner_left]
      _ ≤ ‖y‖ * ‖T g‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm y (T g))
  by_cases hTg : T g = 0
  · rw [hTg, norm_zero, mul_zero, zero_pow two_ne_zero, zero_add] at hquad
    have hg0 : ‖g‖ ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right hquad hlam) (sq_nonneg _)
    rw [sq_eq_zero_iff.mp hg0]; positivity
  have hTg_pos : 0 < ‖T g‖ := norm_pos_iff.mpr hTg
  have hamgm : 2 * √lam * ‖g‖ * ‖T g‖ ≤ ‖y‖ * ‖T g‖ := by
    have hsq : 0 ≤ (‖T g‖ - √lam * ‖g‖) ^ 2 := sq_nonneg _
    have hrt : (√lam) ^ 2 = lam := Real.sq_sqrt hlam.le
    nlinarith
  have hlin : 2 * √lam * ‖g‖ ≤ ‖y‖ := le_of_mul_le_mul_right hamgm hTg_pos
  have h2rt : 0 < 2 * √lam := by positivity
  exact (le_inv_mul_iff₀ h2rt).mpr (by linarith)

/-- Universal operator norm bound `‖T.tikhonovOp hlam‖ ≤ (2 * √lam)⁻¹`, independent of `T`. -/
theorem norm_tikhonovOp_le (T : H →L[𝕜] K) {lam : ℝ} (hlam : 0 < lam) :
    ‖T.tikhonovOp hlam‖ ≤ (2 * √lam)⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (T.norm_tikhonovOp_apply_le hlam)

end Operator

/-! ### Sharpness and non-vacuity witnesses on `ℂ` -/

section Witnesses

/-- Closed-form evaluation of `tikhonovOp` for the scalar operator `T = √lam • id_ℂ` on `ℂ`. -/
theorem tikhonovOp_smul_id_complex {lam : ℝ} (hlam : 0 < lam) (y : ℂ) :
    ((√lam : ℂ) • ContinuousLinearMap.id ℂ ℂ).tikhonovOp hlam y = (((2 * √lam)⁻¹ : ℝ) : ℂ) * y := by
  let T : ℂ →L[ℂ] ℂ := (√lam : ℂ) • ContinuousLinearMap.id ℂ ℂ
  have hTadj : T.adjoint = T := by
    rw [show T = (√lam : ℂ) • ContinuousLinearMap.id ℂ ℂ from rfl, map_smulₛₗ,
      ContinuousLinearMap.adjoint_id, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal]
  refine ((T.eq_tikhonovOp_iff_normal_eq hlam y ((((2 * √lam)⁻¹ : ℝ) : ℂ) * y)).mpr ?_).symm
  rw [tikhonovNormalOp_apply, hTadj]
  simp only [T, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  have hrt : (√lam : ℂ) ^ 2 = (lam : ℂ) := by
    exact_mod_cast Real.sq_sqrt hlam.le
  have hrt_ne : (√lam : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hlam).ne'
  simp only [RCLike.ofReal_eq_complex_ofReal]
  push_cast
  field_simp [hrt_ne]
  rw [hrt]
  ring

/-- Sharpness of the universal bound `‖tikhonovOp T hlam‖ ≤ (2 * √lam)⁻¹` on `ℂ` via
`T = √lam • id_ℂ`. -/
theorem norm_tikhonovOp_smul_id_complex {lam : ℝ} (hlam : 0 < lam) :
    ‖((√lam : ℂ) • ContinuousLinearMap.id ℂ ℂ).tikhonovOp hlam‖ = (2 * √lam)⁻¹ := by
  let T : ℂ →L[ℂ] ℂ := (√lam : ℂ) • ContinuousLinearMap.id ℂ ℂ
  refine le_antisymm (T.norm_tikhonovOp_le hlam) ?_
  have h1 := (T.tikhonovOp hlam).le_opNorm (1 : ℂ)
  rw [tikhonovOp_smul_id_complex hlam 1, mul_one, norm_one, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)] at h1
  exact h1

/-- Non-vacuity and sharpness witness on `ℂ`: for every `0 < lam`, there exists `T : ℂ →L[ℂ] ℂ`
attaining equality `‖T.tikhonovOp hlam‖ = (2 * √lam)⁻¹`. -/
theorem exists_sharp_tikhonovOp_complex {lam : ℝ} (hlam : 0 < lam) :
    ∃ T : ℂ →L[ℂ] ℂ, ‖T.tikhonovOp hlam‖ = (2 * √lam)⁻¹ :=
  ⟨(√lam : ℂ) • ContinuousLinearMap.id ℂ ℂ, norm_tikhonovOp_smul_id_complex hlam⟩

/-- Non-minimizer witness on `ℂ`: for `T = id_ℂ`, `lam > 0`, and `y = 1`, `0` is not a global
minimizer of `tikhonovQuadObjective`. -/
theorem not_isMinOn_tikhonovQuadObjective_zero_id_complex {lam : ℝ} (hlam : 0 < lam) :
    ¬ IsMinOn ((ContinuousLinearMap.id ℂ ℂ).tikhonovQuadObjective lam 1) Set.univ 0 := by
  intro hmin
  have hle : ((ContinuousLinearMap.id ℂ ℂ).tikhonovQuadObjective lam 1) 0 ≤
      ((ContinuousLinearMap.id ℂ ℂ).tikhonovQuadObjective lam 1) (((1 + lam)⁻¹ : ℝ) : ℂ) :=
    hmin (Set.mem_univ (((1 + lam)⁻¹ : ℝ) : ℂ))
  simp only [tikhonovQuadObjective_def, ContinuousLinearMap.id_apply, zero_sub, norm_neg, norm_one,
    one_pow, norm_zero] at hle
  have hpos : 0 < 1 + lam := by linarith
  have hposC : (1 + (lam : ℂ)) ≠ 0 := by exact_mod_cast hpos.ne'
  have hsub : (((1 + lam)⁻¹ : ℝ) : ℂ) - 1 = ((-lam / (1 + lam) : ℝ) : ℂ) := by
    push_cast; field_simp [hposC]; ring
  rw [hsub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs] at hle
  have hcalc : (-lam / (1 + lam)) ^ 2 + lam * ((1 + lam)⁻¹) ^ 2 = lam / (1 + lam) := by
    field_simp [hpos.ne']; ring
  rw [hcalc] at hle
  have hlt : lam / (1 + lam) < 1 := (div_lt_one hpos).mpr (by linarith)
  linarith

end Witnesses

end ContinuousLinearMap
