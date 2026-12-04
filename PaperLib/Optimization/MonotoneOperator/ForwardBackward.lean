/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.MonotoneOperator.ThreeOperatorSplitting

/-!
# Forward-Backward Splitting Calculus and Step-Size Variation Bounds

Reusable Hilbert-space calculus for forward-backward splitting operators
`T_γ = J_{γ A} ∘ (Id - γ B)` (`MonotoneOperator.forwardBackwardOp` from
`PaperLib.Optimization.MonotoneOperator.ThreeOperatorSplitting`), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Resolvent inclusion and totalized guard**: characterization of `forwardBackwardOp A B γ x`
  when `A` is maximally monotone and `γ > 0`, and zero value outside the range of `Id + γ A`.
* **Averaged forward steps**: quadratic characterization of `IsAveraged` and nonexpansiveness /
  averagedness of the explicit gradient step `x ↦ x - γ • B x` for `β`-cocoercive `B`.
* **Nonexpansiveness and step-size sensitivity**: `1`-Lipschitzness of `forwardBackwardOp A B γ`
  for `0 < γ < 2β` and step-size variation bounds comparing `forwardBackwardOp A B γ₁ x` and
  `forwardBackwardOp A B γ₂ x`.
* **Non-vacuity, tightness, and sharpness witnesses**: explicit closed-form evaluations, strict
  failure of `1`-Lipschitzness beyond `γ = 2β`, non-averagedness at `γ = 2β`, and equality in the
  step-size variation bound.

## Main definitions

None; operates on `MonotoneOperator.forwardBackwardOp` from
`PaperLib.Optimization.MonotoneOperator.ThreeOperatorSplitting`.

## Main results

* `MonotoneOperator.forwardBackwardOp_eq_zero_of_not_exists`,
  `MonotoneOperator.IsMaximalMonotone.sub_forwardBackwardOp_mem`,
  `MonotoneOperator.IsMaximalMonotone.eq_forwardBackwardOp_iff_mem`.
* `MonotoneOperator.isAveraged_iff_norm_sub_sq_add_div_le`,
  `MonotoneOperator.lipschitzWith_one_id_sub_smul_of_isCocoercive`,
  `MonotoneOperator.isAveraged_id_sub_smul_of_isCocoercive`.
* `MonotoneOperator.lipschitzWith_one_forwardBackwardOp`,
  `MonotoneOperator.norm_forwardBackwardOp_sub_le`,
  `MonotoneOperator.dist_forwardBackwardOp_le`.
* `MonotoneOperator.isCocoercive_id`, `MonotoneOperator.isCocoercive_half_smul_id`,
  `MonotoneOperator.forwardBackwardOp_ofFun_id_half_smul`,
  `MonotoneOperator.forwardBackwardOp_ofFun_zero`,
  `MonotoneOperator.not_lipschitzWith_one_id_sub_smul_of_two_lt`,
  `MonotoneOperator.norm_forwardBackwardOp_sub_eq_ofFun_zero`,
  `MonotoneOperator.exists_nontrivial_forwardBackwardOp_witness`,
  `MonotoneOperator.exists_nontrivial_forwardBackward_step_sharpness`.

## Implementation notes

Companion LaTeX exposition is maintained.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, Cham, 2017, ISBN 978-3-319-48310-8,
  doi:10.1007/978-3-319-48311-5.
* P.-L. Lions and B. Mercier, *Splitting algorithms for the sum of two nonlinear operators*,
  SIAM Journal on Numerical Analysis **16** (1979), no. 6, 964–979, doi:10.1137/0716071.
* E. K. Ryu and W. Yin, *Large-Scale Convex Optimization: Algorithms & Analyses via Monotone
  Operators*, Cambridge University Press, 2022, doi:10.1017/9781009160865.

## Tags

monotone operator, forward-backward splitting, cocoercive operator, averaged operator
-/

public section

open Set
open scoped InnerProductSpace NNReal

namespace MonotoneOperator

/-! ### Forward-Backward Resolvent Inclusion and Guard -/

section ForwardBackwardInclusion

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Totalized-value guard: when no solution $y$ to $x - \gamma B(x) \in y + \gamma A(y)$ exists,
`forwardBackwardOp A B γ x` returns `0`. -/
theorem forwardBackwardOp_eq_zero_of_not_exists {A : H → Set H} {B : H → H} {γ : ℝ} {x : H}
    (h : ¬ ∃ y : H, ∃ u ∈ A y, y + γ • u = x - γ • B x) :
    forwardBackwardOp A B γ x = 0 :=
  resolvent_eq_zero_of_not_exists h

end ForwardBackwardInclusion

/-! ### Quadratic Characterization of Averaged Operators and Forward Step Bounds -/

section AveragedTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Quadratic characterization of averaged operators**: a map $T : H \to H$ on a real inner
product space is $\alpha$-averaged if and only if $\alpha \in (0, 1)$ and
$\|T(x) - T(y)\|^2 + \frac{1 - \alpha}{\alpha}\|(x - T(x)) - (y - T(y))\|^2 \le \|x - y\|^2$
for all $x, y \in H$. -/
theorem isAveraged_iff_norm_sub_sq_add_div_le {α : ℝ} {T : H → H} :
    IsAveraged α T ↔
      α ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ x y : H, ‖T x - T y‖ ^ 2 + (1 - α) / α * ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  refine ⟨fun hT ↦ ⟨hT.1, hT.norm_sub_sq_add_div_le⟩, fun ⟨hα, hq⟩ ↦ ?_⟩
  have hα0 : 0 < α := hα.1
  -- Step 1: Reconstruct the candidate `1`-Lipschitz map `N = α⁻¹ • T - ((1 - α) / α) • Id`.
  let N : H → H := fun x ↦ (1 / α) • T x - ((1 - α) / α) • x
  have hTN : ∀ x : H, T x = (1 - α) • x + α • N x := fun x ↦ by
    dsimp only [N]
    rw [smul_sub, smul_smul, smul_smul]
    have h1 : α * (1 / α) = 1 := by field_simp [hα0.ne']
    have h2 : α * ((1 - α) / α) = 1 - α := by field_simp [hα0.ne']
    rw [h1, h2, one_smul]
    abel
  -- Step 2: Apply the affine norm-square identity to deduce `LipschitzWith 1 N`.
  refine isAveraged_iff.mpr ⟨hα, N, ?_, hTN⟩
  rw [lipschitzWith_iff_dist_le_mul]
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  intro x y
  have hsubT : T x - T y = (1 - α) • (x - y) + α • (N x - N y) := by
    rw [hTN x, hTN y]
    module
  have hsubI : (x - T x) - (y - T y) = α • ((x - y) - (N x - N y)) := by
    rw [hTN x, hTN y]
    module
  have hIsq : (1 - α) / α * ‖(x - T x) - (y - T y)‖ ^ 2 =
      α * (1 - α) * ‖(x - y) - (N x - N y)‖ ^ 2 := by
    rw [hsubI, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hα0.ne']
  have hcomb := hq x y
  rw [hsubT, norm_one_sub_smul_add_smul_sq, hIsq] at hcomb
  have hmul : α * ‖N x - N y‖ ^ 2 ≤ α * ‖x - y‖ ^ 2 := by linarith
  have hsq : ‖N x - N y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := le_of_mul_le_mul_left hmul hα0
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

/-- Nonexpansiveness of the forward step: if $B : H \to H$ is $\beta$-cocoercive and
$0 \le \gamma \le 2\beta$, then $x \mapsto x - \gamma B(x)$ is $1$-Lipschitz. -/
theorem lipschitzWith_one_id_sub_smul_of_isCocoercive {β γ : ℝ} {B : H → H}
    (hB : IsCocoercive β B) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 2 * β) :
    LipschitzWith 1 (fun x ↦ x - γ • B x) := by
  rw [lipschitzWith_iff_dist_le_mul]
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  intro x y
  have hsub : (x - γ • B x) - (y - γ • B y) = (x - y) - γ • (B x - B y) := by
    rw [smul_sub]
    abel
  have hexp : ‖(x - y) - γ • (B x - B y)‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * γ * ⟪B x - B y, x - y⟫_ℝ + γ ^ 2 * ‖B x - B y‖ ^ 2 := by
    rw [norm_sub_sq_real (x - y) (γ • (B x - B y)), real_inner_smul_right,
      real_inner_comm (x - y) (B x - B y), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hcoc : β * ‖B x - B y‖ ^ 2 ≤ ⟪B x - B y, x - y⟫_ℝ := (isCocoercive_iff.mp hB) x y
  have hinner : 2 * γ * (β * ‖B x - B y‖ ^ 2) ≤ 2 * γ * ⟪B x - B y, x - y⟫_ℝ :=
    mul_le_mul_of_nonneg_left hcoc (by linarith)
  have hnonneg : 0 ≤ γ * (2 * β - γ) * ‖B x - B y‖ ^ 2 :=
    mul_nonneg (mul_nonneg hγ0 (sub_nonneg.mpr hγ1)) (sq_nonneg _)
  have hsq : ‖(x - γ • B x) - (y - γ • B y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [hsub, hexp]
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

/-- Averagedness of the forward step: if $B : H \to H$ is $\beta$-cocoercive with $\beta > 0$
and $0 < \gamma < 2\beta$, then $x \mapsto x - \gamma B(x)$ is
$\frac{\gamma}{2\beta}$-averaged. -/
theorem isAveraged_id_sub_smul_of_isCocoercive {β γ : ℝ} {B : H → H}
    (hB : IsCocoercive β B) (hβ : 0 < β) (hγ0 : 0 < γ) (hγ1 : γ < 2 * β) :
    IsAveraged (γ / (2 * β)) (fun x ↦ x - γ • B x) := by
  have h2β : 0 < 2 * β := by positivity
  refine isAveraged_iff.mpr ⟨⟨div_pos hγ0 h2β, (div_lt_one h2β).mpr hγ1⟩,
    fun x ↦ x - (2 * β) • B x, lipschitzWith_one_id_sub_smul_of_isCocoercive hB h2β.le le_rfl,
    fun x ↦ ?_⟩
  rw [smul_sub, sub_smul, one_smul, smul_smul]
  have hcoeff : γ / (2 * β) * (2 * β) = γ := by field_simp [hβ.ne']
  rw [hcoeff]
  abel

end AveragedTheory

/-! ### Forward-Backward Nonexpansiveness and Step-Size Variation -/

section ForwardBackwardTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Explicit inclusion $\gamma^{-1}(x - T_{\gamma}(x)) - B(x) \in A(T_{\gamma}(x))$ for
maximally monotone $A$ and $\gamma > 0$. -/
theorem IsMaximalMonotone.sub_forwardBackwardOp_mem {A : H → Set H} (hA : IsMaximalMonotone A)
    (B : H → H) {γ : ℝ} (hγ : 0 < γ) (x : H) :
    γ⁻¹ • (x - forwardBackwardOp A B γ x) - B x ∈ A (forwardBackwardOp A B γ x) := by
  have hmem := hA.sub_resolvent_mem hγ (x - γ • B x)
  have hid : γ⁻¹ • ((x - γ • B x) - resolvent A γ (x - γ • B x)) =
      γ⁻¹ • (x - forwardBackwardOp A B γ x) - B x := by
    rw [forwardBackwardOp_apply, show (x - γ • B x) - resolvent A γ (x - γ • B x) =
      (x - resolvent A γ (x - γ • B x)) - γ • B x by abel,
      smul_sub, inv_smul_smul₀ hγ.ne']
  rwa [hid] at hmem

/-- Inclusion characterization of `forwardBackwardOp A B γ x` for maximally monotone $A$ and
$\gamma > 0$: $y = T_{\gamma}(x) \iff \gamma^{-1}(x - y) - B(x) \in A(y)$. -/
theorem IsMaximalMonotone.eq_forwardBackwardOp_iff_mem {A : H → Set H} (hA : IsMaximalMonotone A)
    {B : H → H} {γ : ℝ} (hγ : 0 < γ) {x y : H} :
    y = forwardBackwardOp A B γ x ↔ γ⁻¹ • (x - y) - B x ∈ A y := by
  rw [forwardBackwardOp_apply, hA.eq_resolvent_iff_mem hγ,
    show (x - γ • B x) - y = (x - y) - γ • B x by abel,
    smul_sub, inv_smul_smul₀ hγ.ne']

/-- **Nonexpansiveness of the forward-backward operator**: on a real Hilbert space, if $A$ is
maximally monotone, $B$ is $\beta$-cocoercive with $\beta > 0$, and $0 < \gamma < 2\beta$, then
`forwardBackwardOp A B γ` is $1$-Lipschitz. -/
theorem lipschitzWith_one_forwardBackwardOp {A : H → Set H} {B : H → H} {β γ : ℝ}
    (hA : IsMaximalMonotone A) (hB : IsCocoercive β B)
    (hβ : 0 < β) (hγ0 : 0 < γ) (hγ1 : γ < 2 * β) :
    LipschitzWith 1 (forwardBackwardOp A B γ) :=
  (isAveragedIoc_forwardBackwardOp hA hB hβ hγ0 hγ1.le).lipschitzWith_one

/-- **Step-size variation bound** (norm form): for maximally monotone $A$, arbitrary
$B : H \to H$, and $\gamma_1, \gamma_2 > 0$,
$\|T_{\gamma_1}(x) - T_{\gamma_2}(x)\| \le \frac{|\gamma_1 - \gamma_2|}{\gamma_2}
\|T_{\gamma_2}(x) - x\|$ for every $x \in H$. -/
theorem norm_forwardBackwardOp_sub_le {A : H → Set H} (hA : IsMaximalMonotone A)
    (B : H → H) {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (x : H) :
    ‖forwardBackwardOp A B γ₁ x - forwardBackwardOp A B γ₂ x‖ ≤
      |γ₁ - γ₂| / γ₂ * ‖forwardBackwardOp A B γ₂ x - x‖ := by
  set y₁ : H := forwardBackwardOp A B γ₁ x
  set y₂ : H := forwardBackwardOp A B γ₂ x
  -- Step 1: Cancel `B x` using monotonicity of `A` at the two resolvent inclusions.
  have h1 : γ₁⁻¹ • (x - y₁) - B x ∈ A y₁ := hA.sub_forwardBackwardOp_mem B hγ₁ x
  have h2 : γ₂⁻¹ • (x - y₂) - B x ∈ A y₂ := hA.sub_forwardBackwardOp_mem B hγ₂ x
  have hmono : 0 ≤ ⟪y₁ - y₂, γ₁⁻¹ • (x - y₁) - γ₂⁻¹ • (x - y₂)⟫_ℝ := by
    have h := hA.isSetMonotone h1 h2
    rwa [show (γ₁⁻¹ • (x - y₁) - B x) - (γ₂⁻¹ • (x - y₂) - B x) =
      γ₁⁻¹ • (x - y₁) - γ₂⁻¹ • (x - y₂) by abel] at h
  -- Step 2: Scale by `γ₁ > 0` and rewrite `x - y₁ = -(y₁ - y₂) + (x - y₂)`.
  have hscaled : 0 ≤ ⟪y₁ - y₂, (x - y₁) - (γ₁ / γ₂) • (x - y₂)⟫_ℝ := by
    have hmul := mul_nonneg hγ₁.le hmono
    rw [← real_inner_smul_right, smul_sub, smul_inv_smul₀ hγ₁.ne', smul_smul,
      ← div_eq_mul_inv] at hmul
    exact hmul
  have hid : (x - y₁) - (γ₁ / γ₂) • (x - y₂) =
      -(y₁ - y₂) + ((γ₂ - γ₁) / γ₂) • (x - y₂) := by
    have hcoeff : 1 - γ₁ / γ₂ = (γ₂ - γ₁) / γ₂ := by field_simp [hγ₂.ne']
    rw [show x - y₁ = -(y₁ - y₂) + (x - y₂) by abel, add_sub_assoc,
      show (x - y₂) - (γ₁ / γ₂) • (x - y₂) = (1 - γ₁ / γ₂) • (x - y₂) by
        rw [sub_smul, one_smul],
      hcoeff]
  rw [hid, inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq,
    real_inner_smul_right] at hscaled
  -- Step 3: Bound the cross term by Cauchy–Schwarz and divide by `‖y₁ - y₂‖`.
  have hsq : ‖y₁ - y₂‖ ^ 2 ≤ (γ₂ - γ₁) / γ₂ * ⟪y₁ - y₂, x - y₂⟫_ℝ := by linarith
  have hcs : (γ₂ - γ₁) / γ₂ * ⟪y₁ - y₂, x - y₂⟫_ℝ ≤
      (|γ₁ - γ₂| / γ₂ * ‖y₂ - x‖) * ‖y₁ - y₂‖ := by
    calc
      (γ₂ - γ₁) / γ₂ * ⟪y₁ - y₂, x - y₂⟫_ℝ
          ≤ |(γ₂ - γ₁) / γ₂ * ⟪y₁ - y₂, x - y₂⟫_ℝ| := le_abs_self _
      _ = |(γ₂ - γ₁) / γ₂| * |⟪y₁ - y₂, x - y₂⟫_ℝ| := abs_mul _ _
      _ = (|γ₁ - γ₂| / γ₂) * |⟪y₁ - y₂, x - y₂⟫_ℝ| := by
          rw [abs_div, abs_sub_comm, abs_of_pos hγ₂]
      _ ≤ (|γ₁ - γ₂| / γ₂) * (‖y₁ - y₂‖ * ‖x - y₂‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _)
            (div_nonneg (abs_nonneg _) hγ₂.le)
      _ = (|γ₁ - γ₂| / γ₂ * ‖y₂ - x‖) * ‖y₁ - y₂‖ := by
          rw [norm_sub_rev x y₂]
          ring
  have hprod : ‖y₁ - y₂‖ ^ 2 ≤ (|γ₁ - γ₂| / γ₂ * ‖y₂ - x‖) * ‖y₁ - y₂‖ := hsq.trans hcs
  rcases eq_or_lt_of_le (norm_nonneg (y₁ - y₂)) with hzero | hpos
  · rw [← hzero]
    positivity
  · exact le_of_mul_le_mul_right (by rw [← sq]; exact hprod) hpos

/-- **Step-size variation bound** (distance form): under the hypotheses of
`norm_forwardBackwardOp_sub_le`,
$\mathrm{dist}(T_{\gamma_1}(x), T_{\gamma_2}(x)) \le \frac{|\gamma_1 - \gamma_2|}{\gamma_2}
\mathrm{dist}(T_{\gamma_2}(x), x)$. -/
theorem dist_forwardBackwardOp_le {A : H → Set H} (hA : IsMaximalMonotone A)
    (B : H → H) {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (x : H) :
    dist (forwardBackwardOp A B γ₁ x) (forwardBackwardOp A B γ₂ x) ≤
      |γ₁ - γ₂| / γ₂ * dist (forwardBackwardOp A B γ₂ x) x := by
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_forwardBackwardOp_sub_le hA B hγ₁ hγ₂ x

end ForwardBackwardTheory

/-! ### Non-Vacuity, Sharpness, and Tightness Witnesses -/

section Witnesses

/-- The identity operator on any real inner product space is $1$-cocoercive. -/
theorem isCocoercive_id {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsCocoercive 1 (id : H → H) := by
  rw [isCocoercive_iff]
  intro x y
  simp only [id_eq, one_mul, real_inner_self_eq_norm_sq, le_refl]

/-- The half-identity map $x \mapsto \frac{1}{2} x$ on any real inner product space is
$2$-cocoercive. -/
theorem isCocoercive_half_smul_id {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsCocoercive 2 (fun x : H ↦ (1 / 2 : ℝ) • x) := by
  rw [isCocoercive_iff]
  intro x y
  rw [← smul_sub, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num), mul_pow]
  apply le_of_eq
  ring

/-- Explicit evaluation of `forwardBackwardOp (ofFun id) (fun x ↦ (1 / 2) • x) 1 x = (1 / 4) • x`
on any real Hilbert space. -/
theorem forwardBackwardOp_ofFun_id_half_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x : H) :
    forwardBackwardOp (ofFun (id : H → H)) (fun z : H ↦ (1 / 2 : ℝ) • z) 1 x =
      (1 / 4 : ℝ) • x := by
  symm
  rw [isMaximalMonotone_ofFun_id.eq_forwardBackwardOp_iff_mem zero_lt_one, mem_ofFun_iff, id_eq]
  simp only [inv_one, one_smul]
  rw [show x - (1 / 4 : ℝ) • x - (1 / 2 : ℝ) • x = ((1 : ℝ) - 1 / 4 - 1 / 2) • x by
    rw [sub_smul, sub_smul, one_smul]]
  norm_num

/-- Explicit evaluation of `forwardBackwardOp (ofFun 0) B γ x = x - γ • B x` for any
`B : H → H` and $\gamma > 0$ on a real Hilbert space. -/
theorem forwardBackwardOp_ofFun_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (B : H → H) {γ : ℝ} (hγ : 0 < γ) (x : H) :
    forwardBackwardOp (ofFun (0 : H → H)) B γ x = x - γ • B x := by
  symm
  rw [isMaximalMonotone_zero.eq_forwardBackwardOp_iff_mem hγ, mem_ofFun_iff, Pi.zero_apply]
  rw [show x - (x - γ • B x) = γ • B x by abel, inv_smul_smul₀ hγ.ne', sub_self]

/-- On any nontrivial real inner product space, the forward step
$x \mapsto x - \gamma\,\mathrm{id}(x)$ fails `LipschitzWith 1` whenever $\gamma > 2$ (witnessing
sharpness of $\gamma \le 2\beta$ for `B = id` and $\beta = 1$). -/
theorem not_lipschitzWith_one_id_sub_smul_of_two_lt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] {γ : ℝ} (hγ : 2 < γ) :
    ¬ LipschitzWith 1 (fun x : H ↦ x - γ • x) := by
  intro hL
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hdist := hL.dist_le_mul v 0
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, smul_zero, sub_zero] at hdist
  have hsub : v - γ • v = (1 - γ) • v := by rw [sub_smul, one_smul]
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith)] at hdist
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  nlinarith

/-- Tightness of the step-size variation bound: for $A = \widehat{0}$ and $B = \mathrm{Id}$,
equality holds identically for every $\gamma_1, \gamma_2 > 0$ and every $x \in H$. -/
theorem norm_forwardBackwardOp_sub_eq_ofFun_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (x : H) :
    ‖forwardBackwardOp (ofFun (0 : H → H)) id γ₁ x -
        forwardBackwardOp (ofFun (0 : H → H)) id γ₂ x‖ =
      |γ₁ - γ₂| / γ₂ * ‖forwardBackwardOp (ofFun (0 : H → H)) id γ₂ x - x‖ := by
  rw [forwardBackwardOp_ofFun_zero id hγ₁ x, forwardBackwardOp_ofFun_zero id hγ₂ x]
  have h1 : (x - γ₁ • id x) - (x - γ₂ • id x) = (γ₂ - γ₁) • x := by
    rw [id_eq, sub_smul]
    abel
  have h2 : (x - γ₂ • id x) - x = (-γ₂) • x := by
    rw [id_eq, neg_smul]
    abel
  rw [h1, h2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
    abs_of_pos hγ₂, abs_sub_comm]
  field_simp [hγ₂.ne']

/-- Joint non-vacuity witness on any nontrivial real Hilbert space $H$: for
$A = \widehat{\mathrm{Id}}$, $B(x) = \frac{1}{2} x$, $\beta = 2$, and $\gamma = 1$,
`forwardBackwardOp A B γ` is $(4 / 7)$-averaged, $1$-Lipschitz, explicitly equal to
$\frac{1}{4}\mathrm{Id}$, and has fixed-point and zero set `{0}`. -/
theorem exists_nontrivial_forwardBackwardOp_witness (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (A : H → Set H) (B : H → H),
      IsMaximalMonotone A ∧ IsCocoercive 2 B ∧
        IsAveraged (4 / 7 : ℝ) (forwardBackwardOp A B 1) ∧
        LipschitzWith 1 (forwardBackwardOp A B 1) ∧
        (∃ x : H, x ≠ 0 ∧ forwardBackwardOp A B 1 x = (1 / 4 : ℝ) • x) ∧
        Function.fixedPoints (forwardBackwardOp A B 1) = ({0} : Set H) ∧
        zeroSet (opAdd A (ofFun B)) = ({0} : Set H) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let A : H → Set H := ofFun id
  let B : H → H := fun x ↦ (1 / 2 : ℝ) • x
  have hA : IsMaximalMonotone A := isMaximalMonotone_ofFun_id
  have hB : IsCocoercive 2 B := isCocoercive_half_smul_id
  have havg : IsAveraged (4 / 7 : ℝ) (forwardBackwardOp A B 1) := by
    simpa [show (2 * (2 : ℝ) / (4 * 2 - 1)) = 4 / 7 by norm_num] using
      isAveraged_forwardBackwardOp_of_lt hA hB (by norm_num) zero_lt_one (by norm_num)
  have hlip : LipschitzWith 1 (forwardBackwardOp A B 1) :=
    lipschitzWith_one_forwardBackwardOp hA hB (by norm_num) zero_lt_one (by norm_num)
  have heval : ∀ x : H, forwardBackwardOp A B 1 x = (1 / 4 : ℝ) • x := fun x ↦
    forwardBackwardOp_ofFun_id_half_smul x
  have hfix : Function.fixedPoints (forwardBackwardOp A B 1) = ({0} : Set H) := by
    ext x
    simp only [Function.mem_fixedPoints, Function.IsFixedPt, heval, Set.mem_singleton_iff]
    constructor
    · intro hx
      have h0 : ((3 / 4 : ℝ)) • x = 0 := by
        rw [show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num, sub_smul, one_smul, hx, sub_self]
      exact (smul_eq_zero.mp h0).resolve_left (by norm_num)
    · intro hx
      subst hx
      exact smul_zero _
  have hzer : zeroSet (opAdd A (ofFun B)) = ({0} : Set H) :=
    (zeroSet_opAdd_eq_fixedPoints_forwardBackwardOp hA B zero_lt_one).trans hfix
  exact ⟨A, B, hA, hB, havg, hlip, ⟨v, hv, heval v⟩, hfix, hzer⟩

/-- Sharpness witness for the step-size bound $\gamma < 2\beta$ on any nontrivial real Hilbert
space $H$: taking $A = \widehat{0}$ and $B = \mathrm{Id}$ (which is $1$-cocoercive), at
$\gamma = 2\beta = 2$ the forward-backward operator equals $- \mathrm{Id}$, which is $1$-Lipschitz
yet not $\alpha$-averaged for any $\alpha \in \mathbb{R}$, while for $\gamma = 3 > 2\beta$ it
fails `LipschitzWith 1`. -/
theorem exists_nontrivial_forwardBackward_step_sharpness (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (A : H → Set H) (B : H → H),
      IsMaximalMonotone A ∧ IsCocoercive 1 B ∧
        LipschitzWith 1 (forwardBackwardOp A B 2) ∧
        (∀ α : ℝ, ¬ IsAveraged α (forwardBackwardOp A B 2)) ∧
        ¬ LipschitzWith 1 (forwardBackwardOp A B 3) := by
  let A : H → Set H := ofFun 0
  let B : H → H := id
  have heq2 : forwardBackwardOp A B 2 = fun x : H ↦ -x := by
    ext x
    rw [forwardBackwardOp_ofFun_zero B (by norm_num) x]
    dsimp only [B]
    rw [id_eq, two_smul]
    abel
  have heq3 : forwardBackwardOp A B 3 = fun x : H ↦ x - (3 : ℝ) • x := by
    ext x
    rw [forwardBackwardOp_ofFun_zero B (by norm_num) x]
    rfl
  refine ⟨A, B, isMaximalMonotone_zero, isCocoercive_id, ?_, ?_, ?_⟩
  · rw [heq2]
    exact lipschitzWith_one_neg_id
  · intro α
    rw [heq2]
    exact not_isAveraged_neg_id α
  · rw [heq3]
    exact not_lipschitzWith_one_id_sub_smul_of_two_lt (by norm_num)

end Witnesses

end MonotoneOperator
