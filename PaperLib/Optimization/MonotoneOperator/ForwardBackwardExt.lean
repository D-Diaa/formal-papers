/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import PaperLib.Optimization.MonotoneOperator.QuasiNonexpansive

/-!
# Forward-Backward Splitting for Maximal Monotone and Cocoercive Operators

This module formalizes the classical forward-backward splitting algorithm on a real Hilbert space
$H$ for finding zeros $0 \in (A + B)(x)$ of the sum of a maximally monotone set-valued operator
$A : H \to \mathcal{P}(H)$ and a $\beta$-cocoercive single-valued operator $B : H \to H$
($\beta > 0$), following Bauschke and Combettes (2017):

1. **Averaged operator characterization and composition**:
   - `MonotoneOperator.isAveraged_iff_norm_sub_sq_add_div_le`: quadratic characterization of
     $\alpha$-averagedness for $\alpha \in (0, 1)$.
   - `MonotoneOperator.IsAveraged.comp`: composition of an $\alpha_1$-averaged operator with an
     $\alpha_2$-averaged operator is $\alpha$-averaged with
     $\alpha = (\alpha_1 + \alpha_2 - 2\alpha_1\alpha_2) / (1 - \alpha_1\alpha_2)$.
   - `MonotoneOperator.norm_sub_smul_sub_le_of_isCocoercive` and
     `MonotoneOperator.isAveraged_id_sub_smul_of_isCocoercive`: for $\beta > 0$ and
     $\gamma \in (0, 2\beta)$, the forward step $I - \gamma B$ is $(\gamma / (2\beta))$-averaged.
2. **Forward-backward operator and iteration**:
   - `MonotoneOperator.forwardBackwardStep`: $T = J_{\gamma A} \circ (I - \gamma B)$, with
     fixed-point identification $\mathrm{Fix}(T) = \mathrm{zer}(A + B)$, averagedness parameter
     $\alpha = 2\beta / (4\beta - \gamma)$, one-step cocoercive descent inequality, and
     constancy of $B$ on $\mathrm{zer}(A + B)$.
   - `MonotoneOperator.forwardBackwardSeq`: relaxed Krasnosel'skii–Mann sequence
     $x_{n+1} = (1 - \lambda_n) x_n + \lambda_n T(x_n)$.
3. **Convergence theorems**:
   - Fejér monotonicity of $(x_n)$ with respect to $\mathrm{zer}(A + B)$, asymptotic regularity
     $x_n - T(x_n) \to 0$, strong convergence $B(x_n) \to B(z)$ for any
     $z \in \mathrm{zer}(A + B)$,
     and weak convergence of $(x_n)$ to a unique zero $x^* \in \mathrm{zer}(A + B)$ for step sizes
     $\gamma \in (0, 2\beta)$ and relaxation parameters $\lambda_n \in [0, 2 - \gamma / (2\beta)]$
     satisfying $\sum_{n=0}^\infty \lambda_n (2 - \gamma / (2\beta) - \lambda_n) = \infty$,
     together with the unrelaxed ($\lambda_n \equiv 1$) and interior-subinterval specializations.
4. **Non-vacuity and sharpness witnesses**:
   - Nontrivial convergent witness for $A = N_{\{c\}}$ and $B = \mathrm{id}$ ($c \ne 0$).
   - Boundary oscillation counterexample at $\gamma = 2\beta$ ($A = 0$, $B = \mathrm{id}$,
     $\beta = 1$, $\gamma = 2$, $\lambda_n \equiv 1$) and divergence-condition counterexample at
     $\lambda_n \equiv 0$.

## Main declarations

- `MonotoneOperator.isAveraged_iff_norm_sub_sq_add_div_le`, `MonotoneOperator.IsAveraged.comp`,
  `MonotoneOperator.norm_sub_smul_sub_le_of_isCocoercive`,
  `MonotoneOperator.isAveraged_id_sub_smul_of_isCocoercive`
- `MonotoneOperator.forwardBackwardStep`, `MonotoneOperator.forwardBackwardStep_def`,
  `MonotoneOperator.forwardBackwardStep_apply`
- `MonotoneOperator.forwardBackwardSeq`, `MonotoneOperator.forwardBackwardSeq_def`,
  `MonotoneOperator.forwardBackwardSeq_zero`, `MonotoneOperator.forwardBackwardSeq_succ`,
  `MonotoneOperator.forwardBackwardSeq_const_one_succ`
- `MonotoneOperator.isFixedPt_forwardBackwardStep_iff`,
  `MonotoneOperator.fixedPoints_forwardBackwardStep`,
  `MonotoneOperator.isAveraged_forwardBackwardStep`,
  `MonotoneOperator.norm_forwardBackwardStep_sub_sq_le`,
  `MonotoneOperator.eq_of_isCocoercive_mem_zeroSet`
- `MonotoneOperator.isFejerMonotone_forwardBackwardSeq`,
  `MonotoneOperator.tendsto_sub_forwardBackwardStep_zero`,
  `MonotoneOperator.tendsto_cocoercive_forwardBackwardSeq`,
  `MonotoneOperator.existsUnique_tendsto_toWeakSpace_forwardBackwardSeq`,
  `MonotoneOperator.existsUnique_tendsto_forwardBackwardSeq_and_cocoercive`,
  `MonotoneOperator.existsUnique_tendsto_toWeakSpace_forwardBackwardSeq_const_one`,
  `MonotoneOperator.tendsto_cocoercive_forwardBackwardSeq_const_one`,
  `MonotoneOperator.existsUnique_tendsto_toWeakSpace_forwardBackwardSeq_of_mem_Icc`
- `MonotoneOperator.exists_nontrivial_forwardBackwardSeq_convergent`,
  `MonotoneOperator.exists_not_tendsto_toWeakSpace_forwardBackwardSeq_at_boundary`,
  `MonotoneOperator.exists_not_tendsto_toWeakSpace_forwardBackwardSeq_of_summable`
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace MonotoneOperator

/-! ### Averaged Operator Characterization, Composition, and Cocoercive Forward Steps -/

section AveragedOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_le_of_sq_le_sq {G : Type*} [SeminormedAddCommGroup G] {u v : G}
    (h : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2) : ‖u‖ ≤ ‖v‖ := by
  have habs := sq_le_sq.mp h
  rwa [abs_of_nonneg (norm_nonneg u), abs_of_nonneg (norm_nonneg v)] at habs

/-- Norm-square characterization of $\alpha$-averaged operators for $\alpha \in (0, 1)$:
$T$ is $\alpha$-averaged if and only if
$\|T(x) - T(y)\|^2 + \frac{1 - \alpha}{\alpha} \|(x - T(x)) - (y - T(y))\|^2 \le \|x - y\|^2$
for all $x, y \in H$. -/
private theorem isAveraged_iff_norm_sub_sq_add_div_le {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {T : H → H} :
    IsAveraged α T ↔
      ∀ x y : H, ‖T x - T y‖ ^ 2 + (1 - α) / α * ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  refine ⟨fun hT x y ↦ hT.norm_sub_sq_add_div_le x y, fun h ↦ ?_⟩
  refine isAveraged_iff.mpr ⟨hα, fun x ↦ (1 - α⁻¹) • x + α⁻¹ • T x, ?_, fun x ↦ ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    refine norm_le_of_sq_le_sq ?_
    have hsub : ((1 - α⁻¹) • x + α⁻¹ • T x) - ((1 - α⁻¹) • y + α⁻¹ • T y) =
        (1 - α⁻¹) • (x - y) + α⁻¹ • (T x - T y) := by
      rw [smul_sub, smul_sub]
      abel
    have hdiff : (x - y) - (T x - T y) = (x - T x) - (y - T y) := by abel
    have hα0 : α ≠ 0 := hα.1.ne'
    have hid : (1 - α⁻¹) * ‖x - y‖ ^ 2 + α⁻¹ * ‖T x - T y‖ ^ 2 -
          α⁻¹ * (1 - α⁻¹) * ‖(x - T x) - (y - T y)‖ ^ 2 =
        ‖x - y‖ ^ 2 + α⁻¹ * (‖T x - T y‖ ^ 2 +
          (1 - α) / α * ‖(x - T x) - (y - T y)‖ ^ 2 - ‖x - y‖ ^ 2) := by
      field_simp [hα0]
      ring
    rw [hsub, norm_one_sub_smul_add_smul_sq, hdiff, hid]
    have hneg : ‖T x - T y‖ ^ 2 + (1 - α) / α * ‖(x - T x) - (y - T y)‖ ^ 2 - ‖x - y‖ ^ 2 ≤ 0 :=
      sub_nonpos.mpr (h x y)
    have hmul : α⁻¹ * (‖T x - T y‖ ^ 2 +
        (1 - α) / α * ‖(x - T x) - (y - T y)‖ ^ 2 - ‖x - y‖ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hα.1.le) hneg
    linarith
  · have hα0 : α ≠ 0 := hα.1.ne'
    have hc1 : (1 - α) + α * (1 - α⁻¹) = 0 := by
      field_simp [hα0]
      ring
    have hc2 : α * α⁻¹ = 1 := mul_inv_cancel₀ hα0
    rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, hc1, zero_smul, zero_add, hc2,
      one_smul]

private lemma harmonic_mul_norm_add_sq_le {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (u v : H) :
    (c₁ * c₂) / (c₁ + c₂) * ‖u + v‖ ^ 2 ≤ c₁ * ‖u‖ ^ 2 + c₂ * ‖v‖ ^ 2 := by
  have hcsum : 0 < c₁ + c₂ := add_pos hc₁ hc₂
  rw [div_mul_eq_mul_div, div_le_iff₀ hcsum]
  have hsq : 0 ≤ ‖c₁ • u - c₂ • v‖ ^ 2 := sq_nonneg _
  have hexp1 : ‖c₁ • u - c₂ • v‖ ^ 2 =
      c₁ ^ 2 * ‖u‖ ^ 2 - 2 * c₁ * c₂ * ⟪u, v⟫_ℝ + c₂ ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real (c₁ • u) (c₂ • v), norm_smul, norm_smul, Real.norm_of_nonneg hc₁.le,
      Real.norm_of_nonneg hc₂.le, real_inner_smul_left, real_inner_smul_right]
    ring
  have hexp2 : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := norm_add_sq_real u v
  rw [hexp2]
  nlinarith

/-- Composition of averaged operators: if $T_1$ is $\alpha_1$-averaged and $T_2$ is
$\alpha_2$-averaged, then $T_1 \circ T_2$ is $\alpha$-averaged with
$\alpha = (\alpha_1 + \alpha_2 - 2\alpha_1\alpha_2) / (1 - \alpha_1\alpha_2) \in (0, 1)$. -/
theorem IsAveraged.comp {α₁ α₂ : ℝ} {T₁ T₂ : H → H}
    (h₁ : IsAveraged α₁ T₁) (h₂ : IsAveraged α₂ T₂) :
    IsAveraged ((α₁ + α₂ - 2 * α₁ * α₂) / (1 - α₁ * α₂)) (T₁ ∘ T₂) := by
  have h10 : 0 < α₁ := h₁.1.1
  have h11 : α₁ < 1 := h₁.1.2
  have h20 : 0 < α₂ := h₂.1.1
  have h21 : α₂ < 1 := h₂.1.2
  have hden : 0 < 1 - α₁ * α₂ := by nlinarith
  have hnum : 0 < α₁ + α₂ - 2 * α₁ * α₂ := by nlinarith
  have hlt : α₁ + α₂ - 2 * α₁ * α₂ < 1 - α₁ * α₂ := by nlinarith
  have hα : (α₁ + α₂ - 2 * α₁ * α₂) / (1 - α₁ * α₂) ∈ Set.Ioo 0 1 :=
    ⟨div_pos hnum hden, (div_lt_one hden).mpr hlt⟩
  rw [isAveraged_iff_norm_sub_sq_add_div_le hα]
  intro x y
  set α := (α₁ + α₂ - 2 * α₁ * α₂) / (1 - α₁ * α₂)
  set c₁ := (1 - α₁) / α₁
  set c₂ := (1 - α₂) / α₂
  have hc₁ : 0 < c₁ := div_pos (sub_pos.mpr h11) h10
  have hc₂ : 0 < c₂ := div_pos (sub_pos.mpr h21) h20
  have hc_eq : (1 - α) / α = (c₁ * c₂) / (c₁ + c₂) := by
    have hc_sum : c₁ + c₂ = (α₁ + α₂ - 2 * α₁ * α₂) / (α₁ * α₂) := by
      dsimp only [c₁, c₂]
      field_simp [h10.ne', h20.ne']
      ring
    rw [hc_sum]
    dsimp only [α, c₁, c₂]
    rw [div_eq_div_iff (div_ne_zero hnum.ne' hden.ne')
      (div_ne_zero hnum.ne' (mul_ne_zero h10.ne' h20.ne'))]
    field_simp [h10.ne', h20.ne', hden.ne', hnum.ne']
    ring
  set u : H := (T₂ x - T₁ (T₂ x)) - (T₂ y - T₁ (T₂ y))
  set v : H := (x - T₂ x) - (y - T₂ y)
  have huv : (x - (T₁ ∘ T₂) x) - (y - (T₁ ∘ T₂) y) = u + v := by
    simp only [Function.comp_apply, u, v]
    abel
  have hT₁ := h₁.norm_sub_sq_add_div_le (T₂ x) (T₂ y)
  have hT₂ := h₂.norm_sub_sq_add_div_le x y
  have hharm := harmonic_mul_norm_add_sq_le hc₁ hc₂ u v
  rw [hc_eq, huv]
  change ‖T₁ (T₂ x) - T₁ (T₂ y)‖ ^ 2 + (c₁ * c₂) / (c₁ + c₂) * ‖u + v‖ ^ 2 ≤ ‖x - y‖ ^ 2
  linarith

/-- Squared-norm expansion bound for a forward step $I - \gamma B$ of a $\beta$-cocoercive
operator $B$ with $\gamma \ge 0$:
$\|(x - \gamma B(x)) - (y - \gamma B(y))\|^2 \le \|x - y\|^2 - \gamma(2\beta - \gamma)\|B(x) -
B(y)\|^2$. -/
theorem norm_sub_smul_sub_le_of_isCocoercive {β : ℝ} {B : H → H} (hB : IsCocoercive β B)
    {γ : ℝ} (hγ : 0 ≤ γ) (x y : H) :
    ‖(x - γ • B x) - (y - γ • B y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 - γ * (2 * β - γ) * ‖B x - B y‖ ^ 2 := by
  have hdiff : (x - γ • B x) - (y - γ • B y) = (x - y) - γ • (B x - B y) := by
    rw [smul_sub]
    abel
  have hexp : ‖(x - y) - γ • (B x - B y)‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * γ * ⟪B x - B y, x - y⟫_ℝ + γ ^ 2 * ‖B x - B y‖ ^ 2 := by
    rw [norm_sub_sq_real (x - y) (γ • (B x - B y)), norm_smul, Real.norm_of_nonneg hγ,
      real_inner_smul_right, real_inner_comm (x - y) (B x - B y)]
    ring
  have hmul : 2 * γ * (β * ‖B x - B y‖ ^ 2) ≤ 2 * γ * ⟪B x - B y, x - y⟫_ℝ :=
    mul_le_mul_of_nonneg_left (hB x y) (by linarith)
  rw [hdiff, hexp]
  linarith

/-- For a $\beta$-cocoercive operator $B$ ($\beta > 0$) and step size $\gamma \in (0, 2\beta)$,
the forward operator $x \mapsto x - \gamma B(x)$ is $(\gamma / (2\beta))$-averaged. -/
private theorem isAveraged_id_sub_smul_of_isCocoercive {β : ℝ} (hβ : 0 < β) {B : H → H}
    (hB : IsCocoercive β B) {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (2 * β)) :
    IsAveraged (γ / (2 * β)) (fun x ↦ x - γ • B x) := by
  have hα : γ / (2 * β) ∈ Set.Ioo 0 1 :=
    ⟨div_pos hγ.1 (by linarith), (div_lt_one (by linarith)).mpr hγ.2⟩
  rw [isAveraged_iff_norm_sub_sq_add_div_le hα]
  intro x y
  have hsub : (x - (x - γ • B x)) - (y - (y - γ • B y)) = γ • (B x - B y) := by
    rw [smul_sub]
    abel
  have hcoeff : (1 - γ / (2 * β)) / (γ / (2 * β)) * ‖γ • (B x - B y)‖ ^ 2 =
      γ * (2 * β - γ) * ‖B x - B y‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hγ.1.le, mul_pow]
    field_simp [hβ.ne', hγ.1.ne']
  rw [hsub, hcoeff]
  linarith [norm_sub_smul_sub_le_of_isCocoercive hB hγ.1.le x y]

end AveragedOperators

/-! ### Forward-Backward Operator, Sequence, and Fundamental Properties -/

section ForwardBackwardDefs

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- The forward-backward splitting operator $T_{\gamma} = J_{\gamma A} \circ (I - \gamma B)$,
mapping $x \mapsto \mathrm{resolvent}\, A\, \gamma\, (x - \gamma B(x))$. -/
noncomputable def forwardBackwardStep (A : H → Set H) (B : H → H) (γ : ℝ) (x : H) : H :=
  resolvent A γ (x - γ • B x)

/-- Definitional unfolding of `MonotoneOperator.forwardBackwardStep`. -/
theorem forwardBackwardStep_def (A : H → Set H) (B : H → H) (γ : ℝ) :
    forwardBackwardStep A B γ = fun x ↦ resolvent A γ (x - γ • B x) := by
  rfl

/-- Pointwise evaluation formula for `MonotoneOperator.forwardBackwardStep`. -/
@[simp, grind =]
theorem forwardBackwardStep_apply (A : H → Set H) (B : H → H) (γ : ℝ) (x : H) :
    forwardBackwardStep A B γ x = resolvent A γ (x - γ • B x) := by
  rfl

/-- The relaxed forward-backward splitting sequence
$x_{n+1} = (1 - \lambda_n) x_n + \lambda_n J_{\gamma A}(x_n - \gamma B(x_n))$, defined as the
Krasnosel'skii–Mann iteration of `forwardBackwardStep A B γ`. -/
noncomputable def forwardBackwardSeq (A : H → Set H) (B : H → H) (γ : ℝ) (lam : ℕ → ℝ)
    (x₀ : H) : ℕ → H :=
  krasnoselskiiMann (forwardBackwardStep A B γ) lam x₀

/-- Definitional unfolding of `MonotoneOperator.forwardBackwardSeq`. -/
theorem forwardBackwardSeq_def (A : H → Set H) (B : H → H) (γ : ℝ) (lam : ℕ → ℝ) (x₀ : H) :
    forwardBackwardSeq A B γ lam x₀ = krasnoselskiiMann (forwardBackwardStep A B γ) lam x₀ := by
  rfl

/-- Initial value of `MonotoneOperator.forwardBackwardSeq` at index `0`. -/
@[simp, grind =]
theorem forwardBackwardSeq_zero (A : H → Set H) (B : H → H) (γ : ℝ) (lam : ℕ → ℝ) (x₀ : H) :
    forwardBackwardSeq A B γ lam x₀ 0 = x₀ := by
  rfl

/-- Recursive step of `MonotoneOperator.forwardBackwardSeq` at index `n + 1`. -/
@[simp, grind =]
theorem forwardBackwardSeq_succ (A : H → Set H) (B : H → H) (γ : ℝ) (lam : ℕ → ℝ) (x₀ : H)
    (n : ℕ) :
    forwardBackwardSeq A B γ lam x₀ (n + 1) =
      (1 - lam n) • forwardBackwardSeq A B γ lam x₀ n +
        lam n • forwardBackwardStep A B γ (forwardBackwardSeq A B γ lam x₀ n) := by
  rfl

/-- Unrelaxed ($\lambda_n \equiv 1$) step formula for `MonotoneOperator.forwardBackwardSeq`. -/
theorem forwardBackwardSeq_const_one_succ (A : H → Set H) (B : H → H) (γ : ℝ) (x₀ : H) (n : ℕ) :
    forwardBackwardSeq A B γ (fun _ ↦ 1) x₀ (n + 1) =
      resolvent A γ
        (forwardBackwardSeq A B γ (fun _ ↦ 1) x₀ n -
          γ • B (forwardBackwardSeq A B γ (fun _ ↦ 1) x₀ n)) := by
  simp [forwardBackwardSeq_succ]

end ForwardBackwardDefs

section ForwardBackwardProperties

private lemma mem_zeroSet_opAdd_ofFun_iff {H : Type*} [AddCommGroup H] {A : H → Set H}
    {B : H → H} {x : H} :
    x ∈ zeroSet (opAdd A (ofFun B)) ↔ -B x ∈ A x := by
  simp only [mem_zeroSet_iff, mem_opAdd_iff, mem_ofFun_iff]
  constructor
  · rintro ⟨u, hu, v, rfl, huv⟩
    rwa [eq_neg_of_add_eq_zero_left huv] at hu
  · intro hmem
    exact ⟨-B x, hmem, B x, rfl, neg_add_cancel (B x)⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If $A$ is set-monotone and $B$ is $\beta$-cocoercive ($\beta > 0$), then $B$ is constant on
$\mathrm{zer}(A + B)$. -/
theorem eq_of_isCocoercive_mem_zeroSet {A : H → Set H} (hA : IsSetMonotone A)
    {β : ℝ} (hβ : 0 < β) {B : H → H} (hB : IsCocoercive β B)
    {z₁ z₂ : H} (hz₁ : z₁ ∈ zeroSet (opAdd A (ofFun B)))
    (hz₂ : z₂ ∈ zeroSet (opAdd A (ofFun B))) :
    B z₁ = B z₂ := by
  have h1 : -B z₁ ∈ A z₁ := mem_zeroSet_opAdd_ofFun_iff.mp hz₁
  have h2 : -B z₂ ∈ A z₂ := mem_zeroSet_opAdd_ofFun_iff.mp hz₂
  have hmono : 0 ≤ ⟪z₁ - z₂, -B z₁ - (-B z₂)⟫_ℝ := hA h1 h2
  have hneg : ⟪B z₁ - B z₂, z₁ - z₂⟫_ℝ ≤ 0 := by
    rw [show -B z₁ - (-B z₂) = -(B z₁ - B z₂) by abel, inner_neg_right, real_inner_comm] at hmono
    linarith
  have hsq : β * ‖B z₁ - B z₂‖ ^ 2 ≤ 0 := (hB z₁ z₂).trans hneg
  have hle0 : ‖B z₁ - B z₂‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖B z₁ - B z₂‖]))

variable [CompleteSpace H]

/-- Fixed points of the forward-backward operator $T_\gamma = J_{\gamma A} \circ (I - \gamma B)$
($\gamma > 0$) are precisely the zeros of $A + B$. -/
theorem isFixedPt_forwardBackwardStep_iff {A : H → Set H} (hA : IsMaximalMonotone A)
    {B : H → H} {γ : ℝ} (hγ : 0 < γ) {x : H} :
    Function.IsFixedPt (forwardBackwardStep A B γ) x ↔ x ∈ zeroSet (opAdd A (ofFun B)) := by
  change forwardBackwardStep A B γ x = x ↔ x ∈ zeroSet (opAdd A (ofFun B))
  rw [forwardBackwardStep_apply, eq_comm, hA.eq_resolvent_iff_mem hγ, mem_zeroSet_opAdd_ofFun_iff]
  have hid : γ⁻¹ • (x - γ • B x - x) = -B x := by
    rw [sub_sub_cancel_left, smul_neg, inv_smul_smul₀ hγ.ne']
  rw [hid]

/-- For maximally monotone $A$ and $\gamma > 0$,
$\mathrm{Fix}(J_{\gamma A} \circ (I - \gamma B)) = \mathrm{zer}(A + B)$. -/
theorem fixedPoints_forwardBackwardStep {A : H → Set H} (hA : IsMaximalMonotone A)
    {B : H → H} {γ : ℝ} (hγ : 0 < γ) :
    Function.fixedPoints (forwardBackwardStep A B γ) = zeroSet (opAdd A (ofFun B)) :=
  Set.ext fun _ ↦ isFixedPt_forwardBackwardStep_iff hA hγ

/-- If $A$ is maximally monotone, $B$ is $\beta$-cocoercive ($\beta > 0$), and
$\gamma \in (0, 2\beta)$, then $T_\gamma = J_{\gamma A} \circ (I - \gamma B)$ is
$\frac{2\beta}{4\beta - \gamma}$-averaged. -/
theorem isAveraged_forwardBackwardStep {A : H → Set H} (hA : IsMaximalMonotone A)
    {β : ℝ} (hβ : 0 < β) {B : H → H} (hB : IsCocoercive β B)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (2 * β)) :
    IsAveraged (2 * β / (4 * β - γ)) (forwardBackwardStep A B γ) := by
  have hres : IsAveraged (1 / 2 : ℝ) (resolvent A γ) :=
    isFirmlyNonexpansive_iff_isAveraged_one_half.mp (hA.isFirmlyNonexpansive_resolvent hγ.1)
  have hfwd : IsAveraged (γ / (2 * β)) (fun x ↦ x - γ • B x) :=
    isAveraged_id_sub_smul_of_isCocoercive hβ hB hγ
  have hcomp := IsAveraged.comp hres hfwd
  have hden : 4 * β - γ ≠ 0 := by linarith [hγ.2]
  have hα : ((1 / 2 : ℝ) + γ / (2 * β) - 2 * (1 / 2 : ℝ) * (γ / (2 * β))) /
      (1 - (1 / 2 : ℝ) * (γ / (2 * β))) = 2 * β / (4 * β - γ) := by
    field_simp [hβ.ne']
    ring
  rw [hα] at hcomp
  simpa only [forwardBackwardStep_def, Function.comp_def] using hcomp

/-- One-step fundamental descent inequality for `forwardBackwardStep`: for every
$z \in \mathrm{zer}(A + B)$ and $x \in H$,
$\|T_\gamma x - z\|^2 + \gamma(2\beta - \gamma)\|B x - B z\|^2 +
\|x - T_\gamma x - \gamma(B x - B z)\|^2 \le \|x - z\|^2$. -/
theorem norm_forwardBackwardStep_sub_sq_le {A : H → Set H} (hA : IsMaximalMonotone A)
    {β : ℝ} {B : H → H} (hB : IsCocoercive β B) {γ : ℝ} (hγ : 0 < γ)
    (x : H) {z : H} (hz : z ∈ zeroSet (opAdd A (ofFun B))) :
    ‖forwardBackwardStep A B γ x - z‖ ^ 2 + γ * (2 * β - γ) * ‖B x - B z‖ ^ 2 +
        ‖x - forwardBackwardStep A B γ x - γ • (B x - B z)‖ ^ 2 ≤
      ‖x - z‖ ^ 2 := by
  set y := forwardBackwardStep A B γ x
  have hy_mem : γ⁻¹ • ((x - γ • B x) - y) ∈ A y := by
    simpa only [y, forwardBackwardStep_apply] using hA.sub_resolvent_mem hγ (x - γ • B x)
  have hz_mem : -B z ∈ A z := mem_zeroSet_opAdd_ofFun_iff.mp hz
  have hmono : 0 ≤ ⟪y - z, γ⁻¹ • ((x - γ • B x) - y) - (-B z)⟫_ℝ :=
    hA.isSetMonotone hy_mem hz_mem
  have hrew : γ⁻¹ • ((x - γ • B x) - y) - (-B z) = γ⁻¹ • (x - y - γ • (B x - B z)) := by
    rw [sub_neg_eq_add, smul_sub, smul_sub, smul_sub, smul_sub, smul_smul,
      inv_mul_cancel₀ hγ.ne', one_smul, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]
    module
  rw [hrew, real_inner_smul_right] at hmono
  have hinner : 0 ≤ ⟪y - z, x - y - γ • (B x - B z)⟫_ℝ :=
    nonneg_of_mul_nonneg_right hmono (inv_pos.mpr hγ)
  set u : H := y - z
  set v : H := x - y - γ • (B x - B z)
  have huv : u + v = (x - γ • B x) - (z - γ • B z) := by
    simp only [u, v, smul_sub]
    abel
  have hsq_le : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ ‖(x - γ • B x) - (z - γ • B z)‖ ^ 2 := by
    rw [← huv, norm_add_sq_real u v]
    linarith
  have hfwd := norm_sub_smul_sub_le_of_isCocoercive hB hγ.le x z
  change ‖u‖ ^ 2 + γ * (2 * β - γ) * ‖B x - B z‖ ^ 2 + ‖v‖ ^ 2 ≤ ‖x - z‖ ^ 2
  linarith

end ForwardBackwardProperties

/-! ### Forward-Backward Convergence Theorem -/

section ForwardBackwardConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma krasnoselskiiMann_eq_of_averaged_rep {α : ℝ} {T N : H → H}
    (hTN : ∀ x : H, T x = (1 - α) • x + α • N x) (lam : ℕ → ℝ) (x₀ : H) :
    krasnoselskiiMann T lam x₀ = krasnoselskiiMann N (fun n ↦ α * lam n) x₀ := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [krasnoselskiiMann_succ, ih, hTN]
    have h1 : 1 - lam n + lam n * (1 - α) = 1 - α * lam n := by ring
    have h2 : lam n * α = α * lam n := by ring
    rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, h1, h2]

private lemma fixedPoints_eq_of_averaged_rep {α : ℝ} (hα : α ≠ 0) {T N : H → H}
    (hTN : ∀ x : H, T x = (1 - α) • x + α • N x) :
    Function.fixedPoints N = Function.fixedPoints T := by
  ext x
  simp only [Function.mem_fixedPoints_iff]
  constructor
  · intro hx
    rw [hTN x, hx, ← add_smul, sub_add_cancel, one_smul]
  · intro hx
    have hdiff : α • (N x - x) = 0 := by
      have h1 : (1 - α) • x + α • N x = x := (hTN x).symm.trans hx
      have h2 : α • N x = α • x := by
        calc α • N x = ((1 - α) • x + α • N x) - (1 - α) • x := by abel
          _ = x - (1 - α) • x := by rw [h1]
          _ = α • x := by rw [sub_smul, one_smul, sub_sub_cancel]
      rw [smul_sub, h2, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left hα)

private lemma fb_alpha_pos {β γ : ℝ} (hβ : 0 < β) (hγ : γ ∈ Set.Ioo 0 (2 * β)) :
    0 < 2 * β / (4 * β - γ) :=
  div_pos (by linarith) (by linarith [hγ.2])

private lemma fb_alpha_mul_upper {β γ : ℝ} (hβ : 0 < β) (hγ : γ ∈ Set.Ioo 0 (2 * β)) :
    2 * β / (4 * β - γ) * (2 - γ / (2 * β)) = 1 := by
  have h1 : 2 - γ / (2 * β) = (4 * β - γ) / (2 * β) := by
    field_simp [hβ.ne']
    ring
  have hden : 4 * β - γ ≠ 0 := by linarith [hγ.2]
  rw [h1, div_mul_div_cancel₀ hden, div_self (by positivity)]

private lemma fb_alpha_mul_weight {β γ : ℝ} (hβ : 0 < β) (hγ : γ ∈ Set.Ioo 0 (2 * β)) (t : ℝ) :
    (2 * β / (4 * β - γ) * t) * (1 - 2 * β / (4 * β - γ) * t) =
      (2 * β / (4 * β - γ)) ^ 2 * (t * (2 - γ / (2 * β) - t)) := by
  have h1 : 2 - γ / (2 * β) - t = (4 * β - γ) / (2 * β) - t := by
    field_simp [hβ.ne']
    ring
  have hden : 4 * β - γ ≠ 0 := by linarith [hγ.2]
  rw [h1]
  have h2 : 1 - 2 * β / (4 * β - γ) * t =
      2 * β / (4 * β - γ) * ((4 * β - γ) / (2 * β) - t) := by
    rw [mul_sub, div_mul_div_cancel₀ hden, div_self (by positivity)]
  rw [h2]
  ring

variable [CompleteSpace H]

/-- Fejér monotonicity of the forward-backward sequence with respect to $\mathrm{zer}(A + B)$
when $\gamma \in (0, 2\beta)$ and $\lambda_n \in [0, 2 - \gamma / (2\beta)]$. -/
theorem isFejerMonotone_forwardBackwardSeq {A : H → Set H} (hA : IsMaximalMonotone A)
    {β : ℝ} (hβ : 0 < β) {B : H → H} (hB : IsCocoercive β B)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (2 * β)) {lam : ℕ → ℝ}
    (hlam_mem : ∀ n, lam n ∈ Set.Icc 0 (2 - γ / (2 * β))) (x₀ : H) :
    Metric.IsFejerMonotone (zeroSet (opAdd A (ofFun B))) (forwardBackwardSeq A B γ lam x₀) := by
  set α := 2 * β / (4 * β - γ)
  obtain ⟨⟨hα0, -⟩, N, hN, hTN⟩ :=
    isAveraged_iff.mp (isAveraged_forwardBackwardStep hA hβ hB hγ)
  have hμ0 : ∀ n, 0 ≤ α * lam n := fun n ↦ mul_nonneg hα0.le (hlam_mem n).1
  have hμ1 : ∀ n, α * lam n ≤ 1 := fun n ↦ by
    calc α * lam n ≤ α * (2 - γ / (2 * β)) :=
          mul_le_mul_of_nonneg_left (hlam_mem n).2 hα0.le
      _ = 1 := fb_alpha_mul_upper hβ hγ
  have hfejer := isFejerMonotone_fixedPoints_krasnoselskiiMann hN hμ0 hμ1 x₀
  rw [fixedPoints_eq_of_averaged_rep hα0.ne' hTN,
    fixedPoints_forwardBackwardStep hA hγ.1] at hfejer
  rwa [forwardBackwardSeq_def, krasnoselskiiMann_eq_of_averaged_rep hTN lam x₀]

/-- Asymptotic regularity of forward-backward splitting:
$x_n - T_\gamma(x_n) \to 0$ strongly when $\gamma \in (0, 2\beta)$,
$\lambda_n \in [0, 2 - \gamma / (2\beta)]$,
$\sum_{n=0}^\infty \lambda_n(2 - \gamma / (2\beta) - \lambda_n) = \infty$, and
$\mathrm{zer}(A + B) \ne \emptyset$. -/
theorem tendsto_sub_forwardBackwardStep_zero {A : H → Set H} (hA : IsMaximalMonotone A)
    {β : ℝ} (hβ : 0 < β) {B : H → H} (hB : IsCocoercive β B)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (2 * β)) (hzer : (zeroSet (opAdd A (ofFun B))).Nonempty)
    {lam : ℕ → ℝ} (hlam_mem : ∀ n, lam n ∈ Set.Icc 0 (2 - γ / (2 * β)))
    (hlam_div : ¬ Summable (fun n ↦ lam n * (2 - γ / (2 * β) - lam n))) (x₀ : H) :
    Tendsto (fun n ↦ forwardBackwardSeq A B γ lam x₀ n -
        forwardBackwardStep A B γ (forwardBackwardSeq A B γ lam x₀ n))
      atTop (𝓝 0) := by
  set α := 2 * β / (4 * β - γ)
  obtain ⟨⟨hα0, -⟩, N, hN, hTN⟩ :=
    isAveraged_iff.mp (isAveraged_forwardBackwardStep hA hβ hB hγ)
  have hμ0 : ∀ n, 0 ≤ α * lam n := fun n ↦ mul_nonneg hα0.le (hlam_mem n).1
  have hμ1 : ∀ n, α * lam n ≤ 1 := fun n ↦ by
    calc α * lam n ≤ α * (2 - γ / (2 * β)) :=
          mul_le_mul_of_nonneg_left (hlam_mem n).2 hα0.le
      _ = 1 := fb_alpha_mul_upper hβ hγ
  have hdivN : ¬ Summable (fun n ↦ (α * lam n) * (1 - α * lam n)) := by
    have hfun : (fun n ↦ (α * lam n) * (1 - α * lam n)) =
        fun n ↦ α ^ 2 * (lam n * (2 - γ / (2 * β) - lam n)) :=
      funext fun n ↦ fb_alpha_mul_weight hβ hγ (lam n)
    rw [hfun]
    intro hsum
    let invSq : ℝ := (α ^ 2)⁻¹
    have hmul : Summable (fun n ↦ lam n * (2 - γ / (2 * β) - lam n)) := by
      have h1 := hsum.mul_left invSq
      refine h1.congr fun n ↦ ?_
      dsimp only [invSq]
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hα0.ne'), one_mul]
    exact hlam_div hmul
  have hfixN : (Function.fixedPoints N).Nonempty := by
    rw [fixedPoints_eq_of_averaged_rep hα0.ne' hTN, fixedPoints_forwardBackwardStep hA hγ.1]
    exact hzer
  have hlimN := tendsto_sub_krasnoselskiiMann_zero hN hμ0 hμ1 hdivN x₀ hfixN
  have hrew : ∀ n, forwardBackwardSeq A B γ lam x₀ n -
      forwardBackwardStep A B γ (forwardBackwardSeq A B γ lam x₀ n) =
      α • (krasnoselskiiMann N (fun k ↦ α * lam k) x₀ n -
        N (krasnoselskiiMann N (fun k ↦ α * lam k) x₀ n)) := fun n ↦ by
    have hseq := congrFun (krasnoselskiiMann_eq_of_averaged_rep hTN lam x₀) n
    rw [forwardBackwardSeq_def, hseq, hTN]
    rw [smul_sub, sub_smul, one_smul]
    abel
  have hlim_smul : Tendsto (fun n ↦ α • (krasnoselskiiMann N (fun k ↦ α * lam k) x₀ n -
      N (krasnoselskiiMann N (fun k ↦ α * lam k) x₀ n))) atTop (𝓝 0) := by
    simpa only [smul_zero] using hlimN.const_smul α
  exact hlim_smul.congr fun n ↦ (hrew n).symm

/-- Strong convergence of the cocoercive term along forward-backward iterates: for every
$z \in \mathrm{zer}(A + B)$, $B(x_n) \to B(z)$ strongly. -/
theorem tendsto_cocoercive_forwardBackwardSeq {A : H → Set H} (hA : IsMaximalMonotone A)
    {β : ℝ} (hβ : 0 < β) {B : H → H} (hB : IsCocoercive β B)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (2 * β)) {lam : ℕ → ℝ}
    (hlam_mem : ∀ n, lam n ∈ Set.Icc 0 (2 - γ / (2 * β)))
    (hlam_div : ¬ Summable (fun n ↦ lam n * (2 - γ / (2 * β) - lam n))) (x₀ : H)
    {z : H} (hz : z ∈ zeroSet (opAdd A (ofFun B))) :
    Tendsto (fun n ↦ B (forwardBackwardSeq A B γ lam x₀ n)) atTop (𝓝 (B z)) := by
  set x := forwardBackwardSeq A B γ lam x₀
  set T := forwardBackwardStep A B γ
  have hfejer := isFejerMonotone_forwardBackwardSeq hA hβ hB hγ hlam_mem x₀
  obtain ⟨ℓ, -, hℓ⟩ := hfejer.exists_tendsto_dist hz
  have hℓ_norm : Tendsto (fun n ↦ ‖x n - z‖) atTop (𝓝 ℓ) := by
    simpa only [dist_eq_norm] using hℓ
  have hres := tendsto_sub_forwardBackwardStep_zero hA hβ hB hγ ⟨z, hz⟩ hlam_mem hlam_div x₀
  have hres_norm : Tendsto (fun n ↦ ‖x n - T (x n)‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hres
  have hT_diff : Tendsto (fun n ↦ ‖T (x n) - z‖ - ‖x n - z‖) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n ↦ ‖x n - T (x n)‖) (fun n ↦ ?_) hres_norm
    rw [Real.norm_eq_abs, norm_sub_rev (x n) (T (x n))]
    simpa only [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (T (x n) - z) (x n - z)
  have hT_norm : Tendsto (fun n ↦ ‖T (x n) - z‖) atTop (𝓝 ℓ) := by
    have hadd := hT_diff.add hℓ_norm
    rw [zero_add] at hadd
    exact hadd.congr fun n ↦ sub_add_cancel _ _
  have hdiff_sq : Tendsto (fun n ↦ ‖x n - z‖ ^ 2 - ‖T (x n) - z‖ ^ 2) atTop (𝓝 0) := by
    simpa only [sub_self] using (hℓ_norm.pow 2).sub (hT_norm.pow 2)
  have hc_pos : 0 < γ * (2 * β - γ) := mul_pos hγ.1 (sub_pos.mpr hγ.2)
  have hcsq : Tendsto (fun n ↦ γ * (2 * β - γ) * ‖B (x n) - B z‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ mul_nonneg hc_pos.le (sq_nonneg _)) (fun n ↦ ?_) hdiff_sq
    linarith [norm_forwardBackwardStep_sub_sq_le hA hB hγ.1 (x n) hz,
      sq_nonneg ‖x n - T (x n) - γ • (B (x n) - B z)‖]
  have hsq : Tendsto (fun n ↦ ‖B (x n) - B z‖ ^ 2) atTop (𝓝 0) := by
    have hmul := hcsq.const_mul (γ * (2 * β - γ))⁻¹
    rw [mul_zero] at hmul
    exact hmul.congr fun n ↦ inv_mul_cancel_left₀ hc_pos.ne' _
  have hnorm : Tendsto (fun n ↦ ‖B (x n) - B z‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  have hsub : Tendsto (fun n ↦ B (x n) - B z) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  simpa only [sub_add_cancel, zero_add] using hsub.add_const (B z)

/-- **Forward-backward splitting convergence theorem**: under maximal monotonicity of $A$,
$\beta$-cocoercivity of $B$ ($\beta > 0$), $\gamma \in (0, 2\beta)$,
$\mathrm{zer}(A + B) \ne \emptyset$, $\lambda_n \in [0, 2 - \gamma / (2\beta)]$, and
$\sum_{n=0}^\infty \lambda_n (2 - \gamma / (2\beta) - \lambda_n) = \infty$, the forward-backward
iterates $(x_n)$ converge weakly to a unique zero $x^* \in \mathrm{zer}(A + B)$. -/
theorem existsUnique_tendsto_toWeakSpace_forwardBackwardSeq {A : H → Set H}
    (hA : IsMaximalMonotone A) {β : ℝ} (hβ : 0 < β) {B : H → H} (hB : IsCocoercive β B)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (2 * β)) (hzer : (zeroSet (opAdd A (ofFun B))).Nonempty)
    {lam : ℕ → ℝ} (hlam_mem : ∀ n, lam n ∈ Set.Icc 0 (2 - γ / (2 * β)))
    (hlam_div : ¬ Summable (fun n ↦ lam n * (2 - γ / (2 * β) - lam n))) (x₀ : H) :
    ∃! xStar : H, xStar ∈ zeroSet (opAdd A (ofFun B)) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (forwardBackwardSeq A B γ lam x₀ n))
        atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hfejer := isFejerMonotone_forwardBackwardSeq hA hβ hB hγ hlam_mem x₀
  have hres := tendsto_sub_forwardBackwardStep_zero hA hβ hB hγ hzer hlam_mem hlam_div x₀
  have hdemi : IsWeaklyDemiclosedAtZero (forwardBackwardStep A B γ) :=
    (isAveraged_forwardBackwardStep hA hβ hB hγ).isWeaklyDemiclosedAtZero
  refine hfejer.existsUnique_mem_and_tendsto_toWeakSpace hzer fun φ hφ z hz ↦ ?_
  rw [← fixedPoints_forwardBackwardStep hA hγ.1]
  exact hdemi (fun k ↦ forwardBackwardSeq A B γ lam x₀ (φ k)) z hz (hres.comp hφ.tendsto_atTop)

/-- Combined weak-strong convergence conclusion of forward-backward splitting: there exists a
unique zero $x^* \in \mathrm{zer}(A + B)$ such that $x_n \rightharpoonup x^*$ weakly,
$x_n - T_\gamma(x_n) \to 0$ strongly, and $B(x_n) \to B(x^*)$ strongly. -/
theorem existsUnique_tendsto_forwardBackwardSeq_and_cocoercive {A : H → Set H}
    (hA : IsMaximalMonotone A) {β : ℝ} (hβ : 0 < β) {B : H → H} (hB : IsCocoercive β B)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (2 * β)) (hzer : (zeroSet (opAdd A (ofFun B))).Nonempty)
    {lam : ℕ → ℝ} (hlam_mem : ∀ n, lam n ∈ Set.Icc 0 (2 - γ / (2 * β)))
    (hlam_div : ¬ Summable (fun n ↦ lam n * (2 - γ / (2 * β) - lam n))) (x₀ : H) :
    ∃! xStar : H, xStar ∈ zeroSet (opAdd A (ofFun B)) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (forwardBackwardSeq A B γ lam x₀ n))
        atTop (𝓝 (toWeakSpace ℝ H xStar)) ∧
      Tendsto (fun n ↦ forwardBackwardSeq A B γ lam x₀ n -
        forwardBackwardStep A B γ (forwardBackwardSeq A B γ lam x₀ n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ B (forwardBackwardSeq A B γ lam x₀ n)) atTop (𝓝 (B xStar)) := by
  obtain ⟨xStar, ⟨hx_mem, hx_weak⟩, huniq⟩ :=
    existsUnique_tendsto_toWeakSpace_forwardBackwardSeq hA hβ hB hγ hzer hlam_mem hlam_div x₀
  refine ⟨xStar, ⟨hx_mem, hx_weak,
    tendsto_sub_forwardBackwardStep_zero hA hβ hB hγ hzer hlam_mem hlam_div x₀,
    tendsto_cocoercive_forwardBackwardSeq hA hβ hB hγ hlam_mem hlam_div x₀ hx_mem⟩, ?_⟩
  rintro y ⟨hy_mem, hy_weak, -, -⟩
  exact huniq y ⟨hy_mem, hy_weak⟩

private lemma const_one_mem_and_not_summable {β γ : ℝ} (hβ : 0 < β)
    (hγ : γ ∈ Set.Ioo 0 (2 * β)) :
    (∀ _ : ℕ, (1 : ℝ) ∈ Set.Icc 0 (2 - γ / (2 * β))) ∧
      ¬ Summable (fun _ : ℕ ↦ (1 : ℝ) * (2 - γ / (2 * β) - 1)) := by
  have hlt : γ / (2 * β) < 1 := (div_lt_one (by linarith)).mpr hγ.2
  refine ⟨fun _ ↦ ⟨zero_le_one, by linarith⟩, ?_⟩
  intro hsum
  have hlim : Tendsto (fun _ : ℕ ↦ (1 : ℝ) * (2 - γ / (2 * β) - 1)) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  have hpos : 0 < (1 : ℝ) * (2 - γ / (2 * β) - 1) := by linarith
  have heq : (1 : ℝ) * (2 - γ / (2 * β) - 1) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hlim
  linarith

/-- Unrelaxed ($\lambda_n \equiv 1$) forward-backward splitting convergence theorem: for
$\gamma \in (0, 2\beta)$ and $\mathrm{zer}(A + B) \ne \emptyset$, the iterates
$x_{n+1} = J_{\gamma A}(x_n - \gamma B(x_n))$ converge weakly to a unique
$x^* \in \mathrm{zer}(A + B)$. -/
theorem existsUnique_tendsto_toWeakSpace_forwardBackwardSeq_const_one {A : H → Set H}
    (hA : IsMaximalMonotone A) {β : ℝ} (hβ : 0 < β) {B : H → H} (hB : IsCocoercive β B)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (2 * β)) (hzer : (zeroSet (opAdd A (ofFun B))).Nonempty)
    (x₀ : H) :
    ∃! xStar : H, xStar ∈ zeroSet (opAdd A (ofFun B)) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (forwardBackwardSeq A B γ (fun _ ↦ 1) x₀ n))
        atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨hmem, hdiv⟩ := const_one_mem_and_not_summable hβ hγ
  exact existsUnique_tendsto_toWeakSpace_forwardBackwardSeq hA hβ hB hγ hzer hmem hdiv x₀

/-- Strong convergence of $B(x_n) \to B(z)$ for unrelaxed ($\lambda_n \equiv 1$)
forward-backward splitting when $\gamma \in (0, 2\beta)$ and $z \in \mathrm{zer}(A + B)$. -/
theorem tendsto_cocoercive_forwardBackwardSeq_const_one {A : H → Set H} (hA : IsMaximalMonotone A)
    {β : ℝ} (hβ : 0 < β) {B : H → H} (hB : IsCocoercive β B)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (2 * β)) (x₀ : H) {z : H}
    (hz : z ∈ zeroSet (opAdd A (ofFun B))) :
    Tendsto (fun n ↦ B (forwardBackwardSeq A B γ (fun _ ↦ 1) x₀ n)) atTop (𝓝 (B z)) := by
  obtain ⟨hmem, hdiv⟩ := const_one_mem_and_not_summable hβ hγ
  exact tendsto_cocoercive_forwardBackwardSeq hA hβ hB hγ hmem hdiv x₀ hz

/-- Interior-subinterval specialization of forward-backward splitting: if $\lambda_n$ remains in
$[\varepsilon, 2 - \gamma / (2\beta) - \varepsilon]$ for some $\varepsilon > 0$, then $(x_n)$
converges weakly to a unique $x^* \in \mathrm{zer}(A + B)$. -/
theorem existsUnique_tendsto_toWeakSpace_forwardBackwardSeq_of_mem_Icc {A : H → Set H}
    (hA : IsMaximalMonotone A) {β : ℝ} (hβ : 0 < β) {B : H → H} (hB : IsCocoercive β B)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (2 * β)) (hzer : (zeroSet (opAdd A (ofFun B))).Nonempty)
    {lam : ℕ → ℝ} (hlam : ∃ ε > 0, ∀ n, lam n ∈ Set.Icc ε (2 - γ / (2 * β) - ε)) (x₀ : H) :
    ∃! xStar : H, xStar ∈ zeroSet (opAdd A (ofFun B)) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (forwardBackwardSeq A B γ lam x₀ n))
        atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨ε, hε, hIcc⟩ := hlam
  have hmem : ∀ n, lam n ∈ Set.Icc 0 (2 - γ / (2 * β)) := fun n ↦
    ⟨hε.le.trans (hIcc n).1, by linarith [(hIcc n).2]⟩
  have hdiv : ¬ Summable (fun n ↦ lam n * (2 - γ / (2 * β) - lam n)) := by
    intro hsum
    have hlim := hsum.tendsto_atTop_zero
    have hlb : ∀ n, ε ^ 2 ≤ lam n * (2 - γ / (2 * β) - lam n) := fun n ↦ by
      have h1 : ε ≤ lam n := (hIcc n).1
      have h2 : ε ≤ 2 - γ / (2 * β) - lam n := by linarith [(hIcc n).2]
      nlinarith
    have hle0 : ε ^ 2 ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hlb
    nlinarith [sq_pos_of_pos hε]
  exact existsUnique_tendsto_toWeakSpace_forwardBackwardSeq hA hβ hB hγ hzer hmem hdiv x₀

end ForwardBackwardConvergence

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma resolvent_convexNormalCone_singleton {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (c : H) {γ : ℝ} (hγ : 0 < γ) (y : H) :
    resolvent (VariationalAnalysis.convexNormalCone ({c} : Set H)) γ y = c := by
  symm
  rw [(isMaximalMonotone_convexNormalCone (Set.singleton_nonempty c)
    isClosed_singleton (convex_singleton c)).eq_resolvent_iff_mem hγ]
  refine ⟨Set.mem_singleton c, fun w hw ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hw, sub_self, inner_zero_right]

private lemma zeroSet_convexNormalCone_singleton_add_id {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (c : H) :
    zeroSet (opAdd (VariationalAnalysis.convexNormalCone ({c} : Set H)) (ofFun id)) = {c} := by
  ext x
  rw [mem_zeroSet_opAdd_ofFun_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    exact Set.mem_singleton_iff.mp hx.1
  · intro hx
    rw [hx]
    refine ⟨Set.mem_singleton c, fun w hw ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hw, sub_self, inner_zero_right]

private lemma resolvent_ofFun_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {γ : ℝ} (hγ : 0 < γ) (y : H) :
    resolvent (ofFun (0 : H → H)) γ y = y := by
  symm
  rw [isMaximalMonotone_zero.eq_resolvent_iff_mem hγ, mem_ofFun_iff, Pi.zero_apply,
    smul_eq_zero]
  right
  exact sub_self y

/-- Nontrivial convergent witness for forward-backward splitting: on any nontrivial real Hilbert
space $H$, taking $A = N_{\{c\}}$ ($c \ne 0$), $B = \mathrm{id}$ ($1$-cocoercive), $\gamma = 1$,
$\lambda_n \equiv 1/2$, and $x_0 = 0$ produces strictly distinct iterates
$x_n = (1 - 2^{-n}) c$ converging strongly and weakly to the unique zero $c \ne 0$. -/
theorem exists_nontrivial_forwardBackwardSeq_convergent (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (A : H → Set H) (B : H → H) (β γ : ℝ) (lam : ℕ → ℝ) (x₀ xStar : H),
      IsMaximalMonotone A ∧ 0 < β ∧ IsCocoercive β B ∧ γ ∈ Set.Ioo 0 (2 * β) ∧
      (∀ n, lam n ∈ Set.Icc 0 (2 - γ / (2 * β))) ∧
      ¬ Summable (fun n ↦ lam n * (2 - γ / (2 * β) - lam n)) ∧
      xStar ∈ zeroSet (opAdd A (ofFun B)) ∧ x₀ ≠ xStar ∧
      (∀ n, forwardBackwardSeq A B γ lam x₀ n ≠ forwardBackwardSeq A B γ lam x₀ (n + 1)) ∧
      Tendsto (fun n ↦ forwardBackwardSeq A B γ lam x₀ n) atTop (𝓝 xStar) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (forwardBackwardSeq A B γ lam x₀ n))
        atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨c, hc⟩ := exists_ne (0 : H)
  let A : H → Set H := VariationalAnalysis.convexNormalCone ({c} : Set H)
  let B : H → H := id
  let lam : ℕ → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hA : IsMaximalMonotone A :=
    isMaximalMonotone_convexNormalCone (Set.singleton_nonempty c)
      isClosed_singleton (convex_singleton c)
  have hB : IsCocoercive (1 : ℝ) B := fun x y ↦ by
    simp only [B, id_eq, one_mul, real_inner_self_eq_norm_sq, le_refl]
  have hγ : (1 : ℝ) ∈ Set.Ioo 0 (2 * (1 : ℝ)) := ⟨zero_lt_one, by norm_num⟩
  have hlam_mem : ∀ n, lam n ∈ Set.Icc 0 (2 - (1 : ℝ) / (2 * 1)) := fun _ ↦
    ⟨by norm_num, by norm_num⟩
  have hlam_div : ¬ Summable (fun n ↦ lam n * (2 - (1 : ℝ) / (2 * 1) - lam n)) := by
    intro hsum
    have hlim := hsum.tendsto_atTop_zero
    have hconst : (fun n ↦ lam n * (2 - (1 : ℝ) / (2 * 1) - lam n)) = fun _ ↦ (1 / 2 : ℝ) := by
      ext n
      norm_num [lam]
    rw [hconst] at hlim
    have h0 : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
    norm_num at h0
  have hzer : (zeroSet (opAdd A (ofFun B))).Nonempty := by
    rw [zeroSet_convexNormalCone_singleton_add_id c]
    exact Set.singleton_nonempty c
  have hseq : ∀ n, forwardBackwardSeq A B 1 lam 0 n = (1 - (2⁻¹ : ℝ) ^ n) • c := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [forwardBackwardSeq_succ, ih, forwardBackwardStep_apply]
      have hres : resolvent A 1 ((1 - (2⁻¹ : ℝ) ^ n) • c -
          (1 : ℝ) • B ((1 - (2⁻¹ : ℝ) ^ n) • c)) = c :=
        resolvent_convexNormalCone_singleton c zero_lt_one _
      rw [hres]
      dsimp only [lam]
      rw [smul_smul, ← add_smul]
      congr 1
      rw [pow_succ']
      ring
  have hne_succ : ∀ n, forwardBackwardSeq A B 1 lam 0 n ≠
      forwardBackwardSeq A B 1 lam 0 (n + 1) := fun n heq ↦ by
    rw [hseq n, hseq (n + 1)] at heq
    have hdiff : ((2⁻¹ : ℝ) ^ (n + 1)) • c = 0 := by
      have h1 : (1 - (2⁻¹ : ℝ) ^ (n + 1)) • c - (1 - (2⁻¹ : ℝ) ^ n) • c = 0 := by
        rw [heq, sub_self]
      rw [← sub_smul] at h1
      have hcoeff : (1 - (2⁻¹ : ℝ) ^ (n + 1)) - (1 - (2⁻¹ : ℝ) ^ n) = (2⁻¹ : ℝ) ^ (n + 1) := by
        rw [pow_succ']
        ring
      rwa [hcoeff] at h1
    exact hc ((smul_eq_zero.mp hdiff).resolve_left (pow_ne_zero (n + 1) (by norm_num)))
  have hstrong : Tendsto (fun n ↦ forwardBackwardSeq A B 1 lam 0 n) atTop (𝓝 c) := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (2⁻¹ : ℝ) ^ n) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    rw [sub_zero] at hpow
    have hsmul : Tendsto (fun n : ℕ ↦ ((1 : ℝ) - (2⁻¹ : ℝ) ^ n) • c) atTop (𝓝 ((1 : ℝ) • c)) :=
      hpow.smul_const c
    rw [one_smul] at hsmul
    exact hsmul.congr fun n ↦ (hseq n).symm
  obtain ⟨xStar, ⟨hxStar_mem, hxStar_weak⟩, huniq⟩ :=
    existsUnique_tendsto_toWeakSpace_forwardBackwardSeq
      hA zero_lt_one hB hγ hzer hlam_mem hlam_div 0
  have hxStar_eq : xStar = c := by
    rw [zeroSet_convexNormalCone_singleton_add_id c, Set.mem_singleton_iff] at hxStar_mem
    exact hxStar_mem
  rw [hxStar_eq] at hxStar_weak
  refine ⟨A, B, 1, 1, lam, 0, c, hA, zero_lt_one, hB, hγ, hlam_mem, hlam_div, ?_, hc.symm,
    hne_succ, hstrong, hxStar_weak⟩
  rw [zeroSet_convexNormalCone_singleton_add_id c]
  exact Set.mem_singleton c

/-- Boundary sharpness counterexample at $\gamma = 2\beta$: on any nontrivial real Hilbert space
$H$, taking $A = \mathrm{ofFun}\, 0$, $B = \mathrm{id}$ ($\beta = 1$), $\gamma = 2 = 2\beta$,
$\lambda_n \equiv 1$, and $x_0 \ne 0$ yields $x_n = (-1)^n x_0$, which does not converge weakly
to $0$ (nor to any element of $H$). -/
theorem exists_not_tendsto_toWeakSpace_forwardBackwardSeq_at_boundary (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (A : H → Set H) (B : H → H) (β : ℝ) (x₀ : H),
      IsMaximalMonotone A ∧ 0 < β ∧ IsCocoercive β B ∧
      (0 : H) ∈ zeroSet (opAdd A (ofFun B)) ∧ x₀ ≠ 0 ∧
      (∀ n, forwardBackwardSeq A B (2 * β) (fun _ ↦ 1) x₀ n = (-1 : ℝ) ^ n • x₀) ∧
      ∀ xStar : H, ¬ Tendsto (fun n ↦ toWeakSpace ℝ H
        (forwardBackwardSeq A B (2 * β) (fun _ ↦ 1) x₀ n)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let A : H → Set H := ofFun (0 : H → H)
  let B : H → H := id
  have hA : IsMaximalMonotone A := isMaximalMonotone_zero
  have hB : IsCocoercive (1 : ℝ) B := fun x y ↦ by
    simp only [B, id_eq, one_mul, real_inner_self_eq_norm_sq, le_refl]
  have hzer : (0 : H) ∈ zeroSet (opAdd A (ofFun B)) := by
    rw [mem_zeroSet_opAdd_ofFun_iff]
    simp [A, B]
  have hseq : ∀ n, forwardBackwardSeq A B (2 * 1) (fun _ ↦ 1) x₀ n = (-1 : ℝ) ^ n • x₀ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [forwardBackwardSeq_const_one_succ, ih, resolvent_ofFun_zero (by norm_num)]
      have hB_eq : B ((-1 : ℝ) ^ n • x₀) = (-1 : ℝ) ^ n • x₀ := rfl
      rw [hB_eq, show (2 : ℝ) * 1 = 2 by norm_num, smul_smul]
      nth_rw 1 [← one_smul ℝ ((-1 : ℝ) ^ n • x₀)]
      rw [smul_smul, ← sub_smul]
      congr 1
      rw [pow_succ]
      ring
  refine ⟨A, B, 1, x₀, hA, zero_lt_one, hB, hzer, hx₀, hseq, fun xStar hlim ↦ ?_⟩
  have heven : Tendsto (fun k : ℕ ↦ toWeakSpace ℝ H
      (forwardBackwardSeq A B (2 * 1) (fun _ ↦ 1) x₀ (2 * k)))
      atTop (𝓝 (toWeakSpace ℝ H xStar)) :=
    hlim.comp (tendsto_atTop_mono (fun k : ℕ ↦ show k ≤ 2 * k by omega) tendsto_id)
  have hodd : Tendsto (fun k : ℕ ↦ toWeakSpace ℝ H
      (forwardBackwardSeq A B (2 * 1) (fun _ ↦ 1) x₀ (2 * k + 1)))
      atTop (𝓝 (toWeakSpace ℝ H xStar)) :=
    hlim.comp (tendsto_atTop_mono (fun k : ℕ ↦ show k ≤ 2 * k + 1 by omega) tendsto_id)
  have heven_const : (fun k : ℕ ↦ toWeakSpace ℝ H
      (forwardBackwardSeq A B (2 * 1) (fun _ ↦ 1) x₀ (2 * k))) =
      fun _ ↦ toWeakSpace ℝ H x₀ := by
    ext k
    rw [hseq (2 * k), pow_mul, neg_one_sq, one_pow, one_smul]
  have hodd_const : (fun k : ℕ ↦ toWeakSpace ℝ H
      (forwardBackwardSeq A B (2 * 1) (fun _ ↦ 1) x₀ (2 * k + 1))) =
      fun _ ↦ toWeakSpace ℝ H (-x₀) := by
    ext k
    rw [hseq (2 * k + 1), pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_smul]
  rw [heven_const] at heven
  rw [hodd_const] at hodd
  have hx1 : toWeakSpace ℝ H x₀ = toWeakSpace ℝ H xStar :=
    tendsto_nhds_unique tendsto_const_nhds heven
  have hx2 : toWeakSpace ℝ H (-x₀) = toWeakSpace ℝ H xStar :=
    tendsto_nhds_unique tendsto_const_nhds hodd
  have heq : x₀ = -x₀ := (toWeakSpace ℝ H).injective (hx1.trans hx2.symm)
  have htwo : (2 : ℝ) • x₀ = 0 := by
    rw [two_smul, ← sub_eq_zero]
    nth_rw 2 [heq]
    abel
  exact hx₀ ((smul_eq_zero.mp htwo).resolve_left (by norm_num))

/-- Sharpness of the non-summability hypothesis on $\lambda_n(2 - \gamma / (2\beta) - \lambda_n)$:
taking $A = N_{\{c\}}$ ($c \ne 0$), $B = \mathrm{id}$, $\gamma = 1$, $\lambda_n \equiv 0$, and
$x_0 = 0$ satisfies every hypothesis except non-summability, yet the sequence stays fixed at $0$
and never converges to $c$. -/
theorem exists_not_tendsto_toWeakSpace_forwardBackwardSeq_of_summable (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (A : H → Set H) (B : H → H) (β γ : ℝ) (lam : ℕ → ℝ) (x₀ : H),
      IsMaximalMonotone A ∧ 0 < β ∧ IsCocoercive β B ∧ γ ∈ Set.Ioo 0 (2 * β) ∧
      (zeroSet (opAdd A (ofFun B))).Nonempty ∧
      (∀ n, lam n ∈ Set.Icc 0 (2 - γ / (2 * β))) ∧
      (∀ n, forwardBackwardSeq A B γ lam x₀ n = x₀) ∧
      ∀ xStar ∈ zeroSet (opAdd A (ofFun B)), ¬ Tendsto
        (fun n ↦ toWeakSpace ℝ H (forwardBackwardSeq A B γ lam x₀ n))
        atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨c, hc⟩ := exists_ne (0 : H)
  let A : H → Set H := VariationalAnalysis.convexNormalCone ({c} : Set H)
  let B : H → H := id
  have hA : IsMaximalMonotone A :=
    isMaximalMonotone_convexNormalCone (Set.singleton_nonempty c)
      isClosed_singleton (convex_singleton c)
  have hB : IsCocoercive (1 : ℝ) B := fun x y ↦ by
    simp only [B, id_eq, one_mul, real_inner_self_eq_norm_sq, le_refl]
  have hseq : ∀ n, forwardBackwardSeq A B 1 (fun _ ↦ 0) 0 n = 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => simp [forwardBackwardSeq_succ, ih]
  refine ⟨A, B, 1, 1, fun _ ↦ 0, 0, hA, zero_lt_one, hB, ⟨zero_lt_one, by norm_num⟩, ?_,
    fun _ ↦ ⟨le_rfl, by norm_num⟩, hseq, fun xStar hxStar hlim ↦ ?_⟩
  · rw [zeroSet_convexNormalCone_singleton_add_id c]
    exact Set.singleton_nonempty c
  · rw [zeroSet_convexNormalCone_singleton_add_id c, Set.mem_singleton_iff] at hxStar
    have hconst : (fun n ↦ toWeakSpace ℝ H (forwardBackwardSeq A B 1 (fun _ ↦ 0) 0 n)) =
        fun _ ↦ toWeakSpace ℝ H 0 := by
      ext n
      rw [hseq n]
    rw [hconst] at hlim
    have heq : (0 : H) = xStar :=
      (toWeakSpace ℝ H).injective (tendsto_nhds_unique tendsto_const_nhds hlim)
    exact hc (hxStar ▸ heq.symm)

end Witnesses

end MonotoneOperator
