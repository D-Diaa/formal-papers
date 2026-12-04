/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import TauCeti.Analysis.Convex.FenchelMoreau

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Small-Parameter Proximal Asymptotics and Yosida Approximation Convergence

Asymptotic behavior as $\tau \to 0^+$ of the Hilbert proximal operator
$\mathrm{prox}_{\tau \varphi}(x)$, the Moreau–Yosida envelope $e_\tau \varphi(x)$, and the
Yosida approximation step $A_\tau \varphi(x) = \tau^{-1}(x - \mathrm{prox}_{\tau \varphi}(x))$ for
proper, convex, lower semicontinuous functionals $\varphi : H \to \overline{\mathbb{R}}$ on a real
Hilbert space $H$, together with the Fenchel conjugate shift identity for Moreau–Yosida
regularization:

- **Small-parameter proximal and envelope convergence
  (`exists_inner_sub_le_of_isProper`, `tendsto_proximalMap_nhdsGT_zero`,
  `tendsto_moreauEnvelope_nhdsGT_zero`)**: using a continuous affine minorant produced by
  Fenchel–Moreau duality, $\mathrm{prox}_{\tau \varphi}(x) \to x$ and
  $e_\tau \varphi(x) \to \varphi(x)$ as $\tau \to 0^+$ whenever $\varphi(x) < +\infty$
  (Brézis 1973, Proposition 2.6(ii); Barbu & Precupanu 2012, Proposition 1.146).
- **Yosida step norm bound and monotonicity inequality (`yosidaStep`,
  `norm_yosidaStep_sq_le_inner`, `norm_yosidaStep_sub_sq_le_inner`,
  `yosidaStep_norm_le_of_mem_subdifferential`)**: for every $u \in \partial \varphi(x)$ and
  $\tau > 0$, $\|A_\tau \varphi(x)\| \le \|u\|$ and
  $\|A_\tau \varphi(x) - u\|^2 \le \langle u - A_\tau \varphi(x), u \rangle$
  (Brézis 1973, Proposition 2.6(iii); Barbu 2010, Proposition 2.3).
- **Minimal-norm subgradient and strong Yosida convergence
  (`existsUnique_minimalNorm_subdifferential`, `tendsto_yosidaStep_minimalNorm_nhdsGT_zero`,
  `tendsto_yosidaStep_of_subdifferential_eq_singleton`,
  `existsUnique_tendsto_yosidaStep_nhdsGT_zero`)**: whenever $\partial \varphi(x) \ne \emptyset$,
  $A_\tau \varphi(x)$ converges strongly in $H$ as $\tau \to 0^+$ to the unique element of
  minimum norm in $\partial \varphi(x)$ (Brézis 1973, Proposition 2.6(iii)).
- **Fenchel conjugate of Moreau–Yosida regularization (`fenchelConjugate_moreauYosida`,
  `fenchelConjugate_moreauYosida_sub`)**: for every $F : H \to \overline{\mathbb{R}}$ and
  $\tau > 0$, $(e_\tau F)^\star(y) = F^\star(y) + \frac{\tau}{2}\|y\|^2$
  (Bauschke & Combettes 2017, Proposition 13.24).
- **Base-case and sharpness witnesses (`yosidaStep_half_norm_sq`,
  `tendsto_yosidaStep_half_norm_sq_nhdsGT_zero`, `proximalMap_indicatorZero`,
  `not_tendsto_proximalMap_indicatorZero_nhdsGT_zero`)**: explicit Yosida convergence for the
  quadratic potential $\frac{1}{2}\|\cdot\|^2$ and failure of proximal convergence to $x$
  outside the effective domain of $\delta_{\{0\}}$ on nontrivial Hilbert spaces.

## Main declarations

- `VariationalAnalysis.exists_inner_sub_le_of_isProper`,
  `VariationalAnalysis.tendsto_proximalMap_nhdsGT_zero`,
  `VariationalAnalysis.tendsto_moreauEnvelope_nhdsGT_zero`.
- `VariationalAnalysis.yosidaStep`, `VariationalAnalysis.yosidaStep_def`,
  `VariationalAnalysis.yosidaStep_apply`, `VariationalAnalysis.smul_yosidaStep`,
  `VariationalAnalysis.proximalMap_add_smul_yosidaStep`,
  `VariationalAnalysis.yosidaStep_mem_subdifferential`,
  `VariationalAnalysis.norm_yosidaStep_sq_le_inner`,
  `VariationalAnalysis.norm_yosidaStep_sub_sq_le_inner`,
  `VariationalAnalysis.yosidaStep_norm_le_of_mem_subdifferential`.
- `VariationalAnalysis.existsUnique_minimalNorm_subdifferential`,
  `VariationalAnalysis.tendsto_yosidaStep_minimalNorm_nhdsGT_zero`,
  `VariationalAnalysis.tendsto_yosidaStep_of_subdifferential_eq_singleton`,
  `VariationalAnalysis.existsUnique_tendsto_yosidaStep_nhdsGT_zero`.
- `VariationalAnalysis.fenchelConjugate_moreauYosida`,
  `VariationalAnalysis.fenchelConjugate_moreauYosida_sub`.
- `VariationalAnalysis.yosidaStep_half_norm_sq`,
  `VariationalAnalysis.tendsto_yosidaStep_half_norm_sq_nhdsGT_zero`,
  `VariationalAnalysis.proximalMap_indicatorZero`,
  `VariationalAnalysis.not_tendsto_proximalMap_indicatorZero_nhdsGT_zero`,
  `VariationalAnalysis.exists_nontrivial_not_tendsto_proximalMap_indicatorZero_nhdsGT_zero`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace VariationalAnalysis

/-! ### 1. Small-parameter convergence of the proximal operator and Moreau envelope -/

section SmallParameterConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {φ : H → EReal}

/-- **Affine minorant from Fenchel–Moreau duality**: every proper, lower semicontinuous functional
$\varphi : H \to \overline{\mathbb{R}}$ with convex real epigraph admits a point $y_0 \in H$ with
$\varphi^\star(y_0) < +\infty$ such that
$\langle z, y_0 \rangle - \varphi^\star(y_0) \le \varphi(z)$ for all $z \in H$. -/
theorem exists_inner_sub_le_of_isProper (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) :
    ∃ y₀ : H, TauCeti.fenchelConjugate (innerₗ H) φ y₀ ≠ ⊤ ∧
      ∀ z : H, ((⟪z, y₀⟫_ℝ - (TauCeti.fenchelConjugate (innerₗ H) φ y₀).toReal : ℝ) : EReal) ≤
        φ z := by
  obtain ⟨y₀, hy₀_top⟩ := (TauCeti.isProper_fenchelConjugate_innerₗ hφ hconv hlsc).exists_ne_top
  refine ⟨y₀, hy₀_top, fun z ↦ ?_⟩
  rcases eq_or_ne (φ z) ⊤ with hz | hz
  · rw [hz]; exact le_top
  · have hfy := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ H) hz hy₀_top
    rw [innerₗ_apply_apply] at hfy
    rw [← EReal.coe_toReal hz (hφ.ne_bot z), EReal.coe_le_coe_iff]
    linarith

private lemma norm_sub_proximalMap_sq_le (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {x : H} (hx : φ x ≠ ⊤) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ {τ : ℝ≥0}, 0 < τ →
      ‖x - TauCeti.proximalMap φ τ x‖ ^ 2 ≤ 4 * (τ : ℝ) * A + 4 * (τ : ℝ) ^ 2 * B ^ 2 := by
  obtain ⟨y₀, -, haff⟩ := exists_inner_sub_le_of_isProper hφ hconv hlsc
  set c₀ := (TauCeti.fenchelConjugate (innerₗ H) φ y₀).toReal
  refine ⟨max ((φ x).toReal - ⟪x, y₀⟫_ℝ + c₀) 0, ‖y₀‖, le_max_right _ _, norm_nonneg _,
    fun {τ} hτ ↦ ?_⟩
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  set p := TauCeti.proximalMap φ τ x
  have hp_top : φ p ≠ ⊤ := TauCeti.apply_proximalMap_ne_top hφ hconv hlsc hτ x
  have hmin : (φ p).toReal + ‖x - p‖ ^ 2 / (2 * (τ : ℝ)) ≤ (φ x).toReal := by
    have h1 := TauCeti.moreauEnvelope_eq_toReal_add_div hφ hconv hlsc hτ x
    have h2 := TauCeti.moreauEnvelope_le_toReal_add_div hφ hconv hlsc hτ x hx
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, add_zero] at h2
    linarith
  have hlow : ⟪p, y₀⟫_ℝ - c₀ ≤ (φ p).toReal := by
    have h := haff p
    rw [← EReal.coe_toReal hp_top (hφ.ne_bot p), EReal.coe_le_coe_iff] at h
    exact h
  have hcs : ⟪x, y₀⟫_ℝ - ⟪p, y₀⟫_ℝ ≤ ‖y₀‖ * ‖x - p‖ := by
    rw [← inner_sub_left, mul_comm]
    exact real_inner_le_norm (x - p) y₀
  have hA : (φ x).toReal - ⟪x, y₀⟫_ℝ + c₀ ≤ max ((φ x).toReal - ⟪x, y₀⟫_ℝ + c₀) 0 :=
    le_max_left _ _
  have hdiv : ‖x - p‖ ^ 2 / (2 * (τ : ℝ)) ≤
      max ((φ x).toReal - ⟪x, y₀⟫_ℝ + c₀) 0 + ‖y₀‖ * ‖x - p‖ := by
    linarith
  have hmul : ‖x - p‖ ^ 2 ≤
      2 * (τ : ℝ) * max ((φ x).toReal - ⟪x, y₀⟫_ℝ + c₀) 0 + 2 * (τ : ℝ) * ‖y₀‖ * ‖x - p‖ := by
    have := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 2 * (τ : ℝ))
    have hcancel : 2 * (τ : ℝ) * (‖x - p‖ ^ 2 / (2 * (τ : ℝ))) = ‖x - p‖ ^ 2 := by
      field_simp [hτ'.ne']
    linarith
  nlinarith [sq_nonneg (‖x - p‖ - 2 * (τ : ℝ) * ‖y₀‖)]

/-- **Small-parameter convergence of the proximal operator** (Brézis 1973, Proposition 2.6(ii)):
if $\varphi : H \to \overline{\mathbb{R}}$ is proper, lower semicontinuous, and has convex real
epigraph on a real Hilbert space $H$, then for every $x \in H$ with $\varphi(x) < +\infty$,
$\mathrm{prox}_{\tau \varphi}(x) \to x$ in norm as $\tau \to 0^+$. -/
theorem tendsto_proximalMap_nhdsGT_zero (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {x : H} (hx : φ x ≠ ⊤) :
    Tendsto (fun τ : ℝ≥0 ↦ TauCeti.proximalMap φ τ x) (𝓝[>] 0) (𝓝 x) := by
  obtain ⟨A, B, -, -, hbound⟩ := norm_sub_proximalMap_sq_le hφ hconv hlsc hx
  have hτ_zero : Tendsto (fun τ : ℝ≥0 ↦ (τ : ℝ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds continuous_subtype_val.continuousAt
  have hrhs_zero : Tendsto (fun τ : ℝ≥0 ↦ 4 * (τ : ℝ) * A + 4 * (τ : ℝ) ^ 2 * B ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun τ : ℝ≥0 ↦ 4 * (τ : ℝ) * A + 4 * (τ : ℝ) ^ 2 * B ^ 2)
        (𝓝[>] 0) (𝓝 (4 * 0 * A + 4 * 0 ^ 2 * B ^ 2)) :=
      ((tendsto_const_nhds.mul hτ_zero).mul tendsto_const_nhds).add
        ((tendsto_const_nhds.mul (hτ_zero.pow 2)).mul tendsto_const_nhds)
    simpa using h1
  have hsq_zero : Tendsto (fun τ : ℝ≥0 ↦ ‖x - TauCeti.proximalMap φ τ x‖ ^ 2) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_zero
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (eventually_nhdsWithin_of_forall fun _ hτ ↦ hbound hτ)
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.1 hsq_zero) (ε ^ 2) (sq_pos_of_pos hε)] with τ hτ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hτ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_sub_rev]
  nlinarith [norm_nonneg (x - TauCeti.proximalMap φ τ x)]

/-- **Small-parameter convergence of the Moreau–Yosida envelope**: for proper, lower
semicontinuous $\varphi : H \to \overline{\mathbb{R}}$ with convex real epigraph and
$\varphi(x) < +\infty$, $e_\tau \varphi(x) \to \mathrm{re}(\varphi(x))$ as $\tau \to 0^+$. -/
theorem tendsto_moreauEnvelope_nhdsGT_zero (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {x : H} (hx : φ x ≠ ⊤) :
    Tendsto (fun τ : ℝ≥0 ↦ TauCeti.moreauEnvelope φ τ x) (𝓝[>] 0) (𝓝 (φ x).toReal) := by
  have hprox := tendsto_proximalMap_nhdsGT_zero hφ hconv hlsc hx
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlt : ((((φ x).toReal - ε / 2 : ℝ)) : EReal) < φ x :=
    (EReal.coe_lt_coe_iff.2 (by linarith)).trans_eq (EReal.coe_toReal hx (hφ.ne_bot x))
  have hev_lsc : ∀ᶠ τ : ℝ≥0 in 𝓝[>] 0,
      ((((φ x).toReal - ε / 2 : ℝ)) : EReal) < φ (TauCeti.proximalMap φ τ x) :=
    hprox.eventually ((hlsc.isOpen_preimage _).mem_nhds hlt)
  filter_upwards [self_mem_nhdsWithin, hev_lsc] with τ hτ hlow_ereal
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hp_top : φ (TauCeti.proximalMap φ τ x) ≠ ⊤ :=
    TauCeti.apply_proximalMap_ne_top hφ hconv hlsc hτ x
  have hlow : (φ x).toReal - ε / 2 < (φ (TauCeti.proximalMap φ τ x)).toReal := by
    rw [← EReal.coe_toReal hp_top (hφ.ne_bot _), EReal.coe_lt_coe_iff] at hlow_ereal
    exact hlow_ereal
  have heq := TauCeti.moreauEnvelope_eq_toReal_add_div hφ hconv hlsc hτ x
  have hupp : TauCeti.moreauEnvelope φ τ x ≤ (φ x).toReal := by
    have h := TauCeti.moreauEnvelope_le_toReal_add_div hφ hconv hlsc hτ x hx
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, add_zero] at h
    exact h
  have hpen : 0 ≤ ‖x - TauCeti.proximalMap φ τ x‖ ^ 2 / (2 * (τ : ℝ)) := by positivity
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end SmallParameterConvergence

/-! ### 2. Yosida step norm bound and monotonicity inequality -/

section YosidaStepBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The *Yosida step* $A_\tau \varphi(x) = \tau^{-1}(x - \mathrm{prox}_{\tau \varphi}(x))$ of an
extended-real functional $\varphi : H \to \overline{\mathbb{R}}$ with parameter
$\tau \in \mathbb{R}_{\ge 0}$. -/
@[expose] noncomputable def yosidaStep (φ : H → EReal) (τ : ℝ≥0) (x : H) : H :=
  (τ : ℝ)⁻¹ • (x - TauCeti.proximalMap φ τ x)

/-- Definitional unfolding of `VariationalAnalysis.yosidaStep`. -/
theorem yosidaStep_def (φ : H → EReal) (τ : ℝ≥0) (x : H) :
    yosidaStep φ τ x = (τ : ℝ)⁻¹ • (x - TauCeti.proximalMap φ τ x) := rfl

/-- Evaluation formula for `VariationalAnalysis.yosidaStep`. -/
@[simp, grind =]
theorem yosidaStep_apply (φ : H → EReal) (τ : ℝ≥0) (x : H) :
    yosidaStep φ τ x = (τ : ℝ)⁻¹ • (x - TauCeti.proximalMap φ τ x) := rfl

/-- Scaling identity $\tau A_\tau \varphi(x) = x - \mathrm{prox}_{\tau \varphi}(x)$ for
$\tau > 0$. -/
theorem smul_yosidaStep (φ : H → EReal) {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    (τ : ℝ) • yosidaStep φ τ x = x - TauCeti.proximalMap φ τ x := by
  rw [yosidaStep_def, smul_inv_smul₀ (NNReal.coe_pos.2 hτ).ne']

/-- Decomposition $x = \mathrm{prox}_{\tau \varphi}(x) + \tau A_\tau \varphi(x)$ for
$\tau > 0$. -/
theorem proximalMap_add_smul_yosidaStep (φ : H → EReal) {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    TauCeti.proximalMap φ τ x + (τ : ℝ) • yosidaStep φ τ x = x := by
  rw [smul_yosidaStep φ hτ x, add_sub_cancel]

/-- The Yosida step $A_\tau \varphi(x)$ belongs to $\partial \varphi(\mathrm{prox}_{\tau
\varphi}(x))$ whenever $\varphi$ is proper, lower semicontinuous, and has convex real epigraph on a
complete Hilbert space $H$ ($\tau > 0$). -/
theorem yosidaStep_mem_subdifferential [CompleteSpace H] {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    yosidaStep φ τ x ∈ TauCeti.subdifferential (innerₗ H) φ (TauCeti.proximalMap φ τ x) :=
  TauCeti.smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc hτ x

/-- **Inner-product bound for the Yosida step**: for every subgradient $u \in \partial \varphi(x)$
and $\tau > 0$, $\|A_\tau \varphi(x)\|^2 \le \langle A_\tau \varphi(x), u \rangle$. -/
theorem norm_yosidaStep_sq_le_inner [CompleteSpace H] {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {τ : ℝ≥0} (hτ : 0 < τ) {x u : H} (hu : u ∈ TauCeti.subdifferential (innerₗ H) φ x) :
    ‖yosidaStep φ τ x‖ ^ 2 ≤ ⟪yosidaStep φ τ x, u⟫_ℝ := by
  have hmono := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ H)
    (yosidaStep_mem_subdifferential hφ hconv hlsc hτ x) hu
  simp only [innerₗ_apply_apply] at hmono
  rw [← smul_yosidaStep φ hτ x, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hmono
  exact le_of_mul_le_mul_left hmono (NNReal.coe_pos.2 hτ)

/-- **Yosida step quadratic monotonicity inequality** (Brézis 1973, Proposition 2.6(iii);
Barbu 2010, Proposition 2.3): for every $u \in \partial \varphi(x)$ and $\tau > 0$,
$\|A_\tau \varphi(x) - u\|^2 \le \langle u - A_\tau \varphi(x), u \rangle$. -/
theorem norm_yosidaStep_sub_sq_le_inner [CompleteSpace H] {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {τ : ℝ≥0} (hτ : 0 < τ) {x u : H} (hu : u ∈ TauCeti.subdifferential (innerₗ H) φ x) :
    ‖yosidaStep φ τ x - u‖ ^ 2 ≤ ⟪u - yosidaStep φ τ x, u⟫_ℝ := by
  have hsq := norm_yosidaStep_sq_le_inner hφ hconv hlsc hτ hu
  rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq]
  linarith

/-- **Yosida step norm bound** (Brézis 1973, Proposition 2.6(iii); Barbu 2010, Proposition 2.3):
for every $u \in \partial \varphi(x)$ and $\tau > 0$, $\|A_\tau \varphi(x)\| \le \|u\|$. -/
theorem yosidaStep_norm_le_of_mem_subdifferential [CompleteSpace H] {φ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous φ) {τ : ℝ≥0} (hτ : 0 < τ) {x u : H}
    (hu : u ∈ TauCeti.subdifferential (innerₗ H) φ x) :
    ‖yosidaStep φ τ x‖ ≤ ‖u‖ := by
  have hsq := norm_yosidaStep_sq_le_inner hφ hconv hlsc hτ hu
  have hcs := real_inner_le_norm (yosidaStep φ τ x) u
  nlinarith [norm_nonneg (yosidaStep φ τ x), norm_nonneg u]

end YosidaStepBounds

/-! ### 3. Minimal-norm subgradient and strong Yosida convergence -/

section MinimalNormSubgradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Existence and uniqueness of the minimal-norm subgradient**: on a real Hilbert space $H$,
whenever $\partial \varphi(x)$ is nonempty, it contains a unique element $u_0$ of minimum norm. -/
theorem existsUnique_minimalNorm_subdifferential (φ : H → EReal) (x : H)
    (hne : (TauCeti.subdifferential (innerₗ H) φ x).Nonempty) :
    ∃! u₀ : H, u₀ ∈ TauCeti.subdifferential (innerₗ H) φ x ∧
      ∀ u ∈ TauCeti.subdifferential (innerₗ H) φ x, ‖u₀‖ ≤ ‖u‖ := by
  set K := TauCeti.subdifferential (innerₗ H) φ x
  have hK_conv : Convex ℝ K := TauCeti.convex_subdifferential (innerₗ H) φ x
  have hK_closed : IsClosed K :=
    TauCeti.isClosed_subdifferential (innerₗ H)
      (fun z ↦ by
        convert (innerSL ℝ z).continuous using 1
        ext w
        simp [innerSL_apply_apply]) φ x
  obtain ⟨u₀, hu₀, hinf⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hK_closed.isComplete hK_conv 0
  simp only [zero_sub, norm_neg] at hinf
  have hmin : ∀ u ∈ K, ‖u₀‖ ≤ ‖u‖ := fun u hu ↦ by
    rw [hinf]
    exact ciInf_le ⟨0, fun _ ⟨w, hw⟩ ↦ hw ▸ norm_nonneg (w : H)⟩ (⟨u, hu⟩ : K)
  refine ⟨u₀, ⟨hu₀, hmin⟩, fun u₁ ⟨hu₁, hmin₁⟩ ↦ ?_⟩
  have hnorm_eq : ‖u₀‖ = ‖u₁‖ := le_antisymm (hmin u₁ hu₁) (hmin₁ u₀ hu₀)
  have hm_mem : (2⁻¹ : ℝ) • u₀ + (2⁻¹ : ℝ) • u₁ ∈ K :=
    hK_conv hu₀ hu₁ (by positivity) (by positivity) (by norm_num)
  have hm_le : ‖u₀‖ ≤ ‖(2⁻¹ : ℝ) • u₀ + (2⁻¹ : ℝ) • u₁‖ := hmin _ hm_mem
  have hpar := parallelogram_law_with_norm ℝ u₀ u₁
  have hmid_norm : ‖u₀ + u₁‖ = 2 * ‖(2⁻¹ : ℝ) • u₀ + (2⁻¹ : ℝ) • u₁‖ := by
    rw [← smul_add, norm_smul, Real.norm_of_nonneg (by positivity)]
    ring
  rw [hmid_norm, hnorm_eq] at hpar
  have hsub_sq : ‖u₀ - u₁‖ ^ 2 ≤ 0 := by
    nlinarith [norm_nonneg u₁, sq_nonneg ‖u₀ - u₁‖]
  have hzero : ‖u₀ - u₁‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (u₀ - u₁)]) (norm_nonneg (u₀ - u₁))
  exact (sub_eq_zero.1 (norm_eq_zero.1 hzero)).symm

private lemma yosidaStep_subseq_tendsto_minimalNorm {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {x u₀ : H} (hu₀ : u₀ ∈ TauCeti.subdifferential (innerₗ H) φ x)
    (hmin : ∀ u ∈ TauCeti.subdifferential (innerₗ H) φ x, ‖u₀‖ ≤ ‖u‖)
    {σ : ℕ → ℝ≥0} (hσ : Tendsto σ atTop (𝓝[>] 0)) :
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
      Tendsto (fun j ↦ ‖yosidaStep φ (σ (ρ j)) x - u₀‖ ^ 2) atTop (𝓝 0) := by
  have hx_top : φ x ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hu₀
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (eventually_mem_of_tendsto_nhdsWithin hσ)
  let v : ℕ → H := fun k ↦ yosidaStep φ (σ (k + K₀)) x
  have hv_mem : ∀ k : ℕ, v k ∈ Metric.closedBall (0 : H) ‖u₀‖ := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact yosidaStep_norm_le_of_mem_subdifferential hφ hconv hlsc
      (hK₀ (k + K₀) (Nat.le_add_left _ _)) hu₀
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Metric.closedBall (0 : H) ‖u₀‖)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace Metric.isBounded_closedBall
  obtain ⟨w, η, hη, hw_weak⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp hv_mem
  let ρ : ℕ → ℕ := fun j ↦ η j + K₀
  have hρ : StrictMono ρ := fun a b hab ↦ Nat.add_lt_add_right (hη hab) K₀
  have hσρ : Tendsto (fun j ↦ σ (ρ j)) atTop (𝓝[>] 0) := hσ.comp hρ.tendsto_atTop
  have hp_lim : Tendsto (fun j ↦ TauCeti.proximalMap φ (σ (ρ j)) x) atTop (𝓝 x) :=
    (tendsto_proximalMap_nhdsGT_zero hφ hconv hlsc hx_top).comp hσρ
  have hv_weak_eval : ∀ z : H, Tendsto (fun j ↦ ⟪z, v (η j)⟫_ℝ) atTop (𝓝 ⟪z, w⟫_ℝ) := fun z ↦ by
    have hev := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hw_weak) (innerSL ℝ z)
    simpa [innerSL_apply_apply, real_inner_comm] using hev
  have hw_sub : w ∈ TauCeti.subdifferential (innerₗ H) φ x := by
    rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hφ.ne_bot hx_top]
    intro z hz
    rw [innerₗ_apply_apply]
    refine le_of_forall_sub_le fun ε hε ↦ ?_
    have hlt : ((((φ x).toReal - ε : ℝ)) : EReal) < φ x :=
      (EReal.coe_lt_coe_iff.2 (sub_lt_self _ hε)).trans_eq
        (EReal.coe_toReal hx_top (hφ.ne_bot x))
    have hev_lsc : ∀ᶠ j in atTop,
        ((((φ x).toReal - ε : ℝ)) : EReal) < φ (TauCeti.proximalMap φ (σ (ρ j)) x) :=
      hp_lim.eventually ((hlsc.isOpen_preimage _).mem_nhds hlt)
    have hinner_lim : Tendsto (fun j ↦ ⟪z - TauCeti.proximalMap φ (σ (ρ j)) x, v (η j)⟫_ℝ)
        atTop (𝓝 ⟪z - x, w⟫_ℝ) := by
      have hsplit : (fun j ↦ ⟪z - TauCeti.proximalMap φ (σ (ρ j)) x, v (η j)⟫_ℝ) =
          fun j ↦ ⟪z - x, v (η j)⟫_ℝ + ⟪x - TauCeti.proximalMap φ (σ (ρ j)) x, v (η j)⟫_ℝ := by
        ext j
        rw [← inner_add_left, sub_add_sub_cancel]
      rw [hsplit, ← add_zero ⟪z - x, w⟫_ℝ]
      refine (hv_weak_eval (z - x)).add ?_
      have hnorm_lim : Tendsto (fun j ↦ ‖x - TauCeti.proximalMap φ (σ (ρ j)) x‖ * ‖u₀‖)
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun j ↦ ‖x - TauCeti.proximalMap φ (σ (ρ j)) x‖) atTop (𝓝 0) := by
          simpa [norm_sub_rev] using (tendsto_iff_norm_sub_tendsto_zero.1 hp_lim)
        simpa using h1.mul tendsto_const_nhds
      refine squeeze_zero_norm (fun j ↦ ?_) hnorm_lim
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      have hvn : ‖v (η j)‖ ≤ ‖u₀‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hv_mem (η j)
      exact mul_le_mul_of_nonneg_left hvn (norm_nonneg _)
    have hev_ineq : ∀ᶠ j in atTop,
        ((φ x).toReal - ε) + ⟪z - TauCeti.proximalMap φ (σ (ρ j)) x, v (η j)⟫_ℝ ≤ (φ z).toReal := by
      filter_upwards [hev_lsc] with j hj_lsc
      have hτj : 0 < σ (ρ j) := hK₀ (ρ j) (Nat.le_add_left _ _)
      have hpj_top : φ (TauCeti.proximalMap φ (σ (ρ j)) x) ≠ ⊤ :=
        TauCeti.apply_proximalMap_ne_top hφ hconv hlsc hτj x
      have hsub_j := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H)
        (yosidaStep_mem_subdifferential hφ hconv hlsc hτj x) hz
      rw [innerₗ_apply_apply] at hsub_j
      have hlow_j : (φ x).toReal - ε < (φ (TauCeti.proximalMap φ (σ (ρ j)) x)).toReal := by
        rw [← EReal.coe_toReal hpj_top (hφ.ne_bot _), EReal.coe_lt_coe_iff] at hj_lsc
        exact hj_lsc
      change (φ (TauCeti.proximalMap φ (σ (ρ j)) x)).toReal +
        ⟪z - TauCeti.proximalMap φ (σ (ρ j)) x, v (η j)⟫_ℝ ≤ (φ z).toReal at hsub_j
      linarith
    have hlim_le := le_of_tendsto (tendsto_const_nhds.add hinner_lim) hev_ineq
    linarith
  have hw_norm_le : ‖w‖ ≤ ‖u₀‖ := by
    have hw_le_prod : ⟪w, w⟫_ℝ ≤ ‖w‖ * ‖u₀‖ := by
      refine le_of_tendsto (hv_weak_eval w) (Eventually.of_forall fun j ↦ ?_)
      have hvn : ‖v (η j)‖ ≤ ‖u₀‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hv_mem (η j)
      exact (real_inner_le_norm w (v (η j))).trans
        (mul_le_mul_of_nonneg_left hvn (norm_nonneg w))
    rw [real_inner_self_eq_norm_sq] at hw_le_prod
    nlinarith [norm_nonneg w, norm_nonneg u₀]
  have hw_eq : w = u₀ := by
    obtain ⟨u_star, ⟨_, hmin_star⟩, huniq_star⟩ :=
      existsUnique_minimalNorm_subdifferential φ x ⟨u₀, hu₀⟩
    have hu₀_eq := huniq_star u₀ ⟨hu₀, hmin⟩
    have hw_eq_star := huniq_star w ⟨hw_sub, fun u hu ↦ hw_norm_le.trans (hmin u hu)⟩
    exact hw_eq_star.trans hu₀_eq.symm
  have hinner_zero : Tendsto (fun j ↦ ⟪u₀ - v (η j), u₀⟫_ℝ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j ↦ ⟪u₀, u₀⟫_ℝ - ⟪u₀, v (η j)⟫_ℝ) atTop (𝓝 (⟪u₀, u₀⟫_ℝ - ⟪u₀, w⟫_ℝ)) :=
      tendsto_const_nhds.sub (hv_weak_eval u₀)
    have hfun : (fun j ↦ ⟪u₀ - v (η j), u₀⟫_ℝ) = fun j ↦ ⟪u₀, u₀⟫_ℝ - ⟪u₀, v (η j)⟫_ℝ := by
      ext j; rw [inner_sub_left, real_inner_comm (v (η j)) u₀]
    rw [hw_eq, sub_self] at h1
    rwa [hfun]
  refine ⟨ρ, hρ, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinner_zero
    (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall fun j ↦ ?_)⟩
  have hτj : 0 < σ (ρ j) := hK₀ (ρ j) (Nat.le_add_left _ _)
  exact norm_yosidaStep_sub_sq_le_inner hφ hconv hlsc hτj hu₀

/-- **Strong convergence of the Yosida approximation to the minimal-norm subgradient**
(Brézis 1973, Proposition 2.6(iii)): for proper, lower semicontinuous
$\varphi : H \to \overline{\mathbb{R}}$ with convex real epigraph on a real Hilbert space $H$, if
$u_0 \in \partial \varphi(x)$ is the element of minimum norm in $\partial \varphi(x)$, then
$A_\tau \varphi(x) = \tau^{-1}(x - \mathrm{prox}_{\tau \varphi}(x)) \to u_0$ strongly as
$\tau \to 0^+$. -/
theorem tendsto_yosidaStep_minimalNorm_nhdsGT_zero {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {x u₀ : H} (hu₀ : u₀ ∈ TauCeti.subdifferential (innerₗ H) φ x)
    (hmin : ∀ u ∈ TauCeti.subdifferential (innerₗ H) φ x, ‖u₀‖ ≤ ‖u‖) :
    Tendsto (fun τ : ℝ≥0 ↦ yosidaStep φ τ x) (𝓝[>] 0) (𝓝 u₀) := by
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hex : ∀ n : ℕ, ∃ τ : ℝ≥0,
      0 < τ ∧ (τ : ℝ) < 1 / ((n : ℝ) + 1) ∧ ε ≤ dist (yosidaStep φ τ x) u₀ := fun n ↦ by
    have hmem : Ioo (0 : ℝ≥0) (Real.toNNReal (1 / ((n : ℝ) + 1))) ∈ 𝓝[>] (0 : ℝ≥0) :=
      Ioo_mem_nhdsGT (Real.toNNReal_pos.2 (by positivity))
    obtain ⟨τ, hτ_mem, hτ_dist⟩ := (frequently_iff.1 hfreq) hmem
    refine ⟨τ, hτ_mem.1, ?_, hτ_dist⟩
    have hlt := NNReal.coe_lt_coe.2 hτ_mem.2
    rwa [Real.coe_toNNReal _ (by positivity)] at hlt
  choose τseq hτpos hτlt hε_le using hex
  have hτseq : Tendsto τseq atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hτpos⟩
    rw [NNReal.tendsto_coe.symm, Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
    simp only [NNReal.coe_zero, Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)]
    have h1 : 1 / ((n : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      have hN' : 1 < (N : ℝ) * δ := (div_lt_iff₀ hδ).1 hN
      have hn' : (N : ℝ) ≤ n := Nat.cast_le.2 hn
      nlinarith
    exact (hτlt n).trans h1
  obtain ⟨ρ, -, hlim⟩ := yosidaStep_subseq_tendsto_minimalNorm hφ hconv hlsc hu₀ hmin hτseq
  have hev_lt : ∀ᶠ j in atTop, ‖yosidaStep φ (τseq (ρ j)) x - u₀‖ ^ 2 < ε ^ 2 := by
    have h := (Metric.tendsto_nhds.1 hlim) (ε ^ 2) (sq_pos_of_pos hε)
    filter_upwards [h] with j hj
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hj
  obtain ⟨j, hj⟩ := hev_lt.exists
  have hge := hε_le (ρ j)
  rw [dist_eq_norm] at hge
  nlinarith [sq_nonneg (‖yosidaStep φ (τseq (ρ j)) x - u₀‖ - ε)]

/-- **Strong convergence of the Yosida step at a single-valued subdifferential**: if
$\partial \varphi(x) = \{u\}$, then $A_\tau \varphi(x) \to u$ strongly as $\tau \to 0^+$. -/
theorem tendsto_yosidaStep_of_subdifferential_eq_singleton {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {x u : H} (hsub : TauCeti.subdifferential (innerₗ H) φ x = {u}) :
    Tendsto (fun τ : ℝ≥0 ↦ yosidaStep φ τ x) (𝓝[>] 0) (𝓝 u) :=
  tendsto_yosidaStep_minimalNorm_nhdsGT_zero hφ hconv hlsc (hsub ▸ mem_singleton u)
    fun v hv ↦ by rw [hsub, mem_singleton_iff] at hv; rw [hv]

/-- **Existence and uniqueness of the strong Yosida limit**: whenever $\partial \varphi(x)$ is
nonempty for proper, convex, lower semicontinuous $\varphi : H \to \overline{\mathbb{R}}$, there
exists a unique $u_0 \in \partial \varphi(x)$ such that $A_\tau \varphi(x) \to u_0$ as
$\tau \to 0^+$. -/
theorem existsUnique_tendsto_yosidaStep_nhdsGT_zero {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    {x : H} (hne : (TauCeti.subdifferential (innerₗ H) φ x).Nonempty) :
    ∃! u₀ : H, u₀ ∈ TauCeti.subdifferential (innerₗ H) φ x ∧
      Tendsto (fun τ : ℝ≥0 ↦ yosidaStep φ τ x) (𝓝[>] 0) (𝓝 u₀) := by
  obtain ⟨u₀, ⟨hu₀, hmin⟩, -⟩ := existsUnique_minimalNorm_subdifferential φ x hne
  exact ⟨u₀, ⟨hu₀, tendsto_yosidaStep_minimalNorm_nhdsGT_zero hφ hconv hlsc hu₀ hmin⟩,
    fun u₁ ⟨_, hlim₁⟩ ↦ tendsto_nhds_unique hlim₁
      (tendsto_yosidaStep_minimalNorm_nhdsGT_zero hφ hconv hlsc hu₀ hmin)⟩

end MinimalNormSubgradient

/-! ### 4. Fenchel conjugate of Moreau–Yosida regularization -/

section FenchelConjugateMoreauYosida

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma moreauYosida_add_smul_le (F : H → EReal) {τ : ℝ≥0} (hτ : 0 < τ) (z y : H) :
    TauCeti.moreauYosida F τ (z + (τ : ℝ) • y) ≤
      F z + (((τ : ℝ) / 2 * ‖y‖ ^ 2 : ℝ) : EReal) := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  refine (TauCeti.moreauYosida_le F τ (edist_ne_top (z + (τ : ℝ) • y) z)).trans_eq ?_
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, add_sub_cancel_left,
    norm_smul, Real.norm_of_nonneg hτ'.le, mul_pow]
  congr 2
  field_simp [hτ'.ne']

private lemma inner_le_inner_add_quad_add_pen {τ : ℝ} (hτ : 0 < τ) (x y z : H) :
    ⟪x, y⟫_ℝ ≤ ⟪z, y⟫_ℝ + (τ / 2 * ‖y‖ ^ 2 + ‖x - z‖ ^ 2 / (2 * τ)) := by
  have hsq : 0 ≤ ‖(x - z) - τ • y‖ ^ 2 / (2 * τ) := by positivity
  have hid : ‖(x - z) - τ • y‖ ^ 2 / (2 * τ) =
      ‖x - z‖ ^ 2 / (2 * τ) - ⟪x, y⟫_ℝ + ⟪z, y⟫_ℝ + τ / 2 * ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, inner_sub_left, norm_smul,
      Real.norm_of_nonneg hτ.le, mul_pow]
    field_simp [hτ.ne']
    ring
  linarith

/-- **Fenchel conjugate of Moreau–Yosida regularization** (Bauschke & Combettes 2017,
Proposition 13.24): for every functional $F : H \to \overline{\mathbb{R}}$ (without convexity
assumptions), every $\tau > 0$, and every $y \in H$,
$(e_\tau F)^\star(y) = F^\star(y) + \frac{\tau}{2}\|y\|^2$. -/
theorem fenchelConjugate_moreauYosida (F : H → EReal) {τ : ℝ≥0} (hτ : 0 < τ) (y : H) :
    TauCeti.fenchelConjugate (innerₗ H) (TauCeti.moreauYosida F τ) y =
      TauCeti.fenchelConjugate (innerₗ H) F y + (((τ : ℝ) / 2 * ‖y‖ ^ 2 : ℝ) : EReal) := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  set q : ℝ := (τ : ℝ) / 2 * ‖y‖ ^ 2
  by_cases htop : ∀ z : H, F z = ⊤
  · have hF_eq : F = ⊤ := funext htop
    have hM_eq : TauCeti.moreauYosida F τ = ⊤ := by
      ext x
      simp [hF_eq, TauCeti.moreauYosida_eq_iInf]
    rw [hM_eq]
    simp only [hF_eq, TauCeti.fenchelConjugate_top, EReal.bot_add]
  push Not at htop
  obtain ⟨z₀, hz₀⟩ := htop
  have hFstar_bot : TauCeti.fenchelConjugate (innerₗ H) F y ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ H) hz₀ y
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le (innerₗ H) fun x ↦ ?_
    rw [innerₗ_apply_apply]
    set C := TauCeti.fenchelConjugate (innerₗ H) F y + (q : EReal)
    have hC_bot : C ≠ ⊥ := EReal.add_ne_bot_iff.2 ⟨hFstar_bot, EReal.coe_ne_bot q⟩
    cases hC : C with
    | bot => exact absurd hC hC_bot
    | top => exact le_top
    | coe c =>
      refine (EReal.sub_le_iff_le_add (Or.inr (EReal.coe_ne_top c))
        (Or.inr (EReal.coe_ne_bot c))).2 ?_
      have hle_iInf : ((⟪x, y⟫_ℝ - c : ℝ) : EReal) ≤ TauCeti.moreauYosida F τ x := by
        rw [TauCeti.moreauYosida_eq_iInf]
        refine le_iInf fun z ↦ ?_
        rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm]
        cases hFz : F z with
        | top =>
          rw [EReal.top_add_coe]
          exact le_top
        | bot =>
          have htop_star : TauCeti.fenchelConjugate (innerₗ H) F y = ⊤ :=
            TauCeti.fenchelConjugate_eq_top_of_eq_bot (innerₗ H) hFz y
          simp only [C, htop_star, EReal.top_add_coe] at hC
          exact absurd hC (EReal.top_ne_coe c)
        | coe a =>
          have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ H) F z y
          rw [innerₗ_apply_apply, hFz, ← EReal.coe_sub] at hsub
          have hle_C : ((⟪z, y⟫_ℝ - a + q : ℝ) : EReal) ≤ (c : EReal) := by
            rw [← hC, EReal.coe_add]
            exact add_le_add_left hsub (q : EReal)
          rw [EReal.coe_le_coe_iff] at hle_C
          rw [← EReal.coe_add, EReal.coe_le_coe_iff]
          have hid := inner_le_inner_add_quad_add_pen hτ' x y z
          dsimp only [q] at hle_C
          linarith
      calc ((⟪x, y⟫_ℝ : ℝ) : EReal) = ((c + (⟪x, y⟫_ℝ - c) : ℝ) : EReal) := by
            congr 1; ring
        _ = (c : EReal) + ((⟪x, y⟫_ℝ - c : ℝ) : EReal) := EReal.coe_add c _
        _ ≤ (c : EReal) + TauCeti.moreauYosida F τ x := add_le_add_right hle_iInf _
  · have hsupp : ∀ z : H, ((⟪z, y⟫_ℝ : ℝ) : EReal) - F z + (q : EReal) ≤
        TauCeti.fenchelConjugate (innerₗ H) (TauCeti.moreauYosida F τ) y := fun z ↦ by
      set x := z + (τ : ℝ) • y
      have hmx := moreauYosida_add_smul_le F hτ z y
      have hsubx := TauCeti.sub_le_fenchelConjugate (innerₗ H) (TauCeti.moreauYosida F τ) x y
      rw [innerₗ_apply_apply] at hsubx
      have hinner_x : ⟪x, y⟫_ℝ = ⟪z, y⟫_ℝ + 2 * q := by
        dsimp only [x, q]
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        ring
      cases hFz : F z with
      | top => simp
      | bot =>
        rw [hFz, EReal.bot_add] at hmx
        have hmx_bot : TauCeti.moreauYosida F τ x = ⊥ := le_bot_iff.1 hmx
        rw [hmx_bot, EReal.coe_sub_bot] at hsubx
        simpa using hsubx
      | coe a =>
        rw [hFz, ← EReal.coe_add] at hmx
        have hsub_le : ((⟪x, y⟫_ℝ - (a + q) : ℝ) : EReal) ≤
            ((⟪x, y⟫_ℝ : ℝ) : EReal) - TauCeti.moreauYosida F τ x := by
          rw [EReal.coe_sub]
          exact EReal.sub_le_sub le_rfl hmx
        have hrew : ((⟪z, y⟫_ℝ : ℝ) : EReal) - (a : EReal) + (q : EReal) =
            ((⟪x, y⟫_ℝ - (a + q) : ℝ) : EReal) := by
          rw [← EReal.coe_sub, ← EReal.coe_add]
          congr 1
          linarith
        rw [hrew]
        exact hsub_le.trans hsubx
    cases hM : TauCeti.fenchelConjugate (innerₗ H) (TauCeti.moreauYosida F τ) y with
    | bot =>
      have h0 := hsupp z₀
      rw [hM, le_bot_iff] at h0
      cases hFz₀ : F z₀ <;> simp [hFz₀, ← EReal.coe_sub] at h0 hz₀
    | top => simp
    | coe r =>
      have hle_r : TauCeti.fenchelConjugate (innerₗ H) F y ≤ ((r - q : ℝ) : EReal) := by
        rw [TauCeti.fenchelConjugate_apply (innerₗ H) F y]
        refine iSup_le fun z ↦ ?_
        rw [innerₗ_apply_apply]
        have hz := hsupp z
        rw [hM] at hz
        cases hFz : F z with
        | top => simp
        | bot => simp [hFz] at hz
        | coe a =>
          simp only [hFz, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff] at hz ⊢
          linarith
      cases hFs : TauCeti.fenchelConjugate (innerₗ H) F y with
      | bot => exact absurd hFs hFstar_bot
      | top =>
        rw [hFs] at hle_r
        exact absurd (top_le_iff.1 hle_r) (EReal.coe_ne_top _)
      | coe s =>
        rw [hFs, EReal.coe_le_coe_iff] at hle_r
        rw [← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith

/-- **Subtraction form of the Fenchel conjugate of Moreau–Yosida regularization**: for every
$F : H \to \overline{\mathbb{R}}$, $\tau > 0$, and $y \in H$,
$(e_\tau F)^\star(y) - \frac{\tau}{2}\|y\|^2 = F^\star(y)$. -/
theorem fenchelConjugate_moreauYosida_sub (F : H → EReal) {τ : ℝ≥0} (hτ : 0 < τ) (y : H) :
    TauCeti.fenchelConjugate (innerₗ H) (TauCeti.moreauYosida F τ) y -
        (((τ : ℝ) / 2 * ‖y‖ ^ 2 : ℝ) : EReal) =
      TauCeti.fenchelConjugate (innerₗ H) F y := by
  rw [fenchelConjugate_moreauYosida F hτ y, sub_eq_add_neg, add_assoc, ← EReal.coe_neg,
    ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]

end FenchelConjugateMoreauYosida

/-! ### 5. Base-case and sharpness witnesses -/

section Witnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Explicit Yosida step for the quadratic potential $\varphi(z) = \frac{1}{2}\|z\|^2$:
$A_\tau \varphi(x) = (1 + \tau)^{-1} x$ for every $\tau > 0$ and $x \in H$. -/
theorem yosidaStep_half_norm_sq {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    yosidaStep (fun z : H ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)) τ x = (1 + (τ : ℝ))⁻¹ • x := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have h1τ : (0 : ℝ) < 1 + (τ : ℝ) := by positivity
  rw [yosidaStep_def, TauCeti.proximalMap_half_norm_sq]
  conv_lhs => rw [show x - (1 + (τ : ℝ))⁻¹ • x = (1 - (1 + (τ : ℝ))⁻¹) • x by
    rw [sub_smul, one_smul]]
  rw [smul_smul]
  congr 1
  field_simp [hτ'.ne', h1τ.ne']
  ring

/-- Base-case strong Yosida convergence for $\varphi(z) = \frac{1}{2}\|z\|^2$:
$A_\tau \varphi(x) \to x$ as $\tau \to 0^+$ for every $x \in H$. -/
theorem tendsto_yosidaStep_half_norm_sq_nhdsGT_zero (x : H) :
    Tendsto (fun τ : ℝ≥0 ↦ yosidaStep (fun z : H ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)) τ x)
      (𝓝[>] (0 : ℝ≥0)) (𝓝 x) := by
  have hτ_zero : Tendsto (fun τ : ℝ≥0 ↦ (τ : ℝ)) (𝓝[>] (0 : ℝ≥0)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds continuous_subtype_val.continuousAt
  have hcoeff : Tendsto (fun τ : ℝ≥0 ↦ (1 + (τ : ℝ))⁻¹) (𝓝[>] (0 : ℝ≥0)) (𝓝 1) := by
    have h1 : Tendsto (fun τ : ℝ≥0 ↦ (1 + (τ : ℝ))⁻¹) (𝓝[>] (0 : ℝ≥0)) (𝓝 ((1 + (0 : ℝ))⁻¹)) :=
      (tendsto_const_nhds.add hτ_zero).inv₀ (by norm_num)
    simpa using h1
  have hsmul : Tendsto (fun τ : ℝ≥0 ↦ (1 + (τ : ℝ))⁻¹ • x) (𝓝[>] (0 : ℝ≥0)) (𝓝 ((1 : ℝ) • x)) :=
    hcoeff.smul tendsto_const_nhds
  rw [one_smul] at hsmul
  refine hsmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact (yosidaStep_half_norm_sq hτ x).symm

/-- For the characteristic indicator $\delta_{\{0\}}$ of $\{0\} \subseteq H$ and every $\tau > 0$,
$\mathrm{prox}_{\tau \delta_{\{0\}}}(x) = 0$ for all $x \in H$. -/
theorem proximalMap_indicatorZero [CompleteSpace H] {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    TauCeti.proximalMap
      (fun z : H ↦ by classical exact if z = 0 then (0 : EReal) else ⊤) τ x = 0 := by
  classical
  let δ₀ : H → EReal := fun z ↦ if z = 0 then (0 : EReal) else ⊤
  have hprop : TauCeti.IsProper δ₀ :=
    TauCeti.isProper_iff.2 ⟨fun z ↦ by dsimp only [δ₀]; split_ifs <;> simp, 0, by simp [δ₀]⟩
  have hconv : Convex ℝ {p : H × ℝ | δ₀ p.1 ≤ p.2} := by
    intro p hp q hq a b ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, δ₀] at hp hq ⊢
    by_cases hp0 : p.1 = 0 <;> by_cases hq0 : q.1 = 0
    · simp only [hp0, hq0, smul_zero, add_zero, ↓reduceIte] at hp hq ⊢
      rw [EReal.coe_nonneg] at hp hq ⊢
      exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)
    · simp [hq0] at hq
    · simp [hp0] at hp
    · simp [hp0] at hp
  have hlsc : LowerSemicontinuous δ₀ := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro c
    cases c with
    | bot =>
      have : δ₀ ⁻¹' Ioi ⊥ = univ :=
        eq_univ_of_forall fun z ↦ bot_lt_iff_ne_bot.2 (hprop.ne_bot z)
      rw [this]; exact isOpen_univ
    | top =>
      have : δ₀ ⁻¹' Ioi ⊤ = ∅ := eq_empty_of_forall_notMem fun z (hz : ⊤ < δ₀ z) ↦ not_top_lt hz
      rw [this]; exact isOpen_empty
    | coe r =>
      by_cases hr : r < 0
      · have : δ₀ ⁻¹' Ioi (r : EReal) = univ := eq_univ_of_forall fun z ↦ by
          change (r : EReal) < δ₀ z
          dsimp only [δ₀]
          split_ifs
          · exact EReal.coe_lt_coe_iff.2 hr
          · exact EReal.coe_lt_top r
        rw [this]; exact isOpen_univ
      · push Not at hr
        have : δ₀ ⁻¹' Ioi (r : EReal) = ({0} : Set H)ᶜ := by
          ext z
          simp only [mem_preimage, mem_Ioi, mem_compl_iff, mem_singleton_iff, δ₀]
          by_cases hz : z = 0 <;> simp [hz, not_lt.2 hr]
        rw [this]; exact isClosed_singleton.isOpen_compl
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hconv hlsc hτ,
    TauCeti.mem_moreauYosidaResolvent_iff]
  refine ⟨edist_ne_top x 0, fun z _ ↦ ?_⟩
  by_cases hz : z = 0
  · subst hz; exact le_rfl
  · simp [δ₀, hz]

/-- **Sharpness of effective-domain assumption**: on any real Hilbert space $H$, for
$\delta_{\{0\}}$ and any $x \ne 0$, $\mathrm{prox}_{\tau \delta_{\{0\}}}(x) = 0$ does not
converge to $x$ as $\tau \to 0^+$. -/
theorem not_tendsto_proximalMap_indicatorZero_nhdsGT_zero [CompleteSpace H]
    {x : H} (hx : x ≠ 0) :
    ¬ Tendsto
      (fun τ : ℝ≥0 ↦
        TauCeti.proximalMap (fun z : H ↦ by classical exact if z = 0 then (0 : EReal) else ⊤) τ x)
      (𝓝[>] 0) (𝓝 x) := by
  intro hlim
  have hev : ∀ᶠ τ : ℝ≥0 in 𝓝[>] 0,
      TauCeti.proximalMap
        (fun z : H ↦ by classical exact if z = 0 then (0 : EReal) else ⊤) τ x = 0 :=
    eventually_nhdsWithin_of_forall fun _ hτ ↦ proximalMap_indicatorZero hτ x
  have hzero : Tendsto
      (fun τ : ℝ≥0 ↦
        TauCeti.proximalMap (fun z : H ↦ by classical exact if z = 0 then (0 : EReal) else ⊤) τ x)
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  exact hx (tendsto_nhds_unique hlim hzero)

/-- Non-vacuous sharpness witness on any nontrivial real Hilbert space $H$: there exists $x \ne 0$
such that $\mathrm{prox}_{\tau \delta_{\{0\}}}(x)$ fails to converge to $x$ as $\tau \to 0^+$. -/
theorem exists_nontrivial_not_tendsto_proximalMap_indicatorZero_nhdsGT_zero
    [CompleteSpace H] [Nontrivial H] :
    ∃ x : H, x ≠ 0 ∧ ¬ Tendsto
      (fun τ : ℝ≥0 ↦
        TauCeti.proximalMap (fun z : H ↦ by classical exact if z = 0 then (0 : EReal) else ⊤) τ x)
      (𝓝[>] 0) (𝓝 x) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  exact ⟨x, hx, not_tendsto_proximalMap_indicatorZero_nhdsGT_zero hx⟩

end Witnesses

end VariationalAnalysis
