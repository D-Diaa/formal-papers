module

public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import PaperLib.Optimization.MonotoneOperator.Yosida
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Singular One-Dimensional Maximal Monotone Graphs, Yosida Regularization, and Nemytskii Closedness

One-dimensional maximal monotone graphs $\alpha : \mathbb{R} \to \mathcal{P}(\mathbb{R})$, their
effective domains (using `MonotoneOperator.effectiveDomain` from `ResolventCalculus`) and
minimal-norm sections $\alpha^0$, order and derivative properties of scalar resolvents and Yosida
$\varepsilon$-uniform barriers on open intervals $(a, b)$, convex primitives $\hat\alpha$ and
Yosida primitives $\hat\alpha_\varepsilon$ with a scalar AC chain rule, $L^2(\mu)$ weak-strong
Nemytskii graph closedness, and logarithmic/multivalued witnesses on $(0, 1)$.

## Main declarations

- Minimal-norm section (on `effectiveDomain` from `ResolventCalculus`): `minimalSection`,
  `IsMaximalMonotone.minimalSection_mem`, `IsMaximalMonotone.norm_minimalSection_le`,
  `IsMaximalMonotone.abs_minimalSection_le`, `IsMaximalMonotone.minimalSection_eq_of_singleton`,
  `IsMaximalMonotone.monotoneOn_minimalSection`.
- Scalar resolvent & Yosida order/bounds: `IsSetMonotone.le_of_lt_of_mem`,
  `IsMaximalMonotone.resolvent_mem_effectiveDomain`, `IsMaximalMonotone.monotone_resolvent_real`,
  `IsMaximalMonotone.monotone_yosidaApprox_real`, `IsMaximalMonotone.ae_deriv_yosidaApprox_nonneg`,
  `IsMaximalMonotone.ae_deriv_yosidaApprox_le_inv`, `IsMaximalMonotone.abs_yosidaApprox_le_of_mem`,
  `IsMaximalMonotone.abs_yosidaApprox_le_abs_minimalSection`, signed bounds
  (`yosidaApprox_le_zero_of_mem_nonpos`, `le_yosidaApprox_of_mem_nonpos`,
  `zero_le_yosidaApprox_of_mem_nonneg`, `yosidaApprox_le_of_mem_nonneg`), and
  `IsMaximalMonotone.yosidaApprox_mem_Icc_of_mem_endpoints`.
- Automatic boundary blow-up & uniform barriers on `(a, b)`:
  `IsMaximalMonotone.exists_mem_Ioo_forall_le`, `IsMaximalMonotone.exists_mem_Ioo_forall_ge`,
  `IsMaximalMonotone.tendsto_minimalSection_atBot_nhdsGT`,
  `IsMaximalMonotone.tendsto_minimalSection_atTop_nhdsLT`,
  `IsMaximalMonotone.exists_barrier_left_yosidaApprox`,
  `IsMaximalMonotone.exists_barrier_right_yosidaApprox`,
  `IsMaximalMonotone.yosidaApprox_bdd_on_Icc`.
- Primitives & scalar AC chain rule: `primitiveOnIoo`, `yosidaPrimitive`,
  `IsMaximalMonotone.hasDerivAt_yosidaPrimitive`, `IsMaximalMonotone.convexOn_yosidaPrimitive`,
  `IsMaximalMonotone.tendsto_yosidaPrimitive_nhdsGT_zero`,
  `IsMaximalMonotone.yosidaPrimitive_bdd_on_Icc`, `IsMaximalMonotone.subgradient_primitiveOnIoo`,
  `IsMaximalMonotone.convexOn_primitiveOnIoo`, `IsMaximalMonotone.continuousOn_primitiveOnIoo`,
  `IsMaximalMonotone.integral_mul_deriv_eq_sub_primitiveOnIoo`.
- $L^2(\mu)$ Nemytskii graph closedness: `IsMaximalMonotone.ae_mem_of_tendsto_L2_weak_strong`,
  `IsMaximalMonotone.ae_mem_of_tendsto_yosidaApprox_weak_strong`.
- Witnesses: `logMixingDeriv`, `logMixingGraph`, `effectiveDomain_logMixingGraph`,
  `strictMonoOn_logMixingDeriv`, `isMaximalMonotone_logMixingGraph`,
  `primitiveOnIoo_logMixingGraph`, `logMixingJumpGraph`, `effectiveDomain_logMixingJumpGraph`,
  `isMaximalMonotone_logMixingJumpGraph`, `exists_nontrivial_multivalued_singular_graph`,
  `exists_nontrivial_setMonotone_effectiveDomain_Ioo_not_maximal`.
-/

@[expose] public section

open Bornology Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace MonotoneOperator

/-! ### Minimal-Norm Section -/

section DomainAndSection

/-- The minimal-norm section $A^0(x) = P_{A(x)}(0)$ of a set-valued operator $A$. -/
noncomputable def minimalSection {H : Type*} [PseudoMetricSpace H] [Zero H]
    (A : H → Set H) (x : H) : H := Metric.nearestPointProj (A x) 0

/-- Definitional unfolding of `MonotoneOperator.minimalSection`. -/
theorem minimalSection_def {H : Type*} [PseudoMetricSpace H] [Zero H]
    (A : H → Set H) (x : H) : minimalSection A x = Metric.nearestPointProj (A x) 0 := rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For maximally monotone $A$ and $x \in D(A)$, $A^0(x) \in A(x)$. -/
theorem IsMaximalMonotone.minimalSection_mem {A : H → Set H} (hA : IsMaximalMonotone A)
    {x : H} (hx : x ∈ effectiveDomain A) : minimalSection A x ∈ A x :=
  hA.nearestPointProj_apply_mem hx 0

/-- For maximally monotone $A$, $A^0(x)$ has minimal norm among all elements of $A(x)$. -/
theorem IsMaximalMonotone.norm_minimalSection_le {A : H → Set H} (hA : IsMaximalMonotone A)
    {x y : H} (hy : y ∈ A x) : ‖minimalSection A x‖ ≤ ‖y‖ := by
  have hunp : (0 : H) ∈ Metric.unpSet (A x) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex ⟨y, hy⟩ (hA.isClosed_apply x) (hA.convex_apply x)]
    trivial
  rw [minimalSection_def, ← dist_zero_left, Metric.dist_nearestPointProj_of_mem_unpSet hunp,
    ← dist_zero_left]
  exact Metric.infDist_le_dist_of_mem hy

/-- Scalar minimal-modulus property: for maximally monotone $\alpha$ on $\mathbb{R}$ and
$y \in \alpha(r)$, $|\alpha^0(r)| \le |y|$. -/
theorem IsMaximalMonotone.abs_minimalSection_le {α : ℝ → Set ℝ} (hα : IsMaximalMonotone α)
    {r y : ℝ} (hy : y ∈ α r) : |minimalSection α r| ≤ |y| := by
  simpa only [Real.norm_eq_abs] using hα.norm_minimalSection_le hy

/-- If $A(x) = \{y\}$ is a singleton for a maximally monotone operator $A$, then $A^0(x) = y$. -/
theorem IsMaximalMonotone.minimalSection_eq_of_singleton {A : H → Set H}
    (hA : IsMaximalMonotone A) {x y : H} (hAx : A x = {y}) : minimalSection A x = y := by
  simpa [hAx] using hA.minimalSection_mem (x := x) (by simp [hAx])

end DomainAndSection

/-! ### Scalar Monotonicity, Resolvents, and Yosida Approximations -/

section ScalarYosida

/-- On $\mathbb{R}$, monotonicity of $\alpha$ means $r_1 < r_2$, $y_1 \in \alpha(r_1)$,
$y_2 \in \alpha(r_2) \implies y_1 \le y_2$. -/
theorem IsSetMonotone.le_of_lt_of_mem {α : ℝ → Set ℝ} (hα : IsSetMonotone α)
    {r₁ r₂ y₁ y₂ : ℝ} (hr : r₁ < r₂) (hy₁ : y₁ ∈ α r₁) (hy₂ : y₂ ∈ α r₂) : y₁ ≤ y₂ := by
  have hmono := hα hy₂ hy₁
  simp only [RCLike.inner_apply, conj_trivial] at hmono
  linarith [nonneg_of_mul_nonneg_left hmono (sub_pos.mpr hr)]

/-- The minimal-norm section $\alpha^0$ of a maximally monotone graph on $\mathbb{R}$ is monotone
on $D(\alpha)$. -/
theorem IsMaximalMonotone.monotoneOn_minimalSection {α : ℝ → Set ℝ} (hα : IsMaximalMonotone α) :
    MonotoneOn (minimalSection α) (effectiveDomain α) := fun _ hr₁ _ hr₂ hle ↦
  hle.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
    hα.isSetMonotone.le_of_lt_of_mem hlt (hα.minimalSection_mem hr₁) (hα.minimalSection_mem hr₂)

/-- For maximally monotone $\alpha$ on $\mathbb{R}$ and $\varepsilon > 0$, $J_{\varepsilon\alpha}(r)
\in D(\alpha)$. -/
theorem IsMaximalMonotone.resolvent_mem_effectiveDomain {α : ℝ → Set ℝ} (hα : IsMaximalMonotone α)
    {ε : ℝ} (hε : 0 < ε) (r : ℝ) : resolvent α ε r ∈ effectiveDomain α :=
  ⟨yosidaApprox α ε r, yosidaApprox_mem_resolvent hα hε r⟩

/-- For maximally monotone $\alpha$ on $\mathbb{R}$ and $\varepsilon > 0$, $J_{\varepsilon\alpha}$
is monotone. -/
theorem IsMaximalMonotone.monotone_resolvent_real {α : ℝ → Set ℝ} (hα : IsMaximalMonotone α)
    {ε : ℝ} (hε : 0 < ε) : Monotone (resolvent α ε) := fun r₁ r₂ hr ↦ by
  have hfn := (hα.isFirmlyNonexpansive_resolvent hε).isMonotoneOperator r₂ r₁
  simp only [RCLike.inner_apply, conj_trivial] at hfn
  rcases hr.eq_or_lt with rfl | hlt
  · exact le_rfl
  · linarith [nonneg_of_mul_nonneg_left (a := resolvent α ε r₂ - resolvent α ε r₁)
      (by nlinarith) (sub_pos.mpr hlt)]

/-- For maximally monotone $\alpha$ on $\mathbb{R}$ and $\varepsilon > 0$, ${}^\varepsilon\alpha$
is monotone. -/
theorem IsMaximalMonotone.monotone_yosidaApprox_real {α : ℝ → Set ℝ} (hα : IsMaximalMonotone α)
    {ε : ℝ} (hε : 0 < ε) : Monotone (yosidaApprox α ε) := fun r₁ r₂ hr ↦ by
  have hmono := (hα.isCocoercive_yosidaApprox hε).isMonotoneOperator hε.le r₂ r₁
  simp only [RCLike.inner_apply, conj_trivial] at hmono
  rcases hr.eq_or_lt with rfl | hlt
  · exact le_rfl
  · linarith [nonneg_of_mul_nonneg_left (a := yosidaApprox α ε r₂ - yosidaApprox α ε r₁)
      (by nlinarith) (sub_pos.mpr hlt)]

/-- For maximally monotone $\alpha$ on $\mathbb{R}$ and $\varepsilon > 0$,
$0 \le ({}^\varepsilon\alpha)'$ a.e. -/
theorem IsMaximalMonotone.ae_deriv_yosidaApprox_nonneg {α : ℝ → Set ℝ}
    (hα : IsMaximalMonotone α) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ r : ℝ, 0 ≤ deriv (yosidaApprox α ε) r := by
  have hmono := hα.monotone_yosidaApprox_real hε
  filter_upwards [(hα.lipschitzWith_yosidaApprox hε).ae_differentiableAt_real] with r hr
  refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hr.hasDerivAt).2 ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hmono (le_of_lt hs))) (sub_pos.mpr hs).le

/-- For maximally monotone $\alpha$ on $\mathbb{R}$ and $\varepsilon > 0$,
$({}^\varepsilon\alpha)' \le \varepsilon^{-1}$ a.e. -/
theorem IsMaximalMonotone.ae_deriv_yosidaApprox_le_inv {α : ℝ → Set ℝ}
    (hα : IsMaximalMonotone α) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ r : ℝ, deriv (yosidaApprox α ε) r ≤ ε⁻¹ := by
  have hlip := hα.lipschitzWith_yosidaApprox hε
  filter_upwards [hlip.ae_differentiableAt_real] with r _
  have hnorm : ‖deriv (yosidaApprox α ε) r‖ ≤ (⟨ε⁻¹, inv_nonneg.mpr hε.le⟩ : ℝ≥0) :=
    norm_deriv_le_of_lipschitz hlip
  rw [Real.norm_eq_abs] at hnorm; exact (le_abs_self _).trans hnorm

private lemma sq_yosidaApprox_le_mul {α : ℝ → Set ℝ} (hα : IsMaximalMonotone α)
    {ε : ℝ} (hε : 0 < ε) {r y : ℝ} (hy : y ∈ α r) :
    (yosidaApprox α ε r) ^ 2 ≤ yosidaApprox α ε r * y := by
  have hmono := hα.isSetMonotone hy (yosidaApprox_mem_resolvent hα hε r)
  simp only [RCLike.inner_apply, conj_trivial] at hmono
  have hdiff : r - resolvent α ε r = ε * yosidaApprox α ε r := by
    rw [yosidaApprox_apply, smul_eq_mul, mul_inv_cancel_left₀ hε.ne']
  rw [hdiff, show (y - yosidaApprox α ε r) * (ε * yosidaApprox α ε r) =
    ε * (yosidaApprox α ε r * (y - yosidaApprox α ε r)) by ring] at hmono
  nlinarith [nonneg_of_mul_nonneg_right hmono hε]

/-- Pointwise modulus domination: for maximally monotone $\alpha$ on $\mathbb{R}$,
$\varepsilon > 0$, and $y \in \alpha(r)$, $|{}^\varepsilon\alpha(r)| \le |y|$. -/
theorem IsMaximalMonotone.abs_yosidaApprox_le_of_mem {α : ℝ → Set ℝ} (hα : IsMaximalMonotone α)
    {ε : ℝ} (hε : 0 < ε) {r y : ℝ} (hy : y ∈ α r) : |yosidaApprox α ε r| ≤ |y| := by
  have habs : |yosidaApprox α ε r| ^ 2 ≤ |yosidaApprox α ε r| * |y| := by
    rw [sq_abs]
    exact (sq_yosidaApprox_le_mul hα hε hy).trans (by rw [← abs_mul]; exact le_abs_self _)
  rcases eq_or_lt_of_le (abs_nonneg (yosidaApprox α ε r)) with h0 | hpos
  · rw [← h0]; exact abs_nonneg y
  · nlinarith

/-- Pointwise modulus domination by the minimal-norm section: for $r \in D(\alpha)$ and
$\varepsilon > 0$, $|{}^\varepsilon\alpha(r)| \le |\alpha^0(r)|$. -/
theorem IsMaximalMonotone.abs_yosidaApprox_le_abs_minimalSection {α : ℝ → Set ℝ}
    (hα : IsMaximalMonotone α) {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : r ∈ effectiveDomain α) :
    |yosidaApprox α ε r| ≤ |minimalSection α r| :=
  hα.abs_yosidaApprox_le_of_mem hε (hα.minimalSection_mem hr)

/-- Signed upper bound: if $y \in \alpha(r)$ with $y \le 0$ and $\varepsilon > 0$, then
${}^\varepsilon\alpha(r) \le 0$. -/
theorem IsMaximalMonotone.yosidaApprox_le_zero_of_mem_nonpos {α : ℝ → Set ℝ}
    (hα : IsMaximalMonotone α) {ε : ℝ} (hε : 0 < ε) {r y : ℝ} (hy : y ∈ α r) (hy0 : y ≤ 0) :
    yosidaApprox α ε r ≤ 0 := by
  have hsq := sq_yosidaApprox_le_mul hα hε hy
  by_contra hpos; push Not at hpos
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hpos.le hy0]

/-- Signed lower bound: if $y \in \alpha(r)$ with $y \le 0$ and $\varepsilon > 0$, then
$y \le {}^\varepsilon\alpha(r)$. -/
theorem IsMaximalMonotone.le_yosidaApprox_of_mem_nonpos {α : ℝ → Set ℝ}
    (hα : IsMaximalMonotone α) {ε : ℝ} (hε : 0 < ε) {r y : ℝ} (hy : y ∈ α r) (hy0 : y ≤ 0) :
    y ≤ yosidaApprox α ε r := by
  have habs := hα.abs_yosidaApprox_le_of_mem hε hy
  rw [abs_of_nonpos (hα.yosidaApprox_le_zero_of_mem_nonpos hε hy hy0), abs_of_nonpos hy0] at habs
  linarith

/-- Signed lower bound: if $y \in \alpha(r)$ with $0 \le y$ and $\varepsilon > 0$, then
$0 \le {}^\varepsilon\alpha(r)$. -/
theorem IsMaximalMonotone.zero_le_yosidaApprox_of_mem_nonneg {α : ℝ → Set ℝ}
    (hα : IsMaximalMonotone α) {ε : ℝ} (hε : 0 < ε) {r y : ℝ} (hy : y ∈ α r) (hy0 : 0 ≤ y) :
    0 ≤ yosidaApprox α ε r := by
  have hsq := sq_yosidaApprox_le_mul hα hε hy
  by_contra hneg; push Not at hneg
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hneg.le hy0]

/-- Signed upper bound: if $y \in \alpha(r)$ with $0 \le y$ and $\varepsilon > 0$, then
${}^\varepsilon\alpha(r) \le y$. -/
theorem IsMaximalMonotone.yosidaApprox_le_of_mem_nonneg {α : ℝ → Set ℝ}
    (hα : IsMaximalMonotone α) {ε : ℝ} (hε : 0 < ε) {r y : ℝ} (hy : y ∈ α r) (hy0 : 0 ≤ y) :
    yosidaApprox α ε r ≤ y := by
  have habs := hα.abs_yosidaApprox_le_of_mem hε hy
  rwa [abs_of_nonneg (hα.zero_le_yosidaApprox_of_mem_nonneg hε hy hy0), abs_of_nonneg hy0] at habs

/-- Uniform $\varepsilon$-independent enclosure on an interval $[r_1, r_2]$: if
$y_1 \in \alpha(r_1)$ with $y_1 \le 0$ and $y_2 \in \alpha(r_2)$ with $0 \le y_2$, then for every
$\varepsilon > 0$ and every $r \in [r_1, r_2]$, ${}^\varepsilon\alpha(r) \in [y_1, y_2]$. -/
theorem IsMaximalMonotone.yosidaApprox_mem_Icc_of_mem_endpoints {α : ℝ → Set ℝ}
    (hα : IsMaximalMonotone α) {ε : ℝ} (hε : 0 < ε) {r₁ r₂ y₁ y₂ r : ℝ}
    (hy₁ : y₁ ∈ α r₁) (hy₁0 : y₁ ≤ 0) (hy₂ : y₂ ∈ α r₂) (hy₂0 : 0 ≤ y₂) (hr : r ∈ Icc r₁ r₂) :
    yosidaApprox α ε r ∈ Icc y₁ y₂ :=
  ⟨(hα.le_yosidaApprox_of_mem_nonpos hε hy₁ hy₁0).trans (hα.monotone_yosidaApprox_real hε hr.1),
    (hα.monotone_yosidaApprox_real hε hr.2).trans (hα.yosidaApprox_le_of_mem_nonneg hε hy₂ hy₂0)⟩

end ScalarYosida

/-! ### Automatic Boundary Blow-Up and Uniform Barriers on Open Intervals -/

section SingularOpenInterval

/-- Automatic left boundary blow-up: if $\alpha$ is maximally monotone on $\mathbb{R}$ with
$D(\alpha) = (a, b)$, then for every $M \in \mathbb{R}$ there exists $r \in (a, b)$ with
$\forall y \in \alpha(r),\, y \le M$. -/
theorem IsMaximalMonotone.exists_mem_Ioo_forall_le {α : ℝ → Set ℝ} (hα : IsMaximalMonotone α)
    {a b : ℝ} (hdom : effectiveDomain α = Ioo a b) (M : ℝ) :
    ∃ r ∈ Ioo a b, ∀ y ∈ α r, y ≤ M := by
  by_contra hno; push Not at hno
  have ha_mem : M - 1 ∈ α a := hα.mem_of_monotone fun s v hv ↦ by
    have hs_Ioo : s ∈ Ioo a b := hdom ▸ (⟨v, hv⟩ : s ∈ effectiveDomain α)
    obtain ⟨y, hy_mem, hy_gt⟩ := hno ((a + s) / 2)
      ⟨by linarith [hs_Ioo.1], by linarith [hs_Ioo.1, hs_Ioo.2]⟩
    have hv_ge := hα.isSetMonotone.le_of_lt_of_mem (by linarith [hs_Ioo.1]) hy_mem hv
    simp only [RCLike.inner_apply, conj_trivial]; nlinarith [hs_Ioo.1]
  exact lt_irrefl a ((Set.ext_iff.mp hdom a).mp ⟨M - 1, ha_mem⟩).1

/-- Automatic right boundary blow-up: if $\alpha$ is maximally monotone on $\mathbb{R}$ with
$D(\alpha) = (a, b)$, then for every $M \in \mathbb{R}$ there exists $r \in (a, b)$ with
$\forall y \in \alpha(r),\, M \le y$. -/
theorem IsMaximalMonotone.exists_mem_Ioo_forall_ge {α : ℝ → Set ℝ} (hα : IsMaximalMonotone α)
    {a b : ℝ} (hdom : effectiveDomain α = Ioo a b) (M : ℝ) :
    ∃ r ∈ Ioo a b, ∀ y ∈ α r, M ≤ y := by
  by_contra hno; push Not at hno
  have hb_mem : M + 1 ∈ α b := hα.mem_of_monotone fun s v hv ↦ by
    have hs_Ioo : s ∈ Ioo a b := hdom ▸ (⟨v, hv⟩ : s ∈ effectiveDomain α)
    obtain ⟨y, hy_mem, hy_lt⟩ := hno ((s + b) / 2)
      ⟨by linarith [hs_Ioo.1, hs_Ioo.2], by linarith [hs_Ioo.2]⟩
    have hv_le := hα.isSetMonotone.le_of_lt_of_mem (by linarith [hs_Ioo.2]) hv hy_mem
    simp only [RCLike.inner_apply, conj_trivial]; nlinarith [hs_Ioo.2]
  exact lt_irrefl b ((Set.ext_iff.mp hdom b).mp ⟨M + 1, hb_mem⟩).2

/-- Automatic divergence to $-\infty$ of $\alpha^0(r)$ as $r \to a^+$ when $D(\alpha) = (a, b)$. -/
theorem IsMaximalMonotone.tendsto_minimalSection_atBot_nhdsGT {α : ℝ → Set ℝ}
    (hα : IsMaximalMonotone α) {a b : ℝ} (hdom : effectiveDomain α = Ioo a b) :
    Tendsto (minimalSection α) (𝓝[>] a) atBot := by
  rw [tendsto_atBot]; intro M
  obtain ⟨r₀, hr₀, hle⟩ := hα.exists_mem_Ioo_forall_le hdom M
  filter_upwards [Ioo_mem_nhdsGT hr₀.1] with r hr
  exact (hα.monotoneOn_minimalSection (hdom.symm ▸ ⟨hr.1, hr.2.trans hr₀.2⟩)
    (hdom.symm ▸ hr₀) hr.2.le).trans (hle _ (hα.minimalSection_mem (hdom.symm ▸ hr₀)))

/-- Automatic divergence to $+\infty$ of $\alpha^0(r)$ as $r \to b^-$ when $D(\alpha) = (a, b)$. -/
theorem IsMaximalMonotone.tendsto_minimalSection_atTop_nhdsLT {α : ℝ → Set ℝ}
    (hα : IsMaximalMonotone α) {a b : ℝ} (hdom : effectiveDomain α = Ioo a b) :
    Tendsto (minimalSection α) (𝓝[<] b) atTop := by
  rw [tendsto_atTop]; intro M
  obtain ⟨r₀, hr₀, hge⟩ := hα.exists_mem_Ioo_forall_ge hdom M
  filter_upwards [Ioo_mem_nhdsLT hr₀.2] with r hr
  exact (hge _ (hα.minimalSection_mem (hdom.symm ▸ hr₀))).trans
    (hα.monotoneOn_minimalSection (hdom.symm ▸ hr₀)
      (hdom.symm ▸ ⟨hr₀.1.trans hr.1, hr.2⟩) hr.1.le)

/-- Uniform $\varepsilon$-independent left barrier for Yosida approximations: for maximally monotone
$\alpha$ with $D(\alpha) = (a, b)$ and any $M \in \mathbb{R}$, there exist $r_* \in (a, b)$ and
$\varepsilon_0 > 0$ such that ${}^\varepsilon\alpha(r) \le M$ for all
$\varepsilon \in (0, \varepsilon_0]$ and all $r \le r_*$. -/
theorem IsMaximalMonotone.exists_barrier_left_yosidaApprox {α : ℝ → Set ℝ}
    (hα : IsMaximalMonotone α) {a b : ℝ} (hdom : effectiveDomain α = Ioo a b) (M : ℝ) :
    ∃ r_star ∈ Ioo a b, ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ r ≤ r_star, yosidaApprox α ε r ≤ M := by
  obtain ⟨r_star, hr_star, hle⟩ := hα.exists_mem_Ioo_forall_le hdom (M - 1)
  have hr_dom : r_star ∈ effectiveDomain α := hdom.symm ▸ hr_star
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), yosidaApprox α ε r_star < M :=
    (hα.tendsto_yosidaApprox_nhdsGT_zero hr_dom).eventually
      (Iio_mem_nhds (by
        have := hle _ (hα.minimalSection_mem hr_dom)
        rw [minimalSection_def] at this; linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨r_star, hr_star, δ / 2, half_pos hδ, fun ε hε r hr ↦
    (hα.monotone_yosidaApprox_real hε.1 hr).trans
      (hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]; linarith [hε.2]) hε.1).le⟩

/-- Uniform $\varepsilon$-independent right barrier for Yosida approximations: for maximally
monotone $\alpha$ with $D(\alpha) = (a, b)$ and any $M \in \mathbb{R}$, there exist
$r_* \in (a, b)$ and $\varepsilon_0 > 0$ such that $M \le {}^\varepsilon\alpha(r)$ for all
$\varepsilon \in (0, \varepsilon_0]$ and all $r \ge r_*$. -/
theorem IsMaximalMonotone.exists_barrier_right_yosidaApprox {α : ℝ → Set ℝ}
    (hα : IsMaximalMonotone α) {a b : ℝ} (hdom : effectiveDomain α = Ioo a b) (M : ℝ) :
    ∃ r_star ∈ Ioo a b, ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ r ≥ r_star, M ≤ yosidaApprox α ε r := by
  obtain ⟨r_star, hr_star, hge⟩ := hα.exists_mem_Ioo_forall_ge hdom (M + 1)
  have hr_dom : r_star ∈ effectiveDomain α := hdom.symm ▸ hr_star
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), M < yosidaApprox α ε r_star :=
    (hα.tendsto_yosidaApprox_nhdsGT_zero hr_dom).eventually
      (Ioi_mem_nhds (by
        have := hge _ (hα.minimalSection_mem hr_dom)
        rw [minimalSection_def] at this; linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨r_star, hr_star, δ / 2, half_pos hδ, fun ε hε r hr ↦
    (hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]; linarith [hε.2]) hε.1).le.trans
      (hα.monotone_yosidaApprox_real hε.1 hr)⟩

/-- Uniform $\varepsilon$-independent bound on any compact subinterval $[r_1, r_2] \subset (a, b)$:
there exists $C \ge 0$ such that $|{}^\varepsilon\alpha(r)| \le C$ for all $\varepsilon > 0$ and
all $r \in [r_1, r_2]$. -/
theorem IsMaximalMonotone.yosidaApprox_bdd_on_Icc {α : ℝ → Set ℝ} (hα : IsMaximalMonotone α)
    {a b r₁ r₂ : ℝ} (hdom : effectiveDomain α = Ioo a b) (hr₁ : r₁ ∈ Ioo a b) (hr₂ : r₂ ∈ Ioo a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ∀ r ∈ Icc r₁ r₂, |yosidaApprox α ε r| ≤ C := by
  refine ⟨max |minimalSection α r₁| |minimalSection α r₂|,
    le_trans (abs_nonneg _) (le_max_left _ _), fun ε hε r hr ↦ ?_⟩
  have h1 := hα.abs_yosidaApprox_le_abs_minimalSection hε (hdom.symm ▸ hr₁)
  have h2 := hα.abs_yosidaApprox_le_abs_minimalSection hε (hdom.symm ▸ hr₂)
  rw [abs_le] at h1 h2 ⊢
  exact ⟨by linarith [hα.monotone_yosidaApprox_real hε hr.1,
      le_max_left |minimalSection α r₁| |minimalSection α r₂|],
    by linarith [hα.monotone_yosidaApprox_real hε hr.2,
      le_max_right |minimalSection α r₁| |minimalSection α r₂|]⟩

end SingularOpenInterval

/-! ### Convex Primitives, Yosida Primitives, and Scalar AC Chain Rule -/

section PrimitivesAndChainRule

/-- The scalar convex primitive $\hat\alpha(r) = \int_c^r \alpha^0(s)\,ds$ anchored at $c$. -/
noncomputable def primitiveOnIoo (α : ℝ → Set ℝ) (c r : ℝ) : ℝ := ∫ s in c..r, minimalSection α s

/-- Definitional unfolding of `MonotoneOperator.primitiveOnIoo`. -/
theorem primitiveOnIoo_def (α : ℝ → Set ℝ) (c r : ℝ) :
    primitiveOnIoo α c r = ∫ s in c..r, minimalSection α s := rfl

/-- The primitive vanishes at its basepoint `c`. -/
@[simp, grind =] theorem primitiveOnIoo_self (α : ℝ → Set ℝ) (c : ℝ) :
    primitiveOnIoo α c c = 0 := by simp [primitiveOnIoo_def]

/-- The Yosida primitive $\hat\alpha_\varepsilon(r) = \int_c^r {}^\varepsilon\alpha(s)\,ds$
anchored at $c$. -/
noncomputable def yosidaPrimitive (α : ℝ → Set ℝ) (c ε r : ℝ) : ℝ :=
  ∫ s in c..r, yosidaApprox α ε s

/-- Definitional unfolding of `MonotoneOperator.yosidaPrimitive`. -/
theorem yosidaPrimitive_def (α : ℝ → Set ℝ) (c ε r : ℝ) :
    yosidaPrimitive α c ε r = ∫ s in c..r, yosidaApprox α ε s := rfl

/-- The Yosida primitive vanishes at its basepoint `c`. -/
@[simp, grind =] theorem yosidaPrimitive_self (α : ℝ → Set ℝ) (c ε : ℝ) :
    yosidaPrimitive α c ε c = 0 := by simp [yosidaPrimitive_def]

/-- For maximally monotone $\alpha$ on $\mathbb{R}$ and $\varepsilon > 0$, `yosidaPrimitive α c ε`
has derivative `yosidaApprox α ε r` at every $r \in \mathbb{R}$. -/
theorem IsMaximalMonotone.hasDerivAt_yosidaPrimitive {α : ℝ → Set ℝ} (hα : IsMaximalMonotone α)
    (c : ℝ) {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    HasDerivAt (yosidaPrimitive α c ε) (yosidaApprox α ε r) r := by
  have hcont : Continuous (yosidaApprox α ε) := (hα.lipschitzWith_yosidaApprox hε).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable c r)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 r)) hcont.continuousAt

/-- For maximally monotone $\alpha$ on $\mathbb{R}$ and $\varepsilon > 0$, `yosidaPrimitive α c ε`
is convex on all of $\mathbb{R}$. -/
theorem IsMaximalMonotone.convexOn_yosidaPrimitive {α : ℝ → Set ℝ} (hα : IsMaximalMonotone α)
    (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ConvexOn ℝ univ (yosidaPrimitive α c ε) := by
  have hdiff : Differentiable ℝ (yosidaPrimitive α c ε) := fun r ↦
    (hα.hasDerivAt_yosidaPrimitive c hε r).differentiableAt
  have hmono_d : MonotoneOn (deriv (yosidaPrimitive α c ε)) (interior univ) := by
    rw [interior_univ, show deriv (yosidaPrimitive α c ε) = yosidaApprox α ε from
      funext fun r ↦ (hα.hasDerivAt_yosidaPrimitive c hε r).deriv]
    exact (hα.monotone_yosidaApprox_real hε).monotoneOn univ
  exact hmono_d.convexOn_of_deriv convex_univ hdiff.continuous.continuousOn hdiff.differentiableOn

/-- Pointwise convergence of the Yosida primitive $\hat\alpha_\varepsilon(r) \to \hat\alpha(r)$ as
$\varepsilon \to 0^+$ for all $c, r \in (a, b)$ when $D(\alpha) = (a, b)$. -/
theorem IsMaximalMonotone.tendsto_yosidaPrimitive_nhdsGT_zero {α : ℝ → Set ℝ}
    (hα : IsMaximalMonotone α) {a b c r : ℝ} (hdom : effectiveDomain α = Ioo a b)
    (hc : c ∈ Ioo a b) (hr : r ∈ Ioo a b) :
    Tendsto (fun ε ↦ yosidaPrimitive α c ε r) (𝓝[>] (0 : ℝ)) (𝓝 (primitiveOnIoo α c r)) := by
  have huIcc_sub : uIcc c r ⊆ effectiveDomain α := fun s hs ↦ hdom.symm ▸
    ⟨lt_of_lt_of_le (lt_min hc.1 hr.1) hs.1, lt_of_le_of_lt hs.2 (max_lt hc.2 hr.2)⟩
  obtain ⟨C, -, hC⟩ := hα.yosidaApprox_bdd_on_Icc hdom
    ⟨lt_min hc.1 hr.1, min_lt_of_left_lt hc.2⟩ ⟨lt_max_of_lt_left hc.1, max_lt hc.2 hr.2⟩
  exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
    (Filter.Eventually.mono self_mem_nhdsWithin fun ε hε ↦
      ((hα.lipschitzWith_yosidaApprox hε).continuous).aestronglyMeasurable)
    (Filter.Eventually.mono self_mem_nhdsWithin fun ε hε ↦ Eventually.of_forall fun s hs ↦ by
      rw [Real.norm_eq_abs]; exact hC ε hε s (uIoc_subset_uIcc hs))
    intervalIntegrable_const
    (Eventually.of_forall fun s hs ↦
      hα.tendsto_yosidaApprox_nhdsGT_zero (huIcc_sub (uIoc_subset_uIcc hs)))

/-- Uniform $\varepsilon$-independent bound for `yosidaPrimitive α c ε` on any compact subinterval
$[r_1, r_2] \subset (a, b)$. -/
theorem IsMaximalMonotone.yosidaPrimitive_bdd_on_Icc {α : ℝ → Set ℝ} (hα : IsMaximalMonotone α)
    {a b c r₁ r₂ : ℝ} (hdom : effectiveDomain α = Ioo a b) (hc : c ∈ Ioo a b)
    (hr₁ : r₁ ∈ Ioo a b) (hr₂ : r₂ ∈ Ioo a b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ε > 0, ∀ r ∈ Icc r₁ r₂, |yosidaPrimitive α c ε r| ≤ M := by
  let lo : ℝ := min c (min r₁ r₂); let hi : ℝ := max c (max r₁ r₂)
  obtain ⟨C, hC0, hC⟩ := hα.yosidaApprox_bdd_on_Icc hdom
    ⟨lt_min hc.1 (lt_min hr₁.1 hr₂.1), min_lt_of_left_lt hc.2⟩
    ⟨lt_max_of_lt_left hc.1, max_lt hc.2 (max_lt hr₁.2 hr₂.2)⟩
  refine ⟨C * (hi - lo),
    mul_nonneg hC0 (sub_nonneg.mpr ((min_le_left _ _).trans (le_max_left _ _))), fun ε hε r hr ↦ ?_⟩
  rw [yosidaPrimitive_def, ← Real.norm_eq_abs]
  have hbound : ∀ s ∈ uIoc c r, ‖yosidaApprox α ε s‖ ≤ C := fun s hs ↦ by
    have hsu := uIoc_subset_uIcc hs; rw [Real.norm_eq_abs]
    exact hC ε hε s ⟨(min_le_min_left c (min_le_of_left_le hr.1)).trans hsu.1,
      hsu.2.trans (max_le_max_left c (le_max_of_le_right hr.2))⟩
  have hdist : |r - c| ≤ hi - lo := by
    have hlo_r : lo ≤ r := (min_le_right _ _).trans ((min_le_left _ _).trans hr.1)
    have hr_hi : r ≤ hi := hr.2.trans ((le_max_right _ _).trans (le_max_right _ _))
    exact abs_le.mpr ⟨by linarith [min_le_left c (min r₁ r₂), le_max_left c (max r₁ r₂)],
      by linarith [min_le_left c (min r₁ r₂), le_max_left c (max r₁ r₂)]⟩
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans
    (mul_le_mul_of_nonneg_left hdist hC0)

/-- Subgradient inequality for `primitiveOnIoo`: if $D(\alpha) = (a, b)$, $c, r, s \in (a, b)$,
and $y \in \alpha(r)$, then $\hat\alpha(r) + y (s - r) \le \hat\alpha(s)$. -/
theorem IsMaximalMonotone.subgradient_primitiveOnIoo {α : ℝ → Set ℝ} (hα : IsMaximalMonotone α)
    {a b c r s y : ℝ} (hdom : effectiveDomain α = Ioo a b) (hc : c ∈ Ioo a b) (hr : r ∈ Ioo a b)
    (hs : s ∈ Ioo a b) (hy : y ∈ α r) :
    primitiveOnIoo α c r + y * (s - r) ≤ primitiveOnIoo α c s := by
  have hsub_uIcc : ∀ {x z : ℝ}, x ∈ Ioo a b → z ∈ Ioo a b → uIcc x z ⊆ effectiveDomain α :=
    fun hx hz t ht ↦ hdom.symm ▸
      ⟨lt_of_lt_of_le (lt_min hx.1 hz.1) ht.1, lt_of_le_of_lt ht.2 (max_lt hx.2 hz.2)⟩
  have hint_cr : IntervalIntegrable (minimalSection α) volume c r :=
    (hα.monotoneOn_minimalSection.mono (hsub_uIcc hc hr)).intervalIntegrable
  have hint_rs : IntervalIntegrable (minimalSection α) volume r s :=
    (hα.monotoneOn_minimalSection.mono (hsub_uIcc hr hs)).intervalIntegrable
  rw [primitiveOnIoo_def, primitiveOnIoo_def,
    ← intervalIntegral.integral_add_adjacent_intervals hint_cr hint_rs]
  refine add_le_add_right ?_ _
  rcases le_total r s with hrs | hsr
  · have hae : ∀ᵐ t ∂volume.restrict (Ioc r s), y ≤ minimalSection α t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hα.isSetMonotone.le_of_lt_of_mem ht.1 hy
        (hα.minimalSection_mem (hdom.symm ▸ ⟨hr.1.trans ht.1, ht.2.trans_lt hs.2⟩))
    have hle : (∫ _ in r..s, y) ≤ ∫ t in r..s, minimalSection α t := by
      rw [intervalIntegral.integral_of_le hrs, intervalIntegral.integral_of_le hrs]
      exact integral_mono_ae intervalIntegrable_const.1 hint_rs.1 hae
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hle
  · have hae : ∀ᵐ t ∂volume.restrict (Ioo s r), minimalSection α t ≤ y := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hα.isSetMonotone.le_of_lt_of_mem ht.2
        (hα.minimalSection_mem (hdom.symm ▸ ⟨hs.1.trans ht.1, ht.2.trans hr.2⟩)) hy
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hae
    have hle : (∫ t in s..r, minimalSection α t) ≤ ∫ _ in s..r, y := by
      rw [intervalIntegral.integral_of_le hsr, intervalIntegral.integral_of_le hsr]
      exact integral_mono_ae hint_rs.symm.1 intervalIntegrable_const.1 hae
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    rw [intervalIntegral.integral_symm]; linarith

/-- Convexity of `primitiveOnIoo α c` on `(a, b)` when $D(\alpha) = (a, b)$. -/
theorem IsMaximalMonotone.convexOn_primitiveOnIoo {α : ℝ → Set ℝ} (hα : IsMaximalMonotone α)
    {a b c : ℝ} (hdom : effectiveDomain α = Ioo a b) (hc : c ∈ Ioo a b) :
    ConvexOn ℝ (Ioo a b) (primitiveOnIoo α c) := by
  refine ⟨convex_Ioo a b, fun r hr s hs p q hp hq hpq ↦ le_of_tendsto_of_tendsto
    (hα.tendsto_yosidaPrimitive_nhdsGT_zero hdom hc (convex_Ioo a b hr hs hp hq hpq))
    (((hα.tendsto_yosidaPrimitive_nhdsGT_zero hdom hc hr).const_mul p).add
      ((hα.tendsto_yosidaPrimitive_nhdsGT_zero hdom hc hs).const_mul q)) ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (hα.convexOn_yosidaPrimitive c hε).2 (mem_univ r) (mem_univ s) hp hq hpq

/-- Continuity of `primitiveOnIoo α c` on `(a, b)` when $D(\alpha) = (a, b)$. -/
theorem IsMaximalMonotone.continuousOn_primitiveOnIoo {α : ℝ → Set ℝ} (hα : IsMaximalMonotone α)
    {a b c : ℝ} (hdom : effectiveDomain α = Ioo a b) (hc : c ∈ Ioo a b) :
    ContinuousOn (primitiveOnIoo α c) (Ioo a b) :=
  ConvexOn.continuousOn isOpen_Ioo (hα.convexOn_primitiveOnIoo hdom hc)

/-- **Scalar AC chain rule for `primitiveOnIoo`**: if $D(\alpha) = (a, b)$, $c \in (a, b)$,
$r : \mathbb{R} \to \mathbb{R}$ is absolutely continuous on $[t_0, t_1]$ ($t_0 \le t_1$) taking
values in $[r_1, r_2] \subset (a, b)$, and $\zeta(t) \in \alpha(r(t))$ a.e. on $[t_0, t_1]$, then
$\hat\alpha(r(t_1)) - \hat\alpha(r(t_0)) = \int_{t_0}^{t_1} \zeta(t)\,r'(t)\,dt$. -/
theorem IsMaximalMonotone.integral_mul_deriv_eq_sub_primitiveOnIoo {α : ℝ → Set ℝ}
    (hα : IsMaximalMonotone α) {a b c r₁ r₂ t₀ t₁ : ℝ} (hdom : effectiveDomain α = Ioo a b)
    (hc : c ∈ Ioo a b) (hr₁ : r₁ ∈ Ioo a b) (hr₂ : r₂ ∈ Ioo a b) (ht : t₀ ≤ t₁)
    {r ζ : ℝ → ℝ} (hr_ac : AbsolutelyContinuousOnInterval r t₀ t₁)
    (hr_mem : ∀ t ∈ Icc t₀ t₁, r t ∈ Icc r₁ r₂)
    (hζ_mem : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), ζ t ∈ α (r t)) :
    primitiveOnIoo α c (r t₁) - primitiveOnIoo α c (r t₀) =
      ∫ t in t₀..t₁, ζ t * deriv r t := by
  have hr_Ioo : ∀ t ∈ Icc t₀ t₁, r t ∈ Ioo a b := fun t ht' ↦
    ⟨lt_of_lt_of_le hr₁.1 (hr_mem t ht').1, lt_of_le_of_lt (hr_mem t ht').2 hr₂.2⟩
  obtain ⟨C, hC0, hC⟩ := hα.yosidaApprox_bdd_on_Icc hdom hr₁ hr₂
  let K : ℝ≥0 := ⟨C, hC0⟩
  have hprim_lip : LipschitzOnWith K (primitiveOnIoo α c) (Icc r₁ r₂) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
    refine le_of_tendsto
      ((hα.tendsto_yosidaPrimitive_nhdsGT_zero hdom hc
          ⟨lt_of_lt_of_le hr₁.1 hx.1, lt_of_le_of_lt hx.2 hr₂.2⟩).dist
        (hα.tendsto_yosidaPrimitive_nhdsGT_zero hdom hc
          ⟨lt_of_lt_of_le hr₁.1 hy.1, lt_of_le_of_lt hy.2 hr₂.2⟩)) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (Convex.lipschitzOnWith_of_nnNorm_deriv_le
      (fun z _ ↦ (hα.hasDerivAt_yosidaPrimitive c hε z).differentiableAt)
      (fun z hz ↦ by rw [(hα.hasDerivAt_yosidaPrimitive c hε z).deriv]; exact_mod_cast hC ε hε z hz)
      (convex_Icc r₁ r₂)).dist_le_mul x hx y hy
  have hcomp_ac : AbsolutelyContinuousOnInterval (fun t ↦ primitiveOnIoo α c (r t)) t₀ t₁ :=
    hprim_lip.comp_absolutelyContinuousOnInterval (fun t ht' ↦ hr_mem t (uIcc_of_le ht ▸ ht')) hr_ac
  rw [← hcomp_ac.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  have hae_diff : ∀ {f : ℝ → ℝ}, AbsolutelyContinuousOnInterval f t₀ t₁ →
      ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), DifferentiableAt ℝ f t := fun hf ↦ by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hf.ae_differentiableAt] with t ht' hmem using ht' (uIcc_of_le ht ▸ hmem)
  have hae_Ioo : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), t ∈ Ioo t₀ t₁ := by
    rcases ht.eq_or_lt with rfl | _
    · simp
    · rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact ae_restrict_mem measurableSet_Ioo
  have hae_eq : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      deriv (fun s ↦ primitiveOnIoo α c (r s)) t = ζ t * deriv r t := by
    filter_upwards [hae_Ioo, hae_diff hr_ac, hae_diff hcomp_ac, hζ_mem] with t ht_Ioo hrt hct hζt
    have hsub_ev : ∀ᶠ s in 𝓝 t,
        ζ t * (r s - r t) ≤ primitiveOnIoo α c (r s) - primitiveOnIoo α c (r t) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht_Ioo] with s hs
      linarith [hα.subgradient_primitiveOnIoo hdom hc (hr_Ioo t (Ioo_subset_Icc_self ht_Ioo))
        (hr_Ioo s (Ioo_subset_Icc_self hs)) hζt]
    have hrx := hasDerivAt_iff_tendsto_slope_left_right.mp hrt.hasDerivAt
    have hcx := hasDerivAt_iff_tendsto_slope_left_right.mp hct.hasDerivAt
    refine le_antisymm (le_of_tendsto_of_tendsto hcx.1 (hrx.1.const_mul (ζ t)) ?_)
      (le_of_tendsto_of_tendsto (hrx.2.const_mul (ζ t)) hcx.2 ?_) <;>
      filter_upwards [nhdsWithin_le_nhds hsub_ev, self_mem_nhdsWithin] with s hs hst <;>
      simp only [slope_def_field] <;>
      rw [div_eq_inv_mul, div_eq_inv_mul, ← mul_assoc, mul_comm (ζ t) (s - t)⁻¹, mul_assoc]
    · exact mul_le_mul_of_nonpos_left hs (inv_lt_zero.mpr (sub_neg.mpr hst)).le
    · exact mul_le_mul_of_nonneg_left hs (inv_pos.mpr (sub_pos.mpr hst)).le
  rw [ae_restrict_iff' measurableSet_Icc] at hae_eq
  filter_upwards [hae_eq] with t ht' hmem using ht' (Ioc_subset_Icc_self (uIoc_of_le ht ▸ hmem))

end PrimitivesAndChainRule

/-! ### Measure-Theoretic $L^2(\mu)$ Nemytskii Weak-Strong Graph Closedness -/

section NemytskiiClosedness

private lemma tendsto_toWeakSpace_of_forall_inner {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {ζ : ℕ → Lp ℝ 2 μ} {ζ₀ : Lp ℝ 2 μ}
    (hζ : ∀ φ : Lp ℝ 2 μ, Tendsto (fun n ↦ ⟪ζ n, φ⟫_ℝ) atTop (𝓝 ⟪ζ₀, φ⟫_ℝ)) :
    Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 2 μ) (ζ n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μ) ζ₀)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro f
  let φ : Lp ℝ 2 μ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm f
  have hφ : ∀ z : Lp ℝ 2 μ, f z = ⟪φ, z⟫_ℝ := fun z ↦ by simp [φ]
  exact ((hζ φ).congr fun _ ↦ by rw [hφ, real_inner_comm]).trans_eq (by rw [hφ, real_inner_comm])

/-- **Weak-strong Nemytskii graph closedness in $L^2(\mu)$**: on a finite measure space
$(X, \mu)$, if $\alpha$ is maximally monotone on $\mathbb{R}$, $u_n \to u$ strongly in $L^2(\mu)$,
$\zeta_n \rightharpoonup \zeta$ weakly in $L^2(\mu)$, and $\zeta_n(x) \in \alpha(u_n(x))$ a.e. for
every $n$, then $\zeta(x) \in \alpha(u(x))$ for $\mu$-a.e. $x$. -/
theorem IsMaximalMonotone.ae_mem_of_tendsto_L2_weak_strong {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {α : ℝ → Set ℝ} (hα : IsMaximalMonotone α)
    {u ζ : ℕ → Lp ℝ 2 μ} {u₀ ζ₀ : Lp ℝ 2 μ} (hu : Tendsto u atTop (𝓝 u₀))
    (hζ : ∀ φ : Lp ℝ 2 μ, Tendsto (fun n ↦ ⟪ζ n, φ⟫_ℝ) atTop (𝓝 ⟪ζ₀, φ⟫_ℝ))
    (hmem : ∀ n, ∀ᵐ x ∂μ, ζ n x ∈ α (u n x)) : ∀ᵐ x ∂μ, ζ₀ x ∈ α (u₀ x) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (tendsto_toWeakSpace_of_forall_inner hζ).isBounded_range_of_toWeakSpace
  have hpair_ae : ∀ p ∈ graph α, ∀ᵐ x ∂μ, 0 ≤ (u₀ x - p.1) * (ζ₀ x - p.2) := fun p hp ↦ by
    let g : X → ℝ := fun x ↦ (u₀ x - p.1) * (ζ₀ x - p.2)
    have hg_int : Integrable g μ :=
      ((Lp.memLp u₀).sub (memLp_const p.1)).integrable_mul ((Lp.memLp ζ₀).sub (memLp_const p.2))
    refine ae_nonneg_of_forall_setIntegral_nonneg hg_int fun E hE _ ↦ ?_
    have hEn : NullMeasurableSet E μ := hE.nullMeasurableSet
    let hu_ind : ∀ n, MemLp (E.indicator ((u n : X → ℝ) - fun _ : X ↦ p.1)) 2 μ := fun n ↦
      ((Lp.memLp (u n)).sub (memLp_const p.1)).indicator hEn
    let hu₀_ind := ((Lp.memLp u₀).sub (memLp_const p.1)).indicator hEn
    let uE : ℕ → Lp ℝ 2 μ := fun n ↦ MemLp.toLp _ (hu_ind n)
    let u₀E : Lp ℝ 2 μ := MemLp.toLp _ hu₀_ind
    have huE_tend : Tendsto uE atTop (𝓝 u₀E) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ Lp.norm_le_norm_of_ae_le ?_)
        (tendsto_iff_norm_sub_tendsto_zero.mp hu)
      filter_upwards [Lp.coeFn_sub (uE n) u₀E, MemLp.coeFn_toLp (hu_ind n),
        MemLp.coeFn_toLp hu₀_ind, Lp.coeFn_sub (u n) u₀] with x hx1 hx2 hx3 hx4
      rw [hx1, hx4, Pi.sub_apply, Pi.sub_apply]; dsimp only [uE, u₀E]; rw [hx2, hx3]
      by_cases hxE : x ∈ E <;> simp [hxE]
    let ζ₀_sub : Lp ℝ 2 μ := ζ₀ - Lp.const 2 μ p.2
    let ζ_sub : ℕ → Lp ℝ 2 μ := fun n ↦ ζ n - Lp.const 2 μ p.2
    have hterm1 : Tendsto (fun n ↦ ⟪uE n - u₀E, ζ_sub n⟫_ℝ) atTop (𝓝 0) :=
      squeeze_zero_norm (a := fun n ↦ ‖uE n - u₀E‖ * (max 0 C + ‖Lp.const 2 μ p.2‖))
        (fun n ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans <| mul_le_mul_of_nonneg_left
            ((norm_sub_le _ _).trans
              (add_le_add_left ((hC (ζ n) (mem_range_self n)).trans (le_max_right 0 C)) _))
            (norm_nonneg _))
        (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp huE_tend).mul_const _)
    have hterm2 : Tendsto (fun n ↦ ⟪u₀E, ζ_sub n⟫_ℝ) atTop (𝓝 ⟪u₀E, ζ₀_sub⟫_ℝ) := by
      refine (((hζ u₀E).sub (tendsto_const_nhds (x := ⟪Lp.const 2 μ p.2, u₀E⟫_ℝ))).congr
        fun n ↦ ?_).trans_eq ?_
      · dsimp only [ζ_sub]
        rw [real_inner_comm u₀E (ζ n), real_inner_comm u₀E (Lp.const 2 μ p.2), ← inner_sub_right]
      · congr 1; dsimp only [ζ₀_sub]
        rw [real_inner_comm u₀E ζ₀, real_inner_comm u₀E (Lp.const 2 μ p.2), ← inner_sub_right]
    have hlim : Tendsto (fun n ↦ ⟪uE n, ζ_sub n⟫_ℝ) atTop (𝓝 ⟪u₀E, ζ₀_sub⟫_ℝ) := by
      simpa using (hterm1.add hterm2).congr fun n ↦ by rw [← inner_add_left, sub_add_cancel]
    have hlim_eq : ⟪u₀E, ζ₀_sub⟫_ℝ = ∫ x in E, g x ∂μ := by
      rw [L2.inner_def, ← integral_indicator hE]; refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hu₀_ind, Lp.coeFn_sub ζ₀ (Lp.const 2 μ p.2),
        Lp.coeFn_const 2 μ p.2] with x hx1 hx2 hx3
      dsimp only [u₀E, ζ₀_sub]; rw [hx1, hx2, Pi.sub_apply, hx3]
      simp only [RCLike.inner_apply, conj_trivial, Function.const_apply, g]
      by_cases hxE : x ∈ E <;> simp [hxE, mul_comm]
    rw [← hlim_eq]; refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    rw [L2.inner_def]; refine integral_nonneg_of_ae ?_
    filter_upwards [hmem n, MemLp.coeFn_toLp (hu_ind n), Lp.coeFn_sub (ζ n) (Lp.const 2 μ p.2),
      Lp.coeFn_const 2 μ p.2] with x hxm hx1 hx2 hx3
    dsimp only [uE, ζ_sub]; rw [hx1, hx2, Pi.sub_apply, hx3]
    simp only [Pi.zero_apply, RCLike.inner_apply, conj_trivial, Function.const_apply]
    by_cases hxE : x ∈ E
    · simp only [Set.indicator_of_mem hxE, Pi.sub_apply]
      simpa only [RCLike.inner_apply, conj_trivial] using hα.isSetMonotone hxm hp
    · simp [hxE]
  obtain ⟨S, hS_count, hS_dense⟩ := TopologicalSpace.exists_countable_dense (graph α)
  have hall_S : ∀ᵐ x ∂μ, ∀ q : S, 0 ≤ (u₀ x - q.1.1.1) * (ζ₀ x - q.1.1.2) := by
    have : Countable S := hS_count.to_subtype
    exact ae_all_iff.mpr fun q ↦ hpair_ae q.1.1 q.1.2
  filter_upwards [hall_S] with x hx
  refine hα.mem_of_monotone fun y v hv ↦ ?_
  obtain ⟨q, hq_mem, hq_lim⟩ := mem_closure_iff_seq_limit.mp
    (show (⟨(y, v), hv⟩ : graph α) ∈ closure S by rw [hS_dense.closure_eq]; trivial)
  have h1 : Tendsto (fun k ↦ (q k).1.1) atTop (𝓝 y) :=
    (continuous_fst.comp continuous_subtype_val).continuousAt.tendsto.comp hq_lim
  have h2 : Tendsto (fun k ↦ (q k).1.2) atTop (𝓝 v) :=
    (continuous_snd.comp continuous_subtype_val).continuousAt.tendsto.comp hq_lim
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using ge_of_tendsto
    ((tendsto_const_nhds.sub h1).mul (tendsto_const_nhds.sub h2))
    (Eventually.of_forall fun k ↦ hx ⟨q k, hq_mem k⟩)

/-- **Yosida Nemytskii weak-strong graph closedness in $L^2(\mu)$**: on a finite measure space
$(X, \mu)$, if $\alpha$ is maximally monotone on $\mathbb{R}$, $\varepsilon_n > 0$ with
$\varepsilon_n \to 0$, $u_n \to u$ strongly in $L^2(\mu)$, $\zeta_n(x) = {}^{\varepsilon_n}\alpha
(u_n(x))$ a.e., and $\zeta_n \rightharpoonup \zeta$ weakly in $L^2(\mu)$, then
$\zeta(x) \in \alpha(u(x))$ for $\mu$-a.e. $x$. -/
theorem IsMaximalMonotone.ae_mem_of_tendsto_yosidaApprox_weak_strong {X : Type*}
    [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {α : ℝ → Set ℝ}
    (hα : IsMaximalMonotone α) {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    {u ζ : ℕ → Lp ℝ 2 μ} {u₀ ζ₀ : Lp ℝ 2 μ} (hu : Tendsto u atTop (𝓝 u₀))
    (hζ : ∀ φ : Lp ℝ 2 μ, Tendsto (fun n ↦ ⟪ζ n, φ⟫_ℝ) atTop (𝓝 ⟪ζ₀, φ⟫_ℝ))
    (hζ_eq : ∀ n, ∀ᵐ x ∂μ, ζ n x = yosidaApprox α (ε n) (u n x)) :
    ∀ᵐ x ∂μ, ζ₀ x ∈ α (u₀ x) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (tendsto_toWeakSpace_of_forall_inner hζ).isBounded_range_of_toWeakSpace
  let v : ℕ → Lp ℝ 2 μ := fun n ↦ u n - ε n • ζ n
  have hv_tend : Tendsto v atTop (𝓝 u₀) := by
    have hεζ : Tendsto (fun n ↦ ε n • ζ n) atTop (𝓝 (0 : Lp ℝ 2 μ)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using hε_lim.mul_const (max 0 C))
      rw [norm_smul, Real.norm_of_nonneg (hε_pos n).le]
      exact mul_le_mul_of_nonneg_left
        ((hC (ζ n) (mem_range_self n)).trans (le_max_right 0 C)) (hε_pos n).le
    simpa [v] using hu.sub hεζ
  refine hα.ae_mem_of_tendsto_L2_weak_strong hv_tend hζ fun n ↦ ?_
  filter_upwards [hζ_eq n, Lp.coeFn_sub (u n) (ε n • ζ n), Lp.coeFn_smul (ε n) (ζ n)]
    with x hxeq hvx hsm
  rw [hvx, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hxeq,
    show u n x - ε n * yosidaApprox α (ε n) (u n x) = resolvent α (ε n) (u n x) by
      rw [yosidaApprox_apply, smul_eq_mul, mul_inv_cancel_left₀ (hε_pos n).ne']; ring]
  exact yosidaApprox_mem_resolvent hα (hε_pos n) (u n x)

end NemytskiiClosedness

/-! ### Canonical Logarithmic Mixing Potential and Sharpness Witnesses -/

section Witnesses

/-- Derivative $r \mapsto \log r - \log(1 - r)$ of the logarithmic mixing potential on $(0, 1)$. -/
noncomputable def logMixingDeriv (r : ℝ) : ℝ := Real.log r - Real.log (1 - r)

/-- Definitional unfolding of `MonotoneOperator.logMixingDeriv`. -/
theorem logMixingDeriv_def (r : ℝ) : logMixingDeriv r = Real.log r - Real.log (1 - r) := rfl

/-- Evaluation formula for `MonotoneOperator.logMixingDeriv`. -/
@[simp, grind =] theorem logMixingDeriv_apply (r : ℝ) :
    logMixingDeriv r = Real.log r - Real.log (1 - r) := rfl

/-- Singular maximal monotone graph on $(0, 1)$ associated to the logarithmic mixing potential:
$r \mapsto \{\log r - \log(1 - r)\}$ on $(0, 1)$, and $\emptyset$ outside $(0, 1)$. -/
noncomputable def logMixingGraph (r : ℝ) : Set ℝ :=
  if r ∈ Ioo (0 : ℝ) 1 then {logMixingDeriv r} else ∅

/-- Definitional unfolding of `MonotoneOperator.logMixingGraph`. -/
theorem logMixingGraph_def (r : ℝ) :
    logMixingGraph r = if r ∈ Ioo (0 : ℝ) 1 then {logMixingDeriv r} else ∅ := rfl

/-- Evaluation of `logMixingGraph` inside `(0, 1)`. -/
@[simp] theorem logMixingGraph_of_mem {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    logMixingGraph r = {logMixingDeriv r} := by simp [logMixingGraph_def, hr]

/-- Evaluation of `logMixingGraph` outside `(0, 1)`. -/
@[simp] theorem logMixingGraph_of_notMem {r : ℝ} (hr : r ∉ Ioo (0 : ℝ) 1) :
    logMixingGraph r = ∅ := by simp [logMixingGraph_def, hr]

/-- The effective domain of `logMixingGraph` is precisely `(0, 1)`. -/
theorem effectiveDomain_logMixingGraph : effectiveDomain logMixingGraph = Ioo (0 : ℝ) 1 := by
  ext r; by_cases hr : r ∈ Ioo (0 : ℝ) 1 <;> simp [hr]

/-- `logMixingDeriv` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_logMixingDeriv : StrictMonoOn logMixingDeriv (Ioo (0 : ℝ) 1) :=
  fun r₁ hr₁ r₂ hr₂ hlt ↦ by
    simp only [logMixingDeriv_apply]
    linarith [Real.log_lt_log hr₁.1 hlt,
      Real.log_lt_log (sub_pos.mpr hr₂.2) (sub_lt_sub_left hlt 1)]

/-- `logMixingGraph` is maximally monotone on $\mathbb{R}$. -/
theorem isMaximalMonotone_logMixingGraph : IsMaximalMonotone logMixingGraph := by
  have hmono : IsSetMonotone logMixingGraph := fun r₁ r₂ y₁ y₂ hy₁ hy₂ ↦ by
    by_cases h1 : r₁ ∈ Ioo (0 : ℝ) 1
    · by_cases h2 : r₂ ∈ Ioo (0 : ℝ) 1
      · simp only [logMixingGraph_of_mem h1, logMixingGraph_of_mem h2, mem_singleton_iff] at hy₁ hy₂
        subst hy₁; subst hy₂; simp only [RCLike.inner_apply, conj_trivial]
        rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
        · nlinarith [strictMonoOn_logMixingDeriv h1 h2 hlt]
        · simp
        · nlinarith [strictMonoOn_logMixingDeriv h2 h1 hgt]
      · simp [h2] at hy₂
    · simp [h1] at hy₁
  refine hmono.isMaximalMonotone_of_surjective_id_add fun y ↦ ?_
  let g : ℝ → ℝ := fun r ↦ r + logMixingDeriv r
  have hg_cont : ContinuousOn g (Ioo (0 : ℝ) 1) :=
    continuousOn_id.add <| (Real.continuousOn_log.mono fun r (hr : r ∈ Ioo (0 : ℝ) 1) ↦
      ne_of_gt hr.1).sub <| Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
      (fun r hr ↦ ne_of_gt (sub_pos.mpr hr.2))
  have hg_bot : Tendsto g (𝓝[>] (0 : ℝ)) atBot := by
    rw [tendsto_atBot]; intro M
    have hlog1 : Tendsto (fun r : ℝ ↦ r - Real.log (1 - r)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : Tendsto (fun r : ℝ ↦ r - Real.log (1 - r)) (𝓝 (0 : ℝ)) (𝓝 (0 - Real.log (1 - 0))) :=
        continuous_id.continuousAt.tendsto.sub ((Real.continuousAt_log (by norm_num)).comp
          (continuous_const.sub continuous_id).continuousAt).tendsto
      simpa using h0.mono_left nhdsWithin_le_nhds
    filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (M - 1)),
      hlog1.eventually (Iio_mem_nhds (zero_lt_one' ℝ))] with r hr1 hr2
    simp only [g, logMixingDeriv_apply]; linarith
  have hg_top : Tendsto g (𝓝[<] (1 : ℝ)) atTop := by
    rw [tendsto_atTop]; intro M
    have hsub : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝 (1 : ℝ)) (𝓝 (1 - 1)) :=
          (continuous_const.sub continuous_id).continuousAt.tendsto
        simpa using h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr using sub_pos.mpr hr
    have hlog0 : Tendsto (fun r : ℝ ↦ r + Real.log r) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      simpa using (continuous_id.continuousAt.tendsto.add
        (Real.continuousAt_log one_ne_zero).tendsto).mono_left nhdsWithin_le_nhds
    filter_upwards [(Filter.tendsto_neg_atBot_atTop.comp
        (Real.tendsto_log_nhdsGT_zero.comp hsub)).eventually (eventually_ge_atTop M),
      hlog0.eventually (Ioi_mem_nhds (zero_lt_one' ℝ))] with r hr1 hr2
    simp only [g, logMixingDeriv_apply, Function.comp_apply] at hr1 ⊢; linarith
  obtain ⟨r₁, hr₁_lt, hr₁_Ioo⟩ := ((hg_bot.eventually (eventually_le_atBot y)).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  obtain ⟨r₂, hr₂_gt, hr₂_Ioo⟩ := ((hg_top.eventually (eventually_ge_atTop y)).and
    (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
  have hsub : Icc (min r₁ r₂) (max r₁ r₂) ⊆ Ioo (0 : ℝ) 1 := fun r hr ↦
    ⟨lt_of_lt_of_le (lt_min hr₁_Ioo.1 hr₂_Ioo.1) hr.1,
      lt_of_le_of_lt hr.2 (max_lt hr₁_Ioo.2 hr₂_Ioo.2)⟩
  have hg_mono : MonotoneOn g (Ioo (0 : ℝ) 1) :=
    monotoneOn_id.add strictMonoOn_logMixingDeriv.monotoneOn
  obtain ⟨x, hx_Icc, hgx⟩ := intermediate_value_Icc (min_le_max (a := r₁) (b := r₂))
    (hg_cont.mono hsub)
    ⟨(hg_mono (hsub ⟨le_rfl, min_le_max⟩) hr₁_Ioo (min_le_left _ _)).trans hr₁_lt,
      hr₂_gt.trans (hg_mono hr₂_Ioo (hsub ⟨min_le_max, le_rfl⟩) (le_max_right _ _))⟩
  refine ⟨x, ?_⟩
  rw [logMixingGraph_of_mem (hsub hx_Icc), mem_singleton_iff]
  dsimp only [g] at hgx; linarith

/-- Explicit formula for the convex primitive of `logMixingGraph` on `(0, 1)`:
$\hat\alpha(r) = (r\log r + (1 - r)\log(1 - r)) - (c\log c + (1 - c)\log(1 - c))$. -/
theorem primitiveOnIoo_logMixingGraph {c r : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    primitiveOnIoo logMixingGraph c r =
      (r * Real.log r + (1 - r) * Real.log (1 - r)) -
        (c * Real.log c + (1 - c) * Real.log (1 - c)) := by
  let F : ℝ → ℝ := fun s ↦ s * Real.log s + (1 - s) * Real.log (1 - s)
  have hu : ∀ s ∈ uIcc c r, s ∈ Ioo (0 : ℝ) 1 := fun s hs ↦
    ⟨lt_of_lt_of_le (lt_min hc.1 hr.1) hs.1, lt_of_le_of_lt hs.2 (max_lt hc.2 hr.2)⟩
  have hF_deriv : ∀ s ∈ uIcc c r, HasDerivAt F (logMixingDeriv s) s := fun s hs ↦ by
    have hs_Ioo := hu s hs
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := by
      simpa [sub_eq_add_neg] using (hasDerivAt_id s).const_sub (1 : ℝ)
    have hsum := ((hasDerivAt_id s).mul (Real.hasDerivAt_log (ne_of_gt hs_Ioo.1))).add
      (hlin.mul ((Real.hasDerivAt_log (ne_of_gt (sub_pos.mpr hs_Ioo.2))).comp s hlin))
    have hsimp : (1 * Real.log s + s * s⁻¹) +
        ((-1) * Real.log (1 - s) + (1 - s) * ((1 - s)⁻¹ * (-1))) = logMixingDeriv s := by
      rw [mul_inv_cancel₀ (ne_of_gt hs_Ioo.1), mul_comm ((1 - s)⁻¹) (-1), ← mul_assoc,
        mul_comm (1 - s) (-1), mul_assoc, mul_inv_cancel₀ (ne_of_gt (sub_pos.mpr hs_Ioo.2))]
      simp only [logMixingDeriv_apply]; ring
    exact hsimp ▸ hsum
  have hint : IntervalIntegrable logMixingDeriv volume c r :=
    ContinuousOn.intervalIntegrable fun s hs ↦
      ((Real.continuousAt_log (ne_of_gt (hu s hs).1)).sub
        ((Real.continuousAt_log (ne_of_gt (sub_pos.mpr (hu s hs).2))).comp
          (continuous_const.sub continuous_id).continuousAt)).continuousWithinAt
  have hcongr : primitiveOnIoo logMixingGraph c r = ∫ s in c..r, logMixingDeriv s :=
    intervalIntegral.integral_congr fun s hs ↦
      isMaximalMonotone_logMixingGraph.minimalSection_eq_of_singleton
        (logMixingGraph_of_mem (hu s hs))
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]

/-- Multivalued singular maximal monotone graph on $(0, 1)$ combining `logMixingDeriv` with the
subdifferential jump $[-1, 1]$ of $|r - 1/2|$ at $r = 1/2$. -/
noncomputable def logMixingJumpGraph (r : ℝ) : Set ℝ :=
  if r ∈ Ioo (0 : ℝ) 1 then
    if r < 1 / 2 then {logMixingDeriv r - 1}
    else if 1 / 2 < r then {logMixingDeriv r + 1} else Icc (-1) 1
  else ∅

/-- Definitional unfolding of `MonotoneOperator.logMixingJumpGraph`. -/
theorem logMixingJumpGraph_def (r : ℝ) :
    logMixingJumpGraph r =
      if r ∈ Ioo (0 : ℝ) 1 then
        if r < 1 / 2 then {logMixingDeriv r - 1}
        else if 1 / 2 < r then {logMixingDeriv r + 1} else Icc (-1) 1
      else ∅ := rfl

/-- The effective domain of `logMixingJumpGraph` is `(0, 1)`. -/
theorem effectiveDomain_logMixingJumpGraph :
    effectiveDomain logMixingJumpGraph = Ioo (0 : ℝ) 1 := by
  ext r; rw [mem_effectiveDomain_iff, logMixingJumpGraph_def]
  by_cases hr : r ∈ Ioo (0 : ℝ) 1
  · simp only [hr, ↓reduceIte, iff_true]
    split_ifs <;> first | exact singleton_nonempty _ | exact nonempty_Icc.mpr (by norm_num)
  · simp [hr]

/-- `logMixingJumpGraph` is maximally monotone on $\mathbb{R}$. -/
theorem isMaximalMonotone_logMixingJumpGraph : IsMaximalMonotone logMixingJumpGraph := by
  have hmid : logMixingDeriv (1 / 2 : ℝ) = 0 := by simp only [logMixingDeriv_apply]; norm_num
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmem_bound : ∀ {r y : ℝ}, y ∈ logMixingJumpGraph r →
      r ∈ Ioo (0 : ℝ) 1 ∧ (r < 1 / 2 → y = logMixingDeriv r - 1) ∧
      (1 / 2 < r → y = logMixingDeriv r + 1) ∧ (r = 1 / 2 → y ∈ Icc (-1) 1) := by
    intro r y hy; rw [logMixingJumpGraph_def] at hy
    by_cases hr : r ∈ Ioo (0 : ℝ) 1
    · simp only [hr, ↓reduceIte] at hy
      refine ⟨hr, fun hlt ↦ ?_, fun hgt ↦ ?_, fun heq ↦ by subst heq; simpa using hy⟩
      · simp only [hlt, ↓reduceIte, mem_singleton_iff] at hy; exact hy
      · have hnl : ¬ r < 1 / 2 := by linarith
        simp only [hnl, ↓reduceIte, hgt, mem_singleton_iff] at hy; exact hy
    · simp [hr] at hy
  have hle_of_lt : ∀ {a b ya yb : ℝ},
      ya ∈ logMixingJumpGraph a → yb ∈ logMixingJumpGraph b → a < b → ya ≤ yb := by
    intro a b ya yb hya hyb hab
    have ⟨ha, hla, hga, hea⟩ := hmem_bound hya; have ⟨hb, hlb, hgb, heb⟩ := hmem_bound hyb
    have hdm := strictMonoOn_logMixingDeriv ha hb hab
    rcases lt_trichotomy a (1 / 2) with ha_lt | rfl | ha_gt
    · rw [hla ha_lt]
      rcases lt_trichotomy b (1 / 2) with hb_lt | rfl | hb_gt
      · rw [hlb hb_lt]; linarith
      · linarith [(heb rfl).1, hmid]
      · rw [hgb hb_gt]; linarith
    · rw [hgb hab]; linarith [(hea rfl).2, hmid]
    · rw [hga ha_gt, hgb (ha_gt.trans hab)]; linarith
  have hmono : IsSetMonotone logMixingJumpGraph := fun r₁ r₂ y₁ y₂ hy₁ hy₂ ↦ by
    simp only [RCLike.inner_apply, conj_trivial]
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · nlinarith [hle_of_lt hy₁ hy₂ hlt]
    · simp
    · nlinarith [hle_of_lt hy₂ hy₁ hgt]
  refine hmono.isMaximalMonotone_of_surjective_id_add fun y ↦ ?_
  by_cases hy_mid : y ∈ Icc (-1 / 2 : ℝ) (3 / 2)
  · refine ⟨1 / 2, ?_⟩; rw [logMixingJumpGraph_def]
    simp only [hhalf, ↓reduceIte, lt_irrefl, mem_Icc]
    exact ⟨by linarith [hy_mid.1], by linarith [hy_mid.2]⟩
  · rcases lt_or_gt_of_ne (show y ≠ 1 / 2 from fun h ↦ hy_mid (by rw [h]; norm_num)) with hlt | hgt
    · have hy_lt : y < -1 / 2 := by by_contra hge; push Not at hge; exact hy_mid ⟨hge, by linarith⟩
      obtain ⟨x, hx⟩ := isMaximalMonotone_logMixingGraph.surjective_id_add (y + 1)
      have hx_Ioo : x ∈ Ioo (0 : ℝ) 1 := effectiveDomain_logMixingGraph ▸ ⟨_, hx⟩
      rw [logMixingGraph_of_mem hx_Ioo, mem_singleton_iff] at hx
      have hx_lt : x < 1 / 2 := by
        by_contra hge; push Not at hge
        linarith [strictMonoOn_logMixingDeriv.monotoneOn hhalf hx_Ioo hge, hmid]
      refine ⟨x, ?_⟩; rw [logMixingJumpGraph_def]
      simp only [hx_Ioo, ↓reduceIte, hx_lt, mem_singleton_iff]; linarith
    · have hy_gt : 3 / 2 < y := by by_contra hle; push Not at hle; exact hy_mid ⟨by linarith, hle⟩
      obtain ⟨x, hx⟩ := isMaximalMonotone_logMixingGraph.surjective_id_add (y - 1)
      have hx_Ioo : x ∈ Ioo (0 : ℝ) 1 := effectiveDomain_logMixingGraph ▸ ⟨_, hx⟩
      rw [logMixingGraph_of_mem hx_Ioo, mem_singleton_iff] at hx
      have hx_gt : 1 / 2 < x := by
        by_contra hle; push Not at hle
        linarith [strictMonoOn_logMixingDeriv.monotoneOn hx_Ioo hhalf hle, hmid]
      refine ⟨x, ?_⟩; rw [logMixingJumpGraph_def]
      have hnl : ¬ x < 1 / 2 := by linarith
      simp only [hx_Ioo, ↓reduceIte, hnl, hx_gt, mem_singleton_iff]; linarith

/-- Positive witness of a genuinely multivalued singular maximal monotone graph on `(0, 1)`:
`logMixingJumpGraph` is maximally monotone with domain `(0, 1)` and has both `-1` and `1` in its
value at `1 / 2`. -/
theorem exists_nontrivial_multivalued_singular_graph :
    ∃ α : ℝ → Set ℝ, IsMaximalMonotone α ∧ effectiveDomain α = Ioo (0 : ℝ) 1 ∧
      (-1 : ℝ) ∈ α (1 / 2) ∧ (1 : ℝ) ∈ α (1 / 2) := by
  refine ⟨logMixingJumpGraph, isMaximalMonotone_logMixingJumpGraph,
    effectiveDomain_logMixingJumpGraph, ?_, ?_⟩ <;>
  · rw [logMixingJumpGraph_def]
    simp only [show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 from ⟨by norm_num, by norm_num⟩, ↓reduceIte,
      lt_irrefl, mem_Icc]; norm_num

/-- Negative / sharpness witness: a monotone graph on `(0, 1)` whose domain is `(0, 1)` but which
fails to blow up at the endpoints is not maximally monotone. -/
theorem exists_nontrivial_setMonotone_effectiveDomain_Ioo_not_maximal :
    ∃ α : ℝ → Set ℝ, IsSetMonotone α ∧ effectiveDomain α = Ioo (0 : ℝ) 1 ∧
      ¬ IsMaximalMonotone α := by
  let α : ℝ → Set ℝ := fun r ↦ if r ∈ Ioo (0 : ℝ) 1 then {r} else ∅
  refine ⟨α, fun r₁ r₂ y₁ y₂ hy₁ hy₂ ↦ ?_, ?_, fun hmax ↦ ?_⟩
  · dsimp only [α] at hy₁ hy₂
    split_ifs at hy₁ hy₂ <;> simp_all only [mem_singleton_iff, mem_empty_iff_false]
    simp only [RCLike.inner_apply, conj_trivial]; nlinarith
  · ext r; rw [mem_effectiveDomain_iff]; dsimp only [α]
    by_cases hr : r ∈ Ioo (0 : ℝ) 1 <;> simp [hr]
  · have h0 : (0 : ℝ) ∈ α 0 := hmax.mem_of_monotone fun s v hv ↦ by
      dsimp only [α] at hv; by_cases hs : s ∈ Ioo (0 : ℝ) 1
      · simp only [hs, ↓reduceIte, mem_singleton_iff] at hv; subst hv
        simp only [RCLike.inner_apply, conj_trivial]; nlinarith
      · simp [hs] at hv
    have hdom : (0 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      dsimp only [α] at h0; by_contra hnot; simp [hnot] at h0
    exact lt_irrefl (0 : ℝ) hdom.1

end Witnesses

end MonotoneOperator
