module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Principal-Value Nonlocal Integro-Differential Operators

This module develops the one-dimensional principal-value nonlocal integro-differential operator
$$\mathcal{D}[u](x) := \mathrm{P.V.} \int_{\mathbb{R}} \bigl(u(x + z) - u(x)\bigr) J(z) \, dz
  = \lim_{\delta \to 0^+} \int_{|z| \ge \delta} \bigl(u(x + z) - u(x)\bigr) J(z) \, dz$$
associated with a jump kernel $J : \mathbb{R} \to \mathbb{R}$, together with elementary
monotonicity-based second-order Taylor remainder bounds, principal-value existence and near/far
splitting identities for bounded $C^2$ profiles under symmetric nonnegative Lévy-type kernels, the
pointwise nonlocal maximum principle and comparison monotonicity, specializations to integrable
kernels and locally flat or left-constant profiles, and spatial translation invariance.

## Main declarations

* `PaperLib.NonlocalCombustion.nonlocalDiffTrunc`,
  `PaperLib.NonlocalCombustion.HasNonlocalDiffOp`,
  `PaperLib.NonlocalCombustion.nonlocalDiffOp`:
  truncated nonlocal difference integral at cutoff $\delta$, principal-value convergence predicate
  as $\delta \to 0^+$, and the principal-value nonlocal integro-differential operator, accompanied
  by uniqueness, linearity, constant annihilation, symmetric difference-variable change of
  variables `PaperLib.NonlocalCombustion.nonlocalDiffTrunc_eq_sub`, and translation invariance
  `PaperLib.NonlocalCombustion.nonlocalDiffTrunc_comp_add`,
  `PaperLib.NonlocalCombustion.HasNonlocalDiffOp.comp_add`,
  `PaperLib.NonlocalCombustion.nonlocalDiffOp_comp_add`.
* `PaperLib.NonlocalCombustion.taylor_second_ge_of_deriv2_ge`,
  `PaperLib.NonlocalCombustion.taylor_second_le_of_deriv2_le`,
  `PaperLib.NonlocalCombustion.abs_taylor_second_le_of_abs_deriv2_le`:
  one-dimensional second-order Taylor remainder lower, upper, and two-sided modulus bounds for
  $C^2$ functions from second-derivative bounds on $[x - r, x + r]$.
* `PaperLib.NonlocalCombustion.integrableOn_taylor_mul_J`,
  `PaperLib.NonlocalCombustion.integrableOn_diff_mul_J_tail`,
  `PaperLib.NonlocalCombustion.integrableOn_diff_mul_J_tail_Ici`,
  `PaperLib.NonlocalCombustion.hasNonlocalDiffOp_of_contDiff_two`,
  `PaperLib.NonlocalCombustion.nonlocalDiffOp_eq_split`:
  integrability of the second-order Taylor core and bounded exterior tail, principal-value
  existence, and exact near/far splitting representation for bounded $C^2$ functions.
* `PaperLib.NonlocalCombustion.nonlocalDiffOp_ge_of_secondDeriv_ge`,
  `PaperLib.NonlocalCombustion.nonlocalDiffOp_ge_split_three`:
  quantitative lower bounds on $\mathcal{D}[u](x)$ from local lower bounds on $u''$ and three-zone
  $(-\infty, -r) \cup [-r, r] \cup (r, \infty)$ decomposition.
* `PaperLib.NonlocalCombustion.HasNonlocalDiffOp.nonpos_of_isMax`,
  `PaperLib.NonlocalCombustion.nonlocalDiffOp_nonpos_of_isMax`,
  `PaperLib.NonlocalCombustion.HasNonlocalDiffOp.le_of_le_of_eq`,
  `PaperLib.NonlocalCombustion.hasNonlocalDiffOp_of_integrable`,
  `PaperLib.NonlocalCombustion.nonlocalDiffOp_eq_of_integrable`,
  `PaperLib.NonlocalCombustion.hasNonlocalDiffOp_of_const_on_ball`,
  `PaperLib.NonlocalCombustion.nonlocalDiffOp_eq_of_const_on_ball`,
  `PaperLib.NonlocalCombustion.hasNonlocalDiffOp_of_const_left`,
  `PaperLib.NonlocalCombustion.nonlocalDiffOp_eq_of_const_left`,
  `PaperLib.NonlocalCombustion.nonlocalDiffOp_eq_sub_of_const_left`:
  pointwise nonlocal maximum principle, touching comparison principle, integrable-kernel
  representation, locally constant ball reduction, and left-constant half-line reduction.
-/

public section

noncomputable section

namespace PaperLib.NonlocalCombustion

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

/-! ### Part 1: Truncated and Principal-Value Nonlocal Difference Operators -/

section Defs

/-- Truncated one-dimensional nonlocal difference integral
$\mathcal{D}_\delta[u](x) = \int_{|z| \ge \delta} (u(x + z) - u(x)) J(z) \, dz$ at cutoff
$\delta \in \mathbb{R}$. -/
def nonlocalDiffTrunc (J : ℝ → ℝ) (δ : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z in {z : ℝ | δ ≤ |z|}, (u (x + z) - u x) * J z

/-- Definitional expansion of `nonlocalDiffTrunc`. -/
theorem nonlocalDiffTrunc_def (J : ℝ → ℝ) (δ : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nonlocalDiffTrunc J δ u x = ∫ z in {z : ℝ | δ ≤ |z|}, (u (x + z) - u x) * J z := by
  rfl

/-- Predicate asserting that the principal-value nonlocal integro-differential operator of $u$ with
kernel $J$ exists at $x$ and equals $L$, i.e., $\mathcal{D}_\delta[u](x) \to L$ as
$\delta \to 0^+$. -/
def HasNonlocalDiffOp (J : ℝ → ℝ) (u : ℝ → ℝ) (x L : ℝ) : Prop :=
  Tendsto (fun δ ↦ nonlocalDiffTrunc J δ u x) (𝓝[>] 0) (𝓝 L)

/-- Definitional expansion of `HasNonlocalDiffOp`. -/
theorem hasNonlocalDiffOp_def (J : ℝ → ℝ) (u : ℝ → ℝ) (x L : ℝ) :
    HasNonlocalDiffOp J u x L =
      Tendsto (fun δ ↦ nonlocalDiffTrunc J δ u x) (𝓝[>] 0) (𝓝 L) := by
  rfl

@[simp, grind =]
theorem hasNonlocalDiffOp_iff {J : ℝ → ℝ} {u : ℝ → ℝ} {x L : ℝ} :
    HasNonlocalDiffOp J u x L ↔
      Tendsto (fun δ ↦ nonlocalDiffTrunc J δ u x) (𝓝[>] 0) (𝓝 L) := by
  rfl

/-- Principal-value nonlocal integro-differential operator
$\mathcal{D}[u](x) = \lim_{\delta \to 0^+} \mathcal{D}_\delta[u](x)$ via `Filter.limUnder`. -/
def nonlocalDiffOp (J : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  Filter.limUnder (𝓝[>] (0 : ℝ)) (fun δ ↦ nonlocalDiffTrunc J δ u x)

/-- Definitional expansion of `nonlocalDiffOp`. -/
theorem nonlocalDiffOp_def (J : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nonlocalDiffOp J u x =
      Filter.limUnder (𝓝[>] (0 : ℝ)) (fun δ ↦ nonlocalDiffTrunc J δ u x) := by
  rfl

/-- If $u$ has principal-value nonlocal operator value $L$ at $x$, then `nonlocalDiffOp J u x = L`.
-/
theorem HasNonlocalDiffOp.eq_nonlocalDiffOp {J : ℝ → ℝ} {u : ℝ → ℝ} {x L : ℝ}
    (h : HasNonlocalDiffOp J u x L) : nonlocalDiffOp J u x = L :=
  Filter.Tendsto.limUnder_eq h

/-- Uniqueness of the principal-value nonlocal operator value at a point $x$. -/
theorem HasNonlocalDiffOp.unique {J : ℝ → ℝ} {u : ℝ → ℝ} {x L₁ L₂ : ℝ}
    (h₁ : HasNonlocalDiffOp J u x L₁) (h₂ : HasNonlocalDiffOp J u x L₂) : L₁ = L₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Change of variables $y = x + z$ rewriting `nonlocalDiffTrunc` for an even kernel $J$ as an
integral over $\{y \in \mathbb{R} \mid \delta \le |x - y|\}$ of $(u(y) - u(x)) J(x - y)$. -/
theorem nonlocalDiffTrunc_eq_sub {J : ℝ → ℝ} (hJsymm : ∀ z, J (-z) = J z)
    (δ : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nonlocalDiffTrunc J δ u x = ∫ y in {y : ℝ | δ ≤ |x - y|}, (u y - u x) * J (x - y) := by
  rw [nonlocalDiffTrunc_def]
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.addLeft x
  have hmp : MeasurePreserving e volume volume := measurePreserving_add_left volume x
  have hs : MeasurableSet {z : ℝ | δ ≤ |z|} :=
    measurableSet_Ici.preimage continuous_abs.measurable
  have hpre : e ⁻¹' {y : ℝ | δ ≤ |x - y|} = {z : ℝ | δ ≤ |z|} := by
    ext z
    simp [e, abs_neg]
  rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding _ {y : ℝ | δ ≤ |x - y|}, hpre]
  refine setIntegral_congr_fun hs fun z _ ↦ ?_
  have hsub : x - (x + z) = -z := by ring
  simp only [e, MeasurableEquiv.coe_addLeft, hsub, hJsymm]

@[simp]
theorem nonlocalDiffTrunc_const (J : ℝ → ℝ) (δ c x : ℝ) :
    nonlocalDiffTrunc J δ (fun _ ↦ c) x = 0 := by
  simp [nonlocalDiffTrunc_def]

/-- Every constant function has principal-value nonlocal operator equal to $0$. -/
theorem HasNonlocalDiffOp.const (J : ℝ → ℝ) (c x : ℝ) :
    HasNonlocalDiffOp J (fun _ ↦ c) x 0 := by
  simp [HasNonlocalDiffOp]

/-- The principal-value nonlocal operator annihilates constant functions. -/
@[simp]
theorem nonlocalDiffOp_const (J : ℝ → ℝ) (c x : ℝ) :
    nonlocalDiffOp J (fun _ ↦ c) x = 0 :=
  (HasNonlocalDiffOp.const J c x).eq_nonlocalDiffOp

@[simp, grind =]
theorem nonlocalDiffTrunc_zero (J : ℝ → ℝ) (δ x : ℝ) :
    nonlocalDiffTrunc J δ 0 x = 0 :=
  nonlocalDiffTrunc_const J δ 0 x

@[simp, grind =]
theorem nonlocalDiffOp_zero (J : ℝ → ℝ) (x : ℝ) :
    nonlocalDiffOp J 0 x = 0 :=
  nonlocalDiffOp_const J 0 x

@[simp]
theorem nonlocalDiffTrunc_add_const (J : ℝ → ℝ) (δ : ℝ) (u : ℝ → ℝ) (c x : ℝ) :
    nonlocalDiffTrunc J δ (fun y ↦ u y + c) x = nonlocalDiffTrunc J δ u x := by
  simp only [nonlocalDiffTrunc_def, add_sub_add_right_eq_sub]

/-- Adding a constant to $u$ leaves its principal-value nonlocal operator unchanged. -/
theorem HasNonlocalDiffOp.add_const {J : ℝ → ℝ} {u : ℝ → ℝ} {x L : ℝ}
    (h : HasNonlocalDiffOp J u x L) (c : ℝ) :
    HasNonlocalDiffOp J (fun y ↦ u y + c) x L := by
  rw [hasNonlocalDiffOp_iff]
  simpa only [nonlocalDiffTrunc_add_const] using hasNonlocalDiffOp_iff.mp h

@[simp]
theorem nonlocalDiffOp_add_const (J : ℝ → ℝ) (u : ℝ → ℝ) (c x : ℝ) :
    nonlocalDiffOp J (fun y ↦ u y + c) x = nonlocalDiffOp J u x := by
  simp only [nonlocalDiffOp_def, nonlocalDiffTrunc_add_const]

@[simp]
theorem nonlocalDiffTrunc_const_mul (J : ℝ → ℝ) (δ c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nonlocalDiffTrunc J δ (fun y ↦ c * u y) x = c * nonlocalDiffTrunc J δ u x := by
  have hs : MeasurableSet {z : ℝ | δ ≤ |z|} :=
    measurableSet_Ici.preimage continuous_abs.measurable
  rw [nonlocalDiffTrunc_def, nonlocalDiffTrunc_def, ← integral_const_mul]
  refine setIntegral_congr_fun hs fun z _ ↦ ?_
  ring

/-- Scalar homogeneity of `HasNonlocalDiffOp` under left multiplication by a constant. -/
theorem HasNonlocalDiffOp.const_mul {J : ℝ → ℝ} {u : ℝ → ℝ} {x L : ℝ}
    (h : HasNonlocalDiffOp J u x L) (c : ℝ) :
    HasNonlocalDiffOp J (fun y ↦ c * u y) x (c * L) := by
  rw [hasNonlocalDiffOp_iff]
  simpa only [nonlocalDiffTrunc_const_mul] using (hasNonlocalDiffOp_iff.mp h).const_mul c

/-- Scalar homogeneity of `nonlocalDiffOp` when `HasNonlocalDiffOp J u x L` holds. -/
theorem nonlocalDiffOp_const_mul {J : ℝ → ℝ} {u : ℝ → ℝ} {x L : ℝ}
    (h : HasNonlocalDiffOp J u x L) (c : ℝ) :
    nonlocalDiffOp J (fun y ↦ c * u y) x = c * nonlocalDiffOp J u x := by
  rw [(h.const_mul c).eq_nonlocalDiffOp, h.eq_nonlocalDiffOp]

/-- Additivity of `HasNonlocalDiffOp` for two functions whose truncated difference integrals are
eventually integrable as $\delta \to 0^+$. -/
theorem HasNonlocalDiffOp.add {J : ℝ → ℝ} {u v : ℝ → ℝ} {x Lu Lv : ℝ}
    (hu : HasNonlocalDiffOp J u x Lu) (hv : HasNonlocalDiffOp J v x Lv)
    (huint : ∀ᶠ δ in 𝓝[>] 0, IntegrableOn (fun z ↦ (u (x + z) - u x) * J z) {z | δ ≤ |z|} volume)
    (hvint : ∀ᶠ δ in 𝓝[>] 0, IntegrableOn (fun z ↦ (v (x + z) - v x) * J z) {z | δ ≤ |z|} volume) :
    HasNonlocalDiffOp J (fun y ↦ u y + v y) x (Lu + Lv) := by
  rw [hasNonlocalDiffOp_iff]
  refine ((hasNonlocalDiffOp_iff.mp hu).add (hasNonlocalDiffOp_iff.mp hv)).congr' ?_
  filter_upwards [huint, hvint] with δ hδu hδv
  have hs : MeasurableSet {z : ℝ | δ ≤ |z|} :=
    measurableSet_Ici.preimage continuous_abs.measurable
  rw [nonlocalDiffTrunc_def, nonlocalDiffTrunc_def, nonlocalDiffTrunc_def, ← integral_add hδu hδv]
  refine setIntegral_congr_fun hs fun z _ ↦ ?_
  ring

/-- Subtractivity of `HasNonlocalDiffOp` for two functions whose truncated difference integrals are
eventually integrable as $\delta \to 0^+$. -/
theorem HasNonlocalDiffOp.sub {J : ℝ → ℝ} {u v : ℝ → ℝ} {x Lu Lv : ℝ}
    (hu : HasNonlocalDiffOp J u x Lu) (hv : HasNonlocalDiffOp J v x Lv)
    (huint : ∀ᶠ δ in 𝓝[>] 0, IntegrableOn (fun z ↦ (u (x + z) - u x) * J z) {z | δ ≤ |z|} volume)
    (hvint : ∀ᶠ δ in 𝓝[>] 0, IntegrableOn (fun z ↦ (v (x + z) - v x) * J z) {z | δ ≤ |z|} volume) :
    HasNonlocalDiffOp J (fun y ↦ u y - v y) x (Lu - Lv) := by
  rw [hasNonlocalDiffOp_iff]
  refine ((hasNonlocalDiffOp_iff.mp hu).sub (hasNonlocalDiffOp_iff.mp hv)).congr' ?_
  filter_upwards [huint, hvint] with δ hδu hδv
  have hs : MeasurableSet {z : ℝ | δ ≤ |z|} :=
    measurableSet_Ici.preimage continuous_abs.measurable
  rw [nonlocalDiffTrunc_def, nonlocalDiffTrunc_def, nonlocalDiffTrunc_def, ← integral_sub hδu hδv]
  refine setIntegral_congr_fun hs fun z _ ↦ ?_
  ring

/-! ### Translation Invariance -/

/-- Spatial translation invariance of the truncated nonlocal difference integral:
$\mathcal{D}_\delta[u(\cdot + a)](x) = \mathcal{D}_\delta[u](x + a)$. -/
@[simp]
theorem nonlocalDiffTrunc_comp_add (J : ℝ → ℝ) (δ : ℝ) (u : ℝ → ℝ) (a x : ℝ) :
    nonlocalDiffTrunc J δ (fun y ↦ u (y + a)) x = nonlocalDiffTrunc J δ u (x + a) := by
  simp only [nonlocalDiffTrunc_def]
  congr 1 with z
  rw [show x + z + a = x + a + z by ring]

/-- Spatial translation invariance of `HasNonlocalDiffOp`: if $u$ has nonlocal operator value $L$
at $x + a$, then $y \mapsto u(y + a)$ has nonlocal operator value $L$ at $x$. -/
theorem HasNonlocalDiffOp.comp_add {J : ℝ → ℝ} {u : ℝ → ℝ} {x a L : ℝ}
    (h : HasNonlocalDiffOp J u (x + a) L) :
    HasNonlocalDiffOp J (fun y ↦ u (y + a)) x L := by
  rw [hasNonlocalDiffOp_iff]
  simpa only [nonlocalDiffTrunc_comp_add] using hasNonlocalDiffOp_iff.mp h

/-- Spatial translation invariance of `nonlocalDiffOp`:
$\mathcal{D}[u(\cdot + a)](x) = \mathcal{D}[u](x + a)$. -/
@[simp]
theorem nonlocalDiffOp_comp_add (J : ℝ → ℝ) (u : ℝ → ℝ) (a x : ℝ) :
    nonlocalDiffOp J (fun y ↦ u (y + a)) x = nonlocalDiffOp J u (x + a) := by
  simp only [nonlocalDiffOp_def, nonlocalDiffTrunc_comp_add]

end Defs

/-! ### Part 2: Elementary 1D Second-Order Taylor Bounds via Monotonicity -/

section TaylorBounds

/-- Second-order Taylor lower bound on $[x - r, x + r]$ via monotonicity: if $u \in C^2(\mathbb{R})$
and $m \le u''(x + \xi)$ for all $\xi \in [-r, r]$, then
$(m / 2) z^2 \le u(x + z) - u(x) - u'(x) z$ for all $z \in [-r, r]$. -/
theorem taylor_second_ge_of_deriv2_ge {u : ℝ → ℝ} {x r m : ℝ}
    (hu : ContDiff ℝ 2 u) (hderiv2 : ∀ ξ ∈ Icc (-r) r, m ≤ deriv (deriv u) (x + ξ))
    {z : ℝ} (hz : z ∈ Icc (-r) r) :
    (m / 2) * z ^ 2 ≤ u (x + z) - u x - deriv u x * z := by
  have hu_diff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hdu_diff : Differentiable ℝ (deriv u) := hu.differentiable_deriv_two
  let φ : ℝ → ℝ := fun t ↦ u (x + t) - u x - deriv u x * t - (m / 2) * t ^ 2
  let ψ : ℝ → ℝ := fun t ↦ deriv u (x + t) - deriv u x - m * t
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hφ_deriv : ∀ t, HasDerivAt φ (ψ t) t := fun t ↦ by
    have h1 : HasDerivAt (fun t ↦ u (x + t)) (deriv u (x + t)) t :=
      HasDerivAt.comp_const_add x t (hu_diff (x + t)).hasDerivAt
    have h2 : HasDerivAt (fun t ↦ deriv u x * t) (deriv u x) t := by
      simpa using (hasDerivAt_id t).const_mul (deriv u x)
    have h3 : HasDerivAt (fun t ↦ (m / 2) * t ^ 2) (m * t) t := by
      convert ((hasDerivAt_pow 2 t).const_mul (m / 2)) using 1
      ring
    exact ((h1.sub_const (u x)).sub h2).sub h3
  have hψ_deriv : ∀ t, HasDerivAt ψ (deriv (deriv u) (x + t) - m) t := fun t ↦ by
    have h1 : HasDerivAt (fun t ↦ deriv u (x + t)) (deriv (deriv u) (x + t)) t :=
      HasDerivAt.comp_const_add x t (hdu_diff (x + t)).hasDerivAt
    have h2 : HasDerivAt (fun t ↦ m * t) m t := by
      simpa using (hasDerivAt_id t).const_mul m
    exact (h1.sub_const (deriv u x)).sub h2
  have hφ_cont : ∀ s, ContinuousOn φ s := fun s ↦
    (Differentiable.continuous fun t ↦ (hφ_deriv t).differentiableAt).continuousOn
  have hψ_cont : ∀ s, ContinuousOn ψ s := fun s ↦
    (Differentiable.continuous fun t ↦ (hψ_deriv t).differentiableAt).continuousOn
  have hψ_mono : MonotoneOn ψ (Icc (-r) r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (-r) r) (hψ_cont _)
      (fun t _ ↦ (hψ_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hψ_deriv t).deriv, sub_nonneg]
    exact hderiv2 t (interior_subset ht)
  have h0_mem : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith [hz.1, hz.2], by linarith [hz.1, hz.2]⟩
  suffices h0 : 0 ≤ φ z by
    dsimp only [φ] at h0
    linarith
  rcases le_total 0 z with h0z | hz0
  · have hφ_mono : MonotoneOn φ (Icc 0 z) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 z) (hφ_cont _)
        (fun t _ ↦ (hφ_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      have ht_mem : t ∈ Icc 0 z := interior_subset ht
      have ht_r : t ∈ Icc (-r) r := ⟨by linarith [h0_mem.1, ht_mem.1], ht_mem.2.trans hz.2⟩
      rw [(hφ_deriv t).deriv, ← hψ0]
      exact hψ_mono h0_mem ht_r ht_mem.1
    rw [← hφ0]
    exact hφ_mono ⟨le_rfl, h0z⟩ ⟨h0z, le_rfl⟩ h0z
  · have hφ_anti : AntitoneOn φ (Icc z 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc z 0) (hφ_cont _)
        (fun t _ ↦ (hφ_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      have ht_mem : t ∈ Icc z 0 := interior_subset ht
      have ht_r : t ∈ Icc (-r) r := ⟨hz.1.trans ht_mem.1, by linarith [ht_mem.2, h0_mem.2]⟩
      rw [(hφ_deriv t).deriv, ← hψ0]
      exact hψ_mono ht_r h0_mem ht_mem.2
    rw [← hφ0]
    exact hφ_anti ⟨le_rfl, hz0⟩ ⟨hz0, le_rfl⟩ hz0

/-- Second-order Taylor upper bound on $[x - r, x + r]$ via monotonicity: if $u \in C^2(\mathbb{R})$
and $u''(x + \xi) \le M$ for all $\xi \in [-r, r]$, then
$u(x + z) - u(x) - u'(x) z \le (M / 2) z^2$ for all $z \in [-r, r]$. -/
theorem taylor_second_le_of_deriv2_le {u : ℝ → ℝ} {x r M : ℝ}
    (hu : ContDiff ℝ 2 u) (hderiv2 : ∀ ξ ∈ Icc (-r) r, deriv (deriv u) (x + ξ) ≤ M)
    {z : ℝ} (hz : z ∈ Icc (-r) r) :
    u (x + z) - u x - deriv u x * z ≤ (M / 2) * z ^ 2 := by
  have hneg := taylor_second_ge_of_deriv2_ge (u := fun y ↦ -u y) (x := x) (r := r) (m := -M)
    hu.neg (fun ξ hξ ↦ by
      have hd1 : deriv (fun y ↦ -u y) = fun y ↦ -deriv u y := funext fun y ↦ deriv.neg
      have hd2 : deriv (deriv (fun y ↦ -u y)) (x + ξ) = -deriv (deriv u) (x + ξ) := by
        rw [hd1]; exact deriv.neg
      rw [hd2, neg_le_neg_iff]
      exact hderiv2 ξ hξ) hz
  have hd : deriv (fun y ↦ -u y) x = -deriv u x := deriv.neg
  rw [hd] at hneg
  linarith

/-- Two-sided modulus bound on the second-order Taylor remainder: if $u \in C^2(\mathbb{R})$ and
$|u''(x + \xi)| \le M$ for all $\xi \in [-r, r]$, then
$|u(x + z) - u(x) - u'(x) z| \le (M / 2) z^2$ for all $z \in [-r, r]$. -/
theorem abs_taylor_second_le_of_abs_deriv2_le {u : ℝ → ℝ} {x r M : ℝ}
    (hu : ContDiff ℝ 2 u) (hderiv2 : ∀ ξ ∈ Icc (-r) r, |deriv (deriv u) (x + ξ)| ≤ M)
    {z : ℝ} (hz : z ∈ Icc (-r) r) :
    |u (x + z) - u x - deriv u x * z| ≤ (M / 2) * z ^ 2 := by
  rw [abs_le]
  refine ⟨?_, taylor_second_le_of_deriv2_le hu (fun ξ hξ ↦ (le_abs_self _).trans (hderiv2 ξ hξ)) hz⟩
  have hge := taylor_second_ge_of_deriv2_ge hu (m := -M)
    (fun ξ hξ ↦ neg_le_of_abs_le (hderiv2 ξ hξ)) hz
  linarith

end TaylorBounds

/-! ### Part 3: Principal-Value Existence and Splitting Representation for Bounded $C^2$ Profiles -/

section PrincipalValueC2

/-- For $u \in C^2(\mathbb{R})$, the second-order Taylor remainder multiplied by $J(z)$ is
integrable on $[-r, r]$ whenever $z \mapsto J(z) z^2$ is integrable on $[-r, r]$. -/
theorem integrableOn_taylor_mul_J {J u : ℝ → ℝ} {x r : ℝ}
    (hJloc : IntegrableOn (fun z ↦ J z * z ^ 2) (Icc (-r) r) volume)
    (hu_c2 : ContDiff ℝ 2 u) :
    IntegrableOn (fun z ↦ (u (x + z) - u x - deriv u x * z) * J z) (Icc (-r) r) volume := by
  rcases lt_or_ge r 0 with hr | _hr
  · rw [Icc_eq_empty (by linarith)]
    exact integrableOn_empty
  · have hcont_d2 : Continuous (fun ξ ↦ |deriv (deriv u) (x + ξ)|) := by
      have hd2 : Continuous (deriv (deriv u)) := by
        have h1 : ContDiff ℝ 1 (deriv u) := hu_c2.deriv'
        exact h1.continuous_deriv_one
      exact continuous_abs.comp (hd2.comp (continuous_const.add continuous_id))
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_d2.continuousOn
    have hcont_rem : Continuous (fun z ↦ u (x + z) - u x - deriv u x * z) :=
      ((hu_c2.continuous.comp (continuous_const.add continuous_id)).sub continuous_const).sub
        (continuous_const.mul continuous_id)
    have hmeas : AEStronglyMeasurable
        (fun z ↦ (u (x + z) - u x - deriv u x * z) * J z)
        (volume.restrict (Icc (-r) r)) := by
      have hJ_meas : AEStronglyMeasurable J (volume.restrict (Icc (-r) r)) := by
        have hsq_meas : AEStronglyMeasurable (fun z : ℝ ↦ (z ^ 2)⁻¹)
            (volume.restrict (Icc (-r) r)) :=
          ((continuous_id.pow 2).measurable.inv).aestronglyMeasurable
        refine (hJloc.aestronglyMeasurable.mul hsq_meas).congr ?_
        have h0 : ∀ᵐ z ∂volume.restrict (Icc (-r) r), z ≠ 0 :=
          ae_restrict_of_ae (Measure.ae_ne volume 0)
        filter_upwards [h0] with z hz
        simp [pow_ne_zero 2 hz]
      exact hcont_rem.aestronglyMeasurable.mul hJ_meas
    refine (hJloc.norm.const_mul (M / 2)).mono' hmeas ?_
    refine (ae_restrict_mem measurableSet_Icc).mono fun z hz ↦ ?_
    have hbod : ∀ ξ ∈ Icc (-r) r, |deriv (deriv u) (x + ξ)| ≤ M := fun ξ hξ ↦ by
      simpa using hM ξ hξ
    have htay := abs_taylor_second_le_of_abs_deriv2_le hu_c2 hbod hz
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_sq]
    calc
      |u (x + z) - u x - deriv u x * z| * |J z|
          ≤ ((M / 2) * z ^ 2) * |J z| := mul_le_mul_of_nonneg_right htay (abs_nonneg _)
      _ = M / 2 * (|J z| * z ^ 2) := by ring

/-- On the closed exterior $\{z \mid r \le |z|\}$, $(u(x + z) - u(x)) J(z)$ is integrable for any
bounded measurable function $u$ and kernel $J$ integrable on $\{z \mid r \le |z|\}$. -/
theorem integrableOn_diff_mul_J_tail_Ici {J u : ℝ → ℝ} {x r : ℝ}
    (hJtail : IntegrableOn J {z | r ≤ |z|} volume)
    (hu_meas : AEStronglyMeasurable u volume)
    (hu_bdd : ∃ M, ∀ y, |u y| ≤ M) :
    IntegrableOn (fun z ↦ (u (x + z) - u x) * J z) {z | r ≤ |z|} volume := by
  obtain ⟨M, hM⟩ := hu_bdd
  have hu_shift : AEStronglyMeasurable (fun z ↦ u (x + z) - u x) volume :=
    ((measurePreserving_add_left volume x).aestronglyMeasurable_comp_iff
      (MeasurableEquiv.addLeft x).measurableEmbedding).mpr hu_meas |>.sub aestronglyMeasurable_const
  have hmeas : AEStronglyMeasurable (fun z ↦ (u (x + z) - u x) * J z)
      (volume.restrict {z | r ≤ |z|}) :=
    hu_shift.restrict.mul hJtail.aestronglyMeasurable
  refine (hJtail.norm.const_mul (2 * M)).mono' hmeas ?_
  refine ae_of_all _ fun z ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  have hdiff : |u (x + z) - u x| ≤ 2 * M := by
    calc
      |u (x + z) - u x| ≤ |u (x + z)| + |u x| := abs_sub _ _
      _ ≤ M + M := add_le_add (hM (x + z)) (hM x)
      _ = 2 * M := by ring
  exact mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)

/-- On the strict exterior $\{z \mid r < |z|\}$, $(u(x + z) - u(x)) J(z)$ is integrable for any
bounded measurable function $u$ and kernel $J$ integrable on $\{z \mid r \le |z|\}$. -/
theorem integrableOn_diff_mul_J_tail {J u : ℝ → ℝ} {x r : ℝ}
    (hJtail : IntegrableOn J {z | r ≤ |z|} volume)
    (hu_meas : AEStronglyMeasurable u volume)
    (hu_bdd : ∃ M, ∀ y, |u y| ≤ M) :
    IntegrableOn (fun z ↦ (u (x + z) - u x) * J z) {z | r < |z|} volume :=
  (integrableOn_diff_mul_J_tail_Ici hJtail hu_meas hu_bdd).mono_set fun _ hz ↦
    le_of_lt (show r < |_| from hz)

private theorem annulus_union_tail_eq {δ r : ℝ} (hδr : δ ≤ r) :
    {z : ℝ | δ ≤ |z|} = ({z : ℝ | δ ≤ |z| ∧ |z| ≤ r}) ∪ {z : ℝ | r < |z|} := by
  ext z
  simp only [mem_ofPred_eq, mem_union]
  exact ⟨fun h ↦ (le_or_gt |z| r).imp (fun hle ↦ ⟨h, hle⟩) id,
    fun h ↦ h.elim And.left fun hgt ↦ hδr.trans (le_of_lt hgt)⟩

private theorem disjoint_annulus_tail (δ r : ℝ) :
    Disjoint {z : ℝ | δ ≤ |z| ∧ |z| ≤ r} {z : ℝ | r < |z|} :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ not_lt_of_ge h₁.2 h₂

private theorem setIntegral_odd_annulus_eq_zero {J : ℝ → ℝ}
    (hJsymm : ∀ z, J (-z) = J z) (c δ r : ℝ) :
    ∫ z in {z : ℝ | δ ≤ |z| ∧ |z| ≤ r}, (c * z) * J z = 0 := by
  let s : Set ℝ := {z : ℝ | δ ≤ |z| ∧ |z| ≤ r}
  have hs : MeasurableSet s :=
    (measurableSet_Ici.preimage continuous_abs.measurable).inter
      (measurableSet_Iic.preimage continuous_abs.measurable)
  rw [← integral_indicator hs]
  refine MeasureTheory.integral_eq_zero_of_odd fun z ↦ ?_
  have hmem : -z ∈ s ↔ z ∈ s := by simp [s, abs_neg]
  by_cases hz : z ∈ s
  · have hnz : -z ∈ s := hmem.mpr hz
    simp only [indicator_of_mem hz, indicator_of_mem hnz, hJsymm]
    ring
  · have hnz : -z ∉ s := fun h ↦ hz (hmem.mp h)
    simp [indicator_of_notMem hz, indicator_of_notMem hnz]

/-- Principal-value existence and near/far splitting representation for bounded $C^2$ functions:
under symmetry of $J$, local second-moment integrability on $[-r, r]$ ($r > 0$), and exterior
integrability on $\{|z| \ge r\}$, $\mathcal{D}_\delta[u](x)$ converges as $\delta \to 0^+$ to
$\int_{-r}^r (u(x + z) - u(x) - u'(x) z) J(z) \, dz + \int_{|z| > r} (u(x + z) - u(x)) J(z) \, dz$.
-/
theorem hasNonlocalDiffOp_of_contDiff_two {J u : ℝ → ℝ} {x r : ℝ}
    (hJsymm : ∀ z, J (-z) = J z) (hr : 0 < r)
    (hJloc : IntegrableOn (fun z ↦ J z * z ^ 2) (Icc (-r) r) volume)
    (hJtail : IntegrableOn J {z | r ≤ |z|} volume)
    (hu_c2 : ContDiff ℝ 2 u) (hu_bdd : ∃ M, ∀ y, |u y| ≤ M) :
    HasNonlocalDiffOp J u x
      ((∫ z in Icc (-r) r, (u (x + z) - u x - deriv u x * z) * J z) +
        (∫ z in {z | r < |z|}, (u (x + z) - u x) * J z)) := by
  rw [hasNonlocalDiffOp_iff]
  let g : ℝ → ℝ := fun z ↦ (u (x + z) - u x - deriv u x * z) * J z
  let h : ℝ → ℝ := fun z ↦ (u (x + z) - u x) * J z
  have hg_int : IntegrableOn g (Icc (-r) r) volume :=
    integrableOn_taylor_mul_J hJloc hu_c2
  have hh_tail : IntegrableOn h {z | r < |z|} volume :=
    integrableOn_diff_mul_J_tail hJtail hu_c2.continuous.aestronglyMeasurable hu_bdd
  have hsplit : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      nonlocalDiffTrunc J δ u x =
        (∫ z in {z : ℝ | δ ≤ |z| ∧ |z| ≤ r}, g z) + ∫ z in {z | r < |z|}, h z := by
    filter_upwards [Ioc_mem_nhdsGT hr] with δ ⟨hδ0, hδr⟩
    let A : Set ℝ := {z : ℝ | δ ≤ |z| ∧ |z| ≤ r}
    have hA_meas : MeasurableSet A :=
      (measurableSet_Ici.preimage continuous_abs.measurable).inter
        (measurableSet_Iic.preimage continuous_abs.measurable)
    have hA_sub_Icc : A ⊆ Icc (-r) r := fun z hz ↦ abs_le.mp hz.2
    have hJA : IntegrableOn J A volume := by
      have hJloc_A : IntegrableOn (fun z ↦ J z * z ^ 2) A volume := hJloc.mono_set hA_sub_Icc
      have hJ_meas : AEStronglyMeasurable J (volume.restrict A) := by
        have hsq_inv : AEStronglyMeasurable (fun z : ℝ ↦ (z ^ 2)⁻¹) (volume.restrict A) :=
          ((continuous_id.pow 2).measurable.inv).aestronglyMeasurable
        refine (hJloc_A.aestronglyMeasurable.mul hsq_inv).congr ?_
        filter_upwards [ae_restrict_mem hA_meas] with z hz
        have hzne : z ≠ 0 := fun h0 ↦ by
          have h0A : δ ≤ 0 := by simpa [A, h0] using hz.1
          linarith
        simp [pow_ne_zero 2 hzne]
      refine (hJloc_A.norm.const_mul ((δ ^ 2)⁻¹)).mono' hJ_meas ?_
      filter_upwards [ae_restrict_mem hA_meas] with z hz
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_sq]
      have hδz : δ ^ 2 ≤ z ^ 2 := by
        rw [← sq_abs z]
        exact pow_le_pow_left₀ hδ0.le hz.1 2
      have hδ2_pos : 0 < δ ^ 2 := pow_pos hδ0 2
      calc
        |J z| = (δ ^ 2)⁻¹ * (|J z| * δ ^ 2) := by field_simp
        _ ≤ (δ ^ 2)⁻¹ * (|J z| * z ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδz (abs_nonneg _))
            (inv_nonneg.mpr hδ2_pos.le)
    have hlin_int : IntegrableOn (fun z ↦ (deriv u x * z) * J z) A volume := by
      have hcont : ContinuousOn (fun z ↦ deriv u x * z) A :=
        (continuous_const.mul continuous_id).continuousOn
      refine (hJA.norm.const_mul (|deriv u x| * r)).mono'
        (hcont.aestronglyMeasurable hA_meas |>.mul hJA.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hA_meas] with z hz
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hz.2 (abs_nonneg _)) (abs_nonneg _)
    have hg_A : IntegrableOn g A volume := hg_int.mono_set hA_sub_Icc
    have hh_A : IntegrableOn h A volume := by
      have heq : h = fun z ↦ g z + (deriv u x * z) * J z := by
        ext z; dsimp only [g, h]; ring
      rw [heq]
      exact hg_A.add hlin_int
    have hT_meas : MeasurableSet {z : ℝ | r < |z|} :=
      measurableSet_Ioi.preimage continuous_abs.measurable
    rw [nonlocalDiffTrunc_def, annulus_union_tail_eq hδr,
      setIntegral_union (disjoint_annulus_tail δ r) hT_meas hh_A hh_tail]
    congr 1
    have heq : (∫ z in A, h z) = (∫ z in A, g z) + ∫ z in A, (deriv u x * z) * J z := by
      have hfun : h = fun z ↦ g z + (deriv u x * z) * J z := by
        ext z; dsimp only [g, h]; ring
      rw [hfun, integral_add hg_A hlin_int]
    rw [heq, setIntegral_odd_annulus_eq_zero hJsymm (deriv u x) δ r, add_zero]
  refine Tendsto.congr' (hsplit.mono fun _ hδ ↦ hδ.symm) ?_
  refine Tendsto.add ?_ tendsto_const_nhds
  have hIcc_meas : MeasurableSet (Icc (-r) r) := measurableSet_Icc
  have hA_meas : ∀ δ : ℝ, MeasurableSet {z : ℝ | δ ≤ |z| ∧ |z| ≤ r} := fun _ ↦
    (measurableSet_Ici.preimage continuous_abs.measurable).inter
      (measurableSet_Iic.preimage continuous_abs.measurable)
  simp_rw [← integral_indicator (hA_meas _), ← integral_indicator hIcc_meas]
  have hg_ind : Integrable ((Icc (-r) r).indicator g) volume :=
    (integrable_indicator_iff hIcc_meas).mpr hg_int
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z ↦ ‖(Icc (-r) r).indicator g z‖)
    (.of_forall fun δ ↦ ?_)
    (.of_forall fun δ ↦ ae_of_all _ fun z ↦ ?_)
    hg_ind.norm ?_
  · have hsub : {z : ℝ | δ ≤ |z| ∧ |z| ≤ r} ⊆ Icc (-r) r := fun z hz ↦ abs_le.mp hz.2
    have hind : {z : ℝ | δ ≤ |z| ∧ |z| ≤ r}.indicator g =
        {z : ℝ | δ ≤ |z| ∧ |z| ≤ r}.indicator ((Icc (-r) r).indicator g) := by
      ext z
      by_cases hz : z ∈ {z : ℝ | δ ≤ |z| ∧ |z| ≤ r}
      · simp [indicator_of_mem hz, indicator_of_mem (hsub hz)]
      · simp [indicator_of_notMem hz]
    rw [hind]
    exact hg_ind.aestronglyMeasurable.indicator (hA_meas δ)
  · by_cases hz : z ∈ {z : ℝ | δ ≤ |z| ∧ |z| ≤ r}
    · have hzIcc : z ∈ Icc (-r) r := abs_le.mp hz.2
      simp [indicator_of_mem hz, indicator_of_mem hzIcc]
    · simp [indicator_of_notMem hz]
  · refine ae_of_all _ fun z ↦ ?_
    by_cases hz0 : z = 0
    · subst hz0
      have h0 : g 0 = 0 := by simp [g]
      have h0I : (Icc (-r) r).indicator g 0 = 0 := by simp [indicator_apply, h0]
      rw [h0I]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ _
      simp [indicator_apply, h0]
    · by_cases hzr : |z| ≤ r
      · have hzIcc : z ∈ Icc (-r) r := abs_le.mp hzr
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (abs_pos.mpr hz0)] with δ hδ
        have hzA : z ∈ {z : ℝ | δ ≤ |z| ∧ |z| ≤ r} := ⟨hδ.2.le, hzr⟩
        rw [indicator_of_mem hzIcc, indicator_of_mem hzA]
      · have hzIcc : z ∉ Icc (-r) r := fun h ↦ hzr (abs_le.mpr h)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with δ _
        have hzA : z ∉ {z : ℝ | δ ≤ |z| ∧ |z| ≤ r} := fun h ↦ hzr h.2
        rw [indicator_of_notMem hzIcc, indicator_of_notMem hzA]

/-- Exact near/far splitting formula for `nonlocalDiffOp J u x` when $u \in C^2(\mathbb{R})$ is
bounded and $J$ is an even kernel with finite second moment on $[-r, r]$ ($r > 0$) and integrable
tail on $\{|z| \ge r\}$. -/
theorem nonlocalDiffOp_eq_split {J u : ℝ → ℝ} {x r : ℝ}
    (hJsymm : ∀ z, J (-z) = J z) (hr : 0 < r)
    (hJloc : IntegrableOn (fun z ↦ J z * z ^ 2) (Icc (-r) r) volume)
    (hJtail : IntegrableOn J {z | r ≤ |z|} volume)
    (hu_c2 : ContDiff ℝ 2 u) (hu_bdd : ∃ M, ∀ y, |u y| ≤ M) :
    nonlocalDiffOp J u x =
      (∫ z in Icc (-r) r, (u (x + z) - u x - deriv u x * z) * J z) +
        (∫ z in {z | r < |z|}, (u (x + z) - u x) * J z) :=
  (hasNonlocalDiffOp_of_contDiff_two hJsymm hr hJloc hJtail hu_c2 hu_bdd).eq_nonlocalDiffOp

/-- Quantitative lower bound on $\mathcal{D}[u](x)$ from a local lower bound $u''(x + \xi) \ge m$
for $\xi \in [-r, r]$, keeping the exact exterior integral over $\{|z| > r\}$. -/
theorem nonlocalDiffOp_ge_of_secondDeriv_ge {J u : ℝ → ℝ} {x r m : ℝ}
    (hJsymm : ∀ z, J (-z) = J z) (hJnn : ∀ z, 0 ≤ J z) (hr : 0 < r)
    (hJloc : IntegrableOn (fun z ↦ J z * z ^ 2) (Icc (-r) r) volume)
    (hJtail : IntegrableOn J {z | r ≤ |z|} volume)
    (hu_c2 : ContDiff ℝ 2 u) (hu_bdd : ∃ M, ∀ y, |u y| ≤ M)
    (hderiv2 : ∀ ξ ∈ Icc (-r) r, m ≤ deriv (deriv u) (x + ξ)) :
    (m / 2) * (∫ z in Icc (-r) r, J z * z ^ 2) +
        (∫ z in {z | r < |z|}, (u (x + z) - u x) * J z) ≤
      nonlocalDiffOp J u x := by
  rw [nonlocalDiffOp_eq_split hJsymm hr hJloc hJtail hu_c2 hu_bdd]
  gcongr
  rw [← integral_const_mul]
  refine setIntegral_mono_on (hJloc.const_mul (m / 2))
    (integrableOn_taylor_mul_J hJloc hu_c2) measurableSet_Icc fun z hz ↦ ?_
  have htay := taylor_second_ge_of_deriv2_ge hu_c2 hderiv2 hz
  calc
    m / 2 * (J z * z ^ 2) = (m / 2 * z ^ 2) * J z := by ring
    _ ≤ (u (x + z) - u x - deriv u x * z) * J z := mul_le_mul_of_nonneg_right htay (hJnn z)

/-- Three-zone lower bound on $\mathcal{D}[u](x)$ splitting the exterior $\{|z| > r\}$ into left
jumps $(-\infty, -r)$ and right jumps $(r, \infty)$, combined with a local second-derivative lower
bound $u''(x + \xi) \ge m$ on $[-r, r]$. -/
theorem nonlocalDiffOp_ge_split_three {J u : ℝ → ℝ} {x r m : ℝ}
    (hJsymm : ∀ z, J (-z) = J z) (hJnn : ∀ z, 0 ≤ J z) (hr : 0 < r)
    (hJloc : IntegrableOn (fun z ↦ J z * z ^ 2) (Icc (-r) r) volume)
    (hJtail : IntegrableOn J {z | r ≤ |z|} volume)
    (hu_c2 : ContDiff ℝ 2 u) (hu_bdd : ∃ M, ∀ y, |u y| ≤ M)
    (hderiv2 : ∀ ξ ∈ Icc (-r) r, m ≤ deriv (deriv u) (x + ξ)) :
    (∫ z in Iio (-r), (u (x + z) - u x) * J z) +
        (m / 2) * (∫ z in Icc (-r) r, J z * z ^ 2) +
        (∫ z in Ioi r, (u (x + z) - u x) * J z) ≤
      nonlocalDiffOp J u x := by
  have hbase :=
    nonlocalDiffOp_ge_of_secondDeriv_ge hJsymm hJnn hr hJloc hJtail hu_c2 hu_bdd hderiv2
  have htail_eq : {z : ℝ | r < |z|} = Iio (-r) ∪ Ioi r := by
    ext z
    simp only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi]
    rw [lt_abs, or_comm]
    exact or_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ Iff.rfl
  have hdisj : Disjoint (Iio (-r)) (Ioi r) :=
    Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ by linarith [mem_Iio.mp hz₁, mem_Ioi.mp hz₂]
  have hint := integrableOn_diff_mul_J_tail (x := x) hJtail
    hu_c2.continuous.aestronglyMeasurable hu_bdd
  rw [htail_eq] at hint hbase
  rw [setIntegral_union hdisj measurableSet_Ioi
    (hint.mono_set subset_union_left) (hint.mono_set subset_union_right)] at hbase
  linarith

end PrincipalValueC2

/-! ### Part 4: Maximum Principle, Touching Monotonicity, Flat Regions & Integrable Kernels -/

section MaximumPrincipleAndSpecializations

/-- Pointwise nonlocal maximum principle: if $J \ge 0$ everywhere and $u$ attains a global maximum
at $x$, then any principal-value nonlocal operator value $L$ of $u$ at $x$ satisfies $L \le 0$. -/
theorem HasNonlocalDiffOp.nonpos_of_isMax {J u : ℝ → ℝ} {x L : ℝ}
    (hJnn : ∀ z, 0 ≤ J z) (hmax : ∀ y, u y ≤ u x) (h : HasNonlocalDiffOp J u x L) :
    L ≤ 0 := by
  refine le_of_tendsto' (hasNonlocalDiffOp_iff.mp h) fun δ ↦ ?_
  rw [nonlocalDiffTrunc_def]
  exact integral_nonpos fun z ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax _)) (hJnn z)

/-- Corollary of the nonlocal maximum principle for `nonlocalDiffOp`: at a global maximum $x$ of
$u$, if $u$ admits a principal-value nonlocal operator at $x$ with $J \ge 0$, then
$\mathcal{D}[u](x) \le 0$. -/
theorem nonlocalDiffOp_nonpos_of_isMax {J u : ℝ → ℝ} {x L : ℝ}
    (hJnn : ∀ z, 0 ≤ J z) (hmax : ∀ y, u y ≤ u x) (h : HasNonlocalDiffOp J u x L) :
    nonlocalDiffOp J u x ≤ 0 := by
  rw [h.eq_nonlocalDiffOp]
  exact h.nonpos_of_isMax hJnn hmax

/-- Touching comparison principle for `HasNonlocalDiffOp`: if $J \ge 0$, $u \le v$ everywhere,
$u(x) = v(x)$, and both $u$ and $v$ have integrable truncated difference integrals for small
$\delta > 0$ and converge to $L_u$ and $L_v$ respectively, then $L_u \le L_v$. -/
theorem HasNonlocalDiffOp.le_of_le_of_eq {J u v : ℝ → ℝ} {x Lu Lv : ℝ}
    (hJnn : ∀ z, 0 ≤ J z) (huv : ∀ y, u y ≤ v y) (heq : u x = v x)
    (hu : HasNonlocalDiffOp J u x Lu) (hv : HasNonlocalDiffOp J v x Lv)
    (huint : ∀ᶠ δ in 𝓝[>] 0, IntegrableOn (fun z ↦ (u (x + z) - u x) * J z) {z | δ ≤ |z|} volume)
    (hvint : ∀ᶠ δ in 𝓝[>] 0, IntegrableOn (fun z ↦ (v (x + z) - v x) * J z) {z | δ ≤ |z|} volume) :
    Lu ≤ Lv := by
  refine le_of_tendsto_of_tendsto (hasNonlocalDiffOp_iff.mp hu) (hasNonlocalDiffOp_iff.mp hv) ?_
  filter_upwards [huint, hvint] with δ hδu hδv
  rw [nonlocalDiffTrunc_def, nonlocalDiffTrunc_def]
  refine integral_mono hδu hδv fun z ↦ ?_
  rw [heq]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_right (huv (x + z)) (v x)) (hJnn z)

/-- Integrable-kernel specialization: when $J \in L^1(\mathbb{R})$ and $u$ is bounded and
a.e.-strongly measurable, the principal-value limit exists without symmetry or smoothness and
equals the full Lebesgue integral $\int_{\mathbb{R}} (u(x + z) - u(x)) J(z) \, dz$. -/
theorem hasNonlocalDiffOp_of_integrable {J u : ℝ → ℝ} {x : ℝ}
    (hJ : Integrable J volume) (hu_meas : AEStronglyMeasurable u volume)
    (hu_bdd : ∃ M, ∀ y, |u y| ≤ M) :
    HasNonlocalDiffOp J u x (∫ z, (u (x + z) - u x) * J z) := by
  rw [hasNonlocalDiffOp_iff]
  let f : ℝ → ℝ := fun z ↦ (u (x + z) - u x) * J z
  have hf_int : Integrable f volume := by
    have huniv : {z : ℝ | 0 ≤ |z|} = univ := by ext z; simp
    have h := integrableOn_diff_mul_J_tail_Ici (x := x) (r := 0)
      (by rw [huniv]; exact hJ.integrableOn) hu_meas hu_bdd
    rwa [huniv, integrableOn_univ] at h
  have hs : ∀ δ : ℝ, MeasurableSet {z : ℝ | δ ≤ |z|} := fun _ ↦
    measurableSet_Ici.preimage continuous_abs.measurable
  simp_rw [nonlocalDiffTrunc_def, ← integral_indicator (hs _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖f z‖)
    (.of_forall fun δ ↦ hf_int.aestronglyMeasurable.indicator (hs δ))
    (.of_forall fun δ ↦ ae_of_all _ fun z ↦ norm_indicator_le_norm_self _ _)
    hf_int.norm ?_
  refine ae_of_all _ fun z ↦ ?_
  by_cases hz : z = 0
  · subst hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ _
    simp [indicator_apply]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (abs_pos.mpr hz)] with δ hδ
    have hmem : z ∈ {z : ℝ | δ ≤ |z|} := hδ.2.le
    simp [indicator_of_mem hmem]

/-- Evaluation of `nonlocalDiffOp` for an integrable kernel $J \in L^1(\mathbb{R})$ and bounded
measurable $u$. -/
theorem nonlocalDiffOp_eq_of_integrable {J u : ℝ → ℝ} {x : ℝ}
    (hJ : Integrable J volume) (hu_meas : AEStronglyMeasurable u volume)
    (hu_bdd : ∃ M, ∀ y, |u y| ≤ M) :
    nonlocalDiffOp J u x = ∫ z, (u (x + z) - u x) * J z :=
  (hasNonlocalDiffOp_of_integrable hJ hu_meas hu_bdd).eq_nonlocalDiffOp

/-- Flat-ball specialization: if $u(x + z) = u(x)$ for all $z \in [-r, r]$ with $r > 0$, then the
truncated nonlocal difference integral is constant for $0 < \delta \le r$, so the principal-value
limit exists without any integrability assumptions on $J$ near $0$ and equals
$\int_{|z| \ge r} (u(x + z) - u(x)) J(z) \, dz$. -/
theorem hasNonlocalDiffOp_of_const_on_ball {J u : ℝ → ℝ} {x r : ℝ}
    (hr : 0 < r) (hconst : ∀ z ∈ Icc (-r) r, u (x + z) = u x) :
    HasNonlocalDiffOp J u x (∫ z in {z | r ≤ |z|}, (u (x + z) - u x) * J z) := by
  rw [hasNonlocalDiffOp_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hr] with δ ⟨_, hδr⟩
  rw [nonlocalDiffTrunc_def]
  have hs₁ : MeasurableSet {z : ℝ | r ≤ |z|} :=
    measurableSet_Ici.preimage continuous_abs.measurable
  have hs₂ : MeasurableSet {z : ℝ | δ ≤ |z|} :=
    measurableSet_Ici.preimage continuous_abs.measurable
  rw [← integral_indicator hs₁, ← integral_indicator hs₂]
  congr 1 with z
  by_cases hzr : r ≤ |z|
  · have hzδ : δ ≤ |z| := hδr.trans hzr
    have hm1 : z ∈ {z : ℝ | r ≤ |z|} := hzr
    have hm2 : z ∈ {z : ℝ | δ ≤ |z|} := hzδ
    simp [indicator_of_mem hm1, indicator_of_mem hm2]
  · have hlt : |z| < r := lt_of_not_ge hzr
    have hzIcc : z ∈ Icc (-r) r := abs_le.mp hlt.le
    have hm1 : z ∉ {z : ℝ | r ≤ |z|} := hzr
    simp [indicator_of_notMem hm1, indicator_apply, hconst z hzIcc]

/-- Evaluation of `nonlocalDiffOp` when $u$ is constant on $[x - r, x + r]$ with $r > 0$. -/
theorem nonlocalDiffOp_eq_of_const_on_ball {J u : ℝ → ℝ} {x r : ℝ}
    (hr : 0 < r) (hconst : ∀ z ∈ Icc (-r) r, u (x + z) = u x) :
    nonlocalDiffOp J u x = ∫ z in {z | r ≤ |z|}, (u (x + z) - u x) * J z :=
  (hasNonlocalDiffOp_of_const_on_ball hr hconst).eq_nonlocalDiffOp

/-- Left-constant specialization: if $u(y) = c$ for all $y \le X$ and $x < X$, then $u$ has
principal-value nonlocal operator at $x$ equal to $\int_{X - x}^\infty (u(x + z) - c) J(z) \, dz$.
-/
theorem hasNonlocalDiffOp_of_const_left {J u : ℝ → ℝ} {c X x : ℝ}
    (hconst : ∀ y ≤ X, u y = c) (hx : x < X) :
    HasNonlocalDiffOp J u x (∫ z in Ioi (X - x), (u (x + z) - c) * J z) := by
  have hr : 0 < X - x := sub_pos.mpr hx
  have hux : u x = c := hconst x hx.le
  have hball : ∀ z ∈ Icc (-(X - x)) (X - x), u (x + z) = u x := fun z hz ↦ by
    rw [hux]
    exact hconst (x + z) (by linarith [hz.2])
  have hbase := hasNonlocalDiffOp_of_const_on_ball (J := J) hr hball
  suffices heq : (∫ z in Ioi (X - x), (u (x + z) - c) * J z) =
      ∫ z in {z | X - x ≤ |z|}, (u (x + z) - u x) * J z by
    rwa [heq]
  have hs₁ : MeasurableSet (Ioi (X - x)) := measurableSet_Ioi
  have hs₂ : MeasurableSet {z : ℝ | X - x ≤ |z|} :=
    measurableSet_Ici.preimage continuous_abs.measurable
  rw [← integral_indicator hs₁, ← integral_indicator hs₂]
  congr 1 with z
  rw [hux]
  by_cases hz : X - x < z
  · have hmem₁ : z ∈ Ioi (X - x) := hz
    have hmem₂ : z ∈ {z : ℝ | X - x ≤ |z|} := hz.le.trans (le_abs_self z)
    rw [indicator_of_mem hmem₁, indicator_of_mem hmem₂]
  · have _hle : z ≤ X - x := le_of_not_gt hz
    have hmem₁ : z ∉ Ioi (X - x) := hz
    have hzero : u (x + z) = c := hconst (x + z) (by linarith)
    simp [indicator_of_notMem hmem₁, indicator_apply, hzero]

/-- Evaluation of `nonlocalDiffOp` on the strict left constant region $x < X$ where $u \equiv c$
on $(-\infty, X]$. -/
theorem nonlocalDiffOp_eq_of_const_left {J u : ℝ → ℝ} {c X x : ℝ}
    (hconst : ∀ y ≤ X, u y = c) (hx : x < X) :
    nonlocalDiffOp J u x = ∫ z in Ioi (X - x), (u (x + z) - c) * J z :=
  (hasNonlocalDiffOp_of_const_left hconst hx).eq_nonlocalDiffOp

/-- Difference-variable form of `hasNonlocalDiffOp_of_const_left` for an even kernel $J$: if
$u(y) = c$ for all $y \le X$ and $x < X$, then $u$ has principal-value nonlocal operator at $x$
equal to $\int_X^\infty (u(y) - c) J(x - y) \, dy$. -/
theorem hasNonlocalDiffOp_sub_of_const_left {J u : ℝ → ℝ} {c X x : ℝ}
    (hJsymm : ∀ z, J (-z) = J z) (hconst : ∀ y ≤ X, u y = c) (hx : x < X) :
    HasNonlocalDiffOp J u x (∫ y in Ioi X, (u y - c) * J (x - y)) := by
  have hbase := hasNonlocalDiffOp_of_const_left (J := J) hconst hx
  suffices heq : (∫ z in Ioi (X - x), (u (x + z) - c) * J z) =
      ∫ y in Ioi X, (u y - c) * J (x - y) by
    rwa [← heq]
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.addLeft x
  have hmp : MeasurePreserving e volume volume := measurePreserving_add_left volume x
  have hpre : e ⁻¹' Ioi X = Ioi (X - x) := by
    ext z
    simp only [e, mem_preimage, MeasurableEquiv.coe_addLeft, mem_Ioi]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding _ (Ioi X), hpre]
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  have hsub : x - (x + z) = -z := by ring
  simp only [e, MeasurableEquiv.coe_addLeft, hsub, hJsymm]

/-- Difference-variable form of `nonlocalDiffOp_eq_of_const_left` for an even kernel $J$: if
$u(y) = c$ for all $y \le X$ and $x < X$, then
$\mathcal{D}[u](x) = \int_X^\infty (u(y) - c) J(x - y) \, dy$. -/
theorem nonlocalDiffOp_eq_sub_of_const_left {J u : ℝ → ℝ} {c X x : ℝ}
    (hJsymm : ∀ z, J (-z) = J z) (hconst : ∀ y ≤ X, u y = c) (hx : x < X) :
    nonlocalDiffOp J u x = ∫ y in Ioi X, (u y - c) * J (x - y) :=
  (hasNonlocalDiffOp_sub_of_const_left hJsymm hconst hx).eq_nonlocalDiffOp

end MaximumPrincipleAndSpecializations

end PaperLib.NonlocalCombustion
