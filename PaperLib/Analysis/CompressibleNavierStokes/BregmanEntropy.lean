module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Polytropic Thermodynamics and Bregman Relative Mechanical Entropy

This module develops the real-power calculus on spacetime half-planes, polytropic barotropic
constitutive laws, strict convexity and Rankine–Hugoniot secant-slope inequalities for polytropic
pressure, and the Bregman relative potential, relative pressure, relative mechanical entropy, and
relative entropy flux for one-dimensional compressible Navier–Stokes equations in Lagrangian mass
coordinates.

## Main declarations

- `CompressibleNavierStokes.upperHalfPlane`, `CompressibleNavierStokes.closedUpperHalfPlane`,
  `CompressibleNavierStokes.uniqueDiffOn_closedUpperHalfPlane`,
  `CompressibleNavierStokes.contDiff_snd_slice_upperHalfPlane`,
  `CompressibleNavierStokes.contDiff_snd_slice_closedUpperHalfPlane`
- `CompressibleNavierStokes.contDiffOn_rpow_of_pos`,
  `CompressibleNavierStokes.rpow_le_max_of_mem_Icc`
- `CompressibleNavierStokes.polytropicPressure`,
  `CompressibleNavierStokes.strictConvexOn_polytropicPressure`,
  `CompressibleNavierStokes.abs_polytropicPressure_sub_le_of_ge`,
  `CompressibleNavierStokes.polytropicPressure_secant_defect_neg`
- `CompressibleNavierStokes.polytropicViscosity`,
  `CompressibleNavierStokes.polytropicInternalEnergy`,
  `CompressibleNavierStokes.strictConvexOn_polytropicInternalEnergy`
- `CompressibleNavierStokes.relativePotential`, `CompressibleNavierStokes.relativePressure`,
  `CompressibleNavierStokes.relativeMechanicalEntropy`,
  `CompressibleNavierStokes.relativeEntropyFlux`
- `CompressibleNavierStokes.relativePotential_nonneg`,
  `CompressibleNavierStokes.relativePotential_eq_zero_iff`,
  `CompressibleNavierStokes.relativePotential_le_quadratic_of_ge`,
  `CompressibleNavierStokes.quadratic_le_relativePotential_of_mem_Icc`
-/

@[expose] public section

open Set Filter
open scoped Topology ContDiff

namespace CompressibleNavierStokes

section HalfPlaneAndRpow

/-- Open forward spacetime half-plane $\mathbb{R}_+^2 = \{(t, x) \in \mathbb{R}^2 \mid t > 0\}$. -/
def upperHalfPlane : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1}

/-- Definitional equality for `upperHalfPlane`. -/
theorem upperHalfPlane_def : upperHalfPlane = {p : ℝ × ℝ | 0 < p.1} :=
  rfl

/-- Membership in `upperHalfPlane` is equivalent to strict positivity $p.1 > 0$ of the time
coordinate. -/
@[simp, grind =]
theorem mem_upperHalfPlane_iff {p : ℝ × ℝ} : p ∈ upperHalfPlane ↔ 0 < p.1 :=
  Iff.rfl

/-- Closed forward spacetime half-plane
$\overline{\mathbb{R}_+^2} = \{(t, x) \in \mathbb{R}^2 \mid t \ge 0\}$. -/
def closedUpperHalfPlane : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1}

/-- Definitional equality for `closedUpperHalfPlane`. -/
theorem closedUpperHalfPlane_def : closedUpperHalfPlane = {p : ℝ × ℝ | 0 ≤ p.1} :=
  rfl

/-- Membership in `closedUpperHalfPlane` is equivalent to nonnegativity $p.1 \ge 0$ of the time
coordinate. -/
@[simp, grind =]
theorem mem_closedUpperHalfPlane_iff {p : ℝ × ℝ} : p ∈ closedUpperHalfPlane ↔ 0 ≤ p.1 :=
  Iff.rfl

/-- The forward spacetime half-plane $\mathbb{R}_+^2$ is open in $\mathbb{R}^2$. -/
theorem isOpen_upperHalfPlane : IsOpen upperHalfPlane :=
  isOpen_lt continuous_const continuous_fst

/-- The closed forward spacetime half-plane $\overline{\mathbb{R}_+^2}$ is closed in
$\mathbb{R}^2$. -/
theorem isClosed_closedUpperHalfPlane : IsClosed closedUpperHalfPlane :=
  isClosed_le continuous_const continuous_fst

/-- Inclusion $\mathbb{R}_+^2 \subseteq \overline{\mathbb{R}_+^2}$ of the open forward half-plane
into the closed forward half-plane. -/
theorem upperHalfPlane_subset_closedUpperHalfPlane : upperHalfPlane ⊆ closedUpperHalfPlane :=
  fun _ hp ↦ (mem_upperHalfPlane_iff.mp hp).le

/-- The topological closure of $\mathbb{R}_+^2$ in $\mathbb{R}^2$ is
$\overline{\mathbb{R}_+^2}$. -/
theorem closure_upperHalfPlane : closure upperHalfPlane = closedUpperHalfPlane := by
  have h₁ : upperHalfPlane = Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := by
    ext ⟨t, x⟩; simp
  have h₂ : closedUpperHalfPlane = Ici (0 : ℝ) ×ˢ (univ : Set ℝ) := by
    ext ⟨t, x⟩; simp
  rw [h₁, h₂, closure_prod_eq, closure_Ioi, closure_univ]

/-- The closed forward spacetime half-plane $\overline{\mathbb{R}_+^2}$ has unique derivatives over
$\mathbb{R}$ at every point, including along the initial boundary $\{0\} \times \mathbb{R}$. -/
theorem uniqueDiffOn_closedUpperHalfPlane : UniqueDiffOn ℝ closedUpperHalfPlane := by
  have h₂ : closedUpperHalfPlane = Ici (0 : ℝ) ×ˢ (univ : Set ℝ) := by
    ext ⟨t, x⟩; simp
  rw [h₂]
  exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ

/-- Every $C^n$ function on $\mathbb{R}_+^2$ restricts at any positive time $t > 0$ to a globally
$C^n$ spatial slice $y \mapsto w(t, y)$ on $\mathbb{R}$. -/
theorem contDiff_snd_slice_upperHalfPlane {w : ℝ × ℝ → ℝ} {n : ℕ∞ω}
    (hw : ContDiffOn ℝ n w upperHalfPlane) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ n (fun y ↦ w (t, y)) :=
  hw.comp_contDiff (contDiff_const.prodMk contDiff_id) fun _ ↦ mem_upperHalfPlane_iff.mpr ht

/-- Every $C^n$ function on $\overline{\mathbb{R}_+^2}$ restricts at any time $t \ge 0$ to a
globally $C^n$ spatial slice $y \mapsto w(t, y)$ on $\mathbb{R}$. -/
theorem contDiff_snd_slice_closedUpperHalfPlane {w : ℝ × ℝ → ℝ} {n : ℕ∞ω}
    (hw : ContDiffOn ℝ n w closedUpperHalfPlane) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ n (fun y ↦ w (t, y)) :=
  hw.comp_contDiff (contDiff_const.prodMk contDiff_id) fun _ ↦ mem_closedUpperHalfPlane_iff.mpr ht

/-- If $f : E \to \mathbb{R}$ is $C^n$ on $s \subseteq E$ and strictly positive on $s$, then
$x \mapsto f(x)^p$ is $C^n$ on $s$ for every real exponent $p \in \mathbb{R}$. -/
theorem contDiffOn_rpow_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {f : E → ℝ} {n : ℕ∞ω} (hf : ContDiffOn ℝ n f s) (hpos : ∀ x ∈ s, 0 < f x) (p : ℝ) :
    ContDiffOn ℝ n (fun x ↦ f x ^ p) s :=
  hf.rpow_const_of_ne fun x hx ↦ (hpos x hx).ne'

/-- On any compact positive interval $[c, C] \subset (0, \infty)$ ($c > 0$), $|v^p|$ is bounded
above by $\max(c^p, C^p)$ for every real exponent $p \in \mathbb{R}$. -/
theorem rpow_le_max_of_mem_Icc {c C : ℝ} (hc : 0 < c) {v : ℝ} (hv : v ∈ Icc c C) (p : ℝ) :
    |v ^ p| ≤ max (c ^ p) (C ^ p) := by
  have hv_pos : 0 < v := lt_of_lt_of_le hc hv.1
  rw [abs_of_pos (Real.rpow_pos_of_pos hv_pos p)]
  rcases le_or_gt 0 p with hp | hp
  · exact (Real.rpow_le_rpow hv_pos.le hv.2 hp).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos hc hv.1 hp.le).trans (le_max_left _ _)

end HalfPlaneAndRpow

section PolytropicConstitutiveLaws

/-- Polytropic barotropic pressure law $p_\gamma(v) = v^{-\gamma}$ as a function of specific
volume $v$. -/
noncomputable def polytropicPressure (γ v : ℝ) : ℝ :=
  v ^ (-γ)

/-- Pointwise evaluation $p_\gamma(v) = v^{-\gamma}$ of `polytropicPressure`. -/
@[simp, grind =]
theorem polytropicPressure_apply (γ v : ℝ) : polytropicPressure γ v = v ^ (-γ) :=
  rfl

/-- Strict positivity $p_\gamma(v) > 0$ of polytropic pressure at positive specific volume
$v > 0$. -/
theorem polytropicPressure_pos (γ : ℝ) {v : ℝ} (hv : 0 < v) : 0 < polytropicPressure γ v :=
  Real.rpow_pos_of_pos hv (-γ)

/-- Smoothness $p_\gamma \in C^n((0, \infty))$ of polytropic pressure on $(0, \infty)$ for every
regularity order $n \in \mathbb{N} \cup \{\infty, \omega\}$. -/
theorem contDiffOn_polytropicPressure (γ : ℝ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (polytropicPressure γ) (Ioi 0) :=
  contDiffOn_rpow_of_pos contDiffOn_id (fun _ hv ↦ hv) (-γ)

/-- Exact derivative $p_\gamma'(v) = -\gamma v^{-\gamma - 1}$ of polytropic pressure at $v > 0$. -/
theorem hasDerivAt_polytropicPressure (γ : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (polytropicPressure γ) (-γ * v ^ (-γ - 1)) v :=
  Real.hasDerivAt_rpow_const (Or.inl hv.ne')

/-- Pointwise `deriv` formula $p_\gamma'(v) = -\gamma v^{-\gamma - 1}$ at $v > 0$. -/
theorem deriv_polytropicPressure (γ : ℝ) {v : ℝ} (hv : 0 < v) :
    deriv (polytropicPressure γ) v = -γ * v ^ (-γ - 1) :=
  (hasDerivAt_polytropicPressure γ hv).deriv

/-- Exact second derivative $p_\gamma''(v) = \gamma(\gamma + 1) v^{-\gamma - 2}$ of polytropic
pressure at $v > 0$. -/
theorem hasDerivAt_deriv_polytropicPressure (γ : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (deriv (polytropicPressure γ)) (γ * (γ + 1) * v ^ (-γ - 2)) v := by
  have heq : deriv (polytropicPressure γ) =ᶠ[𝓝 v] fun y ↦ -γ * y ^ (-γ - 1) :=
    eventually_of_mem (Ioi_mem_nhds hv) fun y hy ↦ deriv_polytropicPressure γ hy
  have hd : HasDerivAt (fun y ↦ -γ * y ^ (-γ - 1)) (-γ * ((-γ - 1) * v ^ (-γ - 1 - 1))) v :=
    (Real.hasDerivAt_rpow_const (p := -γ - 1) (Or.inl hv.ne')).const_mul (-γ)
  have hval : -γ * ((-γ - 1) * v ^ (-γ - 1 - 1)) = γ * (γ + 1) * v ^ (-γ - 2) := by
    rw [show -γ - 1 - 1 = -γ - 2 by ring]
    ring
  rw [hval] at hd
  exact hd.congr_of_eventuallyEq heq

/-- Pointwise iterated `deriv` formula $p_\gamma''(v) = \gamma(\gamma + 1) v^{-\gamma - 2}$ at
$v > 0$. -/
theorem deriv_deriv_polytropicPressure (γ : ℝ) {v : ℝ} (hv : 0 < v) :
    deriv (deriv (polytropicPressure γ)) v = γ * (γ + 1) * v ^ (-γ - 2) :=
  (hasDerivAt_deriv_polytropicPressure γ hv).deriv

/-- For $\gamma > 0$, polytropic pressure $p_\gamma(v) = v^{-\gamma}$ is strictly decreasing on
$(0, \infty)$. -/
theorem strictAntiOn_polytropicPressure {γ : ℝ} (hγ : 0 < γ) :
    StrictAntiOn (polytropicPressure γ) (Ioi 0) :=
  Real.strictAntiOn_rpow_Ioi_of_exponent_neg (neg_lt_zero.mpr hγ)

/-- For $\gamma > 0$, polytropic pressure $p_\gamma(v) = v^{-\gamma}$ is strictly convex on
$(0, \infty)$. -/
theorem strictConvexOn_polytropicPressure {γ : ℝ} (hγ : 0 < γ) :
    StrictConvexOn ℝ (Ioi 0) (polytropicPressure γ) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi 0)
    (fun v hv ↦ (hasDerivAt_polytropicPressure γ hv).continuousAt.continuousWithinAt) fun v hv ↦ ?_
  change 0 < deriv (deriv (polytropicPressure γ)) v
  rw [deriv_deriv_polytropicPressure γ hv]
  exact mul_pos (mul_pos hγ (by linarith)) (Real.rpow_pos_of_pos hv _)

private lemma polytropicPressure_sub_le_of_lt {γ a x y : ℝ} (hγ : 0 < γ) (ha : 0 < a)
    (hx : a ≤ x) (hxy : x < y) :
    |polytropicPressure γ x - polytropicPressure γ y| ≤ γ * a ^ (-γ - 1) * |x - y| := by
  have hx_pos : 0 < x := lt_of_lt_of_le ha hx
  have hcont : ContinuousOn (polytropicPressure γ) (Icc x y) := fun z hz ↦
    (hasDerivAt_polytropicPressure γ (lt_of_lt_of_le hx_pos hz.1)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (polytropicPressure γ)
    (fun z ↦ -γ * z ^ (-γ - 1)) hxy hcont
    fun z hz ↦ hasDerivAt_polytropicPressure γ (hx_pos.trans hz.1)
  have hsub_pos : 0 < y - x := sub_pos.mpr hxy
  have hdiff : polytropicPressure γ x - polytropicPressure γ y = γ * c ^ (-γ - 1) * (y - x) := by
    rw [eq_div_iff hsub_pos.ne'] at hslope
    linarith
  have hc_le : c ^ (-γ - 1) ≤ a ^ (-γ - 1) :=
    Real.rpow_le_rpow_of_nonpos ha (hx.trans hc.1.le) (by linarith)
  have hdiff_nn : 0 ≤ polytropicPressure γ x - polytropicPressure γ y := by
    rw [hdiff]
    exact mul_nonneg (mul_nonneg hγ.le (Real.rpow_pos_of_pos (hx_pos.trans hc.1) _).le) hsub_pos.le
  rw [abs_of_nonneg hdiff_nn, hdiff, abs_sub_comm, abs_of_pos hsub_pos]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le hγ.le) hsub_pos.le

/-- Global Lipschitz bound away from vacuum: for $\gamma > 0$ and $v, w \ge a > 0$,
$|p_\gamma(v) - p_\gamma(w)| \le \gamma a^{-\gamma - 1} |v - w|$. -/
theorem abs_polytropicPressure_sub_le_of_ge {γ a v w : ℝ} (hγ : 0 < γ) (ha : 0 < a) (hv : a ≤ v)
    (hw : a ≤ w) :
    |polytropicPressure γ v - polytropicPressure γ w| ≤ γ * a ^ (-γ - 1) * |v - w| := by
  rcases lt_trichotomy v w with hvw | rfl | hwv
  · exact polytropicPressure_sub_le_of_lt hγ ha hv hvw
  · simp
  · rw [abs_sub_comm, abs_sub_comm v w]
    exact polytropicPressure_sub_le_of_lt hγ ha hw hwv

/-- Left Rankine–Hugoniot secant-slope inequality: for $\gamma > 0$ and $0 < v_+ < v < v_-$,
$(p_\gamma(v) - p_\gamma(v_-)) / (v_- - v) < (p_\gamma(v_+) - p_\gamma(v_-)) / (v_- - v_+)$. -/
theorem polytropicPressure_secant_slope_lt_left {γ v_minus v_plus v : ℝ} (hγ : 0 < γ)
    (hvp : 0 < v_plus) (hv : v ∈ Ioo v_plus v_minus) :
    (polytropicPressure γ v - polytropicPressure γ v_minus) / (v_minus - v) <
      (polytropicPressure γ v_plus - polytropicPressure γ v_minus) / (v_minus - v_plus) := by
  have hv_pos : 0 < v := hvp.trans hv.1
  have hvm_pos : 0 < v_minus := hv_pos.trans hv.2
  have hsec := (strictConvexOn_polytropicPressure hγ).secant_strict_mono
    hvm_pos hvp hv_pos (hv.1.trans hv.2).ne hv.2.ne hv.1
  have h₁ : (polytropicPressure γ v_plus - polytropicPressure γ v_minus) / (v_minus - v_plus) =
      -((polytropicPressure γ v_plus - polytropicPressure γ v_minus) / (v_plus - v_minus)) := by
    rw [← div_neg, neg_sub]
  have h₂ : (polytropicPressure γ v - polytropicPressure γ v_minus) / (v_minus - v) =
      -((polytropicPressure γ v - polytropicPressure γ v_minus) / (v - v_minus)) := by
    rw [← div_neg, neg_sub]
  rw [h₁, h₂]
  exact neg_lt_neg hsec

/-- Non-strict left Rankine–Hugoniot secant-slope inequality on $[v_+, v_-)$: for $\gamma > 0$ and
$0 < v_+ \le v < v_-$,
$(p_\gamma(v) - p_\gamma(v_-)) / (v_- - v) \le (p_\gamma(v_+) - p_\gamma(v_-)) / (v_- - v_+)$. -/
theorem polytropicPressure_secant_slope_le_left {γ v_minus v_plus v : ℝ} (hγ : 0 < γ)
    (hvp : 0 < v_plus) (hv : v ∈ Ico v_plus v_minus) :
    (polytropicPressure γ v - polytropicPressure γ v_minus) / (v_minus - v) ≤
      (polytropicPressure γ v_plus - polytropicPressure γ v_minus) / (v_minus - v_plus) := by
  rcases eq_or_lt_of_le hv.1 with rfl | hlt
  · exact le_rfl
  · exact (polytropicPressure_secant_slope_lt_left hγ hvp ⟨hlt, hv.2⟩).le

/-- Right Rankine–Hugoniot secant-slope inequality: for $\gamma > 0$ and $0 < v_+ < v < v_-$,
$(p_\gamma(v_+) - p_\gamma(v_-)) / (v_- - v_+) < (p_\gamma(v_+) - p_\gamma(v)) / (v - v_+)$. -/
theorem polytropicPressure_secant_slope_lt_right {γ v_minus v_plus v : ℝ} (hγ : 0 < γ)
    (hvp : 0 < v_plus) (hv : v ∈ Ioo v_plus v_minus) :
    (polytropicPressure γ v_plus - polytropicPressure γ v_minus) / (v_minus - v_plus) <
      (polytropicPressure γ v_plus - polytropicPressure γ v) / (v - v_plus) := by
  have hv_pos : 0 < v := hvp.trans hv.1
  have hvm_pos : 0 < v_minus := hv_pos.trans hv.2
  have hsec := (strictConvexOn_polytropicPressure hγ).secant_strict_mono
    hvp hv_pos hvm_pos hv.1.ne' (hv.1.trans hv.2).ne' hv.2
  have h₁ : (polytropicPressure γ v_plus - polytropicPressure γ v_minus) / (v_minus - v_plus) =
      -((polytropicPressure γ v_minus - polytropicPressure γ v_plus) / (v_minus - v_plus)) := by
    rw [← neg_div, neg_sub]
  have h₂ : (polytropicPressure γ v_plus - polytropicPressure γ v) / (v - v_plus) =
      -((polytropicPressure γ v - polytropicPressure γ v_plus) / (v - v_plus)) := by
    rw [← neg_div, neg_sub]
  rw [h₁, h₂]
  exact neg_lt_neg hsec

/-- Non-strict right Rankine–Hugoniot secant-slope inequality on $(v_+, v_-]$: for $\gamma > 0$ and
$0 < v_+ < v \le v_-$,
$(p_\gamma(v_+) - p_\gamma(v_-)) / (v_- - v_+) \le (p_\gamma(v_+) - p_\gamma(v)) / (v - v_+)$. -/
theorem polytropicPressure_secant_slope_le_right {γ v_minus v_plus v : ℝ} (hγ : 0 < γ)
    (hvp : 0 < v_plus) (hv : v ∈ Ioc v_plus v_minus) :
    (polytropicPressure γ v_plus - polytropicPressure γ v_minus) / (v_minus - v_plus) ≤
      (polytropicPressure γ v_plus - polytropicPressure γ v) / (v - v_plus) := by
  rcases eq_or_lt_of_le hv.2 with rfl | hlt
  · exact le_rfl
  · exact (polytropicPressure_secant_slope_lt_right hγ hvp ⟨hv.1, hlt⟩).le

/-- Centering identity rewriting the Rankine–Hugoniot secant defect around the left/downstream end
state $v_+$ whenever $v_+ \ne v_-$. -/
theorem polytropicPressure_secant_defect_eq_right (γ : ℝ) {v_minus v_plus : ℝ}
    (hne : v_plus ≠ v_minus) (v : ℝ) :
    ((polytropicPressure γ v_plus - polytropicPressure γ v_minus) / (v_minus - v_plus)) *
        (v - v_minus) +
      polytropicPressure γ v - polytropicPressure γ v_minus =
    ((polytropicPressure γ v_plus - polytropicPressure γ v_minus) / (v_minus - v_plus)) *
        (v - v_plus) +
      polytropicPressure γ v - polytropicPressure γ v_plus := by
  have hsub : v_minus - v_plus ≠ 0 := sub_ne_zero.mpr hne.symm
  have hsplit : v - v_minus = (v - v_plus) - (v_minus - v_plus) := by ring
  rw [hsplit, mul_sub, div_mul_cancel₀ _ hsub]
  ring

/-- Strict negativity of the Rankine–Hugoniot secant defect on $(v_+, v_-)$ for $\gamma > 0$ and
$0 < v_+ < v < v_-$. -/
theorem polytropicPressure_secant_defect_neg {γ v_minus v_plus v : ℝ} (hγ : 0 < γ)
    (hvp : 0 < v_plus) (hv : v ∈ Ioo v_plus v_minus) :
    ((polytropicPressure γ v_plus - polytropicPressure γ v_minus) / (v_minus - v_plus)) *
        (v - v_minus) +
      polytropicPressure γ v - polytropicPressure γ v_minus < 0 := by
  have hlt := polytropicPressure_secant_slope_lt_left hγ hvp hv
  rw [div_lt_iff₀ (sub_pos.mpr hv.2)] at hlt
  linarith

/-- Lower bound for the negated Rankine–Hugoniot secant-defect quotient on $[v_{\mathrm{mid}}, v_-)$
when $\gamma > 0$ and $0 < v_+ < v_{\mathrm{mid}} \le v < v_-$. -/
theorem polytropicPressure_secant_defect_div_le_left {γ v_minus v_plus v_mid v : ℝ} (hγ : 0 < γ)
    (hvp : 0 < v_plus) (hpm : v_plus < v_mid) (hv : v ∈ Ico v_mid v_minus) :
    -(((polytropicPressure γ v_plus - polytropicPressure γ v_minus) / (v_minus - v_plus)) *
          (v_mid - v_minus) +
        polytropicPressure γ v_mid - polytropicPressure γ v_minus) /
      (v_minus - v_mid) ≤
    -(((polytropicPressure γ v_plus - polytropicPressure γ v_minus) / (v_minus - v_plus)) *
          (v - v_minus) +
        polytropicPressure γ v - polytropicPressure γ v_minus) /
      (v_minus - v) := by
  have hmid_pos : 0 < v_mid := hvp.trans hpm
  have hmid_lt : v_mid < v_minus := lt_of_le_of_lt hv.1 hv.2
  have hsec := polytropicPressure_secant_slope_le_left hγ hmid_pos hv
  set s := (polytropicPressure γ v_plus - polytropicPressure γ v_minus) / (v_minus - v_plus)
  have h₁ : -(s * (v_mid - v_minus) + polytropicPressure γ v_mid - polytropicPressure γ v_minus) /
      (v_minus - v_mid) =
      s - (polytropicPressure γ v_mid - polytropicPressure γ v_minus) / (v_minus - v_mid) := by
    have hne : v_minus - v_mid ≠ 0 := (sub_pos.mpr hmid_lt).ne'
    rw [div_eq_iff hne, sub_mul, div_mul_cancel₀ _ hne]
    ring
  have h₂ : -(s * (v - v_minus) + polytropicPressure γ v - polytropicPressure γ v_minus) /
      (v_minus - v) =
      s - (polytropicPressure γ v - polytropicPressure γ v_minus) / (v_minus - v) := by
    have hne : v_minus - v ≠ 0 := (sub_pos.mpr hv.2).ne'
    rw [div_eq_iff hne, sub_mul, div_mul_cancel₀ _ hne]
    ring
  linarith

/-- Lower bound for the negated Rankine–Hugoniot secant-defect quotient on $(v_+, v_{\mathrm{mid}}]$
when $\gamma > 0$ and $0 < v_+ < v \le v_{\mathrm{mid}} < v_-$. -/
theorem polytropicPressure_secant_defect_div_le_right {γ v_minus v_plus v_mid v : ℝ} (hγ : 0 < γ)
    (hvp : 0 < v_plus) (hmm : v_mid < v_minus) (hv : v ∈ Ioc v_plus v_mid) :
    -(((polytropicPressure γ v_plus - polytropicPressure γ v_minus) / (v_minus - v_plus)) *
          (v_mid - v_minus) +
        polytropicPressure γ v_mid - polytropicPressure γ v_minus) /
      (v_mid - v_plus) ≤
    -(((polytropicPressure γ v_plus - polytropicPressure γ v_minus) / (v_minus - v_plus)) *
          (v - v_minus) +
        polytropicPressure γ v - polytropicPressure γ v_minus) /
      (v - v_plus) := by
  have hpm : v_plus < v_mid := lt_of_lt_of_le hv.1 hv.2
  have hpv : v_plus < v_minus := hpm.trans hmm
  have hsec := polytropicPressure_secant_slope_le_right hγ hvp hv
  rw [polytropicPressure_secant_defect_eq_right γ hpv.ne v_mid,
    polytropicPressure_secant_defect_eq_right γ hpv.ne v]
  set s := (polytropicPressure γ v_plus - polytropicPressure γ v_minus) / (v_minus - v_plus)
  have h₁ : -(s * (v_mid - v_plus) + polytropicPressure γ v_mid - polytropicPressure γ v_plus) /
      (v_mid - v_plus) =
      (polytropicPressure γ v_plus - polytropicPressure γ v_mid) / (v_mid - v_plus) - s := by
    have hne : v_mid - v_plus ≠ 0 := (sub_pos.mpr hpm).ne'
    rw [div_eq_iff hne, sub_mul, div_mul_cancel₀ _ hne]
    ring
  have h₂ : -(s * (v - v_plus) + polytropicPressure γ v - polytropicPressure γ v_plus) /
      (v - v_plus) =
      (polytropicPressure γ v_plus - polytropicPressure γ v) / (v - v_plus) - s := by
    have hne : v - v_plus ≠ 0 := (sub_pos.mpr hv.1).ne'
    rw [div_eq_iff hne, sub_mul, div_mul_cancel₀ _ hne]
    ring
  linarith

/-- Lax shock sound-speed lower bound at the right end state: for $\gamma > 0$ and
$0 < v_+ < v_-$, $\gamma v_-^{-\gamma - 1} < (p_\gamma(v_+) - p_\gamma(v_-)) / (v_- - v_+)$. -/
theorem polytropicPressure_deriv_lt_secant_slope {γ v_minus v_plus : ℝ} (hγ : 0 < γ)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) :
    γ * v_minus ^ (-γ - 1) <
      (polytropicPressure γ v_plus - polytropicPressure γ v_minus) / (v_minus - v_plus) := by
  have hvm_pos : 0 < v_minus := hvp.trans hvm
  have hsl := (strictConvexOn_polytropicPressure hγ).slope_lt_of_hasDerivAt
    hvp hvm_pos hvm (hasDerivAt_polytropicPressure γ hvm_pos)
  rw [slope_def_field] at hsl
  have heq : (polytropicPressure γ v_plus - polytropicPressure γ v_minus) / (v_minus - v_plus) =
      -((polytropicPressure γ v_minus - polytropicPressure γ v_plus) / (v_minus - v_plus)) := by
    rw [← neg_div, neg_sub]
  rw [heq]
  linarith

/-- Lax shock sound-speed upper bound at the left/downstream end state: for $\gamma > 0$ and
$0 < v_+ < v_-$, $(p_\gamma(v_+) - p_\gamma(v_-)) / (v_- - v_+) < \gamma v_+^{-\gamma - 1}$. -/
theorem polytropicPressure_secant_slope_lt_deriv {γ v_minus v_plus : ℝ} (hγ : 0 < γ)
    (hvp : 0 < v_plus) (hvm : v_plus < v_minus) :
    (polytropicPressure γ v_plus - polytropicPressure γ v_minus) / (v_minus - v_plus) <
      γ * v_plus ^ (-γ - 1) := by
  have hvm_pos : 0 < v_minus := hvp.trans hvm
  have hsl := (strictConvexOn_polytropicPressure hγ).lt_slope_of_hasDerivAt
    hvp hvm_pos hvm (hasDerivAt_polytropicPressure γ hvp)
  rw [slope_def_field] at hsl
  have heq : (polytropicPressure γ v_plus - polytropicPressure γ v_minus) / (v_minus - v_plus) =
      -((polytropicPressure γ v_minus - polytropicPressure γ v_plus) / (v_minus - v_plus)) := by
    rw [← neg_div, neg_sub]
  rw [heq]
  linarith

/-- Degenerate power-law viscosity coefficient $b_{\gamma,\alpha}(v) = \gamma v^{-\alpha}$. -/
noncomputable def polytropicViscosity (γ α v : ℝ) : ℝ :=
  γ * v ^ (-α)

/-- Pointwise evaluation $b_{\gamma,\alpha}(v) = \gamma v^{-\alpha}$ of
`polytropicViscosity`. -/
@[simp, grind =]
theorem polytropicViscosity_apply (γ α v : ℝ) : polytropicViscosity γ α v = γ * v ^ (-α) :=
  rfl

/-- Strict positivity $b_{\gamma,\alpha}(v) > 0$ for $\gamma > 0$ and $v > 0$. -/
theorem polytropicViscosity_pos {γ α v : ℝ} (hγ : 0 < γ) (hv : 0 < v) :
    0 < polytropicViscosity γ α v :=
  mul_pos hγ (Real.rpow_pos_of_pos hv (-α))

/-- Quotient identity $b_{\gamma,\alpha}(v) / v = \gamma v^{-\alpha - 1}$ in Lagrangian mass
coordinates at $v > 0$. -/
theorem polytropicViscosity_div_self (γ α : ℝ) {v : ℝ} (hv : 0 < v) :
    polytropicViscosity γ α v / v = γ * v ^ (-α - 1) := by
  rw [polytropicViscosity_apply, mul_div_assoc, ← Real.rpow_sub_one hv.ne']

/-- Specific polytropic internal energy $e_\gamma(v) = v^{1 - \gamma} / (\gamma - 1)$. -/
noncomputable def polytropicInternalEnergy (γ v : ℝ) : ℝ :=
  v ^ (1 - γ) / (γ - 1)

/-- Pointwise evaluation $e_\gamma(v) = v^{1 - \gamma} / (\gamma - 1)$ of
`polytropicInternalEnergy`. -/
@[simp, grind =]
theorem polytropicInternalEnergy_apply (γ v : ℝ) :
    polytropicInternalEnergy γ v = v ^ (1 - γ) / (γ - 1) :=
  rfl

/-- Thermodynamic relation $e_\gamma'(v) = -p_\gamma(v)$ for $\gamma \ne 1$ and $v > 0$. -/
theorem hasDerivAt_polytropicInternalEnergy {γ v : ℝ} (hγ : γ ≠ 1) (hv : 0 < v) :
    HasDerivAt (polytropicInternalEnergy γ) (-polytropicPressure γ v) v := by
  have hne : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hd : HasDerivAt (polytropicInternalEnergy γ) ((1 - γ) * v ^ (1 - γ - 1) / (γ - 1)) v :=
    (Real.hasDerivAt_rpow_const (p := 1 - γ) (Or.inl hv.ne')).div_const (γ - 1)
  have hval : (1 - γ) * v ^ (1 - γ - 1) / (γ - 1) = -polytropicPressure γ v := by
    rw [polytropicPressure_apply, show 1 - γ - 1 = -γ by ring,
      show (1 - γ) * v ^ (-γ) = -(v ^ (-γ)) * (γ - 1) by ring, mul_div_cancel_right₀ _ hne]
  rwa [hval] at hd

/-- Pointwise `deriv` formula $e_\gamma'(v) = -p_\gamma(v)$ for $\gamma \ne 1$ and $v > 0$. -/
theorem deriv_polytropicInternalEnergy {γ v : ℝ} (hγ : γ ≠ 1) (hv : 0 < v) :
    deriv (polytropicInternalEnergy γ) v = -polytropicPressure γ v :=
  (hasDerivAt_polytropicInternalEnergy hγ hv).deriv

/-- For $\gamma > 1$, the specific internal energy $e_\gamma(v) = v^{1 - \gamma} / (\gamma - 1)$
is strictly convex on $(0, \infty)$. -/
theorem strictConvexOn_polytropicInternalEnergy {γ : ℝ} (hγ : 1 < γ) :
    StrictConvexOn ℝ (Ioi 0) (polytropicInternalEnergy γ) := by
  refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hsc := (strictConvexOn_polytropicPressure (sub_pos.mpr hγ)).2 hx hy hxy ha hb hab
  simp only [polytropicInternalEnergy_apply, polytropicPressure_apply, smul_eq_mul, neg_sub]
    at hsc ⊢
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_lt_div_of_pos_right hsc (sub_pos.mpr hγ)

end PolytropicConstitutiveLaws

section BregmanRelativePotentials

/-- Bregman relative internal-energy potential
$Q_\gamma(v \mid w) = \frac{v^{1 - \gamma}}{\gamma - 1} - \frac{w^{1 - \gamma}}{\gamma - 1}
+ w^{-\gamma}(v - w)$. -/
noncomputable def relativePotential (γ v w : ℝ) : ℝ :=
  v ^ (1 - γ) / (γ - 1) - w ^ (1 - γ) / (γ - 1) + w ^ (-γ) * (v - w)

/-- Pointwise evaluation of the Bregman relative internal-energy potential `relativePotential`. -/
@[simp, grind =]
theorem relativePotential_apply (γ v w : ℝ) :
    relativePotential γ v w =
      v ^ (1 - γ) / (γ - 1) - w ^ (1 - γ) / (γ - 1) + w ^ (-γ) * (v - w) :=
  rfl

/-- Diagonal vanishing $Q_\gamma(v \mid v) = 0$ of the Bregman relative potential. -/
@[grind =]
theorem relativePotential_self (γ v : ℝ) : relativePotential γ v v = 0 := by
  simp

/-- Expression of the Bregman relative potential in terms of `polytropicInternalEnergy` and
`polytropicPressure`:
$Q_\gamma(v \mid w) = e_\gamma(v) - e_\gamma(w) + p_\gamma(w)(v - w)$. -/
theorem relativePotential_eq_polytropicInternalEnergy (γ v w : ℝ) :
    relativePotential γ v w =
      polytropicInternalEnergy γ v - polytropicInternalEnergy γ w +
        polytropicPressure γ w * (v - w) :=
  rfl

/-- Bregman relative pressure
$p_\gamma(v \mid w) = p_\gamma(v) - p_\gamma(w) + \gamma w^{-\gamma - 1}(v - w)$. -/
noncomputable def relativePressure (γ v w : ℝ) : ℝ :=
  polytropicPressure γ v - polytropicPressure γ w + γ * w ^ (-γ - 1) * (v - w)

/-- Pointwise evaluation of the Bregman relative pressure `relativePressure`. -/
@[simp, grind =]
theorem relativePressure_apply (γ v w : ℝ) :
    relativePressure γ v w =
      polytropicPressure γ v - polytropicPressure γ w + γ * w ^ (-γ - 1) * (v - w) :=
  rfl

/-- Diagonal vanishing $p_\gamma(v \mid v) = 0$ of the Bregman relative pressure. -/
@[grind =]
theorem relativePressure_self (γ v : ℝ) : relativePressure γ v v = 0 := by
  simp

/-- Polytropic exponent-shift identity $p_\gamma(v \mid w) = \gamma Q_{\gamma + 1}(v \mid w)$ for
$\gamma \ne 0$. -/
theorem relativePressure_eq_mul_relativePotential_add_one {γ : ℝ} (hγ : γ ≠ 0) (v w : ℝ) :
    relativePressure γ v w = γ * relativePotential (γ + 1) v w := by
  rw [relativePressure_apply, relativePotential_apply, polytropicPressure_apply,
    polytropicPressure_apply, show 1 - (γ + 1) = -γ by ring, show γ + 1 - 1 = γ by ring,
    show -(γ + 1) = -γ - 1 by ring]
  field_simp [hγ]

/-- Bresch–Desjardins relative mechanical entropy density
$\eta_\gamma((v, h) \mid (v_{\mathrm{ref}}, h_{\mathrm{ref}})) =
\frac{1}{2}(h - h_{\mathrm{ref}})^2 + Q_\gamma(v \mid v_{\mathrm{ref}})$. -/
noncomputable def relativeMechanicalEntropy (γ v h v_ref h_ref : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (h - h_ref) ^ 2 + relativePotential γ v v_ref

/-- Pointwise evaluation of the Bresch–Desjardins relative mechanical entropy
`relativeMechanicalEntropy`. -/
@[simp, grind =]
theorem relativeMechanicalEntropy_apply (γ v h v_ref h_ref : ℝ) :
    relativeMechanicalEntropy γ v h v_ref h_ref =
      (1 / 2 : ℝ) * (h - h_ref) ^ 2 + relativePotential γ v v_ref :=
  rfl

/-- Diagonal vanishing $\eta_\gamma((v, h) \mid (v, h)) = 0$ of the relative mechanical entropy. -/
@[grind =]
theorem relativeMechanicalEntropy_self (γ v h : ℝ) : relativeMechanicalEntropy γ v h v h = 0 := by
  simp

/-- Relative mechanical entropy flux
$G_\gamma((v, h); (v_{\mathrm{ref}}, h_{\mathrm{ref}})) =
(p_\gamma(v) - p_\gamma(v_{\mathrm{ref}}))(h - h_{\mathrm{ref}})$. -/
noncomputable def relativeEntropyFlux (γ v h v_ref h_ref : ℝ) : ℝ :=
  (polytropicPressure γ v - polytropicPressure γ v_ref) * (h - h_ref)

/-- Pointwise evaluation of the relative mechanical entropy flux `relativeEntropyFlux`. -/
@[simp, grind =]
theorem relativeEntropyFlux_apply (γ v h v_ref h_ref : ℝ) :
    relativeEntropyFlux γ v h v_ref h_ref =
      (polytropicPressure γ v - polytropicPressure γ v_ref) * (h - h_ref) :=
  rfl

/-- Diagonal vanishing $G_\gamma((v, h); (v, h)) = 0$ of the relative entropy flux. -/
@[grind =]
theorem relativeEntropyFlux_self (γ v h : ℝ) : relativeEntropyFlux γ v h v h = 0 := by
  simp

/-- Derivative of $v \mapsto Q_\gamma(v \mid w)$ with respect to the state volume $v > 0$ when
$\gamma \ne 1$: $\partial_v Q_\gamma(v \mid w) = p_\gamma(w) - p_\gamma(v) = w^{-\gamma} -
v^{-\gamma}$. -/
theorem hasDerivAt_relativePotential_left {γ t : ℝ} (hγ : γ ≠ 1) (ht : 0 < t) (w : ℝ) :
    HasDerivAt (fun x ↦ relativePotential γ x w) (w ^ (-γ) - t ^ (-γ)) t := by
  have hd₁ := (hasDerivAt_polytropicInternalEnergy hγ ht).sub_const (w ^ (1 - γ) / (γ - 1))
  have hd₂ := ((hasDerivAt_id t).sub_const w).const_mul (w ^ (-γ))
  have hd : HasDerivAt (fun x ↦ relativePotential γ x w)
      (-polytropicPressure γ t + w ^ (-γ) * 1) t := hd₁.add hd₂
  rwa [polytropicPressure_apply, mul_one, neg_add_eq_sub] at hd

private lemma exists_relativePotential_eq_quadratic {γ v w : ℝ} (hγ : γ ≠ 1) (hv : 0 < v)
    (hw : 0 < w) (hne : v ≠ w) :
    ∃ c ∈ Ioo (min v w) (max v w),
      relativePotential γ v w = (1 / 2 : ℝ) * γ * c ^ (-γ - 1) * (v - w) ^ 2 := by
  let f : ℝ → ℝ := fun x ↦ relativePotential γ x w
  let g : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (x - w) ^ 2
  have hg_cont : Continuous g := by fun_prop
  have hgd : ∀ x : ℝ, HasDerivAt g (x - w) x := fun x ↦ by
    have hd := ((hasDerivAt_id' x).sub_const w).fun_mul ((hasDerivAt_id' x).sub_const w)
    simpa only [← sq] using (hd.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  rcases lt_or_gt_of_ne hne with hvw | hwv
  · rw [min_eq_left hvw.le, max_eq_right hvw.le]
    have hf_cont : ContinuousOn f (Icc v w) := fun x hx ↦
      (hasDerivAt_relativePotential_left hγ (lt_of_lt_of_le hv hx.1) w).continuousAt
        |>.continuousWithinAt
    obtain ⟨c₁, hc₁, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
      f (fun x ↦ w ^ (-γ) - x ^ (-γ)) hvw hf_cont
      (fun x hx ↦ hasDerivAt_relativePotential_left hγ (hv.trans hx.1) w)
      g (fun x ↦ x - w) hg_cont.continuousOn (fun x _ ↦ hgd x)
    have hc₁_pos : 0 < c₁ := hv.trans hc₁.1
    have hp_cont : ContinuousOn (polytropicPressure γ) (Icc c₁ w) := fun x hx ↦
      (hasDerivAt_polytropicPressure γ (lt_of_lt_of_le hc₁_pos hx.1)).continuousAt
        |>.continuousWithinAt
    obtain ⟨c₂, hc₂, hslope⟩ := exists_hasDerivAt_eq_slope
      (polytropicPressure γ) (fun x ↦ -γ * x ^ (-γ - 1)) hc₁.2 hp_cont
      (fun x hx ↦ hasDerivAt_polytropicPressure γ (hc₁_pos.trans hx.1))
    refine ⟨c₂, ⟨hc₁.1.trans hc₂.1, hc₂.2⟩, ?_⟩
    have hdiff : w ^ (-γ) - c₁ ^ (-γ) = γ * c₂ ^ (-γ - 1) * (c₁ - w) := by
      rw [polytropicPressure_apply, polytropicPressure_apply,
        eq_div_iff (sub_pos.mpr hc₁.2).ne'] at hslope
      linarith
    have hfw : f w = 0 := relativePotential_self γ w
    have hgw : g w = 0 := by simp [g]
    rw [hfw, hgw, hdiff] at hratio
    apply mul_right_cancel₀ (sub_ne_zero.mpr hc₁.2.ne)
    dsimp only [f, g] at hratio ⊢
    linarith
  · rw [min_eq_right hwv.le, max_eq_left hwv.le]
    have hf_cont : ContinuousOn f (Icc w v) := fun x hx ↦
      (hasDerivAt_relativePotential_left hγ (lt_of_lt_of_le hw hx.1) w).continuousAt
        |>.continuousWithinAt
    obtain ⟨c₁, hc₁, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
      f (fun x ↦ w ^ (-γ) - x ^ (-γ)) hwv hf_cont
      (fun x hx ↦ hasDerivAt_relativePotential_left hγ (hw.trans hx.1) w)
      g (fun x ↦ x - w) hg_cont.continuousOn (fun x _ ↦ hgd x)
    have hp_cont : ContinuousOn (polytropicPressure γ) (Icc w c₁) := fun x hx ↦
      (hasDerivAt_polytropicPressure γ (lt_of_lt_of_le hw hx.1)).continuousAt
        |>.continuousWithinAt
    obtain ⟨c₂, hc₂, hslope⟩ := exists_hasDerivAt_eq_slope
      (polytropicPressure γ) (fun x ↦ -γ * x ^ (-γ - 1)) hc₁.1 hp_cont
      (fun x hx ↦ hasDerivAt_polytropicPressure γ (hw.trans hx.1))
    refine ⟨c₂, ⟨hc₂.1, hc₂.2.trans hc₁.2⟩, ?_⟩
    have hdiff : w ^ (-γ) - c₁ ^ (-γ) = γ * c₂ ^ (-γ - 1) * (c₁ - w) := by
      rw [polytropicPressure_apply, polytropicPressure_apply,
        eq_div_iff (sub_pos.mpr hc₁.1).ne'] at hslope
      linarith
    have hfw : f w = 0 := relativePotential_self γ w
    have hgw : g w = 0 := by simp [g]
    rw [hfw, hgw, hdiff] at hratio
    apply mul_right_cancel₀ (sub_ne_zero.mpr hc₁.1.ne')
    dsimp only [f, g] at hratio ⊢
    linarith

/-- Strict positivity $Q_\gamma(v \mid w) > 0$ of the Bregman relative potential for $\gamma > 1$
and distinct positive specific volumes $v \ne w$. -/
theorem relativePotential_pos_of_ne {γ : ℝ} (hγ : 1 < γ) {v w : ℝ} (hv : 0 < v) (hw : 0 < w)
    (hne : v ≠ w) :
    0 < relativePotential γ v w := by
  obtain ⟨c, hc, heq⟩ := exists_relativePotential_eq_quadratic hγ.ne' hv hw hne
  have hc_pos : 0 < c := (lt_min hv hw).trans hc.1
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hsq_pos : 0 < (v - w) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  rw [heq]
  positivity

/-- Nonnegativity $Q_\gamma(v \mid w) \ge 0$ of the Bregman relative potential for $\gamma > 1$ and
$v, w > 0$. -/
theorem relativePotential_nonneg {γ : ℝ} (hγ : 1 < γ) {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    0 ≤ relativePotential γ v w := by
  rcases eq_or_ne v w with rfl | hne
  · simp
  · exact (relativePotential_pos_of_ne hγ hv hw hne).le

/-- Definite vanishing characterization: for $\gamma > 1$ and $v, w > 0$,
$Q_\gamma(v \mid w) = 0 \iff v = w$. -/
theorem relativePotential_eq_zero_iff {γ : ℝ} (hγ : 1 < γ) {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    relativePotential γ v w = 0 ↔ v = w :=
  ⟨fun h0 ↦ by_contra fun hne ↦ (relativePotential_pos_of_ne hγ hv hw hne).ne' h0,
    fun h ↦ h ▸ relativePotential_self γ v⟩

/-- Quadratic upper bound away from vacuum: for $\gamma > 1$ and $v, w \ge a > 0$,
$Q_\gamma(v \mid w) \le \frac{1}{2} \gamma a^{-\gamma - 1} (v - w)^2$. -/
theorem relativePotential_le_quadratic_of_ge {γ : ℝ} (hγ : 1 < γ) {a v w : ℝ} (ha : 0 < a)
    (hv : a ≤ v) (hw : a ≤ w) :
    relativePotential γ v w ≤ (1 / 2 : ℝ) * γ * a ^ (-γ - 1) * (v - w) ^ 2 := by
  rcases eq_or_ne v w with rfl | hne
  · simp
  · obtain ⟨c, hc, heq⟩ := exists_relativePotential_eq_quadratic hγ.ne'
      (lt_of_lt_of_le ha hv) (lt_of_lt_of_le ha hw) hne
    rw [heq]
    have hc_ge : a ≤ c := (le_min hv hw).trans hc.1.le
    have hpow : c ^ (-γ - 1) ≤ a ^ (-γ - 1) :=
      Real.rpow_le_rpow_of_nonpos ha hc_ge (by linarith)
    have hγ_nn : 0 ≤ (1 / 2 : ℝ) * γ := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hγ_nn) (sq_nonneg _)

/-- Quadratic coercivity on compact positive intervals $[a, M] \subset (0, \infty)$: for
$\gamma > 1$, $a > 0$, and $v, w \in [a, M]$,
$\frac{1}{2} \gamma M^{-\gamma - 1} (v - w)^2 \le Q_\gamma(v \mid w)$. -/
theorem quadratic_le_relativePotential_of_mem_Icc {γ : ℝ} (hγ : 1 < γ) {a M v w : ℝ} (ha : 0 < a)
    (hv : v ∈ Icc a M) (hw : w ∈ Icc a M) :
    (1 / 2 : ℝ) * γ * M ^ (-γ - 1) * (v - w) ^ 2 ≤ relativePotential γ v w := by
  rcases eq_or_ne v w with rfl | hne
  · simp
  · obtain ⟨c, hc, heq⟩ := exists_relativePotential_eq_quadratic hγ.ne'
      (lt_of_lt_of_le ha hv.1) (lt_of_lt_of_le ha hw.1) hne
    rw [heq]
    have hc_pos : 0 < c := (lt_of_lt_of_le ha (le_min hv.1 hw.1)).trans hc.1
    have hc_le : c ≤ M := hc.2.le.trans (max_le hv.2 hw.2)
    have hpow : M ^ (-γ - 1) ≤ c ^ (-γ - 1) :=
      Real.rpow_le_rpow_of_nonpos hc_pos hc_le (by linarith)
    have hγ_nn : 0 ≤ (1 / 2 : ℝ) * γ := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hγ_nn) (sq_nonneg _)

/-- Nonnegativity $p_\gamma(v \mid w) \ge 0$ of the Bregman relative pressure for $\gamma > 0$ and
$v, w > 0$. -/
theorem relativePressure_nonneg {γ : ℝ} (hγ : 0 < γ) {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    0 ≤ relativePressure γ v w := by
  rw [relativePressure_eq_mul_relativePotential_add_one hγ.ne']
  exact mul_nonneg hγ.le (relativePotential_nonneg (lt_add_of_pos_left 1 hγ) hv hw)

/-- Quadratic upper bound for the Bregman relative pressure away from vacuum: for $\gamma > 0$ and
$v, w \ge a > 0$,
$p_\gamma(v \mid w) \le \frac{1}{2} \gamma (\gamma + 1) a^{-\gamma - 2} (v - w)^2$. -/
theorem relativePressure_le_quadratic_of_ge {γ : ℝ} (hγ : 0 < γ) {a v w : ℝ} (ha : 0 < a)
    (hv : a ≤ v) (hw : a ≤ w) :
    relativePressure γ v w ≤
      (1 / 2 : ℝ) * γ * (γ + 1) * a ^ (-γ - 2) * (v - w) ^ 2 := by
  rw [relativePressure_eq_mul_relativePotential_add_one hγ.ne']
  have hle := relativePotential_le_quadratic_of_ge (lt_add_of_pos_left 1 hγ) ha hv hw
  have hexp : -(γ + 1) - 1 = -γ - 2 := by ring
  rw [hexp] at hle
  calc
    γ * relativePotential (γ + 1) v w ≤
        γ * ((1 / 2 : ℝ) * (γ + 1) * a ^ (-γ - 2) * (v - w) ^ 2) :=
      mul_le_mul_of_nonneg_left hle hγ.le
    _ = (1 / 2 : ℝ) * γ * (γ + 1) * a ^ (-γ - 2) * (v - w) ^ 2 := by ring

/-- Nonnegativity of the Bresch–Desjardins relative mechanical entropy for $\gamma > 1$ and
$v, w > 0$. -/
theorem relativeMechanicalEntropy_nonneg {γ : ℝ} (hγ : 1 < γ) {v w : ℝ} (hv : 0 < v) (hw : 0 < w)
    (h h_ref : ℝ) :
    0 ≤ relativeMechanicalEntropy γ v h w h_ref :=
  add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (relativePotential_nonneg hγ hv hw)

/-- Definite vanishing characterization for the Bresch–Desjardins relative mechanical entropy when
$\gamma > 1$ and $v, w > 0$:
$\eta_\gamma((v, h) \mid (w, h_{\mathrm{ref}})) = 0 \iff v = w \land h = h_{\mathrm{ref}}$. -/
theorem relativeMechanicalEntropy_eq_zero_iff {γ : ℝ} (hγ : 1 < γ) {v w : ℝ} (hv : 0 < v)
    (hw : 0 < w) {h h_ref : ℝ} :
    relativeMechanicalEntropy γ v h w h_ref = 0 ↔ v = w ∧ h = h_ref := by
  constructor
  · intro h0
    rw [relativeMechanicalEntropy_apply] at h0
    have hkin_nn : 0 ≤ (1 / 2 : ℝ) * (h - h_ref) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have hpot_nn : 0 ≤ relativePotential γ v w := relativePotential_nonneg hγ hv hw
    have hpot0 : relativePotential γ v w = 0 := by linarith
    have hkin0 : (h - h_ref) ^ 2 = 0 := by linarith
    exact ⟨(relativePotential_eq_zero_iff hγ hv hw).mp hpot0,
      sub_eq_zero.mp (sq_eq_zero_iff.mp hkin0)⟩
  · rintro ⟨rfl, rfl⟩
    exact relativeMechanicalEntropy_self γ v h

/-- Exact positive evaluation $Q_2(2 \mid 1) = 1 / 2$ in the physical regime $\gamma = 2 > 1$. -/
theorem relativePotential_two_two_one : relativePotential 2 2 1 = 1 / 2 := by
  rw [relativePotential_apply, show (1 : ℝ) - 2 = -1 by norm_num,
    show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_neg_one, Real.one_rpow]
  norm_num

/-- Exact negative evaluation $Q_{-1}(2 \mid 1) = -1 / 2$ outside the physical regime at
$\gamma = -1 < 1$. -/
theorem relativePotential_neg_one_two_one : relativePotential (-1) 2 1 = -1 / 2 := by
  rw [relativePotential_apply, show (1 : ℝ) - (-1) = 2 by norm_num,
    show (-1 : ℝ) - 1 = -2 by norm_num, neg_neg, Real.rpow_two, Real.one_rpow, Real.one_rpow]
  norm_num

/-- Active positive witness: at $\gamma = 2$, $v = 2$, $w = 1$, the Bregman relative potential is
strictly positive. -/
theorem exists_relativePotential_pos :
    ∃ γ v w : ℝ, 1 < γ ∧ 0 < v ∧ 0 < w ∧ 0 < relativePotential γ v w :=
  ⟨2, 2, 1, one_lt_two, zero_lt_two, zero_lt_one, by rw [relativePotential_two_two_one]; norm_num⟩

/-- Sign-separation witness outside the physical regime $\gamma > 1$: at $\gamma = -1$, $v = 2$,
$w = 1$, the relative potential is strictly negative. -/
theorem exists_relativePotential_neg :
    ∃ γ v w : ℝ, 0 < v ∧ 0 < w ∧ relativePotential γ v w < 0 :=
  ⟨-1, 2, 1, zero_lt_two, zero_lt_one, by rw [relativePotential_neg_one_two_one]; norm_num⟩

end BregmanRelativePotentials

end CompressibleNavierStokes
