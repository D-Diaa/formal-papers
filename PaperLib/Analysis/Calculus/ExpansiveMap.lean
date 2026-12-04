/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Quantitative Expansive Maps and Schwartz's Ball-Inclusion Theorem

This module develops quantitative $\lambda$-expansiveness for $C^1$ self-maps of real inner product
spaces and proves Schwartz's quantitative ball-inclusion theorem via the inverse function theorem
and a clopen connectedness argument on Euclidean balls. All results are proved under standard Lean
axioms.

A $C^1$ map $f : E \to E$ on $s \subseteq E$ is *$\lambda$-expansive*
(`PaperLib.Metric.IsExpansiveOn`) if every unit vector $v \in E$ satisfies $\|df|_p(v)\| > 2\lambda$
for all $p \in s$ and the unoriented angle between $df|_p(v)$ and $df|_q(v)$ is strictly less than
$\pi / 3$ for all $p, q \in s$. Along any open convex domain $s$ with $\lambda > 0$, projecting
$f - f(p)$ onto $df|_p((x - p) / \|x - p\|)$ yields the strict lower displacement bound
$\lambda \|x - p\| < \|f(x) - f(p)\|$ for $x \neq p$. In finite dimensions, combining openness of
$f$ on open balls (via the inverse function theorem) with compactness of closed balls and boundary
exclusion establishes $B(f(p), \lambda r) \subseteq f(B(p, r))$. We also establish a quantitative
linear-operator perturbation criterion (`PaperLib.Metric.isExpansiveOn_of_fderiv_approx`) and
positive, negative, and sharpness witnesses.

## Main definitions

- `PaperLib.Metric.IsExpansiveOn`: quantitative $\lambda$-expansiveness predicate for $C^1$ maps on
  real inner product spaces.

## Main results

- `PaperLib.Metric.isExpansiveOn_def`, `PaperLib.Metric.isExpansiveOn_iff`: definitional
  expansion and characterization of `PaperLib.Metric.IsExpansiveOn`.
- `PaperLib.Metric.IsExpansiveOn.contDiffOn`,
  `PaperLib.Metric.IsExpansiveOn.two_mul_lt_norm_fderiv`,
  `PaperLib.Metric.IsExpansiveOn.angle_fderiv_lt_pi_div_three`,
  `PaperLib.Metric.IsExpansiveOn.mono`, `PaperLib.Metric.IsExpansiveOn.mono_lam`,
  `PaperLib.Metric.IsExpansiveOn.two_mul_norm_lt_norm_fderiv`,
  `PaperLib.Metric.IsExpansiveOn.injective_fderiv`: projection, monotonicity, scaling, and
  derivative injectivity lemmas.
- `PaperLib.Metric.IsExpansiveOn.mul_norm_sub_lt_norm_sub`,
  `PaperLib.Metric.IsExpansiveOn.mul_norm_sub_le_norm_sub`,
  `PaperLib.Metric.IsExpansiveOn.injOn_of_convex`: directional lower displacement bounds and
  injectivity on open convex sets.
- `PaperLib.Metric.IsExpansiveOn.isOpen_image`,
  `PaperLib.Metric.IsExpansiveOn.ball_subset_image_ball`: openness of images of open sets and
  Schwartz's quantitative ball-inclusion theorem in finite dimensions.
- `PaperLib.Metric.isExpansiveOn_of_fderiv_approx`,
  `PaperLib.Metric.isExpansiveOn_of_norm_fderiv_sub_le`: linear-operator perturbation criteria for
  $\lambda$-expansiveness.
- `PaperLib.Metric.isExpansiveOn_smul_id`, `PaperLib.Metric.not_isExpansiveOn_const`,
  `PaperLib.Metric.hasStrictFDerivAt_single_arctan_fin_one`,
  `PaperLib.Metric.isInvertible_fderiv_single_arctan_fin_one`,
  `PaperLib.Metric.not_ball_subset_image_ball_single_arctan_fin_one`: positive, negative, and
  hypothesis sharpness witnesses.

## References

- L. M. Graves, *Some mapping theorems* (1950), Duke Math. J. 17,
  doi:10.1215/s0012-7094-50-01713-3.
- K. Deimling, *Nonlinear Functional Analysis* (1985), Springer,
  doi:10.1007/978-3-662-00547-7.
- E. Zeidler, *Nonlinear Functional Analysis and its Applications* (1990), Springer,
  doi:10.1007/978-1-4612-0981-2.

## Tags

expansive map, ball inclusion, inverse function theorem, Fréchet derivative, inner product space
-/

public section

noncomputable section

open Filter Set Topology
open scoped ContDiff RealInnerProductSpace

namespace PaperLib.Metric

/-! ### 1. Quantitative $\lambda$-Expansiveness -/

section Defs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A map `f : E → E` on a real inner product space is `lam`-expansive on `s ⊆ E` if `f` is `C¹`
on `s`, every unit vector `v` satisfies `2 * lam < ‖fderiv ℝ f p v‖` at all `p ∈ s`, and for all
`p, q ∈ s` and unit vectors `v`, the unoriented angle between `fderiv ℝ f p v` and
`fderiv ℝ f q v` is strictly less than `π / 3`. -/
@[expose]
def IsExpansiveOn (f : E → E) (lam : ℝ) (s : Set E) : Prop :=
  ContDiffOn ℝ 1 f s ∧
    (∀ p ∈ s, ∀ v : E, ‖v‖ = 1 → 2 * lam < ‖fderiv ℝ f p v‖) ∧
    (∀ p ∈ s, ∀ q ∈ s, ∀ v : E, ‖v‖ = 1 →
      InnerProductGeometry.angle (fderiv ℝ f p v) (fderiv ℝ f q v) < Real.pi / 3)

/-- Definitional expansion of `PaperLib.Metric.IsExpansiveOn`. -/
theorem isExpansiveOn_def (f : E → E) (lam : ℝ) (s : Set E) :
    IsExpansiveOn f lam s =
      (ContDiffOn ℝ 1 f s ∧
        (∀ p ∈ s, ∀ v : E, ‖v‖ = 1 → 2 * lam < ‖fderiv ℝ f p v‖) ∧
        (∀ p ∈ s, ∀ q ∈ s, ∀ v : E, ‖v‖ = 1 →
          InnerProductGeometry.angle (fderiv ℝ f p v) (fderiv ℝ f q v) < Real.pi / 3)) :=
  rfl

/-- Characterization of `PaperLib.Metric.IsExpansiveOn`. -/
@[grind =]
theorem isExpansiveOn_iff {f : E → E} {lam : ℝ} {s : Set E} :
    IsExpansiveOn f lam s ↔
      ContDiffOn ℝ 1 f s ∧
        (∀ p ∈ s, ∀ v : E, ‖v‖ = 1 → 2 * lam < ‖fderiv ℝ f p v‖) ∧
        (∀ p ∈ s, ∀ q ∈ s, ∀ v : E, ‖v‖ = 1 →
          InnerProductGeometry.angle (fderiv ℝ f p v) (fderiv ℝ f q v) < Real.pi / 3) :=
  Iff.rfl

/-- A `lam`-expansive map on `s` is `C¹` on `s`. -/
theorem IsExpansiveOn.contDiffOn {f : E → E} {lam : ℝ} {s : Set E}
    (h : IsExpansiveOn f lam s) : ContDiffOn ℝ 1 f s :=
  h.1

/-- On a `lam`-expansive domain `s`, every unit vector is stretched strictly beyond `2 * lam` by
`fderiv ℝ f p`. -/
theorem IsExpansiveOn.two_mul_lt_norm_fderiv {f : E → E} {lam : ℝ} {s : Set E}
    (h : IsExpansiveOn f lam s) {p : E} (hp : p ∈ s) {v : E} (hv : ‖v‖ = 1) :
    2 * lam < ‖fderiv ℝ f p v‖ :=
  h.2.1 p hp v hv

/-- On a `lam`-expansive domain `s`, images of any fixed unit vector under `fderiv ℝ f p` and
`fderiv ℝ f q` form an angle strictly less than `π / 3`. -/
theorem IsExpansiveOn.angle_fderiv_lt_pi_div_three {f : E → E} {lam : ℝ} {s : Set E}
    (h : IsExpansiveOn f lam s) {p q : E} (hp : p ∈ s) (hq : q ∈ s) {v : E} (hv : ‖v‖ = 1) :
    InnerProductGeometry.angle (fderiv ℝ f p v) (fderiv ℝ f q v) < Real.pi / 3 :=
  h.2.2 p hp q hq v hv

/-- Restricting `IsExpansiveOn` to a subset `t ⊆ s`. -/
theorem IsExpansiveOn.mono {f : E → E} {lam : ℝ} {s t : Set E}
    (h : IsExpansiveOn f lam s) (hts : t ⊆ s) : IsExpansiveOn f lam t :=
  ⟨h.contDiffOn.mono hts,
    fun _ hp _ hv ↦ h.two_mul_lt_norm_fderiv (hts hp) hv,
    fun _ hp _ hq _ hv ↦ h.angle_fderiv_lt_pi_div_three (hts hp) (hts hq) hv⟩

/-- Monotonicity of `IsExpansiveOn` in the expansion parameter `lam' ≤ lam`. -/
theorem IsExpansiveOn.mono_lam {f : E → E} {lam lam' : ℝ} {s : Set E}
    (h : IsExpansiveOn f lam s) (hlam : lam' ≤ lam) : IsExpansiveOn f lam' s :=
  ⟨h.contDiffOn,
    fun _ hp _ hv ↦ by linarith [h.two_mul_lt_norm_fderiv hp hv],
    h.2.2⟩

/-- Homogeneous form of the derivative lower bound for any nonzero vector `v ≠ 0`. -/
theorem IsExpansiveOn.two_mul_norm_lt_norm_fderiv {f : E → E} {lam : ℝ} {s : Set E}
    (h : IsExpansiveOn f lam s) {p : E} (hp : p ∈ s) {v : E} (hv : v ≠ 0) :
    2 * lam * ‖v‖ < ‖fderiv ℝ f p v‖ := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hu : ‖‖v‖⁻¹ • v‖ = 1 := norm_smul_inv_norm hv
  have hbound := h.two_mul_lt_norm_fderiv hp hu
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
    inv_mul_eq_div, lt_div_iff₀ hv_pos] at hbound
  exact hbound

/-- When `0 ≤ lam`, the Fréchet derivative `fderiv ℝ f p` of a `lam`-expansive map on `s` is
injective at every `p ∈ s`. -/
theorem IsExpansiveOn.injective_fderiv {f : E → E} {lam : ℝ} {s : Set E}
    (h : IsExpansiveOn f lam s) (hlam : 0 ≤ lam) {p : E} (hp : p ∈ s) :
    Function.Injective (fderiv ℝ f p) := by
  intro v₁ v₂ hv
  by_contra hne
  have hsub : v₁ - v₂ ≠ 0 := sub_ne_zero.mpr hne
  have hlt := h.two_mul_norm_lt_norm_fderiv hp hsub
  have hv_zero : fderiv ℝ f p (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
  rw [hv_zero, norm_zero] at hlt
  have hv_pos : 0 < ‖v₁ - v₂‖ := norm_pos_iff.mpr hsub
  nlinarith

/-! ### 2. Directional Lower Displacement and Schwartz's Ball-Inclusion Theorem -/

private lemma angle_lt_pi_div_three_iff {u w : E} :
    InnerProductGeometry.angle u w < Real.pi / 3 ↔ ‖u‖ * ‖w‖ < 2 * ⟪u, w⟫ := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp only [InnerProductGeometry.angle_zero_left, norm_zero, zero_mul, inner_zero_left,
      mul_zero, lt_self_iff_false, iff_false, not_lt]
    linarith [Real.pi_pos]
  rcases eq_or_ne w 0 with rfl | hw
  · simp only [InnerProductGeometry.angle_zero_right, norm_zero, mul_zero, inner_zero_right,
      lt_self_iff_false, iff_false, not_lt]
    linarith [Real.pi_pos]
  have hprod : 0 < ‖u‖ * ‖w‖ := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hw)
  have hmem : ⟪u, w⟫ / (‖u‖ * ‖w‖) ∈ Icc (-1 : ℝ) 1 :=
    abs_le.mp (abs_real_inner_div_norm_mul_norm_le_one u w)
  have hhalf : (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have harccos : Real.arccos (1 / 2) = Real.pi / 3 := by
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  rw [InnerProductGeometry.angle, ← harccos,
    Real.strictAntiOn_arccos.lt_iff_gt hmem hhalf, div_lt_div_iff₀ (by positivity) hprod]
  ring_nf

/-- Directional lower displacement bound along open convex domains: if `f` is `lam`-expansive on an
open convex set `s` with `0 < lam`, then every pair of distinct points `p, x ∈ s` satisfies
`lam * ‖x - p‖ < ‖f x - f p‖`. -/
theorem IsExpansiveOn.mul_norm_sub_lt_norm_sub {f : E → E} {lam : ℝ} {s : Set E}
    (h : IsExpansiveOn f lam s) (hlam : 0 < lam) (hs_conv : Convex ℝ s) (hs_open : IsOpen s)
    {p x : E} (hp : p ∈ s) (hx : x ∈ s) (hxp : x ≠ p) :
    lam * ‖x - p‖ < ‖f x - f p‖ := by
  set v : E := x - p
  have hv0 : v ≠ 0 := sub_ne_zero.mpr hxp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  set u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hv0
  have hvu : v = ‖v‖ • u := (smul_inv_smul₀ hv_pos.ne' v).symm
  set w₀ : E := fderiv ℝ f p u
  have hw₀_gt : 2 * lam < ‖w₀‖ := h.two_mul_lt_norm_fderiv hp hu
  have hseg_mem : ∀ t ∈ Icc (0 : ℝ) 1, p + t • v ∈ s := by
    intro t ht
    have hcomb : (1 - t) • p + t • x = p + t • v := by
      simp only [v, smul_sub, sub_smul, one_smul]
      abel
    exact hcomb ▸ hs_conv hp hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  set φ : ℝ → ℝ := fun t ↦ ⟪w₀, f (p + t • v) - f p⟫
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ ⟪w₀, fderiv ℝ f (p + t • v) v⟫ t := by
    intro t ht
    have hqt : p + t • v ∈ s := hseg_mem t ht
    have hfAt : HasFDerivAt f (fderiv ℝ f (p + t • v)) (p + t • v) :=
      ((h.contDiffOn.contDiffAt (hs_open.mem_nhds hqt)).differentiableAt one_ne_zero).hasFDerivAt
    have hline : HasDerivAt (fun τ : ℝ ↦ p + τ • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add p
    have hcomp : HasDerivAt (fun τ : ℝ ↦ f (p + τ • v) - f p)
        (fderiv ℝ f (p + t • v) v) t :=
      (hfAt.comp_hasDerivAt t hline).sub_const (f p)
    exact (innerSL ℝ w₀).hasFDerivAt.comp_hasDerivAt t hcomp
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ
    (fun t ↦ ⟪w₀, fderiv ℝ f (p + t • v) v⟫) zero_lt_one
    (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hφ_deriv t (Ioo_subset_Icc_self ht))
  have hqc : p + c • v ∈ s := hseg_mem c (Ioo_subset_Icc_self hc)
  have hwc_gt : 2 * lam < ‖fderiv ℝ f (p + c • v) u‖ := h.two_mul_lt_norm_fderiv hqc hu
  have hang : ‖w₀‖ * ‖fderiv ℝ f (p + c • v) u‖ < 2 * ⟪w₀, fderiv ℝ f (p + c • v) u⟫ :=
    angle_lt_pi_div_three_iff.mp (h.angle_fderiv_lt_pi_div_three hp hqc hu)
  have hinner_gt : lam * ‖w₀‖ < ⟪w₀, fderiv ℝ f (p + c • v) u⟫ := by nlinarith
  have hφ1 : φ 1 - φ 0 = ⟪w₀, f x - f p⟫ := by
    simp [φ, v]
  have hderiv_c : ⟪w₀, fderiv ℝ f (p + c • v) v⟫ = ‖v‖ * ⟪w₀, fderiv ℝ f (p + c • v) u⟫ := by
    calc ⟪w₀, fderiv ℝ f (p + c • v) v⟫
        = ⟪w₀, fderiv ℝ f (p + c • v) (‖v‖ • u)⟫ := by rw [← hvu]
      _ = ‖v‖ * ⟪w₀, fderiv ℝ f (p + c • v) u⟫ := by rw [map_smul, inner_smul_right]
  have hprod_lt : lam * ‖v‖ * ‖w₀‖ < ⟪w₀, f x - f p⟫ := by
    have h1 : ⟪w₀, fderiv ℝ f (p + c • v) v⟫ = ⟪w₀, f x - f p⟫ := by
      simpa [hφ1] using hslope
    rw [← h1, hderiv_c]
    nlinarith
  have hcs : ⟪w₀, f x - f p⟫ ≤ ‖w₀‖ * ‖f x - f p‖ := real_inner_le_norm w₀ (f x - f p)
  have hmul_lt : ‖w₀‖ * (lam * ‖v‖) < ‖w₀‖ * ‖f x - f p‖ := by
    linarith [hprod_lt, show lam * ‖v‖ * ‖w₀‖ = ‖w₀‖ * (lam * ‖v‖) by ring]
  exact lt_of_mul_lt_mul_left hmul_lt (norm_nonneg w₀)

/-- Non-strict directional lower displacement bound on open convex domains: if `f` is
`lam`-expansive on an open convex set `s` with `0 < lam`, then `lam * ‖x - p‖ ≤ ‖f x - f p‖` for
all `p, x ∈ s`. -/
theorem IsExpansiveOn.mul_norm_sub_le_norm_sub {f : E → E} {lam : ℝ} {s : Set E}
    (h : IsExpansiveOn f lam s) (hlam : 0 < lam) (hs_conv : Convex ℝ s) (hs_open : IsOpen s)
    {p x : E} (hp : p ∈ s) (hx : x ∈ s) :
    lam * ‖x - p‖ ≤ ‖f x - f p‖ := by
  rcases eq_or_ne x p with rfl | hxp
  · simp
  · exact (h.mul_norm_sub_lt_norm_sub hlam hs_conv hs_open hp hx hxp).le

/-- Every `lam`-expansive map with `0 < lam` on an open convex domain `s` is injective on `s`. -/
theorem IsExpansiveOn.injOn_of_convex {f : E → E} {lam : ℝ} {s : Set E}
    (h : IsExpansiveOn f lam s) (hlam : 0 < lam) (hs_conv : Convex ℝ s) (hs_open : IsOpen s) :
    InjOn f s := by
  intro p hp x hx hfx
  by_contra hne
  have hlt := h.mul_norm_sub_lt_norm_sub hlam hs_conv hs_open hp hx (Ne.symm hne)
  simp only [hfx, sub_self, norm_zero] at hlt
  have : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  nlinarith

end Defs

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In finite dimensions, if `f` is `lam`-expansive with `0 ≤ lam` on an open set `s`, then
`f '' s` is open. -/
theorem IsExpansiveOn.isOpen_image {f : E → E} {lam : ℝ} {s : Set E}
    (h : IsExpansiveOn f lam s) (hlam : 0 ≤ lam) (hs : IsOpen s) :
    IsOpen (f '' s) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  let e : E ≃L[ℝ] E :=
    ((fderiv ℝ f x).toLinearMap.linearEquivOfInjective
      (h.injective_fderiv hlam hx) rfl).toContinuousLinearEquiv
  have he : (e : E →L[ℝ] E) = fderiv ℝ f x := by
    ext v
    rfl
  have hf' : HasStrictFDerivAt f (e : E →L[ℝ] E) x := by
    rw [he]
    exact (h.contDiffOn.contDiffAt (hs.mem_nhds hx)).hasStrictFDerivAt_fderiv one_ne_zero
  rw [← hf'.map_nhds_eq_of_equiv]
  exact image_mem_map (hs.mem_nhds hx)

/-- **Schwartz's Quantitative Ball-Inclusion Theorem**: if `f : E → E` on a finite-dimensional real
inner product space is `lam`-expansive on `Metric.ball p r` for some `0 < lam`, then
`Metric.ball (f p) (lam * r) ⊆ f '' Metric.ball p r`. -/
theorem IsExpansiveOn.ball_subset_image_ball {f : E → E} {lam r : ℝ} {p : E}
    (h : IsExpansiveOn f lam (Metric.ball p r)) (hlam : 0 < lam) :
    Metric.ball (f p) (lam * r) ⊆ f '' Metric.ball p r := by
  rcases le_or_gt r 0 with hr | hr
  · rw [Metric.ball_eq_empty.mpr (mul_nonpos_of_nonneg_of_nonpos hlam.le hr)]
    exact empty_subset _
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hy_div : ‖y - f p‖ / lam < r := (div_lt_iff₀ hlam).mpr (mul_comm lam r ▸ hy)
  obtain ⟨ρ, hρ_gt, hρ_lt⟩ := exists_between hy_div
  have hρ_pos : 0 < ρ := (div_nonneg (norm_nonneg _) hlam.le).trans_lt hρ_gt
  have hy_lt : ‖y - f p‖ < lam * ρ := by
    linarith [(div_lt_iff₀ hlam).mp hρ_gt]
  set B : Set E := Metric.ball (f p) (lam * ρ)
  have hyB : y ∈ B := by simpa [B, Metric.mem_ball, dist_eq_norm] using hy_lt
  have hfpB : f p ∈ B := Metric.mem_ball_self (mul_pos hlam hρ_pos)
  set u : Set E := f '' Metric.ball p ρ
  set K : Set E := f '' Metric.closedBall p ρ
  have hu_open : IsOpen u :=
    (h.mono (Metric.ball_subset_ball hρ_lt.le)).isOpen_image hlam.le Metric.isOpen_ball
  have hclosed_sub : Metric.closedBall p ρ ⊆ Metric.ball p r :=
    Metric.closedBall_subset_ball hρ_lt
  have hK_closed : IsClosed K :=
    ((isCompact_closedBall p ρ).image_of_continuousOn
      (h.contDiffOn.continuousOn.mono hclosed_sub)).isClosed
  have hBK_sub : B ∩ K ⊆ u := by
    rintro z ⟨hzB, x, hx_cb, rfl⟩
    refine ⟨x, ?_, rfl⟩
    by_contra hx_not_ball
    have hx_ge : ρ ≤ ‖x - p‖ := by
      simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hx_not_ball
    have hx_le : ‖x - p‖ ≤ ρ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hx_cb
    have hx_eq : ‖x - p‖ = ρ := le_antisymm hx_le hx_ge
    have hxp : x ≠ p := by
      intro h_eq
      rw [h_eq, sub_self, norm_zero] at hx_eq
      linarith
    have hdisp := h.mul_norm_sub_lt_norm_sub hlam (convex_ball p r) Metric.isOpen_ball
      (Metric.mem_ball_self hr) (hclosed_sub hx_cb) hxp
    rw [Metric.mem_ball, dist_eq_norm] at hzB
    rw [hx_eq] at hdisp
    exact lt_irrefl _ (hdisp.trans hzB)
  have hyu : y ∈ u := by
    by_contra hynot
    have hyK : y ∈ Kᶜ := fun hyK ↦ hynot (hBK_sub ⟨hyB, hyK⟩)
    have hB_cov : B ⊆ u ∪ Kᶜ := fun z hzB ↦
      by_cases (fun hzK : z ∈ K ↦ Or.inl (hBK_sub ⟨hzB, hzK⟩)) Or.inr
    have hfp_u : f p ∈ u := ⟨p, Metric.mem_ball_self hρ_pos, rfl⟩
    obtain ⟨w, -, hwu, hwK⟩ := (convex_ball (f p) (lam * ρ)).isPreconnected u Kᶜ
      hu_open hK_closed.isOpen_compl hB_cov ⟨f p, hfpB, hfp_u⟩ ⟨y, hyB, hyK⟩
    exact hwK (image_mono Metric.ball_subset_closedBall hwu)
  exact image_mono (Metric.ball_subset_ball hρ_lt.le) hyu

end FiniteDimensional

/-! ### 3. Linear-Operator Perturbation Criteria -/

section Perturbation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Linear-operator perturbation criterion for `IsExpansiveOn`**: if `f : E → E` is `C¹` on `s`
and `L : E →L[ℝ] E` stretches every unit vector by at least `m` while `fderiv ℝ f p` stays within
`δ` of `L` on unit vectors at all `p ∈ s`, with `2 * lam < m - δ` and `2 * δ < m - δ`, then `f`
is `lam`-expansive on `s`. -/
theorem isExpansiveOn_of_fderiv_approx {f : E → E} {s : Set E} {L : E →L[ℝ] E}
    {m δ lam : ℝ} (hf : ContDiffOn ℝ 1 f s) (hlam : 2 * lam < m - δ)
    (hδ : 2 * δ < m - δ) (hL : ∀ v : E, ‖v‖ = 1 → m ≤ ‖L v‖)
    (happrox : ∀ p ∈ s, ∀ v : E, ‖v‖ = 1 → ‖fderiv ℝ f p v - L v‖ ≤ δ) :
    IsExpansiveOn f lam s := by
  have hnorm_ge : ∀ p ∈ s, ∀ v : E, ‖v‖ = 1 → m - δ ≤ ‖fderiv ℝ f p v‖ := by
    intro p hp v hv
    have h1 := hL v hv
    have h2 := happrox p hp v hv
    have htri : ‖L v‖ ≤ ‖fderiv ℝ f p v‖ + ‖fderiv ℝ f p v - L v‖ := by
      simpa [norm_sub_rev] using norm_le_insert' (L v) (fderiv ℝ f p v)
    linarith
  refine ⟨hf, fun p hp v hv ↦ hlam.trans_le (hnorm_ge p hp v hv), ?_⟩
  intro p hp q hq v hv
  set u : E := fderiv ℝ f p v
  set w : E := fderiv ℝ f q v
  have hδ_nonneg : 0 ≤ δ := (norm_nonneg _).trans (happrox p hp v hv)
  have hm_pos : 0 < m - δ := by linarith [hδ_nonneg, hδ]
  have hu_ge : m - δ ≤ ‖u‖ := hnorm_ge p hp v hv
  have hw_ge : m - δ ≤ ‖w‖ := hnorm_ge q hq v hv
  have hdiff : ‖u - w‖ ≤ 2 * δ := by
    calc ‖u - w‖ = ‖(u - L v) - (w - L v)‖ := by abel_nf
      _ ≤ ‖u - L v‖ + ‖w - L v‖ := norm_sub_le _ _
      _ ≤ δ + δ := add_le_add (happrox p hp v hv) (happrox q hq v hv)
      _ = 2 * δ := by ring
  rw [angle_lt_pi_div_three_iff]
  have hdiff_lt : ‖u - w‖ < m - δ := hdiff.trans_lt hδ
  have hsq_lt : ‖u - w‖ ^ 2 < (m - δ) ^ 2 :=
    sq_lt_sq.mpr ((abs_of_nonneg (norm_nonneg _)).trans_lt
      (hdiff_lt.trans_le (le_abs_self (m - δ))))
  have hprod_ge : (m - δ) ^ 2 ≤ ‖u‖ * ‖w‖ := by
    simpa [sq] using mul_le_mul hu_ge hw_ge hm_pos.le (norm_nonneg _)
  have hlaw : ‖u - w‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, w⟫ + ‖w‖ ^ 2 := norm_sub_pow_two_real u w
  have hsq_nonneg : 0 ≤ (‖u‖ - ‖w‖) ^ 2 := sq_nonneg _
  nlinarith [hsq_lt, hprod_ge, hlaw, hsq_nonneg]

/-- Operator-norm corollary of `isExpansiveOn_of_fderiv_approx` from uniform operator-norm bounds
`‖fderiv ℝ f p - L‖ ≤ δ` on `s`. -/
theorem isExpansiveOn_of_norm_fderiv_sub_le {f : E → E} {s : Set E} {L : E →L[ℝ] E}
    {m δ lam : ℝ} (hf : ContDiffOn ℝ 1 f s) (hlam : 2 * lam < m - δ)
    (hδ : 2 * δ < m - δ) (hL : ∀ v : E, ‖v‖ = 1 → m ≤ ‖L v‖)
    (happrox : ∀ p ∈ s, ‖fderiv ℝ f p - L‖ ≤ δ) :
    IsExpansiveOn f lam s := by
  refine isExpansiveOn_of_fderiv_approx hf hlam hδ hL (fun p hp v hv ↦ ?_)
  calc ‖fderiv ℝ f p v - L v‖ = ‖(fderiv ℝ f p - L) v‖ := rfl
    _ ≤ ‖fderiv ℝ f p - L‖ * ‖v‖ := (fderiv ℝ f p - L).le_opNorm v
    _ = ‖fderiv ℝ f p - L‖ := by rw [hv, mul_one]
    _ ≤ δ := happrox p hp

end Perturbation

/-! ### 4. Positive, Negative, and Sharpness Witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Positive witness: for `0 < lam` and `2 * lam < c`, the scalar dilation `fun x : E ↦ c • x`
is `lam`-expansive on `Set.univ`. -/
theorem isExpansiveOn_smul_id {lam c : ℝ} (hlam : 0 < lam) (hc : 2 * lam < c) :
    IsExpansiveOn (fun x : E ↦ c • x) lam Set.univ := by
  have hc_pos : 0 < c := by linarith
  have hfderiv : ∀ p : E,
      fderiv ℝ (fun x : E ↦ c • x) p = c • ContinuousLinearMap.id ℝ E := fun p ↦
    ((hasFDerivAt_id p).const_smul c).fderiv
  refine ⟨contDiff_id.const_smul c |>.contDiffOn, ?_, ?_⟩
  · intro p _ v hv
    rw [hfderiv p, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_eq_abs, abs_of_pos hc_pos, hv, mul_one]
    exact hc
  · intro p _ q _ v hv
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hv
    rw [hfderiv p, hfderiv q, smul_apply, ContinuousLinearMap.id_apply,
      InnerProductGeometry.angle_self (smul_ne_zero hc_pos.ne' hv0)]
    positivity

/-- Negative witness: on a nontrivial real inner product space, no constant map `fun _ ↦ c` is
`lam`-expansive on a nonempty set `s` for `0 ≤ lam`. -/
theorem not_isExpansiveOn_const [Nontrivial E] {lam : ℝ} {s : Set E} (c : E)
    (hlam : 0 ≤ lam) (hs : s.Nonempty) :
    ¬ IsExpansiveOn (fun _ : E ↦ c) lam s := by
  intro h
  obtain ⟨p, hp⟩ := hs
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  have hv : ‖‖w‖⁻¹ • w‖ = 1 := norm_smul_inv_norm hw
  have hlt := h.two_mul_lt_norm_fderiv hp hv
  have hf0 : fderiv ℝ (fun _ : E ↦ c) p = 0 := (hasFDerivAt_const c p).fderiv
  rw [hf0, zero_apply, norm_zero] at hlt
  linarith

end Witnesses

section SharpnessWitness

private lemma single_arctan_fin_one_eq_comp :
    (fun y : EuclideanSpace ℝ (Fin 1) ↦
      EuclideanSpace.single (0 : Fin 1) (Real.arctan (y 0))) =
    fun y ↦
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
        (Real.arctan (EuclideanSpace.proj (0 : Fin 1) y)) := by
  ext y i
  fin_cases i
  simp

/-- On `EuclideanSpace ℝ (Fin 1)`, the smooth map `x ↦ single 0 (arctan (x 0))` has strict
Fréchet derivative `(1 + (x 0) ^ 2)⁻¹ • id` at every point `x`. -/
theorem hasStrictFDerivAt_single_arctan_fin_one (x : EuclideanSpace ℝ (Fin 1)) :
    HasStrictFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 1) ↦
        EuclideanSpace.single (0 : Fin 1) (Real.arctan (y 0)))
      ((1 + (x 0) ^ 2)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x := by
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let emb0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hderiv_arc : HasStrictFDerivAt (fun y ↦ Real.arctan (proj0 y))
      ((1 / (1 + (x 0) ^ 2)) • proj0) x :=
    proj0.hasStrictFDerivAt.arctan
  have hcomp : HasStrictFDerivAt (fun y ↦ emb0 (Real.arctan (proj0 y)))
      (emb0.comp ((1 / (1 + (x 0) ^ 2)) • proj0)) x :=
    emb0.hasStrictFDerivAt.comp x hderiv_arc
  rw [single_arctan_fin_one_eq_comp]
  refine hcomp.congr_fderiv ?_
  ext v i
  fin_cases i
  simp [emb0, proj0, one_div, mul_comm]

/-- Every point of `EuclideanSpace ℝ (Fin 1)` is a regular point with invertible Fréchet derivative
for `x ↦ single 0 (arctan (x 0))`. -/
theorem isInvertible_fderiv_single_arctan_fin_one (x : EuclideanSpace ℝ (Fin 1)) :
    (fderiv ℝ
      (fun y : EuclideanSpace ℝ (Fin 1) ↦
        EuclideanSpace.single (0 : Fin 1) (Real.arctan (y 0)))
      x).IsInvertible := by
  rw [(hasStrictFDerivAt_single_arctan_fin_one x).hasFDerivAt.fderiv]
  have hc : 0 < 1 + (x 0) ^ 2 := by positivity
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := (1 + (x 0) ^ 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) ?_ ?_
  · ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  · ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

/-- Sharpness witness on `EuclideanSpace ℝ (Fin 1)`: the map
`f x = EuclideanSpace.single 0 (Real.arctan (x 0))` is `C^∞`, has invertible derivative with
strictly positive norm and pairwise angle strictly less than `π / 3` on unit vectors everywhere,
yet `Metric.ball (f 0) 2` is not contained in `f '' Metric.ball 0 4`, demonstrating that the
uniform derivative lower bound `2 * lam < ‖fderiv ℝ f p v‖` in
`IsExpansiveOn.ball_subset_image_ball` cannot be weakened to pointwise positivity. -/
theorem not_ball_subset_image_ball_single_arctan_fin_one :
    ContDiff ℝ ∞
        (fun x : EuclideanSpace ℝ (Fin 1) ↦
          EuclideanSpace.single (0 : Fin 1) (Real.arctan (x 0))) ∧
      (∀ x : EuclideanSpace ℝ (Fin 1),
        (fderiv ℝ
          (fun y : EuclideanSpace ℝ (Fin 1) ↦
            EuclideanSpace.single (0 : Fin 1) (Real.arctan (y 0)))
          x).IsInvertible) ∧
      (∀ p v : EuclideanSpace ℝ (Fin 1), ‖v‖ = 1 →
        0 < ‖fderiv ℝ
          (fun y : EuclideanSpace ℝ (Fin 1) ↦
            EuclideanSpace.single (0 : Fin 1) (Real.arctan (y 0)))
          p v‖) ∧
      (∀ p q v : EuclideanSpace ℝ (Fin 1), ‖v‖ = 1 →
        InnerProductGeometry.angle
          (fderiv ℝ
            (fun y : EuclideanSpace ℝ (Fin 1) ↦
              EuclideanSpace.single (0 : Fin 1) (Real.arctan (y 0))) p v)
          (fderiv ℝ
            (fun y : EuclideanSpace ℝ (Fin 1) ↦
              EuclideanSpace.single (0 : Fin 1) (Real.arctan (y 0))) q v) < Real.pi / 3) ∧
      ¬ Metric.ball
          ((fun y : EuclideanSpace ℝ (Fin 1) ↦
            EuclideanSpace.single (0 : Fin 1) (Real.arctan (y 0))) 0) 2 ⊆
        (fun y : EuclideanSpace ℝ (Fin 1) ↦
          EuclideanSpace.single (0 : Fin 1) (Real.arctan (y 0))) ''
          Metric.ball 0 4 := by
  set f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun y ↦ EuclideanSpace.single (0 : Fin 1) (Real.arctan (y 0))
  refine ⟨?_, isInvertible_fderiv_single_arctan_fin_one, ?_, ?_, ?_⟩
  · let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
    let emb0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    rw [show f = fun y ↦ emb0 (Real.arctan (proj0 y)) from single_arctan_fin_one_eq_comp]
    exact emb0.contDiff.comp proj0.contDiff.arctan
  · intro p v hv
    rw [(hasStrictFDerivAt_single_arctan_fin_one p).hasFDerivAt.fderiv,
      smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)), hv, mul_one]
    positivity
  · intro p q v hv
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hv
    rw [(hasStrictFDerivAt_single_arctan_fin_one p).hasFDerivAt.fderiv,
      (hasStrictFDerivAt_single_arctan_fin_one q).hasFDerivAt.fderiv,
      smul_apply, smul_apply, ContinuousLinearMap.id_apply,
      InnerProductGeometry.angle_smul_left_of_pos _ _ (by positivity),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (by positivity),
      InnerProductGeometry.angle_self hv0]
    positivity
  · intro hsub
    set y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (Real.arctan 5)
    have hf0 : f 0 = 0 := by
      ext i
      fin_cases i
      simp [f]
    have harc_pos : 0 < Real.arctan 5 := Real.arctan_pos.mpr (by norm_num)
    have harc_lt : Real.arctan 5 < 2 := by
      linarith [Real.arctan_lt_pi_div_two 5, Real.pi_le_four]
    have hy_norm : ‖y‖ = Real.arctan 5 := by
      rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos harc_pos]
    have hy_ball : y ∈ Metric.ball (f 0) 2 := by
      rw [hf0, Metric.mem_ball, dist_zero_right, hy_norm]
      exact harc_lt
    obtain ⟨x, hx_ball, hfx⟩ := hsub hy_ball
    have hx_lt : x 0 < 5 := by
      have hx_norm : ‖x‖ < 4 := by simpa [Metric.mem_ball, dist_zero_right] using hx_ball
      have hcoord : |x 0| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x (0 : Fin 1)
      linarith [le_abs_self (x 0)]
    have hx0 : Real.arctan (x 0) = Real.arctan 5 := by
      simpa [f, y] using congr_arg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hfx
    exact (Real.arctan_strictMono hx_lt).ne hx0

end SharpnessWitness

end PaperLib.Metric
