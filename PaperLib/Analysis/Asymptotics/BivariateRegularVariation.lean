module

public import PaperLib.Analysis.Asymptotics.RegularVariation

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Bivariate Slow Variation and Quasi-Symmetry

This module develops bivariate slowly varying functions
$L : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ with $0$-homogeneous ray limits
$r(x, y) = \lim_{t \to +\infty} L(t x, t y) / L(t, t)$ for $x, y > 0$, the associated radial
profile $\varphi_r(w) = r(w, 1 - w)$, and quasi-symmetric bivariate slow variation
(`IsQuasiSymmetricBSV`), where the asymmetry ratio $\varphi_r(w) / \varphi_r(1 - w)$ varies
slowly at $0^+$.

## Main declarations

- `Asymptotics.IsBivariateSlowlyVarying`, `Asymptotics.isBivariateSlowlyVarying_iff`,
  `Asymptotics.isBivariateSlowlyVarying_def`,
  `Asymptotics.IsBivariateSlowlyVarying.eventually_pos_diag`,
  `Asymptotics.IsBivariateSlowlyVarying.tendsto_div`,
  `Asymptotics.IsBivariateSlowlyVarying.homog`,
  `Asymptotics.IsBivariateSlowlyVarying.tendsto_nat_div`:
  definition, API, and discrete sequence specialization of bivariate slow variation.
- `Asymptotics.radialProfile`, `Asymptotics.radialProfile_apply`, `Asymptotics.radialProfile_def`,
  `Asymptotics.IsBivariateSlowlyVarying.eq_radialProfile`,
  `Asymptotics.IsBivariateSlowlyVarying.diag_limit_one`,
  `Asymptotics.IsBivariateSlowlyVarying.isSlowlyVarying_diag`,
  `Asymptotics.IsBivariateSlowlyVarying.tendsto_diag_mul_rpow_neg`,
  `Asymptotics.IsBivariateSlowlyVarying.tendsto_ray_mul_rpow_neg`:
  radial profile reduction, automatic diagonal normalization $r(1, 1) = 1$, unconditional diagonal
  slow variation, and polynomial dominance decay along the diagonal and arbitrary positive rays.
- `Asymptotics.IsSlowlyVaryingAtZero.of_tendsto_nhds`,
  `Asymptotics.IsSlowlyVaryingAtZero.mul`, `Asymptotics.IsSlowlyVaryingAtZero.inv`,
  `Asymptotics.IsSlowlyVaryingAtZero.div`, `Asymptotics.IsSlowlyVaryingAtZero.rpow_const`:
  algebraic closure of slow variation at $0^+$ via inversion duality.
- `Asymptotics.IsQuasiSymmetricBSV`, `Asymptotics.isQuasiSymmetricBSV_iff`,
  `Asymptotics.isQuasiSymmetricBSV_def`,
  `Asymptotics.isSlowlyVaryingAtZero_inv_radialRatio`,
  `Asymptotics.IsQuasiSymmetricBSV.isSlowlyVaryingAtZero_inv_radialRatio`,
  `Asymptotics.IsQuasiSymmetricBSV.tendsto_radialRatio_nhdsLT_one`,
  `Asymptotics.IsQuasiSymmetricBSV.swap`, `Asymptotics.IsQuasiSymmetricBSV.mul`,
  `Asymptotics.IsSlowlyVarying.isQuasiSymmetricBSV_add`,
  `Asymptotics.IsQuasiSymmetricBSV.mul_sv_add`:
  quasi-symmetric bivariate slow variation, boundary symmetry at $w = 1$, coordinate-swap and
  product closure, and univariate slow-variation modulation.
- `Asymptotics.isBivariateSlowlyVarying_const`, `Asymptotics.isQuasiSymmetricBSV_const`,
  `Asymptotics.survivalClaytonBSV`, `Asymptotics.survivalClaytonLimit`,
  `Asymptotics.isBivariateSlowlyVarying_survivalClayton`,
  `Asymptotics.isQuasiSymmetricBSV_survivalClayton`,
  `Asymptotics.asymLogBSV`, `Asymptotics.isQuasiSymmetricBSV_asymLogBSV`,
  `Asymptotics.linearRatioBSV`, `Asymptotics.isBivariateSlowlyVarying_linearRatioBSV`,
  `Asymptotics.not_isQuasiSymmetricBSV_linearRatioBSV`,
  `Asymptotics.not_isBivariateSlowlyVarying_exp`:
  positive constant, Survival-Clayton/logistic, and asymmetric quasi-symmetric benchmarks,
  a BSV witness failing quasi-symmetry, and an exponential counterexample.
-/

public section

open Filter Set
open scoped Topology Asymptotics

namespace Asymptotics

/-! ### 1. Bivariate Slow Variation and the Radial Profile -/

/-- A function $L : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is bivariate slowly varying with
$0$-homogeneous ray limit $r : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ if $L(t, t) > 0$
eventually as $t \to +\infty$, $\lim_{t \to +\infty} L(t x, t y) / L(t, t) = r(x, y)$ for all
$x, y > 0$, and $r(a x, a y) = r(x, y)$ for all $a, x, y > 0$. -/
def IsBivariateSlowlyVarying (L : ℝ → ℝ → ℝ) (r : ℝ → ℝ → ℝ) : Prop :=
  (∀ᶠ t : ℝ in atTop, 0 < L t t) ∧
    (∀ x > 0, ∀ y > 0, Tendsto (fun t : ℝ ↦ L (t * x) (t * y) / L t t) atTop (𝓝 (r x y))) ∧
    (∀ a > 0, ∀ x > 0, ∀ y > 0, r (a * x) (a * y) = r x y)

/-- Characterization of `IsBivariateSlowlyVarying L r` by eventual diagonal positivity, ray
ratio limits, and $0$-homogeneity of $r$. -/
lemma isBivariateSlowlyVarying_iff {L r : ℝ → ℝ → ℝ} :
    IsBivariateSlowlyVarying L r ↔
      (∀ᶠ t : ℝ in atTop, 0 < L t t) ∧
        (∀ x > 0, ∀ y > 0, Tendsto (fun t : ℝ ↦ L (t * x) (t * y) / L t t) atTop (𝓝 (r x y))) ∧
        (∀ a > 0, ∀ x > 0, ∀ y > 0, r (a * x) (a * y) = r x y) := Iff.rfl

/-- Definitional unfolding of `IsBivariateSlowlyVarying L r`. -/
lemma isBivariateSlowlyVarying_def (L r : ℝ → ℝ → ℝ) :
    IsBivariateSlowlyVarying L r =
      ((∀ᶠ t : ℝ in atTop, 0 < L t t) ∧
        (∀ x > 0, ∀ y > 0, Tendsto (fun t : ℝ ↦ L (t * x) (t * y) / L t t) atTop (𝓝 (r x y))) ∧
        (∀ a > 0, ∀ x > 0, ∀ y > 0, r (a * x) (a * y) = r x y)) := (rfl)

/-- Eventual strict positivity along the diagonal $t \mapsto L(t, t)$. -/
lemma IsBivariateSlowlyVarying.eventually_pos_diag {L r : ℝ → ℝ → ℝ}
    (hL : IsBivariateSlowlyVarying L r) : ∀ᶠ t : ℝ in atTop, 0 < L t t := hL.1

/-- Eventual nonvanishing along the diagonal $t \mapsto L(t, t)$. -/
lemma IsBivariateSlowlyVarying.eventually_ne_zero_diag {L r : ℝ → ℝ → ℝ}
    (hL : IsBivariateSlowlyVarying L r) : ∀ᶠ t : ℝ in atTop, L t t ≠ 0 :=
  hL.1.mono fun _ ht ↦ ht.ne'

/-- Ray ratio limit $\lim_{t \to +\infty} L(t x, t y) / L(t, t) = r(x, y)$ for $x, y > 0$. -/
lemma IsBivariateSlowlyVarying.tendsto_div {L r : ℝ → ℝ → ℝ}
    (hL : IsBivariateSlowlyVarying L r) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun t : ℝ ↦ L (t * x) (t * y) / L t t) atTop (𝓝 (r x y)) := hL.2.1 x hx y hy

/-- Zero-order positive homogeneity $r(a x, a y) = r(x, y)$ for $a, x, y > 0$. -/
lemma IsBivariateSlowlyVarying.homog {L r : ℝ → ℝ → ℝ}
    (hL : IsBivariateSlowlyVarying L r) {a x y : ℝ} (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) :
    r (a * x) (a * y) = r x y := hL.2.2 a ha x hx y hy

/-- Discrete ray ratio limit $\lim_{n \to \infty} L(n x, n y) / L(n, n) = r(x, y)$ for
$x, y > 0$. -/
lemma IsBivariateSlowlyVarying.tendsto_nat_div {L r : ℝ → ℝ → ℝ}
    (hL : IsBivariateSlowlyVarying L r) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun n : ℕ ↦ L (n * x) (n * y) / L n n) atTop (𝓝 (r x y)) :=
  (hL.tendsto_div hx hy).comp tendsto_natCast_atTop_atTop

/-- Uniqueness of the ray limit $r(x, y)$ on $(0, \infty)^2$. -/
theorem IsBivariateSlowlyVarying.unique_limit {L r₁ r₂ : ℝ → ℝ → ℝ}
    (h₁ : IsBivariateSlowlyVarying L r₁) (h₂ : IsBivariateSlowlyVarying L r₂)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : r₁ x y = r₂ x y :=
  tendsto_nhds_unique (h₁.tendsto_div hx hy) (h₂.tendsto_div hx hy)

/-- Replacing the ray limit by a function agreeing on $(0, \infty)^2$ preserves bivariate slow
variation. -/
theorem IsBivariateSlowlyVarying.congr_r {L r₁ r₂ : ℝ → ℝ → ℝ}
    (hL : IsBivariateSlowlyVarying L r₁) (heq : ∀ x > 0, ∀ y > 0, r₁ x y = r₂ x y) :
    IsBivariateSlowlyVarying L r₂ := by
  refine ⟨hL.1, fun x hx y hy ↦ ?_, fun a ha x hx y hy ↦ ?_⟩
  · simpa only [heq x hx y hy] using hL.tendsto_div hx hy
  · rw [← heq (a * x) (mul_pos ha hx) (a * y) (mul_pos ha hy), ← heq x hx y hy]
    exact hL.homog ha hx hy

/-- Eventual raywise and diagonal equality preserves bivariate slow variation. -/
theorem IsBivariateSlowlyVarying.congr {L₁ L₂ r : ℝ → ℝ → ℝ}
    (hL : IsBivariateSlowlyVarying L₁ r) (hdiag : ∀ᶠ t : ℝ in atTop, L₁ t t = L₂ t t)
    (hray : ∀ x > 0, ∀ y > 0, ∀ᶠ t : ℝ in atTop, L₁ (t * x) (t * y) = L₂ (t * x) (t * y)) :
    IsBivariateSlowlyVarying L₂ r := by
  refine ⟨hL.1.mp (hdiag.mono fun _ h hpos ↦ h ▸ hpos), fun x hx y hy ↦ ?_, hL.2.2⟩
  refine (hL.tendsto_div hx hy).congr' ?_
  filter_upwards [hdiag, hray x hx y hy] with t htd htr
  rw [htd, htr]

/-- Radial profile $\varphi_r(w) = r(w, 1 - w)$ of a bivariate ray limit $r$. -/
def radialProfile (r : ℝ → ℝ → ℝ) (w : ℝ) : ℝ := r w (1 - w)

/-- Definitional unfolding of `radialProfile r` as a function. -/
lemma radialProfile_def (r : ℝ → ℝ → ℝ) :
    radialProfile r = fun w ↦ r w (1 - w) := (rfl)

/-- Evaluation formula for `radialProfile r w`. -/
@[simp, grind =]
lemma radialProfile_apply (r : ℝ → ℝ → ℝ) (w : ℝ) :
    radialProfile r w = r w (1 - w) := (rfl)

private lemma Ioo_mem_nhdsGT_zero {b : ℝ} (hb : 0 < b) : Ioo (0 : ℝ) b ∈ 𝓝[>] (0 : ℝ) := by
  rw [← Ioi_inter_Iio]
  exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hb))

/-- Reduction of the ray limit to the radial profile: for $x, y > 0$,
$r(x, y) = \varphi_r(x / (x + y))$. -/
theorem IsBivariateSlowlyVarying.eq_radialProfile {L r : ℝ → ℝ → ℝ}
    (hL : IsBivariateSlowlyVarying L r) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    r x y = radialProfile r (x / (x + y)) := by
  have hxy : 0 < x + y := add_pos hx hy
  have h := hL.homog (inv_pos.mpr hxy) hx hy
  rw [radialProfile_apply]
  have hx' : (x + y)⁻¹ * x = x / (x + y) := by ring
  have hy' : (x + y)⁻¹ * y = 1 - x / (x + y) := by field_simp [hxy.ne']; ring
  rw [hx', hy'] at h
  exact h.symm

/-- Ray ratio limit expressed via the radial profile:
$\lim_{t \to +\infty} L(t x, t y) / L(t, t) = \varphi_r(x / (x + y))$. -/
theorem IsBivariateSlowlyVarying.tendsto_div_eq_radialProfile {L r : ℝ → ℝ → ℝ}
    (hL : IsBivariateSlowlyVarying L r) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun t : ℝ ↦ L (t * x) (t * y) / L t t) atTop
      (𝓝 (radialProfile r (x / (x + y)))) := by
  simpa only [← hL.eq_radialProfile hx hy] using hL.tendsto_div hx hy

/-- Asymmetry ratio $r(x, y) / r(y, x)$ expressed in terms of `radialProfile` for $x, y > 0$. -/
theorem IsBivariateSlowlyVarying.div_swap_eq_radialRatio {L r : ℝ → ℝ → ℝ}
    (hL : IsBivariateSlowlyVarying L r) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    r x y / r y x =
      radialProfile r (x / (x + y)) / radialProfile r (1 - x / (x + y)) := by
  have hxy : x + y ≠ 0 := (add_pos hx hy).ne'
  have h1 : 1 - x / (x + y) = y / (y + x) := by field_simp [hxy]; ring
  rw [hL.eq_radialProfile hx hy, hL.eq_radialProfile hy hx, h1]

/-- Automatic diagonal normalization: $r(1, 1) = 1$ for any bivariate slowly varying pair
$(L, r)$. -/
theorem IsBivariateSlowlyVarying.diag_limit_one {L r : ℝ → ℝ → ℝ}
    (hL : IsBivariateSlowlyVarying L r) : r 1 1 = 1 := by
  have h1 : Tendsto (fun t : ℝ ↦ L (t * 1) (t * 1) / L t t) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (hL.1.mono fun t ht ↦ by dsimp only; rw [mul_one, div_self ht.ne'])
  exact tendsto_nhds_unique (hL.tendsto_div one_pos one_pos) h1

/-- Normalization along the full positive diagonal: $r(a, a) = 1$ for every $a > 0$. -/
theorem IsBivariateSlowlyVarying.diag_eq_one {L r : ℝ → ℝ → ℝ}
    (hL : IsBivariateSlowlyVarying L r) {a : ℝ} (ha : 0 < a) : r a a = 1 := by
  simpa only [mul_one] using (hL.homog ha one_pos one_pos).trans hL.diag_limit_one

/-- Midpoint normalization of the radial profile: $\varphi_r(1/2) = 1$. -/
theorem IsBivariateSlowlyVarying.radialProfile_half {L r : ℝ → ℝ → ℝ}
    (hL : IsBivariateSlowlyVarying L r) : radialProfile r (1 / 2) = 1 := by
  rw [radialProfile_apply, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  exact hL.diag_eq_one (by norm_num)

/-- Unconditional diagonal slow variation: if `IsBivariateSlowlyVarying L r`, then the diagonal
$t \mapsto L(t, t)$ is slowly varying at $+\infty$. -/
theorem IsBivariateSlowlyVarying.isSlowlyVarying_diag {L r : ℝ → ℝ → ℝ}
    (hL : IsBivariateSlowlyVarying L r) : IsSlowlyVarying (fun t ↦ L t t) := by
  refine ⟨hL.1, fun c hc ↦ ?_⟩
  have hlim := hL.tendsto_div hc hc
  rw [hL.diag_eq_one hc] at hlim
  exact hlim.congr fun t ↦ by dsimp only; rw [mul_comm c t]

/-- Ray slow variation: if $x, y > 0$ and $r(x, y) > 0$, then $t \mapsto L(t x, t y)$ is slowly
varying at $+\infty$. -/
theorem IsBivariateSlowlyVarying.isSlowlyVarying_ray {L r : ℝ → ℝ → ℝ}
    (hL : IsBivariateSlowlyVarying L r) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hr : 0 < r x y) : IsSlowlyVarying (fun t ↦ L (t * x) (t * y)) := by
  have heq : (fun t ↦ L (t * x) (t * y)) ~[atTop] (fun t ↦ r x y * L t t) := by
    rw [isEquivalent_iff_tendsto_one (hL.eventually_ne_zero_diag.mono fun _ ht ↦
      mul_ne_zero hr.ne' ht)]
    have hlim := (hL.tendsto_div hx hy).div_const (r x y)
    rw [div_self hr.ne'] at hlim
    exact hlim.congr fun _ ↦ by dsimp only [Pi.div_apply]; rw [div_div, mul_comm (L _ _) (r x y)]
  exact (hL.isSlowlyVarying_diag.const_mul hr).of_isEquivalent heq

/-- Polynomial dominance along the diagonal: for Borel measurable $t \mapsto L(t, t)$ and
$\varepsilon > 0$, $\lim_{t \to +\infty} t^\varepsilon L(t, t) = +\infty$. -/
theorem IsBivariateSlowlyVarying.tendsto_rpow_mul_diag_atTop {L r : ℝ → ℝ → ℝ}
    (hL : IsBivariateSlowlyVarying L r) (hmeas : Measurable (fun t : ℝ ↦ L t t))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t : ℝ ↦ t ^ ε * L t t) atTop atTop :=
  hL.isSlowlyVarying_diag.tendsto_rpow_mul_atTop hmeas hε

/-- Polynomial decay along the diagonal: for Borel measurable $t \mapsto L(t, t)$ and
$\varepsilon > 0$, $\lim_{t \to +\infty} L(t, t) t^{-\varepsilon} = 0$. -/
theorem IsBivariateSlowlyVarying.tendsto_diag_mul_rpow_neg {L r : ℝ → ℝ → ℝ}
    (hL : IsBivariateSlowlyVarying L r) (hmeas : Measurable (fun t : ℝ ↦ L t t))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t : ℝ ↦ L t t * t ^ (-ε)) atTop (𝓝 0) := by
  have htop : Tendsto (fun t : ℝ ↦ t ^ ε * (L t t)⁻¹) atTop atTop :=
    hL.isSlowlyVarying_diag.inv.tendsto_rpow_mul_atTop hmeas.inv hε
  refine (tendsto_inv_atTop_zero.comp htop).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp only [Function.comp_apply]
  rw [mul_inv, inv_inv, ← Real.rpow_neg ht.le, mul_comm]

/-- Polynomial decay along any positive ray: for Borel measurable $t \mapsto L(t, t)$,
$x, y > 0$, and $\varepsilon > 0$, $\lim_{t \to +\infty} L(t x, t y) t^{-\varepsilon} = 0$. -/
theorem IsBivariateSlowlyVarying.tendsto_ray_mul_rpow_neg {L r : ℝ → ℝ → ℝ}
    (hL : IsBivariateSlowlyVarying L r) (hmeas : Measurable (fun t : ℝ ↦ L t t))
    {x y ε : ℝ} (hx : 0 < x) (hy : 0 < y) (hε : 0 < ε) :
    Tendsto (fun t : ℝ ↦ L (t * x) (t * y) * t ^ (-ε)) atTop (𝓝 0) := by
  have hlim := (hL.tendsto_div hx hy).mul (hL.tendsto_diag_mul_rpow_neg hmeas hε)
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hL.eventually_ne_zero_diag] with t ht
  field_simp [ht]

/-! ### 2. Zero-Side Algebra and Quasi-Symmetric Bivariate Slow Variation -/

/-- Any function converging to a finite strictly positive limit at $0^+$ is slowly varying at
$0^+$. -/
theorem IsSlowlyVaryingAtZero.of_tendsto_nhds {ℓ : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hℓ : Tendsto ℓ (𝓝[>] (0 : ℝ)) (𝓝 a)) : IsSlowlyVaryingAtZero ℓ :=
  isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mpr <|
    IsSlowlyVarying.of_tendsto_nhds ha (hℓ.comp tendsto_inv_atTop_nhdsGT_zero)

/-- Product closure for slowly varying functions at $0^+$. -/
theorem IsSlowlyVaryingAtZero.mul {ℓ₁ ℓ₂ : ℝ → ℝ}
    (h₁ : IsSlowlyVaryingAtZero ℓ₁) (h₂ : IsSlowlyVaryingAtZero ℓ₂) :
    IsSlowlyVaryingAtZero (fun u ↦ ℓ₁ u * ℓ₂ u) :=
  isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mpr <|
    (isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp h₁).mul
      (isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp h₂)

/-- Positive scalar multiple of a slowly varying function at $0^+$. -/
theorem IsSlowlyVaryingAtZero.const_mul {ℓ : ℝ → ℝ} (hℓ : IsSlowlyVaryingAtZero ℓ)
    {a : ℝ} (ha : 0 < a) : IsSlowlyVaryingAtZero (fun u ↦ a * ℓ u) :=
  (isSlowlyVaryingAtZero_const ha).mul hℓ

/-- Reciprocal closure for slowly varying functions at $0^+$. -/
theorem IsSlowlyVaryingAtZero.inv {ℓ : ℝ → ℝ} (hℓ : IsSlowlyVaryingAtZero ℓ) :
    IsSlowlyVaryingAtZero (fun u ↦ (ℓ u)⁻¹) :=
  isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mpr
    (isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp hℓ).inv

/-- Quotient closure for slowly varying functions at $0^+$. -/
theorem IsSlowlyVaryingAtZero.div {ℓ₁ ℓ₂ : ℝ → ℝ}
    (h₁ : IsSlowlyVaryingAtZero ℓ₁) (h₂ : IsSlowlyVaryingAtZero ℓ₂) :
    IsSlowlyVaryingAtZero (fun u ↦ ℓ₁ u / ℓ₂ u) :=
  isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mpr <|
    (isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp h₁).div
      (isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp h₂)

/-- Real power closure for slowly varying functions at $0^+$. -/
theorem IsSlowlyVaryingAtZero.rpow_const {ℓ : ℝ → ℝ} (hℓ : IsSlowlyVaryingAtZero ℓ) (α : ℝ) :
    IsSlowlyVaryingAtZero (fun u ↦ (ℓ u) ^ α) :=
  isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mpr
    ((isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp hℓ).rpow_const α)

/-- A bivariate slowly varying pair $(L, r)$ is quasi-symmetric if the radial profile asymmetry
ratio $w \mapsto \varphi_r(w) / \varphi_r(1 - w)$ is slowly varying at $0^+$. -/
def IsQuasiSymmetricBSV (L : ℝ → ℝ → ℝ) (r : ℝ → ℝ → ℝ) : Prop :=
  IsBivariateSlowlyVarying L r ∧
    IsSlowlyVaryingAtZero (fun w ↦ radialProfile r w / radialProfile r (1 - w))

/-- Characterization of `IsQuasiSymmetricBSV L r` by bivariate slow variation and slow variation at
$0^+$ of the radial profile asymmetry ratio. -/
lemma isQuasiSymmetricBSV_iff {L r : ℝ → ℝ → ℝ} :
    IsQuasiSymmetricBSV L r ↔
      IsBivariateSlowlyVarying L r ∧
        IsSlowlyVaryingAtZero (fun w ↦ radialProfile r w / radialProfile r (1 - w)) := Iff.rfl

/-- Definitional unfolding of `IsQuasiSymmetricBSV L r`. -/
lemma isQuasiSymmetricBSV_def (L r : ℝ → ℝ → ℝ) :
    IsQuasiSymmetricBSV L r =
      (IsBivariateSlowlyVarying L r ∧
        IsSlowlyVaryingAtZero (fun w ↦ radialProfile r w / radialProfile r (1 - w))) := (rfl)

/-- Extracting `IsBivariateSlowlyVarying L r` from `IsQuasiSymmetricBSV L r`. -/
lemma IsQuasiSymmetricBSV.isBivariateSlowlyVarying {L r : ℝ → ℝ → ℝ}
    (hL : IsQuasiSymmetricBSV L r) : IsBivariateSlowlyVarying L r := hL.1

/-- Extracting slow variation at $0^+$ of the radial profile ratio from
`IsQuasiSymmetricBSV L r`. -/
lemma IsQuasiSymmetricBSV.isSlowlyVaryingAtZero_radialRatio {L r : ℝ → ℝ → ℝ}
    (hL : IsQuasiSymmetricBSV L r) :
    IsSlowlyVaryingAtZero (fun w ↦ radialProfile r w / radialProfile r (1 - w)) := hL.2

/-- Boundary symmetry at $w = 1$: if $w \mapsto \varphi_r(w) / \varphi_r(1 - w)$ is slowly
varying at $0^+$, then the reflected ratio $u \mapsto \varphi_r(1 - u) / \varphi_r(u)$ is also
slowly varying at $0^+$. -/
theorem isSlowlyVaryingAtZero_inv_radialRatio {r : ℝ → ℝ → ℝ}
    (hr : IsSlowlyVaryingAtZero (fun w ↦ radialProfile r w / radialProfile r (1 - w))) :
    IsSlowlyVaryingAtZero (fun u ↦ radialProfile r (1 - u) / radialProfile r u) := by
  simpa only [inv_div] using hr.inv

/-- Boundary symmetry at $w = 1$ for a quasi-symmetric bivariate slowly varying pair $(L, r)$. -/
theorem IsQuasiSymmetricBSV.isSlowlyVaryingAtZero_inv_radialRatio {L r : ℝ → ℝ → ℝ}
    (hL : IsQuasiSymmetricBSV L r) :
    IsSlowlyVaryingAtZero (fun u ↦ radialProfile r (1 - u) / radialProfile r u) :=
  Asymptotics.isSlowlyVaryingAtZero_inv_radialRatio hL.2

/-- Strict positivity of the radial profile on $(0, 1)$ ensures positivity of both radial
profile ratios throughout $(0, 1)$. -/
lemma radialProfile_ratio_pos_of_mem_Ioo {r : ℝ → ℝ → ℝ}
    (hpos : ∀ w ∈ Ioo (0 : ℝ) 1, 0 < radialProfile r w) {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    0 < radialProfile r w / radialProfile r (1 - w) ∧
      0 < radialProfile r (1 - w) / radialProfile r w :=
  have hw1 : 1 - w ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hw.2, sub_lt_self 1 hw.1⟩
  ⟨div_pos (hpos w hw) (hpos (1 - w) hw1), div_pos (hpos (1 - w) hw1) (hpos w hw)⟩

private lemma tendsto_one_sub_nhdsLT_one_nhdsGT_zero :
    Tendsto (fun w : ℝ ↦ 1 - w) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_mem_nhdsWithin.mono fun _ hw ↦ sub_pos.mpr hw⟩
  simpa only [id_eq, sub_self] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_id : Tendsto id (𝓝 (1 : ℝ)) (𝓝 1))).mono_left nhdsWithin_le_nhds

/-- Direct left-limit formulation of boundary symmetry at $w = 1$: for every $c > 0$,
$\lim_{w \to 1^-} Q_r(1 - c(1 - w)) / Q_r(w) = 1$, where
$Q_r(w) = \varphi_r(w) / \varphi_r(1 - w)$. -/
theorem IsQuasiSymmetricBSV.tendsto_radialRatio_nhdsLT_one {L r : ℝ → ℝ → ℝ}
    (hL : IsQuasiSymmetricBSV L r) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun w : ℝ ↦
      (radialProfile r (1 - c * (1 - w)) / radialProfile r (c * (1 - w))) /
        (radialProfile r w / radialProfile r (1 - w))) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  have hlim := (hL.isSlowlyVaryingAtZero_inv_radialRatio.tendsto_div hc).comp
    tendsto_one_sub_nhdsLT_one_nhdsGT_zero
  exact hlim.congr fun w ↦ by simp only [Function.comp_apply, sub_sub_cancel]

/-- Replacing the ray limit by an agreeing function on $(0, \infty)^2$ preserves
`IsQuasiSymmetricBSV`. -/
theorem IsQuasiSymmetricBSV.congr_r {L r₁ r₂ : ℝ → ℝ → ℝ}
    (hL : IsQuasiSymmetricBSV L r₁) (heq : ∀ x > 0, ∀ y > 0, r₁ x y = r₂ x y) :
    IsQuasiSymmetricBSV L r₂ := by
  refine ⟨hL.1.congr_r heq, hL.2.congr ?_⟩
  filter_upwards [Ioo_mem_nhdsGT_zero zero_lt_one] with w hw
  have hw1 : 0 < 1 - w := sub_pos.mpr hw.2
  simp only [radialProfile_apply, sub_sub_cancel]
  rw [heq w hw.1 (1 - w) hw1, heq (1 - w) hw1 w hw.1]

/-- Coordinate-swap symmetry for bivariate slow variation. -/
theorem IsBivariateSlowlyVarying.swap {L r : ℝ → ℝ → ℝ}
    (hL : IsBivariateSlowlyVarying L r) :
    IsBivariateSlowlyVarying (fun x y ↦ L y x) (fun x y ↦ r y x) :=
  ⟨hL.1, fun _ hx _ hy ↦ hL.tendsto_div hy hx, fun _ ha _ hx _ hy ↦ hL.homog ha hy hx⟩

/-- Coordinate-swap symmetry for quasi-symmetric bivariate slow variation. -/
theorem IsQuasiSymmetricBSV.swap {L r : ℝ → ℝ → ℝ} (hL : IsQuasiSymmetricBSV L r) :
    IsQuasiSymmetricBSV (fun x y ↦ L y x) (fun x y ↦ r y x) := by
  refine ⟨hL.1.swap, ?_⟩
  simpa only [radialProfile_apply, sub_sub_cancel] using hL.isSlowlyVaryingAtZero_inv_radialRatio

/-- Product closure for bivariate slow variation. -/
theorem IsBivariateSlowlyVarying.mul {L₁ L₂ r₁ r₂ : ℝ → ℝ → ℝ}
    (h₁ : IsBivariateSlowlyVarying L₁ r₁) (h₂ : IsBivariateSlowlyVarying L₂ r₂) :
    IsBivariateSlowlyVarying (fun x y ↦ L₁ x y * L₂ x y) (fun x y ↦ r₁ x y * r₂ x y) := by
  refine ⟨(h₁.1.and h₂.1).mono fun _ ⟨ht₁, ht₂⟩ ↦ mul_pos ht₁ ht₂, fun x hx y hy ↦ ?_,
    fun a ha x hx y hy ↦ ?_⟩
  · exact ((h₁.tendsto_div hx hy).mul (h₂.tendsto_div hx hy)).congr fun t ↦
      (mul_div_mul_comm _ _ _ _).symm
  · dsimp only; rw [h₁.homog ha hx hy, h₂.homog ha hx hy]

/-- Product closure for quasi-symmetric bivariate slow variation. -/
theorem IsQuasiSymmetricBSV.mul {L₁ L₂ r₁ r₂ : ℝ → ℝ → ℝ}
    (h₁ : IsQuasiSymmetricBSV L₁ r₁) (h₂ : IsQuasiSymmetricBSV L₂ r₂) :
    IsQuasiSymmetricBSV (fun x y ↦ L₁ x y * L₂ x y) (fun x y ↦ r₁ x y * r₂ x y) := by
  refine ⟨h₁.1.mul h₂.1, ?_⟩
  simpa only [radialProfile_apply, mul_div_mul_comm] using h₁.2.mul h₂.2

/-- Positive scalar multiple preserves bivariate slow variation with the same ray limit. -/
theorem IsBivariateSlowlyVarying.const_mul {L r : ℝ → ℝ → ℝ}
    (hL : IsBivariateSlowlyVarying L r) {c : ℝ} (hc : 0 < c) :
    IsBivariateSlowlyVarying (fun x y ↦ c * L x y) r := by
  refine ⟨hL.1.mono fun _ ht ↦ mul_pos hc ht, fun x hx y hy ↦ ?_, hL.2.2⟩
  exact (hL.tendsto_div hx hy).congr fun t ↦ by dsimp only; rw [mul_div_mul_left _ _ hc.ne']

/-- Positive scalar multiple preserves quasi-symmetric bivariate slow variation. -/
theorem IsQuasiSymmetricBSV.const_mul {L r : ℝ → ℝ → ℝ}
    (hL : IsQuasiSymmetricBSV L r) {c : ℝ} (hc : 0 < c) :
    IsQuasiSymmetricBSV (fun x y ↦ c * L x y) r :=
  ⟨hL.1.const_mul hc, hL.2⟩

/-- Real power closure for bivariate slow variation when $r > 0$ on $(0, \infty)^2$. -/
theorem IsBivariateSlowlyVarying.rpow_const {L r : ℝ → ℝ → ℝ}
    (hL : IsBivariateSlowlyVarying L r) (hr_pos : ∀ x > 0, ∀ y > 0, 0 < r x y) (α : ℝ) :
    IsBivariateSlowlyVarying (fun x y ↦ (L x y) ^ α) (fun x y ↦ (r x y) ^ α) := by
  refine ⟨hL.1.mono fun _ ht ↦ Real.rpow_pos_of_pos ht α, fun x hx y hy ↦ ?_,
    fun a ha x hx y hy ↦ ?_⟩
  · have hlim := (hL.tendsto_div hx hy).rpow_const (p := α) (Or.inl (hr_pos x hx y hy).ne')
    refine hlim.congr' ?_
    filter_upwards [hL.1, (hL.tendsto_div hx hy).eventually (lt_mem_nhds (hr_pos x hx y hy))] with
      t ht hdiv
    have hnum : 0 < L (t * x) (t * y) := (div_pos_iff_of_pos_right ht).mp hdiv
    exact Real.div_rpow hnum.le ht.le α
  · dsimp only; rw [hL.homog ha hx hy]

/-- Real power closure for quasi-symmetric bivariate slow variation when $r > 0$ on
$(0, \infty)^2$. -/
theorem IsQuasiSymmetricBSV.rpow_const {L r : ℝ → ℝ → ℝ}
    (hL : IsQuasiSymmetricBSV L r) (hr_pos : ∀ x > 0, ∀ y > 0, 0 < r x y) (α : ℝ) :
    IsQuasiSymmetricBSV (fun x y ↦ (L x y) ^ α) (fun x y ↦ (r x y) ^ α) := by
  refine ⟨hL.1.rpow_const hr_pos α, (hL.2.rpow_const α).congr ?_⟩
  filter_upwards [Ioo_mem_nhdsGT_zero zero_lt_one] with w hw
  have hw1 : 0 < 1 - w := sub_pos.mpr hw.2
  simp only [radialProfile_apply, sub_sub_cancel]
  exact Real.div_rpow (hr_pos w hw.1 (1 - w) hw1).le (hr_pos (1 - w) hw1 w hw.1).le α

/-- Lifting a univariate slowly varying function $g$ via $(x, y) \mapsto g(x)$ produces a
quasi-symmetric bivariate slowly varying function with unit ray limit. -/
theorem IsSlowlyVarying.isQuasiSymmetricBSV_fst {g : ℝ → ℝ} (hg : IsSlowlyVarying g) :
    IsQuasiSymmetricBSV (fun x _ ↦ g x) (fun _ _ ↦ 1) := by
  refine ⟨⟨hg.1, fun x hx _ _ ↦ ?_, fun _ _ _ _ _ _ ↦ rfl⟩, ?_⟩
  · simpa only [mul_comm _ x] using hg.tendsto_div hx
  · simpa only [radialProfile_apply, div_one] using isSlowlyVaryingAtZero_const one_pos

/-- Lifting a univariate slowly varying function $g$ via $(x, y) \mapsto g(y)$ produces a
quasi-symmetric bivariate slowly varying function with unit ray limit. -/
theorem IsSlowlyVarying.isQuasiSymmetricBSV_snd {g : ℝ → ℝ} (hg : IsSlowlyVarying g) :
    IsQuasiSymmetricBSV (fun _ y ↦ g y) (fun _ _ ↦ 1) :=
  hg.isQuasiSymmetricBSV_fst.swap

/-- Lifting a univariate slowly varying function $g$ via $(x, y) \mapsto g(x + y)$ produces a
quasi-symmetric bivariate slowly varying function with unit ray limit. -/
theorem IsSlowlyVarying.isQuasiSymmetricBSV_add {g : ℝ → ℝ} (hg : IsSlowlyVarying g) :
    IsQuasiSymmetricBSV (fun x y ↦ g (x + y)) (fun _ _ ↦ 1) := by
  have h2 : Tendsto (fun t : ℝ ↦ 2 * t) atTop atTop := tendsto_id.const_mul_atTop two_pos
  refine ⟨⟨(h2.eventually hg.1).mono fun t ht ↦ by dsimp only; rwa [← two_mul],
    fun x hx y hy ↦ ?_, fun _ _ _ _ _ _ ↦ rfl⟩, ?_⟩
  · have hlim := (hg.tendsto_div (div_pos (add_pos hx hy) two_pos)).comp h2
    refine hlim.congr fun t ↦ ?_
    dsimp only [Function.comp_apply]
    rw [show (x + y) / 2 * (2 * t) = t * x + t * y by ring, two_mul]
  · simpa only [radialProfile_apply, div_one] using isSlowlyVaryingAtZero_const one_pos

/-- Multiplying a bivariate slowly varying function by $g(x + y)$ for $g \in \mathrm{SV}$
preserves bivariate slow variation with the same ray limit. -/
theorem IsBivariateSlowlyVarying.mul_sv_add {L r : ℝ → ℝ → ℝ}
    (hL : IsBivariateSlowlyVarying L r) {g : ℝ → ℝ} (hg : IsSlowlyVarying g) :
    IsBivariateSlowlyVarying (fun x y ↦ g (x + y) * L x y) r :=
  (hg.isQuasiSymmetricBSV_add.1.mul hL).congr_r fun _ _ _ _ ↦ one_mul _

/-- Multiplying a quasi-symmetric bivariate slowly varying function by $g(x + y)$ for
$g \in \mathrm{SV}$ preserves quasi-symmetry with the same ray limit. -/
theorem IsQuasiSymmetricBSV.mul_sv_add {L r : ℝ → ℝ → ℝ}
    (hL : IsQuasiSymmetricBSV L r) {g : ℝ → ℝ} (hg : IsSlowlyVarying g) :
    IsQuasiSymmetricBSV (fun x y ↦ g (x + y) * L x y) r :=
  (hg.isQuasiSymmetricBSV_add.mul hL).congr_r fun _ _ _ _ ↦ one_mul _

/-- Any symmetric bivariate slowly varying pair whose radial profile is strictly positive on
$(0, 1)$ is quasi-symmetric. -/
theorem IsBivariateSlowlyVarying.isQuasiSymmetricBSV_of_symm {L r : ℝ → ℝ → ℝ}
    (hL : IsBivariateSlowlyVarying L r) (hsymm : ∀ x > 0, ∀ y > 0, r x y = r y x)
    (hpos : ∀ w ∈ Ioo (0 : ℝ) 1, 0 < radialProfile r w) :
    IsQuasiSymmetricBSV L r := by
  refine ⟨hL, (isSlowlyVaryingAtZero_const one_pos).congr ?_⟩
  filter_upwards [Ioo_mem_nhdsGT_zero zero_lt_one] with w hw
  have h0 : 0 < radialProfile r w := hpos w hw
  have h1 : radialProfile r (1 - w) = radialProfile r w := by
    simp only [radialProfile_apply, sub_sub_cancel]
    exact hsymm (1 - w) (sub_pos.mpr hw.2) w hw.1
  rw [h1, div_self h0.ne']

/-! ### 3. Positive Benchmarks and Negative Sharpness Witnesses -/

/-- Positive constant functions are bivariate slowly varying with constant limit $1$. -/
theorem isBivariateSlowlyVarying_const {c : ℝ} (hc : 0 < c) :
    IsBivariateSlowlyVarying (fun _ _ ↦ c) (fun _ _ ↦ 1) :=
  ⟨Eventually.of_forall fun _ ↦ hc,
    fun _ _ _ _ ↦ by simpa only [div_self hc.ne'] using tendsto_const_nhds,
    fun _ _ _ _ _ _ ↦ rfl⟩

/-- Positive constant functions are quasi-symmetric bivariate slowly varying. -/
theorem isQuasiSymmetricBSV_const {c : ℝ} (hc : 0 < c) :
    IsQuasiSymmetricBSV (fun _ _ ↦ c) (fun _ _ ↦ 1) :=
  ⟨isBivariateSlowlyVarying_const hc,
    by simpa only [radialProfile_apply, div_one] using isSlowlyVaryingAtZero_const one_pos⟩

/-- The constant function $1$ is bivariate slowly varying. -/
theorem isBivariateSlowlyVarying_one :
    IsBivariateSlowlyVarying (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ 1) :=
  isBivariateSlowlyVarying_const one_pos

/-- The constant function $1$ is quasi-symmetric bivariate slowly varying. -/
theorem isQuasiSymmetricBSV_one :
    IsQuasiSymmetricBSV (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ 1) :=
  isQuasiSymmetricBSV_const one_pos

/-- Survival-Clayton / logistic-type $0$-homogeneous kernel
$L(x, y) = (x^2 + y^2)^{-1/2} (x y)^{1/2}$. -/
noncomputable def survivalClaytonBSV (x y : ℝ) : ℝ :=
  (x ^ 2 + y ^ 2) ^ (-(1 / 2 : ℝ)) * (x * y) ^ (1 / 2 : ℝ)

/-- Definitional unfolding of `survivalClaytonBSV`. -/
lemma survivalClaytonBSV_def :
    survivalClaytonBSV = fun x y : ℝ ↦
      (x ^ 2 + y ^ 2) ^ (-(1 / 2 : ℝ)) * (x * y) ^ (1 / 2 : ℝ) := (rfl)

/-- Evaluation formula for `survivalClaytonBSV x y`. -/
@[simp, grind =]
lemma survivalClaytonBSV_apply (x y : ℝ) :
    survivalClaytonBSV x y = (x ^ 2 + y ^ 2) ^ (-(1 / 2 : ℝ)) * (x * y) ^ (1 / 2 : ℝ) := (rfl)

/-- Normalized ray limit $r(x, y) = \sqrt{2}\,(x^2 + y^2)^{-1/2} (x y)^{1/2}$ of
`survivalClaytonBSV`. -/
noncomputable def survivalClaytonLimit (x y : ℝ) : ℝ :=
  Real.sqrt 2 * survivalClaytonBSV x y

/-- Definitional unfolding of `survivalClaytonLimit`. -/
lemma survivalClaytonLimit_def :
    survivalClaytonLimit = fun x y : ℝ ↦ Real.sqrt 2 * survivalClaytonBSV x y := (rfl)

/-- Evaluation formula for `survivalClaytonLimit x y`. -/
@[simp, grind =]
lemma survivalClaytonLimit_apply (x y : ℝ) :
    survivalClaytonLimit x y = Real.sqrt 2 * survivalClaytonBSV x y := (rfl)

/-- Zero-order homogeneity of `survivalClaytonBSV` on $(0, \infty)^2$. -/
lemma survivalClaytonBSV_homog {a x y : ℝ} (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) :
    survivalClaytonBSV (a * x) (a * y) = survivalClaytonBSV x y := by
  simp only [survivalClaytonBSV_apply]
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hsq : (a * x) ^ 2 + (a * y) ^ 2 = a ^ 2 * (x ^ 2 + y ^ 2) := by ring
  have hpr : (a * x) * (a * y) = a ^ 2 * (x * y) := by ring
  rw [hsq, hpr, Real.mul_rpow ha2.le (by positivity), Real.mul_rpow ha2.le (mul_pos hx hy).le]
  calc ((a ^ 2) ^ (-(1 / 2 : ℝ)) * (x ^ 2 + y ^ 2) ^ (-(1 / 2 : ℝ))) *
        ((a ^ 2) ^ (1 / 2 : ℝ) * (x * y) ^ (1 / 2 : ℝ))
      = ((a ^ 2) ^ (-(1 / 2 : ℝ)) * (a ^ 2) ^ (1 / 2 : ℝ)) *
          ((x ^ 2 + y ^ 2) ^ (-(1 / 2 : ℝ)) * (x * y) ^ (1 / 2 : ℝ)) := by ring
    _ = (x ^ 2 + y ^ 2) ^ (-(1 / 2 : ℝ)) * (x * y) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add ha2, neg_add_cancel, Real.rpow_zero, one_mul]

/-- Diagonal evaluation of `survivalClaytonBSV` for $t > 0$: $L(t, t) = (\sqrt{2})^{-1}$. -/
lemma survivalClaytonBSV_diag {t : ℝ} (ht : 0 < t) :
    survivalClaytonBSV t t = (Real.sqrt 2)⁻¹ := by
  have h := survivalClaytonBSV_homog ht one_pos one_pos
  rw [mul_one] at h
  rw [h, survivalClaytonBSV_apply]
  norm_num [Real.sqrt_eq_rpow, Real.rpow_neg]

/-- Strict positivity of `survivalClaytonBSV` on $(0, \infty)^2$. -/
lemma survivalClaytonBSV_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < survivalClaytonBSV x y :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (mul_pos hx hy) _)

/-- Strict positivity of `survivalClaytonLimit` on $(0, \infty)^2$. -/
lemma survivalClaytonLimit_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < survivalClaytonLimit x y :=
  mul_pos (Real.sqrt_pos.mpr two_pos) (survivalClaytonBSV_pos hx hy)

/-- The Survival-Clayton / logistic-type kernel `(x^2 + y^2)^(-1/2) * (x*y)^(1/2)` is bivariate
slowly varying with ray limit `survivalClaytonLimit`. -/
theorem isBivariateSlowlyVarying_survivalClayton :
    IsBivariateSlowlyVarying survivalClaytonBSV survivalClaytonLimit := by
  refine ⟨(eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_, fun x hx y hy ↦ ?_,
    fun a ha x hx y hy ↦ ?_⟩
  · rw [survivalClaytonBSV_diag ht]
    exact inv_pos.mpr (Real.sqrt_pos.mpr two_pos)
  · refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    dsimp only
    rw [survivalClaytonBSV_homog ht hx hy, survivalClaytonBSV_diag ht, div_inv_eq_mul, mul_comm,
      survivalClaytonLimit_apply]
  · simp only [survivalClaytonLimit_apply, survivalClaytonBSV_homog ha hx hy]

/-- The Survival-Clayton / logistic-type kernel is quasi-symmetric bivariate slowly varying. -/
theorem isQuasiSymmetricBSV_survivalClayton :
    IsQuasiSymmetricBSV survivalClaytonBSV survivalClaytonLimit := by
  refine isBivariateSlowlyVarying_survivalClayton.isQuasiSymmetricBSV_of_symm
    (fun x _ y _ ↦ ?_) (fun w hw ↦ survivalClaytonLimit_pos hw.1 (sub_pos.mpr hw.2))
  simp only [survivalClaytonLimit_apply, survivalClaytonBSV_apply, add_comm (x ^ 2) (y ^ 2),
    mul_comm x y]

/-- Log-modulated Survival-Clayton benchmark $(x, y) \mapsto \log(x + y) (x^2 + y^2)^{-1/2}
(x y)^{1/2}$, which is quasi-symmetric bivariate slowly varying with unbounded measurable
diagonal. -/
theorem isQuasiSymmetricBSV_log_mul_survivalClayton :
    IsQuasiSymmetricBSV (fun x y ↦ Real.log (x + y) * survivalClaytonBSV x y)
      survivalClaytonLimit :=
  isQuasiSymmetricBSV_survivalClayton.mul_sv_add isSlowlyVarying_log

/-- Asymmetric $0$-homogeneous logarithmic kernel
$(x, y) \mapsto (1 + \log(1 + y / x)) / (1 + \log 2)$. -/
noncomputable def asymLogBSV (x y : ℝ) : ℝ :=
  (1 + Real.log (1 + y / x)) / (1 + Real.log 2)

/-- Definitional unfolding of `asymLogBSV`. -/
lemma asymLogBSV_def :
    asymLogBSV = fun x y : ℝ ↦ (1 + Real.log (1 + y / x)) / (1 + Real.log 2) := (rfl)

/-- Evaluation formula for `asymLogBSV x y`. -/
@[simp, grind =]
lemma asymLogBSV_apply (x y : ℝ) :
    asymLogBSV x y = (1 + Real.log (1 + y / x)) / (1 + Real.log 2) := (rfl)

private lemma asymLogBSV_homog {a x y : ℝ} (ha : 0 < a) :
    asymLogBSV (a * x) (a * y) = asymLogBSV x y := by
  simp only [asymLogBSV_apply, mul_div_mul_left _ _ ha.ne']

private lemma one_add_log_two_pos : 0 < 1 + Real.log 2 :=
  add_pos zero_lt_one (Real.log_pos one_lt_two)

/-- `asymLogBSV` is bivariate slowly varying with itself as ray limit. -/
theorem isBivariateSlowlyVarying_asymLogBSV :
    IsBivariateSlowlyVarying asymLogBSV asymLogBSV := by
  refine ⟨(eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_, fun _ _ _ _ ↦ ?_,
    fun _ ha _ _ _ _ ↦ asymLogBSV_homog ha⟩
  · simp only [asymLogBSV_apply, div_self ht.ne', one_add_one_eq_two,
      div_self one_add_log_two_pos.ne', zero_lt_one]
  · refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    have hdiag : asymLogBSV t t = 1 := by
      simp only [asymLogBSV_apply, div_self ht.ne', one_add_one_eq_two,
        div_self one_add_log_two_pos.ne']
    dsimp only
    rw [hdiag, div_one, asymLogBSV_homog ht]

/-- `asymLogBSV` is a genuinely asymmetric quasi-symmetric bivariate slowly varying function whose
radial profile ratio diverges slowly like $\log(w^{-1})$ as $w \to 0^+$. -/
theorem isQuasiSymmetricBSV_asymLogBSV :
    IsQuasiSymmetricBSV asymLogBSV asymLogBSV := by
  refine ⟨isBivariateSlowlyVarying_asymLogBSV, ?_⟩
  have h1 : IsSlowlyVaryingAtZero (fun w : ℝ ↦ 1 + Real.log w⁻¹) :=
    isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mpr <| by
      simpa only [inv_inv] using (isSlowlyVarying_const zero_lt_one).add isSlowlyVarying_log
  have h2 : IsSlowlyVaryingAtZero (fun w : ℝ ↦ 1 + Real.log (1 - w)⁻¹) := by
    refine IsSlowlyVaryingAtZero.of_tendsto_nhds zero_lt_one ?_
    have hcont : ContinuousAt (fun w : ℝ ↦ 1 + Real.log (1 - w)⁻¹) 0 := by
      refine continuousAt_const.add (Real.continuousAt_log ?_ |>.comp
        ((continuousAt_const.sub continuousAt_id).inv₀ ?_)) <;> norm_num
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine (h1.div h2).congr ?_
  filter_upwards [Ioo_mem_nhdsGT_zero zero_lt_one] with w hw
  have hw1 : 0 < 1 - w := sub_pos.mpr hw.2
  have eq1 : 1 + (1 - w) / w = w⁻¹ := by field_simp [hw.1.ne']; ring
  have eq2 : 1 + w / (1 - w) = (1 - w)⁻¹ := by field_simp [hw1.ne']; ring
  simp only [radialProfile_apply, asymLogBSV_apply, sub_sub_cancel, eq1, eq2]
  field_simp [one_add_log_two_pos.ne']

/-- `asymLogBSV` is genuinely asymmetric: $r(1, 3) \ne r(3, 1)$. -/
theorem asymLogBSV_ne_swap : asymLogBSV 1 3 ≠ asymLogBSV 3 1 := by
  simp only [asymLogBSV_apply]
  have hlt : Real.log (1 + 1 / 3) < Real.log (1 + 3 / 1) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  exact ne_of_gt <| div_lt_div_of_pos_right (by linarith) one_add_log_two_pos

/-- Linear-ratio $0$-homogeneous kernel $L(x, y) = 2 x / (x + y)$, which is bivariate slowly
varying yet fails quasi-symmetry. -/
noncomputable def linearRatioBSV (x y : ℝ) : ℝ := 2 * x / (x + y)

/-- Definitional unfolding of `linearRatioBSV`. -/
lemma linearRatioBSV_def :
    linearRatioBSV = fun x y : ℝ ↦ 2 * x / (x + y) := (rfl)

/-- Evaluation formula for `linearRatioBSV x y`. -/
@[simp, grind =]
lemma linearRatioBSV_apply (x y : ℝ) :
    linearRatioBSV x y = 2 * x / (x + y) := (rfl)

private lemma linearRatioBSV_homog {a x y : ℝ} (ha : 0 < a) :
    linearRatioBSV (a * x) (a * y) = linearRatioBSV x y := by
  simp only [linearRatioBSV_apply]
  rw [← mul_add a x y]
  field_simp [ha.ne']

/-- `linearRatioBSV` is bivariate slowly varying with itself as ray limit. -/
theorem isBivariateSlowlyVarying_linearRatioBSV :
    IsBivariateSlowlyVarying linearRatioBSV linearRatioBSV := by
  refine ⟨(eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_, fun _ _ _ _ ↦ ?_,
    fun _ ha _ _ _ _ ↦ linearRatioBSV_homog ha⟩
  · have hdiag : linearRatioBSV t t = 1 := by
      simp only [linearRatioBSV_apply, ← two_mul, div_self (mul_pos two_pos ht).ne']
    rw [hdiag]; exact zero_lt_one
  · refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    have hdiag : linearRatioBSV t t = 1 := by
      simp only [linearRatioBSV_apply, ← two_mul, div_self (mul_pos two_pos ht).ne']
    dsimp only
    rw [hdiag, div_one, linearRatioBSV_homog ht]

/-- `linearRatioBSV` is not quasi-symmetric: its radial profile ratio $w / (1 - w)$ has regular
variation index $1$ rather than $0$ at $0^+$. -/
theorem not_isQuasiSymmetricBSV_linearRatioBSV :
    ¬ IsQuasiSymmetricBSV linearRatioBSV linearRatioBSV := by
  intro hqs
  have h2 := hqs.2.tendsto_div two_pos
  have hlim : Tendsto (fun u : ℝ ↦ 2 * (1 - u) / (1 - 2 * u)) (𝓝[>] (0 : ℝ)) (𝓝 2) := by
    have hcont : ContinuousAt (fun u : ℝ ↦ 2 * (1 - u) / (1 - 2 * u)) 0 :=
      ((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (by norm_num))
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have heq : (fun u : ℝ ↦ (radialProfile linearRatioBSV (2 * u) /
      radialProfile linearRatioBSV (1 - 2 * u)) /
      (radialProfile linearRatioBSV u / radialProfile linearRatioBSV (1 - u)))
      =ᶠ[𝓝[>] (0 : ℝ)] (fun u : ℝ ↦ 2 * (1 - u) / (1 - 2 * u)) := by
    filter_upwards [Ioo_mem_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
    have hu_pos : 0 < u := hu.1
    have h1u : 1 - u ≠ 0 := by linarith [hu.2]
    have h12u : 1 - 2 * u ≠ 0 := by linarith [hu.2]
    simp only [radialProfile_apply, linearRatioBSV_apply, sub_sub_cancel, add_sub_cancel,
      show 2 * u + (1 - 2 * u) = 1 by ring, show (1 - 2 * u) + 2 * u = 1 by ring,
      show (1 - u) + u = 1 by ring, div_one]
    field_simp [hu_pos.ne', h1u, h12u]
  have h12 := tendsto_nhds_unique (h2.congr' heq) hlim
  norm_num at h12

/-- The exponential kernel $(x, y) \mapsto \mathrm{e}^{x + y}$ is not bivariate slowly varying for
any limit function $r$. -/
theorem not_isBivariateSlowlyVarying_exp (r : ℝ → ℝ → ℝ) :
    ¬ IsBivariateSlowlyVarying (fun x y ↦ Real.exp (x + y)) r := by
  intro h
  have hdiag : Tendsto (fun t : ℝ ↦ Real.exp (2 * t + 2 * t) / Real.exp (t + t)) atTop (𝓝 1) :=
    h.isSlowlyVarying_diag.tendsto_div two_pos
  have heq : (fun t : ℝ ↦ Real.exp (2 * t + 2 * t) / Real.exp (t + t)) =
      fun t : ℝ ↦ Real.exp (2 * t) := by
    ext t; rw [← Real.exp_sub]; congr 1; ring
  have htop : Tendsto (fun t : ℝ ↦ Real.exp (2 * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop two_pos)
  exact not_tendsto_nhds_of_tendsto_atTop htop 1 (heq ▸ hdiag)

/-- The exponential kernel $(x, y) \mapsto \mathrm{e}^{x + y}$ is not quasi-symmetric bivariate
slowly varying for any limit function $r$. -/
theorem not_isQuasiSymmetricBSV_exp (r : ℝ → ℝ → ℝ) :
    ¬ IsQuasiSymmetricBSV (fun x y ↦ Real.exp (x + y)) r :=
  fun h ↦ not_isBivariateSlowlyVarying_exp r h.1

/-- Existence of a bivariate slowly varying pair. -/
theorem exists_isBivariateSlowlyVarying :
    ∃ L r : ℝ → ℝ → ℝ, IsBivariateSlowlyVarying L r :=
  ⟨survivalClaytonBSV, survivalClaytonLimit, isBivariateSlowlyVarying_survivalClayton⟩

/-- Existence of a function that is not bivariate slowly varying for any ray limit. -/
theorem exists_not_isBivariateSlowlyVarying :
    ∃ L : ℝ → ℝ → ℝ, ∀ r : ℝ → ℝ → ℝ, ¬ IsBivariateSlowlyVarying L r :=
  ⟨fun x y ↦ Real.exp (x + y), not_isBivariateSlowlyVarying_exp⟩

/-- Existence of a quasi-symmetric bivariate slowly varying pair. -/
theorem exists_isQuasiSymmetricBSV :
    ∃ L r : ℝ → ℝ → ℝ, IsQuasiSymmetricBSV L r :=
  ⟨_, _, isQuasiSymmetricBSV_log_mul_survivalClayton⟩

/-- Existence of a bivariate slowly varying pair that is not quasi-symmetric. -/
theorem exists_isBivariateSlowlyVarying_not_isQuasiSymmetricBSV :
    ∃ L r : ℝ → ℝ → ℝ, IsBivariateSlowlyVarying L r ∧ ¬ IsQuasiSymmetricBSV L r :=
  ⟨linearRatioBSV, linearRatioBSV, isBivariateSlowlyVarying_linearRatioBSV,
    not_isQuasiSymmetricBSV_linearRatioBSV⟩

end Asymptotics
