module

public import PaperLib.NumberTheory.LSeries.LambertSeries.LogarithmicReciprocity
public import Mathlib.Analysis.RCLike.Sqrt

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.Complex.Sqrt

/-!
# Hyperbolic Bose--Einstein Lambert Series and Ramanujan--Koshliakov Transformations

This module develops the one-dimensional hyperbolic Bose--Einstein Lambert series
$H(x, y; w) = \sum_{n=1}^{\infty} \frac{1}{\sqrt{x^2 n^2 + w^2}
(e^{2\pi y \sqrt{x^2 n^2 + w^2}} - 1)}$ over $\mathbb{C}$ (using `Complex.sqrt`) and its real
counterpart $H_{\mathbb{R}}(x, y; w)$ over $\mathbb{R}$, establishes absolute convergence and
$O(n^{-3})$ summability of the radical-difference series, proves the Ramanujan--Koshliakov
hyperbolic Bose--Einstein transformation via Mittag-Leffler regularization, and verifies automatic
denominator nonvanishing in natural complex and real regimes.

## Main definitions

* `PaperLib.Complex.hyperbolicLambertTerm`: the $n$-th complex hyperbolic Bose--Einstein Lambert
  summand.
* `PaperLib.Complex.hyperbolicLambert`: the complex one-dimensional hyperbolic Bose--Einstein
  Lambert series $H(x, y; w)$.
* `PaperLib.Real.hyperbolicLambertTerm`: the $n$-th real hyperbolic Bose--Einstein Lambert summand.
* `PaperLib.Real.hyperbolicLambert`: the real one-dimensional hyperbolic Bose--Einstein Lambert
  series $H_{\mathbb{R}}(x, y; w)$.

## Main results

* `PaperLib.Complex.hyperbolicLambert_zero_right`,
  `PaperLib.Complex.summable_hyperbolicLambertTerm`,
  `PaperLib.Complex.summable_inv_sqrt_sub_inv_sqrt`,
  `PaperLib.Complex.hyperbolicLambert_transform`:
  massless specialization, convergence, $O(n^{-3})$ radical-difference summability, and the
  Ramanujan--Koshliakov hyperbolic Bose--Einstein transformation.
* `PaperLib.Complex.re_mul_sqrt_sq_add_ofReal_sq_pos`,
  `PaperLib.Complex.hyperbolicLambert_transform_of_ofReal_w`,
  `PaperLib.Complex.hyperbolicLambert_transform_of_ofReal_left`,
  `PaperLib.Complex.ofReal_hyperbolicLambertTerm`,
  `PaperLib.Complex.ofReal_hyperbolicLambert`,
  `PaperLib.Real.summable_hyperbolicLambertTerm`,
  `PaperLib.Real.summable_inv_sqrt_sub_inv_sqrt`,
  `PaperLib.Real.hyperbolicLambert_transform`:
  automatic denominator nonvanishing regimes and the real hyperbolic Bose--Einstein transformation.

## References

* G. E. Andrews and B. C. Berndt, *Ramanujan's Lost Notebook, Part I*, Springer, 2005,
  doi:10.1007/0-387-28124-x.
* G. E. Andrews, *The Theory of Partitions*, Cambridge University Press, 1984,
  doi:10.1017/cbo9780511608650.
* H. M. Srivastava and J. Choi, *Zeta and q-Zeta Functions and Associated Series and Integrals*,
  Elsevier, 2012, doi:10.1016/c2010-0-67023-4.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 5th ed., Cambridge University
  Press, 2021.
* V. Twersky, *Elementary function representations of Schlömilch series*, Arch. Rational Mech.
  Anal. **8** (1961), 323–332, doi:10.1007/bf00277447.
* A. Dixit and B. Maji, *Generalized Lambert series and arithmetic nature of odd zeta values*,
  Proc. Roy. Soc. Edinburgh Sect. A **150** (2020), 741–769, doi:10.1017/prm.2018.146.
-/

public section

open Filter Set
open scoped Real Topology

section ComplexHyperbolic

open _root_.Complex

namespace PaperLib.Complex

/-- The $n$-th summand $\frac{1}{\sqrt{x^2 n^2 + w^2}(e^{2\pi y \sqrt{x^2 n^2 + w^2}} - 1)}$ of the
one-dimensional hyperbolic Bose--Einstein Lambert series, using `Complex.sqrt`. -/
noncomputable def hyperbolicLambertTerm (x y w : ℂ) (n : ℕ+) : ℂ :=
  1 / (Complex.sqrt (x ^ 2 * (n : ℂ) ^ 2 + w ^ 2) *
    (Complex.exp (2 * Real.pi * y * Complex.sqrt (x ^ 2 * (n : ℂ) ^ 2 + w ^ 2)) - 1))

/-- Explicit rational-exponential formula for `PaperLib.Complex.hyperbolicLambertTerm`. -/
theorem hyperbolicLambertTerm_def (x y w : ℂ) (n : ℕ+) :
    hyperbolicLambertTerm x y w n =
      1 / (Complex.sqrt (x ^ 2 * (n : ℂ) ^ 2 + w ^ 2) *
        (Complex.exp (2 * Real.pi * y * Complex.sqrt (x ^ 2 * (n : ℂ) ^ 2 + w ^ 2)) - 1)) := by
  rfl

@[simp, grind =]
theorem hyperbolicLambertTerm_zero_mid (x w : ℂ) (n : ℕ+) :
    hyperbolicLambertTerm x 0 w n = 0 := by simp [hyperbolicLambertTerm_def]

/-- The one-dimensional hyperbolic Bose--Einstein Lambert series
$H(x, y; w) = \sum_{n=1}^\infty \mathrm{hyperbolicLambertTerm}(x, y, w, n)$. -/
noncomputable def hyperbolicLambert (x y w : ℂ) : ℂ :=
  ∑' n : ℕ+, hyperbolicLambertTerm x y w n

/-- Explicit infinite-series definition of `PaperLib.Complex.hyperbolicLambert`. -/
theorem hyperbolicLambert_def (x y w : ℂ) :
    hyperbolicLambert x y w = ∑' n : ℕ+, hyperbolicLambertTerm x y w n := by rfl

@[simp, grind =]
theorem hyperbolicLambert_zero_mid (x w : ℂ) : hyperbolicLambert x 0 w = 0 := by
  simp [hyperbolicLambert_def]

private lemma re_ofReal_mul_local (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by
  simp [Complex.mul_re]

private lemma sqrt_sq_of_re_pos {z : ℂ} (hz : 0 < z.re) : Complex.sqrt (z ^ 2) = z := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (Complex.sq_sqrt (z ^ 2)) with h | h
  · exact h
  · exfalso; linarith [show (Complex.sqrt (z ^ 2)).re < 0 by simpa [h] using hz,
      Complex.sqrt_re_nonneg (z ^ 2)]

/-- At $w = 0$ and $\mathrm{Re}\,x > 0$, the hyperbolic Bose--Einstein Lambert series specializes
to $x^{-1} L(x y)$. -/
theorem hyperbolicLambert_zero_right {x y : ℂ} (hx : 0 < x.re) :
    hyperbolicLambert x y 0 = x⁻¹ * logLambert (x * y) := by
  rw [hyperbolicLambert_def, logLambert_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hxn_re : 0 < (x * (n : ℂ)).re := by
    rw [show x * (n : ℂ) = ((n : ℝ) : ℂ) * x by push_cast; ring, re_ofReal_mul_local]
    exact mul_pos (Nat.cast_pos.mpr n.pos) hx
  rw [hyperbolicLambertTerm_def, show x ^ 2 * (n : ℂ) ^ 2 + (0 : ℂ) ^ 2 = (x * (n : ℂ)) ^ 2 by ring,
    sqrt_sq_of_re_pos hxn_re,
    show 2 * (Real.pi : ℂ) * y * (x * (n : ℂ)) = 2 * (Real.pi : ℂ) * (n : ℂ) * (x * y) by ring]
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
  field_simp [hx0, hn0]

private lemma tendsto_pnat_val_atTop : Tendsto (fun n : ℕ+ ↦ (n : ℕ)) atTop atTop :=
  tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨⟨max b 1, by positivity⟩, fun n hn ↦
    (le_max_left b 1).trans hn⟩

private lemma cofinite_le_atTop_pnat {P : ℕ+ → Prop} (h : ∀ᶠ n : ℕ+ in atTop, P n) :
    ∀ᶠ n : ℕ+ in cofinite, P n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have hfin : ({n : ℕ+ | (n : ℕ) < (N : ℕ)}).Finite :=
    (Set.finite_lt_nat (N : ℕ)).preimage PNat.coe_injective.injOn
  filter_upwards [hfin.compl_mem_cofinite] with n hn using hN n (not_lt.mp hn)

private lemma tendsto_sqrt_sq_mul_nat_add_div_nat {x : ℂ} (hx : 0 < x.re) (w : ℂ) :
    Tendsto (fun n : ℕ+ ↦ Complex.sqrt (x ^ 2 * (n : ℂ) ^ 2 + w ^ 2) / (n : ℂ))
      atTop (𝓝 x) := by
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
  let δ : ℕ+ → ℂ := fun n ↦ w ^ 2 / (x ^ 2 * (n : ℂ) ^ 2)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have hnat : Tendsto (fun m : ℕ ↦ w ^ 2 / (x ^ 2 * (m : ℂ) ^ 2)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h1 : Tendsto (fun m : ℕ ↦ (‖w‖ ^ 2 / ‖x‖ ^ 2) * ((m : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          tendsto_natCast_atTop_atTop).inv_tendsto_atTop.const_mul (‖w‖ ^ 2 / ‖x‖ ^ 2)
      refine h1.congr fun m ↦ ?_
      simp only [norm_div, norm_mul, norm_pow, Complex.norm_natCast]
      ring
    exact hnat.comp tendsto_pnat_val_atTop
  have h1δ : Tendsto (fun n : ℕ+ ↦ 1 + δ n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hδ
  have hsqrt : Tendsto (fun n : ℕ+ ↦ Complex.sqrt (1 + δ n)) atTop (𝓝 1) := by
    have hcont : ContinuousAt Complex.sqrt 1 := by
      change ContinuousAt (fun z : ℂ ↦ z ^ (2⁻¹ : ℂ)) 1
      exact continuousAt_id.cpow continuousAt_const (by simp [slitPlane])
    simpa [Function.comp_def] using hcont.tendsto.comp h1δ
  have hmul : Tendsto (fun n : ℕ+ ↦ x * Complex.sqrt (1 + δ n)) atTop (𝓝 x) := by
    simpa using hsqrt.const_mul x
  refine hmul.congr' ?_
  filter_upwards [((Complex.continuous_re.tendsto x).comp hmul).eventually (lt_mem_nhds hx)]
    with n hn_re
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
  set v : ℂ := x * (n : ℂ) * Complex.sqrt (1 + δ n)
  have hv_re : 0 < v.re := by
    rw [show v = ((n : ℝ) : ℂ) * (x * Complex.sqrt (1 + δ n)) by push_cast; ring,
      re_ofReal_mul_local]
    exact mul_pos (Nat.cast_pos.mpr n.pos) hn_re
  have hv_sq : v ^ 2 = x ^ 2 * (n : ℂ) ^ 2 + w ^ 2 := by
    dsimp only [v, δ]
    calc (x * (n : ℂ) * Complex.sqrt (1 + w ^ 2 / (x ^ 2 * (n : ℂ) ^ 2))) ^ 2
        = x ^ 2 * (n : ℂ) ^ 2 *
            (Complex.sqrt (1 + w ^ 2 / (x ^ 2 * (n : ℂ) ^ 2))) ^ 2 := by ring
      _ = x ^ 2 * (n : ℂ) ^ 2 * (1 + w ^ 2 / (x ^ 2 * (n : ℂ) ^ 2)) := by rw [Complex.sq_sqrt]
      _ = x ^ 2 * (n : ℂ) ^ 2 + w ^ 2 := by field_simp [hx0, hn0]
  have hu_eq : Complex.sqrt (x ^ 2 * (n : ℂ) ^ 2 + w ^ 2) = v := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp
        ((Complex.sq_sqrt (x ^ 2 * (n : ℂ) ^ 2 + w ^ 2)).trans hv_sq.symm) with h | h
    · exact h
    · exfalso; linarith [show (Complex.sqrt (x ^ 2 * (n : ℂ) ^ 2 + w ^ 2)).re < 0 by
        simpa [h] using hv_re, Complex.sqrt_re_nonneg (x ^ 2 * (n : ℂ) ^ 2 + w ^ 2)]
  rw [hu_eq]; dsimp only [v]; field_simp [hn0]

/-- When $\mathrm{Re}\,x > 0$ and $\mathrm{Re}(x y) > 0$, the hyperbolic Bose--Einstein Lambert
series $H(x, y; w)$ is summable for every $w \in \mathbb{C}$. -/
theorem summable_hyperbolicLambertTerm {x y w : ℂ} (hx : 0 < x.re) (hxy : 0 < (x * y).re) :
    Summable (hyperbolicLambertTerm x y w) := by
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
  have hx_norm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have htend := tendsto_sqrt_sq_mul_nat_add_div_nat hx w
  have htend_y : Tendsto (fun n : ℕ+ ↦
      (y * (Complex.sqrt (x ^ 2 * (n : ℂ) ^ 2 + w ^ 2) / (n : ℂ))).re)
      atTop (𝓝 (x * y).re) :=
    (Complex.continuous_re.tendsto (x * y)).comp (by simpa [mul_comm x y] using htend.const_mul y)
  set c : ℝ := (x * y).re / 2
  have hc : 0 < c := half_pos hxy
  set r : ℝ := Real.exp (-2 * Real.pi * c)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hev_norm := cofinite_le_atTop_pnat
    (htend.norm.eventually (lt_mem_nhds (half_lt_self hx_norm)))
  have hev_re := cofinite_le_atTop_pnat (htend_y.eventually (lt_mem_nhds (half_lt_self hxy)))
  have hev_pow : ∀ᶠ n : ℕ+ in cofinite, r ^ (n : ℕ) < (1 / 2 : ℝ) :=
    cofinite_le_atTop_pnat (((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp
      tendsto_pnat_val_atTop).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine Summable.of_norm_bounded_eventually
    (((summable_geometric_of_lt_one hr0 hr1).mul_left (4 / ‖x‖)).comp_injective PNat.coe_injective)
    ?_
  filter_upwards [hev_norm, hev_re, hev_pow] with n hnorm hre hpow
  set u : ℂ := Complex.sqrt (x ^ 2 * (n : ℂ) ^ 2 + w ^ 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
  have hu_norm : ‖x‖ / 2 ≤ ‖u‖ := by
    rw [norm_div, Complex.norm_natCast, lt_div_iff₀ hn_pos] at hnorm
    calc ‖x‖ / 2 = (‖x‖ / 2) * 1 := (mul_one _).symm
      _ ≤ (‖x‖ / 2) * (n : ℝ) := mul_le_mul_of_nonneg_left hn1 (by positivity)
      _ ≤ ‖u‖ := hnorm.le
  have hu_ne : u ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hx_norm) hu_norm)
  have hyu_re : c * (n : ℝ) ≤ (y * u).re := by
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
    rw [show y * u = ((n : ℝ) : ℂ) * (y * (u / (n : ℂ))) by push_cast; field_simp [hn0],
      re_ofReal_mul_local, mul_comm c]
    exact mul_le_mul_of_nonneg_left hre.le hn_pos.le
  set qn : ℂ := Complex.exp (-(2 * (Real.pi : ℂ) * y * u))
  have hqn_le : ‖qn‖ ≤ r ^ (n : ℕ) := by
    dsimp only [qn, r]
    rw [show -(2 * (Real.pi : ℂ) * y * u) = ((-2 * Real.pi : ℝ) : ℂ) * (y * u) by push_cast; ring,
      Complex.norm_exp, re_ofReal_mul_local, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have h1_qn : (1 / 2 : ℝ) ≤ ‖1 - qn‖ := by
    have h := norm_sub_norm_le (1 : ℂ) qn
    simp only [norm_one] at h; linarith [hqn_le.trans hpow.le]
  have hterm_eq : hyperbolicLambertTerm x y w n = qn / (u * (1 - qn)) := by
    rw [hyperbolicLambertTerm_def, show Complex.sqrt (x ^ 2 * (n : ℂ) ^ 2 + w ^ 2) = u from rfl]
    set E : ℂ := Complex.exp (2 * Real.pi * y * u)
    have hqnE : qn = E⁻¹ := by dsimp only [qn, E]; rw [Complex.exp_neg]
    rw [hqnE]
    have hE0 : E ≠ 0 := Complex.exp_ne_zero _
    have h1E : 1 - E⁻¹ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
      (by rwa [← hqnE]))
    have hE1 : E - 1 ≠ 0 := fun h0 ↦ h1E (by simp [sub_eq_zero.mp h0])
    field_simp [hu_ne, hE0, h1E, hE1]
  rw [hterm_eq, norm_div, norm_mul]
  have hden : (‖x‖ / 4) ≤ ‖u‖ * ‖1 - qn‖ := by
    calc ‖x‖ / 4 = (‖x‖ / 2) * (1 / 2) := by ring
      _ ≤ ‖u‖ * ‖1 - qn‖ := mul_le_mul hu_norm h1_qn (by norm_num) (by positivity)
  calc ‖qn‖ / (‖u‖ * ‖1 - qn‖)
      ≤ r ^ (n : ℕ) / (‖x‖ / 4) := div_le_div₀ (pow_nonneg hr0 _) hqn_le (by positivity) hden
    _ = (4 / ‖x‖) * r ^ (n : ℕ) := by ring

private lemma summable_inv_sqrt_sub_inv_sqrt_two {x₁ x₂ w₁ w₂ : ℂ}
    (hx₁ : 0 < x₁.re) (hx₂ : 0 < x₂.re) :
    Summable (fun n : ℕ+ ↦
      1 / (x₁ * Complex.sqrt (x₂ ^ 2 * (n : ℂ) ^ 2 + w₂ ^ 2)) -
        1 / (x₂ * Complex.sqrt (x₁ ^ 2 * (n : ℂ) ^ 2 + w₁ ^ 2))) := by
  have hx₁0 : x₁ ≠ 0 := fun h0 ↦ by simp [h0] at hx₁
  have hx₂0 : x₂ ≠ 0 := fun h0 ↦ by simp [h0] at hx₂
  have hx₁_norm : 0 < ‖x₁‖ := norm_pos_iff.mpr hx₁0
  have hx₂_norm : 0 < ‖x₂‖ := norm_pos_iff.mpr hx₂0
  have ht₁ := tendsto_sqrt_sq_mul_nat_add_div_nat hx₁ w₁
  have ht₂ := tendsto_sqrt_sq_mul_nat_add_div_nat hx₂ w₂
  have htsum : Tendsto (fun n : ℕ+ ↦
      x₂ * (Complex.sqrt (x₁ ^ 2 * (n : ℂ) ^ 2 + w₁ ^ 2) / (n : ℂ)) +
        x₁ * (Complex.sqrt (x₂ ^ 2 * (n : ℂ) ^ 2 + w₂ ^ 2) / (n : ℂ)))
      atTop (𝓝 (2 * (x₁ * x₂))) := by
    simpa only [show x₂ * x₁ + x₁ * x₂ = 2 * (x₁ * x₂) by ring] using
      (ht₁.const_mul x₂).add (ht₂.const_mul x₁)
  have hev₁ := cofinite_le_atTop_pnat (ht₁.norm.eventually (lt_mem_nhds (half_lt_self hx₁_norm)))
  have hev₂ := cofinite_le_atTop_pnat (ht₂.norm.eventually (lt_mem_nhds (half_lt_self hx₂_norm)))
  have hprod_norm : 0 < ‖x₁ * x₂‖ := norm_pos_iff.mpr (mul_ne_zero hx₁0 hx₂0)
  have hev₃ : ∀ᶠ n : ℕ+ in cofinite, ‖x₁ * x₂‖ <
      ‖x₂ * (Complex.sqrt (x₁ ^ 2 * (n : ℂ) ^ 2 + w₁ ^ 2) / (n : ℂ)) +
        x₁ * (Complex.sqrt (x₂ ^ 2 * (n : ℂ) ^ 2 + w₂ ^ 2) / (n : ℂ))‖ :=
    cofinite_le_atTop_pnat (htsum.norm.eventually
      (lt_mem_nhds (by simp only [norm_mul, Complex.norm_ofNat]; nlinarith [hprod_norm])))
  set K : ℝ := 4 * ‖x₂ ^ 2 * w₁ ^ 2 - x₁ ^ 2 * w₂ ^ 2‖ / ‖x₁ * x₂‖ ^ 3
  refine Summable.of_norm_bounded_eventually
    (((Real.summable_nat_pow_inv.mpr one_lt_two).mul_left K).comp_injective PNat.coe_injective) ?_
  filter_upwards [hev₁, hev₂, hev₃] with n h₁ h₂ h₃
  set u₁ : ℂ := Complex.sqrt (x₁ ^ 2 * (n : ℂ) ^ 2 + w₁ ^ 2)
  set u₂ : ℂ := Complex.sqrt (x₂ ^ 2 * (n : ℂ) ^ 2 + w₂ ^ 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
  have hu₁ : (‖x₁‖ / 2) * (n : ℝ) ≤ ‖u₁‖ := by
    rw [norm_div, Complex.norm_natCast, lt_div_iff₀ hn_pos] at h₁; exact h₁.le
  have hu₂ : (‖x₂‖ / 2) * (n : ℝ) ≤ ‖u₂‖ := by
    rw [norm_div, Complex.norm_natCast, lt_div_iff₀ hn_pos] at h₂; exact h₂.le
  have hu₃ : ‖x₁ * x₂‖ * (n : ℝ) ≤ ‖x₂ * u₁ + x₁ * u₂‖ := by
    rw [show x₂ * (u₁ / (n : ℂ)) + x₁ * (u₂ / (n : ℂ)) = (x₂ * u₁ + x₁ * u₂) / (n : ℂ) by
      field_simp [hn0], norm_div, Complex.norm_natCast, lt_div_iff₀ hn_pos] at h₃
    exact h₃.le
  have hu₁0 : u₁ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (mul_pos (half_pos hx₁_norm) hn_pos) hu₁)
  have hu₂0 : u₂ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (mul_pos (half_pos hx₂_norm) hn_pos) hu₂)
  have hu₃0 : x₂ * u₁ + x₁ * u₂ ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (mul_pos hprod_norm hn_pos) hu₃)
  have hrat : 1 / (x₁ * u₂) - 1 / (x₂ * u₁) =
      (x₂ ^ 2 * w₁ ^ 2 - x₁ ^ 2 * w₂ ^ 2) /
        (x₁ * x₂ * u₁ * u₂ * (x₂ * u₁ + x₁ * u₂)) := by
    have hnum : (x₂ * u₁ - x₁ * u₂) * (x₂ * u₁ + x₁ * u₂) =
        x₂ ^ 2 * w₁ ^ 2 - x₁ ^ 2 * w₂ ^ 2 := by
      calc (x₂ * u₁ - x₁ * u₂) * (x₂ * u₁ + x₁ * u₂)
          = x₂ ^ 2 * u₁ ^ 2 - x₁ ^ 2 * u₂ ^ 2 := by ring
        _ = x₂ ^ 2 * (x₁ ^ 2 * (n : ℂ) ^ 2 + w₁ ^ 2) -
              x₁ ^ 2 * (x₂ ^ 2 * (n : ℂ) ^ 2 + w₂ ^ 2) := by
            dsimp only [u₁, u₂]; rw [Complex.sq_sqrt, Complex.sq_sqrt]
        _ = x₂ ^ 2 * w₁ ^ 2 - x₁ ^ 2 * w₂ ^ 2 := by ring
    field_simp [hx₁0, hx₂0, hu₁0, hu₂0, hu₃0]
    linear_combination hnum
  rw [hrat, norm_div]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
  have hden : (‖x₁ * x₂‖ ^ 3 / 4) * (n : ℝ) ^ 2 ≤
      ‖x₁ * x₂ * u₁ * u₂ * (x₂ * u₁ + x₁ * u₂)‖ := by
    have hmul2 : ((‖x₁‖ / 2 * (n : ℝ)) * (‖x₂‖ / 2 * (n : ℝ))) * (‖x₁ * x₂‖ * (n : ℝ)) ≤
        (‖u₁‖ * ‖u₂‖) * ‖x₂ * u₁ + x₁ * u₂‖ :=
      mul_le_mul (mul_le_mul hu₁ hu₂ (by positivity) (by positivity)) hu₃
        (by positivity) (by positivity)
    have hn_pow : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
      calc (n : ℝ) ^ 2 = (n : ℝ) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (n : ℝ) ^ 2 * (n : ℝ) := mul_le_mul_of_nonneg_left hn1 (by positivity)
        _ = (n : ℝ) ^ 3 := by ring
    calc (‖x₁ * x₂‖ ^ 3 / 4) * (n : ℝ) ^ 2
        ≤ (‖x₁ * x₂‖ ^ 3 / 4) * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hn_pow (by positivity)
      _ = ‖x₁ * x₂‖ * (((‖x₁‖ / 2 * (n : ℝ)) * (‖x₂‖ / 2 * (n : ℝ))) *
            (‖x₁ * x₂‖ * (n : ℝ))) := by rw [norm_mul]; ring
      _ ≤ ‖x₁ * x₂‖ * ((‖u₁‖ * ‖u₂‖) * ‖x₂ * u₁ + x₁ * u₂‖) :=
          mul_le_mul_of_nonneg_left hmul2 (by positivity)
      _ = ‖x₁ * x₂ * u₁ * u₂ * (x₂ * u₁ + x₁ * u₂)‖ := by simp only [norm_mul]; ring
  calc ‖x₂ ^ 2 * w₁ ^ 2 - x₁ ^ 2 * w₂ ^ 2‖ / ‖x₁ * x₂ * u₁ * u₂ * (x₂ * u₁ + x₁ * u₂)‖
      ≤ ‖x₂ ^ 2 * w₁ ^ 2 - x₁ ^ 2 * w₂ ^ 2‖ / ((‖x₁ * x₂‖ ^ 3 / 4) * (n : ℝ) ^ 2) :=
        div_le_div₀ (norm_nonneg _) le_rfl (by positivity) hden
    _ = K * ((n : ℝ) ^ 2)⁻¹ := by dsimp only [K]; field_simp [hprod_norm.ne', hn_pos.ne']

/-- Summability of the radical-difference series
$\sum_{n=1}^\infty \left(\frac{1}{x_1\sqrt{x_2^2 n^2 + w^2}} -
\frac{1}{x_2\sqrt{x_1^2 n^2 + w^2}}\right)$ when $\mathrm{Re}\,x_1 > 0$ and
$\mathrm{Re}\,x_2 > 0$. -/
theorem summable_inv_sqrt_sub_inv_sqrt {x₁ x₂ w : ℂ} (hx₁ : 0 < x₁.re) (hx₂ : 0 < x₂.re) :
    Summable (fun n : ℕ+ ↦
      1 / (x₁ * Complex.sqrt (x₂ ^ 2 * (n : ℂ) ^ 2 + w ^ 2)) -
        1 / (x₂ * Complex.sqrt (x₁ ^ 2 * (n : ℂ) ^ 2 + w ^ 2))) :=
  summable_inv_sqrt_sub_inv_sqrt_two hx₁ hx₂

private lemma summable_half_inv_sqrt_sub {x₁ x₂ w : ℂ} (hx₁ : 0 < x₁.re) (hx₂0 : x₂ ≠ 0) :
    Summable (fun n : ℕ+ ↦
      1 / (2 * x₂ * Complex.sqrt (x₁ ^ 2 * (n : ℂ) ^ 2 + w ^ 2)) -
        1 / (2 * x₁ * x₂ * (n : ℂ))) := by
  have hx₁0 : x₁ ≠ 0 := fun h0 ↦ by simp [h0] at hx₁
  refine ((summable_inv_sqrt_sub_inv_sqrt_two (x₁ := x₁) (x₂ := 1) (w₁ := w) (w₂ := 0) hx₁
    (by simp)).mul_left (-(1 / (2 * x₂)))).congr fun n ↦ ?_
  have hn_re : 0 < ((1 : ℂ) * (n : ℂ)).re := by simp [Nat.cast_pos.mpr n.pos]
  rw [show (1 : ℂ) ^ 2 * (n : ℂ) ^ 2 + (0 : ℂ) ^ 2 = ((1 : ℂ) * (n : ℂ)) ^ 2 by ring,
    sqrt_sq_of_re_pos hn_re]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
  field_simp [hx₁0, hx₂0, hn0]; ring

private lemma tsum_one_div_pnat_sq : ∑' n : ℕ+, (1 : ℂ) / (n : ℂ) ^ 2 = (Real.pi : ℂ) ^ 2 / 6 := by
  rw [tsum_pnat_eq_tsum_of_eq_zero (f := fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ 2) (by simp)]
  have hR : ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 : ℝ) : ℂ) = (Real.pi : ℂ) ^ 2 / 6 := by
    rw [hasSum_zeta_two.tsum_eq]; push_cast; rfl
  rw [← hR, Complex.ofReal_tsum]
  exact tsum_congr fun n ↦ by push_cast; rfl

private lemma log_div_of_re_pos {x₁ x₂ : ℂ} (hx₁ : 0 < x₁.re) (hx₂ : 0 < x₂.re) :
    Complex.log (x₁ / x₂) = Complex.log x₁ - Complex.log x₂ := by
  have hx₁0 : x₁ ≠ 0 := fun h0 ↦ by simp [h0] at hx₁
  have hx₂0 : x₂ ≠ 0 := fun h0 ↦ by simp [h0] at hx₂
  have ha₁ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx₁))
  have ha₂ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx₂))
  have harg_ne_pi : x₂.arg ≠ Real.pi := by linarith [Real.pi_pos]
  have harg_inv : (x₂⁻¹).arg = -x₂.arg := by simp [Complex.arg_inv, harg_ne_pi]
  rw [div_eq_mul_inv, Complex.log_mul hx₁0 (inv_ne_zero hx₂0), Complex.log_inv x₂ harg_ne_pi,
    sub_eq_add_neg]
  rw [harg_inv]
  exact ⟨by linarith, by linarith⟩

private lemma re_div_swap_pos {x₁ x₂ : ℂ} (hquot : 0 < (x₁ / x₂).re) :
    0 < (x₂ / x₁).re := by
  have hne : x₁ / x₂ ≠ 0 := fun h0 ↦ by simp [h0] at hquot
  rw [show x₂ / x₁ = (x₁ / x₂)⁻¹ from (inv_div x₁ x₂).symm, Complex.inv_re]
  exact div_pos hquot (Complex.normSq_pos.mpr hne)

private lemma one_side_mittagLeffler_diff {x₁ x₂ w : ℂ}
    (hx₁ : 0 < x₁.re) (hx₂ : 0 < x₂.re) (hquot : 0 < (x₁ / x₂).re) (hw : w ≠ 0)
    (hw₁ : Complex.exp (2 * Real.pi * w / x₁) - 1 ≠ 0)
    (hden₁ : ∀ n : ℕ+, x₁ ^ 2 * (n : ℂ) ^ 2 + w ^ 2 ≠ 0 ∧
      Complex.exp (2 * Real.pi / x₂ * Complex.sqrt (x₁ ^ 2 * (n : ℂ) ^ 2 + w ^ 2)) - 1 ≠ 0) :
    (1 / x₂) * hyperbolicLambert x₁ x₂⁻¹ w -
        (1 / (x₁ * x₂)) * logLambert (x₁ / x₂) +
        (∑' n : ℕ+, (1 / (2 * x₂ * Complex.sqrt (x₁ ^ 2 * (n : ℂ) ^ 2 + w ^ 2)) -
          1 / (2 * x₁ * x₂ * (n : ℂ)))) -
        (1 / (2 * w * x₁ * (Complex.exp (2 * Real.pi * w / x₁) - 1)) +
          1 / (4 * w * x₁) - 1 / (4 * Real.pi * w ^ 2) - Real.pi / (12 * x₁ ^ 2)) =
      ∑' n : ℕ+, ∑' m : ℕ+,
        (-(w ^ 2) / ((Real.pi : ℂ) *
          (x₁ ^ 2 * (n : ℂ) ^ 2 + x₂ ^ 2 * (m : ℂ) ^ 2 + w ^ 2) *
          (x₁ ^ 2 * (n : ℂ) ^ 2 + x₂ ^ 2 * (m : ℂ) ^ 2))) := by
  have hx₁0 : x₁ ≠ 0 := fun h0 ↦ by simp [h0] at hx₁
  have hx₂0 : x₂ ≠ 0 := fun h0 ↦ by simp [h0] at hx₂
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hquot_inv : 0 < (x₂ / x₁).re := re_div_swap_pos hquot
  have hterm_eq : ∀ n : ℕ+,
      (1 / x₂) * hyperbolicLambertTerm x₁ x₂⁻¹ w n -
        (1 / (x₁ * x₂)) * (1 / ((n : ℂ) * (Complex.exp (2 * Real.pi * (n : ℂ) * (x₁ / x₂)) - 1))) +
        (1 / (2 * x₂ * Complex.sqrt (x₁ ^ 2 * (n : ℂ) ^ 2 + w ^ 2)) -
          1 / (2 * x₁ * x₂ * (n : ℂ))) -
        (1 / (2 * Real.pi * (x₁ ^ 2 * (n : ℂ) ^ 2 + w ^ 2)) -
          1 / (2 * Real.pi * x₁ ^ 2 * (n : ℂ) ^ 2)) =
      ∑' m : ℕ+, (-(w ^ 2) / ((Real.pi : ℂ) *
        (x₁ ^ 2 * (n : ℂ) ^ 2 + x₂ ^ 2 * (m : ℂ) ^ 2 + w ^ 2) *
        (x₁ ^ 2 * (n : ℂ) ^ 2 + x₂ ^ 2 * (m : ℂ) ^ 2))) := by
    intro n
    set u : ℂ := Complex.sqrt (x₁ ^ 2 * (n : ℂ) ^ 2 + w ^ 2)
    have hu_sq : u ^ 2 = x₁ ^ 2 * (n : ℂ) ^ 2 + w ^ 2 := Complex.sq_sqrt _
    have hu0 : u ≠ 0 := fun h0 ↦ (hden₁ n).1 (by rw [← hu_sq, h0, sq, zero_mul])
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
    have hexp_u : Complex.exp (2 * Real.pi * x₂⁻¹ * u) - 1 ≠ 0 := by
      simpa [div_eq_mul_inv] using (hden₁ n).2
    have hexp_0 : Complex.exp (2 * Real.pi * x₂⁻¹ * (x₁ * (n : ℂ))) - 1 ≠ 0 := by
      rw [show 2 * (Real.pi : ℂ) * x₂⁻¹ * (x₁ * (n : ℂ)) =
        2 * Real.pi * (((n : ℝ) : ℂ) * (x₁ / x₂)) by push_cast; field_simp [hx₂0]]
      exact exp_two_pi_mul_sub_one_ne_zero_of_re_pos
        (by rw [re_ofReal_mul_local]; exact mul_pos (Nat.cast_pos.mpr n.pos) hquot)
    have hm_u := summable_one_div_mul_sq_add_nat_sq (inv_ne_zero hx₂0) hu0 hexp_u
    have hm_0 := summable_one_div_mul_sq_add_nat_sq (inv_ne_zero hx₂0) (mul_ne_zero hx₁0 hn0) hexp_0
    have hdiff := congrArg₂ (· - ·)
      (congrArg ((1 / x₂) * ·)
        (boseKernel_add_half_sub_polar_eq_tsum (inv_ne_zero hx₂0) hu0 hexp_u))
      (congrArg ((1 / x₂) * ·)
        (boseKernel_add_half_sub_polar_eq_tsum (inv_ne_zero hx₂0) (mul_ne_zero hx₁0 hn0) hexp_0))
    have hrhs : (1 / x₂) * ((x₂⁻¹ / Real.pi) * ∑' m : ℕ+, 1 / ((x₂⁻¹) ^ 2 * u ^ 2 + (m : ℂ) ^ 2)) -
        (1 / x₂) * ((x₂⁻¹ / Real.pi) *
          ∑' m : ℕ+, 1 / ((x₂⁻¹) ^ 2 * (x₁ * (n : ℂ)) ^ 2 + (m : ℂ) ^ 2)) =
        ∑' m : ℕ+, (-(w ^ 2) / ((Real.pi : ℂ) *
          (x₁ ^ 2 * (n : ℂ) ^ 2 + x₂ ^ 2 * (m : ℂ) ^ 2 + w ^ 2) *
          (x₁ ^ 2 * (n : ℂ) ^ 2 + x₂ ^ 2 * (m : ℂ) ^ 2))) := by
      rw [← mul_assoc, ← mul_assoc, ← tsum_mul_left, ← tsum_mul_left,
        ← (hm_u.mul_left _).tsum_sub (hm_0.mul_left _)]
      refine tsum_congr fun m ↦ ?_
      have hZ_ne : x₁ ^ 2 * (n : ℂ) ^ 2 + x₂ ^ 2 * (m : ℂ) ^ 2 ≠ 0 := by
        rw [show x₁ ^ 2 * (n : ℂ) ^ 2 + x₂ ^ 2 * (m : ℂ) ^ 2 =
          (x₁ * x₂) * ((x₁ / x₂) * (n : ℂ) ^ 2 + (x₂ / x₁) * (m : ℂ) ^ 2) by
            field_simp [hx₁0, hx₂0]]
        refine mul_ne_zero (mul_ne_zero hx₁0 hx₂0) fun h0 ↦ ?_
        have hre : 0 < ((x₁ / x₂) * (n : ℂ) ^ 2 + (x₂ / x₁) * (m : ℂ) ^ 2).re := by
          rw [add_re,
            show (x₁ / x₂) * (n : ℂ) ^ 2 = (((n : ℝ) ^ 2 : ℝ) : ℂ) * (x₁ / x₂) by push_cast; ring,
            show (x₂ / x₁) * (m : ℂ) ^ 2 = (((m : ℝ) ^ 2 : ℝ) : ℂ) * (x₂ / x₁) by push_cast; ring,
            re_ofReal_mul_local, re_ofReal_mul_local]
          positivity
        simp [h0] at hre
      have hZw_ne : x₁ ^ 2 * (n : ℂ) ^ 2 + x₂ ^ 2 * (m : ℂ) ^ 2 + w ^ 2 ≠ 0 := by
        rw [show x₁ ^ 2 * (n : ℂ) ^ 2 + x₂ ^ 2 * (m : ℂ) ^ 2 + w ^ 2 =
          x₂ ^ 2 * ((x₂⁻¹ * u) ^ 2 + (m : ℂ) ^ 2) by rw [mul_pow, hu_sq]; field_simp [hx₂0]; ring]
        exact mul_ne_zero (pow_ne_zero 2 hx₂0)
          (sq_add_nat_sq_ne_zero_of_exp_two_pi_mul_sub_one_ne_zero
            (by simpa [mul_assoc] using hexp_u) m)
      have h1 : 1 / x₂ * (x₂⁻¹ / Real.pi) * (1 / ((x₂⁻¹) ^ 2 * u ^ 2 + (m : ℂ) ^ 2)) =
          1 / ((Real.pi : ℂ) * (x₁ ^ 2 * (n : ℂ) ^ 2 + x₂ ^ 2 * (m : ℂ) ^ 2 + w ^ 2)) := by
        rw [show (x₂⁻¹) ^ 2 * u ^ 2 + (m : ℂ) ^ 2 =
          (x₁ ^ 2 * (n : ℂ) ^ 2 + x₂ ^ 2 * (m : ℂ) ^ 2 + w ^ 2) / x₂ ^ 2 by
            rw [hu_sq]; field_simp [hx₂0]; ring]
        field_simp [hx₂0, hpi, hZw_ne]
      have h2 : 1 / x₂ * (x₂⁻¹ / Real.pi) *
          (1 / ((x₂⁻¹) ^ 2 * (x₁ * (n : ℂ)) ^ 2 + (m : ℂ) ^ 2)) =
          1 / ((Real.pi : ℂ) * (x₁ ^ 2 * (n : ℂ) ^ 2 + x₂ ^ 2 * (m : ℂ) ^ 2)) := by
        rw [show (x₂⁻¹) ^ 2 * (x₁ * (n : ℂ)) ^ 2 + (m : ℂ) ^ 2 =
          (x₁ ^ 2 * (n : ℂ) ^ 2 + x₂ ^ 2 * (m : ℂ) ^ 2) / x₂ ^ 2 by field_simp [hx₂0]]
        field_simp [hx₂0, hpi, hZ_ne]
      rw [h1, h2]
      field_simp [hpi, hZ_ne, hZw_ne]; ring
    change _ = (1 / x₂) * ((x₂⁻¹ / Real.pi) * ∑' m : ℕ+, 1 / ((x₂⁻¹) ^ 2 * u ^ 2 + (m : ℂ) ^ 2)) -
      (1 / x₂) * ((x₂⁻¹ / Real.pi) *
        ∑' m : ℕ+, 1 / ((x₂⁻¹) ^ 2 * (x₁ * (n : ℂ)) ^ 2 + (m : ℂ) ^ 2)) at hdiff
    rw [hrhs] at hdiff
    rw [← hdiff, hyperbolicLambertTerm_def,
      show Complex.sqrt (x₁ ^ 2 * (n : ℂ) ^ 2 + w ^ 2) = u from rfl,
      show 2 * (Real.pi : ℂ) * (n : ℂ) * (x₁ / x₂) =
        2 * (Real.pi : ℂ) * x₂⁻¹ * (x₁ * (n : ℂ)) by field_simp [hx₂0], ← hu_sq]
    have hu_sq_ne : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
    have hexp_u' : Complex.exp (2 * Real.pi * x₂⁻¹ * u) - 1 =
        Complex.exp (u * 2 * Real.pi / x₂) - 1 := by congr 2; ring
    have hexp_0' : Complex.exp (2 * Real.pi * x₂⁻¹ * (x₁ * (n : ℂ))) - 1 =
        Complex.exp (2 * Real.pi * x₁ * (n : ℂ) / x₂) - 1 := by congr 2; ring
    have hexp_u2 : Complex.exp (u * 2 * Real.pi / x₂) - 1 ≠ 0 := hexp_u' ▸ hexp_u
    have hexp_02 : Complex.exp (2 * Real.pi * x₁ * (n : ℂ) / x₂) - 1 ≠ 0 := hexp_0' ▸ hexp_0
    field_simp [hx₁0, hx₂0, hn0, hu0, hu_sq_ne, hpi, hexp_u, hexp_0, hexp_u2, hexp_02]; ring
  have hs1 : Summable (fun n : ℕ+ ↦ (1 / x₂) * hyperbolicLambertTerm x₁ x₂⁻¹ w n) :=
    (summable_hyperbolicLambertTerm hx₁ (by simpa [div_eq_mul_inv] using hquot)).mul_left _
  have hs2 : Summable (fun n : ℕ+ ↦
      (1 / (x₁ * x₂)) * (1 / ((n : ℂ) * (Complex.exp (2 * Real.pi * (n : ℂ) * (x₁ / x₂)) - 1)))) :=
    (summable_logLambert hquot).mul_left _
  have hs3 := summable_half_inv_sqrt_sub (w := w) hx₁ hx₂0
  have hexp_w1 : Complex.exp (2 * Real.pi * (w / x₁)) - 1 ≠ 0 := by simpa [mul_div_assoc] using hw₁
  have hml_congr : ∀ n : ℕ+, (1 / (2 * w * x₁)) * boseMittagLefflerTerm (w / x₁) n =
      1 / (2 * Real.pi * (x₁ ^ 2 * (n : ℂ) ^ 2 + w ^ 2)) := by
    intro n
    rw [boseMittagLefflerTerm_def]
    have hmul_eq : (w / x₁) ^ 2 + (n : ℂ) ^ 2 = (x₁ ^ 2 * (n : ℂ) ^ 2 + w ^ 2) / x₁ ^ 2 := by
      field_simp [hx₁0]; ring
    rw [hmul_eq]
    have hden_ne : x₁ ^ 2 * (n : ℂ) ^ 2 + w ^ 2 ≠ 0 := (hden₁ n).1
    field_simp [hw, hx₁0, hpi, hden_ne]
  have hs4a : Summable (fun n : ℕ+ ↦ 1 / (2 * Real.pi * (x₁ ^ 2 * (n : ℂ) ^ 2 + w ^ 2))) :=
    ((summable_boseMittagLeffler (div_ne_zero hw hx₁0) hexp_w1).mul_left
      (1 / (2 * w * x₁))).congr hml_congr
  have hs4b : Summable (fun n : ℕ+ ↦ 1 / (2 * Real.pi * x₁ ^ 2 * (n : ℂ) ^ 2)) := by
    have h : Summable (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ 2) := hasSum_zeta_two.summable
    have hc : Summable (fun n : ℕ+ ↦ (1 : ℂ) / (n : ℂ) ^ 2) :=
      ((Complex.summable_ofReal.mpr h).comp_injective PNat.coe_injective).congr
        fun n ↦ by dsimp only [Function.comp_def]; push_cast; rfl
    exact (hc.mul_left ((1 : ℂ) / (2 * Real.pi * x₁ ^ 2))).congr fun _ ↦ by ring
  have htsum4a : ∑' n : ℕ+, 1 / (2 * Real.pi * (x₁ ^ 2 * (n : ℂ) ^ 2 + w ^ 2)) =
      1 / (2 * w * x₁ * (Complex.exp (2 * Real.pi * w / x₁) - 1)) +
        1 / (4 * w * x₁) - 1 / (4 * Real.pi * w ^ 2) := by
    have h := congrArg ((1 / (2 * w * x₁)) * ·)
      (tsum_boseMittagLeffler (div_ne_zero hw hx₁0) hexp_w1)
    change (1 / (2 * w * x₁)) * (∑' n : ℕ+, boseMittagLefflerTerm (w / x₁) n) = _ at h
    rw [← tsum_mul_left, tsum_congr hml_congr] at h
    rw [h, show Complex.exp (2 * Real.pi * (w / x₁)) = Complex.exp (2 * Real.pi * w / x₁) by
      ring_nf]
    field_simp [hw, hx₁0, hpi, hw₁]; ring
  have htsum4b : ∑' n : ℕ+, 1 / (2 * Real.pi * x₁ ^ 2 * (n : ℂ) ^ 2) = Real.pi / (12 * x₁ ^ 2) := by
    calc ∑' n : ℕ+, 1 / (2 * Real.pi * x₁ ^ 2 * (n : ℂ) ^ 2)
        = (1 / (2 * Real.pi * x₁ ^ 2)) * ∑' n : ℕ+, (1 : ℂ) / (n : ℂ) ^ 2 := by
          rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
      _ = (1 / (2 * Real.pi * x₁ ^ 2)) * ((Real.pi : ℂ) ^ 2 / 6) := by rw [tsum_one_div_pnat_sq]
      _ = Real.pi / (12 * x₁ ^ 2) := by field_simp [hpi, hx₁0]; ring
  rw [hyperbolicLambert_def, logLambert_def, ← tsum_mul_left, ← tsum_mul_left, ← htsum4a, ← htsum4b,
    ← hs1.tsum_sub hs2, ← (hs1.sub hs2).tsum_add hs3, ← hs4a.tsum_sub hs4b,
    ← ((hs1.sub hs2).add hs3).tsum_sub (hs4a.sub hs4b)]
  exact tsum_congr hterm_eq

private lemma summable_double_mittagLeffler_diff {x₁ x₂ w : ℂ}
    (hx₁ : 0 < x₁.re) (hx₂ : 0 < x₂.re) (hquot : 0 < (x₁ / x₂).re) :
    Summable (Function.uncurry fun n m : ℕ+ ↦
      -(w ^ 2) / ((Real.pi : ℂ) *
        (x₁ ^ 2 * (n : ℂ) ^ 2 + x₂ ^ 2 * (m : ℂ) ^ 2 + w ^ 2) *
        (x₁ ^ 2 * (n : ℂ) ^ 2 + x₂ ^ 2 * (m : ℂ) ^ 2))) := by
  have hx₁0 : x₁ ≠ 0 := fun h0 ↦ by simp [h0] at hx₁
  have hx₂0 : x₂ ≠ 0 := fun h0 ↦ by simp [h0] at hx₂
  have hquot_inv : 0 < (x₂ / x₁).re := re_div_swap_pos hquot
  set c₀ : ℝ := min (x₁ / x₂).re (x₂ / x₁).re
  have hc₀ : 0 < c₀ := lt_min hquot hquot_inv
  set C₀ : ℝ := ‖x₁ * x₂‖ * c₀
  have hC₀ : 0 < C₀ := mul_pos (norm_pos_iff.mpr (mul_ne_zero hx₁0 hx₂0)) hc₀
  set K : ℝ := ‖w ^ 2‖ / (2 * Real.pi * C₀ ^ 2)
  have hp_single : Summable (fun n : ℕ+ ↦ ((n : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective PNat.coe_injective
  refine Summable.of_norm_bounded_eventually
    ((Summable.mul_of_nonneg hp_single hp_single
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left K) ?_
  set N : ℕ := Nat.ceil (Real.sqrt (2 * ‖w ^ 2‖ / C₀)) + 1
  have hfin : ({p : ℕ+ × ℕ+ | (p.1 : ℕ) ≤ N ∧ (p.2 : ℕ) ≤ N}).Finite := by
    have hf1 := (Set.finite_le_nat N).preimage PNat.coe_injective.injOn
    exact hf1.prod hf1
  filter_upwards [hfin.compl_mem_cofinite] with p hp
  simp only [mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le] at hp
  have hp_large : 2 * ‖w ^ 2‖ / C₀ ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
    have hgt : (N : ℝ) ≤ max (p.1 : ℝ) (p.2 : ℝ) := by
      rcases hp with h1 | h2
      · exact le_max_of_le_left (by exact_mod_cast h1.le)
      · exact le_max_of_le_right (by exact_mod_cast h2.le)
    have hsqrt_le : Real.sqrt (2 * ‖w ^ 2‖ / C₀) ≤ max (p.1 : ℝ) (p.2 : ℝ) :=
      le_trans (by dsimp only [N]; push_cast; linarith [Nat.le_ceil (Real.sqrt (2 * ‖w ^ 2‖ / C₀))])
        hgt
    have hsq_max : (max (p.1 : ℝ) (p.2 : ℝ)) ^ 2 ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
      rcases max_choice (p.1 : ℝ) (p.2 : ℝ) with h | h <;> rw [h] <;>
        nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]
    calc 2 * ‖w ^ 2‖ / C₀ = (Real.sqrt (2 * ‖w ^ 2‖ / C₀)) ^ 2 :=
          (Real.sq_sqrt (by positivity)).symm
      _ ≤ (max (p.1 : ℝ) (p.2 : ℝ)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      _ ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := hsq_max
  set Z : ℂ := x₁ ^ 2 * (p.1 : ℂ) ^ 2 + x₂ ^ 2 * (p.2 : ℂ) ^ 2
  have hZ_lower : C₀ * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ≤ ‖Z‖ := by
    have hfac : Z = (x₁ * x₂) * ((x₁ / x₂) * (p.1 : ℂ) ^ 2 + (x₂ / x₁) * (p.2 : ℂ) ^ 2) := by
      dsimp only [Z]; field_simp [hx₁0, hx₂0]
    have hre : c₀ * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ≤
        ((x₁ / x₂) * (p.1 : ℂ) ^ 2 + (x₂ / x₁) * (p.2 : ℂ) ^ 2).re := by
      rw [add_re,
        show (x₁ / x₂) * (p.1 : ℂ) ^ 2 = (((p.1 : ℝ) ^ 2 : ℝ) : ℂ) * (x₁ / x₂) by push_cast; ring,
        show (x₂ / x₁) * (p.2 : ℂ) ^ 2 = (((p.2 : ℝ) ^ 2 : ℝ) : ℂ) * (x₂ / x₁) by push_cast; ring,
        re_ofReal_mul_local, re_ofReal_mul_local]
      nlinarith [min_le_left (x₁ / x₂).re (x₂ / x₁).re, min_le_right (x₁ / x₂).re (x₂ / x₁).re,
        sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]
    rw [hfac, norm_mul]; dsimp only [C₀]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hre.trans (Complex.re_le_norm _)) (norm_nonneg _)
  have h2w_le : 2 * ‖w ^ 2‖ ≤ ‖Z‖ := by
    calc 2 * ‖w ^ 2‖ = C₀ * (2 * ‖w ^ 2‖ / C₀) := by field_simp [hC₀.ne']
      _ ≤ C₀ * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hp_large hC₀.le
      _ ≤ ‖Z‖ := hZ_lower
  have hZw_lower : (C₀ / 2) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ≤ ‖Z + w ^ 2‖ := by
    have htri : ‖Z‖ ≤ ‖Z + w ^ 2‖ + ‖w ^ 2‖ := by
      have h := norm_sub_le (Z + w ^ 2) (w ^ 2)
      rwa [add_sub_cancel_right] at h
    linarith
  have hn_pos : 0 < (p.1 : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr p.1.pos)
  have hm_pos : 0 < (p.2 : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr p.2.pos)
  have hamgm : 4 * ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) ≤ ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2 := by
    nlinarith [sq_nonneg ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2)]
  have hden : (2 * Real.pi * C₀ ^ 2) * ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) ≤
      ‖(Real.pi : ℂ) * (Z + w ^ 2) * Z‖ := by
    have hprod := mul_le_mul hZw_lower hZ_lower (by positivity) (by positivity)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    calc (2 * Real.pi * C₀ ^ 2) * ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2)
        = Real.pi * ((C₀ ^ 2 / 2) * (4 * ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2))) := by ring
      _ ≤ Real.pi * ((C₀ ^ 2 / 2) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hamgm (by positivity)) Real.pi_pos.le
      _ = Real.pi * (((C₀ / 2) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) *
            (C₀ * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) := by ring
      _ ≤ Real.pi * (‖Z + w ^ 2‖ * ‖Z‖) := mul_le_mul_of_nonneg_left hprod Real.pi_pos.le
      _ = Real.pi * ‖Z + w ^ 2‖ * ‖Z‖ := by ring
  dsimp only [Function.uncurry]; rw [norm_div, norm_neg]
  calc ‖w ^ 2‖ / ‖(Real.pi : ℂ) * (Z + w ^ 2) * Z‖
      ≤ ‖w ^ 2‖ / ((2 * Real.pi * C₀ ^ 2) * ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2)) :=
        div_le_div₀ (norm_nonneg _) le_rfl (by positivity) hden
    _ = K * (((p.1 : ℝ) ^ 2)⁻¹ * ((p.2 : ℝ) ^ 2)⁻¹) := by
        dsimp only [K]; field_simp [Real.pi_ne_zero, hC₀.ne', hn_pos.ne', hm_pos.ne']

/-- **Ramanujan--Koshliakov hyperbolic Bose--Einstein series transformation**: relates
$\frac{1}{x_2} H(x_1, x_2^{-1}; w) - \frac{1}{x_1} H(x_2, x_1^{-1}; w)$ to elementary rational,
logarithmic, and $O(n^{-3})$ radical-difference terms on the right half-plane. -/
theorem hyperbolicLambert_transform {x₁ x₂ w : ℂ}
    (hx₁ : 0 < x₁.re) (hx₂ : 0 < x₂.re) (hquot : 0 < (x₁ / x₂).re) (hw : w ≠ 0)
    (hw₁ : Complex.exp (2 * Real.pi * w / x₁) - 1 ≠ 0)
    (hw₂ : Complex.exp (2 * Real.pi * w / x₂) - 1 ≠ 0)
    (hden₁ : ∀ n : ℕ+, x₁ ^ 2 * (n : ℂ) ^ 2 + w ^ 2 ≠ 0 ∧
      Complex.exp (2 * Real.pi / x₂ * Complex.sqrt (x₁ ^ 2 * (n : ℂ) ^ 2 + w ^ 2)) - 1 ≠ 0)
    (hden₂ : ∀ n : ℕ+, x₂ ^ 2 * (n : ℂ) ^ 2 + w ^ 2 ≠ 0 ∧
      Complex.exp (2 * Real.pi / x₁ * Complex.sqrt (x₂ ^ 2 * (n : ℂ) ^ 2 + w ^ 2)) - 1 ≠ 0) :
    (1 / x₂) * hyperbolicLambert x₁ x₂⁻¹ w -
        (1 / x₁) * hyperbolicLambert x₂ x₁⁻¹ w =
      1 / (2 * w * x₁ * (Complex.exp (2 * Real.pi * w / x₁) - 1)) -
        1 / (2 * w * x₂ * (Complex.exp (2 * Real.pi * w / x₂) - 1)) +
        (1 / 2) * (∑' n : ℕ+, (1 / (x₁ * Complex.sqrt (x₂ ^ 2 * (n : ℂ) ^ 2 + w ^ 2)) -
          1 / (x₂ * Complex.sqrt (x₁ ^ 2 * (n : ℂ) ^ 2 + w ^ 2)))) +
        Complex.log x₁ / (2 * x₁ * x₂) - Complex.log x₂ / (2 * x₁ * x₂) +
        1 / (4 * w * x₁) - 1 / (4 * w * x₂) := by
  have hx₁0 : x₁ ≠ 0 := fun h0 ↦ by simp [h0] at hx₁
  have hx₂0 : x₂ ≠ 0 := fun h0 ↦ by simp [h0] at hx₂
  have eq₁ := one_side_mittagLeffler_diff hx₁ hx₂ hquot hw hw₁ hden₁
  have eq₂ := one_side_mittagLeffler_diff hx₂ hx₁ (re_div_swap_pos hquot) hw hw₂ hden₂
  have hdbl := summable_double_mittagLeffler_diff (w := w) hx₁ hx₂ hquot
  have hdbl_eq :
      (∑' n : ℕ+, ∑' m : ℕ+,
        (-(w ^ 2) / ((Real.pi : ℂ) *
          (x₁ ^ 2 * (n : ℂ) ^ 2 + x₂ ^ 2 * (m : ℂ) ^ 2 + w ^ 2) *
          (x₁ ^ 2 * (n : ℂ) ^ 2 + x₂ ^ 2 * (m : ℂ) ^ 2)))) =
      ∑' n : ℕ+, ∑' m : ℕ+,
        (-(w ^ 2) / ((Real.pi : ℂ) *
          (x₂ ^ 2 * (n : ℂ) ^ 2 + x₁ ^ 2 * (m : ℂ) ^ 2 + w ^ 2) *
          (x₂ ^ 2 * (n : ℂ) ^ 2 + x₁ ^ 2 * (m : ℂ) ^ 2))) := by
    rw [hdbl.prod_symm.tsum_comm]
    refine tsum_congr fun n ↦ tsum_congr fun m ↦ ?_
    congr 1; congr 1 <;> ring
  have hR₁ := summable_half_inv_sqrt_sub (w := w) hx₁ hx₂0
  have hR₂ := summable_half_inv_sqrt_sub (w := w) hx₂ hx₁0
  have hrad_diff :
      (∑' n : ℕ+, (1 / (2 * x₁ * Complex.sqrt (x₂ ^ 2 * (n : ℂ) ^ 2 + w ^ 2)) -
        1 / (2 * x₂ * x₁ * (n : ℂ)))) -
      (∑' n : ℕ+, (1 / (2 * x₂ * Complex.sqrt (x₁ ^ 2 * (n : ℂ) ^ 2 + w ^ 2)) -
        1 / (2 * x₁ * x₂ * (n : ℂ)))) =
      (1 / 2) * ∑' n : ℕ+, (1 / (x₁ * Complex.sqrt (x₂ ^ 2 * (n : ℂ) ^ 2 + w ^ 2)) -
        1 / (x₂ * Complex.sqrt (x₁ ^ 2 * (n : ℂ) ^ 2 + w ^ 2))) := by
    rw [← hR₂.tsum_sub hR₁, ← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
  have hschl : logLambert (x₁ / x₂) - logLambert (x₂ / x₁) =
      (Complex.log x₁ - Complex.log x₂) / 2 + (Real.pi / 12) * (x₂ / x₁ - x₁ / x₂) := by
    rw [show x₂ / x₁ = (x₁ / x₂)⁻¹ from (inv_div x₁ x₂).symm,
      logLambert_sub_logLambert_inv hquot, log_div_of_re_pos hx₁ hx₂]
  have hcomb := eq₁.trans (hdbl_eq.trans eq₂.symm)
  rw [show (1 / (x₂ * x₁)) * logLambert (x₂ / x₁) =
    (1 / (x₁ * x₂)) * logLambert (x₂ / x₁) by ring] at hcomb
  have hrat_pi : (1 / (x₁ * x₂)) * ((Real.pi / 12) * (x₂ / x₁ - x₁ / x₂)) =
      Real.pi / (12 * x₁ ^ 2) - Real.pi / (12 * x₂ ^ 2) := by field_simp [hx₁0, hx₂0]
  have hlog_split : (1 / (x₁ * x₂)) * ((Complex.log x₁ - Complex.log x₂) / 2) =
      Complex.log x₁ / (2 * x₁ * x₂) - Complex.log x₂ / (2 * x₁ * x₂) := by
    field_simp [hx₁0, hx₂0]
  linear_combination hcomb + hrad_diff + (1 / (x₁ * x₂)) * hschl + hrat_pi - hlog_split

/-- When $\mathrm{Re}\,x > 0$, $\mathrm{Re}\,y > 0$, $\mathrm{Re}(x y) > 0$, and $w \in (0, \infty)$
is positive real, $y\sqrt{x^2 n^2 + w^2}$ has strictly positive real part for every $n \ge 1$. -/
theorem re_mul_sqrt_sq_add_ofReal_sq_pos {x y : ℂ}
    (hx : 0 < x.re) (hy : 0 < y.re) (hxy : 0 < (x * y).re) {w : ℝ} (hw : 0 < w) (n : ℕ+) :
    0 < (y * Complex.sqrt (x ^ 2 * (n : ℂ) ^ 2 + (w : ℂ) ^ 2)).re := by
  set z : ℂ := x ^ 2 * (n : ℂ) ^ 2 + (w : ℂ) ^ 2
  set α : ℝ := (n : ℝ) * x.re
  set β : ℝ := (n : ℝ) * x.im
  have hα : 0 < α := mul_pos (Nat.cast_pos.mpr n.pos) hx
  have hxn : x * (n : ℂ) = (α : ℂ) + (β : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [α, β, mul_comm]
  have hz_re : z.re = α ^ 2 - β ^ 2 + w ^ 2 := by
    dsimp only [z]; rw [show x ^ 2 * (n : ℂ) ^ 2 = (x * (n : ℂ)) ^ 2 by ring, hxn]; simp [sq]
  have hz_im : z.im = 2 * α * β := by
    dsimp only [z]; rw [show x ^ 2 * (n : ℂ) ^ 2 = (x * (n : ℂ)) ^ 2 by ring, hxn]; simp [sq]; ring
  have hz_slit : z ∈ slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases hβ : β = 0
    · left; rw [hz_re, hβ]; nlinarith [sq_pos_of_pos hα, sq_pos_of_pos hw]
    · right; rw [hz_im]; exact mul_ne_zero (mul_ne_zero two_ne_zero hα.ne') hβ
  set v : ℂ := Complex.sqrt z
  set ξ : ℝ := v.re
  set η : ℝ := v.im
  have hξ : 0 < ξ := (Complex.sqrt_re_pos_iff z).mpr hz_slit
  have hv_sq : v ^ 2 = z := Complex.sq_sqrt z
  have hv_re_eq : ξ ^ 2 - η ^ 2 = α ^ 2 - β ^ 2 + w ^ 2 := by
    have h := congrArg Complex.re hv_sq; rw [sq, mul_re] at h; dsimp only [ξ, η]; linarith [hz_re]
  have hv_im_eq : ξ * η = α * β := by
    have h := congrArg Complex.im hv_sq; rw [sq, mul_im] at h; dsimp only [ξ, η]; linarith [hz_im]
  have hpoly : (ξ ^ 2 - α ^ 2) * (ξ ^ 2 + β ^ 2) = ξ ^ 2 * w ^ 2 := by
    have h1 : α ^ 2 * β ^ 2 = ξ ^ 2 * η ^ 2 := by linear_combination -(hv_im_eq * (ξ * η + α * β))
    nlinarith [hv_re_eq, h1]
  have hξ_gt_α : 0 < ξ ^ 2 - α ^ 2 := by
    nlinarith [hpoly, mul_pos (sq_pos_of_pos hξ) (sq_pos_of_pos hw), sq_nonneg β]
  set c₁ : ℝ := (ξ ^ 2 - α ^ 2) / ξ
  set c₂ : ℝ := (n : ℝ) * (α / ξ)
  have hc₁ : 0 < c₁ := div_pos hξ_gt_α hξ
  have hc₂ : 0 < c₂ := mul_pos (Nat.cast_pos.mpr n.pos) (div_pos hα hξ)
  have hv_lin : v = (c₁ : ℂ) + (c₂ : ℂ) * x := by
    apply Complex.ext
    · simp only [add_re, ofReal_re, re_ofReal_mul_local]; dsimp only [c₁, c₂, α]
      change ξ = (ξ ^ 2 - ((n : ℝ) * x.re) ^ 2) / ξ + (n : ℝ) * ((n : ℝ) * x.re / ξ) * x.re
      field_simp [hξ.ne']; ring
    · simp only [add_im, ofReal_im, zero_add, im_ofReal_mul]; dsimp only [c₂]
      change η = (n : ℝ) * (α / ξ) * x.im
      rw [show (n : ℝ) * (α / ξ) * x.im = (α * β) / ξ by dsimp only [β]; ring,
        ← hv_im_eq, mul_div_cancel_left₀ η hξ.ne']
  rw [show y * v = (c₁ : ℂ) * y + (c₂ : ℂ) * (x * y) by rw [hv_lin]; ring,
    add_re, re_ofReal_mul_local, re_ofReal_mul_local]
  exact add_pos (mul_pos hc₁ hy) (mul_pos hc₂ hxy)

/-- **Unconditional Ramanujan--Koshliakov transformation for positive real mass $w > 0$**: all
denominator-nonvanishing hypotheses hold automatically whenever $\mathrm{Re}\,x_1 > 0$,
$\mathrm{Re}\,x_2 > 0$, $\mathrm{Re}(x_1 / x_2) > 0$, and $w \in (0, \infty)$ is real. -/
theorem hyperbolicLambert_transform_of_ofReal_w {x₁ x₂ : ℂ}
    (hx₁ : 0 < x₁.re) (hx₂ : 0 < x₂.re) (hquot : 0 < (x₁ / x₂).re) {w : ℝ} (hw : 0 < w) :
    (1 / x₂) * hyperbolicLambert x₁ x₂⁻¹ (w : ℂ) -
        (1 / x₁) * hyperbolicLambert x₂ x₁⁻¹ (w : ℂ) =
      1 / (2 * (w : ℂ) * x₁ * (Complex.exp (2 * Real.pi * (w : ℂ) / x₁) - 1)) -
        1 / (2 * (w : ℂ) * x₂ * (Complex.exp (2 * Real.pi * (w : ℂ) / x₂) - 1)) +
        (1 / 2) * (∑' n : ℕ+,
          (1 / (x₁ * Complex.sqrt (x₂ ^ 2 * (n : ℂ) ^ 2 + (w : ℂ) ^ 2)) -
            1 / (x₂ * Complex.sqrt (x₁ ^ 2 * (n : ℂ) ^ 2 + (w : ℂ) ^ 2)))) +
        Complex.log x₁ / (2 * x₁ * x₂) - Complex.log x₂ / (2 * x₁ * x₂) +
        1 / (4 * (w : ℂ) * x₁) - 1 / (4 * (w : ℂ) * x₂) := by
  have hw_aux : ∀ {x : ℂ}, 0 < x.re → Complex.exp (2 * Real.pi * (w : ℂ) / x) - 1 ≠ 0 := by
    intro x hx
    have hx_inv : 0 < (x⁻¹).re := by
      rw [Complex.inv_re]; exact div_pos hx (Complex.normSq_pos.mpr fun h0 ↦ by simp [h0] at hx)
    rw [show 2 * (Real.pi : ℂ) * (w : ℂ) / x = 2 * (Real.pi : ℂ) * ((w : ℂ) * x⁻¹) by ring]
    exact exp_two_pi_mul_sub_one_ne_zero_of_re_pos
      (by rw [re_ofReal_mul_local]; exact mul_pos hw hx_inv)
  have hden_aux : ∀ {a b : ℂ}, 0 < a.re → 0 < b.re → 0 < (a / b).re → ∀ n : ℕ+,
      a ^ 2 * (n : ℂ) ^ 2 + (w : ℂ) ^ 2 ≠ 0 ∧
        Complex.exp (2 * Real.pi / b *
          Complex.sqrt (a ^ 2 * (n : ℂ) ^ 2 + (w : ℂ) ^ 2)) - 1 ≠ 0 := by
    intro a b ha hb hab n
    have hb0 : b ≠ 0 := fun h0 ↦ by simp [h0] at hb
    have hb_inv : 0 < (b⁻¹).re := by
      rw [Complex.inv_re]; exact div_pos hb (Complex.normSq_pos.mpr hb0)
    have hre := re_mul_sqrt_sq_add_ofReal_sq_pos ha hb_inv
      (by simpa [div_eq_mul_inv] using hab) hw n
    refine ⟨fun h0 ↦ by simp [h0] at hre, ?_⟩
    rw [show 2 * (Real.pi : ℂ) / b * Complex.sqrt (a ^ 2 * (n : ℂ) ^ 2 + (w : ℂ) ^ 2) =
      2 * (Real.pi : ℂ) * (b⁻¹ * Complex.sqrt (a ^ 2 * (n : ℂ) ^ 2 + (w : ℂ) ^ 2)) by
      field_simp [hb0]]
    exact exp_two_pi_mul_sub_one_ne_zero_of_re_pos hre
  exact hyperbolicLambert_transform hx₁ hx₂ hquot (ofReal_ne_zero.mpr hw.ne')
    (hw_aux hx₁) (hw_aux hx₂) (hden_aux hx₁ hx₂ hquot) (hden_aux hx₂ hx₁ (re_div_swap_pos hquot))

/-- **Unconditional Ramanujan--Koshliakov transformation for positive real scales $x_1, x_2 > 0$**
and complex $w$ satisfying $\mathrm{Re}\,w > 0$ and $\mathrm{Re}(w^2) \ge 0$. -/
theorem hyperbolicLambert_transform_of_ofReal_left {x₁ x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) {w : ℂ} (hw : 0 < w.re) (hw2 : 0 ≤ (w ^ 2).re) :
    (1 / (x₂ : ℂ)) * hyperbolicLambert (x₁ : ℂ) (x₂ : ℂ)⁻¹ w -
        (1 / (x₁ : ℂ)) * hyperbolicLambert (x₂ : ℂ) (x₁ : ℂ)⁻¹ w =
      1 / (2 * w * (x₁ : ℂ) * (Complex.exp (2 * Real.pi * w / (x₁ : ℂ)) - 1)) -
        1 / (2 * w * (x₂ : ℂ) * (Complex.exp (2 * Real.pi * w / (x₂ : ℂ)) - 1)) +
        (1 / 2) * (∑' n : ℕ+,
          (1 / ((x₁ : ℂ) * Complex.sqrt ((x₂ : ℂ) ^ 2 * (n : ℂ) ^ 2 + w ^ 2)) -
            1 / ((x₂ : ℂ) * Complex.sqrt ((x₁ : ℂ) ^ 2 * (n : ℂ) ^ 2 + w ^ 2)))) +
        Complex.log (x₁ : ℂ) / (2 * (x₁ : ℂ) * (x₂ : ℂ)) -
        Complex.log (x₂ : ℂ) / (2 * (x₁ : ℂ) * (x₂ : ℂ)) +
        1 / (4 * w * (x₁ : ℂ)) - 1 / (4 * w * (x₂ : ℂ)) := by
  have hquot : 0 < ((x₁ : ℂ) / (x₂ : ℂ)).re := by
    rw [← ofReal_div, ofReal_re]; exact div_pos hx₁ hx₂
  have hw_aux : ∀ {a : ℝ}, 0 < a → Complex.exp (2 * Real.pi * w / (a : ℂ)) - 1 ≠ 0 := by
    intro a ha
    rw [show 2 * (Real.pi : ℂ) * w / (a : ℂ) = 2 * Real.pi * (((a⁻¹ : ℝ) : ℂ) * w) by
      push_cast; ring]
    exact exp_two_pi_mul_sub_one_ne_zero_of_re_pos
      (by rw [re_ofReal_mul_local]; exact mul_pos (inv_pos.mpr ha) hw)
  have hden_aux : ∀ {a b : ℝ}, 0 < a → 0 < b → ∀ n : ℕ+,
      (a : ℂ) ^ 2 * (n : ℂ) ^ 2 + w ^ 2 ≠ 0 ∧
        Complex.exp (2 * Real.pi / (b : ℂ) *
          Complex.sqrt ((a : ℂ) ^ 2 * (n : ℂ) ^ 2 + w ^ 2)) - 1 ≠ 0 := by
    intro a b ha hb n
    have hz_re : 0 < ((a : ℂ) ^ 2 * (n : ℂ) ^ 2 + w ^ 2).re := by
      rw [show (a : ℂ) ^ 2 * (n : ℂ) ^ 2 = ((a ^ 2 * (n : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring,
        add_re, ofReal_re]
      nlinarith [mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos (Nat.cast_pos.mpr n.pos))]
    refine ⟨fun h0 ↦ by simp [h0] at hz_re, ?_⟩
    rw [show 2 * (Real.pi : ℂ) / (b : ℂ) * Complex.sqrt ((a : ℂ) ^ 2 * (n : ℂ) ^ 2 + w ^ 2) =
      2 * Real.pi * (((b⁻¹ : ℝ) : ℂ) * Complex.sqrt ((a : ℂ) ^ 2 * (n : ℂ) ^ 2 + w ^ 2)) by
      push_cast; ring]
    have hsqrt_re : 0 < (Complex.sqrt ((a : ℂ) ^ 2 * (n : ℂ) ^ 2 + w ^ 2)).re :=
      (Complex.sqrt_re_pos_iff _).mpr (Or.inl hz_re)
    refine exp_two_pi_mul_sub_one_ne_zero_of_re_pos ?_
    rw [re_ofReal_mul_local]
    exact mul_pos (inv_pos.mpr hb) hsqrt_re
  exact hyperbolicLambert_transform (by simpa using hx₁) (by simpa using hx₂) hquot
    (fun h0 ↦ by simp [h0] at hw) (hw_aux hx₁) (hw_aux hx₂) (hden_aux hx₁ hx₂) (hden_aux hx₂ hx₁)

end PaperLib.Complex

end ComplexHyperbolic

namespace PaperLib.Real

/-- The $n$-th summand $\frac{1}{\sqrt{x^2 n^2 + w^2}(e^{2\pi y \sqrt{x^2 n^2 + w^2}} - 1)}$ of the
real hyperbolic Bose--Einstein Lambert series. -/
noncomputable def hyperbolicLambertTerm (x y w : ℝ) (n : ℕ+) : ℝ :=
  1 / (Real.sqrt (x ^ 2 * (n : ℝ) ^ 2 + w ^ 2) *
    (Real.exp (2 * Real.pi * y * Real.sqrt (x ^ 2 * (n : ℝ) ^ 2 + w ^ 2)) - 1))

/-- Explicit formula for `PaperLib.Real.hyperbolicLambertTerm`. -/
theorem hyperbolicLambertTerm_def (x y w : ℝ) (n : ℕ+) :
    hyperbolicLambertTerm x y w n =
      1 / (Real.sqrt (x ^ 2 * (n : ℝ) ^ 2 + w ^ 2) *
        (Real.exp (2 * Real.pi * y * Real.sqrt (x ^ 2 * (n : ℝ) ^ 2 + w ^ 2)) - 1)) := by rfl

@[simp, grind =]
theorem hyperbolicLambertTerm_zero_mid (x w : ℝ) (n : ℕ+) :
    hyperbolicLambertTerm x 0 w n = 0 := by simp [hyperbolicLambertTerm_def]

/-- The real one-dimensional hyperbolic Bose--Einstein Lambert series
$H_{\mathbb{R}}(x, y; w) = \sum_{n=1}^\infty \mathrm{hyperbolicLambertTerm}(x, y, w, n)$. -/
noncomputable def hyperbolicLambert (x y w : ℝ) : ℝ :=
  ∑' n : ℕ+, hyperbolicLambertTerm x y w n

/-- Explicit infinite-series definition of `PaperLib.Real.hyperbolicLambert`. -/
theorem hyperbolicLambert_def (x y w : ℝ) :
    hyperbolicLambert x y w = ∑' n : ℕ+, hyperbolicLambertTerm x y w n := by rfl

@[simp, grind =]
theorem hyperbolicLambert_zero_mid (x w : ℝ) : hyperbolicLambert x 0 w = 0 := by
  simp [hyperbolicLambert_def]

end PaperLib.Real

namespace PaperLib.Complex

private lemma sqrt_ofReal_sq_add_sq (x w : ℝ) (n : ℕ+) :
    Complex.sqrt ((x : ℂ) ^ 2 * (n : ℂ) ^ 2 + (w : ℂ) ^ 2) =
      ((Real.sqrt (x ^ 2 * (n : ℝ) ^ 2 + w ^ 2) : ℝ) : ℂ) := by
  open ComplexOrder in
  have hnonneg : (0 : ℂ) ≤ ((x ^ 2 * (n : ℝ) ^ 2 + w ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast (by positivity : 0 ≤ x ^ 2 * (n : ℝ) ^ 2 + w ^ 2)
  rw [show (x : ℂ) ^ 2 * (n : ℂ) ^ 2 + (w : ℂ) ^ 2 =
    ((x ^ 2 * (n : ℝ) ^ 2 + w ^ 2 : ℝ) : ℂ) by push_cast; ring,
    _root_.Complex.sqrt_of_nonneg hnonneg, _root_.Complex.ofReal_re]

/-- Compatibility of `PaperLib.Real.hyperbolicLambertTerm` and
`PaperLib.Complex.hyperbolicLambertTerm`. -/
@[simp, grind =]
theorem ofReal_hyperbolicLambertTerm (x y w : ℝ) (n : ℕ+) :
    ((PaperLib.Real.hyperbolicLambertTerm x y w n : ℝ) : ℂ) =
      hyperbolicLambertTerm (x : ℂ) (y : ℂ) (w : ℂ) n := by
  rw [PaperLib.Real.hyperbolicLambertTerm_def, hyperbolicLambertTerm_def, sqrt_ofReal_sq_add_sq]
  push_cast [_root_.Complex.ofReal_exp]; rfl

/-- Compatibility of `PaperLib.Real.hyperbolicLambert` and
`PaperLib.Complex.hyperbolicLambert`. -/
@[simp, grind =]
theorem ofReal_hyperbolicLambert (x y w : ℝ) :
    ((PaperLib.Real.hyperbolicLambert x y w : ℝ) : ℂ) =
      hyperbolicLambert (x : ℂ) (y : ℂ) (w : ℂ) := by
  rw [PaperLib.Real.hyperbolicLambert_def, hyperbolicLambert_def, _root_.Complex.ofReal_tsum]
  exact tsum_congr (ofReal_hyperbolicLambertTerm x y w)

end PaperLib.Complex

namespace PaperLib.Real

/-- Summability of `PaperLib.Real.hyperbolicLambertTerm x y w` for $x > 0$, $y > 0$, and arbitrary
$w \in \mathbb{R}$. -/
theorem summable_hyperbolicLambertTerm {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (w : ℝ) :
    Summable (hyperbolicLambertTerm x y w) :=
  _root_.Complex.summable_ofReal.mp <| (PaperLib.Complex.summable_hyperbolicLambertTerm
    (x := (x : ℂ)) (y := (y : ℂ)) (w := (w : ℂ)) (by simpa using hx)
    (by rw [← _root_.Complex.ofReal_mul, _root_.Complex.ofReal_re]; exact mul_pos hx hy)).congr
    fun n ↦ (PaperLib.Complex.ofReal_hyperbolicLambertTerm x y w n).symm

/-- Summability of the real radical-difference series for $x_1 > 0$, $x_2 > 0$, and arbitrary
$w \in \mathbb{R}$. -/
theorem summable_inv_sqrt_sub_inv_sqrt {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (w : ℝ) :
    Summable (fun n : ℕ+ ↦
      1 / (x₁ * Real.sqrt (x₂ ^ 2 * (n : ℝ) ^ 2 + w ^ 2)) -
        1 / (x₂ * Real.sqrt (x₁ ^ 2 * (n : ℝ) ^ 2 + w ^ 2))) :=
  _root_.Complex.summable_ofReal.mp <| (PaperLib.Complex.summable_inv_sqrt_sub_inv_sqrt
    (x₁ := (x₁ : ℂ)) (x₂ := (x₂ : ℂ)) (w := (w : ℂ)) (by simpa using hx₁)
    (by simpa using hx₂)).congr fun n ↦ by
      rw [PaperLib.Complex.sqrt_ofReal_sq_add_sq x₁ w n,
        PaperLib.Complex.sqrt_ofReal_sq_add_sq x₂ w n]
      push_cast; rfl

/-- **Real Ramanujan--Koshliakov hyperbolic Bose--Einstein transformation** for $x_1 > 0$,
$x_2 > 0$, and $w > 0$. -/
theorem hyperbolicLambert_transform {x₁ x₂ w : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hw : 0 < w) :
    (1 / x₂) * hyperbolicLambert x₁ x₂⁻¹ w -
        (1 / x₁) * hyperbolicLambert x₂ x₁⁻¹ w =
      1 / (2 * w * x₁ * (Real.exp (2 * Real.pi * w / x₁) - 1)) -
        1 / (2 * w * x₂ * (Real.exp (2 * Real.pi * w / x₂) - 1)) +
        (1 / 2) * (∑' n : ℕ+, (1 / (x₁ * Real.sqrt (x₂ ^ 2 * (n : ℝ) ^ 2 + w ^ 2)) -
          1 / (x₂ * Real.sqrt (x₁ ^ 2 * (n : ℝ) ^ 2 + w ^ 2)))) +
        Real.log x₁ / (2 * x₁ * x₂) - Real.log x₂ / (2 * x₁ * x₂) +
        1 / (4 * w * x₁) - 1 / (4 * w * x₂) := by
  apply _root_.Complex.ofReal_injective
  have hquot : 0 < ((x₁ : ℂ) / (x₂ : ℂ)).re := by
    rw [← _root_.Complex.ofReal_div, _root_.Complex.ofReal_re]; exact div_pos hx₁ hx₂
  have hC := PaperLib.Complex.hyperbolicLambert_transform_of_ofReal_w
    (x₁ := (x₁ : ℂ)) (x₂ := (x₂ : ℂ)) (by simpa using hx₁) (by simpa using hx₂) hquot hw
  have hrad :
      (((∑' n : ℕ+, (1 / (x₁ * Real.sqrt (x₂ ^ 2 * (n : ℝ) ^ 2 + w ^ 2)) -
        1 / (x₂ * Real.sqrt (x₁ ^ 2 * (n : ℝ) ^ 2 + w ^ 2)))) : ℝ) : ℂ) =
      ∑' n : ℕ+, (1 / ((x₁ : ℂ) * Complex.sqrt ((x₂ : ℂ) ^ 2 * (n : ℂ) ^ 2 + (w : ℂ) ^ 2)) -
        1 / ((x₂ : ℂ) * Complex.sqrt ((x₁ : ℂ) ^ 2 * (n : ℂ) ^ 2 + (w : ℂ) ^ 2))) := by
    rw [_root_.Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [PaperLib.Complex.sqrt_ofReal_sq_add_sq x₁ w n,
      PaperLib.Complex.sqrt_ofReal_sq_add_sq x₂ w n]
    push_cast; ring
  have hlhs :
      (((1 / x₂) * hyperbolicLambert x₁ x₂⁻¹ w -
        (1 / x₁) * hyperbolicLambert x₂ x₁⁻¹ w : ℝ) : ℂ) =
      (1 / (x₂ : ℂ)) * PaperLib.Complex.hyperbolicLambert (x₁ : ℂ) (x₂ : ℂ)⁻¹ (w : ℂ) -
        (1 / (x₁ : ℂ)) * PaperLib.Complex.hyperbolicLambert (x₂ : ℂ) (x₁ : ℂ)⁻¹ (w : ℂ) := by
    push_cast
    simp only [PaperLib.Complex.ofReal_hyperbolicLambert, _root_.Complex.ofReal_inv]
  rw [hlhs, hC, ← hrad, ← _root_.Complex.ofReal_log hx₁.le, ← _root_.Complex.ofReal_log hx₂.le]
  push_cast [_root_.Complex.ofReal_exp]; ring

end PaperLib.Real
