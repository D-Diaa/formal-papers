module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

import PaperLib.Analysis.MellinTransform.Plancherel
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Beta–Parseval Vertical-Line Integral and Complex Jacobi–Beta–`₃F₂` Identity

This module establishes two complex Beta-integral identities:

1. **Beta–Parseval vertical-line integral** (Ramanujan's Beta integral along a vertical line):
   for complex parameters `p, q, r, s` with `0 < p.re`, `0 < q.re`, `0 < r.re`, `0 < s.re`, and
   `1 < (q + s).re`,
   $$\int_{-\infty}^{\infty} B(p + ix, q)\, B(r - ix, s)\, dx = 2\pi\, B(p + r, q + s - 1),$$
   together with its equivalent vertical Gamma-quotient evaluation and Lebesgue integrability.
   The proof combines the dual-line Mellin–Parseval product formula
   (`MeasureTheory.integral_cpow_mul_eq_mellin_parseval`) in the $L^2$ strip
   `1 / 2 < q.re, 1 / 2 < s.re` with analytic continuation via uniform vertical Stirling bounds
   (`Complex.exists_vertical_strip_Gamma_bounds`), Cauchy's derivative estimate, differentiation
   under the integral sign, and the identity principle.
2. **Complex Jacobi–Beta–`₃F₂` integral identity**: for complex `α, β, γ, lam, mu` with
   `0 < lam.re`, `0 < mu.re`, and `∀ k < n, α + 1 + k ≠ 0`,
   $$\int_0^1 u^{\lambda - 1} (1 - u)^{\mu - 1} P_n^{(\alpha,\beta)}(1 - \gamma u)\, du
     = \frac{(\alpha + 1)_n}{n!}\, B(\lambda, \mu)\,
       {}_3F_2\!\left(\begin{matrix}-n,\, n+\alpha+\beta+1,\, \lambda \\
         \alpha+1,\, \lambda+\mu\end{matrix};\, \frac{\gamma}{2}\right).$$

## Main declarations

* `Complex.integrable_betaIntegral_mul_betaIntegral`: vertical-line Lebesgue integrability of
  `x ↦ B(p + x * I, q) * B(r - x * I, s)` for `0 < p.re, q.re, r.re, s.re` and `1 < (q + s).re`.
* `Complex.integral_betaIntegral_mul_betaIntegral`: exact Beta–Parseval evaluation
  `∫ x, B(p + x * I, q) * B(r - x * I, s) = 2 * π * B(p + r, q + s - 1)`.
* `Complex.integrable_Gamma_div_Gamma_mul_Gamma_div_Gamma`,
  `Complex.integral_Gamma_div_Gamma_mul_Gamma_div_Gamma`: equivalent vertical Gamma-ratio
  integrability and evaluation.
* `Complex.integrableOn_beta_mul_jacobiPoly`, `Complex.integral_beta_mul_jacobiPoly`:
  integrability and terminating `₃F₂` evaluation of the complex Jacobi–Beta integral on `(0, 1)`.
* `Complex.integral_betaIntegral_mul_betaIntegral_one`,
  `Complex.not_integrable_betaIntegral_mul_betaIntegral_half`,
  `Complex.integral_beta_mul_jacobiPoly_one_witness`,
  `Complex.integral_beta_mul_jacobiPoly_pole_ne`: concrete non-vacuity and sharpness witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Nat Real

namespace Complex

section Helpers

private lemma ne_neg_natCast_of_re_pos {z : ℂ} (hz : 0 < z.re) (m : ℕ) : z ≠ -(m : ℂ) := by
  intro hm
  have hre := congrArg Complex.re hm
  simp only [neg_re, natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma differentiableAt_Gamma_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ Gamma z :=
  differentiableAt_Gamma z (ne_neg_natCast_of_re_pos hz)

private lemma betaIntegral_eq_Gamma_mul_Gamma_div {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    betaIntegral u v = Gamma u * Gamma v / Gamma (u + v) := by
  have hne : Gamma (u + v) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp [hu, hv, add_pos])
  rw [eq_div_iff hne, mul_comm, Gamma_mul_Gamma_eq_betaIntegral hu hv]

private lemma rpow_le_two_rpow_abs {u : ℝ} (hu1 : 1 / 2 ≤ u) (hu2 : u ≤ 2) (α : ℝ) :
    u ^ α ≤ (2 : ℝ) ^ |α| := by
  have hu_pos : 0 < u := by linarith
  rcases le_total 0 α with hα | hα
  · rw [abs_of_nonneg hα]
    exact Real.rpow_le_rpow hu_pos.le hu2 hα
  · rw [abs_of_nonpos hα]
    have hinv : u⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    calc u ^ α = (u ^ (-α))⁻¹ := by rw [Real.rpow_neg hu_pos.le, inv_inv]
      _ = (u⁻¹) ^ (-α) := (Real.inv_rpow hu_pos.le (-α)).symm
      _ ≤ (2 : ℝ) ^ (-α) := Real.rpow_le_rpow (inv_nonneg.mpr hu_pos.le) hinv (by linarith)

private lemma two_rpow_neg_abs_le_rpow {u : ℝ} (hu1 : 1 / 2 ≤ u) (hu2 : u ≤ 2) (α : ℝ) :
    (2 : ℝ) ^ (-|α|) ≤ u ^ α := by
  have hu_pos : 0 < u := by linarith
  have h : (u ^ α)⁻¹ ≤ (2 : ℝ) ^ |α| := by
    simpa [abs_neg, Real.rpow_neg hu_pos.le] using rpow_le_two_rpow_abs hu1 hu2 (-α)
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have hinv := inv_anti₀ (inv_pos.mpr (Real.rpow_pos_of_pos hu_pos α)) h
  rwa [inv_inv] at hinv

private lemma isCompact_re_im_box (a₀ a₁ M : ℝ) :
    IsCompact {z : ℂ | z.re ∈ Icc a₀ a₁ ∧ |z.im| ≤ M} := by
  have heq : {z : ℂ | z.re ∈ Icc a₀ a₁ ∧ |z.im| ≤ M} =
      (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I) '' (Icc a₀ a₁ ×ˢ Icc (-M) M) := by
    ext z
    simp only [mem_ofPred_eq, mem_image, mem_prod, mem_Icc, Prod.exists, abs_le]
    constructor
    · rintro ⟨hre, him⟩
      exact ⟨z.re, z.im, ⟨hre, him⟩, re_add_im z⟩
    · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
      simp [hx, hy]
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)

/-- Tail polynomial bound for `‖Gamma (z + x * I) / Gamma (w + x * I)‖` when
`|x| > max 2 (2 * M)`. -/
private lemma exists_uniform_vertical_Gamma_div_tail_bound {a₀ a₁ b₀ b₁ M : ℝ} (hd : a₁ < b₀) :
    ∃ C > 0, ∀ z : ℂ, z.re ∈ Icc a₀ a₁ → |z.im| ≤ M →
      ∀ w : ℂ, w.re ∈ Icc b₀ b₁ → |w.im| ≤ M →
        ∀ x : ℝ, max 2 (2 * M) < |x| →
          ‖Gamma (z + (x : ℂ) * I) / Gamma (w + (x : ℂ) * I)‖ ≤
            C * (1 + |x|) ^ (-(b₀ - a₁)) := by
  set d : ℝ := b₀ - a₁
  have hd_pos : 0 < d := sub_pos.mpr hd
  set R : ℝ := max 2 (2 * M)
  have hR_ge2 : 2 ≤ R := le_max_left _ _
  have hR_geM : 2 * M ≤ R := le_max_right _ _
  obtain ⟨_, u₁, _, hu₁, hstrip₁⟩ := exists_vertical_strip_Gamma_bounds a₀ a₁
  obtain ⟨l₂, _, hl₂, _, hstrip₂⟩ := exists_vertical_strip_Gamma_bounds b₀ b₁
  set A : ℝ := max |a₀ - 1 / 2| |a₁ - 1 / 2|
  set B : ℝ := max |b₀ - 1 / 2| |b₁ - 1 / 2|
  refine ⟨(u₁ / l₂) * (2 : ℝ) ^ (A + B) * Real.exp (π * M) * (2 : ℝ) ^ d, by positivity,
    fun z hz_re hz_im w hw_re hw_im x hxR ↦ ?_⟩
  have hx_pos : 0 < |x| := by linarith
  have hx_ge1 : 1 ≤ |x| := by linarith
  have hshift : ∀ y : ℝ, |y| ≤ M → (1 / 2 : ℝ) * |x| ≤ |x + y| ∧ |x + y| ≤ 2 * |x| := fun y hy ↦ by
    have hlo : |x| - |y| ≤ |x + y| := by
      simpa [sub_neg_eq_add, abs_neg] using abs_sub_abs_le_abs_sub x (-y)
    have hhi : |x + y| ≤ |x| + |y| := abs_add_le x y
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hzx_lo, hzx_hi⟩ := hshift z.im hz_im
  obtain ⟨hwx_lo, hwx_hi⟩ := hshift w.im hw_im
  have hz_eq : z + (x : ℂ) * I = (z.re : ℂ) + ((x + z.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [add_comm]
  have hw_eq : w + (x : ℂ) * I = (w.re : ℂ) + ((x + w.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [add_comm]
  have hnum := (hstrip₁ z.re hz_re (x + z.im) (by linarith)).2
  have hden := (hstrip₂ w.re hw_re (x + w.im) (by linarith)).1
  rw [← hz_eq] at hnum
  rw [← hw_eq] at hden
  have hden_pos : 0 < l₂ * |x + w.im| ^ (w.re - 1 / 2) * Real.exp (-π * |x + w.im| / 2) :=
    mul_pos (mul_pos hl₂ (Real.rpow_pos_of_pos (by linarith) _)) (Real.exp_pos _)
  have hdiv : ‖Gamma (z + (x : ℂ) * I) / Gamma (w + (x : ℂ) * I)‖ ≤
      (u₁ / l₂) * (|x + z.im| ^ (z.re - 1 / 2) / |x + w.im| ^ (w.re - 1 / 2)) *
        Real.exp (π * (|x + w.im| - |x + z.im|) / 2) := by
    rw [norm_div]
    refine (div_le_div₀ (by positivity) hnum hden_pos hden).trans_eq ?_
    rw [show π * (|x + w.im| - |x + z.im|) / 2 = -π * |x + z.im| / 2 - (-π * |x + w.im| / 2) by
      ring, Real.exp_sub]
    field_simp
  have hexp : Real.exp (π * (|x + w.im| - |x + z.im|) / 2) ≤ Real.exp (π * M) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : |x + w.im| - |x + z.im| ≤ |(x + w.im) - (x + z.im)| := abs_sub_abs_le_abs_sub _ _
    have h2 : |(x + w.im) - (x + z.im)| = |w.im - z.im| := by congr 1; ring
    have h3 : |w.im - z.im| ≤ |w.im| + |z.im| := abs_sub _ _
    nlinarith [Real.pi_pos]
  have hA : |z.re - 1 / 2| ≤ A := abs_le.mpr
    ⟨by linarith [neg_abs_le (a₀ - 1 / 2), le_max_left |a₀ - 1 / 2| |a₁ - 1 / 2|, hz_re.1],
     by linarith [le_abs_self (a₁ - 1 / 2), le_max_right |a₀ - 1 / 2| |a₁ - 1 / 2|, hz_re.2]⟩
  have hB : |w.re - 1 / 2| ≤ B := abs_le.mpr
    ⟨by linarith [neg_abs_le (b₀ - 1 / 2), le_max_left |b₀ - 1 / 2| |b₁ - 1 / 2|, hw_re.1],
     by linarith [le_abs_self (b₁ - 1 / 2), le_max_right |b₀ - 1 / 2| |b₁ - 1 / 2|, hw_re.2]⟩
  have hz_pow : |x + z.im| ^ (z.re - 1 / 2) ≤ (2 : ℝ) ^ A * |x| ^ (z.re - 1 / 2) := by
    rw [show |x + z.im| = (|x + z.im| / |x|) * |x| from (div_mul_cancel₀ _ hx_pos.ne').symm,
      Real.mul_rpow (by positivity) hx_pos.le]
    have h1 := rpow_le_two_rpow_abs ((le_div_iff₀ hx_pos).mpr (by linarith))
      ((div_le_iff₀ hx_pos).mpr hzx_hi) (z.re - 1 / 2)
    have h2 : (2 : ℝ) ^ |z.re - 1 / 2| ≤ (2 : ℝ) ^ A :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hA
    exact mul_le_mul_of_nonneg_right (h1.trans h2) (Real.rpow_nonneg hx_pos.le _)
  have hw_pow : (2 : ℝ) ^ (-B) * |x| ^ (w.re - 1 / 2) ≤ |x + w.im| ^ (w.re - 1 / 2) := by
    rw [show |x + w.im| = (|x + w.im| / |x|) * |x| from (div_mul_cancel₀ _ hx_pos.ne').symm,
      Real.mul_rpow (by positivity) hx_pos.le]
    have h1 := two_rpow_neg_abs_le_rpow ((le_div_iff₀ hx_pos).mpr (by linarith))
      ((div_le_iff₀ hx_pos).mpr hwx_hi) (w.re - 1 / 2)
    have h2 : (2 : ℝ) ^ (-B) ≤ (2 : ℝ) ^ (-|w.re - 1 / 2|) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hB)
    exact mul_le_mul_of_nonneg_right (h2.trans h1) (Real.rpow_nonneg hx_pos.le _)
  have hpow_ratio : |x + z.im| ^ (z.re - 1 / 2) / |x + w.im| ^ (w.re - 1 / 2) ≤
      (2 : ℝ) ^ (A + B) * |x| ^ (-d) := by
    have hbase : |x| ^ (z.re - 1 / 2) / |x| ^ (w.re - 1 / 2) ≤ |x| ^ (-d) := by
      rw [← Real.rpow_sub hx_pos, show z.re - 1 / 2 - (w.re - 1 / 2) = z.re - w.re by ring]
      exact Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith [hz_re.2, hw_re.1])
    calc |x + z.im| ^ (z.re - 1 / 2) / |x + w.im| ^ (w.re - 1 / 2)
        ≤ ((2 : ℝ) ^ A * |x| ^ (z.re - 1 / 2)) / ((2 : ℝ) ^ (-B) * |x| ^ (w.re - 1 / 2)) :=
          div_le_div₀ (by positivity) hz_pow (by positivity) hw_pow
      _ = (2 : ℝ) ^ (A + B) * (|x| ^ (z.re - 1 / 2) / |x| ^ (w.re - 1 / 2)) := by
          rw [Real.rpow_add two_pos, Real.rpow_neg two_pos.le]; field_simp
      _ ≤ (2 : ℝ) ^ (A + B) * |x| ^ (-d) := by gcongr
  have h1x : |x| ^ (-d) ≤ (2 : ℝ) ^ d * (1 + |x|) ^ (-d) := by
    have hle := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + |x|)
      (by linarith : 1 + |x| ≤ 2 * |x|) (by linarith : -d ≤ 0)
    rw [Real.mul_rpow two_pos.le hx_pos.le] at hle
    calc |x| ^ (-d) = (2 : ℝ) ^ d * ((2 : ℝ) ^ (-d) * |x| ^ (-d)) := by
          rw [← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]
      _ ≤ (2 : ℝ) ^ d * (1 + |x|) ^ (-d) := by gcongr
  calc ‖Gamma (z + (x : ℂ) * I) / Gamma (w + (x : ℂ) * I)‖
      ≤ (u₁ / l₂) * ((2 : ℝ) ^ (A + B) * |x| ^ (-d)) * Real.exp (π * M) :=
        hdiv.trans (by gcongr)
    _ ≤ (u₁ / l₂) * ((2 : ℝ) ^ (A + B) * ((2 : ℝ) ^ d * (1 + |x|) ^ (-d))) *
          Real.exp (π * M) := by gcongr
    _ = (u₁ / l₂) * (2 : ℝ) ^ (A + B) * Real.exp (π * M) * (2 : ℝ) ^ d *
          (1 + |x|) ^ (-d) := by ring

/-- Uniform polynomial bound for `‖Gamma (z + x * I) / Gamma (w + x * I)‖` when `z, w` range over
compact boxes in the open right half-plane with `0 < b₀ - a₁`. -/
private lemma exists_uniform_vertical_Gamma_div_bound {a₀ a₁ b₀ b₁ M : ℝ}
    (ha₀ : 0 < a₀) (ha : a₀ ≤ a₁) (hb₀ : 0 < b₀) (hb : b₀ ≤ b₁) (hM : 0 ≤ M) (hd : a₁ < b₀) :
    ∃ C > 0, ∀ z : ℂ, z.re ∈ Icc a₀ a₁ → |z.im| ≤ M →
      ∀ w : ℂ, w.re ∈ Icc b₀ b₁ → |w.im| ≤ M →
        ∀ x : ℝ, ‖Gamma (z + (x : ℂ) * I) / Gamma (w + (x : ℂ) * I)‖ ≤
          C * (1 + |x|) ^ (-(b₀ - a₁)) := by
  set d : ℝ := b₀ - a₁
  have hd_pos : 0 < d := sub_pos.mpr hd
  set R : ℝ := max 2 (2 * M)
  have hR_ge2 : 2 ≤ R := le_max_left _ _
  obtain ⟨C_tail, _, htail⟩ :=
    exists_uniform_vertical_Gamma_div_tail_bound (a₀ := a₀) (b₁ := b₁) (M := M) hd
  let Kz : Set ℂ := {z : ℂ | z.re ∈ Icc a₀ a₁ ∧ |z.im| ≤ M}
  let Kw : Set ℂ := {w : ℂ | w.re ∈ Icc b₀ b₁ ∧ |w.im| ≤ M}
  let K : Set ((ℂ × ℂ) × ℝ) := (Kz ×ˢ Kw) ×ˢ Icc (-R) R
  have hK_compact : IsCompact K :=
    ((isCompact_re_im_box a₀ a₁ M).prod (isCompact_re_im_box b₀ b₁ M)).prod isCompact_Icc
  have hK_ne : K.Nonempty :=
    ⟨(((a₀ : ℂ), (b₀ : ℂ)), 0),
      ⟨⟨⟨left_mem_Icc.mpr ha, by simpa using hM⟩, ⟨left_mem_Icc.mpr hb, by simpa using hM⟩⟩,
        ⟨by linarith, by linarith⟩⟩⟩
  let g : (ℂ × ℂ) × ℝ → ℝ :=
    fun t ↦ ‖Gamma (t.1.1 + (t.2 : ℂ) * I) / Gamma (t.1.2 + (t.2 : ℂ) * I)‖
  have hg_cont : ContinuousOn g K := by
    refine ContinuousOn.norm (ContinuousOn.div ?_ ?_ fun t ht ↦ ?_)
    · refine fun t ht ↦ ?_
      have hd₁ := differentiableAt_Gamma_of_re_pos (z := t.1.1 + (t.2 : ℂ) * I)
        (by simpa using lt_of_lt_of_le ha₀ ht.1.1.1.1)
      have harg : Continuous fun q : (ℂ × ℂ) × ℝ ↦ q.1.1 + (q.2 : ℂ) * I := by fun_prop
      exact (hd₁.continuousAt.comp (f := fun q : (ℂ × ℂ) × ℝ ↦ q.1.1 + (q.2 : ℂ) * I)
        harg.continuousAt).continuousWithinAt
    · refine fun t ht ↦ ?_
      have hd₂ := differentiableAt_Gamma_of_re_pos (z := t.1.2 + (t.2 : ℂ) * I)
        (by simpa using lt_of_lt_of_le hb₀ ht.1.2.1.1)
      have harg : Continuous fun q : (ℂ × ℂ) × ℝ ↦ q.1.2 + (q.2 : ℂ) * I := by fun_prop
      exact (hd₂.continuousAt.comp (f := fun q : (ℂ × ℂ) × ℝ ↦ q.1.2 + (q.2 : ℂ) * I)
        harg.continuousAt).continuousWithinAt
    · exact Gamma_ne_zero_of_re_pos (by simpa using lt_of_lt_of_le hb₀ ht.1.2.1.1)
  obtain ⟨t_max, _, ht_max⟩ := hK_compact.exists_isMaxOn hK_ne hg_cont
  set C_comp : ℝ := max 1 (g t_max) * (1 + R) ^ d
  have hC_comp_pos : 0 < C_comp := by positivity
  refine ⟨max C_comp C_tail, lt_max_of_lt_left hC_comp_pos, fun z hz_re hz_im w hw_re hw_im x ↦ ?_⟩
  rcases le_or_gt |x| R with hxR | hxR
  · have hle : g ((z, w), x) ≤ max 1 (g t_max) :=
      (ht_max ⟨⟨⟨hz_re, hz_im⟩, ⟨hw_re, hw_im⟩⟩, abs_le.mp hxR⟩).trans (le_max_right _ _)
    have hrpow : (1 + R) ^ (-d) ≤ (1 + |x|) ^ (-d) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    calc ‖Gamma (z + (x : ℂ) * I) / Gamma (w + (x : ℂ) * I)‖
        ≤ max 1 (g t_max) * ((1 + R) ^ d * (1 + R) ^ (-d)) := by
          rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, mul_one]; exact hle
      _ ≤ max 1 (g t_max) * ((1 + R) ^ d * (1 + |x|) ^ (-d)) := by gcongr
      _ = C_comp * (1 + |x|) ^ (-d) := by ring
      _ ≤ max C_comp C_tail * (1 + |x|) ^ (-d) := by gcongr; exact le_max_left _ _
  · exact (htail z hz_re hz_im w hw_re hw_im x hxR).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _))

private lemma continuous_betaIntegral_vertical_add {p q : ℂ} (hp : 0 < p.re) (hq : 0 < q.re) :
    Continuous (fun x : ℝ ↦ betaIntegral (p + (x : ℂ) * I) q) := by
  have heq : (fun x : ℝ ↦ betaIntegral (p + (x : ℂ) * I) q) =
      (fun x : ℝ ↦ Gamma (p + (x : ℂ) * I) * Gamma q / Gamma (p + (x : ℂ) * I + q)) := by
    ext x
    exact betaIntegral_eq_Gamma_mul_Gamma_div (by simpa using hp) hq
  rw [heq]
  refine Continuous.div (Continuous.mul ?_ continuous_const) ?_ fun x ↦ ?_
  · refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    have hd := differentiableAt_Gamma_of_re_pos (z := p + (x : ℂ) * I) (by simpa using hp)
    have harg : Continuous fun y : ℝ ↦ p + (y : ℂ) * I := by fun_prop
    exact hd.continuousAt.comp (f := fun y : ℝ ↦ p + (y : ℂ) * I) harg.continuousAt
  · refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    have hd := differentiableAt_Gamma_of_re_pos (z := p + (x : ℂ) * I + q)
      (by simpa using add_pos hp hq)
    have harg : Continuous fun y : ℝ ↦ p + (y : ℂ) * I + q := by fun_prop
    exact hd.continuousAt.comp (f := fun y : ℝ ↦ p + (y : ℂ) * I + q) harg.continuousAt
  · exact Gamma_ne_zero_of_re_pos (by simpa using add_pos hp hq)

private lemma continuous_betaIntegral_vertical_sub {r s : ℂ} (hr : 0 < r.re) (hs : 0 < s.re) :
    Continuous (fun x : ℝ ↦ betaIntegral (r - (x : ℂ) * I) s) := by
  have h := (continuous_betaIntegral_vertical_add hr hs).comp continuous_neg
  refine h.congr fun x ↦ ?_
  simp [Function.comp_apply, sub_eq_add_neg]

private lemma exists_betaIntegral_vertical_bound {p q : ℂ} (hp : 0 < p.re) (hq : 0 < q.re) :
    ∃ C > 0, ∀ x : ℝ, ‖betaIntegral (p + (x : ℂ) * I) q‖ ≤ C * (1 + ‖x‖) ^ (-q.re) := by
  set M : ℝ := max |p.im| |(p + q).im|
  obtain ⟨C₀, hC₀, hbound⟩ := exists_uniform_vertical_Gamma_div_bound
    (a₀ := p.re) (a₁ := p.re) (b₀ := (p + q).re) (b₁ := (p + q).re) (M := M)
    hp le_rfl (by simp [add_pos hp hq]) le_rfl (by positivity) (by simp [hq])
  refine ⟨C₀ * ‖Gamma q‖ + 1, by positivity, fun x ↦ ?_⟩
  have hbeq : betaIntegral (p + (x : ℂ) * I) q =
      (Gamma (p + (x : ℂ) * I) / Gamma ((p + q) + (x : ℂ) * I)) * Gamma q := by
    rw [betaIntegral_eq_Gamma_mul_Gamma_div (by simpa using hp) hq]
    have : p + (x : ℂ) * I + q = (p + q) + (x : ℂ) * I := by ring
    rw [this, div_mul_eq_mul_div]
  rw [hbeq, norm_mul]
  have hb := hbound p ⟨le_rfl, le_rfl⟩ (le_max_left _ _) (p + q) ⟨le_rfl, le_rfl⟩
    (le_max_right _ _) x
  rw [show (p + q).re - p.re = q.re by simp, ← Real.norm_eq_abs] at hb
  have h1 := mul_le_mul_of_nonneg_right hb (norm_nonneg (Gamma q))
  have hrpow_nn : 0 ≤ (1 + ‖x‖) ^ (-q.re) := Real.rpow_nonneg (by positivity) _
  linarith [mul_comm (C₀ * (1 + ‖x‖) ^ (-q.re)) ‖Gamma q‖]

private lemma exists_betaIntegral_vertical_sub_ball_bound {r s₀ : ℂ} {ρ : ℝ}
    (hr : 0 < r.re) (hρ : 0 < ρ) (ha : 0 < s₀.re - ρ) :
    ∃ C > 0, ∀ s ∈ closedBall s₀ ρ, ∀ x : ℝ,
      ‖betaIntegral (r - (x : ℂ) * I) s‖ ≤ C * (1 + ‖x‖) ^ (-(s₀.re - ρ)) := by
  set a : ℝ := s₀.re - ρ
  set b : ℝ := s₀.re + ρ
  set M : ℝ := max |r.im| (|r.im| + |s₀.im| + ρ)
  obtain ⟨C₀, hC₀, hbound⟩ := exists_uniform_vertical_Gamma_div_bound
    (a₀ := r.re) (a₁ := r.re) (b₀ := r.re + a) (b₁ := r.re + b) (M := M)
    hr le_rfl (by linarith) (by linarith) (by positivity) (by linarith)
  have hΓ_cont : ContinuousOn (fun s : ℂ ↦ ‖Gamma s‖) (closedBall s₀ ρ) := by
    refine ContinuousOn.norm fun s hs ↦ ?_
    have hs_re : 0 < s.re := by
      have hdist : |s.re - s₀.re| ≤ ρ :=
        (abs_re_le_norm (s - s₀)).trans (mem_closedBall_iff_norm.mp hs)
      linarith [(abs_le.mp hdist).1]
    exact (differentiableAt_Gamma_of_re_pos hs_re).continuousAt.continuousWithinAt
  obtain ⟨s_max, _, hs_max⟩ :=
    (isCompact_closedBall s₀ ρ).exists_isMaxOn ⟨s₀, mem_closedBall_self hρ.le⟩ hΓ_cont
  refine ⟨C₀ * ‖Gamma s_max‖ + 1, by positivity, fun s hs x ↦ ?_⟩
  have hdist : ‖s - s₀‖ ≤ ρ := mem_closedBall_iff_norm.mp hs
  have hre_diff : |s.re - s₀.re| ≤ ρ := (abs_re_le_norm (s - s₀)).trans hdist
  have him_diff : |s.im - s₀.im| ≤ ρ := (abs_im_le_norm (s - s₀)).trans hdist
  have hs_re_lo : a ≤ s.re := by linarith [(abs_le.mp hre_diff).1]
  have hs_re_hi : s.re ≤ b := by linarith [(abs_le.mp hre_diff).2]
  have hs_pos : 0 < s.re := by linarith
  have hrs_im : |(r + s).im| ≤ M := by
    have h1 : |s.im| ≤ |s₀.im| + ρ := by
      have := (abs_le.mp him_diff).1; have := (abs_le.mp him_diff).2
      rw [abs_le]; constructor <;> linarith [neg_abs_le s₀.im, le_abs_self s₀.im]
    calc |(r + s).im| = |r.im + s.im| := by simp
      _ ≤ |r.im| + |s.im| := abs_add_le _ _
      _ ≤ |r.im| + |s₀.im| + ρ := by linarith
      _ ≤ M := le_max_right _ _
  have hbeq : betaIntegral (r - (x : ℂ) * I) s =
      (Gamma (r + ((-x : ℝ) : ℂ) * I) / Gamma ((r + s) + ((-x : ℝ) : ℂ) * I)) * Gamma s := by
    rw [betaIntegral_eq_Gamma_mul_Gamma_div (by simpa using hr) hs_pos,
      show r - (x : ℂ) * I = r + ((-x : ℝ) : ℂ) * I by push_cast; ring,
      show r + ((-x : ℝ) : ℂ) * I + s = (r + s) + ((-x : ℝ) : ℂ) * I by ring,
      mul_div_right_comm]
  rw [hbeq, norm_mul]
  have hb := hbound r ⟨le_rfl, le_rfl⟩ (le_max_left _ _) (r + s)
    ⟨by simpa using hs_re_lo, by simpa using hs_re_hi⟩ hrs_im (-x)
  rw [show r.re + a - r.re = a by ring, abs_neg, ← Real.norm_eq_abs] at hb
  have hΓ_le : ‖Gamma s‖ ≤ ‖Gamma s_max‖ := hs_max hs
  have h1 := mul_le_mul hb hΓ_le (norm_nonneg _) (by positivity)
  have hrpow_nn : 0 ≤ (1 + ‖x‖) ^ (-a) := Real.rpow_nonneg (by positivity) _
  linarith [mul_comm (C₀ * (1 + ‖x‖) ^ (-a)) ‖Gamma s_max‖]

end Helpers

section BetaParseval

/-- Lebesgue integrability of the vertical Beta-function product
`x ↦ B(p + x * I, q) * B(r - x * I, s)` whenever `0 < p.re`, `0 < q.re`, `0 < r.re`, `0 < s.re`,
and `1 < (q + s).re`. -/
theorem integrable_betaIntegral_mul_betaIntegral {p q r s : ℂ}
    (hp : 0 < p.re) (hq : 0 < q.re) (hr : 0 < r.re) (hs : 0 < s.re) (hqs : 1 < (q + s).re) :
    Integrable
      (fun x : ℝ ↦ betaIntegral (p + (x : ℂ) * I) q * betaIntegral (r - (x : ℂ) * I) s) := by
  obtain ⟨Cp, hCp, hbp⟩ := exists_betaIntegral_vertical_bound hp hq
  obtain ⟨Cr, hCr, hbr⟩ := exists_betaIntegral_vertical_bound hr hs
  have hcont : Continuous
      (fun x : ℝ ↦ betaIntegral (p + (x : ℂ) * I) q * betaIntegral (r - (x : ℂ) * I) s) :=
    (continuous_betaIntegral_vertical_add hp hq).mul (continuous_betaIntegral_vertical_sub hr hs)
  have hdom : Integrable (fun x : ℝ ↦ (Cp * Cr) * (1 + ‖x‖) ^ (-(q + s).re)) :=
    (integrable_one_add_norm (E := ℝ) (r := (q + s).re) (by simpa using hqs)).const_mul (Cp * Cr)
  refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  have hbr' : ‖betaIntegral (r - (x : ℂ) * I) s‖ ≤ Cr * (1 + ‖x‖) ^ (-s.re) := by
    have h := hbr (-x)
    simpa [sub_eq_add_neg] using h
  rw [norm_mul]
  calc ‖betaIntegral (p + (x : ℂ) * I) q‖ * ‖betaIntegral (r - (x : ℂ) * I) s‖
      ≤ (Cp * (1 + ‖x‖) ^ (-q.re)) * (Cr * (1 + ‖x‖) ^ (-s.re)) :=
        mul_le_mul (hbp x) hbr' (norm_nonneg _) (by positivity)
    _ = (Cp * Cr) * ((1 + ‖x‖) ^ (-q.re) * (1 + ‖x‖) ^ (-s.re)) := by ring
    _ = (Cp * Cr) * (1 + ‖x‖) ^ (-(q + s).re) := by
        rw [← Real.rpow_add (by positivity)]; congr 2; simp; ring

private def betaKernel (q : ℂ) : ℝ → ℂ :=
  Set.indicator (Set.Ioo (0 : ℝ) 1) fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (q - 1)

private lemma mellin_betaKernel (q z : ℂ) : mellin (betaKernel q) z = betaIntegral z q := by
  rw [mellin, betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi 0 := fun _ ht ↦ ht.1
  have hind : (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • betaKernel q t) =
      Set.indicator (Set.Ioo (0 : ℝ) 1)
        (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) * (1 - (t : ℂ)) ^ (q - 1)) := by
    ext t
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
    · simp [betaKernel, ht, smul_eq_mul]
    · simp [betaKernel, ht]
  rw [hind, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub]

private lemma mellinConvergent_betaKernel {σ : ℝ} {q : ℂ} (hσ : 0 < σ) (hq : 0 < q.re) :
    MellinConvergent (betaKernel q) σ := by
  have hint : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ ((σ : ℂ) - 1) * (1 - (t : ℂ)) ^ (q - 1))
      (Set.Ioo (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (betaIntegral_convergent (by simpa using hσ) hq)
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi 0 := fun _ ht ↦ ht.1
  have hind : (fun t : ℝ ↦ (t : ℂ) ^ ((σ : ℂ) - 1) • betaKernel q t) =
      Set.indicator (Set.Ioo (0 : ℝ) 1)
        (fun t : ℝ ↦ (t : ℂ) ^ ((σ : ℂ) - 1) * (1 - (t : ℂ)) ^ (q - 1)) := by
    ext t
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
    · simp [betaKernel, ht, smul_eq_mul]
    · simp [betaKernel, ht]
  change IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ ((σ : ℂ) - 1) • betaKernel q t) (Set.Ioi 0) volume
  rw [hind, IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
    Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hsub]
  exact hint

private lemma memLp_two_mellinMeasure_betaKernel {σ : ℝ} {q : ℂ} (hσ : 0 < σ)
    (hq : 1 / 2 < q.re) : MemLp (betaKernel q) 2 (mellinMeasure σ) := by
  rw [memLp_two_mellinMeasure_iff_rpow_smul]
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi 0 := fun _ ht ↦ ht.1
  have hcont_pow : ContinuousOn (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (q - 1)) (Set.Ioo 0 1) :=
    continuousOn_of_forall_continuousAt fun t ht ↦
      (Complex.continuousAt_ofReal_cpow_const (1 - t) (q - 1)
        (Or.inr (sub_pos.mpr ht.2).ne')).comp (f := fun u : ℝ ↦ 1 - u) (by fun_prop)
  have hmeas_q : AEStronglyMeasurable (betaKernel q) (volume.restrict (Set.Ioi 0)) := by
    rw [betaKernel, aestronglyMeasurable_indicator_iff measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hsub]
    exact hcont_pow.aestronglyMeasurable measurableSet_Ioo
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (σ - 1 / 2) • betaKernel q t)
      (volume.restrict (Set.Ioi 0)) :=
    (measurable_id.pow_const (σ - 1 / 2)).aestronglyMeasurable.smul hmeas_q
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hint_c : IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ ((2 * σ : ℂ) - 1) * (1 - (t : ℂ)) ^ ((2 * q.re - 1 : ℂ) - 1))
      (Set.Ioo (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (betaIntegral_convergent (by simp [hσ]) (by simp; linarith))
  have hint_r : IntegrableOn
      (fun t : ℝ ↦ ‖(t : ℂ) ^ ((2 * σ : ℂ) - 1) * (1 - (t : ℂ)) ^ ((2 * q.re - 1 : ℂ) - 1)‖)
      (Set.Ioo (0 : ℝ) 1) volume := hint_c.norm
  have hnorm_ind : IntegrableOn
      (Set.indicator (Set.Ioo (0 : ℝ) 1)
        (fun t : ℝ ↦ ‖(t : ℂ) ^ ((2 * σ : ℂ) - 1) * (1 - (t : ℂ)) ^ ((2 * q.re - 1 : ℂ) - 1)‖))
      (Set.Ioi 0) volume := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hsub]
    exact hint_r
  refine hnorm_ind.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
  · have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    rw [Set.indicator_of_mem ht, betaKernel, Set.indicator_of_mem ht, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg ht0.le _), Complex.norm_cpow_eq_rpow_re_of_pos h1t,
      norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
      show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos h1t, mul_pow, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul ht0.le, ← Real.rpow_natCast _ 2, ← Real.rpow_mul h1t.le]
    congr 2 <;> simp <;> ring
  · simp [betaKernel, ht]

/-- Step 1 of Beta–Parseval: exact evaluation in the $L^2$ strip `1 / 2 < q.re`, `1 / 2 < s.re`. -/
private lemma integral_betaIntegral_mul_betaIntegral_of_half_lt {p q r s : ℂ}
    (hp : 0 < p.re) (hq : 1 / 2 < q.re) (hr : 0 < r.re) (hs : 1 / 2 < s.re) :
    ∫ x : ℝ, betaIntegral (p + (x : ℂ) * I) q * betaIntegral (r - (x : ℂ) * I) s =
      (2 * Real.pi : ℂ) * betaIntegral (p + r) (q + s - 1) := by
  have hparseval := integral_cpow_mul_eq_mellin_parseval
    (f := betaKernel q) (g := betaKernel s) (w := p + r) (σ := p.re)
    (mellinConvergent_betaKernel hp (by linarith))
    (memLp_two_mellinMeasure_betaKernel hp hq)
    (by simpa [Complex.add_re] using mellinConvergent_betaKernel hr (by linarith))
    (by simpa [Complex.add_re] using memLp_two_mellinMeasure_betaKernel hr hs)
  have hlhs : (∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ (p + r - 1) * betaKernel q t * betaKernel s t) =
      betaIntegral (p + r) (q + s - 1) := by
    rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi 0 := fun _ ht ↦ ht.1
    have hind : (fun t : ℝ ↦ (t : ℂ) ^ (p + r - 1) * betaKernel q t * betaKernel s t) =
        Set.indicator (Set.Ioo (0 : ℝ) 1)
          (fun t : ℝ ↦ (t : ℂ) ^ (p + r - 1) * (1 - (t : ℂ)) ^ (q + s - 1 - 1)) := by
      ext t
      by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
      · have h1t : ((1 - t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sub_pos.mpr ht.2).ne'
        rw [betaKernel, betaKernel, Set.indicator_of_mem ht, Set.indicator_of_mem ht,
          Set.indicator_of_mem ht, mul_assoc, ← cpow_add _ _ h1t]
        push_cast; congr 2; ring
      · simp [betaKernel, ht]
    rw [hind, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub]
  have hrhs : (∫ y : ℝ, mellin (betaKernel q) ((p.re : ℂ) + (y : ℂ) * I) *
      mellin (betaKernel s) ((p + r) - ((p.re : ℂ) + (y : ℂ) * I))) =
      ∫ x : ℝ, betaIntegral (p + (x : ℂ) * I) q * betaIntegral (r - (x : ℂ) * I) s := by
    simp_rw [mellin_betaKernel]
    rw [← MeasureTheory.integral_add_right_eq_self
      (fun y : ℝ ↦ betaIntegral ((p.re : ℂ) + (y : ℂ) * I) q *
        betaIntegral (p + r - ((p.re : ℂ) + (y : ℂ) * I)) s) p.im]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    have hpx : (p.re : ℂ) + ((x + p.im : ℝ) : ℂ) * I = p + (x : ℂ) * I := by
      apply Complex.ext <;> simp [add_comm]
    rw [hpx, show p + r - (p + (x : ℂ) * I) = r - (x : ℂ) * I by ring]
  rw [hlhs, hrhs] at hparseval
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hmul := congrArg ((2 * Real.pi : ℂ) * ·) hparseval
  rw [← mul_assoc, mul_inv_cancel₀ h2pi, one_mul] at hmul
  exact hmul.symm

/-- Holomorphicity of `s ↦ ∫ x, B(p + x * I, q) * B(r - x * I, s)` on
`{s | max 0 (1 - q.re) < s.re}`. -/
private lemma differentiableOn_integral_betaIntegral_s {p q r : ℂ}
    (hp : 0 < p.re) (hq : 0 < q.re) (hr : 0 < r.re) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ ∫ x : ℝ, betaIntegral (p + (x : ℂ) * I) q * betaIntegral (r - (x : ℂ) * I) s)
      {s : ℂ | max 0 (1 - q.re) < s.re} := by
  intro s₀ hs₀
  set m : ℝ := s₀.re - max 0 (1 - q.re) with hm_def
  have hm : 0 < m := sub_pos.mpr hs₀
  set δ : ℝ := m / 3 with hδ_def
  have hδ : 0 < δ := by positivity
  set a : ℝ := s₀.re - 2 * δ with ha_def
  have ha_pos : 0 < a := by
    have : 0 ≤ max 0 (1 - q.re) := le_max_left _ _
    linarith [hm_def, hδ_def, ha_def]
  have hqa : 1 < q.re + a := by
    have : 1 - q.re ≤ max 0 (1 - q.re) := le_max_right _ _
    linarith [hm_def, hδ_def, ha_def]
  obtain ⟨Cp, hCp, hbp⟩ := exists_betaIntegral_vertical_bound hp hq
  obtain ⟨Cr, hCr, hbr⟩ := exists_betaIntegral_vertical_sub_ball_bound (r := r) (s₀ := s₀)
    (ρ := 2 * δ) hr (by linarith) (by simpa [a] using ha_pos)
  let F : ℂ → ℝ → ℂ := fun s x ↦
    betaIntegral (p + (x : ℂ) * I) q * betaIntegral (r - (x : ℂ) * I) s
  have hF_diff : ∀ (x : ℝ) (s : ℂ), 0 < s.re → DifferentiableAt ℂ (F · x) s := by
    intro x s hs
    have heq : (F · x) =ᶠ[𝓝 s] fun z ↦
        betaIntegral (p + (x : ℂ) * I) q *
          (Gamma (r - (x : ℂ) * I) * Gamma z / Gamma (r - (x : ℂ) * I + z)) := by
      have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [hopen.mem_nhds hs] with z hz
      dsimp only [F]
      rw [betaIntegral_eq_Gamma_mul_Gamma_div (by simpa using hr) hz]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
    have hre2 : 0 < (r - (x : ℂ) * I + s).re := by simpa using add_pos hr hs
    exact (differentiableAt_const _).mul
      (((differentiableAt_const _).mul (differentiableAt_Gamma_of_re_pos hs)).div
        ((differentiableAt_Gamma_of_re_pos hre2).comp s
          ((differentiableAt_const _).add differentiableAt_id))
        (Gamma_ne_zero_of_re_pos hre2))
  have hball_re : ∀ s ∈ closedBall s₀ (2 * δ), a ≤ s.re := fun s hs ↦ by
    have hdist : |s.re - s₀.re| ≤ 2 * δ :=
      (abs_re_le_norm (s - s₀)).trans (mem_closedBall_iff_norm.mp hs)
    linarith [(abs_le.mp hdist).1, ha_def]
  have hF_bound : ∀ (x : ℝ), ∀ s ∈ closedBall s₀ (2 * δ),
      ‖F s x‖ ≤ (Cp * Cr) * (1 + ‖x‖) ^ (-(q.re + a)) := by
    intro x s hs
    rw [norm_mul]
    calc ‖betaIntegral (p + (x : ℂ) * I) q‖ * ‖betaIntegral (r - (x : ℂ) * I) s‖
        ≤ (Cp * (1 + ‖x‖) ^ (-q.re)) * (Cr * (1 + ‖x‖) ^ (-a)) :=
          mul_le_mul (hbp x) (hbr s hs x) (norm_nonneg _) (by positivity)
      _ = (Cp * Cr) * ((1 + ‖x‖) ^ (-q.re) * (1 + ‖x‖) ^ (-a)) := by ring
      _ = (Cp * Cr) * (1 + ‖x‖) ^ (-(q.re + a)) := by
          rw [← Real.rpow_add (by positivity)]; congr 2; ring
  have hderiv_bound : ∀ (x : ℝ), ∀ s ∈ ball s₀ δ,
      ‖deriv (F · x) s‖ ≤ (Cp * Cr / δ) * (1 + ‖x‖) ^ (-(q.re + a)) := by
    intro x s hs
    have hsub : closedBall s δ ⊆ closedBall s₀ (2 * δ) := fun z hz ↦ by
      rw [mem_closedBall] at hz ⊢
      linarith [dist_triangle z s s₀, mem_ball.mp hs]
    have hdiff_on : DiffContOnCl ℂ (F · x) (ball s δ) := by
      refine DifferentiableOn.diffContOnCl fun z hz ↦ ?_
      rw [closure_ball s hδ.ne'] at hz
      exact (hF_diff x z (lt_of_lt_of_le ha_pos (hball_re z (hsub hz)))).differentiableWithinAt
    simpa [mul_div_right_comm] using norm_deriv_le_of_forall_mem_sphere_norm_le hδ hdiff_on
      fun z hz ↦ hF_bound x z (hsub (sphere_subset_closedBall hz))
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) volume := by
    filter_upwards [ball_mem_nhds s₀ hδ] with s hs
    have hs_re : 0 < s.re := lt_of_lt_of_le ha_pos (hball_re s (ball_subset_closedBall
      (ball_subset_ball (by linarith) hs)))
    exact ((continuous_betaIntegral_vertical_add hp hq).mul
      (continuous_betaIntegral_vertical_sub hr hs_re)).aestronglyMeasurable
  have hF_int : Integrable (F s₀) volume :=
    integrable_betaIntegral_mul_betaIntegral hp hq hr
      (lt_of_le_of_lt (le_max_left _ _) hs₀)
      (by have : 1 - q.re < s₀.re := lt_of_le_of_lt (le_max_right _ _) hs₀; simp; linarith)
  have hF'_meas : AEStronglyMeasurable (fun x : ℝ ↦ deriv (F · x) s₀) volume := by
    let seq : ℕ → ℝ → ℂ := fun n x ↦
      ((((n + 1 : ℕ) : ℝ) : ℂ)) * (F (s₀ + ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) x - F s₀ x)
    have hseq_meas : ∀ n : ℕ, AEStronglyMeasurable (seq n) volume := fun n ↦ by
      have h0 : 0 < s₀.re := lt_of_le_of_lt (le_max_left _ _) hs₀
      have hs_re : 0 < (s₀ + ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)).re := by
        rw [add_re, ofReal_re]
        have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
        linarith
      exact (continuous_const.mul
        (((continuous_betaIntegral_vertical_add hp hq).mul
          (continuous_betaIntegral_vertical_sub hr hs_re)).sub
        ((continuous_betaIntegral_vertical_add hp hq).mul
          (continuous_betaIntegral_vertical_sub hr h0)))).aestronglyMeasurable
    refine aestronglyMeasurable_of_tendsto_ae atTop hseq_meas (.of_forall fun x ↦ ?_)
    have h0 : 0 < s₀.re := lt_of_le_of_lt (le_max_left _ _) hs₀
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp (hF_diff x s₀ h0).hasDerivAt
    have hinv : Tendsto (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (.of_forall fun n ↦ ?_)
      · have hreal : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        have hcomp := (Complex.continuous_ofReal.tendsto 0).comp hreal
        rwa [ofReal_zero] at hcomp
      · exact ofReal_ne_zero.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
    refine (hslope.comp hinv).congr fun n ↦ ?_
    simp only [seq, Function.comp_apply, smul_eq_mul, ← ofReal_inv, inv_inv]
  have hbound_int : Integrable (fun x : ℝ ↦ (Cp * Cr / δ) * (1 + ‖x‖) ^ (-(q.re + a))) volume :=
    (integrable_one_add_norm (E := ℝ) (r := q.re + a) (by simpa using hqa)).const_mul _
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds s₀ hδ) hF_meas hF_int hF'_meas
    (.of_forall hderiv_bound) hbound_int
    (.of_forall fun x s hs ↦
      (hF_diff x s (lt_of_lt_of_le ha_pos
        (hball_re s (ball_subset_closedBall (ball_subset_ball (by linarith) hs))))).hasDerivAt)
  exact hres.2.differentiableAt.differentiableWithinAt

/-- Analytic continuation of Beta–Parseval in `s` from `{s | max (1 / 2) (1 - q.re) < s.re}` to
`{s | max 0 (1 - q.re) < s.re}`. -/
private lemma integral_betaIntegral_mul_betaIntegral_extend_s {p q r : ℂ}
    (hp : 0 < p.re) (hq : 0 < q.re) (hr : 0 < r.re)
    (hbase : ∀ s : ℂ, max (1 / 2) (1 - q.re) < s.re →
      ∫ x : ℝ, betaIntegral (p + (x : ℂ) * I) q * betaIntegral (r - (x : ℂ) * I) s =
        (2 * Real.pi : ℂ) * betaIntegral (p + r) (q + s - 1)) :
    ∀ s : ℂ, max 0 (1 - q.re) < s.re →
      ∫ x : ℝ, betaIntegral (p + (x : ℂ) * I) q * betaIntegral (r - (x : ℂ) * I) s =
        (2 * Real.pi : ℂ) * betaIntegral (p + r) (q + s - 1) := by
  let U : Set ℂ := {s : ℂ | max 0 (1 - q.re) < s.re}
  let V : Set ℂ := {s : ℂ | max (1 / 2) (1 - q.re) < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hV_open : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
  have hU_preconn : IsPreconnected U := (convex_halfSpace_re_gt (max 0 (1 - q.re))).isPreconnected
  let f : ℂ → ℂ := fun s ↦
    ∫ x : ℝ, betaIntegral (p + (x : ℂ) * I) q * betaIntegral (r - (x : ℂ) * I) s
  let g : ℂ → ℂ := fun s ↦ (2 * Real.pi : ℂ) * betaIntegral (p + r) (q + s - 1)
  have hf_an : AnalyticOnNhd ℂ f U :=
    (differentiableOn_integral_betaIntegral_s hp hq hr).analyticOnNhd hU_open
  have hg_diff : DifferentiableOn ℂ g U := by
    intro s hs
    have hqs : 0 < (q + s - 1).re := by
      have : 1 - q.re < s.re := lt_of_le_of_lt (le_max_right _ _) hs
      simp; linarith
    have hpr : 0 < (p + r).re := by simp [add_pos hp hr]
    have heq : g =ᶠ[𝓝 s] fun z ↦
        (2 * Real.pi : ℂ) * (Gamma (p + r) * Gamma (q + z - 1) / Gamma (p + r + (q + z - 1))) := by
      filter_upwards [hU_open.mem_nhds hs] with z hz
      have hqz : 0 < (q + z - 1).re := by
        have : 1 - q.re < z.re := lt_of_le_of_lt (le_max_right _ _) hz
        simp; linarith
      dsimp only [g]
      rw [betaIntegral_eq_Gamma_mul_Gamma_div hpr hqz]
    refine (DifferentiableAt.congr_of_eventuallyEq ?_ heq).differentiableWithinAt
    have htot : 0 < (p + r + (q + s - 1)).re := by
      have := add_pos hpr hqs
      simpa [add_assoc] using this
    exact (differentiableAt_const _).mul
      (((differentiableAt_const _).mul
          ((differentiableAt_Gamma_of_re_pos hqs).comp s
            (((differentiableAt_const _).add differentiableAt_id).sub
              (differentiableAt_const _)))).div
        ((differentiableAt_Gamma_of_re_pos htot).comp s ((differentiableAt_const _).add
          (((differentiableAt_const _).add differentiableAt_id).sub (differentiableAt_const _))))
        (Gamma_ne_zero_of_re_pos htot))
  have hg_an : AnalyticOnNhd ℂ g U := hg_diff.analyticOnNhd hU_open
  set s₀ : ℂ := ((max 1 (2 - q.re) : ℝ) : ℂ)
  have hs₀V : s₀ ∈ V := by
    change max (1 / 2) (1 - q.re) < max 1 (2 - q.re)
    exact max_lt (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
      (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  have hs₀U : s₀ ∈ U := by
    change max 0 (1 - q.re) < max 1 (2 - q.re)
    exact max_lt (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
      (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  have hfg : f =ᶠ[𝓝 s₀] g := by
    filter_upwards [hV_open.mem_nhds hs₀V] with s hs
    exact hbase s hs
  exact hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an hU_preconn hs₀U hfg

private lemma integral_betaIntegral_mul_betaIntegral_swap (p q r s : ℂ) :
    (∫ x : ℝ, betaIntegral (p + (x : ℂ) * I) q * betaIntegral (r - (x : ℂ) * I) s) =
      ∫ x : ℝ, betaIntegral (r + (x : ℂ) * I) s * betaIntegral (p - (x : ℂ) * I) q := by
  rw [← MeasureTheory.integral_neg_eq_self
    (fun x : ℝ ↦ betaIntegral (r + (x : ℂ) * I) s * betaIntegral (p - (x : ℂ) * I) q)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  push_cast
  rw [mul_comm]
  congr 2 <;> ring

/-- **Beta–Parseval vertical-line integral** (Ramanujan's Beta integral): for complex parameters
`p, q, r, s` with `0 < p.re`, `0 < q.re`, `0 < r.re`, `0 < s.re`, and `1 < (q + s).re`,
`∫ x : ℝ, betaIntegral (p + x * I) q * betaIntegral (r - x * I) s =
  (2 * Real.pi : ℂ) * betaIntegral (p + r) (q + s - 1)`. -/
theorem integral_betaIntegral_mul_betaIntegral {p q r s : ℂ}
    (hp : 0 < p.re) (hq : 0 < q.re) (hr : 0 < r.re) (hs : 0 < s.re) (hqs : 1 < (q + s).re) :
    ∫ x : ℝ, betaIntegral (p + (x : ℂ) * I) q * betaIntegral (r - (x : ℂ) * I) s =
      (2 * Real.pi : ℂ) * betaIntegral (p + r) (q + s - 1) := by
  have hstep1 : ∀ (p' q' r' s' : ℂ), 0 < p'.re → 1 / 2 < q'.re → 0 < r'.re → 0 < s'.re →
      1 < (q' + s').re →
      ∫ x : ℝ, betaIntegral (p' + (x : ℂ) * I) q' * betaIntegral (r' - (x : ℂ) * I) s' =
        (2 * Real.pi : ℂ) * betaIntegral (p' + r') (q' + s' - 1) := by
    intro p' q' r' s' hp' hq' hr' hs' hqs'
    refine integral_betaIntegral_mul_betaIntegral_extend_s hp' (by linarith) hr'
      (fun u hu ↦ integral_betaIntegral_mul_betaIntegral_of_half_lt hp' hq' hr'
        (lt_of_le_of_lt (le_max_left _ _) hu)) s'
      (max_lt hs' (by simp only [add_re] at hqs'; linarith))
  have hswapped : ∫ x : ℝ, betaIntegral (r + (x : ℂ) * I) s * betaIntegral (p - (x : ℂ) * I) q =
      (2 * Real.pi : ℂ) * betaIntegral (r + p) (s + q - 1) := by
    refine integral_betaIntegral_mul_betaIntegral_extend_s hr hs hp (fun q' hq' ↦ ?_) q
      (max_lt hq (by simp only [add_re] at hqs; linarith))
    rw [integral_betaIntegral_mul_betaIntegral_swap, add_comm r p, add_comm s q']
    exact hstep1 p q' r s hp (lt_of_le_of_lt (le_max_left _ _) hq') hr hs
      (by have : 1 - s.re < q'.re := lt_of_le_of_lt (le_max_right _ _) hq'; simp; linarith)
  rw [integral_betaIntegral_mul_betaIntegral_swap, hswapped, add_comm r p, add_comm s q]

/-- Lebesgue integrability of the vertical Gamma-quotient product
`x ↦ (Gamma (p + x * I) / Gamma (p + q + x * I)) * (Gamma (r - x * I) / Gamma (r + s - x * I))`
whenever `0 < p.re`, `0 < q.re`, `0 < r.re`, `0 < s.re`, and `1 < (q + s).re`. -/
theorem integrable_Gamma_div_Gamma_mul_Gamma_div_Gamma {p q r s : ℂ}
    (hp : 0 < p.re) (hq : 0 < q.re) (hr : 0 < r.re) (hs : 0 < s.re) (hqs : 1 < (q + s).re) :
    Integrable (fun x : ℝ ↦
      (Gamma (p + (x : ℂ) * I) / Gamma (p + q + (x : ℂ) * I)) *
        (Gamma (r - (x : ℂ) * I) / Gamma (r + s - (x : ℂ) * I))) := by
  have hΓq : Gamma q ≠ 0 := Gamma_ne_zero_of_re_pos hq
  have hΓs : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos hs
  have hint := (integrable_betaIntegral_mul_betaIntegral hp hq hr hs hqs).const_mul
    (Gamma q * Gamma s)⁻¹
  refine hint.congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [betaIntegral_eq_Gamma_mul_Gamma_div (by simpa using hp) hq,
    betaIntegral_eq_Gamma_mul_Gamma_div (by simpa using hr) hs,
    show p + (x : ℂ) * I + q = p + q + (x : ℂ) * I by ring,
    show r - (x : ℂ) * I + s = r + s - (x : ℂ) * I by ring]
  field_simp [hΓq, hΓs]

/-- Gamma-ratio form of the Beta–Parseval vertical-line integral: for complex parameters
`p, q, r, s` with `0 < p.re`, `0 < q.re`, `0 < r.re`, `0 < s.re`, and `1 < (q + s).re`,
`∫ x : ℝ, (Gamma (p + x * I) / Gamma (p + q + x * I)) *
    (Gamma (r - x * I) / Gamma (r + s - x * I)) =
  (2 * Real.pi : ℂ) * Gamma (p + r) * Gamma (q + s - 1) /
    (Gamma q * Gamma s * Gamma (p + r + q + s - 1))`. -/
theorem integral_Gamma_div_Gamma_mul_Gamma_div_Gamma {p q r s : ℂ}
    (hp : 0 < p.re) (hq : 0 < q.re) (hr : 0 < r.re) (hs : 0 < s.re) (hqs : 1 < (q + s).re) :
    ∫ x : ℝ, (Gamma (p + (x : ℂ) * I) / Gamma (p + q + (x : ℂ) * I)) *
        (Gamma (r - (x : ℂ) * I) / Gamma (r + s - (x : ℂ) * I)) =
      (2 * Real.pi : ℂ) * Gamma (p + r) * Gamma (q + s - 1) /
        (Gamma q * Gamma s * Gamma (p + r + q + s - 1)) := by
  have hΓq : Gamma q ≠ 0 := Gamma_ne_zero_of_re_pos hq
  have hΓs : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos hs
  have hpr : 0 < (p + r).re := by simp [add_pos hp hr]
  have hqs1 : 0 < (q + s - 1).re := by simp only [sub_re, one_re]; linarith
  have hΓtot : Gamma (p + r + q + s - 1) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by
      have := add_pos hpr hqs1
      simp only [add_re, sub_re, one_re] at this ⊢; linarith)
  have hbp := integral_betaIntegral_mul_betaIntegral hp hq hr hs hqs
  have hrewrite :
      (∫ x : ℝ, betaIntegral (p + (x : ℂ) * I) q * betaIntegral (r - (x : ℂ) * I) s) =
      (Gamma q * Gamma s) *
        ∫ x : ℝ, (Gamma (p + (x : ℂ) * I) / Gamma (p + q + (x : ℂ) * I)) *
          (Gamma (r - (x : ℂ) * I) / Gamma (r + s - (x : ℂ) * I)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [betaIntegral_eq_Gamma_mul_Gamma_div (by simpa using hp) hq,
      betaIntegral_eq_Gamma_mul_Gamma_div (by simpa using hr) hs,
      show p + (x : ℂ) * I + q = p + q + (x : ℂ) * I by ring,
      show r - (x : ℂ) * I + s = r + s - (x : ℂ) * I by ring]
    ring
  rw [hrewrite, betaIntegral_eq_Gamma_mul_Gamma_div hpr hqs1,
    show p + r + (q + s - 1) = p + r + q + s - 1 by ring] at hbp
  have hmul : Gamma q * Gamma s ≠ 0 := mul_ne_zero hΓq hΓs
  rw [eq_div_iff (mul_ne_zero hmul hΓtot)]
  have hbp' := congrArg (· * Gamma (p + r + q + s - 1)) hbp
  rw [mul_div_assoc', div_mul_cancel₀ _ hΓtot] at hbp'
  linear_combination hbp'

end BetaParseval

section JacobiBeta

private lemma betaIntegral_add_nat_left {lam mu : ℂ} (hlam : 0 < lam.re) (hmu : 0 < mu.re)
    (k : ℕ) :
    betaIntegral (lam + k) mu =
      ((ascPochhammer ℂ k).eval lam / (ascPochhammer ℂ k).eval (lam + mu)) *
        betaIntegral lam mu := by
  have hlam_k : 0 < (lam + k).re := by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    simp; linarith
  have hlm : 0 < (lam + mu).re := by simp [add_pos hlam hmu]
  have hΓlam : Gamma lam ≠ 0 := Gamma_ne_zero_of_re_pos hlam
  have hΓlm : Gamma (lam + mu) ≠ 0 := Gamma_ne_zero_of_re_pos hlm
  have hΓlm_k : Gamma (lam + mu + k) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    simp; linarith)
  rw [betaIntegral_eq_Gamma_mul_Gamma_div hlam_k hmu, betaIntegral_eq_Gamma_mul_Gamma_div hlam hmu,
    ← Gamma_add_nat_div_Gamma_eq lam (ne_neg_natCast_of_re_pos hlam),
    ← Gamma_add_nat_div_Gamma_eq (lam + mu) (ne_neg_natCast_of_re_pos hlm),
    show lam + (k : ℂ) + mu = lam + mu + k by ring]
  field_simp [hΓlam, hΓlm, hΓlm_k]

private lemma ring_choose_eq_ascPochhammer_div_factorial (α : ℂ) (n : ℕ) :
    Ring.choose (α + n) n = (ascPochhammer ℂ n).eval (α + 1) / (n ! : ℂ) := by
  have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [eq_div_iff hn, mul_comm]
  have h1 : (n ! : ℂ) * Ring.multichoose (α + 1) n = (ascPochhammer ℕ n).smeval (α + 1) := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer (α + 1) n
  rw [Ring.multichoose_eq, Polynomial.ascPochhammer_smeval_eq_eval,
    show α + 1 + (n : ℂ) - 1 = α + n by ring] at h1
  exact h1

/-- Integrability on `(0, 1)` of the complex Jacobi–Beta integrand
`u ↦ u ^ (lam - 1) * (1 - u) ^ (mu - 1) * P_n^{(α, β)}(1 - γ * u)` whenever `0 < lam.re` and
`0 < mu.re`. -/
theorem integrableOn_beta_mul_jacobiPoly (α β γ : ℂ) {lam mu : ℂ}
    (hlam : 0 < lam.re) (hmu : 0 < mu.re) (n : ℕ) :
    IntegrableOn
      (fun u : ℝ ↦ (u : ℂ) ^ (lam - 1) * ((1 - u : ℝ) : ℂ) ^ (mu - 1) *
        (Polynomial.jacobiPoly ℂ α β n).eval (1 - γ * (u : ℂ)))
      (Set.Ioo (0 : ℝ) 1) := by
  have hbeta : IntervalIntegrable (fun u : ℝ ↦ (u : ℂ) ^ (lam - 1) * (1 - (u : ℂ)) ^ (mu - 1))
      volume 0 1 := betaIntegral_convergent hlam hmu
  have hpoly : ContinuousOn
      (fun u : ℝ ↦ (Polynomial.jacobiPoly ℂ α β n).eval (1 - γ * (u : ℂ))) (Set.uIcc 0 1) :=
    ((Polynomial.jacobiPoly ℂ α β n).continuous.comp (by fun_prop)).continuousOn
  have hint := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (hbeta.mul_continuousOn hpoly)
  refine hint.congr_fun (fun u _ ↦ ?_) measurableSet_Ioo
  push_cast; rfl

/-- **Complex Jacobi–Beta–`₃F₂` integral identity**: for `α, β, γ, lam, mu : ℂ` and `n : ℕ` with
`0 < lam.re`, `0 < mu.re`, and `∀ k < n, α + 1 + k ≠ 0`,
`∫ u in Set.Ioo (0 : ℝ) 1, u ^ (lam - 1) * (1 - u) ^ (mu - 1) * P_n^{(α, β)}(1 - γ * u)` equals
`((ascPochhammer ℂ n).eval (α + 1) / n!) * B(lam, mu) *
  ₃F₂(-n, n + α + β + 1, lam; α + 1, lam + mu; γ / 2)`. -/
theorem integral_beta_mul_jacobiPoly (α β γ : ℂ) {lam mu : ℂ}
    (hlam : 0 < lam.re) (hmu : 0 < mu.re) (n : ℕ) (hα : ∀ k < n, α + 1 + (k : ℂ) ≠ 0) :
    ∫ u in Set.Ioo (0 : ℝ) 1,
        (u : ℂ) ^ (lam - 1) * ((1 - u : ℝ) : ℂ) ^ (mu - 1) *
          (Polynomial.jacobiPoly ℂ α β n).eval (1 - γ * (u : ℂ)) =
      ((ascPochhammer ℂ n).eval (α + 1) / (n ! : ℂ)) * betaIntegral lam mu *
        Hypergeometric.terminatingGeneralized n ![-(n : ℂ), (n : ℂ) + α + β + 1, lam]
          ![α + 1, lam + mu] (γ / 2) := by
  have hexpand : ∀ u : ℝ,
      (Polynomial.jacobiPoly ℂ α β n).eval (1 - γ * (u : ℂ)) =
        ((ascPochhammer ℂ n).eval (α + 1) / (n ! : ℂ)) *
          ∑ k ∈ Finset.range (n + 1),
            Hypergeometric.generalizedCoeff ![-(n : ℂ), (n : ℂ) + α + β + 1] ![α + 1] (γ / 2) k *
              (u : ℂ) ^ k := by
    intro u
    rw [Polynomial.jacobiPoly_eval_eq_ordinaryHypergeometric α β n hα (1 - γ * (u : ℂ)),
      ring_choose_eq_ascPochhammer_div_factorial,
      ← Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric,
      ← Hypergeometric.terminatingGeneralized_eq_generalized
        (m := n) (a := ![-(n : ℂ), (n : ℂ) + α + β + 1]) (b := ![α + 1])
        (z := (1 - (1 - γ * (u : ℂ))) / 2) (i₀ := 0) rfl,
      Hypergeometric.terminatingGeneralized_def]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
      show (1 - (1 - γ * (u : ℂ))) / 2 = (γ / 2) * (u : ℂ) by ring, mul_pow]
    ring
  have hterm_int : ∀ k ∈ Finset.range (n + 1),
      IntegrableOn
        (fun u : ℝ ↦
          (((ascPochhammer ℂ n).eval (α + 1) / (n ! : ℂ)) *
            Hypergeometric.generalizedCoeff ![-(n : ℂ), (n : ℂ) + α + β + 1] ![α + 1] (γ / 2) k) *
            ((u : ℂ) ^ (lam + (k : ℂ) - 1) * (1 - (u : ℂ)) ^ (mu - 1)))
        (Set.Ioo (0 : ℝ) 1) volume := by
    intro k _
    have hlk : 0 < (lam + (k : ℂ)).re := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      simp; linarith
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (betaIntegral_convergent hlk hmu)).const_mul _
  have hcongr :
      (∫ u in Set.Ioo (0 : ℝ) 1,
        (u : ℂ) ^ (lam - 1) * ((1 - u : ℝ) : ℂ) ^ (mu - 1) *
          (Polynomial.jacobiPoly ℂ α β n).eval (1 - γ * (u : ℂ))) =
      ∫ u in Set.Ioo (0 : ℝ) 1,
        ∑ k ∈ Finset.range (n + 1),
          (((ascPochhammer ℂ n).eval (α + 1) / (n ! : ℂ)) *
            Hypergeometric.generalizedCoeff ![-(n : ℂ), (n : ℂ) + α + β + 1] ![α + 1] (γ / 2) k) *
            ((u : ℂ) ^ (lam + (k : ℂ) - 1) * (1 - (u : ℂ)) ^ (mu - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [hexpand u, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.1.ne'
    have hpow : (u : ℂ) ^ (lam - 1) * (u : ℂ) ^ k = (u : ℂ) ^ (lam + (k : ℂ) - 1) := by
      rw [← cpow_natCast, ← cpow_add _ _ hu0]; congr 1; ring
    push_cast
    calc (u : ℂ) ^ (lam - 1) * (1 - (u : ℂ)) ^ (mu - 1) *
          ((ascPochhammer ℂ n).eval (α + 1) / (n ! : ℂ) *
            (Hypergeometric.generalizedCoeff ![-(n : ℂ), (n : ℂ) + α + β + 1] ![α + 1] (γ / 2) k *
              (u : ℂ) ^ k))
        = ((ascPochhammer ℂ n).eval (α + 1) / (n ! : ℂ) *
            Hypergeometric.generalizedCoeff ![-(n : ℂ), (n : ℂ) + α + β + 1] ![α + 1] (γ / 2) k) *
          (((u : ℂ) ^ (lam - 1) * (u : ℂ) ^ k) * (1 - (u : ℂ)) ^ (mu - 1)) := by ring
      _ = _ := by rw [hpow]
  rw [hcongr, integral_finsetSum _ hterm_int, Hypergeometric.terminatingGeneralized_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, ← betaIntegral,
    betaIntegral_add_nat_left hlam hmu k, Hypergeometric.generalizedCoeff_def,
    Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two,
    Fin.prod_univ_two, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

end JacobiBeta

section Witnesses

/-- Concrete non-vacuity witness for the Beta–Parseval vertical-line integral at
`p = q = r = s = 1`, where the integral evaluates to `π` (corresponding to
`∫ x, 1 / (1 + x ^ 2) = π`). -/
theorem integral_betaIntegral_mul_betaIntegral_one :
    ∫ x : ℝ, betaIntegral ((1 : ℂ) + (x : ℂ) * I) 1 * betaIntegral ((1 : ℂ) - (x : ℂ) * I) 1 =
      (Real.pi : ℂ) := by
  have h := integral_betaIntegral_mul_betaIntegral (p := 1) (q := 1) (r := 1) (s := 1)
    (by simp) (by simp) (by simp) (by simp) (by norm_num)
  rw [h, show (1 : ℂ) + 1 - 1 = 1 by ring, betaIntegral_eval_one_right (by norm_num),
    show (1 : ℂ) + 1 = 2 by ring]
  ring

/-- Sharpness witness for the Beta–Parseval convergence threshold `1 < (q + s).re`: at
`p = r = 1` and `q = s = 1 / 2` (so `(q + s).re = 1`), the vertical-line product fails to be
Lebesgue integrable. -/
theorem not_integrable_betaIntegral_mul_betaIntegral_half :
    ¬ Integrable (fun x : ℝ ↦
      betaIntegral ((1 : ℂ) + (x : ℂ) * I) (1 / 2) *
        betaIntegral ((1 : ℂ) - (x : ℂ) * I) (1 / 2)) := by
  intro hint
  obtain ⟨c₁, _, hc₁, _, hdiv⟩ := exists_vertical_Gamma_div_bounds 1 (3 / 2)
  have hΓhalf : 0 < ‖Gamma (1 / 2 : ℂ)‖ :=
    norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (by norm_num))
  have hc : 0 < (c₁ * ‖Gamma (1 / 2 : ℂ)‖) ^ 2 := by positivity
  have hint_Ioi : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Set.Ioi (1 : ℝ)) volume := by
    refine ((hint.norm.integrableOn (s := Set.Ioi 1)).const_mul
      ((c₁ * ‖Gamma (1 / 2 : ℂ)‖) ^ 2)⁻¹).mono'
      ((measurable_id.pow_const (-1 : ℝ)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : (1 : ℝ) < x := hx
    have hx_pos : 0 < x := by linarith
    have habs : 1 ≤ |x| := by rw [abs_of_pos hx_pos]; exact hx1.le
    have hlow := (hdiv x habs).1
    rw [show (1 : ℝ) - 3 / 2 = -(1 / 2 : ℝ) by norm_num, abs_of_pos hx_pos] at hlow
    have hnorm1 : ‖betaIntegral ((1 : ℂ) + (x : ℂ) * I) (1 / 2)‖ =
        ‖Gamma ((1 : ℝ) + (x : ℂ) * I) / Gamma ((3 / 2 : ℝ) + (x : ℂ) * I)‖ *
          ‖Gamma (1 / 2 : ℂ)‖ := by
      rw [betaIntegral_eq_Gamma_mul_Gamma_div (by simp) (by norm_num),
        show (1 : ℂ) + (x : ℂ) * I + 1 / 2 = ((3 / 2 : ℝ) : ℂ) + (x : ℂ) * I by push_cast; ring,
        show (1 : ℂ) + (x : ℂ) * I = ((1 : ℝ) : ℂ) + (x : ℂ) * I by push_cast; ring,
        mul_div_right_comm, norm_mul]
    have hnorm2 : ‖betaIntegral ((1 : ℂ) - (x : ℂ) * I) (1 / 2)‖ =
        ‖Gamma ((1 : ℝ) + (x : ℂ) * I) / Gamma ((3 / 2 : ℝ) + (x : ℂ) * I)‖ *
          ‖Gamma (1 / 2 : ℂ)‖ := by
      rw [betaIntegral_eq_Gamma_mul_Gamma_div (by simp) (by norm_num),
        show (1 : ℂ) - (x : ℂ) * I + 1 / 2 = ((3 / 2 : ℝ) : ℂ) - (x : ℂ) * I by push_cast; ring,
        show (1 : ℂ) - (x : ℂ) * I = ((1 : ℝ) : ℂ) - (x : ℂ) * I by push_cast; ring,
        mul_div_right_comm, norm_mul, norm_div, norm_Gamma_sub_mul_I, norm_Gamma_sub_mul_I,
        ← norm_div]
    have hprod_ge : (c₁ * ‖Gamma (1 / 2 : ℂ)‖) ^ 2 * x ^ (-1 : ℝ) ≤
        ‖betaIntegral ((1 : ℂ) + (x : ℂ) * I) (1 / 2) *
          betaIntegral ((1 : ℂ) - (x : ℂ) * I) (1 / 2)‖ := by
      rw [norm_mul, hnorm1, hnorm2]
      have hsq := mul_le_mul_of_nonneg_right hlow hΓhalf.le
      have hmul := mul_le_mul hsq hsq (by positivity) (by positivity)
      calc (c₁ * ‖Gamma (1 / 2 : ℂ)‖) ^ 2 * x ^ (-1 : ℝ)
          = c₁ * x ^ (-(1 / 2 : ℝ)) * ‖Gamma (1 / 2 : ℂ)‖ *
              (c₁ * x ^ (-(1 / 2 : ℝ)) * ‖Gamma (1 / 2 : ℂ)‖) := by
            have hxx : x ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)) = x ^ (-1 : ℝ) := by
              rw [← Real.rpow_add hx_pos]; norm_num
            linear_combination (c₁ * ‖Gamma (1 / 2 : ℂ)‖) ^ 2 * (-hxx)
        _ ≤ _ := hmul
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _),
      inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact hprod_ge
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := 1) (s := -1) le_rfl hint_Ioi

/-- Concrete non-vacuity witness for the complex Jacobi–Beta–`₃F₂` integral identity at
`n = 1, α = 1, β = 0, γ = 2, lam = 1, mu = 1`, where the integral equals `1 / 2`. -/
theorem integral_beta_mul_jacobiPoly_one_witness :
    ∫ u in Set.Ioo (0 : ℝ) 1,
        (u : ℂ) ^ ((1 : ℂ) - 1) * ((1 - u : ℝ) : ℂ) ^ ((1 : ℂ) - 1) *
          (Polynomial.jacobiPoly ℂ 1 0 1).eval (1 - 2 * (u : ℂ)) = 1 / 2 := by
  rw [integral_beta_mul_jacobiPoly 1 0 2 (lam := 1) (mu := 1) (by simp) (by simp) 1
    (fun k hk ↦ by
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0; norm_num),
    betaIntegral_eval_one_right (by simp),
    Hypergeometric.terminatingGeneralized_def, Finset.sum_range_succ, Finset.sum_range_one,
    Hypergeometric.generalizedCoeff_zero, Hypergeometric.generalizedCoeff_def,
    Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, ascPochhammer_one, Polynomial.eval_X, Nat.factorial_one,
    Nat.cast_one, pow_one, mul_one, one_mul, div_one]
  norm_num

/-- Sharpness witness for the non-pole hypothesis `∀ k < n, α + 1 + k ≠ 0` in
`Complex.integral_beta_mul_jacobiPoly`: at `n = 1, α = -1, β = 0, γ = 2, lam = 1, mu = 1`, the
left-hand integral equals `-1 / 2` whereas the right-hand side vanishes. -/
theorem integral_beta_mul_jacobiPoly_pole_ne :
    (∫ u in Set.Ioo (0 : ℝ) 1,
        (u : ℂ) ^ ((1 : ℂ) - 1) * ((1 - u : ℝ) : ℂ) ^ ((1 : ℂ) - 1) *
          (Polynomial.jacobiPoly ℂ (-1) 0 1).eval (1 - 2 * (u : ℂ))) ≠
      ((ascPochhammer ℂ 1).eval ((-1 : ℂ) + 1) / ((1 : ℕ)! : ℂ)) *
        betaIntegral 1 1 *
        Hypergeometric.terminatingGeneralized 1 ![-(1 : ℂ), (1 : ℂ) + (-1) + 0 + 1, 1]
          ![(-1 : ℂ) + 1, 1 + 1] (2 / 2) := by
  have hlhs :
      (∫ u in Set.Ioo (0 : ℝ) 1,
        (u : ℂ) ^ ((1 : ℂ) - 1) * ((1 - u : ℝ) : ℂ) ^ ((1 : ℂ) - 1) *
          (Polynomial.jacobiPoly ℂ (-1) 0 1).eval (1 - 2 * (u : ℂ))) = -(1 / 2 : ℂ) := by
    have hcongr : ∀ u : ℝ,
        (u : ℂ) ^ ((1 : ℂ) - 1) * ((1 - u : ℝ) : ℂ) ^ ((1 : ℂ) - 1) *
          (Polynomial.jacobiPoly ℂ (-1) 0 1).eval (1 - 2 * (u : ℂ)) = -(u : ℂ) := fun u ↦ by
      rw [Polynomial.jacobiPoly_one]
      simp only [sub_self, cpow_zero, mul_one, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      ring
    simp_rw [hcongr]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_neg, intervalIntegral.integral_ofReal, integral_id]
    norm_num
  have hrhs :
      ((ascPochhammer ℂ 1).eval ((-1 : ℂ) + 1) / ((1 : ℕ)! : ℂ)) *
        betaIntegral 1 1 *
        Hypergeometric.terminatingGeneralized 1 ![-(1 : ℂ), (1 : ℂ) + (-1) + 0 + 1, 1]
          ![(-1 : ℂ) + 1, 1 + 1] (2 / 2) = 0 := by
    simp [ascPochhammer_one]
  rw [hlhs, hrhs]
  norm_num

end Witnesses

end Complex
