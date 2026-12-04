module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalities

/-!
# Reverse Young Inequalities: Kittaneh–Manasrah and Kantorovich Bounds

This module develops real-analytic infrastructure for **reverse Young inequalities**,
providing both the additive quadratic-remainder refinements of **Kittaneh–Manasrah** (and their
interval-bounded form) and the multiplicative **Kantorovich** reverse Young inequalities, proved
directly from `Real.young_inequality_of_nonneg` under standard Lean axioms.

For `h : ℝ`, `PaperLib.Real.kantorovichRatio h := (h + 1) ^ 2 / (4 * h)` defines the classical
Kantorovich ratio on `(0, ∞)`, satisfying `kantorovichRatio 1 = 1`, `1 ≤ kantorovichRatio h`
(strictly above `1` for `h ≠ 1`), inversion symmetry `kantorovichRatio h⁻¹ = kantorovichRatio h`,
and order control `kantorovichRatio t ≤ kantorovichRatio L` for `1 ≤ L` and `L⁻¹ ≤ t ≤ L`.

For `0 ≤ a`, `0 ≤ b`, and `δ ∈ Set.Icc 0 1`, **Kittaneh–Manasrah's theorem** brackets the Young
difference `(1 - δ) * a + δ * b - a ^ (1 - δ) * b ^ δ` between
`min (1 - δ) δ * (√a - √b) ^ 2` and `max (1 - δ) δ * (√a - √b) ^ 2`. When `a, b ∈ Set.Icc m M`
with `0 ≤ m`, this immediately gives the bounded reverse Young estimate
`(1 - δ) * a + δ * b - a ^ (1 - δ) * b ^ δ ≤ max (1 - δ) δ * (√M - √m) ^ 2`.

For `0 < a`, `0 < b`, and `δ ∈ Set.Icc 0 1`, applying `Real.young_inequality_of_nonneg` to deduce
the Bernoulli-type inequality `1 + r * (x - 1) ≤ x ^ r` for `0 ≤ x` and `1 ≤ r` at
`x = (a / b + 1) / 2` and `r = 2 * max (1 - δ) δ` yields the **Kantorovich reverse Young
inequality** `(1 - δ) * a + δ * b ≤ kantorovichRatio (a / b) ^ max (1 - δ) δ *
(a ^ (1 - δ) * b ^ δ)`, and hence the uniform `L`-bounded estimate with `kantorovichRatio L ^
max (1 - δ) δ` whenever `L⁻¹ ≤ a / b ≤ L` with `1 ≤ L`.

## Main definitions

* `PaperLib.Real.kantorovichRatio`: the classical Kantorovich ratio `(h + 1) ^ 2 / (4 * h)` for
  `h : ℝ`.

## Main results

* `PaperLib.Real.kantorovichRatio_def`, `PaperLib.Real.kantorovichRatio_one`,
  `PaperLib.Real.kantorovichRatio_pos`, `PaperLib.Real.kantorovichRatio_sub_one`,
  `PaperLib.Real.one_le_kantorovichRatio`, `PaperLib.Real.one_lt_kantorovichRatio_of_ne_one`,
  `PaperLib.Real.one_lt_kantorovichRatio_iff`, `PaperLib.Real.kantorovichRatio_eq_one_iff`,
  `PaperLib.Real.kantorovichRatio_inv`, `PaperLib.Real.kantorovichRatio_sub_kantorovichRatio`,
  `PaperLib.Real.kantorovichRatio_le_of_inv_le_le`,
  `PaperLib.Real.kantorovichRatio_lt_of_inv_lt_lt`,
  `PaperLib.Real.monotoneOn_kantorovichRatio`, `PaperLib.Real.strictMonoOn_kantorovichRatio`:
  algebraic and monotonicity API for the Kantorovich ratio.
* `PaperLib.Real.kittaneh_manasrah_reverse_young_left_nonneg`,
  `PaperLib.Real.kittaneh_manasrah_reverse_young_right_nonneg`,
  `PaperLib.Real.kittaneh_manasrah_reverse_young_nonneg`,
  `PaperLib.Real.kittaneh_manasrah_reverse_young`,
  `PaperLib.Real.kittaneh_manasrah_reverse_young_strict`,
  `PaperLib.Real.kittaneh_manasrah_reverse_young_eq_of_eq`,
  `PaperLib.Real.kittaneh_manasrah_reverse_young_eq_of_half`: Kittaneh–Manasrah reverse Young
  inequalities for nonnegative and positive reals, strict separation off the diagonal when
  `δ ≠ 1 / 2`, and equality cases.
* `PaperLib.Real.bounded_reverse_young_nonneg`, `PaperLib.Real.bounded_reverse_young`:
  interval-bounded reverse Young upper bounds on `Set.Icc m M` (`0 ≤ m` and `0 < m`).
* `PaperLib.Real.kantorovich_reverse_young_self`, `PaperLib.Real.kantorovich_reverse_young`,
  `PaperLib.Real.kantorovich_reverse_young_of_lt`, `PaperLib.Real.kantorovich_reverse_young_lt`,
  `PaperLib.Real.kantorovich_reverse_young_of_mem_Icc`: multiplicative Kantorovich reverse Young
  inequalities (self-ratio, `L`-bounded, `1 < L` specialization, strict interior ratio, and
  `Set.Icc m M` specialization).
* `PaperLib.Real.kantorovich_reverse_young_half_eq_attained`,
  `PaperLib.Real.kantorovich_reverse_young_not_le_one`,
  `PaperLib.Real.kantorovich_reverse_young_one_counterexample`: exact attainment and constant
  sharpness witnesses.

## References

* F. Kittaneh and Y. Manasrah, *Improved Young and Heinz inequalities for matrices*,
  Journal of Mathematical Analysis and Applications (2009), `doi:10.1016/j.jmaa.2009.08.059`.
* F. Kittaneh and Y. Manasrah, *Reverse Young and Heinz inequalities for matrices*,
  Linear and Multilinear Algebra (2011), `doi:10.1080/03081087.2010.551661`.
* R. Bhatia, *Matrix Analysis*, Springer New York, 1997, `doi:10.1007/978-1-4612-0653-8`.
* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991,
  `doi:10.1017/cbo9780511840371`.
-/

public section

noncomputable section

open Real

namespace PaperLib.Real

/-! ### 1. The Kantorovich Ratio -/

section KantorovichRatio

/-- The **Kantorovich ratio** `(h + 1) ^ 2 / (4 * h)` for `h : ℝ`. At `h = 0` it defaults to `0`
via real division by zero, and for `h < 0` it is nonpositive; positivity and comparison estimates
assume `0 < h` or `h ≠ 0`. -/
def kantorovichRatio (h : ℝ) : ℝ := (h + 1) ^ 2 / (4 * h)

/-- Definitional expansion of `PaperLib.Real.kantorovichRatio`. -/
theorem kantorovichRatio_def (h : ℝ) : kantorovichRatio h = (h + 1) ^ 2 / (4 * h) := by rfl

/-- Evaluation of `PaperLib.Real.kantorovichRatio` at `1`. -/
@[simp, grind =]
theorem kantorovichRatio_one : kantorovichRatio 1 = 1 := by
  rw [kantorovichRatio_def]
  norm_num

/-- Strict positivity of `PaperLib.Real.kantorovichRatio` on `(0, ∞)`. -/
theorem kantorovichRatio_pos {h : ℝ} (hh : 0 < h) : 0 < kantorovichRatio h := by
  rw [kantorovichRatio_def]
  positivity

/-- Excess identity `kantorovichRatio h - 1 = (h - 1) ^ 2 / (4 * h)` for `h ≠ 0`. -/
theorem kantorovichRatio_sub_one {h : ℝ} (hh : h ≠ 0) :
    kantorovichRatio h - 1 = (h - 1) ^ 2 / (4 * h) := by
  rw [kantorovichRatio_def]
  field_simp
  ring

/-- On `(0, ∞)`, `PaperLib.Real.kantorovichRatio h` is bounded below by `1`. -/
theorem one_le_kantorovichRatio {h : ℝ} (hh : 0 < h) : 1 ≤ kantorovichRatio h := by
  rw [← sub_nonneg, kantorovichRatio_sub_one hh.ne']
  positivity

/-- On `(0, ∞)`, `PaperLib.Real.kantorovichRatio h` is strictly greater than `1` whenever
`h ≠ 1`. -/
theorem one_lt_kantorovichRatio_of_ne_one {h : ℝ} (hh : 0 < h) (hne : h ≠ 1) :
    1 < kantorovichRatio h := by
  rw [← sub_pos, kantorovichRatio_sub_one hh.ne']
  exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by positivity)

/-- On `(0, ∞)`, `1 < PaperLib.Real.kantorovichRatio h` if and only if `h ≠ 1`. -/
theorem one_lt_kantorovichRatio_iff {h : ℝ} (hh : 0 < h) :
    1 < kantorovichRatio h ↔ h ≠ 1 := by
  constructor
  · intro hlt heq
    subst heq
    simp at hlt
  · exact one_lt_kantorovichRatio_of_ne_one hh

/-- On `(0, ∞)`, `PaperLib.Real.kantorovichRatio h = 1` if and only if `h = 1`. -/
theorem kantorovichRatio_eq_one_iff {h : ℝ} (hh : 0 < h) :
    kantorovichRatio h = 1 ↔ h = 1 := by
  constructor
  · intro heq
    by_contra hne
    exact (one_lt_kantorovichRatio_of_ne_one hh hne).ne' heq
  · intro heq
    rw [heq, kantorovichRatio_one]

/-- Inversion symmetry `PaperLib.Real.kantorovichRatio h⁻¹ = PaperLib.Real.kantorovichRatio h` for
`h ≠ 0`. -/
theorem kantorovichRatio_inv {h : ℝ} (hh : h ≠ 0) :
    kantorovichRatio h⁻¹ = kantorovichRatio h := by
  rw [kantorovichRatio_def, kantorovichRatio_def]
  field_simp
  ring

/-- Difference factorization `kantorovichRatio L - kantorovichRatio t` for nonzero `t, L : ℝ`:
`kantorovichRatio L - kantorovichRatio t = (L - t) * (L * t - 1) / (4 * L * t)`. -/
theorem kantorovichRatio_sub_kantorovichRatio {t L : ℝ} (ht : t ≠ 0) (hL : L ≠ 0) :
    kantorovichRatio L - kantorovichRatio t = (L - t) * (L * t - 1) / (4 * L * t) := by
  rw [kantorovichRatio_def, kantorovichRatio_def]
  field_simp
  ring

/-- Monotonicity of `PaperLib.Real.kantorovichRatio` on symmetric multiplicative intervals
`[L⁻¹, L]` for `1 ≤ L`. -/
theorem kantorovichRatio_le_of_inv_le_le {t L : ℝ} (hL : 1 ≤ L) (hLt : L⁻¹ ≤ t)
    (htL : t ≤ L) : kantorovichRatio t ≤ kantorovichRatio L := by
  have hL0 : 0 < L := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le (inv_pos.mpr hL0) hLt
  have hLt1 : 1 ≤ L * t := mul_comm t L ▸ (inv_le_iff_one_le_mul₀ hL0).mp hLt
  rw [← sub_nonneg, kantorovichRatio_sub_kantorovichRatio ht0.ne' hL0.ne']
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr htL) (sub_nonneg.mpr hLt1)) (by positivity)

/-- Strict inequality for `PaperLib.Real.kantorovichRatio` on the open symmetric interval
`(L⁻¹, L)` when `1 < L`. -/
theorem kantorovichRatio_lt_of_inv_lt_lt {t L : ℝ} (hL : 1 < L) (hLt : L⁻¹ < t)
    (htL : t < L) : kantorovichRatio t < kantorovichRatio L := by
  have hL0 : 0 < L := by linarith
  have ht0 : 0 < t := lt_trans (inv_pos.mpr hL0) hLt
  have hLt1 : 1 < L * t := mul_comm t L ▸ (inv_lt_iff_one_lt_mul₀ hL0).mp hLt
  rw [← sub_pos, kantorovichRatio_sub_kantorovichRatio ht0.ne' hL0.ne']
  exact div_pos (mul_pos (sub_pos.mpr htL) (sub_pos.mpr hLt1)) (by positivity)

/-- `PaperLib.Real.kantorovichRatio` is monotone on `[1, ∞)`. -/
theorem monotoneOn_kantorovichRatio : MonotoneOn kantorovichRatio (Set.Ici 1) := by
  intro x hx y hy hxy
  have h1y : 1 ≤ y := hy
  have hyinv : y⁻¹ ≤ x := (inv_le_one_of_one_le₀ h1y).trans hx
  exact kantorovichRatio_le_of_inv_le_le h1y hyinv hxy

/-- `PaperLib.Real.kantorovichRatio` is strictly monotone on `[1, ∞)`. -/
theorem strictMonoOn_kantorovichRatio : StrictMonoOn kantorovichRatio (Set.Ici 1) := by
  intro x hx y _ hxy
  have h1y : 1 < y := lt_of_le_of_lt hx hxy
  have hyinv : y⁻¹ < x := lt_of_lt_of_le (inv_lt_one_of_one_lt₀ h1y) hx
  exact kantorovichRatio_lt_of_inv_lt_lt h1y hyinv hxy

end KantorovichRatio

/-! ### 2. Kittaneh–Manasrah and Bounded Reverse Young Inequalities -/

section KittanehManasrah

private lemma sq_sub_sqrt_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (√a - √b) ^ 2 = a + b - 2 * (√a * √b) := by
  nlinarith [sq_sqrt ha, sq_sqrt hb]

private lemma kittaneh_manasrah_left_young {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hδ0 : 0 < δ) (hδh : δ < 1 / 2) :
    a ^ (1 - δ) * b ^ δ ≤ (1 - 2 * δ) * a + 2 * δ * (√a * √b) ∧
      (a ^ (1 - δ) * b ^ δ = (1 - 2 * δ) * a + 2 * δ * (√a * √b) ↔ a = b) := by
  have h12 : 0 < 1 - 2 * δ := by linarith
  have h2d : 0 < 2 * δ := by linarith
  let p : ℝ := (1 - 2 * δ)⁻¹
  let q : ℝ := (2 * δ)⁻¹
  have hpq : p.HolderConjugate q :=
    { inv_add_inv_eq_inv := by simp only [p, q, inv_inv, inv_one]; ring
      left_pos := inv_pos.mpr h12
      right_pos := inv_pos.mpr h2d }
  have hX : 0 ≤ a ^ (1 - 2 * δ) := rpow_nonneg ha.le _
  have hY : 0 ≤ (√a * √b) ^ (2 * δ) :=
    rpow_nonneg (mul_nonneg (sqrt_nonneg a) (sqrt_nonneg b)) _
  have hlhs : a ^ (1 - 2 * δ) * (√a * √b) ^ (2 * δ) = a ^ (1 - δ) * b ^ δ := by
    rw [sqrt_eq_rpow, sqrt_eq_rpow, mul_rpow (rpow_nonneg ha.le _) (rpow_nonneg hb.le _),
      ← rpow_mul ha.le, ← rpow_mul hb.le, ← mul_assoc, ← rpow_add ha]
    have h1 : 1 / 2 * (2 * δ) = δ := by ring
    have h2 : 1 - 2 * δ + δ = 1 - δ := by ring
    rw [h1, h2]
  have hXp : (a ^ (1 - 2 * δ)) ^ p = a := by
    rw [← rpow_mul ha.le, mul_inv_cancel₀ h12.ne', rpow_one]
  have hYq : ((√a * √b) ^ (2 * δ)) ^ q = √a * √b := by
    rw [← rpow_mul (mul_nonneg (sqrt_nonneg a) (sqrt_nonneg b)), mul_inv_cancel₀ h2d.ne',
      rpow_one]
  have hrhs : (a ^ (1 - 2 * δ)) ^ p / p + ((√a * √b) ^ (2 * δ)) ^ q / q =
      (1 - 2 * δ) * a + 2 * δ * (√a * √b) := by
    rw [hXp, hYq, div_inv_eq_mul, div_inv_eq_mul]
    ring
  have hy := hlhs ▸ hrhs ▸ young_inequality_of_nonneg hX hY hpq
  have heq := hlhs ▸ hrhs ▸ young_inequality_eq_iff_of_nonneg hX hY hpq
  rw [hXp, hYq] at heq
  refine ⟨hy, heq.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have hsqrt : √a * √a = √a * √b := by
      calc √a * √a = a := mul_self_sqrt ha.le
      _ = √a * √b := h
    have hsq_eq : √a = √b := mul_left_cancel₀ (sqrt_pos.mpr ha).ne' hsqrt
    exact (sqrt_inj ha.le hb.le).mp hsq_eq
  · rw [h, mul_self_sqrt hb.le]

private lemma kittaneh_manasrah_right_young {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hδh : δ < 1 / 2) :
    2 * (1 - δ) * (√a * √b) ≤ (1 - 2 * δ) * b + a ^ (1 - δ) * b ^ δ ∧
      (2 * (1 - δ) * (√a * √b) = (1 - 2 * δ) * b + a ^ (1 - δ) * b ^ δ ↔ a = b) := by
  have h12 : 0 < 1 - 2 * δ := by linarith
  have h1d : 1 - δ ≠ 0 := by linarith
  have h21d : 0 < 2 * (1 - δ) := by linarith
  let p : ℝ := 2 * (1 - δ) / (1 - 2 * δ)
  let q : ℝ := 2 * (1 - δ)
  have hpq : p.HolderConjugate q :=
    { inv_add_inv_eq_inv := by
        simp only [p, q, inv_one, inv_div]
        field_simp [h1d]
        ring
      left_pos := div_pos h21d h12
      right_pos := h21d }
  have hp0 : p ≠ 0 := hpq.ne_zero
  have hX : 0 ≤ b ^ p⁻¹ := rpow_nonneg hb.le _
  have hY : 0 ≤ (a ^ (1 - δ) * b ^ δ) ^ q⁻¹ :=
    rpow_nonneg (mul_nonneg (rpow_nonneg ha.le _) (rpow_nonneg hb.le _)) _
  have hlhs : b ^ p⁻¹ * (a ^ (1 - δ) * b ^ δ) ^ q⁻¹ = √a * √b := by
    rw [mul_rpow (rpow_nonneg ha.le _) (rpow_nonneg hb.le _), ← rpow_mul ha.le,
      ← rpow_mul hb.le, ← mul_assoc, mul_comm (b ^ p⁻¹), mul_assoc, ← rpow_add hb,
      sqrt_eq_rpow, sqrt_eq_rpow]
    have haexp : (1 - δ) * q⁻¹ = 1 / 2 := by
      simp only [q]
      field_simp [h1d]
    have hbexp : p⁻¹ + δ * q⁻¹ = 1 / 2 := by
      simp only [p, q, inv_div]
      field_simp [h1d]
      ring
    rw [haexp, hbexp]
  have hXp : (b ^ p⁻¹) ^ p = b := by
    rw [← rpow_mul hb.le, inv_mul_cancel₀ hp0, rpow_one]
  have hYq : ((a ^ (1 - δ) * b ^ δ) ^ q⁻¹) ^ q = a ^ (1 - δ) * b ^ δ := by
    rw [← rpow_mul (mul_nonneg (rpow_nonneg ha.le _) (rpow_nonneg hb.le _)),
      inv_mul_cancel₀ h21d.ne', rpow_one]
  have hrhs : q * (b / p + (a ^ (1 - δ) * b ^ δ) / q) =
      (1 - 2 * δ) * b + a ^ (1 - δ) * b ^ δ := by
    simp only [p, q]
    field_simp [h1d]
  have hy := hlhs ▸ young_inequality_of_nonneg hX hY hpq
  have heq := hlhs ▸ young_inequality_eq_iff_of_nonneg hX hY hpq
  rw [hXp, hYq] at hy heq
  have hyq : 2 * (1 - δ) * (√a * √b) ≤ (1 - 2 * δ) * b + a ^ (1 - δ) * b ^ δ := by
    calc 2 * (1 - δ) * (√a * √b)
      _ = q * (√a * √b) := rfl
      _ ≤ q * (b / p + (a ^ (1 - δ) * b ^ δ) / q) :=
          mul_le_mul_of_nonneg_left hy h21d.le
      _ = (1 - 2 * δ) * b + a ^ (1 - δ) * b ^ δ := hrhs
  refine ⟨hyq, ?_⟩
  constructor
  · intro heq_q
    have heq_div : √a * √b = b / p + (a ^ (1 - δ) * b ^ δ) / q := by
      have hmul : q * (√a * √b) = q * (b / p + (a ^ (1 - δ) * b ^ δ) / q) :=
        heq_q.trans hrhs.symm
      exact mul_left_cancel₀ h21d.ne' hmul
    have hba := heq.mp heq_div
    have hdiv : (a / b) ^ (1 - δ) = (1 : ℝ) ^ (1 - δ) := by
      have hb_split : b = b ^ (1 - δ) * b ^ δ := by
        rw [← rpow_add hb, sub_add_cancel, rpow_one]
      rw [div_rpow ha.le hb.le, one_rpow]
      apply (div_eq_one_iff_eq (rpow_pos_of_pos hb _).ne').mpr
      have hmul : a ^ (1 - δ) * b ^ δ = b ^ (1 - δ) * b ^ δ := by linarith
      exact mul_right_cancel₀ (rpow_pos_of_pos hb _).ne' hmul
    have hab1 : a / b = 1 := (rpow_left_inj (div_pos ha hb).le zero_le_one h1d).mp hdiv
    exact (div_eq_one_iff_eq hb.ne').mp hab1
  · intro hab
    subst hab
    rw [mul_self_sqrt ha.le, ← rpow_add ha, sub_add_cancel, rpow_one]
    ring

private lemma kittaneh_manasrah_left_nonneg_of_le_half {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hδ0 : 0 ≤ δ) (hδh : δ ≤ 1 / 2) :
    min (1 - δ) δ * (√a - √b) ^ 2 ≤ (1 - δ) * a + δ * b - a ^ (1 - δ) * b ^ δ := by
  have hmin : min (1 - δ) δ = δ := min_eq_right (by linarith)
  rw [hmin]
  rcases eq_or_lt_of_le hδ0 with rfl | hδ_pos
  · simp [rpow_one, rpow_zero]
  rcases eq_or_lt_of_le hδh with rfl | hδ_lt
  · have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf, ← sqrt_eq_rpow, ← sqrt_eq_rpow, sq_sub_sqrt_eq ha hb]
    linarith
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have h1d0 : 1 - δ ≠ 0 := by linarith
    simp [zero_rpow h1d0, sq_sqrt hb]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [zero_rpow hδ_pos.ne', sq_sqrt ha]
    nlinarith
  have hle := (kittaneh_manasrah_left_young ha_pos hb_pos hδ_pos hδ_lt).1
  rw [sq_sub_sqrt_eq ha hb]
  linarith

private lemma kittaneh_manasrah_right_nonneg_of_le_half {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hδ0 : 0 ≤ δ) (hδh : δ ≤ 1 / 2) :
    (1 - δ) * a + δ * b - a ^ (1 - δ) * b ^ δ ≤ max (1 - δ) δ * (√a - √b) ^ 2 := by
  have hmax : max (1 - δ) δ = 1 - δ := max_eq_left (by linarith)
  rw [hmax]
  rcases eq_or_lt_of_le hδ0 with rfl | hδ_pos
  · simp only [sub_zero, one_mul, zero_mul, add_zero, rpow_one, rpow_zero, mul_one, sub_self]
    exact sq_nonneg _
  rcases eq_or_lt_of_le hδh with rfl | hδ_lt
  · have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf, ← sqrt_eq_rpow, ← sqrt_eq_rpow, sq_sub_sqrt_eq ha hb]
    linarith
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have h1d0 : 1 - δ ≠ 0 := by linarith
    simp [zero_rpow h1d0, sq_sqrt hb]
    nlinarith
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [zero_rpow hδ_pos.ne', sq_sqrt ha]
  have hle := (kittaneh_manasrah_right_young ha_pos hb_pos hδ_lt).1
  rw [sq_sub_sqrt_eq ha hb]
  linarith

/-- **Kittaneh–Manasrah reverse Young lower bound** for nonnegative real numbers `0 ≤ a`, `0 ≤ b`,
and weight `δ ∈ Set.Icc 0 1`:
`min (1 - δ) δ * (√a - √b) ^ 2 ≤ (1 - δ) * a + δ * b - a ^ (1 - δ) * b ^ δ`. -/
theorem kittaneh_manasrah_reverse_young_left_nonneg {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hδ : δ ∈ Set.Icc 0 1) :
    min (1 - δ) δ * (√a - √b) ^ 2 ≤ (1 - δ) * a + δ * b - a ^ (1 - δ) * b ^ δ := by
  rcases le_total δ (1 / 2) with hδh | hδh
  · exact kittaneh_manasrah_left_nonneg_of_le_half ha hb hδ.1 hδh
  · have hsym := kittaneh_manasrah_left_nonneg_of_le_half hb ha (sub_nonneg.mpr hδ.2)
      (by linarith)
    rw [sub_sub_cancel, min_comm, sub_sq_comm] at hsym
    nlinarith [mul_comm (b ^ δ) (a ^ (1 - δ))]

/-- **Kittaneh–Manasrah reverse Young upper bound** for nonnegative real numbers `0 ≤ a`, `0 ≤ b`,
and weight `δ ∈ Set.Icc 0 1`:
`(1 - δ) * a + δ * b - a ^ (1 - δ) * b ^ δ ≤ max (1 - δ) δ * (√a - √b) ^ 2`. -/
theorem kittaneh_manasrah_reverse_young_right_nonneg {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hδ : δ ∈ Set.Icc 0 1) :
    (1 - δ) * a + δ * b - a ^ (1 - δ) * b ^ δ ≤ max (1 - δ) δ * (√a - √b) ^ 2 := by
  rcases le_total δ (1 / 2) with hδh | hδh
  · exact kittaneh_manasrah_right_nonneg_of_le_half ha hb hδ.1 hδh
  · have hsym := kittaneh_manasrah_right_nonneg_of_le_half hb ha (sub_nonneg.mpr hδ.2)
      (by linarith)
    rw [sub_sub_cancel, max_comm, sub_sq_comm] at hsym
    nlinarith [mul_comm (b ^ δ) (a ^ (1 - δ))]

/-- **Kittaneh–Manasrah reverse Young inequality** for nonnegative real numbers `0 ≤ a`, `0 ≤ b`,
and weight `δ ∈ Set.Icc 0 1`. -/
theorem kittaneh_manasrah_reverse_young_nonneg {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hδ : δ ∈ Set.Icc 0 1) :
    min (1 - δ) δ * (√a - √b) ^ 2 ≤ (1 - δ) * a + δ * b - a ^ (1 - δ) * b ^ δ ∧
      (1 - δ) * a + δ * b - a ^ (1 - δ) * b ^ δ ≤ max (1 - δ) δ * (√a - √b) ^ 2 :=
  ⟨kittaneh_manasrah_reverse_young_left_nonneg ha hb hδ,
    kittaneh_manasrah_reverse_young_right_nonneg ha hb hδ⟩

/-- **Kittaneh–Manasrah reverse Young inequality** for strictly positive real numbers `0 < a`,
`0 < b`, and weight `δ ∈ Set.Icc 0 1`. -/
theorem kittaneh_manasrah_reverse_young {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hδ : δ ∈ Set.Icc 0 1) :
    min (1 - δ) δ * (√a - √b) ^ 2 ≤ (1 - δ) * a + δ * b - a ^ (1 - δ) * b ^ δ ∧
      (1 - δ) * a + δ * b - a ^ (1 - δ) * b ^ δ ≤ max (1 - δ) δ * (√a - √b) ^ 2 :=
  kittaneh_manasrah_reverse_young_nonneg ha.le hb.le hδ

private lemma kittaneh_manasrah_strict_of_lt_half {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hδ0 : 0 < δ) (hδh : δ < 1 / 2) :
    min (1 - δ) δ * (√a - √b) ^ 2 < (1 - δ) * a + δ * b - a ^ (1 - δ) * b ^ δ ∧
      (1 - δ) * a + δ * b - a ^ (1 - δ) * b ^ δ < max (1 - δ) δ * (√a - √b) ^ 2 := by
  have hmin : min (1 - δ) δ = δ := min_eq_right (by linarith)
  have hmax : max (1 - δ) δ = 1 - δ := max_eq_left (by linarith)
  have hL := kittaneh_manasrah_left_young ha hb hδ0 hδh
  have hR := kittaneh_manasrah_right_young ha hb hδh
  have hsq : (√a - √b) ^ 2 = a + b - 2 * (√a * √b) := sq_sub_sqrt_eq ha.le hb.le
  rw [hmin, hmax, hsq]
  refine ⟨lt_of_le_of_ne (by linarith [hL.1]) (fun heq ↦ hab (hL.2.mp (by linarith))),
    lt_of_le_of_ne (by linarith [hR.1]) (fun heq ↦ hab (hR.2.mp (by linarith)))⟩

/-- Strict separation in **Kittaneh–Manasrah's reverse Young inequality** whenever `0 < a`,
`0 < b`, `a ≠ b`, `δ ∈ Set.Ioo 0 1`, and `δ ≠ 1 / 2`. -/
theorem kittaneh_manasrah_reverse_young_strict {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hδ : δ ∈ Set.Ioo 0 1) (hδh : δ ≠ 1 / 2) :
    min (1 - δ) δ * (√a - √b) ^ 2 < (1 - δ) * a + δ * b - a ^ (1 - δ) * b ^ δ ∧
      (1 - δ) * a + δ * b - a ^ (1 - δ) * b ^ δ < max (1 - δ) δ * (√a - √b) ^ 2 := by
  rcases lt_or_gt_of_ne hδh with hlt | hgt
  · exact kittaneh_manasrah_strict_of_lt_half ha hb hab hδ.1 hlt
  · have hsym := kittaneh_manasrah_strict_of_lt_half hb ha hab.symm
      (sub_pos.mpr hδ.2) (by linarith)
    rw [sub_sub_cancel, min_comm, max_comm, sub_sq_comm] at hsym
    have hmul : b ^ δ * a ^ (1 - δ) = a ^ (1 - δ) * b ^ δ := mul_comm _ _
    have hlin : δ * b + (1 - δ) * a - b ^ δ * a ^ (1 - δ) =
        (1 - δ) * a + δ * b - a ^ (1 - δ) * b ^ δ := by
      rw [hmul]; ring
    rw [hlin] at hsym
    exact hsym

/-- Diagonal equality for **Kittaneh–Manasrah's reverse Young inequality** at `a = b` (`0 ≤ a`,
`δ ∈ Set.Icc 0 1`): both remainder bounds and the Young gap vanish. -/
theorem kittaneh_manasrah_reverse_young_eq_of_eq {a δ : ℝ} (ha : 0 ≤ a)
    (hδ : δ ∈ Set.Icc 0 1) :
    min (1 - δ) δ * (√a - √a) ^ 2 = 0 ∧
      (1 - δ) * a + δ * a - a ^ (1 - δ) * a ^ δ = 0 ∧
      max (1 - δ) δ * (√a - √a) ^ 2 = 0 := by
  have hgap : (1 - δ) * a + δ * a - a ^ (1 - δ) * a ^ δ = 0 := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rcases eq_or_lt_of_le hδ.1 with rfl | hδ0
      · simp
      · simp [zero_rpow hδ0.ne']
    · rw [← rpow_add ha_pos, sub_add_cancel, rpow_one]
      ring
  simp [hgap]

/-- Symmetric-weight equality for **Kittaneh–Manasrah's reverse Young inequality** at `δ = 1 / 2`
(`0 ≤ a`, `0 ≤ b`): all three expressions coincide with `(1 / 2) * (√a - √b) ^ 2`. -/
theorem kittaneh_manasrah_reverse_young_eq_of_half {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 - 1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b - a ^ (1 - 1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) =
      (1 / 2 : ℝ) * (√a - √b) ^ 2 := by
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf, ← sqrt_eq_rpow, ← sqrt_eq_rpow, sq_sub_sqrt_eq ha hb]
  ring

/-- **Bounded reverse Young inequality** for `0 ≤ m`, `a, b ∈ Set.Icc m M`, and
`δ ∈ Set.Icc 0 1`:
`(1 - δ) * a + δ * b - a ^ (1 - δ) * b ^ δ ≤ max (1 - δ) δ * (√M - √m) ^ 2`. -/
theorem bounded_reverse_young_nonneg {a b m M δ : ℝ} (hm : 0 ≤ m) (ha : a ∈ Set.Icc m M)
    (hb : b ∈ Set.Icc m M) (hδ : δ ∈ Set.Icc 0 1) :
    (1 - δ) * a + δ * b - a ^ (1 - δ) * b ^ δ ≤ max (1 - δ) δ * (√M - √m) ^ 2 := by
  have ha0 : 0 ≤ a := hm.trans ha.1
  have hb0 : 0 ≤ b := hm.trans hb.1
  have hkm := kittaneh_manasrah_reverse_young_right_nonneg ha0 hb0 hδ
  have hsq_le : (√a - √b) ^ 2 ≤ (√M - √m) ^ 2 := by
    have h1 : √a - √b ≤ √M - √m := sub_le_sub (sqrt_le_sqrt ha.2) (sqrt_le_sqrt hb.1)
    have h2 : √b - √a ≤ √M - √m := sub_le_sub (sqrt_le_sqrt hb.2) (sqrt_le_sqrt ha.1)
    have habs : |√a - √b| ≤ √M - √m := abs_sub_le_iff.mpr ⟨h1, h2⟩
    calc (√a - √b) ^ 2
      _ = |√a - √b| ^ 2 := (sq_abs _).symm
      _ ≤ (√M - √m) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hmax0 : 0 ≤ max (1 - δ) δ := le_max_of_le_right hδ.1
  exact hkm.trans (mul_le_mul_of_nonneg_left hsq_le hmax0)

/-- **Bounded reverse Young inequality** for strictly positive lower bound `0 < m`,
`a, b ∈ Set.Icc m M`, and `δ ∈ Set.Icc 0 1`. -/
theorem bounded_reverse_young {a b m M δ : ℝ} (hm : 0 < m) (ha : a ∈ Set.Icc m M)
    (hb : b ∈ Set.Icc m M) (hδ : δ ∈ Set.Icc 0 1) :
    (1 - δ) * a + δ * b - a ^ (1 - δ) * b ^ δ ≤ max (1 - δ) δ * (√M - √m) ^ 2 :=
  bounded_reverse_young_nonneg hm.le ha hb hδ

end KittanehManasrah

/-! ### 3. Kantorovich-Type Reverse Young Inequalities -/

section KantorovichReverseYoung

private lemma one_add_mul_sub_le_rpow_of_one_le {x r : ℝ} (hx : 0 ≤ x) (hr : 1 ≤ r) :
    1 + r * (x - 1) ≤ x ^ r := by
  rcases eq_or_lt_of_le hr with rfl | hr_lt
  · simp
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := sub_pos.mpr hr_lt
  let q : ℝ := r / (r - 1)
  have hpq : r.HolderConjugate q :=
    { inv_add_inv_eq_inv := by simp only [q, inv_one, inv_div]; field_simp; ring
      left_pos := hr0
      right_pos := div_pos hr0 hr1 }
  have hy := young_inequality_of_nonneg hx zero_le_one hpq
  rw [mul_one, one_rpow] at hy
  have hmul := mul_le_mul_of_nonneg_left hy hr0.le
  have hcalc : r * (x ^ r / r + 1 / q) = x ^ r + (r - 1) := by
    simp only [q]
    field_simp
  linarith

private lemma kantorovich_reverse_young_self_of_le_half {a b δ : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hδh : δ ≤ 1 / 2) :
    (1 - δ) * a + δ * b ≤ kantorovichRatio (a / b) ^ max (1 - δ) δ * (a ^ (1 - δ) * b ^ δ) := by
  have hmax : max (1 - δ) δ = 1 - δ := max_eq_left (by linarith)
  rw [hmax]
  set t : ℝ := a / b
  have ht : 0 < t := div_pos ha hb
  have hbern := one_add_mul_sub_le_rpow_of_one_le
    (x := (t + 1) / 2) (r := 2 * (1 - δ)) (by positivity) (by linarith)
  have hlhs : 1 + 2 * (1 - δ) * ((t + 1) / 2 - 1) = (1 - δ) * t + δ := by ring
  have hsq : ((t + 1) / 2) ^ (2 : ℝ) = kantorovichRatio t * t := by
    rw [rpow_two, kantorovichRatio_def]
    field_simp
    ring
  have hrhs : ((t + 1) / 2) ^ (2 * (1 - δ)) = kantorovichRatio t ^ (1 - δ) * t ^ (1 - δ) := by
    have hx0 : 0 ≤ (t + 1) / 2 := by positivity
    rw [rpow_mul hx0, hsq, mul_rpow (kantorovichRatio_pos ht).le ht.le]
  rw [hlhs, hrhs] at hbern
  have hmul := mul_le_mul_of_nonneg_right hbern hb.le
  have hL : ((1 - δ) * t + δ) * b = (1 - δ) * a + δ * b := by
    simp only [t]
    field_simp
  have hR : kantorovichRatio t ^ (1 - δ) * t ^ (1 - δ) * b =
      kantorovichRatio t ^ (1 - δ) * (a ^ (1 - δ) * b ^ δ) := by
    have htb : t ^ (1 - δ) * b = a ^ (1 - δ) * b ^ δ := by
      have hb_split : b = b ^ (1 - δ) * b ^ δ := by
        rw [← rpow_add hb, sub_add_cancel, rpow_one]
      calc t ^ (1 - δ) * b
        _ = (a ^ (1 - δ) / b ^ (1 - δ)) * (b ^ (1 - δ) * b ^ δ) := by
            rw [show t = a / b from rfl, div_rpow ha.le hb.le, ← hb_split]
        _ = a ^ (1 - δ) * b ^ δ := by
            field_simp [(rpow_pos_of_pos hb _).ne']
    rw [mul_assoc, htb]
  linarith

/-- **Kantorovich reverse Young inequality** (self-ratio form): for `0 < a`, `0 < b`, and
`δ ∈ Set.Icc 0 1`,
`(1 - δ) * a + δ * b ≤ kantorovichRatio (a / b) ^ max (1 - δ) δ * (a ^ (1 - δ) * b ^ δ)`. -/
theorem kantorovich_reverse_young_self {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hδ : δ ∈ Set.Icc 0 1) :
    (1 - δ) * a + δ * b ≤
      kantorovichRatio (a / b) ^ max (1 - δ) δ * (a ^ (1 - δ) * b ^ δ) := by
  rcases eq_or_lt_of_le hδ.1 with rfl | _
  · simp only [sub_zero, one_mul, zero_mul, add_zero, max_eq_left zero_le_one, rpow_one,
      rpow_zero, mul_one]
    exact le_mul_of_one_le_left ha.le (one_le_kantorovichRatio (div_pos ha hb))
  rcases eq_or_lt_of_le hδ.2 with rfl | _
  · simp only [sub_self, zero_mul, one_mul, zero_add, max_eq_right zero_le_one, rpow_one,
      rpow_zero]
    exact le_mul_of_one_le_left hb.le (one_le_kantorovichRatio (div_pos ha hb))
  rcases le_total δ (1 / 2) with hδh | hδh
  · exact kantorovich_reverse_young_self_of_le_half ha hb hδh
  · have hsym := kantorovich_reverse_young_self_of_le_half hb ha (δ := 1 - δ) (by linarith)
    rw [sub_sub_cancel, max_comm, ← inv_div a b,
      kantorovichRatio_inv (div_pos ha hb).ne'] at hsym
    have hL : δ * b + (1 - δ) * a = (1 - δ) * a + δ * b := by ring
    have hR : b ^ δ * a ^ (1 - δ) = a ^ (1 - δ) * b ^ δ := mul_comm _ _
    rwa [hL, hR] at hsym

/-- **Kantorovich reverse Young inequality** (`L`-bounded form): for `0 < a`, `0 < b`,
`δ ∈ Set.Icc 0 1`, `1 ≤ L`, and `L⁻¹ ≤ a / b ≤ L`,
`(1 - δ) * a + δ * b ≤ kantorovichRatio L ^ max (1 - δ) δ * (a ^ (1 - δ) * b ^ δ)`. -/
theorem kantorovich_reverse_young {a b δ L : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hδ : δ ∈ Set.Icc 0 1) (hL : 1 ≤ L) (hlo : L⁻¹ ≤ a / b) (hhi : a / b ≤ L) :
    (1 - δ) * a + δ * b ≤
      kantorovichRatio L ^ max (1 - δ) δ * (a ^ (1 - δ) * b ^ δ) := by
  have hk_le : kantorovichRatio (a / b) ≤ kantorovichRatio L :=
    kantorovichRatio_le_of_inv_le_le hL hlo hhi
  have hmax0 : 0 ≤ max (1 - δ) δ := le_max_of_le_right hδ.1
  have hrpow : kantorovichRatio (a / b) ^ max (1 - δ) δ ≤
      kantorovichRatio L ^ max (1 - δ) δ :=
    rpow_le_rpow (kantorovichRatio_pos (div_pos ha hb)).le hk_le hmax0
  have hgeom0 : 0 ≤ a ^ (1 - δ) * b ^ δ :=
    mul_nonneg (rpow_nonneg ha.le _) (rpow_nonneg hb.le _)
  exact (kantorovich_reverse_young_self ha hb hδ).trans
    (mul_le_mul_of_nonneg_right hrpow hgeom0)

/-- Strict-bound (`1 < L`) specialization of `PaperLib.Real.kantorovich_reverse_young`. -/
theorem kantorovich_reverse_young_of_lt {a b δ L : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hδ : δ ∈ Set.Icc 0 1) (hL : 1 < L) (hlo : L⁻¹ ≤ a / b) (hhi : a / b ≤ L) :
    (1 - δ) * a + δ * b ≤
      kantorovichRatio L ^ max (1 - δ) δ * (a ^ (1 - δ) * b ^ δ) :=
  kantorovich_reverse_young ha hb hδ hL.le hlo hhi

/-- Strict interior-ratio **Kantorovich reverse Young inequality**: when `1 < L` and
`L⁻¹ < a / b < L`, the upper bound with `kantorovichRatio L ^ max (1 - δ) δ` is strict. -/
theorem kantorovich_reverse_young_lt {a b δ L : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hδ : δ ∈ Set.Icc 0 1) (hL : 1 < L) (hlo : L⁻¹ < a / b) (hhi : a / b < L) :
    (1 - δ) * a + δ * b <
      kantorovichRatio L ^ max (1 - δ) δ * (a ^ (1 - δ) * b ^ δ) := by
  have hk_lt : kantorovichRatio (a / b) < kantorovichRatio L :=
    kantorovichRatio_lt_of_inv_lt_lt hL hlo hhi
  have hmax_pos : 0 < max (1 - δ) δ := by
    rcases le_total δ (1 / 2) with hδh | hδh
    · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hrpow : kantorovichRatio (a / b) ^ max (1 - δ) δ <
      kantorovichRatio L ^ max (1 - δ) δ :=
    rpow_lt_rpow (kantorovichRatio_pos (div_pos ha hb)).le hk_lt hmax_pos
  have hgeom_pos : 0 < a ^ (1 - δ) * b ^ δ :=
    mul_pos (rpow_pos_of_pos ha _) (rpow_pos_of_pos hb _)
  exact (kantorovich_reverse_young_self ha hb hδ).trans_lt
    (mul_lt_mul_of_pos_right hrpow hgeom_pos)

/-- Interval-bounded **Kantorovich reverse Young inequality**: for `0 < m`, `a, b ∈ Set.Icc m M`,
and `δ ∈ Set.Icc 0 1`, the ratio `a / b` lies in `[(M / m)⁻¹, M / m]`, giving
`(1 - δ) * a + δ * b ≤ kantorovichRatio (M / m) ^ max (1 - δ) δ * (a ^ (1 - δ) * b ^ δ)`. -/
theorem kantorovich_reverse_young_of_mem_Icc {a b m M δ : ℝ} (hm : 0 < m)
    (ha : a ∈ Set.Icc m M) (hb : b ∈ Set.Icc m M) (hδ : δ ∈ Set.Icc 0 1) :
    (1 - δ) * a + δ * b ≤
      kantorovichRatio (M / m) ^ max (1 - δ) δ * (a ^ (1 - δ) * b ^ δ) := by
  have ha0 : 0 < a := lt_of_lt_of_le hm ha.1
  have hb0 : 0 < b := lt_of_lt_of_le hm hb.1
  have hmM : m ≤ M := ha.1.trans ha.2
  have hL : 1 ≤ M / m := (one_le_div hm).mpr hmM
  have hM0 : 0 < M := lt_of_lt_of_le hm hmM
  have hlo : (M / m)⁻¹ ≤ a / b := by
    rw [inv_div]
    exact div_le_div₀ ha0.le ha.1 hb0 hb.2
  have hhi : a / b ≤ M / m := div_le_div₀ hM0.le ha.2 hm hb.1
  exact kantorovich_reverse_young ha0 hb0 hδ hL hlo hhi

end KantorovichReverseYoung

/-! ### 4. Non-Vacuity, Equality, and Sharpness Witnesses -/

section Witnesses

private lemma reverse_young_strict_witness :
    let a : ℝ := 4
    let b : ℝ := 1
    let δ : ℝ := 1 / 4
    0 < a ∧ 0 < b ∧ δ ∈ Set.Icc 0 1 ∧
      a ^ (1 - δ) * b ^ δ = 2 * √2 ∧
      min (1 - δ) δ * (√a - √b) ^ 2 < (1 - δ) * a + δ * b - a ^ (1 - δ) * b ^ δ ∧
      (1 - δ) * a + δ * b - a ^ (1 - δ) * b ^ δ < max (1 - δ) δ * (√a - √b) ^ 2 ∧
      a ^ (1 - δ) * b ^ δ < (1 - δ) * a + δ * b ∧
      (1 - δ) * a + δ * b <
        kantorovichRatio (a / b) ^ max (1 - δ) δ * (a ^ (1 - δ) * b ^ δ) := by
  dsimp only
  have hgeom : (4 : ℝ) ^ (1 - (1 / 4 : ℝ)) * (1 : ℝ) ^ (1 / 4 : ℝ) = 2 * √2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    have hexp : (2 : ℝ) * (1 - (1 / 4 : ℝ)) = 1 + 1 / 2 := by norm_num
    rw [one_rpow, mul_one]
    nth_rw 1 [h4]
    rw [← rpow_mul (by norm_num), hexp, rpow_add (by norm_num), rpow_one, ← sqrt_eq_rpow]
  have hsqrt2_hi : 2 * √2 < 3 := by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrt2_lo : 5 / 2 < 2 * √2 := by
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg 2]
  have hsqrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have hkm_lo : min (1 - (1 / 4 : ℝ)) (1 / 4) * (√4 - √1) ^ 2 <
      (1 - (1 / 4 : ℝ)) * 4 + (1 / 4 : ℝ) * 1 -
        (4 : ℝ) ^ (1 - (1 / 4 : ℝ)) * (1 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [hgeom, hsqrt4, sqrt_one]
    norm_num at hsqrt2_hi ⊢
    linarith
  have hkm_hi : (1 - (1 / 4 : ℝ)) * 4 + (1 / 4 : ℝ) * 1 -
        (4 : ℝ) ^ (1 - (1 / 4 : ℝ)) * (1 : ℝ) ^ (1 / 4 : ℝ) <
      max (1 - (1 / 4 : ℝ)) (1 / 4) * (√4 - √1) ^ 2 := by
    rw [hgeom, hsqrt4, sqrt_one]
    norm_num at hsqrt2_lo ⊢
    linarith
  have hgap : (4 : ℝ) ^ (1 - (1 / 4 : ℝ)) * (1 : ℝ) ^ (1 / 4 : ℝ) <
      (1 - (1 / 4 : ℝ)) * 4 + (1 / 4 : ℝ) * 1 := by
    rw [hgeom]
    linarith
  have hkant : (1 - (1 / 4 : ℝ)) * 4 + (1 / 4 : ℝ) * 1 <
      kantorovichRatio ((4 : ℝ) / 1) ^ max (1 - (1 / 4 : ℝ)) (1 / 4) *
        ((4 : ℝ) ^ (1 - (1 / 4 : ℝ)) * (1 : ℝ) ^ (1 / 4 : ℝ)) := by
    have hk4 : kantorovichRatio ((4 : ℝ) / 1) = (5 / 4 : ℝ) ^ (2 : ℝ) := by
      rw [kantorovichRatio_def]
      norm_num
    have hmax : max (1 - (1 / 4 : ℝ)) (1 / 4) = 3 / 4 := by norm_num
    have hrpow_id : ((5 / 4 : ℝ) ^ (2 : ℝ)) ^ (3 / 4 : ℝ) * (2 * √2) =
        (5 / 2 : ℝ) * √(5 / 2) := by
      have h1 : ((5 / 4 : ℝ) ^ (2 : ℝ)) ^ (3 / 4 : ℝ) = (5 / 4 : ℝ) ^ (1 + 1 / 2 : ℝ) := by
        rw [← rpow_mul (by norm_num)]
        norm_num
      rw [h1, rpow_add (by norm_num), rpow_one, ← sqrt_eq_rpow]
      have hmul : √(5 / 4 : ℝ) * √(2 : ℝ) = √(5 / 2 : ℝ) := by
        rw [← sqrt_mul (by norm_num)]
        norm_num
      calc (5 / 4 : ℝ) * √(5 / 4) * (2 * √2)
        _ = (5 / 2) * (√(5 / 4) * √2) := by ring
        _ = (5 / 2) * √(5 / 2) := by rw [hmul]
    rw [hgeom, hk4, hmax, hrpow_id]
    have hsqrt52 : 0 ≤ √(5 / 2 : ℝ) := sqrt_nonneg _
    have hsq52 : √(5 / 2 : ℝ) ^ 2 = 5 / 2 := sq_sqrt (by norm_num)
    nlinarith
  exact ⟨by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩,
    hgeom, hkm_lo, hkm_hi, hgap, hkant⟩

-- Concrete non-vacuity and strict-gap witness at `a = 4`, `b = 1`, `δ = 1 / 4`.
example :
    let a : ℝ := 4
    let b : ℝ := 1
    let δ : ℝ := 1 / 4
    0 < a ∧ 0 < b ∧ δ ∈ Set.Icc 0 1 ∧
      a ^ (1 - δ) * b ^ δ = 2 * √2 ∧
      min (1 - δ) δ * (√a - √b) ^ 2 < (1 - δ) * a + δ * b - a ^ (1 - δ) * b ^ δ ∧
      (1 - δ) * a + δ * b - a ^ (1 - δ) * b ^ δ < max (1 - δ) δ * (√a - √b) ^ 2 ∧
      a ^ (1 - δ) * b ^ δ < (1 - δ) * a + δ * b ∧
      (1 - δ) * a + δ * b <
        kantorovichRatio (a / b) ^ max (1 - δ) δ * (a ^ (1 - δ) * b ^ δ) :=
  reverse_young_strict_witness

-- Equality witness at `a = b = 2`, `δ = 1 / 4`: the Kittaneh–Manasrah remainder bounds and
-- Young gap vanish, and the Kantorovich reverse Young inequality holds with equality.
example :
    let a : ℝ := 2
    let δ : ℝ := 1 / 4
    0 < a ∧ δ ∈ Set.Icc 0 1 ∧
      min (1 - δ) δ * (√a - √a) ^ 2 = 0 ∧
      (1 - δ) * a + δ * a - a ^ (1 - δ) * a ^ δ = 0 ∧
      max (1 - δ) δ * (√a - √a) ^ 2 = 0 ∧
      (1 - δ) * a + δ * a =
        kantorovichRatio (a / a) ^ max (1 - δ) δ * (a ^ (1 - δ) * a ^ δ) := by
  dsimp only
  have hkm := kittaneh_manasrah_reverse_young_eq_of_eq (a := 2) (δ := 1 / 4)
    (by norm_num) ⟨by norm_num, by norm_num⟩
  have ha_eq : (2 : ℝ) ^ (1 - (1 / 4 : ℝ)) * (2 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
    rw [← rpow_add (by norm_num)]
    norm_num
  have hkant : (1 - (1 / 4 : ℝ)) * 2 + (1 / 4 : ℝ) * 2 =
      kantorovichRatio ((2 : ℝ) / 2) ^ max (1 - (1 / 4 : ℝ)) (1 / 4) *
        ((2 : ℝ) ^ (1 - (1 / 4 : ℝ)) * (2 : ℝ) ^ (1 / 4 : ℝ)) := by
    rw [div_self (by norm_num), kantorovichRatio_one, one_rpow, one_mul, ha_eq]
    ring
  exact ⟨by norm_num, ⟨by norm_num, by norm_num⟩, hkm.1, hkm.2.1, hkm.2.2, hkant⟩

-- Sharpness witness for the Kittaneh–Manasrah upper weight `max (1 - δ) δ`: at `a = 4`, `b = 1`,
-- `δ = 1 / 4`, replacing `max (1 - δ) δ` by `min (1 - δ) δ` violates the upper bound.
example :
    let a : ℝ := 4
    let b : ℝ := 1
    let δ : ℝ := 1 / 4
    0 < a ∧ 0 < b ∧ δ ∈ Set.Icc 0 1 ∧
      min (1 - δ) δ * (√a - √b) ^ 2 < (1 - δ) * a + δ * b - a ^ (1 - δ) * b ^ δ :=
  let h := reverse_young_strict_witness
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1⟩

-- Boundary attainment witness for the Kittaneh–Manasrah upper weight `max (1 - δ) δ`: at
-- `a = 1`, `b = 0`, `δ = 1 / 4`, the Young gap attains `max (1 - δ) δ * (√a - √b) ^ 2 = 3 / 4`
-- strictly above `min (1 - δ) δ * (√a - √b) ^ 2 = 1 / 4`.
example :
    let a : ℝ := 1
    let b : ℝ := 0
    let δ : ℝ := 1 / 4
    0 ≤ a ∧ 0 ≤ b ∧ δ ∈ Set.Icc 0 1 ∧
      min (1 - δ) δ * (√a - √b) ^ 2 <
        (1 - δ) * a + δ * b - a ^ (1 - δ) * b ^ δ ∧
      (1 - δ) * a + δ * b - a ^ (1 - δ) * b ^ δ =
        max (1 - δ) δ * (√a - √b) ^ 2 := by
  dsimp only
  norm_num [zero_rpow]

/-- Exact attainment of the Kantorovich reverse Young bound at `δ = 1 / 2`: for every `1 ≤ L`,
taking `a = L` and `b = 1` gives equality in `PaperLib.Real.kantorovich_reverse_young`. -/
theorem kantorovich_reverse_young_half_eq_attained {L : ℝ} (hL : 1 ≤ L) :
    let a : ℝ := L
    let b : ℝ := 1
    let δ : ℝ := 1 / 2
    0 < a ∧ 0 < b ∧ δ ∈ Set.Icc 0 1 ∧ L⁻¹ ≤ a / b ∧ a / b ≤ L ∧
      (1 - δ) * a + δ * b =
        kantorovichRatio L ^ max (1 - δ) δ * (a ^ (1 - δ) * b ^ δ) := by
  dsimp only
  have hL0 : 0 < L := by linarith
  have hinv : L⁻¹ ≤ L / 1 := by
    rw [div_one]
    exact (inv_le_one_of_one_le₀ hL).trans hL
  have hmax : max (1 - (1 / 2 : ℝ)) (1 / 2) = 1 / 2 := by norm_num
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hrhs : kantorovichRatio L ^ (1 / 2 : ℝ) * (L ^ (1 / 2 : ℝ) * (1 : ℝ) ^ (1 / 2 : ℝ)) =
      (L + 1) / 2 := by
    rw [one_rpow, mul_one, ← mul_rpow (kantorovichRatio_pos hL0).le hL0.le]
    have hprod : kantorovichRatio L * L = ((L + 1) / 2) ^ (2 : ℝ) := by
      rw [kantorovichRatio_def, rpow_two]
      field_simp
      ring
    rw [hprod, ← rpow_mul (by positivity)]
    norm_num
  refine ⟨hL0, zero_lt_one, ⟨by norm_num, by norm_num⟩, hinv, by rw [div_one], ?_⟩
  rw [hmax, hhalf, hrhs]
  ring

/-- Sharpness of the Kantorovich factor: for every `L > 1` and `δ ∈ Set.Ioo 0 1`, taking `a = L`
and `b = 1` shows that `kantorovichRatio L ^ max (1 - δ) δ` cannot be lowered to `1` (nor to any
`C ≤ 1`). -/
theorem kantorovich_reverse_young_not_le_one {L δ C : ℝ} (hL : 1 < L)
    (hδ : δ ∈ Set.Ioo 0 1) (hC : C ≤ 1) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ L⁻¹ ≤ a / b ∧ a / b ≤ L ∧
      C * (a ^ (1 - δ) * b ^ δ) < (1 - δ) * a + δ * b := by
  refine ⟨L, 1, by linarith, zero_lt_one, ?_, ?_, ?_⟩
  · rw [div_one]
    exact (inv_le_one_of_one_le₀ hL.le).trans hL.le
  · rw [div_one]
  · have hkm := kittaneh_manasrah_reverse_young_left_nonneg (a := L) (b := 1) (δ := δ)
      (by linarith) zero_le_one ⟨hδ.1.le, hδ.2.le⟩
    have hmin : 0 < min (1 - δ) δ := lt_min (sub_pos.mpr hδ.2) hδ.1
    have hsqrt : 0 < (√L - √1) ^ 2 := by
      rw [sqrt_one]
      exact pow_pos (sub_pos.mpr ((lt_sqrt zero_le_one).mpr (by simpa using hL))) 2
    have hgap : L ^ (1 - δ) * (1 : ℝ) ^ δ < (1 - δ) * L + δ * 1 := by
      linarith [mul_pos hmin hsqrt]
    have hgeom : 0 < L ^ (1 - δ) * (1 : ℝ) ^ δ := by positivity
    calc C * (L ^ (1 - δ) * (1 : ℝ) ^ δ)
      _ ≤ 1 * (L ^ (1 - δ) * (1 : ℝ) ^ δ) := mul_le_mul_of_nonneg_right hC hgeom.le
      _ < (1 - δ) * L + δ * 1 := by simpa only [one_mul] using hgap

/-- Concrete numerical counterexample showing `kantorovichRatio L ^ max (1 - δ) δ` cannot be
replaced by `1`: at `L = 4`, `a = 4`, `b = 1`, `δ = 1 / 4`, we have `L⁻¹ ≤ a / b ≤ L` yet
`1 * (a ^ (1 - δ) * b ^ δ) < (1 - δ) * a + δ * b`. -/
theorem kantorovich_reverse_young_one_counterexample :
    let L : ℝ := 4
    let a : ℝ := 4
    let b : ℝ := 1
    let δ : ℝ := 1 / 4
    1 < L ∧ 0 < a ∧ 0 < b ∧ δ ∈ Set.Ioo 0 1 ∧ L⁻¹ ≤ a / b ∧ a / b ≤ L ∧
      1 * (a ^ (1 - δ) * b ^ δ) < (1 - δ) * a + δ * b :=
  let h := reverse_young_strict_witness
  ⟨by norm_num, h.1, h.2.1, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num,
    by simpa only [one_mul] using h.2.2.2.2.2.2.1⟩

end Witnesses

end PaperLib.Real
