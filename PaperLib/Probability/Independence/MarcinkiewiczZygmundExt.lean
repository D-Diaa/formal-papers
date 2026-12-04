module

public import PaperLib.Analysis.BanachLocalTheory.Kahane
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Convex.Integral
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# The Marcinkiewicz--Zygmund Inequality for Independent Centered Sums

For a finite family `(X i)_{i ∈ s}` of mutually independent centered real-valued random variables
in `L^p(P)` (`1 ≤ p < ∞`), this module proves the classical two-sided **Marcinkiewicz--Zygmund
inequality** (Marcinkiewicz & Zygmund 1937; Chow & Teicher 1988, Section 10.3, Theorem 2) comparing
`∫ ω, |∑ i ∈ s, X i ω| ^ p ∂P` with `∫ ω, (∑ i ∈ s, |X i ω| ^ 2) ^ (p / 2) ∂P` up to explicit
positive constants derived from Khintchine's scalar constants, under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.marcinkiewiczZygmundLowerConst`,
  `ProbabilityTheory.marcinkiewiczZygmundUpperConst`,
  `ProbabilityTheory.marcinkiewiczZygmundLowerConst_pos`,
  `ProbabilityTheory.marcinkiewiczZygmundUpperConst_pos`: universal lower and upper moment
  constants `(A_p / 2) ^ p` and `(2 * B_p) ^ p`, regime formulas, and `(1 / p)`-th root identities.
- `ProbabilityTheory.integrable_abs_sum_rpow`, `ProbabilityTheory.integrable_sum_sq_rpow_half`,
  `ProbabilityTheory.integral_abs_sum_subset_rpow_le`: Bochner integrability and subset-sum
  conditional Jensen inequality.
- `ProbabilityTheory.integral_abs_sum_rpow_le_marcinkiewiczZygmund`,
  `ProbabilityTheory.marcinkiewiczZygmundLowerConst_mul_integral_sum_sq_rpow_le`,
  `ProbabilityTheory.marcinkiewicz_zygmund_moment_bounds`,
  `ProbabilityTheory.rpow_integral_abs_sum_rpow_le_marcinkiewiczZygmund`,
  `ProbabilityTheory.marcinkiewiczZygmund_mul_rpow_integral_sum_sq_rpow_le`,
  `ProbabilityTheory.marcinkiewicz_zygmund_rpow_bounds`,
  `ProbabilityTheory.marcinkiewicz_zygmund_moment_bounds_of_ae_abs_le`,
  `ProbabilityTheory.marcinkiewicz_zygmund_rpow_bounds_of_ae_abs_le`: upper, lower, and two-sided
  `p`-th moment and `(1 / p)`-th power bounds, plus almost-surely bounded specializations.
- `ProbabilityTheory.iIndepFun.integral_sum_sq_eq_sum_integral_sq`,
  `ProbabilityTheory.integral_abs_sum_rpow_two_eq_integral_sum_sq`,
  `ProbabilityTheory.exists_nontrivial_marcinkiewiczZygmund_witness`,
  `ProbabilityTheory.not_exists_marcinkiewiczZygmund_upper_without_zero_mean`: exact `p = 2`
  Pythagorean identities, `[Nontrivial]` Rademacher witness at `p = 1` and `p = 4`, and
  shifted-Rademacher centering counterexample.
-/

public section
noncomputable section
open Finset Filter MeasureTheory PaperLib.BanachLocalTheory Real TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Marcinkiewicz--Zygmund constants and regime properties -/
section Constants

/-- Universal lower moment constant `(A_p / 2) ^ p` in the Marcinkiewicz--Zygmund inequality. -/
def marcinkiewiczZygmundLowerConst (p : ℝ) : ℝ := (khintchineLowerConst p / 2) ^ p

/-- Defining formula for `marcinkiewiczZygmundLowerConst`. -/
theorem marcinkiewiczZygmundLowerConst_def (p : ℝ) :
    marcinkiewiczZygmundLowerConst p = (khintchineLowerConst p / 2) ^ p := (rfl)

/-- For `p < 2`, `marcinkiewiczZygmundLowerConst p = (1 / (2 * √3)) ^ p`. -/
@[simp, grind =]
theorem marcinkiewiczZygmundLowerConst_of_lt_two {p : ℝ} (hp : p < 2) :
    marcinkiewiczZygmundLowerConst p = (1 / (2 * √3)) ^ p := by
  rw [marcinkiewiczZygmundLowerConst_def, khintchineLowerConst_of_lt_two hp, div_div,
    mul_comm √3 2]

/-- For `2 ≤ p`, `marcinkiewiczZygmundLowerConst p = (1 / 2) ^ p`. -/
@[simp, grind =]
theorem marcinkiewiczZygmundLowerConst_of_two_le {p : ℝ} (hp : 2 ≤ p) :
    marcinkiewiczZygmundLowerConst p = (1 / 2) ^ p := by
  rw [marcinkiewiczZygmundLowerConst_def, khintchineLowerConst_of_two_le hp]

/-- `marcinkiewiczZygmundLowerConst p` is strictly positive for every `p : ℝ`. -/
theorem marcinkiewiczZygmundLowerConst_pos (p : ℝ) : 0 < marcinkiewiczZygmundLowerConst p :=
  marcinkiewiczZygmundLowerConst_def p ▸
    Real.rpow_pos_of_pos (half_pos (khintchineLowerConst_pos p)) p

/-- Universal upper moment constant `(2 * B_p) ^ p` in the Marcinkiewicz--Zygmund inequality. -/
def marcinkiewiczZygmundUpperConst (p : ℝ) : ℝ := (2 * khintchineUpperConst p) ^ p

/-- Defining formula for `marcinkiewiczZygmundUpperConst`. -/
theorem marcinkiewiczZygmundUpperConst_def (p : ℝ) :
    marcinkiewiczZygmundUpperConst p = (2 * khintchineUpperConst p) ^ p := (rfl)

/-- For `p ≤ 2`, `marcinkiewiczZygmundUpperConst p = 2 ^ p`. -/
@[simp, grind =]
theorem marcinkiewiczZygmundUpperConst_of_le_two {p : ℝ} (hp : p ≤ 2) :
    marcinkiewiczZygmundUpperConst p = 2 ^ p := by
  rw [marcinkiewiczZygmundUpperConst_def, khintchineUpperConst_of_le_two hp, mul_one]

/-- For `2 < p`, `marcinkiewiczZygmundUpperConst p = (2 * √(2 * ⌈p / 2⌉₊ - 1)) ^ p`. -/
@[simp, grind =]
theorem marcinkiewiczZygmundUpperConst_of_two_lt {p : ℝ} (hp : 2 < p) :
    marcinkiewiczZygmundUpperConst p = (2 * √(2 * (⌈p / 2⌉₊ : ℝ) - 1)) ^ p := by
  rw [marcinkiewiczZygmundUpperConst_def, khintchineUpperConst_of_two_lt hp]

/-- `marcinkiewiczZygmundUpperConst p` is strictly positive for every `p : ℝ`. -/
theorem marcinkiewiczZygmundUpperConst_pos (p : ℝ) : 0 < marcinkiewiczZygmundUpperConst p :=
  marcinkiewiczZygmundUpperConst_def p ▸
    Real.rpow_pos_of_pos (mul_pos two_pos (khintchineUpperConst_pos p)) p

/-- Raising `marcinkiewiczZygmundLowerConst p` to `1 / p` (`0 < p`) recovers `A_p / 2`. -/
theorem marcinkiewiczZygmundLowerConst_rpow_one_div {p : ℝ} (hp : 0 < p) :
    marcinkiewiczZygmundLowerConst p ^ (1 / p) = khintchineLowerConst p / 2 := by
  rw [marcinkiewiczZygmundLowerConst_def,
    ← Real.rpow_mul (half_pos (khintchineLowerConst_pos p)).le,
    mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Raising `marcinkiewiczZygmundUpperConst p` to `1 / p` (`0 < p`) recovers `2 * B_p`. -/
theorem marcinkiewiczZygmundUpperConst_rpow_one_div {p : ℝ} (hp : 0 < p) :
    marcinkiewiczZygmundUpperConst p ^ (1 / p) = 2 * khintchineUpperConst p := by
  rw [marcinkiewiczZygmundUpperConst_def,
    ← Real.rpow_mul (mul_pos two_pos (khintchineUpperConst_pos p)).le,
    mul_one_div_cancel hp.ne', Real.rpow_one]

/-- For every `0 ≤ p`, `marcinkiewiczZygmundLowerConst p ≤ marcinkiewiczZygmundUpperConst p`. -/
theorem marcinkiewiczZygmundLowerConst_le_upperConst {p : ℝ} (hp : 0 ≤ p) :
    marcinkiewiczZygmundLowerConst p ≤ marcinkiewiczZygmundUpperConst p := by
  have hA : khintchineLowerConst p ≤ 1 := by
    rw [khintchineLowerConst_def]; split_ifs
    · exact div_le_one_of_le₀ (Real.one_le_sqrt.2 (by norm_num)) (Real.sqrt_nonneg _)
    · exact le_rfl
  have hB : 1 ≤ khintchineUpperConst p := by
    rw [khintchineUpperConst_def]; split_ifs with hle
    · exact le_rfl
    · push Not at hle
      have hm : (1 : ℝ) ≤ ⌈p / 2⌉₊ :=
        Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 (Nat.ceil_eq_zero.not.2 (by linarith)))
      exact Real.one_le_sqrt.2 (by linarith)
  rw [marcinkiewiczZygmundLowerConst_def, marcinkiewiczZygmundUpperConst_def]
  exact Real.rpow_le_rpow (half_pos (khintchineLowerConst_pos p)).le (by linarith) hp

end Constants

/-! ### 2. Analytic helpers, scalar Khintchine `p`-th moments, and integrability -/
section HelpersAndIntegrability

private lemma aestronglyMeasurable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aestronglyMeasurable_const]
  | insert a t ha ih =>
    exact (funext fun _ ↦ sum_insert ha : (fun x ↦ ∑ i ∈ insert a t, f i x) = _) ▸
      (hf a (mem_insert_self a t)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    exact (funext fun _ ↦ sum_insert ha : (fun x ↦ ∑ i ∈ insert a t, f i x) = _) ▸
      (hf a (mem_insert_self a t)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x from
      funext fun _ ↦ sum_insert ha, integral_add (hf a (mem_insert_self a t))
        (integrable_finset_sum' t fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (mem_insert_of_mem hi), sum_insert ha]

private lemma integrable_expect {α β : Type*} [MeasurableSpace α] [Fintype β] {μ : Measure α}
    {f : β → α → ℝ} (hf : ∀ b, Integrable (f b) μ) : Integrable (fun a ↦ 𝔼 b : β, f b a) μ := by
  simp_rw [Fintype.expect_eq_sum_div_card]
  exact (integrable_finset_sum' univ fun b _ ↦ hf b).div_const _

private lemma integral_expect {α β : Type*} [MeasurableSpace α] [Fintype β] {μ : Measure α}
    {f : β → α → ℝ} (hf : ∀ b, Integrable (f b) μ) :
    ∫ a, (𝔼 b : β, f b a) ∂μ = 𝔼 b : β, ∫ a, f b a ∂μ := by
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [integral_div, integral_finset_sum' univ f fun b _ ↦ hf b]

private lemma two_rpow_sub_one_mul_two (p : ℝ) : (2 : ℝ) ^ (p - 1) * 2 = 2 ^ p := by
  rw [show (2 : ℝ) ^ (p - 1) * 2 = 2 ^ (p - 1) * 2 ^ (1 : ℝ) by rw [Real.rpow_one],
    ← Real.rpow_add two_pos, sub_add_cancel]

private lemma add_rpow_le_two_rpow_sub_one_mul {p : ℝ} (hp : 1 ≤ p) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  let f : Bool → ℝ := fun u ↦ if u then a else b
  have hf : ∀ u ∈ (univ : Finset Bool), 0 ≤ f u := by rintro (_ | _) _ <;> assumption
  simpa [f, Fintype.sum_bool] using Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg univ hp hf

private lemma abs_sub_rpow_le {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) :
    |a - b| ^ p ≤ 2 ^ (p - 1) * (|a| ^ p + |b| ^ p) :=
  (Real.rpow_le_rpow (abs_nonneg _) (by simpa [sub_eq_add_neg] using abs_add_le a (-b))
    (by positivity)).trans (add_rpow_le_two_rpow_sub_one_mul hp (abs_nonneg a) (abs_nonneg b))

private lemma sum_sq_rpow_half_eq_norm_toLp_rpow {κ : Type*} [Fintype κ] (a : κ → ℝ) (p : ℝ) :
    (∑ j : κ, |a j| ^ 2) ^ (p / 2) = ‖WithLp.toLp 2 a‖ ^ p := by
  have hsq : ‖WithLp.toLp 2 a‖ ^ (2 : ℝ) = ∑ j : κ, |a j| ^ 2 := by
    rw [Real.rpow_two]
    simpa [Real.norm_eq_abs] using PiLp.norm_sq_eq_of_L2 (fun _ : κ ↦ ℝ) (WithLp.toLp 2 a)
  rw [← hsq, ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ p two_ne_zero]

private lemma sum_sub_sq_rpow_half_le {κ : Type*} [Fintype κ] {p : ℝ} (hp : 1 ≤ p) (x y : κ → ℝ) :
    (∑ j : κ, |x j - y j| ^ 2) ^ (p / 2) ≤
      2 ^ (p - 1) * ((∑ j : κ, |x j| ^ 2) ^ (p / 2) + (∑ j : κ, |y j| ^ 2) ^ (p / 2)) := by
  rw [show (fun j : κ ↦ |x j - y j| ^ 2) = fun j : κ ↦ |(x - y) j| ^ 2 from rfl,
    sum_sq_rpow_half_eq_norm_toLp_rpow (x - y) p, sum_sq_rpow_half_eq_norm_toLp_rpow x p,
    sum_sq_rpow_half_eq_norm_toLp_rpow y p]
  have htri : ‖WithLp.toLp 2 (x - y)‖ ≤ ‖WithLp.toLp 2 x‖ + ‖WithLp.toLp 2 y‖ := by
    simpa using norm_sub_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  exact (Real.rpow_le_rpow (norm_nonneg _) htri (by positivity)).trans
    (add_rpow_le_two_rpow_sub_one_mul hp (norm_nonneg _) (norm_nonneg _))

private lemma khintchine_rpow_bounds {κ : Type*} [Fintype κ] [DecidableEq κ] {p : ℝ}
    (hp : 1 ≤ p) (a : κ → ℝ) :
    khintchineLowerConst p ^ p * (∑ j : κ, |a j| ^ 2) ^ (p / 2) ≤
        (𝔼 ε : κ → ℤˣ, |∑ j : κ, ε j • a j| ^ p) ∧
      (𝔼 ε : κ → ℤˣ, |∑ j : κ, ε j • a j| ^ p) ≤
        khintchineUpperConst p ^ p * (∑ j : κ, |a j| ^ 2) ^ (p / 2) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨hA_pos, hB_pos, hlo, hhi⟩ := khintchine_scalar_bounds hp a
  have hlo_p := Real.rpow_le_rpow (mul_nonneg hA_pos.le (norm_nonneg _)) hlo hp0.le
  have hhi_p := Real.rpow_le_rpow (TauCeti.rademacherMoment_nonneg_khintchine p a) hhi hp0.le
  rw [Real.mul_rpow hA_pos.le (norm_nonneg _), ← sum_sq_rpow_half_eq_norm_toLp_rpow,
    TauCeti.rademacherMoment_rpow_khintchine hp0.ne'] at hlo_p
  rw [Real.mul_rpow hB_pos.le (norm_nonneg _), ← sum_sq_rpow_half_eq_norm_toLp_rpow,
    TauCeti.rademacherMoment_rpow_khintchine hp0.ne'] at hhi_p
  simpa only [Real.norm_eq_abs] using And.intro hlo_p hhi_p

private lemma abs_integral_rpow_le_integral_abs_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hf1 : Integrable f μ) (hfp : Integrable (fun a ↦ |f a| ^ p) μ) :
    |∫ a, f a ∂μ| ^ p ≤ ∫ a, |f a| ^ p ∂μ := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hnorm : |∫ a, f a ∂μ| ≤ ∫ a, |f a| ∂μ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm f
  exact (Real.rpow_le_rpow (abs_nonneg _) hnorm hp0).trans ((convexOn_rpow hp).map_integral_le
    (continuous_id.rpow_const fun _ ↦ Or.inr hp0).continuousOn isClosed_Ici
    (.of_forall fun a ↦ abs_nonneg (f a)) hf1.abs hfp)

private lemma sum_sq_le_sq_sum_abs {ι : Type*} (s : Finset ι) (v : ι → ℝ) :
    ∑ i ∈ s, |v i| ^ 2 ≤ (∑ i ∈ s, |v i|) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [sum_insert hat, sum_insert hat, add_sq]
    linarith [mul_nonneg (mul_nonneg zero_le_two (abs_nonneg (v a)))
      (sum_nonneg fun i (_ : i ∈ t) ↦ abs_nonneg (v i))]

/-- On any measure space, if `1 ≤ p` and `X i ∈ L^p(P)` for every `i ∈ s`, then
`ω ↦ |∑ i ∈ s, X i ω| ^ p` is `P`-integrable. -/
theorem integrable_abs_sum_rpow {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} {X : ι → Ω → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hLp : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal p) P) :
    Integrable (fun ω ↦ |∑ i ∈ s, X i ω| ^ p) P := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
    (memLp_finsetSum s hLp).integrable_norm_rpow (by simp [hp0]) ENNReal.ofReal_ne_top

private lemma integrable_signed_sum_rpow {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    {μ : Measure α} {Z : κ → α → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hZ : ∀ j, MemLp (Z j) (ENNReal.ofReal p) μ) (ε : κ → ℤˣ) :
    Integrable (fun a ↦ |∑ j : κ, ε j • Z j a| ^ p) μ :=
  integrable_abs_sum_rpow (s := univ) hp fun j _ ↦
    (funext fun _ ↦ by simp [Units.smul_def, zsmul_eq_mul] :
      (fun a ↦ ε j • Z j a) = fun a ↦ ((ε j : ℤ) : ℝ) * Z j a) ▸ (hZ j).const_mul _

/-- On any measure space, if `1 ≤ p` and `X i ∈ L^p(P)` for every `i ∈ s`, then the `p`-th power of
the discrete square function `ω ↦ (∑ i ∈ s, |X i ω| ^ 2) ^ (p / 2)` is `P`-integrable. -/
theorem integrable_sum_sq_rpow_half {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} {X : ι → Ω → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hLp : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal p) P) :
    Integrable (fun ω ↦ (∑ i ∈ s, |X i ω| ^ 2) ^ (p / 2)) P := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hdom : Integrable (fun ω ↦ |(∑ i ∈ s, |X i ω|)| ^ p) P :=
    integrable_abs_sum_rpow hp fun i hi ↦ (hLp i hi).abs
  have hmeas_sum : AEStronglyMeasurable (fun ω ↦ ∑ i ∈ s, |X i ω| ^ 2) P :=
    aestronglyMeasurable_finset_sum' s fun i hi ↦
      ((hLp i hi).aestronglyMeasurable.norm.pow 2).congr
        (.of_forall fun _ ↦ by simp [Real.norm_eq_abs])
  have hmeas : AEStronglyMeasurable (fun ω ↦ (∑ i ∈ s, |X i ω| ^ 2) ^ (p / 2)) P :=
    ((continuous_abs.rpow_const fun _ ↦ Or.inr (half_pos hp0).le).comp_aestronglyMeasurable
      hmeas_sum).congr (.of_forall fun ω ↦ by
        dsimp only [Function.comp_apply]; rw [abs_of_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _)])
  refine hdom.mono' hmeas (.of_forall fun ω ↦ ?_)
  have hsum_nn : 0 ≤ ∑ i ∈ s, |X i ω| := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsq_nn : 0 ≤ ∑ i ∈ s, |X i ω| ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hsq_nn _), abs_of_nonneg hsum_nn]
  refine (Real.rpow_le_rpow hsq_nn (sum_sq_le_sq_sum_abs s fun i ↦ X i ω)
    (half_pos hp0).le).trans_eq ?_
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hsum_nn]; congr 1; ring

end HelpersAndIntegrability

/-! ### 3. Subset-sum projection and Marcinkiewicz--Zygmund inequalities (`1 ≤ p < ∞`) -/
section MainInequalities
variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {t s : Finset ι} {X : ι → Ω → ℝ} {p : ℝ}

private lemma integral_abs_rpow_le_of_indepFun_add {U V : Ω → ℝ} (hp : 1 ≤ p)
    (hUV : IndepFun U V P) (hU : MemLp U (ENNReal.ofReal p) P)
    (hV : MemLp V (ENNReal.ofReal p) P) (hV0 : ∫ ω, V ω ∂P = 0) :
    ∫ ω, |U ω| ^ p ∂P ≤ ∫ ω, |U ω + V ω| ^ p ∂P := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  let μU : Measure ℝ := P.map U; let μV : Measure ℝ := P.map V
  have : IsProbabilityMeasure μU := (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr ‹_›
  have : IsProbabilityMeasure μV := (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr ‹_›
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).mp hUV
  have hU_map : MemLp (fun u : ℝ ↦ u) (ENNReal.ofReal p) μU := by
    change MemLp id (ENNReal.ofReal p) μU
    rw [memLp_iff, eLpNorm_map_measure aestronglyMeasurable_id hU.aemeasurable]
    exact hU.eLpNorm_lt_top
  have hV_map : MemLp (fun v : ℝ ↦ v) (ENNReal.ofReal p) μV := by
    change MemLp id (ENNReal.ofReal p) μV
    rw [memLp_iff, eLpNorm_map_measure aestronglyMeasurable_id hV.aemeasurable]
    exact hV.eLpNorm_lt_top
  have hV_mean : ∫ v, v ∂μV = 0 := by
    simpa using (integral_map hV.aemeasurable aestronglyMeasurable_id).trans hV0
  have hcont_add : Continuous (fun z : ℝ × ℝ ↦ |z.1 + z.2| ^ p) :=
    (continuous_fst.add continuous_snd).abs.rpow_const fun _ ↦ Or.inr hp0.le
  have hint_UV : Integrable (fun ω ↦ |(U + V) ω| ^ p) P := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
      (hU.add hV).integrable_norm_rpow (by simp [hp0]) ENNReal.ofReal_ne_top
  have hint_prod : Integrable (fun z : ℝ × ℝ ↦ |z.1 + z.2| ^ p) (μU.prod μV) := by
    rw [← hprod, integrable_map_measure hcont_add.aestronglyMeasurable
      (hU.aemeasurable.prodMk hV.aemeasurable)]
    exact hint_UV.congr (.of_forall fun _ ↦ rfl)
  have hint_U_map : Integrable (fun u : ℝ ↦ |u| ^ p) μU := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
      hU_map.integrable_norm_rpow (by simp [hp0]) ENNReal.ofReal_ne_top
  rw [← integral_map hU.aemeasurable
      (continuous_abs.rpow_const fun _ ↦ Or.inr hp0.le).aestronglyMeasurable,
    ← integral_map (hU.aemeasurable.prodMk hV.aemeasurable) hcont_add.aestronglyMeasurable,
    hprod, integral_prod _ hint_prod]
  refine integral_mono hint_U_map hint_prod.integral_prod_left fun u ↦ ?_
  have huv_Lp : MemLp (fun v : ℝ ↦ u + v) (ENNReal.ofReal p) μV := (memLp_const u).add hV_map
  have huv_intp : Integrable (fun v : ℝ ↦ |u + v| ^ p) μV := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
      huv_Lp.integrable_norm_rpow (by simp [hp0]) ENNReal.ofReal_ne_top
  have huv_mean : ∫ v, (u + v) ∂μV = u := by
    rw [integral_add (integrable_const u) (hV_map.integrable h1le), integral_const, probReal_univ,
      one_smul, hV_mean, add_zero]
  simpa only [huv_mean] using
    abs_integral_rpow_le_integral_abs_rpow hp (huv_Lp.integrable h1le) huv_intp

/-- **Subset-sum conditional Jensen inequality.** For mutually independent real-valued random
variables `(X i)` with `∫ X i ∂P = 0` and `X i ∈ L^p(P)` on `s` (`1 ≤ p`), every subset `t ⊆ s`
satisfies `∫ ω, |∑ i ∈ t, X i ω| ^ p ∂P ≤ ∫ ω, |∑ i ∈ s, X i ω| ^ p ∂P`. -/
theorem integral_abs_sum_subset_rpow_le (hp : 1 ≤ p) (hts : t ⊆ s) (hindep : iIndepFun X P)
    (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) (hLp : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal p) P) :
    ∫ ω, |∑ i ∈ t, X i ω| ^ p ∂P ≤ ∫ ω, |∑ i ∈ s, X i ω| ^ p ∂P := by
  classical
  have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  let r : Finset ι := s \ t; let U : Ω → ℝ := fun ω ↦ ∑ i ∈ t, X i ω
  let V : Ω → ℝ := fun ω ↦ ∑ i ∈ r, X i ω; let Y : s → Ω → ℝ := fun j ↦ X j.1
  have hsum_eq : ∀ ω, ∑ i ∈ s, X i ω = U ω + V ω := fun ω ↦ by
    rw [← union_sdiff_of_subset hts, sum_union disjoint_sdiff]
  have hdisj : Disjoint (univ.filter fun j : s ↦ j.1 ∈ t) (univ.filter fun j : s ↦ j.1 ∈ r) :=
    disjoint_left.2 fun j hj1 hj2 ↦ (mem_sdiff.1 (mem_filter.1 hj2).2).2 (mem_filter.1 hj1).2
  have htuple := (hindep.precomp Subtype.val_injective).indepFun_finset₀ _ _ hdisj
    fun j : s ↦ (hLp j.1 j.2).aemeasurable
  have hsum_sub (q : Finset ι) (hq : q ⊆ s) :
      ((fun u : univ.filter (fun j : s ↦ j.1 ∈ q) → ℝ ↦ ∑ k, u k) ∘
        fun ω (k : univ.filter (fun j : s ↦ j.1 ∈ q)) ↦ Y k.1 ω) = fun ω ↦ ∑ i ∈ q, X i ω := by
    ext ω; dsimp only [Function.comp_apply, Y]
    rw [sum_coe_sort (univ.filter fun j : s ↦ j.1 ∈ q) (fun j : s ↦ X j.1 ω)]
    exact sum_bij (fun j _ ↦ j.1) (fun j hj ↦ (mem_filter.1 hj).2) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun i hi ↦ ⟨⟨i, hq hi⟩, mem_filter.2 ⟨mem_univ _, hi⟩, rfl⟩) fun _ _ ↦ rfl
  have hUV : IndepFun U V P := by
    have hUV' := htuple.comp (univ.measurable_sum fun k _ ↦ measurable_pi_apply k)
      (univ.measurable_sum fun k _ ↦ measurable_pi_apply k)
    rwa [hsum_sub t hts, hsum_sub r sdiff_subset] at hUV'
  have hV_mean : ∫ ω, V ω ∂P = 0 :=
    (integral_finset_sum' r X fun i hi ↦ (hLp i (sdiff_subset hi)).integrable h1le).trans
      (sum_eq_zero fun i hi ↦ hmean i (sdiff_subset hi))
  simpa only [hsum_eq] using integral_abs_rpow_le_of_indepFun_add hp hUV
    (memLp_finsetSum t fun i hi ↦ hLp i (hts hi))
    (memLp_finsetSum r fun i hi ↦ hLp i (sdiff_subset hi)) hV_mean

private lemma integral_diff_rpow_eq_signed {κ : Type*} [Fintype κ]
    (μ : κ → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] {p : ℝ} (hp : 1 ≤ p) (ε : κ → ℤˣ) :
    ∫ z, |∑ j : κ, (z.1 j - z.2 j)| ^ p ∂((Measure.pi μ).prod (Measure.pi μ)) =
      ∫ z, |∑ j : κ, ε j • (z.1 j - z.2 j)| ^ p ∂((Measure.pi μ).prod (Measure.pi μ)) := by
  classical
  let ν : Measure (κ → ℝ) := Measure.pi μ
  let Q : Measure (κ → ℝ × ℝ) := Measure.pi fun j : κ ↦ (μ j).prod (μ j)
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ κ
  have he : MeasurePreserving e Q (ν.prod ν) := measurePreserving_arrowProdEquivProdArrow ℝ ℝ κ μ μ
  let swapPi : (κ → ℝ × ℝ) → (κ → ℝ × ℝ) := fun w j ↦ if ε j = 1 then w j else (w j).swap
  have hmp_pi : MeasurePreserving swapPi Q Q :=
    measurePreserving_pi (fun j : κ ↦ (μ j).prod (μ j)) (fun j : κ ↦ (μ j).prod (μ j))
      (f := fun j (x : ℝ × ℝ) ↦ if ε j = 1 then x else x.swap) fun j ↦ by
      by_cases h : ε j = 1 <;> simp only [h, ↓reduceIte]
      · exact MeasurePreserving.id _
      · exact Measure.measurePreserving_swap
  let f1 : (κ → ℝ) × (κ → ℝ) → ℝ := fun z ↦ |∑ j : κ, (z.1 j - z.2 j)| ^ p
  let f2 : (κ → ℝ) × (κ → ℝ) → ℝ := fun z ↦ |∑ j : κ, ε j • (z.1 j - z.2 j)| ^ p
  have hmeas1 : Measurable f1 :=
    ((by fun_prop : Continuous fun z : (κ → ℝ) × (κ → ℝ) ↦
      ∑ j : κ, (z.1 j - z.2 j)).abs.rpow_const fun _ ↦ Or.inr (zero_le_one.trans hp)).measurable
  have hswap_int : ∫ w, f1 (e w) ∂Q = ∫ w, f1 (e (swapPi w)) ∂Q := by
    conv_lhs => rw [← hmp_pi.map_eq]
    exact integral_map hmp_pi.measurable.aemeasurable
      (hmeas1.comp e.measurable).aestronglyMeasurable
  calc ∫ z, f1 z ∂(ν.prod ν)
      = ∫ w, f1 (e (swapPi w)) ∂Q := (he.integral_comp' f1).symm.trans hswap_int
    _ = ∫ w, f2 (e w) ∂Q := integral_congr_ae (.of_forall fun w ↦ by
        dsimp only [f1, f2]; congr 2; refine sum_congr rfl fun j _ ↦ ?_
        rcases Int.units_eq_one_or (ε j) with hε | hε <;>
          simp [swapPi, e, MeasurableEquiv.arrowProdEquivProdArrow, hε, Units.smul_def])
    _ = ∫ z, f2 z ∂(ν.prod ν) := he.integral_comp' f2

/-- **Upper Marcinkiewicz--Zygmund inequality.** For every `1 ≤ p` and every mutually independent
family `X` on `(Ω, P)` with `∫ X i ∂P = 0` and `X i ∈ L^p(P)` on `s`,
`∫ ω, |∑ i ∈ s, X i ω| ^ p ∂P ≤
  marcinkiewiczZygmundUpperConst p * ∫ ω, (∑ i ∈ s, |X i ω| ^ 2) ^ (p / 2) ∂P`. -/
theorem integral_abs_sum_rpow_le_marcinkiewiczZygmund (hp : 1 ≤ p) (hindep : iIndepFun X P)
    (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) (hLp : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal p) P) :
    ∫ ω, |∑ i ∈ s, X i ω| ^ p ∂P ≤
      marcinkiewiczZygmundUpperConst p * ∫ ω, (∑ i ∈ s, |X i ω| ^ 2) ^ (p / 2) ∂P := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  let Y : s → Ω → ℝ := fun j ↦ X j.1; let μ : s → Measure ℝ := fun j ↦ P.map (Y j)
  let ν : Measure (s → ℝ) := Measure.pi μ
  have hY_ae : ∀ j : s, AEMeasurable (Y j) P := fun j ↦ (hLp j.1 j.2).aemeasurable
  have : ∀ j : s, IsProbabilityMeasure (μ j) :=
    fun j ↦ (Measure.isProbabilityMeasure_map_iff (hY_ae j)).mpr ‹_›
  have hΦ_ae : AEMeasurable (fun ω (j : s) ↦ Y j ω) P := AEMeasurable.of_eval hY_ae
  have hpi_eq : P.map (fun ω (j : s) ↦ Y j ω) = ν :=
    (hindep.precomp Subtype.val_injective).map_fun_eq_pi_map hY_ae
  have hν_mean : ∀ j : s, ∫ x, x j ∂ν = 0 := fun j ↦ by
    have hmp := measurePreserving_eval μ j; change ∫ x, id (Function.eval j x) ∂ν = 0
    rw [← integral_map hmp.aemeasurable aestronglyMeasurable_id, hmp.map_eq,
      integral_map (hY_ae j) aestronglyMeasurable_id]
    exact hmean j.1 j.2
  have hν_Lp : ∀ j : s, MemLp (fun x : s → ℝ ↦ x j) (ENNReal.ofReal p) ν := fun j ↦ by
    have hmp := measurePreserving_eval μ j
    rw [memLp_iff]; change eLpNorm (id ∘ Function.eval j) (ENNReal.ofReal p) ν < ⊤
    rw [← eLpNorm_map_measure aestronglyMeasurable_id hmp.aemeasurable, hmp.map_eq,
      eLpNorm_map_measure aestronglyMeasurable_id (hY_ae j)]
    exact (hLp j.1 j.2).eLpNorm_lt_top
  have hcont_sum : Continuous (fun x : s → ℝ ↦ |∑ j : s, x j| ^ p) :=
    (by fun_prop : Continuous fun x : s → ℝ ↦ ∑ j : s, x j).abs.rpow_const fun _ ↦ Or.inr hp0.le
  have hcont_sq : Continuous (fun x : s → ℝ ↦ (∑ j : s, |x j| ^ 2) ^ (p / 2)) :=
    (by fun_prop : Continuous fun x : s → ℝ ↦ ∑ j : s, |x j| ^ 2).rpow_const
      fun _ ↦ Or.inr (half_pos hp0).le
  have hlhs_eq : ∫ ω, |∑ i ∈ s, X i ω| ^ p ∂P = ∫ x, |∑ j : s, x j| ^ p ∂ν := by
    rw [← hpi_eq, integral_map hΦ_ae hcont_sum.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun ω ↦ by
      dsimp only [Y]; rw [← sum_attach s fun i ↦ X i ω, univ_eq_attach])
  have hrhs_eq : ∫ ω, (∑ i ∈ s, |X i ω| ^ 2) ^ (p / 2) ∂P =
      ∫ x, (∑ j : s, |x j| ^ 2) ^ (p / 2) ∂ν := by
    rw [← hpi_eq, integral_map hΦ_ae hcont_sq.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun ω ↦ by
      dsimp only [Y]; rw [← sum_attach s fun i ↦ |X i ω| ^ 2, univ_eq_attach])
  rw [hlhs_eq, hrhs_eq]
  have hfst_mp : MeasurePreserving Prod.fst (ν.prod ν) ν := measurePreserving_fst
  have hsnd_mp : MeasurePreserving Prod.snd (ν.prod ν) ν := measurePreserving_snd
  have hfst_Lp : ∀ j : s, MemLp (fun z : (s → ℝ) × (s → ℝ) ↦ z.1 j) (ENNReal.ofReal p)
      (ν.prod ν) := fun j ↦ (hν_Lp j).comp_measurePreserving hfst_mp
  have hsnd_Lp : ∀ j : s, MemLp (fun z : (s → ℝ) × (s → ℝ) ↦ z.2 j) (ENNReal.ofReal p)
      (ν.prod ν) := fun j ↦ (hν_Lp j).comp_measurePreserving hsnd_mp
  have hdiff_Lp : ∀ j : s, MemLp (fun z : (s → ℝ) × (s → ℝ) ↦ z.1 j - z.2 j) (ENNReal.ofReal p)
      (ν.prod ν) := fun j ↦ (hfst_Lp j).sub (hsnd_Lp j)
  have hint_sum_ν := integrable_abs_sum_rpow (s := univ) hp fun j _ ↦ hν_Lp j
  have hint_diff := integrable_abs_sum_rpow (s := univ) hp fun j _ ↦ hdiff_Lp j
  have hstep1 : ∫ x, |∑ j : s, x j| ^ p ∂ν ≤
      ∫ z, |∑ j : s, (z.1 j - z.2 j)| ^ p ∂(ν.prod ν) := by
    rw [integral_prod _ hint_diff]
    refine integral_mono hint_sum_ν hint_diff.integral_prod_left fun x ↦ ?_
    have hx_Lp : ∀ j ∈ (univ : Finset s),
        MemLp (fun y : s → ℝ ↦ x j - y j) (ENNReal.ofReal p) ν :=
      fun j _ ↦ (memLp_const (x j)).sub (hν_Lp j)
    have hmean_xy : ∫ y, (∑ j : s, (x j - y j)) ∂ν = ∑ j : s, x j := by
      rw [integral_finset_sum' univ (fun (j : s) (y : s → ℝ) ↦ x j - y j)
        fun j _ ↦ (hx_Lp j (mem_univ j)).integrable h1le]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [integral_sub (integrable_const (x j)) ((hν_Lp j).integrable h1le), integral_const,
        probReal_univ, one_smul, hν_mean j, sub_zero]
    simpa only [hmean_xy] using abs_integral_rpow_le_integral_abs_rpow hp
      ((memLp_finsetSum univ hx_Lp).integrable h1le) (integrable_abs_sum_rpow hp hx_Lp)
  have hint_signed := integrable_signed_sum_rpow hp hdiff_Lp
  have hint_sq_diff := integrable_sum_sq_rpow_half (s := univ) hp fun j _ ↦ hdiff_Lp j
  have hstep2 : ∫ z, |∑ j : s, (z.1 j - z.2 j)| ^ p ∂(ν.prod ν) ≤
      khintchineUpperConst p ^ p *
        ∫ z, (∑ j : s, |z.1 j - z.2 j| ^ 2) ^ (p / 2) ∂(ν.prod ν) := by
    have hexp : ∫ z, |∑ j : s, (z.1 j - z.2 j)| ^ p ∂(ν.prod ν) =
        ∫ z, (𝔼 ε : s → ℤˣ, |∑ j : s, ε j • (z.1 j - z.2 j)| ^ p) ∂(ν.prod ν) := by
      rw [← expect_const (univ_nonempty (α := s → ℤˣ))
        (∫ z, |∑ j : s, (z.1 j - z.2 j)| ^ p ∂(ν.prod ν)),
        expect_congr rfl fun ε _ ↦ integral_diff_rpow_eq_signed μ hp ε,
        ← integral_expect hint_signed]
    rw [hexp, ← integral_const_mul]
    exact integral_mono (integrable_expect hint_signed) (hint_sq_diff.const_mul _) fun z ↦
      (khintchine_rpow_bounds hp fun j : s ↦ z.1 j - z.2 j).2
  have hint_sq_fst := integrable_sum_sq_rpow_half (s := univ) hp fun j _ ↦ hfst_Lp j
  have hint_sq_snd := integrable_sum_sq_rpow_half (s := univ) hp fun j _ ↦ hsnd_Lp j
  have hfst_int : ∫ z : (s → ℝ) × (s → ℝ), (∑ j : s, |z.1 j| ^ 2) ^ (p / 2) ∂(ν.prod ν) =
      ∫ x, (∑ j : s, |x j| ^ 2) ^ (p / 2) ∂ν := by
    conv_rhs => rw [← hfst_mp.map_eq]
    exact (integral_map measurable_fst.aemeasurable hcont_sq.aestronglyMeasurable).symm
  have hsnd_int : ∫ z : (s → ℝ) × (s → ℝ), (∑ j : s, |z.2 j| ^ 2) ^ (p / 2) ∂(ν.prod ν) =
      ∫ x, (∑ j : s, |x j| ^ 2) ^ (p / 2) ∂ν := by
    conv_rhs => rw [← hsnd_mp.map_eq]
    exact (integral_map measurable_snd.aemeasurable hcont_sq.aestronglyMeasurable).symm
  have hstep3 : ∫ z, (∑ j : s, |z.1 j - z.2 j| ^ 2) ^ (p / 2) ∂(ν.prod ν) ≤
      2 ^ p * ∫ x, (∑ j : s, |x j| ^ 2) ^ (p / 2) ∂ν := by
    rw [show 2 ^ p * ∫ x, (∑ j : s, |x j| ^ 2) ^ (p / 2) ∂ν =
      ∫ z, 2 ^ (p - 1) * ((∑ j : s, |z.1 j| ^ 2) ^ (p / 2) +
        (∑ j : s, |z.2 j| ^ 2) ^ (p / 2)) ∂(ν.prod ν) by
      rw [integral_const_mul, integral_add hint_sq_fst hint_sq_snd, hfst_int, hsnd_int,
        ← two_mul, ← mul_assoc, two_rpow_sub_one_mul_two]]
    exact integral_mono hint_sq_diff ((hint_sq_fst.add hint_sq_snd).const_mul _) fun z ↦
      sum_sub_sq_rpow_half_le hp z.1 z.2
  have hB_nn := (khintchineUpperConst_pos p).le
  refine ((hstep1.trans hstep2).trans
    (mul_le_mul_of_nonneg_left hstep3 (Real.rpow_nonneg hB_nn p))).trans_eq ?_
  rw [marcinkiewiczZygmundUpperConst_def, Real.mul_rpow zero_le_two hB_nn]; ring

/-- **Lower Marcinkiewicz--Zygmund inequality.** For every `1 ≤ p` and every mutually independent
family `X` on `(Ω, P)` with `∫ X i ∂P = 0` and `X i ∈ L^p(P)` on `s`,
`marcinkiewiczZygmundLowerConst p * ∫ ω, (∑ i ∈ s, |X i ω| ^ 2) ^ (p / 2) ∂P ≤
  ∫ ω, |∑ i ∈ s, X i ω| ^ p ∂P`. -/
theorem marcinkiewiczZygmundLowerConst_mul_integral_sum_sq_rpow_le (hp : 1 ≤ p)
    (hindep : iIndepFun X P) (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (hLp : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal p) P) :
    marcinkiewiczZygmundLowerConst p * ∫ ω, (∑ i ∈ s, |X i ω| ^ 2) ^ (p / 2) ∂P ≤
      ∫ ω, |∑ i ∈ s, X i ω| ^ p ∂P := by
  classical
  have hint_sq := integrable_sum_sq_rpow_half hp hLp
  have hint_signed := integrable_signed_sum_rpow hp fun j : s ↦ hLp j.1 j.2
  have hkhin_int : khintchineLowerConst p ^ p *
      ∫ ω, (∑ i ∈ s, |X i ω| ^ 2) ^ (p / 2) ∂P ≤
        𝔼 ε : s → ℤˣ, ∫ ω, |∑ j : s, ε j • X j.1 ω| ^ p ∂P := by
    rw [← integral_const_mul, ← integral_expect hint_signed]
    refine integral_mono (hint_sq.const_mul _) (integrable_expect hint_signed) fun ω ↦ ?_
    have hpt := (khintchine_rpow_bounds hp fun j : s ↦ X j.1 ω).1
    rwa [univ_eq_attach, sum_attach s fun i ↦ |X i ω| ^ 2] at hpt
  have hsign_bound : ∀ ε : s → ℤˣ,
      ∫ ω, |∑ j : s, ε j • X j.1 ω| ^ p ∂P ≤ 2 ^ p * ∫ ω, |∑ i ∈ s, X i ω| ^ p ∂P := fun ε ↦ by
    let tSign (u : ℤˣ) : Finset ι := s.filter fun i ↦ ∃ hi : i ∈ s, ε ⟨i, hi⟩ = u
    let pSign (u : ℤˣ) : Finset s := univ.filter fun j : s ↦ ε j = u
    have hsub (u : ℤˣ) : tSign u ⊆ s := filter_subset _ s
    have hsum_sign (u : ℤˣ) (ω : Ω) : ∑ i ∈ tSign u, X i ω = ∑ j ∈ pSign u, X j.1 ω :=
      (sum_bij (fun j _ ↦ j.1) (fun j hj ↦ mem_filter.2 ⟨j.2, j.2, (mem_filter.1 hj).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ by
          obtain ⟨his, _, hε⟩ := mem_filter.1 hi
          exact ⟨⟨i, his⟩, mem_filter.2 ⟨mem_univ _, hε⟩, rfl⟩) fun _ _ ↦ rfl).symm
    have hsplit : ∀ ω, ∑ j : s, ε j • X j.1 ω =
        (∑ i ∈ tSign 1, X i ω) - (∑ i ∈ tSign (-1), X i ω) := fun ω ↦ by
      have hdisj : Disjoint (pSign 1) (pSign (-1)) :=
        disjoint_filter.2 fun j _ h1 h2 ↦ by rw [h1] at h2; exact absurd h2 (by decide)
      have hunion : pSign 1 ∪ pSign (-1) = (univ : Finset s) := by
        ext j; simp [pSign, Int.units_eq_one_or (ε j)]
      rw [hsum_sign 1 ω, hsum_sign (-1) ω, sub_eq_add_neg, ← sum_neg_distrib]
      calc ∑ j : s, ε j • X j.1 ω
          = ∑ j ∈ pSign 1 ∪ pSign (-1), (if ε j = 1 then X j.1 ω else -X j.1 ω) := by
            rw [hunion]
            exact sum_congr rfl fun j _ ↦ by
              rcases Int.units_eq_one_or (ε j) with hε | hε <;> simp [hε]
        _ = (∑ j ∈ pSign 1, X j.1 ω) + ∑ j ∈ pSign (-1), -X j.1 ω := by
            rw [sum_union hdisj]
            exact congrArg₂ (· + ·) (sum_congr rfl fun j hj ↦ ite_eq_left (mem_filter.1 hj).2)
              (sum_congr rfl fun j hj ↦ ite_eq_right (by rw [(mem_filter.1 hj).2]; decide))
    have hint_pos := integrable_abs_sum_rpow hp fun i hi ↦ hLp i (hsub 1 hi)
    have hint_neg := integrable_abs_sum_rpow hp fun i hi ↦ hLp i (hsub (-1) hi)
    calc ∫ ω, |∑ j : s, ε j • X j.1 ω| ^ p ∂P
        ≤ 2 ^ (p - 1) * ((∫ ω, |∑ i ∈ tSign 1, X i ω| ^ p ∂P) +
            ∫ ω, |∑ i ∈ tSign (-1), X i ω| ^ p ∂P) := by
          rw [← integral_add hint_pos hint_neg, ← integral_const_mul]
          exact integral_mono (hint_signed ε) ((hint_pos.add hint_neg).const_mul _) fun ω ↦ by
            rw [hsplit ω]; exact abs_sub_rpow_le hp _ _
      _ ≤ 2 ^ (p - 1) * (2 * ∫ ω, |∑ i ∈ s, X i ω| ^ p ∂P) := by
          gcongr
          linarith [integral_abs_sum_subset_rpow_le hp (hsub 1) hindep hmean hLp,
            integral_abs_sum_subset_rpow_le hp (hsub (-1)) hindep hmean hLp]
      _ = 2 ^ p * ∫ ω, |∑ i ∈ s, X i ω| ^ p ∂P := by rw [← mul_assoc, two_rpow_sub_one_mul_two]
  have hcomb := hkhin_int.trans
    ((expect_le_expect fun ε _ ↦ hsign_bound ε).trans_eq (expect_const univ_nonempty _))
  have h2p_pos : (0 : ℝ) < 2 ^ p := Real.rpow_pos_of_pos two_pos p
  have hA_nn : 0 ≤ khintchineLowerConst p := (khintchineLowerConst_pos p).le
  rwa [marcinkiewiczZygmundLowerConst_def, Real.div_rpow hA_nn zero_le_two, div_mul_eq_mul_div,
    div_le_iff₀ h2p_pos, mul_comm _ (2 ^ p)]

/-- **Two-sided Marcinkiewicz--Zygmund `p`-th moment inequality (`1 ≤ p < ∞`)** for mutually
independent centered real-valued random variables `(X i)_{i ∈ s}` in `L^p(P)`. -/
theorem marcinkiewicz_zygmund_moment_bounds (hp : 1 ≤ p) (hindep : iIndepFun X P)
    (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) (hLp : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal p) P) :
    0 < marcinkiewiczZygmundLowerConst p ∧ 0 < marcinkiewiczZygmundUpperConst p ∧
      marcinkiewiczZygmundLowerConst p * ∫ ω, (∑ i ∈ s, |X i ω| ^ 2) ^ (p / 2) ∂P ≤
        ∫ ω, |∑ i ∈ s, X i ω| ^ p ∂P ∧
      ∫ ω, |∑ i ∈ s, X i ω| ^ p ∂P ≤
        marcinkiewiczZygmundUpperConst p * ∫ ω, (∑ i ∈ s, |X i ω| ^ 2) ^ (p / 2) ∂P :=
  ⟨marcinkiewiczZygmundLowerConst_pos p, marcinkiewiczZygmundUpperConst_pos p,
    marcinkiewiczZygmundLowerConst_mul_integral_sum_sq_rpow_le hp hindep hmean hLp,
    integral_abs_sum_rpow_le_marcinkiewiczZygmund hp hindep hmean hLp⟩

/-- **`L^p`-norm (`1 / p`-th power) upper Marcinkiewicz--Zygmund bound (`1 ≤ p < ∞`)** for mutually
independent centered real-valued random variables `(X i)_{i ∈ s}` in `L^p(P)`. -/
theorem rpow_integral_abs_sum_rpow_le_marcinkiewiczZygmund (hp : 1 ≤ p) (hindep : iIndepFun X P)
    (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) (hLp : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal p) P) :
    (∫ ω, |∑ i ∈ s, X i ω| ^ p ∂P) ^ (1 / p) ≤
      (2 * khintchineUpperConst p) *
        (∫ ω, (∑ i ∈ s, |X i ω| ^ 2) ^ (p / 2) ∂P) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hsq_nn : 0 ≤ ∫ ω, (∑ i ∈ s, |X i ω| ^ 2) ^ (p / 2) ∂P :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) _
  have hsum_nn : 0 ≤ ∫ ω, |∑ i ∈ s, X i ω| ^ p ∂P :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  refine (Real.rpow_le_rpow hsum_nn
    (integral_abs_sum_rpow_le_marcinkiewiczZygmund hp hindep hmean hLp)
    (one_div_nonneg.2 hp0.le)).trans_eq ?_
  rw [Real.mul_rpow (marcinkiewiczZygmundUpperConst_pos p).le hsq_nn,
    marcinkiewiczZygmundUpperConst_rpow_one_div hp0]

/-- **`L^p`-norm (`1 / p`-th power) lower Marcinkiewicz--Zygmund bound (`1 ≤ p < ∞`)** for mutually
independent centered real-valued random variables `(X i)_{i ∈ s}` in `L^p(P)`. -/
theorem marcinkiewiczZygmund_mul_rpow_integral_sum_sq_rpow_le (hp : 1 ≤ p) (hindep : iIndepFun X P)
    (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) (hLp : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal p) P) :
    (khintchineLowerConst p / 2) *
        (∫ ω, (∑ i ∈ s, |X i ω| ^ 2) ^ (p / 2) ∂P) ^ (1 / p) ≤
      (∫ ω, |∑ i ∈ s, X i ω| ^ p ∂P) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hsq_nn : 0 ≤ ∫ ω, (∑ i ∈ s, |X i ω| ^ 2) ^ (p / 2) ∂P :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) _
  rw [← marcinkiewiczZygmundLowerConst_rpow_one_div hp0,
    ← Real.mul_rpow (marcinkiewiczZygmundLowerConst_pos p).le hsq_nn]
  exact Real.rpow_le_rpow (mul_nonneg (marcinkiewiczZygmundLowerConst_pos p).le hsq_nn)
    (marcinkiewiczZygmundLowerConst_mul_integral_sum_sq_rpow_le hp hindep hmean hLp)
    (one_div_nonneg.2 hp0.le)

/-- **Two-sided `L^p`-norm (`1 / p`-th power) Marcinkiewicz--Zygmund inequality (`1 ≤ p < ∞`)** for
mutually independent centered real-valued random variables `(X i)_{i ∈ s}` in `L^p(P)`. -/
theorem marcinkiewicz_zygmund_rpow_bounds (hp : 1 ≤ p) (hindep : iIndepFun X P)
    (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) (hLp : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal p) P) :
    (khintchineLowerConst p / 2) *
        (∫ ω, (∑ i ∈ s, |X i ω| ^ 2) ^ (p / 2) ∂P) ^ (1 / p) ≤
        (∫ ω, |∑ i ∈ s, X i ω| ^ p ∂P) ^ (1 / p) ∧
      (∫ ω, |∑ i ∈ s, X i ω| ^ p ∂P) ^ (1 / p) ≤
        (2 * khintchineUpperConst p) *
          (∫ ω, (∑ i ∈ s, |X i ω| ^ 2) ^ (p / 2) ∂P) ^ (1 / p) :=
  ⟨marcinkiewiczZygmund_mul_rpow_integral_sum_sq_rpow_le hp hindep hmean hLp,
    rpow_integral_abs_sum_rpow_le_marcinkiewiczZygmund hp hindep hmean hLp⟩

private lemma memLp_of_ae_abs_le_finset (q : ℝ≥0∞) (hmeas : ∀ i ∈ s, AEStronglyMeasurable (X i) P)
    (hbdd : ∀ i ∈ s, ∃ M : ℝ, ∀ᵐ ω ∂P, |X i ω| ≤ M) : ∀ i ∈ s, MemLp (X i) q P := fun i hi ↦ by
  obtain ⟨M, hM⟩ := hbdd i hi
  exact MemLp.of_bound (hmeas i hi) M (by simpa only [Real.norm_eq_abs] using hM)

/-- **Bounded random variable specialization (`p`-th moments)** for mutually independent centered
a.e. strongly measurable and a.e. bounded real-valued random variables on `(Ω, P)` (`1 ≤ p`). -/
theorem marcinkiewicz_zygmund_moment_bounds_of_ae_abs_le (hp : 1 ≤ p) (hindep : iIndepFun X P)
    (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) (hmeas : ∀ i ∈ s, AEStronglyMeasurable (X i) P)
    (hbdd : ∀ i ∈ s, ∃ M : ℝ, ∀ᵐ ω ∂P, |X i ω| ≤ M) :
    marcinkiewiczZygmundLowerConst p * ∫ ω, (∑ i ∈ s, |X i ω| ^ 2) ^ (p / 2) ∂P ≤
        ∫ ω, |∑ i ∈ s, X i ω| ^ p ∂P ∧
      ∫ ω, |∑ i ∈ s, X i ω| ^ p ∂P ≤
        marcinkiewiczZygmundUpperConst p * ∫ ω, (∑ i ∈ s, |X i ω| ^ 2) ^ (p / 2) ∂P := by
  have hLp := memLp_of_ae_abs_le_finset (ENNReal.ofReal p) hmeas hbdd
  exact ⟨marcinkiewiczZygmundLowerConst_mul_integral_sum_sq_rpow_le hp hindep hmean hLp,
    integral_abs_sum_rpow_le_marcinkiewiczZygmund hp hindep hmean hLp⟩

/-- **Bounded random variable specialization (`L^p` norms)** for mutually independent centered
a.e. strongly measurable and a.e. bounded real-valued random variables on `(Ω, P)` (`1 ≤ p`). -/
theorem marcinkiewicz_zygmund_rpow_bounds_of_ae_abs_le (hp : 1 ≤ p) (hindep : iIndepFun X P)
    (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) (hmeas : ∀ i ∈ s, AEStronglyMeasurable (X i) P)
    (hbdd : ∀ i ∈ s, ∃ M : ℝ, ∀ᵐ ω ∂P, |X i ω| ≤ M) :
    (khintchineLowerConst p / 2) *
        (∫ ω, (∑ i ∈ s, |X i ω| ^ 2) ^ (p / 2) ∂P) ^ (1 / p) ≤
        (∫ ω, |∑ i ∈ s, X i ω| ^ p ∂P) ^ (1 / p) ∧
      (∫ ω, |∑ i ∈ s, X i ω| ^ p ∂P) ^ (1 / p) ≤
        (2 * khintchineUpperConst p) *
          (∫ ω, (∑ i ∈ s, |X i ω| ^ 2) ^ (p / 2) ∂P) ^ (1 / p) :=
  marcinkiewicz_zygmund_rpow_bounds hp hindep hmean
    (memLp_of_ae_abs_le_finset (ENNReal.ofReal p) hmeas hbdd)

end MainInequalities

/-! ### 4. Exact `p = 2` Pythagorean specialization -/
section Pythagorean
variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {s : Finset ι} {X : ι → Ω → ℝ}

/-- **Exact `p = 2` Pythagorean variance identity** for mutually independent centered `L^2(P)`
random variables `(X i)_{i ∈ s}`. -/
theorem iIndepFun.integral_sum_sq_eq_sum_integral_sq (hindep : iIndepFun X P)
    (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) (hL2 : ∀ i ∈ s, MemLp (X i) 2 P) :
    ∫ ω, (∑ i ∈ s, X i ω) ^ 2 ∂P = ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂P := by
  have hsum_L2 : MemLp (∑ i ∈ s, X i) 2 P := memLp_finsetSum' s hL2
  have hsum_mean : ∫ ω, (∑ i ∈ s, X i) ω ∂P = 0 := by
    simp only [Finset.sum_apply]
    exact (integral_finset_sum' s X fun i hi ↦ (hL2 i hi).integrable one_le_two).trans
      (sum_eq_zero hmean)
  have hvar_sum : variance (∑ i ∈ s, X i) P = ∫ ω, (∑ i ∈ s, X i ω) ^ 2 ∂P := by
    rw [variance_eq_integral hsum_L2.aemeasurable, hsum_mean]
    simp only [Finset.sum_apply, sub_zero]
  rw [← hvar_sum, IndepFun.variance_sum hL2 fun i _ j _ hij ↦ hindep.indepFun hij]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [variance_eq_integral (hL2 i hi).aemeasurable, hmean i hi]; simp only [sub_zero]

/-- **Exact `p = 2` Marcinkiewicz--Zygmund specialization** for mutually independent centered
`L^2(P)` random variables `(X i)_{i ∈ s}`. -/
theorem integral_abs_sum_rpow_two_eq_integral_sum_sq (hindep : iIndepFun X P)
    (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) (hL2 : ∀ i ∈ s, MemLp (X i) (ENNReal.ofReal 2) P) :
    ∫ ω, |∑ i ∈ s, X i ω| ^ (2 : ℝ) ∂P =
      ∫ ω, (∑ i ∈ s, |X i ω| ^ 2) ^ ((2 : ℝ) / 2) ∂P := by
  have hL2' : ∀ i ∈ s, MemLp (X i) 2 P := by simpa using hL2
  have hlhs : ∫ ω, |∑ i ∈ s, X i ω| ^ (2 : ℝ) ∂P = ∫ ω, (∑ i ∈ s, X i ω) ^ 2 ∂P :=
    integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [Real.rpow_two, sq_abs])
  have hsimp : (fun ω ↦ (∑ i ∈ s, |X i ω| ^ 2) ^ ((2 : ℝ) / 2)) =
      fun ω ↦ ∑ i ∈ s, X i ω ^ 2 := by
    ext ω; rw [div_self two_ne_zero, Real.rpow_one]; exact sum_congr rfl fun i _ ↦ sq_abs (X i ω)
  rw [hlhs, hsimp, integral_finset_sum' s _ fun i hi ↦ (hL2' i hi).integrable_sq]
  exact hindep.integral_sum_sq_eq_sum_integral_sq hmean hL2'

end Pythagorean

/-! ### 5. Non-vacuity Rademacher witness and centering sharpness counterexample -/
section Witnesses

private lemma ae_coord_rademacherPi {n : ℕ} (i : Fin n) :
    ∀ᵐ ω ∂(Measure.pi fun _ : Fin n ↦ rademacherMeasure), ω i = 1 ∨ ω i = -1 :=
  ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (measurePreserving_eval (fun _ : Fin n ↦ rademacherMeasure) i).map_eq

private lemma integral_abs_sum_fin_two_rademacher {q : ℝ} (hq : 1 ≤ q) :
    ∫ ω : Fin 2 → ℝ, |∑ i : Fin 2, ω i| ^ q ∂(Measure.pi fun _ ↦ rademacherMeasure) =
      (2 : ℝ) ^ (q - 1) := by
  let ν : Fin 2 → Measure ℝ := fun _ ↦ rademacherMeasure
  have hmp2 : MeasurePreserving (MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ ℝ)
      (Measure.pi ν) (rademacherMeasure.prod rademacherMeasure) := measurePreserving_piFinTwo ν
  have hLp : ∀ i : Fin 2, MemLp (fun ω : Fin 2 → ℝ ↦ ω i) (ENNReal.ofReal q) (Measure.pi ν) :=
    fun i ↦ MemLp.of_bound (measurable_pi_apply i).aestronglyMeasurable 1
      ((ae_coord_rademacherPi i).mono fun ω hω ↦ by rcases hω with h | h <;> simp [h])
  have hint_pi : Integrable ((fun z : ℝ × ℝ ↦ |z.1 + z.2| ^ q) ∘
      MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)) (Measure.pi ν) :=
    (integrable_abs_sum_rpow hq fun i _ ↦ hLp i).congr
      (.of_forall fun ω ↦ by dsimp only [Function.comp_apply]; rw [Fin.sum_univ_two]; rfl)
  have hint_prod := (hmp2.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mp hint_pi
  have heq : ∫ ω : Fin 2 → ℝ, |∑ i : Fin 2, ω i| ^ q ∂(Measure.pi ν) =
      ∫ z : ℝ × ℝ, |z.1 + z.2| ^ q ∂(rademacherMeasure.prod rademacherMeasure) := by
    rw [← hmp2.integral_comp' (fun z : ℝ × ℝ ↦ |z.1 + z.2| ^ q)]
    exact integral_congr_ae (.of_forall fun ω ↦ by
      dsimp only [Function.comp_apply]; rw [Fin.sum_univ_two]; rfl)
  rw [heq, integral_prod _ hint_prod, integral_rademacherMeasure, integral_rademacherMeasure,
    integral_rademacherMeasure]
  simp only [smul_eq_mul, add_neg_cancel, neg_add_cancel, abs_zero,
    Real.zero_rpow (zero_lt_one.trans_le hq).ne', mul_zero, add_zero, zero_add]
  have h2 : |(-1 : ℝ) + -1| = 2 ∧ |(1 : ℝ) + 1| = 2 := by constructor <;> norm_num
  rw [h2.1, h2.2]
  calc (1 / 2 : ℝ) * (1 / 2 * 2 ^ q) + 1 / 2 * (1 / 2 * 2 ^ q) = 2 ^ q / 2 := by ring
    _ = 2 ^ (q - 1) := by rw [eq_comm, Real.rpow_sub two_pos, Real.rpow_one]

/-- **Nontrivial Rademacher witness at `p = 1` and `p = 4`.** On the `[Nontrivial]` two-coordinate
Rademacher product space `Fin 2 → ℝ`, the coordinate variables are mutually independent, centered,
and in `L^p` for all `p ≥ 1`, with exact moments `1` vs `√2` at `p = 1` and `8` vs `4` at `p = 4`,
satisfying the two-sided Marcinkiewicz--Zygmund inequalities at both exponents. -/
theorem exists_nontrivial_marcinkiewiczZygmund_witness :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (X : Fin 2 → Ω → ℝ),
      iIndepFun X P ∧ (∀ i, ∫ ω, X i ω ∂P = 0) ∧
      (∀ p : ℝ, 1 ≤ p → ∀ i, MemLp (X i) (ENNReal.ofReal p) P) ∧
      ∫ ω, |∑ i, X i ω| ^ (1 : ℝ) ∂P = 1 ∧ ∫ ω, (∑ i, |X i ω| ^ 2) ^ ((1 : ℝ) / 2) ∂P = √2 ∧
      ∫ ω, |∑ i, X i ω| ^ (4 : ℝ) ∂P = 8 ∧ ∫ ω, (∑ i, |X i ω| ^ 2) ^ ((4 : ℝ) / 2) ∂P = 4 ∧
      marcinkiewiczZygmundLowerConst 1 * √2 ≤ 1 ∧ 1 ≤ marcinkiewiczZygmundUpperConst 1 * √2 ∧
      marcinkiewiczZygmundLowerConst 4 * 4 ≤ 8 ∧ 8 ≤ marcinkiewiczZygmundUpperConst 4 * 4 := by
  let ν : Fin 2 → Measure ℝ := fun _ ↦ rademacherMeasure
  let P : Measure (Fin 2 → ℝ) := Measure.pi ν; let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
  have hindep : iIndepFun X P := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hmean : ∀ i : Fin 2, ∫ ω, X i ω ∂P = 0 := fun i ↦ by
    have hmp := measurePreserving_eval ν i; change ∫ ω, id (Function.eval i ω) ∂P = 0
    rw [← integral_map hmp.aemeasurable aestronglyMeasurable_id, hmp.map_eq]
    exact integral_id_rademacherMeasure
  have hLp : ∀ p : ℝ, 1 ≤ p → ∀ i : Fin 2, MemLp (X i) (ENNReal.ofReal p) P := fun p _ i ↦
    MemLp.of_bound (measurable_pi_apply i).aestronglyMeasurable 1
      ((ae_coord_rademacherPi i).mono fun ω hω ↦ by rcases hω with h | h <;> simp [X, h])
  have hae_sq : ∀ᵐ ω ∂P, ∑ i : Fin 2, |X i ω| ^ 2 = 2 := by
    filter_upwards [ae_coord_rademacherPi (n := 2) 0, ae_coord_rademacherPi (n := 2) 1] with ω h0 h1
    rw [Fin.sum_univ_two]; rcases h0 with h | h <;> rcases h1 with g | g <;> simp [X, h, g] <;>
      norm_num
  have hsq1 : ∫ ω, (∑ i, |X i ω| ^ 2) ^ ((1 : ℝ) / 2) ∂P = √2 := by
    rw [integral_congr_ae (g := fun _ ↦ √2) (hae_sq.mono fun ω hω ↦ by
      dsimp only; rw [hω]; exact (Real.sqrt_eq_rpow 2).symm), integral_const, probReal_univ,
      one_smul]
  have hsq4 : ∫ ω, (∑ i, |X i ω| ^ 2) ^ ((4 : ℝ) / 2) ∂P = 4 := by
    rw [integral_congr_ae (g := fun _ ↦ (4 : ℝ)) (hae_sq.mono fun ω hω ↦ by
      dsimp only; rw [hω]; norm_num), integral_const, probReal_univ, one_smul]
  have hsum1 : ∫ ω, |∑ i, X i ω| ^ (1 : ℝ) ∂P = 1 := by
    simpa [X] using integral_abs_sum_fin_two_rademacher (le_rfl : (1 : ℝ) ≤ 1)
  have hsum4 : ∫ ω, |∑ i, X i ω| ^ (4 : ℝ) ∂P = 8 := by
    rw [show X = fun i (ω : Fin 2 → ℝ) ↦ ω i from rfl,
      integral_abs_sum_fin_two_rademacher (by norm_num : (1 : ℝ) ≤ 4)]; norm_num
  have hmz1 := marcinkiewicz_zygmund_moment_bounds (s := univ) le_rfl hindep
    (fun i _ ↦ hmean i) (fun i _ ↦ hLp 1 le_rfl i)
  have hmz4 := marcinkiewicz_zygmund_moment_bounds (s := univ) (by norm_num : (1 : ℝ) ≤ 4) hindep
    (fun i _ ↦ hmean i) (fun i _ ↦ hLp 4 (by norm_num) i)
  rw [hsum1, hsq1] at hmz1; rw [hsum4, hsq4] at hmz4
  exact ⟨Fin 2 → ℝ, inferInstance, inferInstance, P, inferInstance, X, hindep, hmean, hLp,
    hsum1, hsq1, hsum4, hsq4, hmz1.2.2.1, hmz1.2.2.2, hmz4.2.2.1, hmz4.2.2.2⟩

/-- **Centering sharpness counterexample (`1 ≤ p < ∞`).** When the zero-mean hypothesis
`∫ ω, X i ω ∂P = 0` is omitted, no dimension-independent constant `C : ℝ` can satisfy the upper
Marcinkiewicz--Zygmund inequality across mutually independent unit-variance `L^p` families. -/
theorem not_exists_marcinkiewiczZygmund_upper_without_zero_mean {p : ℝ} (hp : 1 ≤ p) :
    ¬ ∃ C : ℝ, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (n : ℕ) (X : Fin n → Ω → ℝ), iIndepFun X P →
        (∀ i, MemLp (X i) (ENNReal.ofReal p) P) → (∀ i, variance (X i) P = 1) →
        ∫ ω, |∑ i, X i ω| ^ p ∂P ≤ C * ∫ ω, (∑ i, |X i ω| ^ 2) ^ (p / 2) ∂P := by
  rintro ⟨C, hC⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨m, hm⟩ := exists_nat_gt (max 0 C * 3 ^ p)
  let k : ℕ := m + 1; let n : ℕ := k ^ 2
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.succ_pos m
  let ν : Fin n → Measure ℝ := fun _ ↦ rademacherMeasure
  let P : Measure (Fin n → ℝ) := Measure.pi ν; let X : Fin n → (Fin n → ℝ) → ℝ := fun i ω ↦ ω i + 2
  have hindep : iIndepFun X P := (iIndepFun_pi fun _ ↦ aemeasurable_id).comp (fun _ u ↦ u + 2)
    fun _ ↦ measurable_id.add measurable_const
  have hae_bounds : ∀ i : Fin n, ∀ᵐ ω ∂P, 1 ≤ X i ω ∧ |X i ω| ≤ 3 := fun i ↦
    (ae_coord_rademacherPi i).mono fun ω hω ↦ by rcases hω with h | h <;> simp [X, h] <;> norm_num
  have hLp : ∀ i : Fin n, MemLp (X i) (ENNReal.ofReal p) P := fun i ↦
    MemLp.of_bound ((measurable_pi_apply i).add measurable_const).aestronglyMeasurable 3
      ((hae_bounds i).mono fun _ h ↦ by simpa only [Real.norm_eq_abs] using h.2)
  have hvar : ∀ i : Fin n, variance (X i) P = 1 := fun i ↦ by
    have hmp := measurePreserving_eval ν i
    rw [show X i = fun ω : Fin n → ℝ ↦ ω i + 2 from rfl,
      variance_add_const (measurable_pi_apply i).aestronglyMeasurable 2]
    change variance (id ∘ Function.eval i) P = 1
    rw [← variance_map aemeasurable_id hmp.aemeasurable, hmp.map_eq, variance_id_rademacherMeasure]
  have hae_all : ∀ᵐ ω ∂P, ∀ i : Fin n, 1 ≤ X i ω ∧ |X i ω| ≤ 3 := eventually_all.2 hae_bounds
  have hlhs_ge : (k : ℝ) ^ (2 * p) ≤ ∫ ω, |∑ i, X i ω| ^ p ∂P := by
    have hae_sum : ∀ᵐ ω ∂P, (k : ℝ) ^ (2 * p) ≤ |∑ i, X i ω| ^ p := hae_all.mono fun ω hω ↦ by
      have hsum_ge : (n : ℝ) ≤ ∑ i : Fin n, X i ω :=
        (by simp : (n : ℝ) = ∑ _i : Fin n, (1 : ℝ)).trans_le (sum_le_sum fun i _ ↦ (hω i).1)
      have hrp := Real.rpow_le_rpow (Nat.cast_nonneg n) (hsum_ge.trans (le_abs_self _)) hp0.le
      rwa [show (n : ℝ) ^ p = (k : ℝ) ^ (2 * p) by
        dsimp only [n]; rw [Nat.cast_pow, ← Real.rpow_natCast (k : ℝ) 2,
          ← Real.rpow_mul hk_pos.le, Nat.cast_ofNat]] at hrp
    simpa [probReal_univ] using integral_mono_ae (integrable_const _)
      (integrable_abs_sum_rpow hp fun i _ ↦ hLp i) hae_sum
  have hrhs_le : ∫ ω, (∑ i, |X i ω| ^ 2) ^ (p / 2) ∂P ≤ 3 ^ p * (k : ℝ) ^ p := by
    have hae_sq : ∀ᵐ ω ∂P, (∑ i, |X i ω| ^ 2) ^ (p / 2) ≤ 3 ^ p * (k : ℝ) ^ p :=
      hae_all.mono fun ω hω ↦ by
        have hsq_le : ∑ i : Fin n, |X i ω| ^ 2 ≤ (3 * (k : ℝ)) ^ 2 :=
          (sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hω i).2 2).trans_eq
            (by simp [n]; ring)
        refine (Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ sq_nonneg _) hsq_le
          (half_pos hp0).le).trans_eq ?_
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
          show (2 : ℕ) * (p / 2) = p by push_cast; ring, Real.mul_rpow (by norm_num) hk_pos.le]
    simpa [probReal_univ] using integral_mono_ae
      (integrable_sum_sq_rpow_half hp fun i _ ↦ hLp i) (integrable_const _) hae_sq
  have hspec := hC (Fin n → ℝ) P n X hindep hLp hvar
  have hsq_nn : 0 ≤ ∫ ω, (∑ i, |X i ω| ^ 2) ^ (p / 2) ∂P :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) _
  have hk_lt : max 0 C * 3 ^ p < (k : ℝ) := by dsimp only [k]; push_cast; linarith
  have hk_le_kp : (k : ℝ) ≤ (k : ℝ) ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hk_ge1 hp
  have hkp_pos : 0 < (k : ℝ) ^ p := Real.rpow_pos_of_pos hk_pos p
  have h1 := (mul_le_mul_of_nonneg_right (le_max_right 0 C) hsq_nn).trans
    (mul_le_mul_of_nonneg_left hrhs_le (le_max_left 0 C))
  have h2 : (max 0 C * 3 ^ p) * (k : ℝ) ^ p < (k : ℝ) ^ (2 * p) := calc
    (max 0 C * 3 ^ p) * (k : ℝ) ^ p
        < (k : ℝ) * (k : ℝ) ^ p := mul_lt_mul_of_pos_right hk_lt hkp_pos
    _ ≤ (k : ℝ) ^ p * (k : ℝ) ^ p := mul_le_mul_of_nonneg_right hk_le_kp hkp_pos.le
    _ = (k : ℝ) ^ (2 * p) := by rw [← Real.rpow_add hk_pos, ← two_mul]
  linarith

end Witnesses
end ProbabilityTheory
end
