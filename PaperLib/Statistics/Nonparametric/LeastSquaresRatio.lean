module

public import PaperLib.Statistics.Nonparametric.LeastSquaresRisk

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.Independence.Integration

/-!
# Fixed-Function Squared-Error Tail and Uniform Offset $L^2$ Ratio Symmetrization Bound

Exponential moment-generating tail bound for the empirical squared error of a fixed bounded
function above twice its population squared error, together with Rademacher symmetrization and the
Györfi–Kohler–Krzyżak–Walk uniform offset empirical-to-population $L^2$ ratio bound over bounded
pointwise-separable classes of finite Pollard pseudo-dimension.

## Main declarations

- `ProbabilityTheory.measureReal_sampleSqError_fixed_gt_le`: fixed-function Bernstein/MGF upper
  tail bound for `sampleSqError x f γ` above `2 * popSqError P f γ + 8 B² (p/n) log(e n / p)`.
- `ProbabilityTheory.measureReal_popSqError_gt_two_mul_sampleSqError_add_le`: uniform offset
  empirical-to-population $L^2$ ratio bound (Györfi–Kohler–Krzyżak–Walk symmetrization inequality)
  for uniformly $B$-bounded, pointwise-separable measurable classes of pseudo-dimension at most
  $p \in [1, n]$.
-/

public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Private Arithmetic, Ghost-Sample, and Rademacher Helpers -/

section Helpers

private lemma sq_sub_le_four_mul_sq {a b B : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) :
    (a - b) ^ 2 ≤ 4 * B ^ 2 := by
  have : |a - b| ≤ 2 * B := by linarith [abs_sub a b]
  nlinarith [sq_abs (a - b), abs_nonneg (a - b)]

private lemma one_le_log_exp_one_mul_div {p n : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    1 ≤ Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ)) := by
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) <|
    (le_div_iff₀ (Nat.cast_pos.mpr hp)).mpr
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hpn) (Real.exp_pos 1).le)

private lemma exp_neg_mul_log_exp_one_mul_div {p n : ℕ} (hp : 1 ≤ p) (hn : 0 < n) :
    Real.exp (-((p : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ)))) =
      ((p : ℝ) / (Real.exp 1 * (n : ℝ))) ^ p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← mul_neg, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by positivity), inv_div]

private lemma rademacher_card_tail_le {n : ℕ} (d : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ((Finset.univ.filter fun σ : Fin n → ℤˣ ↦
        t ≤ ∑ i : Fin n, ((σ i : ℤ) : ℝ) * d i).card : ℝ) /
      (Fintype.card (Fin n → ℤˣ) : ℝ) ≤ Real.exp (-t ^ 2 / (2 * ∑ i : Fin n, (d i) ^ 2)) := by
  classical
  let S2 : ℝ := ∑ i : Fin n, (d i) ^ 2
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcard_pos : (0 : ℝ) < Fintype.card (Fin n → ℤˣ) := Nat.cast_pos.mpr Fintype.card_pos
  by_cases hS2 : S2 = 0
  · rw [show ∑ i : Fin n, (d i) ^ 2 = 0 from hS2, mul_zero, div_zero, Real.exp_zero]
    exact (div_le_one hcard_pos).mpr (Nat.cast_le.mpr (Finset.card_le_univ _))
  have hS2_pos : 0 < S2 := lt_of_le_of_ne hS2_nn (Ne.symm hS2)
  let lam : ℝ := t / S2
  have hlam_nn : 0 ≤ lam := div_nonneg ht hS2_pos.le
  have hcosh_id : (∑ σ : Fin n → ℤˣ, Real.exp (lam * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * d i)) /
      (Fintype.card (Fin n → ℤˣ) : ℝ) = ∏ i : Fin n, Real.cosh (lam * d i) := by
    simp_rw [Finset.mul_sum, Real.exp_sum]
    rw [show (∑ σ : Fin n → ℤˣ, ∏ i : Fin n, Real.exp (lam * (((σ i : ℤ) : ℝ) * d i))) =
          ∏ i : Fin n, ∑ u : ℤˣ, Real.exp (lam * (((u : ℤ) : ℝ) * d i)) by
        simpa only [Fintype.piFinset_univ] using (Finset.prod_univ_sum (t := fun _ : Fin n ↦
          Finset.univ) (f := fun i (u : ℤˣ) ↦ Real.exp (lam * (((u : ℤ) : ℝ) * d i)))).symm,
      show (Fintype.card (Fin n → ℤˣ) : ℝ) = ∏ _i : Fin n, (2 : ℝ) by
        simp [Fintype.card_units_int], ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl, Finset.sum_pair (by decide),
      Real.cosh_eq]; simp [neg_mul, mul_neg]
  have hmgf : (∑ σ : Fin n → ℤˣ, Real.exp (lam * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * d i)) /
      (Fintype.card (Fin n → ℤˣ) : ℝ) ≤ Real.exp (lam ^ 2 * S2 / 2) := by
    rw [hcosh_id]
    calc ∏ i : Fin n, Real.cosh (lam * d i)
        ≤ ∏ i : Fin n, Real.exp ((lam * d i) ^ 2 / 2) := by
          gcongr with i; exact Real.cosh_le_exp_half_sq (lam * d i)
      _ = Real.exp (lam ^ 2 * S2 / 2) := by
          rw [← Real.exp_sum]; congr 1
          simp_rw [mul_pow, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]; rfl
  let A := Finset.univ.filter fun σ : Fin n → ℤˣ ↦ t ≤ ∑ i : Fin n, ((σ i : ℤ) : ℝ) * d i
  have hmark : (A.card : ℝ) * Real.exp (lam * t) ≤
      ∑ σ : Fin n → ℤˣ, Real.exp (lam * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * d i) :=
    (by simp : (A.card : ℝ) * Real.exp (lam * t) = ∑ _σ ∈ A, Real.exp (lam * t)).le.trans <|
      (Finset.sum_le_sum fun σ hσ ↦ Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hσ).2 hlam_nn)).trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le)
  have hdiv : ((A.card : ℝ) / (Fintype.card (Fin n → ℤˣ) : ℝ)) * Real.exp (lam * t) ≤
      Real.exp (lam ^ 2 * S2 / 2) := by
    rw [div_mul_eq_mul_div]; exact (div_le_div_of_nonneg_right hmark hcard_pos.le).trans hmgf
  refine ((Real.exp_sub _ _ ▸ (le_div_iff₀ (Real.exp_pos _)).mpr hdiv) : _).trans_eq ?_
  congr 1; dsimp [lam, S2]; field_simp [hS2_pos.ne']; ring

private lemma measureReal_ghost_tail_le_half {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {B A : ℝ} (hB : 0 < B) (hA : 128 * B ^ 2 / (n : ℝ) ≤ A) {f γ : α → ℝ}
    (hf : Measurable f) (hγ : Measurable γ) (hfB : ∀ a, |f a| ≤ B) (hγB : ∀ a, |γ a| ≤ B)
    (hpop_ge : A ≤ popSqError P f γ) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {x' : Fin n → α | sampleSqError x' f γ < (3 / 4 : ℝ) * popSqError P f γ} ≤ 1 / 2 := by
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ P
  let w : α → ℝ := fun a ↦ (f a - γ a) ^ 2
  let μw : ℝ := popSqError P f γ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpop_pos : 0 < μw := lt_of_lt_of_le (lt_of_lt_of_le (by positivity) hA) hpop_ge
  have hw_meas : Measurable w := (hf.sub hγ).pow_const 2
  have hw_le : ∀ a, w a ≤ 4 * B ^ 2 := fun a ↦ sq_sub_le_four_mul_sq (hfB a) (hγB a)
  have hw_int : Integrable w P := Integrable.of_bound hw_meas.aestronglyMeasurable (4 * B ^ 2)
    (ae_of_all P fun a ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hw_le a)
  have hwc_zero : ∫ a, (w a - μw) ∂P = 0 := by
    rw [integral_sub hw_int (integrable_const _),
      show ∫ a, w a ∂P = μw from (popSqError_def P f γ).symm, integral_const,
      probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hwc_abs : ∀ a, |w a - μw| ≤ 4 * B ^ 2 + μw := fun a ↦
    abs_le.mpr ⟨by have : 0 ≤ w a := sq_nonneg _; linarith [sq_nonneg B],
      by linarith [hw_le a, hpop_pos]⟩
  have hwc_sq_int : Integrable (fun a ↦ (w a - μw) ^ 2) P :=
    Integrable.of_bound ((hw_meas.sub measurable_const).pow_const 2).aestronglyMeasurable
      ((4 * B ^ 2 + μw) ^ 2) (ae_of_all P fun a ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have := hwc_abs a; nlinarith [sq_abs (w a - μw), abs_nonneg (w a - μw)])
  have hvar_one : ∫ a, (w a - μw) ^ 2 ∂P ≤ 4 * B ^ 2 * μw := by
    have h1 := integral_mono hwc_sq_int ((hw_int.const_mul (4 * B ^ 2 - 2 * μw)).add
      (integrable_const (μw ^ 2)) : Integrable (fun a ↦ (4 * B ^ 2 - 2 * μw) * w a + μw ^ 2) P)
      fun a ↦ by
        have hwsq : w a ^ 2 ≤ 4 * B ^ 2 * w a := by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hw_le a) (sq_nonneg _)
        change (w a - μw) ^ 2 ≤ (4 * B ^ 2 - 2 * μw) * w a + μw ^ 2; linarith
    change ∫ a, (w a - μw) ^ 2 ∂P ≤ ∫ a, ((4 * B ^ 2 - 2 * μw) * w a + μw ^ 2) ∂P at h1
    have h2 : ∫ a, ((4 * B ^ 2 - 2 * μw) * w a + μw ^ 2) ∂P =
        (4 * B ^ 2 - 2 * μw) * μw + μw ^ 2 := by
      rw [integral_add (hw_int.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, smul_eq_mul, one_mul,
        show ∫ a, w a ∂P = μw from (popSqError_def P f γ).symm]
    nlinarith [sq_nonneg μw, h1, h2]
  let Z : (Fin n → α) → ℝ := fun x' ↦ ∑ i : Fin n, (w (x' i) - μw)
  have hZ_sq_int : Integrable (fun x' ↦ (Z x') ^ 2) Pn := by
    have hZ_meas : Measurable Z := Finset.measurable_sum Finset.univ fun i _ ↦
      (hw_meas.comp (measurable_pi_apply i)).sub measurable_const
    refine Integrable.of_bound (hZ_meas.pow_const 2).aestronglyMeasurable
      (((n : ℝ) * (4 * B ^ 2 + μw)) ^ 2) (ae_of_all Pn fun x' ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have habs : |Z x'| ≤ (n : ℝ) * (4 * B ^ 2 + μw) :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun i _ ↦ hwc_abs (x' i)).trans_eq (by simp; ring)
    nlinarith [sq_abs (Z x'), abs_nonneg (Z x')]
  have hZ_sq_eq : ∫ x', (Z x') ^ 2 ∂Pn = (n : ℝ) * ∫ a, (w a - μw) ^ 2 ∂P := by
    have hterm_int : ∀ i j : Fin n,
        Integrable (fun x' : Fin n → α ↦ (w (x' i) - μw) * (w (x' j) - μw)) Pn := fun i j ↦
      Integrable.of_bound (((hw_meas.comp (measurable_pi_apply i)).sub measurable_const).mul
        ((hw_meas.comp (measurable_pi_apply j)).sub measurable_const)).aestronglyMeasurable
        ((4 * B ^ 2 + μw) ^ 2) (ae_of_all Pn fun x' ↦ by
          rw [Real.norm_eq_abs, abs_mul]; have h1 := hwc_abs (x' i); have h2 := hwc_abs (x' j)
          nlinarith [abs_nonneg (w (x' i) - μw), abs_nonneg (w (x' j) - μw)])
    have hind_pi : iIndepFun (fun i (x' : Fin n → α) ↦ w (x' i) - μw) Pn :=
      (iIndepFun_pi (μ := fun _ : Fin n ↦ P) (fun _ ↦ aemeasurable_id)).comp
        (fun _ a ↦ w a - μw) (fun _ ↦ hw_meas.sub measurable_const)
    have hinner : ∀ i : Fin n,
        ∫ x', ∑ j : Fin n, (w (x' i) - μw) * (w (x' j) - μw) ∂Pn = ∫ a, (w a - μw) ^ 2 ∂P :=
      fun i ↦ by
        rw [integral_finsetSum _ fun j _ ↦ hterm_int i j, Finset.sum_eq_single i]
        · rw [show (fun x' : Fin n → α ↦ (w (x' i) - μw) * (w (x' i) - μw)) =
              fun x' ↦ (w (x' i) - μw) ^ 2 by ext x'; ring,
            ← (measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq,
            integral_map (measurable_pi_apply i).aemeasurable
              ((hw_meas.sub measurable_const).pow_const 2).aestronglyMeasurable]
        · intro j _ hji
          have hi0 : ∫ x', (w (x' i) - μw) ∂Pn = 0 := by
            rw [← hwc_zero, ← (measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq,
              integral_map (measurable_pi_apply i).aemeasurable
                (hw_meas.sub measurable_const).aestronglyMeasurable]
          rw [(hind_pi.indepFun hji.symm).integral_fun_mul_eq_mul_integral
            ((hw_meas.comp (measurable_pi_apply i)).sub measurable_const).aestronglyMeasurable
            ((hw_meas.comp (measurable_pi_apply j)).sub measurable_const).aestronglyMeasurable,
            hi0, zero_mul]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
    simp_rw [show ∀ x' : Fin n → α, (Z x') ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, (w (x' i) - μw) * (w (x' j) - μw) by
      intro x'; dsimp [Z]; rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum ..]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm_int i j]
    simp_rw [hinner]; simp
  let bad : Set (Fin n → α) := {x' | sampleSqError x' f γ < (3 / 4 : ℝ) * μw}
  have hbad_sub : ∀ x' ∈ bad, ((n : ℝ) * μw / 4) ^ 2 ≤ (Z x') ^ 2 := fun x' hx' ↦ by
    simp only [bad, Set.mem_ofPred_eq, sampleSqError_def] at hx'
    have h1 := mul_lt_mul_of_pos_left hx' hn_pos; rw [mul_inv_cancel_left₀ hn_pos.ne'] at h1
    have hZ_eq : Z x' = (∑ i : Fin n, (f (x' i) - γ (x' i)) ^ 2) - (n : ℝ) * μw := by
      dsimp [Z, w]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hneg : Z x' ≤ -((n : ℝ) * μw / 4) := by linarith
    have hpos : 0 ≤ (n : ℝ) * μw / 4 := by positivity
    nlinarith [sq_nonneg (Z x' + (n : ℝ) * μw / 4)]
  have hcheb : ((n : ℝ) * μw / 4) ^ 2 * Pn.real bad ≤ (n : ℝ) * ∫ a, (w a - μw) ^ 2 ∂P :=
    hZ_sq_eq ▸ (by rw [setIntegral_const, smul_eq_mul, mul_comm] :
        ((n : ℝ) * μw / 4) ^ 2 * Pn.real bad = ∫ _ in bad, ((n : ℝ) * μw / 4) ^ 2 ∂Pn).le.trans
      ((setIntegral_mono_on (integrableOn_const (measure_ne_top Pn _)) hZ_sq_int.integrableOn
        (measurableSet_lt (measurable_sampleSqError hf hγ) measurable_const) hbad_sub).trans
        (setIntegral_le_integral hZ_sq_int (ae_of_all Pn fun _ ↦ sq_nonneg _)))
  have h1 : Pn.real bad ≤ (n : ℝ) * (4 * B ^ 2 * μw) / ((n : ℝ) * μw / 4) ^ 2 :=
    (le_div_iff₀ (by positivity)).mpr <| by
      linarith [hcheb, mul_le_mul_of_nonneg_left hvar_one hn_pos.le]
  have h2 : (n : ℝ) * (4 * B ^ 2 * μw) / ((n : ℝ) * μw / 4) ^ 2 =
      64 * B ^ 2 / ((n : ℝ) * μw) := by
    field_simp [hn_pos.ne', hpop_pos.ne']; ring
  have h3 : 64 * B ^ 2 / ((n : ℝ) * μw) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]
    have hA_mul : 128 * B ^ 2 ≤ (n : ℝ) * A := by linarith [(div_le_iff₀ hn_pos).mp hA]
    nlinarith [hpop_ge]
  exact h1.trans (h2.le.trans h3)

private def coordSwapFin {α : Type*} {n : ℕ} (σ : Fin n → ℤˣ)
    (p : (Fin n → α) × (Fin n → α)) : (Fin n → α) × (Fin n → α) :=
  (fun i ↦ if σ i = 1 then p.1 i else p.2 i, fun i ↦ if σ i = 1 then p.2 i else p.1 i)

private lemma measurePreserving_coordSwapFin {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {n : ℕ} (σ : Fin n → ℤˣ) :
    MeasurePreserving (coordSwapFin (α := α) σ)
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P))
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) := by
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow α α (Fin n)
  let f (i : Fin n) : α × α → α × α := if σ i = 1 then id else Prod.swap
  have mp_f : ∀ i : Fin n, MeasurePreserving (f i) (P.prod P) (P.prod P) := fun i ↦ by
    by_cases h : σ i = 1 <;> simp [f, h, MeasurePreserving.id, Measure.measurePreserving_swap]
  have mp2 := measurePreserving_arrowProdEquivProdArrow α α (Fin n) (fun _ ↦ P) (fun _ ↦ P)
  rw [← show (e1 ∘ (fun (z : Fin n → α × α) i ↦ f i (z i)) ∘ e1.symm) = coordSwapFin σ by
    ext p i <;> by_cases h : σ i = 1 <;> simp [e1, f, coordSwapFin, h,
      MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]]
  exact mp2.comp ((measurePreserving_pi _ _ mp_f).comp mp2.symm)

private lemma rademacher_net_point_tail_le {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    {B : ℝ} (hB : 0 < B) {a b : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 4 * B ^ 2)
    (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 4 * B ^ 2) :
    let L : ℝ := Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ))
    let A : ℝ := 2048 * B ^ 2 * ((p : ℝ) / (n : ℝ)) * L
    let V : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, (a i + b i)
    let _ := Classical.decPred fun σ : Fin n → ℤˣ ↦
      (n : ℝ) * ((1 / 5 : ℝ) * V + (1 / 2 : ℝ) * A) ≤ ∑ i : Fin n, ((σ i : ℤ) : ℝ) * (b i - a i)
    ((Finset.univ.filter fun σ : Fin n → ℤˣ ↦
        (n : ℝ) * ((1 / 5 : ℝ) * V + (1 / 2 : ℝ) * A) ≤
          ∑ i : Fin n, ((σ i : ℤ) : ℝ) * (b i - a i)).card : ℝ) /
      (Fintype.card (Fin n → ℤˣ) : ℝ) ≤ ((p : ℝ) / (Real.exp 1 * (n : ℝ))) ^ (5 * p) := by
  classical
  intro L A V _
  have hn : 0 < n := hp.trans hpn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hL_pos : 0 < L := by linarith [one_le_log_exp_one_mul_div hp hpn]
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hV_nn : 0 ≤ V := mul_nonneg (inv_nonneg.mpr hn_pos.le)
    (Finset.sum_nonneg fun i _ ↦ add_nonneg (ha i).1 (hb i).1)
  let d : Fin n → ℝ := fun i ↦ b i - a i
  have hsum_d_sq : ∑ i : Fin n, (d i) ^ 2 ≤ 4 * B ^ 2 * ((n : ℝ) * V) := by
    rw [show (n : ℝ) * V = ∑ i : Fin n, (a i + b i) from mul_inv_cancel_left₀ hn_pos.ne' _,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      have h1 : |d i| ≤ 4 * B ^ 2 :=
        abs_le.mpr ⟨by linarith [(ha i).2, (hb i).1], by linarith [(hb i).2, (ha i).1]⟩
      have h2 : |d i| ≤ a i + b i :=
        abs_le.mpr ⟨by linarith [(ha i).1, (hb i).1], by linarith [(ha i).1, (hb i).1]⟩
      nlinarith [sq_abs (d i), abs_nonneg (d i)]
  by_cases hS2 : ∑ i : Fin n, (d i) ^ 2 = 0
  · have hzero : (Finset.univ.filter fun σ : Fin n → ℤˣ ↦
        (n : ℝ) * ((1 / 5 : ℝ) * V + (1 / 2 : ℝ) * A) ≤
          ∑ i : Fin n, ((σ i : ℤ) : ℝ) * d i).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro σ _
      have hd0 : ∀ i : Fin n, d i = 0 := fun i ↦ sq_eq_zero_iff.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (d j)).mp hS2 i (Finset.mem_univ i)
      rw [show ∑ i : Fin n, ((σ i : ℤ) : ℝ) * d i = 0 by simp [hd0]]; push Not; positivity
    rw [hzero, Nat.cast_zero, zero_div]; positivity
  have hS2_pos : 0 < ∑ i : Fin n, (d i) ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hS2)
  have hV_pos : 0 < V := by
    by_contra! hle; rw [le_antisymm hle hV_nn, mul_zero, mul_zero] at hsum_d_sq; linarith
  have hexp_le : -((n : ℝ) * ((1 / 5 : ℝ) * V + (1 / 2 : ℝ) * A)) ^ 2 /
      (2 * ∑ i : Fin n, (d i) ^ 2) ≤ -(5 * (p : ℝ) * L) := by
    have hnum_ge : (n : ℝ) ^ 2 * ((2 / 5 : ℝ) * V * A) ≤
        ((n : ℝ) * ((1 / 5 : ℝ) * V + (1 / 2 : ℝ) * A)) ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg ((1 / 5 : ℝ) * V - (1 / 2 : ℝ) * A)]) (sq_nonneg _)
    have hdiv1 := div_le_div₀ (by positivity) hnum_ge (by positivity)
      (show 2 * ∑ i : Fin n, (d i) ^ 2 ≤ 8 * B ^ 2 * ((n : ℝ) * V) by linarith)
    have hcalc : (n : ℝ) ^ 2 * ((2 / 5 : ℝ) * V * A) / (8 * B ^ 2 * ((n : ℝ) * V)) =
        (512 / 5 : ℝ) * (p : ℝ) * L := by
      dsimp [A]; field_simp [hB.ne', hn_pos.ne', hV_pos.ne']; ring
    rw [neg_div]; linarith [show 5 * (p : ℝ) * L ≤ (512 / 5 : ℝ) * (p : ℝ) * L by
      nlinarith [mul_nonneg hp_pos.le hL_pos.le]]
  have hexp_eq : Real.exp (-(5 * (p : ℝ) * L)) =
      ((p : ℝ) / (Real.exp 1 * (n : ℝ))) ^ (5 * p) := by
    rw [show -(5 * (p : ℝ) * L) = (5 : ℕ) * -((p : ℝ) * L) by push_cast; ring,
      Real.exp_nat_mul, exp_neg_mul_log_exp_one_mul_div hp hn, ← pow_mul, mul_comm p 5]
  exact (rademacher_card_tail_le d (by positivity)).trans
    ((Real.exp_le_exp.mpr hexp_le).trans_eq hexp_eq)

private lemma rademacher_sym_ratio_card_le {α : Type*} {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    {B : ℝ} (hB : 0 < B) {γ : α → ℝ} (hγB : ∀ a, |γ a| ≤ B)
    {ℱ ℱ₀ : Set (α → ℝ)} (hℱ₀_sub : ℱ₀ ⊆ ℱ) (hℱ_bdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B)
    (hpdim : HasPseudoDimLe ℱ p) (q : (Fin n → α) × (Fin n → α)) :
    let A : ℝ := 2048 * B ^ 2 * ((p : ℝ) / (n : ℝ)) * Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ))
    let E_sym : Set ((Fin n → α) × (Fin n → α)) :=
      ⋃ f ∈ ℱ₀, {r | 3 * sampleSqError r.1 f γ + (3 / 2 : ℝ) * A < 2 * sampleSqError r.2 f γ}
    let _ := Classical.decPred (fun σ : Fin n → ℤˣ ↦ coordSwapFin σ q ∈ E_sym)
    ((Finset.univ.filter fun σ : Fin n → ℤˣ ↦ coordSwapFin σ q ∈ E_sym).card : ℝ) /
      (Fintype.card (Fin n → ℤˣ) : ℝ) ≤ ((p : ℝ) / (Real.exp 1 * (n : ℝ))) ^ p := by
  classical
  intro A E_sym _
  have hn : 0 < n := hp.trans hpn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hlog_ge := one_le_log_exp_one_mul_div hp hpn
  let z : Fin (n + n) → α := Fin.append q.1 q.2
  let τ : ℝ≥0 := ⟨B * (p : ℝ) / (2 * (n : ℝ)), by positivity⟩
  have hτ_val : (τ : ℝ) = B * (p : ℝ) / (2 * (n : ℝ)) := rfl
  have hτ_pos : 0 < (τ : ℝ) := by rw [hτ_val]; positivity
  have hτ_le : (τ : ℝ) ≤ 2 * B := by
    rw [hτ_val, show B * (p : ℝ) / (2 * (n : ℝ)) = (B / 2) * ((p : ℝ) / (n : ℝ)) by ring]
    nlinarith [(div_le_one hn_pos).mpr (Nat.cast_le.mpr hpn)]
  obtain ⟨S, hS_sub, hS_cov, hS_card0⟩ :=
    exists_finset_cover_evalSet hℱ_bdd hp (hpn.trans (Nat.le_add_right n n)) hτ_pos hτ_le hpdim z
  have hS_card_le : (S.card : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (p : ℝ)) ^ (4 * p) := by
    refine hS_card0.trans ((pow_le_pow_left₀ (by positivity) ?_ p).trans_eq (by rw [← pow_mul]))
    rw [show 2 * Real.exp 1 * ((n + n : ℕ) : ℝ) * B / ((τ : ℝ) * (p : ℝ)) =
        8 * Real.exp 1 * ((n : ℝ) / (p : ℝ)) ^ 2 by
      rw [hτ_val]; push_cast; field_simp [hB.ne', hp_pos.ne', hn_pos.ne']; ring]
    have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1 : (8 : ℝ) ≤ Real.exp 1 ^ 3 := by
      have := pow_le_pow_left₀ zero_le_two h2_le_e 3; linarith
    have h3 : (1 : ℝ) ≤ (n : ℝ) / (p : ℝ) := (one_le_div hp_pos).mpr (Nat.cast_le.mpr hpn)
    have hb : ((n : ℝ) / (p : ℝ)) ^ 2 ≤ ((n : ℝ) / (p : ℝ)) ^ 4 := by
      have : (1 : ℝ) ≤ ((n : ℝ) / (p : ℝ)) ^ 2 := by nlinarith
      nlinarith [sq_nonneg ((n : ℝ) / (p : ℝ))]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right h1 (Real.exp_pos 1).le) hb
      (sq_nonneg _) (by positivity)).trans_eq (by ring)
  let a_u : (Fin (n + n) → ℝ) → Fin n → ℝ := fun u i ↦ (u (Fin.castAdd n i) - γ (q.1 i)) ^ 2
  let b_u : (Fin (n + n) → ℝ) → Fin n → ℝ := fun u i ↦ (u (Fin.natAdd n i) - γ (q.2 i)) ^ 2
  let V_u : (Fin (n + n) → ℝ) → ℝ := fun u ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (a_u u i + b_u u i)
  let bad_u : (Fin (n + n) → ℝ) → Finset (Fin n → ℤˣ) := fun u ↦
    Finset.univ.filter fun σ : Fin n → ℤˣ ↦
      (n : ℝ) * ((1 / 5 : ℝ) * V_u u + (1 / 2 : ℝ) * A) ≤
        ∑ i : Fin n, ((σ i : ℤ) : ℝ) * (b_u u i - a_u u i)
  have hsub_fin : (Finset.univ.filter fun σ : Fin n → ℤˣ ↦ coordSwapFin σ q ∈ E_sym) ⊆
      S.biUnion bad_u := fun σ hσ ↦ by
    obtain ⟨f, hf₀, hlt⟩ := mem_iUnion₂.mp (Finset.mem_filter.mp hσ).2
    have hf : f ∈ ℱ := hℱ₀_sub hf₀
    obtain ⟨u, huS, hu_close⟩ := hS_cov f hf
    obtain ⟨fu, hfu, hfu_eq⟩ := mem_evalSet_iff.mp (hS_sub u huS)
    have hu_bdd : ∀ j, |u j| ≤ B := fun j ↦ by
      rw [← congrFun hfu_eq j]; exact hℱ_bdd fu hfu (z j)
    have hdiff_sq : ∀ j : Fin (n + n),
        |(f (z j) - γ (z j)) ^ 2 - (u j - γ (z j)) ^ 2| ≤ 4 * B * (τ : ℝ) := fun j ↦ by
      rw [show (f (z j) - γ (z j)) ^ 2 - (u j - γ (z j)) ^ 2 =
          (f (z j) - u j) * ((f (z j) - γ (z j)) + (u j - γ (z j))) by ring, abs_mul]
      have hsum_bd : |(f (z j) - γ (z j)) + (u j - γ (z j))| ≤ 4 * B := by
        linarith [abs_add_le (f (z j) - γ (z j)) (u j - γ (z j)),
          abs_sub (f (z j)) (γ (z j)), abs_sub (u j) (γ (z j)),
          hℱ_bdd f hf (z j), hu_bdd j, hγB (z j)]
      linarith [mul_le_mul (hu_close j) hsum_bd (abs_nonneg _) hτ_pos.le]
    let a_f : Fin n → ℝ := fun i ↦ (f (q.1 i) - γ (q.1 i)) ^ 2
    let b_f : Fin n → ℝ := fun i ↦ (f (q.2 i) - γ (q.2 i)) ^ 2
    let V_f : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, (a_f i + b_f i)
    have hswap1 : sampleSqError (coordSwapFin σ q).1 f γ =
        (n : ℝ)⁻¹ * ∑ i : Fin n, (if σ i = 1 then a_f i else b_f i) := by
      simp only [sampleSqError_def, coordSwapFin, a_f, b_f]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
    have hswap2 : sampleSqError (coordSwapFin σ q).2 f γ =
        (n : ℝ)⁻¹ * ∑ i : Fin n, (if σ i = 1 then b_f i else a_f i) := by
      simp only [sampleSqError_def, coordSwapFin, a_f, b_f]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
    have hcomb_f : (n : ℝ)⁻¹ * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * (b_f i - a_f i) =
        sampleSqError (coordSwapFin σ q).2 f γ - sampleSqError (coordSwapFin σ q).1 f γ := by
      rw [hswap1, hswap2, ← mul_sub, ← Finset.sum_sub_distrib]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by
        rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h]
    have hsum_f : sampleSqError (coordSwapFin σ q).1 f γ +
        sampleSqError (coordSwapFin σ q).2 f γ = V_f := by
      rw [hswap1, hswap2, ← mul_add, ← Finset.sum_add_distrib]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    have hrad_f : (1 / 5 : ℝ) * V_f + (3 / 5 : ℝ) * A <
        (n : ℝ)⁻¹ * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * (b_f i - a_f i) := by
      have hlt' : 3 * sampleSqError (coordSwapFin σ q).1 f γ + (3 / 2 : ℝ) * A <
          2 * sampleSqError (coordSwapFin σ q).2 f γ := hlt
      linarith
    have hpert_pt : ∀ i : Fin n, |a_f i - a_u u i| ≤ 4 * B * (τ : ℝ) ∧
        |b_f i - b_u u i| ≤ 4 * B * (τ : ℝ) := fun i ↦ by
      have h1 := hdiff_sq (Fin.castAdd n i); have h2 := hdiff_sq (Fin.natAdd n i)
      simpa only [z, Fin.append_left, Fin.append_right] using And.intro h1 h2
    have hpert_V : |V_u u - V_f| ≤ 8 * B * (τ : ℝ) := by
      dsimp [V_u, V_f]
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
      have hterm : ∀ i : Fin n, |(a_u u i + b_u u i) - (a_f i + b_f i)| ≤ 8 * B * (τ : ℝ) :=
        fun i ↦ by
          rw [show (a_u u i + b_u u i) - (a_f i + b_f i) =
            (a_u u i - a_f i) + (b_u u i - b_f i) by ring]
          obtain ⟨h1, h2⟩ := hpert_pt i; rw [abs_sub_comm] at h1 h2
          exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
      have hsum_bd : |∑ i : Fin n, ((a_u u i + b_u u i) - (a_f i + b_f i))| ≤
          (n : ℝ) * (8 * B * (τ : ℝ)) :=
        (Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by simp)
      have hmul := mul_le_mul_of_nonneg_left hsum_bd (inv_nonneg.mpr hn_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at hmul
    have hpert_d : |(n : ℝ)⁻¹ * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * (b_f i - a_f i) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * (b_u u i - a_u u i)| ≤ 8 * B * (τ : ℝ) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
      have hterm : ∀ i : Fin n, |((σ i : ℤ) : ℝ) * (b_f i - a_f i) -
          ((σ i : ℤ) : ℝ) * (b_u u i - a_u u i)| ≤ 8 * B * (τ : ℝ) := fun i ↦ by
        rw [show ((σ i : ℤ) : ℝ) * (b_f i - a_f i) - ((σ i : ℤ) : ℝ) * (b_u u i - a_u u i) =
            ((σ i : ℤ) : ℝ) * ((b_f i - b_u u i) - (a_f i - a_u u i)) by ring, abs_mul,
          show |((σ i : ℤ) : ℝ)| = 1 by rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h],
          one_mul]
        obtain ⟨h1, h2⟩ := hpert_pt i
        exact (abs_sub _ _).trans ((add_le_add h2 h1).trans_eq (by ring))
      have hsum_bd : |∑ i : Fin n,
          (((σ i : ℤ) : ℝ) * (b_f i - a_f i) - ((σ i : ℤ) : ℝ) * (b_u u i - a_u u i))| ≤
          (n : ℝ) * (8 * B * (τ : ℝ)) :=
        (Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by simp)
      have hmul := mul_le_mul_of_nonneg_left hsum_bd (inv_nonneg.mpr hn_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at hmul
    have h8Bτ : 8 * B * (τ : ℝ) ≤ (1 / 20 : ℝ) * A := by
      rw [show 8 * B * (τ : ℝ) = 4 * B ^ 2 * ((p : ℝ) / (n : ℝ)) by rw [hτ_val]; ring]
      have h2 : 4 * B ^ 2 * ((p : ℝ) / (n : ℝ)) ≤
          (1 / 20 : ℝ) * (2048 * B ^ 2 * ((p : ℝ) / (n : ℝ))) := by
        nlinarith [sq_nonneg B, div_nonneg hp_pos.le hn_pos.le]
      linarith [le_mul_of_one_le_right
        (show (0 : ℝ) ≤ 2048 * B ^ 2 * ((p : ℝ) / (n : ℝ)) by positivity) hlog_ge]
    refine Finset.mem_biUnion.mpr ⟨u, huS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hstep : (1 / 5 : ℝ) * V_u u + (1 / 2 : ℝ) * A ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * (b_u u i - a_u u i) := by
      have hV1 : V_u u - V_f ≤ 8 * B * (τ : ℝ) := (abs_sub_le_iff.mp hpert_V).1
      have hd1 : (n : ℝ)⁻¹ * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * (b_f i - a_f i) -
          (n : ℝ)⁻¹ * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * (b_u u i - a_u u i) ≤ 8 * B * (τ : ℝ) :=
        (abs_sub_le_iff.mp hpert_d).1
      linarith [show 0 ≤ 8 * B * (τ : ℝ) by positivity]
    have hmul := mul_le_mul_of_nonneg_left hstep hn_pos.le
    rw [mul_inv_cancel_left₀ hn_pos.ne'] at hmul; exact hmul
  have hu_tail : ∀ u ∈ S, ((bad_u u).card : ℝ) / (Fintype.card (Fin n → ℤˣ) : ℝ) ≤
      ((p : ℝ) / (Real.exp 1 * (n : ℝ))) ^ (5 * p) := fun u huS ↦ by
    obtain ⟨fu, hfu, hfu_eq⟩ := mem_evalSet_iff.mp (hS_sub u huS)
    have hu_bdd : ∀ j, |u j| ≤ B := fun j ↦ by
      rw [← congrFun hfu_eq j]; exact hℱ_bdd fu hfu (z j)
    exact rademacher_net_point_tail_le hp hpn hB
      (fun i ↦ ⟨sq_nonneg _, sq_sub_le_four_mul_sq (hu_bdd (Fin.castAdd n i)) (hγB (q.1 i))⟩)
      (fun i ↦ ⟨sq_nonneg _, sq_sub_le_four_mul_sq (hu_bdd (Fin.natAdd n i)) (hγB (q.2 i))⟩)
  have hcard_pos : (0 : ℝ) < Fintype.card (Fin n → ℤˣ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_union : ((Finset.univ.filter fun σ : Fin n → ℤˣ ↦
      coordSwapFin σ q ∈ E_sym).card : ℝ) ≤ ∑ u ∈ S, ((bad_u u).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub_fin).trans Finset.card_biUnion_le
  calc ((Finset.univ.filter fun σ : Fin n → ℤˣ ↦ coordSwapFin σ q ∈ E_sym).card : ℝ) /
          (Fintype.card (Fin n → ℤˣ) : ℝ)
      ≤ (∑ u ∈ S, ((bad_u u).card : ℝ)) / (Fintype.card (Fin n → ℤˣ) : ℝ) :=
        div_le_div_of_nonneg_right hcard_union hcard_pos.le
    _ = ∑ u ∈ S, (((bad_u u).card : ℝ) / (Fintype.card (Fin n → ℤˣ) : ℝ)) := Finset.sum_div ..
    _ ≤ (S.card : ℝ) * ((p : ℝ) / (Real.exp 1 * (n : ℝ))) ^ (5 * p) :=
        (Finset.sum_le_sum hu_tail).trans_eq (by simp)
    _ ≤ (Real.exp 1 * (n : ℝ) / (p : ℝ)) ^ (4 * p) *
          ((p : ℝ) / (Real.exp 1 * (n : ℝ))) ^ (5 * p) :=
        mul_le_mul_of_nonneg_right hS_card_le (by positivity)
    _ = ((p : ℝ) / (Real.exp 1 * (n : ℝ))) ^ p := by
        rw [show 5 * p = 4 * p + p by omega, pow_add, ← mul_assoc, ← mul_pow,
          show (Real.exp 1 * (n : ℝ) / (p : ℝ)) * ((p : ℝ) / (Real.exp 1 * (n : ℝ))) = 1 by
            field_simp [hp_pos.ne', hn_pos.ne', (Real.exp_pos 1).ne'], one_pow, one_mul]

end Helpers

/-! ### 2. Fixed-Function Tail and Uniform Offset $L^2$ Ratio Symmetrization Bound -/

section RatioBounds

/-- Exponential moment-generating upper tail bound for the empirical squared error of a fixed
$B$-bounded measurable function $f$ above $2 R_P(f, \gamma) + 8 B^2 \frac{p}{n} \log(e n / p)$. -/
theorem measureReal_sampleSqError_fixed_gt_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    {B : ℝ} (hB : 0 < B) {f γ : α → ℝ} (hf : Measurable f) (hγ : Measurable γ)
    (hfB : ∀ a, |f a| ≤ B) (hγB : ∀ a, |γ a| ≤ B) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {x : Fin n → α | 2 * popSqError P f γ +
          8 * B ^ 2 * ((p : ℝ) / (n : ℝ)) * Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ)) <
            sampleSqError x f γ} ≤ ((p : ℝ) / (Real.exp 1 * (n : ℝ))) ^ p := by
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ P
  let w : α → ℝ := fun a ↦ (f a - γ a) ^ 2
  have hn : 0 < n := hp.trans hpn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hw_meas : Measurable w := (hf.sub hγ).pow_const 2
  have hw_le : ∀ a, w a ≤ 4 * B ^ 2 := fun a ↦ sq_sub_le_four_mul_sq (hfB a) (hγB a)
  have hw_int : Integrable w P := Integrable.of_bound hw_meas.aestronglyMeasurable (4 * B ^ 2)
    (ae_of_all P fun a ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hw_le a)
  let lam : ℝ := (8 * B ^ 2)⁻¹
  have hlam_pos : 0 < lam := by positivity
  have hlam_w : ∀ a, lam * w a ≤ 1 / 2 := fun a ↦
    (inv_mul_le_iff₀ (by positivity : 0 < 8 * B ^ 2)).mpr (by linarith [hw_le a])
  have hexp_int : Integrable (fun a ↦ Real.exp (lam * w a)) P :=
    Integrable.of_bound (hw_meas.const_mul lam).exp.aestronglyMeasurable (Real.exp (1 / 2))
      (ae_of_all P fun a ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.mpr (hlam_w a))
  have h1_mgf : ∫ a, Real.exp (lam * w a) ∂P ≤ Real.exp (2 * lam * popSqError P f γ) := by
    have hstep := integral_mono hexp_int
      ((integrable_const (1 : ℝ)).add ((hw_int.const_mul lam).const_mul 2) :
        Integrable (fun a ↦ 1 + 2 * (lam * w a)) P) fun a ↦ by
        have hu0 : 0 ≤ lam * w a := mul_nonneg hlam_pos.le (sq_nonneg _)
        have hu1 := hlam_w a
        change Real.exp (lam * w a) ≤ 1 + 2 * (lam * w a)
        exact (Real.exp_bound_div_one_sub_of_interval hu0 (by linarith)).trans
          ((div_le_iff₀ (by linarith : 0 < 1 - lam * w a)).mpr (by nlinarith))
    change (∫ a, Real.exp (lam * w a) ∂P) ≤ ∫ a, (1 + 2 * (lam * w a)) ∂P at hstep
    have hrhs : ∫ a, (1 + 2 * (lam * w a)) ∂P = 1 + 2 * lam * popSqError P f γ := by
      rw [integral_add (integrable_const _) ((hw_int.const_mul lam).const_mul 2), integral_const,
        probReal_univ, smul_eq_mul, one_mul, integral_const_mul, integral_const_mul,
        popSqError_def]
      ring
    linarith [Real.add_one_le_exp (2 * lam * popSqError P f γ)]
  have heq_prod : (fun x : Fin n → α ↦ Real.exp (lam * ∑ i : Fin n, w (x i))) =
      fun x ↦ ∏ i : Fin n, Real.exp (lam * w (x i)) := by ext x; rw [Finset.mul_sum, Real.exp_sum]
  have hprod_int : Integrable (fun x : Fin n → α ↦ Real.exp (lam * ∑ i : Fin n, w (x i))) Pn :=
    heq_prod ▸ Integrable.fintype_prod (fun _ : Fin n ↦ hexp_int)
  have hprod_mgf : mgf (fun x : Fin n → α ↦ ∑ i : Fin n, w (x i)) Pn lam ≤
      Real.exp ((n : ℝ) * (2 * lam * popSqError P f γ)) := by
    rw [mgf, heq_prod, integral_fintype_prod_eq_pow (f := fun a ↦ Real.exp (lam * w a)),
      Fintype.card_fin]
    exact (pow_le_pow_left₀ (integral_nonneg fun _ ↦ (Real.exp_pos _).le) h1_mgf n).trans_eq
      (by rw [← Real.exp_nat_mul])
  let thr : ℝ := (n : ℝ) * (2 * popSqError P f γ) +
    8 * B ^ 2 * (p : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ))
  have hsub_set : {x : Fin n → α | 2 * popSqError P f γ +
      8 * B ^ 2 * ((p : ℝ) / (n : ℝ)) * Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ)) <
        sampleSqError x f γ} ⊆ {x : Fin n → α | thr ≤ ∑ i : Fin n, w (x i)} := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq, sampleSqError_def] at hx ⊢
    have h1 := mul_lt_mul_of_pos_left hx hn_pos; rw [mul_inv_cancel_left₀ hn_pos.ne'] at h1
    have h3 : (n : ℝ) * (2 * popSqError P f γ +
        8 * B ^ 2 * ((p : ℝ) / (n : ℝ)) * Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ))) = thr := by
      dsimp [thr]; field_simp [hn_pos.ne']
    linarith
  have hmarkov : Pn.real {x : Fin n → α | thr ≤ ∑ i : Fin n, w (x i)} ≤
      Real.exp (-(lam * thr)) * mgf (fun x : Fin n → α ↦ ∑ i : Fin n, w (x i)) Pn lam := by
    simpa [neg_mul] using measure_ge_le_exp_mul_mgf (μ := Pn)
      (X := fun x : Fin n → α ↦ ∑ i : Fin n, w (x i)) (t := lam) thr hlam_pos.le hprod_int
  have hexp_eq : Real.exp (-(lam * thr)) * Real.exp ((n : ℝ) * (2 * lam * popSqError P f γ)) =
      ((p : ℝ) / (Real.exp 1 * (n : ℝ))) ^ p := by
    rw [← Real.exp_add, ← exp_neg_mul_log_exp_one_mul_div hp hn]
    congr 1; dsimp [thr, lam]; field_simp [hB.ne']; ring
  exact ((measureReal_mono hsub_set).trans <| hmarkov.trans <|
    mul_le_mul_of_nonneg_left hprod_mgf (Real.exp_pos _).le).trans_eq hexp_eq

/-- **Uniform offset empirical-to-population $L^2$ ratio bound** (Györfi–Kohler–Krzyżak–Walk
symmetrization inequality): for a uniformly $B$-bounded, pointwise-separable measurable class of
pseudo-dimension at most $p \in [1, n]$, outside an event of probability at most
$2 (p / (e n))^p$ every $f \in \mathcal{F}$ satisfies
$\|f - \gamma\|_{L^2(P)}^2 \le 2 \hat{R}_n(f, \gamma) + 2048 B^2 \frac{p}{n} \log(e n / p)$. -/
theorem measureReal_popSqError_gt_two_mul_sampleSqError_add_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    {B : ℝ} (hB : 0 < B) {γ : α → ℝ} (hγ : Measurable γ) (hγB : ∀ a, |γ a| ≤ B)
    {ℱ : Set (α → ℝ)} (hℱ_meas : ∀ f ∈ ℱ, Measurable f)
    (hℱ_bdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B) (hpdim : HasPseudoDimLe ℱ p)
    (hsep : HasCountablePointwiseDense ℱ) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {x : Fin n → α | ∃ f ∈ ℱ,
          2 * sampleSqError x f γ +
            2048 * B ^ 2 * ((p : ℝ) / (n : ℝ)) * Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ)) <
              popSqError P f γ} ≤
      2 * ((p : ℝ) / (Real.exp 1 * (n : ℝ))) ^ p := by
  classical
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ P
  let A : ℝ := 2048 * B ^ 2 * ((p : ℝ) / (n : ℝ)) * Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ))
  have hn : 0 < n := hp.trans hpn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_ge := one_le_log_exp_one_mul_div hp hpn
  have hA_ge : 128 * B ^ 2 / (n : ℝ) ≤ A := by
    have h1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
    have h2 : 128 * B ^ 2 / (n : ℝ) ≤ 2048 * B ^ 2 * ((p : ℝ) / (n : ℝ)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg B]) hn_pos.le
    exact h2.trans (le_mul_of_one_le_right (by positivity) hlog_ge)
  obtain ⟨ℱ₀, hℱ₀_sub, hℱ₀_cnt, hℱ₀_lim⟩ := hsep
  have hred : {x : Fin n → α | ∃ f ∈ ℱ, 2 * sampleSqError x f γ + A < popSqError P f γ} =
      ⋃ f ∈ ℱ₀, {x : Fin n → α | 2 * sampleSqError x f γ + A < popSqError P f γ} := by
    ext x; constructor
    · rintro ⟨f, hf, hlt⟩
      obtain ⟨u, hu_mem, hu_lim⟩ := hℱ₀_lim f hf
      have ht_pop := tendsto_popSqError_of_bdd P hγ hγB (fun k ↦ hℱ_meas _ (hℱ₀_sub (hu_mem k)))
        (fun k ↦ hℱ_bdd _ (hℱ₀_sub (hu_mem k))) hu_lim
      have ht_emp : Tendsto (fun k ↦ sampleSqError x (u k) γ) atTop
          (𝓝 (sampleSqError x f γ)) := by
        simp_rw [sampleSqError_def]
        exact tendsto_const_nhds.mul
          (tendsto_finsetSum Finset.univ fun i _ ↦ ((hu_lim (x i)).sub_const (γ (x i))).pow 2)
      obtain ⟨k, hk⟩ := (ht_pop.sub ((ht_emp.const_mul 2).add_const A)).eventually
        (Ioi_mem_nhds (sub_pos.mpr hlt)) |>.exists
      exact mem_biUnion (hu_mem k) (sub_pos.mp hk)
    · intro hx; obtain ⟨f, hf₀, hlt⟩ := mem_iUnion₂.mp hx; exact ⟨f, hℱ₀_sub hf₀, hlt⟩
  rw [hred]
  let E_x : Set (Fin n → α) := ⋃ f ∈ ℱ₀, {x | 2 * sampleSqError x f γ + A < popSqError P f γ}
  let E_sym : Set ((Fin n → α) × (Fin n → α)) :=
    ⋃ f ∈ ℱ₀, {q | 3 * sampleSqError q.1 f γ + (3 / 2 : ℝ) * A < 2 * sampleSqError q.2 f γ}
  have hE_x_meas : MeasurableSet E_x := MeasurableSet.biUnion hℱ₀_cnt fun f hf ↦
    measurableSet_lt
      (((measurable_sampleSqError (hℱ_meas f (hℱ₀_sub hf)) hγ).const_mul 2).add measurable_const)
      measurable_const
  have hE_sym_meas : MeasurableSet E_sym := MeasurableSet.biUnion hℱ₀_cnt fun f hf ↦
    measurableSet_lt
      (((measurable_sampleSqError (hℱ_meas f (hℱ₀_sub hf)) hγ).comp measurable_fst).const_mul 3
        |>.add measurable_const)
      (((measurable_sampleSqError (hℱ_meas f (hℱ₀_sub hf)) hγ).comp measurable_snd).const_mul 2)
  have hsym_step : (1 / 2 : ℝ) * Pn.real E_x ≤ (Pn.prod Pn).real E_sym := by
    have hslice : ∀ x ∈ E_x, (1 / 2 : ℝ) ≤ Pn.real {x' | (x, x') ∈ E_sym} := fun x hx ↦ by
      obtain ⟨f, hf₀, hlt⟩ := mem_iUnion₂.mp hx
      have hlt' : 2 * sampleSqError x f γ + A < popSqError P f γ := hlt
      have hf : f ∈ ℱ := hℱ₀_sub hf₀
      have hsub_x' : {x' : Fin n → α | (3 / 4 : ℝ) * popSqError P f γ ≤ sampleSqError x' f γ} ⊆
          {x' : Fin n → α | (x, x') ∈ E_sym} := fun x' hx' ↦ by
        refine mem_biUnion hf₀ ?_
        change 3 * sampleSqError x f γ + (3 / 2 : ℝ) * A < 2 * sampleSqError x' f γ
        linarith [show (3 / 4 : ℝ) * popSqError P f γ ≤ sampleSqError x' f γ from hx']
      have htail := measureReal_ghost_tail_le_half P hn hB hA_ge (hℱ_meas f hf) hγ
        (hℱ_bdd f hf) hγB (by linarith [sampleSqError_nonneg x f γ])
      have hun : (1 : ℝ) ≤
          Pn.real {x' | (3 / 4 : ℝ) * popSqError P f γ ≤ sampleSqError x' f γ} +
            Pn.real {x' | sampleSqError x' f γ < (3 / 4 : ℝ) * popSqError P f γ} :=
        (probReal_univ (μ := Pn)).symm.le.trans <|
          (measureReal_mono fun x' _ ↦
            (le_or_gt ((3 / 4 : ℝ) * popSqError P f γ) (sampleSqError x' f γ)).elim
              Or.inl Or.inr).trans (measureReal_union_le _ _)
      linarith [measureReal_mono (μ := Pn) hsub_x']
    have henn : ENNReal.ofReal (1 / 2) * Pn E_x ≤ (Pn.prod Pn) E_sym := by
      rw [Measure.prod_apply hE_sym_meas]
      exact (setLIntegral_const (μ := Pn) (s := E_x) (ENNReal.ofReal (1 / 2))).symm.le.trans <|
        (setLIntegral_mono' hE_x_meas fun x hx ↦
          (ENNReal.ofReal_le_ofReal (hslice x hx)).trans_eq
            (ENNReal.ofReal_toReal (measure_ne_top Pn _))).trans (setLIntegral_le_lintegral _ _)
    have htoReal := ENNReal.toReal_mono (measure_ne_top (Pn.prod Pn) _) henn
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at htoReal
    simpa [measureReal_def] using htoReal
  have havg_eq : (Pn.prod Pn).real E_sym = ((Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ *
      ∑ σ : Fin n → ℤˣ, (Pn.prod Pn).real (coordSwapFin σ ⁻¹' E_sym)) := by
    have hmp : ∀ σ : Fin n → ℤˣ, (Pn.prod Pn).real (coordSwapFin σ ⁻¹' E_sym) =
        (Pn.prod Pn).real E_sym := fun σ ↦ by
      rw [measureReal_def, measureReal_def,
        (measurePreserving_coordSwapFin P σ).measure_preimage hE_sym_meas.nullMeasurableSet]
    simp_rw [hmp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]
  have hE_sym_bound : (Pn.prod Pn).real E_sym ≤ ((p : ℝ) / (Real.exp 1 * (n : ℝ))) ^ p := by
    rw [havg_eq]
    have hpre_meas : ∀ σ, MeasurableSet (coordSwapFin σ ⁻¹' E_sym) := fun σ ↦
      (measurePreserving_coordSwapFin P σ).measurable hE_sym_meas
    have hind_int : ∀ σ, Integrable ((coordSwapFin σ ⁻¹' E_sym).indicator (fun _ ↦ (1 : ℝ)))
        (Pn.prod Pn) := fun σ ↦ (integrable_const (1 : ℝ)).indicator (hpre_meas σ)
    have hsum_eq : ∑ σ : Fin n → ℤˣ, (Pn.prod Pn).real (coordSwapFin σ ⁻¹' E_sym) =
        ∫ q, (∑ σ : Fin n → ℤˣ, (coordSwapFin σ ⁻¹' E_sym).indicator (fun _ ↦ (1 : ℝ)) q)
          ∂(Pn.prod Pn) := by
      rw [integral_finsetSum _ fun σ _ ↦ hind_int σ]
      exact Finset.sum_congr rfl fun σ _ ↦ (integral_indicator_one (hpre_meas σ)).symm
    rw [hsum_eq, ← integral_const_mul]
    have hpt : ∀ q : (Fin n → α) × (Fin n → α), (Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ *
          ∑ σ : Fin n → ℤˣ, (coordSwapFin σ ⁻¹' E_sym).indicator (fun _ ↦ (1 : ℝ)) q ≤
        ((p : ℝ) / (Real.exp 1 * (n : ℝ))) ^ p := fun q ↦ by
      rw [show ∑ σ : Fin n → ℤˣ, (coordSwapFin σ ⁻¹' E_sym).indicator (fun _ ↦ (1 : ℝ)) q =
            ((Finset.univ.filter fun σ : Fin n → ℤˣ ↦ coordSwapFin σ q ∈ E_sym).card : ℝ) by
          simp [Set.indicator_apply], ← div_eq_inv_mul]
      exact rademacher_sym_ratio_card_le hp hpn hB hγB hℱ₀_sub hℱ_bdd hpdim q
    exact (integral_mono ((integrable_finsetSum _ fun σ _ ↦ hind_int σ).const_mul _)
      (integrable_const _) hpt).trans_eq (by simp)
  linarith

end RatioBounds

end ProbabilityTheory
