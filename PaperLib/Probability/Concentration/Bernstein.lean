module

public import PaperLib.Probability.Concentration.Bennett

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Bernstein Concentration Inequalities from Bennett's Rate Bound

This module develops classical one-sided and two-sided Bernstein exponential concentration
inequalities for finite sums and empirical averages of mutually independent centered bounded real
random variables, deduced directly from Bennett's Poissonian rate inequality and rate domination
(`PaperLib.Probability.Concentration.Bennett`):

- **One-sided Bernstein sum bound**: for mutually independent centered `L²(μ)` variables
  `(X i)_{i ∈ s}` with `X i ≤ b` almost everywhere (`0 < b`) and total variance
  `∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ v` (`0 ≤ v`),
  `μ.real {ω | ε ≤ ∑ i ∈ s, X i ω} ≤ exp (-ε ^ 2 / (2 * (v + b * ε / 3)))` for all `ε ≥ 0`,
  covering `ε = 0` and the zero-variance boundary cleanly.
- **Two-sided sum and empirical-average Bernstein bounds**: under `|X i| ≤ b` almost everywhere
  for `a.e.` measurable centered variables, yields factor-`2` two-sided deviation bounds under
  total variance `≤ v`, per-variable variance `≤ σ ^ 2` (`0 ≤ σ`), and normalized empirical averages
  `(s.card : ℝ)⁻¹ * ∑ i ∈ s, X i ω` on nonempty finite sets `s`.
- **Nontrivial positive and sharpness witnesses**: a two-coordinate independent Rademacher product
  witness on `(Fin 2 → ℝ)` exhibiting a nontrivial tail bound `< 1` with positive tail mass, and a
  non-independent identical-copy witness on `TauCeti.Probability.rademacherMeasure` violating both
  the sum and empirical-average Bernstein bounds (`1 > 2 * exp (-3 / 4)`).

## Main declarations

- `ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_exp_bernstein`: one-sided Bernstein tail
  inequality for independent sums.
- `ProbabilityTheory.iIndepFun.measureReal_abs_sum_ge_le_two_mul_exp_bernstein`: two-sided
  Bernstein tail inequality under a total variance upper bound `v`.
- `ProbabilityTheory.iIndepFun.measureReal_abs_sum_ge_le_two_mul_exp_bernstein_of_var_le`:
  two-sided Bernstein tail inequality under a uniform per-variable variance bound `σ ^ 2`.
- `ProbabilityTheory.iIndepFun.measureReal_abs_avg_ge_le_two_mul_exp_bernstein`: two-sided
  empirical-average Bernstein inequality on nonempty finite sets.
- `ProbabilityTheory.exists_nontrivial_bernstein_witness`,
  `ProbabilityTheory.exists_nontrivial_bernstein_nonindep_witness`: nontrivial independent
  Rademacher product witness and non-independent sharpness counterexample.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

/-! ### Bernstein inequalities for independent sums and empirical averages -/

section BernsteinInequalities

namespace iIndepFun

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → ℝ}

/-- **One-sided Bernstein concentration inequality**: for mutually independent centered `L²(μ)`
random variables `(X i)_{i ∈ s}` satisfying `X i ≤ b` almost everywhere (`0 < b`) and total
second moment `∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ v` (`0 ≤ v`), for every `ε ≥ 0`,
`μ.real {ω | ε ≤ ∑ i ∈ s, X i ω} ≤ exp (-ε ^ 2 / (2 * (v + b * ε / 3)))`. -/
theorem measureReal_sum_ge_le_exp_bernstein (h_indep : iIndepFun X μ) {s : Finset ι} {b v ε : ℝ}
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hmean : ∀ i ∈ s, μ[X i] = 0)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ b) (hb_pos : 0 < b)
    (hv : ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ v) (hv_nn : 0 ≤ v) (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ i ∈ s, X i ω} ≤ Real.exp (-ε ^ 2 / (2 * (v + b * ε / 3))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  rcases hε.eq_or_lt with rfl | hε_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, mul_zero,
      zero_div, add_zero, Real.exp_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  set v₀ : ℝ := ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ
  have hv₀_nn : 0 ≤ v₀ := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  rcases hv₀_nn.eq_or_lt with hv₀_eq | hv₀_pos
  · have hzero := h_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero hX hv₀_eq.symm
      hε_pos
    rw [hzero]
    positivity
  · have hbennett := h_indep.measureReal_sum_ge_le_exp_bennettRate hX hmean hb hb_pos hv₀_pos hε
    have hcomp := exp_neg_bennettRate_le_exp_neg_bernstein hb_pos hv₀_pos hε
    refine (hbennett.trans hcomp).trans (Real.exp_le_exp.mpr ?_)
    have hden₀ : 0 < 2 * (v₀ + b * ε / 3) := by positivity
    have hden : 0 < 2 * (v + b * ε / 3) :=
      mul_pos two_pos
        (add_pos_of_nonneg_of_pos hv_nn (div_pos (mul_pos hb_pos hε_pos) (by norm_num)))
    rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ hden hden₀]
    nlinarith [sq_nonneg ε]

/-- **Two-sided Bernstein concentration inequality**: for mutually independent a.e.-measurable
centered random variables `(X i)_{i ∈ s}` satisfying `|X i| ≤ b` almost everywhere (`0 < b`) and
`∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ v` (`0 ≤ v`), for every `ε ≥ 0`,
`μ.real {ω | ε ≤ |∑ i ∈ s, X i ω|} ≤ 2 * exp (-ε ^ 2 / (2 * (v + b * ε / 3)))`. -/
theorem measureReal_abs_sum_ge_le_two_mul_exp_bernstein (h_indep : iIndepFun X μ)
    {s : Finset ι} {b v ε : ℝ} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hmean : ∀ i ∈ s, μ[X i] = 0) (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, |X i ω| ≤ b)
    (hb_pos : 0 < b) (hv : ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ v) (hv_nn : 0 ≤ v) (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ i ∈ s, X i ω|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * (v + b * ε / 3))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hL2 : ∀ i ∈ s, MemLp (X i) 2 μ := fun i hi ↦
    MemLp.of_bound (hX i hi).aestronglyMeasurable b (by simpa using hb i hi)
  have hup : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ b := fun i hi ↦ by
    filter_upwards [hb i hi] with ω hω using (le_abs_self _).trans hω
  have hlow_ae : ∀ i ∈ s, ∀ᵐ ω ∂μ, -X i ω ≤ b := fun i hi ↦ by
    filter_upwards [hb i hi] with ω hω using (neg_le_abs _).trans hω
  have hneg_indep : iIndepFun (fun i ω ↦ -X i ω) μ :=
    h_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
  have hupper := h_indep.measureReal_sum_ge_le_exp_bernstein hL2 hmean hup hb_pos hv hv_nn hε
  have hlower := hneg_indep.measureReal_sum_ge_le_exp_bernstein
    (fun i hi ↦ (hL2 i hi).neg) (fun i hi ↦ by simpa [integral_neg] using hmean i hi)
    hlow_ae hb_pos (by simpa only [neg_sq] using hv) hv_nn hε
  simp only [Finset.sum_neg_distrib] at hlower
  calc
    μ.real {ω | ε ≤ |∑ i ∈ s, X i ω|}
      ≤ μ.real {ω | ε ≤ ∑ i ∈ s, X i ω} + μ.real {ω | ε ≤ -∑ i ∈ s, X i ω} :=
        TauCeti.measureReal_le_abs_le_add
    _ ≤ _ := (add_le_add hupper hlower).trans_eq (by ring)

/-- **Two-sided Bernstein inequality under per-variable variance bounds**: if `(X i)_{i ∈ s}` are
mutually independent, a.e. measurable, centered, `|X i| ≤ b` a.e. (`0 < b`), and
`∫ ω, X i ω ^ 2 ∂μ ≤ σ ^ 2` (`0 ≤ σ`) for every `i ∈ s`, then for every `ε ≥ 0`,
`μ.real {ω | ε ≤ |∑ i ∈ s, X i ω|} ≤ 2 * exp (-ε ^ 2 / (2 * (s.card * σ ^ 2 + b * ε / 3)))`. -/
theorem measureReal_abs_sum_ge_le_two_mul_exp_bernstein_of_var_le (h_indep : iIndepFun X μ)
    {s : Finset ι} {b σ ε : ℝ} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hmean : ∀ i ∈ s, μ[X i] = 0) (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, |X i ω| ≤ b)
    (hb_pos : 0 < b) (hvar : ∀ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ σ ^ 2)
    (hσ : 0 ≤ σ) (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ i ∈ s, X i ω|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * ((s.card : ℝ) * σ ^ 2 + b * ε / 3))) := by
  have hv : ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ (s.card : ℝ) * σ ^ 2 := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hvar
  exact h_indep.measureReal_abs_sum_ge_le_two_mul_exp_bernstein hX hmean hb hb_pos hv
    (mul_nonneg (Nat.cast_nonneg s.card) (pow_nonneg hσ 2)) hε

/-- **Two-sided empirical-average Bernstein inequality**: on a nonempty finite set `s`, for
mutually independent a.e.-measurable centered variables `(X i)_{i ∈ s}` with `|X i| ≤ b` a.e.
(`0 < b`) and `∫ ω, X i ω ^ 2 ∂μ ≤ σ ^ 2` (`0 ≤ σ`), for every `ε ≥ 0`,
`μ.real {ω | ε ≤ |(s.card : ℝ)⁻¹ * ∑ i ∈ s, X i ω|} ≤
  2 * exp (-(s.card : ℝ) * ε ^ 2 / (2 * (σ ^ 2 + b * ε / 3)))`. -/
theorem measureReal_abs_avg_ge_le_two_mul_exp_bernstein (h_indep : iIndepFun X μ)
    {s : Finset ι} (hs : s.Nonempty) {b σ ε : ℝ} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hmean : ∀ i ∈ s, μ[X i] = 0) (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, |X i ω| ≤ b)
    (hb_pos : 0 < b) (hvar : ∀ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ σ ^ 2)
    (hσ : 0 ≤ σ) (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |(s.card : ℝ)⁻¹ * ∑ i ∈ s, X i ω|} ≤
      2 * Real.exp (-(s.card : ℝ) * ε ^ 2 / (2 * (σ ^ 2 + b * ε / 3))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  rcases hε.eq_or_lt with rfl | hε_pos
  · have hle : μ.real {ω | (0 : ℝ) ≤ |(s.card : ℝ)⁻¹ * ∑ i ∈ s, X i ω|} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    simpa using hle.trans (by norm_num)
  have hn_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hset : {ω | ε ≤ |(s.card : ℝ)⁻¹ * ∑ i ∈ s, X i ω|} =
      {ω | (s.card : ℝ) * ε ≤ |∑ i ∈ s, X i ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, abs_mul, abs_inv, abs_of_pos hn_pos]
    rw [le_inv_mul_iff₀ hn_pos, mul_comm]
  rw [hset]
  have hsum := h_indep.measureReal_abs_sum_ge_le_two_mul_exp_bernstein_of_var_le hX hmean hb hb_pos
    hvar hσ (mul_nonneg hn_pos.le hε_pos.le)
  refine hsum.trans_eq ?_
  congr 2
  have hden : 2 * (σ ^ 2 + b * ε / 3) ≠ 0 := by positivity
  have hden' : 2 * ((s.card : ℝ) * σ ^ 2 + b * ((s.card : ℝ) * ε) / 3) ≠ 0 := by positivity
  field_simp [hn_pos.ne', hden, hden']

end iIndepFun

end BernsteinInequalities

/-! ### Non-vacuity and non-independence sharpness witnesses -/

section Witnesses

private lemma two_mul_exp_neg_three_fourths_lt_one : 2 * Real.exp (-(3 / 4 : ℝ)) < 1 := by
  have hexp1 : (2.6 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp3 : (16 : ℝ) < Real.exp 3 := by
    have hpow : (2.6 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow; linarith
  have hexp34 : (2 : ℝ) < Real.exp (3 / 4 : ℝ) := by
    have hpow4 : (2 : ℝ) ^ 4 < (Real.exp (3 / 4 : ℝ)) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num; exact hexp3
    exact (pow_lt_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by norm_num)).mp hpow4
  rw [Real.exp_neg]
  calc 2 * (Real.exp (3 / 4 : ℝ))⁻¹ < 2 * (2 : ℝ)⁻¹ :=
      mul_lt_mul_of_pos_left ((inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr hexp34) (by norm_num)
    _ = 1 := by norm_num

private lemma ae_abs_eq_one_rademacherMeasure :
    ∀ᵐ ω : ℝ ∂TauCeti.Probability.rademacherMeasure, |ω| = 1 := by
  filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (μ := TauCeti.Probability.rademacherMeasure) (ε := id) Measure.map_id] with ω hω
  simp only [id_eq] at hω
  rcases hω with rfl | rfl <;> norm_num

/-- **Positive `[Nontrivial]` witness for Bernstein's inequalities**: on the two-coordinate
product Rademacher space `Fin 2 → ℝ`, the coordinate projections are mutually independent, centered,
bounded in absolute value by `1`, and satisfy the sum and empirical-average Bernstein inequalities
with strictly positive tail probability and nontrivial upper bound `< 1`. -/
theorem exists_nontrivial_bernstein_witness :
    ∃ (μ : Measure (Fin 2 → ℝ)) (X : Fin 2 → (Fin 2 → ℝ) → ℝ),
      Nontrivial (Fin 2 → ℝ) ∧ Nontrivial ℝ ∧ IsProbabilityMeasure μ ∧
        iIndepFun X μ ∧ (∀ i, AEMeasurable (X i) μ) ∧ (∀ i, μ[X i] = 0) ∧
        (∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ 1) ∧ (∀ i, ∫ ω, X i ω ^ 2 ∂μ ≤ (1 : ℝ) ^ 2) ∧
        0 < μ.real {ω | (2 : ℝ) ≤ |∑ i : Fin 2, X i ω|} ∧
        μ.real {ω | (2 : ℝ) ≤ |∑ i : Fin 2, X i ω|} ≤
          2 * Real.exp (-(2 : ℝ) ^ 2 / (2 * (((Finset.univ : Finset (Fin 2)).card : ℝ) *
            (1 : ℝ) ^ 2 + 1 * 2 / 3))) ∧
        μ.real {ω | (1 : ℝ) ≤ |((Finset.univ : Finset (Fin 2)).card : ℝ)⁻¹ *
            ∑ i : Fin 2, X i ω|} ≤
          2 * Real.exp (-((Finset.univ : Finset (Fin 2)).card : ℝ) * (1 : ℝ) ^ 2 /
            (2 * ((1 : ℝ) ^ 2 + 1 * 1 / 3))) ∧
        2 * Real.exp (-(2 : ℝ) ^ 2 / (2 * (((Finset.univ : Finset (Fin 2)).card : ℝ) *
          (1 : ℝ) ^ 2 + 1 * 2 / 3))) < 1 := by
  let Q : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ Q
  let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
  have hind : iIndepFun X μ := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hmeas : ∀ i : Fin 2, AEMeasurable (X i) μ := fun i ↦ (measurable_pi_apply i).aemeasurable
  have hev (i : Fin 2) : MeasurePreserving (X i) μ Q := measurePreserving_eval (fun _ ↦ Q) i
  have hmean : ∀ i : Fin 2, μ[X i] = 0 := fun i ↦ by
    have hmap : ∫ ω, X i ω ∂μ = ∫ x : ℝ, x ∂μ.map (X i) :=
      (integral_map (hmeas i) aestronglyMeasurable_id).symm
    rw [hmap, (hev i).map_eq, TauCeti.Probability.integral_id_rademacherMeasure]
  have hb : ∀ i : Fin 2, ∀ᵐ ω ∂μ, |X i ω| ≤ 1 := fun i ↦ by
    filter_upwards [(hev i).quasiMeasurePreserving.ae ae_abs_eq_one_rademacherMeasure] with ω hω
    exact hω.le
  have hvar : ∀ i : Fin 2, ∫ ω, X i ω ^ 2 ∂μ ≤ (1 : ℝ) ^ 2 := fun i ↦ by
    have hmap : ∫ ω, X i ω ^ 2 ∂μ = ∫ x : ℝ, x ^ 2 ∂μ.map (X i) :=
      (integral_map (hmeas i) (continuous_pow 2).aestronglyMeasurable).symm
    rw [hmap, (hev i).map_eq, TauCeti.Probability.integral_pow_rademacherMeasure 2]
    norm_num
  have hpos : 0 < μ.real {ω | (2 : ℝ) ≤ |∑ i : Fin 2, X i ω|} := by
    let S : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ ({(1 : ℝ)} : Set ℝ)
    have hsub : S ⊆ {ω | (2 : ℝ) ≤ |∑ i : Fin 2, X i ω|} := by
      intro ω hω
      have h0 : ω 0 = 1 := by simpa [S] using hω 0 (Set.mem_univ 0)
      have h1 : ω 1 = 1 := by simpa [S] using hω 1 (Set.mem_univ 1)
      simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, X, h0, h1]
      norm_num
    have hμS : μ S = (2⁻¹ : ENNReal) ^ 2 := by
      rw [show μ = Measure.pi (fun _ : Fin 2 ↦ Q) from rfl, Measure.pi_pi]
      simp [Q, TauCeti.Probability.rademacherMeasure_singleton]
    have hrealS : μ.real S = 1 / 4 := by rw [measureReal_def, hμS]; norm_num
    linarith [measureReal_mono hsub (μ := μ)]
  have hsum := hind.measureReal_abs_sum_ge_le_two_mul_exp_bernstein_of_var_le
    (s := Finset.univ) (fun i _ ↦ hmeas i) (fun i _ ↦ hmean i) (fun i _ ↦ hb i)
    zero_lt_one (fun i _ ↦ hvar i) zero_le_one (by norm_num : (0 : ℝ) ≤ 2)
  have havg := hind.measureReal_abs_avg_ge_le_two_mul_exp_bernstein
    Finset.univ_nonempty (fun i _ ↦ hmeas i) (fun i _ ↦ hmean i) (fun i _ ↦ hb i)
    zero_lt_one (fun i _ ↦ hvar i) zero_le_one (by norm_num : (0 : ℝ) ≤ 1)
  have hlt : 2 * Real.exp (-(2 : ℝ) ^ 2 / (2 * (((Finset.univ : Finset (Fin 2)).card : ℝ) *
      (1 : ℝ) ^ 2 + 1 * 2 / 3))) < 1 := by
    rw [show -(2 : ℝ) ^ 2 / (2 * (((Finset.univ : Finset (Fin 2)).card : ℝ) * (1 : ℝ) ^ 2 +
        1 * 2 / 3)) = -(3 / 4 : ℝ) by norm_num]
    exact two_mul_exp_neg_three_fourths_lt_one
  exact ⟨μ, X, inferInstance, inferInstance, inferInstance, hind, hmeas, hmean, hb, hvar, hpos,
    hsum, havg, hlt⟩

/-- **Sharpness witness when independence fails**: taking `X 0 = X 1 = id` on
`TauCeti.Probability.rademacherMeasure` satisfies measurability, centering, `|X i| ≤ 1` a.e.,
and `∫ X i ^ 2 ≤ 1 ^ 2`, while `iIndepFun X μ` fails and both the two-sided sum Bernstein bound
at `ε = 2` and the empirical-average Bernstein bound at `ε = 1` are strictly violated
(`1 > 2 * exp (-3 / 4)`). -/
theorem exists_nontrivial_bernstein_nonindep_witness :
    ∃ (μ : Measure ℝ) (X : Fin 2 → ℝ → ℝ),
      Nontrivial ℝ ∧ IsProbabilityMeasure μ ∧
        (∀ i, AEMeasurable (X i) μ) ∧ (∀ i, μ[X i] = 0) ∧
        (∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ 1) ∧ (∀ i, ∫ ω, X i ω ^ 2 ∂μ ≤ (1 : ℝ) ^ 2) ∧
        ¬ iIndepFun X μ ∧
        μ.real {ω | (2 : ℝ) ≤ |∑ i : Fin 2, X i ω|} = 1 ∧
        2 * Real.exp (-(2 : ℝ) ^ 2 / (2 * (((Finset.univ : Finset (Fin 2)).card : ℝ) *
          (1 : ℝ) ^ 2 + 1 * 2 / 3))) < μ.real {ω | (2 : ℝ) ≤ |∑ i : Fin 2, X i ω|} ∧
        2 * Real.exp (-((Finset.univ : Finset (Fin 2)).card : ℝ) * (1 : ℝ) ^ 2 /
          (2 * ((1 : ℝ) ^ 2 + 1 * 1 / 3))) <
          μ.real {ω | (1 : ℝ) ≤ |((Finset.univ : Finset (Fin 2)).card : ℝ)⁻¹ *
            ∑ i : Fin 2, X i ω|} := by
  let μ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let X : Fin 2 → ℝ → ℝ := fun _ ↦ id
  have hmeas : ∀ i : Fin 2, AEMeasurable (X i) μ := fun _ ↦ aemeasurable_id
  have hmean : ∀ i : Fin 2, μ[X i] = 0 := fun _ ↦ TauCeti.Probability.integral_id_rademacherMeasure
  have hb : ∀ i : Fin 2, ∀ᵐ ω ∂μ, |X i ω| ≤ 1 := fun _ ↦ by
    filter_upwards [ae_abs_eq_one_rademacherMeasure] with ω hω
    exact hω.le
  have hvar : ∀ i : Fin 2, ∫ ω, X i ω ^ 2 ∂μ ≤ (1 : ℝ) ^ 2 := fun _ ↦ by
    dsimp only [μ, X]
    simp [TauCeti.Probability.integral_pow_rademacherMeasure 2]
  have hsum_one : μ.real {ω | (2 : ℝ) ≤ |∑ i : Fin 2, X i ω|} = 1 := by
    have hae : ∀ᵐ ω ∂μ, (2 : ℝ) ≤ |∑ i : Fin 2, X i ω| := by
      filter_upwards [ae_abs_eq_one_rademacherMeasure] with ω hω
      simp only [Fin.sum_univ_two, X, id_eq, ← two_mul, abs_mul,
        abs_of_pos (zero_lt_two : (0 : ℝ) < 2), hω]
      norm_num
    rw [measureReal_def, (ae_iff_prob_eq_one (by fun_prop)).mp hae]; simp
  have havg_one :
      μ.real {ω | (1 : ℝ) ≤ |((Finset.univ : Finset (Fin 2)).card : ℝ)⁻¹ *
        ∑ i : Fin 2, X i ω|} = 1 := by
    have hae :
        ∀ᵐ ω ∂μ, (1 : ℝ) ≤ |((Finset.univ : Finset (Fin 2)).card : ℝ)⁻¹ *
          ∑ i : Fin 2, X i ω| := by
      filter_upwards [ae_abs_eq_one_rademacherMeasure] with ω hω
      simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, X, id_eq]
      rw [show (2 : ℝ)⁻¹ * (ω + ω) = ω by ring, hω]
    rw [measureReal_def, (ae_iff_prob_eq_one (by fun_prop)).mp hae]; simp
  have hlt_sum : 2 * Real.exp (-(2 : ℝ) ^ 2 / (2 * (((Finset.univ : Finset (Fin 2)).card : ℝ) *
      (1 : ℝ) ^ 2 + 1 * 2 / 3))) < μ.real {ω | (2 : ℝ) ≤ |∑ i : Fin 2, X i ω|} := by
    rw [hsum_one, show -(2 : ℝ) ^ 2 / (2 * (((Finset.univ : Finset (Fin 2)).card : ℝ) *
        (1 : ℝ) ^ 2 + 1 * 2 / 3)) = -(3 / 4 : ℝ) by norm_num]
    exact two_mul_exp_neg_three_fourths_lt_one
  have hlt_avg : 2 * Real.exp (-((Finset.univ : Finset (Fin 2)).card : ℝ) * (1 : ℝ) ^ 2 /
      (2 * ((1 : ℝ) ^ 2 + 1 * 1 / 3))) <
      μ.real {ω | (1 : ℝ) ≤ |((Finset.univ : Finset (Fin 2)).card : ℝ)⁻¹ *
        ∑ i : Fin 2, X i ω|} := by
    rw [havg_one, show -((Finset.univ : Finset (Fin 2)).card : ℝ) * (1 : ℝ) ^ 2 /
        (2 * ((1 : ℝ) ^ 2 + 1 * 1 / 3)) = -(3 / 4 : ℝ) by norm_num]
    exact two_mul_exp_neg_three_fourths_lt_one
  have hnot : ¬ iIndepFun X μ := fun hind ↦ by
    have hle := hind.measureReal_abs_sum_ge_le_two_mul_exp_bernstein_of_var_le
      (s := Finset.univ) (fun i _ ↦ hmeas i) (fun i _ ↦ hmean i) (fun i _ ↦ hb i)
      zero_lt_one (fun i _ ↦ hvar i) zero_le_one (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  exact ⟨μ, X, inferInstance, inferInstance, hmeas, hmean, hb, hvar, hnot, hsum_one, hlt_sum,
    hlt_avg⟩

end Witnesses

end ProbabilityTheory
