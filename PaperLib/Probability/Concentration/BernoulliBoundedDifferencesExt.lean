module

public import PaperLib.Probability.Concentration.BoundedDifferences
public import PaperLib.Probability.Percolation.BernoulliProduct

import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Tail

/-!
# Bernstein-Type Bounded-Differences Concentration on Bernoulli Product Spaces

This module establishes the Bernstein–McDiarmid exponential concentration inequality for bounded-
differences functionals $f \colon (\iota \to \mathrm{Bool}) \to \mathbb{R}$ on finite Bernoulli
product spaces carrying `ProbabilityTheory.bernoulliProdMeasure p` or homogeneous
`ProbabilityTheory.bernoulliHomMeasure ι p`.

When changing coordinate $i$ moves $f$ by at most $c_i \ge 0$ and each coordinate is
$\mathrm{Ber}(p_i)$, the single-coordinate centered conditional variance is bounded by
$p_i (1 - p_i) c_i^2$, whereas the conditional increment is bounded by $\max_i c_i$.
Coordinate peeling with Bernstein's exponential bound (`Real.exp_le_one_add_add_sq_div_of_le`)
yields the sharp variance-dependent sub-exponential MGF estimate and two-sided tail bound
\[
  \mathbb{P}\!\left[\bigl|f(X) - \mathbb{E}[f(X)]\bigr| \ge \varepsilon\right]
  \le 2 \exp\!\left(
    -\frac{\varepsilon^2}{2 \bigl(\sum_i c_i^2 p_i (1 - p_i) + b \varepsilon / 3\bigr)}
  \right)
\]
for all $\varepsilon \ge 0$ and $b \ge \max_i c_i$.

## Main declarations

* `ProbabilityTheory.HasBoundedDifferences.integral_exp_mul_sub_integral_le_bernstein`
* `ProbabilityTheory.HasBoundedDifferences.measureReal_sub_integral_ge_le_bernstein`
* `ProbabilityTheory.HasBoundedDifferences.measureReal_sub_integral_le_neg_le_bernstein`
* `ProbabilityTheory.HasBoundedDifferences.measureReal_abs_sub_integral_ge_le_bernstein`
* `ProbabilityTheory.HasBoundedDifferences.measureReal_abs_sub_integral_ge_le_bernoulliHom`
* `ProbabilityTheory.exists_nontrivial_bernoulliBoundedDifferences_bernstein_witness`
* `ProbabilityTheory.exists_bernoulliBoundedDifferences_without_linear_term_fails`
-/

public section

open MeasureTheory unitInterval
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### 1. Single-coordinate Bernoulli MGF and measurable-space helpers -/

section Helpers

private lemma measurable_of_fintype_bool {ι : Type*} [Finite ι]
    (f : (ι → Bool) → ℝ) : Measurable f := by
  have hpi : MeasurableSpace.pi (m := fun _ : ι ↦ (inferInstance : MeasurableSpace Bool)) = ⊤ :=
    measurableSpace_pi_bool_eq_top (ι := ι)
  rw [Measurable, hpi]
  exact measurable_from_top

private lemma integral_bernoulliMeasure_bool (p : unitInterval) (g : Bool → ℝ) :
    ∫ a, g a ∂bernoulliMeasure true false p = (p : ℝ) * g true + (1 - (p : ℝ)) * g false := by
  have hi : Integrable g (bernoulliMeasure true false p) := Integrable.of_finite
  rw [integral_fintype hi, Fintype.sum_bool, smul_eq_mul, smul_eq_mul]
  have hp1 : (bernoulliMeasure true false p).real {true} = (p : ℝ) := by
    rw [measureReal_def, bernoulliMeasure_apply_of_mem_of_notMem p
      (measurableSet_singleton true) rfl (by simp)]
    simp
  have hp0 : (bernoulliMeasure true false p).real {false} = 1 - (p : ℝ) := by
    rw [measureReal_def, bernoulliMeasure_apply_of_notMem_of_mem p
      (measurableSet_singleton false) (by simp) rfl]
    simp
  rw [hp1, hp0]

private lemma integral_exp_mul_sub_integral_bernoulliMeasure (p : unitInterval) {g : Bool → ℝ}
    {c b t : ℝ} (hc : |g true - g false| ≤ c) (hcb : c ≤ b) (ht : 0 ≤ t) (htb : t * b < 3) :
    ∫ a, Real.exp (t * (g a - ∫ a', g a' ∂bernoulliMeasure true false p))
        ∂bernoulliMeasure true false p ≤
      Real.exp (t ^ 2 * (c ^ 2 * (p : ℝ) * (1 - (p : ℝ))) / (2 * (1 - t * b / 3))) := by
  set m : ℝ := ∫ a', g a' ∂bernoulliMeasure true false p
  have hm_eq : m = (p : ℝ) * g true + (1 - (p : ℝ)) * g false :=
    integral_bernoulliMeasure_bool p g
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hc0 : 0 ≤ c := (abs_nonneg _).trans hc
  have hb0 : 0 ≤ b := hc0.trans hcb
  have hdiff_true : g true - m = (1 - (p : ℝ)) * (g true - g false) := by
    rw [hm_eq]; ring
  have hdiff_false : g false - m = -(p : ℝ) * (g true - g false) := by
    rw [hm_eq]; ring
  have hle_c : ∀ a : Bool, g a - m ≤ c := fun a ↦ by
    cases a
    · rw [hdiff_false]
      calc -(p : ℝ) * (g true - g false) ≤ |(p : ℝ) * (g true - g false)| := by
            simpa [neg_mul] using neg_le_abs ((p : ℝ) * (g true - g false))
        _ = (p : ℝ) * |g true - g false| := by rw [abs_mul, abs_of_nonneg hp0]
        _ ≤ 1 * c := mul_le_mul hp1 hc (abs_nonneg _) zero_le_one
        _ = c := one_mul c
    · rw [hdiff_true]
      calc (1 - (p : ℝ)) * (g true - g false) ≤ |(1 - (p : ℝ)) * (g true - g false)| :=
            le_abs_self _
        _ = (1 - (p : ℝ)) * |g true - g false| := by
            rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hp1)]
        _ ≤ 1 * c := mul_le_mul (by linarith) hc (abs_nonneg _) zero_le_one
        _ = c := one_mul c
  have hlin : ∫ a, (1 + t * (g a - m) +
      (t * (g a - m)) ^ 2 / (2 * (1 - t * b / 3))) ∂bernoulliMeasure true false p =
      1 + t ^ 2 * ((p : ℝ) * (1 - (p : ℝ)) * (g true - g false) ^ 2) /
        (2 * (1 - t * b / 3)) := by
    rw [integral_bernoulliMeasure_bool, hdiff_true, hdiff_false]
    ring
  have hpt : ∀ a : Bool, Real.exp (t * (g a - m)) ≤
      1 + t * (g a - m) + (t * (g a - m)) ^ 2 / (2 * (1 - t * b / 3)) := fun a ↦
    Real.exp_le_one_add_add_sq_div_of_le
      ((mul_le_mul_of_nonneg_left (hle_c a) ht).trans (mul_le_mul_of_nonneg_left hcb ht))
      (mul_nonneg ht hb0) htb
  have hIntL : Integrable (fun a ↦ Real.exp (t * (g a - m))) (bernoulliMeasure true false p) :=
    Integrable.of_finite
  have hIntR : Integrable (fun a ↦ 1 + t * (g a - m) +
      (t * (g a - m)) ^ 2 / (2 * (1 - t * b / 3))) (bernoulliMeasure true false p) :=
    Integrable.of_finite
  have hstep : ∫ a, Real.exp (t * (g a - m)) ∂bernoulliMeasure true false p ≤
      1 + t ^ 2 * ((p : ℝ) * (1 - (p : ℝ)) * (g true - g false) ^ 2) /
        (2 * (1 - t * b / 3)) :=
    (integral_mono hIntL hIntR hpt).trans_eq hlin
  have hsq : (g true - g false) ^ 2 ≤ c ^ 2 := by
    rw [← sq_abs (g true - g false)]
    exact pow_le_pow_left₀ (abs_nonneg _) hc 2
  have hden : 0 < 2 * (1 - t * b / 3) := by linarith
  have hp1p : 0 ≤ (p : ℝ) * (1 - (p : ℝ)) := mul_nonneg hp0 (sub_nonneg.mpr hp1)
  have hnum : t ^ 2 * ((p : ℝ) * (1 - (p : ℝ)) * (g true - g false) ^ 2) ≤
      t ^ 2 * (c ^ 2 * (p : ℝ) * (1 - (p : ℝ))) := by
    have hmul : (p : ℝ) * (1 - (p : ℝ)) * (g true - g false) ^ 2 ≤
        (p : ℝ) * (1 - (p : ℝ)) * c ^ 2 := mul_le_mul_of_nonneg_left hsq hp1p
    calc t ^ 2 * ((p : ℝ) * (1 - (p : ℝ)) * (g true - g false) ^ 2)
        ≤ t ^ 2 * ((p : ℝ) * (1 - (p : ℝ)) * c ^ 2) :=
          mul_le_mul_of_nonneg_left hmul (sq_nonneg t)
      _ = t ^ 2 * (c ^ 2 * (p : ℝ) * (1 - (p : ℝ))) := by ring
  have hvar : t ^ 2 * ((p : ℝ) * (1 - (p : ℝ)) * (g true - g false) ^ 2) / (2 * (1 - t * b / 3)) ≤
      t ^ 2 * (c ^ 2 * (p : ℝ) * (1 - (p : ℝ))) / (2 * (1 - t * b / 3)) :=
    div_le_div_of_nonneg_right hnum hden.le
  have hadd := hstep.trans (add_le_add_right hvar 1)
  rw [add_comm 1 _] at hadd
  exact hadd.trans (Real.add_one_le_exp _)

end Helpers

/-! ### 2. Bernstein MGF and Concentration Tails on Finite Bernoulli Products -/

section Peeling

private lemma piFinSuccAbove_zero_symm_same {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (a : α 0) (w : ∀ j : Fin n, α (Fin.succAbove 0 j)) :
    (MeasurableEquiv.piFinSuccAbove α 0).symm (a, w) 0 = a := by
  change (Fin.insertNthEquiv α 0 (a, w)) 0 = a
  rw [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]

private lemma piFinSuccAbove_zero_symm_succAbove {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (a : α 0) (w : ∀ j : Fin n, α (Fin.succAbove 0 j)) (k : Fin n) :
    (MeasurableEquiv.piFinSuccAbove α 0).symm (a, w) (Fin.succAbove 0 k) = w k := by
  change (Fin.insertNthEquiv α 0 (a, w)) (Fin.succAbove 0 k) = w k
  rw [Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove]

private lemma integral_exp_mul_centered_le_pi_fin_succ {n : ℕ} (p : Fin (n + 1) → unitInterval)
    {f : (Fin (n + 1) → Bool) → ℝ} {c : Fin (n + 1) → ℝ}
    (hbd : HasBoundedDifferences f c) {b t : ℝ} (hcb : ∀ i, c i ≤ b) (ht : 0 ≤ t)
    (htb : t * b < 3)
    (ih : ∀ {g : (Fin n → Bool) → ℝ},
      HasBoundedDifferences g (fun j ↦ c (Fin.succAbove 0 j)) →
      ∫ w, Real.exp (t * (g w - ∫ w', g w' ∂Measure.pi (fun j ↦
          bernoulliMeasure true false (p (Fin.succAbove 0 j)))))
          ∂Measure.pi (fun j ↦ bernoulliMeasure true false (p (Fin.succAbove 0 j))) ≤
        Real.exp (t ^ 2 * (∑ j : Fin n, c (Fin.succAbove 0 j) ^ 2 *
          (p (Fin.succAbove 0 j) : ℝ) * (1 - (p (Fin.succAbove 0 j) : ℝ))) /
          (2 * (1 - t * b / 3)))) :
    ∫ x, Real.exp (t * (f x - ∫ x', f x' ∂Measure.pi
        (fun i ↦ bernoulliMeasure true false (p i))))
        ∂Measure.pi (fun i ↦ bernoulliMeasure true false (p i)) ≤
      Real.exp (t ^ 2 * (∑ i : Fin (n + 1), c i ^ 2 * (p i : ℝ) * (1 - (p i : ℝ))) /
        (2 * (1 - t * b / 3))) := by
  set α : Fin (n + 1) → Type := fun _ ↦ Bool
  set μ : ∀ i, Measure (α i) := fun i ↦ bernoulliMeasure true false (p i)
  set e := MeasurableEquiv.piFinSuccAbove α 0
  set μ' : ∀ j : Fin n, Measure (α (Fin.succAbove 0 j)) := fun j ↦ μ (Fin.succAbove 0 j)
  set π' := Measure.pi μ'
  set M : ℝ := ∫ x', f x' ∂Measure.pi μ with hM_def
  set g : (Fin n → Bool) → ℝ := fun w ↦ ∫ a, f (e.symm (a, w)) ∂μ 0 with hg_def
  have hf_int : Integrable f (Measure.pi μ) := Integrable.of_finite
  have hf_prod_int : Integrable (fun q ↦ f (e.symm q)) ((μ 0).prod π') :=
    TauCeti.integrable_pi_succ μ hf_int
  have hsec_int : ∀ w : Fin n → Bool,
      Integrable (fun a : Bool ↦ f (e.symm (a, w))) (μ 0) := fun _ ↦ Integrable.of_finite
  have hgf : M = ∫ w, g w ∂π' := by
    rw [hM_def, TauCeti.integral_pi_succ μ f, integral_prod_symm _ hf_prod_int]
  have hg_bd : HasBoundedDifferences g (fun j ↦ c (Fin.succAbove 0 j)) := by
    rw [hasBoundedDifferences_iff]
    intro j w w' hww'
    have hpt : ∀ a : Bool, |f (e.symm (a, w)) - f (e.symm (a, w'))| ≤
        c (Fin.succAbove 0 j) := by
      intro a
      refine (hasBoundedDifferences_iff.mp hbd) (Fin.succAbove 0 j)
        (e.symm (a, w)) (e.symm (a, w')) fun l hl ↦ ?_
      rcases eq_or_ne l 0 with rfl | hl0
      · simp only [e, piFinSuccAbove_zero_symm_same]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hl0
        have hkj : k ≠ j := fun h ↦ hl (congrArg (Fin.succAbove 0) h)
        simp only [e, piFinSuccAbove_zero_symm_succAbove]
        exact hww' k hkj
    rw [hg_def, ← integral_sub (hsec_int w) (hsec_int w')]
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const
        (ae_of_all (μ 0) fun a ↦ (Real.norm_eq_abs _).trans_le (hpt a))
  have hslice : ∀ w : Fin n → Bool,
      ∫ a, Real.exp (t * (f (e.symm (a, w)) - g w)) ∂μ 0 ≤
        Real.exp (t ^ 2 * (c 0 ^ 2 * (p 0 : ℝ) * (1 - (p 0 : ℝ))) /
          (2 * (1 - t * b / 3))) := by
    intro w
    refine integral_exp_mul_sub_integral_bernoulliMeasure (p 0) ?_ (hcb 0) ht htb
    refine (hasBoundedDifferences_iff.mp hbd) 0 (e.symm (true, w)) (e.symm (false, w))
      fun l hl ↦ ?_
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hl
    simp only [e, piFinSuccAbove_zero_symm_succAbove]
  have hpoint : ∀ w, ∫ a, Real.exp (t * (f (e.symm (a, w)) - M)) ∂μ 0 ≤
      Real.exp (t ^ 2 * (c 0 ^ 2 * (p 0 : ℝ) * (1 - (p 0 : ℝ))) /
        (2 * (1 - t * b / 3))) * Real.exp (t * (g w - M)) := by
    intro w
    have hsplit : (fun a ↦ Real.exp (t * (f (e.symm (a, w)) - M))) =
        fun a ↦ Real.exp (t * (f (e.symm (a, w)) - g w)) * Real.exp (t * (g w - M)) := by
      funext a
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hsplit, integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hslice w) (Real.exp_nonneg _)
  have hexp_prod_int : Integrable (fun q ↦ Real.exp (t * (f (e.symm q) - M))) ((μ 0).prod π') :=
    Integrable.of_finite
  have hL_int : Integrable (fun w ↦ ∫ a, Real.exp (t * (f (e.symm (a, w)) - M)) ∂μ 0) π' :=
    Integrable.of_finite
  have hR_int : Integrable (fun w ↦ Real.exp (t ^ 2 * (c 0 ^ 2 * (p 0 : ℝ) * (1 - (p 0 : ℝ))) /
      (2 * (1 - t * b / 3))) * Real.exp (t * (g w - M))) π' := Integrable.of_finite
  rw [TauCeti.integral_pi_succ μ (fun x ↦ Real.exp (t * (f x - M))),
    integral_prod_symm _ hexp_prod_int]
  calc
    ∫ w, ∫ a, Real.exp (t * (f (e.symm (a, w)) - M)) ∂μ 0 ∂π'
      ≤ ∫ w, Real.exp (t ^ 2 * (c 0 ^ 2 * (p 0 : ℝ) * (1 - (p 0 : ℝ))) /
          (2 * (1 - t * b / 3))) * Real.exp (t * (g w - M)) ∂π' :=
        integral_mono hL_int hR_int hpoint
    _ = Real.exp (t ^ 2 * (c 0 ^ 2 * (p 0 : ℝ) * (1 - (p 0 : ℝ))) /
          (2 * (1 - t * b / 3))) * ∫ w, Real.exp (t * (g w - M)) ∂π' :=
        integral_const_mul _ _
    _ ≤ Real.exp (t ^ 2 * (c 0 ^ 2 * (p 0 : ℝ) * (1 - (p 0 : ℝ))) /
          (2 * (1 - t * b / 3))) *
        Real.exp (t ^ 2 * (∑ j : Fin n, c (Fin.succAbove 0 j) ^ 2 *
          (p (Fin.succAbove 0 j) : ℝ) * (1 - (p (Fin.succAbove 0 j) : ℝ))) /
          (2 * (1 - t * b / 3))) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        rw [hgf]
        exact ih hg_bd
    _ = Real.exp (t ^ 2 * (∑ i : Fin (n + 1), c i ^ 2 * (p i : ℝ) * (1 - (p i : ℝ))) /
          (2 * (1 - t * b / 3))) := by
        rw [← Real.exp_add]
        congr 1
        rw [Fin.sum_univ_succAbove (fun i ↦ c i ^ 2 * (p i : ℝ) * (1 - (p i : ℝ))) 0]
        ring

private lemma integral_exp_mul_centered_le_pi_fin :
    ∀ {n : ℕ} (p : Fin n → unitInterval) {f : (Fin n → Bool) → ℝ} {c : Fin n → ℝ},
      HasBoundedDifferences f c → ∀ {b t : ℝ}, (∀ i, c i ≤ b) → 0 ≤ t → t * b < 3 →
      ∫ x, Real.exp (t * (f x - ∫ x', f x' ∂Measure.pi
          (fun i ↦ bernoulliMeasure true false (p i))))
          ∂Measure.pi (fun i ↦ bernoulliMeasure true false (p i)) ≤
        Real.exp (t ^ 2 * (∑ i : Fin n, c i ^ 2 * (p i : ℝ) * (1 - (p i : ℝ))) /
          (2 * (1 - t * b / 3)))
  | 0, p, f, _, _, _, t, _, _, _ => by
      have hconst : ∀ x y : Fin 0 → Bool, f x = f y := fun x y ↦ by rw [Subsingleton.elim x y]
      have hInt : ∀ x : Fin 0 → Bool,
          (∫ x', f x' ∂Measure.pi (fun i ↦ bernoulliMeasure true false (p i))) = f x := fun x ↦ by
        have hfun : (fun x' ↦ f x') = fun _ ↦ f x := funext fun y ↦ hconst y x
        rw [hfun]; simp
      have hone : (fun x : Fin 0 → Bool ↦ Real.exp (t * (f x - ∫ x', f x' ∂Measure.pi
          (fun i ↦ bernoulliMeasure true false (p i))))) = fun _ ↦ 1 := by
        funext x; rw [hInt x]; simp
      rw [hone]; simp
  | n + 1, p, f, c, hbd, b, t, hcb, ht, htb =>
      integral_exp_mul_centered_le_pi_fin_succ p hbd hcb ht htb fun {g} hg_bd ↦
        integral_exp_mul_centered_le_pi_fin (fun j ↦ p (Fin.succAbove 0 j)) hg_bd
          (fun j ↦ hcb (Fin.succAbove 0 j)) ht htb

end Peeling

section MainTheorems

variable {ι : Type*} [Fintype ι]

/-- **Bernstein-type moment-generating function bound** for bounded-differences observables on a
finite Bernoulli product space `bernoulliProdMeasure p`: if `HasBoundedDifferences f c` and
`c i ≤ b` for all `i`, then for `0 ≤ t` with `t * b < 3`,
`∫ ω, exp (t * (f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p)) ∂bernoulliProdMeasure p ≤`
`exp (t ^ 2 * (∑ i, c i ^ 2 * p i * (1 - p i)) / (2 * (1 - t * b / 3)))`. -/
theorem HasBoundedDifferences.integral_exp_mul_sub_integral_le_bernstein
    (p : ι → unitInterval) {f : (ι → Bool) → ℝ} {c : ι → ℝ} (hbd : HasBoundedDifferences f c)
    {b t : ℝ} (hcb : ∀ i, c i ≤ b) (ht : 0 ≤ t) (htb : t * b < 3) :
    ∫ ω, Real.exp (t * (f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p)) ∂bernoulliProdMeasure p ≤
      Real.exp (t ^ 2 * (∑ i, c i ^ 2 * (p i : ℝ) * (1 - (p i : ℝ))) /
        (2 * (1 - t * b / 3))) := by
  rw [bernoulliProdMeasure_eq_pi]
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let φ := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ Bool) e
  have mp : MeasurePreserving φ
      (Measure.pi fun k ↦ bernoulliMeasure true false (p (e k)))
      (Measure.pi fun i ↦ bernoulliMeasure true false (p i)) :=
    measurePreserving_piCongrLeft (fun i ↦ bernoulliMeasure true false (p i)) e
  have hbd_fin : HasBoundedDifferences (fun w ↦ f (φ w)) (fun k ↦ c (e k)) :=
    hbd.comp_measurableEquiv_piCongrLeft e
  have key := integral_exp_mul_centered_le_pi_fin (fun k ↦ p (e k)) hbd_fin
    (fun k ↦ hcb (e k)) ht htb
  have hI : (∫ x', f x' ∂Measure.pi fun i ↦ bernoulliMeasure true false (p i)) =
      ∫ w', f (φ w') ∂Measure.pi fun k ↦ bernoulliMeasure true false (p (e k)) :=
    (mp.integral_comp' f).symm
  have hOuter :
      (∫ x, Real.exp (t * (f x - ∫ x', f x' ∂Measure.pi fun i ↦
          bernoulliMeasure true false (p i))) ∂Measure.pi fun i ↦
          bernoulliMeasure true false (p i)) =
        ∫ w, Real.exp (t * (f (φ w) - ∫ x', f x' ∂Measure.pi fun i ↦
          bernoulliMeasure true false (p i)))
          ∂Measure.pi fun k ↦ bernoulliMeasure true false (p (e k)) :=
    (mp.integral_comp' (fun x ↦ Real.exp (t * (f x - ∫ x', f x' ∂Measure.pi
      fun i ↦ bernoulliMeasure true false (p i))))).symm
  rw [hOuter, hI]
  rwa [e.sum_comp (fun i ↦ c i ^ 2 * (p i : ℝ) * (1 - (p i : ℝ)))] at key

private lemma measureReal_sub_integral_ge_le_of_sum_var_eq_zero
    (p : ι → unitInterval) {f : (ι → Bool) → ℝ} {c : ι → ℝ} (hbd : HasBoundedDifferences f c)
    (hV0 : ∑ i, c i ^ 2 * (p i : ℝ) * (1 - (p i : ℝ)) = 0) {ε : ℝ} (hε : 0 < ε) :
    (bernoulliProdMeasure p).real {ω | ε ≤ f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p} = 0 := by
  classical
  have hterm0 : ∀ i, c i ^ 2 * (p i : ℝ) * (1 - (p i : ℝ)) = 0 :=
    fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (p j).2.1) (sub_nonneg.mpr (p j).2.2))).mp hV0 i
        (Finset.mem_univ i)
  let ω₀ : ι → Bool := fun i ↦ decide ((p i : ℝ) = 1)
  have hdiff_zero : ∀ ω : ι → Bool,
      (bernoulliProdMeasure p).real {ω} ≠ 0 → f ω = f ω₀ := by
    intro ω hpos
    rw [bernoulliProdMeasure_real_singleton] at hpos
    have hfac : ∀ i, (if ω i then (p i : ℝ) else 1 - (p i : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hpos |> fun h i ↦ h i (Finset.mem_univ i)
    have hci : ∀ i, ω i ≠ ω₀ i → c i = 0 := by
      intro i hne
      have hi := hterm0 i
      rcases mul_eq_zero.mp hi with hcp | h1p
      · rcases mul_eq_zero.mp hcp with hc2 | hp0
        · exact sq_eq_zero_iff.mp hc2
        · have hfalse : ω i = false := by
            by_contra ht
            have hwt : ω i = true := Bool.eq_true_of_not_eq_false ht
            simpa [hwt, hp0] using hfac i
          have h0false : ω₀ i = false := decide_eq_false (by linarith)
          exact absurd (hfalse.trans h0false.symm) hne
      · have hp1 : (p i : ℝ) = 1 := by linarith
        have htrue : ω i = true := by
          by_contra hf
          have hwf : ω i = false := Bool.eq_false_of_not_eq_true hf
          simpa [hwf, hp1] using hfac i
        have h0true : ω₀ i = true := decide_eq_true hp1
        exact absurd (htrue.trans h0true.symm) hne
    have hf_le : |f ω - f ω₀| ≤ 0 := by
      have hsum : ∑ i, (if ω i = ω₀ i then (0 : ℝ) else c i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          by_cases heq : ω i = ω₀ i <;> simp [heq, hci i]
      calc |f ω - f ω₀| ≤ ∑ i, (if ω i = ω₀ i then (0 : ℝ) else c i) := by
            have step : ∀ (s : Finset ι) (x y : ι → Bool),
                (∀ i ∉ s, x i = y i) → |f x - f y| ≤ ∑ i ∈ s, c i := by
              intro s
              induction s using Finset.induction with
              | empty =>
                intro x y hxy
                have : x = y := funext fun i ↦ hxy i (Finset.notMem_empty i)
                subst this; simp
              | insert a t ha ih =>
                intro x y hxy
                let z : ι → Bool := fun j ↦ if j = a then y a else x j
                have hzx : ∀ j, j ≠ a → z j = x j := fun j hj ↦ by simp [z, hj]
                have hzy : ∀ j ∉ t, z j = y j := fun j hj ↦ by
                  by_cases hja : j = a
                  · subst hja; simp [z]
                  · simp [z, hja, hxy j (by simp [Finset.mem_insert, hja, hj])]
                calc |f x - f y| ≤ |f x - f z| + |f z - f y| := abs_sub_le _ _ _
                  _ ≤ c a + ∑ i ∈ t, c i := add_le_add
                      ((hasBoundedDifferences_iff.mp hbd) a x z fun j hj ↦ (hzx j hj).symm)
                      (ih z y hzy)
                  _ = ∑ i ∈ insert a t, c i := (Finset.sum_insert ha).symm
            have hsub := step (Finset.univ.filter fun i ↦ ω i ≠ ω₀ i) ω ω₀ (fun i hi ↦ by
              simpa [Finset.mem_filter] using hi)
            refine hsub.trans_eq ?_
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases heq : ω i = ω₀ i <;> simp [heq]
        _ = 0 := hsum
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hf_le (abs_nonneg _)))
  have hnull : bernoulliProdMeasure p {ω | f ω ≠ f ω₀} = 0 := by
    let S : Set (ι → Bool) := {ω | f ω ≠ f ω₀}
    have hS : S = ⋃ ω ∈ S.toFinset, ({ω} : Set (ι → Bool)) := by ext ω; simp [S]
    have hreal : (bernoulliProdMeasure p).real S = 0 := by
      rw [hS, measureReal_biUnion_finset (fun a _ b _ h ↦ Set.disjoint_singleton.mpr h)
        (fun _ _ ↦ measurableSet_singleton _)]
      refine Finset.sum_eq_zero fun ω hω ↦ ?_
      rw [Set.mem_toFinset] at hω
      by_contra hne
      exact hω (hdiff_zero ω hne)
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hreal
  have hae : f =ᵐ[bernoulliProdMeasure p] fun _ ↦ f ω₀ := ae_iff.mpr hnull
  have hint : ∫ ω', f ω' ∂bernoulliProdMeasure p = f ω₀ :=
    (integral_congr_ae hae).trans (by simp)
  rw [hint]
  have hsub : {ω : ι → Bool | ε ≤ f ω - f ω₀} ⊆ {ω : ι → Bool | f ω ≠ f ω₀} := by
    intro ω hω heq
    rw [Set.mem_ofPred_eq] at hω
    rw [heq, sub_self] at hω
    linarith
  have hzero : bernoulliProdMeasure p {ω : ι → Bool | ε ≤ f ω - f ω₀} = 0 :=
    measure_mono_null hsub hnull
  simp [measureReal_def, hzero]

private lemma measureReal_sub_integral_ge_le_bernstein_of_pos_b
    (p : ι → unitInterval) {f : (ι → Bool) → ℝ} {c : ι → ℝ} (hbd : HasBoundedDifferences f c)
    {b ε : ℝ} (hb : 0 < b) (hcb : ∀ i, c i ≤ b) (hε : 0 ≤ ε) :
    (bernoulliProdMeasure p).real {ω | ε ≤ f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p} ≤
      Real.exp (-ε ^ 2 / (2 * (∑ i, c i ^ 2 * (p i : ℝ) * (1 - (p i : ℝ)) + b * ε / 3))) := by
  set V : ℝ := ∑ i, c i ^ 2 * (p i : ℝ) * (1 - (p i : ℝ))
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (sq_nonneg _) (p i).2.1) (sub_nonneg.mpr (p i).2.2)
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · simp only [zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq MeasureTheory.probReal_univ
  · rcases eq_or_lt_of_le hV0 with hV_eq | hV_pos
    · rw [measureReal_sub_integral_ge_le_of_sum_var_eq_zero p hbd hV_eq.symm hε_pos]
      exact (Real.exp_pos _).le
    · have hden_pos : 0 < V + b * ε / 3 := by positivity
      set lam : ℝ := ε / (V + b * ε / 3)
      have hlam0 : 0 ≤ lam := div_nonneg hε_pos.le hden_pos.le
      have hlam_b : lam * b < 3 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
        linarith
      have hmgf := hbd.integral_exp_mul_sub_integral_le_bernstein p hcb hlam0 hlam_b
      set m : ℝ := ∫ ω', f ω' ∂bernoulliProdMeasure p
      have hexp_int : Integrable (fun ω ↦ Real.exp (lam * (f ω - m))) (bernoulliProdMeasure p) :=
        Integrable.of_finite
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ (Real.exp_pos _).le)
        hexp_int (Real.exp (lam * ε))
      have hsub : {ω : ι → Bool | ε ≤ f ω - m} ⊆
          {ω : ι → Bool | Real.exp (lam * ε) ≤ Real.exp (lam * (f ω - m))} :=
        fun ω hω ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hlam0)
      have hmeas_le : Real.exp (lam * ε) * (bernoulliProdMeasure p).real {ω | ε ≤ f ω - m} ≤
          Real.exp (lam ^ 2 * V / (2 * (1 - lam * b / 3))) := by
        calc Real.exp (lam * ε) * (bernoulliProdMeasure p).real {ω | ε ≤ f ω - m}
            ≤ Real.exp (lam * ε) * (bernoulliProdMeasure p).real
                {ω | Real.exp (lam * ε) ≤ Real.exp (lam * (f ω - m))} :=
              mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_nonneg _)
          _ ≤ ∫ ω, Real.exp (lam * (f ω - m)) ∂bernoulliProdMeasure p := hmarkov
          _ ≤ Real.exp (lam ^ 2 * V / (2 * (1 - lam * b / 3))) := hmgf
      have hdiv_le : (bernoulliProdMeasure p).real {ω | ε ≤ f ω - m} ≤
          Real.exp (lam ^ 2 * V / (2 * (1 - lam * b / 3)) - lam * ε) := by
        rw [Real.exp_sub, div_eq_mul_inv, mul_comm _ (Real.exp (lam * ε))⁻¹]
        rw [← mul_le_mul_iff_left₀ (Real.exp_pos (lam * ε)), mul_comm _ (Real.exp (lam * ε))]
        refine hmeas_le.trans_eq ?_
        rw [mul_comm _ (Real.exp (lam * ε)), ← mul_assoc,
          mul_inv_cancel₀ (Real.exp_ne_zero _), one_mul]
      refine hdiv_le.trans_eq ?_
      congr 1
      have h1 : 1 - lam * b / 3 = V / (V + b * ε / 3) := by
        dsimp [lam]; field_simp [hden_pos.ne']; ring
      rw [h1]
      dsimp [lam]
      field_simp [hV_pos.ne', hden_pos.ne']
      ring

/-- **One-sided upper Bernstein bounded-differences tail bound** on finite Bernoulli product
spaces: for every `ε ≥ 0` and `b ≥ 0` with `∀ i, c i ≤ b`,
`(bernoulliProdMeasure p).real {ω | ε ≤ f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p} ≤`
`exp (-ε ^ 2 / (2 * (∑ i, c i ^ 2 * p i * (1 - p i) + b * ε / 3)))`. -/
theorem HasBoundedDifferences.measureReal_sub_integral_ge_le_bernstein
    (p : ι → unitInterval) {f : (ι → Bool) → ℝ} {c : ι → ℝ} (hbd : HasBoundedDifferences f c)
    {b ε : ℝ} (hb0 : 0 ≤ b) (hcb : ∀ i, c i ≤ b) (hε : 0 ≤ ε) :
    (bernoulliProdMeasure p).real {ω | ε ≤ f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p} ≤
      Real.exp (-ε ^ 2 / (2 * (∑ i, c i ^ 2 * (p i : ℝ) * (1 - (p i : ℝ)) + b * ε / 3))) := by
  rcases eq_or_lt_of_le hb0 with rfl | hb_pos
  · rcases eq_or_lt_of_le hε with rfl | hε_pos
    · simp only [zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq MeasureTheory.probReal_univ
    · have hc_nonpos : ∀ i, c i ≤ 0 := fun i ↦ hcb i
      have hconst : ∀ ω ω' : ι → Bool, f ω = f ω' := fun ω ω' ↦ by
        have h := hbd.abs_sub_le_sum ω ω'
        have hsum : ∑ i, c i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hc_nonpos i
        have habs : |f ω - f ω'| = 0 := le_antisymm (h.trans hsum) (abs_nonneg _)
        exact sub_eq_zero.mp (abs_eq_zero.mp habs)
      have hInt : (∫ ω', f ω' ∂bernoulliProdMeasure p) =
          f (fun _ ↦ false) := by
        have hf_eq : f = fun _ ↦ f (fun _ ↦ false) := funext fun ω ↦ hconst ω _
        rw [hf_eq]
        simp
      have hempty : {ω : ι → Bool | ε ≤ f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        rw [hInt, hconst ω (fun _ ↦ false), sub_self]
        exact hε_pos
      rw [hempty, measureReal_empty]
      exact (Real.exp_pos _).le
  · exact measureReal_sub_integral_ge_le_bernstein_of_pos_b p hbd hb_pos hcb hε

/-- **One-sided lower Bernstein bounded-differences tail bound** on finite Bernoulli product
spaces: for every `ε ≥ 0` and `b ≥ 0` with `∀ i, c i ≤ b`,
`(bernoulliProdMeasure p).real {ω | f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p ≤ -ε} ≤`
`exp (-ε ^ 2 / (2 * (∑ i, c i ^ 2 * p i * (1 - p i) + b * ε / 3)))`. -/
theorem HasBoundedDifferences.measureReal_sub_integral_le_neg_le_bernstein
    (p : ι → unitInterval) {f : (ι → Bool) → ℝ} {c : ι → ℝ} (hbd : HasBoundedDifferences f c)
    {b ε : ℝ} (hb0 : 0 ≤ b) (hcb : ∀ i, c i ≤ b) (hε : 0 ≤ ε) :
    (bernoulliProdMeasure p).real {ω | f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p ≤ -ε} ≤
      Real.exp (-ε ^ 2 / (2 * (∑ i, c i ^ 2 * (p i : ℝ) * (1 - (p i : ℝ)) + b * ε / 3))) := by
  have hset : {ω : ι → Bool | f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p ≤ -ε} =
      {ω : ι → Bool | ε ≤ (-f ω) - ∫ ω', (-f ω') ∂bernoulliProdMeasure p} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, integral_neg]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact hbd.neg.measureReal_sub_integral_ge_le_bernstein p hb0 hcb hε

/-- **Two-sided Bernstein bounded-differences concentration inequality** on finite Bernoulli
product spaces: for every `ε ≥ 0` and `b ≥ 0` with `∀ i, c i ≤ b`,
`(bernoulliProdMeasure p).real {ω | ε ≤ |f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p|} ≤`
`2 * exp (-ε ^ 2 / (2 * (∑ i, c i ^ 2 * p i * (1 - p i) + b * ε / 3)))`. -/
theorem HasBoundedDifferences.measureReal_abs_sub_integral_ge_le_bernstein
    (p : ι → unitInterval) {f : (ι → Bool) → ℝ} {c : ι → ℝ} (hbd : HasBoundedDifferences f c)
    {b ε : ℝ} (hb0 : 0 ≤ b) (hcb : ∀ i, c i ≤ b) (hε : 0 ≤ ε) :
    (bernoulliProdMeasure p).real {ω | ε ≤ |f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * (∑ i, c i ^ 2 * (p i : ℝ) * (1 - (p i : ℝ)) + b * ε / 3))) := by
  have hupper := hbd.measureReal_sub_integral_ge_le_bernstein p hb0 hcb hε
  have hlower := hbd.measureReal_sub_integral_le_neg_le_bernstein p hb0 hcb hε
  have hset : {ω : ι → Bool | ε ≤ -(f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p)} =
      {ω : ι → Bool | f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p ≤ -ε} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  calc
    (bernoulliProdMeasure p).real {ω | ε ≤ |f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p|}
      ≤ (bernoulliProdMeasure p).real {ω | ε ≤ f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p} +
          (bernoulliProdMeasure p).real {ω | ε ≤ -(f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p)} :=
        TauCeti.measureReal_le_abs_le_add
    _ = (bernoulliProdMeasure p).real {ω | ε ≤ f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p} +
          (bernoulliProdMeasure p).real {ω | f ω - ∫ ω', f ω' ∂bernoulliProdMeasure p ≤ -ε} := by
        rw [hset]
    _ ≤ Real.exp (-ε ^ 2 / (2 * (∑ i, c i ^ 2 * (p i : ℝ) * (1 - (p i : ℝ)) + b * ε / 3))) +
          Real.exp (-ε ^ 2 /
            (2 * (∑ i, c i ^ 2 * (p i : ℝ) * (1 - (p i : ℝ)) + b * ε / 3))) :=
        add_le_add hupper hlower
    _ = 2 * Real.exp (-ε ^ 2 /
          (2 * (∑ i, c i ^ 2 * (p i : ℝ) * (1 - (p i : ℝ)) + b * ε / 3))) := by ring

/-- **Homogeneous Bernoulli Bernstein bounded-differences inequality**: for
`bernoulliHomMeasure ι p` and a uniform coordinate bound `K ≥ 0`
(`HasBoundedDifferences f (fun _ ↦ K)`), for every `ε ≥ 0`,
`(bernoulliHomMeasure ι p).real {ω | ε ≤ |f ω - ∫ ω', f ω' ∂bernoulliHomMeasure ι p|} ≤`
`2 * exp (-ε ^ 2 / (2 * (K ^ 2 * (Fintype.card ι : ℝ) * p + K * ε / 3)))`. -/
theorem HasBoundedDifferences.measureReal_abs_sub_integral_ge_le_bernoulliHom
    (p : unitInterval) {f : (ι → Bool) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hbd : HasBoundedDifferences f (fun _ ↦ K)) {ε : ℝ} (hε : 0 ≤ ε) :
    (bernoulliHomMeasure ι p).real {ω | ε ≤ |f ω - ∫ ω', f ω' ∂bernoulliHomMeasure ι p|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * (K ^ 2 * (Fintype.card ι : ℝ) * (p : ℝ) + K * ε / 3))) := by
  rw [bernoulliHomMeasure_def]
  refine (hbd.measureReal_abs_sub_integral_ge_le_bernstein
    (fun _ ↦ p) hK (fun _ ↦ le_rfl) hε).trans ?_
  have hsum_nonneg : 0 ≤ ∑ _i : ι, K ^ 2 * (p : ℝ) * (1 - (p : ℝ)) :=
    Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) p.2.1) (sub_nonneg.mpr p.2.2)
  have hsum : ∑ _i : ι, K ^ 2 * (p : ℝ) * (1 - (p : ℝ)) ≤
      K ^ 2 * (Fintype.card ι : ℝ) * (p : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hmul : K ^ 2 * (p : ℝ) * (1 - (p : ℝ)) ≤ K ^ 2 * (p : ℝ) := by
      calc K ^ 2 * (p : ℝ) * (1 - (p : ℝ)) ≤ K ^ 2 * (p : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (by linarith [p.2.1]) (mul_nonneg (sq_nonneg _) p.2.1)
        _ = K ^ 2 * (p : ℝ) := mul_one _
    calc (Fintype.card ι : ℝ) * (K ^ 2 * (p : ℝ) * (1 - (p : ℝ)))
        ≤ (Fintype.card ι : ℝ) * (K ^ 2 * (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)
      _ = K ^ 2 * (Fintype.card ι : ℝ) * (p : ℝ) := by ring
  gcongr 2 * Real.exp ?_
  have hKε0 : 0 ≤ K * ε / 3 := by positivity
  rcases eq_or_lt_of_le (add_nonneg hsum_nonneg hKε0) with h0 | hpos
  · have h2 : K * ε / 3 = 0 := by linarith
    have hKε : K = 0 ∨ ε = 0 := by
      rcases mul_eq_zero.mp (by linarith : K * ε = 0) with rfl | rfl <;> simp
    rcases hKε with rfl | rfl
    · simp
    · simp
  · have hden1 : 0 < 2 * (∑ _i : ι, K ^ 2 * (p : ℝ) * (1 - (p : ℝ)) + K * ε / 3) := by linarith
    have hden2 : 0 < 2 * (K ^ 2 * (Fintype.card ι : ℝ) * (p : ℝ) + K * ε / 3) := by linarith
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hden1 (by linarith)

end MainTheorems

/-! ### 3. Nontriviality and Sharpness Witnesses -/

section Witnesses

/-- Nontrivial witness for `HasBoundedDifferences.measureReal_abs_sub_integral_ge_le_bernoulliHom`
on `Fin 2 → Bool` with parameter `p = 1 / 2` and non-constant Hamming weight observable. -/
theorem exists_nontrivial_bernoulliBoundedDifferences_bernstein_witness :
    ∃ (p : unitInterval) (f : (Fin 2 → Bool) → ℝ),
      (∃ x x', f x ≠ f x') ∧
      HasBoundedDifferences f (fun _ ↦ (1 : ℝ)) ∧
      (bernoulliHomMeasure (Fin 2) p).real
          {ω | (1 : ℝ) ≤ |f ω - ∫ ω', f ω' ∂bernoulliHomMeasure (Fin 2) p|} ≤
        2 * Real.exp (-(1 : ℝ) ^ 2 / (2 * ((1 : ℝ) ^ 2 * (2 : ℝ) * (p : ℝ) + 1 * 1 / 3))) := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let f : (Fin 2 → Bool) → ℝ := fun ω ↦ (if ω 0 then 1 else 0) + (if ω 1 then 1 else 0)
  have hne : ∃ x x', f x ≠ f x' :=
    ⟨fun _ ↦ false, fun _ ↦ true, by simp [f]; norm_num⟩
  have hbd : HasBoundedDifferences f (fun _ ↦ (1 : ℝ)) := by
    rw [hasBoundedDifferences_iff]
    intro i x x' hxx'
    fin_cases i
    · have h1 : x 1 = x' 1 := hxx' 1 (by decide)
      cases h0 : x 0 <;> cases h0' : x' 0 <;> simp [f, h1, h0, h0']
    · have h0 : x 0 = x' 0 := hxx' 0 (by decide)
      cases h1 : x 1 <;> cases h1' : x' 1 <;> simp [f, h0, h1, h1']
  refine ⟨p, f, hne, hbd, ?_⟩
  simpa using hbd.measureReal_abs_sub_integral_ge_le_bernoulliHom p zero_le_one zero_le_one

/-- Necessity of the linear Bernstein term `K * ε / 3` in the denominator: on `Fin 1 → Bool` with
`p = 1 / 10`, `f x = if x 0 then 1 else 0`, `K = 1`, and `ε = 9 / 10`, the hypotheses of
`HasBoundedDifferences` hold with constant `1`, yet dropping `K * ε / 3` yields the false bound
`1 / 10 ≤ 2 * exp (- (9 / 10)^2 / (2 * 1^2 * 1 * (1 / 10)))`. -/
theorem exists_bernoulliBoundedDifferences_without_linear_term_fails :
    ∃ (p : unitInterval) (f : (Fin 1 → Bool) → ℝ) (ε : ℝ),
      0 ≤ ε ∧
      HasBoundedDifferences f (fun _ ↦ (1 : ℝ)) ∧
      2 * Real.exp (-ε ^ 2 / (2 * (1 : ℝ) ^ 2 * (1 : ℝ) * (p : ℝ))) <
        (bernoulliHomMeasure (Fin 1) p).real
          {ω | ε ≤ |f ω - ∫ ω', f ω' ∂bernoulliHomMeasure (Fin 1) p|} := by
  let p : unitInterval := ⟨1 / 10, by norm_num, by norm_num⟩
  let f : (Fin 1 → Bool) → ℝ := fun ω ↦ if ω 0 then 1 else 0
  let ε : ℝ := 9 / 10
  have hbd : HasBoundedDifferences f (fun _ ↦ (1 : ℝ)) := by
    rw [hasBoundedDifferences_iff]
    intro i x x' _
    cases h0 : x 0 <;> cases h0' : x' 0 <;> simp [f, h0, h0']
  have hint : ∫ ω', f ω' ∂bernoulliHomMeasure (Fin 1) p = 1 / 10 := by
    rw [bernoulliHomMeasure_def, integral_bernoulliProdMeasure_fintype, tsum_fintype]
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _
      (fun b ↦ (if b then (p : ℝ) else 1 - (p : ℝ)) * (if b then 1 else 0))
      (fun ω ↦ by simp [f])]
    simp [p]
  have hev : {ω : Fin 1 → Bool | ε ≤ |f ω - ∫ ω', f ω' ∂bernoulliHomMeasure (Fin 1) p|} =
      {fun _ ↦ true} := by
    rw [hint]
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      ext i
      fin_cases i
      by_cases h0 : ω 0
      · exact h0
      · simp [f, h0, ε] at h
        norm_num at h
    · rintro rfl
      simp [f, ε]
      norm_num
  have hmeas : (bernoulliHomMeasure (Fin 1) p).real
      {ω | ε ≤ |f ω - ∫ ω', f ω' ∂bernoulliHomMeasure (Fin 1) p|} = 1 / 10 := by
    rw [hev, bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton]
    simp [p]
  have hexp : 2 * Real.exp (-ε ^ 2 / (2 * (1 : ℝ) ^ 2 * (1 : ℝ) * (p : ℝ))) < 1 / 10 := by
    have hpow : -ε ^ 2 / (2 * (1 : ℝ) ^ 2 * (1 : ℝ) * (p : ℝ)) = -(81 / 20 : ℝ) := by
      simp [ε, p]; norm_num
    rw [hpow, Real.exp_neg]
    have h4 : (20 : ℝ) < Real.exp 4 := by
      have h1b : (5 / 2 : ℝ) < Real.exp 1 := by
        have ht := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at ht
        norm_num at ht
        linarith
      have hsq : ((5 / 2 : ℝ) ^ 4) < (Real.exp 1) ^ 4 := by gcongr
      have hexp4 : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hlt : Real.exp 4 ≤ Real.exp (81 / 20 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
    have h20 : (20 : ℝ) < Real.exp (81 / 20 : ℝ) := h4.trans_le hlt
    rw [mul_inv_lt_iff₀ (Real.exp_pos _)]
    linarith
  exact ⟨p, f, ε, by norm_num, hbd, hmeas ▸ hexp⟩

end Witnesses

end ProbabilityTheory
