module

public import PaperLib.NumberTheory.LSeries.BarnesZeta.Basic
public import PaperLib.NumberTheory.Bernoulli.Norlund
public import Mathlib.NumberTheory.LSeries.HurwitzZeta
public import PaperLib.NumberTheory.LSeries.ComplexHurwitz

import PaperLib.NumberTheory.LSeries.HurwitzZetaDeriv
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Special Values, Reflections, Derivatives, and Hurwitz Reductions of Barnes Zeta Functions

This module establishes special-value evaluations at nonpositive integers, general reflection
identities, Hurwitz zeta comparisons, derivative formulas, multichoose Dirichlet series, and
finite Hurwitz zeta expansions for `BarnesZeta.barnesZeta`.

## Main declarations

- `PaperLib.BarnesZeta.barnesZeta_neg_nat`, `PaperLib.BarnesZeta.barnesZeta_zero`,
  `PaperLib.BarnesZeta.barnesZeta_neg_nat_sumElim_neg`: closed-form values of
  `BarnesZeta.barnesZeta` at nonpositive integers in terms of
  `PaperLib.Polynomial.weightedNorlundBernoulli`.
- `PaperLib.BarnesZeta.barnesZeta_neg_nat_reflection`,
  `PaperLib.BarnesZeta.barnesZeta_zero_odd_reflection`,
  `PaperLib.BarnesZeta.barnesZeta_zero_odd_midpoint`,
  `PaperLib.BarnesZeta.barnesZeta_neg_nat_reflection_ones`,
  `PaperLib.BarnesZeta.barnesZeta_zero_odd_reflection_ones`,
  `PaperLib.BarnesZeta.barnesZeta_zero_odd_midpoint_ones`: reflection identities at nonpositive
  integers and odd-dimensional midpoint vanishing at `s = 0` for general nonzero real weights and
  unit weights.
- `PaperLib.BarnesZeta.barnesZeta_finOne_one_eq_hurwitzZeta`,
  `PaperLib.BarnesZeta.deriv_barnesZeta_finOne_one_zero`,
  `PaperLib.BarnesZeta.deriv_barnesZeta_finOne_one_zero_half`,
  `PaperLib.BarnesZeta.deriv_barnesZeta_finOne_one_zero_one`,
  `PaperLib.BarnesZeta.deriv_barnesZeta_reversal`,
  `PaperLib.BarnesZeta.deriv_barnesZeta_reversal_zero`,
  `PaperLib.BarnesZeta.deriv_barnesZeta_optionElim_sub`,
  `PaperLib.BarnesZeta.deriv_barnesZeta_optionElim_sub_zero`: one-dimensional comparison with
  `HurwitzZeta.hurwitzZeta`, Lerch's derivative at `s = 0`, and derivative identities for
  frequency reversal and shift-difference recurrences.
- `PaperLib.BarnesZeta.barnesZeta_ones_eq_tsum_multichoose`,
  `PaperLib.BarnesZeta.barnesZeta_unit_eq_sum_complexHurwitzZeta`,
  `PaperLib.BarnesZeta.barnesZeta_unit_eq_sum_hurwitzZeta`: multichoose Dirichlet series and
  general reductions of unit-weight Barnes zeta functions to `HurwitzZeta.complexHurwitzZeta`
  and `HurwitzZeta.hurwitzZeta`.

## References

- S. N. M. Ruijsenaars, "On Barnes' Multiple Zeta and Gamma Functions", *Advances in Mathematics*
  156 (2000), 107–132, DOI:10.1006/aima.2000.1946.
- B. C. Berndt, "On the Hurwitz zeta-function", *Rocky Mountain Journal of Mathematics* 2 (1972),
  151–158, DOI:10.1216/rmj-1972-2-1-151.
- G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Cambridge University Press (1999),
  DOI:10.1017/cbo9781107325937.
- H. M. Srivastava and J. Choi, *Series Associated with the Zeta and Related Functions*, Springer
  (2001), DOI:10.1007/978-94-015-9672-5.
-/

public section

open Complex Real Set Filter MeasureTheory intervalIntegral BarnesZeta
open scoped Topology BigOperators Nat PowerSeries

namespace PaperLib.BarnesZeta

/-! ### 1. Special values at nonpositive integers and zero -/

private noncomputable def truncPoly (N : ℕ) (f : ℂ⟦X⟧) : Polynomial ℂ :=
  ∑ n ∈ Finset.range N, Polynomial.C (PowerSeries.coeff n f) * Polynomial.X ^ n

private lemma coeff_truncPoly_of_lt {N k : ℕ} (hk : k < N) (f : ℂ⟦X⟧) :
    (truncPoly N f).coeff k = PowerSeries.coeff k f := by
  simp only [truncPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro n _ hnk; simp [Ne.symm hnk]
  · intro hkN; exact absurd (Finset.mem_range.mpr hk) hkN

private lemma coeff_mul_eq_of_lt {N : ℕ} {p₁ p₂ : Polynomial ℂ} {f₁ f₂ : ℂ⟦X⟧}
    (h₁ : ∀ k < N, p₁.coeff k = PowerSeries.coeff k f₁)
    (h₂ : ∀ k < N, p₂.coeff k = PowerSeries.coeff k f₂) :
    ∀ k < N, (p₁ * p₂).coeff k = PowerSeries.coeff k (f₁ * f₂) := by
  intro k hk; rw [Polynomial.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun uv huv ↦ ?_
  have := Finset.mem_antidiagonal.mp huv
  rw [h₁ uv.1 (by omega), h₂ uv.2 (by omega)]

private lemma coeff_prod_eq_of_lt {κ : Type*} (N : ℕ) (s : Finset κ)
    (p : κ → Polynomial ℂ) (f : κ → ℂ⟦X⟧)
    (h : ∀ i ∈ s, ∀ k < N, (p i).coeff k = PowerSeries.coeff k (f i)) :
    ∀ k < N, (∏ i ∈ s, p i).coeff k = PowerSeries.coeff k (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro k _; simp [Polynomial.coeff_one, PowerSeries.coeff_one]
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact coeff_mul_eq_of_lt (h a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma norm_prod_sub_prod_le {κ : Type*} (s : Finset κ) (f g : κ → ℂ)
    {M ε : ℝ} (hM : 1 ≤ M) (hε : 0 ≤ ε)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ M) (hg : ∀ i ∈ s, ‖g i‖ ≤ M) (hfg : ∀ i ∈ s, ‖f i - g i‖ ≤ ε) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ (s.card : ℝ) * M ^ s.card * ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hf_t : ∀ i ∈ t, ‖f i‖ ≤ M := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ih' := ih hf_t (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    have hpf : ‖∏ i ∈ t, f i‖ ≤ M ^ t.card := (norm_prod _ _).le.trans <|
      (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hf_t).trans_eq (by rw [Finset.prod_const])
    have ha_f := hfg a (Finset.mem_insert_self a t)
    have ha_g := hg a (Finset.mem_insert_self a t)
    have hpow : M ^ t.card ≤ M ^ (t.card + 1) := by
      rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg (by linarith) t.card) hM
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    calc ‖f a * ∏ i ∈ t, f i - g a * ∏ i ∈ t, g i‖
        = ‖(f a - g a) * ∏ i ∈ t, f i + g a * (∏ i ∈ t, f i - ∏ i ∈ t, g i)‖ := by congr 1; ring
      _ ≤ ‖f a - g a‖ * ‖∏ i ∈ t, f i‖ + ‖g a‖ * ‖∏ i ∈ t, f i - ∏ i ∈ t, g i‖ :=
          (norm_add_le _ _).trans_eq (by simp_rw [norm_mul])
      _ ≤ ε * M ^ t.card + M * ((t.card : ℝ) * M ^ t.card * ε) := by gcongr
      _ ≤ ε * M ^ (t.card + 1) + (t.card : ℝ) * M ^ (t.card + 1) * ε := by
          have : M * ((t.card : ℝ) * M ^ t.card * ε) =
              (t.card : ℝ) * M ^ (t.card + 1) * ε := by rw [pow_succ]; ring
          linarith [mul_le_mul_of_nonneg_right hpow hε]
      _ = ((t.card + 1 : ℕ) : ℝ) * M ^ (t.card + 1) * ε := by push_cast; ring

private lemma norm_eval_le_of_coeff_eq_zero {N : ℕ} (p : Polynomial ℂ)
    (hp : ∀ k < N, p.coeff k = 0) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖p.eval w‖ ≤ (∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖) * ‖w‖ ^ N := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_mul, norm_pow]
  rcases lt_or_ge k N with hk | hk
  · simp [hp k hk]
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg w) hw hk) (norm_nonneg _)

private lemma norm_prod_one_sub_exp_ge {ι : Type*} [Fintype ι] {ω : ι → ℝ} (hω : ∀ i, ω i ≠ 0) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧ r₀ < 2 * barnesKeyholeRadius ω ∧
      0 < (∏ i : ι, |ω i| / 2) ∧ ∀ z : ℂ, ‖z‖ ≤ r₀ →
        (∏ i : ι, |ω i| / 2) * ‖z‖ ^ Fintype.card ι ≤
          ‖∏ i : ι, (1 - Complex.exp (-(ω i : ℂ) * z))‖ := by
  let S := ∑ i : ι, |ω i| + 1
  have hS_pos : 0 < S :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ abs_nonneg (ω i)) zero_lt_one
  let r₀ : ℝ := min (1 / (2 * S)) (barnesKeyholeRadius ω)
  refine ⟨r₀, lt_min (by positivity) (barnesKeyholeRadius_pos ω),
    le_trans (min_le_left _ _) (div_le_one_of_le₀
      (by linarith [Fintype.sum_nonneg fun i ↦ abs_nonneg (ω i)]) (by positivity)),
    lt_of_le_of_lt (min_le_right _ _) (lt_two_mul_self (barnesKeyholeRadius_pos ω)),
    Finset.prod_pos fun i _ ↦ half_pos (abs_pos.mpr (hω i)), fun z hz ↦ ?_⟩
  have hfac : ∀ i : ι, |ω i| / 2 * ‖z‖ ≤ ‖1 - Complex.exp (-(ω i : ℂ) * z)‖ := fun i ↦ by
    set w := -(ω i : ℂ) * z
    have hwn : ‖w‖ = |ω i| * ‖z‖ := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hω_le : |ω i| ≤ S := le_trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg (ω j))
      (Finset.mem_univ i)) (by dsimp [S]; linarith)
    have hw_half : ‖w‖ ≤ 1 / 2 := by
      rw [hwn]; calc |ω i| * ‖z‖ ≤ S * r₀ := mul_le_mul hω_le hz (norm_nonneg z) hS_pos.le
        _ ≤ S * (1 / (2 * S)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hS_pos.le
        _ = 1 / 2 := by field_simp [hS_pos.ne']
    have hquad := Complex.norm_exp_sub_one_sub_id_le (by linarith : ‖w‖ ≤ 1)
    have htri : ‖w‖ ≤ ‖1 - Complex.exp w‖ + ‖Complex.exp w - 1 - w‖ := by
      calc ‖w‖ = ‖(Complex.exp w - 1) - (Complex.exp w - 1 - w)‖ := by congr 1; ring
        _ ≤ ‖Complex.exp w - 1‖ + ‖Complex.exp w - 1 - w‖ := norm_sub_le _ _
        _ = ‖1 - Complex.exp w‖ + ‖Complex.exp w - 1 - w‖ := by rw [norm_sub_rev]
    have hsq : ‖w‖ ^ 2 ≤ 1 / 2 * ‖w‖ := by nlinarith [norm_nonneg w]
    linarith [hwn]
  rw [← Finset.card_univ (α := ι), ← Finset.prod_const, ← Finset.prod_mul_distrib, norm_prod]
  exact Finset.prod_le_prod₀
    (fun i _ ↦ mul_nonneg (half_pos (abs_pos.mpr (hω i))).le (norm_nonneg z)) fun i _ ↦ hfac i

private lemma barnesKernel_taylor_error {ι : Type*} [Fintype ι] {ω : ι → ℝ}
    (hω : ∀ i, ω i ≠ 0) (a : ℂ) (m : ℕ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 2 * barnesKeyholeRadius ω ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ r₀ →
        ‖barnesKernel ω a z -
            (∏ i : ι, (ω i : ℂ))⁻¹ * (z ^ Fintype.card ι)⁻¹ *
              (truncPoly (2 * Fintype.card ι + m + 1)
                (PaperLib.PowerSeries.norlundBernoulliSeries a
                  (fun i ↦ (ω i : ℂ)))).eval (-z)‖ ≤
          C * ‖z‖ ^ (m + 1) := by
  obtain ⟨r₀, hr₀_pos, hr₀_le_one, hr₀_lt, hprod_pos, hden_ge⟩ := norm_prod_one_sub_exp_ge hω
  let d : ℕ := Fintype.card ι; let N : ℕ := 2 * d + m + 1
  let ωC : ι → ℂ := fun i ↦ (ω i : ℂ); let D₁ : ℂ := ∏ i : ι, ωC i
  have hD₁_ne : D₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.ofReal_ne_zero.mpr (hω i)
  let G : ℂ⟦X⟧ := PaperLib.PowerSeries.norlundBernoulliSeries a ωC
  let pG : Polynomial ℂ := truncPoly N G
  let pQ : ι → Polynomial ℂ := fun i ↦
    truncPoly N (PowerSeries.rescale (ωC i) (PowerSeries.exp ℂ)) - 1
  let pA : Polynomial ℂ := truncPoly N (PowerSeries.rescale a (PowerSeries.exp ℂ))
  let pErr : Polynomial ℂ := pG * (∏ i : ι, pQ i) - Polynomial.C D₁ * Polynomial.X ^ d * pA
  have hpErr_zero : ∀ k < N, pErr.coeff k = 0 := fun k hk ↦ by
    have hpC : ∀ j < N, (Polynomial.C D₁ * Polynomial.X ^ d).coeff j =
        PowerSeries.coeff j (PowerSeries.C D₁ * PowerSeries.X ^ d) := fun j _ ↦ by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow]
    have hLHS := coeff_mul_eq_of_lt (fun j hj ↦ coeff_truncPoly_of_lt hj G)
      (coeff_prod_eq_of_lt N Finset.univ pQ
        (fun i ↦ PowerSeries.rescale (ωC i) (PowerSeries.exp ℂ) - 1) fun i _ j hj ↦ by
          rw [Polynomial.coeff_sub, Polynomial.coeff_one, map_sub, PowerSeries.coeff_one,
            coeff_truncPoly_of_lt hj]) k hk
    have hRHS := coeff_mul_eq_of_lt hpC
      (fun j hj ↦ coeff_truncPoly_of_lt hj (PowerSeries.rescale a (PowerSeries.exp ℂ))) k hk
    change (pG * ∏ i : ι, pQ i - Polynomial.C D₁ * Polynomial.X ^ d * pA).coeff k = 0
    rw [Polynomial.coeff_sub, hLHS, hRHS]; dsimp only [D₁, d, G]
    rw [congrArg (PowerSeries.coeff k)
      (PaperLib.PowerSeries.norlundBernoulliSeries_mul_prod_exp_sub_one a ωC), sub_self]
  have htrunc_exp : ∀ c w : ℂ, ‖w‖ ≤ 1 →
      ‖Complex.exp (c * w) - (truncPoly N (PowerSeries.rescale c (PowerSeries.exp ℂ))).eval w‖ ≤
        (‖c‖ ^ N * Real.exp ‖c‖) * ‖w‖ ^ N := fun c w hw ↦ by
    have heval : (truncPoly N (PowerSeries.rescale c (PowerSeries.exp ℂ))).eval w =
        ∑ k ∈ Finset.range N, (c * w) ^ k / (k.factorial : ℂ) := by
      simp only [truncPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp [mul_pow, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    rw [heval]
    calc ‖Complex.exp (c * w) - ∑ k ∈ Finset.range N, (c * w) ^ k / (k.factorial : ℂ)‖
        ≤ ‖c * w‖ ^ N * Real.exp ‖c * w‖ := Complex.norm_exp_sub_sum_le_norm_mul_exp (c * w) N
      _ ≤ (‖c‖ * ‖w‖) ^ N * Real.exp (‖c‖ * 1) := by rw [norm_mul]; gcongr
      _ = (‖c‖ ^ N * Real.exp ‖c‖) * ‖w‖ ^ N := by rw [mul_one, mul_pow]; ring
  let cDen : ℝ := ‖D₁‖ * ∏ i : ι, |ω i| / 2
  have hcDen_pos : 0 < cDen := mul_pos (norm_pos_iff.mpr hD₁_ne) hprod_pos
  let CG : ℝ := ∑ k ∈ Finset.range N, ‖PowerSeries.coeff k G‖
  let CQ : ℝ := ∑ i : ι, ‖ωC i‖ ^ N * Real.exp ‖ωC i‖
  let M : ℝ := Real.exp (∑ i : ι, |ω i|) + 1 + CQ
  let CErr : ℝ := ∑ k ∈ Finset.range (pErr.natDegree + 1), ‖pErr.coeff k‖
  let CA : ℝ := ‖D₁‖ * (‖a‖ ^ N * Real.exp ‖a‖)
  let Cnum : ℝ := CG * ((d : ℝ) * M ^ d * CQ) + CErr + CA
  refine ⟨r₀, hr₀_pos, hr₀_lt, Cnum / cDen, by positivity, fun z hz_pos hz_le ↦ ?_⟩
  have hw_le : ‖-z‖ ≤ 1 := by rw [norm_neg]; exact hz_le.trans hr₀_le_one
  let D₂ : ℂ := ∏ i : ι, (1 - Complex.exp (-ωC i * z))
  have hD₂_ge : (∏ i : ι, |ω i| / 2) * ‖z‖ ^ d ≤ ‖D₂‖ := hden_ge z hz_le
  have hD₂_ne : D₂ ≠ 0 := norm_pos_iff.mp <|
    lt_of_lt_of_le (mul_pos hprod_pos (pow_pos hz_pos d)) hD₂_ge
  have hident : barnesKernel ω a z - D₁⁻¹ * (z ^ d)⁻¹ * pG.eval (-z) =
      (D₁ * z ^ d * Complex.exp (-a * z) - pG.eval (-z) * D₂) / (D₁ * z ^ d * D₂) := by
    rw [barnesKernel_def]
    change Complex.exp (-a * z) / D₂ - D₁⁻¹ * (z ^ d)⁻¹ * pG.eval (-z) = _
    field_simp [hD₁_ne, pow_ne_zero d (norm_pos_iff.mp hz_pos), hD₂_ne]
  have hnum_eq : D₁ * z ^ d * Complex.exp (-a * z) - pG.eval (-z) * D₂ =
      (-1 : ℂ) ^ d * (-(pG.eval (-z) * ∏ i : ι, (Complex.exp (ωC i * (-z)) - 1) -
        D₁ * (-z) ^ d * Complex.exp (a * (-z)))) := by
    have hD₂_neg : D₂ = (-1 : ℂ) ^ d * ∏ i : ι, (Complex.exp (ωC i * (-z)) - 1) := by
      simp_rw [D₂, show ∀ i : ι, 1 - Complex.exp (-ωC i * z) =
          (-1 : ℂ) * (Complex.exp (ωC i * (-z)) - 1) by intro i; ring_nf,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]; rfl
    rw [hD₂_neg, show z ^ d = (-1 : ℂ) ^ d * (-z) ^ d by rw [← mul_pow]; ring_nf,
      show -a * z = a * (-z) by ring]; ring
  have hCG : ‖pG.eval (-z)‖ ≤ CG := by
    simp only [pG, truncPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw_le)
  have hCQ_nn : 0 ≤ CQ := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (pow_nonneg (norm_nonneg (ωC j)) N) (Real.exp_pos _).le
  have hf_le : ∀ i ∈ Finset.univ, ‖Complex.exp (ωC i * (-z)) - 1‖ ≤ Real.exp (∑ j, |ω j|) + 1 :=
    fun i _ ↦ by
      have hω_le : ‖ωC i‖ ≤ ∑ j : ι, |ω j| := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (ω j)) (Finset.mem_univ i)
      calc ‖Complex.exp (ωC i * (-z)) - 1‖
          ≤ ‖Complex.exp (ωC i * (-z))‖ + 1 := (norm_sub_le _ _).trans_eq (by rw [norm_one])
        _ ≤ Real.exp (‖ωC i‖ * 1) + 1 := by
            gcongr; exact (Complex.norm_exp_le_exp_norm _).trans (by
              gcongr; rw [norm_mul]; exact mul_le_mul_of_nonneg_left hw_le (norm_nonneg _))
        _ ≤ Real.exp (∑ j, |ω j|) + 1 := by rw [mul_one]; gcongr
  have hfg_le : ∀ i ∈ Finset.univ,
      ‖(Complex.exp (ωC i * (-z)) - 1) - (pQ i).eval (-z)‖ ≤ CQ * ‖z‖ ^ N := fun i _ ↦ by
    simp only [pQ, Polynomial.eval_sub, Polynomial.eval_one, sub_sub_sub_cancel_right]
    have htn : ∀ j : ι, 0 ≤ ‖ωC j‖ ^ N * Real.exp ‖ωC j‖ := fun j ↦
      mul_nonneg (pow_nonneg (norm_nonneg (ωC j)) N) (Real.exp_pos _).le
    calc _ ≤ (‖ωC i‖ ^ N * Real.exp ‖ωC i‖) * ‖-z‖ ^ N := htrunc_exp (ωC i) (-z) hw_le
      _ ≤ CQ * ‖z‖ ^ N := by
        rw [norm_neg]
        exact mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun j _ ↦ htn j) (Finset.mem_univ i)) (by positivity)
  have hg_le : ∀ i ∈ Finset.univ, ‖(pQ i).eval (-z)‖ ≤ M := fun i hi ↦ by
    have h1 := norm_sub_le (Complex.exp (ωC i * (-z)) - 1)
      ((Complex.exp (ωC i * (-z)) - 1) - (pQ i).eval (-z))
    have h2 : CQ * ‖z‖ ^ N ≤ CQ := mul_le_of_le_one_right hCQ_nn
      (pow_le_one₀ (norm_nonneg z) (hz_le.trans hr₀_le_one))
    rw [sub_sub_cancel] at h1; linarith [hf_le i hi, hfg_le i hi]
  have hprod_diff := norm_prod_sub_prod_le Finset.univ
    (fun i ↦ Complex.exp (ωC i * (-z)) - 1) (fun i ↦ (pQ i).eval (-z))
    (by linarith [(Real.exp_pos (∑ i : ι, |ω i|)).le])
    (mul_nonneg hCQ_nn (pow_nonneg (norm_nonneg z) N))
    (fun i hi ↦ (hf_le i hi).trans (by dsimp [M]; linarith)) hg_le hfg_le
  have hpErr_le : ‖pErr.eval (-z)‖ ≤ CErr * ‖z‖ ^ N := by
    simpa [norm_neg] using norm_eval_le_of_coeff_eq_zero pErr hpErr_zero hw_le
  have hA_le : ‖D₁ * (-z) ^ d * (pA.eval (-z) - Complex.exp (a * (-z)))‖ ≤ CA * ‖z‖ ^ N := by
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_sub_rev]
    calc ‖D₁‖ * ‖z‖ ^ d * ‖Complex.exp (a * (-z)) - pA.eval (-z)‖
        ≤ ‖D₁‖ * 1 * ((‖a‖ ^ N * Real.exp ‖a‖) * ‖-z‖ ^ N) := mul_le_mul
            (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) (hz_le.trans hr₀_le_one))
              (norm_nonneg _)) (htrunc_exp a (-z) hw_le) (norm_nonneg _) (by positivity)
      _ = CA * ‖z‖ ^ N := by rw [mul_one, norm_neg]; dsimp [CA]; ring
  have hnum_le : ‖D₁ * z ^ d * Complex.exp (-a * z) - pG.eval (-z) * D₂‖ ≤ Cnum * ‖z‖ ^ N := by
    have hsplit : pG.eval (-z) * (∏ i : ι, (Complex.exp (ωC i * (-z)) - 1)) -
          D₁ * (-z) ^ d * Complex.exp (a * (-z)) =
        pG.eval (-z) * (∏ i : ι, (Complex.exp (ωC i * (-z)) - 1) - ∏ i : ι, (pQ i).eval (-z)) +
          pErr.eval (-z) + D₁ * (-z) ^ d * (pA.eval (-z) - Complex.exp (a * (-z))) := by
      simp only [pErr, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_prod,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring
    rw [hnum_eq, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_neg, hsplit]
    calc _ ≤ ‖pG.eval (-z) * (∏ i : ι, (Complex.exp (ωC i * (-z)) - 1) -
            ∏ i : ι, (pQ i).eval (-z)) + pErr.eval (-z)‖ +
            ‖D₁ * (-z) ^ d * (pA.eval (-z) - Complex.exp (a * (-z)))‖ := norm_add_le _ _
      _ ≤ ‖pG.eval (-z)‖ * ‖∏ i : ι, (Complex.exp (ωC i * (-z)) - 1) -
            ∏ i : ι, (pQ i).eval (-z)‖ + ‖pErr.eval (-z)‖ +
            ‖D₁ * (-z) ^ d * (pA.eval (-z) - Complex.exp (a * (-z)))‖ := by
          gcongr; exact (norm_add_le _ _).trans_eq (by simp only [norm_mul])
      _ ≤ CG * ((d : ℝ) * M ^ d * (CQ * ‖z‖ ^ N)) + CErr * ‖z‖ ^ N + CA * ‖z‖ ^ N :=
          add_le_add (add_le_add (mul_le_mul hCG (by simpa [d] using hprod_diff) (norm_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) hpErr_le) hA_le
      _ = Cnum * ‖z‖ ^ N := by dsimp [Cnum]; ring
  have hden_lb : cDen * ‖z‖ ^ (2 * d) ≤ ‖D₁ * z ^ d * D₂‖ := by
    rw [norm_mul, norm_mul, norm_pow, two_mul, pow_add]
    calc cDen * (‖z‖ ^ d * ‖z‖ ^ d)
        = ‖D₁‖ * ‖z‖ ^ d * ((∏ i : ι, |ω i| / 2) * ‖z‖ ^ d) := by dsimp [cDen]; ring
      _ ≤ ‖D₁‖ * ‖z‖ ^ d * ‖D₂‖ := mul_le_mul_of_nonneg_left hD₂_ge (by positivity)
  rw [hident, norm_div]
  calc ‖D₁ * z ^ d * Complex.exp (-a * z) - pG.eval (-z) * D₂‖ / ‖D₁ * z ^ d * D₂‖
      ≤ (Cnum * ‖z‖ ^ N) / (cDen * ‖z‖ ^ (2 * d)) :=
        div_le_div₀ (by positivity) hnum_le (mul_pos hcDen_pos (pow_pos hz_pos (2 * d))) hden_lb
    _ = (Cnum / cDen) * ‖z‖ ^ (m + 1) := by
        rw [show N = 2 * d + (m + 1) by dsimp [N]; omega, pow_add]
        field_simp [hcDen_pos.ne', pow_ne_zero (2 * d) hz_pos.ne']

private lemma intervalIntegral_cexp_int_mul_I (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hk_ne : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun ψ : ℝ ↦
        (Complex.I * (k : ℂ))⁻¹ * Complex.exp (Complex.I * (k : ℂ) * (ψ : ℂ)))
        (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) θ := fun θ _ ↦ by
      have hlin : HasDerivAt (fun ψ : ℝ ↦ Complex.I * (k : ℂ) * (ψ : ℂ))
          (Complex.I * (k : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt).const_mul (Complex.I * (k : ℂ))
      refine (hlin.cexp.const_mul (Complex.I * (k : ℂ))⁻¹).congr_deriv ?_
      rw [mul_comm (Complex.exp _) (Complex.I * (k : ℂ)), ← mul_assoc, inv_mul_cancel₀ hk_ne,
        one_mul]
    have hcont : Continuous fun θ : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont.intervalIntegrable 0 (2 * Real.pi)), Complex.ofReal_mul, Complex.ofReal_ofNat,
      show Complex.I * (k : ℂ) * (2 * (Real.pi : ℂ)) = (k : ℤ) * (2 * Real.pi * Complex.I) by
        ring, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    simp

/-- Closed-form evaluation of `barnesZeta ω a (-m)` at any nonpositive integer `-m` (`m : ℕ`)
in terms of `PaperLib.Polynomial.weightedNorlundBernoulli`. -/
theorem barnesZeta_neg_nat {ι : Type*} [Fintype ι] {ω : ι → ℝ} (hω : ∀ i, ω i ≠ 0)
    {a : ℂ} (ha : 0 < (barnesEffectiveOffset ω a).re) (m : ℕ) :
    barnesZeta ω a (-(m : ℂ)) =
      ((-1 : ℂ) ^ Fintype.card ι * (m.factorial : ℂ) /
        (((Fintype.card ι + m).factorial : ℂ) * ∏ i : ι, (ω i : ℂ))) *
        (PaperLib.Polynomial.weightedNorlundBernoulli (Fintype.card ι + m)
          (fun i ↦ (ω i : ℂ))).eval a := by
  let d : ℕ := Fintype.card ι
  let N : ℕ := 2 * d + m + 1
  let ωC : ι → ℂ := fun i ↦ (ω i : ℂ)
  let G : ℂ⟦X⟧ := PaperLib.PowerSeries.norlundBernoulliSeries a ωC
  let pG : Polynomial ℂ := truncPoly N G
  let D₁ : ℂ := ∏ i : ι, ωC i
  have hD₁_ne : D₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.ofReal_ne_zero.mpr (hω i)
  let mainF : ℂ → ℂ := fun z ↦ D₁⁻¹ * (z ^ d)⁻¹ * pG.eval (-z)
  let c : ℂ := (-Complex.I) * (-1 : ℂ) ^ m * D₁⁻¹ * (PowerSeries.coeff (d + m) G) *
    (-1 : ℂ) ^ (d + m) * (2 * (Real.pi : ℂ))
  have hsin0 : Complex.sin ((Real.pi : ℂ) * (-(m : ℂ))) = 0 := by
    rw [show (Real.pi : ℂ) * (-(m : ℂ)) = (-(m : ℤ) : ℤ) * (Real.pi : ℂ) by push_cast; ring]
    exact Complex.sin_int_mul_pi (-(m : ℤ))
  have hcirc_main : ∀ {r : ℝ}, 0 < r → (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (-Complex.I) * (r : ℂ) ^ (-(m : ℂ)) *
        Complex.exp (Complex.I * (-(m : ℂ)) * ((θ : ℂ) - (Real.pi : ℂ))) *
        mainF ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) = c := fun {r} hr ↦ by
    let z : ℝ → ℂ := fun θ ↦ (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    let coeffN : ℕ → ℂ := fun n ↦ (-Complex.I) * (-1 : ℂ) ^ m * D₁⁻¹ *
      PowerSeries.coeff n G * (-1 : ℂ) ^ n * (r : ℂ) ^ ((n : ℤ) - (d + m : ℤ))
    have hz_ne : ∀ θ : ℝ, z θ ≠ 0 := fun θ ↦
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
    have hpow_pref : ∀ θ : ℝ, (r : ℂ) ^ (-(m : ℂ)) *
        Complex.exp (Complex.I * (-(m : ℂ)) * ((θ : ℂ) - (Real.pi : ℂ))) =
          (-1 : ℂ) ^ m * (z θ ^ m)⁻¹ := fun θ ↦ by
      rw [Complex.cpow_neg, Complex.cpow_natCast,
        show Complex.I * (-(m : ℂ)) * ((θ : ℂ) - (Real.pi : ℂ)) =
          (m : ℂ) * ((Real.pi : ℂ) * Complex.I) + (-((m : ℂ) * (Complex.I * (θ : ℂ)))) by ring,
        Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I, Complex.exp_neg,
        Complex.exp_nat_mul]
      simp only [z, mul_pow, mul_inv]; ring
    have hterm_eq : ∀ θ : ℝ, (-Complex.I) * (r : ℂ) ^ (-(m : ℂ)) *
        Complex.exp (Complex.I * (-(m : ℂ)) * ((θ : ℂ) - (Real.pi : ℂ))) * mainF (z θ) =
          ∑ n ∈ Finset.range N, coeffN n *
            Complex.exp (Complex.I * (((n : ℤ) - (d + m : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := fun θ ↦ by
      rw [mul_assoc (-Complex.I), hpow_pref θ]
      simp only [mainF, pG, truncPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, neg_pow (z θ), Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hzp : (z θ) ^ n * ((z θ) ^ m)⁻¹ * ((z θ) ^ d)⁻¹ = (z θ) ^ ((n : ℤ) - (d + m : ℤ)) := by
        rw [mul_assoc ((z θ) ^ n), ← mul_inv, ← pow_add, add_comm m d, ← zpow_natCast (z θ) n,
          ← zpow_natCast (z θ) (d + m), ← div_eq_mul_inv, ← zpow_sub₀ (hz_ne θ), Nat.cast_add]
      have hz_split : (z θ) ^ ((n : ℤ) - (d + m : ℤ)) = (r : ℂ) ^ ((n : ℤ) - (d + m : ℤ)) *
          Complex.exp (Complex.I * (((n : ℤ) - (d + m : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
        simp only [z, mul_zpow, ← Complex.exp_int_mul]; congr 2; ring
      dsimp only [coeffN]
      linear_combination ((-Complex.I) * (-1 : ℂ) ^ m * D₁⁻¹ *
        PowerSeries.coeff n G * (-1 : ℂ) ^ n) * (hzp.trans hz_split)
    rw [intervalIntegral.integral_congr fun θ _ ↦ hterm_eq θ,
      intervalIntegral.integral_finsetSum fun n _ ↦ (by fun_prop : Continuous fun θ : ℝ ↦
        coeffN n * Complex.exp (Complex.I * (((n : ℤ) - (d + m : ℤ) : ℤ) : ℂ) * (θ : ℂ)))
          |>.intervalIntegrable 0 (2 * Real.pi)]
    have hint : ∀ n ∈ Finset.range N, (∫ θ in (0 : ℝ)..(2 * Real.pi), coeffN n *
        Complex.exp (Complex.I * (((n : ℤ) - (d + m : ℤ) : ℤ) : ℂ) * (θ : ℂ))) =
        if n = d + m then c else 0 := fun n _ ↦ by
      rw [intervalIntegral.integral_const_mul, intervalIntegral_cexp_int_mul_I]
      by_cases hndm : n = d + m
      · subst hndm; simp [coeffN, c]
      · simp [hndm, show (n : ℤ) - (d + m : ℤ) ≠ 0 by omega]
    rw [Finset.sum_congr rfl hint, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (by dsimp only [N]; omega)) h]
  obtain ⟨r₀, hr₀_pos, hr₀_lt, C, _, herr⟩ := barnesKernel_taylor_error hω a m
  have hlim : Tendsto (fun r : ℝ ↦ barnesHankelIntegral r (-(m : ℂ)) (barnesKernel ω a))
      (𝓝[>] 0) (𝓝 c) := by
    let M₁ : ℝ := 2 * Real.pi * C
    have hr_bound : Tendsto (fun r : ℝ ↦ M₁ * r) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds) :
        Tendsto _ _ (𝓝 (M₁ * 0)))
    have herr_lim : Tendsto (fun r : ℝ ↦
        barnesHankelIntegral r (-(m : ℂ)) (barnesKernel ω a) - c) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hr_bound
      filter_upwards [inter_mem self_mem_nhdsWithin
        (mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨r₀, hr₀_pos, Set.Subset.rfl⟩)] with r hr
      rcases hr with ⟨hr_pos : 0 < r, hr_oo : r ∈ Set.Ioo 0 r₀⟩
      let z : ℝ → ℂ := fun θ ↦ (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
      let pref : ℝ → ℂ := fun θ ↦ (-Complex.I) * (r : ℂ) ^ (-(m : ℂ)) *
        Complex.exp (Complex.I * (-(m : ℂ)) * ((θ : ℂ) - (Real.pi : ℂ)))
      have hz_cont : Continuous z := by fun_prop
      have hz_ne : ∀ θ : ℝ, z θ ≠ 0 := fun θ ↦
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') (Complex.exp_ne_zero _)
      have hz_norm : ∀ θ : ℝ, ‖z θ‖ = r := fun θ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hpref : Continuous pref := by fun_prop
      have hker_int : IntervalIntegrable (fun θ : ℝ ↦ pref θ * barnesKernel ω a (z θ))
          volume 0 (2 * Real.pi) := (hpref.mul ((analyticOnNhd_barnesKernel hω a).continuousOn
            |>.comp_continuous hz_cont fun θ ↦ Or.inr ⟨hz_ne θ, by
              rw [hz_norm θ]; exact lt_trans hr_oo.2 hr₀_lt⟩)).intervalIntegrable 0 (2 * Real.pi)
      have hmain_int : IntervalIntegrable (fun θ : ℝ ↦ pref θ * mainF (z θ))
          volume 0 (2 * Real.pi) := (hpref.mul (Continuous.mul (Continuous.mul continuous_const
            (Continuous.inv₀ (hz_cont.pow d) fun θ ↦ pow_ne_zero d (hz_ne θ)))
            (pG.continuous.comp hz_cont.neg))).intervalIntegrable 0 (2 * Real.pi)
      rw [show barnesHankelIntegral r (-(m : ℂ)) (barnesKernel ω a) - c =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), pref θ * (barnesKernel ω a (z θ) - mainF (z θ)) by
        rw [barnesHankelIntegral_def, hsin0, mul_zero, zero_mul, zero_add, ← hcirc_main hr_pos,
          ← intervalIntegral.integral_sub hker_int hmain_int]
        exact intervalIntegral.integral_congr fun θ _ ↦ by dsimp [pref, z]; ring]
      have hbd : ∀ θ ∈ Set.uIoc 0 (2 * Real.pi),
          ‖pref θ * (barnesKernel ω a (z θ) - mainF (z θ))‖ ≤ C * r := fun θ _ ↦ by
        have herr_z := herr (z θ) (by rw [hz_norm θ]; exact hr_pos)
          (by rw [hz_norm θ]; exact hr_oo.2.le)
        rw [hz_norm θ] at herr_z
        have hpref_n : ‖pref θ‖ = r ^ (-(m : ℝ)) := by
          simp [pref, Complex.norm_cpow_eq_rpow_re_of_pos hr_pos, Complex.norm_exp, mul_re]
        calc ‖pref θ * (barnesKernel ω a (z θ) - mainF (z θ))‖
            = r ^ (-(m : ℝ)) * ‖barnesKernel ω a (z θ) - mainF (z θ)‖ := by rw [norm_mul, hpref_n]
          _ ≤ r ^ (-(m : ℝ)) * (C * r ^ (m + 1)) := by gcongr
          _ = C * r := by
              rw [Real.rpow_neg hr_pos.le, Real.rpow_natCast, pow_succ]
              field_simp [pow_ne_zero m hr_pos.ne']
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [sub_zero, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hi
      exact hi.trans_eq (by dsimp only [M₁]; ring)
    simpa using herr_lim.add_const c
  have hev_eq : (fun r : ℝ ↦ barnesHankelIntegral r (-(m : ℂ)) (barnesKernel ω a)) =ᶠ[𝓝[>] 0]
      fun _ ↦ barnesHankelIntegral (barnesKeyholeRadius ω) (-(m : ℂ)) (barnesKernel ω a) := by
    filter_upwards [mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨min r₀ (barnesKeyholeRadius ω),
      lt_min hr₀_pos (barnesKeyholeRadius_pos ω), Set.Subset.rfl⟩] with r hr
    exact barnesHankelIntegral_barnesKernel_eq_of_lt hω ha (-(m : ℂ)) hr.1
      (le_of_lt (lt_of_lt_of_le hr.2 (min_le_right _ _)))
      (lt_two_mul_self (barnesKeyholeRadius_pos ω))
  have hhank := tendsto_nhds_unique tendsto_const_nhds (hlim.congr' hev_eq)
  have hcoeff : PowerSeries.coeff (d + m) G = ((1 : ℚ) / ((d + m).factorial : ℚ) : ℂ) *
      (PaperLib.Polynomial.weightedNorlundBernoulli (d + m) ωC).eval a := by
    rw [PaperLib.PowerSeries.coeff_norlundBernoulliSeries]; simp
  have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ (d + m) = (-1 : ℂ) ^ d := by
    rw [← pow_add, show m + (d + m) = d + 2 * m by ring, pow_add, pow_mul]; norm_num
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [barnesZeta_def, hhank, show Complex.Gamma (1 - (-(m : ℂ))) = (m.factorial : ℂ) by
      rw [sub_neg_eq_add, add_comm]; exact Complex.Gamma_nat_eq_factorial m]
  dsimp only [c]; rw [hcoeff]
  calc (Complex.I * (m.factorial : ℂ) / (2 * (Real.pi : ℂ))) *
        ((-Complex.I) * (-1 : ℂ) ^ m * D₁⁻¹ * (((1 : ℚ) / ((d + m).factorial : ℚ) : ℂ) *
          (PaperLib.Polynomial.weightedNorlundBernoulli (d + m) ωC).eval a) *
          (-1 : ℂ) ^ (d + m) * (2 * (Real.pi : ℂ)))
      = (-(Complex.I ^ 2)) * ((2 * (Real.pi : ℂ)) / (2 * (Real.pi : ℂ))) *
          ((-1 : ℂ) ^ m * (-1 : ℂ) ^ (d + m)) * (m.factorial : ℂ) * D₁⁻¹ *
          ((1 : ℂ) / ((d + m).factorial : ℂ)) *
          (PaperLib.Polynomial.weightedNorlundBernoulli (d + m) ωC).eval a := by push_cast; ring
    _ = ((-1 : ℂ) ^ d * (m.factorial : ℂ) / (((d + m).factorial : ℂ) * D₁)) *
          (PaperLib.Polynomial.weightedNorlundBernoulli (d + m) ωC).eval a := by
        rw [Complex.I_sq, div_self (mul_ne_zero two_ne_zero hpi), hsign]
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d + m)), hD₁_ne]

/-- Closed-form evaluation of `barnesZeta ω a 0` at `s = 0`. -/
theorem barnesZeta_zero {ι : Type*} [Fintype ι] {ω : ι → ℝ} (hω : ∀ i, ω i ≠ 0)
    {a : ℂ} (ha : 0 < (barnesEffectiveOffset ω a).re) :
    barnesZeta ω a 0 =
      ((-1 : ℂ) ^ Fintype.card ι /
        (((Fintype.card ι).factorial : ℂ) * ∏ i : ι, (ω i : ℂ))) *
        (PaperLib.Polynomial.weightedNorlundBernoulli (Fintype.card ι)
          (fun i ↦ (ω i : ℂ))).eval a := by
  simpa using barnesZeta_neg_nat hω ha 0

/-- Evaluation of `barnesZeta (Sum.elim ω₁ (-ω₂)) a (-m)` at nonpositive integers `-m`: reversing
the second frequency block `ω₂` shifts the polynomial argument by `∑ j, ω₂ j` and cancels
`(-1) ^ Fintype.card ι₂` against `∏ j, (-ω₂ j)`. -/
theorem barnesZeta_neg_nat_sumElim_neg {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {ω₁ : ι₁ → ℝ} {ω₂ : ι₂ → ℝ} (hω₁ : ∀ i, ω₁ i ≠ 0) (hω₂ : ∀ j, ω₂ j ≠ 0)
    {a : ℂ} (ha : 0 < (barnesEffectiveOffset (Sum.elim ω₁ (-ω₂)) a).re) (m : ℕ) :
    barnesZeta (Sum.elim ω₁ (-ω₂)) a (-(m : ℂ)) =
      ((-1 : ℂ) ^ Fintype.card ι₁ * (m.factorial : ℂ) /
        (((Fintype.card ι₁ + Fintype.card ι₂ + m).factorial : ℂ) *
          ((∏ i : ι₁, (ω₁ i : ℂ)) * ∏ j : ι₂, (ω₂ j : ℂ)))) *
        (PaperLib.Polynomial.weightedNorlundBernoulli (Fintype.card ι₁ + Fintype.card ι₂ + m)
          (fun x ↦ ((Sum.elim ω₁ ω₂ x : ℝ) : ℂ))).eval (a + ∑ j : ι₂, (ω₂ j : ℂ)) := by
  rw [barnesZeta_neg_nat (fun | .inl i => hω₁ i | .inr j => neg_ne_zero.mpr (hω₂ j)) ha m,
    Fintype.card_sum, Fintype.prod_sum_type,
    show (fun x : ι₁ ⊕ ι₂ ↦ ((Sum.elim ω₁ (-ω₂) x : ℝ) : ℂ)) =
      Sum.elim (fun i ↦ (ω₁ i : ℂ)) (-fun j ↦ (ω₂ j : ℂ)) by ext x; cases x <;> simp,
    PaperLib.Polynomial.eval_weightedNorlundBernoulli_sumElim_neg,
    show Sum.elim (fun i ↦ (ω₁ i : ℂ)) (fun j ↦ (ω₂ j : ℂ)) =
      (fun x : ι₁ ⊕ ι₂ ↦ ((Sum.elim ω₁ ω₂ x : ℝ) : ℂ)) by ext x; cases x <;> rfl]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Complex.ofReal_neg,
    Finset.prod_neg, Finset.card_univ, pow_add]
  have hP₁ : (∏ i : ι₁, (ω₁ i : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.ofReal_ne_zero.mpr (hω₁ i)
  have hP₂ : (∏ j : ι₂, (ω₂ j : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Complex.ofReal_ne_zero.mpr (hω₂ j)
  field_simp [hP₁, hP₂, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero
    (Fintype.card ι₁ + Fintype.card ι₂ + m)), pow_ne_zero (Fintype.card ι₂) (by norm_num :
      (-1 : ℂ) ≠ 0)]

/-! ### 2. Reflection identities at nonpositive integers and zero -/

/-- General reflection formula for `barnesZeta` at nonpositive integers `-m`: for nonzero real
weights `ω : ι → ℝ`,
$\zeta_\iota(-m, \sum_i \omega_i - a \mid \boldsymbol{\omega}) =
(-1)^{|\iota| + m} \zeta_\iota(-m, a \mid \boldsymbol{\omega})$
whenever both effective offsets have positive real part. -/
theorem barnesZeta_neg_nat_reflection {ι : Type*} [Fintype ι] {ω : ι → ℝ} (hω : ∀ i, ω i ≠ 0)
    {a : ℂ} (ha : 0 < (barnesEffectiveOffset ω a).re)
    (ha' : 0 < (barnesEffectiveOffset ω (∑ i : ι, (ω i : ℂ) - a)).re) (m : ℕ) :
    barnesZeta ω (∑ i : ι, (ω i : ℂ) - a) (-(m : ℂ)) =
      (-1 : ℂ) ^ (Fintype.card ι + m) * barnesZeta ω a (-(m : ℂ)) := by
  rw [barnesZeta_neg_nat hω ha' m, barnesZeta_neg_nat hω ha m,
    PaperLib.Polynomial.eval_weightedNorlundBernoulli_sum_sub (Fintype.card ι + m) a
      (fun i ↦ (ω i : ℂ))]
  ring

/-- Odd-dimensional reflection law at `s = 0` for arbitrary nonzero real weights: when
`Odd (Fintype.card ι)`,
$\zeta_\iota(0, \sum_i \omega_i - a \mid \boldsymbol{\omega}) =
-\zeta_\iota(0, a \mid \boldsymbol{\omega})$. -/
theorem barnesZeta_zero_odd_reflection {ι : Type*} [Fintype ι] {ω : ι → ℝ} (hω : ∀ i, ω i ≠ 0)
    (hd : Odd (Fintype.card ι)) {a : ℂ} (ha : 0 < (barnesEffectiveOffset ω a).re)
    (ha' : 0 < (barnesEffectiveOffset ω (∑ i : ι, (ω i : ℂ) - a)).re) :
    barnesZeta ω (∑ i : ι, (ω i : ℂ) - a) 0 = -barnesZeta ω a 0 := by
  simpa [hd.neg_one_pow] using barnesZeta_neg_nat_reflection hω ha ha' 0

/-- Midpoint vanishing at `s = 0` in odd dimension for arbitrary nonzero real weights: when
`Odd (Fintype.card ι)` and `0 < (barnesEffectiveOffset ω ((∑ i, ω i) / 2)).re`,
$\zeta_\iota(0, \tfrac{1}{2}\sum_i \omega_i \mid \boldsymbol{\omega}) = 0$. -/
theorem barnesZeta_zero_odd_midpoint {ι : Type*} [Fintype ι] {ω : ι → ℝ} (hω : ∀ i, ω i ≠ 0)
    (hd : Odd (Fintype.card ι))
    (ha : 0 < (barnesEffectiveOffset ω ((∑ i : ι, (ω i : ℂ)) / 2)).re) :
    barnesZeta ω ((∑ i : ι, (ω i : ℂ)) / 2) 0 = 0 := by
  have hmid : ∑ i : ι, (ω i : ℂ) - (∑ i : ι, (ω i : ℂ)) / 2 =
      (∑ i : ι, (ω i : ℂ)) / 2 := by ring
  have h := barnesZeta_zero_odd_reflection hω hd ha (by rwa [hmid])
  rw [hmid] at h
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  linear_combination h

private lemma sum_ones_fin_complex (d : ℕ) : (∑ _ : Fin d, ((1 : ℝ) : ℂ)) = (d : ℂ) := by
  simp only [Complex.ofReal_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- Reflection formula for the unit-weight Barnes zeta function at nonpositive integers:
$\zeta_d(-m, d - a \mid \mathbf{1}_d) = (-1)^{d+m} \zeta_d(-m, a \mid \mathbf{1}_d)$
for `0 < a.re < d`. -/
theorem barnesZeta_neg_nat_reflection_ones (d m : ℕ) {a : ℂ}
    (ha₀ : 0 < a.re) (had : a.re < d) :
    barnesZeta (fun _ : Fin d ↦ (1 : ℝ)) ((d : ℂ) - a) (-(m : ℂ)) =
      (-1 : ℂ) ^ (d + m) * barnesZeta (fun _ : Fin d ↦ (1 : ℝ)) a (-(m : ℂ)) := by
  have hnn : ∀ _ : Fin d, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  have ha : 0 < (barnesEffectiveOffset (fun _ : Fin d ↦ (1 : ℝ)) a).re := by
    rwa [barnesEffectiveOffset_of_nonneg hnn]
  have ha' : 0 < (barnesEffectiveOffset (fun _ : Fin d ↦ (1 : ℝ))
      (∑ _ : Fin d, ((1 : ℝ) : ℂ) - a)).re := by
    rw [barnesEffectiveOffset_of_nonneg hnn, sum_ones_fin_complex, sub_re, natCast_re]
    linarith
  have h := barnesZeta_neg_nat_reflection (ω := fun _ : Fin d ↦ (1 : ℝ))
    (fun _ ↦ one_ne_zero) ha ha' m
  simpa only [sum_ones_fin_complex, Fintype.card_fin] using h

/-- Odd-dimensional reflection law at `s = 0`: for `Odd d` and `0 < a.re < d`,
$\zeta_d(0, d - a \mid \mathbf{1}_d) = -\zeta_d(0, a \mid \mathbf{1}_d)$. -/
theorem barnesZeta_zero_odd_reflection_ones {d : ℕ} (hd : Odd d) {a : ℂ}
    (ha₀ : 0 < a.re) (had : a.re < d) :
    barnesZeta (fun _ : Fin d ↦ (1 : ℝ)) ((d : ℂ) - a) 0 =
      -barnesZeta (fun _ : Fin d ↦ (1 : ℝ)) a 0 := by
  have hnn : ∀ _ : Fin d, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  have ha : 0 < (barnesEffectiveOffset (fun _ : Fin d ↦ (1 : ℝ)) a).re := by
    rwa [barnesEffectiveOffset_of_nonneg hnn]
  have ha' : 0 < (barnesEffectiveOffset (fun _ : Fin d ↦ (1 : ℝ))
      (∑ _ : Fin d, ((1 : ℝ) : ℂ) - a)).re := by
    rw [barnesEffectiveOffset_of_nonneg hnn, sum_ones_fin_complex, sub_re, natCast_re]
    linarith
  have h := barnesZeta_zero_odd_reflection (ω := fun _ : Fin d ↦ (1 : ℝ))
    (fun _ ↦ one_ne_zero) (by simpa only [Fintype.card_fin] using hd) ha ha'
  simpa only [sum_ones_fin_complex] using h

/-- Midpoint vanishing at `s = 0` in odd dimension: for `Odd d`,
$\zeta_d(0, d / 2 \mid \mathbf{1}_d) = 0$. -/
theorem barnesZeta_zero_odd_midpoint_ones {d : ℕ} (hd : Odd d) :
    barnesZeta (fun _ : Fin d ↦ (1 : ℝ)) ((d : ℂ) / 2) 0 = 0 := by
  have hnn : ∀ _ : Fin d, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd.pos
  have h := barnesZeta_zero_odd_midpoint (ω := fun _ : Fin d ↦ (1 : ℝ))
    (fun _ ↦ one_ne_zero) (by simpa only [Fintype.card_fin] using hd) (by
      rw [barnesEffectiveOffset_of_nonneg hnn, sum_ones_fin_complex, div_ofNat_re, natCast_re]
      linarith)
  simpa only [sum_ones_fin_complex] using h

/-! ### 3. Comparison with the Hurwitz zeta function and derivatives -/

private lemma isPreconnected_barnesZetaDomain :
    IsPreconnected {s : ℂ | ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)} := by
  rw [show {s : ℂ | ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)} =
      ((fun n : ℕ ↦ (n : ℂ)) '' {n : ℕ | 1 ≤ n})ᶜ by ext s; simp [Set.mem_image, eq_comm]]
  exact ((Set.countable_univ.mono (Set.subset_univ _)).image _ |>.isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected

private lemma re_gt_and_ne_nat_of_mem_ball {m : ℕ} {z : ℂ}
    (hz : z ∈ Metric.ball ((m : ℂ) + 1 / 2) (1 / 4)) :
    (m : ℝ) < z.re ∧ ∀ n : ℕ, 1 ≤ n → z ≠ (n : ℂ) := by
  have h := abs_lt.mp <| (Complex.abs_re_le_norm (z - ((m : ℂ) + 1 / 2))).trans_lt
    (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
  rw [sub_re, add_re, natCast_re, show (1 / 2 : ℂ).re = 1 / 2 by norm_num] at h
  refine ⟨by linarith, fun n _ heq ↦ ?_⟩
  have hre : z.re = (n : ℝ) := by simp [heq]
  have : m < n ∧ n < m + 1 := ⟨by exact_mod_cast (by linarith : (m : ℝ) < n),
    by exact_mod_cast (by linarith : (n : ℝ) < m + 1)⟩
  omega

private lemma zero_ne_nat_cast_of_one_le : ∀ n : ℕ, 1 ≤ n → (0 : ℂ) ≠ (n : ℂ) := by
  intro n hn heq
  exact absurd (Nat.cast_eq_zero.mp heq.symm) (by omega)

/-- In dimension one with unit frequency, `barnesZeta` coincides with `HurwitzZeta.hurwitzZeta`
on `{s : ℂ | ∀ n : ℕ, 1 ≤ n → s ≠ n}` for every shift `a ∈ Set.Ioc 0 1`. -/
theorem barnesZeta_finOne_one_eq_hurwitzZeta {a : ℝ} (ha : a ∈ Set.Ioc 0 1)
    {s : ℂ} (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    barnesZeta (fun _ : Fin 1 ↦ (1 : ℝ)) (a : ℂ) s =
      HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s := by
  let U : Set ℂ := {z : ℂ | ∀ n : ℕ, 1 ≤ n → z ≠ (n : ℂ)}
  have hLHS : AnalyticOnNhd ℂ (barnesZeta (fun _ : Fin 1 ↦ (1 : ℝ)) (a : ℂ)) U :=
    analyticOnNhd_barnesZeta_of_ne_nat (fun _ ↦ one_ne_zero)
      (by rw [barnesEffectiveOffset_of_nonneg (fun _ ↦ zero_le_one)]; simpa using ha.1)
  have hRHS : AnalyticOnNhd ℂ (HurwitzZeta.hurwitzZeta (a : UnitAddCircle)) U :=
    (DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (HurwitzZeta.differentiableAt_hurwitzZeta _ hz).differentiableWithinAt)
      isOpen_compl_singleton).mono fun z hz ↦ by simpa using hz 1 le_rfl
  have hmid : (3 / 2 : ℂ) ∈ U := by
    rw [show (3 / 2 : ℂ) = ((1 : ℕ) : ℂ) + 1 / 2 by norm_num]
    exact (re_gt_and_ne_nat_of_mem_ball (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))).2
  have hev : barnesZeta (fun _ : Fin 1 ↦ (1 : ℝ)) (a : ℂ) =ᶠ[𝓝 (3 / 2 : ℂ)]
      HurwitzZeta.hurwitzZeta (a : UnitAddCircle) := by
    filter_upwards [Metric.ball_mem_nhds (3 / 2 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)] with z hz
    obtain ⟨hz_gt, hz_ne⟩ := re_gt_and_ne_nat_of_mem_ball (m := 1)
      (by rwa [show ((1 : ℕ) : ℂ) + 1 / 2 = 3 / 2 by norm_num])
    rw [barnesZeta_eq_tsum_of_pos (fun _ : Fin 1 ↦ zero_lt_one) (by simpa using ha.1)
        (by simpa using hz_gt) hz_ne,
      ← HurwitzZeta.complexHurwitzZeta_ofReal_eq_hurwitzZeta ha (by simpa using hz_ne 1 le_rfl),
      ← (HurwitzZeta.hasSum_complexHurwitzZeta_of_one_lt_re (by simpa using hz_gt)
        (a : ℂ)).tsum_eq,
      ← (Equiv.funUnique (Fin 1) ℕ).symm.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp [add_comm]
  exact hLHS.eqOn_of_preconnected_of_eventuallyEq hRHS isPreconnected_barnesZetaDomain hmid hev hs

/-- Derivative of the one-dimensional unit-weight Barnes zeta function at `s = 0` for
`a ∈ Set.Ioc 0 1`, matching Lerch's formula $\log\Gamma(a) - \frac{1}{2}\log(2\pi)$. -/
theorem deriv_barnesZeta_finOne_one_zero {a : ℝ} (ha : a ∈ Set.Ioc 0 1) :
    deriv (barnesZeta (fun _ : Fin 1 ↦ (1 : ℝ)) (a : ℂ)) 0 =
      ((Real.log (Real.Gamma a) - Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) := by
  have hev : barnesZeta (fun _ : Fin 1 ↦ (1 : ℝ)) (a : ℂ) =ᶠ[𝓝 (0 : ℂ)]
      HurwitzZeta.hurwitzZeta (a : UnitAddCircle) := by
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds
      (by simp : (0 : ℂ).re < 1)] with z (hz : z.re < 1)
    exact barnesZeta_finOne_one_eq_hurwitzZeta ha fun n hn heq ↦ by
      have hre : z.re = (n : ℝ) := by simp [heq]
      linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  rw [hev.deriv_eq, HurwitzZeta.deriv_hurwitzZeta_zero_of_mem_Ioc ha]

/-- Derivative at `s = 0` in dimension one at `a = 1 / 2`:
$\partial_s \zeta_1(0, 1/2 \mid 1) = -\frac{1}{2}\log 2$. -/
theorem deriv_barnesZeta_finOne_one_zero_half :
    deriv (barnesZeta (fun _ : Fin 1 ↦ (1 : ℝ)) (1 / 2)) 0 =
      ((-Real.log 2 / 2 : ℝ) : ℂ) := by
  have h := deriv_barnesZeta_finOne_one_zero (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioc 0 1)
  rw [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num] at h
  rw [h, Real.Gamma_one_half_eq, Real.log_sqrt Real.pi_pos.le,
    Real.log_mul (by norm_num) Real.pi_ne_zero]; push_cast; ring

/-- Derivative at `s = 0` in dimension one at `a = 1`:
$\partial_s \zeta_1(0, 1 \mid 1) = -\frac{1}{2}\log(2\pi)$. -/
theorem deriv_barnesZeta_finOne_one_zero_one :
    deriv (barnesZeta (fun _ : Fin 1 ↦ (1 : ℝ)) 1) 0 =
      ((-Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) := by
  have h := deriv_barnesZeta_finOne_one_zero (⟨zero_lt_one, le_rfl⟩ : (1 : ℝ) ∈ Ioc 0 1)
  rw [show ((1 : ℝ) : ℂ) = (1 : ℂ) by norm_num] at h
  rw [h, Real.Gamma_one, Real.log_one, zero_sub]; push_cast; ring

/-- Derivative of the frequency-reversal identity for `barnesZeta` with arbitrary nonzero real
weights `ω₁ : ι₁ → ℝ`, `ω₂ : ι₂ → ℝ` at any `s ∈ ℂ \ ℤ_{\ge 1}`. -/
theorem deriv_barnesZeta_reversal {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {ω₁ : ι₁ → ℝ} {ω₂ : ι₂ → ℝ} (hω₁ : ∀ i, ω₁ i ≠ 0) (hω₂ : ∀ j, ω₂ j ≠ 0)
    {a : ℂ}
    (ha : 0 < (barnesEffectiveOffset (Sum.elim ω₁ ω₂) (a + ∑ j : ι₂, (ω₂ j : ℂ))).re)
    {s : ℂ} (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    deriv (barnesZeta (Sum.elim ω₁ (-ω₂)) a) s =
      (-1 : ℂ) ^ Fintype.card ι₂ *
        deriv (barnesZeta (Sum.elim ω₁ ω₂) (a + ∑ j : ι₂, (ω₂ j : ℂ))) s := by
  have hdiff : DifferentiableAt ℂ
      (barnesZeta (Sum.elim ω₁ ω₂) (a + ∑ j : ι₂, (ω₂ j : ℂ))) s :=
    differentiableAt_barnesZeta (fun | .inl i => hω₁ i | .inr j => hω₂ j) ha hs
  rw [show barnesZeta (Sum.elim ω₁ (-ω₂)) a =
      fun z ↦ (-1 : ℂ) ^ Fintype.card ι₂ *
        barnesZeta (Sum.elim ω₁ ω₂) (a + ∑ j : ι₂, (ω₂ j : ℂ)) z from
      funext (barnesZeta_reversal hω₁ hω₂ ha),
    deriv_const_mul _ hdiff]

/-- Derivative at `s = 0` of the frequency-reversal identity for `barnesZeta` with arbitrary
nonzero real weights `ω₁ : ι₁ → ℝ` and `ω₂ : ι₂ → ℝ`. -/
theorem deriv_barnesZeta_reversal_zero {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {ω₁ : ι₁ → ℝ} {ω₂ : ι₂ → ℝ} (hω₁ : ∀ i, ω₁ i ≠ 0) (hω₂ : ∀ j, ω₂ j ≠ 0)
    {a : ℂ}
    (ha : 0 < (barnesEffectiveOffset (Sum.elim ω₁ ω₂) (a + ∑ j : ι₂, (ω₂ j : ℂ))).re) :
    deriv (barnesZeta (Sum.elim ω₁ (-ω₂)) a) 0 =
      (-1 : ℂ) ^ Fintype.card ι₂ *
        deriv (barnesZeta (Sum.elim ω₁ ω₂) (a + ∑ j : ι₂, (ω₂ j : ℂ))) 0 :=
  deriv_barnesZeta_reversal hω₁ hω₂ ha zero_ne_nat_cast_of_one_le

/-- Derivative of the `Option.elim` shift-difference recurrence for `barnesZeta` with arbitrary
nonzero real weights at any `s ∈ ℂ \ ℤ_{\ge 1}`. -/
theorem deriv_barnesZeta_optionElim_sub {ι : Type*} [Fintype ι] {ω : ι → ℝ}
    (hω : ∀ i, ω i ≠ 0) {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) {a : ℂ}
    (ha : 0 < (barnesEffectiveOffset (fun i : Option ι ↦ Option.elim i ω₀ ω) a).re)
    (ha' : 0 < (barnesEffectiveOffset (fun i : Option ι ↦ Option.elim i ω₀ ω)
      (a + (ω₀ : ℂ))).re)
    (ha₀ : 0 < (barnesEffectiveOffset ω a).re)
    {s : ℂ} (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    deriv (barnesZeta (fun i : Option ι ↦ Option.elim i ω₀ ω) a) s -
        deriv (barnesZeta (fun i : Option ι ↦ Option.elim i ω₀ ω) (a + (ω₀ : ℂ))) s =
      deriv (barnesZeta ω a) s := by
  have hω_opt : ∀ i : Option ι, Option.elim i ω₀ ω ≠ 0 :=
    fun | none => hω₀ | some i => hω i
  rw [show barnesZeta ω a = fun z ↦
        barnesZeta (fun i : Option ι ↦ Option.elim i ω₀ ω) a z -
          barnesZeta (fun i : Option ι ↦ Option.elim i ω₀ ω) (a + (ω₀ : ℂ)) z from
      funext fun z ↦ (barnesZeta_optionElim_sub hω hω₀ ha ha' ha₀ z).symm,
    deriv_fun_sub (differentiableAt_barnesZeta hω_opt ha hs)
      (differentiableAt_barnesZeta hω_opt ha' hs)]

/-- Derivative at `s = 0` of the `Option.elim` shift-difference recurrence for `barnesZeta` with
arbitrary nonzero real weights. -/
theorem deriv_barnesZeta_optionElim_sub_zero {ι : Type*} [Fintype ι] {ω : ι → ℝ}
    (hω : ∀ i, ω i ≠ 0) {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) {a : ℂ}
    (ha : 0 < (barnesEffectiveOffset (fun i : Option ι ↦ Option.elim i ω₀ ω) a).re)
    (ha' : 0 < (barnesEffectiveOffset (fun i : Option ι ↦ Option.elim i ω₀ ω)
      (a + (ω₀ : ℂ))).re)
    (ha₀ : 0 < (barnesEffectiveOffset ω a).re) :
    deriv (barnesZeta (fun i : Option ι ↦ Option.elim i ω₀ ω) a) 0 -
        deriv (barnesZeta (fun i : Option ι ↦ Option.elim i ω₀ ω) (a + (ω₀ : ℂ))) 0 =
      deriv (barnesZeta ω a) 0 :=
  deriv_barnesZeta_optionElim_sub hω hω₀ ha ha' ha₀ zero_ne_nat_cast_of_one_le

/-! ### 4. Multichoose Dirichlet series and Hurwitz zeta reductions -/

private lemma hasSum_barnesZeta_ones_multichoose (d : ℕ) {a s : ℂ}
    (ha : 0 < a.re) (hsre : (d : ℝ) < s.re) (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    HasSum (fun k : ℕ ↦ (d.multichoose k : ℂ) * (a + (k : ℂ)) ^ (-s))
      (barnesZeta (fun _ : Fin d ↦ (1 : ℝ)) a s) := by
  let F := fun k : ℕ ↦ (Finset.univ : Finset (Fin d)).finsuppAntidiag k
  let e : (Σ k : ℕ, ↥(F k)) ≃ (Fin d → ℕ) :=
    { toFun := fun p i ↦ p.2.1 i
      invFun := fun n ↦ ⟨∑ i : Fin d, n i, ⟨Finsupp.equivFunOnFinite.symm n,
        Finset.mem_finsuppAntidiag.mpr ⟨by simp, Finset.subset_univ _⟩⟩⟩
      left_inv := fun ⟨k, ⟨f, hf⟩⟩ ↦ by
        obtain rfl : ∑ i : Fin d, f i = k := (Finset.mem_finsuppAntidiag.mp hf).1
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext (by ext i; simp)))
      right_inv := fun n ↦ by ext i; simp }
  have hsig : HasSum (fun p : Σ k : ℕ, ↥(F k) ↦ (a + (p.1 : ℂ)) ^ (-s))
      (barnesZeta (fun _ : Fin d ↦ (1 : ℝ)) a s) :=
    ((Equiv.hasSum_iff e).mpr (hasSum_barnesZeta_of_pos (ω := fun _ : Fin d ↦ (1 : ℝ))
      (fun _ ↦ zero_lt_one) ha (by simpa using hsre) hs)).congr_fun fun ⟨k, ⟨f, hf⟩⟩ ↦ by
        dsimp [e]; simp only [mul_one, ← Nat.cast_sum, (Finset.mem_finsuppAntidiag.mp hf).1]
  exact hsig.sigma fun k ↦ by
    simpa [show (F k).card = d.multichoose k by
      simp [F, Finset.card_finsuppAntidiag_nat_eq_multichoose], nsmul_eq_mul] using
      (hasSum_fintype fun _ : ↥(F k) ↦ (a + (k : ℂ)) ^ (-s))

/-- Multichoose Dirichlet series for unit-weight Barnes zeta functions when `(d : ℝ) < s.re`
and `0 < a.re`. -/
theorem barnesZeta_ones_eq_tsum_multichoose (d : ℕ) {a s : ℂ}
    (ha : 0 < a.re) (hsre : (d : ℝ) < s.re) (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    barnesZeta (fun _ : Fin d ↦ (1 : ℝ)) a s =
      ∑' k : ℕ, (d.multichoose k : ℂ) * (a + (k : ℂ)) ^ (-s) :=
  (hasSum_barnesZeta_ones_multichoose d ha hsre hs).tsum_eq.symm

private lemma factorial_mul_multichoose_succ (d k : ℕ) :
    d.factorial * (d + 1).multichoose k = ∏ m ∈ Finset.range d, (k + m + 1) := by
  rw [Nat.multichoose_eq, show d + 1 + k - 1 = k + d by omega, Nat.choose_symm_add]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ]
    have hch := Nat.add_one_mul_choose_eq (k + d) d
    rw [show k + d + 1 = k + (d + 1) by omega] at hch
    calc (d + 1) * d.factorial * (k + (d + 1)).choose (d + 1)
        = d.factorial * ((k + (d + 1)).choose (d + 1) * (d + 1)) := by ring
      _ = d.factorial * ((k + (d + 1)) * (k + d).choose d) := by rw [← hch]
      _ = d.factorial * (k + d).choose d * (k + d + 1) := by ring

private lemma natDegree_unitShiftPoly_le (d : ℕ) (a : ℂ) :
    (∏ m ∈ Finset.range d, (Polynomial.X + Polynomial.C ((m + 1 : ℂ) - a))).natDegree ≤ d := by
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  simp_rw [Polynomial.natDegree_X_add_C]
  simp

private lemma eval_unitShiftPoly_add_nat (d k : ℕ) (a : ℂ) :
    (∏ m ∈ Finset.range d, (Polynomial.X + Polynomial.C ((m + 1 : ℂ) - a))).eval (a + (k : ℂ)) =
      (d.factorial : ℂ) * ((d + 1).multichoose k : ℂ) := by
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    show ∀ m : ℕ, a + (k : ℂ) + ((m + 1 : ℂ) - a) = ((k + m + 1 : ℕ) : ℂ) by
      intro m; push_cast; ring]
  rw [← Nat.cast_prod, ← factorial_mul_multichoose_succ d k, Nat.cast_mul]

/-- General reduction of the unit-weight Barnes zeta function of dimension `d + 1` to
`HurwitzZeta.complexHurwitzZeta` on `{s : ℂ | ∀ n : ℕ, 1 ≤ n → s ≠ n}` for `0 < a.re`. -/
theorem barnesZeta_unit_eq_sum_complexHurwitzZeta (d : ℕ) {a : ℂ} (ha : 0 < a.re)
    {s : ℂ} (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    barnesZeta (fun _ : Fin (d + 1) ↦ (1 : ℝ)) a s =
      ∑ j ∈ Finset.range (d + 1),
        (((∏ m ∈ Finset.range d, (Polynomial.X + Polynomial.C ((m + 1 : ℂ) - a))).coeff j) /
          (d.factorial : ℂ)) *
        HurwitzZeta.complexHurwitzZeta (s - (j : ℂ)) a := by
  let P : Polynomial ℂ := ∏ m ∈ Finset.range d, (Polynomial.X + Polynomial.C ((m + 1 : ℂ) - a))
  let U : Set ℂ := {z : ℂ | ∀ n : ℕ, 1 ≤ n → z ≠ (n : ℂ)}
  have hLHS : AnalyticOnNhd ℂ (barnesZeta (fun _ : Fin (d + 1) ↦ (1 : ℝ)) a) U :=
    analyticOnNhd_barnesZeta_of_ne_nat (fun _ ↦ one_ne_zero)
      (by rwa [barnesEffectiveOffset_of_nonneg fun _ ↦ zero_le_one])
  have hRHS_term : ∀ j : ℕ, AnalyticOnNhd ℂ (fun z : ℂ ↦
      (P.coeff j / (d.factorial : ℂ)) * HurwitzZeta.complexHurwitzZeta (z - (j : ℂ)) a) U :=
    fun j ↦ (DifferentiableOn.analyticOnNhd (s := {((j + 1 : ℕ) : ℂ)}ᶜ) (fun z hz ↦
      (((HurwitzZeta.differentiableAt_complexHurwitzZeta_of_re_pos ha (fun h ↦
          hz (Set.mem_singleton_iff.mpr (by dsimp at h; push_cast; linear_combination h)))).comp z
        (differentiableAt_id.sub_const (j : ℂ))).const_mul _).differentiableWithinAt)
      isOpen_compl_singleton).mono fun z hz heq ↦
        hz (j + 1) (by omega) (Set.mem_singleton_iff.mp heq)
  have hRHS : AnalyticOnNhd ℂ (fun z : ℂ ↦ ∑ j ∈ Finset.range (d + 1),
      (P.coeff j / (d.factorial : ℂ)) * HurwitzZeta.complexHurwitzZeta (z - (j : ℂ)) a) U :=
    Finset.analyticOnNhd_fun_sum _ fun j _ ↦ hRHS_term j
  have hmid : (((d + 1 : ℕ) : ℂ) + 1 / 2) ∈ U :=
    (re_gt_and_ne_nat_of_mem_ball (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))).2
  have hev : barnesZeta (fun _ : Fin (d + 1) ↦ (1 : ℝ)) a =ᶠ[𝓝 (((d + 1 : ℕ) : ℂ) + 1 / 2)]
      fun z : ℂ ↦ ∑ j ∈ Finset.range (d + 1),
        (P.coeff j / (d.factorial : ℂ)) * HurwitzZeta.complexHurwitzZeta (z - (j : ℂ)) a := by
    filter_upwards [Metric.ball_mem_nhds (((d + 1 : ℕ) : ℂ) + 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 4)] with z hz
    obtain ⟨hz_gt, hz_ne⟩ := re_gt_and_ne_nat_of_mem_ball hz
    have hB := hasSum_barnesZeta_ones_multichoose (d + 1) ha (by simpa using hz_gt) hz_ne
    have hH : ∀ j ∈ Finset.range (d + 1), HasSum
        (fun k : ℕ ↦ (P.coeff j / (d.factorial : ℂ)) * ((k : ℂ) + a) ^ (-(z - (j : ℂ))))
        ((P.coeff j / (d.factorial : ℂ)) * HurwitzZeta.complexHurwitzZeta (z - (j : ℂ)) a) :=
      fun j hj ↦ by
        have hj_le : (j : ℝ) ≤ d := by
          exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hre : 1 < (z - (j : ℂ)).re := by
          rw [sub_re, natCast_re]
          rw [Nat.cast_add, Nat.cast_one] at hz_gt
          linarith
        exact (HurwitzZeta.hasSum_complexHurwitzZeta_of_one_lt_re hre a).mul_left _
    have hsum := hasSum_sum hH
    have hterm : ∀ k : ℕ, (∑ j ∈ Finset.range (d + 1),
          (P.coeff j / (d.factorial : ℂ)) * ((k : ℂ) + a) ^ (-(z - (j : ℂ)))) =
        ((d + 1).multichoose k : ℂ) * (a + (k : ℂ)) ^ (-z) := fun k ↦ by
      have ha_ne : a + (k : ℂ) ≠ 0 := fun h0 ↦ by
        have hre := congrArg Complex.re h0
        rw [add_re, natCast_re, zero_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hpow : ∀ j : ℕ, ((k : ℂ) + a) ^ (-(z - (j : ℂ))) =
          (a + (k : ℂ)) ^ j * (a + (k : ℂ)) ^ (-z) := fun j ↦ by
        rw [add_comm (k : ℂ) a, show -(z - (j : ℂ)) = (j : ℂ) + (-z) by ring,
          Complex.cpow_add _ _ ha_ne, Complex.cpow_natCast]
      simp_rw [hpow]
      have hP_eval : ∑ j ∈ Finset.range (d + 1), P.coeff j * (a + (k : ℂ)) ^ j =
          P.eval (a + (k : ℂ)) :=
        (Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (natDegree_unitShiftPoly_le d a)
          (Nat.lt_succ_self d)) (a + (k : ℂ))).symm
      have hfac_ne : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      calc ∑ j ∈ Finset.range (d + 1),
              (P.coeff j / (d.factorial : ℂ)) * ((a + (k : ℂ)) ^ j * (a + (k : ℂ)) ^ (-z))
          = (∑ j ∈ Finset.range (d + 1), P.coeff j * (a + (k : ℂ)) ^ j) / (d.factorial : ℂ) *
              (a + (k : ℂ)) ^ (-z) := by
            rw [Finset.sum_div, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = P.eval (a + (k : ℂ)) / (d.factorial : ℂ) * (a + (k : ℂ)) ^ (-z) := by
            rw [hP_eval]
        _ = ((d + 1).multichoose k : ℂ) * (a + (k : ℂ)) ^ (-z) := by
            rw [eval_unitShiftPoly_add_nat d k a, mul_div_cancel_left₀ _ hfac_ne]
    exact hB.unique (hsum.congr_fun fun k ↦ (hterm k).symm)
  exact hLHS.eqOn_of_preconnected_of_eventuallyEq hRHS isPreconnected_barnesZetaDomain hmid hev hs

/-- General reduction of the unit-weight Barnes zeta function of dimension `d + 1` to
`HurwitzZeta.hurwitzZeta` on `{s : ℂ | ∀ n : ℕ, 1 ≤ n → s ≠ n}` for `a ∈ Set.Ioc 0 1`. -/
theorem barnesZeta_unit_eq_sum_hurwitzZeta (d : ℕ) {a : ℝ} (ha : a ∈ Set.Ioc 0 1)
    {s : ℂ} (hs : ∀ n : ℕ, 1 ≤ n → s ≠ (n : ℂ)) :
    barnesZeta (fun _ : Fin (d + 1) ↦ (1 : ℝ)) (a : ℂ) s =
      ∑ j ∈ Finset.range (d + 1),
        (((∏ m ∈ Finset.range d,
            (Polynomial.X + Polynomial.C ((m + 1 : ℂ) - (a : ℂ)))).coeff j) /
          (d.factorial : ℂ)) *
        HurwitzZeta.hurwitzZeta (a : UnitAddCircle) (s - (j : ℂ)) := by
  rw [barnesZeta_unit_eq_sum_complexHurwitzZeta d (by simpa using ha.1) hs]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsj : s - (j : ℂ) ≠ 1 := fun h ↦ hs (j + 1) (by omega) (by push_cast; linear_combination h)
  rw [HurwitzZeta.complexHurwitzZeta_ofReal_eq_hurwitzZeta ha hsj]

end PaperLib.BarnesZeta
