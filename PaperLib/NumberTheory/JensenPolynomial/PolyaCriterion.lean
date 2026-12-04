module

public import PaperLib.NumberTheory.JensenPolynomial.PolyaEffective

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Topology.Algebra.InfiniteSum.Field
import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# Polya's Hyperbolicity Criterion for the Riemann Hypothesis

This module proves the converse direction of Polya's hyperbolicity criterion via locally uniform
convergence of $J_\gamma^{d, 0}(-\tau^2 / d)$ to $8\,\xi(1/2 + i\tau)$ and Hurwitz's theorem on
the upper half-plane, assembling both forms of Polya's equivalence.

## Main declarations

* `riemannHypothesis_of_forall_isHyperbolic_jensenPoly_zero`.
* `riemannHypothesis_iff_forall_isHyperbolic_jensenPoly`.
* `riemannHypothesis_iff_forall_isHyperbolic_jensenPoly_zero`.
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Polynomial

private lemma exists_jensenPoly_tail_and_prefix_bound {R ε : ℝ} (hR_pos : 0 < R) (hε : 0 < ε) :
    Summable (fun j : ℕ ↦ (riemannXiGamma j / (j.factorial : ℝ)) * R ^ (2 * j)) ∧
    ∃ J : ℕ,
      (∑' j : ℕ, (riemannXiGamma (j + J) / ((j + J).factorial : ℝ)) * R ^ (2 * (j + J))) <
        ε / 4 ∧
      Tendsto (fun d : ℕ ↦ ∑ j ∈ Finset.range J,
        |(1 - (((d + 1).descFactorial j : ℝ) / ((d + 1 : ℕ) : ℝ) ^ j))| *
          ((riemannXiGamma j / (j.factorial : ℝ)) * R ^ (2 * j))) atTop (𝓝 0) := by
  have hmaj_sum :
      Summable (fun j : ℕ ↦ (riemannXiGamma j / (j.factorial : ℝ)) * R ^ (2 * j)) := by
    have hc := (hasSum_riemannXiGamma (R : ℂ)).summable.norm
    refine hc.congr fun j ↦ ?_
    rw [norm_mul, norm_div, Complex.norm_of_nonneg (riemannXiGamma_pos j).le,
      Complex.norm_natCast, norm_pow, Complex.norm_of_nonneg hR_pos.le]
  have htail_lim : Tendsto
      (fun J : ℕ ↦ ∑' j : ℕ,
        (riemannXiGamma (j + J) / ((j + J).factorial : ℝ)) * R ^ (2 * (j + J)))
      atTop (𝓝 0) := by
    have hpartial := hmaj_sum.hasSum.tendsto_sum_nat
    have hdiff := (tendsto_const_nhds (x := ∑' j : ℕ,
      (riemannXiGamma j / (j.factorial : ℝ)) * R ^ (2 * j))).sub hpartial
    rw [sub_self] at hdiff
    refine hdiff.congr fun J ↦ ?_
    have hsh := (hasSum_nat_add_iff' J).mpr hmaj_sum.hasSum
    exact hsh.tsum_eq.symm
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp htail_lim (ε / 4) (by positivity)
  have htail_lt : (∑' j : ℕ,
      (riemannXiGamma (j + J) / ((j + J).factorial : ℝ)) * R ^ (2 * (j + J))) < ε / 4 := by
    have h0 := hJ J le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦
      mul_nonneg (div_nonneg (riemannXiGamma_pos _).le (by positivity)) (by positivity))] at h0
    exact h0
  have hprefix_lim : Tendsto
      (fun d : ℕ ↦ ∑ j ∈ Finset.range J,
        |(1 - (((d + 1).descFactorial j : ℝ) / ((d + 1 : ℕ) : ℝ) ^ j))| *
          ((riemannXiGamma j / (j.factorial : ℝ)) * R ^ (2 * j)))
      atTop (𝓝 0) := by
    have hterm0 : ∀ j : ℕ,
        Tendsto (fun d : ℕ ↦
          |(1 - (((d + 1).descFactorial j : ℝ) / ((d + 1 : ℕ) : ℝ) ^ j))| *
            ((riemannXiGamma j / (j.factorial : ℝ)) * R ^ (2 * j)))
          atTop (𝓝 0) := by
      intro j
      have hdesc_lim : Tendsto
          (fun d : ℕ ↦ ((d + 1).descFactorial j : ℝ) / ((d + 1 : ℕ) : ℝ) ^ j)
          atTop (𝓝 1) := by
        induction j with
        | zero => simp
        | succ j ih =>
          have hfactor : Tendsto
              (fun d : ℕ ↦ (((d + 1 - j : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
            have hev : (fun d : ℕ ↦ (((d + 1 - j : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ))) =ᶠ[atTop]
                fun d : ℕ ↦ 1 - (j : ℝ) * (((d + 1 : ℕ) : ℝ))⁻¹ := by
              filter_upwards [eventually_ge_atTop j] with d hd
              have hd_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              rw [Nat.cast_sub (by omega : j ≤ d + 1)]
              field_simp [hd_ne]
            refine Tendsto.congr' hev.symm ?_
            have hinv : Tendsto (fun d : ℕ ↦ (((d + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp
                (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
            simpa using tendsto_const_nhds.sub (hinv.const_mul (j : ℝ))
          have hmul := ih.mul hfactor
          rw [mul_one] at hmul
          refine hmul.congr fun d ↦ ?_
          rw [Nat.descFactorial_succ, pow_succ, Nat.cast_mul]
          ring
      have hsub0 : Tendsto
          (fun d : ℕ ↦ (1 : ℝ) - ((d + 1).descFactorial j : ℝ) / ((d + 1 : ℕ) : ℝ) ^ j)
          atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdesc_lim
      have habs0 : Tendsto
          (fun d : ℕ ↦ |(1 : ℝ) - ((d + 1).descFactorial j : ℝ) / ((d + 1 : ℕ) : ℝ) ^ j|)
          atTop (𝓝 0) := by
        have h := (continuous_abs.tendsto (0 : ℝ)).comp hsub0
        rw [abs_zero] at h
        exact h.congr fun _ ↦ rfl
      simpa using habs0.mul_const ((riemannXiGamma j / (j.factorial : ℝ)) * R ^ (2 * j))
    have hsum_zero : ∀ m : ℕ,
        Tendsto (fun d : ℕ ↦ ∑ j ∈ Finset.range m,
          |(1 - (((d + 1).descFactorial j : ℝ) / ((d + 1 : ℕ) : ℝ) ^ j))| *
            ((riemannXiGamma j / (j.factorial : ℝ)) * R ^ (2 * j)))
          atTop (𝓝 0) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        have hadd := ihm.add (hterm0 m)
        rw [add_zero] at hadd
        exact hadd.congr fun d ↦ (Finset.sum_range_succ _ m).symm
    exact hsum_zero J
  exact ⟨hmaj_sum, J, htail_lt, hprefix_lim⟩

private lemma tendstoLocallyUniformlyOn_jensenPoly_riemannXi :
    TendstoLocallyUniformlyOn
      (fun (d : ℕ) (τ : ℂ) ↦
        Polynomial.aeval (-τ ^ 2 / ((d + 1 : ℕ) : ℂ))
          (Polynomial.jensenPoly riemannXiGamma (d + 1) 0))
      (fun τ : ℂ ↦ 8 * riemannXi (1 / 2 + Complex.I * τ))
      atTop Set.univ := by
  let F : ℕ → ℂ → ℂ := fun d τ ↦
    Polynomial.aeval (-τ ^ 2 / ((d + 1 : ℕ) : ℂ)) (Polynomial.jensenPoly riemannXiGamma (d + 1) 0)
  let g : ℂ → ℂ := fun τ ↦ 8 * riemannXi (1 / 2 + Complex.I * τ)
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  set R : ℝ := max M 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨hmaj_sum, J, htail_lt, hprefix_lim⟩ := exists_jensenPoly_tail_and_prefix_bound hR_pos hε
  filter_upwards [eventually_ge_atTop J,
    Metric.tendsto_nhds.mp hprefix_lim (ε / 2) (by positivity)] with d hdJ hpre τ hτK
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (abs_nonneg _)
      (mul_nonneg (div_nonneg (riemannXiGamma_pos j).le (Nat.cast_nonneg _))
        (pow_nonneg hR_pos.le _)))] at hpre
  have hτR : ‖τ‖ ≤ R := by
    have h1 := Metric.mem_closedBall.mp (hM hτK)
    rw [dist_zero_right] at h1
    exact h1.trans (le_max_left M 1)
  have hF_sum : F d τ = ∑ j ∈ Finset.range (d + 2),
      ((((d + 1).descFactorial j : ℝ) / ((d + 1 : ℕ) : ℝ) ^ j : ℝ) : ℂ) *
        (((riemannXiGamma j : ℂ) / (j.factorial : ℂ)) * (Complex.I * τ) ^ (2 * j)) := by
    dsimp only [F]
    rw [Polynomial.jensenPoly_def, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [zero_add, Polynomial.aeval_monomial, Complex.coe_algebraMap]
    have hpow_I : (Complex.I * τ) ^ (2 * j) = (-τ ^ 2) ^ j := by
      rw [pow_mul, mul_pow, Complex.I_sq]; ring
    rw [hpow_I, div_pow]
    have hdesc :
        (((d + 1).choose j : ℝ) * (j.factorial : ℝ)) = ((d + 1).descFactorial j : ℝ) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]; push_cast; rfl
    have hjf_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hd_ne : (((d + 1 : ℕ) : ℂ) ^ j) ≠ 0 :=
      pow_ne_zero j (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d))
    have hdescC : (((d + 1).choose j : ℂ) * (j.factorial : ℂ)) =
        (((d + 1).descFactorial j : ℝ) : ℂ) := by exact_mod_cast hdesc
    push_cast
    field_simp [hjf_ne, hd_ne]
    linear_combination ((riemannXiGamma j : ℂ) * (-τ ^ 2) ^ j) * hdescC
  have hg_has := hasSum_riemannXiGamma (Complex.I * τ)
  let term : ℕ → ℂ := fun j ↦
    ((riemannXiGamma j : ℂ) / (j.factorial : ℂ)) * (Complex.I * τ) ^ (2 * j)
  let wt : ℕ → ℝ := fun j ↦ ((d + 1).descFactorial j : ℝ) / ((d + 1 : ℕ) : ℝ) ^ j
  have hwt_bd : ∀ j : ℕ, 0 ≤ wt j ∧ wt j ≤ 1 := by
    intro j
    dsimp only [wt]
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.descFactorial_le_pow (d + 1) j
  have hterm_norm : ∀ j : ℕ,
      ‖term j‖ ≤ (riemannXiGamma j / (j.factorial : ℝ)) * R ^ (2 * j) := by
    intro j
    dsimp only [term]
    rw [norm_mul, norm_div, Complex.norm_of_nonneg (riemannXiGamma_pos j).le,
      Complex.norm_natCast, norm_pow, norm_mul, Complex.norm_I, one_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg τ) hτR _)
      (div_nonneg (riemannXiGamma_pos j).le (by positivity))
  have hg_shift := (hasSum_nat_add_iff' J).mpr hg_has
  have hg_split : g τ = (∑ j ∈ Finset.range J, term j) + ∑' k : ℕ, term (k + J) := by
    dsimp only [g, term]
    linear_combination -hg_shift.tsum_eq
  have hF_split : F d τ = (∑ j ∈ Finset.range J, (wt j : ℂ) * term j) +
      ∑ j ∈ Finset.Ico J (d + 2), (wt j : ℂ) * term j := by
    rw [hF_sum, ← Finset.sum_range_add_sum_Ico _ (by omega : J ≤ d + 2)]
  rw [dist_eq_norm]
  change ‖g τ - F d τ‖ < ε
  rw [hg_split, hF_split]
  have hdiff_rew : ((∑ j ∈ Finset.range J, term j) + ∑' k : ℕ, term (k + J)) -
      ((∑ j ∈ Finset.range J, (wt j : ℂ) * term j) +
        ∑ j ∈ Finset.Ico J (d + 2), (wt j : ℂ) * term j) =
      (∑ j ∈ Finset.range J, ((1 - wt j : ℝ) : ℂ) * term j) +
        (∑' k : ℕ, term (k + J)) -
        (∑ j ∈ Finset.Ico J (d + 2), (wt j : ℂ) * term j) := by
    have halg : ∀ u v w y : ℂ, u + v - (w + y) = (u - w) + v - y := fun _ _ _ _ ↦ by ring
    rw [halg, ← Finset.sum_sub_distrib]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast; ring
  rw [hdiff_rew]
  have hb1 : ‖∑ j ∈ Finset.range J, ((1 - wt j : ℝ) : ℂ) * term j‖ < ε / 2 := by
    refine (norm_sum_le _ _).trans_lt (lt_of_le_of_lt ?_ hpre)
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hterm_norm j) (abs_nonneg _)
  have hmaj_tail : Summable (fun k : ℕ ↦
      (riemannXiGamma (k + J) / ((k + J).factorial : ℝ)) * R ^ (2 * (k + J))) :=
    (summable_nat_add_iff J).mpr hmaj_sum
  have hb2 : ‖∑' k : ℕ, term (k + J)‖ < ε / 4 := by
    have hts := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ hterm_norm (k + J)) hmaj_tail
    exact ((norm_tsum_le_tsum_norm hts).trans
      (Summable.tsum_le_tsum (fun k ↦ hterm_norm (k + J)) hts hmaj_tail)).trans_lt htail_lt
  have hb3 : ‖∑ j ∈ Finset.Ico J (d + 2), (wt j : ℂ) * term j‖ < ε / 4 := by
    have hle1 : ‖∑ j ∈ Finset.Ico J (d + 2), (wt j : ℂ) * term j‖ ≤
        ∑ k ∈ Finset.range (d + 2 - J),
          (riemannXiGamma (k + J) / ((k + J).factorial : ℝ)) * R ^ (2 * (k + J)) := by
      calc
        ‖∑ j ∈ Finset.Ico J (d + 2), (wt j : ℂ) * term j‖
          ≤ ∑ j ∈ Finset.Ico J (d + 2), ‖(wt j : ℂ) * term j‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.Ico J (d + 2),
              (riemannXiGamma j / (j.factorial : ℝ)) * R ^ (2 * j) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_mul, Complex.norm_of_nonneg (hwt_bd j).1]
            calc
              wt j * ‖term j‖ ≤ 1 * ((riemannXiGamma j / (j.factorial : ℝ)) * R ^ (2 * j)) :=
                mul_le_mul (hwt_bd j).2 (hterm_norm j) (norm_nonneg _) zero_le_one
              _ = _ := one_mul _
        _ = ∑ k ∈ Finset.range (d + 2 - J),
              (riemannXiGamma (k + J) / ((k + J).factorial : ℝ)) * R ^ (2 * (k + J)) := by
            rw [Finset.sum_Ico_eq_sum_range]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm J k]
    have hle2 : (∑ k ∈ Finset.range (d + 2 - J),
          (riemannXiGamma (k + J) / ((k + J).factorial : ℝ)) * R ^ (2 * (k + J))) ≤
        ∑' k : ℕ, (riemannXiGamma (k + J) / ((k + J).factorial : ℝ)) * R ^ (2 * (k + J)) :=
      sum_le_hasSum _ (fun _ _ ↦
        mul_nonneg (div_nonneg (riemannXiGamma_pos _).le (by positivity))
          (by positivity)) hmaj_tail.hasSum
    exact (hle1.trans hle2).trans_lt htail_lt
  have htri1 := norm_sub_le
    ((∑ j ∈ Finset.range J, ((1 - wt j : ℝ) : ℂ) * term j) + ∑' k : ℕ, term (k + J))
    (∑ j ∈ Finset.Ico J (d + 2), (wt j : ℂ) * term j)
  have htri2 := norm_add_le
    (∑ j ∈ Finset.range J, ((1 - wt j : ℝ) : ℂ) * term j)
    (∑' k : ℕ, term (k + J))
  linarith

/-- **Converse Direction of Polya's Criterion**: if $J_\gamma^{d, 0}(X)$ is hyperbolic for every
$d \ge 1$, then `RiemannHypothesis` holds. -/
theorem riemannHypothesis_of_forall_isHyperbolic_jensenPoly_zero
    (hhyp : ∀ d : ℕ, 1 ≤ d → (Polynomial.jensenPoly riemannXiGamma d 0).IsHyperbolic) :
    RiemannHypothesis := by
  let F : ℕ → ℂ → ℂ := fun d τ ↦
    Polynomial.aeval (-τ ^ 2 / ((d + 1 : ℕ) : ℂ)) (Polynomial.jensenPoly riemannXiGamma (d + 1) 0)
  let g : ℂ → ℂ := fun τ ↦ 8 * riemannXi (1 / 2 + Complex.I * τ)
  have hF_lu : TendstoLocallyUniformlyOn F g atTop Set.univ :=
    tendstoLocallyUniformlyOn_jensenPoly_riemannXi
  let Ω : Set ℂ := {τ : ℂ | 0 < τ.im}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_im
  have hΩ_conn : IsPreconnected Ω := by
    refine Convex.isPreconnected ?_
    intro u hu v hv a b ha hb hab
    change 0 < (a • u + b • v).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; rw [zero_mul, zero_add, one_mul]; exact hv
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hu) (mul_nonneg hb (le_of_lt hv))
  have hF_zero_free : ∀ d : ℕ, ∀ τ ∈ Ω, F d τ ≠ 0 := by
    intro d τ (hτ_im : 0 < τ.im) h0
    dsimp only [F] at h0
    have hd_hyp := hhyp (d + 1) (Nat.succ_pos d)
    have hreal := hd_hyp.2 (-τ ^ 2 / ((d + 1 : ℕ) : ℂ)) h0
    set x : ℝ := (-τ ^ 2 / ((d + 1 : ℕ) : ℂ)).re
    have hx_eq : -τ ^ 2 / ((d + 1 : ℕ) : ℂ) = (x : ℂ) := Complex.ext rfl hreal
    have hx_eval : (Polynomial.jensenPoly riemannXiGamma (d + 1) 0).eval x = 0 := by
      rw [← Complex.ofReal_eq_zero]
      have hmap : (((Polynomial.jensenPoly riemannXiGamma (d + 1) 0).eval x : ℝ) : ℂ) =
          Polynomial.aeval (x : ℂ) (Polynomial.jensenPoly riemannXiGamma (d + 1) 0) := by
        rw [Polynomial.eval_eq_sum_range, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
          Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Complex.coe_algebraMap, Polynomial.coeff_jensenPoly]
        split_ifs <;> push_cast <;> ring
      rw [hmap, ← hx_eq]
      exact h0
    have hx_neg : x < 0 := by
      by_contra hx_nn
      have hx0 : 0 ≤ x := not_lt.mp hx_nn
      have hpos_sum : 0 < (Polynomial.jensenPoly riemannXiGamma (d + 1) 0).eval x := by
        rw [Polynomial.jensenPoly_def, Polynomial.eval_finsetSum, Finset.sum_range_succ']
        have htail_nn : 0 ≤ ∑ k ∈ Finset.range (d + 1),
            (Polynomial.monomial (k + 1)
              (((d + 1).choose (k + 1) : ℝ) * riemannXiGamma (0 + (k + 1)))).eval x := by
          refine Finset.sum_nonneg fun k _ ↦ ?_
          rw [Polynomial.eval_monomial]
          have h1 : 0 ≤ ((d + 1).choose (k + 1) : ℝ) := by positivity
          have h2 : 0 ≤ riemannXiGamma (0 + (k + 1)) := (riemannXiGamma_pos _).le
          exact mul_nonneg (mul_nonneg h1 h2) (pow_nonneg hx0 _)
        simp only [Polynomial.eval_monomial] at htail_nn ⊢
        simp only [Nat.choose_zero_right, Nat.cast_one, add_zero, one_mul, pow_zero, mul_one]
        linarith [riemannXiGamma_pos 0, htail_nn]
      exact hpos_sum.ne' hx_eval
    have hτ2 : τ ^ 2 = ((-(d + 1 : ℝ) * x : ℝ) : ℂ) := by
      have hd_ne : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
      have h1 := (div_eq_iff hd_ne).mp hx_eq
      push_cast at h1 ⊢
      linear_combination -h1
    have hτ2_im : 2 * τ.re * τ.im = 0 := by
      have h := congrArg Complex.im hτ2
      rw [sq, Complex.mul_im, Complex.ofReal_im] at h
      linarith
    have hτ_re0 : τ.re = 0 := by
      rcases mul_eq_zero.mp hτ2_im with h2re | him0
      · linarith
      · exact False.elim (hτ_im.ne' him0)
    have hτ2_re := congrArg Complex.re hτ2
    rw [sq, Complex.mul_re, hτ_re0, Complex.ofReal_re] at hτ2_re
    have hpos_rhs : 0 < -(d + 1 : ℝ) * x := mul_pos_of_neg_of_neg (by linarith) hx_neg
    nlinarith
  have hF_diff : ∀ᶠ d : ℕ in atTop, DifferentiableOn ℂ (F d) Ω := by
    refine Eventually.of_forall fun d ↦ ?_
    have hquad : Differentiable ℂ (fun τ : ℂ ↦ -τ ^ 2 / ((d + 1 : ℕ) : ℂ)) := by fun_prop
    let P_C : ℂ[X] :=
      (Polynomial.jensenPoly riemannXiGamma (d + 1) 0).map (algebraMap ℝ ℂ)
    have hd_comp : Differentiable ℂ (fun τ : ℂ ↦ P_C.eval (-τ ^ 2 / ((d + 1 : ℕ) : ℂ))) :=
      P_C.differentiable.comp hquad
    have hF_eq : F d = fun τ : ℂ ↦ P_C.eval (-τ ^ 2 / ((d + 1 : ℕ) : ℂ)) := by
      ext τ
      dsimp only [F, P_C]
      rw [Polynomial.eval_map, Polynomial.aeval_def]
    rw [hF_eq]
    exact hd_comp.differentiableOn
  have hF_lu_Ω : TendstoLocallyUniformlyOn F g atTop Ω :=
    hF_lu.mono (subset_univ Ω)
  have hne_freq : ∃ᶠ d : ℕ in atTop, ∀ τ ∈ Ω, F d τ ≠ 0 :=
    (Eventually.of_forall hF_zero_free).frequently
  have hg_zero_free : ∀ τ ∈ Ω, g τ ≠ 0 := by
    rcases TauCeti.hurwitz hΩ_open hΩ_conn hF_diff hF_lu_Ω hne_freq with h_nz | h_all0
    · exact h_nz
    · exfalso
      have hmem : Complex.I / 2 ∈ Ω := by change 0 < (Complex.I / 2).im; simp
      have h0 := h_all0 (Complex.I / 2) hmem
      dsimp only [g] at h0
      have harg : (1 / 2 : ℂ) + Complex.I * (Complex.I / 2) = 0 := by
        rw [← mul_div_assoc, Complex.I_mul_I]; ring
      rw [harg, riemannXi_zero] at h0
      norm_num at h0
  rw [riemannHypothesis_iff_criticalStrip]
  intro s hs0 hs1 hζ
  have hxi0 : riemannXi s = 0 := (riemannXi_eq_zero_iff_riemannZeta_eq_zero hs0 hs1).mpr hζ
  have hhalf_re : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
  have hhalf_im : ((1 / 2 : ℂ)).im = 0 := by norm_num
  by_contra hne_half
  rcases lt_or_gt_of_ne hne_half with hlt | hgt
  · let τ : ℂ := -Complex.I * (s - 1 / 2)
    have hτ_im : 0 < τ.im := by
      dsimp only [τ]
      simp only [Complex.mul_im, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im,
        Complex.sub_re, Complex.sub_im, hhalf_re, hhalf_im]
      linarith
    have hs_τ : (1 / 2 : ℂ) + Complex.I * τ = s := by
      dsimp only [τ]
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
      ring
    apply hg_zero_free τ hτ_im
    dsimp only [g]
    rw [hs_τ, hxi0, mul_zero]
  · let τ : ℂ := -Complex.I * ((1 - s) - 1 / 2)
    have hτ_im : 0 < τ.im := by
      dsimp only [τ]
      simp only [Complex.mul_im, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im,
        Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hhalf_re, hhalf_im]
      linarith
    have hs_τ : (1 / 2 : ℂ) + Complex.I * τ = 1 - s := by
      dsimp only [τ]
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
      ring
    apply hg_zero_free τ hτ_im
    dsimp only [g]
    rw [hs_τ, riemannXi_one_sub, hxi0, mul_zero]

/-- **Polya's Hyperbolicity Criterion**:
`RiemannHypothesis` is equivalent to the hyperbolicity of $J_\gamma^{d, n}(X)$ for all
$d, n \in \mathbb{N}$. -/
theorem riemannHypothesis_iff_forall_isHyperbolic_jensenPoly :
    RiemannHypothesis ↔
      ∀ d n : ℕ, (Polynomial.jensenPoly riemannXiGamma d n).IsHyperbolic :=
  ⟨fun hRH d n ↦ isHyperbolic_jensenPoly_riemannXiGamma_of_riemannHypothesis hRH d n,
    fun h ↦ riemannHypothesis_of_forall_isHyperbolic_jensenPoly_zero fun d _ ↦ h d 0⟩

/-- **Shift-Zero Form of Polya's Hyperbolicity Criterion**:
`RiemannHypothesis` is equivalent to the hyperbolicity of $J_\gamma^{d, 0}(X)$ for all
$d \ge 1$. -/
theorem riemannHypothesis_iff_forall_isHyperbolic_jensenPoly_zero :
    RiemannHypothesis ↔
      ∀ d : ℕ, 1 ≤ d → (Polynomial.jensenPoly riemannXiGamma d 0).IsHyperbolic :=
  ⟨fun hRH d _ ↦ isHyperbolic_jensenPoly_riemannXiGamma_of_riemannHypothesis hRH d 0,
    riemannHypothesis_of_forall_isHyperbolic_jensenPoly_zero⟩
