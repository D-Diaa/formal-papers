module

public import PaperLib.InformationTheory.Coding.EntropyTail
public import PaperLib.InformationTheory.Coding.EmpiricalRowTypes
public import Mathlib.Algebra.Group.Indicator
public import Mathlib.InformationTheory.Hamming

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greedy Basis and Product-Measure Transition Bounds for Span-Clustered Subspaces

This module develops the analytic and linear-algebraic building blocks used in the
Guruswami–Håstad–Kopparty (GHK 2011) list-decoding bound for random linear codes:

* `qaryEntropy_half_gap`: the entropy gap `h_q(ρ) - h_q(ρ / 2) ≥ ρ / (8 log q)`.
* `kl_ge_sq_div_two_mul`: the elementary KL lower bound `D_KL(ρ ‖ m) ≥ (m - ρ)^2 / (2 m)`.
* `muRho` and `muRho_transition_prob_le`: the `q`-ary noise measure `μ_ρ` and the Chernoff/KL
  transition bound
  `Pr_{v ~ μ_ρ^n}[wt(y + a • v) ≤ ρ] ≤ q ^ (-n * min(ρ, (1 - 1/q - ρ)^2) / (256 log q))`
  for `wt(y) ≥ ρ / 2` and `a ≠ 0`.
* `exists_greedy_basis_heavy`: greedy-basis construction on a spanning subset `S ⊆ Fin m → F`
  yielding `|S| ≤ q ^ (2 * r + 1) * m` where `r` counts heavy steps.
* `exists_basis_split_of_span_eq_top` and `sum_muRho_prod_le`: basis splitting and product-measure
  chain rule for `μ_ρ^n`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.InformationTheory.Coding.muRho`: the `q`-ary product noise PMF `μ_ρ` on `F`.

## Main results

* `PaperLib.InformationTheory.Coding.qaryEntropy_half_gap`
* `PaperLib.InformationTheory.Coding.kl_ge_sq_div_two_mul`
* `PaperLib.InformationTheory.Coding.muRho_transition_prob_le`
* `PaperLib.InformationTheory.Coding.exists_greedy_basis_heavy`
* `PaperLib.InformationTheory.Coding.exists_basis_split_of_span_eq_top`
* `PaperLib.InformationTheory.Coding.sum_muRho_prod_le`

## References

* V. Guruswami, J. Håstad, and S. Kopparty, *On the list-decodability of random linear codes*,
  IEEE Trans. Inform. Theory 57(2), 2011, pp. 718–725. doi:10.1109/TIT.2010.2095170.

## Tags

random linear codes, list decoding, GHK, greedy basis, Chernoff bound, coding theory
-/

public section

namespace PaperLib.InformationTheory.Coding

section GHKTransition

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The `q`-ary entropy gap lower bound `h_q(ρ) - h_q(ρ / 2) ≥ ρ / (8 * log q)`. -/
theorem qaryEntropy_half_gap {q : ℕ} (hq : 2 ≤ q) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1 - 1 / (q : ℝ)) :
    ρ / (8 * Real.log (q : ℝ)) ≤
      Real.qaryEntropyBase q ρ - Real.qaryEntropyBase q (ρ / 2) := by
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hqR
  rw [← Real.qaryEntropyReal_natCast, ← Real.qaryEntropyReal_natCast]
  have hmono : Real.qaryEntropyReal (q : ℝ) (3 * ρ / 4) ≤ Real.qaryEntropyReal (q : ℝ) ρ :=
    (Real.qaryEntropyReal_strictMonoOn hqR).monotoneOn
      ⟨by linarith, by linarith⟩ ⟨hρ0.le, hρ1.le⟩ (by linarith)
  have hmvt : ∃ c ∈ Set.Ioo (ρ / 2) (3 * ρ / 4),
      deriv (Real.qaryEntropyReal (q : ℝ)) c =
        (Real.qaryEntropyReal (q : ℝ) (3 * ρ / 4) - Real.qaryEntropyReal (q : ℝ) (ρ / 2)) /
          (3 * ρ / 4 - ρ / 2) := by
    refine exists_deriv_eq_slope (Real.qaryEntropyReal (q : ℝ)) (by linarith) ?_ ?_
    · exact (Real.qaryEntropyReal_continuous (q : ℝ)).continuousOn
    · intro x hx
      refine (Real.hasDerivAt_qaryEntropyReal (q : ℝ)
        (by linarith [hx.1]) ?_).differentiableAt.differentiableWithinAt
      have hq_inv : (0 : ℝ) < 1 / (q : ℝ) := by positivity
      have : x < 1 := by linarith [hx.2]
      exact this.ne
  obtain ⟨c, ⟨hc1, hc2⟩, hderiv⟩ := hmvt
  have hc0 : c ≠ 0 := by linarith
  have hc_lt1 : c < 1 := by
    have : 1 - 1 / (q : ℝ) < 1 := by
      have : (0 : ℝ) < 1 / (q : ℝ) := by positivity
      linarith
    linarith
  have hd_eq : deriv (Real.qaryEntropyReal (q : ℝ)) c =
      (Real.log ((q : ℝ) - 1) + Real.log (1 - c) - Real.log c) / Real.log (q : ℝ) :=
    (Real.hasDerivAt_qaryEntropyReal (q : ℝ) hc0 hc_lt1.ne).deriv
  have hratio : (5 / 3 : ℝ) ≤ ((q : ℝ) - 1) * (1 - c) / c := by
    have hc_pos : 0 < c := by linarith
    have hc_ub : c < (3 / 4 : ℝ) * (1 - 1 / (q : ℝ)) := by linarith
    rw [le_div_iff₀ hc_pos]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have h1 : (4 / 3 : ℝ) * (q : ℝ) * c < (q : ℝ) - 1 := by
      have h := mul_lt_mul_of_pos_left hc_ub (by positivity : (0 : ℝ) < (4 / 3 : ℝ) * (q : ℝ))
      have hsimp : (4 / 3 : ℝ) * (q : ℝ) * ((3 / 4 : ℝ) * (1 - 1 / (q : ℝ))) = (q : ℝ) - 1 := by
        field_simp [hq_pos.ne']
      linarith
    nlinarith
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log ((q : ℝ) - 1) + Real.log (1 - c) - Real.log c := by
    have hc_pos : 0 < c := by linarith
    have h1c_pos : 0 < 1 - c := by linarith
    have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    have hlog_eq :
        Real.log ((q : ℝ) - 1) + Real.log (1 - c) - Real.log c =
          Real.log (((q : ℝ) - 1) * (1 - c) / c) := by
      rw [Real.log_div (mul_pos hqm1_pos h1c_pos).ne' hc_pos.ne',
        Real.log_mul hqm1_pos.ne' h1c_pos.ne']
    rw [hlog_eq]
    have hexp_le : Real.exp (1 / 2) ≤ 5 / 3 := by
      have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have h2 : Real.exp 1 < (5 / 3 : ℝ) ^ 2 := by have := Real.exp_one_lt_d9; linarith
      nlinarith [Real.exp_pos (1 / 2)]
    calc
      (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
      _ ≤ Real.log (5 / 3) := Real.log_le_log (Real.exp_pos _) hexp_le
      _ ≤ Real.log (((q : ℝ) - 1) * (1 - c) / c) := Real.log_le_log (by norm_num) hratio
  have hslope_ge : (1 / 2 : ℝ) / Real.log (q : ℝ) ≤
      (Real.qaryEntropyReal (q : ℝ) (3 * ρ / 4) -
        Real.qaryEntropyReal (q : ℝ) (ρ / 2)) / (ρ / 4) := by
    have heq : 3 * ρ / 4 - ρ / 2 = ρ / 4 := by ring
    rw [← heq, ← hderiv, hd_eq]
    exact div_le_div_of_nonneg_right hlog_ge hlogq.le
  have hρ4_pos : 0 < ρ / 4 := by linarith
  have hgap : (ρ / 4) * ((1 / 2 : ℝ) / Real.log (q : ℝ)) ≤
      Real.qaryEntropyReal (q : ℝ) (3 * ρ / 4) - Real.qaryEntropyReal (q : ℝ) (ρ / 2) := by
    have := (le_div_iff₀ hρ4_pos).mp hslope_ge; linarith
  have hlhs : ρ / (8 * Real.log (q : ℝ)) = (ρ / 4) * ((1 / 2 : ℝ) / Real.log (q : ℝ)) := by
    field_simp [hlogq.ne']; ring
  linarith

/-- Elementary KL lower bound: `D_KL(ρ ‖ m) ≥ (m - ρ)^2 / (2 * m)` for `0 < ρ ≤ m < 1`. -/
theorem kl_ge_sq_div_two_mul {ρ m : ℝ} (hρ0 : 0 < ρ) (hρm : ρ ≤ m) (hm1 : m < 1) :
    (m - ρ) ^ 2 / (2 * m) ≤
      ρ * Real.log (ρ / m) + (1 - ρ) * Real.log ((1 - ρ) / (1 - m)) := by
  let g : ℝ → ℝ := fun t ↦
    ρ * Real.log (ρ / t) + (1 - ρ) * Real.log ((1 - ρ) / (1 - t)) - (t - ρ) ^ 2 / (2 * t)
  suffices h : 0 ≤ g m by dsimp only [g] at h; linarith
  have hgρ : g ρ = 0 := by simp [g]
  rw [← hgρ]
  have hderiv : ∀ t ∈ Set.Ioo ρ m, 0 ≤ deriv g t := by
    intro t ⟨ht1, ht2⟩
    have ht_pos : 0 < t := lt_trans hρ0 ht1
    have h1t_pos : 0 < 1 - t := by linarith
    have h1ρ_pos : 0 < 1 - ρ := by linarith
    have h1 : HasDerivAt (fun x ↦ ρ * Real.log (ρ / x)) (-ρ / t) t := by
      have hlog : HasDerivAt (fun x ↦ Real.log ρ - Real.log x) (0 - t⁻¹) t :=
        (hasDerivAt_const t (Real.log ρ)).sub (Real.hasDerivAt_log ht_pos.ne')
      have heq : (fun x ↦ ρ * Real.log (ρ / x)) =ᶠ[nhds t] (fun x ↦ ρ * (Real.log ρ -
        Real.log x)) := by
        filter_upwards [eventually_gt_nhds ht_pos] with x hx
        rw [Real.log_div hρ0.ne' hx.ne']
      exact ((hlog.const_mul ρ).congr_of_eventuallyEq heq).congr_deriv
        (by field_simp [ht_pos.ne']; ring)
    have h2 : HasDerivAt (fun x ↦ (1 - ρ) * Real.log ((1 - ρ) / (1 - x)))
        ((1 - ρ) / (1 - t)) t := by
      have hsub : HasDerivAt (fun x ↦ 1 - x) (-1) t :=
        ((hasDerivAt_id t).const_sub (1 : ℝ)).congr_deriv (by ring)
      have hlog : HasDerivAt (fun x ↦ Real.log (1 - ρ) - Real.log (1 - x))
          (0 - (-1) / (1 - t)) t :=
        (hasDerivAt_const t _).sub (hsub.log h1t_pos.ne')
      have heq : (fun x ↦ (1 - ρ) * Real.log ((1 - ρ) / (1 - x))) =ᶠ[nhds t]
          (fun x ↦ (1 - ρ) * (Real.log (1 - ρ) - Real.log (1 - x))) := by
        filter_upwards [eventually_lt_nhds (by linarith : t < 1)] with x hx
        rw [Real.log_div h1ρ_pos.ne' (sub_pos.mpr hx).ne']
      exact ((hlog.const_mul (1 - ρ)).congr_of_eventuallyEq heq).congr_deriv
        (by field_simp [h1t_pos.ne']; ring)
    have h3 : HasDerivAt (fun x ↦ (x - ρ) ^ 2 / (2 * x))
        ((t - ρ) * (t + ρ) / (2 * t ^ 2)) t := by
      have hnum : HasDerivAt (fun x ↦ (x - ρ) ^ 2) (2 * (t - ρ)) t :=
        ((((hasDerivAt_id t).sub_const ρ).mul ((hasDerivAt_id t).sub_const ρ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ sq (x - ρ))).congr_deriv (by dsimp only [id]; ring)
      have hden : HasDerivAt (fun x ↦ 2 * x) 2 t := by
        simpa using (hasDerivAt_id t).const_mul 2
      exact (hnum.div hden (by linarith)).congr_deriv (by field_simp [ht_pos.ne']; ring)
    have htot : HasDerivAt g (-ρ / t + (1 - ρ) / (1 - t) - (t - ρ) * (t + ρ) / (2 * t ^ 2)) t :=
      (h1.add h2).sub h3
    rw [htot.deriv]
    have hnum_eq :
        -ρ / t + (1 - ρ) / (1 - t) - (t - ρ) * (t + ρ) / (2 * t ^ 2) =
          (t - ρ) * (t ^ 2 + (1 + ρ) * t - ρ) / (2 * t ^ 2 * (1 - t)) := by
      field_simp [ht_pos.ne', h1t_pos.ne']; ring
    rw [hnum_eq]
    refine div_nonneg (mul_nonneg (by linarith) ?_) (by positivity)
    nlinarith
  have hcont : ContinuousOn g (Set.Icc ρ m) := by
    intro t ⟨ht1, ht2⟩
    have ht_pos : 0 < t := lt_of_lt_of_le hρ0 ht1
    have h1t_pos : 0 < 1 - t := by linarith
    have h1ρ_pos : 0 < 1 - ρ := by linarith
    refine ContinuousAt.continuousWithinAt ?_
    have hc1 : ContinuousAt (fun x ↦ ρ * Real.log (ρ / x)) t :=
      continuousAt_const.mul ((continuousAt_const.div continuousAt_id ht_pos.ne').log
        (div_pos hρ0 ht_pos).ne')
    have hc2 : ContinuousAt (fun x ↦ (1 - ρ) * Real.log ((1 - ρ) / (1 - x))) t :=
      continuousAt_const.mul ((continuousAt_const.div (continuousAt_const.sub continuousAt_id)
        h1t_pos.ne').log (div_pos h1ρ_pos h1t_pos).ne')
    have hc3 : ContinuousAt (fun x ↦ (x - ρ) ^ 2 / (2 * x)) t :=
      ((continuousAt_id.sub continuousAt_const).pow 2).div
        (continuousAt_const.mul continuousAt_id) (by linarith)
    exact (hc1.add hc2).sub hc3
  have hdiff : DifferentiableOn ℝ g (Set.Ioo ρ m) := by
    intro t ⟨ht1, ht2⟩
    have ht_pos : 0 < t := lt_trans hρ0 ht1
    have h1t_pos : 0 < 1 - t := by linarith
    have h1ρ_pos : 0 < 1 - ρ := by linarith
    refine DifferentiableAt.differentiableWithinAt ?_
    have hd1 : DifferentiableAt ℝ (fun x ↦ ρ * Real.log (ρ / x)) t :=
      ((differentiableAt_const ρ).div differentiableAt_id ht_pos.ne').log
        (div_pos hρ0 ht_pos).ne' |>.const_mul ρ
    have hd2 : DifferentiableAt ℝ (fun x ↦ (1 - ρ) * Real.log ((1 - ρ) / (1 - x))) t :=
      ((differentiableAt_const (1 - ρ)).div ((differentiableAt_const 1).sub differentiableAt_id)
        h1t_pos.ne').log (div_pos h1ρ_pos h1t_pos).ne' |>.const_mul (1 - ρ)
    have hd3 : DifferentiableAt ℝ (fun x ↦ (x - ρ) ^ 2 / (2 * x)) t :=
      ((differentiableAt_id.sub (differentiableAt_const ρ)).pow 2).div
        ((differentiableAt_const 2).mul differentiableAt_id) (by linarith)
    exact (hd1.add hd2).sub hd3
  rcases eq_or_lt_of_le hρm with rfl | hlt
  · exact le_refl _
  · obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope g hlt hcont hdiff
    have hnonneg := hderiv c hc
    rw [hce, div_nonneg_iff] at hnonneg
    rcases hnonneg with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

end GHKTransition

section MuRho

/-- The `μ_ρ` product noise distribution on `F`: `0` with probability `1 - ρ`, and each nonzero
element with probability `ρ / (q - 1)`. -/
noncomputable def muRho (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 - 1 / (Fintype.card F : ℝ)) : PMF F := by
  have hq : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hqm1 : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by linarith
  have hρ_lt1 : ρ < 1 := by
    have : (0 : ℝ) < 1 / (Fintype.card F : ℝ) := by positivity
    linarith
  let f : F → ENNReal := fun a ↦
    if a = 0 then ENNReal.ofReal (1 - ρ) else ENNReal.ofReal (ρ / ((Fintype.card F : ℝ) - 1))
  refine ⟨f, ?_⟩
  have hsum : ∑ a : F, f a = 1 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : F ↦ a = 0)]
    have h0 : ∑ a ∈ Finset.univ.filter (fun a : F ↦ a = 0), f a = ENNReal.ofReal (1 - ρ) := by
      rw [Finset.filter_eq', ite_eq_left (Finset.mem_univ _), Finset.sum_singleton]
      simp [f]
    have h1 : ∑ a ∈ Finset.univ.filter (fun a : F ↦ a ≠ 0), f a = ENNReal.ofReal ρ := by
      have hcard : (Finset.univ.filter (fun a : F ↦ a ≠ 0)).card = Fintype.card F - 1 := by
        have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun a : F ↦ a ≠ 0)
        simp only [not_not, Finset.filter_eq', Finset.mem_univ, ite_true, Finset.card_singleton,
          Finset.card_univ] at hc
        omega
      have hconst : ∀ a ∈ Finset.univ.filter (fun a : F ↦ a ≠ 0),
          f a = ENNReal.ofReal (ρ / ((Fintype.card F : ℝ) - 1)) := fun a ha ↦ by
        simp [f, (Finset.mem_filter.mp ha).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hcast : ((Fintype.card F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
        rw [Nat.cast_sub (by exact_mod_cast (by linarith : (1 : ℝ) ≤ Fintype.card F))]; simp
      rw [hcast, mul_div_cancel₀ _ hqm1.ne']
    rw [h0, h1, ← ENNReal.ofReal_add (by linarith) hρ0.le]
    rw [show 1 - ρ + ρ = 1 by ring, ENNReal.ofReal_one]
  rw [← hsum]
  exact hasSum_fintype f

theorem muRho_apply_toReal (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 - 1 / (Fintype.card F : ℝ)) (a : F) :
    (muRho F hρ0 hρ1 a).toReal =
      if a = 0 then 1 - ρ else ρ / ((Fintype.card F : ℝ) - 1) := by
  have hq : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hqm1 : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by linarith
  have hρ_lt1 : ρ < 1 := by
    have : (0 : ℝ) < 1 / (Fintype.card F : ℝ) := by positivity
    linarith
  change (if a = 0 then ENNReal.ofReal (1 - ρ) else
    ENNReal.ofReal (ρ / ((Fintype.card F : ℝ) - 1))).toReal = _
  split_ifs
  · exact ENNReal.toReal_ofReal (by linarith)
  · exact ENNReal.toReal_ofReal (by positivity)

end MuRho

section GHKTransition

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma kl_denom_bound {q ρ m : ℝ} (hq : 2 ≤ q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 - 1 / q)
    (hm_sub_ge : ρ / 2 * (1 - 1 / q - ρ) ≤ m - ρ) (hm_gt : ρ < m) :
    min ρ ((1 - 1 / q - ρ) ^ 2) / 256 ≤ (m - ρ) ^ 2 / (2 * m) := by
  have hq_pos : 0 < q := by linarith
  have hm_pos : 0 < m := lt_trans hρ0 hm_gt
  set Δ := m - ρ
  by_cases hΔρ : ρ ≤ Δ
  · have hm_le : m ≤ 2 * Δ := by dsimp only [Δ] at hΔρ ⊢; linarith
    have h1 : Δ / 4 ≤ Δ ^ 2 / (2 * m) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
    have h2 : min ρ ((1 - 1 / q - ρ) ^ 2) / 256 ≤ ρ / 4 := by
      linarith [min_le_left ρ ((1 - 1 / q - ρ) ^ 2)]
    linarith
  · have hm_le : m ≤ 2 * ρ := by dsimp only [Δ] at hΔρ ⊢; linarith
    have h1 : ρ * (1 - 1 / q - ρ) ^ 2 / 16 ≤ Δ ^ 2 / (2 * m) := by
      have hΔ2 : (ρ / 2) ^ 2 * (1 - 1 / q - ρ) ^ 2 ≤ Δ ^ 2 := by
        have := mul_self_le_mul_self (by positivity) hm_sub_ge
        linarith
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
    by_cases hρ_small : ρ ≤ 1 / 4
    · have hgap_ge : (1 / 4 : ℝ) ≤ 1 - 1 / q - ρ := by
        have : 1 / q ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hq_pos (by norm_num)]; linarith
        linarith
      have hsq : (1 / 16 : ℝ) ≤ (1 - 1 / q - ρ) ^ 2 := by nlinarith
      have h2 : min ρ ((1 - 1 / q - ρ) ^ 2) / 256 ≤ ρ / 256 := by
        linarith [min_le_left ρ ((1 - 1 / q - ρ) ^ 2)]
      have h3 : ρ / 256 ≤ ρ * (1 - 1 / q - ρ) ^ 2 / 16 := by nlinarith
      linarith
    · have h2 : min ρ ((1 - 1 / q - ρ) ^ 2) / 256 ≤ (1 - 1 / q - ρ) ^ 2 / 64 := by
        have := min_le_right ρ ((1 - 1 / q - ρ) ^ 2)
        have : 0 ≤ (1 - 1 / q - ρ) ^ 2 := sq_nonneg _
        linarith
      have h3 : (1 - 1 / q - ρ) ^ 2 / 64 ≤ ρ * (1 - 1 / q - ρ) ^ 2 / 16 := by nlinarith
      linarith

/-- Transition tail bound under `μ_ρ^n`: for any fixed `y : Fin n → F` with `wt(y) ≥ ρ / 2` and
any nonzero `a : F`,
`Pr_{v ~ μ_ρ^n}[wt(y + a • v) ≤ ρ] ≤ q ^ (-n * min(ρ, (1 - 1/q - ρ)^2) / (256 * log q))`. -/
theorem muRho_transition_prob_le {n : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1 - 1 / (Fintype.card F : ℝ)) {y : Fin n → F}
    (hy : (ρ / 2) * (n : ℝ) ≤ (hammingNorm y : ℝ)) {a : F} (ha : a ≠ 0) :
    ∑ v ∈ Finset.univ.filter (fun v : Fin n → F ↦ (hammingNorm (y + a • v) : ℝ) ≤ ρ * (n : ℝ)),
        ∏ i : Fin n, (muRho F hρ0 hρ1 (v i)).toReal ≤
      (Fintype.card F : ℝ) ^
        (-((n : ℝ) * (min ρ ((1 - 1 / (Fintype.card F : ℝ) - ρ) ^ 2) /
          (256 * Real.log (Fintype.card F : ℝ))))) := by
  classical
  have hq : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hqm1 : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by linarith
  have hlogq : 0 < Real.log (Fintype.card F : ℝ) := Real.log_pos hq1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hρ_lt1 : ρ < 1 := by
    have : (0 : ℝ) < 1 / (Fintype.card F : ℝ) := by positivity
    linarith
  let p : Fin n → ℝ := fun i ↦ if y i = 0 then ρ else 1 - ρ / ((Fintype.card F : ℝ) - 1)
  have hp_eq : ∀ i : Fin n,
      ∑ z : F, (if y i + a * z ≠ 0 then (muRho F hρ0 hρ1 z).toReal else 0) = p i := by
    intro i
    have hmu_toReal : ∀ z : F, (muRho F hρ0 hρ1 z).toReal =
        if z = 0 then 1 - ρ else ρ / ((Fintype.card F : ℝ) - 1) :=
      muRho_apply_toReal F hρ0 hρ1
    have hsum1 : ∑ z : F, (muRho F hρ0 hρ1 z).toReal = 1 := pmfSumToReal_eq_one _
    have hcomp :
        (∑ z : F, if y i + a * z ≠ 0 then (muRho F hρ0 hρ1 z).toReal else 0) =
          1 - (muRho F hρ0 hρ1 (-a⁻¹ * y i)).toReal := by
      have huniq : ∀ z : F, y i + a * z = 0 ↔ z = -a⁻¹ * y i := fun z ↦ by
        constructor <;> intro h
        · have h1 : a * z = -y i := eq_neg_of_add_eq_zero_right h
          calc z = a⁻¹ * (a * z) := by rw [inv_mul_cancel_left₀ ha]
          _ = a⁻¹ * (-y i) := by rw [h1]
          _ = -a⁻¹ * y i := by ring
        · rw [h]; field_simp [ha]; ring
      have h0 : ∑ z ∈ Finset.univ.filter (fun z : F ↦ ¬ y i + a * z ≠ 0),
          (muRho F hρ0 hρ1 z).toReal = (muRho F hρ0 hρ1 (-a⁻¹ * y i)).toReal := by
        have hfilt : Finset.univ.filter (fun z : F ↦ ¬ y i + a * z ≠ 0) = {-a⁻¹ * y i} := by
          ext z; simp [huniq]
        rw [hfilt, Finset.sum_singleton]
      have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun z : F ↦ y i + a * z ≠ 0) (fun z : F ↦ (muRho F hρ0 hρ1 z).toReal)
      rw [hsum1, h0, Finset.sum_filter] at hsplit
      linarith
    rw [hcomp, hmu_toReal]
    dsimp only [p]
    by_cases hyi : y i = 0
    · simp [hyi]
    · have hne : -a⁻¹ * y i ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero ha)) hyi
      simp only [hne, hyi, ↓reduceIte]
  let m : ℝ := (∑ i : Fin n, p i) / (n : ℝ)
  have hm_eq : m = ρ + ((hammingNorm y : ℝ) / (n : ℝ)) *
      (((Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1)) *
        (1 - 1 / (Fintype.card F : ℝ) - ρ)) := by
    dsimp only [m]
    have hsum_p : ∑ i : Fin n, p i =
        (n : ℝ) * ρ + (hammingNorm y : ℝ) *
          (((Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1)) *
            (1 - 1 / (Fintype.card F : ℝ) - ρ)) := by
      have hsplit : ∀ i : Fin n,
          p i = ρ + if y i ≠ 0 then
            (((Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1)) *
              (1 - 1 / (Fintype.card F : ℝ) - ρ)) else 0 := fun i ↦ by
        dsimp only [p]
        by_cases hyi : y i = 0
        · simp [hyi]
        · simp only [hyi, ite_false, ne_eq, not_false_eq_true, ite_true]
          field_simp [hq_pos.ne', hqm1.ne']; ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul,
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rfl
    rw [hsum_p]; field_simp [hn_pos.ne']
  have hgap_pos : 0 < 1 - 1 / (Fintype.card F : ℝ) - ρ := by linarith
  have hm_sub_ge : (ρ / 2) * (1 - 1 / (Fintype.card F : ℝ) - ρ) ≤ m - ρ := by
    rw [hm_eq, add_sub_cancel_left]
    have hwt : ρ / 2 ≤ (hammingNorm y : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr hy
    have hq_ratio : 1 ≤ (Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1) := by
      rw [one_le_div hqm1]; linarith
    have h1 := mul_le_mul_of_nonneg_right hwt hgap_pos.le
    have h2 : 1 - 1 / (Fintype.card F : ℝ) - ρ ≤
        ((Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1)) *
          (1 - 1 / (Fintype.card F : ℝ) - ρ) := by nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hm_gt : ρ < m := by
    have : 0 < (ρ / 2) * (1 - 1 / (Fintype.card F : ℝ) - ρ) := by positivity
    linarith
  have hm_lt1 : m < 1 := by
    dsimp only [m]; rw [div_lt_one hn_pos]
    have hlt1 : ∀ i : Fin n, p i < 1 := fun i ↦ by
      dsimp only [p]; split_ifs
      · exact hρ_lt1
      · have : 0 < ρ / ((Fintype.card F : ℝ) - 1) := by positivity
        linarith
    calc ∑ i : Fin n, p i < ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i _ ↦ hlt1 i)
    _ = (n : ℝ) := by simp
  have hm_pos : 0 < m := lt_trans hρ0 hm_gt
  have h1m_pos : 0 < 1 - m := sub_pos.mpr hm_lt1
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ_lt1
  let u : ℝ := ρ * (1 - m) / (m * (1 - ρ))
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hu_lt1 : u < 1 := by dsimp only [u]; rw [div_lt_one (by positivity)]; nlinarith
  have hchernoff :
      ∑ v ∈ Finset.univ.filter (fun v : Fin n → F ↦ (hammingNorm (y + a • v) : ℝ) ≤ ρ * (n : ℝ)),
          ∏ i : Fin n, (muRho F hρ0 hρ1 (v i)).toReal ≤
        u ^ (-(ρ * (n : ℝ))) * ∏ i : Fin n, (1 - p i + p i * u) := by
    have hterm : ∀ v ∈ Finset.univ.filter
        (fun v : Fin n → F ↦ (hammingNorm (y + a • v) : ℝ) ≤ ρ * (n : ℝ)),
        ∏ i : Fin n, (muRho F hρ0 hρ1 (v i)).toReal ≤
          u ^ (-(ρ * (n : ℝ))) *
            ∏ i : Fin n, ((muRho F hρ0 hρ1 (v i)).toReal *
              if y i + a * v i ≠ 0 then u else 1) := by
      intro v hv
      have hwt : (hammingNorm (y + a • v) : ℝ) ≤ ρ * (n : ℝ) := (Finset.mem_filter.mp hv).2
      rw [Finset.prod_mul_distrib]
      have hprod_u : ∏ i : Fin n, (if y i + a * v i ≠ 0 then u else (1 : ℝ)) =
          u ^ (hammingNorm (y + a • v)) := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]; rfl
      rw [hprod_u, ← mul_assoc, ← Real.rpow_natCast u]
      have h1 : 1 ≤ u ^ (-(ρ * (n : ℝ))) * u ^ ((hammingNorm (y + a • v) : ℝ)) := by
        rw [← Real.rpow_add hu_pos, ← Real.rpow_zero u]
        exact Real.rpow_le_rpow_of_exponent_ge hu_pos hu_lt1.le (by linarith)
      have hprod_nn : 0 ≤ ∏ i : Fin n, (muRho F hρ0 hρ1 (v i)).toReal :=
        Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
      nlinarith
    calc
      _ ≤ ∑ v ∈ Finset.univ.filter
            (fun v : Fin n → F ↦ (hammingNorm (y + a • v) : ℝ) ≤ ρ * (n : ℝ)),
            u ^ (-(ρ * (n : ℝ))) *
              ∏ i : Fin n, ((muRho F hρ0 hρ1 (v i)).toReal * if y i + a * v i ≠ 0 then u else 1) :=
        Finset.sum_le_sum hterm
      _ ≤ ∑ v : Fin n → F,
            u ^ (-(ρ * (n : ℝ))) *
              ∏ i : Fin n, ((muRho F hρ0 hρ1 (v i)).toReal * if y i + a * v i ≠ 0 then u else 1) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦
          mul_nonneg (Real.rpow_nonneg hu_pos.le _)
            (Finset.prod_nonneg fun _ _ ↦
              mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> linarith))
      _ = u ^ (-(ρ * (n : ℝ))) * ∏ i : Fin n, (1 - p i + p i * u) := by
        rw [← Finset.mul_sum,
          ← Fintype.prod_sum (fun (i : Fin n) (z : F) ↦
            (muRho F hρ0 hρ1 z).toReal * if y i + a * z ≠ 0 then u else 1)]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hsum1 : ∑ z : F, (muRho F hρ0 hρ1 z).toReal = 1 := pmfSumToReal_eq_one _
        have hsplit : ∀ z : F,
            (muRho F hρ0 hρ1 z).toReal * (if y i + a * z ≠ 0 then u else 1) =
              (muRho F hρ0 hρ1 z).toReal -
                (1 - u) * (if y i + a * z ≠ 0 then (muRho F hρ0 hρ1 z).toReal else 0) := fun z ↦ by
          split_ifs <;> ring
        simp_rw [hsplit]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, hp_eq i]; ring
  have hamgm : ∏ i : Fin n, (1 - p i + p i * u) ≤ (1 - m + m * u) ^ n := by
    have hpos_term : ∀ i : Fin n, 0 < 1 - p i + p i * u := fun i ↦ by
      have hp0 : 0 ≤ p i := by
        dsimp only [p]; split_ifs
        · exact hρ0.le
        · have : ρ / ((Fintype.card F : ℝ) - 1) ≤ 1 := by rw [div_le_one hqm1]; linarith
          linarith
      have hp1 : p i ≤ 1 := by
        dsimp only [p]; split_ifs
        · exact hρ_lt1.le
        · have : 0 ≤ ρ / ((Fintype.card F : ℝ) - 1) := by positivity
          linarith
      nlinarith
    have hpos_m : 0 < 1 - m + m * u := by nlinarith
    have hlog_sum :
        ∑ i : Fin n, Real.log (1 - p i + p i * u) ≤ (n : ℝ) * Real.log (1 - m + m * u) := by
      have hlin : ∀ i : Fin n,
          Real.log (1 - p i + p i * u) ≤
            Real.log (1 - m + m * u) + (u - 1) / (1 - m + m * u) * (p i - m) := fun i ↦ by
        have h1 := Real.log_le_sub_one_of_pos (div_pos (hpos_term i) hpos_m)
        rw [Real.log_div (hpos_term i).ne' hpos_m.ne'] at h1
        have h2 : (1 - p i + p i * u) / (1 - m + m * u) - 1 =
            (u - 1) / (1 - m + m * u) * (p i - m) := by
          rw [div_sub_one hpos_m.ne', div_mul_eq_mul_div]
          ring
        linarith
      calc
        ∑ i : Fin n, Real.log (1 - p i + p i * u)
            ≤ ∑ i : Fin n, (Real.log (1 - m + m * u) + (u - 1) / (1 - m + m * u) * (p i - m)) :=
          Finset.sum_le_sum fun i _ ↦ hlin i
        _ = (n : ℝ) * Real.log (1 - m + m * u) +
              (u - 1) / (1 - m + m * u) * ((∑ i : Fin n, p i) - (n : ℝ) * m) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (n : ℝ) * Real.log (1 - m + m * u) := by
          have hm_sum : (∑ i : Fin n, p i) - (n : ℝ) * m = 0 := by
            dsimp only [m]; field_simp [hn_pos.ne']; ring
          rw [hm_sum, mul_zero, add_zero]
    rw [← Real.exp_log (Finset.prod_pos fun i _ ↦ hpos_term i),
      Real.log_prod (fun i _ ↦ (hpos_term i).ne'),
      ← Real.exp_log (pow_pos hpos_m n), Real.log_pow]
    exact Real.exp_le_exp.mpr hlog_sum
  have hsimp_kl :
      u ^ (-(ρ * (n : ℝ))) * (1 - m + m * u) ^ n =
        Real.exp (-(n : ℝ) * (ρ * Real.log (ρ / m) + (1 - ρ) * Real.log ((1 - ρ) / (1 - m)))) := by
    have h1mu : 1 - m + m * u = (1 - m) / (1 - ρ) := by
      dsimp only [u]; field_simp [(lt_trans hρ0 hm_gt).ne', (by linarith : 0 < 1 - ρ).ne']; ring
    rw [h1mu, ← Real.rpow_natCast, Real.rpow_def_of_pos hu_pos,
      Real.rpow_def_of_pos (div_pos (by linarith) (by linarith)), ← Real.exp_add]
    congr 1
    have hlog_u : Real.log u = Real.log (ρ / m) - Real.log ((1 - ρ) / (1 - m)) := by
      dsimp only [u]
      have h1 : ρ * (1 - m) / (m * (1 - ρ)) = (ρ / m) / ((1 - ρ) / (1 - m)) := by
        field_simp [(lt_trans hρ0 hm_gt).ne', (by linarith : 0 < 1 - ρ).ne',
          (by linarith : 0 < 1 - m).ne']
      rw [h1, Real.log_div (div_pos hρ0 (lt_trans hρ0 hm_gt)).ne'
        (div_pos (by linarith) (by linarith)).ne']
    have hlog_inv : Real.log ((1 - m) / (1 - ρ)) = -Real.log ((1 - ρ) / (1 - m)) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog_u, hlog_inv]; ring
  have hkl_final :
      min ρ ((1 - 1 / (Fintype.card F : ℝ) - ρ) ^ 2) / 256 ≤ (m - ρ) ^ 2 / (2 * m) :=
    kl_denom_bound hq hρ0 hρ1 hm_sub_ge hm_gt
  have hkl_bound := hkl_final.trans (kl_ge_sq_div_two_mul hρ0 hm_gt.le hm_lt1)
  calc
    _ ≤ u ^ (-(ρ * (n : ℝ))) * (1 - m + m * u) ^ n :=
      hchernoff.trans (mul_le_mul_of_nonneg_left hamgm (Real.rpow_nonneg hu_pos.le _))
    _ = Real.exp (-(n : ℝ) * (ρ * Real.log (ρ / m) + (1 - ρ) * Real.log ((1 - ρ) / (1 - m)))) :=
      hsimp_kl
    _ ≤ Real.exp (-(n : ℝ) * (min ρ ((1 - 1 / (Fintype.card F : ℝ) - ρ) ^ 2) / 256)) := by
      refine Real.exp_le_exp.mpr ?_; nlinarith
    _ = (Fintype.card F : ℝ) ^
          (-((n : ℝ) * (min ρ ((1 - 1 / (Fintype.card F : ℝ) - ρ) ^ 2) /
            (256 * Real.log (Fintype.card F : ℝ))))) := by
      rw [Real.rpow_def_of_pos hq_pos]; congr 1; field_simp [hlogq.ne']

omit [DecidableEq F] in
/-- Greedy-basis lemma on `S ⊆ Fin m → F`: if `S` spans `Fin m → F`, there exists a
basis `v : Fin m → (Fin m → F)` of elements in `S` such that the number `r` of heavy steps
satisfies `|S| ≤ q ^ (2 * r + 1) * m`. -/
theorem exists_greedy_basis_heavy {m : ℕ} (hm : 1 ≤ m) {S : Finset (Fin m → F)}
    (hspan : Submodule.span F (S : Set (Fin m → F)) = ⊤) :
    ∃ (v : Fin m → (Fin m → F)) (heavy : Finset (Fin m)),
      LinearIndependent F v ∧ (∀ i, v i ∈ S) ∧
      (∀ i ∈ heavy, ∃ (c : Fin m → F) (a : F),
        (∀ j, i ≤ j → c j = 0) ∧ (∃ j, j < i ∧ c j ≠ 0) ∧ a ≠ 0 ∧
        (∑ j : Fin m, c j • v j) + a • v i ∈ S) ∧
      (S.card : ℝ) ≤ (Fintype.card F : ℝ) ^ (2 * heavy.card + 1) * (m : ℝ) := by
  classical
  suffices hrec : ∀ (t : ℕ) (ht : 1 ≤ t) (htm : t ≤ m),
      ∃ (v : Fin t → (Fin m → F)) (heavy : Finset (Fin t)),
        LinearIndependent F v ∧ (∀ i, v i ∈ S) ∧
        (∀ i ∈ heavy, ∃ (c : Fin t → F) (a : F),
          (∀ j, i ≤ j → c j = 0) ∧ (∃ j, j < i ∧ c j ≠ 0) ∧ a ≠ 0 ∧
          (∑ j : Fin t, c j • v j) + a • v i ∈ S) ∧
        (∀ (U : Submodule F (Fin m → F)),
          U = Submodule.span F (Set.range v) →
          ((S.filter fun x ↦ x ∈ U).card : ℝ) ≤
            (Fintype.card F : ℝ) ^ (2 * heavy.card + 1) * (t : ℝ)) ∧
        (∀ (k_idx : Fin t),
          let Uk_prev :=
            Submodule.span F (Set.range fun j : Fin k_idx.val ↦ v (j.castLE (by omega)))
          ∀ w ∈ S, w ∉ Uk_prev →
            (S.filter fun x ↦ x ∈ Uk_prev ⊔ F ∙ w).card ≤
              (S.filter fun x ↦ x ∈ Submodule.span F (Set.range fun j : Fin (k_idx.val + 1) ↦
                v (j.castLE (by omega)))).card) by
    obtain ⟨v, heavy, hli, hvS, hheavy, hcard, _⟩ := hrec m hm (le_refl m)
    have htop : Submodule.span F (Set.range v) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_pi, Fintype.card_fin])
    have hS_eq : S.filter (fun x ↦ x ∈ (⊤ : Submodule F (Fin m → F))) = S := by ext x; simp
    refine ⟨v, heavy, hli, hvS, hheavy, ?_⟩
    simpa [hS_eq] using hcard ⊤ htop.symm
  intro t ht htm
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · have hne : (S.filter fun w ↦ w ≠ 0).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hempty
        have hsub : (S : Set (Fin m → F)) ⊆ {0} := fun x hx ↦ by
          by_contra hne0; exact hempty hx hne0
        have hle : (⊤ : Submodule F (Fin m → F)) ≤ ⊥ := by
          rw [← hspan, Submodule.span_le]; simpa using hsub
        have hdim := Submodule.finrank_mono hle
        rw [finrank_top, finrank_bot, Module.finrank_pi, Fintype.card_fin] at hdim; omega
      obtain ⟨v0, hv0_mem, hv0_max⟩ := Finset.exists_max_image (S.filter fun w ↦ w ≠ 0)
        (fun w ↦ (S.filter fun x ↦ x ∈ (F ∙ w : Submodule F (Fin m → F))).card) hne
      have hv0S : v0 ∈ S := (Finset.mem_filter.mp hv0_mem).1
      have hv0_ne : v0 ≠ 0 := (Finset.mem_filter.mp hv0_mem).2
      have hli0 : LinearIndependent F (fun _ : Fin (0 + 1) ↦ v0) := by
        change LinearIndependent F (fun _ : Fin 1 ↦ v0)
        exact linearIndependent_unique_iff.mpr hv0_ne
      refine ⟨fun _ ↦ v0, ∅, hli0, fun _ ↦ hv0S, by simp, ?_, ?_⟩
      · intro U hU
        have hU_le : (S.filter fun x ↦ x ∈ U).card ≤ Fintype.card F := by
          have hcardU : Fintype.card U = Fintype.card F := by
            rw [Module.card_eq_pow_finrank (K := F) (V := U), hU,
              finrank_span_eq_card hli0, Fintype.card_fin, pow_one]
          rw [← hcardU, ← Fintype.card_coe]
          exact Fintype.card_le_of_injective
            (fun x : S.filter (fun x ↦ x ∈ U) ↦ (⟨x.1, (Finset.mem_filter.mp x.2).2⟩ : U))
            (fun _ _ h ↦ by
              dsimp only at h
              exact Subtype.ext (congrArg (Subtype.val : U → Fin m → F) h))
        simp only [Finset.card_empty, mul_zero, zero_add, pow_one, Nat.cast_one, mul_one]
        exact_mod_cast hU_le
      · intro k_idx Uk_prev w hwS hw_not
        dsimp only [Uk_prev] at hw_not ⊢
        have hk0 : k_idx = 0 := Fin.ext (by omega)
        subst hk0
        change w ∉ Submodule.span F (Set.range fun j : Fin 0 ↦ v0) at hw_not
        change (S.filter fun x ↦ x ∈ Submodule.span F (Set.range fun j : Fin 0 ↦ v0) ⊔ F ∙ w).card ≤
          (S.filter fun x ↦ x ∈ Submodule.span F (Set.range fun j : Fin 1 ↦ v0)).card
        have hbot_eq : Submodule.span F (Set.range fun j : Fin 0 ↦ v0) = ⊥ := by
          have : Set.range (fun j : Fin 0 ↦ v0) = ∅ := by ext x; simp
          rw [this, Submodule.span_empty]
        have hne0 : w ≠ 0 := fun hw0 ↦ hw_not (by rw [hbot_eq, hw0]; exact Submodule.zero_mem _)
        have h1 : Submodule.span F (Set.range fun j : Fin 1 ↦ v0) = F ∙ v0 := by
          have : Set.range (fun j : Fin 1 ↦ v0) = {v0} := by ext x; simp
          rw [this]
        rw [hbot_eq, bot_sup_eq, h1]
        exact hv0_max w (Finset.mem_filter.mpr ⟨hwS, hne0⟩)
    · obtain ⟨v, heavy, hli, hvS, hheavy, hcard, hgreedy⟩ := ih ht_pos (Nat.le_of_succ_le htm)
      let Ut := Submodule.span F (Set.range v)
      have hUt_dim : Module.finrank F Ut = t := by rw [finrank_span_eq_card hli, Fintype.card_fin]
      have hne_out : (S.filter fun w ↦ w ∉ Ut).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hempty
        have hle : (⊤ : Submodule F (Fin m → F)) ≤ Ut := by
          rw [← hspan, Submodule.span_le]; intro x hx; by_contra hnot; exact hempty hx hnot
        have hdim := Submodule.finrank_mono hle
        rw [finrank_top, Module.finrank_pi, Fintype.card_fin, hUt_dim] at hdim; omega
      obtain ⟨v_new, hv_new_mem, hv_new_max⟩ := Finset.exists_max_image (S.filter fun w ↦ w ∉ Ut)
        (fun w ↦ (S.filter fun x ↦ x ∈ Ut ⊔ F ∙ w).card) hne_out
      have hv_new_S : v_new ∈ S := (Finset.mem_filter.mp hv_new_mem).1
      have hv_new_not : v_new ∉ Ut := (Finset.mem_filter.mp hv_new_mem).2
      let v' : Fin (t + 1) → (Fin m → F) := Fin.snoc v v_new
      have hli' : LinearIndependent F v' := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hlast : c (Fin.last t) = 0 := by
          by_contra hne0
          apply hv_new_not
          have hsum : ∑ i : Fin t, c i.castSucc • v i + c (Fin.last t) • v_new = 0 := by
            rw [Fin.sum_univ_castSucc] at hc; simpa [v', Fin.snoc_castSucc, Fin.snoc_last] using hc
          have hv_eq : v_new = -(c (Fin.last t))⁻¹ • ∑ i : Fin t, c i.castSucc • v i := by
            have h1 := eq_neg_of_add_eq_zero_right hsum
            calc v_new = (c (Fin.last t))⁻¹ • (c (Fin.last t) • v_new) := by
                  rw [inv_smul_smul₀ hne0]
              _ = -(c (Fin.last t))⁻¹ • ∑ i : Fin t, c i.castSucc • v i := by
                  rw [h1, smul_neg, neg_smul]
          rw [hv_eq]
          exact Ut.smul_mem _ (Ut.sum_mem fun i _ ↦ Ut.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩))
        have hinit : ∀ i : Fin t, c i.castSucc = 0 := by
          rw [Fin.sum_univ_castSucc] at hc
          simp only [v', Fin.snoc_castSucc, Fin.snoc_last, hlast, zero_smul, add_zero] at hc
          exact Fintype.linearIndependent_iff.mp hli (fun i ↦ c i.castSucc) hc
        intro i; exact Fin.lastCases hlast hinit i
      let Ut1 := Submodule.span F (Set.range v')
      have hUt1_eq : Ut1 = Ut ⊔ F ∙ v_new := by
        dsimp only [Ut1, Ut]
        have hr : Set.range v' = Set.range v ∪ {v_new} := by
          ext x; simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
          constructor
          · rintro ⟨i, rfl⟩
            refine Fin.lastCases (Or.inr (by simp [v', Fin.snoc_last]))
              (fun j ↦ Or.inl ⟨j, by simp [v', Fin.snoc_castSucc]⟩) i
          · rintro (⟨j, rfl⟩ | rfl)
            · exact ⟨j.castSucc, by simp [v', Fin.snoc_castSucc]⟩
            · exact ⟨Fin.last t, by simp [v', Fin.snoc_last]⟩
        rw [hr, Submodule.span_union]
      let Δ := (S.filter fun x ↦ x ∈ Ut1 ∧ x ∉ Ut).card
      have hsplit_card : (S.filter fun x ↦ x ∈ Ut1).card = (S.filter fun x ↦ x ∈ Ut).card + Δ := by
        have hdisj : Disjoint (S.filter fun x ↦ x ∈ Ut) (S.filter fun x ↦ x ∈ Ut1 ∧ x ∉ Ut) := by
          rw [Finset.disjoint_left]
          intro x h1 h2
          exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
        have hunion : S.filter (fun x ↦ x ∈ Ut1) =
            S.filter (fun x ↦ x ∈ Ut) ∪ S.filter (fun x ↦ x ∈ Ut1 ∧ x ∉ Ut) := by
          ext x; simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · intro ⟨hxS, hx1⟩
            by_cases hx : x ∈ Ut
            · exact Or.inl ⟨hxS, hx⟩
            · exact Or.inr ⟨hxS, hx1, hx⟩
          · rintro (⟨hxS, hx⟩ | ⟨hxS, hx1, _⟩)
            · exact ⟨hxS, hUt1_eq ▸ Submodule.mem_sup_left hx⟩
            · exact ⟨hxS, hx1⟩
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hUt_card := hcard Ut rfl
      have hq2_le : (S.filter fun x ↦ x ∈ Ut1).card ≤
          Fintype.card F ^ 2 * (S.filter fun x ↦ x ∈ Ut).card := by
        let k_prev : Fin t := ⟨t - 1, by omega⟩
        let Uprev := Submodule.span F (Set.range fun j : Fin (t - 1) ↦ v (j.castLE (by omega)))
        have hUt_span : Submodule.span F (Set.range fun j : Fin ((t - 1) + 1) ↦
            v (j.castLE (by omega))) = Ut := by
          dsimp only [Ut]; congr 1; ext x; simp only [Set.mem_range]
          constructor <;> rintro ⟨j, rfl⟩
          · exact ⟨j.castLE (by omega), rfl⟩
          · exact ⟨j.cast (by omega), rfl⟩
        have hstep_prev := hgreedy k_prev
        dsimp only at hstep_prev
        rw [hUt_span] at hstep_prev
        have hUt_eq_sup : Ut = Uprev ⊔ F ∙ v k_prev := by
          dsimp only [Ut, Uprev]
          have hr : Set.range v =
            (Set.range fun j : Fin (t - 1) ↦ v (j.castLE (by omega))) ∪ {v k_prev} := by
            ext x; simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
            constructor
            · rintro ⟨j, rfl⟩
              by_cases hj : j.val < t - 1
              · left; exact ⟨⟨j.val, hj⟩, rfl⟩
              · right; congr 1; exact Fin.ext (by dsimp [k_prev]; omega)
            · rintro (⟨j, rfl⟩ | rfl)
              · exact ⟨j.castLE (by omega), rfl⟩
              · exact ⟨k_prev, rfl⟩
          rw [hr, Submodule.span_union]
        have hUt1_decomp : ∀ x ∈ Ut1, ∃ (u : Fin m → F) (c d : F),
            u ∈ Uprev ∧ x = u + c • v k_prev + d • v_new := by
          intro x hx
          rw [hUt1_eq, Submodule.mem_sup] at hx
          obtain ⟨y, hy, z, hz, rfl⟩ := hx
          obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hz
          rw [hUt_eq_sup, Submodule.mem_sup] at hy
          obtain ⟨u, hu, z', hz', rfl⟩ := hy
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz'
          exact ⟨u, c, d, hu, rfl⟩
        have hΔ_le : Δ ≤ (Fintype.card F ^ 2 - 1) * (S.filter fun x ↦ x ∈ Ut).card := by
          let S_Δ := S.filter fun x ↦ x ∈ Ut1 ∧ x ∉ Ut
          have hchoose : ∀ x ∈ S_Δ, ∃ p : F × F,
              p.2 ≠ 0 ∧ x - (p.1 • v k_prev + p.2 • v_new) ∈ Uprev := fun x hx ↦ by
            obtain ⟨u, c, d, hu, rfl⟩ := hUt1_decomp x (Finset.mem_filter.mp hx).2.1
            have hd0 : d ≠ 0 := by
              intro h0; apply (Finset.mem_filter.mp hx).2.2
              rw [h0, zero_smul, add_zero, hUt_eq_sup]
              exact Submodule.add_mem _ (Submodule.mem_sup_left hu)
                (Submodule.mem_sup_right
                  (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))))
            exact ⟨(c, d), hd0, by simpa [add_assoc] using hu⟩
          let P_nz := (Finset.univ : Finset (F × F)).filter fun p ↦ p.2 ≠ 0
          have hP_card : P_nz.card ≤ Fintype.card F ^ 2 - 1 := by
            have htot : (Finset.univ : Finset (F × F)).card = Fintype.card F ^ 2 := by simp [sq]
            have hsub : P_nz ⊆ (Finset.univ : Finset (F × F)).erase (0, 0) :=
              Finset.subset_erase.mpr ⟨Finset.subset_univ _, by simp [P_nz]⟩
            have hle := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), htot] at hle; exact hle
          have hcov_Δ : S_Δ ⊆ P_nz.biUnion fun p ↦
              S.filter fun x ↦ x - (p.1 • v k_prev + p.2 • v_new) ∈ Uprev := by
            intro x hx; obtain ⟨p, hp0, hxp⟩ := hchoose x hx
            exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0⟩,
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hxp⟩⟩
          have hfib_le : ∀ p ∈ P_nz,
              (S.filter fun x ↦ x - (p.1 • v k_prev + p.2 • v_new) ∈ Uprev).card ≤
                (S.filter fun x ↦ x ∈ Ut).card := by
            intro p hp
            have hp0 : p.2 ≠ 0 := (Finset.mem_filter.mp hp).2
            by_cases hne_f : (S.filter fun x ↦ x - (p.1 • v k_prev + p.2 • v_new) ∈ Uprev).Nonempty
            · obtain ⟨w₀, hw₀⟩ := hne_f
              have hw₀S : w₀ ∈ S := (Finset.mem_filter.mp hw₀).1
              have hw₀_sub : w₀ - (p.1 • v k_prev + p.2 • v_new) ∈ Uprev :=
                (Finset.mem_filter.mp hw₀).2
              have hw₀_not : w₀ ∉ Uprev := by
                intro hw₀_in
                have hlin : p.1 • v k_prev + p.2 • v_new ∈ Uprev := by
                  simpa using Uprev.sub_mem hw₀_in hw₀_sub
                have hvn_in : v_new ∈ Ut := by
                  have h1 : p.2 • v_new ∈ Ut := by
                    have h2 : p.1 • v k_prev + p.2 • v_new ∈ Ut :=
                      hUt_eq_sup ▸ Submodule.mem_sup_left hlin
                    have h3 : p.1 • v k_prev ∈ Ut :=
                      Ut.smul_mem _ (Submodule.subset_span ⟨k_prev, rfl⟩)
                    simpa using Ut.sub_mem h2 h3
                  have := Ut.smul_mem p.2⁻¹ h1; rwa [inv_smul_smul₀ hp0] at this
                exact hv_new_not hvn_in
              have hsub_w : (S.filter fun x ↦ x - (p.1 • v k_prev + p.2 • v_new) ∈ Uprev) ⊆
                  S.filter fun x ↦ x ∈ Uprev ⊔ F ∙ w₀ := by
                intro x hx
                have hxS := (Finset.mem_filter.mp hx).1; have hxu := (Finset.mem_filter.mp hx).2
                refine Finset.mem_filter.mpr ⟨hxS, ?_⟩
                have hdiff : x - w₀ ∈ Uprev := by simpa using Uprev.sub_mem hxu hw₀_sub
                rw [show x = (x - w₀) + w₀ by abel]
                exact Submodule.add_mem _ (Submodule.mem_sup_left hdiff)
                  (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton w₀)))
              exact (Finset.card_le_card hsub_w).trans (hstep_prev w₀ hw₀S hw₀_not)
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne_f, Finset.card_empty]; exact Nat.zero_le _
          calc
            Δ ≤ ∑ p ∈ P_nz, (S.filter fun x ↦ x - (p.1 • v k_prev + p.2 • v_new) ∈ Uprev).card :=
              (Finset.card_le_card hcov_Δ).trans Finset.card_biUnion_le
            _ ≤ ∑ _p ∈ P_nz, (S.filter fun x ↦ x ∈ Ut).card := Finset.sum_le_sum hfib_le
            _ = P_nz.card * (S.filter fun x ↦ x ∈ Ut).card := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ (Fintype.card F ^ 2 - 1) * (S.filter fun x ↦ x ∈ Ut).card :=
              Nat.mul_le_mul_right _ hP_card
        have hq2_pos : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow _ _ Fintype.card_pos
        rw [hsplit_card]
        have hcalc : (S.filter fun x ↦ x ∈ Ut).card + (Fintype.card F ^ 2 - 1) *
            (S.filter fun x ↦ x ∈ Ut).card =
            Fintype.card F ^ 2 * (S.filter fun x ↦ x ∈ Ut).card := by
          rw [add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hq2_pos]
        omega
      have hv'_cast : ∀ (r : Fin (t + 1)) (hr : r.val < t), v' r = v ⟨r.val, hr⟩ := fun r hr ↦ by
        have heq : r = (⟨r.val, hr⟩ : Fin t).castSucc := Fin.ext rfl
        conv_lhs => rw [heq]
        exact Fin.snoc_castSucc (α := fun _ ↦ Fin m → F) v_new v ⟨r.val, hr⟩
      have hgreedy' : ∀ (k_idx : Fin (t + 1)),
          let Uk_prev :=
            Submodule.span F (Set.range fun j : Fin k_idx.val ↦ v' (j.castLE (by omega)))
          ∀ w ∈ S, w ∉ Uk_prev →
            (S.filter fun x ↦ x ∈ Uk_prev ⊔ F ∙ w).card ≤
              (S.filter fun x ↦ x ∈ Submodule.span F (Set.range fun j : Fin (k_idx.val + 1) ↦
                v' (j.castLE (by omega)))).card := by
        intro k_idx Uk_prev w hwS hw_not
        dsimp only [Uk_prev] at hw_not ⊢
        by_cases hk : k_idx = Fin.last t
        · subst hk
          have hprev_eq : Submodule.span F (Set.range fun j : Fin (Fin.last t).val ↦
              v' (j.castLE (by omega))) = Ut := by
            dsimp only [Ut]; congr 1; ext x; simp only [Set.mem_range]
            constructor
            · rintro ⟨j, rfl⟩
              exact ⟨⟨j.val, j.isLt⟩, (hv'_cast (j.castLE (by omega)) j.isLt).symm⟩
            · rintro ⟨j, rfl⟩
              exact ⟨⟨j.val, j.isLt⟩, hv'_cast ((⟨j.val, j.isLt⟩ : Fin (Fin.last t).val).castLE
                (by omega)) j.isLt⟩
          have hnext_eq : Submodule.span F (Set.range fun j : Fin ((Fin.last t).val + 1) ↦
              v' (j.castLE (by omega))) = Ut ⊔ F ∙ v_new := by
            rw [← hUt1_eq]; dsimp only [Ut1]; congr 1
          rw [hprev_eq] at hw_not
          simp only [hprev_eq, hnext_eq]
          exact hv_new_max w (Finset.mem_filter.mpr ⟨hwS, hw_not⟩)
        · obtain ⟨k_old, rfl⟩ := Fin.exists_castSucc_eq.mpr hk
          have hprev_eq : Submodule.span F (Set.range fun j : Fin k_old.castSucc.val ↦
              v' (j.castLE (by omega))) =
              Submodule.span F (Set.range fun j : Fin k_old.val ↦ v (j.castLE (by omega))) := by
            congr 1; ext x; simp only [Set.mem_range, Fin.val_castSucc]
            constructor
            · rintro ⟨j, rfl⟩
              have hj : j.val < t := lt_trans j.isLt k_old.isLt
              exact ⟨⟨j.val, j.isLt⟩, (hv'_cast (j.castLE (by omega)) hj).symm⟩
            · rintro ⟨j, rfl⟩
              have hj : j.val < t := lt_trans j.isLt k_old.isLt
              exact ⟨⟨j.val, j.isLt⟩, hv'_cast ((⟨j.val, j.isLt⟩ : Fin k_old.castSucc.val).castLE
                (by omega)) hj⟩
          have hnext_eq : Submodule.span F (Set.range fun j : Fin (k_old.castSucc.val + 1) ↦
              v' (j.castLE (by omega))) =
              Submodule.span F (Set.range fun j : Fin (k_old.val + 1) ↦
                v (j.castLE (by omega))) := by
            congr 1; ext x; simp only [Set.mem_range, Fin.val_castSucc]
            constructor
            · rintro ⟨j, rfl⟩
              have hj : j.val < t := lt_of_lt_of_le j.isLt k_old.isLt
              exact ⟨⟨j.val, j.isLt⟩, (hv'_cast (j.castLE (by omega)) hj).symm⟩
            · rintro ⟨j, rfl⟩
              have hj : j.val < t := lt_of_lt_of_le j.isLt k_old.isLt
              exact ⟨⟨j.val, j.isLt⟩, hv'_cast ((⟨j.val, j.isLt⟩ :
                Fin (k_old.castSucc.val + 1)).castLE (by omega)) hj⟩
          rw [hprev_eq] at hw_not
          simp only [hprev_eq, hnext_eq]
          exact hgreedy k_old w hwS hw_not
      by_cases hΔ : Fintype.card F ≤ Δ
      · let heavy' : Finset (Fin (t + 1)) := insert (Fin.last t) (heavy.map Fin.castSuccEmb)
        have hcard_heavy' : heavy'.card = heavy.card + 1 := by
          rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_map, Fin.castSuccEmb_apply]
            rintro ⟨i, _, hi⟩
            exact Fin.castSucc_ne_last i hi), Finset.card_map]
        have hex_w : ∃ w ∈ S, w ∈ Ut1 ∧ w ∉ Ut ∧ w ∉ (F ∙ v_new : Submodule F (Fin m → F)) := by
          by_contra hno; push Not at hno
          have hsub : (S.filter fun x ↦ x ∈ Ut1 ∧ x ∉ Ut) ⊆
              (Finset.univ.filter fun a : F ↦ a ≠ 0).image fun a ↦ a • v_new := by
            intro x hx; obtain ⟨hxS, hx1, hxnot⟩ := Finset.mem_filter.mp hx
            obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hno x hxS hx1 hxnot)
            have ha0 : a ≠ 0 := fun h0 ↦ hxnot (by rw [h0, zero_smul]; exact Ut.zero_mem)
            exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0⟩, rfl⟩
          have hle := Finset.card_le_card hsub
          have himg_le : ((Finset.univ.filter fun a : F ↦ a ≠ 0).image fun a ↦ a • v_new).card ≤
              Fintype.card F - 1 := by
            refine Finset.card_image_le.trans ?_
            have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ)
              (p := fun a : F ↦ a ≠ 0)
            have hzero : (Finset.univ.filter fun a : F ↦ ¬ a ≠ 0).card = 1 := by
              rw [show (Finset.univ.filter fun a : F ↦ ¬ a ≠ 0) = {0} from by ext a; simp]
              exact Finset.card_singleton 0
            rw [hzero, Finset.card_univ] at hc; omega
          have := Fintype.card_pos (α := F); omega
        obtain ⟨w, hwS, hw1, hwnot, hwnot_span⟩ := hex_w
        refine ⟨v', heavy', hli',
          fun i ↦ Fin.lastCases (by simp [v', Fin.snoc_last, hv_new_S])
            (fun r ↦ by simp [v', Fin.snoc_castSucc, hvS]) i, ?_, ?_, hgreedy'⟩
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · rw [hUt1_eq, Submodule.mem_sup] at hw1
            obtain ⟨y, hy, z, hz, rfl⟩ := hw1
            obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
            have ha0 : a ≠ 0 := fun h0 ↦ hwnot (by simpa [h0] using hy)
            have hy0 : y ≠ 0 := fun h0 ↦ hwnot_span (by
              simpa [h0] using
                Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton v_new)))
            rw [Submodule.mem_span_range_iff_exists_fun] at hy
            obtain ⟨c, hc⟩ := hy
            have hex_nz : ∃ j : Fin t, c j ≠ 0 := by
              by_contra hall; push Not at hall; apply hy0; rw [← hc]; simp [hall]
            obtain ⟨j₀, hj₀⟩ := hex_nz
            refine ⟨Fin.snoc c 0, a, fun j hj ↦ by
              rw [le_antisymm (Fin.le_last j) hj, Fin.snoc_last],
              ⟨j₀.castSucc, Fin.castSucc_lt_last j₀, by simpa [Fin.snoc_castSucc] using hj₀⟩, ha0,
                ?_⟩
            rw [Fin.sum_univ_castSucc]; simpa [v', Fin.snoc_castSucc, Fin.snoc_last, hc] using hwS
          · obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_map.mp hi'
            obtain ⟨c, a, hc_zero, ⟨j₀, hj₀, hcj₀⟩, ha0, hmemS⟩ := hheavy i₀ hi₀
            refine ⟨Fin.snoc c 0, a, fun j hj ↦ Fin.lastCases (by simp [Fin.snoc_last])
              (fun r hr ↦ by
                simp only [Fin.snoc_castSucc]
                exact hc_zero r (Fin.castSucc_le_castSucc_iff.mp hr)) j hj,
              ⟨j₀.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hj₀,
                by simpa [Fin.snoc_castSucc] using hcj₀⟩, ha0, ?_⟩
            rw [Fin.sum_univ_castSucc]; simpa [v', Fin.snoc_castSucc, Fin.snoc_last] using hmemS
        · intro U hU
          rw [hU, hcard_heavy']
          have hq2R : ((S.filter fun x ↦ x ∈ Ut1).card : ℝ) ≤
              (Fintype.card F : ℝ) ^ 2 * ((S.filter fun x ↦ x ∈ Ut).card : ℝ) := by
                exact_mod_cast hq2_le
          have hstep_pow : (Fintype.card F : ℝ) ^ 2 *
              ((Fintype.card F : ℝ) ^ (2 * heavy.card + 1) * (t : ℝ)) =
              (Fintype.card F : ℝ) ^ (2 * (heavy.card + 1) + 1) * (t : ℝ) := by
            rw [← mul_assoc, ← pow_add]; congr 2; ring
          calc
            _ ≤ (Fintype.card F : ℝ) ^ 2 * ((S.filter fun x ↦ x ∈ Ut).card : ℝ) := hq2R
            _ ≤ (Fintype.card F : ℝ) ^ 2 * ((Fintype.card F : ℝ) ^ (2 * heavy.card +
              1) * (t : ℝ)) :=
              mul_le_mul_of_nonneg_left hUt_card (by positivity)
            _ = (Fintype.card F : ℝ) ^ (2 * (heavy.card + 1) + 1) * (t : ℝ) := hstep_pow
            _ ≤ (Fintype.card F : ℝ) ^ (2 * (heavy.card + 1) + 1) * ((t + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ t) (by positivity)
      · let heavy' : Finset (Fin (t + 1)) := heavy.map Fin.castSuccEmb
        have hcard_heavy' : heavy'.card = heavy.card := Finset.card_map _
        refine ⟨v', heavy', hli',
          fun i ↦ Fin.lastCases (by simp [v', Fin.snoc_last, hv_new_S])
            (fun r ↦ by simp [v', Fin.snoc_castSucc, hvS]) i, ?_, ?_, hgreedy'⟩
        · intro i hi
          obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_map.mp hi
          obtain ⟨c, a, hc_zero, ⟨j₀, hj₀, hcj₀⟩, ha0, hmemS⟩ := hheavy i₀ hi₀
          refine ⟨Fin.snoc c 0, a, fun j hj ↦ Fin.lastCases (by simp [Fin.snoc_last])
            (fun r hr ↦ by
              simp only [Fin.snoc_castSucc]
              exact hc_zero r (Fin.castSucc_le_castSucc_iff.mp hr)) j hj,
            ⟨j₀.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hj₀,
              by simpa [Fin.snoc_castSucc] using hcj₀⟩, ha0, ?_⟩
          rw [Fin.sum_univ_castSucc]; simpa [v', Fin.snoc_castSucc, Fin.snoc_last] using hmemS
        · intro U hU
          rw [hU, hcard_heavy', hsplit_card]; push_cast
          have hΔ_le_q : (Δ : ℝ) ≤ (Fintype.card F : ℝ) ^ (2 * heavy.card + 1) := by
            have h1 : (Δ : ℝ) ≤ (Fintype.card F : ℝ) := by
              exact_mod_cast (by omega : Δ ≤ Fintype.card F)
            exact h1.trans (le_self_pow₀ (by exact_mod_cast Fintype.card_pos) (by omega))
          linarith

end GHKTransition

/-- Extend a linearly independent subset of `S₁` spanning `span S₁` to a basis of `Fin b → F`
using elements of `S₂` when `span S₂ = ⊤`. -/
theorem exists_basis_split_of_span_eq_top {F : Type*} [Field F] [Finite F]
    {b : ℕ} {S₁ S₂ : Set (Fin b → F)} (hS₂ : Submodule.span F S₂ = ⊤) :
    let k := Module.finrank F (Submodule.span F S₁)
    ∃ e : Fin b → (Fin b → F),
      LinearIndependent F e ∧
      (∀ j : Fin b, j.val < k → e j ∈ S₁) ∧
      (∀ j : Fin b, k ≤ j.val → e j ∈ S₂) ∧
      Submodule.span F (Set.range fun j : Fin k ↦ e (j.castLE (by
        have hle := Submodule.finrank_le (Submodule.span F S₁)
        simpa [Module.finrank_pi, Fintype.card_fin] using hle))) = Submodule.span F S₁ := by
  classical
  intro k
  have hk_le : k ≤ b := by
    have hle := Submodule.finrank_le (Submodule.span F S₁)
    simpa [Module.finrank_pi, Fintype.card_fin] using hle
  obtain ⟨I₁, hI₁_sub, hI₁_span, hI₁_li⟩ := exists_linearIndependent F S₁
  obtain ⟨J, hJ_sub, hI₁_J, hJ_span_sub, hJ_li⟩ :=
    exists_linearIndepOn_id_extension hI₁_li (Set.subset_union_left (s := I₁) (t := S₂))
  have hJ_top : Submodule.span F J = ⊤ := by
    rw [eq_top_iff, ← hS₂, Submodule.span_le]
    exact Set.subset_union_right.trans hJ_span_sub
  have : Fintype I₁ := Fintype.ofFinite I₁
  have : Fintype J := Fintype.ofFinite J
  have : Fintype ↥(J \ I₁) := Fintype.ofFinite ↥(J \ I₁)
  have hI₁_card : Fintype.card I₁ = k := by
    have h := finrank_span_eq_card hI₁_li
    rw [Subtype.range_coe, hI₁_span] at h
    exact h.symm
  have hJ_card : Fintype.card J = b := by
    have h := finrank_span_eq_card hJ_li
    rw [show (Set.range fun x : J ↦ id x.1) = J from Subtype.range_coe,
      hJ_top, finrank_top, Module.finrank_pi, Fintype.card_fin] at h
    exact h.symm
  have hDiff_card : Fintype.card ↥(J \ I₁) = b - k := by
    have hsum : Fintype.card I₁ + Fintype.card ↥(J \ I₁) = Fintype.card J := by
      have e : (I₁ ⊕ ↥(J \ I₁)) ≃ J :=
        { toFun := Sum.elim (fun x ↦ ⟨x.1, hI₁_J x.2⟩) (fun x ↦ ⟨x.1, x.2.1⟩)
          invFun := fun x ↦ if hx : x.1 ∈ I₁ then Sum.inl ⟨x.1, hx⟩ else Sum.inr ⟨x.1, x.2, hx⟩
          left_inv := fun s ↦ by
            cases s with
            | inl x => simp [x.2]
            | inr x => simp [x.2.2]
          right_inv := fun x ↦ by
            by_cases hx : x.1 ∈ I₁ <;> simp [hx] }
      rw [← Fintype.card_sum, Fintype.card_congr e]
    omega
  let e1 : Fin k ≃ I₁ := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hI₁_card])
  let e2 : Fin (b - k) ≃ ↥(J \ I₁) := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hDiff_card])
  let e : Fin b → (Fin b → F) := fun j ↦
    if h : j.val < k then (e1 ⟨j.val, h⟩).1 else (e2 ⟨j.val - k, by omega⟩).1
  have he_inj : Function.Injective e := by
    intro j₁ j₂ heq; dsimp only [e] at heq
    split_ifs at heq with h1 h2 h2
    · exact Fin.ext (by simpa using congrArg Fin.val (e1.injective (Subtype.ext heq)))
    · exfalso; exact (e2 ⟨j₂.val - k, by omega⟩).2.2 (heq ▸ (e1 ⟨j₁.val, h1⟩).2)
    · exfalso; exact (e2 ⟨j₁.val - k, by omega⟩).2.2 (heq.symm ▸ (e1 ⟨j₂.val, h2⟩).2)
    · have hv : j₁.val - k = j₂.val - k :=
        by simpa using congrArg Fin.val (e2.injective (Subtype.ext heq))
      exact Fin.ext (by omega)
  have he_memJ : ∀ j, e j ∈ J := fun j ↦ by
    dsimp only [e]; split_ifs with h
    · exact hI₁_J (e1 ⟨j.val, h⟩).2
    · exact (e2 ⟨j.val - k, by omega⟩).2.1
  refine ⟨e, hJ_li.comp (fun j ↦ ⟨e j, he_memJ j⟩) (fun _ _ h ↦ he_inj (congrArg Subtype.val h)),
    fun j hj ↦ by dsimp only [e]; rw [dite_eq_left hj]; exact hI₁_sub (e1 ⟨j.val, hj⟩).2,
    fun j hj ↦ by
      have hnot : ¬ j.val < k := by omega
      dsimp only [e]; rw [dite_eq_right hnot]
      exact (hJ_sub (e2 ⟨j.val - k, by omega⟩).2.1).resolve_left
        (e2 ⟨j.val - k, by omega⟩).2.2, ?_⟩
  rw [← hI₁_span]; congr 1; ext x; simp only [Set.mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    dsimp only [e, Fin.val_castLE]
    rw [dite_eq_left j.isLt]
    exact (e1 j).2
  · intro hx
    obtain ⟨j, hj⟩ := e1.surjective ⟨x, hx⟩
    refine ⟨j, ?_⟩
    dsimp only [e, Fin.val_castLE]
    rw [dite_eq_left j.isLt]
    exact congrArg Subtype.val hj

section GHKTransitionProd

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma sum_indicator_eq_sum_filter {α : Type*} [Fintype α] (R : α → Prop)
    [DecidablePred R] (g : α → ℝ) :
    (∑ x : α, {x | R x}.indicator g x) = ∑ x ∈ Finset.univ.filter R, g x := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : R x
  · rw [Set.indicator_of_mem hx]; simp only [hx, ↓reduceIte]
  · rw [Set.indicator_of_notMem hx]; simp only [hx, ↓reduceIte]

/-- Product-measure chain-rule bound for `μ_ρ^n` over `m` independent vectors with heavy steps
`H`. -/
theorem sum_muRho_prod_le {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1 - 1 / (Fintype.card F : ℝ)) {δ : ℝ} (_hδ : 0 ≤ δ) :
    ∀ (m : ℕ) (H : Finset (Fin m))
      (Q : ∀ j : Fin m, (Fin j.val → (Fin n → F)) → (Fin n → F) → Prop),
      (∀ j ∈ H, ∀ prev : Fin j.val → (Fin n → F),
        ∑ v : Fin n → F,
          {v | Q j prev v}.indicator
            (fun v ↦ ∏ i : Fin n, (muRho F hρ0 hρ1 (v i)).toReal) v ≤
          (Fintype.card F : ℝ) ^ (-(δ * (n : ℝ)))) →
      ∑ M : Fin m → (Fin n → F),
        {M | ∀ j ∈ H, Q j (fun r ↦ M (r.castLE j.isLt.le)) (M j)}.indicator
          (fun M ↦ ∏ j : Fin m, ∏ i : Fin n, (muRho F hρ0 hρ1 (M j i)).toReal) M ≤
        (Fintype.card F : ℝ) ^ (-((H.card : ℝ) * δ * (n : ℝ))) := by
  classical
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmu_sum1 : ∑ v : Fin n → F, ∏ i : Fin n, (muRho F hρ0 hρ1 (v i)).toReal = 1 := by
    have h := (Fintype.prod_sum (fun (_ : Fin n) (x : F) ↦ (muRho F hρ0 hρ1 x).toReal)).symm
    simpa [pmfSumToReal_eq_one] using h
  suffices hcore : ∀ (m : ℕ) (H : Finset (Fin m))
      (Q : ∀ j : Fin m, (Fin j.val → (Fin n → F)) → (Fin n → F) → Prop),
      (∀ j ∈ H, ∀ prev : Fin j.val → (Fin n → F),
        ∑ v ∈ Finset.univ.filter (Q j prev), ∏ i : Fin n, (muRho F hρ0 hρ1 (v i)).toReal ≤
          (Fintype.card F : ℝ) ^ (-(δ * (n : ℝ)))) →
      ∑ M ∈ Finset.univ.filter (fun M : Fin m → (Fin n → F) ↦
          ∀ j ∈ H, Q j (fun r ↦ M (r.castLE j.isLt.le)) (M j)),
          ∏ j : Fin m, ∏ i : Fin n, (muRho F hρ0 hρ1 (M j i)).toReal ≤
        (Fintype.card F : ℝ) ^ (-((H.card : ℝ) * δ * (n : ℝ))) by
    intro m H Q hQ
    rw [sum_indicator_eq_sum_filter]
    exact hcore m H Q fun j hj prev ↦ by
      rw [← sum_indicator_eq_sum_filter]; exact hQ j hj prev
  intro m
  induction m with
  | zero =>
    intro H Q _
    have hH0 : H = ∅ := Finset.eq_empty_of_isEmpty H
    subst hH0
    simp [Finset.sum_const]
  | succ m ih =>
    intro H Q hQ
    let H' : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.castSucc ∈ H
    let Q' : ∀ j : Fin m, (Fin j.val → (Fin n → F)) → (Fin n → F) → Prop :=
      fun j prev v ↦ Q j.castSucc prev v
    have hih := ih H' Q' (fun j hj prev ↦ hQ j.castSucc (Finset.mem_filter.mp hj).2 prev)
    let eSnoc : (Fin (m + 1) → (Fin n → F)) ≃ (Fin m → (Fin n → F)) × (Fin n → F) :=
      { toFun := fun M ↦ (fun j ↦ M j.castSucc, M (Fin.last m))
        invFun := fun p ↦ Fin.snoc (α := fun _ ↦ Fin n → F) p.1 p.2
        left_inv := fun M ↦ by
          ext j i; refine Fin.lastCases (by simp [Fin.snoc_last])
            (fun r ↦ by simp [Fin.snoc_castSucc]) j
        right_inv := fun ⟨M', v⟩ ↦ by
          refine Prod.ext ?_ (Fin.snoc_last (α := fun _ ↦ Fin n → F) v M')
          funext j; exact Fin.snoc_castSucc (α := fun _ ↦ Fin n → F) v M' j }
    rw [Finset.sum_filter, ← Fintype.sum_equiv eSnoc.symm _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hstep :
        (∑ M' : Fin m → (Fin n → F), ∑ v : Fin n → F,
            (if ∀ j ∈ H, Q j (fun r ↦ Fin.snoc (α := fun _ ↦ Fin n → F) M' v (r.castLE j.isLt.le))
                (Fin.snoc (α := fun _ ↦ Fin n → F) M' v j)
              then ∏ j : Fin (m + 1), ∏ i : Fin n,
                (muRho F hρ0 hρ1 (Fin.snoc (α := fun _ ↦ Fin n → F) M' v j i)).toReal
              else 0)) ≤
          (∑ M' ∈ Finset.univ.filter (fun M' : Fin m → (Fin n → F) ↦
              ∀ j ∈ H', Q' j (fun r ↦ M' (r.castLE j.isLt.le)) (M' j)),
              ∏ j : Fin m, ∏ i : Fin n, (muRho F hρ0 hρ1 (M' j i)).toReal) *
          (if Fin.last m ∈ H then (Fintype.card F : ℝ) ^ (-(δ * (n : ℝ))) else 1) := by
      rw [Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_le_sum fun M' _ ↦ ?_
      have hprod_split : ∀ v : Fin n → F,
          (∏ j : Fin (m + 1), ∏ i : Fin n,
            (muRho F hρ0 hρ1 (Fin.snoc (α := fun _ ↦ Fin n → F) M' v j i)).toReal) =
            (∏ j : Fin m, ∏ i : Fin n, (muRho F hρ0 hρ1 (M' j i)).toReal) *
              (∏ i : Fin n, (muRho F hρ0 hρ1 (v i)).toReal) := fun v ↦ by
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have hcond_split : ∀ v : Fin n → F,
          (∀ j ∈ H, Q j (fun r ↦ Fin.snoc (α := fun _ ↦ Fin n → F) M' v (r.castLE j.isLt.le))
              (Fin.snoc (α := fun _ ↦ Fin n → F) M' v j)) ↔
            (∀ j ∈ H', Q' j (fun r ↦ M' (r.castLE j.isLt.le)) (M' j)) ∧
            (Fin.last m ∈ H → Q (Fin.last m) (fun r ↦ M' (r.castLE (by omega))) v) := by
        intro v
        have hsnoc_lt : ∀ (r : Fin (m + 1)) (hr : r.val < m),
            Fin.snoc (α := fun _ ↦ Fin n → F) M' v r = M' ⟨r.val, hr⟩ := fun r hr ↦ by
          have heq : r = (⟨r.val, hr⟩ : Fin m).castSucc := Fin.ext rfl
          conv_lhs => rw [heq]
          exact Fin.snoc_castSucc (α := fun _ ↦ Fin n → F) v M' ⟨r.val, hr⟩
        have hsnoc_cast : ∀ (k : ℕ) (hk : k ≤ m) (r : Fin k),
            Fin.snoc (α := fun _ ↦ Fin n → F) M' v (r.castLE (by omega)) =
              M' (r.castLE hk) := fun k hk r ↦
          hsnoc_lt (r.castLE (by omega)) (lt_of_lt_of_le r.isLt hk)
        constructor
        · intro h
          refine ⟨fun j hj ↦ ?_, fun hlast ↦ ?_⟩
          · have h1 := h j.castSucc (Finset.mem_filter.mp hj).2
            rw [Fin.snoc_castSucc] at h1
            convert h1 using 1
            funext r
            exact (hsnoc_cast j.val j.isLt.le r).symm
          · have h1 := h (Fin.last m) hlast
            rw [Fin.snoc_last] at h1
            convert h1 using 1
            funext r
            exact (hsnoc_cast m (le_refl m) r).symm
        · rintro ⟨h1, h2⟩ j hj
          refine Fin.lastCases (fun hlast ↦ ?_) (fun r hr ↦ ?_) j hj
          · rw [Fin.snoc_last]
            convert h2 hlast using 1
            funext s
            exact hsnoc_cast m (le_refl m) s
          · rw [Fin.snoc_castSucc]
            convert h1 r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩) using 1
            funext s
            exact hsnoc_cast r.val r.isLt.le s
      by_cases hM' : ∀ j ∈ H', Q' j (fun r ↦ M' (r.castLE j.isLt.le)) (M' j)
      · rw [ite_eq_left hM']
        simp_rw [hprod_split]
        have hsum_v :
            (∑ v : Fin n → F,
                if ∀ j ∈ H, Q j (fun r ↦ Fin.snoc (α := fun _ ↦ Fin n → F) M' v
                    (r.castLE j.isLt.le)) (Fin.snoc (α := fun _ ↦ Fin n → F) M' v j)
                then (∏ j : Fin m, ∏ i : Fin n, (muRho F hρ0 hρ1 (M' j i)).toReal) *
                  (∏ i : Fin n, (muRho F hρ0 hρ1 (v i)).toReal) else 0) =
              (∏ j : Fin m, ∏ i : Fin n, (muRho F hρ0 hρ1 (M' j i)).toReal) *
                (∑ v : Fin n → F,
                  if (Fin.last m ∈ H → Q (Fin.last m) (fun r ↦ M' (r.castLE (by omega))) v)
                  then ∏ i : Fin n, (muRho F hρ0 hρ1 (v i)).toReal else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases hv : Fin.last m ∈ H → Q (Fin.last m) (fun r ↦ M' (r.castLE (by omega))) v
          · rw [ite_eq_left ((hcond_split v).mpr ⟨hM', hv⟩), ite_eq_left hv]
          · rw [ite_eq_right (mt (fun h ↦ ((hcond_split v).mp h).2) hv),
              ite_eq_right hv, mul_zero]
        rw [hsum_v]
        refine mul_le_mul_of_nonneg_left ?_
          (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
        by_cases hlast : Fin.last m ∈ H
        · rw [ite_eq_left hlast]
          have hfilt : (∑ v : Fin n → F,
              if (Fin.last m ∈ H → Q (Fin.last m) (fun r ↦ M' (r.castLE (by omega))) v)
              then ∏ i : Fin n, (muRho F hρ0 hρ1 (v i)).toReal else 0) =
            ∑ v ∈ Finset.univ.filter (Q (Fin.last m) (fun r ↦ M' (r.castLE (by omega)))),
              ∏ i : Fin n, (muRho F hρ0 hρ1 (v i)).toReal := by
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun v _ ↦ by simp [hlast]
          rw [hfilt]; exact hQ (Fin.last m) hlast _
        · rw [ite_eq_right hlast]; simp [hlast, hmu_sum1]
      · rw [ite_eq_right hM', zero_mul]
        exact le_of_eq (Finset.sum_eq_zero fun v _ ↦ by
          rw [ite_eq_right (mt (fun h ↦ ((hcond_split v).mp h).1) hM')])
    have hcard_H : H.card = H'.card + if Fin.last m ∈ H then 1 else 0 := by
      have hmap : H'.card = (H.filter fun j : Fin (m + 1) ↦ j ≠ Fin.last m).card := by
        refine Finset.card_bij (fun j _ ↦ j.castSucc)
          (fun j hj ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, Fin.castSucc_ne_last j⟩)
          (fun _ _ _ _ h ↦ Fin.castSucc_injective m h) (fun j hj ↦ ?_)
        obtain ⟨hjH, hjne⟩ := Finset.mem_filter.mp hj
        refine ⟨⟨j.val, by have := j.isLt; have : j.val ≠ m := fun h ↦ hjne (Fin.ext h); omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by convert hjH using 1; exact Fin.ext rfl⟩,
          by apply Fin.ext; rfl⟩
      rw [hmap]
      have hsplit := Finset.card_filter_add_card_filter_not (s := H)
        (p := fun j : Fin (m + 1) ↦ j ≠ Fin.last m)
      have hlast_card : (H.filter fun j : Fin (m + 1) ↦ ¬ j ≠ Fin.last m).card =
          if Fin.last m ∈ H then 1 else 0 := by
        split_ifs with h
        · have : H.filter (fun j ↦ ¬ j ≠ Fin.last m) = {Fin.last m} := by
            ext j; simp only [Finset.mem_filter, not_not, Finset.mem_singleton]
            exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨hx ▸ h, hx⟩⟩
          rw [this, Finset.card_singleton]
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j hj; simp [show j ≠ Fin.last m from fun heq ↦ h (heq ▸ hj)]
      omega
    refine hstep.trans
      ((mul_le_mul_of_nonneg_right hih (by split_ifs <;> positivity)).trans (le_of_eq ?_))
    rw [hcard_H]
    split_ifs with hlast
    · rw [← Real.rpow_add hq_pos]; congr 1; push_cast; ring
    · rw [mul_one, Nat.add_zero]

end GHKTransitionProd

end PaperLib.InformationTheory.Coding
