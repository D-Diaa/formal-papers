module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Optimal Scaling Constant for Grand and Small Lebesgue Sequence Spaces

This module establishes the Lambert $W(1 / \mathrm{e})$ scaling constant governing the supremum
of $\varepsilon^{1 / (1 + \varepsilon)}$ over $\varepsilon > 0$ and the truncated parameter-range
norm equivalence for grand and small Lebesgue sequence spaces.

## Main definitions

* `PaperLib.Real.lambertWInvE`: the unique positive real solution $w_* > 0$ to
  $w_* \exp(w_*) = \exp(-1)$, i.e. $W(1 / \mathrm{e})$.
* `PaperLib.Real.grandTruncConst`: truncated-interval comparison constant
  $c(\varepsilon_0) = (\mathrm{e} \, w_* \, \varepsilon_0^{1 / (1 + \varepsilon_0)})^{-1} \ge 1$
  for $\varepsilon_0 > 0$.

## Main results

* `PaperLib.Real.lambertWInvE_pos`, `PaperLib.Real.lambertWInvE_mul_exp`,
  `PaperLib.Real.lambertWInvE_unique`, `PaperLib.Real.lambertWInvE_lt_one`,
  `PaperLib.Real.exp_one_mul_lambertWInvE_lt_one`: defining equations and strict unit-interval
  bounds for $w_*$.
* `PaperLib.Real.rpow_one_div_one_add_le`, `PaperLib.Real.iSup_rpow_one_div_one_add`: sharp upper
  bound $\varepsilon^{1 / (1 + \varepsilon)} \le (\mathrm{e} \, w_*)^{-1}$ for all $\varepsilon > 0$
  attained at $\varepsilon = w_*^{-1}$.
* `PaperLib.Real.rpow_neg_one_div_one_add_ge`, `PaperLib.Real.iInf_rpow_neg_one_div_one_add`: sharp
  lower bound $\mathrm{e} \, w_* \le \varepsilon^{-1 / (1 + \varepsilon)}$ for all $\varepsilon > 0$
  attained at $\varepsilon = w_*^{-1}$.
* `PaperLib.Real.one_le_grandTruncConst`, `PaperLib.Real.rpow_one_div_one_add_le_trunc`:
  truncated-interval comparison bounds for $c(\varepsilon_0)$.

## References

* A. Fiorenza, G. E. Karadzhov, *Grand and small Lebesgue spaces and their analogs*,
  Z. Anal. Anwend. 23 (2004), 657–681, DOI: `10.4171/zaa/1215`.
* C. Capone, A. Fiorenza, *On small Lebesgue spaces*,
  J. Funct. Spaces Appl. 3 (2005), 73–89, DOI: `10.1155/2005/192538`.
* G. Di Fratta, A. Fiorenza, *A direct approach to the duality of grand and small Lebesgue spaces*,
  Nonlinear Anal. 70 (2008), 2582–2592, DOI: `10.1016/j.na.2008.03.044`.
* H. Triebel, *Theory of Function Spaces*, Springer, 1983, ISBN: `9783034604154`.
* D. E. Edmunds, W. D. Evans, *Hardy Operators, Function Spaces and Embeddings*, Springer, 2004,
  DOI: `10.1007/978-3-662-07731-3`.
-/

public section

open Filter Set

namespace PaperLib.Real

theorem exists_lambertWInvE :
    ∃ w : ℝ, 0 < w ∧ w * Real.exp w = Real.exp (-1) := by
  have hcont : Continuous (fun y : ℝ ↦ y * Real.exp y) :=
    continuous_id.mul Real.continuous_exp
  have h0 : (0 : ℝ) * Real.exp 0 ≤ Real.exp (-1) := by
    rw [zero_mul]
    exact (Real.exp_pos (-1)).le
  have h1 : Real.exp (-1) ≤ (1 : ℝ) * Real.exp 1 := by
    rw [one_mul]
    exact Real.exp_le_exp.mpr (by norm_num)
  obtain ⟨w, hw_mem, hw_eq⟩ :=
    intermediate_value_Icc (zero_le_one' ℝ) hcont.continuousOn ⟨h0, h1⟩
  refine ⟨w, lt_of_le_of_ne hw_mem.1 (fun h0w ↦ ?_), hw_eq⟩
  dsimp only at hw_eq
  rw [← h0w, zero_mul] at hw_eq
  exact (Real.exp_pos (-1)).ne hw_eq

/-- The Lambert $W(1 / \mathrm{e})$ constant: the unique positive real solution $w_* > 0$ to
$w_* \exp(w_*) = \exp(-1)$. -/
@[expose] noncomputable def lambertWInvE : ℝ :=
  Classical.choose exists_lambertWInvE

theorem lambertWInvE_def : lambertWInvE = Classical.choose exists_lambertWInvE := rfl

/-- Positivity of `PaperLib.Real.lambertWInvE`: $0 < W(1 / \mathrm{e})$. -/
theorem lambertWInvE_pos : 0 < lambertWInvE :=
  (Classical.choose_spec exists_lambertWInvE).1

/-- Defining equation of `PaperLib.Real.lambertWInvE`:
$W(1 / \mathrm{e}) \exp(W(1 / \mathrm{e})) = \mathrm{e}^{-1}$. -/
theorem lambertWInvE_mul_exp :
    lambertWInvE * Real.exp lambertWInvE = Real.exp (-1) :=
  (Classical.choose_spec exists_lambertWInvE).2

/-- Uniqueness of the positive solution to $w \exp(w) = \exp(-1)$. -/
theorem lambertWInvE_unique {w : ℝ} (hw : 0 < w) (h : w * Real.exp w = Real.exp (-1)) :
    w = lambertWInvE := by
  by_contra hne
  have hstrict : ∀ {a b : ℝ}, 0 < a → a < b → a * Real.exp a < b * Real.exp b := by
    intro a b ha hab
    calc a * Real.exp a
        ≤ b * Real.exp a := mul_le_mul_of_nonneg_right hab.le (Real.exp_pos a).le
      _ < b * Real.exp b := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hab) (ha.trans hab)
  rcases lt_trichotomy w lambertWInvE with hlt | rfl | hgt
  · exact (hstrict hw hlt).ne (h.trans lambertWInvE_mul_exp.symm)
  · exact hne rfl
  · exact (hstrict lambertWInvE_pos hgt).ne (lambertWInvE_mul_exp.trans h.symm)

/-- Strict upper bound $W(1 / \mathrm{e}) < 1$. -/
theorem lambertWInvE_lt_one : lambertWInvE < 1 := by
  by_contra hge
  push Not at hge
  have h1 : Real.exp (-1) < (1 : ℝ) * Real.exp 1 := by
    rw [one_mul]
    exact Real.exp_lt_exp.mpr (by norm_num)
  have h2 : (1 : ℝ) * Real.exp 1 ≤ lambertWInvE * Real.exp lambertWInvE :=
    mul_le_mul hge (Real.exp_le_exp.mpr hge) (Real.exp_pos 1).le lambertWInvE_pos.le
  linarith [lambertWInvE_mul_exp]

/-- Strict bound $\mathrm{e} \, W(1 / \mathrm{e}) < 1$. -/
theorem exp_one_mul_lambertWInvE_lt_one : Real.exp 1 * lambertWInvE < 1 := by
  have hexp1 : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hprod : Real.exp 1 * lambertWInvE = (Real.exp lambertWInvE)⁻¹ := by
    calc Real.exp 1 * lambertWInvE
        = Real.exp 1 * (lambertWInvE * Real.exp lambertWInvE) *
            (Real.exp lambertWInvE)⁻¹ := by
          rw [mul_assoc, mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
      _ = Real.exp 1 * Real.exp (-1) * (Real.exp lambertWInvE)⁻¹ := by
          rw [lambertWInvE_mul_exp]
      _ = (Real.exp lambertWInvE)⁻¹ := by rw [hexp1, one_mul]
  rw [hprod]
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr lambertWInvE_pos)

/-- Positivity of $\mathrm{e} \, W(1 / \mathrm{e})$. -/
theorem exp_one_mul_lambertWInvE_pos : 0 < Real.exp 1 * lambertWInvE :=
  mul_pos (Real.exp_pos 1) lambertWInvE_pos

private lemma log_lambertWInvE_eq : Real.log lambertWInvE = -1 - lambertWInvE := by
  have h := congrArg Real.log lambertWInvE_mul_exp
  rw [Real.log_mul lambertWInvE_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at h
  linarith

private lemma exp_lambertWInvE_eq_inv :
    Real.exp lambertWInvE = (Real.exp 1 * lambertWInvE)⁻¹ := by
  have hexp1 : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hprod : Real.exp 1 * lambertWInvE = (Real.exp lambertWInvE)⁻¹ := by
    calc Real.exp 1 * lambertWInvE
        = Real.exp 1 * (lambertWInvE * Real.exp lambertWInvE) *
            (Real.exp lambertWInvE)⁻¹ := by
          rw [mul_assoc, mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
      _ = Real.exp 1 * Real.exp (-1) * (Real.exp lambertWInvE)⁻¹ := by
          rw [lambertWInvE_mul_exp]
      _ = (Real.exp lambertWInvE)⁻¹ := by rw [hexp1, one_mul]
  rw [hprod, inv_inv]

/-- Sharp Lambert-$W$ upper bound: for every $\varepsilon > 0$,
$\varepsilon^{1 / (1 + \varepsilon)} \le (\mathrm{e} \, W(1 / \mathrm{e}))^{-1}$. -/
theorem rpow_one_div_one_add_le {ε : ℝ} (hε : 0 < ε) :
    ε ^ (1 / (1 + ε)) ≤ (Real.exp 1 * lambertWInvE)⁻¹ := by
  have hlog : Real.log (lambertWInvE * ε) ≤ lambertWInvE * ε - 1 :=
    Real.log_le_sub_one_of_pos (mul_pos lambertWInvE_pos hε)
  rw [Real.log_mul lambertWInvE_pos.ne' hε.ne', log_lambertWInvE_eq] at hlog
  have h1ε : 0 < 1 + ε := by linarith
  have hdiv : Real.log ε * (1 / (1 + ε)) ≤ lambertWInvE := by
    rw [mul_one_div, div_le_iff₀ h1ε]
    linarith
  rw [Real.rpow_def_of_pos hε, ← exp_lambertWInvE_eq_inv]
  exact Real.exp_le_exp.mpr hdiv

/-- Exact value of $\varepsilon^{1 / (1 + \varepsilon)}$ at the maximizer
$\varepsilon = W(1 / \mathrm{e})^{-1}$. -/
theorem rpow_one_div_one_add_at_inv_lambertWInvE :
    lambertWInvE⁻¹ ^ (1 / (1 + lambertWInvE⁻¹)) = (Real.exp 1 * lambertWInvE)⁻¹ := by
  have hpos : 0 < lambertWInvE⁻¹ := inv_pos.mpr lambertWInvE_pos
  have harg : -(-1 - lambertWInvE) * (1 / (1 + lambertWInvE⁻¹)) = lambertWInvE := by
    have h1 : (1 : ℝ) + lambertWInvE⁻¹ = (lambertWInvE + 1) / lambertWInvE := by
      field_simp [lambertWInvE_pos.ne']
    rw [h1, one_div_div, neg_sub, sub_neg_eq_add,
      mul_div_cancel₀ _ (add_pos lambertWInvE_pos one_pos).ne']
  rw [Real.rpow_def_of_pos hpos, Real.log_inv, log_lambertWInvE_eq, harg,
    ← exp_lambertWInvE_eq_inv]

/-- Exact supremum $\sup_{\varepsilon > 0} \varepsilon^{1 / (1 + \varepsilon)} =
(\mathrm{e} \, W(1 / \mathrm{e}))^{-1}$. -/
theorem iSup_rpow_one_div_one_add :
    (⨆ ε : {ε : ℝ // 0 < ε}, (ε.1 : ℝ) ^ (1 / (1 + ε.1))) =
      (Real.exp 1 * lambertWInvE)⁻¹ := by
  refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt
    (fun ε ↦ rpow_one_div_one_add_le ε.2) (fun y hy ↦ ?_)
  refine ⟨⟨lambertWInvE⁻¹, inv_pos.mpr lambertWInvE_pos⟩, ?_⟩
  simpa only [rpow_one_div_one_add_at_inv_lambertWInvE] using hy

/-- Sharp Lambert-$W$ lower bound for the reciprocal scaling: for every $\varepsilon > 0$,
$\mathrm{e} \, W(1 / \mathrm{e}) \le \varepsilon^{-1 / (1 + \varepsilon)}$. -/
theorem rpow_neg_one_div_one_add_ge {ε : ℝ} (hε : 0 < ε) :
    Real.exp 1 * lambertWInvE ≤ ε ^ (-1 / (1 + ε)) := by
  have hle := rpow_one_div_one_add_le hε
  have hpos : 0 < ε ^ (1 / (1 + ε)) := Real.rpow_pos_of_pos hε _
  have hinv : Real.exp 1 * lambertWInvE ≤ (ε ^ (1 / (1 + ε)))⁻¹ := by
    rw [← inv_inv (Real.exp 1 * lambertWInvE)]
    exact inv_anti₀ hpos hle
  rwa [← Real.rpow_neg hε.le, ← neg_div] at hinv

/-- Exact value of $\varepsilon^{-1 / (1 + \varepsilon)}$ at the minimizer
$\varepsilon = W(1 / \mathrm{e})^{-1}$. -/
theorem rpow_neg_one_div_one_add_at_inv_lambertWInvE :
    lambertWInvE⁻¹ ^ (-1 / (1 + lambertWInvE⁻¹)) = Real.exp 1 * lambertWInvE := by
  have hpos : 0 < lambertWInvE⁻¹ := inv_pos.mpr lambertWInvE_pos
  rw [neg_div, Real.rpow_neg hpos.le, rpow_one_div_one_add_at_inv_lambertWInvE, inv_inv]

/-- Exact infimum $\inf_{\varepsilon > 0} \varepsilon^{-1 / (1 + \varepsilon)} =
\mathrm{e} \, W(1 / \mathrm{e})$. -/
theorem iInf_rpow_neg_one_div_one_add :
    (⨅ ε : {ε : ℝ // 0 < ε}, (ε.1 : ℝ) ^ (-1 / (1 + ε.1))) =
      Real.exp 1 * lambertWInvE := by
  refine ciInf_eq_of_forall_ge_of_forall_gt_exists_lt
    (fun ε ↦ rpow_neg_one_div_one_add_ge ε.2) (fun y hy ↦ ?_)
  refine ⟨⟨lambertWInvE⁻¹, inv_pos.mpr lambertWInvE_pos⟩, ?_⟩
  simpa only [rpow_neg_one_div_one_add_at_inv_lambertWInvE] using hy

/-- Truncated-interval equivalence constant
$c(\varepsilon_0) = \frac{1}{\mathrm{e} \, W(1 / \mathrm{e})}
\varepsilon_0^{-1 / (1 + \varepsilon_0)}$ for $\varepsilon_0 > 0$. -/
@[expose] noncomputable def grandTruncConst (ε₀ : ℝ) : ℝ :=
  (Real.exp 1 * lambertWInvE)⁻¹ * ε₀ ^ (-1 / (1 + ε₀))

theorem grandTruncConst_def (ε₀ : ℝ) :
    grandTruncConst ε₀ = (Real.exp 1 * lambertWInvE)⁻¹ * ε₀ ^ (-1 / (1 + ε₀)) := rfl

/-- Positivity of `PaperLib.Real.grandTruncConst ε₀` for $\varepsilon_0 > 0$. -/
theorem grandTruncConst_pos {ε₀ : ℝ} (hε₀ : 0 < ε₀) : 0 < grandTruncConst ε₀ :=
  mul_pos (inv_pos.mpr exp_one_mul_lambertWInvE_pos) (Real.rpow_pos_of_pos hε₀ _)

/-- Lower bound $1 \le c(\varepsilon_0)$ for all $\varepsilon_0 > 0$. -/
theorem one_le_grandTruncConst {ε₀ : ℝ} (hε₀ : 0 < ε₀) : 1 ≤ grandTruncConst ε₀ := by
  rw [grandTruncConst_def]
  have hge := rpow_neg_one_div_one_add_ge hε₀
  calc (1 : ℝ) = (Real.exp 1 * lambertWInvE)⁻¹ * (Real.exp 1 * lambertWInvE) :=
        (inv_mul_cancel₀ exp_one_mul_lambertWInvE_pos.ne').symm
    _ ≤ (Real.exp 1 * lambertWInvE)⁻¹ * ε₀ ^ (-1 / (1 + ε₀)) :=
        mul_le_mul_of_nonneg_left hge (inv_pos.mpr exp_one_mul_lambertWInvE_pos).le

/-- Tail comparison bound for $\varepsilon, \varepsilon_0 > 0$:
$\varepsilon^{1 / (1 + \varepsilon)} \le c(\varepsilon_0) \,
\varepsilon_0^{1 / (1 + \varepsilon_0)}$. -/
theorem rpow_one_div_one_add_le_trunc {ε₀ ε : ℝ} (hε₀ : 0 < ε₀) (hε : 0 < ε) :
    ε ^ (1 / (1 + ε)) ≤ grandTruncConst ε₀ * ε₀ ^ (1 / (1 + ε₀)) := by
  have hcancel : ε₀ ^ (-1 / (1 + ε₀)) * ε₀ ^ (1 / (1 + ε₀)) = 1 := by
    rw [← Real.rpow_add hε₀, neg_div, neg_add_cancel, Real.rpow_zero]
  rw [grandTruncConst_def, mul_assoc, hcancel, mul_one]
  exact rpow_one_div_one_add_le hε

end PaperLib.Real
