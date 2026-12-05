module

public import Mathlib.Data.EReal.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Denjoy Sequences, Kra--Schmeling Bounds, and Classical Examples

Formalization of Denjoy gap-weight sequences, Kra--Schmeling polynomial lower bounds, asymptotic
smoothness-ratio criteria for symmetric sequences, and the classical zeta Denjoy sequence:
- Extended-real smoothness ratio `Dynamics.denjoySmoothnessRatio` and the Denjoy sequence predicate
  `Dynamics.IsDenjoySeq` of class $\delta \in (0, 1)$.
- Kra--Schmeling Lemma 2.3 polynomial lower bounds (`Dynamics.exists_rpow_lt_of_isDenjoySeq`,
  `Dynamics.exists_le_forall_natAbs_le_of_isDenjoySeq`, `Dynamics.exists_le_ciInf_of_isDenjoySeq`).
- Asymptotic smoothness-ratio helpers for symmetric sequences
  (`Dynamics.tendsto_log_div_log_of_bounds`, `Dynamics.tendsto_denjoySmoothnessRatio_of_symm`).
- Classical Denjoy sequence `Dynamics.classicalDenjoySeq` with Riemann zeta normalization formula
  `Dynamics.classicalDenjoyNormConst_inv_eq_riemannZeta`, `IsDenjoySeq δ` proof, and
  sharpness/non-vacuity witnesses.

## Main declarations
- `Dynamics.denjoySmoothnessRatio`, `Dynamics.IsDenjoySeq`: smoothness ratio and Denjoy sequence
  predicate.
- `Dynamics.exists_rpow_lt_of_isDenjoySeq`, `Dynamics.exists_le_forall_natAbs_le_of_isDenjoySeq`,
  `Dynamics.exists_le_ciInf_of_isDenjoySeq`: Kra--Schmeling polynomial lower bounds.
- `Dynamics.tendsto_log_div_log_of_bounds`, `Dynamics.tendsto_denjoySmoothnessRatio_of_symm`:
  logarithmic and symmetric smoothness-ratio convergence criteria.
- `Dynamics.classicalDenjoyNormConst`, `Dynamics.classicalDenjoySeq`,
  `Dynamics.classicalDenjoyNormConst_inv_eq_riemannZeta`,
  `Dynamics.isDenjoySeq_classicalDenjoySeq`, `Dynamics.not_isDenjoySeq_zero`,
  `Dynamics.not_isDenjoySeq_classicalDenjoySeq_of_ne`: classical $(|n| + 1)^{-1/\delta}$ Denjoy
  sequences and sharpness witnesses.
-/

@[expose] public section

namespace Dynamics

open Filter Function Set
open scoped Topology

section DenjoySequences

/-- Extended-real smoothness ratio $\ln |\ell_n - \ell_{n+1}| / \ln \ell_n$ in `EReal`, returning
`0` outside $0 < \ell_n < 1$ and `⊤` when $\ell_n = \ell_{n+1}$ with $0 < \ell_n < 1$. -/
noncomputable def denjoySmoothnessRatio (ℓ : ℤ → ℝ) (n : ℤ) : EReal :=
  have := Classical.propDecidable
  if ℓ n ≤ 0 ∨ 1 ≤ ℓ n then 0
  else if ℓ n = ℓ (n + 1) then ⊤
  else ((Real.log |ℓ n - ℓ (n + 1)| / Real.log (ℓ n) : ℝ) : EReal)

/-- Definitional unfolding of `Dynamics.denjoySmoothnessRatio`. -/
lemma denjoySmoothnessRatio_def (ℓ : ℤ → ℝ) (n : ℤ) :
    denjoySmoothnessRatio ℓ n =
      (have := Classical.propDecidable
      if ℓ n ≤ 0 ∨ 1 ≤ ℓ n then 0
      else if ℓ n = ℓ (n + 1) then ⊤
      else ((Real.log |ℓ n - ℓ (n + 1)| / Real.log (ℓ n) : ℝ) : EReal)) := rfl

/-- When $\ell_n \le 0$, `denjoySmoothnessRatio ℓ n = 0`. -/
theorem denjoySmoothnessRatio_of_le_zero {ℓ : ℤ → ℝ} {n : ℤ} (h : ℓ n ≤ 0) :
    denjoySmoothnessRatio ℓ n = 0 := by
  classical
  rw [denjoySmoothnessRatio_def, ite_eq_left_of_eq_true _ _ (eq_true (Or.inl h))]

/-- When $1 \le \ell_n$, `denjoySmoothnessRatio ℓ n = 0`. -/
theorem denjoySmoothnessRatio_of_one_le {ℓ : ℤ → ℝ} {n : ℤ} (h : 1 ≤ ℓ n) :
    denjoySmoothnessRatio ℓ n = 0 := by
  classical
  rw [denjoySmoothnessRatio_def, ite_eq_left_of_eq_true _ _ (eq_true (Or.inr h))]

/-- When $0 < \ell_n < 1$ and $\ell_n = \ell_{n+1}$, `denjoySmoothnessRatio ℓ n = ⊤`. -/
theorem denjoySmoothnessRatio_of_eq {ℓ : ℤ → ℝ} {n : ℤ} (h0 : 0 < ℓ n) (h1 : ℓ n < 1)
    (heq : ℓ n = ℓ (n + 1)) : denjoySmoothnessRatio ℓ n = ⊤ := by
  classical
  have hnot : ¬ (ℓ n ≤ 0 ∨ 1 ≤ ℓ n) := by push Not; exact ⟨h0, h1⟩
  rw [denjoySmoothnessRatio_def, ite_eq_right_of_eq_false _ _ (eq_false hnot),
    ite_eq_left_of_eq_true _ _ (eq_true heq)]

/-- When $0 < \ell_n < 1$ and $\ell_n \ne \ell_{n+1}$, `denjoySmoothnessRatio ℓ n` equals the real
logarithmic quotient $\ln|\ell_n - \ell_{n+1}| / \ln \ell_n$ cast into `EReal`. -/
theorem denjoySmoothnessRatio_of_ne {ℓ : ℤ → ℝ} {n : ℤ} (h0 : 0 < ℓ n) (h1 : ℓ n < 1)
    (hne : ℓ n ≠ ℓ (n + 1)) :
    denjoySmoothnessRatio ℓ n = ((Real.log |ℓ n - ℓ (n + 1)| / Real.log (ℓ n) : ℝ) : EReal) := by
  classical
  have hnot : ¬ (ℓ n ≤ 0 ∨ 1 ≤ ℓ n) := by push Not; exact ⟨h0, h1⟩
  rw [denjoySmoothnessRatio_def, ite_eq_right_of_eq_false _ _ (eq_false hnot),
    ite_eq_right_of_eq_false _ _ (eq_false hne)]

/-- A bilateral sequence $\ell : \mathbb{Z} \to \mathbb{R}$ is a Denjoy sequence of class
$\delta \in (0, 1)$ if $\ell_n \ge 0$, $\sum_{n \in \mathbb{Z}} \ell_n = 1$, and
$\liminf_{n \to \pm \infty} \mathrm{denjoySmoothnessRatio}(\ell, n) = 1 + \delta$. -/
def IsDenjoySeq (δ : ℝ) (ℓ : ℤ → ℝ) : Prop :=
  0 < δ ∧ δ < 1 ∧ (∀ n : ℤ, 0 ≤ ℓ n) ∧ Summable ℓ ∧ (∑' n : ℤ, ℓ n = 1) ∧
    Filter.liminf (denjoySmoothnessRatio ℓ) (Filter.atTop ⊔ Filter.atBot) =
      ((1 + δ : ℝ) : EReal)

/-- Definitional unfolding of `Dynamics.IsDenjoySeq`. -/
lemma isDenjoySeq_def (δ : ℝ) (ℓ : ℤ → ℝ) :
    IsDenjoySeq δ ℓ =
      (0 < δ ∧ δ < 1 ∧ (∀ n : ℤ, 0 ≤ ℓ n) ∧ Summable ℓ ∧ (∑' n : ℤ, ℓ n = 1) ∧
        Filter.liminf (denjoySmoothnessRatio ℓ) (Filter.atTop ⊔ Filter.atBot) =
          ((1 + δ : ℝ) : EReal)) := rfl

/-- Equivalence characterization of `Dynamics.IsDenjoySeq`. -/
@[simp, grind =] lemma isDenjoySeq_iff (δ : ℝ) (ℓ : ℤ → ℝ) :
    IsDenjoySeq δ ℓ ↔
      0 < δ ∧ δ < 1 ∧ (∀ n : ℤ, 0 ≤ ℓ n) ∧ Summable ℓ ∧ (∑' n : ℤ, ℓ n = 1) ∧
        Filter.liminf (denjoySmoothnessRatio ℓ) (Filter.atTop ⊔ Filter.atBot) =
          ((1 + δ : ℝ) : EReal) := Iff.rfl

/-- Positivity of the class parameter $\delta$ in `IsDenjoySeq δ ℓ`. -/
theorem IsDenjoySeq.pos {δ : ℝ} {ℓ : ℤ → ℝ} (h : IsDenjoySeq δ ℓ) : 0 < δ := h.1

/-- Upper bound $\delta < 1$ in `IsDenjoySeq δ ℓ`. -/
theorem IsDenjoySeq.lt_one {δ : ℝ} {ℓ : ℤ → ℝ} (h : IsDenjoySeq δ ℓ) : δ < 1 := h.2.1

/-- Nonnegativity of terms in `IsDenjoySeq δ ℓ`. -/
theorem IsDenjoySeq.nonneg {δ : ℝ} {ℓ : ℤ → ℝ} (h : IsDenjoySeq δ ℓ) (n : ℤ) : 0 ≤ ℓ n := h.2.2.1 n

/-- Summability of terms in `IsDenjoySeq δ ℓ`. -/
theorem IsDenjoySeq.summable {δ : ℝ} {ℓ : ℤ → ℝ} (h : IsDenjoySeq δ ℓ) : Summable ℓ := h.2.2.2.1

/-- Total sum normalization $\sum_{n \in \mathbb{Z}} \ell_n = 1$ in `IsDenjoySeq δ ℓ`. -/
theorem IsDenjoySeq.tsum_eq_one {δ : ℝ} {ℓ : ℤ → ℝ} (h : IsDenjoySeq δ ℓ) :
    ∑' n : ℤ, ℓ n = 1 := h.2.2.2.2.1

/-- Smoothness ratio lower limit identity in `IsDenjoySeq δ ℓ`. -/
theorem IsDenjoySeq.liminf_eq {δ : ℝ} {ℓ : ℤ → ℝ} (h : IsDenjoySeq δ ℓ) :
    Filter.liminf (denjoySmoothnessRatio ℓ) (Filter.atTop ⊔ Filter.atBot) =
      ((1 + δ : ℝ) : EReal) := h.2.2.2.2.2

private lemma eventually_natAbs_ge_of_sup_atTop_atBot {P : ℤ → Prop}
    (h : ∀ᶠ n : ℤ in Filter.atTop ⊔ Filter.atBot, P n) :
    ∃ M : ℕ, ∀ n : ℤ, M ≤ n.natAbs → P n := by
  rw [Filter.eventually_sup, Filter.eventually_atTop, Filter.eventually_atBot] at h
  rcases h with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  refine ⟨max a.natAbs b.natAbs + 1, fun n hn ↦ ?_⟩
  rcases le_or_gt 0 n with hn0 | hn0
  · exact ha n (Int.le_natAbs.trans (by omega))
  · exact hb n (by omega)

private lemma abs_sub_le_rpow_of_lt_denjoySmoothnessRatio {ℓ : ℤ → ℝ} {η : ℝ} {n : ℤ}
    (hη : 0 < η) (h : ((1 + η : ℝ) : EReal) < denjoySmoothnessRatio ℓ n) :
    0 < ℓ n ∧ ℓ n < 1 ∧ |ℓ n - ℓ (n + 1)| ≤ ℓ n ^ (1 + η) := by
  have h0 : 0 < ℓ n := by
    by_contra! hle
    rw [denjoySmoothnessRatio_of_le_zero hle] at h
    exact (EReal.coe_lt_coe_iff.mp h).not_ge (by linarith)
  have h1 : ℓ n < 1 := by
    by_contra! hge
    rw [denjoySmoothnessRatio_of_one_le hge] at h
    exact (EReal.coe_lt_coe_iff.mp h).not_ge (by linarith)
  refine ⟨h0, h1, ?_⟩
  by_cases heq : ℓ n = ℓ (n + 1)
  · rw [heq, sub_self, abs_zero]; rw [heq] at h0; exact Real.rpow_nonneg h0.le _
  · rw [denjoySmoothnessRatio_of_ne h0 h1 heq, EReal.coe_lt_coe_iff] at h
    have hlog_neg : Real.log (ℓ n) < 0 := Real.log_neg h0 h1
    have hmul : Real.log |ℓ n - ℓ (n + 1)| < (1 + η) * Real.log (ℓ n) := by
      have := mul_lt_mul_of_neg_right h hlog_neg
      rwa [div_mul_cancel₀ _ hlog_neg.ne] at this
    rw [← Real.log_rpow h0] at hmul
    have habs_pos : 0 < |ℓ n - ℓ (n + 1)| := abs_pos.mpr (sub_ne_zero.mpr heq)
    exact ((Real.log_lt_log_iff habs_pos (Real.rpow_pos_of_pos h0 _)).mp hmul).le

private lemma rpow_one_add_sub_mono {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ^ η ≤ 1 / 2) :
    a - a ^ (1 + η) ≤ b - b ^ (1 + η) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  by_cases ha0 : a = 0
  · subst ha0
    rw [Real.zero_rpow (by linarith), sub_zero, sub_nonneg, Real.rpow_add hlt, Real.rpow_one]
    nlinarith
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  let g : ℝ → ℝ := fun t ↦ t - t ^ (1 + η)
  have hderiv : ∀ t ∈ Icc a b, HasDerivAt g (1 - (1 + η) * t ^ η) t := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
    have h2 := (hasDerivAt_id t).rpow_const (p := 1 + η) (Or.inl ht_pos.ne')
    have hsub := (hasDerivAt_id t).sub h2
    have hrew : (1 : ℝ) - 1 * (1 + η) * id t ^ (1 + η - 1) = 1 - (1 + η) * t ^ η := by
      simp
    exact hrew ▸ hsub
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g _ hlt
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht))
  have hξ_pos : 0 < ξ := lt_trans ha_pos hξ.1
  have hξ_pow : ξ ^ η ≤ b ^ η := Real.rpow_le_rpow hξ_pos.le hξ.2.le hη₀.le
  have hderiv_nonneg : 0 ≤ 1 - (1 + η) * ξ ^ η := by
    have h1 : (1 + η) * ξ ^ η ≤ 2 * (1 / 2) :=
      mul_le_mul (by linarith) (hξ_pow.trans hb) (by positivity) (by norm_num)
    linarith
  have := mul_nonneg (hslope ▸ hderiv_nonneg) (sub_pos.mpr hlt).le
  rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at this
  exact sub_nonneg.mp this

private lemma rpow_neg_inv_step_ge {η : ℝ} (hη₀ : 0 < η) {k : ℕ} (hk : 1 ≤ k) :
    (1 / η) * (2 : ℝ) ^ (-(1 / η) - 1) * (k : ℝ) ^ (-(1 / η) - 1) ≤
      (k : ℝ) ^ (-(1 / η)) - ((k : ℝ) + 1) ^ (-(1 / η)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let h : ℝ → ℝ := fun t ↦ t ^ (-(1 / η))
  have hderiv : ∀ t ∈ Icc (k : ℝ) ((k : ℝ) + 1),
      HasDerivAt h (-(1 / η) * t ^ (-(1 / η) - 1)) t := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le hk_pos ht.1
    have hd := (hasDerivAt_id t).rpow_const (p := -(1 / η)) (Or.inl ht_pos.ne')
    have hrew : (1 : ℝ) * -(1 / η) * id t ^ (-(1 / η) - 1) = -(1 / η) * t ^ (-(1 / η) - 1) := by
      simp
    exact hrew ▸ hd
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope h _ (lt_add_one (k : ℝ))
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht))
  have hk_sub : (k : ℝ) + 1 - (k : ℝ) = 1 := by ring
  rw [hk_sub, div_one] at hslope
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hξ_lt : ξ < 2 * (k : ℝ) := by linarith [hξ.2]
  have hξ_pos : 0 < ξ := lt_trans hk_pos hξ.1
  have hξ_ge : (2 * (k : ℝ)) ^ (-(1 / η) - 1) ≤ ξ ^ (-(1 / η) - 1) :=
    Real.rpow_le_rpow_of_nonpos hξ_pos hξ_lt.le
      (by have : 0 < 1 / η := one_div_pos.mpr hη₀; linarith)
  rw [Real.mul_rpow (by norm_num) hk_pos.le] at hξ_ge
  have hineq : (1 / η) * ((2 : ℝ) ^ (-(1 / η) - 1) * (k : ℝ) ^ (-(1 / η) - 1)) ≤
      (1 / η) * ξ ^ (-(1 / η) - 1) :=
    mul_le_mul_of_nonneg_left hξ_ge (one_div_pos.mpr hη₀).le
  dsimp [h] at hslope
  linarith

private lemma tail_rpow_lt_of_one_step {y : ℕ → ℝ} {η θ : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1)
    (hθ₀ : 0 < θ) (hθη : θ < η) (K : ℕ) (hK : 1 ≤ K) (hy_pos : ∀ k, K ≤ k → 0 < y k)
    (hy_half : ∀ k, K ≤ k → y k ^ η ≤ 1 / 2)
    (hy_step : ∀ k, K ≤ k → y k - y k ^ (1 + η) ≤ y (k + 1)) :
    ∃ s : ℕ, K ≤ s ∧ ∀ k : ℕ, s < k → (k : ℝ) ^ (-(1 / θ)) < y k := by
  let d : ℝ := (1 / η) * (2 : ℝ) ^ (-(1 / η) - 1)
  have hd_pos : 0 < d := by positivity
  let c : ℝ := min (d ^ (1 / η)) (y K * (K : ℝ) ^ (1 / η))
  have hc_pos : 0 < c := lt_min (by positivity) (mul_pos (hy_pos K le_rfl) (by positivity))
  have hc_le_d : c ≤ d ^ (1 / η) := min_le_left _ _
  have hmain : ∀ m : ℕ, c * ((K + m : ℕ) : ℝ) ^ (-(1 / η)) ≤ y (K + m) := by
    intro m
    induction m with
    | zero =>
      rw [add_zero]
      calc c * (K : ℝ) ^ (-(1 / η))
          ≤ (y K * (K : ℝ) ^ (1 / η)) * (K : ℝ) ^ (-(1 / η)) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = y K * ((K : ℝ) ^ (1 / η) * (K : ℝ) ^ (-(1 / η))) := by ring
        _ = y K * (K : ℝ) ^ (1 / η + -(1 / η)) := by
            rw [← Real.rpow_add (Nat.cast_pos.mpr hK)]
        _ = y K := by simp
    | succ m ih =>
      have hk : K ≤ K + m := Nat.le_add_right K m
      have hk1 : 1 ≤ K + m := le_trans hK hk
      have hk_pos : (0 : ℝ) < ((K + m : ℕ) : ℝ) := Nat.cast_pos.mpr hk1
      have hmono := rpow_one_add_sub_mono hη₀ hη₁ (by positivity) ih (hy_half (K + m) hk)
      have hc_pow : c ^ (1 + η) ≤ c * d := by
        rw [Real.rpow_add hc_pos, Real.rpow_one]
        have hcη : c ^ η ≤ (d ^ (1 / η)) ^ η := Real.rpow_le_rpow hc_pos.le hc_le_d hη₀.le
        rw [← Real.rpow_mul hd_pos.le, one_div_mul_cancel hη₀.ne', Real.rpow_one] at hcη
        exact mul_le_mul_of_nonneg_left hcη hc_pos.le
      have hrpow_mul : (c * ((K + m : ℕ) : ℝ) ^ (-(1 / η))) ^ (1 + η) =
          c ^ (1 + η) * ((K + m : ℕ) : ℝ) ^ (-(1 / η) - 1) := by
        rw [Real.mul_rpow hc_pos.le (by positivity), ← Real.rpow_mul hk_pos.le]
        congr 2; have hη0 : η ≠ 0 := hη₀.ne'; field_simp [hη0]; ring
      have hdiff := rpow_neg_inv_step_ge hη₀ hk1
      have hnext : ((K + (m + 1) : ℕ) : ℝ) = ((K + m : ℕ) : ℝ) + 1 := by push_cast; ring
      have hk_m_pos : (0 : ℝ) < ((K + m : ℕ) : ℝ) ^ (-(1 / η) - 1) := by positivity
      have hsub_le : c ^ (1 + η) * ((K + m : ℕ) : ℝ) ^ (-(1 / η) - 1) ≤
          c * (d * ((K + m : ℕ) : ℝ) ^ (-(1 / η) - 1)) := by
        calc c ^ (1 + η) * ((K + m : ℕ) : ℝ) ^ (-(1 / η) - 1)
            ≤ (c * d) * ((K + m : ℕ) : ℝ) ^ (-(1 / η) - 1) :=
              mul_le_mul_of_nonneg_right hc_pow hk_m_pos.le
          _ = c * (d * ((K + m : ℕ) : ℝ) ^ (-(1 / η) - 1)) := by ring
      have hdiff_c : c * (d * ((K + m : ℕ) : ℝ) ^ (-(1 / η) - 1)) ≤
          c * (((K + m : ℕ) : ℝ) ^ (-(1 / η)) - (((K + m : ℕ) : ℝ) + 1) ^ (-(1 / η))) :=
        mul_le_mul_of_nonneg_left (by dsimp [d]; linarith) hc_pos.le
      rw [mul_sub] at hdiff_c
      rw [hnext]
      have hfin : c * (((K + m : ℕ) : ℝ) + 1) ^ (-(1 / η)) ≤
          c * ((K + m : ℕ) : ℝ) ^ (-(1 / η)) -
            (c * ((K + m : ℕ) : ℝ) ^ (-(1 / η))) ^ (1 + η) := by
        rw [hrpow_mul]
        linarith [hdiff_c, hsub_le]
      exact hfin.trans (hmono.trans (hy_step (K + m) hk))
  have hp : 0 < 1 / θ - 1 / η := sub_pos.mpr (one_div_lt_one_div_of_lt hθ₀ hθη)
  have htend : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-(1 / θ - 1 / η))) atTop (𝓝 0) :=
    (_root_.tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop
  obtain ⟨S₀, hS₀⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hc_pos))
  refine ⟨max K S₀, le_max_left K S₀, fun k hk ↦ ?_⟩
  have hkK : K ≤ k := (le_max_left K S₀).trans hk.le
  have hkS : S₀ ≤ k := (le_max_right K S₀).trans hk.le
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.zero_lt_of_lt hk) le_rfl)
  have h1 : (k : ℝ) ^ (-(1 / θ - 1 / η)) < c := hS₀ k hkS
  have h2 : (k : ℝ) ^ (-(1 / θ)) = (k : ℝ) ^ (-(1 / θ - 1 / η)) * (k : ℝ) ^ (-(1 / η)) := by
    rw [← Real.rpow_add hk_pos]; ring_nf
  have h3 : c * (k : ℝ) ^ (-(1 / η)) ≤ y k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkK
    exact hmain m
  calc (k : ℝ) ^ (-(1 / θ))
      = (k : ℝ) ^ (-(1 / θ - 1 / η)) * (k : ℝ) ^ (-(1 / η)) := h2
    _ < c * (k : ℝ) ^ (-(1 / η)) := mul_lt_mul_of_pos_right h1 (by positivity)
    _ ≤ y k := h3

/-- **Kra--Schmeling Lemma 2.3**: for any Denjoy sequence `ℓ` of class `δ ∈ (0, 1)` and any
`θ ∈ (0, δ)`, there exists `s ≥ 1` such that $|n|^{-1/\theta} < \ell_n$ for all `n : ℤ` with
`s < |n|`. -/
theorem exists_rpow_lt_of_isDenjoySeq {δ : ℝ} {ℓ : ℤ → ℝ} (hℓ : IsDenjoySeq δ ℓ)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθδ : θ < δ) :
    ∃ s : ℕ, 1 ≤ s ∧ ∀ n : ℤ, s < n.natAbs → ((n.natAbs : ℝ) ^ (-(1 / θ))) < ℓ n := by
  let η : ℝ := (θ + δ) / 2
  have hη₀ : 0 < η := by dsimp [η]; linarith
  have hθη : θ < η := by dsimp [η]; linarith
  have hηδ : η < δ := by dsimp [η]; linarith
  have hη₁ : η < 1 := hηδ.trans hℓ.lt_one
  have hlim_lt : ((1 + η : ℝ) : EReal) <
      Filter.liminf (denjoySmoothnessRatio ℓ) (Filter.atTop ⊔ Filter.atBot) := by
    rw [hℓ.liminf_eq, EReal.coe_lt_coe_iff]; linarith
  obtain ⟨M₁, hM₁⟩ := eventually_natAbs_ge_of_sup_atTop_atBot
    (Filter.eventually_lt_of_lt_liminf hlim_lt)
  have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (1 / η) := by positivity
  have htend0 : Tendsto ℓ cofinite (𝓝 0) := hℓ.summable.tendsto_cofinite_zero
  obtain ⟨M₂, hM₂⟩ := eventually_natAbs_ge_of_sup_atTop_atBot
    ((sup_le (Filter.atTop_le_cofinite (α := ℤ)) (Filter.atBot_le_cofinite (α := ℤ)))
      (htend0 (Iio_mem_nhds hhalf_pos)))
  let K : ℕ := max (max M₁ M₂) 1
  have hK : 1 ≤ K := le_max_right _ _
  have hprop (n : ℤ) (hn : K ≤ n.natAbs) :
      0 < ℓ n ∧ ℓ n < 1 ∧ |ℓ n - ℓ (n + 1)| ≤ ℓ n ^ (1 + η) ∧ ℓ n ^ η ≤ 1 / 2 := by
    have hn1 : M₁ ≤ n.natAbs := ((le_max_left M₁ M₂).trans (le_max_left _ 1)).trans hn
    have hn2 : M₂ ≤ n.natAbs := ((le_max_right M₁ M₂).trans (le_max_left _ 1)).trans hn
    obtain ⟨h0, h1, hsub⟩ := abs_sub_le_rpow_of_lt_denjoySmoothnessRatio hη₀ (hM₁ n hn1)
    have hpow : ℓ n ^ η ≤ 1 / 2 := by
      calc ℓ n ^ η ≤ ((1 / 2 : ℝ) ^ (1 / η)) ^ η :=
            Real.rpow_le_rpow h0.le (hM₂ n hn2).le hη₀.le
        _ = (1 / 2 : ℝ) ^ (1 / η * η) := by rw [← Real.rpow_mul (by norm_num)]
        _ = 1 / 2 := by simp [hη₀.ne']
    exact ⟨h0, h1, hsub, hpow⟩
  have hstep_pos : ∀ k, K ≤ k →
      ℓ (k : ℤ) - ℓ (k : ℤ) ^ (1 + η) ≤ ℓ ((k + 1 : ℕ) : ℤ) := fun k hk ↦ by
    obtain ⟨_, _, hsub, _⟩ := hprop (k : ℤ) (by simpa using hk)
    have habs : ℓ (k : ℤ) - ℓ ((k : ℤ) + 1) ≤ |ℓ (k : ℤ) - ℓ ((k : ℤ) + 1)| := le_abs_self _
    have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
    rw [hcast]; linarith
  obtain ⟨s₁, hs₁K, hs₁⟩ := tail_rpow_lt_of_one_step hη₀ hη₁ hθ₀ hθη K hK
    (fun k hk ↦ (hprop k (by simpa using hk)).1)
    (fun k hk ↦ (hprop k (by simpa using hk)).2.2.2) hstep_pos
  have hstep_neg : ∀ k, K ≤ k →
      ℓ (-(k : ℤ)) - ℓ (-(k : ℤ)) ^ (1 + η) ≤ ℓ (-((k + 1 : ℕ) : ℤ)) := fun k hk ↦ by
    let m : ℤ := -((k + 1 : ℕ) : ℤ)
    have hm_nat : K ≤ m.natAbs := by
      have : m.natAbs = k + 1 := by simp only [m, Int.natAbs_neg, Int.natAbs_natCast]
      omega
    obtain ⟨hm0, _, hsub, _⟩ := hprop m hm_nat
    have hm1 : m + 1 = -(k : ℤ) := by dsimp [m]; ring
    rw [hm1] at hsub
    rcases le_or_gt (ℓ m) (ℓ (-(k : ℤ))) with hle | hgt
    · have hpow_le : ℓ m ^ (1 + η) ≤ ℓ (-(k : ℤ)) ^ (1 + η) :=
        Real.rpow_le_rpow hm0.le hle (by linarith)
      have hba : ℓ (-(k : ℤ)) - ℓ m ≤ |ℓ m - ℓ (-(k : ℤ))| := by
        rw [abs_sub_comm]; exact le_abs_self _
      linarith
    · have hp : 0 ≤ ℓ (-(k : ℤ)) ^ (1 + η) :=
        Real.rpow_nonneg (hprop (-(k : ℤ)) (by simpa using hk)).1.le _
      linarith
  obtain ⟨s₂, hs₂K, hs₂⟩ := tail_rpow_lt_of_one_step hη₀ hη₁ hθ₀ hθη K hK
    (fun k hk ↦ (hprop (-(k : ℤ)) (by simpa using hk)).1)
    (fun k hk ↦ (hprop (-(k : ℤ)) (by simpa using hk)).2.2.2) hstep_neg
  refine ⟨max s₁ s₂, hK.trans (hs₁K.trans (le_max_left _ _)), fun n hn ↦ ?_⟩
  rcases Int.natAbs_eq n with heq | heq
  · nth_rw 2 [heq]; exact hs₁ n.natAbs (lt_of_le_of_lt (le_max_left _ _) hn)
  · nth_rw 2 [heq]; exact hs₂ n.natAbs (lt_of_le_of_lt (le_max_right _ _) hn)

/-- Uniform symmetric window lower bound from `IsDenjoySeq` when all terms are strictly positive:
for `0 < θ < δ`, eventually `N ^ (-(1 / θ)) ≤ ℓ i` for all `|i| ≤ N`. -/
theorem exists_le_forall_natAbs_le_of_isDenjoySeq {δ : ℝ} {ℓ : ℤ → ℝ} (hℓ : IsDenjoySeq δ ℓ)
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) {θ : ℝ} (hθ₀ : 0 < θ) (hθδ : θ < δ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ i : ℤ, i.natAbs ≤ N →
      ((N : ℝ) ^ (-(1 / θ))) ≤ ℓ i := by
  obtain ⟨s, hs1, hs⟩ := exists_rpow_lt_of_isDenjoySeq hℓ hθ₀ hθδ
  let S : Finset ℤ := Finset.Icc (-(s : ℤ)) (s : ℤ)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let m : ℝ := S.inf' hS_ne ℓ
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hS_ne).mpr fun i _ ↦ hℓ_pos i
  have htend : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / θ))) atTop (𝓝 0) :=
    (_root_.tendsto_rpow_neg_atTop (one_div_pos.mpr hθ₀)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hm_pos))
  refine ⟨max s (max N₁ 1), hs1.trans (le_max_left _ _), fun N hN i hi ↦ ?_⟩
  by_cases his : i.natAbs ≤ s
  · have hiS : i ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    let M : ℕ := max N₁ 1
    have hM_ge : N₁ ≤ M := le_max_left _ _
    have hM_pos : (0 : ℝ) < M :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
    have hM_le_N : M ≤ N := (le_max_right s M).trans hN
    have hN_le : (N : ℝ) ^ (-(1 / θ)) ≤ (M : ℝ) ^ (-(1 / θ)) :=
      Real.rpow_le_rpow_of_nonpos hM_pos (Nat.cast_le.mpr hM_le_N)
        (by have : 0 < 1 / θ := one_div_pos.mpr hθ₀; linarith)
    exact (hN_le.trans (hN₁ M hM_ge).le).trans (Finset.inf'_le ℓ hiS)
  · have his_lt : s < i.natAbs := lt_of_not_ge his
    have hi_pos : (0 : ℝ) < i.natAbs := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le s) his_lt)
    have hpow : (N : ℝ) ^ (-(1 / θ)) ≤ (i.natAbs : ℝ) ^ (-(1 / θ)) :=
      Real.rpow_le_rpow_of_nonpos hi_pos (Nat.cast_le.mpr hi)
        (by have : 0 < 1 / θ := one_div_pos.mpr hθ₀; linarith)
    exact hpow.trans (hs i his_lt).le

/-- Infimum formulation of `exists_le_forall_natAbs_le_of_isDenjoySeq` over
`{i : ℤ // i.natAbs ≤ N}`. -/
theorem exists_le_ciInf_of_isDenjoySeq {δ : ℝ} {ℓ : ℤ → ℝ} (hℓ : IsDenjoySeq δ ℓ)
    (hℓ_pos : ∀ n : ℤ, 0 < ℓ n) {θ : ℝ} (hθ₀ : 0 < θ) (hθδ : θ < δ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ((N : ℝ) ^ (-(1 / θ))) ≤ ⨅ i : {i : ℤ // i.natAbs ≤ N}, ℓ i := by
  obtain ⟨N₀, hN₀, h⟩ := exists_le_forall_natAbs_le_of_isDenjoySeq hℓ hℓ_pos hθ₀ hθδ
  refine ⟨N₀, hN₀, fun N hN ↦ ?_⟩
  have : Nonempty {i : ℤ // i.natAbs ≤ N} := ⟨⟨0, by simp⟩⟩
  exact le_ciInf fun i ↦ h N hN i.1 i.2

end DenjoySequences

section ConcreteDenjoySequences

private lemma tendsto_log_div_log_atTop :
    Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / Real.log x) atTop (𝓝 0) := by
  have ht0 : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) := by
    have hsq : Tendsto (fun t : ℝ ↦ 2 / Real.sqrt t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_id)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      exact div_nonneg (Real.log_nonneg ht) (by linarith)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hlog : Real.log (Real.sqrt t) ≤ Real.sqrt t :=
        (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht)).trans (by linarith)
      have h2 : Real.log t = 2 * Real.log (Real.sqrt t) := by rw [Real.log_sqrt ht.le]; ring
      have hsqt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
      calc Real.log t / t = (2 * Real.log (Real.sqrt t)) / t := by rw [h2]
        _ ≤ (2 * Real.sqrt t) / t := by gcongr
        _ = (2 * Real.sqrt t) / (Real.sqrt t * Real.sqrt t) := by rw [Real.mul_self_sqrt ht.le]
        _ = 2 / Real.sqrt t := by field_simp [hsqt.ne']
  exact ht0.comp Real.tendsto_log_atTop

private lemma tendsto_log_div_natLog_of_bounds {a : ℕ → ℝ} {p C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (ha_low : ∀ᶠ k : ℕ in atTop, C₁ * (k : ℝ) ^ (-p) ≤ a k)
    (ha_high : ∀ᶠ k : ℕ in atTop, a k ≤ C₂ * (k : ℝ) ^ (-p) * Real.log k) :
    Tendsto (fun k : ℕ ↦ Real.log (a k) / Real.log (k : ℝ)) atTop (𝓝 (-p)) := by
  have hlogk : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun k : ℕ ↦ Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)) atTop (𝓝 0) :=
    tendsto_log_div_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun k : ℕ ↦ Real.log C₁ / Real.log (k : ℝ) + -p) atTop (𝓝 (-p)) := by
    simpa using (tendsto_const_nhds.div_atTop hlogk).add tendsto_const_nhds
  have hR : Tendsto (fun k : ℕ ↦
      Real.log C₂ / Real.log (k : ℝ) + -p + Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ))
      atTop (𝓝 (-p)) := by
    simpa using ((tendsto_const_nhds.div_atTop hlogk).add tendsto_const_nhds).add hll
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hR ?_ ?_
  · filter_upwards [ha_low, eventually_ge_atTop 3] with k hlo hk
    have hk_pos : (0 : ℝ) < k := by positivity
    have hlk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hlog := Real.log_le_log (by positivity) hlo
    rw [Real.log_mul hC₁.ne' (by positivity), Real.log_rpow hk_pos] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hlk_pos.le
    rwa [add_div, mul_div_cancel_right₀ _ hlk_pos.ne'] at hdiv
  · filter_upwards [ha_low, ha_high, eventually_ge_atTop 3] with k hlo hhi hk
    have hk_pos : (0 : ℝ) < k := by positivity
    have hlk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have ha_pos : 0 < a k := lt_of_lt_of_le (by positivity) hlo
    have hlog := Real.log_le_log ha_pos hhi
    rw [Real.log_mul (by positivity) hlk_pos.ne', Real.log_mul hC₂.ne' (by positivity),
      Real.log_rpow hk_pos] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hlk_pos.le
    rwa [add_div, add_div, mul_div_cancel_right₀ _ hlk_pos.ne'] at hdiv

/-- Logarithmic quotient limit $\ln a_k / \ln b_k \to p / q$ from power-times-logarithm
sandwich bounds. -/
theorem tendsto_log_div_log_of_bounds {a b : ℕ → ℝ} {p q C₁ C₂ D₁ D₂ : ℝ}
    (hq : 0 < q) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (ha_low : ∀ᶠ k : ℕ in atTop, C₁ * (k : ℝ) ^ (-p) ≤ a k)
    (ha_high : ∀ᶠ k : ℕ in atTop, a k ≤ C₂ * (k : ℝ) ^ (-p) * Real.log k)
    (hb_low : ∀ᶠ k : ℕ in atTop, D₁ * (k : ℝ) ^ (-q) ≤ b k)
    (hb_high : ∀ᶠ k : ℕ in atTop, b k ≤ D₂ * (k : ℝ) ^ (-q) * Real.log k) :
    Tendsto (fun k : ℕ ↦ Real.log (a k) / Real.log (b k)) atTop (𝓝 (p / q)) := by
  have ha_lim := tendsto_log_div_natLog_of_bounds hC₁ hC₂ ha_low ha_high
  have hb_lim := tendsto_log_div_natLog_of_bounds hD₁ hD₂ hb_low hb_high
  have hdiv : Tendsto (fun k : ℕ ↦ (Real.log (a k) / Real.log (k : ℝ)) /
      (Real.log (b k) / Real.log (k : ℝ))) atTop (𝓝 ((-p) / (-q))) :=
    ha_lim.div hb_lim (neg_ne_zero.mpr hq.ne')
  rw [neg_div_neg_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with k hk
  have hlk_ne : Real.log (k : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
  field_simp [hlk_ne]

/-- Two-sided smoothness ratio `liminf` evaluation for symmetric positive summable sequences
that are eventually decreasing on `ℕ`. -/
theorem tendsto_denjoySmoothnessRatio_of_symm {ℓ : ℤ → ℝ} {r : ℝ}
    (hpos : ∀ n : ℤ, 0 < ℓ n) (hsum : Summable ℓ) (heven : ∀ n : ℤ, ℓ (-n) = ℓ n)
    (hdec : ∀ᶠ k : ℕ in atTop, ℓ ((k : ℤ) + 1) < ℓ (k : ℤ))
    (hratio : Tendsto (fun k : ℕ ↦ Real.log |ℓ k - ℓ (k + 1)| / Real.log (ℓ k)) atTop (𝓝 r))
    (hratio_pred : Tendsto (fun k : ℕ ↦ Real.log |ℓ k - ℓ (k + 1)| / Real.log (ℓ (k + 1)))
      atTop (𝓝 r)) :
    Filter.liminf (denjoySmoothnessRatio ℓ) (Filter.atTop ⊔ Filter.atBot) = ((r : ℝ) : EReal) := by
  have hlt1 : ∀ᶠ k : ℕ in atTop, ℓ (k : ℤ) < 1 :=
    ((hsum.tendsto_cofinite_zero.mono_left (Filter.atTop_le_cofinite (α := ℤ))).comp
      tendsto_natCast_atTop_atTop) (Iio_mem_nhds zero_lt_one)
  have htop : Tendsto (denjoySmoothnessRatio ℓ) atTop (𝓝 ((r : ℝ) : EReal)) := by
    have ht_toNat : Tendsto Int.toNat atTop atTop :=
      Filter.tendsto_atTop.mpr fun K ↦ Filter.eventually_atTop.mpr ⟨K, fun n hn ↦ by omega⟩
    have ht : Tendsto (fun n : ℤ ↦ ((Real.log |ℓ n - ℓ (n + 1)| / Real.log (ℓ n) : ℝ) : EReal))
        atTop (𝓝 ((r : ℝ) : EReal)) := by
      refine (EReal.tendsto_coe.mpr (hratio.comp ht_toNat)).congr'
        (Filter.eventually_atTop.mpr ⟨0, fun n hn ↦ ?_⟩)
      dsimp only [Function.comp_apply]
      rw [Int.toNat_of_nonneg hn]
    refine ht.congr' ?_
    obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp hlt1
    obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp hdec
    refine Filter.eventually_atTop.mpr ⟨((max K₁ K₂ : ℕ) : ℤ), fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (Int.natCast_nonneg _) hn)
    have hk1 : K₁ ≤ k := by exact_mod_cast (le_trans (Int.ofNat_le.mpr (le_max_left _ _)) hn)
    have hk2 : K₂ ≤ k := by exact_mod_cast (le_trans (Int.ofNat_le.mpr (le_max_right _ _)) hn)
    exact (denjoySmoothnessRatio_of_ne (hpos k) (hK₁ k hk1) (hK₂ k hk2).ne').symm
  have hbot : Tendsto (denjoySmoothnessRatio ℓ) atBot (𝓝 ((r : ℝ) : EReal)) := by
    have ht_nat : Tendsto (fun k : ℕ ↦ denjoySmoothnessRatio ℓ (-((k + 1 : ℕ) : ℤ)))
        atTop (𝓝 ((r : ℝ) : EReal)) := by
      have ht : Tendsto (fun k : ℕ ↦
          ((Real.log |ℓ k - ℓ (k + 1)| / Real.log (ℓ (k + 1)) : ℝ) : EReal))
          atTop (𝓝 ((r : ℝ) : EReal)) := EReal.tendsto_coe.mpr hratio_pred
      refine ht.congr' ?_
      have hlt1_succ : ∀ᶠ k : ℕ in atTop, ℓ ((k : ℤ) + 1) < 1 := by
        obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hlt1
        exact Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ by simpa using hK (k + 1) (by omega)⟩
      filter_upwards [hlt1_succ, hdec] with k hk1 hkdec
      have hn_eq : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by push_cast; ring
      have hl1 : ℓ (-((k + 1 : ℕ) : ℤ)) = ℓ ((k : ℤ) + 1) := by
        rw [← heven, neg_neg]; push_cast; rfl
      have hl2 : ℓ (-((k + 1 : ℕ) : ℤ) + 1) = ℓ (k : ℤ) := by rw [hn_eq, heven]
      rw [denjoySmoothnessRatio_of_ne (hpos _) (hl1 ▸ hk1) (by rw [hl1, hl2]; exact hkdec.ne),
        hl1, hl2, abs_sub_comm]
    have ht_idx : Tendsto (fun n : ℤ ↦ Int.natAbs (n + 1)) atBot atTop :=
      Filter.tendsto_atTop.mpr fun K ↦ Filter.eventually_atBot.mpr ⟨-(K + 1 : ℤ), fun n hn ↦ by
        omega⟩
    refine (ht_nat.comp ht_idx).congr' (Filter.eventually_atBot.mpr ⟨-1, fun n hn ↦ ?_⟩)
    dsimp only [Function.comp_apply]
    congr 1
    omega
  exact (htop.sup hbot).liminf_eq

/-- Normalizing constant $c_\delta = \bigl(\sum_{n \in \mathbb{Z}} (|n| + 1)^{-1/\delta}\bigr)^{-1}$
for the classical Denjoy sequence of class $\delta \in (0, 1)$. -/
noncomputable def classicalDenjoyNormConst (δ : ℝ) : ℝ :=
  (∑' n : ℤ, ((n.natAbs + 1 : ℝ) ^ (-(1 / δ))))⁻¹

/-- Definitional unfolding of `Dynamics.classicalDenjoyNormConst`. -/
lemma classicalDenjoyNormConst_def (δ : ℝ) :
    classicalDenjoyNormConst δ = (∑' n : ℤ, ((n.natAbs + 1 : ℝ) ^ (-(1 / δ))))⁻¹ := rfl

/-- Classical Denjoy sequence $\ell_n = c_\delta (|n| + 1)^{-1/\delta}$ of class
$\delta \in (0, 1)$. -/
noncomputable def classicalDenjoySeq (δ : ℝ) (n : ℤ) : ℝ :=
  classicalDenjoyNormConst δ * ((n.natAbs + 1 : ℝ) ^ (-(1 / δ)))

/-- Definitional unfolding of `Dynamics.classicalDenjoySeq`. -/
lemma classicalDenjoySeq_def (δ : ℝ) :
    classicalDenjoySeq δ =
      fun n : ℤ ↦ classicalDenjoyNormConst δ * ((n.natAbs + 1 : ℝ) ^ (-(1 / δ))) := rfl

/-- Pointwise evaluation of `Dynamics.classicalDenjoySeq`. -/
@[simp, grind =] lemma classicalDenjoySeq_apply (δ : ℝ) (n : ℤ) :
    classicalDenjoySeq δ n =
      classicalDenjoyNormConst δ * ((n.natAbs + 1 : ℝ) ^ (-(1 / δ))) := rfl

/-- Summability of the unnormalized classical Denjoy terms $(|n| + 1)^{-1/\delta}$ for
`0 < δ < 1`. -/
theorem summable_classicalDenjoyTerm {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    Summable (fun n : ℤ ↦ ((n.natAbs + 1 : ℝ) ^ (-(1 / δ)))) := by
  have h1 : (1 : ℝ) < 1 / δ := (one_lt_div hδ₀).mpr hδ₁
  have hnat : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ (-(1 / δ)))) := by
    have hs : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) ^ (1 / δ))) :=
      Real.summable_one_div_nat_rpow.mpr h1
    rw [← summable_nat_add_iff 1] at hs
    exact hs.congr fun n ↦ by simp [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  exact Summable.of_nat_of_neg (hnat.congr fun n ↦ by simp) (hnat.congr fun n ↦ by simp)

/-- Positivity of the normalizing constant `classicalDenjoyNormConst δ` for `0 < δ < 1`. -/
theorem classicalDenjoyNormConst_pos {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    0 < classicalDenjoyNormConst δ := by
  rw [classicalDenjoyNormConst_def, inv_pos]
  have hsum := summable_classicalDenjoyTerm hδ₀ hδ₁
  have h0 : (0 : ℝ) < ((0 : ℤ).natAbs + 1 : ℝ) ^ (-(1 / δ)) := by norm_num
  exact lt_of_lt_of_le h0 (hsum.le_tsum 0 fun _ _ ↦ by positivity)

/-- Every term of `classicalDenjoySeq δ` is strictly positive for `0 < δ < 1`. -/
theorem classicalDenjoySeq_pos {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (n : ℤ) :
    0 < classicalDenjoySeq δ n :=
  mul_pos (classicalDenjoyNormConst_pos hδ₀ hδ₁) (by positivity)

/-- Summability of `classicalDenjoySeq δ` for `0 < δ < 1`. -/
theorem summable_classicalDenjoySeq {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    Summable (classicalDenjoySeq δ) :=
  (summable_classicalDenjoyTerm hδ₀ hδ₁).mul_left _

/-- Total sum of `classicalDenjoySeq δ` equals `1` for `0 < δ < 1`. -/
theorem tsum_classicalDenjoySeq {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∑' n : ℤ, classicalDenjoySeq δ n = 1 := by
  have hne : ∑' n : ℤ, ((n.natAbs + 1 : ℝ) ^ (-(1 / δ))) ≠ 0 :=
    (inv_pos.mp (classicalDenjoyNormConst_pos hδ₀ hδ₁)).ne'
  simp only [classicalDenjoySeq_apply, tsum_mul_left, classicalDenjoyNormConst_def]
  exact inv_mul_cancel₀ hne

/-- Riemann zeta formula `(classicalDenjoyNormConst δ)⁻¹ = 2 * Re(ζ(1 / δ)) - 1` for
`0 < δ < 1`. -/
theorem classicalDenjoyNormConst_inv_eq_riemannZeta {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    (classicalDenjoyNormConst δ)⁻¹ = 2 * (riemannZeta ((1 / δ : ℝ) : ℂ)).re - 1 := by
  have h1 : (1 : ℝ) < 1 / δ := (one_lt_div hδ₀).mpr hδ₁
  have hzeta := zeta_eq_tsum_one_div_nat_add_one_cpow (s := ((1 / δ : ℝ) : ℂ)) (by simpa using h1)
  have hnat_sum : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ (-(1 / δ)))) :=
    (summable_classicalDenjoyTerm hδ₀ hδ₁).comp_injective Nat.cast_injective |>.congr
      fun n ↦ by simp
  have hre : (riemannZeta ((1 / δ : ℝ) : ℂ)).re = ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(1 / δ))) := by
    have hcast : (∑' n : ℕ, 1 / ((n + 1 : ℂ) ^ ((1 / δ : ℝ) : ℂ))) =
        ((∑' n : ℕ, ((n + 1 : ℝ) ^ (-(1 / δ))) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hn, Real.rpow_neg hn, one_div]
      push_cast; rfl
    rw [hzeta, hcast, Complex.ofReal_re]
  rw [hre, classicalDenjoyNormConst_def, inv_inv]
  have hsplit := tsum_int_eq_zero_add_two_mul_tsum_pnat
    (f := fun n : ℤ ↦ ((n.natAbs + 1 : ℝ) ^ (-(1 / δ))))
    (fun n ↦ by simp) (summable_classicalDenjoyTerm hδ₀ hδ₁)
  have hpnat : (∑' n : ℕ+, (((n : ℤ).natAbs + 1 : ℝ) ^ (-(1 / δ)))) =
      ∑' n : ℕ, ((n + 2 : ℝ) ^ (-(1 / δ))) := by
    simp only [Int.natAbs_natCast]
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ ((n + 1 : ℝ) ^ (-(1 / δ))))]
    refine tsum_congr fun n ↦ by congr 1; push_cast; ring
  have hnat0 : ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(1 / δ))) =
      1 + ∑' n : ℕ, ((n + 2 : ℝ) ^ (-(1 / δ))) := by
    rw [hnat_sum.tsum_eq_zero_add]
    simp only [CharP.cast_eq_zero, zero_add, Real.one_rpow, add_right_inj]
    refine tsum_congr fun n ↦ by congr 1; push_cast; ring
  have h0 : ((0 : ℤ).natAbs + 1 : ℝ) ^ (-(1 / δ)) = 1 := by simp
  rw [hsplit, h0, hpnat, two_smul] at *
  linarith

private lemma ge_three_log_ge_one {k : ℕ} (hk : 3 ≤ k) : 1 ≤ Real.log (k : ℝ) := by
  rw [← Real.log_exp 1]
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  exact Real.log_le_log (Real.exp_pos 1) (hexp.le.trans hk3)

/-- For every `0 < δ < 1`, the classical Denjoy sequence `classicalDenjoySeq δ` satisfies
`IsDenjoySeq δ`. -/
theorem isDenjoySeq_classicalDenjoySeq {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    IsDenjoySeq δ (classicalDenjoySeq δ) := by
  refine ⟨hδ₀, hδ₁, fun n ↦ (classicalDenjoySeq_pos hδ₀ hδ₁ n).le,
    summable_classicalDenjoySeq hδ₀ hδ₁, tsum_classicalDenjoySeq hδ₀ hδ₁, ?_⟩
  let c := classicalDenjoyNormConst δ
  have hc_pos : 0 < c := classicalDenjoyNormConst_pos hδ₀ hδ₁
  let p : ℝ := 1 / δ + 1
  let q : ℝ := 1 / δ
  have hq : 0 < q := by positivity
  have hmvt : ∀ k : ℕ, 1 ≤ k →
      (1 / δ) * ((k : ℝ) + 1) ^ (-p) ≤ (k : ℝ) ^ (-q) - ((k : ℝ) + 1) ^ (-q) ∧
      (k : ℝ) ^ (-q) - ((k : ℝ) + 1) ^ (-q) ≤ (1 / δ) * (k : ℝ) ^ (-p) := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    let h : ℝ → ℝ := fun t ↦ t ^ (-q)
    have hderiv : ∀ t ∈ Icc (k : ℝ) ((k : ℝ) + 1), HasDerivAt h (-q * t ^ (-p)) t := fun t ht ↦ by
      have ht_pos : 0 < t := lt_of_lt_of_le hk_pos ht.1
      have hd := (hasDerivAt_id t).rpow_const (p := -q) (Or.inl ht_pos.ne')
      have hrew : 1 * -q * id t ^ (-q - 1) = -q * t ^ (-p) := by
        simp only [id_eq, one_mul, p, q]; ring_nf
      exact hrew ▸ hd
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope h _ (lt_add_one (k : ℝ))
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht))
    have hk1 : (k : ℝ) + 1 - (k : ℝ) = 1 := by ring
    rw [hk1, div_one] at hslope
    have hξ_pos : 0 < ξ := lt_trans hk_pos hξ.1
    have h1 := Real.rpow_le_rpow_of_nonpos hξ_pos hξ.2.le (by linarith : -p ≤ 0)
    have h2 := Real.rpow_le_rpow_of_nonpos hk_pos hξ.1.le (by linarith : -p ≤ 0)
    dsimp [h] at hslope
    have hq1 : q * ((k : ℝ) + 1) ^ (-p) ≤ q * ξ ^ (-p) := mul_le_mul_of_nonneg_left h1 hq.le
    have hq2 : q * ξ ^ (-p) ≤ q * (k : ℝ) ^ (-p) := mul_le_mul_of_nonneg_left h2 hq.le
    dsimp [q] at hq1 hq2 ⊢; exact ⟨by linarith, by linarith⟩
  have hdec : ∀ k : ℕ,
      classicalDenjoySeq δ ((k : ℤ) + 1) < classicalDenjoySeq δ (k : ℤ) := fun k ↦ by
    rw [classicalDenjoySeq_apply, classicalDenjoySeq_apply]
    refine mul_lt_mul_of_pos_left ?_ hc_pos
    have hcast : ((k : ℤ) + 1).natAbs = k + 1 := by omega
    rw [Int.natAbs_natCast, hcast]
    exact Real.rpow_lt_rpow_of_neg (by positivity) (by push_cast; linarith)
      (by linarith : -(1 / δ) < 0)
  have hsub_eq (k : ℕ) : |classicalDenjoySeq δ k - classicalDenjoySeq δ (k + 1)| =
      c * (((k + 1 : ℕ) : ℝ) ^ (-q) - (((k + 1 : ℕ) : ℝ) + 1) ^ (-q)) := by
    have hcast : ((k : ℤ) + 1).natAbs = k + 1 := by omega
    rw [classicalDenjoySeq_apply, classicalDenjoySeq_apply, Int.natAbs_natCast, hcast, ← mul_sub,
      abs_mul, abs_of_pos hc_pos, abs_of_pos (sub_pos.mpr ?_)]
    · push_cast; rfl
    · exact Real.rpow_lt_rpow_of_neg (by positivity) (by push_cast; linarith)
        (by linarith : -(1 / δ) < 0)
  have ha_low : ∀ᶠ k : ℕ in atTop,
      c * (1 / δ) * 2 ^ (-p) * (k : ℝ) ^ (-p) ≤
        |classicalDenjoySeq δ k - classicalDenjoySeq δ (k + 1)| := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    have h1 := (hmvt (k + 1) (by omega)).1
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk2_pow : (2 * (k : ℝ)) ^ (-p) ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
    rw [hsub_eq, Real.mul_rpow (by norm_num) (by positivity)] at *
    calc c * (1 / δ) * (2 : ℝ) ^ (-p) * (k : ℝ) ^ (-p)
        = c * ((1 / δ) * ((2 : ℝ) ^ (-p) * (k : ℝ) ^ (-p))) := by ring
      _ ≤ c * ((1 / δ) * (((k + 1 : ℕ) : ℝ) + 1) ^ (-p)) := by gcongr
      _ ≤ c * (((k + 1 : ℕ) : ℝ) ^ (-q) - (((k + 1 : ℕ) : ℝ) + 1) ^ (-q)) := by gcongr
  have ha_high : ∀ᶠ k : ℕ in atTop,
      |classicalDenjoySeq δ k - classicalDenjoySeq δ (k + 1)| ≤
        c * (1 / δ) * (k : ℝ) ^ (-p) * Real.log (k : ℝ) := by
    filter_upwards [eventually_ge_atTop 3] with k hk
    have h2 := (hmvt (k + 1) (by omega)).2
    have hpow_le : ((k + 1 : ℕ) : ℝ) ^ (-p) ≤ (k : ℝ) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
    have hlogk := ge_three_log_ge_one hk
    rw [hsub_eq]
    calc c * (((k + 1 : ℕ) : ℝ) ^ (-q) - (((k + 1 : ℕ) : ℝ) + 1) ^ (-q))
        ≤ c * ((1 / δ) * ((k + 1 : ℕ) : ℝ) ^ (-p)) := by gcongr
      _ ≤ c * ((1 / δ) * (k : ℝ) ^ (-p)) := by gcongr
      _ ≤ c * (1 / δ) * (k : ℝ) ^ (-p) * Real.log (k : ℝ) := by
          have := mul_le_mul_of_nonneg_left hlogk (by positivity : 0 ≤ c * (1 / δ) * (k : ℝ) ^ (-p))
          linarith
  have hlog_bound (j : ℕ) (hj : j ≤ 1) :
      (∀ᶠ k : ℕ in atTop, c * 3 ^ (-q) * (k : ℝ) ^ (-q) ≤ classicalDenjoySeq δ (k + j)) ∧
      (∀ᶠ k : ℕ in atTop, classicalDenjoySeq δ (k + j) ≤ c * (k : ℝ) ^ (-q) * Real.log k) := by
    refine ⟨?_, ?_⟩
    · filter_upwards [eventually_ge_atTop 2] with k hk
      have hj1 : (j : ℝ) ≤ 1 := by exact_mod_cast hj
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hkj : (((k : ℤ) + (j : ℤ)).natAbs + 1 : ℝ) ≤ 3 * (k : ℝ) := by
        have : ((k : ℤ) + (j : ℤ)).natAbs = k + j := by omega
        rw [this]; push_cast; linarith
      have hpow : (3 * (k : ℝ)) ^ (-q) ≤ (((k : ℤ) + (j : ℤ)).natAbs + 1 : ℝ) ^ (-q) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hkj (by linarith)
      rw [classicalDenjoySeq_apply, Real.mul_rpow (by norm_num) (by positivity)] at *
      calc c * (3 : ℝ) ^ (-q) * (k : ℝ) ^ (-q)
          = c * ((3 : ℝ) ^ (-q) * (k : ℝ) ^ (-q)) := by ring
        _ ≤ c * (((k : ℤ) + (j : ℤ)).natAbs + 1 : ℝ) ^ (-q) := by gcongr
    · filter_upwards [eventually_ge_atTop 3] with k hk
      have hlogk := ge_three_log_ge_one hk
      have hkj : (k : ℝ) ≤ (((k : ℤ) + (j : ℤ)).natAbs + 1 : ℝ) := by
        have : ((k : ℤ) + (j : ℤ)).natAbs = k + j := by omega
        rw [this]; push_cast; linarith
      have hpow : (((k : ℤ) + (j : ℤ)).natAbs + 1 : ℝ) ^ (-q) ≤ (k : ℝ) ^ (-q) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hkj (by linarith)
      rw [classicalDenjoySeq_apply]
      calc c * (((k : ℤ) + (j : ℤ)).natAbs + 1 : ℝ) ^ (-q)
          ≤ c * (k : ℝ) ^ (-q) := by gcongr
        _ ≤ c * (k : ℝ) ^ (-q) * Real.log (k : ℝ) := by
            have := mul_le_mul_of_nonneg_left hlogk (by positivity : 0 ≤ c * (k : ℝ) ^ (-q))
            linarith
  have hpq : p / q = 1 + δ := by dsimp [p, q]; field_simp
  refine tendsto_denjoySmoothnessRatio_of_symm (classicalDenjoySeq_pos hδ₀ hδ₁)
    (summable_classicalDenjoySeq hδ₀ hδ₁) (fun n ↦ by simp [classicalDenjoySeq_apply])
    (Eventually.of_forall hdec) ?_ ?_
  · rw [← hpq]
    exact tendsto_log_div_log_of_bounds hq (by positivity) (by positivity) (by positivity)
      hc_pos ha_low ha_high (hlog_bound 0 (by omega)).1 (hlog_bound 0 (by omega)).2
  · rw [← hpq]
    exact tendsto_log_div_log_of_bounds hq (by positivity) (by positivity) (by positivity)
      hc_pos ha_low ha_high (hlog_bound 1 (by omega)).1 (hlog_bound 1 (by omega)).2

/-- Negative witness: the identically zero sequence is not a Denjoy sequence of any class
$\delta$. -/
theorem not_isDenjoySeq_zero (δ : ℝ) : ¬ IsDenjoySeq δ (fun _ ↦ 0) := by
  intro h; have h1 := h.tsum_eq_one; simp at h1

/-- Sharpness witness: `classicalDenjoySeq δ` is a Denjoy sequence only of class `δ`. -/
theorem not_isDenjoySeq_classicalDenjoySeq_of_ne {δ δ' : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hne : δ ≠ δ') : ¬ IsDenjoySeq δ' (classicalDenjoySeq δ) := by
  intro h'
  have h1 := (isDenjoySeq_classicalDenjoySeq hδ₀ hδ₁).liminf_eq
  have h2 := h'.liminf_eq
  rw [h1, EReal.coe_eq_coe_iff] at h2
  exact hne (by linarith)

end ConcreteDenjoySequences

end Dynamics
