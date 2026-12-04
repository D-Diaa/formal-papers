module

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Curie–Weiss Potts Variational Functional and Subcritical Uniqueness

This module formalizes the $\kappa$-state Curie–Weiss Potts variational free-energy functional on
finite probability distributions (`ProbabilityTheory.IsProbDist`), its critical coupling
threshold, and its subcritical global minimizer uniqueness and quantitative quadratic stability
around the uniform distribution.

## Main declarations

- `ProbabilityTheory.curieWeissPottsCrit`, `ProbabilityTheory.curieWeissPottsCrit_def`,
  `ProbabilityTheory.curieWeissPottsCrit_pos`, `ProbabilityTheory.two_mul_curieWeissPottsCrit_lt`:
  the Curie–Weiss Potts critical inverse-temperature parameter
  $c_{\mathrm{crit}}(\kappa) = \frac{(\kappa - 1)\log(\kappa - 1)}{\kappa - 2}$ and subcritical
  bound $2 c_{\mathrm{crit}}(\kappa) < \kappa$ for $\kappa \ge 3$.
- `ProbabilityTheory.curieWeissPottsEnergy`, `ProbabilityTheory.curieWeissPottsEnergy_def`,
  `ProbabilityTheory.continuous_curieWeissPottsEnergy`,
  `ProbabilityTheory.curieWeissPottsEnergy_const_inv`:
  the relative-entropy minus quadratic interaction functional
  $f_c(v) = \sum_{b=1}^\kappa v_b \log(\kappa v_b) - c \sum_{b=1}^\kappa v_b^2$, its continuity on
  $\mathbb{R}^\kappa$, and its value $-c/\kappa$ at the uniform distribution.
- `ProbabilityTheory.neg_div_le_curieWeissPottsEnergy`,
  `ProbabilityTheory.curieWeissPotts_min_subcritical`,
  `ProbabilityTheory.curieWeissPottsEnergy_sub_neg_div_ge`:
  subcritical global minimality ($f_c(v) \ge -c/\kappa$), equality characterization
  ($f_c(v) = -c/\kappa \iff v = (\kappa^{-1}, \dots, \kappa^{-1})$), and quantitative quadratic
  stability $f_c(v) - (-c/\kappa) \ge \frac{c_{\mathrm{crit}}(\kappa) - c}{2} \sum_b
  (v_b - \kappa^{-1})^2$ for $\kappa \ge 3$ and $0 \le c < c_{\mathrm{crit}}(\kappa)$.
-/

public section

namespace ProbabilityTheory

open Finset

/-! ### Elementary Logarithm and Derivative Helpers -/

private lemma strictMonoOn_Icc_of_hasDerivAt_pos {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hf' : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hf'pos : ∀ x ∈ Set.Ioo a b, 0 < f' x) : StrictMonoOn f (Set.Icc a b) := by
  intro x hx y hy hxy
  have hsub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1 hy.2
  have hoo : Set.Ioo x y ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo hx.1 hy.2
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hxy (hf.mono hsub)
    (fun z hz ↦ hf' z (hoo hz))
  have hpos : 0 < (f y - f x) / (y - x) := by rw [← hslope]; exact hf'pos c (hoo hc)
  rw [div_pos_iff_of_pos_right (sub_pos.mpr hxy)] at hpos
  linarith

private lemma strictAntiOn_Icc_of_hasDerivAt_neg {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hf' : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hf'neg : ∀ x ∈ Set.Ioo a b, f' x < 0) : StrictAntiOn f (Set.Icc a b) := by
  intro x hx y hy hxy
  have hsub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1 hy.2
  have hoo : Set.Ioo x y ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo hx.1 hy.2
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hxy (hf.mono hsub)
    (fun z hz ↦ hf' z (hoo hz))
  have hneg : (f y - f x) / (y - x) < 0 := by rw [← hslope]; exact hf'neg c (hoo hc)
  rw [div_neg_iff] at hneg
  rcases hneg with ⟨_, hden⟩ | ⟨hnum, _⟩
  · linarith
  · linarith

private lemma two_mul_mul_log_lt_sq_sub_one {x : ℝ} (hx : 1 < x) :
    2 * x * Real.log x < x ^ 2 - 1 := by
  let f : ℝ → ℝ := fun t ↦ t ^ 2 - 1 - 2 * (t * Real.log t)
  have hfc : ContinuousOn f (Set.Icc 1 x) := by
    intro t _
    exact (((continuousAt_id.pow 2).sub continuousAt_const).sub
      (continuousAt_const.mul Real.continuous_mul_log.continuousAt)).continuousWithinAt
  have hfd : ∀ t ∈ Set.Ioo 1 x, HasDerivAt f (2 * (t - 1 - Real.log t)) t := by
    intro t ht
    have ht0 : t ≠ 0 := (zero_lt_one.trans ht.1).ne'
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 - 1) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).sub_const 1
    have h2 : HasDerivAt (fun y : ℝ ↦ 2 * (y * Real.log y)) (2 * (Real.log t + 1)) t :=
      (Real.hasDerivAt_mul_log ht0).const_mul 2
    convert h1.fun_sub h2 using 1
    ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ hx hfc hfd
  have hlog : Real.log c < c - 1 :=
    Real.log_lt_sub_one_of_pos (zero_lt_one.trans hc.1) hc.1.ne'
  have hpos : 0 < (f x - f 1) / (x - 1) := by rw [← hslope]; linarith
  have hf1 : f 1 = 0 := by simp [f]
  rw [hf1, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hx)] at hpos
  dsimp [f] at hpos
  linarith

private lemma two_mul_sub_one_lt_add_one_mul_log {r : ℝ} (hr : 1 < r) :
    2 * (r - 1) < (r + 1) * Real.log r := by
  let g : ℝ → ℝ := fun t ↦ (t + 1) * Real.log t - 2 * (t - 1)
  have hgc : ContinuousOn g (Set.Icc 1 r) := by
    intro t ht
    have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht.1).ne'
    exact (((continuousAt_id.add continuousAt_const).mul
      (Real.continuousAt_log ht0)).sub
      (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))).continuousWithinAt
  have hgd : ∀ t ∈ Set.Ioo 1 r, HasDerivAt g (Real.log t + (t + 1) * t⁻¹ - 2) t := by
    intro t ht
    have ht0 : t ≠ 0 := (zero_lt_one.trans ht.1).ne'
    have h1 : HasDerivAt (fun y : ℝ ↦ (y + 1) * Real.log y)
        (1 * Real.log t + (t + 1) * t⁻¹) t :=
      ((hasDerivAt_id t).add_const 1).mul (Real.hasDerivAt_log ht0)
    have h2 : HasDerivAt (fun y : ℝ ↦ 2 * (y - 1)) 2 t := by
      simpa using ((hasDerivAt_id t).sub_const 1).const_mul 2
    convert h1.sub h2 using 1
    ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hr hgc hgd
  have hcpos : 0 < c := zero_lt_one.trans hc.1
  have hlog : Real.log c⁻¹ < c⁻¹ - 1 :=
    Real.log_lt_sub_one_of_pos (inv_pos.mpr hcpos) (inv_ne_one.mpr hc.1.ne')
  rw [Real.log_inv] at hlog
  have hderiv_pos : 0 < Real.log c + (c + 1) * c⁻¹ - 2 := by
    have hcinv : (c + 1) * c⁻¹ = 1 + c⁻¹ := by field_simp
    linarith
  have hg1 : g 1 = 0 := by simp [g]
  have hpos : 0 < (g r - g 1) / (r - 1) := by rw [← hslope]; exact hderiv_pos
  rw [hg1, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hr)] at hpos
  dsimp [g] at hpos
  linarith

private lemma log_div_pow_lt {r q : ℝ} (hq : 0 < q) {m n : ℕ}
    (hm : m ≠ 0) (hpow : q ^ n < r ^ m) : (n : ℝ) / (m : ℝ) * Real.log q < Real.log r := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hlog : Real.log (q ^ n) < Real.log (r ^ m) := Real.log_lt_log (pow_pos hq n) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  rw [div_mul_eq_mul_div, div_lt_iff₀ hmpos]
  linarith

private lemma log_div_pow_le {r q : ℝ} (hq : 0 < q) {m n : ℕ}
    (hm : m ≠ 0) (hpow : q ^ n ≤ r ^ m) : (n : ℝ) / (m : ℝ) * Real.log q ≤ Real.log r := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hlog : Real.log (q ^ n) ≤ Real.log (r ^ m) := Real.log_le_log (pow_pos hq n) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  rw [div_mul_eq_mul_div, div_le_iff₀ hmpos]
  linarith

private lemma hasDerivAt_mul_log_const {κ : ℕ} (hκ : κ ≠ 0) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun x : ℝ ↦ x * Real.log ((κ : ℝ) * x))
      (Real.log ((κ : ℝ) * s) + 1) s := by
  have hκpos : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hκ)
  have hκs : (κ : ℝ) * s ≠ 0 := (mul_pos hκpos hs).ne'
  have hcomp : HasDerivAt (fun x : ℝ ↦ ((κ : ℝ) * x) * Real.log ((κ : ℝ) * x))
      ((Real.log ((κ : ℝ) * s) + 1) * (κ : ℝ)) s := by
    have hc := (Real.hasDerivAt_mul_log hκs).comp s ((hasDerivAt_id s).const_mul (κ : ℝ))
    convert hc using 1
    · ext x; simp [mul_assoc]
    · ring
  have hscaled := hcomp.const_mul (κ : ℝ)⁻¹
  have hfun : (fun x : ℝ ↦ (κ : ℝ)⁻¹ * (((κ : ℝ) * x) * Real.log ((κ : ℝ) * x))) =
      (fun x : ℝ ↦ x * Real.log ((κ : ℝ) * x)) := by
    ext x
    field_simp [hκpos.ne']
  rw [hfun] at hscaled
  convert hscaled using 1
  field_simp [hκpos.ne']

/-! ### Critical Threshold and Curie–Weiss Potts Functional -/

/-- The Curie–Weiss Potts critical coupling parameter
`((κ : ℝ) - 1) * Real.log ((κ : ℝ) - 1) / ((κ : ℝ) - 2)` for `κ : ℕ` (representing the
order–disorder threshold when `3 ≤ κ`). -/
noncomputable def curieWeissPottsCrit (κ : ℕ) : ℝ :=
  ((κ : ℝ) - 1) * Real.log ((κ : ℝ) - 1) / ((κ : ℝ) - 2)

/-- Definitional equation for `ProbabilityTheory.curieWeissPottsCrit`. -/
theorem curieWeissPottsCrit_def (κ : ℕ) :
    curieWeissPottsCrit κ = ((κ : ℝ) - 1) * Real.log ((κ : ℝ) - 1) / ((κ : ℝ) - 2) := by
  rfl

/-- For `3 ≤ κ`, the critical threshold `curieWeissPottsCrit κ` is strictly positive. -/
theorem curieWeissPottsCrit_pos {κ : ℕ} (hκ : 3 ≤ κ) : 0 < curieWeissPottsCrit κ := by
  have hκ3 : (3 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
  have h1 : 0 < (κ : ℝ) - 1 := by linarith
  have h2 : 0 < (κ : ℝ) - 2 := by linarith
  have hlog : 0 < Real.log ((κ : ℝ) - 1) := Real.log_pos (by linarith)
  rw [curieWeissPottsCrit_def]
  positivity

/-- For `3 ≤ κ`, the subcritical bound `2 * curieWeissPottsCrit κ < κ` holds. -/
theorem two_mul_curieWeissPottsCrit_lt {κ : ℕ} (hκ : 3 ≤ κ) :
    2 * curieWeissPottsCrit κ < (κ : ℝ) := by
  have hκ3 : (3 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
  have hq : 1 < (κ : ℝ) - 1 := by linarith
  have hmul : 2 * ((κ : ℝ) - 1) * Real.log ((κ : ℝ) - 1) < ((κ : ℝ) - 1) ^ 2 - 1 :=
    two_mul_mul_log_lt_sq_sub_one hq
  have hden : 0 < (κ : ℝ) - 2 := by linarith
  rw [curieWeissPottsCrit_def, mul_div_assoc', div_lt_iff₀ hden]
  nlinarith

/-- The `κ`-state Curie–Weiss Potts variational free-energy functional
`∑ b, v b * Real.log (κ * v b) - c * ∑ b, v b ^ 2` at coupling `c : ℝ` and vector
`v : Fin κ → ℝ`. -/
noncomputable def curieWeissPottsEnergy (κ : ℕ) (c : ℝ) (v : Fin κ → ℝ) : ℝ :=
  ∑ b : Fin κ, v b * Real.log ((κ : ℝ) * v b) - c * ∑ b : Fin κ, v b ^ 2

/-- Definitional equation for `ProbabilityTheory.curieWeissPottsEnergy`. -/
theorem curieWeissPottsEnergy_def (κ : ℕ) (c : ℝ) (v : Fin κ → ℝ) :
    curieWeissPottsEnergy κ c v =
      ∑ b : Fin κ, v b * Real.log ((κ : ℝ) * v b) - c * ∑ b : Fin κ, v b ^ 2 := by
  rfl

/-- For every `κ : ℕ` and `c : ℝ`, `curieWeissPottsEnergy κ c` is continuous on `Fin κ → ℝ`. -/
theorem continuous_curieWeissPottsEnergy (κ : ℕ) (c : ℝ) :
    Continuous (curieWeissPottsEnergy κ c) := by
  have hent : Continuous fun v : Fin κ → ℝ ↦ ∑ b : Fin κ, v b * Real.log ((κ : ℝ) * v b) := by
    refine continuous_finsetSum _ fun b _ ↦ ?_
    have hfun : (fun v : Fin κ → ℝ ↦ v b * Real.log ((κ : ℝ) * v b)) =
        (fun v : Fin κ → ℝ ↦ (κ : ℝ)⁻¹ * (((κ : ℝ) * v b) * Real.log ((κ : ℝ) * v b))) := by
      ext v
      by_cases hκ : κ = 0
      · simp [hκ]
      · have hκ0 : (κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hκ
        field_simp [hκ0]
    rw [hfun]
    exact continuous_const.mul
      (Real.continuous_mul_log.comp (continuous_const.mul (continuous_apply b)))
  have hquad : Continuous fun v : Fin κ → ℝ ↦ c * ∑ b : Fin κ, v b ^ 2 :=
    continuous_const.mul (continuous_finsetSum _ fun b _ ↦ (continuous_apply b).pow 2)
  exact hent.sub hquad

/-- For `0 < κ`, `curieWeissPottsEnergy κ c` evaluates to `-(c / κ)` at the uniform vector
`fun _ ↦ (κ : ℝ)⁻¹`. -/
@[simp]
theorem curieWeissPottsEnergy_const_inv {κ : ℕ} (hκ : 0 < κ) (c : ℝ) :
    curieWeissPottsEnergy κ c (fun _ ↦ (κ : ℝ)⁻¹) = -(c / (κ : ℝ)) := by
  have hκ0 : (κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hκ.ne'
  rw [curieWeissPottsEnergy_def]
  simp only [mul_inv_cancel₀ hκ0, Real.log_one, mul_zero, Finset.sum_const_zero, zero_sub,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hκ0]

/-! ### Variational Minimizer Analysis -/

private lemma isProbDist_const_inv {κ : ℕ} (hκ : 0 < κ) :
    IsProbDist (fun _ : Fin κ ↦ (κ : ℝ)⁻¹) := by
  rw [isProbDist_iff]
  refine ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg κ), ?_⟩
  simp [hκ.ne']

private lemma sum_update_sub {κ : ℕ} {a b : Fin κ} (hab : a ≠ b) (v : Fin κ → ℝ) (t : ℝ)
    (f : ℝ → ℝ) :
    (∑ i : Fin κ, f (if i = a then v a + t else if i = b then v b - t else v i)) -
      ∑ i : Fin κ, f (v i) = (f (v a + t) - f (v a)) + (f (v b - t) - f (v b)) := by
  rw [← Finset.sum_sub_distrib]
  have hpt : ∀ i : Fin κ,
      f (if i = a then v a + t else if i = b then v b - t else v i) - f (v i) =
      (if i = a then f (v a + t) - f (v a) else 0) +
        (if i = b then f (v b - t) - f (v b) else 0) := by
    intro i
    split_ifs <;> simp_all
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma isProbDist_update {κ : ℕ} {a b : Fin κ} (hab : a ≠ b)
    {v : Fin κ → ℝ} (hv : IsProbDist v) {t : ℝ}
    (ha : 0 ≤ v a + t) (hb : 0 ≤ v b - t) :
    IsProbDist (fun i ↦ if i = a then v a + t else if i = b then v b - t else v i) := by
  rw [isProbDist_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · split_ifs
    · exact ha
    · exact hb
    · exact hv.nonneg i
  · have hsub := sum_update_sub hab v t id
    simp only [id_eq] at hsub
    linarith [hv.sum_eq_one]

private lemma energy_update_sub {κ : ℕ} {a b : Fin κ} (hab : a ≠ b) (c : ℝ)
    (v : Fin κ → ℝ) (t : ℝ) :
    curieWeissPottsEnergy κ c
        (fun i ↦ if i = a then v a + t else if i = b then v b - t else v i) -
      curieWeissPottsEnergy κ c v =
    ((v a + t) * Real.log ((κ : ℝ) * (v a + t)) - v a * Real.log ((κ : ℝ) * v a)) +
      ((v b - t) * Real.log ((κ : ℝ) * (v b - t)) - v b * Real.log ((κ : ℝ) * v b)) -
      c * (((v a + t) ^ 2 - v a ^ 2) + ((v b - t) ^ 2 - v b ^ 2)) := by
  rw [curieWeissPottsEnergy_def, curieWeissPottsEnergy_def]
  have h1 := sum_update_sub hab v t (fun x ↦ x * Real.log ((κ : ℝ) * x))
  have h2 := sum_update_sub hab v t (fun x ↦ x ^ 2)
  linear_combination h1 - c * h2

private lemma pos_of_isMinOn_simplex {κ : ℕ} (hκ : 0 < κ) {c : ℝ} (hc0 : 0 ≤ c)
    {v : Fin κ → ℝ} (hv : IsProbDist v)
    (hmin : ∀ w, IsProbDist w →
      curieWeissPottsEnergy κ c v ≤ curieWeissPottsEnergy κ c w) :
    ∀ a, 0 < v a := by
  by_contra! hex
  obtain ⟨a, ha_le⟩ := hex
  have ha0 : v a = 0 := le_antisymm ha_le (hv.nonneg a)
  obtain ⟨b, hb_pos⟩ := hv.exists_pos
  have hab : a ≠ b := by rintro rfl; linarith
  let u := v b
  let M : ℝ := Real.log ((κ : ℝ) * (u / 2)) + 1 - 2 * c * u
  let t : ℝ := min (u / 2) (Real.exp M / (2 * (κ : ℝ)))
  have hκpos : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr hκ
  have ht_pos : 0 < t := lt_min (half_pos hb_pos) (div_pos (Real.exp_pos M) (by positivity))
  have ht_half : t ≤ u / 2 := min_le_left _ _
  have ht_exp : t ≤ Real.exp M / (2 * (κ : ℝ)) := min_le_right _ _
  have hut_pos : 0 < u - t := by dsimp [u]; linarith
  let w : Fin κ → ℝ := fun i ↦ if i = a then v a + t else if i = b then v b - t else v i
  have hw_simp : IsProbDist w :=
    isProbDist_update hab hv (by rw [ha0, zero_add]; exact ht_pos.le) hut_pos.le
  have hle : curieWeissPottsEnergy κ c v ≤ curieWeissPottsEnergy κ c w := hmin w hw_simp
  have hdiff := energy_update_sub hab c v t
  rw [ha0] at hdiff
  simp only [zero_add, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at hdiff
  let φ : ℝ → ℝ := fun s ↦ s * Real.log ((κ : ℝ) * s)
  have hφc : ContinuousOn φ (Set.Icc (u - t) u) := by
    refine Continuous.continuousOn ?_
    have hfun : φ = fun s : ℝ ↦ (κ : ℝ)⁻¹ * (((κ : ℝ) * s) * Real.log ((κ : ℝ) * s)) := by
      ext s; dsimp [φ]; field_simp [hκpos.ne']
    rw [hfun]
    exact continuous_const.mul (Real.continuous_mul_log.comp (continuous_const.mul continuous_id))
  have hφd : ∀ s ∈ Set.Ioo (u - t) u, HasDerivAt φ (Real.log ((κ : ℝ) * s) + 1) s :=
    fun s hs ↦ hasDerivAt_mul_log_const hκ.ne' (hut_pos.trans hs.1)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ _ (sub_lt_self u ht_pos) hφc hφd
  have hξ_eq : φ (u - t) - φ u = -t * (Real.log ((κ : ℝ) * ξ) + 1) := by
    rw [eq_div_iff (by linarith : u - (u - t) ≠ 0)] at hslope
    linarith
  have hξ_lower : u / 2 < ξ := by linarith [hξ.1]
  have hlog_ξ : Real.log ((κ : ℝ) * (u / 2)) < Real.log ((κ : ℝ) * ξ) :=
    Real.log_lt_log (by positivity) (mul_lt_mul_of_pos_left hξ_lower hκpos)
  have hterm2 : φ (u - t) - φ u < -t * (Real.log ((κ : ℝ) * (u / 2)) + 1) := by
    rw [hξ_eq]
    nlinarith
  have hκt_lt : (κ : ℝ) * t < Real.exp M := by
    have h1 : (κ : ℝ) * t ≤ Real.exp M / 2 := by
      calc
        (κ : ℝ) * t ≤ (κ : ℝ) * (Real.exp M / (2 * (κ : ℝ))) :=
          mul_le_mul_of_nonneg_left ht_exp hκpos.le
        _ = Real.exp M / 2 := by field_simp [hκpos.ne']
    linarith [Real.exp_pos M]
  have hlog_t : Real.log ((κ : ℝ) * t) < M := by
    rw [← Real.log_exp M]
    exact Real.log_lt_log (mul_pos hκpos ht_pos) hκt_lt
  have hterm1 : t * Real.log ((κ : ℝ) * t) < t * M := mul_lt_mul_of_pos_left hlog_t ht_pos
  have hquad : -c * (t ^ 2 + ((u - t) ^ 2 - u ^ 2)) ≤ t * (2 * c * u) := by
    have hid : -c * (t ^ 2 + ((u - t) ^ 2 - u ^ 2)) = 2 * c * t * (u - t) := by ring
    rw [hid]
    nlinarith
  have hw_eq : (fun i ↦ if i = a then t else if i = b then v b - t else v i) = w := by
    ext i; dsimp [w]; simp [ha0]
  rw [hw_eq] at hdiff
  have hstrict : curieWeissPottsEnergy κ c w - curieWeissPottsEnergy κ c v < 0 := by
    change φ (u - t) - φ u < -t * (Real.log ((κ : ℝ) * (u / 2)) + 1) at hterm2
    dsimp [u, φ, M] at hdiff hterm1 hterm2 hquad ⊢
    linarith
  linarith

private lemma log_sub_two_mul_eq_of_isMinOn {κ : ℕ} (hκ : 0 < κ) (c : ℝ)
    {v : Fin κ → ℝ} (hv : IsProbDist v) (hvpos : ∀ a, 0 < v a)
    (hmin : ∀ w, IsProbDist w →
      curieWeissPottsEnergy κ c v ≤ curieWeissPottsEnergy κ c w) :
    ∀ a b : Fin κ, Real.log (v a) - 2 * c * v a = Real.log (v b) - 2 * c * v b := by
  intro a b
  rcases eq_or_ne a b with rfl | hab
  · rfl
  let ε : ℝ := min (v a) (v b)
  have hε : 0 < ε := lt_min (hvpos a) (hvpos b)
  let g : ℝ → ℝ := fun t ↦ curieWeissPottsEnergy κ c
    (fun i ↦ if i = a then v a + t else if i = b then v b - t else v i) -
    curieWeissPottsEnergy κ c v
  have hgmin : IsLocalMin g 0 := by
    rw [IsLocalMin, IsMinFilter, Filter.eventually_iff_exists_mem]
    refine ⟨Set.Ioo (-ε) ε, Ioo_mem_nhds (neg_lt_zero.mpr hε) hε, fun t ht ↦ ?_⟩
    have ha_nn : 0 ≤ v a + t := by linarith [ht.1, min_le_left (v a) (v b)]
    have hb_nn : 0 ≤ v b - t := by linarith [ht.2, min_le_right (v a) (v b)]
    have hw := isProbDist_update hab hv ha_nn hb_nn
    have hg0 : g 0 = 0 := by
      dsimp [g]
      have h0 : (fun i ↦ if i = a then v a + 0 else if i = b then v b - 0 else v i) = v := by
        ext i; split_ifs <;> simp [*]
      rw [h0, sub_self]
    rw [hg0]
    exact sub_nonneg.mpr (hmin _ hw)
  have hga : HasDerivAt (fun t : ℝ ↦ (v a + t) * Real.log ((κ : ℝ) * (v a + t)) -
      v a * Real.log ((κ : ℝ) * v a)) (Real.log ((κ : ℝ) * v a) + 1) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (v a + t) * Real.log ((κ : ℝ) * (v a + t)))
        (Real.log ((κ : ℝ) * v a) + 1) 0 := by
      have h0 : HasDerivAt (fun x : ℝ ↦ x * Real.log ((κ : ℝ) * x))
          (Real.log ((κ : ℝ) * v a) + 1) (v a + id 0) := by
        simpa using hasDerivAt_mul_log_const hκ.ne' (hvpos a)
      convert h0.comp 0 ((hasDerivAt_id 0).const_add (v a)) using 1
      · ext t; rfl
      · ring
    exact h1.sub_const _
  have hgb : HasDerivAt (fun t : ℝ ↦ (v b - t) * Real.log ((κ : ℝ) * (v b - t)) -
      v b * Real.log ((κ : ℝ) * v b)) (-(Real.log ((κ : ℝ) * v b) + 1)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (v b - t) * Real.log ((κ : ℝ) * (v b - t)))
        (-(Real.log ((κ : ℝ) * v b) + 1)) 0 := by
      have h0 : HasDerivAt (fun x : ℝ ↦ x * Real.log ((κ : ℝ) * x))
          (Real.log ((κ : ℝ) * v b) + 1) (v b - id 0) := by
        simpa using hasDerivAt_mul_log_const hκ.ne' (hvpos b)
      convert h0.comp 0 ((hasDerivAt_id 0).const_sub (v b)) using 1
      · ext t; rfl
      · ring
    exact h1.sub_const _
  have hgq : HasDerivAt (fun t : ℝ ↦
      c * (((v a + t) ^ 2 - v a ^ 2) + ((v b - t) ^ 2 - v b ^ 2)))
      (c * (2 * v a - 2 * v b)) 0 := by
    have hqa : HasDerivAt (fun t : ℝ ↦ (v a + t) ^ 2 - v a ^ 2) (2 * v a) 0 := by
      have h := (hasDerivAt_pow 2 (v a + 0)).comp 0 ((hasDerivAt_id 0).const_add (v a))
      simpa using h.sub_const (v a ^ 2)
    have hqb : HasDerivAt (fun t : ℝ ↦ (v b - t) ^ 2 - v b ^ 2) (-(2 * v b)) 0 := by
      have h := (hasDerivAt_pow 2 (v b - 0)).comp 0 ((hasDerivAt_id 0).const_sub (v b))
      simpa using h.sub_const (v b ^ 2)
    exact (hqa.add hqb).const_mul c
  have hg_eq : g = fun t : ℝ ↦
      ((v a + t) * Real.log ((κ : ℝ) * (v a + t)) - v a * Real.log ((κ : ℝ) * v a)) +
      ((v b - t) * Real.log ((κ : ℝ) * (v b - t)) - v b * Real.log ((κ : ℝ) * v b)) -
      c * (((v a + t) ^ 2 - v a ^ 2) + ((v b - t) ^ 2 - v b ^ 2)) := by
    ext t; exact energy_update_sub hab c v t
  rw [hg_eq] at hgmin
  have hd0 := hgmin.hasDerivAt_eq_zero ((hga.add hgb).sub hgq)
  have hκpos : (0 : ℝ) < (κ : ℝ) := Nat.cast_pos.mpr hκ
  rw [Real.log_mul hκpos.ne' (hvpos a).ne', Real.log_mul hκpos.ne' (hvpos b).ne'] at hd0
  linarith

private lemma not_three_eq_log_sub {c x₁ x₂ x₃ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂)
    (hx₂₃ : x₂ < x₃)
    (h₁₂ : Real.log x₁ - 2 * c * x₁ = Real.log x₂ - 2 * c * x₂)
    (h₂₃ : Real.log x₂ - 2 * c * x₂ = Real.log x₃ - 2 * c * x₃) : False := by
  let ψ : ℝ → ℝ := fun x ↦ Real.log x - 2 * c * x
  have hψc : ∀ a b : ℝ, 0 < a → ContinuousOn ψ (Set.Icc a b) := by
    intro a b ha x hx
    exact ((Real.continuousAt_log (ha.trans_le hx.1).ne').sub
      (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  have hψd : ∀ a b : ℝ, 0 < a → ∀ x ∈ Set.Ioo a b, HasDerivAt ψ (x⁻¹ - 2 * c) x := by
    intro a b ha x hx
    have hx0 : x ≠ 0 := (ha.trans hx.1).ne'
    have h2 : HasDerivAt (fun y : ℝ ↦ 2 * c * y) (2 * c) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * c)
    exact (Real.hasDerivAt_log hx0).fun_sub h2
  obtain ⟨ξ₁, hξ₁, hderiv₁⟩ :=
    exists_hasDerivAt_eq_zero hx₁₂ (hψc x₁ x₂ hx₁) h₁₂ (hψd x₁ x₂ hx₁)
  obtain ⟨ξ₂, hξ₂, hderiv₂⟩ :=
    exists_hasDerivAt_eq_zero hx₂₃ (hψc x₂ x₃ (hx₁.trans hx₁₂)) h₂₃ (hψd x₂ x₃ (hx₁.trans hx₁₂))
  have hinv : ξ₁⁻¹ = ξ₂⁻¹ := by linarith
  have hξ_eq : ξ₁ = ξ₂ := inv_inj.mp hinv
  linarith [hξ₁.2, hξ₂.1]

private lemma card_image_le_two_of_log_sub_eq {κ : ℕ} (c : ℝ) {v : Fin κ → ℝ}
    (hvpos : ∀ a, 0 < v a)
    (heq : ∀ a b : Fin κ, Real.log (v a) - 2 * c * v a = Real.log (v b) - 2 * c * v b) :
    (Finset.univ.image v).card ≤ 2 := by
  by_contra! hgt
  let S := Finset.univ.image v
  have hScard : 2 < S.card := hgt
  have hS1 : S.Nonempty := Finset.card_pos.mp (by omega)
  let x₁ := S.min' hS1
  have hx₁_mem : x₁ ∈ S := Finset.min'_mem S hS1
  have hS2_card : (S.erase x₁).card = S.card - 1 := Finset.card_erase_of_mem hx₁_mem
  have hS2 : (S.erase x₁).Nonempty := Finset.card_pos.mp (by omega)
  let x₂ := (S.erase x₁).min' hS2
  have hx₂_erase : x₂ ∈ S.erase x₁ := Finset.min'_mem (S.erase x₁) hS2
  have hx₂_mem : x₂ ∈ S := Finset.mem_of_mem_erase hx₂_erase
  have hx₁₂ : x₁ < x₂ :=
    lt_of_le_of_ne (Finset.min'_le S x₂ hx₂_mem) (Finset.ne_of_mem_erase hx₂_erase).symm
  have hS3_card : ((S.erase x₁).erase x₂).card = (S.erase x₁).card - 1 :=
    Finset.card_erase_of_mem hx₂_erase
  have hS3 : ((S.erase x₁).erase x₂).Nonempty := Finset.card_pos.mp (by omega)
  let x₃ := ((S.erase x₁).erase x₂).min' hS3
  have hx₃_erase2 : x₃ ∈ (S.erase x₁).erase x₂ := Finset.min'_mem _ hS3
  have hx₃_erase1 : x₃ ∈ S.erase x₁ := Finset.mem_of_mem_erase hx₃_erase2
  have hx₃_mem : x₃ ∈ S := Finset.mem_of_mem_erase hx₃_erase1
  have hx₂₃ : x₂ < x₃ :=
    lt_of_le_of_ne (Finset.min'_le (S.erase x₁) x₃ hx₃_erase1)
      (Finset.ne_of_mem_erase hx₃_erase2).symm
  obtain ⟨a₁, _, ha₁⟩ := Finset.mem_image.mp hx₁_mem
  obtain ⟨a₂, _, ha₂⟩ := Finset.mem_image.mp hx₂_mem
  obtain ⟨a₃, _, ha₃⟩ := Finset.mem_image.mp hx₃_mem
  rw [← ha₁, ← ha₂] at hx₁₂
  rw [← ha₂, ← ha₃] at hx₂₃
  exact not_three_eq_log_sub (hvpos a₁) hx₁₂ hx₂₃ (heq a₁ a₂) (heq a₂ a₃)

private lemma two_value_reduction {κ : ℕ} (c : ℝ) {v : Fin κ → ℝ}
    (hvsum : ∑ a, v a = 1) (hvpos : ∀ a, 0 < v a)
    (heq : ∀ a b : Fin κ, Real.log (v a) - 2 * c * v a = Real.log (v b) - 2 * c * v b)
    (hcard : (Finset.univ.image v).card = 2) :
    ∃ (k : ℕ) (r : ℝ), 1 ≤ k ∧ k ≤ κ - 1 ∧ 1 < r ∧
      2 * c = ((k : ℝ) + ((κ : ℝ) - (k : ℝ)) * r) / (r - 1) * Real.log r ∧
      curieWeissPottsEnergy κ c v - -(c / (κ : ℝ)) =
        ((κ : ℝ) - (k : ℝ)) * ((k : ℝ) + (2 * (κ : ℝ) - (k : ℝ)) * r) /
          (2 * (κ : ℝ) * ((k : ℝ) + ((κ : ℝ) - (k : ℝ)) * r)) * Real.log r -
        Real.log (((k : ℝ) + ((κ : ℝ) - (k : ℝ)) * r) / (κ : ℝ)) := by
  let S := Finset.univ.image v
  have hScard : S.card = 2 := hcard
  have hS1 : S.Nonempty := Finset.card_pos.mp (by omega)
  let x := S.min' hS1
  have hx_mem : x ∈ S := Finset.min'_mem S hS1
  have hS2_card : (S.erase x).card = 1 := by rw [Finset.card_erase_of_mem hx_mem, hScard]
  have hS2 : (S.erase x).Nonempty := Finset.card_pos.mp (by omega)
  let y := (S.erase x).min' hS2
  have hy_erase : y ∈ S.erase x := Finset.min'_mem (S.erase x) hS2
  have hy_mem : y ∈ S := Finset.mem_of_mem_erase hy_erase
  have hxy : x < y :=
    lt_of_le_of_ne (Finset.min'_le S y hy_mem) (Finset.ne_of_mem_erase hy_erase).symm
  have hval : ∀ a : Fin κ, v a = x ∨ v a = y := by
    intro a
    by_cases hax : v a = x
    · exact Or.inl hax
    · right
      have ha_erase : v a ∈ S.erase x :=
        Finset.mem_erase.mpr ⟨hax, Finset.mem_image_of_mem v (Finset.mem_univ a)⟩
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hS2_card
      rw [hz, Finset.mem_singleton] at ha_erase hy_erase
      exact ha_erase.trans hy_erase.symm
  obtain ⟨a₁, _, ha₁⟩ := Finset.mem_image.mp hx_mem
  obtain ⟨a₂, _, ha₂⟩ := Finset.mem_image.mp hy_mem
  have hx_pos : 0 < x := ha₁ ▸ hvpos a₁
  have hy_pos : 0 < y := hx_pos.trans hxy
  let A := Finset.univ.filter (fun a : Fin κ ↦ v a = x)
  let k := A.card
  have hk_pos : 1 ≤ k :=
    Finset.card_pos.mpr ⟨a₁, Finset.mem_filter.mpr ⟨Finset.mem_univ a₁, ha₁⟩⟩
  have ha₂_not : a₂ ∉ A := by simp [A, ha₂, hxy.ne']
  have hk_lt : k < κ := by
    have hss : A ⊂ Finset.univ :=
      Finset.ssubset_univ_iff.mpr fun huniv ↦ ha₂_not (huniv ▸ Finset.mem_univ a₂)
    simpa [k] using Finset.card_lt_card hss
  have hκ_pos : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast (by omega : 0 < κ)
  have hnotA_card : (Finset.univ \ A).card = κ - k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hsplit_sum : ∀ f : ℝ → ℝ,
      ∑ a : Fin κ, f (v a) = (k : ℝ) * f x + ((κ : ℝ) - (k : ℝ)) * f y := by
    intro f
    rw [← Finset.sum_sdiff (Finset.subset_univ A)]
    have h1 : ∑ a ∈ A, f (v a) = (k : ℝ) * f x := by
      have hcongr : ∀ a ∈ A, f (v a) = f x := fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ a ∈ Finset.univ \ A, f (v a) = ((κ : ℝ) - (k : ℝ)) * f y := by
      have hcongr : ∀ a ∈ Finset.univ \ A, f (v a) = f y := by
        intro a ha
        have hnot : v a ≠ x := fun h ↦ (Finset.mem_sdiff.mp ha).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)
        rw [(hval a).resolve_left hnot]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hnotA_card, nsmul_eq_mul,
        Nat.cast_sub hk_lt.le]
    rw [h1, h2]
    ring
  let r : ℝ := y / x
  have hr_gt : 1 < r := (one_lt_div hx_pos).mpr hxy
  have hy_eq : y = r * x := (div_mul_cancel₀ y hx_pos.ne').symm
  let m : ℝ := (k : ℝ)
  let n : ℝ := (κ : ℝ) - (k : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr hk_pos
  have hn_pos : 0 < n := by
    have hk_real : (k : ℝ) < (κ : ℝ) := by exact_mod_cast hk_lt
    dsimp [n]
    linarith
  have hmn_pos : 0 < m + n * r := add_pos hm_pos (mul_pos hn_pos (zero_lt_one.trans hr_gt))
  have hsum1 : x * (m + n * r) = 1 := by
    have hs := hsplit_sum id
    simp only [id_eq] at hs
    rw [hvsum, hy_eq] at hs
    dsimp [m, n]
    linarith
  have hx_eq : x = (m + n * r)⁻¹ := eq_inv_of_mul_eq_one_left hsum1
  have hlog_eq : Real.log y - 2 * c * y = Real.log x - 2 * c * x := by
    rw [← ha₁, ← ha₂]
    exact heq a₂ a₁
  have hc_eq : 2 * c = (m + n * r) / (r - 1) * Real.log r := by
    have hlog_r : Real.log r = Real.log y - Real.log x := Real.log_div hy_pos.ne' hx_pos.ne'
    have h2c : 2 * c * (x * (r - 1)) = Real.log r := by
      have hxy_sub : x * (r - 1) = y - x := by rw [hy_eq]; ring
      rw [hxy_sub, hlog_r]
      linarith
    rw [hx_eq] at h2c
    have hr1 : r - 1 ≠ 0 := (sub_pos.mpr hr_gt).ne'
    field_simp [hmn_pos.ne', hr1] at h2c ⊢
    linarith
  refine ⟨k, r, hk_pos, by omega, hr_gt, hc_eq, ?_⟩
  rw [curieWeissPottsEnergy_def, hsplit_sum (fun z ↦ z * Real.log ((κ : ℝ) * z)),
    hsplit_sum (fun z ↦ z ^ 2)]
  have hlog_κx : Real.log ((κ : ℝ) * x) = -Real.log ((m + n * r) / (κ : ℝ)) := by
    rw [← Real.log_inv ((m + n * r) / (κ : ℝ))]
    congr 1
    rw [hx_eq, inv_div, inv_eq_one_div]
    dsimp [m, n]
    ring
  have hlog_κy : Real.log ((κ : ℝ) * y) = Real.log r - Real.log ((m + n * r) / (κ : ℝ)) := by
    have hky : (κ : ℝ) * y = r * ((κ : ℝ) * x) := by rw [hy_eq]; ring
    rw [hky, Real.log_mul (zero_lt_one.trans hr_gt).ne' (mul_pos hκ_pos hx_pos).ne', hlog_κx]
    ring
  rw [hlog_κx, hlog_κy, hy_eq, hx_eq]
  have hc_val : c = (2 * c) / 2 := by ring
  rw [hc_val, hc_eq]
  have halg : ∀ k' κ' t u v : ℝ, k' + (κ' - k') * t ≠ 0 → t - 1 ≠ 0 → κ' ≠ 0 →
      k' * ((k' + (κ' - k') * t)⁻¹ * -v) +
        (κ' - k') * (t * (k' + (κ' - k') * t)⁻¹ * (u - v)) -
        ((k' + (κ' - k') * t) / (t - 1) * u) / 2 *
          (k' * ((k' + (κ' - k') * t)⁻¹) ^ 2 + (κ' - k') * (t * (k' + (κ' - k') * t)⁻¹) ^ 2) -
        -((((k' + (κ' - k') * t) / (t - 1) * u) / 2) / κ') =
      (κ' - k') * (k' + (2 * κ' - k') * t) / (2 * κ' * (k' + (κ' - k') * t)) * u - v := by
    intro k' κ' t u v hk1 ht1 hκ1
    field_simp
    ring
  dsimp only [m, n]
  exact halg (k : ℝ) (κ : ℝ) r (Real.log r)
    (Real.log (((k : ℝ) + ((κ : ℝ) - (k : ℝ)) * r) / (κ : ℝ)))
    (by dsimp [m, n] at hmn_pos; exact hmn_pos.ne') (sub_pos.mpr hr_gt).ne' hκ_pos.ne'

private lemma crit_le_of_sq_le {q r : ℝ} (hq : 2 ≤ q) (hr : q ^ 2 ≤ r) :
    2 * q * Real.log q / (q - 1) ≤ (q + r) / (r - 1) * Real.log r := by
  have hq_gt : 1 < q := by linarith
  have hq_pos : 0 < q := by linarith
  have hq2_gt : 1 < q ^ 2 := by nlinarith
  have hr_gt : 1 < r := hq2_gt.trans_le hr
  let H : ℝ → ℝ := fun t ↦ (q + t) / (t - 1) * Real.log t
  have hHq2 : H (q ^ 2) = 2 * q * Real.log q / (q - 1) := by
    dsimp [H]
    rw [Real.log_pow]
    have hq1 : q - 1 ≠ 0 := (sub_pos.mpr hq_gt).ne'
    have hq21 : q ^ 2 - 1 ≠ 0 := (sub_pos.mpr hq2_gt).ne'
    field_simp [hq1, hq21]
    ring
  rw [← hHq2]
  change H (q ^ 2) ≤ H r
  rcases eq_or_lt_of_le hr with rfl | hlt
  · exact le_rfl
  let N : ℝ → ℝ := fun t ↦ (q + t) * (t - 1) - (q + 1) * t * Real.log t
  let N' : ℝ → ℝ := fun t ↦ 2 * (t - 1) - (q + 1) * Real.log t
  have hNq2 : 0 < N (q ^ 2) := by
    dsimp [N]
    rw [Real.log_pow]
    have hsq : 2 * q * Real.log q < q ^ 2 - 1 := two_mul_mul_log_lt_sq_sub_one hq_gt
    have hid : (q + q ^ 2) * (q ^ 2 - 1) - (q + 1) * q ^ 2 * ((2 : ℕ) * Real.log q) =
        q * (q + 1) * (q ^ 2 - 1 - 2 * q * Real.log q) := by
      push_cast; ring
    rw [hid]
    positivity
  have hN'q2 : 0 < N' (q ^ 2) := by
    dsimp [N']
    rw [Real.log_pow]
    have hlogq : Real.log q < q - 1 := Real.log_lt_sub_one_of_pos hq_pos hq_gt.ne'
    have hid : 2 * (q ^ 2 - 1) - (q + 1) * ((2 : ℕ) * Real.log q) =
        2 * (q + 1) * (q - 1 - Real.log q) := by
      push_cast; ring
    rw [hid]
    positivity
  have hN'_mono : StrictMonoOn N' (Set.Icc (q ^ 2) r) := by
    refine strictMonoOn_Icc_of_hasDerivAt_pos (f' := fun t ↦ 2 - (q + 1) / t) ?_ ?_ ?_
    · intro t ht
      have ht0 : t ≠ 0 := (zero_lt_one.trans (hq2_gt.trans_le ht.1)).ne'
      exact ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).sub
        (continuousAt_const.mul (Real.continuousAt_log ht0))).continuousWithinAt
    · intro t ht
      have ht0 : t ≠ 0 := (zero_lt_one.trans (hq2_gt.trans ht.1)).ne'
      have h1 : HasDerivAt (fun y : ℝ ↦ 2 * (y - 1)) 2 t := by
        simpa using ((hasDerivAt_id t).sub_const 1).const_mul 2
      have h2 : HasDerivAt (fun y : ℝ ↦ (q + 1) * Real.log y) ((q + 1) * t⁻¹) t :=
        (Real.hasDerivAt_log ht0).const_mul (q + 1)
      convert h1.sub h2 using 1
      ring
    · intro t ht
      have ht_pos : 0 < t := zero_lt_one.trans (hq2_gt.trans ht.1)
      have ht_ge : q ^ 2 < t := ht.1
      have hnum : 0 < 2 * t - (q + 1) := by nlinarith
      have hdiv : 2 - (q + 1) / t = (2 * t - (q + 1)) / t := by field_simp [ht_pos.ne']
      rw [hdiv]
      exact div_pos hnum ht_pos
  have hN_mono : StrictMonoOn N (Set.Icc (q ^ 2) r) := by
    refine strictMonoOn_Icc_of_hasDerivAt_pos (f' := N') ?_ ?_ ?_
    · intro t ht
      have ht0 : t ≠ 0 := (zero_lt_one.trans (hq2_gt.trans_le ht.1)).ne'
      exact (((continuousAt_const.add continuousAt_id).mul
        (continuousAt_id.sub continuousAt_const)).sub
        ((continuousAt_const.mul continuousAt_id).mul
          (Real.continuousAt_log ht0))).continuousWithinAt
    · intro t ht
      have ht0 : t ≠ 0 := (zero_lt_one.trans (hq2_gt.trans ht.1)).ne'
      have h1 : HasDerivAt (fun y : ℝ ↦ (q + y) * (y - 1)) (1 * (t - 1) + (q + t) * 1) t :=
        ((hasDerivAt_id t).const_add q).mul ((hasDerivAt_id t).sub_const 1)
      have h2 : HasDerivAt (fun y : ℝ ↦ (q + 1) * (y * Real.log y))
          ((q + 1) * (Real.log t + 1)) t :=
        (Real.hasDerivAt_mul_log ht0).const_mul (q + 1)
      convert h1.fun_sub h2 using 1
      · ext y; dsimp [N]; ring
      · dsimp [N']; ring
    · intro t ht
      have hmem : t ∈ Set.Icc (q ^ 2) r := ⟨ht.1.le, ht.2.le⟩
      have hmem0 : q ^ 2 ∈ Set.Icc (q ^ 2) r := ⟨le_rfl, hlt.le⟩
      exact hN'q2.trans (hN'_mono hmem0 hmem ht.1)
  have hH_mono : StrictMonoOn H (Set.Icc (q ^ 2) r) := by
    refine strictMonoOn_Icc_of_hasDerivAt_pos (f' := fun t ↦ N t / (t * (t - 1) ^ 2)) ?_ ?_ ?_
    · intro t ht
      have ht1 : t - 1 ≠ 0 := (sub_pos.mpr (hq2_gt.trans_le ht.1)).ne'
      have ht0 : t ≠ 0 := (zero_lt_one.trans (hq2_gt.trans_le ht.1)).ne'
      exact (((continuousAt_const.add continuousAt_id).div
        (continuousAt_id.sub continuousAt_const) ht1).mul
        (Real.continuousAt_log ht0)).continuousWithinAt
    · intro t ht
      have ht_gt : 1 < t := hq2_gt.trans ht.1
      have ht0 : t ≠ 0 := (zero_lt_one.trans ht_gt).ne'
      have ht1 : t - 1 ≠ 0 := (sub_pos.mpr ht_gt).ne'
      have hq_rat : HasDerivAt (fun y : ℝ ↦ (q + y) / (y - 1))
          ((1 * (t - 1) - (q + t) * 1) / (t - 1) ^ 2) t :=
        ((hasDerivAt_id t).const_add q).div ((hasDerivAt_id t).sub_const 1) ht1
      have hprod := hq_rat.mul (Real.hasDerivAt_log ht0)
      convert hprod using 1
      dsimp [N]
      field_simp [ht0, ht1]
      ring
    · intro t ht
      have hmem : t ∈ Set.Icc (q ^ 2) r := ⟨ht.1.le, ht.2.le⟩
      have hmem0 : q ^ 2 ∈ Set.Icc (q ^ 2) r := ⟨le_rfl, hlt.le⟩
      have hNt : 0 < N t := hNq2.trans (hN_mono hmem0 hmem ht.1)
      have ht_gt : 1 < t := hq2_gt.trans ht.1
      have hden : 0 < t * (t - 1) ^ 2 :=
        mul_pos (zero_lt_one.trans ht_gt) (sq_pos_of_pos (sub_pos.mpr ht_gt))
      exact div_pos hNt hden
  exact (hH_mono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt).le

private lemma phi_pred_pos_of_lt_sq {q r : ℝ} (hq : 2 ≤ q) (hr1 : 1 < r) (hr2 : r < q ^ 2) :
    0 < (q + (q + 2) * r) / (2 * (q + 1) * (q + r)) * Real.log r -
      Real.log ((q + r) / (q + 1)) := by
  have hq_gt : 1 < q := by linarith
  have hq_pos : 0 < q := by linarith
  have hq1_pos : 0 < q + 1 := by linarith
  have hq2_gt : 1 < q ^ 2 := by nlinarith
  let Φ : ℝ → ℝ := fun t ↦
    ((q + 2) / (2 * (q + 1)) - q / (2 * (q + t))) * Real.log t -
      Real.log (q + t) + Real.log (q + 1)
  have hΦ_eq : ∀ t : ℝ, 0 < t →
      Φ t = (q + (q + 2) * t) / (2 * (q + 1) * (q + t)) * Real.log t -
        Real.log ((q + t) / (q + 1)) := by
    intro t ht
    have hqt : q + t ≠ 0 := by linarith
    rw [Real.log_div hqt hq1_pos.ne']
    dsimp [Φ]
    have hcoef : (q + 2) / (2 * (q + 1)) - q / (2 * (q + t)) =
        (q + (q + 2) * t) / (2 * (q + 1) * (q + t)) := by
      field_simp [hq1_pos.ne', hqt]
      ring
    rw [hcoef]
    ring
  rw [← hΦ_eq r (zero_lt_one.trans hr1)]
  have hΦ1 : Φ 1 = 0 := by
    rw [hΦ_eq 1 zero_lt_one]
    simp [div_self hq1_pos.ne']
  have hΦq2 : Φ (q ^ 2) = 0 := by
    rw [hΦ_eq (q ^ 2) (sq_pos_of_pos hq_pos), Real.log_pow]
    have hqq2 : q + q ^ 2 ≠ 0 := by positivity
    have hdiv : (q + q ^ 2) / (q + 1) = q := by field_simp [hq1_pos.ne']; ring
    rw [hdiv]
    field_simp [hq1_pos.ne', hqq2]
    ring
  let ψ : ℝ → ℝ := fun t ↦ Real.log t - (t + q - 1 - q / t) / (q + 1)
  have hψc : ∀ a b : ℝ, 0 < a → ContinuousOn ψ (Set.Icc a b) := by
    intro a b ha t ht
    have ht0 : t ≠ 0 := (ha.trans_le ht.1).ne'
    exact ((Real.continuousAt_log ht0).sub
      ((((((continuousAt_id.add continuousAt_const).sub continuousAt_const).sub
        (continuousAt_const.div continuousAt_id ht0)).div_const (q + 1))))).continuousWithinAt
  have hψd : ∀ a b : ℝ, 0 < a → ∀ t ∈ Set.Ioo a b,
      HasDerivAt ψ ((t - 1) * (q - t) / ((q + 1) * t ^ 2)) t := by
    intro a b ha t ht
    have ht0 : t ≠ 0 := (ha.trans ht.1).ne'
    have hnum : HasDerivAt (fun y : ℝ ↦ y + q - 1 - q / y) (1 - (-q / t ^ 2)) t := by
      have hlin : HasDerivAt (fun y : ℝ ↦ y + q - 1) 1 t := by
        simpa using ((hasDerivAt_id t).add_const q).sub_const 1
      have hdiv : HasDerivAt (fun y : ℝ ↦ q / y) (-q / t ^ 2) t := by
        convert (hasDerivAt_inv ht0).const_mul q using 1
        · ext y; ring
        · ring
      exact hlin.sub hdiv
    have hsub := (Real.hasDerivAt_log ht0).sub (hnum.div_const (q + 1))
    convert hsub using 1
    field_simp [hq1_pos.ne', ht0]
    ring
  have hψ1 : ψ 1 = 0 := by simp [ψ]
  have hψ_mono1 : StrictMonoOn ψ (Set.Icc 1 q) := by
    refine strictMonoOn_Icc_of_hasDerivAt_pos (hψc 1 q zero_lt_one)
      (hψd 1 q zero_lt_one) fun t ht ↦ ?_
    have ht_pos : 0 < t := zero_lt_one.trans ht.1
    exact div_pos (mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)) (by positivity)
  have hψ_pos1 : ∀ t : ℝ, 1 < t → t ≤ q → 0 < ψ t := by
    intro t ht1 htq
    rw [← hψ1]
    exact hψ_mono1 ⟨le_rfl, hq_gt.le⟩ ⟨ht1.le, htq⟩ ht1
  have hψ_anti2 : StrictAntiOn ψ (Set.Icc q (q ^ 2)) := by
    refine strictAntiOn_Icc_of_hasDerivAt_neg (hψc q (q ^ 2) hq_pos)
      (hψd q (q ^ 2) hq_pos) fun t ht ↦ ?_
    have ht_pos : 0 < t := hq_pos.trans ht.1
    have hnum : (t - 1) * (q - t) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr (hq_gt.trans ht.1)) (sub_neg.mpr ht.1)
    exact div_neg_of_neg_of_pos hnum (by positivity)
  have hψq : 0 < ψ q := hψ_pos1 q hq_gt le_rfl
  have hψq2 : ψ (q ^ 2) < 0 := by
    dsimp [ψ]
    rw [Real.log_pow]
    have hsq : 2 * q * Real.log q < q ^ 2 - 1 := two_mul_mul_log_lt_sq_sub_one hq_gt
    have hid : (2 : ℕ) * Real.log q - (q ^ 2 + q - 1 - q / q ^ 2) / (q + 1) =
        (2 * q * Real.log q - (q ^ 2 - 1)) / q := by
      push_cast
      field_simp [hq1_pos.ne', hq_pos.ne']
      ring
    rw [hid]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hsq) hq_pos
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ :=
    intermediate_value_Icc' (by nlinarith : q ≤ q ^ 2) (hψc q (q ^ 2) hq_pos)
      ⟨hψq2.le, hψq.le⟩
  have hr₀_gt_q : q < r₀ := by
    rcases eq_or_lt_of_le hr₀_mem.1 with rfl | hlt
    · linarith
    · exact hlt
  have hr₀_lt_q2 : r₀ < q ^ 2 := by
    rcases eq_or_lt_of_le hr₀_mem.2 with heq | hlt
    · rw [heq] at hr₀_eq; linarith
    · exact hlt
  have hr₀_gt1 : 1 < r₀ := hq_gt.trans hr₀_gt_q
  have hΦc : ∀ a b : ℝ, 0 < a → ContinuousOn Φ (Set.Icc a b) := by
    intro a b ha t ht
    have ht0 : t ≠ 0 := (ha.trans_le ht.1).ne'
    have hqt0 : q + t ≠ 0 := by linarith [ha.trans_le ht.1]
    have hden : ContinuousAt (fun y : ℝ ↦ 2 * (q + y)) t :=
      continuousAt_const.mul (continuousAt_const.add continuousAt_id)
    have hlog_qt : ContinuousAt (fun y : ℝ ↦ Real.log (q + y)) t :=
      (Real.continuousAt_log hqt0).comp (continuousAt_const.add continuousAt_id)
    exact ((((continuousAt_const.sub (continuousAt_const.div hden (by positivity))).mul
      (Real.continuousAt_log ht0)).sub hlog_qt).add
      continuousAt_const).continuousWithinAt
  have hΦd : ∀ a b : ℝ, 0 < a → ∀ t ∈ Set.Ioo a b,
      HasDerivAt Φ (q / (2 * (q + t) ^ 2) * ψ t) t := by
    intro a b ha t ht
    have ht0 : t ≠ 0 := (ha.trans ht.1).ne'
    have hqt0 : q + t ≠ 0 := by linarith [ha.trans ht.1]
    have hcoef : HasDerivAt (fun y : ℝ ↦ (q + 2) / (2 * (q + 1)) - q / (2 * (q + y)))
        (q / (2 * (q + t) ^ 2)) t := by
      have hden : HasDerivAt (fun y : ℝ ↦ 2 * (q + y)) 2 t := by
        simpa using ((hasDerivAt_id t).const_add q).const_mul 2
      have hdiv := hden.inv (by positivity : 2 * (q + t) ≠ 0)
      have hqdiv : HasDerivAt (fun y : ℝ ↦ q / (2 * (q + y)))
          (q * (-2 / (2 * (q + t)) ^ 2)) t := by
        simpa [div_eq_mul_inv] using hdiv.const_mul q
      convert hqdiv.const_sub ((q + 2) / (2 * (q + 1))) using 1
      field_simp [hqt0]
    have hterm1 := hcoef.mul (Real.hasDerivAt_log ht0)
    have hterm2 : HasDerivAt (fun y : ℝ ↦ Real.log (q + y)) (1 / (q + t)) t := by
      have hcomp := (Real.hasDerivAt_log hqt0).comp t ((hasDerivAt_id t).const_add q)
      convert hcomp using 1
      · ext y; rfl
      · ring
    convert (hterm1.sub hterm2).add_const (Real.log (q + 1)) using 1
    dsimp [ψ]
    field_simp [hq1_pos.ne', hqt0, ht0]
    ring
  have hΦ_mono : StrictMonoOn Φ (Set.Icc 1 r₀) := by
    refine strictMonoOn_Icc_of_hasDerivAt_pos (hΦc 1 r₀ zero_lt_one)
      (hΦd 1 r₀ zero_lt_one) fun t ht ↦ ?_
    have ht_pos : 0 < t := zero_lt_one.trans ht.1
    have hψt : 0 < ψ t := by
      rcases le_or_gt t q with htq | hqt
      · exact hψ_pos1 t ht.1 htq
      · rw [← hr₀_eq]
        exact hψ_anti2 ⟨hqt.le, (ht.2.trans hr₀_lt_q2).le⟩ hr₀_mem ht.2
    exact mul_pos (by positivity) hψt
  have hΦ_anti : StrictAntiOn Φ (Set.Icc r₀ (q ^ 2)) := by
    refine strictAntiOn_Icc_of_hasDerivAt_neg (hΦc r₀ (q ^ 2) (zero_lt_one.trans hr₀_gt1))
      (hΦd r₀ (q ^ 2) (zero_lt_one.trans hr₀_gt1)) fun t ht ↦ ?_
    have ht_pos : 0 < t := zero_lt_one.trans (hr₀_gt1.trans ht.1)
    have hψt : ψ t < 0 := by
      rw [← hr₀_eq]
      exact hψ_anti2 hr₀_mem ⟨(hr₀_gt_q.trans ht.1).le, ht.2.le⟩ ht.1
    exact mul_neg_of_pos_of_neg (by positivity) hψt
  rcases le_or_gt r r₀ with hrr₀ | hr₀r
  · rw [← hΦ1]
    exact hΦ_mono ⟨le_rfl, hr₀_gt1.le⟩ ⟨hr1.le, hrr₀⟩ hr1
  · rw [← hΦq2]
    exact hΦ_anti ⟨hr₀r.le, hr2.le⟩ ⟨hr₀_lt_q2.le, le_rfl⟩ hr2

private lemma lt_of_rat_le_mul_log_lt {A c T q r : ℝ} (hA : 0 < A) (hc : 0 < c)
    (hlogq : 0 < Real.log q) (hrat : A ≤ (q - 1 + 2 * r) / (r - 1))
    (hlog : c * Real.log q < Real.log r) (hT : T ≤ A * (c * Real.log q)) :
    T < (q - 1 + 2 * r) / (r - 1) * Real.log r :=
  hT.trans_lt (mul_lt_mul' hrat hlog (mul_pos hc hlogq).le (hA.trans_le hrat))

private lemma lt_of_rat_lt_mul_log_le {A c T q r : ℝ} (hA : 0 ≤ A)
    (hlogr : 0 < Real.log r) (hrat : A < (q - 1 + 2 * r) / (r - 1))
    (hlog : c * Real.log q ≤ Real.log r) (hT : T ≤ A * (c * Real.log q)) :
    T < (q - 1 + 2 * r) / (r - 1) * Real.log r :=
  hT.trans_lt ((mul_le_mul_of_nonneg_left hlog hA).trans_lt (mul_lt_mul_of_pos_right hrat hlogr))

private lemma crit_lt_sub_two_aux {κ : ℕ} (hκ5 : 5 ≤ κ) {q r : ℝ} (hq_eq : q = (κ : ℝ) - 1)
    (hr : 1 < r) :
    2 * q * Real.log q / (q - 1) < (q - 1 + 2 * r) / (r - 1) * Real.log r := by
  have hq : 4 ≤ q := by
    have : (5 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ5
    linarith
  have hq_pos : 0 < q := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  have hr1_pos : 0 < r - 1 := sub_pos.mpr hr
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hlogq_pos : 0 < Real.log q := Real.log_pos (by linarith)
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr
  let F : ℝ := (q - 1 + 2 * r) / (r - 1) * Real.log r
  change 2 * q * Real.log q / (q - 1) < F
  rcases le_total r (Real.sqrt q) with hr_sq | hsq_r
  · set s : ℝ := Real.sqrt q
    have hs_ge : 2 ≤ s := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hs_gt : 1 < s := by linarith
    have hs2 : s ^ 2 = q := Real.sq_sqrt hq_pos.le
    have hlogr_lb : 2 / (r + 1) < Real.log r / (r - 1) := by
      have h := two_mul_sub_one_lt_add_one_mul_log hr
      rw [lt_div_iff₀ hr1_pos, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      linarith
    have hnum_pos : 0 < q - 1 + 2 * r := by linarith
    have hF1 : 2 * (q - 1 + 2 * r) / (r + 1) < F := by
      dsimp [F]
      have h1 : (q - 1 + 2 * r) * (2 / (r + 1)) < (q - 1 + 2 * r) * (Real.log r / (r - 1)) :=
        mul_lt_mul_of_pos_left hlogr_lb hnum_pos
      convert h1 using 1 <;> ring
    have hmono_r : 2 * (q - 1 + 2 * s) / (s + 1) ≤ 2 * (q - 1 + 2 * r) / (r + 1) := by
      have hdiff : 2 * (q - 1 + 2 * r) / (r + 1) - 2 * (q - 1 + 2 * s) / (s + 1) =
          2 * (q - 3) * (s - r) / ((r + 1) * (s + 1)) := by
        field_simp [show r + 1 ≠ 0 by positivity, show s + 1 ≠ 0 by positivity]
        ring
      have hnn : 0 ≤ 2 * (q - 3) * (s - r) / ((r + 1) * (s + 1)) :=
        div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hr_sq)) (by positivity)
      linarith
    have hF2 : 2 * s < 2 * (q - 1 + 2 * s) / (s + 1) := by
      have hdiff : 2 * (q - 1 + 2 * s) / (s + 1) - 2 * s = 2 * (s - 1) / (s + 1) := by
        rw [← hs2]
        field_simp [show s + 1 ≠ 0 by positivity]
        ring
      have hpos : 0 < 2 * (s - 1) / (s + 1) := div_pos (by linarith) (by positivity)
      linarith
    have hT_ub : 2 * q * Real.log q / (q - 1) < 2 * s := by
      have hlogs : 2 * s * Real.log s < s ^ 2 - 1 := two_mul_mul_log_lt_sq_sub_one hs_gt
      have hlogq_eq : Real.log q = 2 * Real.log s := by
        rw [← hs2, Real.log_pow]
        norm_num
      rw [hlogq_eq, ← hs2]
      have hs21 : 0 < s ^ 2 - 1 := by nlinarith
      rw [div_lt_iff₀ hs21]
      nlinarith
    linarith
  rcases le_total r ((q + 5) / 4) with hr_q5 | hq5_r
  · have hs_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
    have hlogr_lb : (1 : ℕ) / (2 : ℕ) * Real.log q ≤ Real.log r := by
      refine log_div_pow_le hq_pos (by norm_num) ?_
      rw [pow_one]
      calc
        q = Real.sqrt q * Real.sqrt q := (Real.mul_self_sqrt hq_pos.le).symm
        _ ≤ r * r := mul_self_le_mul_self hs_pos.le hsq_r
        _ = r ^ 2 := (sq r).symm
    have hrat_lb : 6 ≤ (q - 1 + 2 * r) / (r - 1) := by
      have hdiff : (q - 1 + 2 * r) / (r - 1) - 6 = (q + 5 - 4 * r) / (r - 1) := by
        field_simp [hr1_pos.ne']
        ring
      have hnn : 0 ≤ (q + 5 - 4 * r) / (r - 1) := div_nonneg (by linarith) hr1_pos.le
      linarith
    have hF_lb : 3 * Real.log q ≤ F := by
      dsimp [F]
      have hmul := mul_le_mul hrat_lb hlogr_lb (by positivity) (by positivity)
      norm_num at hmul
      linarith
    have hT_lt : 2 * q * Real.log q / (q - 1) < 3 * Real.log q := by
      have hdiff : 3 * Real.log q - 2 * q * Real.log q / (q - 1) =
          (q - 3) / (q - 1) * Real.log q := by
        field_simp [hq1_pos.ne']
        ring
      have hpos : 0 < (q - 3) / (q - 1) * Real.log q :=
        mul_pos (div_pos (by linarith) hq1_pos) hlogq_pos
      linarith
    linarith
  rcases le_total r ((q + 1) / 2) with hr_q1 | hq1_r
  · have hpow : q ^ 1 < r ^ 2 := by
      have hid : r ^ 2 - q = (r - (q + 5) / 4) * (r + (q + 5) / 4) +
          ((q - 3) ^ 2 + 16) / 16 := by ring
      have h1 : 0 ≤ (r - (q + 5) / 4) * (r + (q + 5) / 4) :=
        mul_nonneg (sub_nonneg.mpr hq5_r) (by linarith)
      have h2 : 0 < ((q - 3) ^ 2 + 16) / 16 := by positivity
      linarith [pow_one q]
    have hlogr_lb : ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) * Real.log q < Real.log r :=
      log_div_pow_lt hq_pos (by norm_num) hpow
    norm_num at hlogr_lb
    have hrat_lb : 4 * q / (q - 1) ≤ (q - 1 + 2 * r) / (r - 1) := by
      have hdiff : (q - 1 + 2 * r) / (r - 1) - 4 * q / (q - 1) =
          (q + 1) * (q + 1 - 2 * r) / ((r - 1) * (q - 1)) := by
        field_simp [hr1_pos.ne', hq1_pos.ne']
        ring
      have hnn : 0 ≤ (q + 1) * (q + 1 - 2 * r) / ((r - 1) * (q - 1)) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_pos hr1_pos hq1_pos).le
      linarith
    refine lt_of_rat_le_mul_log_lt (by positivity) (by norm_num) hlogq_pos hrat_lb hlogr_lb ?_
    rw [show (4 * q / (q - 1)) * (1 / 2 * Real.log q) = 2 * q * Real.log q / (q - 1) by ring]
  rcases le_total r ((3 * q + 1) / 4) with hr_3q1 | h3q1_r
  · have hrat_lb : 2 * (5 * q - 1) / (3 * (q - 1)) ≤ (q - 1 + 2 * r) / (r - 1) := by
      have hdiff : (q - 1 + 2 * r) / (r - 1) - 2 * (5 * q - 1) / (3 * (q - 1)) =
          (q + 1) * (3 * q + 1 - 4 * r) / (3 * (r - 1) * (q - 1)) := by
        field_simp [hr1_pos.ne', hq1_pos.ne']
        ring
      have hnn : 0 ≤ (q + 1) * (3 * q + 1 - 4 * r) / (3 * (r - 1) * (q - 1)) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
      linarith
    have hA_pos : 0 < 2 * (5 * q - 1) / (3 * (q - 1)) := div_pos (by linarith) (by positivity)
    rcases eq_or_lt_of_le hκ5 with rfl | hκ6
    · have hq4 : q = 4 := by rw [hq_eq]; norm_num
      have hr52 : (5 : ℝ) / 2 ≤ r := by linarith
      have hpow : q ^ 7 < r ^ 11 := by
        have h1 : ((5 : ℝ) / 2) ^ 11 ≤ r ^ 11 := pow_le_pow_left₀ (by norm_num) hr52 11
        have h47 : (4 : ℝ) ^ 7 < ((5 : ℝ) / 2) ^ 11 := by norm_num
        rw [hq4]
        exact h47.trans_le h1
      have hlogr_lb : ((7 : ℕ) : ℝ) / ((11 : ℕ) : ℝ) * Real.log q < Real.log r :=
        log_div_pow_lt hq_pos (by norm_num) hpow
      norm_num at hlogr_lb
      refine lt_of_rat_le_mul_log_lt hA_pos (by norm_num : (0 : ℝ) < 7 / 11)
        hlogq_pos hrat_lb hlogr_lb ?_
      rw [hq4]
      have hlog4 : 0 < Real.log 4 := by rw [← hq4]; exact hlogq_pos
      have hcoef : (8 : ℝ) / 3 ≤ 266 / 99 := by norm_num
      calc
        2 * 4 * Real.log 4 / (4 - 1) = (8 / 3) * Real.log 4 := by ring
        _ ≤ (266 / 99) * Real.log 4 := mul_le_mul_of_nonneg_right hcoef hlog4.le
        _ = 2 * (5 * 4 - 1) / (3 * (4 - 1)) * (7 / 11 * Real.log 4) := by ring
    · have hq5 : 5 ≤ q := by
        have : (6 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ6
        linarith
      have hpow : q ^ 2 < r ^ 3 := by
        have h1 : ((q + 1) / 2) ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (by positivity) hq1_r 3
        have h2 : q ^ 2 < ((q + 1) / 2) ^ 3 := by
          have hid : ((q + 1) / 2) ^ 3 - q ^ 2 = (q ^ 2 * (q - 5) + 3 * q + 1) / 8 := by ring
          have hpos : 0 < (q ^ 2 * (q - 5) + 3 * q + 1) / 8 := by positivity
          linarith
        linarith
      have hlogr_lb : ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) * Real.log q < Real.log r :=
        log_div_pow_lt hq_pos (by norm_num) hpow
      norm_num at hlogr_lb
      refine lt_of_rat_le_mul_log_lt hA_pos (by norm_num : (0 : ℝ) < 2 / 3)
        hlogq_pos hrat_lb hlogr_lb ?_
      have hdiff : (2 * (5 * q - 1) / (3 * (q - 1))) * (2 / 3 * Real.log q) -
          2 * q * Real.log q / (q - 1) = 2 * (q - 2) / (9 * (q - 1)) * Real.log q := by
        field_simp [hq1_pos.ne']
        ring
      have hpos : 0 < 2 * (q - 2) / (9 * (q - 1)) * Real.log q :=
        mul_pos (div_pos (by linarith) (by positivity)) hlogq_pos
      linarith
  rcases le_total r q with hr_q | hq_r
  · have hrat_lb : (3 * q - 1) / (q - 1) ≤ (q - 1 + 2 * r) / (r - 1) := by
      have hdiff : (q - 1 + 2 * r) / (r - 1) - (3 * q - 1) / (q - 1) =
          (q + 1) * (q - r) / ((r - 1) * (q - 1)) := by
        field_simp [hr1_pos.ne', hq1_pos.ne']
        ring
      have hnn : 0 ≤ (q + 1) * (q - r) / ((r - 1) * (q - 1)) :=
        div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hr_q)) (mul_pos hr1_pos hq1_pos).le
      linarith
    have hpow : q ^ 3 < r ^ 4 := by
      have hlt : 3 * q / 4 < r := by linarith
      have h1 : (3 * q / 4) ^ 4 < r ^ 4 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
      have h2 : q ^ 3 < (3 * q / 4) ^ 4 := by
        have hid : (3 * q / 4) ^ 4 - q ^ 3 = q ^ 3 * (81 * q - 256) / 256 := by ring
        have hpos : 0 < q ^ 3 * (81 * q - 256) / 256 :=
          div_pos (mul_pos (pow_pos hq_pos 3) (by linarith)) (by norm_num)
        linarith
      linarith
    have hlogr_lb : ((3 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) * Real.log q < Real.log r :=
      log_div_pow_lt hq_pos (by norm_num) hpow
    norm_num at hlogr_lb
    have hA_pos : 0 < (3 * q - 1) / (q - 1) := div_pos (by linarith) hq1_pos
    refine lt_of_rat_le_mul_log_lt hA_pos (by norm_num : (0 : ℝ) < 3 / 4)
      hlogq_pos hrat_lb hlogr_lb ?_
    have hdiff : ((3 * q - 1) / (q - 1)) * (3 / 4 * Real.log q) -
        2 * q * Real.log q / (q - 1) = (q - 3) / (4 * (q - 1)) * Real.log q := by
      field_simp [hq1_pos.ne']
      ring
    have hpos : 0 < (q - 3) / (4 * (q - 1)) * Real.log q :=
      mul_pos (div_pos (by linarith) (by positivity)) hlogq_pos
    linarith
  rcases le_total r (q ^ 2 / 2) with hr_q2h | hq2h_r
  · have hlogr_lb : 1 * Real.log q ≤ Real.log r := by
      rw [one_mul]; exact Real.log_le_log hq_pos hq_r
    have hrat_lt : 2 * q / (q - 1) < (q - 1 + 2 * r) / (r - 1) := by
      have hdiff : (q - 1 + 2 * r) / (r - 1) - 2 * q / (q - 1) =
          (q ^ 2 + 1 - 2 * r) / ((r - 1) * (q - 1)) := by
        field_simp [hr1_pos.ne', hq1_pos.ne']
        ring
      have hpos : 0 < (q ^ 2 + 1 - 2 * r) / ((r - 1) * (q - 1)) :=
        div_pos (by linarith) (mul_pos hr1_pos hq1_pos)
      linarith
    refine lt_of_rat_lt_mul_log_le (by positivity) hlogr_pos hrat_lt hlogr_lb ?_
    rw [show (2 * q / (q - 1)) * (1 * Real.log q) = 2 * q * Real.log q / (q - 1) by ring]
  rcases le_total r (q ^ 2) with hr_q2 | hq2_r
  · have hpow : q ^ 3 ≤ r ^ 2 := by
      have h1 : (q ^ 2 / 2) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by positivity) hq2h_r 2
      have h2 : q ^ 3 ≤ (q ^ 2 / 2) ^ 2 := by
        have hid : (q ^ 2 / 2) ^ 2 - q ^ 3 = q ^ 3 * (q - 4) / 4 := by ring
        have hnn : 0 ≤ q ^ 3 * (q - 4) / 4 := by positivity
        linarith
      linarith
    have hlogr_lb : ((3 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) * Real.log q ≤ Real.log r :=
      log_div_pow_le hq_pos (by norm_num) hpow
    norm_num at hlogr_lb
    have hrat_lt : 4 * q / (3 * (q - 1)) < (q - 1 + 2 * r) / (r - 1) := by
      have hdiff : (q - 1 + 2 * r) / (r - 1) - 4 * q / (3 * (q - 1)) =
          (3 * (q - 1) ^ 2 + 2 * (q - 3) * r + 4 * q) / (3 * (r - 1) * (q - 1)) := by
        field_simp [hr1_pos.ne', hq1_pos.ne']
        ring
      have hnum : 0 < 3 * (q - 1) ^ 2 + 2 * (q - 3) * r + 4 * q := by nlinarith
      have hpos : 0 < (3 * (q - 1) ^ 2 + 2 * (q - 3) * r + 4 * q) / (3 * (r - 1) * (q - 1)) :=
        div_pos hnum (by positivity)
      linarith
    refine lt_of_rat_lt_mul_log_le (by positivity) hlogr_pos hrat_lt hlogr_lb ?_
    rw [show (4 * q / (3 * (q - 1))) * (3 / 2 * Real.log q) = 2 * q * Real.log q / (q - 1) by
      field_simp [hq1_pos.ne']; ring]
  · have hcrit : 2 * q * Real.log q / (q - 1) ≤ (q + r) / (r - 1) * Real.log r :=
      crit_le_of_sq_le (by linarith) hq2_r
    have hdiff : F - (q + r) / (r - 1) * Real.log r = Real.log r := by
      dsimp [F]
      field_simp [hr1_pos.ne']
      ring
    linarith

private lemma crit_lt_two_value_of_le_sub_two {κ k : ℕ} (hκ : 3 ≤ κ)
    (hk2 : k ≤ κ - 2) {r : ℝ} (hr : 1 < r) :
    2 * curieWeissPottsCrit κ <
      ((k : ℝ) + ((κ : ℝ) - (k : ℝ)) * r) / (r - 1) * Real.log r := by
  have hκpos : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast (by omega : 0 < κ)
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hlogr : 0 < Real.log r := Real.log_pos hr
  by_cases hk_half : 2 * k ≤ κ
  · have hk_real : (k : ℝ) ≤ (κ : ℝ) / 2 := by
      have : (2 * k : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hk_half
      linarith
    have hid : ((k : ℝ) + ((κ : ℝ) - (k : ℝ)) * r) / (r - 1) * Real.log r =
        ((κ : ℝ) / 2) * ((r + 1) / (r - 1) * Real.log r) +
          ((κ : ℝ) / 2 - (k : ℝ)) * Real.log r := by
      field_simp [hr1.ne']
      ring
    have h1 : 2 < (r + 1) / (r - 1) * Real.log r := by
      have h := two_mul_sub_one_lt_add_one_mul_log hr
      rw [div_mul_eq_mul_div, lt_div_iff₀ hr1]
      linarith
    have h2 : 0 ≤ ((κ : ℝ) / 2 - (k : ℝ)) * Real.log r :=
      mul_nonneg (sub_nonneg.mpr hk_real) hlogr.le
    have h3 : (κ : ℝ) < ((k : ℝ) + ((κ : ℝ) - (k : ℝ)) * r) / (r - 1) * Real.log r := by
      rw [hid]
      nlinarith
    exact (two_mul_curieWeissPottsCrit_lt hκ).trans h3
  · have hκ5 : 5 ≤ κ := by omega
    let q : ℝ := (κ : ℝ) - 1
    have hk_real : (k : ℝ) ≤ q - 1 := by
      have hk_add : k + 2 ≤ κ := by omega
      have hk_add_real : (k : ℝ) + 2 ≤ (κ : ℝ) := by exact_mod_cast hk_add
      dsimp [q]
      linarith
    have hmono_k : (q - 1 + 2 * r) / (r - 1) * Real.log r ≤
        ((k : ℝ) + ((κ : ℝ) - (k : ℝ)) * r) / (r - 1) * Real.log r := by
      have hdiff : ((k : ℝ) + ((κ : ℝ) - (k : ℝ)) * r) / (r - 1) * Real.log r -
          (q - 1 + 2 * r) / (r - 1) * Real.log r =
          (q - 1 - (k : ℝ)) * Real.log r := by
        have hqκ : (κ : ℝ) = q + 1 := by dsimp [q]; ring
        rw [hqκ]
        field_simp [hr1.ne']
        ring
      have hnn : 0 ≤ (q - 1 - (k : ℝ)) * Real.log r :=
        mul_nonneg (sub_nonneg.mpr hk_real) hlogr.le
      linarith
    have hcrit_eq : 2 * curieWeissPottsCrit κ = 2 * q * Real.log q / (q - 1) := by
      rw [curieWeissPottsCrit_def]
      dsimp [q]
      ring
    rw [hcrit_eq]
    exact (crit_lt_sub_two_aux hκ5 rfl hr).trans_le hmono_k

private lemma sum_sub_inv_sq {κ : ℕ} (hκ : κ ≠ 0) {v : Fin κ → ℝ} (hv : ∑ b, v b = 1) :
    ∑ b : Fin κ, (v b - (κ : ℝ)⁻¹) ^ 2 = (∑ b : Fin κ, v b ^ 2) - (κ : ℝ)⁻¹ := by
  have hκ0 : (κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hκ
  have hexp : ∀ b : Fin κ,
      (v b - (κ : ℝ)⁻¹) ^ 2 = v b ^ 2 - 2 * (κ : ℝ)⁻¹ * v b + ((κ : ℝ)⁻¹) ^ 2 := by
    intro b; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hv]
  field_simp [hκ0]
  ring

/-! ### Subcritical Variational Uniqueness and Quadratic Stability -/

/-- Global minimality of the uniform distribution for the subcritical Curie–Weiss Potts
functional: for `3 ≤ κ` and `0 ≤ c < curieWeissPottsCrit κ`, every probability distribution
`v : Fin κ → ℝ` satisfies `-(c / κ) ≤ curieWeissPottsEnergy κ c v`. -/
theorem neg_div_le_curieWeissPottsEnergy {κ : ℕ} (hκ : 3 ≤ κ) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : c < curieWeissPottsCrit κ) {v : Fin κ → ℝ}
    (hv : IsProbDist v) :
    -(c / (κ : ℝ)) ≤ curieWeissPottsEnergy κ c v := by
  have hκ0 : 0 < κ := by omega
  let S : Set (Fin κ → ℝ) := {w | IsProbDist w}
  have hS_eq : S = Set.range fun t : Convexity.StdSimplex ℝ (Fin κ) ↦ (t.weights : Fin κ → ℝ) :=
    Set.ext fun _ ↦ isProbDist_iff_mem_stdSimplex
  have hS_comp : IsCompact S := by
    rw [hS_eq]
    exact isCompact_range
      (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin κ)).continuous
  have hS_ne : S.Nonempty := ⟨fun _ ↦ (κ : ℝ)⁻¹, isProbDist_const_inv hκ0⟩
  have hcont : ContinuousOn (curieWeissPottsEnergy κ c) S :=
    (continuous_curieWeissPottsEnergy κ c).continuousOn
  obtain ⟨vStar, hvStar_mem, hvStar_min⟩ := hS_comp.exists_isMinOn hS_ne hcont
  have hvStar : IsProbDist vStar := hvStar_mem
  have hmin : ∀ w, IsProbDist w →
      curieWeissPottsEnergy κ c vStar ≤ curieWeissPottsEnergy κ c w :=
    fun w hw ↦ hvStar_min hw
  have hmin_unif : curieWeissPottsEnergy κ c vStar ≤ -(c / (κ : ℝ)) := by
    rw [← curieWeissPottsEnergy_const_inv hκ0 c]
    exact hmin (fun _ ↦ (κ : ℝ)⁻¹) (isProbDist_const_inv hκ0)
  suffices hEq : vStar = fun _ ↦ (κ : ℝ)⁻¹ by
    rw [← curieWeissPottsEnergy_const_inv hκ0 c, ← hEq]
    exact hmin v hv
  have hvStar_pos : ∀ a, 0 < vStar a := pos_of_isMinOn_simplex hκ0 hc0 hvStar hmin
  have hlog_eq : ∀ a b : Fin κ,
      Real.log (vStar a) - 2 * c * vStar a = Real.log (vStar b) - 2 * c * vStar b :=
    log_sub_two_mul_eq_of_isMinOn hκ0 c hvStar hvStar_pos hmin
  have hcard_le : (Finset.univ.image vStar).card ≤ 2 :=
    card_image_le_two_of_log_sub_eq c hvStar_pos hlog_eq
  have hcard_pos : 0 < (Finset.univ.image vStar).card :=
    Finset.card_pos.mpr ⟨vStar ⟨0, hκ0⟩, Finset.mem_image_of_mem vStar (Finset.mem_univ _)⟩
  rcases Nat.lt_or_eq_of_le hcard_le with hcard1 | hcard2
  · have hle1 : (Finset.univ.image vStar).card ≤ 1 := by omega
    have hconst : ∀ a b : Fin κ, vStar a = vStar b := fun a b ↦
      Finset.card_le_one.mp hle1 (vStar a) (Finset.mem_image_of_mem vStar (Finset.mem_univ a))
        (vStar b) (Finset.mem_image_of_mem vStar (Finset.mem_univ b))
    ext a
    have hsum : (κ : ℝ) * vStar a = 1 := by
      have h1 : ∑ b : Fin κ, vStar b = ∑ _b : Fin κ, vStar a :=
        Finset.sum_congr rfl fun b _ ↦ hconst b a
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      linarith [hvStar.sum_eq_one]
    exact eq_inv_of_mul_eq_one_right hsum
  · exfalso
    obtain ⟨k, r, _, hk_le, hr_gt, hc_eq, hE_eq⟩ :=
      two_value_reduction c hvStar.sum_eq_one hvStar_pos hlog_eq hcard2
    rcases eq_or_lt_of_le hk_le with rfl | hk_lt
    · let q : ℝ := (κ : ℝ) - 1
      have hq : 2 ≤ q := by
        have : (3 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
        linarith
      have hcast : ((κ - 1 : ℕ) : ℝ) = q := by
        rw [Nat.cast_sub (by omega : 1 ≤ κ), Nat.cast_one]
      rcases le_or_gt (q ^ 2) r with hsq_r | hr_sq
      · have hle_crit := crit_le_of_sq_le hq hsq_r
        have hcrit_eq : 2 * curieWeissPottsCrit κ = 2 * q * Real.log q / (q - 1) := by
          rw [curieWeissPottsCrit_def]
          dsimp [q]
          ring
        have h2c_eq : 2 * c = (q + r) / (r - 1) * Real.log r := by
          rw [hc_eq, hcast]
          have hκq : (κ : ℝ) - q = 1 := by dsimp [q]; ring
          rw [hκq, one_mul]
        linarith
      · have hphi_pos := phi_pred_pos_of_lt_sq hq hr_gt hr_sq
        have hphi_le : (q + (q + 2) * r) / (2 * (q + 1) * (q + r)) * Real.log r -
            Real.log ((q + r) / (q + 1)) ≤ 0 := by
          have hκq : (κ : ℝ) = q + 1 := by dsimp [q]; ring
          have hE_le : curieWeissPottsEnergy κ c vStar - -(c / (κ : ℝ)) ≤ 0 := by linarith
          rw [hE_eq, hcast] at hE_le
          have hrew1 : (κ : ℝ) - q = 1 := by dsimp [q]; ring
          have hrew2 : 2 * (κ : ℝ) - q = q + 2 := by dsimp [q]; ring
          rw [hrew1, hrew2, hκq, one_mul, one_mul] at hE_le
          exact hE_le
        linarith
    · have hk2 : k ≤ κ - 2 := by omega
      have hcrit_lt := crit_lt_two_value_of_le_sub_two hκ hk2 hr_gt
      linarith

private lemma energy_sub_neg_div_ge_aux {κ : ℕ} (hκ : 3 ≤ κ) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : c < curieWeissPottsCrit κ) {v : Fin κ → ℝ}
    (hv : IsProbDist v) :
    (curieWeissPottsCrit κ - c) / 2 * ∑ b : Fin κ, (v b - (κ : ℝ)⁻¹) ^ 2 ≤
      curieWeissPottsEnergy κ c v - -(c / (κ : ℝ)) := by
  let c' : ℝ := (c + curieWeissPottsCrit κ) / 2
  have hc'0 : 0 ≤ c' := by dsimp [c']; linarith
  have hc' : c' < curieWeissPottsCrit κ := by dsimp [c']; linarith
  have hmin' := neg_div_le_curieWeissPottsEnergy hκ hc'0 hc' hv
  have hκ0 : (κ : ℝ) ≠ 0 := by exact_mod_cast (by omega : κ ≠ 0)
  have hsq : ∑ b : Fin κ, (v b - (κ : ℝ)⁻¹) ^ 2 = (∑ b : Fin κ, v b ^ 2) - (κ : ℝ)⁻¹ :=
    sum_sub_inv_sq (by omega) hv.sum_eq_one
  have hid : curieWeissPottsEnergy κ c v - -(c / (κ : ℝ)) =
      (curieWeissPottsEnergy κ c' v - -(c' / (κ : ℝ))) +
        (curieWeissPottsCrit κ - c) / 2 * ((∑ b : Fin κ, v b ^ 2) - (κ : ℝ)⁻¹) := by
    rw [curieWeissPottsEnergy_def, curieWeissPottsEnergy_def]
    set S1 : ℝ := ∑ b : Fin κ, v b * Real.log ((κ : ℝ) * v b)
    set S2 : ℝ := ∑ b : Fin κ, v b ^ 2
    dsimp [c']
    field_simp [hκ0]
    ring
  rw [hsq, hid]
  linarith

/-- Subcritical variational uniqueness of the uniform distribution: for `3 ≤ κ`,
`0 ≤ c < curieWeissPottsCrit κ`, and any probability distribution `v : Fin κ → ℝ`,
`curieWeissPottsEnergy κ c v = -(c / κ)` holds if and only if `v = fun _ ↦ (κ : ℝ)⁻¹`. -/
theorem curieWeissPotts_min_subcritical {κ : ℕ} (hκ : 3 ≤ κ) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : c < curieWeissPottsCrit κ) {v : Fin κ → ℝ}
    (hv : IsProbDist v) :
    curieWeissPottsEnergy κ c v = -(c / (κ : ℝ)) ↔ v = fun _ ↦ (κ : ℝ)⁻¹ := by
  refine ⟨fun hE ↦ ?_, ?_⟩
  · have hq := energy_sub_neg_div_ge_aux hκ hc0 hc hv
    rw [hE, sub_self] at hq
    have hcoef : 0 < (curieWeissPottsCrit κ - c) / 2 := half_pos (sub_pos.mpr hc)
    have hsum_nn : 0 ≤ ∑ b : Fin κ, (v b - (κ : ℝ)⁻¹) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsum_zero : ∑ b : Fin κ, (v b - (κ : ℝ)⁻¹) ^ 2 = 0 := by
      nlinarith
    have hall : ∀ b ∈ (Finset.univ : Finset (Fin κ)), (v b - (κ : ℝ)⁻¹) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_zero
    ext b
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hall b (Finset.mem_univ b)))
  · rintro rfl
    exact curieWeissPottsEnergy_const_inv (by omega) c

/-- Quantitative quadratic coercivity around the uniform distribution in the subcritical
Curie–Weiss Potts regime: for `3 ≤ κ` and `0 ≤ c < curieWeissPottsCrit κ`, every probability
distribution `v : Fin κ → ℝ` satisfies
`((curieWeissPottsCrit κ - c) / 2) * ∑ b, (v b - κ⁻¹) ^ 2 ≤
  curieWeissPottsEnergy κ c v - -(c / κ)`. -/
theorem curieWeissPottsEnergy_sub_neg_div_ge {κ : ℕ} (hκ : 3 ≤ κ) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : c < curieWeissPottsCrit κ) {v : Fin κ → ℝ}
    (hv : IsProbDist v) :
    (curieWeissPottsCrit κ - c) / 2 * ∑ b : Fin κ, (v b - (κ : ℝ)⁻¹) ^ 2 ≤
      curieWeissPottsEnergy κ c v - -(c / (κ : ℝ)) :=
  energy_sub_neg_div_ge_aux hκ hc0 hc hv

end ProbabilityTheory
