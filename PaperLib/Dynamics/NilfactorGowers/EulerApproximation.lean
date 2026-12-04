module

public import PaperLib.Dynamics.NilfactorGowers.EulerSieve
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.Dynamics.NilfactorGowers.GoldstonYildirim
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic Convergence and Uniform Zeta-Ratio Approximation for the Sieve Dirichlet Series

This module establishes absolute summability, global polynomial-in-`σ⁻¹` upper bounds, Euler
product convergence, and the uniform multivariate zeta-ratio approximation on the entire open right
half-plane `Re(z_i), Re(z'_i) > 0` for `Dynamics.sieveDirichletSum`.

## Main declarations

* `Dynamics.summable_norm_sieveDirichletTerm`, `Dynamics.summable_sieveDirichletTerm`
* `Dynamics.tsum_norm_sieveDirichletTerm_le`, `Dynamics.norm_sieveDirichletSum_le`
* `Dynamics.tendsto_prod_localEulerFactor_sieveDirichletSum`
* `Dynamics.norm_sieveDirichletSum_sub_zetaProd_le`
-/

public section

namespace Dynamics

open scoped BigOperators Topology
open Filter Finset Nat ArithmeticFunction

/-! ### Section 1: Private Analytic Product, Sum, and Local-Factor Bounds -/

private lemma norm_prod_sub_one_le_exp_sub_one {ι : Type*} (s : Finset ι)
    (u : ι → ℂ) (δ : ι → ℝ) (hδ : ∀ x ∈ s, 0 ≤ δ x ∧ ‖u x - 1‖ ≤ δ x) :
    ‖(∏ x ∈ s, u x) - 1‖ ≤ Real.exp (∑ x ∈ s, δ x) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    have hx := hδ x (Finset.mem_insert_self x s)
    have hs := ih fun y hy ↦ hδ y (Finset.mem_insert_of_mem hy)
    rw [Finset.prod_insert hxs, Finset.sum_insert hxs, Real.exp_add]
    set P := ∏ y ∈ s, u y
    have hsplit : u x * P - 1 = (u x - 1) * P + (P - 1) := by ring
    have hP : ‖P‖ ≤ 1 + ‖P - 1‖ := by
      have := norm_add_le (1 : ℂ) (P - 1)
      simpa using this
    have h1 : ‖u x * P - 1‖ ≤ δ x * (1 + ‖P - 1‖) + ‖P - 1‖ := by
      rw [hsplit]
      calc ‖(u x - 1) * P + (P - 1)‖
          ≤ ‖u x - 1‖ * ‖P‖ + ‖P - 1‖ := by
            rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ δ x * (1 + ‖P - 1‖) + ‖P - 1‖ := by
            gcongr
            · exact hx.1
            · exact hx.2
    have h2 : 1 + ‖P - 1‖ ≤ Real.exp (∑ y ∈ s, δ y) := by linarith
    have h3 : 1 + δ x ≤ Real.exp (δ x) := by linarith [Real.add_one_le_exp (δ x)]
    have h4 : (1 + δ x) * (1 + ‖P - 1‖) ≤ Real.exp (δ x) * Real.exp (∑ y ∈ s, δ y) :=
      mul_le_mul h3 h2 (by positivity) (by positivity)
    linarith

private lemma norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (f g : ι → ℂ)
    (M : ℝ) (hM : 1 ≤ M) (hf : ∀ i ∈ s, ‖f i‖ ≤ M)
    (hg : ∀ i ∈ s, ‖g i‖ ≤ M) :
    ‖(∏ i ∈ s, f i) - (∏ i ∈ s, g i)‖ ≤
      M ^ s.card * ∑ i ∈ s, ‖f i - g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, Finset.sum_insert has,
      Finset.card_insert_of_notMem has, pow_add, pow_one]
    have ha_f := hf a (Finset.mem_insert_self a s)
    have ha_g := hg a (Finset.mem_insert_self a s)
    have hs_f : ∀ i ∈ s, ‖f i‖ ≤ M := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hs_g : ∀ i ∈ s, ‖g i‖ ≤ M := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hprod_g : ‖∏ i ∈ s, g i‖ ≤ M ^ s.card := by
      rw [norm_prod]
      calc ∏ i ∈ s, ‖g i‖ ≤ ∏ _i ∈ s, M := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hs_g
        _ = M ^ s.card := by simp
    have hsplit : f a * (∏ i ∈ s, f i) - g a * (∏ i ∈ s, g i) =
        (f a - g a) * (∏ i ∈ s, g i) +
          f a * ((∏ i ∈ s, f i) - (∏ i ∈ s, g i)) := by ring
    rw [hsplit]
    have hih := ih hs_f hs_g
    calc ‖(f a - g a) * (∏ i ∈ s, g i) + f a * ((∏ i ∈ s, f i) - (∏ i ∈ s, g i))‖
        ≤ ‖f a - g a‖ * ‖∏ i ∈ s, g i‖ +
            ‖f a‖ * ‖(∏ i ∈ s, f i) - (∏ i ∈ s, g i)‖ := by
          rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
      _ ≤ ‖f a - g a‖ * M ^ s.card + M * (M ^ s.card * ∑ i ∈ s, ‖f i - g i‖) := by
          gcongr
      _ ≤ M ^ s.card * M * ‖f a - g a‖ + M * (M ^ s.card * ∑ i ∈ s, ‖f i - g i‖) := by
          have h1 : 1 * M ^ s.card ≤ M ^ s.card * M := by
            have := mul_le_mul_of_nonneg_right hM (show 0 ≤ M ^ s.card by positivity)
            linarith
          nlinarith [norm_nonneg (f a - g a)]
      _ = M ^ s.card * M * (‖f a - g a‖ + ∑ i ∈ s, ‖f i - g i‖) := by ring

private lemma sum_inv_sq_primesBelow_filter_gt_le {w : ℕ} (hw : 1 ≤ w) (K : ℕ) :
    ∑ p ∈ (Nat.primesBelow K).filter (w < ·), ((p : ℝ) ^ 2)⁻¹ ≤ (w : ℝ)⁻¹ := by
  set M := max K (w + 1)
  have hsub : (Nat.primesBelow K).filter (w < ·) ⊆ Finset.Ico (w + 1) M := by
    intro p hp
    simp only [Finset.mem_filter, Nat.mem_primesBelow, Finset.mem_Ico] at hp ⊢
    exact ⟨by omega, lt_of_lt_of_le hp.1.1 (le_max_left K (w + 1))⟩
  have hstep1 : ∑ p ∈ (Nat.primesBelow K).filter (w < ·), ((p : ℝ) ^ 2)⁻¹ ≤
      ∑ n ∈ Finset.Ico (w + 1) M, ((n : ℝ) ^ 2)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hstep2 : ∑ n ∈ Finset.Ico (w + 1) M, ((n : ℝ) ^ 2)⁻¹ ≤
      ∑ n ∈ Finset.Ico (w + 1) M, (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn2 : 2 ≤ n := by
      have := (Finset.mem_Ico.mp hn).1
      omega
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hdiff : ((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹ =
        (((n - 1 : ℕ) : ℝ) * (n : ℝ))⁻¹ := by
      have hsub1 : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
        have : (n - 1 : ℕ) + 1 = n := by omega
        have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast this
        linarith
      rw [inv_sub_inv hn1_pos.ne' hn_pos.ne', hsub1, one_div]
    rw [hdiff]
    refine inv_anti₀ (mul_pos hn1_pos hn_pos) ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le n 1)) hn_pos.le
  have htelesc : ∑ n ∈ Finset.Ico (w + 1) M, (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) =
      (w : ℝ)⁻¹ - ((M - 1 : ℕ) : ℝ)⁻¹ := by
    have hle : w ≤ M - 1 := by omega
    have hbij : ∑ n ∈ Finset.Ico (w + 1) M, (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) =
        ∑ k ∈ Finset.Ico w (M - 1), ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) := by
      refine Finset.sum_bij (fun n _ ↦ n - 1) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_Ico] at hn ⊢
        omega
      · intro n₁ hn₁ n₂ hn₂ heq
        simp only [Finset.mem_Ico] at hn₁ hn₂
        omega
      · intro k hk
        simp only [Finset.mem_Ico] at hk
        exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel k 1⟩
      · intro n hn
        have hn1 : 1 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
        rw [Nat.sub_add_cancel hn1]
    rw [hbij]
    have hsub_sum := Finset.sum_Ico_sub (fun k : ℕ ↦ -((k : ℝ)⁻¹)) hle
    simpa [sub_eq_add_neg, add_comm] using hsub_sum
  have hnonneg : (0 : ℝ) ≤ ((M - 1 : ℕ) : ℝ)⁻¹ := by positivity
  linarith

private lemma sum_inv_sq_primesBelow_le_one (K : ℕ) :
    ∑ p ∈ Nat.primesBelow K, ((p : ℝ) ^ 2)⁻¹ ≤ 1 := by
  have heq : (Nat.primesBelow K).filter (1 < ·) = Nat.primesBelow K := by
    rw [Finset.filter_true_of_mem]
    intro p hp
    exact (Nat.prime_of_mem_primesBelow hp).one_lt
  have h := sum_inv_sq_primesBelow_filter_gt_le (w := 1) le_rfl K
  rw [heq] at h
  simpa using h

private lemma rpow_neg_one_add_lt_one {p : ℕ} (hp : 1 < p) {σ : ℝ} (hσ : 0 < σ) :
    (p : ℝ) ^ (-(1 + σ)) < 1 :=
  calc (p : ℝ) ^ (-(1 + σ))
      < (p : ℝ) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hp) (by linarith)
    _ = 1 := Real.rpow_zero _

private lemma norm_natCast_cpow_neg_one_add_le {p : ℕ} (hp : 2 ≤ p) {w : ℂ} (hw : 0 < w.re) :
    ‖(p : ℂ) ^ (-(1 + w))‖ ≤ (p : ℝ)⁻¹ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.neg_re,
    Complex.add_re, Complex.one_re, Real.rpow_neg hp_pos.le]
  refine inv_anti₀ (by positivity) ?_
  calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (p : ℝ) ^ (1 + w.re) := Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)

private lemma norm_one_sub_natCast_cpow_ge_half {p : ℕ} (hp : 2 ≤ p) {w : ℂ} (hw : 0 < w.re) :
    (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - (p : ℂ) ^ (-(1 + w))‖ := by
  have h1 := norm_natCast_cpow_neg_one_add_le hp hw
  have h2 : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hp)
  have htri := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-(1 + w)))
  rw [norm_one] at htri
  linarith

private lemma norm_one_sub_natCast_cpow_neg_le {p : ℕ} (hp : 1 ≤ p) {w : ℂ}
    (hw : 0 ≤ w.re) :
    ‖(1 : ℂ) - (p : ℂ) ^ (-w)‖ ≤ 2 * ‖w‖ * Real.log (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hlog_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  have hcpow : (p : ℂ) ^ (-w) = Complex.exp (-(w * (Real.log (p : ℝ) : ℂ))) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp_pos.ne'),
      ← Complex.ofReal_natCast, ← Complex.ofReal_log hp_pos.le]
    congr 1; ring
  rw [hcpow, norm_sub_rev]
  set u : ℂ := -(w * (Real.log (p : ℝ) : ℂ))
  have hunorm : ‖u‖ = ‖w‖ * Real.log (p : ℝ) := by
    simp only [u, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nonneg]
  by_cases hle : ‖u‖ ≤ 1
  · calc ‖Complex.exp u - 1‖ ≤ 2 * ‖u‖ := Complex.norm_exp_sub_one_le hle
      _ = 2 * ‖w‖ * Real.log (p : ℝ) := by rw [hunorm]; ring
  · have hge : 1 ≤ ‖u‖ := le_of_not_ge hle
    have hre : u.re ≤ 0 := by
      simp only [u, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      nlinarith
    have hexp : ‖Complex.exp u‖ ≤ 1 := by
      rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hre
    calc ‖Complex.exp u - 1‖ ≤ ‖Complex.exp u‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [norm_one]; linarith
      _ = 2 * 1 := by norm_num
      _ ≤ 2 * ‖u‖ := by linarith
      _ = 2 * ‖w‖ * Real.log (p : ℝ) := by rw [hunorm]; ring

private lemma log_sq_div_le_four {p : ℕ} (hp : 1 ≤ p) :
    (Real.log (p : ℝ)) ^ 2 / (p : ℝ) ≤ 4 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hsq_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hlog : Real.log (p : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
    have h1 : Real.log (Real.sqrt (p : ℝ)) ≤ Real.sqrt (p : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hsq_pos
    rw [Real.log_sqrt hp_pos.le] at h1
    linarith
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  have hsq : (Real.log (p : ℝ)) ^ 2 ≤ 4 * (p : ℝ) := by
    calc (Real.log (p : ℝ)) ^ 2 ≤ (2 * Real.sqrt (p : ℝ)) ^ 2 := by nlinarith
      _ = 4 * (Real.sqrt (p : ℝ)) ^ 2 := by ring
      _ = 4 * (p : ℝ) := by rw [Real.sq_sqrt hp_pos.le]
  exact (div_le_iff₀ hp_pos).mpr hsq

/-- Local Euler factor of the zeta-ratio product at prime `p`. -/
private noncomputable def zetaLocalFactor (p : ℕ) (z₁ z₂ : ℂ) : ℂ :=
  ((1 - (p : ℂ) ^ (-(1 + z₁))) * (1 - (p : ℂ) ^ (-(1 + z₂)))) /
    (1 - (p : ℂ) ^ (-(1 + z₁ + z₂)))

private lemma norm_zetaLocalFactor_sub_one_add_alpha_le {p : ℕ} (hp : 2 ≤ p)
    {z₁ z₂ : ℂ} (h1 : 0 < z₁.re) (h2 : 0 < z₂.re) :
    ‖zetaLocalFactor p z₁ z₂ -
        (1 - (p : ℂ) ^ (-(1 + z₁)) - (p : ℂ) ^ (-(1 + z₂)) +
          (p : ℂ) ^ (-(1 + z₁ + z₂)))‖ ≤
      8 * ((p : ℝ) ^ 2)⁻¹ := by
  set a : ℂ := (p : ℂ) ^ (-(1 + z₁))
  set b : ℂ := (p : ℂ) ^ (-(1 + z₂))
  set c : ℂ := (p : ℂ) ^ (-(1 + z₁ + z₂))
  have h12 : 0 < (z₁ + z₂).re := by simp; linarith
  have ha : ‖a‖ ≤ (p : ℝ)⁻¹ := norm_natCast_cpow_neg_one_add_le hp h1
  have hb : ‖b‖ ≤ (p : ℝ)⁻¹ := norm_natCast_cpow_neg_one_add_le hp h2
  have hc : ‖c‖ ≤ (p : ℝ)⁻¹ := by
    simpa [c, add_assoc] using norm_natCast_cpow_neg_one_add_le hp h12
  have hden : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - c‖ := by
    simpa [c, add_assoc] using norm_one_sub_natCast_cpow_ge_half hp h12
  have hden_ne : (1 : ℂ) - c ≠ 0 := by
    intro h; rw [h, norm_zero] at hden; linarith
  have hid : zetaLocalFactor p z₁ z₂ - (1 - a - b + c) =
      (a * b - a * c - b * c + c * c) / (1 - c) := by
    change ((1 - a) * (1 - b)) / (1 - c) - (1 - a - b + c) = _
    field_simp [hden_ne]
    ring
  rw [hid, norm_div]
  have hnum : ‖a * b - a * c - b * c + c * c‖ ≤ 4 * ((p : ℝ) ^ 2)⁻¹ := by
    have hp2 : (p : ℝ)⁻¹ * (p : ℝ)⁻¹ = ((p : ℝ) ^ 2)⁻¹ := by rw [sq, mul_inv]
    have hab : ‖a * b‖ ≤ ((p : ℝ) ^ 2)⁻¹ := by
      rw [norm_mul, ← hp2]; exact mul_le_mul ha hb (norm_nonneg _) (by positivity)
    have hac : ‖a * c‖ ≤ ((p : ℝ) ^ 2)⁻¹ := by
      rw [norm_mul, ← hp2]; exact mul_le_mul ha hc (norm_nonneg _) (by positivity)
    have hbc : ‖b * c‖ ≤ ((p : ℝ) ^ 2)⁻¹ := by
      rw [norm_mul, ← hp2]; exact mul_le_mul hb hc (norm_nonneg _) (by positivity)
    have hcc : ‖c * c‖ ≤ ((p : ℝ) ^ 2)⁻¹ := by
      rw [norm_mul, ← hp2]; exact mul_le_mul hc hc (norm_nonneg _) (by positivity)
    calc ‖a * b - a * c - b * c + c * c‖
        ≤ ‖a * b - a * c - b * c‖ + ‖c * c‖ := norm_add_le _ _
      _ ≤ ‖a * b - a * c‖ + ‖b * c‖ + ‖c * c‖ := by
          linarith [norm_sub_le (a * b - a * c) (b * c)]
      _ ≤ ‖a * b‖ + ‖a * c‖ + ‖b * c‖ + ‖c * c‖ := by
          linarith [norm_sub_le (a * b) (a * c)]
      _ ≤ 4 * ((p : ℝ) ^ 2)⁻¹ := by linarith
  calc ‖a * b - a * c - b * c + c * c‖ / ‖1 - c‖
      ≤ (4 * ((p : ℝ) ^ 2)⁻¹) / (1 / 2) :=
        div_le_div₀ (by positivity) hnum (by norm_num) hden
    _ = 8 * ((p : ℝ) ^ 2)⁻¹ := by ring

private lemma norm_one_sub_inv_div_zetaLocalFactor_sub_one_le {p : ℕ} (hp : 2 ≤ p)
    {z₁ z₂ : ℂ} (h1 : 0 < z₁.re) (h2 : 0 < z₂.re) :
    ‖(1 - (p : ℂ)⁻¹) / zetaLocalFactor p z₁ z₂ - 1‖ ≤
      64 * ‖z₁‖ * ‖z₂‖ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
  set u : ℂ := (p : ℂ) ^ (-z₁)
  set v : ℂ := (p : ℂ) ^ (-z₂)
  set x : ℂ := (p : ℂ)⁻¹
  have h12 : 0 < (z₁ + z₂).re := by simp; linarith
  have ha_eq : (p : ℂ) ^ (-(1 + z₁)) = x * u := by
    have hpow : (p : ℂ) ^ (-(1 : ℂ) + (-z₁)) =
        (p : ℂ) ^ (-(1 : ℂ)) * (p : ℂ) ^ (-z₁) := Complex.cpow_add _ _ hp_ne
    have hneg : -(1 + z₁) = -(1 : ℂ) + (-z₁) := by ring
    rw [hneg, hpow, Complex.cpow_neg_one]
  have hb_eq : (p : ℂ) ^ (-(1 + z₂)) = x * v := by
    have hpow : (p : ℂ) ^ (-(1 : ℂ) + (-z₂)) =
        (p : ℂ) ^ (-(1 : ℂ)) * (p : ℂ) ^ (-z₂) := Complex.cpow_add _ _ hp_ne
    have hneg : -(1 + z₂) = -(1 : ℂ) + (-z₂) := by ring
    rw [hneg, hpow, Complex.cpow_neg_one]
  have hc_eq : (p : ℂ) ^ (-(1 + z₁ + z₂)) = x * (u * v) := by
    have hpow1 : (p : ℂ) ^ (-(1 : ℂ) + (-(z₁ + z₂))) =
        (p : ℂ) ^ (-(1 : ℂ)) * (p : ℂ) ^ (-(z₁ + z₂)) := Complex.cpow_add _ _ hp_ne
    have hpow2 : (p : ℂ) ^ (-z₁ + (-z₂)) = (p : ℂ) ^ (-z₁) * (p : ℂ) ^ (-z₂) :=
      Complex.cpow_add _ _ hp_ne
    have hneg1 : -(1 + z₁ + z₂) = -(1 : ℂ) + (-(z₁ + z₂)) := by ring
    have hneg2 : -(z₁ + z₂) = -z₁ + (-z₂) := by ring
    rw [hneg1, hpow1, hneg2, hpow2, Complex.cpow_neg_one]
  have hd1 : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - x * u‖ := by
    rw [← ha_eq]; exact norm_one_sub_natCast_cpow_ge_half hp h1
  have hd2 : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - x * v‖ := by
    rw [← hb_eq]; exact norm_one_sub_natCast_cpow_ge_half hp h2
  have hd3 : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - x * (u * v)‖ := by
    rw [← hc_eq]; simpa [add_assoc] using norm_one_sub_natCast_cpow_ge_half hp h12
  have hd1_ne : (1 : ℂ) - x * u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hd1; linarith
  have hd2_ne : (1 : ℂ) - x * v ≠ 0 := fun h ↦ by rw [h, norm_zero] at hd2; linarith
  have hd3_ne : (1 : ℂ) - x * (u * v) ≠ 0 := fun h ↦ by rw [h, norm_zero] at hd3; linarith
  have hid : (1 - x) / zetaLocalFactor p z₁ z₂ - 1 =
      -(x * (1 - u) * (1 - v)) / ((1 - x * u) * (1 - x * v)) := by
    unfold zetaLocalFactor
    rw [ha_eq, hb_eq, hc_eq]
    field_simp [hd1_ne, hd2_ne, hd3_ne]
    ring
  rw [hid, norm_div, norm_neg, norm_mul, norm_mul, norm_mul]
  have hx : ‖x‖ = (p : ℝ)⁻¹ := by simp [x]
  have hu : ‖(1 : ℂ) - u‖ ≤ 2 * ‖z₁‖ * Real.log (p : ℝ) :=
    norm_one_sub_natCast_cpow_neg_le (by omega) h1.le
  have hv : ‖(1 : ℂ) - v‖ ≤ 2 * ‖z₂‖ * Real.log (p : ℝ) :=
    norm_one_sub_natCast_cpow_neg_le (by omega) h2.le
  have hnum : ‖x‖ * ‖(1 : ℂ) - u‖ * ‖(1 : ℂ) - v‖ ≤
      4 * ((Real.log (p : ℝ)) ^ 2 / (p : ℝ)) * ‖z₁‖ * ‖z₂‖ := by
    rw [hx]
    have hprod : ‖(1 : ℂ) - u‖ * ‖(1 : ℂ) - v‖ ≤
        (2 * ‖z₁‖ * Real.log (p : ℝ)) * (2 * ‖z₂‖ * Real.log (p : ℝ)) :=
      mul_le_mul hu hv (norm_nonneg _) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hp_pos.le)
    calc (p : ℝ)⁻¹ * ‖(1 : ℂ) - u‖ * ‖(1 : ℂ) - v‖
        = (p : ℝ)⁻¹ * (‖(1 : ℂ) - u‖ * ‖(1 : ℂ) - v‖) := by ring
      _ ≤ (p : ℝ)⁻¹ *
            ((2 * ‖z₁‖ * Real.log (p : ℝ)) * (2 * ‖z₂‖ * Real.log (p : ℝ))) := hmul
      _ = 4 * ((Real.log (p : ℝ)) ^ 2 / (p : ℝ)) * ‖z₁‖ * ‖z₂‖ := by ring
  have hden : (1 / 4 : ℝ) ≤ ‖(1 : ℂ) - x * u‖ * ‖(1 : ℂ) - x * v‖ := by
    nlinarith
  have hlog4 := log_sq_div_le_four (p := p) (by omega)
  calc ‖x‖ * ‖(1 : ℂ) - u‖ * ‖(1 : ℂ) - v‖ /
          (‖(1 : ℂ) - x * u‖ * ‖(1 : ℂ) - x * v‖)
      ≤ (4 * ((Real.log (p : ℝ)) ^ 2 / (p : ℝ)) * ‖z₁‖ * ‖z₂‖) / (1 / 4) :=
        div_le_div₀ (by positivity) hnum (by norm_num) hden
    _ = 16 * ((Real.log (p : ℝ)) ^ 2 / (p : ℝ)) * ‖z₁‖ * ‖z₂‖ := by ring
    _ ≤ 16 * 4 * ‖z₁‖ * ‖z₂‖ := by
        have : 0 ≤ ‖z₁‖ * ‖z₂‖ := by positivity
        nlinarith
    _ = 64 * ‖z₁‖ * ‖z₂‖ := by ring

private lemma card_fin2_pairs (t : ℕ) :
    (Finset.univ : Finset ((Fin t → Fin 2) × (Fin t → Fin 2))).card = 4 ^ t := by
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    ← mul_pow]
  norm_num

private lemma fin2_eq_zero_of_ne_one {x : Fin 2} (hx : x ≠ 1) : x = 0 :=
  Fin.ext (by have := x.isLt; have : x.val ≠ 1 := fun h ↦ hx (Fin.ext h); omega)

private lemma fin2_eq_one_of_ne_zero {x : Fin 2} (hx : x ≠ 0) : x = 1 :=
  Fin.ext (by have := x.isLt; have : x.val ≠ 0 := fun h ↦ hx (Fin.ext h); omega)

private def pairSupport {t : ℕ} (ee : (Fin t → Fin 2) × (Fin t → Fin 2)) : Finset (Fin t) :=
  Finset.univ.filter fun i : Fin t ↦ ee.1 i = 1 ∨ ee.2 i = 1

private lemma sum_fin2_pairs_split {t : ℕ} {α : Type*} [AddCommMonoid α]
    (term : (Fin t → Fin 2) × (Fin t → Fin 2) → α) :
    (∑ e : Fin t → Fin 2, ∑ e' : Fin t → Fin 2, term (e, e')) =
      (∑ ee ∈ Finset.univ.filter (fun ee ↦ (pairSupport ee).card = 0), term ee) +
      (∑ ee ∈ Finset.univ.filter (fun ee ↦ (pairSupport ee).card = 1), term ee) +
      (∑ ee ∈ Finset.univ.filter (fun ee ↦ 2 ≤ (pairSupport ee).card), term ee) := by
  rw [← Fintype.sum_prod_type]
  have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun ee ↦ (pairSupport ee).card = 0) term).symm
  have h2 := (Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun ee ↦ ¬ (pairSupport ee).card = 0))
    (fun ee ↦ (pairSupport ee).card = 1) term).symm
  rw [h1, h2, ← add_assoc]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr ?_ fun _ _ ↦ rfl)
  · refine congrArg₂ (· + ·) rfl (Finset.sum_congr ?_ fun _ _ ↦ rfl)
    ext ee; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · ext ee; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

private lemma filter_pairSupport_card_zero (t : ℕ) :
    Finset.univ.filter
      (fun ee : (Fin t → Fin 2) × (Fin t → Fin 2) ↦ (pairSupport ee).card = 0) =
      {(fun _ : Fin t ↦ (0 : Fin 2), fun _ : Fin t ↦ (0 : Fin 2))} := by
  ext ⟨e, e'⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff, pairSupport, Prod.mk.injEq, funext_iff]
  constructor
  · intro h
    refine ⟨fun i ↦ fin2_eq_zero_of_ne_one fun hi ↦ (@h i trivial) (Or.inl hi),
      fun i ↦ fin2_eq_zero_of_ne_one fun hi ↦ (@h i trivial) (Or.inr hi)⟩
  · rintro ⟨h1, h2⟩ i _
    simp [h1 i, h2 i]

private lemma sum_filter_pairSupport_card_one {t : ℕ} {α : Type*} [AddCommMonoid α]
    (term : (Fin t → Fin 2) × (Fin t → Fin 2) → α) :
    (∑ ee ∈ Finset.univ.filter (fun ee ↦ (pairSupport ee).card = 1), term ee) =
      ∑ i : Fin t, ∑ ee ∈ Finset.univ.filter (fun ee ↦ pairSupport ee = {i}), term ee := by
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext ee
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.card_eq_one]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ee hi hj
    exact hij (Finset.singleton_injective
      ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2))

private lemma filter_pairSupport_eq_singleton {t : ℕ} (i : Fin t) :
    Finset.univ.filter (fun ee : (Fin t → Fin 2) × (Fin t → Fin 2) ↦ pairSupport ee = {i}) =
      {(fun j ↦ if j = i then (1 : Fin 2) else 0, fun _ ↦ (0 : Fin 2)),
       (fun _ ↦ (0 : Fin 2), fun j ↦ if j = i then (1 : Fin 2) else 0),
       (fun j ↦ if j = i then (1 : Fin 2) else 0,
        fun j ↦ if j = i then (1 : Fin 2) else 0)} := by
  ext ⟨e, e'⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq, funext_iff]
  constructor
  · intro hSe
    have hzero : ∀ j, j ≠ i → e j = 0 ∧ e' j = 0 := by
      intro j hji
      have hj : j ∉ pairSupport (e, e') := by rw [hSe]; simp [hji]
      simp only [pairSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
      exact ⟨fin2_eq_zero_of_ne_one hj.1, fin2_eq_zero_of_ne_one hj.2⟩
    have hi : e i = 1 ∨ e' i = 1 := by
      have : i ∈ pairSupport (e, e') := by rw [hSe]; exact Finset.mem_singleton_self i
      exact (Finset.mem_filter.mp this).2
    have h2c : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
    rcases h2c (e i) with h1 | h1 <;> rcases h2c (e' i) with h2 | h2
    · simp_all
    · right; left; constructor <;> intro j <;> by_cases hj : j = i
      · subst hj; simp [h1]
      · simp [(hzero j hj).1]
      · subst hj; simp [h2]
      · simp [hj, (hzero j hj).2]
    · left; constructor <;> intro j <;> by_cases hj : j = i
      · subst hj; simp [h1]
      · simp [hj, (hzero j hj).1]
      · subst hj; simp [h2]
      · simp [(hzero j hj).2]
    · right; right; constructor <;> intro j <;> by_cases hj : j = i
      · subst hj; simp [h1]
      · simp [hj, (hzero j hj).1]
      · subst hj; simp [h2]
      · simp [hj, (hzero j hj).2]
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
    · ext j; simp only [pairSupport, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      rw [h1 j, h2 j]; by_cases hj : j = i <;> simp [hj]

private lemma localNormFactor_le {D t L : ℕ} (c : Fin t → Fin D → ℤ) {W : ℕ} (b N : ℕ)
    (q : Fin t → ℤ) {p : ℕ} (hp : p.Prime) (hpW : ¬ p ∣ W)
    (hnz : ∀ i, ∃ a, c i a ≠ 0)
    (hlin : ∀ i j, i ≠ j → ∃ a b, c i a * c j b ≠ c i b * c j a)
    (hcL : ∀ r a, |c r a| ≤ L) (hLp : 2 * L ^ 2 < p)
    {σ : ℝ} (hσ : 0 < σ) {z z' : Fin t → ℂ}
    (hz : ∀ i, σ ≤ (z i).re) (hz' : ∀ i, σ ≤ (z' i).re) :
    (∑ e : Fin t → Fin 2, ∑ e' : Fin t → Fin 2,
      localBetaPrime c W b N q p (Finset.univ.filter fun i : Fin t ↦ e i = 1 ∨ e' i = 1) *
        ∏ i : Fin t, (if e i = 1 then (p : ℝ) ^ (-(z i).re) else 1) *
          (if e' i = 1 then (p : ℝ) ^ (-(z' i).re) else 1)) ≤
      (1 - (p : ℝ) ^ (-(1 + σ)))⁻¹ ^ (3 * t) *
        Real.exp ((4 : ℝ) ^ t * ((p : ℝ) ^ 2)⁻¹) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  let term : (Fin t → Fin 2) × (Fin t → Fin 2) → ℝ := fun ee ↦
    localBetaPrime c W b N q p (pairSupport ee) *
      ∏ i : Fin t, (if ee.1 i = 1 then (p : ℝ) ^ (-(z i).re) else 1) *
        (if ee.2 i = 1 then (p : ℝ) ^ (-(z' i).re) else 1)
  change (∑ e : Fin t → Fin 2, ∑ e' : Fin t → Fin 2, term (e, e')) ≤ _
  rw [sum_fin2_pairs_split]
  have h0 : ∑ ee ∈ Finset.univ.filter (fun ee ↦ (pairSupport ee).card = 0), term ee = 1 := by
    rw [filter_pairSupport_card_zero, Finset.sum_singleton]
    have hS0 :
        pairSupport (fun _ : Fin t ↦ (0 : Fin 2), fun _ : Fin t ↦ (0 : Fin 2)) = ∅ := by
      simp [pairSupport]
    simp [term, hS0, localBetaPrime_empty c W b N q hp.ne_zero]
  have h1 : ∑ ee ∈ Finset.univ.filter (fun ee ↦ (pairSupport ee).card = 1), term ee ≤
      3 * (t : ℝ) * (p : ℝ) ^ (-(1 + σ)) := by
    rw [sum_filter_pairSupport_card_one]
    have hle_i : ∀ i : Fin t,
        ∑ ee ∈ Finset.univ.filter (fun ee ↦ pairSupport ee = {i}), term ee ≤
          3 * (p : ℝ) ^ (-(1 + σ)) := by
      intro i
      have hLp' : L < p := by
        obtain ⟨a, ha⟩ := hnz i
        have h1L : (1 : ℤ) ≤ L := le_trans (Int.one_le_abs ha) (hcL i a)
        have h1L' : 1 ≤ L := by omega
        nlinarith
      have hbeta : localBetaPrime c W b N q p {i} = (p : ℝ)⁻¹ :=
        localBetaPrime_singleton c b N q hp hpW i (hnz i) (hcL i) hLp'
      have hsub3 : (Finset.univ.filter (fun ee ↦ pairSupport ee = {i})).card ≤ 3 := by
        rw [filter_pairSupport_eq_singleton i]
        exact le_trans (Finset.card_insert_le _ _)
          (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)
      have hterm_le : ∀ ee ∈ Finset.univ.filter (fun ee ↦ pairSupport ee = {i}),
          term ee ≤ (p : ℝ) ^ (-(1 + σ)) := by
        intro ee hee
        have hSe := (Finset.mem_filter.mp hee).2
        simp only [term, hSe, hbeta]
        have hprod_eq :
            ∏ j : Fin t, (if ee.1 j = 1 then (p : ℝ) ^ (-(z j).re) else 1) *
              (if ee.2 j = 1 then (p : ℝ) ^ (-(z' j).re) else 1) =
            (if ee.1 i = 1 then (p : ℝ) ^ (-(z i).re) else 1) *
              (if ee.2 i = 1 then (p : ℝ) ^ (-(z' i).re) else 1) := by
          refine Finset.prod_eq_single i (fun j _ hji ↦ ?_)
            (fun h ↦ (h (Finset.mem_univ i)).elim)
          have hj : j ∉ pairSupport ee := by rw [hSe]; simp [hji]
          simp only [pairSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
          simp [hj.1, hj.2]
        rw [hprod_eq]
        have hi_in : ee.1 i = 1 ∨ ee.2 i = 1 := by
          have : i ∈ pairSupport ee := by rw [hSe]; exact Finset.mem_singleton_self i
          exact (Finset.mem_filter.mp this).2
        have hpz : (p : ℝ) ^ (-(z i).re) ≤ (p : ℝ) ^ (-σ) :=
          Real.rpow_le_rpow_of_exponent_le hp_ge1 (neg_le_neg (hz i))
        have hpz' : (p : ℝ) ^ (-(z' i).re) ≤ (p : ℝ) ^ (-σ) :=
          Real.rpow_le_rpow_of_exponent_le hp_ge1 (neg_le_neg (hz' i))
        have hpz_le1 : (p : ℝ) ^ (-(z i).re) ≤ 1 := by
          calc (p : ℝ) ^ (-(z i).re) ≤ (p : ℝ) ^ (0 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith [hz i])
            _ = 1 := Real.rpow_zero _
        have hpz'_le1 : (p : ℝ) ^ (-(z' i).re) ≤ 1 := by
          calc (p : ℝ) ^ (-(z' i).re) ≤ (p : ℝ) ^ (0 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith [hz' i])
            _ = 1 := Real.rpow_zero _
        have hfac_le : (if ee.1 i = 1 then (p : ℝ) ^ (-(z i).re) else 1) *
            (if ee.2 i = 1 then (p : ℝ) ^ (-(z' i).re) else 1) ≤ (p : ℝ) ^ (-σ) := by
          rcases hi_in with h1 | h2
          · simp only [h1, ↓reduceIte]
            by_cases h2' : ee.2 i = 1
            · simp only [h2', ↓reduceIte]
              calc (p : ℝ) ^ (-(z i).re) * (p : ℝ) ^ (-(z' i).re)
                  ≤ (p : ℝ) ^ (-(z i).re) * 1 :=
                    mul_le_mul_of_nonneg_left hpz'_le1 (by positivity)
                _ = (p : ℝ) ^ (-(z i).re) := mul_one _
                _ ≤ (p : ℝ) ^ (-σ) := hpz
            · simp [h2', hpz]
          · simp only [h2, ↓reduceIte]
            by_cases h1' : ee.1 i = 1
            · simp only [h1', ↓reduceIte]
              calc (p : ℝ) ^ (-(z i).re) * (p : ℝ) ^ (-(z' i).re)
                  ≤ 1 * (p : ℝ) ^ (-(z' i).re) :=
                    mul_le_mul_of_nonneg_right hpz_le1 (by positivity)
                _ = (p : ℝ) ^ (-(z' i).re) := one_mul _
                _ ≤ (p : ℝ) ^ (-σ) := hpz'
            · simp [h1', hpz']
        have hpow_eq : (p : ℝ)⁻¹ * (p : ℝ) ^ (-σ) = (p : ℝ) ^ (-(1 + σ)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hp_pos]
          congr 1; ring
        rw [← hpow_eq]
        exact mul_le_mul_of_nonneg_left hfac_le (by positivity)
      calc ∑ ee ∈ Finset.univ.filter (fun ee ↦ pairSupport ee = {i}), term ee
          ≤ ∑ _ee ∈ Finset.univ.filter (fun ee ↦ pairSupport ee = {i}),
              (p : ℝ) ^ (-(1 + σ)) := Finset.sum_le_sum hterm_le
        _ = ((Finset.univ.filter (fun ee ↦ pairSupport ee = {i})).card : ℝ) *
              (p : ℝ) ^ (-(1 + σ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 3 * (p : ℝ) ^ (-(1 + σ)) := by
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsub3) (by positivity)
    calc ∑ i : Fin t, ∑ ee ∈ Finset.univ.filter (fun ee ↦ pairSupport ee = {i}), term ee
        ≤ ∑ _i : Fin t, 3 * (p : ℝ) ^ (-(1 + σ)) := Finset.sum_le_sum fun i _ ↦ hle_i i
      _ = 3 * (t : ℝ) * (p : ℝ) ^ (-(1 + σ)) := by simp; ring
  have h2 : ∑ ee ∈ Finset.univ.filter (fun ee ↦ 2 ≤ (pairSupport ee).card), term ee ≤
      (4 : ℝ) ^ t * ((p : ℝ) ^ 2)⁻¹ := by
    have hterm_le : ∀ ee ∈ Finset.univ.filter (fun ee ↦ 2 ≤ (pairSupport ee).card),
        term ee ≤ ((p : ℝ) ^ 2)⁻¹ := by
      intro ee hee
      have hcard := (Finset.mem_filter.mp hee).2
      have hbeta := localBetaPrime_le_inv_sq c b N q hp hpW hlin hcL hLp hcard
      have hprod_le1 : ∏ i : Fin t, (if ee.1 i = 1 then (p : ℝ) ^ (-(z i).re) else 1) *
          (if ee.2 i = 1 then (p : ℝ) ^ (-(z' i).re) else 1) ≤ 1 := by
        refine Finset.prod_le_one₀ (fun i _ ↦ by split_ifs <;> positivity) (fun i _ ↦ ?_)
        have ha : (if ee.1 i = 1 then (p : ℝ) ^ (-(z i).re) else 1) ≤ 1 := by
          split_ifs
          · calc (p : ℝ) ^ (-(z i).re) ≤ (p : ℝ) ^ (0 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith [hz i])
              _ = 1 := Real.rpow_zero _
          · exact le_rfl
        have hb : (if ee.2 i = 1 then (p : ℝ) ^ (-(z' i).re) else 1) ≤ 1 := by
          split_ifs
          · calc (p : ℝ) ^ (-(z' i).re) ≤ (p : ℝ) ^ (0 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith [hz' i])
              _ = 1 := Real.rpow_zero _
          · exact le_rfl
        have hb_nn : 0 ≤ (if ee.2 i = 1 then (p : ℝ) ^ (-(z' i).re) else 1) := by
          split_ifs <;> positivity
        nlinarith
      calc term ee ≤ localBetaPrime c W b N q p (pairSupport ee) * 1 :=
            mul_le_mul_of_nonneg_left hprod_le1 (localBetaPrime_nonneg _ _ _ _ _ _ _)
        _ = localBetaPrime c W b N q p (pairSupport ee) := mul_one _
        _ ≤ ((p : ℝ) ^ 2)⁻¹ := hbeta
    calc ∑ ee ∈ Finset.univ.filter (fun ee ↦ 2 ≤ (pairSupport ee).card), term ee
        ≤ ∑ _ee ∈ Finset.univ.filter (fun ee ↦ 2 ≤ (pairSupport ee).card),
            ((p : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum hterm_le
      _ = ((Finset.univ.filter (fun ee ↦ 2 ≤ (pairSupport ee).card)).card : ℝ) *
            ((p : ℝ) ^ 2)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 : ℝ) ^ t * ((p : ℝ) ^ 2)⁻¹ := by
          have hle :
              (Finset.univ.filter (fun ee : (Fin t → Fin 2) × (Fin t → Fin 2) ↦
                2 ≤ (pairSupport ee).card)).card ≤ 4 ^ t := by
            rw [← card_fin2_pairs t]; exact Finset.card_filter_le _ _
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity)
  set x : ℝ := (p : ℝ) ^ (-(1 + σ))
  set y : ℝ := (4 : ℝ) ^ t * ((p : ℝ) ^ 2)⁻¹
  have hx_nn : 0 ≤ x := by positivity
  have hx_lt1 : x < 1 := rpow_neg_one_add_lt_one hp.one_lt hσ
  have h1mx_pos : 0 < 1 - x := sub_pos.mpr hx_lt1
  have hbern : 1 + (3 * t : ℕ) * x ≤ (1 + x) ^ (3 * t) :=
    one_add_mul_le_pow (by linarith) (3 * t)
  have h1px_ge1 : (1 : ℝ) ≤ (1 + x) ^ (3 * t) := one_le_pow₀ (by linarith)
  have hinv : 1 + x ≤ (1 - x)⁻¹ := by
    rw [← one_div, le_div_iff₀ h1mx_pos]; nlinarith
  have hy_exp : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hstep_alg : 1 + 3 * (t : ℝ) * x + y ≤ (1 + x) ^ (3 * t) * (1 + y) := by
    have hcast : ((3 * t : ℕ) : ℝ) = 3 * (t : ℝ) := by push_cast; ring
    rw [hcast] at hbern
    nlinarith [show 0 ≤ y by positivity]
  calc (∑ ee ∈ Finset.univ.filter (fun ee ↦ (pairSupport ee).card = 0), term ee) +
        (∑ ee ∈ Finset.univ.filter (fun ee ↦ (pairSupport ee).card = 1), term ee) +
        (∑ ee ∈ Finset.univ.filter (fun ee ↦ 2 ≤ (pairSupport ee).card), term ee)
      ≤ 1 + 3 * (t : ℝ) * x + y := by linarith
    _ ≤ (1 + x) ^ (3 * t) * (1 + y) := hstep_alg
    _ ≤ (1 - x)⁻¹ ^ (3 * t) * Real.exp y :=
        mul_le_mul (pow_le_pow_left₀ (by linarith) hinv _) hy_exp (by positivity) (by positivity)

private lemma localEulerFactor_sub_linear_le {D t L : ℕ} (c : Fin t → Fin D → ℤ) {W : ℕ}
    (b N : ℕ) (q : Fin t → ℤ) {p : ℕ} (hp : p.Prime) (hpW : ¬ p ∣ W)
    (hnz : ∀ i, ∃ a, c i a ≠ 0)
    (hlin : ∀ i j, i ≠ j → ∃ a b, c i a * c j b ≠ c i b * c j a)
    (hcL : ∀ r a, |c r a| ≤ L) (hLp : 2 * L ^ 2 < p)
    {z z' : Fin t → ℂ} (hz : ∀ i, 0 < (z i).re) (hz' : ∀ i, 0 < (z' i).re) :
    ‖localEulerFactor c W b N q p z z' -
        (1 + ∑ i : Fin t, (-(p : ℂ) ^ (-(1 + z i)) - (p : ℂ) ^ (-(1 + z' i)) +
          (p : ℂ) ^ (-(1 + z i + z' i))))‖ ≤
      (4 : ℝ) ^ t * ((p : ℝ) ^ 2)⁻¹ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  let term : (Fin t → Fin 2) × (Fin t → Fin 2) → ℂ := fun ee ↦
    (localBetaPrime c W b N q p (pairSupport ee) : ℂ) *
      ∏ i : Fin t, (if ee.1 i = 1 then -((p : ℂ) ^ (-z i)) else 1) *
        (if ee.2 i = 1 then -((p : ℂ) ^ (-z' i)) else 1)
  have hsplit : localEulerFactor c W b N q p z z' =
      (∑ ee ∈ Finset.univ.filter (fun ee ↦ (pairSupport ee).card = 0), term ee) +
      (∑ ee ∈ Finset.univ.filter (fun ee ↦ (pairSupport ee).card = 1), term ee) +
      (∑ ee ∈ Finset.univ.filter (fun ee ↦ 2 ≤ (pairSupport ee).card), term ee) := by
    rw [localEulerFactor_def]
    exact sum_fin2_pairs_split term
  have h0 : ∑ ee ∈ Finset.univ.filter (fun ee ↦ (pairSupport ee).card = 0), term ee = 1 := by
    rw [filter_pairSupport_card_zero, Finset.sum_singleton]
    have hS0 :
        pairSupport (fun _ : Fin t ↦ (0 : Fin 2), fun _ : Fin t ↦ (0 : Fin 2)) = ∅ := by
      simp [pairSupport]
    simp [term, hS0, localBetaPrime_empty c W b N q hp.ne_zero]
  have h1 : ∑ ee ∈ Finset.univ.filter (fun ee ↦ (pairSupport ee).card = 1), term ee =
      ∑ i : Fin t, (-(p : ℂ) ^ (-(1 + z i)) - (p : ℂ) ^ (-(1 + z' i)) +
        (p : ℂ) ^ (-(1 + z i + z' i))) := by
    rw [sum_filter_pairSupport_card_one]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hLp' : L < p := by
      obtain ⟨a, ha⟩ := hnz i
      have h1L : (1 : ℤ) ≤ L := le_trans (Int.one_le_abs ha) (hcL i a)
      have h1L' : 1 ≤ L := by omega
      nlinarith
    have hbeta : localBetaPrime c W b N q p {i} = (p : ℝ)⁻¹ :=
      localBetaPrime_singleton c b N q hp hpW i (hnz i) (hcL i) hLp'
    let ind : Fin 2 → Fin t → Fin 2 := fun v j ↦ if j = i then v else 0
    have hfilt_i : Finset.univ.filter (fun ee ↦ pairSupport ee = {i}) =
        {(ind 1, ind 0), (ind 0, ind 1), (ind 1, ind 1)} := by
      simpa [ind] using filter_pairSupport_eq_singleton i
    have hne12 : (ind 1, ind 0) ≠ (ind 0, ind 1) := by
      intro h; have := congrFun (congrArg Prod.fst h) i; simp [ind] at this
    have hne13 : (ind 1, ind 0) ≠ (ind 1, ind 1) := by
      intro h; have := congrFun (congrArg Prod.snd h) i; simp [ind] at this
    have hne23 : (ind 0, ind 1) ≠ (ind 1, ind 1) := by
      intro h; have := congrFun (congrArg Prod.fst h) i; simp [ind] at this
    rw [hfilt_i, Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]),
      Finset.sum_singleton]
    have heval : ∀ u v : Fin 2, (u = 1 ∨ v = 1) →
        term (ind u, ind v) = ((p : ℂ)⁻¹) *
          ((if u = 1 then -((p : ℂ) ^ (-z i)) else 1) *
            (if v = 1 then -((p : ℂ) ^ (-z' i)) else 1)) := by
      intro u v huv
      have hS : pairSupport (ind u, ind v) = {i} := by
        ext j; simp only [pairSupport, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, ind]
        by_cases hj : j = i <;> simp [hj, huv]
      simp only [term, hS, hbeta, Complex.ofReal_inv, Complex.ofReal_natCast]
      congr 1
      rw [Finset.prod_eq_single i]
      · simp [ind]
      · intro j _ hji; simp [ind, hji]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [heval 1 0 (Or.inl rfl), heval 0 1 (Or.inr rfl), heval 1 1 (Or.inl rfl)]
    simp only [↓reduceIte, zero_ne_one, mul_one, one_mul, neg_mul_neg]
    have hpa : (p : ℂ)⁻¹ * (p : ℂ) ^ (-z i) = (p : ℂ) ^ (-(1 + z i)) := by
      rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hp_ne]; congr 1; ring
    have hpb : (p : ℂ)⁻¹ * (p : ℂ) ^ (-z' i) = (p : ℂ) ^ (-(1 + z' i)) := by
      rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hp_ne]; congr 1; ring
    have hpc : (p : ℂ)⁻¹ * ((p : ℂ) ^ (-z i) * (p : ℂ) ^ (-z' i)) =
        (p : ℂ) ^ (-(1 + z i + z' i)) := by
      rw [← Complex.cpow_add _ _ hp_ne, ← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hp_ne]
      congr 1; ring
    rw [mul_neg, mul_neg, hpa, hpb, hpc]; ring
  rw [hsplit, h0, h1, add_sub_cancel_left]
  calc ‖∑ ee ∈ Finset.univ.filter (fun ee ↦ 2 ≤ (pairSupport ee).card), term ee‖
      ≤ ∑ ee ∈ Finset.univ.filter (fun ee ↦ 2 ≤ (pairSupport ee).card), ‖term ee‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _ee ∈ Finset.univ.filter (fun ee ↦ 2 ≤ (pairSupport ee).card),
          ((p : ℝ) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum fun ee hee ↦ ?_
        have hcard := (Finset.mem_filter.mp hee).2
        have hbeta := localBetaPrime_le_inv_sq c b N q hp hpW hlin hcL hLp hcard
        simp only [term, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (localBetaPrime_nonneg _ _ _ _ _ _ _), norm_prod]
        have hprod_le1 : ∏ i : Fin t,
            ‖if ee.1 i = 1 then -((p : ℂ) ^ (-z i)) else 1‖ *
              ‖if ee.2 i = 1 then -((p : ℂ) ^ (-z' i)) else 1‖ ≤ 1 := by
          refine Finset.prod_le_one₀ (fun _ _ ↦ by positivity) (fun i _ ↦ ?_)
          have hle1 : ∀ (u : Fin 2) (w : ℂ), 0 < w.re →
              ‖(if u = 1 then -((p : ℂ) ^ (-w)) else 1)‖ ≤ 1 := by
            intro u w hw
            split_ifs
            · rw [norm_neg, ← Complex.ofReal_natCast,
                Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.neg_re]
              calc (p : ℝ) ^ (-w.re) ≤ (p : ℝ) ^ (0 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
                _ = 1 := Real.rpow_zero _
            · simp
          have ha := hle1 (ee.1 i) (z i) (hz i)
          have hb := hle1 (ee.2 i) (z' i) (hz' i)
          nlinarith [norm_nonneg (if ee.1 i = 1 then -((p : ℂ) ^ (-z i)) else 1),
            norm_nonneg (if ee.2 i = 1 then -((p : ℂ) ^ (-z' i)) else 1)]
        calc localBetaPrime c W b N q p (pairSupport ee) * _
            ≤ localBetaPrime c W b N q p (pairSupport ee) * 1 :=
              mul_le_mul_of_nonneg_left hprod_le1 (localBetaPrime_nonneg _ _ _ _ _ _ _)
          _ = localBetaPrime c W b N q p (pairSupport ee) := mul_one _
          _ ≤ ((p : ℝ) ^ 2)⁻¹ := hbeta
    _ = ((Finset.univ.filter (fun ee ↦ 2 ≤ (pairSupport ee).card)).card : ℝ) *
          ((p : ℝ) ^ 2)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 : ℝ) ^ t * ((p : ℝ) ^ 2)⁻¹ := by
        have hle :
            (Finset.univ.filter (fun ee : (Fin t → Fin 2) × (Fin t → Fin 2) ↦
              2 ≤ (pairSupport ee).card)).card ≤ 4 ^ t := by
          rw [← card_fin2_pairs t]; exact Finset.card_filter_le _ _
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity)

private lemma norm_localEulerFactor_div_zetaProd_sub_one_le {D t L : ℕ}
    (c : Fin t → Fin D → ℤ) {W : ℕ} (b N : ℕ) (q : Fin t → ℤ) {p : ℕ} (hp : p.Prime)
    (hpW : ¬ p ∣ W) (hnz : ∀ i, ∃ a, c i a ≠ 0)
    (hlin : ∀ i j, i ≠ j → ∃ a b, c i a * c j b ≠ c i b * c j a)
    (hcL : ∀ r a, |c r a| ≤ L) (hLp : 2 * L ^ 2 < p)
    {z z' : Fin t → ℂ} (hz : ∀ i, 0 < (z i).re) (hz' : ∀ i, 0 < (z' i).re) :
    ‖localEulerFactor c W b N q p z z' /
        (∏ i : Fin t, zetaLocalFactor p (z i) (z' i)) - 1‖ ≤
      10 * ((t : ℝ) + 1) * (30 : ℝ) ^ t * ((p : ℝ) ^ 2)⁻¹ := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  let α : Fin t → ℂ := fun i ↦
    -(p : ℂ) ^ (-(1 + z i)) - (p : ℂ) ^ (-(1 + z' i)) + (p : ℂ) ^ (-(1 + z i + z' i))
  have hα_le : ∀ i, ‖α i‖ ≤ 3 * (p : ℝ)⁻¹ := by
    intro i
    have h1 := norm_natCast_cpow_neg_one_add_le hp2 (hz i)
    have h2 := norm_natCast_cpow_neg_one_add_le hp2 (hz' i)
    have h12 : 0 < (z i + z' i).re := by simp; linarith [hz i, hz' i]
    have h3 : ‖(p : ℂ) ^ (-(1 + z i + z' i))‖ ≤ (p : ℝ)⁻¹ := by
      simpa [add_assoc] using norm_natCast_cpow_neg_one_add_le hp2 h12
    calc ‖α i‖ ≤ ‖-(p : ℂ) ^ (-(1 + z i)) - (p : ℂ) ^ (-(1 + z' i))‖ +
            ‖(p : ℂ) ^ (-(1 + z i + z' i))‖ := norm_add_le _ _
      _ ≤ ‖-(p : ℂ) ^ (-(1 + z i))‖ + ‖(p : ℂ) ^ (-(1 + z' i))‖ +
            ‖(p : ℂ) ^ (-(1 + z i + z' i))‖ := by
          linarith [norm_sub_le (-(p : ℂ) ^ (-(1 + z i))) ((p : ℂ) ^ (-(1 + z' i)))]
      _ ≤ 3 * (p : ℝ)⁻¹ := by rw [norm_neg]; linarith
  have hE_lin : ‖localEulerFactor c W b N q p z z' - (1 + ∑ i : Fin t, α i)‖ ≤
      (4 : ℝ) ^ t * ((p : ℝ) ^ 2)⁻¹ :=
    localEulerFactor_sub_linear_le c b N q hp hpW hnz hlin hcL hLp hz hz'
  have hprod_lin : ‖(∏ i : Fin t, (1 + α i)) - (1 + ∑ i : Fin t, α i)‖ ≤
      (4 : ℝ) ^ t * ((p : ℝ) ^ 2)⁻¹ := by
    have hexp : ∏ i : Fin t, (1 + α i) =
        ∑ s ∈ (Finset.univ : Finset (Fin t)).powerset, ∏ i ∈ s, α i := by
      simpa [add_comm] using Finset.prod_add α (fun _ : Fin t ↦ (1 : ℂ)) Finset.univ
    have hsplit : (∑ s ∈ (Finset.univ : Finset (Fin t)).powerset, ∏ i ∈ s, α i) =
        1 + (∑ i : Fin t, α i) +
        ∑ s ∈ (Finset.univ : Finset (Fin t)).powerset.filter (fun s ↦ 2 ≤ s.card),
          ∏ i ∈ s, α i := by
      have hA := (Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset (Fin t)).powerset (fun s ↦ s.card = 0)
        (fun s ↦ ∏ i ∈ s, α i)).symm
      have hB := (Finset.sum_filter_add_sum_filter_not
        ((Finset.univ : Finset (Fin t)).powerset.filter (fun s ↦ ¬ s.card = 0))
        (fun s ↦ s.card = 1) (fun s ↦ ∏ i ∈ s, α i)).symm
      rw [hA, hB, ← add_assoc]
      have hS0 : ((Finset.univ : Finset (Fin t)).powerset.filter (fun s ↦ s.card = 0)) =
          {∅} := by
        ext s; simp [Finset.card_eq_zero]
      have hS1 : (((Finset.univ : Finset (Fin t)).powerset.filter (fun s ↦ ¬ s.card = 0)).filter
          (fun s ↦ s.card = 1)) = (Finset.univ : Finset (Fin t)).image (fun i ↦ {i}) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
          Finset.mem_image, Finset.card_eq_one]
        constructor
        · rintro ⟨_, i, rfl⟩; exact ⟨i, Finset.mem_univ i, rfl⟩
        · rintro ⟨i, _, rfl⟩; exact ⟨by simp, i, rfl⟩
      have hS2 : (((Finset.univ : Finset (Fin t)).powerset.filter (fun s ↦ ¬ s.card = 0)).filter
          (fun s ↦ ¬ s.card = 1)) =
          (Finset.univ : Finset (Fin t)).powerset.filter (fun s ↦ 2 ≤ s.card) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
        omega
      rw [hS0, Finset.sum_singleton, Finset.prod_empty, hS1,
        Finset.sum_image (fun i _ j _ h ↦ Finset.singleton_injective h), hS2]
      simp
    rw [hexp, hsplit, add_sub_cancel_left]
    calc ‖∑ s ∈ (Finset.univ : Finset (Fin t)).powerset.filter (fun s ↦ 2 ≤ s.card),
            ∏ i ∈ s, α i‖
        ≤ ∑ s ∈ (Finset.univ : Finset (Fin t)).powerset.filter (fun s ↦ 2 ≤ s.card),
            ‖∏ i ∈ s, α i‖ := norm_sum_le _ _
      _ ≤ ∑ s ∈ (Finset.univ : Finset (Fin t)).powerset.filter (fun s ↦ 2 ≤ s.card),
            (3 : ℝ) ^ s.card * ((p : ℝ) ^ 2)⁻¹ := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          have hcard := (Finset.mem_filter.mp hs).2
          rw [norm_prod]
          calc ∏ i ∈ s, ‖α i‖ ≤ ∏ _i ∈ s, (3 * (p : ℝ)⁻¹) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hα_le i)
            _ = (3 : ℝ) ^ s.card * ((p : ℝ) ^ s.card)⁻¹ := by
                rw [Finset.prod_const, mul_pow, inv_pow]
            _ ≤ (3 : ℝ) ^ s.card * ((p : ℝ) ^ 2)⁻¹ := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact inv_anti₀ (by positivity)
                  (pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) hcard)
      _ ≤ ∑ s ∈ (Finset.univ : Finset (Fin t)).powerset,
            (3 : ℝ) ^ s.card * ((p : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
            positivity
      _ = (∑ s ∈ (Finset.univ : Finset (Fin t)).powerset, (3 : ℝ) ^ s.card) *
            ((p : ℝ) ^ 2)⁻¹ := (Finset.sum_mul _ _ _).symm
      _ = (4 : ℝ) ^ t * ((p : ℝ) ^ 2)⁻¹ := by
          congr 1
          have hbin := Finset.prod_add (fun _ : Fin t ↦ (3 : ℝ)) (fun _ : Fin t ↦ (1 : ℝ))
            Finset.univ
          simpa [show (3 : ℝ) + 1 = 4 by norm_num] using hbin.symm
  have hinv_p : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hp2)
  have hzeta_le5 : ∀ i, ‖zetaLocalFactor p (z i) (z' i)‖ ≤ 5 := by
    intro i
    have ha := norm_natCast_cpow_neg_one_add_le hp2 (hz i)
    have hb := norm_natCast_cpow_neg_one_add_le hp2 (hz' i)
    have h12 : 0 < (z i + z' i).re := by simp; linarith [hz i, hz' i]
    have hden : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - (p : ℂ) ^ (-(1 + z i + z' i))‖ := by
      simpa [add_assoc] using norm_one_sub_natCast_cpow_ge_half hp2 h12
    have hnum1 : ‖(1 : ℂ) - (p : ℂ) ^ (-(1 + z i))‖ ≤ 3 / 2 := by
      have := norm_sub_le (1 : ℂ) ((p : ℂ) ^ (-(1 + z i)))
      simp only [norm_one] at this; linarith
    have hnum2 : ‖(1 : ℂ) - (p : ℂ) ^ (-(1 + z' i))‖ ≤ 3 / 2 := by
      have := norm_sub_le (1 : ℂ) ((p : ℂ) ^ (-(1 + z' i)))
      simp only [norm_one] at this; linarith
    unfold zetaLocalFactor; rw [norm_div, norm_mul]
    calc _ ≤ ((3 / 2) * (3 / 2)) / (1 / 2) :=
          div_le_div₀ (by positivity)
            (mul_le_mul hnum1 hnum2 (norm_nonneg _) (by positivity)) (by norm_num) hden
      _ ≤ 5 := by norm_num
  have hone_α_le5 : ∀ i, ‖1 + α i‖ ≤ 5 := fun i ↦ by
    have := norm_add_le (1 : ℂ) (α i); simp only [norm_one] at this; linarith [hα_le i]
  have hzeta_prod_diff :
      ‖(∏ i : Fin t, zetaLocalFactor p (z i) (z' i)) - (∏ i : Fin t, (1 + α i))‖ ≤
        8 * (t : ℝ) * (5 : ℝ) ^ t * ((p : ℝ) ^ 2)⁻¹ := by
    have h1 := norm_prod_sub_prod_le Finset.univ (fun i ↦ zetaLocalFactor p (z i) (z' i))
      (fun i ↦ 1 + α i) 5 (by norm_num) (fun i _ ↦ hzeta_le5 i) (fun i _ ↦ hone_α_le5 i)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have hsum : ∑ i : Fin t, ‖zetaLocalFactor p (z i) (z' i) - (1 + α i)‖ ≤
        (t : ℝ) * (8 * ((p : ℝ) ^ 2)⁻¹) := by
      calc ∑ i : Fin t, ‖zetaLocalFactor p (z i) (z' i) - (1 + α i)‖
          ≤ ∑ _i : Fin t, 8 * ((p : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum fun i _ ↦ by
            have h := norm_zetaLocalFactor_sub_one_add_alpha_le hp2 (hz i) (hz' i)
            convert h using 2; simp only [α]; ring
        _ = (t : ℝ) * (8 * ((p : ℝ) ^ 2)⁻¹) := by simp
    calc _ ≤ (5 : ℝ) ^ t * ((t : ℝ) * (8 * ((p : ℝ) ^ 2)⁻¹)) :=
          le_trans h1 (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ = 8 * (t : ℝ) * (5 : ℝ) ^ t * ((p : ℝ) ^ 2)⁻¹ := by ring
  have hEZ : ‖localEulerFactor c W b N q p z z' -
      ∏ i : Fin t, zetaLocalFactor p (z i) (z' i)‖ ≤
      10 * ((t : ℝ) + 1) * (5 : ℝ) ^ t * ((p : ℝ) ^ 2)⁻¹ := by
    have h45 : (4 : ℝ) ^ t ≤ (5 : ℝ) ^ t := pow_le_pow_left₀ (by norm_num) (by norm_num) t
    have htri1 := norm_sub_le (localEulerFactor c W b N q p z z' - (1 + ∑ i : Fin t, α i))
      ((∏ i : Fin t, (1 + α i)) - (1 + ∑ i : Fin t, α i))
    have htri2 := norm_sub_le (localEulerFactor c W b N q p z z' - (∏ i : Fin t, (1 + α i)))
      ((∏ i : Fin t, zetaLocalFactor p (z i) (z' i)) - (∏ i : Fin t, (1 + α i)))
    have hsub1 : (localEulerFactor c W b N q p z z' - (1 + ∑ i : Fin t, α i)) -
        ((∏ i : Fin t, (1 + α i)) - (1 + ∑ i : Fin t, α i)) =
        localEulerFactor c W b N q p z z' - (∏ i : Fin t, (1 + α i)) := by ring
    have hsub2 : (localEulerFactor c W b N q p z z' - (∏ i : Fin t, (1 + α i))) -
        ((∏ i : Fin t, zetaLocalFactor p (z i) (z' i)) - (∏ i : Fin t, (1 + α i))) =
        localEulerFactor c W b N q p z z' - ∏ i : Fin t, zetaLocalFactor p (z i) (z' i) := by
      ring
    rw [hsub1] at htri1
    rw [hsub2] at htri2
    have hcomb : ‖localEulerFactor c W b N q p z z' -
        ∏ i : Fin t, zetaLocalFactor p (z i) (z' i)‖ ≤
        (2 * (4 : ℝ) ^ t + 8 * (t : ℝ) * (5 : ℝ) ^ t) * ((p : ℝ) ^ 2)⁻¹ := by linarith
    calc _ ≤ (2 * (5 : ℝ) ^ t + 8 * (t : ℝ) * (5 : ℝ) ^ t) * ((p : ℝ) ^ 2)⁻¹ := by
          refine le_trans hcomb (mul_le_mul_of_nonneg_right ?_ (by positivity))
          linarith
      _ ≤ 10 * ((t : ℝ) + 1) * (5 : ℝ) ^ t * ((p : ℝ) ^ 2)⁻¹ := by
          have hnn : 0 ≤ (5 : ℝ) ^ t * ((p : ℝ) ^ 2)⁻¹ := by positivity
          nlinarith
  have hZ_ge : ((6 : ℝ) ^ t)⁻¹ ≤ ‖∏ i : Fin t, zetaLocalFactor p (z i) (z' i)‖ := by
    rw [norm_prod]
    have h16 : ∀ i : Fin t, (1 / 6 : ℝ) ≤ ‖zetaLocalFactor p (z i) (z' i)‖ := by
      intro i
      have hd1 := norm_one_sub_natCast_cpow_ge_half hp2 (hz i)
      have hd2 := norm_one_sub_natCast_cpow_ge_half hp2 (hz' i)
      have h12 : 0 < (z i + z' i).re := by simp; linarith [hz i, hz' i]
      have hc : ‖(p : ℂ) ^ (-(1 + z i + z' i))‖ ≤ (p : ℝ)⁻¹ := by
        simpa [add_assoc] using norm_natCast_cpow_neg_one_add_le hp2 h12
      have hden_le : ‖(1 : ℂ) - (p : ℂ) ^ (-(1 + z i + z' i))‖ ≤ 3 / 2 := by
        have := norm_sub_le (1 : ℂ) ((p : ℂ) ^ (-(1 + z i + z' i)))
        simp only [norm_one] at this; linarith
      have hden_pos : 0 < ‖(1 : ℂ) - (p : ℂ) ^ (-(1 + z i + z' i))‖ := by
        have h := norm_one_sub_natCast_cpow_ge_half hp2 h12
        simpa [add_assoc] using lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) h
      unfold zetaLocalFactor; rw [norm_div, norm_mul]
      calc (1 / 6 : ℝ) = ((1 / 2) * (1 / 2)) / (3 / 2) := by norm_num
        _ ≤ (‖(1 : ℂ) - (p : ℂ) ^ (-(1 + z i))‖ *
              ‖(1 : ℂ) - (p : ℂ) ^ (-(1 + z' i))‖) /
              ‖(1 : ℂ) - (p : ℂ) ^ (-(1 + z i + z' i))‖ :=
          div_le_div₀ (by positivity) (mul_le_mul hd1 hd2 (by norm_num) (norm_nonneg _))
            hden_pos hden_le
    calc ((6 : ℝ) ^ t)⁻¹ = ∏ _i : Fin t, (1 / 6 : ℝ) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div, inv_pow]
      _ ≤ ∏ i : Fin t, ‖zetaLocalFactor p (z i) (z' i)‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun i _ ↦ h16 i
  have hZ_ne : (∏ i : Fin t, zetaLocalFactor p (z i) (z' i)) ≠ 0 := by
    intro h; rw [h, norm_zero] at hZ_ge
    have : (0 : ℝ) < ((6 : ℝ) ^ t)⁻¹ := by positivity
    linarith
  have hdiv_eq : localEulerFactor c W b N q p z z' /
      (∏ i : Fin t, zetaLocalFactor p (z i) (z' i)) - 1 =
      (localEulerFactor c W b N q p z z' - ∏ i : Fin t, zetaLocalFactor p (z i) (z' i)) /
        (∏ i : Fin t, zetaLocalFactor p (z i) (z' i)) := by
    field_simp [hZ_ne]
  rw [hdiv_eq, norm_div]
  calc _ ≤ (10 * ((t : ℝ) + 1) * (5 : ℝ) ^ t * ((p : ℝ) ^ 2)⁻¹) / ((6 : ℝ) ^ t)⁻¹ :=
        div_le_div₀ (by positivity) hEZ (by positivity) hZ_ge
    _ = 10 * ((t : ℝ) + 1) * ((6 : ℝ) * 5) ^ t * ((p : ℝ) ^ 2)⁻¹ := by
        rw [div_inv_eq_mul, mul_pow]; ring
    _ = 10 * ((t : ℝ) + 1) * (30 : ℝ) ^ t * ((p : ℝ) ^ 2)⁻¹ := by norm_num

private lemma totient_div_eq_prod_complex {W : ℕ} (hW : W ≠ 0) :
    (((W.totient : ℝ) / (W : ℝ) : ℝ) : ℂ) =
      ∏ p ∈ W.primeFactors, (1 - (p : ℂ)⁻¹) := by
  have hQ := Nat.totient_eq_mul_prod_factors W
  have hC := congrArg (Rat.castHom ℂ) hQ
  simp only [map_mul, map_natCast, map_prod, map_sub, map_one, map_inv₀] at hC
  have hW_ne : (W : ℂ) ≠ 0 := by exact_mod_cast hW
  push_cast
  rw [div_eq_iff hW_ne, mul_comm, hC]

private lemma norm_prod_inv_one_sub_le {σ : ℝ} (hσ : 0 < σ) (K : ℕ) :
    ∏ p ∈ Nat.primesBelow K, (1 - (p : ℝ) ^ (-(1 + σ)))⁻¹ ≤ 1 + σ + σ⁻¹ := by
  have hge1 : ∀ n, ∀ p ∈ Nat.primesBelow n, 1 ≤ (1 - (p : ℝ) ^ (-(1 + σ)))⁻¹ := by
    intro n p hp
    have hpr := Nat.prime_of_mem_primesBelow hp
    have hlt1 := rpow_neg_one_add_lt_one hpr.one_lt hσ
    have hpos : 0 < 1 - (p : ℝ) ^ (-(1 + σ)) := sub_pos.mpr hlt1
    have hle1 : 1 - (p : ℝ) ^ (-(1 + σ)) ≤ 1 := by
      have : 0 ≤ (p : ℝ) ^ (-(1 + σ)) := by positivity
      linarith
    exact (one_le_inv₀ hpos).mpr hle1
  have hmono : ∀ n ≥ K,
      ∏ p ∈ Nat.primesBelow K, (1 - (p : ℝ) ^ (-(1 + σ)))⁻¹ ≤
        ∏ p ∈ Nat.primesBelow n, (1 - (p : ℝ) ^ (-(1 + σ)))⁻¹ := by
    intro n hn
    have hsub : Nat.primesBelow K ⊆ Nat.primesBelow n := Nat.primesBelow_mono hn
    rw [← Finset.prod_sdiff hsub]
    have h1 : 1 ≤ ∏ p ∈ Nat.primesBelow n \ Nat.primesBelow K,
        (1 - (p : ℝ) ^ (-(1 + σ)))⁻¹ := by
      simpa using Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one)
        (fun p hp ↦ hge1 n p (Finset.mem_sdiff.mp hp).1)
    have h2 : 0 ≤ ∏ p ∈ Nat.primesBelow K, (1 - (p : ℝ) ^ (-(1 + σ)))⁻¹ :=
      Finset.prod_nonneg fun p hp ↦ zero_le_one.trans (hge1 K p hp)
    nlinarith
  have hre : 1 < (1 + (σ : ℂ)).re := by simp [hσ]
  have htend_C := riemannZeta_eulerProduct hre
  have htend_R : Tendsto (fun n ↦ ∏ p ∈ Nat.primesBelow n, (1 - (p : ℝ) ^ (-(1 + σ)))⁻¹)
      atTop (𝓝 ‖riemannZeta (1 + (σ : ℂ))‖) := by
    refine htend_C.norm.congr fun n ↦ ?_
    rw [norm_prod]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpr := Nat.prime_of_mem_primesBelow hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    have hexp : -(1 + (σ : ℂ)) = ((-(1 + σ) : ℝ) : ℂ) := by push_cast; rfl
    have hcpow : (p : ℂ) ^ (-(1 + (σ : ℂ))) = ((p : ℝ) ^ (-(1 + σ)) : ℝ) := by
      rw [← Complex.ofReal_natCast, hexp, ← Complex.ofReal_cpow hp_pos.le]
    rw [hcpow, norm_inv]
    have hlt1 := rpow_neg_one_add_lt_one hpr.one_lt hσ
    have hsub_C : (1 : ℂ) - ((p : ℝ) ^ (-(1 + σ)) : ℝ) =
        ((1 - (p : ℝ) ^ (-(1 + σ)) : ℝ) : ℂ) := by push_cast; rfl
    rw [hsub_C, Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hlt1).le]
  have hle_zeta : ∏ p ∈ Nat.primesBelow K, (1 - (p : ℝ) ^ (-(1 + σ)))⁻¹ ≤
      ‖riemannZeta (1 + (σ : ℂ))‖ :=
    ge_of_tendsto htend_R (eventually_atTop.mpr ⟨K, hmono⟩)
  have hzeta_le : ‖riemannZeta (1 + (σ : ℂ))‖ ≤ 1 + σ + σ⁻¹ := by
    have h1 := norm_riemannZeta_one_add_sub_inv_le (s := (σ : ℂ)) (by simpa using hσ)
    have hnorm1σ : ‖(1 : ℂ) + (σ : ℂ)‖ = 1 + σ := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    rw [hnorm1σ] at h1
    have htri := norm_sub_norm_le (riemannZeta (1 + (σ : ℂ))) ((σ : ℂ)⁻¹)
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hσ.le] at htri
    linarith
  exact le_trans hle_zeta hzeta_le

private lemma tendsto_finset_prod_complex {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℂ) (g : ι → ℂ) (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun K ↦ ∏ i ∈ s, f i K) atTop (𝓝 (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha := hf a (Finset.mem_insert_self a s)
    have hs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.prod_insert has] using ha.mul hs

/-! ### Section 2: Main Analytic Theorems for `sieveDirichletSum` -/

/-- Uniform bound on finite partial sums of `‖sieveDirichletTerm‖` over primes `< K`. -/
private lemma sum_norm_sqfree_primesBelow_le {D t L : ℕ} (c : Fin t → Fin D → ℤ)
    {W b w : ℕ} (N : ℕ) (q : Fin t → ℤ) (hw : 2 * L ^ 2 ≤ w)
    (hW_dvd : ∀ p, p.Prime → p ≤ w → p ∣ W) (hbW : Nat.Coprime b W)
    (hnz : ∀ i, ∃ a, c i a ≠ 0)
    (hlin : ∀ i j, i ≠ j → ∃ a b, c i a * c j b ≠ c i b * c j a)
    (hcL : ∀ r a, |c r a| ≤ L) {σ : ℝ} (hσ : 0 < σ) {z z' : Fin t → ℂ}
    (hz : ∀ i, σ ≤ (z i).re) (hz' : ∀ i, σ ≤ (z' i).re) (K : ℕ) :
    ∑ dd ∈ sqfreePairFinset (Nat.primesBelow K) t,
        ‖sieveDirichletTerm c W b N q z z' dd‖ ≤
      (1 + σ + σ⁻¹) ^ (3 * t) * Real.exp ((4 : ℝ) ^ t) := by
  rw [sum_norm_sqfree_eq_prod c W b N q z z' (fun p hp ↦ Nat.prime_of_mem_primesBelow hp)]
  have hfac : ∀ p ∈ Nat.primesBelow K,
      (∑ e : Fin t → Fin 2, ∑ e' : Fin t → Fin 2,
        localBetaPrime c W b N q p
          (Finset.univ.filter fun i : Fin t ↦ e i = 1 ∨ e' i = 1) *
          ∏ i : Fin t, (if e i = 1 then (p : ℝ) ^ (-(z i).re) else 1) *
            (if e' i = 1 then (p : ℝ) ^ (-(z' i).re) else 1)) ≤
      (1 - (p : ℝ) ^ (-(1 + σ)))⁻¹ ^ (3 * t) *
        Real.exp ((4 : ℝ) ^ t * ((p : ℝ) ^ 2)⁻¹) := by
    intro p hp
    have hpr := Nat.prime_of_mem_primesBelow hp
    by_cases hpW : p ∣ W
    · have h1 : (∑ e : Fin t → Fin 2, ∑ e' : Fin t → Fin 2,
          localBetaPrime c W b N q p
            (Finset.univ.filter fun i : Fin t ↦ e i = 1 ∨ e' i = 1) *
            ∏ i : Fin t, (if e i = 1 then (p : ℝ) ^ (-(z i).re) else 1) *
              (if e' i = 1 then (p : ℝ) ^ (-(z' i).re) else 1)) = 1 := by
        rw [Finset.sum_eq_single (fun _ : Fin t ↦ (0 : Fin 2))]
        · rw [Finset.sum_eq_single (fun _ : Fin t ↦ (0 : Fin 2))]
          · simp [localBetaPrime_empty c W b N q hpr.ne_zero]
          · intro e' _ he'
            have hne : (Finset.univ.filter fun i : Fin t ↦
                (0 : Fin 2) = 1 ∨ e' i = 1).Nonempty := by
              have h : ∃ i, e' i ≠ 0 := by
                by_contra hall; push Not at hall; exact he' (funext hall)
              obtain ⟨i, hi⟩ := h
              exact ⟨i, Finset.mem_filter.mpr
                ⟨Finset.mem_univ i, Or.inr (fin2_eq_one_of_ne_zero hi)⟩⟩
            rw [localBetaPrime_of_dvd_W c N q hpr hpW hbW hne]
            simp
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro e _ he
          refine Finset.sum_eq_zero fun e' _ ↦ ?_
          have hne : (Finset.univ.filter fun i : Fin t ↦ e i = 1 ∨ e' i = 1).Nonempty := by
            have h : ∃ i, e i ≠ 0 := by
              by_contra hall; push Not at hall; exact he (funext hall)
            obtain ⟨i, hi⟩ := h
            exact ⟨i, Finset.mem_filter.mpr
              ⟨Finset.mem_univ i, Or.inl (fin2_eq_one_of_ne_zero hi)⟩⟩
          rw [localBetaPrime_of_dvd_W c N q hpr hpW hbW hne]
          simp
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h1]
      have hlt1 := rpow_neg_one_add_lt_one hpr.one_lt hσ
      have hpos : 0 < 1 - (p : ℝ) ^ (-(1 + σ)) := sub_pos.mpr hlt1
      have hge1 : 1 ≤ (1 - (p : ℝ) ^ (-(1 + σ)))⁻¹ :=
        (one_le_inv₀ hpos).mpr (by
          have : 0 ≤ (p : ℝ) ^ (-(1 + σ)) := by positivity
          linarith)
      have hpow1 : 1 ≤ (1 - (p : ℝ) ^ (-(1 + σ)))⁻¹ ^ (3 * t) := one_le_pow₀ hge1
      have hexp1 : 1 ≤ Real.exp ((4 : ℝ) ^ t * ((p : ℝ) ^ 2)⁻¹) :=
        Real.one_le_exp (by positivity)
      nlinarith
    · have hgt : w < p := by
        by_contra hle; exact hpW (hW_dvd p hpr (not_lt.mp hle))
      exact localNormFactor_le c b N q hpr hpW hnz hlin hcL (lt_of_le_of_lt hw hgt) hσ hz hz'
  calc ∏ p ∈ Nat.primesBelow K, _
      ≤ ∏ p ∈ Nat.primesBelow K,
          ((1 - (p : ℝ) ^ (-(1 + σ)))⁻¹ ^ (3 * t) *
            Real.exp ((4 : ℝ) ^ t * ((p : ℝ) ^ 2)⁻¹)) :=
        Finset.prod_le_prod₀
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (localBetaPrime_nonneg _ _ _ _ _ _ _)
              (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> positivity)) hfac
    _ = (∏ p ∈ Nat.primesBelow K, (1 - (p : ℝ) ^ (-(1 + σ)))⁻¹) ^ (3 * t) *
          Real.exp ((4 : ℝ) ^ t * ∑ p ∈ Nat.primesBelow K, ((p : ℝ) ^ 2)⁻¹) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow, ← Real.exp_sum, ← Finset.mul_sum]
    _ ≤ (1 + σ + σ⁻¹) ^ (3 * t) * Real.exp ((4 : ℝ) ^ t) := by
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        · refine pow_le_pow_left₀ (Finset.prod_nonneg fun p hp ↦ ?_)
            (norm_prod_inv_one_sub_le hσ K) _
          have hpr := Nat.prime_of_mem_primesBelow hp
          exact inv_nonneg.mpr (sub_pos.mpr (rpow_neg_one_add_lt_one hpr.one_lt hσ)).le
        · refine Real.exp_le_exp.mpr ?_
          have h1 := sum_inv_sq_primesBelow_le_one K
          have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ t := by positivity
          nlinarith

private lemma mem_sqfreePairFinset_of_mem_finset {t : ℕ}
    {s : Finset ((Fin t → ℕ) × (Fin t → ℕ))}
    {dd : (Fin t → ℕ) × (Fin t → ℕ)} {K : ℕ}
    (hdds : dd ∈ s) (hsq : ∀ i, Squarefree (dd.1 i) ∧ Squarefree (dd.2 i))
    (hK : 1 + s.sup (fun dd ↦ Finset.univ.sup fun i : Fin t ↦ max (dd.1 i) (dd.2 i)) ≤ K) :
    dd ∈ sqfreePairFinset (Nat.primesBelow K) t := by
  rw [mem_sqfreePairFinset_iff (fun p hp ↦ Nat.prime_of_mem_primesBelow hp)]
  refine ⟨hsq, fun i ↦ ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩⟩
  · refine Nat.mem_primesBelow.mpr ⟨?_, Nat.prime_of_mem_primeFactors hp⟩
    have h1 : p ≤ dd.1 i := Nat.le_of_mem_primeFactors hp
    have h2 : dd.1 i ≤ Finset.univ.sup fun j : Fin t ↦ max (dd.1 j) (dd.2 j) :=
      le_trans (le_max_left _ _)
        (Finset.le_sup (f := fun j : Fin t ↦ max (dd.1 j) (dd.2 j)) (Finset.mem_univ i))
    have h3 : Finset.univ.sup (fun j : Fin t ↦ max (dd.1 j) (dd.2 j)) ≤
        s.sup fun dd ↦ Finset.univ.sup fun j : Fin t ↦ max (dd.1 j) (dd.2 j) :=
      Finset.le_sup (f := fun dd ↦ Finset.univ.sup fun j : Fin t ↦ max (dd.1 j) (dd.2 j)) hdds
    omega
  · refine Nat.mem_primesBelow.mpr ⟨?_, Nat.prime_of_mem_primeFactors hp⟩
    have h1 : p ≤ dd.2 i := Nat.le_of_mem_primeFactors hp
    have h2 : dd.2 i ≤ Finset.univ.sup fun j : Fin t ↦ max (dd.1 j) (dd.2 j) :=
      le_trans (le_max_right _ _)
        (Finset.le_sup (f := fun j : Fin t ↦ max (dd.1 j) (dd.2 j)) (Finset.mem_univ i))
    have h3 : Finset.univ.sup (fun j : Fin t ↦ max (dd.1 j) (dd.2 j)) ≤
        s.sup fun dd ↦ Finset.univ.sup fun j : Fin t ↦ max (dd.1 j) (dd.2 j) :=
      Finset.le_sup (f := fun dd ↦ Finset.univ.sup fun j : Fin t ↦ max (dd.1 j) (dd.2 j)) hdds
    omega

private lemma sum_norm_le_sqfreePairFinset {D t : ℕ} (c : Fin t → Fin D → ℤ)
    (W b N : ℕ) (q : Fin t → ℤ) (z z' : Fin t → ℂ)
    (s : Finset ((Fin t → ℕ) × (Fin t → ℕ))) :
    ∑ dd ∈ s, ‖sieveDirichletTerm c W b N q z z' dd‖ ≤
      ∑ dd ∈ sqfreePairFinset
        (Nat.primesBelow
          (1 + s.sup fun dd ↦ Finset.univ.sup fun i : Fin t ↦ max (dd.1 i) (dd.2 i))) t,
        ‖sieveDirichletTerm c W b N q z z' dd‖ := by
  have hsplit : ∑ dd ∈ s, ‖sieveDirichletTerm c W b N q z z' dd‖ =
      ∑ dd ∈ s.filter (fun dd ↦ ∀ i, Squarefree (dd.1 i) ∧ Squarefree (dd.2 i)),
        ‖sieveDirichletTerm c W b N q z z' dd‖ := by
    rw [← Finset.sum_filter_add_sum_filter_not s
      (fun dd ↦ ∀ i, Squarefree (dd.1 i) ∧ Squarefree (dd.2 i))]
    have hzero :
        ∑ dd ∈ s.filter (fun dd ↦ ¬ ∀ i, Squarefree (dd.1 i) ∧ Squarefree (dd.2 i)),
          ‖sieveDirichletTerm c W b N q z z' dd‖ = 0 := by
      refine Finset.sum_eq_zero fun dd hdd ↦ ?_
      rw [sieveDirichletTerm_of_not_squarefree c W b N q z z' (Finset.mem_filter.mp hdd).2,
        norm_zero]
    rw [hzero, add_zero]
  rw [hsplit]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ norm_nonneg _
  intro dd hdd
  obtain ⟨hdds, hsq⟩ := Finset.mem_filter.mp hdd
  exact mem_sqfreePairFinset_of_mem_finset hdds hsq le_rfl

/-- Absolute summability of `sieveDirichletTerm` on the half-plane
`Re(z_i), Re(z'_i) ≥ σ > 0`. -/
theorem summable_norm_sieveDirichletTerm {D t L : ℕ} (c : Fin t → Fin D → ℤ)
    {W b w : ℕ} (N : ℕ) (q : Fin t → ℤ) (hw : 2 * L ^ 2 ≤ w)
    (hW_dvd : ∀ p, p.Prime → p ≤ w → p ∣ W) (hbW : Nat.Coprime b W)
    (hnz : ∀ i, ∃ a, c i a ≠ 0)
    (hlin : ∀ i j, i ≠ j → ∃ a b, c i a * c j b ≠ c i b * c j a)
    (hcL : ∀ r a, |c r a| ≤ L) {σ : ℝ} (hσ : 0 < σ) {z z' : Fin t → ℂ}
    (hz : ∀ i, σ ≤ (z i).re) (hz' : ∀ i, σ ≤ (z' i).re) :
    Summable fun dd ↦ ‖sieveDirichletTerm c W b N q z z' dd‖ := by
  refine summable_of_sum_le (fun _ ↦ norm_nonneg _)
    (c := (1 + σ + σ⁻¹) ^ (3 * t) * Real.exp ((4 : ℝ) ^ t)) fun s ↦ ?_
  exact le_trans (sum_norm_le_sqfreePairFinset c W b N q z z' s)
    (sum_norm_sqfree_primesBelow_le c N q hw hW_dvd hbW hnz hlin hcL hσ hz hz' _)

/-- Summability of `sieveDirichletTerm` on the half-plane `Re(z_i), Re(z'_i) ≥ σ > 0`. -/
theorem summable_sieveDirichletTerm {D t L : ℕ} (c : Fin t → Fin D → ℤ)
    {W b w : ℕ} (N : ℕ) (q : Fin t → ℤ) (hw : 2 * L ^ 2 ≤ w)
    (hW_dvd : ∀ p, p.Prime → p ≤ w → p ∣ W) (hbW : Nat.Coprime b W)
    (hnz : ∀ i, ∃ a, c i a ≠ 0)
    (hlin : ∀ i j, i ≠ j → ∃ a b, c i a * c j b ≠ c i b * c j a)
    (hcL : ∀ r a, |c r a| ≤ L) {σ : ℝ} (hσ : 0 < σ) {z z' : Fin t → ℂ}
    (hz : ∀ i, σ ≤ (z i).re) (hz' : ∀ i, σ ≤ (z' i).re) :
    Summable (sieveDirichletTerm c W b N q z z') :=
  (summable_norm_sieveDirichletTerm c N q hw hW_dvd hbW hnz hlin hcL hσ hz hz').of_norm

/-- Global polynomial-in-`σ⁻¹` upper bound for the absolute series
`∑' dd, ‖sieveDirichletTerm‖`. -/
theorem tsum_norm_sieveDirichletTerm_le {D t L : ℕ} (c : Fin t → Fin D → ℤ)
    {W b w : ℕ} (N : ℕ) (q : Fin t → ℤ) (hw : 2 * L ^ 2 ≤ w)
    (hW_dvd : ∀ p, p.Prime → p ≤ w → p ∣ W) (hbW : Nat.Coprime b W)
    (hnz : ∀ i, ∃ a, c i a ≠ 0)
    (hlin : ∀ i j, i ≠ j → ∃ a b, c i a * c j b ≠ c i b * c j a)
    (hcL : ∀ r a, |c r a| ≤ L) {σ : ℝ} (hσ : 0 < σ) {z z' : Fin t → ℂ}
    (hz : ∀ i, σ ≤ (z i).re) (hz' : ∀ i, σ ≤ (z' i).re) :
    ∑' dd, ‖sieveDirichletTerm c W b N q z z' dd‖ ≤
      (1 + σ + σ⁻¹) ^ (3 * t) * Real.exp ((4 : ℝ) ^ t) := by
  have hsum := summable_norm_sieveDirichletTerm c N q hw hW_dvd hbW hnz hlin hcL hσ hz hz'
  refine le_of_tendsto hsum.hasSum (eventually_atTop.mpr ⟨∅, fun s _ ↦ ?_⟩)
  exact le_trans (sum_norm_le_sqfreePairFinset c W b N q z z' s)
    (sum_norm_sqfree_primesBelow_le c N q hw hW_dvd hbW hnz hlin hcL hσ hz hz' _)

/-- Global polynomial-in-`σ⁻¹` upper bound for `‖sieveDirichletSum‖`. -/
theorem norm_sieveDirichletSum_le {D t L : ℕ} (c : Fin t → Fin D → ℤ)
    {W b w : ℕ} (N : ℕ) (q : Fin t → ℤ) (hw : 2 * L ^ 2 ≤ w)
    (hW_dvd : ∀ p, p.Prime → p ≤ w → p ∣ W) (hbW : Nat.Coprime b W)
    (hnz : ∀ i, ∃ a, c i a ≠ 0)
    (hlin : ∀ i j, i ≠ j → ∃ a b, c i a * c j b ≠ c i b * c j a)
    (hcL : ∀ r a, |c r a| ≤ L) {σ : ℝ} (hσ : 0 < σ) {z z' : Fin t → ℂ}
    (hz : ∀ i, σ ≤ (z i).re) (hz' : ∀ i, σ ≤ (z' i).re) :
    ‖sieveDirichletSum c W b N q z z'‖ ≤
      (1 + σ + σ⁻¹) ^ (3 * t) * Real.exp ((4 : ℝ) ^ t) := by
  rw [sieveDirichletSum_def]
  exact le_trans
    (norm_tsum_le_tsum_norm (summable_norm_sieveDirichletTerm c N q hw hW_dvd hbW hnz hlin hcL hσ
      hz hz'))
    (tsum_norm_sieveDirichletTerm_le c N q hw hW_dvd hbW hnz hlin hcL hσ hz hz')

/-- Convergence of the finite Euler products `∏ p < K, localEulerFactor` to
`sieveDirichletSum`. -/
theorem tendsto_prod_localEulerFactor_sieveDirichletSum {D t L : ℕ} (c : Fin t → Fin D → ℤ)
    {W b w : ℕ} (N : ℕ) (q : Fin t → ℤ) (hw : 2 * L ^ 2 ≤ w)
    (hW_dvd : ∀ p, p.Prime → p ≤ w → p ∣ W) (hbW : Nat.Coprime b W)
    (hnz : ∀ i, ∃ a, c i a ≠ 0)
    (hlin : ∀ i j, i ≠ j → ∃ a b, c i a * c j b ≠ c i b * c j a)
    (hcL : ∀ r a, |c r a| ≤ L) {σ : ℝ} (hσ : 0 < σ) {z z' : Fin t → ℂ}
    (hz : ∀ i, σ ≤ (z i).re) (hz' : ∀ i, σ ≤ (z' i).re) :
    Tendsto (fun K ↦ ∏ p ∈ Nat.primesBelow K, localEulerFactor c W b N q p z z')
      atTop (𝓝 (sieveDirichletSum c W b N q z z')) := by
  have hsum := summable_sieveDirichletTerm c N q hw hW_dvd hbW hnz hlin hcL hσ hz hz'
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hhas := hsum.hasSum
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hhas
  obtain ⟨F, hF⟩ := hhas ε hε
  let K₀ : ℕ := 1 + F.sup fun dd ↦ Finset.univ.sup fun i : Fin t ↦ max (dd.1 i) (dd.2 i)
  refine ⟨K₀, fun K hK ↦ ?_⟩
  rw [← sum_sqfree_eq_prod_localEulerFactor c W b N q z z'
    (fun p hp ↦ Nat.prime_of_mem_primesBelow hp)]
  set S := sqfreePairFinset (Nat.primesBelow K) t
  have heq : ∑ dd ∈ S, sieveDirichletTerm c W b N q z z' dd =
      ∑ dd ∈ S ∪ F, sieveDirichletTerm c W b N q z z' dd := by
    refine Finset.sum_subset Finset.subset_union_left fun dd hdd hnot ↦ ?_
    have hddF : dd ∈ F := (Finset.mem_union.mp hdd).resolve_left hnot
    by_contra hnz_term
    have hsq : ∀ i, Squarefree (dd.1 i) ∧ Squarefree (dd.2 i) := by
      by_contra hnsq
      exact hnz_term (sieveDirichletTerm_of_not_squarefree c W b N q z z' hnsq)
    exact hnot (mem_sqfreePairFinset_of_mem_finset hddF hsq hK)
  rw [heq, sieveDirichletSum_def]
  exact hF (S ∪ F) Finset.subset_union_right

/-- Uniform approximation of `(φ(W) / W)^t * G_q(z, z')` by the multivariate Riemann zeta-ratio
product on the entire open right half-plane `Re(z_i), Re(z'_i) > 0`. -/
theorem norm_sieveDirichletSum_sub_zetaProd_le {D t L : ℕ} (c : Fin t → Fin D → ℤ)
    {W b w : ℕ} (N : ℕ) (q : Fin t → ℤ) (hw1 : 1 ≤ w) (hw : 2 * L ^ 2 ≤ w)
    (hW1 : 1 ≤ W) (hW_dvd : ∀ p, p.Prime → p ≤ w → p ∣ W) (hbW : Nat.Coprime b W)
    (hnz : ∀ i, ∃ a, c i a ≠ 0)
    (hlin : ∀ i j, i ≠ j → ∃ a b, c i a * c j b ≠ c i b * c j a)
    (hcL : ∀ r a, |c r a| ≤ L) {z z' : Fin t → ℂ}
    (hz : ∀ i, 0 < (z i).re) (hz' : ∀ i, 0 < (z' i).re) :
    ‖((((W.totient : ℝ) / (W : ℝ)) ^ t : ℝ) : ℂ) * sieveDirichletSum c W b N q z z' -
        ∏ i : Fin t, riemannZeta (1 + z i + z' i) /
          (riemannZeta (1 + z i) * riemannZeta (1 + z' i))‖ ≤
      ‖∏ i : Fin t, riemannZeta (1 + z i + z' i) /
          (riemannZeta (1 + z i) * riemannZeta (1 + z' i))‖ *
        (Real.exp (64 * (W : ℝ) * (∑ i : Fin t, ‖z i‖ * ‖z' i‖) +
          10 * ((t : ℝ) + 1) * (30 : ℝ) ^ t / (w : ℝ)) - 1) := by
  have hσ_ex :
      ∃ σ : ℝ, 0 < σ ∧ (∀ i, σ ≤ (z i).re) ∧ (∀ i, σ ≤ (z' i).re) := by
    by_cases ht : t = 0
    · subst ht; exact ⟨1, zero_lt_one, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    · have hne : (Finset.univ : Finset (Fin t)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero ht⟩, Finset.mem_univ _⟩
      refine ⟨Finset.univ.inf' hne (fun i ↦ min (z i).re (z' i).re), ?_, ?_, ?_⟩
      · rw [Finset.lt_inf'_iff]; intro i _; exact lt_min (hz i) (hz' i)
      · intro i; exact le_trans (Finset.inf'_le _ (Finset.mem_univ i)) (min_le_left _ _)
      · intro i; exact le_trans (Finset.inf'_le _ (Finset.mem_univ i)) (min_le_right _ _)
  obtain ⟨σ, hσ, hzσ, hz'σ⟩ := hσ_ex
  have htend_E := tendsto_prod_localEulerFactor_sieveDirichletSum c N q hw hW_dvd hbW hnz hlin hcL
    hσ hzσ hz'σ
  have htend_Z : Tendsto (fun K ↦ ∏ p ∈ Nat.primesBelow K,
        ∏ i : Fin t, zetaLocalFactor p (z i) (z' i))
      atTop (𝓝 (∏ i : Fin t, riemannZeta (1 + z i + z' i) /
        (riemannZeta (1 + z i) * riemannZeta (1 + z' i)))) := by
    have hswap : ∀ K,
        (∏ p ∈ Nat.primesBelow K, ∏ i : Fin t, zetaLocalFactor p (z i) (z' i)) =
        ∏ i : Fin t, (∏ p ∈ Nat.primesBelow K, (1 - (p : ℂ) ^ (-(1 + z i + z' i)))⁻¹) /
          ((∏ p ∈ Nat.primesBelow K, (1 - (p : ℂ) ^ (-(1 + z i)))⁻¹) *
            (∏ p ∈ Nat.primesBelow K, (1 - (p : ℂ) ^ (-(1 + z' i)))⁻¹)) := by
      intro K
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [zetaLocalFactor, Finset.prod_mul_distrib,
        Finset.prod_inv_distrib, div_eq_mul_inv, mul_inv, inv_inv]
      ring
    simp_rw [hswap]
    refine tendsto_finset_prod_complex Finset.univ _ _ fun i _ ↦ ?_
    have hre1 : 1 < (1 + z i).re := by simp [hz i]
    have hre2 : 1 < (1 + z' i).re := by simp [hz' i]
    have hre12 : 1 < (1 + z i + z' i).re := by simp; linarith [hz i, hz' i]
    have hne1 : riemannZeta (1 + z i) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hre1
    have hne2 : riemannZeta (1 + z' i) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hre2
    exact (riemannZeta_eulerProduct hre12).div
      ((riemannZeta_eulerProduct hre1).mul (riemannZeta_eulerProduct hre2))
      (mul_ne_zero hne1 hne2)
  set C : ℝ := Real.exp (64 * (W : ℝ) * (∑ i : Fin t, ‖z i‖ * ‖z' i‖) +
      10 * ((t : ℝ) + 1) * (30 : ℝ) ^ t / (w : ℝ)) - 1
  have htend_lhs := ((htend_E.const_mul ((((W.totient : ℝ) / (W : ℝ)) ^ t : ℝ) : ℂ)).sub
    htend_Z).norm
  have htend_rhs := htend_Z.norm.mul_const C
  refine le_of_tendsto_of_tendsto htend_lhs htend_rhs
    (eventually_atTop.mpr ⟨W + 1, fun K hK ↦ ?_⟩)
  dsimp only
  have hphi_eq : ((((W.totient : ℝ) / (W : ℝ)) ^ t : ℝ) : ℂ) =
      ∏ p ∈ W.primeFactors, (1 - (p : ℂ)⁻¹) ^ t := by
    rw [Complex.ofReal_pow, totient_div_eq_prod_complex (by omega), Finset.prod_pow]
  have hZ_ne : ∀ p ∈ Nat.primesBelow K,
      (∏ i : Fin t, zetaLocalFactor p (z i) (z' i)) ≠ 0 := by
    intro p hp
    have hp2 := (Nat.prime_of_mem_primesBelow hp).two_le
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    unfold zetaLocalFactor
    have h1 := norm_one_sub_natCast_cpow_ge_half hp2 (hz i)
    have h2 := norm_one_sub_natCast_cpow_ge_half hp2 (hz' i)
    have h12 : 0 < (z i + z' i).re := by rw [Complex.add_re]; linarith [hz i, hz' i]
    have h3 : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - (p : ℂ) ^ (-(1 + z i + z' i))‖ := by
      simpa [add_assoc] using norm_one_sub_natCast_cpow_ge_half hp2 h12
    exact div_ne_zero
      (mul_ne_zero (fun h ↦ by rw [h, norm_zero] at h1; linarith)
        (fun h ↦ by rw [h, norm_zero] at h2; linarith))
      (fun h ↦ by rw [h, norm_zero] at h3; linarith)
  set P1 := W.primeFactors
  set P2 := (Nat.primesBelow K).filter (fun p ↦ ¬ p ∣ W)
  have hfiltW : (Nat.primesBelow K).filter (fun p ↦ p ∣ W) = P1 := by
    ext p
    simp only [P1, Finset.mem_filter, Nat.mem_primesBelow, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨_, hpr⟩, hdvd⟩; exact ⟨hpr, hdvd, by omega⟩
    · rintro ⟨hpr, hdvd, _⟩
      exact ⟨⟨lt_of_le_of_lt (Nat.le_of_dvd (by omega) hdvd) hK, hpr⟩, hdvd⟩
  let Etilde : ℕ → ℂ := fun p ↦
    if p ∣ W then (1 - (p : ℂ)⁻¹) ^ t else localEulerFactor c W b N q p z z'
  have hEtilde_prod :
      ((((W.totient : ℝ) / (W : ℝ)) ^ t : ℝ) : ℂ) *
        (∏ p ∈ Nat.primesBelow K, localEulerFactor c W b N q p z z') =
      ∏ p ∈ Nat.primesBelow K, Etilde p := by
    rw [hphi_eq]
    have hpart := (Finset.prod_filter_mul_prod_filter_not (Nat.primesBelow K) (fun p ↦ p ∣ W)
      (fun p ↦ localEulerFactor c W b N q p z z')).symm
    have hpart2 := (Finset.prod_filter_mul_prod_filter_not (Nat.primesBelow K) (fun p ↦ p ∣ W)
      Etilde).symm
    rw [hpart, hpart2, hfiltW]
    have h1 : ∏ p ∈ P1, localEulerFactor c W b N q p z z' = 1 :=
      Finset.prod_eq_one fun p hp ↦ localEulerFactor_of_dvd_W c N q
        (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp) hbW z z'
    have h2 : ∏ p ∈ P1, Etilde p = ∏ p ∈ P1, (1 - (p : ℂ)⁻¹) ^ t :=
      Finset.prod_congr rfl fun p hp ↦ by simp [Etilde, Nat.dvd_of_mem_primeFactors hp]
    have h3 : ∏ p ∈ P2, Etilde p = ∏ p ∈ P2, localEulerFactor c W b N q p z z' :=
      Finset.prod_congr rfl fun p hp ↦ by simp [Etilde, (Finset.mem_filter.mp hp).2]
    rw [h1, one_mul, h2, h3]
  rw [hEtilde_prod]
  have hfactor :
      (∏ p ∈ Nat.primesBelow K, Etilde p) -
        (∏ p ∈ Nat.primesBelow K, ∏ i : Fin t, zetaLocalFactor p (z i) (z' i)) =
      (∏ p ∈ Nat.primesBelow K, ∏ i : Fin t, zetaLocalFactor p (z i) (z' i)) *
        ((∏ p ∈ Nat.primesBelow K,
          Etilde p / (∏ i : Fin t, zetaLocalFactor p (z i) (z' i))) - 1) := by
    rw [mul_sub, mul_one, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun p hp ↦ (mul_div_cancel₀ _ (hZ_ne p hp)).symm
  rw [hfactor, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hprod_split :
      (∏ p ∈ Nat.primesBelow K, Etilde p / (∏ i : Fin t, zetaLocalFactor p (z i) (z' i))) =
      (∏ x ∈ P1 ×ˢ (Finset.univ : Finset (Fin t)),
        (1 - (x.1 : ℂ)⁻¹) / zetaLocalFactor x.1 (z x.2) (z' x.2)) *
      (∏ p ∈ P2,
        localEulerFactor c W b N q p z z' / (∏ i : Fin t, zetaLocalFactor p (z i) (z' i))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Nat.primesBelow K) (fun p ↦ p ∣ W), hfiltW]
    congr 1
    · rw [Finset.prod_product]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      simp only [Etilde, Nat.dvd_of_mem_primeFactors hp, ↓reduceIte]
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      simp [Etilde, (Finset.mem_filter.mp hp).2]
  rw [hprod_split]
  set A1 : ℂ := ∏ x ∈ P1 ×ˢ (Finset.univ : Finset (Fin t)),
    (1 - (x.1 : ℂ)⁻¹) / zetaLocalFactor x.1 (z x.2) (z' x.2)
  set A2 : ℂ := ∏ p ∈ P2,
    localEulerFactor c W b N q p z z' / (∏ i : Fin t, zetaLocalFactor p (z i) (z' i))
  have hA1 : ‖A1 - 1‖ ≤
      Real.exp (64 * (W : ℝ) * ∑ i : Fin t, ‖z i‖ * ‖z' i‖) - 1 := by
    have h1 := norm_prod_sub_one_le_exp_sub_one (P1 ×ˢ (Finset.univ : Finset (Fin t)))
      (fun x ↦ (1 - (x.1 : ℂ)⁻¹) / zetaLocalFactor x.1 (z x.2) (z' x.2))
      (fun x ↦ 64 * ‖z x.2‖ * ‖z' x.2‖) fun x hx ↦ ?_
    · refine le_trans h1 (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1)
      rw [Finset.sum_product]
      have hcard : (P1.card : ℝ) ≤ (W : ℝ) := by
        have hsub : P1 ⊆ Finset.Icc 1 W := fun p hp ↦
          Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos,
            Nat.le_of_mem_primeFactors hp⟩
        have hle := Finset.card_le_card hsub
        rw [Nat.card_Icc] at hle
        exact_mod_cast (by omega : P1.card ≤ W)
      have hsum_eq : ∑ _p ∈ P1, ∑ i : Fin t, 64 * ‖z i‖ * ‖z' i‖ =
          (P1.card : ℝ) * (64 * ∑ i : Fin t, ‖z i‖ * ‖z' i‖) := by
        simp [Finset.mul_sum, mul_assoc]
      rw [hsum_eq]
      have hnn : 0 ≤ 64 * ∑ i : Fin t, ‖z i‖ * ‖z' i‖ :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ by positivity)
      calc (P1.card : ℝ) * (64 * ∑ i : Fin t, ‖z i‖ * ‖z' i‖)
          ≤ (W : ℝ) * (64 * ∑ i : Fin t, ‖z i‖ * ‖z' i‖) :=
            mul_le_mul_of_nonneg_right hcard hnn
        _ = 64 * (W : ℝ) * ∑ i : Fin t, ‖z i‖ * ‖z' i‖ := by ring
    · have hp1 := (Finset.mem_product.mp hx).1
      have hp2 := (Nat.prime_of_mem_primeFactors hp1).two_le
      exact ⟨by positivity,
        norm_one_sub_inv_div_zetaLocalFactor_sub_one_le hp2 (hz x.2) (hz' x.2)⟩
  have hA2 : ‖A2 - 1‖ ≤ Real.exp (10 * ((t : ℝ) + 1) * (30 : ℝ) ^ t / (w : ℝ)) - 1 := by
    have h1 := norm_prod_sub_one_le_exp_sub_one P2
      (fun p ↦ localEulerFactor c W b N q p z z' /
        (∏ i : Fin t, zetaLocalFactor p (z i) (z' i)))
      (fun p ↦ 10 * ((t : ℝ) + 1) * (30 : ℝ) ^ t * ((p : ℝ) ^ 2)⁻¹) fun p hp ↦ ?_
    · refine le_trans h1 (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1)
      rw [← Finset.mul_sum, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsub : P2 ⊆ (Nat.primesBelow K).filter (w < ·) := by
        intro p hp
        obtain ⟨hpK, hndvd⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_filter.mpr ⟨hpK, ?_⟩
        by_contra hle
        exact hndvd (hW_dvd p (Nat.prime_of_mem_primesBelow hpK) (not_lt.mp hle))
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
        (sum_inv_sq_primesBelow_filter_gt_le hw1 K)
    · obtain ⟨hpK, hndvd⟩ := Finset.mem_filter.mp hp
      have hpr := Nat.prime_of_mem_primesBelow hpK
      have hgt : w < p := by
        by_contra hle; exact hndvd (hW_dvd p hpr (not_lt.mp hle))
      exact ⟨by positivity,
        norm_localEulerFactor_div_zetaProd_sub_one_le c b N q hpr hndvd hnz hlin hcL
          (lt_of_le_of_lt hw hgt) hz hz'⟩
  have hprod_comb : ‖A1 * A2 - 1‖ ≤ (1 + ‖A1 - 1‖) * (1 + ‖A2 - 1‖) - 1 := by
    have hsp : A1 * A2 - 1 = (A1 - 1) * (A2 - 1) + (A1 - 1) + (A2 - 1) := by ring
    rw [hsp]
    calc ‖(A1 - 1) * (A2 - 1) + (A1 - 1) + (A2 - 1)‖
        ≤ ‖(A1 - 1) * (A2 - 1) + (A1 - 1)‖ + ‖A2 - 1‖ := norm_add_le _ _
      _ ≤ ‖(A1 - 1) * (A2 - 1)‖ + ‖A1 - 1‖ + ‖A2 - 1‖ := by
          linarith [norm_add_le ((A1 - 1) * (A2 - 1)) (A1 - 1)]
      _ = ‖A1 - 1‖ * ‖A2 - 1‖ + ‖A1 - 1‖ + ‖A2 - 1‖ := by rw [norm_mul]
      _ = (1 + ‖A1 - 1‖) * (1 + ‖A2 - 1‖) - 1 := by ring
  have hmul : (1 + ‖A1 - 1‖) * (1 + ‖A2 - 1‖) ≤
      Real.exp (64 * (W : ℝ) * ∑ i : Fin t, ‖z i‖ * ‖z' i‖) *
        Real.exp (10 * ((t : ℝ) + 1) * (30 : ℝ) ^ t / (w : ℝ)) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  rw [← Real.exp_add] at hmul
  linarith

end Dynamics
