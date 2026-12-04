module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainCharts
public import TauCeti.Analysis.Sobolev.Wkp.Classical
public import TauCeti.Analysis.Sobolev.Wkp.Restriction
public import TauCeti.Analysis.Sobolev.Wkp.Zero
public import TauCeti.MeasureTheory.Function.Lp.Dilation

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.LinearAlgebra.Lagrange

/-!
# Half-Space Seeley Extension Operator

This module builds R. T. Seeley's (1964) smooth half-space extension operator on `ℝⁿ` (`n ≥ 2`):

1. **Seeley moment sequence** (`seeleyWeight : ℕ → ℝ`): constructed via Lagrange interpolation at
   `{-2^k}` with `Summable (fun k ↦ |seeleyWeight k| * (2^k)^m)` and
   `∑' k, seeleyWeight k * (-2^k)^m = 1` for every `m : ℕ`.
2. **Half-space gluing & extension** (`seeleySmooth`): maps `φ ∈ 𝓓(ℝⁿ, ℝ)` to a smooth compactly
   supported function agreeing with `φ` on `{x₀ ≥ 0}` and given by
   `x ↦ ∑' k, seeleyWeight k * φ(-2^k x₀, x')` on `{x₀ < 0}`, with a `W^{m,2}(ℝⁿ)` norm bound in
   terms of the half-space `W^{m,2}(halfSpaceN hn)` norm (`norm_ofTestFunctionₗ_seeleySmooth_le`).
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace Topology Real
open scoped ENNReal ContDiff Distributions InnerProductSpace BigOperators

namespace TauCeti.PDE

/-! ### Section 1: Elementary real product helpers and Seeley moment sequence -/

private theorem one_le_prod_real {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (h : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := h a (Finset.mem_insert_self a s)
    have h2 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    nlinarith

private theorem prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hps : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hih : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hps (hfa.trans hga)

private theorem prod_le_prod_of_subset_one_le {ι : Type*} {s t : Finset ι}
    {f : ι → ℝ} (hst : s ⊆ t) (h1 : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  classical
  rw [← Finset.prod_sdiff hst]
  have hs : 0 ≤ ∏ i ∈ s, f i :=
    Finset.prod_nonneg fun i hi ↦ zero_le_one.trans (h1 i (hst hi))
  have hsd : 1 ≤ ∏ i ∈ t \ s, f i :=
    one_le_prod_real fun i hi ↦ h1 i (Finset.mem_sdiff.mp hi).1
  nlinarith

private def seeleyApprox (N k : ℕ) : ℝ :=
  if k ≤ N then
    ∏ j ∈ (Finset.range (N + 1)).erase k, (1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k)
  else 0

private def seeleyHead (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k)

private def seeleyTail (k N : ℕ) : ℝ :=
  ∏ j ∈ Finset.Ioc k N, (1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k)

private theorem seeleyApprox_eq_head_mul_tail {k N : ℕ} (hk : k ≤ N) :
    seeleyApprox N k = seeleyHead k * seeleyTail k N := by
  simp only [seeleyApprox, hk, ↓reduceIte, seeleyHead, seeleyTail]
  have hdisj : Disjoint (Finset.range k) (Finset.Ioc k N) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_range] at hj1
    rw [Finset.mem_Ioc] at hj2
    omega
  have hunion : (Finset.range (N + 1)).erase k = Finset.range k ∪ Finset.Ioc k N := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
    omega
  rw [hunion, Finset.prod_union hdisj]

private theorem seeleyApprox_moment_sum {N m : ℕ} (hm : m ≤ N) :
    ∑ k ∈ Finset.range (N + 1), seeleyApprox N k * (-((2 : ℝ) ^ k)) ^ m = 1 := by
  let s : Finset ℕ := Finset.range (N + 1)
  let v : ℕ → ℝ := fun j ↦ -((2 : ℝ) ^ j)
  have hvs : Set.InjOn v s := by
    intro a _ b _ hab
    have h2 : (2 : ℝ) ^ a = (2 : ℝ) ^ b := by
      have hv : -((2 : ℝ) ^ a) = -((2 : ℝ) ^ b) := hab
      linarith
    exact (StrictMono.injective (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2))) h2
  let p : Polynomial ℝ := Polynomial.X ^ m
  have hdeg : p.degree < s.card := by
    rw [Polynomial.degree_X_pow, Finset.card_range]
    exact_mod_cast Nat.lt_succ_of_le hm
  have hinterp := Lagrange.eq_interpolate (s := s) (v := v) hvs hdeg
  have heval := congrArg (Polynomial.evalRingHom (1 : ℝ)) hinterp
  rw [Lagrange.interpolate_eq_sum, map_sum] at heval
  have hlhs : Polynomial.evalRingHom (1 : ℝ) p = 1 := by simp [p]
  rw [hlhs] at heval
  rw [heval]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [map_mul, map_prod, Polynomial.coe_evalRingHom, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  simp only [seeleyApprox, hkN, ↓reduceIte, Finset.prod_div_distrib,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, v]
  have hnum : ∏ j ∈ s.erase k, (1 + (2 : ℝ) ^ j) = ∏ j ∈ s.erase k, (1 - -((2 : ℝ) ^ j)) :=
    Finset.prod_congr rfl fun j _ ↦ by ring
  have hden : ∏ j ∈ s.erase k, ((2 : ℝ) ^ j - (2 : ℝ) ^ k) =
      ∏ j ∈ s.erase k, (-((2 : ℝ) ^ k) - -((2 : ℝ) ^ j)) :=
    Finset.prod_congr rfl fun j _ ↦ by ring
  rw [hnum, hden]
  ring

private theorem seeleyTail_factor_ge_one {k j : ℕ} (hkj : k < j) :
    1 ≤ (1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k) := by
  have hpow : (2 : ℝ) ^ k < (2 : ℝ) ^ j := pow_lt_pow_right₀ (by norm_num) hkj
  rw [le_div_iff₀ (sub_pos.mpr hpow)]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  linarith

private theorem seeleyTail_factor_le_exp {k j : ℕ} (hkj : k < j) :
    (1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k) ≤
      Real.exp (4 * ((1 / 2 : ℝ) ^ (j - k))) := by
  have hpow : (2 : ℝ) ^ k < (2 : ℝ) ^ j := pow_lt_pow_right₀ (by norm_num) hkj
  have hsub : 0 < (2 : ℝ) ^ j - (2 : ℝ) ^ k := sub_pos.mpr hpow
  have hsplit : (1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k) =
      1 + (1 + (2 : ℝ) ^ k) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k) := by
    field_simp [hsub.ne']
    ring
  rw [hsplit]
  have hhalf : (2 : ℝ) ^ j / 2 ≤ (2 : ℝ) ^ j - (2 : ℝ) ^ k := by
    have hk1 : k + 1 ≤ j := hkj
    have hle : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hk1
    rw [pow_succ] at hle
    linarith
  have hnum : 1 + (2 : ℝ) ^ k ≤ 2 * (2 : ℝ) ^ k := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    linarith
  have hfrac : (1 + (2 : ℝ) ^ k) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k) ≤
      4 * ((1 / 2 : ℝ) ^ (j - k)) := by
    have hdiv : (1 + (2 : ℝ) ^ k) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k) ≤
        (2 * (2 : ℝ) ^ k) / ((2 : ℝ) ^ j / 2) :=
      div_le_div₀ (by positivity) hnum (by positivity) hhalf
    refine hdiv.trans_eq ?_
    have hj : j = (j - k) + k := (Nat.sub_add_cancel hkj.le).symm
    conv_lhs => rw [hj, pow_add]
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    have h2jk : (2 : ℝ) ^ (j - k) ≠ 0 := by positivity
    rw [one_div_pow]
    field_simp [h2k, h2jk]
    ring
  linarith [Real.add_one_le_exp (4 * ((1 / 2 : ℝ) ^ (j - k)))]

private theorem seeleyTail_ge_one (k N : ℕ) : 1 ≤ seeleyTail k N :=
  one_le_prod_real fun _ hj ↦ seeleyTail_factor_ge_one (Finset.mem_Ioc.mp hj).1

private theorem seeleyTail_mono (k : ℕ) : Monotone (seeleyTail k) := by
  intro N M hNM
  exact prod_le_prod_of_subset_one_le (Finset.Ioc_subset_Ioc_right hNM) fun j hj ↦
    seeleyTail_factor_ge_one (Finset.mem_Ioc.mp hj).1

private theorem seeleyTail_le_exp_four (k N : ℕ) : seeleyTail k N ≤ Real.exp 4 := by
  have hprod : seeleyTail k N ≤
      ∏ j ∈ Finset.Ioc k N, Real.exp (4 * ((1 / 2 : ℝ) ^ (j - k))) :=
    prod_le_prod_nonneg
      (fun j hj ↦ zero_le_one.trans (seeleyTail_factor_ge_one (Finset.mem_Ioc.mp hj).1))
      (fun j hj ↦ seeleyTail_factor_le_exp (Finset.mem_Ioc.mp hj).1)
  refine hprod.trans ?_
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  rw [← Finset.mul_sum]
  have hsum : ∑ j ∈ Finset.Ioc k N, (1 / 2 : ℝ) ^ (j - k) ≤ 1 := by
    have hgeom : ∑ r ∈ Finset.range (N - k), (1 / 2 : ℝ) ^ (r + 1) ≤ 1 := by
      have h1 : ∑ r ∈ Finset.range (N - k), (1 / 2 : ℝ) ^ r =
          2 * (1 - (1 / 2 : ℝ) ^ (N - k)) := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        ring
      have h2 : ∑ r ∈ Finset.range (N - k), (1 / 2 : ℝ) ^ (r + 1) =
          (1 / 2 : ℝ) * ∑ r ∈ Finset.range (N - k), (1 / 2 : ℝ) ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [pow_succ']
      rw [h2, h1]
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (N - k) := by positivity
      linarith
    refine le_trans (le_of_eq ?_) hgeom
    refine Finset.sum_bij (fun j _ ↦ j - k - 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ioc] at hj
      rw [Finset.mem_range]
      omega
    · intro j1 hj1 j2 hj2 heq
      rw [Finset.mem_Ioc] at hj1 hj2
      omega
    · intro r hr
      rw [Finset.mem_range] at hr
      refine ⟨k + r + 1, ?_, by omega⟩
      rw [Finset.mem_Ioc]
      omega
    · intro j hj
      rw [Finset.mem_Ioc] at hj
      congr 1
      omega
  linarith

private def seeleyWeight (k : ℕ) : ℝ :=
  seeleyHead k * ⨆ N, seeleyTail k N

private theorem tendsto_seeleyApprox (k : ℕ) :
    Tendsto (fun N ↦ seeleyApprox N k) atTop (𝓝 (seeleyWeight k)) := by
  have hbdd : BddAbove (Set.range (seeleyTail k)) :=
    ⟨Real.exp 4, by rintro _ ⟨N, rfl⟩; exact seeleyTail_le_exp_four k N⟩
  have htail : Tendsto (seeleyTail k) atTop (𝓝 (⨆ N, seeleyTail k N)) :=
    tendsto_atTop_ciSup (seeleyTail_mono k) hbdd
  have hmul : Tendsto (fun N ↦ seeleyHead k * seeleyTail k N) atTop (𝓝 (seeleyWeight k)) :=
    htail.const_mul (seeleyHead k)
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop k] with N hN
  exact (seeleyApprox_eq_head_mul_tail hN).symm

private theorem abs_seeleyHead_le (k : ℕ) :
    |seeleyHead k| ≤
      (2 : ℝ) ^ (∑ j ∈ Finset.range k, (j + 1)) / (2 : ℝ) ^ (k * (k - 1)) := by
  simp only [seeleyHead]
  rw [Finset.abs_prod]
  have hprod : ∏ j ∈ Finset.range k, |(1 + (2 : ℝ) ^ j) / ((2 : ℝ) ^ j - (2 : ℝ) ^ k)| ≤
      ∏ j ∈ Finset.range k, ((2 : ℝ) ^ (j + 1) / (2 : ℝ) ^ (k - 1)) := by
    refine prod_le_prod_nonneg (fun _ _ ↦ abs_nonneg _) fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + (2 : ℝ) ^ j)]
    have hpow : (2 : ℝ) ^ j < (2 : ℝ) ^ k := pow_lt_pow_right₀ (by norm_num) hjk
    rw [abs_of_neg (sub_neg.mpr hpow), neg_sub]
    have hnum : 1 + (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      rw [pow_succ]
      linarith
    have hden : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ k - (2 : ℝ) ^ j := by
      have hjle : j ≤ k - 1 := Nat.le_sub_one_of_lt hjk
      have h1 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (k - 1) := pow_le_pow_right₀ (by norm_num) hjle
      have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
      conv_rhs => rw [hk1, pow_succ]
      linarith
    exact div_le_div₀ (by positivity) hnum (by positivity) hden
  refine hprod.trans_eq ?_
  rw [Finset.prod_div_distrib, ← Finset.prod_pow_eq_pow_sum, Finset.prod_const,
    Finset.card_range, ← pow_mul, mul_comm (k - 1) k]

private theorem sum_range_succ_mul_two (k : ℕ) :
    2 * ∑ j ∈ Finset.range k, (j + 1) = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private theorem abs_seeleyApprox_mul_pow_le_half_pow {m k : ℕ} (hk : 2 * m + 5 ≤ k) (N : ℕ) :
    |seeleyApprox N k * (-((2 : ℝ) ^ k)) ^ m| ≤ Real.exp 4 * (1 / 2 : ℝ) ^ k := by
  by_cases hkN : k ≤ N
  · rw [seeleyApprox_eq_head_mul_tail hkN, abs_mul, abs_mul, abs_pow, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k),
      abs_of_pos (zero_lt_one.trans_le (seeleyTail_ge_one k N))]
    have h1 : |seeleyHead k| * seeleyTail k N * ((2 : ℝ) ^ k) ^ m ≤
        ((2 : ℝ) ^ (∑ j ∈ Finset.range k, (j + 1)) / (2 : ℝ) ^ (k * (k - 1))) *
          Real.exp 4 * ((2 : ℝ) ^ k) ^ m := by
      have ha := abs_seeleyHead_le k
      have hb := seeleyTail_le_exp_four k N
      have hnn2 : 0 ≤ seeleyTail k N := zero_le_one.trans (seeleyTail_ge_one k N)
      have hnn3 : 0 ≤ ((2 : ℝ) ^ k) ^ m := by positivity
      have hmul12 := mul_le_mul ha hb hnn2 (by positivity)
      exact mul_le_mul_of_nonneg_right hmul12 hnn3
    refine h1.trans ?_
    have hexp_le : (∑ j ∈ Finset.range k, (j + 1)) + k * m + k ≤ k * (k - 1) := by
      have h2 := sum_range_succ_mul_two k
      have hmul : 2 * ((∑ j ∈ Finset.range k, (j + 1)) + k * m + k) ≤ 2 * (k * (k - 1)) := by
        rw [mul_add, mul_add, h2]
        have hkm : k * (k - 1) + k = k * k := by
          cases k with
          | zero => omega
          | succ r => simp [Nat.mul_succ]
        nlinarith
      omega
    have hpow_le : (2 : ℝ) ^ ((∑ j ∈ Finset.range k, (j + 1)) + k * m + k) ≤
        (2 : ℝ) ^ (k * (k - 1)) := pow_le_pow_right₀ (by norm_num) hexp_le
    have hdiv : ((2 : ℝ) ^ (∑ j ∈ Finset.range k, (j + 1)) / (2 : ℝ) ^ (k * (k - 1))) *
        ((2 : ℝ) ^ k) ^ m ≤ (1 / 2 : ℝ) ^ k := by
      rw [← pow_mul, div_mul_eq_mul_div, ← pow_add, one_div_pow,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
      exact hpow_le
    calc
      ((2 : ℝ) ^ (∑ j ∈ Finset.range k, (j + 1)) / (2 : ℝ) ^ (k * (k - 1))) *
          Real.exp 4 * ((2 : ℝ) ^ k) ^ m
          = Real.exp 4 * (((2 : ℝ) ^ (∑ j ∈ Finset.range k, (j + 1)) / (2 : ℝ) ^ (k * (k - 1))) *
              ((2 : ℝ) ^ k) ^ m) := by ring
      _ ≤ Real.exp 4 * (1 / 2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left hdiv (Real.exp_pos 4).le
  · simp only [seeleyApprox, hkN, ↓reduceIte, zero_mul, abs_zero]
    positivity

private def seeleyMajorant (m k : ℕ) : ℝ :=
  if k < 2 * m + 5 then |seeleyHead k| * Real.exp 4 * ((2 : ℝ) ^ k) ^ m
  else Real.exp 4 * (1 / 2 : ℝ) ^ k

private theorem summable_seeleyMajorant (m : ℕ) : Summable (seeleyMajorant m) := by
  have hgeom : Summable (fun k : ℕ ↦ Real.exp 4 * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  refine (summable_congr_cofinite ?_).mpr hgeom
  refine Filter.eventually_cofinite.mpr ?_
  refine (Set.finite_lt_nat (2 * m + 5)).subset ?_
  intro k hk
  by_contra hlt
  have hlt' : ¬ k < 2 * m + 5 := hlt
  exact hk (by simp [seeleyMajorant, hlt'])

private theorem abs_seeleyApprox_mul_pow_le_majorant (m N k : ℕ) :
    |seeleyApprox N k * (-((2 : ℝ) ^ k)) ^ m| ≤ seeleyMajorant m k := by
  by_cases hlt : k < 2 * m + 5
  · simp only [seeleyMajorant, hlt, ↓reduceIte]
    by_cases hkN : k ≤ N
    · rw [seeleyApprox_eq_head_mul_tail hkN, abs_mul, abs_mul, abs_pow, abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k),
        abs_of_pos (zero_lt_one.trans_le (seeleyTail_ge_one k N))]
      have h1 := mul_le_mul_of_nonneg_left (seeleyTail_le_exp_four k N) (abs_nonneg (seeleyHead k))
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    · simp only [seeleyApprox, hkN, ↓reduceIte, zero_mul, abs_zero]
      positivity
  · simp only [seeleyMajorant, hlt, ↓reduceIte]
    exact abs_seeleyApprox_mul_pow_le_half_pow (by omega) N

private theorem summable_abs_seeleyWeight_mul_pow (m : ℕ) :
    Summable (fun k : ℕ ↦ |seeleyWeight k| * ((2 : ℝ) ^ k) ^ m) := by
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) (summable_seeleyMajorant m)
  have ht : Tendsto (fun N ↦ |seeleyApprox N k * (-((2 : ℝ) ^ k)) ^ m|) atTop
      (𝓝 (|seeleyWeight k * (-((2 : ℝ) ^ k)) ^ m|)) :=
    ((tendsto_seeleyApprox k).mul_const _).abs
  have hle : |seeleyWeight k * (-((2 : ℝ) ^ k)) ^ m| ≤ seeleyMajorant m k :=
    le_of_tendsto ht (Eventually.of_forall fun N ↦ abs_seeleyApprox_mul_pow_le_majorant m N k)
  simpa only [abs_mul, abs_pow, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
    using hle

private theorem tsum_seeleyWeight_mul_pow (m : ℕ) :
    ∑' k : ℕ, seeleyWeight k * (-((2 : ℝ) ^ k)) ^ m = 1 := by
  have ht : Tendsto (fun N ↦ ∑' k : ℕ, seeleyApprox N k * (-((2 : ℝ) ^ k)) ^ m) atTop
      (𝓝 (∑' k : ℕ, seeleyWeight k * (-((2 : ℝ) ^ k)) ^ m)) := by
    refine tendsto_tsum_of_dominated_convergence (summable_seeleyMajorant m)
      (fun k ↦ (tendsto_seeleyApprox k).mul_const _) ?_
    refine Eventually.of_forall fun N k ↦ ?_
    simpa only [Real.norm_eq_abs] using abs_seeleyApprox_mul_pow_le_majorant m N k
  have hev : (fun N ↦ ∑' k : ℕ, seeleyApprox N k * (-((2 : ℝ) ^ k)) ^ m) =ᶠ[atTop]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [eventually_ge_atTop m] with N hN
    have hfin : ∑' k : ℕ, seeleyApprox N k * (-((2 : ℝ) ^ k)) ^ m =
        ∑ k ∈ Finset.range (N + 1), seeleyApprox N k * (-((2 : ℝ) ^ k)) ^ m := by
      refine tsum_eq_sum fun k hk ↦ ?_
      have hkN : ¬ k ≤ N := by
        rw [Finset.mem_range] at hk
        omega
      simp [seeleyApprox, hkN]
    rw [hfin, seeleyApprox_moment_sum hN]
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' hev.symm)

/-! ### Section 2: Half-space smooth gluing and half-space Seeley extension -/

/-- Projection onto coordinate `0` of `EuclideanSpace ℝ (Fin n)` (`n ≥ 2`). -/
def coord0 {n : ℕ} (hn : 2 ≤ n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (WithLp.fstL 2 ℝ ℝ (EuclideanSpace ℝ (Fin (n - 1)))).comp
    (euclidSplitEquiv hn).toContinuousLinearMap

theorem coord0_apply {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    coord0 hn x = x ⟨0, by omega⟩ :=
  euclidSplitEquiv_fst hn x

/-- The open upper half-space `{x ∈ ℝⁿ | 0 < x₀}`. -/
def halfSpaceN {n : ℕ} (hn : 2 ≤ n) : Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨{x | 0 < coord0 hn x}, isOpen_lt continuous_const (coord0 hn).continuous⟩

@[simp]
theorem mem_halfSpaceN_iff {n : ℕ} (hn : 2 ≤ n) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ halfSpaceN hn ↔ 0 < coord0 hn x :=
  Iff.rfl

private theorem contDiff_piecewise_halfSpace {n : ℕ} (hn : 2 ≤ n) :
    ∀ (m : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {f g : EuclideanSpace ℝ (Fin n) → F},
      ContDiff ℝ m f → ContDiff ℝ m g →
      (∀ j ≤ m, ∀ x, coord0 hn x = 0 → iteratedFDeriv ℝ j f x = iteratedFDeriv ℝ j g x) →
      ContDiff ℝ m (fun x ↦ if 0 ≤ coord0 hn x then f x else g x) ∧
      ∀ x, iteratedFDeriv ℝ m (fun y ↦ if 0 ≤ coord0 hn y then f y else g y) x =
        if 0 ≤ coord0 hn x then iteratedFDeriv ℝ m f x else iteratedFDeriv ℝ m g x
  | 0, F, _, _, f, g, hf, hg, hmatch => by
    have hcont : Continuous (fun x ↦ if 0 ≤ coord0 hn x then f x else g x) := by
      refine continuous_if_le continuous_const (coord0 hn).continuous
        hf.continuous.continuousOn hg.continuous.continuousOn fun x hx ↦ ?_
      have h0 := hmatch 0 le_rfl x hx.symm
      have h0' := congrArg (fun L ↦ L 0) h0
      simpa only [iteratedFDeriv_zero_apply] using h0'
    refine ⟨contDiff_zero.mpr hcont, fun x ↦ ?_⟩
    ext v
    by_cases hx : 0 ≤ coord0 hn x <;> simp [hx, iteratedFDeriv_zero_apply]
  | m + 1, F, _, _, f, g, hf, hg, hmatch => by
    let H : EuclideanSpace ℝ (Fin n) → F := fun x ↦ if 0 ≤ coord0 hn x then f x else g x
    have hderiv : ∀ x, HasFDerivAt H
        (if 0 ≤ coord0 hn x then fderiv ℝ f x else fderiv ℝ g x) x := by
      intro x
      rcases lt_trichotomy (0 : ℝ) (coord0 hn x) with hpos | heq | hneg
      · simp only [hpos.le, ↓reduceIte]
        have hev : H =ᶠ[𝓝 x] f := by
          filter_upwards [(isOpen_lt continuous_const (coord0 hn).continuous).mem_nhds hpos]
            with y hy
          simp only [H, le_of_lt hy, ↓reduceIte]
        exact ((hf.differentiable (by simp) x).hasFDerivAt).congr_of_eventuallyEq hev
      · simp only [le_of_eq heq, ↓reduceIte]
        have h0x : f x = g x := by
          have h0 := congrArg (fun L ↦ L 0) (hmatch 0 (Nat.zero_le _) x heq.symm)
          simpa only [iteratedFDeriv_zero_apply] using h0
        have h1x : fderiv ℝ f x = fderiv ℝ g x := by
          have h1 := hmatch 1 (by omega) x heq.symm
          ext v
          have h1' := congrArg (fun L ↦ L (fun _ ↦ v)) h1
          simpa only [iteratedFDeriv_one_apply] using h1'
        have hdf := (hf.differentiable (by simp) x).hasFDerivAt
        have hdg := (hg.differentiable (by simp) x).hasFDerivAt
        rw [← h1x] at hdg
        rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hdf hdg ⊢
        rw [Asymptotics.isLittleO_iff] at hdf hdg ⊢
        intro c hc
        filter_upwards [hdf hc, hdg hc] with y hyf hyg
        by_cases hy : 0 ≤ coord0 hn (x + y)
        · simpa only [H, hy, le_of_eq heq, ↓reduceIte] using hyf
        · simpa only [H, hy, le_of_eq heq, ↓reduceIte, h0x] using hyg
      · have hnot : ¬ 0 ≤ coord0 hn x := not_le_of_gt hneg
        simp only [hnot, ↓reduceIte]
        have hev : H =ᶠ[𝓝 x] g := by
          filter_upwards [(isOpen_lt (coord0 hn).continuous continuous_const).mem_nhds hneg]
            with y hy
          have hny : ¬ 0 ≤ coord0 hn y := not_le_of_gt hy
          simp only [H, hny, ↓reduceIte]
        exact ((hg.differentiable (by simp) x).hasFDerivAt).congr_of_eventuallyEq hev
    have hfderiv_eq : fderiv ℝ H =
        fun x ↦ if 0 ≤ coord0 hn x then fderiv ℝ f x else fderiv ℝ g x :=
      funext fun x ↦ (hderiv x).fderiv
    have hmatch' : ∀ j ≤ m, ∀ x, coord0 hn x = 0 →
        iteratedFDeriv ℝ j (fderiv ℝ f) x = iteratedFDeriv ℝ j (fderiv ℝ g) x := by
      intro j hj x hx
      have hsucc := hmatch (j + 1) (by omega) x hx
      rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right] at hsucc
      exact (continuousMultilinearCurryRightEquiv' ℝ j (EuclideanSpace ℝ (Fin n)) F).symm.injective
        hsucc
    have hfm : ContDiff ℝ m (fderiv ℝ f) := (contDiff_succ_iff_fderiv.mp hf).2.2
    have hgm : ContDiff ℝ m (fderiv ℝ g) := (contDiff_succ_iff_fderiv.mp hg).2.2
    obtain ⟨hcd_df, hit_df⟩ := contDiff_piecewise_halfSpace hn m hfm hgm hmatch'
    have hm1 : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by push_cast; rfl
    refine ⟨?_, ?_⟩
    · rw [hm1, contDiff_succ_iff_fderiv]
      exact ⟨fun x ↦ (hderiv x).differentiableAt, fun h ↦ by simp at h,
        by rwa [hfderiv_eq]⟩
    · intro x
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hfderiv_eq, hit_df x]
      by_cases hx : 0 ≤ coord0 hn x
      · simp [hx, iteratedFDeriv_succ_eq_comp_right]
      · simp [hx, iteratedFDeriv_succ_eq_comp_right]

private def seeleyScale {n : ℕ} (_hn : 2 ≤ n) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let c : ℝ := -((2 : ℝ) ^ k)
  have hc : c ≠ 0 := neg_ne_zero.mpr (by positivity)
  { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin n ↦ if i.val = 0 then c * x i else x i)
    invFun := fun x ↦ WithLp.toLp 2 (fun i : Fin n ↦ if i.val = 0 then c⁻¹ * x i else x i)
    map_add' := fun x y ↦ by
      ext i; by_cases hi : i.val = 0 <;> simp [hi, mul_add]
    map_smul' := fun r x ↦ by
      ext i; by_cases hi : i.val = 0 <;> simp [hi]; ring
    left_inv := fun x ↦ by
      ext i; by_cases hi : i.val = 0 <;> simp [hi, inv_mul_cancel_left₀ hc]
    right_inv := fun x ↦ by
      ext i; by_cases hi : i.val = 0 <;> simp [hi, mul_inv_cancel_left₀ hc]
    continuous_toFun := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
      by_cases hi : i.val = 0
      · simp only [hi, ↓reduceIte]
        exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)
      · simp only [hi, ↓reduceIte]
        exact PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i
    continuous_invFun := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
      by_cases hi : i.val = 0
      · simp only [hi, ↓reduceIte]
        exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)
      · simp only [hi, ↓reduceIte]
        exact PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i }

private theorem norm_le_norm_seeleyScale {n : ℕ} (hn : 2 ≤ n) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : ‖x‖ ≤ ‖seeleyScale hn k x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  by_cases hi : i.val = 0
  · simp only [seeleyScale, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, WithLp.ofLp_toLp, hi, ↓reduceIte, Real.norm_eq_abs, sq_abs]
    have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ k) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    nlinarith [sq_nonneg (x i)]
  · simp only [seeleyScale, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, WithLp.ofLp_toLp, hi, ↓reduceIte, le_rfl]

private theorem opNorm_seeleyScale_le {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ‖(seeleyScale hn k : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤
      (2 : ℝ) ^ k := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  have hsq : ∑ i : Fin n, ‖seeleyScale hn k x i‖ ^ 2 ≤
      ((2 : ℝ) ^ k) ^ 2 * ∑ i : Fin n, ‖x i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i.val = 0
    · simp only [seeleyScale, ContinuousLinearEquiv.coe_mk,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, hi, ↓reduceIte,
        Real.norm_eq_abs, sq_abs]
      ring_nf; exact le_rfl
    · simp only [seeleyScale, ContinuousLinearEquiv.coe_mk,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, hi, ↓reduceIte,
        Real.norm_eq_abs, sq_abs]
      have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ k) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
      nlinarith [sq_nonneg (x i)]
  calc
    Real.sqrt (∑ i : Fin n, ‖seeleyScale hn k x i‖ ^ 2)
        ≤ Real.sqrt (((2 : ℝ) ^ k) ^ 2 * ∑ i : Fin n, ‖x i‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (2 : ℝ) ^ k * Real.sqrt (∑ i : Fin n, ‖x i‖ ^ 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

private theorem abs_det_seeleyScale {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    |LinearMap.det ((seeleyScale hn k : EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n))| = (2 : ℝ) ^ k := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  let d : Fin n → ℝ := fun i ↦ if i.val = 0 then -((2 : ℝ) ^ k) else 1
  have hmat : LinearMap.toMatrix b b
      ((seeleyScale hn k : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = Matrix.diagonal d := by
    ext i j
    simp only [LinearMap.toMatrix_apply, Matrix.diagonal_apply, b, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply, seeleyScale, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.coe_coe, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, d]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i.val = 0 <;> simp [hi]
    · by_cases hi : i.val = 0 <;> simp [hi, hij]
  rw [hmat, Matrix.det_diagonal]
  have h0 : (⟨0, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  rw [← Finset.mul_prod_erase _ _ h0]
  have hrest : ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), d i = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hne : i.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
    simp [d, hne]
  rw [hrest, mul_one]
  simp only [d, ↓reduceIte, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]

private theorem seeleyScale_eq_self_of_coord0_eq_zero {n : ℕ} (hn : 2 ≤ n) (k : ℕ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : coord0 hn x = 0) : seeleyScale hn k x = x := by
  ext i
  by_cases hi : i.val = 0
  · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
    rw [hi0]
    have hx0 : x ⟨0, by omega⟩ = 0 := by rwa [← coord0_apply hn x]
    simp [seeleyScale, hx0]
  · simp [seeleyScale, hi]

private theorem preimage_halfSpaceN_seeleyScale {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    seeleyScale hn k ⁻¹' (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n))) =
      {x | coord0 hn x < 0} := by
  ext x
  have h0 : coord0 hn (seeleyScale hn k x) = -((2 : ℝ) ^ k) * coord0 hn x := by
    rw [coord0_apply hn, coord0_apply hn]
    simp [seeleyScale]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  change 0 < coord0 hn (seeleyScale hn k x) ↔ coord0 hn x < 0
  rw [h0]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

private theorem seeley_multilinear_sum {n : ℕ} (hn : 2 ≤ n) :
    ∀ (m p : ℕ) (M : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)) ℝ)
      (v : Fin m → EuclideanSpace ℝ (Fin n)),
      ∑' k : ℕ, seeleyWeight k * (-((2 : ℝ) ^ k)) ^ p *
        M (fun i ↦ seeleyScale hn k (v i)) = M v
  | 0, p, M, v => by
    have hv : ∀ k, M (fun i : Fin 0 ↦ seeleyScale hn k (v i)) = M v := fun k ↦
      congrArg M (Subsingleton.elim _ _)
    simp_rw [hv, tsum_mul_right, tsum_seeleyWeight_mul_pow p, one_mul]
  | m + 1, p, M, v => by
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
    let vN : EuclideanSpace ℝ (Fin n) := coord0 hn (v 0) • e₀
    let vT : EuclideanSpace ℝ (Fin n) := v 0 - vN
    have hv0 : v 0 = vN + vT := by simp [vT]
    have hvN : ∀ k, seeleyScale hn k vN = (-((2 : ℝ) ^ k)) • vN := by
      intro k; ext i
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
        rw [hi0]
        simp [seeleyScale, vN, e₀, smul_eq_mul]
        ring
      · have hne : i ≠ ⟨0, by omega⟩ := fun h ↦ hi (congrArg Fin.val h)
        simp [seeleyScale, hi, vN, e₀, PiLp.single_apply, hne]
    have hvT : ∀ k, seeleyScale hn k vT = vT := by
      intro k
      refine seeleyScale_eq_self_of_coord0_eq_zero hn k ?_
      rw [coord0_apply hn]
      simp [vT, vN, coord0_apply hn, e₀]
    have hstep : ∀ k,
        seeleyWeight k * (-((2 : ℝ) ^ k)) ^ p * M (fun i ↦ seeleyScale hn k (v i)) =
        seeleyWeight k * (-((2 : ℝ) ^ k)) ^ (p + 1) *
          (M.curryLeft vN) (fun i : Fin m ↦ seeleyScale hn k (v i.succ)) +
        seeleyWeight k * (-((2 : ℝ) ^ k)) ^ p *
          (M.curryLeft vT) (fun i : Fin m ↦ seeleyScale hn k (v i.succ)) := by
      intro k
      have hcons : (fun i : Fin (m + 1) ↦ seeleyScale hn k (v i)) =
          Fin.cons (seeleyScale hn k (v 0)) (fun i : Fin m ↦ seeleyScale hn k (v i.succ)) := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp
      rw [hcons, hv0, map_add, hvN k, hvT k]
      have hM : M (Fin.cons ((-((2 : ℝ) ^ k)) • vN + vT)
          (fun i : Fin m ↦ seeleyScale hn k (v i.succ))) =
          (-((2 : ℝ) ^ k)) * M.curryLeft vN (fun i : Fin m ↦ seeleyScale hn k (v i.succ)) +
          M.curryLeft vT (fun i : Fin m ↦ seeleyScale hn k (v i.succ)) := by
        have h1 : M (Fin.cons ((-((2 : ℝ) ^ k)) • vN + vT)
            (fun i : Fin m ↦ seeleyScale hn k (v i.succ))) =
            M.curryLeft ((-((2 : ℝ) ^ k)) • vN + vT)
              (fun i : Fin m ↦ seeleyScale hn k (v i.succ)) := rfl
        rw [h1, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      rw [hM, pow_succ]
      ring
    simp_rw [hstep]
    have hsum_bound : ∀ (q : ℕ) (L : ContinuousMultilinearMap ℝ
        (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)) ℝ),
        Summable (fun k : ℕ ↦ seeleyWeight k * (-((2 : ℝ) ^ k)) ^ q *
          L (fun i : Fin m ↦ seeleyScale hn k (v i.succ))) := by
      intro q L
      refine Summable.of_norm_bounded (g := fun k ↦
        (‖L‖ * ∏ i : Fin m, ‖v i.succ‖) * (|seeleyWeight k| * ((2 : ℝ) ^ k) ^ (q + m)))
        ((summable_abs_seeleyWeight_mul_pow (q + m)).mul_left _) fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
      have hL := L.le_opNorm (fun i : Fin m ↦ seeleyScale hn k (v i.succ))
      have hprod : ∏ i : Fin m, ‖seeleyScale hn k (v i.succ)‖ ≤
          ((2 : ℝ) ^ k) ^ m * ∏ i : Fin m, ‖v i.succ‖ := by
        calc
          ∏ i : Fin m, ‖seeleyScale hn k (v i.succ)‖
              ≤ ∏ i : Fin m, ((2 : ℝ) ^ k * ‖v i.succ‖) := by
                refine prod_le_prod_nonneg (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
                exact (ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right (opNorm_seeleyScale_le hn k) (norm_nonneg _))
          _ = ((2 : ℝ) ^ k) ^ m * ∏ i : Fin m, ‖v i.succ‖ := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hL' : |L (fun i : Fin m ↦ seeleyScale hn k (v i.succ))| ≤
          ‖L‖ * ∏ i : Fin m, ‖seeleyScale hn k (v i.succ)‖ := by
        simpa [Real.norm_eq_abs] using hL
      have hLab : |L (fun i : Fin m ↦ seeleyScale hn k (v i.succ))| ≤
          ‖L‖ * (((2 : ℝ) ^ k) ^ m * ∏ i : Fin m, ‖v i.succ‖) :=
        hL'.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg L))
      calc
        |seeleyWeight k| * ((2 : ℝ) ^ k) ^ q * |L (fun i ↦ seeleyScale hn k (v i.succ))|
            ≤ |seeleyWeight k| * ((2 : ℝ) ^ k) ^ q *
                (‖L‖ * (((2 : ℝ) ^ k) ^ m * ∏ i : Fin m, ‖v i.succ‖)) :=
              mul_le_mul_of_nonneg_left hLab (by positivity)
        _ = (‖L‖ * ∏ i : Fin m, ‖v i.succ‖) * (|seeleyWeight k| * ((2 : ℝ) ^ k) ^ (q + m)) := by
              rw [pow_add]; ring
    rw [Summable.tsum_add (hsum_bound (p + 1) _) (hsum_bound p _),
      seeley_multilinear_sum hn m (p + 1) _ _, seeley_multilinear_sum hn m p _ _]
    have hcons0 : v = Fin.cons (vN + vT) (fun i : Fin m ↦ v i.succ) := by
      ext i; refine Fin.cases ?_ ?_ i <;> simp [hv0]
    conv_rhs => rw [hcons0]
    have hadd := congrArg (fun L ↦ L (fun i : Fin m ↦ v i.succ)) (map_add M.curryLeft vN vT)
    change (M.curryLeft vN + M.curryLeft vT) (fun i : Fin m ↦ v i.succ) =
      M.curryLeft (vN + vT) (fun i : Fin m ↦ v i.succ)
    exact hadd.symm

private def seeleyNegFun {n : ℕ} (hn : 2 ≤ n) (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑' k : ℕ, seeleyWeight k * φ (seeleyScale hn k x)

private theorem contDiff_and_iteratedFDeriv_seeleyNegFun {n : ℕ} (hn : 2 ≤ n)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    ContDiff ℝ ∞ (seeleyNegFun hn φ) ∧
    ∀ (m : ℕ) (x : EuclideanSpace ℝ (Fin n)),
      iteratedFDeriv ℝ m (seeleyNegFun hn φ) x =
        ∑' k : ℕ, seeleyWeight k •
          (iteratedFDeriv ℝ m (φ : EuclideanSpace ℝ (Fin n) → ℝ)
            (seeleyScale hn k x)).compContinuousLinearMap
              (fun _ ↦ (seeleyScale hn k).toContinuousLinearMap) := by
  have hbdd : ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        ‖iteratedFDeriv ℝ m (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤ B := by
    intro m
    have hcs : HasCompactSupport (iteratedFDeriv ℝ m (φ : EuclideanSpace ℝ (Fin n) → ℝ)) :=
      φ.hasCompactSupport.iteratedFDeriv m
    have hcont : Continuous (iteratedFDeriv ℝ m (φ : EuclideanSpace ℝ (Fin n) → ℝ)) :=
      φ.contDiff.continuous_iteratedFDeriv (by simp)
    obtain ⟨B, hB⟩ := hcont.bounded_above_of_compact_support hcs
    exact ⟨max B 0, le_max_right _ _, fun x ↦ (hB x).trans (le_max_left _ _)⟩
  choose B hB_nn hB using hbdd
  let f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦ seeleyWeight k * φ (seeleyScale hn k x)
  have hf_cd : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (f k) := fun k ↦
    contDiff_const.mul (φ.contDiff.comp (seeleyScale hn k).contDiff)
  have hit_f : ∀ (m k : ℕ) (x : EuclideanSpace ℝ (Fin n)),
      iteratedFDeriv ℝ m (f k) x =
        seeleyWeight k •
          (iteratedFDeriv ℝ m (φ : EuclideanSpace ℝ (Fin n) → ℝ)
            (seeleyScale hn k x)).compContinuousLinearMap
              (fun _ ↦ (seeleyScale hn k).toContinuousLinearMap) := by
    intro m k x
    change iteratedFDeriv ℝ m (seeleyWeight k • (⇑φ ∘ ⇑(seeleyScale hn k))) x = _
    have hcd_comp : ContDiffAt ℝ m (⇑φ ∘ ⇑(seeleyScale hn k)) x :=
      (φ.contDiff.comp (seeleyScale hn k).contDiff).contDiffAt.of_le (by simp)
    rw [iteratedFDeriv_const_smul_apply hcd_comp]
    congr 1
    have hφm : ContDiff ℝ (m : WithTop ℕ∞) (φ : EuclideanSpace ℝ (Fin n) → ℝ) :=
      φ.contDiff.of_le (by simp)
    exact (seeleyScale hn k).toContinuousLinearMap.iteratedFDeriv_comp_right hφm x le_rfl
  let v : ℕ → ℕ → ℝ := fun m k ↦ B m * (|seeleyWeight k| * ((2 : ℝ) ^ k) ^ m)
  have hv_sum : ∀ m : ℕ, (m : ℕ∞) ≤ (⊤ : ℕ∞) → Summable (v m) := fun m _ ↦
    (summable_abs_seeleyWeight_mul_pow m).mul_left (B m)
  have hbound : ∀ (m k : ℕ) (x : EuclideanSpace ℝ (Fin n)), (m : ℕ∞) ≤ (⊤ : ℕ∞) →
      ‖iteratedFDeriv ℝ m (f k) x‖ ≤ v m k := by
    intro m k x _
    rw [hit_f m k x, norm_smul, Real.norm_eq_abs]
    have hcomp := ((iteratedFDeriv ℝ m (φ : EuclideanSpace ℝ (Fin n) → ℝ)
      (seeleyScale hn k x)).norm_compContinuousLinearMap_le
        (fun _ ↦ (seeleyScale hn k).toContinuousLinearMap))
    have hprod : ∏ _ : Fin m, ‖(seeleyScale hn k).toContinuousLinearMap‖ ≤ ((2 : ℝ) ^ k) ^ m := by
      calc
        ∏ _ : Fin m, ‖(seeleyScale hn k).toContinuousLinearMap‖
            ≤ ∏ _ : Fin m, (2 : ℝ) ^ k :=
              prod_le_prod_nonneg (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ opNorm_seeleyScale_le hn k
        _ = ((2 : ℝ) ^ k) ^ m := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hle : ‖(iteratedFDeriv ℝ m (φ : EuclideanSpace ℝ (Fin n) → ℝ)
        (seeleyScale hn k x)).compContinuousLinearMap
          (fun _ ↦ (seeleyScale hn k).toContinuousLinearMap)‖ ≤
        B m * ((2 : ℝ) ^ k) ^ m :=
      hcomp.trans (mul_le_mul (hB m _) hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (hB_nn m))
    calc
      |seeleyWeight k| *
          ‖(iteratedFDeriv ℝ m (φ : EuclideanSpace ℝ (Fin n) → ℝ)
            (seeleyScale hn k x)).compContinuousLinearMap
              (fun _ ↦ (seeleyScale hn k).toContinuousLinearMap)‖
          ≤ |seeleyWeight k| * (B m * ((2 : ℝ) ^ k) ^ m) :=
            mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      _ = v m k := by simp [v]; ring
  refine ⟨contDiff_tsum hf_cd hv_sum hbound, fun m x ↦ ?_⟩
  have hfun : seeleyNegFun hn φ = fun y ↦ ∑' k : ℕ, f k y := rfl
  rw [hfun]
  simpa only [hit_f] using
    iteratedFDeriv_tsum_apply hf_cd hv_sum hbound (le_top : (m : ℕ∞) ≤ (⊤ : ℕ∞)) x

private def seeleySmoothFun {n : ℕ} (hn : 2 ≤ n)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if 0 ≤ coord0 hn x then φ x else seeleyNegFun hn φ x

private theorem contDiff_seeleySmoothFun {n : ℕ} (hn : 2 ≤ n)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    ContDiff ℝ ∞ (seeleySmoothFun hn φ) := by
  obtain ⟨hneg_cd, hneg_it⟩ := contDiff_and_iteratedFDeriv_seeleyNegFun hn φ
  rw [contDiff_infty]
  intro m
  refine (contDiff_piecewise_halfSpace hn m (φ.contDiff.of_le (by simp))
    (hneg_cd.of_le (by simp)) fun j _ x hx ↦ ?_).1
  rw [hneg_it j x]
  ext v
  have hsum : Summable (fun k : ℕ ↦ seeleyWeight k •
      (iteratedFDeriv ℝ j (φ : EuclideanSpace ℝ (Fin n) → ℝ)
        (seeleyScale hn k x)).compContinuousLinearMap
          (fun _ ↦ (seeleyScale hn k).toContinuousLinearMap)) := by
    refine Summable.of_norm_bounded
      (g := fun k ↦ (‖iteratedFDeriv ℝ j (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ *
        (|seeleyWeight k| * ((2 : ℝ) ^ k) ^ j)))
      ((summable_abs_seeleyWeight_mul_pow j).mul_left _) fun k ↦ ?_
    rw [seeleyScale_eq_self_of_coord0_eq_zero hn k hx, norm_smul, Real.norm_eq_abs]
    have hcomp := ((iteratedFDeriv ℝ j (φ : EuclideanSpace ℝ (Fin n) → ℝ)
      x).norm_compContinuousLinearMap_le (fun _ ↦ (seeleyScale hn k).toContinuousLinearMap))
    have hprod : ∏ _ : Fin j, ‖(seeleyScale hn k).toContinuousLinearMap‖ ≤ ((2 : ℝ) ^ k) ^ j := by
      calc
        ∏ _ : Fin j, ‖(seeleyScale hn k).toContinuousLinearMap‖
            ≤ ∏ _ : Fin j, (2 : ℝ) ^ k :=
              prod_le_prod_nonneg (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ opNorm_seeleyScale_le hn k
        _ = ((2 : ℝ) ^ k) ^ j := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hle := hcomp.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
    calc
      |seeleyWeight k| *
          ‖(iteratedFDeriv ℝ j (φ : EuclideanSpace ℝ (Fin n) → ℝ) x).compContinuousLinearMap
            (fun _ ↦ (seeleyScale hn k).toContinuousLinearMap)‖
          ≤ |seeleyWeight k| *
              (‖iteratedFDeriv ℝ j (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ * ((2 : ℝ) ^ k) ^ j) :=
            mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      _ = ‖iteratedFDeriv ℝ j (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ *
            (|seeleyWeight k| * ((2 : ℝ) ^ k) ^ j) := by ring
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin n)) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin n)) ℝ v
  change ev (iteratedFDeriv ℝ j (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) = ev _
  rw [ev.map_tsum hsum]
  have hterm : ∀ k : ℕ,
      ev (seeleyWeight k • (iteratedFDeriv ℝ j (φ : EuclideanSpace ℝ (Fin n) → ℝ)
        (seeleyScale hn k x)).compContinuousLinearMap
          (fun _ ↦ (seeleyScale hn k).toContinuousLinearMap)) =
      seeleyWeight k * (-((2 : ℝ) ^ k)) ^ 0 *
        iteratedFDeriv ℝ j (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
          (fun i ↦ seeleyScale hn k (v i)) := by
    intro k
    rw [seeleyScale_eq_self_of_coord0_eq_zero hn k hx, pow_zero, mul_one]
    simp [ev, smul_eq_mul]
  simp_rw [hterm]
  exact (seeley_multilinear_sum hn j 0 _ v).symm

private theorem hasCompactSupport_seeleySmoothFun {n : ℕ} (hn : 2 ≤ n)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    HasCompactSupport (seeleySmoothFun hn φ) := by
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R) ?_
  intro x hx
  by_contra hxR
  have hnorm : R < ‖x‖ := by
    simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hxR
  apply hx
  by_cases h0 : 0 ≤ coord0 hn x
  · simp only [seeleySmoothFun, h0, ↓reduceIte]
    by_contra hne
    have := hR (subset_tsupport _ hne)
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  · simp only [seeleySmoothFun, h0, ↓reduceIte, seeleyNegFun]
    have hzero : ∀ k, seeleyWeight k * φ (seeleyScale hn k x) = 0 := by
      intro k
      have hφ0 : φ (seeleyScale hn k x) = 0 := by
        by_contra hne
        have := hR (subset_tsupport _ hne)
        rw [Metric.mem_closedBall, dist_zero_right] at this
        linarith [norm_le_norm_seeleyScale hn k x]
      rw [hφ0, mul_zero]
    simp [hzero]

/-- Half-space Seeley extension on global test functions `𝓓(ℝⁿ, ℝ)`: agrees with `φ` on
`{x₀ ≥ 0}` and extends smoothly across `{x₀ = 0}` with compact support. -/
def seeleySmooth {n : ℕ} (hn : 2 ≤ n) :
    𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) →ₗ[ℝ]
      𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) where
  toFun φ :=
    TestFunction.mk (seeleySmoothFun hn φ)
      (contDiff_seeleySmoothFun hn φ)
      (hasCompactSupport_seeleySmoothFun hn φ)
      (subset_univ _)
  map_add' φ ψ := by
    ext x
    change seeleySmoothFun hn (φ + ψ) x = seeleySmoothFun hn φ x + seeleySmoothFun hn ψ x
    by_cases h0 : 0 ≤ coord0 hn x
    · simp only [seeleySmoothFun, h0, ↓reduceIte]
      rfl
    · simp only [seeleySmoothFun, h0, ↓reduceIte, seeleyNegFun]
      have hsum : ∀ f : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
          Summable (fun k : ℕ ↦ seeleyWeight k * f (seeleyScale hn k x)) := by
        intro f
        obtain ⟨B, hB⟩ := f.continuous.bounded_above_of_compact_support f.hasCompactSupport
        refine Summable.of_norm_bounded
          (g := fun k ↦ max B 0 * (|seeleyWeight k| * ((2 : ℝ) ^ k) ^ 0))
          ((summable_abs_seeleyWeight_mul_pow 0).mul_left _) fun k ↦ ?_
        rw [pow_zero, mul_one, Real.norm_eq_abs, abs_mul]
        calc
          |seeleyWeight k| * |f (seeleyScale hn k x)|
              ≤ |seeleyWeight k| * max B 0 :=
                mul_le_mul_of_nonneg_left ((hB _).trans (le_max_left _ _)) (abs_nonneg _)
          _ = max B 0 * |seeleyWeight k| := mul_comm _ _
      have hadd : ∀ k, seeleyWeight k * (φ + ψ) (seeleyScale hn k x) =
          seeleyWeight k * φ (seeleyScale hn k x) + seeleyWeight k * ψ (seeleyScale hn k x) :=
        fun k ↦ mul_add _ _ _
      simp_rw [hadd]
      exact Summable.tsum_add (hsum φ) (hsum ψ)
  map_smul' c φ := by
    ext x
    change seeleySmoothFun hn (c • φ) x = c * seeleySmoothFun hn φ x
    by_cases h0 : 0 ≤ coord0 hn x
    · simp only [seeleySmoothFun, h0, ↓reduceIte]
      rfl
    · simp only [seeleySmoothFun, h0, ↓reduceIte, seeleyNegFun]
      rw [← tsum_mul_left]
      congr 1; ext k
      change seeleyWeight k * (c * φ (seeleyScale hn k x)) =
        c * (seeleyWeight k * φ (seeleyScale hn k x))
      ring

theorem seeleySmooth_eq_of_mem_halfSpaceN {n : ℕ} (hn : 2 ≤ n)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ))
    {x : EuclideanSpace ℝ (Fin n)} (hx : 0 ≤ coord0 hn x) :
    seeleySmooth hn φ x = φ x := by
  simp [seeleySmooth, seeleySmoothFun, hx]

private theorem volume_coord0_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) {x | coord0 hn x = 0} = 0 := by
  have hne : LinearMap.ker (coord0 hn : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ) ∈
        LinearMap.ker (coord0 hn : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) := by
      rw [htop]; trivial
    rw [LinearMap.mem_ker] at hmem
    have h0 : coord0 hn (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)) = 0 := hmem
    have h1 : coord0 hn (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)) = 1 := by
      rw [coord0_apply hn]
      simp
    linarith
  have hset : {x : EuclideanSpace ℝ (Fin n) | coord0 hn x = 0} =
      (LinearMap.ker (coord0 hn : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) :
        Set (EuclideanSpace ℝ (Fin n))) := rfl
  rw [hset]
  exact Measure.addHaar_submodule (volume : Measure (EuclideanSpace ℝ (Fin n)))
    (LinearMap.ker (coord0 hn : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ)) hne

private theorem ennreal_iSup_rpow {f : ℕ → ℝ≥0∞} {r : ℝ} (hr : 0 < r) :
    (⨆ N, f N) ^ r = ⨆ N, (f N) ^ r := by
  refine le_antisymm ?_ (iSup_le fun N ↦ ENNReal.rpow_le_rpow (le_iSup f N) hr.le)
  have h1 : ⨆ N, f N ≤ (⨆ N, (f N) ^ r) ^ r⁻¹ := by
    refine iSup_le fun N ↦ ?_
    calc
      f N = ((f N) ^ r) ^ r⁻¹ := by
        rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hr.ne', ENNReal.rpow_one]
      _ ≤ (⨆ M, (f M) ^ r) ^ r⁻¹ :=
        ENNReal.rpow_le_rpow (le_iSup (fun M ↦ (f M) ^ r) N) (inv_nonneg.mpr hr.le)
  calc
    (⨆ N, f N) ^ r ≤ ((⨆ N, (f N) ^ r) ^ r⁻¹) ^ r := ENNReal.rpow_le_rpow h1 hr.le
    _ = ⨆ N, (f N) ^ r := by rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hr.ne', ENNReal.rpow_one]

private theorem eLpNorm_iteratedFDeriv_seeleySmooth_le {n : ℕ} (hn : 2 ≤ n) (m : ℕ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    eLpNorm (iteratedFDeriv ℝ m (seeleySmooth hn φ : EuclideanSpace ℝ (Fin n) → ℝ)) 2 volume ≤
      ENNReal.ofReal (1 + ∑' k : ℕ, |seeleyWeight k| * ((2 : ℝ) ^ k) ^ m) *
        eLpNorm (iteratedFDeriv ℝ m (φ : EuclideanSpace ℝ (Fin n) → ℝ)) 2
          (volume.restrict (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n)))) := by
  let H : Set (EuclideanSpace ℝ (Fin n)) := (halfSpaceN hn : Set (EuclideanSpace ℝ (Fin n)))
  let Hn : Set (EuclideanSpace ℝ (Fin n)) := {x | coord0 hn x < 0}
  have hH_meas : MeasurableSet H := (halfSpaceN hn).isOpen.measurableSet
  have hHn_open : IsOpen Hn := isOpen_lt (coord0 hn).continuous continuous_const
  have hHn_meas : MeasurableSet Hn := hHn_open.measurableSet
  have hdisj : Disjoint H Hn := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    change 0 < coord0 hn x at hx1
    change coord0 hn x < 0 at hx2
    linarith
  have hcompl_null : (volume : Measure (EuclideanSpace ℝ (Fin n))) (H ∪ Hn)ᶜ = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (volume_coord0_eq_zero hn)
    simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hx
    have h1 : ¬ 0 < coord0 hn x := hx.1
    have h2 : ¬ coord0 hn x < 0 := hx.2
    change coord0 hn x = 0
    linarith
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin n))) =
      volume.restrict H + volume.restrict Hn := by
    rw [← Measure.restrict_union hdisj hHn_meas, Measure.restrict_eq_self_of_ae_mem]
    exact ae_iff.mpr hcompl_null
  let G := iteratedFDeriv ℝ m (seeleySmooth hn φ : EuclideanSpace ℝ (Fin n) → ℝ)
  let F := iteratedFDeriv ℝ m (φ : EuclideanSpace ℝ (Fin n) → ℝ)
  have hG_meas : AEStronglyMeasurable G volume :=
    ((seeleySmooth hn φ).contDiff.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
  have hsplit : eLpNorm G 2 volume ≤
      eLpNorm G 2 (volume.restrict H) + eLpNorm G 2 (volume.restrict Hn) := by
    have hsq : eLpNorm G 2 volume ^ (2 : ℝ) =
        eLpNorm G 2 (volume.restrict H) ^ (2 : ℝ) +
          eLpNorm G 2 (volume.restrict Hn) ^ (2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hG_meas,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hG_meas.restrict,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hG_meas.restrict]
      simp only [ENNReal.toReal_ofNat, one_div]
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one, ENNReal.rpow_one,
        ENNReal.rpow_one]
      conv_lhs => rw [hvol]
      exact lintegral_add_measure _ _ _
    have hle2 : eLpNorm G 2 volume ^ (2 : ℝ) ≤
        (eLpNorm G 2 (volume.restrict H) + eLpNorm G 2 (volume.restrict Hn)) ^ (2 : ℝ) := by
      rw [hsq]
      have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
      rw [h2, ENNReal.rpow_natCast, ENNReal.rpow_natCast, ENNReal.rpow_natCast,
        add_sq, add_right_comm]
      exact le_self_add
    exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp hle2
  have hpos_part : eLpNorm G 2 (volume.restrict H) = eLpNorm F 2 (volume.restrict H) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem hH_meas] with x hx
    have hev : (seeleySmooth hn φ : EuclideanSpace ℝ (Fin n) → ℝ) =ᶠ[𝓝 x]
        (φ : EuclideanSpace ℝ (Fin n) → ℝ) := by
      filter_upwards [(halfSpaceN hn).isOpen.mem_nhds hx] with y hy
      exact seeleySmooth_eq_of_mem_halfSpaceN hn φ (le_of_lt hy)
    exact (hev.iteratedFDeriv ℝ m).eq_of_nhds
  obtain ⟨_, hneg_it⟩ := contDiff_and_iteratedFDeriv_seeleyNegFun hn φ
  let w : ℕ → ℝ := fun k ↦ |seeleyWeight k| * ((2 : ℝ) ^ k) ^ m
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ by positivity
  let term : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦ w k * ‖F (seeleyScale hn k x)‖
  have hterm_cont : ∀ k, Continuous (term k) := fun k ↦
    continuous_const.mul ((φ.contDiff.continuous_iteratedFDeriv (by simp)).comp
      (seeleyScale hn k).continuous).norm
  have hneg_ae : ∀ᵐ x ∂(volume.restrict Hn),
      ‖G x‖ₑ ≤ ∑' k : ℕ, ENNReal.ofReal (term k x) := by
    filter_upwards [ae_restrict_mem hHn_meas] with x hx
    have hev : (seeleySmooth hn φ : EuclideanSpace ℝ (Fin n) → ℝ) =ᶠ[𝓝 x] seeleyNegFun hn φ := by
      filter_upwards [hHn_open.mem_nhds hx] with y hy
      have hny : ¬ 0 ≤ coord0 hn y := not_le_of_gt hy
      simp only [seeleySmooth, LinearMap.coe_mk, AddHom.coe_mk, TestFunction.coe_mk,
        seeleySmoothFun, hny, ↓reduceIte]
    have hGx : G x = iteratedFDeriv ℝ m (seeleyNegFun hn φ) x :=
      (hev.iteratedFDeriv ℝ m).eq_of_nhds
    rw [hGx, hneg_it m x]
    have hterm_norm : ∀ k,
        ‖seeleyWeight k • (F (seeleyScale hn k x)).compContinuousLinearMap
          (fun _ ↦ (seeleyScale hn k).toContinuousLinearMap)‖ ≤ term k x := by
      intro k
      rw [norm_smul, Real.norm_eq_abs]
      have hcomp := (F (seeleyScale hn k x)).norm_compContinuousLinearMap_le
        (fun _ ↦ (seeleyScale hn k).toContinuousLinearMap)
      have hprod : ∏ _ : Fin m, ‖(seeleyScale hn k).toContinuousLinearMap‖ ≤ ((2 : ℝ) ^ k) ^ m := by
        calc
          ∏ _ : Fin m, ‖(seeleyScale hn k).toContinuousLinearMap‖
              ≤ ∏ _ : Fin m, (2 : ℝ) ^ k :=
                prod_le_prod_nonneg (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ opNorm_seeleyScale_le hn k
          _ = ((2 : ℝ) ^ k) ^ m := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      calc
        |seeleyWeight k| * ‖(F (seeleyScale hn k x)).compContinuousLinearMap
            (fun _ ↦ (seeleyScale hn k).toContinuousLinearMap)‖
            ≤ |seeleyWeight k| * (‖F (seeleyScale hn k x)‖ * ((2 : ℝ) ^ k) ^ m) :=
              mul_le_mul_of_nonneg_left
                (hcomp.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))) (abs_nonneg _)
        _ = term k x := by simp [term, w]; ring
    have htsum_bdd : Summable (fun k ↦ term k x) := by
      obtain ⟨B, hB⟩ :=
        (φ.contDiff.continuous_iteratedFDeriv (by simp)).bounded_above_of_compact_support
          (φ.hasCompactSupport.iteratedFDeriv m)
      refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hw_nn k) (norm_nonneg _)) (fun k ↦ ?_)
        ((summable_abs_seeleyWeight_mul_pow m).mul_right (max B 0))
      exact mul_le_mul_of_nonneg_left ((hB _).trans (le_max_left _ _)) (hw_nn k)
    have hnorm_sum : Summable (fun k ↦
        ‖seeleyWeight k • (F (seeleyScale hn k x)).compContinuousLinearMap
          (fun _ ↦ (seeleyScale hn k).toContinuousLinearMap)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_norm htsum_bdd
    have hnorm_le : ‖∑' k : ℕ, seeleyWeight k • (F (seeleyScale hn k x)).compContinuousLinearMap
        (fun _ ↦ (seeleyScale hn k).toContinuousLinearMap)‖ ≤ ∑' k : ℕ, term k x :=
      (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hterm_norm htsum_bdd)
    rw [← ofReal_norm, ← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (hw_nn k) (norm_nonneg _)) htsum_bdd]
    exact ENNReal.ofReal_le_ofReal hnorm_le
  have hneg_part : eLpNorm G 2 (volume.restrict Hn) ≤
      ENNReal.ofReal (∑' k : ℕ, w k) * eLpNorm F 2 (volume.restrict H) := by
    have hstep1 : eLpNorm G 2 (volume.restrict Hn) ≤
        eLpNorm (fun x ↦ ∑' k : ℕ, ENNReal.ofReal (term k x)) 2 (volume.restrict Hn) :=
      eLpNorm_mono_eNorm_ae hG_meas.restrict hneg_ae
    refine hstep1.trans ?_
    have hsup : ∀ x, (∑' k : ℕ, ENNReal.ofReal (term k x)) =
        ⨆ N : ℕ, ∑ k ∈ Finset.range N, ENNReal.ofReal (term k x) :=
      fun x ↦ ENNReal.tsum_eq_iSup_nat
    have htsum_meas : AEMeasurable (fun x ↦ ∑' k : ℕ, ENNReal.ofReal (term k x))
        (volume.restrict Hn) := by
      rw [funext hsup]
      exact (Measurable.iSup fun N ↦
        Finset.measurable_sum _ fun k _ ↦ (hterm_cont k).measurable.ennreal_ofReal).aemeasurable
    have hlint : eLpNorm (fun x ↦ ∑' k : ℕ, ENNReal.ofReal (term k x)) 2 (volume.restrict Hn) ≤
        ⨆ N : ℕ, eLpNorm (fun x ↦ ∑ k ∈ Finset.range N, term k x) 2 (volume.restrict Hn) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        htsum_meas.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, one_div]
      have hconv : (∫⁻ x, ‖∑' k : ℕ, ENNReal.ofReal (term k x)‖ₑ ^ (2 : ℝ) ∂volume.restrict Hn) =
          ⨆ N : ℕ, ∫⁻ x, (∑ k ∈ Finset.range N, ENNReal.ofReal (term k x)) ^ (2 : ℝ)
            ∂volume.restrict Hn := by
        have hen : ∀ x, ‖∑' k : ℕ, ENNReal.ofReal (term k x)‖ₑ =
            ∑' k : ℕ, ENNReal.ofReal (term k x) := fun _ ↦ rfl
        simp_rw [hen, hsup]
        have hpow_sup : ∀ x,
            (⨆ N : ℕ, ∑ k ∈ Finset.range N, ENNReal.ofReal (term k x)) ^ (2 : ℝ) =
            ⨆ N : ℕ, (∑ k ∈ Finset.range N, ENNReal.ofReal (term k x)) ^ (2 : ℝ) :=
          fun _ ↦ ennreal_iSup_rpow (by norm_num)
        simp_rw [hpow_sup]
        exact lintegral_iSup
          (fun N ↦ (Finset.measurable_sum _ fun k _ ↦
            (hterm_cont k).measurable.ennreal_ofReal).pow_const _)
          (fun N M hNM x ↦ ENNReal.rpow_le_rpow
            (Finset.sum_le_sum_of_subset (Finset.range_mono hNM)) (by norm_num))
      rw [hconv, ennreal_iSup_rpow (by norm_num)]
      refine iSup_mono fun N ↦ le_of_eq ?_
      have hfin_meas : AEStronglyMeasurable (fun x ↦ ∑ k ∈ Finset.range N, term k x)
          (volume.restrict Hn) :=
        (Finset.measurable_sum _ fun k _ ↦ (hterm_cont k).measurable).aestronglyMeasurable
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hfin_meas]
      simp only [ENNReal.toReal_ofNat, one_div]
      congr 1
      refine lintegral_congr fun x ↦ ?_
      have hnn : ∀ k, 0 ≤ term k x := fun k ↦ mul_nonneg (hw_nn k) (norm_nonneg _)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hnn k),
        Real.eNorm_eq_ofReal (Finset.sum_nonneg fun k _ ↦ hnn k)]
    refine hlint.trans (iSup_le fun N ↦ ?_)
    have htri : eLpNorm (fun x ↦ ∑ k ∈ Finset.range N, term k x) 2 (volume.restrict Hn) ≤
        ∑ k ∈ Finset.range N, eLpNorm (term k) 2 (volume.restrict Hn) := by
      have hfn : (fun x ↦ ∑ k ∈ Finset.range N, term k x) = ∑ k ∈ Finset.range N, term k := by
        funext x; exact (Finset.sum_apply x _ _).symm
      rw [hfn]
      exact eLpNorm_sum_le (s := Finset.range N) (f := term) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    refine htri.trans ?_
    have hterm_lp : ∀ k, eLpNorm (term k) 2 (volume.restrict Hn) ≤
        ENNReal.ofReal (w k) * eLpNorm F 2 (volume.restrict H) := by
      intro k
      have hconst : eLpNorm (term k) 2 (volume.restrict Hn) =
          ENNReal.ofReal (w k) * eLpNorm (fun x ↦ ‖F (seeleyScale hn k x)‖) 2
            (volume.restrict Hn) := by
        have hsmul : term k = w k • (fun x ↦ ‖F (seeleyScale hn k x)‖) := rfl
        rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal (hw_nn k)]
      rw [hconst]
      gcongr
      have hpre := Measure.eLpNorm_comp_continuousLinearEquiv_restrict_preimage
        (volume : Measure (EuclideanSpace ℝ (Fin n))) (fun x ↦ ‖F x‖) (seeleyScale hn k) 2
        (s := H)
      rw [preimage_halfSpaceN_seeleyScale hn k] at hpre
      change eLpNorm ((fun x ↦ ‖F x‖) ∘ seeleyScale hn k) 2 (volume.restrict Hn) ≤ _
      rw [hpre, eLpNorm_norm F
        (φ.contDiff.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable]
      have hdet : ENNReal.ofReal |(LinearMap.det ((seeleyScale hn k :
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))⁻¹| ^
            (1 / (2 : ℝ≥0∞)).toReal ≤ 1 := by
        rw [abs_inv, abs_det_seeleyScale hn k]
        refine ENNReal.rpow_le_one ?_ (by positivity)
        rw [ENNReal.ofReal_le_one]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      calc
        ENNReal.ofReal |(LinearMap.det ((seeleyScale hn k :
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
            EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))⁻¹| ^
              (1 / (2 : ℝ≥0∞)).toReal * eLpNorm F 2 (volume.restrict H)
            ≤ 1 * eLpNorm F 2 (volume.restrict H) := by gcongr
        _ = eLpNorm F 2 (volume.restrict H) := one_mul _
    calc
      ∑ k ∈ Finset.range N, eLpNorm (term k) 2 (volume.restrict Hn)
          ≤ ∑ k ∈ Finset.range N, ENNReal.ofReal (w k) * eLpNorm F 2 (volume.restrict H) :=
            Finset.sum_le_sum fun k _ ↦ hterm_lp k
      _ = (∑ k ∈ Finset.range N, ENNReal.ofReal (w k)) * eLpNorm F 2 (volume.restrict H) := by
            rw [Finset.sum_mul]
      _ ≤ ENNReal.ofReal (∑' k : ℕ, w k) * eLpNorm F 2 (volume.restrict H) := by
            gcongr
            rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hw_nn k)]
            exact ENNReal.ofReal_le_ofReal
              ((summable_abs_seeleyWeight_mul_pow m).sum_le_tsum _ fun k _ ↦ hw_nn k)
  calc
    eLpNorm G 2 volume
        ≤ eLpNorm G 2 (volume.restrict H) + eLpNorm G 2 (volume.restrict Hn) := hsplit
    _ ≤ eLpNorm F 2 (volume.restrict H) +
          ENNReal.ofReal (∑' k : ℕ, w k) * eLpNorm F 2 (volume.restrict H) := by
        rw [hpos_part]; gcongr
    _ = (1 + ENNReal.ofReal (∑' k : ℕ, w k)) * eLpNorm F 2 (volume.restrict H) := by
        rw [add_mul, one_mul]
    _ = ENNReal.ofReal (1 + ∑' k : ℕ, w k) * eLpNorm F 2 (volume.restrict H) := by
        rw [ENNReal.ofReal_add zero_le_one (tsum_nonneg hw_nn), ENNReal.ofReal_one]

/-- **Half-space `W^{m,2}` bound for `seeleySmooth`**: for every `m : ℕ`, there is `C ≥ 0` such
that `‖seeleySmooth hn φ‖_{W^{m,2}(ℝⁿ)} ≤ C ‖φ|_{H}‖_{W^{m,2}(H)}` for all `φ ∈ 𝓓(ℝⁿ, ℝ)`. -/
theorem norm_ofTestFunctionₗ_seeleySmooth_le {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
      ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2) m
          (seeleySmooth hn φ)‖ ≤
        C * ‖Wkp.restrictL (le_top : halfSpaceN hn ≤ ⊤) m
          (Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2) m
            φ)‖ := by
  let C : ℝ := ∑ i ∈ Finset.range (m + 1), (1 + ∑' k : ℕ, |seeleyWeight k| * ((2 : ℝ) ^ k) ^ i)
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦
    add_nonneg zero_le_one (tsum_nonneg fun k ↦ by positivity)
  refine ⟨C, hC, fun φ ↦ ?_⟩
  let topO : Opens (EuclideanSpace ℝ (Fin n)) := ⊤
  let w := Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2) m
    (seeleySmooth hn φ)
  let u := Wkp.restrictL (le_top : halfSpaceN hn ≤ ⊤) m
    (Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2) m φ)
  have hw_ae : (Wkp.value m w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (topO : Set _)]
      (seeleySmooth hn φ : EuclideanSpace ℝ (Fin n) → ℝ) := by
    rw [Wkp.value_ofTestFunctionₗ]
    exact testFunctionLp_apply_ae 2 (seeleySmooth hn φ)
  have htop_ae :
      (Wkp.value m (Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (p := 2) m φ) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
        (φ : EuclideanSpace ℝ (Fin n) → ℝ) := by
    rw [Wkp.value_ofTestFunctionₗ, Filter.EventuallyEq]
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      testFunctionLp_apply_ae (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) 2 φ
  have hu_ae :
      (Wkp.value m u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (halfSpaceN hn : Set _)]
        (φ : EuclideanSpace ℝ (Fin n) → ℝ) := by
    filter_upwards [Wkp.value_restrictL_ae (le_top : halfSpaceN hn ≤ ⊤) m
        (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) m φ),
      ae_restrict_of_ae htop_ae] with x hx1 hx2
    exact hx1.trans hx2
  have hsum := Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn m w
    ((seeleySmooth hn φ).contDiff.of_le (by simp)).contDiffOn hw_ae
  refine hsum.trans ?_
  calc
    ∑ i ∈ Finset.range (m + 1),
        lpNorm (iteratedFDeriv ℝ i (seeleySmooth hn φ : EuclideanSpace ℝ (Fin n) → ℝ)) 2
          (volume.restrict (topO : Set _))
        ≤ ∑ i ∈ Finset.range (m + 1),
            (1 + ∑' k : ℕ, |seeleyWeight k| * ((2 : ℝ) ^ k) ^ i) * ‖u‖ := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hcoef_nn : 0 ≤ 1 + ∑' k : ℕ, |seeleyWeight k| * ((2 : ℝ) ^ k) ^ i :=
        add_nonneg zero_le_one (tsum_nonneg fun k ↦ by positivity)
      have hfin : eLpNorm (iteratedFDeriv ℝ i (φ : EuclideanSpace ℝ (Fin n) → ℝ)) 2
          (volume.restrict (halfSpaceN hn : Set _)) ≠ (⊤ : ℝ≥0∞) :=
        (Wkp.memLp_iteratedFDeriv_of_contDiffOn m u (φ.contDiff.of_le (by simp)).contDiffOn
          hu_ae i him).eLpNorm_ne_top
      have he := eLpNorm_iteratedFDeriv_seeleySmooth_le hn i φ
      have hreal : lpNorm (iteratedFDeriv ℝ i (seeleySmooth hn φ : EuclideanSpace ℝ (Fin n) → ℝ)) 2
          (volume.restrict (topO : Set _)) ≤
          (1 + ∑' k : ℕ, |seeleyWeight k| * ((2 : ℝ) ^ k) ^ i) *
            lpNorm (iteratedFDeriv ℝ i (φ : EuclideanSpace ℝ (Fin n) → ℝ)) 2
              (volume.restrict (halfSpaceN hn : Set _)) := by
        simp only [lpNorm, topO, Opens.coe_top, Measure.restrict_univ]
        have hmul_ne : ENNReal.ofReal (1 + ∑' k : ℕ, |seeleyWeight k| * ((2 : ℝ) ^ k) ^ i) *
            eLpNorm (iteratedFDeriv ℝ i (φ : EuclideanSpace ℝ (Fin n) → ℝ)) 2
              (volume.restrict (halfSpaceN hn : Set _)) ≠ (⊤ : ℝ≥0∞) :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
        have htr := ENNReal.toReal_mono hmul_ne he
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcoef_nn] at htr
      exact hreal.trans (mul_le_mul_of_nonneg_left
        (Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn m u (φ.contDiff.of_le (by simp)).contDiffOn
          hu_ae i him) hcoef_nn)
    _ = C * ‖u‖ := by rw [Finset.sum_mul]

end TauCeti.PDE
