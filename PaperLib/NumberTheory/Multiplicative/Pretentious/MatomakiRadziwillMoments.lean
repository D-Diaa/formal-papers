/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Pretentious.MaynardTaoCore.MatomakiRadziwill
public import PaperLib.NumberTheory.Pretentious.MaynardTaoCore.MatomakiRadziwillBilinear
public import PaperLib.NumberTheory.Sieve.ContinuousLargeSieve

import PaperLib.NumberTheory.Multiplicative.Pretentious.IterationCore
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Moments and Large-Values Bounds for Prime Dirichlet Polynomials

This module proves the `lcm` product $L^2$ mean-square bound and the Gallagher Sobolev
`1`-well-spaced large-values count for `Pretentious.primeDirichletPoly`.
-/

open scoped BigOperators ENNReal
open MeasureTheory Filter

namespace PaperLib.Pretentious

public section

noncomputable section

/-! ### Section 2: Product-Polynomial `lcm` $L^2$ Bound -/

/-- Mean-square $L^2$ bound for `P_S(t)^r * M(t)` over `[-T, T]`, obtained by expanding the
product as a single Dirichlet polynomial and diagonalizing pairs of prime tuples via `lcm`. -/
theorem integral_primeDirichletPoly_pow_mul_dirichletPoly_sq_le
    (S : Finset ℕ) (f : ℕ → ℂ) (R r M : ℕ) (b : ℕ → ℂ) {T : ℝ}
    (hR : 1 ≤ R) (hr : 1 ≤ r) (hM : 1 ≤ M) (hT : 0 ≤ T)
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_sub : S ⊆ Finset.Ioc R (2 * R))
    (hf : ∀ p ∈ S, ‖f p‖ ≤ 1)
    (hb : ∀ m ∈ Finset.Ioc M (4 * M), ‖b m‖ ≤ 1 / (m : ℝ)) :
    (∫ t in Set.Icc (-T) T,
        ‖Pretentious.primeDirichletPoly S f t ^ r *
          LargeSieve.dirichletPoly (Finset.Ioc M (4 * M)) b t‖ ^ 2) ≤
      32 * (2 * T + (((2 * R) ^ r * (4 * M) : ℕ) : ℝ)) / ((R : ℝ) ^ r * (M : ℝ)) *
        ((r : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ r *
        (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ r := by
  classical
  have _ := hr
  set N : ℕ := (2 * R) ^ r * (4 * M)
  set U := Fintype.piFinset (fun _ : Fin r ↦ S)
  set I_M := Finset.Ioc M (4 * M)
  set d : (Fin r → ℕ) → ℕ := fun v ↦ ∏ i : Fin r, v i
  set a : ℕ → ℂ := fun n ↦
    ∑ v ∈ U, ∑ m ∈ I_M with d v * m = n, (∏ i : Fin r, (f (v i) / (v i : ℂ))) * b m
  have hd_ge : ∀ v ∈ U, R ^ r ≤ d v := fun v hv ↦ by
    have hvS : ∀ i : Fin r, v i ∈ S := Fintype.mem_piFinset.mp hv
    calc R ^ r = ∏ _i : Fin r, R := by simp
      _ ≤ ∏ i : Fin r, v i := Finset.prod_le_prod fun i _ ↦
          (Finset.mem_Ioc.mp (hS_sub (hvS i))).1.le
  have hd_le : ∀ v ∈ U, d v ≤ (2 * R) ^ r := fun v hv ↦ by
    have hvS : ∀ i : Fin r, v i ∈ S := Fintype.mem_piFinset.mp hv
    calc ∏ i : Fin r, v i ≤ ∏ _i : Fin r, (2 * R) :=
          Finset.prod_le_prod fun i _ ↦ (Finset.mem_Ioc.mp (hS_sub (hvS i))).2
      _ = (2 * R) ^ r := by simp
  have hd_pos : ∀ v ∈ U, 1 ≤ d v := fun v hv ↦
    le_trans (one_le_pow₀ hR) (hd_ge v hv)
  have hd_ne : ∀ v ∈ U, d v ≠ 0 := fun v hv ↦ by have := hd_pos v hv; omega
  have hprod_eq : ∀ t : ℝ,
      Pretentious.primeDirichletPoly S f t ^ r * LargeSieve.dirichletPoly I_M b t =
        LargeSieve.dirichletPoly (Finset.Icc 1 N) a t := fun t ↦ by
    have hM_pos : ∀ m ∈ I_M, 1 ≤ m := fun m hm ↦ by
      have := (Finset.mem_Ioc.mp hm).1; omega
    have hmaps : ∀ x ∈ U ×ˢ I_M, d x.1 * x.2 ∈ Finset.Icc 1 N := fun x hx ↦ by
      obtain ⟨hv, hm⟩ := Finset.mem_product.mp hx
      refine Finset.mem_Icc.mpr ⟨Nat.mul_pos (hd_pos x.1 hv) (hM_pos x.2 hm), ?_⟩
      exact Nat.mul_le_mul (hd_le x.1 hv) (Finset.mem_Ioc.mp hm).2
    rw [Pretentious.primeDirichletPoly_def, Finset.sum_pow',
      LargeSieve.dirichletPoly_eq_sum_cpow hM_pos,
      LargeSieve.dirichletPoly_eq_sum_cpow (fun n hn ↦ (Finset.mem_Icc.mp hn).1),
      Finset.sum_mul_sum, ← Finset.sum_product',
      ← Finset.sum_fiberwise_of_maps_to (s := U ×ˢ I_M) (t := Finset.Icc 1 N)
        (g := fun x : (Fin r → ℕ) × ℕ ↦ d x.1 * x.2) hmaps]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [show a n * (n : ℂ) ^ (-Complex.I * (t : ℂ)) =
        ∑ x ∈ (U ×ˢ I_M).filter (fun x ↦ d x.1 * x.2 = n),
          ((∏ i : Fin r, (f (x.1 i) / (x.1 i : ℂ))) * b x.2) *
            (n : ℂ) ^ (-Complex.I * (t : ℂ)) by
      rw [Finset.sum_mul, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    obtain ⟨hx_mem, hxn⟩ := Finset.mem_filter.mp hx
    obtain ⟨hv, _⟩ := Finset.mem_product.mp hx_mem
    have hvS : ∀ i : Fin r, x.1 i ∈ S := Fintype.mem_piFinset.mp hv
    have hfactor : ∀ i : Fin r,
        f (x.1 i) * (x.1 i : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) =
          (f (x.1 i) / (x.1 i : ℂ)) * (x.1 i : ℂ) ^ (-Complex.I * (t : ℂ)) := fun i ↦ by
      have hne : (x.1 i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hS_prime _ (hvS i)).ne_zero
      rw [show -(1 : ℂ) - Complex.I * (t : ℂ) = -(1 : ℂ) + (-Complex.I * (t : ℂ)) by ring,
        Complex.cpow_add _ _ hne, Complex.cpow_neg_one, div_eq_mul_inv]
      ring
    simp_rw [hfactor, Finset.prod_mul_distrib, ← cpow_prod_neg_I_mul]
    rw [← hxn, Nat.cast_mul]
    have hcmul := Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg (d x.1))
      (Nat.cast_nonneg x.2) (-Complex.I * (t : ℂ))
    simp only [Complex.ofReal_natCast] at hcmul
    rw [hcmul]
    ring
  have hmv : (∫ t in Set.Icc (-T) T,
        ‖Pretentious.primeDirichletPoly S f t ^ r * LargeSieve.dirichletPoly I_M b t‖ ^ 2) ≤
      16 * (2 * T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
    simp_rw [hprod_eq]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have h1 := Pretentious.integral_dirichletPoly_Icc_norm_sq_le N a (by linarith : -T ≤ T)
    rwa [show T - -T = 2 * T by ring] at h1
  have ha_norm : ∀ n ∈ Finset.Icc 1 N,
      ‖a n‖ ≤ ∑ v ∈ U, if d v ∣ n ∧ d v * M < n then (1 : ℝ) / (n : ℝ) else 0 := fun n _ ↦ by
    calc ‖a n‖ ≤ ∑ v ∈ U,
          ‖∑ m ∈ I_M with d v * m = n,
            (∏ i : Fin r, (f (v i) / (v i : ℂ))) * b m‖ := norm_sum_le _ _
      _ ≤ ∑ v ∈ U, if d v ∣ n ∧ d v * M < n then (1 : ℝ) / (n : ℝ) else 0 := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          set Fv := I_M.filter (fun m ↦ d v * m = n)
          by_cases hne : Fv.Nonempty
          · obtain ⟨m₀, hm₀⟩ := hne
            have hm₀_mem := (Finset.mem_filter.mp hm₀).1
            have hm₀_eq := (Finset.mem_filter.mp hm₀).2
            have hcond : d v ∣ n ∧ d v * M < n :=
              ⟨⟨m₀, hm₀_eq.symm⟩, hm₀_eq ▸ Nat.mul_lt_mul_of_pos_left
                (Finset.mem_Ioc.mp hm₀_mem).1 (hd_pos v hv)⟩
            have hsing : Fv = {m₀} := by
              ext m; simp only [Fv, Finset.mem_filter, Finset.mem_singleton]
              refine ⟨fun ⟨_, hmeq⟩ ↦ Nat.eq_of_mul_eq_mul_left (hd_pos v hv)
                (hmeq.trans hm₀_eq.symm), fun h ↦ h ▸ ⟨hm₀_mem, hm₀_eq⟩⟩
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, hsing, Finset.sum_singleton,
              norm_mul, norm_prod]
            have hvS : ∀ i : Fin r, v i ∈ S := Fintype.mem_piFinset.mp hv
            have hprod_le : ∏ i : Fin r, ‖f (v i) / (v i : ℂ)‖ ≤ 1 / (d v : ℝ) := by
              calc ∏ i : Fin r, ‖f (v i) / (v i : ℂ)‖
                  ≤ ∏ i : Fin r, (1 / (v i : ℝ)) := by
                    gcongr with i
                    rw [norm_div, Complex.norm_natCast]
                    exact div_le_div_of_nonneg_right (hf _ (hvS i)) (Nat.cast_nonneg _)
                _ = 1 / (d v : ℝ) := by simp [d]
            have hn_eq : (n : ℝ) = (d v : ℝ) * (m₀ : ℝ) := by exact_mod_cast hm₀_eq.symm
            calc (∏ i : Fin r, ‖f (v i) / (v i : ℂ)‖) * ‖b m₀‖
                ≤ (1 / (d v : ℝ)) * (1 / (m₀ : ℝ)) :=
                  mul_le_mul hprod_le (hb m₀ hm₀_mem) (norm_nonneg _) (by positivity)
              _ = 1 / (n : ℝ) := by rw [hn_eq]; ring
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]
            split_ifs <;> positivity
  have hsum_a_sq : ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 ≤
      (2 / ((R : ℝ) ^ r * (M : ℝ))) *
        ∑ v ∈ U, ∑ v' ∈ U, (1 : ℝ) / (Nat.lcm (d v) (d v') : ℝ) := by
    have hsq_step : ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 ≤
        ∑ v ∈ U, ∑ v' ∈ U,
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ Nat.lcm (d v) (d v') ∣ n ∧ d v * M < n),
            (1 : ℝ) / (n : ℝ) ^ 2 := by
      have h1 : ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 ≤
          ∑ n ∈ Finset.Icc 1 N, ∑ v ∈ U, ∑ v' ∈ U,
            if Nat.lcm (d v) (d v') ∣ n ∧ d v * M < n then (1 : ℝ) / (n : ℝ) ^ 2 else 0 := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        calc ‖a n‖ ^ 2
            ≤ (∑ v ∈ U, if d v ∣ n ∧ d v * M < n then (1 : ℝ) / (n : ℝ) else 0) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (ha_norm n hn) 2
          _ = ∑ v ∈ U, ∑ v' ∈ U,
                (if d v ∣ n ∧ d v * M < n then (1 : ℝ) / (n : ℝ) else 0) *
                (if d v' ∣ n ∧ d v' * M < n then (1 : ℝ) / (n : ℝ) else 0) := by
              rw [sq, Finset.sum_mul_sum]
          _ ≤ ∑ v ∈ U, ∑ v' ∈ U,
                if Nat.lcm (d v) (d v') ∣ n ∧ d v * M < n then (1 : ℝ) / (n : ℝ) ^ 2 else 0 := by
              refine Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun v' _ ↦ ?_
              by_cases h1 : d v ∣ n ∧ d v * M < n
              · by_cases h2 : d v' ∣ n ∧ d v' * M < n
                · have h3 : Nat.lcm (d v) (d v') ∣ n ∧ d v * M < n :=
                    ⟨Nat.lcm_dvd h1.1 h2.1, h1.2⟩
                  simp only [h1, h2, h3, and_self, ↓reduceIte]
                  rw [show (1 / (n : ℝ)) * (1 / (n : ℝ)) = 1 / (n : ℝ) ^ 2 by ring]
                · simp only [h1, h2, ↓reduceIte, mul_zero]; split_ifs <;> positivity
              · simp only [h1, ↓reduceIte, zero_mul]; split_ifs <;> positivity
      refine le_trans h1 ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun v' _ ↦ ?_
      rw [Finset.sum_filter]
    refine le_trans hsq_step ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v' hv' ↦ ?_
    have hlcm_pos : 1 ≤ Nat.lcm (d v) (d v') :=
      Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hd_ne v hv) (hd_ne v' hv'))
    have hN₀_pos : 1 ≤ d v * M := Nat.mul_pos (hd_pos v hv) hM
    calc ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ Nat.lcm (d v) (d v') ∣ n ∧ d v * M < n),
            (1 : ℝ) / (n : ℝ) ^ 2
        ≤ 2 / ((Nat.lcm (d v) (d v') : ℝ) * ((d v * M : ℕ) : ℝ)) :=
          sum_inv_sq_filter_dvd_gt_le hlcm_pos hN₀_pos N
      _ ≤ 2 / ((Nat.lcm (d v) (d v') : ℝ) * ((R : ℝ) ^ r * (M : ℝ))) := by
          have hge : (R : ℝ) ^ r * (M : ℝ) ≤ ((d v * M : ℕ) : ℝ) := by
            push_cast
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd_ge v hv) (Nat.cast_nonneg M)
          gcongr
      _ = (2 / ((R : ℝ) ^ r * (M : ℝ))) * (1 / (Nat.lcm (d v) (d v') : ℝ)) := by ring
  have hlcm_sum : ∑ v ∈ U, ∑ v' ∈ U, (1 : ℝ) / (Nat.lcm (d v) (d v') : ℝ) ≤
      ((r : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ r * (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ r := by
    have hinner : ∀ v ∈ U, ∑ v' ∈ U, (1 : ℝ) / (Nat.lcm (d v) (d v') : ℝ) ≤
        (1 / (d v : ℝ)) * ((r : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ r := fun v hv ↦ by
      have hgcd_split : ∀ v' ∈ U,
          (1 : ℝ) / (Nat.lcm (d v) (d v') : ℝ) ≤
            (1 / (d v : ℝ)) * ∏ i : Fin r, ((Nat.gcd (d v) (v' i) : ℝ) / (v' i : ℝ)) :=
        fun v' hv' ↦ by
          have hlcm_eq : (Nat.gcd (d v) (d v') : ℝ) * (Nat.lcm (d v) (d v') : ℝ) =
              (d v : ℝ) * (d v' : ℝ) := by exact_mod_cast Nat.gcd_mul_lcm (d v) (d v')
          have hlcm_ne : (Nat.lcm (d v) (d v') : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.lcm_ne_zero (hd_ne v hv) (hd_ne v' hv'))
          have hdv_ne : (d v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hd_ne v hv)
          have hdv'_ne : (d v' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hd_ne v' hv')
          have heq : (1 : ℝ) / (Nat.lcm (d v) (d v') : ℝ) =
              (1 / (d v : ℝ)) * ((Nat.gcd (d v) (d v') : ℝ) / (d v' : ℝ)) := by
            field_simp [hlcm_ne, hdv_ne, hdv'_ne]
            linarith
          rw [heq]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Finset.prod_div_distrib, show (∏ i : Fin r, (v' i : ℝ)) = (d v' : ℝ) by
            simp [d]]
          gcongr
          exact_mod_cast gcd_prod_le_prod_gcd Finset.univ (hd_pos v hv) v'
      have hq_sum : ∑ q ∈ S, (Nat.gcd (d v) q : ℝ) / (q : ℝ) ≤
          (r : ℝ) + ∑ q ∈ S, (1 : ℝ) / (q : ℝ) := by
        have hterm : ∀ q ∈ S, (Nat.gcd (d v) q : ℝ) / (q : ℝ) ≤
            (if q ∈ Finset.univ.image v then (1 : ℝ) else 0) + 1 / (q : ℝ) := fun q hq ↦ by
          by_cases hdvd : q ∣ d v
          · have hmem : q ∈ Finset.univ.image v := by
              obtain ⟨i, _, hqi⟩ := prime_dvd_finset_prod (hS_prime q hq) hdvd
              have hvS : v i ∈ S := Fintype.mem_piFinset.mp hv i
              have heq := (Nat.prime_dvd_prime_iff_eq (hS_prime q hq) (hS_prime _ hvS)).mp hqi
              exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.symm⟩
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
            have hle1 : (Nat.gcd (d v) q : ℝ) / (q : ℝ) ≤ 1 := by
              rw [div_le_one (Nat.cast_pos.mpr (hS_prime q hq).pos)]
              exact_mod_cast Nat.gcd_le_right (d v) (hS_prime q hq).pos
            linarith [show (0 : ℝ) ≤ 1 / (q : ℝ) by positivity]
          · have hcop : Nat.gcd (d v) q = 1 := by
              rw [Nat.gcd_comm]
              exact (hS_prime q hq).coprime_iff_not_dvd.mpr hdvd
            rw [hcop, Nat.cast_one]
            split_ifs <;> linarith
        calc ∑ q ∈ S, (Nat.gcd (d v) q : ℝ) / (q : ℝ)
            ≤ ∑ q ∈ S, ((if q ∈ Finset.univ.image v then (1 : ℝ) else 0) + 1 / (q : ℝ)) :=
              Finset.sum_le_sum hterm
          _ = ((S.filter (· ∈ Finset.univ.image v)).card : ℝ) +
                ∑ q ∈ S, (1 : ℝ) / (q : ℝ) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
                mul_one]
          _ ≤ (r : ℝ) + ∑ q ∈ S, (1 : ℝ) / (q : ℝ) := by
              gcongr
              have hcard : (S.filter (· ∈ Finset.univ.image v)).card ≤ r := by
                calc (S.filter (· ∈ Finset.univ.image v)).card
                    ≤ (Finset.univ.image v).card :=
                      Finset.card_le_card fun x hx ↦ (Finset.mem_filter.mp hx).2
                  _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
                  _ = r := by simp
              exact_mod_cast hcard
      calc ∑ v' ∈ U, (1 : ℝ) / (Nat.lcm (d v) (d v') : ℝ)
          ≤ ∑ v' ∈ U, (1 / (d v : ℝ)) *
              ∏ i : Fin r, ((Nat.gcd (d v) (v' i) : ℝ) / (v' i : ℝ)) :=
            Finset.sum_le_sum hgcd_split
        _ = (1 / (d v : ℝ)) *
              (∑ q ∈ S, (Nat.gcd (d v) q : ℝ) / (q : ℝ)) ^ r := by
            rw [← Finset.mul_sum]; dsimp only [U]
            rw [← Finset.sum_pow' S (fun q ↦ (Nat.gcd (d v) q : ℝ) / (q : ℝ)) r]
        _ ≤ (1 / (d v : ℝ)) * ((r : ℝ) + ∑ q ∈ S, (1 : ℝ) / (q : ℝ)) ^ r := by
            gcongr
    calc ∑ v ∈ U, ∑ v' ∈ U, (1 : ℝ) / (Nat.lcm (d v) (d v') : ℝ)
        ≤ ∑ v ∈ U, (1 / (d v : ℝ)) * ((r : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ r :=
          Finset.sum_le_sum hinner
      _ = ((r : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ r *
            ∑ v ∈ U, ∏ i : Fin r, ((1 : ℝ) / (v i : ℝ)) := by
          rw [← Finset.sum_mul, mul_comm]
          congr 1
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          simp [d]
      _ = ((r : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ r *
            (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ r := by
          dsimp only [U]; rw [← Finset.sum_pow' S (fun p ↦ (1 : ℝ) / (p : ℝ)) r]
  have h16_nn : 0 ≤ 16 * (2 * T + (N : ℝ)) := by positivity
  calc (∫ t in Set.Icc (-T) T,
          ‖Pretentious.primeDirichletPoly S f t ^ r * LargeSieve.dirichletPoly I_M b t‖ ^ 2)
      ≤ 16 * (2 * T + (N : ℝ)) *
          ((2 / ((R : ℝ) ^ r * (M : ℝ))) *
            (((r : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ r *
              (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ r)) :=
        le_trans hmv (mul_le_mul_of_nonneg_left
          (le_trans hsum_a_sq (mul_le_mul_of_nonneg_left hlcm_sum (by positivity))) h16_nn)
    _ = 32 * (2 * T + (N : ℝ)) / ((R : ℝ) ^ r * (M : ℝ)) *
          ((r : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ r *
          (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ r := by ring

/-! ### Section 3: Sobolev 1-Well-Spaced Large-Values Point-Count Bound -/

/-- Gallagher 1D Sobolev bound on the number of `1`-well-spaced points in `[-T, T]` where
`‖Pretentious.primeDirichletPoly S f t‖ ≥ η`. -/
theorem card_wellSpaced_primeDirichletPoly_largeValues_le
    (S : Finset ℕ) (f : ℕ → ℂ) (R r : ℕ) {η T : ℝ} (𝒯 : Finset ℝ)
    (hR : 1 ≤ R) (hr : 1 ≤ r) (hη : 0 < η) (hT : 1 ≤ T)
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_sub : S ⊆ Finset.Ioc R (2 * R))
    (hf : ∀ p ∈ S, ‖f p‖ ≤ 1)
    (h𝒯_sub : ∀ t ∈ 𝒯, |t| ≤ T)
    (h𝒯_sep : ∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|)
    (h𝒯_large : ∀ t ∈ 𝒯, η ≤ ‖Pretentious.primeDirichletPoly S f t‖) :
    (𝒯.card : ℝ) ≤
      64 * η ^ (-(2 * r : ℤ)) * (1 + r * Real.log (2 * R)) *
        (2 * T + (((2 * R) ^ r : ℕ) : ℝ)) *
        (r.factorial : ℝ) * (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ^ r := by
  classical
  set N : ℕ := (2 * R) ^ r
  set U := Fintype.piFinset (fun _ : Fin r ↦ S)
  set c : ℕ → ℂ := fun n ↦
    ∑ v ∈ U.filter (fun v ↦ ∏ i : Fin r, v i = n), ∏ i : Fin r, (f (v i) / (v i : ℂ))
  have hprod_mem : ∀ v ∈ U, ∏ i : Fin r, v i ∈ Finset.Icc 1 N := fun v hv ↦ by
    have hvS : ∀ i : Fin r, v i ∈ S := Fintype.mem_piFinset.mp hv
    exact Finset.mem_Icc.mpr ⟨Finset.one_le_prod fun i _ ↦ (hS_prime _ (hvS i)).one_lt.le,
      le_trans (Finset.prod_le_prod fun i _ ↦ (Finset.mem_Ioc.mp (hS_sub (hvS i))).2)
        (by simp [N])⟩
  have hpow_eq : ∀ t : ℝ,
      Pretentious.primeDirichletPoly S f t ^ r =
        LargeSieve.dirichletPoly (Finset.Icc 1 N) c t :=
    primeDirichletPoly_pow_eq_dirichletPoly S f r N
      (fun p hp ↦ (hS_prime p hp).one_lt.le) (fun v hv ↦ (Finset.mem_Icc.mp (hprod_mem v hv)).2)
  have hc_sq : ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 ≤
      (r.factorial : ℝ) * (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ^ r := by
    calc ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2
        ≤ ∑ n ∈ Finset.Icc 1 N, (r.factorial : ℝ) *
            ∑ v ∈ U.filter (fun v ↦ ∏ i : Fin r, v i = n),
              ∏ i : Fin r, ((1 : ℝ) / (v i : ℝ) ^ 2) := Finset.sum_le_sum fun n _ ↦ by
          set Un := U.filter (fun v ↦ ∏ i : Fin r, v i = n)
          have hcard_le : (Un.card : ℝ) ≤ (r.factorial : ℝ) := by
            exact_mod_cast card_prime_tuple_prod_eq_le S hS_prime r n
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq Un (fun _ ↦ (1 : ℝ))
            (fun v ↦ ‖∏ i : Fin r, (f (v i) / (v i : ℂ))‖)
          simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
          calc ‖c n‖ ^ 2 ≤ (∑ v ∈ Un, ‖∏ i : Fin r, (f (v i) / (v i : ℂ))‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
            _ ≤ (Un.card : ℝ) * ∑ v ∈ Un, ‖∏ i : Fin r, (f (v i) / (v i : ℂ))‖ ^ 2 := hcs
            _ ≤ (r.factorial : ℝ) * ∑ v ∈ Un, ∏ i : Fin r, ((1 : ℝ) / (v i : ℝ) ^ 2) := by
              refine mul_le_mul hcard_le (Finset.sum_le_sum fun v hv ↦ ?_)
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
              rw [norm_prod, ← Finset.prod_pow]
              gcongr with i
              have hvi : v i ∈ S := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv).1 i
              rw [norm_div, Complex.norm_natCast, div_pow]
              exact div_le_div_of_nonneg_right
                (by nlinarith [hf _ hvi, norm_nonneg (f (v i))]) (sq_nonneg _)
      _ = (r.factorial : ℝ) * ∑ v ∈ U, ∏ i : Fin r, ((1 : ℝ) / (v i : ℝ) ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to hprod_mem]
      _ = (r.factorial : ℝ) * (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ^ r := by
        rw [← Finset.sum_pow' S (fun p ↦ (1 : ℝ) / (p : ℝ) ^ 2) r]
  set L : ℝ := (r : ℝ) * Real.log (2 * (R : ℝ))
  have h2R : (2 : ℝ) ≤ 2 * (R : ℝ) := by
    have : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR; linarith
  have hlog2R_pos : 0 < Real.log (2 * (R : ℝ)) := Real.log_pos (by linarith)
  have hL_pos : 0 < L := mul_pos (Nat.cast_pos.mpr hr) hlog2R_pos
  have hlogN : Real.log (N : ℝ) = L := by
    simp only [N, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Real.log_pow, L]
  have hsob := LargeSieve.sum_dirichletPoly_norm_sq_sobolev_le 𝒯 id
    (δ := 1) (A := -(T + 1 / 2)) (B := T + 1 / 2) (lam := L)
    zero_lt_one (by linarith) hL_pos
    (fun t ht ↦ by
      have habs := abs_le.mp (h𝒯_sub t ht); dsimp only [id]; exact ⟨by linarith, by linarith⟩)
    (fun t₁ ht₁ t₂ ht₂ hne ↦ h𝒯_sep t₁ ht₁ t₂ ht₂ hne)
    (Finset.Icc 1 N) c 0
  have hmv1 := Pretentious.integral_dirichletPoly_Icc_norm_sq_le N c
    (show -(T + 1 / 2) ≤ T + 1 / 2 by linarith)
  have hmv2 := Pretentious.integral_dirichletPoly_Icc_norm_sq_le N
    (LargeSieve.gallagherWindowCoeff 0 c) (show -(T + 1 / 2) ≤ T + 1 / 2 by linarith)
  have hwin := LargeSieve.sum_norm_gallagherWindowCoeff_zero_sq_Icc_le N c
  rw [hlogN] at hwin
  have hlen : (T + 1 / 2) - -(T + 1 / 2) = 2 * T + 1 := by ring
  rw [hlen] at hmv1 hmv2
  have hsum_le : ∑ t ∈ 𝒯, ‖LargeSieve.dirichletPoly (Finset.Icc 1 N) c t‖ ^ 2 ≤
      64 * (1 + L) * (2 * T + (N : ℝ)) *
        ((r.factorial : ℝ) * (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ^ r) := by
    have h2T1 : 2 * T + 1 + (N : ℝ) ≤ 2 * (2 * T + (N : ℝ)) := by
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N; linarith
    have h1 : (1 / 1 + L / 2) * (16 * (2 * T + 1 + (N : ℝ))) +
        (1 / (2 * L)) * (16 * (2 * T + 1 + (N : ℝ)) * L ^ 2) =
        16 * (1 + L) * (2 * T + 1 + (N : ℝ)) := by
      field_simp [hL_pos.ne']; ring
    calc ∑ t ∈ 𝒯, ‖LargeSieve.dirichletPoly (Finset.Icc 1 N) c t‖ ^ 2
        ≤ (1 / 1 + L / 2) * (16 * (2 * T + 1 + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2) +
          (1 / (2 * L)) * (16 * (2 * T + 1 + (N : ℝ)) *
            (L ^ 2 * ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2)) :=
          le_trans hsob (add_le_add
            (mul_le_mul_of_nonneg_left hmv1 (by positivity))
            (mul_le_mul_of_nonneg_left
              (le_trans hmv2 (mul_le_mul_of_nonneg_left hwin (by positivity))) (by positivity)))
      _ = 16 * (1 + L) * (2 * T + 1 + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 := by
          rw [← h1]; ring
      _ ≤ 64 * (1 + L) * (2 * T + (N : ℝ)) *
            ((r.factorial : ℝ) * (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ^ r) := by
          have hcoef : 16 * (1 + L) * (2 * T + 1 + (N : ℝ)) ≤
              64 * (1 + L) * (2 * T + (N : ℝ)) := by nlinarith
          exact mul_le_mul hcoef hc_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  have hlower : (𝒯.card : ℝ) * η ^ (2 * r) ≤
      ∑ t ∈ 𝒯, ‖LargeSieve.dirichletPoly (Finset.Icc 1 N) c t‖ ^ 2 := by
    calc (𝒯.card : ℝ) * η ^ (2 * r) = ∑ _t ∈ 𝒯, η ^ (2 * r) := by simp
      _ ≤ ∑ t ∈ 𝒯, ‖LargeSieve.dirichletPoly (Finset.Icc 1 N) c t‖ ^ 2 :=
          Finset.sum_le_sum fun t ht ↦ by
            rw [← hpow_eq t, norm_pow, ← pow_mul, mul_comm r 2]
            exact pow_le_pow_left₀ hη.le (h𝒯_large t ht) (2 * r)
  have hηpow : (0 : ℝ) < η ^ (2 * r) := pow_pos hη (2 * r)
  rw [zpow_neg, show (2 * r : ℤ) = ((2 * r : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
  calc (𝒯.card : ℝ) = (η ^ (2 * r))⁻¹ * ((𝒯.card : ℝ) * η ^ (2 * r)) := by
        field_simp [hηpow.ne']
    _ ≤ (η ^ (2 * r))⁻¹ * (64 * (1 + L) * (2 * T + (N : ℝ)) *
          ((r.factorial : ℝ) * (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ^ r)) :=
        mul_le_mul_of_nonneg_left (le_trans hlower hsum_le) (inv_nonneg.mpr hηpow.le)
    _ = 64 * (η ^ (2 * r))⁻¹ * (1 + L) * (2 * T + (N : ℝ)) *
          (r.factorial : ℝ) * (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ^ r := by ring

/-- Dyadic-splitting corollary of `integral_primeDirichletPoly_pow_mul_dirichletPoly_sq_le`
for `Finset.Ioc (⌊X⌋₊ / a_w) (⌊4 * X⌋₊ / a_w)`. -/
lemma integral_pow_mul_Ioc_div_sq_le
    (S : Finset ℕ) (f : ℕ → ℂ) (R r a_w : ℕ) (b : ℕ → ℂ) {X T : ℝ}
    (hR : 1 ≤ R) (hr : 1 ≤ r) (haw : 1 ≤ a_w) (hX : 100 ≤ X)
    (hT0 : 0 ≤ T) (hTX : T ≤ X) (haw_le : 4 * (a_w : ℝ) ≤ X) (hRr : (a_w : ℝ) ≤ (R : ℝ) ^ r)
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_sub : S ⊆ Finset.Ioc R (2 * R))
    (hf : ∀ p ∈ S, ‖f p‖ ≤ 1)
    (hb : ∀ m : ℕ, 1 ≤ m → ‖b m‖ ≤ 1 / (m : ℝ)) :
    (∫ t in Set.Icc (-T) T,
        ‖Pretentious.primeDirichletPoly S f t ^ r *
          LargeSieve.dirichletPoly (Finset.Ioc (⌊X⌋₊ / a_w) (⌊4 * X⌋₊ / a_w)) b t‖ ^ 2) ≤
      1024 * (2 : ℝ) ^ r * ((r : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ r *
        (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ r := by
  classical
  set M : ℕ := ⌊X⌋₊ / a_w
  set Mhi : ℕ := ⌊4 * X⌋₊ / a_w
  have hX_fl : 4 * a_w ≤ ⌊X⌋₊ + 1 := by
    have : (4 * a_w : ℝ) < (⌊X⌋₊ : ℝ) + 1 := lt_of_le_of_lt (by exact_mod_cast haw_le)
      (Nat.lt_floor_add_one X)
    exact_mod_cast this.le
  have hM1 : 1 ≤ M := by
    refine Nat.div_pos ?_ haw; omega
  have hM_ge : X / (4 * (a_w : ℝ)) ≤ (M : ℝ) := by
    have hdiv : a_w * M + ⌊X⌋₊ % a_w = ⌊X⌋₊ := Nat.div_add_mod ⌊X⌋₊ a_w
    have hmod : ⌊X⌋₊ % a_w < a_w := Nat.mod_lt ⌊X⌋₊ haw
    have hle1 : ⌊X⌋₊ ≤ a_w * (M + 1) := by nlinarith
    have hle2 : X ≤ (a_w : ℝ) * ((M : ℝ) + 1) + 1 := by
      have : (⌊X⌋₊ : ℝ) ≤ (a_w : ℝ) * ((M : ℝ) + 1) := by exact_mod_cast hle1
      linarith [Nat.lt_floor_add_one X]
    have hle3 : X ≤ 4 * (a_w : ℝ) * (M : ℝ) := by
      have hM_r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      have haw_r : (1 : ℝ) ≤ (a_w : ℝ) := by exact_mod_cast haw
      nlinarith
    rw [div_le_iff₀ (by positivity)]; linarith
  have hMhi_le : Mhi ≤ 4 * (4 * M) := by
    have h4X : ⌊4 * X⌋₊ ≤ 4 * ⌊X⌋₊ + 4 := by
      have h1 : (⌊4 * X⌋₊ : ℝ) ≤ 4 * X := Nat.floor_le (by linarith)
      have h2 : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
      exact_mod_cast (show (⌊4 * X⌋₊ : ℝ) ≤ ((4 * ⌊X⌋₊ + 4 : ℕ) : ℝ) by push_cast; linarith)
    have hdiv : a_w * M + ⌊X⌋₊ % a_w = ⌊X⌋₊ := Nat.div_add_mod ⌊X⌋₊ a_w
    have hmod : ⌊X⌋₊ % a_w < a_w := Nat.mod_lt ⌊X⌋₊ haw
    have hle1 : ⌊4 * X⌋₊ ≤ a_w * (4 * M + 8) := by nlinarith
    have hle2 : Mhi ≤ 4 * M + 8 := by
      rw [show Mhi = ⌊4 * X⌋₊ / a_w from rfl]
      exact Nat.div_le_of_le_mul hle1
    omega
  set b₁ : ℕ → ℂ := fun m ↦ if m ≤ Mhi then b m else 0
  have hb₁ : ∀ m ∈ Finset.Ioc M (4 * M), ‖b₁ m‖ ≤ 1 / (m : ℝ) := fun m hm ↦ by
    dsimp only [b₁]; split_ifs
    · exact hb m (by have := (Finset.mem_Ioc.mp hm).1; omega)
    · rw [norm_zero]; positivity
  have hb₂ : ∀ m ∈ Finset.Ioc (4 * M) (4 * (4 * M)), ‖b₁ m‖ ≤ 1 / (m : ℝ) := fun m hm ↦ by
    dsimp only [b₁]; split_ifs
    · exact hb m (by have := (Finset.mem_Ioc.mp hm).1; omega)
    · rw [norm_zero]; positivity
  have hsplit_dp : ∀ t : ℝ,
      LargeSieve.dirichletPoly (Finset.Ioc M Mhi) b t =
        LargeSieve.dirichletPoly (Finset.Ioc M (4 * M)) b₁ t +
          LargeSieve.dirichletPoly (Finset.Ioc (4 * M) (4 * (4 * M))) b₁ t := fun t ↦ by
    have hunion : Finset.Ioc M (4 * (4 * M)) =
        Finset.Ioc M (4 * M) ∪ Finset.Ioc (4 * M) (4 * (4 * M)) := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ioc M (4 * M)) (Finset.Ioc (4 * M) (4 * (4 * M))) :=
      Finset.disjoint_left.mpr fun m h1 h2 ↦ by simp only [Finset.mem_Ioc] at h1 h2; omega
    have hsub : Finset.Ioc M Mhi ⊆ Finset.Ioc M (4 * (4 * M)) :=
      Finset.Ioc_subset_Ioc_right hMhi_le
    rw [LargeSieve.dirichletPoly_eq_sum_cpow
          (fun m hm ↦ by have := (Finset.mem_Ioc.mp hm).1; omega),
      LargeSieve.dirichletPoly_eq_sum_cpow (fun m hm ↦ by have := (Finset.mem_Ioc.mp hm).1; omega),
      LargeSieve.dirichletPoly_eq_sum_cpow (fun m hm ↦ by have := (Finset.mem_Ioc.mp hm).1; omega),
      ← Finset.sum_union hdisj, ← hunion]
    rw [← Finset.sum_subset hsub (fun m hm1 hm2 ↦ by
      simp only [Finset.mem_Ioc] at hm1 hm2
      have hgt : ¬ m ≤ Mhi := by omega
      simp [b₁, hgt])]
    exact Finset.sum_congr rfl fun m hm ↦ by simp [b₁, (Finset.mem_Ioc.mp hm).2]
  have h1 := integral_primeDirichletPoly_pow_mul_dirichletPoly_sq_le S f R r M b₁ hR hr hM1 hT0
    hS_prime hS_sub hf hb₁
  have h2 := integral_primeDirichletPoly_pow_mul_dirichletPoly_sq_le S f R r (4 * M) b₁ hR hr
    (by omega) hT0 hS_prime hS_sub hf hb₂
  have hcontP : Continuous (Pretentious.primeDirichletPoly S f) :=
    continuous_primeDirichletPoly S f (fun p hp ↦ (hS_prime p hp).one_lt.le)
  have hcont1 : Continuous fun t ↦ Pretentious.primeDirichletPoly S f t ^ r *
      LargeSieve.dirichletPoly (Finset.Ioc M (4 * M)) b₁ t :=
    (hcontP.pow r).mul (LargeSieve.continuous_dirichletPoly _ _)
  have hcont2 : Continuous fun t ↦ Pretentious.primeDirichletPoly S f t ^ r *
      LargeSieve.dirichletPoly (Finset.Ioc (4 * M) (4 * (4 * M))) b₁ t :=
    (hcontP.pow r).mul (LargeSieve.continuous_dirichletPoly _ _)
  have hcont0 : Continuous fun t ↦ Pretentious.primeDirichletPoly S f t ^ r *
      LargeSieve.dirichletPoly (Finset.Ioc M Mhi) b t :=
    (hcontP.pow r).mul (LargeSieve.continuous_dirichletPoly _ _)
  have hpw : ∀ t ∈ Set.Icc (-T) T,
      ‖Pretentious.primeDirichletPoly S f t ^ r *
        LargeSieve.dirichletPoly (Finset.Ioc M Mhi) b t‖ ^ 2 ≤
        2 * ‖Pretentious.primeDirichletPoly S f t ^ r *
          LargeSieve.dirichletPoly (Finset.Ioc M (4 * M)) b₁ t‖ ^ 2 +
        2 * ‖Pretentious.primeDirichletPoly S f t ^ r *
          LargeSieve.dirichletPoly (Finset.Ioc (4 * M) (4 * (4 * M))) b₁ t‖ ^ 2 := fun t _ ↦ by
    rw [hsplit_dp t, mul_add]
    have htri := norm_add_le
      (Pretentious.primeDirichletPoly S f t ^ r *
        LargeSieve.dirichletPoly (Finset.Ioc M (4 * M)) b₁ t)
      (Pretentious.primeDirichletPoly S f t ^ r *
        LargeSieve.dirichletPoly (Finset.Ioc (4 * M) (4 * (4 * M))) b₁ t)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
      sq_nonneg (‖Pretentious.primeDirichletPoly S f t ^ r *
        LargeSieve.dirichletPoly (Finset.Ioc M (4 * M)) b₁ t‖ -
        ‖Pretentious.primeDirichletPoly S f t ^ r *
          LargeSieve.dirichletPoly (Finset.Ioc (4 * M) (4 * (4 * M))) b₁ t‖)]
  have hi1 : IntegrableOn (fun t ↦ 2 * ‖Pretentious.primeDirichletPoly S f t ^ r *
      LargeSieve.dirichletPoly (Finset.Ioc M (4 * M)) b₁ t‖ ^ 2) (Set.Icc (-T) T) volume :=
    ((hcont1.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).const_mul 2
  have hi2 : IntegrableOn (fun t ↦ 2 * ‖Pretentious.primeDirichletPoly S f t ^ r *
      LargeSieve.dirichletPoly (Finset.Ioc (4 * M) (4 * (4 * M))) b₁ t‖ ^ 2)
      (Set.Icc (-T) T) volume :=
    ((hcont2.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).const_mul 2
  have hi0 : IntegrableOn (fun t ↦ ‖Pretentious.primeDirichletPoly S f t ^ r *
      LargeSieve.dirichletPoly (Finset.Ioc M Mhi) b t‖ ^ 2) (Set.Icc (-T) T) volume :=
    (hcont0.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hi12 : IntegrableOn (fun t ↦
      2 * ‖Pretentious.primeDirichletPoly S f t ^ r *
        LargeSieve.dirichletPoly (Finset.Ioc M (4 * M)) b₁ t‖ ^ 2 +
      2 * ‖Pretentious.primeDirichletPoly S f t ^ r *
        LargeSieve.dirichletPoly (Finset.Ioc (4 * M) (4 * (4 * M))) b₁ t‖ ^ 2)
      (Set.Icc (-T) T) volume := hi1.add hi2
  have hint := setIntegral_mono_on hi0 hi12 measurableSet_Icc hpw
  rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul] at hint
  have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ r := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hr
  have hcoef1 : 32 * (2 * T + (((2 * R) ^ r * (4 * M) : ℕ) : ℝ)) / ((R : ℝ) ^ r * (M : ℝ)) ≤
      256 * (2 : ℝ) ^ r := by
    have hRpos : (0 : ℝ) < (R : ℝ) ^ r := pow_pos (Nat.cast_pos.mpr hR) r
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    have h2T : 2 * T / ((R : ℝ) ^ r * (M : ℝ)) ≤ 8 := by
      rw [div_le_iff₀ (mul_pos hRpos hMpos)]
      have h1 : (a_w : ℝ) * (M : ℝ) ≤ (R : ℝ) ^ r * (M : ℝ) :=
        mul_le_mul_of_nonneg_right hRr hMpos.le
      have h2 : X / 4 ≤ (a_w : ℝ) * (M : ℝ) := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (a_w : ℝ))).mp hM_ge
        linarith
      linarith
    have h2R : (((2 * R) ^ r * (4 * M) : ℕ) : ℝ) / ((R : ℝ) ^ r * (M : ℝ)) = 4 * (2 : ℝ) ^ r := by
      push_cast; rw [mul_pow]; field_simp [hRpos.ne', hMpos.ne']
    rw [mul_div_assoc, add_div, h2R]; linarith
  have hcoef2 : 32 * (2 * T + (((2 * R) ^ r * (4 * (4 * M)) : ℕ) : ℝ)) /
      ((R : ℝ) ^ r * ((4 * M : ℕ) : ℝ)) ≤ 160 * (2 : ℝ) ^ r := by
    have hRpos : (0 : ℝ) < (R : ℝ) ^ r := pow_pos (Nat.cast_pos.mpr hR) r
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    have h2T : 2 * T / ((R : ℝ) ^ r * ((4 * M : ℕ) : ℝ)) ≤ 2 := by
      rw [div_le_iff₀ (mul_pos hRpos (by positivity))]
      have h1 : (a_w : ℝ) * (M : ℝ) ≤ (R : ℝ) ^ r * (M : ℝ) :=
        mul_le_mul_of_nonneg_right hRr hMpos.le
      have h2 : X / 4 ≤ (a_w : ℝ) * (M : ℝ) := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (a_w : ℝ))).mp hM_ge
        linarith
      push_cast; linarith
    have h2R : (((2 * R) ^ r * (4 * (4 * M)) : ℕ) : ℝ) / ((R : ℝ) ^ r * ((4 * M : ℕ) : ℝ)) =
        4 * (2 : ℝ) ^ r := by
      push_cast; rw [mul_pow]; field_simp [hRpos.ne', hMpos.ne']
    rw [mul_div_assoc, add_div, h2R]; linarith
  have hfac_nn : 0 ≤ ((r : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ r *
      (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ r := by
    have : 0 ≤ ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ ↦ by positivity
    positivity
  have h1' : (∫ t in Set.Icc (-T) T, ‖Pretentious.primeDirichletPoly S f t ^ r *
      LargeSieve.dirichletPoly (Finset.Ioc M (4 * M)) b₁ t‖ ^ 2) ≤
      256 * (2 : ℝ) ^ r * ((r : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ r *
        (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ r := by
    calc _ ≤ 32 * (2 * T + (((2 * R) ^ r * (4 * M) : ℕ) : ℝ)) / ((R : ℝ) ^ r * (M : ℝ)) *
          (((r : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ r * (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ r) := by
          convert h1 using 1; ring
      _ ≤ (256 * (2 : ℝ) ^ r) *
          (((r : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ r * (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ r) :=
          mul_le_mul_of_nonneg_right hcoef1 hfac_nn
      _ = _ := by ring
  have h2' : (∫ t in Set.Icc (-T) T, ‖Pretentious.primeDirichletPoly S f t ^ r *
      LargeSieve.dirichletPoly (Finset.Ioc (4 * M) (4 * (4 * M))) b₁ t‖ ^ 2) ≤
      160 * (2 : ℝ) ^ r * ((r : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ r *
        (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ r := by
    calc _ ≤ 32 * (2 * T + (((2 * R) ^ r * (4 * (4 * M)) : ℕ) : ℝ)) /
          ((R : ℝ) ^ r * ((4 * M : ℕ) : ℝ)) *
          (((r : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ r * (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ r) := by
          convert h2 using 1; ring
      _ ≤ (160 * (2 : ℝ) ^ r) *
          (((r : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ r * (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ r) :=
          mul_le_mul_of_nonneg_right hcoef2 hfac_nn
      _ = _ := by ring
  have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ r * ((r : ℝ) + ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ r *
      (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ r := by
    have : 0 ≤ ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ ↦ by positivity
    positivity
  linarith

end

end

end PaperLib.Pretentious
