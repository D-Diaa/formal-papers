module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import PaperLib.NumberTheory.Multiplicative.Pretentious.TopFreqSupport

/-!
# Top-Frequency `𝒯₃` Dyadic Prime Decomposition and Smoothed Error `L²` Bound

Defines the dyadic prime decomposition scales (`topT3Pcut`, `topT3Phi`, `topT3K`, `topT3Pk`,
`topT3Qk`, `topT3Pset`, `topT3Y1`, `topT3Y2`), the smoothed weight `topWSmooth`, the error
coefficients `topBErr`, and the Fourier bilinear integrand `topG` used in
`PaperLib.NumberTheory.Multiplicative.Pretentious.MatomakiRadziwillTop`. Proves the weighted
Cauchy–Schwarz inequality `weighted_cs_integral_sq_le`, the dyadic prime partition lemmas, and the
`L²` bound `top_T3_err_l2_le` on `topBErr`.
-/

open Filter Topology Complex Real MeasureTheory ArithmeticFunction
open scoped FourierTransform BigOperators

public section

namespace PaperLib.Pretentious

/-! ### Section 1: Elementary Arithmetic & Weighted Cauchy–Schwarz Helpers -/

/-- Finite telescoping sum `∑ m ∈ Ico a b, 1 / (m * (m - 1)) = 1 / (a - 1) - 1 / (b - 1)`. -/
private lemma sum_Ico_inv_mul_pred_le {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ m ∈ Finset.Ico a b, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 1 / ((a : ℝ) - 1) := by
  have hterm : ∀ m ∈ Finset.Ico a b,
      (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) =
        (-1 / (m : ℝ)) - (-1 / (((m - 1 : ℕ) : ℝ))) := fun m hm ↦ by
    have hm2 : 2 ≤ m := ha.trans (Finset.mem_Ico.mp hm).1
    have hm1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [hcast]
    field_simp [hm_pos.ne', (show (m : ℝ) - 1 ≠ 0 by linarith)]
    ring
  have hrew : ∑ m ∈ Finset.Ico a b, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) =
      ∑ k ∈ Finset.Ico (a - 1) (b - 1),
        ((-1 / (((k + 1 : ℕ) : ℝ))) - (-1 / (k : ℝ))) := by
    refine Finset.sum_bij (fun m _ ↦ m - 1) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Ico] at hm ⊢; omega
    · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Ico] at hm₁ hm₂; omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      rw [hterm m hm]
      have hm1 : 1 ≤ m := by have := (Finset.mem_Ico.mp hm).1; omega
      rw [Nat.sub_add_cancel hm1]
  rw [hrew, Finset.sum_Ico_sub (fun k : ℕ ↦ (-1 / (k : ℝ))) (by omega : a - 1 ≤ b - 1)]
  have ha_sub : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
  rw [ha_sub]
  have hnn : 0 ≤ (1 : ℝ) / (((b - 1 : ℕ) : ℝ)) := by positivity
  rw [neg_div, neg_div]
  linarith

/-- Prime-power (`k ≥ 2`) reciprocal von Mangoldt sum bound via telescoping. -/
private lemma sum_vonMangoldt_not_prime_div_le {N M : ℕ} (hN : 4 ≤ N) (hM : 2 ≤ M) (hMN : M ≤ N) :
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ ¬ d.Prime),
        ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤
      Real.log (M : ℝ) + Real.log (N : ℝ) / (M : ℝ) := by
  classical
  set S_pp := (Finset.Icc 1 N).filter (fun d ↦ ¬ d.Prime ∧ IsPrimePow d)
  have hfilt : ∑ d ∈ (Finset.Icc 1 N).filter (fun d ↦ ¬ d.Prime),
        ArithmeticFunction.vonMangoldt d / (d : ℝ) =
      ∑ d ∈ S_pp, ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
    symm
    refine Finset.sum_subset (fun d hd ↦ by
      rcases Finset.mem_filter.mp hd with ⟨hdI, hdnp, _⟩
      exact Finset.mem_filter.mpr ⟨hdI, hdnp⟩) ?_
    intro d hd hnot
    rcases Finset.mem_filter.mp hd with ⟨hdI, hdnp⟩
    have hnpp : ¬ IsPrimePow d := fun hpp ↦ hnot (Finset.mem_filter.mpr ⟨hdI, hdnp, hpp⟩)
    rw [ArithmeticFunction.vonMangoldt_apply]; simp only [hnpp, ↓reduceIte, zero_div]
  rw [hfilt]
  set P_all := (Finset.Icc 2 N).filter Nat.Prime
  have hstep1 : ∑ d ∈ S_pp, ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤
      ∑ p ∈ P_all, ∑ k ∈ Finset.Icc 2 N, Real.log (p : ℝ) / ((p : ℝ) ^ k) := by
    rw [← Finset.sum_product']
    set powFn : ℕ × ℕ → ℕ := fun x ↦ x.1 ^ x.2
    have hsub_img : S_pp ⊆ (P_all ×ˢ Finset.Icc 2 N).image powFn := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdI, hdnp, hdpp⟩
      rcases (isPrimePow_nat_iff d).mp hdpp with ⟨p, k, hp, hk_pos, hpk⟩
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        subst hk1; rw [pow_one] at hpk; exact hdnp (hpk ▸ hp)
      have hp_le : p ≤ N :=
        (Nat.le_self_pow hk_pos.ne' p).trans (hpk.le.trans (Finset.mem_Icc.mp hdI).2)
      have hk_le : k ≤ N :=
        (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp.two_le k)).trans
          (hpk.le.trans (Finset.mem_Icc.mp hdI).2)
      exact Finset.mem_image.mpr ⟨(p, k),
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le⟩, hp⟩,
          Finset.mem_Icc.mpr ⟨hk2, hk_le⟩⟩, hpk⟩
    have h1 : ∑ d ∈ S_pp, ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤
        ∑ d ∈ (P_all ×ˢ Finset.Icc 2 N).image powFn,
          ArithmeticFunction.vonMangoldt d / (d : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ ↦
        div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
    have h2 : ∑ d ∈ (P_all ×ˢ Finset.Icc 2 N).image powFn,
          ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤
        ∑ x ∈ P_all ×ˢ Finset.Icc 2 N,
          ArithmeticFunction.vonMangoldt (powFn x) / ((powFn x : ℕ) : ℝ) := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := P_all ×ˢ Finset.Icc 2 N) (t := (P_all ×ˢ Finset.Icc 2 N).image powFn)
        (g := powFn) (fun x hx ↦ Finset.mem_image_of_mem powFn hx)
        (fun x ↦ ArithmeticFunction.vonMangoldt (powFn x) / ((powFn x : ℕ) : ℝ))
      rw [← hfib]
      refine Finset.sum_le_sum fun d hd ↦ ?_
      rcases Finset.mem_image.mp hd with ⟨x₀, hx₀, rfl⟩
      have hmem : x₀ ∈ (P_all ×ˢ Finset.Icc 2 N).filter (fun x ↦ powFn x = powFn x₀) :=
        Finset.mem_filter.mpr ⟨hx₀, rfl⟩
      exact Finset.single_le_sum
        (fun _ _ ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)) hmem
    refine (h1.trans h2).trans (Finset.sum_le_sum fun x hx ↦ ?_)
    rcases Finset.mem_product.mp hx with ⟨hp_mem, hk_mem⟩
    have hp : x.1.Prime := (Finset.mem_filter.mp hp_mem).2
    have hk_ne : x.2 ≠ 0 := by have := (Finset.mem_Icc.mp hk_mem).1; omega
    dsimp only [powFn]
    exact le_of_eq (by
      rw [ArithmeticFunction.vonMangoldt_apply_pow hk_ne,
        ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow])
  have hgeom : ∀ p ∈ P_all,
      ∑ k ∈ Finset.Icc 2 N, Real.log (p : ℝ) / ((p : ℝ) ^ k) ≤
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    have hsum_eq : ∑ k ∈ Finset.Icc 2 N, Real.log (p : ℝ) / ((p : ℝ) ^ k) =
        Real.log (p : ℝ) * ∑ k ∈ Finset.Ico 2 (N + 1), (1 / (p : ℝ)) ^ k := by
      rw [show Finset.Icc 2 N = Finset.Ico 2 (N + 1) by ext k; simp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [one_div, inv_pow, div_eq_mul_inv]
    rw [hsum_eq]
    have htail_le : ∑ k ∈ Finset.Ico 2 (N + 1), (1 / (p : ℝ)) ^ k ≤
        1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have hmul_sub : ((p : ℝ) - 1) * ∑ k ∈ Finset.Ico 2 (N + 1), (1 / (p : ℝ)) ^ k =
          ∑ k ∈ Finset.Ico 2 (N + 1),
            ((-(1 / (p : ℝ)) ^ k) - (-(1 / (p : ℝ)) ^ (k - 1))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
        have hpow : (1 / (p : ℝ)) ^ k = (1 / (p : ℝ)) ^ (k - 1) * (1 / (p : ℝ)) := by
          rw [← pow_succ, Nat.sub_add_cancel hk1]
        rw [hpow]; field_simp [hp_pos.ne']; ring
      have htele : ∑ k ∈ Finset.Ico 2 (N + 1),
            ((-(1 / (p : ℝ)) ^ k) - (-(1 / (p : ℝ)) ^ (k - 1))) =
          1 / (p : ℝ) - (1 / (p : ℝ)) ^ N := by
        have hshift : ∑ k ∈ Finset.Ico 2 (N + 1),
              ((-(1 / (p : ℝ)) ^ k) - (-(1 / (p : ℝ)) ^ (k - 1))) =
            ∑ j ∈ Finset.Ico 1 N, ((-(1 / (p : ℝ)) ^ (j + 1)) - (-(1 / (p : ℝ)) ^ j)) := by
          refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
          · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Ico] at hk₁ hk₂; omega
          · intro j hj; rw [Finset.mem_Ico] at hj
            exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk; have := (Finset.mem_Ico.mp hk).1; rw [Nat.sub_add_cancel (by omega)]
        rw [hshift, Finset.sum_Ico_sub (fun j : ℕ ↦ (-(1 / (p : ℝ)) ^ j)) (by omega : 1 ≤ N)]
        rw [pow_one]; ring
      rw [htele] at hmul_sub
      have hle_inv : ((p : ℝ) - 1) * ∑ k ∈ Finset.Ico 2 (N + 1), (1 / (p : ℝ)) ^ k ≤
          1 / (p : ℝ) := by
        have : 0 ≤ (1 / (p : ℝ)) ^ N := by positivity
        linarith
      rw [show 1 / ((p : ℝ) * ((p : ℝ) - 1)) = (1 / (p : ℝ)) / ((p : ℝ) - 1) by
        field_simp [hp_pos.ne', hp1_pos.ne']]
      exact (le_div_iff₀ hp1_pos).mpr (by linarith)
    calc Real.log (p : ℝ) * ∑ k ∈ Finset.Ico 2 (N + 1), (1 / (p : ℝ)) ^ k
        ≤ Real.log (p : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left htail_le hlog_nn
      _ = Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by ring
  refine hstep1.trans ((Finset.sum_le_sum hgeom).trans ?_)
  have hsub_all : P_all ⊆ Finset.Ico 2 (M + 1) ∪ Finset.Ico (M + 1) (N + 1) := fun p hp ↦ by
    have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ico 2 (M + 1)) (Finset.Ico (M + 1) (N + 1)) :=
    Finset.disjoint_left.mpr fun m h1 h2 ↦ by
      have := (Finset.mem_Ico.mp h1).2; have := (Finset.mem_Ico.mp h2).1; omega
  have hsum_nn : ∀ m ∈ Finset.Ico 2 (M + 1) ∪ Finset.Ico (M + 1) (N + 1),
      0 ≤ Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := fun m hm ↦ by
    have hm2 : 2 ≤ m := by simp only [Finset.mem_union, Finset.mem_Ico] at hm; omega
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    exact div_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by linarith) (by linarith))
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_all fun m hm _ ↦ hsum_nn m hm).trans ?_
  rw [Finset.sum_union hdisj]
  have hpart1 : ∑ m ∈ Finset.Ico 2 (M + 1), Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
      Real.log (M : ℝ) := by
    have hpt : ∀ m ∈ Finset.Ico 2 (M + 1),
        Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
          Real.log (M : ℝ) * (1 / ((m : ℝ) * ((m : ℝ) - 1))) := fun m hm ↦ by
      have hI := Finset.mem_Ico.mp hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hlog_le : Real.log (m : ℝ) ≤ Real.log (M : ℝ) :=
        Real.log_le_log hm_pos (by exact_mod_cast (by omega : m ≤ M))
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hlog_le
        (mul_nonneg hm_pos.le (by
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hI.1
          linarith))
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    have htele : ∑ m ∈ Finset.Ico 2 (M + 1), (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 1 := by
      have h := sum_Ico_inv_mul_pred_le (a := 2) (b := M + 1) le_rfl (by omega)
      have h1 : (1 : ℝ) / (((2 : ℕ) : ℝ) - 1) = 1 := by norm_num
      rwa [h1] at h
    have hlogM_nn : 0 ≤ Real.log (M : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
    calc Real.log (M : ℝ) * ∑ m ∈ Finset.Ico 2 (M + 1), 1 / ((m : ℝ) * ((m : ℝ) - 1))
        ≤ Real.log (M : ℝ) * 1 := mul_le_mul_of_nonneg_left htele hlogM_nn
      _ = Real.log (M : ℝ) := mul_one _
  have hpart2 : ∑ m ∈ Finset.Ico (M + 1) (N + 1), Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
      Real.log (N : ℝ) / (M : ℝ) := by
    have hpt : ∀ m ∈ Finset.Ico (M + 1) (N + 1),
        Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
          Real.log (N : ℝ) * (1 / ((m : ℝ) * ((m : ℝ) - 1))) := fun m hm ↦ by
      have hI := Finset.mem_Ico.mp hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hlog_le : Real.log (m : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log hm_pos (by exact_mod_cast (by omega : m ≤ N))
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hlog_le
        (mul_nonneg hm_pos.le (by
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
          linarith))
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    have htele := sum_Ico_inv_mul_pred_le (a := M + 1) (b := N + 1) (by omega) (by omega)
    have ha_eq : (((M + 1 : ℕ) : ℝ) - 1) = (M : ℝ) := by push_cast; ring
    rw [ha_eq] at htele
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    calc Real.log (N : ℝ) * ∑ m ∈ Finset.Ico (M + 1) (N + 1), 1 / ((m : ℝ) * ((m : ℝ) - 1))
        ≤ Real.log (N : ℝ) * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_left htele hlogN_nn
      _ = Real.log (N : ℝ) / (M : ℝ) := by ring
  linarith

/-- For any positive integer `n` and any finite set `P` of primes dividing `n`,
`∑ p ∈ P, log p ≤ log n`. -/
private lemma sum_log_primes_dvd_le {P : Finset ℕ} {n : ℕ} (hn : 0 < n)
    (hP : ∀ p ∈ P, p.Prime ∧ p ∣ n) :
    ∑ p ∈ P, Real.log (p : ℝ) ≤ Real.log (n : ℝ) := by
  have hdvd : (∏ p ∈ P, p) ∣ n := by
    classical
    induction P using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have ha_pr : a.Prime := (hP a (Finset.mem_insert_self a s)).1
        have ha_dvd : a ∣ n := (hP a (Finset.mem_insert_self a s)).2
        have hs_dvd : (∏ p ∈ s, p) ∣ n := ih fun p hp ↦ hP p (Finset.mem_insert_of_mem hp)
        have hcop : a.Coprime (∏ p ∈ s, p) :=
          Nat.Coprime.prod_right fun p hp ↦
            (Nat.coprime_primes ha_pr (hP p (Finset.mem_insert_of_mem hp)).1).mpr
              (fun heq ↦ ha (heq ▸ hp))
        exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd
  have hle : ∏ p ∈ P, p ≤ n := Nat.le_of_dvd hn hdvd
  have hpos_prod : (0 : ℝ) < ((∏ p ∈ P, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod]
    exact Finset.prod_pos fun p hp ↦ Nat.cast_pos.mpr (hP p hp).1.pos
  have hlog_eq : Real.log ((∏ p ∈ P, p : ℕ) : ℝ) = ∑ p ∈ P, Real.log (p : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod fun p hp ↦ Nat.cast_ne_zero.mpr (hP p hp).1.ne_zero]
  rw [← hlog_eq]
  exact Real.log_le_log hpos_prod (by exact_mod_cast hle)

/-- Elementary weighted Cauchy–Schwarz inequality on a set `S`:
if `w ≥ 0`, `g ≥ 0`, and `∫_S w ≤ C` (`C > 0`), then `(∫_S w g)^2 ≤ C * ∫_S w g^2`. -/
theorem weighted_cs_integral_sq_le {S : Set ℝ} {w g : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (hw_nn : ∀ ξ, 0 ≤ w ξ)
    (hw_int : IntegrableOn w S volume)
    (hwg_int : IntegrableOn (fun ξ ↦ w ξ * g ξ) S volume)
    (hwg2_int : IntegrableOn (fun ξ ↦ w ξ * g ξ ^ 2) S volume)
    (hw_le : (∫ ξ in S, w ξ) ≤ C) :
    (∫ ξ in S, w ξ * g ξ) ^ 2 ≤ C * ∫ ξ in S, w ξ * g ξ ^ 2 := by
  set I₁ : ℝ := ∫ ξ in S, w ξ * g ξ
  set I₂ : ℝ := ∫ ξ in S, w ξ * g ξ ^ 2
  set I₀ : ℝ := ∫ ξ in S, w ξ
  set a : ℝ := I₁ / C
  have hnn : 0 ≤ ∫ ξ in S, w ξ * (g ξ - a) ^ 2 :=
    setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun ξ ↦
      mul_nonneg (hw_nn ξ) (sq_nonneg _))
  have hlin : ∫ ξ in S, w ξ * (g ξ - a) ^ 2 = I₂ - 2 * a * I₁ + a ^ 2 * I₀ := by
    have h1 : (∫ ξ in S, w ξ * (g ξ - a) ^ 2) =
        ∫ ξ in S, (((fun x ↦ w x * g x ^ 2) ξ - (fun x ↦ (2 * a) * (w x * g x)) ξ) +
          (fun x ↦ (a ^ 2) * w x) ξ) :=
      integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by ring)
    have h2 : ∫ ξ in S, (((fun x ↦ w x * g x ^ 2) ξ - (fun x ↦ (2 * a) * (w x * g x)) ξ) +
          (fun x ↦ (a ^ 2) * w x) ξ) =
        (∫ ξ in S, ((fun x ↦ w x * g x ^ 2) ξ - (fun x ↦ (2 * a) * (w x * g x)) ξ)) +
        (∫ ξ in S, (fun x ↦ (a ^ 2) * w x) ξ) :=
      integral_add (hwg2_int.sub (hwg_int.const_mul (2 * a))) (hw_int.const_mul (a ^ 2))
    have h3 : ∫ ξ in S, ((fun x ↦ w x * g x ^ 2) ξ - (fun x ↦ (2 * a) * (w x * g x)) ξ) =
        (∫ ξ in S, w ξ * g ξ ^ 2) - (∫ ξ in S, (2 * a) * (w ξ * g ξ)) :=
      integral_sub hwg2_int (hwg_int.const_mul (2 * a))
    rw [h1, h2, h3, integral_const_mul, integral_const_mul]
  rw [hlin] at hnn
  have hI₀_le : a ^ 2 * I₀ ≤ a ^ 2 * C := mul_le_mul_of_nonneg_left hw_le (sq_nonneg a)
  have hcomb : 0 ≤ I₂ - 2 * a * I₁ + a ^ 2 * C := by linarith
  have hsimp : -2 * a * I₁ + a ^ 2 * C = -(I₁ ^ 2 / C) := by
    dsimp only [a]; field_simp [hC.ne']; ring
  have hdiv : I₁ ^ 2 / C ≤ I₂ := by linarith
  exact (div_le_iff₀ hC).mp hdiv |>.trans_eq (mul_comm _ _)

/-! ### Section 2: Dyadic Prime Decomposition and Smoothed Error `L²` Bound for `𝒯₃` -/

/-- Lower prime cutoff `exp((log X)^{19/20})` for the `𝒯₃` logarithmic Ramaré decomposition. -/
noncomputable def topT3Pcut (X : ℝ) : ℝ :=
  Real.exp ((Real.log X) ^ (19 / 20 : ℝ))

/-- Upper prime cutoff `X^{1 - δ₀}` for the `𝒯₃` logarithmic Ramaré decomposition. -/
noncomputable def topT3Phi (X δ₀ : ℝ) : ℝ :=
  X ^ (1 - δ₀)

/-- Number of dyadic prime blocks between `topT3Pcut X` and `topT3Phi X δ₀`. -/
noncomputable def topT3K (X δ₀ : ℝ) : ℕ :=
  ⌈Real.log (topT3Phi X δ₀ / topT3Pcut X) / Real.log 2⌉₊

/-- Lower endpoint `topT3Pcut X * 2^k` of the `k`-th dyadic prime block. -/
noncomputable def topT3Pk (X : ℝ) (k : ℕ) : ℝ :=
  topT3Pcut X * (2 : ℝ) ^ k

/-- Upper endpoint `min (2 * topT3Pk X k) (topT3Phi X δ₀)` of the `k`-th dyadic prime block. -/
noncomputable def topT3Qk (X δ₀ : ℝ) (k : ℕ) : ℝ :=
  min (2 * topT3Pk X k) (topT3Phi X δ₀)

/-- Finite set of primes in the `k`-th dyadic block `(topT3Pk X k, topT3Qk X δ₀ k]`. -/
noncomputable def topT3Pset (X δ₀ : ℝ) (k : ℕ) : Finset ℕ :=
  Pretentious.primesInRange (topT3Pk X k) (topT3Qk X δ₀ k)

/-- Lower cofactor range endpoint `X * exp(-η_t) / (2 * topT3Pk X k)` for the `k`-th block. -/
noncomputable def topT3Y1 (X η_t : ℝ) (k : ℕ) : ℝ :=
  X * Real.exp (-η_t) / (2 * topT3Pk X k)

/-- Upper cofactor range endpoint `4 * X * exp(η_t) / topT3Pk X k` for the `k`-th block. -/
noncomputable def topT3Y2 (X η_t : ℝ) (k : ℕ) : ℝ :=
  4 * X * Real.exp η_t / topT3Pk X k

/-- Smoothed logarithmic prime-divisor weight approximating `1_{(X, 4X]}(n)` on `(X/2, 8X]`. -/
noncomputable def topWSmooth (X δ₀ η_t : ℝ) (n : ℕ) : ℝ :=
  trapTent (Real.log X) (Real.log (4 * X)) η_t (Real.log (n : ℝ)) *
    ((∑ p ∈ (Pretentious.primesInRange (topT3Pcut X) (topT3Phi X δ₀)).filter (· ∣ n),
      Real.log (p : ℝ)) / Real.log X)

/-- Error coefficient `f(n) * (1_{(X, 4X]}(n) - topWSmooth X δ₀ η_t n)` for `𝒯₃`. -/
noncomputable def topBErr (X δ₀ η_t : ℝ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  f n * (((if n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊ then (1 : ℝ) else 0) -
    topWSmooth X δ₀ η_t n : ℝ) : ℂ)

/-- Logarithmic prime Dirichlet polynomial over the `k`-th dyadic prime block `topT3Pset`. -/
noncomputable def topPlog (X δ₀ : ℝ) (f : ℕ → ℂ) (k : ℕ) (τ : ℝ) : ℂ :=
  ∑ p ∈ topT3Pset X δ₀ k,
    f p * ((Real.log (p : ℝ) : ℝ) : ℂ) * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (τ : ℂ))

/-- Cofactor Dirichlet polynomial over `(topT3Y1 X η_t k, topT3Y2 X η_t k]`. -/
noncomputable def topMk (X η_t : ℝ) (f : ℕ → ℂ) (k : ℕ) (τ : ℝ) : ℂ :=
  ∑ m ∈ Finset.Ioc ⌊topT3Y1 X η_t k⌋₊ ⌊topT3Y2 X η_t k⌋₊,
    f m * (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (τ : ℂ))

/-- Factored Fourier integrand `(1 / log X) * ∑_k topPlog_k(t - 2πξ) * topMk_k(t - 2πξ)`. -/
noncomputable def topG (X δ₀ η_t : ℝ) (f : ℕ → ℂ) (t ξ : ℝ) : ℂ :=
  ((1 / Real.log X : ℝ) : ℂ) *
    ∑ k ∈ Finset.range (topT3K X δ₀),
      topPlog X δ₀ f k (t - 2 * π * ξ) * topMk X η_t f k (t - 2 * π * ξ)

theorem topT3Pcut_def (X : ℝ) : topT3Pcut X = Real.exp ((Real.log X) ^ (19 / 20 : ℝ)) := by rfl

theorem topT3Phi_def (X δ₀ : ℝ) : topT3Phi X δ₀ = X ^ (1 - δ₀) := by rfl

theorem topT3K_def (X δ₀ : ℝ) :
    topT3K X δ₀ = ⌈Real.log (topT3Phi X δ₀ / topT3Pcut X) / Real.log 2⌉₊ := by rfl

theorem topT3Pk_def (X : ℝ) (k : ℕ) : topT3Pk X k = topT3Pcut X * (2 : ℝ) ^ k := by rfl

@[simp]
theorem topT3Pk_zero (X : ℝ) : topT3Pk X 0 = topT3Pcut X := by simp [topT3Pk]

theorem topT3Qk_def (X δ₀ : ℝ) (k : ℕ) :
    topT3Qk X δ₀ k = min (2 * topT3Pk X k) (topT3Phi X δ₀) := by rfl

theorem topT3Pset_def (X δ₀ : ℝ) (k : ℕ) :
    topT3Pset X δ₀ k = Pretentious.primesInRange (topT3Pk X k) (topT3Qk X δ₀ k) := by rfl

theorem topT3Y1_def (X η_t : ℝ) (k : ℕ) :
    topT3Y1 X η_t k = X * Real.exp (-η_t) / (2 * topT3Pk X k) := by rfl

theorem topT3Y2_def (X η_t : ℝ) (k : ℕ) :
    topT3Y2 X η_t k = 4 * X * Real.exp η_t / topT3Pk X k := by rfl

theorem topWSmooth_def (X δ₀ η_t : ℝ) (n : ℕ) :
    topWSmooth X δ₀ η_t n =
      trapTent (Real.log X) (Real.log (4 * X)) η_t (Real.log (n : ℝ)) *
        ((∑ p ∈ (Pretentious.primesInRange (topT3Pcut X) (topT3Phi X δ₀)).filter (· ∣ n),
          Real.log (p : ℝ)) / Real.log X) := by rfl

theorem topBErr_def (X δ₀ η_t : ℝ) (f : ℕ → ℂ) (n : ℕ) :
    topBErr X δ₀ η_t f n =
      f n * (((if n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊ then (1 : ℝ) else 0) -
        topWSmooth X δ₀ η_t n : ℝ) : ℂ) := by rfl

theorem topPlog_def (X δ₀ : ℝ) (f : ℕ → ℂ) (k : ℕ) (τ : ℝ) :
    topPlog X δ₀ f k τ =
      ∑ p ∈ topT3Pset X δ₀ k,
        f p * ((Real.log (p : ℝ) : ℝ) : ℂ) * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (τ : ℂ)) := by rfl

theorem topMk_def (X η_t : ℝ) (f : ℕ → ℂ) (k : ℕ) (τ : ℝ) :
    topMk X η_t f k τ =
      ∑ m ∈ Finset.Ioc ⌊topT3Y1 X η_t k⌋₊ ⌊topT3Y2 X η_t k⌋₊,
        f m * (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (τ : ℂ)) := by rfl

theorem topG_def (X δ₀ η_t : ℝ) (f : ℕ → ℂ) (t ξ : ℝ) :
    topG X δ₀ η_t f t ξ =
      ((1 / Real.log X : ℝ) : ℂ) *
        ∑ k ∈ Finset.range (topT3K X δ₀),
          topPlog X δ₀ f k (t - 2 * π * ξ) * topMk X η_t f k (t - 2 * π * ξ) := by rfl

theorem topT3Pset_disjoint_range (X δ₀ : ℝ) :
    (Finset.range (topT3K X δ₀) : Set ℕ).PairwiseDisjoint (topT3Pset X δ₀) := by
  intro j hj k hk hne
  wlog hlt : j < k generalizing j k
  · exact (this hk hj hne.symm (by omega)).symm
  refine Finset.disjoint_left.mpr fun p hpj hpk ↦ ?_
  have hj' := (Pretentious.mem_primesInRange.mp hpj).2.2
  have hk' := (Pretentious.mem_primesInRange.mp hpk).2.1
  have h1 : (p : ℝ) ≤ 2 * topT3Pk X j := hj'.trans (min_le_left _ _)
  have hP_pos : 0 < topT3Pcut X := by unfold topT3Pcut; exact Real.exp_pos _
  have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ k :=
    pow_le_pow_right₀ one_le_two (by omega)
  have h2 : 2 * topT3Pk X j ≤ topT3Pk X k := by
    unfold topT3Pk
    calc 2 * (topT3Pcut X * 2 ^ j) = topT3Pcut X * 2 ^ (j + 1) := by rw [pow_succ]; ring
      _ ≤ topT3Pcut X * 2 ^ k := mul_le_mul_of_nonneg_left hpow hP_pos.le
  linarith

theorem topT3Pset_biUnion_eq (X δ₀ : ℝ) :
    (Finset.range (topT3K X δ₀)).biUnion (topT3Pset X δ₀) =
      Pretentious.primesInRange (topT3Pcut X) (topT3Phi X δ₀) := by
  have hP_pos : 0 < topT3Pcut X := by unfold topT3Pcut; exact Real.exp_pos _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_range, topT3Pset, Pretentious.mem_primesInRange]
  constructor
  · rintro ⟨k, _, hpr, hPk_lt, hp_le⟩
    refine ⟨hpr, ?_, hp_le.trans (min_le_right _ _)⟩
    have hP_le : topT3Pcut X ≤ topT3Pk X k := by
      unfold topT3Pk
      exact le_mul_of_one_le_right hP_pos.le (one_le_pow₀ one_le_two)
    linarith
  · rintro ⟨hpr, hP_lt, hp_le⟩
    set k : ℕ := ⌊Real.log ((p : ℝ) / topT3Pcut X) / Real.log 2⌋₊
    have hpP_gt1 : 1 < (p : ℝ) / topT3Pcut X := (one_lt_div hP_pos).mpr hP_lt
    have hlog_pos : 0 < Real.log ((p : ℝ) / topT3Pcut X) := Real.log_pos hpP_gt1
    have hq_nn : 0 ≤ Real.log ((p : ℝ) / topT3Pcut X) / Real.log 2 :=
      div_nonneg hlog_pos.le hlog2_pos.le
    have hfl_le : (k : ℝ) ≤ Real.log ((p : ℝ) / topT3Pcut X) / Real.log 2 := Nat.floor_le hq_nn
    have hfl_lt : Real.log ((p : ℝ) / topT3Pcut X) / Real.log 2 < (k : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hdiv_le : Real.log ((p : ℝ) / topT3Pcut X) / Real.log 2 ≤
        Real.log (topT3Phi X δ₀ / topT3Pcut X) / Real.log 2 :=
      div_le_div_of_nonneg_right
        (Real.log_le_log (div_pos (hP_pos.trans hP_lt) hP_pos)
          (div_le_div_of_nonneg_right hp_le hP_pos.le)) hlog2_pos.le
    have hceil_ge : Real.log (topT3Phi X δ₀ / topT3Pcut X) / Real.log 2 ≤ (topT3K X δ₀ : ℝ) := by
      unfold topT3K; exact Nat.le_ceil _
    have hk_le_K : k ≤ topT3K X δ₀ := by exact_mod_cast (hfl_le.trans (hdiv_le.trans hceil_ge))
    have hPk_le : topT3Pk X k ≤ (p : ℝ) := by
      unfold topT3Pk
      have h1 : (k : ℝ) * Real.log 2 ≤ Real.log ((p : ℝ) / topT3Pcut X) :=
        (le_div_iff₀ hlog2_pos).mp hfl_le
      rw [← Real.log_pow] at h1
      have h2 : (2 : ℝ) ^ k ≤ (p : ℝ) / topT3Pcut X := by
        have := Real.exp_le_exp.mpr h1
        rwa [Real.exp_log (pow_pos two_pos _),
          Real.exp_log (div_pos (hP_pos.trans hP_lt) hP_pos)] at this
      linarith [(le_div_iff₀ hP_pos).mp h2]
    have hp_lt_2Pk : (p : ℝ) < 2 * topT3Pk X k := by
      unfold topT3Pk
      have h1 : Real.log ((p : ℝ) / topT3Pcut X) < ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
        push_cast; exact (div_lt_iff₀ hlog2_pos).mp hfl_lt
      rw [← Real.log_pow] at h1
      have h2 : (p : ℝ) / topT3Pcut X < (2 : ℝ) ^ (k + 1) := by
        have := Real.exp_lt_exp.mpr h1
        rwa [Real.exp_log (div_pos (hP_pos.trans hP_lt) hP_pos),
          Real.exp_log (pow_pos two_pos _)] at this
      have h3 := (div_lt_iff₀ hP_pos).mp h2
      rw [pow_succ] at h3; linarith
    by_cases heq : topT3Pk X k = (p : ℝ)
    · have hk_pos : 1 ≤ k := by
        by_contra h0; have hk0 : k = 0 := by omega
        rw [hk0] at heq; unfold topT3Pk at heq; rw [pow_zero, mul_one] at heq; linarith
      refine ⟨k - 1, by omega, hpr, ?_, le_min ?_ hp_le⟩
      · unfold topT3Pk
        have hpow : (2 : ℝ) ^ (k - 1) < (2 : ℝ) ^ k :=
          pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
        have h1 : topT3Pcut X * (2 : ℝ) ^ (k - 1) < topT3Pcut X * (2 : ℝ) ^ k :=
          mul_lt_mul_of_pos_left hpow hP_pos
        unfold topT3Pk at heq; linarith
      · unfold topT3Pk
        have : 2 * (topT3Pcut X * 2 ^ (k - 1)) = topT3Pcut X * 2 ^ k := by
          rw [show (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 by
            rw [← pow_succ, Nat.sub_add_cancel hk_pos]]; ring
        unfold topT3Pk at heq; linarith
    · have hPk_lt : topT3Pk X k < (p : ℝ) := lt_of_le_of_ne hPk_le heq
      have hk_lt_K : k < topT3K X δ₀ := by
        have h2k_lt : (2 : ℝ) ^ k < (p : ℝ) / topT3Pcut X := by
          unfold topT3Pk at hPk_lt
          exact (lt_div_iff₀ hP_pos).mpr (by linarith)
        have hlog_lt : (k : ℝ) * Real.log 2 < Real.log ((p : ℝ) / topT3Pcut X) := by
          rw [← Real.log_pow]; exact Real.log_lt_log (pow_pos two_pos _) h2k_lt
        have hk_lt_q : (k : ℝ) < Real.log ((p : ℝ) / topT3Pcut X) / Real.log 2 :=
          (lt_div_iff₀ hlog2_pos).mpr hlog_lt
        exact_mod_cast (hk_lt_q.trans_le (hdiv_le.trans hceil_ge))
      exact ⟨k, hk_lt_K, hpr, hPk_lt, le_min hp_lt_2Pk.le hp_le⟩

/-- Sum of the logarithmic remainder `rem n` over the dyadic interval `Ioc ⌊X⌋₊ ⌊4 * X⌋₊`. -/
private lemma top_T3_rem_sum_le {X δ₀ : ℝ} (hX1000 : 1000 ≤ X) (hlog10 : 10 ≤ Real.log X)
    (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 4)
    (hPcut4 : 4 ≤ topT3Pcut X) (hPQ : topT3Pcut X < topT3Phi X δ₀) :
    ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊,
        (Real.log (n : ℝ) -
          ∑ p ∈ (Pretentious.primesInRange (topT3Pcut X) (topT3Phi X δ₀)).filter (· ∣ n),
            Real.log (p : ℝ)) / Real.log X ≤
      (4 * X / Real.log X) *
        ((2 * Real.log (Real.log X) + 4 / Real.log X) +
          (Real.log X) ^ (19 / 20 : ℝ) * (Real.log (Real.log X) + 60) +
          (2 * Real.log X) * (2 * δ₀ + 50 / Real.log X)) := by
  classical
  have hX_pos : 0 < X := by linarith
  have hlog_pos : 0 < Real.log X := by linarith
  have hlog_ne : Real.log X ≠ 0 := hlog_pos.ne'
  set Pmid := Pretentious.primesInRange (topT3Pcut X) (topT3Phi X δ₀)
  set I_dyad := Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊
  set rem : ℕ → ℝ := fun n ↦
    (Real.log (n : ℝ) - ∑ p ∈ Pmid.filter (· ∣ n), Real.log (p : ℝ)) / Real.log X
  have hlog4_le : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast
    linarith [Real.log_two_lt_d9]
  set N₄ : ℕ := ⌊4 * X⌋₊
  have hN₄_ge4 : 4 ≤ N₄ := Nat.le_floor (by norm_num; linarith)
  have hN₄_le : (N₄ : ℝ) ≤ 4 * X := Nat.floor_le (by linarith)
  set A_lo : Finset ℕ := (Finset.Icc 2 N₄).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℝ) ≤ topT3Pcut X)
  set E_rem : ℝ := (2 * Real.log (Real.log X) + 4 / Real.log X) +
    (Real.log X) ^ (19 / 20 : ℝ) * (Real.log (Real.log X) + 60) +
    (2 * Real.log X) * (2 * δ₀ + 50 / Real.log X)
  have hrem_eq : ∀ n ∈ I_dyad,
      rem n * Real.log X =
        (∑ d ∈ n.divisors.filter (fun d ↦ ¬ d.Prime), ArithmeticFunction.vonMangoldt d) +
        (∑ p ∈ A_lo.filter (· ∣ n), Real.log (p : ℝ)) +
        (∑ p ∈ (Pretentious.primesInRange (topT3Phi X δ₀) (4 * X)).filter (· ∣ n),
            Real.log (p : ℝ)) := by
    intro n hn
    dsimp only [rem]
    rw [div_mul_cancel₀ _ hlog_ne, ← ArithmeticFunction.vonMangoldt_sum (n := n),
      ← Finset.sum_filter_add_sum_filter_not n.divisors Nat.Prime]
    have hn_pos : 0 < n := by
      have := (Finset.mem_Ioc.mp hn).1
      have : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; linarith)
      omega
    have hn_leN₄ : n ≤ N₄ := (Finset.mem_Ioc.mp hn).2
    have hpr_eq : ∑ d ∈ n.divisors.filter Nat.Prime, ArithmeticFunction.vonMangoldt d =
        ∑ p ∈ n.divisors.filter Nat.Prime, Real.log (p : ℝ) :=
      Finset.sum_congr rfl fun p hp ↦
        ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2
    rw [hpr_eq]
    set S_all := n.divisors.filter Nat.Prime
    set S_lo := A_lo.filter (· ∣ n)
    set S_mid := Pmid.filter (· ∣ n)
    set S_hi := (Pretentious.primesInRange (topT3Phi X δ₀) (4 * X)).filter (· ∣ n)
    have hpart : S_all = S_lo ∪ S_mid ∪ S_hi := by
      ext p
      simp only [S_all, S_lo, A_lo, S_mid, S_hi, Pmid, Finset.mem_union, Finset.mem_filter,
        Nat.mem_divisors, Finset.mem_Icc, Pretentious.mem_primesInRange]
      constructor
      · rintro ⟨⟨hpn, _⟩, hpr⟩
        have hp_leN₄ : p ≤ N₄ := (Nat.le_of_dvd hn_pos hpn).trans hn_leN₄
        have hp_le4X : (p : ℝ) ≤ 4 * X := (Nat.cast_le.mpr hp_leN₄).trans hN₄_le
        by_cases h1 : (p : ℝ) ≤ topT3Pcut X
        · left; left; exact ⟨⟨⟨hpr.two_le, hp_leN₄⟩, hpr, h1⟩, hpn⟩
        · push Not at h1
          by_cases h2 : (p : ℝ) ≤ topT3Phi X δ₀
          · left; right; exact ⟨⟨hpr, h1, h2⟩, hpn⟩
          · push Not at h2
            right; exact ⟨⟨hpr, h2, hp_le4X⟩, hpn⟩
      · rintro ((⟨⟨_, hpr, _⟩, hpn⟩ | ⟨⟨hpr, _, _⟩, hpn⟩) | ⟨⟨hpr, _, _⟩, hpn⟩)
        · exact ⟨⟨hpn, hn_pos.ne'⟩, hpr⟩
        · exact ⟨⟨hpn, hn_pos.ne'⟩, hpr⟩
        · exact ⟨⟨hpn, hn_pos.ne'⟩, hpr⟩
    have hd12 : Disjoint S_lo S_mid := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2
      have := (Pretentious.mem_primesInRange.mp (Finset.mem_filter.mp h2).1).2.1
      linarith
    have hd123 : Disjoint (S_lo ∪ S_mid) S_hi := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      have hgt := (Pretentious.mem_primesInRange.mp (Finset.mem_filter.mp h2).1).2.1
      rcases Finset.mem_union.mp h1 with h1a | h1b
      · have := (Finset.mem_filter.mp (Finset.mem_filter.mp h1a).1).2.2; linarith
      · have := (Pretentious.mem_primesInRange.mp (Finset.mem_filter.mp h1b).1).2.2; linarith
    rw [hpart, Finset.sum_union hd123, Finset.sum_union hd12]; ring
  have hmul_sum : (∑ n ∈ I_dyad, rem n) * Real.log X =
      ∑ n ∈ I_dyad, rem n * Real.log X := Finset.sum_mul _ _ _
  have hdiv_swap : ∀ (A : Finset ℕ) (g : ℕ → ℝ),
      (∀ a ∈ A, 0 ≤ g a) → (∀ a ∈ A, 1 ≤ a) →
      ∑ n ∈ I_dyad, ∑ a ∈ A.filter (· ∣ n), g a ≤ (4 * X) * ∑ a ∈ A, g a / (a : ℝ) := by
    intro A g hg_nn ha_pos
    have h1 : ∑ n ∈ I_dyad, ∑ a ∈ A.filter (· ∣ n), g a =
        ∑ a ∈ A, ∑ n ∈ I_dyad.filter (a ∣ ·), g a := by
      simp_rw [Finset.sum_filter]; exact Finset.sum_comm
    rw [h1, Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((I_dyad.filter (a ∣ ·)).card : ℝ) ≤ (4 * X) / (a : ℝ) := by
      have hsub : I_dyad.filter (a ∣ ·) ⊆ (Finset.Icc 1 (N₄ / a)).image (a * ·) := fun n hn ↦ by
        rcases Finset.mem_filter.mp hn with ⟨hnD, k, rfl⟩
        have hn_pos : 0 < a * k := by
          have := (Finset.mem_Ioc.mp hnD).1
          have : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; linarith)
          omega
        have hk_pos : 1 ≤ k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          rw [hk0, mul_zero] at hn_pos; omega
        have hk_le : k ≤ N₄ / a :=
          (Nat.le_div_iff_mul_le (ha_pos a ha)).mpr
            (by rw [mul_comm]; exact (Finset.mem_Ioc.mp hnD).2)
        exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, rfl⟩
      have hc1 : (I_dyad.filter (a ∣ ·)).card ≤ N₄ / a :=
        (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
      have ha_posR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (ha_pos a ha)
      calc ((I_dyad.filter (a ∣ ·)).card : ℝ) ≤ ((N₄ / a : ℕ) : ℝ) := by exact_mod_cast hc1
        _ ≤ (N₄ : ℝ) / (a : ℝ) := Nat.cast_div_le
        _ ≤ (4 * X) / (a : ℝ) := div_le_div_of_nonneg_right hN₄_le ha_posR.le
    calc ((I_dyad.filter (a ∣ ·)).card : ℝ) * g a ≤ ((4 * X) / (a : ℝ)) * g a :=
          mul_le_mul_of_nonneg_right hcard (hg_nn a ha)
      _ = 4 * X * (g a / (a : ℝ)) := by ring
  have hsum1 : ∑ n ∈ I_dyad,
        ∑ d ∈ n.divisors.filter (fun d ↦ ¬ d.Prime), ArithmeticFunction.vonMangoldt d ≤
      (4 * X) * (2 * Real.log (Real.log X) + 4 / Real.log X) := by
    have hrew : ∀ n ∈ I_dyad,
        ∑ d ∈ n.divisors.filter (fun d ↦ ¬ d.Prime), ArithmeticFunction.vonMangoldt d =
          ∑ d ∈ ((Finset.Icc 1 N₄).filter (fun d ↦ ¬ d.Prime)).filter (· ∣ n),
            ArithmeticFunction.vonMangoldt d := fun n hn ↦ by
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      have hn_pos : 0 < n := by
        have := (Finset.mem_Ioc.mp hn).1
        have : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; linarith)
        omega
      ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      exact ⟨fun ⟨⟨hdn, _⟩, hdnp⟩ ↦ ⟨⟨⟨Nat.pos_of_dvd_of_pos hdn hn_pos,
        (Nat.le_of_dvd hn_pos hdn).trans (Finset.mem_Ioc.mp hn).2⟩, hdnp⟩, hdn⟩,
        fun ⟨⟨_, hdnp⟩, hdn⟩ ↦ ⟨⟨hdn, hn_pos.ne'⟩, hdnp⟩⟩
    rw [Finset.sum_congr rfl hrew]
    refine (hdiv_swap ((Finset.Icc 1 N₄).filter (fun d ↦ ¬ d.Prime))
      ArithmeticFunction.vonMangoldt (fun d _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
      (fun d hd ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    set M : ℕ := ⌊(Real.log X) ^ 2⌋₊
    have hM2 : 2 ≤ M := Nat.le_floor (by norm_num; nlinarith)
    have hM_le_N₄ : M ≤ N₄ := by
      have h1 : (Real.log X) ^ 2 ≤ 4 * X := by
        have hlog_le : Real.log X ≤ 2 * X ^ (1 / 2 : ℝ) := by
          have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos (1 / 2 : ℝ))
          rw [Real.log_rpow hX_pos] at h; linarith
        calc (Real.log X) ^ 2 ≤ (2 * X ^ (1 / 2 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ hlog_pos.le hlog_le 2
          _ = 4 * (X ^ (1 / 2 : ℝ)) ^ 2 := by ring
          _ = 4 * X := by
              rw [← Real.rpow_natCast (X ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hX_pos.le]; norm_num
      exact Nat.floor_mono h1
    refine (sum_vonMangoldt_not_prime_div_le hN₄_ge4 hM2 hM_le_N₄).trans ?_
    have hlogM : Real.log (M : ℝ) ≤ 2 * Real.log (Real.log X) := by
      have hM_le : (M : ℝ) ≤ (Real.log X) ^ 2 := Nat.floor_le (by positivity)
      calc Real.log (M : ℝ) ≤ Real.log ((Real.log X) ^ 2) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) hM_le
        _ = 2 * Real.log (Real.log X) := by rw [Real.log_pow]; norm_num
    have hlogN : Real.log (N₄ : ℝ) / (M : ℝ) ≤ 4 / Real.log X := by
      have hM_ge : (Real.log X) ^ 2 / 2 ≤ (M : ℝ) := by
        have hfl := Nat.lt_floor_add_one ((Real.log X) ^ 2)
        nlinarith
      have hN_le : Real.log (N₄ : ℝ) ≤ 2 * Real.log X := by
        calc Real.log (N₄ : ℝ) ≤ Real.log (4 * X) :=
              Real.log_le_log (by exact_mod_cast (by omega : 0 < N₄)) hN₄_le
          _ = Real.log 4 + Real.log X := Real.log_mul (by norm_num) hX_pos.ne'
          _ ≤ 2 * Real.log X := by linarith
      calc Real.log (N₄ : ℝ) / (M : ℝ) ≤ (2 * Real.log X) / ((Real.log X) ^ 2 / 2) :=
            div_le_div₀ (by positivity) hN_le (by positivity) hM_ge
        _ = 4 / Real.log X := by field_simp [hlog_ne]; ring
    linarith
  have hsum2 : ∑ n ∈ I_dyad, ∑ p ∈ A_lo.filter (· ∣ n), Real.log (p : ℝ) ≤
      (4 * X) * ((Real.log X) ^ (19 / 20 : ℝ) * (Real.log (Real.log X) + 60)) := by
    refine (hdiv_swap A_lo (fun p ↦ Real.log (p : ℝ))
      (fun p hp ↦ Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.1.one_le))
      (fun p hp ↦ (Finset.mem_filter.mp hp).2.1.one_le)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have hlogPcut : Real.log (topT3Pcut X) = (Real.log X) ^ (19 / 20 : ℝ) := by
      unfold topT3Pcut; exact Real.log_exp _
    have hpt : ∀ p ∈ A_lo, Real.log (p : ℝ) / (p : ℝ) ≤
        (Real.log X) ^ (19 / 20 : ℝ) * (1 / (p : ℝ)) := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨_, hpr, hple⟩
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right
        ((Real.log_le_log (Nat.cast_pos.mpr hpr.pos) hple).trans_eq hlogPcut) (Nat.cast_nonneg p)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hlog_pos.le _)
    have hsub : A_lo ⊆ insert 2 (Pretentious.primesInRange 2 (topT3Pcut X)) := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨_, hpr, hple⟩
      by_cases hp2 : p = 2
      · exact Finset.mem_insert.mpr (Or.inl hp2)
      · refine Finset.mem_insert_of_mem (Pretentious.mem_primesInRange.mpr ⟨hpr, ?_, hple⟩)
        have := hpr.two_le; exact_mod_cast (by omega : 2 < p)
    have hsum_inv : ∑ p ∈ A_lo, (1 : ℝ) / (p : ℝ) ≤
        1 / 2 + ∑ p ∈ Pretentious.primesInRange 2 (topT3Pcut X), (1 : ℝ) / (p : ℝ) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans ?_
      have hnot2 : 2 ∉ Pretentious.primesInRange 2 (topT3Pcut X) := fun h ↦ by
        have := (Pretentious.mem_primesInRange.mp h).2.1; norm_num at this
      rw [Finset.sum_insert hnot2]; norm_num
    have hMM := (abs_le.mp (Pretentious.abs_sum_inv_primesInRange_sub_log_log_le
      (le_refl (2 : ℝ)) (by linarith : (2 : ℝ) ≤ topT3Pcut X))).2
    have hloglog_le : Real.log (Real.log (topT3Pcut X)) ≤ Real.log (Real.log X) := by
      rw [hlogPcut]
      refine Real.log_le_log (Real.rpow_pos_of_pos hlog_pos _) ?_
      calc (Real.log X) ^ (19 / 20 : ℝ) ≤ (Real.log X) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = Real.log X := Real.rpow_one _
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hneg_loglog2 : -Real.log (Real.log 2) ≤ 1 := by
      have h1 : Real.log (1 / 2 : ℝ) ≤ Real.log (Real.log 2) :=
        Real.log_le_log (by norm_num) hlog2_ge
      rw [one_div, Real.log_inv] at h1; linarith [Real.log_two_lt_d9]
    have hlog2_ge6 : (6 / 10 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h30' : 30 / Real.log 2 ≤ 50 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hsum3 : ∑ n ∈ I_dyad,
        ∑ p ∈ (Pretentious.primesInRange (topT3Phi X δ₀) (4 * X)).filter (· ∣ n),
          Real.log (p : ℝ) ≤
      (4 * X) * ((2 * Real.log X) * (2 * δ₀ + 50 / Real.log X)) := by
    set A_hi := Pretentious.primesInRange (topT3Phi X δ₀) (4 * X)
    refine (hdiv_swap A_hi (fun p ↦ Real.log (p : ℝ))
      (fun p hp ↦ Real.log_nonneg (by
        exact_mod_cast (Pretentious.mem_primesInRange.mp hp).1.one_le))
      (fun p hp ↦ (Pretentious.mem_primesInRange.mp hp).1.one_le)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have hpt : ∀ p ∈ A_hi, Real.log (p : ℝ) / (p : ℝ) ≤ (2 * Real.log X) * (1 / (p : ℝ)) :=
      fun p hp ↦ by
        rcases Pretentious.mem_primesInRange.mp hp with ⟨hpr, _, hp4X⟩
        rw [mul_one_div]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg p)
        calc Real.log (p : ℝ) ≤ Real.log (4 * X) :=
              Real.log_le_log (Nat.cast_pos.mpr hpr.pos) hp4X
          _ = Real.log 4 + Real.log X := Real.log_mul (by norm_num) hX_pos.ne'
          _ ≤ 2 * Real.log X := by linarith
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have hPhi_le4X : topT3Phi X δ₀ ≤ 4 * X := by
      unfold topT3Phi
      calc X ^ (1 - δ₀) ≤ X ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = X := Real.rpow_one X
        _ ≤ 4 * X := by linarith
    have hMM := (abs_le.mp (Pretentious.abs_sum_inv_primesInRange_sub_log_log_le
      (by linarith : (2 : ℝ) ≤ topT3Phi X δ₀) hPhi_le4X)).2
    have hlogPhi : Real.log (topT3Phi X δ₀) = (1 - δ₀) * Real.log X := by
      unfold topT3Phi; exact Real.log_rpow hX_pos _
    have hlog_diff : Real.log (Real.log (4 * X)) - Real.log (Real.log (topT3Phi X δ₀)) ≤
        2 * δ₀ + 2 / Real.log X := by
      rw [hlogPhi, Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hX_pos.ne',
        Real.log_mul (by linarith) hlog_ne]
      have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have h1 : Real.log (Real.log 4 + Real.log X) - Real.log (Real.log X) ≤ 2 / Real.log X := by
        rw [← Real.log_div (by linarith) hlog_ne]
        calc Real.log ((Real.log 4 + Real.log X) / Real.log X)
            ≤ (Real.log 4 + Real.log X) / Real.log X - 1 :=
              Real.log_le_sub_one_of_pos (by positivity)
          _ = Real.log 4 / Real.log X := by field_simp [hlog_ne]; ring
          _ ≤ 2 / Real.log X := div_le_div_of_nonneg_right hlog4_le hlog_pos.le
      have h2 : -Real.log (1 - δ₀) ≤ 2 * δ₀ := by
        rw [← Real.log_inv]
        calc Real.log (1 - δ₀)⁻¹ ≤ (1 - δ₀)⁻¹ - 1 :=
              Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith))
          _ = δ₀ / (1 - δ₀) := by field_simp [(show 1 - δ₀ ≠ 0 by linarith)]; ring
          _ ≤ 2 * δ₀ := by rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    have h30 : 30 / Real.log (topT3Phi X δ₀) ≤ 40 / Real.log X := by
      rw [hlogPhi]
      have h1 : (3 / 4 : ℝ) * Real.log X ≤ (1 - δ₀) * Real.log X := by nlinarith
      calc 30 / ((1 - δ₀) * Real.log X) ≤ 30 / ((3 / 4 : ℝ) * Real.log X) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
        _ = 40 / Real.log X := by ring
    have h42 : 2 / Real.log X + 40 / Real.log X ≤ 50 / Real.log X := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hlog_pos.le
    dsimp only [A_hi]
    linarith [hMM, hlog_diff, h30, h42]
  have htot : (∑ n ∈ I_dyad, rem n) * Real.log X ≤ (4 * X) * E_rem := by
    rw [hmul_sum, Finset.sum_congr rfl hrem_eq, Finset.sum_add_distrib, Finset.sum_add_distrib]
    dsimp only [E_rem]; linarith
  rw [show 4 * X / Real.log X * E_rem = (4 * X * E_rem) / Real.log X by ring]
  exact (le_div_iff₀ hlog_pos).mpr htot

/-- `L²` bound on the smoothed prime-factorization error `topBErr X δ₀ η_t f` over
`Ioc ⌊X / 2⌋₊ ⌊8 * X⌋₊`. -/
theorem top_T3_err_l2_le {X δ₀ η_t : ℝ} (hX1000 : 1000 ≤ X) (hlog10 : 10 ≤ Real.log X)
    (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 4) (hη_pos : 0 < η_t) (hη_le : η_t ≤ 1 / 10)
    (hPcut4 : 4 ≤ topT3Pcut X) (hPQ : topT3Pcut X < topT3Phi X δ₀)
    {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) :
    ∑ n ∈ Finset.Ioc ⌊X / 2⌋₊ ⌊8 * X⌋₊, ‖topBErr X δ₀ η_t f n‖ ^ 2 ≤
      X * (36 * η_t + 64 * δ₀ + 2000 / Real.log X +
        16 * (Real.log X) ^ (-(1 / 20 : ℝ)) * (Real.log (Real.log X) + 60) +
        64 * Real.log (Real.log X) / Real.log X + 16 / X) := by
  classical
  have hX_pos : 0 < X := by linarith
  have hlog_pos : 0 < Real.log X := by linarith
  have hlog_ne : Real.log X ≠ 0 := hlog_pos.ne'
  set Pmid := Pretentious.primesInRange (topT3Pcut X) (topT3Phi X δ₀)
  set I_big := Finset.Ioc ⌊X / 2⌋₊ ⌊8 * X⌋₊
  set I_dyad := Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊
  have hlog4_le : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast
    linarith [Real.log_two_lt_d9]
  have hlog8_le : Real.log 8 ≤ 3 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast
    linarith [Real.log_two_lt_d9]
  have hw_bd : ∀ n ∈ I_big, 0 ≤ topWSmooth X δ₀ η_t n ∧ topWSmooth X δ₀ η_t n ≤ 2 := fun n hn ↦ by
    unfold topWSmooth
    have hn_pos : 0 < n := by
      have := (Finset.mem_Ioc.mp hn).1
      have : 1 ≤ ⌊X / 2⌋₊ := Nat.le_floor (by norm_num; linarith)
      omega
    have hsum_nn : 0 ≤ ∑ p ∈ Pmid.filter (· ∣ n), Real.log (p : ℝ) :=
      Finset.sum_nonneg fun p hp ↦
        Real.log_nonneg (by exact_mod_cast (Pretentious.mem_primesInRange.mp
          (Finset.mem_filter.mp hp).1).1.one_le)
    have hsum_le : ∑ p ∈ Pmid.filter (· ∣ n), Real.log (p : ℝ) ≤ Real.log (n : ℝ) :=
      sum_log_primes_dvd_le hn_pos fun p hp ↦
        ⟨(Pretentious.mem_primesInRange.mp (Finset.mem_filter.mp hp).1).1,
          (Finset.mem_filter.mp hp).2⟩
    have hn_le8X : (n : ℝ) ≤ 8 * X :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2).trans (Nat.floor_le (by linarith))
    have hlogn_le : Real.log (n : ℝ) ≤ 2 * Real.log X := by
      calc Real.log (n : ℝ) ≤ Real.log (8 * X) := Real.log_le_log (Nat.cast_pos.mpr hn_pos) hn_le8X
        _ = Real.log 8 + Real.log X := Real.log_mul (by norm_num) hX_pos.ne'
        _ ≤ 2 * Real.log X := by linarith
    refine ⟨mul_nonneg (trapTent_nonneg _ _ _ _) (div_nonneg hsum_nn hlog_pos.le), ?_⟩
    calc trapTent (Real.log X) (Real.log (4 * X)) η_t (Real.log (n : ℝ)) *
            ((∑ p ∈ Pmid.filter (· ∣ n), Real.log (p : ℝ)) / Real.log X)
        ≤ 1 * ((2 * Real.log X) / Real.log X) :=
          mul_le_mul (trapTent_le_one _ _ _ _)
            (div_le_div_of_nonneg_right (hsum_le.trans hlogn_le) hlog_pos.le)
            (div_nonneg hsum_nn hlog_pos.le) zero_le_one
      _ = 2 := by field_simp [hlog_ne]
  set B_lo := Finset.Ioc ⌊X * Real.exp (-η_t)⌋₊ ⌊X⌋₊
  set B_hi := Finset.Ioc ⌊4 * X⌋₊ ⌊4 * X * Real.exp η_t⌋₊
  have hout_bd : ∑ n ∈ I_big.filter (· ∉ I_dyad), ‖topBErr X δ₀ η_t f n‖ ^ 2 ≤
      36 * η_t * X + 8 := by
    have hpt : ∀ n ∈ I_big.filter (· ∉ I_dyad),
        ‖topBErr X δ₀ η_t f n‖ ^ 2 ≤ if n ∈ B_lo ∪ B_hi then 4 else 0 := fun n hn ↦ by
      rcases Finset.mem_filter.mp hn with ⟨hnI, hnotD⟩
      have hn_pos : 0 < n := by
        have := (Finset.mem_Ioc.mp hnI).1
        have : 1 ≤ ⌊X / 2⌋₊ := Nat.le_floor (by norm_num; linarith)
        omega
      by_cases hmem : n ∈ B_lo ∪ B_hi
      · simp only [hmem, ↓reduceIte]
        unfold topBErr
        have hnotD' : n ∉ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊ := hnotD
        simp only [hnotD', ↓reduceIte]
        rw [zero_sub, Complex.ofReal_neg, norm_mul, norm_neg,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_bd n hnI).1]
        have h1 : ‖f n‖ * topWSmooth X δ₀ η_t n ≤ 2 := by
          calc ‖f n‖ * topWSmooth X δ₀ η_t n ≤ 1 * 2 :=
                mul_le_mul (hf n) (hw_bd n hnI).2 (hw_bd n hnI).1 zero_le_one
            _ = 2 := one_mul 2
        calc (‖f n‖ * topWSmooth X δ₀ η_t n) ^ 2 ≤ 2 ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (hw_bd n hnI).1) h1 2
          _ = 4 := by norm_num
      · simp only [hmem, ↓reduceIte]
        have hnot_lo : n ∉ B_lo := fun h ↦ hmem (Finset.mem_union_left _ h)
        have hnot_hi : n ∉ B_hi := fun h ↦ hmem (Finset.mem_union_right _ h)
        have ht0 : trapTent (Real.log X) (Real.log (4 * X)) η_t (Real.log (n : ℝ)) = 0 := by
          have hcases : n ≤ ⌊X⌋₊ ∨ ⌊4 * X⌋₊ < n := by
            by_contra h; push Not at h
            exact hnotD (Finset.mem_Ioc.mpr ⟨h.1, h.2⟩)
          rcases hcases with hleX | hgt4X
          · have hle_lo : n ≤ ⌊X * Real.exp (-η_t)⌋₊ := by
              by_contra hgt; push Not at hgt
              exact hnot_lo (Finset.mem_Ioc.mpr ⟨hgt, hleX⟩)
            have hleR : (n : ℝ) ≤ X * Real.exp (-η_t) :=
              (Nat.cast_le.mpr hle_lo).trans (Nat.floor_le (by positivity))
            refine trapTent_eq_zero_of_le hη_pos ?_
            calc Real.log (n : ℝ) ≤ Real.log (X * Real.exp (-η_t)) :=
                  Real.log_le_log (Nat.cast_pos.mpr hn_pos) hleR
              _ = Real.log X - η_t := by
                  rw [Real.log_mul hX_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
          · have hgt_hi : ⌊4 * X * Real.exp η_t⌋₊ < n := by
              by_contra hle; push Not at hle
              exact hnot_hi (Finset.mem_Ioc.mpr ⟨hgt4X, hle⟩)
            have hgeR : 4 * X * Real.exp η_t ≤ (n : ℝ) :=
              ((Nat.floor_lt (by positivity)).mp hgt_hi).le
            refine trapTent_eq_zero_of_ge hη_pos ?_
            calc Real.log (4 * X) + η_t = Real.log (4 * X * Real.exp η_t) := by
                  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
              _ ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) hgeR
        have hb0 : topBErr X δ₀ η_t f n = 0 := by
          unfold topBErr topWSmooth
          have hnotD' : n ∉ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊ := hnotD
          simp only [hnotD', ↓reduceIte]
          rw [ht0, zero_mul, sub_self, Complex.ofReal_zero, mul_zero]
        rw [hb0, norm_zero]; norm_num
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (((I_big.filter (· ∉ I_dyad)).filter (· ∈ B_lo ∪ B_hi)).card : ℝ) ≤
        (B_lo.card : ℝ) + (B_hi.card : ℝ) := by
      have h1 : ((I_big.filter (· ∉ I_dyad)).filter (· ∈ B_lo ∪ B_hi)).card ≤ (B_lo ∪ B_hi).card :=
        Finset.card_le_card (fun n hn ↦ (Finset.mem_filter.mp hn).2)
      exact_mod_cast h1.trans (Finset.card_union_le _ _)
    have hexp_lo : 1 - η_t ≤ Real.exp (-η_t) := by linarith [Real.add_one_le_exp (-η_t)]
    have hexp_hi : Real.exp η_t ≤ 1 + 2 * η_t := by
      have h1 : 0 < 1 - η_t := by linarith
      have h2 : Real.exp η_t ≤ (1 - η_t)⁻¹ := by
        have hinv : (Real.exp (-η_t))⁻¹ = Real.exp η_t := by rw [Real.exp_neg, inv_inv]
        rw [← hinv, inv_eq_one_div, inv_eq_one_div]
        exact one_div_le_one_div_of_le h1 hexp_lo
      have h3 : (1 - η_t)⁻¹ ≤ 1 + 2 * η_t := by
        rw [inv_eq_one_div, div_le_iff₀ h1]; nlinarith
      exact h2.trans h3
    have hc_lo : (B_lo.card : ℝ) ≤ η_t * X + 1 := by
      rw [Nat.card_Ioc]
      have hle : ⌊X * Real.exp (-η_t)⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono (by
        calc X * Real.exp (-η_t) ≤ X * 1 :=
              mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith)) hX_pos.le
          _ = X := mul_one X)
      rw [Nat.cast_sub hle]
      have h1 : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX_pos.le
      have h2 : X * Real.exp (-η_t) - 1 ≤ (⌊X * Real.exp (-η_t)⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one (X * Real.exp (-η_t))]
      nlinarith
    have hc_hi : (B_hi.card : ℝ) ≤ 8 * η_t * X + 1 := by
      rw [Nat.card_Ioc]
      have hle : ⌊4 * X⌋₊ ≤ ⌊4 * X * Real.exp η_t⌋₊ := Nat.floor_mono (by
        calc 4 * X = 4 * X * 1 := (mul_one _).symm
          _ ≤ 4 * X * Real.exp η_t :=
              mul_le_mul_of_nonneg_left (Real.one_le_exp hη_pos.le) (by linarith))
      rw [Nat.cast_sub hle]
      have h1 : (⌊4 * X * Real.exp η_t⌋₊ : ℝ) ≤ 4 * X * Real.exp η_t :=
        Nat.floor_le (by positivity)
      have h2 : 4 * X - 1 ≤ (⌊4 * X⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (4 * X)]
      nlinarith
    nlinarith
  have hIdyad_sub : I_dyad ⊆ I_big := fun n hn ↦ by
    rw [Finset.mem_Ioc] at hn ⊢
    exact ⟨(Nat.floor_mono (by linarith)).trans_lt hn.1,
      hn.2.trans (Nat.floor_mono (by linarith))⟩
  have hpart_split : ∑ n ∈ I_big, ‖topBErr X δ₀ η_t f n‖ ^ 2 =
      (∑ n ∈ I_dyad, ‖topBErr X δ₀ η_t f n‖ ^ 2) +
      (∑ n ∈ I_big.filter (· ∉ I_dyad), ‖topBErr X δ₀ η_t f n‖ ^ 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not I_big (· ∈ I_dyad),
      show I_big.filter (· ∈ I_dyad) = I_dyad from
        Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hIdyad_sub)]
  set rem : ℕ → ℝ := fun n ↦
    (Real.log (n : ℝ) - ∑ p ∈ Pmid.filter (· ∣ n), Real.log (p : ℝ)) / Real.log X
  have hin_pt : ∀ n ∈ I_dyad,
      ‖topBErr X δ₀ η_t f n‖ ^ 2 ≤ 8 / (Real.log X) ^ 2 + 4 * rem n := fun n hn ↦ by
    have hn_gtX : X < (n : ℝ) := (Nat.floor_lt hX_pos.le).mp (Finset.mem_Ioc.mp hn).1
    have hn_le4X : (n : ℝ) ≤ 4 * X :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2).trans (Nat.floor_le (by linarith))
    have hn_pos : 0 < n := by exact_mod_cast (hX_pos.trans hn_gtX)
    have ht1 : trapTent (Real.log X) (Real.log (4 * X)) η_t (Real.log (n : ℝ)) = 1 :=
      trapTent_eq_one_of_mem_Icc hη_pos
        (Real.log_le_log hX_pos hn_gtX.le) (Real.log_le_log (hX_pos.trans hn_gtX) hn_le4X)
    have hrem_nn : 0 ≤ rem n := by
      dsimp only [rem]
      refine div_nonneg (sub_nonneg.mpr ?_) hlog_pos.le
      exact sum_log_primes_dvd_le hn_pos fun p hp ↦
        ⟨(Pretentious.mem_primesInRange.mp (Finset.mem_filter.mp hp).1).1,
          (Finset.mem_filter.mp hp).2⟩
    have hrem_le2 : rem n ≤ 2 := by
      dsimp only [rem]
      have hsum_nn : 0 ≤ ∑ p ∈ Pmid.filter (· ∣ n), Real.log (p : ℝ) :=
        Finset.sum_nonneg fun p hp ↦
          Real.log_nonneg (by exact_mod_cast (Pretentious.mem_primesInRange.mp
            (Finset.mem_filter.mp hp).1).1.one_le)
      have hlogn_le : Real.log (n : ℝ) ≤ 2 * Real.log X := by
        calc Real.log (n : ℝ) ≤ Real.log (4 * X) := Real.log_le_log (hX_pos.trans hn_gtX) hn_le4X
          _ = Real.log 4 + Real.log X := Real.log_mul (by norm_num) hX_pos.ne'
          _ ≤ 2 * Real.log X := by linarith
      rw [div_le_iff₀ hlog_pos]; linarith
    have hdiff_abs : |1 - topWSmooth X δ₀ η_t n| ≤ 2 / Real.log X + rem n := by
      have hw_eq : topWSmooth X δ₀ η_t n =
          (∑ p ∈ Pmid.filter (· ∣ n), Real.log (p : ℝ)) / Real.log X := by
        unfold topWSmooth; rw [ht1, one_mul]
      rw [hw_eq]
      have hid : 1 - (∑ p ∈ Pmid.filter (· ∣ n), Real.log (p : ℝ)) / Real.log X =
          rem n - (Real.log (n : ℝ) - Real.log X) / Real.log X := by
        dsimp only [rem]; field_simp [hlog_ne]; ring
      rw [hid]
      have h1 : 0 ≤ (Real.log (n : ℝ) - Real.log X) / Real.log X :=
        div_nonneg (sub_nonneg.mpr (Real.log_le_log hX_pos hn_gtX.le)) hlog_pos.le
      have h2 : (Real.log (n : ℝ) - Real.log X) / Real.log X ≤ 2 / Real.log X := by
        refine div_le_div_of_nonneg_right ?_ hlog_pos.le
        have : Real.log (n : ℝ) ≤ Real.log (4 * X) :=
          Real.log_le_log (hX_pos.trans hn_gtX) hn_le4X
        rw [Real.log_mul (by norm_num) hX_pos.ne'] at this; linarith
      rw [abs_le]; constructor <;> linarith
    have hnorm_le : ‖topBErr X δ₀ η_t f n‖ ≤ 2 / Real.log X + rem n := by
      unfold topBErr
      have hn' : n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊ := hn
      simp only [hn', ↓reduceIte]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖f n‖ * |1 - topWSmooth X δ₀ η_t n|
          ≤ 1 * (2 / Real.log X + rem n) :=
            mul_le_mul (hf n) hdiff_abs (abs_nonneg _) zero_le_one
        _ = 2 / Real.log X + rem n := one_mul _
    calc ‖topBErr X δ₀ η_t f n‖ ^ 2 ≤ (2 / Real.log X + rem n) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ ≤ 2 * (2 / Real.log X) ^ 2 + 2 * (rem n) ^ 2 := by
          nlinarith [sq_nonneg (2 / Real.log X - rem n)]
      _ = 8 / (Real.log X) ^ 2 + 2 * (rem n) ^ 2 := by ring
      _ ≤ 8 / (Real.log X) ^ 2 + 4 * rem n := by nlinarith
  set N₄ : ℕ := ⌊4 * X⌋₊
  have hN₄_le : (N₄ : ℝ) ≤ 4 * X := Nat.floor_le (by linarith)
  set E_rem : ℝ := (2 * Real.log (Real.log X) + 4 / Real.log X) +
    (Real.log X) ^ (19 / 20 : ℝ) * (Real.log (Real.log X) + 60) +
    (2 * Real.log X) * (2 * δ₀ + 50 / Real.log X)
  have hrem_sum : ∑ n ∈ I_dyad, rem n ≤ (4 * X / Real.log X) * E_rem :=
    top_T3_rem_sum_le hX1000 hlog10 hδ₀_pos hδ₀_le hPcut4 hPQ
  have hin_sum : ∑ n ∈ I_dyad, ‖topBErr X δ₀ η_t f n‖ ^ 2 ≤
      32 * X / (Real.log X) ^ 2 + (16 * X / Real.log X) * E_rem := by
    refine (Finset.sum_le_sum hin_pt).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hcard_D : (I_dyad.card : ℝ) ≤ 4 * X := by
      rw [Nat.card_Ioc]
      exact (Nat.cast_le.mpr (Nat.sub_le N₄ ⌊X⌋₊)).trans hN₄_le
    have h1 : (I_dyad.card : ℝ) * (8 / (Real.log X) ^ 2) ≤ 32 * X / (Real.log X) ^ 2 := by
      calc (I_dyad.card : ℝ) * (8 / (Real.log X) ^ 2)
          ≤ (4 * X) * (8 / (Real.log X) ^ 2) := mul_le_mul_of_nonneg_right hcard_D (by positivity)
        _ = 32 * X / (Real.log X) ^ 2 := by ring
    have h2 : 4 * ∑ n ∈ I_dyad, rem n ≤ (16 * X / Real.log X) * E_rem := by
      calc 4 * ∑ n ∈ I_dyad, rem n ≤ 4 * ((4 * X / Real.log X) * E_rem) :=
            mul_le_mul_of_nonneg_left hrem_sum (by norm_num)
        _ = (16 * X / Real.log X) * E_rem := by ring
    exact add_le_add h1 h2
  rw [hpart_split]
  have hrpow : (Real.log X) ^ (19 / 20 : ℝ) / Real.log X = (Real.log X) ^ (-(1 / 20 : ℝ)) := by
    rw [show -(1 / 20 : ℝ) = (19 / 20 : ℝ) - 1 by norm_num, Real.rpow_sub hlog_pos, Real.rpow_one]
  have halg : 32 * X / (Real.log X) ^ 2 + (16 * X / Real.log X) * E_rem + (36 * η_t * X + 8) ≤
      X * (36 * η_t + 64 * δ₀ + 2000 / Real.log X +
        16 * (Real.log X) ^ (-(1 / 20 : ℝ)) * (Real.log (Real.log X) + 60) +
        64 * Real.log (Real.log X) / Real.log X + 16 / X) := by
    dsimp only [E_rem]
    have hlog2 : 1 / (Real.log X) ^ 2 ≤ 1 / Real.log X := by
      have : Real.log X ≤ (Real.log X) ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le hlog_pos this
    have h32 : 32 * X / (Real.log X) ^ 2 ≤ 32 * X / Real.log X := by
      rw [show 32 * X / (Real.log X) ^ 2 = (32 * X) * (1 / (Real.log X) ^ 2) by ring,
        show 32 * X / Real.log X = (32 * X) * (1 / Real.log X) by ring]
      exact mul_le_mul_of_nonneg_left hlog2 (by linarith)
    have h64 : 64 * X / (Real.log X) ^ 2 ≤ 64 * X / Real.log X := by
      rw [show 64 * X / (Real.log X) ^ 2 = (64 * X) * (1 / (Real.log X) ^ 2) by ring,
        show 64 * X / Real.log X = (64 * X) * (1 / Real.log X) by ring]
      exact mul_le_mul_of_nonneg_left hlog2 (by linarith)
    have hmid : (16 * X / Real.log X) * ((Real.log X) ^ (19 / 20 : ℝ) *
          (Real.log (Real.log X) + 60)) =
        X * (16 * (Real.log X) ^ (-(1 / 20 : ℝ)) * (Real.log (Real.log X) + 60)) := by
      rw [← hrpow]; ring
    have hexp : (16 * X / Real.log X) *
          ((2 * Real.log (Real.log X) + 4 / Real.log X) +
            (Real.log X) ^ (19 / 20 : ℝ) * (Real.log (Real.log X) + 60) +
            (2 * Real.log X) * (2 * δ₀ + 50 / Real.log X)) =
        32 * X * Real.log (Real.log X) / Real.log X + 64 * X / (Real.log X) ^ 2 +
        X * (16 * (Real.log X) ^ (-(1 / 20 : ℝ)) * (Real.log (Real.log X) + 60)) +
        64 * δ₀ * X + 1600 * X / Real.log X := by
      rw [mul_add, mul_add, hmid]
      have h1 : (16 * X / Real.log X) * (2 * Real.log (Real.log X) + 4 / Real.log X) =
          32 * X * Real.log (Real.log X) / Real.log X + 64 * X / (Real.log X) ^ 2 := by ring
      have h2 : (16 * X / Real.log X) * ((2 * Real.log X) * (2 * δ₀ + 50 / Real.log X)) =
          64 * δ₀ * X + 1600 * X / Real.log X := by
        field_simp [hlog_ne]; ring
      linarith
    have hXinv : X * (16 / X) = 16 := by field_simp [hX_pos.ne']
    have hloglog_nn : 0 ≤ Real.log (Real.log X) := Real.log_nonneg (by linarith)
    have hll_le : 32 * X * Real.log (Real.log X) / Real.log X ≤
        X * (64 * Real.log (Real.log X) / Real.log X) := by
      have hnn : 0 ≤ X * Real.log (Real.log X) / Real.log X := by positivity
      calc 32 * X * Real.log (Real.log X) / Real.log X
          = 32 * (X * Real.log (Real.log X) / Real.log X) := by ring
        _ ≤ 64 * (X * Real.log (Real.log X) / Real.log X) := by linarith
        _ = X * (64 * Real.log (Real.log X) / Real.log X) := by ring
    have h2000 : 32 * X / Real.log X + 64 * X / Real.log X + 1600 * X / Real.log X ≤
        X * (2000 / Real.log X) := by
      have hnn : 0 ≤ X / Real.log X := by positivity
      calc 32 * X / Real.log X + 64 * X / Real.log X + 1600 * X / Real.log X
          = 1696 * (X / Real.log X) := by ring
        _ ≤ 2000 * (X / Real.log X) := by linarith
        _ = X * (2000 / Real.log X) := by ring
    have hrhs : X * (36 * η_t + 64 * δ₀ + 2000 / Real.log X +
          16 * (Real.log X) ^ (-(1 / 20 : ℝ)) * (Real.log (Real.log X) + 60) +
          64 * Real.log (Real.log X) / Real.log X + 16 / X) =
        36 * η_t * X + 64 * δ₀ * X + X * (2000 / Real.log X) +
        X * (16 * (Real.log X) ^ (-(1 / 20 : ℝ)) * (Real.log (Real.log X) + 60)) +
        X * (64 * Real.log (Real.log X) / Real.log X) + X * (16 / X) := by ring
    rw [hrhs]
    linarith [hXinv, hll_le, h2000, h32, h64, hexp]
  linarith

/-- Asymptotic threshold bundle for `exists_sum_dyadicDirichletPoly_top_T3_le`. -/
theorem top_T3_eventually {ε c₀ C_HM C_HMT η_tgt : ℝ}
    (hε : 0 < ε) (hc₀ : 0 < c₀) (hC_HM : 0 < C_HM) (hC_HMT : 0 < C_HMT) (hη_tgt : 0 < η_tgt) :
    let δ₀ : ℝ := min (1 / 4) (ε / (3000 * C_HM))
    let η_t : ℝ := min (1 / 10) (ε / (3000 * C_HM))
    let c : ℝ := δ₀ / 2
    ∀ᶠ X : ℝ in atTop,
      1000 ≤ X ∧ 10 ≤ Real.log X ∧ max 10 (Real.exp (6 / c)) ≤ X ∧
      4 ≤ topT3Pcut X ∧ topT3Pcut X < topT3Phi X δ₀ ∧
      (topT3K X δ₀ : ℝ) ≤ 2 * Real.log X ∧
      Real.exp ((c₀ / 2) * (Real.log X) ^ (1 / 20 : ℝ)) ≤ X ^ (1 / 5 : ℝ) ∧
      Real.exp (-(c₀ / 2) * (Real.log X) ^ (1 / 20 : ℝ)) ≤ 1 ∧
      (∀ k < topT3K X δ₀, X ^ c ≤ topT3Y1 X η_t k) ∧
      3 * C_HM * (36 * η_t + 64 * δ₀ + 2000 / Real.log X +
        16 * (Real.log X) ^ (-(1 / 20 : ℝ)) * (Real.log (Real.log X) + 60) +
        64 * Real.log (Real.log X) / Real.log X + 16 / X) ≤ ε / 3 ∧
      3 * X ^ (1 / 5 : ℝ) * (256 * Real.log X / (η_t * (X / (4 * π)))) ^ 2 ≤ ε / 3 ∧
      C_HMT * (2 / X + Real.log (Real.log (X ^ c)) / Real.log (X ^ c)) ≤ (2 / 3) * η_tgt := by
  intro δ₀ η_t c
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
  have hδ₀_le : δ₀ ≤ 1 / 4 := min_le_left _ _
  have hη_pos : 0 < η_t := by dsimp only [η_t]; positivity
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hlog_top : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have h1 : Tendsto (fun u : ℝ ↦ u ^ (19 / 20 : ℝ) / u) atTop (nhds 0) := by
    have h := tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 20 by norm_num)
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [show -(1 / 20 : ℝ) = (19 / 20 : ℝ) - 1 by norm_num, Real.rpow_sub hu, Real.rpow_one]
  have h2 : Tendsto (fun u : ℝ ↦ u ^ (1 / 20 : ℝ) / u) atTop (nhds 0) := by
    have h := tendsto_rpow_neg_atTop (show (0 : ℝ) < 19 / 20 by norm_num)
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [show -(19 / 20 : ℝ) = (1 / 20 : ℝ) - 1 by norm_num, Real.rpow_sub hu, Real.rpow_one]
  have h3 : Tendsto (fun u : ℝ ↦ u ^ (-(1 / 20 : ℝ)) * (Real.log u + 60)) atTop (nhds 0) := by
    have ha : Tendsto (fun u : ℝ ↦ Real.log u / u ^ (1 / 20 : ℝ)) atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 20 by norm_num)).tendsto_div_nhds_zero
    have hb : Tendsto (fun u : ℝ ↦ 60 * u ^ (-(1 / 20 : ℝ))) atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 20 by norm_num)).const_mul (60 : ℝ)
    have hab : Tendsto (fun u : ℝ ↦ Real.log u / u ^ (1 / 20 : ℝ) +
        60 * u ^ (-(1 / 20 : ℝ))) atTop (nhds 0) := by
      simpa only [add_zero] using ha.add hb
    refine hab.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [Real.rpow_neg hu.le, mul_add, inv_mul_eq_div, mul_comm (60 : ℝ)]
  have h4 : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u _
    rw [Real.rpow_one]
  have h5 : Tendsto (fun X : ℝ ↦ (Real.log X) ^ 2 / X ^ (9 / 5 : ℝ)) atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 9 / 10 by norm_num)).tendsto_div_nhds_zero
    have hsq : Tendsto (fun X : ℝ ↦ (Real.log X / X ^ (9 / 10 : ℝ)) ^ 2) atTop (nhds 0) := by
      simpa using h.pow 2
    refine hsq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    rw [div_pow, ← Real.rpow_natCast (X ^ (9 / 10 : ℝ)) 2, ← Real.rpow_mul hX.le]; norm_num
  have h6 : Tendsto (fun X : ℝ ↦ 1 / Real.log X) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have h7 : Tendsto (fun X : ℝ ↦ 1 / X) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h8 : Tendsto (fun X : ℝ ↦ Real.log (Real.log (X ^ c)) / Real.log (X ^ c)) atTop (nhds 0) :=
    h4.comp (hlog_top.comp (tendsto_rpow_atTop hc_pos))
  have hsmall_err : 0 < ε / (3000 * C_HM) := by positivity
  have htail_eps : 0 < (ε / 9) * (η_t / (1024 * π)) ^ 2 := by positivity
  filter_upwards [eventually_ge_atTop (max 1000 (max (Real.exp (6 / c))
      ((4 / Real.exp (-η_t)) ^ (1 / c)))),
    hlog_top.eventually_ge_atTop (max 10 ((Real.log 4) ^ (20 / 19 : ℝ))),
    (h1.comp hlog_top).eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    (h2.comp hlog_top).eventually (Iio_mem_nhds (show (0 : ℝ) < 2 / (5 * c₀) by positivity)),
    (h3.comp hlog_top).eventually (Iio_mem_nhds hsmall_err),
    (h4.comp hlog_top).eventually (Iio_mem_nhds hsmall_err),
    h5.eventually (Iio_mem_nhds htail_eps),
    h6.eventually (Iio_mem_nhds (show 0 < min (1 / 10) (ε / (100000 * C_HM)) by positivity)),
    h7.eventually (Iio_mem_nhds (show 0 < min (ε / (10000 * C_HM)) (η_tgt / (6 * C_HMT))
      by positivity)),
    h8.eventually (Iio_mem_nhds (show 0 < η_tgt / (3 * C_HMT) by positivity))] with
      X hX_big hlog_big hr19 hr120 h3b h4b h5b h6b h7b h8b
  have hX1000 : 1000 ≤ X := (le_max_left _ _).trans hX_big
  have hX_pos : 0 < X := by linarith
  have hX_c_exp : max 10 (Real.exp (6 / c)) ≤ X :=
    max_le (by linarith) ((le_max_left _ _).trans ((le_max_right _ _).trans hX_big))
  have hX_y1 : (4 / Real.exp (-η_t)) ^ (1 / c) ≤ X :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hX_big)
  have hlog10 : 10 ≤ Real.log X := (le_max_left _ _).trans hlog_big
  have hlog_pos : 0 < Real.log X := by linarith
  have hPcut4 : 4 ≤ topT3Pcut X := by
    rw [topT3Pcut_def]
    have hlog4_le : Real.log 4 ≤ (Real.log X) ^ (19 / 20 : ℝ) := by
      have h1' : (Real.log 4) ^ (20 / 19 : ℝ) ≤ Real.log X := (le_max_right _ _).trans hlog_big
      have h2' := Real.rpow_le_rpow (Real.rpow_nonneg (Real.log_nonneg (by norm_num)) _) h1'
        (show (0 : ℝ) ≤ 19 / 20 by norm_num)
      rw [← Real.rpow_mul (Real.log_nonneg (by norm_num)),
        show (20 / 19 : ℝ) * (19 / 20 : ℝ) = 1 by norm_num, Real.rpow_one] at h2'
      exact h2'
    calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp ((Real.log X) ^ (19 / 20 : ℝ)) := Real.exp_le_exp.mpr hlog4_le
  have hPQ : topT3Pcut X < topT3Phi X δ₀ := by
    rw [topT3Pcut_def, topT3Phi_def, Real.rpow_def_of_pos hX_pos]
    apply Real.exp_lt_exp.mpr
    have h1' : (Real.log X) ^ (19 / 20 : ℝ) < (1 / 2) * Real.log X := by
      dsimp only [Function.comp_apply] at hr19
      exact (div_lt_iff₀ hlog_pos).mp hr19
    nlinarith
  have hK_le : (topT3K X δ₀ : ℝ) ≤ 2 * Real.log X := by
    rw [topT3K_def]
    have hlog2_ge : (6 / 10 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hrat_le : Real.log (topT3Phi X δ₀ / topT3Pcut X) / Real.log 2 ≤ 2 * Real.log X - 1 := by
      have hnum2 : Real.log (topT3Phi X δ₀ / topT3Pcut X) ≤ Real.log X := by
        rw [Real.log_div (by rw [topT3Phi_def]; positivity) (by linarith),
          topT3Phi_def, topT3Pcut_def, Real.log_rpow hX_pos, Real.log_exp]
        have : 0 ≤ (Real.log X) ^ (19 / 20 : ℝ) := Real.rpow_nonneg hlog_pos.le _
        nlinarith
      calc Real.log (topT3Phi X δ₀ / topT3Pcut X) / Real.log 2
          ≤ Real.log X / (6 / 10) :=
            div_le_div₀ (by positivity) hnum2 (by norm_num) hlog2_ge
        _ ≤ 2 * Real.log X - 1 := by linarith
    have hnn : 0 ≤ Real.log (topT3Phi X δ₀ / topT3Pcut X) / Real.log 2 :=
      div_nonneg (Real.log_nonneg ((one_le_div (by linarith)).mpr hPQ.le))
        (Real.log_pos one_lt_two).le
    have hceil_lt := Nat.ceil_lt_add_one hnn
    linarith
  have hexp_le_X15 : Real.exp ((c₀ / 2) * (Real.log X) ^ (1 / 20 : ℝ)) ≤ X ^ (1 / 5 : ℝ) := by
    rw [Real.rpow_def_of_pos hX_pos]
    apply Real.exp_le_exp.mpr
    dsimp only [Function.comp_apply] at hr120
    have h1' : (Real.log X) ^ (1 / 20 : ℝ) < (2 / (5 * c₀)) * Real.log X :=
      (div_lt_iff₀ hlog_pos).mp hr120
    have h2' := mul_le_mul_of_nonneg_left h1'.le (show 0 ≤ c₀ / 2 by positivity)
    have hsimp : (c₀ / 2) * ((2 / (5 * c₀)) * Real.log X) = Real.log X * (1 / 5) := by
      field_simp [hc₀.ne']
    linarith
  have hexp_neg_le1 : Real.exp (-(c₀ / 2) * (Real.log X) ^ (1 / 20 : ℝ)) ≤ 1 := by
    refine (Real.exp_le_exp.mpr ?_).trans_eq Real.exp_zero
    have : 0 ≤ (Real.log X) ^ (1 / 20 : ℝ) := Real.rpow_nonneg hlog_pos.le _
    nlinarith
  have hY1_ge : ∀ k < topT3K X δ₀, X ^ c ≤ topT3Y1 X η_t k := by
    intro k hk
    rw [topT3Y1_def]
    have hPk_le : topT3Pk X k ≤ 2 * topT3Phi X δ₀ := by
      have hk_le' : (k : ℝ) ≤ Real.log (topT3Phi X δ₀ / topT3Pcut X) / Real.log 2 := by
        by_contra hgt; push Not at hgt
        have : topT3K X δ₀ ≤ k := by rw [topT3K_def]; exact Nat.ceil_le.mpr hgt.le
        omega
      have h2k : (2 : ℝ) ^ k ≤ topT3Phi X δ₀ / topT3Pcut X := by
        have h1' : (k : ℝ) * Real.log 2 ≤ Real.log (topT3Phi X δ₀ / topT3Pcut X) :=
          (le_div_iff₀ (Real.log_pos one_lt_two)).mp hk_le'
        rw [← Real.log_pow] at h1'
        have h2' := Real.exp_le_exp.mpr h1'
        rwa [Real.exp_log (pow_pos two_pos _),
          Real.exp_log (div_pos (by rw [topT3Phi_def]; positivity) (by linarith))] at h2'
      rw [topT3Pk_def]
      have h3' := mul_le_mul_of_nonneg_left h2k (show 0 ≤ topT3Pcut X by linarith)
      rw [mul_div_cancel₀ _ (by linarith)] at h3'
      linarith [show 0 < topT3Phi X δ₀ by rw [topT3Phi_def]; positivity]
    have hrat : X ^ c ≤ X * Real.exp (-η_t) / (4 * topT3Phi X δ₀) := by
      have hPhi_pos : 0 < topT3Phi X δ₀ := by rw [topT3Phi_def]; positivity
      rw [le_div_iff₀ (by positivity)]
      have hXc : 4 / Real.exp (-η_t) ≤ X ^ c := by
        have h1' := Real.rpow_le_rpow (by positivity) hX_y1 hc_pos.le
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hc_pos.ne', Real.rpow_one] at h1'
      have h1' : X ^ c * (4 * topT3Phi X δ₀) =
          (4 / Real.exp (-η_t)) * X ^ (1 - c) * Real.exp (-η_t) := by
        rw [topT3Phi_def]
        have hsum : c + (1 - δ₀) = 1 - c := by dsimp only [c]; ring
        have hmul : X ^ c * X ^ (1 - δ₀) = X ^ (1 - c) := by rw [← Real.rpow_add hX_pos, hsum]
        calc X ^ c * (4 * X ^ (1 - δ₀)) = 4 * (X ^ c * X ^ (1 - δ₀)) := by ring
          _ = 4 * X ^ (1 - c) := by rw [hmul]
          _ = (4 / Real.exp (-η_t)) * X ^ (1 - c) * Real.exp (-η_t) := by
              field_simp [(Real.exp_pos _).ne']
      have h3' : (4 / Real.exp (-η_t)) * X ^ (1 - c) ≤ X := by
        calc (4 / Real.exp (-η_t)) * X ^ (1 - c)
            ≤ X ^ c * X ^ (1 - c) := mul_le_mul_of_nonneg_right hXc (by positivity)
          _ = X ^ (c + (1 - c)) := (Real.rpow_add hX_pos _ _).symm
          _ = X := by rw [add_sub_cancel, Real.rpow_one]
      calc X ^ c * (4 * topT3Phi X δ₀)
          = (4 / Real.exp (-η_t)) * X ^ (1 - c) * Real.exp (-η_t) := h1'
        _ ≤ X * Real.exp (-η_t) := mul_le_mul_of_nonneg_right h3' (Real.exp_pos _).le
    calc X ^ c ≤ X * Real.exp (-η_t) / (4 * topT3Phi X δ₀) := hrat
      _ ≤ X * Real.exp (-η_t) / (2 * topT3Pk X k) :=
          div_le_div_of_nonneg_left (by positivity)
            (by rw [topT3Pk_def, topT3Pcut_def]; positivity) (by linarith)
  refine ⟨hX1000, hlog10, hX_c_exp, hPcut4, hPQ, hK_le, hexp_le_X15, hexp_neg_le1, hY1_ge,
    ?_, ?_, ?_⟩
  · have hη_bd : η_t ≤ ε / (3000 * C_HM) := min_le_right _ _
    have hδ_bd : δ₀ ≤ ε / (3000 * C_HM) := min_le_right _ _
    have h6_bd : 1 / Real.log X ≤ ε / (100000 * C_HM) :=
      (lt_of_lt_of_le h6b (min_le_right _ _)).le
    have h7_bd : 1 / X ≤ ε / (10000 * C_HM) := (lt_of_lt_of_le h7b (min_le_left _ _)).le
    dsimp only [Function.comp_apply] at h3b h4b
    have h_t1 : 3 * C_HM * (36 * η_t) ≤ 108 / 3000 * ε := by
      have := mul_le_mul_of_nonneg_left hη_bd (show 0 ≤ 108 * C_HM by positivity)
      have e : 108 * C_HM * (ε / (3000 * C_HM)) = 108 / 3000 * ε := by
        field_simp [hC_HM.ne']
      linarith
    have h_t2 : 3 * C_HM * (64 * δ₀) ≤ 192 / 3000 * ε := by
      have := mul_le_mul_of_nonneg_left hδ_bd (show 0 ≤ 192 * C_HM by positivity)
      have e : 192 * C_HM * (ε / (3000 * C_HM)) = 192 / 3000 * ε := by
        field_simp [hC_HM.ne']
      linarith
    have h_t3 : 3 * C_HM * (2000 / Real.log X) ≤ 60 / 1000 * ε := by
      have := mul_le_mul_of_nonneg_left h6_bd (show 0 ≤ 6000 * C_HM by positivity)
      have e1 : 6000 * C_HM * (1 / Real.log X) = 3 * C_HM * (2000 / Real.log X) := by ring
      have e2 : 6000 * C_HM * (ε / (100000 * C_HM)) = 60 / 1000 * ε := by
        field_simp [hC_HM.ne']; ring
      linarith
    have h_t4 : 3 * C_HM * (16 * (Real.log X) ^ (-(1 / 20 : ℝ)) *
          (Real.log (Real.log X) + 60)) ≤ 48 / 3000 * ε := by
      have := mul_le_mul_of_nonneg_left h3b.le (show 0 ≤ 48 * C_HM by positivity)
      have e : 48 * C_HM * (ε / (3000 * C_HM)) = 48 / 3000 * ε := by
        field_simp [hC_HM.ne']
      linarith
    have h_t5 : 3 * C_HM * (64 * Real.log (Real.log X) / Real.log X) ≤ 192 / 3000 * ε := by
      have := mul_le_mul_of_nonneg_left h4b.le (show 0 ≤ 192 * C_HM by positivity)
      have e1 : 192 * C_HM * (Real.log (Real.log X) / Real.log X) =
          3 * C_HM * (64 * Real.log (Real.log X) / Real.log X) := by ring
      have e2 : 192 * C_HM * (ε / (3000 * C_HM)) = 192 / 3000 * ε := by
        field_simp [hC_HM.ne']
      linarith
    have h_t6 : 3 * C_HM * (16 / X) ≤ 48 / 10000 * ε := by
      have := mul_le_mul_of_nonneg_left h7_bd (show 0 ≤ 48 * C_HM by positivity)
      have e1 : 48 * C_HM * (1 / X) = 3 * C_HM * (16 / X) := by ring
      have e2 : 48 * C_HM * (ε / (10000 * C_HM)) = 48 / 10000 * ε := by
        field_simp [hC_HM.ne']
      linarith
    linarith
  · have hrew : 3 * X ^ (1 / 5 : ℝ) * (256 * Real.log X / (η_t * (X / (4 * π)))) ^ 2 =
        3 * (1024 * π / η_t) ^ 2 * ((Real.log X) ^ 2 / X ^ (9 / 5 : ℝ)) := by
      have hXpow : X ^ (1 / 5 : ℝ) / X ^ (2 : ℕ) = 1 / X ^ (9 / 5 : ℝ) := by
        rw [← Real.rpow_natCast X 2, ← Real.rpow_sub hX_pos,
          show (1 / 5 : ℝ) - (2 : ℕ) = -(9 / 5 : ℝ) by norm_num, Real.rpow_neg hX_pos.le,
          one_div]
      calc 3 * X ^ (1 / 5 : ℝ) * (256 * Real.log X / (η_t * (X / (4 * π)))) ^ 2
          = 3 * (1024 * π / η_t) ^ 2 * ((Real.log X) ^ 2 * (X ^ (1 / 5 : ℝ) / X ^ (2 : ℕ))) := by
            field_simp [hη_pos.ne', hX_pos.ne', Real.pi_ne_zero]; ring
        _ = 3 * (1024 * π / η_t) ^ 2 * ((Real.log X) ^ 2 / X ^ (9 / 5 : ℝ)) := by
            rw [hXpow]; ring
    rw [hrew]
    have hmul := mul_le_mul_of_nonneg_left h5b.le
      (show 0 ≤ 3 * (1024 * π / η_t) ^ 2 by positivity)
    have hsimp : 3 * (1024 * π / η_t) ^ 2 * ((ε / 9) * (η_t / (1024 * π)) ^ 2) = ε / 3 := by
      field_simp [hη_pos.ne', Real.pi_ne_zero]; ring
    linarith
  · have h7' : 1 / X ≤ η_tgt / (6 * C_HMT) := (lt_of_lt_of_le h7b (min_le_right _ _)).le
    have h8' : Real.log (Real.log (X ^ c)) / Real.log (X ^ c) ≤ η_tgt / (3 * C_HMT) := h8b.le
    have h1' : C_HMT * (2 / X) ≤ (1 / 3) * η_tgt := by
      have := mul_le_mul_of_nonneg_left h7' (show 0 ≤ 2 * C_HMT by positivity)
      have e1 : 2 * C_HMT * (1 / X) = C_HMT * (2 / X) := by ring
      have e2 : 2 * C_HMT * (η_tgt / (6 * C_HMT)) = (1 / 3) * η_tgt := by
        field_simp [hC_HMT.ne']; ring
      linarith
    have h2' : C_HMT * (Real.log (Real.log (X ^ c)) / Real.log (X ^ c)) ≤ (1 / 3) * η_tgt := by
      have := mul_le_mul_of_nonneg_left h8' hC_HMT.le
      have e : C_HMT * (η_tgt / (3 * C_HMT)) = (1 / 3) * η_tgt := by
        field_simp [hC_HMT.ne']
      linarith
    linarith

end PaperLib.Pretentious
