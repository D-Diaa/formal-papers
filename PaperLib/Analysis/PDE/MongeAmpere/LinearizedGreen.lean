module

public import PaperLib.Analysis.PDE.MongeAmpere.GreenStep

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Interior `L^q` (`q > n / 2`) Maximum Principle for Linearized Monge–Ampère Equations

Pure-proof under standard Lean axioms of the Le–Nguyen interior `L^q` (`q > n / 2`, `n ≥ 2`)
Green's function maximum
principle on normalized Monge–Ampère sections (`S` with `ball 0 r₁ ⊆ S ⊆ ball 0 r₂`,
`u ∈ C(closure S) ∩ C^∞(S)` convex, `0 ≤ u`, `u = 1` on `frontier S`, `lam ≤ det D²u ≤ Lam`),
built on `GreenStep.lean`:

* **Section 1**: Fixed sublevel upper bound (`linearizedMongeAmpere_sublevel_upper_bound`) combining
  smooth normalized bumps, `exists_classical_dirichlet_zero_of_smooth`, `green_step_lemma`,
  `dyadic_recurrence_bound`, `green_representation_le`, and `ENNReal.lintegral_mul_le_Lp_mul_Lq`.
* **Section 2**: Main public theorems `linearizedMongeAmpere_interior_lq_upper_bound` and
  `linearizedMongeAmpere_interior_lq_max_principle`.
-/

public section

noncomputable section

open PaperLib.PDE (det_mongeAmpereHessian mongeAmpereDet mongeAmpereHessian
  mongeAmpereHessian_posSemidef_of_convexOn)
namespace TauCeti.PDE

open Filter InnerProductSpace _root_.MeasureTheory Metric Module Set
open TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

section SublevelEstimate

private lemma exists_core_index_K {n : ℕ} (hn : 2 ≤ n)
    {a s_a h₀ lam C_M C_vol M_f ε : ℝ}
    (ha_gt1 : 1 < a) (hsa_gt1 : 1 < s_a) (hsa_sq : s_a ^ 2 = a)
    (hh₀_pos : 0 < h₀) (hlam : 0 < lam) (hCM_pos : 0 < C_M)
    (hCvol_pos : 0 < C_vol) (hMf : 0 ≤ M_f) (hε : 0 < ε) :
    let ρ : ℝ := s_a ^ (n - 2)
    ∃ K : ℕ,
      M_f * ((if n = 2 then 2 * C_M * ((K : ℝ) + 1) else 2 * C_M * ρ ^ K) *
        (C_vol / (s_a ^ n) ^ K) + (h₀ / a ^ K) / ((n : ℝ) * lam)) ≤ ε / 3 := by
  intro ρ
  have ha_pos : 0 < a := by linarith
  have hsa_pos : 0 < s_a := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  by_cases hn2 : n = 2
  · have hlog_pos : 0 < Real.log a := Real.log_pos ha_gt1
    set C_in' : ℝ := 2 * C_M * (a / (Real.log a / 2)) * C_vol + h₀ / ((n : ℝ) * lam)
    have hCin'_pos : 0 < C_in' := by positivity
    have hinv_lt1 : 1 / s_a < 1 := (div_lt_one hsa_pos).mpr hsa_gt1
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos (show 0 < ε / 3 by linarith)
      (show 0 < (M_f + 1) * C_in' by positivity)) hinv_lt1
    refine ⟨K, ?_⟩
    simp only [hn2, ite_true]
    have hsa_eq : Real.sqrt a = s_a := by rw [← hsa_sq, Real.sqrt_sq hsa_pos.le]
    have hnat := nat_add_rpow_le_geom ha_gt1 (show (0 : ℝ) < 1 by norm_num) K
    simp only [Real.rpow_one, mul_one, hsa_eq] at hnat
    have hK1_le : (K : ℝ) + 1 ≤ (a / (Real.log a / 2)) * s_a ^ K := by linarith
    have hdiv1 : ((K : ℝ) + 1) * (C_vol / (s_a ^ 2) ^ K) ≤
        (a / (Real.log a / 2)) * C_vol * (1 / s_a) ^ K := by
      have h1 : (s_a ^ 2) ^ K = s_a ^ K * s_a ^ K := by
        rw [← pow_mul, show 2 * K = K + K by omega, pow_add]
      have hmul := mul_le_mul_of_nonneg_right hK1_le
        (show 0 ≤ C_vol / (s_a ^ 2) ^ K by positivity)
      calc ((K : ℝ) + 1) * (C_vol / (s_a ^ 2) ^ K)
          ≤ (a / (Real.log a / 2)) * s_a ^ K * (C_vol / (s_a ^ 2) ^ K) := hmul
        _ = (a / (Real.log a / 2)) * C_vol * (1 / s_a) ^ K := by
            rw [h1, one_div_pow]; field_simp [(pow_pos hsa_pos K).ne']
    have hdiv2 : (h₀ / a ^ K) / ((2 : ℝ) * lam) ≤ (h₀ / ((2 : ℝ) * lam)) * (1 / s_a) ^ K := by
      have haK : s_a ^ K ≤ a ^ K := by
        rw [← hsa_sq, ← pow_mul]
        exact pow_le_pow_right₀ hsa_gt1.le (by omega)
      have hle : h₀ / a ^ K ≤ h₀ / s_a ^ K :=
        div_le_div_of_nonneg_left hh₀_pos.le (pow_pos hsa_pos K) haK
      calc h₀ / a ^ K / (2 * lam) ≤ h₀ / s_a ^ K / (2 * lam) :=
            div_le_div_of_nonneg_right hle (by positivity)
        _ = h₀ / (2 * lam) * (1 / s_a) ^ K := by
            rw [one_div_pow]; field_simp [(pow_pos hsa_pos K).ne', hlam.ne']
    have hbr : 2 * C_M * ((K : ℝ) + 1) * (C_vol / (s_a ^ 2) ^ K) + (h₀ / a ^ K) / (2 * lam) ≤
        C_in' * (1 / s_a) ^ K := by
      have h1 := mul_le_mul_of_nonneg_left hdiv1 (show 0 ≤ 2 * C_M by positivity)
      have hcast : ((n : ℝ) * lam) = 2 * lam := by simp [hn2]
      simp only [C_in', hcast]
      linarith
    have hfin : (M_f + 1) * (C_in' * (1 / s_a) ^ K) < ε / 3 := by
      rw [← mul_assoc]
      exact (lt_div_iff₀' (show 0 < (M_f + 1) * C_in' by positivity)).mp
        (by simpa [mul_comm] using hK) |>.trans_eq (by ring)
    have hterm_nn : 0 ≤ 2 * C_M * ((K : ℝ) + 1) * (C_vol / (s_a ^ 2) ^ K) +
        (h₀ / a ^ K) / (2 * lam) := by positivity
    calc M_f * (2 * C_M * ((K : ℝ) + 1) * (C_vol / (s_a ^ 2) ^ K) +
            (h₀ / a ^ K) / ((2 : ℕ) * lam))
        ≤ (M_f + 1) * (2 * C_M * ((K : ℝ) + 1) * (C_vol / (s_a ^ 2) ^ K) +
            (h₀ / a ^ K) / (2 * lam)) := by
          norm_num; exact mul_le_mul_of_nonneg_right (by linarith) hterm_nn
      _ ≤ (M_f + 1) * (C_in' * (1 / s_a) ^ K) :=
          mul_le_mul_of_nonneg_left hbr (by linarith)
      _ ≤ ε / 3 := hfin.le
  · set C_in' : ℝ := 2 * C_M * C_vol + h₀ / ((n : ℝ) * lam)
    have hCin'_pos : 0 < C_in' := by positivity
    have hinv_lt1 : 1 / a < 1 := (div_lt_one ha_pos).mpr ha_gt1
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos (show 0 < ε / 3 by linarith)
      (show 0 < (M_f + 1) * C_in' by positivity)) hinv_lt1
    refine ⟨K, ?_⟩
    simp only [hn2, ite_false]
    have hpow_eq : ρ ^ K * (C_vol / (s_a ^ n) ^ K) = C_vol * (1 / a) ^ K := by
      have hsn : s_a ^ n = s_a ^ (n - 2) * a := by
        rw [← hsa_sq, ← pow_add, Nat.sub_add_cancel hn]
      simp only [ρ, hsn, mul_pow, one_div_pow]
      field_simp [(pow_pos hsa_pos (n - 2)).ne', (pow_pos ha_pos K).ne']
    have hbr : 2 * C_M * ρ ^ K * (C_vol / (s_a ^ n) ^ K) + (h₀ / a ^ K) / ((n : ℝ) * lam) =
        C_in' * (1 / a) ^ K := by
      rw [mul_assoc (2 * C_M), hpow_eq]
      simp only [C_in', one_div_pow]
      field_simp [hn_pos.ne', hlam.ne', (pow_pos ha_pos K).ne']
    rw [hbr]
    have hfin : (M_f + 1) * (C_in' * (1 / a) ^ K) < ε / 3 := by
      rw [← mul_assoc]
      exact (lt_div_iff₀' (show 0 < (M_f + 1) * C_in' by positivity)).mp
        (by simpa [mul_comm] using hK) |>.trans_eq (by ring)
    calc M_f * (C_in' * (1 / a) ^ K) ≤ (M_f + 1) * (C_in' * (1 / a) ^ K) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ ε / 3 := hfin.le

private lemma green_outer_lp_sum {n : ℕ} (hn : 2 ≤ n)
    {a s_a pr C_M V₀ C_vol : ℝ}
    (ha_gt1 : 1 < a) (hsa_gt1 : 1 < s_a) (hsa_pos : 0 < s_a) (hsa_sq : s_a ^ 2 = a)
    (hpr_pos : 0 < pr) (hCM_pos : 0 < C_M) (hV₀_pos : 0 < V₀) (hCvol_pos : 0 < C_vol)
    (hexp_neg : pr * ((n : ℝ) - 2) - (n : ℝ) < 0)
    {M : ℕ → ℝ} (hM_nn : ∀ k, 0 ≤ M k) (K : ℕ)
    (hMk_bd : ∀ k ≤ K,
      M k ≤ if n = 2 then 2 * C_M * ((k : ℝ) + 1) else 2 * C_M * (s_a ^ (n - 2)) ^ k) :
    let β : ℝ := s_a ^ (pr * ((n : ℝ) - 2) - (n : ℝ))
    let ρ : ℝ := s_a ^ (n - 2)
    M 0 ^ pr * V₀ + ∑ j ∈ Finset.range K, M (j + 1) ^ pr * (C_vol / (s_a ^ n) ^ j) ≤
      (2 * C_M) ^ pr * V₀ +
        if n = 2 then
          (2 * C_M) ^ pr * (a / (Real.log a / (2 * pr)) ^ pr) * C_vol * (1 / (1 - 1 / s_a))
        else
          (2 * C_M * ρ) ^ pr * C_vol * (1 / (1 - β)) := by
  intro β ρ
  have hρ_ge1 : 1 ≤ ρ := one_le_pow₀ hsa_gt1.le
  have hsa_eq : Real.sqrt a = s_a := by rw [← hsa_sq, Real.sqrt_sq hsa_pos.le]
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos hsa_pos _
  have hβ_lt1 : β < 1 := Real.rpow_lt_one_of_one_lt_of_neg hsa_gt1 hexp_neg
  have hM0_le : M 0 ≤ 2 * C_M := by
    have h0 := hMk_bd 0 (Nat.zero_le K)
    split_ifs at h0 <;> simpa using h0
  have h0_term : M 0 ^ pr * V₀ ≤ (2 * C_M) ^ pr * V₀ :=
    mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (hM_nn 0) hM0_le hpr_pos.le) hV₀_pos.le
  by_cases hn2 : n = 2
  · simp only [hn2, ite_true]
    refine add_le_add h0_term ?_
    have hterm : ∀ j ∈ Finset.range K,
        M (j + 1) ^ pr * (C_vol / (s_a ^ 2) ^ j) ≤
          (2 * C_M) ^ pr * (a / (Real.log a / (2 * pr)) ^ pr) * C_vol * (1 / s_a) ^ j := by
      intro j hj
      have hjK : j + 1 ≤ K := Finset.mem_range.mp hj
      have hMj := hMk_bd (j + 1) hjK
      simp only [hn2, ite_true, Nat.cast_add, Nat.cast_one] at hMj
      have hMj' : M (j + 1) ≤ (2 * C_M) * ((j : ℝ) + 2) := by linarith
      have hpow_le : M (j + 1) ^ pr ≤ (2 * C_M) ^ pr * ((j : ℝ) + 2) ^ pr := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        exact Real.rpow_le_rpow (hM_nn (j + 1)) hMj' hpr_pos.le
      have hnat := nat_add_rpow_le_geom ha_gt1 hpr_pos j
      rw [hsa_eq] at hnat
      have hdiv_eq : s_a ^ j * (C_vol / (s_a ^ 2) ^ j) = C_vol * (1 / s_a) ^ j := by
        have h1 : (s_a ^ 2) ^ j = s_a ^ j * s_a ^ j := by
          rw [← pow_mul, show 2 * j = j + j by omega, pow_add]
        rw [h1, one_div_pow]; field_simp [(pow_pos hsa_pos j).ne']
      calc M (j + 1) ^ pr * (C_vol / (s_a ^ 2) ^ j)
          ≤ (2 * C_M) ^ pr * ((j : ℝ) + 2) ^ pr * (C_vol / (s_a ^ 2) ^ j) :=
            mul_le_mul_of_nonneg_right hpow_le (by positivity)
        _ ≤ (2 * C_M) ^ pr * ((a / (Real.log a / (2 * pr)) ^ pr) * s_a ^ j) *
              (C_vol / (s_a ^ 2) ^ j) := by
            gcongr
        _ = (2 * C_M) ^ pr * (a / (Real.log a / (2 * pr)) ^ pr) *
              (s_a ^ j * (C_vol / (s_a ^ 2) ^ j)) := by ring
        _ = (2 * C_M) ^ pr * (a / (Real.log a / (2 * pr)) ^ pr) * C_vol *
              (1 / s_a) ^ j := by rw [hdiv_eq]; ring
    calc ∑ j ∈ Finset.range K, M (j + 1) ^ pr * (C_vol / (s_a ^ 2) ^ j)
        ≤ ∑ j ∈ Finset.range K,
            (2 * C_M) ^ pr * (a / (Real.log a / (2 * pr)) ^ pr) * C_vol * (1 / s_a) ^ j :=
          Finset.sum_le_sum hterm
      _ = (2 * C_M) ^ pr * (a / (Real.log a / (2 * pr)) ^ pr) * C_vol *
            ∑ j ∈ Finset.range K, (1 / s_a) ^ j := by rw [← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (geom_sum_le_inv_sub (by positivity) ((div_lt_one hsa_pos).mpr hsa_gt1) K)
          (by have := Real.log_pos ha_gt1; positivity)
  · simp only [hn2, ite_false]
    refine add_le_add h0_term ?_
    have hterm : ∀ j ∈ Finset.range K,
        M (j + 1) ^ pr * (C_vol / (s_a ^ n) ^ j) ≤ (2 * C_M * ρ) ^ pr * C_vol * β ^ j := by
      intro j hj
      have hjK : j + 1 ≤ K := Finset.mem_range.mp hj
      have hMj := hMk_bd (j + 1) hjK
      simp only [hn2, ite_false] at hMj
      have hMj' : M (j + 1) ≤ (2 * C_M * ρ) * ρ ^ j := by
        rw [pow_succ'] at hMj; linarith
      have hpow_le : M (j + 1) ^ pr ≤ (2 * C_M * ρ) ^ pr * (ρ ^ j) ^ pr := by
        rw [← Real.mul_rpow (by positivity) (pow_nonneg (by linarith) j)]
        exact Real.rpow_le_rpow (hM_nn (j + 1)) hMj' hpr_pos.le
      have hratio : (ρ ^ j) ^ pr / (s_a ^ n) ^ j = β ^ j := by
        have hsub_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub hn
        have h1 : (ρ ^ j) ^ pr = s_a ^ ((j : ℝ) * (pr * ((n : ℝ) - 2))) := by
          rw [show ρ = s_a ^ (n - 2) from rfl, ← pow_mul, ← Real.rpow_natCast s_a,
            ← Real.rpow_mul hsa_pos.le]
          congr 1; push_cast; rw [hsub_cast]; ring
        have h2 : (s_a ^ n) ^ j = s_a ^ ((j : ℝ) * (n : ℝ)) := by
          rw [← pow_mul, ← Real.rpow_natCast s_a]; congr 1; push_cast; ring
        rw [h1, h2, ← Real.rpow_sub hsa_pos, ← Real.rpow_natCast β,
          show β = s_a ^ (pr * ((n : ℝ) - 2) - (n : ℝ)) from rfl, ← Real.rpow_mul hsa_pos.le]
        congr 1; ring
      calc M (j + 1) ^ pr * (C_vol / (s_a ^ n) ^ j)
          ≤ (2 * C_M * ρ) ^ pr * (ρ ^ j) ^ pr * (C_vol / (s_a ^ n) ^ j) :=
            mul_le_mul_of_nonneg_right hpow_le (by positivity)
        _ = (2 * C_M * ρ) ^ pr * C_vol * ((ρ ^ j) ^ pr / (s_a ^ n) ^ j) := by ring
        _ = (2 * C_M * ρ) ^ pr * C_vol * β ^ j := by rw [hratio]
    calc ∑ j ∈ Finset.range K, M (j + 1) ^ pr * (C_vol / (s_a ^ n) ^ j)
        ≤ ∑ j ∈ Finset.range K, (2 * C_M * ρ) ^ pr * C_vol * β ^ j := Finset.sum_le_sum hterm
      _ = (2 * C_M * ρ) ^ pr * C_vol * ∑ j ∈ Finset.range K, β ^ j := by rw [← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (geom_sum_le_inv_sub hβ_pos.le hβ_lt1 K)
          (mul_nonneg (Real.rpow_nonneg (by positivity) _) hCvol_pos.le)

private lemma green_outer_integral_le {n : ℕ}
    {D_t SK : Set (EuclideanSpace ℝ (Fin n))} (hDo : IsOpen D_t) (hDb : Bornology.IsBounded D_t)
    (hSKo : IsOpen SK) {G f : EuclideanSpace ℝ (Fin n) → ℝ} {q : ℝ≥0∞} {pr C_outer M_f : ℝ}
    (hq_ne0 : q ≠ 0) (hq_top : q ≠ ⊤) (hpq_conj : Real.HolderConjugate pr q.toReal)
    (hCouter_pos : 0 < C_outer)
    (hG_cont : ContinuousOn G (closure D_t)) (hG_nn : ∀ x ∈ D_t, 0 ≤ G x)
    (hf_cont : ContinuousOn f D_t) (hf_bd : ∀ x ∈ D_t, |f x| ≤ M_f)
    (hGf_int : IntegrableOn (fun x ↦ G x * |f x|) D_t volume)
    (houter_lp : ∫⁻ x in D_t \ SK, ENNReal.ofReal (G x) ^ pr ≤ ENNReal.ofReal C_outer) :
    ∫ x in D_t \ SK, G x * |f x| ≤
      C_outer ^ (1 / pr) * (eLpNorm f q (volume.restrict D_t)).toReal := by
  set qr := q.toReal
  have hpr_pos : 0 < pr := hpq_conj.pos
  have hqr_pos : 0 < qr := hpq_conj.symm.pos
  set C_q := C_outer ^ (1 / pr)
  have hCq_pos : 0 < C_q := Real.rpow_pos_of_pos hCouter_pos _
  have hAm : MeasurableSet (D_t \ SK) := hDo.measurableSet.diff hSKo.measurableSet
  have hG_aem : AEMeasurable (fun x ↦ ENNReal.ofReal (G x)) (volume.restrict (D_t \ SK)) :=
    ((hG_cont.mono (sdiff_subset.trans subset_closure)).aestronglyMeasurable hAm
      |>.aemeasurable).ennreal_ofReal
  have hf_aem : AEMeasurable (fun x ↦ ENNReal.ofReal |f x|) (volume.restrict (D_t \ SK)) :=
    ((hf_cont.mono sdiff_subset).abs.aestronglyMeasurable hAm |>.aemeasurable).ennreal_ofReal
  have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (D_t \ SK)) hpq_conj
    hG_aem hf_aem
  have heq_prod : ∫⁻ x in D_t \ SK, ENNReal.ofReal (G x * |f x|) =
      ∫⁻ x in D_t \ SK,
        ((fun y ↦ ENNReal.ofReal (G y)) * (fun y ↦ ENNReal.ofReal |f y|)) x :=
    setLIntegral_congr_fun hAm fun x hx ↦ ENNReal.ofReal_mul (hG_nn x hx.1)
  have hf_aem_D : AEStronglyMeasurable f (volume.restrict D_t) :=
    hf_cont.aestronglyMeasurable hDo.measurableSet
  have hf_lq_le : (∫⁻ x in D_t \ SK, ENNReal.ofReal |f x| ^ qr) ^ (1 / qr) ≤
      eLpNorm f q (volume.restrict D_t) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_top hf_aem_D]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    calc ∫⁻ x in D_t \ SK, ENNReal.ofReal |f x| ^ qr
        = ∫⁻ x in D_t \ SK, ‖f x‖ₑ ^ qr :=
          setLIntegral_congr_fun hAm fun x _ ↦ by rw [Real.eNorm_eq_ofReal_abs]
      _ ≤ ∫⁻ x in D_t, ‖f x‖ₑ ^ qr := lintegral_mono_set sdiff_subset
  have hf_eLp_ne : eLpNorm f q (volume.restrict D_t) ≠ ⊤ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_top hf_aem_D]
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
    have hbd : ∫⁻ x in D_t, ‖f x‖ₑ ^ qr ≤ ENNReal.ofReal (M_f ^ qr) * volume D_t := by
      calc ∫⁻ x in D_t, ‖f x‖ₑ ^ qr
          ≤ ∫⁻ _ in D_t, ENNReal.ofReal (M_f ^ qr) := by
            refine setLIntegral_mono' hDo.measurableSet fun x hx ↦ ?_
            rw [Real.eNorm_eq_ofReal_abs,
              ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hqr_pos.le]
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (hf_bd x hx)
              hqr_pos.le)
        _ = ENNReal.ofReal (M_f ^ qr) * volume D_t := setLIntegral_const _ _
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDb.measure_lt_top.ne) hbd
  have hchain : ∫⁻ x in D_t \ SK, ENNReal.ofReal (G x * |f x|) ≤
      ENNReal.ofReal C_q * eLpNorm f q (volume.restrict D_t) := by
    calc ∫⁻ x in D_t \ SK, ENNReal.ofReal (G x * |f x|)
        = ∫⁻ x in D_t \ SK,
            ((fun y ↦ ENNReal.ofReal (G y)) * (fun y ↦ ENNReal.ofReal |f y|)) x := heq_prod
      _ ≤ (∫⁻ x in D_t \ SK, ENNReal.ofReal (G x) ^ pr) ^ (1 / pr) *
            (∫⁻ x in D_t \ SK, ENNReal.ofReal |f x| ^ qr) ^ (1 / qr) := hhol
      _ ≤ (ENNReal.ofReal C_outer) ^ (1 / pr) * eLpNorm f q (volume.restrict D_t) :=
          mul_le_mul' (ENNReal.rpow_le_rpow houter_lp (by positivity)) hf_lq_le
      _ = ENNReal.ofReal C_q * eLpNorm f q (volume.restrict D_t) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hCouter_pos.le (by positivity)]
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf_eLp_ne) hchain
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCq_pos.le] at htoReal
  have hint_eq : ∫ x in D_t \ SK, G x * |f x| =
      (∫⁻ x in D_t \ SK, ENNReal.ofReal (G x * |f x|)).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_forall_mem hAm fun x hx ↦ mul_nonneg (hG_nn x hx.1) (abs_nonneg _))
      (hGf_int.mono_set sdiff_subset).aestronglyMeasurable
  linarith

private lemma green_dyadic_step {n : ℕ} (hn : 2 ≤ n)
    {lam Lam s t h₀ θ_s r₂' : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hts : t < s)
    (hh₀_pos : 0 < h₀) (hθs_gt1 : 1 < θ_s) (hr₂'_pos : 0 < r₂')
    {S : Set (EuclideanSpace ℝ (Fin n))} (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    (hSc : Convex ℝ S)
    {u G ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cd2 : ContDiffOn ℝ 2 u S) (hu_conv : ConvexOn ℝ S u)
    (hdet : ∀ x ∈ S, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam)
    (hnorm : ∀ {y : EuclideanSpace ℝ (Fin n)} {h : ℝ}, y ∈ S → 0 < h →
      closure (TauCeti.convexSection S u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h) ⊆ S →
      ∃ A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
        A.toLinearMap.det = 1 ∧
        mongeAmpereSectionMap y h A ⁻¹'
          TauCeti.convexSection S u y (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u y)) h ⊆
          ball (0 : EuclideanSpace ℝ (Fin n)) r₂')
    (hbuf : ∀ {x : EuclideanSpace ℝ (Fin n)}, x ∈ S → u x ≤ s →
      ∀ {ℓ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ}, (∀ w ∈ S, u x + ℓ (w - x) ≤ u w) →
        closure (TauCeti.convexSection S u x ℓ h₀) ⊆ S)
    (heng : ∀ {x y z₀ : EuclideanSpace ℝ (Fin n)}, x ∈ S → u x ≤ s → y ∈ S → u y ≤ s →
      z₀ ∈ S → u z₀ ≤ s →
      ∀ {ℓx ℓy ℓz : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ},
        (∀ w ∈ S, u x + ℓx (w - x) ≤ u w) →
        (∀ w ∈ S, u y + ℓy (w - y) ≤ u w) →
        (∀ w ∈ S, u z₀ + ℓz (w - z₀) ≤ u w) →
        (u x - u y - ℓy (x - y) ≤ θ_s * (u y - u x - ℓx (y - x))) ∧
        (u z₀ - u x - ℓx (z₀ - x) ≤
          θ_s * max (u y - u x - ℓx (y - x)) (u y - u z₀ - ℓz (y - z₀))))
    {D_t : Set (EuclideanSpace ℝ (Fin n))} (hDt_def : D_t = {x ∈ S | u x < t})
    (hDo : IsOpen D_t) (hDb : Bornology.IsBounded D_t) (hDcl : closure D_t ⊆ S)
    (hDcl_le_s : ∀ z ∈ closure D_t, u z ≤ s)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ D_t)
    (hG_cont : ContinuousOn G (closure D_t)) (hG_cd : ContDiffOn ℝ 2 G D_t)
    (hG_fr : ∀ x ∈ frontier D_t, G x = 0)
    (hG_pde : ∀ x ∈ D_t, linearizedMongeAmpereDriftOp u 0 G x = -ψ x)
    {N : ℕ}
    (hψ_sub_SN1 : tsupport ψ ⊆ TauCeti.convexSection S u x₀
      (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)) (h₀ / (2 * θ_s) ^ (N + 1)))
    {M : ℕ → ℝ}
    (hM_pos_imp : ∀ k, 0 < M k →
      (closure D_t \ TauCeti.convexSection S u x₀
        (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)) (h₀ / (2 * θ_s) ^ k)).Nonempty ∧
      M k = sSup (G '' (closure D_t \ TauCeti.convexSection S u x₀
        (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)) (h₀ / (2 * θ_s) ^ k))))
    (hM_le : ∀ k, ∀ z ∈ closure D_t \ TauCeti.convexSection S u x₀
      (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)) (h₀ / (2 * θ_s) ^ k), G z ≤ M k)
    (hM_nn : ∀ k, 0 ≤ M k) (hM_mono : ∀ {k₁ k₂}, k₁ ≤ k₂ → M k₁ ≤ M k₂)
    (hcore_int : ∀ k, ∫ x in TauCeti.convexSection S u x₀
        (innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)) (h₀ / (2 * θ_s) ^ k) ∩ D_t,
      max (G x - M k) 0 ≤ (h₀ / (2 * θ_s) ^ k) / ((n : ℝ) * lam))
    (hD_int : ∫ x in D_t, max (G x - 0) 0 ≤ 1 / ((n : ℝ) * lam))
    {k : ℕ} (hkN : k < N) :
    let a : ℝ := 2 * θ_s
    let s_a : ℝ := Real.sqrt a
    let η₀ : ℝ := 1 / (2 * θ_s)
    let δ : ℝ := 1 / (6 * s_a ^ n)
    let r : ℝ := (2 * δ) / (1 - 2 * δ)
    let ρ : ℝ := s_a ^ (n - 2)
    let volB : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    let C_abp : ℝ := (2 * r₂') ^ n * Lam / volB
    let C_I : ℝ := max (1 / h₀) a / ((n : ℝ) * lam * (Real.sqrt η₀) ^ n)
    let C_I' : ℝ := C_I / (Real.sqrt h₀) ^ (n - 2)
    let B₀ : ℝ := ((C_abp / δ ^ n) * C_I') / (1 - 2 * δ)
    M k - (if k = 0 then 0 else M (k - 1)) ≤ r * (M (k + 1) - M k) + B₀ * ρ ^ k := by
  classical
  intro a s_a η₀ δ r ρ volB C_abp C_I C_I' B₀
  have _ := hSb
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hLam : 0 < Lam := hlam.trans_le hlamLam
  have ha_gt2 : 2 < a := by simp only [a]; linarith only [hθs_gt1]
  have ha_gt1 : 1 < a := by linarith only [ha_gt2]
  have ha_pos : 0 < a := by linarith only [ha_gt1]
  have hsa_gt1 : 1 < s_a := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt (by norm_num) ha_gt1
  have hsa_pos : 0 < s_a := by linarith only [hsa_gt1]
  have hsa_sq : s_a ^ 2 = a := Real.sq_sqrt ha_pos.le
  have hη₀_pos : 0 < η₀ := by positivity
  have hη₀_lt1 : η₀ < 1 := by rw [div_lt_one (by linarith only [hθs_gt1])]; linarith only [hθs_gt1]
  have hδ_pos : 0 < δ := by positivity
  have hsa_n_ge1 : 1 ≤ s_a ^ n := one_le_pow₀ hsa_gt1.le
  have hδ_le : δ ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hsa_n_ge1]
  have h1m2δ_pos : 0 < 1 - 2 * δ := by linarith only [hδ_le]
  have hr_pos : 0 < r := div_pos (by positivity) h1m2δ_pos
  have hρ_ge1 : 1 ≤ ρ := one_le_pow₀ hsa_gt1.le
  have hvolB_pos : 0 < volB :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hB₀_pos : 0 < B₀ := by
    have hCI_pos : 0 < C_I := div_pos (lt_of_lt_of_le ha_pos (le_max_right _ _)) (by positivity)
    have hCI'_pos : 0 < C_I' := by positivity
    positivity
  set C_step : ℝ := (C_abp / δ ^ n) * C_I'
  let ℓ₀ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ := innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)
  let hseq : ℕ → ℝ := fun j ↦ h₀ / a ^ j
  have hhseq_pos : ∀ j, 0 < hseq j := fun j ↦ div_pos hh₀_pos (pow_pos ha_pos j)
  have hhseq_le_h0 : ∀ j, hseq j ≤ h₀ := fun j ↦ div_le_self hh₀_pos.le (one_le_pow₀ ha_gt1.le)
  have hsqrt_hseq : ∀ j, Real.sqrt (hseq j) = Real.sqrt h₀ / s_a ^ j := fun j ↦ by
    simp only [hseq]; rw [Real.sqrt_div hh₀_pos.le]; congr 1
    rw [← hsa_sq, ← pow_mul, mul_comm 2 j, pow_mul, Real.sqrt_sq (pow_nonneg hsa_pos.le j)]
  let Sseq : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun j ↦
    TauCeti.convexSection S u x₀ ℓ₀ (hseq j)
  have hSseq_open : ∀ j, IsOpen (Sseq j) := fun j ↦
    TauCeti.isOpen_convexSection hSo hu_cd2.continuousOn ℓ₀.continuous_of_finiteDimensional
  have hSseq_mono : ∀ {k₁ k₂}, k₁ ≤ k₂ → Sseq k₂ ⊆ Sseq k₁ := fun {k₁ k₂} hle x hx ↦ by
    have hh_le : hseq k₂ ≤ hseq k₁ :=
      div_le_div_of_nonneg_left hh₀_pos.le (pow_pos ha_pos k₁) (pow_le_pow_right₀ ha_gt1.le hle)
    rw [TauCeti.mem_convexSection_iff] at hx ⊢
    exact ⟨hx.1, lt_of_lt_of_le hx.2 (by linarith only [hh_le])⟩
  have hx₀' : x₀ ∈ S ∧ u x₀ < t := by rw [hDt_def] at hx₀; exact hx₀
  have hx₀_S : x₀ ∈ S := hx₀'.1
  have hSseq0_eq : Sseq 0 = TauCeti.convexSection S u x₀ ℓ₀ h₀ := by
    simp only [Sseq, hseq, pow_zero, div_one]
  have hSseq_cl : ∀ j, closure (Sseq j) ⊆ S := fun j ↦ by
    refine (closure_mono (hSseq_mono (Nat.zero_le j))).trans ?_
    rw [hSseq0_eq]
    exact hbuf hx₀_S (hx₀'.2.le.trans hts.le) fun w hw ↦ by
      dsimp only [ℓ₀]; rw [innerₗ_apply_apply]
      exact supporting_gradient_le hSo hu_cd2 hu_conv hx₀_S w hw
  set M_lo : ℝ := if k = 0 then 0 else M (k - 1)
  have hMlo_nn : 0 ≤ M_lo := by
    simp only [M_lo]; split_ifs <;> [exact le_refl 0; exact hM_nn (k - 1)]
  have hMlo_le : M_lo ≤ M k := by
    simp only [M_lo]; split_ifs <;> [exact hM_nn k; exact hM_mono (Nat.sub_le k 1)]
  have hMk_le_next : M k ≤ M (k + 1) := hM_mono (Nat.le_succ k)
  by_cases hMk0 : M k = 0
  · have hlhs : M k - M_lo ≤ 0 := by linarith only [hMk0, hMlo_nn]
    have hrhs : 0 ≤ r * (M (k + 1) - M k) + B₀ * ρ ^ k :=
      add_nonneg (mul_nonneg hr_pos.le (sub_nonneg.mpr hMk_le_next))
        (mul_nonneg hB₀_pos.le (pow_nonneg (by linarith only [hρ_ge1]) k))
    linarith only [hlhs, hrhs]
  have hMk_pos : 0 < M k := lt_of_le_of_ne (hM_nn k) (Ne.symm hMk0)
  have hG_harm_out : ∀ x ∈ D_t \ closure (Sseq k), linearizedMongeAmpereDriftOp u 0 G x = 0 := by
    intro x hx
    rw [hG_pde x hx.1]
    have hx_not : x ∉ tsupport ψ := fun ht ↦
      hx.2 (subset_closure (hSseq_mono (by omega : k ≤ N + 1) (hψ_sub_SN1 ht)))
    rw [image_eq_zero_of_notMem_tsupport hx_not, neg_zero]
  obtain ⟨hne_out_k, hMk_val⟩ := hM_pos_imp k hMk_pos
  obtain ⟨y, ⟨hy_fr, hy_D⟩, hGy_eq⟩ :=
    green_max_attained_on_frontier hn1 hSo hDo hDb hDcl (hSseq_open k) hu_cd2 hu_conv
      (fun x hx ↦ lt_of_lt_of_le hlam (hdet x hx).1) hG_cont hG_cd hG_fr hG_harm_out (M k)
      hMk_pos hne_out_k hMk_val
  have hy_eq_h :=
    ((closure_and_frontier_convexSection hSo hSc hu_cd2 hu_conv hx₀_S (hhseq_pos k)
      (hSseq_cl k)).2 y).mp hy_fr
  have hy_D' : y ∈ S ∧ u y < t := by rw [hDt_def] at hy_D; exact hy_D
  have hyS : y ∈ S := hy_D'.1
  set r_h : ℝ := η₀ * hseq k
  have hrh_pos : 0 < r_h := mul_pos hη₀_pos (hhseq_pos k)
  have hrh_le_h0 : r_h ≤ h₀ :=
    (mul_le_of_le_one_left (hhseq_pos k).le hη₀_lt1.le).trans (hhseq_le_h0 k)
  set Sec_y := TauCeti.convexSection S u y (innerₗ _ (∇ u y)) r_h
  have hSecy_cl : closure Sec_y ⊆ S := by
    refine (closure_mono fun w hw ↦ ?_).trans
      (hbuf hyS (hy_D'.2.le.trans hts.le) fun w hw ↦ by
        rw [innerₗ_apply_apply]; exact supporting_gradient_le hSo hu_cd2 hu_conv hyS w hw)
    rw [TauCeti.mem_convexSection_iff] at hw ⊢
    exact ⟨hw.1, lt_of_lt_of_le hw.2 (by linarith only [hrh_le_h0])⟩
  obtain ⟨A, hdetA, hSecy_ball⟩ := hnorm hyS hrh_pos hSecy_cl
  have hSecy_cl_iff :=
    (closure_and_frontier_convexSection hSo hSc hu_cd2 hu_conv hyS hrh_pos hSecy_cl).1
  have hlow : ∀ w ∈ closure (Sec_y ∩ D_t), w ∈ closure D_t \ Sseq (k + 1) := fun w hw ↦ by
    have hw_clD : w ∈ closure D_t := closure_mono inter_subset_right hw
    have hw_clSy : w ∈ closure Sec_y := closure_mono inter_subset_left hw
    have hwS : w ∈ S := hDcl hw_clD
    have hdw_le : u w - u y - ⟪∇ u y, w - y⟫_ℝ ≤ r_h := (hSecy_cl_iff w).mp hw_clSy |>.2
    have hsup_x₀ : ∀ z ∈ S, u x₀ + innerₗ _ (∇ u x₀) (z - x₀) ≤ u z := fun z hz ↦ by
      rw [innerₗ_apply_apply]; exact supporting_gradient_le hSo hu_cd2 hu_conv hx₀_S z hz
    have hsup_y : ∀ z ∈ S, u y + innerₗ _ (∇ u y) (z - y) ≤ u z := fun z hz ↦ by
      rw [innerₗ_apply_apply]; exact supporting_gradient_le hSo hu_cd2 hu_conv hyS z hz
    have hsup_w : ∀ z ∈ S, u w + innerₗ _ (∇ u w) (z - w) ≤ u z := fun z hz ↦ by
      rw [innerₗ_apply_apply]; exact supporting_gradient_le hSo hu_cd2 hu_conv hwS z hz
    have htri := (heng hx₀_S (hx₀'.2.le.trans hts.le) hwS (hDcl_le_s w hw_clD)
      hyS (hy_D'.2.le.trans hts.le) hsup_x₀ hsup_w hsup_y).2
    simp only [innerₗ_apply_apply] at htri
    rw [hy_eq_h.2] at htri
    have hnot_rh : ¬ hseq k ≤ θ_s * (u w - u y - ⟪∇ u y, w - y⟫_ℝ) := by
      have h1 : θ_s * (u w - u y - ⟪∇ u y, w - y⟫_ℝ) ≤ θ_s * r_h :=
        mul_le_mul_of_nonneg_left hdw_le (by linarith only [hθs_gt1])
      have h2 : θ_s * r_h = hseq k / 2 := by
        simp only [r_h, η₀]; field_simp [(show (0 : ℝ) < θ_s by linarith only [hθs_gt1]).ne']
      linarith only [h1, h2, hhseq_pos k]
    have hge_hk : hseq k ≤ θ_s * (u w - u x₀ - ⟪∇ u x₀, w - x₀⟫_ℝ) := by
      have htri' : hseq k ≤ max (θ_s * (u w - u x₀ - ⟪∇ u x₀, w - x₀⟫_ℝ))
          (θ_s * (u w - u y - ⟪∇ u y, w - y⟫_ℝ)) := by
        rw [← mul_max_of_nonneg _ _ (show 0 ≤ θ_s by linarith only [hθs_gt1])]; exact htri
      rcases le_max_iff.mp htri' with h1 | h2
      · exact h1
      · exact absurd h2 hnot_rh
    have hgt_next : hseq (k + 1) < u w - u x₀ - ⟪∇ u x₀, w - x₀⟫_ℝ := by
      have heq : hseq (k + 1) = hseq k / (2 * θ_s) := by
        simp only [hseq, a, pow_succ]; ring
      rw [heq]
      have hdiv : hseq k / θ_s ≤ u w - u x₀ - ⟪∇ u x₀, w - x₀⟫_ℝ :=
        (div_le_iff₀' (show 0 < θ_s by linarith only [hθs_gt1])).mpr hge_hk
      have hhalf : hseq k / (2 * θ_s) < hseq k / θ_s := by
        rw [div_lt_div_iff₀ (by positivity) (by linarith only [hθs_gt1])]
        nlinarith only [hhseq_pos k, hθs_gt1]
      linarith only [hdiv, hhalf]
    refine ⟨hw_clD, fun hmem ↦ ?_⟩
    have hlt := (TauCeti.mem_convexSection_iff.mp hmem).2
    simp only [ℓ₀, innerₗ_apply_apply] at hlt
    linarith only [hgt_next, hlt]
  have hG_harm_loc : ∀ w ∈ Sec_y ∩ D_t, linearizedMongeAmpereDriftOp u 0 G w = 0 := fun w hw ↦ by
    rw [hG_pde w hw.2]
    have hw_not : w ∉ tsupport ψ := fun ht ↦
      (hlow w (subset_closure hw)).2 (hSseq_mono (by omega : k + 1 ≤ N + 1) (hψ_sub_SN1 ht))
    rw [image_eq_zero_of_notMem_tsupport hw_not, neg_zero]
  have hG_hi_loc : ∀ w ∈ closure (Sec_y ∩ D_t), G w ≤ M (k + 1) := fun w hw ↦
    hM_le (k + 1) w (hlow w hw)
  set I_k : ℝ := if k = 0 then 1 / ((n : ℝ) * lam) else a * hseq k / ((n : ℝ) * lam)
  have hIk_pos : 0 ≤ I_k := by simp only [I_k]; split_ifs <;> positivity
  have hG_int_loc : ∫ w in Sec_y ∩ D_t, max (G w - M_lo) 0 ≤ I_k := by
    have hint_D : IntegrableOn (fun w ↦ max (G w - M_lo) 0) D_t volume :=
      (((hG_cont.sub continuousOn_const).sup continuousOn_const).integrableOn_compact
        hDb.isCompact_closure).mono_set subset_closure
    by_cases hk0 : k = 0
    · subst hk0
      simp only [M_lo, I_k, ite_true]
      exact (setIntegral_mono_set hint_D (ae_of_all _ fun _ ↦ le_max_right _ _)
        (Eventually.of_forall inter_subset_right)).trans hD_int
    · simp only [M_lo, I_k, hk0, ite_false]
      have hsub_prev : Sec_y ∩ D_t ⊆ Sseq (k - 1) ∩ D_t := fun w ⟨hwSy, hwD⟩ ↦ by
        refine ⟨?_, hwD⟩
        have hwD' : w ∈ S ∧ u w < t := by rw [hDt_def] at hwD; exact hwD
        have hwS : w ∈ S := hwD'.1
        have hdw_lt : u w - u y - ⟪∇ u y, w - y⟫_ℝ < r_h := by
          have := (TauCeti.mem_convexSection_iff.mp hwSy).2
          simp only [innerₗ_apply_apply] at this; linarith only [this]
        have hsup_x₀ : ∀ z ∈ S, u x₀ + innerₗ _ (∇ u x₀) (z - x₀) ≤ u z := fun z hz ↦ by
          rw [innerₗ_apply_apply]; exact supporting_gradient_le hSo hu_cd2 hu_conv hx₀_S z hz
        have hsup_y : ∀ z ∈ S, u y + innerₗ _ (∇ u y) (z - y) ≤ u z := fun z hz ↦ by
          rw [innerₗ_apply_apply]; exact supporting_gradient_le hSo hu_cd2 hu_conv hyS z hz
        have hsup_w : ∀ z ∈ S, u w + innerₗ _ (∇ u w) (z - w) ≤ u z := fun z hz ↦ by
          rw [innerₗ_apply_apply]; exact supporting_gradient_le hSo hu_cd2 hu_conv hwS z hz
        have hsym := (heng hyS (hy_D'.2.le.trans hts.le) hwS (hwD'.2.le.trans hts.le)
          hyS (hy_D'.2.le.trans hts.le) hsup_y hsup_w hsup_y).1
        simp only [innerₗ_apply_apply] at hsym
        have hdwy : u y - u w - ⟪∇ u w, y - w⟫_ℝ ≤ hseq k / 2 := by
          have h1 : θ_s * r_h = hseq k / 2 := by
            simp only [r_h, η₀]
            field_simp [(show (0 : ℝ) < θ_s by linarith only [hθs_gt1]).ne']
          nlinarith only [hsym, hdw_lt, h1, hθs_gt1]
        have htri := (heng hx₀_S (hx₀'.2.le.trans hts.le) hyS (hy_D'.2.le.trans hts.le)
          hwS (hwD'.2.le.trans hts.le) hsup_x₀ hsup_y hsup_w).2
        simp only [innerₗ_apply_apply] at htri
        rw [hy_eq_h.2] at htri
        have hmax_le : max (hseq k) (u y - u w - ⟪∇ u w, y - w⟫_ℝ) ≤ hseq k :=
          max_le le_rfl (by linarith only [hdwy, hhseq_pos k])
        have hprev_eq : hseq (k - 1) = 2 * θ_s * hseq k := by
          have hkp : k = (k - 1) + 1 := by omega
          conv_rhs => rw [hkp]
          simp only [hseq, a, pow_succ]
          field_simp [ha_pos.ne', (pow_pos ha_pos (k - 1)).ne']
        have hdw_prev : u w - u x₀ - ⟪∇ u x₀, w - x₀⟫_ℝ < hseq (k - 1) := by
          have h1 : u w - u x₀ - ⟪∇ u x₀, w - x₀⟫_ℝ ≤ θ_s * hseq k :=
            htri.trans (mul_le_mul_of_nonneg_left hmax_le (by linarith only [hθs_gt1]))
          rw [hprev_eq]; nlinarith only [h1, hhseq_pos k, hθs_gt1]
        rw [TauCeti.mem_convexSection_iff]
        refine ⟨hwS, ?_⟩
        simp only [ℓ₀, innerₗ_apply_apply]; linarith only [hdw_prev]
      have hprev_eq : hseq (k - 1) = a * hseq k := by
        have hkp : k = (k - 1) + 1 := by omega
        conv_rhs => rw [hkp]
        simp only [hseq, pow_succ]
        field_simp [ha_pos.ne', (pow_pos ha_pos (k - 1)).ne']
      have hint_prev : IntegrableOn (fun w ↦ max (G w - M (k - 1)) 0) (Sseq (k - 1) ∩ D_t)
          volume :=
        (((hG_cont.sub continuousOn_const).sup continuousOn_const).integrableOn_compact
          hDb.isCompact_closure).mono_set (inter_subset_right.trans subset_closure)
      exact (setIntegral_mono_set hint_prev (ae_of_all _ fun _ ↦ le_max_right _ _)
        (Eventually.of_forall hsub_prev)).trans (hprev_eq ▸ hcore_int (k - 1))
  have hstep_y := green_step_lemma hn1 hr₂'_pos hlam hlamLam hSo hSc hDo hDb hDcl hu_cd2 hu_conv
    hdet hG_cont hG_cd hG_fr hy_D hrh_pos hSecy_cl hdetA hSecy_ball hMlo_nn
    (hMlo_le.trans hMk_le_next) hIk_pos hδ_pos hG_harm_loc hG_hi_loc hG_int_loc
  rw [hGy_eq] at hstep_y
  have hIk_div : I_k / (Real.sqrt r_h) ^ n ≤ C_I' * ρ ^ k := by
    have hrh_sqrt : (Real.sqrt r_h) ^ n = (Real.sqrt η₀) ^ n * (Real.sqrt (hseq k)) ^ n := by
      rw [show r_h = η₀ * hseq k from rfl, Real.sqrt_mul hη₀_pos.le, mul_pow]
    have hsplit_hk : (Real.sqrt (hseq k)) ^ n = (Real.sqrt (hseq k)) ^ (n - 2) * hseq k := by
      calc (Real.sqrt (hseq k)) ^ n = (Real.sqrt (hseq k)) ^ ((n - 2) + 2) := by
            rw [Nat.sub_add_cancel hn]
        _ = (Real.sqrt (hseq k)) ^ (n - 2) * (Real.sqrt (hseq k)) ^ 2 := pow_add _ _ _
        _ = (Real.sqrt (hseq k)) ^ (n - 2) * hseq k := by rw [Real.sq_sqrt (hhseq_pos k).le]
    rw [hrh_sqrt, hsplit_hk]
    by_cases hk0 : k = 0
    · subst hk0
      have hh0_eq : hseq 0 = h₀ := by simp [hseq]
      simp only [I_k, ite_true, pow_zero, mul_one, hh0_eq]
      have h1 : (1 / ((n : ℝ) * lam)) / ((Real.sqrt η₀) ^ n * ((Real.sqrt h₀) ^ (n - 2) * h₀)) =
          (1 / h₀) / ((n : ℝ) * lam * (Real.sqrt η₀) ^ n) / (Real.sqrt h₀) ^ (n - 2) := by
        field_simp [hn_pos.ne', hlam.ne', hh₀_pos.ne',
          (pow_pos (Real.sqrt_pos.mpr hη₀_pos) n).ne',
          (pow_pos (Real.sqrt_pos.mpr hh₀_pos) (n - 2)).ne']
      rw [h1]
      have hle : (1 / h₀) ≤ max (1 / h₀) a := le_max_left _ _
      simp only [C_I', C_I]
      gcongr
    · simp only [I_k, hk0, ite_false]
      have h1 : (a * hseq k / ((n : ℝ) * lam)) /
            ((Real.sqrt η₀) ^ n * ((Real.sqrt (hseq k)) ^ (n - 2) * hseq k)) =
          (a / ((n : ℝ) * lam * (Real.sqrt η₀) ^ n)) / (Real.sqrt (hseq k)) ^ (n - 2) := by
        field_simp [hn_pos.ne', hlam.ne', (hhseq_pos k).ne',
          (pow_pos (Real.sqrt_pos.mpr hη₀_pos) n).ne',
          (pow_pos (Real.sqrt_pos.mpr (hhseq_pos k)) (n - 2)).ne']
      rw [h1, hsqrt_hseq k, div_pow]
      have h2 : (a / ((n : ℝ) * lam * (Real.sqrt η₀) ^ n)) /
            ((Real.sqrt h₀) ^ (n - 2) / (s_a ^ k) ^ (n - 2)) =
          (a / ((n : ℝ) * lam * (Real.sqrt η₀) ^ n) / (Real.sqrt h₀) ^ (n - 2)) * ρ ^ k := by
        simp only [ρ, ← pow_mul, mul_comm k (n - 2)]
        field_simp [(pow_pos (Real.sqrt_pos.mpr hh₀_pos) (n - 2)).ne']
      rw [h2]
      have hle : a ≤ max (1 / h₀) a := le_max_right _ _
      simp only [C_I', C_I]
      gcongr
  have hstep_alg : M k - M_lo ≤ 2 * δ * (M (k + 1) - M_lo) + C_step * ρ ^ k := by
    have h1 : (((2 * r₂') ^ n * Lam / volB) / δ ^ n) * (I_k / (Real.sqrt r_h) ^ n) ≤
        C_step * ρ ^ k := by
      have hm := mul_le_mul_of_nonneg_left hIk_div (by positivity : 0 ≤ (C_abp / δ ^ n))
      simpa only [C_step, C_abp, mul_assoc] using hm
    linarith only [hstep_y, h1]
  have hrearr : (1 - 2 * δ) * (M k - M_lo) ≤ 2 * δ * (M (k + 1) - M k) + C_step * ρ ^ k := by
    linarith only [hstep_alg]
  have hdiv := div_le_div_of_nonneg_right hrearr h1m2δ_pos.le
  rw [mul_div_cancel_left₀ _ h1m2δ_pos.ne', add_div] at hdiv
  refine hdiv.trans_eq ?_
  simp only [r, B₀, C_step]; ring

/-- **Fixed-sublevel upper bound**: for any fixed `t ∈ (0, s)`, any `x₀ ∈ D_t`, and any
`v ∈ C(closure D_t) ∩ C²(D_t)` with `v ≤ m` on `frontier D_t` and `L_{u, 0} v = f` bounded by
`M_f` on `D_t`, we have `v x₀ ≤ m + C_q * (eLpNorm f q (volume.restrict D_t)).toReal`, where
`C_q > 0` depends ONLY on `(n, r₁, r₂, lam, Lam, s, q)`. -/
private theorem linearizedMongeAmpere_sublevel_upper_bound {n : ℕ} (hn : 2 ≤ n)
    {r₁ r₂ lam Lam s : ℝ} (hr₁ : 0 < r₁) (hr₁r₂ : r₁ ≤ r₂) (hlam : 0 < lam)
    (hlamLam : lam ≤ Lam) (hs1 : s < 1)
    {q : ℝ≥0∞} (hq : ENNReal.ofReal ((n : ℝ) / 2) < q) (hq_top : q ≠ ⊤) :
    ∃ C_q : ℝ, 0 < C_q ∧
      ∀ {S : Set (EuclideanSpace ℝ (Fin n))}
        (_hSo : IsOpen S) (_hSc : Convex ℝ S)
        (_hball₁ : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S)
        (_hball₂ : S ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂)
        {u : EuclideanSpace ℝ (Fin n) → ℝ}
        (_hu_cont : ContinuousOn u (closure S)) (_hu_cd : ContDiffOn ℝ ∞ u S)
        (_hu_conv : ConvexOn ℝ S u)
        (_hu_nn : ∀ x ∈ S, 0 ≤ u x) (_hu_fr : ∀ z ∈ frontier S, u z = 1)
        (_hdet : ∀ x ∈ S, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam)
        {t : ℝ} (_ht0 : 0 < t) (_hts : t < s)
        {v f : EuclideanSpace ℝ (Fin n) → ℝ} {m M_f : ℝ} (_hMf : 0 ≤ M_f),
        let D_t := {x ∈ S | u x < t}
        ContinuousOn v (closure D_t) → ContDiffOn ℝ 2 v D_t →
        (∀ z ∈ frontier D_t, v z ≤ m) →
        (∀ x ∈ D_t, linearizedMongeAmpereDriftOp u 0 v x = f x) →
        (∀ x ∈ D_t, |f x| ≤ M_f) →
        ∀ x₀ ∈ D_t, v x₀ ≤ m + C_q * (eLpNorm f q (volume.restrict D_t)).toReal := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hLam : 0 < Lam := hlam.trans_le hlamLam
  have hr₂ : 0 < r₂ := hr₁.trans_le hr₁r₂
  -- Conjugate exponents `qr = q.toReal > n / 2 ≥ 1`, `pr = qr / (qr - 1) > 1`.
  set qr : ℝ := q.toReal
  have hqr_gt_half : (n : ℝ) / 2 < qr := by
    have hnn : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
    have h1 := ENNReal.toReal_strict_mono hq_top hq
    rwa [ENNReal.toReal_ofReal hnn] at h1
  have hqr_gt1 : 1 < qr := by
    have h2 : (1 : ℝ) ≤ (n : ℝ) / 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    linarith
  have hqr_pos : 0 < qr := by linarith
  have hq_ne0 : q ≠ 0 := by
    intro h0; subst h0; simp [qr] at hqr_pos
  set pr : ℝ := qr / (qr - 1)
  have hpr_pos : 0 < pr := div_pos hqr_pos (by linarith)
  have hpr_gt1 : 1 < pr := by
    rw [one_lt_div (by linarith : 0 < qr - 1)]; linarith
  have hpq_conj : Real.HolderConjugate pr qr :=
    ⟨by simp only [pr]; field_simp [hqr_pos.ne', (show qr - 1 ≠ 0 by linarith)]; ring,
      hpr_pos, hqr_pos⟩
  -- Universal geometric constants from `interior_section_uniform_engulfing` & normalization.
  obtain ⟨c_s, θ_s, hcs_pos, hθs_gt1, hengulf⟩ :=
    interior_section_uniform_engulfing hn1 hr₁ hr₁r₂ hlam hlamLam hs1
  obtain ⟨r₁', r₂', hr₁'_pos, hr₁'r₂', hnorm⟩ :=
    mongeAmpere_interior_section_normalize (by omega : 0 < n) hlam hlamLam
  have hr₂'_pos : 0 < r₂' := hr₁'_pos.trans_le hr₁'r₂'
  set volB : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hvolB_pos : 0 < volB :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  set a : ℝ := 2 * θ_s
  have ha_gt2 : 2 < a := by simp only [a]; linarith
  have ha_gt1 : 1 < a := by linarith
  have ha_pos : 0 < a := by linarith
  set s_a : ℝ := Real.sqrt a
  have hsa_gt1 : 1 < s_a := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt (by norm_num) ha_gt1
  have hsa_pos : 0 < s_a := by linarith
  have hsa_sq : s_a ^ 2 = a := Real.sq_sqrt ha_pos.le
  set h₀ : ℝ := c_s
  have hh₀_pos : 0 < h₀ := hcs_pos
  set η₀ : ℝ := 1 / (2 * θ_s)
  have hη₀_pos : 0 < η₀ := by positivity
  have hη₀_lt1 : η₀ < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  set δ : ℝ := 1 / (6 * s_a ^ n)
  have hδ_pos : 0 < δ := by positivity
  have hsa_n_ge1 : 1 ≤ s_a ^ n := one_le_pow₀ hsa_gt1.le
  have hδ_le : δ ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h1m2δ_pos : 0 < 1 - 2 * δ := by linarith
  have h1m2δ_ge : 2 / 3 ≤ 1 - 2 * δ := by linarith
  set r : ℝ := (2 * δ) / (1 - 2 * δ)
  have hr_pos : 0 < r := div_pos (by positivity) h1m2δ_pos
  have hr_le_inv : r ≤ 1 / (2 * s_a ^ n) := by
    have hnum : 2 * δ = 1 / (3 * s_a ^ n) := by simp only [δ]; field_simp; ring
    rw [show r = (2 * δ) / (1 - 2 * δ) from rfl,
      div_le_div_iff₀ h1m2δ_pos (by positivity), hnum]
    have hmul : 1 / (3 * s_a ^ n) * (2 * s_a ^ n) = 2 / 3 := by
      field_simp [(pow_pos hsa_pos n).ne']
    linarith
  have hr_half : r ≤ 1 / 2 := by
    have : 1 / (2 * s_a ^ n) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact hr_le_inv.trans this
  have hr_san : r * s_a ^ n ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_right hr_le_inv (pow_nonneg hsa_pos.le n)
    have heq : 1 / (2 * s_a ^ n) * s_a ^ n = 1 / 2 := by
      field_simp [(pow_pos hsa_pos n).ne']
    linarith
  set ρ : ℝ := s_a ^ (n - 2)
  have hρ_ge1 : 1 ≤ ρ := one_le_pow₀ hsa_gt1.le
  have hrρ : r * ρ ≤ 1 / 2 := by
    have hρ_le : ρ ≤ s_a ^ n := pow_le_pow_right₀ hsa_gt1.le (Nat.sub_le n 2)
    exact (mul_le_mul_of_nonneg_left hρ_le hr_pos.le).trans hr_san
  set C_abp : ℝ := (2 * r₂') ^ n * Lam / volB
  have hCabp_pos : 0 < C_abp := by positivity
  set C_I : ℝ := max (1 / h₀) a / ((n : ℝ) * lam * (Real.sqrt η₀) ^ n)
  have hCI_pos : 0 < C_I := div_pos (lt_of_lt_of_le ha_pos (le_max_right _ _)) (by positivity)
  set C_I' : ℝ := C_I / (Real.sqrt h₀) ^ (n - 2)
  have hCI'_pos : 0 < C_I' := by positivity
  set C_step : ℝ := (C_abp / δ ^ n) * C_I'
  have hCstep_pos : 0 < C_step := by positivity
  set B₀ : ℝ := C_step / (1 - 2 * δ)
  have hB₀_pos : 0 < B₀ := by positivity
  set C_M : ℝ := if n = 2 then 2 * B₀ else 2 * B₀ * (ρ / (ρ - 1))
  have hCM_pos : 0 < C_M := by
    by_cases hn2 : n = 2
    · simp only [C_M, hn2, ite_true]; positivity
    · have hρ_gt1 : 1 < ρ := one_lt_pow₀ hsa_gt1 (by omega : n - 2 ≠ 0)
      simp only [C_M, hn2, ite_false]
      have : 0 < ρ - 1 := sub_pos.mpr hρ_gt1
      positivity
  set V₀ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r₂)
  have hV₀_pos : 0 < V₀ :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 hr₂).ne' measure_ball_lt_top.ne
  set C_vol : ℝ := (Real.sqrt h₀) ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r₂')
  have hCvol_pos : 0 < C_vol := mul_pos (by positivity)
    (ENNReal.toReal_pos (measure_ball_pos volume 0 hr₂'_pos).ne' measure_ball_lt_top.ne)
  set exp_n : ℝ := pr * ((n : ℝ) - 2) - (n : ℝ)
  have hexp_neg : exp_n < 0 := by
    have hcalc : exp_n = ((n : ℝ) - 2 * qr) / (qr - 1) := by
      simp only [exp_n, pr]; field_simp [(show qr - 1 ≠ 0 by linarith)]; ring
    rw [hcalc]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  set β : ℝ := s_a ^ exp_n
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos hsa_pos _
  have hβ_lt1 : β < 1 := Real.rpow_lt_one_of_one_lt_of_neg hsa_gt1 hexp_neg
  set C_outer : ℝ :=
    (2 * C_M) ^ pr * V₀ +
      if n = 2 then
        (2 * C_M) ^ pr * (a / (Real.log a / (2 * pr)) ^ pr) * C_vol * (1 / (1 - 1 / s_a))
      else
        (2 * C_M * ρ) ^ pr * C_vol * (1 / (1 - β))
  have hCouter_pos : 0 < C_outer := by
    have h1 : 0 < (2 * C_M) ^ pr * V₀ := mul_pos (Real.rpow_pos_of_pos (by positivity) _) hV₀_pos
    have h2 : 0 ≤ if n = 2 then
        (2 * C_M) ^ pr * (a / (Real.log a / (2 * pr)) ^ pr) * C_vol * (1 / (1 - 1 / s_a))
      else
        (2 * C_M * ρ) ^ pr * C_vol * (1 / (1 - β)) := by
      split_ifs
      · have hlog : 0 < Real.log a := Real.log_pos ha_gt1
        have h1m : 0 < 1 - 1 / s_a := by
          have : 1 / s_a < 1 := (div_lt_one hsa_pos).mpr hsa_gt1
          linarith
        positivity
      · have h1m : 0 < 1 - β := sub_pos.mpr hβ_lt1
        have hρ_pos : 0 < ρ := by linarith
        positivity
    linarith
  set C_q : ℝ := C_outer ^ (1 / pr)
  have hCq_pos : 0 < C_q := Real.rpow_pos_of_pos hCouter_pos _
  refine ⟨C_q, hCq_pos, ?_⟩
  intro S hSo hSc hball₁ hball₂ u hu_cont hu_cd hu_conv hu_nn hu_fr hdet t ht0 hts v f m M_f hMf
    D_t hv_cont hv_cd hv_fr hf_eq hf_bd x₀ hx₀
  classical
  have hSb : Bornology.IsBounded S := isBounded_ball.subset hball₂
  have hu_cd3 : ContDiffOn ℝ 3 u S := hu_cd.of_le (by simp)
  have hu_cd2 : ContDiffOn ℝ 2 u S := hu_cd.of_le (by simp)
  have hMA := ln_maMeas_bds_of_det_bds hSo hu_cd2 hu_conv hlam.le hLam.le hdet
  have hMA_lo : ENNReal.ofReal lam • volume.restrict S ≤
      TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ S then (u x : EReal) else ⊤) :=
    hMA.1
  have hMA_hi : TauCeti.mongeAmpereMeasure volume (fun x ↦ if x ∈ S then (u x : EReal) else ⊤) ≤
      ENNReal.ofReal Lam • volume.restrict S :=
    hMA.2
  have ⟨hbuf, heng⟩ := hengulf hSo hSc hball₁ hball₂ hu_conv hu_cont hu_nn hu_fr hMA_lo hMA_hi
  obtain ⟨hDo, hDb, hDc, hDcl, hDcl_u, hDfr_u⟩ :=
    sublevel_props hSo hSc hSb hu_cont hu_conv hu_fr (hts.trans hs1)
  have hDt_sub_S : D_t ⊆ S := fun _ hx ↦ hx.1
  have hx₀_S : x₀ ∈ S := hx₀.1
  have hDcl_le_s : ∀ z ∈ closure D_t, u z ≤ s := fun z hz ↦ (hDcl_u z hz).trans hts.le
  -- Dyadic section sequence `Sseq k = S_u(x₀, h₀ / a^k)` centered at `x₀`.
  let hseq : ℕ → ℝ := fun k ↦ h₀ / a ^ k
  have hhseq_pos : ∀ k, 0 < hseq k := fun k ↦ div_pos hh₀_pos (pow_pos ha_pos k)
  have hhseq_le_cs : ∀ k, hseq k ≤ c_s := fun k ↦
    div_le_self hh₀_pos.le (one_le_pow₀ ha_gt1.le)
  have hsqrt_hseq : ∀ k, Real.sqrt (hseq k) = Real.sqrt h₀ / s_a ^ k := fun k ↦ by
    simp only [hseq]
    rw [Real.sqrt_div hh₀_pos.le]
    congr 1
    rw [← hsa_sq, ← pow_mul, mul_comm 2 k, pow_mul, Real.sqrt_sq (pow_nonneg hsa_pos.le k)]
  let ℓ₀ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ := innerₗ (EuclideanSpace ℝ (Fin n)) (∇ u x₀)
  let Sseq : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
    TauCeti.convexSection S u x₀ ℓ₀ (hseq k)
  have hSseq_open : ∀ k, IsOpen (Sseq k) := fun k ↦
    TauCeti.isOpen_convexSection hSo hu_cd2.continuousOn ℓ₀.continuous_of_finiteDimensional
  have hSseq_mono : ∀ {k₁ k₂}, k₁ ≤ k₂ → Sseq k₂ ⊆ Sseq k₁ := fun {k₁ k₂} hle x hx ↦ by
    have hh_le : hseq k₂ ≤ hseq k₁ := by
      simp only [hseq]
      exact div_le_div_of_nonneg_left hh₀_pos.le (pow_pos ha_pos k₁)
        (pow_le_pow_right₀ ha_gt1.le hle)
    rw [TauCeti.mem_convexSection_iff] at hx ⊢
    exact ⟨hx.1, lt_of_lt_of_le hx.2 (by linarith)⟩
  have hSseq0_eq : Sseq 0 = TauCeti.convexSection S u x₀ ℓ₀ h₀ := by
    simp only [Sseq, hseq, pow_zero, div_one]
  have hSseq_cl : ∀ k, closure (Sseq k) ⊆ S := fun k ↦ by
    refine (closure_mono (hSseq_mono (Nat.zero_le k))).trans ?_
    rw [hSseq0_eq]
    exact hbuf hx₀_S ((hx₀.2.le).trans hts.le) fun w hw ↦ by
      dsimp only [ℓ₀]; rw [innerₗ_apply_apply]
      exact supporting_gradient_le hSo hu_cd2 hu_conv hx₀_S w hw
  have hSseq_vol : ∀ k, volume.real (Sseq k) ≤ C_vol / (s_a ^ n) ^ k := fun k ↦ by
    obtain ⟨A, hdetA, -, hsub⟩ :=
      hnorm hSo hSb hSc hu_cd2 hu_conv hdet hx₀_S (hhseq_pos k) (hSseq_cl k)
    have hv := volume_real_convexSection_le hSo hu_cd2.continuousOn (hhseq_pos k) hdetA hsub
    calc volume.real (Sseq k)
        ≤ (Real.sqrt (hseq k)) ^ n *
            volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r₂') := hv
      _ = (Real.sqrt h₀ / s_a ^ k) ^ n *
            volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r₂') := by rw [hsqrt_hseq k]
      _ = C_vol / (s_a ^ n) ^ k := by
          rw [div_pow, ← pow_mul, mul_comm k n, pow_mul]; simp only [C_vol]; ring
  -- Local quadratic upper bound on `u` near `x₀` to guarantee `closedBall x₀ ε_N ⊆ D_t ∩ S_{N+1}`.
  have hDtS0_open : IsOpen (D_t ∩ Sseq 0) := hDo.inter (hSseq_open 0)
  have hx₀_DtS0 : x₀ ∈ D_t ∩ Sseq 0 :=
    ⟨hx₀, TauCeti.mem_convexSection_iff.mpr ⟨hx₀_S, by simp [hhseq_pos 0]⟩⟩
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.isOpen_iff.mp hDtS0_open x₀ hx₀_DtS0
  set ρ₀ : ℝ := ρ₁ / 2
  have hρ₀_pos : 0 < ρ₀ := half_pos hρ₁_pos
  have hρ₀_sub_Dt : closedBall x₀ ρ₀ ⊆ D_t := fun z hz ↦
    (hρ₁_sub (by
      rw [mem_ball]
      exact lt_of_le_of_lt (mem_closedBall.mp hz) (half_lt_self hρ₁_pos))).1
  have hρ₀_sub_S : closedBall x₀ ρ₀ ⊆ S := hρ₀_sub_Dt.trans hDt_sub_S
  obtain ⟨L₂, hL₂_nn, hquad⟩ := quadratic_upper_bound_on_ball hSo hu_cd2 hρ₀_pos hρ₀_sub_S
  set c₂ : ℝ := 2 * (L₂ + 1)
  have hc₂_pos : 0 < c₂ := by positivity
  set κ_u : ℝ := min (ρ₀ / 2) (Real.sqrt (h₀ / (a * c₂)))
  have hκu_pos : 0 < κ_u := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  set C_u : ℝ := (2 ^ n * t) / ((n : ℝ) * lam * volB * κ_u ^ n)
  have hCu_pos : 0 < C_u := by positivity
  -- Use `le_of_forall_pos_le_add` to show `v x₀ ≤ m + C_q * ‖f‖_{L^q(D_t)}`.
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  -- Continuity of `v` at `x₀`.
  have hv_at : ContinuousAt v x₀ := (hv_cont.mono subset_closure).continuousAt (hDo.mem_nhds hx₀)
  obtain ⟨δ_v, hδv_pos, hδv⟩ := Metric.continuousAt_iff.mp hv_at (ε / 3) (by linarith)
  -- Choose `K : ℕ` large enough so the inner core error on `D_t ∩ Sseq K` is `≤ ε / 3`.
  obtain ⟨K, hK_bd⟩ := exists_core_index_K hn ha_gt1 hsa_gt1 hsa_sq hh₀_pos hlam hCM_pos
    hCvol_pos hMf hε
  -- Choose `N ≥ K + 1` so both `ε_N < δ_v` and `2 * r ^ (N - K) * (C_u * (s_a ^ n) ^ N) ≤ C_M`.
  obtain ⟨m₁, hm₁⟩ := exists_pow_lt_of_lt_one
    (div_pos hCM_pos (show 0 < 2 * C_u * (s_a ^ n) ^ K + 1 by positivity))
    (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨m₂, hm₂⟩ := exists_pow_lt_of_lt_one
    (div_pos hδv_pos (show 0 < Real.sqrt (h₀ / (a * c₂)) + 1 by positivity))
    ((div_lt_one hsa_pos).mpr hsa_gt1)
  set N : ℕ := max (K + m₁) m₂ + 1
  have hNK : K + 1 ≤ N := by omega
  have hN_sub : m₁ ≤ N - K := by omega
  have hNm₂ : m₂ ≤ N := by omega
  set ε_N : ℝ := min (ρ₀ / 2) (Real.sqrt (hseq (N + 1) / c₂))
  have hεN_pos : 0 < ε_N :=
    lt_min (by positivity) (Real.sqrt_pos.mpr (div_pos (hhseq_pos (N + 1)) hc₂_pos))
  have hsqrt_N1 : Real.sqrt (hseq (N + 1) / c₂) = Real.sqrt (h₀ / (a * c₂)) * (1 / s_a) ^ N := by
    have heq : hseq (N + 1) / c₂ = (h₀ / (a * c₂)) / a ^ N := by
      simp only [hseq, pow_succ']
      field_simp [ha_pos.ne', hc₂_pos.ne', (pow_pos ha_pos N).ne']
    have hsqrt_aN : Real.sqrt (a ^ N) = s_a ^ N := by
      rw [← hsa_sq, ← pow_mul, mul_comm 2 N, pow_mul, Real.sqrt_sq (pow_nonneg hsa_pos.le N)]
    rw [heq, Real.sqrt_div (by positivity), hsqrt_aN, one_div_pow, div_eq_mul_inv, one_div]
  have hεN_lt_δv : ε_N < δ_v := by
    have hpow_le : (1 / s_a) ^ N ≤ (1 / s_a) ^ m₂ :=
      pow_le_pow_of_le_one (by positivity) ((div_le_one hsa_pos).mpr hsa_gt1.le) hNm₂
    have h1 : Real.sqrt (h₀ / (a * c₂)) * (1 / s_a) ^ m₂ < δ_v := by
      have h2 := (lt_div_iff₀ (show 0 < Real.sqrt (h₀ / (a * c₂)) + 1 by positivity)).mp hm₂
      have h3 : Real.sqrt (h₀ / (a * c₂)) * (1 / s_a) ^ m₂ ≤
          (Real.sqrt (h₀ / (a * c₂)) + 1) * (1 / s_a) ^ m₂ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (pow_nonneg (by positivity) m₂)
      rw [mul_comm] at h2
      exact lt_of_le_of_lt h3 h2
    calc ε_N ≤ Real.sqrt (hseq (N + 1) / c₂) := min_le_right _ _
      _ = Real.sqrt (h₀ / (a * c₂)) * (1 / s_a) ^ N := hsqrt_N1
      _ ≤ Real.sqrt (h₀ / (a * c₂)) * (1 / s_a) ^ m₂ :=
          mul_le_mul_of_nonneg_left hpow_le (Real.sqrt_nonneg _)
      _ < δ_v := h1
  have hεN_ge : κ_u / s_a ^ N ≤ ε_N := by
    refine le_min ?_ ?_
    · calc κ_u / s_a ^ N ≤ κ_u := div_le_self hκu_pos.le (one_le_pow₀ hsa_gt1.le)
        _ ≤ ρ₀ / 2 := min_le_left _ _
    · rw [hsqrt_N1, one_div_pow, one_div, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (min_le_right _ _) (pow_nonneg hsa_pos.le N)
  have hcb_sub_Dt : closedBall x₀ ε_N ⊆ D_t :=
    (closedBall_subset_closedBall ((min_le_left _ _).trans (by linarith only [hρ₀_pos] :
      ρ₀ / 2 ≤ ρ₀))).trans hρ₀_sub_Dt
  have hcb_sub_SN1 : closedBall x₀ ε_N ⊆ Sseq (N + 1) := fun z hz ↦ by
    have hz_ρ : z ∈ closedBall x₀ ρ₀ :=
      closedBall_subset_closedBall ((min_le_left _ _).trans (by linarith only [hρ₀_pos] :
        ρ₀ / 2 ≤ ρ₀)) hz
    have hzS : z ∈ S := hρ₀_sub_S hz_ρ
    have hnorm_le : ‖z - x₀‖ ≤ ε_N := by simpa [mem_closedBall, dist_eq_norm] using hz
    have hq_z := hquad z hz_ρ
    have hε_sq : ε_N ^ 2 ≤ hseq (N + 1) / c₂ := by
      have h1 : ε_N ≤ Real.sqrt (hseq (N + 1) / c₂) := min_le_right _ _
      have h2 := pow_le_pow_left₀ hεN_pos.le h1 2
      rwa [Real.sq_sqrt (div_nonneg (hhseq_pos (N + 1)).le hc₂_pos.le)] at h2
    have hd_lt : u z - u x₀ - ⟪∇ u x₀, z - x₀⟫_ℝ < hseq (N + 1) := by
      have hsq : ‖z - x₀‖ ^ 2 ≤ ε_N ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      have h1 : L₂ * ‖z - x₀‖ ^ 2 ≤ L₂ * (hseq (N + 1) / c₂) :=
        mul_le_mul_of_nonneg_left (hsq.trans hε_sq) hL₂_nn
      have h2 : L₂ * (hseq (N + 1) / c₂) < hseq (N + 1) := by
        rw [mul_div_assoc', div_lt_iff₀ hc₂_pos, mul_comm (hseq (N + 1)) c₂]
        exact mul_lt_mul_of_pos_right (show L₂ < c₂ by simp only [c₂]; linarith only [hL₂_nn])
          (hhseq_pos (N + 1))
      linarith only [hq_z, h1, h2]
    rw [TauCeti.mem_convexSection_iff]
    refine ⟨hzS, ?_⟩
    simp only [ℓ₀, innerₗ_apply_apply]; linarith only [hd_lt]
  -- Construct smooth normalized bump `ψ` supported in `closedBall x₀ ε_N ⊆ D_t ∩ Sseq (N + 1)`.
  let bump : ContDiffBump x₀ :=
    ⟨ε_N / 2, ε_N, half_pos hεN_pos, half_lt_self hεN_pos⟩
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := bump.normed volume
  have hψ_nn : ∀ x, 0 ≤ ψ x := fun x ↦ bump.nonneg_normed x
  have hψ_cont : Continuous ψ := bump.continuous_normed
  have hψ_cd : ContDiff ℝ ∞ ψ := bump.contDiff_normed
  have hψ_supp : HasCompactSupport ψ := bump.hasCompactSupport_normed
  have hψ_tsupp : tsupport ψ = closedBall x₀ ε_N := bump.tsupport_normed_eq
  have hψ_sub_Dt : tsupport ψ ⊆ D_t := hψ_tsupp ▸ hcb_sub_Dt
  have hψ_sub_SN1 : tsupport ψ ⊆ Sseq (N + 1) := hψ_tsupp ▸ hcb_sub_SN1
  have hψ_int_all : ∫ x, ψ x = 1 := bump.integral_normed
  have hψ_int_Dt : ∫ x in D_t, ψ x = 1 := by
    rw [← hψ_int_all]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψ_sub_Dt h)
  -- Pointwise upper bound `ψ x ≤ M_F` using `ContDiffBump.normed_le_div_measure_closedBall_rIn`.
  set M_F : ℝ := 2 ^ n / (volB * ε_N ^ n)
  have hMF_pos : 0 < M_F := by positivity
  have hψ_bd : ∀ x, |(-ψ x)| ≤ M_F := fun x ↦ by
    rw [abs_neg, abs_of_nonneg (hψ_nn x)]
    have h1 : ψ x ≤ 1 / volume.real (closedBall x₀ (ε_N / 2)) :=
      bump.normed_le_div_measure_closedBall_rIn volume x
    have hball_vol : volume (ball x₀ (ε_N / 2)) =
        ENNReal.ofReal ((ε_N / 2) ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      have hr : 0 ≤ ε_N / 2 := (half_pos hεN_pos).le
      rw [Measure.addHaar_ball volume x₀ hr, finrank_euclideanSpace, Fintype.card_fin,
        ENNReal.ofReal_pow hr]
    have hvol_le : volB * (ε_N / 2) ^ n ≤ volume.real (closedBall x₀ (ε_N / 2)) := by
      have hm : volume (ball x₀ (ε_N / 2)) ≤ volume (closedBall x₀ (ε_N / 2)) :=
        measure_mono Metric.ball_subset_closedBall
      have hreal := ENNReal.toReal_mono measure_closedBall_lt_top.ne hm
      rw [hball_vol, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ (ε_N / 2) ^ n)] at hreal
      rw [mul_comm]; exact hreal
    have hrecip : 1 / volume.real (closedBall x₀ (ε_N / 2)) ≤ 1 / (volB * (ε_N / 2) ^ n) :=
      one_div_le_one_div_of_le (by positivity) hvol_le
    have heq : 1 / (volB * (ε_N / 2) ^ n) = M_F := by
      simp only [M_F, div_pow]; field_simp [hvolB_pos.ne', (pow_pos hεN_pos n).ne']
    exact h1.trans (hrecip.trans_eq heq)
  -- Solve `L_{u, 0} G = -ψ` on `D_t`, `G = 0` on `frontier D_t`.
  have hu_psd_S : ∀ x ∈ S, (mongeAmpereHessian u x).PosSemidef := fun x hx ↦
    mongeAmpereHessian_posSemidef_of_convexOn hSo hu_conv hu_cd2 hx
  have hρ_cd : ContDiffOn ℝ 2 (fun x ↦ u x - t) S := hu_cd2.sub contDiffOn_const
  have hρ_op : ∀ x ∈ D_t, (n : ℝ) * lam ≤ linearizedMongeAmpereDriftOp u 0 (fun y ↦ u y - t) x :=
    fun x hx ↦ by
      have hxS : x ∈ S := hx.1
      rw [show (fun y ↦ u y - t) = u - fun _ ↦ t from rfl,
        linearizedMongeAmpereDriftOp_sub u 0 (hu_cd2.contDiffAt (hSo.mem_nhds hxS))
          contDiffAt_const,
        (linearizedMongeAmpereDriftOp_const u 0 t D_t 1).1 x, sub_zero,
        linearizedMongeAmpereDriftOp_self (hu_cd2.contDiffAt (hSo.mem_nhds hxS))]
      exact mul_le_mul_of_nonneg_left (hdet x hxS).1 hn_pos.le
  obtain ⟨G, hG_cd_inf, hG_cont, hG_fr, hG_pde, hG_barrier⟩ :=
    exists_classical_dirichlet_zero_of_smooth hn1 hDo hDb hSo hDcl hlam hMF_pos.le
      (show 0 < (n : ℝ) * lam by positivity) hu_cd hu_psd_S (fun x hx ↦ (hdet x hx).1)
      (hψ_cd.neg.contDiffOn) (fun x _ ↦ hψ_bd x) hρ_cd (fun x hx ↦ sub_neg.mpr hx.2)
      (fun z hz ↦ sub_eq_zero.mpr (hDfr_u z hz)) hρ_op
  have hG_cd : ContDiffOn ℝ 2 G D_t := hG_cd_inf.of_le (by simp)
  have hG_nn_cl : ∀ x ∈ closure D_t, 0 ≤ G x := by
    have hpd_D : ∀ x ∈ D_t, (mongeAmpereHessian u x).PosDef := fun x hx ↦
      (hu_psd_S x hx.1).posDef_iff_det_ne_zero.mpr (by
        rw [det_mongeAmpereHessian]; exact (lt_of_lt_of_le hlam (hdet x hx.1).1).ne')
    exact nonneg_of_linearizedMongeAmpereDriftOp_nonpos hn1 hDo hDb hpd_D hG_cont hG_cd
      (fun z hz ↦ (hG_fr z hz).symm.le)
      (fun x hx ↦ by rw [hG_pde x hx]; exact neg_nonpos.mpr (hψ_nn x))
  have hG_nn : ∀ x ∈ D_t, 0 ≤ G x := fun x hx ↦ hG_nn_cl x (subset_closure hx)
  -- Uniform global bound `G x ≤ C_u * (s_a ^ n) ^ N` on `closure D_t`.
  have hG_le_MNbd : ∀ x ∈ closure D_t, G x ≤ C_u * (s_a ^ n) ^ N := fun x hx ↦ by
    by_cases hxD : x ∈ D_t
    · have hb := hG_barrier x hxD
      have hGx_le : G x ≤ (M_F / ((n : ℝ) * lam)) * (t - u x) := by
        simpa [neg_sub] using (le_abs_self (G x)).trans hb
      have htu : t - u x ≤ t := by linarith only [hu_nn x hxD.1]
      have hMF_le : M_F ≤ (2 ^ n / (volB * κ_u ^ n)) * (s_a ^ n) ^ N := by
        have hε_pow : (κ_u / s_a ^ N) ^ n ≤ ε_N ^ n :=
          pow_le_pow_left₀ (by positivity) hεN_ge n
        have hden : volB * (κ_u / s_a ^ N) ^ n ≤ volB * ε_N ^ n :=
          mul_le_mul_of_nonneg_left hε_pow hvolB_pos.le
        calc M_F = 2 ^ n / (volB * ε_N ^ n) := rfl
          _ ≤ 2 ^ n / (volB * (κ_u / s_a ^ N) ^ n) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = (2 ^ n / (volB * κ_u ^ n)) * (s_a ^ n) ^ N := by
              rw [div_pow, ← pow_mul, mul_comm N n, pow_mul]
              field_simp [hvolB_pos.ne', (pow_pos hκu_pos n).ne', (pow_pos hsa_pos n).ne']
      calc G x ≤ (M_F / ((n : ℝ) * lam)) * (t - u x) := hGx_le
        _ ≤ (M_F / ((n : ℝ) * lam)) * t :=
            mul_le_mul_of_nonneg_left htu (by positivity)
        _ ≤ (((2 ^ n / (volB * κ_u ^ n)) * (s_a ^ n) ^ N) / ((n : ℝ) * lam)) * t := by
            gcongr
        _ = C_u * (s_a ^ n) ^ N := by simp only [C_u]; ring
    · rw [hG_fr x (hDo.frontier_eq.symm ▸ ⟨hx, hxD⟩)]; positivity
  -- Define `M k := sup_{closure D_t \ Sseq k} G` (or `0` if empty).
  classical
  let M : ℕ → ℝ := fun k ↦
    if (closure D_t \ Sseq k).Nonempty then sSup (G '' (closure D_t \ Sseq k)) else 0
  have hM_bdd : ∀ k, BddAbove (G '' (closure D_t \ Sseq k)) := fun k ↦
    ((hDb.isCompact_closure.of_isClosed_subset
      (isClosed_closure.inter (hSseq_open k).isClosed_compl) fun _ hx ↦ hx.1
      ).image_of_continuousOn (hG_cont.mono fun _ hx ↦ hx.1)).bddAbove
  have hM_le : ∀ k, ∀ z ∈ closure D_t \ Sseq k, G z ≤ M k := fun k z hz ↦ by
    have hne : (closure D_t \ Sseq k).Nonempty := ⟨z, hz⟩
    simp only [M, hne, ↓reduceIte]
    exact le_csSup (hM_bdd k) ⟨z, hz, rfl⟩
  have hM_nn : ∀ k, 0 ≤ M k := fun k ↦ by
    simp only [M]
    split_ifs with hne
    · obtain ⟨z, hz⟩ := hne
      exact (hG_nn_cl z hz.1).trans (le_csSup (hM_bdd k) ⟨z, hz, rfl⟩)
    · exact le_refl 0
  have hM_mono : ∀ {k₁ k₂}, k₁ ≤ k₂ → M k₁ ≤ M k₂ := fun {k₁ k₂} hle ↦ by
    simp only [M]
    split_ifs with h1 h2 h2
    · refine csSup_le_csSup (hM_bdd k₂) (h1.image G) ?_
      exact image_mono fun z hz ↦ ⟨hz.1, fun h ↦ hz.2 (hSseq_mono hle h)⟩
    · exfalso; apply h2
      obtain ⟨z, hz⟩ := h1
      exact ⟨z, hz.1, fun h ↦ hz.2 (hSseq_mono hle h)⟩
    · obtain ⟨z, hz⟩ := h2
      exact (hG_nn_cl z hz.1).trans (le_csSup (hM_bdd k₂) ⟨z, hz, rfl⟩)
    · exact le_refl 0
  have hMN_le : M N ≤ C_u * (s_a ^ n) ^ N := by
    simp only [M]
    split_ifs with hne
    · refine csSup_le (hne.image G) ?_
      rintro _ ⟨z, hz, rfl⟩; exact hG_le_MNbd z hz.1
    · positivity
  -- Verify `L¹` integral bound on `Sseq k ∩ D_t` for `max (G - M k) 0` (reused for step & core).
  have hcore_int : ∀ k, ∫ x in Sseq k ∩ D_t, max (G x - M k) 0 ≤ hseq k / ((n : ℝ) * lam) := by
    intro k
    set V := Sseq k ∩ D_t
    have hVo : IsOpen V := (hSseq_open k).inter hDo
    have hVb : Bornology.IsBounded V := hDb.subset inter_subset_right
    have hVc : Convex ℝ V := (TauCeti.convex_convexSection hu_conv).inter hDc
    have hV_sub_S : V ⊆ S := inter_subset_right.trans hDt_sub_S
    have hclV_sub_clD : closure V ⊆ closure D_t := closure_mono inter_subset_right
    have hG_fr_V : ∀ z ∈ frontier V, G z ≤ M k := fun z hz ↦ by
      have hz_clD : z ∈ closure D_t := hclV_sub_clD hz.1
      by_cases hzD : z ∈ D_t
      · have hz_notV : z ∉ V := (hVo.frontier_eq.symm ▸ hz).2
        have hz_notSk : z ∉ Sseq k := fun h ↦ hz_notV ⟨h, hzD⟩
        exact hM_le k z ⟨hz_clD, hz_notSk⟩
      · rw [hG_fr z (hDo.frontier_eq.symm ▸ ⟨hz_clD, hzD⟩)]
        exact hM_nn k
    obtain ⟨hb_cd, hb_op⟩ := linearizedOp_section_barrier hSo hu_cd2 x₀ (hseq k)
    have hψ_int_V : IntegrableOn ψ V volume :=
      (hψ_cont.integrable_of_hasCompactSupport hψ_supp).integrableOn
    have hψ_le1 : ∫ x in V, ψ x ≤ 1 := by
      rw [← hψ_int_all]
      exact setIntegral_le_integral (hψ_cont.integrable_of_hasCompactSupport hψ_supp)
        (Eventually.of_forall hψ_nn)
    exact setIntegral_posPart_sub_le hVo hVb (hhseq_pos k).le (by positivity)
      (hu_cd3.mono hV_sub_S) ⟨hVc, fun x hx y hy c d hc hd hcd ↦ hu_conv.2 (hV_sub_S hx)
        (hV_sub_S hy) hc hd hcd⟩
      (fun x hx ↦ lt_of_lt_of_le hlam (hdet x (hV_sub_S hx)).1)
      (hG_cont.mono hclV_sub_clD) (hG_cd.mono inter_subset_right) hG_fr_V
      (fun x hx ↦ hG_pde x hx.2) hψ_cont.continuousOn (fun x _ ↦ hψ_nn x) hψ_int_V hψ_le1
      (hb_cd.mono hV_sub_S)
      (fun x hx ↦ by
        have hsup := supporting_gradient_le hSo hu_cd2 hu_conv hx₀_S x (hV_sub_S hx)
        linarith only [hsup, hhseq_pos k])
      (fun x hx ↦ by
        have hmem := TauCeti.mem_convexSection_iff.mp hx.1
        simp only [ℓ₀, innerₗ_apply_apply] at hmem ⊢; linarith only [hmem.2])
      (fun x hx ↦ by
        rw [hb_op x (hV_sub_S hx)]
        exact mul_le_mul_of_nonneg_left (hdet x (hV_sub_S hx)).1 hn_pos.le)
  -- Also the `k = 0` `L¹` bound on `D_t` with `M_lo = 0`.
  have hD_int : ∫ x in D_t, max (G x - 0) 0 ≤ 1 / ((n : ℝ) * lam) := by
    have hψ_int_D : IntegrableOn ψ D_t volume :=
      (hψ_cont.integrable_of_hasCompactSupport hψ_supp).integrableOn
    have h1 := setIntegral_posPart_sub_le hDo hDb ht0.le (show 0 < (n : ℝ) * lam by positivity)
      (hu_cd3.mono hDt_sub_S) ⟨hDc, fun x hx y hy c d hc hd hcd ↦ hu_conv.2 (hDt_sub_S hx)
        (hDt_sub_S hy) hc hd hcd⟩
      (fun x hx ↦ lt_of_lt_of_le hlam (hdet x hx.1).1) hG_cont hG_cd
      (fun z hz ↦ (hG_fr z hz).le) hG_pde hψ_cont.continuousOn (fun x _ ↦ hψ_nn x)
      hψ_int_D (hψ_int_Dt.le) (hρ_cd.mono hDt_sub_S)
      (fun x hx ↦ by linarith only [hu_nn x hx.1])
      (fun x hx ↦ by linarith only [hx.2]) hρ_op
    exact h1.trans (div_le_div_of_nonneg_right (hts.trans hs1).le (by positivity))
  -- Verify the one-step recurrence for every `k < N`.
  have hstep : ∀ k < N,
      M k - (if k = 0 then 0 else M (k - 1)) ≤ r * (M (k + 1) - M k) + B₀ * ρ ^ k :=
    fun k hkN ↦ green_dyadic_step hn hlam hlamLam hts hh₀_pos hθs_gt1 hr₂'_pos hSo hSb hSc
      hu_cd2 hu_conv hdet
      (fun hy hh hcl ↦ by
        obtain ⟨A, hd, -, hsub⟩ := hnorm hSo hSb hSc hu_cd2 hu_conv hdet hy hh hcl
        exact ⟨A, hd, hsub⟩)
      hbuf heng rfl hDo hDb hDcl hDcl_le_s hx₀ hG_cont hG_cd hG_fr hG_pde hψ_sub_SN1
      (fun j hj ↦ by
        have hne : (closure D_t \ Sseq j).Nonempty := by
          by_contra h
          have : M j = 0 := by simp only [M, h, ↓reduceIte]
          linarith only [this, hj]
        exact ⟨hne, by simp only [M, hne, ↓reduceIte]; rfl⟩)
      hM_le hM_nn hM_mono hcore_int hD_int hkN
  -- Solve the dyadic recurrence for `k ≤ K`.
  have hrec := dyadic_recurrence_bound hr_pos.le hr_half hB₀_pos.le hρ_ge1 hrρ hM_nn hstep
  have htail : ∀ k ≤ K, 2 * r ^ (N - k) * M N ≤ C_M := fun k hk ↦ by
    have hr_mono : r ^ (N - k) ≤ r ^ (N - K) :=
      pow_le_pow_of_le_one hr_pos.le (by linarith only [hr_half]) (by omega)
    have hmul_rs : r ^ (N - K) * (s_a ^ n) ^ N = (s_a ^ n) ^ K * (r * s_a ^ n) ^ (N - K) := by
      rw [mul_pow, ← mul_assoc, mul_comm ((s_a ^ n) ^ K), mul_assoc, ← pow_add,
        show K + (N - K) = N by omega]
    have hpow_half : (r * s_a ^ n) ^ (N - K) ≤ (1 / 2 : ℝ) ^ m₁ := by
      have h1 : (r * s_a ^ n) ^ (N - K) ≤ (1 / 2 : ℝ) ^ (N - K) :=
        pow_le_pow_left₀ (by positivity) hr_san (N - K)
      have h2 : (1 / 2 : ℝ) ^ (N - K) ≤ (1 / 2 : ℝ) ^ m₁ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hN_sub
      exact h1.trans h2
    calc 2 * r ^ (N - k) * M N
        ≤ 2 * r ^ (N - K) * (C_u * (s_a ^ n) ^ N) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr_mono zero_le_two) hMN_le (hM_nn N)
            (mul_nonneg zero_le_two (pow_nonneg hr_pos.le _))
      _ = 2 * C_u * (r ^ (N - K) * (s_a ^ n) ^ N) := by ring
      _ = (2 * C_u * (s_a ^ n) ^ K) * (r * s_a ^ n) ^ (N - K) := by rw [hmul_rs]; ring
      _ ≤ (2 * C_u * (s_a ^ n) ^ K + 1) * (1 / 2 : ℝ) ^ m₁ :=
          mul_le_mul (le_add_of_nonneg_right zero_le_one) hpow_half (by positivity) (by positivity)
      _ ≤ C_M :=
          ((lt_div_iff₀' (show 0 < 2 * C_u * (s_a ^ n) ^ K + 1 by positivity)).mp hm₁).le
  have hMk_bd : ∀ k ≤ K,
      M k ≤ if n = 2 then 2 * C_M * ((k : ℝ) + 1) else 2 * C_M * ρ ^ k := fun k hk ↦ by
    have hkN : k ≤ N := hk.trans (by omega)
    by_cases hn2 : n = 2
    · simp only [hn2, ite_true]
      have hρ1 : ρ = 1 := by simp [ρ, hn2]
      have h1 := (hrec k hkN).1 hρ1
      have hCM_eq : C_M = 2 * B₀ := by simp [C_M, hn2]
      have ht := htail k hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg k)
      nlinarith only [h1, hCM_eq, ht, hk1, hCM_pos]
    · simp only [hn2, ite_false]
      have hρ_gt1 : 1 < ρ := one_lt_pow₀ hsa_gt1 (by omega : n - 2 ≠ 0)
      have h1 := (hrec k hkN).2 hρ_gt1
      have hCM_eq : C_M = 2 * B₀ * (ρ / (ρ - 1)) := by simp [C_M, hn2]
      have ht := htail k hk
      have hρk : 1 ≤ ρ ^ k := one_le_pow₀ hρ_ge1
      nlinarith only [h1, hCM_eq, ht, hρk, hCM_pos]
  -- Outer `L^p` bound: `∫⁻_{D_t \ Sseq K} (ofReal G)^pr ≤ ofReal C_outer`.
  have houter_lp : ∫⁻ x in D_t \ Sseq K, ENNReal.ofReal (G x) ^ pr ≤ ENNReal.ofReal C_outer := by
    refine lintegral_outer_bound_real hDo.measurableSet hDb.measure_lt_top.ne Sseq
      (fun k ↦ (hSseq_open k).measurableSet) G M (fun j ↦ C_vol / (s_a ^ n) ^ j)
      hpr_pos hG_nn hM_nn (fun j ↦ by positivity)
      (fun k x hx ↦ hM_le k x ⟨subset_closure hx.1, hx.2⟩)
      (by
        have hsub : D_t \ Sseq 0 ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂ :=
          sdiff_subset.trans (hDt_sub_S.trans hball₂)
        exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono hsub))
      hV₀_pos.le
      (fun j ↦ (ENNReal.toReal_mono
        (ne_top_of_le_ne_top measure_ball_lt_top.ne
          (measure_mono ((TauCeti.convexSection_subset.trans hball₂) :
            Sseq j ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂)))
        (measure_mono (sdiff_subset.trans inter_subset_right))).trans (hSseq_vol j))
      K (green_outer_lp_sum hn ha_gt1 hsa_gt1 hsa_pos hsa_sq hpr_pos hCM_pos hV₀_pos hCvol_pos
        hexp_neg hM_nn K hMk_bd)
  -- Apply `green_representation_le` on `D_t`.
  have hrep := green_representation_le hDo hDb ht0.le hLam.le hMf
    (hu_cd3.mono hDt_sub_S) ⟨hDc, fun x hx y hy c d hc hd hcd ↦ hu_conv.2 hx.1 hy.1 hc hd hcd⟩
    (hu_cont.mono (hDcl.trans subset_closure)) (fun x hx ↦ hu_nn x hx.1) (fun _ hx ↦ hx.2) hDfr_u
    (fun x hx ↦ ⟨lt_of_lt_of_le hlam (hdet x hx.1).1, (hdet x hx.1).2⟩)
    hG_cont hG_cd hG_nn hG_fr hG_pde hψ_cont hψ_nn hψ_supp hψ_sub_Dt
    hv_cont hv_cd hv_fr hf_eq hf_bd
  -- Lower bound on LHS: `(v x₀ - m) - ε / 3 ≤ ∫_{D_t} (v - m) * ψ`.
  have hlhs_ge : (v x₀ - m) - ε / 3 ≤ ∫ x in D_t, (v x - m) * ψ x := by
    have hv_int_ψ : IntegrableOn (fun x ↦ (v x - m) * ψ x) D_t volume :=
      ((((hv_cont.sub continuousOn_const).mul hψ_cont.continuousOn).integrableOn_compact
        hDb.isCompact_closure).mono_set subset_closure)
    have hconst_int : IntegrableOn (fun x ↦ (v x₀ - m - ε / 3) * ψ x) D_t volume :=
      ((hψ_cont.integrable_of_hasCompactSupport hψ_supp).integrableOn).const_mul _
    have hpt : ∀ x ∈ D_t, (v x₀ - m - ε / 3) * ψ x ≤ (v x - m) * ψ x := fun x _ ↦ by
      by_cases hx_supp : x ∈ tsupport ψ
      · have hdist : dist x x₀ < δ_v := by
          rw [hψ_tsupp] at hx_supp
          exact lt_of_le_of_lt (mem_closedBall.mp hx_supp) hεN_lt_δv
        have hv_diff := hδv hdist
        rw [Real.dist_eq] at hv_diff
        have hv_lo : v x₀ - ε / 3 ≤ v x := by linarith only [(abs_lt.mp hv_diff).1]
        exact mul_le_mul_of_nonneg_right (by linarith only [hv_lo]) (hψ_nn x)
      · rw [image_eq_zero_of_notMem_tsupport hx_supp, mul_zero, mul_zero]
    have hmono := setIntegral_mono_on hconst_int hv_int_ψ hDo.measurableSet hpt
    rwa [integral_const_mul, hψ_int_Dt, mul_one] at hmono
  -- Split RHS `∫_{D_t} G * |f| = (∫_{D_t \ S_K} G * |f|) + (∫_{D_t ∩ S_K} G * |f|)`.
  have hf_cont : ContinuousOn f D_t :=
    (continuousOn_linearizedOp hDo (hu_cd2.mono hDt_sub_S) hv_cd).congr fun x hx ↦
      (hf_eq x hx).symm
  have hGf_int : IntegrableOn (fun x ↦ G x * |f x|) D_t volume := by
    obtain ⟨MG, hMG⟩ := hDb.isCompact_closure.exists_bound_of_continuousOn hG_cont
    refine Integrable.mono' (integrableOn_const (C := MG * M_f) hDb.measure_lt_top.ne)
      (((hG_cont.mono subset_closure).mul hf_cont.abs).aestronglyMeasurable hDo.measurableSet) ?_
    filter_upwards [ae_restrict_mem hDo.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_abs]
    have h1 : |G x| ≤ MG := by simpa only [Real.norm_eq_abs] using hMG x (subset_closure hx)
    exact mul_le_mul h1 (hf_bd x hx) (abs_nonneg _) ((abs_nonneg _).trans h1)
  have hsplit : ∫ x in D_t, G x * |f x| =
      (∫ x in D_t \ Sseq K, G x * |f x|) + (∫ x in D_t ∩ Sseq K, G x * |f x|) := by
    have hunion : (D_t \ Sseq K) ∪ (D_t ∩ Sseq K) = D_t := sdiff_union_inter D_t (Sseq K)
    have hdisj : Disjoint (D_t \ Sseq K) (D_t ∩ Sseq K) :=
      disjoint_sdiff_self_left.mono_right inter_subset_right
    conv_lhs => rw [← hunion]
    exact setIntegral_union hdisj (hDo.inter (hSseq_open K)).measurableSet
      (hGf_int.mono_set sdiff_subset) (hGf_int.mono_set inter_subset_left)
  -- Outer integral via `ENNReal.lintegral_mul_le_Lp_mul_Lq`.
  have houter_real : ∫ x in D_t \ Sseq K, G x * |f x| ≤
      C_q * (eLpNorm f q (volume.restrict D_t)).toReal :=
    green_outer_integral_le hDo hDb (hSseq_open K) hq_ne0 hq_top hpq_conj hCouter_pos
      hG_cont hG_nn hf_cont hf_bd hGf_int houter_lp
  -- Inner integral: `∫_{D_t ∩ Sseq K} G * |f| ≤ ε / 3`.
  have hinner_real : ∫ x in D_t ∩ Sseq K, G x * |f x| ≤ ε / 3 := by
    have hGm_int : IntegrableOn G (D_t ∩ Sseq K) volume :=
      (hG_cont.integrableOn_compact hDb.isCompact_closure).mono_set
        (inter_subset_left.trans subset_closure)
    have hpos_int : IntegrableOn (fun x ↦ max (G x - M K) 0) (D_t ∩ Sseq K) volume :=
      (((hG_cont.sub continuousOn_const).sup continuousOn_const).integrableOn_compact
        hDb.isCompact_closure).mono_set (inter_subset_left.trans subset_closure)
    have h1 : ∫ x in D_t ∩ Sseq K, G x * |f x| ≤ M_f * ∫ x in D_t ∩ Sseq K, G x := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hGf_int.mono_set inter_subset_left) (hGm_int.const_mul M_f)
        (hDo.inter (hSseq_open K)).measurableSet fun x hx ↦ ?_
      rw [mul_comm M_f]
      exact mul_le_mul_of_nonneg_left (hf_bd x hx.1) (hG_nn x hx.1)
    have h2 : ∫ x in D_t ∩ Sseq K, G x ≤
        M K * volume.real (D_t ∩ Sseq K) + ∫ x in D_t ∩ Sseq K, max (G x - M K) 0 := by
      have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ M K)
          (D_t ∩ Sseq K) volume :=
        integrableOn_const (C := M K) (ne_top_of_le_ne_top hDb.measure_lt_top.ne
          (measure_mono inter_subset_left))
      have hmono : ∫ x in D_t ∩ Sseq K, G x ≤
          ∫ x in D_t ∩ Sseq K, (M K + max (G x - M K) 0) :=
        setIntegral_mono_on hGm_int (hconst_int.add hpos_int)
          (hDo.inter (hSseq_open K)).measurableSet fun x _ ↦ by
            have hle := le_max_left (G x - M K) 0
            linarith only [hle]
      rw [integral_add hconst_int hpos_int, setIntegral_const, smul_eq_mul,
        mul_comm (volume.real _)] at hmono
      exact hmono
    have hvol_le : volume.real (D_t ∩ Sseq K) ≤ C_vol / (s_a ^ n) ^ K :=
      (ENNReal.toReal_mono
        (ne_top_of_le_ne_top measure_ball_lt_top.ne
          (measure_mono ((TauCeti.convexSection_subset.trans hball₂) :
            Sseq K ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂)))
        (measure_mono inter_subset_right)).trans (hSseq_vol K)
    have hcore_comm : ∫ x in D_t ∩ Sseq K, max (G x - M K) 0 ≤ hseq K / ((n : ℝ) * lam) := by
      rw [inter_comm]; exact hcore_int K
    have h3 : ∫ x in D_t ∩ Sseq K, G x ≤
        (if n = 2 then 2 * C_M * ((K : ℝ) + 1) else 2 * C_M * ρ ^ K) * (C_vol / (s_a ^ n) ^ K) +
          hseq K / ((n : ℝ) * lam) := by
      have hMK := hMk_bd K le_rfl
      have hmul : M K * volume.real (D_t ∩ Sseq K) ≤
          (if n = 2 then 2 * C_M * ((K : ℝ) + 1) else 2 * C_M * ρ ^ K) *
            (C_vol / (s_a ^ n) ^ K) :=
        mul_le_mul hMK hvol_le ENNReal.toReal_nonneg (by split_ifs <;> positivity)
      linarith only [h2, hmul, hcore_comm]
    exact h1.trans ((mul_le_mul_of_nonneg_left h3 hMf).trans hK_bd)
  linarith only [hrep, hlhs_ge, hsplit, houter_real, hinner_real, hε]

end SublevelEstimate

/-! ### Section 5: Main public `L^q` (`q > n / 2`) interior maximum principle -/

section MainTheorems

/-- **One-sided interior `L^q` (`q > n / 2`, `n ≥ 2`) maximum principle on a normalized section
sublevel**: for every convex `u ∈ C(closure S) ∩ C^∞(S)` on an open convex `S` with
`ball 0 r₁ ⊆ S ⊆ ball 0 r₂`, `0 ≤ u`, `u = 1` on `frontier S`, `lam ≤ det D²u ≤ Lam`,
and every `v ∈ C(closure D_s) ∩ C²(D_s)` (`D_s = {x ∈ S | u x < s}`, `s < 1`) with
`v ≤ m` on `frontier D_s` and `L_{u, 0} v = f ∈ L^q(D_s)`, we have
`v x ≤ m + C_q * (eLpNorm f q (volume.restrict D_s)).toReal` for all `x ∈ closure D_s`. -/
theorem linearizedMongeAmpere_interior_lq_upper_bound {n : ℕ} (hn : 2 ≤ n)
    {r₁ r₂ lam Lam s : ℝ} (hr₁ : 0 < r₁) (hr₁r₂ : r₁ ≤ r₂) (hlam : 0 < lam)
    (hlamLam : lam ≤ Lam) (hs1 : s < 1)
    {q : ℝ≥0∞} (hq : ENNReal.ofReal ((n : ℝ) / 2) < q) (hq_top : q ≠ ⊤) :
    ∃ C_q : ℝ, 0 < C_q ∧
      ∀ {S : Set (EuclideanSpace ℝ (Fin n))}
        (_hSo : IsOpen S) (_hSc : Convex ℝ S)
        (_hball₁ : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S)
        (_hball₂ : S ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂)
        {u : EuclideanSpace ℝ (Fin n) → ℝ}
        (_hu_cont : ContinuousOn u (closure S)) (_hu_cd : ContDiffOn ℝ ∞ u S)
        (_hu_conv : ConvexOn ℝ S u)
        (_hu_nn : ∀ x ∈ S, 0 ≤ u x) (_hu_fr : ∀ z ∈ frontier S, u z = 1)
        (_hdet : ∀ x ∈ S, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam)
        {v f : EuclideanSpace ℝ (Fin n) → ℝ} {m : ℝ},
        let D_s := {x ∈ S | u x < s}
        ContinuousOn v (closure D_s) → ContDiffOn ℝ 2 v D_s →
        (∀ z ∈ frontier D_s, v z ≤ m) →
        (∀ x ∈ D_s, linearizedMongeAmpereDriftOp u 0 v x = f x) →
        eLpNorm f q (volume.restrict D_s) ≠ ⊤ →
        ∀ x ∈ closure D_s, v x ≤ m + C_q * (eLpNorm f q (volume.restrict D_s)).toReal := by
  obtain ⟨C_q, hCq_pos, hsub⟩ :=
    linearizedMongeAmpere_sublevel_upper_bound hn hr₁ hr₁r₂ hlam hlamLam hs1 hq hq_top
  refine ⟨C_q, hCq_pos, ?_⟩
  intro S hSo hSc hball₁ hball₂ u hu_cont hu_cd hu_conv hu_nn hu_fr hdet v f m D_s
    hv_cont hv_cd hv_fr hf_eq hf_ne x₀ hx₀_cl
  have hSb : Bornology.IsBounded S := isBounded_ball.subset hball₂
  obtain ⟨hDso, hDsb, -, hDscl, -, -⟩ := sublevel_props hSo hSc hSb hu_cont hu_conv hu_fr hs1
  by_cases hx₀_in : x₀ ∈ D_s
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set K_ε : Set (EuclideanSpace ℝ (Fin n)) := {z ∈ closure D_s | m + ε ≤ v z}
    have hK_cl : IsClosed K_ε :=
      hv_cont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici
    have hK_comp : IsCompact K_ε :=
      hDsb.isCompact_closure.of_isClosed_subset hK_cl fun _ hx ↦ hx.1
    have hK_sub_Ds : K_ε ⊆ D_s := fun z hz ↦ by
      by_contra hnot
      have hfr : z ∈ frontier D_s := hDso.frontier_eq.symm ▸ ⟨hz.1, hnot⟩
      linarith [hv_fr z hfr, hz.2]
    have hchoose_t : ∃ t : ℝ, 0 < t ∧ t < s ∧ u x₀ < t ∧
        ∀ z ∈ closure D_s, u z = t → v z ≤ m + ε := by
      by_cases hKne : K_ε.Nonempty
      · obtain ⟨z_star, hz_star, hz_max⟩ :=
          hK_comp.exists_isMaxOn hKne (hu_cont.mono
            (fun _ hz ↦ (hDscl.trans subset_closure) hz.1))
        have hzs_lt : u z_star < s := (hK_sub_Ds hz_star).2
        set t : ℝ := max ((u x₀ + s) / 2) ((u z_star + s) / 2)
        have hx₀_lt_s : u x₀ < s := hx₀_in.2
        have hu_x₀_nn : 0 ≤ u x₀ := hu_nn x₀ hx₀_in.1
        have ht_gt_x₀ : u x₀ < t := lt_of_lt_of_le (by linarith) (le_max_left _ _)
        have ht_gt_zs : u z_star < t := lt_of_lt_of_le (by linarith) (le_max_right _ _)
        have ht_lt_s : t < s := max_lt (by linarith) (by linarith)
        refine ⟨t, by linarith, ht_lt_s, ht_gt_x₀, fun z hz hu_eq ↦ ?_⟩
        by_contra hgt
        push Not at hgt
        have hzK : z ∈ K_ε := ⟨hz, hgt.le⟩
        have hle : u z ≤ u z_star := hz_max hzK
        linarith
      · have hx₀_lt_s : u x₀ < s := hx₀_in.2
        have hu_x₀_nn : 0 ≤ u x₀ := hu_nn x₀ hx₀_in.1
        refine ⟨(u x₀ + s) / 2, by linarith, by linarith, by linarith, fun z hz _ ↦ ?_⟩
        by_contra hgt
        push Not at hgt
        exact hKne ⟨z, hz, hgt.le⟩
    obtain ⟨t, ht0, hts, hx₀_t, hbdry_t⟩ := hchoose_t
    set D_t := {x ∈ S | u x < t}
    obtain ⟨hDto, hDtb, -, hDtcl, hDtcl_u, hDtfr_u⟩ :=
      sublevel_props hSo hSc hSb hu_cont hu_conv hu_fr (hts.trans hs1)
    have hDt_sub_Ds : D_t ⊆ D_s := fun _ hx ↦ ⟨hx.1, hx.2.trans hts⟩
    have hDtcl_sub_Ds : closure D_t ⊆ D_s := fun z hz ↦
      ⟨hDtcl hz, lt_of_le_of_lt (hDtcl_u z hz) hts⟩
    have hDtcl_sub_clDs : closure D_t ⊆ closure D_s := hDtcl_sub_Ds.trans subset_closure
    have hu_cd2 : ContDiffOn ℝ 2 u S := hu_cd.of_le (by simp)
    have hf_cont_Ds : ContinuousOn f D_s :=
      (continuousOn_linearizedOp hDso (hu_cd2.mono fun _ hx ↦ hx.1) hv_cd).congr fun x hx ↦
        (hf_eq x hx).symm
    obtain ⟨M_f, hMf_bd⟩ :=
      hDtb.isCompact_closure.exists_bound_of_continuousOn (hf_cont_Ds.mono hDtcl_sub_Ds)
    have hMf_nn : 0 ≤ max M_f 0 := le_max_right _ _
    have hbound_t := hsub hSo hSc hball₁ hball₂ hu_cont hu_cd hu_conv hu_nn hu_fr hdet ht0 hts
      hMf_nn (hv_cont.mono hDtcl_sub_clDs) (hv_cd.mono hDt_sub_Ds)
      (fun z hz ↦ hbdry_t z (hDtcl_sub_clDs hz.1) (hDtfr_u z hz))
      (fun x hx ↦ hf_eq x (hDt_sub_Ds hx))
      (fun x hx ↦ by
        have h1 : |f x| ≤ M_f := by
          simpa [Real.norm_eq_abs] using hMf_bd x (subset_closure hx)
        exact h1.trans (le_max_left _ _))
      x₀ ⟨hx₀_in.1, hx₀_t⟩
    have hnorm_mono : (eLpNorm f q (volume.restrict D_t)).toReal ≤
        (eLpNorm f q (volume.restrict D_s)).toReal :=
      ENNReal.toReal_mono hf_ne (eLpNorm_mono_measure f (Measure.restrict_mono hDt_sub_Ds le_rfl))
    linarith [mul_le_mul_of_nonneg_left hnorm_mono hCq_pos.le]
  · have hfr : x₀ ∈ frontier D_s := hDso.frontier_eq.symm ▸ ⟨hx₀_cl, hx₀_in⟩
    have h1 := hv_fr x₀ hfr
    have h2 : 0 ≤ C_q * (eLpNorm f q (volume.restrict D_s)).toReal :=
      mul_nonneg hCq_pos.le ENNReal.toReal_nonneg
    linarith

/-- **Interior `L^q` (`q > n / 2`, `n ≥ 2`) maximum principle on a normalized section sublevel**:
two-sided version of `linearizedMongeAmpere_interior_lq_upper_bound`. For `|v| ≤ M_bdry` on
`frontier D_s` (`D_s = {x ∈ S | u x < s}`, `s < 1`), every `x ∈ closure D_s` satisfies
`|v x| ≤ M_bdry + C_q * (eLpNorm f q (volume.restrict D_s)).toReal`. -/
theorem linearizedMongeAmpere_interior_lq_max_principle {n : ℕ} (hn : 2 ≤ n)
    {r₁ r₂ lam Lam s : ℝ} (hr₁ : 0 < r₁) (hr₁r₂ : r₁ ≤ r₂) (hlam : 0 < lam)
    (hlamLam : lam ≤ Lam) (hs1 : s < 1)
    {q : ℝ≥0∞} (hq : ENNReal.ofReal ((n : ℝ) / 2) < q) (hq_top : q ≠ ⊤) :
    ∃ C_q : ℝ, 0 < C_q ∧
      ∀ {S : Set (EuclideanSpace ℝ (Fin n))}
        (_hSo : IsOpen S) (_hSc : Convex ℝ S)
        (_hball₁ : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S)
        (_hball₂ : S ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂)
        {u : EuclideanSpace ℝ (Fin n) → ℝ}
        (_hu_cont : ContinuousOn u (closure S)) (_hu_cd : ContDiffOn ℝ ∞ u S)
        (_hu_conv : ConvexOn ℝ S u)
        (_hu_nn : ∀ x ∈ S, 0 ≤ u x) (_hu_fr : ∀ z ∈ frontier S, u z = 1)
        (_hdet : ∀ x ∈ S, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam)
        {v f : EuclideanSpace ℝ (Fin n) → ℝ} {M_bdry : ℝ},
        let D_s := {x ∈ S | u x < s}
        ContinuousOn v (closure D_s) → ContDiffOn ℝ 2 v D_s →
        (∀ z ∈ frontier D_s, |v z| ≤ M_bdry) →
        (∀ x ∈ D_s, linearizedMongeAmpereDriftOp u 0 v x = f x) →
        eLpNorm f q (volume.restrict D_s) ≠ ⊤ →
        ∀ x ∈ closure D_s, |v x| ≤ M_bdry + C_q * (eLpNorm f q (volume.restrict D_s)).toReal := by
  obtain ⟨C_q, hCq_pos, hup⟩ :=
    linearizedMongeAmpere_interior_lq_upper_bound hn hr₁ hr₁r₂ hlam hlamLam hs1 hq hq_top
  refine ⟨C_q, hCq_pos, ?_⟩
  intro S hSo hSc hball₁ hball₂ u hu_cont hu_cd hu_conv hu_nn hu_fr hdet v f M_bdry D_s
    hv_cont hv_cd hv_fr hf_eq hf_ne x hx
  have hpos := hup hSo hSc hball₁ hball₂ hu_cont hu_cd hu_conv hu_nn hu_fr hdet hv_cont hv_cd
    (fun z hz ↦ (le_abs_self (v z)).trans (hv_fr z hz)) hf_eq hf_ne x hx
  have hneg_norm : eLpNorm (-f) q (volume.restrict D_s) = eLpNorm f q (volume.restrict D_s) :=
    eLpNorm_neg f q (volume.restrict D_s)
  have hneg := hup hSo hSc hball₁ hball₂ hu_cont hu_cd hu_conv hu_nn hu_fr hdet hv_cont.neg
    hv_cd.neg (fun z hz ↦ (neg_le_abs (v z)).trans (hv_fr z hz))
    (fun y hy ↦ by
      rw [linearizedMongeAmpereDriftOp_neg u 0 v y, hf_eq y hy]
      rfl)
    (hneg_norm ▸ hf_ne) x hx
  rw [hneg_norm] at hneg
  simp only [Pi.neg_apply] at hneg
  exact abs_le.mpr ⟨by linarith, hpos⟩

end MainTheorems

end TauCeti.PDE
