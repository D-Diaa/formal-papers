module

public import PaperLib.Analysis.BanachLocalTheory.GaussianTail

import TauCeti.Probability.Distributions.Gaussian.Projection
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Martingale Chaining for Gaussian Blocks and Rademacher Comparison
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal

namespace TauCeti

private lemma abs_units (s : ℤˣ) : |((s : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num

private lemma rpow_one_div_le_iff {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 < q) :
    a ^ (1 / q) ≤ b ↔ a ≤ b ^ q := by
  rw [one_div, ← rpow_le_rpow_iff (rpow_nonneg ha _) hb hq, rpow_inv_rpow ha hq.ne']

/-- Martingale chaining for sign suprema over pairwise orthogonal Gaussian blocks (`q ≥ 1`). -/
theorem martingale_chaining_sup_sign_rpow_le {E X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {M : ℕ} (K : Fin M → Submodule ℝ E) (hK : Pairwise fun i j ↦ K i ⟂ K j)
    (u : E →L[ℝ] X) {q : ℝ} (hq : 1 ≤ q) :
    (∫ x, (Finset.univ.sup' Finset.univ_nonempty fun ε : Fin M → ℤˣ ↦
        ‖∑ r : Fin M, (ε r : ℝ) • u ((K r).starProjection x)‖) ^ q ∂stdGaussian E) ^ (1 / q) ≤
      (∫ x, ‖∑ r : Fin M, u ((K r).starProjection x)‖ ^ q ∂stdGaussian E) ^ (1 / q) +
        (q + 1) * π * ∑ r : Fin M, √((r : ℝ) + 2) * ‖u.comp (K r).subtypeL‖ := by
  have hq0 : 0 < q := by linarith
  cases M with
  | zero => simp [zero_rpow hq0.ne', zero_rpow (inv_ne_zero hq0.ne')]
  | succ m =>
    let μ := Measure.pi fun r : Fin (m + 1) ↦ stdGaussian (K r)
    have hlaw := TauCeti.Probability.map_orthogonalProjectionOnto_stdGaussian_pi K hK
    let ur r := u.comp (K r).subtypeL
    let term (k : ℕ) (ε : Fin (m + 1) → ℤˣ) (w v : ∀ r, K r) : X :=
      ∑ r : Fin (m + 1), if (r : ℕ) < k then (ε r : ℝ) • ur r (w r) else ur r (v r)
    have hint_term k ε w : Integrable (fun v ↦ ‖term k ε w v‖) μ := by
      have h1 : Integrable (term k ε w) μ := integrable_finsetSum univ fun r _ ↦ by
        split_ifs
        · exact ⟨aestronglyMeasurable_const, by simp [HasFiniteIntegral]⟩
        · exact (measurePreserving_eval (fun i ↦ stdGaussian (K i)) r
            ).integrable_comp_of_integrable ⟨(ur r).continuous.aestronglyMeasurable, by
              simpa [rpow_one, HasFiniteIntegral] using
                (integrable_norm_comp_rpow_stdGaussian (ur r) le_rfl).2⟩
      exact ⟨h1.aestronglyMeasurable.norm, by simpa [HasFiniteIntegral] using h1.2⟩
    let F k ε w := ∫ v, ‖term k ε w v‖ ∂μ
    have hF_lip k ε w₁ w₂ : |F k ε w₁ - F k ε w₂| ≤ ∑ r, ‖ur r (w₁ r - w₂ r)‖ := by
      dsimp only [F]
      rw [← integral_sub (hint_term k ε w₁) (hint_term k ε w₂)]
      refine abs_integral_le_integral_abs.trans ((integral_mono
        ((hint_term k ε w₁).sub (hint_term k ε w₂)).abs
        (integrable_const (∑ r, ‖ur r (w₁ r - w₂ r)‖)) fun v ↦
          (abs_norm_sub_norm_le _ _).trans <| by
            simp only [term, ← sum_sub_distrib]
            refine (norm_sum_le _ _).trans (sum_le_sum fun r _ ↦ ?_)
            split_ifs <;> simp [← smul_sub, ← map_sub, norm_smul, abs_units]).trans (by simp))
    have hF_meas k ε : Measurable (F k ε) :=
      (LipschitzWith.of_dist_le_mul (K := ∑ r, ‖ur r‖₊) fun w₁ w₂ ↦ by
        simp only [Real.dist_eq, NNReal.coe_sum, coe_nnNorm, sum_mul]
        exact (hF_lip k ε w₁ w₂).trans (sum_le_sum fun r _ ↦
          ((ur r).le_opNorm _).trans <| by
            gcongr; rw [← dist_eq_norm]; exact dist_le_pi_dist w₁ w₂ r)).continuous.measurable
    let extSign (k : Fin (m + 1)) (ε' : Fin (k.val + 1) → ℤˣ) (r : Fin (m + 1)) : ℤˣ :=
      if h : (r : ℕ) < k.val + 1 then ε' ⟨r.val, h⟩ else 1
    let G k w := max 0 (univ.sup' univ_nonempty fun ε' : Fin (k.val + 1) → ℤˣ ↦
      F (k.val + 1) (extSign k ε') w - F k.val (extSign k ε') w)
    have hG_meas k : Measurable (G k) := by
      simpa [G, Finset.sup'_apply] using measurable_const.max
        (Finset.measurable_sup' univ_nonempty fun ε' _ ↦
          (hF_meas (k.val + 1) (extSign k ε')).sub (hF_meas k.val (extSign k ε')))
    have hG_bound (k : Fin (m + 1)) : Integrable (G k · ^ q) μ ∧
        (∫ w, G k w ^ q ∂μ) ^ (1 / q) ≤ (q + 1) * π * ‖ur k‖ * √((k : ℝ) + 2) := by
      let ν := Measure.pi fun j : Fin m ↦ stdGaussian (K (k.succAbove j))
      let e := MeasurableEquiv.piFinSuccAbove (fun r : Fin (m + 1) ↦ K r) k
      have he := measurePreserving_piFinSuccAbove (fun r : Fin (m + 1) ↦ stdGaussian (K r)) k
      let rest (ε : Fin (m + 1) → ℤˣ) (w' v' : ∀ j : Fin m, K (k.succAbove j)) : X :=
        ∑ j, if (k.succAbove j : ℕ) < k.val then
          (ε (k.succAbove j) : ℝ) • ur (k.succAbove j) (w' j) else ur (k.succAbove j) (v' j)
      have hF_prod j ε w' z : F j ε (k.insertNth z w') =
          ∫ y, ∫ v', ‖term j ε (k.insertNth z w') (k.insertNth y v')‖ ∂ν ∂stdGaussian (K k) :=
        (he.symm.integral_comp' (g := fun v ↦ ‖term j ε (k.insertNth z w') v‖)).symm.trans
          (integral_prod _ (he.symm.integrable_comp_of_integrable (hint_term j ε _)))
      have hF_succ ε w' z : F (k.val + 1) ε (k.insertNth z w') =
          ∫ v', ‖(ε k : ℝ) • ur k z + rest ε w' v'‖ ∂ν := by
        have hlt j : ((k.succAbove j : ℕ) < k.val + 1) ↔ (k.succAbove j : ℕ) < k.val := by
          have : (k.succAbove j : ℕ) ≠ k.val := fun h ↦ k.succAbove_ne j (Fin.ext h); omega
        rw [hF_prod]; simp_rw [term, Fin.sum_univ_succAbove _ k, hlt]; simp [rest]
      have hF_curr ε w' z : F k.val ε (k.insertNth z w') =
          ∫ y, F (k.val + 1) ε (k.insertNth y w') ∂stdGaussian (K k) := by
        rw [hF_prod]; simp_rw [term, Fin.sum_univ_succAbove _ k]
        simp only [lt_self_iff_false, ↓reduceIte, Fin.insertNth_apply_same,
          Fin.insertNth_apply_succAbove, hF_succ]
        rcases Int.units_eq_one_or (ε k) with h | h
        · simp [h, rest]
        · rw [← (⟨measurable_neg, IsGaussian.map_neg_eq_self _ integral_id_stdGaussian⟩ :
            MeasurePreserving (MeasurableEquiv.neg (K k)) _ _).integral_comp'
              (g := fun y : K k ↦ ∫ v', ‖ur k y + rest ε w' v'‖ ∂ν)]
          simp [h, rest]
      set Ck := (q + 1) * π * ‖ur k‖ * √((k : ℝ) + 2)
      have hCk_nn : 0 ≤ Ck := by positivity
      have hlog : log ((univ : Finset (Fin (k.val + 1) → ℤˣ)).card + 1) ≤ (k : ℝ) + 2 := by
        rw [show (univ : Finset (Fin (k.val + 1) → ℤˣ)).card = 2 ^ (k.val + 1) by simp,
          log_le_iff_le_exp (by positivity)]
        have h2 : (2 : ℝ) ^ (k.val + 2) ≤ (exp 1) ^ (k.val + 2) :=
          pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)]) _
        rw [← exp_nat_mul, mul_one] at h2; push_cast at h2 ⊢
        linarith [one_le_pow₀ (a := (2 : ℝ)) (n := k.val + 1) (by norm_num),
          show (2 : ℝ) ^ (k.val + 2) = 2 ^ (k.val + 1) + 2 ^ (k.val + 1) by ring]
      have hslice w' : Integrable (fun z : K k ↦ G k (k.insertNth z w') ^ q) (stdGaussian (K k)) ∧
          ∫ z, G k (k.insertNth z w') ^ q ∂stdGaussian (K k) ≤ Ck ^ q := by
        simp only [G, hF_curr]
        have hsub := integral_max_pos_rpow_le_of_lipschitz (E := K k)
          (s := (univ : Finset (Fin (k.val + 1) → ℤˣ))) univ_nonempty
          (f := fun ε' z ↦ F (k.val + 1) (extSign k ε') (k.insertNth z w')) (K := ‖ur k‖₊)
          (fun ε' _ ↦ LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
            rw [Real.dist_eq, coe_nnNorm, dist_eq_norm]
            refine (hF_lip _ _ _ _).trans ?_
            rw [Fin.sum_univ_succAbove _ k]; simpa using (ur k).le_opNorm (z₁ - z₂)) hq
        refine ⟨hsub.1, (rpow_one_div_le_iff
          (integral_nonneg fun _ ↦ rpow_nonneg (le_max_left 0 _) _) hCk_nn hq0).1
          (hsub.2.trans ?_)⟩
        rw [coe_nnNorm]; dsimp only [Ck]; gcongr
      have hG_nn w : 0 ≤ G k w ^ q := rpow_nonneg (le_max_left 0 _) _
      have hcp := (((hG_meas k).pow_const q).comp e.symm.measurable).stronglyMeasurable
      have hG_ip := (integrable_prod_iff' (μ := stdGaussian (K k)) (ν := ν)
        hcp.aestronglyMeasurable).2 ⟨ae_of_all _ fun w' ↦ by simpa [e] using (hslice w').1,
          (integrable_const (Ck ^ q)).mono' hcp.norm.integral_prod_left'.aestronglyMeasurable
            (ae_of_all _ fun w' ↦ by
              rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
              simpa [e, abs_of_nonneg (hG_nn _)] using (hslice w').2)⟩
      refine ⟨(he.symm.integrable_comp_emb e.symm.measurableEmbedding).1 hG_ip,
        (rpow_one_div_le_iff (integral_nonneg hG_nn) hCk_nn hq0).2 <|
          ((he.symm.integral_comp' (g := (G k · ^ q))).symm.trans
            (integral_prod_symm _ hG_ip)).trans_le <|
          (integral_mono hG_ip.integral_prod_right (integrable_const _)
            fun w' ↦ (hslice w').2).trans (by simp)⟩
    let f (v : ∀ r, K r) := ‖∑ r, ur r (v r)‖
    set m₀ := ∫ v, f v ∂μ
    have hm₀_nn : 0 ≤ m₀ := integral_nonneg fun _ ↦ norm_nonneg _
    let S (w : ∀ r, K r) :=
      univ.sup' univ_nonempty fun ε : Fin (m + 1) → ℤˣ ↦ ‖∑ r, (ε r : ℝ) • ur r (w r)‖
    have hf_le_S w : f w ≤ S w :=
      le_sup'_of_le _ (mem_univ (1 : Fin (m + 1) → ℤˣ)) (by simp [f])
    have hS_nn w : 0 ≤ S w := (norm_nonneg _).trans (hf_le_S w)
    have htele w : S w ≤ m₀ + ∑ k, G k w := by
      refine sup'_le _ _ fun ε _ ↦ ?_
      rw [show ‖∑ r, (ε r : ℝ) • ur r (w r)‖ = F (m + 1) ε w by simp [F, term, Fin.is_le],
        ← sub_add_cancel (F (m + 1) ε w) (F 0 ε w), add_comm,
        ← sum_range_sub (F · ε w) (m + 1), ← Fin.sum_univ_eq_sum_range,
        show F 0 ε w = m₀ by simp [F, term, m₀, f]]
      refine add_le_add le_rfl (sum_le_sum fun k _ ↦ ?_)
      let ε' : Fin (k.val + 1) → ℤˣ := fun i ↦ ε ⟨i.val, lt_of_lt_of_le i.isLt k.isLt⟩
      have hagree {j : ℕ} (hj : j ≤ k.val + 1) : F j ε w = F j (extSign k ε') w :=
        integral_congr_ae <| ae_of_all _ fun v ↦ congrArg (‖·‖) <| sum_congr rfl fun r _ ↦ by
          split_ifs with hr
          · simp [extSign, ε', show r ≤ k from Nat.lt_succ_iff.1 (by omega)]
          · rfl
      rw [hagree le_rfl, hagree (Nat.le_succ _)]
      exact le_max_of_le_right <| le_sup'_of_le _ (mem_univ ε') le_rfl
    have hsum_G := lp_integral_finsetSum_le (s := univ) (f := G) hq
      (fun _ _ _ ↦ le_max_left _ _) (fun k _ ↦ (hG_meas k).aestronglyMeasurable)
      (fun k _ ↦ (hG_bound k).1)
    have hadd_m0 := lp_integral_add_le (f := fun _ ↦ m₀) (g := fun w ↦ ∑ k, G k w) hq
      (fun _ ↦ hm₀_nn) (fun _ ↦ sum_nonneg fun _ _ ↦ le_max_left _ _) aestronglyMeasurable_const
      (aestronglyMeasurable_fun_sum _ fun k _ ↦ (hG_meas k).aestronglyMeasurable)
      (integrable_const _) hsum_G.1
    have huc r : Continuous fun w : ∀ r, K r ↦ ur r (w r) :=
      (ur r).continuous.comp (continuous_apply r)
    have hsup_meas : Measurable (S · ^ q) := by
      simpa [S, Finset.sup'_apply] using (Finset.measurable_sup' univ_nonempty
        fun (ε : Fin (m + 1) → ℤˣ) _ ↦ ((continuous_finsetSum univ fun r _ ↦
          (continuous_const (y := (ε r : ℝ))).smul (huc r)).norm).measurable).pow_const q
    have hsum_meas : Measurable (f · ^ q) :=
      ((continuous_finsetSum _ fun r _ ↦ huc r).norm).measurable.pow_const q
    have hsup_int : Integrable (S · ^ q) μ :=
      hadd_m0.1.mono' hsup_meas.aestronglyMeasurable (ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg (rpow_nonneg (hS_nn w) _)]
        exact rpow_le_rpow (hS_nn w) (htele w) hq0.le)
    have hm₀_le : m₀ ≤ (∫ v, f v ^ q ∂μ) ^ (1 / q) := by
      rcases hm₀_nn.eq_or_lt with h0 | hm0
      · rw [← h0]; positivity
      have hint_q : Integrable (f · ^ q) μ := hsup_int.mono' hsum_meas.aestronglyMeasurable
        (ae_of_all _ fun v ↦ by rw [Real.norm_of_nonneg (by positivity)]; gcongr; exact hf_le_S v)
      have hle : 1 ≤ 1 / q * ((∫ v, f v ^ q ∂μ) / m₀ ^ q) + (1 - 1 / q) := by
        conv_lhs => rw [← div_self hm0.ne', ← integral_div]
        refine (integral_mono ((by simpa [F, term, f] using hint_term 0 1 0 : Integrable f μ
          ).div_const m₀) (((hint_q.div_const _).const_mul _).add (integrable_const _)) fun v ↦ by
            have hnn : 0 ≤ f v / m₀ := div_nonneg (norm_nonneg _) hm0.le
            have hgm := geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ 1 / q)
              (sub_nonneg.2 (div_le_one_of_le₀ hq hq0.le)) (rpow_nonneg hnn q) zero_le_one (by ring)
            rwa [← rpow_mul hnn, mul_one_div_cancel hq0.ne', rpow_one, one_rpow, mul_one, mul_one,
              div_rpow (show 0 ≤ f v from norm_nonneg _) hm0.le] at hgm).trans_eq ?_
        dsimp only [Pi.add_apply]
        simp [integral_add ((hint_q.div_const _).const_mul _) (integrable_const _),
          integral_const_mul, integral_div]
      refine (rpow_le_rpow_iff hm₀_nn (by positivity) hq0).1 ?_
      rw [one_div, rpow_inv_rpow (integral_nonneg fun _ ↦ by positivity) hq0.ne']
      exact (one_le_div (by positivity)).1 (by nlinarith [div_pos zero_lt_one hq0])
    have hmap {g : (∀ r, K r) → ℝ} (hg : Measurable g) :
        ∫ x, g (fun r ↦ (K r).orthogonalProjectionOnto x) ∂stdGaussian E = ∫ w, g w ∂μ := by
      dsimp only [μ]; rw [← hlaw, integral_map (by fun_prop) (hlaw.symm ▸ hg.aestronglyMeasurable)]
    change (∫ x, S (fun r ↦ (K r).orthogonalProjectionOnto x) ^ q ∂stdGaussian E) ^ (1 / q) ≤
      (∫ x, f (fun r ↦ (K r).orthogonalProjectionOnto x) ^ q ∂stdGaussian E) ^ (1 / q) + _
    rw [hmap hsup_meas, hmap hsum_meas]
    refine (rpow_le_rpow (integral_nonneg fun w ↦ rpow_nonneg (hS_nn w) _)
      (integral_mono hsup_int hadd_m0.1 fun w ↦ rpow_le_rpow (hS_nn w) (htele w) hq0.le)
      (by positivity)).trans (hadd_m0.2.trans ?_)
    rw [show (∫ _, m₀ ^ q ∂μ) ^ (1 / q) = m₀ by simp [← rpow_mul hm₀_nn, mul_inv_cancel₀ hq0.ne'],
      mul_sum]
    exact add_le_add hm₀_le (hsum_G.2.trans (sum_le_sum fun k _ ↦
      (hG_bound k).2.trans_eq (by dsimp [ur]; ring)))

/-- Kahane contraction principle for Rademacher `L^q` moments (`q ≥ 1`). -/
theorem rademacher_contraction_rpow_le {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (x : ι → X) {a : ι → ℝ} (ha : ∀ i, |a i| ≤ 1) {q : ℝ} (hq : 1 ≤ q) :
    𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • (a i • x i)‖ ^ q ≤ 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • x i‖ ^ q := by
  let g (s : Finset ι) i := if i ∈ s then a i • x i else x i
  suffices ∀ s, ∑ ε : ι → ℤˣ, ‖∑ i, ε i • g s i‖ ^ q ≤ ∑ ε : ι → ℤˣ, ‖∑ i, ε i • x i‖ ^ q by
    simp_rw [Fintype.expect_eq_sum_div_card]
    exact div_le_div_of_nonneg_right (by simpa [g] using this univ) (Nat.cast_nonneg _)
  intro s; induction s using Finset.induction_on with
  | empty => simp [g]
  | @insert j s hj ih =>
    refine le_trans ?_ ih
    let φ (ε : ι → ℤˣ) := Function.update ε j (-ε j)
    have h2 (f : (ι → ℤˣ) → ℝ) : 2 * ∑ ε, f ε = ∑ ε, (f ε + f (φ ε)) := by
      rw [sum_add_distrib, two_mul]; congr 1
      exact (Equiv.sum_comp (Function.Involutive.toPerm φ fun ε ↦ by
        ext i; by_cases h : i = j <;> simp [φ, h]) f).symm
    suffices 2 * ∑ ε : ι → ℤˣ, ‖∑ i, ε i • g (insert j s) i‖ ^ q ≤
        2 * ∑ ε : ι → ℤˣ, ‖∑ i, ε i • g s i‖ ^ q by linarith
    rw [h2, h2]
    refine sum_le_sum fun ε _ ↦ ?_
    have hsp (t : Finset ι) (ε' : ι → ℤˣ) (h : ∀ i ≠ j, ε' i = ε i)
        (ht : ∀ i ≠ j, i ∈ t ↔ i ∈ s) :
        ∑ i, ε' i • g t i = (∑ i ∈ univ.erase j, ε i • g s i) + ε' j • g t j := by
      rw [← add_sum_erase _ _ (mem_univ j), add_comm]; congr 1
      exact sum_congr rfl fun i hi ↦ by simp [g, h i (mem_erase.1 hi).1, ht i (mem_erase.1 hi).1]
    have hφe i (hi : i ≠ j) : φ ε i = ε i := by simp [φ, hi]
    have hin i (hi : i ≠ j) : i ∈ insert j s ↔ i ∈ s := by simp [hi]
    rw [hsp _ ε (fun _ _ ↦ rfl) hin, hsp _ (φ ε) hφe hin,
      hsp _ ε (fun _ _ ↦ rfl) (fun _ _ ↦ Iff.rfl), hsp _ (φ ε) hφe (fun _ _ ↦ Iff.rfl)]
    simp only [g, mem_insert_self, ↓reduceIte, hj, φ, Function.update_self, Units.neg_smul,
      smul_comm (ε j) (a j), ← sub_eq_add_neg]
    generalize ∑ i ∈ univ.erase j, ε i • g s i = u, ε j • x j = v
    have hbd {c : ℝ} (hc : |c| ≤ 1) : ‖u + c • v‖ ^ q ≤
        (1 + c) / 2 * ‖u + v‖ ^ q + (1 - c) / 2 * ‖u - v‖ ^ q := by
      obtain ⟨_, _⟩ := abs_le.1 hc
      have hα : 0 ≤ (1 + c) / 2 := by linarith
      have hβ : 0 ≤ (1 - c) / 2 := by linarith
      refine (rpow_le_rpow (norm_nonneg _) (by
        rw [show u + c • v = ((1 + c) / 2) • (u + v) + ((1 - c) / 2) • (u - v) by module]
        exact (norm_add_le _ _).trans (by
          simp only [norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]; rfl))
        (by linarith)).trans ((convexOn_rpow hq).2 (norm_nonneg _) (norm_nonneg _) hα hβ (by ring))
    have hneg := hbd (c := -a j) (by simpa using ha j)
    rw [neg_smul, ← sub_eq_add_neg] at hneg
    linarith [hbd (ha j)]

/-- Gaussian-to-Rademacher logarithmic moment comparison (`q ≥ 1`). -/
theorem gaussianMoment_le_sqrt_log_mul_rademacherMoment {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (v : Fin n → X) {q : ℝ} (hq : 1 ≤ q) :
    (∫ g, ‖∑ i : Fin n, g i • v i‖ ^ q ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) ^ (1 / q) ≤
      (q + 1) * π * √(Real.log (2 * (n : ℝ) + 1)) * rademacherMomentKhintchine q v := by
  have hq0 : 0 < q := by linarith
  cases n with
  | zero =>
    simp [rademacherMoment_def_khintchine, zero_rpow hq0.ne', zero_rpow (inv_ne_zero hq0.ne')]
  | succ m =>
    let γ := Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1
    let M (g : Fin (m + 1) → ℝ) := univ.sup' univ_nonempty fun i ↦ |g i|
    have hM_nn g : 0 ≤ M g := le_sup'_of_le _ (mem_univ 0) (abs_nonneg _)
    have hlp {F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hF : Integrable F (stdGaussian _)) :
        Integrable (fun g ↦ F (WithLp.toLp 2 g)) γ ∧
          ∫ g, F (WithLp.toLp 2 g) ∂γ = ∫ x, F x ∂stdGaussian _ := by
      rw [← map_pi_eq_stdGaussian] at hF ⊢
      exact ⟨(integrable_map_measure hF.aestronglyMeasurable (by fun_prop)).1 hF,
        (integral_map (by fun_prop) hF.aestronglyMeasurable).symm⟩
    have hint0 : Integrable (fun g ↦ ‖∑ i, g i • v i‖ ^ q) γ :=
      (hlp (integrable_norm_comp_rpow_stdGaussian
        (∑ i : Fin (m + 1), (EuclideanSpace.proj i).smulRight (v i)) hq)).1.congr
          (ae_of_all _ fun g ↦ by simp [EuclideanSpace.proj])
    have hsign (ε : Fin (m + 1) → ℤˣ) : Integrable (fun g ↦ ‖∑ i, ε i • (g i • v i)‖ ^ q) γ ∧
        ∫ g, ‖∑ i, g i • v i‖ ^ q ∂γ = ∫ g, ‖∑ i, ε i • (g i • v i)‖ ^ q ∂γ := by
      let fi i := if ε i = 1 then MeasurableEquiv.refl ℝ else MeasurableEquiv.neg ℝ
      let e := MeasurableEquiv.piCongrRight fi
      have hmp : MeasurePreserving e γ γ := ⟨e.measurable, by
        change (Measure.pi _).map (fun g i ↦ fi i (g i)) = _
        rw [Measure.pi_map_pi fun i ↦ (fi i).measurable.aemeasurable]
        congr 1; funext i; dsimp [fi]; split_ifs
        · exact Measure.map_id
        · simp⟩
      have hfeq g : ‖∑ i, e g i • v i‖ ^ q = ‖∑ i, ε i • (g i • v i)‖ ^ q :=
        congrArg (‖·‖ ^ q) <| sum_congr rfl fun i _ ↦ by
          change fi i (g i) • v i = _
          rcases Int.units_eq_one_or (ε i) with h | h <;> simp [fi, h]
      exact ⟨(hmp.integrable_comp_of_integrable hint0).congr (ae_of_all _ hfeq),
        (hmp.integral_comp' (g := fun g ↦ ‖∑ i, g i • v i‖ ^ q)).symm.trans
          (integral_congr_ae (ae_of_all _ hfeq))⟩
    let f (p : Fin (m + 1) × ℤˣ) (x : EuclideanSpace ℝ (Fin (m + 1))) := (p.2 : ℝ) * x.ofLp p.1
    have hsub := integral_max_pos_rpow_le_of_lipschitz
      (E := EuclideanSpace ℝ (Fin (m + 1))) (s := univ)
      (univ_nonempty (α := Fin (m + 1) × ℤˣ)) (f := f) (K := 1)
      (fun p _ ↦ LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa [f, Real.dist_eq, dist_eq_norm, ← mul_sub, abs_mul, abs_units] using
          PiLp.norm_apply_le (x - y) p.1) hq
    have hf_mean p : ∫ x, f p x ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) = 0 := by
      have h := (⟨measurable_neg, IsGaussian.map_neg_eq_self _ integral_id_stdGaussian⟩ :
        MeasurePreserving (MeasurableEquiv.neg _) (stdGaussian _) _).integral_comp' (g := f p)
      simp only [MeasurableEquiv.neg_apply, f, PiLp.neg_apply, mul_neg, integral_neg] at h
      linarith
    simp_rw [hf_mean, sub_zero] at hsub
    have hM_eq g : M g ^ q =
        (max 0 (univ.sup' univ_nonempty fun p ↦ f p (WithLp.toLp 2 g))) ^ q :=
      congrArg (· ^ q) <| le_antisymm
        (sup'_le _ _ fun i _ ↦ le_max_of_le_right <| (le_total 0 (g i)).elim
          (fun h ↦ le_sup'_of_le _ (mem_univ (i, 1)) (by simp [f, abs_of_nonneg h]))
          (fun h ↦ le_sup'_of_le _ (mem_univ (i, -1)) (by simp [f, abs_of_nonpos h])))
        (max_le (hM_nn g) (sup'_le _ _ fun p _ ↦
          le_sup'_of_le _ (mem_univ p.1) <| (le_abs_self _).trans_eq
            (by simp [f, abs_mul, abs_units])))
    refine (rpow_one_div_le_iff (integral_nonneg fun _ ↦ by positivity)
      (mul_nonneg (by positivity) (rademacherMoment_nonneg_khintchine _ _)) hq0).2 ?_
    rw [mul_rpow (by positivity) (rademacherMoment_nonneg_khintchine _ _)]
    calc ∫ g, ‖∑ i, g i • v i‖ ^ q ∂γ
        = ∫ g, 𝔼 ε : Fin (m + 1) → ℤˣ, ‖∑ i, ε i • (g i • v i)‖ ^ q ∂γ := by
          simp_rw [Fintype.expect_eq_sum_div_card, integral_div,
            integral_finsetSum _ fun ε _ ↦ (hsign ε).1, ← (hsign _).2, sum_const, card_univ,
            nsmul_eq_mul]
          rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
      _ ≤ ∫ g, M g ^ q * rademacherMomentKhintchine q v ^ q ∂γ :=
          integral_mono (by
            simp_rw [Fintype.expect_eq_sum_div_card]
            exact (integrable_finsetSum _ fun ε _ ↦ (hsign ε).1).div_const _)
            (((hlp hsub.1).1.congr (ae_of_all _ fun g ↦ (hM_eq g).symm)).mul_const _) fun g ↦ by
              rw [rademacherMoment_rpow_khintchine hq0.ne']
              rcases eq_or_lt_of_le (hM_nn g) with h0 | hpos
              · have hg0 i : g i = 0 := abs_eq_zero.1 <|
                  le_antisymm ((le_sup' (|g ·|) (mem_univ i)).trans h0.symm.le) (abs_nonneg _)
                simp [hg0, ← h0, zero_rpow hq0.ne']
              · have hcon := rademacher_contraction_rpow_le (fun i ↦ M g • v i) (a := (g · / M g))
                  (fun i ↦ by
                    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
                    exact le_sup' (|g ·|) (mem_univ i)) hq
                simp only [smul_smul, ← smul_comm (M g), mul_div_cancel₀ _ hpos.ne', ← smul_sum,
                  norm_smul, Real.norm_of_nonneg hpos.le, mul_rpow hpos.le (norm_nonneg _)] at hcon
                simpa [Fintype.expect_eq_sum_div_card, ← mul_sum, mul_div_assoc] using hcon
      _ ≤ _ := by
          rw [integral_mul_const]
          refine mul_le_mul_of_nonneg_right ((rpow_one_div_le_iff
            (integral_nonneg fun _ ↦ rpow_nonneg (hM_nn _) _) (by positivity) hq0).1 ?_)
            (rpow_nonneg (rademacherMoment_nonneg_khintchine _ _) _)
          rw [integral_congr_ae (ae_of_all _ hM_eq), (hlp hsub.1).2]
          simpa [mul_comm] using hsub.2

end TauCeti

end
