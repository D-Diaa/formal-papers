module

public import PaperLib.Probability.RandomAssignment.Wastlund.ExplorationLimit

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Cavity Endpoint and Edge-Pair Moment Limits

This module derives from `tendsto_gameL_survival` the joint survival limit for the decoupled
left/right bounding games around an edge (`tendsto_edge_pair_game_survival`), the cavity endpoint
limit (`tendsto_cavityL_endpoint`), and the edge-pair `(d + 1)`-th moment convergence to the
truncated cavity entropy (`tendsto_edge_pair_rpow_add_one`).
-/

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped ENNReal

namespace ProbabilityTheory

public section

/-! ### Edge-pair survival, cavity endpoint, and edge-moment limits -/

/-- Joint survival convergence for the decoupled left/right depth-`(k + 1)` bounding games around
an edge `(i, j)`. -/
theorem tendsto_edge_pair_game_survival {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, 1 ≤ n → ∀ (i j : Fin n) (upper : Bool),
      ∀ s ∈ Icc (-lam) lam, ∀ t ∈ Icc (-lam) lam,
        |(weibullMatrixMeasure d n).real
            {X | s ≤ gameL upper lam (k + 1) Finset.univ (Finset.univ.erase j) (rescaledW d n X) i ∧
                 t ≤ gameL upper lam (k + 1) Finset.univ (Finset.univ.erase i)
                   (fun b a ↦ rescaledW d n X a b) j} -
          cavityIter upper d lam (k + 1) s * cavityIter upper d lam (k + 1) t| < ε := by
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  set M : ℝ := (2 * lam) ^ d
  have hM_nn : 0 ≤ M := rpow_nonneg (by linarith) d
  set δ : ℝ := (ε / 2) ^ 2 / (6 * (M ^ 2 + 1))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨N₁, hN₁⟩ := tendsto_gameL_survival hd hlam k 1 hδ_pos
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((3 * (M ^ 2 + 1)) / ((ε / 2) ^ 2 / 2))
  refine ⟨max (max N₁ N₂) 1, fun n hn hn1 i j upper s hs t ht ↦ ?_⟩
  have hnN₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hnN₂ : (N₂ : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let _ : IsProbabilityMeasure (weibullRowMeasure d n) :=
    isProbabilityMeasure_weibullRowMeasure hd_pos n
  let _ : IsProbabilityMeasure (weibullMatrixMeasure d n) :=
    isProbabilityMeasure_weibullMatrixMeasure hd_pos n
  have hmp_t := measurePreserving_transpose_weibullMatrixMeasure hd_pos n
  set P := weibullMatrixMeasure d n
  set Ai : Finset (Fin n) := Finset.univ.erase i
  set Bj : Finset (Fin n) := Finset.univ.erase j
  have hAi_card : n ≤ Ai.card + 1 := by
    have := Finset.card_erase_add_one (Finset.mem_univ i)
    rw [Finset.card_univ, Fintype.card_fin] at this
    dsimp only [Ai]; omega
  have hBj_card : n ≤ Bj.card + 1 := by
    have := Finset.card_erase_add_one (Finset.mem_univ j)
    rw [Finset.card_univ, Fintype.card_fin] at this
    dsimp only [Bj]; omega
  set E : Set (Fin n → Fin n → ℝ) :=
    {X | s ≤ gameL upper lam (k + 1) Finset.univ Bj (rescaledW d n X) i ∧
         t ≤ gameL upper lam (k + 1) Finset.univ Ai (fun b a ↦ rescaledW d n X a b) j}
  have hE_meas : MeasurableSet E :=
    (measurableSet_le measurable_const
      (measurable_gameL_rescaled upper (k + 1) Finset.univ Bj i)).inter
    (measurableSet_le measurable_const
      (measurable_gameL_rescaled_transpose upper (k + 1) Finset.univ Ai j))
  -- Peel row `i` (off `j`) and column `j` (off `i`) simultaneously.
  set EL : (Fin n → Fin n → ℝ) → ℝ := fun X ↦
    exp (- (1 / (n : ℝ)) * ∑ j' ∈ Bj, (max (s + gameL (!upper) lam k Bj Ai
      (fun b a ↦ rescaledW d n X a b) j') 0) ^ d)
  set ER : (Fin n → Fin n → ℝ) → ℝ := fun X ↦
    exp (- (1 / (n : ℝ)) * ∑ i' ∈ Ai, (max (t + gameL (!upper) lam k Ai Bj
      (rescaledW d n X) i') 0) ^ d)
  have hPE_eq : P.real E = ∫ X, EL X * ER X ∂P := by
    rw [measureReal_weibullMatrixMeasure_peel_rowCol hd_pos n i j hE_meas]
    refine integral_congr_ae (ae_of_all _ fun X ↦ ?_)
    set SL : Set (Fin n → ℝ) := {r | ∀ j' ∈ Bj, s + gameL (!upper) lam k Bj Ai
      (fun b a ↦ rescaledW d n X a b) j' ≤ (n : ℝ) ^ (1 / d) * r j'}
    set SR : Set (Fin n → ℝ) := {c | ∀ i' ∈ Ai, t + gameL (!upper) lam k Ai Bj
      (rescaledW d n X) i' ≤ (n : ℝ) ^ (1 / d) * c i'}
    have hset : {q : (Fin n → ℝ) × (Fin n → ℝ) | updateRowCol X i j q.1 q.2 ∈ E} = SL ×ˢ SR := by
      ext ⟨r, c⟩
      simp only [Set.mem_ofPred_eq, Set.mem_prod, E, SL, SR, gameL_succ, le_finsetMinWith_iff,
        hs.2, ht.2, true_and]
      have hcongrL : ∀ j' ∈ Bj, gameL (!upper) lam k Bj Ai
          (fun b a ↦ rescaledW d n (updateRowCol X i j r c) a b) j' =
          gameL (!upper) lam k Bj Ai (fun b a ↦ rescaledW d n X a b) j' := fun j' hj' ↦
        gameL_congr_weights_both (!upper) lam k Bj Ai j' fun b hb a ha ↦ by
          have hb' : b ≠ j := by
            rcases Finset.mem_insert.mp hb with rfl | hb2
            · exact (Finset.mem_erase.mp hj').1
            · exact (Finset.mem_erase.mp hb2).1
          have ha' : a ≠ i := (Finset.mem_erase.mp ha).1
          simp only [rescaledW_apply, updateRowCol_apply, ha', hb', false_and, and_false,
            ↓reduceIte]
      have hcongrR : ∀ i' ∈ Ai, gameL (!upper) lam k Ai Bj
          (rescaledW d n (updateRowCol X i j r c)) i' =
          gameL (!upper) lam k Ai Bj (rescaledW d n X) i' := fun i' hi' ↦
        gameL_congr_weights_both (!upper) lam k Ai Bj i' fun a ha b hb ↦ by
          have ha' : a ≠ i := by
            rcases Finset.mem_insert.mp ha with rfl | ha2
            · exact (Finset.mem_erase.mp hi').1
            · exact (Finset.mem_erase.mp ha2).1
          have hb' : b ≠ j := (Finset.mem_erase.mp hb).1
          simp only [rescaledW_apply, updateRowCol_apply, ha', hb', false_and, and_false,
            ↓reduceIte]
      have hrow : ∀ (r c : Fin n → ℝ) (j' : Fin n), j' ∈ Bj → updateRowCol X i j r c i j' = r j' :=
        fun r c j' hj' ↦ by
          have hjne : j' ≠ j := (Finset.mem_erase.mp hj').1
          simp [updateRowCol_apply, hjne]
      have hcol : ∀ (r c : Fin n → ℝ) (i' : Fin n), i' ∈ Ai → updateRowCol X i j r c i' j = c i' :=
        fun r c i' hi' ↦ by
          have hine : i' ≠ i := (Finset.mem_erase.mp hi').1
          simp [updateRowCol_apply, hine]
      constructor
      · rintro ⟨hL, hR⟩
        refine ⟨fun j' hj' ↦ ?_, fun i' hi' ↦ ?_⟩
        · have h := hL j' hj'
          rw [hcongrL j' hj', rescaledW_apply, hrow _ _ _ hj', le_sub_iff_add_le] at h
          exact h
        · have h := hR i' hi'
          rw [hcongrR i' hi', rescaledW_apply, hcol _ _ _ hi', le_sub_iff_add_le] at h
          exact h
      · rintro ⟨hL, hR⟩
        refine ⟨fun j' hj' ↦ ?_, fun i' hi' ↦ ?_⟩
        · rw [hcongrL j' hj', rescaledW_apply, hrow _ _ _ hj', le_sub_iff_add_le]
          exact hL j' hj'
        · rw [hcongrR i' hi', rescaledW_apply, hcol _ _ _ hi', le_sub_iff_add_le]
          exact hR i' hi'
    dsimp only
    rw [hset, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def]
    exact congrArg₂ (· * ·)
      (weibullRowMeasure_real_rescaled_forall_ge hd_pos hn1 Bj _)
      (weibullRowMeasure_real_rescaled_forall_ge hd_pos hn1 Ai _)
  -- Bound `∫ |EL - cL|` and `∫ |ER - cR|` each by `< ε / 2`.
  have hsqrt_lt : Real.sqrt (M ^ 2 * (3 * δ + (2 * (1 : ℝ) + 1) / (n : ℝ))) < ε / 2 := by
    have hterm1 : M ^ 2 * (3 * δ) < (ε / 2) ^ 2 / 2 := by
      have hlt : M ^ 2 < M ^ 2 + 1 := by linarith
      calc M ^ 2 * (3 * δ) < (M ^ 2 + 1) * (3 * δ) :=
            mul_lt_mul_of_pos_right hlt (by positivity)
        _ = (ε / 2) ^ 2 / 2 := by
            dsimp only [δ]
            have hne : M ^ 2 + 1 ≠ 0 := by positivity
            field_simp
            ring
    have hterm2 : M ^ 2 * ((2 * (1 : ℝ) + 1) / (n : ℝ)) < (ε / 2) ^ 2 / 2 := by
      have hgt : 3 * (M ^ 2 + 1) / ((ε / 2) ^ 2 / 2) < (n : ℝ) := hN₂.trans_le hnN₂
      have hdiv : 3 * (M ^ 2 + 1) / (n : ℝ) < (ε / 2) ^ 2 / 2 := by
        rw [div_lt_iff₀ hn_pos]
        have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (ε / 2) ^ 2 / 2)).mp hgt
        linarith
      have hle : M ^ 2 * ((2 * (1 : ℝ) + 1) / (n : ℝ)) ≤ 3 * (M ^ 2 + 1) / (n : ℝ) := by
        have hr : M ^ 2 * ((2 * (1 : ℝ) + 1) / (n : ℝ)) = 3 * M ^ 2 / (n : ℝ) := by ring
        rw [hr]; gcongr; linarith
      exact hle.trans_lt hdiv
    calc Real.sqrt (M ^ 2 * (3 * δ + (2 * (1 : ℝ) + 1) / (n : ℝ)))
        < Real.sqrt ((ε / 2) ^ 2) := Real.sqrt_lt_sqrt (by positivity) (by linarith)
      _ = ε / 2 := Real.sqrt_sq (by linarith)
  have htrans1 : ∀ (U V : Finset (Fin n)) (v : Fin n) (u : ℝ),
      P.real {X | u ≤ gameL (!upper) lam k U V (fun b a ↦ rescaledW d n X a b) v} =
      P.real {X | u ≤ gameL (!upper) lam k U V (rescaledW d n X) v} := fun U V v u ↦ by
    have hpre : (fun X a b ↦ X b a) ⁻¹' {X | u ≤ gameL (!upper) lam k U V (rescaledW d n X) v} =
        {X | u ≤ gameL (!upper) lam k U V (fun b a ↦ rescaledW d n X a b) v} := by
      ext X; simp only [Set.mem_preimage, Set.mem_ofPred_eq, rescaledW_transpose]
    rw [← hpre, measureReal_def, hmp_t.measure_preimage
      (measurableSet_le measurable_const
        (measurable_gameL_rescaled (!upper) k U V v)).nullMeasurableSet,
      ← measureReal_def]
  have htrans2 : ∀ (U V : Finset (Fin n)) (v₁ v₂ : Fin n) (u₁ u₂ : ℝ),
      P.real {X | u₁ ≤ gameL (!upper) lam k U V (fun b a ↦ rescaledW d n X a b) v₁ ∧
          u₂ ≤ gameL (!upper) lam k U V (fun b a ↦ rescaledW d n X a b) v₂} =
      P.real {X | u₁ ≤ gameL (!upper) lam k U V (rescaledW d n X) v₁ ∧
          u₂ ≤ gameL (!upper) lam k U V (rescaledW d n X) v₂} := fun U V v₁ v₂ u₁ u₂ ↦ by
    have hmeas2 : MeasurableSet {X : Fin n → Fin n → ℝ |
        u₁ ≤ gameL (!upper) lam k U V (rescaledW d n X) v₁ ∧
        u₂ ≤ gameL (!upper) lam k U V (rescaledW d n X) v₂} :=
      (measurableSet_le measurable_const (measurable_gameL_rescaled (!upper) k U V v₁)).inter
        (measurableSet_le measurable_const (measurable_gameL_rescaled (!upper) k U V v₂))
    have hpre : (fun X a b ↦ X b a) ⁻¹' {X | u₁ ≤ gameL (!upper) lam k U V (rescaledW d n X) v₁ ∧
          u₂ ≤ gameL (!upper) lam k U V (rescaledW d n X) v₂} =
        {X | u₁ ≤ gameL (!upper) lam k U V (fun b a ↦ rescaledW d n X a b) v₁ ∧
          u₂ ≤ gameL (!upper) lam k U V (fun b a ↦ rescaledW d n X a b) v₂} := by
      ext X; simp only [Set.mem_preimage, Set.mem_ofPred_eq, rescaledW_transpose]
    rw [← hpre, measureReal_def, hmp_t.measure_preimage hmeas2.nullMeasurableSet, ← measureReal_def]
  have hEL_lt : ∫ X, |EL X - cavityIter upper d lam (k + 1) s| ∂P < ε / 2 := by
    have hIH := hN₁ n hnN₁ hn1 Bj Ai hBj_card hAi_card (!upper)
    refine (integral_abs_exp_neg_avg_sub_le hd hlam hn1 k 1 hδ_pos.le Ai Bj hBj_card upper hs
      (fun j' hj' u hu ↦ by rw [htrans1]; exact (hIH.1 j' hj' u hu).le)
      (fun j₁ hj₁ j₂ hj₂ hne u₁ hu₁ u₂ hu₂ ↦ by
        rw [htrans2]; exact (hIH.2 j₁ hj₁ j₂ hj₂ hne u₁ hu₁ u₂ hu₂).le)).trans_lt ?_
    simpa only [Nat.cast_one] using hsqrt_lt
  have hER_lt : ∫ X, |ER X - cavityIter upper d lam (k + 1) t| ∂P < ε / 2 := by
    have hIH := hN₁ n hnN₁ hn1 Ai Bj hAi_card hBj_card (!upper)
    -- Use transpose invariance so `ER (Xᵀ)` fits `integral_abs_exp_neg_avg_sub_le`.
    have hER_eq : ∫ X, |ER X - cavityIter upper d lam (k + 1) t| ∂P =
        ∫ X, |exp (- (1 / (n : ℝ)) * ∑ i' ∈ Ai, (max (t + gameL (!upper) lam k Ai Bj
          (fun b a ↦ rescaledW d n X a b) i') 0) ^ d) -
          cavityIter upper d lam (k + 1) t| ∂P := by
      have hmeas_f : Measurable (fun X : Fin n → Fin n → ℝ ↦
          |ER X - cavityIter upper d lam (k + 1) t|) :=
        continuous_abs.measurable.comp
          (((measurable_const.mul (Finset.measurable_sum Ai fun i' _ ↦
            ((measurable_const.add (measurable_gameL_rescaled (!upper) k Ai Bj i')).max
              measurable_const).pow_const d)).exp).sub measurable_const)
      conv_lhs =>
        rw [← hmp_t.map_eq, integral_map hmp_t.measurable.aemeasurable hmeas_f.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun X ↦ ?_)
      dsimp only [ER]
      simp only [rescaledW_transpose]
    rw [hER_eq]
    refine (integral_abs_exp_neg_avg_sub_le hd hlam hn1 k 1 hδ_pos.le Bj Ai hAi_card upper ht
      (fun i' hi' u hu ↦ by rw [htrans1]; exact (hIH.1 i' hi' u hu).le)
      (fun i₁ hi₁ i₂ hi₂ hne u₁ hu₁ u₂ hu₂ ↦ by
        rw [htrans2]; exact (hIH.2 i₁ hi₁ i₂ hi₂ hne u₁ hu₁ u₂ hu₂).le)).trans_lt ?_
    simpa only [Nat.cast_one] using hsqrt_lt
  -- Combine `EL * ER` bound.
  set cL := cavityIter upper d lam (k + 1) s
  set cR := cavityIter upper d lam (k + 1) t
  have hcL_mem := cavityIter_mem_Icc upper d lam (k + 1) s
  have hELR_mem : ∀ X, EL X ∈ Icc 0 1 ∧ ER X ∈ Icc 0 1 := fun X ↦
    ⟨⟨(exp_pos _).le, exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by positivity))
        (Finset.sum_nonneg fun _ _ ↦ rpow_nonneg (le_max_right _ _) _))⟩,
     ⟨(exp_pos _).le, exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by positivity))
        (Finset.sum_nonneg fun _ _ ↦ rpow_nonneg (le_max_right _ _) _))⟩⟩
  have hEL_meas : Measurable EL := (measurable_const.mul (Finset.measurable_sum Bj fun j' _ ↦
    ((measurable_const.add (measurable_gameL_rescaled_transpose (!upper) k Bj Ai j')).max
      measurable_const).pow_const d)).exp
  have hER_meas : Measurable ER := (measurable_const.mul (Finset.measurable_sum Ai fun i' _ ↦
    ((measurable_const.add (measurable_gameL_rescaled (!upper) k Ai Bj i')).max
      measurable_const).pow_const d)).exp
  have hEL_int : Integrable EL P := (integrable_const (1 : ℝ)).mono' hEL_meas.aestronglyMeasurable
    (ae_of_all _ fun X ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hELR_mem X).1.1]; exact (hELR_mem X).1.2)
  have hER_int : Integrable ER P := (integrable_const (1 : ℝ)).mono' hER_meas.aestronglyMeasurable
    (ae_of_all _ fun X ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hELR_mem X).2.1]; exact (hELR_mem X).2.2)
  have hELR_int : Integrable (fun X ↦ EL X * ER X) P :=
    (integrable_const (1 : ℝ)).mono' (hEL_meas.mul hER_meas).aestronglyMeasurable
      (ae_of_all _ fun X ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hELR_mem X).1.1 (hELR_mem X).2.1)]
        exact (mul_le_of_le_one_left (hELR_mem X).2.1 (hELR_mem X).1.2).trans (hELR_mem X).2.2)
  rw [hPE_eq]
  have hcLR : cL * cR = ∫ _X, cL * cR ∂P := by simp
  conv_lhs => rw [hcLR, ← integral_sub hELR_int (integrable_const _)]
  have hpt : ∀ X, |EL X * ER X - cL * cR| ≤ |EL X - cL| + |ER X - cR| := fun X ↦ by
    have hid : EL X * ER X - cL * cR = (EL X - cL) * ER X + cL * (ER X - cR) := by ring
    rw [hid]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hELR_mem X).2.1, abs_of_nonneg hcL_mem.1]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (hELR_mem X).2.2)
      (mul_le_of_le_one_left (abs_nonneg _) hcL_mem.2)
  calc |∫ X, (EL X * ER X - cL * cR) ∂P|
      ≤ ∫ X, |EL X * ER X - cL * cR| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ X, (|EL X - cL| + |ER X - cR|) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          ((hEL_int.sub (integrable_const _)).abs.add (hER_int.sub (integrable_const _)).abs)
          (ae_of_all _ hpt)
    _ = ∫ X, |EL X - cL| ∂P + ∫ X, |ER X - cR| ∂P :=
        integral_add (hEL_int.sub (integrable_const _)).abs (hER_int.sub (integrable_const _)).abs
    _ < ε / 2 + ε / 2 := add_lt_add hEL_lt hER_lt
    _ = ε := by ring

/-- **Cavity endpoint convergence**: `P_n(lam ≤ cavityL lam univ univ W_n i)` converges to `f lam`
uniformly over `i : Fin n`. -/
theorem tendsto_cavityL_endpoint {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    {f : ℝ → ℝ} (hf : IsTruncatedCavitySolution d lam f) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, 1 ≤ n → ∀ i : Fin n,
      |(weibullMatrixMeasure d n).real
          {X | lam ≤ cavityL lam Finset.univ Finset.univ (rescaledW d n X) i} - f lam| < ε := by
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  have hlam_mem : lam ∈ Icc (-lam) lam := ⟨by linarith, le_rfl⟩
  have hlam_ioc : lam ∈ Ioc (-lam) lam := ⟨by linarith, le_rfl⟩
  have hlo := tendsto_cavityLowerIter_of_isTruncatedCavitySolution hd hlam hf hlam_mem
  have hhi := tendsto_cavityUpperIter_of_isTruncatedCavitySolution hd hlam hf hlam_mem
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hlo (ε / 2) (by positivity)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hhi (ε / 2) (by positivity)
  set K := max K₁ K₂
  have haK : |cavityLowerIter d lam K lam - f lam| < ε / 2 := by
    simpa only [Real.dist_eq] using hK₁ K (le_max_left _ _)
  have hbK : |cavityUpperIter d lam K lam - f lam| < ε / 2 := by
    simpa only [Real.dist_eq] using hK₂ K (le_max_right _ _)
  obtain ⟨N, hN⟩ := tendsto_gameL_survival hd hlam K 0 (by positivity : 0 < ε / 2)
  refine ⟨max N 1, fun n hn hn1 i ↦ ?_⟩
  let _ : IsProbabilityMeasure (weibullMatrixMeasure d n) :=
    isProbabilityMeasure_weibullMatrixMeasure hd_pos n
  have hcard : n ≤ (Finset.univ : Finset (Fin n)).card + 0 := by simp
  have hlo_n := (hN n ((le_max_left _ _).trans hn) hn1 Finset.univ Finset.univ hcard hcard false).1
    i (Finset.mem_univ i) lam hlam_ioc
  have hhi_n := (hN n ((le_max_left _ _).trans hn) hn1 Finset.univ Finset.univ hcard hcard true).1
    i (Finset.mem_univ i) lam hlam_ioc
  have hs_lo : (weibullMatrixMeasure d n).real
      {X | lam ≤ lowerGameL lam K Finset.univ Finset.univ (rescaledW d n X) i} ≤
      (weibullMatrixMeasure d n).real
        {X | lam ≤ cavityL lam Finset.univ Finset.univ (rescaledW d n X) i} := by
    rw [measureReal_def, measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_nonneg_rescaledW hd_pos n] with X hX hle
    exact hle.trans (gameL_sandwich_cavityL hlam.le K Finset.univ Finset.univ hX
      (Finset.mem_univ i)).1
  have hs_hi : (weibullMatrixMeasure d n).real
      {X | lam ≤ cavityL lam Finset.univ Finset.univ (rescaledW d n X) i} ≤
      (weibullMatrixMeasure d n).real
        {X | lam ≤ upperGameL lam K Finset.univ Finset.univ (rescaledW d n X) i} := by
    rw [measureReal_def, measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_nonneg_rescaledW hd_pos n] with X hX hle
    exact hle.trans (gameL_sandwich_cavityL hlam.le K Finset.univ Finset.univ hX
      (Finset.mem_univ i)).2
  simp only [gameL_false, gameL_true, cavityIter_false, cavityIter_true] at hlo_n hhi_n
  rw [abs_lt] at haK hbK hlo_n hhi_n ⊢
  constructor <;> linarith

/-- **Edge-pair `(d + 1)`-th moment convergence**: for every `d ≥ 1`, `lam > 0`, and solution
`f` of `IsTruncatedCavitySolution d lam f`, `(d / (d + 1)) * E[(max (X_e + Y_e) 0) ^ (d + 1)]`
converges uniformly over `(i, j)` to `truncatedCavityEntropy d lam f`. -/
theorem tendsto_edge_pair_rpow_add_one {d lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    {f : ℝ → ℝ} (hf : IsTruncatedCavitySolution d lam f) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, 1 ≤ n → ∀ i j : Fin n,
      |(d / (d + 1)) * ∫ X,
          (max (cavityL lam Finset.univ Finset.univ
                  (omitEdge (rescaledW d n X) i j (2 * lam + 1)) i +
                cavityR lam (Finset.univ.erase i) Finset.univ (rescaledW d n X) j) 0) ^ (d + 1)
          ∂weibullMatrixMeasure d n -
        truncatedCavityEntropy d lam f| < ε := by
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  have hd1_pos : 0 < d + 1 := by linarith
  have hlo := tendsto_double_integral_cavityLowerIter hd hlam hf
  have hhi := tendsto_double_integral_cavityUpperIter hd hlam hf
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hlo (ε / 2) (by positivity)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hhi (ε / 2) (by positivity)
  set K := max K₁ K₂
  have hIa : |(d * ∫ s in Icc (-lam) lam, ∫ t in Icc (-lam) lam,
      cavityKernel d (s + t) * cavityLowerIter d lam (K + 1) s *
        cavityLowerIter d lam (K + 1) t) - truncatedCavityEntropy d lam f| < ε / 2 := by
    simpa only [Real.dist_eq] using hK₁ (K + 1) ((le_max_left _ _).trans (Nat.le_succ _))
  have hIb : |(d * ∫ s in Icc (-lam) lam, ∫ t in Icc (-lam) lam,
      cavityKernel d (s + t) * cavityUpperIter d lam (K + 1) s *
        cavityUpperIter d lam (K + 1) t) - truncatedCavityEntropy d lam f| < ε / 2 := by
    simpa only [Real.dist_eq] using hK₂ (K + 1) ((le_max_right _ _).trans (Nat.le_succ _))
  set C_ker : ℝ := d * (2 * lam) * (2 * lam) ^ d + 1
  have hC_pos : 0 < C_ker := by positivity
  set δ : ℝ := (ε / 4) / C_ker
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨N₁, hN₁⟩ := tendsto_edge_pair_game_survival hd hlam K hδ_pos
  set B_val : ℝ := (d / (d + 1)) * (2 * lam) ^ (d + 1) + 1
  have hB_pos : 0 < B_val := by positivity
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (B_val * (reachConst d lam (K + 1) + 1) / (ε / 4))
  refine ⟨max (max N₁ N₂) 1, fun n hn hn1 i j ↦ ?_⟩
  have hnN₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hnN₂ : (N₂ : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let _ : IsProbabilityMeasure (weibullMatrixMeasure d n) :=
    isProbabilityMeasure_weibullMatrixMeasure hd_pos n
  set P := weibullMatrixMeasure d n
  set Xe : (Fin n → Fin n → ℝ) → ℝ := fun X ↦
    cavityL lam Finset.univ Finset.univ (omitEdge (rescaledW d n X) i j (2 * lam + 1)) i
  set Ye : (Fin n → Fin n → ℝ) → ℝ := fun X ↦
    cavityR lam (Finset.univ.erase i) Finset.univ (rescaledW d n X) j
  set gL : Bool → (Fin n → Fin n → ℝ) → ℝ := fun upper X ↦
    gameL upper lam (K + 1) Finset.univ (Finset.univ.erase j) (rescaledW d n X) i
  set gR : Bool → (Fin n → Fin n → ℝ) → ℝ := fun upper X ↦
    gameL upper lam (K + 1) Finset.univ (Finset.univ.erase i) (fun b a ↦ rescaledW d n X a b) j
  -- Helper: evaluate `(d / (d + 1)) * E[(max (gL upper + gR upper) 0)^(d + 1)]` within `ε / 4`.
  have hgame_approx : ∀ upper : Bool,
      |((d / (d + 1)) * ∫ X, (max (gL upper X + gR upper X) 0) ^ (d + 1) ∂P) -
        (d * ∫ s in Icc (-lam) lam, ∫ t in Icc (-lam) lam,
          cavityKernel d (s + t) * cavityIter upper d lam (K + 1) s *
            cavityIter upper d lam (K + 1) t)| < ε / 4 := fun upper ↦ by
    have hGL_meas : Measurable (gL upper) :=
      measurable_gameL_rescaled upper (K + 1) Finset.univ (Finset.univ.erase j) i
    have hGR_meas : Measurable (gR upper) :=
      measurable_gameL_rescaled_transpose upper (K + 1) Finset.univ (Finset.univ.erase i) j
    have hGL_range : ∀ᵐ X ∂P, gL upper X ∈ Icc (-lam) lam :=
      (ae_nonneg_rescaledW hd_pos n).mono fun X hX ↦
        gameL_mem_Icc_both hlam.le upper (K + 1) Finset.univ (Finset.univ.erase j) hX i
    have hGR_range : ∀ᵐ X ∂P, gR upper X ∈ Icc (-lam) lam :=
      (ae_nonneg_rescaledW hd_pos n).mono fun X hX ↦
        gameL_mem_Icc_both hlam.le upper (K + 1) Finset.univ (Finset.univ.erase i)
          (fun a b ↦ hX b a) j
    rw [integral_rpow_add_one_max_eq_double_setIntegral hd hlam hGL_meas hGR_meas
      hGL_range hGR_range]
    set g : ℝ → ℝ := cavityIter upper d lam (K + 1)
    set p : ℝ → ℝ → ℝ := fun s t ↦ P.real {X | s ≤ gL upper X ∧ t ≤ gR upper X}
    have hp_diff : ∀ s ∈ Icc (-lam) lam, ∀ t ∈ Icc (-lam) lam,
        |p s t - g s * g t| < δ := fun s hs t ht ↦ hN₁ n hnN₁ hn1 i j upper s hs t ht
    -- Bound the difference of double integrals by `d * δ * ∫∫ cavityKernel d (s + t)`.
    have hK_bound : ∀ s ∈ Icc (-lam) lam,
        ∫ t in Icc (-lam) lam, cavityKernel d (s + t) ≤ (2 * lam) ^ d := fun s hs ↦ by
      rw [setIntegral_cavityKernel_add_Icc hd hs]
      exact rpow_le_rpow (le_max_right _ _) (max_le (by linarith [hs.2]) (by linarith)) hd_pos.le
    have hK_int : ∀ s ∈ Icc (-lam) lam,
        IntegrableOn (fun t ↦ cavityKernel d (s + t)) (Icc (-lam) lam) volume := fun s hs ↦
      ((continuousOn_const (c := d * (2 * lam) ^ (d - 1))).integrableOn_Icc (μ := volume)).mono'
        ((measurable_cavityKernel d).comp (measurable_const.add measurable_id)).aestronglyMeasurable
        (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          rw [Real.norm_eq_abs, abs_of_nonneg (cavityKernel_nonneg hd _)]
          exact cavityKernel_le_bound hd (by linarith) (by linarith [hs.2, ht.2]))
    have hinner_diff : ∀ s ∈ Icc (-lam) lam,
        |(∫ t in Icc (-lam) lam, cavityKernel d (s + t) * p s t) -
         (∫ t in Icc (-lam) lam, cavityKernel d (s + t) * g s * g t)| ≤
        δ * (2 * lam) ^ d := fun s hs ↦ by
      have hp_int : IntegrableOn (fun t ↦ cavityKernel d (s + t) * p s t)
          (Icc (-lam) lam) volume := by
        have hanti : Antitone (fun t ↦ p s t) :=
          fun a b hab ↦ measureReal_mono fun X ⟨h1, h2⟩ ↦ ⟨h1, hab.trans h2⟩
        refine (hK_int s hs).mono'
          ((hK_int s hs).aestronglyMeasurable.mul hanti.measurable.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
        rw [Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (cavityKernel_nonneg hd _) measureReal_nonneg)]
        exact mul_le_of_le_one_right (cavityKernel_nonneg hd _) measureReal_le_one
      have hg_int : IntegrableOn (fun t ↦ cavityKernel d (s + t) * g s * g t)
          (Icc (-lam) lam) volume := by
        have hgs := cavityIter_mem_Icc upper d lam (K + 1) s
        refine (hK_int s hs).mono'
          (((hK_int s hs).aestronglyMeasurable.mul aestronglyMeasurable_const).mul
            (cavityIter_aestronglyMeasurable hd hlam.le upper (K + 1))) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
        have hgt := cavityIter_mem_Icc upper d lam (K + 1) t
        rw [Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (mul_nonneg (cavityKernel_nonneg hd _) hgs.1) hgt.1)]
        calc cavityKernel d (s + t) * g s * g t
            ≤ cavityKernel d (s + t) * g s :=
              mul_le_of_le_one_right (mul_nonneg (cavityKernel_nonneg hd _) hgs.1) hgt.2
          _ ≤ cavityKernel d (s + t) :=
              mul_le_of_le_one_right (cavityKernel_nonneg hd _) hgs.2
      rw [← integral_sub hp_int hg_int]
      calc |∫ t in Icc (-lam) lam, (cavityKernel d (s + t) * p s t -
              cavityKernel d (s + t) * g s * g t)|
          ≤ ∫ t in Icc (-lam) lam, |cavityKernel d (s + t) * p s t -
              cavityKernel d (s + t) * g s * g t| := abs_integral_le_integral_abs
        _ ≤ ∫ t in Icc (-lam) lam, δ * cavityKernel d (s + t) := by
            refine setIntegral_mono_on (hp_int.sub hg_int).abs ((hK_int s hs).const_mul δ)
              measurableSet_Icc fun t ht ↦ ?_
            have hfac : cavityKernel d (s + t) * p s t - cavityKernel d (s + t) * g s * g t =
                cavityKernel d (s + t) * (p s t - g s * g t) := by ring
            rw [hfac, abs_mul, abs_of_nonneg (cavityKernel_nonneg hd _), mul_comm]
            exact mul_le_mul_of_nonneg_right (hp_diff s hs t ht).le (cavityKernel_nonneg hd _)
        _ = δ * ∫ t in Icc (-lam) lam, cavityKernel d (s + t) := integral_const_mul _ _
        _ ≤ δ * (2 * lam) ^ d := mul_le_mul_of_nonneg_left (hK_bound s hs) hδ_pos.le
    -- Integrate over `s ∈ [-λ, λ]` (length `2 * lam`).
    have houter_p : IntegrableOn (fun s ↦ ∫ t in Icc (-lam) lam, cavityKernel d (s + t) * p s t)
        (Icc (-lam) lam) volume := by
      have hjoint : Measurable (fun q : ℝ × ℝ ↦ cavityKernel d (q.1 + q.2) * p q.1 q.2) := by
        have hp_meas : Measurable (fun q : ℝ × ℝ ↦ p q.1 q.2) := by
          have hset : MeasurableSet {r : (ℝ × ℝ) × (Fin n → Fin n → ℝ) |
              r.1.1 ≤ gL upper r.2 ∧ r.1.2 ≤ gR upper r.2} :=
            (measurableSet_le (measurable_fst.comp measurable_fst)
              (hGL_meas.comp measurable_snd)).inter
            (measurableSet_le (measurable_snd.comp measurable_fst)
              (hGR_meas.comp measurable_snd))
          exact (measurable_measure_prodMk_left hset).ennreal_toReal
        exact ((measurable_cavityKernel d).comp (measurable_fst.add measurable_snd)).mul hp_meas
      refine ((continuousOn_const (c := (2 * lam) ^ d)).integrableOn_Icc (μ := volume)).mono'
        hjoint.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hnn : 0 ≤ ∫ t in Icc (-lam) lam, cavityKernel d (s + t) * p s t :=
        setIntegral_nonneg measurableSet_Icc fun t _ ↦
          mul_nonneg (cavityKernel_nonneg hd _) measureReal_nonneg
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      refine (setIntegral_mono_on ?_ (hK_int s hs) measurableSet_Icc fun t _ ↦
        mul_le_of_le_one_right (cavityKernel_nonneg hd _) measureReal_le_one).trans (hK_bound s hs)
      have hanti : Antitone (fun t ↦ p s t) :=
        fun a b hab ↦ measureReal_mono fun X ⟨h1, h2⟩ ↦ ⟨h1, hab.trans h2⟩
      refine (hK_int s hs).mono'
        ((hK_int s hs).aestronglyMeasurable.mul hanti.measurable.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (cavityKernel_nonneg hd _) measureReal_nonneg)]
      exact mul_le_of_le_one_right (cavityKernel_nonneg hd _) measureReal_le_one
    have houter_g : IntegrableOn
        (fun s ↦ ∫ t in Icc (-lam) lam, cavityKernel d (s + t) * g s * g t)
        (Icc (-lam) lam) volume := by
      have hjoint : AEStronglyMeasurable
          (fun q : ℝ × ℝ ↦ cavityKernel d (q.1 + q.2) * g q.1 * g q.2)
          ((volume.restrict (Icc (-lam) lam)).prod (volume.restrict (Icc (-lam) lam))) :=
        ((((measurable_cavityKernel d).comp
          (measurable_fst.add measurable_snd)).aestronglyMeasurable.mul
          ((cavityIter_aestronglyMeasurable hd hlam.le upper (K + 1)).comp_fst)).mul
          ((cavityIter_aestronglyMeasurable hd hlam.le upper (K + 1)).comp_snd))
      have hprod_int : Integrable (fun q : ℝ × ℝ ↦ cavityKernel d (q.1 + q.2) * g q.1 * g q.2)
          ((volume.restrict (Icc (-lam) lam)).prod (volume.restrict (Icc (-lam) lam))) := by
        refine (integrable_const (d * (2 * lam) ^ (d - 1))).mono' hjoint ?_
        have hI := ae_restrict_mem (μ := volume) measurableSet_Icc (s := Icc (-lam) lam)
        have hII : ∀ᵐ q ∂((volume.restrict (Icc (-lam) lam)).prod
            (volume.restrict (Icc (-lam) lam))),
            q.1 ∈ Icc (-lam) lam ∧ q.2 ∈ Icc (-lam) lam :=
          (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).mpr
            (by filter_upwards [hI] with s hs; filter_upwards [hI] with t ht; exact ⟨hs, ht⟩)
        filter_upwards [hII] with ⟨s, t⟩ ⟨hs, ht⟩
        have hgs := cavityIter_mem_Icc upper d lam (K + 1) s
        have hgt := cavityIter_mem_Icc upper d lam (K + 1) t
        rw [Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (mul_nonneg (cavityKernel_nonneg hd _) hgs.1) hgt.1)]
        calc cavityKernel d (s + t) * g s * g t
            ≤ cavityKernel d (s + t) :=
              (mul_le_of_le_one_right
                (mul_nonneg (cavityKernel_nonneg hd _) hgs.1) hgt.2).trans
                (mul_le_of_le_one_right (cavityKernel_nonneg hd _) hgs.2)
          _ ≤ d * (2 * lam) ^ (d - 1) :=
              cavityKernel_le_bound hd (by linarith) (by linarith [hs.2, ht.2])
      exact hprod_int.integral_prod_left
    rw [← mul_sub, abs_mul, abs_of_pos hd_pos, ← integral_sub houter_p houter_g]
    have hle : d * |∫ s in Icc (-lam) lam,
          ((∫ t in Icc (-lam) lam, cavityKernel d (s + t) * p s t) -
           (∫ t in Icc (-lam) lam, cavityKernel d (s + t) * g s * g t))| ≤
        d * (2 * lam * (δ * (2 * lam) ^ d)) := by
      refine mul_le_mul_of_nonneg_left ?_ hd_pos.le
      calc |∫ s in Icc (-lam) lam, ((∫ t in Icc (-lam) lam, cavityKernel d (s + t) * p s t) -
              (∫ t in Icc (-lam) lam, cavityKernel d (s + t) * g s * g t))|
          ≤ ∫ s in Icc (-lam) lam, |(∫ t in Icc (-lam) lam, cavityKernel d (s + t) * p s t) -
              (∫ t in Icc (-lam) lam, cavityKernel d (s + t) * g s * g t)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _s in Icc (-lam) lam, (δ * (2 * lam) ^ d) :=
            setIntegral_mono_on (houter_p.sub houter_g).abs
              ((continuousOn_const (c := δ * (2 * lam) ^ d)).integrableOn_Icc (μ := volume))
              measurableSet_Icc hinner_diff
        _ = 2 * lam * (δ * (2 * lam) ^ d) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
            ring
    refine hle.trans_lt ?_
    have hlt : d * (2 * lam) * (2 * lam) ^ d < C_ker := by dsimp only [C_ker]; linarith
    calc d * (2 * lam * (δ * (2 * lam) ^ d))
        = (d * (2 * lam) * (2 * lam) ^ d) * δ := by ring
      _ < C_ker * δ := mul_lt_mul_of_pos_right hlt hδ_pos
      _ = ε / 4 := by dsimp only [δ]; field_simp
  -- Compare `E[(max (Xe + Ye) 0)^(d+1)]` with the lower and upper decoupled games off the
  -- reachability bad event `Bad := {X | CanReach false lam (K + 1) univ univ We i j}`.
  set Bad : Set (Fin n → Fin n → ℝ) :=
    {X | CanReach false lam (K + 1) Finset.univ Finset.univ
      (omitEdge (rescaledW d n X) i j (2 * lam + 1)) i j}
  have hBad_lt : B_val * P.real Bad < ε / 4 := by
    have hprob := prob_canReach_omitEdge_le hd_pos hlam.le hn1 K i j
    have hgt : B_val * (reachConst d lam (K + 1) + 1) / (ε / 4) < (n : ℝ) := hN₂.trans_le hnN₂
    have hdiv : B_val * (reachConst d lam (K + 1) + 1) / (n : ℝ) < ε / 4 := by
      rw [div_lt_iff₀ hn_pos]
      have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε / 4)).mp hgt
      linarith
    calc B_val * P.real Bad ≤ B_val * (reachConst d lam (K + 1) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hprob hB_pos.le
      _ ≤ B_val * (reachConst d lam (K + 1) + 1) / (n : ℝ) := by
          rw [mul_div_assoc]; gcongr; linarith
      _ < ε / 4 := hdiv
  have hBad_meas : MeasurableSet Bad := by
    have homit : Measurable (fun X : Fin n → Fin n → ℝ ↦
        omitEdge (rescaledW d n X) i j (2 * lam + 1)) := by
      refine Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ ?_
      simp only [omitEdge_apply]
      by_cases h : a = i ∧ b = j
      · simp only [h]; exact measurable_const
      · simp only [h, ↓reduceIte]
        exact (measurable_pi_apply b).comp ((measurable_pi_apply a).comp (measurable_rescaledW d n))
    exact homit (measurableSet_canReach lam (K + 1) false Finset.univ Finset.univ i j)
  have hXe_meas : Measurable Xe := by
    have homit : Continuous (fun X : Fin n → Fin n → ℝ ↦
        omitEdge (rescaledW d n X) i j (2 * lam + 1)) := by
      refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
      simp only [omitEdge_apply]
      by_cases h : a = i ∧ b = j
      · simp only [h]; exact continuous_const
      · simp only [h, ↓reduceIte]
        exact (continuous_apply (A := fun _ : Fin n ↦ ℝ) b).comp
          ((continuous_apply a).comp (continuous_rescaledW d n))
    have hcL : Continuous (fun W : Fin n → Fin n → ℝ ↦
        cavityL lam Finset.univ Finset.univ W i) :=
      (continuous_minPartialCost lam Finset.univ Finset.univ).sub
        (continuous_minPartialCost lam (Finset.univ.erase i) Finset.univ)
    exact (hcL.comp homit).measurable
  have hYe_meas : Measurable Ye := by
    have hcR : Continuous (fun W : Fin n → Fin n → ℝ ↦
        cavityR lam (Finset.univ.erase i) Finset.univ W j) :=
      (continuous_minPartialCost lam (Finset.univ.erase i) Finset.univ).sub
        (continuous_minPartialCost lam (Finset.univ.erase i) (Finset.univ.erase j))
    exact (hcR.comp (continuous_rescaledW d n)).measurable
  have hXe_range : ∀ᵐ X ∂P, Xe X ∈ Icc (-lam) lam :=
    (ae_nonneg_rescaledW hd_pos n).mono fun X hX ↦
      cavityL_mem_Icc hlam.le (omitEdge_nonneg hX i j (c := 2 * lam + 1) (by linarith))
        (Finset.mem_univ i)
  have hYe_range : ∀ᵐ X ∂P, Ye X ∈ Icc (-lam) lam :=
    (ae_nonneg_rescaledW hd_pos n).mono fun X hX ↦
      cavityR_mem_Icc hlam.le hX (Finset.mem_univ j)
  have hXY_int : Integrable (fun X ↦ (max (Xe X + Ye X) 0) ^ (d + 1)) P :=
    (integrable_const ((2 * lam) ^ (d + 1))).mono'
      (((hXe_meas.add hYe_meas).max measurable_const).pow_const (d + 1)).aestronglyMeasurable
      (by
        filter_upwards [hXe_range, hYe_range] with X hX hY
        rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (le_max_right _ _) _)]
        exact rpow_le_rpow (le_max_right _ _) (max_le (by linarith [hX.2, hY.2]) (by linarith))
          hd1_pos.le)
  have hG_int : ∀ upper, Integrable (fun X ↦ (max (gL upper X + gR upper X) 0) ^ (d + 1)) P :=
    fun upper ↦
      (integrable_const ((2 * lam) ^ (d + 1))).mono'
        ((((measurable_gameL_rescaled upper (K + 1) Finset.univ (Finset.univ.erase j) i).add
          (measurable_gameL_rescaled_transpose upper (K + 1) Finset.univ
            (Finset.univ.erase i) j)).max measurable_const).pow_const (d + 1)).aestronglyMeasurable
        (by
          filter_upwards [ae_nonneg_rescaledW hd_pos n] with X hX
          have h1 := gameL_mem_Icc_both hlam.le upper (K + 1) Finset.univ (Finset.univ.erase j) hX i
          have h2 := gameL_mem_Icc_both hlam.le upper (K + 1) Finset.univ (Finset.univ.erase i)
            (fun a b ↦ hX b a) j
          rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (le_max_right _ _) _)]
          exact rpow_le_rpow (le_max_right _ _) (max_le (by linarith [h1.2, h2.2]) (by linarith))
            hd1_pos.le)
  -- Lower sandwich: `(d/(d+1)) E[gL false + gR false] - B_val * P(Bad) ≤ (d/(d+1)) E[Xe + Ye]`.
  have hlo_sand : (d / (d + 1)) * ∫ X, (max (gL false X + gR false X) 0) ^ (d + 1) ∂P -
      B_val * P.real Bad ≤ (d / (d + 1)) * ∫ X, (max (Xe X + Ye X) 0) ^ (d + 1) ∂P := by
    have hpt : ∀ᵐ X ∂P, (d / (d + 1)) * (max (gL false X + gR false X) 0) ^ (d + 1) ≤
        (d / (d + 1)) * (max (Xe X + Ye X) 0) ^ (d + 1) +
        Bad.indicator (fun _ ↦ B_val) X := by
      filter_upwards [ae_nonneg_rescaledW hd_pos n] with X hX
      by_cases hbad : X ∈ Bad
      · rw [indicator_of_mem hbad]
        have h1 := gameL_mem_Icc_both hlam.le false (K + 1) Finset.univ (Finset.univ.erase j) hX i
        have h2 := gameL_mem_Icc_both hlam.le false (K + 1) Finset.univ (Finset.univ.erase i)
          (fun a b ↦ hX b a) j
        have hle : (d / (d + 1)) * (max (gL false X + gR false X) 0) ^ (d + 1) ≤ B_val := by
          have hr : (max (gL false X + gR false X) 0) ^ (d + 1) ≤ (2 * lam) ^ (d + 1) :=
            rpow_le_rpow (le_max_right _ _) (max_le (by linarith [h1.2, h2.2]) (by linarith))
              hd1_pos.le
          have hmul := mul_le_mul_of_nonneg_left hr (div_nonneg hd_pos.le hd1_pos.le)
          dsimp only [B_val]; linarith
        have hnn : 0 ≤ (d / (d + 1)) * (max (Xe X + Ye X) 0) ^ (d + 1) :=
          mul_nonneg (div_nonneg hd_pos.le hd1_pos.le) (rpow_nonneg (le_max_right _ _) _)
        linarith
      · rw [indicator_of_notMem hbad, add_zero]
        have heqL := (gameL_omitEdge_eq_erase hlam.le K hX hbad).1
        have hsandL := (gameL_sandwich_cavityL hlam.le (K + 1) Finset.univ Finset.univ
          (omitEdge_nonneg hX i j (c := 2 * lam + 1) (by linarith)) (Finset.mem_univ i)).1
        have hsandR := (gameR_sandwich_cavityR hlam.le (K + 1)
          (Finset.univ.erase i) Finset.univ hX (Finset.mem_univ j)).1
        have hleL : gL false X ≤ Xe X := by
          dsimp only [gL, Xe]; rw [gameL_false, ← heqL]; exact hsandL
        have hleR : gR false X ≤ Ye X := by
          dsimp only [gR, Ye]; rw [gameL_false, ← lowerGameR_eq]; exact hsandR
        exact mul_le_mul_of_nonneg_left
          (rpow_le_rpow (le_max_right _ _) (max_le_max (add_le_add hleL hleR) le_rfl) hd1_pos.le)
          (div_nonneg hd_pos.le hd1_pos.le)
    have hint := integral_mono_ae ((hG_int false).const_mul (d / (d + 1)))
      ((hXY_int.const_mul (d / (d + 1))).add ((integrable_const B_val).indicator hBad_meas)) hpt
    simp only [Pi.add_apply] at hint
    rw [integral_const_mul, integral_add (hXY_int.const_mul _)
      ((integrable_const B_val).indicator hBad_meas), integral_const_mul,
      integral_indicator_const _ hBad_meas, smul_eq_mul] at hint
    linarith
  -- Upper sandwich: `(d/(d+1)) E[Xe + Ye] ≤ (d/(d+1)) E[gL true + gR true] + B_val * P(Bad)`.
  have hhi_sand : (d / (d + 1)) * ∫ X, (max (Xe X + Ye X) 0) ^ (d + 1) ∂P ≤
      (d / (d + 1)) * ∫ X, (max (gL true X + gR true X) 0) ^ (d + 1) ∂P +
      B_val * P.real Bad := by
    have hpt : ∀ᵐ X ∂P, (d / (d + 1)) * (max (Xe X + Ye X) 0) ^ (d + 1) ≤
        (d / (d + 1)) * (max (gL true X + gR true X) 0) ^ (d + 1) +
        Bad.indicator (fun _ ↦ B_val) X := by
      filter_upwards [ae_nonneg_rescaledW hd_pos n, hXe_range, hYe_range] with X hX hXe hYe
      by_cases hbad : X ∈ Bad
      · rw [indicator_of_mem hbad]
        have hr : (max (Xe X + Ye X) 0) ^ (d + 1) ≤ (2 * lam) ^ (d + 1) :=
          rpow_le_rpow (le_max_right _ _) (max_le (by linarith [hXe.2, hYe.2]) (by linarith))
            hd1_pos.le
        have hmul := mul_le_mul_of_nonneg_left hr (div_nonneg hd_pos.le hd1_pos.le)
        have hnn : 0 ≤ (d / (d + 1)) * (max (gL true X + gR true X) 0) ^ (d + 1) :=
          mul_nonneg (div_nonneg hd_pos.le hd1_pos.le) (rpow_nonneg (le_max_right _ _) _)
        dsimp only [B_val]; linarith
      · rw [indicator_of_notMem hbad, add_zero]
        have heqL := (gameL_omitEdge_eq_erase hlam.le K hX hbad).2
        have hsandL := (gameL_sandwich_cavityL hlam.le (K + 1) Finset.univ Finset.univ
          (omitEdge_nonneg hX i j (c := 2 * lam + 1) (by linarith)) (Finset.mem_univ i)).2
        have hsandR := (gameR_sandwich_cavityR hlam.le (K + 1)
          (Finset.univ.erase i) Finset.univ hX (Finset.mem_univ j)).2
        have hleL : Xe X ≤ gL true X := by
          dsimp only [gL, Xe]; rw [gameL_true, ← heqL]; exact hsandL
        have hleR : Ye X ≤ gR true X := by
          dsimp only [gR, Ye]; rw [gameL_true, ← upperGameR_eq]; exact hsandR
        exact mul_le_mul_of_nonneg_left
          (rpow_le_rpow (le_max_right _ _) (max_le_max (add_le_add hleL hleR) le_rfl) hd1_pos.le)
          (div_nonneg hd_pos.le hd1_pos.le)
    have hint := integral_mono_ae (hXY_int.const_mul (d / (d + 1)))
      (((hG_int true).const_mul (d / (d + 1))).add
        ((integrable_const B_val).indicator hBad_meas)) hpt
    simp only [Pi.add_apply] at hint
    rw [integral_const_mul, integral_add ((hG_int true).const_mul _)
      ((integrable_const B_val).indicator hBad_meas), integral_const_mul,
      integral_indicator_const _ hBad_meas, smul_eq_mul] at hint
    linarith
  have hga := hgame_approx false
  have hgb := hgame_approx true
  simp only [cavityIter_false, cavityIter_true] at hga hgb
  rw [abs_lt] at hIa hIb hga hgb ⊢
  constructor <;> linarith

end

end ProbabilityTheory
