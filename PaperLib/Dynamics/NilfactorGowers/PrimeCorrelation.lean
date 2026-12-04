module

public import PaperLib.Dynamics.NilfactorGowers.PrimeSieveBox

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Goldston–Yıldırım Fixed-Box Correlation Asymptotic

This module proves the uniform evaluation of the multivariate Goldston–Yıldırım integral
(`norm_integral_sieveDirichletSum_sub_pow_le`) and the master fixed-box, fixed-wraparound
correlation theorem (`abs_boxAvg_gyMajorantInt_sub_one_le`).
-/

@[expose] public section

namespace Dynamics

open Filter MeasureTheory Set Real Complex
open scoped BigOperators Topology

/-! ### Section 4: Asymptotic Evaluation of the Multivariate Integral -/

private lemma norm_prod_sub_one_le_exp_sub_one' {ι : Type*} (s : Finset ι)
    (a : ι → ℂ) (r : ι → ℝ) (h : ∀ i ∈ s, 0 ≤ r i ∧ ‖a i - 1‖ ≤ r i) :
    ‖(∏ i ∈ s, a i) - 1‖ ≤ Real.exp (∑ i ∈ s, r i) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.prod_insert hxs, Finset.sum_insert hxs, Real.exp_add]
    have hx := h x (Finset.mem_insert_self x s)
    have hs := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    have h1 : 1 + r x ≤ Real.exp (r x) := by linarith [Real.add_one_le_exp (r x)]
    have hsplit : a x * (∏ i ∈ s, a i) - 1 =
        (a x - 1) * ((∏ i ∈ s, a i) - 1) + (a x - 1) + ((∏ i ∈ s, a i) - 1) := by ring
    rw [hsplit]
    calc ‖(a x - 1) * ((∏ i ∈ s, a i) - 1) + (a x - 1) + ((∏ i ∈ s, a i) - 1)‖
        ≤ ‖(a x - 1) * ((∏ i ∈ s, a i) - 1) + (a x - 1)‖ + ‖(∏ i ∈ s, a i) - 1‖ :=
          norm_add_le _ _
      _ ≤ ‖(a x - 1) * ((∏ i ∈ s, a i) - 1)‖ + ‖a x - 1‖ + ‖(∏ i ∈ s, a i) - 1‖ := by
          linarith [norm_add_le ((a x - 1) * ((∏ i ∈ s, a i) - 1)) (a x - 1)]
      _ = ‖a x - 1‖ * ‖(∏ i ∈ s, a i) - 1‖ + ‖a x - 1‖ + ‖(∏ i ∈ s, a i) - 1‖ := by
          rw [norm_mul]
      _ = (1 + ‖a x - 1‖) * (1 + ‖(∏ i ∈ s, a i) - 1‖) - 1 := by ring
      _ ≤ Real.exp (r x) * Real.exp (∑ i ∈ s, r i) - 1 := by
          have hmul := mul_le_mul (by linarith : 1 + ‖a x - 1‖ ≤ Real.exp (r x))
            (by linarith : 1 + ‖(∏ i ∈ s, a i) - 1‖ ≤ Real.exp (∑ i ∈ s, r i))
            (by positivity) (by positivity)
          linarith

private lemma setIntegral_tail_prod_le {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f)
    (t : ℕ) (M : ℝ) :
    ∫ ξ in ({ξ : Fin t → ℝ × ℝ | ∀ i, |(ξ i).1| ≤ M ∧ |(ξ i).2| ≤ M})ᶜ,
        (∏ i : Fin t, f (ξ i).1 * f (ξ i).2) ≤
      2 * (t : ℝ) * (∫ x : ℝ, f x) ^ (2 * t - 1) * ∫ x in {x : ℝ | M < |x|}, f x := by
  cases t with
  | zero =>
    simp
  | succ t0 =>
    let S : Set (Fin (t0 + 1) → ℝ × ℝ) :=
      {ξ | ∀ i, |(ξ i).1| ≤ M ∧ |(ξ i).2| ≤ M}
    have hS_meas : MeasurableSet S := by
      have heq : S = ⋂ i : Fin (t0 + 1),
          ((fun ξ : Fin (t0 + 1) → ℝ × ℝ ↦ |(ξ i).1|) ⁻¹' Set.Iic M) ∩
          ((fun ξ : Fin (t0 + 1) → ℝ × ℝ ↦ |(ξ i).2|) ⁻¹' Set.Iic M) := by
        ext ξ; simp [S]
      rw [heq]
      refine MeasurableSet.iInter fun i ↦ MeasurableSet.inter ?_ ?_
      · exact measurableSet_Iic.preimage (continuous_abs.comp
          (continuous_fst.comp (continuous_apply i :
            Continuous fun ξ : Fin (t0 + 1) → ℝ × ℝ ↦ ξ i))).measurable
      · exact measurableSet_Iic.preimage (continuous_abs.comp
          (continuous_snd.comp (continuous_apply i :
            Continuous fun ξ : Fin (t0 + 1) → ℝ × ℝ ↦ ξ i))).measurable
    let h : (Fin (t0 + 1) → ℝ × ℝ) → ℝ := fun ξ ↦ ∏ i, f (ξ i).1 * f (ξ i).2
    have hh_nn : ∀ ξ, 0 ≤ h ξ := fun ξ ↦
      Finset.prod_nonneg fun i _ ↦ mul_nonneg (hf_nn _) (hf_nn _)
    have hh_int : Integrable h :=
      Integrable.fintype_prod (E := ℝ × ℝ) (fun _ ↦ hf_int.mul_prod hf_int)
    let A1 : Fin (t0 + 1) → Set (Fin (t0 + 1) → ℝ × ℝ) := fun i ↦ {ξ | M < |(ξ i).1|}
    let A2 : Fin (t0 + 1) → Set (Fin (t0 + 1) → ℝ × ℝ) := fun i ↦ {ξ | M < |(ξ i).2|}
    have hA1_meas : ∀ i, MeasurableSet (A1 i) := fun i ↦ by
      change MeasurableSet ((fun ξ : Fin (t0 + 1) → ℝ × ℝ ↦ |(ξ i).1|) ⁻¹' Set.Ioi M)
      exact measurableSet_Ioi.preimage (continuous_abs.comp
        (continuous_fst.comp (continuous_apply i :
          Continuous fun ξ : Fin (t0 + 1) → ℝ × ℝ ↦ ξ i))).measurable
    have hA2_meas : ∀ i, MeasurableSet (A2 i) := fun i ↦ by
      change MeasurableSet ((fun ξ : Fin (t0 + 1) → ℝ × ℝ ↦ |(ξ i).2|) ⁻¹' Set.Ioi M)
      exact measurableSet_Ioi.preimage (continuous_abs.comp
        (continuous_snd.comp (continuous_apply i :
          Continuous fun ξ : Fin (t0 + 1) → ℝ × ℝ ↦ ξ i))).measurable
    have hpw : ∀ ξ, Sᶜ.indicator h ξ ≤
        ∑ i : Fin (t0 + 1), ((A1 i).indicator h ξ + (A2 i).indicator h ξ) := by
      intro ξ
      by_cases hξ : ξ ∈ Sᶜ
      · rw [Set.indicator_of_mem hξ]
        have hex : ∃ i : Fin (t0 + 1), M < |(ξ i).1| ∨ M < |(ξ i).2| := by
          have hξ' : ¬ ∀ i, |(ξ i).1| ≤ M ∧ |(ξ i).2| ≤ M := hξ
          simpa only [not_forall, not_and_or, not_le] using hξ'
        obtain ⟨i₀, hi₀⟩ := hex
        have hle_i0 : h ξ ≤ (A1 i₀).indicator h ξ + (A2 i₀).indicator h ξ := by
          rcases hi₀ with h1 | h2
          · rw [Set.indicator_of_mem (s := A1 i₀) h1]
            have hnn : 0 ≤ (A2 i₀).indicator h ξ := Set.indicator_nonneg (fun x _ ↦ hh_nn x) ξ
            linarith
          · rw [Set.indicator_of_mem (s := A2 i₀) h2]
            have hnn : 0 ≤ (A1 i₀).indicator h ξ := Set.indicator_nonneg (fun x _ ↦ hh_nn x) ξ
            linarith
        exact hle_i0.trans (Finset.single_le_sum (f := fun i ↦
          (A1 i).indicator h ξ + (A2 i).indicator h ξ)
          (fun i _ ↦ add_nonneg (Set.indicator_nonneg (fun _ _ ↦ hh_nn _) _)
            (Set.indicator_nonneg (fun _ _ ↦ hh_nn _) _)) (Finset.mem_univ i₀))
      · rw [Set.indicator_of_notMem hξ]
        exact Finset.sum_nonneg fun i _ ↦ add_nonneg
          (Set.indicator_nonneg (fun _ _ ↦ hh_nn _) _)
          (Set.indicator_nonneg (fun _ _ ↦ hh_nn _) _)
    have hterm_int : ∀ i : Fin (t0 + 1),
        Integrable ((A1 i).indicator h) ∧ Integrable ((A2 i).indicator h) := fun i ↦
      ⟨hh_int.indicator (hA1_meas i), hh_int.indicator (hA2_meas i)⟩
    have hbound : ∫ ξ in Sᶜ, h ξ ≤
        ∑ i : Fin (t0 + 1),
          ((∫ ξ, (A1 i).indicator h ξ) + (∫ ξ, (A2 i).indicator h ξ)) := by
      rw [← MeasureTheory.integral_indicator hS_meas.compl]
      calc ∫ ξ, Sᶜ.indicator h ξ
          ≤ ∫ ξ, ∑ i : Fin (t0 + 1), ((A1 i).indicator h ξ + (A2 i).indicator h ξ) :=
            MeasureTheory.integral_mono (hh_int.indicator hS_meas.compl)
              (MeasureTheory.integrable_finsetSum _ fun i _ ↦
                (hterm_int i).1.add (hterm_int i).2) hpw
        _ = ∑ i : Fin (t0 + 1), ∫ ξ, ((A1 i).indicator h ξ + (A2 i).indicator h ξ) :=
            MeasureTheory.integral_finsetSum _ fun i _ ↦ (hterm_int i).1.add (hterm_int i).2
        _ = ∑ i : Fin (t0 + 1),
              ((∫ ξ, (A1 i).indicator h ξ) + (∫ ξ, (A2 i).indicator h ξ)) :=
            Finset.sum_congr rfl fun i _ ↦
              MeasureTheory.integral_add (hterm_int i).1 (hterm_int i).2
    have hT_meas : MeasurableSet ({x : ℝ | M < |x|}) := by
      change MeasurableSet ((fun x : ℝ ↦ |x|) ⁻¹' Set.Ioi M)
      exact measurableSet_Ioi.preimage continuous_abs.measurable
    have hpair_ff : ∫ p : ℝ × ℝ, f p.1 * f p.2 = (∫ x : ℝ, f x) ^ 2 := by
      rw [Measure.volume_eq_prod,
        MeasureTheory.integral_prod_mul (μ := (volume : Measure ℝ))
          (ν := (volume : Measure ℝ)) f f, sq]
    have heval : ∀ (i₀ : Fin (t0 + 1)) (A : Set (Fin (t0 + 1) → ℝ × ℝ)) (g1 g2 : ℝ → ℝ),
        (∀ ξ, A.indicator h ξ = ∏ i : Fin (t0 + 1),
          (if i = i₀ then g1 (ξ i).1 * g2 (ξ i).2 else f (ξ i).1 * f (ξ i).2)) →
        (∫ x : ℝ, g1 x) * (∫ x : ℝ, g2 x) =
          (∫ x : ℝ, f x) * ∫ x in {x : ℝ | M < |x|}, f x →
        ∫ ξ, A.indicator h ξ =
          (∫ x : ℝ, f x) ^ (2 * (t0 + 1) - 1) * ∫ x in {x : ℝ | M < |x|}, f x := by
      intro i₀ A g1 g2 hfactor hprod_g
      let fac : Fin (t0 + 1) → ℝ × ℝ → ℝ := fun i p ↦
        if i = i₀ then g1 p.1 * g2 p.2 else f p.1 * f p.2
      simp_rw [hfactor]
      rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
        (E := fun _ : Fin (t0 + 1) ↦ ℝ × ℝ) fac]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      have hrest :
          ∏ i ∈ Finset.univ.erase i₀, (∫ p : ℝ × ℝ, fac i p) = (∫ x : ℝ, f x) ^ (2 * t0) := by
        have hcongr : ∀ i ∈ Finset.univ.erase i₀,
            (∫ p : ℝ × ℝ, fac i p) = (∫ x : ℝ, f x) ^ 2 := fun i hi ↦ by
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          simp only [fac, hne, ↓reduceIte]
          exact hpair_ff
        rw [Finset.prod_congr rfl hcongr, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
          Nat.add_sub_cancel, ← pow_mul, mul_comm 2 t0]
      rw [hrest]
      have hhead : ∫ p : ℝ × ℝ, fac i₀ p = (∫ x : ℝ, f x) * ∫ x in {x : ℝ | M < |x|}, f x := by
        simp only [fac, ↓reduceIte]
        rw [Measure.volume_eq_prod,
          MeasureTheory.integral_prod_mul (μ := (volume : Measure ℝ))
            (ν := (volume : Measure ℝ)) g1 g2, hprod_g]
      rw [hhead, show 2 * (t0 + 1) - 1 = 2 * t0 + 1 by omega, pow_succ]
      ring
    have heval1 : ∀ i₀ : Fin (t0 + 1),
        ∫ ξ, (A1 i₀).indicator h ξ =
          (∫ x : ℝ, f x) ^ (2 * (t0 + 1) - 1) * ∫ x in {x : ℝ | M < |x|}, f x := fun i₀ ↦ by
      refine heval i₀ (A1 i₀) ({x : ℝ | M < |x|}.indicator f) f (fun ξ ↦ ?_) ?_
      · by_cases h1 : M < |(ξ i₀).1|
        · rw [Set.indicator_of_mem (s := A1 i₀) h1]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          split_ifs with hi
          · subst hi; rw [Set.indicator_of_mem (s := {x : ℝ | M < |x|}) h1]
          · rfl
        · rw [Set.indicator_of_notMem (s := A1 i₀) h1]
          symm
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          simp [Set.indicator_of_notMem (show (ξ i₀).1 ∉ {x : ℝ | M < |x|} from h1)]
      · rw [MeasureTheory.integral_indicator hT_meas, mul_comm]
    have heval2 : ∀ i₀ : Fin (t0 + 1),
        ∫ ξ, (A2 i₀).indicator h ξ =
          (∫ x : ℝ, f x) ^ (2 * (t0 + 1) - 1) * ∫ x in {x : ℝ | M < |x|}, f x := fun i₀ ↦ by
      refine heval i₀ (A2 i₀) f ({x : ℝ | M < |x|}.indicator f) (fun ξ ↦ ?_) ?_
      · by_cases h2 : M < |(ξ i₀).2|
        · rw [Set.indicator_of_mem (s := A2 i₀) h2]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          split_ifs with hi
          · subst hi; rw [Set.indicator_of_mem (s := {x : ℝ | M < |x|}) h2]
          · rfl
        · rw [Set.indicator_of_notMem (s := A2 i₀) h2]
          symm
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          simp [Set.indicator_of_notMem (show (ξ i₀).2 ∉ {x : ℝ | M < |x|} from h2)]
      · rw [MeasureTheory.integral_indicator hT_meas]
    calc ∫ ξ in Sᶜ, h ξ
        ≤ ∑ i : Fin (t0 + 1),
            ((∫ ξ, (A1 i).indicator h ξ) + (∫ ξ, (A2 i).indicator h ξ)) :=
          hbound
      _ = ∑ _i : Fin (t0 + 1),
            (2 * ((∫ x : ℝ, f x) ^ (2 * (t0 + 1) - 1) *
              ∫ x in {x : ℝ | M < |x|}, f x)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [heval1 i, heval2 i]; ring
      _ = 2 * ((t0 + 1 : ℕ) : ℝ) * (∫ x : ℝ, f x) ^ (2 * (t0 + 1) - 1) *
            ∫ x in {x : ℝ | M < |x|}, f x := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma aestronglyMeasurable_sieveDirichletSum {D t L : ℕ}
    (c : Fin t → Fin D → ℤ) {W b w R : ℕ} (N : ℕ) (q : Fin t → ℤ)
    (hR : 2 ≤ R) (hw : 2 * L ^ 2 ≤ w)
    (hW_dvd : ∀ p, p.Prime → p ≤ w → p ∣ W) (hbW : Nat.Coprime b W)
    (hnz : ∀ i, ∃ a, c i a ≠ 0)
    (hlin : ∀ i j, i ≠ j → ∃ a b, c i a * c j b ≠ c i b * c j a)
    (hcL : ∀ r a, |c r a| ≤ L) :
    AEStronglyMeasurable (fun ξ : Fin t → ℝ × ℝ ↦
      sieveDirichletSum c W b N q
        (fun i ↦ gyScaledFreq R (ξ i).1) (fun i ↦ gyScaledFreq R (ξ i).2)) := by
  have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  set σ : ℝ := (Real.log (R : ℝ))⁻¹
  have hσ : 0 < σ := inv_pos.mpr hlogR
  refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
    (f := fun K (ξ : Fin t → ℝ × ℝ) ↦
      ∏ p ∈ Nat.primesBelow K, localEulerFactor c W b N q p
        (fun i ↦ gyScaledFreq R (ξ i).1) (fun i ↦ gyScaledFreq R (ξ i).2)) ?_ ?_
  · intro K
    refine Continuous.aestronglyMeasurable (continuous_finsetProd _ fun p hp ↦ ?_)
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primesBelow hp).pos
    simp only [localEulerFactor_def]
    refine continuous_finsetSum _ fun e _ ↦ continuous_finsetSum _ fun e' _ ↦
      continuous_const.mul (continuous_finsetProd _ fun i _ ↦ ?_)
    have h1 : Continuous fun ξ : Fin t → ℝ × ℝ ↦
        if e i = 1 then -((p : ℂ) ^ (-gyScaledFreq R (ξ i).1)) else 1 := by
      split_ifs
      · exact ((continuous_natCast_cpow_neg_gyScaledFreq (R := R) hp1).comp
          (continuous_fst.comp (continuous_apply i :
            Continuous fun ξ : Fin t → ℝ × ℝ ↦ ξ i))).neg
      · exact continuous_const
    have h2 : Continuous fun ξ : Fin t → ℝ × ℝ ↦
        if e' i = 1 then -((p : ℂ) ^ (-gyScaledFreq R (ξ i).2)) else 1 := by
      split_ifs
      · exact ((continuous_natCast_cpow_neg_gyScaledFreq (R := R) hp1).comp
          (continuous_snd.comp (continuous_apply i :
            Continuous fun ξ : Fin t → ℝ × ℝ ↦ ξ i))).neg
      · exact continuous_const
    exact h1.mul h2
  · exact Filter.Eventually.of_forall fun ξ ↦
      tendsto_prod_localEulerFactor_sieveDirichletSum c N q hw hW_dvd hbW hnz hlin hcL hσ
        (fun i ↦ le_of_eq (gyScaledFreq_re hR _).symm)
        (fun i ↦ le_of_eq (gyScaledFreq_re hR _).symm)

private lemma gyMainTarget_eq_pow {m : ℕ} (hm : 2 ≤ m) (t : ℕ) :
    ∫ ξ : Fin t → ℝ × ℝ,
      ∏ i : Fin t,
        (gyWeight m (ξ i).1 * gyWeight m (ξ i).2 *
          ((gyFreq (ξ i).1 * gyFreq (ξ i).2) / (gyFreq (ξ i).1 + gyFreq (ξ i).2))) =
      (gyNormConst m : ℂ) ^ t := by
  let g : ℝ × ℝ → ℂ := fun p ↦
    gyWeight m p.1 * gyWeight m p.2 *
      ((gyFreq p.1 * gyFreq p.2) / (gyFreq p.1 + gyFreq p.2))
  change ∫ ξ : Fin t → ℝ × ℝ, (∏ i : Fin t, g (ξ i)) = (gyNormConst m : ℂ) ^ t
  rw [MeasureTheory.integral_fintype_prod_volume_eq_pow (E := ℝ × ℝ) g]
  rw [Fintype.card_fin]
  congr 1
  have hgw1 : Integrable (fun ξ : ℝ ↦ gyFreq ξ * gyWeight m ξ) := by
    have heq : (fun ξ : ℝ ↦ gyFreq ξ * gyWeight m ξ) =
        fun ξ ↦ (m : ℂ) * gyWeight (m - 1) ξ := funext (gyWeight_mul_gyFreq (by omega))
    rw [heq]
    exact (integrable_gyWeight (by omega)).const_mul (m : ℂ)
  have hint : Integrable g := by
    refine (hgw1.norm.mul_prod hgw1.norm).mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      refine (((continuous_gyWeight m).comp continuous_fst).mul
        ((continuous_gyWeight m).comp continuous_snd)).mul (Continuous.div ?_ ?_ ?_)
      · exact (continuous_gyFreq.comp continuous_fst).mul (continuous_gyFreq.comp continuous_snd)
      · exact (continuous_gyFreq.comp continuous_fst).add (continuous_gyFreq.comp continuous_snd)
      · intro p h
        have hre := congrArg Complex.re h
        simp [gyFreq_re] at hre
    · filter_upwards with p
      have hre : (2 : ℝ) ≤ ‖gyFreq p.1 + gyFreq p.2‖ := by
        have := Complex.re_le_norm (gyFreq p.1 + gyFreq p.2)
        simp only [Complex.add_re, gyFreq_re] at this
        linarith
      have hrew : g p =
          (gyFreq p.1 * gyWeight m p.1) * (gyFreq p.2 * gyWeight m p.2) /
            (gyFreq p.1 + gyFreq p.2) := by dsimp only [g]; ring
      rw [hrew, norm_div, norm_mul]
      exact div_le_self (by positivity) (by linarith)
  have hprod := MeasureTheory.integral_prod (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ)) g hint
  rw [Measure.volume_eq_prod, hprod]
  exact gyDoubleIntegral_eq hm

private lemma core_pt_bound {D t L m W b w R : ℕ}
    (c : Fin t → Fin D → ℤ) (N : ℕ) (q : Fin t → ℤ)
    (hm2 : 2 ≤ m) (hw1 : 1 ≤ w) (hw : 2 * L ^ 2 ≤ w)
    (hW1 : 1 ≤ W) (hW_dvd : ∀ p, p.Prime → p ≤ w → p ∣ W) (hbW : Nat.Coprime b W)
    (hnz : ∀ i, ∃ a, c i a ≠ 0)
    (hlin : ∀ i j, i ≠ j → ∃ a b, c i a * c j b ≠ c i b * c j a)
    (hcL : ∀ r a, |c r a| ≤ L) (hR : 2 ≤ R) (hlogR_ge : (1 : ℝ) ≤ Real.log (R : ℝ))
    (hsqrt_ge : (768 : ℝ) ≤ Real.sqrt (Real.log (R : ℝ)))
    {ξ : Fin t → ℝ × ℝ}
    (hξ : ∀ i, |(ξ i).1| ≤ Real.sqrt (Real.sqrt (Real.log (R : ℝ))) ∧
      |(ξ i).2| ≤ Real.sqrt (Real.sqrt (Real.log (R : ℝ)))) :
    let Lr : ℝ := Real.log (R : ℝ)
    let E_err : ℝ := (384 * (t : ℝ)) / Real.sqrt Lr +
      4096 * (W : ℝ) * (t : ℝ) / Lr + 10 * ((t : ℝ) + 1) * (30 : ℝ) ^ t / (w : ℝ)
    ‖((((W.totient : ℝ) / (W : ℝ) * Lr) ^ t : ℝ) : ℂ) *
        ((∏ i : Fin t, gyWeight m (ξ i).1 * gyWeight m (ξ i).2) *
          sieveDirichletSum c W b N q
            (fun i ↦ gyScaledFreq R (ξ i).1) (fun i ↦ gyScaledFreq R (ξ i).2)) -
      ∏ i : Fin t,
        (gyWeight m (ξ i).1 * gyWeight m (ξ i).2 *
          ((gyFreq (ξ i).1 * gyFreq (ξ i).2) / (gyFreq (ξ i).1 + gyFreq (ξ i).2)))‖ ≤
      (∏ i : Fin t, ((m : ℝ) * ‖gyWeight (m - 1) (ξ i).1‖) *
        ((m : ℝ) * ‖gyWeight (m - 1) (ξ i).2‖)) * (Real.exp E_err - 1) := by
  intro Lr E_err
  have hLr_pos : 0 < Lr := lt_of_lt_of_le zero_lt_one hlogR_ge
  have hsqrt_pos : 0 < Real.sqrt Lr := Real.sqrt_pos.mpr hLr_pos
  set M : ℝ := Real.sqrt (Real.sqrt Lr)
  have hM_ge1 : 1 ≤ M := Real.one_le_sqrt.mpr (by linarith)
  have hM_sq : M ^ 2 = Real.sqrt Lr := Real.sq_sqrt hsqrt_pos.le
  have hM_4 : M ^ 4 = Lr := by
    calc M ^ 4 = (M ^ 2) ^ 2 := by ring
      _ = (Real.sqrt Lr) ^ 2 := by rw [hM_sq]
      _ = Lr := Real.sq_sqrt hLr_pos.le
  have hσ_pos : 0 < Lr⁻¹ := inv_pos.mpr hLr_pos
  let z : Fin t → ℂ := fun i ↦ gyScaledFreq R (ξ i).1
  let z' : Fin t → ℂ := fun i ↦ gyScaledFreq R (ξ i).2
  have hz_re : ∀ i, 0 < (z i).re := fun i ↦ by rw [gyScaledFreq_re hR]; exact hσ_pos
  have hz'_re : ∀ i, 0 < (z' i).re := fun i ↦ by rw [gyScaledFreq_re hR]; exact hσ_pos
  have hfreq_le : ∀ x : ℝ, |x| ≤ M → ‖gyFreq x‖ ≤ 8 * M := by
    intro x hx
    have h1 : ‖gyFreq x‖ ≤ 1 + 2 * Real.pi * |x| := by
      have hsq : ‖gyFreq x‖ ^ 2 ≤ (1 + 2 * Real.pi * |x|) ^ 2 := by
        rw [norm_gyFreq_sq]
        have hpi : 0 ≤ 2 * Real.pi * |x| := by positivity
        have : (2 * Real.pi * x) ^ 2 = (2 * Real.pi * |x|) ^ 2 := by simp only [mul_pow, sq_abs]
        nlinarith
      nlinarith [norm_nonneg (gyFreq x), show (0 : ℝ) ≤ 1 + 2 * Real.pi * |x| by positivity]
    have hpi_le : Real.pi < 3.5 := lt_trans Real.pi_lt_d2 (by norm_num)
    nlinarith [abs_nonneg x]
  have hz_norm : ∀ i, ‖z i‖ ≤ 8 / Real.sqrt Lr ∧ ‖z' i‖ ≤ 8 / Real.sqrt Lr := by
    intro i
    have h1 : ‖gyFreq (ξ i).1‖ ≤ 8 * M := hfreq_le _ (hξ i).1
    have h2 : ‖gyFreq (ξ i).2‖ ≤ 8 * M := hfreq_le _ (hξ i).2
    have hdiv : M / Lr ≤ 1 / Real.sqrt Lr := by
      rw [div_le_div_iff₀ hLr_pos hsqrt_pos, one_mul, ← hM_sq, ← hM_4]
      have : M ^ 2 ≤ M ^ 3 := by nlinarith
      nlinarith
    constructor
    · rw [norm_gyScaledFreq hR]
      calc ‖gyFreq (ξ i).1‖ / Lr ≤ (8 * M) / Lr := div_le_div_of_nonneg_right h1 hLr_pos.le
        _ = 8 * (M / Lr) := by ring
        _ ≤ 8 * (1 / Real.sqrt Lr) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
        _ = 8 / Real.sqrt Lr := by ring
    · rw [norm_gyScaledFreq hR]
      calc ‖gyFreq (ξ i).2‖ / Lr ≤ (8 * M) / Lr := div_le_div_of_nonneg_right h2 hLr_pos.le
        _ = 8 * (M / Lr) := by ring
        _ ≤ 8 * (1 / Real.sqrt Lr) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
        _ = 8 / Real.sqrt Lr := by ring
  have hz_le18 : ∀ i, ‖z i‖ ≤ 1 / 8 ∧ ‖z' i‖ ≤ 1 / 8 := by
    intro i
    have h8 : 8 / Real.sqrt Lr ≤ 1 / 8 := by
      rw [div_le_div_iff₀ hsqrt_pos (by norm_num)]; linarith
    exact ⟨(hz_norm i).1.trans h8, (hz_norm i).2.trans h8⟩
  let Z : Fin t → ℂ := fun i ↦
    riemannZeta (1 + z i + z' i) / (riemannZeta (1 + z i) * riemannZeta (1 + z' i))
  let P : Fin t → ℂ := fun i ↦ z i * z' i / (z i + z' i)
  have hP_ne : ∀ i, P i ≠ 0 := by
    intro i
    have h1 : z i ≠ 0 := fun h ↦ (hz_re i).ne' (by simp [h])
    have h2 : z' i ≠ 0 := fun h ↦ (hz'_re i).ne' (by simp [h])
    have h12 : z i + z' i ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h
      simp only [Complex.add_re, Complex.zero_re] at this; linarith [hz_re i, hz'_re i]
    exact div_ne_zero (mul_ne_zero h1 h2) h12
  have hZP_ratio : ∀ i, ‖Z i / P i - 1‖ ≤ 384 / Real.sqrt Lr := by
    intro i
    have h1 := norm_riemannZeta_ratio_sub_le (hz_re i) (hz'_re i) (hz_le18 i).1 (hz_le18 i).2
    have hrew : Z i / P i - 1 = (Z i - P i) / P i := by field_simp [hP_ne i]
    rw [hrew, norm_div]
    calc ‖Z i - P i‖ / ‖P i‖
        ≤ (24 * (‖z i‖ + ‖z' i‖) * ‖P i‖) / ‖P i‖ :=
          div_le_div_of_nonneg_right h1 (norm_nonneg _)
      _ = 24 * (‖z i‖ + ‖z' i‖) := mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (hP_ne i))
      _ ≤ 24 * (8 / Real.sqrt Lr + 8 / Real.sqrt Lr) := by
          linarith [(hz_norm i).1, (hz_norm i).2]
      _ = 384 / Real.sqrt Lr := by ring
  have hZP_prod : ‖(∏ i : Fin t, Z i) - (∏ i : Fin t, P i)‖ ≤
      ‖∏ i : Fin t, P i‖ * (Real.exp (384 * (t : ℝ) / Real.sqrt Lr) - 1) := by
    have hrew : (∏ i : Fin t, Z i) - (∏ i : Fin t, P i) =
        (∏ i : Fin t, P i) * ((∏ i : Fin t, Z i / P i) - 1) := by
      rw [mul_sub, mul_one, ← Finset.prod_mul_distrib]
      congr 1; refine Finset.prod_congr rfl fun i _ ↦ (mul_div_cancel₀ (Z i) (hP_ne i)).symm
    rw [hrew, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h1 := norm_prod_sub_one_le_exp_sub_one' Finset.univ (fun i ↦ Z i / P i)
      (fun _ ↦ 384 / Real.sqrt Lr) fun i _ ↦ ⟨by positivity, hZP_ratio i⟩
    have hsum_eq : (∑ _i : Fin t, (384 / Real.sqrt Lr)) = 384 * (t : ℝ) / Real.sqrt Lr := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rwa [hsum_eq] at h1
  have hZ_norm_le : ‖∏ i : Fin t, Z i‖ ≤
      ‖∏ i : Fin t, P i‖ * Real.exp (384 * (t : ℝ) / Real.sqrt Lr) := by
    have htri := norm_sub_norm_le (∏ i : Fin t, Z i) (∏ i : Fin t, P i); linarith
  have hsum_zz' : ∑ i : Fin t, ‖z i‖ * ‖z' i‖ ≤ 64 * (t : ℝ) / Lr := by
    calc ∑ i : Fin t, ‖z i‖ * ‖z' i‖
        ≤ ∑ _i : Fin t, (8 / Real.sqrt Lr) * (8 / Real.sqrt Lr) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul (hz_norm i).1 (hz_norm i).2 (norm_nonneg _) (by positivity)
      _ = (t : ℝ) * (64 / (Real.sqrt Lr) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ = 64 * (t : ℝ) / Lr := by rw [Real.sq_sqrt hLr_pos.le]; ring
  have hGZ := norm_sieveDirichletSum_sub_zetaProd_le c N q hw1 hw hW1 hW_dvd hbW hnz hlin hcL
    hz_re hz'_re
  set E2 : ℝ :=
    4096 * (W : ℝ) * (t : ℝ) / Lr + 10 * ((t : ℝ) + 1) * (30 : ℝ) ^ t / (w : ℝ)
  have hGZ' : ‖((((W.totient : ℝ) / (W : ℝ)) ^ t : ℝ) : ℂ) *
        sieveDirichletSum c W b N q z z' - (∏ i : Fin t, Z i)‖ ≤
      ‖∏ i : Fin t, Z i‖ * (Real.exp E2 - 1) := by
    refine hGZ.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1) (norm_nonneg _))
    have h1 :
        64 * (W : ℝ) * ∑ i : Fin t, ‖z i‖ * ‖z' i‖ ≤ 4096 * (W : ℝ) * (t : ℝ) / Lr := by
      calc 64 * (W : ℝ) * ∑ i : Fin t, ‖z i‖ * ‖z' i‖
          ≤ 64 * (W : ℝ) * (64 * (t : ℝ) / Lr) :=
            mul_le_mul_of_nonneg_left hsum_zz' (by positivity)
        _ = 4096 * (W : ℝ) * (t : ℝ) / Lr := by ring
    linarith
  have hGP : ‖((((W.totient : ℝ) / (W : ℝ)) ^ t : ℝ) : ℂ) *
        sieveDirichletSum c W b N q z z' - (∏ i : Fin t, P i)‖ ≤
      ‖∏ i : Fin t, P i‖ * (Real.exp E_err - 1) := by
    have htri :
        ‖((((W.totient : ℝ) / (W : ℝ)) ^ t : ℝ) : ℂ) *
            sieveDirichletSum c W b N q z z' - (∏ i : Fin t, P i)‖ ≤
        ‖((((W.totient : ℝ) / (W : ℝ)) ^ t : ℝ) : ℂ) *
            sieveDirichletSum c W b N q z z' - (∏ i : Fin t, Z i)‖ +
        ‖(∏ i : Fin t, Z i) - (∏ i : Fin t, P i)‖ := by
      simpa [sub_add_sub_cancel] using
        norm_add_le
          (((((W.totient : ℝ) / (W : ℝ)) ^ t : ℝ) : ℂ) *
            sieveDirichletSum c W b N q z z' - (∏ i : Fin t, Z i))
          ((∏ i : Fin t, Z i) - (∏ i : Fin t, P i))
    have hE2_nn : 0 ≤ Real.exp E2 - 1 := by
      have : 0 ≤ E2 := by positivity
      linarith [Real.add_one_le_exp E2]
    have h1 : ‖∏ i : Fin t, Z i‖ * (Real.exp E2 - 1) ≤
        ‖∏ i : Fin t, P i‖ * Real.exp (384 * (t : ℝ) / Real.sqrt Lr) * (Real.exp E2 - 1) :=
      mul_le_mul_of_nonneg_right hZ_norm_le hE2_nn
    have hexp_eq : Real.exp (384 * (t : ℝ) / Real.sqrt Lr) * Real.exp E2 = Real.exp E_err := by
      rw [← Real.exp_add]; congr 1; simp only [E_err, E2]; ring
    calc _ ≤ ‖∏ i : Fin t, Z i‖ * (Real.exp E2 - 1) +
            ‖∏ i : Fin t, P i‖ * (Real.exp (384 * (t : ℝ) / Real.sqrt Lr) - 1) := by
          linarith
      _ ≤ ‖∏ i : Fin t, P i‖ * Real.exp (384 * (t : ℝ) / Real.sqrt Lr) * (Real.exp E2 - 1) +
            ‖∏ i : Fin t, P i‖ * (Real.exp (384 * (t : ℝ) / Real.sqrt Lr) - 1) :=
          add_le_add h1 le_rfl
      _ = ‖∏ i : Fin t, P i‖ *
            (Real.exp (384 * (t : ℝ) / Real.sqrt Lr) * Real.exp E2 - 1) := by ring
      _ = ‖∏ i : Fin t, P i‖ * (Real.exp E_err - 1) := by rw [hexp_eq]
  have hLrP : ((Lr ^ t : ℝ) : ℂ) * (∏ i : Fin t, P i) =
      ∏ i : Fin t,
        ((gyFreq (ξ i).1 * gyFreq (ξ i).2) / (gyFreq (ξ i).1 + gyFreq (ξ i).2)) := by
    have hLr_ne : ((Real.log (R : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLr_pos.ne'
    have hconst : ((Lr ^ t : ℝ) : ℂ) = ∏ _i : Fin t, ((Real.log (R : ℝ) : ℝ) : ℂ) := by
      simp [Lr]
    rw [hconst, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only [P, z, z']
    simp only [gyScaledFreq_def]
    have hne_sum : gyFreq (ξ i).1 + gyFreq (ξ i).2 ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp [gyFreq_re] at this
    field_simp [hLr_ne, hne_sum]
  have hdiff_eq :
      ((((W.totient : ℝ) / (W : ℝ) * Lr) ^ t : ℝ) : ℂ) *
          ((∏ i : Fin t, gyWeight m (ξ i).1 * gyWeight m (ξ i).2) *
            sieveDirichletSum c W b N q z z') -
        ∏ i : Fin t,
          (gyWeight m (ξ i).1 * gyWeight m (ξ i).2 *
            ((gyFreq (ξ i).1 * gyFreq (ξ i).2) / (gyFreq (ξ i).1 + gyFreq (ξ i).2))) =
      (∏ i : Fin t, gyWeight m (ξ i).1 * gyWeight m (ξ i).2) * ((Lr ^ t : ℝ) : ℂ) *
        (((((W.totient : ℝ) / (W : ℝ)) ^ t : ℝ) : ℂ) *
          sieveDirichletSum c W b N q z z' - (∏ i : Fin t, P i)) := by
    have hft :
        ∏ i : Fin t,
          (gyWeight m (ξ i).1 * gyWeight m (ξ i).2 *
            ((gyFreq (ξ i).1 * gyFreq (ξ i).2) / (gyFreq (ξ i).1 + gyFreq (ξ i).2))) =
        (∏ i : Fin t, gyWeight m (ξ i).1 * gyWeight m (ξ i).2) *
          ((Lr ^ t : ℝ) : ℂ) * (∏ i : Fin t, P i) := by
      rw [mul_assoc, hLrP, ← Finset.prod_mul_distrib]
    rw [hft, mul_pow, Complex.ofReal_mul]; ring
  have htarget_le :
      ‖∏ i : Fin t,
        (gyWeight m (ξ i).1 * gyWeight m (ξ i).2 *
          ((gyFreq (ξ i).1 * gyFreq (ξ i).2) / (gyFreq (ξ i).1 + gyFreq (ξ i).2)))‖ ≤
      ∏ i : Fin t, ((m : ℝ) * ‖gyWeight (m - 1) (ξ i).1‖) *
        ((m : ℝ) * ‖gyWeight (m - 1) (ξ i).2‖) := by
    rw [norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
    have hre : (2 : ℝ) ≤ ‖gyFreq (ξ i).1 + gyFreq (ξ i).2‖ := by
      have := Complex.re_le_norm (gyFreq (ξ i).1 + gyFreq (ξ i).2)
      simp only [Complex.add_re, gyFreq_re] at this; linarith
    have hrew : gyWeight m (ξ i).1 * gyWeight m (ξ i).2 *
          ((gyFreq (ξ i).1 * gyFreq (ξ i).2) / (gyFreq (ξ i).1 + gyFreq (ξ i).2)) =
        (gyFreq (ξ i).1 * gyWeight m (ξ i).1) * (gyFreq (ξ i).2 * gyWeight m (ξ i).2) /
          (gyFreq (ξ i).1 + gyFreq (ξ i).2) := by ring
    rw [hrew, norm_div, norm_mul, gyWeight_mul_gyFreq (by omega), gyWeight_mul_gyFreq (by omega),
      norm_mul, norm_mul, Complex.norm_natCast]
    exact div_le_self (by positivity) (by linarith)
  have hE_nn : 0 ≤ Real.exp E_err - 1 := by
    have : 0 ≤ E_err := by positivity
    linarith [Real.add_one_le_exp E_err]
  change ‖((((W.totient : ℝ) / (W : ℝ) * Lr) ^ t : ℝ) : ℂ) *
      ((∏ i : Fin t, gyWeight m (ξ i).1 * gyWeight m (ξ i).2) *
        sieveDirichletSum c W b N q z z') -
      ∏ i : Fin t,
        (gyWeight m (ξ i).1 * gyWeight m (ξ i).2 *
          ((gyFreq (ξ i).1 * gyFreq (ξ i).2) / (gyFreq (ξ i).1 + gyFreq (ξ i).2)))‖ ≤ _
  rw [hdiff_eq, norm_mul, norm_mul]
  calc _ ≤ ‖∏ i : Fin t, gyWeight m (ξ i).1 * gyWeight m (ξ i).2‖ * ‖((Lr ^ t : ℝ) : ℂ)‖ *
          (‖∏ i : Fin t, P i‖ * (Real.exp E_err - 1)) :=
        mul_le_mul_of_nonneg_left hGP (by positivity)
    _ = ‖(∏ i : Fin t, gyWeight m (ξ i).1 * gyWeight m (ξ i).2) *
          (((Lr ^ t : ℝ) : ℂ) * (∏ i : Fin t, P i))‖ * (Real.exp E_err - 1) := by
        rw [norm_mul, norm_mul]; ring
    _ = ‖∏ i : Fin t,
          (gyWeight m (ξ i).1 * gyWeight m (ξ i).2 *
            ((gyFreq (ξ i).1 * gyFreq (ξ i).2) / (gyFreq (ξ i).1 + gyFreq (ξ i).2)))‖ *
          (Real.exp E_err - 1) := by
        rw [hLrP, ← Finset.prod_mul_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_right htarget_le hE_nn

private lemma core_integral_bound {t : ℕ} {f_main f_target : (Fin t → ℝ × ℝ) → ℂ}
    {g1 : ℝ → ℝ} {S : Set (Fin t → ℝ × ℝ)} {J1 E_err : ℝ}
    (hf_int : Integrable (fun ξ ↦ f_main ξ - f_target ξ))
    (hg1_nn : ∀ x, 0 ≤ g1 x) (hg1_int : Integrable g1) (hg1_eq : ∫ x : ℝ, g1 x = J1)
    (hS_meas : MeasurableSet S) (hE_nn : 0 ≤ Real.exp E_err - 1)
    (hpt : ∀ ξ ∈ S, ‖f_main ξ - f_target ξ‖ ≤
      (∏ i : Fin t, g1 (ξ i).1 * g1 (ξ i).2) * (Real.exp E_err - 1)) :
    ‖∫ ξ in S, (f_main ξ - f_target ξ)‖ ≤ J1 ^ (2 * t) * (Real.exp E_err - 1) := by
  have hdom_int : Integrable (fun ξ : Fin t → ℝ × ℝ ↦
      (∏ i : Fin t, g1 (ξ i).1 * g1 (ξ i).2) * (Real.exp E_err - 1)) :=
    (Integrable.fintype_prod (E := ℝ × ℝ)
      (fun _ : Fin t ↦ hg1_int.mul_prod hg1_int)).mul_const _
  have hdom_eval :
      ∫ ξ : Fin t → ℝ × ℝ,
        (∏ i : Fin t, g1 (ξ i).1 * g1 (ξ i).2) * (Real.exp E_err - 1) =
        J1 ^ (2 * t) * (Real.exp E_err - 1) := by
    rw [MeasureTheory.integral_mul_const,
      MeasureTheory.integral_fintype_prod_volume_eq_pow (E := ℝ × ℝ)
        (fun p : ℝ × ℝ ↦ g1 p.1 * g1 p.2)]
    have hpair := MeasureTheory.integral_prod_mul
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) g1 g1
    rw [Measure.volume_eq_prod, hpair, hg1_eq, Fintype.card_fin, ← sq, ← pow_mul]
  calc ‖∫ ξ in S, (f_main ξ - f_target ξ)‖
      ≤ ∫ ξ in S, ‖f_main ξ - f_target ξ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ξ in S, (∏ i : Fin t, g1 (ξ i).1 * g1 (ξ i).2) * (Real.exp E_err - 1) :=
        setIntegral_mono_on hf_int.norm.integrableOn hdom_int.integrableOn hS_meas hpt
    _ ≤ ∫ ξ : Fin t → ℝ × ℝ, (∏ i : Fin t, g1 (ξ i).1 * g1 (ξ i).2) * (Real.exp E_err - 1) :=
        setIntegral_le_integral hdom_int (Filter.Eventually.of_forall fun ξ ↦
          mul_nonneg (Finset.prod_nonneg fun _ _ ↦ mul_nonneg (hg1_nn _) (hg1_nn _)) hE_nn)
    _ = J1 ^ (2 * t) * (Real.exp E_err - 1) := hdom_eval

private lemma tail_integral_bound {T t : ℕ} {f_main f_target : (Fin t → ℝ × ℝ) → ℂ}
    {Lr : ℝ} (ht : t ≤ T) (hlogR_ge : (1 : ℝ) ≤ Lr)
    (hf_main_int : Integrable f_main) (hf_target_int : Integrable f_target)
    (hf_main_bound : ∀ ξ : Fin t → ℝ × ℝ,
      ‖f_main ξ‖ ≤ ((3 : ℝ) ^ (3 * t) * Lr ^ (4 * t) * Real.exp ((4 : ℝ) ^ t)) *
        (∏ i : Fin t, ‖gyWeight (16 * T + 4) (ξ i).1‖ * ‖gyWeight (16 * T + 4) (ξ i).2‖))
    (hf_target_bound : ∀ ξ : Fin t → ℝ × ℝ,
      ‖f_target ξ‖ ≤ ∏ i : Fin t,
        (((16 * T + 4 : ℕ) : ℝ) * ‖gyWeight (16 * T + 4 - 1) (ξ i).1‖) *
        (((16 * T + 4 : ℕ) : ℝ) * ‖gyWeight (16 * T + 4 - 1) (ξ i).2‖)) :
    let m : ℕ := 16 * T + 4
    let M : ℝ := Real.sqrt (Real.sqrt Lr)
    let J0 : ℝ := ∫ x : ℝ, ‖gyWeight m x‖
    let J1 : ℝ := (m : ℝ) * ∫ x : ℝ, ‖gyWeight (m - 1) x‖
    let S : Set (Fin t → ℝ × ℝ) := {ξ | ∀ i, |(ξ i).1| ≤ M ∧ |(ξ i).2| ≤ M}
    ‖∫ ξ in Sᶜ, (f_main ξ - f_target ξ)‖ ≤
      (3 : ℝ) ^ (3 * t) * Real.exp ((4 : ℝ) ^ t) * (2 * (t : ℝ) * J0 ^ (2 * t - 1)) *
        ((2 * (Nat.factorial m : ℝ) * Real.exp 1) /
          ((2 * Real.pi) ^ (m + 1) * (m : ℝ))) * Lr⁻¹ +
      (2 * (t : ℝ) * J1 ^ (2 * t - 1)) * (m : ℝ) *
        ((2 * (Nat.factorial (m - 1) : ℝ) * Real.exp 1) /
          ((2 * Real.pi) ^ m * ((m - 1 : ℕ) : ℝ) * M ^ (m - 1))) := by
  intro m M J0 J1 S
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hm1_2 : 2 ≤ m - 1 := by omega
  have hLr_pos : 0 < Lr := lt_of_lt_of_le zero_lt_one hlogR_ge
  have hsqrt_pos : 0 < Real.sqrt Lr := Real.sqrt_pos.mpr hLr_pos
  have hM_ge1 : 1 ≤ M := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hlogR_ge)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  have hM_4 : M ^ 4 = Lr := by
    calc M ^ 4 = (M ^ 2) ^ 2 := by ring
      _ = (Real.sqrt Lr) ^ 2 := by rw [Real.sq_sqrt hsqrt_pos.le]
      _ = Lr := Real.sq_sqrt hLr_pos.le
  have hS_meas : MeasurableSet S := by
    have heq : S = ⋂ i : Fin t,
        ((fun ξ : Fin t → ℝ × ℝ ↦ |(ξ i).1|) ⁻¹' Set.Iic M) ∩
        ((fun ξ : Fin t → ℝ × ℝ ↦ |(ξ i).2|) ⁻¹' Set.Iic M) := by ext ξ; simp [S]
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.inter ?_ ?_
    · exact measurableSet_Iic.preimage (continuous_abs.comp
        (continuous_fst.comp (continuous_apply i :
          Continuous fun ξ : Fin t → ℝ × ℝ ↦ ξ i))).measurable
    · exact measurableSet_Iic.preimage (continuous_abs.comp
        (continuous_snd.comp (continuous_apply i :
          Continuous fun ξ : Fin t → ℝ × ℝ ↦ ξ i))).measurable
  let g1 : ℝ → ℝ := fun x ↦ (m : ℝ) * ‖gyWeight (m - 1) x‖
  have hg1_nn : ∀ x, 0 ≤ g1 x := fun x ↦ by dsimp [g1]; positivity
  have hg1_int : Integrable g1 := (integrable_gyWeight (by omega)).norm.const_mul (m : ℝ)
  have hg1_integral : ∫ x : ℝ, g1 x = J1 := MeasureTheory.integral_const_mul _ _
  have htail_main :
      ∫ ξ in Sᶜ, ‖f_main ξ‖ ≤
        (3 : ℝ) ^ (3 * t) * Real.exp ((4 : ℝ) ^ t) * (2 * (t : ℝ) * J0 ^ (2 * t - 1)) *
          ((2 * (Nat.factorial m : ℝ) * Real.exp 1) /
            ((2 * Real.pi) ^ (m + 1) * (m : ℝ))) * Lr⁻¹ := by
    have h1 : ∫ ξ in Sᶜ, ‖f_main ξ‖ ≤
        ((3 : ℝ) ^ (3 * t) * Lr ^ (4 * t) * Real.exp ((4 : ℝ) ^ t)) *
          ∫ ξ in Sᶜ, (∏ i : Fin t,
            ‖gyWeight m (ξ i).1‖ * ‖gyWeight m (ξ i).2‖) := by
      rw [← MeasureTheory.integral_const_mul]
      exact setIntegral_mono_on hf_main_int.norm.integrableOn
        ((integrable_gyWeight_prod hm1 t).const_mul _).integrableOn hS_meas.compl
        fun ξ _ ↦ hf_main_bound ξ
    have h2 := setIntegral_tail_prod_le (fun x ↦ norm_nonneg (gyWeight m x))
      (integrable_gyWeight hm1).norm t M
    have h3 := setIntegral_norm_gyWeight_tail_le hm2 hM_pos
    have hMm : M ^ m = Lr ^ (4 * T + 1) := by
      rw [show m = 4 * (4 * T + 1) by omega, pow_mul, hM_4]
    have hpow_div : Lr ^ (4 * t) / M ^ m ≤ Lr⁻¹ := by
      rw [hMm, div_le_iff₀ (pow_pos hLr_pos _)]
      have hpow_le : Lr ^ (4 * t + 1) ≤ Lr ^ (4 * T + 1) :=
        pow_le_pow_right₀ hlogR_ge (by omega)
      have hne : Lr ≠ 0 := hLr_pos.ne'
      calc Lr ^ (4 * t) = Lr⁻¹ * Lr ^ (4 * t + 1) := by rw [pow_succ]; field_simp [hne]
        _ ≤ Lr⁻¹ * Lr ^ (4 * T + 1) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
    have hJ0_nn : 0 ≤ J0 := integral_nonneg fun _ ↦ norm_nonneg _
    have hcomb :
        ((3 : ℝ) ^ (3 * t) * Lr ^ (4 * t) * Real.exp ((4 : ℝ) ^ t)) *
          (2 * (t : ℝ) * J0 ^ (2 * t - 1) *
            ((2 * (Nat.factorial m : ℝ) * Real.exp 1) /
              ((2 * Real.pi) ^ (m + 1) * (m : ℝ) * M ^ m))) ≤
        (3 : ℝ) ^ (3 * t) * Real.exp ((4 : ℝ) ^ t) * (2 * (t : ℝ) * J0 ^ (2 * t - 1)) *
          ((2 * (Nat.factorial m : ℝ) * Real.exp 1) /
            ((2 * Real.pi) ^ (m + 1) * (m : ℝ))) * Lr⁻¹ := by
      have hrew :
          ((3 : ℝ) ^ (3 * t) * Lr ^ (4 * t) * Real.exp ((4 : ℝ) ^ t)) *
            (2 * (t : ℝ) * J0 ^ (2 * t - 1) *
              ((2 * (Nat.factorial m : ℝ) * Real.exp 1) /
                ((2 * Real.pi) ^ (m + 1) * (m : ℝ) * M ^ m))) =
          (3 : ℝ) ^ (3 * t) * Real.exp ((4 : ℝ) ^ t) * (2 * (t : ℝ) * J0 ^ (2 * t - 1)) *
            ((2 * (Nat.factorial m : ℝ) * Real.exp 1) /
              ((2 * Real.pi) ^ (m + 1) * (m : ℝ))) * (Lr ^ (4 * t) / M ^ m) := by ring
      rw [hrew]; exact mul_le_mul_of_nonneg_left hpow_div (by positivity)
    exact h1.trans ((mul_le_mul_of_nonneg_left
      (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) (by positivity)).trans hcomb)
  have htail_target :
      ∫ ξ in Sᶜ, ‖f_target ξ‖ ≤
        (2 * (t : ℝ) * J1 ^ (2 * t - 1)) * (m : ℝ) *
          ((2 * (Nat.factorial (m - 1) : ℝ) * Real.exp 1) /
            ((2 * Real.pi) ^ m * ((m - 1 : ℕ) : ℝ) * M ^ (m - 1))) := by
    have h1 : ∫ ξ in Sᶜ, ‖f_target ξ‖ ≤
        ∫ ξ in Sᶜ, (∏ i : Fin t, g1 (ξ i).1 * g1 (ξ i).2) :=
      setIntegral_mono_on hf_target_int.norm.integrableOn
        (Integrable.fintype_prod (E := ℝ × ℝ)
          (fun _ : Fin t ↦ hg1_int.mul_prod hg1_int)).integrableOn hS_meas.compl
        fun ξ _ ↦ hf_target_bound ξ
    have h2 := setIntegral_tail_prod_le hg1_nn hg1_int t M
    rw [hg1_integral] at h2
    have h3 : ∫ x in {x : ℝ | M < |x|}, g1 x ≤
        (m : ℝ) * ((2 * (Nat.factorial (m - 1) : ℝ) * Real.exp 1) /
          ((2 * Real.pi) ^ m * ((m - 1 : ℕ) : ℝ) * M ^ (m - 1))) := by
      dsimp only [g1]
      rw [MeasureTheory.integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
      simpa [Nat.sub_add_cancel hm1] using setIntegral_norm_gyWeight_tail_le hm1_2 hM_pos
    have hJ1_nn : 0 ≤ J1 :=
      mul_nonneg (Nat.cast_nonneg m) (integral_nonneg fun _ ↦ norm_nonneg _)
    calc ∫ ξ in Sᶜ, ‖f_target ξ‖
        ≤ 2 * (t : ℝ) * J1 ^ (2 * t - 1) * ∫ x in {x : ℝ | M < |x|}, g1 x := h1.trans h2
      _ ≤ 2 * (t : ℝ) * J1 ^ (2 * t - 1) * ((m : ℝ) *
            ((2 * (Nat.factorial (m - 1) : ℝ) * Real.exp 1) /
              ((2 * Real.pi) ^ m * ((m - 1 : ℕ) : ℝ) * M ^ (m - 1)))) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  calc ‖∫ ξ in Sᶜ, (f_main ξ - f_target ξ)‖
      ≤ ∫ ξ in Sᶜ, ‖f_main ξ - f_target ξ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ξ in Sᶜ, (‖f_main ξ‖ + ‖f_target ξ‖) :=
        setIntegral_mono_on (hf_main_int.sub hf_target_int).norm.integrableOn
          (hf_main_int.norm.add hf_target_int.norm).integrableOn hS_meas.compl
          fun ξ _ ↦ norm_sub_le _ _
    _ = (∫ ξ in Sᶜ, ‖f_main ξ‖) + (∫ ξ in Sᶜ, ‖f_target ξ‖) :=
        MeasureTheory.integral_add hf_main_int.norm.integrableOn hf_target_int.norm.integrableOn
    _ ≤ _ := add_le_add htail_main htail_target

/-- Uniform evaluation of the normalized `2t`-fold Goldston–Yıldırım integral against
`(gyNormConst m) ^ t` for `m = 16 * T + 4` and `t ≤ T`, with an explicit error bound that tends
to `0` uniformly in `N`, `q`, `b`, and `c` as `w → ∞` and then `R → ∞`. -/
theorem norm_integral_sieveDirichletSum_sub_pow_le {D T t L W b w R : ℕ}
    (c : Fin t → Fin D → ℤ) (N : ℕ) (q : Fin t → ℤ)
    (ht : t ≤ T) (hw1 : 1 ≤ w) (hw : 2 * L ^ 2 ≤ w)
    (hW1 : 1 ≤ W) (hW_dvd : ∀ p, p.Prime → p ≤ w → p ∣ W) (hbW : Nat.Coprime b W)
    (hnz : ∀ i, ∃ a, c i a ≠ 0)
    (hlin : ∀ i j, i ≠ j → ∃ a b, c i a * c j b ≠ c i b * c j a)
    (hcL : ∀ r a, |c r a| ≤ L) (hR : 2 ≤ R) (hlogR_ge : (1 : ℝ) ≤ Real.log (R : ℝ))
    (hsqrt_ge : (768 : ℝ) ≤ Real.sqrt (Real.log (R : ℝ))) :
    let m : ℕ := 16 * T + 4
    let Lr : ℝ := Real.log (R : ℝ)
    let M : ℝ := Real.sqrt (Real.sqrt Lr)
    let J0 : ℝ := ∫ x : ℝ, ‖gyWeight m x‖
    let J1 : ℝ := (m : ℝ) * ∫ x : ℝ, ‖gyWeight (m - 1) x‖
    ‖((((W.totient : ℝ) / (W : ℝ) * Lr) ^ t : ℝ) : ℂ) *
        (∫ ξ : Fin t → ℝ × ℝ,
          (∏ i : Fin t, gyWeight m (ξ i).1 * gyWeight m (ξ i).2) *
            sieveDirichletSum c W b N q
              (fun i ↦ gyScaledFreq R (ξ i).1) (fun i ↦ gyScaledFreq R (ξ i).2)) -
        (gyNormConst m : ℂ) ^ t‖ ≤
      J1 ^ (2 * t) *
        (Real.exp ((384 * (t : ℝ)) / Real.sqrt Lr +
          4096 * (W : ℝ) * (t : ℝ) / Lr +
          10 * ((t : ℝ) + 1) * (30 : ℝ) ^ t / (w : ℝ)) - 1) +
      (3 : ℝ) ^ (3 * t) * Real.exp ((4 : ℝ) ^ t) * (2 * (t : ℝ) * J0 ^ (2 * t - 1)) *
        ((2 * (Nat.factorial m : ℝ) * Real.exp 1) /
          ((2 * Real.pi) ^ (m + 1) * (m : ℝ))) * Lr⁻¹ +
      (2 * (t : ℝ) * J1 ^ (2 * t - 1)) * (m : ℝ) *
        ((2 * (Nat.factorial (m - 1) : ℝ) * Real.exp 1) /
          ((2 * Real.pi) ^ m * ((m - 1 : ℕ) : ℝ) * M ^ (m - 1))) := by
  intro m Lr M J0 J1
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hLr_pos : 0 < Lr := lt_of_lt_of_le zero_lt_one hlogR_ge
  set σ : ℝ := Lr⁻¹
  have hσ_pos : 0 < σ := inv_pos.mpr hLr_pos
  have htot_le1 : (W.totient : ℝ) / (W : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr hW1)]; exact_mod_cast Nat.totient_le W
  have htot_nn : 0 ≤ (W.totient : ℝ) / (W : ℝ) := by positivity
  let f_main : (Fin t → ℝ × ℝ) → ℂ := fun ξ ↦
    ((((W.totient : ℝ) / (W : ℝ) * Lr) ^ t : ℝ) : ℂ) *
      ((∏ i : Fin t, gyWeight m (ξ i).1 * gyWeight m (ξ i).2) *
        sieveDirichletSum c W b N q
          (fun i ↦ gyScaledFreq R (ξ i).1) (fun i ↦ gyScaledFreq R (ξ i).2))
  let f_target : (Fin t → ℝ × ℝ) → ℂ := fun ξ ↦
    ∏ i : Fin t,
      (gyWeight m (ξ i).1 * gyWeight m (ξ i).2 *
        ((gyFreq (ξ i).1 * gyFreq (ξ i).2) / (gyFreq (ξ i).1 + gyFreq (ξ i).2)))
  have hG_bound : ∀ ξ : Fin t → ℝ × ℝ,
      ‖sieveDirichletSum c W b N q
        (fun i ↦ gyScaledFreq R (ξ i).1) (fun i ↦ gyScaledFreq R (ξ i).2)‖ ≤
      (3 : ℝ) ^ (3 * t) * Lr ^ (3 * t) * Real.exp ((4 : ℝ) ^ t) := by
    intro ξ
    have h1 := norm_sieveDirichletSum_le c N q hw hW_dvd hbW hnz hlin hcL hσ_pos
      (z := fun i ↦ gyScaledFreq R (ξ i).1) (z' := fun i ↦ gyScaledFreq R (ξ i).2)
      (fun i ↦ le_of_eq (gyScaledFreq_re hR _).symm)
      (fun i ↦ le_of_eq (gyScaledFreq_re hR _).symm)
    have hσ_le : 1 + σ + σ⁻¹ ≤ 3 * Lr := by
      have hinv_le : σ ≤ Lr := (inv_le_one_of_one_le₀ hlogR_ge).trans hlogR_ge
      have hinv2 : σ⁻¹ = Lr := inv_inv Lr
      linarith
    have hpow : (1 + σ + σ⁻¹) ^ (3 * t) ≤ (3 : ℝ) ^ (3 * t) * Lr ^ (3 * t) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hσ_le _
    exact h1.trans (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le)
  have hf_main_bound : ∀ ξ : Fin t → ℝ × ℝ,
      ‖f_main ξ‖ ≤
        ((3 : ℝ) ^ (3 * t) * Lr ^ (4 * t) * Real.exp ((4 : ℝ) ^ t)) *
          (∏ i : Fin t, ‖gyWeight m (ξ i).1‖ * ‖gyWeight m (ξ i).2‖) := by
    intro ξ
    dsimp only [f_main]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_prod]
    simp_rw [norm_mul]
    have hpref : ((W.totient : ℝ) / (W : ℝ) * Lr) ^ t ≤ Lr ^ t :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) t
    have hmul : ((W.totient : ℝ) / (W : ℝ) * Lr) ^ t *
        ‖sieveDirichletSum c W b N q
          (fun i ↦ gyScaledFreq R (ξ i).1) (fun i ↦ gyScaledFreq R (ξ i).2)‖ ≤
        (3 : ℝ) ^ (3 * t) * Lr ^ (4 * t) * Real.exp ((4 : ℝ) ^ t) := by
      calc _ ≤ Lr ^ t * ((3 : ℝ) ^ (3 * t) * Lr ^ (3 * t) * Real.exp ((4 : ℝ) ^ t)) :=
            mul_le_mul hpref (hG_bound ξ) (norm_nonneg _) (by positivity)
        _ = (3 : ℝ) ^ (3 * t) * (Lr ^ t * Lr ^ (3 * t)) * Real.exp ((4 : ℝ) ^ t) := by ring
        _ = (3 : ℝ) ^ (3 * t) * Lr ^ (4 * t) * Real.exp ((4 : ℝ) ^ t) := by
            rw [← pow_add, show t + 3 * t = 4 * t by omega]
    have hprod_nn : 0 ≤ ∏ i : Fin t, ‖gyWeight m (ξ i).1‖ * ‖gyWeight m (ξ i).2‖ :=
      Finset.prod_nonneg fun _ _ ↦ by positivity
    calc _ = ((W.totient : ℝ) / (W : ℝ) * Lr) ^ t *
          ‖sieveDirichletSum c W b N q
            (fun i ↦ gyScaledFreq R (ξ i).1) (fun i ↦ gyScaledFreq R (ξ i).2)‖ *
          (∏ i : Fin t, ‖gyWeight m (ξ i).1‖ * ‖gyWeight m (ξ i).2‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hmul hprod_nn
  have hf_main_int : Integrable f_main := by
    refine ((integrable_gyWeight_prod hm1 t).const_mul
      ((3 : ℝ) ^ (3 * t) * Lr ^ (4 * t) * Real.exp ((4 : ℝ) ^ t))).mono' ?_ ?_
    · refine AEStronglyMeasurable.const_mul ?_ _
      have hcont : Continuous fun ξ : Fin t → ℝ × ℝ ↦
          ∏ i : Fin t, gyWeight m (ξ i).1 * gyWeight m (ξ i).2 :=
        continuous_finsetProd _ fun i _ ↦
          ((continuous_gyWeight m).comp
            (continuous_fst.comp (continuous_apply i :
              Continuous fun ξ : Fin t → ℝ × ℝ ↦ ξ i))).mul
            ((continuous_gyWeight m).comp
              (continuous_snd.comp (continuous_apply i :
                Continuous fun ξ : Fin t → ℝ × ℝ ↦ ξ i)))
      exact hcont.aestronglyMeasurable.mul
        (aestronglyMeasurable_sieveDirichletSum c N q hR hw hW_dvd hbW hnz hlin hcL)
    · exact Filter.Eventually.of_forall hf_main_bound
  let g1 : ℝ → ℝ := fun x ↦ (m : ℝ) * ‖gyWeight (m - 1) x‖
  have hg1_eq : ∀ x : ℝ, ‖gyFreq x * gyWeight m x‖ = g1 x := fun x ↦ by
    rw [gyWeight_mul_gyFreq (by omega), norm_mul, Complex.norm_natCast]
  have hg1_nn : ∀ x, 0 ≤ g1 x := fun x ↦ by dsimp [g1]; positivity
  have hg1_int : Integrable g1 := (integrable_gyWeight (by omega)).norm.const_mul (m : ℝ)
  have hg1_integral : ∫ x : ℝ, g1 x = J1 := MeasureTheory.integral_const_mul _ _
  have hf_target_bound : ∀ ξ : Fin t → ℝ × ℝ,
      ‖f_target ξ‖ ≤ ∏ i : Fin t, g1 (ξ i).1 * g1 (ξ i).2 := by
    intro ξ
    dsimp only [f_target]
    rw [norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
    have hre : (2 : ℝ) ≤ ‖gyFreq (ξ i).1 + gyFreq (ξ i).2‖ := by
      have := Complex.re_le_norm (gyFreq (ξ i).1 + gyFreq (ξ i).2)
      simp only [Complex.add_re, gyFreq_re] at this; linarith
    have hrew : gyWeight m (ξ i).1 * gyWeight m (ξ i).2 *
          ((gyFreq (ξ i).1 * gyFreq (ξ i).2) / (gyFreq (ξ i).1 + gyFreq (ξ i).2)) =
        (gyFreq (ξ i).1 * gyWeight m (ξ i).1) * (gyFreq (ξ i).2 * gyWeight m (ξ i).2) /
          (gyFreq (ξ i).1 + gyFreq (ξ i).2) := by ring
    rw [hrew, norm_div, norm_mul, hg1_eq, hg1_eq]
    exact div_le_self (by positivity) (by linarith)
  have hf_target_int : Integrable f_target := by
    refine (Integrable.fintype_prod (E := ℝ × ℝ)
      (fun _ : Fin t ↦ hg1_int.mul_prod hg1_int)).mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable (continuous_finsetProd _ fun i _ ↦ ?_)
      have h1i : Continuous fun ξ : Fin t → ℝ × ℝ ↦ (ξ i).1 :=
        continuous_fst.comp (continuous_apply i : Continuous fun ξ : Fin t → ℝ × ℝ ↦ ξ i)
      have h2i : Continuous fun ξ : Fin t → ℝ × ℝ ↦ (ξ i).2 :=
        continuous_snd.comp (continuous_apply i : Continuous fun ξ : Fin t → ℝ × ℝ ↦ ξ i)
      have hc1 := ((continuous_gyWeight m).comp h1i).mul ((continuous_gyWeight m).comp h2i)
      have hc2 : Continuous fun ξ : Fin t → ℝ × ℝ ↦
          (gyFreq (ξ i).1 * gyFreq (ξ i).2) / (gyFreq (ξ i).1 + gyFreq (ξ i).2) :=
        Continuous.div
          ((continuous_gyFreq.comp h1i).mul (continuous_gyFreq.comp h2i))
          ((continuous_gyFreq.comp h1i).add (continuous_gyFreq.comp h2i))
          fun ξ h ↦ by have hre := congrArg Complex.re h; simp [gyFreq_re] at hre
      exact hc1.mul hc2
    · exact Filter.Eventually.of_forall hf_target_bound
  have hlhs_eq :
      ((((W.totient : ℝ) / (W : ℝ) * Lr) ^ t : ℝ) : ℂ) *
          (∫ ξ : Fin t → ℝ × ℝ,
            (∏ i : Fin t, gyWeight m (ξ i).1 * gyWeight m (ξ i).2) *
              sieveDirichletSum c W b N q
                (fun i ↦ gyScaledFreq R (ξ i).1) (fun i ↦ gyScaledFreq R (ξ i).2)) -
        (gyNormConst m : ℂ) ^ t =
      ∫ ξ : Fin t → ℝ × ℝ, (f_main ξ - f_target ξ) := by
    rw [MeasureTheory.integral_sub hf_main_int hf_target_int, gyMainTarget_eq_pow hm2 t,
      ← MeasureTheory.integral_const_mul]
  rw [hlhs_eq]
  let S : Set (Fin t → ℝ × ℝ) := {ξ | ∀ i, |(ξ i).1| ≤ M ∧ |(ξ i).2| ≤ M}
  have hS_meas : MeasurableSet S := by
    have heq : S = ⋂ i : Fin t,
        ((fun ξ : Fin t → ℝ × ℝ ↦ |(ξ i).1|) ⁻¹' Set.Iic M) ∩
        ((fun ξ : Fin t → ℝ × ℝ ↦ |(ξ i).2|) ⁻¹' Set.Iic M) := by ext ξ; simp [S]
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.inter ?_ ?_
    · exact measurableSet_Iic.preimage (continuous_abs.comp
        (continuous_fst.comp (continuous_apply i :
          Continuous fun ξ : Fin t → ℝ × ℝ ↦ ξ i))).measurable
    · exact measurableSet_Iic.preimage (continuous_abs.comp
        (continuous_snd.comp (continuous_apply i :
          Continuous fun ξ : Fin t → ℝ × ℝ ↦ ξ i))).measurable
  have hsplit_int :
      ∫ ξ, (f_main ξ - f_target ξ) =
        (∫ ξ in S, (f_main ξ - f_target ξ)) + (∫ ξ in Sᶜ, (f_main ξ - f_target ξ)) := by
    have h := MeasureTheory.setIntegral_union (f := fun ξ ↦ f_main ξ - f_target ξ)
      disjoint_compl_right hS_meas.compl
      (hf_main_int.sub hf_target_int).integrableOn
      (hf_main_int.sub hf_target_int).integrableOn
    simpa only [Set.union_compl_self, setIntegral_univ] using h
  rw [hsplit_int]
  set E_err : ℝ := (384 * (t : ℝ)) / Real.sqrt Lr +
    4096 * (W : ℝ) * (t : ℝ) / Lr + 10 * ((t : ℝ) + 1) * (30 : ℝ) ^ t / (w : ℝ)
  have hE_nn : 0 ≤ Real.exp E_err - 1 := by
    have : 0 ≤ E_err := by positivity
    linarith [Real.add_one_le_exp E_err]
  have hcore_int := core_integral_bound (hf_main_int.sub hf_target_int) hg1_nn hg1_int
    hg1_integral hS_meas hE_nn (fun ξ hξ ↦
      core_pt_bound c N q hm2 hw1 hw hW1 hW_dvd hbW hnz hlin hcL hR hlogR_ge hsqrt_ge hξ)
  have htail_int := tail_integral_bound ht hlogR_ge hf_main_int hf_target_int hf_main_bound
    hf_target_bound
  calc ‖(∫ ξ in S, (f_main ξ - f_target ξ)) + (∫ ξ in Sᶜ, (f_main ξ - f_target ξ))‖
      ≤ ‖∫ ξ in S, (f_main ξ - f_target ξ)‖ +
          ‖∫ ξ in Sᶜ, (f_main ξ - f_target ξ)‖ := norm_add_le _ _
    _ ≤ _ := by linarith

/-! ### Section 5: Fixed-Box, Fixed-Wraparound Correlation Theorem -/

private lemma prod_sum_eq_sum_piFinset {t : ℕ} {α : Type*}
    (S : Finset α) (f : Fin t → α → ℝ) :
    (∏ i : Fin t, ∑ a ∈ S, f i a) =
      ∑ g ∈ Fintype.piFinset (fun _ : Fin t ↦ S), ∏ i : Fin t, f i (g i) := by
  rw [Finset.prod_sum]
  refine Finset.sum_bij (fun (g : ∀ i ∈ (Finset.univ : Finset (Fin t)), α) _ i ↦
      g i (Finset.mem_univ i)) ?_ ?_ ?_ ?_
  · intro g hg
    rw [Fintype.mem_piFinset]
    exact fun i ↦ Finset.mem_pi.mp hg i (Finset.mem_univ i)
  · intro g₁ _ g₂ _ h
    funext i hi
    exact congrFun h i
  · intro g hg
    refine ⟨fun i _ ↦ g i, ?_, rfl⟩
    rw [Finset.mem_pi]
    exact fun i _ ↦ Fintype.mem_piFinset.mp hg i
  · intro g _
    exact Finset.prod_attach Finset.univ (fun i ↦ f i (g i (Finset.mem_univ i)))

private lemma boxAvg_gyMajorantInt_eq_sum {D t m W R : ℕ} (c : Fin t → Fin D → ℤ)
    (b N : ℕ) (q : Fin t → ℤ) (lo : Fin D → ℕ) (H : ℕ) :
    ((H : ℝ) ^ D)⁻¹ *
      (∑ v ∈ latticeBox lo H, ∏ i : Fin t,
        gyMajorantInt m W R ((W : ℤ) * (∑ a : Fin D, c i a * (v a : ℤ)) + (b : ℤ) -
          (W : ℤ) * (N : ℤ) * q i)) =
    ((gyNormConst m)⁻¹ * ((W.totient : ℝ) / (W : ℝ)) * Real.log R) ^ t *
      ∑ dd ∈ (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R) ×ˢ
          (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R),
        ((((latticeBox lo H).filter (fun v : Fin D → ℕ ↦
          ∀ i : Fin t,
            (dd.1 i : ℤ) ∣ ((W : ℤ) * (∑ a : Fin D, c i a * (v a : ℤ)) + (b : ℤ) -
              (W : ℤ) * (N : ℤ) * q i) ∧
            (dd.2 i : ℤ) ∣ ((W : ℤ) * (∑ a : Fin D, c i a * (v a : ℤ)) + (b : ℤ) -
              (W : ℤ) * (N : ℤ) * q i))).card : ℝ) / ((H : ℝ) ^ D)) *
        ∏ i : Fin t,
          ((ArithmeticFunction.moebius (dd.1 i) : ℝ) *
            gyCutoff m (Real.log (dd.1 i : ℝ) / Real.log (R : ℝ))) *
          ((ArithmeticFunction.moebius (dd.2 i) : ℝ) *
            gyCutoff m (Real.log (dd.2 i : ℝ) / Real.log (R : ℝ))) := by
  let Lval : (Fin D → ℕ) → Fin t → ℤ := fun v i ↦
    (W : ℤ) * (∑ a : Fin D, c i a * (v a : ℤ)) + (b : ℤ) - (W : ℤ) * (N : ℤ) * q i
  let w : ℕ → ℝ := fun d ↦
    (ArithmeticFunction.moebius d : ℝ) * gyCutoff m (Real.log (d : ℝ) / Real.log (R : ℝ))
  have hexpand_v : ∀ v ∈ latticeBox lo H,
      (∏ i : Fin t, (intSieveDivisorSum R (gyCutoff m) (Lval v i)) ^ 2) =
      ∑ dd ∈ (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R) ×ˢ
          (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R),
        (if ∀ i : Fin t, (dd.1 i : ℤ) ∣ Lval v i ∧ (dd.2 i : ℤ) ∣ Lval v i
          then (1 : ℝ) else 0) * ∏ i : Fin t, w (dd.1 i) * w (dd.2 i) := by
    intro v _
    have hprod_one : (∏ i : Fin t, intSieveDivisorSum R (gyCutoff m) (Lval v i)) =
        ∑ d ∈ Fintype.piFinset (fun _ : Fin t ↦ Finset.Icc 1 R),
          ∏ i : Fin t, (if (d i : ℤ) ∣ Lval v i then w (d i) else 0) := by
      simp_rw [intSieveDivisorSum_def]
      exact prod_sum_eq_sum_piFinset (Finset.Icc 1 R)
        (fun i d ↦ if (d : ℤ) ∣ Lval v i then w d else 0)
    rw [Finset.prod_pow, sq, hprod_one, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun dd _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    split_ifs with hall
    · rw [one_mul]
      refine Finset.prod_congr rfl fun i _ ↦ by simp [(hall i).1, (hall i).2]
    · rw [zero_mul]
      push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      by_cases h1 : (dd.1 i₀ : ℤ) ∣ Lval v i₀
      · simp [h1, hi₀ h1]
      · simp [h1]
  have hprod_factor : ∀ v ∈ latticeBox lo H,
      (∏ i : Fin t, gyMajorantInt m W R (Lval v i)) =
        ((gyNormConst m)⁻¹ * ((W.totient : ℝ) / (W : ℝ)) * Real.log R) ^ t *
          ∏ i : Fin t, (intSieveDivisorSum R (gyCutoff m) (Lval v i)) ^ 2 := by
    intro v _
    simp only [gyMajorantInt_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, mul_pow]
  rw [Finset.sum_congr rfl hprod_factor, ← Finset.mul_sum, mul_left_comm]
  congr 1
  rw [Finset.sum_congr rfl hexpand_v, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun dd _ ↦ ?_
  rw [← Finset.sum_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← mul_assoc, div_eq_inv_mul]

private lemma box_discrepancy_err {D T t m W R N b H : ℕ} (c : Fin t → Fin D → ℤ)
    (q : Fin t → ℤ) (lo : Fin D → ℕ) {ε : ℝ}
    (ht : t ≤ T) (hW1 : 1 ≤ W) (hR2 : 2 ≤ R) (hHR : R ^ (4 * T + 1) ≤ H)
    (hc_ge1 : 1 ≤ gyNormConst m) (hLr_ge1 : 1 ≤ Real.log (R : ℝ))
    (hR1_bound : (D : ℝ) * (Real.log (R : ℝ)) ^ T / (R : ℝ) ≤ ε / 4) :
    |((gyNormConst m)⁻¹ * ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ)) ^ t *
        (∑ dd ∈ (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R) ×ˢ
            (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R),
          ((((latticeBox lo H).filter (fun v : Fin D → ℕ ↦
            ∀ i : Fin t,
              (dd.1 i : ℤ) ∣ ((W : ℤ) * (∑ a : Fin D, c i a * (v a : ℤ)) + (b : ℤ) -
                (W : ℤ) * (N : ℤ) * q i) ∧
              (dd.2 i : ℤ) ∣ ((W : ℤ) * (∑ a : Fin D, c i a * (v a : ℤ)) + (b : ℤ) -
                (W : ℤ) * (N : ℤ) * q i))).card : ℝ) / ((H : ℝ) ^ D)) *
          ∏ i : Fin t,
            ((ArithmeticFunction.moebius (dd.1 i) : ℝ) *
              gyCutoff m (Real.log (dd.1 i : ℝ) / Real.log (R : ℝ))) *
            ((ArithmeticFunction.moebius (dd.2 i) : ℝ) *
              gyCutoff m (Real.log (dd.2 i : ℝ) / Real.log (R : ℝ)))) -
      ((gyNormConst m)⁻¹ * ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ)) ^ t *
        (∑ dd ∈ (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R) ×ˢ
            (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R),
          localBeta c W b N q dd.1 dd.2 *
          ∏ i : Fin t,
            ((ArithmeticFunction.moebius (dd.1 i) : ℝ) *
              gyCutoff m (Real.log (dd.1 i : ℝ) / Real.log (R : ℝ))) *
            ((ArithmeticFunction.moebius (dd.2 i) : ℝ) *
              gyCutoff m (Real.log (dd.2 i : ℝ) / Real.log (R : ℝ))))| ≤ ε / 4 := by
  set Lr : ℝ := Real.log (R : ℝ)
  have hLr_pos : 0 < Lr := lt_of_lt_of_le zero_lt_one hLr_ge1
  have hc_pos : 0 < gyNormConst m := lt_of_lt_of_le zero_lt_one hc_ge1
  have hH1 : 1 ≤ H := le_trans (Nat.one_le_pow _ _ (by omega)) hHR
  set Sfin : Finset ((Fin t → ℕ) × (Fin t → ℕ)) :=
    (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R) ×ˢ
      (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R)
  let w_dd : ((Fin t → ℕ) × (Fin t → ℕ)) → ℝ := fun dd ↦
    ∏ i : Fin t,
      ((ArithmeticFunction.moebius (dd.1 i) : ℝ) * gyCutoff m (Real.log (dd.1 i : ℝ) / Lr)) *
      ((ArithmeticFunction.moebius (dd.2 i) : ℝ) * gyCutoff m (Real.log (dd.2 i : ℝ) / Lr))
  let freq_dd : ((Fin t → ℕ) × (Fin t → ℕ)) → ℝ := fun dd ↦
    (((latticeBox lo H).filter (fun v : Fin D → ℕ ↦
      ∀ i : Fin t,
        (dd.1 i : ℤ) ∣ ((W : ℤ) * (∑ a : Fin D, c i a * (v a : ℤ)) + (b : ℤ) -
          (W : ℤ) * (N : ℤ) * q i) ∧
        (dd.2 i : ℤ) ∣ ((W : ℤ) * (∑ a : Fin D, c i a * (v a : ℤ)) + (b : ℤ) -
          (W : ℤ) * (N : ℤ) * q i))).card : ℝ) / ((H : ℝ) ^ D)
  set pref : ℝ := ((gyNormConst m)⁻¹ * ((W.totient : ℝ) / (W : ℝ)) * Lr) ^ t
  have hpref_nn : 0 ≤ pref := by positivity
  have hpref_le : pref ≤ Lr ^ t := by
    have htot1 : (W.totient : ℝ) / (W : ℝ) ≤ 1 := by
      rw [div_le_one (Nat.cast_pos.mpr hW1)]; exact_mod_cast Nat.totient_le W
    have hc_inv : (gyNormConst m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc_ge1
    refine pow_le_pow_left₀ (by positivity) ?_ t
    have h1 : (gyNormConst m)⁻¹ * ((W.totient : ℝ) / (W : ℝ)) ≤ 1 :=
      (mul_le_mul hc_inv htot1 (by positivity) zero_le_one).trans_eq (one_mul 1)
    calc (gyNormConst m)⁻¹ * ((W.totient : ℝ) / (W : ℝ)) * Lr
        ≤ 1 * Lr := mul_le_mul_of_nonneg_right h1 hLr_pos.le
      _ = Lr := one_mul Lr
  have hw_dd_le1 : ∀ dd ∈ Sfin, |w_dd dd| ≤ 1 := by
    intro dd hdd
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hdd
    rw [Fintype.mem_piFinset] at h1 h2
    dsimp only [w_dd]
    rw [Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
    have hfac : ∀ n : ℕ, 1 ≤ n →
        |(ArithmeticFunction.moebius n : ℝ) * gyCutoff m (Real.log (n : ℝ) / Lr)| ≤ 1 := by
      intro n hn
      rw [abs_mul]
      have hμ : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
        by_cases hsq : Squarefree n
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp [abs_pow]
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
      have hχ0 : 0 ≤ gyCutoff m (Real.log (n : ℝ) / Lr) := gyCutoff_nonneg m _
      have hχ1 : gyCutoff m (Real.log (n : ℝ) / Lr) ≤ 1 :=
        gyCutoff_le_one m (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hn)) hLr_pos.le)
      rw [abs_of_nonneg hχ0]
      exact (mul_le_mul hμ hχ1 hχ0 zero_le_one).trans_eq (one_mul 1)
    rw [abs_mul]
    exact (mul_le_mul (hfac (dd.1 i) (Finset.mem_Icc.mp (h1 i)).1)
      (hfac (dd.2 i) (Finset.mem_Icc.mp (h2 i)).1) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  change |pref * (∑ dd ∈ Sfin, freq_dd dd * w_dd dd) -
      pref * (∑ dd ∈ Sfin, localBeta c W b N q dd.1 dd.2 * w_dd dd)| ≤ ε / 4
  rw [← mul_sub, abs_mul, abs_of_nonneg hpref_nn, ← Finset.sum_sub_distrib]
  have hsum_le :
      |∑ dd ∈ Sfin, (freq_dd dd * w_dd dd - localBeta c W b N q dd.1 dd.2 * w_dd dd)| ≤
      (R : ℝ) ^ (2 * t) * ((D : ℝ) * (R : ℝ) ^ (2 * t) / (H : ℝ)) := by
    calc _ ≤ ∑ dd ∈ Sfin, |freq_dd dd * w_dd dd - localBeta c W b N q dd.1 dd.2 * w_dd dd| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _dd ∈ Sfin, ((D : ℝ) * (R : ℝ) ^ (2 * t) / (H : ℝ)) := by
          refine Finset.sum_le_sum fun dd hdd ↦ ?_
          rw [← sub_mul, abs_mul]
          by_cases hsq : ∀ i, Squarefree (dd.1 i) ∧ Squarefree (dd.2 i)
          · obtain ⟨h1, h2⟩ := Finset.mem_product.mp hdd
            rw [Fintype.mem_piFinset] at h1 h2
            have hdisc := abs_boxCongr_sub_localBeta_le c W b N q hH1 lo hsq
              (fun i ↦ ⟨(Finset.mem_Icc.mp (h1 i)).2, (Finset.mem_Icc.mp (h2 i)).2⟩)
            calc |freq_dd dd - localBeta c W b N q dd.1 dd.2| * |w_dd dd|
                ≤ |freq_dd dd - localBeta c W b N q dd.1 dd.2| * 1 :=
                  mul_le_mul_of_nonneg_left (hw_dd_le1 dd hdd) (abs_nonneg _)
              _ = |freq_dd dd - localBeta c W b N q dd.1 dd.2| := mul_one _
              _ ≤ (D : ℝ) * (R : ℝ) ^ (2 * t) / (H : ℝ) := hdisc
          · have hw0 : w_dd dd = 0 := by
              push Not at hsq
              obtain ⟨i₀, hi₀⟩ := hsq
              dsimp only [w_dd]
              refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
              by_cases hs1 : Squarefree (dd.1 i₀)
              · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree (hi₀ hs1)]; simp
              · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs1]; simp
            rw [hw0, abs_zero, mul_zero]; positivity
      _ = (Sfin.card : ℝ) * ((D : ℝ) * (R : ℝ) ^ (2 * t) / (H : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (R : ℝ) ^ (2 * t) * ((D : ℝ) * (R : ℝ) ^ (2 * t) / (H : ℝ)) := by
          congr 1
          have hcard : Sfin.card = R ^ (2 * t) := by
            simp [Sfin, Finset.card_product, Fintype.card_piFinset, ← pow_add,
              show t + t = 2 * t by omega]
          rw [hcard, Nat.cast_pow]
  have hH_ge : (R : ℝ) ^ (4 * T + 1) ≤ (H : ℝ) := by exact_mod_cast hHR
  have hR_cast_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
  have hpow_ratio : (R : ℝ) ^ (4 * t) / (H : ℝ) ≤ (R : ℝ)⁻¹ := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hH1)]
    have h1 : (R : ℝ) ^ (4 * t + 1) ≤ (R : ℝ) ^ (4 * T + 1) :=
      pow_le_pow_right₀ hR_cast_ge1 (by omega)
    have hR_ne : (R : ℝ) ≠ 0 := by positivity
    calc (R : ℝ) ^ (4 * t) = (R : ℝ)⁻¹ * (R : ℝ) ^ (4 * t + 1) := by
          rw [pow_succ]; field_simp [hR_ne]
      _ ≤ (R : ℝ)⁻¹ * (H : ℝ) :=
          mul_le_mul_of_nonneg_left (h1.trans hH_ge) (by positivity)
  calc pref * |∑ dd ∈ Sfin, (freq_dd dd * w_dd dd - localBeta c W b N q dd.1 dd.2 * w_dd dd)|
      ≤ Lr ^ t * ((R : ℝ) ^ (2 * t) * ((D : ℝ) * (R : ℝ) ^ (2 * t) / (H : ℝ))) :=
        mul_le_mul hpref_le hsum_le (abs_nonneg _) (by positivity)
    _ = (D : ℝ) * Lr ^ t * ((R : ℝ) ^ (4 * t) / (H : ℝ)) := by
        have : (R : ℝ) ^ (2 * t) * (R : ℝ) ^ (2 * t) = (R : ℝ) ^ (4 * t) := by
          rw [← pow_add, show 2 * t + 2 * t = 4 * t by omega]
        rw [← this]; ring
    _ ≤ (D : ℝ) * Lr ^ T * (R : ℝ)⁻¹ := by
        have hL_le : Lr ^ t ≤ Lr ^ T := pow_le_pow_right₀ hLr_ge1 ht
        exact mul_le_mul (mul_le_mul_of_nonneg_left hL_le (Nat.cast_nonneg D))
          hpow_ratio (by positivity) (by positivity)
    _ = (D : ℝ) * Lr ^ T / (R : ℝ) := by rw [div_eq_mul_inv]
    _ ≤ ε / 4 := hR1_bound

private lemma main_integral_err {D T L t w W R N b : ℕ} (c : Fin t → Fin D → ℤ)
    (q : Fin t → ℤ) {ε δ A_core C_tail1 C_tail2 : ℝ}
    (hε : 0 < ε) (hA_pos : 0 < A_core)
    (ht : t ≤ T) (hw_ge1 : 1 ≤ w) (hw_geL : 2 * L ^ 2 ≤ w)
    (hW1 : 1 ≤ W) (hW_dvd : ∀ p, p.Prime → p ≤ w → p ∣ W) (hbW : Nat.Coprime b W)
    (hnz : ∀ i, ∃ a, c i a ≠ 0)
    (hlin : ∀ i j, i ≠ j → ∃ a b, c i a * c j b ≠ c i b * c j a)
    (hcL : ∀ i a, |c i a| ≤ L)
    (hR2 : 2 ≤ R) (hLr_ge1 : 1 ≤ Real.log (R : ℝ))
    (hsqrt_ge : (768 : ℝ) ≤ Real.sqrt (Real.log (R : ℝ)))
    (hc_ge1 : 1 ≤ gyNormConst (16 * T + 4))
    (hA_ge : max 1 ((((16 * T + 4 : ℕ) : ℝ) * ∫ x : ℝ, ‖gyWeight (16 * T + 4 - 1) x‖) ^
      (2 * T) + 1) ≤ A_core)
    (hδ_le1 : δ ≤ 1 / 2) (hδ_le2 : δ ≤ ε / (8 * A_core))
    (hE1 : (384 * (t : ℝ)) / Real.sqrt (Real.log (R : ℝ)) ≤ δ / 3)
    (hE2 : 4096 * (W : ℝ) * (t : ℝ) / Real.log (R : ℝ) ≤ δ / 3)
    (hE3 : 10 * ((t : ℝ) + 1) * (30 : ℝ) ^ t / (w : ℝ) ≤ δ / 3)
    (hC1_ge : (3 : ℝ) ^ (3 * T) * Real.exp ((4 : ℝ) ^ T) *
        (2 * (T : ℝ) * ((∫ x : ℝ, ‖gyWeight (16 * T + 4) x‖) + 1) ^ (2 * T)) *
        ((2 * (Nat.factorial (16 * T + 4) : ℝ) * Real.exp 1) /
          ((2 * Real.pi) ^ (16 * T + 4 + 1) * ((16 * T + 4 : ℕ) : ℝ))) ≤ C_tail1)
    (hLr_C1 : 8 * C_tail1 / ε ≤ Real.log (R : ℝ))
    (hC2_ge : (2 * (T : ℝ) *
        ((((16 * T + 4 : ℕ) : ℝ) *
          ∫ x : ℝ, ‖gyWeight (16 * T + 4 - 1) x‖) + 1) ^ (2 * T)) *
        ((16 * T + 4 : ℕ) : ℝ) *
        ((2 * (Nat.factorial (16 * T + 4 - 1) : ℝ) * Real.exp 1) /
          ((2 * Real.pi) ^ (16 * T + 4) * (((16 * T + 4 - 1 : ℕ) : ℝ)))) ≤ C_tail2)
    (hLr_C2 : (8 * C_tail2 / ε) ^ 4 ≤ Real.log (R : ℝ)) :
    |((gyNormConst (16 * T + 4))⁻¹ * ((W.totient : ℝ) / (W : ℝ)) * Real.log (R : ℝ)) ^ t *
        (∑ dd ∈ (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R) ×ˢ
            (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R),
          localBeta c W b N q dd.1 dd.2 *
          ∏ i : Fin t,
            ((ArithmeticFunction.moebius (dd.1 i) : ℝ) *
              gyCutoff (16 * T + 4) (Real.log (dd.1 i : ℝ) / Real.log (R : ℝ))) *
            ((ArithmeticFunction.moebius (dd.2 i) : ℝ) *
              gyCutoff (16 * T + 4) (Real.log (dd.2 i : ℝ) / Real.log (R : ℝ)))) - 1| ≤
      3 * ε / 4 := by
  let m : ℕ := 16 * T + 4
  set Lr : ℝ := Real.log (R : ℝ)
  have hLr_pos : 0 < Lr := lt_of_lt_of_le zero_lt_one hLr_ge1
  have hsqrt_pos : 0 < Real.sqrt Lr := by linarith
  have hc_pos : 0 < gyNormConst m := lt_of_lt_of_le zero_lt_one hc_ge1
  let J0 : ℝ := ∫ x : ℝ, ‖gyWeight m x‖
  let J1 : ℝ := (m : ℝ) * ∫ x : ℝ, ‖gyWeight (m - 1) x‖
  have hJ0_nn : 0 ≤ J0 := integral_nonneg fun _ ↦ norm_nonneg _
  have hJ1_nn : 0 ≤ J1 := mul_nonneg (Nat.cast_nonneg m) (integral_nonneg fun _ ↦ norm_nonneg _)
  have hC2_nn : 0 ≤ C_tail2 := le_trans (by positivity) hC2_ge
  set Sfin : Finset ((Fin t → ℕ) × (Fin t → ℕ)) :=
    (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R) ×ˢ
      (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 R)
  let w_dd : ((Fin t → ℕ) × (Fin t → ℕ)) → ℝ := fun dd ↦
    ∏ i : Fin t,
      ((ArithmeticFunction.moebius (dd.1 i) : ℝ) * gyCutoff m (Real.log (dd.1 i : ℝ) / Lr)) *
      ((ArithmeticFunction.moebius (dd.2 i) : ℝ) * gyCutoff m (Real.log (dd.2 i : ℝ) / Lr))
  set pref : ℝ := ((gyNormConst m)⁻¹ * ((W.totient : ℝ) / (W : ℝ)) * Lr) ^ t
  change |pref * (∑ dd ∈ Sfin, localBeta c W b N q dd.1 dd.2 * w_dd dd) - 1| ≤ 3 * ε / 4
  have hcast_eq :
      ((pref * (∑ dd ∈ Sfin, localBeta c W b N q dd.1 dd.2 * w_dd dd) - 1 : ℝ) : ℂ) =
      (((gyNormConst m)⁻¹ ^ t : ℝ) : ℂ) *
        (((((W.totient : ℝ) / (W : ℝ) * Lr) ^ t : ℝ) : ℂ) *
          (∫ ξ : Fin t → ℝ × ℝ,
            (∏ i : Fin t, gyWeight m (ξ i).1 * gyWeight m (ξ i).2) *
              sieveDirichletSum c W b N q
                (fun i ↦ gyScaledFreq R (ξ i).1) (fun i ↦ gyScaledFreq R (ξ i).2)) -
          (gyNormConst m : ℂ) ^ t) := by
    have hint_eq := sum_localBeta_gyCutoff_eq_integral c N q (by omega : 1 ≤ m) hR2 hw_geL
      hW_dvd hbW hnz hlin hcL
    have hsum_cast :
        ((∑ dd ∈ Sfin, localBeta c W b N q dd.1 dd.2 * w_dd dd : ℝ) : ℂ) =
        ∫ ξ : Fin t → ℝ × ℝ,
          (∏ i : Fin t, gyWeight m (ξ i).1 * gyWeight m (ξ i).2) *
            sieveDirichletSum c W b N q
              (fun i ↦ gyScaledFreq R (ξ i).1) (fun i ↦ gyScaledFreq R (ξ i).2) := by
      rw [← hint_eq]
      push_cast [w_dd]
      rfl
    have hcancel : (((gyNormConst m)⁻¹ ^ t : ℝ) : ℂ) * (gyNormConst m : ℂ) ^ t = 1 := by
      rw [Complex.ofReal_pow, Complex.ofReal_inv, ← mul_pow,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc_pos.ne'), one_pow]
    have hpref_split : (pref : ℂ) =
        (((gyNormConst m)⁻¹ ^ t : ℝ) : ℂ) *
          ((((W.totient : ℝ) / (W : ℝ) * Lr) ^ t : ℝ) : ℂ) := by
      dsimp only [pref]
      rw [mul_assoc, mul_pow, Complex.ofReal_mul]
    rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one, hsum_cast, hpref_split,
      mul_sub, hcancel, mul_assoc]
  have habs_eq :
      |pref * (∑ dd ∈ Sfin, localBeta c W b N q dd.1 dd.2 * w_dd dd) - 1| =
        ‖((pref * (∑ dd ∈ Sfin, localBeta c W b N q dd.1 dd.2 * w_dd dd) - 1 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [habs_eq, hcast_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hc_inv_pow : (gyNormConst m)⁻¹ ^ t ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hc_ge1)
  have hnorm_le := norm_integral_sieveDirichletSum_sub_pow_le c N q ht hw_ge1 hw_geL hW1 hW_dvd
    hbW hnz hlin hcL hR2 hLr_ge1 hsqrt_ge
  have hexp_le : ∀ x : ℝ, 0 ≤ x → x ≤ δ → Real.exp x - 1 ≤ 2 * x := by
    intro x hx0 hx1
    have hx_le1 : x ≤ 1 := hx1.trans (hδ_le1.trans (by norm_num))
    have h1 := Real.exp_bound (x := x) (n := 2) (by rw [abs_of_nonneg hx0]; exact hx_le1)
      (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat, abs_of_nonneg hx0] at h1
    have h2 := (abs_sub_le_iff.mp h1).1
    have hle_half : x ^ 2 * 3 / 4 ≤ x := by nlinarith [hx1.trans hδ_le1]
    nlinarith
  have hterm1 : J1 ^ (2 * t) *
      (Real.exp ((384 * (t : ℝ)) / Real.sqrt Lr +
        4096 * (W : ℝ) * (t : ℝ) / Lr +
        10 * ((t : ℝ) + 1) * (30 : ℝ) ^ t / (w : ℝ)) - 1) ≤ ε / 4 := by
    have hJ1_pow : J1 ^ (2 * t) ≤ A_core := by
      by_cases hJ1_1 : J1 ≤ 1
      · exact ((pow_le_one₀ hJ1_nn hJ1_1).trans (le_max_left _ _)).trans hA_ge
      · exact ((pow_le_pow_right₀ (le_of_not_ge hJ1_1) (by omega)).trans
          ((by linarith : J1 ^ (2 * T) ≤ J1 ^ (2 * T) + 1).trans
            (le_max_right _ _))).trans hA_ge
    have hsum_le : (384 * (t : ℝ)) / Real.sqrt Lr + 4096 * (W : ℝ) * (t : ℝ) / Lr +
        10 * ((t : ℝ) + 1) * (30 : ℝ) ^ t / (w : ℝ) ≤ δ := by linarith
    have hexp := hexp_le _ (by positivity) hsum_le
    have h2δ : 2 * δ ≤ ε / (4 * A_core) := by
      calc 2 * δ ≤ 2 * (ε / (8 * A_core)) := by linarith
        _ = ε / (4 * A_core) := by ring
    calc _ ≤ A_core * (2 * δ) :=
          mul_le_mul hJ1_pow (hexp.trans (by linarith))
            (sub_nonneg.mpr (Real.one_le_exp (by positivity))) hA_pos.le
      _ ≤ A_core * (ε / (4 * A_core)) := mul_le_mul_of_nonneg_left h2δ hA_pos.le
      _ = ε / 4 := by field_simp [hA_pos.ne']
  have hterm2 :
      (3 : ℝ) ^ (3 * t) * Real.exp ((4 : ℝ) ^ t) * (2 * (t : ℝ) * J0 ^ (2 * t - 1)) *
        ((2 * (Nat.factorial m : ℝ) * Real.exp 1) /
          ((2 * Real.pi) ^ (m + 1) * (m : ℝ))) * Lr⁻¹ ≤ ε / 4 := by
    have hle_C1 :
        (3 : ℝ) ^ (3 * t) * Real.exp ((4 : ℝ) ^ t) * (2 * (t : ℝ) * J0 ^ (2 * t - 1)) *
          ((2 * (Nat.factorial m : ℝ) * Real.exp 1) /
            ((2 * Real.pi) ^ (m + 1) * (m : ℝ))) ≤ C_tail1 := by
      refine le_trans ?_ hC1_ge
      have h3 : (3 : ℝ) ^ (3 * t) ≤ (3 : ℝ) ^ (3 * T) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have he4 : Real.exp ((4 : ℝ) ^ t) ≤ Real.exp ((4 : ℝ) ^ T) :=
        Real.exp_le_exp.mpr (pow_le_pow_right₀ (by norm_num) ht)
      have hJ : J0 ^ (2 * t - 1) ≤ (J0 + 1) ^ (2 * T) :=
        (pow_le_pow_left₀ hJ0_nn (by linarith) _).trans
          (pow_le_pow_right₀ (by linarith) (by omega))
      have htT : (t : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr ht
      gcongr
    calc _ ≤ C_tail1 * Lr⁻¹ := mul_le_mul_of_nonneg_right hle_C1 (by positivity)
      _ = C_tail1 / Lr := by rw [div_eq_mul_inv]
      _ ≤ ε / 8 := by
          rw [div_le_iff₀ hLr_pos]
          have := (div_le_iff₀ hε).mp hLr_C1
          linarith
      _ ≤ ε / 4 := by linarith
  have hterm3 :
      (2 * (t : ℝ) * J1 ^ (2 * t - 1)) * (m : ℝ) *
        ((2 * (Nat.factorial (m - 1) : ℝ) * Real.exp 1) /
          ((2 * Real.pi) ^ m * ((m - 1 : ℕ) : ℝ) *
            (Real.sqrt (Real.sqrt Lr)) ^ (m - 1))) ≤ ε / 4 := by
    set M : ℝ := Real.sqrt (Real.sqrt Lr)
    have hM_ge1 : 1 ≤ M := Real.one_le_sqrt.mpr (by linarith)
    have hM_4 : M ^ 4 = Lr := by
      calc M ^ 4 = (M ^ 2) ^ 2 := by ring
        _ = (Real.sqrt Lr) ^ 2 := by rw [Real.sq_sqrt hsqrt_pos.le]
        _ = Lr := Real.sq_sqrt hLr_pos.le
    have hM_le_pow : M ≤ M ^ (m - 1) := by
      simpa [pow_one] using pow_le_pow_right₀ hM_ge1 (by omega : 1 ≤ m - 1)
    have hM_ge_C2 : 8 * C_tail2 / ε ≤ M := by
      have hle : (8 * C_tail2 / ε) ^ 4 ≤ M ^ 4 := by rw [hM_4]; exact hLr_C2
      by_contra hlt
      push Not at hlt
      have hpow : M ^ 4 < (8 * C_tail2 / ε) ^ 4 :=
        pow_lt_pow_left₀ hlt (lt_of_lt_of_le zero_lt_one hM_ge1).le (by norm_num)
      linarith
    have hle_C2 :
        (2 * (t : ℝ) * J1 ^ (2 * t - 1)) * (m : ℝ) *
          ((2 * (Nat.factorial (m - 1) : ℝ) * Real.exp 1) /
            ((2 * Real.pi) ^ m * ((m - 1 : ℕ) : ℝ))) ≤ C_tail2 := by
      refine le_trans ?_ hC2_ge
      have hJ : J1 ^ (2 * t - 1) ≤ (J1 + 1) ^ (2 * T) :=
        (pow_le_pow_left₀ hJ1_nn (by linarith) _).trans
          (pow_le_pow_right₀ (by linarith) (by omega))
      have htT : (t : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr ht
      gcongr
    have hrew :
        (2 * (t : ℝ) * J1 ^ (2 * t - 1)) * (m : ℝ) *
          ((2 * (Nat.factorial (m - 1) : ℝ) * Real.exp 1) /
            ((2 * Real.pi) ^ m * ((m - 1 : ℕ) : ℝ) * M ^ (m - 1))) =
        ((2 * (t : ℝ) * J1 ^ (2 * t - 1)) * (m : ℝ) *
          ((2 * (Nat.factorial (m - 1) : ℝ) * Real.exp 1) /
            ((2 * Real.pi) ^ m * ((m - 1 : ℕ) : ℝ)))) / M ^ (m - 1) := by ring
    rw [hrew]
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
    calc _ ≤ C_tail2 / M ^ (m - 1) := div_le_div_of_nonneg_right hle_C2 (by positivity)
      _ ≤ C_tail2 / M := div_le_div_of_nonneg_left hC2_nn hM_pos hM_le_pow
      _ ≤ ε / 8 := by
          rw [div_le_iff₀ hM_pos]
          have := (div_le_iff₀ hε).mp hM_ge_C2
          linarith
      _ ≤ ε / 4 := by linarith
  calc (gyNormConst m)⁻¹ ^ t *
        ‖((((W.totient : ℝ) / (W : ℝ) * Lr) ^ t : ℝ) : ℂ) *
            (∫ ξ : Fin t → ℝ × ℝ,
              (∏ i : Fin t, gyWeight m (ξ i).1 * gyWeight m (ξ i).2) *
                sieveDirichletSum c W b N q
                  (fun i ↦ gyScaledFreq R (ξ i).1) (fun i ↦ gyScaledFreq R (ξ i).2)) -
            (gyNormConst m : ℂ) ^ t‖
      ≤ 1 * (3 * ε / 4) := by
        refine mul_le_mul hc_inv_pow ?_ (norm_nonneg _) zero_le_one
        linarith
    _ = 3 * ε / 4 := one_mul _

/-- Master fixed-box, fixed-wraparound Goldston–Yıldırım correlation theorem:
for any `D, T, L` and `ε > 0`, choosing `m = 16 * T + 4`, there exists `w₀` such that for every
`w ≥ w₀` and every `W` divisible by all primes `≤ w` (with `1 ≤ W`), there exists `R₀` such that
for all `R ≥ R₀`, `H ≥ R ^ (4 * T + 1)`, every `t ≤ T`, every admissible system `c`, every
wraparound `q`, every coprime `b`, and every box origin `lo`, the box average of
`∏ i, gyMajorantInt m W R (W * L_i(v) + b - W * N * q i)` lies within `ε` of `1`. -/
theorem abs_boxAvg_gyMajorantInt_sub_one_le (D T L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w₀ : ℕ, ∀ w ≥ w₀, ∀ {W : ℕ}, 1 ≤ W → (∀ p, p.Prime → p ≤ w → p ∣ W) →
      ∃ R₀ : ℕ, ∀ {N R b H : ℕ}, R₀ ≤ R → R ^ (4 * T + 1) ≤ H → Nat.Coprime b W →
        ∀ (t : ℕ), t ≤ T → ∀ (c : Fin t → Fin D → ℤ),
          (∀ i, ∃ a, c i a ≠ 0) →
          (∀ i a, |c i a| ≤ L) →
          (∀ i j, i ≠ j → ∃ a b, c i a * c j b ≠ c i b * c j a) →
          ∀ (q : Fin t → ℤ) (lo : Fin D → ℕ),
            |((H : ℝ) ^ D)⁻¹ *
              (∑ v ∈ latticeBox lo H, ∏ i : Fin t,
                gyMajorantInt (16 * T + 4) W R
                  ((W : ℤ) * (∑ a : Fin D, c i a * (v a : ℤ)) + (b : ℤ) -
                    (W : ℤ) * (N : ℤ) * q i)) - 1| ≤ ε := by
  let m : ℕ := 16 * T + 4
  have hc_ge1 : 1 ≤ gyNormConst m := by
    rw [gyNormConst_def]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hden : 0 < 2 * (m : ℝ) - 1 := by linarith
    rw [one_le_div hden]; nlinarith
  let J0 : ℝ := ∫ x : ℝ, ‖gyWeight m x‖
  let J1 : ℝ := (m : ℝ) * ∫ x : ℝ, ‖gyWeight (m - 1) x‖
  let A_core : ℝ := max 1 (J1 ^ (2 * T) + 1)
  have hA_pos : 0 < A_core := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ_exp : ℝ := min (1 / 2) (ε / (8 * A_core))
  have hδ_pos : 0 < δ_exp := lt_min (by norm_num) (by positivity)
  obtain ⟨w₁, hw₁⟩ := exists_nat_gt (30 * ((T : ℝ) + 1) * (30 : ℝ) ^ T / δ_exp)
  refine ⟨max (max 1 (2 * L ^ 2)) w₁, fun w hw W hW1 hW_dvd ↦ ?_⟩
  have hw_ge1 : 1 ≤ w := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hw
  have hw_geL : 2 * L ^ 2 ≤ w := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hw
  have hw_gt : 30 * ((T : ℝ) + 1) * (30 : ℝ) ^ T / δ_exp < (w : ℝ) :=
    lt_of_lt_of_le hw₁ (Nat.cast_le.mpr (le_trans (le_max_right _ _) hw))
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw_ge1
  have hterm_w : 10 * ((T : ℝ) + 1) * (30 : ℝ) ^ T / (w : ℝ) ≤ δ_exp / 3 := by
    rw [div_le_iff₀ hw_pos]
    have hmul := (div_lt_iff₀ hδ_pos).mp hw_gt
    linarith
  let C_tail1 : ℝ :=
    (3 : ℝ) ^ (3 * T) * Real.exp ((4 : ℝ) ^ T) * (2 * (T : ℝ) * (J0 + 1) ^ (2 * T)) *
      ((2 * (Nat.factorial m : ℝ) * Real.exp 1) / ((2 * Real.pi) ^ (m + 1) * (m : ℝ)))
  let C_tail2 : ℝ :=
    (2 * (T : ℝ) * (J1 + 1) ^ (2 * T)) * (m : ℝ) *
      ((2 * (Nat.factorial (m - 1) : ℝ) * Real.exp 1) /
        ((2 * Real.pi) ^ m * ((m - 1 : ℕ) : ℝ)))
  let L_thr : ℝ := max (max 1 (768 ^ 2))
    (max (max ((3 * 384 * (T : ℝ) / δ_exp) ^ 2) (3 * 4096 * (W : ℝ) * (T : ℝ) / δ_exp))
      (max (8 * C_tail1 / ε) ((8 * C_tail2 / ε) ^ 4)))
  have hbox_tend : Tendsto (fun R : ℕ ↦ (D : ℝ) * (Real.log (R : ℝ)) ^ T / (R : ℝ))
      atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun x : ℝ ↦ (Real.log x) ^ T / x) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using
        (isLittleO_log_rpow_rpow_atTop (T : ℝ) zero_lt_one).tendsto_div_nhds_zero
    have hcomp := (hlog_div.comp tendsto_natCast_atTop_atTop).const_mul (D : ℝ)
    simpa [mul_div_assoc] using hcomp
  obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp hbox_tend) (ε / 4) (by positivity)
  have hlog_tend : Tendsto (fun R : ℕ ↦ Real.log (R : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨R₂, hR₂⟩ := Filter.eventually_atTop.mp (hlog_tend.eventually_ge_atTop L_thr)
  refine ⟨max (max 2 R₁) R₂, fun {N R b H} hR hHR hbW t ht c hnz hcL hlin q lo ↦ ?_⟩
  have hR2 : 2 ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hR_ge1 : R₁ ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hR_ge2 : R₂ ≤ R := le_trans (le_max_right _ _) hR
  have hH1 : 1 ≤ H := le_trans (Nat.one_le_pow _ _ (by omega)) hHR
  by_cases ht0 : t = 0
  · subst ht0
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_const, card_latticeBox,
      nsmul_eq_mul, mul_one, Nat.cast_pow]
    have hHne : (H : ℝ) ^ D ≠ 0 := pow_ne_zero D (Nat.cast_ne_zero.mpr (by omega))
    rw [inv_mul_cancel₀ hHne, sub_self, abs_zero]; exact hε.le
  set Lr : ℝ := Real.log (R : ℝ)
  have hLr_ge : L_thr ≤ Lr := hR₂ R hR_ge2
  have hLr_ge1 : 1 ≤ Lr := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLr_ge
  have hLr_pos : 0 < Lr := lt_of_lt_of_le zero_lt_one hLr_ge1
  have hsqrt_ge : (768 : ℝ) ≤ Real.sqrt Lr := by
    have hsq : (768 : ℝ) ^ 2 ≤ Lr :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLr_ge
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 768)]
    exact Real.sqrt_le_sqrt hsq
  have hsqrt_pos : 0 < Real.sqrt Lr := by linarith
  have hR1_bound : (D : ℝ) * Lr ^ T / (R : ℝ) ≤ ε / 4 := by
    have h := hR₁ R hR_ge1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h.le
  have hE1 : (384 * (t : ℝ)) / Real.sqrt Lr ≤ δ_exp / 3 := by
    have hle : (3 * 384 * (T : ℝ) / δ_exp) ^ 2 ≤ Lr :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hLr_ge)
    have hrt : 3 * 384 * (T : ℝ) / δ_exp ≤ Real.sqrt Lr := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 * 384 * (T : ℝ) / δ_exp)]
      exact Real.sqrt_le_sqrt hle
    have htT : (t : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr ht
    rw [div_le_iff₀ hsqrt_pos]
    have hmul := (div_le_iff₀ hδ_pos).mp hrt
    nlinarith
  have hE2 : 4096 * (W : ℝ) * (t : ℝ) / Lr ≤ δ_exp / 3 := by
    have hle : 3 * 4096 * (W : ℝ) * (T : ℝ) / δ_exp ≤ Lr :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hLr_ge)
    have htT : (t : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr ht
    rw [div_le_iff₀ hLr_pos]
    have hmul := (div_le_iff₀ hδ_pos).mp hle
    nlinarith
  have hE3 : 10 * ((t : ℝ) + 1) * (30 : ℝ) ^ t / (w : ℝ) ≤ δ_exp / 3 := by
    have hnum :
        10 * ((t : ℝ) + 1) * (30 : ℝ) ^ t ≤ 10 * ((T : ℝ) + 1) * (30 : ℝ) ^ T := by
      have htT : (t : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr ht
      have h30 : (30 : ℝ) ^ t ≤ (30 : ℝ) ^ T := pow_le_pow_right₀ (by norm_num) ht
      exact mul_le_mul (by linarith) h30 (by positivity) (by positivity)
    exact (div_le_div_of_nonneg_right hnum hw_pos.le).trans hterm_w
  have hLr_C1 : 8 * C_tail1 / ε ≤ Lr :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hLr_ge)
  have hLr_C2 : (8 * C_tail2 / ε) ^ 4 ≤ Lr :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hLr_ge)
  rw [boxAvg_gyMajorantInt_eq_sum c b N q lo H]
  have hbox_err := box_discrepancy_err (m := m) (N := N) (b := b) c q lo ht hW1 hR2 hHR hc_ge1
    hLr_ge1 hR1_bound
  have hmain_err := main_integral_err (N := N) c q hε hA_pos ht hw_ge1 hw_geL hW1 hW_dvd hbW hnz
    hlin hcL hR2 hLr_ge1 hsqrt_ge hc_ge1 le_rfl (min_le_left _ _) (min_le_right _ _) hE1 hE2 hE3
    le_rfl hLr_C1 le_rfl hLr_C2
  exact (abs_sub_le _ _ _).trans ((add_le_add hbox_err hmain_err).trans_eq (by ring))

end Dynamics
