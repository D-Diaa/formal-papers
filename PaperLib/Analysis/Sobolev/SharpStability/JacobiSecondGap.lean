module

public import PaperLib.Analysis.Sobolev.SharpStability.JacobiPoincare

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Second-Eigenvalue Weighted Jacobi Spectral Gap

This module lifts the first-eigenvalue weighted Jacobi Poincaré inequality
`TauCeti.jacobi_poincare` (`PaperLib.Analysis.Sobolev.SharpStability.JacobiPoincare`) to a
strict second-eigenvalue spectral gap `a + b + c(a + 1, b + 1) > a + b` on the orthogonal
complement of `{1, a - (a + b) t}` in `L²((0, 1), w_{a,b})` for all `0 < a` and `0 < b`.

The proof uses an exact shifted-antiderivative commutation identity: setting
`H(t) = ∫_{(0, t)} w_{a,b} G` and `F(t) = H(t) / w_{a+1,b+1}(t)` gives
`∫ w_{a,b} G^2 = ∫ w_{a+2,b+2} F'^2 + (a + b) ∫ w_{a+1,b+1} F^2` with `∫ w_{a+1,b+1} F = 0`,
reducing directly to `TauCeti.jacobi_poincare` at `(a + 1, b + 1)` (where `1 < a + 1`, `1 < b + 1`)
without compact-operator or Fredholm theory.

## Main declarations

* `TauCeti.jacobi_second_gap`:
  explicit second-eigenvalue weighted Jacobi spectral gap `a + b + c(a + 1, b + 1) > a + b`
  for all `0 < a`, `0 < b`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set Topology

namespace TauCeti

/-- **Second-eigenvalue weighted Jacobi spectral gap (`0 < a`, `0 < b`)**:
if `G` is `C¹` on `(0, 1)` with `∫ w_{a,b} G^2 < ∞`, `∫ w_{a+1,b+1} G'^2 < ∞`,
`∫ w_{a,b} G = 0`, and `∫ w_{a,b} (a - (a + b) t) G = 0`, then
`(a + b + jacobiPoincareConst (a + 1) (b + 1)) * ∫ w_{a,b} G^2 ≤ ∫ w_{a+1,b+1} G'^2`. -/
theorem jacobi_second_gap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {G G' : ℝ → ℝ}
    (hG : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt G (G' t) t)
    (hG'_cont : ContinuousOn G' (Ioo 0 1))
    (hG2 : IntegrableOn (fun t ↦ jacobiWeight a b t * G t ^ 2) (Ioo 0 1))
    (hG'2 : IntegrableOn (fun t ↦ jacobiWeight (a + 1) (b + 1) t * G' t ^ 2) (Ioo 0 1))
    (horth0 : ∫ t in Ioo (0 : ℝ) 1, jacobiWeight a b t * G t = 0)
    (horth1 : ∫ t in Ioo (0 : ℝ) 1, jacobiWeight a b t * (a - (a + b) * t) * G t = 0) :
    (a + b + jacobiPoincareConst (a + 1) (b + 1)) *
        (∫ t in Ioo (0 : ℝ) 1, jacobiWeight a b t * G t ^ 2) ≤
      ∫ t in Ioo (0 : ℝ) 1, jacobiWeight (a + 1) (b + 1) t * G' t ^ 2 := by
  have hG_cont : ContinuousOn G (Ioo 0 1) := fun t ht ↦ (hG t ht).continuousAt.continuousWithinAt
  have hint_wG := integrableOn_jacobiWeight_mul ha hb hG_cont hG2
  let H : ℝ → ℝ := fun t ↦ ∫ u in Ioo 0 t, jacobiWeight a b u * G u
  let F : ℝ → ℝ := fun t ↦ H t / jacobiWeight (a + 1) (b + 1) t
  let F' : ℝ → ℝ := fun t ↦ (G t - (a - (a + b) * t) * F t) / (t * (1 - t))
  have hH_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt H (jacobiWeight a b t * G t) t := fun t ht ↦
    hasDerivAt_setIntegral_Ioo_zero ((continuousOn_jacobiWeight a b).mul hG_cont) hint_wG ht
  have hH_cont : ContinuousOn H (Ioo 0 1) := fun t ht ↦
    (hH_deriv t ht).continuousAt.continuousWithinAt
  have hF_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F (F' t) t := fun t ht ↦ by
    have hw1_pos : 0 < jacobiWeight (a + 1) (b + 1) t := jacobiWeight_pos _ _ ht
    have hw_pos : 0 < jacobiWeight a b t := jacobiWeight_pos _ _ ht
    have h1 := (hH_deriv t ht).div (hasDerivAt_jacobiWeight_shifted a b ht) hw1_pos.ne'
    refine h1.congr_deriv ?_
    have hrel := jacobiWeight_add_one a b ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have h1t : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    dsimp [F, F']
    rw [hrel]
    field_simp [hw_pos.ne', ht0, h1t]
  have hF_cont : ContinuousOn F (Ioo 0 1) := fun t ht ↦
    (hF_deriv t ht).continuousAt.continuousWithinAt
  have hF'_cont : ContinuousOn F' (Ioo 0 1) :=
    (hG_cont.sub ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).mul
      hF_cont)).div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
      fun t ht ↦ mul_ne_zero ht.1.ne' (sub_pos.mpr ht.2).ne'
  -- Step 1: Uniform tail bounds for `H(t)^2 / w_{a+1,b+1}(t)` near `0+` and `1-`.
  have hH_left_le : ∀ t ∈ Ioo (0 : ℝ) (1 / 2),
      H t ^ 2 / jacobiWeight (a + 1) (b + 1) t ≤
        (2 : ℝ) ^ b * (max 1 ((1 / 2 : ℝ) ^ (b - 1)) / a) *
          ∫ u in Ioo 0 t, jacobiWeight a b u * G u ^ 2 := fun t ht ↦ by
    have ht0 : 0 < t := ht.1
    have h1t : (1 / 2 : ℝ) ≤ 1 - t := by linarith [ht.2]
    have hH_abs : |H t| ≤ ∫ u in Ioo 0 t, jacobiWeight a b u * |G u| := by
      calc |∫ u in Ioo 0 t, jacobiWeight a b u * G u|
          ≤ ∫ u in Ioo 0 t, |jacobiWeight a b u * G u| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun u ↦ jacobiWeight a b u * G u)
        _ = ∫ u in Ioo 0 t, jacobiWeight a b u * |G u| :=
            setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
              rw [abs_mul, abs_of_nonneg (jacobiWeight_nonneg a b ⟨hu.1, by linarith [hu.2, ht.2]⟩)]
    have hsq : H t ^ 2 ≤ (max 1 ((1 / 2 : ℝ) ^ (b - 1)) / a) * t ^ a *
        ∫ u in Ioo 0 t, jacobiWeight a b u * G u ^ 2 := by
      have h1 : H t ^ 2 ≤ (∫ u in Ioo 0 t, jacobiWeight a b u * |G u|) ^ 2 := by
        nlinarith [sq_abs (H t), abs_nonneg (H t)]
      exact h1.trans (sq_cumul_le_of_mem_Ioc ha hb hG_cont hG2 ⟨ht0, ht.2.le⟩)
    have hinv_le : ((1 - t) ^ b)⁻¹ ≤ (2 : ℝ) ^ b := by
      rw [inv_le_comm₀ (Real.rpow_pos_of_pos (by linarith) _)
        (Real.rpow_pos_of_pos zero_lt_two _), ← Real.rpow_neg zero_le_two]
      have hhalf : (1 / 2 : ℝ) ^ b = (2 : ℝ) ^ (-b) := by
        rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
      rw [← hhalf]; exact Real.rpow_le_rpow (by norm_num) h1t hb.le
    have hw_eq : jacobiWeight (a + 1) (b + 1) t = t ^ a * (1 - t) ^ b := by
      simp [jacobiWeight_def]
    rw [hw_eq, div_eq_mul_inv, mul_inv]
    have hta_pos : 0 < t ^ a := Real.rpow_pos_of_pos ht0 a
    calc H t ^ 2 * ((t ^ a)⁻¹ * ((1 - t) ^ b)⁻¹)
        ≤ ((max 1 ((1 / 2 : ℝ) ^ (b - 1)) / a) * t ^ a *
            ∫ u in Ioo 0 t, jacobiWeight a b u * G u ^ 2) * ((t ^ a)⁻¹ * (2 : ℝ) ^ b) :=
          mul_le_mul hsq (mul_le_mul_of_nonneg_left hinv_le (inv_nonneg.mpr hta_pos.le))
            (by positivity) (by
              have : 0 ≤ ∫ u in Ioo 0 t, jacobiWeight a b u * G u ^ 2 :=
                setIntegral_nonneg measurableSet_Ioo fun u hu ↦
                  mul_nonneg (jacobiWeight_nonneg a b ⟨hu.1, by linarith [hu.2, ht.2]⟩)
                    (sq_nonneg _)
              have : 0 ≤ max 1 ((1 / 2 : ℝ) ^ (b - 1)) := le_trans zero_le_one (le_max_left _ _)
              positivity)
      _ = (2 : ℝ) ^ b * (max 1 ((1 / 2 : ℝ) ^ (b - 1)) / a) *
            ∫ u in Ioo 0 t, jacobiWeight a b u * G u ^ 2 := by
          field_simp [hta_pos.ne']
  have hGrev_setup :
      let G_rev : ℝ → ℝ := fun s ↦ G (1 - s)
      ContinuousOn G_rev (Ioo 0 1) ∧
      IntegrableOn (fun s ↦ jacobiWeight b a s * G_rev s ^ 2) (Ioo 0 1) ∧
      ∀ s ∈ Ioo (0 : ℝ) (1 / 2), H (1 - s) = -∫ u in Ioo 0 s, jacobiWeight b a u * G_rev u := by
    refine ⟨hG_cont.comp (continuousOn_const.sub continuousOn_id) fun s hs ↦
      ⟨sub_pos.mpr hs.2, by linarith [hs.1]⟩, ?_, fun s hs ↦ ?_⟩
    · have h := (integrableOn_comp_one_sub_Ioo (f := fun t ↦ jacobiWeight a b t * G t ^ 2)
        (c := 0) (d := 1)).mpr (by simpa using hG2)
      exact h.congr_fun (fun s _ ↦ by simp) measurableSet_Ioo
    · have h1s : 1 - s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hun : Ioo (0 : ℝ) 1 = Ioo 0 (1 - s) ∪ Ico (1 - s) 1 :=
        (Ioo_union_Ico_eq_Ioo h1s.1 h1s.2.le).symm
      have hdisj : Disjoint (Ioo (0 : ℝ) (1 - s)) (Ico (1 - s) 1) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2
      have hsplit : ∫ u in Ioo (0 : ℝ) 1, jacobiWeight a b u * G u =
          (∫ u in Ioo 0 (1 - s), jacobiWeight a b u * G u) +
          ∫ u in Ioo (1 - s) 1, jacobiWeight a b u * G u := by
        rw [hun, setIntegral_union hdisj measurableSet_Ico
          (hint_wG.mono_set (Ioo_subset_Ioo_right h1s.2.le))
          (hint_wG.mono_set fun x hx ↦ ⟨h1s.1.trans_le hx.1, hx.2⟩),
          integral_Ico_eq_integral_Ioo]
      have hsub := setIntegral_comp_one_sub_Ioo (fun u ↦ jacobiWeight a b u * G u) 0 s
      simp only [sub_zero] at hsub
      have hconv : ∫ u in Ioo 0 s, jacobiWeight b a u * G (1 - u) =
          ∫ u in Ioo (1 - s) 1, jacobiWeight a b u * G u := by
        rw [← hsub]; refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by simp
      dsimp [H]; linarith
  obtain ⟨hGrev_cont, hGrev2, hH_rev_eq⟩ := hGrev_setup
  have hH_right_le : ∀ s ∈ Ioo (0 : ℝ) (1 / 2),
      H (1 - s) ^ 2 / jacobiWeight (a + 1) (b + 1) (1 - s) ≤
        (2 : ℝ) ^ a * (max 1 ((1 / 2 : ℝ) ^ (a - 1)) / b) *
          ∫ u in Ioo 0 s, jacobiWeight b a u * G (1 - u) ^ 2 := fun s hs ↦ by
    have hs0 : 0 < s := hs.1
    have h1s : (1 / 2 : ℝ) ≤ 1 - s := by linarith [hs.2]
    have hH_abs : |H (1 - s)| ≤ ∫ u in Ioo 0 s, jacobiWeight b a u * |G (1 - u)| := by
      rw [hH_rev_eq s hs, abs_neg]
      calc |∫ u in Ioo 0 s, jacobiWeight b a u * G (1 - u)|
          ≤ ∫ u in Ioo 0 s, |jacobiWeight b a u * G (1 - u)| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun u ↦ jacobiWeight b a u * G (1 - u))
        _ = ∫ u in Ioo 0 s, jacobiWeight b a u * |G (1 - u)| :=
            setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
              rw [abs_mul, abs_of_nonneg (jacobiWeight_nonneg b a ⟨hu.1, by linarith [hu.2, hs.2]⟩)]
    have hsq : H (1 - s) ^ 2 ≤ (max 1 ((1 / 2 : ℝ) ^ (a - 1)) / b) * s ^ b *
        ∫ u in Ioo 0 s, jacobiWeight b a u * G (1 - u) ^ 2 := by
      have h1 : H (1 - s) ^ 2 ≤ (∫ u in Ioo 0 s, jacobiWeight b a u * |G (1 - u)|) ^ 2 := by
        nlinarith [sq_abs (H (1 - s)), abs_nonneg (H (1 - s))]
      exact h1.trans (sq_cumul_le_of_mem_Ioc hb ha hGrev_cont hGrev2 ⟨hs0, hs.2.le⟩)
    have hinv_le : ((1 - s) ^ a)⁻¹ ≤ (2 : ℝ) ^ a := by
      rw [inv_le_comm₀ (Real.rpow_pos_of_pos (by linarith) _)
        (Real.rpow_pos_of_pos zero_lt_two _), ← Real.rpow_neg zero_le_two]
      have hhalf : (1 / 2 : ℝ) ^ a = (2 : ℝ) ^ (-a) := by
        rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
      rw [← hhalf]; exact Real.rpow_le_rpow (by norm_num) h1s ha.le
    have hw_eq : jacobiWeight (a + 1) (b + 1) (1 - s) = s ^ b * (1 - s) ^ a := by
      rw [jacobiWeight_one_sub]; simp [jacobiWeight_def]
    rw [hw_eq, div_eq_mul_inv, mul_inv]
    have hsb_pos : 0 < s ^ b := Real.rpow_pos_of_pos hs0 b
    calc H (1 - s) ^ 2 * ((s ^ b)⁻¹ * ((1 - s) ^ a)⁻¹)
        ≤ ((max 1 ((1 / 2 : ℝ) ^ (a - 1)) / b) * s ^ b *
            ∫ u in Ioo 0 s, jacobiWeight b a u * G (1 - u) ^ 2) * ((s ^ b)⁻¹ * (2 : ℝ) ^ a) :=
          mul_le_mul hsq (mul_le_mul_of_nonneg_left hinv_le (inv_nonneg.mpr hsb_pos.le))
            (by positivity) (by
              have : 0 ≤ ∫ u in Ioo 0 s, jacobiWeight b a u * G (1 - u) ^ 2 :=
                setIntegral_nonneg measurableSet_Ioo fun u hu ↦
                  mul_nonneg (jacobiWeight_nonneg b a ⟨hu.1, by linarith [hu.2, hs.2]⟩)
                    (sq_nonneg _)
              have : 0 ≤ max 1 ((1 / 2 : ℝ) ^ (a - 1)) := le_trans zero_le_one (le_max_left _ _)
              positivity)
      _ = (2 : ℝ) ^ a * (max 1 ((1 / 2 : ℝ) ^ (a - 1)) / b) *
            ∫ u in Ioo 0 s, jacobiWeight b a u * G (1 - u) ^ 2 := by
          field_simp [hsb_pos.ne']
  have hH_hardy : IntegrableOn (fun t ↦ H t ^ 2 / jacobiWeight (a + 1) (b + 1) t) (Ioo 0 1) := by
    set E := ∫ u in Ioo (0 : ℝ) 1, jacobiWeight a b u * G u ^ 2
    have hL : IntegrableOn (fun t ↦ H t ^ 2 / jacobiWeight (a + 1) (b + 1) t) (Ioo 0 (1 / 2)) := by
      set C_L := (2 : ℝ) ^ b * (max 1 ((1 / 2 : ℝ) ^ (b - 1)) / a) * E
      have hsubL : Ioo (0 : ℝ) (1 / 2) ⊆ Ioo 0 1 := Ioo_subset_Ioo_right (by norm_num)
      have hmeasL : AEStronglyMeasurable (fun t ↦ H t ^ 2 / jacobiWeight (a + 1) (b + 1) t)
          (volume.restrict (Ioo 0 (1 / 2))) :=
        (((hH_cont.mono hsubL).pow 2).div ((continuousOn_jacobiWeight (a + 1) (b + 1)).mono hsubL)
          fun t ht ↦ (jacobiWeight_pos _ _ (hsubL ht)).ne').aestronglyMeasurable measurableSet_Ioo
      refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := C_L)).mono' hmeasL ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (jacobiWeight_nonneg _ _ (hsubL ht)))]
      refine (hH_left_le t ht).trans (mul_le_mul_of_nonneg_left ?_ (by
        have : 0 ≤ max 1 ((1 / 2 : ℝ) ^ (b - 1)) := le_trans zero_le_one (le_max_left _ _)
        positivity))
      refine setIntegral_mono_set hG2 ?_
        (Eventually.of_forall (Ioo_subset_Ioo_right (by linarith [ht.2])))
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact mul_nonneg (jacobiWeight_nonneg a b hu) (sq_nonneg _)
    have hR : IntegrableOn (fun t ↦ H t ^ 2 / jacobiWeight (a + 1) (b + 1) t) (Ioo (1 / 2) 1) := by
      set E_r := ∫ u in Ioo (0 : ℝ) 1, jacobiWeight b a u * G (1 - u) ^ 2
      set C_R := (2 : ℝ) ^ a * (max 1 ((1 / 2 : ℝ) ^ (a - 1)) / b) * E_r
      have hsubR : Ioo (1 / 2 : ℝ) 1 ⊆ Ioo 0 1 := Ioo_subset_Ioo_left (by norm_num)
      have hmeasR : AEStronglyMeasurable (fun t ↦ H t ^ 2 / jacobiWeight (a + 1) (b + 1) t)
          (volume.restrict (Ioo (1 / 2) 1)) :=
        (((hH_cont.mono hsubR).pow 2).div ((continuousOn_jacobiWeight (a + 1) (b + 1)).mono hsubR)
          fun t ht ↦ (jacobiWeight_pos _ _ (hsubR ht)).ne').aestronglyMeasurable measurableSet_Ioo
      refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := C_R)).mono' hmeasR ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (jacobiWeight_nonneg _ _ (hsubR ht)))]
      have h1t_mem : 1 - t ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hbd := hH_right_le (1 - t) h1t_mem
      rw [sub_sub_cancel] at hbd
      refine hbd.trans (mul_le_mul_of_nonneg_left ?_ (by
        have : 0 ≤ max 1 ((1 / 2 : ℝ) ^ (a - 1)) := le_trans zero_le_one (le_max_left _ _)
        positivity))
      refine setIntegral_mono_set hGrev2 ?_
        (Eventually.of_forall (Ioo_subset_Ioo_right (by linarith [ht.1])))
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact mul_nonneg (jacobiWeight_nonneg b a hu) (sq_nonneg _)
    have hun : Ioo (0 : ℝ) 1 = Ioo 0 (1 / 2) ∪ Ico (1 / 2) 1 :=
      (Ioo_union_Ico_eq_Ioo (by norm_num) (by norm_num)).symm
    rw [hun]; exact hL.union ((integrableOn_Ico_iff_integrableOn_Ioo).mpr hR)
  have hF2 : IntegrableOn (fun t ↦ jacobiWeight (a + 1) (b + 1) t * F t ^ 2) (Ioo 0 1) :=
    hH_hardy.congr_fun (fun t ht ↦ by
      have hw1 : jacobiWeight (a + 1) (b + 1) t ≠ 0 := (jacobiWeight_pos _ _ ht).ne'
      dsimp [F]; field_simp [hw1]) measurableSet_Ioo
  -- Step 2: Commutation identity on `[seq n, 1 - seq n]` and limit as `n → ∞`.
  have hseq_mem : ∀ n : ℕ, (1 / ((n : ℝ) + 3)) ∈ Ioo (0 : ℝ) (1 / 2) := fun n ↦ by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  let seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
  have hseq_tend : Tendsto seq atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 2)).congr fun n ↦ by
      dsimp [seq, Function.comp_def]; push_cast; ring_nf
  have h1sub_tend : Tendsto (fun n ↦ 1 - seq n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hseq_tend
  have hcomm_n : ∀ n : ℕ,
      (∫ t in Ioo (seq n) (1 - seq n), jacobiWeight (a + 2) (b + 2) t * F' t ^ 2) +
        (a + b) * (∫ t in Ioo (seq n) (1 - seq n), jacobiWeight (a + 1) (b + 1) t * F t ^ 2) =
      (∫ t in Ioo (seq n) (1 - seq n), jacobiWeight a b t * G t ^ 2) -
        ((a - (a + b) * (1 - seq n)) * (H (1 - seq n) ^ 2 /
            jacobiWeight (a + 1) (b + 1) (1 - seq n)) -
          (a - (a + b) * seq n) * (H (seq n) ^ 2 /
            jacobiWeight (a + 1) (b + 1) (seq n))) := fun n ↦ by
    set α := seq n
    set β := 1 - seq n
    have hα : α ∈ Ioo (0 : ℝ) (1 / 2) := hseq_mem n
    have hle : α ≤ β := by linarith [hα.2]
    have hsub : Icc α β ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦
      ⟨hα.1.trans_le ht.1, ht.2.trans_lt (by linarith [hα.1])⟩
    have hpt_id : ∀ t ∈ Ioo (0 : ℝ) 1,
        jacobiWeight a b t * G t ^ 2 -
          (jacobiWeight (a + 2) (b + 2) t * F' t ^ 2 +
            (a + b) * (jacobiWeight (a + 1) (b + 1) t * F t ^ 2)) =
        -(a + b) * jacobiWeight (a + 1) (b + 1) t * F t ^ 2 +
          (a - (a + b) * t) * (2 * jacobiWeight a b t * G t * F t -
            (a - (a + b) * t) * jacobiWeight a b t * F t ^ 2) := fun t ht ↦ by
      have ht1 : t * (1 - t) ≠ 0 := mul_ne_zero ht.1.ne' (sub_pos.mpr ht.2).ne'
      have hrel1 : jacobiWeight (a + 1) (b + 1) t = t * (1 - t) * jacobiWeight a b t :=
        jacobiWeight_add_one a b ht
      have hrel2 : jacobiWeight (a + 2) (b + 2) t =
          (t * (1 - t)) ^ 2 * jacobiWeight a b t := by
        have h := jacobiWeight_add_one (a + 1) (b + 1) ht
        rw [show a + 1 + 1 = a + 2 by ring, show b + 1 + 1 = b + 2 by ring, hrel1] at h
        rw [h]; ring
      dsimp [F']; rw [hrel1, hrel2]
      have hdiv : ((t * (1 - t)) ^ 2 * jacobiWeight a b t) *
          ((G t - (a - (a + b) * t) * F t) / (t * (1 - t))) ^ 2 =
          jacobiWeight a b t * (G t - (a - (a + b) * t) * F t) ^ 2 := by
        rw [div_pow]
        calc ((t * (1 - t)) ^ 2 * jacobiWeight a b t) *
              ((G t - (a - (a + b) * t) * F t) ^ 2 / (t * (1 - t)) ^ 2)
            = jacobiWeight a b t * (G t - (a - (a + b) * t) * F t) ^ 2 *
                ((t * (1 - t)) ^ 2 / (t * (1 - t)) ^ 2) := by ring
          _ = _ := by rw [div_self (pow_ne_zero 2 ht1), mul_one]
      rw [hdiv]; ring
    have hderiv_bd : ∀ t ∈ Icc α β,
        HasDerivAt (fun s ↦ (a - (a + b) * s) * (jacobiWeight (a + 1) (b + 1) s * F s ^ 2))
          (jacobiWeight a b t * G t ^ 2 -
            (jacobiWeight (a + 2) (b + 2) t * F' t ^ 2 +
              (a + b) * (jacobiWeight (a + 1) (b + 1) t * F t ^ 2))) t := fun t ht ↦ by
      have htm : t ∈ Ioo (0 : ℝ) 1 := hsub ht
      have hlin : HasDerivAt (fun s : ℝ ↦ a - (a + b) * s) (-(a + b)) t := by
        simpa using ((hasDerivAt_id t).const_mul (a + b)).const_sub a
      have hwF2 : HasDerivAt (fun s ↦ jacobiWeight (a + 1) (b + 1) s * F s ^ 2)
          (2 * jacobiWeight a b t * G t * F t -
            (a - (a + b) * t) * jacobiWeight a b t * F t ^ 2) t := by
        have hd1 := hasDerivAt_jacobiWeight_shifted a b htm
        have hd2 : HasDerivAt (fun s : ℝ ↦ F s ^ 2) (2 * F t * F' t) t :=
          (((hF_deriv t htm).mul (hF_deriv t htm)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun s ↦ sq (F s))).congr_deriv (by ring)
        refine (hd1.mul hd2).congr_deriv ?_
        have hrel1 := jacobiWeight_add_one a b htm
        have ht1 : t * (1 - t) ≠ 0 := mul_ne_zero htm.1.ne' (sub_pos.mpr htm.2).ne'
        have hmul_F' : (t * (1 - t) * jacobiWeight a b t) * (2 * F t * F' t) =
            2 * jacobiWeight a b t * F t * (G t - (a - (a + b) * t) * F t) := by
          dsimp [F']
          calc (t * (1 - t) * jacobiWeight a b t) *
                (2 * F t * ((G t - (a - (a + b) * t) * F t) / (t * (1 - t))))
              = 2 * jacobiWeight a b t * F t *
                  ((t * (1 - t)) * ((G t - (a - (a + b) * t) * F t) / (t * (1 - t)))) := by ring
            _ = _ := by rw [mul_div_cancel₀ _ ht1]
        rw [hrel1, hmul_F']; ring
      refine (hlin.mul hwF2).congr_deriv ?_
      rw [hpt_id t htm]; ring
    have hcG2 : ContinuousOn (fun t ↦ jacobiWeight a b t * G t ^ 2) (Icc α β) :=
      ((continuousOn_jacobiWeight a b).mono hsub).mul ((hG_cont.mono hsub).pow 2)
    have hcF'2 : ContinuousOn (fun t ↦ jacobiWeight (a + 2) (b + 2) t * F' t ^ 2) (Icc α β) :=
      ((continuousOn_jacobiWeight (a + 2) (b + 2)).mono hsub).mul ((hF'_cont.mono hsub).pow 2)
    have hcF2 : ContinuousOn (fun t ↦ (a + b) * (jacobiWeight (a + 1) (b + 1) t * F t ^ 2))
        (Icc α β) :=
      continuousOn_const.mul
        (((continuousOn_jacobiWeight (a + 1) (b + 1)).mono hsub).mul ((hF_cont.mono hsub).pow 2))
    have hc_bd : ContinuousOn
        (fun s ↦ (a - (a + b) * s) * (jacobiWeight (a + 1) (b + 1) s * F s ^ 2)) (Icc α β) :=
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).mul
        (((continuousOn_jacobiWeight (a + 1) (b + 1)).mono hsub).mul ((hF_cont.mono hsub).pow 2))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hc_bd
      (fun t ht ↦ hderiv_bd t ⟨ht.1.le, ht.2.le⟩)
      ((hcG2.sub (hcF'2.add hcF2)).intervalIntegrable_of_Icc hle)
    have hsub_i : ∫ y in α..β, (jacobiWeight a b y * G y ^ 2 -
        (jacobiWeight (a + 2) (b + 2) y * F' y ^ 2 +
          (a + b) * (jacobiWeight (a + 1) (b + 1) y * F y ^ 2))) =
        (∫ y in α..β, jacobiWeight a b y * G y ^ 2) -
        ∫ y in α..β, (jacobiWeight (a + 2) (b + 2) y * F' y ^ 2 +
          (a + b) * (jacobiWeight (a + 1) (b + 1) y * F y ^ 2)) :=
      intervalIntegral.integral_sub (hcG2.intervalIntegrable_of_Icc hle)
        ((hcF'2.add hcF2).intervalIntegrable_of_Icc hle)
    have hadd_i : ∫ y in α..β, (jacobiWeight (a + 2) (b + 2) y * F' y ^ 2 +
        (a + b) * (jacobiWeight (a + 1) (b + 1) y * F y ^ 2)) =
        (∫ y in α..β, jacobiWeight (a + 2) (b + 2) y * F' y ^ 2) +
        ∫ y in α..β, (a + b) * (jacobiWeight (a + 1) (b + 1) y * F y ^ 2) :=
      intervalIntegral.integral_add (hcF'2.intervalIntegrable_of_Icc hle)
        (hcF2.intervalIntegrable_of_Icc hle)
    rw [hsub_i, hadd_i, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo] at hftc
    have hF_sq : ∀ t ∈ Ioo (0 : ℝ) 1,
        jacobiWeight (a + 1) (b + 1) t * F t ^ 2 = H t ^ 2 / jacobiWeight (a + 1) (b + 1) t :=
      fun t ht ↦ by
        have hw1 : jacobiWeight (a + 1) (b + 1) t ≠ 0 := (jacobiWeight_pos _ _ ht).ne'
        dsimp [F]; field_simp [hw1]
    rw [hF_sq β (hsub ⟨hle, le_rfl⟩), hF_sq α (hsub ⟨le_rfl, hle⟩)] at hftc
    linarith
  have hbd_zero : Tendsto (fun n : ℕ ↦
      (a - (a + b) * (1 - seq n)) *
        (H (1 - seq n) ^ 2 / jacobiWeight (a + 1) (b + 1) (1 - seq n)) -
      (a - (a + b) * seq n) *
        (H (seq n) ^ 2 / jacobiWeight (a + 1) (b + 1) (seq n))) atTop (𝓝 0) := by
    have htend_tail_L : Tendsto (fun n : ℕ ↦ ∫ u in Ioo 0 (seq n), jacobiWeight a b u * G u ^ 2)
        atTop (𝓝 0) := by
      have h1 : ∀ n : ℕ, ∫ u in Ioo 0 (seq n), jacobiWeight a b u * G u ^ 2 =
          (∫ u in Ioo (0 : ℝ) 1, jacobiWeight a b u * G u ^ 2) -
          ∫ u in Ioo (seq n) 1, jacobiWeight a b u * G u ^ 2 := fun n ↦ by
        have hs := hseq_mem n
        have hun : Ioo (0 : ℝ) 1 = Ioo 0 (seq n) ∪ Ico (seq n) 1 :=
          (Ioo_union_Ico_eq_Ioo hs.1 (by linarith [hs.2])).symm
        have hdisj : Disjoint (Ioo (0 : ℝ) (seq n)) (Ico (seq n) 1) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2
        have hsp : ∫ u in Ioo (0 : ℝ) 1, jacobiWeight a b u * G u ^ 2 =
            (∫ u in Ioo 0 (seq n), jacobiWeight a b u * G u ^ 2) +
            ∫ u in Ioo (seq n) 1, jacobiWeight a b u * G u ^ 2 := by
          rw [hun, setIntegral_union hdisj measurableSet_Ico
            (hG2.mono_set (Ioo_subset_Ioo_right (by linarith [hs.2])))
            (hG2.mono_set fun x hx ↦ ⟨hs.1.trans_le hx.1, hx.2⟩),
            integral_Ico_eq_integral_Ioo]
        linarith
      have hcov : AECover (volume.restrict (Ioc (0 : ℝ) 1)) atTop
          (fun n : ℕ ↦ Ioc (seq n) 1) := aecover_Ioc_of_Ioc hseq_tend tendsto_const_nhds
      have h2 := hcov.integral_tendsto_of_countably_generated
        ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hG2)
      rw [integral_Ioc_eq_integral_Ioo] at h2
      have h3 : Tendsto (fun n : ℕ ↦ ∫ u in Ioo (seq n) 1, jacobiWeight a b u * G u ^ 2) atTop
          (𝓝 (∫ u in Ioo (0 : ℝ) 1, jacobiWeight a b u * G u ^ 2)) :=
        h2.congr fun n ↦ by
          rw [Measure.restrict_restrict measurableSet_Ioc,
            inter_eq_left.mpr (Ioc_subset_Ioc (hseq_mem n).1.le le_rfl),
            integral_Ioc_eq_integral_Ioo]
      have hsub := tendsto_const_nhds
        (x := ∫ u in Ioo (0 : ℝ) 1, jacobiWeight a b u * G u ^ 2) |>.sub h3
      rw [sub_self] at hsub
      exact hsub.congr fun n ↦ (h1 n).symm
    have htend_tail_R : Tendsto (fun n : ℕ ↦
        ∫ u in Ioo 0 (seq n), jacobiWeight b a u * G (1 - u) ^ 2) atTop (𝓝 0) := by
      have h1 : ∀ n : ℕ, ∫ u in Ioo 0 (seq n), jacobiWeight b a u * G (1 - u) ^ 2 =
          (∫ u in Ioo (0 : ℝ) 1, jacobiWeight b a u * G (1 - u) ^ 2) -
          ∫ u in Ioo (seq n) 1, jacobiWeight b a u * G (1 - u) ^ 2 := fun n ↦ by
        have hs := hseq_mem n
        have hun : Ioo (0 : ℝ) 1 = Ioo 0 (seq n) ∪ Ico (seq n) 1 :=
          (Ioo_union_Ico_eq_Ioo hs.1 (by linarith [hs.2])).symm
        have hdisj : Disjoint (Ioo (0 : ℝ) (seq n)) (Ico (seq n) 1) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2
        have hsp : ∫ u in Ioo (0 : ℝ) 1, jacobiWeight b a u * G (1 - u) ^ 2 =
            (∫ u in Ioo 0 (seq n), jacobiWeight b a u * G (1 - u) ^ 2) +
            ∫ u in Ioo (seq n) 1, jacobiWeight b a u * G (1 - u) ^ 2 := by
          rw [hun, setIntegral_union hdisj measurableSet_Ico
            (hGrev2.mono_set (Ioo_subset_Ioo_right (by linarith [hs.2])))
            (hGrev2.mono_set fun x hx ↦ ⟨hs.1.trans_le hx.1, hx.2⟩),
            integral_Ico_eq_integral_Ioo]
        linarith
      have hcov : AECover (volume.restrict (Ioc (0 : ℝ) 1)) atTop
          (fun n : ℕ ↦ Ioc (seq n) 1) := aecover_Ioc_of_Ioc hseq_tend tendsto_const_nhds
      have h2 := hcov.integral_tendsto_of_countably_generated
        ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hGrev2)
      rw [integral_Ioc_eq_integral_Ioo] at h2
      have h3 : Tendsto (fun n : ℕ ↦ ∫ u in Ioo (seq n) 1, jacobiWeight b a u * G (1 - u) ^ 2) atTop
          (𝓝 (∫ u in Ioo (0 : ℝ) 1, jacobiWeight b a u * G (1 - u) ^ 2)) :=
        h2.congr fun n ↦ by
          rw [Measure.restrict_restrict measurableSet_Ioc,
            inter_eq_left.mpr (Ioc_subset_Ioc (hseq_mem n).1.le le_rfl),
            integral_Ioc_eq_integral_Ioo]
      have hsub := tendsto_const_nhds
        (x := ∫ u in Ioo (0 : ℝ) 1, jacobiWeight b a u * G (1 - u) ^ 2) |>.sub h3
      rw [sub_self] at hsub
      exact hsub.congr fun n ↦ (h1 n).symm
    have hterm_L : Tendsto (fun n : ℕ ↦ H (seq n) ^ 2 / jacobiWeight (a + 1) (b + 1) (seq n))
        atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ div_nonneg (sq_nonneg _)
        (jacobiWeight_nonneg _ _ ⟨(hseq_mem n).1, by linarith [(hseq_mem n).2]⟩))
        (fun n ↦ hH_left_le (seq n) (hseq_mem n))
        (by simpa using htend_tail_L.const_mul ((2 : ℝ) ^ b * (max 1 ((1 / 2 : ℝ) ^ (b - 1)) / a)))
    have hterm_R : Tendsto (fun n : ℕ ↦
        H (1 - seq n) ^ 2 / jacobiWeight (a + 1) (b + 1) (1 - seq n)) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ div_nonneg (sq_nonneg _)
        (jacobiWeight_nonneg _ _ ⟨by linarith [(hseq_mem n).2], by linarith [(hseq_mem n).1]⟩))
        (fun n ↦ hH_right_le (seq n) (hseq_mem n))
        (by simpa using htend_tail_R.const_mul ((2 : ℝ) ^ a * (max 1 ((1 / 2 : ℝ) ^ (a - 1)) / b)))
    have hlin_L : Tendsto (fun n : ℕ ↦ a - (a + b) * seq n) atTop (𝓝 a) := by
      simpa using tendsto_const_nhds.sub (hseq_tend.const_mul (a + b))
    have hlin_R : Tendsto (fun n : ℕ ↦ a - (a + b) * (1 - seq n)) atTop (𝓝 (-b)) := by
      have h := (tendsto_const_nhds (x := a)).sub (h1sub_tend.const_mul (a + b))
      simpa [show a - (a + b) * 1 = -b by ring] using h
    simpa using (hlin_R.mul hterm_R).sub (hlin_L.mul hterm_L)
  -- Step 3: Deduce `w_{a+2,b+2} F'^2 ∈ L¹(0, 1)` and the global commutation identity.
  have hcov : AECover (volume.restrict (Ioc (0 : ℝ) 1)) atTop
      (fun n : ℕ ↦ Ioc (seq n) (1 - seq n)) := aecover_Ioc_of_Ioc hseq_tend h1sub_tend
  have htend_G2 : Tendsto (fun n : ℕ ↦
      ∫ t in Ioo (seq n) (1 - seq n), jacobiWeight a b t * G t ^ 2)
      atTop (𝓝 (∫ t in Ioo (0 : ℝ) 1, jacobiWeight a b t * G t ^ 2)) := by
    have h := hcov.integral_tendsto_of_countably_generated
      ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hG2)
    rw [integral_Ioc_eq_integral_Ioo] at h
    refine h.congr fun n ↦ ?_
    rw [Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc (hseq_mem n).1.le (by linarith [(hseq_mem n).1])),
      integral_Ioc_eq_integral_Ioo]
  have htend_F2 : Tendsto (fun n : ℕ ↦
      ∫ t in Ioo (seq n) (1 - seq n), jacobiWeight (a + 1) (b + 1) t * F t ^ 2)
      atTop (𝓝 (∫ t in Ioo (0 : ℝ) 1, jacobiWeight (a + 1) (b + 1) t * F t ^ 2)) := by
    have h := hcov.integral_tendsto_of_countably_generated
      ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hF2)
    rw [integral_Ioc_eq_integral_Ioo] at h
    refine h.congr fun n ↦ ?_
    rw [Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc (hseq_mem n).1.le (by linarith [(hseq_mem n).1])),
      integral_Ioc_eq_integral_Ioo]
  have hF'2_tend : Tendsto (fun n : ℕ ↦
      ∫ t in Ioo (seq n) (1 - seq n), jacobiWeight (a + 2) (b + 2) t * F' t ^ 2)
      atTop (𝓝 ((∫ t in Ioo (0 : ℝ) 1, jacobiWeight a b t * G t ^ 2) -
        (a + b) * ∫ t in Ioo (0 : ℝ) 1, jacobiWeight (a + 1) (b + 1) t * F t ^ 2)) := by
    have h1 := (htend_G2.sub hbd_zero).sub (htend_F2.const_mul (a + b))
    rw [sub_zero] at h1
    refine h1.congr fun n ↦ ?_; linarith [hcomm_n n]
  have hF'2 : IntegrableOn (fun t ↦ jacobiWeight (a + 2) (b + 2) t * F' t ^ 2) (Ioo 0 1) := by
    set L := (∫ t in Ioo (0 : ℝ) 1, jacobiWeight a b t * G t ^ 2) -
      (a + b) * ∫ t in Ioo (0 : ℝ) 1, jacobiWeight (a + 1) (b + 1) t * F t ^ 2
    have hN_ev := (tendsto_order.mp hF'2_tend).2 (L + 1) (by linarith)
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded (I := L + 1)
      (a₀ := 0) (b₀ := 1) (l := atTop) (a := seq) (b := fun n ↦ 1 - seq n)
      (f := fun t ↦ jacobiWeight (a + 2) (b + 2) t * F' t ^ 2)
      (fun n ↦ ?_) hseq_tend h1sub_tend ?_
    · have hsub : Icc (seq n) (1 - seq n) ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦
        ⟨(hseq_mem n).1.trans_le ht.1, ht.2.trans_lt (by linarith [(hseq_mem n).1])⟩
      exact (((continuousOn_jacobiWeight (a + 2) (b + 2)).mono hsub).mul
        ((hF'_cont.mono hsub).pow 2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · filter_upwards [hN_ev] with n hn
      rw [integral_Ioc_eq_integral_Ioo]
      have heq : ∫ t in Ioo (seq n) (1 - seq n), ‖jacobiWeight (a + 2) (b + 2) t * F' t ^ 2‖ =
          ∫ t in Ioo (seq n) (1 - seq n), jacobiWeight (a + 2) (b + 2) t * F' t ^ 2 :=
        setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
          Real.norm_of_nonneg (mul_nonneg (jacobiWeight_nonneg _ _
            ⟨(hseq_mem n).1.trans ht.1, ht.2.trans (by linarith [(hseq_mem n).1])⟩) (sq_nonneg _))
      rw [heq]; exact hn.le
  have hcomm :
      (∫ t in Ioo (0 : ℝ) 1, jacobiWeight (a + 2) (b + 2) t * F' t ^ 2) +
        (a + b) * (∫ t in Ioo (0 : ℝ) 1, jacobiWeight (a + 1) (b + 1) t * F t ^ 2) =
      ∫ t in Ioo (0 : ℝ) 1, jacobiWeight a b t * G t ^ 2 := by
    have h := hcov.integral_tendsto_of_countably_generated
      ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hF'2)
    rw [integral_Ioc_eq_integral_Ioo] at h
    have h' : Tendsto (fun n : ℕ ↦
        ∫ t in Ioo (seq n) (1 - seq n), jacobiWeight (a + 2) (b + 2) t * F' t ^ 2)
        atTop (𝓝 (∫ t in Ioo (0 : ℝ) 1, jacobiWeight (a + 2) (b + 2) t * F' t ^ 2)) :=
      h.congr fun n ↦ by
        rw [Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.mpr (Ioc_subset_Ioc (hseq_mem n).1.le (by linarith [(hseq_mem n).1])),
          integral_Ioc_eq_integral_Ioo]
    linarith [tendsto_nhds_unique h' hF'2_tend]
  -- Step 4: Mean-zero of `F` against `w_{a+1,b+1}` via IBP on `((1 - t) * H(t))'`.
  have horth_F : ∫ t in Ioo (0 : ℝ) 1, jacobiWeight (a + 1) (b + 1) t * F t = 0 := by
    have hF_eq_H : ∫ t in Ioo (0 : ℝ) 1, jacobiWeight (a + 1) (b + 1) t * F t =
        ∫ t in Ioo (0 : ℝ) 1, H t :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        have hw1 : jacobiWeight (a + 1) (b + 1) t ≠ 0 := (jacobiWeight_pos _ _ ht).ne'
        dsimp [F]; field_simp [hw1]
    rw [hF_eq_H]
    have hH_int : IntegrableOn H (Ioo 0 1) := by
      have hw1 := integrableOn_jacobiWeight (by linarith : 0 < a + 1) (by linarith : 0 < b + 1)
      refine (hw1.add hH_hardy).mono' (hH_cont.aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hw1_pos : 0 < jacobiWeight (a + 1) (b + 1) t := jacobiWeight_pos _ _ ht
      rw [Real.norm_eq_abs]
      change |H t| ≤ jacobiWeight (a + 1) (b + 1) t + H t ^ 2 / jacobiWeight (a + 1) (b + 1) t
      have hsq : 0 ≤ (Real.sqrt (jacobiWeight (a + 1) (b + 1) t) -
          |H t| / Real.sqrt (jacobiWeight (a + 1) (b + 1) t)) ^ 2 := sq_nonneg _
      have hrt : Real.sqrt (jacobiWeight (a + 1) (b + 1) t) ^ 2 = jacobiWeight (a + 1) (b + 1) t :=
        Real.sq_sqrt hw1_pos.le
      have hrt_ne : Real.sqrt (jacobiWeight (a + 1) (b + 1) t) ≠ 0 :=
        (Real.sqrt_pos.mpr hw1_pos).ne'
      rw [sub_sq, div_pow, hrt, sq_abs] at hsq
      have hmid : 2 * Real.sqrt (jacobiWeight (a + 1) (b + 1) t) *
          (|H t| / Real.sqrt (jacobiWeight (a + 1) (b + 1) t)) = 2 * |H t| := by
        field_simp [hrt_ne]
      linarith [abs_nonneg (H t)]
    have h1t_wG : IntegrableOn (fun t ↦ (1 - t) * (jacobiWeight a b t * G t)) (Ioo 0 1) := by
      refine (integrableOn_jacobiWeight_mul_abs ha hb hG_cont hG2).mono'
        (((continuousOn_const.sub continuousOn_id).mul
          ((continuousOn_jacobiWeight a b).mul hG_cont)).aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.2]),
        abs_of_nonneg (jacobiWeight_nonneg a b ht)]
      nlinarith [mul_nonneg (jacobiWeight_nonneg a b ht) (abs_nonneg (G t)), ht.1]
    have hftc_H : ∀ n : ℕ,
        (∫ t in Ioo (seq n) (1 - seq n), (1 - t) * (jacobiWeight a b t * G t)) -
          (∫ t in Ioo (seq n) (1 - seq n), H t) =
        seq n * H (1 - seq n) - (1 - seq n) * H (seq n) := fun n ↦ by
      set α := seq n
      set β := 1 - seq n
      have hα := hseq_mem n
      have hle : α ≤ β := by linarith [hα.2]
      have hsub : Icc α β ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦
        ⟨hα.1.trans_le ht.1, ht.2.trans_lt (by linarith [hα.1])⟩
      have hd : ∀ t ∈ Icc α β,
          HasDerivAt (fun s ↦ (1 - s) * H s) ((1 - t) * (jacobiWeight a b t * G t) - H t) t :=
        fun t ht ↦ by
          have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
            simpa using (hasDerivAt_id t).const_sub 1
          refine (h1.mul (hH_deriv t (hsub ht))).congr_deriv ?_; ring
      have hc1 : ContinuousOn (fun t ↦ (1 - t) * (jacobiWeight a b t * G t)) (Icc α β) :=
        (continuousOn_const.sub continuousOn_id).mul
          (((continuousOn_jacobiWeight a b).mono hsub).mul (hG_cont.mono hsub))
      have hc2 : ContinuousOn H (Icc α β) := hH_cont.mono hsub
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
        ((continuousOn_const.sub continuousOn_id).mul hc2)
        (fun t ht ↦ hd t ⟨ht.1.le, ht.2.le⟩)
        ((hc1.sub hc2).intervalIntegrable_of_Icc hle)
      rw [intervalIntegral.integral_sub (hc1.intervalIntegrable_of_Icc hle)
        (hc2.intervalIntegrable_of_Icc hle),
        intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo] at h
      simpa [α, β, show 1 - (1 - seq n) = seq n by ring] using h
    have htend_1t : Tendsto (fun n : ℕ ↦
        ∫ t in Ioo (seq n) (1 - seq n), (1 - t) * (jacobiWeight a b t * G t))
        atTop (𝓝 (∫ t in Ioo (0 : ℝ) 1, (1 - t) * (jacobiWeight a b t * G t))) := by
      have h := hcov.integral_tendsto_of_countably_generated
        ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr h1t_wG)
      rw [integral_Ioc_eq_integral_Ioo] at h
      refine h.congr fun n ↦ ?_
      rw [Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Ioc (hseq_mem n).1.le (by linarith [(hseq_mem n).1])),
        integral_Ioc_eq_integral_Ioo]
    have htend_H : Tendsto (fun n : ℕ ↦ ∫ t in Ioo (seq n) (1 - seq n), H t)
        atTop (𝓝 (∫ t in Ioo (0 : ℝ) 1, H t)) := by
      have h := hcov.integral_tendsto_of_countably_generated
        ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hH_int)
      rw [integral_Ioc_eq_integral_Ioo] at h
      refine h.congr fun n ↦ ?_
      rw [Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Ioc (hseq_mem n).1.le (by linarith [(hseq_mem n).1])),
        integral_Ioc_eq_integral_Ioo]
    have hH_zero_L : Tendsto (fun n : ℕ ↦ H (seq n)) atTop (𝓝 0) := by
      have h1 : ∀ n : ℕ, H (seq n) =
          (∫ u in Ioo (0 : ℝ) 1, jacobiWeight a b u * G u) -
          ∫ u in Ioo (seq n) 1, jacobiWeight a b u * G u := fun n ↦ by
        have hs := hseq_mem n
        have hun : Ioo (0 : ℝ) 1 = Ioo 0 (seq n) ∪ Ico (seq n) 1 :=
          (Ioo_union_Ico_eq_Ioo hs.1 (by linarith [hs.2])).symm
        have hdisj : Disjoint (Ioo (0 : ℝ) (seq n)) (Ico (seq n) 1) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2
        have hsp : ∫ u in Ioo (0 : ℝ) 1, jacobiWeight a b u * G u =
            H (seq n) + ∫ u in Ioo (seq n) 1, jacobiWeight a b u * G u := by
          rw [hun, setIntegral_union hdisj measurableSet_Ico
            (hint_wG.mono_set (Ioo_subset_Ioo_right (by linarith [hs.2])))
            (hint_wG.mono_set fun x hx ↦ ⟨hs.1.trans_le hx.1, hx.2⟩),
            integral_Ico_eq_integral_Ioo]
        linarith
      have hcovL : AECover (volume.restrict (Ioc (0 : ℝ) 1)) atTop
          (fun n : ℕ ↦ Ioc (seq n) 1) := aecover_Ioc_of_Ioc hseq_tend tendsto_const_nhds
      have h2 := hcovL.integral_tendsto_of_countably_generated
        ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hint_wG)
      rw [integral_Ioc_eq_integral_Ioo] at h2
      have h3 : Tendsto (fun n : ℕ ↦ ∫ u in Ioo (seq n) 1, jacobiWeight a b u * G u) atTop
          (𝓝 (∫ u in Ioo (0 : ℝ) 1, jacobiWeight a b u * G u)) :=
        h2.congr fun n ↦ by
          rw [Measure.restrict_restrict measurableSet_Ioc,
            inter_eq_left.mpr (Ioc_subset_Ioc (hseq_mem n).1.le le_rfl),
            integral_Ioc_eq_integral_Ioo]
      have hsub := tendsto_const_nhds
        (x := ∫ u in Ioo (0 : ℝ) 1, jacobiWeight a b u * G u) |>.sub h3
      rw [sub_self] at hsub
      exact hsub.congr fun n ↦ (h1 n).symm
    have hH_zero_R : Tendsto (fun n : ℕ ↦ H (1 - seq n)) atTop (𝓝 0) := by
      have hcovR : AECover (volume.restrict (Ioc (0 : ℝ) 1)) atTop
          (fun n : ℕ ↦ Ioc (0 : ℝ) (1 - seq n)) := aecover_Ioc_of_Ioc tendsto_const_nhds h1sub_tend
      have h2 := hcovR.integral_tendsto_of_countably_generated
        ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hint_wG)
      rw [integral_Ioc_eq_integral_Ioo, horth0] at h2
      exact h2.congr fun n ↦ by
        rw [Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.mpr (Ioc_subset_Ioc le_rfl (by linarith [(hseq_mem n).1])),
          integral_Ioc_eq_integral_Ioo]
    have hbd_H : Tendsto (fun n : ℕ ↦ seq n * H (1 - seq n) - (1 - seq n) * H (seq n))
        atTop (𝓝 0) := by
      simpa using (hseq_tend.mul hH_zero_R).sub (h1sub_tend.mul hH_zero_L)
    have hH_eq_1t : ∫ t in Ioo (0 : ℝ) 1, H t =
        ∫ t in Ioo (0 : ℝ) 1, (1 - t) * (jacobiWeight a b t * G t) := by
      linarith [tendsto_nhds_unique (htend_1t.sub htend_H) (hbd_H.congr fun n ↦ (hftc_H n).symm)]
    rw [hH_eq_1t]
    have hlin_comb : ∀ t : ℝ, (1 - t) * (jacobiWeight a b t * G t) =
        (b / (a + b)) * (jacobiWeight a b t * G t) +
          (1 / (a + b)) * (jacobiWeight a b t * (a - (a + b) * t) * G t) := fun t ↦ by
      field_simp [(by linarith : a + b ≠ 0)]; ring
    have hint_lin : IntegrableOn (fun t ↦ jacobiWeight a b t * (a - (a + b) * t) * G t) (Ioo 0 1) :=
      ((integrableOn_jacobiWeight_mul_abs ha hb hG_cont hG2).const_mul (a + b)).mono'
        ((((continuousOn_jacobiWeight a b).mul
          (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))).mul
            hG_cont).aestronglyMeasurable measurableSet_Ioo) <| by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (jacobiWeight_nonneg a b ht)]
        have habs : |a - (a + b) * t| ≤ a + b := by
          rw [abs_le]; constructor <;> nlinarith [ht.1, ht.2]
        have hnn : 0 ≤ jacobiWeight a b t * |G t| :=
          mul_nonneg (jacobiWeight_nonneg a b ht) (abs_nonneg _)
        calc jacobiWeight a b t * |a - (a + b) * t| * |G t|
            = |a - (a + b) * t| * (jacobiWeight a b t * |G t|) := by ring
          _ ≤ (a + b) * (jacobiWeight a b t * |G t|) := mul_le_mul_of_nonneg_right habs hnn
    have hsplit : ∫ t in Ioo (0 : ℝ) 1, (1 - t) * (jacobiWeight a b t * G t) =
        (b / (a + b)) * (∫ t in Ioo (0 : ℝ) 1, jacobiWeight a b t * G t) +
        (1 / (a + b)) * (∫ t in Ioo (0 : ℝ) 1, jacobiWeight a b t * (a - (a + b) * t) * G t) := by
      have h1 := integral_add (μ := volume.restrict (Ioo (0 : ℝ) 1))
        (hint_wG.const_mul (b / (a + b))) (hint_lin.const_mul (1 / (a + b)))
      simp only [integral_const_mul] at h1
      rw [← h1]
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ hlin_comb t
    rw [hsplit, horth0, horth1]; ring
  -- Step 5: Apply `jacobi_poincare` to `F` at `(a + 1, b + 1)` and combine with IBP + C-S.
  have hpoin := jacobi_poincare (a := a + 1) (b := b + 1) (by linarith) (by linarith)
    hF_deriv hF'_cont hF2
    (hF'2.congr_fun (fun t _ ↦ by
      rw [show a + 1 + 1 = a + 2 by ring, show b + 1 + 1 = b + 2 by ring]) measurableSet_Ioo)
    horth_F
  have hF'2_eq : ∫ t in Ioo (0 : ℝ) 1, jacobiWeight (a + 1 + 1) (b + 1 + 1) t * F' t ^ 2 =
      ∫ t in Ioo (0 : ℝ) 1, jacobiWeight (a + 2) (b + 2) t * F' t ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
      rw [show a + 1 + 1 = a + 2 by ring, show b + 1 + 1 = b + 2 by ring]
  rw [hF'2_eq] at hpoin
  set c₁ := jacobiPoincareConst (a + 1) (b + 1)
  have hc₁_pos : 0 < c₁ := jacobiPoincareConst_pos (by linarith) (by linarith)
  set A := ∫ t in Ioo (0 : ℝ) 1, jacobiWeight a b t * G t ^ 2
  set B := ∫ t in Ioo (0 : ℝ) 1, jacobiWeight (a + 1) (b + 1) t * F t ^ 2
  set D := ∫ t in Ioo (0 : ℝ) 1, jacobiWeight (a + 1) (b + 1) t * G' t ^ 2
  have hA_nn : 0 ≤ A := setIntegral_nonneg measurableSet_Ioo fun t ht ↦
    mul_nonneg (jacobiWeight_nonneg a b ht) (sq_nonneg _)
  have hD_nn : 0 ≤ D := setIntegral_nonneg measurableSet_Ioo fun t ht ↦
    mul_nonneg (jacobiWeight_nonneg _ _ ht) (sq_nonneg _)
  have hB_le : (a + b + c₁) * B ≤ A := by linarith
  obtain ⟨hHG'_int, hibp⟩ :=
    integral_jacobiWeight_sq_eq_neg_antideriv_mul_deriv ha hb hG hG'_cont hG2 hG'2 horth0 hH_hardy
  have hcs := sq_setIntegral_weighted_le measurableSet_Ioo
    (w := jacobiWeight (a + 1) (b + 1)) (f := F) (g := G')
    (fun t ht ↦ jacobiWeight_nonneg _ _ ht) hF2 hG'2
    (hHG'_int.congr_fun (fun t ht ↦ by
      have hw1 : jacobiWeight (a + 1) (b + 1) t ≠ 0 := (jacobiWeight_pos _ _ ht).ne'
      dsimp [F]; dsimp [H] at *; field_simp [hw1]) measurableSet_Ioo)
  have hL_eq : ∫ t in Ioo (0 : ℝ) 1, jacobiWeight (a + 1) (b + 1) t * F t * G' t =
      ∫ t in Ioo (0 : ℝ) 1, H t * G' t :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      have hw1 : jacobiWeight (a + 1) (b + 1) t ≠ 0 := (jacobiWeight_pos _ _ ht).ne'
      dsimp [F]; field_simp [hw1]
  rw [hL_eq] at hcs
  have hA_sq : A ^ 2 ≤ B * D := by
    have h1 : A ^ 2 = (∫ t in Ioo (0 : ℝ) 1, H t * G' t) ^ 2 := by
      change (∫ t in Ioo (0 : ℝ) 1, jacobiWeight a b t * G t ^ 2) ^ 2 = _
      rw [hibp, neg_sq]
    rw [h1]; exact hcs
  rcases eq_or_lt_of_le hA_nn with h0 | hA_pos
  · rw [← h0, mul_zero]; exact hD_nn
  · have hmul : (a + b + c₁) * A ^ 2 ≤ A * D :=
      calc (a + b + c₁) * A ^ 2 ≤ (a + b + c₁) * (B * D) :=
            mul_le_mul_of_nonneg_left hA_sq (by linarith)
        _ = ((a + b + c₁) * B) * D := by ring
        _ ≤ A * D := mul_le_mul_of_nonneg_right hB_le hD_nn
    nlinarith

end TauCeti
