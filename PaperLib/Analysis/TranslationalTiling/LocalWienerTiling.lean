module

public import PaperLib.Analysis.TranslationalTiling.Periodicity
public import PaperLib.Analysis.TranslationalTiling.UniformDensity
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Local Wiener Inversion and Laplace-Jump Analysis for FLC Translational Tilings

This module develops the harmonic-analytic and distributional core of the Iosevich--Kolountzakis /
Kolountzakis--Lagarias periodicity theorem for one-dimensional `L¹` translational tilings along sets
`S ⊆ ℝ` of finite local complexity (without assuming nonnegativity of the tiling function `ψ`).

## Main declarations

* `MeasureTheory.hasUniformDensityReal_of_flc_of_ae_tsum_eq_one`
* `MeasureTheory.integral_pos_of_flc_of_ae_tsum_eq_one`
-/

@[expose] public section
noncomputable section

open Complex Filter Metric Set
open scoped ContDiff Convolution ENNReal FourierTransform SchwartzMap Topology

namespace MeasureTheory

section FLCGeometry

private lemma flc_bounds_of_strictMono {s : ℤ → ℝ}
    (hs_mono : StrictMono s)
    (hs_fin : (Set.range (fun n : ℤ ↦ s (n + 1) - s n)).Finite) :
    ∃ δ₀ L : ℝ, 0 < δ₀ ∧ δ₀ ≤ L ∧
      (∀ n : ℤ, δ₀ ≤ s (n + 1) - s n) ∧ (∀ n : ℤ, s (n + 1) - s n ≤ L) := by
  classical
  let G : Finset ℝ := hs_fin.toFinset
  have hG_ne : G.Nonempty := ⟨s 1 - s 0, hs_fin.mem_toFinset.mpr ⟨0, rfl⟩⟩
  refine ⟨G.min' hG_ne, G.max' hG_ne, ?_, G.min'_le _ (G.max'_mem hG_ne),
    fun n ↦ G.min'_le _ (hs_fin.mem_toFinset.mpr ⟨n, rfl⟩),
    fun n ↦ G.le_max' _ (hs_fin.mem_toFinset.mpr ⟨n, rfl⟩)⟩
  obtain ⟨n, hn⟩ := hs_fin.mem_toFinset.mp (G.min'_mem hG_ne)
  rw [← hn]; exact sub_pos.mpr (hs_mono (lt_add_one n))

private lemma flc_countable_and_step_lower {S : Set ℝ} {s : ℤ → ℝ}
    (hs_mono : StrictMono s) (hs_range : Set.range s = S)
    (hs_fin : (Set.range (fun n : ℤ ↦ s (n + 1) - s n)).Finite) :
    Countable S ∧ 0 < (flc_bounds_of_strictMono hs_mono hs_fin).choose ∧
      ∀ n : ℤ, (flc_bounds_of_strictMono hs_mono hs_fin).choose ≤ s (n + 1) - s n :=
  ⟨hs_range ▸ Set.countable_range s,
    (flc_bounds_of_strictMono hs_mono hs_fin).choose_spec.choose_spec.1,
    (flc_bounds_of_strictMono hs_mono hs_fin).choose_spec.choose_spec.2.2.1⟩

private lemma flc_step_lower {s : ℤ → ℝ} {δ₀ : ℝ}
    (hlo : ∀ n : ℤ, δ₀ ≤ s (n + 1) - s n) (n : ℤ) (k : ℕ) :
    s n + (k : ℝ) * δ₀ ≤ s (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hg := hlo (n + k)
    rw [show n + ((k + 1 : ℕ) : ℤ) = n + k + 1 by omega]; push_cast; linarith

private lemma flc_step_upper {s : ℤ → ℝ} {L : ℝ}
    (hhi : ∀ n : ℤ, s (n + 1) - s n ≤ L) (n : ℤ) (k : ℕ) :
    s (n + k) ≤ s n + (k : ℝ) * L := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hg := hhi (n + k)
    rw [show n + ((k + 1 : ℕ) : ℤ) = n + k + 1 by omega]; push_cast; linarith

private lemma flc_abs_sub_ge {s : ℤ → ℝ} {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀)
    (hlo : ∀ n : ℤ, δ₀ ≤ s (n + 1) - s n) (m n : ℤ) :
    ((m - n).natAbs : ℝ) * δ₀ ≤ |s m - s n| := by
  rcases le_or_gt n m with hle | hgt
  · set k : ℕ := (m - n).toNat
    have hmk : m = n + k := by omega
    have hk : ((m - n).natAbs : ℝ) = k := by exact_mod_cast (by omega : (m - n).natAbs = k)
    have h1 := flc_step_lower hlo n k
    rw [← hmk] at h1
    have hnn : 0 ≤ s m - s n := by linarith [mul_nonneg (Nat.cast_nonneg k) hδ₀]
    rw [hk, abs_of_nonneg hnn]; linarith
  · set k : ℕ := (n - m).toNat
    have hnm : n = m + k := by omega
    have hk : ((m - n).natAbs : ℝ) = k := by exact_mod_cast (by omega : (m - n).natAbs = k)
    have h1 := flc_step_lower hlo m k
    rw [← hnm] at h1
    have hnp : s m - s n ≤ 0 := by linarith [mul_nonneg (Nat.cast_nonneg k) hδ₀]
    rw [hk, abs_of_nonpos hnp]; linarith

private lemma flc_inter_Icc_card_bound {S : Set ℝ} {s : ℤ → ℝ} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hs_mono : StrictMono s) (hs_range : Set.range s = S)
    (hlo : ∀ n : ℤ, δ₀ ≤ s (n + 1) - s n) (x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (S ∩ Set.Icc x (x + r)).Finite ∧
      ((S ∩ Set.Icc x (x + r)).ncard : ℝ) ≤ r / δ₀ + 1 := by
  classical
  by_cases hne : (S ∩ Set.Icc x (x + r)).Nonempty
  · obtain ⟨y₀, hy₀S, hy₀I⟩ := hne
    obtain ⟨n₀, hn₀⟩ := hs_range ▸ hy₀S
    have hmin_exists : ∃ m : ℤ, m ∈ (Finset.Icc (n₀ - ⌈r / δ₀⌉ - 1) (n₀ + ⌈r / δ₀⌉ + 1)).filter
        (fun k ↦ s k ∈ Set.Icc x (x + r)) := by
      refine ⟨n₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hn₀.symm ▸ hy₀I⟩⟩
      · have h0 : 0 ≤ ⌈r / δ₀⌉ := Int.ceil_nonneg (div_nonneg hr hδ₀.le); omega
      · have h0 : 0 ≤ ⌈r / δ₀⌉ := Int.ceil_nonneg (div_nonneg hr hδ₀.le); omega
    let F : Finset ℤ := (Finset.Icc (n₀ - ⌈r / δ₀⌉ - 1) (n₀ + ⌈r / δ₀⌉ + 1)).filter
      (fun k ↦ s k ∈ Set.Icc x (x + r))
    let m₀ : ℤ := F.min' hmin_exists
    have hm₀_mem : m₀ ∈ F := Finset.min'_mem F hmin_exists
    have hm₀_I : s m₀ ∈ Set.Icc x (x + r) := (Finset.mem_filter.mp hm₀_mem).2
    have hsub_int : ∀ k : ℤ, s k ∈ Set.Icc x (x + r) →
        k ∈ Finset.Icc (n₀ - ⌈r / δ₀⌉ - 1) (n₀ + ⌈r / δ₀⌉ + 1) := by
      intro k hkI
      have hdist : ((k - n₀).natAbs : ℝ) * δ₀ ≤ r := by
        calc ((k - n₀).natAbs : ℝ) * δ₀ ≤ |s k - s n₀| := flc_abs_sub_ge hδ₀.le hlo k n₀
          _ ≤ r := abs_sub_le_iff.mpr ⟨by linarith [hkI.2, (hn₀ ▸ hy₀I).1],
              by linarith [hkI.1, (hn₀ ▸ hy₀I).2]⟩
      have hle_div : ((k - n₀).natAbs : ℝ) ≤ r / δ₀ := (le_div_iff₀ hδ₀).mpr hdist
      have hle_ceil : ((k - n₀).natAbs : ℤ) ≤ ⌈r / δ₀⌉ := by
        rw [← Int.cast_le (R := ℝ)]; exact hle_div.trans (Int.le_ceil _)
      rw [Finset.mem_Icc]; constructor <;> omega
    have hsub2 : S ∩ Set.Icc x (x + r) ⊆
        s '' (Finset.Icc m₀ (m₀ + ⌊r / δ₀⌋) : Set ℤ) := by
      rintro y ⟨hyS, hyI⟩
      obtain ⟨k, rfl⟩ := hs_range ▸ hyS
      have hkF : k ∈ F := Finset.mem_filter.mpr ⟨hsub_int k hyI, hyI⟩
      have hm₀_le_k : m₀ ≤ k := Finset.min'_le F k hkF
      have hdist : ((k - m₀).natAbs : ℝ) * δ₀ ≤ r := by
        calc ((k - m₀).natAbs : ℝ) * δ₀ ≤ |s k - s m₀| := flc_abs_sub_ge hδ₀.le hlo k m₀
          _ ≤ r := abs_sub_le_iff.mpr ⟨by linarith [hyI.2, hm₀_I.1], by linarith [hyI.1, hm₀_I.2]⟩
      have hnat_le : ((k - m₀).natAbs : ℝ) ≤ r / δ₀ := (le_div_iff₀ hδ₀).mpr hdist
      have hnat_fl : ((k - m₀).natAbs : ℤ) ≤ ⌊r / δ₀⌋ := Int.le_floor.mpr hnat_le
      refine ⟨k, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_Icc]
      omega
    have hfin_dom : (Finset.Icc m₀ (m₀ + ⌊r / δ₀⌋) : Set ℤ).Finite := Finset.finite_toSet _
    have hfin : (S ∩ Set.Icc x (x + r)).Finite := (hfin_dom.image s).subset hsub2
    refine ⟨hfin, ?_⟩
    have hcard_le : (S ∩ Set.Icc x (x + r)).ncard ≤ (Finset.Icc m₀ (m₀ + ⌊r / δ₀⌋)).card := by
      calc (S ∩ Set.Icc x (x + r)).ncard
          ≤ (s '' (Finset.Icc m₀ (m₀ + ⌊r / δ₀⌋) : Set ℤ)).ncard :=
            Set.ncard_le_ncard hsub2 (hfin_dom.image s)
        _ = (Finset.Icc m₀ (m₀ + ⌊r / δ₀⌋) : Set ℤ).ncard :=
            Set.ncard_image_of_injective _ hs_mono.injective
        _ = (Finset.Icc m₀ (m₀ + ⌊r / δ₀⌋)).card := Set.ncard_coe_finset _
    have hcard_eq : ((Finset.Icc m₀ (m₀ + ⌊r / δ₀⌋)).card : ℝ) ≤ r / δ₀ + 1 := by
      have hfl_nn : 0 ≤ ⌊r / δ₀⌋ := Int.floor_nonneg.mpr (div_nonneg hr hδ₀.le)
      have hcard_int : ((Finset.Icc m₀ (m₀ + ⌊r / δ₀⌋)).card : ℤ) = ⌊r / δ₀⌋ + 1 := by
        rw [Int.card_Icc_of_le m₀ (m₀ + ⌊r / δ₀⌋) (by omega)]; omega
      have h1 : ((Finset.Icc m₀ (m₀ + ⌊r / δ₀⌋)).card : ℝ) = (⌊r / δ₀⌋ : ℝ) + 1 := by
        exact_mod_cast hcard_int
      rw [h1]; linarith [Int.floor_le (r / δ₀)]
    exact (Nat.cast_le.mpr hcard_le).trans hcard_eq
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact ⟨Set.finite_empty, by simp only [Set.ncard_empty, Nat.cast_zero]; positivity⟩

private lemma flc_count_lintegral_enorm_le {E : Type*} [NormedAddCommGroup E]
    {S : Set ℝ} {s : ℤ → ℝ} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hs_mono : StrictMono s) (hs_range : Set.range s = S)
    (hlo : ∀ n : ℤ, δ₀ ≤ s (n + 1) - s n) {ψ : ℝ → E}
    (hψ_meas : AEStronglyMeasurable ψ volume)
    (a b : ℝ) (hab : a ≤ b) :
    (∑' p : S, ∫⁻ x in Set.Icc a b, ‖ψ (x - p.1)‖ₑ) ≤
      ENNReal.ofReal ((b - a) / δ₀ + 1) * ∫⁻ y, ‖ψ y‖ₑ := by
  have : Countable S := hs_range ▸ Set.countable_range s
  have hterm (p : S) : (∫⁻ x in Set.Icc a b, ‖ψ (x - p.1)‖ₑ) =
      ∫⁻ y, (Set.Icc (a - p.1) (b - p.1)).indicator (fun y ↦ ‖ψ y‖ₑ) y := by
    rw [← lintegral_indicator measurableSet_Icc, ← lintegral_add_right_eq_self _ p.1]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y + p.1 ∈ Set.Icc a b
    · have hy2 : y ∈ Set.Icc (a - p.1) (b - p.1) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      simp [hy, hy2]
    · have hy2 : y ∉ Set.Icc (a - p.1) (b - p.1) :=
        fun h ↦ hy ⟨by linarith [h.1], by linarith [h.2]⟩
      simp [hy, hy2]
  have hswap : (∑' p : S, ∫⁻ x in Set.Icc a b, ‖ψ (x - p.1)‖ₑ) =
      ∫⁻ y, (∑' p : S, (Set.Icc (a - p.1) (b - p.1)).indicator (fun y ↦ ‖ψ y‖ₑ) y) := by
    simp_rw [hterm]
    refine (lintegral_tsum fun p ↦ ?_).symm
    exact hψ_meas.eNorm.indicator measurableSet_Icc
  rw [hswap]
  have hpt (y : ℝ) :
      (∑' p : S, (Set.Icc (a - p.1) (b - p.1)).indicator (fun y ↦ ‖ψ y‖ₑ) y) ≤
        ENNReal.ofReal ((b - a) / δ₀ + 1) * ‖ψ y‖ₑ := by
    have hcard := flc_inter_Icc_card_bound hδ₀ hs_mono hs_range hlo (a - y) (sub_nonneg.mpr hab)
    have hmem (p : S) : y ∈ Set.Icc (a - p.1) (b - p.1) ↔
        p.1 ∈ S ∩ Set.Icc (a - y) (a - y + (b - a)) := by
      simp only [Set.mem_Icc, Set.mem_inter_iff, Subtype.coe_prop, true_and]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    let F : Finset S := hcard.1.toFinset.preimage Subtype.val (fun _ _ _ _ h ↦ Subtype.ext h)
    have hsupp : ∀ p ∉ F,
        (Set.Icc (a - p.1) (b - p.1)).indicator (fun y ↦ ‖ψ y‖ₑ) y = 0 := by
      intro p hp
      refine Set.indicator_of_notMem (fun hmem_y ↦ hp ?_) _
      exact Finset.mem_preimage.mpr (hcard.1.mem_toFinset.mpr ((hmem p).mp hmem_y))
    rw [tsum_eq_sum hsupp]
    calc ∑ p ∈ F, (Set.Icc (a - p.1) (b - p.1)).indicator (fun y ↦ ‖ψ y‖ₑ) y
        ≤ ∑ _ ∈ F, ‖ψ y‖ₑ := Finset.sum_le_sum fun _ _ ↦ Set.indicator_le_self _ _ _
      _ = (F.card : ℝ≥0∞) * ‖ψ y‖ₑ := by simp
      _ ≤ ENNReal.ofReal ((b - a) / δ₀ + 1) * ‖ψ y‖ₑ := by
          gcongr
          have hF_le : F.card ≤ (S ∩ Set.Icc (a - y) (a - y + (b - a))).ncard := by
            rw [Set.ncard_eq_toFinset_card _ hcard.1]
            exact Finset.card_le_card_of_injOn Subtype.val
              (fun _ hp ↦ Finset.mem_preimage.mp hp) (fun _ _ _ _ h ↦ Subtype.ext h)
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal ((Nat.cast_le.mpr hF_le).trans hcard.2)
  calc ∫⁻ y, (∑' p : S, (Set.Icc (a - p.1) (b - p.1)).indicator (fun y ↦ ‖ψ y‖ₑ) y)
      ≤ ∫⁻ y, ENNReal.ofReal ((b - a) / δ₀ + 1) * ‖ψ y‖ₑ := lintegral_mono hpt
    _ = ENNReal.ofReal ((b - a) / δ₀ + 1) * ∫⁻ y, ‖ψ y‖ₑ :=
        lintegral_const_mul'' _ hψ_meas.eNorm

private lemma flc_count_set_integral_le {S : Set ℝ} {s : ℤ → ℝ} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hs_mono : StrictMono s) (hs_range : Set.range s = S)
    (hlo : ∀ n : ℤ, δ₀ ≤ s (n + 1) - s n) {ψ : ℝ → ℝ} (hψ_nn : ∀ u, 0 ≤ ψ u)
    (hψ : Integrable ψ volume) (a b : ℝ) (hab : a ≤ b) :
    (∑' p : S, ∫ x in Set.Icc a b, ψ (x - p.1)) ≤
      ((b - a) / δ₀ + 1) * ∫ y, ψ y := by
  have : Countable S := hs_range ▸ Set.countable_range s
  have hle := flc_count_lintegral_enorm_le hδ₀ hs_mono hs_range hlo hψ.aestronglyMeasurable a b hab
  have hterm (p : S) : ENNReal.ofReal (∫ x in Set.Icc a b, ψ (x - p.1)) =
      ∫⁻ x in Set.Icc a b, ‖ψ (x - p.1)‖ₑ := by
    rw [ofReal_integral_eq_lintegral_ofReal (hψ.comp_sub_right p.1).integrableOn
      (ae_of_all _ fun x ↦ hψ_nn _)]
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hψ_nn _)]
  have h_summ : Summable fun p : S ↦ ∫ x in Set.Icc a b, ψ (x - p.1) := by
    have hsum_top : (∑' p : S, ∫⁻ x in Set.Icc a b, ‖ψ (x - p.1)‖ₑ) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hψ.hasFiniteIntegral.ne) hle
    have h_enorm : (∑' p : S, ‖∫ x in Set.Icc a b, ψ (x - p.1)‖ₑ) ≠ ⊤ := by
      have hfun : (fun p : S ↦ ‖∫ x in Set.Icc a b, ψ (x - p.1)‖ₑ) =
          fun p : S ↦ ∫⁻ x in Set.Icc a b, ‖ψ (x - p.1)‖ₑ := by
        ext p
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (integral_nonneg fun x ↦ hψ_nn _), hterm p]
      rwa [hfun]
    exact (tsum_eNorm_ne_top_iff_summable_norm.mp h_enorm).congr fun p ↦
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ hψ_nn _)
  have h_lhs : ENNReal.ofReal (∑' p : S, ∫ x in Set.Icc a b, ψ (x - p.1)) =
      ∑' p : S, ∫⁻ x in Set.Icc a b, ‖ψ (x - p.1)‖ₑ := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun p ↦ integral_nonneg fun _ ↦ hψ_nn _) h_summ]
    simp_rw [hterm]
  have h0 : 0 ≤ (b - a) / δ₀ + 1 := by
    have := div_nonneg (sub_nonneg.mpr hab) hδ₀.le; linarith
  have h_rhs : ENNReal.ofReal (((b - a) / δ₀ + 1) * ∫ y, ψ y) =
      ENNReal.ofReal ((b - a) / δ₀ + 1) * ∫⁻ y, ‖ψ y‖ₑ := by
    rw [ENNReal.ofReal_mul h0, ofReal_integral_eq_lintegral_ofReal hψ (ae_of_all _ hψ_nn)]
    congr 1; refine lintegral_congr fun y ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hψ_nn _)]
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg h0 (integral_nonneg hψ_nn)), h_lhs, h_rhs]
  exact hle

private lemma flc_tsum_set_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ψ : ℝ → E} (hψ : Integrable ψ volume) {S : Set ℝ} {s : ℤ → ℝ}
    (hs_mono : StrictMono s) (hs_range : Set.range s = S)
    (hs_fin : (Set.range (fun n : ℤ ↦ s (n + 1) - s n)).Finite)
    {a b : ℝ} (hab : a ≤ b) :
    (∀ᵐ x ∂volume.restrict (Set.Icc a b), Summable fun p : S ↦ ‖ψ (x - p.1)‖) ∧
      (Summable fun p : S ↦ ∫ x in Set.Icc a b, ‖ψ (x - p.1)‖) ∧
      (Summable fun p : S ↦ ∫ x in Set.Icc a b, ψ (x - p.1)) ∧
      (∫ x in Set.Icc a b, (∑' p : S, ψ (x - p.1)) =
        ∑' p : S, ∫ x in Set.Icc a b, ψ (x - p.1)) := by
  have : Countable S := hs_range ▸ Set.countable_range s
  obtain ⟨δ₀, -, hδ₀, -, hlo, -⟩ := flc_bounds_of_strictMono hs_mono hs_fin
  have hsum_enorm : (∑' p : S, ∫⁻ x in Set.Icc a b, ‖ψ (x - p.1)‖ₑ) ≠ ⊤ := by
    have hle := flc_count_lintegral_enorm_le hδ₀ hs_mono hs_range hlo
      hψ.aestronglyMeasurable a b hab
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hψ.hasFiniteIntegral.ne) hle
  have h_ae_enorm : ∀ᵐ x ∂volume.restrict (Set.Icc a b),
      (∑' p : S, (‖ψ (x - p.1)‖ₑ : ℝ≥0∞)) < ⊤ := by
    have hlt : ∫⁻ x in Set.Icc a b, (∑' p : S, ‖ψ (x - p.1)‖ₑ) < ⊤ := by
      rw [lintegral_tsum
        (fun (p : S) ↦ (hψ.comp_sub_right p.1).aestronglyMeasurable.restrict.eNorm)]
      exact lt_top_iff_ne_top.mpr hsum_enorm
    exact ae_lt_top' (AEMeasurable.tsum fun (p : S) ↦
      (hψ.comp_sub_right p.1).aestronglyMeasurable.restrict.eNorm) hlt.ne
  have h_ae_summ : ∀ᵐ x ∂volume.restrict (Set.Icc a b),
      Summable fun p : S ↦ ‖ψ (x - p.1)‖ := by
    filter_upwards [h_ae_enorm] with x hx
    exact tsum_eNorm_ne_top_iff_summable_norm.mp hx.ne
  have h_summ_norm : Summable fun p : S ↦ ∫ x in Set.Icc a b, ‖ψ (x - p.1)‖ := by
    have hterm (p : S) : ‖∫ x in Set.Icc a b, ‖ψ (x - p.1)‖‖ₑ =
        ∫⁻ x in Set.Icc a b, ‖ψ (x - p.1)‖ₑ := by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        ofReal_integral_eq_lintegral_ofReal (hψ.comp_sub_right p.1).norm.integrableOn
          (ae_of_all _ fun _ ↦ norm_nonneg _)]
      refine lintegral_congr fun _ ↦ by simp
    have hsum_enorm_norm : (∑' p : S, ‖∫ x in Set.Icc a b, ‖ψ (x - p.1)‖‖ₑ) ≠ ⊤ := by
      simpa only [hterm] using hsum_enorm
    have h_abs := (tsum_eNorm_ne_top_iff_summable_norm.mp hsum_enorm_norm)
    exact h_abs.congr fun p ↦ Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
  have h_summ_val : Summable fun p : S ↦ ∫ x in Set.Icc a b, ψ (x - p.1) :=
    h_summ_norm.of_norm_bounded fun p ↦ norm_integral_le_integral_norm _
  have hint_eq := integral_tsum (fun p : S ↦ (hψ.comp_sub_right p.1).aestronglyMeasurable.restrict)
    hsum_enorm
  exact ⟨h_ae_summ, h_summ_norm, h_summ_val, hint_eq⟩

private lemma flc_tsum_integral_in_compl_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : ℝ → E} (hψ : Integrable ψ volume) {S : Set ℝ} {s : ℤ → ℝ}
    (hs_mono : StrictMono s) (hs_range : Set.range s = S)
    (hs_fin : (Set.range (fun n : ℤ ↦ s (n + 1) - s n)).Finite)
    {x R M : ℝ} (hM : 0 ≤ M) (hR : 2 * M < R) :
    (∑' p : S, if p.1 ∈ Set.Icc x (x + R) then
      ‖∫ u in (Set.Icc (x - p.1) (x + R - p.1))ᶜ, ψ u‖ else 0) ≤
      (2 * M / (flc_bounds_of_strictMono hs_mono hs_fin).choose + 2) * (∫ u, ‖ψ u‖) +
        ((R - 2 * M) / (flc_bounds_of_strictMono hs_mono hs_fin).choose + 1) *
          (∫ u in (Set.Icc (-M) M)ᶜ, ‖ψ u‖) := by
  classical
  obtain ⟨hS_cnt, hδ₀, hlo⟩ := flc_countable_and_step_lower hs_mono hs_range hs_fin
  set δ₀ := (flc_bounds_of_strictMono hs_mono hs_fin).choose
  have hbd_in1 := flc_inter_Icc_card_bound hδ₀ hs_mono hs_range hlo x hM
  have hbd_in2 := flc_inter_Icc_card_bound hδ₀ hs_mono hs_range hlo (x + R - M) hM
  have hbd_mid := flc_inter_Icc_card_bound hδ₀ hs_mono hs_range hlo (x + M) (r := R - 2 * M)
    (by linarith)
  have hbd_all := flc_inter_Icc_card_bound hδ₀ hs_mono hs_range hlo x (r := R) (by linarith)
  let F1 : Finset S :=
    (hbd_in1.1.union hbd_in2.1).toFinset.preimage Subtype.val (fun _ _ _ _ h ↦ Subtype.ext h)
  let F2 : Finset S :=
    hbd_mid.1.toFinset.preimage Subtype.val (fun _ _ _ _ h ↦ Subtype.ext h)
  let F_all : Finset S :=
    hbd_all.1.toFinset.preimage Subtype.val (fun _ _ _ _ h ↦ Subtype.ext h)
  have hsupp : ∀ p ∉ F_all, (if p.1 ∈ Set.Icc x (x + R) then
      ‖∫ u in (Set.Icc (x - p.1) (x + R - p.1))ᶜ, ψ u‖ else 0) = 0 := fun p hp ↦ by
    rw [ite_eq_right_iff]; intro hpI
    exact (hp (Finset.mem_preimage.mpr (hbd_all.1.mem_toFinset.mpr ⟨p.2, hpI⟩))).elim
  rw [tsum_eq_sum hsupp]
  have hterm_bd (p : S) : ‖∫ u in (Set.Icc (x - p.1) (x + R - p.1))ᶜ, ψ u‖ ≤
      ∫ u in (Set.Icc (x - p.1) (x + R - p.1))ᶜ, ‖ψ u‖ := norm_integral_le_integral_norm _
  have hle_split : ∑ p ∈ F_all, (if p.1 ∈ Set.Icc x (x + R) then
      ‖∫ u in (Set.Icc (x - p.1) (x + R - p.1))ᶜ, ψ u‖ else 0) ≤
      (∑ _ ∈ F1, ∫ u, ‖ψ u‖) + (∑ _ ∈ F2, ∫ u in (Set.Icc (-M) M)ᶜ, ‖ψ u‖) := by
    calc ∑ p ∈ F_all, (if p.1 ∈ Set.Icc x (x + R) then
          ‖∫ u in (Set.Icc (x - p.1) (x + R - p.1))ᶜ, ψ u‖ else 0)
        ≤ ∑ p ∈ F_all, ((if p ∈ F1 then ∫ u, ‖ψ u‖ else 0) +
            (if p ∈ F2 then ∫ u in (Set.Icc (-M) M)ᶜ, ‖ψ u‖ else 0)) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          by_cases hpI : p.1 ∈ Set.Icc x (x + R)
          · simp only [hpI, ↓reduceIte]
            by_cases hp1 : p ∈ F1
            · simp only [hp1, ↓reduceIte]
              have h1 : ‖∫ u in (Set.Icc (x - p.1) (x + R - p.1))ᶜ, ψ u‖ ≤ ∫ u, ‖ψ u‖ :=
                (hterm_bd p).trans (setIntegral_le_integral hψ.norm
                  (ae_of_all _ fun _ ↦ norm_nonneg _))
              have h2 : (0 : ℝ) ≤ if p ∈ F2 then ∫ u in (Set.Icc (-M) M)ᶜ, ‖ψ u‖ else 0 := by
                by_cases hp2 : p ∈ F2
                · simp only [hp2, ↓reduceIte]; exact integral_nonneg fun _ ↦ norm_nonneg _
                · simp only [hp2, ↓reduceIte, le_rfl]
              linarith
            · have hp2 : p ∈ F2 := by
                refine Finset.mem_preimage.mpr (hbd_mid.1.mem_toFinset.mpr ⟨p.2, ?_, ?_⟩)
                · by_contra! hlt
                  exact hp1 (Finset.mem_preimage.mpr ((hbd_in1.1.union hbd_in2.1).mem_toFinset.mpr
                    (Or.inl ⟨p.2, hpI.1, hlt.le⟩)))
                · by_contra! hgt
                  exact hp1 (Finset.mem_preimage.mpr ((hbd_in1.1.union hbd_in2.1).mem_toFinset.mpr
                    (Or.inr ⟨p.2, by linarith, by linarith [hpI.2]⟩)))
              simp only [hp1, hp2, ↓reduceIte, zero_add]
              refine (hterm_bd p).trans (setIntegral_mono_set hψ.norm.integrableOn
                (ae_of_all _ fun _ ↦ norm_nonneg _) (Eventually.of_forall fun u hu ↦ ?_))
              simp only [Set.mem_compl_iff, Set.mem_Icc, not_and, not_le] at hu ⊢
              have hp_mid := (hbd_mid.1.mem_toFinset.mp (Finset.mem_preimage.mp hp2)).2
              intro hlo_u
              by_cases hu_lo : x - p.1 ≤ u
              · exact lt_of_le_of_lt (by linarith [hp_mid.2]) (hu hu_lo)
              · exfalso; exact hu_lo (by linarith [hp_mid.1])
          · simp only [hpI, ↓reduceIte]
            have h1 : (0 : ℝ) ≤ if p ∈ F1 then ∫ u, ‖ψ u‖ else 0 := by
              by_cases hp1 : p ∈ F1
              · simp only [hp1, ↓reduceIte]; exact integral_nonneg fun _ ↦ norm_nonneg _
              · simp only [hp1, ↓reduceIte, le_rfl]
            have h2 : (0 : ℝ) ≤ if p ∈ F2 then ∫ u in (Set.Icc (-M) M)ᶜ, ‖ψ u‖ else 0 := by
              by_cases hp2 : p ∈ F2
              · simp only [hp2, ↓reduceIte]; exact integral_nonneg fun _ ↦ norm_nonneg _
              · simp only [hp2, ↓reduceIte, le_rfl]
            exact add_nonneg h1 h2
      _ = (∑ p ∈ F_all, if p ∈ F1 then ∫ u, ‖ψ u‖ else 0) +
            (∑ p ∈ F_all, if p ∈ F2 then ∫ u in (Set.Icc (-M) M)ᶜ, ‖ψ u‖ else 0) :=
          Finset.sum_add_distrib
      _ ≤ (∑ _ ∈ F1, ∫ u, ‖ψ u‖) + (∑ _ ∈ F2, ∫ u in (Set.Icc (-M) M)ᶜ, ‖ψ u‖) := by
          refine add_le_add ?_ ?_
          · rw [← Finset.sum_filter]
            exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
              fun _ _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
          · rw [← Finset.sum_filter]
            exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
              fun _ _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have hF1_card : (F1.card : ℝ) ≤ 2 * M / δ₀ + 2 := by
    have h1 : F1.card ≤
        (S ∩ Set.Icc x (x + M) ∪ S ∩ Set.Icc (x + R - M) (x + R - M + M)).ncard := by
      rw [Set.ncard_eq_toFinset_card _ (hbd_in1.1.union hbd_in2.1)]
      exact Finset.card_le_card_of_injOn Subtype.val (fun _ hp ↦ Finset.mem_preimage.mp hp)
        fun _ _ _ _ h ↦ Subtype.ext h
    have h2 : ((S ∩ Set.Icc x (x + M) ∪ S ∩ Set.Icc (x + R - M) (x + R - M + M)).ncard : ℝ) ≤
        (M / δ₀ + 1) + (M / δ₀ + 1) := by
      have hle := Set.ncard_union_le
        (S ∩ Set.Icc x (x + M)) (S ∩ Set.Icc (x + R - M) (x + R - M + M))
      have hcast :
          ((S ∩ Set.Icc x (x + M) ∪ S ∩ Set.Icc (x + R - M) (x + R - M + M)).ncard : ℝ) ≤
            ((S ∩ Set.Icc x (x + M)).ncard : ℝ) +
              ((S ∩ Set.Icc (x + R - M) (x + R - M + M)).ncard : ℝ) :=
        by exact_mod_cast hle
      exact hcast.trans (add_le_add hbd_in1.2 hbd_in2.2)
    have h3 : (F1.card : ℝ) ≤ (M / δ₀ + 1) + (M / δ₀ + 1) := (Nat.cast_le.mpr h1).trans h2
    linarith [show 2 * M / δ₀ + 2 = (M / δ₀ + 1) + (M / δ₀ + 1) by ring]
  have hF2_card : (F2.card : ℝ) ≤ (R - 2 * M) / δ₀ + 1 := by
    have h1 : F2.card ≤ (S ∩ Set.Icc (x + M) (x + M + (R - 2 * M))).ncard := by
      rw [Set.ncard_eq_toFinset_card _ hbd_mid.1]
      exact Finset.card_le_card_of_injOn Subtype.val (fun _ hp ↦ Finset.mem_preimage.mp hp)
        fun _ _ _ _ h ↦ Subtype.ext h
    exact (Nat.cast_le.mpr h1).trans hbd_mid.2
  refine hle_split.trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hint_nn1 : 0 ≤ ∫ u : ℝ, ‖ψ u‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hint_nn2 : 0 ≤ ∫ u : ℝ in (Set.Icc (-M) M)ᶜ, ‖ψ u‖ :=
    integral_nonneg fun _ ↦ norm_nonneg _
  exact add_le_add
    (mul_le_mul_of_nonneg_right hF1_card hint_nn1)
    (mul_le_mul_of_nonneg_right hF2_card hint_nn2)

private lemma flc_tsum_integral_out_part1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ψ : ℝ → E} (hψ : Integrable ψ volume) {S : Set ℝ} {s : ℤ → ℝ}
    (hs_mono : StrictMono s) (hs_range : Set.range s = S)
    (hs_fin : (Set.range (fun n : ℤ ↦ s (n + 1) - s n)).Finite)
    {x R M : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) :
    let δ₀ := (flc_bounds_of_strictMono hs_mono hs_fin).choose
    let hlo := (flc_countable_and_step_lower hs_mono hs_range hs_fin).2.2
    let hδ₀ := (flc_countable_and_step_lower hs_mono hs_range hs_fin).2.1
    let hbd1 := flc_inter_Icc_card_bound hδ₀ hs_mono hs_range hlo (x - M) hM
    let hbd2 := flc_inter_Icc_card_bound hδ₀ hs_mono hs_range hlo (x + R) hM
    let F1 : Finset S :=
      (hbd1.1.union hbd2.1).toFinset.preimage Subtype.val (fun _ _ _ _ h ↦ Subtype.ext h)
    (Summable fun p : S ↦
      if p.1 ∉ Set.Icc x (x + R) then ‖∫ u in Set.Icc (x - p.1) (x + R - p.1), ψ u‖ else 0) ∧
    (∑ p ∈ F1, (if p.1 ∉ Set.Icc x (x + R) then
      ‖∫ u in Set.Icc (x - p.1) (x + R - p.1), ψ u‖ else 0)) ≤
      (2 * M / δ₀ + 2) * ∫ u, ‖ψ u‖ := by
  classical
  dsimp only
  set δ₀ := (flc_bounds_of_strictMono hs_mono hs_fin).choose
  set hδ₀ := (flc_countable_and_step_lower hs_mono hs_range hs_fin).2.1
  set hlo := (flc_countable_and_step_lower hs_mono hs_range hs_fin).2.2
  have hbd_out1 := flc_inter_Icc_card_bound hδ₀ hs_mono hs_range hlo (x - M) hM
  have hbd_out2 := flc_inter_Icc_card_bound hδ₀ hs_mono hs_range hlo (x + R) hM
  let F1 : Finset S :=
    (hbd_out1.1.union hbd_out2.1).toFinset.preimage Subtype.val (fun _ _ _ _ h ↦ Subtype.ext h)
  have hF1_card : (F1.card : ℝ) ≤ 2 * M / δ₀ + 2 := by
    have h1 : F1.card ≤
        (S ∩ Set.Icc (x - M) (x - M + M) ∪ S ∩ Set.Icc (x + R) (x + R + M)).ncard := by
      rw [Set.ncard_eq_toFinset_card _ (hbd_out1.1.union hbd_out2.1)]
      exact Finset.card_le_card_of_injOn Subtype.val (fun _ hp ↦ Finset.mem_preimage.mp hp)
        fun _ _ _ _ h ↦ Subtype.ext h
    have h2 : ((S ∩ Set.Icc (x - M) (x - M + M) ∪ S ∩ Set.Icc (x + R) (x + R + M)).ncard : ℝ) ≤
        (M / δ₀ + 1) + (M / δ₀ + 1) := by
      have hcast :
          ((S ∩ Set.Icc (x - M) (x - M + M) ∪ S ∩ Set.Icc (x + R) (x + R + M)).ncard : ℝ) ≤
            ((S ∩ Set.Icc (x - M) (x - M + M)).ncard : ℝ) +
              ((S ∩ Set.Icc (x + R) (x + R + M)).ncard : ℝ) :=
        by exact_mod_cast Set.ncard_union_le _ _
      exact hcast.trans (add_le_add hbd_out1.2 hbd_out2.2)
    linarith [(Nat.cast_le.mpr h1).trans h2,
      show 2 * M / δ₀ + 2 = (M / δ₀ + 1) + (M / δ₀ + 1) by ring]
  have hterm_bd (p : S) : ‖∫ u in Set.Icc (x - p.1) (x + R - p.1), ψ u‖ ≤
      ∫ u in Set.Icc (x - p.1) (x + R - p.1), ‖ψ u‖ := norm_integral_le_integral_norm _
  have hsumm_all : Summable fun p : S ↦
      if p.1 ∉ Set.Icc x (x + R) then ‖∫ u in Set.Icc (x - p.1) (x + R - p.1), ψ u‖ else 0 := by
    have h1 := (flc_tsum_set_integral_eq hψ hs_mono hs_range hs_fin
      (by linarith : x ≤ x + R)).2.1
    refine Summable.of_nonneg_of_le (fun p ↦ by split_ifs <;> positivity) (fun p ↦ ?_) h1
    by_cases hpI : p.1 ∈ Set.Icc x (x + R)
    · simp only [hpI, not_true_eq_false, ↓reduceIte]
      exact integral_nonneg fun _ ↦ norm_nonneg _
    · simp only [hpI, not_false_eq_true, ↓reduceIte]
      refine (hterm_bd p).trans_eq ?_
      rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
        ← integral_add_right_eq_self (fun u ↦ (Set.Icc x (x + R)).indicator
          (fun y ↦ ‖ψ (y - p.1)‖) u) p.1]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      by_cases hu : u + p.1 ∈ Set.Icc x (x + R)
      · have hu2 : u ∈ Set.Icc (x - p.1) (x + R - p.1) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
        rw [Set.indicator_of_mem hu2, Set.indicator_of_mem hu, add_sub_cancel_right]
      · have hu2 : u ∉ Set.Icc (x - p.1) (x + R - p.1) :=
          fun h ↦ hu ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [Set.indicator_of_notMem hu2, Set.indicator_of_notMem hu]
  have hpart1 : ∑ p ∈ F1, (if p.1 ∉ Set.Icc x (x + R) then
      ‖∫ u in Set.Icc (x - p.1) (x + R - p.1), ψ u‖ else 0) ≤
      (2 * M / δ₀ + 2) * ∫ u, ‖ψ u‖ := by
    calc ∑ p ∈ F1, (if p.1 ∉ Set.Icc x (x + R) then
          ‖∫ u in Set.Icc (x - p.1) (x + R - p.1), ψ u‖ else 0)
        ≤ ∑ _ ∈ F1, ∫ u, ‖ψ u‖ := Finset.sum_le_sum fun p _ ↦ by
          by_cases hpI : p.1 ∈ Set.Icc x (x + R)
          · simp only [hpI, not_true_eq_false, ↓reduceIte]
            exact integral_nonneg fun _ ↦ norm_nonneg _
          · simp only [hpI, not_false_eq_true, ↓reduceIte]
            exact (hterm_bd p).trans
              (setIntegral_le_integral hψ.norm (ae_of_all _ fun _ ↦ norm_nonneg _))
      _ = (F1.card : ℝ) * ∫ u, ‖ψ u‖ := by simp
      _ ≤ (2 * M / δ₀ + 2) * ∫ u, ‖ψ u‖ :=
          mul_le_mul_of_nonneg_right hF1_card (integral_nonneg fun _ ↦ norm_nonneg _)
  exact ⟨hsumm_all, hpart1⟩

private lemma flc_tsum_integral_out_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ψ : ℝ → E} (hψ : Integrable ψ volume) {S : Set ℝ} {s : ℤ → ℝ}
    (hs_mono : StrictMono s) (hs_range : Set.range s = S)
    (hs_fin : (Set.range (fun n : ℤ ↦ s (n + 1) - s n)).Finite)
    {x R M : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) :
    (∑' p : S, if p.1 ∉ Set.Icc x (x + R) then
      ‖∫ u in Set.Icc (x - p.1) (x + R - p.1), ψ u‖ else 0) ≤
      (2 * M / (flc_bounds_of_strictMono hs_mono hs_fin).choose + 2) * (∫ u, ‖ψ u‖) +
        (R / (flc_bounds_of_strictMono hs_mono hs_fin).choose + 1) *
          (∫ u in (Set.Icc (-M) M)ᶜ, ‖ψ u‖) := by
  classical
  set δ₀ := (flc_bounds_of_strictMono hs_mono hs_fin).choose
  set hδ₀ := (flc_countable_and_step_lower hs_mono hs_range hs_fin).2.1
  set hlo := (flc_countable_and_step_lower hs_mono hs_range hs_fin).2.2
  have hbd_out1 := flc_inter_Icc_card_bound hδ₀ hs_mono hs_range hlo (x - M) hM
  have hbd_out2 := flc_inter_Icc_card_bound hδ₀ hs_mono hs_range hlo (x + R) hM
  let F1 : Finset S :=
    (hbd_out1.1.union hbd_out2.1).toFinset.preimage Subtype.val (fun _ _ _ _ h ↦ Subtype.ext h)
  have hterm_bd (p : S) : ‖∫ u in Set.Icc (x - p.1) (x + R - p.1), ψ u‖ ≤
      ∫ u in Set.Icc (x - p.1) (x + R - p.1), ‖ψ u‖ := norm_integral_le_integral_norm _
  obtain ⟨hsumm_all, hpart1⟩ := flc_tsum_integral_out_part1 hψ hs_mono hs_range hs_fin hM hR
  rw [← hsumm_all.sum_add_tsum_compl (s := F1)]
  have hpart2 : (∑' p : ↥(F1 : Set S)ᶜ, (if p.1.1 ∉ Set.Icc x (x + R) then
      ‖∫ u in Set.Icc (x - p.1.1) (x + R - p.1.1), ψ u‖ else 0)) ≤
      (R / δ₀ + 1) * ∫ u in (Set.Icc (-M) M)ᶜ, ‖ψ u‖ := by
    let ψ_tail : ℝ → ℝ := (Set.Icc (-M) M)ᶜ.indicator (fun u ↦ ‖ψ u‖)
    have hψ_tail_int : Integrable ψ_tail volume := hψ.norm.indicator measurableSet_Icc.compl
    have htail_bound := flc_count_set_integral_le hδ₀ hs_mono hs_range hlo
      (fun u ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) u) hψ_tail_int x (x + R)
      (by linarith)
    rw [show x + R - x = R by ring,
      integral_indicator measurableSet_Icc.compl] at htail_bound
    have hterm_le (p : ↥(F1 : Set S)ᶜ) :
        (if p.1.1 ∉ Set.Icc x (x + R) then
          ‖∫ u in Set.Icc (x - p.1.1) (x + R - p.1.1), ψ u‖ else 0) ≤
        ∫ y in Set.Icc x (x + R), ψ_tail (y - p.1.1) := by
      by_cases hpI : p.1.1 ∈ Set.Icc x (x + R)
      · simp only [hpI, not_true_eq_false, ↓reduceIte]
        exact integral_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _
      · simp only [hpI, not_false_eq_true, ↓reduceIte]
        have hp_far : p.1.1 < x - M ∨ x + R + M < p.1.1 := by
          rcases lt_or_ge p.1.1 x with hlt | hge
          · left; by_contra! hle
            exact p.2 (Finset.mem_preimage.mpr ((hbd_out1.1.union hbd_out2.1).mem_toFinset.mpr
              (Or.inl ⟨p.1.2, hle, by linarith⟩)))
          · right; have hgt : x + R < p.1.1 := lt_of_not_ge fun hle ↦ hpI ⟨hge, hle⟩
            by_contra! hle
            exact p.2 (Finset.mem_preimage.mpr ((hbd_out1.1.union hbd_out2.1).mem_toFinset.mpr
              (Or.inr ⟨p.1.2, hgt.le, hle⟩)))
        have heq_int : ∫ y in Set.Icc x (x + R), ψ_tail (y - p.1.1) =
            ∫ u in Set.Icc (x - p.1.1) (x + R - p.1.1), ‖ψ u‖ := by
          rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
            ← integral_add_right_eq_self (fun y ↦ (Set.Icc x (x + R)).indicator
              (fun y ↦ ψ_tail (y - p.1.1)) y) p.1.1]
          refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
          dsimp only
          by_cases hu : u + p.1.1 ∈ Set.Icc x (x + R)
          · have hu2 : u ∈ Set.Icc (x - p.1.1) (x + R - p.1.1) :=
              ⟨by linarith [hu.1], by linarith [hu.2]⟩
            have hu_out : u ∈ (Set.Icc (-M) M)ᶜ := by
              simp only [Set.mem_compl_iff, Set.mem_Icc, not_and, not_le]
              rcases hp_far with hlt | hgt
              · intro _; linarith [hu.1]
              · intro _; linarith [hu.2]
            rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu2, add_sub_cancel_right]
            exact Set.indicator_of_mem hu_out (fun u ↦ ‖ψ u‖)
          · have hu2 : u ∉ Set.Icc (x - p.1.1) (x + R - p.1.1) :=
              fun h ↦ hu ⟨by linarith [h.1], by linarith [h.2]⟩
            rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu2]
        rw [heq_int]
        exact hterm_bd p.1
    have hsumm_rhs : Summable fun p : S ↦ ∫ y in Set.Icc x (x + R), ψ_tail (y - p.1) := by
      have h1 := (flc_tsum_set_integral_eq hψ_tail_int hs_mono hs_range hs_fin
        (by linarith : x ≤ x + R)).2.1
      exact h1.congr fun p ↦ integral_congr_ae (ae_of_all _ fun y ↦
        Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _))
    have hsumm_sub : Summable fun p : ↥(F1 : Set S)ᶜ ↦
        ∫ y in Set.Icc x (x + R), ψ_tail (y - p.1.1) :=
      hsumm_rhs.subtype (fun p ↦ p ∉ F1)
    have hsumm_lhs : Summable fun p : ↥(F1 : Set S)ᶜ ↦
        if p.1.1 ∉ Set.Icc x (x + R) then
          ‖∫ u in Set.Icc (x - p.1.1) (x + R - p.1.1), ψ u‖ else 0 :=
      hsumm_all.subtype (fun p ↦ p ∉ F1)
    have hsub_le_all : (∑' p : ↥(F1 : Set S)ᶜ, ∫ y in Set.Icc x (x + R), ψ_tail (y - p.1.1)) ≤
        ∑' p : S, ∫ y in Set.Icc x (x + R), ψ_tail (y - p.1) := by
      have hsum_nn : 0 ≤ ∑ p ∈ F1, ∫ y in Set.Icc x (x + R), ψ_tail (y - p.1) :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
          Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _
      linarith [hsumm_rhs.sum_add_tsum_compl (s := F1)]
    calc (∑' p : ↥(F1 : Set S)ᶜ, (if p.1.1 ∉ Set.Icc x (x + R) then
          ‖∫ u in Set.Icc (x - p.1.1) (x + R - p.1.1), ψ u‖ else 0))
        ≤ ∑' p : ↥(F1 : Set S)ᶜ, ∫ y in Set.Icc x (x + R), ψ_tail (y - p.1.1) :=
          Summable.tsum_le_tsum hterm_le hsumm_lhs hsumm_sub
      _ ≤ ∑' p : S, ∫ y in Set.Icc x (x + R), ψ_tail (y - p.1) := hsub_le_all
      _ ≤ (R / δ₀ + 1) * ∫ u in (Set.Icc (-M) M)ᶜ, ‖ψ u‖ := htail_bound
  exact add_le_add hpart1 hpart2

private lemma flc_inter_Icc_card_ge {S : Set ℝ} {s : ℤ → ℝ} {δ₀ L : ℝ}
    (hδ₀ : 0 < δ₀) (hs_mono : StrictMono s) (hs_range : Set.range s = S)
    (hlo : ∀ n : ℤ, δ₀ ≤ s (n + 1) - s n) (hhi : ∀ n : ℤ, s (n + 1) - s n ≤ L)
    (x : ℝ) {r : ℝ} (hr : L ≤ r) :
    r / L - 1 ≤ ((S ∩ Set.Icc x (x + r)).ncard : ℝ) := by
  classical
  have hL : 0 < L := hδ₀.trans_le ((hlo 0).trans (hhi 0))
  have hfin := (flc_inter_Icc_card_bound hδ₀ hs_mono hs_range hlo x (hL.le.trans hr)).1
  set M_hi : ℕ := ⌈|x - s 0| / δ₀⌉₊ + 1
  have hx_lt_hi : x < s M_hi := by
    have h1 := flc_step_lower hlo 0 M_hi; simp only [zero_add] at h1
    have h2 : |x - s 0| < (M_hi : ℝ) * δ₀ := by
      dsimp only [M_hi]; push_cast; linarith [(div_le_iff₀ hδ₀).mp (Nat.le_ceil (|x - s 0| / δ₀))]
    linarith [le_abs_self (x - s 0)]
  have hlo_lt_x : s (-M_hi : ℤ) < x := by
    have h1 := flc_step_lower hlo (-M_hi : ℤ) M_hi; simp only [neg_add_cancel] at h1
    have h2 : |x - s 0| < (M_hi : ℝ) * δ₀ := by
      dsimp only [M_hi]; push_cast; linarith [(div_le_iff₀ hδ₀).mp (Nat.le_ceil (|x - s 0| / δ₀))]
    linarith [neg_abs_le (x - s 0)]
  let I : Finset ℤ := (Finset.Icc (-M_hi : ℤ) (M_hi : ℤ)).filter fun k ↦ x ≤ s k
  have hI_ne : I.Nonempty :=
    ⟨M_hi, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hx_lt_hi.le⟩⟩
  let m₀ : ℤ := I.min' hI_ne
  have hm₀_mem := Finset.mem_filter.mp (Finset.min'_mem I hI_ne)
  have hm₀_lo : -(M_hi : ℤ) < m₀ := lt_of_le_of_ne (Finset.mem_Icc.mp hm₀_mem.1).1
    fun heq ↦ absurd (heq ▸ hm₀_mem.2) (not_le.mpr hlo_lt_x)
  have hm₀_hi : m₀ ≤ (M_hi : ℤ) := (Finset.mem_Icc.mp hm₀_mem.1).2
  have hprev_lt : s (m₀ - 1) < x := by
    by_contra! hle
    have hlt : m₀ ≤ m₀ - 1 := Finset.min'_le I (m₀ - 1) (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩)
    omega
  have hm₀_lt : s m₀ < x + L := by
    have hg := hhi (m₀ - 1)
    rw [show m₀ - 1 + 1 = m₀ by ring] at hg
    linarith
  let K : ℕ := ⌊(r - L) / L⌋₊
  have hsub : s '' (Finset.Icc m₀ (m₀ + K) : Set ℤ) ⊆ S ∩ Set.Icc x (x + r) := by
    rintro y ⟨k, hk, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_Icc] at hk
    refine ⟨hs_range ▸ ⟨k, rfl⟩, ?_, ?_⟩
    · exact hm₀_mem.2.trans (hs_mono.monotone hk.1)
    · set j : ℕ := (k - m₀).toNat
      have hkj : k = m₀ + j := by omega
      have hj_le : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : j ≤ K)
      have hK_le : (K : ℝ) ≤ (r - L) / L := Nat.floor_le (div_nonneg (sub_nonneg.mpr hr) hL.le)
      have hup := flc_step_upper hhi m₀ j
      rw [← hkj] at hup
      have hjL : (j : ℝ) * L ≤ r - L := by
        calc (j : ℝ) * L ≤ (K : ℝ) * L := mul_le_mul_of_nonneg_right hj_le hL.le
          _ ≤ ((r - L) / L) * L := mul_le_mul_of_nonneg_right hK_le hL.le
          _ = r - L := div_mul_cancel₀ _ hL.ne'
      linarith
  have hcard : (K + 1 : ℕ) ≤ (S ∩ Set.Icc x (x + r)).ncard := by
    calc K + 1 = (Finset.Icc m₀ (m₀ + K)).card := by
          have hc : ((Finset.Icc m₀ (m₀ + (K : ℤ))).card : ℤ) = (K : ℤ) + 1 := by
            rw [Int.card_Icc_of_le m₀ (m₀ + K) (by omega)]; omega
          exact_mod_cast hc.symm
      _ = (Finset.Icc m₀ (m₀ + K) : Set ℤ).ncard := (Set.ncard_coe_finset _).symm
      _ = (s '' (Finset.Icc m₀ (m₀ + K) : Set ℤ)).ncard :=
          (Set.ncard_image_of_injective _ hs_mono.injective).symm
      _ ≤ (S ∩ Set.Icc x (x + r)).ncard := Set.ncard_le_ncard hsub hfin
  have hcast : (K : ℝ) + 1 ≤ ((S ∩ Set.Icc x (x + r)).ncard : ℝ) := by exact_mod_cast hcard
  have hfl : (r - L) / L - 1 < (K : ℝ) := Nat.sub_one_lt_floor _
  have heq : (r - L) / L = r / L - 1 := by field_simp [hL.ne']
  linarith

end FLCGeometry

/-! ### 1. Signed FLC Density and Strict Positivity of `∫ ψ` -/

section SignedDensity

private lemma flc_tiling_interval_count_error_term_bound {ψ : ℝ → ℝ} (hψ : Integrable ψ volume)
    {S : Set ℝ} {s : ℤ → ℝ} (hs_mono : StrictMono s) (hs_range : Set.range s = S)
    (hs_fin : (Set.range (fun n : ℤ ↦ s (n + 1) - s n)).Finite)
    (x R : ℝ) (hR_nn : 0 ≤ R) :
    (Summable fun p : S ↦
      if p.1 ∈ Set.Icc x (x + R) then
        ‖∫ u in (Set.Icc (x - p.1) (x + R - p.1))ᶜ, ψ u‖ else 0) ∧
    (Summable fun p : S ↦
      if p.1 ∉ Set.Icc x (x + R) then
        ‖∫ u in Set.Icc (x - p.1) (x + R - p.1), ψ u‖ else 0) := by
  classical
  obtain ⟨_, hδ₀, hlo⟩ := flc_countable_and_step_lower hs_mono hs_range hs_fin
  have hfin_Icc := (flc_inter_Icc_card_bound hδ₀ hs_mono hs_range hlo x hR_nn).1
  let F_in : Finset S :=
    hfin_Icc.toFinset.preimage Subtype.val (fun _ _ _ _ h ↦ Subtype.ext h)
  have h_in : Summable fun p : S ↦
      if p.1 ∈ Set.Icc x (x + R) then
        ‖∫ u in (Set.Icc (x - p.1) (x + R - p.1))ᶜ, ψ u‖ else 0 := by
    refine summable_of_ne_finset_zero (s := F_in) fun p hp ↦ ?_
    rw [ite_eq_right_iff]; intro hpI
    exact (hp (Finset.mem_preimage.mpr (hfin_Icc.mem_toFinset.mpr ⟨p.2, hpI⟩))).elim
  have h_out : Summable fun p : S ↦
      if p.1 ∉ Set.Icc x (x + R) then
        ‖∫ u in Set.Icc (x - p.1) (x + R - p.1), ψ u‖ else 0 := by
    have h1 := (flc_tsum_set_integral_eq hψ hs_mono hs_range hs_fin
      (by linarith : x ≤ x + R)).2.1
    refine Summable.of_nonneg_of_le (fun p ↦ by split_ifs <;> positivity) (fun p ↦ ?_) h1
    by_cases hpI : p.1 ∈ Set.Icc x (x + R)
    · simp only [hpI, not_true_eq_false, ↓reduceIte]; exact integral_nonneg fun _ ↦ norm_nonneg _
    · simp only [hpI, not_false_eq_true, ↓reduceIte]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
        ← integral_add_right_eq_self (fun u ↦ (Set.Icc x (x + R)).indicator
          (fun y ↦ ‖ψ (y - p.1)‖) u) p.1]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      by_cases hu : u + p.1 ∈ Set.Icc x (x + R)
      · have hu2 : u ∈ Set.Icc (x - p.1) (x + R - p.1) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
        rw [Set.indicator_of_mem hu2, Set.indicator_of_mem hu, add_sub_cancel_right]
      · have hu2 : u ∉ Set.Icc (x - p.1) (x + R - p.1) :=
          fun h ↦ hu ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [Set.indicator_of_notMem hu2, Set.indicator_of_notMem hu]
  exact ⟨h_in, h_out⟩

private lemma flc_tiling_interval_count_error {ψ : ℝ → ℝ} (hψ : Integrable ψ volume)
    {S : Set ℝ} {s : ℤ → ℝ} (hs_mono : StrictMono s) (hs_range : Set.range s = S)
    (hs_fin : (Set.range (fun n : ℤ ↦ s (n + 1) - s n)).Finite)
    (htile : ∀ᵐ ξ ∂volume, Summable (fun p : S ↦ ψ (ξ - p.1)) ∧ (∑' p : S, ψ (ξ - p.1)) = 1)
    (x : ℝ) {R M : ℝ} (hM : 0 ≤ M) (hR : 2 * M < R) :
    |R - ((S ∩ Set.Icc x (x + R)).ncard : ℝ) * ∫ u : ℝ, ψ u| ≤
      2 * (2 * M / (flc_bounds_of_strictMono hs_mono hs_fin).choose + 2) * (∫ u, ‖ψ u‖) +
        (2 * R / (flc_bounds_of_strictMono hs_mono hs_fin).choose + 2) *
          (∫ u in (Set.Icc (-M) M)ᶜ, ‖ψ u‖) := by
  classical
  obtain ⟨_, hδ₀, hlo⟩ := flc_countable_and_step_lower hs_mono hs_range hs_fin
  set δ₀ := (flc_bounds_of_strictMono hs_mono hs_fin).choose
  have hR_nn : 0 ≤ R := by linarith
  have hswap := flc_tsum_set_integral_eq hψ hs_mono hs_range hs_fin (by linarith : x ≤ x + R)
  have hae_one : (fun ξ : ℝ ↦ ∑' p : S, ψ (ξ - p.1)) =ᵐ[volume.restrict (Set.Icc x (x + R))]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_restrict_of_ae htile] with ξ hξ
    exact hξ.2
  have hR_eq : R = ∑' p : S, ∫ ξ in Set.Icc x (x + R), ψ (ξ - p.1) := by
    rw [← hswap.2.2.2, integral_congr_ae hae_one, setIntegral_const, Real.volume_real_Icc,
      max_eq_left (by linarith), smul_eq_mul, mul_one]; ring
  have h_shift (p : S) : ∫ ξ in Set.Icc x (x + R), ψ (ξ - p.1) =
      ∫ u in Set.Icc (x - p.1) (x + R - p.1), ψ u := by
    rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
      ← integral_add_right_eq_self (fun y ↦ (Set.Icc x (x + R)).indicator
        (fun ξ ↦ ψ (ξ - p.1)) y) p.1]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    by_cases hu : u + p.1 ∈ Set.Icc x (x + R)
    · have hu2 : u ∈ Set.Icc (x - p.1) (x + R - p.1) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu2, add_sub_cancel_right]
    · have hu2 : u ∉ Set.Icc (x - p.1) (x + R - p.1) :=
        fun h ↦ hu ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu2]
  have hfin_Icc := (flc_inter_Icc_card_bound hδ₀ hs_mono hs_range hlo x hR_nn).1
  let F_in : Finset S :=
    hfin_Icc.toFinset.preimage Subtype.val (fun _ _ _ _ h ↦ Subtype.ext h)
  have hF_in_card : (F_in.card : ℝ) = ((S ∩ Set.Icc x (x + R)).ncard : ℝ) := by
    rw [Set.ncard_eq_toFinset_card _ hfin_Icc]
    have hcard : F_in.card = hfin_Icc.toFinset.card := by
      refine Finset.card_bij (fun p _ ↦ p.1)
        (fun p hp ↦ Finset.mem_preimage.mp hp) (fun _ _ _ _ h ↦ Subtype.ext h) fun y hy ↦ ?_
      have hyS : y ∈ S := (hfin_Icc.mem_toFinset.mp hy).1
      exact ⟨⟨y, hyS⟩, Finset.mem_preimage.mpr hy, rfl⟩
    exact_mod_cast hcard
  have h_summ_shift : Summable fun p : S ↦ ∫ u in Set.Icc (x - p.1) (x + R - p.1), ψ u :=
    hswap.2.2.1.congr fun p ↦ h_shift p
  have h_summ_split : Summable fun p : S ↦
      (if p.1 ∈ Set.Icc x (x + R) then ∫ u : ℝ, ψ u else 0) := by
    refine summable_of_ne_finset_zero (s := F_in) fun p hp ↦ ?_
    rw [ite_eq_right_iff]; intro hpI
    exact (hp (Finset.mem_preimage.mpr (hfin_Icc.mem_toFinset.mpr ⟨p.2, hpI⟩))).elim
  have h_sum_eq : (∑' p : S, if p.1 ∈ Set.Icc x (x + R) then ∫ u : ℝ, ψ u else 0) =
      ((S ∩ Set.Icc x (x + R)).ncard : ℝ) * ∫ u : ℝ, ψ u := by
    rw [tsum_eq_sum (s := F_in) fun p hp ↦ by
      rw [ite_eq_right_iff]; intro hpI
      exact (hp (Finset.mem_preimage.mpr (hfin_Icc.mem_toFinset.mpr ⟨p.2, hpI⟩))).elim]
    have hconst : ∑ p ∈ F_in, (if p.1 ∈ Set.Icc x (x + R) then ∫ u : ℝ, ψ u else 0) =
        ∑ _ ∈ F_in, ∫ u : ℝ, ψ u := Finset.sum_congr rfl fun p hp ↦
      ite_eq_left_iff.mpr fun hnot ↦
        (hnot (hfin_Icc.mem_toFinset.mp (Finset.mem_preimage.mp hp)).2).elim
    rw [hconst, Finset.sum_const, nsmul_eq_mul, hF_in_card]
  have hdiff_summ : Summable fun p : S ↦
      (∫ u in Set.Icc (x - p.1) (x + R - p.1), ψ u) -
        (if p.1 ∈ Set.Icc x (x + R) then ∫ u : ℝ, ψ u else 0) :=
    h_summ_shift.sub h_summ_split
  have h_err_eq : R - ((S ∩ Set.Icc x (x + R)).ncard : ℝ) * ∫ u : ℝ, ψ u =
      ∑' p : S, ((∫ u in Set.Icc (x - p.1) (x + R - p.1), ψ u) -
        (if p.1 ∈ Set.Icc x (x + R) then ∫ u : ℝ, ψ u else 0)) := by
    calc R - ((S ∩ Set.Icc x (x + R)).ncard : ℝ) * ∫ u : ℝ, ψ u
        = (∑' p : S, ∫ ξ in Set.Icc x (x + R), ψ (ξ - p.1)) -
            (∑' p : S, if p.1 ∈ Set.Icc x (x + R) then ∫ u : ℝ, ψ u else 0) := by
          rw [← hR_eq, h_sum_eq]
      _ = (∑' p : S, ∫ u in Set.Icc (x - p.1) (x + R - p.1), ψ u) -
            (∑' p : S, if p.1 ∈ Set.Icc x (x + R) then ∫ u : ℝ, ψ u else 0) := by
          congr 1; exact tsum_congr fun p ↦ h_shift p
      _ = _ := (h_summ_shift.tsum_sub h_summ_split).symm
  have hterm_norm (p : S) :
      ‖(∫ u in Set.Icc (x - p.1) (x + R - p.1), ψ u) -
        (if p.1 ∈ Set.Icc x (x + R) then ∫ u : ℝ, ψ u else 0)‖ =
      (if p.1 ∈ Set.Icc x (x + R) then
        ‖∫ u in (Set.Icc (x - p.1) (x + R - p.1))ᶜ, ψ u‖ else 0) +
      (if p.1 ∉ Set.Icc x (x + R) then
        ‖∫ u in Set.Icc (x - p.1) (x + R - p.1), ψ u‖ else 0) := by
    by_cases hpI : p.1 ∈ Set.Icc x (x + R)
    · simp only [hpI, ↓reduceIte, not_true_eq_false, add_zero]
      have hadd := integral_add_compl (μ := volume) (s := Set.Icc (x - p.1) (x + R - p.1))
        measurableSet_Icc hψ
      have heq : (∫ u in Set.Icc (x - p.1) (x + R - p.1), ψ u) - ∫ u, ψ u =
          -(∫ u in (Set.Icc (x - p.1) (x + R - p.1))ᶜ, ψ u) := by linarith
      rw [heq, norm_neg]
    · simp only [hpI, ↓reduceIte, not_false_eq_true, zero_add, sub_zero]
  obtain ⟨h_in_summ, h_out_summ⟩ :=
    flc_tiling_interval_count_error_term_bound hψ hs_mono hs_range hs_fin x R hR_nn
  have h1_bd := flc_tsum_integral_in_compl_le hψ hs_mono hs_range hs_fin (x := x) hM hR
  have h2_bd := flc_tsum_integral_out_le hψ hs_mono hs_range hs_fin (x := x) hM hR_nn
  have h_norm_tsum : |R - ((S ∩ Set.Icc x (x + R)).ncard : ℝ) * ∫ u : ℝ, ψ u| ≤
      (∑' p : S, if p.1 ∈ Set.Icc x (x + R) then
        ‖∫ u in (Set.Icc (x - p.1) (x + R - p.1))ᶜ, ψ u‖ else 0) +
      (∑' p : S, if p.1 ∉ Set.Icc x (x + R) then
        ‖∫ u in Set.Icc (x - p.1) (x + R - p.1), ψ u‖ else 0) := by
    rw [h_err_eq, ← Real.norm_eq_abs]
    calc ‖∑' p : S, ((∫ u in Set.Icc (x - p.1) (x + R - p.1), ψ u) -
            (if p.1 ∈ Set.Icc x (x + R) then ∫ u : ℝ, ψ u else 0))‖
        ≤ ∑' p : S, ‖(∫ u in Set.Icc (x - p.1) (x + R - p.1), ψ u) -
            (if p.1 ∈ Set.Icc x (x + R) then ∫ u : ℝ, ψ u else 0)‖ :=
          norm_tsum_le_tsum_norm (hdiff_summ.norm)
      _ = ∑' p : S, ((if p.1 ∈ Set.Icc x (x + R) then
            ‖∫ u in (Set.Icc (x - p.1) (x + R - p.1))ᶜ, ψ u‖ else 0) +
            (if p.1 ∉ Set.Icc x (x + R) then
              ‖∫ u in Set.Icc (x - p.1) (x + R - p.1), ψ u‖ else 0)) := by
          congr 1; ext p; exact hterm_norm p
      _ = _ := h_in_summ.tsum_add h_out_summ
  have htail_nn : 0 ≤ ∫ u : ℝ in (Set.Icc (-M) M)ᶜ, ‖ψ u‖ :=
    integral_nonneg fun _ ↦ norm_nonneg _
  have hcoef_le : ((R - 2 * M) / δ₀ + 1) + (R / δ₀ + 1) ≤ 2 * R / δ₀ + 2 := by
    have hM_nn : 0 ≤ 2 * M / δ₀ := div_nonneg (mul_nonneg two_pos.le hM) hδ₀.le
    linarith [show ((R - 2 * M) / δ₀ + 1) + (R / δ₀ + 1) =
      2 * R / δ₀ + 2 - 2 * M / δ₀ by ring]
  have hsum_le : ((2 * M / δ₀ + 2) * (∫ u, ‖ψ u‖) +
        ((R - 2 * M) / δ₀ + 1) * (∫ u in (Set.Icc (-M) M)ᶜ, ‖ψ u‖)) +
        ((2 * M / δ₀ + 2) * (∫ u, ‖ψ u‖) +
          (R / δ₀ + 1) * (∫ u in (Set.Icc (-M) M)ᶜ, ‖ψ u‖)) ≤
      2 * (2 * M / δ₀ + 2) * (∫ u, ‖ψ u‖) +
        (2 * R / δ₀ + 2) * (∫ u in (Set.Icc (-M) M)ᶜ, ‖ψ u‖) := by
    have hmul : (((R - 2 * M) / δ₀ + 1) + (R / δ₀ + 1)) * (∫ u in (Set.Icc (-M) M)ᶜ, ‖ψ u‖) ≤
        (2 * R / δ₀ + 2) * (∫ u in (Set.Icc (-M) M)ᶜ, ‖ψ u‖) :=
      mul_le_mul_of_nonneg_right hcoef_le htail_nn
    linarith
  exact h_norm_tsum.trans ((add_le_add h1_bd h2_bd).trans hsum_le)

private lemma tendsto_setIntegral_compl_Icc_norm_zero {E : Type*} [NormedAddCommGroup E]
    {ψ : ℝ → E} (hψ : Integrable ψ volume) :
    Tendsto (fun M : ℝ ↦ ∫ u in (Set.Icc (-M) M)ᶜ, ‖ψ u‖) atTop (𝓝 0) := by
  have h_tend : Tendsto (fun M : ℝ ↦ ∫ u : ℝ, (Set.Icc (-M) M)ᶜ.indicator (fun y ↦ ‖ψ y‖) u)
      atTop (𝓝 (∫ u : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := fun M u ↦
        (Set.Icc (-M) M)ᶜ.indicator (fun y ↦ ‖ψ y‖) u)
      (bound := fun y ↦ ‖ψ y‖) (f := fun _ ↦ 0) (l := atTop)
      (Eventually.of_forall fun M ↦ hψ.norm.aestronglyMeasurable.indicator measurableSet_Icc.compl)
      (Eventually.of_forall fun M ↦ ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)]
        by_cases hu : u ∈ (Set.Icc (-M) M)ᶜ
        · rw [Set.indicator_of_mem hu]
        · rw [Set.indicator_of_notMem hu]; exact norm_nonneg _)
      hψ.norm
      (ae_of_all _ fun u ↦ tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop (|u| + 1)] with M hM
    have hu_in : u ∈ Set.Icc (-M) M := Set.mem_Icc.mpr (abs_le.mp (by linarith [abs_nonneg u]))
    rw [Set.indicator_of_notMem (by simpa using hu_in : u ∉ (Set.Icc (-M) M)ᶜ)]
  simpa only [integral_zero, integral_indicator measurableSet_Icc.compl] using h_tend

/-- **Strict positivity of the integral of a signed `L¹` FLC tiling.**
Even without assuming `0 ≤ᵐ ψ`, if `ψ ∈ L¹(ℝ)` tiles `ℝ` at level `1` a.e. along a set
`S ⊆ ℝ` of finite local complexity, then `0 < ∫ x, ψ x` (in particular `∫ x, ψ x ≠ 0`). -/
theorem integral_pos_of_flc_of_ae_tsum_eq_one {ψ : ℝ → ℝ} {S : Set ℝ}
    (hψ : Integrable ψ volume) (hS : HasFiniteLocalComplexity S)
    (htile : ∀ᵐ ξ ∂volume, Summable (fun s : S ↦ ψ (ξ - s.1)) ∧ (∑' s : S, ψ (ξ - s.1)) = 1) :
    0 < ∫ x : ℝ, ψ x := by
  obtain ⟨s, hs_mono, hs_range, hs_fin⟩ := hasFiniteLocalComplexity_iff.mp hS
  set δ₀ := (flc_bounds_of_strictMono hs_mono hs_fin).choose
  set L := (flc_bounds_of_strictMono hs_mono hs_fin).choose_spec.choose
  have hδ₀ : 0 < δ₀ := (flc_bounds_of_strictMono hs_mono hs_fin).choose_spec.choose_spec.1
  by_contra! hle
  obtain ⟨M, hM_tail⟩ := eventually_atTop.mp
    ((tendsto_setIntegral_compl_Icc_norm_zero hψ).eventually
      (Iio_mem_nhds (show (0 : ℝ) < δ₀ / 8 by positivity)))
  set M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right M 0
  have hM₀_tail : ∫ u in (Set.Icc (-M₀) M₀)ᶜ, ‖ψ u‖ < δ₀ / 8 := by
    have hsub : (Set.Icc (-M₀) M₀)ᶜ ⊆ (Set.Icc (-M) M)ᶜ :=
      Set.compl_subset_compl.mpr (Set.Icc_subset_Icc (by linarith [le_max_left M 0])
        (by linarith [le_max_left M 0]))
    exact (setIntegral_mono_set hψ.norm.integrableOn (ae_of_all _ fun _ ↦ norm_nonneg _)
      (Eventually.of_forall hsub)).trans_lt (hM_tail M le_rfl)
  set C₀ : ℝ := 2 * (2 * M₀ / δ₀ + 2) * (∫ u, ‖ψ u‖)
  set R : ℝ := max (max (2 * M₀ + 1) (2 * L)) (4 * (C₀ + δ₀ / 4))
  have hR_gt : 2 * M₀ < R :=
    lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans (le_max_left _ _))
  have hR_pos : 0 < R := by linarith
  have herr := flc_tiling_interval_count_error hψ hs_mono hs_range hs_fin htile 0 hM₀_nn hR_gt
  have herr_le : R - ((S ∩ Set.Icc 0 (0 + R)).ncard : ℝ) * ∫ u : ℝ, ψ u ≤
      C₀ + (2 * R / δ₀ + 2) * (δ₀ / 8) := by
    refine (le_abs_self _).trans (herr.trans ?_)
    have h1 : 2 * (2 * M₀ / δ₀ + 2) * (∫ u, ‖ψ u‖) = C₀ := rfl
    have h2 : (2 * R / δ₀ + 2) * ∫ u in (Set.Icc (-M₀) M₀)ᶜ, ‖ψ u‖ ≤
        (2 * R / δ₀ + 2) * (δ₀ / 8) :=
      mul_le_mul_of_nonneg_left hM₀_tail.le (by positivity)
    linarith
  have hncard_nn : 0 ≤ ((S ∩ Set.Icc 0 (0 + R)).ncard : ℝ) * (-∫ u : ℝ, ψ u) :=
    mul_nonneg (Nat.cast_nonneg _) (neg_nonneg.mpr hle)
  have hR_le : R ≤ C₀ + R / 4 + δ₀ / 4 := by
    calc R ≤ R - ((S ∩ Set.Icc 0 (0 + R)).ncard : ℝ) * ∫ u : ℝ, ψ u := by linarith
      _ ≤ C₀ + (2 * R / δ₀ + 2) * (δ₀ / 8) := herr_le
      _ = C₀ + R / 4 + δ₀ / 4 := by field_simp [hδ₀.ne']; ring
  have hR_ge_4 : 4 * (C₀ + δ₀ / 4) ≤ R := le_max_right _ _
  linarith [show 0 < R from hR_pos]

/-- **Signed Kolountzakis--Lagarias FLC density theorem.**
If `ψ ∈ L¹(ℝ)` (not necessarily nonnegative) tiles `ℝ` at level `1` a.e. along a set `S ⊆ ℝ`
of finite local complexity, then `S` has uniform density `(∫ x, ψ x)⁻¹`. -/
theorem hasUniformDensityReal_of_flc_of_ae_tsum_eq_one {ψ : ℝ → ℝ} {S : Set ℝ}
    (hψ : Integrable ψ volume) (hS : HasFiniteLocalComplexity S)
    (htile : ∀ᵐ ξ ∂volume, Summable (fun s : S ↦ ψ (ξ - s.1)) ∧ (∑' s : S, ψ (ξ - s.1)) = 1) :
    HasUniformDensityReal S (∫ x : ℝ, ψ x)⁻¹ := by
  have hint_pos := integral_pos_of_flc_of_ae_tsum_eq_one hψ hS htile
  obtain ⟨s, hs_mono, hs_range, hs_fin⟩ := hasFiniteLocalComplexity_iff.mp hS
  set δ₀ := (flc_bounds_of_strictMono hs_mono hs_fin).choose
  have hδ₀ : 0 < δ₀ := (flc_bounds_of_strictMono hs_mono hs_fin).choose_spec.choose_spec.1
  have hlo : ∀ n : ℤ, δ₀ ≤ s (n + 1) - s n :=
    (flc_bounds_of_strictMono hs_mono hs_fin).choose_spec.choose_spec.2.2.1
  rw [hasUniformDensityReal_iff]
  intro ε hε
  obtain ⟨M, hM_tail⟩ := eventually_atTop.mp
    ((tendsto_setIntegral_compl_Icc_norm_zero hψ).eventually
      (Iio_mem_nhds (show (0 : ℝ) < ε * (∫ x : ℝ, ψ x) * δ₀ / 8 by positivity)))
  set M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right M 0
  have hM₀_tail : ∫ u in (Set.Icc (-M₀) M₀)ᶜ, ‖ψ u‖ < ε * (∫ x : ℝ, ψ x) * δ₀ / 8 := by
    have hsub : (Set.Icc (-M₀) M₀)ᶜ ⊆ (Set.Icc (-M) M)ᶜ :=
      Set.compl_subset_compl.mpr (Set.Icc_subset_Icc (by linarith [le_max_left M 0])
        (by linarith [le_max_left M 0]))
    exact (setIntegral_mono_set hψ.norm.integrableOn (ae_of_all _ fun _ ↦ norm_nonneg _)
      (Eventually.of_forall hsub)).trans_lt (hM_tail M le_rfl)
  set C₀ : ℝ :=
    2 * (2 * M₀ / δ₀ + 2) * (∫ u, ‖ψ u‖) + 2 * (∫ u in (Set.Icc (-M₀) M₀)ᶜ, ‖ψ u‖)
  set R₀ : ℝ := max (2 * M₀ + 1) (4 * C₀ / (ε * (∫ x : ℝ, ψ x)) + 1)
  refine ⟨R₀, by positivity, fun r hr x ↦ ?_⟩
  have hR_gt : 2 * M₀ < r := by
    have h1 : 2 * M₀ + 1 ≤ R₀ := le_max_left _ _
    linarith
  have hr_pos : 0 < r := by linarith
  have hfin := (flc_inter_Icc_card_bound hδ₀ hs_mono hs_range hlo x hr_pos.le).1
  refine ⟨hfin, ?_⟩
  have herr := flc_tiling_interval_count_error hψ hs_mono hs_range hs_fin htile x hM₀_nn hR_gt
  have hdiv_eq : ((S ∩ Set.Icc x (x + r)).ncard : ℝ) / r - (∫ u : ℝ, ψ u)⁻¹ =
      -((r - ((S ∩ Set.Icc x (x + r)).ncard : ℝ) * ∫ u : ℝ, ψ u) / (r * ∫ u : ℝ, ψ u)) := by
    field_simp [hr_pos.ne', hint_pos.ne']
    ring
  rw [hdiv_eq, abs_neg, abs_div, abs_of_pos (mul_pos hr_pos hint_pos), div_lt_iff₀
    (mul_pos hr_pos hint_pos)]
  have htail_nn : 0 ≤ ∫ u in (Set.Icc (-M₀) M₀)ᶜ, ‖ψ u‖ :=
    integral_nonneg fun _ ↦ norm_nonneg _
  have h1 : (2 * r / δ₀) * (∫ u in (Set.Icc (-M₀) M₀)ᶜ, ‖ψ u‖) <
      (ε * (∫ u, ψ u) * r) / 4 := by
    calc (2 * r / δ₀) * (∫ u in (Set.Icc (-M₀) M₀)ᶜ, ‖ψ u‖)
        < (2 * r / δ₀) * (ε * (∫ u, ψ u) * δ₀ / 8) := by
          gcongr
      _ = (ε * (∫ u, ψ u) * r) / 4 := by field_simp [hδ₀.ne']; ring
  have h2 : C₀ < (ε * (∫ u, ψ u) * r) / 2 := by
    have hC₀_lt : 4 * C₀ / (ε * (∫ u, ψ u)) < r := by
      have hle := le_max_right (2 * M₀ + 1) (4 * C₀ / (ε * (∫ x : ℝ, ψ x)) + 1)
      linarith
    have hmul : 4 * C₀ < r * (ε * (∫ u, ψ u)) := (div_lt_iff₀ (mul_pos hε hint_pos)).mp hC₀_lt
    nlinarith
  have herr_expand : |r - ((S ∩ Set.Icc x (x + r)).ncard : ℝ) * ∫ u : ℝ, ψ u| ≤
      C₀ + (2 * r / δ₀) * (∫ u in (Set.Icc (-M₀) M₀)ᶜ, ‖ψ u‖) := by
    refine herr.trans_eq ?_; dsimp only [C₀]; ring
  nlinarith

end SignedDensity

end MeasureTheory
