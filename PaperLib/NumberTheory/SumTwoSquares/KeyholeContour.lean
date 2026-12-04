module

public import PaperLib.NumberTheory.SelbergDelange.HankelContour
public import PaperLib.NumberTheory.SumTwoSquares.ZeroFreeBranch

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import TauCeti.Analysis.Contour.StarConvex

/-!
# Keyhole Contour Shifting for Algebraic-Logarithmic Singularities

Shifts vertical contour integrals of the form $H(s) (s - 1)^{-z} x^s$ from
$\mathrm{Re}(s) = \sigma_0 > 1$ to the left vertical line $\mathrm{Re}(s) = 1 - c$ plus a Hankel
keyhole loop `Complex.hankelSingularityIntegral` around $s = 1$, and provides a truncation
comparison bound at $z = 1 / 2$.

## Main declarations

- `SumTwoSquares.keyhole_contour_shift`: exact Hankel keyhole contour shift matching
  `Complex.hankelSingularityIntegral c H z x`.
- `SumTwoSquares.norm_hankelSingularityIntegral_sub_le`: uniform truncation comparison bound for
  `Complex.hankelSingularityIntegral` at $z = 1 / 2$.
-/

public section

open Complex Real Filter Set MeasureTheory Metric
open scoped Interval Topology

namespace SumTwoSquares

/-! ### Piecewise-`C¹` segment concatenation -/

private noncomputable def concatSegs : List (ℝ → ℂ) → ℝ → ℂ
  | [] => fun _ ↦ 0
  | [g] => g
  | g :: gs => fun t ↦ if t ≤ 1 then g t else concatSegs gs (t - 1)

private lemma concatSegs_zero : ∀ {L : List (ℝ → ℂ)} (hL : L ≠ []),
    concatSegs L 0 = L.head hL 0
  | [], hL => absurd rfl hL
  | [_], _ => rfl
  | _ :: _ :: _, _ => by simp [concatSegs]

private lemma concatSegs_length : ∀ {L : List (ℝ → ℂ)} (hL : L ≠ []),
    concatSegs L (L.length : ℝ) = L.getLast hL 1
  | [], hL => absurd rfl hL
  | [_], _ => by simp [concatSegs]
  | g₁ :: g₂ :: gs, _ => by
    have hne : g₂ :: gs ≠ [] := List.cons_ne_nil _ _
    have hlen : (1 : ℝ) < ((g₁ :: g₂ :: gs : List (ℝ → ℂ)).length : ℝ) := by
      simp only [List.length_cons]
      norm_cast
      omega
    dsimp only [concatSegs]
    split_ifs with hle
    · exact absurd hle hlen.not_ge
    · rw [show ((g₁ :: g₂ :: gs : List (ℝ → ℂ)).length : ℝ) - 1 =
          ((g₂ :: gs : List (ℝ → ℂ)).length : ℝ) by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        ring]
      exact concatSegs_length hne

private lemma isPiecewiseC1On_concatSegs {L : List (ℝ → ℂ)} (hL : L ≠ [])
    (hC1 : ∀ g ∈ L, ContDiffOn ℝ 1 g (Icc 0 1))
    (hjoin : L.IsChain (fun g₁ g₂ ↦ g₁ 1 = g₂ 0)) :
    TauCeti.IsPiecewiseC1On (concatSegs L) 0 (L.length : ℝ) := by
  match L with
  | [] => exact absurd rfl hL
  | [g] =>
    simpa only [concatSegs, List.length_singleton, Nat.cast_one, uIcc_of_le zero_le_one] using
      TauCeti.IsPiecewiseC1On.of_contDiffOn
        (by rw [uIcc_of_le zero_le_one]; exact hC1 g (by simp))
  | g₁ :: g₂ :: gs =>
    have hne : g₂ :: gs ≠ [] := List.cons_ne_nil _ _
    have h1 := TauCeti.IsPiecewiseC1On.of_contDiffOn
      (by rw [uIcc_of_le zero_le_one]; exact hC1 g₁ (by simp))
    have h2 := isPiecewiseC1On_concatSegs hne (fun g hg ↦ hC1 g (by simp [hg])) hjoin.tail
    have h2_shift : TauCeti.IsPiecewiseC1On (fun t ↦ concatSegs (g₂ :: gs) (t + (-1))) 1
        (((g₂ :: gs : List (ℝ → ℂ)).length : ℝ) + 1) := by
      convert h2.comp_add_const (-1) using 1 <;> ring
    have hb : g₁ 1 = concatSegs (g₂ :: gs) (1 + (-1)) := by
      rw [add_neg_cancel, concatSegs_zero hne]
      exact hjoin.rel
    have hlen : ((g₁ :: g₂ :: gs : List (ℝ → ℂ)).length : ℝ) =
        ((g₂ :: gs : List (ℝ → ℂ)).length : ℝ) + 1 := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [hlen]
    refine (h1.if_le h2_shift zero_le_one
      (by linarith [show (0 : ℝ) ≤ ((g₂ :: gs : List (ℝ → ℂ)).length : ℝ) from
        Nat.cast_nonneg _]) hb).congr fun t _ ↦ ?_
    dsimp only [concatSegs]
    split_ifs
    · rfl
    · simp only [sub_eq_add_neg]

private lemma mapsTo_concatSegs :
    ∀ {L : List (ℝ → ℂ)} {Ω : Set ℂ} (_hL : L ≠ [])
      (_hΩ : ∀ g ∈ L, MapsTo g (Icc 0 1) Ω),
      ∀ t ∈ uIcc (0 : ℝ) (L.length : ℝ), concatSegs L t ∈ Ω
  | [], _, hL, _, _, _ => absurd rfl hL
  | [g], _, _, hΩ, t, ht => by
    rw [List.length_singleton, Nat.cast_one, uIcc_of_le zero_le_one] at ht
    exact hΩ g (by simp) ht
  | g₁ :: g₂ :: gs, Ω, _, hΩ, t, ht => by
    have hne : g₂ :: gs ≠ [] := List.cons_ne_nil _ _
    have hnn : (0 : ℝ) ≤ ((g₁ :: g₂ :: gs : List (ℝ → ℂ)).length : ℝ) := Nat.cast_nonneg _
    rw [uIcc_of_le hnn] at ht
    dsimp only [concatSegs]
    split_ifs with ht1
    · exact hΩ g₁ (by simp) ⟨ht.1, ht1⟩
    · push Not at ht1
      have ht_mem : t - 1 ∈ uIcc (0 : ℝ) ((g₂ :: gs : List (ℝ → ℂ)).length : ℝ) := by
        rw [uIcc_of_le (Nat.cast_nonneg _)]
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at ht ⊢
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact mapsTo_concatSegs hne (fun g hg ↦ hΩ g (by simp [hg])) (t - 1) ht_mem

private lemma integral_concatSegs {L : List (ℝ → ℂ)} {Ω : Set ℂ} {F : ℂ → ℂ} (hL : L ≠ [])
    (hΩopen : IsOpen Ω) (hF : DifferentiableOn ℂ F Ω)
    (hC1 : ∀ g ∈ L, ContDiffOn ℝ 1 g (Icc 0 1))
    (hΩ : ∀ g ∈ L, MapsTo g (Icc 0 1) Ω)
    (hjoin : L.IsChain (fun g₁ g₂ ↦ g₁ 1 = g₂ 0)) :
    ∫ t in (0 : ℝ)..(L.length : ℝ), deriv (concatSegs L) t • F (concatSegs L t) =
      (L.map fun g ↦ ∫ t in (0 : ℝ)..1, deriv g t • F (g t)).sum := by
  match L with
  | [] => exact absurd rfl hL
  | [g] => simp [concatSegs]
  | g₁ :: g₂ :: gs =>
    have hne : g₂ :: gs ≠ [] := List.cons_ne_nil _ _
    have hlen_gt : (1 : ℝ) < ((g₁ :: g₂ :: gs : List (ℝ → ℂ)).length : ℝ) := by
      simp only [List.length_cons]; norm_cast; omega
    have hlen_eq : ((g₁ :: g₂ :: gs : List (ℝ → ℂ)).length : ℝ) =
        ((g₂ :: gs : List (ℝ → ℂ)).length : ℝ) + 1 := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    have h_eq₁ : EqOn (concatSegs (g₁ :: g₂ :: gs)) g₁ (uIoo 0 1) := fun t ht ↦ by
      rw [uIoo_of_le zero_le_one] at ht; simp [concatSegs, ht.2.le]
    have h_eq₂ : EqOn (concatSegs (g₁ :: g₂ :: gs)) (fun t ↦ concatSegs (g₂ :: gs) (t - 1))
        (uIoo 1 ((g₁ :: g₂ :: gs : List (ℝ → ℂ)).length : ℝ)) := fun t ht ↦ by
      rw [uIoo_of_le hlen_gt.le] at ht; simp [concatSegs, ht.1.not_ge]
    have h_deriv₁ : EqOn (fun t ↦ deriv (concatSegs (g₁ :: g₂ :: gs)) t •
        F (concatSegs (g₁ :: g₂ :: gs) t)) (fun t ↦ deriv g₁ t • F (g₁ t)) (Ioo 0 1) :=
      fun t ht ↦ by
        have ht' : t ∈ uIoo (0 : ℝ) 1 := by rwa [uIoo_of_le zero_le_one]
        dsimp only; rw [(h_eq₁.deriv isOpen_Ioo) ht', h_eq₁ ht']
    have h_deriv₂ : EqOn (fun t ↦ deriv (concatSegs (g₁ :: g₂ :: gs)) t •
        F (concatSegs (g₁ :: g₂ :: gs) t)) (fun t ↦ deriv (concatSegs (g₂ :: gs)) (t - 1) •
        F (concatSegs (g₂ :: gs) (t - 1)))
        (Ioo 1 ((g₁ :: g₂ :: gs : List (ℝ → ℂ)).length : ℝ)) :=
      fun t ht ↦ by
        have ht' : t ∈ uIoo 1 ((g₁ :: g₂ :: gs : List (ℝ → ℂ)).length : ℝ) := by
          rwa [uIoo_of_le hlen_gt.le]
        have hd := (h_eq₂.deriv isOpen_Ioo) ht'
        have hd2 : deriv (fun u ↦ concatSegs (g₂ :: gs) (u - 1)) t =
            deriv (concatSegs (g₂ :: gs)) (t - 1) := by
          simpa only [sub_eq_add_neg] using deriv_comp_add_const (concatSegs (g₂ :: gs)) (-1) t
        dsimp only; rw [hd, hd2, h_eq₂ ht']
    have hγ := isPiecewiseC1On_concatSegs hL hC1 hjoin
    have hF_cont : ContinuousOn (fun t ↦ F (concatSegs (g₁ :: g₂ :: gs) t))
        (uIcc (0 : ℝ) ((g₁ :: g₂ :: gs : List (ℝ → ℂ)).length : ℝ)) :=
      hF.continuousOn.comp hγ.continuousOn (mapsTo_concatSegs hL hΩ)
    have hint₀ : IntervalIntegrable (fun t ↦ deriv (concatSegs (g₁ :: g₂ :: gs)) t •
        F (concatSegs (g₁ :: g₂ :: gs) t)) volume 0
        ((g₁ :: g₂ :: gs : List (ℝ → ℂ)).length : ℝ) := by
      simpa only [smul_eq_mul, mul_comm] using
        hγ.intervalIntegrable_deriv.continuousOn_mul hF_cont
    have h1_mem : (1 : ℝ) ∈ uIcc (0 : ℝ) ((g₁ :: g₂ :: gs : List (ℝ → ℂ)).length : ℝ) :=
      mem_uIcc.mpr (Or.inl ⟨zero_le_one, hlen_gt.le⟩)
    have hint₁ := hint₀.mono_set (uIcc_subset_uIcc left_mem_uIcc h1_mem)
    have hint₂ := hint₀.mono_set (uIcc_subset_uIcc h1_mem right_mem_uIcc)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂]
    have h_int₁ : ∫ t in (0 : ℝ)..1, deriv (concatSegs (g₁ :: g₂ :: gs)) t •
        F (concatSegs (g₁ :: g₂ :: gs) t) = ∫ t in (0 : ℝ)..1, deriv g₁ t • F (g₁ t) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t ht1 ht
      rw [uIoc_of_le zero_le_one] at ht
      exact h_deriv₁ ⟨ht.1, ht.2.lt_of_ne ht1⟩
    have h_int₂ : ∫ t in (1 : ℝ)..((g₁ :: g₂ :: gs : List (ℝ → ℂ)).length : ℝ),
        deriv (concatSegs (g₁ :: g₂ :: gs)) t • F (concatSegs (g₁ :: g₂ :: gs) t) =
        ∫ t in (0 : ℝ)..((g₂ :: gs : List (ℝ → ℂ)).length : ℝ),
          deriv (concatSegs (g₂ :: gs)) t • F (concatSegs (g₂ :: gs) t) := by
      have hc : ∫ t in (1 : ℝ)..((g₁ :: g₂ :: gs : List (ℝ → ℂ)).length : ℝ),
          deriv (concatSegs (g₁ :: g₂ :: gs)) t • F (concatSegs (g₁ :: g₂ :: gs) t) =
          ∫ t in (1 : ℝ)..((g₁ :: g₂ :: gs : List (ℝ → ℂ)).length : ℝ),
            deriv (concatSegs (g₂ :: gs)) (t - 1) • F (concatSegs (g₂ :: gs) (t - 1)) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [Measure.ae_ne volume ((g₁ :: g₂ :: gs : List (ℝ → ℂ)).length : ℝ)]
          with t htn ht
        rw [uIoc_of_le hlen_gt.le] at ht
        exact h_deriv₂ ⟨ht.1, ht.2.lt_of_ne htn⟩
      rw [hc, intervalIntegral.integral_comp_sub_right
        (fun t ↦ deriv (concatSegs (g₂ :: gs)) t • F (concatSegs (g₂ :: gs) t)) 1,
        sub_self, hlen_eq, add_sub_cancel_right]
    rw [h_int₁, h_int₂,
      integral_concatSegs hne hΩopen hF (fun g hg ↦ hC1 g (by simp [hg]))
        (fun g hg ↦ hΩ g (by simp [hg])) hjoin.tail]
    simp only [List.map_cons, List.sum_cons]

private lemma cauchy_concatSegs {L : List (ℝ → ℂ)} {Ω : Set ℂ} {w₀ : ℂ} {F : ℂ → ℂ}
    (hL : L ≠ []) (hstar : StarConvex ℝ w₀ Ω) (hΩopen : IsOpen Ω)
    (hF : DifferentiableOn ℂ F Ω) (hC1 : ∀ g ∈ L, ContDiffOn ℝ 1 g (Icc 0 1))
    (hΩ : ∀ g ∈ L, MapsTo g (Icc 0 1) Ω)
    (hjoin : L.IsChain (fun g₁ g₂ ↦ g₁ 1 = g₂ 0))
    (hclosed : L.head hL 0 = L.getLast hL 1) :
    (L.map fun g ↦ ∫ t in (0 : ℝ)..1, deriv g t • F (g t)).sum = 0 := by
  rw [← integral_concatSegs hL hΩopen hF hC1 hΩ hjoin]
  exact TauCeti.Contour.cauchyTheorem_starConvex hstar hΩopen hF
    (isPiecewiseC1On_concatSegs hL hC1 hjoin) (mapsTo_concatSegs hL hΩ)
    (by rw [concatSegs_zero hL, concatSegs_length hL]; exact hclosed)

/-! ### Keyhole integrand, segment primitives, and contour shift -/

private noncomputable def keyholeIntegrand (H : ℂ → ℂ) (z : ℂ) (x : ℝ) (s : ℂ) : ℂ :=
  H s * (s - 1) ^ (-z) * (x : ℂ) ^ s

private lemma differentiableOn_keyholeIntegrand {σ₁ σ₂ T₂ x : ℝ} {H : ℂ → ℂ} (z : ℂ)
    (hx : 0 < x) (hH : DifferentiableOn ℂ H (openRect σ₁ σ₂ T₂)) :
    DifferentiableOn ℂ (keyholeIntegrand H z x) (slitOpenRect σ₁ σ₂ T₂) := by
  have hH' : DifferentiableOn ℂ H (slitOpenRect σ₁ σ₂ T₂) :=
    hH.mono fun _ hs ↦ (mem_slitOpenRect.mp hs).1
  have hpow1 : DifferentiableOn ℂ (fun s : ℂ ↦ (s - 1) ^ (-z)) (slitOpenRect σ₁ σ₂ T₂) := by
    refine (differentiableOn_id.sub (differentiableOn_const 1)).cpow_const fun s hs ↦ ?_
    rw [mem_slitOpenRect] at hs
    rw [mem_slitPlane_iff]
    by_cases him : (s - 1).im = 0
    · left
      have hsim : s.im = 0 := by simpa using him
      have hgt : 1 < s.re := by
        by_contra hle
        push Not at hle
        exact hs.2 ⟨hsim, hle⟩
      simpa using hgt
    · exact Or.inr him
  have hpow2 : DifferentiableOn ℂ (fun s : ℂ ↦ (x : ℂ) ^ s) (slitOpenRect σ₁ σ₂ T₂) :=
    (differentiable_id.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))).differentiableOn
  exact (hH'.mul hpow1).mul hpow2

private noncomputable def segLine (w₀ w₁ : ℂ) (t : ℝ) : ℂ :=
  w₀ + (t : ℂ) * (w₁ - w₀)

private lemma contDiffOn_segLine (w₀ w₁ : ℂ) :
    ContDiffOn ℝ 1 (segLine w₀ w₁) (Icc 0 1) :=
  (contDiff_const.add (ofRealCLM.contDiff.mul contDiff_const)).contDiffOn

private lemma deriv_segLine (w₀ w₁ : ℂ) (t : ℝ) :
    deriv (segLine w₀ w₁) t = w₁ - w₀ := by
  have h1 := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (w₁ - w₀)).const_add w₀
  have h_eq : (fun u : ℝ ↦ w₀ + (Complex.ofRealCLM u) * (w₁ - w₀)) = segLine w₀ w₁ := rfl
  rw [h_eq] at h1
  simpa using h1.deriv

private lemma integral_segLine_horz {a b y : ℝ} (hab : a ≠ b) (F : ℂ → ℂ) :
    (∫ t in (0 : ℝ)..1,
        deriv (segLine ((a : ℂ) + (y : ℂ) * I) ((b : ℂ) + (y : ℂ) * I)) t •
          F (segLine ((a : ℂ) + (y : ℂ) * I) ((b : ℂ) + (y : ℂ) * I) t)) =
      ∫ σ in a..b, F ((σ : ℂ) + (y : ℂ) * I) := by
  have hd : ∀ t, deriv (segLine ((a : ℂ) + (y : ℂ) * I) ((b : ℂ) + (y : ℂ) * I)) t =
      ((b - a : ℝ) : ℂ) := fun t ↦ by
    rw [deriv_segLine]; push_cast; ring
  have hseg : ∀ t, segLine ((a : ℂ) + (y : ℂ) * I) ((b : ℂ) + (y : ℂ) * I) t =
      (((b - a) * t + a : ℝ) : ℂ) + (y : ℂ) * I := fun t ↦ by
    dsimp only [segLine]; push_cast; ring
  simp_rw [hd, hseg, smul_eq_mul, intervalIntegral.integral_const_mul]
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [intervalIntegral.integral_comp_mul_add hba a (f := fun σ : ℝ ↦ F ((σ : ℂ) + (y : ℂ) * I)),
    mul_zero, zero_add, mul_one, sub_add_cancel, Complex.real_smul, ← mul_assoc,
    ← ofReal_mul, mul_inv_cancel₀ hba, ofReal_one, one_mul]

private lemma integral_segLine_vert {σ y₀ y₁ : ℝ} (hy : y₀ ≠ y₁) (F : ℂ → ℂ) :
    (∫ t in (0 : ℝ)..1,
        deriv (segLine ((σ : ℂ) + (y₀ : ℂ) * I) ((σ : ℂ) + (y₁ : ℂ) * I)) t •
          F (segLine ((σ : ℂ) + (y₀ : ℂ) * I) ((σ : ℂ) + (y₁ : ℂ) * I) t)) =
      I * ∫ u in y₀..y₁, F ((σ : ℂ) + (u : ℂ) * I) := by
  have hd : ∀ t, deriv (segLine ((σ : ℂ) + (y₀ : ℂ) * I) ((σ : ℂ) + (y₁ : ℂ) * I)) t =
      I * ((y₁ - y₀ : ℝ) : ℂ) := fun t ↦ by
    rw [deriv_segLine]; push_cast; ring
  have hseg : ∀ t, segLine ((σ : ℂ) + (y₀ : ℂ) * I) ((σ : ℂ) + (y₁ : ℂ) * I) t =
      (σ : ℂ) + (((y₁ - y₀) * t + y₀ : ℝ) : ℂ) * I := fun t ↦ by
    dsimp only [segLine]; push_cast; ring
  simp_rw [hd, hseg, smul_eq_mul, intervalIntegral.integral_const_mul]
  have hy' : y₁ - y₀ ≠ 0 := sub_ne_zero.mpr hy.symm
  rw [intervalIntegral.integral_comp_mul_add hy' y₀ (f := fun u : ℝ ↦ F ((σ : ℂ) + (u : ℂ) * I)),
    mul_zero, zero_add, mul_one, sub_add_cancel, Complex.real_smul,
    mul_assoc I ((y₁ - y₀ : ℝ) : ℂ), ← mul_assoc ((y₁ - y₀ : ℝ) : ℂ), ← ofReal_mul,
    mul_inv_cancel₀ hy', ofReal_one, one_mul]

private lemma mapsTo_segLine_horz {σ₁ σ₂ T₂ a b y : ℝ}
    (ha₁ : σ₁ < a) (ha₂ : a < σ₂) (hb₁ : σ₁ < b) (hb₂ : b < σ₂)
    (hy0 : y ≠ 0) (hyT : |y| < T₂) :
    MapsTo (segLine ((a : ℂ) + (y : ℂ) * I) ((b : ℂ) + (y : ℂ) * I)) (Icc 0 1)
      (slitOpenRect σ₁ σ₂ T₂) := by
  intro t ht
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hre : (segLine ((a : ℂ) + (y : ℂ) * I) ((b : ℂ) + (y : ℂ) * I) t).re =
      (1 - t) * a + t * b := by
    dsimp only [segLine]; simp; ring
  have him : (segLine ((a : ℂ) + (y : ℂ) * I) ((b : ℂ) + (y : ℂ) * I) t).im = y := by
    dsimp only [segLine]; simp
  have h_min : min a b ≤ (1 - t) * a + t * b := by
    have hma := min_le_left a b
    have hmb := min_le_right a b
    nlinarith [ht.1, h1t]
  have h_max : (1 - t) * a + t * b ≤ max a b := by
    have hma := le_max_left a b
    have hmb := le_max_right a b
    nlinarith [ht.1, h1t]
  rw [mem_slitOpenRect]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hre]; exact (lt_min ha₁ hb₁).trans_le h_min
  · rw [hre]; exact h_max.trans_lt (max_lt ha₂ hb₂)
  · rwa [him]
  · rintro ⟨h0, _⟩; exact hy0 (him ▸ h0)

private lemma mapsTo_segLine_vert {σ₁ σ₂ T₂ σ y₀ y₁ : ℝ}
    (hσ₁ : σ₁ < σ) (hσ₂ : σ < σ₂) (hy₀ : |y₀| < T₂) (hy₁ : |y₁| < T₂)
    (hbranch : 1 < σ ∨ (0 < y₀ ∧ 0 < y₁) ∨ (y₀ < 0 ∧ y₁ < 0)) :
    MapsTo (segLine ((σ : ℂ) + (y₀ : ℂ) * I) ((σ : ℂ) + (y₁ : ℂ) * I)) (Icc 0 1)
      (slitOpenRect σ₁ σ₂ T₂) := by
  intro t ht
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hre : (segLine ((σ : ℂ) + (y₀ : ℂ) * I) ((σ : ℂ) + (y₁ : ℂ) * I) t).re = σ := by
    dsimp only [segLine]; simp
  have him : (segLine ((σ : ℂ) + (y₀ : ℂ) * I) ((σ : ℂ) + (y₁ : ℂ) * I) t).im =
      (1 - t) * y₀ + t * y₁ := by
    dsimp only [segLine]; simp; ring
  have h_min : min y₀ y₁ ≤ (1 - t) * y₀ + t * y₁ := by
    have hma := min_le_left y₀ y₁
    have hmb := min_le_right y₀ y₁
    nlinarith [ht.1, h1t]
  have h_max : (1 - t) * y₀ + t * y₁ ≤ max y₀ y₁ := by
    have hma := le_max_left y₀ y₁
    have hmb := le_max_right y₀ y₁
    nlinarith [ht.1, h1t]
  rw [mem_slitOpenRect]
  refine ⟨⟨by rw [hre]; exact hσ₁, by rw [hre]; exact hσ₂, ?_⟩, ?_⟩
  · rw [him, abs_lt]
    exact ⟨(lt_min (abs_lt.mp hy₀).1 (abs_lt.mp hy₁).1).trans_le h_min,
      h_max.trans_lt (max_lt (abs_lt.mp hy₀).2 (abs_lt.mp hy₁).2)⟩
  · rintro ⟨h0, hle⟩
    rw [hre] at hle
    rw [him] at h0
    rcases hbranch with h1 | ⟨hp0, hp1⟩ | ⟨hn0, hn1⟩
    · linarith
    · linarith [lt_min hp0 hp1]
    · linarith [max_lt hn0 hn1]

private lemma cpow_r_exp_I_mul {r θ : ℝ} (hr : 0 < r) (hθ₁ : -π < θ) (hθ₂ : θ < π) (z : ℂ) :
    ((r : ℂ) * exp (I * θ)) ^ (-z) = (r : ℂ) ^ (-z) * exp (-(I * z * θ)) := by
  have hre : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hprod : (r : ℂ) * exp (I * θ) ≠ 0 := mul_ne_zero hre (exp_ne_zero _)
  have hlog : log ((r : ℂ) * exp (I * θ)) = (Real.log r : ℂ) + I * θ := by
    rw [Complex.log_ofReal_mul hr (exp_ne_zero _),
      Complex.log_exp (by simpa using hθ₁) (by simpa using hθ₂.le)]
  rw [Complex.cpow_def_of_ne_zero hprod, Complex.cpow_def_of_ne_zero hre, ← ofReal_log hr.le,
    hlog, ← Complex.exp_add]
  congr 1
  ring

private lemma keyhole_arc_eval {r α x : ℝ} {H : ℂ → ℂ} (z : ℂ)
    (hr : 0 < r) (hx : 0 < x) (hα₁ : 0 < α) (hα₂ : α < π / 4) :
    let γ : ℝ → ℂ := fun t ↦ 1 + (r : ℂ) * exp (I * (((1 - 2 * t) * (π - α) : ℝ) : ℂ))
    (∫ t in (0 : ℝ)..1, deriv γ t • keyholeIntegrand H z x (γ t)) =
      -(I * (r : ℂ) ^ (1 - z) * (x : ℂ)) *
        ∫ θ in (-(π - α))..(π - α),
          H (1 + (r : ℂ) * exp (I * θ)) * (x : ℂ) ^ ((r : ℂ) * exp (I * θ)) *
            exp (I * (1 - z) * θ) := by
  intro γ
  set ω : ℝ := π - α with hω_def
  have hω_pos : 0 < ω := by linarith [Real.pi_pos]
  have hd : ∀ t : ℝ, deriv γ t =
      -2 * (ω : ℂ) * I * (r : ℂ) * exp (I * (((1 - 2 * t) * ω : ℝ) : ℂ)) := fun t ↦ by
    have h_lin : HasDerivAt (fun u : ℝ ↦ I * ((1 - 2 * (u : ℂ)) * (ω : ℂ)))
        (-2 * (ω : ℂ) * I) t := by
      have h0 := (((hasDerivAt_const (t : ℂ) (1 : ℂ)).sub
        ((hasDerivAt_id (t : ℂ)).const_mul 2)).mul_const (ω : ℂ)).const_mul I
      exact (h0.comp_ofReal).congr_deriv (by ring)
    have h1 := (h_lin.cexp.const_mul (r : ℂ)).const_add (1 : ℂ)
    have h_eq : (fun u : ℝ ↦ (1 : ℂ) + (r : ℂ) * exp (I * ((1 - 2 * (u : ℂ)) * (ω : ℂ)))) =
        γ := by
      ext u; dsimp only [γ]; rw [hω_def]; push_cast; rfl
    rw [h_eq] at h1
    exact h1.deriv.trans (by push_cast; ring)
  let Φ : ℝ → ℂ := fun θ ↦ H (1 + (r : ℂ) * exp (I * θ)) *
    (x : ℂ) ^ ((r : ℂ) * exp (I * θ)) * exp (I * (1 - z) * θ)
  have h_integrand : ∀ t ∈ Icc (0 : ℝ) 1,
      deriv γ t • keyholeIntegrand H z x (γ t) =
        ((-2 * ω : ℝ) : ℂ) * (I * (r : ℂ) ^ (1 - z) * (x : ℂ) * Φ ((-2 * ω) * t + ω)) := by
    intro t ht
    set θ : ℝ := (-2 * ω) * t + ω with hθ_def
    have hθ_eq : (1 - 2 * t) * ω = θ := by dsimp only [θ]; ring
    have hθ₁ : -π < θ := by
      have hle : -(π - α) ≤ θ := by dsimp only [θ, ω]; nlinarith [ht.1, ht.2, hω_pos]
      linarith
    have hθ₂ : θ < π := by
      have hle : θ ≤ π - α := by dsimp only [θ, ω]; nlinarith [ht.1, ht.2, hω_pos]
      linarith
    have hγ_eq : γ t = 1 + (r : ℂ) * exp (I * θ) := by
      dsimp only [γ]; rw [← hω_def, hθ_eq]
    have hγ_sub : γ t - 1 = (r : ℂ) * exp (I * θ) := by rw [hγ_eq]; ring
    have hx_split : (x : ℂ) ^ (γ t) = (x : ℂ) * (x : ℂ) ^ ((r : ℂ) * exp (I * θ)) := by
      rw [hγ_eq, Complex.cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'), Complex.cpow_one]
    have hr_split : (r : ℂ) * (r : ℂ) ^ (-z) = (r : ℂ) ^ (1 - z) := by
      nth_rw 1 [← Complex.cpow_one (r : ℂ)]
      rw [← Complex.cpow_add _ _ (ofReal_ne_zero.mpr hr.ne'), ← sub_eq_add_neg]
    have hexp_split : exp (I * θ) * exp (-(I * z * θ)) = exp (I * (1 - z) * θ) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hd, show (1 - 2 * t) * ω = θ from hθ_eq, smul_eq_mul, keyholeIntegrand,
      hγ_sub, cpow_r_exp_I_mul hr hθ₁ hθ₂ z, hx_split, hγ_eq]
    dsimp only [Φ]
    push_cast
    linear_combination
      ((-2 : ℂ) * (ω : ℂ) * I * (x : ℂ) * H (1 + (r : ℂ) * exp (I * θ)) *
        (x : ℂ) ^ ((r : ℂ) * exp (I * θ)) * exp (-(I * z * θ)) * exp (I * θ)) * hr_split +
      ((-2 : ℂ) * (ω : ℂ) * I * (x : ℂ) * H (1 + (r : ℂ) * exp (I * θ)) *
        (x : ℂ) ^ ((r : ℂ) * exp (I * θ)) * (r : ℂ) ^ (1 - z)) * hexp_split
  rw [intervalIntegral.integral_congr fun t ht ↦
      h_integrand t (by rwa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul (I * (r : ℂ) ^ (1 - z) * (x : ℂ))]
  have h2ω : -2 * ω ≠ 0 := by linarith
  rw [intervalIntegral.integral_comp_mul_add h2ω ω (f := Φ), mul_zero, zero_add, mul_one,
    show -2 * ω + ω = -ω by ring, intervalIntegral.integral_symm (-ω) ω, smul_neg,
    Complex.real_smul]
  have hcancel : ((-2 * ω : ℝ) : ℂ) * -((((-2 * ω)⁻¹ : ℝ) : ℂ) * ∫ θ in -ω..ω, Φ θ) =
      -(∫ θ in -ω..ω, Φ θ) := by
    rw [show ((-2 * ω : ℝ) : ℂ) * -((((-2 * ω)⁻¹ : ℝ) : ℂ) * ∫ θ in -ω..ω, Φ θ) =
        -((((-2 * ω) * (-2 * ω)⁻¹ : ℝ) : ℂ) * ∫ θ in -ω..ω, Φ θ) by push_cast; ring,
      mul_inv_cancel₀ h2ω, ofReal_one, one_mul]
  calc ((-2 * ω : ℝ) : ℂ) * (I * (r : ℂ) ^ (1 - z) * (x : ℂ) *
        -((-2 * ω : ℝ)⁻¹ • ∫ θ in -ω..ω, Φ θ))
    _ = I * (r : ℂ) ^ (1 - z) * (x : ℂ) *
        (((-2 * ω : ℝ) : ℂ) * -((((-2 * ω)⁻¹ : ℝ) : ℂ) * ∫ θ in -ω..ω, Φ θ)) := by
      rw [Complex.real_smul]; ring
    _ = I * (r : ℂ) ^ (1 - z) * (x : ℂ) * (-(∫ θ in -ω..ω, Φ θ)) := by rw [hcancel]
    _ = -(I * (r : ℂ) ^ (1 - z) * (x : ℂ)) * ∫ θ in -ω..ω, Φ θ := by ring

private lemma contDiffOn_keyholeArc (r α : ℝ) :
    ContDiffOn ℝ 1
      (fun t : ℝ ↦ 1 + (r : ℂ) * exp (I * (((1 - 2 * t) * (π - α) : ℝ) : ℂ))) (Icc 0 1) := by
  have h_lin : ContDiff ℝ 1 (fun t : ℝ ↦ I * (((1 - 2 * t) * (π - α) : ℝ) : ℂ)) :=
    contDiff_const.mul (ofRealCLM.contDiff.comp
      ((contDiff_const.sub (contDiff_const.mul contDiff_id)).mul contDiff_const))
  exact (contDiff_const.add (contDiff_const.mul h_lin.cexp)).contDiffOn

private lemma mapsTo_keyholeArc {σ₁ σ₂ T₂ r α : ℝ} (hr0 : 0 < r) (hrσ₁ : σ₁ < 1 - r)
    (hrσ₂ : 1 + r < σ₂) (hrT₂ : r < T₂) (hα₁ : 0 < α) (hα₂ : α < π / 4) :
    MapsTo (fun t : ℝ ↦ 1 + (r : ℂ) * exp (I * (((1 - 2 * t) * (π - α) : ℝ) : ℂ))) (Icc 0 1)
      (slitOpenRect σ₁ σ₂ T₂) := by
  intro t ht
  set θ : ℝ := (1 - 2 * t) * (π - α) with hθ_def
  have hω_pos : 0 < π - α := by linarith [Real.pi_pos]
  have hθ_bd : |θ| ≤ π - α := by
    dsimp only [θ]; rw [abs_mul, abs_of_pos hω_pos]
    have h12t : |1 - 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact (mul_le_mul_of_nonneg_right h12t hω_pos.le).trans_eq (one_mul _)
  have hθ_lt : |θ| < π := hθ_bd.trans_lt (by linarith)
  have hcos : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
  have hsin : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
  have hre : (1 + (r : ℂ) * exp (I * θ)).re = 1 + r * Real.cos θ := by
    rw [add_re, one_re, mul_re, ofReal_re, ofReal_im, mul_comm I (θ : ℂ),
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  have him : (1 + (r : ℂ) * exp (I * θ)).im = r * Real.sin θ := by
    rw [add_im, one_im, zero_add, mul_im, ofReal_re, ofReal_im, mul_comm I (θ : ℂ),
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  rw [mem_slitOpenRect]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hre]; nlinarith [(abs_le.mp hcos).1]
  · rw [hre]; nlinarith [(abs_le.mp hcos).2]
  · rw [him, abs_mul, abs_of_pos hr0]
    exact (mul_le_mul_of_nonneg_left hsin hr0.le).trans_lt (by linarith)
  · rintro ⟨h0, hle⟩
    rw [him] at h0
    have hsin0 : Real.sin θ = 0 := (mul_eq_zero.mp h0).resolve_left hr0.ne'
    have hθ0 : θ = 0 := by
      rcases Real.sin_eq_zero_iff.mp hsin0 with ⟨k, hk⟩
      have hk0 : |(k : ℝ)| < 1 := by
        have hk' : |(k : ℝ) * π| < π := by simpa [hk] using hθ_lt
        rw [abs_mul, abs_of_pos Real.pi_pos] at hk'
        exact (lt_div_iff₀ Real.pi_pos).mpr hk' |> fun h ↦ by
          simpa [div_self Real.pi_ne_zero] using h
      have hk_lt : -1 < k ∧ k < 1 := by exact_mod_cast abs_lt.mp hk0
      have hk_int : k = 0 := by omega
      subst hk_int; simp at hk; exact hk.symm
    rw [hre, hθ0, Real.cos_zero, mul_one] at hle
    linarith

/-! ### Integrability and branch-cut convergence -/

private lemma norm_cpow_neg_le_of_norm_bounds {w : ℂ} {r R : ℝ} (z : ℂ)
    (hr : 0 < r) (hlb : r ≤ ‖w‖) (hub : ‖w‖ ≤ R) :
    ‖w ^ (-z)‖ ≤ max (r ^ (-z.re)) (R ^ (-z.re)) * Real.exp (π * |z.im|) := by
  have hw_ne : w ≠ 0 := fun h0 ↦ by linarith [norm_zero (E := ℂ) ▸ h0 ▸ hlb]
  rw [Complex.norm_cpow_of_ne_zero hw_ne, neg_re, neg_im, div_eq_mul_inv, ← Real.exp_neg]
  refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity)
  · by_cases hzre : 0 ≤ -z.re
    · exact (Real.rpow_le_rpow (norm_nonneg w) hub hzre).trans (le_max_right _ _)
    · push Not at hzre
      exact (Real.rpow_le_rpow_of_nonpos hr hlb hzre.le).trans (le_max_left _ _)
  · refine Real.exp_le_exp.mpr ?_
    rw [show -(w.arg * -z.im) = w.arg * z.im by ring]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul (abs_arg_le_pi w) le_rfl (abs_nonneg _) Real.pi_pos.le)

private lemma leftVertical_integrable {σ₁ c σ₂ T T₂ x : ℝ} {H : ℂ → ℂ} (z : ℂ)
    (hσ₁ : σ₁ < 1 - c) (hc : 0 < c) (hcσ₂ : 1 - c < σ₂) (hT₂ : T < T₂) (hx : 0 < x)
    (hH : DifferentiableOn ℂ H (openRect σ₁ σ₂ T₂)) :
    IntegrableOn (fun u : ℝ ↦ keyholeIntegrand H z x (((1 - c : ℝ) : ℂ) + (u : ℂ) * I))
      (Icc (-T) T) := by
  let g : ℝ → ℂ := fun u ↦ keyholeIntegrand H z x (((1 - c : ℝ) : ℂ) + (u : ℂ) * I)
  have hmem : ∀ u ∈ Icc (-T) T, (((1 - c : ℝ) : ℂ) + (u : ℂ) * I) ∈ openRect σ₁ σ₂ T₂ := by
    intro u hu
    rw [mem_openRect]
    exact ⟨by simpa using hσ₁, by simpa using hcσ₂, by
      simpa using (abs_le.mpr ⟨hu.1, hu.2⟩).trans_lt hT₂⟩
  have hcontH : ContinuousOn (fun u : ℝ ↦ H (((1 - c : ℝ) : ℂ) + (u : ℂ) * I)) (Icc (-T) T) :=
    hH.continuousOn.comp
      (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn hmem
  obtain ⟨M_H, hM_H⟩ := (isCompact_Icc.bddAbove_image hcontH.norm)
  have hg_cont : ContinuousOn g (Icc (-T) T \ {0}) := by
    refine ((hcontH.mono Set.sdiff_subset).mul ?_).mul ?_
    · refine ContinuousOn.cpow_const (by fun_prop) fun u hu ↦ ?_
      rw [mem_slitPlane_iff]; right; simpa using hu.2
    · exact (Continuous.const_cpow (by fun_prop)
        (Or.inl (ofReal_ne_zero.mpr hx.ne'))).continuousOn
  have h_ae_meas : AEStronglyMeasurable g (volume.restrict (Icc (-T) T)) := by
    have hm1 : AEStronglyMeasurable g (volume.restrict (Icc (-T) T \ {0})) :=
      hg_cont.aestronglyMeasurable (measurableSet_Icc.diff (measurableSet_singleton 0))
    have h_ae_set : (Icc (-T) T \ ({0} : Set ℝ)) =ᵐ[volume] Icc (-T) T := by
      filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u hu
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hu⟩⟩
    rwa [Measure.restrict_congr_set h_ae_set] at hm1
  let B : ℝ := max M_H 0 * (max (c ^ (-z.re)) ((c + T) ^ (-z.re)) *
    Real.exp (π * |z.im|)) * x ^ (1 - c)
  refine IntegrableOn.of_bound measure_Icc_lt_top h_ae_meas B ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have hH_le : ‖H (((1 - c : ℝ) : ℂ) + (u : ℂ) * I)‖ ≤ max M_H 0 :=
    (hM_H ⟨u, hu, rfl⟩).trans (le_max_left _ _)
  set w : ℂ := (((1 - c : ℝ) : ℂ) + (u : ℂ) * I) - 1
  have hw_eq : w = (-c : ℂ) + (u : ℂ) * I := by dsimp only [w]; push_cast; ring
  have hw_lb : c ≤ ‖w‖ := calc
    c = |w.re| := by rw [hw_eq]; simp [abs_of_pos hc]
    _ ≤ ‖w‖ := abs_re_le_norm w
  have hw_ub : ‖w‖ ≤ c + T := by
    rw [hw_eq]
    refine (norm_add_le _ _).trans ?_
    simpa [abs_of_pos hc] using add_le_add_left (abs_le.mpr hu) c
  have hw_pow := norm_cpow_neg_le_of_norm_bounds z hc hw_lb hw_ub
  have hx_pow : ‖(x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (u : ℂ) * I)‖ = x ^ (1 - c) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp
  calc ‖g u‖ = ‖H (((1 - c : ℝ) : ℂ) + (u : ℂ) * I)‖ * ‖w ^ (-z)‖ * x ^ (1 - c) := by
        dsimp only [g, keyholeIntegrand]; rw [norm_mul, norm_mul, hx_pow]
    _ ≤ B := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul hH_le hw_pow (norm_nonneg _) (le_max_right _ _))
          (Real.rpow_nonneg hx.le _)

private lemma keyhole_cut_tendsto {σ₁ c σ₂ T₂ x r : ℝ} {H : ℂ → ℂ} (z : ℂ)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    (hσ₁ : σ₁ < 1 - c) (hrc : r < c) (hr0 : 0 < r) (hrσ₂ : 1 + r < σ₂) (hrT₂ : r < T₂)
    (hx : 0 < x) (hH : DifferentiableOn ℂ H (openRect σ₁ σ₂ T₂)) :
    Tendsto (fun α : ℝ ↦ ∫ u in (r * Real.cos α)..c,
        keyholeIntegrand H z x ((1 - u : ℝ) + ((sgn * (r * Real.sin α) : ℝ) : ℂ) * I))
      (𝓝[>] 0)
      (𝓝 (exp (-(sgn * (I * π * z))) * (x : ℂ) *
        ∫ u in r..c, H (1 - u) * (u : ℂ) ^ (-z) * (x : ℂ) ^ (-(u : ℂ)))) := by
  let u₀ : ℝ := r / 2
  have hu₀_pos : 0 < u₀ := half_pos hr0
  have hu₀_r : u₀ < r := half_lt_self hr0
  have hIoo_mem : Ioo (0 : ℝ) (π / 4) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by positivity)
  have hbox_mem : ∀ u ∈ Icc u₀ c, ∀ δ ∈ Icc (-r) r,
      ((1 - u : ℝ) : ℂ) + (δ : ℂ) * I ∈ openRect σ₁ σ₂ T₂ := by
    intro u hu δ hδ
    rw [mem_openRect]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_zero, add_im, mul_im, zero_add]
    exact ⟨by linarith [hu.2], by linarith [hu.1, hu₀_pos, hrσ₂],
      (abs_le.mpr hδ).trans_lt hrT₂⟩
  have hcontH : ContinuousOn (fun p : ℝ × ℝ ↦ H (((1 - p.1 : ℝ) : ℂ) + (p.2 : ℂ) * I))
      (Icc u₀ c ×ˢ Icc (-r) r) :=
    hH.continuousOn.comp
      ((continuous_ofReal.comp (continuous_const.sub continuous_fst)).add
        ((continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn
      (fun p hp ↦ hbox_mem p.1 hp.1 p.2 hp.2)
  obtain ⟨M_H, hM_H⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hcontH.norm
  let B : ℝ := max M_H 0 * (max (u₀ ^ (-z.re)) ((c + r) ^ (-z.re)) *
    Real.exp (π * |z.im|)) * max (x ^ (1 - u₀)) (x ^ (1 - c))
  let F : ℝ → ℝ → ℂ := fun α u ↦ (Ioc (r * Real.cos α) c).indicator
    (fun u ↦ keyholeIntegrand H z x ((1 - u : ℝ) + ((sgn * (r * Real.sin α) : ℝ) : ℂ) * I)) u
  let F₀ : ℝ → ℂ := fun u ↦ (Ioc r c).indicator
    (fun u ↦ exp (-(sgn * (I * π * z))) * (x : ℂ) *
      (H (1 - u) * (u : ℂ) ^ (-z) * (x : ℂ) ^ (-(u : ℂ)))) u
  have ha_ge : ∀ α ∈ Ioo (0 : ℝ) (π / 4), u₀ < r * Real.cos α ∧ r * Real.cos α < r := by
    intro α hα
    have hcos_lt : Real.cos α < 1 := by
      have h0 : Real.cos α < Real.cos 0 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hα.1.le, by linarith [Real.pi_pos, hα.2]⟩ hα.1
      simpa using h0
    have hcos_gt : 1 / 2 < Real.cos α := by
      have h_le : Real.cos (π / 3) < Real.cos α :=
        Real.strictAntiOn_cos ⟨hα.1.le, by linarith [Real.pi_pos, hα.2]⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos, hα.2])
      simpa [Real.cos_pi_div_three] using h_le
    exact ⟨by dsimp only [u₀]; nlinarith [hr0], by nlinarith [hr0]⟩
  have hδ_mem : ∀ α ∈ Ioo (0 : ℝ) (π / 4), 0 < r * Real.sin α ∧ r * Real.sin α ≤ r := fun α hα ↦
    ⟨mul_pos hr0 (Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])),
      mul_le_of_le_one_right hr0.le (Real.sin_le_one α)⟩
  have hsδ_mem : ∀ α ∈ Ioo (0 : ℝ) (π / 4),
      sgn * (r * Real.sin α) ∈ Icc (-r) r ∧ sgn * (r * Real.sin α) ≠ 0 := by
    intro α hα
    have hδ := hδ_mem α hα
    rcases hsgn with rfl | rfl
    · exact ⟨⟨by linarith [hδ.1], by linarith [hδ.2]⟩, by simp [hδ.1.ne']⟩
    · exact ⟨⟨by linarith [hδ.2], by linarith [hδ.1]⟩, by simp [hδ.1.ne']⟩
  have hF_meas : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (F α) (volume.restrict (Ioc u₀ c)) := by
    filter_upwards [hIoo_mem] with α hα
    have hsδ := hsδ_mem α hα
    refine AEStronglyMeasurable.indicator ?_ measurableSet_Ioc
    refine ((hcontH.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
      fun u hu ↦ ⟨Ioc_subset_Icc_self hu, hsδ.1⟩).mul ?_).mul ?_
      |>.aestronglyMeasurable measurableSet_Ioc
    · refine ContinuousOn.cpow_const (by fun_prop) fun u _ ↦ ?_
      rw [mem_slitPlane_iff]; right
      simp only [sub_im, add_im, ofReal_im, mul_im, I_re, mul_zero, I_im, mul_one, add_zero,
        zero_add, one_im, sub_zero]
      exact hsδ.2
    · exact (Continuous.const_cpow (by fun_prop)
        (Or.inl (ofReal_ne_zero.mpr hx.ne'))).continuousOn
  have hF_bd : ∀ᶠ α in 𝓝[>] (0 : ℝ), ∀ᵐ u ∂(volume.restrict (Ioc u₀ c)), ‖F α u‖ ≤ B := by
    filter_upwards [hIoo_mem] with α hα
    have hsδ := hsδ_mem α hα
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    by_cases huα : u ∈ Ioc (r * Real.cos α) c
    · dsimp only [F]; rw [indicator_of_mem huα]
      have hu_cc : u ∈ Icc u₀ c := Ioc_subset_Icc_self hu
      have hH_le : ‖H (((1 - u : ℝ) : ℂ) +
          ((sgn * (r * Real.sin α) : ℝ) : ℂ) * I)‖ ≤ max M_H 0 :=
        (hM_H ⟨(u, sgn * (r * Real.sin α)), ⟨hu_cc, hsδ.1⟩, rfl⟩).trans (le_max_left _ _)
      set w : ℂ := ((1 - u : ℝ) : ℂ) + ((sgn * (r * Real.sin α) : ℝ) : ℂ) * I - 1
      have hw_eq : w = (-u : ℂ) + ((sgn * (r * Real.sin α) : ℝ) : ℂ) * I := by
        dsimp only [w]; push_cast; ring
      have hw_lb : u₀ ≤ ‖w‖ := calc
        u₀ ≤ u := hu_cc.1
        _ = |w.re| := by rw [hw_eq]; simp [abs_of_pos (hu₀_pos.trans hu.1)]
        _ ≤ ‖w‖ := abs_re_le_norm w
      have hw_ub : ‖w‖ ≤ c + r := by
        rw [hw_eq]
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hu₀_pos.trans hu.1),
          norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
        exact add_le_add hu.2 (abs_le.mpr hsδ.1)
      have hw_pow := norm_cpow_neg_le_of_norm_bounds z hu₀_pos hw_lb hw_ub
      have hx_pow : ‖(x : ℂ) ^ (((1 - u : ℝ) : ℂ) +
          ((sgn * (r * Real.sin α) : ℝ) : ℂ) * I)‖ ≤ max (x ^ (1 - u₀)) (x ^ (1 - c)) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp only [add_re, ofReal_re, mul_re,
          I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        rcases le_or_gt 1 x with hx1 | hx1
        · exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hu_cc.1])).trans
            (le_max_left _ _)
        · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1.le (by linarith [hu_cc.2])).trans
            (le_max_right _ _)
      dsimp only [keyholeIntegrand]
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul hH_le hw_pow (norm_nonneg _) (le_max_right _ _)) hx_pow
        (norm_nonneg _) (by positivity)
    · dsimp only [F]; rw [indicator_of_notMem huα, norm_zero]
      dsimp only [B]; positivity
  have hF_lim : ∀ᵐ u ∂(volume.restrict (Ioc u₀ c)),
      Tendsto (fun α : ℝ ↦ F α u) (𝓝[>] 0) (𝓝 (F₀ u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (Measure.ae_ne volume r)] with u hu hur
    have h_δ0 : Tendsto (fun α : ℝ ↦ sgn * (r * Real.sin α)) (𝓝[>] 0) (𝓝 0) := by
      have h : ContinuousAt (fun α : ℝ ↦ sgn * (r * Real.sin α)) 0 :=
        (continuous_const.mul (continuous_const.mul Real.continuous_sin)).continuousAt
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    have h_a_lim : Tendsto (fun α : ℝ ↦ r * Real.cos α) (𝓝[>] 0) (𝓝 r) := by
      have h : ContinuousAt (fun α : ℝ ↦ r * Real.cos α) 0 :=
        (continuous_const.mul Real.continuous_cos).continuousAt
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    rcases lt_or_gt_of_ne hur with hur_lt | hur_gt
    · dsimp only [F₀]; rw [indicator_of_notMem (fun h ↦ by linarith [h.1])]
      have hev : ∀ᶠ α in 𝓝[>] (0 : ℝ), u ∉ Ioc (r * Real.cos α) c := by
        filter_upwards [h_a_lim.eventually (Ioi_mem_nhds hur_lt)] with α hα hmem
        linarith [hmem.1]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with α hα; dsimp only [F]; rw [indicator_of_notMem hα]
    · have hu_pos : 0 < u := hr0.trans hur_gt
      dsimp only [F₀]; rw [indicator_of_mem (⟨hur_gt, hu.2⟩ : u ∈ Ioc r c)]
      have hev : ∀ᶠ α in 𝓝[>] (0 : ℝ), F α u = keyholeIntegrand H z x
          ((1 - u : ℝ) + ((sgn * (r * Real.sin α) : ℝ) : ℂ) * I) := by
        filter_upwards [hIoo_mem] with α hα
        exact indicator_of_mem
          (⟨(ha_ge α hα).2.trans hur_gt, hu.2⟩ : u ∈ Ioc (r * Real.cos α) c) _
      refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
      have hH_at : ContinuousAt H (1 - (u : ℂ)) := hH.continuousOn.continuousAt
        ((isOpen_openRect σ₁ σ₂ T₂).mem_nhds
          (by simpa using hbox_mem u (Ioc_subset_Icc_self hu) 0 ⟨by linarith, hr0.le⟩))
      have h_arg : Tendsto (fun α : ℝ ↦ ((1 - u : ℝ) : ℂ) +
          ((sgn * (r * Real.sin α) : ℝ) : ℂ) * I) (𝓝[>] 0) (𝓝 (1 - (u : ℂ))) := by
        simpa only [Function.comp_def, Complex.ofReal_sub, Complex.ofReal_one,
          Complex.ofReal_zero, zero_mul, add_zero] using
            (tendsto_const_nhds (x := ((1 - u : ℝ) : ℂ))).add
              ((continuous_ofReal.continuousAt.tendsto.comp h_δ0).mul
                (tendsto_const_nhds (x := I)))
      have hH_lim : Tendsto (fun α : ℝ ↦ H (((1 - u : ℝ) : ℂ) +
          ((sgn * (r * Real.sin α) : ℝ) : ℂ) * I)) (𝓝[>] 0) (𝓝 (H (1 - (u : ℂ)))) :=
        hH_at.tendsto.comp h_arg
      have hx_lim : Tendsto (fun α : ℝ ↦ (x : ℂ) ^ (((1 - u : ℝ) : ℂ) +
          ((sgn * (r * Real.sin α) : ℝ) : ℂ) * I)) (𝓝[>] 0)
          (𝓝 ((x : ℂ) * (x : ℂ) ^ (-(u : ℂ)))) := by
        have h_cont : ContinuousAt (fun w : ℂ ↦ (x : ℂ) ^ w) (1 - (u : ℂ)) :=
          (Continuous.const_cpow continuous_id (Or.inl (ofReal_ne_zero.mpr hx.ne'))).continuousAt
        have h_lim := h_cont.tendsto.comp h_arg
        have hx_split : (x : ℂ) ^ (1 - (u : ℂ)) = (x : ℂ) * (x : ℂ) ^ (-(u : ℂ)) := by
          rw [sub_eq_add_neg, Complex.cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'),
            Complex.cpow_one]
        rwa [hx_split] at h_lim
      have hpow_lim : Tendsto (fun α : ℝ ↦ (((1 - u : ℝ) : ℂ) +
          ((sgn * (r * Real.sin α) : ℝ) : ℂ) * I - 1) ^ (-z)) (𝓝[>] 0)
          (𝓝 (exp (-(sgn * (I * π * z))) * (u : ℂ) ^ (-z))) := by
        have hlog_lim : Tendsto (fun α : ℝ ↦ Complex.log (((-u : ℝ) : ℂ) +
            ((sgn * (r * Real.sin α) : ℝ) : ℂ) * I))
            (𝓝[>] 0) (𝓝 ((Real.log u : ℂ) + (sgn * π : ℝ) * I)) := by
          have hw_lim : Tendsto (fun α : ℝ ↦ ((-u : ℝ) : ℂ) +
              ((sgn * (r * Real.sin α) : ℝ) : ℂ) * I) (𝓝[>] 0) (𝓝 ((-u : ℝ) : ℂ)) := by
            simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul, add_zero] using
              (tendsto_const_nhds (x := ((-u : ℝ) : ℂ))).add
                ((continuous_ofReal.continuousAt.tendsto.comp h_δ0).mul
                  (tendsto_const_nhds (x := I)))
          have hnorm_lim : Tendsto (fun α : ℝ ↦ ‖((-u : ℝ) : ℂ) +
              ((sgn * (r * Real.sin α) : ℝ) : ℂ) * I‖) (𝓝[>] 0) (𝓝 u) := by
            have h := (continuous_norm.continuousAt (x := ((-u : ℝ) : ℂ))).tendsto.comp hw_lim
            simpa only [Function.comp_def, Complex.ofReal_neg, norm_neg, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos hu_pos] using h
          have hre_lim : Tendsto (fun α : ℝ ↦ Real.log ‖((-u : ℝ) : ℂ) +
              ((sgn * (r * Real.sin α) : ℝ) : ℂ) * I‖) (𝓝[>] 0) (𝓝 (Real.log u)) :=
            (Real.continuousAt_log hu_pos.ne').tendsto.comp hnorm_lim
          have him_lim : Tendsto (fun α : ℝ ↦ Complex.arg (((-u : ℝ) : ℂ) +
              ((sgn * (r * Real.sin α) : ℝ) : ℂ) * I)) (𝓝[>] 0) (𝓝 (sgn * π)) := by
            have harc := Real.continuous_arcsin.continuousAt.tendsto.comp
              ((continuous_neg.continuousAt.tendsto.comp h_δ0).div hnorm_lim hu_pos.ne')
            rcases hsgn with rfl | rfl
            · have h_eq : ∀ᶠ α in 𝓝[>] (0 : ℝ),
                  Real.arcsin (-(1 * (r * Real.sin α)) /
                    ‖((-u : ℝ) : ℂ) + ((1 * (r * Real.sin α) : ℝ) : ℂ) * I‖) + π =
                  Complex.arg (((-u : ℝ) : ℂ) +
                    ((1 * (r * Real.sin α) : ℝ) : ℂ) * I) := by
                filter_upwards [hIoo_mem] with α hα
                have hδ := hδ_mem α hα
                have hre_neg : (((-u : ℝ) : ℂ) +
                    ((1 * (r * Real.sin α) : ℝ) : ℂ) * I).re < 0 := by
                  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
                    sub_zero, add_zero]
                  linarith [hu_pos]
                have him_nn : 0 ≤ (((-u : ℝ) : ℂ) +
                    ((1 * (r * Real.sin α) : ℝ) : ℂ) * I).im := by
                  simp only [add_im, ofReal_re, ofReal_im, mul_im, I_re, mul_zero, I_im, mul_one,
                    add_zero, zero_add]
                  linarith [hδ.1]
                rw [Complex.arg_of_re_neg_of_im_nonneg hre_neg him_nn]
                simp only [neg_im, add_im, ofReal_re, ofReal_im, mul_im, I_re, mul_zero, I_im,
                  mul_one, add_zero, zero_add]
              refine Tendsto.congr' h_eq ?_
              simpa [Real.arcsin_zero] using harc.add (tendsto_const_nhds (x := π))
            · have h_eq : ∀ᶠ α in 𝓝[>] (0 : ℝ),
                  Real.arcsin (-(-1 * (r * Real.sin α)) /
                    ‖((-u : ℝ) : ℂ) + ((-1 * (r * Real.sin α) : ℝ) : ℂ) * I‖) - π =
                  Complex.arg (((-u : ℝ) : ℂ) +
                    ((-1 * (r * Real.sin α) : ℝ) : ℂ) * I) := by
                filter_upwards [hIoo_mem] with α hα
                have hδ := hδ_mem α hα
                have hre_neg : (((-u : ℝ) : ℂ) +
                    ((-1 * (r * Real.sin α) : ℝ) : ℂ) * I).re < 0 := by
                  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
                    sub_zero, add_zero]
                  linarith [hu_pos]
                have him_neg : (((-u : ℝ) : ℂ) +
                    ((-1 * (r * Real.sin α) : ℝ) : ℂ) * I).im < 0 := by
                  simp only [add_im, ofReal_re, ofReal_im, mul_im, I_re, mul_zero, I_im, mul_one,
                    add_zero, zero_add]
                  linarith [hδ.1]
                rw [Complex.arg_of_re_neg_of_im_neg hre_neg him_neg]
                simp only [neg_im, add_im, ofReal_re, ofReal_im, mul_im, I_re, mul_zero, I_im,
                  mul_one, add_zero, zero_add]
              refine Tendsto.congr' h_eq ?_
              simpa [Real.arcsin_zero, neg_mul] using harc.sub (tendsto_const_nhds (x := π))
          refine Tendsto.congr' ?_ ((continuous_ofReal.continuousAt.tendsto.comp hre_lim).add
            ((continuous_ofReal.continuousAt.tendsto.comp him_lim).mul
              (tendsto_const_nhds (x := I))))
          filter_upwards [self_mem_nhdsWithin] with α _
          dsimp only [Function.comp_def]
          rw [← Complex.log_re, ← Complex.log_im, Complex.re_add_im]
        have hcpow_lim : Tendsto (fun α : ℝ ↦ (((1 - u : ℝ) : ℂ) +
            ((sgn * (r * Real.sin α) : ℝ) : ℂ) * I - 1) ^ (-z)) (𝓝[>] 0)
            (𝓝 (exp (((Real.log u : ℂ) + (sgn * π : ℝ) * I) * (-z)))) := by
          refine (Complex.continuous_exp.continuousAt.tendsto.comp
            (hlog_lim.mul (tendsto_const_nhds (x := -z)))).congr' ?_
          filter_upwards [hIoo_mem] with α _
          dsimp only [Function.comp_def]
          have h_eq : ((1 - u : ℝ) : ℂ) + ((sgn * (r * Real.sin α) : ℝ) : ℂ) * I - 1 =
              ((-u : ℝ) : ℂ) + ((sgn * (r * Real.sin α) : ℝ) : ℂ) * I := by
            simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_neg]
            ring
          have hne : ((-u : ℝ) : ℂ) + ((sgn * (r * Real.sin α) : ℝ) : ℂ) * I ≠ 0 := by
            intro h0; have hre0 := congrArg Complex.re h0; simp at hre0; linarith
          rw [← Complex.cpow_def_of_ne_zero hne, ← h_eq]
        refine hcpow_lim.trans_eq ?_
        rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hu_pos.ne'),
          ← ofReal_log hu_pos.le, ← Complex.exp_add]
        congr 1; simp only [Complex.ofReal_mul]; ring
      refine ((hH_lim.mul hpow_lim).mul hx_lim).trans_eq ?_
      ring
  have h_dom := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ B) hF_meas hF_bd (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hF_lim
  have h_lhs : ∀ᶠ α in 𝓝[>] (0 : ℝ), (∫ u in Ioc u₀ c, F α u) =
      ∫ u in (r * Real.cos α)..c,
        keyholeIntegrand H z x ((1 - u : ℝ) + ((sgn * (r * Real.sin α) : ℝ) : ℂ) * I) := by
    filter_upwards [hIoo_mem] with α hα
    have ha := ha_ge α hα
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right (Ioc_subset_Ioc_left ha.1.le),
      ← intervalIntegral.integral_of_le (ha.2.trans hrc).le]
  have h_rhs : (∫ u in Ioc u₀ c, F₀ u) = exp (-(sgn * (I * π * z))) * (x : ℂ) *
      ∫ u in r..c, H (1 - u) * (u : ℂ) ^ (-z) * (x : ℂ) ^ (-(u : ℂ)) := by
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right (Ioc_subset_Ioc_left hu₀_r.le),
      ← intervalIntegral.integral_of_le hrc.le, intervalIntegral.integral_const_mul]
  rw [← h_rhs]
  exact h_dom.congr' h_lhs

/-- Exact Hankel keyhole contour shift from $\mathrm{Re}(s) = \sigma_0 > 1$ to
$\mathrm{Re}(s) = 1 - c$ plus `Complex.hankelSingularityIntegral c H z x`. -/
theorem keyhole_contour_shift
    {σ₁ c σ₀ σ₂ T T₂ x : ℝ} {H : ℂ → ℂ} (z : ℂ)
    (hσ₁ : σ₁ < 1 - c) (hc : 0 < c) (h1σ₀ : 1 < σ₀) (hσ₀ : σ₀ < σ₂)
    (hT : 0 < T) (hT₂ : T < T₂) (hx : Real.exp (1 / c) < x)
    (hxσ₂ : 1 + (Real.log x)⁻¹ < σ₂) (hxT : (Real.log x)⁻¹ < T)
    (hH : DifferentiableOn ℂ H (openRect σ₁ σ₂ T₂)) :
    (2 * Real.pi : ℂ)⁻¹ *
        (∫ t in (-T)..T,
          H ((σ₀ : ℂ) + (t : ℂ) * I) * (((σ₀ : ℂ) + (t : ℂ) * I) - 1) ^ (-z) *
            (x : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I)) =
      (x : ℂ) * Complex.hankelSingularityIntegral c H z x +
        (2 * Real.pi : ℂ)⁻¹ *
          (∫ t in (-T)..T,
            H (((1 - c : ℝ) : ℂ) + (t : ℂ) * I) *
              ((((1 - c : ℝ) : ℂ) + (t : ℂ) * I) - 1) ^ (-z) *
              (x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)) +
        (2 * Real.pi * I)⁻¹ *
          ((∫ σ in (1 - c)..σ₀,
              H ((σ : ℂ) + (T : ℂ) * I) * (((σ : ℂ) + (T : ℂ) * I) - 1) ^ (-z) *
                (x : ℂ) ^ ((σ : ℂ) + (T : ℂ) * I)) -
            (∫ σ in (1 - c)..σ₀,
              H ((σ : ℂ) - (T : ℂ) * I) * (((σ : ℂ) - (T : ℂ) * I) - 1) ^ (-z) *
                (x : ℂ) ^ ((σ : ℂ) - (T : ℂ) * I))) := by
  have hx0 : 0 < x := (Real.exp_pos _).trans hx
  have hlog_gt : 1 / c < Real.log x := by
    rwa [← Real.log_exp (1 / c), Real.log_lt_log_iff (Real.exp_pos _) hx0]
  have hlog_pos : 0 < Real.log x := (one_div_pos.mpr hc).trans hlog_gt
  set r : ℝ := (Real.log x)⁻¹ with hr_def
  have hr0 : 0 < r := inv_pos.mpr hlog_pos
  have hrc : r < c := by
    simpa [r] using (inv_lt_inv₀ hlog_pos (one_div_pos.mpr hc)).mpr hlog_gt
  have h1c_σ₂ : 1 - c < σ₂ := by linarith
  have h1r_σ₁ : σ₁ < 1 - r := by linarith
  have hrT₂ : r < T₂ := hxT.trans hT₂
  let F : ℂ → ℂ := keyholeIntegrand H z x
  let Ω : Set ℂ := slitOpenRect σ₁ σ₂ T₂
  have hstar : StarConvex ℝ (σ₀ : ℂ) Ω :=
    starConvex_slitOpenRect (by linarith) h1σ₀ hσ₀ (hT.trans hT₂)
  have hΩopen : IsOpen Ω := isOpen_slitOpenRect σ₁ σ₂ T₂
  have hF_diff : DifferentiableOn ℂ F Ω := differentiableOn_keyholeIntegrand z hx0 hH
  have hIoo_mem : Ioo (0 : ℝ) (π / 4) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by positivity)
  have h_contour_zero : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      I * (∫ t in (-T)..T, F ((σ₀ : ℂ) + (t : ℂ) * I)) -
        ((∫ σ in (1 - c)..σ₀, F ((σ : ℂ) + (T : ℂ) * I)) -
          (∫ σ in (1 - c)..σ₀, F ((σ : ℂ) - (T : ℂ) * I))) -
        I * ((∫ u in (r * Real.sin α)..T, F (((1 - c : ℝ) : ℂ) + (u : ℂ) * I)) +
          (∫ u in (-T)..(-(r * Real.sin α)), F (((1 - c : ℝ) : ℂ) + (u : ℂ) * I))) +
        ((∫ u in (r * Real.cos α)..c, F ((1 - u : ℝ) + ((r * Real.sin α : ℝ) : ℂ) * I)) -
          (∫ u in (r * Real.cos α)..c, F ((1 - u : ℝ) - ((r * Real.sin α : ℝ) : ℂ) * I))) -
        I * (r : ℂ) ^ (1 - z) * (x : ℂ) *
          (∫ θ in (-(π - α))..(π - α),
            H (1 + (r : ℂ) * exp (I * θ)) * (x : ℂ) ^ ((r : ℂ) * exp (I * θ)) *
              exp (I * (1 - z) * θ)) = 0 := by
    filter_upwards [hIoo_mem] with α hα
    set δ : ℝ := r * Real.sin α
    set a : ℝ := r * Real.cos α
    have hsin_pos : 0 < Real.sin α :=
      Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])
    have hcos_pos : 0 < Real.cos α :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hα.1], by linarith [Real.pi_pos, hα.2]⟩
    have hsin_lt : Real.sin α < 1 := by
      nlinarith [Real.sin_sq_add_cos_sq α, mul_self_pos.mpr hcos_pos.ne']
    have hcos_lt : Real.cos α < 1 := by
      simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hα.1.le, by linarith [Real.pi_pos, hα.2]⟩ hα.1
    have hδ0 : 0 < δ := mul_pos hr0 hsin_pos
    have hδr : δ < r := mul_lt_of_lt_one_right hr0 hsin_lt
    have hδT : δ < T := hδr.trans hxT
    have ha0 : 0 < a := mul_pos hr0 hcos_pos
    have har : a < r := mul_lt_of_lt_one_right hr0 hcos_lt
    have h_exp_up : 1 + (r : ℂ) * exp (I * (((1 - 2 * 0) * (π - α) : ℝ) : ℂ)) =
        ((1 - a : ℝ) : ℂ) + (δ : ℂ) * I := by
      have he : exp (I * ((π - α : ℝ) : ℂ)) =
          -((Real.cos α : ℂ) - (Real.sin α : ℂ) * I) := by
        rw [show I * ((π - α : ℝ) : ℂ) = (π : ℂ) * I + -((α : ℂ) * I) by push_cast; ring,
          Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_neg, Complex.exp_ofReal_mul_I]
        have hc2 : ((Real.cos α : ℂ) + (Real.sin α : ℂ) * I) *
            ((Real.cos α : ℂ) - (Real.sin α : ℂ) * I) = 1 := by
          have hs : (Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2 = 1 := by
            exact_mod_cast Real.cos_sq_add_sin_sq α
          linear_combination hs - (Real.sin α : ℂ) ^ 2 * I_sq
        rw [inv_eq_of_mul_eq_one_right hc2]; ring
      rw [mul_zero, sub_zero, one_mul, he]; dsimp only [a, δ]; push_cast; ring
    have h_exp_dn : 1 + (r : ℂ) * exp (I * (((1 - 2 * 1) * (π - α) : ℝ) : ℂ)) =
        ((1 - a : ℝ) : ℂ) - (δ : ℂ) * I := by
      have he : exp (I * ((-(π - α) : ℝ) : ℂ)) =
          -((Real.cos α : ℂ) + (Real.sin α : ℂ) * I) := by
        rw [show I * ((-(π - α) : ℝ) : ℂ) = -((π : ℂ) * I) + (α : ℂ) * I by push_cast; ring,
          Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I,
          Complex.exp_ofReal_mul_I, inv_neg, inv_one]
        ring
      rw [mul_one, show (1 - 2 : ℝ) * (π - α) = -(π - α) by ring, he]
      dsimp only [a, δ]; push_cast; ring
    let g₁ := segLine ((σ₀ : ℂ) + (-T : ℝ) * I) ((σ₀ : ℂ) + (T : ℝ) * I)
    let g₂ := segLine ((σ₀ : ℂ) + (T : ℝ) * I) (((1 - c : ℝ) : ℂ) + (T : ℝ) * I)
    let g₃ := segLine (((1 - c : ℝ) : ℂ) + (T : ℝ) * I) (((1 - c : ℝ) : ℂ) + (δ : ℂ) * I)
    let g₄ := segLine (((1 - c : ℝ) : ℂ) + (δ : ℂ) * I) (((1 - a : ℝ) : ℂ) + (δ : ℂ) * I)
    let g₅ : ℝ → ℂ := fun t ↦ 1 + (r : ℂ) * exp (I * (((1 - 2 * t) * (π - α) : ℝ) : ℂ))
    let g₆ := segLine (((1 - a : ℝ) : ℂ) - (δ : ℂ) * I) (((1 - c : ℝ) : ℂ) - (δ : ℂ) * I)
    let g₇ := segLine (((1 - c : ℝ) : ℂ) - (δ : ℂ) * I) (((1 - c : ℝ) : ℂ) - (T : ℝ) * I)
    let g₈ := segLine (((1 - c : ℝ) : ℂ) - (T : ℝ) * I) ((σ₀ : ℂ) - (T : ℝ) * I)
    let L : List (ℝ → ℂ) := [g₁, g₂, g₃, g₄, g₅, g₆, g₇, g₈]
    have hL_ne : L ≠ [] := List.cons_ne_nil _ _
    have hC1 : ∀ g ∈ L, ContDiffOn ℝ 1 g (Icc 0 1) := by
      intro g hg
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact contDiffOn_segLine _ _ | exact contDiffOn_keyholeArc r α
    have hΩ_map : ∀ g ∈ L, MapsTo g (Icc 0 1) Ω := by
      intro g hg
      have h_sub : ∀ (x₀ y : ℝ), (x₀ : ℂ) - (y : ℂ) * I = (x₀ : ℂ) + ((-y : ℝ) : ℂ) * I :=
        fun _ _ ↦ by push_cast; ring
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact mapsTo_segLine_vert (by linarith) hσ₀ (by rwa [abs_neg, abs_of_pos hT])
          (by rwa [abs_of_pos hT]) (Or.inl h1σ₀)
      · exact mapsTo_segLine_horz (by linarith) hσ₀ hσ₁ h1c_σ₂ hT.ne' (by rwa [abs_of_pos hT])
      · exact mapsTo_segLine_vert hσ₁ h1c_σ₂ (by rwa [abs_of_pos hT])
          (by rw [abs_of_pos hδ0]; exact hδT.trans hT₂) (Or.inr (Or.inl ⟨hT, hδ0⟩))
      · exact mapsTo_segLine_horz hσ₁ h1c_σ₂ (by linarith) (by linarith) hδ0.ne'
          (by rw [abs_of_pos hδ0]; exact hδT.trans hT₂)
      · exact mapsTo_keyholeArc hr0 h1r_σ₁ hxσ₂ hrT₂ hα.1 hα.2
      · simpa only [g₆, h_sub] using mapsTo_segLine_horz (by linarith) (by linarith)
          hσ₁ h1c_σ₂ (neg_ne_zero.mpr hδ0.ne')
          (by rw [abs_neg, abs_of_pos hδ0]; exact hδT.trans hT₂)
      · simpa only [g₇, h_sub] using mapsTo_segLine_vert hσ₁ h1c_σ₂
          (by rw [abs_neg, abs_of_pos hδ0]; exact hδT.trans hT₂) (by rwa [abs_neg, abs_of_pos hT])
          (Or.inr (Or.inr ⟨neg_lt_zero.mpr hδ0, neg_lt_zero.mpr hT⟩))
      · simpa only [g₈, h_sub] using mapsTo_segLine_horz hσ₁ h1c_σ₂ (by linarith)
          hσ₀ (neg_ne_zero.mpr hT.ne') (by rwa [abs_neg, abs_of_pos hT])
    have hjoin : L.IsChain (fun u v ↦ u 1 = v 0) := by
      have hcons : ∀ {u v : ℝ → ℂ} {l : List (ℝ → ℂ)}, u 1 = v 0 →
          List.IsChain (fun p q ↦ p 1 = q 0) (v :: l) →
          List.IsChain (fun p q ↦ p 1 = q 0) (u :: v :: l) :=
        fun huv hl ↦ List.isChain_cons_cons.mpr ⟨huv, hl⟩
      dsimp only [L]
      refine hcons ?_ (hcons ?_ (hcons ?_ (hcons ?_ (hcons ?_ (hcons ?_ (hcons ?_
        (List.isChain_singleton _)))))))
      · dsimp only [g₁, g₂, segLine]; push_cast; ring
      · dsimp only [g₂, g₃, segLine]; push_cast; ring
      · dsimp only [g₃, g₄, segLine]; push_cast; ring
      · dsimp only [g₄, g₅, segLine]; rw [h_exp_up]; push_cast; ring
      · dsimp only [g₅, g₆, segLine]; rw [h_exp_dn]; push_cast; ring
      · dsimp only [g₆, g₇, segLine]; push_cast; ring
      · dsimp only [g₇, g₈, segLine]; push_cast; ring
    have hclosed : L.head hL_ne 0 = L.getLast hL_ne 1 := by
      simp only [L, List.head_cons, List.getLast_cons_cons, List.getLast_singleton,
        g₁, g₈, segLine]
      push_cast; ring
    have hsum0 := cauchy_concatSegs hL_ne hstar hΩopen hF_diff hC1 hΩ_map hjoin hclosed
    have hI₁ : (∫ t in (0 : ℝ)..1, deriv g₁ t • F (g₁ t)) =
        I * ∫ t in (-T)..T, F ((σ₀ : ℂ) + (t : ℂ) * I) := by
      simpa [g₁] using integral_segLine_vert (by linarith : (-T) ≠ T) F
    have hI₂ : (∫ t in (0 : ℝ)..1, deriv g₂ t • F (g₂ t)) =
        -∫ σ in (1 - c)..σ₀, F ((σ : ℂ) + (T : ℂ) * I) := by
      rw [show (∫ t in (0 : ℝ)..1, deriv g₂ t • F (g₂ t)) =
          ∫ σ in σ₀..(1 - c), F ((σ : ℂ) + (T : ℂ) * I) from
        integral_segLine_horz (by linarith) F]
      exact intervalIntegral.integral_symm (1 - c) σ₀
    have hI₃ : (∫ t in (0 : ℝ)..1, deriv g₃ t • F (g₃ t)) =
        -I * ∫ u in δ..T, F (((1 - c : ℝ) : ℂ) + (u : ℂ) * I) := by
      rw [show (∫ t in (0 : ℝ)..1, deriv g₃ t • F (g₃ t)) =
          I * ∫ u in T..δ, F (((1 - c : ℝ) : ℂ) + (u : ℂ) * I) from
        integral_segLine_vert (by linarith) F, intervalIntegral.integral_symm δ T]
      ring
    have hI₄ : (∫ t in (0 : ℝ)..1, deriv g₄ t • F (g₄ t)) =
        ∫ u in a..c, F ((1 - u : ℝ) + (δ : ℂ) * I) := by
      rw [show (∫ t in (0 : ℝ)..1, deriv g₄ t • F (g₄ t)) =
          ∫ σ in (1 - c)..(1 - a), F ((σ : ℂ) + (δ : ℂ) * I) from
        integral_segLine_horz (by linarith) F]
      simpa [Complex.ofReal_sub, Complex.ofReal_one] using
        (intervalIntegral.integral_comp_sub_left (fun σ : ℝ ↦ F ((σ : ℂ) + (δ : ℂ) * I)) 1).symm
    have hI₅ : (∫ t in (0 : ℝ)..1, deriv g₅ t • F (g₅ t)) =
        -(I * (r : ℂ) ^ (1 - z) * (x : ℂ)) *
          ∫ θ in (-(π - α))..(π - α),
            H (1 + (r : ℂ) * exp (I * θ)) * (x : ℂ) ^ ((r : ℂ) * exp (I * θ)) *
              exp (I * (1 - z) * θ) :=
      keyhole_arc_eval z hr0 hx0 hα.1 hα.2
    have hI₆ : (∫ t in (0 : ℝ)..1, deriv g₆ t • F (g₆ t)) =
        -∫ u in a..c, F ((1 - u : ℝ) - (δ : ℂ) * I) := by
      have hg₆' : g₆ = segLine ((1 - a : ℝ) + ((-δ : ℝ) : ℂ) * I)
          ((1 - c : ℝ) + ((-δ : ℝ) : ℂ) * I) := by
        dsimp only [g₆]; push_cast; simp [sub_eq_add_neg]
      rw [hg₆', integral_segLine_horz (by linarith) F,
        intervalIntegral.integral_symm (1 - c) (1 - a)]
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun σ : ℝ ↦ F ((σ : ℂ) + ((-δ : ℝ) : ℂ) * I)) 1 (a := a) (b := c)
      simpa [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_neg, sub_eq_add_neg]
        using congrArg Neg.neg hsub.symm
    have hI₇ : (∫ t in (0 : ℝ)..1, deriv g₇ t • F (g₇ t)) =
        -I * ∫ u in (-T)..(-δ), F (((1 - c : ℝ) : ℂ) + (u : ℂ) * I) := by
      have hg₇' : g₇ = segLine (((1 - c : ℝ) : ℂ) + ((-δ : ℝ) : ℂ) * I)
          (((1 - c : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * I) := by
        dsimp only [g₇]; push_cast; simp [sub_eq_add_neg]
      rw [hg₇', integral_segLine_vert (by linarith) F, intervalIntegral.integral_symm (-T) (-δ)]
      ring
    have hI₈ : (∫ t in (0 : ℝ)..1, deriv g₈ t • F (g₈ t)) =
        ∫ σ in (1 - c)..σ₀, F ((σ : ℂ) - (T : ℂ) * I) := by
      have hg₈' : g₈ = segLine (((1 - c : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * I)
          ((σ₀ : ℂ) + ((-T : ℝ) : ℂ) * I) := by
        dsimp only [g₈]; push_cast; simp [sub_eq_add_neg]
      rw [hg₈', integral_segLine_horz (by linarith) F]
      simp [sub_eq_add_neg]
    simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum0
    rw [hI₁, hI₂, hI₃, hI₄, hI₅, hI₆, hI₇, hI₈] at hsum0
    dsimp only [a, δ] at hsum0
    linear_combination hsum0
  have hleft_int : IntegrableOn (fun u : ℝ ↦ F (((1 - c : ℝ) : ℂ) + (u : ℂ) * I)) (Icc (-T) T) :=
    leftVertical_integrable z hσ₁ hc h1c_σ₂ hT₂ hx0 hH
  have hleft_pos_lim : Tendsto
      (fun α : ℝ ↦ ∫ u in (r * Real.sin α)..T, F (((1 - c : ℝ) : ℂ) + (u : ℂ) * I))
      (𝓝[>] 0) (𝓝 (∫ u in (0 : ℝ)..T, F (((1 - c : ℝ) : ℂ) + (u : ℂ) * I))) := by
    have hi : IntegrableOn (fun u : ℝ ↦ F (((1 - c : ℝ) : ℂ) + (u : ℂ) * I)) [[0, T]] :=
      hleft_int.mono_set (by rw [uIcc_of_le hT.le]; exact Icc_subset_Icc_left (by linarith))
    have h_at0 := (intervalIntegral.continuousOn_primitive_interval_left hi 0
      (left_mem_uIcc)).tendsto
    have h_δ0 : Tendsto (fun α : ℝ ↦ r * Real.sin α) (𝓝[>] 0) (𝓝[Icc 0 T] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun α : ℝ ↦ r * Real.sin α) 0 :=
          (continuous_const.mul Real.continuous_sin).continuousAt
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [hIoo_mem] with α hα
        have hsin0 := (Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])).le
        exact ⟨mul_nonneg hr0.le hsin0,
          (mul_le_of_le_one_right hr0.le (Real.sin_le_one α)).trans hxT.le⟩
    exact h_at0.comp (by simpa [uIcc_of_le hT.le] using h_δ0)
  have hleft_neg_lim : Tendsto
      (fun α : ℝ ↦ ∫ u in (-T)..(-(r * Real.sin α)), F (((1 - c : ℝ) : ℂ) + (u : ℂ) * I))
      (𝓝[>] 0) (𝓝 (∫ u in (-T)..0, F (((1 - c : ℝ) : ℂ) + (u : ℂ) * I))) := by
    have hi : IntegrableOn (fun u : ℝ ↦ F (((1 - c : ℝ) : ℂ) + (u : ℂ) * I)) [[-T, 0]] :=
      hleft_int.mono_set (by
        rw [uIcc_of_le (by linarith : -T ≤ 0)]; exact Icc_subset_Icc_right hT.le)
    have h_at0 := (intervalIntegral.continuousOn_primitive_interval hi 0
      (right_mem_uIcc)).tendsto
    have h_δ0 : Tendsto (fun α : ℝ ↦ -(r * Real.sin α)) (𝓝[>] 0) (𝓝[Icc (-T) 0] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun α : ℝ ↦ -(r * Real.sin α)) 0 :=
          ((continuous_const.mul Real.continuous_sin).neg).continuousAt
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [hIoo_mem] with α hα
        have hsin0 := (Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])).le
        have hsin1 := Real.sin_le_one α
        exact ⟨by nlinarith [hr0, hxT], by nlinarith [hr0]⟩
    exact h_at0.comp (by simpa [uIcc_of_le (by linarith : -T ≤ 0)] using h_δ0)
  have hleft_comb :
      (∫ u in (-T)..0, F (((1 - c : ℝ) : ℂ) + (u : ℂ) * I)) +
        (∫ u in (0 : ℝ)..T, F (((1 - c : ℝ) : ℂ) + (u : ℂ) * I)) =
        ∫ u in (-T)..T, F (((1 - c : ℝ) : ℂ) + (u : ℂ) * I) :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hleft_int.mono_set (by
        rw [uIcc_of_le (by linarith : -T ≤ 0)]; exact Icc_subset_Icc_right hT.le))
        |>.intervalIntegrable)
      ((hleft_int.mono_set (by
        rw [uIcc_of_le hT.le]; exact Icc_subset_Icc_left (by linarith)))
        |>.intervalIntegrable)
  have hup_lim : Tendsto
      (fun α : ℝ ↦ ∫ u in (r * Real.cos α)..c,
        F ((1 - u : ℝ) + ((r * Real.sin α : ℝ) : ℂ) * I))
      (𝓝[>] 0)
      (𝓝 (exp (-(I * π * z)) * (x : ℂ) *
        ∫ u in r..c, H (1 - u) * (u : ℂ) ^ (-z) * (x : ℂ) ^ (-(u : ℂ)))) := by
    dsimp only [F]
    simpa only [Complex.ofReal_one, one_mul] using
      keyhole_cut_tendsto z 1 (Or.inl rfl) hσ₁ hrc hr0 hxσ₂ hrT₂ hx0 hH
  have hdn_lim : Tendsto
      (fun α : ℝ ↦ ∫ u in (r * Real.cos α)..c,
        F ((1 - u : ℝ) - ((r * Real.sin α : ℝ) : ℂ) * I))
      (𝓝[>] 0)
      (𝓝 (exp (I * π * z) * (x : ℂ) *
        ∫ u in r..c, H (1 - u) * (u : ℂ) ^ (-z) * (x : ℂ) ^ (-(u : ℂ)))) := by
    dsimp only [F]
    simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, neg_mul, neg_neg,
      one_mul, ← sub_eq_add_neg] using
      keyhole_cut_tendsto z (-1) (Or.inr rfl) hσ₁ hrc hr0 hxσ₂ hrT₂ hx0 hH
  have harc_int : ContinuousOn
      (fun θ : ℝ ↦ H (1 + (r : ℂ) * exp (I * θ)) * (x : ℂ) ^ ((r : ℂ) * exp (I * θ)) *
        exp (I * (1 - z) * θ)) (Icc (-π) π) := by
    refine (ContinuousOn.mul ?_ (Continuous.const_cpow (by fun_prop)
      (Or.inl (ofReal_ne_zero.mpr hx0.ne'))).continuousOn).mul
      (Continuous.continuousOn (by fun_prop))
    refine hH.continuousOn.comp (Continuous.continuousOn (by fun_prop)) fun θ _ ↦ ?_
    rw [mem_openRect]
    have hre : (1 + (r : ℂ) * exp (I * θ)).re = 1 + r * Real.cos θ := by
      rw [add_re, one_re, mul_re, ofReal_re, ofReal_im, mul_comm I (θ : ℂ),
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      ring
    have him : (1 + (r : ℂ) * exp (I * θ)).im = r * Real.sin θ := by
      rw [add_im, one_im, zero_add, mul_im, ofReal_re, ofReal_im, mul_comm I (θ : ℂ),
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hre]; nlinarith [(abs_le.mp (Real.abs_cos_le_one θ)).1]
    · rw [hre]; nlinarith [(abs_le.mp (Real.abs_cos_le_one θ)).2]
    · rw [him, abs_mul, abs_of_pos hr0]
      exact ((mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) hr0.le).trans_eq
        (mul_one r)).trans_lt hrT₂
  have harc_lim : Tendsto
      (fun α : ℝ ↦ ∫ θ in (-(π - α))..(π - α),
        H (1 + (r : ℂ) * exp (I * θ)) * (x : ℂ) ^ ((r : ℂ) * exp (I * θ)) *
          exp (I * (1 - z) * θ))
      (𝓝[>] 0)
      (𝓝 (∫ θ in (-π)..π,
        H (1 + (r : ℂ) * exp (I * θ)) * (x : ℂ) ^ ((r : ℂ) * exp (I * θ)) *
          exp (I * (1 - z) * θ))) := by
    let g_arc : ℝ → ℂ := fun θ ↦ H (1 + (r : ℂ) * exp (I * θ)) *
      (x : ℂ) ^ ((r : ℂ) * exp (I * θ)) * exp (I * (1 - z) * θ)
    have hint_arc : IntegrableOn g_arc (Icc (-π) π) := harc_int.integrableOn_Icc
    have hint₁ : IntegrableOn g_arc [[0, π]] :=
      hint_arc.mono_set (by
        rw [uIcc_of_le Real.pi_pos.le]; exact Icc_subset_Icc_left (by linarith [Real.pi_pos]))
    have hint₂ : IntegrableOn g_arc [[-π, 0]] :=
      hint_arc.mono_set (by
        rw [uIcc_of_le (by linarith [Real.pi_pos] : -π ≤ 0)]
        exact Icc_subset_Icc_right Real.pi_pos.le)
    have hi₁ : IntervalIntegrable g_arc volume 0 π := hint₁.intervalIntegrable
    have hi₂ : IntervalIntegrable g_arc volume (-π) 0 := hint₂.intervalIntegrable
    have h_p1 : Tendsto (fun α : ℝ ↦ ∫ θ in (0 : ℝ)..(π - α), g_arc θ)
        (𝓝[>] 0) (𝓝 (∫ θ in (0 : ℝ)..π, g_arc θ)) := by
      have hat :=
        (intervalIntegral.continuousOn_primitive_interval hint₁ π right_mem_uIcc).tendsto
      refine hat.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
      · have hc : ContinuousAt (fun α : ℝ ↦ π - α) 0 :=
          (continuous_const.sub continuous_id).continuousAt
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [hIoo_mem] with α hα
        rw [uIcc_of_le Real.pi_pos.le]
        exact ⟨by linarith [hα.1, hα.2, Real.pi_pos], by linarith [hα.1]⟩
    have h_p2 : Tendsto (fun α : ℝ ↦ ∫ θ in (-(π - α))..0, g_arc θ)
        (𝓝[>] 0) (𝓝 (∫ θ in (-π)..0, g_arc θ)) := by
      have hat := (intervalIntegral.continuousOn_primitive_interval_left hint₂ (-π)
        left_mem_uIcc).tendsto
      refine hat.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
      · have hc : ContinuousAt (fun α : ℝ ↦ -(π - α)) 0 :=
          ((continuous_const.sub continuous_id).neg).continuousAt
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [hIoo_mem] with α hα
        rw [uIcc_of_le (by linarith [Real.pi_pos] : -π ≤ 0)]
        exact ⟨by linarith [hα.1], by linarith [hα.1, hα.2, Real.pi_pos]⟩
    have hev_split : ∀ᶠ α in 𝓝[>] (0 : ℝ),
        (∫ θ in (-(π - α))..(π - α), g_arc θ) =
          (∫ θ in (-(π - α))..0, g_arc θ) + (∫ θ in (0 : ℝ)..(π - α), g_arc θ) := by
      filter_upwards [hIoo_mem] with α hα
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hi₂.mono_set (by
          rw [uIcc_of_le (by linarith [Real.pi_pos] : -π ≤ 0),
            uIcc_of_le (by linarith [Real.pi_pos, hα.2] : -(π - α) ≤ 0)]
          exact Icc_subset_Icc_left (by linarith [hα.1])))
        (hi₁.mono_set (by
          rw [uIcc_of_le Real.pi_pos.le, uIcc_of_le (by linarith [Real.pi_pos, hα.2] : 0 ≤ π - α)]
          exact Icc_subset_Icc_right (by linarith [hα.1])))).symm
    rw [(intervalIntegral.integral_add_adjacent_intervals hi₂ hi₁).symm]
    exact (h_p2.add h_p1).congr' (hev_split.mono fun _ h ↦ h.symm)
  have h_tot_lim : Tendsto (fun α : ℝ ↦
      I * (∫ t in (-T)..T, F ((σ₀ : ℂ) + (t : ℂ) * I)) -
        ((∫ σ in (1 - c)..σ₀, F ((σ : ℂ) + (T : ℂ) * I)) -
          (∫ σ in (1 - c)..σ₀, F ((σ : ℂ) - (T : ℂ) * I))) -
        I * ((∫ u in (r * Real.sin α)..T, F (((1 - c : ℝ) : ℂ) + (u : ℂ) * I)) +
          (∫ u in (-T)..(-(r * Real.sin α)), F (((1 - c : ℝ) : ℂ) + (u : ℂ) * I))) +
        ((∫ u in (r * Real.cos α)..c, F ((1 - u : ℝ) + ((r * Real.sin α : ℝ) : ℂ) * I)) -
          (∫ u in (r * Real.cos α)..c, F ((1 - u : ℝ) - ((r * Real.sin α : ℝ) : ℂ) * I))) -
        I * (r : ℂ) ^ (1 - z) * (x : ℂ) *
          (∫ θ in (-(π - α))..(π - α),
            H (1 + (r : ℂ) * exp (I * θ)) * (x : ℂ) ^ ((r : ℂ) * exp (I * θ)) *
              exp (I * (1 - z) * θ)))
      (𝓝[>] 0)
      (𝓝 (I * (∫ t in (-T)..T, F ((σ₀ : ℂ) + (t : ℂ) * I)) -
        ((∫ σ in (1 - c)..σ₀, F ((σ : ℂ) + (T : ℂ) * I)) -
          (∫ σ in (1 - c)..σ₀, F ((σ : ℂ) - (T : ℂ) * I))) -
        I * ((∫ u in (0 : ℝ)..T, F (((1 - c : ℝ) : ℂ) + (u : ℂ) * I)) +
          (∫ u in (-T)..0, F (((1 - c : ℝ) : ℂ) + (u : ℂ) * I))) +
        (exp (-(I * π * z)) * (x : ℂ) *
            (∫ u in r..c, H (1 - u) * (u : ℂ) ^ (-z) * (x : ℂ) ^ (-(u : ℂ))) -
          exp (I * π * z) * (x : ℂ) *
            (∫ u in r..c, H (1 - u) * (u : ℂ) ^ (-z) * (x : ℂ) ^ (-(u : ℂ)))) -
        I * (r : ℂ) ^ (1 - z) * (x : ℂ) *
          (∫ θ in (-π)..π,
            H (1 + (r : ℂ) * exp (I * θ)) * (x : ℂ) ^ ((r : ℂ) * exp (I * θ)) *
              exp (I * (1 - z) * θ)))) :=
    ((((tendsto_const_nhds.sub (tendsto_const_nhds.mul (hleft_pos_lim.add hleft_neg_lim))).add
      (hup_lim.sub hdn_lim))).sub (tendsto_const_nhds.mul harc_lim))
  have h_eq0 := tendsto_nhds_unique (h_tot_lim.congr' h_contour_zero) tendsto_const_nhds
  rw [add_comm (∫ u in (0 : ℝ)..T, _), hleft_comb] at h_eq0
  have h_sin_id : exp (-(I * π * z)) - exp (I * π * z) = -(2 * I * sin (π * z)) := by
    rw [Complex.sin, show -(π * z) * I = -(I * π * z) by ring, show π * z * I = I * π * z by ring]
    linear_combination (exp (-(I * π * z)) - exp (I * π * z)) * I_mul_I
  have h_cut_simp : exp (-(I * π * z)) * (x : ℂ) *
      (∫ u in r..c, H (1 - u) * (u : ℂ) ^ (-z) * (x : ℂ) ^ (-(u : ℂ))) -
      exp (I * π * z) * (x : ℂ) *
      (∫ u in r..c, H (1 - u) * (u : ℂ) ^ (-z) * (x : ℂ) ^ (-(u : ℂ))) =
      -(2 * I * sin (π * z) * (x : ℂ) *
        ∫ u in r..c, H (1 - u) * (u : ℂ) ^ (-z) * (x : ℂ) ^ (-(u : ℂ))) := by
    linear_combination ((x : ℂ) *
      ∫ u in r..c, H (1 - u) * (u : ℂ) ^ (-z) * (x : ℂ) ^ (-(u : ℂ))) * h_sin_id
  rw [h_cut_simp] at h_eq0
  rw [Complex.hankelSingularityIntegral_def c H z x, ← hr_def]
  dsimp only [F, keyholeIntegrand] at h_eq0 ⊢
  set I₁ : ℂ := ∫ t in (-T)..T, H ((σ₀ : ℂ) + (t : ℂ) * I) *
    (((σ₀ : ℂ) + (t : ℂ) * I) - 1) ^ (-z) * (x : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I)
  set I₂ : ℂ := ∫ σ in (1 - c)..σ₀, H ((σ : ℂ) + (T : ℂ) * I) *
    (((σ : ℂ) + (T : ℂ) * I) - 1) ^ (-z) * (x : ℂ) ^ ((σ : ℂ) + (T : ℂ) * I)
  set I₃ : ℂ := ∫ σ in (1 - c)..σ₀, H ((σ : ℂ) - (T : ℂ) * I) *
    (((σ : ℂ) - (T : ℂ) * I) - 1) ^ (-z) * (x : ℂ) ^ ((σ : ℂ) - (T : ℂ) * I)
  set I₄ : ℂ := ∫ t in (-T)..T, H (((1 - c : ℝ) : ℂ) + (t : ℂ) * I) *
    ((((1 - c : ℝ) : ℂ) + (t : ℂ) * I) - 1) ^ (-z) *
      (x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)
  set I₅ : ℂ := ∫ u in r..c, H (1 - u) * (u : ℂ) ^ (-z) * (x : ℂ) ^ (-(u : ℂ))
  set I₆ : ℂ := ∫ θ in (-π)..π, H (1 + (r : ℂ) * exp (I * θ)) *
    (x : ℂ) ^ ((r : ℂ) * exp (I * θ)) * exp (I * (1 - z) * θ)
  change I * I₁ - (I₂ - I₃) - I * I₄ +
      -(2 * I * sin (π * z) * (x : ℂ) * I₅) - I * (r : ℂ) ^ (1 - z) * (x : ℂ) * I₆ = 0 at h_eq0
  change (2 * (π : ℂ))⁻¹ * I₁ =
    (x : ℂ) * (sin (π * z) / π * I₅ + (r : ℂ) ^ (1 - z) / (2 * π) * I₆) +
      (2 * (π : ℂ))⁻¹ * I₄ + (2 * (π : ℂ) * I)⁻¹ * (I₂ - I₃)
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  linear_combination h_eq0

/-! ### Truncation comparison bound at `z = 1 / 2` -/

/-- Uniform truncation comparison bound for `Complex.hankelSingularityIntegral` at $z = 1 / 2$. -/
theorem norm_hankelSingularityIntegral_sub_le
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) {H : ℂ → ℂ}
    (hH : AnalyticOnNhd ℂ H (Metric.closedBall 1 ρ₀)) :
    ∃ C > 0, ∀ c x : ℝ, 0 < c → c ≤ ρ₀ →
      max 2 (Real.exp (2 / ρ₀)) ≤ x → Real.exp (1 / c) < x →
        ‖Complex.hankelSingularityIntegral c H (1 / 2) x -
            H 1 / Real.sqrt (Real.pi * Real.log x)‖ ≤
          C * ((Real.log x) ^ (-(3 / 2 : ℝ)) +
            c ^ (-(1 / 2 : ℝ)) * (Real.log x)⁻¹ * x ^ (-c)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    Complex.exists_norm_hankelSingularityIntegral_sub_sum_le hρ₀ hH (1 / 2 : ℂ) 0
  obtain ⟨M_H, hM_H⟩ := (isCompact_closedBall (1 : ℂ) ρ₀).bddAbove_image hH.continuousOn.norm
  let M : ℝ := max M_H 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  let C : ℝ := max C₁ (π⁻¹ * M)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun c x hc hcρ₀ hx hx_c ↦ ?_⟩
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hL_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hL_ne : Real.log x ≠ 0 := hL_pos.ne'
  have hrx_lt : (Real.log x)⁻¹ < c := by
    have hlog_gt : 1 / c < Real.log x := by
      rwa [← Real.log_exp (1 / c), Real.log_lt_log_iff (Real.exp_pos _) hx_pos]
    simpa using (inv_lt_inv₀ hL_pos (one_div_pos.mpr hc)).mpr hlog_gt
  have h_main : ‖Complex.hankelSingularityIntegral ρ₀ H (1 / 2) x -
      H 1 / Real.sqrt (Real.pi * Real.log x)‖ ≤ C₁ * (Real.log x) ^ (-(3 / 2 : ℝ)) := by
    have h1 := hC₁ x hx
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, iteratedDeriv_zero,
      Nat.factorial_zero, Nat.cast_zero, Nat.cast_one, pow_zero, inv_one, one_mul, mul_one] at h1
    rw [sub_zero, Complex.Gamma_one_half_eq] at h1
    have h_pi : ((π : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt π : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
      push_cast; rfl
    rw [h_pi] at h1
    have h_eq : (Real.log x : ℂ) ^ ((1 / 2 : ℂ) - 1) * (H 1 / (Real.sqrt π : ℂ)) =
        H 1 / ↑(Real.sqrt (Real.pi * Real.log x)) := by
      rw [show (1 / 2 : ℂ) - 1 = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hL_pos.le, Real.rpow_neg hL_pos.le, Complex.ofReal_inv,
        ← Real.sqrt_eq_rpow, Real.sqrt_mul Real.pi_pos.le, Complex.ofReal_mul]
      have hsπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
      have hsL : (Real.sqrt (Real.log x) : ℂ) ≠ 0 :=
        ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hL_pos)
      field_simp
    have h_exp : ((1 / 2 : ℂ).re - 0 - 2) = -(3 / 2 : ℝ) := by norm_num
    rwa [h_eq, h_exp] at h1
  let g : ℝ → ℂ := fun u ↦ H (1 - u) * (u : ℂ) ^ (-(1 / 2 : ℂ)) * (x : ℂ) ^ (-(u : ℂ))
  have hg_cont : ContinuousOn g (Icc (Real.log x)⁻¹ ρ₀) := by
    refine ((hH.continuousOn.comp (Continuous.continuousOn (by fun_prop)) fun u hu ↦ ?_).mul
      (ContinuousOn.cpow_const (by fun_prop) fun u hu ↦ ?_)).mul
      (Continuous.const_cpow (by fun_prop) (Or.inl (ofReal_ne_zero.mpr hx_pos.ne'))).continuousOn
    · rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_real,
        Real.norm_eq_abs, abs_of_pos ((inv_pos.mpr hL_pos).trans_le hu.1)]
      exact hu.2
    · exact Complex.ofReal_mem_slitPlane.mpr ((inv_pos.mpr hL_pos).trans_le hu.1)
  have h_diff_eq : Complex.hankelSingularityIntegral c H (1 / 2) x -
      Complex.hankelSingularityIntegral ρ₀ H (1 / 2) x =
      -((π⁻¹ : ℂ) * ∫ u in c..ρ₀, g u) := by
    rw [Complex.hankelSingularityIntegral_def, Complex.hankelSingularityIntegral_def]
    have hsin : Complex.sin (π * (1 / 2 : ℂ)) = 1 := by
      rw [show (π : ℂ) * (1 / 2 : ℂ) = (π / 2 : ℂ) by ring, Complex.sin_pi_div_two]
    have h_int_split := intervalIntegral.integral_add_adjacent_intervals
      ((hg_cont.mono (Icc_subset_Icc_right hcρ₀)).intervalIntegrable_of_Icc
        (μ := volume) hrx_lt.le)
      ((hg_cont.mono (Icc_subset_Icc_left hrx_lt.le)).intervalIntegrable_of_Icc
        (μ := volume) hcρ₀)
    rw [hsin, one_div]
    dsimp only [g] at h_int_split
    rw [← h_int_split]
    ring
  have h_int_bound : ‖∫ u in c..ρ₀, g u‖ ≤
      ∫ u in c..ρ₀, (M * c ^ (-(1 / 2 : ℝ))) * x ^ (-u) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hcρ₀ (Eventually.of_forall fun u hu ↦ ?_)
      ((Continuous.continuousOn (by fun_prop)).intervalIntegrable)
    have hu_cc : u ∈ Icc c ρ₀ := Ioc_subset_Icc_self hu
    have hu_pos : 0 < u := hc.trans_le hu_cc.1
    have hHu : ‖H (1 - u)‖ ≤ M := by
      have hmem : 1 - (u : ℂ) ∈ Metric.closedBall (1 : ℂ) ρ₀ := by
        rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_real,
          Real.norm_eq_abs, abs_of_pos hu_pos]
        exact hu_cc.2
      exact (hM_H ⟨1 - (u : ℂ), hmem, rfl⟩).trans (le_max_left _ _)
    have hupow : ‖(u : ℂ) ^ (-(1 / 2 : ℂ))‖ ≤ c ^ (-(1 / 2 : ℝ)) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
      simpa using Real.rpow_le_rpow_of_nonpos hc hu_cc.1 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    have hxpow : ‖(x : ℂ) ^ (-(u : ℂ))‖ = x ^ (-u) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]; simp
    dsimp only [g]
    rw [norm_mul, norm_mul, hxpow]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hHu hupow (norm_nonneg _) hM_nonneg) (Real.rpow_nonneg hx_pos.le _)
  have h_x_int : ∫ u in c..ρ₀, x ^ (-u) = (Real.log x)⁻¹ * (x ^ (-c) - x ^ (-ρ₀)) := by
    let Φ : ℝ → ℝ := fun u ↦ -(Real.log x)⁻¹ * x ^ (-u)
    have hd : ∀ u ∈ uIcc c ρ₀, HasDerivAt Φ (x ^ (-u)) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ x ^ (-t)) (Real.log x * (-1) * x ^ (-u)) u :=
        (hasDerivAt_neg u).const_rpow hx_pos
      exact (h1.const_mul (-(Real.log x)⁻¹)).congr_deriv (by field_simp)
    have hint : IntervalIntegrable (fun u : ℝ ↦ x ^ (-u)) volume c ρ₀ :=
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    dsimp only [Φ]; ring
  have h_x_le : (Real.log x)⁻¹ * (x ^ (-c) - x ^ (-ρ₀)) ≤ (Real.log x)⁻¹ * x ^ (-c) := by
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hL_pos.le)
    linarith [Real.rpow_pos_of_pos hx_pos (-ρ₀)]
  have h_tail_le : ‖Complex.hankelSingularityIntegral c H (1 / 2) x -
      Complex.hankelSingularityIntegral ρ₀ H (1 / 2) x‖ ≤
      π⁻¹ * M * (c ^ (-(1 / 2 : ℝ)) * (Real.log x)⁻¹ * x ^ (-c)) := by
    calc ‖Complex.hankelSingularityIntegral c H (1 / 2) x -
            Complex.hankelSingularityIntegral ρ₀ H (1 / 2) x‖
      _ = ‖-((π⁻¹ : ℂ) * ∫ u in c..ρ₀, g u)‖ := by rw [h_diff_eq]
      _ = π⁻¹ * ‖∫ u in c..ρ₀, g u‖ := by
          rw [norm_neg, norm_mul, ← Complex.ofReal_inv,
            Complex.norm_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
      _ ≤ π⁻¹ * ∫ u in c..ρ₀, (M * c ^ (-(1 / 2 : ℝ))) * x ^ (-u) :=
          mul_le_mul_of_nonneg_left h_int_bound (inv_nonneg.mpr Real.pi_pos.le)
      _ = π⁻¹ * ((M * c ^ (-(1 / 2 : ℝ))) * ((Real.log x)⁻¹ * (x ^ (-c) - x ^ (-ρ₀)))) := by
          rw [intervalIntegral.integral_const_mul, h_x_int]
      _ ≤ π⁻¹ * ((M * c ^ (-(1 / 2 : ℝ))) * ((Real.log x)⁻¹ * x ^ (-c))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_x_le (by positivity))
            (inv_nonneg.mpr Real.pi_pos.le)
      _ = π⁻¹ * M * (c ^ (-(1 / 2 : ℝ)) * (Real.log x)⁻¹ * x ^ (-c)) := by ring
  calc ‖Complex.hankelSingularityIntegral c H (1 / 2) x -
          H 1 / Real.sqrt (Real.pi * Real.log x)‖
    _ ≤ ‖Complex.hankelSingularityIntegral c H (1 / 2) x -
            Complex.hankelSingularityIntegral ρ₀ H (1 / 2) x‖ +
          ‖Complex.hankelSingularityIntegral ρ₀ H (1 / 2) x -
            H 1 / Real.sqrt (Real.pi * Real.log x)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ π⁻¹ * M * (c ^ (-(1 / 2 : ℝ)) * (Real.log x)⁻¹ * x ^ (-c)) +
          C₁ * (Real.log x) ^ (-(3 / 2 : ℝ)) := add_le_add h_tail_le h_main
    _ ≤ C * (c ^ (-(1 / 2 : ℝ)) * (Real.log x)⁻¹ * x ^ (-c)) +
          C * (Real.log x) ^ (-(3 / 2 : ℝ)) := by
        refine add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hL_pos.le _))
    _ = C * ((Real.log x) ^ (-(3 / 2 : ℝ)) +
          c ^ (-(1 / 2 : ℝ)) * (Real.log x)⁻¹ * x ^ (-c)) := by ring

end SumTwoSquares
