/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickComplex
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Carleson Packing Bridges and Slim-Cone Overlap Bounds

This module builds the three Carleson-measure packing bridges used by `WickSkeleton` and
`WickKeyhole`:
1. **`isDiscCarlesonWith_of_packed_cells`**: Carleson-packed interior polar cells with
   `O(1 / |I_s|)` weight yield a disc Carleson measure with explicit constant.
2. **`isDiscCarlesonWith_of_sameLevel_strips`**: Carleson-packed same-level boundary strips
   with `O(1 / (b_s - a_s))` weight on sub-intervals `[a_s, b_s] ⊆ I_s` yield a disc Carleson
   measure whose constant is independent of the sub-interval width `b_s - a_s`.
3. **`slimCone_overlap_le` & `slimCone_carleson`**: cone-sparse vertical escape cones with
   half-width `coneWidth c σ₀ r = c * sqrt((1 - r)^2 + σ₀^2)` have uniformly bounded overlap
   `≤ 24 * K` and yield a disc Carleson measure with constant completely independent of `σ₀`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter Function Metric Real
open scoped ComplexConjugate Topology ENNReal NNReal

namespace Complex.WickBridge

open Complex.WickDbar Complex.WickCarleson Complex.WickDyadic Complex.WickComplex

/-! ### Section 1: Polar Boxes, Slim Cones, and Shared Dyadic Covering Helpers -/

/-- Closed polar rectangle `{polar r θ | r ∈ [r₁, r₂], θ ∈ [a, b]}`. -/
def polarBox (r₁ r₂ a b : ℝ) : Set ℂ :=
  {u : ℂ | ∃ r ∈ Icc r₁ r₂, ∃ θ ∈ Icc a b, u = polar r θ}

/-- Slim-cone angular half-width `c * sqrt((1 - r)^2 + σ₀^2)`. -/
def coneWidth (c σ₀ r : ℝ) : ℝ :=
  c * Real.sqrt ((1 - r) ^ 2 + σ₀ ^ 2)

/-- Closed slim cone `{polar r θ | r ∈ [rStart, 1 + σ₀], |θ - θs| ≤ coneWidth c σ₀ r}`. -/
def slimConeSet (c σ₀ rStart θs : ℝ) : Set ℂ :=
  (fun p : ℝ × ℝ ↦ polar p.1 p.2) ''
    {p : ℝ × ℝ | p.1 ∈ Icc rStart (1 + σ₀) ∧ |p.2 - θs| ≤ coneWidth c σ₀ p.1}

@[simp]
lemma coneWidth_one (c σ₀ : ℝ) : coneWidth c σ₀ 1 = c * |σ₀| := by
  simp [coneWidth, Real.sqrt_sq_eq_abs]

lemma coneWidth_pos {c σ₀ : ℝ} (hc : 0 < c) (hσ₀ : 0 < σ₀) (r : ℝ) :
    0 < coneWidth c σ₀ r := by
  unfold coneWidth
  have hpos : 0 < (1 - r) ^ 2 + σ₀ ^ 2 := by positivity
  exact mul_pos hc (Real.sqrt_pos.mpr hpos)

lemma coneWidth_ge_mul_sigma {c σ₀ : ℝ} (hc : 0 ≤ c) (hσ₀ : 0 ≤ σ₀) (r : ℝ) :
    c * σ₀ ≤ coneWidth c σ₀ r := by
  unfold coneWidth
  calc c * σ₀ = c * Real.sqrt (σ₀ ^ 2) := by rw [Real.sqrt_sq hσ₀]
    _ ≤ c * Real.sqrt ((1 - r) ^ 2 + σ₀ ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (1 - r)])) hc

lemma coneWidth_le_add {c σ₀ : ℝ} (hc : 0 ≤ c) (hσ₀ : 0 ≤ σ₀) (r : ℝ) :
    coneWidth c σ₀ r ≤ c * (|1 - r| + σ₀) := by
  unfold coneWidth
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 : (1 - r) ^ 2 = |1 - r| ^ 2 := (sq_abs (1 - r)).symm
  rw [h1]
  nlinarith [abs_nonneg (1 - r), hσ₀]

private lemma dyadic_len_eq (I : DyadicInt) : I.len = 2 * π / (2 : ℝ) ^ I.level := rfl

private lemma dyadic_left_eq (I : DyadicInt) : I.left = (I.idx : ℝ) * I.len := rfl

private lemma dyadic_toSet_eq (I : DyadicInt) : I.toSet = Ico I.left I.right := rfl

private lemma dyadic_toIcc_eq (I : DyadicInt) : I.toIcc = Icc I.left I.right := rfl

private lemma dyadic_zero_toSet : (DyadicInt.mk 0 0).toSet = Ico (0 : ℝ) (2 * π) := by
  have hlen : (DyadicInt.mk 0 0).len = 2 * π := by rw [dyadic_len_eq]; simp
  have hleft : (DyadicInt.mk 0 0).left = 0 := by rw [dyadic_left_eq]; simp
  have hright : (DyadicInt.mk 0 0).right = 2 * π := by
    linarith [(DyadicInt.mk 0 0).right_sub_left]
  rw [dyadic_toSet_eq, hleft, hright]

private lemma dyadic_len_le_two_pi (I : DyadicInt) : I.len ≤ 2 * π := by
  rw [dyadic_len_eq]
  exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))

private lemma dyadic_level_le_of_len_le {I L : DyadicInt} (h : I.len ≤ L.len) :
    L.level ≤ I.level := by
  rw [dyadic_len_eq, dyadic_len_eq] at h
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
  have hpow : (2 : ℝ) ^ L.level ≤ (2 : ℝ) ^ I.level := by nlinarith
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow

private lemma dyadic_toIcc_subset_zero_two_pi {I : DyadicInt}
    (hsub : I.toSet ⊆ Ico (0 : ℝ) (2 * π)) : I.toIcc ⊆ Icc (0 : ℝ) (2 * π) := by
  have hleft_mem : I.left ∈ I.toSet := by
    rw [dyadic_toSet_eq]; exact ⟨le_rfl, I.left_lt_right⟩
  have h0 : 0 ≤ I.left := (hsub hleft_mem).1
  have h2pi : I.right ≤ 2 * π := by
    by_contra hgt
    push Not at hgt
    set m := (max I.left (2 * π) + I.right) / 2
    have hm_def : m = (max I.left (2 * π) + I.right) / 2 := rfl
    have hmax_lt : max I.left (2 * π) < I.right := max_lt I.left_lt_right hgt
    have hm_mem : m ∈ I.toSet := by
      rw [dyadic_toSet_eq]
      exact ⟨by linarith [le_max_left I.left (2 * π)], by linarith⟩
    have hm_gt : 2 * π < m := by linarith [le_max_right I.left (2 * π)]
    linarith [(hsub hm_mem).2]
  intro x hx
  rw [dyadic_toIcc_eq] at hx
  exact ⟨h0.trans hx.1, hx.2.trans h2pi⟩

private lemma polar_eq_polar_iff {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    polar r₁ θ₁ = polar r₂ θ₂ ↔ r₁ = r₂ ∧ ∃ k : ℤ, θ₁ + (k : ℝ) * (2 * π) = θ₂ := by
  constructor
  · intro heq
    have hr : r₁ = r₂ := by
      have hn := congrArg norm heq
      rwa [norm_polar hr₁.le, norm_polar hr₂.le] at hn
    refine ⟨hr, ?_⟩
    subst hr
    rw [polar_def, polar_def] at heq
    have hexp : cexp ((θ₂ : ℂ) * I) = cexp ((θ₁ : ℂ) * I) :=
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr₁.ne') heq).symm
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat] at him
    linarith
  · rintro ⟨rfl, k, rfl⟩
    exact (polar_add_int_mul_two_pi r₁ θ₁ k).symm

lemma measurableSet_polarBox (r₁ r₂ a b : ℝ) : MeasurableSet (polarBox r₁ r₂ a b) := by
  have heq : polarBox r₁ r₂ a b =
      (fun p : ℝ × ℝ ↦ polar p.1 p.2) '' (Icc r₁ r₂ ×ˢ Icc a b) := by
    ext u
    simp only [polarBox, mem_ofPred_eq, mem_image, mem_prod, Prod.exists]
    constructor
    · rintro ⟨r, hr, θ, hθ, rfl⟩; exact ⟨r, θ, ⟨hr, hθ⟩, rfl⟩
    · rintro ⟨r, θ, ⟨hr, hθ⟩, rfl⟩; exact ⟨r, hr, θ, hθ, rfl⟩
  rw [heq]
  have hcont : Continuous (fun p : ℝ × ℝ ↦ polar p.1 p.2) := by
    have hfun : (fun p : ℝ × ℝ ↦ polar p.1 p.2) =
        fun p : ℝ × ℝ ↦ (p.1 : ℂ) * cexp ((p.2 : ℂ) * I) := by
      ext p; exact polar_def p.1 p.2
    rw [hfun]; fun_prop
  exact ((isCompact_Icc.prod isCompact_Icc).image hcont).isClosed.measurableSet

lemma polar_mem_polarBox_iff {r₁ r₂ a b r θ : ℝ} (hr₁ : 0 < r₁) (hr : 0 < r) :
    polar r θ ∈ polarBox r₁ r₂ a b ↔
      r ∈ Icc r₁ r₂ ∧ ∃ k : ℤ, θ + (k : ℝ) * (2 * π) ∈ Icc a b := by
  constructor
  · rintro ⟨ρ, hρ, φ, hφ, heq⟩
    have hρ_pos : 0 < ρ := hr₁.trans_le hρ.1
    obtain ⟨rfl, k, rfl⟩ := (polar_eq_polar_iff hr hρ_pos).mp heq
    exact ⟨hρ, k, hφ⟩
  · rintro ⟨hrI, k, hk⟩
    exact ⟨r, hrI, θ + (k : ℝ) * (2 * π), hk, (polar_add_int_mul_two_pi r θ k).symm⟩

lemma measurableSet_slimConeSet (c σ₀ rStart θs : ℝ) :
    MeasurableSet (slimConeSet c σ₀ rStart θs) := by
  let S : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.1 ∈ Icc rStart (1 + σ₀) ∧ |p.2 - θs| ≤ coneWidth c σ₀ p.1}
  have hcont_w : Continuous (fun r : ℝ ↦ coneWidth c σ₀ r) := by
    unfold coneWidth; fun_prop
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {p : ℝ × ℝ | p.1 ∈ Icc rStart (1 + σ₀)} :=
      isClosed_Icc.preimage continuous_fst
    have h2 : IsClosed {p : ℝ × ℝ | |p.2 - θs| - coneWidth c σ₀ p.1 ≤ 0} :=
      isClosed_Iic.preimage
        ((continuous_abs.comp (continuous_snd.sub continuous_const)).sub
          (hcont_w.comp continuous_fst))
    convert h1.inter h2 using 1
    ext p; simp [S]
  let M : ℝ := |c| * (|1 - rStart| + |1 - (1 + σ₀)| + |σ₀| + 1)
  have hS_sub : S ⊆ Icc rStart (1 + σ₀) ×ˢ Icc (θs - M) (θs + M) := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    refine ⟨hr, ?_⟩
    have h1mr : |1 - r| ≤ |1 - rStart| + |1 - (1 + σ₀)| := by
      rw [abs_le]
      have ha := le_abs_self (1 - rStart)
      have hb := neg_le_abs (1 - rStart)
      have hc := le_abs_self (1 - (1 + σ₀))
      have hd := neg_le_abs (1 - (1 + σ₀))
      constructor <;> linarith [hr.1, hr.2]
    have hsq : Real.sqrt ((1 - r) ^ 2 + σ₀ ^ 2) ≤ |1 - r| + |σ₀| := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [← sq_abs (1 - r), ← sq_abs σ₀]
      nlinarith [abs_nonneg (1 - r), abs_nonneg σ₀]
    have hw_le : coneWidth c σ₀ r ≤ M := by
      calc coneWidth c σ₀ r ≤ |coneWidth c σ₀ r| := le_abs_self _
        _ = |c| * Real.sqrt ((1 - r) ^ 2 + σ₀ ^ 2) := by
            unfold coneWidth
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        _ ≤ |c| * (|1 - r| + |σ₀|) := mul_le_mul_of_nonneg_left hsq (abs_nonneg c)
        _ ≤ M := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c)
    have habs : |θ - θs| ≤ M := hθ.trans hw_le
    rw [abs_le] at habs
    exact ⟨by linarith, by linarith⟩
  have hS_comp : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  have hcont_p : Continuous (fun p : ℝ × ℝ ↦ polar p.1 p.2) := by
    have hfun : (fun p : ℝ × ℝ ↦ polar p.1 p.2) =
        fun p : ℝ × ℝ ↦ (p.1 : ℂ) * cexp ((p.2 : ℂ) * I) := by
      ext p; exact polar_def p.1 p.2
    rw [hfun]; fun_prop
  exact (hS_comp.image hcont_p).isClosed.measurableSet

private lemma lintegral_indicator_const_le (E : Set ℝ) (c : ℝ≥0∞) :
    ∫⁻ θ, E.indicator (fun _ ↦ c) θ ≤ c * volume E := by
  have hle_ext : ∫⁻ θ, E.indicator (fun _ ↦ c) θ ≤
      ∫⁻ θ, (toMeasurable volume E).indicator (fun _ ↦ c) θ :=
    lintegral_mono fun θ ↦
      indicator_le_indicator_of_subset (subset_toMeasurable volume E) (fun _ ↦ zero_le) θ
  refine hle_ext.trans_eq ?_
  rw [lintegral_indicator (measurableSet_toMeasurable volume E), setLIntegral_const,
    measure_toMeasurable]

private lemma continuous_polar_one_sub : Continuous (fun p : ℝ × ℝ ↦ polar (1 - p.1) p.2) := by
  have hfun : (fun p : ℝ × ℝ ↦ polar (1 - p.1) p.2) =
      fun p : ℝ × ℝ ↦ ((1 - p.1 : ℝ) : ℂ) * cexp ((p.2 : ℂ) * I) := by
    ext p; exact polar_def (1 - p.1) p.2
  rw [hfun]; fun_prop

private lemma lintegral_polar_tent_sum_subset {ι : Type*}
    (F F_hit : Finset ι) (hsub : F_hit ⊆ F) (f : ι → ℂ → ℝ≥0∞)
    (hf : ∀ s : ι, Measurable (f s)) {H a b : ℝ}
    (hzero : ∀ s ∈ F, s ∉ F_hit →
      ∀ h ∈ Ioo (0 : ℝ) H, ∀ θ ∈ Ioo a b, f s (polar (1 - h) θ) = 0) :
    ∫⁻ h in Ioo (0 : ℝ) H, ∫⁻ θ in Ioo a b, (∑ s ∈ F, f s (polar (1 - h) θ)) =
      ∑ s ∈ F_hit, ∫⁻ h in Ioo (0 : ℝ) H, ∫⁻ θ in Ioo a b, f s (polar (1 - h) θ) := by
  have hm : ∀ s : ι, Measurable (fun p : ℝ × ℝ ↦ f s (polar (1 - p.1) p.2)) :=
    fun s ↦ (hf s).comp continuous_polar_one_sub.measurable
  have hstep1 : ∀ h ∈ Ioo (0 : ℝ) H,
      ∫⁻ θ in Ioo a b, (∑ s ∈ F, f s (polar (1 - h) θ)) =
        ∑ s ∈ F_hit, ∫⁻ θ in Ioo a b, f s (polar (1 - h) θ) := by
    intro h hh
    have hcongr : ∀ θ ∈ Ioo a b,
        (∑ s ∈ F, f s (polar (1 - h) θ)) = ∑ s ∈ F_hit, f s (polar (1 - h) θ) := fun θ hθ ↦
      (Finset.sum_subset hsub fun s hs hnot ↦ hzero s hs hnot h hh θ hθ).symm
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr]
    exact lintegral_finsetSum F_hit (f := fun s θ ↦ f s (polar (1 - h) θ)) fun s _ ↦
      (hm s).comp (measurable_const.prodMk measurable_id)
  rw [setLIntegral_congr_fun measurableSet_Ioo hstep1]
  exact lintegral_finsetSum F_hit (f := fun s h ↦ ∫⁻ θ in Ioo a b, f s (polar (1 - h) θ))
    fun s _ ↦ Measurable.lintegral_prod_right' (hm s)

lemma polar_mem_slimConeSet_iff {c σ₀ rStart θs r θ : ℝ} (hrS : 0 < rStart) (hr : 0 < r) :
    polar r θ ∈ slimConeSet c σ₀ rStart θs ↔
      r ∈ Icc rStart (1 + σ₀) ∧
        ∃ k : ℤ, |θ + (k : ℝ) * (2 * π) - θs| ≤ coneWidth c σ₀ r := by
  constructor
  · rintro ⟨⟨ρ, φ⟩, ⟨hρ, hφ⟩, heq⟩
    have hρ_pos : 0 < ρ := hrS.trans_le hρ.1
    obtain ⟨rfl, k, rfl⟩ := (polar_eq_polar_iff hr hρ_pos).mp heq.symm
    exact ⟨hρ, k, hφ⟩
  · rintro ⟨hrI, k, hk⟩
    exact ⟨(r, θ + (k : ℝ) * (2 * π)), ⟨hrI, hk⟩, polar_add_int_mul_two_pi r θ k⟩

/-- Closed-interval wrapping into `[0, 2π]` via `m ∈ {-1, 0, 1}` when `0 ≤ d < π`. -/
private lemma exists_shift_mem_Icc_closed {θ₀ d θ_s : ℝ}
    (hθs : θ_s ∈ Icc (0 : ℝ) (2 * π)) (_hd : 0 ≤ d) (hd_lt : d < π)
    (hclose : ∃ k : ℤ, |θ₀ + (k : ℝ) * (2 * π) - θ_s| ≤ d) :
    let θm := θ₀ - (Int.floor (θ₀ / (2 * π)) : ℝ) * (2 * π)
    ∃ m ∈ ({-1, 0, 1} : Finset ℤ), θ_s ∈ Icc (θm - d + (m : ℝ) * (2 * π))
      (θm + d + (m : ℝ) * (2 * π)) := by
  intro θm
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hθm_lo : 0 ≤ θm := by
    have := (le_div_iff₀ h2pi).mp (Int.floor_le (θ₀ / (2 * π)))
    dsimp only [θm]; linarith
  have hθm_hi : θm < 2 * π := by
    have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ₀ / (2 * π)))
    dsimp only [θm]; linarith
  rcases hclose with ⟨k, hk⟩
  set q : ℤ := Int.floor (θ₀ / (2 * π))
  set m : ℤ := k + q
  have hdiff : |θ_s - (θm + (m : ℝ) * (2 * π))| ≤ d := by
    have h1 : θ_s - (θm + (m : ℝ) * (2 * π)) = -(θ₀ + (k : ℝ) * (2 * π) - θ_s) := by
      dsimp only [θm, m]; push_cast; ring
    rw [h1, abs_neg]; exact hk
  have hm_ge : -1 ≤ m := by
    by_contra hlt
    have hm2 : (m : ℝ) ≤ -2 := by exact_mod_cast (by omega : m ≤ -2)
    have h1 := (abs_le.mp hdiff).2
    nlinarith [Real.pi_pos, hθs.1, hθs.2]
  have hm_le : m ≤ 1 := by
    by_contra hgt
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
    have h1 := (abs_le.mp hdiff).1
    nlinarith [Real.pi_pos, hθs.1, hθs.2]
  refine ⟨m, ?_, (by linarith [(abs_le.mp hdiff).1]), (by linarith [(abs_le.mp hdiff).2])⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ ↦ hf b
    linarith

/-- Shared 6-interval dyadic covering bound: if every `s ∈ F` has `(I s).toSet ⊆ [0, 2π)`,
`(I s).len ≤ d_ext - d₀` (`0 < d₀ ≤ d_ext`), and `(I s).toIcc` meets `Icc (θ₀ - d₀) (θ₀ + d₀)` mod
`2π` (with `d₀ < π`), then `∑ s ∈ F, (I s).len ≤ 24 * K * d_ext`. -/
private lemma sum_len_hit_le {ι : Type*}
    (F : Finset ι) (I : ι → DyadicInt) {K θ₀ d₀ d_ext : ℝ}
    (hK : 0 ≤ K) (hd₀_pos : 0 < d₀) (hd₀_lt : d₀ < π) (hd_ge : d₀ ≤ d_ext)
    (hI_sub : ∀ s ∈ F, (I s).toSet ⊆ Ico (0 : ℝ) (2 * π))
    (hI_le : ∀ s ∈ F, (I s).len ≤ d_ext - d₀)
    (hhit : ∀ s ∈ F, ∃ θ_s ∈ (I s).toIcc, ∃ k : ℤ, |θ₀ + (k : ℝ) * (2 * π) - θ_s| ≤ d₀)
    (hpack : ∀ L : DyadicInt, ∀ T ⊆ F, (∀ s ∈ T, (I s).toSet ⊆ L.toSet) →
      ∑ s ∈ T, (I s).len ≤ K * L.len) :
    ∑ s ∈ F, (I s).len ≤ 24 * K * d_ext := by
  classical
  by_cases hpi : π < d_ext
  · have htop : ∑ s ∈ F, (I s).len ≤ K * (DyadicInt.mk 0 0).len := by
      refine hpack (DyadicInt.mk 0 0) F (Finset.Subset.refl F) fun s hs ↦ ?_
      rw [dyadic_zero_toSet]; exact hI_sub s hs
    have hlen0 : (DyadicInt.mk 0 0).len = 2 * π := by rw [dyadic_len_eq]; simp
    rw [hlen0] at htop
    nlinarith [Real.pi_pos]
  · push Not at hpi
    set θm := θ₀ - (Int.floor (θ₀ / (2 * π)) : ℝ) * (2 * π)
    have h2d_pos : 0 < 2 * d_ext := by linarith
    have h2d_le : 2 * d_ext ≤ 2 * π := by linarith
    have hcov : ∀ m : ℤ, ∃ k : ℕ, ∃ j : ℤ,
        2 * d_ext ≤ (DyadicInt.mk k j).len ∧ (DyadicInt.mk k j).len < 4 * d_ext ∧
        Icc (θm - d_ext + (m : ℝ) * (2 * π)) (θm + d_ext + (m : ℝ) * (2 * π)) ⊆
          (DyadicInt.mk k j).toSet ∪ (DyadicInt.mk k (j + 1)).toSet := fun m ↦ by
      have hlen_eq : (θm + d_ext + (m : ℝ) * (2 * π)) - (θm - d_ext + (m : ℝ) * (2 * π)) =
          2 * d_ext := by ring
      obtain ⟨k, j, h1, h2, h3⟩ :=
        exists_two_dyadic_cover (a := θm - d_ext + (m : ℝ) * (2 * π))
          (b := θm + d_ext + (m : ℝ) * (2 * π)) (by linarith) (by linarith)
      exact ⟨k, j, by linarith, by linarith, h3⟩
    choose kc jc hlen_lo hlen_hi hsub_cov using hcov
    let Lpair : ℤ → Bool → DyadicInt := fun m b ↦
      if b then DyadicInt.mk (kc m) (jc m) else DyadicInt.mk (kc m) (jc m + 1)
    have hL_len : ∀ m b, (Lpair m b).len = (DyadicInt.mk (kc m) (jc m)).len := fun m b ↦ by
      cases b <;> simp [Lpair, dyadic_len_eq]
    have hmem_some : ∀ s ∈ F, ∃ m ∈ ({-1, 0, 1} : Finset ℤ), ∃ b : Bool,
        (I s).toSet ⊆ (Lpair m b).toSet := by
      intro s hs
      obtain ⟨θ_s, hθs_I, k, hclose⟩ := hhit s hs
      have hθs_02 : θ_s ∈ Icc (0 : ℝ) (2 * π) :=
        dyadic_toIcc_subset_zero_two_pi (hI_sub s hs) hθs_I
      obtain ⟨m, hm, hθs_m⟩ :=
        exists_shift_mem_Icc_closed hθs_02 hd₀_pos.le hd₀_lt ⟨k, hclose⟩
      have hleft_m : (I s).left ∈
          Icc (θm - d_ext + (m : ℝ) * (2 * π)) (θm + d_ext + (m : ℝ) * (2 * π)) := by
        rw [dyadic_toIcc_eq] at hθs_I
        have hlen := (I s).right_sub_left
        have hle := hI_le s hs
        exact ⟨by linarith [hθs_I.2, hθs_m.1], by linarith [hθs_I.1, hθs_m.2]⟩
      have hleft_I : (I s).left ∈ (I s).toSet := by
        rw [dyadic_toSet_eq]; exact ⟨le_rfl, (I s).left_lt_right⟩
      rcases hsub_cov m hleft_m with hL0 | hL1
      · refine ⟨m, hm, true, dyadic_subset_of_nonempty_inter ?_ ⟨(I s).left, hleft_I, hL0⟩⟩
        refine dyadic_level_le_of_len_le ?_
        rw [hL_len m true]
        linarith [hI_le s hs, hlen_lo m]
      · refine ⟨m, hm, false, dyadic_subset_of_nonempty_inter ?_ ⟨(I s).left, hleft_I, hL1⟩⟩
        refine dyadic_level_le_of_len_le ?_
        rw [hL_len m false]
        linarith [hI_le s hs, hlen_lo m]
    let Mset : Finset ℤ := {-1, 0, 1}
    have hsub_u : F ⊆ Mset.biUnion fun m ↦
        (Finset.univ : Finset Bool).biUnion fun b ↦
          F.filter (fun s ↦ (I s).toSet ⊆ (Lpair m b).toSet) := by
      intro s hs
      obtain ⟨m, hm, b, hb⟩ := hmem_some s hs
      exact Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_biUnion.mpr
        ⟨b, Finset.mem_univ b, Finset.mem_filter.mpr ⟨hs, hb⟩⟩⟩
    calc ∑ s ∈ F, (I s).len
        ≤ ∑ s ∈ Mset.biUnion (fun m ↦ (Finset.univ : Finset Bool).biUnion fun b ↦
            F.filter (fun s ↦ (I s).toSet ⊆ (Lpair m b).toSet)), (I s).len :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun s _ _ ↦ (I s).len_pos.le
      _ ≤ ∑ m ∈ Mset, ∑ s ∈ (Finset.univ : Finset Bool).biUnion (fun b ↦
            F.filter (fun s ↦ (I s).toSet ⊆ (Lpair m b).toSet)), (I s).len :=
          sum_biUnion_le_of_nonneg Mset _ fun s ↦ (I s).len_pos.le
      _ ≤ ∑ m ∈ Mset, ∑ b : Bool,
            ∑ s ∈ F.filter (fun s ↦ (I s).toSet ⊆ (Lpair m b).toSet), (I s).len :=
          Finset.sum_le_sum fun m _ ↦
            sum_biUnion_le_of_nonneg Finset.univ _ fun s ↦ (I s).len_pos.le
      _ ≤ ∑ m ∈ Mset, ∑ b : Bool, K * (4 * d_ext) := by
          refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
          have hp := hpack (Lpair m b) (F.filter (fun s ↦ (I s).toSet ⊆ (Lpair m b).toSet))
            (Finset.filter_subset _ _) (fun s hs ↦ (Finset.mem_filter.mp hs).2)
          refine hp.trans (mul_le_mul_of_nonneg_left ?_ hK)
          rw [hL_len m b]; exact (hlen_hi m).le
      _ = 24 * K * d_ext := by
          have hcardM : Mset.card = 3 := by decide
          simp [Finset.sum_const, hcardM, nsmul_eq_mul]; ring

/-! ### Section 2: Carleson Packing Bridge for Interior Polar Cells -/

/-- **Packed-Cell Carleson Bridge**: a Carleson-packed finite family of interior polar cells
`polarBox (rBot s) (rTop s) (I s).left (I s).right` with density `≤ C₀ / (I s).len` produces a
disc Carleson measure with explicit constant depending only on `C₀, c_rat, K, c_lo`. -/
theorem isDiscCarlesonWith_of_packed_cells {ι : Type*}
    (F : Finset ι) (I : ι → DyadicInt) (rBot rTop : ι → ℝ)
    {c_lo c_rat K C₀ : ℝ} (hc_lo : 0 < c_lo) (hc_rat : 0 ≤ c_rat) (hK : 0 ≤ K) (hC₀ : 0 ≤ C₀)
    (hI_sub : ∀ s ∈ F, (I s).toSet ⊆ Ico (0 : ℝ) (2 * π))
    (hr_bounds : ∀ s ∈ F, 0 < rBot s ∧ rBot s ≤ rTop s ∧ rTop s < 1)
    (hr_thick : ∀ s ∈ F, rTop s - rBot s ≤ c_rat * (I s).len)
    (hr_depth : ∀ s ∈ F, c_lo * (I s).len ≤ 1 - rTop s)
    (hpack : ∀ L : DyadicInt, ∀ T ⊆ F, (∀ s ∈ T, (I s).toSet ⊆ L.toSet) →
      ∑ s ∈ T, (I s).len ≤ K * L.len)
    {w : ℂ → ℝ≥0∞}
    (hw_le : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 →
      w z ≤ ∑ s ∈ F,
        (polarBox (rBot s) (rTop s) (I s).left (I s).right).indicator
          (fun _ ↦ ENNReal.ofReal (C₀ / (I s).len)) z) :
    IsDiscCarlesonWith
      ⟨3 * C₀ * c_rat * K * max (2 * π) (12 * (2 * π + 1 / c_lo)), by positivity⟩
      ((ball (0 : ℂ) 1).indicator w) := by
  classical
  let cellInd : ι → ℂ → ℝ≥0∞ := fun s ↦
    (polarBox (rBot s) (rTop s) (I s).left (I s).right).indicator
      (fun _ ↦ ENNReal.ofReal (C₀ / (I s).len))
  let wDom : ℂ → ℝ≥0∞ := fun z ↦ ∑ s ∈ F, cellInd s z
  have hcell_meas : ∀ s : ι, Measurable (cellInd s) := fun s ↦
    measurable_const.indicator (measurableSet_polarBox _ _ _ _)
  have hwDom_meas : Measurable wDom := Finset.measurable_sum F fun s _ ↦ hcell_meas s
  refine isDiscCarlesonWith_mono (w₂ := wDom)
    (fun z hz hne ↦ by rw [indicator_of_mem hz]; exact hw_le z hz hne) ?_
  refine isDiscCarlesonWith_of_polar_tent_le (by positivity) hwDom_meas fun θ₀ r hr ↦ ?_
  dsimp only
  set r' : ℝ := min (1 / 2) r
  have hr'_le : r' ≤ 1 / 2 := min_le_left _ _
  have h2pi_r' : (θ₀ + 2 * π * r') - (θ₀ - 2 * π * r') ≤ 2 * π := by
    nlinarith [Real.pi_pos]
  let F_hit : Finset ι := F.filter fun s ↦
    1 - rTop s < min r 1 ∧
      ∃ θ ∈ Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'),
        ∃ k : ℤ, θ + (k : ℝ) * (2 * π) ∈ (I s).toIcc
  have hzero_off : ∀ s ∈ F, s ∉ F_hit →
      ∀ h ∈ Ioo (0 : ℝ) (min r 1), ∀ θ ∈ Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'),
        cellInd s (polar (1 - h) θ) = 0 := by
    intro s hs hnot h hh θ hθ
    have h1mh_pos : 0 < 1 - h := by linarith [hh.2, min_le_right r 1]
    refine indicator_of_notMem (fun hmem ↦ hnot ?_) _
    rw [polar_mem_polarBox_iff (hr_bounds s hs).1 h1mh_pos] at hmem
    refine Finset.mem_filter.mpr ⟨hs, by linarith [hmem.1.2, hh.2], θ, hθ, ?_⟩
    rcases hmem.2 with ⟨k, hk⟩
    exact ⟨k, hk⟩
  have hcell_int : ∀ s ∈ F_hit,
      ∫⁻ h in Ioo (0 : ℝ) (min r 1),
        ∫⁻ θ in Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'), cellInd s (polar (1 - h) θ) ≤
      ENNReal.ofReal (3 * C₀ * c_rat * (I s).len) := by
    intro s hsF
    have hs := (Finset.mem_filter.mp hsF).1
    have hinner : ∀ h ∈ Ioo (0 : ℝ) (min r 1),
        ∫⁻ θ in Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'), cellInd s (polar (1 - h) θ) ≤
          (Icc (1 - rTop s) (1 - rBot s)).indicator
            (fun _ ↦ ENNReal.ofReal (3 * C₀)) h := by
      intro h hh
      have h1mh_pos : 0 < 1 - h := by linarith [hh.2, min_le_right r 1]
      by_cases hhI : h ∈ Icc (1 - rTop s) (1 - rBot s)
      · rw [indicator_of_mem hhI]
        let Eθ : Set ℝ :=
          {θ ∈ Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r') |
            ∃ k : ℤ, θ + (k : ℝ) * (2 * π) ∈ (I s).toIcc}
        have hle_ind : ∀ θ ∈ Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'),
            cellInd s (polar (1 - h) θ) ≤
              Eθ.indicator (fun _ ↦ ENNReal.ofReal (C₀ / (I s).len)) θ := by
          intro θ hθ
          by_cases hmem : polar (1 - h) θ ∈ polarBox (rBot s) (rTop s) (I s).left (I s).right
          · have hθE : θ ∈ Eθ := by
              rw [polar_mem_polarBox_iff (hr_bounds s hs).1 h1mh_pos] at hmem
              exact ⟨hθ, hmem.2⟩
            simp [cellInd, hmem, hθE]
          · simp [cellInd, hmem]
        have hvol_E : volume Eθ ≤ ENNReal.ofReal (3 * (I s).len) := by
          have h1 := volume_inter_periodic_Icc_le h2pi_r' (I s).left_lt_right.le
            (by rw [(I s).right_sub_left]; exact dyadic_len_le_two_pi (I s))
          rwa [(I s).right_sub_left] at h1
        calc ∫⁻ θ in Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'), cellInd s (polar (1 - h) θ)
            ≤ ∫⁻ θ in Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'),
                Eθ.indicator (fun _ ↦ ENNReal.ofReal (C₀ / (I s).len)) θ :=
              setLIntegral_mono' measurableSet_Ioo hle_ind
          _ ≤ ∫⁻ θ, Eθ.indicator (fun _ ↦ ENNReal.ofReal (C₀ / (I s).len)) θ :=
              setLIntegral_le_lintegral _ _
          _ ≤ ENNReal.ofReal (C₀ / (I s).len) * volume Eθ :=
              lintegral_indicator_const_le Eθ _
          _ ≤ ENNReal.ofReal (C₀ / (I s).len) * ENNReal.ofReal (3 * (I s).len) :=
              mul_le_mul_of_nonneg_left hvol_E zero_le
          _ = ENNReal.ofReal (3 * C₀) := by
              have hlen_pos := (I s).len_pos
              rw [← ENNReal.ofReal_mul (div_nonneg hC₀ hlen_pos.le)]
              congr 1; field_simp [hlen_pos.ne']
      · rw [indicator_of_notMem hhI]
        have hzero : ∀ θ ∈ Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'),
            cellInd s (polar (1 - h) θ) = 0 := fun θ _ ↦ by
          refine indicator_of_notMem (fun hmem ↦ hhI ?_) _
          rw [polar_mem_polarBox_iff (hr_bounds s hs).1 h1mh_pos] at hmem
          exact ⟨by linarith [hmem.1.2], by linarith [hmem.1.1]⟩
        rw [setLIntegral_congr_fun measurableSet_Ioo hzero, lintegral_zero]
    calc ∫⁻ h in Ioo (0 : ℝ) (min r 1),
            ∫⁻ θ in Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'), cellInd s (polar (1 - h) θ)
        ≤ ∫⁻ h in Ioo (0 : ℝ) (min r 1),
            (Icc (1 - rTop s) (1 - rBot s)).indicator (fun _ ↦ ENNReal.ofReal (3 * C₀)) h :=
          setLIntegral_mono' measurableSet_Ioo hinner
      _ ≤ ∫⁻ h, (Icc (1 - rTop s) (1 - rBot s)).indicator
            (fun _ ↦ ENNReal.ofReal (3 * C₀)) h := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (3 * C₀) * ENNReal.ofReal (rTop s - rBot s) := by
          rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
          congr 2; ring
      _ ≤ ENNReal.ofReal (3 * C₀) * ENNReal.ofReal (c_rat * (I s).len) :=
          mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hr_thick s hs)) zero_le
      _ = ENNReal.ofReal (3 * C₀ * c_rat * (I s).len) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hsum_len : ∑ s ∈ F_hit, (I s).len ≤
      K * max (2 * π) (12 * (2 * π + 1 / c_lo)) * min 1 (2 * r) := by
    by_cases hr12 : 1 / 2 ≤ r
    · rw [min_eq_left (by linarith)]
      have htop : ∑ s ∈ F_hit, (I s).len ≤ K * (DyadicInt.mk 0 0).len := by
        refine hpack (DyadicInt.mk 0 0) F_hit (Finset.filter_subset _ _) fun s hs ↦ ?_
        rw [dyadic_zero_toSet]; exact hI_sub s (Finset.mem_filter.mp hs).1
      have hlen0 : (DyadicInt.mk 0 0).len = 2 * π := by rw [dyadic_len_eq]; simp
      rw [hlen0] at htop
      calc ∑ s ∈ F_hit, (I s).len ≤ K * (2 * π) := htop
        _ ≤ K * max (2 * π) (12 * (2 * π + 1 / c_lo)) * 1 := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) hK
    · push Not at hr12
      rw [min_eq_right (by linarith)]
      have hr'_eq : r' = r := min_eq_right hr12.le
      have hsum := sum_len_hit_le F_hit I hK (d₀ := 2 * π * r) (d_ext := (2 * π + 1 / c_lo) * r)
        (by positivity) (by nlinarith [Real.pi_pos])
        (by
          have hpos : 0 < r / c_lo := by positivity
          have hde : (2 * π + 1 / c_lo) * r = 2 * π * r + r / c_lo := by ring
          linarith)
        (fun s hs ↦ hI_sub s (Finset.mem_filter.mp hs).1)
        (fun s hs ↦ by
          have hsF := (Finset.mem_filter.mp hs).1
          have hdep := hr_depth s hsF
          have hlt := (Finset.mem_filter.mp hs).2.1
          have hr_min : min r 1 = r := min_eq_left (by linarith)
          rw [hr_min] at hlt
          have h1 : (I s).len ≤ r / c_lo := (le_div_iff₀ hc_lo).mpr (by linarith)
          have h2 : (2 * π + 1 / c_lo) * r - 2 * π * r = r / c_lo := by ring
          linarith)
        (fun s hs ↦ by
          rcases (Finset.mem_filter.mp hs).2.2 with ⟨θ, hθ, k, hk⟩
          rw [hr'_eq] at hθ
          refine ⟨θ + (k : ℝ) * (2 * π), hk, k, ?_⟩
          rw [show θ₀ + (k : ℝ) * (2 * π) - (θ + (k : ℝ) * (2 * π)) = θ₀ - θ by ring, abs_le]
          exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)
        (fun L T hTF hTL ↦ hpack L T (hTF.trans (Finset.filter_subset _ _)) hTL)
      calc ∑ s ∈ F_hit, (I s).len
          ≤ 24 * K * ((2 * π + 1 / c_lo) * r) := hsum
        _ = K * (12 * (2 * π + 1 / c_lo)) * (2 * r) := by ring
        _ ≤ K * max (2 * π) (12 * (2 * π + 1 / c_lo)) * (2 * r) := by
            gcongr; exact le_max_right _ _
  have hswap := lintegral_polar_tent_sum_subset F F_hit (Finset.filter_subset _ _)
    cellInd hcell_meas hzero_off
  rw [show ∫⁻ h in Ioo (0 : ℝ) (min r 1),
        ∫⁻ θ in Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'), wDom (polar (1 - h) θ) =
      ∑ s ∈ F_hit, ∫⁻ h in Ioo (0 : ℝ) (min r 1),
        ∫⁻ θ in Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'), cellInd s (polar (1 - h) θ) from hswap]
  calc ∑ s ∈ F_hit, ∫⁻ h in Ioo (0 : ℝ) (min r 1),
          ∫⁻ θ in Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'), cellInd s (polar (1 - h) θ)
      ≤ ∑ s ∈ F_hit, ENNReal.ofReal (3 * C₀ * c_rat * (I s).len) :=
        Finset.sum_le_sum hcell_int
    _ = ENNReal.ofReal (∑ s ∈ F_hit, 3 * C₀ * c_rat * (I s).len) :=
        (ENNReal.ofReal_sum_of_nonneg fun s _ ↦ by
          have := (I s).len_pos; positivity).symm
    _ = ENNReal.ofReal (3 * C₀ * c_rat * ∑ s ∈ F_hit, (I s).len) := by
        rw [← Finset.mul_sum]
    _ ≤ ENNReal.ofReal (3 * C₀ * c_rat * K * max (2 * π) (12 * (2 * π + 1 / c_lo)) *
          min 1 (2 * r)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := mul_le_mul_of_nonneg_left hsum_len (by positivity : 0 ≤ 3 * C₀ * c_rat)
        linarith

/-! ### Section 3: Carleson Packing Bridge for Extruded Same-Level Boundary Strips -/

/-- **Same-Level Strip Carleson Bridge**: a Carleson-packed finite family of same-level dyadic
intervals `I s` (level `k₀`) with sub-intervals `[a s, b s] ⊆ (I s).toIcc` and density
`≤ C₀ / (b s - a s)` on `r ∈ [1 - h_top, 1]` yields a disc Carleson measure whose constant is
independent of `b s - a s`. -/
theorem isDiscCarlesonWith_of_sameLevel_strips {ι : Type*}
    (F : Finset ι) (k₀ : ℕ) (I : ι → DyadicInt) (a b : ι → ℝ)
    {h_top c_rat K C₀ : ℝ}
    (hh_pos : 0 < h_top) (hh_lt1 : h_top < 1) (hc_rat : 0 ≤ c_rat) (hK : 0 ≤ K) (hC₀ : 0 ≤ C₀)
    (hlev : ∀ s ∈ F, (I s).level = k₀)
    (hI_sub : ∀ s ∈ F, (I s).toSet ⊆ Ico (0 : ℝ) (2 * π))
    (hab_pos : ∀ s ∈ F, a s < b s)
    (hab_sub : ∀ s ∈ F, Icc (a s) (b s) ⊆ (I s).toIcc)
    (hh_le : h_top ≤ c_rat * (2 * π / (2 : ℝ) ^ k₀))
    (hpack : ∀ L : DyadicInt, ∀ T ⊆ F, (∀ s ∈ T, (I s).toSet ⊆ L.toSet) →
      ∑ s ∈ T, (I s).len ≤ K * L.len)
    {w : ℂ → ℝ≥0∞}
    (hw_le : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 →
      w z ≤ ∑ s ∈ F,
        (polarBox (1 - h_top) 1 (a s) (b s)).indicator
          (fun _ ↦ ENNReal.ofReal (C₀ / (b s - a s))) z) :
    IsDiscCarlesonWith
      ⟨3 * C₀ * K * max (c_rat * (72 * π)) 18, by positivity⟩
      ((ball (0 : ℂ) 1).indicator w) := by
  classical
  let stripInd : ι → ℂ → ℝ≥0∞ := fun s ↦
    (polarBox (1 - h_top) 1 (a s) (b s)).indicator (fun _ ↦ ENNReal.ofReal (C₀ / (b s - a s)))
  let wDom : ℂ → ℝ≥0∞ := fun z ↦ ∑ s ∈ F, stripInd s z
  have hstrip_meas : ∀ s : ι, Measurable (stripInd s) := fun s ↦
    measurable_const.indicator (measurableSet_polarBox _ _ _ _)
  have hwDom_meas : Measurable wDom := Finset.measurable_sum F fun s _ ↦ hstrip_meas s
  refine isDiscCarlesonWith_mono (w₂ := wDom)
    (fun z hz hne ↦ by rw [indicator_of_mem hz]; exact hw_le z hz hne) ?_
  refine isDiscCarlesonWith_of_polar_tent_le (by positivity) hwDom_meas fun θ₀ r hr ↦ ?_
  dsimp only
  set r' : ℝ := min (1 / 2) r
  have hr'_le : r' ≤ 1 / 2 := min_le_left _ _
  have h2pi_r' : (θ₀ + 2 * π * r') - (θ₀ - 2 * π * r') ≤ 2 * π := by nlinarith [Real.pi_pos]
  set L₀ : ℝ := 2 * π / (2 : ℝ) ^ k₀
  have hL₀_pos : 0 < L₀ := by positivity
  have hlen_eq : ∀ s ∈ F, (I s).len = L₀ := fun s hs ↦ by
    rw [dyadic_len_eq, hlev s hs]
  let F_hit : Finset ι := F.filter fun s ↦
    ∃ θ ∈ Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'),
      ∃ k : ℤ, θ + (k : ℝ) * (2 * π) ∈ Icc (a s) (b s)
  have hzero_off : ∀ s ∈ F, s ∉ F_hit →
      ∀ h ∈ Ioo (0 : ℝ) (min r 1), ∀ θ ∈ Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'),
        stripInd s (polar (1 - h) θ) = 0 := by
    intro s hs hnot h hh θ hθ
    have h1mh_pos : 0 < 1 - h := by linarith [hh.2, min_le_right r 1]
    refine indicator_of_notMem (fun hmem ↦ hnot ?_) _
    rw [polar_mem_polarBox_iff (by linarith) h1mh_pos] at hmem
    exact Finset.mem_filter.mpr ⟨hs, θ, hθ, hmem.2⟩
  have hstrip_int : ∀ s ∈ F_hit,
      ∫⁻ h in Ioo (0 : ℝ) (min r 1),
        ∫⁻ θ in Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'), stripInd s (polar (1 - h) θ) ≤
      ENNReal.ofReal (3 * C₀ * min r h_top) := by
    intro s hsF
    have hs := (Finset.mem_filter.mp hsF).1
    have hab_s : a s < b s := hab_pos s hs
    have hba_le : b s - a s ≤ 2 * π := by
      have haI := hab_sub s hs ⟨le_rfl, hab_s.le⟩
      have hbI := hab_sub s hs ⟨hab_s.le, le_rfl⟩
      rw [dyadic_toIcc_eq] at haI hbI
      have hlen := (I s).right_sub_left
      linarith [haI.1, hbI.2, dyadic_len_le_two_pi (I s)]
    have hinner : ∀ h ∈ Ioo (0 : ℝ) (min r 1),
        ∫⁻ θ in Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'), stripInd s (polar (1 - h) θ) ≤
          (Icc (0 : ℝ) (min r h_top)).indicator (fun _ ↦ ENNReal.ofReal (3 * C₀)) h := by
      intro h hh
      have h1mh_pos : 0 < 1 - h := by linarith [hh.2, min_le_right r 1]
      by_cases hh_top : h ≤ h_top
      · have hhI : h ∈ Icc (0 : ℝ) (min r h_top) :=
          ⟨hh.1.le, le_min (hh.2.le.trans (min_le_left r 1)) hh_top⟩
        rw [indicator_of_mem hhI]
        let Eθ : Set ℝ :=
          {θ ∈ Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r') |
            ∃ k : ℤ, θ + (k : ℝ) * (2 * π) ∈ Icc (a s) (b s)}
        have hle_ind : ∀ θ ∈ Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'),
            stripInd s (polar (1 - h) θ) ≤
              Eθ.indicator (fun _ ↦ ENNReal.ofReal (C₀ / (b s - a s))) θ := by
          intro θ hθ
          by_cases hmem : polar (1 - h) θ ∈ polarBox (1 - h_top) 1 (a s) (b s)
          · have hθE : θ ∈ Eθ := by
              rw [polar_mem_polarBox_iff (by linarith) h1mh_pos] at hmem
              exact ⟨hθ, hmem.2⟩
            simp [stripInd, hmem, hθE]
          · simp [stripInd, hmem]
        have hvol_E : volume Eθ ≤ ENNReal.ofReal (3 * (b s - a s)) :=
          volume_inter_periodic_Icc_le h2pi_r' hab_s.le hba_le
        calc ∫⁻ θ in Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'), stripInd s (polar (1 - h) θ)
            ≤ ∫⁻ θ in Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'),
                Eθ.indicator (fun _ ↦ ENNReal.ofReal (C₀ / (b s - a s))) θ :=
              setLIntegral_mono' measurableSet_Ioo hle_ind
          _ ≤ ∫⁻ θ, Eθ.indicator (fun _ ↦ ENNReal.ofReal (C₀ / (b s - a s))) θ :=
              setLIntegral_le_lintegral _ _
          _ ≤ ENNReal.ofReal (C₀ / (b s - a s)) * volume Eθ :=
              lintegral_indicator_const_le Eθ _
          _ ≤ ENNReal.ofReal (C₀ / (b s - a s)) * ENNReal.ofReal (3 * (b s - a s)) :=
              mul_le_mul_of_nonneg_left hvol_E zero_le
          _ = ENNReal.ofReal (3 * C₀) := by
              have hpos : 0 < b s - a s := sub_pos.mpr hab_s
              rw [← ENNReal.ofReal_mul (div_nonneg hC₀ hpos.le)]
              congr 1; field_simp [hpos.ne']
      · push Not at hh_top
        have hnot : h ∉ Icc (0 : ℝ) (min r h_top) := fun hm ↦
          (hm.2.trans (min_le_right r h_top)).not_gt hh_top
        rw [indicator_of_notMem hnot]
        have hzero : ∀ θ ∈ Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'),
            stripInd s (polar (1 - h) θ) = 0 := fun θ _ ↦ by
          refine indicator_of_notMem (fun hmem ↦ ?_) _
          rw [polar_mem_polarBox_iff (by linarith) h1mh_pos] at hmem
          linarith [hmem.1.1]
        rw [setLIntegral_congr_fun measurableSet_Ioo hzero, lintegral_zero]
    calc ∫⁻ h in Ioo (0 : ℝ) (min r 1),
            ∫⁻ θ in Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'), stripInd s (polar (1 - h) θ)
        ≤ ∫⁻ h in Ioo (0 : ℝ) (min r 1),
            (Icc (0 : ℝ) (min r h_top)).indicator (fun _ ↦ ENNReal.ofReal (3 * C₀)) h :=
          setLIntegral_mono' measurableSet_Ioo hinner
      _ ≤ ∫⁻ h, (Icc (0 : ℝ) (min r h_top)).indicator (fun _ ↦ ENNReal.ofReal (3 * C₀)) h :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (3 * C₀) * ENNReal.ofReal (min r h_top) := by
          rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, sub_zero]
      _ = ENNReal.ofReal (3 * C₀ * min r h_top) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
  have hcard_mul : (F_hit.card : ℝ) * min r h_top ≤
      K * max (c_rat * (72 * π)) 18 * min 1 (2 * r) := by
    have hsum_eq : ∑ s ∈ F_hit, (I s).len = (F_hit.card : ℝ) * L₀ := by
      calc ∑ s ∈ F_hit, (I s).len
          = ∑ _s ∈ F_hit, L₀ :=
            Finset.sum_congr rfl fun s hs ↦ hlen_eq s (Finset.mem_filter.mp hs).1
        _ = (F_hit.card : ℝ) * L₀ := by rw [Finset.sum_const, nsmul_eq_mul]
    by_cases hr12 : 1 / 2 ≤ r
    · have hmin1 : min 1 (2 * r) = 1 := min_eq_left (by linarith)
      rw [hmin1]
      have htop : (F_hit.card : ℝ) * L₀ ≤ K * (2 * π) := by
        rw [← hsum_eq]
        have hp := hpack (DyadicInt.mk 0 0) F_hit (Finset.filter_subset _ _) fun s hs ↦ by
          rw [dyadic_zero_toSet]; exact hI_sub s (Finset.mem_filter.mp hs).1
        have hlen0 : (DyadicInt.mk 0 0).len = 2 * π := by rw [dyadic_len_eq]; simp
        rwa [hlen0] at hp
      calc (F_hit.card : ℝ) * min r h_top
          ≤ (F_hit.card : ℝ) * h_top :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
        _ ≤ (F_hit.card : ℝ) * (c_rat * L₀) :=
            mul_le_mul_of_nonneg_left hh_le (Nat.cast_nonneg _)
        _ = c_rat * ((F_hit.card : ℝ) * L₀) := by ring
        _ ≤ c_rat * (K * (2 * π)) := mul_le_mul_of_nonneg_left htop hc_rat
        _ ≤ K * (c_rat * (72 * π)) := by nlinarith [Real.pi_pos]
        _ ≤ K * max (c_rat * (72 * π)) 18 * 1 := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) hK
    · push Not at hr12
      have hmin2 : min 1 (2 * r) = 2 * r := min_eq_right (by linarith)
      rw [hmin2]
      have hr'_eq : r' = r := min_eq_right hr12.le
      have hsum := sum_len_hit_le F_hit I hK (d₀ := 2 * π * r) (d_ext := 2 * π * r + L₀)
        (by positivity) (by nlinarith [Real.pi_pos]) (by linarith)
        (fun s hs ↦ hI_sub s (Finset.mem_filter.mp hs).1)
        (fun s hs ↦ by rw [hlen_eq s (Finset.mem_filter.mp hs).1]; linarith)
        (fun s hs ↦ by
          rcases (Finset.mem_filter.mp hs).2 with ⟨θ, hθ, k, hk⟩
          rw [hr'_eq] at hθ
          refine ⟨θ + (k : ℝ) * (2 * π), hab_sub s (Finset.mem_filter.mp hs).1 hk, k, ?_⟩
          rw [show θ₀ + (k : ℝ) * (2 * π) - (θ + (k : ℝ) * (2 * π)) = θ₀ - θ by ring, abs_le]
          exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)
        (fun L T hTF hTL ↦ hpack L T (hTF.trans (Finset.filter_subset _ _)) hTL)
      rw [hsum_eq] at hsum
      by_cases hbig : L₀ ≤ 4 * π * r
      · have hprod : (F_hit.card : ℝ) * L₀ ≤ K * (72 * π) * (2 * r) := by
          have : 2 * π * r + L₀ ≤ 6 * π * r := by linarith
          nlinarith
        calc (F_hit.card : ℝ) * min r h_top
            ≤ (F_hit.card : ℝ) * h_top :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
          _ ≤ (F_hit.card : ℝ) * (c_rat * L₀) :=
              mul_le_mul_of_nonneg_left hh_le (Nat.cast_nonneg _)
          _ = c_rat * ((F_hit.card : ℝ) * L₀) := by ring
          _ ≤ c_rat * (K * (72 * π) * (2 * r)) := mul_le_mul_of_nonneg_left hprod hc_rat
          _ = K * (c_rat * (72 * π)) * (2 * r) := by ring
          _ ≤ K * max (c_rat * (72 * π)) 18 * (2 * r) := by gcongr; exact le_max_left _ _
      · push Not at hbig
        have hcard_le : (F_hit.card : ℝ) ≤ 36 * K := by
          have : 2 * π * r + L₀ ≤ (3 / 2) * L₀ := by linarith
          have h1 : (F_hit.card : ℝ) * L₀ ≤ (36 * K) * L₀ := by nlinarith
          exact le_of_mul_le_mul_right h1 hL₀_pos
        calc (F_hit.card : ℝ) * min r h_top
            ≤ (F_hit.card : ℝ) * r :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)
          _ ≤ (36 * K) * r := mul_le_mul_of_nonneg_right hcard_le hr.le
          _ = K * 18 * (2 * r) := by ring
          _ ≤ K * max (c_rat * (72 * π)) 18 * (2 * r) := by gcongr; exact le_max_right _ _
  have hswap := lintegral_polar_tent_sum_subset F F_hit (Finset.filter_subset _ _)
    stripInd hstrip_meas hzero_off
  rw [show ∫⁻ h in Ioo (0 : ℝ) (min r 1),
        ∫⁻ θ in Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'), wDom (polar (1 - h) θ) =
      ∑ s ∈ F_hit, ∫⁻ h in Ioo (0 : ℝ) (min r 1),
        ∫⁻ θ in Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'), stripInd s (polar (1 - h) θ) from hswap]
  calc ∑ s ∈ F_hit, ∫⁻ h in Ioo (0 : ℝ) (min r 1),
          ∫⁻ θ in Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'), stripInd s (polar (1 - h) θ)
      ≤ ∑ _s ∈ F_hit, ENNReal.ofReal (3 * C₀ * min r h_top) :=
        Finset.sum_le_sum hstrip_int
    _ = ENNReal.ofReal (3 * C₀ * ((F_hit.card : ℝ) * min r h_top)) := by
        rw [Finset.sum_const, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (3 * C₀ * K * max (c_rat * (72 * π)) 18 * min 1 (2 * r)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := mul_le_mul_of_nonneg_left hcard_mul (by positivity : 0 ≤ 3 * C₀)
        linarith

/-! ### Section 4: Slim-Cone Uniform Overlap and `σ₀`-Independent Carleson Measure -/

/-- **Uniform Slim-Cone Overlap Bound**: at any point `polar r θ` (`0 < r`), at most `24 * K`
cone-sparse slim cones are active, provided `4 * coneWidth c σ₀ r ≤ (I s).len` on every active
cone. -/
theorem slimCone_overlap_le {ι : Type*}
    (F : Finset ι) (I : ι → DyadicInt) (rStart θs : ι → ℝ)
    {c σ₀ K r θ : ℝ} (hc : 0 < c) (hσ₀ : 0 < σ₀) (hK : 0 ≤ K) (hr : 0 < r)
    (hI_sub : ∀ s ∈ F, (I s).toSet ⊆ Ico (0 : ℝ) (2 * π))
    (hθ_mem : ∀ s ∈ F, θs s ∈ (I s).toSet)
    (hr_pos : ∀ s ∈ F, 0 < rStart s)
    (hwide : ∀ s ∈ F, rStart s ≤ r → 4 * coneWidth c σ₀ r ≤ (I s).len)
    (hsparse : ∀ L : DyadicInt, ∀ T ⊆ F,
      (∀ s ∈ T, (I s).level ≤ L.level ∧ θs s ∈ L.toSet) → (T.card : ℝ) ≤ 4 * K)
    {F_act : Finset ι} (hsub_act : F_act ⊆ F)
    (hact : ∀ s ∈ F_act, polar r θ ∈ slimConeSet c σ₀ (rStart s) (θs s)) :
    (F_act.card : ℝ) ≤ 24 * K := by
  classical
  by_cases hne : F_act.Nonempty
  · obtain ⟨s₀, hs₀⟩ := hne
    have hs₀F : s₀ ∈ F := hsub_act hs₀
    have hs₀_mem := (polar_mem_slimConeSet_iff (hr_pos s₀ hs₀F) hr).mp (hact s₀ hs₀)
    set w : ℝ := coneWidth c σ₀ r
    have hw_pos : 0 < w := coneWidth_pos hc hσ₀ r
    have h4w_le : 4 * w ≤ 2 * π :=
      (hwide s₀ hs₀F hs₀_mem.1.1).trans (dyadic_len_le_two_pi (I s₀))
    have hw_lt_pi : w < π := by linarith [Real.pi_pos]
    set θm := θ - (Int.floor (θ / (2 * π)) : ℝ) * (2 * π)
    have hcov : ∀ m : ℤ, ∃ k : ℕ, ∃ j : ℤ,
        2 * w ≤ (DyadicInt.mk k j).len ∧ (DyadicInt.mk k j).len < 4 * w ∧
        Icc (θm - w + (m : ℝ) * (2 * π)) (θm + w + (m : ℝ) * (2 * π)) ⊆
          (DyadicInt.mk k j).toSet ∪ (DyadicInt.mk k (j + 1)).toSet := fun m ↦ by
      have hlen_eq : (θm + w + (m : ℝ) * (2 * π)) - (θm - w + (m : ℝ) * (2 * π)) = 2 * w := by ring
      obtain ⟨k, j, h1, h2, h3⟩ :=
        exists_two_dyadic_cover (a := θm - w + (m : ℝ) * (2 * π))
          (b := θm + w + (m : ℝ) * (2 * π)) (by linarith) (by linarith)
      exact ⟨k, j, by linarith, by linarith, h3⟩
    choose kc jc _ hlen_hi hsub_cov using hcov
    let Lpair : ℤ → Bool → DyadicInt := fun m b ↦
      if b then DyadicInt.mk (kc m) (jc m) else DyadicInt.mk (kc m) (jc m + 1)
    have hL_len : ∀ m b, (Lpair m b).len = (DyadicInt.mk (kc m) (jc m)).len := fun m b ↦ by
      cases b <;> simp [Lpair, dyadic_len_eq]
    let Mset : Finset ℤ := {-1, 0, 1}
    have hsub_u : F_act ⊆ Mset.biUnion fun m ↦
        (Finset.univ : Finset Bool).biUnion fun b ↦
          F_act.filter (fun s ↦ θs s ∈ (Lpair m b).toSet) := by
      intro s hs
      have hsF : s ∈ F := hsub_act hs
      have hsm := (polar_mem_slimConeSet_iff (hr_pos s hsF) hr).mp (hact s hs)
      have hθs_02 : θs s ∈ Icc (0 : ℝ) (2 * π) :=
        ⟨(hI_sub s hsF (hθ_mem s hsF)).1, (hI_sub s hsF (hθ_mem s hsF)).2.le⟩
      obtain ⟨m, hm, hθs_m⟩ := exists_shift_mem_Icc_closed hθs_02 hw_pos.le hw_lt_pi hsm.2
      rcases hsub_cov m hθs_m with hL0 | hL1
      · exact Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_biUnion.mpr
          ⟨true, Finset.mem_univ true, Finset.mem_filter.mpr ⟨hs, hL0⟩⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_biUnion.mpr
          ⟨false, Finset.mem_univ false, Finset.mem_filter.mpr ⟨hs, hL1⟩⟩⟩
    have hcard_le : (F_act.card : ℝ) ≤
        ∑ m ∈ Mset, ∑ b : Bool,
          ((F_act.filter (fun s ↦ θs s ∈ (Lpair m b).toSet)).card : ℝ) := by
      have h1 : F_act.card ≤
          (Mset.biUnion fun m ↦ (Finset.univ : Finset Bool).biUnion fun b ↦
            F_act.filter (fun s ↦ θs s ∈ (Lpair m b).toSet)).card := Finset.card_le_card hsub_u
      have h2 := h1.trans Finset.card_biUnion_le
      have h3 : ∑ m ∈ Mset, ((Finset.univ : Finset Bool).biUnion fun b ↦
            F_act.filter (fun s ↦ θs s ∈ (Lpair m b).toSet)).card ≤
          ∑ m ∈ Mset, ∑ b : Bool, (F_act.filter (fun s ↦ θs s ∈ (Lpair m b).toSet)).card :=
        Finset.sum_le_sum fun m _ ↦ Finset.card_biUnion_le
      exact_mod_cast h2.trans h3
    refine hcard_le.trans ?_
    calc ∑ m ∈ Mset, ∑ b : Bool,
            ((F_act.filter (fun s ↦ θs s ∈ (Lpair m b).toSet)).card : ℝ)
        ≤ ∑ m ∈ Mset, ∑ b : Bool, 4 * K := by
          refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
          refine hsparse (Lpair m b) _
            ((Finset.filter_subset _ _).trans hsub_act) fun s hs ↦ ?_
          have hsA := (Finset.mem_filter.mp hs).1
          have hsF := hsub_act hsA
          have hsm := (polar_mem_slimConeSet_iff (hr_pos s hsF) hr).mp (hact s hsA)
          refine ⟨dyadic_level_le_of_len_le ?_, (Finset.mem_filter.mp hs).2⟩
          rw [hL_len m b]
          exact (hlen_hi m).le.trans (hwide s hsF hsm.1.1)
      _ = 24 * K := by
          have hcardM : Mset.card = 3 := by decide
          simp [Finset.sum_const, hcardM, nsmul_eq_mul]; ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [Finset.card_empty, Nat.cast_zero]; positivity

/-- Counting cone-sparse angles falling in `[A, B]` when every `I s` is at least as coarse as
dyadic level `k`. -/
private lemma card_sparse_in_Icc_le {ι : Type*}
    (T : Finset ι) (I : ι → DyadicInt) (θs : ι → ℝ) {K A B : ℝ}
    {k : ℕ} (hlev : ∀ s ∈ T, (I s).level ≤ k)
    (hmem : ∀ s ∈ T, θs s ∈ Icc A B)
    (hsparse : ∀ L : DyadicInt, ∀ U ⊆ T,
      (∀ s ∈ U, (I s).level ≤ L.level ∧ θs s ∈ L.toSet) → (U.card : ℝ) ≤ 4 * K)
    {N : ℕ} (hN : B - A ≤ (N : ℝ) * (DyadicInt.mk k 0).len) :
    (T.card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * (4 * K) := by
  classical
  set L₀ : ℝ := (DyadicInt.mk k 0).len
  have hL₀_pos : 0 < L₀ := (DyadicInt.mk k 0).len_pos
  set j₀ : ℤ := Int.floor (A / L₀)
  have hj₀_gt : A / L₀ < (j₀ : ℝ) + 1 := Int.lt_floor_add_one (A / L₀)
  have hsub : T ⊆ (Finset.range (N + 1)).biUnion fun t ↦
      T.filter (fun s ↦ θs s ∈ (DyadicInt.mk k (j₀ + (t : ℤ))).toSet) := by
    intro s hs
    set j : ℤ := Int.floor (θs s / L₀)
    have hj_ge : j₀ ≤ j :=
      Int.floor_le_floor (div_le_div_of_nonneg_right (hmem s hs).1 hL₀_pos.le)
    have hj_lt : j < j₀ + (N : ℤ) + 1 := by
      rw [Int.floor_lt]
      have h1 : θs s / L₀ ≤ B / L₀ := div_le_div_of_nonneg_right (hmem s hs).2 hL₀_pos.le
      have h2 : B / L₀ ≤ A / L₀ + (N : ℝ) := by
        rw [div_le_iff₀ hL₀_pos, add_mul, div_mul_cancel₀ _ hL₀_pos.ne']
        linarith
      push_cast; linarith
    set t : ℕ := (j - j₀).toNat
    have ht_lt : t < N + 1 := by omega
    have ht_eq : j₀ + (t : ℤ) = j := by omega
    refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht_lt, Finset.mem_filter.mpr ⟨hs, ?_⟩⟩
    rw [ht_eq, dyadic_toSet_eq]
    have hlen_j : (DyadicInt.mk k j).len = L₀ := by simp [L₀, dyadic_len_eq]
    have hleft_j : (DyadicInt.mk k j).left = (j : ℝ) * L₀ := by rw [dyadic_left_eq, hlen_j]
    have hright_j : (DyadicInt.mk k j).right = (j : ℝ) * L₀ + L₀ := by
      linarith [(DyadicInt.mk k j).right_sub_left]
    rw [hleft_j, hright_j]
    have hfl := (le_div_iff₀ hL₀_pos).mp (Int.floor_le (θs s / L₀))
    have hlt := (div_lt_iff₀ hL₀_pos).mp (Int.lt_floor_add_one (θs s / L₀))
    exact ⟨hfl, by linarith⟩
  have hcard : (T.card : ℝ) ≤ ∑ t ∈ Finset.range (N + 1),
      ((T.filter (fun s ↦ θs s ∈ (DyadicInt.mk k (j₀ + (t : ℤ))).toSet)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  refine hcard.trans ?_
  calc ∑ t ∈ Finset.range (N + 1),
          ((T.filter (fun s ↦ θs s ∈ (DyadicInt.mk k (j₀ + (t : ℤ))).toSet)).card : ℝ)
      ≤ ∑ _t ∈ Finset.range (N + 1), 4 * K := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        refine hsparse (DyadicInt.mk k (j₀ + (t : ℤ))) _ (Finset.filter_subset _ _) fun s hs ↦ ?_
        exact ⟨hlev s (Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2⟩
    _ = ((N + 1 : ℕ) : ℝ) * (4 * K) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Explicit `σ₀`-independent Carleson constant for `slimCone_carleson`. -/
def slimConeCarlesonConst (c c_depth K C₀ : ℝ) : ℝ :=
  C₀ * K * max (48 * π / c) (max (48 * π * c_depth) (72 * (2 * π + 2) * c_depth + 1332))

/-- **Slim-Cone Carleson Measure Theorem**: a Carleson-packed, cone-sparse family of slim cones
with weight `≤ C₀ / coneWidth c σ₀ ‖z‖` on each cone yields a disc Carleson measure with constant
`slimConeCarlesonConst c c_depth K C₀` — **completely independent of `σ₀`**. -/
theorem slimCone_carleson {ι : Type*}
    (F : Finset ι) (I : ι → DyadicInt) (rStart θs : ι → ℝ)
    {c σ₀ c_depth K C₀ : ℝ}
    (hc : 0 < c) (hc_le : c ≤ 1 / 2) (hσ₀ : 0 < σ₀)
    (hc_depth : 0 ≤ c_depth) (hK : 0 ≤ K) (hC₀ : 0 ≤ C₀)
    (hI_sub : ∀ s ∈ F, (I s).toSet ⊆ Ico (0 : ℝ) (2 * π))
    (hθ_mem : ∀ s ∈ F, θs s ∈ (I s).toSet)
    (hr_bounds : ∀ s ∈ F, 0 < rStart s ∧ rStart s < 1)
    (hr_depth : ∀ s ∈ F, 1 - rStart s ≤ c_depth * (I s).len)
    (hwide : ∀ s ∈ F, ∀ r ∈ Icc (rStart s) 1, 4 * coneWidth c σ₀ r ≤ (I s).len)
    (hpack : ∀ L : DyadicInt, ∀ T ⊆ F, (∀ s ∈ T, (I s).toSet ⊆ L.toSet) →
      ∑ s ∈ T, (I s).len ≤ K * L.len)
    (hsparse : ∀ L : DyadicInt, ∀ T ⊆ F,
      (∀ s ∈ T, (I s).level ≤ L.level ∧ θs s ∈ L.toSet) → (T.card : ℝ) ≤ 4 * K)
    {w : ℂ → ℝ≥0∞}
    (hw_le : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 →
      w z ≤ ∑ s ∈ F,
        (slimConeSet c σ₀ (rStart s) (θs s)).indicator
          (fun u ↦ ENNReal.ofReal (C₀ / coneWidth c σ₀ ‖u‖)) z) :
    IsDiscCarlesonWith ⟨slimConeCarlesonConst c c_depth K C₀, by
        unfold slimConeCarlesonConst; positivity⟩
      ((ball (0 : ℂ) 1).indicator w) := by
  classical
  let coneInd : ι → ℂ → ℝ≥0∞ := fun s ↦
    (slimConeSet c σ₀ (rStart s) (θs s)).indicator
      (fun u ↦ ENNReal.ofReal (C₀ / coneWidth c σ₀ ‖u‖))
  let wDom : ℂ → ℝ≥0∞ := fun z ↦ ∑ s ∈ F, coneInd s z
  have hcone_meas : ∀ s : ι, Measurable (coneInd s) := fun s ↦ by
    have hcont_w : Continuous (fun u : ℂ ↦ C₀ / coneWidth c σ₀ ‖u‖) := by
      have hcw : Continuous (fun u : ℂ ↦ coneWidth c σ₀ ‖u‖) := by
        unfold coneWidth; fun_prop
      exact continuous_const.div hcw fun u ↦ (coneWidth_pos hc hσ₀ ‖u‖).ne'
    exact (ENNReal.continuous_ofReal.measurable.comp hcont_w.measurable).indicator
      (measurableSet_slimConeSet _ _ _ _)
  have hwDom_meas : Measurable wDom := Finset.measurable_sum F fun s _ ↦ hcone_meas s
  have hconst_nn : 0 ≤ slimConeCarlesonConst c c_depth K C₀ := by
    unfold slimConeCarlesonConst; positivity
  refine isDiscCarlesonWith_mono (w₂ := wDom)
    (fun z hz hne ↦ by rw [indicator_of_mem hz]; exact hw_le z hz hne) ?_
  refine isDiscCarlesonWith_of_polar_tent_le hconst_nn hwDom_meas fun θ₀ r hr ↦ ?_
  dsimp only
  set r' : ℝ := min (1 / 2) r
  have hr'_le : r' ≤ 1 / 2 := min_le_left _ _
  have h2pi_r' : (θ₀ + 2 * π * r') - (θ₀ - 2 * π * r') ≤ 2 * π := by nlinarith [Real.pi_pos]
  have hpolar_meas : ∀ s : ι,
      Measurable (fun p : ℝ × ℝ ↦ coneInd s (polar (1 - p.1) p.2)) :=
    fun s ↦ (hcone_meas s).comp continuous_polar_one_sub.measurable
  -- Per-cone tent integral bound: `≤ 6 * C₀ * min r (1 - rStart s)`
  have hcone_int : ∀ s ∈ F,
      ∫⁻ h in Ioo (0 : ℝ) (min r 1),
        ∫⁻ θ in Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'), coneInd s (polar (1 - h) θ) ≤
      ENNReal.ofReal (6 * C₀ * min r (1 - rStart s)) := by
    intro s hs
    have hinner : ∀ h ∈ Ioo (0 : ℝ) (min r 1),
        ∫⁻ θ in Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'), coneInd s (polar (1 - h) θ) ≤
          (Icc (0 : ℝ) (min r (1 - rStart s))).indicator (fun _ ↦ ENNReal.ofReal (6 * C₀)) h := by
      intro h hh
      have h1mh_pos : 0 < 1 - h := by linarith [hh.2, min_le_right r 1]
      have h1mh_lt1 : 1 - h < 1 := by linarith [hh.1]
      by_cases hh_in : h ≤ 1 - rStart s
      · have hhI : h ∈ Icc (0 : ℝ) (min r (1 - rStart s)) :=
          ⟨hh.1.le, le_min (hh.2.le.trans (min_le_left r 1)) hh_in⟩
        rw [indicator_of_mem hhI]
        set wh : ℝ := coneWidth c σ₀ (1 - h)
        have hwh_pos : 0 < wh := coneWidth_pos hc hσ₀ (1 - h)
        have h2wh_le : 2 * wh ≤ 2 * π := by
          have h4 := hwide s hs (1 - h) ⟨by linarith, h1mh_lt1.le⟩
          linarith [dyadic_len_le_two_pi (I s)]
        let Eθ : Set ℝ :=
          {θ ∈ Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r') |
            ∃ k : ℤ, θ + (k : ℝ) * (2 * π) ∈ Icc (θs s - wh) (θs s + wh)}
        have hle_ind : ∀ θ ∈ Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'),
            coneInd s (polar (1 - h) θ) ≤
              Eθ.indicator (fun _ ↦ ENNReal.ofReal (C₀ / wh)) θ := by
          intro θ hθ
          by_cases hmem : polar (1 - h) θ ∈ slimConeSet c σ₀ (rStart s) (θs s)
          · have hθE : θ ∈ Eθ := by
              rw [polar_mem_slimConeSet_iff (hr_bounds s hs).1 h1mh_pos] at hmem
              rcases hmem.2 with ⟨k, hk⟩
              rw [abs_le] at hk
              exact ⟨hθ, k, by linarith, by linarith⟩
            simp only [coneInd, indicator_of_mem hmem, indicator_of_mem hθE,
              norm_polar h1mh_pos.le]
            exact le_rfl
          · simp [coneInd, hmem]
        have hvol_E : volume Eθ ≤ ENNReal.ofReal (6 * wh) := by
          have h1 := volume_inter_periodic_Icc_le (c := θs s - wh) (d := θs s + wh)
            h2pi_r' (by linarith) (by linarith)
          convert h1 using 2; ring
        calc ∫⁻ θ in Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'), coneInd s (polar (1 - h) θ)
            ≤ ∫⁻ θ in Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'),
                Eθ.indicator (fun _ ↦ ENNReal.ofReal (C₀ / wh)) θ :=
              setLIntegral_mono' measurableSet_Ioo hle_ind
          _ ≤ ∫⁻ θ, Eθ.indicator (fun _ ↦ ENNReal.ofReal (C₀ / wh)) θ :=
              setLIntegral_le_lintegral _ _
          _ ≤ ENNReal.ofReal (C₀ / wh) * volume Eθ :=
              lintegral_indicator_const_le Eθ _
          _ ≤ ENNReal.ofReal (C₀ / wh) * ENNReal.ofReal (6 * wh) :=
              mul_le_mul_of_nonneg_left hvol_E zero_le
          _ = ENNReal.ofReal (6 * C₀) := by
              rw [← ENNReal.ofReal_mul (div_nonneg hC₀ hwh_pos.le)]
              congr 1; field_simp [hwh_pos.ne']
      · push Not at hh_in
        have hnot : h ∉ Icc (0 : ℝ) (min r (1 - rStart s)) := fun hm ↦
          (hm.2.trans (min_le_right _ _)).not_gt hh_in
        rw [indicator_of_notMem hnot]
        have hzero : ∀ θ ∈ Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'),
            coneInd s (polar (1 - h) θ) = 0 := fun θ _ ↦ by
          refine indicator_of_notMem (fun hmem ↦ ?_) _
          rw [polar_mem_slimConeSet_iff (hr_bounds s hs).1 h1mh_pos] at hmem
          linarith [hmem.1.1]
        rw [setLIntegral_congr_fun measurableSet_Ioo hzero, lintegral_zero]
    calc ∫⁻ h in Ioo (0 : ℝ) (min r 1),
            ∫⁻ θ in Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'), coneInd s (polar (1 - h) θ)
        ≤ ∫⁻ h in Ioo (0 : ℝ) (min r 1),
            (Icc (0 : ℝ) (min r (1 - rStart s))).indicator (fun _ ↦ ENNReal.ofReal (6 * C₀)) h :=
          setLIntegral_mono' measurableSet_Ioo hinner
      _ ≤ ∫⁻ h, (Icc (0 : ℝ) (min r (1 - rStart s))).indicator
            (fun _ ↦ ENNReal.ofReal (6 * C₀)) h := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (6 * C₀) * ENNReal.ofReal (min r (1 - rStart s)) := by
          rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, sub_zero]
      _ = ENNReal.ofReal (6 * C₀ * min r (1 - rStart s)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
  -- Case split into 3 regimes: `1/8 ≤ r`, `r < 1/8 ∧ r < σ₀`, `r < 1/8 ∧ σ₀ ≤ r`
  by_cases hr18 : 1 / 8 ≤ r
  · -- Regime 1: large tents (`1/8 ≤ r`), bound by whole-disc sum via `hpack`
    have hmin_ge : 1 / 4 ≤ min 1 (2 * r) := le_min (by norm_num) (by linarith)
    have hswap : ∫⁻ h in Ioo (0 : ℝ) (min r 1),
          ∫⁻ θ in Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'), wDom (polar (1 - h) θ) =
        ∑ s ∈ F, ∫⁻ h in Ioo (0 : ℝ) (min r 1),
          ∫⁻ θ in Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'), coneInd s (polar (1 - h) θ) := by
      have h1 : ∀ h, ∫⁻ θ in Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'), wDom (polar (1 - h) θ) =
          ∑ s ∈ F,
            ∫⁻ θ in Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'), coneInd s (polar (1 - h) θ) :=
        fun h ↦ lintegral_finsetSum F (f := fun s θ ↦ coneInd s (polar (1 - h) θ)) fun s _ ↦
          (hpolar_meas s).comp (measurable_const.prodMk measurable_id)
      simp_rw [h1]
      exact lintegral_finsetSum F
        (f := fun s h ↦
          ∫⁻ θ in Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'), coneInd s (polar (1 - h) θ))
        fun s _ ↦ Measurable.lintegral_prod_right' (hpolar_meas s)
    rw [hswap]
    have hpack_all : ∑ s ∈ F, (I s).len ≤ K * (2 * π) := by
      have hp := hpack (DyadicInt.mk 0 0) F (Finset.Subset.refl F) fun s hs ↦ by
        rw [dyadic_zero_toSet]; exact hI_sub s hs
      have hlen0 : (DyadicInt.mk 0 0).len = 2 * π := by rw [dyadic_len_eq]; simp
      rwa [hlen0] at hp
    calc ∑ s ∈ F, ∫⁻ h in Ioo (0 : ℝ) (min r 1),
            ∫⁻ θ in Ioo (θ₀ - 2 * π * r') (θ₀ + 2 * π * r'), coneInd s (polar (1 - h) θ)
        ≤ ∑ s ∈ F, ENNReal.ofReal (6 * C₀ * (c_depth * (I s).len)) := by
          refine Finset.sum_le_sum fun s hs ↦ (hcone_int s hs).trans ?_
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            ((min_le_right _ _).trans (hr_depth s hs)) (by positivity))
      _ = ENNReal.ofReal (6 * C₀ * c_depth * ∑ s ∈ F, (I s).len) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ by have := (I s).len_pos; positivity]
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by ring
      _ ≤ ENNReal.ofReal (slimConeCarlesonConst c c_depth K C₀ * min 1 (2 * r)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 6 * C₀ * c_depth * ∑ s ∈ F, (I s).len ≤
              C₀ * K * (48 * π * c_depth) * (1 / 4) := by
            have := mul_le_mul_of_nonneg_left hpack_all (by positivity : 0 ≤ 6 * C₀ * c_depth)
            linarith
          have h2 : C₀ * K * (48 * π * c_depth) ≤ slimConeCarlesonConst c c_depth K C₀ := by
            unfold slimConeCarlesonConst
            exact mul_le_mul_of_nonneg_left
              ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
          have h3 : C₀ * K * (48 * π * c_depth) * (1 / 4) ≤
              slimConeCarlesonConst c c_depth K C₀ * min 1 (2 * r) :=
            mul_le_mul h2 hmin_ge (by norm_num) hconst_nn
          exact h1.trans h3
  · push Not at hr18
    have hr'_eq : r' = r := min_eq_right (by linarith)
    have hmin_r1 : min r 1 = r := min_eq_left (by linarith)
    have hmin_2r : min 1 (2 * r) = 2 * r := min_eq_right (by linarith)
    rw [hr'_eq, hmin_r1, hmin_2r]
    by_cases hrσ : r < σ₀
    · -- Regime 2: tiny tents (`r < min (1/8) σ₀`), pointwise overlap bound `≤ 24 * K`
      have hpt : ∀ h ∈ Ioo (0 : ℝ) r, ∀ θ ∈ Ioo (θ₀ - 2 * π * r) (θ₀ + 2 * π * r),
          wDom (polar (1 - h) θ) ≤ ENNReal.ofReal (24 * K * C₀ / (c * σ₀)) := by
        intro h hh θ _
        have h1mh_pos : 0 < 1 - h := by linarith [hh.2]
        have h1mh_le1 : 1 - h ≤ 1 := by linarith [hh.1]
        let F_act := F.filter fun s ↦ polar (1 - h) θ ∈ slimConeSet c σ₀ (rStart s) (θs s)
        have hov : (F_act.card : ℝ) ≤ 24 * K :=
          slimCone_overlap_le F I rStart θs hc hσ₀ hK h1mh_pos hI_sub hθ_mem
            (fun s hs ↦ (hr_bounds s hs).1)
            (fun s hs hle ↦ hwide s hs (1 - h) ⟨hle, h1mh_le1⟩) hsparse
            (Finset.filter_subset _ _) fun s hs ↦ (Finset.mem_filter.mp hs).2
        have hsum_act : wDom (polar (1 - h) θ) = ∑ s ∈ F_act, coneInd s (polar (1 - h) θ) := by
          dsimp only [wDom]
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun s hs hnot ↦ ?_
          have hm : polar (1 - h) θ ∉ slimConeSet c σ₀ (rStart s) (θs s) := fun hmem ↦
            hnot (Finset.mem_filter.mpr ⟨hs, hmem⟩)
          exact indicator_of_notMem hm _
        rw [hsum_act]
        calc ∑ s ∈ F_act, coneInd s (polar (1 - h) θ)
            ≤ ∑ _s ∈ F_act, ENNReal.ofReal (C₀ / (c * σ₀)) := by
              refine Finset.sum_le_sum fun s hs ↦ ?_
              dsimp only [coneInd]
              rw [indicator_of_mem (Finset.mem_filter.mp hs).2, norm_polar h1mh_pos.le]
              refine ENNReal.ofReal_le_ofReal ?_
              exact div_le_div_of_nonneg_left hC₀ (by positivity)
                (coneWidth_ge_mul_sigma hc.le hσ₀.le (1 - h))
          _ = ENNReal.ofReal ((F_act.card : ℝ) * (C₀ / (c * σ₀))) := by
              rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          _ ≤ ENNReal.ofReal (24 * K * C₀ / (c * σ₀)) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have := mul_le_mul_of_nonneg_right hov (div_nonneg hC₀ (mul_nonneg hc.le hσ₀.le))
              linarith [show (24 * K) * (C₀ / (c * σ₀)) = 24 * K * C₀ / (c * σ₀) by ring]
      calc ∫⁻ h in Ioo (0 : ℝ) r,
              ∫⁻ θ in Ioo (θ₀ - 2 * π * r) (θ₀ + 2 * π * r), wDom (polar (1 - h) θ)
          ≤ ∫⁻ _h in Ioo (0 : ℝ) r,
              ∫⁻ _θ in Ioo (θ₀ - 2 * π * r) (θ₀ + 2 * π * r),
                ENNReal.ofReal (24 * K * C₀ / (c * σ₀)) :=
            setLIntegral_mono' measurableSet_Ioo fun h hh ↦
              setLIntegral_mono' measurableSet_Ioo fun θ hθ ↦ hpt h hh θ hθ
        _ = ENNReal.ofReal (24 * K * C₀ / (c * σ₀)) * ENNReal.ofReal (4 * π * r) *
              ENNReal.ofReal r := by
            simp only [setLIntegral_const, Real.volume_Ioo, sub_zero]
            have heq : θ₀ + 2 * π * r - (θ₀ - 2 * π * r) = 4 * π * r := by ring
            rw [heq]
        _ = ENNReal.ofReal ((24 * K * C₀ / (c * σ₀)) * (4 * π * r) * r) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (slimConeCarlesonConst c c_depth K C₀ * (2 * r)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hfrac : r / σ₀ ≤ 1 := (div_le_one hσ₀).mpr hrσ.le
            have h1 : (24 * K * C₀ / (c * σ₀)) * (4 * π * r) * r =
                (C₀ * K * (48 * π / c)) * (2 * r) * (r / σ₀) := by
              field_simp [hc.ne', hσ₀.ne']; ring
            have h2 : (C₀ * K * (48 * π / c)) * (2 * r) * (r / σ₀) ≤
                (C₀ * K * (48 * π / c)) * (2 * r) :=
              mul_le_of_le_one_right (by positivity) hfrac
            have h3 : C₀ * K * (48 * π / c) ≤ slimConeCarlesonConst c c_depth K C₀ := by
              unfold slimConeCarlesonConst
              exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
            nlinarith
    · -- Regime 3: intermediate tents (`σ₀ ≤ r < 1/8`), split `F_hit` into `F_small` and `F_large`
      push Not at hrσ
      let F_hit : Finset ι := F.filter fun s ↦
        ∃ h ∈ Ioo (0 : ℝ) r, ∃ θ ∈ Ioo (θ₀ - 2 * π * r) (θ₀ + 2 * π * r),
          polar (1 - h) θ ∈ slimConeSet c σ₀ (rStart s) (θs s)
      have hzero_off : ∀ s ∈ F, s ∉ F_hit →
          ∀ h ∈ Ioo (0 : ℝ) r, ∀ θ ∈ Ioo (θ₀ - 2 * π * r) (θ₀ + 2 * π * r),
            coneInd s (polar (1 - h) θ) = 0 := fun s hs hnot h hh θ hθ ↦
        indicator_of_notMem (fun hmem ↦ hnot (Finset.mem_filter.mpr ⟨hs, h, hh, θ, hθ, hmem⟩)) _
      have hswap : ∫⁻ h in Ioo (0 : ℝ) r,
            ∫⁻ θ in Ioo (θ₀ - 2 * π * r) (θ₀ + 2 * π * r), wDom (polar (1 - h) θ) =
          ∑ s ∈ F_hit, ∫⁻ h in Ioo (0 : ℝ) r,
            ∫⁻ θ in Ioo (θ₀ - 2 * π * r) (θ₀ + 2 * π * r), coneInd s (polar (1 - h) θ) :=
        lintegral_polar_tent_sum_subset F F_hit (Finset.filter_subset _ _)
          coneInd hcone_meas hzero_off
      -- Every `s ∈ F_hit` has `θs s` within `(2π + 1) * r` of `θ₀` mod `2π`
      have hhit_close : ∀ s ∈ F_hit,
          ∃ k : ℤ, |θ₀ + (k : ℝ) * (2 * π) - θs s| ≤ (2 * π + 1) * r := by
        intro s hs
        have hsF := (Finset.mem_filter.mp hs).1
        rcases (Finset.mem_filter.mp hs).2 with ⟨h, hh, θ, hθ, hmem⟩
        have h1mh_pos : 0 < 1 - h := by linarith [hh.2]
        rw [polar_mem_slimConeSet_iff (hr_bounds s hsF).1 h1mh_pos] at hmem
        rcases hmem.2 with ⟨k, hk⟩
        have hwh_le : coneWidth c σ₀ (1 - h) ≤ r := by
          have h1 := coneWidth_le_add hc.le hσ₀.le (1 - h)
          have habs : |1 - (1 - h)| = h := by rw [sub_sub_cancel, abs_of_pos hh.1]
          rw [habs] at h1
          calc coneWidth c σ₀ (1 - h) ≤ c * (h + σ₀) := h1
            _ ≤ (1 / 2) * (r + r) :=
                mul_le_mul hc_le (by linarith [hh.2, hrσ]) (add_nonneg hh.1.le hσ₀.le)
                  (by norm_num)
            _ = r := by ring
        refine ⟨k, ?_⟩
        have htri : |θ₀ + (k : ℝ) * (2 * π) - θs s| ≤
            |θ₀ - θ| + |θ + (k : ℝ) * (2 * π) - θs s| := by
          have := abs_add_le (θ₀ - θ) (θ + (k : ℝ) * (2 * π) - θs s)
          convert this using 2; ring
        have hθ_abs : |θ₀ - θ| ≤ 2 * π * r := abs_le.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
        linarith
      let F_small := F_hit.filter fun s ↦ (I s).len ≤ r
      let F_large := F_hit.filter fun s ↦ r < (I s).len
      have hdisj : Disjoint F_small F_large :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt.mpr h1 h2
      have hunion : F_hit = F_small ∪ F_large := by
        ext s; simp only [F_small, F_large, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hs; rcases le_or_gt (I s).len r with hle | hgt
          · exact Or.inl ⟨hs, hle⟩
          · exact Or.inr ⟨hs, hgt⟩
        · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
      have hd0_lt : (2 * π + 1) * r < π := by nlinarith [Real.pi_gt_three, Real.pi_lt_four]
      -- Bound `F_small` via `sum_len_hit_le`
      have hsmall_len : ∑ s ∈ F_small, (I s).len ≤ 24 * K * ((2 * π + 2) * r) := by
        refine sum_len_hit_le F_small I hK (d₀ := (2 * π + 1) * r) (d_ext := (2 * π + 2) * r)
          (by positivity) hd0_lt (by linarith)
          (fun s hs ↦ hI_sub s (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1)
          (fun s hs ↦ by have := (Finset.mem_filter.mp hs).2; linarith)
          (fun s hs ↦ by
            have hsH := (Finset.mem_filter.mp hs).1
            have hsF := (Finset.mem_filter.mp hsH).1
            have hθI : θs s ∈ (I s).toIcc := by
              have hm := hθ_mem s hsF
              rw [dyadic_toSet_eq] at hm; rw [dyadic_toIcc_eq]; exact ⟨hm.1, hm.2.le⟩
            exact ⟨θs s, hθI, hhit_close s hsH⟩)
          (fun L T hT hTL ↦
            hpack L T (hT.trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))) hTL)
      -- Bound `F_large.card` via `card_sparse_in_Icc_le` on the 3 shifted intervals
      have hlarge_card : (F_large.card : ℝ) ≤ 444 * K := by
        obtain ⟨kr, jr, hkr_lo, hkr_hi, _⟩ :=
          exists_two_dyadic_cover (a := 0) (b := r / 2)
            (by linarith) (by linarith [Real.pi_gt_three])
        have hkr_len_lo : r / 2 ≤ (DyadicInt.mk kr 0).len := by
          have : (DyadicInt.mk kr 0).len = (DyadicInt.mk kr jr).len := by simp [dyadic_len_eq]
          linarith
        have hkr_len_hi : (DyadicInt.mk kr 0).len < r := by
          have : (DyadicInt.mk kr 0).len = (DyadicInt.mk kr jr).len := by simp [dyadic_len_eq]
          linarith
        set θm := θ₀ - (Int.floor (θ₀ / (2 * π)) : ℝ) * (2 * π)
        let Mset : Finset ℤ := {-1, 0, 1}
        let Am : ℤ → ℝ := fun m ↦ θm - (2 * π + 1) * r + (m : ℝ) * (2 * π)
        let Bm : ℤ → ℝ := fun m ↦ θm + (2 * π + 1) * r + (m : ℝ) * (2 * π)
        have hsub_m : F_large ⊆ Mset.biUnion fun m ↦
            F_large.filter (fun s ↦ θs s ∈ Icc (Am m) (Bm m)) := by
          intro s hs
          have hsH := (Finset.mem_filter.mp hs).1
          have hsF := (Finset.mem_filter.mp hsH).1
          have hθs_02 : θs s ∈ Icc (0 : ℝ) (2 * π) :=
            ⟨(hI_sub s hsF (hθ_mem s hsF)).1, (hI_sub s hsF (hθ_mem s hsF)).2.le⟩
          obtain ⟨m, hm, hθm⟩ :=
            exists_shift_mem_Icc_closed hθs_02 (by positivity) hd0_lt (hhit_close s hsH)
          exact Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_filter.mpr ⟨hs, hθm⟩⟩
        have hcard_m : (F_large.card : ℝ) ≤ ∑ m ∈ Mset,
            ((F_large.filter (fun s ↦ θs s ∈ Icc (Am m) (Bm m))).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub_m).trans Finset.card_biUnion_le
        refine hcard_m.trans ?_
        calc ∑ m ∈ Mset, ((F_large.filter (fun s ↦ θs s ∈ Icc (Am m) (Bm m))).card : ℝ)
            ≤ ∑ _m ∈ Mset, ((36 + 1 : ℕ) : ℝ) * (4 * K) := by
              refine Finset.sum_le_sum fun m _ ↦ ?_
              refine card_sparse_in_Icc_le _ I θs (k := kr)
                (fun s hs ↦ by
                  have hgt := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
                  exact dyadic_level_le_of_len_le (hkr_len_hi.trans hgt).le)
                (fun s hs ↦ (Finset.mem_filter.mp hs).2)
                (fun L U hU hUL ↦ hsparse L U
                  (hU.trans ((Finset.filter_subset _ _).trans
                    ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))) hUL)
                (N := 36) ?_
              have hdiff : Bm m - Am m = 2 * (2 * π + 1) * r := by dsimp only [Am, Bm]; ring
              rw [hdiff]
              have h1 : 2 * (2 * π + 1) * r ≤ 18 * r := by nlinarith [Real.pi_lt_four]
              push_cast
              linarith
          _ = 444 * K := by
              have hcardM : Mset.card = 3 := by decide
              simp [Finset.sum_const, hcardM, nsmul_eq_mul]; ring
      -- Combine `F_small` and `F_large`
      rw [hswap, hunion, Finset.sum_union hdisj]
      have hsmall_int : ∑ s ∈ F_small, ∫⁻ h in Ioo (0 : ℝ) r,
            ∫⁻ θ in Ioo (θ₀ - 2 * π * r) (θ₀ + 2 * π * r), coneInd s (polar (1 - h) θ) ≤
          ENNReal.ofReal (C₀ * K * (72 * (2 * π + 2) * c_depth) * (2 * r)) := by
        calc ∑ s ∈ F_small, ∫⁻ h in Ioo (0 : ℝ) r,
                ∫⁻ θ in Ioo (θ₀ - 2 * π * r) (θ₀ + 2 * π * r), coneInd s (polar (1 - h) θ)
            ≤ ∑ s ∈ F_small, ENNReal.ofReal (6 * C₀ * (c_depth * (I s).len)) := by
              refine Finset.sum_le_sum fun s hs ↦ ?_
              have hsF := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1
              have hci := hcone_int s hsF
              rw [hr'_eq, hmin_r1] at hci
              exact hci.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
                ((min_le_right _ _).trans (hr_depth s hsF)) (by positivity)))
          _ = ENNReal.ofReal (6 * C₀ * c_depth * ∑ s ∈ F_small, (I s).len) := by
              rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ by have := (I s).len_pos; positivity]
              congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by ring
          _ ≤ ENNReal.ofReal (C₀ * K * (72 * (2 * π + 2) * c_depth) * (2 * r)) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have := mul_le_mul_of_nonneg_left hsmall_len (by positivity : 0 ≤ 6 * C₀ * c_depth)
              linarith
      have hlarge_int : ∑ s ∈ F_large, ∫⁻ h in Ioo (0 : ℝ) r,
            ∫⁻ θ in Ioo (θ₀ - 2 * π * r) (θ₀ + 2 * π * r), coneInd s (polar (1 - h) θ) ≤
          ENNReal.ofReal (C₀ * K * 1332 * (2 * r)) := by
        calc ∑ s ∈ F_large, ∫⁻ h in Ioo (0 : ℝ) r,
                ∫⁻ θ in Ioo (θ₀ - 2 * π * r) (θ₀ + 2 * π * r), coneInd s (polar (1 - h) θ)
            ≤ ∑ _s ∈ F_large, ENNReal.ofReal (6 * C₀ * r) := by
              refine Finset.sum_le_sum fun s hs ↦ ?_
              have hsF := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1
              have hci := hcone_int s hsF
              rw [hr'_eq, hmin_r1] at hci
              exact hci.trans (ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)))
          _ = ENNReal.ofReal ((F_large.card : ℝ) * (6 * C₀ * r)) := by
              rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          _ ≤ ENNReal.ofReal (C₀ * K * 1332 * (2 * r)) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have := mul_le_mul_of_nonneg_right hlarge_card (by positivity : 0 ≤ 6 * C₀ * r)
              linarith
      calc (∑ s ∈ F_small, ∫⁻ h in Ioo (0 : ℝ) r,
              ∫⁻ θ in Ioo (θ₀ - 2 * π * r) (θ₀ + 2 * π * r), coneInd s (polar (1 - h) θ)) +
            (∑ s ∈ F_large, ∫⁻ h in Ioo (0 : ℝ) r,
              ∫⁻ θ in Ioo (θ₀ - 2 * π * r) (θ₀ + 2 * π * r), coneInd s (polar (1 - h) θ))
          ≤ ENNReal.ofReal (C₀ * K * (72 * (2 * π + 2) * c_depth) * (2 * r)) +
              ENNReal.ofReal (C₀ * K * 1332 * (2 * r)) := add_le_add hsmall_int hlarge_int
        _ = ENNReal.ofReal (C₀ * K * (72 * (2 * π + 2) * c_depth + 1332) * (2 * r)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
        _ ≤ ENNReal.ofReal (slimConeCarlesonConst c c_depth K C₀ * (2 * r)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hle : C₀ * K * (72 * (2 * π + 2) * c_depth + 1332) ≤
                slimConeCarlesonConst c c_depth K C₀ := by
              unfold slimConeCarlesonConst
              exact mul_le_mul_of_nonneg_left
                ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
            exact mul_le_mul_of_nonneg_right hle (by positivity)

end Complex.WickBridge
