module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyIntegral.Basic
public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Dyadic Grid Telescoping and Boundary Cauchy Integral Representation

This module provides the dyadic grid telescoping identity (`Complex.cauchy_eq_grid_boundary_sum`)
representing a bounded holomorphic function $G$ on $E^c$ vanishing at $\infty$ as a Cauchy integral
over the surviving boundary edges separating bad dyadic squares (intersecting $E$) from good
squares.

## Main declarations

- `Complex.gridSq`, `Complex.badCells`, `Complex.mem_badCells_iff`, `Complex.gridSq_diam_le`:
  closed dyadic grid squares and bad-cell selection.
- `Complex.edgeH`, `Complex.edgeV`, `Complex.cauchy_eq_grid_boundary_sum`: oriented dyadic
  boundary edge integrals and the telescoping Cauchy formula.
-/

@[expose] public section

open Set Metric Filter
open scoped Topology

namespace Complex

section RectBoundaryIntegral

private noncomputable def rectInt (f : ℂ → ℂ) (a₁ a₂ b₁ b₂ : ℝ) : ℂ :=
  (∫ x : ℝ in a₁..a₂, f ((x : ℂ) + (b₁ : ℂ) * I)) -
    (∫ x : ℝ in a₁..a₂, f ((x : ℂ) + (b₂ : ℂ) * I)) +
    I * (∫ y : ℝ in b₁..b₂, f ((a₂ : ℂ) + (y : ℂ) * I)) -
    I * (∫ y : ℝ in b₁..b₂, f ((a₁ : ℂ) + (y : ℂ) * I))

private lemma norm_rect_comb_le (x y z w : ℂ) :
    ‖x - y + I * z - I * w‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖w‖ := by
  calc ‖x - y + I * z - I * w‖
      ≤ ‖x - y + I * z‖ + ‖I * w‖ := norm_sub_le _ _
    _ ≤ (‖x - y‖ + ‖I * z‖) + ‖I * w‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖w‖ := by
        simp only [norm_mul, Complex.norm_I, one_mul]
        linarith [norm_sub_le x y]

private lemma rectInt_eq_zero_of_differentiableOn {f : ℂ → ℂ} {a₁ a₂ b₁ b₂ : ℝ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    (hf : DifferentiableOn ℂ f (Set.Icc a₁ a₂ ×ℂ Set.Icc b₁ b₂)) :
    rectInt f a₁ a₂ b₁ b₂ = 0 := by
  simpa only [rectInt, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.add_im, Complex.mul_im, zero_add, smul_eq_mul] using
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ((a₁ : ℂ) + (b₁ : ℂ) * I)
      ((a₂ : ℂ) + (b₂ : ℂ) * I) (by simpa [Set.uIcc_of_le ha, Set.uIcc_of_le hb] using hf)

private lemma rectInt_norm_le {f : ℂ → ℂ} {a₁ a₂ b₁ b₂ Ch Cv : ℝ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    (h1 : ∀ x ∈ Set.uIoc a₁ a₂, ‖f ((x : ℂ) + (b₁ : ℂ) * I)‖ ≤ Ch)
    (h2 : ∀ x ∈ Set.uIoc a₁ a₂, ‖f ((x : ℂ) + (b₂ : ℂ) * I)‖ ≤ Ch)
    (h3 : ∀ y ∈ Set.uIoc b₁ b₂, ‖f ((a₂ : ℂ) + (y : ℂ) * I)‖ ≤ Cv)
    (h4 : ∀ y ∈ Set.uIoc b₁ b₂, ‖f ((a₁ : ℂ) + (y : ℂ) * I)‖ ≤ Cv) :
    ‖rectInt f a₁ a₂ b₁ b₂‖ ≤ 2 * (a₂ - a₁) * Ch + 2 * (b₂ - b₁) * Cv := by
  unfold rectInt
  have hab := abs_of_nonneg (sub_nonneg.mpr ha)
  have hcd := abs_of_nonneg (sub_nonneg.mpr hb)
  linarith [norm_rect_comb_le
    (∫ x in a₁..a₂, f ((x : ℂ) + (b₁ : ℂ) * I))
    (∫ x in a₁..a₂, f ((x : ℂ) + (b₂ : ℂ) * I))
    (∫ y in b₁..b₂, f ((a₂ : ℂ) + (y : ℂ) * I))
    (∫ y in b₁..b₂, f ((a₁ : ℂ) + (y : ℂ) * I)),
    hab ▸ intervalIntegral.norm_integral_le_of_norm_le_const h1,
    hab ▸ intervalIntegral.norm_integral_le_of_norm_le_const h2,
    hcd ▸ intervalIntegral.norm_integral_le_of_norm_le_const h3,
    hcd ▸ intervalIntegral.norm_integral_le_of_norm_le_const h4]

private lemma rectInt_congr_add {f g h : ℂ → ℂ} {S : Set ℂ} {a₁ a₂ b₁ b₂ : ℝ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hbh : ∀ s ∈ ({b₁, b₂} : Set ℝ), ∀ x ∈ Set.Icc a₁ a₂, (x : ℂ) + (s : ℂ) * I ∈ S)
    (hbv : ∀ s ∈ ({a₁, a₂} : Set ℝ), ∀ y ∈ Set.Icc b₁ b₂, (s : ℂ) + (y : ℂ) * I ∈ S)
    (heq : ∀ w ∈ S, h w = f w + g w) :
    rectInt h a₁ a₂ b₁ b₂ = rectInt f a₁ a₂ b₁ b₂ + rectInt g a₁ a₂ b₁ b₂ := by
  have hch : ∀ s ∈ ({b₁, b₂} : Set ℝ),
      (∫ x in a₁..a₂, h ((x : ℂ) + (s : ℂ) * I)) =
        (∫ x in a₁..a₂, f ((x : ℂ) + (s : ℂ) * I)) +
          ∫ x in a₁..a₂, g ((x : ℂ) + (s : ℂ) * I) := fun s hs ↦ by
    have hi : ∀ {F : ℂ → ℂ}, ContinuousOn F S →
        IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) + (s : ℂ) * I)) MeasureTheory.volume a₁ a₂ :=
      fun hF ↦ (hF.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
        (hbh s hs)).intervalIntegrable_of_Icc ha
    rw [← intervalIntegral.integral_add (hi hf) (hi hg)]
    exact intervalIntegral.integral_congr fun x hx ↦ heq _ (hbh s hs x (Set.uIcc_of_le ha ▸ hx))
  have hcv : ∀ s ∈ ({a₁, a₂} : Set ℝ),
      (∫ y in b₁..b₂, h ((s : ℂ) + (y : ℂ) * I)) =
        (∫ y in b₁..b₂, f ((s : ℂ) + (y : ℂ) * I)) +
          ∫ y in b₁..b₂, g ((s : ℂ) + (y : ℂ) * I) := fun s hs ↦ by
    have hi : ∀ {F : ℂ → ℂ}, ContinuousOn F S →
        IntervalIntegrable (fun y : ℝ ↦ F ((s : ℂ) + (y : ℂ) * I)) MeasureTheory.volume b₁ b₂ :=
      fun hF ↦ (hF.comp (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const)).continuousOn
        (hbv s hs)).intervalIntegrable_of_Icc hb
    rw [← intervalIntegral.integral_add (hi hf) (hi hg)]
    exact intervalIntegral.integral_congr fun y hy ↦ heq _ (hbv s hs y (Set.uIcc_of_le hb ▸ hy))
  unfold rectInt
  rw [hch b₁ (Or.inl rfl), hch b₂ (Or.inr rfl), hcv a₂ (Or.inr rfl), hcv a₁ (Or.inl rfl)]
  ring

private lemma rectInt_eq_of_annulus {f : ℂ → ℂ} {A B : ℝ} (hA : 0 < A) (hAB : A < B)
    (hbot : DifferentiableOn ℂ f (Set.Icc (-B) B ×ℂ Set.Icc (-B) (-A)))
    (htop : DifferentiableOn ℂ f (Set.Icc (-B) B ×ℂ Set.Icc A B))
    (hleft : DifferentiableOn ℂ f (Set.Icc (-B) (-A) ×ℂ Set.Icc (-A) A))
    (hright : DifferentiableOn ℂ f (Set.Icc A B ×ℂ Set.Icc (-A) A)) :
    rectInt f (-B) B (-B) B = rectInt f (-A) A (-A) A := by
  have hsplit3 : ∀ {φ : ℝ → ℂ} {a b c d : ℝ},
      IntervalIntegrable φ MeasureTheory.volume a b →
      IntervalIntegrable φ MeasureTheory.volume b c →
      IntervalIntegrable φ MeasureTheory.volume c d →
      (∫ t in a..d, φ t) = (∫ t in a..b, φ t) + (∫ t in b..c, φ t) + ∫ t in c..d, φ t :=
    fun h1 h2 h3 ↦ by
      rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
        ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hsh : ∀ {c₁ c₂ s : ℝ}, s ∈ Set.Icc c₁ c₂ →
      ContinuousOn f (Set.Icc (-B) B ×ℂ Set.Icc c₁ c₂) →
      (∫ x in -B..B, f ((x : ℂ) + (s : ℂ) * I)) =
        (∫ x in -B..-A, f ((x : ℂ) + (s : ℂ) * I)) +
        (∫ x in -A..A, f ((x : ℂ) + (s : ℂ) * I)) +
        ∫ x in A..B, f ((x : ℂ) + (s : ℂ) * I) := fun {_ _ s} hs hc ↦ by
    have hcx : ContinuousOn (fun x : ℝ ↦ f ((x : ℂ) + (s : ℂ) * I)) (Set.Icc (-B) B) :=
      hc.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
        fun _ hx ↦ ⟨by simpa using hx, by simpa using hs⟩
    exact hsplit3
      ((hcx.mono (Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith))
      ((hcx.mono (Set.Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable_of_Icc
        (by linarith))
      ((hcx.mono (Set.Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith))
  have hv : ∀ {a₁ a₂ b₁ b₂ x : ℝ}, b₁ ≤ b₂ → x ∈ Set.Icc a₁ a₂ →
      ContinuousOn f (Set.Icc a₁ a₂ ×ℂ Set.Icc b₁ b₂) →
      IntervalIntegrable (fun y : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) MeasureTheory.volume b₁ b₂ :=
    fun hb hx hc ↦ (hc.comp (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      fun _ hy ↦ ⟨by simpa using hx, by simpa using hy⟩).intervalIntegrable_of_Icc hb
  have hs1 := hsh ⟨by linarith, le_rfl⟩ hbot.continuousOn
  have hs2 := hsh ⟨le_rfl, by linarith⟩ htop.continuousOn
  have hs3 := hsplit3 (hv (by linarith) ⟨by linarith, le_rfl⟩ hbot.continuousOn)
    (hv (by linarith) ⟨by linarith, le_rfl⟩ hright.continuousOn)
    (hv (by linarith) ⟨by linarith, le_rfl⟩ htop.continuousOn)
  have hs4 := hsplit3 (hv (by linarith) ⟨le_rfl, by linarith⟩ hbot.continuousOn)
    (hv (by linarith) ⟨le_rfl, by linarith⟩ hleft.continuousOn)
    (hv (by linarith) ⟨le_rfl, by linarith⟩ htop.continuousOn)
  refine sub_eq_zero.mp (Eq.trans
    (by simp only [rectInt]; rw [hs1, hs2, hs3, hs4]; ring)
    (show rectInt f (-B) B (-B) (-A) + rectInt f (-B) B A B +
        rectInt f (-B) (-A) (-A) A + rectInt f A B (-A) A = 0 by
      rw [rectInt_eq_zero_of_differentiableOn (by linarith) (by linarith) hbot,
        rectInt_eq_zero_of_differentiableOn (by linarith) (by linarith) htop,
        rectInt_eq_zero_of_differentiableOn (by linarith) (by linarith) hleft,
        rectInt_eq_zero_of_differentiableOn (by linarith) (by linarith) hright]
      ring))

private lemma rectInt_inv {B : ℝ} (hB : 1 < B) :
    rectInt (fun w : ℂ ↦ w⁻¹) (-B) B (-B) B = 2 * Real.pi * I := by
  have hinv : DifferentiableOn ℂ (fun w : ℂ ↦ w⁻¹) {0}ᶜ :=
    fun _ hw ↦ (differentiableAt_inv hw).differentiableWithinAt
  rw [rectInt_eq_of_annulus zero_lt_one hB
    (hinv.mono fun w hw h0 ↦ by have := hw.2.2; rw [h0] at this; norm_num at this)
    (hinv.mono fun w hw h0 ↦ by have := hw.2.1; rw [h0] at this; norm_num at this)
    (hinv.mono fun w hw h0 ↦ by have := hw.1.2; rw [h0] at this; norm_num at this)
    (hinv.mono fun w hw h0 ↦ by have := hw.1.1; rw [h0] at this; norm_num at this)]
  have hne : ∀ (s x : ℝ), s ≠ 0 → (x : ℂ) + (s : ℂ) * I ≠ 0 := fun s x hs h0 ↦
    hs (by simpa using congrArg Complex.im h0)
  have hint : ∀ s : ℝ, s ≠ 0 →
      IntervalIntegrable (fun x : ℝ ↦ ((x : ℂ) + (s : ℂ) * I)⁻¹) MeasureTheory.volume (-1) 1 :=
    fun s hs ↦ ((Complex.continuous_ofReal.add continuous_const).inv₀
      (hne s · hs)).intervalIntegrable _ _
  have hhoriz : (∫ x in (-1 : ℝ)..1, ((x : ℂ) + ((-1 : ℝ) : ℂ) * I)⁻¹) -
      (∫ x in (-1 : ℝ)..1, ((x : ℂ) + ((1 : ℝ) : ℂ) * I)⁻¹) = Real.pi * I := by
    rw [← intervalIntegral.integral_sub (hint (-1) (by norm_num)) (hint 1 one_ne_zero),
      show (∫ x in (-1 : ℝ)..1,
          (((x : ℂ) + ((-1 : ℝ) : ℂ) * I)⁻¹ - ((x : ℂ) + ((1 : ℝ) : ℂ) * I)⁻¹)) =
          (2 * I) * ∫ x in (-1 : ℝ)..1, (((1 + x ^ 2)⁻¹ : ℝ) : ℂ) by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        have h3 : (1 : ℂ) + (x : ℂ) ^ 2 ≠ 0 := by
          exact_mod_cast (by positivity : (0 : ℝ) < 1 + x ^ 2).ne'
        rw [inv_sub_inv (hne (-1) x (by norm_num)) (hne 1 x one_ne_zero),
          show ((x : ℂ) + ((-1 : ℝ) : ℂ) * I) * ((x : ℂ) + ((1 : ℝ) : ℂ) * I) = 1 + (x : ℂ) ^ 2 by
            push_cast; linear_combination -Complex.I_sq]
        push_cast; field_simp [h3]; ring,
      intervalIntegral.integral_ofReal,
      show (∫ x : ℝ in (-1 : ℝ)..1, (1 + x ^ 2)⁻¹) = Real.pi / 2 by
        have h := integral_inv_one_add_sq (a := (-1 : ℝ)) (b := 1)
        rw [Real.arctan_one, Real.arctan_neg, Real.arctan_one] at h; linarith]
    push_cast; ring
  have hrot : ∀ (s : ℝ), I * (∫ y in (-1 : ℝ)..1, ((s : ℂ) + (y : ℂ) * I)⁻¹) =
      ∫ y in (-1 : ℝ)..1, ((y : ℂ) + ((-s : ℝ) : ℂ) * I)⁻¹ := fun s ↦ by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [show (s : ℂ) + (y : ℂ) * I = ((y : ℂ) + ((-s : ℝ) : ℂ) * I) * I by
        rw [Complex.ofReal_neg]; linear_combination (s : ℂ) * Complex.I_sq,
      mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ Complex.I_ne_zero, one_mul]
  unfold rectInt
  rw [hrot 1, hrot (-1), neg_neg]
  linear_combination 2 * hhoriz

private lemma rectInt_dslope_tendsto {E : Set ℂ} (hE_comp : IsCompact E)
    {G : ℂ → ℂ} (hG : IsBoundedHolomorphicOn Eᶜ G) (hG0 : Tendsto G (cocompact ℂ) (𝓝 0))
    {w : ℂ} (hw : w ∈ Eᶜ) :
    Tendsto (fun B : ℝ ↦ rectInt (dslope G w) (-B) B (-B) B) atTop
      (𝓝 (-(G w * (2 * Real.pi * I)))) := by
  have hH_diff : DifferentiableOn ℂ (dslope G w) Eᶜ :=
    (differentiableOn_dslope (hE_comp.isClosed.isOpen_compl.mem_nhds hw)).mpr hG.differentiableOn
  obtain ⟨R_E, hRE⟩ := hE_comp.isBounded.subset_closedBall 0
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases mem_cocompact.mp (Metric.tendsto_nhds.mp hG0 (ε / 32) (by positivity)) with
    ⟨K, hKc, hKsub⟩
  rcases hKc.isBounded.subset_closedBall 0 with ⟨R_K, hRK⟩
  let B₀ : ℝ := max (max R_E 1 + 1)
    (max (max R_K 0 + 1) (max (2 * ‖w‖ + 2) (32 * ‖G w * w‖ / ε + 1)))
  filter_upwards [Filter.Ioi_mem_atTop B₀] with B hB
  have hB1 : max R_E 1 + 1 < B := lt_of_le_of_lt (le_max_left _ _) hB
  have hB2 : max R_K 0 + 1 < B :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hB
  have hB3 : 2 * ‖w‖ + 2 < B :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_max_right _ _)) hB
  have hB4 : 32 * ‖G w * w‖ / ε + 1 < B :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_max_right _ _)) hB
  have hB_gt1 : 1 < B := by linarith [le_max_right R_E 1]
  have hB_pos : 0 < B := zero_lt_one.trans hB_gt1
  have hS_sub : ∀ ζ : ℂ, B ≤ ‖ζ‖ → ζ ∈ Eᶜ ∧ ζ ≠ 0 := fun ζ hζ ↦
    ⟨fun hζE ↦ by
      have hle := Metric.mem_closedBall.mp (hRE hζE)
      rw [dist_zero_right] at hle
      linarith [le_max_left R_E 1],
    fun h0 ↦ by rw [h0, norm_zero] at hζ; linarith⟩
  have hnorm_side : ∀ ζ : ℂ, B ≤ ‖ζ‖ →
      ‖dslope G w ζ + G w * ζ⁻¹‖ ≤ ε / (16 * B) + 2 * ‖G w * w‖ / B ^ 2 := fun ζ hζ ↦ by
    have hζw_norm : B / 2 ≤ ‖ζ - w‖ := by linarith [norm_le_norm_sub_add ζ w]
    have hζw : ζ - w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hζw_norm; linarith
    have hGζ : ‖G ζ‖ < ε / 32 := by
      simpa [dist_zero_right] using hKsub fun hm ↦ by
        have hle := Metric.mem_closedBall.mp (hRK hm)
        rw [dist_zero_right] at hle
        linarith [le_max_left R_K 0]
    rw [show dslope G w ζ + G w * ζ⁻¹ = G ζ / (ζ - w) - G w * w / (ζ * (ζ - w)) by
      rw [dslope_of_ne _ (sub_ne_zero.mp hζw), slope_def_field]
      field_simp [(hS_sub ζ hζ).2, hζw]; ring]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_div]
      exact (div_le_div₀ (by positivity) hGζ.le (by positivity) hζw_norm).trans_eq
        (by field_simp [hB_pos.ne']; ring)
    · rw [norm_div, norm_mul ζ (ζ - w)]
      exact (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        (mul_le_mul hζ hζw_norm (by positivity) (by positivity))).trans_eq
        (by field_simp [hB_pos.ne'])
  have habs_B : ∀ s ∈ ({-B, B} : Set ℝ), |s| = B := fun s hs ↦
    hs.elim (fun h ↦ by rw [h, abs_neg, abs_of_pos hB_pos]) (fun h ↦ by rw [h, abs_of_pos hB_pos])
  have hbh_B : ∀ s ∈ ({-B, B} : Set ℝ), ∀ x : ℝ, B ≤ ‖(x : ℂ) + (s : ℂ) * I‖ := fun s hs x ↦ by
    simpa [habs_B s hs] using Complex.abs_im_le_norm ((x : ℂ) + (s : ℂ) * I)
  have hbv_B : ∀ s ∈ ({-B, B} : Set ℝ), ∀ y : ℝ, B ≤ ‖(s : ℂ) + (y : ℂ) * I‖ := fun s hs y ↦ by
    simpa [habs_B s hs] using Complex.abs_re_le_norm ((s : ℂ) + (y : ℂ) * I)
  rw [dist_eq_norm, sub_neg_eq_add, show rectInt (dslope G w) (-B) B (-B) B +
      G w * (2 * Real.pi * I) =
      rectInt (fun ζ ↦ dslope G w ζ + G w * ζ⁻¹) (-B) B (-B) B by
    rw [← rectInt_inv hB_gt1, show G w * rectInt (fun ζ : ℂ ↦ ζ⁻¹) (-B) B (-B) B =
        rectInt (fun ζ : ℂ ↦ G w * ζ⁻¹) (-B) B (-B) B by
      unfold rectInt; simp only [intervalIntegral.integral_const_mul]; ring]
    exact (rectInt_congr_add (S := {ζ : ℂ | B ≤ ‖ζ‖}) (by linarith) (by linarith)
      (hH_diff.continuousOn.mono fun ζ hζ ↦ (hS_sub ζ hζ).1)
      (continuousOn_const.mul (continuousOn_inv₀.mono fun ζ hζ ↦ (hS_sub ζ hζ).2))
      (fun s hs x _ ↦ hbh_B s hs x) (fun s hs y _ ↦ hbv_B s hs y) fun _ _ ↦ rfl).symm]
  have hbd := rectInt_norm_le (f := fun ζ ↦ dslope G w ζ + G w * ζ⁻¹)
    (by linarith : -B ≤ B) (by linarith : -B ≤ B)
    (fun x _ ↦ hnorm_side _ (hbh_B (-B) (Or.inl rfl) x))
    (fun x _ ↦ hnorm_side _ (hbh_B B (Or.inr rfl) x))
    (fun y _ ↦ hnorm_side _ (hbv_B B (Or.inr rfl) y))
    (fun y _ ↦ hnorm_side _ (hbv_B (-B) (Or.inl rfl) y))
  rw [show 2 * (B - -B) * (ε / (16 * B) + 2 * ‖G w * w‖ / B ^ 2) +
    2 * (B - -B) * (ε / (16 * B) + 2 * ‖G w * w‖ / B ^ 2) =
    ε / 2 + 16 * ‖G w * w‖ / B by field_simp [hB_pos.ne']; ring] at hbd
  have hrem : 16 * ‖G w * w‖ / B < ε / 2 := by
    rw [div_lt_iff₀ hB_pos]
    linarith [(div_lt_iff₀ hε).mp (by linarith : 32 * ‖G w * w‖ / ε < B)]
  linarith

end RectBoundaryIntegral

section DyadicGridTelescoping

/-- Closed dyadic grid square `[iδ, (i+1)δ] × [jδ, (j+1)δ]` in `ℂ`. -/
def gridSq (δ : ℝ) (i j : ℤ) : Set ℂ :=
  Set.Icc ((i : ℝ) * δ) (((i + 1 : ℤ) : ℝ) * δ) ×ℂ Set.Icc ((j : ℝ) * δ) (((j + 1 : ℤ) : ℝ) * δ)

/-- Definitional unfolding of `Complex.gridSq`. -/
lemma gridSq_def (δ : ℝ) (i j : ℤ) :
    gridSq δ i j =
      Set.Icc ((i : ℝ) * δ) (((i + 1 : ℤ) : ℝ) * δ) ×ℂ
        Set.Icc ((j : ℝ) * δ) (((j + 1 : ℤ) : ℝ) * δ) := rfl

/-- Membership characterization for `Complex.gridSq`. -/
@[simp, grind =]
lemma mem_gridSq_iff {δ : ℝ} {i j : ℤ} {z : ℂ} :
    z ∈ gridSq δ i j ↔
      ((i : ℝ) * δ ≤ z.re ∧ z.re ≤ ((i + 1 : ℤ) : ℝ) * δ) ∧
      ((j : ℝ) * δ ≤ z.im ∧ z.im ≤ ((j + 1 : ℤ) : ℝ) * δ) := Iff.rfl

/-- Finset `[-N, N) × [-N, N)` of integer grid indices. -/
def dyadicGridBox (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Ico (-(N : ℤ)) (N : ℤ)

/-- Definitional unfolding of `Complex.dyadicGridBox`. -/
lemma dyadicGridBox_def (N : ℕ) :
    dyadicGridBox N = Finset.Ico (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Ico (-(N : ℤ)) (N : ℤ) := rfl

/-- Membership characterization for `Complex.dyadicGridBox`. -/
@[simp, grind =]
lemma mem_dyadicGridBox_iff {N : ℕ} {p : ℤ × ℤ} :
    p ∈ dyadicGridBox N ↔
      (-(N : ℤ) ≤ p.1 ∧ p.1 < (N : ℤ)) ∧ (-(N : ℤ) ≤ p.2 ∧ p.2 < (N : ℤ)) := by
  simp [dyadicGridBox]

/-- Oriented horizontal boundary integral along the bottom edge of `gridSq δ i j`. -/
noncomputable def edgeH (f : ℂ → ℂ) (δ : ℝ) (i j : ℤ) : ℂ :=
  ∫ x : ℝ in ((i : ℝ) * δ)..(((i + 1 : ℤ) : ℝ) * δ), f ((x : ℂ) + (((j : ℝ) * δ : ℝ) : ℂ) * I)

/-- Definitional unfolding of `Complex.edgeH`. -/
lemma edgeH_def (f : ℂ → ℂ) (δ : ℝ) (i j : ℤ) :
    edgeH f δ i j =
      ∫ x : ℝ in ((i : ℝ) * δ)..(((i + 1 : ℤ) : ℝ) * δ),
        f ((x : ℂ) + (((j : ℝ) * δ : ℝ) : ℂ) * I) := rfl

/-- Oriented vertical boundary integral (`i` times integral) along the left edge of
`gridSq δ i j`. -/
noncomputable def edgeV (f : ℂ → ℂ) (δ : ℝ) (i j : ℤ) : ℂ :=
  I * ∫ y : ℝ in ((j : ℝ) * δ)..(((j + 1 : ℤ) : ℝ) * δ),
    f ((((i : ℝ) * δ : ℝ) : ℂ) + (y : ℂ) * I)

/-- Definitional unfolding of `Complex.edgeV`. -/
lemma edgeV_def (f : ℂ → ℂ) (δ : ℝ) (i j : ℤ) :
    edgeV f δ i j =
      I * ∫ y : ℝ in ((j : ℝ) * δ)..(((j + 1 : ℤ) : ℝ) * δ),
        f ((((i : ℝ) * δ : ℝ) : ℂ) + (y : ℂ) * I) := rfl

private noncomputable def cellInt (f : ℂ → ℂ) (δ : ℝ) (i j : ℤ) : ℂ :=
  rectInt f ((i : ℝ) * δ) (((i + 1 : ℤ) : ℝ) * δ) ((j : ℝ) * δ) (((j + 1 : ℤ) : ℝ) * δ)

private lemma cellInt_eq (f : ℂ → ℂ) (δ : ℝ) (i j : ℤ) :
    cellInt f δ i j =
      edgeH f δ i j - edgeH f δ i (j + 1) + edgeV f δ (i + 1) j - edgeV f δ i j := rfl

private lemma finset_sum_sub_shift_eq {α : Type*} [DecidableEq α] {G : Type*} [AddCommGroup G]
    (S : Finset α) (σ : α → α) (hσ : Function.Injective σ) (h : α → G) :
    (∑ p ∈ S, (h p - h (σ p))) =
      (∑ p ∈ S \ S.image σ, h p) - ∑ p ∈ S.image σ \ S, h p := by
  rw [Finset.sum_sub_distrib, ← Finset.sum_image (fun a _ b _ hab ↦ hσ hab)]
  have hs1 : ∑ p ∈ S, h p = (∑ p ∈ S \ S.image σ, h p) + ∑ p ∈ S ∩ S.image σ, h p := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  have hs2 : ∑ p ∈ S.image σ, h p =
      (∑ p ∈ S.image σ \ S, h p) + ∑ p ∈ S ∩ S.image σ, h p := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter _ _),
      Finset.sdiff_union_inter]
  rw [hs1, hs2]
  abel

private lemma sum_bad_h_telescope (B : Finset (ℤ × ℤ)) (h : ℤ × ℤ → ℂ) :
    (∑ p ∈ B, (h p - h (p.1, p.2 + 1))) =
      (∑ p ∈ B.filter (fun p ↦ (p.1, p.2 - 1) ∉ B), h p) -
        ∑ p ∈ B.filter (fun p ↦ (p.1, p.2 + 1) ∉ B), h (p.1, p.2 + 1) := by
  let σ : ℤ × ℤ → ℤ × ℤ := fun p ↦ (p.1, p.2 + 1)
  have hσ : Function.Injective σ := fun p q hpq ↦ by
    rcases p with ⟨i₁, j₁⟩; rcases q with ⟨i₂, j₂⟩
    simp only [σ, Prod.mk.injEq] at hpq
    exact Prod.ext hpq.1 (by omega)
  rw [finset_sum_sub_shift_eq B σ hσ h]
  congr 1
  · congr 1
    ext ⟨i, j⟩
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, σ, not_exists, not_and]
    constructor
    · rintro ⟨hij, hnot⟩
      exact ⟨hij, fun hmem ↦ hnot (i, j - 1) hmem (Prod.ext rfl (by omega))⟩
    · rintro ⟨hij, hnot⟩
      exact ⟨hij, fun ⟨a, b⟩ hab heq ↦ hnot (by
        rcases Prod.mk.inj heq with ⟨rfl, hb⟩
        have hb' : b = j - 1 := by omega
        subst hb'; exact hab)⟩
  · rw [← Finset.sum_image (f := h) (g := σ) (fun a _ b _ hab ↦ hσ hab)]
    congr 1
    ext ⟨i, j⟩
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, σ]
    constructor
    · rintro ⟨⟨⟨a, b⟩, hab, heq⟩, hnot⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨(a, b), ⟨hab, hnot⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨hab, hnot⟩, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨⟨(a, b), hab, rfl⟩, hnot⟩

private lemma sum_bad_v_telescope (B : Finset (ℤ × ℤ)) (v : ℤ × ℤ → ℂ) :
    (∑ p ∈ B, (v (p.1 + 1, p.2) - v p)) =
      (∑ p ∈ B.filter (fun p ↦ (p.1 + 1, p.2) ∉ B), v (p.1 + 1, p.2)) -
        ∑ p ∈ B.filter (fun p ↦ (p.1 - 1, p.2) ∉ B), v p := by
  let σ : ℤ × ℤ → ℤ × ℤ := fun p ↦ (p.1 + 1, p.2)
  have hσ : Function.Injective σ := fun p q hpq ↦ by
    rcases p with ⟨i₁, j₁⟩; rcases q with ⟨i₂, j₂⟩
    simp only [σ, Prod.mk.injEq] at hpq
    exact Prod.ext (by omega) hpq.2
  have hneg : (∑ p ∈ B, (v (p.1 + 1, p.2) - v p)) = -(∑ p ∈ B, (v p - v (σ p))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hneg, finset_sum_sub_shift_eq B σ hσ v, neg_sub]
  congr 1
  · rw [← Finset.sum_image (f := v) (g := σ) (fun a _ b _ hab ↦ hσ hab)]
    congr 1
    ext ⟨i, j⟩
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, σ]
    constructor
    · rintro ⟨⟨⟨a, b⟩, hab, heq⟩, hnot⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨(a, b), ⟨hab, hnot⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨hab, hnot⟩, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨⟨(a, b), hab, rfl⟩, hnot⟩
  · congr 1
    ext ⟨i, j⟩
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, σ, not_exists, not_and]
    constructor
    · rintro ⟨hij, hnot⟩
      exact ⟨hij, fun hmem ↦ hnot (i - 1, j) hmem (Prod.ext (by omega) rfl)⟩
    · rintro ⟨hij, hnot⟩
      exact ⟨hij, fun ⟨a, b⟩ hab heq ↦ hnot (by
        rcases Prod.mk.inj heq with ⟨ha, rfl⟩
        have ha' : a = i - 1 := by omega
        subst ha'; exact hab)⟩

private lemma sum_sdiff_h_telescope {N : ℕ} (hN : 1 ≤ N) {B : Finset (ℤ × ℤ)}
    (hB : B ⊆ dyadicGridBox (N - 1)) (h : ℤ × ℤ → ℂ) :
    (∑ p ∈ dyadicGridBox N \ B, (h p - h (p.1, p.2 + 1))) =
      (∑ i ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), h (i, -(N : ℤ))) -
      (∑ i ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), h (i, (N : ℤ))) +
      (∑ p ∈ B.filter (fun p ↦ (p.1, p.2 + 1) ∉ B), h (p.1, p.2 + 1)) -
      ∑ p ∈ B.filter (fun p ↦ (p.1, p.2 - 1) ∉ B), h p := by
  let S := dyadicGridBox N \ B
  let σ : ℤ × ℤ → ℤ × ℤ := fun p ↦ (p.1, p.2 + 1)
  have hσ : Function.Injective σ := fun p q hpq ↦ by
    rcases p with ⟨i₁, j₁⟩; rcases q with ⟨i₂, j₂⟩
    simp only [σ, Prod.mk.injEq] at hpq
    exact Prod.ext hpq.1 (by omega)
  have hB_int : ∀ p ∈ B, -(N : ℤ) + 1 ≤ p.1 ∧ p.1 < (N : ℤ) - 1 ∧
      -(N : ℤ) + 1 ≤ p.2 ∧ p.2 < (N : ℤ) - 1 := fun p hp ↦ by
    have hmem := hB hp
    simp only [dyadicGridBox, Finset.mem_product, Finset.mem_Ico] at hmem
    omega
  rw [finset_sum_sub_shift_eq S σ hσ h]
  have h1 : S \ S.image σ =
      (Finset.Ico (-(N : ℤ)) (N : ℤ)).image (fun i ↦ (i, -(N : ℤ))) ∪
        (B.filter (fun p ↦ (p.1, p.2 + 1) ∉ B)).image σ := by
    ext ⟨i, j⟩
    simp only [S, σ, dyadicGridBox, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, not_exists, not_and]
    constructor
    · rintro ⟨⟨⟨hi, hj⟩, hijB⟩, hnot⟩
      by_cases hj0 : j = -(N : ℤ)
      · left; exact ⟨i, hi, Prod.ext rfl hj0.symm⟩
      · right
        have hprev_box : (-(N : ℤ) ≤ i ∧ i < (N : ℤ)) ∧ -(N : ℤ) ≤ j - 1 ∧ j - 1 < (N : ℤ) :=
          ⟨hi, by omega, by omega⟩
        have hprevB : (i, j - 1) ∈ B := by
          by_contra hnb
          exact hnot (i, j - 1) ⟨hprev_box, hnb⟩ (Prod.ext rfl (by omega))
        exact ⟨(i, j - 1), ⟨hprevB, by simpa [sub_add_cancel] using hijB⟩, Prod.ext rfl (by omega)⟩
    · rintro (⟨a, ha, heq⟩ | ⟨⟨a, b⟩, ⟨habB, hnot⟩, heq⟩)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        refine ⟨⟨⟨ha, by omega, by omega⟩, fun hmem ↦ ?_⟩, fun ⟨c, d⟩ hcd hcd_eq ↦ ?_⟩
        · have := hB_int _ hmem; omega
        · rcases Prod.mk.inj hcd_eq with ⟨_, hd⟩; omega
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        have hab := hB_int _ habB
        refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hnot⟩,
          fun ⟨c, d⟩ hcd hcd_eq ↦ ?_⟩
        rcases Prod.mk.inj hcd_eq with ⟨rfl, hd⟩
        have hd' : d = b := by omega
        subst hd'
        exact hcd.2 habB
  have hd1 : Disjoint ((Finset.Ico (-(N : ℤ)) (N : ℤ)).image (fun i ↦ (i, -(N : ℤ))))
      ((B.filter (fun p ↦ (p.1, p.2 + 1) ∉ B)).image σ) := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ hL hR
    simp only [Finset.mem_image, Finset.mem_filter, σ] at hL hR
    rcases hL with ⟨a, _, heqL⟩
    rcases Prod.mk.inj heqL with ⟨rfl, rfl⟩
    rcases hR with ⟨⟨c, d⟩, ⟨hcdB, _⟩, heqR⟩
    rcases Prod.mk.inj heqR with ⟨_, hd⟩
    have := hB_int _ hcdB
    omega
  have h2 : S.image σ \ S =
      (Finset.Ico (-(N : ℤ)) (N : ℤ)).image (fun i ↦ (i, (N : ℤ))) ∪
        B.filter (fun p ↦ (p.1, p.2 - 1) ∉ B) := by
    ext ⟨i, j⟩
    simp only [S, σ, dyadicGridBox, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨⟨a, b⟩, ⟨⟨ha, hb⟩, habB⟩, heq⟩, hnot⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      by_cases hbN : b + 1 = (N : ℤ)
      · left; exact ⟨a, ha, Prod.ext rfl hbN.symm⟩
      · right
        have hmemB : (a, b + 1) ∈ B := by
          by_contra hnb
          exact hnot ⟨⟨ha, by omega, by omega⟩, hnb⟩
        exact ⟨hmemB, by simpa [add_sub_cancel_right] using habB⟩
    · rintro (⟨a, ha, heq⟩ | ⟨hijB, hnot⟩)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        refine ⟨⟨(a, (N : ℤ) - 1), ⟨⟨ha, by omega, by omega⟩, fun hmem ↦ ?_⟩,
          Prod.ext rfl (by omega)⟩, fun hmem ↦ by omega⟩
        have := hB_int _ hmem; omega
      · have hij := hB_int _ hijB
        exact ⟨⟨(i, j - 1), ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hnot⟩,
          Prod.ext rfl (by omega)⟩, fun hmem ↦ hmem.2 hijB⟩
  have hd2 : Disjoint ((Finset.Ico (-(N : ℤ)) (N : ℤ)).image (fun i ↦ (i, (N : ℤ))))
      (B.filter (fun p ↦ (p.1, p.2 - 1) ∉ B)) := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ hL hR
    simp only [Finset.mem_image, Finset.mem_filter] at hL hR
    rcases hL with ⟨a, _, heqL⟩
    rcases Prod.mk.inj heqL with ⟨rfl, rfl⟩
    have := hB_int _ hR.1
    omega
  rw [h1, Finset.sum_union hd1, h2, Finset.sum_union hd2,
    Finset.sum_image (fun a _ b _ hab ↦ by simpa using hab),
    Finset.sum_image (fun a _ b _ hab ↦ hσ hab),
    Finset.sum_image (fun a _ b _ hab ↦ by simpa using hab)]
  ring

private lemma sum_sdiff_v_telescope {N : ℕ} (hN : 1 ≤ N) {B : Finset (ℤ × ℤ)}
    (hB : B ⊆ dyadicGridBox (N - 1)) (v : ℤ × ℤ → ℂ) :
    (∑ p ∈ dyadicGridBox N \ B, (v (p.1 + 1, p.2) - v p)) =
      (∑ j ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), v ((N : ℤ), j)) -
      (∑ j ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), v (-(N : ℤ), j)) +
      (∑ p ∈ B.filter (fun p ↦ (p.1 - 1, p.2) ∉ B), v p) -
      ∑ p ∈ B.filter (fun p ↦ (p.1 + 1, p.2) ∉ B), v (p.1 + 1, p.2) := by
  let S := dyadicGridBox N \ B
  let σ : ℤ × ℤ → ℤ × ℤ := fun p ↦ (p.1 + 1, p.2)
  have hσ : Function.Injective σ := fun p q hpq ↦ by
    rcases p with ⟨i₁, j₁⟩; rcases q with ⟨i₂, j₂⟩
    simp only [σ, Prod.mk.injEq] at hpq
    exact Prod.ext (by omega) hpq.2
  have hB_int : ∀ p ∈ B, -(N : ℤ) + 1 ≤ p.1 ∧ p.1 < (N : ℤ) - 1 ∧
      -(N : ℤ) + 1 ≤ p.2 ∧ p.2 < (N : ℤ) - 1 := fun p hp ↦ by
    have hmem := hB hp
    simp only [dyadicGridBox, Finset.mem_product, Finset.mem_Ico] at hmem
    omega
  have hneg : (∑ p ∈ S, (v (p.1 + 1, p.2) - v p)) = -(∑ p ∈ S, (v p - v (σ p))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hneg, finset_sum_sub_shift_eq S σ hσ v, neg_sub]
  have h1 : S \ S.image σ =
      (Finset.Ico (-(N : ℤ)) (N : ℤ)).image (fun j ↦ (-(N : ℤ), j)) ∪
        (B.filter (fun p ↦ (p.1 + 1, p.2) ∉ B)).image σ := by
    ext ⟨i, j⟩
    simp only [S, σ, dyadicGridBox, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, not_exists, not_and]
    constructor
    · rintro ⟨⟨⟨hi, hj⟩, hijB⟩, hnot⟩
      by_cases hi0 : i = -(N : ℤ)
      · left; exact ⟨j, hj, Prod.ext hi0.symm rfl⟩
      · right
        have hprev_box : (-(N : ℤ) ≤ i - 1 ∧ i - 1 < (N : ℤ)) ∧ -(N : ℤ) ≤ j ∧ j < (N : ℤ) :=
          ⟨⟨by omega, by omega⟩, hj⟩
        have hprevB : (i - 1, j) ∈ B := by
          by_contra hnb
          exact hnot (i - 1, j) ⟨hprev_box, hnb⟩ (Prod.ext (by omega) rfl)
        exact ⟨(i - 1, j), ⟨hprevB, by simpa [sub_add_cancel] using hijB⟩, Prod.ext (by omega) rfl⟩
    · rintro (⟨b, hb, heq⟩ | ⟨⟨a, b⟩, ⟨habB, hnot⟩, heq⟩)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        refine ⟨⟨⟨⟨by omega, by omega⟩, hb⟩, fun hmem ↦ ?_⟩, fun ⟨c, d⟩ hcd hcd_eq ↦ ?_⟩
        · have := hB_int _ hmem; omega
        · rcases Prod.mk.inj hcd_eq with ⟨hc, _⟩; omega
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        have hab := hB_int _ habB
        refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hnot⟩,
          fun ⟨c, d⟩ hcd hcd_eq ↦ ?_⟩
        rcases Prod.mk.inj hcd_eq with ⟨hc, rfl⟩
        have hc' : c = a := by omega
        subst hc'
        exact hcd.2 habB
  have hd1 : Disjoint ((Finset.Ico (-(N : ℤ)) (N : ℤ)).image (fun j ↦ (-(N : ℤ), j)))
      ((B.filter (fun p ↦ (p.1 + 1, p.2) ∉ B)).image σ) := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ hL hR
    simp only [Finset.mem_image, Finset.mem_filter, σ] at hL hR
    rcases hL with ⟨b, _, heqL⟩
    rcases Prod.mk.inj heqL with ⟨rfl, rfl⟩
    rcases hR with ⟨⟨c, d⟩, ⟨hcdB, _⟩, heqR⟩
    rcases Prod.mk.inj heqR with ⟨hc, _⟩
    have := hB_int _ hcdB
    omega
  have h2 : S.image σ \ S =
      (Finset.Ico (-(N : ℤ)) (N : ℤ)).image (fun j ↦ ((N : ℤ), j)) ∪
        B.filter (fun p ↦ (p.1 - 1, p.2) ∉ B) := by
    ext ⟨i, j⟩
    simp only [S, σ, dyadicGridBox, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨⟨a, b⟩, ⟨⟨ha, hb⟩, habB⟩, heq⟩, hnot⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      by_cases haN : a + 1 = (N : ℤ)
      · left; exact ⟨b, hb, Prod.ext haN.symm rfl⟩
      · right
        have hmemB : (a + 1, b) ∈ B := by
          by_contra hnb
          exact hnot ⟨⟨⟨by omega, by omega⟩, hb⟩, hnb⟩
        exact ⟨hmemB, by simpa [add_sub_cancel_right] using habB⟩
    · rintro (⟨b, hb, heq⟩ | ⟨hijB, hnot⟩)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        refine ⟨⟨((N : ℤ) - 1, b), ⟨⟨⟨by omega, by omega⟩, hb⟩, fun hmem ↦ ?_⟩,
          Prod.ext (by omega) rfl⟩, fun hmem ↦ by omega⟩
        have := hB_int _ hmem; omega
      · have hij := hB_int _ hijB
        exact ⟨⟨(i - 1, j), ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hnot⟩,
          Prod.ext (by omega) rfl⟩, fun hmem ↦ hmem.2 hijB⟩
  have hd2 : Disjoint ((Finset.Ico (-(N : ℤ)) (N : ℤ)).image (fun j ↦ ((N : ℤ), j)))
      (B.filter (fun p ↦ (p.1 - 1, p.2) ∉ B)) := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ hL hR
    simp only [Finset.mem_image, Finset.mem_filter] at hL hR
    rcases hL with ⟨b, _, heqL⟩
    rcases Prod.mk.inj heqL with ⟨rfl, rfl⟩
    have := hB_int _ hR.1
    omega
  rw [h1, Finset.sum_union hd1, h2, Finset.sum_union hd2,
    Finset.sum_image (fun a _ b _ hab ↦ by simpa using hab),
    Finset.sum_image (fun a _ b _ hab ↦ hσ hab),
    Finset.sum_image (fun a _ b _ hab ↦ by simpa using hab)]
  ring

private lemma sum_Ico_intervalIntegral {φ : ℝ → ℂ} {δ : ℝ} (hδ : 0 < δ) {a b : ℤ} (hab : a ≤ b)
    (hφ : ContinuousOn φ (Set.Icc ((a : ℝ) * δ) ((b : ℝ) * δ))) :
    (∑ k ∈ Finset.Ico a b, ∫ t in ((k : ℝ) * δ)..(((k + 1 : ℤ) : ℝ) * δ), φ t) =
      ∫ t in ((a : ℝ) * δ)..((b : ℝ) * δ), φ t := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, b = a + m := ⟨(b - a).toNat, by omega⟩
  induction m with
  | zero => simp
  | succ m ih =>
    have hle1 : a ≤ a + (m : ℤ) := by omega
    have hle2 : a + (m : ℤ) ≤ a + ((m + 1 : ℕ) : ℤ) := by omega
    have hsub1 : Set.Icc ((a : ℝ) * δ) (((a + (m : ℤ) : ℤ) : ℝ) * δ) ⊆
        Set.Icc ((a : ℝ) * δ) (((a + ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) * δ) :=
      Set.Icc_subset_Icc le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hle2) hδ.le)
    have hsub2 : Set.Icc (((a + (m : ℤ) : ℤ) : ℝ) * δ)
        (((a + ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) * δ) ⊆
        Set.Icc ((a : ℝ) * δ) (((a + ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) * δ) :=
      Set.Icc_subset_Icc (mul_le_mul_of_nonneg_right (by exact_mod_cast hle1) hδ.le) le_rfl
    have hsplit : Finset.Ico a (a + ((m + 1 : ℕ) : ℤ)) =
        insert (a + (m : ℤ)) (Finset.Ico a (a + (m : ℤ))) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : a + (m : ℤ) ∉ Finset.Ico a (a + (m : ℤ)) := by
      simp only [Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert hnotmem, ih hle1 (hφ.mono hsub1), add_comm]
    have hcast : ((a + (m : ℤ) + 1 : ℤ) : ℝ) = ((a + ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
      push_cast; ring
    rw [hcast]
    exact intervalIntegral.integral_add_adjacent_intervals
      ((hφ.mono hsub1).intervalIntegrable_of_Icc
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hle1) hδ.le))
      ((hφ.mono hsub2).intervalIntegrable_of_Icc
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hle2) hδ.le))

/-- Euclidean diameter bound `dist z₁ z₂ ≤ 2 * δ` for points in `gridSq δ i j`. -/
lemma gridSq_diam_le {δ : ℝ} {i j : ℤ} {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ gridSq δ i j) (hz₂ : z₂ ∈ gridSq δ i j) :
    dist z₁ z₂ ≤ 2 * δ := by
  rw [dist_eq_norm]
  have hstep1 : (((i + 1 : ℤ) : ℝ) * δ) - (i : ℝ) * δ = δ := by push_cast; ring
  have hstep2 : (((j + 1 : ℤ) : ℝ) * δ) - (j : ℝ) * δ = δ := by push_cast; ring
  have hre : |(z₁ - z₂).re| ≤ δ := by
    rw [Complex.sub_re, abs_le]
    exact ⟨by linarith [hz₁.1.1, hz₂.1.2, hstep1], by linarith [hz₁.1.2, hz₂.1.1, hstep1]⟩
  have him : |(z₁ - z₂).im| ≤ δ := by
    rw [Complex.sub_im, abs_le]
    exact ⟨by linarith [hz₁.2.1, hz₂.2.2, hstep2], by linarith [hz₁.2.2, hz₂.2.1, hstep2]⟩
  calc ‖z₁ - z₂‖
      = ‖((z₁ - z₂).re : ℂ) + ((z₁ - z₂).im : ℂ) * I‖ := by rw [Complex.re_add_im]
    _ ≤ ‖((z₁ - z₂).re : ℂ)‖ + ‖((z₁ - z₂).im : ℂ) * I‖ := norm_add_le _ _
    _ = |(z₁ - z₂).re| + |(z₁ - z₂).im| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ δ + δ := add_le_add hre him
    _ = 2 * δ := by ring

/-- Finset of dyadic grid squares of side `δ` inside the bounding box intersecting `E`. -/
noncomputable def badCells (E : Set ℂ) (R₀ δ : ℝ) : Finset (ℤ × ℤ) :=
  @Finset.filter (ℤ × ℤ) (fun p ↦ (gridSq δ p.1 p.2 ∩ E).Nonempty) (Classical.decPred _)
    (dyadicGridBox (⌈(R₀ + 2) / δ⌉₊ + 2))

/-- Definitional unfolding of `Complex.badCells`. -/
lemma badCells_def (E : Set ℂ) (R₀ δ : ℝ) :
    badCells E R₀ δ =
      @Finset.filter (ℤ × ℤ) (fun p ↦ (gridSq δ p.1 p.2 ∩ E).Nonempty) (Classical.decPred _)
        (dyadicGridBox (⌈(R₀ + 2) / δ⌉₊ + 2)) := rfl

private lemma badCells_subset_dyadicGridBox (E : Set ℂ) (R₀ δ : ℝ) :
    badCells E R₀ δ ⊆ dyadicGridBox (⌈(R₀ + 2) / δ⌉₊ + 2) := by
  classical
  rw [badCells_def]
  convert Finset.filter_subset (fun p : ℤ × ℤ ↦ (gridSq δ p.1 p.2 ∩ E).Nonempty)
    (dyadicGridBox (⌈(R₀ + 2) / δ⌉₊ + 2))

/-- Membership in `badCells E R₀ δ` characterizes intersecting `E` when
`E ⊆ closedBall 0 (R₀ / 2)`. -/
lemma mem_badCells_iff {E : Set ℂ} {R₀ δ : ℝ} (hδ : 0 < δ)
    (hER : E ⊆ Metric.closedBall 0 (R₀ / 2)) (p : ℤ × ℤ) :
    p ∈ badCells E R₀ δ ↔ (gridSq δ p.1 p.2 ∩ E).Nonempty := by
  unfold badCells
  simp only [Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨z, hzsq, hzE⟩
  have hzR : ‖z‖ ≤ R₀ / 2 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hER hzE
  have hre : |z.re| ≤ R₀ / 2 := (Complex.abs_re_le_norm z).trans hzR
  have him : |z.im| ≤ R₀ / 2 := (Complex.abs_im_le_norm z).trans hzR
  set M₀ : ℕ := ⌈(R₀ + 2) / δ⌉₊ + 2
  have hM₀ : R₀ / 2 + δ < (M₀ : ℝ) * δ := by
    have h1 : (R₀ + 2) / δ ≤ (⌈(R₀ + 2) / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : R₀ + 2 ≤ (⌈(R₀ + 2) / δ⌉₊ : ℝ) * δ := (div_le_iff₀ hδ).mp h1
    have h3 : (M₀ : ℝ) * δ = (⌈(R₀ + 2) / δ⌉₊ : ℝ) * δ + 2 * δ := by push_cast [M₀]; ring
    have hR₀_pos : 0 ≤ R₀ / 2 := le_trans (abs_nonneg z.re) hre
    linarith
  have hstep1 : (((p.1 + 1 : ℤ) : ℝ) * δ) = (p.1 : ℝ) * δ + δ := by push_cast; ring
  have hstep2 : (((p.2 + 1 : ℤ) : ℝ) * δ) = (p.2 : ℝ) * δ + δ := by push_cast; ring
  have hi_lo : -((M₀ : ℝ) * δ) < (p.1 : ℝ) * δ := by
    linarith [(abs_le.mp hre).1, hzsq.1.2, hstep1, hM₀]
  have hi_hi : (p.1 : ℝ) * δ < (M₀ : ℝ) * δ := by
    linarith [(abs_le.mp hre).2, hzsq.1.1, hM₀]
  have hj_lo : -((M₀ : ℝ) * δ) < (p.2 : ℝ) * δ := by
    linarith [(abs_le.mp him).1, hzsq.2.2, hstep2, hM₀]
  have hj_hi : (p.2 : ℝ) * δ < (M₀ : ℝ) * δ := by
    linarith [(abs_le.mp him).2, hzsq.2.1, hM₀]
  have hi1 : -(M₀ : ℤ) ≤ p.1 := by
    have : (-(M₀ : ℤ) : ℝ) < (p.1 : ℝ) := by
      have : (-(M₀ : ℤ) : ℝ) * δ < (p.1 : ℝ) * δ := by simpa using hi_lo
      exact lt_of_mul_lt_mul_right this hδ.le
    exact le_of_lt (by exact_mod_cast this)
  have hi2 : p.1 < (M₀ : ℤ) := by
    exact_mod_cast lt_of_mul_lt_mul_right hi_hi hδ.le
  have hj1 : -(M₀ : ℤ) ≤ p.2 := by
    have : (-(M₀ : ℤ) : ℝ) < (p.2 : ℝ) := by
      have : (-(M₀ : ℤ) : ℝ) * δ < (p.2 : ℝ) * δ := by simpa using hj_lo
      exact lt_of_mul_lt_mul_right this hδ.le
    exact le_of_lt (by exact_mod_cast this)
  have hj2 : p.2 < (M₀ : ℤ) := by
    exact_mod_cast lt_of_mul_lt_mul_right hj_hi hδ.le
  exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hi1, hi2⟩, Finset.mem_Ico.mpr ⟨hj1, hj2⟩⟩

/-- Telescoping Cauchy integral formula along the boundary edges separating `badCells E R₀ δ` from
good grid squares. -/
theorem cauchy_eq_grid_boundary_sum {E : Set ℂ} (hE_comp : IsCompact E)
    {R₀ δ : ℝ} (hER : E ⊆ Metric.closedBall 0 (R₀ / 2)) (hδ : 0 < δ)
    {G : ℂ → ℂ} (hG : IsBoundedHolomorphicOn Eᶜ G) (hG0 : Tendsto G (cocompact ℂ) (𝓝 0))
    {w : ℂ} {d : ℝ} (hd : 0 < d) (hball : Metric.ball w (2 * d) ⊆ Eᶜ) (hδd : 2 * δ < d) :
    let B := badCells E R₀ δ
    G w = (2 * Real.pi * I)⁻¹ * (
      - (∑ p ∈ B.filter (fun p ↦ (p.1, p.2 - 1) ∉ B),
          edgeH (fun ζ ↦ G ζ / (ζ - w)) δ p.1 p.2)
      + (∑ p ∈ B.filter (fun p ↦ (p.1, p.2 + 1) ∉ B),
          edgeH (fun ζ ↦ G ζ / (ζ - w)) δ p.1 (p.2 + 1))
      - (∑ p ∈ B.filter (fun p ↦ (p.1 + 1, p.2) ∉ B),
          edgeV (fun ζ ↦ G ζ / (ζ - w)) δ (p.1 + 1) p.2)
      + (∑ p ∈ B.filter (fun p ↦ (p.1 - 1, p.2) ∉ B),
          edgeV (fun ζ ↦ G ζ / (ζ - w)) δ p.1 p.2)) := by
  intro B
  have hw : w ∈ Eᶜ := hball (Metric.mem_ball_self (by positivity))
  have hH_diff : DifferentiableOn ℂ (dslope G w) Eᶜ :=
    (differentiableOn_dslope (hE_comp.isClosed.isOpen_compl.mem_nhds hw)).mpr hG.differentiableOn
  set N₀ : ℕ := ⌈(R₀ + 2) / δ⌉₊ + 3
  have hN₀_ge : 1 ≤ N₀ := by omega
  have hB_sub : ∀ N : ℕ, N₀ ≤ N → B ⊆ dyadicGridBox (N - 1) := fun N hN p hp ↦ by
    have hmem : p ∈ dyadicGridBox (⌈(R₀ + 2) / δ⌉₊ + 2) := badCells_subset_dyadicGridBox E R₀ δ hp
    simp only [mem_dyadicGridBox_iff] at hmem ⊢
    omega
  have hRHS_const : ∀ N : ℕ, N₀ ≤ N →
      rectInt (dslope G w) (-((N : ℝ) * δ)) ((N : ℝ) * δ) (-((N : ℝ) * δ)) ((N : ℝ) * δ) =
        (∑ p ∈ B.filter (fun p ↦ (p.1, p.2 - 1) ∉ B), edgeH (dslope G w) δ p.1 p.2) -
        (∑ p ∈ B.filter (fun p ↦ (p.1, p.2 + 1) ∉ B), edgeH (dslope G w) δ p.1 (p.2 + 1)) +
        (∑ p ∈ B.filter (fun p ↦ (p.1 + 1, p.2) ∉ B), edgeV (dslope G w) δ (p.1 + 1) p.2) -
        (∑ p ∈ B.filter (fun p ↦ (p.1 - 1, p.2) ∉ B), edgeV (dslope G w) δ p.1 p.2) := by
    intro N hN
    have hgood_zero : ∑ p ∈ dyadicGridBox N \ B, cellInt (dslope G w) δ p.1 p.2 = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hpB : p ∉ B := (Finset.mem_sdiff.mp hp).2
      have hdisj : gridSq δ p.1 p.2 ⊆ Eᶜ := fun ζ hζ hζE ↦
        hpB ((mem_badCells_iff hδ hER p).mpr ⟨ζ, hζ, hζE⟩)
      exact rectInt_eq_zero_of_differentiableOn
        (mul_le_mul_of_nonneg_right (by push_cast; linarith) hδ.le)
        (mul_le_mul_of_nonneg_right (by push_cast; linarith) hδ.le)
        (hH_diff.mono hdisj)
    have hsum_split : (∑ p ∈ dyadicGridBox N \ B, cellInt (dslope G w) δ p.1 p.2) =
        (∑ p ∈ dyadicGridBox N \ B,
          (edgeH (dslope G w) δ p.1 p.2 - edgeH (dslope G w) δ p.1 (p.2 + 1))) +
        (∑ p ∈ dyadicGridBox N \ B,
          (edgeV (dslope G w) δ (p.1 + 1) p.2 - edgeV (dslope G w) δ p.1 p.2)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [cellInt_eq]; ring
    have hN_gt : R₀ / 2 < (N : ℝ) * δ := by
      rcases le_or_gt (R₀ + 2) 0 with hRle | hRpos
      · have : 0 < (N : ℝ) * δ := mul_pos (by exact_mod_cast (by omega : 0 < N)) hδ
        linarith
      · have h1 : (R₀ + 2) / δ ≤ (⌈(R₀ + 2) / δ⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : R₀ + 2 ≤ (⌈(R₀ + 2) / δ⌉₊ : ℝ) * δ := (div_le_iff₀ hδ).mp h1
        have h3 : (⌈(R₀ + 2) / δ⌉₊ : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (by omega : ⌈(R₀ + 2) / δ⌉₊ ≤ N)
        nlinarith
    have houter_compl : ∀ ζ : ℂ, (N : ℝ) * δ ≤ ‖ζ‖ → ζ ∈ Eᶜ := fun ζ hζ hζE ↦ by
      have hle := Metric.mem_closedBall.mp (hER hζE)
      rw [dist_zero_right] at hle
      linarith
    have hN_le : (-(N : ℤ)) ≤ (N : ℤ) := by omega
    have hH_bot : (∑ i ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), edgeH (dslope G w) δ i (-(N : ℤ))) =
        ∫ x in (-((N : ℝ) * δ))..((N : ℝ) * δ),
          dslope G w ((x : ℂ) + ((-((N : ℝ) * δ) : ℝ) : ℂ) * I) := by
      have hc : ContinuousOn (fun x : ℝ ↦ dslope G w ((x : ℂ) + ((-((N : ℝ) * δ) : ℝ) : ℂ) * I))
          (Set.Icc (((-(N : ℤ) : ℤ) : ℝ) * δ) (((N : ℤ) : ℝ) * δ)) :=
        hH_diff.continuousOn.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
          fun x _ ↦ houter_compl _ (by
            have h1 := Complex.abs_im_le_norm ((x : ℂ) + ((-((N : ℝ) * δ) : ℝ) : ℂ) * I)
            simpa [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N) hδ.le)] using h1)
      simpa [edgeH] using sum_Ico_intervalIntegral hδ hN_le hc
    have hH_top : (∑ i ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), edgeH (dslope G w) δ i (N : ℤ)) =
        ∫ x in (-((N : ℝ) * δ))..((N : ℝ) * δ),
          dslope G w ((x : ℂ) + (((N : ℝ) * δ : ℝ) : ℂ) * I) := by
      have hc : ContinuousOn (fun x : ℝ ↦ dslope G w ((x : ℂ) + (((N : ℝ) * δ : ℝ) : ℂ) * I))
          (Set.Icc (((-(N : ℤ) : ℤ) : ℝ) * δ) (((N : ℤ) : ℝ) * δ)) :=
        hH_diff.continuousOn.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
          fun x _ ↦ houter_compl _ (by
            have h1 := Complex.abs_im_le_norm ((x : ℂ) + (((N : ℝ) * δ : ℝ) : ℂ) * I)
            simpa [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N) hδ.le)] using h1)
      simpa [edgeH] using sum_Ico_intervalIntegral hδ hN_le hc
    have hV_right : (∑ j ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), edgeV (dslope G w) δ (N : ℤ) j) =
        I * ∫ y in (-((N : ℝ) * δ))..((N : ℝ) * δ),
          dslope G w ((((N : ℝ) * δ : ℝ) : ℂ) + (y : ℂ) * I) := by
      have hc : ContinuousOn (fun y : ℝ ↦ dslope G w ((((N : ℝ) * δ : ℝ) : ℂ) + (y : ℂ) * I))
          (Set.Icc (((-(N : ℤ) : ℤ) : ℝ) * δ) (((N : ℤ) : ℝ) * δ)) :=
        hH_diff.continuousOn.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
          fun y _ ↦ houter_compl _ (by
            have h1 := Complex.abs_re_le_norm ((((N : ℝ) * δ : ℝ) : ℂ) + (y : ℂ) * I)
            simpa [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N) hδ.le)] using h1)
      simp only [edgeV, ← Finset.mul_sum]
      congr 1
      simpa using sum_Ico_intervalIntegral hδ hN_le hc
    have hV_left : (∑ j ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), edgeV (dslope G w) δ (-(N : ℤ)) j) =
        I * ∫ y in (-((N : ℝ) * δ))..((N : ℝ) * δ),
          dslope G w (((-((N : ℝ) * δ) : ℝ) : ℂ) + (y : ℂ) * I) := by
      have hc : ContinuousOn (fun y : ℝ ↦ dslope G w (((-((N : ℝ) * δ) : ℝ) : ℂ) + (y : ℂ) * I))
          (Set.Icc (((-(N : ℤ) : ℤ) : ℝ) * δ) (((N : ℤ) : ℝ) * δ)) :=
        hH_diff.continuousOn.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
          fun y _ ↦ houter_compl _ (by
            have h1 := Complex.abs_re_le_norm (((-((N : ℝ) * δ) : ℝ) : ℂ) + (y : ℂ) * I)
            simpa [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N) hδ.le)] using h1)
      simp only [edgeV, ← Finset.mul_sum]
      congr 1
      simpa using sum_Ico_intervalIntegral hδ hN_le hc
    have hth := sum_sdiff_h_telescope (le_trans hN₀_ge hN) (hB_sub N hN)
      (fun p ↦ edgeH (dslope G w) δ p.1 p.2)
    have htv := sum_sdiff_v_telescope (le_trans hN₀_ge hN) (hB_sub N hN)
      (fun p ↦ edgeV (dslope G w) δ p.1 p.2)
    dsimp only at hth htv
    rw [hsum_split, hth, htv, hH_bot, hH_top, hV_right, hV_left] at hgood_zero
    unfold rectInt
    linear_combination hgood_zero
  have htend_N : Tendsto (fun N : ℕ ↦ (N : ℝ) * δ) atTop atTop :=
    Tendsto.atTop_mul_const hδ tendsto_natCast_atTop_atTop
  have hlim_eq : -(G w * (2 * Real.pi * I)) =
      (∑ p ∈ B.filter (fun p ↦ (p.1, p.2 - 1) ∉ B), edgeH (dslope G w) δ p.1 p.2) -
      (∑ p ∈ B.filter (fun p ↦ (p.1, p.2 + 1) ∉ B), edgeH (dslope G w) δ p.1 (p.2 + 1)) +
      (∑ p ∈ B.filter (fun p ↦ (p.1 + 1, p.2) ∉ B), edgeV (dslope G w) δ (p.1 + 1) p.2) -
      (∑ p ∈ B.filter (fun p ↦ (p.1 - 1, p.2) ∉ B), edgeV (dslope G w) δ p.1 p.2) := by
    refine tendsto_nhds_unique ((rectInt_dslope_tendsto hE_comp hG hG0 hw).comp htend_N) ?_
    exact tendsto_const_nhds.congr' (by
      filter_upwards [Filter.Ici_mem_atTop N₀] with N hN
      exact (hRHS_const N hN).symm)
  have hbad_far : ∀ p ∈ B, ∀ ζ ∈ gridSq δ p.1 p.2, d ≤ dist ζ w := by
    intro p hp ζ hζ
    obtain ⟨e, hesq, heE⟩ := (mem_badCells_iff hδ hER p).mp hp
    have hew : 2 * d ≤ dist e w := by
      by_contra hlt; push Not at hlt; exact hball (Metric.mem_ball.mpr hlt) heE
    have hζe : dist ζ e ≤ 2 * δ := gridSq_diam_le hζ hesq
    have htri : dist e w ≤ dist e ζ + dist ζ w := dist_triangle e ζ w
    rw [dist_comm e ζ] at htri
    linarith
  have hbad_ne : ∀ p ∈ B, ∀ ζ ∈ gridSq δ p.1 p.2, ζ - w ≠ 0 := fun p hp ζ hζ h0 ↦ by
    have h1 := hbad_far p hp ζ hζ
    rw [sub_eq_zero.mp h0, dist_self] at h1
    linarith
  let g : ℂ → ℂ := fun ζ ↦ -(G w / (ζ - w))
  have hg_zero :
      (∑ p ∈ B.filter (fun p ↦ (p.1, p.2 - 1) ∉ B), edgeH g δ p.1 p.2) -
      (∑ p ∈ B.filter (fun p ↦ (p.1, p.2 + 1) ∉ B), edgeH g δ p.1 (p.2 + 1)) +
      (∑ p ∈ B.filter (fun p ↦ (p.1 + 1, p.2) ∉ B), edgeV g δ (p.1 + 1) p.2) -
      (∑ p ∈ B.filter (fun p ↦ (p.1 - 1, p.2) ∉ B), edgeV g δ p.1 p.2) = 0 := by
    have hsum : ∑ p ∈ B, cellInt g δ p.1 p.2 = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ rectInt_eq_zero_of_differentiableOn
        (mul_le_mul_of_nonneg_right (by push_cast; linarith) hδ.le)
        (mul_le_mul_of_nonneg_right (by push_cast; linarith) hδ.le) ?_
      exact ((differentiableOn_const (G w)).div
        (differentiableOn_id.sub (differentiableOn_const w)) (hbad_ne p hp)).neg
    have hsplit : (∑ p ∈ B, cellInt g δ p.1 p.2) =
        (∑ p ∈ B, (edgeH g δ p.1 p.2 - edgeH g δ p.1 (p.2 + 1))) +
        (∑ p ∈ B, (edgeV g δ (p.1 + 1) p.2 - edgeV g δ p.1 p.2)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [cellInt_eq]; ring
    have hth := sum_bad_h_telescope B (fun p ↦ edgeH g δ p.1 p.2)
    have htv := sum_bad_v_telescope B (fun p ↦ edgeV g δ p.1 p.2)
    dsimp only at hth htv
    rw [hsplit, hth, htv] at hsum
    linear_combination hsum
  have hedgeH_split : ∀ p ∈ B, ∀ j' : ℤ,
      (∀ x ∈ Set.Icc ((p.1 : ℝ) * δ) (((p.1 + 1 : ℤ) : ℝ) * δ),
        ((x : ℂ) + (((j' : ℝ) * δ : ℝ) : ℂ) * I) ∈ gridSq δ p.1 p.2 ∩ Eᶜ) →
      edgeH (dslope G w) δ p.1 j' =
        edgeH (fun ζ ↦ G ζ / (ζ - w)) δ p.1 j' + edgeH g δ p.1 j' := by
    intro p hp j' hedge
    have hle : (p.1 : ℝ) * δ ≤ ((p.1 + 1 : ℤ) : ℝ) * δ :=
      mul_le_mul_of_nonneg_right (by push_cast; linarith) hδ.le
    have hc1 : ContinuousOn (fun ζ ↦ G ζ / (ζ - w)) (gridSq δ p.1 p.2 ∩ Eᶜ) :=
      (hG.differentiableOn.continuousOn.mono Set.inter_subset_right).div
        (continuousOn_id.sub continuousOn_const) (fun ζ (hζ : ζ ∈ gridSq δ p.1 p.2 ∩ Eᶜ) ↦
          hbad_ne p hp ζ hζ.1)
    have hc2 : ContinuousOn g (gridSq δ p.1 p.2 ∩ Eᶜ) :=
      (continuousOn_const.div (continuousOn_id.sub continuousOn_const)
        (fun ζ (hζ : ζ ∈ gridSq δ p.1 p.2 ∩ Eᶜ) ↦ hbad_ne p hp ζ hζ.1)).neg
    have hint1 : IntervalIntegrable
        (fun x : ℝ ↦ (fun ζ ↦ G ζ / (ζ - w)) ((x : ℂ) + (((j' : ℝ) * δ : ℝ) : ℂ) * I))
        MeasureTheory.volume ((p.1 : ℝ) * δ) (((p.1 + 1 : ℤ) : ℝ) * δ) :=
      (hc1.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
        hedge).intervalIntegrable_of_Icc hle
    have hint2 : IntervalIntegrable
        (fun x : ℝ ↦ g ((x : ℂ) + (((j' : ℝ) * δ : ℝ) : ℂ) * I))
        MeasureTheory.volume ((p.1 : ℝ) * δ) (((p.1 + 1 : ℤ) : ℝ) * δ) :=
      (hc2.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
        hedge).intervalIntegrable_of_Icc hle
    unfold edgeH
    rw [← intervalIntegral.integral_add hint1 hint2]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    have hmem := hedge x (Set.uIcc_of_le hle ▸ hx)
    have hne : ((x : ℂ) + (((j' : ℝ) * δ : ℝ) : ℂ) * I) - w ≠ 0 := hbad_ne p hp _ hmem.1
    rw [dslope_of_ne _ (sub_ne_zero.mp hne), slope_def_field]
    simp only [g]; ring
  have hedgeV_split : ∀ p ∈ B, ∀ i' : ℤ,
      (∀ y ∈ Set.Icc ((p.2 : ℝ) * δ) (((p.2 + 1 : ℤ) : ℝ) * δ),
        ((((i' : ℝ) * δ : ℝ) : ℂ) + (y : ℂ) * I) ∈ gridSq δ p.1 p.2 ∩ Eᶜ) →
      edgeV (dslope G w) δ i' p.2 =
        edgeV (fun ζ ↦ G ζ / (ζ - w)) δ i' p.2 + edgeV g δ i' p.2 := by
    intro p hp i' hedge
    have hle : (p.2 : ℝ) * δ ≤ ((p.2 + 1 : ℤ) : ℝ) * δ :=
      mul_le_mul_of_nonneg_right (by push_cast; linarith) hδ.le
    have hc1 : ContinuousOn (fun ζ ↦ G ζ / (ζ - w)) (gridSq δ p.1 p.2 ∩ Eᶜ) :=
      (hG.differentiableOn.continuousOn.mono Set.inter_subset_right).div
        (continuousOn_id.sub continuousOn_const) (fun ζ (hζ : ζ ∈ gridSq δ p.1 p.2 ∩ Eᶜ) ↦
          hbad_ne p hp ζ hζ.1)
    have hc2 : ContinuousOn g (gridSq δ p.1 p.2 ∩ Eᶜ) :=
      (continuousOn_const.div (continuousOn_id.sub continuousOn_const)
        (fun ζ (hζ : ζ ∈ gridSq δ p.1 p.2 ∩ Eᶜ) ↦ hbad_ne p hp ζ hζ.1)).neg
    have hint1 : IntervalIntegrable
        (fun y : ℝ ↦ (fun ζ ↦ G ζ / (ζ - w)) ((((i' : ℝ) * δ : ℝ) : ℂ) + (y : ℂ) * I))
        MeasureTheory.volume ((p.2 : ℝ) * δ) (((p.2 + 1 : ℤ) : ℝ) * δ) :=
      (hc1.comp (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const)).continuousOn
        hedge).intervalIntegrable_of_Icc hle
    have hint2 : IntervalIntegrable
        (fun y : ℝ ↦ g ((((i' : ℝ) * δ : ℝ) : ℂ) + (y : ℂ) * I))
        MeasureTheory.volume ((p.2 : ℝ) * δ) (((p.2 + 1 : ℤ) : ℝ) * δ) :=
      (hc2.comp (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const)).continuousOn
        hedge).intervalIntegrable_of_Icc hle
    unfold edgeV
    rw [← mul_add, ← intervalIntegral.integral_add hint1 hint2]
    congr 1
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    have hmem := hedge y (Set.uIcc_of_le hle ▸ hy)
    have hne : ((((i' : ℝ) * δ : ℝ) : ℂ) + (y : ℂ) * I) - w ≠ 0 := hbad_ne p hp _ hmem.1
    rw [dslope_of_ne _ (sub_ne_zero.mp hne), slope_def_field]
    simp only [g]; ring
  have hstep : ∀ k : ℤ, ((k + 1 : ℤ) : ℝ) * δ = (k : ℝ) * δ + δ := fun k ↦ by push_cast; ring
  have hstep' : ∀ k : ℤ, ((k - 1 : ℤ) : ℝ) * δ = (k : ℝ) * δ - δ := fun k ↦ by push_cast; ring
  have hbot_eq :
      (∑ p ∈ B.filter (fun p ↦ (p.1, p.2 - 1) ∉ B), edgeH (dslope G w) δ p.1 p.2) =
      (∑ p ∈ B.filter (fun p ↦ (p.1, p.2 - 1) ∉ B), edgeH (fun ζ ↦ G ζ / (ζ - w)) δ p.1 p.2) +
      (∑ p ∈ B.filter (fun p ↦ (p.1, p.2 - 1) ∉ B), edgeH g δ p.1 p.2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rcases Finset.mem_filter.mp hp with ⟨hpB, hpnb⟩
    refine hedgeH_split p hpB p.2 fun x hx ↦ ?_
    have hre : ((x : ℂ) + (((p.2 : ℝ) * δ : ℝ) : ℂ) * I).re = x := by simp
    have him : ((x : ℂ) + (((p.2 : ℝ) * δ : ℝ) : ℂ) * I).im = (p.2 : ℝ) * δ := by simp
    refine ⟨mem_gridSq_iff.mpr ⟨by rwa [hre], ?_⟩, fun hE ↦ hpnb <|
      (mem_badCells_iff hδ hER (p.1, p.2 - 1)).mpr ⟨_, mem_gridSq_iff.mpr ⟨by rwa [hre], ?_⟩, hE⟩⟩
    · rw [him, hstep]; exact ⟨le_rfl, by linarith⟩
    · rw [him, sub_add_cancel, hstep']; exact ⟨by linarith, le_rfl⟩
  have htop_eq :
      (∑ p ∈ B.filter (fun p ↦ (p.1, p.2 + 1) ∉ B), edgeH (dslope G w) δ p.1 (p.2 + 1)) =
      (∑ p ∈ B.filter (fun p ↦ (p.1, p.2 + 1) ∉ B),
        edgeH (fun ζ ↦ G ζ / (ζ - w)) δ p.1 (p.2 + 1)) +
      (∑ p ∈ B.filter (fun p ↦ (p.1, p.2 + 1) ∉ B), edgeH g δ p.1 (p.2 + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rcases Finset.mem_filter.mp hp with ⟨hpB, hpnb⟩
    refine hedgeH_split p hpB (p.2 + 1) fun x hx ↦ ?_
    have hre : ((x : ℂ) + ((((p.2 + 1 : ℤ) : ℝ) * δ : ℝ) : ℂ) * I).re = x := by simp
    have him : ((x : ℂ) + ((((p.2 + 1 : ℤ) : ℝ) * δ : ℝ) : ℂ) * I).im = ((p.2 + 1 : ℤ) : ℝ) * δ :=
      by simp
    refine ⟨mem_gridSq_iff.mpr ⟨by rwa [hre], ?_⟩, fun hE ↦ hpnb <|
      (mem_badCells_iff hδ hER (p.1, p.2 + 1)).mpr ⟨_, mem_gridSq_iff.mpr ⟨by rwa [hre], ?_⟩, hE⟩⟩
    · rw [him, hstep]; exact ⟨by linarith, le_rfl⟩
    · rw [him, hstep (p.2 + 1)]; exact ⟨le_rfl, by linarith⟩
  have hright_eq :
      (∑ p ∈ B.filter (fun p ↦ (p.1 + 1, p.2) ∉ B), edgeV (dslope G w) δ (p.1 + 1) p.2) =
      (∑ p ∈ B.filter (fun p ↦ (p.1 + 1, p.2) ∉ B),
        edgeV (fun ζ ↦ G ζ / (ζ - w)) δ (p.1 + 1) p.2) +
      (∑ p ∈ B.filter (fun p ↦ (p.1 + 1, p.2) ∉ B), edgeV g δ (p.1 + 1) p.2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rcases Finset.mem_filter.mp hp with ⟨hpB, hpnb⟩
    refine hedgeV_split p hpB (p.1 + 1) fun y hy ↦ ?_
    have hre : (((((p.1 + 1 : ℤ) : ℝ) * δ : ℝ) : ℂ) + (y : ℂ) * I).re = ((p.1 + 1 : ℤ) : ℝ) * δ :=
      by simp
    have him : (((((p.1 + 1 : ℤ) : ℝ) * δ : ℝ) : ℂ) + (y : ℂ) * I).im = y := by simp
    refine ⟨mem_gridSq_iff.mpr ⟨?_, by rwa [him]⟩, fun hE ↦ hpnb <|
      (mem_badCells_iff hδ hER (p.1 + 1, p.2)).mpr ⟨_, mem_gridSq_iff.mpr ⟨?_, by rwa [him]⟩, hE⟩⟩
    · rw [hre, hstep]; exact ⟨by linarith, le_rfl⟩
    · rw [hre, hstep (p.1 + 1)]; exact ⟨le_rfl, by linarith⟩
  have hleft_eq :
      (∑ p ∈ B.filter (fun p ↦ (p.1 - 1, p.2) ∉ B), edgeV (dslope G w) δ p.1 p.2) =
      (∑ p ∈ B.filter (fun p ↦ (p.1 - 1, p.2) ∉ B), edgeV (fun ζ ↦ G ζ / (ζ - w)) δ p.1 p.2) +
      (∑ p ∈ B.filter (fun p ↦ (p.1 - 1, p.2) ∉ B), edgeV g δ p.1 p.2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rcases Finset.mem_filter.mp hp with ⟨hpB, hpnb⟩
    refine hedgeV_split p hpB p.1 fun y hy ↦ ?_
    have hre : ((((p.1 : ℝ) * δ : ℝ) : ℂ) + (y : ℂ) * I).re = (p.1 : ℝ) * δ := by simp
    have him : ((((p.1 : ℝ) * δ : ℝ) : ℂ) + (y : ℂ) * I).im = y := by simp
    refine ⟨mem_gridSq_iff.mpr ⟨?_, by rwa [him]⟩, fun hE ↦ hpnb <|
      (mem_badCells_iff hδ hER (p.1 - 1, p.2)).mpr ⟨_, mem_gridSq_iff.mpr ⟨?_, by rwa [him]⟩, hE⟩⟩
    · rw [hre, hstep]; exact ⟨le_rfl, by linarith⟩
    · rw [hre, sub_add_cancel, hstep']; exact ⟨by linarith, le_rfl⟩
  rw [hbot_eq, htop_eq, hright_eq, hleft_eq] at hlim_eq
  have h2piI : (2 * Real.pi * I : ℂ) ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
  have hcomb : G w * (2 * Real.pi * I) =
      - (∑ p ∈ B.filter (fun p ↦ (p.1, p.2 - 1) ∉ B),
          edgeH (fun ζ ↦ G ζ / (ζ - w)) δ p.1 p.2)
      + (∑ p ∈ B.filter (fun p ↦ (p.1, p.2 + 1) ∉ B),
          edgeH (fun ζ ↦ G ζ / (ζ - w)) δ p.1 (p.2 + 1))
      - (∑ p ∈ B.filter (fun p ↦ (p.1 + 1, p.2) ∉ B),
          edgeV (fun ζ ↦ G ζ / (ζ - w)) δ (p.1 + 1) p.2)
      + (∑ p ∈ B.filter (fun p ↦ (p.1 - 1, p.2) ∉ B),
          edgeV (fun ζ ↦ G ζ / (ζ - w)) δ p.1 p.2) := by
    linear_combination -hlim_eq - hg_zero
  calc G w = (2 * Real.pi * I)⁻¹ * (G w * (2 * Real.pi * I)) := by
        rw [mul_comm (G w), ← mul_assoc, inv_mul_cancel₀ h2piI, one_mul]
    _ = _ := by rw [hcomb]

end DyadicGridTelescoping

end Complex
