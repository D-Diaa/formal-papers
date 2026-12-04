module

public import PaperLib.Geometry.StrebelDessinModuli.BeltramiHolder
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Pole-Fixing Beltrami Variations on the Complex Plane

Constructs global `C¹` homeomorphisms `w_t : ℂ → ℂ` solving the Beltrami equation
`\bar∂ w_t = μ_t ∂ w_t` for small compactly supported smooth perturbations
`μ_t = t μ₀ + ∑ b, c_b(t) η_b` vanishing near a finite pole set `A : Finset ℂ`, chosen so that
`w_t` fixes every `a ∈ A`, has controlled first-order derivative expansion at each `a ∈ A`, and
extends holomorphically across `∞` with derivative `1` at `∞`.

## Main declarations

* `TauCeti.RiemannSurface.PoleFixingBumps`: smooth compactly supported bumps `η_b` away from `A`
  whose Cauchy transforms at `A` form an invertible matrix.
* `TauCeti.RiemannSurface.exists_poleFixingBumps`: existence of `PoleFixingBumps A` for any finite
  set `A : Finset ℂ`.
* `TauCeti.RiemannSurface.exists_poleFixing_beltrami_family`: given `B : PoleFixingBumps A` and
  smooth compactly supported `μ₀` away from `A`, produces for small `t > 0` global `C¹`
  homeomorphisms `w_t : ℂ → ℂ` fixing `A` with quadratic remainder estimates for `c_b(t)` and
  `deriv (w t) a`, and holomorphy at `∞` with derivative `1`.
-/

public noncomputable section

open Complex Metric MeasureTheory Set Filter Topology Function
open scoped NNReal ContDiff BoundedContinuousFunction

namespace TauCeti.RiemannSurface

/-! ### 4. Pole-Fixing Bumps and Diagonally Dominant Cauchy Matrix -/

/-- Smooth compactly supported bumps `η b` away from a finite set `A : Finset ℂ` whose Cauchy
transforms at `A` form an invertible matrix with inverse `invMatrix`. -/
structure PoleFixingBumps (A : Finset ℂ) where
  /-- The smooth compactly supported bump function attached to each pole `b : A`. -/
  η : A → ℂ → ℂ
  /-- Each bump is smooth. -/
  contDiff : ∀ b : A, ContDiff ℝ ∞ (η b)
  /-- Each bump has compact support. -/
  hasCompactSupport : ∀ b : A, HasCompactSupport (η b)
  /-- Each bump vanishes in a neighborhood of `A`. -/
  tsupport_subset : ∀ b : A, tsupport (η b) ⊆ (A : Set ℂ)ᶜ
  /-- Inverse of the Cauchy evaluation matrix `M a b = T (η b) a`. -/
  invMatrix : A → A → ℂ
  /-- Left inverse identity `invMatrix * M = I`. -/
  left_inv : ∀ b c : A,
    ∑ a : A, invMatrix b a * cauchyTransform (η c) a.1 = if b = c then 1 else 0
  /-- Right inverse identity `M * invMatrix = I`. -/
  right_inv : ∀ a d : A,
    ∑ b : A, cauchyTransform (η b) a.1 * invMatrix b d = if a = d then 1 else 0

private theorem exists_min_sep (A : Finset ℂ) :
    ∃ r₀ > 0, ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 2 * r₀ ≤ ‖a - b‖ := by
  classical
  let S : Finset (ℂ × ℂ) := (A ×ˢ A).filter fun p ↦ p.1 ≠ p.2
  by_cases hS : S.Nonempty
  · obtain ⟨p₀, hp₀, hmin⟩ := S.exists_min_image (fun p ↦ ‖p.1 - p.2‖) hS
    have hne : p₀.1 ≠ p₀.2 := (Finset.mem_filter.mp hp₀).2
    have hpos : 0 < ‖p₀.1 - p₀.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    refine ⟨‖p₀.1 - p₀.2‖ / 2, half_pos hpos, fun a ha b hb hab ↦ ?_⟩
    have hm : (a, b) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
    have := hmin (a, b) hm
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine ⟨1, one_pos, fun a ha b hb hab ↦ ?_⟩
    exfalso
    have : (a, b) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
    rw [hS] at this
    exact Finset.notMem_empty _ this

/-- Every finite pole set `A : Finset ℂ` admits a system of `PoleFixingBumps A`. -/
theorem exists_poleFixingBumps (A : Finset ℂ) : Nonempty (PoleFixingBumps A) := by
  classical
  obtain ⟨r₀, hr₀, hsep⟩ := exists_min_sep A
  set δ : ℝ := r₀ / (8 * ((A.card : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hδ_lt : 2 * δ ≤ r₀ := by
    have h1 : (2 : ℝ) ≤ 8 * ((A.card : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) A.card]
    have hpos : 0 < 8 * ((A.card : ℝ) + 1) := by positivity
    rw [show 2 * δ = 2 * r₀ / (8 * ((A.card : ℝ) + 1)) by ring, div_le_iff₀ hpos]
    nlinarith
  let bump : A → ContDiffBump (0 : ℂ) := fun _ ↦ ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  let bumpAt : A → (ℂ → ℝ) := fun b z ↦ (bump b).normed volume (z - (b.1 + (δ : ℂ)))
  let η : A → ℂ → ℂ := fun b z ↦ ((bumpAt b z : ℝ) : ℂ)
  have h_cd : ∀ b : A, ContDiff ℝ ∞ (η b) := fun b ↦
    Complex.ofRealCLM.contDiff.comp <|
      (bump b).contDiff_normed.comp (contDiff_id.sub contDiff_const)
  have h_supp : ∀ b : A, tsupport (η b) ⊆ closedBall (b.1 + (δ : ℂ)) (δ / 2) := fun b ↦ by
    refine closure_minimal (fun z hz ↦ ?_) isClosed_closedBall
    have hne : (bump b).normed volume (z - (b.1 + (δ : ℂ))) ≠ 0 := by
      intro h0; exact hz (by simp [η, bumpAt, h0])
    have hmem : z - (b.1 + (δ : ℂ)) ∈ ball (0 : ℂ) (δ / 2) := by
      have := (bump b).support_normed_eq (μ := volume)
      exact this ▸ hne
    simpa [mem_closedBall, dist_eq_norm] using (mem_ball_zero_iff.mp hmem).le
  have h_cpt : ∀ b : A, HasCompactSupport (η b) := fun b ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
      ((subset_tsupport _).trans (h_supp b))
  have h_dist_same : ∀ b : A, ∀ z ∈ closedBall (b.1 + (δ : ℂ)) (δ / 2),
      δ / 2 ≤ ‖b.1 - z‖ := fun b z hz ↦ by
    have h1 : ‖z - (b.1 + (δ : ℂ))‖ ≤ δ / 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
    have h2 : ‖b.1 - z‖ = ‖(δ : ℂ) + (z - (b.1 + (δ : ℂ)))‖ := by
      rw [norm_sub_rev]; congr 1; ring
    rw [h2]
    have h3 := norm_sub_norm_le (δ : ℂ) (-(z - (b.1 + (δ : ℂ))))
    rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ] at h3
    linarith
  have h_dist_diff : ∀ a b : A, a ≠ b → ∀ z ∈ closedBall (b.1 + (δ : ℂ)) (δ / 2),
      r₀ ≤ ‖a.1 - z‖ := fun a b hab z hz ↦ by
    have h1 : ‖z - (b.1 + (δ : ℂ))‖ ≤ δ / 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
    have hzb : ‖z - b.1‖ ≤ 3 * δ / 2 := by
      have : z - b.1 = (δ : ℂ) + (z - (b.1 + (δ : ℂ))) := by ring
      rw [this]
      calc ‖(δ : ℂ) + (z - (b.1 + (δ : ℂ)))‖
          ≤ ‖(δ : ℂ)‖ + ‖z - (b.1 + (δ : ℂ))‖ := norm_add_le _ _
        _ ≤ δ + δ / 2 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]; linarith
        _ = 3 * δ / 2 := by ring
    have hsep' : 2 * r₀ ≤ ‖a.1 - b.1‖ := hsep a.1 a.2 b.1 b.2 (Subtype.coe_ne_coe.mpr hab)
    have htri : ‖a.1 - b.1‖ ≤ ‖a.1 - z‖ + ‖z - b.1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith
  have h_tsupp : ∀ b : A, tsupport (η b) ⊆ (A : Set ℂ)ᶜ := fun b z hz ha ↦ by
    have hcb := h_supp b hz
    by_cases hab : (⟨z, ha⟩ : A) = b
    · have hz' : z = b.1 := congrArg Subtype.val hab
      have := h_dist_same b z hcb
      rw [hz', sub_self, norm_zero] at this
      linarith
    · have := h_dist_diff ⟨z, ha⟩ b hab z hcb
      simp at this
      linarith
  have h_bump_nonneg : ∀ b : A, ∀ z : ℂ, 0 ≤ bumpAt b z := fun b z ↦
    (bump b).nonneg_normed _
  have h_bump_int : ∀ b : A, ∫ z, bumpAt b z = 1 := fun b ↦ by
    have h1 := integral_sub_right_eq_self (μ := volume) ((bump b).normed volume) (b.1 + (δ : ℂ))
    simpa [bumpAt] using h1.trans (bump b).integral_normed
  let M : A → A → ℂ := fun a b ↦ cauchyTransform (η b) a.1
  have hM_diag : ∀ b : A, 2 / (9 * Real.pi * δ) ≤ ‖M b b‖ := fun b ↦ by
    have hcont : Continuous (fun z : ℂ ↦ (b.1 - z)⁻¹ * η b z) := by
      refine continuous_iff_continuousAt.mpr fun z ↦ ?_
      by_cases hz : z ∈ tsupport (η b)
      · have hne : b.1 - z ≠ 0 := sub_ne_zero.mpr (by
          intro h; have := h_dist_same b z (h_supp b hz)
          rw [h, sub_self, norm_zero] at this; linarith)
        exact ((continuousAt_const.sub continuousAt_id).inv₀ hne).mul
          (h_cd b).continuous.continuousAt
      · have hev : (fun u : ℂ ↦ (b.1 - u)⁻¹ * η b u) =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz] with u hu
          simp [image_eq_zero_of_notMem_tsupport hu]
        exact continuousAt_const.congr hev.symm
    have hint : Integrable (fun z : ℂ ↦ (b.1 - z)⁻¹ * η b z) :=
      hcont.integrable_of_hasCompactSupport ((h_cpt b).mono fun z hz h0 ↦ hz (by simp [h0]))
    have hre_eq : -(M b b).re =
        Real.pi⁻¹ * ∫ z, (-((b.1 - z)⁻¹).re) * bumpAt b z := by
      have h1 : (M b b).re = Real.pi⁻¹ * ∫ z, (((b.1 - z)⁻¹ * η b z).re) := by
        simp only [M, cauchyTransform_apply, smul_eq_mul]
        rw [show ((Real.pi : ℂ)⁻¹ * ∫ z, (b.1 - z)⁻¹ * η b z).re =
            Real.pi⁻¹ * (∫ z, (b.1 - z)⁻¹ * η b z).re by
          rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]]
        congr 1
        exact (Complex.reCLM.integral_comp_comm hint).symm
      rw [h1, ← mul_neg, ← integral_neg]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      simp only [η, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        neg_mul]
    have hpt_re : ∀ z : ℂ, (2 / (9 * δ)) * bumpAt b z ≤ (-((b.1 - z)⁻¹).re) * bumpAt b z := by
      intro z
      by_cases hz : z ∈ closedBall (b.1 + (δ : ℂ)) (δ / 2)
      · set w := z - (b.1 + (δ : ℂ))
        have hw : ‖w‖ ≤ δ / 2 := by simpa [w, mem_closedBall, dist_eq_norm] using hz
        have hbz : b.1 - z = -((δ : ℂ) + w) := by simp [w]; ring
        have hre_dw : δ / 2 ≤ ((δ : ℂ) + w).re := by
          have hwre : -(δ / 2) ≤ w.re := by
            have := Complex.abs_re_le_norm w
            linarith [neg_le_of_abs_le (this.trans hw)]
          simp only [Complex.add_re, Complex.ofReal_re]
          linarith
        have hnorm_dw : ‖(δ : ℂ) + w‖ ≤ 3 * δ / 2 := by
          calc ‖(δ : ℂ) + w‖ ≤ ‖(δ : ℂ)‖ + ‖w‖ := norm_add_le _ _
            _ ≤ δ + δ / 2 := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]; linarith
            _ = 3 * δ / 2 := by ring
        have hsq_le : Complex.normSq ((δ : ℂ) + w) ≤ (9 / 4) * δ ^ 2 := by
          rw [Complex.normSq_eq_norm_sq]
          have h1 : ‖(δ : ℂ) + w‖ ^ 2 ≤ (3 * δ / 2) ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg ((δ : ℂ) + w)]) hnorm_dw
          linarith
        have hsq_pos : 0 < Complex.normSq ((δ : ℂ) + w) := by
          rw [Complex.normSq_pos]
          intro h0
          have := congrArg Complex.re h0
          simp only [Complex.zero_re] at this
          linarith
        have hinv_re : 2 / (9 * δ) ≤ -((b.1 - z)⁻¹).re := by
          rw [hbz, inv_neg, Complex.neg_re, neg_neg, Complex.inv_re]
          rw [div_le_div_iff₀ (by positivity) hsq_pos]
          nlinarith [hδ]
        exact mul_le_mul_of_nonneg_right hinv_re (h_bump_nonneg b z)
      · have h0 : bumpAt b z = 0 := by
          have : η b z = 0 := image_eq_zero_of_notMem_tsupport (fun hm ↦ hz (h_supp b hm))
          simpa [η] using this
        simp [h0]
    have hlow_int : 2 / (9 * δ) ≤ ∫ z, (-((b.1 - z)⁻¹).re) * bumpAt b z := by
      have hint1 : Integrable (fun z ↦ (2 / (9 * δ)) * bumpAt b z) :=
        (((bump b).integrable_normed.comp_sub_right (b.1 + (δ : ℂ))).const_mul _)
      have hint2 : Integrable (fun z ↦ (-((b.1 - z)⁻¹).re) * bumpAt b z) := by
        have : (fun z ↦ (-((b.1 - z)⁻¹).re) * bumpAt b z) =
            fun z ↦ -(((b.1 - z)⁻¹ * η b z).re) := by
          funext z; simp [η, Complex.mul_re]
        rw [this]
        exact (Complex.reCLM.integrable_comp hint).neg
      calc 2 / (9 * δ) = (2 / (9 * δ)) * ∫ z, bumpAt b z := by rw [h_bump_int b, mul_one]
        _ = ∫ z, (2 / (9 * δ)) * bumpAt b z := (integral_const_mul _ _).symm
        _ ≤ ∫ z, (-((b.1 - z)⁻¹).re) * bumpAt b z := integral_mono hint1 hint2 hpt_re
    calc 2 / (9 * Real.pi * δ) = Real.pi⁻¹ * (2 / (9 * δ)) := by
          field_simp [Real.pi_ne_zero, hδ.ne']
      _ ≤ Real.pi⁻¹ * ∫ z, (-((b.1 - z)⁻¹).re) * bumpAt b z := by gcongr
      _ = -(M b b).re := hre_eq.symm
      _ ≤ |(M b b).re| := neg_le_abs _
      _ ≤ ‖M b b‖ := Complex.abs_re_le_norm _
  have hM_off : ∀ a b : A, a ≠ b → ‖M a b‖ ≤ (Real.pi * r₀)⁻¹ := fun a b hab ↦ by
    simp only [M, cauchyTransform_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have hpt : ∀ z : ℂ, ‖(a.1 - z)⁻¹ * η b z‖ ≤ r₀⁻¹ * bumpAt b z := fun z ↦ by
      by_cases hz : z ∈ closedBall (b.1 + (δ : ℂ)) (δ / 2)
      · rw [norm_mul, norm_inv]
        have hη : ‖η b z‖ = bumpAt b z := by
          simp [η, abs_of_nonneg (h_bump_nonneg b z)]
        rw [hη]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hr₀ (h_dist_diff a b hab z hz))
          (h_bump_nonneg b z)
      · have h0 : η b z = 0 := image_eq_zero_of_notMem_tsupport (fun hm ↦ hz (h_supp b hm))
        have h0' : bumpAt b z = 0 := by simpa [η] using h0
        simp [h0, h0']
    have hint : Integrable (fun z ↦ r₀⁻¹ * bumpAt b z) :=
      ((bump b).integrable_normed.comp_sub_right (b.1 + (δ : ℂ))).const_mul _
    have hle := norm_integral_le_of_norm_le hint (Eventually.of_forall hpt)
    rw [integral_const_mul, h_bump_int b, mul_one] at hle
    calc Real.pi⁻¹ * ‖∫ z, (a.1 - z)⁻¹ * η b z‖ ≤ Real.pi⁻¹ * r₀⁻¹ := by gcongr
      _ = (Real.pi * r₀)⁻¹ := by rw [mul_inv]
  have hdom : ∀ a : A, ∑ b ∈ Finset.univ.erase a, ‖M a b‖ < ‖M a a‖ := fun a ↦ by
    have hsum : ∑ b ∈ Finset.univ.erase a, ‖M a b‖ ≤ (A.card : ℝ) * (Real.pi * r₀)⁻¹ := by
      calc ∑ b ∈ Finset.univ.erase a, ‖M a b‖
          ≤ ∑ _b ∈ Finset.univ.erase a, (Real.pi * r₀)⁻¹ :=
            Finset.sum_le_sum fun b hb ↦ hM_off a b (Finset.ne_of_mem_erase hb).symm
        _ = ((Finset.univ.erase a).card : ℝ) * (Real.pi * r₀)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (A.card : ℝ) * (Real.pi * r₀)⁻¹ := by
            gcongr
            exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_coe A)
    have hgt : (A.card : ℝ) * (Real.pi * r₀)⁻¹ < 2 / (9 * Real.pi * δ) := by
      have h1 : 2 / (9 * Real.pi * δ) = (16 / 9) * ((A.card : ℝ) + 1) * (Real.pi * r₀)⁻¹ := by
        simp only [δ]
        field_simp [Real.pi_ne_zero, hr₀.ne']
        ring
      rw [h1]
      have hinv_pos : 0 < (Real.pi * r₀)⁻¹ := by positivity
      have hcard_nn : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
      nlinarith
    exact hsum.trans_lt (hgt.trans_le (hM_diag a))
  let L : (A → ℂ) →ₗ[ℂ] (A → ℂ) :=
    { toFun := fun c a ↦ ∑ b : A, M a b * c b
      map_add' := fun c₁ c₂ ↦ funext fun a ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ funext fun a ↦ by
        simp [Finset.mul_sum, mul_left_comm] }
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hcne
    have hex : ∃ a : A, c a ≠ 0 := by
      by_contra hall; push Not at hall; exact hcne (funext hall)
    obtain ⟨a₁, ha₁⟩ := hex
    obtain ⟨a₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun a : A ↦ ‖c a‖)
      ⟨a₁, Finset.mem_univ a₁⟩
    have ha₀_pos : 0 < ‖c a₀‖ :=
      (norm_pos_iff.mpr ha₁).trans_le (hmax a₁ (Finset.mem_univ a₁))
    have hrow : M a₀ a₀ * c a₀ = - ∑ b ∈ Finset.univ.erase a₀, M a₀ b * c b := by
      have h0 : ∑ b : A, M a₀ b * c b = 0 := congrFun hc a₀
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)] at h0
      exact eq_neg_of_add_eq_zero_left h0
    have hle : ‖M a₀ a₀‖ * ‖c a₀‖ ≤ (∑ b ∈ Finset.univ.erase a₀, ‖M a₀ b‖) * ‖c a₀‖ := by
      calc ‖M a₀ a₀‖ * ‖c a₀‖ = ‖M a₀ a₀ * c a₀‖ := (norm_mul _ _).symm
        _ = ‖∑ b ∈ Finset.univ.erase a₀, M a₀ b * c b‖ := by rw [hrow, norm_neg]
        _ ≤ ∑ b ∈ Finset.univ.erase a₀, ‖M a₀ b * c b‖ := norm_sum_le _ _
        _ ≤ ∑ b ∈ Finset.univ.erase a₀, ‖M a₀ b‖ * ‖c a₀‖ :=
          Finset.sum_le_sum fun b _ ↦ by rw [norm_mul]; gcongr; exact hmax b (Finset.mem_univ b)
        _ = (∑ b ∈ Finset.univ.erase a₀, ‖M a₀ b‖) * ‖c a₀‖ := (Finset.sum_mul _ _ _).symm
    have hlt := hdom a₀
    nlinarith
  let e : (A → ℂ) ≃ₗ[ℂ] (A → ℂ) :=
    LinearEquiv.ofBijective L ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let invMat : A → A → ℂ := fun b a ↦ e.symm (Pi.single a 1) b
  have he_symm_eq : ∀ v : A → ℂ, ∀ b : A, e.symm v b = ∑ a : A, invMat b a * v a := fun v b ↦ by
    have hv : v = ∑ a : A, v a • Pi.single a (1 : ℂ) := by
      ext x; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, invMat, mul_comm]
  refine ⟨⟨η, h_cd, h_cpt, h_tsupp, invMat, fun b c ↦ ?_, fun a d ↦ ?_⟩⟩
  · have h1 := he_symm_eq (e (Pi.single c (1 : ℂ))) b
    have h2 := congrFun (e.symm_apply_apply (Pi.single c (1 : ℂ))) b
    rw [h2] at h1
    have hL : ∀ a : A, e (Pi.single c (1 : ℂ)) a = M a c := fun a ↦ by
      change L (Pi.single c (1 : ℂ)) a = M a c
      simp [L, Pi.single_apply]
    simp_rw [hL] at h1
    rw [← h1, Pi.single_apply]
  · have h1 := congrFun (e.apply_symm_apply (Pi.single d (1 : ℂ))) a
    change L (e.symm (Pi.single d (1 : ℂ))) a = (Pi.single d (1 : ℂ) : A → ℂ) a at h1
    simpa [L, invMat, M, Pi.single_apply] using h1

/-! ### 5. Pole-Fixing Beltrami Family -/

private theorem norm_coe_le_norm_holder {R : ℝ}
    (f : supportedHolderSubmodule (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R)) (z : ℂ) :
    ‖(f : HolderSpace alphaHalf ℂ ℂ) z‖ ≤ ‖f‖ := by
  rw [← HolderSpace.toBoundedContinuousFunction_apply]
  exact (f.1.toBoundedContinuousFunction.norm_coe_le_norm z).trans
    f.1.norm_toBoundedContinuousFunction_le

/-- Given `B : PoleFixingBumps A` and a smooth compactly supported perturbation `μ₀` away from `A`,
produces for small `t > 0` global `C¹` homeomorphisms `w t : ℂ → ℂ` solving `\bar∂ w = μ ∂ w`
with `w t a = a` for every `a ∈ A`, quadratic remainder bounds on `c t` and `deriv (w t) a`, and
holomorphic extension across `∞` with derivative `1`. -/
theorem exists_poleFixing_beltrami_family (A : Finset ℂ) (B : PoleFixingBumps A)
    {μ₀ : ℂ → ℂ} (hμ₀_cd : ContDiff ℝ ∞ μ₀) (hμ₀_cpt : HasCompactSupport μ₀)
    (hμ₀_supp : tsupport μ₀ ⊆ (A : Set ℂ)ᶜ) :
    let c₀ : A → ℂ := fun b ↦ -∑ a : A, B.invMatrix b a * cauchyTransform μ₀ a.1
    ∃ (t₀ R δ₀ K : ℝ) (w : ℝ → ℂ → ℂ) (c : ℝ → A → ℂ) (μ : ℝ → ℂ → ℂ),
      0 < t₀ ∧ 0 < R ∧ 0 < δ₀ ∧ 0 < K ∧
      (∀ t ∈ Ioo 0 t₀,
        (μ t = fun z ↦ (t : ℂ) * μ₀ z + ∑ b : A, c t b * B.η b z) ∧
        (∀ b : A, ‖c t b - (t : ℂ) * c₀ b‖ ≤ K * t ^ 2) ∧
        (∀ z : ℂ, ‖z‖ > R → μ t z = 0) ∧
        (∀ a ∈ A, ∀ z ∈ ball a δ₀, μ t z = 0) ∧
        (∀ z : ℂ, ‖μ t z‖ ≤ K * t) ∧
        (∀ z : ℂ, ‖μ t z‖ ≤ 2⁻¹) ∧
        ContDiff ℝ 1 (w t) ∧
        (∀ z₁ z₂ : ℂ, 2⁻¹ * ‖z₁ - z₂‖ ≤ ‖w t z₁ - w t z₂‖) ∧
        Function.Bijective (w t) ∧
        Continuous (Function.invFun (w t)) ∧
        (∀ z : ℂ, conjWirtingerDeriv (w t) z 1 = μ t z * wirtingerDeriv (w t) z 1) ∧
        (∀ z : ℂ, wirtingerDeriv (w t) z 1 ≠ 0) ∧
        (∀ a ∈ A, w t a = a) ∧
        (∀ a ∈ A, DifferentiableOn ℂ (w t) (ball a δ₀)) ∧
        (∀ a ∈ A, ‖deriv (w t) a -
          (1 - (Real.pi : ℂ)⁻¹ * ∫ z, ((a - z) ^ 2)⁻¹ * μ t z)‖ ≤ K * t ^ 2) ∧
        (let W : ℂ → ℂ := fun u ↦ if u = 0 then 0 else (w t u⁻¹)⁻¹
         DifferentiableOn ℂ W (ball (0 : ℂ) (1 / (2 * R))) ∧ W 0 = 0 ∧ deriv W 0 = 1 ∧
         ∀ u ∈ ball (0 : ℂ) (1 / (2 * R)) \ {0}, w t u⁻¹ ≠ 0)) := by
  classical
  set c₀ : A → ℂ := fun b ↦ -∑ a : A, B.invMatrix b a * cauchyTransform μ₀ a.1
  -- Common compact support radius `R ≥ 1` and uniform pole clearance `δ₀ > 0`.
  have hK_cpt : IsCompact (tsupport μ₀ ∪ ⋃ b : A, tsupport (B.η b)) :=
    hμ₀_cpt.isCompact.union (isCompact_iUnion fun b ↦ (B.hasCompactSupport b).isCompact)
  obtain ⟨R₁, hR₁⟩ := hK_cpt.isBounded.subset_closedBall (0 : ℂ)
  set R : ℝ := max 1 R₁
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
  have htsupp_μ₀ : tsupport μ₀ ⊆ closedBall (0 : ℂ) R :=
    (subset_union_left.trans hR₁).trans (closedBall_subset_closedBall (le_max_right _ _))
  have htsupp_η : ∀ b : A, tsupport (B.η b) ⊆ closedBall (0 : ℂ) R := fun b ↦
    ((subset_iUnion (fun b : A ↦ tsupport (B.η b)) b).trans
      subset_union_right |>.trans hR₁).trans (closedBall_subset_closedBall (le_max_right _ _))
  have hK_disj : ∀ a ∈ A, a ∉ tsupport μ₀ ∪ ⋃ b : A, tsupport (B.η b) := fun a ha hmem ↦ by
    rcases hmem with h1 | h2
    · exact hμ₀_supp h1 ha
    · obtain ⟨b, hb⟩ := mem_iUnion.mp h2
      exact B.tsupport_subset b hb ha
  have hδ₀_ex : ∃ δ₀ > 0, ∀ a ∈ A,
      Disjoint (ball a δ₀) (tsupport μ₀ ∪ ⋃ b : A, tsupport (B.η b)) := by
    have hper : ∀ a : A, ∃ r > 0,
        Disjoint (ball a.1 r) (tsupport μ₀ ∪ ⋃ b : A, tsupport (B.η b)) := fun a ↦ by
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hK_cpt.isClosed.isOpen_compl a.1
        (hK_disj a.1 a.2)
      exact ⟨r, hr, disjoint_left.mpr fun z hz1 hz2 ↦ hsub hz1 hz2⟩
    choose r hr hdisj using hper
    by_cases hA : (Finset.univ : Finset A).Nonempty
    · obtain ⟨a₀, -, hmin⟩ := Finset.exists_min_image Finset.univ r hA
      refine ⟨r a₀, hr a₀, fun a ha ↦ ?_⟩
      exact (hdisj ⟨a, ha⟩).mono_left (ball_subset_ball (hmin ⟨a, ha⟩ (Finset.mem_univ _)))
    · refine ⟨1, one_pos, fun a ha ↦ ?_⟩
      exfalso; exact hA ⟨⟨a, ha⟩, Finset.mem_univ _⟩
  obtain ⟨δ₀, hδ₀, hδ₀_disj⟩ := hδ₀_ex
  -- Embed `μ₀` and `B.η b` into `supportedHolderSubmodule alphaHalf (closedBall 0 R)`.
  let μ₀H : supportedHolderSubmodule (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R) :=
    toSupportedHolder (hμ₀_cd.of_le (by simp)) ((subset_tsupport _).trans htsupp_μ₀)
  let ηH : A → supportedHolderSubmodule (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R) := fun b ↦
    toSupportedHolder ((B.contDiff b).of_le (by simp)) ((subset_tsupport _).trans (htsupp_η b))
  let μH : ℝ → (A → ℂ) → supportedHolderSubmodule (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R) :=
    fun t c ↦ t • μ₀H + ∑ b : A, smulC (c b) (ηH b)
  have hμH_apply : ∀ t c z, ((μH t c : supportedHolderSubmodule (Y := ℂ) alphaHalf
      (closedBall (0 : ℂ) R)) : HolderSpace alphaHalf ℂ ℂ) z =
      (t : ℂ) * μ₀ z + ∑ b : A, c b * B.η b z := fun t c z ↦ by
    have hsum : ∀ (S : Finset A),
        (((∑ b ∈ S, smulC (c b) (ηH b) : supportedHolderSubmodule (Y := ℂ) alphaHalf
          (closedBall (0 : ℂ) R)) : HolderSpace alphaHalf ℂ ℂ) z) =
        ∑ b ∈ S, c b * B.η b z := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => simp
      | insert b S hb ih =>
        rw [Finset.sum_insert hb, Finset.sum_insert hb, Submodule.coe_add, HolderSpace.add_apply,
          smulC_apply, toSupportedHolder_apply, ih]
    simp only [μH, μ₀H, Submodule.coe_add, Submodule.coe_smul, HolderSpace.add_apply,
      HolderSpace.smul_apply, toSupportedHolder_apply, Complex.real_smul, hsum]
  -- Bounds on `ev`, `B.invMatrix`, and `μH`.
  set Cη : ℝ := (∑ b : A, ‖ηH b‖) + 1
  have hCη : 0 < Cη := by
    have : 0 ≤ ∑ b : A, ‖ηH b‖ := Finset.sum_nonneg fun b _ ↦ norm_nonneg _
    linarith
  have hμH_diff : ∀ t c₁ c₂, ‖μH t c₁ - μH t c₂‖ ≤ Cη * ‖c₁ - c₂‖ := fun t c₁ c₂ ↦ by
    have hsub : μH t c₁ - μH t c₂ = ∑ b : A, smulC (c₁ b - c₂ b) (ηH b) := by
      simp only [μH, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, smulC_sub]
    rw [hsub]
    calc ‖∑ b : A, smulC (c₁ b - c₂ b) (ηH b)‖
        ≤ ∑ b : A, ‖smulC (c₁ b - c₂ b) (ηH b)‖ := norm_sum_le _ _
      _ ≤ ∑ b : A, ‖c₁ b - c₂ b‖ * ‖ηH b‖ :=
          Finset.sum_le_sum fun b _ ↦ norm_smulC_le _ _
      _ ≤ ∑ b : A, ‖c₁ - c₂‖ * ‖ηH b‖ :=
          Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right
            (by simpa using norm_le_pi_norm (c₁ - c₂) b) (norm_nonneg _)
      _ = (∑ b : A, ‖ηH b‖) * ‖c₁ - c₂‖ := by rw [← Finset.mul_sum, mul_comm]
      _ ≤ Cη * ‖c₁ - c₂‖ := by gcongr; simp [Cη]
  have hμH_norm : ∀ {t : ℝ}, 0 ≤ t → ∀ c : A → ℂ,
      ‖μH t c‖ ≤ t * ‖μ₀H‖ + Cη * ‖c‖ := fun {t} ht c ↦ by
    have h0 : μH t 0 = t • μ₀H := by
      simp only [μH]
      have : ∑ b : A, smulC ((0 : A → ℂ) b) (ηH b) = 0 := by
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        apply Subtype.ext; apply HolderSpace.ext; intro z
        simp [smulC_apply]
      rw [this, add_zero]
    calc ‖μH t c‖ = ‖μH t 0 + (μH t c - μH t 0)‖ := by rw [add_sub_cancel]
      _ ≤ ‖μH t 0‖ + ‖μH t c - μH t 0‖ := norm_add_le _ _
      _ ≤ ‖t • μ₀H‖ + Cη * ‖c - 0‖ := add_le_add (by rw [h0]) (hμH_diff t c 0)
      _ = t * ‖μ₀H‖ + Cη * ‖c‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, sub_zero]
  -- Bound on Cauchy evaluation at poles `a ∈ A`.
  let ev : supportedHolderSubmodule (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R) → (A → ℂ) :=
    fun f a ↦ cauchyTransform (f : HolderSpace alphaHalf ℂ ℂ) a.1
  have hev_bound : ∃ Cev > 0, ∀ f, ‖ev f‖ ≤ Cev * ‖f‖ := by
    have hper : ∀ a : A, ∃ Ka > 0, ∀ f : supportedHolderSubmodule (Y := ℂ) alphaHalf
        (closedBall (0 : ℂ) R), ‖ev f a‖ ≤ Ka * ‖f‖ := fun a ↦ by
      have hloc : IntegrableOn (fun z : ℂ ↦ ‖(a.1 - z)⁻¹‖) (closedBall (0 : ℂ) R) :=
        ((Complex.locallyIntegrable_sub_inv a.1).integrableOn_isCompact
          (isCompact_closedBall 0 R)).norm
      set Ka := Real.pi⁻¹ * (∫ z in closedBall (0 : ℂ) R, ‖(a.1 - z)⁻¹‖) + 1
      have hKa : 0 < Ka := by
        have : 0 ≤ ∫ z in closedBall (0 : ℂ) R, ‖(a.1 - z)⁻¹‖ :=
          setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ norm_nonneg _
        positivity
      refine ⟨Ka, hKa, fun f ↦ ?_⟩
      simp only [ev, cauchyTransform_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      have hset : (∫ z, (a.1 - z)⁻¹ * (f : HolderSpace alphaHalf ℂ ℂ) z) =
          ∫ z in closedBall (0 : ℂ) R, (a.1 - z)⁻¹ * (f : HolderSpace alphaHalf ℂ ℂ) z := by
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_
        rw [mem_supportedHolderSubmodule_iff.mp f.2 z hz, mul_zero]
      rw [hset]
      have hle : ‖∫ z in closedBall (0 : ℂ) R, (a.1 - z)⁻¹ *
            (f : HolderSpace alphaHalf ℂ ℂ) z‖ ≤
          ∫ z in closedBall (0 : ℂ) R, ‖(a.1 - z)⁻¹‖ * ‖f‖ :=
        norm_integral_le_of_norm_le (hloc.mul_const ‖f‖) (Eventually.of_forall fun z ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_coe_le_norm_holder f z) (norm_nonneg _))
      rw [integral_mul_const] at hle
      calc Real.pi⁻¹ * ‖∫ z in closedBall (0 : ℂ) R, (a.1 - z)⁻¹ *
              (f : HolderSpace alphaHalf ℂ ℂ) z‖
          ≤ Real.pi⁻¹ * ((∫ z in closedBall (0 : ℂ) R, ‖(a.1 - z)⁻¹‖) * ‖f‖) := by gcongr
        _ ≤ Ka * ‖f‖ := by
          simp only [Ka]; nlinarith [norm_nonneg f]
    choose Ka hKa hKbound using hper
    have hCev_pos : 0 < (∑ a : A, Ka a) + 1 := by
      have : 0 ≤ ∑ a : A, Ka a := Finset.sum_nonneg fun a _ ↦ (hKa a).le
      linarith
    refine ⟨(∑ a : A, Ka a) + 1, hCev_pos, fun f ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hCev_pos.le (norm_nonneg f))]
    intro a
    refine (hKbound a f).trans ?_
    gcongr
    have hle : Ka a ≤ ∑ x : A, Ka x :=
      Finset.single_le_sum (fun x _ ↦ (hKa x).le) (Finset.mem_univ a)
    linarith
  obtain ⟨Cev, hCev, hev_le⟩ := hev_bound
  have hev_sub : ∀ f g, ev (f - g) = ev f - ev g := fun f g ↦ funext fun a ↦ by
    have hsub : ((f - g : supportedHolderSubmodule (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R)) :
        HolderSpace alphaHalf ℂ ℂ) =
        (f : HolderSpace alphaHalf ℂ ℂ) - (g : HolderSpace alphaHalf ℂ ℂ) := rfl
    have hc : ∀ k : supportedHolderSubmodule (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R),
        HasCompactSupport (k : HolderSpace alphaHalf ℂ ℂ) := fun k ↦
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
        (support_subset_of_mem_supportedHolderSubmodule k.2)
    have hadd := cauchyTransform_add (f - g).1.continuous (hc (f - g)) g.1.continuous (hc g)
    have hf_eq : ((f - g : supportedHolderSubmodule (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R)) :
        HolderSpace alphaHalf ℂ ℂ) + (g : HolderSpace alphaHalf ℂ ℂ) =
        (f : HolderSpace alphaHalf ℂ ℂ) := by
      ext z; simp
    have h1 := congrFun hadd a.1
    rw [show (((f - g : supportedHolderSubmodule (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R)) :
        HolderSpace alphaHalf ℂ ℂ) : ℂ → ℂ) + ((g : HolderSpace alphaHalf ℂ ℂ) : ℂ → ℂ) =
        ((f : HolderSpace alphaHalf ℂ ℂ) : ℂ → ℂ) from funext fun z ↦ by
      simp [Pi.add_apply]] at h1
    simp only [ev, Pi.sub_apply, Pi.add_apply] at h1 ⊢
    linear_combination -h1
  -- Inverse matrix linear map `Minv : (A → ℂ) → (A → ℂ)`.
  let Minv : (A → ℂ) → (A → ℂ) := fun v b ↦ ∑ a : A, B.invMatrix b a * v a
  set Cinv : ℝ := (∑ b : A, ∑ a : A, ‖B.invMatrix b a‖) + 1
  have hCinv : 0 < Cinv := by
    have : 0 ≤ ∑ b : A, ∑ a : A, ‖B.invMatrix b a‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hMinv_le : ∀ v : A → ℂ, ‖Minv v‖ ≤ Cinv * ‖v‖ := fun v ↦ by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro b
    calc ‖∑ a : A, B.invMatrix b a * v a‖
        ≤ ∑ a : A, ‖B.invMatrix b a * v a‖ := norm_sum_le _ _
      _ ≤ ∑ a : A, ‖B.invMatrix b a‖ * ‖v‖ :=
        Finset.sum_le_sum fun a _ ↦ by rw [norm_mul]; gcongr; exact norm_le_pi_norm v a
      _ = (∑ a : A, ‖B.invMatrix b a‖) * ‖v‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ Cinv * ‖v‖ := by
        gcongr
        have h1 : ∑ a : A, ‖B.invMatrix b a‖ ≤ ∑ b' : A, ∑ a : A, ‖B.invMatrix b' a‖ :=
          Finset.single_le_sum (fun b' _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            (Finset.mem_univ b)
        linarith
  have hMinv_sub : ∀ v₁ v₂ : A → ℂ, Minv (v₁ - v₂) = Minv v₁ - Minv v₂ := fun v₁ v₂ ↦
    funext fun b ↦ by simp [Minv, mul_sub, Finset.sum_sub_distrib]
  -- Constants for the pole-fixing Banach contraction.
  set MR : ℝ := beltramiConst hR.le
  have hMR : 0 < MR := beltramiConst_pos hR.le
  set GR : ℝ := globalDerivConst hR.le
  have hGR : 1 ≤ GR := globalDerivConst_ge_one hR.le
  set S : ℝ := ‖μ₀H‖ + Cη * (‖c₀‖ + 1) + 1
  have hS : 0 < S := by positivity
  set K₁ : ℝ := 2 * Cinv * Cev * MR * S ^ 2 + 1
  have hK₁ : 0 < K₁ := by positivity
  -- Threshold `t₀ > 0` small enough for all contractions and global diffeomorphism bounds.
  set t₀ : ℝ := min (min (1 / (4 * MR * S)) (1 / (8 * Cinv * Cev * MR * S * Cη)))
    (min (1 / (4 * GR * S)) (min (1 / K₁) (1 / (8 * S))))
  have ht₀ : 0 < t₀ := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have ht_MR : ∀ t ∈ Ioo 0 t₀, MR * (t * S) ≤ 4⁻¹ := fun t ht ↦ by
    have h1 : t < 1 / (4 * MR * S) := ht.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have h2 : t * (4 * MR * S) < 1 := (lt_div_iff₀ (by positivity)).mp h1
    linarith
  have ht_contr : ∀ t ∈ Ioo 0 t₀, 4 * Cinv * Cev * MR * (t * S) * Cη ≤ 2⁻¹ := fun t ht ↦ by
    have h1 : t < 1 / (8 * Cinv * Cev * MR * S * Cη) :=
      ht.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have h2 : t * (8 * Cinv * Cev * MR * S * Cη) < 1 := (lt_div_iff₀ (by positivity)).mp h1
    linarith
  have ht_GR : ∀ t ∈ Ioo 0 t₀, 2 * GR * (t * S) ≤ 2⁻¹ := fun t ht ↦ by
    have h1 : t < 1 / (4 * GR * S) := ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : t * (4 * GR * S) < 1 := (lt_div_iff₀ (by positivity)).mp h1
    linarith
  have ht_K₁ : ∀ t ∈ Ioo 0 t₀, K₁ * t ≤ 1 := fun t ht ↦ by
    have h1 : t < 1 / K₁ :=
      ht.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 : t * K₁ < 1 := (lt_div_iff₀ hK₁).mp h1
    linarith
  have ht_S : ∀ t ∈ Ioo 0 t₀, 2 * (t * S) ≤ 4⁻¹ := fun t ht ↦ by
    have h1 : t < 1 / (8 * S) :=
      ht.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 : t * (8 * S) < 1 := (lt_div_iff₀ (by positivity)).mp h1
    linarith
  -- Construct `c(t)` for `t ∈ Ioo 0 t₀` as the fixed point in `closedBall (t • c₀) (K₁ * t^2)`.
  have hex_c : ∀ t ∈ Ioo 0 t₀, ∃ ct : A → ℂ,
      ‖ct - t • c₀‖ ≤ K₁ * t ^ 2 ∧
      ev (beltramiSource hR.le (μH t ct)) = 0 := by
    intro t ht
    let rad : ℝ := K₁ * t ^ 2
    let Bball : Set (A → ℂ) := closedBall (t • c₀) rad
    have hB_complete : CompleteSpace Bball := isClosed_closedBall.completeSpace_coe
    have hB_nonempty : Nonempty Bball :=
      ⟨⟨t • c₀, mem_closedBall_self (by positivity)⟩⟩
    have hc_norm : ∀ c ∈ Bball, ‖μH t c‖ ≤ t * S := fun c hc ↦ by
      have hdist : ‖c - t • c₀‖ ≤ K₁ * t ^ 2 := by
        simpa [Bball, mem_closedBall, dist_eq_norm] using hc
      have hcn : ‖c‖ ≤ t * (‖c₀‖ + 1) := by
        calc ‖c‖ = ‖t • c₀ + (c - t • c₀)‖ := by rw [add_sub_cancel]
          _ ≤ ‖t • c₀‖ + ‖c - t • c₀‖ := norm_add_le _ _
          _ ≤ t * ‖c₀‖ + K₁ * t ^ 2 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]; linarith
          _ = t * (‖c₀‖ + K₁ * t) := by ring
          _ ≤ t * (‖c₀‖ + 1) := mul_le_mul_of_nonneg_left (by linarith [ht_K₁ t ht]) ht.1.le
      calc ‖μH t c‖ ≤ t * ‖μ₀H‖ + Cη * ‖c‖ := hμH_norm ht.1.le c
        _ ≤ t * ‖μ₀H‖ + Cη * (t * (‖c₀‖ + 1)) := by gcongr
        _ = t * (‖μ₀H‖ + Cη * (‖c₀‖ + 1)) := by ring
        _ ≤ t * S := mul_le_mul_of_nonneg_left (by simp only [S]; linarith) ht.1.le
    let Φraw : (A → ℂ) → (A → ℂ) := fun c ↦
      t • c₀ - Minv (ev (beltramiSource hR.le (μH t c) - μH t c))
    have hΦ_maps : ∀ c ∈ Bball, Φraw c ∈ Bball := fun c hc ↦ by
      rw [mem_closedBall, dist_eq_norm]
      have hμc : MR * ‖μH t c‖ ≤ 4⁻¹ :=
        (mul_le_mul_of_nonneg_left (hc_norm c hc) hMR.le).trans (ht_MR t ht)
      have hsub : Φraw c - t • c₀ = -Minv (ev (beltramiSource hR.le (μH t c) - μH t c)) := by
        simp [Φraw]
      rw [hsub, norm_neg]
      calc ‖Minv (ev (beltramiSource hR.le (μH t c) - μH t c))‖
          ≤ Cinv * ‖ev (beltramiSource hR.le (μH t c) - μH t c)‖ := hMinv_le _
        _ ≤ Cinv * (Cev * ‖beltramiSource hR.le (μH t c) - μH t c‖) := by
          gcongr; exact hev_le _
        _ ≤ Cinv * (Cev * (2 * MR * ‖μH t c‖ ^ 2)) := by
          gcongr; exact norm_beltramiSource_sub_le hR.le hμc
        _ ≤ Cinv * (Cev * (2 * MR * (t * S) ^ 2)) := by
          gcongr; exact hc_norm c hc
        _ = (2 * Cinv * Cev * MR * S ^ 2) * t ^ 2 := by ring
        _ ≤ rad := by
          simp only [rad, K₁]; nlinarith [sq_nonneg t]
    let Φ : Bball → Bball := fun c ↦ ⟨Φraw c.1, hΦ_maps c.1 c.2⟩
    have hΦ_contr : ContractingWith (⟨2⁻¹, by positivity⟩ : ℝ≥0) Φ := by
      refine ⟨by change (2 : ℝ)⁻¹ < 1; norm_num, LipschitzWith.of_dist_le_mul fun c₁ c₂ ↦ ?_⟩
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      change ‖Φraw c₁.1 - Φraw c₂.1‖ ≤ 2⁻¹ * ‖c₁.1 - c₂.1‖
      have hμ₁ : MR * ‖μH t c₁.1‖ ≤ 4⁻¹ :=
        (mul_le_mul_of_nonneg_left (hc_norm c₁.1 c₁.2) hMR.le).trans (ht_MR t ht)
      have hμ₂ : MR * ‖μH t c₂.1‖ ≤ 4⁻¹ :=
        (mul_le_mul_of_nonneg_left (hc_norm c₂.1 c₂.2) hMR.le).trans (ht_MR t ht)
      have hdiff_eq : Φraw c₁.1 - Φraw c₂.1 =
          -Minv (ev ((beltramiSource hR.le (μH t c₁.1) - μH t c₁.1) -
            (beltramiSource hR.le (μH t c₂.1) - μH t c₂.1))) := by
        simp only [Φraw, hev_sub, hMinv_sub]; abel
      rw [hdiff_eq, norm_neg]
      have hmax_le : max ‖μH t c₁.1‖ ‖μH t c₂.1‖ ≤ t * S :=
        max_le (hc_norm c₁.1 c₁.2) (hc_norm c₂.1 c₂.2)
      have ht0 : 0 ≤ t := ht.1.le
      calc ‖Minv (ev ((beltramiSource hR.le (μH t c₁.1) - μH t c₁.1) -
              (beltramiSource hR.le (μH t c₂.1) - μH t c₂.1)))‖
          ≤ Cinv * (Cev * ‖(beltramiSource hR.le (μH t c₁.1) - μH t c₁.1) -
              (beltramiSource hR.le (μH t c₂.1) - μH t c₂.1)‖) :=
            (hMinv_le _).trans (by gcongr; exact hev_le _)
        _ ≤ Cinv * (Cev * (4 * MR * max ‖μH t c₁.1‖ ‖μH t c₂.1‖ *
              ‖μH t c₁.1 - μH t c₂.1‖)) := by
            gcongr; exact (norm_beltramiSource_diff_le hR.le hμ₁ hμ₂).2
        _ ≤ Cinv * (Cev * (4 * MR * (t * S) * (Cη * ‖c₁.1 - c₂.1‖))) := by
            gcongr
            · exact hμH_diff t c₁.1 c₂.1
        _ = (4 * Cinv * Cev * MR * (t * S) * Cη) * ‖c₁.1 - c₂.1‖ := by ring
        _ ≤ 2⁻¹ * ‖c₁.1 - c₂.1‖ := by gcongr; exact ht_contr t ht
    let cfix := ContractingWith.fixedPoint Φ hΦ_contr
    have hfix : Φraw cfix.1 = cfix.1 :=
      congrArg Subtype.val (ContractingWith.fixedPoint_isFixedPt hΦ_contr)
    have hcfix_mem : ‖cfix.1 - t • c₀‖ ≤ K₁ * t ^ 2 := by
      simpa only [Bball, rad, mem_closedBall, dist_eq_norm] using cfix.2
    refine ⟨cfix.1, hcfix_mem, ?_⟩
    -- Prove `ev (beltramiSource (μH t cfix.1)) = 0` from `cfix.1 = Φraw cfix.1`.
    have hsum_cont_cpt : ∀ (Tset : Finset A),
        Continuous (fun z ↦ ∑ x ∈ Tset, cfix.1 x * B.η x z) ∧
        HasCompactSupport (fun z ↦ ∑ x ∈ Tset, cfix.1 x * B.η x z) := fun Tset ↦ by
      induction Tset using Finset.induction_on with
      | empty => simpa using ⟨continuous_const, HasCompactSupport.zero⟩
      | insert b Tset hb ih =>
        have hfn : (fun z ↦ ∑ x ∈ insert b Tset, cfix.1 x * B.η x z) =
            (fun z ↦ cfix.1 b * B.η b z) + (fun z ↦ ∑ x ∈ Tset, cfix.1 x * B.η x z) :=
          funext fun z ↦ Finset.sum_insert hb
        rw [hfn]
        exact ⟨(continuous_const.mul (B.contDiff b).continuous).add ih.1,
          (B.hasCompactSupport b).mul_left.add ih.2⟩
    have hev_μH : ∀ a : A, ev (μH t cfix.1) a =
        (t : ℂ) * cauchyTransform μ₀ a.1 + ∑ b : A, cauchyTransform (B.η b) a.1 * cfix.1 b := by
      intro a
      have h_eq : ((μH t cfix.1 : supportedHolderSubmodule (Y := ℂ) alphaHalf
          (closedBall (0 : ℂ) R)) : HolderSpace alphaHalf ℂ ℂ) =
          fun z ↦ (t : ℂ) * μ₀ z + ∑ b : A, cfix.1 b * B.η b z :=
        funext (hμH_apply t cfix.1)
      change cauchyTransform ((μH t cfix.1 : supportedHolderSubmodule (Y := ℂ) alphaHalf
          (closedBall (0 : ℂ) R)) : HolderSpace alphaHalf ℂ ℂ) a.1 = _
      rw [h_eq]
      have hsum_T : ∀ (Tset : Finset A),
          cauchyTransform (fun z ↦ ∑ b ∈ Tset, cfix.1 b * B.η b z) a.1 =
          ∑ b ∈ Tset, cauchyTransform (B.η b) a.1 * cfix.1 b := fun Tset ↦ by
        induction Tset using Finset.induction_on with
        | empty => simp [cauchyTransform_apply]
        | insert b Tset hb ih =>
          have hf1 : Continuous fun z ↦ cfix.1 b * B.η b z :=
            continuous_const.mul (B.contDiff b).continuous
          have hf1c : HasCompactSupport fun z ↦ cfix.1 b * B.η b z :=
            (B.hasCompactSupport b).mul_left
          have hfn : (fun z ↦ ∑ x ∈ insert b Tset, cfix.1 x * B.η x z) =
              (fun z ↦ cfix.1 b * B.η b z) + (fun z ↦ ∑ x ∈ Tset, cfix.1 x * B.η x z) :=
            funext fun z ↦ Finset.sum_insert hb
          rw [hfn, cauchyTransform_add hf1 hf1c (hsum_cont_cpt Tset).1 (hsum_cont_cpt Tset).2,
            Pi.add_apply, ih, Finset.sum_insert hb]
          congr 1
          have hsm := congrFun (cauchyTransform_smul (cfix.1 b) (B.η b)) a.1
          rw [show (fun z ↦ cfix.1 b * B.η b z) = cfix.1 b • B.η b from rfl, hsm,
            Pi.smul_apply, smul_eq_mul, mul_comm]
      have hfn : (fun z ↦ (t : ℂ) * μ₀ z + ∑ b : A, cfix.1 b * B.η b z) =
          (fun z ↦ (t : ℂ) * μ₀ z) + (fun z ↦ ∑ b : A, cfix.1 b * B.η b z) := rfl
      have htmc : Continuous fun z ↦ (t : ℂ) * μ₀ z := continuous_const.mul hμ₀_cd.continuous
      have htmcpt : HasCompactSupport fun z ↦ (t : ℂ) * μ₀ z := hμ₀_cpt.mul_left
      rw [hfn, cauchyTransform_add htmc htmcpt
        (hsum_cont_cpt Finset.univ).1 (hsum_cont_cpt Finset.univ).2, Pi.add_apply, hsum_T]
      congr 1
      have hsm := congrFun (cauchyTransform_smul (t : ℂ) μ₀) a.1
      rw [show (fun z ↦ (t : ℂ) * μ₀ z) = (t : ℂ) • μ₀ from rfl, hsm, Pi.smul_apply, smul_eq_mul]
    funext a
    set rem := beltramiSource hR.le (μH t cfix.1) - μH t cfix.1
    have hsplit : ev (beltramiSource hR.le (μH t cfix.1)) a = ev (μH t cfix.1) a + ev rem a := by
      have h1 := congrFun (hev_sub (beltramiSource hR.le (μH t cfix.1)) (μH t cfix.1)) a
      simp only [Pi.sub_apply] at h1
      linear_combination -h1
    rw [hsplit, hev_μH a]
    have hcfix_b : ∀ b : A, cfix.1 b =
        -∑ a' : A, B.invMatrix b a' * ((t : ℂ) * cauchyTransform μ₀ a'.1 + ev rem a') := by
      intro b
      have h1 := congrFun hfix.symm b
      simp only [Φraw, Minv, c₀, Pi.sub_apply, Pi.smul_apply, Complex.real_smul] at h1
      change cfix.1 b = (t : ℂ) * (-∑ a' : A, B.invMatrix b a' * cauchyTransform μ₀ a'.1) -
        ∑ a' : A, B.invMatrix b a' * ev rem a' at h1
      rw [h1, mul_neg, Finset.mul_sum, sub_eq_add_neg, ← neg_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      ring
    simp_rw [hcfix_b, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ a' : A,
        ∑ b : A, cauchyTransform (B.η b) a.1 *
          (B.invMatrix b a' * ((t : ℂ) * cauchyTransform μ₀ a'.1 + ev rem a')) =
        if a = a' then (t : ℂ) * cauchyTransform μ₀ a'.1 + ev rem a' else 0 := fun a' ↦ by
      have hfac : (∑ b : A, cauchyTransform (B.η b) a.1 *
          (B.invMatrix b a' * ((t : ℂ) * cauchyTransform μ₀ a'.1 + ev rem a'))) =
          (∑ b : A, cauchyTransform (B.η b) a.1 * B.invMatrix b a') *
            ((t : ℂ) * cauchyTransform μ₀ a'.1 + ev rem a') := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hfac, B.right_inv a a']
      split_ifs <;> simp
    simp_rw [hinner]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
    ring
  -- Assemble the family `c`, `μ`, `w` and the constant `K`.
  let c : ℝ → A → ℂ := fun t ↦ if ht : t ∈ Ioo 0 t₀ then (hex_c t ht).choose else 0
  let μ : ℝ → ℂ → ℂ := fun t z ↦ (t : ℂ) * μ₀ z + ∑ b : A, c t b * B.η b z
  let hSrc : ℝ → supportedHolderSubmodule (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R) :=
    fun t ↦ beltramiSource hR.le (μH t (c t))
  let w : ℝ → ℂ → ℂ := fun t z ↦
    z + cauchyTransform (hSrc t : HolderSpace alphaHalf ℂ ℂ) z
  set K : ℝ := max (max K₁ S) (2 * R ^ 2 / δ₀ ^ 2 * MR * S ^ 2 + 1)
  have hK : 0 < K := lt_of_lt_of_le hK₁ ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨t₀, R, δ₀, K, w, c, μ, ht₀, hR, hδ₀, hK, fun t ht ↦ ?_⟩
  have hc_spec : ‖c t - t • c₀‖ ≤ K₁ * t ^ 2 ∧ ev (hSrc t) = 0 := by
    simp only [c, hSrc, ht, ↓reduceDIte]
    exact (hex_c t ht).choose_spec
  have hct_norm : ‖c t‖ ≤ t * (‖c₀‖ + 1) := by
    calc ‖c t‖ = ‖t • c₀ + (c t - t • c₀)‖ := by rw [add_sub_cancel]
      _ ≤ ‖t • c₀‖ + ‖c t - t • c₀‖ := norm_add_le _ _
      _ ≤ t * ‖c₀‖ + K₁ * t ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]; linarith [hc_spec.1]
      _ = t * (‖c₀‖ + K₁ * t) := by ring
      _ ≤ t * (‖c₀‖ + 1) := mul_le_mul_of_nonneg_left (by linarith [ht_K₁ t ht]) ht.1.le
  have hμ_norm : ‖μH t (c t)‖ ≤ t * S := by
    calc ‖μH t (c t)‖ ≤ t * ‖μ₀H‖ + Cη * ‖c t‖ := hμH_norm ht.1.le (c t)
      _ ≤ t * ‖μ₀H‖ + Cη * (t * (‖c₀‖ + 1)) := by gcongr
      _ = t * (‖μ₀H‖ + Cη * (‖c₀‖ + 1)) := by ring
      _ ≤ t * S := mul_le_mul_of_nonneg_left (by simp only [S]; linarith) ht.1.le
  have hμ_MR : MR * ‖μH t (c t)‖ ≤ 4⁻¹ :=
    (mul_le_mul_of_nonneg_left hμ_norm hMR.le).trans (ht_MR t ht)
  have hh_norm : ‖hSrc t‖ ≤ 2 * (t * S) :=
    (norm_beltramiSource_le hR.le hμ_MR).trans (by gcongr)
  have hh_quarter : ‖hSrc t‖ ≤ 4⁻¹ := hh_norm.trans (ht_S t ht)
  have hμ_eq_H : ∀ z : ℂ, μ t z = ((μH t (c t) : supportedHolderSubmodule (Y := ℂ) alphaHalf
      (closedBall (0 : ℂ) R)) : HolderSpace alphaHalf ℂ ℂ) z := fun z ↦ (hμH_apply t (c t) z).symm
  obtain ⟨hT_cd, hT_bar, hT_fderiv⟩ := cauchyTransform_global_regularity hR (hSrc t)
  have hT_half : ∀ z : ℂ,
      ‖fderiv ℝ (cauchyTransform (hSrc t : HolderSpace alphaHalf ℂ ℂ)) z‖ ≤ 2⁻¹ :=
    fun z ↦ (hT_fderiv z).trans <| by
      calc GR * ‖hSrc t‖ ≤ GR * (2 * (t * S)) := by gcongr
        _ = 2 * GR * (t * S) := by ring
        _ ≤ 2⁻¹ := ht_GR t ht
  obtain ⟨hw_low, hw_bij, hw_inv_cont⟩ := global_diffeo_of_norm_fderiv_le_half hT_cd hT_half
  have hμ_zero_ball : ∀ a ∈ A, ∀ z ∈ ball a δ₀, μ t z = 0 := fun a ha z hz ↦ by
    have hnot : z ∉ tsupport μ₀ ∪ ⋃ b : A, tsupport (B.η b) :=
      disjoint_left.mp (hδ₀_disj a ha) hz
    have hμ₀0 : μ₀ z = 0 := image_eq_zero_of_notMem_tsupport (fun hm ↦ hnot (Or.inl hm))
    have hη0 : ∀ b : A, B.η b z = 0 := fun b ↦
      image_eq_zero_of_notMem_tsupport (fun hm ↦ hnot (Or.inr (mem_iUnion.mpr ⟨b, hm⟩)))
    simp [μ, hμ₀0, hη0]
  have hh_zero_ball : ∀ a ∈ A, ∀ z ∈ ball a δ₀, (hSrc t : HolderSpace alphaHalf ℂ ℂ) z = 0 :=
    fun a ha z hz ↦ beltramiSource_eq_zero_of_eq_zero hR.le hμ_MR
      (by rw [← hμ_eq_H, hμ_zero_ball a ha z hz])
  have hh_cpt : HasCompactSupport (hSrc t : HolderSpace alphaHalf ℂ ℂ) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
      (support_subset_of_mem_supportedHolderSubmodule (hSrc t).2)
  have hh_not_tsupp : ∀ a ∈ A, ∀ z ∈ ball a δ₀,
      z ∉ tsupport (hSrc t : HolderSpace alphaHalf ℂ ℂ) := fun a ha z hz ↦
    notMem_tsupport_iff_eventuallyEq.mpr <|
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) (hh_zero_ball a ha)
  have hw_bar_eq : ∀ z : ℂ, conjWirtingerDeriv (w t) z 1 = μ t z * wirtingerDeriv (w t) z 1 := by
    intro z
    have hTd : DifferentiableAt ℝ (cauchyTransform (hSrc t : HolderSpace alphaHalf ℂ ℂ)) z :=
      (hT_cd.differentiable one_ne_zero) z
    have hw_eq : w t = id + cauchyTransform (hSrc t : HolderSpace alphaHalf ℂ ℂ) := rfl
    rw [hw_eq, conjWirtingerDeriv_add differentiableAt_id hTd, conjWirtingerDeriv_id, zero_add,
      wirtingerDeriv_add differentiableAt_id hTd, wirtingerDeriv_id,
      add_apply, ContinuousLinearMap.id_apply, hT_bar z]
    by_cases hmem : z ∈ closedBall (0 : ℂ) R
    · have hfix := congrArg
        (fun k : supportedHolderSubmodule (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R) ↦
          (k : HolderSpace alphaHalf ℂ ℂ) z) (beltramiSource_eq hR.le hμ_MR)
      simp only [Submodule.coe_add, HolderSpace.add_apply,
        beltramiOp_apply_of_mem hR.le _ _ hmem] at hfix
      change (hSrc t : HolderSpace alphaHalf ℂ ℂ) z = _
      rw [← hfix, ← hμ_eq_H z]
      ring
    · rw [mem_supportedHolderSubmodule_iff.mp (hSrc t).2 z hmem,
        hμ_eq_H z, mem_supportedHolderSubmodule_iff.mp (μH t (c t)).2 z hmem, zero_mul]
  have hw_del_ne : ∀ z : ℂ, wirtingerDeriv (w t) z 1 ≠ 0 := fun z h0 ↦ by
    have hTd : DifferentiableAt ℝ (cauchyTransform (hSrc t : HolderSpace alphaHalf ℂ ℂ)) z :=
      (hT_cd.differentiable one_ne_zero) z
    have hw_eq : w t = id + cauchyTransform (hSrc t : HolderSpace alphaHalf ℂ ℂ) := rfl
    rw [hw_eq, wirtingerDeriv_add differentiableAt_id hTd, wirtingerDeriv_id] at h0
    have h1 : ‖wirtingerDeriv (cauchyTransform (hSrc t : HolderSpace alphaHalf ℂ ℂ)) z 1‖ = 1 := by
      have : wirtingerDeriv (cauchyTransform (hSrc t : HolderSpace alphaHalf ℂ ℂ)) z 1 = -1 :=
        eq_neg_of_add_eq_zero_right h0
      rw [this, norm_neg, norm_one]
    have h2 : ‖wirtingerDeriv (cauchyTransform (hSrc t : HolderSpace alphaHalf ℂ ℂ)) z 1‖ ≤
        2⁻¹ := by
      calc ‖wirtingerDeriv (cauchyTransform (hSrc t : HolderSpace alphaHalf ℂ ℂ)) z 1‖
          ≤ ‖fderiv ℝ (cauchyTransform (hSrc t : HolderSpace alphaHalf ℂ ℂ)) z‖ * ‖(1 : ℂ)‖ :=
            norm_wirtingerDeriv_apply_le _ _ _
        _ ≤ 2⁻¹ * 1 := by rw [norm_one]; gcongr; exact hT_half z
        _ = 2⁻¹ := mul_one _
    linarith
  have hw_deriv_a : ∀ a ∈ A, ‖deriv (w t) a -
      (1 - (Real.pi : ℂ)⁻¹ * ∫ z, ((a - z) ^ 2)⁻¹ * μ t z)‖ ≤ K * t ^ 2 := fun a ha ↦ by
    have hdT := hasDerivAt_cauchyTransform_of_notMem_tsupport (hSrc t).1.continuous hh_cpt
      (hh_not_tsupp a ha a (mem_ball_self hδ₀))
    have hdw : deriv (w t) a =
        1 - (Real.pi : ℂ)⁻¹ * ∫ z, ((a - z) ^ 2)⁻¹ * (hSrc t : HolderSpace alphaHalf ℂ ℂ) z := by
      have h1 : HasDerivAt (w t) (1 + (-(Real.pi : ℂ)⁻¹ *
          ∫ z, ((a - z) ^ 2)⁻¹ * (hSrc t : HolderSpace alphaHalf ℂ ℂ) z)) a :=
        (hasDerivAt_id a).add hdT
      rw [h1.deriv]; ring
    rw [hdw]
    have hcont_sub : ∀ f : supportedHolderSubmodule (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R),
        (∀ z ∈ ball a δ₀, (f : HolderSpace alphaHalf ℂ ℂ) z = 0) →
        Integrable (fun z ↦ ((a - z) ^ 2)⁻¹ * (f : HolderSpace alphaHalf ℂ ℂ) z) := fun f hf0 ↦ by
      have hct : Continuous fun z ↦ ((a - z) ^ 2)⁻¹ * (f : HolderSpace alphaHalf ℂ ℂ) z := by
        refine continuous_iff_continuousAt.mpr fun z ↦ ?_
        by_cases hz : z ∈ ball a δ₀
        · have hev : (fun u ↦ ((a - u) ^ 2)⁻¹ * (f : HolderSpace alphaHalf ℂ ℂ) u) =ᶠ[𝓝 z] 0 := by
            filter_upwards [isOpen_ball.mem_nhds hz] with u hu; simp [hf0 u hu]
          exact continuousAt_const.congr hev.symm
        · have hne : a - z ≠ 0 := sub_ne_zero.mpr fun h ↦ hz (by rw [← h]; exact mem_ball_self hδ₀)
          exact (((continuousAt_const.sub continuousAt_id).pow 2).inv₀ (pow_ne_zero 2 hne)).mul
            f.1.continuous.continuousAt
      exact hct.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun z hz ↦
          support_subset_of_mem_supportedHolderSubmodule f.2 fun h0 ↦ hz (by simp [h0]))
    have hint1 := hcont_sub (hSrc t) (hh_zero_ball a ha)
    have hint2 := hcont_sub (μH t (c t)) fun z hz ↦ by rw [← hμ_eq_H, hμ_zero_ball a ha z hz]
    have hμ_int : (∫ z, ((a - z) ^ 2)⁻¹ * μ t z) =
        ∫ z, ((a - z) ^ 2)⁻¹ * ((μH t (c t) : supportedHolderSubmodule (Y := ℂ) alphaHalf
          (closedBall (0 : ℂ) R)) : HolderSpace alphaHalf ℂ ℂ) z :=
      integral_congr_ae (Eventually.of_forall fun z ↦ congrArg (((a - z) ^ 2)⁻¹ * ·) (hμ_eq_H z))
    rw [hμ_int]
    have hdiff_eq : (1 - (Real.pi : ℂ)⁻¹ *
          ∫ z, ((a - z) ^ 2)⁻¹ * (hSrc t : HolderSpace alphaHalf ℂ ℂ) z) -
        (1 - (Real.pi : ℂ)⁻¹ * ∫ z, ((a - z) ^ 2)⁻¹ * ((μH t (c t) : supportedHolderSubmodule
          (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R)) : HolderSpace alphaHalf ℂ ℂ) z) =
        -(Real.pi : ℂ)⁻¹ * ∫ z in closedBall (0 : ℂ) R, ((a - z) ^ 2)⁻¹ *
          ((hSrc t - μH t (c t) : supportedHolderSubmodule (Y := ℂ) alphaHalf
            (closedBall (0 : ℂ) R)) : HolderSpace alphaHalf ℂ ℂ) z := by
      have hsub_int := integral_sub hint1 hint2
      have hset : (∫ z, ((a - z) ^ 2)⁻¹ * ((hSrc t - μH t (c t) : supportedHolderSubmodule
            (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R)) : HolderSpace alphaHalf ℂ ℂ) z) =
          ∫ z in closedBall (0 : ℂ) R, ((a - z) ^ 2)⁻¹ * ((hSrc t - μH t (c t) :
            supportedHolderSubmodule (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R)) :
              HolderSpace alphaHalf ℂ ℂ) z := by
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_
        rw [mem_supportedHolderSubmodule_iff.mp (hSrc t - μH t (c t)).2 z hz, mul_zero]
      rw [← hset, show (fun z ↦ ((a - z) ^ 2)⁻¹ * ((hSrc t - μH t (c t) :
            supportedHolderSubmodule (Y := ℂ) alphaHalf (closedBall (0 : ℂ) R)) :
              HolderSpace alphaHalf ℂ ℂ) z) =
          fun z ↦ ((a - z) ^ 2)⁻¹ * (hSrc t : HolderSpace alphaHalf ℂ ℂ) z -
            ((a - z) ^ 2)⁻¹ * ((μH t (c t) : supportedHolderSubmodule (Y := ℂ) alphaHalf
              (closedBall (0 : ℂ) R)) : HolderSpace alphaHalf ℂ ℂ) z from
        funext fun z ↦ by simp [mul_sub], hsub_int]
      ring
    rw [hdiff_eq, norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    have hpt : ∀ z ∈ closedBall (0 : ℂ) R,
        ‖((a - z) ^ 2)⁻¹ * ((hSrc t - μH t (c t) : supportedHolderSubmodule (Y := ℂ) alphaHalf
          (closedBall (0 : ℂ) R)) : HolderSpace alphaHalf ℂ ℂ) z‖ ≤
        (δ₀ ^ 2)⁻¹ * ‖hSrc t - μH t (c t)‖ := fun z _ ↦ by
      by_cases hz : z ∈ ball a δ₀
      · have h0 : ((hSrc t - μH t (c t) : supportedHolderSubmodule (Y := ℂ) alphaHalf
            (closedBall (0 : ℂ) R)) : HolderSpace alphaHalf ℂ ℂ) z = 0 := by
          simp [hh_zero_ball a ha z hz, ← hμ_eq_H z, hμ_zero_ball a ha z hz]
        rw [h0, mul_zero, norm_zero]
        positivity
      · have hge : δ₀ ≤ ‖a - z‖ := by
          rw [mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hz; exact hz
        rw [norm_mul, norm_inv, norm_pow]
        exact mul_le_mul (inv_anti₀ (sq_pos_of_pos hδ₀) (sq_le_sq' (by linarith) hge))
          (norm_coe_le_norm_holder (hSrc t - μH t (c t)) z)
          (norm_nonneg _) (by positivity)
    have hint_le : ‖∫ z in closedBall (0 : ℂ) R, ((a - z) ^ 2)⁻¹ *
          ((hSrc t - μH t (c t) : supportedHolderSubmodule (Y := ℂ) alphaHalf
            (closedBall (0 : ℂ) R)) : HolderSpace alphaHalf ℂ ℂ) z‖ ≤
        (δ₀ ^ 2)⁻¹ * ‖hSrc t - μH t (c t)‖ * volume.real (closedBall (0 : ℂ) R) :=
      MeasureTheory.norm_setIntegral_le_of_norm_le_const
        (measure_closedBall_lt_top (μ := volume) (x := (0 : ℂ)) (r := R)) hpt
    have hvol : volume.real (closedBall (0 : ℂ) R) = R ^ 2 * Real.pi := by
      rw [Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hR.le, ENNReal.coe_toReal, NNReal.coe_real_pi]
    rw [hvol] at hint_le
    have hrem_le : ‖hSrc t - μH t (c t)‖ ≤ 2 * MR * (t * S) ^ 2 :=
      (norm_beltramiSource_sub_le hR.le hμ_MR).trans (by gcongr)
    calc Real.pi⁻¹ * ‖∫ z in closedBall (0 : ℂ) R, ((a - z) ^ 2)⁻¹ *
            ((hSrc t - μH t (c t) : supportedHolderSubmodule (Y := ℂ) alphaHalf
              (closedBall (0 : ℂ) R)) : HolderSpace alphaHalf ℂ ℂ) z‖
        ≤ Real.pi⁻¹ * ((δ₀ ^ 2)⁻¹ * ‖hSrc t - μH t (c t)‖ * (R ^ 2 * Real.pi)) := by gcongr
      _ = R ^ 2 / δ₀ ^ 2 * ‖hSrc t - μH t (c t)‖ := by field_simp [Real.pi_ne_zero, hδ₀.ne']
      _ ≤ R ^ 2 / δ₀ ^ 2 * (2 * MR * (t * S) ^ 2) := by gcongr
      _ = (2 * R ^ 2 / δ₀ ^ 2 * MR * S ^ 2) * t ^ 2 := by ring
      _ ≤ K * t ^ 2 := by
        gcongr
        exact (by linarith : 2 * R ^ 2 / δ₀ ^ 2 * MR * S ^ 2 ≤
          2 * R ^ 2 / δ₀ ^ 2 * MR * S ^ 2 + 1).trans (le_max_right _ _)
  refine ⟨rfl, fun b ↦ ?_, fun z hz ↦ ?_, hμ_zero_ball, fun z ↦ ?_, fun z ↦ ?_,
    contDiff_id.add hT_cd, hw_low, hw_bij, hw_inv_cont, hw_bar_eq, hw_del_ne,
    fun a ha ↦ ?_, fun a ha z hz ↦ ?_, hw_deriv_a,
    holo_at_infty_of_cauchyTransform hR (hSrc t) hh_quarter⟩
  · have h1 : ‖c t b - (t : ℂ) * c₀ b‖ ≤ ‖c t - t • c₀‖ := by
      simpa [Complex.real_smul] using norm_le_pi_norm (c t - t • c₀) b
    exact h1.trans (hc_spec.1.trans (by
      gcongr; exact (le_max_left _ _).trans (le_max_left _ _)))
  · rw [hμ_eq_H z, mem_supportedHolderSubmodule_iff.mp (μH t (c t)).2 z
      (by simpa [mem_closedBall_zero_iff] using hz)]
  · rw [hμ_eq_H z]
    exact (norm_coe_le_norm_holder (μH t (c t)) z).trans (hμ_norm.trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) ht.1.le))
  · rw [hμ_eq_H z]
    exact (norm_coe_le_norm_holder (μH t (c t)) z).trans (hμ_norm.trans (by linarith [ht_S t ht]))
  · have h0 : cauchyTransform (hSrc t : HolderSpace alphaHalf ℂ ℂ) a = 0 :=
      congrFun hc_spec.2 ⟨a, ha⟩
    change a + cauchyTransform (hSrc t : HolderSpace alphaHalf ℂ ℂ) a = a
    rw [h0, add_zero]
  · exact (differentiableAt_id.add
      (hasDerivAt_cauchyTransform_of_notMem_tsupport (hSrc t).1.continuous hh_cpt
        (hh_not_tsupp a ha z hz)).differentiableAt).differentiableWithinAt

end TauCeti.RiemannSurface
