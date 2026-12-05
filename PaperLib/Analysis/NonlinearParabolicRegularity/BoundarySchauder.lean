module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain

import PaperLib.Analysis.NonlinearParabolicRegularity.HalfSpaceConstant
import PaperLib.Analysis.NonlinearParabolicRegularity.InteriorSchauder
import PaperLib.Analysis.NonlinearParabolicRegularity.OddReflection
import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicCutoffs
import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicInterpolation
import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicLocalization
import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicMollifier
import PaperLib.Analysis.NonlinearParabolicRegularity.QuasilinearBarrier
import PaperLib.Analysis.NonlinearParabolicRegularity.RescaledCutoff
import PaperLib.Analysis.NonlinearParabolicRegularity.RescaledRhsHolder

/-!
# Linear Parabolic Boundary Schauder Estimates

Establishes the local variable-coefficient half-space linear parabolic Schauder estimate on
`Q_{1/2}^+ = (closedBall 0 (1/2) ∩ {x | 0 ≤ x_{n-1}}) × [-1/4, 0]` for solutions vanishing on
`{x_{n-1} = 0}`:
* `linear_parabolic_schauder_halfSpace`: variable-coefficient boundary linear Schauder estimate.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology PaperLib.Analysis.NonlinearParabolicRegularity
open scoped ContDiff NNReal

variable {n : ℕ}

section BoundarySchauder

private local instance :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance

private local instance :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance

private local instance :
    NormedAddCommGroup
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance

private local instance :
    NormedSpace ℝ
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance

private lemma hasDerivAt_eval_line {x v w : EuclideanSpace ℝ (Fin n)} {s : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {Dg : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hg : HasFDerivAt g Dg (x + s • w)) :
    HasDerivAt (fun τ : ℝ ↦ g (x + τ • w) v) (Dg w v) s := by
  have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • w) w s := by
    simpa using ((hasDerivAt_id s).smul_const w).const_add x
  have hcomp := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (x + s • w) hg
  exact hcomp.comp_hasDerivAt s hline

private lemma unscale_c2_holder {α R_loc ρ ρ₀ ε δ M₀ M_f H_f φ_R C_c C_F d_x lhs : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hρ : 0 < ρ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hρ₀ : 0 < ρ₀) (hε : 0 < ε) (hρ_eq : ρ = ρ₀ * δ)
    (hR_lo : ρ ≤ R_loc) (hR_hi : R_loc ≤ 3 * ρ)
    (hCc : 0 ≤ C_c) (hCF : 0 ≤ C_F) (hφR : 0 ≤ φ_R) (hS0 : 0 ≤ M₀ + M_f + H_f)
    (hdx : 0 ≤ d_x)
    (hbound : R_loc ^ 2 * lhs ≤ C_c * (C_F *
      (R_loc ^ (2 + 2 * α) * φ_R + R_loc ^ 2 * (ε * ρ) ^ α * φ_R +
        R_loc ^ 2 * (M₀ + M_f + H_f) / (ε * ρ) ^ 2)) * (R_loc⁻¹ * d_x) ^ α) :
    lhs ≤ 3 * C_c * C_F * ((ρ₀ ^ α + ε ^ α) * φ_R +
      (M₀ + M_f + H_f) / (ε ^ 2 * ρ₀ ^ (2 + α) * δ ^ (2 + α))) * d_x ^ α := by
  have hR_pos : 0 < R_loc := hρ.trans_le hR_lo
  have h1 : (R_loc⁻¹ * d_x) ^ α = R_loc ^ (-α) * d_x ^ α := by
    rw [Real.mul_rpow (inv_nonneg.mpr hR_pos.le) hdx, Real.inv_rpow hR_pos.le,
      Real.rpow_neg hR_pos.le, inv_eq_one_div, one_div]
  have hRa_pos : 0 < R_loc ^ α := Real.rpow_pos_of_pos hR_pos α
  have h2 : R_loc ^ (2 + 2 * α) * φ_R * R_loc ^ (-α) / R_loc ^ 2 = R_loc ^ α * φ_R := by
    have hp : R_loc ^ (2 + 2 * α) * R_loc ^ (-α) = R_loc ^ 2 * R_loc ^ α := by
      rw [← Real.rpow_add hR_pos, ← Real.rpow_two R_loc, ← Real.rpow_add hR_pos]
      congr 1; ring
    calc R_loc ^ (2 + 2 * α) * φ_R * R_loc ^ (-α) / R_loc ^ 2
        = (R_loc ^ (2 + 2 * α) * R_loc ^ (-α)) * φ_R / R_loc ^ 2 := by ring
      _ = (R_loc ^ 2 * R_loc ^ α) * φ_R / R_loc ^ 2 := by rw [hp]
      _ = R_loc ^ α * φ_R := by field_simp [hR_pos.ne']
  have h3 : R_loc ^ 2 * (ε * ρ) ^ α * φ_R * R_loc ^ (-α) / R_loc ^ 2 =
      (ε * ρ / R_loc) ^ α * φ_R := by
    rw [Real.rpow_neg hR_pos.le, Real.div_rpow (by positivity) hR_pos.le]
    field_simp [hR_pos.ne', hRa_pos.ne']
  have h4 : (R_loc ^ 2 * (M₀ + M_f + H_f) / (ε * ρ) ^ 2) * R_loc ^ (-α) / R_loc ^ 2 =
      (M₀ + M_f + H_f) / ((ε * ρ) ^ 2 * R_loc ^ α) := by
    rw [Real.rpow_neg hR_pos.le]
    field_simp [hR_pos.ne', hRa_pos.ne', (mul_pos hε hρ).ne']
  have hR_le3 : R_loc ^ α ≤ 3 * ρ₀ ^ α := by
    have hle : R_loc ≤ 3 * ρ₀ := by
      calc R_loc ≤ 3 * ρ := hR_hi
        _ = 3 * ρ₀ * δ := by rw [hρ_eq]; ring
        _ ≤ 3 * ρ₀ * 1 := mul_le_mul_of_nonneg_left hδ1 (by positivity)
        _ = 3 * ρ₀ := mul_one _
    calc R_loc ^ α ≤ (3 * ρ₀) ^ α := Real.rpow_le_rpow hR_pos.le hle hα₀
      _ = 3 ^ α * ρ₀ ^ α := Real.mul_rpow (by norm_num) hρ₀.le
      _ ≤ 3 * ρ₀ ^ α := mul_le_mul_of_nonneg_right
          (by simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hα₁)
          (Real.rpow_nonneg hρ₀.le α)
  have hε_le : (ε * ρ / R_loc) ^ α ≤ ε ^ α := by
    have hle : ε * ρ / R_loc ≤ ε := (div_le_iff₀ hR_pos).mpr (by nlinarith)
    exact Real.rpow_le_rpow (by positivity) hle hα₀
  have hrem_le : (M₀ + M_f + H_f) / ((ε * ρ) ^ 2 * R_loc ^ α) ≤
      (M₀ + M_f + H_f) / (ε ^ 2 * ρ₀ ^ (2 + α) * δ ^ (2 + α)) := by
    have hden : ε ^ 2 * ρ₀ ^ (2 + α) * δ ^ (2 + α) ≤ (ε * ρ) ^ 2 * R_loc ^ α := by
      have hp : ρ₀ ^ (2 + α) * δ ^ (2 + α) = ρ ^ 2 * ρ ^ α := by
        rw [← Real.mul_rpow hρ₀.le hδ.le, ← hρ_eq, Real.rpow_add hρ, Real.rpow_two]
      have hRa : ρ ^ α ≤ R_loc ^ α := Real.rpow_le_rpow hρ.le hR_lo hα₀
      calc ε ^ 2 * ρ₀ ^ (2 + α) * δ ^ (2 + α)
          = ε ^ 2 * (ρ₀ ^ (2 + α) * δ ^ (2 + α)) := by ring
        _ = (ε * ρ) ^ 2 * ρ ^ α := by rw [hp]; ring
        _ ≤ (ε * ρ) ^ 2 * R_loc ^ α := mul_le_mul_of_nonneg_left hRa (sq_nonneg _)
    exact div_le_div_of_nonneg_left hS0 (by positivity) hden
  have hdiv := (le_div_iff₀' (sq_pos_of_pos hR_pos)).mpr hbound
  have hrew : C_c * (C_F * (R_loc ^ (2 + 2 * α) * φ_R + R_loc ^ 2 * (ε * ρ) ^ α * φ_R +
        R_loc ^ 2 * (M₀ + M_f + H_f) / (ε * ρ) ^ 2)) * (R_loc⁻¹ * d_x) ^ α / R_loc ^ 2 =
      C_c * C_F * (R_loc ^ α * φ_R + (ε * ρ / R_loc) ^ α * φ_R +
        (M₀ + M_f + H_f) / ((ε * ρ) ^ 2 * R_loc ^ α)) * d_x ^ α := by
    rw [h1]
    have hsum : (R_loc ^ (2 + 2 * α) * φ_R + R_loc ^ 2 * (ε * ρ) ^ α * φ_R +
        R_loc ^ 2 * (M₀ + M_f + H_f) / (ε * ρ) ^ 2) * R_loc ^ (-α) / R_loc ^ 2 =
        R_loc ^ α * φ_R + (ε * ρ / R_loc) ^ α * φ_R +
        (M₀ + M_f + H_f) / ((ε * ρ) ^ 2 * R_loc ^ α) := by
      rw [add_mul, add_mul, add_div, add_div, h2, h3, h4]
    calc _ = C_c * C_F * ((R_loc ^ (2 + 2 * α) * φ_R + R_loc ^ 2 * (ε * ρ) ^ α * φ_R +
              R_loc ^ 2 * (M₀ + M_f + H_f) / (ε * ρ) ^ 2) * R_loc ^ (-α) / R_loc ^ 2) *
              d_x ^ α := by ring
      _ = _ := by rw [hsum]
  rw [hrew] at hdiv
  refine hdiv.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hdx α))
  have hinner : R_loc ^ α * φ_R + (ε * ρ / R_loc) ^ α * φ_R +
      (M₀ + M_f + H_f) / ((ε * ρ) ^ 2 * R_loc ^ α) ≤
      3 * ((ρ₀ ^ α + ε ^ α) * φ_R +
        (M₀ + M_f + H_f) / (ε ^ 2 * ρ₀ ^ (2 + α) * δ ^ (2 + α))) := by
    have h1' := mul_le_mul_of_nonneg_right hR_le3 hφR
    have h2' := mul_le_mul_of_nonneg_right hε_le hφR
    have h3' : 0 ≤ (M₀ + M_f + H_f) / (ε ^ 2 * ρ₀ ^ (2 + α) * δ ^ (2 + α)) := by
      positivity
    linarith [Real.rpow_nonneg hε.le α, mul_nonneg (Real.rpow_nonneg hε.le α) hφR]
  have := mul_le_mul_of_nonneg_left hinner (mul_nonneg hCc hCF)
  linarith

private lemma halfSpace_step_interp (hn : 0 < n) {α : ℝ≥0} (hα1 : α < 1)
    {M₀ r R ρ₀ ε H₂_R H_t_R : ℝ}
    (hM₀ : 0 ≤ M₀) (hr : 5 / 8 ≤ r) (hlt : r < R) (hR : R ≤ 3 / 4)
    (hρ₀_pos : 0 < ρ₀) (hρ₀_le : ρ₀ ≤ 1 / 16)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 16)
    (hH2R : 0 ≤ H₂_R) (hHtR : 0 ≤ H_t_R)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_cd : ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      ContDiffAt ℝ 3 (uncurry u) z)
    (hu_bd : ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      |u z.1 z.2| ≤ M₀)
    (hH2_bd : ∀ z₁ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-R ^ 2) 0,
      ∀ z₂ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-R ^ 2) 0,
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1 -
        fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1‖ ≤
        H₂_R * parabolicDist z₁ z₂ ^ (α : ℝ))
    (hHt_bd : ∀ z₁ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-R ^ 2) 0,
      ∀ z₂ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-R ^ 2) 0,
      |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤
        H_t_R * parabolicDist z₁ z₂ ^ (α : ℝ)) :
    let H_cl : Set (EuclideanSpace ℝ (Fin n)) :=
      {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}
    let r_b := r + (R - r) / 2
    let h := ε * (ρ₀ * (R - r))
    let φ_R := H₂_R + H_t_R
    let Qrb := (closedBall (0 : EuclideanSpace ℝ (Fin n)) r_b ∩ H_cl) ×ˢ Icc (-r_b ^ 2) 0
    (∀ z ∈ Qrb,
      ‖fderiv ℝ (fun y ↦ u y z.2) z.1‖ ≤
        6 * M₀ / h + 2 * h ^ (1 + (α : ℝ)) * φ_R) ∧
    (∀ z₁ ∈ Qrb, ∀ z₂ ∈ Qrb, |u z₁.1 z₁.2 - u z₂.1 z₂.2| ≤
      (10 * M₀ / h ^ (α : ℝ) + 3 * h ^ 2 * φ_R) * parabolicDist z₁ z₂ ^ (α : ℝ)) ∧
    (∀ z₁ ∈ Qrb, ∀ z₂ ∈ Qrb,
      ‖fderiv ℝ (fun y ↦ u y z₁.2) z₁.1 - fderiv ℝ (fun y ↦ u y z₂.2) z₂.1‖ ≤
        (28 * M₀ / h ^ (1 + (α : ℝ)) + 12 * h * φ_R) *
          parabolicDist z₁ z₂ ^ (α : ℝ)) ∧
    (∀ z ∈ Qrb, ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z.2)) z.1‖ ≤
      4 * M₀ / h ^ 2 + 2 * h ^ (α : ℝ) * φ_R) ∧
    (∀ z ∈ Qrb, |deriv (u z.1) z.2| ≤ 2 * M₀ / h ^ 2 + h ^ (α : ℝ) * φ_R) := by
  intro H_cl r_b h φ_R Qrb
  have hα₀ : (0 : ℝ) ≤ (α : ℝ) := NNReal.coe_nonneg α
  have hα₁ : (α : ℝ) ≤ 1 := by exact_mod_cast hα1.le
  have hH_conv : Convex ℝ H_cl := fun x hx y hy a b ha hb _ ↦
    add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hH_cone : ∀ x ∈ H_cl, ∀ v ∈ H_cl, ∀ s ≥ (0 : ℝ), x + s • v ∈ H_cl :=
    fun x hx v hv s hs ↦ add_nonneg hx (mul_nonneg hs hv)
  have hH_half : ∀ v : EuclideanSpace ℝ (Fin n), v ∈ H_cl ∨ -v ∈ H_cl := fun v ↦ by
    rcases le_total 0 (v ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (by change 0 ≤ -v ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩; linarith)
  have hδ_pos : 0 < R - r := sub_pos.mpr hlt
  have hh_pos : 0 < h := mul_pos hε_pos (mul_pos hρ₀_pos hδ_pos)
  have hrb_pos : 0 < r_b := by dsimp only [r_b]; linarith
  have hrb_lt_R : r_b < R := by dsimp only [r_b]; linarith
  have hR_sub34 : (closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩ H_cl) ×ˢ Icc (-R ^ 2) 0 ⊆
      (closedBall 0 (3 / 4) ∩ H_cl) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0 := fun z hz ↦
    ⟨⟨closedBall_subset_closedBall hR hz.1.1, hz.1.2⟩, ⟨by nlinarith [hz.2.1], hz.2.2⟩⟩
  have hstep := interp_cylinder_step hH_conv hH_cone hH_half (r := r) (R := R) (ε := ε * ρ₀)
    (α := (α : ℝ)) (M₀ := M₀) (H₂_R := H₂_R) (H_t_R := H_t_R) (by linarith) hlt hR
    (mul_pos hε_pos hρ₀_pos) (by nlinarith) hα₀ hα₁ hM₀ hH2R hHtR
    (fun x hx t ht ↦ hu_cd (x, t) (hR_sub34 ⟨hx, ht⟩))
    (fun z hz ↦ hu_bd z (hR_sub34 hz)) hH2_bd hHt_bd
  dsimp only at hstep
  have hε_eq : ε * ρ₀ * (R - r) = h := by dsimp only [h]; ring
  rw [hε_eq] at hstep
  have hερ : ε * ρ₀ ≤ 1 / 256 := by nlinarith
  have hD2_sup : ∀ z ∈ Qrb,
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z.2)) z.1‖ ≤
        4 * M₀ / h ^ 2 + 2 * h ^ (α : ℝ) * φ_R := by
    intro z hz
    have h2h : 2 * h ≤ R - r_b := by dsimp only [h, r_b]; nlinarith [hερ]
    have hpt := interp_hess_sup hH_cone hH_half (r := r_b) (R := R) (h := h) (α := (α : ℝ))
      (M₀ := M₀) (H₂ := H₂_R) hrb_pos hrb_lt_R hh_pos h2h hα₀ hM₀ hH2R
      (u := u) (Du := fun x t ↦ fderiv ℝ (fun y ↦ u y t) x)
      (D2u := fun x t ↦ fderiv ℝ (fderiv ℝ (fun y ↦ u y t)) x)
      (fun x hx v hvK hv t ht s hs ↦ by
        have hmem : x + s • v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩ H_cl := by
          refine ⟨mem_closedBall_zero_iff.mpr ?_, hH_cone x hx.2 v hvK s hs.1⟩
          calc ‖x + s • v‖ ≤ ‖x‖ + s * ‖v‖ := by
                simpa [norm_smul, Real.norm_of_nonneg hs.1] using norm_add_le x (s • v)
            _ ≤ r_b + h + h * 1 := add_le_add (mem_closedBall_zero_iff.mp hx.1)
                (mul_le_mul hs.2 hv (norm_nonneg v) (by linarith [hs.1, hs.2]))
            _ ≤ R := by linarith
        have hcd := contDiffAt_space_of_uncurry
          (hu_cd (x + s • v, t) (hR_sub34 ⟨hmem, ⟨by nlinarith [ht.1], ht.2⟩⟩))
        have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • v) v s := by
          simpa using ((hasDerivAt_id s).smul_const v).const_add x
        exact ((hcd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s
          hline).hasDerivWithinAt)
      (fun x hx v _ _ w hwK hw t ht s hs ↦ by
        have hmem : x + s • w ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩ H_cl := by
          refine ⟨mem_closedBall_zero_iff.mpr ?_, hH_cone x hx.2 w hwK s hs.1⟩
          calc ‖x + s • w‖ ≤ ‖x‖ + s * ‖w‖ := by
                simpa [norm_smul, Real.norm_of_nonneg hs.1] using norm_add_le x (s • w)
            _ ≤ r_b + h + h * 1 := add_le_add (mem_closedBall_zero_iff.mp hx.1)
                (mul_le_mul hs.2 hw (norm_nonneg w) (by linarith [hs.1, hs.2]))
            _ ≤ R := by linarith
        have hcd := contDiffAt_space_of_uncurry
          (hu_cd (x + s • w, t) (hR_sub34 ⟨hmem, ⟨by nlinarith [ht.1], ht.2⟩⟩))
        have hfd := ((hcd.fderiv_right (m := 2) (by decide)).differentiableAt
          (by decide)).hasFDerivAt
        exact (hasDerivAt_eval_line hfd).hasDerivWithinAt)
      (fun x hx t ht ↦ hu_bd (x, t) (hR_sub34 ⟨hx, ht⟩)) hH2_bd hz.1 hz.2
    have hle : H₂_R ≤ φ_R := by dsimp only [φ_R]; linarith
    have h2α : (2 : ℝ) ^ (α : ℝ) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα₁
    have hterm : H₂_R * (2 * h) ^ (α : ℝ) ≤ 2 * h ^ (α : ℝ) * φ_R := by
      rw [Real.mul_rpow (by norm_num) hh_pos.le]
      calc H₂_R * ((2 : ℝ) ^ (α : ℝ) * h ^ (α : ℝ))
          ≤ φ_R * (2 * h ^ (α : ℝ)) :=
            mul_le_mul hle (mul_le_mul_of_nonneg_right h2α (Real.rpow_nonneg hh_pos.le _))
              (by positivity) (by dsimp only [φ_R]; linarith)
        _ = 2 * h ^ (α : ℝ) * φ_R := by ring
    exact hpt.trans (add_le_add le_rfl hterm)
  have hdt_sup : ∀ z ∈ Qrb,
      |deriv (u z.1) z.2| ≤ 2 * M₀ / h ^ 2 + h ^ (α : ℝ) * φ_R := by
    intro z hz
    have hh_le : h ≤ R - r_b := by dsimp only [h, r_b]; nlinarith [hερ]
    have hpt := interp_time_sup (K := H_cl) (r := r_b) (R := R) (h := h) (α := (α : ℝ))
      (M₀ := M₀) (H_t := H_t_R) hrb_pos hrb_lt_R hh_pos hh_le hα₀ hHtR
      (u := u) (ut := fun x t ↦ deriv (u x) t)
      (fun x hx s hs ↦ ((contDiffAt_time_of_uncurry
        (hu_cd (x, s) (hR_sub34 ⟨⟨closedBall_subset_closedBall hrb_lt_R.le hx.1, hx.2⟩,
          hs⟩))).differentiableAt (by decide)).hasDerivAt.hasDerivWithinAt)
      (fun x hx t ht ↦ hu_bd (x, t) (hR_sub34 ⟨hx, ht⟩)) hHt_bd hz.1 hz.2
    have hle : H_t_R ≤ φ_R := by dsimp only [φ_R]; linarith
    have hrew : H_t_R * h ^ (α : ℝ) ≤ h ^ (α : ℝ) * φ_R := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hh_pos.le _)
    linarith
  exact ⟨hstep.1, hstep.2.1, hstep.2.2, hD2_sup, hdt_sup⟩

private lemma halfSpace_step_far_case {α ρ ρ₀ ε δ M₀ M_f H_f φ_R C_step d_x lhs : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hρ₀ : 0 < ρ₀) (hε : 0 < ε) (hδ : 0 < δ)
    (hρ_eq : ρ = ρ₀ * δ) (hM₀ : 0 ≤ M₀) (hMf : 0 ≤ M_f)
    (hHf : 0 ≤ H_f) (hφR : 0 ≤ φ_R)
    (hC48 : 48 ≤ C_step) (hge : ρ / 4 ≤ d_x)
    (hsum : lhs ≤ 12 * M₀ / (ε * ρ) ^ 2 + 6 * (ε * ρ) ^ α * φ_R) :
    lhs ≤ (C_step * (ρ₀ ^ α + ε ^ α) * φ_R +
      C_step * (M₀ + M_f + H_f) / (ε ^ 2 * ρ₀ ^ (2 + α) * δ ^ (2 + α))) * d_x ^ α := by
  have hρ_pos : 0 < ρ := by rw [hρ_eq]; positivity
  have hh_pos : 0 < ε * ρ := mul_pos hε hρ_pos
  have hd_nn : 0 ≤ d_x := (by positivity : (0 : ℝ) ≤ ρ / 4).trans hge
  have hpow : (ρ / 4) ^ α ≤ d_x ^ α := Real.rpow_le_rpow (by positivity) hge hα₀
  have h4a : (4 : ℝ) ^ α ≤ 4 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hα₁
  have hden_pos : 0 < (ρ / 4) ^ α := Real.rpow_pos_of_pos (by positivity) _
  have hrew : (12 * M₀ / (ε * ρ) ^ 2 + 6 * (ε * ρ) ^ α * φ_R) / (ρ / 4) ^ α =
      (4 : ℝ) ^ α * (6 * ε ^ α * φ_R +
        12 * M₀ / (ε ^ 2 * ρ₀ ^ (2 + α) * δ ^ (2 + α))) := by
    rw [Real.div_rpow hρ_pos.le (by norm_num), Real.mul_rpow hε.le hρ_pos.le]
    have hp : ρ ^ 2 * ρ ^ α = ρ₀ ^ (2 + α) * δ ^ (2 + α) := by
      rw [← Real.mul_rpow hρ₀.le hδ.le, ← hρ_eq, Real.rpow_add hρ_pos, Real.rpow_two]
    have hh2 : (ε * ρ) ^ 2 * ρ ^ α = ε ^ 2 * ρ₀ ^ (2 + α) * δ ^ (2 + α) := by
      rw [mul_pow, mul_assoc, hp]; ring
    have h4p : (4 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hρa : ρ ^ α ≠ 0 := (Real.rpow_pos_of_pos hρ_pos _).ne'
    have hhp : (ε * ρ) ^ 2 ≠ 0 := (sq_pos_of_pos hh_pos).ne'
    calc (12 * M₀ / (ε * ρ) ^ 2 + 6 * (ε ^ α * ρ ^ α) * φ_R) / (ρ ^ α / (4 : ℝ) ^ α)
        = (4 : ℝ) ^ α * (12 * M₀ / ((ε * ρ) ^ 2 * ρ ^ α) + 6 * ε ^ α * φ_R) := by
          field_simp [h4p, hρa, hhp]
      _ = _ := by rw [hh2]; ring
  calc lhs ≤ 12 * M₀ / (ε * ρ) ^ 2 + 6 * (ε * ρ) ^ α * φ_R := hsum
    _ = ((12 * M₀ / (ε * ρ) ^ 2 + 6 * (ε * ρ) ^ α * φ_R) / (ρ / 4) ^ α) *
        (ρ / 4) ^ α := by
        field_simp [hden_pos.ne']
    _ ≤ ((12 * M₀ / (ε * ρ) ^ 2 + 6 * (ε * ρ) ^ α * φ_R) / (ρ / 4) ^ α) * d_x ^ α :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = ((4 : ℝ) ^ α * (6 * ε ^ α * φ_R +
          12 * M₀ / (ε ^ 2 * ρ₀ ^ (2 + α) * δ ^ (2 + α)))) * d_x ^ α := by rw [hrew]
    _ ≤ (C_step * (ρ₀ ^ α + ε ^ α) * φ_R +
          C_step * (M₀ + M_f + H_f) /
            (ε ^ 2 * ρ₀ ^ (2 + α) * δ ^ (2 + α))) * d_x ^ α := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hd_nn _)
        have h1 : (4 : ℝ) ^ α * (6 * ε ^ α * φ_R) ≤
            C_step * (ρ₀ ^ α + ε ^ α) * φ_R := by
          have hle : (4 : ℝ) ^ α * 6 * ε ^ α ≤ C_step * (ρ₀ ^ α + ε ^ α) := by
            nlinarith [Real.rpow_nonneg hρ₀.le α, Real.rpow_nonneg hε.le α]
          calc (4 : ℝ) ^ α * (6 * ε ^ α * φ_R)
              = ((4 : ℝ) ^ α * 6 * ε ^ α) * φ_R := by ring
            _ ≤ C_step * (ρ₀ ^ α + ε ^ α) * φ_R := mul_le_mul_of_nonneg_right hle hφR
        have h2 : (4 : ℝ) ^ α * (12 * M₀ / (ε ^ 2 * ρ₀ ^ (2 + α) * δ ^ (2 + α))) ≤
            C_step * (M₀ + M_f + H_f) / (ε ^ 2 * ρ₀ ^ (2 + α) * δ ^ (2 + α)) := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
        linarith

private lemma halfSpace_step_interior_case (hn : 0 < n) {α : ℝ≥0} (hα1 : α < 1)
    {lam Lam M_c K_c C_int M₀ M_f H_f r R ρ₀ ε φ_R : ℝ}
    (hMc : 0 ≤ M_c) (hKc : 1 ≤ K_c) (hCint : 0 < C_int)
    (hM₀ : 0 ≤ M₀) (hMf : 0 ≤ M_f) (hHf : 0 ≤ H_f) (hφR : 0 ≤ φ_R)
    (hr : 5 / 8 ≤ r) (hlt : r < R) (hR : R ≤ 3 / 4)
    (hρ₀_pos : 0 < ρ₀) (hρ₀_le : ρ₀ ≤ 1 / 16)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 16)
    (hcut : CutoffBounds n (1 / 2) (3 / 4) (α : ℝ) K_c)
    (hint : ∀ {A : Matrix (Fin n) (Fin n) ℝ}
      {w dtw : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
      {Dw : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
      {D2w : EuclideanSpace ℝ (Fin n) → ℝ →
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
      {Mw Hw M_F H_F : ℝ},
      0 ≤ Hw → 0 ≤ M_F → 0 ≤ H_F →
      (∀ ξ : EuclideanSpace ℝ (Fin n),
        lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ ∧
          A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
      (∀ y, w y (-1) = 0) →
      (∀ y, ∀ t ∈ Icc (-1 : ℝ) 0, HasFDerivAt (fun x ↦ w x t) (Dw y t) y) →
      (∀ y, ∀ t ∈ Icc (-1 : ℝ) 0, HasFDerivAt (fun x ↦ Dw x t) (D2w y t) y) →
      (∀ y, ∀ t ∈ Icc (-1 : ℝ) 0, HasDerivWithinAt (w y) (dtw y t) (Icc (-1) 0) t) →
      (∀ y, ∀ t ∈ Icc (-1 : ℝ) 0,
        |w y t| ≤ Mw ∧ ‖Dw y t‖ ≤ Mw ∧ ‖D2w y t‖ ≤ Mw ∧ |dtw y t| ≤ Mw) →
      (∀ y₁, ∀ t₁ ∈ Icc (-1 : ℝ) 0, ∀ y₂, ∀ t₂ ∈ Icc (-1 : ℝ) 0,
        let dα := parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)
        |w y₁ t₁ - w y₂ t₂| ≤ Hw * dα ∧
          ‖Dw y₁ t₁ - Dw y₂ t₂‖ ≤ Hw * dα ∧
          ‖D2w y₁ t₁ - D2w y₂ t₂‖ ≤ Hw * dα ∧
          |dtw y₁ t₁ - dtw y₂ t₂| ≤ Hw * dα) →
      let F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦
        dtw y t -
          ∑ i, ∑ j, A i j * D2w y t (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      (∀ y, ∀ t ∈ Icc (-1 : ℝ) 0, |F y t| ≤ M_F) →
      (∀ y₁, ∀ t₁ ∈ Icc (-1 : ℝ) 0, ∀ y₂, ∀ t₂ ∈ Icc (-1 : ℝ) 0,
        |F y₁ t₁ - F y₂ t₂| ≤
          H_F * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)) →
      ∀ y₁, ∀ t₁ ∈ Icc (-1 : ℝ) 0, ∀ y₂, ∀ t₂ ∈ Icc (-1 : ℝ) 0,
        ‖D2w y₁ t₁ - D2w y₂ t₂‖ + |dtw y₁ t₁ - dtw y₂ t₂| ≤
          C_int * (M_F + H_F) * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ))
    {a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {b : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {c f u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_cd : ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      ContDiffAt ℝ 3 (uncurry u) z)
    (ha_ell : ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      ∀ ξ : EuclideanSpace ℝ (Fin n),
        lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a i j z.1 z.2 * ξ i * ξ j ∧
          ∑ i, ∑ j, a i j z.1 z.2 * ξ i * ξ j ≤ Lam * ‖ξ‖ ^ 2)
    (ha_bd : ∀ i j, ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      |a i j z.1 z.2| ≤ M_c)
    (ha_h : ∀ i j, ∀ z₁ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      ∀ z₂ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      |a i j z₁.1 z₁.2 - a i j z₂.1 z₂.2| ≤ M_c * parabolicDist z₁ z₂ ^ (α : ℝ))
    (hb_bd : ∀ i, ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      |b i z.1 z.2| ≤ M_c)
    (hb_h : ∀ i, ∀ z₁ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      ∀ z₂ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      |b i z₁.1 z₁.2 - b i z₂.1 z₂.2| ≤ M_c * parabolicDist z₁ z₂ ^ (α : ℝ))
    (hc_bd : ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      |c z.1 z.2| ≤ M_c)
    (hc_h : ∀ z₁ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      ∀ z₂ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      |c z₁.1 z₁.2 - c z₂.1 z₂.2| ≤ M_c * parabolicDist z₁ z₂ ^ (α : ℝ))
    (hpde : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩},
      ∀ t ∈ Icc (-(3 / 4 : ℝ) ^ 2) 0,
        deriv (u x) t -
          ((∑ i, ∑ j, a i j x t * fderiv ℝ (fderiv ℝ (fun y ↦ u y t)) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
           (∑ i, b i x t * fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1)) +
           c x t * u x t) = f x t)
    (hu_bd : ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      |u z.1 z.2| ≤ M₀)
    (hf_bd : ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      |f z.1 z.2| ≤ M_f)
    (hf_h : ∀ z₁ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      ∀ z₂ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      |f z₁.1 z₁.2 - f z₂.1 z₂.2| ≤ H_f * parabolicDist z₁ z₂ ^ (α : ℝ))
    (hDu_bd : ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + (R - r) / 2) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(r + (R - r) / 2) ^ 2) 0,
      ‖fderiv ℝ (fun y ↦ u y z.2) z.1‖ ≤
        6 * M₀ / (ε * (ρ₀ * (R - r))) +
          2 * (ε * (ρ₀ * (R - r))) ^ (1 + (α : ℝ)) * φ_R)
    (hu_h : ∀ z₁ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + (R - r) / 2) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(r + (R - r) / 2) ^ 2) 0,
      ∀ z₂ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + (R - r) / 2) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(r + (R - r) / 2) ^ 2) 0,
      |u z₁.1 z₁.2 - u z₂.1 z₂.2| ≤
        (10 * M₀ / (ε * (ρ₀ * (R - r))) ^ (α : ℝ) +
          3 * (ε * (ρ₀ * (R - r))) ^ 2 * φ_R) *
          parabolicDist z₁ z₂ ^ (α : ℝ))
    (hDu_h : ∀ z₁ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + (R - r) / 2) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(r + (R - r) / 2) ^ 2) 0,
      ∀ z₂ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + (R - r) / 2) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(r + (R - r) / 2) ^ 2) 0,
      ‖fderiv ℝ (fun y ↦ u y z₁.2) z₁.1 - fderiv ℝ (fun y ↦ u y z₂.2) z₂.1‖ ≤
        (28 * M₀ / (ε * (ρ₀ * (R - r))) ^ (1 + (α : ℝ)) +
          12 * (ε * (ρ₀ * (R - r))) * φ_R) *
          parabolicDist z₁ z₂ ^ (α : ℝ))
    (hD2_sup : ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + (R - r) / 2) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(r + (R - r) / 2) ^ 2) 0,
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z.2)) z.1‖ ≤
        4 * M₀ / (ε * (ρ₀ * (R - r))) ^ 2 + 2 * (ε * (ρ₀ * (R - r))) ^ (α : ℝ) * φ_R)
    (hD2_h : ∀ z₁ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + (R - r) / 2) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(r + (R - r) / 2) ^ 2) 0,
      ∀ z₂ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + (R - r) / 2) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(r + (R - r) / 2) ^ 2) 0,
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1 -
        fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1‖ ≤
        φ_R * parabolicDist z₁ z₂ ^ (α : ℝ))
    {z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ}
    (hz₁ : z₁ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩
      {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-r ^ 2) 0)
    (ht_le : z₂.2 ≤ z₁.2) (hnear : parabolicDist z₁ z₂ < ρ₀ * (R - r) / 4)
    (hint_pt : ρ₀ * (R - r) ≤ z₁.1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) :
    let W := ((n : ℝ) ^ 2 + (n : ℝ) + 1) * (M_c + 1) * K_c ^ 2
    ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1 -
      fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1‖ +
    |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤
      3 * C_int * (600 * W) * ((ρ₀ ^ (α : ℝ) + ε ^ (α : ℝ)) * φ_R +
        (M₀ + M_f + H_f) / (ε ^ 2 * ρ₀ ^ (2 + (α : ℝ)) * (R - r) ^ (2 + (α : ℝ)))) *
        parabolicDist z₁ z₂ ^ (α : ℝ) := by
  intro W
  have hα₀ : (0 : ℝ) ≤ (α : ℝ) := NNReal.coe_nonneg α
  have hα₁ : (α : ℝ) ≤ 1 := by exact_mod_cast hα1.le
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let H_cl : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 ≤ x i_last}
  let δ := R - r
  let r_b := r + δ / 2
  let ρ := ρ₀ * δ
  let h := ε * ρ
  have hδ_pos : 0 < δ := sub_pos.mpr hlt
  have hδ_le1 : δ ≤ 1 := by dsimp only [δ]; linarith
  have hρ_pos : 0 < ρ := mul_pos hρ₀_pos hδ_pos
  have hh_pos : 0 < h := mul_pos hε_pos hρ_pos
  have hrb_le34 : r_b ≤ 3 / 4 := by dsimp only [r_b, δ]; linarith
  have hrb_sub34 :
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) r_b ∩ H_cl) ×ˢ Icc (-r_b ^ 2) 0 ⊆
      (closedBall 0 (3 / 4) ∩ H_cl) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0 := fun z hz ↦
    ⟨⟨closedBall_subset_closedBall hrb_le34 hz.1.1, hz.1.2⟩,
      ⟨by nlinarith [hz.2.1, show 0 ≤ r_b by dsimp only [r_b, δ]; linarith], hz.2.2⟩⟩
  have hrb_ge : r ≤ r_b := by dsimp only [r_b, δ]; linarith only [hδ_pos]
  have hr_nn : 0 ≤ r := by linarith only [hr]
  have hz₁_rb : z₁ ∈ (closedBall 0 r_b ∩ H_cl) ×ˢ Icc (-r_b ^ 2) 0 :=
    ⟨⟨closedBall_subset_closedBall hrb_ge hz₁.1.1, hz₁.1.2⟩,
      ⟨by nlinarith only [hz₁.2.1, hrb_ge, hr_nn], hz₁.2.2⟩⟩
  have hmap_rb : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩ univ,
      ∀ s ∈ Icc (-(3 / 4 : ℝ) ^ 2) 0,
        (z₁.1 + ρ • y, z₁.2 + ρ ^ 2 * s) ∈
          (closedBall 0 r_b ∩ H_cl) ×ˢ Icc (-r_b ^ 2) 0 := by
    intro y hy s hs
    have hny : ‖y‖ ≤ 3 / 4 := mem_closedBall_zero_iff.mp hy.1
    refine ⟨⟨mem_closedBall_zero_iff.mpr ?_, ?_⟩, ⟨?_, ?_⟩⟩
    · calc ‖z₁.1 + ρ • y‖ ≤ ‖z₁.1‖ + ρ * ‖y‖ := by
            simpa [norm_smul, Real.norm_of_nonneg hρ_pos.le] using norm_add_le z₁.1 (ρ • y)
        _ ≤ r + ρ * (3 / 4) := add_le_add (mem_closedBall_zero_iff.mp hz₁.1.1)
            (mul_le_mul_of_nonneg_left hny hρ_pos.le)
        _ ≤ r_b := by dsimp only [r_b, ρ, δ]; nlinarith only [hρ₀_le, hδ_pos]
    · have hyi : |y i_last| ≤ 3 / 4 := (PiLp.norm_apply_le y i_last).trans hny
      have h1 : -(3 / 4 : ℝ) ≤ y i_last := (abs_le.mp hyi).1
      change 0 ≤ z₁.1 i_last + ρ * y i_last; nlinarith only [hint_pt, h1, hρ_pos]
    · have hrb2 : r_b ^ 2 - r ^ 2 ≥ 5 / 8 * δ := by
        dsimp only [r_b, δ]; nlinarith only [hr, hδ_pos]
      have hρ_le : ρ ≤ 1 / 16 * δ := by
        dsimp only [ρ]; nlinarith only [hρ₀_le, hδ_pos]
      have hρ2 : (3 / 4 : ℝ) ^ 2 * ρ ^ 2 ≤ 1 / 4 * δ := by
        nlinarith only [hρ_pos, hρ_le, hδ_le1, hδ_pos]
      nlinarith only [hz₁.2.1, hs.1, hrb2, hρ2, hδ_pos]
    · nlinarith only [hz₁.2.2, hs.2, sq_nonneg ρ]
  have hsetup := rescaled_cutoff_setup hn hα1 (K_loc := univ) isClosed_univ
    (x_c := z₁.1) (t₀ := z₁.2) (R_loc := ρ) (a := a) (b := b) (c := c) (f := f) (u := u)
    (fun y hy s hs ↦ hrb_sub34 (hmap_rb y hy s hs)) hu_cd hpde
  obtain ⟨_, hderivs, ⟨_, Hw, hHw_nn, hMw_bd, hHw_bd⟩, hzero_out, hinner, hF_form⟩ := hsetup
  have hrhs := rescaled_rhs_holder_bound hα1 (K_loc := univ)
    (x_c := z₁.1) (r := 1 / 2) (R := 3 / 4) (t₀ := z₁.2) (R_loc := ρ) (R_max := 1 / 4)
    (h := h) (M_c := M_c) (K_c := K_c) (M₀ := M₀) (M_f := M_f) (H_f := H_f) (φ_R := φ_R)
    (c₁₀ := 6) (c₁₁ := 2) (c₂₀ := 4) (c₂₁ := 2)
    (d₀₀ := 10) (d₀₁ := 3) (d₁₀ := 28) (d₁₁ := 12)
    (by norm_num) (by norm_num) (by norm_num)
    hh_pos (by dsimp only [h]; nlinarith only [hε_le, hρ_pos])
    (by dsimp only [ρ]; nlinarith only [hρ₀_le, hδ_le1, hδ_pos, hρ₀_pos])
    hMc hKc hM₀ hMf hHf hφR
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hcut hz₁_rb hmap_rb
    (fun i j z hz ↦ ha_bd i j z (hrb_sub34 hz))
    (fun i j z₁' h1 z₂' h2 ↦ ha_h i j z₁' (hrb_sub34 h1) z₂' (hrb_sub34 h2))
    (fun i z hz ↦ hb_bd i z (hrb_sub34 hz))
    (fun i z₁' h1 z₂' h2 ↦ hb_h i z₁' (hrb_sub34 h1) z₂' (hrb_sub34 h2))
    (fun z hz ↦ hc_bd z (hrb_sub34 hz))
    (fun z₁' h1 z₂' h2 ↦ hc_h z₁' (hrb_sub34 h1) z₂' (hrb_sub34 h2))
    (fun z hz ↦ hf_bd z (hrb_sub34 hz))
    (fun z₁' h1 z₂' h2 ↦ hf_h z₁' (hrb_sub34 h1) z₂' (hrb_sub34 h2))
    (fun z hz ↦ hu_bd z (hrb_sub34 hz)) hu_h hDu_bd hDu_h hD2_sup hD2_h
    (fun y hy s hs ho ↦ (hzero_out y hy s hs (by norm_num at ho ⊢; exact ho)).2.2.2.2)
    (fun y hy s hs ↦ by simpa only [Matrix.of_apply] using hF_form y hy s hs)
  obtain ⟨M_F, H_F, hMF_nn, hHF_nn, hMFHF_raw, hF_b, hF_h⟩ := hrhs
  have hMFHF : M_F + H_F ≤ 600 * W * (ρ ^ (2 + 2 * (α : ℝ)) * φ_R +
      ρ ^ 2 * h ^ (α : ℝ) * φ_R + ρ ^ 2 * (M₀ + M_f + H_f) / h ^ 2) :=
    hMFHF_raw.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
      (by positivity))
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ a i j z₁.1 z₁.2
  have hA_ell : ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ ∧
        A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2 := fun ξ ↦ by
    rw [toQuadraticForm'_eq_doubleSum]; exact ha_ell z₁ (hrb_sub34 hz₁_rb) ξ
  have hest := hint (A := A) hHw_nn hMF_nn hHF_nn hA_ell
    (fun y ↦ (hzero_out y trivial (-1) (by norm_num) (Or.inr (by norm_num))).1)
    (fun y t ht ↦ (hderivs y trivial t ht).1)
    (fun y t ht ↦ (hderivs y trivial t ht).2.1)
    (fun y t ht ↦ (hderivs y trivial t ht).2.2.1)
    (fun y t ht ↦ hMw_bd y trivial t ht)
    (fun y₁ t₁ ht₁ y₂ t₂ ht₂ ↦ hHw_bd y₁ trivial t₁ ht₁ y₂ trivial t₂ ht₂)
    (fun y t ht ↦ hF_b y trivial t ht)
    (fun y₁ t₁ ht₁ y₂ t₂ ht₂ ↦ hF_h y₁ trivial t₁ ht₁ y₂ trivial t₂ ht₂)
  let d := parabolicDist z₁ z₂
  let y₂ : EuclideanSpace ℝ (Fin n) := ρ⁻¹ • (z₂.1 - z₁.1)
  let s₂ : ℝ := (z₂.2 - z₁.2) / ρ ^ 2
  have hny₂ : ‖y₂‖ < 1 / 2 := by
    dsimp only [y₂]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
    have hx : ‖z₂.1 - z₁.1‖ ≤ d := by
      rw [norm_sub_rev]; dsimp only [d]; rw [parabolicDist_def]
      exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
    calc ρ⁻¹ * ‖z₂.1 - z₁.1‖ ≤ ρ⁻¹ * d :=
          mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hρ_pos.le)
      _ < ρ⁻¹ * (ρ / 4) := mul_lt_mul_of_pos_left hnear (inv_pos.mpr hρ_pos)
      _ = 1 / 4 := by field_simp [hρ_pos.ne']
      _ < 1 / 2 := by norm_num
  have hs₂_lo : -(1 / 2 : ℝ) ^ 2 < s₂ := by
    have hrt : Real.sqrt |z₁.2 - z₂.2| ≤ d := by
      dsimp only [d]; rw [parabolicDist_def]; exact le_add_of_nonneg_left (norm_nonneg _)
    have ht : |z₁.2 - z₂.2| < (ρ / 4) ^ 2 := by
      have h2 := mul_self_lt_mul_self (Real.sqrt_nonneg _) (hrt.trans_lt hnear)
      rwa [Real.mul_self_sqrt (abs_nonneg _), ← sq] at h2
    rw [abs_of_nonneg (sub_nonneg.mpr ht_le)] at ht
    dsimp only [s₂]; rw [lt_div_iff₀ (sq_pos_of_pos hρ_pos)]
    have hnn := sq_nonneg ρ
    linarith only [ht, hnn]
  have hs₂_mem : s₂ ∈ Icc (-1 : ℝ) 0 :=
    ⟨by linarith only [hs₂_lo],
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht_le) (sq_nonneg _)⟩
  have hpair := hest 0 0 (by norm_num) y₂ s₂ hs₂_mem
  have hi1 := hinner 0 trivial 0 (by norm_num) (by simp) (by norm_num)
  have hi2 := hinner y₂ trivial s₂ hs₂_mem hny₂ hs₂_lo
  have hxy2 : z₁.1 + ρ • y₂ = z₂.1 := by
    dsimp only [y₂]; rw [smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul, add_sub_cancel]
  have hts2 : z₁.2 + ρ ^ 2 * s₂ = z₂.2 := by
    dsimp only [s₂]; field_simp [hρ_pos.ne']; ring
  rw [smul_zero, add_zero, mul_zero, add_zero] at hi1
  rw [hxy2, hts2] at hi2
  dsimp only at hi1 hi2 hpair
  rw [hi1.1, hi1.2, hi2.1, hi2.2, ← smul_sub, norm_smul, Real.norm_of_nonneg (sq_nonneg ρ),
    ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg ρ), ← mul_add] at hpair
  have hpd : parabolicDist ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) (y₂, s₂) =
      ρ⁻¹ * d := by
    dsimp only [d]
    rw [parabolicDist_def, parabolicDist_def, zero_sub, zero_sub, norm_neg, abs_neg]
    dsimp only [y₂, s₂]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le), norm_sub_rev,
      abs_div, abs_of_nonneg (sq_nonneg ρ), abs_sub_comm, Real.sqrt_div (abs_nonneg _),
      Real.sqrt_sq hρ_pos.le, div_eq_inv_mul, mul_add]
  rw [hpd] at hpair
  have h600W_nn : 0 ≤ 600 * W :=
    mul_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg
        (add_nonneg (add_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) zero_le_one)
        (add_nonneg hMc zero_le_one)) (sq_nonneg _))
  have hS0_nn : 0 ≤ M₀ + M_f + H_f := add_nonneg (add_nonneg hM₀ hMf) hHf
  have hbound : ρ ^ 2 * (‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1 -
        fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1‖ +
      |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2|) ≤
      C_int * (600 * W * (ρ ^ (2 + 2 * (α : ℝ)) * φ_R +
        ρ ^ 2 * (ε * ρ) ^ (α : ℝ) * φ_R +
        ρ ^ 2 * (M₀ + M_f + H_f) / (ε * ρ) ^ 2)) * (ρ⁻¹ * d) ^ (α : ℝ) :=
    hpair.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMFHF hCint.le)
      (Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr hρ_pos.le) (parabolicDist_nonneg _ _)) _))
  exact unscale_c2_holder hα₀ hα₁ hρ_pos hδ_pos hδ_le1 hρ₀_pos hε_pos rfl
    le_rfl (by linarith only [hρ_pos]) hCint.le h600W_nn hφR hS0_nn
    (parabolicDist_nonneg _ _) hbound

private lemma halfSpace_step_boundary_case (hn : 0 < n) {α : ℝ≥0} (hα1 : α < 1)
    {lam Lam M_c K_c C_hs M₀ M_f H_f r R ρ₀ ε φ_R : ℝ}
    (hMc : 0 ≤ M_c) (hKc : 1 ≤ K_c) (hChs : 0 < C_hs)
    (hM₀ : 0 ≤ M₀) (hMf : 0 ≤ M_f) (hHf : 0 ≤ H_f) (hφR : 0 ≤ φ_R)
    (hr : 5 / 8 ≤ r) (hlt : r < R) (hR : R ≤ 3 / 4)
    (hρ₀_pos : 0 < ρ₀) (hρ₀_le : ρ₀ ≤ 1 / 16)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 16)
    (hcut : CutoffBounds n (1 / 2) (3 / 4) (α : ℝ) K_c)
    (hhs : ∀ {A : Matrix (Fin n) (Fin n) ℝ}
      {w dtw : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
      {Dw : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
      {D2w : EuclideanSpace ℝ (Fin n) → ℝ →
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
      {Mw Hw M_F H_F : ℝ},
      0 ≤ Hw → 0 ≤ M_F → 0 ≤ H_F →
      let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
      let H_cl : Set (EuclideanSpace ℝ (Fin n)) := {y | 0 ≤ y i_last}
      let H_op : Set (EuclideanSpace ℝ (Fin n)) := {y | 0 < y i_last}
      (∀ ξ : EuclideanSpace ℝ (Fin n),
        lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ ∧
          A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
      (∀ y ∈ H_cl, w y (-1) = 0) →
      (∀ y ∈ H_cl, y i_last = 0 → ∀ t ∈ Icc (-1 : ℝ) 0,
        w y t = 0 ∧ dtw y t = 0 ∧
        (∀ p, p ≠ i_last → Dw y t (EuclideanSpace.single p 1) = 0) ∧
        (∀ p q, p ≠ i_last → q ≠ i_last →
          D2w y t (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) = 0)) →
      (∀ y ∈ H_op, ∀ t ∈ Icc (-1 : ℝ) 0, HasFDerivAt (fun x ↦ w x t) (Dw y t) y) →
      (∀ y ∈ H_op, ∀ t ∈ Icc (-1 : ℝ) 0, HasFDerivAt (fun x ↦ Dw x t) (D2w y t) y) →
      (∀ y ∈ H_cl, ∀ t ∈ Icc (-1 : ℝ) 0,
        HasDerivWithinAt (w y) (dtw y t) (Icc (-1) 0) t) →
      (∀ y ∈ H_cl, ∀ t ∈ Icc (-1 : ℝ) 0,
        ∀ v₁ v₂, D2w y t v₁ v₂ = D2w y t v₂ v₁) →
      (∀ y ∈ H_cl, ∀ t ∈ Icc (-1 : ℝ) 0,
        |w y t| ≤ Mw ∧ ‖Dw y t‖ ≤ Mw ∧ ‖D2w y t‖ ≤ Mw ∧ |dtw y t| ≤ Mw) →
      (∀ y₁ ∈ H_cl, ∀ t₁ ∈ Icc (-1 : ℝ) 0,
        ∀ y₂ ∈ H_cl, ∀ t₂ ∈ Icc (-1 : ℝ) 0,
        let dα := parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)
        |w y₁ t₁ - w y₂ t₂| ≤ Hw * dα ∧
          ‖Dw y₁ t₁ - Dw y₂ t₂‖ ≤ Hw * dα ∧
          ‖D2w y₁ t₁ - D2w y₂ t₂‖ ≤ Hw * dα ∧
          |dtw y₁ t₁ - dtw y₂ t₂| ≤ Hw * dα) →
      let F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦
        dtw y t -
          ∑ i, ∑ j, A i j * D2w y t (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      (∀ y ∈ H_cl, y i_last = 0 → F y (-1) = 0) →
      (∀ y ∈ H_cl, ∀ t ∈ Icc (-1 : ℝ) 0, |F y t| ≤ M_F) →
      (∀ y₁ ∈ H_cl, ∀ t₁ ∈ Icc (-1 : ℝ) 0,
        ∀ y₂ ∈ H_cl, ∀ t₂ ∈ Icc (-1 : ℝ) 0,
        |F y₁ t₁ - F y₂ t₂| ≤
          H_F * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)) →
      ∀ y₁ ∈ H_cl, ∀ t₁ ∈ Icc (-1 : ℝ) 0,
        ∀ y₂ ∈ H_cl, ∀ t₂ ∈ Icc (-1 : ℝ) 0,
        ‖D2w y₁ t₁ - D2w y₂ t₂‖ + |dtw y₁ t₁ - dtw y₂ t₂| ≤
          C_hs * (M_F + H_F) * parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ))
    {a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {b : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {c f u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_cd : ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      ContDiffAt ℝ 3 (uncurry u) z)
    (hu_bdy : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩},
      x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0 →
        ∀ t ∈ Icc (-(3 / 4 : ℝ) ^ 2) 0, u x t = 0)
    (ha_ell : ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      ∀ ξ : EuclideanSpace ℝ (Fin n),
        lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a i j z.1 z.2 * ξ i * ξ j ∧
          ∑ i, ∑ j, a i j z.1 z.2 * ξ i * ξ j ≤ Lam * ‖ξ‖ ^ 2)
    (ha_bd : ∀ i j, ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      |a i j z.1 z.2| ≤ M_c)
    (ha_h : ∀ i j, ∀ z₁ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      ∀ z₂ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      |a i j z₁.1 z₁.2 - a i j z₂.1 z₂.2| ≤ M_c * parabolicDist z₁ z₂ ^ (α : ℝ))
    (hb_bd : ∀ i, ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      |b i z.1 z.2| ≤ M_c)
    (hb_h : ∀ i, ∀ z₁ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      ∀ z₂ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      |b i z₁.1 z₁.2 - b i z₂.1 z₂.2| ≤ M_c * parabolicDist z₁ z₂ ^ (α : ℝ))
    (hc_bd : ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      |c z.1 z.2| ≤ M_c)
    (hc_h : ∀ z₁ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      ∀ z₂ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      |c z₁.1 z₁.2 - c z₂.1 z₂.2| ≤ M_c * parabolicDist z₁ z₂ ^ (α : ℝ))
    (hpde : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩},
      ∀ t ∈ Icc (-(3 / 4 : ℝ) ^ 2) 0,
        deriv (u x) t -
          ((∑ i, ∑ j, a i j x t * fderiv ℝ (fderiv ℝ (fun y ↦ u y t)) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
           (∑ i, b i x t * fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1)) +
           c x t * u x t) = f x t)
    (hu_bd : ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      |u z.1 z.2| ≤ M₀)
    (hf_bd : ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      |f z.1 z.2| ≤ M_f)
    (hf_h : ∀ z₁ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      ∀ z₂ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0,
      |f z₁.1 z₁.2 - f z₂.1 z₂.2| ≤ H_f * parabolicDist z₁ z₂ ^ (α : ℝ))
    (hDu_bd : ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + (R - r) / 2) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(r + (R - r) / 2) ^ 2) 0,
      ‖fderiv ℝ (fun y ↦ u y z.2) z.1‖ ≤
        6 * M₀ / (ε * (ρ₀ * (R - r))) +
          2 * (ε * (ρ₀ * (R - r))) ^ (1 + (α : ℝ)) * φ_R)
    (hu_h : ∀ z₁ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + (R - r) / 2) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(r + (R - r) / 2) ^ 2) 0,
      ∀ z₂ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + (R - r) / 2) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(r + (R - r) / 2) ^ 2) 0,
      |u z₁.1 z₁.2 - u z₂.1 z₂.2| ≤
        (10 * M₀ / (ε * (ρ₀ * (R - r))) ^ (α : ℝ) +
          3 * (ε * (ρ₀ * (R - r))) ^ 2 * φ_R) *
          parabolicDist z₁ z₂ ^ (α : ℝ))
    (hDu_h : ∀ z₁ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + (R - r) / 2) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(r + (R - r) / 2) ^ 2) 0,
      ∀ z₂ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + (R - r) / 2) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(r + (R - r) / 2) ^ 2) 0,
      ‖fderiv ℝ (fun y ↦ u y z₁.2) z₁.1 - fderiv ℝ (fun y ↦ u y z₂.2) z₂.1‖ ≤
        (28 * M₀ / (ε * (ρ₀ * (R - r))) ^ (1 + (α : ℝ)) +
          12 * (ε * (ρ₀ * (R - r))) * φ_R) *
          parabolicDist z₁ z₂ ^ (α : ℝ))
    (hD2_sup : ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + (R - r) / 2) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(r + (R - r) / 2) ^ 2) 0,
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z.2)) z.1‖ ≤
        4 * M₀ / (ε * (ρ₀ * (R - r))) ^ 2 + 2 * (ε * (ρ₀ * (R - r))) ^ (α : ℝ) * φ_R)
    (hD2_h : ∀ z₁ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + (R - r) / 2) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(r + (R - r) / 2) ^ 2) 0,
      ∀ z₂ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + (R - r) / 2) ∩
        {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-(r + (R - r) / 2) ^ 2) 0,
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1 -
        fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1‖ ≤
        φ_R * parabolicDist z₁ z₂ ^ (α : ℝ))
    {z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ}
    (hz₁ : z₁ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩
      {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-r ^ 2) 0)
    (hz₂ : z₂ ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩
      {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc (-r ^ 2) 0)
    (ht_le : z₂.2 ≤ z₁.2) (hnear : parabolicDist z₁ z₂ < ρ₀ * (R - r) / 4)
    (hbdy_pt : z₁.1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ < ρ₀ * (R - r)) :
    let W := ((n : ℝ) ^ 2 + (n : ℝ) + 1) * (M_c + 1) * K_c ^ 2
    ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1 -
      fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1‖ +
    |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤
      3 * C_hs * (600 * W) * ((ρ₀ ^ (α : ℝ) + ε ^ (α : ℝ)) * φ_R +
        (M₀ + M_f + H_f) / (ε ^ 2 * ρ₀ ^ (2 + (α : ℝ)) * (R - r) ^ (2 + (α : ℝ)))) *
        parabolicDist z₁ z₂ ^ (α : ℝ) := by
  intro W
  have hα₀ : (0 : ℝ) ≤ (α : ℝ) := NNReal.coe_nonneg α
  have hα₁ : (α : ℝ) ≤ 1 := by exact_mod_cast hα1.le
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let H_cl : Set (EuclideanSpace ℝ (Fin n)) := {x | 0 ≤ x i_last}
  have hH_closed : IsClosed H_cl := isClosed_le continuous_const (PiLp.continuous_apply 2 _ i_last)
  let δ := R - r
  let r_b := r + δ / 2
  let ρ := ρ₀ * δ
  let h := ε * ρ
  have hδ_pos : 0 < δ := sub_pos.mpr hlt
  have hδ_le1 : δ ≤ 1 := by dsimp only [δ]; linarith
  have hρ_pos : 0 < ρ := mul_pos hρ₀_pos hδ_pos
  have hh_pos : 0 < h := mul_pos hε_pos hρ_pos
  have hrb_le34 : r_b ≤ 3 / 4 := by dsimp only [r_b, δ]; linarith
  have hrb_sub34 :
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) r_b ∩ H_cl) ×ˢ Icc (-r_b ^ 2) 0 ⊆
      (closedBall 0 (3 / 4) ∩ H_cl) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0 := fun z hz ↦
    ⟨⟨closedBall_subset_closedBall hrb_le34 hz.1.1, hz.1.2⟩,
      ⟨by nlinarith [hz.2.1, show 0 ≤ r_b by dsimp only [r_b, δ]; linarith], hz.2.2⟩⟩
  let x_c := projTang hn z₁.1
  have hxc_last : x_c i_last = 0 := by
    dsimp only [x_c, i_last]
    have heq : (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n) = lastIdx hn :=
      Fin.ext (lastIdx_val hn).symm
    rw [heq]; exact projTang_last hn z₁.1
  have hxc_norm : ‖x_c‖ ≤ r :=
    (norm_projTang_le hn z₁.1).trans (mem_closedBall_zero_iff.mp hz₁.1.1)
  have h3ρ_pos : 0 < 3 * ρ := mul_pos (by norm_num) hρ_pos
  have h3ρ_inv_pos : 0 < (3 * ρ)⁻¹ := inv_pos.mpr h3ρ_pos
  have hrb_ge : r ≤ r_b := by dsimp only [r_b, δ]; linarith only [hδ_pos]
  have hr_nn : 0 ≤ r := by linarith only [hr]
  have hxc_rb : (x_c, z₁.2) ∈ (closedBall 0 r_b ∩ H_cl) ×ˢ Icc (-r_b ^ 2) 0 :=
    ⟨⟨mem_closedBall_zero_iff.mpr (hxc_norm.trans hrb_ge),
      by change 0 ≤ x_c i_last; rw [hxc_last]⟩,
      ⟨by nlinarith only [hz₁.2.1, hrb_ge, hr_nn], hz₁.2.2⟩⟩
  have hmap_rb : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩ H_cl,
      ∀ s ∈ Icc (-(3 / 4 : ℝ) ^ 2) 0,
        (x_c + (3 * ρ) • y, z₁.2 + (3 * ρ) ^ 2 * s) ∈
          (closedBall 0 r_b ∩ H_cl) ×ˢ Icc (-r_b ^ 2) 0 := by
    intro y hy s hs
    have hny : ‖y‖ ≤ 3 / 4 := mem_closedBall_zero_iff.mp hy.1
    refine ⟨⟨mem_closedBall_zero_iff.mpr ?_, ?_⟩, ⟨?_, ?_⟩⟩
    · calc ‖x_c + (3 * ρ) • y‖ ≤ ‖x_c‖ + (3 * ρ) * ‖y‖ := by
            simpa [norm_smul, Real.norm_of_nonneg h3ρ_pos.le] using
              norm_add_le x_c ((3 * ρ) • y)
        _ ≤ r + (3 * ρ) * (3 / 4) := add_le_add hxc_norm
            (mul_le_mul_of_nonneg_left hny h3ρ_pos.le)
        _ ≤ r_b := by
            dsimp only [r_b, ρ, δ]
            nlinarith only [hρ₀_le, hδ_pos]
    · change 0 ≤ x_c i_last + (3 * ρ) * y i_last
      rw [hxc_last, zero_add]; exact mul_nonneg h3ρ_pos.le hy.2
    · have hrb2 : r_b ^ 2 - r ^ 2 ≥ 5 / 8 * δ := by
        dsimp only [r_b, δ]; nlinarith only [hr, hδ_pos]
      have h3ρ_le : 3 * ρ ≤ 3 / 16 * δ := by
        dsimp only [ρ]; nlinarith only [hρ₀_le, hδ_pos]
      have hρ2 : (3 / 4 : ℝ) ^ 2 * (3 * ρ) ^ 2 ≤ 1 / 4 * δ := by
        nlinarith only [h3ρ_pos, h3ρ_le, hδ_le1, hδ_pos]
      nlinarith only [hz₁.2.1, hs.1, hrb2, hρ2, hδ_pos]
    · nlinarith only [hz₁.2.2, hs.2, sq_nonneg (3 * ρ)]
  have hsetup := rescaled_cutoff_setup hn hα1 (K_loc := H_cl) hH_closed
    (x_c := x_c) (t₀ := z₁.2) (R_loc := 3 * ρ) (a := a) (b := b) (c := c) (f := f) (u := u)
    (fun y hy s hs ↦ hrb_sub34 (hmap_rb y hy s hs)) hu_cd hpde
  obtain ⟨hw_cd, hderivs, ⟨_, Hw, hHw_nn, hMw_bd, hHw_bd⟩,
    hzero_out, hinner, hF_form⟩ := hsetup
  have hrhs := rescaled_rhs_holder_bound hα1 (K_loc := H_cl)
    (x_c := x_c) (r := 1 / 2) (R := 3 / 4) (t₀ := z₁.2) (R_loc := 3 * ρ) (R_max := 1 / 4)
    (h := h) (M_c := M_c) (K_c := K_c) (M₀ := M₀) (M_f := M_f) (H_f := H_f) (φ_R := φ_R)
    (c₁₀ := 6) (c₁₁ := 2) (c₂₀ := 4) (c₂₁ := 2)
    (d₀₀ := 10) (d₀₁ := 3) (d₁₀ := 28) (d₁₁ := 12)
    (by norm_num) (by norm_num) (by norm_num)
    hh_pos (by dsimp only [h]; nlinarith only [hε_le, hρ_pos])
    (by dsimp only [ρ]; nlinarith only [hρ₀_le, hδ_le1, hδ_pos, hρ₀_pos])
    hMc hKc hM₀ hMf hHf hφR
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hcut hxc_rb hmap_rb
    (fun i j z hz ↦ ha_bd i j z (hrb_sub34 hz))
    (fun i j z₁' h1 z₂' h2 ↦ ha_h i j z₁' (hrb_sub34 h1) z₂' (hrb_sub34 h2))
    (fun i z hz ↦ hb_bd i z (hrb_sub34 hz))
    (fun i z₁' h1 z₂' h2 ↦ hb_h i z₁' (hrb_sub34 h1) z₂' (hrb_sub34 h2))
    (fun z hz ↦ hc_bd z (hrb_sub34 hz))
    (fun z₁' h1 z₂' h2 ↦ hc_h z₁' (hrb_sub34 h1) z₂' (hrb_sub34 h2))
    (fun z hz ↦ hf_bd z (hrb_sub34 hz))
    (fun z₁' h1 z₂' h2 ↦ hf_h z₁' (hrb_sub34 h1) z₂' (hrb_sub34 h2))
    (fun z hz ↦ hu_bd z (hrb_sub34 hz)) hu_h hDu_bd hDu_h hD2_sup hD2_h
    (fun y hy s hs ho ↦ (hzero_out y hy s hs (by norm_num at ho ⊢; exact ho)).2.2.2.2)
    (fun y hy s hs ↦ by simpa only [Matrix.of_apply] using hF_form y hy s hs)
  obtain ⟨M_F, H_F, hMF_nn, hHF_nn, hMFHF_raw, hF_b, hF_h⟩ := hrhs
  have hMFHF : M_F + H_F ≤ 600 * W * ((3 * ρ) ^ (2 + 2 * (α : ℝ)) * φ_R +
      (3 * ρ) ^ 2 * h ^ (α : ℝ) * φ_R + (3 * ρ) ^ 2 * (M₀ + M_f + H_f) / h ^ 2) :=
    hMFHF_raw.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
      (by positivity))
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ a i j x_c z₁.2
  have hA_ell : ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ ∧
        A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2 := fun ξ ↦ by
    rw [toQuadraticForm'_eq_doubleSum]; exact ha_ell (x_c, z₁.2) (hrb_sub34 hxc_rb) ξ
  have hw_bdy0 : ∀ y ∈ H_cl, y i_last = 0 → ∀ s ∈ Icc (-1 : ℝ) 0,
      (if ‖y‖ < 3 / 4 ∧ -(3 / 4 : ℝ) ^ 2 < s then
        spatialCutoff (1 / 2) (3 / 4) y * timeCutoff (1 / 2) (3 / 4) s *
          u (x_c + (3 * ρ) • y) (z₁.2 + (3 * ρ) ^ 2 * s)
      else 0) = 0 := by
    intro y hy hy0 s hs
    split_ifs with hin
    · have hmem := hrb_sub34 (hmap_rb y ⟨mem_closedBall_zero_iff.mpr hin.1.le, hy⟩ s
        ⟨hin.2.le, hs.2⟩)
      have hlast : (x_c + (3 * ρ) • y) i_last = 0 := by
        change x_c i_last + (3 * ρ) * y i_last = 0; rw [hxc_last, hy0]; ring
      rw [hu_bdy _ hmem.1 hlast _ hmem.2, mul_zero]
    · rfl
  have hest := hhs (A := A) hHw_nn hMF_nn hHF_nn hA_ell
    (fun y hy ↦ (hzero_out y hy (-1) (by norm_num) (Or.inr (by norm_num))).1)
    (fun y _ hy0 s hs ↦ bdy_derivs_zero_of_halfSpace_zero hn hw_cd hw_bdy0 hy0 hs)
    (fun y hy t ht ↦ (hderivs y (show 0 ≤ y i_last from le_of_lt hy) t ht).1)
    (fun y hy t ht ↦ (hderivs y (show 0 ≤ y i_last from le_of_lt hy) t ht).2.1)
    (fun y hy t ht ↦ (hderivs y hy t ht).2.2.1)
    (fun y hy t ht ↦ (hderivs y hy t ht).2.2.2)
    hMw_bd hHw_bd
    (fun y hy _ ↦ (hzero_out y hy (-1) (by norm_num) (Or.inr (by norm_num))).2.2.2.2)
    hF_b hF_h
  let d := parabolicDist z₁ z₂
  let y₁ : EuclideanSpace ℝ (Fin n) := (3 * ρ)⁻¹ • (z₁.1 - x_c)
  let y₂ : EuclideanSpace ℝ (Fin n) := (3 * ρ)⁻¹ • (z₂.1 - x_c)
  let s₂ : ℝ := (z₂.2 - z₁.2) / (3 * ρ) ^ 2
  have hy₁_mem : y₁ ∈ H_cl := by
    change 0 ≤ (3 * ρ)⁻¹ * (z₁.1 i_last - x_c i_last)
    rw [hxc_last, sub_zero]; exact mul_nonneg h3ρ_inv_pos.le hz₁.1.2
  have hy₂_mem : y₂ ∈ H_cl := by
    change 0 ≤ (3 * ρ)⁻¹ * (z₂.1 i_last - x_c i_last)
    rw [hxc_last, sub_zero]; exact mul_nonneg h3ρ_inv_pos.le hz₂.1.2
  have hny₁ : ‖y₁‖ < 1 / 3 := by
    dsimp only [y₁]; rw [norm_smul, Real.norm_of_nonneg h3ρ_inv_pos.le, norm_sub_projTang]
    rw [abs_of_nonneg hz₁.1.2]
    calc (3 * ρ)⁻¹ * z₁.1 i_last < (3 * ρ)⁻¹ * ρ :=
          mul_lt_mul_of_pos_left hbdy_pt h3ρ_inv_pos
      _ = 1 / 3 := by field_simp [hρ_pos.ne']
  have hny₂ : ‖y₂‖ < 1 / 2 := by
    have hdiff : ‖y₂ - y₁‖ < 1 / 12 := by
      have heq : y₂ - y₁ = (3 * ρ)⁻¹ • (z₂.1 - z₁.1) := by
        dsimp only [y₁, y₂]; rw [← smul_sub]; simp
      rw [heq, norm_smul, Real.norm_of_nonneg h3ρ_inv_pos.le]
      have hx : ‖z₂.1 - z₁.1‖ ≤ d := by
        rw [norm_sub_rev]; dsimp only [d]; rw [parabolicDist_def]
        exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
      calc (3 * ρ)⁻¹ * ‖z₂.1 - z₁.1‖ ≤ (3 * ρ)⁻¹ * d :=
            mul_le_mul_of_nonneg_left hx h3ρ_inv_pos.le
        _ < (3 * ρ)⁻¹ * (ρ / 4) := mul_lt_mul_of_pos_left hnear h3ρ_inv_pos
        _ = 1 / 12 := by field_simp [hρ_pos.ne']; ring
    have htri : ‖y₂‖ ≤ ‖y₁‖ + ‖y₂ - y₁‖ := by
      have := norm_add_le y₁ (y₂ - y₁); simpa only [add_sub_cancel] using this
    linarith only [htri, hny₁, hdiff]
  have hs₂_lo : -(1 / 2 : ℝ) ^ 2 < s₂ := by
    have hrt : Real.sqrt |z₁.2 - z₂.2| ≤ d := by
      dsimp only [d]; rw [parabolicDist_def]
      exact le_add_of_nonneg_left (norm_nonneg _)
    have ht : |z₁.2 - z₂.2| < (ρ / 4) ^ 2 := by
      have h2 := mul_self_lt_mul_self (Real.sqrt_nonneg _) (hrt.trans_lt hnear)
      rwa [Real.mul_self_sqrt (abs_nonneg _), ← sq] at h2
    rw [abs_of_nonneg (sub_nonneg.mpr ht_le)] at ht
    dsimp only [s₂]; rw [lt_div_iff₀ (sq_pos_of_pos h3ρ_pos)]
    have hnn := sq_nonneg ρ
    linarith only [ht, hnn]
  have hs₂_mem : s₂ ∈ Icc (-1 : ℝ) 0 :=
    ⟨by linarith only [hs₂_lo],
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht_le) (sq_nonneg _)⟩
  have hpair := hest y₁ hy₁_mem 0 (by norm_num) y₂ hy₂_mem s₂ hs₂_mem
  have hi1 := hinner y₁ hy₁_mem 0 (by norm_num) (by linarith only [hny₁]) (by norm_num)
  have hi2 := hinner y₂ hy₂_mem s₂ hs₂_mem hny₂ hs₂_lo
  have hxy1 : x_c + (3 * ρ) • y₁ = z₁.1 := by
    dsimp only [y₁]; rw [smul_smul, mul_inv_cancel₀ h3ρ_pos.ne', one_smul, add_sub_cancel]
  have hxy2 : x_c + (3 * ρ) • y₂ = z₂.1 := by
    dsimp only [y₂]; rw [smul_smul, mul_inv_cancel₀ h3ρ_pos.ne', one_smul, add_sub_cancel]
  have hts2 : z₁.2 + (3 * ρ) ^ 2 * s₂ = z₂.2 := by
    dsimp only [s₂]; field_simp [h3ρ_pos.ne']; ring
  rw [hxy1, mul_zero, add_zero] at hi1; rw [hxy2, hts2] at hi2
  dsimp only at hi1 hi2 hpair
  rw [hi1.1, hi1.2, hi2.1, hi2.2, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (sq_nonneg (3 * ρ)), ← mul_sub, abs_mul,
    abs_of_nonneg (sq_nonneg (3 * ρ)), ← mul_add] at hpair
  have hpd : parabolicDist (y₁, (0 : ℝ)) (y₂, s₂) = (3 * ρ)⁻¹ * d := by
    dsimp only [d]
    rw [parabolicDist_def, parabolicDist_def, zero_sub, abs_neg]
    have heq : y₁ - y₂ = (3 * ρ)⁻¹ • (z₁.1 - z₂.1) := by
      dsimp only [y₁, y₂]; rw [← smul_sub]; simp
    rw [heq, norm_smul, Real.norm_of_nonneg h3ρ_inv_pos.le]
    dsimp only [s₂]
    rw [abs_div, abs_of_nonneg (sq_nonneg (3 * ρ)), abs_sub_comm, Real.sqrt_div (abs_nonneg _),
      Real.sqrt_sq h3ρ_pos.le, div_eq_inv_mul, mul_add]
  rw [hpd] at hpair
  have h600W_nn : 0 ≤ 600 * W :=
    mul_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg
        (add_nonneg (add_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) zero_le_one)
        (add_nonneg hMc zero_le_one)) (sq_nonneg _))
  have hS0_nn : 0 ≤ M₀ + M_f + H_f := add_nonneg (add_nonneg hM₀ hMf) hHf
  have hbound : (3 * ρ) ^ 2 * (‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1 -
        fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1‖ +
      |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2|) ≤
      C_hs * (600 * W * ((3 * ρ) ^ (2 + 2 * (α : ℝ)) * φ_R +
        (3 * ρ) ^ 2 * (ε * ρ) ^ (α : ℝ) * φ_R +
        (3 * ρ) ^ 2 * (M₀ + M_f + H_f) / (ε * ρ) ^ 2)) * ((3 * ρ)⁻¹ * d) ^ (α : ℝ) :=
    hpair.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMFHF hChs.le)
      (Real.rpow_nonneg (mul_nonneg h3ρ_inv_pos.le (parabolicDist_nonneg _ _)) _))
  exact unscale_c2_holder hα₀ hα₁ hρ_pos hδ_pos hδ_le1 hρ₀_pos hε_pos rfl
    (by linarith only [hρ_pos]) le_rfl hChs.le h600W_nn hφR hS0_nn
    (parabolicDist_nonneg _ _) hbound

/-- **Local boundary linear parabolic Schauder estimate** on the half-space unit backward parabolic
cylinder: for uniformly parabolic `C^{0,α}` coefficients on `Q_{3/4}^+`, every `C³` solution `u`
`∂_t u - a^{ij} ∂_i∂_j u - b^i ∂_i u - c u = f` on `Q_{3/4}^+` vanishing on `{x_{n-1} = 0}`
satisfies uniform `C^{2,α}` bounds on `Q_{1/2}^+` controlled solely by `M₀ + M_f + H_f`. -/
theorem linear_parabolic_schauder_halfSpace (hn : 0 < n)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {lam Lam M_c : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (hM_c : 0 ≤ M_c) :
    ∃ C_S > 0,
      ∀ {a : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
        {b : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
        {c f u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
        {M₀ M_f H_f : ℝ},
        0 ≤ M₀ → 0 ≤ M_f → 0 ≤ H_f →
        let H_cl : Set (EuclideanSpace ℝ (Fin n)) :=
          {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}
        let Q34 : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
          (closedBall 0 (3 / 4) ∩ H_cl) ×ˢ Icc (-(3 / 4 : ℝ) ^ 2) 0
        let Q12 : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
          (closedBall 0 (1 / 2) ∩ H_cl) ×ˢ Icc (-(1 / 2 : ℝ) ^ 2) 0
        (∀ z ∈ Q34, ContDiffAt ℝ 3 (uncurry u) z) →
        (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩ H_cl,
          x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0 →
          ∀ t ∈ Icc (-(3 / 4 : ℝ) ^ 2) 0, u x t = 0) →
        (∀ z ∈ Q34, ∀ ξ : EuclideanSpace ℝ (Fin n),
          lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a i j z.1 z.2 * ξ i * ξ j ∧
            ∑ i, ∑ j, a i j z.1 z.2 * ξ i * ξ j ≤ Lam * ‖ξ‖ ^ 2) →
        (∀ i j, ∀ z ∈ Q34, |a i j z.1 z.2| ≤ M_c) →
        (∀ i j, ∀ z₁ ∈ Q34, ∀ z₂ ∈ Q34,
          |a i j z₁.1 z₁.2 - a i j z₂.1 z₂.2| ≤
            M_c * parabolicDist z₁ z₂ ^ (α : ℝ)) →
        (∀ i, ∀ z ∈ Q34, |b i z.1 z.2| ≤ M_c) →
        (∀ i, ∀ z₁ ∈ Q34, ∀ z₂ ∈ Q34,
          |b i z₁.1 z₁.2 - b i z₂.1 z₂.2| ≤
            M_c * parabolicDist z₁ z₂ ^ (α : ℝ)) →
        (∀ z ∈ Q34, |c z.1 z.2| ≤ M_c) →
        (∀ z₁ ∈ Q34, ∀ z₂ ∈ Q34,
          |c z₁.1 z₁.2 - c z₂.1 z₂.2| ≤ M_c * parabolicDist z₁ z₂ ^ (α : ℝ)) →
        (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ∩ H_cl,
          ∀ t ∈ Icc (-(3 / 4 : ℝ) ^ 2) 0,
            deriv (u x) t -
              ((∑ i, ∑ j, a i j x t * fderiv ℝ (fderiv ℝ (fun y ↦ u y t)) x
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
               (∑ i, b i x t * fderiv ℝ (fun y ↦ u y t) x (EuclideanSpace.single i 1)) +
               c x t * u x t) = f x t) →
        (∀ z ∈ Q34, |u z.1 z.2| ≤ M₀) →
        (∀ z ∈ Q34, |f z.1 z.2| ≤ M_f) →
        (∀ z₁ ∈ Q34, ∀ z₂ ∈ Q34,
          |f z₁.1 z₁.2 - f z₂.1 z₂.2| ≤ H_f * parabolicDist z₁ z₂ ^ (α : ℝ)) →
        let B := C_S * (M₀ + M_f + H_f)
        (∀ z ∈ Q12, ‖fderiv ℝ (fun y ↦ u y z.2) z.1‖ ≤ B) ∧
        (∀ z ∈ Q12, ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z.2)) z.1‖ ≤ B) ∧
        (∀ z ∈ Q12, |deriv (u z.1) z.2| ≤ B) ∧
        (∀ z₁ ∈ Q12, ∀ z₂ ∈ Q12,
          ‖fderiv ℝ (fun y ↦ u y z₁.2) z₁.1 -
            fderiv ℝ (fun y ↦ u y z₂.2) z₂.1‖ ≤
            B * parabolicDist z₁ z₂ ^ (α : ℝ)) ∧
        (∀ z₁ ∈ Q12, ∀ z₂ ∈ Q12,
          ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1 -
            fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1‖ ≤
            B * parabolicDist z₁ z₂ ^ (α : ℝ)) ∧
        (∀ z₁ ∈ Q12, ∀ z₂ ∈ Q12,
          |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤
            B * parabolicDist z₁ z₂ ^ (α : ℝ)) := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have hα₁ : (α : ℝ) ≤ 1 := by exact_mod_cast hα1.le
  obtain ⟨K_c, hKc_ge1, hcut⟩ :=
    cutoff_bounds (n := n) (r := 1 / 2) (R := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
      hα_pos.le hα₁
  obtain ⟨C_int₀, hCint₀_pos, hint₀⟩ :=
    PaperLib.Analysis.NonlinearParabolicRegularity.constant_coeff_interior_estimate (n := n)
      hα hα1 (Lam := Lam) hlam
  let C_int : ℝ := 2 * C_int₀
  have hCint_pos : 0 < C_int := by positivity
  have hint := fun {A : Matrix (Fin n) (Fin n) ℝ}
      {w dtw : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
      {Dw : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
      {D2w : EuclideanSpace ℝ (Fin n) → ℝ →
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
      {Mw Hw M_F H_F : ℝ} (_ : 0 ≤ Hw) (_ : 0 ≤ M_F) (_ : 0 ≤ H_F)
      hA hw0 hDw hD2w hdt
      (hsup : ∀ y, ∀ t ∈ Icc (-1 : ℝ) 0,
        |w y t| ≤ Mw ∧ ‖Dw y t‖ ≤ Mw ∧ ‖D2w y t‖ ≤ Mw ∧ |dtw y t| ≤ Mw)
      (hhold : ∀ y₁, ∀ t₁ ∈ Icc (-1 : ℝ) 0, ∀ y₂, ∀ t₂ ∈ Icc (-1 : ℝ) 0,
        let dα := parabolicDist (y₁, t₁) (y₂, t₂) ^ (α : ℝ)
        |w y₁ t₁ - w y₂ t₂| ≤ Hw * dα ∧ ‖Dw y₁ t₁ - Dw y₂ t₂‖ ≤ Hw * dα ∧
        ‖D2w y₁ t₁ - D2w y₂ t₂‖ ≤ Hw * dα ∧ |dtw y₁ t₁ - dtw y₂ t₂| ≤ Hw * dα)
      hFb hFh y₁ t₁ ht₁ y₂ t₂ ht₂ ↦ by
    have hraw := hint₀ (by norm_num : (-1 : ℝ) < 0) (A := A) (w := w) (dtw := dtw)
      (Dw := Dw) (D2w := D2w) (M₀ := Mw) (M₁ := Mw) (M₂ := Mw) (M_t := Mw)
      (H₀ := Hw) (H₁ := Hw) (H₂ := Hw) (H_t := Hw) (M_F := M_F) (H_F := H_F)
      hA hw0 hDw hD2w hdt
      (fun y t ht ↦ (hsup y t ht).1) (fun y t ht ↦ (hsup y t ht).2.1)
      (fun y t ht ↦ (hsup y t ht).2.2.1) (fun y t ht ↦ (hsup y t ht).2.2.2)
      (fun x₁ s₁ hs₁ x₂ s₂ hs₂ ↦ (hhold x₁ s₁ hs₁ x₂ s₂ hs₂).1)
      (fun x₁ s₁ hs₁ x₂ s₂ hs₂ ↦ (hhold x₁ s₁ hs₁ x₂ s₂ hs₂).2.1)
      (fun x₁ s₁ hs₁ x₂ s₂ hs₂ ↦ (hhold x₁ s₁ hs₁ x₂ s₂ hs₂).2.2.1)
      (fun x₁ s₁ hs₁ x₂ s₂ hs₂ ↦ (hhold x₁ s₁ hs₁ x₂ s₂ hs₂).2.2.2)
      hFb hFh y₁ t₁ ht₁ y₂ t₂ ht₂
    simpa only [show C_int₀ * (1 + (0 - (-1 : ℝ))) = C_int by dsimp only [C_int]; ring] using hraw
  obtain ⟨C_hs, hChs_pos, hhs⟩ :=
    constant_coeff_halfSpace_estimate (n := n) hn hα hα1 hlam hLam
  obtain ⟨C_it, hCit_pos, hiter⟩ :=
    iteration_absorb (θ := 1 / 2) (m := 2 + (α : ℝ)) (by norm_num) (by norm_num) (by positivity)
  let W := ((n : ℝ) ^ 2 + (n : ℝ) + 1) * (M_c + 1) * K_c ^ 2
  let C_step := 1800 * (max C_int C_hs + 1) * W
  have hW_ge1 : 1 ≤ W := by
    dsimp only [W]
    have h1 : 1 ≤ ((n : ℝ) ^ 2 + (n : ℝ) + 1) * (M_c + 1) := by
      nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
    have h2 : 1 ≤ K_c ^ 2 := by nlinarith
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hCstep_pos : 0 < C_step := by dsimp only [C_step]; positivity
  let η : ℝ := min (1 / 16) ((1 / (8 * C_step + 1)) ^ ((α : ℝ)⁻¹))
  have hη_pos : 0 < η := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hη_le16 : η ≤ 1 / 16 := min_le_left _ _
  have hη_absorb : 2 * C_step * η ^ (α : ℝ) ≤ 1 / 4 := by
    have h1 : η ^ (α : ℝ) ≤ ((1 / (8 * C_step + 1)) ^ ((α : ℝ)⁻¹)) ^ (α : ℝ) :=
      Real.rpow_le_rpow hη_pos.le (min_le_right _ _) hα_pos.le
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα_pos.ne', Real.rpow_one] at h1
    have h2 : 2 * C_step * (1 / (8 * C_step + 1)) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2
  let C_mid : ℝ := C_it * (2 * C_step / (η ^ 2 * η ^ (2 + (α : ℝ))) /
    (1 / 8 : ℝ) ^ (2 + (α : ℝ)))
  have hCmid_nn : 0 ≤ C_mid := by dsimp only [C_mid]; positivity
  refine ⟨500000 * (C_mid + 1), by positivity, ?_⟩
  intro a b c f u M₀ M_f H_f hM₀ hMf hHf H_cl Q34 Q12 hu_cd hu_bdy ha_ell ha_bd ha_h
    hb_bd hb_h hc_bd hc_h hpde hu_bd hf_bd hf_h
  let Q := fun r : ℝ ↦
    (closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩ H_cl) ×ˢ Icc (-r ^ 2) 0
  have hQ_sub34 : ∀ {r : ℝ}, 0 ≤ r → r ≤ 3 / 4 → Q r ⊆ Q34 := fun _ hr34 z hz ↦
    ⟨⟨closedBall_subset_closedBall hr34 hz.1.1, hz.1.2⟩,
      ⟨by nlinarith [hz.2.1], hz.2.2⟩⟩
  have hQ_mono : ∀ {r₁ r₂ : ℝ}, 0 ≤ r₁ → r₁ ≤ r₂ → Q r₁ ⊆ Q r₂ :=
    fun _ hle z hz ↦
    ⟨⟨closedBall_subset_closedBall hle hz.1.1, hz.1.2⟩, ⟨by nlinarith [hz.2.1], hz.2.2⟩⟩
  have hH_closed : IsClosed H_cl :=
    isClosed_le continuous_const
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
  have hQ34_cp : IsCompact Q34 :=
    ((isCompact_closedBall _ _).inter_right hH_closed).prod isCompact_Icc
  obtain ⟨_, H2_gl, _, hH2gl_nn, _, hH2gl⟩ :=
    exists_parabolic_holder_of_compact_contDiff1 hQ34_cp
    hα_pos.le hα₁ (g := fun z ↦ fderiv ℝ (fderiv ℝ (fun y ↦ u y z.2)) z.1)
    (fun z hz ↦ (contDiffAt_spatial_derivs_of_uncurry (hu_cd z hz)).2.2.1)
  obtain ⟨_, Ht_gl, _, hHtgl_nn, _, hHtgl⟩ :=
    exists_parabolic_holder_of_compact_contDiff1 hQ34_cp
    hα_pos.le hα₁ (g := fun z ↦ deriv (u z.1) z.2)
    (fun z hz ↦ (contDiffAt_spatial_derivs_of_uncurry (hu_cd z hz)).2.2.2.1)
  let S2 := fun r : ℝ ↦ {q : ℝ |
    q = 0 ∨ ∃ z₁ ∈ Q r, ∃ z₂ ∈ Q r, z₁ ≠ z₂ ∧
    q = ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1 -
      fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1‖ /
        parabolicDist z₁ z₂ ^ (α : ℝ)}
  let St := fun r : ℝ ↦ {q : ℝ |
    q = 0 ∨ ∃ z₁ ∈ Q r, ∃ z₂ ∈ Q r, z₁ ≠ z₂ ∧
    q = |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| / parabolicDist z₁ z₂ ^ (α : ℝ)}
  let φ2 := fun r : ℝ ↦ sSup (S2 r)
  let φt := fun r : ℝ ↦ sSup (St r)
  let φ := fun r : ℝ ↦ φ2 r + φt r
  have hS2_ne : ∀ r, (S2 r).Nonempty := fun r ↦ ⟨0, Or.inl rfl⟩
  have hSt_ne : ∀ r, (St r).Nonempty := fun r ↦ ⟨0, Or.inl rfl⟩
  have hS2_bdd : ∀ r ∈ Icc (5 / 8 : ℝ) (3 / 4), BddAbove (S2 r) := fun r hr ↦
    ⟨H2_gl, fun q hq ↦ by
      rcases hq with rfl | ⟨z₁, hz₁, z₂, hz₂, hne, rfl⟩
      · exact hH2gl_nn
      · exact (div_le_iff₀ (Real.rpow_pos_of_pos (parabolicDist_pos_of_ne hne) _)).mpr
          (hH2gl z₁ (hQ_sub34 (by linarith [hr.1]) hr.2 hz₁)
            z₂ (hQ_sub34 (by linarith [hr.1]) hr.2 hz₂))⟩
  have hSt_bdd : ∀ r ∈ Icc (5 / 8 : ℝ) (3 / 4), BddAbove (St r) := fun r hr ↦
    ⟨Ht_gl, fun q hq ↦ by
      rcases hq with rfl | ⟨z₁, hz₁, z₂, hz₂, hne, rfl⟩
      · exact hHtgl_nn
      · refine (div_le_iff₀ (Real.rpow_pos_of_pos (parabolicDist_pos_of_ne hne) _)).mpr ?_
        simpa only [Real.norm_eq_abs] using
          hHtgl z₁ (hQ_sub34 (by linarith [hr.1]) hr.2 hz₁)
            z₂ (hQ_sub34 (by linarith [hr.1]) hr.2 hz₂)⟩
  have hφ2_nn : ∀ r ∈ Icc (5 / 8 : ℝ) (3 / 4), 0 ≤ φ2 r := fun r hr ↦
    le_csSup (hS2_bdd r hr) (Or.inl rfl)
  have hφt_nn : ∀ r ∈ Icc (5 / 8 : ℝ) (3 / 4), 0 ≤ φt r := fun r hr ↦
    le_csSup (hSt_bdd r hr) (Or.inl rfl)
  have hφ_nn : ∀ r ∈ Icc (5 / 8 : ℝ) (3 / 4), 0 ≤ φ r := fun r hr ↦
    add_nonneg (hφ2_nn r hr) (hφt_nn r hr)
  have hφ_mono : ∀ r₁ ∈ Icc (5 / 8 : ℝ) (3 / 4), ∀ r₂ ∈ Icc (5 / 8 : ℝ) (3 / 4),
      r₁ ≤ r₂ → φ r₁ ≤ φ r₂ := fun r₁ hr₁ r₂ hr₂ hle ↦ by
    have hsub : Q r₁ ⊆ Q r₂ := hQ_mono (by linarith [hr₁.1]) hle
    have h1 : φ2 r₁ ≤ φ2 r₂ := csSup_le (hS2_ne r₁) fun q hq ↦ by
      rcases hq with rfl | ⟨z₁, hz₁, z₂, hz₂, hne, rfl⟩
      · exact hφ2_nn r₂ hr₂
      · exact le_csSup (hS2_bdd r₂ hr₂)
          (Or.inr ⟨z₁, hsub hz₁, z₂, hsub hz₂, hne, rfl⟩)
    have h2 : φt r₁ ≤ φt r₂ := csSup_le (hSt_ne r₁) fun q hq ↦ by
      rcases hq with rfl | ⟨z₁, hz₁, z₂, hz₂, hne, rfl⟩
      · exact hφt_nn r₂ hr₂
      · exact le_csSup (hSt_bdd r₂ hr₂)
          (Or.inr ⟨z₁, hsub hz₁, z₂, hsub hz₂, hne, rfl⟩)
    exact add_le_add h1 h2
  have hH2_of_φ : ∀ r ∈ Icc (5 / 8 : ℝ) (3 / 4), ∀ z₁ ∈ Q r, ∀ z₂ ∈ Q r,
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1 -
        fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1‖ ≤
          φ2 r * parabolicDist z₁ z₂ ^ (α : ℝ) := by
    intro r hr z₁ hz₁ z₂ hz₂
    by_cases hne : z₁ = z₂
    · subst hne; simp [parabolicDist_self, Real.zero_rpow hα_pos.ne']
    · exact (div_le_iff₀ (Real.rpow_pos_of_pos (parabolicDist_pos_of_ne hne) _)).mp
        (le_csSup (hS2_bdd r hr) (Or.inr ⟨z₁, hz₁, z₂, hz₂, hne, rfl⟩))
  have hHt_of_φ : ∀ r ∈ Icc (5 / 8 : ℝ) (3 / 4), ∀ z₁ ∈ Q r, ∀ z₂ ∈ Q r,
      |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤
        φt r * parabolicDist z₁ z₂ ^ (α : ℝ) := by
    intro r hr z₁ hz₁ z₂ hz₂
    by_cases hne : z₁ = z₂
    · subst hne; simp [parabolicDist_self, Real.zero_rpow hα_pos.ne']
    · exact (div_le_iff₀ (Real.rpow_pos_of_pos (parabolicDist_pos_of_ne hne) _)).mp
        (le_csSup (hSt_bdd r hr) (Or.inr ⟨z₁, hz₁, z₂, hz₂, hne, rfl⟩))
  let A_it : ℝ := C_step * (M₀ + M_f + H_f) / (η ^ 2 * η ^ (2 + (α : ℝ)))
  have hstep_it : ∀ r ∈ Icc (5 / 8 : ℝ) (3 / 4),
      ∀ R ∈ Icc (5 / 8 : ℝ) (3 / 4), r < R →
      φ r ≤ (1 / 2 : ℝ) * φ R + (2 * A_it) / (R - r) ^ (2 + (α : ℝ)) + 0 := by
    intro r hr R hR hlt
    have hinterp := halfSpace_step_interp hn hα1 hM₀ hr.1 hlt hR.2
      hη_pos hη_le16 hη_pos hη_le16
      (hφ2_nn R hR) (hφt_nn R hR) hu_cd hu_bd (hH2_of_φ R hR) (hHt_of_φ R hR)
    obtain ⟨hDu_bd, hu_h, hDu_h, hD2_sup, hdt_sup⟩ := hinterp
    have hD2_h_rb : ∀ z₁ ∈ Q (r + (R - r) / 2), ∀ z₂ ∈ Q (r + (R - r) / 2),
        ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1 -
          fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1‖ ≤
          φ R * parabolicDist z₁ z₂ ^ (α : ℝ) := fun z₁ h1 z₂ h2 ↦ by
      have hsub : Q (r + (R - r) / 2) ⊆ Q R := hQ_mono (by linarith [hr.1]) (by linarith)
      exact (hH2_of_φ R hR z₁ (hsub h1) z₂ (hsub h2)).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [φ]; linarith [hφt_nn R hR])
          (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
    have hpair_ord : ∀ z₁ ∈ Q r, ∀ z₂ ∈ Q r, z₂.2 ≤ z₁.2 →
        ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1 -
          fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1‖ +
        |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤
          ((1 / 4 : ℝ) * φ R + A_it / (R - r) ^ (2 + (α : ℝ))) *
            parabolicDist z₁ z₂ ^ (α : ℝ) := by
      intro z₁ hz₁ z₂ hz₂ ht_le
      have hArew : C_step * (M₀ + M_f + H_f) /
          (η ^ 2 * η ^ (2 + (α : ℝ)) * (R - r) ^ (2 + (α : ℝ))) =
          A_it / (R - r) ^ (2 + (α : ℝ)) := by dsimp only [A_it]; rw [div_div]
      have hcoef_le :
          C_step * (η ^ (α : ℝ) + η ^ (α : ℝ)) * φ R ≤ (1 / 4 : ℝ) * φ R := by
        have h1 : C_step * (η ^ (α : ℝ) + η ^ (α : ℝ)) =
            2 * C_step * η ^ (α : ℝ) := by ring
        rw [h1]; exact mul_le_mul_of_nonneg_right hη_absorb (hφ_nn R hR)
      have hbr_nn : 0 ≤ (η ^ (α : ℝ) + η ^ (α : ℝ)) * φ R +
          (M₀ + M_f + H_f) / (η ^ 2 * η ^ (2 + (α : ℝ)) * (R - r) ^ (2 + (α : ℝ))) :=
        add_nonneg
          (mul_nonneg (add_nonneg (Real.rpow_nonneg hη_pos.le _) (Real.rpow_nonneg hη_pos.le _))
            (hφ_nn R hR))
          (div_nonneg (add_nonneg (add_nonneg hM₀ hMf) hHf)
            (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hη_pos.le _))
              (Real.rpow_nonneg (sub_pos.mpr hlt).le _)))
      by_cases hnear : parabolicDist z₁ z₂ < η * (R - r) / 4
      · by_cases hint_pt : η * (R - r) ≤ z₁.1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
        · have hA := halfSpace_step_interior_case hn hα1 hM_c hKc_ge1 hCint_pos hM₀ hMf hHf
            (hφ_nn R hR) hr.1 hlt hR.2 hη_pos hη_le16 hη_pos hη_le16 hcut hint
            hu_cd ha_ell ha_bd ha_h hb_bd hb_h hc_bd hc_h hpde hu_bd hf_bd hf_h
            hDu_bd hu_h hDu_h hD2_sup hD2_h_rb hz₁ ht_le hnear hint_pt
          have hC_le : 3 * C_int * (600 * W) ≤ C_step := by
            have h1 : C_int ≤ max C_int C_hs + 1 :=
              (le_max_left C_int C_hs).trans (by linarith only)
            dsimp only [C_step]; nlinarith only [h1, hW_ge1]
          refine hA.trans (mul_le_mul_of_nonneg_right ?_
            (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
          calc 3 * C_int * (600 * W) * ((η ^ (α : ℝ) + η ^ (α : ℝ)) * φ R +
                (M₀ + M_f + H_f) / (η ^ 2 * η ^ (2 + (α : ℝ)) * (R - r) ^ (2 + (α : ℝ))))
              ≤ C_step * ((η ^ (α : ℝ) + η ^ (α : ℝ)) * φ R +
                (M₀ + M_f + H_f) /
                  (η ^ 2 * η ^ (2 + (α : ℝ)) * (R - r) ^ (2 + (α : ℝ)))) :=
                mul_le_mul_of_nonneg_right hC_le hbr_nn
            _ = C_step * (η ^ (α : ℝ) + η ^ (α : ℝ)) * φ R +
                A_it / (R - r) ^ (2 + (α : ℝ)) := by
                rw [mul_add, ← mul_assoc, ← mul_div_assoc, hArew]
            _ ≤ (1 / 4 : ℝ) * φ R + A_it / (R - r) ^ (2 + (α : ℝ)) :=
                add_le_add hcoef_le le_rfl
        · push Not at hint_pt
          have hB := halfSpace_step_boundary_case hn hα1 hM_c hKc_ge1 hChs_pos hM₀ hMf hHf
            (hφ_nn R hR) hr.1 hlt hR.2 hη_pos hη_le16 hη_pos hη_le16 hcut hhs
            hu_cd hu_bdy ha_ell ha_bd ha_h hb_bd hb_h hc_bd hc_h hpde hu_bd hf_bd hf_h
            hDu_bd hu_h hDu_h hD2_sup hD2_h_rb hz₁ hz₂ ht_le hnear hint_pt
          have hC_le : 3 * C_hs * (600 * W) ≤ C_step := by
            have h1 : C_hs ≤ max C_int C_hs + 1 :=
              (le_max_right C_int C_hs).trans (by linarith only)
            dsimp only [C_step]; nlinarith only [h1, hW_ge1]
          refine hB.trans (mul_le_mul_of_nonneg_right ?_
            (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
          calc 3 * C_hs * (600 * W) * ((η ^ (α : ℝ) + η ^ (α : ℝ)) * φ R +
                (M₀ + M_f + H_f) / (η ^ 2 * η ^ (2 + (α : ℝ)) * (R - r) ^ (2 + (α : ℝ))))
              ≤ C_step * ((η ^ (α : ℝ) + η ^ (α : ℝ)) * φ R +
                (M₀ + M_f + H_f) /
                  (η ^ 2 * η ^ (2 + (α : ℝ)) * (R - r) ^ (2 + (α : ℝ)))) :=
                mul_le_mul_of_nonneg_right hC_le hbr_nn
            _ = C_step * (η ^ (α : ℝ) + η ^ (α : ℝ)) * φ R +
                A_it / (R - r) ^ (2 + (α : ℝ)) := by
                rw [mul_add, ← mul_assoc, ← mul_div_assoc, hArew]
            _ ≤ (1 / 4 : ℝ) * φ R + A_it / (R - r) ^ (2 + (α : ℝ)) :=
                add_le_add hcoef_le le_rfl
      · have hsub : Q r ⊆ Q (r + (R - r) / 2) :=
          hQ_mono (by linarith only [hr.1]) (by linarith only [hlt])
        have hsum : ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1 -
              fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1‖ +
            |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤
            12 * M₀ / (η * (η * (R - r))) ^ 2 +
              6 * (η * (η * (R - r))) ^ (α : ℝ) * φ R := by
          have h1 := (norm_sub_le _ _).trans
            (add_le_add (hD2_sup z₁ (hsub hz₁)) (hD2_sup z₂ (hsub hz₂)))
          have h2 := (abs_sub _ _).trans
            (add_le_add (hdt_sup z₁ (hsub hz₁)) (hdt_sup z₂ (hsub hz₂)))
          exact (add_le_add h1 h2).trans_eq (by dsimp only [φ]; ring)
        have hC48 : 48 ≤ C_step := by
          have h1 : 1 ≤ max C_int C_hs + 1 := by
            have := le_max_left C_int C_hs; linarith only [this, hCint_pos]
          dsimp only [C_step]; nlinarith only [h1, hW_ge1]
        have hC := halfSpace_step_far_case hα_pos.le hα₁ hη_pos hη_pos (sub_pos.mpr hlt) rfl
          hM₀ hMf hHf (hφ_nn R hR) hC48 (le_of_not_gt hnear) hsum
        rw [hArew] at hC
        exact hC.trans (mul_le_mul_of_nonneg_right (add_le_add hcoef_le le_rfl)
          (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
    have hpair_all : ∀ z₁ ∈ Q r, ∀ z₂ ∈ Q r,
        ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1 -
          fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1‖ +
        |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤
          ((1 / 4 : ℝ) * φ R + A_it / (R - r) ^ (2 + (α : ℝ))) *
            parabolicDist z₁ z₂ ^ (α : ℝ) := fun z₁ hz₁ z₂ hz₂ ↦ by
      rcases le_total z₂.2 z₁.2 with ht | ht
      · exact hpair_ord z₁ hz₁ z₂ hz₂ ht
      · have h := hpair_ord z₂ hz₂ z₁ hz₁ ht
        rwa [norm_sub_rev, abs_sub_comm, parabolicDist_comm] at h
    have hbound_nn : 0 ≤ (1 / 4 : ℝ) * φ R + A_it / (R - r) ^ (2 + (α : ℝ)) := by
      have := hφ_nn R hR; have := sub_pos.mpr hlt; dsimp only [A_it]; positivity
    have hφ2_le : φ2 r ≤ (1 / 4 : ℝ) * φ R + A_it / (R - r) ^ (2 + (α : ℝ)) :=
      csSup_le (hS2_ne r) fun q hq ↦ by
        rcases hq with rfl | ⟨z₁, hz₁, z₂, hz₂, hne, rfl⟩
        · exact hbound_nn
        · exact (div_le_iff₀ (Real.rpow_pos_of_pos (parabolicDist_pos_of_ne hne) _)).mpr
            (le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hpair_all z₁ hz₁ z₂ hz₂))
    have hφt_le : φt r ≤ (1 / 4 : ℝ) * φ R + A_it / (R - r) ^ (2 + (α : ℝ)) :=
      csSup_le (hSt_ne r) fun q hq ↦ by
        rcases hq with rfl | ⟨z₁, hz₁, z₂, hz₂, hne, rfl⟩
        · exact hbound_nn
        · exact (div_le_iff₀ (Real.rpow_pos_of_pos (parabolicDist_pos_of_ne hne) _)).mpr
            (le_trans (le_add_of_nonneg_left (norm_nonneg _)) (hpair_all z₁ hz₁ z₂ hz₂))
    have h2A : (2 * A_it) / (R - r) ^ (2 + (α : ℝ)) =
        2 * (A_it / (R - r) ^ (2 + (α : ℝ))) := by
      ring
    dsimp only [φ]; linarith
  have hφ_58 : φ (5 / 8) ≤ C_mid * (M₀ + M_f + H_f) := by
    have hab := hiter (r₀ := 5 / 8) (R₀ := 3 / 4) (A := 2 * A_it) (B := 0) (φ := φ)
      (by norm_num) (by dsimp only [A_it]; positivity) le_rfl
      (fun r hr ↦ hφ_nn r hr)
      (fun r₁ hr₁ r₂ hr₂ hle ↦ hφ_mono r₁ hr₁ r₂ hr₂ hle) hstep_it
    have hdiff : (3 / 4 : ℝ) - 5 / 8 = 1 / 8 := by norm_num
    rw [hdiff, add_zero] at hab
    refine hab.trans_eq ?_
    dsimp only [C_mid, A_it]; ring
  have hH_conv : Convex ℝ H_cl := fun x hx y hy a b ha hb _ ↦
    add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hH_cone : ∀ x ∈ H_cl, ∀ v ∈ H_cl, ∀ s ≥ (0 : ℝ), x + s • v ∈ H_cl :=
    fun x hx v hv s hs ↦ add_nonneg hx (mul_nonneg hs hv)
  have hH_half : ∀ v : EuclideanSpace ℝ (Fin n), v ∈ H_cl ∨ -v ∈ H_cl := fun v ↦ by
    rcases le_total 0 (v ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (by change 0 ≤ -v ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩; linarith)
  have h58_mem : (5 / 8 : ℝ) ∈ Icc (5 / 8 : ℝ) (3 / 4) := ⟨le_rfl, by norm_num⟩
  have hφ2_58 : φ2 (5 / 8) ≤ C_mid * (M₀ + M_f + H_f) := by
    have := hφt_nn (5 / 8) h58_mem; dsimp only [φ] at hφ_58; linarith
  have hφt_58 : φt (5 / 8) ≤ C_mid * (M₀ + M_f + H_f) := by
    have := hφ2_nn (5 / 8) h58_mem; dsimp only [φ] at hφ_58; linarith
  exact c2_bounds_of_holder_semis hH_conv hH_cone hH_half hα1 hCmid_nn hM₀ (by linarith)
    (by linarith)
    (fun x hx t ht ↦ hu_cd (x, t) (hQ_sub34 (by norm_num) (by norm_num) ⟨hx, ht⟩))
    (fun z hz ↦ hu_bd z (hQ_sub34 (by norm_num) (by norm_num) hz))
    (fun z₁ h1 z₂ h2 ↦ (hH2_of_φ (5 / 8) h58_mem z₁ h1 z₂ h2).trans
      (mul_le_mul_of_nonneg_right hφ2_58 (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)))
    (fun z₁ h1 z₂ h2 ↦ (hHt_of_φ (5 / 8) h58_mem z₁ h1 z₂ h2).trans
      (mul_le_mul_of_nonneg_right hφt_58 (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)))


end BoundarySchauder

end TauCeti.PDE

end
