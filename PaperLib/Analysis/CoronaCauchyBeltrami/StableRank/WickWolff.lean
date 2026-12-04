/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickCarleson

import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Wolff $L^1$ Duality and Holomorphic Polynomial Factorization

This module builds the Wolff $L^1$ polynomial bounds on top of `WickCarleson` and `WickDbar`:

1. **Holomorphic logarithms and polynomial factorization**: proves existence of holomorphic
   logarithms on discs (`exists_holo_log_ball`) and factors any polynomial nonvanishing on
   $\partial B(0, 1)$ into $F_1 F_2$ holomorphic past $\overline{B}(0, 1)$ with
   $\|F_1\|^2 = \|F_2\|^2 = \|P\|$ on $\partial B(0, 1)$.
2. **Carleson and Wolff $L^1$ polynomial bounds**: uses AM–GM and `carleson_L2_embedding`
   to prove direct Carleson (`carleson_poly_L1_bound`) and singularity-free Wolff
   (`wolff_poly_L1_bound`) $L^1$ polynomial bounds.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter Function Metric Polynomial
open scoped ComplexConjugate Topology ENNReal NNReal

namespace Complex.WickWolff

open Complex.WickDbar Complex.WickCarleson

/-! ### Part 1: Holomorphic logarithms on discs and root factorization of polynomials -/

/-- Every nonvanishing holomorphic function on an open disc `ball 0 R` (`0 < R`) admits a
holomorphic logarithm on `ball 0 R`. -/
theorem exists_holo_log_ball {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) R)) (hgnz : ∀ z ∈ ball (0 : ℂ) R, g z ≠ 0) :
    ∃ ℓ : ℂ → ℂ, DifferentiableOn ℂ ℓ (ball (0 : ℂ) R) ∧
      ∀ z ∈ ball (0 : ℂ) R, cexp (ℓ z) = g z := by
  have hlogd : DifferentiableOn ℂ (fun z ↦ deriv g z / g z) (ball (0 : ℂ) R) :=
    (hg.deriv isOpen_ball).div hg hgnz
  obtain ⟨ℓ, hℓ0, hℓd⟩ := (hlogd.isExactOn_ball).with_val_at 0 (Complex.log (g 0))
  refine ⟨ℓ, fun z hz ↦ (hℓd z hz).differentiableAt.differentiableWithinAt, ?_⟩
  have hconst : ∀ z ∈ ball (0 : ℂ) R, g z * cexp (-ℓ z) = 1 := by
    let F : ℂ → ℂ := fun z ↦ g z * cexp (-ℓ z)
    have hF_deriv : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt F 0 z := by
      intro z hz
      have hgz : HasDerivAt g (deriv g z) z :=
        (hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have hez : HasDerivAt (fun w ↦ cexp (-ℓ w)) (-(deriv g z / g z) * cexp (-ℓ z)) z := by
        have h1 := (hℓd z hz).neg.cexp
        simpa [mul_comm] using h1
      have hmul := hgz.mul hez
      have h0 : deriv g z * cexp (-ℓ z) + g z * (-(deriv g z / g z) * cexp (-ℓ z)) = 0 := by
        have hgz0 : g z ≠ 0 := hgnz z hz
        field_simp [hgz0]; ring
      rwa [h0] at hmul
    have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) R) :=
      fun z hz ↦ (hF_deriv z hz).differentiableAt.differentiableWithinAt
    have hF_eq : ∀ z ∈ ball (0 : ℂ) R, F z = F 0 := fun z hz ↦
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) R).isPreconnected hF_diff
        (fun w hw ↦ (hF_deriv w hw).deriv) hz (mem_ball_self hR)
    intro z hz
    rw [show g z * cexp (-ℓ z) = F z from rfl, hF_eq z hz]
    simp only [F, hℓ0, Complex.exp_neg]
    have hg0 : g 0 ≠ 0 := hgnz 0 (mem_ball_self hR)
    rw [Complex.exp_log hg0, mul_inv_cancel₀ hg0]
  intro z hz
  have h1 := hconst z hz
  rw [Complex.exp_neg] at h1
  have hexp0 : cexp (ℓ z) ≠ 0 := Complex.exp_ne_zero _
  calc cexp (ℓ z) = g z * (cexp (ℓ z))⁻¹ * cexp (ℓ z) := by rw [h1, one_mul]
    _ = g z * ((cexp (ℓ z))⁻¹ * cexp (ℓ z)) := mul_assoc _ _ _
    _ = g z := by rw [inv_mul_cancel₀ hexp0, mul_one]

/-- Helper: `1 - u ∈ slitPlane` whenever `‖u‖ < 1`. -/
lemma one_sub_mem_slitPlane {u : ℂ} (hu : ‖u‖ < 1) : 1 - u ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : u.re ≤ ‖u‖ := Complex.re_le_norm u
  simp only [Complex.sub_re, Complex.one_re]; linarith

/-- Helper: inductive factorization of `∏_{w ∈ L} (z - w)` when `‖w‖ ≠ 1` for all `w ∈ L`. -/
private lemma exists_list_linear_factorization (L : List ℂ) (hL : ∀ w ∈ L, ‖w‖ ≠ 1) :
    ∃ R : ℝ, 1 < R ∧ ∃ F₁ F₂ : ℂ → ℂ,
      DifferentiableOn ℂ F₁ (ball (0 : ℂ) R) ∧
      DifferentiableOn ℂ F₂ (ball (0 : ℂ) R) ∧
      (∀ z ∈ ball (0 : ℂ) R, F₁ z * F₂ z = (L.map (fun w ↦ z - w)).prod) ∧
      (∀ z ∈ sphere (0 : ℂ) 1,
        ‖F₁ z‖ ^ 2 = ‖(L.map (fun w ↦ z - w)).prod‖ ∧
        ‖F₂ z‖ ^ 2 = ‖(L.map (fun w ↦ z - w)).prod‖) := by
  induction L with
  | nil =>
    refine ⟨2, by norm_num, fun _ ↦ 1, fun _ ↦ 1, differentiableOn_const _,
      differentiableOn_const _, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  | cons w tail ih =>
    have hw_ne : ‖w‖ ≠ 1 := hL w (List.mem_cons_self ..)
    obtain ⟨R₀, hR₀, G₁, G₂, hG₁, hG₂, hGmul, hGnorm⟩ :=
      ih fun u hu ↦ hL u (List.mem_cons_of_mem w hu)
    rcases lt_or_gt_of_ne hw_ne with hw_lt | hw_gt
    · -- Case 1: `‖w‖ < 1`, Blaschke factor times holomorphic square root of `1 - conj w * z`.
      let Rw : ℝ := if w = 0 then 2 else (1 + ‖w‖⁻¹) / 2
      have hRw_gt : 1 < Rw := by
        dsimp only [Rw]
        split_ifs with h0
        · norm_num
        · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr h0
          have h1 : 1 < ‖w‖⁻¹ := (one_lt_inv₀ hpos).mpr hw_lt
          linarith
      have hmul_lt : ∀ z ∈ ball (0 : ℂ) Rw, ‖conj w * z‖ < 1 := by
        intro z hz
        rw [norm_mul, Complex.norm_conj]
        dsimp only [Rw] at hz
        split_ifs at hz with h0
        · simp [h0]
        · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr h0
          have h1 : 1 < ‖w‖⁻¹ := (one_lt_inv₀ hpos).mpr hw_lt
          have hz_lt : ‖z‖ < ‖w‖⁻¹ := (mem_ball_zero_iff.mp hz).trans (by linarith)
          calc ‖w‖ * ‖z‖ < ‖w‖ * ‖w‖⁻¹ := mul_lt_mul_of_pos_left hz_lt hpos
            _ = 1 := mul_inv_cancel₀ hpos.ne'
      let g : ℂ → ℂ := fun z ↦ cexp (Complex.log (1 - conj w * z) / 2)
      let u₁ : ℂ → ℂ := fun z ↦ ((z - w) / (1 - conj w * z)) * g z
      let u₂ : ℂ → ℂ := g
      have hden_slit : ∀ z ∈ ball (0 : ℂ) Rw, 1 - conj w * z ∈ Complex.slitPlane :=
        fun z hz ↦ one_sub_mem_slitPlane (hmul_lt z hz)
      have hden_ne : ∀ z ∈ ball (0 : ℂ) Rw, 1 - conj w * z ≠ 0 :=
        fun z hz ↦ Complex.slitPlane_ne_zero (hden_slit z hz)
      have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) Rw) :=
        (((differentiableOn_const (1 : ℂ)).sub
          ((differentiableOn_const (conj w)).mul differentiableOn_id)).clog hden_slit
          |>.div_const 2).cexp
      have hu₁_diff : DifferentiableOn ℂ u₁ (ball (0 : ℂ) Rw) :=
        ((differentiableOn_id.sub_const w).div
          ((differentiableOn_const 1).sub
            ((differentiableOn_const (conj w)).mul differentiableOn_id)) hden_ne).mul hg_diff
      have hgg : ∀ z ∈ ball (0 : ℂ) Rw, g z * g z = 1 - conj w * z := fun z hz ↦ by
        dsimp only [g]
        rw [← Complex.exp_add, add_halves, Complex.exp_log (hden_ne z hz)]
      let R := min R₀ Rw
      have hR : 1 < R := lt_min hR₀ hRw_gt
      refine ⟨R, hR, fun z ↦ u₁ z * G₁ z, fun z ↦ u₂ z * G₂ z,
        (hu₁_diff.mono (ball_subset_ball (min_le_right ..))).mul
          (hG₁.mono (ball_subset_ball (min_le_left ..))),
        (hg_diff.mono (ball_subset_ball (min_le_right ..))).mul
          (hG₂.mono (ball_subset_ball (min_le_left ..))), ?_, ?_⟩
      · intro z hz
        have hz₀ : z ∈ ball (0 : ℂ) R₀ := ball_subset_ball (min_le_left ..) hz
        have hzw : z ∈ ball (0 : ℂ) Rw := ball_subset_ball (min_le_right ..) hz
        have hu_mul : u₁ z * u₂ z = z - w := by
          dsimp only [u₁, u₂]
          rw [mul_assoc, hgg z hzw, div_mul_cancel₀ _ (hden_ne z hzw)]
        calc (u₁ z * G₁ z) * (u₂ z * G₂ z) = (u₁ z * u₂ z) * (G₁ z * G₂ z) := by ring
          _ = (z - w) * (tail.map (fun u ↦ z - u)).prod := by rw [hu_mul, hGmul z hz₀]
          _ = ((w :: tail).map (fun u ↦ z - u)).prod := by simp
      · intro z hz
        have hzw : z ∈ ball (0 : ℂ) Rw := mem_ball_zero_iff.mpr (by
          rw [mem_sphere_zero_iff_norm.mp hz]; exact hRw_gt)
        have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
        have hden_norm : ‖1 - conj w * z‖ = ‖z - w‖ := by
          have hzz : z * conj z = 1 := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1]; norm_num
          calc ‖1 - conj w * z‖ = ‖conj (1 - conj w * z)‖ := (Complex.norm_conj _).symm
            _ = ‖1 - w * conj z‖ := by simp [map_sub, map_mul]
            _ = ‖z * conj z - w * conj z‖ := by rw [hzz]
            _ = ‖(z - w) * conj z‖ := by rw [sub_mul]
            _ = ‖z - w‖ := by rw [norm_mul, Complex.norm_conj, hz1, mul_one]
        have hu2_sq : ‖u₂ z‖ ^ 2 = ‖z - w‖ := by
          rw [sq, ← norm_mul, show u₂ z * u₂ z = g z * g z from rfl, hgg z hzw, hden_norm]
        have hu1_sq : ‖u₁ z‖ ^ 2 = ‖z - w‖ := by
          dsimp only [u₁]
          rw [norm_mul, mul_pow, norm_div, hden_norm,
            div_self (by
              have hne : z - w ≠ 0 := sub_ne_zero.mpr fun heq ↦ by
                rw [heq] at hz1; exact hw_ne hz1
              exact norm_ne_zero_iff.mpr hne), one_pow, one_mul]
          exact hu2_sq
        obtain ⟨hG1n, hG2n⟩ := hGnorm z hz
        simp only [List.map_cons, List.prod_cons, norm_mul, mul_pow, hu1_sq, hu2_sq, hG1n, hG2n,
          and_self]
    · -- Case 2: `1 < ‖w‖`, holomorphic square root of `z - w = (-w) * (1 - z / w)`.
      have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw_gt)
      let Rw : ℝ := (1 + ‖w‖) / 2
      have hRw_gt : 1 < Rw := by dsimp only [Rw]; linarith
      have hdiv_lt : ∀ z ∈ ball (0 : ℂ) Rw, ‖z / w‖ < 1 := fun z hz ↦ by
        rw [norm_div, div_lt_one (norm_pos_iff.mpr hw0)]
        exact (mem_ball_zero_iff.mp hz).trans (by dsimp only [Rw]; linarith)
      let sw : ℂ := cexp (Complex.log (-w) / 2)
      have hsw2 : sw * sw = -w := by
        dsimp only [sw]
        rw [← Complex.exp_add, add_halves, Complex.exp_log (neg_ne_zero.mpr hw0)]
      let u : ℂ → ℂ := fun z ↦ sw * cexp (Complex.log (1 - z / w) / 2)
      have hden_slit : ∀ z ∈ ball (0 : ℂ) Rw, 1 - z / w ∈ Complex.slitPlane :=
        fun z hz ↦ one_sub_mem_slitPlane (hdiv_lt z hz)
      have hu_diff : DifferentiableOn ℂ u (ball (0 : ℂ) Rw) :=
        (differentiableOn_const sw).mul
          ((((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.div_const w)).clog
            hden_slit |>.div_const 2).cexp)
      have huu : ∀ z ∈ ball (0 : ℂ) Rw, u z * u z = z - w := fun z hz ↦ by
        dsimp only [u]
        have h1 : cexp (Complex.log (1 - z / w) / 2) * cexp (Complex.log (1 - z / w) / 2) =
            1 - z / w := by
          rw [← Complex.exp_add, add_halves,
            Complex.exp_log (Complex.slitPlane_ne_zero (hden_slit z hz))]
        calc sw * cexp (Complex.log (1 - z / w) / 2) * (sw * cexp (Complex.log (1 - z / w) / 2))
            = (sw * sw) * (cexp (Complex.log (1 - z / w) / 2) *
                cexp (Complex.log (1 - z / w) / 2)) := by ring
          _ = (-w) * (1 - z / w) := by rw [hsw2, h1]
          _ = z - w := by field_simp [hw0]; ring
      let R := min R₀ Rw
      have hR : 1 < R := lt_min hR₀ hRw_gt
      refine ⟨R, hR, fun z ↦ u z * G₁ z, fun z ↦ u z * G₂ z,
        (hu_diff.mono (ball_subset_ball (min_le_right ..))).mul
          (hG₁.mono (ball_subset_ball (min_le_left ..))),
        (hu_diff.mono (ball_subset_ball (min_le_right ..))).mul
          (hG₂.mono (ball_subset_ball (min_le_left ..))), ?_, ?_⟩
      · intro z hz
        have hz₀ : z ∈ ball (0 : ℂ) R₀ := ball_subset_ball (min_le_left ..) hz
        have hzw : z ∈ ball (0 : ℂ) Rw := ball_subset_ball (min_le_right ..) hz
        calc (u z * G₁ z) * (u z * G₂ z) = (u z * u z) * (G₁ z * G₂ z) := by ring
          _ = (z - w) * (tail.map (fun v ↦ z - v)).prod := by rw [huu z hzw, hGmul z hz₀]
          _ = ((w :: tail).map (fun v ↦ z - v)).prod := by simp
      · intro z hz
        have hzw : z ∈ ball (0 : ℂ) Rw := mem_ball_zero_iff.mpr (by
          rw [mem_sphere_zero_iff_norm.mp hz]; exact hRw_gt)
        have hu_sq : ‖u z‖ ^ 2 = ‖z - w‖ := by rw [sq, ← norm_mul, huu z hzw]
        obtain ⟨hG1n, hG2n⟩ := hGnorm z hz
        simp only [List.map_cons, List.prod_cons, norm_mul, mul_pow, hu_sq, hG1n, hG2n, and_self]

/-- **Polynomial $H^2 \times H^2$ factorization**: any polynomial `evalPoly s c` with no zeros
on `sphere 0 1` factors as `F₁ * F₂` holomorphic on `ball 0 R` (`1 < R`) with
`‖F₁ z‖ ^ 2 = ‖F₂ z‖ ^ 2 = ‖evalPoly s c z‖` for all `z ∈ sphere 0 1`. -/
theorem exists_poly_factorization (s : Finset ℕ) (c : ℕ → ℂ)
    (hnz : ∀ z ∈ sphere (0 : ℂ) 1, evalPoly s c z ≠ 0) :
    ∃ R : ℝ, 1 < R ∧ ∃ F₁ F₂ : ℂ → ℂ,
      DifferentiableOn ℂ F₁ (ball (0 : ℂ) R) ∧
      DifferentiableOn ℂ F₂ (ball (0 : ℂ) R) ∧
      (∀ z ∈ ball (0 : ℂ) R, F₁ z * F₂ z = evalPoly s c z) ∧
      (∀ z ∈ sphere (0 : ℂ) 1,
        ‖F₁ z‖ ^ 2 = ‖evalPoly s c z‖ ∧ ‖F₂ z‖ ^ 2 = ‖evalPoly s c z‖) := by
  let P : ℂ[X] := ∑ k ∈ s, Polynomial.C (c k) * Polynomial.X ^ k
  have hP_eval : ∀ z : ℂ, P.eval z = evalPoly s c z := fun z ↦ by
    simp only [P, evalPoly_def]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp [Polynomial.evalRingHom]
  have hP_ne : P ≠ 0 := by
    intro h0
    have h1 := hnz 1 (by simp)
    rw [← hP_eval 1, h0, Polynomial.eval_zero] at h1
    exact h1 rfl
  have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  let L : List ℂ := P.roots.toList
  have hL_ne : ∀ w ∈ L, ‖w‖ ≠ 1 := by
    intro w hw h1
    have hmem : w ∈ P.roots := Multiset.mem_toList.mp hw
    have hroot : P.eval w = 0 := (Polynomial.mem_roots hP_ne).mp hmem
    exact hnz w (mem_sphere_zero_iff_norm.mpr h1) (by rw [← hP_eval, hroot])
  obtain ⟨R, hR, G₁, G₂, hG₁, hG₂, hGmul, hGnorm⟩ := exists_list_linear_factorization L hL_ne
  have hL_prod : ∀ z : ℂ, (L.map (fun w ↦ z - w)).prod =
      (P.roots.map (fun w ↦ z - w)).prod := fun z ↦ by
    have hcoe : (L : Multiset ℂ) = P.roots := Multiset.coe_toList P.roots
    rw [← Multiset.prod_coe, ← Multiset.map_coe, hcoe]
  let s₀ : ℂ := cexp (Complex.log P.leadingCoeff / 2)
  have hs₀2 : s₀ * s₀ = P.leadingCoeff := by
    dsimp only [s₀]; rw [← Complex.exp_add, add_halves, Complex.exp_log hlc_ne]
  have hs₀_sq : ‖s₀‖ ^ 2 = ‖P.leadingCoeff‖ := by rw [sq, ← norm_mul, hs₀2]
  have hsplit : ∀ z : ℂ, evalPoly s c z =
      P.leadingCoeff * (L.map (fun w ↦ z - w)).prod := fun z ↦ by
    rw [← hP_eval z, hL_prod z]
    exact (IsAlgClosed.splits P).eval_eq_prod_roots z
  refine ⟨R, hR, fun z ↦ s₀ * G₁ z, fun z ↦ s₀ * G₂ z,
    (differentiableOn_const s₀).mul hG₁, (differentiableOn_const s₀).mul hG₂, ?_, ?_⟩
  · intro z hz
    calc (s₀ * G₁ z) * (s₀ * G₂ z) = (s₀ * s₀) * (G₁ z * G₂ z) := by ring
      _ = P.leadingCoeff * (L.map (fun w ↦ z - w)).prod := by rw [hs₀2, hGmul z hz]
      _ = evalPoly s c z := (hsplit z).symm
  · intro z hz
    obtain ⟨h1, h2⟩ := hGnorm z hz
    rw [hsplit z, norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, hs₀_sq, h1, h2]
    exact ⟨rfl, rfl⟩

/-- Any nonzero polynomial `evalPoly s c` has dilated polynomials `z ↦ evalPoly s c (r * z)`
nonvanishing on `sphere 0 1` for all `r` in a left neighborhood of `1`. -/
lemma eventually_dilated_evalPoly_ne_zero (s : Finset ℕ) (c : ℕ → ℂ)
    (hne : ∃ z : ℂ, evalPoly s c z ≠ 0) :
    ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), ∀ z ∈ sphere (0 : ℂ) 1,
      evalPoly s c ((r : ℂ) * z) ≠ 0 := by
  let P : ℂ[X] := ∑ k ∈ s, Polynomial.C (c k) * Polynomial.X ^ k
  have hP_eval : ∀ z : ℂ, P.eval z = evalPoly s c z := fun z ↦ by
    simp only [P, evalPoly_def]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp [Polynomial.evalRingHom]
  have hP_ne : P ≠ 0 := by
    intro h0
    obtain ⟨z, hz⟩ := hne
    rw [← hP_eval z, h0, Polynomial.eval_zero] at hz
    exact hz rfl
  let S : Finset ℝ := (P.roots.toFinset.image (fun w : ℂ ↦ ‖w‖)).filter (fun t : ℝ ↦ t < 1)
  let r₀ : ℝ := if hS : S.Nonempty then S.max' hS else 0
  have hr₀_lt : r₀ < 1 := by
    dsimp only [r₀]
    split_ifs with hS
    · exact (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    · norm_num
  filter_upwards [Ioo_mem_nhdsLT hr₀_lt] with r hr z hz hzero
  have hmem : (r : ℂ) * z ∈ P.roots :=
    (Polynomial.mem_roots hP_ne).mpr (show P.eval _ = 0 by rwa [hP_eval])
  have hr_pos : 0 < r := by
    have hr₀_nn : 0 ≤ r₀ := by
      dsimp only [r₀]
      split_ifs with hS
      · obtain ⟨w, _, hw⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.max'_mem S hS)).1
        rw [← hw]; exact norm_nonneg w
      · exact le_rfl
    linarith [hr.1]
  have hnorm_eq : ‖(r : ℂ) * z‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      mem_sphere_zero_iff_norm.mp hz, mul_one]
  have hr_mem_S : r ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(r : ℂ) * z, ?_, hnorm_eq⟩, hr.2⟩
    exact Multiset.mem_toFinset.mpr hmem
  have hle : r ≤ r₀ := by
    have hS : S.Nonempty := ⟨r, hr_mem_S⟩
    simpa only [r₀, hS, ↓reduceDIte] using Finset.le_max' S r hr_mem_S
  linarith [hr.1]

/-- Every analytic polynomial `evalPoly s c` is entire (`Differentiable ℂ`). -/
lemma differentiable_evalPoly (s : Finset ℕ) (c : ℕ → ℂ) : Differentiable ℂ (evalPoly s c) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · have h0 : evalPoly ∅ c = fun _ : ℂ ↦ (0 : ℂ) := by ext z; exact evalPoly_empty c z
    rw [h0]; exact differentiable_const (0 : ℂ)
  · intro a t ha ih
    have heq : evalPoly (insert a t) c = fun z ↦ c a * z ^ a + evalPoly t c z := by
      ext z; simp only [evalPoly_def, Finset.sum_insert ha]
    rw [heq]
    exact ((differentiable_const (c a)).mul (differentiable_id.pow a)).add ih

/-! ### Part 2: Carleson & Wolff $L^1$ bounds -/

/-- Real-valued constant in the holomorphic Carleson $L^2$ embedding. -/
def carlesonConstReal : ℝ := carlesonL2Const.toReal

@[simp]
lemma carlesonConstReal_nonneg : 0 ≤ carlesonConstReal := ENNReal.toReal_nonneg

/-- Bochner-integral form of `carleson_L2_embedding` for a continuous nonnegative weight `v`. -/
theorem carleson_L2_integral {A : ℝ≥0} {v : ℂ → ℝ} (hv_cont : ContinuousOn v (closedBall (0 : ℂ) 1))
    (hv_nn : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ v z)
    (hv_carl : IsDiscCarlesonWith A
      ((ball (0 : ℂ) 1).indicator (fun z ↦ ENNReal.ofReal (v z))))
    {R : ℝ} (hR : 1 < R) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball (0 : ℂ) R)) :
    ∫ z in ball (0 : ℂ) 1, ‖F z‖ ^ 2 * v z ≤
      (A : ℝ) * carlesonConstReal *
        ∫ t : UnitAddCircle, ‖F (AddCircle.toCircle t : ℂ)‖ ^ 2 ∂μT := by
  let w : ℂ → ℝ≥0∞ := (ball (0 : ℂ) 1).indicator (fun z ↦ ENNReal.ofReal (v z))
  have hw_meas : Measurable w := by
    refine measurable_of_isOpen fun U hU ↦ ?_
    have hv_cont_b : ContinuousOn (fun z ↦ ENNReal.ofReal (v z)) (ball (0 : ℂ) 1) :=
      ENNReal.continuous_ofReal.comp_continuousOn (hv_cont.mono ball_subset_closedBall)
    by_cases h0 : (0 : ℝ≥0∞) ∈ U
    · have hpre : w ⁻¹' U = (ball (0 : ℂ) 1 ∩ (fun z ↦ ENNReal.ofReal (v z)) ⁻¹' U) ∪
          (ball (0 : ℂ) 1)ᶜ := by
        ext z; by_cases hz : z ∈ ball (0 : ℂ) 1 <;> simp [w, hz, h0]
      rw [hpre]
      exact (hv_cont_b.isOpen_inter_preimage isOpen_ball hU).measurableSet.union
        isOpen_ball.measurableSet.compl
    · have hpre : w ⁻¹' U = ball (0 : ℂ) 1 ∩ (fun z ↦ ENNReal.ofReal (v z)) ⁻¹' U := by
        ext z; by_cases hz : z ∈ ball (0 : ℂ) 1 <;> simp [w, hz, h0]
      rw [hpre]
      exact (hv_cont_b.isOpen_inter_preimage isOpen_ball hU).measurableSet
  have hemb := carleson_L2_embedding hw_meas hv_carl hR hF
  have hF_cl : ContinuousOn F (closedBall (0 : ℂ) 1) :=
    hF.continuousOn.mono (closedBall_subset_ball hR)
  have hint_lhs : IntegrableOn (fun z : ℂ ↦ ‖F z‖ ^ 2 * v z) (ball (0 : ℂ) 1) :=
    (((hF_cl.norm.pow 2).mul hv_cont).integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hnn_lhs : ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) 1)), 0 ≤ ‖F z‖ ^ 2 * v z :=
    ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ mul_nonneg (sq_nonneg _) (hv_nn z hz)
  have hcont_rhs : Continuous fun t : UnitAddCircle ↦ ‖F (AddCircle.toCircle t : ℂ)‖ ^ 2 :=
    (hF_cl.comp_continuous (continuous_subtype_val.comp AddCircle.continuous_toCircle) fun t ↦ by
      rw [mem_closedBall_zero_iff]
      exact (Circle.norm_coe (AddCircle.toCircle t)).le).norm.pow 2
  have hint_rhs : Integrable (fun t : UnitAddCircle ↦ ‖F (AddCircle.toCircle t : ℂ)‖ ^ 2) μT :=
    hcont_rhs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlhs_eq : ENNReal.ofReal (∫ z in ball (0 : ℂ) 1, ‖F z‖ ^ 2 * v z) =
      ∫⁻ z in ball (0 : ℂ) 1, ‖F z‖ₑ ^ 2 * w z := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_lhs hnn_lhs]
    refine setLIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
    simp only [w, indicator_of_mem hz]
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  set IT : ℝ := ∫ t : UnitAddCircle, ‖F (AddCircle.toCircle t : ℂ)‖ ^ 2 ∂μT
  set JT : ℝ≥0∞ := ∫⁻ t : UnitAddCircle, ‖F (AddCircle.toCircle t : ℂ)‖ₑ ^ 2 ∂μT
  have hIT_eq : ENNReal.ofReal IT = JT := by
    rw [show IT = ∫ t : UnitAddCircle, ‖F (AddCircle.toCircle t : ℂ)‖ ^ 2 ∂μT from rfl,
      ofReal_integral_eq_lintegral_ofReal hint_rhs (.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun t ↦ by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hrhs_eq : ENNReal.ofReal ((A : ℝ) * carlesonConstReal * IT) =
      (A : ℝ≥0∞) * carlesonL2Const * JT := by
    rw [ENNReal.ofReal_mul (mul_nonneg (NNReal.coe_nonneg A) carlesonConstReal_nonneg),
      ENNReal.ofReal_mul (NNReal.coe_nonneg A), ENNReal.ofReal_coe_nnreal,
      show ENNReal.ofReal carlesonConstReal = carlesonL2Const from
        ENNReal.ofReal_toReal carlesonL2Const_ne_top, hIT_eq]
  have hnn_rhs : 0 ≤ (A : ℝ) * carlesonConstReal * IT :=
    mul_nonneg (mul_nonneg A.2 carlesonConstReal_nonneg)
      (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [← ENNReal.ofReal_le_ofReal_iff hnn_rhs, hlhs_eq, hrhs_eq]
  exact hemb

/-- **Direct Carleson $L^1$ polynomial bound**: if `μ` is continuous on `closedBall 0 1` and
`‖μ z‖` is a disc Carleson weight with constant `B`, then for every analytic polynomial `P`,
`‖∫_{B(0,1)} μ P‖ ≤ B * carlesonConstReal * ∫_𝕋 ‖P‖`. -/
theorem carleson_poly_L1_bound {B : ℝ≥0} {μ : ℂ → ℂ}
    (hμ_cont : ContinuousOn μ (closedBall (0 : ℂ) 1))
    (hμ_carl : IsDiscCarlesonWith B
      ((ball (0 : ℂ) 1).indicator (fun z ↦ ENNReal.ofReal ‖μ z‖)))
    (s : Finset ℕ) (c : ℕ → ℂ) :
    ‖∫ z in ball (0 : ℂ) 1, μ z * evalPoly s c z‖ ≤
      (B : ℝ) * carlesonConstReal *
        ∫ t : UnitAddCircle, ‖evalPoly s c (AddCircle.toCircle t : ℂ)‖ ∂μT := by
  by_cases hzero : ∀ z : ℂ, evalPoly s c z = 0
  · simp [hzero]
  · push Not at hzero
    -- First prove the bound for dilated polynomials `P_r(z) = evalPoly s c (r * z)` with no
    -- zeros on `sphere 0 1`.
    have hdil : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
        ‖∫ z in ball (0 : ℂ) 1, μ z * evalPoly s c ((r : ℂ) * z)‖ ≤
          (B : ℝ) * carlesonConstReal *
            ∫ t : UnitAddCircle, ‖evalPoly s c ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖ ∂μT := by
      filter_upwards [eventually_dilated_evalPoly_ne_zero s c hzero] with r hr_nz
      let c_r : ℕ → ℂ := fun k ↦ c k * (r : ℂ) ^ k
      have hPr_eq : ∀ z : ℂ, evalPoly s c_r z = evalPoly s c ((r : ℂ) * z) := fun z ↦ by
        simp only [evalPoly_def, c_r, mul_pow]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hnz_r : ∀ z ∈ sphere (0 : ℂ) 1, evalPoly s c_r z ≠ 0 := fun z hz ↦ by
        rw [hPr_eq z]; exact hr_nz z hz
      obtain ⟨R, hR, F₁, F₂, hF₁, hF₂, hFmul, hFnorm⟩ := exists_poly_factorization s c_r hnz_r
      have hF₁_cl : ContinuousOn F₁ (closedBall (0 : ℂ) 1) :=
        hF₁.continuousOn.mono (closedBall_subset_ball hR)
      have hF₂_cl : ContinuousOn F₂ (closedBall (0 : ℂ) 1) :=
        hF₂.continuousOn.mono (closedBall_subset_ball hR)
      have hint_maj : IntegrableOn (fun z : ℂ ↦ (‖F₁ z‖ ^ 2 * ‖μ z‖ + ‖F₂ z‖ ^ 2 * ‖μ z‖) / 2)
          (ball (0 : ℂ) 1) :=
        ((((hF₁_cl.norm.pow 2).mul hμ_cont.norm).add
          ((hF₂_cl.norm.pow 2).mul hμ_cont.norm)).div_const 2 |>.integrableOn_compact
            (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
      have h1 : ‖∫ z in ball (0 : ℂ) 1, μ z * evalPoly s c ((r : ℂ) * z)‖ ≤
          ∫ z in ball (0 : ℂ) 1, (‖F₁ z‖ ^ 2 * ‖μ z‖ + ‖F₂ z‖ ^ 2 * ‖μ z‖) / 2 := by
        refine norm_integral_le_of_norm_le hint_maj
          (ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ ?_)
        rw [← hPr_eq z, ← hFmul z (ball_subset_ball hR.le hz), norm_mul, norm_mul]
        nlinarith [sq_nonneg (‖F₁ z‖ - ‖F₂ z‖), norm_nonneg (μ z)]
      have hint₁ : IntegrableOn (fun z : ℂ ↦ ‖F₁ z‖ ^ 2 * ‖μ z‖) (ball (0 : ℂ) 1) :=
        (((hF₁_cl.norm.pow 2).mul hμ_cont.norm).integrableOn_compact
          (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
      have hint₂ : IntegrableOn (fun z : ℂ ↦ ‖F₂ z‖ ^ 2 * ‖μ z‖) (ball (0 : ℂ) 1) :=
        (((hF₂_cl.norm.pow 2).mul hμ_cont.norm).integrableOn_compact
          (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
      have hcarl₁ := carleson_L2_integral hμ_cont.norm (fun _ _ ↦ norm_nonneg _) hμ_carl hR hF₁
      have hcarl₂ := carleson_L2_integral hμ_cont.norm (fun _ _ ↦ norm_nonneg _) hμ_carl hR hF₂
      have hT₁ : ∫ t : UnitAddCircle, ‖F₁ (AddCircle.toCircle t : ℂ)‖ ^ 2 ∂μT =
          ∫ t : UnitAddCircle, ‖evalPoly s c ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖ ∂μT :=
        integral_congr_ae (.of_forall fun t ↦ by
          set ζ : ℂ := (AddCircle.toCircle t : ℂ)
          have hζ : ζ ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _)
          dsimp only
          rw [← hPr_eq ζ, (hFnorm ζ hζ).1])
      have hT₂ : ∫ t : UnitAddCircle, ‖F₂ (AddCircle.toCircle t : ℂ)‖ ^ 2 ∂μT =
          ∫ t : UnitAddCircle, ‖evalPoly s c ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖ ∂μT :=
        integral_congr_ae (.of_forall fun t ↦ by
          set ζ : ℂ := (AddCircle.toCircle t : ℂ)
          have hζ : ζ ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _)
          dsimp only
          rw [← hPr_eq ζ, (hFnorm ζ hζ).2])
      rw [hT₁] at hcarl₁; rw [hT₂] at hcarl₂
      have hsplit : (∫ z in ball (0 : ℂ) 1, (‖F₁ z‖ ^ 2 * ‖μ z‖ + ‖F₂ z‖ ^ 2 * ‖μ z‖) / 2) =
          ((∫ z in ball (0 : ℂ) 1, ‖F₁ z‖ ^ 2 * ‖μ z‖) +
            (∫ z in ball (0 : ℂ) 1, ‖F₂ z‖ ^ 2 * ‖μ z‖)) / 2 := by
        rw [integral_div, integral_add hint₁ hint₂]
      linarith
    -- Pass to the limit `r → 1⁻` using dominated convergence on `ball 0 1` and `UnitAddCircle`.
    have hP_cont : Continuous (evalPoly s c) := (differentiable_evalPoly s c).continuous
    obtain ⟨MP, hMP⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hP_cont.continuousOn
    obtain ⟨Mμ, hMμ⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hμ_cont
    have hlhs_lim : Tendsto (fun r : ℝ ↦
        ‖∫ z in ball (0 : ℂ) 1, μ z * evalPoly s c ((r : ℂ) * z)‖)
        (𝓝[<] (1 : ℝ)) (𝓝 ‖∫ z in ball (0 : ℂ) 1, μ z * evalPoly s c z‖) := by
      refine Tendsto.norm (tendsto_integral_filter_of_dominated_convergence
        (bound := fun _ ↦ max Mμ 0 * max MP 0) ?_ ?_ ?_ ?_)
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r _
        exact ((hμ_cont.mono ball_subset_closedBall).mul
          (hP_cont.continuousOn.comp (continuousOn_const.mul continuousOn_id)
            (mapsTo_univ _ _))).aestronglyMeasurable measurableSet_ball
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        refine ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ ?_
        have hrz : (r : ℂ) * z ∈ closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hr.1.le]
          nlinarith [hr.2, mem_ball_zero_iff.mp hz, norm_nonneg z]
        rw [norm_mul]
        exact mul_le_mul ((hMμ z (ball_subset_closedBall hz)).trans (le_max_left _ _))
          ((hMP _ hrz).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
      · exact integrableOn_const (measure_ball_lt_top (x := (0 : ℂ)) (r := 1)).ne
      · refine ae_restrict_of_forall_mem measurableSet_ball fun z _ ↦ ?_
        have h1 : Tendsto (fun r : ℝ ↦ (r : ℂ) * z) (𝓝[<] (1 : ℝ)) (𝓝 z) := by
          simpa using ((Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
            nhdsWithin_le_nhds).mul_const z
        exact tendsto_const_nhds.mul ((hP_cont.tendsto z).comp h1)
    have hrhs_lim : Tendsto (fun r : ℝ ↦ (B : ℝ) * carlesonConstReal *
        ∫ t : UnitAddCircle, ‖evalPoly s c ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖ ∂μT)
        (𝓝[<] (1 : ℝ)) (𝓝 ((B : ℝ) * carlesonConstReal *
          ∫ t : UnitAddCircle, ‖evalPoly s c (AddCircle.toCircle t : ℂ)‖ ∂μT)) := by
      refine tendsto_const_nhds.mul (tendsto_integral_filter_of_dominated_convergence
        (bound := fun _ ↦ max MP 0) ?_ ?_ (integrable_const _) ?_)
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r _
        exact (hP_cont.comp (continuous_const.mul
          (continuous_subtype_val.comp AddCircle.continuous_toCircle))).norm.aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        refine .of_forall fun t ↦ ?_
        have hrt : (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hr.1.le, Circle.norm_coe, mul_one]; exact hr.2.le
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (hMP _ hrt).trans (le_max_left _ _)
      · refine .of_forall fun t ↦ ?_
        have h1 : Tendsto (fun r : ℝ ↦ (r : ℂ) * (AddCircle.toCircle t : ℂ))
            (𝓝[<] (1 : ℝ)) (𝓝 (AddCircle.toCircle t : ℂ)) := by
          simpa using ((Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
            nhdsWithin_le_nhds).mul_const (AddCircle.toCircle t : ℂ)
        exact ((hP_cont.tendsto _).comp h1).norm
    exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hdil

/-- **Singularity-free Wolff $L^1$ polynomial bound**: given `μ` of class `C¹` on `ball 0 R`
(`1 < R`) such that `(1 - ‖z‖ ^ 2) * ‖μ z‖ ^ 2` is Carleson with constant `A₁` and
`(1 - ‖z‖ ^ 2) * ‖∂μ z‖` is Carleson with constant `A₂`, for every analytic polynomial `P`:
`‖∫_{B(0,1)} μ P‖ ≤ (2 * π + (2 * A₁ + A₂) * carlesonConstReal) * ∫_𝕋 ‖P‖`. -/
theorem wolff_poly_L1_bound {R : ℝ} (hR : 1 < R) {A₁ A₂ : ℝ≥0} {μ : ℂ → ℂ}
    (hμ : ContDiffOn ℝ 1 μ (ball (0 : ℂ) R))
    (hA₁ : IsDiscCarlesonWith A₁
      ((ball (0 : ℂ) 1).indicator (fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) * ‖μ z‖ ^ 2))))
    (hA₂ : IsDiscCarlesonWith A₂
      ((ball (0 : ℂ) 1).indicator
        (fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) * ‖TauCeti.wirtingerDeriv μ z 1‖))))
    (s : Finset ℕ) (c : ℕ → ℂ) :
    ‖∫ z in ball (0 : ℂ) 1, μ z * evalPoly s c z‖ ≤
      (2 * Real.pi + (2 * (A₁ : ℝ) + (A₂ : ℝ)) * carlesonConstReal) *
        ∫ t : UnitAddCircle, ‖evalPoly s c (AddCircle.toCircle t : ℂ)‖ ∂μT := by
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) R := closedBall_subset_ball hR
  have hμ_cont : ContinuousOn μ (closedBall (0 : ℂ) 1) := hμ.continuousOn.mono hsub
  have hdμ_cont : ContinuousOn (fun z ↦ TauCeti.wirtingerDeriv μ z 1) (closedBall (0 : ℂ) 1) := by
    have hfd : ContinuousOn (fderiv ℝ μ) (closedBall (0 : ℂ) 1) :=
      (hμ.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hsub
    have h1 : ContinuousOn (fun z ↦ fderiv ℝ μ z 1) (closedBall (0 : ℂ) 1) :=
      hfd.clm_apply continuousOn_const
    have hI : ContinuousOn (fun z ↦ fderiv ℝ μ z Complex.I) (closedBall (0 : ℂ) 1) :=
      hfd.clm_apply continuousOn_const
    have heq : EqOn (fun z ↦ TauCeti.wirtingerDeriv μ z 1)
        (fun z ↦ ((1 / 2 : ℝ) : ℂ) * (fderiv ℝ μ z 1 - Complex.I * fderiv ℝ μ z Complex.I))
        (closedBall (0 : ℂ) 1) := fun z _ ↦ by
      simp only [TauCeti.wirtingerDeriv_apply, smul_eq_mul, mul_one]
      push_cast; ring
    exact ((continuousOn_const.mul (h1.sub (continuousOn_const.mul hI))).congr heq)
  by_cases hzero : ∀ z : ℂ, evalPoly s c z = 0
  · simp [hzero]
  · push Not at hzero
    have hw₁_cont : ContinuousOn (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * ‖μ z‖ ^ 2) (closedBall (0 : ℂ) 1) :=
      (continuousOn_const.sub (continuous_norm.pow 2).continuousOn).mul (hμ_cont.norm.pow 2)
    have hw₂_cont : ContinuousOn (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * ‖TauCeti.wirtingerDeriv μ z 1‖)
        (closedBall (0 : ℂ) 1) :=
      (continuousOn_const.sub (continuous_norm.pow 2).continuousOn).mul hdμ_cont.norm
    have h1z_nn : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ 1 - ‖z‖ ^ 2 := fun z hz ↦ by
      have := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]
    have hdil : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
        ‖∫ z in ball (0 : ℂ) 1, μ z * evalPoly s c ((r : ℂ) * z)‖ ≤
          (2 * Real.pi + (2 * (A₁ : ℝ) + (A₂ : ℝ)) * carlesonConstReal) *
            ∫ t : UnitAddCircle, ‖evalPoly s c ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖ ∂μT := by
      filter_upwards [eventually_dilated_evalPoly_ne_zero s c hzero] with r hr_nz
      let c_r : ℕ → ℂ := fun k ↦ c k * (r : ℂ) ^ k
      let Pr : ℂ → ℂ := evalPoly s c_r
      have hPr_eq : ∀ z : ℂ, Pr z = evalPoly s c ((r : ℂ) * z) := fun z ↦ by
        simp only [Pr, evalPoly_def, c_r, mul_pow]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hnz_r : ∀ z ∈ sphere (0 : ℂ) 1, Pr z ≠ 0 := fun z hz ↦ by
        rw [hPr_eq z]; exact hr_nz z hz
      obtain ⟨RF, hRF, F₁, F₂, hF₁, hF₂, hFmul, hFnorm⟩ := exists_poly_factorization s c_r hnz_r
      have hPr_holo : Differentiable ℂ Pr := differentiable_evalPoly s c_r
      have hPr_c1 : ContDiffOn ℝ 1 Pr (ball (0 : ℂ) R) :=
        ((hPr_holo.contDiff (n := 1)).restrict_scalars ℝ).contDiffOn
      -- Apply `green_ball_wirtinger` to `H(z) = (1 - z * conj z) * z * μ z * Pr z` (vanishes on 𝕋).
      let H : ℂ → ℂ := fun z ↦ ((1 - z * conj z) * z) * (μ z * Pr z)
      have h1z_c1 : ContDiffOn ℝ 1 (fun z : ℂ ↦ (1 - z * conj z) * z) (ball (0 : ℂ) R) :=
        ((contDiffOn_const.sub (contDiffOn_id.mul Complex.conjCLE.contDiff.contDiffOn)).mul
          contDiffOn_id)
      have hH_c1 : ContDiffOn ℝ 1 H (ball (0 : ℂ) R) := h1z_c1.mul (hμ.mul hPr_c1)
      have hgreen := green_ball_wirtinger hR hH_c1
      have hbd0 : ∫ θ in (0 : ℝ)..2 * Real.pi,
          conj (deriv (circleMap 0 1) θ) * H (circleMap 0 1 θ) = 0 := by
        have h0 : ∀ θ : ℝ, conj (deriv (circleMap 0 1) θ) * H (circleMap 0 1 θ) = 0 := fun θ ↦ by
          have hz1 : ‖circleMap 0 1 θ‖ = 1 := by simp
          have hzz : circleMap 0 1 θ * conj (circleMap 0 1 θ) = 1 := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1]; norm_num
          simp [H, hzz]
        rw [intervalIntegral.integral_congr fun θ _ ↦ h0 θ, intervalIntegral.integral_zero]
      rw [hbd0] at hgreen
      have hgreen0 : ∫ z in ball (0 : ℂ) 1, TauCeti.wirtingerDeriv H z 1 = 0 :=
        (mul_eq_zero.mp hgreen.symm).resolve_left
          (neg_ne_zero.mpr (mul_ne_zero two_ne_zero I_ne_zero))
      -- Compute `∂H(z)` pointwise on `ball 0 1`.
      have hdzH : ∀ z ∈ ball (0 : ℂ) 1,
          TauCeti.wirtingerDeriv H z 1 =
            (((1 - 2 * ‖z‖ ^ 2 : ℝ) : ℂ)) * μ z * Pr z +
              (((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) * z * TauCeti.wirtingerDeriv μ z 1 * Pr z +
              (((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) * z * μ z * deriv Pr z := by
        intro z hz
        have hzR : z ∈ ball (0 : ℂ) R := ball_subset_ball hR.le hz
        have h1z_d : DifferentiableAt ℝ (fun w : ℂ ↦ (1 - w * conj w) * w) z :=
          ((h1z_c1 z hzR).contDiffAt (isOpen_ball.mem_nhds hzR)).differentiableAt one_ne_zero
        have hμ_d : DifferentiableAt ℝ μ z :=
          ((hμ z hzR).contDiffAt (isOpen_ball.mem_nhds hzR)).differentiableAt one_ne_zero
        have hPr_d : DifferentiableAt ℝ Pr z := (hPr_holo z).restrictScalars ℝ
        have hd1z : TauCeti.wirtingerDeriv (fun w : ℂ ↦ (1 - w * conj w) * w) z 1 =
            (((1 - 2 * ‖z‖ ^ 2 : ℝ) : ℂ)) := by
          have hsub_d : DifferentiableAt ℝ (fun w : ℂ ↦ 1 - w * conj w) z :=
            (differentiableAt_const (1 : ℂ)).sub
              (differentiableAt_id.mul Complex.conjCLE.differentiableAt)
          rw [wirtingerDeriv_mul_one (u := fun w ↦ 1 - w * conj w) (v := fun w ↦ w)
              hsub_d differentiableAt_id,
            wirtingerDeriv_holo (g := fun w : ℂ ↦ w) (differentiableAt_id (x := z)), deriv_id'']
          have hsub_w := congrArg (fun L : ℂ →L[ℂ] ℂ ↦ L 1)
            (TauCeti.wirtingerDeriv_sub (differentiableAt_const (x := z) (1 : ℂ))
              (differentiableAt_id.mul Complex.conjCLE.differentiableAt))
          change (TauCeti.wirtingerDeriv ((fun _ : ℂ ↦ (1 : ℂ)) - id * ⇑Complex.conjCLE) z 1) * z +
              (1 - z * conj z) * 1 = _
          rw [hsub_w]
          change (TauCeti.wirtingerDeriv (fun _ : ℂ ↦ (1 : ℂ)) z 1 -
              TauCeti.wirtingerDeriv (fun w : ℂ ↦ w * conj w) z 1) * z + (1 - z * conj z) * 1 = _
          have hc0 : TauCeti.wirtingerDeriv (fun _ : ℂ ↦ (1 : ℂ)) z 1 = 0 := by simp
          rw [hc0, zero_sub, wirtingerDeriv_mul_one (u := fun w ↦ w) (v := fun w ↦ conj w)
            differentiableAt_id Complex.conjCLE.differentiableAt,
            wirtingerDeriv_holo (g := fun w : ℂ ↦ w) (differentiableAt_id (x := z)), deriv_id'',
            wirtingerDeriv_conj_holo (g := fun w : ℂ ↦ w) (differentiableAt_id (x := z))]
          have hzz : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast at hzz ⊢; linear_combination -2 * hzz
        have hzz : 1 - z * conj z = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        change TauCeti.wirtingerDeriv (fun w ↦ ((1 - w * conj w) * w) * (μ w * Pr w)) z 1 = _
        rw [wirtingerDeriv_mul_one (u := fun w ↦ (1 - w * conj w) * w) (v := fun w ↦ μ w * Pr w)
            h1z_d (hμ_d.mul hPr_d),
          wirtingerDeriv_mul_one (u := μ) (v := Pr) hμ_d hPr_d, hd1z,
          wirtingerDeriv_holo (hPr_holo z), hzz]
        ring
      -- Rewrite `μ * Pr = 2(1 - |z|²) μ Pr + (1 - |z|²) z ∂μ Pr + (1 - |z|²) z μ Pr' - ∂H`.
      let T : ℂ → ℂ := fun z ↦
        2 * (((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) * μ z * Pr z +
          (((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) * z * TauCeti.wirtingerDeriv μ z 1 * Pr z +
          (((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) * z * μ z * deriv Pr z
      have hT_cont : ContinuousOn T (closedBall (0 : ℂ) 1) := by
        have hc1 : ContinuousOn (fun z : ℂ ↦ ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) (closedBall (0 : ℂ) 1) :=
          Complex.continuous_ofReal.comp_continuousOn
            (continuousOn_const.sub (continuous_norm.pow 2).continuousOn)
        have hPr_c : ContinuousOn Pr (closedBall (0 : ℂ) 1) := hPr_holo.continuous.continuousOn
        have hPrd_c : ContinuousOn (deriv Pr) (closedBall (0 : ℂ) 1) :=
          (hPr_holo.deriv).continuous.continuousOn
        exact (((continuousOn_const.mul hc1).mul hμ_cont).mul hPr_c).add
          (((hc1.mul continuousOn_id).mul hdμ_cont).mul hPr_c) |>.add
          (((hc1.mul continuousOn_id).mul hμ_cont).mul hPrd_c)
      have hint_T : IntegrableOn T (ball (0 : ℂ) 1) :=
        (hT_cont.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
      have hint_H : IntegrableOn (fun z ↦ TauCeti.wirtingerDeriv H z 1) (ball (0 : ℂ) 1) := by
        have hfd : ContinuousOn (fderiv ℝ H) (closedBall (0 : ℂ) 1) :=
          (hH_c1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hsub
        have hH_c : ContinuousOn (fun z ↦ TauCeti.wirtingerDeriv H z 1) (closedBall (0 : ℂ) 1) := by
          have h1 : ContinuousOn (fun z ↦ fderiv ℝ H z 1) (closedBall (0 : ℂ) 1) :=
            hfd.clm_apply continuousOn_const
          have hI : ContinuousOn (fun z ↦ fderiv ℝ H z Complex.I) (closedBall (0 : ℂ) 1) :=
            hfd.clm_apply continuousOn_const
          have heq : EqOn (fun z ↦ TauCeti.wirtingerDeriv H z 1)
              (fun z ↦ ((1 / 2 : ℝ) : ℂ) * (fderiv ℝ H z 1 - Complex.I * fderiv ℝ H z Complex.I))
              (closedBall (0 : ℂ) 1) := fun z _ ↦ by
            simp only [TauCeti.wirtingerDeriv_apply, smul_eq_mul, mul_one]
            push_cast; ring
          exact (continuousOn_const.mul (h1.sub (continuousOn_const.mul hI))).congr heq
        exact (hH_c.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
      have heq_int : (∫ z in ball (0 : ℂ) 1, μ z * evalPoly s c ((r : ℂ) * z)) =
          ∫ z in ball (0 : ℂ) 1, T z := by
        have hpt : EqOn (fun z ↦ μ z * evalPoly s c ((r : ℂ) * z))
            (fun z ↦ T z - TauCeti.wirtingerDeriv H z 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
          dsimp only [T]; rw [← hPr_eq z, hdzH z hz]; push_cast; ring
        rw [setIntegral_congr_fun measurableSet_ball hpt, integral_sub hint_T hint_H,
          hgreen0, sub_zero]
      -- Majorize `‖T z‖` using AM–GM and the factorization `Pr = F₁ * F₂`.
      have hF₁_cl : ContinuousOn F₁ (closedBall (0 : ℂ) 1) :=
        hF₁.continuousOn.mono (closedBall_subset_ball hRF)
      have hF₂_cl : ContinuousOn F₂ (closedBall (0 : ℂ) 1) :=
        hF₂.continuousOn.mono (closedBall_subset_ball hRF)
      have hF₁d_cl : ContinuousOn (deriv F₁) (closedBall (0 : ℂ) 1) :=
        (hF₁.deriv isOpen_ball).continuousOn.mono (closedBall_subset_ball hRF)
      have hF₂d_cl : ContinuousOn (deriv F₂) (closedBall (0 : ℂ) 1) :=
        (hF₂.deriv isOpen_ball).continuousOn.mono (closedBall_subset_ball hRF)
      let g₁ : ℂ → ℝ := fun z ↦ ‖F₁ z‖ ^ 2 * ((1 - ‖z‖ ^ 2) * ‖μ z‖ ^ 2)
      let g₂ : ℂ → ℝ := fun z ↦ ‖F₂ z‖ ^ 2 * ((1 - ‖z‖ ^ 2) * ‖μ z‖ ^ 2)
      let g₃ : ℂ → ℝ := fun z ↦ ‖F₁ z‖ ^ 2 * ((1 - ‖z‖ ^ 2) * ‖TauCeti.wirtingerDeriv μ z 1‖)
      let g₄ : ℂ → ℝ := fun z ↦ ‖F₂ z‖ ^ 2 * ((1 - ‖z‖ ^ 2) * ‖TauCeti.wirtingerDeriv μ z 1‖)
      let g₅ : ℂ → ℝ := fun z ↦ ‖F₂ z‖ ^ 2
      let g₆ : ℂ → ℝ := fun z ↦ (1 - ‖z‖ ^ 2) * ‖deriv F₁ z‖ ^ 2
      let g₇ : ℂ → ℝ := fun z ↦ (1 - ‖z‖ ^ 2) * ‖deriv F₂ z‖ ^ 2
      let Maj : ℂ → ℝ := fun z ↦
        (3 / 2 : ℝ) * g₁ z + (1 / 2 : ℝ) * g₂ z + (1 / 2 : ℝ) * g₃ z + (1 / 2 : ℝ) * g₄ z +
          g₅ z + (1 / 2 : ℝ) * g₆ z + (1 / 2 : ℝ) * g₇ z
      have hint_g₁ : IntegrableOn g₁ (ball (0 : ℂ) 1) :=
        (((hF₁_cl.norm.pow 2).mul hw₁_cont).integrableOn_compact
          (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
      have hint_g₂ : IntegrableOn g₂ (ball (0 : ℂ) 1) :=
        (((hF₂_cl.norm.pow 2).mul hw₁_cont).integrableOn_compact
          (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
      have hint_g₃ : IntegrableOn g₃ (ball (0 : ℂ) 1) :=
        (((hF₁_cl.norm.pow 2).mul hw₂_cont).integrableOn_compact
          (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
      have hint_g₄ : IntegrableOn g₄ (ball (0 : ℂ) 1) :=
        (((hF₂_cl.norm.pow 2).mul hw₂_cont).integrableOn_compact
          (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
      have hint_g₅ : IntegrableOn g₅ (ball (0 : ℂ) 1) :=
        ((hF₂_cl.norm.pow 2).integrableOn_compact
          (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
      have hint_g₆ : IntegrableOn g₆ (ball (0 : ℂ) 1) :=
        (((continuousOn_const.sub (continuous_norm.pow 2).continuousOn).mul
          (hF₁d_cl.norm.pow 2)).integrableOn_compact
            (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
      have hint_g₇ : IntegrableOn g₇ (ball (0 : ℂ) 1) :=
        (((continuousOn_const.sub (continuous_norm.pow 2).continuousOn).mul
          (hF₂d_cl.norm.pow 2)).integrableOn_compact
            (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
      have hint_Maj : IntegrableOn Maj (ball (0 : ℂ) 1) :=
        ((((((hint_g₁.const_mul _).add (hint_g₂.const_mul _)).add (hint_g₃.const_mul _)).add
          (hint_g₄.const_mul _)).add hint_g₅).add (hint_g₆.const_mul _)).add (hint_g₇.const_mul _)
      have hMaj_pt : ∀ z ∈ ball (0 : ℂ) 1, ‖T z‖ ≤ Maj z := by
        intro z hz
        have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        have hzRF : z ∈ ball (0 : ℂ) RF := ball_subset_ball hRF.le hz
        have h1nn : 0 ≤ 1 - ‖z‖ ^ 2 := h1z_nn z hz
        have h1le : 1 - ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
        have hP_eq : Pr z = F₁ z * F₂ z := (hFmul z hzRF).symm
        have hPd_eq : deriv Pr z = deriv F₁ z * F₂ z + F₁ z * deriv F₂ z := by
          have hev : Pr =ᶠ[𝓝 z] fun w ↦ F₁ w * F₂ w := by
            filter_upwards [isOpen_ball.mem_nhds hzRF] with w hw; exact (hFmul w hw).symm
          rw [hev.deriv_eq]
          exact ((hF₁.differentiableAt (isOpen_ball.mem_nhds hzRF)).hasDerivAt.mul
            (hF₂.differentiableAt (isOpen_ball.mem_nhds hzRF)).hasDerivAt).deriv
        have ht1 : ‖2 * (((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) * μ z * Pr z‖ ≤ g₁ z + g₅ z := by
          rw [hP_eq, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
            Complex.norm_real, Real.norm_of_nonneg h1nn]
          dsimp only [g₁, g₅]
          nlinarith [sq_nonneg (‖μ z‖ * ‖F₁ z‖ - ‖F₂ z‖), sq_nonneg ‖F₂ z‖]
        have ht2 : ‖(((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) * z * TauCeti.wirtingerDeriv μ z 1 * Pr z‖ ≤
            (1 / 2 : ℝ) * g₃ z + (1 / 2 : ℝ) * g₄ z := by
          rw [hP_eq, norm_mul, norm_mul, norm_mul, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg h1nn]
          dsimp only [g₃, g₄]
          have hnn_d : 0 ≤ (1 - ‖z‖ ^ 2) * ‖TauCeti.wirtingerDeriv μ z 1‖ :=
            mul_nonneg h1nn (norm_nonneg _)
          have hnn_f : 0 ≤ ‖F₁ z‖ * ‖F₂ z‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
          have hstep1 : (1 - ‖z‖ ^ 2) * ‖z‖ * ‖TauCeti.wirtingerDeriv μ z 1‖ ≤
              (1 - ‖z‖ ^ 2) * ‖TauCeti.wirtingerDeriv μ z 1‖ := by
            have h1 : (1 - ‖z‖ ^ 2) * ‖z‖ ≤ 1 - ‖z‖ ^ 2 := by nlinarith
            exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          have hstep : (1 - ‖z‖ ^ 2) * ‖z‖ * ‖TauCeti.wirtingerDeriv μ z 1‖ *
              (‖F₁ z‖ * ‖F₂ z‖) ≤
              (1 - ‖z‖ ^ 2) * ‖TauCeti.wirtingerDeriv μ z 1‖ * (‖F₁ z‖ * ‖F₂ z‖) :=
            mul_le_mul_of_nonneg_right hstep1 hnn_f
          have hamgm : ‖F₁ z‖ * ‖F₂ z‖ ≤ (‖F₁ z‖ ^ 2 + ‖F₂ z‖ ^ 2) / 2 := by
            nlinarith [sq_nonneg (‖F₁ z‖ - ‖F₂ z‖)]
          have hstep2 : (1 - ‖z‖ ^ 2) * ‖TauCeti.wirtingerDeriv μ z 1‖ * (‖F₁ z‖ * ‖F₂ z‖) ≤
              (1 - ‖z‖ ^ 2) * ‖TauCeti.wirtingerDeriv μ z 1‖ * ((‖F₁ z‖ ^ 2 + ‖F₂ z‖ ^ 2) / 2) :=
            mul_le_mul_of_nonneg_left hamgm hnn_d
          linarith
        have ht3 : ‖(((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) * z * μ z * deriv Pr z‖ ≤
            (1 / 2 : ℝ) * g₁ z + (1 / 2 : ℝ) * g₂ z +
              (1 / 2 : ℝ) * g₆ z + (1 / 2 : ℝ) * g₇ z := by
          rw [hPd_eq, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1nn]
          have htri : ‖deriv F₁ z * F₂ z + F₁ z * deriv F₂ z‖ ≤
              ‖deriv F₁ z‖ * ‖F₂ z‖ + ‖F₁ z‖ * ‖deriv F₂ z‖ := by
            simpa [norm_mul] using norm_add_le (deriv F₁ z * F₂ z) (F₁ z * deriv F₂ z)
          have hstep : (1 - ‖z‖ ^ 2) * ‖z‖ * ‖μ z‖ * ‖deriv F₁ z * F₂ z + F₁ z * deriv F₂ z‖ ≤
              (1 - ‖z‖ ^ 2) * ‖μ z‖ * (‖deriv F₁ z‖ * ‖F₂ z‖ + ‖F₁ z‖ * ‖deriv F₂ z‖) := by
            have hnn := mul_nonneg h1nn (norm_nonneg (μ z))
            have h1 : (1 - ‖z‖ ^ 2) * ‖z‖ * ‖μ z‖ ≤ (1 - ‖z‖ ^ 2) * ‖μ z‖ := by nlinarith
            exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans
              (mul_le_mul_of_nonneg_left htri hnn)
          dsimp only [g₁, g₂, g₆, g₇]
          nlinarith [sq_nonneg (‖μ z‖ * ‖F₂ z‖ - ‖deriv F₁ z‖),
            sq_nonneg (‖μ z‖ * ‖F₁ z‖ - ‖deriv F₂ z‖)]
        dsimp only [T, Maj]
        refine (norm_add_le _ _).trans ?_
        refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
        linarith
      -- Integrate the majorant and apply `carleson_L2_integral`, `integral_norm_sq_le`, and
      -- `integral_one_sub_norm_sq_mul_deriv_sq_le`.
      rw [heq_int]
      have hnorm_le : ‖∫ z in ball (0 : ℂ) 1, T z‖ ≤ ∫ z in ball (0 : ℂ) 1, Maj z :=
        norm_integral_le_of_norm_le hint_Maj
          (ae_restrict_of_forall_mem measurableSet_ball hMaj_pt)
      have hMaj_int : ∫ z in ball (0 : ℂ) 1, Maj z =
          (3 / 2 : ℝ) * (∫ z in ball (0 : ℂ) 1, g₁ z) +
          (1 / 2 : ℝ) * (∫ z in ball (0 : ℂ) 1, g₂ z) +
          (1 / 2 : ℝ) * (∫ z in ball (0 : ℂ) 1, g₃ z) +
          (1 / 2 : ℝ) * (∫ z in ball (0 : ℂ) 1, g₄ z) +
          (∫ z in ball (0 : ℂ) 1, g₅ z) +
          (1 / 2 : ℝ) * (∫ z in ball (0 : ℂ) 1, g₆ z) +
          (1 / 2 : ℝ) * (∫ z in ball (0 : ℂ) 1, g₇ z) := by
        have h12 := integral_add (hint_g₁.const_mul (3 / 2 : ℝ)) (hint_g₂.const_mul (1 / 2 : ℝ))
        have h123 := integral_add ((hint_g₁.const_mul (3 / 2 : ℝ)).add
          (hint_g₂.const_mul (1 / 2 : ℝ))) (hint_g₃.const_mul (1 / 2 : ℝ))
        have h1234 := integral_add (((hint_g₁.const_mul (3 / 2 : ℝ)).add
          (hint_g₂.const_mul (1 / 2 : ℝ))).add (hint_g₃.const_mul (1 / 2 : ℝ)))
          (hint_g₄.const_mul (1 / 2 : ℝ))
        have h12345 := integral_add ((((hint_g₁.const_mul (3 / 2 : ℝ)).add
          (hint_g₂.const_mul (1 / 2 : ℝ))).add (hint_g₃.const_mul (1 / 2 : ℝ))).add
          (hint_g₄.const_mul (1 / 2 : ℝ))) hint_g₅
        have h123456 := integral_add (((((hint_g₁.const_mul (3 / 2 : ℝ)).add
          (hint_g₂.const_mul (1 / 2 : ℝ))).add (hint_g₃.const_mul (1 / 2 : ℝ))).add
          (hint_g₄.const_mul (1 / 2 : ℝ))).add hint_g₅) (hint_g₆.const_mul (1 / 2 : ℝ))
        have h1234567 := integral_add ((((((hint_g₁.const_mul (3 / 2 : ℝ)).add
          (hint_g₂.const_mul (1 / 2 : ℝ))).add (hint_g₃.const_mul (1 / 2 : ℝ))).add
          (hint_g₄.const_mul (1 / 2 : ℝ))).add hint_g₅).add (hint_g₆.const_mul (1 / 2 : ℝ)))
          (hint_g₇.const_mul (1 / 2 : ℝ))
        simp only [Pi.add_apply] at h123 h1234 h12345 h123456 h1234567
        dsimp only [Maj]
        rw [h1234567, h123456, h12345, h1234, h123, h12]
        simp only [integral_const_mul]
      set IPr : ℝ := ∫ t : UnitAddCircle, ‖evalPoly s c ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖ ∂μT
      have hT₁ : ∫ t : UnitAddCircle, ‖F₁ (AddCircle.toCircle t : ℂ)‖ ^ 2 ∂μT = IPr :=
        integral_congr_ae (.of_forall fun t ↦ by
          set ζ : ℂ := (AddCircle.toCircle t : ℂ)
          have hζ : ζ ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _)
          dsimp only
          rw [← hPr_eq ζ, (hFnorm ζ hζ).1])
      have hT₂ : ∫ t : UnitAddCircle, ‖F₂ (AddCircle.toCircle t : ℂ)‖ ^ 2 ∂μT = IPr :=
        integral_congr_ae (.of_forall fun t ↦ by
          set ζ : ℂ := (AddCircle.toCircle t : ℂ)
          have hζ : ζ ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _)
          dsimp only
          rw [← hPr_eq ζ, (hFnorm ζ hζ).2])
      have hb₁ : ∫ z in ball (0 : ℂ) 1, g₁ z ≤ (A₁ : ℝ) * carlesonConstReal * IPr := by
        rw [← hT₁]
        exact carleson_L2_integral hw₁_cont (fun z hz ↦ mul_nonneg (h1z_nn z hz) (sq_nonneg _))
          hA₁ hRF hF₁
      have hb₂ : ∫ z in ball (0 : ℂ) 1, g₂ z ≤ (A₁ : ℝ) * carlesonConstReal * IPr := by
        rw [← hT₂]
        exact carleson_L2_integral hw₁_cont (fun z hz ↦ mul_nonneg (h1z_nn z hz) (sq_nonneg _))
          hA₁ hRF hF₂
      have hb₃ : ∫ z in ball (0 : ℂ) 1, g₃ z ≤ (A₂ : ℝ) * carlesonConstReal * IPr := by
        rw [← hT₁]
        exact carleson_L2_integral hw₂_cont (fun z hz ↦ mul_nonneg (h1z_nn z hz) (norm_nonneg _))
          hA₂ hRF hF₁
      have hb₄ : ∫ z in ball (0 : ℂ) 1, g₄ z ≤ (A₂ : ℝ) * carlesonConstReal * IPr := by
        rw [← hT₂]
        exact carleson_L2_integral hw₂_cont (fun z hz ↦ mul_nonneg (h1z_nn z hz) (norm_nonneg _))
          hA₂ hRF hF₂
      have hb₅ : ∫ z in ball (0 : ℂ) 1, g₅ z ≤ Real.pi * IPr := by
        rw [← hT₂]; exact integral_norm_sq_le hRF hF₂
      have hb₆ : ∫ z in ball (0 : ℂ) 1, g₆ z ≤ Real.pi * IPr := by
        rw [← hT₁]; exact integral_one_sub_norm_sq_mul_deriv_sq_le hRF hF₁
      have hb₇ : ∫ z in ball (0 : ℂ) 1, g₇ z ≤ Real.pi * IPr := by
        rw [← hT₂]; exact integral_one_sub_norm_sq_mul_deriv_sq_le hRF hF₂
      linarith
    -- Pass to the limit `r → 1⁻` just as in `carleson_poly_L1_bound`.
    have hP_cont : Continuous (evalPoly s c) := (differentiable_evalPoly s c).continuous
    obtain ⟨MP, hMP⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hP_cont.continuousOn
    obtain ⟨Mμ, hMμ⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hμ_cont
    have hlhs_lim : Tendsto (fun r : ℝ ↦
        ‖∫ z in ball (0 : ℂ) 1, μ z * evalPoly s c ((r : ℂ) * z)‖)
        (𝓝[<] (1 : ℝ)) (𝓝 ‖∫ z in ball (0 : ℂ) 1, μ z * evalPoly s c z‖) := by
      refine Tendsto.norm (tendsto_integral_filter_of_dominated_convergence
        (bound := fun _ ↦ max Mμ 0 * max MP 0) ?_ ?_ ?_ ?_)
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r _
        exact ((hμ_cont.mono ball_subset_closedBall).mul
          (hP_cont.continuousOn.comp (continuousOn_const.mul continuousOn_id)
            (mapsTo_univ _ _))).aestronglyMeasurable measurableSet_ball
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        refine ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ ?_
        have hrz : (r : ℂ) * z ∈ closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hr.1.le]
          nlinarith [hr.2, mem_ball_zero_iff.mp hz, norm_nonneg z]
        rw [norm_mul]
        exact mul_le_mul ((hMμ z (ball_subset_closedBall hz)).trans (le_max_left _ _))
          ((hMP _ hrz).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
      · exact integrableOn_const (measure_ball_lt_top (x := (0 : ℂ)) (r := 1)).ne
      · refine ae_restrict_of_forall_mem measurableSet_ball fun z _ ↦ ?_
        have h1 : Tendsto (fun r : ℝ ↦ (r : ℂ) * z) (𝓝[<] (1 : ℝ)) (𝓝 z) := by
          simpa using ((Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
            nhdsWithin_le_nhds).mul_const z
        exact tendsto_const_nhds.mul ((hP_cont.tendsto z).comp h1)
    have hrhs_lim : Tendsto (fun r : ℝ ↦
        (2 * Real.pi + (2 * (A₁ : ℝ) + (A₂ : ℝ)) * carlesonConstReal) *
          ∫ t : UnitAddCircle, ‖evalPoly s c ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖ ∂μT)
        (𝓝[<] (1 : ℝ))
        (𝓝 ((2 * Real.pi + (2 * (A₁ : ℝ) + (A₂ : ℝ)) * carlesonConstReal) *
          ∫ t : UnitAddCircle, ‖evalPoly s c (AddCircle.toCircle t : ℂ)‖ ∂μT)) := by
      refine tendsto_const_nhds.mul (tendsto_integral_filter_of_dominated_convergence
        (bound := fun _ ↦ max MP 0) ?_ ?_ (integrable_const _) ?_)
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r _
        exact (hP_cont.comp (continuous_const.mul
          (continuous_subtype_val.comp AddCircle.continuous_toCircle))).norm.aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        refine .of_forall fun t ↦ ?_
        have hrt : (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hr.1.le, Circle.norm_coe, mul_one]; exact hr.2.le
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (hMP _ hrt).trans (le_max_left _ _)
      · refine .of_forall fun t ↦ ?_
        have h1 : Tendsto (fun r : ℝ ↦ (r : ℂ) * (AddCircle.toCircle t : ℂ))
            (𝓝[<] (1 : ℝ)) (𝓝 (AddCircle.toCircle t : ℂ)) := by
          simpa using ((Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
            nhdsWithin_le_nhds).mul_const (AddCircle.toCircle t : ℂ)
        exact ((hP_cont.tendsto _).comp h1).norm
    exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hdil

end Complex.WickWolff
