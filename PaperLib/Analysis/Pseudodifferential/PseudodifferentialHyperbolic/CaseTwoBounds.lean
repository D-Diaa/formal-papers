/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.QuadraticFactor

import PaperLib.Analysis.Pseudodifferential.WeylSliceBounds
import PaperLib.Analysis.PseudodifferentialHyperbolic.LocalBounds

/-!
# Case 2 Local Model Bounds for the Fefferman–Phong Induction

This module constructs the Case 2 local model symbol `a_x` at any phase-space point `z₀` where
`a z₀ < fpDelta0 * M_sc * ρ₀⁴` and `‖D² a z₀‖ ≥ fpDelta2 * M_sc * ρ₀²`, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) by combining rescaled
quadratic factorization (`TauCeti.Symbol.exists_case2_factorization`) with the general Weyl
coordinate-slice and quadratic-factor bounds in
`PaperLib.Analysis.Pseudodifferential.WeylSliceBounds`:

1. A dimension-reduced slice term `R_slice (phaseFst z 0) (phaseTail z)`, bounded by the
   dimension-`m` induction hypothesis integrated along `x₀` via
   `PaperLib.Analysis.Pseudodifferential.slicedQuadHalf_lowerBound_of_order`;
2. A localized elliptic quadratic factor `(ζ₀ - Re Θ)² E`, controlled by
   `PaperLib.Analysis.Pseudodifferential.quadFactor_deriv_bounds` and
   `PaperLib.Analysis.Pseudodifferential.quadFactor_lowerBound`.

## Main results

* `PaperLib.Analysis.Pseudodifferential.exists_local_case2_model`: Case 2 local symbol model and
  `L²` Weyl lower bound for the dimension-`m + 1` Fefferman–Phong induction step.

## References

* C. Fefferman and D. H. Phong, *On positivity of pseudo-differential operators*, Proc. Nat. Acad.
  Sci. U.S.A. 75(10) (1978), 4673--4674, doi:10.1073/pnas.75.10.4673.
* C. Fefferman and D. H. Phong, *The uncertainty principle and sharp Gårding inequalities*, Comm.
  Pure Appl. Math. 34(3) (1981), 285--331, doi:10.1002/cpa.3160340302.
* N. Lerner, *Metrics on the Phase Space and Non-Selfadjoint Pseudo-Differential Operators*,
  Birkhäuser Basel (2010), doi:10.1007/978-3-7643-8510-1.
* M. Zworski, *Semiclassical Analysis*, Graduate Studies in Mathematics 138, American Mathematical
  Society (2012), doi:10.1090/gsm/138.
-/

open MeasureTheory SchwartzMap FourierTransform Real Metric
open scoped ContDiff FourierTransform InnerProductSpace

public section

noncomputable section

namespace PaperLib.Analysis.Pseudodifferential

open TauCeti TauCeti.Symbol

section CaseTwoModel

/-- **Case 2 local model** (dimension `m + 1` from dimension-`m` induction hypothesis):
produces universal `M_slice : ℕ → ℝ` depending only on `(m, M)` such that any dimension-`m`
semiclassical Fefferman–Phong constant `C_slice` for `M_slice` yields `(R₂, M_loc2, C₂)` and a
global model `a_x` agreeing with `a` on `‖z - z₀‖ ≤ fpCovRadius * ρ₀` at every Case 2
point `z₀` with `ρ₀ ≥ R₂`. -/
theorem exists_local_case2_model (m : ℕ) (M : ℕ → ℝ) (hM : ∀ k, 0 ≤ M k) :
    ∃ (M_slice : ℕ → ℝ), (∀ k, 0 ≤ M_slice k) ∧
      ∀ (C_slice : ℝ), 0 ≤ C_slice →
      (∀ (R : ℝ), 1 ≤ R →
        ∀ (b : CoordinateSpace (m + m) → ℝ), ContDiff ℝ ∞ b → (∀ z', 0 ≤ b z') →
        (∀ k z', ‖iteratedFDeriv ℝ k b z'‖ ≤ M_slice k * R ^ (4 - (k : ℤ))) →
        ∀ v : 𝓢(CoordinateSpace m, ℂ),
          -(quadTau (1 / 2) (fun z' ↦ (b z' : ℂ)) v v).re ≤
            C_slice * ‖v.toLp 2 (volume : Measure (CoordinateSpace m))‖ ^ 2) →
      ∃ (R₂ M_loc2 C₂ : ℝ), 1 ≤ R₂ ∧ 0 ≤ M_loc2 ∧ 0 ≤ C₂ ∧
        ∀ (R : ℝ), 1 ≤ R →
        ∀ (a : CoordinateSpace ((m + 1) + (m + 1)) → ℝ),
          ContDiff ℝ ∞ a → (∀ z, 0 ≤ a z) →
          (∀ k z, ‖iteratedFDeriv ℝ k a z‖ ≤ M k * R ^ (4 - (k : ℤ))) →
          ∀ z₀ : CoordinateSpace ((m + 1) + (m + 1)),
            let M_sc := fpScaleBound M
            let ρ₀ := fpScale a M_sc z₀
            R₂ ≤ ρ₀ →
            a z₀ < fpDelta0 * M_sc * ρ₀ ^ 4 →
            fpDelta2 * M_sc * ρ₀ ^ 2 ≤ ‖iteratedFDeriv ℝ 2 a z₀‖ →
            ∃ a_x : CoordinateSpace ((m + 1) + (m + 1)) → ℝ,
              ContDiff ℝ ∞ a_x ∧
              (∀ z, ‖z - z₀‖ ≤ fpCovRadius * ρ₀ → a_x z = a z) ∧
              (∀ j ≤ 3, ‖iteratedFDeriv ℝ j a_x z₀‖ ≤ M_loc2 * ρ₀ ^ (4 - j)) ∧
              (∀ j, 4 ≤ j → j ≤ 2 * (m + 1) + 5 → ∀ z,
                ‖iteratedFDeriv ℝ j a_x z‖ ≤ M_loc2) ∧
              (∀ u : 𝓢(CoordinateSpace (m + 1), ℂ),
                -(quadTau (1 / 2) (fun z ↦ (a_x z : ℂ)) u u).re ≤
                  C₂ * ‖u.toLp 2 (volume : Measure (CoordinateSpace (m + 1)))‖ ^ 2) := by
  let M_sc := fpScaleBound M
  have hMsc_pos : 0 < M_sc := fpScaleBound_pos M
  have hRcut : 0 < 6 * fpCovRadius := by have := fpCovRadius_pos; positivity
  have hcell : 0 < fpEllipConst * M_sc := mul_pos fpEllipConst_pos hMsc_pos
  obtain ⟨M_slice, B_Θ, M_E, hMs0, hBΘ0, hME0, hfact_all⟩ := exists_case2_factorization m M hM
  obtain ⟨C_Q, hCQ0, hQ_deriv⟩ := quadFactor_deriv_bounds m hRcut B_Θ M_E hBΘ0 hME0
  obtain ⟨R₂, C_quad, hR₂1, hCquad0, hQ_lb⟩ :=
    quadFactor_lowerBound m hRcut hcell B_Θ M_E hBΘ0 hME0
  let M_loc2 : ℝ := ∑ k ∈ Finset.range (2 * (m + 1) + 6), (3 : ℝ) ^ k * (M_slice k + C_Q k)
  have hMloc0 : 0 ≤ M_loc2 := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (by positivity) (add_nonneg (hMs0 k) (hCQ0 k))
  refine ⟨M_slice, hMs0, fun C_slice hCsl0 hIH ↦
    ⟨R₂, M_loc2, C_slice + C_quad, hR₂1, hMloc0, add_nonneg hCsl0 hCquad0,
      fun R hR a ha hnn haM z₀ hρ₂ hval hD2 ↦ ?_⟩⟩
  set ρ₀ := fpScale a M_sc z₀
  have hρ1 : 1 ≤ ρ₀ := one_le_fpScale a M_sc z₀
  have hρ_pos : 0 < ρ₀ := fpScale_pos a M_sc z₀
  obtain ⟨L, U, U_inv, R_slice, φ_Θ, E, hLn, hLsn, hri, _, hquad_U, hnormU,
    hR_cd, hR_nn, _, hR_slice_bd, hR_lift_bd, hφ_real, hφ_supp, hφ_bd,
    hE_cd, hE_lo, hE_const, hE_bd, hfact⟩ := hfact_all R hR a ha hnn haM z₀ hval hD2
  let Θ : 𝓢(CoordinateSpace ((m + 1) + (m + 1)), ℂ) :=
    (ρ₀ : ℂ) • schwartzRescaleBump 0 hρ_pos φ_Θ
  let R_lift : CoordinateSpace ((m + 1) + (m + 1)) → ℝ :=
    fun w ↦ R_slice (phaseFst w 0) (phaseTail w)
  let Q_sym : CoordinateSpace ((m + 1) + (m + 1)) → ℝ :=
    fun w ↦ (phaseSnd w 0 - (Θ w).re) ^ 2 * E w
  let S_model : CoordinateSpace ((m + 1) + (m + 1)) → ℝ := fun w ↦ R_lift w + Q_sym w
  let a_x : CoordinateSpace ((m + 1) + (m + 1)) → ℝ := fun z ↦ S_model (L.symm (z - z₀))
  have hR_lift_cd : ContDiff ℝ ∞ R_lift := by
    let proj : CoordinateSpace ((m + 1) + (m + 1)) →L[ℝ] ℝ × CoordinateSpace (m + m) :=
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × CoordinateSpace (m + m))).comp
        (splitSndZero m).toContinuousLinearMap
    have heq : R_lift = Function.uncurry R_slice ∘ proj := funext fun w ↦ by
      have hp : proj w = (phaseFst w 0, phaseTail w) := congrArg Prod.snd (splitSndZero_apply m w)
      rw [Function.comp_apply, hp]; rfl
    rw [heq]
    exact hR_cd.comp proj.contDiff
  obtain ⟨hQ_cd0, hQ_in, hQ_out⟩ :=
    hQ_deriv ρ₀ (fpEllipConst * M_sc * ρ₀ ^ 2) hρ_pos φ_Θ E hφ_supp hφ_bd hE_cd hE_const hE_bd
  have hQ_cd : ContDiff ℝ ∞ Q_sym := hQ_cd0
  have hS_cd : ContDiff ℝ ∞ S_model := hR_lift_cd.add hQ_cd
  have hax_cd : ContDiff ℝ ∞ a_x :=
    hS_cd.comp (L.symm.contDiff.comp (contDiff_id.sub contDiff_const))
  have hLs_op : ‖L.symm.toContinuousLinearMap‖ ≤ 3 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w ↦ hLsn w
  have hax_deriv_le : ∀ k z, ‖iteratedFDeriv ℝ k a_x z‖ ≤
      (3 : ℝ) ^ k * (‖iteratedFDeriv ℝ k R_lift (L.symm (z - z₀))‖ +
        ‖iteratedFDeriv ℝ k Q_sym (L.symm (z - z₀))‖) := fun k z ↦ by
    have heq : a_x = fun w ↦ (S_model ∘ L.symm.toContinuousLinearMap) (w + (-z₀)) := by
      funext w; simp [a_x, sub_eq_add_neg]
    have h1 : iteratedFDeriv ℝ k a_x z =
        iteratedFDeriv ℝ k (S_model ∘ L.symm.toContinuousLinearMap) (z - z₀) := by
      rw [heq, iteratedFDeriv_comp_add_right, ← sub_eq_add_neg]
    rw [h1, L.symm.toContinuousLinearMap.iteratedFDeriv_comp_right hS_cd (z - z₀) (by simp)]
    have hn := (iteratedFDeriv ℝ k S_model (L.symm (z - z₀))).norm_compContinuousLinearMap_le
      (fun _ ↦ L.symm.toContinuousLinearMap)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hn
    have hadd : ‖iteratedFDeriv ℝ k S_model (L.symm (z - z₀))‖ ≤
        ‖iteratedFDeriv ℝ k R_lift (L.symm (z - z₀))‖ +
          ‖iteratedFDeriv ℝ k Q_sym (L.symm (z - z₀))‖ := by
      change ‖iteratedFDeriv ℝ k (R_lift + Q_sym) (L.symm (z - z₀))‖ ≤ _
      rw [iteratedFDeriv_add_apply (hR_lift_cd.of_le (by simp)).contDiffAt
        (hQ_cd.of_le (by simp)).contDiffAt]
      exact norm_add_le _ _
    calc ‖(iteratedFDeriv ℝ k S_model (L.symm (z - z₀))).compContinuousLinearMap
            (fun _ ↦ L.symm.toContinuousLinearMap)‖
        ≤ ‖iteratedFDeriv ℝ k S_model (L.symm (z - z₀))‖ *
            ‖L.symm.toContinuousLinearMap‖ ^ k := hn
      _ ≤ (‖iteratedFDeriv ℝ k R_lift (L.symm (z - z₀))‖ +
            ‖iteratedFDeriv ℝ k Q_sym (L.symm (z - z₀))‖) * (3 : ℝ) ^ k :=
          mul_le_mul hadd (pow_le_pow_left₀ (norm_nonneg _) hLs_op k) (by positivity)
            (add_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (3 : ℝ) ^ k * (‖iteratedFDeriv ℝ k R_lift (L.symm (z - z₀))‖ +
            ‖iteratedFDeriv ℝ k Q_sym (L.symm (z - z₀))‖) := mul_comm _ _
  have hterm_le : ∀ k ≤ 2 * (m + 1) + 5, (3 : ℝ) ^ k * (M_slice k + C_Q k) ≤ M_loc2 :=
    fun k hk ↦ Finset.single_le_sum (fun i _ ↦ mul_nonneg (by positivity)
      (add_nonneg (hMs0 i) (hCQ0 i))) (Finset.mem_range.2 (by omega))
  refine ⟨a_x, hax_cd, ?_, ?_, ?_, ?_⟩
  · -- Exact agreement on `‖z - z₀‖ ≤ fpCovRadius * ρ₀`.
    intro z hz
    let w := L.symm (z - z₀)
    have hw_le : ‖w‖ ≤ 4 * fpCovRadius * ρ₀ := by
      have h1 : ‖w‖ ≤ 3 * ‖z - z₀‖ := hLsn (z - z₀)
      have hcov : 0 ≤ fpCovRadius := fpCovRadius_pos.le
      nlinarith
    have hzw : z₀ + L w = z := by
      dsimp only [w]; rw [L.apply_symm_apply]; abel
    have hf := hfact w hw_le
    rw [hzw] at hf
    exact hf.symm
  · -- Scale-`ρ₀` derivative bounds at `z₀` for `j ≤ 3`.
    intro j hj
    have h1 := hax_deriv_le j z₀
    rw [sub_self, map_zero] at h1
    have hR0 := hR_lift_bd j 0
    have hQ0 := hQ_in j 0 (by rw [norm_zero]; have := fpCovRadius_pos; positivity)
    have hpow : ρ₀ ^ (4 - (j : ℤ)) = ρ₀ ^ (4 - j) := by
      rw [show (4 : ℤ) - (j : ℤ) = ((4 - j : ℕ) : ℤ) by omega, zpow_natCast]
    rw [hpow] at hR0 hQ0
    calc ‖iteratedFDeriv ℝ j a_x z₀‖
        ≤ (3 : ℝ) ^ j * (M_slice j * ρ₀ ^ (4 - j) + C_Q j * ρ₀ ^ (4 - j)) :=
          h1.trans (mul_le_mul_of_nonneg_left (add_le_add hR0 hQ0) (by positivity))
      _ = ((3 : ℝ) ^ j * (M_slice j + C_Q j)) * ρ₀ ^ (4 - j) := by ring
      _ ≤ M_loc2 * ρ₀ ^ (4 - j) :=
          mul_le_mul_of_nonneg_right (hterm_le j (by omega)) (by positivity)
  · -- Global `S⁰₀,₀` derivative bounds for `4 ≤ j ≤ 2 * (m + 1) + 5`.
    intro j hj1 hj2 z
    have h1 := hax_deriv_le j z
    have hpow : ρ₀ ^ (4 - (j : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ hρ1 (by omega)
    have hR_le : ‖iteratedFDeriv ℝ j R_lift (L.symm (z - z₀))‖ ≤ M_slice j := by
      calc ‖iteratedFDeriv ℝ j R_lift (L.symm (z - z₀))‖
          ≤ M_slice j * ρ₀ ^ (4 - (j : ℤ)) := hR_lift_bd j _
        _ ≤ M_slice j * 1 := mul_le_mul_of_nonneg_left hpow (hMs0 j)
        _ = M_slice j := mul_one _
    have hQ_le : ‖iteratedFDeriv ℝ j Q_sym (L.symm (z - z₀))‖ ≤ C_Q j := by
      by_cases hw : ‖L.symm (z - z₀)‖ ≤ 6 * fpCovRadius * ρ₀
      · calc ‖iteratedFDeriv ℝ j Q_sym (L.symm (z - z₀))‖
            ≤ C_Q j * ρ₀ ^ (4 - (j : ℤ)) := hQ_in j _ hw
          _ ≤ C_Q j * 1 := mul_le_mul_of_nonneg_left hpow (hCQ0 j)
          _ = C_Q j := mul_one _
      · push Not at hw
        rw [hQ_out j (by omega) _ hw, norm_zero]
        exact hCQ0 j
    calc ‖iteratedFDeriv ℝ j a_x z‖
        ≤ (3 : ℝ) ^ j * (M_slice j + C_Q j) :=
          h1.trans (mul_le_mul_of_nonneg_left (add_le_add hR_le hQ_le) (by positivity))
      _ ≤ M_loc2 := hterm_le j hj2
  · -- Local lower bound via metaplectic invariance `U`, slice IH, and `quadFactor_lowerBound`.
    intro u
    let v := U_inv u
    have hUv : U v = u := hri u
    have hnorm : ‖v.toLp 2 (volume : Measure (CoordinateSpace (m + 1)))‖ =
        ‖u.toLp 2 (volume : Measure (CoordinateSpace (m + 1)))‖ := by
      rw [← hUv]; exact (hnormU v).symm
    have hpull : quadTau (1 / 2) (fun z ↦ (a_x z : ℂ)) u u =
        quadTau (1 / 2) (fun w ↦ (R_lift w : ℂ) + (Q_sym w : ℂ)) v v := by
      rw [← hUv, hquad_U]
      congr 1; funext w
      dsimp only [a_x, S_model]
      rw [add_sub_cancel_left, L.symm_apply_apply, Complex.ofReal_add]
    have hR_poly : ∀ w, ‖(R_lift w : ℂ)‖ ≤
        (M_slice 0 * ρ₀ ^ 4) * (1 + ‖w‖) ^ 0 := fun w ↦ by
      have h0 := hR_lift_bd 0 w
      rw [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero, zpow_ofNat] at h0
      rw [pow_zero, mul_one, Complex.norm_real]
      exact h0
    have hQ_poly : ∃ Cq : ℝ, ∀ w, ‖(Q_sym w : ℂ)‖ ≤ Cq * (1 + ‖w‖) ^ 2 := by
      obtain ⟨CΘ, hCΘ⟩ := Θ.decay' 0 0
      let BΘ := max CΘ 0
      refine ⟨2 * (1 + BΘ ^ 2) * (M_E 0 * ρ₀ ^ 2), fun w ↦ ?_⟩
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hE0 : |E w| ≤ M_E 0 * ρ₀ ^ 2 := by
        have h0 := hE_bd 0 w
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero,
          zpow_ofNat] at h0
        exact h0
      have hζ : |phaseSnd w 0| ≤ 1 + ‖w‖ := by
        have h1 : ‖phaseSnd w 0‖ ≤ ‖w‖ :=
          (PiLp.norm_apply_le (phaseSnd w) 0).trans (norm_phaseSnd_le w)
        rw [Real.norm_eq_abs] at h1; linarith
      have hθ : |(Θ w).re| ≤ BΘ := by
        have h0 := hCΘ w
        simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
        exact (Complex.abs_re_le_norm _).trans (h0.trans (le_max_left _ _))
      have h1w : (1 : ℝ) ≤ 1 + ‖w‖ := by linarith [norm_nonneg w]
      have hsq : (phaseSnd w 0 - (Θ w).re) ^ 2 ≤ 2 * (1 + BΘ ^ 2) * (1 + ‖w‖) ^ 2 := by
        have h2 : (phaseSnd w 0 - (Θ w).re) ^ 2 ≤ 2 * (phaseSnd w 0 ^ 2 + (Θ w).re ^ 2) := by
          nlinarith [sq_nonneg (phaseSnd w 0 + (Θ w).re)]
        have h3 : phaseSnd w 0 ^ 2 ≤ (1 + ‖w‖) ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (phaseSnd w 0)]) hζ
        have h4 : (Θ w).re ^ 2 ≤ BΘ ^ 2 * (1 + ‖w‖) ^ 2 := by
          have hb : (Θ w).re ^ 2 ≤ BΘ ^ 2 := by
            rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (Θ w).re]) hθ
          have h1sq : (1 : ℝ) ≤ (1 + ‖w‖) ^ 2 := one_le_pow₀ h1w
          nlinarith [sq_nonneg BΘ]
        nlinarith
      calc |Q_sym w| = (phaseSnd w 0 - (Θ w).re) ^ 2 * |E w| := by
            dsimp only [Q_sym]; rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        _ ≤ (2 * (1 + BΘ ^ 2) * (1 + ‖w‖) ^ 2) * (M_E 0 * ρ₀ ^ 2) :=
            mul_le_mul hsq hE0 (abs_nonneg _) (by positivity)
        _ = 2 * (1 + BΘ ^ 2) * (M_E 0 * ρ₀ ^ 2) * (1 + ‖w‖) ^ 2 := by ring
    obtain ⟨Cq, hCq⟩ := hQ_poly
    have hR_meas : AEStronglyMeasurable (fun w ↦ (R_lift w : ℂ)) volume :=
      (Complex.continuous_ofReal.comp hR_lift_cd.continuous).aestronglyMeasurable
    have hQ_meas : AEStronglyMeasurable (fun w ↦ (Q_sym w : ℂ)) volume :=
      (Complex.continuous_ofReal.comp hQ_cd.continuous).aestronglyMeasurable
    rw [hpull, quadTau_add_symbol (1 / 2) hR_meas hQ_meas hR_poly hCq v v, Complex.add_re]
    have hlb_R := slicedQuadHalf_lowerBound_of_order 4 hIH hρ1 hR_cd hR_nn hR_slice_bd v
    have hlb_Q :=
      hQ_lb ρ₀ hρ1 hρ₂ φ_Θ E hφ_real hφ_supp hφ_bd hE_cd hE_lo hE_const hE_bd v
    rw [hnorm] at hlb_R hlb_Q
    linarith

end CaseTwoModel

end PaperLib.Analysis.Pseudodifferential

end

end
