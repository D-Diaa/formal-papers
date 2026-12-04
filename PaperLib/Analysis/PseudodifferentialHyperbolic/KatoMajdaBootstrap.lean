/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.KatoMajdaEnergy
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Uniform `H^s` Energy Bootstrap for Mollified Kato–Majda Solutions

This module establishes the weighted `H^s` energy `kmHsEnergy`, its coercivity bounds, the
matrix Kato–Ponce commutator bound, the uniform-in-`ε` differential inequality for `kmHsEnergy`
along mollified ODE solutions, and the resulting uniform-in-`ε` `H^s` bootstrap lifespan
`T_unif > 0`.
-/

public section

noncomputable section

open MeasureTheory FourierTransform Metric Filter Topology BesselPotentialSpace
open scoped ENNReal SchwartzMap BesselPotentialSpace ContDiff LineDeriv InnerProductSpace
  ZeroAtInfty

namespace TauCeti

section HsEnergy

variable {d M : ℕ}

/-- Weighted `H^s(ℝ^d, ℂ)^M` energy `Re ⟨Λ^s U, A₀(U) Λ^s U⟩_{L²}` for a globally localized
symmetric hyperbolic system `S`. -/
@[expose] def kmHsEnergy (S : KmGlobalCoeff d M) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (U : Fin M → H^{s}(CoordinateSpace d, ℂ)) : ℝ :=
  kmWeightedEnergy S.a0Const
    (fun α β ↦ toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; linarith)
      (kmMatBessel₀ S (by linarith) U α β))
    (fun α ↦ (U α).toLp)

/-- Unfolding of `kmHsEnergy`. -/
@[simp]
theorem kmHsEnergy_apply (S : KmGlobalCoeff d M) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (U : Fin M → H^{s}(CoordinateSpace d, ℂ)) :
    kmHsEnergy S hs U = kmWeightedEnergy S.a0Const
      (fun α β ↦ toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; linarith)
        (kmMatBessel₀ S (by linarith) U α β))
      (fun α ↦ (U α).toLp) := rfl

/-- Lower coercivity bound `S.c₀ * ∑ ‖U α‖² ≤ kmHsEnergy S hs U`. -/
theorem le_kmHsEnergy (S : KmGlobalCoeff d M) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (U : Fin M → H^{s}(CoordinateSpace d, ℂ)) :
    S.c₀ * (∑ α : Fin M, ‖U α‖ ^ 2) ≤ kmHsEnergy S hs U := by
  have hnorm : (∑ α : Fin M, ‖U α‖ ^ 2) = ∑ α : Fin M, ‖(U α).toLp‖ ^ 2 :=
    Finset.sum_congr rfl fun α _ ↦ by rw [BesselPotentialSpace.norm_toLp_eq]
  rw [hnorm, kmHsEnergy_apply]
  refine le_kmWeightedEnergy S.a0Const _ (fun x v ↦ ?_) _
  have hM : (Matrix.of fun α β ↦ S.a0Const α β +
      toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; linarith)
        (kmMatBessel₀ S (by linarith) U α β) x) = S.mat₀ (kmRep (by linarith) U x) := by
    ext α β; simp only [Matrix.of_apply, KmGlobalCoeff.mat₀_apply]
    rw [toZeroAtInftyCLM_kmMatBessel₀_apply]
  rw [hM]; exact (S.hCoerc (kmRep (by linarith) U x) v).1

/-- Upper coercivity bound `kmHsEnergy S hs U ≤ S.C₀ * ∑ ‖U α‖²`. -/
theorem kmHsEnergy_le (S : KmGlobalCoeff d M) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (U : Fin M → H^{s}(CoordinateSpace d, ℂ)) :
    kmHsEnergy S hs U ≤ S.C₀ * (∑ α : Fin M, ‖U α‖ ^ 2) := by
  have hnorm : (∑ α : Fin M, ‖U α‖ ^ 2) = ∑ α : Fin M, ‖(U α).toLp‖ ^ 2 :=
    Finset.sum_congr rfl fun α _ ↦ by rw [BesselPotentialSpace.norm_toLp_eq]
  rw [hnorm, kmHsEnergy_apply]
  refine kmWeightedEnergy_le S.a0Const _ (fun x v ↦ ?_) _
  have hM : (Matrix.of fun α β ↦ S.a0Const α β +
      toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; linarith)
        (kmMatBessel₀ S (by linarith) U α β) x) = S.mat₀ (kmRep (by linarith) U x) := by
    ext α β; simp only [Matrix.of_apply, KmGlobalCoeff.mat₀_apply]
    rw [toZeroAtInftyCLM_kmMatBessel₀_apply]
  rw [hM]; exact (S.hCoerc (kmRep (by linarith) U x) v).2

/-- Matrix Kato–Ponce commutator bound between `(kmApplyMatBessel Ac B V).toLp` and
`kmMatMulLp Ac (toZeroAtInftyCLM B) (V.toLp)` in `L²(ℝ^d, ℂ)`. -/
theorem exists_norm_toLp_kmApplyMatBessel_sub_kmMatMulLp_le {s : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ac : Matrix (Fin M) (Fin M) ℂ)
      (B : Fin M → Fin M → H^{s}(CoordinateSpace d, ℂ))
      (V : Fin M → H^{s}(CoordinateSpace d, ℂ)) (α : Fin M),
      ‖(kmApplyMatBessel (by linarith) Ac B V α).toLp -
          kmMatMulLp Ac
            (fun p q ↦ toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; linarith) (B p q))
            (fun β ↦ (V β).toLp) α‖ ≤
        C * ∑ β : Fin M,
          (kmGradBound (by rw [finrank_euclideanSpace_fin]; linarith) (B α β) *
              ‖inclusion (sub_le_self s zero_le_one) (V β)‖ +
            ‖toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; linarith)
                (inclusion (sub_le_self s zero_le_one) (V β))‖ * ‖B α β‖) := by
  have hs1' : Module.finrank ℝ (CoordinateSpace d) < 2 * (s - 1) := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hs' : Module.finrank ℝ (CoordinateSpace d) < 2 * s := by linarith
  obtain ⟨C, hC0, hC⟩ := exists_norm_commutator_kmMollCLM_le (E := CoordinateSpace d) hs1'
  refine ⟨C, hC0, fun Ac B V α ↦ ?_⟩
  have hsub : (kmApplyMatBessel (by linarith) Ac B V α).toLp -
      kmMatMulLp Ac (fun p q ↦ toZeroAtInftyCLM hs' (B p q)) (fun β ↦ (V β).toLp) α =
      ∑ β : Fin M, ((besselMul hs' (B α β) (V β)).toLp -
        c0MulLp (toZeroAtInftyCLM hs' (B α β)) (V β).toLp) := by
    rw [kmApplyMatBessel_apply, kmMatMulLp_apply, ← toLpₗᵢ_apply, map_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [map_add, map_smul, toLpₗᵢ_apply, toLpₗᵢ_apply]
    abel
  rw [hsub, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ ↦ ?_)
  have h0 := hC 0 ⟨le_rfl, zero_le_one⟩ (B α β) (V β)
  simp only [kmMollCLM_zero, ContinuousLinearMap.id_apply] at h0
  rw [toZeroAtInftyCLM_inclusion hs1' (sub_le_self s zero_le_one) (V β)]
  exact h0

/-- Uniform-in-`ε` upper bound on the time derivative of `kmHsEnergy S hs (u t)` for any
mollified ODE solution `u` inside the ball `∀ α, ‖u t α‖ ≤ R`. -/
theorem exists_km_mollified_hs_energy_deriv_le (S : KmGlobalCoeff d M) {s : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) {R : ℝ} (hR : 0 ≤ R) :
    ∃ Φ : ℝ, 0 ≤ Φ ∧ ∀ (ε : ℝ) (hε : 0 < ε) (s_t : Set ℝ) (t : ℝ)
      (u : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)),
      (∀ α, HasDerivWithinAt (fun τ ↦ u τ α) (kmMollRhs S hs ε hε (u t) α) s_t t) →
      (∀ α, ‖u t α‖ ≤ R) →
      ∃ dE : ℝ, HasDerivWithinAt (fun τ ↦ kmHsEnergy S hs (u τ)) dE s_t t ∧ dE ≤ Φ := by
  have hs0 : (d : ℝ) / 2 < s := by linarith
  have hs1' : Module.finrank ℝ (CoordinateSpace d) < 2 * (s - 1) := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hs' : Module.finrank ℝ (CoordinateSpace d) < 2 * s := by linarith
  have hle : s - 1 ≤ s := sub_le_self s zero_le_one
  obtain ⟨Crhs, hCrhs0, hCrhs⟩ := exists_norm_inclusion_kmMollRhs_le S hs R
  obtain ⟨Ccom, hCcom0, hCcom⟩ :=
    exists_norm_toLp_kmApplyMatBessel_sub_kmMatMulLp_le (d := d) (M := M) hs
  obtain ⟨Cgr, hCgr0, hCgr⟩ := exists_kmGradBound_le_mul_norm (E := CoordinateSpace d) hs1'
  choose CG₀ hCG₀0 hCG₀ using fun α β : Fin M ↦
    exists_norm_besselCompS_ball_le (d := d) hs0 (S.G₀ α β) R
  choose CG hCG0 hCG using fun (j : Fin d) (α β : Fin M) ↦
    exists_norm_besselCompS_ball_le (d := d) hs0 (S.G j α β) R
  choose CF hCF0 hCF using fun α : Fin M ↦
    exists_norm_besselCompS_ball_le (d := d) hs0 (S.gF α) R
  set Cinf1 : ℝ := ‖toZeroAtInftyCLM (E := CoordinateSpace d) (F := ℂ) hs1'‖
  set Ceq : ℝ := ‖(kmStateEquiv M : (Fin M → ℂ) →L[ℝ] kmStateSpace M)‖
  have hCinf1_nn : 0 ≤ Cinf1 := norm_nonneg _
  have hCeq_nn : 0 ≤ Ceq := norm_nonneg _
  set L0 : ℝ := ∑ α : Fin M, ∑ β : Fin M, SchwartzMap.seminorm ℝ 0 1 (S.G₀ α β)
  set K0 : ℝ := ∑ α : Fin M, ∑ β : Fin M, CG₀ α β
  set KJ : ℝ := ∑ j : Fin d, ∑ α : Fin M, ∑ β : Fin M, CG j α β
  set KF : ℝ := ∑ α : Fin M, CF α
  have hL0_nn : 0 ≤ L0 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _
  have hK0_nn : 0 ≤ K0 := Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun β _ ↦ hCG₀0 α β
  have hKJ_nn : 0 ≤ KJ := Finset.sum_nonneg fun j _ ↦
    Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun β _ ↦ hCG0 j α β
  have hKF_nn : 0 ≤ KF := Finset.sum_nonneg fun α _ ↦ hCF0 α
  set B_dB : ℝ := L0 * Ceq * ((M : ℝ) * (Cinf1 * Crhs)) * R ^ 2
  set B_F : ℝ := 2 * (M : ℝ) * R * (KF * ((M : ℝ) * R))
  set B_c0 : ℝ := 2 * (M : ℝ) * R *
    (Ccom * ((M : ℝ) * (Cgr * (K0 * ((M : ℝ) * R)) * Crhs +
      Cinf1 * Crhs * (K0 * ((M : ℝ) * R)))))
  set B_cj : ℝ := 2 * (M : ℝ) * R * (Ccom * ((M : ℝ) *
    (Cgr * (KJ * ((M : ℝ) * R)) * (2 * Real.pi * R) +
      Cinf1 * (2 * Real.pi * R) * (KJ * ((M : ℝ) * R)))))
  set B_ibp : ℝ := (M : ℝ) * (M : ℝ) * (Cgr * (KJ * ((M : ℝ) * R))) * R ^ 2
  refine ⟨B_dB + B_F + B_c0 + B_cj + B_ibp, by positivity, fun ε hε s_t t u hu hU_R ↦ ?_⟩
  let du : Fin M → H^{s}(CoordinateSpace d, ℂ) := kmMollRhs S hs ε hε (u t)
  have hdu1 : ∀ α, ‖inclusion hle (du α)‖ ≤ Crhs := fun α ↦ hCrhs ε hε (u t) hU_R α
  have hsumU : ∑ γ : Fin M, ‖u t γ‖ ≤ (M : ℝ) * R :=
    (Finset.sum_le_sum fun γ _ ↦ hU_R γ).trans (by simp)
  have hinc_u (α : Fin M) : HasDerivWithinAt (fun τ ↦ inclusion hle (u τ α))
      (inclusion hle (du α)) s_t t :=
    ((inclusion hle).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hu α)
  choose dB₀ hdB₀_deriv hdB₀_norm using fun α β : Fin M ↦
    exists_hasDerivWithinAt_toZeroAtInftyCLM_besselCompS hs1' hle (S.hG₀0 α β) hinc_u
  have htoLp_deriv (α : Fin M) : HasDerivWithinAt (fun τ ↦ (u τ α).toLp) (du α).toLp s_t t := by
    let L : H^{s}(CoordinateSpace d, ℂ) →L[ℝ]
        Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
      (toLpₗᵢ (CoordinateSpace d) ℂ s 2).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
    have hL (v : H^{s}(CoordinateSpace d, ℂ)) : L v = v.toLp :=
      BesselPotentialSpace.toLpₗᵢ_apply v
    simpa only [Function.comp_def, hL] using L.hasFDerivAt.comp_hasDerivWithinAt t (hu α)
  have hHerm₀ (x : CoordinateSpace d) : (Matrix.of fun α β ↦ S.a0Const α β +
      toZeroAtInftyCLM hs' (kmMatBessel₀ S hs0 (u t) α β) x).IsHermitian := by
    have hM : (Matrix.of fun α β ↦ S.a0Const α β +
        toZeroAtInftyCLM hs' (kmMatBessel₀ S hs0 (u t) α β) x) =
        S.mat₀ (kmRep hs0 (u t) x) := by
      ext α β; simp only [Matrix.of_apply, KmGlobalCoeff.mat₀_apply]
      rw [toZeroAtInftyCLM_kmMatBessel₀_apply]
    rw [hM]; exact S.hHerm₀ (kmRep hs0 (u t) x)
  refine ⟨_, hasDerivWithinAt_kmWeightedEnergy S.a0Const hdB₀_deriv hHerm₀ htoLp_deriv, ?_⟩
  have h1 : (∑ α : Fin M, ∑ β : Fin M,
      (⟪(u t α).toLp, c0MulLp (dB₀ α β) (u t β).toLp⟫_ℂ).re) ≤ B_dB := by
    have hsum_v : ∑ γ : Fin M, ‖toZeroAtInftyCLM hs1' (inclusion hle (du γ))‖ ≤
        (M : ℝ) * (Cinf1 * Crhs) :=
      (Finset.sum_le_sum fun γ _ ↦ ((toZeroAtInftyCLM hs1').le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hdu1 γ) (norm_nonneg _))).trans
        (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Cinf1]
            exact le_rfl)
    calc ∑ α, ∑ β, (⟪(u t α).toLp, c0MulLp (dB₀ α β) (u t β).toLp⟫_ℂ).re
        ≤ ∑ α, ∑ β, (SchwartzMap.seminorm ℝ 0 1 (S.G₀ α β) * Ceq *
            ((M : ℝ) * (Cinf1 * Crhs)) * R ^ 2) := by
          refine Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun β _ ↦ ?_
          have hre : (⟪(u t α).toLp, c0MulLp (dB₀ α β) (u t β).toLp⟫_ℂ).re ≤
              ‖(u t α).toLp‖ * ‖c0MulLp (dB₀ α β) (u t β).toLp‖ :=
            (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
          have hdB_le : ‖dB₀ α β‖ ≤ SchwartzMap.seminorm ℝ 0 1 (S.G₀ α β) * Ceq *
              ((M : ℝ) * (Cinf1 * Crhs)) :=
            (hdB₀_norm α β).trans (mul_le_mul_of_nonneg_left hsum_v (by positivity))
          have huα : ‖(u t α).toLp‖ ≤ R := by rw [norm_toLp_eq]; exact hU_R α
          have huβ : ‖(u t β).toLp‖ ≤ R := by rw [norm_toLp_eq]; exact hU_R β
          calc (⟪(u t α).toLp, c0MulLp (dB₀ α β) (u t β).toLp⟫_ℂ).re
              ≤ ‖(u t α).toLp‖ * (‖dB₀ α β‖ * ‖(u t β).toLp‖) :=
                hre.trans (mul_le_mul_of_nonneg_left (norm_c0MulLp_le _ _) (norm_nonneg _))
            _ ≤ R * ((SchwartzMap.seminorm ℝ 0 1 (S.G₀ α β) * Ceq *
                  ((M : ℝ) * (Cinf1 * Crhs))) * R) :=
                mul_le_mul huα (mul_le_mul hdB_le huβ (norm_nonneg _) (by positivity))
                  (by positivity) hR
            _ = SchwartzMap.seminorm ℝ 0 1 (S.G₀ α β) * Ceq *
                  ((M : ℝ) * (Cinf1 * Crhs)) * R ^ 2 := by ring
      _ = B_dB := by simp only [← Finset.sum_mul, B_dB, L0]
  let comm0 : Fin M → Lp ℂ 2 (volume : Measure (CoordinateSpace d)) := fun α ↦
    (kmApplyMatBessel hs0 S.a0Const (kmMatBessel₀ S hs0 (u t)) du α).toLp -
      kmMatMulLp S.a0Const (fun p q ↦ toZeroAtInftyCLM hs' (kmMatBessel₀ S hs0 (u t) p q))
        (fun β ↦ (du β).toLp) α
  have hsplit_main : 2 * (∑ α : Fin M, (⟪(u t α).toLp,
      kmMatMulLp S.a0Const (fun p q ↦ toZeroAtInftyCLM hs' (kmMatBessel₀ S hs0 (u t) p q))
        (fun β ↦ (du β).toLp) α⟫_ℂ).re) =
      2 * (∑ α : Fin M, (⟪(u t α).toLp, (kmVecBesselF S hs0 (u t) α).toLp⟫_ℂ).re) +
      (-2 * (∑ α : Fin M, (⟪(u t α).toLp, comm0 α⟫_ℂ).re)) +
      (-2 * (∑ α : Fin M, (⟪(u t α).toLp, (kmMollFlux S hs ε hε (u t) α).toLp⟫_ℂ).re)) := by
    have hα (α : Fin M) : kmMatMulLp S.a0Const
        (fun p q ↦ toZeroAtInftyCLM hs' (kmMatBessel₀ S hs0 (u t) p q))
        (fun β ↦ (du β).toLp) α =
        (kmVecBesselF S hs0 (u t) α).toLp - comm0 α - (kmMollFlux S hs ε hε (u t) α).toLp := by
      have hA0 := congrFun (kmApplyMatBessel_mat₀_kmMollRhs S hs ε hε (u t)) α
      dsimp only [comm0, du]; rw [hA0, toLp_sub]; abel
    have hsum_eq : (∑ α : Fin M, (⟪(u t α).toLp,
        kmMatMulLp S.a0Const (fun p q ↦ toZeroAtInftyCLM hs' (kmMatBessel₀ S hs0 (u t) p q))
          (fun β ↦ (du β).toLp) α⟫_ℂ).re) =
        (∑ α : Fin M, (⟪(u t α).toLp, (kmVecBesselF S hs0 (u t) α).toLp⟫_ℂ).re) -
        (∑ α : Fin M, (⟪(u t α).toLp, comm0 α⟫_ℂ).re) -
        (∑ α : Fin M, (⟪(u t α).toLp, (kmMollFlux S hs ε hε (u t) α).toLp⟫_ℂ).re) := by
      simp_rw [hα, inner_sub_right, Complex.sub_re, Finset.sum_sub_distrib]
    linarith only [hsum_eq]
  have h2_F : 2 * (∑ α : Fin M, (⟪(u t α).toLp, (kmVecBesselF S hs0 (u t) α).toLp⟫_ℂ).re) ≤
      B_F := by
    have hsum : ∑ α : Fin M, (⟪(u t α).toLp, (kmVecBesselF S hs0 (u t) α).toLp⟫_ℂ).re ≤
        (M : ℝ) * (R * (KF * ((M : ℝ) * R))) :=
      (Finset.sum_le_sum fun α _ ↦ by
        have hre : (⟪(u t α).toLp, (kmVecBesselF S hs0 (u t) α).toLp⟫_ℂ).re ≤
            ‖u t α‖ * ‖kmVecBesselF S hs0 (u t) α‖ := by
          calc (⟪(u t α).toLp, (kmVecBesselF S hs0 (u t) α).toLp⟫_ℂ).re
              ≤ ‖(u t α).toLp‖ * ‖(kmVecBesselF S hs0 (u t) α).toLp‖ :=
                (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
            _ = ‖u t α‖ * ‖kmVecBesselF S hs0 (u t) α‖ := by rw [norm_toLp_eq, norm_toLp_eq]
        have hFα : ‖kmVecBesselF S hs0 (u t) α‖ ≤ KF * ((M : ℝ) * R) :=
          (hCF α (u t) hU_R).trans (mul_le_mul
            (Finset.single_le_sum (f := CF) (fun γ _ ↦ hCF0 γ) (Finset.mem_univ α)) hsumU
            (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hKF_nn)
        exact hre.trans (mul_le_mul (hU_R α) hFα (norm_nonneg _) hR)).trans (by simp)
    linarith only [hsum, show 2 * ((M : ℝ) * (R * (KF * ((M : ℝ) * R)))) = B_F by
      simp only [B_F]; ring]
  have h2_c0 : -2 * (∑ α : Fin M, (⟪(u t α).toLp, comm0 α⟫_ℂ).re) ≤ B_c0 := by
    have hsum : ∑ α : Fin M, ‖(u t α).toLp‖ * ‖comm0 α‖ ≤ B_c0 / 2 := by
      calc ∑ α : Fin M, ‖(u t α).toLp‖ * ‖comm0 α‖
          ≤ ∑ _α : Fin M, R * (Ccom * ((M : ℝ) * (Cgr * (K0 * ((M : ℝ) * R)) * Crhs +
              Cinf1 * Crhs * (K0 * ((M : ℝ) * R))))) := by
            refine Finset.sum_le_sum fun α _ ↦ ?_
            refine mul_le_mul (by rw [norm_toLp_eq]; exact hU_R α) ?_ (norm_nonneg _) hR
            refine (hCcom S.a0Const (kmMatBessel₀ S hs0 (u t)) du α).trans
              (mul_le_mul_of_nonneg_left ?_ hCcom0)
            refine (Finset.sum_le_sum (g := fun _ ↦ Cgr * (K0 * ((M : ℝ) * R)) * Crhs +
                Cinf1 * Crhs * (K0 * ((M : ℝ) * R))) fun β _ ↦ ?_).trans_eq
              (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
            have hG0_le : CG₀ α β ≤ K0 :=
              (Finset.single_le_sum (f := CG₀ α) (fun q _ ↦ hCG₀0 α q) (Finset.mem_univ β)).trans
                (Finset.single_le_sum (f := fun p ↦ ∑ q, CG₀ p q)
                  (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hCG₀0 p q) (Finset.mem_univ α))
            have hB0 : ‖kmMatBessel₀ S hs0 (u t) α β‖ ≤ K0 * ((M : ℝ) * R) :=
              (hCG₀ α β (u t) hU_R).trans (mul_le_mul hG0_le hsumU
                (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hK0_nn)
            have hgr : kmGradBound hs1' (kmMatBessel₀ S hs0 (u t) α β) ≤
                Cgr * (K0 * ((M : ℝ) * R)) :=
              (hCgr _).trans (mul_le_mul_of_nonneg_left hB0 hCgr0)
            have hinf : ‖toZeroAtInftyCLM hs1' (inclusion hle (du β))‖ ≤ Cinf1 * Crhs :=
              ((toZeroAtInftyCLM hs1').le_opNorm _).trans
                (mul_le_mul_of_nonneg_left (hdu1 β) (norm_nonneg _))
            exact add_le_add (mul_le_mul hgr (hdu1 β) (norm_nonneg _) (by positivity))
              (mul_le_mul hinf hB0 (norm_nonneg _) (by positivity))
        _ = B_c0 / 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, B_c0]
            ring
    have hneg : -(∑ α : Fin M, (⟪(u t α).toLp, comm0 α⟫_ℂ).re) ≤
        ∑ α : Fin M, ‖(u t α).toLp‖ * ‖comm0 α‖ := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun α _ ↦ (neg_le_abs _).trans
        ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
    linarith only [hsum, hneg]
  have h2_flux : -2 * (∑ α : Fin M,
      (⟪(u t α).toLp, (kmMollFlux S hs ε hε (u t) α).toLp⟫_ℂ).re) ≤ B_cj + B_ibp := by
    have hfl_sum : -2 * (∑ α : Fin M,
        (⟪(u t α).toLp, (kmMollFlux S hs ε hε (u t) α).toLp⟫_ℂ).re) =
        ∑ j : Fin d, (-2 * ∑ α : Fin M, (⟪(kmMollCLM s ε (u t α)).toLp,
          (kmApplyMatBessel hs0 (S.aConst j) (kmMatBessel S hs0 j (u t))
            (fun β ↦ kmMollLiftCLM s ε hε
              (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (u t β)))
            α).toLp⟫_ℂ).re) := by
      rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [kmMollFlux_apply]
      have hsum_lp : (∑ j : Fin d, kmMollCLM s ε (kmApplyMatBessel hs0 (S.aConst j)
          (kmMatBessel S hs0 j (u t)) (fun β ↦ kmMollLiftCLM s ε hε
            (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (u t β))) α)).toLp =
          ∑ j : Fin d, (kmMollCLM s ε (kmApplyMatBessel hs0 (S.aConst j)
            (kmMatBessel S hs0 j (u t)) (fun β ↦ kmMollLiftCLM s ε hε
              (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (u t β))) α)).toLp := by
        rw [← toLpₗᵢ_apply, map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ toLpₗᵢ_apply _
      rw [hsum_lp, inner_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ ↦ congrArg Complex.re (inner_toLp_kmMollCLM s ε _ _).symm
    rw [hfl_sum]
    have hj_bd (j : Fin d) : -2 * ∑ α : Fin M, (⟪(kmMollCLM s ε (u t α)).toLp,
        (kmApplyMatBessel hs0 (S.aConst j) (kmMatBessel S hs0 j (u t))
          (fun β ↦ kmMollLiftCLM s ε hε
            (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (u t β))) α).toLp⟫_ℂ).re ≤
        2 * (M : ℝ) * R * (Ccom * ((M : ℝ) *
          (Cgr * ((∑ p, ∑ q, CG j p q) * ((M : ℝ) * R)) * (2 * Real.pi * R) +
            Cinf1 * (2 * Real.pi * R) * ((∑ p, ∑ q, CG j p q) * ((M : ℝ) * R))))) +
        (M : ℝ) * (M : ℝ) * (Cgr * ((∑ p, ∑ q, CG j p q) * ((M : ℝ) * R))) * R ^ 2 := by
      let Vj : Fin M → H^{s}(CoordinateSpace d, ℂ) := fun β ↦
        kmMollLiftCLM s ε hε (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (u t β))
      let commj : Fin M → Lp ℂ 2 (volume : Measure (CoordinateSpace d)) := fun α ↦
        (kmApplyMatBessel hs0 (S.aConst j) (kmMatBessel S hs0 j (u t)) Vj α).toLp -
          kmMatMulLp (S.aConst j)
            (fun p q ↦ toZeroAtInftyCLM hs' (kmMatBessel S hs0 j (u t) p q))
            (fun β ↦ (Vj β).toLp) α
      have hdecomp : -2 * ∑ α : Fin M, (⟪(kmMollCLM s ε (u t α)).toLp,
            (kmApplyMatBessel hs0 (S.aConst j) (kmMatBessel S hs0 j (u t)) Vj α).toLp⟫_ℂ).re =
          (-2 * ∑ α : Fin M, (⟪(kmMollCLM s ε (u t α)).toLp, commj α⟫_ℂ).re) +
          (-2 * ∑ α : Fin M, (⟪(kmMollCLM s ε (u t α)).toLp,
            kmMatMulLp (S.aConst j)
              (fun p q ↦ toZeroAtInftyCLM hs' (kmMatBessel S hs0 j (u t) p q))
              (fun β ↦ (Vj β).toLp) α⟫_ℂ).re) := by
        have heq (α : Fin M) : (kmApplyMatBessel hs0 (S.aConst j)
            (kmMatBessel S hs0 j (u t)) Vj α).toLp =
            commj α + kmMatMulLp (S.aConst j)
              (fun p q ↦ toZeroAtInftyCLM hs' (kmMatBessel S hs0 j (u t) p q))
              (fun β ↦ (Vj β).toLp) α := by simp [commj]
        simp_rw [heq, inner_add_right, Complex.add_re, Finset.sum_add_distrib]; ring
      rw [hdecomp]
      set Kj : ℝ := ∑ p : Fin M, ∑ q : Fin M, CG j p q
      have hKj_nn : 0 ≤ Kj :=
        Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hCG0 j p q
      have hBj_norm (p q : Fin M) : ‖kmMatBessel S hs0 j (u t) p q‖ ≤ Kj * ((M : ℝ) * R) :=
        (hCG j p q (u t) hU_R).trans (mul_le_mul
          ((Finset.single_le_sum (f := CG j p) (fun b _ ↦ hCG0 j p b) (Finset.mem_univ q)).trans
            (Finset.single_le_sum (f := fun a ↦ ∑ b, CG j a b)
              (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hCG0 j a b) (Finset.mem_univ p)))
          hsumU (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hKj_nn)
      have hVj_inc (β : Fin M) : ‖inclusion hle (Vj β)‖ ≤ 2 * Real.pi * R := by
        dsimp only [Vj]; rw [inclusion_kmMollLiftCLM]
        refine (norm_kmMollCLM_apply_le (s - 1) ε _).trans ?_
        have hnd : ‖besselLineDerivCLM (E := CoordinateSpace d) (F := ℂ) s
            (EuclideanSpace.single j (1 : ℝ))‖ ≤ 2 * Real.pi := by
          simpa using norm_besselLineDerivCLM_le (E := CoordinateSpace d) (F := ℂ) s
            (EuclideanSpace.single j (1 : ℝ))
        exact ((besselLineDerivCLM s _).le_opNorm (u t β)).trans
          (mul_le_mul hnd (hU_R β) (norm_nonneg _) (by positivity))
      have hJu (α : Fin M) : ‖(kmMollCLM s ε (u t α)).toLp‖ ≤ R := by
        rw [norm_toLp_eq]; exact (norm_kmMollCLM_apply_le s ε (u t α)).trans (hU_R α)
      refine add_le_add ?_ ?_
      · have hsum : ∑ α : Fin M, ‖(kmMollCLM s ε (u t α)).toLp‖ * ‖commj α‖ ≤
            (M : ℝ) * R * (Ccom * ((M : ℝ) * (Cgr * (Kj * ((M : ℝ) * R)) * (2 * Real.pi * R) +
              Cinf1 * (2 * Real.pi * R) * (Kj * ((M : ℝ) * R))))) :=
          (Finset.sum_le_sum fun α _ ↦ mul_le_mul (hJu α)
            ((hCcom (S.aConst j) (kmMatBessel S hs0 j (u t)) Vj α).trans
              (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun β _ ↦ add_le_add
                (mul_le_mul ((hCgr _).trans (mul_le_mul_of_nonneg_left (hBj_norm α β) hCgr0))
                  (hVj_inc β) (norm_nonneg _) (by positivity))
                (mul_le_mul (((toZeroAtInftyCLM hs1').le_opNorm _).trans
                  (mul_le_mul_of_nonneg_left (hVj_inc β) (norm_nonneg _)))
                  (hBj_norm α β) (norm_nonneg _) (by positivity))).trans
                (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                    exact le_rfl)) hCcom0))
            (norm_nonneg _) hR).trans
            (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                exact le_of_eq (by ring))
        have hneg : -(∑ α : Fin M, (⟪(kmMollCLM s ε (u t α)).toLp, commj α⟫_ℂ).re) ≤
            ∑ α : Fin M, ‖(kmMollCLM s ε (u t α)).toLp‖ * ‖commj α‖ := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_le_sum fun α _ ↦ (neg_le_abs _).trans
            ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
        linarith only [hsum, hneg]
      · let w : Fin M → H^{1}(CoordinateSpace d, ℂ) := fun β ↦ kmMollLiftToH1 s ε hε (u t β)
        have hHermB : ∀ x : CoordinateSpace d, (Matrix.of fun α β ↦
            toZeroAtInftyCLM hs' (kmMatBessel S hs0 j (u t) α β) x).IsHermitian := fun x ↦ by
          have hM : (Matrix.of fun α β ↦
              toZeroAtInftyCLM hs' (kmMatBessel S hs0 j (u t) α β) x) =
              Matrix.of fun α β ↦ S.G j α β (kmStateEquiv M (kmRep hs0 (u t) x)) := by
            ext α β; simp only [Matrix.of_apply]; rw [toZeroAtInftyCLM_kmMatBessel_apply]
          rw [hM]; exact S.isHermitian_G j (kmRep hs0 (u t) x)
        have hibp := km_hermitian_ibp (by linarith : (d : ℝ) < 2 * (s - 1))
          (S.isHermitian_aConst j) hHermB j w
        simp only [w, inclusion_kmMollLiftToH1_toLp, lineDeriv_kmMollLiftToH1_toLp] at hibp
        have hneg_eq : -2 * (∑ α : Fin M, (⟪(kmMollCLM s ε (u t α)).toLp,
            kmMatMulLp (S.aConst j)
              (fun p q ↦ toZeroAtInftyCLM hs' (kmMatBessel S hs0 j (u t) p q))
              (fun β ↦ (Vj β).toLp) α⟫_ℂ).re) =
            ∑ α : Fin M, ∑ β : Fin M, (⟪(kmMollCLM s ε (u t α)).toLp,
              c0MulLp (toZeroAtInftyCLM hs1'
                (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ))
                  (kmMatBessel S hs0 j (u t) α β)))
                (kmMollCLM s ε (u t β)).toLp⟫_ℂ).re := by linarith only [hibp]
        rw [hneg_eq]
        refine (Finset.sum_le_sum (g := fun _ ↦ ∑ _β : Fin M,
            R * (Cgr * (Kj * ((M : ℝ) * R)) * R)) fun α _ ↦
          Finset.sum_le_sum (g := fun _ ↦ R * (Cgr * (Kj * ((M : ℝ) * R)) * R))
            fun β _ ↦ ?_).trans_eq
          (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
        have hdB : ‖toZeroAtInftyCLM hs1'
            (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ))
              (kmMatBessel S hs0 j (u t) α β))‖ ≤ Cgr * (Kj * ((M : ℝ) * R)) := by
          have h1 := norm_toZeroAtInftyCLM_lineDeriv_le_kmGradBound hs1'
            (EuclideanSpace.single j (1 : ℝ)) (kmMatBessel S hs0 j (u t) α β)
          simp only [PiLp.norm_single, norm_one, mul_one] at h1
          exact h1.trans ((hCgr _).trans (mul_le_mul_of_nonneg_left (hBj_norm α β) hCgr0))
        exact ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans
          (mul_le_mul (hJu α) ((norm_c0MulLp_le _ _).trans
            (mul_le_mul hdB (hJu β) (norm_nonneg _) (by positivity))) (norm_nonneg _) hR)
    refine (Finset.sum_le_sum fun j _ ↦ hj_bd j).trans_eq ?_
    rw [Finset.sum_add_distrib]
    congr 1
    · calc ∑ j : Fin d, 2 * (M : ℝ) * R * (Ccom * ((M : ℝ) *
            (Cgr * ((∑ p, ∑ q, CG j p q) * ((M : ℝ) * R)) * (2 * Real.pi * R) +
              Cinf1 * (2 * Real.pi * R) * ((∑ p, ∑ q, CG j p q) * ((M : ℝ) * R)))))
          = ∑ j : Fin d, (2 * (M : ℝ) * R * (Ccom * ((M : ℝ) *
              (Cgr * ((M : ℝ) * R) * (2 * Real.pi * R) +
                Cinf1 * (2 * Real.pi * R) * ((M : ℝ) * R))))) *
              (∑ p, ∑ q, CG j p q) := Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = B_cj := by rw [← Finset.mul_sum]; dsimp only [B_cj, KJ]; ring
    · calc ∑ j : Fin d, (M : ℝ) * (M : ℝ) *
            (Cgr * ((∑ p, ∑ q, CG j p q) * ((M : ℝ) * R))) * R ^ 2
          = ∑ j : Fin d, ((M : ℝ) * (M : ℝ) * Cgr * ((M : ℝ) * R) * R ^ 2) *
              (∑ p, ∑ q, CG j p q) := Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = B_ibp := by rw [← Finset.mul_sum]; dsimp only [B_ibp, KJ]; ring
  simp only [kmMatBessel₀_apply] at hsplit_main
  linarith only [h1, hsplit_main, h2_F, h2_c0, h2_flux]

/-- **Uniform-in-`ε` `H^s` energy bootstrap**: produces `Rsq, Φ, T_unif > 0` depending only on
`(S, s, U₀)` such that any mollified ODE solution `u` on `[0, T]` (`T ≤ T_unif`) with `u 0 = U₀`
stays inside `∑ α, ‖u t α‖² ≤ Rsq / 2` and obeys
`kmHsEnergy S hs (u t) ≤ kmHsEnergy S hs U₀ + Φ * t`. -/
theorem exists_km_mollified_hs_bootstrap (S : KmGlobalCoeff d M) {s : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) (U₀ : Fin M → H^{s}(CoordinateSpace d, ℂ)) :
    ∃ (Rsq Φ T_unif : ℝ), 0 < Rsq ∧ 0 < Φ ∧ 0 < T_unif ∧
      (∑ α : Fin M, ‖U₀ α‖ ^ 2) < Rsq / 2 ∧
      ∀ (ε : ℝ) (hε : 0 < ε) (T : ℝ), 0 ≤ T → T ≤ T_unif →
        ∀ u : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ),
          u 0 = U₀ → ContinuousOn u (Set.Icc 0 T) →
          (∀ t ∈ Set.Icc 0 T, ∀ α,
            HasDerivWithinAt (fun τ ↦ u τ α) (kmMollRhs S hs ε hε (u t) α) (Set.Icc 0 T) t) →
          ∀ t ∈ Set.Icc 0 T,
            (∑ α : Fin M, ‖u t α‖ ^ 2) ≤ Rsq / 2 ∧
            kmHsEnergy S hs (u t) ≤ kmHsEnergy S hs U₀ + Φ * t := by
  have hs0 : (d : ℝ) / 2 < s := by linarith
  have hs1' : Module.finrank ℝ (CoordinateSpace d) < 2 * (s - 1) := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hs' : Module.finrank ℝ (CoordinateSpace d) < 2 * s := by linarith
  have hle : s - 1 ≤ s := sub_le_self s zero_le_one
  set E₀ : ℝ := kmHsEnergy S hs U₀
  have hE₀_nn : 0 ≤ E₀ := le_trans (mul_nonneg S.hc₀.le
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (le_kmHsEnergy S hs U₀)
  set Rsq : ℝ := max (4 * (E₀ + 1) / S.c₀) 1
  have hRsq_pos : 0 < Rsq := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hU₀_lt : ∑ α : Fin M, ‖U₀ α‖ ^ 2 < Rsq / 2 := by
    have h1 : S.c₀ * ∑ α : Fin M, ‖U₀ α‖ ^ 2 ≤ E₀ := le_kmHsEnergy S hs U₀
    have h2 : ∑ α : Fin M, ‖U₀ α‖ ^ 2 ≤ E₀ / S.c₀ := (le_div_iff₀' S.hc₀).mpr h1
    have h3 : 4 * (E₀ + 1) / S.c₀ ≤ Rsq := le_max_left _ _
    have h3' : 2 * (E₀ + 1) / S.c₀ ≤ Rsq / 2 := by
      have heq : 4 * (E₀ + 1) / S.c₀ = 2 * (2 * (E₀ + 1) / S.c₀) := by ring
      linarith only [h3, heq]
    have h4 : E₀ / S.c₀ < 2 * (E₀ + 1) / S.c₀ := div_lt_div_of_pos_right (by linarith) S.hc₀
    linarith only [h2, h3', h4]
  obtain ⟨Φ₀, hΦ₀, hderiv⟩ :=
    exists_km_mollified_hs_energy_deriv_le S hs (Real.sqrt_nonneg Rsq)
  set Φ : ℝ := max Φ₀ 1
  have hΦ_pos : 0 < Φ := lt_of_lt_of_le one_pos (le_max_right _ _)
  set T_unif : ℝ := 1 / Φ
  have hT_unif_pos : 0 < T_unif := div_pos one_pos hΦ_pos
  refine ⟨Rsq, Φ, T_unif, hRsq_pos, hΦ_pos, hT_unif_pos, hU₀_lt,
    fun ε hε T hT0 hT_le u hu0 hu_cont hu_deriv ↦ ?_⟩
  have hnorm_sq_cont : ContinuousOn (fun τ ↦ ∑ α : Fin M, ‖u τ α‖ ^ 2) (Set.Icc 0 T) := by
    have heq : (fun τ ↦ ∑ α : Fin M, ‖u τ α‖ ^ 2) =
        ∑ α : Fin M, fun τ ↦ ‖u τ α‖ ^ 2 := by ext τ; simp
    rw [heq]
    exact Finset.sum_induction (fun α τ ↦ ‖u τ α‖ ^ 2) (fun g ↦ ContinuousOn g (Set.Icc 0 T))
      (fun _ _ ha hb ↦ ha.add hb) continuousOn_const
      (fun α _ ↦ (((continuous_apply α).comp_continuousOn hu_cont).norm).pow 2)
  have hE_cont : ContinuousOn (fun τ ↦ kmHsEnergy S hs (u τ)) (Set.Icc 0 T) := by
    intro t ht
    have hinc (γ : Fin M) : HasDerivWithinAt (fun τ ↦ inclusion hle (u τ γ))
        (inclusion hle (kmMollRhs S hs ε hε (u t) γ)) (Set.Icc 0 T) t :=
      ((inclusion hle).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hu_deriv t ht γ)
    choose dB₀ hdB₀_deriv _ using fun α β : Fin M ↦
      exists_hasDerivWithinAt_toZeroAtInftyCLM_besselCompS hs1' hle (S.hG₀0 α β) hinc
    have htoLp (α : Fin M) : HasDerivWithinAt (fun τ ↦ (u τ α).toLp)
        (kmMollRhs S hs ε hε (u t) α).toLp (Set.Icc 0 T) t := by
      let L : H^{s}(CoordinateSpace d, ℂ) →L[ℝ]
          Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
        (toLpₗᵢ (CoordinateSpace d) ℂ s 2).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
      have hL (v : H^{s}(CoordinateSpace d, ℂ)) : L v = v.toLp :=
        BesselPotentialSpace.toLpₗᵢ_apply v
      simpa only [Function.comp_def, hL] using L.hasFDerivAt.comp_hasDerivWithinAt t
        (hu_deriv t ht α)
    have hHerm₀ (x : CoordinateSpace d) : (Matrix.of fun α β ↦ S.a0Const α β +
        toZeroAtInftyCLM hs' (kmMatBessel₀ S hs0 (u t) α β) x).IsHermitian := by
      have hM : (Matrix.of fun α β ↦ S.a0Const α β +
          toZeroAtInftyCLM hs' (kmMatBessel₀ S hs0 (u t) α β) x) =
          S.mat₀ (kmRep hs0 (u t) x) := by
        ext α β; simp only [Matrix.of_apply, KmGlobalCoeff.mat₀_apply]
        rw [toZeroAtInftyCLM_kmMatBessel₀_apply]
      rw [hM]; exact S.hHerm₀ (kmRep hs0 (u t) x)
    exact (hasDerivWithinAt_kmWeightedEnergy S.a0Const hdB₀_deriv hHerm₀ htoLp).continuousWithinAt
  have hE_le_of_ball : ∀ t₁ ∈ Set.Icc 0 T,
      (∀ τ ∈ Set.Icc 0 t₁, ∑ α : Fin M, ‖u τ α‖ ^ 2 ≤ Rsq) →
      ∀ τ ∈ Set.Icc 0 t₁, kmHsEnergy S hs (u τ) ≤ E₀ + Φ * τ := by
    intro t₁ ht₁ hball
    have hsub : Set.Icc 0 t₁ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht₁.2
    have hgron := gronwall_of_hasDerivWithinAt (K := 0) (ε := Φ) (δ := E₀)
      (hE_cont.mono hsub) (by rw [hu0]) (fun τ hτ ↦ by
        have hτT : τ ∈ Set.Icc 0 T := hsub ⟨hτ.1, hτ.2.le⟩
        have hU_sqrt : ∀ α, ‖u τ α‖ ≤ Real.sqrt Rsq := fun α ↦ Real.le_sqrt_of_sq_le
          ((Finset.single_le_sum (f := fun β ↦ ‖u τ β‖ ^ 2) (fun β _ ↦ sq_nonneg _)
            (Finset.mem_univ α)).trans (hball τ ⟨hτ.1, hτ.2.le⟩))
        obtain ⟨dE, hdE, hdE_le⟩ := hderiv ε hε (Set.Icc 0 T) τ u (hu_deriv τ hτT) hU_sqrt
        exact ⟨dE, hdE.mono hsub, by linarith [le_max_left Φ₀ 1]⟩)
    intro τ hτ
    simpa [gronwallBound_K0, sub_zero] using hgron τ hτ
  have hball_all : ∀ t ∈ Set.Icc 0 T, ∑ α : Fin M, ‖u t α‖ ^ 2 ≤ Rsq := by
    by_contra hnot
    push Not at hnot
    let A : Set ℝ := {t ∈ Set.Icc 0 T | Rsq < ∑ α : Fin M, ‖u t α‖ ^ 2}
    have hA_ne : A.Nonempty := by obtain ⟨t, ht, hgt⟩ := hnot; exact ⟨t, ht, hgt⟩
    have hA_bdd : BddBelow A := ⟨0, fun _ ht ↦ ht.1.1⟩
    set tstar : ℝ := sInf A
    have htstar_mem : tstar ∈ Set.Icc 0 T :=
      ⟨le_csInf hA_ne fun _ ht ↦ ht.1.1,
        (csInf_le hA_bdd hA_ne.some_mem).trans hA_ne.some_mem.1.2⟩
    have htstar_ge : Rsq ≤ ∑ α : Fin M, ‖u tstar α‖ ^ 2 := by
      by_contra hlt; push Not at hlt
      have hcont := hnorm_sq_cont tstar htstar_mem
      rw [Metric.continuousWithinAt_iff] at hcont
      obtain ⟨δ, hδ, hδ_bd⟩ := hcont (Rsq - ∑ α, ‖u tstar α‖ ^ 2) (by linarith)
      obtain ⟨t₁, ht₁A, ht₁_lt⟩ := Real.lt_sInf_add_pos hA_ne hδ
      have hdist : dist t₁ tstar < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hA_bdd ht₁A))]; linarith
      have hclose := hδ_bd ht₁A.1 hdist
      rw [Real.dist_eq, abs_lt] at hclose
      linarith [ht₁A.2]
    have htstar_pos : 0 < tstar := by
      rcases eq_or_lt_of_le htstar_mem.1 with h0 | hpos
      · exfalso; rw [← h0, hu0] at htstar_ge; linarith
      · exact hpos
    have hball_tstar : ∀ τ ∈ Set.Icc 0 tstar, ∑ α : Fin M, ‖u τ α‖ ^ 2 ≤ Rsq := by
      intro τ hτ
      rcases eq_or_lt_of_le hτ.2 with rfl | hlt
      · by_contra hgt; push Not at hgt
        have hcont := hnorm_sq_cont tstar htstar_mem
        rw [Metric.continuousWithinAt_iff] at hcont
        obtain ⟨δ, hδ, hδ_bd⟩ := hcont (∑ α, ‖u tstar α‖ ^ 2 - Rsq) (by linarith)
        set τ' : ℝ := max 0 (tstar - δ / 2)
        have hτ'_lt : τ' < tstar := max_lt htstar_pos (by linarith)
        have hτ'_mem : τ' ∈ Set.Icc 0 T := ⟨le_max_left _ _, hτ'_lt.le.trans htstar_mem.2⟩
        have hτ'_le : ∑ α : Fin M, ‖u τ' α‖ ^ 2 ≤ Rsq := by
          by_contra hgt'
          exact not_lt_of_ge (csInf_le hA_bdd ⟨hτ'_mem, not_le.mp hgt'⟩) hτ'_lt
        have hdist : dist τ' tstar < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hτ'_lt)]
          linarith [le_max_right (0 : ℝ) (tstar - δ / 2)]
        have hclose := hδ_bd hτ'_mem hdist
        rw [Real.dist_eq, abs_lt] at hclose
        linarith
      · by_contra hgt; push Not at hgt
        exact not_lt_of_ge (csInf_le hA_bdd ⟨⟨hτ.1, hlt.le.trans htstar_mem.2⟩, hgt⟩) hlt
    have hE_tstar := hE_le_of_ball tstar htstar_mem hball_tstar tstar ⟨htstar_mem.1, le_rfl⟩
    have hΦt : Φ * tstar ≤ 1 :=
      (mul_le_mul_of_nonneg_left (htstar_mem.2.trans hT_le) hΦ_pos.le).trans
        (mul_one_div_cancel hΦ_pos.ne').le
    have hcoerc := le_kmHsEnergy S hs (u tstar)
    have hRsq_lo : 4 * (E₀ + 1) / S.c₀ ≤ Rsq := le_max_left _ _
    have hlt_Rsq : ∑ α : Fin M, ‖u tstar α‖ ^ 2 ≤ (E₀ + 1) / S.c₀ :=
      (le_div_iff₀' S.hc₀).mpr (by linarith)
    have h4 : (E₀ + 1) / S.c₀ < 4 * (E₀ + 1) / S.c₀ :=
      div_lt_div_of_pos_right (by linarith) S.hc₀
    linarith
  have hE_all := hE_le_of_ball T ⟨hT0, le_rfl⟩ hball_all
  intro t ht
  refine ⟨?_, hE_all t ht⟩
  have hΦt : Φ * t ≤ 1 :=
    (mul_le_mul_of_nonneg_left (ht.2.trans hT_le) hΦ_pos.le).trans
      (mul_one_div_cancel hΦ_pos.ne').le
  have hcoerc := le_kmHsEnergy S hs (u t)
  have hRsq_lo : 4 * (E₀ + 1) / S.c₀ ≤ Rsq := le_max_left _ _
  have hle_div : ∑ α : Fin M, ‖u t α‖ ^ 2 ≤ (E₀ + 1) / S.c₀ :=
    (le_div_iff₀' S.hc₀).mpr (by linarith [hE_all t ht])
  have hhalf : (E₀ + 1) / S.c₀ ≤ (4 * (E₀ + 1) / S.c₀) / 2 := by
    have : 0 ≤ (E₀ + 1) / S.c₀ := div_nonneg (by linarith) S.hc₀.le
    linarith [show (4 * (E₀ + 1) / S.c₀) / 2 = 2 * ((E₀ + 1) / S.c₀) by ring]
  linarith

end HsEnergy

end TauCeti
