/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.KatoMajdaBootstrap

/-!
# Unified `L²` Difference and Cauchy Estimates for Kato–Majda Systems

This module establishes the commutator-free `L²` difference / Cauchy estimate for any two
(mollified or unmollified, `ε, δ ≥ 0`) solutions of a globally localized symmetric hyperbolic
system `S : KmGlobalCoeff d M`:

* `TauCeti.kmMollFluxSub1`, `TauCeti.inclusion_kmMollFlux`,
  `TauCeti.kmApplyMatBessel_mat₀_inclusion_kmMollRhs`, `TauCeti.kmMollFluxSub1_zero`:
  `H^{s-1}` flux operator valid for all `ε ≥ 0`.
* `TauCeti.kmL2Energy`, `TauCeti.le_kmL2Energy`, `TauCeti.kmL2Energy_le`:
  weighted `L²` difference energy.
* `TauCeti.exists_km_l2_diff_estimate`: unified `L²` stability / Cauchy estimate with rate
  `O(ε^σ + δ^σ)` (`σ = min (s - 1) 1 > 0`), covering both the mollified Cauchy sequence and
  classical `L²` uniqueness at `ε = δ = 0`.
-/

public section

noncomputable section

open MeasureTheory FourierTransform Metric Filter Topology BesselPotentialSpace
open scoped ENNReal SchwartzMap BesselPotentialSpace ContDiff LineDeriv InnerProductSpace
  ZeroAtInfty

namespace TauCeti

section L2Cauchy

variable {d M : ℕ}

/-- `H^{s-1}` mollified spatial flux `∑_j J_ε^{s-1}(A_j(inc U) J_ε^{s-1}(∂_j U))`, valid for all
`ε ≥ 0` (at `ε = 0` it reduces to the unmollified spatial flux `∑_j A_j(inc U) ∂_j U`). -/
@[expose] def kmMollFluxSub1 (S : KmGlobalCoeff d M) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s) (ε : ℝ)
    (U : Fin M → H^{s}(CoordinateSpace d, ℂ)) : Fin M → H^{s - 1}(CoordinateSpace d, ℂ) :=
  fun α ↦ ∑ j : Fin d, kmMollCLM (s - 1) ε
    (kmApplyMatBessel (by linarith) (S.aConst j)
      (kmMatBessel S (by linarith) j (fun β ↦ inclusion (sub_le_self s zero_le_one) (U β)))
      (fun β ↦ kmMollCLM (s - 1) ε
        (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (U β))) α)

/-- Unfolding of `kmMollFluxSub1`. -/
@[simp]
theorem kmMollFluxSub1_apply (S : KmGlobalCoeff d M) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (ε : ℝ) (U : Fin M → H^{s}(CoordinateSpace d, ℂ)) (α : Fin M) :
    kmMollFluxSub1 S hs ε U α = ∑ j : Fin d, kmMollCLM (s - 1) ε
      (kmApplyMatBessel (by linarith) (S.aConst j)
        (kmMatBessel S (by linarith) j (fun β ↦ inclusion (sub_le_self s zero_le_one) (U β)))
        (fun β ↦ kmMollCLM (s - 1) ε
          (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (U β))) α) := rfl

/-- Inclusion of `kmMollFlux` into `H^{s-1}` equals `kmMollFluxSub1`. -/
theorem inclusion_kmMollFlux (S : KmGlobalCoeff d M) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (ε : ℝ) (hε : 0 < ε) (U : Fin M → H^{s}(CoordinateSpace d, ℂ)) (α : Fin M) :
    inclusion (sub_le_self s zero_le_one) (kmMollFlux S hs ε hε U α) =
      kmMollFluxSub1 S hs ε U α := by
  have hs1' : Module.finrank ℝ (CoordinateSpace d) < 2 * (s - 1) := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hle : s - 1 ≤ s := sub_le_self s zero_le_one
  rw [kmMollFlux_apply, kmMollFluxSub1_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inclusion_kmMollCLM hle, inclusion_kmApplyMatBessel (by linarith) hle]
  have hB : (fun p q ↦ inclusion hle (kmMatBessel S (by linarith) j U p q)) =
      kmMatBessel S (by linarith) j (fun β ↦ inclusion hle (U β)) := by
    funext p q; exact inclusion_besselCompS hs1' hle (S.hG0 j p q) U
  have hV : (fun β ↦ inclusion hle (kmMollLiftCLM s ε hε
        (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (U β)))) =
      fun β ↦ kmMollCLM (s - 1) ε
        (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (U β)) := by
    funext β; exact inclusion_kmMollLiftCLM s ε hε _
  rw [hB, hV]

/-- `H^{s-1}` identity for `kmMollRhs`: `A₀(U) (inc (kmMollRhs U)) = F(U) - kmMollFluxSub1 U`. -/
theorem kmApplyMatBessel_mat₀_inclusion_kmMollRhs (S : KmGlobalCoeff d M) {s : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) (ε : ℝ) (hε : 0 < ε)
    (U : Fin M → H^{s}(CoordinateSpace d, ℂ)) (α : Fin M) :
    kmApplyMatBessel (by linarith) S.a0Const
        (kmMatBessel₀ S (by linarith) (fun β ↦ inclusion (sub_le_self s zero_le_one) (U β)))
        (fun β ↦ inclusion (sub_le_self s zero_le_one) (kmMollRhs S hs ε hε U β)) α =
      kmVecBesselF S (by linarith) (fun β ↦ inclusion (sub_le_self s zero_le_one) (U β)) α -
        kmMollFluxSub1 S hs ε U α := by
  have hs1' : Module.finrank ℝ (CoordinateSpace d) < 2 * (s - 1) := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hle : s - 1 ≤ s := sub_le_self s zero_le_one
  have h0 := congrArg (inclusion hle) (congrFun (kmApplyMatBessel_mat₀_kmMollRhs S hs ε hε U) α)
  rw [inclusion_kmApplyMatBessel (by linarith) hle, map_sub, inclusion_kmMollFlux] at h0
  have hG0 : (fun p q ↦ inclusion hle (kmMatBessel₀ S (by linarith) U p q)) =
      kmMatBessel₀ S (by linarith) (fun β ↦ inclusion hle (U β)) := by
    funext p q; exact inclusion_besselCompS hs1' hle (S.hG₀0 p q) U
  have hF0 : inclusion hle (kmVecBesselF S (by linarith) U α) =
      kmVecBesselF S (by linarith) (fun β ↦ inclusion hle (U β)) α :=
    inclusion_besselCompS hs1' hle (S.hG_F0 α) U
  rwa [hG0, hF0] at h0

/-- At `ε = 0`, `kmMollFluxSub1` equals the unmollified spatial flux `∑_j A_j(U) ∂_j U`. -/
theorem kmMollFluxSub1_zero (S : KmGlobalCoeff d M) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (U : Fin M → H^{s}(CoordinateSpace d, ℂ)) (α : Fin M) :
    kmMollFluxSub1 S hs 0 U α = ∑ j : Fin d,
      kmApplyMatBessel (by linarith) (S.aConst j)
        (kmMatBessel S (by linarith) j (fun β ↦ inclusion (sub_le_self s zero_le_one) (U β)))
        (fun β ↦ besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (U β)) α := by
  simp [kmMollFluxSub1_apply, kmMollCLM_zero]

/-- Weighted `L²(ℝ^d, ℂ)^M` difference energy `Re ⟨W, A₀(U) W⟩_{L²}`. -/
@[expose] def kmL2Energy (S : KmGlobalCoeff d M) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (U W : Fin M → H^{s}(CoordinateSpace d, ℂ)) : ℝ :=
  kmWeightedEnergy S.a0Const
    (fun α β ↦ toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; linarith)
      (kmMatBessel₀ S (by linarith) U α β))
    (fun α ↦ (inclusion (by linarith [Nat.cast_nonneg (α := ℝ) d] : 0 ≤ s) (W α)).toLp)

/-- Unfolding of `kmL2Energy`. -/
@[simp]
theorem kmL2Energy_apply (S : KmGlobalCoeff d M) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (U W : Fin M → H^{s}(CoordinateSpace d, ℂ)) :
    kmL2Energy S hs U W = kmWeightedEnergy S.a0Const
      (fun α β ↦ toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; linarith)
        (kmMatBessel₀ S (by linarith) U α β))
      (fun α ↦ (inclusion (by linarith [Nat.cast_nonneg (α := ℝ) d] : 0 ≤ s) (W α)).toLp) := rfl

/-- Lower coercivity bound for `kmL2Energy`. -/
theorem le_kmL2Energy (S : KmGlobalCoeff d M) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (U W : Fin M → H^{s}(CoordinateSpace d, ℂ)) :
    let hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) d]
    S.c₀ * (∑ α : Fin M, ‖inclusion hs0 (W α)‖ ^ 2) ≤ kmL2Energy S hs U W := by
  intro hs0
  have hnorm : (∑ α : Fin M, ‖inclusion hs0 (W α)‖ ^ 2) =
      ∑ α : Fin M, ‖(inclusion hs0 (W α)).toLp‖ ^ 2 :=
    Finset.sum_congr rfl fun α _ ↦ by rw [BesselPotentialSpace.norm_toLp_eq]
  rw [hnorm, kmL2Energy_apply]
  refine le_kmWeightedEnergy S.a0Const _ (fun x v ↦ ?_) _
  have hM : (Matrix.of fun α β ↦ S.a0Const α β +
      toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; linarith)
        (kmMatBessel₀ S (by linarith) U α β) x) = S.mat₀ (kmRep (by linarith) U x) := by
    ext α β; simp only [Matrix.of_apply, KmGlobalCoeff.mat₀_apply]
    rw [toZeroAtInftyCLM_kmMatBessel₀_apply]
  rw [hM]; exact (S.hCoerc (kmRep (by linarith) U x) v).1

/-- Upper coercivity bound for `kmL2Energy`. -/
theorem kmL2Energy_le (S : KmGlobalCoeff d M) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (U W : Fin M → H^{s}(CoordinateSpace d, ℂ)) :
    let hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) d]
    kmL2Energy S hs U W ≤ S.C₀ * (∑ α : Fin M, ‖inclusion hs0 (W α)‖ ^ 2) := by
  intro hs0
  have hnorm : (∑ α : Fin M, ‖inclusion hs0 (W α)‖ ^ 2) =
      ∑ α : Fin M, ‖(inclusion hs0 (W α)).toLp‖ ^ 2 :=
    Finset.sum_congr rfl fun α _ ↦ by rw [BesselPotentialSpace.norm_toLp_eq]
  rw [hnorm, kmL2Energy_apply]
  refine kmWeightedEnergy_le S.a0Const _ (fun x v ↦ ?_) _
  have hM : (Matrix.of fun α β ↦ S.a0Const α β +
      toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; linarith)
        (kmMatBessel₀ S (by linarith) U α β) x) = S.mat₀ (kmRep (by linarith) U x) := by
    ext α β; simp only [Matrix.of_apply, KmGlobalCoeff.mat₀_apply]
    rw [toZeroAtInftyCLM_kmMatBessel₀_apply]
  rw [hM]; exact (S.hCoerc (kmRep (by linarith) U x) v).2

/-- Helper: `L²` Lipschitz bound for `(A(u) - A(v)) z` when `z ∈ H^{s-1}` is bounded. -/
private lemma norm_toLp_matDiff_le {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (G : Fin M → Fin M → 𝓢(kmStateSpace M, ℂ)) (hG0 : ∀ α β, G α β 0 = 0) :
    let hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) d]
    let hs1_0 : 0 ≤ s - 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (U V : Fin M → H^{s}(CoordinateSpace d, ℂ))
      (Z : Fin M → H^{s - 1}(CoordinateSpace d, ℂ)) (α : Fin M),
      ‖(inclusion hs1_0 (∑ β : Fin M,
          besselMul (by rw [finrank_euclideanSpace_fin]; linarith)
            (besselCompS (by rw [finrank_euclideanSpace_fin]; linarith) (G α β)
                (fun γ ↦ inclusion (sub_le_self s zero_le_one) (U γ)) -
              besselCompS (by rw [finrank_euclideanSpace_fin]; linarith) (G α β)
                (fun γ ↦ inclusion (sub_le_self s zero_le_one) (V γ)))
            (Z β))).toLp‖ ≤
        L * (∑ β : Fin M, ‖Z β‖) * ∑ γ : Fin M, ‖inclusion hs0 (U γ - V γ)‖ := by
  intro hs0 hs1_0
  have hs1' : Module.finrank ℝ (CoordinateSpace d) < 2 * (s - 1) := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hs' : Module.finrank ℝ (CoordinateSpace d) < 2 * s := by linarith
  have hle : s - 1 ≤ s := sub_le_self s zero_le_one
  choose Lg hLg0 hLg using fun α β : Fin M ↦
    exists_norm_toLp_besselCompS_sub_le (E := CoordinateSpace d) hs' (hG0 α β)
  set K_L : ℝ := ∑ α : Fin M, ∑ β : Fin M, Lg α β
  have hKL_nn : 0 ≤ K_L := Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun β _ ↦ hLg0 α β
  set Cinf1 : ℝ := ‖toZeroAtInftyCLM (E := CoordinateSpace d) (F := ℂ) hs1'‖
  refine ⟨Cinf1 * K_L, by positivity, fun U V Z α ↦ ?_⟩
  rw [map_sum, ← toLpₗᵢ_apply, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ β : Fin M, ‖(toLpₗᵢ (CoordinateSpace d) ℂ 0 2) (inclusion hs1_0 (besselMul hs1'
          (besselCompS hs1' (G α β) (fun γ ↦ inclusion hle (U γ)) -
            besselCompS hs1' (G α β) (fun γ ↦ inclusion hle (V γ))) (Z β)))‖
      ≤ ∑ β : Fin M, (Cinf1 * ‖Z β‖) * (K_L * ∑ γ : Fin M, ‖inclusion hs0 (U γ - V γ)‖) := by
        refine Finset.sum_le_sum fun β _ ↦ ?_
        rw [toLpₗᵢ_apply]
        have hcomm : (inclusion hs1_0 (besselMul hs1'
            (besselCompS hs1' (G α β) (fun γ ↦ inclusion hle (U γ)) -
              besselCompS hs1' (G α β) (fun γ ↦ inclusion hle (V γ))) (Z β))).toLp =
            c0MulLp (toZeroAtInftyCLM hs1' (Z β))
              ((inclusion hs0 (besselCompS hs' (G α β) U)).toLp -
                (inclusion hs0 (besselCompS hs' (G α β) V)).toLp) := by
          rw [besselMul_comm hs1']
          refine Lp.ext ?_
          have heqU : inclusion hs1_0
                (besselCompS hs1' (G α β) (fun γ ↦ inclusion hle (U γ))) =
              inclusion hs0 (besselCompS hs' (G α β) U) := by
            rw [← inclusion_besselCompS hs1' hle (hG0 α β) U,
              BesselPotentialSpace.inclusion_inclusion hle hs1_0]
          have heqV : inclusion hs1_0
                (besselCompS hs1' (G α β) (fun γ ↦ inclusion hle (V γ))) =
              inclusion hs0 (besselCompS hs' (G α β) V) := by
            rw [← inclusion_besselCompS hs1' hle (hG0 α β) V,
              BesselPotentialSpace.inclusion_inclusion hle hs1_0]
          have hsub_lp : (inclusion hs1_0
              (besselCompS hs1' (G α β) (fun γ ↦ inclusion hle (U γ)) -
                besselCompS hs1' (G α β) (fun γ ↦ inclusion hle (V γ)))).toLp =
              (inclusion hs0 (besselCompS hs' (G α β) U)).toLp -
                (inclusion hs0 (besselCompS hs' (G α β) V)).toLp := by
            rw [map_sub, toLp_sub, heqU, heqV]
          filter_upwards [ae_eq_toLp_inclusion_besselMul hs1' (Z β) _,
            coeFn_c0MulLp (toZeroAtInftyCLM hs1' (Z β))
              ((inclusion hs0 (besselCompS hs' (G α β) U)).toLp -
                (inclusion hs0 (besselCompS hs' (G α β) V)).toLp),
            ae_eq_toZeroAtInftyCLM hs1' (Z β)] with x h1 h2 h3
          rw [h1, h2, h3, hsub_lp]
        rw [hcomm]
        have hLg_le : Lg α β ≤ K_L :=
          (Finset.single_le_sum (f := Lg α) (fun q _ ↦ hLg0 α q) (Finset.mem_univ β)).trans
            (Finset.single_le_sum (f := fun p ↦ ∑ q, Lg p q)
              (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hLg0 p q) (Finset.mem_univ α))
        have hlip : ‖(inclusion hs0 (besselCompS hs' (G α β) U)).toLp -
            (inclusion hs0 (besselCompS hs' (G α β) V)).toLp‖ ≤
            K_L * ∑ γ : Fin M, ‖inclusion hs0 (U γ - V γ)‖ := by
          have h0 := hLg α β U V
          simp_rw [BesselPotentialSpace.norm_toLp_eq] at h0
          exact h0.trans (mul_le_mul_of_nonneg_right hLg_le
            (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
        exact (norm_c0MulLp_le _ _).trans (mul_le_mul ((toZeroAtInftyCLM hs1').le_opNorm (Z β))
          hlip (norm_nonneg _) (by positivity))
    _ = Cinf1 * K_L * (∑ β : Fin M, ‖Z β‖) * ∑ γ : Fin M, ‖inclusion hs0 (U γ - V γ)‖ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]; ring

/-- Elementary exponential upper bound for `gronwallBound` on `[0, T]`. -/
private lemma gronwallBound_le_mul_exp {C0 K Keps a b T t : ℝ} (hC0 : 0 ≤ C0) (hK : 0 ≤ K)
    (hKeps : 0 ≤ Keps) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    gronwallBound (C0 * a) K (Keps * b) t ≤
      max C0 (Keps * T) * Real.exp (K * T) * (a + b) := by
  have hT : 0 ≤ T := ht0.trans htT
  have hexp_mono : Real.exp (K * t) ≤ Real.exp (K * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT hK)
  have hM0 : 0 ≤ max C0 (Keps * T) := le_trans hC0 (le_max_left _ _)
  by_cases hK0 : K = 0
  · rw [hK0, gronwallBound_K0, zero_mul, Real.exp_zero, mul_one]
    have h1 : C0 * a ≤ max C0 (Keps * T) * a := mul_le_mul_of_nonneg_right (le_max_left _ _) ha
    have h2 : Keps * b * t ≤ max C0 (Keps * T) * b := by
      calc Keps * b * t = (Keps * t) * b := by ring
        _ ≤ max C0 (Keps * T) * b :=
            mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_left htT hKeps).trans (le_max_right _ _)) hb
    linarith
  · rw [gronwallBound_of_K_ne_0 hK0]
    have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    have hexp_sub : Real.exp (K * t) - 1 ≤ K * t * Real.exp (K * t) := by
      have h1 := Real.add_one_le_exp (-(K * t))
      have h2 : Real.exp (-(K * t)) * Real.exp (K * t) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos (K * t)]
    have h1 : C0 * a * Real.exp (K * t) ≤ max C0 (Keps * T) * Real.exp (K * T) * a := by
      calc C0 * a * Real.exp (K * t) = (C0 * Real.exp (K * t)) * a := by ring
        _ ≤ (max C0 (Keps * T) * Real.exp (K * T)) * a :=
            mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _) hexp_mono (Real.exp_pos _).le
              hM0) ha
    have h2 : Keps * b / K * (Real.exp (K * t) - 1) ≤
        max C0 (Keps * T) * Real.exp (K * T) * b := by
      calc Keps * b / K * (Real.exp (K * t) - 1)
          ≤ Keps * b / K * (K * t * Real.exp (K * t)) :=
            mul_le_mul_of_nonneg_left hexp_sub (by positivity)
        _ = (Keps * t * Real.exp (K * t)) * b := by field_simp [hKpos.ne']
        _ ≤ (max C0 (Keps * T) * Real.exp (K * T)) * b :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul ((mul_le_mul_of_nonneg_left htT hKeps).trans (le_max_right _ _))
                hexp_mono (Real.exp_pos _).le hM0) hb
    linarith

/-- Per-direction remainder in the `L²` difference identity. -/
private def kmL2DiffRj (S : KmGlobalCoeff d M) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s) (ε δ : ℝ)
    (U V : Fin M → H^{s}(CoordinateSpace d, ℂ)) (j : Fin d) (α : Fin M) :
    Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
  let hs1 : (d : ℝ) / 2 < s - 1 := by linarith
  let hs1_0 : 0 ≤ s - 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  let hs1' : Module.finrank ℝ (CoordinateSpace d) < 2 * (s - 1) := by
    rw [finrank_euclideanSpace_fin]; linarith
  let hle : s - 1 ≤ s := sub_le_self s zero_le_one
  let u1 : Fin M → H^{s - 1}(CoordinateSpace d, ℂ) := fun β ↦ inclusion hle (U β)
  let v1 : Fin M → H^{s - 1}(CoordinateSpace d, ℂ) := fun β ↦ inclusion hle (V β)
  let Du : Fin M → H^{s - 1}(CoordinateSpace d, ℂ) :=
    fun β ↦ besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (U β)
  let Dv : Fin M → H^{s - 1}(CoordinateSpace d, ℂ) :=
    fun β ↦ besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (V β)
  let Pu : Fin M → H^{s - 1}(CoordinateSpace d, ℂ) :=
    kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j u1)
      (fun β ↦ kmMollCLM (s - 1) ε (Du β))
  let Pv : Fin M → H^{s - 1}(CoordinateSpace d, ℂ) :=
    kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j v1)
      (fun β ↦ kmMollCLM (s - 1) δ (Dv β))
  (inclusion hs1_0 (kmMollCLM (s - 1) ε (Pu α) - Pu α)).toLp -
  (inclusion hs1_0 (kmMollCLM (s - 1) δ (Pv α) - Pv α)).toLp +
  (inclusion hs1_0 (kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j u1)
    (fun β ↦ kmMollCLM (s - 1) ε (Du β) - Du β) α)).toLp -
  (inclusion hs1_0 (kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j v1)
    (fun β ↦ kmMollCLM (s - 1) δ (Dv β) - Dv β) α)).toLp +
  (inclusion hs1_0 (∑ β : Fin M,
    besselMul hs1' (kmMatBessel S hs1 j u1 α β - kmMatBessel S hs1 j v1 α β) (Dv β))).toLp

/-- Total non-IBP remainder in the `L²` difference identity. -/
private def kmL2DiffRem (S : KmGlobalCoeff d M) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s) (ε δ : ℝ)
    (U V : Fin M → H^{s}(CoordinateSpace d, ℂ)) (dV : Fin M → H^{s - 1}(CoordinateSpace d, ℂ))
    (α : Fin M) : Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
  let hs1 : (d : ℝ) / 2 < s - 1 := by linarith
  let hs1_0 : 0 ≤ s - 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  let hs1' : Module.finrank ℝ (CoordinateSpace d) < 2 * (s - 1) := by
    rw [finrank_euclideanSpace_fin]; linarith
  let hle : s - 1 ≤ s := sub_le_self s zero_le_one
  let u1 : Fin M → H^{s - 1}(CoordinateSpace d, ℂ) := fun β ↦ inclusion hle (U β)
  let v1 : Fin M → H^{s - 1}(CoordinateSpace d, ℂ) := fun β ↦ inclusion hle (V β)
  (inclusion hs1_0 (kmVecBesselF S hs1 u1 α - kmVecBesselF S hs1 v1 α)).toLp -
  (inclusion hs1_0 (∑ β : Fin M,
    besselMul hs1' (kmMatBessel₀ S hs1 u1 α β - kmMatBessel₀ S hs1 v1 α β) (dV β))).toLp -
  ∑ j : Fin d, kmL2DiffRj S hs ε δ U V j α

/-- Algebraic splitting of `A₀(U) (dU - dV)` into `kmL2DiffRem` minus the transport sum
`∑_j A_j(U) ∂_j (U - V)` in `L²`. -/
private lemma km_l2_diff_mat_decomp (S : KmGlobalCoeff d M) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (ε δ : ℝ) (U V : Fin M → H^{s}(CoordinateSpace d, ℂ))
    (dU dV : Fin M → H^{s - 1}(CoordinateSpace d, ℂ))
    (hpde_u : ∀ α, kmApplyMatBessel (by linarith) S.a0Const
        (kmMatBessel₀ S (by linarith) (fun β ↦ inclusion (sub_le_self s zero_le_one) (U β)))
        dU α =
      kmVecBesselF S (by linarith) (fun β ↦ inclusion (sub_le_self s zero_le_one) (U β)) α -
      kmMollFluxSub1 S hs ε U α)
    (hpde_v : ∀ α, kmApplyMatBessel (by linarith) S.a0Const
        (kmMatBessel₀ S (by linarith) (fun β ↦ inclusion (sub_le_self s zero_le_one) (V β)))
        dV α =
      kmVecBesselF S (by linarith) (fun β ↦ inclusion (sub_le_self s zero_le_one) (V β)) α -
      kmMollFluxSub1 S hs δ V α) (α : Fin M) :
    have hs1_0 : 0 ≤ s - 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have hs0_gt : (d : ℝ) / 2 < s := by linarith
    have hs' : Module.finrank ℝ (CoordinateSpace d) < 2 * s := by
      rw [finrank_euclideanSpace_fin]; linarith
    have h1s : 1 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) d]
    kmMatMulLp S.a0Const (fun p q ↦ toZeroAtInftyCLM hs' (kmMatBessel₀ S hs0_gt U p q))
        (fun β ↦ (inclusion hs1_0 (dU β - dV β)).toLp) α =
      kmL2DiffRem S hs ε δ U V dV α - ∑ j : Fin d, kmMatMulLp (S.aConst j)
        (fun p q ↦ toZeroAtInftyCLM hs' (kmMatBessel S hs0_gt j U p q))
        (fun β ↦ (inclusion (sub_nonneg.mpr le_rfl)
          (besselLineDerivCLM 1 (EuclideanSpace.single j (1 : ℝ))
            (inclusion h1s (U β - V β)))).toLp) α := by
  intro hs1_0 hs0_gt hs' h1s
  have hs1 : (d : ℝ) / 2 < s - 1 := by linarith
  have hs1' : Module.finrank ℝ (CoordinateSpace d) < 2 * (s - 1) := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hle : s - 1 ≤ s := sub_le_self s zero_le_one
  let u1 : Fin M → H^{s - 1}(CoordinateSpace d, ℂ) := fun β ↦ inclusion hle (U β)
  let v1 : Fin M → H^{s - 1}(CoordinateSpace d, ℂ) := fun β ↦ inclusion hle (V β)
  let dw1 : Fin M → H^{s - 1}(CoordinateSpace d, ℂ) := fun β ↦ dU β - dV β
  let Du : Fin d → Fin M → H^{s - 1}(CoordinateSpace d, ℂ) :=
    fun j β ↦ besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (U β)
  let Dv : Fin d → Fin M → H^{s - 1}(CoordinateSpace d, ℂ) :=
    fun j β ↦ besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (V β)
  let Pu : Fin d → Fin M → H^{s - 1}(CoordinateSpace d, ℂ) := fun j ↦
    kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j u1)
      (fun β ↦ kmMollCLM (s - 1) ε (Du j β))
  let Pv : Fin d → Fin M → H^{s - 1}(CoordinateSpace d, ℂ) := fun j ↦
    kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j v1)
      (fun β ↦ kmMollCLM (s - 1) δ (Dv j β))
  have hB0_eq : (fun p q ↦ toZeroAtInftyCLM hs' (kmMatBessel₀ S hs0_gt U p q)) =
      fun p q ↦ toZeroAtInftyCLM hs1' (kmMatBessel₀ S hs1 u1 p q) := by
    funext p q
    rw [kmMatBessel₀_apply, kmMatBessel₀_apply,
      ← inclusion_besselCompS hs1' hle (S.hG₀0 p q) U, toZeroAtInftyCLM_inclusion hs1' hle]
  have hBj_eq (j : Fin d) :
      (fun p q ↦ toZeroAtInftyCLM hs' (kmMatBessel S hs0_gt j U p q)) =
      fun p q ↦ toZeroAtInftyCLM hs1' (kmMatBessel S hs1 j u1 p q) := by
    funext p q
    rw [kmMatBessel_apply, kmMatBessel_apply,
      ← inclusion_besselCompS hs1' hle (S.hG0 j p q) U, toZeroAtInftyCLM_inclusion hs1' hle]
  have hdw_eq (j : Fin d) (β : Fin M) :
      (inclusion (sub_nonneg.mpr le_rfl)
        (besselLineDerivCLM 1 (EuclideanSpace.single j (1 : ℝ))
          (inclusion h1s (U β - V β)))).toLp =
      (inclusion hs1_0 (Du j β - Dv j β)).toLp := by
    apply (Lp.fourierTransformₗᵢ (CoordinateSpace d) ℂ).injective
    apply Lp.ext
    have h1 := BesselPotentialSpace.fourier_inclusion_besselLineDerivCLM_ae_eq (s := 1) le_rfl
      (EuclideanSpace.single j (1 : ℝ)) (inclusion h1s (U β - V β))
    have h2 := BesselPotentialSpace.fourier_inclusion_besselLineDerivCLM_ae_eq (s := s) h1s
      (EuclideanSpace.single j (1 : ℝ)) (U β - V β)
    rw [BesselPotentialSpace.inclusion_inclusion h1s zero_le_one] at h1
    rw [map_sub] at h2
    filter_upwards [h1, h2] with ξ hξ1 hξ2
    exact hξ1.trans hξ2.symm
  have hA0_lp : kmMatMulLp S.a0Const (fun p q ↦ toZeroAtInftyCLM hs' (kmMatBessel₀ S hs0_gt U p q))
      (fun β ↦ (inclusion hs1_0 (dU β - dV β)).toLp) α =
      (inclusion hs1_0 (kmApplyMatBessel hs1 S.a0Const (kmMatBessel₀ S hs1 u1) dw1 α)).toLp := by
    rw [hB0_eq]
    exact (toLp_inclusion_kmApplyMatBessel hs1 S.a0Const (kmMatBessel₀ S hs1 u1) dw1 α).symm
  rw [hA0_lp]
  have hA0_id : kmApplyMatBessel hs1 S.a0Const (kmMatBessel₀ S hs1 u1) dw1 α =
      (kmApplyMatBessel hs1 S.a0Const (kmMatBessel₀ S hs1 u1) dU α -
        kmApplyMatBessel hs1 S.a0Const (kmMatBessel₀ S hs1 v1) dV α) -
      ∑ β : Fin M, besselMul hs1' (kmMatBessel₀ S hs1 u1 α β - kmMatBessel₀ S hs1 v1 α β)
        (dV β) := by
    simp only [kmApplyMatBessel_apply, dw1, smul_sub, map_sub, sub_apply,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by abel
  rw [hA0_id, hpde_u α, hpde_v α]
  have hfl_id (j : Fin d) :
      kmMollCLM (s - 1) ε (Pu j α) - kmMollCLM (s - 1) δ (Pv j α) =
      (kmMollCLM (s - 1) ε (Pu j α) - Pu j α) - (kmMollCLM (s - 1) δ (Pv j α) - Pv j α) +
      kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j u1)
        (fun β ↦ kmMollCLM (s - 1) ε (Du j β) - Du j β) α -
      kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j v1)
        (fun β ↦ kmMollCLM (s - 1) δ (Dv j β) - Dv j β) α +
      (∑ β : Fin M,
        besselMul hs1' (kmMatBessel S hs1 j u1 α β - kmMatBessel S hs1 j v1 α β) (Dv j β)) +
      kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j u1)
        (fun β ↦ Du j β - Dv j β) α := by
    have hlu : kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j u1)
        (fun β ↦ kmMollCLM (s - 1) ε (Du j β) - Du j β) α =
        Pu j α - kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j u1) (Du j) α := by
      simp only [kmApplyMatBessel_apply, Pu, smul_sub, map_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by abel
    have hlv : kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j v1)
        (fun β ↦ kmMollCLM (s - 1) δ (Dv j β) - Dv j β) α =
        Pv j α - kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j v1) (Dv j) α := by
      simp only [kmApplyMatBessel_apply, Pv, smul_sub, map_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by abel
    have hlw : kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j u1)
          (fun β ↦ Du j β - Dv j β) α +
        ∑ β : Fin M,
          besselMul hs1' (kmMatBessel S hs1 j u1 α β - kmMatBessel S hs1 j v1 α β) (Dv j β) =
        kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j u1) (Du j) α -
        kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j v1) (Dv j) α := by
      simp only [kmApplyMatBessel_apply, smul_sub, map_sub, sub_apply,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by abel
    rw [hlu, hlv]
    have hrearr : (kmMollCLM (s - 1) ε (Pu j α) - Pu j α) -
        (kmMollCLM (s - 1) δ (Pv j α) - Pv j α) +
        (Pu j α - kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j u1) (Du j) α) -
        (Pv j α - kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j v1) (Dv j) α) +
        (∑ β : Fin M,
          besselMul hs1' (kmMatBessel S hs1 j u1 α β - kmMatBessel S hs1 j v1 α β) (Dv j β)) +
        kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j u1) (fun β ↦ Du j β - Dv j β) α =
        (kmMollCLM (s - 1) ε (Pu j α) - kmMollCLM (s - 1) δ (Pv j α)) -
        (kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j u1) (Du j) α -
          kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j v1) (Dv j) α) +
        (kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j u1)
            (fun β ↦ Du j β - Dv j β) α +
          ∑ β : Fin M,
            besselMul hs1' (kmMatBessel S hs1 j u1 α β - kmMatBessel S hs1 j v1 α β) (Dv j β)) := by
      abel
    rw [hrearr, hlw]
    abel
  have htot_alg : ((kmVecBesselF S hs1 u1 α - kmMollFluxSub1 S hs ε U α) -
      (kmVecBesselF S hs1 v1 α - kmMollFluxSub1 S hs δ V α)) -
      ∑ β : Fin M, besselMul hs1' (kmMatBessel₀ S hs1 u1 α β - kmMatBessel₀ S hs1 v1 α β) (dV β) =
      (kmVecBesselF S hs1 u1 α - kmVecBesselF S hs1 v1 α) -
      (∑ β : Fin M, besselMul hs1' (kmMatBessel₀ S hs1 u1 α β - kmMatBessel₀ S hs1 v1 α β)
        (dV β)) -
      ∑ j : Fin d, (kmMollCLM (s - 1) ε (Pu j α) - kmMollCLM (s - 1) δ (Pv j α)) := by
    simp only [kmMollFluxSub1_apply, Finset.sum_sub_distrib, Pu, Pv, Du, Dv, u1, v1]; abel
  have htr_eq (j : Fin d) : kmMatMulLp (S.aConst j)
      (fun p q ↦ toZeroAtInftyCLM hs' (kmMatBessel S hs0_gt j U p q))
      (fun β ↦ (inclusion (sub_nonneg.mpr le_rfl)
        (besselLineDerivCLM 1 (EuclideanSpace.single j (1 : ℝ))
          (inclusion h1s (U β - V β)))).toLp) α =
      (inclusion hs1_0 (kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j u1)
        (fun β ↦ Du j β - Dv j β) α)).toLp := by
    rw [hBj_eq j]
    simp_rw [hdw_eq j]
    exact (toLp_inclusion_kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j u1) _ α).symm
  have hsum_lp (f : Fin d → H^{s - 1}(CoordinateSpace d, ℂ)) :
      (inclusion hs1_0 (∑ j : Fin d, f j)).toLp = ∑ j : Fin d, (inclusion hs1_0 (f j)).toLp := by
    rw [map_sum, ← toLpₗᵢ_apply, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ toLpₗᵢ_apply _
  rw [htot_alg, map_sub, map_sub, toLp_sub, toLp_sub, hsum_lp]
  simp_rw [htr_eq, hfl_id]
  have hrem_j (j : Fin d) : (inclusion hs1_0
      ((kmMollCLM (s - 1) ε (Pu j α) - Pu j α) - (kmMollCLM (s - 1) δ (Pv j α) - Pv j α) +
        kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j u1)
          (fun β ↦ kmMollCLM (s - 1) ε (Du j β) - Du j β) α -
        kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j v1)
          (fun β ↦ kmMollCLM (s - 1) δ (Dv j β) - Dv j β) α +
        (∑ β : Fin M,
          besselMul hs1' (kmMatBessel S hs1 j u1 α β - kmMatBessel S hs1 j v1 α β) (Dv j β)) +
        kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j u1)
          (fun β ↦ Du j β - Dv j β) α)).toLp =
      kmL2DiffRj S hs ε δ U V j α +
      (inclusion hs1_0 (kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j u1)
        (fun β ↦ Du j β - Dv j β) α)).toLp := by
    simp only [kmL2DiffRj, map_add, map_sub, toLp_add, toLp_sub, u1, v1, Du, Dv, Pu, Pv]
  simp_rw [hrem_j, Finset.sum_add_distrib]
  dsimp only [kmL2DiffRem, u1, v1]
  abel

/-- Integration-by-parts bound on the transport sum in the `L²` difference identity. -/
private lemma km_l2_diff_ibp_sum_le (S : KmGlobalCoeff d M) {s R Cgr : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) (hR : 0 ≤ R) (hCgr0 : 0 ≤ Cgr)
    (CGj : Fin d → Fin M → Fin M → ℝ) (hCGj0 : ∀ j α β, 0 ≤ CGj j α β)
    (hCgr : ∀ u : H^{s}(CoordinateSpace d, ℂ),
      kmGradBound (by rw [finrank_euclideanSpace_fin]; linarith) u ≤ Cgr * ‖u‖)
    (hCGj : ∀ j α β (U : Fin M → H^{s}(CoordinateSpace d, ℂ)),
      (∀ γ, ‖U γ‖ ≤ R) → ‖besselCompS (by rw [finrank_euclideanSpace_fin]; linarith)
        (S.G j α β) U‖ ≤ CGj j α β * ∑ γ, ‖U γ‖)
    (U W : Fin M → H^{s}(CoordinateSpace d, ℂ)) (hRu : ∀ α, ‖U α‖ ≤ R) :
    have hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have hs0_gt : (d : ℝ) / 2 < s := by linarith
    have hs' : Module.finrank ℝ (CoordinateSpace d) < 2 * s := by
      rw [finrank_euclideanSpace_fin]; linarith
    have h1s : 1 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) d]
    ∑ j : Fin d, (-2 * ∑ α : Fin M, (⟪(inclusion hs0 (W α)).toLp, kmMatMulLp (S.aConst j)
        (fun p q ↦ toZeroAtInftyCLM hs' (kmMatBessel S hs0_gt j U p q))
        (fun β ↦ (inclusion (sub_nonneg.mpr le_rfl)
          (besselLineDerivCLM 1 (EuclideanSpace.single j (1 : ℝ))
            (inclusion h1s (W β)))).toLp) α⟫_ℂ).re) ≤
      (∑ j : Fin d, ∑ α : Fin M, ∑ β : Fin M, Cgr * (CGj j α β * ((M : ℝ) * R))) *
        (∑ α : Fin M, ‖(inclusion hs0 (W α)).toLp‖ ^ 2) := by
  intro hs0 hs0_gt hs' h1s
  have hs1' : Module.finrank ℝ (CoordinateSpace d) < 2 * (s - 1) := by
    rw [finrank_euclideanSpace_fin]; linarith
  let W_H1 : Fin M → H^{1}(CoordinateSpace d, ℂ) := fun β ↦ inclusion h1s (W β)
  let w0 : Fin M → Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
    fun α ↦ (inclusion hs0 (W α)).toLp
  set S_w : ℝ := ∑ α : Fin M, ‖w0 α‖ ^ 2
  have hw0_eq (α : Fin M) : w0 α = (inclusion zero_le_one (W_H1 α)).toLp := by
    dsimp only [w0, W_H1]; rw [BesselPotentialSpace.inclusion_inclusion h1s zero_le_one]
  have hww_le (α β : Fin M) : ‖w0 α‖ * ‖w0 β‖ ≤ S_w := by
    have ha : ‖w0 α‖ ^ 2 ≤ S_w :=
      Finset.single_le_sum (f := fun γ ↦ ‖w0 γ‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ α)
    have hb : ‖w0 β‖ ^ 2 ≤ S_w :=
      Finset.single_le_sum (f := fun γ ↦ ‖w0 γ‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ β)
    nlinarith only [ha, hb, sq_nonneg (‖w0 α‖ - ‖w0 β‖)]
  calc ∑ j : Fin d, _
      ≤ ∑ j : Fin d, (∑ α : Fin M, ∑ β : Fin M,
          (Cgr * (CGj j α β * ((M : ℝ) * R))) * S_w) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hHermB : ∀ x : CoordinateSpace d, (Matrix.of fun α β ↦
            toZeroAtInftyCLM hs' (kmMatBessel S hs0_gt j U α β) x).IsHermitian := fun x ↦ by
          have hM : (Matrix.of fun α β ↦
              toZeroAtInftyCLM hs' (kmMatBessel S hs0_gt j U α β) x) =
              Matrix.of fun α β ↦ S.G j α β (kmStateEquiv M (kmRep hs0_gt U x)) := by
            ext α β; simp only [Matrix.of_apply]; rw [toZeroAtInftyCLM_kmMatBessel_apply]
          rw [hM]; exact S.isHermitian_G j (kmRep hs0_gt U x)
        have hibp := km_hermitian_ibp (by linarith : (d : ℝ) < 2 * (s - 1))
          (S.isHermitian_aConst j) hHermB j W_H1
        simp_rw [← hw0_eq] at hibp
        have hneg_eq : -2 * ∑ α : Fin M, (⟪w0 α, kmMatMulLp (S.aConst j)
            (fun p q ↦ toZeroAtInftyCLM hs' (kmMatBessel S hs0_gt j U p q))
            (fun β ↦ (inclusion (sub_nonneg.mpr le_rfl)
              (besselLineDerivCLM 1 (EuclideanSpace.single j (1 : ℝ)) (W_H1 β))).toLp) α⟫_ℂ).re =
            ∑ α : Fin M, ∑ β : Fin M, (⟪w0 α, c0MulLp (toZeroAtInftyCLM hs1'
              (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ))
                (kmMatBessel S hs0_gt j U α β))) (w0 β)⟫_ℂ).re := by linarith only [hibp]
        rw [hneg_eq]
        refine Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun β _ ↦ ?_
        have hre : (⟪w0 α, c0MulLp (toZeroAtInftyCLM hs1' (besselLineDerivCLM s
              (EuclideanSpace.single j (1 : ℝ)) (kmMatBessel S hs0_gt j U α β))) (w0 β)⟫_ℂ).re ≤
            ‖w0 α‖ * ‖c0MulLp (toZeroAtInftyCLM hs1' (besselLineDerivCLM s
              (EuclideanSpace.single j (1 : ℝ)) (kmMatBessel S hs0_gt j U α β))) (w0 β)‖ :=
          (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
        have hdB : ‖toZeroAtInftyCLM hs1' (besselLineDerivCLM s
            (EuclideanSpace.single j (1 : ℝ)) (kmMatBessel S hs0_gt j U α β))‖ ≤
            Cgr * (CGj j α β * ((M : ℝ) * R)) := by
          have h0 := norm_toZeroAtInftyCLM_lineDeriv_le_kmGradBound hs1'
            (EuclideanSpace.single j (1 : ℝ)) (kmMatBessel S hs0_gt j U α β)
          simp only [PiLp.norm_single, norm_one, mul_one] at h0
          exact h0.trans ((hCgr _).trans (mul_le_mul_of_nonneg_left
            ((hCGj j α β U hRu).trans (mul_le_mul_of_nonneg_left
              ((Finset.sum_le_sum fun γ _ ↦ hRu γ).trans (by simp)) (hCGj0 j α β))) hCgr0))
        calc (⟪w0 α, c0MulLp _ (w0 β)⟫_ℂ).re
            ≤ ‖w0 α‖ * (‖toZeroAtInftyCLM hs1' _‖ * ‖w0 β‖) :=
              hre.trans (mul_le_mul_of_nonneg_left (norm_c0MulLp_le _ _) (norm_nonneg _))
          _ = ‖toZeroAtInftyCLM hs1' _‖ * (‖w0 α‖ * ‖w0 β‖) := by ring
          _ ≤ (Cgr * (CGj j α β * ((M : ℝ) * R))) * S_w :=
              mul_le_mul hdB (hww_le α β) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                (mul_nonneg hCgr0 (mul_nonneg (hCGj0 j α β) (by positivity)))
    _ = (∑ j : Fin d, ∑ α : Fin M, ∑ β : Fin M, Cgr * (CGj j α β * ((M : ℝ) * R))) * S_w := by
        simp only [← Finset.sum_mul]

/-- Uniform `H^{s-1}` bound on `dU` for any solution of the mollified/classical `H^{s-1}` PDE on
the closed `H^s` ball of radius `R`. -/
private lemma exists_norm_dt_kmMollFluxSub1_le (S : KmGlobalCoeff d M) {s : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C_dt : ℝ, 0 ≤ C_dt ∧ ∀ (U : Fin M → H^{s}(CoordinateSpace d, ℂ))
      (dU : Fin M → H^{s - 1}(CoordinateSpace d, ℂ)), (∀ α, ‖U α‖ ≤ R) → ∀ η : ℝ,
      (∀ α, kmApplyMatBessel (by linarith) S.a0Const
          (kmMatBessel₀ S (by linarith) (fun β ↦ inclusion (sub_le_self s zero_le_one) (U β)))
          dU α =
        kmVecBesselF S (by linarith) (fun β ↦ inclusion (sub_le_self s zero_le_one) (U β)) α -
        kmMollFluxSub1 S hs η U α) →
      ∀ α, ‖dU α‖ ≤ C_dt := by
  have hs1 : (d : ℝ) / 2 < s - 1 := by linarith
  have hle : s - 1 ≤ s := sub_le_self s zero_le_one
  obtain ⟨Cinv, hCinv0, hCinv⟩ :=
    exists_norm_kmApplyMatBessel_ball_le (d := d) hs1 S.a0InvConst S.gInv R
  choose Cj hCj0 hCj using fun j : Fin d ↦
    exists_norm_kmApplyMatBessel_ball_le (d := d) hs1 (S.aConst j) (S.G j) R
  choose CF hCF0 hCF using fun α : Fin M ↦
    exists_norm_besselCompS_ball_le (d := d) hs1 (S.gF α) R
  set KF : ℝ := ∑ α : Fin M, CF α
  set KJ : ℝ := ∑ j : Fin d, Cj j
  have hKF0 : 0 ≤ KF := Finset.sum_nonneg fun α _ ↦ hCF0 α
  have hKJ0 : 0 ≤ KJ := Finset.sum_nonneg fun j _ ↦ hCj0 j
  set C_P : ℝ := KJ * ((M : ℝ) * (2 * Real.pi * R))
  have hC_P0 : 0 ≤ C_P := by positivity
  set C_dt : ℝ := Cinv * ((M : ℝ) * (KF * ((M : ℝ) * R) + C_P))
  refine ⟨C_dt, by positivity, fun U dU hU η hpde α ↦ ?_⟩
  have hU1 : ∀ β, ‖inclusion hle (U β)‖ ≤ R := fun β ↦
    (BesselPotentialSpace.norm_inclusion_apply_le hle (U β)).trans (hU β)
  have hderiv_bd (j : Fin d) (β : Fin M) :
      ‖besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (U β)‖ ≤ 2 * Real.pi * R := by
    have hnd : ‖besselLineDerivCLM (E := CoordinateSpace d) (F := ℂ) s
        (EuclideanSpace.single j (1 : ℝ))‖ ≤ 2 * Real.pi := by
      simpa using norm_besselLineDerivCLM_le (E := CoordinateSpace d) (F := ℂ) s
        (EuclideanSpace.single j (1 : ℝ))
    exact ((besselLineDerivCLM s _).le_opNorm (U β)).trans
      (mul_le_mul hnd (hU β) (norm_nonneg _) (by positivity))
  have hinv : dU = kmApplyMatBessel hs1 S.a0InvConst
      (kmMatBesselInv S hs1 (fun β ↦ inclusion hle (U β)))
      (fun β ↦ kmVecBesselF S hs1 (fun γ ↦ inclusion hle (U γ)) β -
        kmMollFluxSub1 S hs η U β) := by
    have h1 := kmApplyMatBessel_matInv_mat₀ S hs1 (fun β ↦ inclusion hle (U β)) dU
    have h2 : kmApplyMatBessel hs1 S.a0Const
        (kmMatBessel₀ S hs1 (fun β ↦ inclusion hle (U β))) dU =
        fun β ↦ kmVecBesselF S hs1 (fun γ ↦ inclusion hle (U γ)) β -
          kmMollFluxSub1 S hs η U β := funext hpde
    rw [h2] at h1; exact h1.symm
  rw [congrFun hinv α]
  refine (hCinv _ _ hU1 α).trans (mul_le_mul_of_nonneg_left ?_ hCinv0)
  refine (Finset.sum_le_sum (g := fun _ ↦ KF * ((M : ℝ) * R) + C_P) fun β _ ↦
    (norm_sub_le _ _).trans (add_le_add ?_ ?_)).trans_eq
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  · exact (hCF β _ hU1).trans (mul_le_mul
      (Finset.single_le_sum (f := CF) (fun γ _ ↦ hCF0 γ) (Finset.mem_univ β))
      ((Finset.sum_le_sum fun γ _ ↦ hU1 γ).trans (by simp))
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hKF0)
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
        (g := fun j ↦ Cj j * ((M : ℝ) * (2 * Real.pi * R))) fun j _ ↦
      (norm_kmMollCLM_apply_le (s - 1) η _).trans ?_).trans_eq (by rw [← Finset.sum_mul]))
    refine (hCj j _ _ hU1 β).trans (mul_le_mul_of_nonneg_left ?_ (hCj0 j))
    exact (Finset.sum_le_sum fun γ _ ↦ (norm_kmMollCLM_apply_le (s - 1) η _).trans
      (hderiv_bd j γ)).trans (by simp)

/-- Pointwise `L²` norm bound on the remainder `kmL2DiffRem` on the closed `H^s` ball of radius
`R` with `‖dV α‖ ≤ C_dt`. -/
private lemma exists_norm_kmL2DiffRem_le (S : KmGlobalCoeff d M) {s : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) {R C_dt : ℝ} (hR : 0 ≤ R) (hCdt : 0 ≤ C_dt) :
    let hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) d]
    ∃ K_lin K_err : ℝ, 0 ≤ K_lin ∧ 0 ≤ K_err ∧ ∀ (ε δ : ℝ), 0 ≤ ε → 0 ≤ δ →
      ∀ (U V : Fin M → H^{s}(CoordinateSpace d, ℂ))
        (dV : Fin M → H^{s - 1}(CoordinateSpace d, ℂ)),
        (∀ α, ‖U α‖ ≤ R) → (∀ α, ‖V α‖ ≤ R) → (∀ α, ‖dV α‖ ≤ C_dt) → ∀ α : Fin M,
          ‖kmL2DiffRem S hs ε δ U V dV α‖ ≤
            K_lin * (∑ γ : Fin M, ‖(inclusion hs0 (U γ - V γ)).toLp‖) +
              K_err * (ε ^ min (s - 1) 1 + δ ^ min (s - 1) 1) := by
  intro hs0
  have hs1 : (d : ℝ) / 2 < s - 1 := by linarith
  have hs0_gt : (d : ℝ) / 2 < s := by linarith
  have hs1_0 : 0 ≤ s - 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hs1' : Module.finrank ℝ (CoordinateSpace d) < 2 * (s - 1) := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hs' : Module.finrank ℝ (CoordinateSpace d) < 2 * s := by linarith
  have hle : s - 1 ≤ s := sub_le_self s zero_le_one
  set σ : ℝ := min (s - 1) 1
  have hσ0 : 0 ≤ σ := le_min hs1_0 zero_le_one
  have hσ1 : σ ≤ 1 := min_le_right _ _
  have hσ_le : σ ≤ s - 1 := min_le_left _ _
  choose Cj hCj0 hCj using fun j : Fin d ↦
    exists_norm_kmApplyMatBessel_ball_le (d := d) hs1 (S.aConst j) (S.G j) R
  choose CGj hCGj0 hCGj using fun (j : Fin d) (α β : Fin M) ↦
    exists_norm_besselCompS_ball_le (d := d) hs0_gt (S.G j α β) R
  choose LF hLF0 hLF using fun α : Fin M ↦
    exists_norm_toLp_besselCompS_sub_le (E := CoordinateSpace d) hs' (S.hG_F0 α)
  obtain ⟨L0_m, hL0_m0, hL0_m⟩ := norm_toLp_matDiff_le (d := d) hs S.G₀ S.hG₀0
  choose Lj_m hLj_m0 hLj_m using fun j : Fin d ↦
    norm_toLp_matDiff_le (d := d) hs (S.G j) (S.hG0 j)
  set Cinf : ℝ := ‖toZeroAtInftyCLM (E := CoordinateSpace d) (F := ℂ) hs'‖
  have hCinf_nn : 0 ≤ Cinf := norm_nonneg _
  set KJ : ℝ := ∑ j : Fin d, Cj j
  have hKJ0 : 0 ≤ KJ := Finset.sum_nonneg fun j _ ↦ hCj0 j
  set C_P : ℝ := KJ * ((M : ℝ) * (2 * Real.pi * R))
  have hC_P0 : 0 ≤ C_P := by positivity
  set K_LF : ℝ := ∑ α : Fin M, LF α
  set K_Ljm : ℝ := ∑ j : Fin d, Lj_m j
  have hK_LF0 : 0 ≤ K_LF := Finset.sum_nonneg fun α _ ↦ hLF0 α
  have hK_Ljm0 : 0 ≤ K_Ljm := Finset.sum_nonneg fun j _ ↦ hLj_m0 j
  set K_A : ℝ := ∑ j : Fin d, ∑ α : Fin M, ∑ β : Fin M,
    (‖S.aConst j α β‖ + Cinf * (CGj j α β * ((M : ℝ) * R)))
  have hK_A0 : 0 ≤ K_A := Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun α _ ↦
    Finset.sum_nonneg fun β _ ↦ add_nonneg (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (mul_nonneg (hCGj0 j α β) (by positivity)))
  set K_lin : ℝ := K_LF + L0_m * ((M : ℝ) * C_dt) + K_Ljm * ((M : ℝ) * (2 * Real.pi * R))
  set K_err : ℝ := C_P + K_A * ((M : ℝ) * (2 * Real.pi * R))
  refine ⟨K_lin, K_err, by positivity, by positivity, fun ε δ hε hδ U V dV hRu hRv hdv_le α ↦ ?_⟩
  let u1 : Fin M → H^{s - 1}(CoordinateSpace d, ℂ) := fun β ↦ inclusion hle (U β)
  let v1 : Fin M → H^{s - 1}(CoordinateSpace d, ℂ) := fun β ↦ inclusion hle (V β)
  have hderiv_bd (W : Fin M → H^{s}(CoordinateSpace d, ℂ)) (hW : ∀ β, ‖W β‖ ≤ R)
      (j : Fin d) (β : Fin M) :
      ‖besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (W β)‖ ≤ 2 * Real.pi * R := by
    have hnd : ‖besselLineDerivCLM (E := CoordinateSpace d) (F := ℂ) s
        (EuclideanSpace.single j (1 : ℝ))‖ ≤ 2 * Real.pi := by
      simpa using norm_besselLineDerivCLM_le (E := CoordinateSpace d) (F := ℂ) s
        (EuclideanSpace.single j (1 : ℝ))
    exact ((besselLineDerivCLM s _).le_opNorm (W β)).trans
      (mul_le_mul hnd (hW β) (norm_nonneg _) (by positivity))
  have hP_bd (W : Fin M → H^{s}(CoordinateSpace d, ℂ)) (hW : ∀ β, ‖W β‖ ≤ R) (η : ℝ)
      (j : Fin d) :
      ‖kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j (fun β ↦ inclusion hle (W β)))
        (fun β ↦ kmMollCLM (s - 1) η
          (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (W β))) α‖ ≤
        Cj j * ((M : ℝ) * (2 * Real.pi * R)) := by
    have hW1 : ∀ β, ‖inclusion hle (W β)‖ ≤ R := fun β ↦
      (BesselPotentialSpace.norm_inclusion_apply_le hle (W β)).trans (hW β)
    refine (hCj j _ _ hW1 α).trans (mul_le_mul_of_nonneg_left ?_ (hCj0 j))
    exact (Finset.sum_le_sum fun β _ ↦ (norm_kmMollCLM_apply_le (s - 1) η _).trans
      (hderiv_bd W hW j β)).trans (by simp)
  have hsub_moll (η : ℝ) (hη : 0 ≤ η) (z : H^{s - 1}(CoordinateSpace d, ℂ)) :
      ‖(inclusion hs1_0 (kmMollCLM (s - 1) η z - z)).toLp‖ ≤ η ^ σ * ‖z‖ := by
    rw [norm_toLp_eq, map_sub, inclusion_kmMollCLM hs1_0, norm_sub_rev]
    have hinc : inclusion hs1_0 z = inclusion hσ0 (inclusion hσ_le z) :=
      (BesselPotentialSpace.inclusion_inclusion hσ_le hσ0 z).symm
    rw [hinc]
    exact (norm_sub_kmMollCLM_zero_le hσ0 hσ1 hη (inclusion hσ_le z)).trans
      (mul_le_mul_of_nonneg_left (BesselPotentialSpace.norm_inclusion_apply_le hσ_le z)
        (Real.rpow_nonneg hη σ))
  have hmat_moll_bd (W : Fin M → H^{s}(CoordinateSpace d, ℂ)) (hW : ∀ β, ‖W β‖ ≤ R)
      (η : ℝ) (hη : 0 ≤ η) (j : Fin d) :
      ‖(inclusion hs1_0 (kmApplyMatBessel hs1 (S.aConst j)
        (kmMatBessel S hs1 j (fun β ↦ inclusion hle (W β)))
        (fun β ↦ kmMollCLM (s - 1) η
            (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (W β)) -
          besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (W β)) α)).toLp‖ ≤
        (∑ p : Fin M, ∑ q : Fin M,
          (‖S.aConst j p q‖ + Cinf * (CGj j p q * ((M : ℝ) * R)))) *
          ((M : ℝ) * (2 * Real.pi * R)) * η ^ σ := by
    rw [toLp_inclusion_kmApplyMatBessel hs1, kmMatMulLp_apply]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun _ ↦ (∑ p : Fin M, ∑ q : Fin M,
          (‖S.aConst j p q‖ + Cinf * (CGj j p q * ((M : ℝ) * R)))) *
          (η ^ σ * (2 * Real.pi * R))) fun β _ ↦ ?_).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))
    have hBj : ‖toZeroAtInftyCLM hs1'
        (kmMatBessel S hs1 j (fun γ ↦ inclusion hle (W γ)) α β)‖ ≤
        Cinf * (CGj j α β * ((M : ℝ) * R)) := by
      rw [kmMatBessel_apply, ← inclusion_besselCompS hs1' hle (S.hG0 j α β) W,
        toZeroAtInftyCLM_inclusion hs1' hle]
      exact ((toZeroAtInftyCLM hs').le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((hCGj j α β W hW).trans (mul_le_mul_of_nonneg_left
          ((Finset.sum_le_sum fun γ _ ↦ hW γ).trans_eq
            (show (∑ _ : Fin M, R) = (M : ℝ) * R by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
          (hCGj0 j α β)))
        (norm_nonneg _))
    have hdm : ‖(inclusion hs1_0 (kmMollCLM (s - 1) η
        (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (W β)) -
        besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (W β))).toLp‖ ≤
        η ^ σ * (2 * Real.pi * R) :=
      (hsub_moll η hη _).trans (mul_le_mul_of_nonneg_left (hderiv_bd W hW j β)
        (Real.rpow_nonneg hη σ))
    have hnn (p q : Fin M) : 0 ≤ ‖S.aConst j p q‖ + Cinf * (CGj j p q * ((M : ℝ) * R)) :=
      add_nonneg (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (mul_nonneg (hCGj0 j p q) (by positivity)))
    have hle_sum : ‖S.aConst j α β‖ + Cinf * (CGj j α β * ((M : ℝ) * R)) ≤
        ∑ p : Fin M, ∑ q : Fin M,
          (‖S.aConst j p q‖ + Cinf * (CGj j p q * ((M : ℝ) * R))) :=
      (Finset.single_le_sum
        (f := fun q ↦ ‖S.aConst j α q‖ + Cinf * (CGj j α q * ((M : ℝ) * R)))
        (fun q _ ↦ hnn α q) (Finset.mem_univ β)).trans
        (Finset.single_le_sum (f := fun p ↦ ∑ q, (‖S.aConst j p q‖ +
          Cinf * (CGj j p q * ((M : ℝ) * R))))
          (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hnn p q) (Finset.mem_univ α))
    calc ‖S.aConst j α β • _ + c0MulLp _ _‖
        ≤ ‖S.aConst j α β‖ * ‖(inclusion hs1_0 _).toLp‖ +
            ‖toZeroAtInftyCLM hs1' _‖ * ‖(inclusion hs1_0 _).toLp‖ :=
          (norm_add_le _ _).trans (add_le_add (by rw [norm_smul]) (norm_c0MulLp_le _ _))
      _ = (‖S.aConst j α β‖ + ‖toZeroAtInftyCLM hs1' _‖) * ‖(inclusion hs1_0 _).toLp‖ := by
          ring
      _ ≤ (∑ p : Fin M, ∑ q : Fin M,
            (‖S.aConst j p q‖ + Cinf * (CGj j p q * ((M : ℝ) * R)))) *
            (η ^ σ * (2 * Real.pi * R)) :=
          mul_le_mul ((add_le_add le_rfl hBj).trans hle_sum) hdm (norm_nonneg _)
            (Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hnn p q)
  have hF_bd : ‖(inclusion hs1_0 (kmVecBesselF S hs1 u1 α - kmVecBesselF S hs1 v1 α)).toLp‖ ≤
      K_LF * ∑ γ : Fin M, ‖(inclusion hs0 (U γ - V γ)).toLp‖ := by
    have heq : (inclusion hs1_0 (kmVecBesselF S hs1 u1 α - kmVecBesselF S hs1 v1 α)).toLp =
        (inclusion hs0 (besselCompS hs' (S.gF α) U)).toLp -
          (inclusion hs0 (besselCompS hs' (S.gF α) V)).toLp := by
      rw [map_sub, toLp_sub, kmVecBesselF_apply, kmVecBesselF_apply,
        ← inclusion_besselCompS hs1' hle (S.hG_F0 α) U,
        ← inclusion_besselCompS hs1' hle (S.hG_F0 α) V,
        BesselPotentialSpace.inclusion_inclusion hle hs1_0,
        BesselPotentialSpace.inclusion_inclusion hle hs1_0]
    rw [heq]
    exact (hLF α U V).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := LF) (fun β _ ↦ hLF0 β) (Finset.mem_univ α))
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  have hA0_bd : ‖(inclusion hs1_0 (∑ β : Fin M, besselMul hs1'
      (kmMatBessel₀ S hs1 u1 α β - kmMatBessel₀ S hs1 v1 α β) (dV β))).toLp‖ ≤
      L0_m * ((M : ℝ) * C_dt) * ∑ γ : Fin M, ‖(inclusion hs0 (U γ - V γ)).toLp‖ := by
    have h0 := hL0_m U V dV α
    simp_rw [← norm_toLp_eq (inclusion hs0 _)] at h0
    exact h0.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum fun β _ ↦ hdv_le β).trans
          (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              exact le_rfl)) hL0_m0)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  have hsum_j : ‖∑ j : Fin d, kmL2DiffRj S hs ε δ U V j α‖ ≤
      K_Ljm * ((M : ℝ) * (2 * Real.pi * R)) * (∑ γ : Fin M, ‖(inclusion hs0 (U γ - V γ)).toLp‖) +
        K_err * (ε ^ σ + δ ^ σ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j : Fin d, ‖kmL2DiffRj S hs ε δ U V j α‖
        ≤ ∑ j : Fin d, (Cj j * ((M : ℝ) * (2 * Real.pi * R)) * (ε ^ σ + δ ^ σ) +
            (∑ p : Fin M, ∑ q : Fin M,
              (‖S.aConst j p q‖ + Cinf * (CGj j p q * ((M : ℝ) * R)))) *
              ((M : ℝ) * (2 * Real.pi * R)) * (ε ^ σ + δ ^ σ) +
            Lj_m j * ((M : ℝ) * (2 * Real.pi * R)) *
              (∑ γ : Fin M, ‖(inclusion hs0 (U γ - V γ)).toLp‖)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hp1 := (hsub_moll ε hε _).trans
            (mul_le_mul_of_nonneg_left (hP_bd U hRu ε j) (Real.rpow_nonneg hε σ))
          have hp2 := (hsub_moll δ hδ _).trans
            (mul_le_mul_of_nonneg_left (hP_bd V hRv δ j) (Real.rpow_nonneg hδ σ))
          have hm1 := hmat_moll_bd U hRu ε hε j
          have hm2 := hmat_moll_bd V hRv δ hδ j
          have hdiff_j : ‖(inclusion hs1_0 (∑ β : Fin M, besselMul hs1'
              (kmMatBessel S hs1 j u1 α β - kmMatBessel S hs1 j v1 α β)
                (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (V β)))).toLp‖ ≤
              Lj_m j * ((M : ℝ) * (2 * Real.pi * R)) *
                ∑ γ : Fin M, ‖(inclusion hs0 (U γ - V γ)).toLp‖ := by
            have h0 := hLj_m j U V
              (fun β ↦ besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (V β)) α
            simp_rw [← norm_toLp_eq (inclusion hs0 _)] at h0
            exact h0.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                ((Finset.sum_le_sum fun β _ ↦ hderiv_bd V hRv j β).trans (by simp))
                (hLj_m0 j))
              (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
          dsimp only [kmL2DiffRj]
          have htri := (norm_add_le _ _).trans (add_le_add
            ((norm_sub_le _ _).trans (add_le_add
              ((norm_add_le _ _).trans (add_le_add
                ((norm_sub_le _ _).trans (add_le_add hp1 hp2)) hm1)) hm2)) hdiff_j)
          exact htri.trans_eq (by ring)
      _ = K_Ljm * ((M : ℝ) * (2 * Real.pi * R)) *
            (∑ γ : Fin M, ‖(inclusion hs0 (U γ - V γ)).toLp‖) +
            K_err * (ε ^ σ + δ ^ σ) := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_mul, K_Ljm, K_err, C_P, KJ, K_A]; ring
  dsimp only [kmL2DiffRem]
  calc _ ≤ K_LF * ∑ γ, ‖(inclusion hs0 (U γ - V γ)).toLp‖ +
          L0_m * ((M : ℝ) * C_dt) * ∑ γ, ‖(inclusion hs0 (U γ - V γ)).toLp‖ +
          (K_Ljm * ((M : ℝ) * (2 * Real.pi * R)) *
            ∑ γ, ‖(inclusion hs0 (U γ - V γ)).toLp‖ + K_err * (ε ^ σ + δ ^ σ)) :=
        ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans
          (add_le_add (add_le_add hF_bd hA0_bd) hsum_j)
    _ = K_lin * (∑ γ : Fin M, ‖(inclusion hs0 (U γ - V γ)).toLp‖) + K_err * (ε ^ σ + δ ^ σ) := by
        simp only [K_lin]; ring

/-- **Unified `L²` difference / Cauchy estimate** for any `ε, δ ≥ 0` (covering both the mollified
Cauchy rate `O(ε^σ + δ^σ)` with `σ = min (s - 1) 1 > 0` and classical `L²` uniqueness/stability at
`ε = δ = 0`). -/
theorem exists_km_l2_diff_estimate (S : KmGlobalCoeff d M) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    {R T : ℝ} (hR : 0 ≤ R) :
    let hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) d]
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε δ : ℝ), 0 ≤ ε → 0 ≤ δ →
      ∀ (u v : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ))
        (du dv : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ)),
        (∀ t ∈ Set.Icc 0 T, ∀ α, ‖u t α‖ ≤ R ∧ ‖v t α‖ ≤ R) →
        (∀ t ∈ Set.Icc 0 T, ∀ α,
          HasDerivWithinAt (fun τ ↦ inclusion (sub_le_self s zero_le_one) (u τ α))
            (du t α) (Set.Icc 0 T) t ∧
          HasDerivWithinAt (fun τ ↦ inclusion (sub_le_self s zero_le_one) (v τ α))
            (dv t α) (Set.Icc 0 T) t) →
        (∀ t ∈ Set.Icc 0 T, ∀ α,
          kmApplyMatBessel (by linarith) S.a0Const
              (kmMatBessel₀ S (by linarith)
                (fun β ↦ inclusion (sub_le_self s zero_le_one) (u t β)))
              (du t) α =
            kmVecBesselF S (by linarith)
              (fun β ↦ inclusion (sub_le_self s zero_le_one) (u t β)) α -
            kmMollFluxSub1 S hs ε (u t) α) →
        (∀ t ∈ Set.Icc 0 T, ∀ α,
          kmApplyMatBessel (by linarith) S.a0Const
              (kmMatBessel₀ S (by linarith)
                (fun β ↦ inclusion (sub_le_self s zero_le_one) (v t β)))
              (dv t) α =
            kmVecBesselF S (by linarith)
              (fun β ↦ inclusion (sub_le_self s zero_le_one) (v t β)) α -
            kmMollFluxSub1 S hs δ (v t) α) →
        ∀ t ∈ Set.Icc 0 T,
          (∑ α : Fin M, ‖inclusion hs0 (u t α - v t α)‖ ^ 2) ≤
            C * ((∑ α : Fin M, ‖inclusion hs0 (u 0 α - v 0 α)‖ ^ 2) +
              (ε ^ min (s - 1) 1 + δ ^ min (s - 1) 1) ^ 2) := by
  intro hs0
  have hs0_gt : (d : ℝ) / 2 < s := by linarith
  have hs1_0 : 0 ≤ s - 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hs1' : Module.finrank ℝ (CoordinateSpace d) < 2 * (s - 1) := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hs' : Module.finrank ℝ (CoordinateSpace d) < 2 * s := by linarith
  have hle : s - 1 ≤ s := sub_le_self s zero_le_one
  have h1s : 1 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) d]
  set σ : ℝ := min (s - 1) 1
  obtain ⟨C_dt, hC_dt0, hdt_bd⟩ := exists_norm_dt_kmMollFluxSub1_le S hs hR
  obtain ⟨K_lin, K_err, hKlin0, hKerr0, hRem_bd⟩ := exists_norm_kmL2DiffRem_le S hs hR hC_dt0
  choose CGj hCGj0 hCGj using fun (j : Fin d) (α β : Fin M) ↦
    exists_norm_besselCompS_ball_le (d := d) hs0_gt (S.G j α β) R
  obtain ⟨Cgr, hCgr0, hCgr⟩ := exists_kmGradBound_le_mul_norm (E := CoordinateSpace d) hs1'
  set Cinf1 : ℝ := ‖toZeroAtInftyCLM (E := CoordinateSpace d) (F := ℂ) hs1'‖
  set Ceq : ℝ := ‖(kmStateEquiv M : (Fin M → ℂ) →L[ℝ] kmStateSpace M)‖
  have hCinf1_nn : 0 ≤ Cinf1 := norm_nonneg _
  have hCeq_nn : 0 ≤ Ceq := norm_nonneg _
  set L0_d : ℝ := ∑ α : Fin M, ∑ β : Fin M, SchwartzMap.seminorm ℝ 0 1 (S.G₀ α β)
  have hL0_d0 : 0 ≤ L0_d :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _
  set K_dB : ℝ := L0_d * Ceq * ((M : ℝ) * (Cinf1 * C_dt))
  have hK_dB0 : 0 ≤ K_dB := by positivity
  set K_ibp : ℝ := ∑ j : Fin d, ∑ α : Fin M, ∑ β : Fin M, (Cgr * (CGj j α β * ((M : ℝ) * R)))
  have hK_ibp0 : 0 ≤ K_ibp := Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun α _ ↦
    Finset.sum_nonneg fun β _ ↦ mul_nonneg hCgr0 (mul_nonneg (hCGj0 j α β) (by positivity))
  set K_gr : ℝ := (K_dB + 2 * (M : ℝ) * K_lin + K_ibp + 1) / S.c₀
  set K_eps : ℝ := (M : ℝ) * K_err ^ 2
  have hKgr0 : 0 ≤ K_gr := div_nonneg (by positivity) S.hc₀.le
  have hKeps0 : 0 ≤ K_eps := by positivity
  have hSC0 : 0 ≤ S.C₀ := le_trans S.hc₀.le S.hcC
  set C_tot : ℝ := (max S.C₀ (K_eps * T) * Real.exp (K_gr * T)) / S.c₀
  refine ⟨C_tot, div_nonneg (mul_nonneg (le_trans hSC0 (le_max_left _ _)) (Real.exp_pos _).le)
    S.hc₀.le, fun ε δ hε hδ u v du dv hRuv hderiv hpde_u hpde_v ↦ ?_⟩
  let W : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ) := fun τ α ↦ u τ α - v τ α
  let w0 : ℝ → Fin M → Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
    fun τ α ↦ (inclusion hs0 (W τ α)).toLp
  have hw0_deriv (t : ℝ) (ht : t ∈ Set.Icc 0 T) (α : Fin M) :
      HasDerivWithinAt (fun τ ↦ w0 τ α) (inclusion hs1_0 (du t α - dv t α)).toLp
        (Set.Icc 0 T) t := by
    let L : H^{s - 1}(CoordinateSpace d, ℂ) →L[ℝ]
        Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
      ((toLpₗᵢ (CoordinateSpace d) ℂ 0 2).toLinearIsometry.toContinuousLinearMap ∘L
        inclusion hs1_0).restrictScalars ℝ
    have hL (z : H^{s - 1}(CoordinateSpace d, ℂ)) : L z = (inclusion hs1_0 z).toLp :=
      BesselPotentialSpace.toLpₗᵢ_apply (inclusion hs1_0 z)
    have hsub := L.hasFDerivAt.comp_hasDerivWithinAt t ((hderiv t ht α).1.sub (hderiv t ht α).2)
    have hfun : (L ∘ ((fun τ ↦ inclusion hle (u τ α)) - fun τ ↦ inclusion hle (v τ α))) =
        fun τ ↦ w0 τ α := by
      ext τ; rw [Function.comp_apply, Pi.sub_apply, hL]; dsimp only [w0, W]
      rw [← map_sub, BesselPotentialSpace.inclusion_inclusion hle hs1_0]
    rwa [hfun, hL] at hsub
  have hE_deriv (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      ∃ dE : ℝ, HasDerivWithinAt (fun τ ↦ kmL2Energy S hs (u τ) (W τ)) dE (Set.Icc 0 T) t ∧
        dE ≤ K_gr * kmL2Energy S hs (u t) (W t) + K_eps * (ε ^ σ + δ ^ σ) ^ 2 := by
    have hRu : ∀ α, ‖u t α‖ ≤ R := fun α ↦ (hRuv t ht α).1
    have hRv : ∀ α, ‖v t α‖ ≤ R := fun α ↦ (hRuv t ht α).2
    have hdu_le : ∀ α, ‖du t α‖ ≤ C_dt := hdt_bd (u t) (du t) hRu ε (hpde_u t ht)
    have hdv_le : ∀ α, ‖dv t α‖ ≤ C_dt := hdt_bd (v t) (dv t) hRv δ (hpde_v t ht)
    choose dB₀ hdB₀_deriv hdB₀_norm using fun α β : Fin M ↦
      exists_hasDerivWithinAt_toZeroAtInftyCLM_besselCompS hs1' hle (S.hG₀0 α β)
        (fun γ ↦ (hderiv t ht γ).1)
    have hHerm₀ (x : CoordinateSpace d) : (Matrix.of fun α β ↦ S.a0Const α β +
        toZeroAtInftyCLM hs' (kmMatBessel₀ S hs0_gt (u t) α β) x).IsHermitian := by
      have hM : (Matrix.of fun α β ↦ S.a0Const α β +
          toZeroAtInftyCLM hs' (kmMatBessel₀ S hs0_gt (u t) α β) x) =
          S.mat₀ (kmRep hs0_gt (u t) x) := by
        ext α β; simp only [Matrix.of_apply, KmGlobalCoeff.mat₀_apply]
        rw [toZeroAtInftyCLM_kmMatBessel₀_apply]
      rw [hM]; exact S.hHerm₀ (kmRep hs0_gt (u t) x)
    refine ⟨_, hasDerivWithinAt_kmWeightedEnergy S.a0Const hdB₀_deriv hHerm₀ (hw0_deriv t ht), ?_⟩
    set S_w : ℝ := ∑ α : Fin M, ‖w0 t α‖ ^ 2
    have hSw_nn : 0 ≤ S_w := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hSw_eq : S_w = ∑ α : Fin M, ‖inclusion hs0 (u t α - v t α)‖ ^ 2 :=
      Finset.sum_congr rfl fun α _ ↦ by dsimp only [w0, W]; rw [norm_toLp_eq]
    have hww_le (α β : Fin M) : ‖w0 t α‖ * ‖w0 t β‖ ≤ S_w := by
      have ha : ‖w0 t α‖ ^ 2 ≤ S_w :=
        Finset.single_le_sum (f := fun γ ↦ ‖w0 t γ‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ α)
      have hb : ‖w0 t β‖ ^ 2 ≤ S_w :=
        Finset.single_le_sum (f := fun γ ↦ ‖w0 t γ‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ β)
      nlinarith only [ha, hb, sq_nonneg (‖w0 t α‖ - ‖w0 t β‖)]
    have hsum_w_sq : (∑ α : Fin M, ‖w0 t α‖) ^ 2 ≤ (M : ℝ) * S_w := by
      have hnn : 0 ≤ ∑ α : Fin M, ∑ β : Fin M, (‖w0 t α‖ - ‖w0 t β‖) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hexp : (∑ α : Fin M, ∑ β : Fin M, (‖w0 t α‖ - ‖w0 t β‖) ^ 2) =
          2 * (M : ℝ) * S_w - 2 * (∑ α : Fin M, ‖w0 t α‖) ^ 2 := by
        have hcross : ∑ α : Fin M, ∑ β : Fin M, 2 * ‖w0 t α‖ * ‖w0 t β‖ =
            2 * (∑ α : Fin M, ‖w0 t α‖) ^ 2 := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sq]
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, hcross, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        dsimp only [S_w]; ring
      linarith only [hnn, hexp]
    have h1 : (∑ α : Fin M, ∑ β : Fin M, (⟪w0 t α, c0MulLp (dB₀ α β) (w0 t β)⟫_ℂ).re) ≤
        K_dB * S_w := by
      have hsum_du : ∑ γ : Fin M, ‖toZeroAtInftyCLM hs1' (du t γ)‖ ≤ (M : ℝ) * (Cinf1 * C_dt) :=
        (Finset.sum_le_sum fun γ _ ↦ ((toZeroAtInftyCLM hs1').le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hdu_le γ) (norm_nonneg _))).trans
          (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Cinf1]
              exact le_rfl)
      calc ∑ α, ∑ β, (⟪w0 t α, c0MulLp (dB₀ α β) (w0 t β)⟫_ℂ).re
          ≤ ∑ α, ∑ β, (SchwartzMap.seminorm ℝ 0 1 (S.G₀ α β) * Ceq *
              ((M : ℝ) * (Cinf1 * C_dt))) * S_w := by
            refine Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun β _ ↦ ?_
            have hre : (⟪w0 t α, c0MulLp (dB₀ α β) (w0 t β)⟫_ℂ).re ≤
                ‖w0 t α‖ * ‖c0MulLp (dB₀ α β) (w0 t β)‖ :=
              (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
            have hdb : ‖dB₀ α β‖ ≤ SchwartzMap.seminorm ℝ 0 1 (S.G₀ α β) * Ceq *
                ((M : ℝ) * (Cinf1 * C_dt)) :=
              (hdB₀_norm α β).trans (mul_le_mul_of_nonneg_left hsum_du (by positivity))
            calc (⟪w0 t α, c0MulLp (dB₀ α β) (w0 t β)⟫_ℂ).re
                ≤ ‖w0 t α‖ * (‖dB₀ α β‖ * ‖w0 t β‖) :=
                  hre.trans (mul_le_mul_of_nonneg_left (norm_c0MulLp_le _ _) (norm_nonneg _))
              _ = ‖dB₀ α β‖ * (‖w0 t α‖ * ‖w0 t β‖) := by ring
              _ ≤ (SchwartzMap.seminorm ℝ 0 1 (S.G₀ α β) * Ceq *
                    ((M : ℝ) * (Cinf1 * C_dt))) * S_w :=
                  mul_le_mul hdb (hww_le α β) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                    (by positivity)
        _ = K_dB * S_w := by simp only [← Finset.sum_mul, K_dB, L0_d]
    have h2_split : 2 * (∑ α : Fin M, (⟪w0 t α, kmMatMulLp S.a0Const
        (fun p q ↦ toZeroAtInftyCLM hs' (kmMatBessel₀ S hs0_gt (u t) p q))
        (fun β ↦ (inclusion hs1_0 (du t β - dv t β)).toLp) α⟫_ℂ).re) =
        2 * (∑ α : Fin M, (⟪w0 t α, kmL2DiffRem S hs ε δ (u t) (v t) (dv t) α⟫_ℂ).re) +
        ∑ j : Fin d, (-2 * ∑ α : Fin M, (⟪w0 t α, kmMatMulLp (S.aConst j)
          (fun p q ↦ toZeroAtInftyCLM hs' (kmMatBessel S hs0_gt j (u t) p q))
          (fun β ↦ (inclusion (sub_nonneg.mpr le_rfl)
            (besselLineDerivCLM 1 (EuclideanSpace.single j (1 : ℝ))
              (inclusion h1s (W t β)))).toLp) α⟫_ℂ).re) := by
      have hpt (α : Fin M) := km_l2_diff_mat_decomp S hs ε δ (u t) (v t) (du t) (dv t)
        (hpde_u t ht) (hpde_v t ht) α
      simp_rw [hpt, inner_sub_right, Complex.sub_re, Finset.sum_sub_distrib, inner_sum,
        Complex.re_sum]
      rw [Finset.sum_comm, mul_sub]
      simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
      dsimp only [W]
      ring
    have h2a : 2 * (∑ α : Fin M, (⟪w0 t α, kmL2DiffRem S hs ε δ (u t) (v t) (dv t) α⟫_ℂ).re) ≤
        (2 * (M : ℝ) * K_lin + 1) * S_w + K_eps * (ε ^ σ + δ ^ σ) ^ 2 := by
      have h1_sum : 2 * (∑ α : Fin M,
            (⟪w0 t α, kmL2DiffRem S hs ε δ (u t) (v t) (dv t) α⟫_ℂ).re) ≤
          2 * K_lin * (∑ α : Fin M, ‖w0 t α‖) ^ 2 +
            2 * (∑ α : Fin M, ‖w0 t α‖) * (K_err * (ε ^ σ + δ ^ σ)) := by
        have hstep : ∑ α : Fin M,
              (⟪w0 t α, kmL2DiffRem S hs ε δ (u t) (v t) (dv t) α⟫_ℂ).re ≤
            (∑ α : Fin M, ‖w0 t α‖) *
              (K_lin * (∑ γ : Fin M, ‖w0 t γ‖) + K_err * (ε ^ σ + δ ^ σ)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun α _ ↦
            ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans
              (mul_le_mul_of_nonneg_left (hRem_bd ε δ hε hδ (u t) (v t) (dv t) hRu hRv hdv_le α)
                (norm_nonneg _))
        linarith only [hstep, show 2 * ((∑ α : Fin M, ‖w0 t α‖) *
            (K_lin * (∑ γ : Fin M, ‖w0 t γ‖) + K_err * (ε ^ σ + δ ^ σ))) =
            2 * K_lin * (∑ α : Fin M, ‖w0 t α‖) ^ 2 +
            2 * (∑ α : Fin M, ‖w0 t α‖) * (K_err * (ε ^ σ + δ ^ σ)) by ring]
      have hyoung : 2 * (∑ α : Fin M, ‖w0 t α‖) * (K_err * (ε ^ σ + δ ^ σ)) ≤
          S_w + K_eps * (ε ^ σ + δ ^ σ) ^ 2 := by
        by_cases hM : M = 0
        · subst hM; simp [K_eps, S_w]
        · have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
          have hsq := sq_nonneg ((∑ α : Fin M, ‖w0 t α‖) / Real.sqrt (M : ℝ) -
            Real.sqrt (M : ℝ) * (K_err * (ε ^ σ + δ ^ σ)))
          have hdiv_le : ((∑ α : Fin M, ‖w0 t α‖) / Real.sqrt (M : ℝ)) ^ 2 ≤ S_w := by
            rw [div_pow, Real.sq_sqrt hMpos.le, div_le_iff₀ hMpos]; linarith only [hsum_w_sq]
          have hcross : ((∑ α : Fin M, ‖w0 t α‖) / Real.sqrt (M : ℝ)) *
              (Real.sqrt (M : ℝ) * (K_err * (ε ^ σ + δ ^ σ))) =
              (∑ α : Fin M, ‖w0 t α‖) * (K_err * (ε ^ σ + δ ^ σ)) := by
            have hne : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hMpos).ne'
            field_simp [hne]
          have hrhs_sq : (Real.sqrt (M : ℝ) * (K_err * (ε ^ σ + δ ^ σ))) ^ 2 =
              K_eps * (ε ^ σ + δ ^ σ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hMpos.le, mul_pow]; simp only [K_eps]; ring
          nlinarith only [hsq, hdiv_le, hcross, hrhs_sq]
      have hklin : 2 * K_lin * (∑ α : Fin M, ‖w0 t α‖) ^ 2 ≤ 2 * (M : ℝ) * K_lin * S_w := by
        have h := mul_le_mul_of_nonneg_left hsum_w_sq (mul_nonneg zero_le_two hKlin0)
        linarith only [h]
      linarith only [h1_sum, hyoung, hklin]
    have h2b := km_l2_diff_ibp_sum_le S hs hR hCgr0 CGj hCGj0 hCgr hCGj (u t) (W t) hRu
    have hcoerc : S.c₀ * S_w ≤ kmL2Energy S hs (u t) (W t) := by
      rw [hSw_eq]; exact le_kmL2Energy S hs (u t) (W t)
    have hKgr_mul : (K_dB + 2 * (M : ℝ) * K_lin + K_ibp + 1) * S_w ≤
        K_gr * kmL2Energy S hs (u t) (W t) := by
      have heq : K_gr * (S.c₀ * S_w) = (K_dB + 2 * (M : ℝ) * K_lin + K_ibp + 1) * S_w := by
        simp only [K_gr]; field_simp [S.hc₀.ne']
      rw [← heq]; exact mul_le_mul_of_nonneg_left hcoerc hKgr0
    simp only [kmMatBessel₀_apply] at h2_split
    linarith only [h1, h2_split, h2a, h2b, hKgr_mul]
  have hE_cont : ContinuousOn (fun τ ↦ kmL2Energy S hs (u τ) (W τ)) (Set.Icc 0 T) := fun t ht ↦
    (hE_deriv t ht).choose_spec.1.continuousWithinAt
  have hgron := gronwall_of_hasDerivWithinAt
    (δ := S.C₀ * ∑ α : Fin M, ‖inclusion hs0 (u 0 α - v 0 α)‖ ^ 2)
    (K := K_gr) (ε := K_eps * (ε ^ σ + δ ^ σ) ^ 2)
    hE_cont (kmL2Energy_le S hs (u 0) (W 0)) (fun t ht ↦ hE_deriv t ⟨ht.1, ht.2.le⟩)
  intro t ht
  have hE_t := hgron t ht
  rw [sub_zero] at hE_t
  have hgb_le := gronwallBound_le_mul_exp (a := ∑ α : Fin M, ‖inclusion hs0 (u 0 α - v 0 α)‖ ^ 2)
    (b := (ε ^ σ + δ ^ σ) ^ 2) hSC0 hKgr0 hKeps0
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _) ht.1 ht.2
  have hdiv := (le_div_iff₀' S.hc₀).mpr ((le_kmL2Energy S hs (u t) (W t)).trans (hE_t.trans hgb_le))
  exact hdiv.trans_eq (by dsimp only [C_tot]; ring)

end L2Cauchy

end TauCeti
