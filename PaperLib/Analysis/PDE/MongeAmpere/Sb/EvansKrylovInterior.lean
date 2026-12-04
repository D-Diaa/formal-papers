/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.MatrixDecomp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.PDE.Regularity.KrylovSafonov.PowerDecay
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Euclidean

/-!
# Interior Evans–Krylov `C^{2,γ₀}` Regularity for Monge–Ampère

This module proves the interior Evans–Krylov `C^{2,γ₀}` oscillation and Hölder a priori estimate
for classical convex `C⁴` solutions of `mongeAmpereDet u = g > 0` on open domains `Ω ⊆ ℝⁿ`
(`n ≥ 1`), combining `MatrixDecomp` (`exists_finite_directions_decomp`,
`trace_inv_mul_sub_le_log_det_sub`, `uniformlyEllipticOn_inv_of_symm`,
`eLpNorm_const_restrict_ball_le`) with
`TauCeti.PDE.exists_volume_setOf_le_inter_dyadicCube_le_rpow_mul`.
-/

public section

open PaperLib.PDE (det_mongeAmpereHessian dotProduct_mongeAmpereHessian_mulVec mongeAmpereDet
  mongeAmpereHessian mongeAmpereHessian_isSymm)
namespace TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal Matrix RealInnerProductSpace

/-! ## Section 3: Zero-Integral `PowerDecay` Oscillation Contraction & Interior Hölder Bound -/

section InteriorOscillation

/-- Existence of a dyadic cube `Q₀` of level `k` containing `x₀` with side length `2 ^ k` obeying
`ρ / (10 √n) < 2 ^ k ≤ ρ / (5 √n)`. -/
private lemma exists_dyadic_cube_scale {n : ℕ} (hn : 0 < n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (k : ℤ) (m : Fin n → ℤ),
      WithLp.ofLp x₀ ∈ dyadicCube k m ∧
      ρ / (10 * √(n : ℝ)) < (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ ρ / (5 * √(n : ℝ)) := by
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  let t : ℝ := ρ / (5 * √(n : ℝ))
  have ht : 0 < t := by positivity
  let k : ℤ := ⌊Real.logb 2 t⌋
  refine ⟨k, dyadicIndex k (WithLp.ofLp x₀), mem_dyadicCube_dyadicIndex k (WithLp.ofLp x₀), ?_, ?_⟩
  · have hlt : Real.logb 2 t < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have h2 : t < (2 : ℝ) ^ ((k : ℝ) + 1) := by
      rwa [← Real.logb_lt_iff_lt_rpow one_lt_two ht]
    have hpow : (2 : ℝ) ^ ((k : ℝ) + 1) = 2 * (2 : ℝ) ^ k := by
      rw [Real.rpow_add two_pos, Real.rpow_one, Real.rpow_intCast, mul_comm]
    rw [hpow] at h2
    dsimp [t] at h2
    have : ρ / (10 * √(n : ℝ)) = ρ / (5 * √(n : ℝ)) / 2 := by ring
    linarith
  · have hle : (k : ℝ) ≤ Real.logb 2 t := Int.floor_le _
    have h2 : (2 : ℝ) ^ (k : ℝ) ≤ t := by
      rwa [← Real.le_logb_iff_rpow_le one_lt_two ht]
    rwa [Real.rpow_intCast] at h2

/-- Single-step Evans–Krylov oscillation contraction from `ball x₀ ρ` to `ball x₀ (ρ / 10)`. -/
private lemma evansKrylov_osc_step {n : ℕ} (hn : 0 < n) {lam_H Lam_H : ℝ}
    (hlam_H : 0 < lam_H) (hLam_H : lam_H ≤ Lam_H)
    {N : ℕ} (hN : 0 < N) (ξ : Fin N → EuclideanSpace ℝ (Fin n)) {β_min β_max : ℝ}
    (hβmin : 0 < β_min) (hβle : β_min ≤ β_max) (hξ_norm : ∀ r : Fin N, ‖ξ r‖ = 1)
    (hdecomp : ∀ P : Matrix (Fin n) (Fin n) ℝ, P.IsSymm →
      (∀ v : EuclideanSpace ℝ (Fin n), Lam_H⁻¹ * ‖v‖ ^ 2 ≤ P.toQuadraticForm' v) →
      (∀ v : EuclideanSpace ℝ (Fin n), P.toQuadraticForm' v ≤ lam_H⁻¹ * ‖v‖ ^ 2) →
      ∃ β : Fin N → ℝ, (∀ r : Fin N, β_min ≤ β r ∧ β r ≤ β_max) ∧
        ∀ i j : Fin n, P i j = ∑ r : Fin N, β r * (ξ r i * ξ r j))
    {C ε ε₀ : ℝ} (hC : 0 < C) (hε : 0 < ε) (hε₀ : 0 < ε₀)
    (hPower : ∀ ⦃lam Lam R : ℝ⦄ ⦃k : ℤ⦄ ⦃m : Fin n → ℤ⦄ ⦃c : EuclideanSpace ℝ (Fin n)⦄
      ⦃a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ⦄
      ⦃v f : EuclideanSpace ℝ (Fin n) → ℝ⦄,
      c = WithLp.toLp 2 (fun i ↦ ((m i : ℝ) + 2⁻¹) * 2 ^ k) →
      4 * 2 ^ k * √(Fintype.card (Fin n)) ≤ R →
      UniformlyEllipticOn (ball c R) a lam Lam → Lam ≤ (Lam_H / lam_H) * lam →
      ContinuousOn v (closedBall c R) → ContDiffOn ℝ 2 v (ball c R) →
      (∀ x ∈ closedBall c R, 0 ≤ v x) →
      (∀ x ∈ ball c R, ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ v) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ f x) →
      ENNReal.ofReal R * eLpNorm (fun x ↦ (f x)⁺) (Fintype.card (Fin n))
        (volume.restrict (ball c R)) ≤ ENNReal.ofReal (ε₀ * lam) →
      (∃ x ∈ ball c (2 * 2 ^ k * √(Fintype.card (Fin n))), v x ≤ 1) →
      ∀ ⦃t : ℝ⦄, 0 < t → volume ({x | t ≤ v x} ∩ WithLp.ofLp ⁻¹' dyadicCube k m) ≤
        ENNReal.ofReal (C * t ^ (-ε)) *
          volume (WithLp.ofLp ⁻¹' dyadicCube k m : Set (EuclideanSpace ℝ (Fin n))))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u g : EuclideanSpace ℝ (Fin n) → ℝ} {K_g1 K_g2 M₂ : ℝ}
    (hKg1_nn : 0 ≤ K_g1) (hKg2_nn : 0 ≤ K_g2)
    (hu_conv : ConvexOn ℝ Ω u) (hu_cd : ContDiffOn ℝ 4 u Ω)
    (hg_cd : ContDiffOn ℝ 2 g Ω) (hg_pos : ∀ x ∈ Ω, 0 < g x)
    (hdet : ∀ x ∈ Ω, mongeAmpereDet u x = g x)
    (hH_ell : UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H)
    (hlog_g1 : ∀ x ∈ Ω, ‖fderiv ℝ (fun y ↦ Real.log (g y)) x‖ ≤ K_g1)
    (hlog_g2 : ∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n),
      -K_g2 * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (fun y ↦ Real.log (g y))) x v v)
    (hu_c2 : ∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n),
      |fderiv ℝ (fderiv ℝ u) x v v| ≤ M₂ * ‖v‖ ^ 2)
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ : ℝ} (hρ : 0 < ρ) (hball : closedBall x₀ ρ ⊆ Ω) :
    let w : Fin N → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun r x ↦ fderiv ℝ (fderiv ℝ u) x (ξ r) (ξ r)
    let osc : ℝ → ℝ := fun r ↦
      ∑ i : Fin N, (sSup (w i '' ball x₀ r) - sInf (w i '' ball x₀ r))
    let T : ℝ := (2 * (N : ℝ) * C) ^ (ε⁻¹)
    let C₁ : ℝ := (β_max / β_min) * T
    let θ : ℝ := ((N : ℝ) * C₁) / (1 + (N : ℝ) * C₁)
    let A_c : ℝ := (N : ℝ) / β_min
    let B_c : ℝ := (N : ℝ) ^ 2 * C₁ * (2 * Lam_H / ε₀)
    osc (ρ / 10) ≤ θ * osc ρ + A_c * K_g1 * ρ + B_c * K_g2 * ρ ^ 2 := by
  intro w osc T C₁ θ A_c B_c
  have hLam_pos : 0 < Lam_H := lt_of_lt_of_le hlam_H hLam_H
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hβmax : 0 < β_max := lt_of_lt_of_le hβmin hβle
  have hT_pos : 0 < T := Real.rpow_pos_of_pos (by positivity) _
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  -- Bounds and nonemptiness for `w r` on `ball x₀ ρ` and `ball x₀ (ρ / 10)`.
  have hw_bdd : ∀ r : Fin N, ∀ x ∈ ball x₀ ρ, |w r x| ≤ M₂ := fun r x hx ↦ by
    have hxΩ : x ∈ Ω := hball (ball_subset_closedBall hx)
    have h := hu_c2 x hxΩ (ξ r)
    rwa [hξ_norm r, one_pow, mul_one] at h
  have hw_bddAbove : ∀ r : Fin N, ∀ r' : ℝ, 0 < r' → r' ≤ ρ → BddAbove (w r '' ball x₀ r') :=
    fun r r' _ hr' ↦ ⟨M₂, by
      rintro _ ⟨y, hy, rfl⟩
      exact (abs_le.1 (hw_bdd r y (ball_subset_ball hr' hy))).2⟩
  have hw_bddBelow : ∀ r : Fin N, ∀ r' : ℝ, 0 < r' → r' ≤ ρ → BddBelow (w r '' ball x₀ r') :=
    fun r r' _ hr' ↦ ⟨-M₂, by
      rintro _ ⟨y, hy, rfl⟩
      exact (abs_le.1 (hw_bdd r y (ball_subset_ball hr' hy))).1⟩
  have hρ10 : 0 < ρ / 10 := by linarith
  have hρ10_le : ρ / 10 ≤ ρ := by linarith
  let M_hi : Fin N → ℝ := fun r ↦ sSup (w r '' ball x₀ ρ)
  let m_hi : Fin N → ℝ := fun r ↦ sInf (w r '' ball x₀ ρ)
  let M_lo : Fin N → ℝ := fun r ↦ sSup (w r '' ball x₀ (ρ / 10))
  let m_lo : Fin N → ℝ := fun r ↦ sInf (w r '' ball x₀ (ρ / 10))
  have hM_le : ∀ r x, x ∈ ball x₀ ρ → w r x ≤ M_hi r := fun r x hx ↦
    le_csSup (hw_bddAbove r ρ hρ le_rfl) ⟨x, hx, rfl⟩
  have hMlo_le : ∀ r : Fin N, M_lo r ≤ M_hi r := fun r ↦
    csSup_le_csSup (hw_bddAbove r ρ hρ le_rfl) ((nonempty_ball.2 hρ10).image _)
      (image_mono (ball_subset_ball hρ10_le))
  have hmlo_ge : ∀ r : Fin N, m_hi r ≤ m_lo r := fun r ↦
    csInf_le_csInf (hw_bddBelow r ρ hρ le_rfl) ((nonempty_ball.2 hρ10).image _)
      (image_mono (ball_subset_ball hρ10_le))
  -- Dyadic cube `Q₀` containing `x₀` at scale `ρ / (10 √n) < 2 ^ k ≤ ρ / (5 √n)`.
  obtain ⟨k, m, hx₀_Q, hk_lo, hk_hi⟩ := exists_dyadic_cube_scale hn x₀ hρ
  let Q₀ : Set (Fin n → ℝ) := dyadicCube k m
  let Q_euc : Set (EuclideanSpace ℝ (Fin n)) := WithLp.ofLp ⁻¹' Q₀
  let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ ((m i : ℝ) + 2⁻¹) * 2 ^ k)
  let R_c : ℝ := 4 * (2 : ℝ) ^ k * √(Fintype.card (Fin n))
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  have hRc_pos : 0 < R_c := by
    dsimp [R_c]; rw [Fintype.card_fin]; positivity
  have hRc_le : R_c ≤ ρ := by
    dsimp [R_c]; rw [Fintype.card_fin]
    have hmul : (2 : ℝ) ^ k * √(n : ℝ) ≤ ρ / 5 := by
      have := mul_le_mul_of_nonneg_right hk_hi hsn.le
      calc (2 : ℝ) ^ k * √(n : ℝ) ≤ ρ / (5 * √(n : ℝ)) * √(n : ℝ) := this
        _ = ρ / 5 := by field_simp [hsn.ne']
    linarith
  have hdist_x₀c : dist x₀ c < (2 : ℝ) ^ k * √(n : ℝ) := by
    have h := @dist_toLp_lt_of_mem_dyadicCube (Fin n) _ ⟨⟨0, hn⟩⟩ k m _ _
      hx₀_Q (centre_mem_dyadicCube k m)
    simpa [c, Fintype.card_fin] using h
  have hsub_small : ball x₀ (ρ / 10) ⊆ ball c (2 * (2 : ℝ) ^ k * √(Fintype.card (Fin n))) := by
    intro z hz
    rw [mem_ball, Fintype.card_fin]
    have hmul : ρ / 10 < (2 : ℝ) ^ k * √(n : ℝ) := by
      have := mul_lt_mul_of_pos_right hk_lo hsn
      calc ρ / 10 = ρ / (10 * √(n : ℝ)) * √(n : ℝ) := by field_simp [hsn.ne']
        _ < (2 : ℝ) ^ k * √(n : ℝ) := this
    calc dist z c ≤ dist z x₀ + dist x₀ c := dist_triangle z x₀ c
      _ < ρ / 10 + (2 : ℝ) ^ k * √(n : ℝ) := add_lt_add (mem_ball.1 hz) hdist_x₀c
      _ < 2 * (2 : ℝ) ^ k * √(n : ℝ) := by linarith
  have hsub_big : closedBall c R_c ⊆ ball x₀ ρ := by
    intro z hz
    rw [mem_ball]
    have hmul : (2 : ℝ) ^ k * √(n : ℝ) ≤ ρ / 5 := by
      have := mul_le_mul_of_nonneg_right hk_hi hsn.le
      calc (2 : ℝ) ^ k * √(n : ℝ) ≤ ρ / (5 * √(n : ℝ)) * √(n : ℝ) := this
        _ = ρ / 5 := by field_simp [hsn.ne']
    have hzc : dist z c ≤ 4 * (2 : ℝ) ^ k * √(n : ℝ) := by
      simpa [R_c, Fintype.card_fin] using mem_closedBall.1 hz
    calc dist z x₀ ≤ dist z c + dist c x₀ := dist_triangle z c x₀
      _ = dist z c + dist x₀ c := by rw [dist_comm c x₀]
      _ < 4 * (2 : ℝ) ^ k * √(n : ℝ) + (2 : ℝ) ^ k * √(n : ℝ) :=
          add_lt_add_of_le_of_lt hzc hdist_x₀c
      _ = 5 * ((2 : ℝ) ^ k * √(n : ℝ)) := by ring
      _ ≤ ρ := by linarith
  have hQ_sub : Q_euc ⊆ ball x₀ (ρ / 5) := fun z hz ↦ by
    have hd : dist z x₀ < (2 : ℝ) ^ k * √(n : ℝ) := by
      have h := @dist_toLp_lt_of_mem_dyadicCube (Fin n) _ ⟨⟨0, hn⟩⟩ k m _ _ hz hx₀_Q
      simpa [Fintype.card_fin] using h
    have hmul : (2 : ℝ) ^ k * √(n : ℝ) ≤ ρ / 5 := by
      have := mul_le_mul_of_nonneg_right hk_hi hsn.le
      calc (2 : ℝ) ^ k * √(n : ℝ) ≤ ρ / (5 * √(n : ℝ)) * √(n : ℝ) := this
        _ = ρ / 5 := by field_simp [hsn.ne']
    exact mem_ball.2 (lt_of_lt_of_le hd hmul)
  -- Inverse Hessian ellipticity on `ball c R_c`.
  let a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
    fun x ↦ (mongeAmpereHessian u x)⁻¹
  have hH_symm : ∀ x ∈ Ω, (mongeAmpereHessian u x).IsSymm := fun x hx ↦
    mongeAmpereHessian_isSymm ((hu_cd.contDiffAt (hΩ.mem_nhds hx)).of_le (by norm_num))
  have ha_ell : UniformlyEllipticOn (ball c R_c) a Lam_H⁻¹ lam_H⁻¹ :=
    (uniformlyEllipticOn_inv_of_symm hH_ell hH_symm).mono_set
      (ball_subset_closedBall.trans (hsub_big.trans (ball_subset_closedBall.trans hball)))
  have hκ_eq : lam_H⁻¹ ≤ (Lam_H / lam_H) * Lam_H⁻¹ := by
    field_simp [hlam_H.ne', hLam_pos.ne']; exact le_rfl
  -- Regularity of `w r` on `ball x₀ ρ ⊆ Ω`.
  have hu_d2 : ContDiffOn ℝ 2 (fderiv ℝ (fderiv ℝ u)) Ω :=
    (hu_cd.fderiv_of_isOpen (m := 3) hΩ (by norm_num)).fderiv_of_isOpen (m := 2) hΩ (by norm_num)
  have hw_cd : ∀ r : Fin N, ContDiffOn ℝ 2 (w r) Ω := fun r ↦ by
    let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (ξ r)).comp (ContinuousLinearMap.apply ℝ _ (ξ r))
    exact ev.contDiff.comp_contDiffOn hu_d2
  -- Key step: for every `ε_add > 0`, apply `hPower` to each `r : Fin N`, union-bound on `Q₀`.
  have hkey_eps : ∀ ε_add : ℝ, 0 < ε_add →
      ∀ s : Fin N, M_hi s - m_lo s ≤
        C₁ * ∑ r : Fin N, ((M_hi r - M_lo r) + ε_add + (2 * Lam_H / ε₀) * K_g2 * ρ ^ 2) +
          (K_g1 / β_min) * ρ := fun ε_add hε_add s_idx ↦ by
    let s_val : Fin N → ℝ := fun r ↦
      (M_hi r - M_lo r) + ε_add + (2 * Lam_H / ε₀) * K_g2 * ρ ^ 2
    have hs_pos : ∀ r : Fin N, 0 < s_val r := fun r ↦ by
      have h1 : 0 ≤ M_hi r - M_lo r := sub_nonneg.2 (hMlo_le r)
      have h2 : 0 ≤ (2 * Lam_H / ε₀) * K_g2 * ρ ^ 2 := by positivity
      linarith
    let A_set : Fin N → Set (EuclideanSpace ℝ (Fin n)) := fun r ↦
      { x | T * s_val r ≤ M_hi r - w r x } ∩ Q_euc
    have hCT : C * T ^ (-ε) = (2 * (N : ℝ))⁻¹ := by
      dsimp [T]
      have hinv : ε⁻¹ * (-ε) = -1 := by field_simp [hε.ne']
      rw [← Real.rpow_mul (by positivity), hinv, Real.rpow_neg_one]
      field_simp [hC.ne', hN_pos.ne']
    have hvol_A : ∀ r : Fin N,
        volume (A_set r) ≤ ENNReal.ofReal ((2 * (N : ℝ))⁻¹) * volume Q_euc := fun r ↦ by
      let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (s_val r)⁻¹ * (M_hi r - w r x)
      have hv_cd : ContDiffOn ℝ 2 v (ball c R_c) := by
        have hsubΩ : ball c R_c ⊆ Ω :=
          ball_subset_closedBall.trans (hsub_big.trans (ball_subset_closedBall.trans hball))
        exact contDiffOn_const.mul (contDiffOn_const.sub ((hw_cd r).mono hsubΩ))
      have hv_cont : ContinuousOn v (closedBall c R_c) := by
        have hsubΩ : closedBall c R_c ⊆ Ω := hsub_big.trans (ball_subset_closedBall.trans hball)
        exact continuousOn_const.mul (continuousOn_const.sub ((hw_cd r).continuousOn.mono hsubΩ))
      have hv_nn : ∀ x ∈ closedBall c R_c, 0 ≤ v x := fun x hx ↦
        mul_nonneg (inv_nonneg.2 (hs_pos r).le) (sub_nonneg.2 (hM_le r x (hsub_big hx)))
      have hv_pde : ∀ x ∈ ball c R_c,
          ∑ i : Fin n, ∑ j : Fin n, a x i j * fderiv ℝ (fderiv ℝ v) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ (s_val r)⁻¹ * K_g2 := by
        intro x hx
        have hxΩ : x ∈ Ω := hball (ball_subset_closedBall (hsub_big (ball_subset_closedBall hx)))
        have hfderiv_eq : fderiv ℝ (fderiv ℝ v) x =
            -((s_val r)⁻¹ • fderiv ℝ (fderiv ℝ (w r)) x) := by
          have h1 : fderiv ℝ v =ᶠ[𝓝 x] fun y ↦ -((s_val r)⁻¹ • fderiv ℝ (w r) y) := by
            filter_upwards [hΩ.mem_nhds hxΩ] with y hy
            have hd := ((hw_cd r).contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num)
            have : v = fun z ↦ (s_val r)⁻¹ * M_hi r - (s_val r)⁻¹ * w r z := by
              ext z; dsimp [v]; ring
            rw [this]
            have hf1 := ((hd.hasFDerivAt.const_mul (s_val r)⁻¹).const_sub
              ((s_val r)⁻¹ * M_hi r)).fderiv
            simpa [neg_smul] using hf1
          rw [h1.fderiv_eq (𝕜 := ℝ)]
          have hd2 : DifferentiableAt ℝ (fderiv ℝ (w r)) x :=
            ((hw_cd r).fderiv_of_isOpen (m := 1) hΩ (by norm_num)).contDiffAt
              (hΩ.mem_nhds hxΩ) |>.differentiableAt (by norm_num)
          have hf2 := ((hd2.hasFDerivAt.const_smul (s_val r)⁻¹).neg).fderiv
          exact hf2
        simp only [hfderiv_eq, neg_apply, smul_apply, smul_eq_mul]
        have hsum_rew : ∑ i : Fin n, ∑ j : Fin n, a x i j * -((s_val r)⁻¹ *
            fderiv ℝ (fderiv ℝ (w r)) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
            (s_val r)⁻¹ * -(∑ i : Fin n, ∑ j : Fin n, a x i j *
              fderiv ℝ (fderiv ℝ (w r)) x (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)) := by
          rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum_rew]
        have hge := mongeAmpere_second_deriv_log_det_ge hΩ hu_conv hu_cd hg_cd hg_pos hdet hxΩ (ξ r)
        have hlg2 := hlog_g2 x hxΩ (ξ r)
        rw [hξ_norm r, one_pow, mul_one] at hlg2
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (hs_pos r).le)
        dsimp [a, w]; linarith
      have hf_lp : ENNReal.ofReal R_c *
          eLpNorm (fun _ : EuclideanSpace ℝ (Fin n) ↦ ((s_val r)⁻¹ * K_g2)⁺)
            (Fintype.card (Fin n)) (volume.restrict (ball c R_c)) ≤
          ENNReal.ofReal (ε₀ * Lam_H⁻¹) := by
        have hpos_val : 0 ≤ (s_val r)⁻¹ * K_g2 :=
          mul_nonneg (inv_nonneg.2 (hs_pos r).le) hKg2_nn
        have hposPart : ((s_val r)⁻¹ * K_g2)⁺ = (s_val r)⁻¹ * K_g2 := posPart_eq_self.2 hpos_val
        simp_rw [hposPart]
        have hlp := eLpNorm_const_restrict_ball_le hn c hRc_pos.le hpos_val
        calc ENNReal.ofReal R_c * eLpNorm (fun _ ↦ (s_val r)⁻¹ * K_g2)
                (Fintype.card (Fin n)) (volume.restrict (ball c R_c))
            ≤ ENNReal.ofReal R_c * ENNReal.ofReal ((s_val r)⁻¹ * K_g2 * (2 * R_c)) := by gcongr
          _ = ENNReal.ofReal (R_c * ((s_val r)⁻¹ * K_g2 * (2 * R_c))) :=
                (ENNReal.ofReal_mul hRc_pos.le).symm
          _ ≤ ENNReal.ofReal (ε₀ * Lam_H⁻¹) := by
                refine ENNReal.ofReal_le_ofReal ?_
                have h2Rc : R_c ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hRc_pos.le hRc_le 2
                have hs_ge : (2 * Lam_H / ε₀) * K_g2 * ρ ^ 2 ≤ s_val r := by
                  dsimp [s_val]; linarith [hMlo_le r]
                have hrew : R_c * ((s_val r)⁻¹ * K_g2 * (2 * R_c)) =
                    (2 * K_g2 * R_c ^ 2) / s_val r := by ring
                rw [hrew, div_le_iff₀ (hs_pos r)]
                calc 2 * K_g2 * R_c ^ 2 ≤ 2 * K_g2 * ρ ^ 2 := by gcongr
                  _ = ε₀ * Lam_H⁻¹ * ((2 * Lam_H / ε₀) * K_g2 * ρ ^ 2) := by
                        field_simp [hLam_pos.ne', hε₀.ne']
                  _ ≤ ε₀ * Lam_H⁻¹ * s_val r :=
                        mul_le_mul_of_nonneg_left hs_ge (by positivity)
      have hv_le1 : ∃ x ∈ ball c (2 * 2 ^ k * √(Fintype.card (Fin n))), v x ≤ 1 := by
        obtain ⟨_, ⟨z, hz, rfl⟩, hzw⟩ := exists_lt_of_lt_csSup
          ((nonempty_ball.2 hρ10).image (w r)) (sub_lt_self (M_lo r) hε_add)
        refine ⟨z, hsub_small hz, ?_⟩
        dsimp [v]
        rw [inv_mul_le_iff₀ (hs_pos r), mul_one]
        dsimp [s_val]
        have h2 : 0 ≤ (2 * Lam_H / ε₀) * K_g2 * ρ ^ 2 := by positivity
        linarith
      have hpow := hPower rfl le_rfl ha_ell hκ_eq hv_cont hv_cd hv_nn hv_pde hf_lp hv_le1 hT_pos
      have hset_eq : A_set r = { x | T ≤ v x } ∩ WithLp.ofLp ⁻¹' dyadicCube k m := by
        ext x
        simp only [A_set, Q_euc, Q₀, v, mem_inter_iff, mem_ofPred_eq]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨(le_inv_mul_iff₀ (hs_pos r)).2 (by linarith), h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨by linarith [(le_inv_mul_iff₀ (hs_pos r)).1 h1], h2⟩
      rw [hset_eq]
      exact hpow.trans_eq (by rw [hCT])
    -- Wait: union bound gives `x_* ∈ Q_euc` with `M_hi r - w r x_* < T * s_val r` for all `r`.
    have hQ_pos : 0 < volume Q_euc := by
      rw [show volume Q_euc = volume Q₀ from
        (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
          (measurableSet_dyadicCube k m).nullMeasurableSet]
      exact volume_dyadicCube_pos k m
    have hQ_fin : volume Q_euc ≠ ∞ := by
      rw [show volume Q_euc = volume Q₀ from
        (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
          (measurableSet_dyadicCube k m).nullMeasurableSet]
      exact volume_dyadicCube_ne_top k m
    have hex_xstar : ∃ x_s ∈ Q_euc, ∀ r : Fin N, M_hi r - w r x_s < T * s_val r := by
      by_contra hnone
      push Not at hnone
      have hcov : Q_euc ⊆ ⋃ r : Fin N, A_set r := fun x hx ↦ by
        obtain ⟨r, hr⟩ := hnone x hx
        exact mem_iUnion.2 ⟨r, hr, hx⟩
      have hle_vol : volume Q_euc ≤ ENNReal.ofReal (1 / 2 : ℝ) * volume Q_euc :=
        calc volume Q_euc ≤ volume (⋃ r : Fin N, A_set r) := measure_mono hcov
          _ ≤ ∑ r : Fin N, volume (A_set r) := measure_iUnion_fintype_le _ _
          _ ≤ ∑ _r : Fin N, ENNReal.ofReal ((2 * (N : ℝ))⁻¹) * volume Q_euc :=
                Finset.sum_le_sum fun r _ ↦ hvol_A r
          _ = (N : ℝ≥0∞) * (ENNReal.ofReal ((2 * (N : ℝ))⁻¹) * volume Q_euc) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = ENNReal.ofReal (1 / 2 : ℝ) * volume Q_euc := by
                rw [← mul_assoc, ← ENNReal.ofReal_natCast,
                  ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
                congr 2; field_simp [hN_pos.ne']
      have hhalf : ENNReal.ofReal (1 / 2 : ℝ) < 1 := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by norm_num)
      have hlt_vol : ENNReal.ofReal (1 / 2 : ℝ) * volume Q_euc < 1 * volume Q_euc := by
        simpa [mul_comm] using ENNReal.mul_lt_mul_right hQ_pos.ne' hQ_fin hhalf
      rw [one_mul] at hlt_vol
      exact (lt_of_le_of_lt hle_vol hlt_vol).false
    obtain ⟨x_s, hx_sQ, hx_s_lt⟩ := hex_xstar
    have hx_s_ball : x_s ∈ ball x₀ ρ := ball_subset_ball (by linarith) (hQ_sub hx_sQ)
    have hx_s_Ω : x_s ∈ Ω := hball (ball_subset_closedBall hx_s_ball)
    -- Apply finite-direction decomposition to `P := (mongeAmpereHessian u x_s)⁻¹`.
    have hPsymm : (a x_s).IsSymm := by
      dsimp [a]; rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (hH_symm x_s hx_s_Ω).eq]
    have ha_inv := uniformlyEllipticOn_inv_of_symm hH_ell hH_symm
    obtain ⟨β, hβ_bnd, hβ_eq⟩ := hdecomp (a x_s) hPsymm (ha_inv.lower_bound hx_s_Ω) (fun v ↦ by
      have h := ha_inv.upper_bound hx_s_Ω v v
      have hle : (a x_s).toQuadraticForm' v.ofLp ≤ lam_H⁻¹ * ‖v‖ * ‖v‖ := by
        simpa [Matrix.toQuadraticForm'_apply] using (abs_le.1 h).2
      linarith [show lam_H⁻¹ * ‖v‖ * ‖v‖ = lam_H⁻¹ * ‖v‖ ^ 2 by ring])
    have hpoint : ∀ y ∈ ball x₀ (ρ / 10),
        M_hi s_idx - w s_idx y ≤
          C₁ * ∑ r : Fin N, s_val r + (K_g1 / β_min) * ρ := fun y hy ↦ by
      have hy_ball : y ∈ ball x₀ ρ := ball_subset_ball hρ10_le hy
      have hy_Ω : y ∈ Ω := hball (ball_subset_closedBall hy_ball)
      have hA_pd : (mongeAmpereHessian u x_s).PosDef := hH_ell.posDef hx_s_Ω (hH_symm x_s hx_s_Ω)
      have hB_pd : (mongeAmpereHessian u y).PosDef := hH_ell.posDef hy_Ω (hH_symm y hy_Ω)
      have hconc := trace_inv_mul_sub_le_log_det_sub hA_pd hB_pd
      rw [det_mongeAmpereHessian, det_mongeAmpereHessian, hdet x_s hx_s_Ω, hdet y hy_Ω] at hconc
      -- Relate `trace (a x_s * (H x_s - H y))` to `∑ r, β r * (w r x_s - w r y)`.
      have htrace_eq : ((mongeAmpereHessian u x_s)⁻¹ *
          (mongeAmpereHessian u x_s - mongeAmpereHessian u y)).trace =
          ∑ r : Fin N, β r * (w r x_s - w r y) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply]
        have h1 : ∀ i j : Fin n,
            (mongeAmpereHessian u x_s)⁻¹ i j = ∑ r : Fin N, β r * (ξ r i * ξ r j) := hβ_eq
        simp_rw [h1, Finset.sum_mul]
        trans ∑ i : Fin n, ∑ r : Fin N, ∑ j : Fin n,
            β r * (ξ r i * ξ r j) * (mongeAmpereHessian u x_s j i - mongeAmpereHessian u y j i)
        · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hq : ∀ z ∈ Ω, ∑ i : Fin n, ∑ j : Fin n,
              ξ r i * ξ r j * mongeAmpereHessian u z j i = w r z := fun z hz ↦ by
            have hsym := hH_symm z hz
            have heq : dotProduct (WithLp.ofLp (ξ r))
                (mongeAmpereHessian u z *ᵥ WithLp.ofLp (ξ r)) =
                w r z := dotProduct_mongeAmpereHessian_mulVec u z (ξ r) (ξ r)
            rw [← heq]
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            have hji : mongeAmpereHessian u z j i = mongeAmpereHessian u z i j := by
              simpa using congrFun (congrFun hsym.eq i) j
            rw [hji]; ring
          have hterm : ∑ i : Fin n, ∑ j : Fin n,
              β r * (ξ r i * ξ r j) *
                (mongeAmpereHessian u x_s j i - mongeAmpereHessian u y j i) =
              β r * ((∑ i : Fin n, ∑ j : Fin n, ξ r i * ξ r j * mongeAmpereHessian u x_s j i) -
                (∑ i : Fin n, ∑ j : Fin n, ξ r i * ξ r j * mongeAmpereHessian u y j i)) := by
            rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hterm, hq x_s hx_s_Ω, hq y hy_Ω]
      have hlog_lip : Real.log (g x_s) - Real.log (g y) ≤ K_g1 * ρ := by
        have hconv_ball : Convex ℝ (ball x₀ ρ) := convex_ball x₀ ρ
        have hdiff : ∀ z ∈ ball x₀ ρ, DifferentiableWithinAt ℝ (fun t ↦ Real.log (g t))
            (ball x₀ ρ) z := fun z hz ↦ by
          have hzΩ : z ∈ Ω := hball (ball_subset_closedBall hz)
          have hdg : DifferentiableAt ℝ g z :=
            (hg_cd.contDiffAt (hΩ.mem_nhds hzΩ)).differentiableAt (by norm_num)
          exact ((Real.differentiableAt_log (hg_pos z hzΩ).ne').comp z hdg).differentiableWithinAt
        have hnorm_d : ∀ z ∈ ball x₀ ρ, ‖fderivWithin ℝ (fun t ↦ Real.log (g t)) (ball x₀ ρ) z‖ ≤
            K_g1 := fun z hz ↦ by
          rw [fderivWithin_of_isOpen isOpen_ball hz]
          exact hlog_g1 z (hball (ball_subset_closedBall hz))
        have hmv := hconv_ball.norm_image_sub_le_of_norm_fderivWithin_le hdiff hnorm_d hy_ball
          hx_s_ball
        have hdist_le : dist x_s y ≤ ρ := by
          have h1 : dist x_s x₀ < ρ / 5 := mem_ball.1 (hQ_sub hx_sQ)
          have h2 : dist y x₀ < ρ / 10 := mem_ball.1 hy
          calc dist x_s y ≤ dist x_s x₀ + dist x₀ y := dist_triangle x_s x₀ y
            _ = dist x_s x₀ + dist y x₀ := by rw [dist_comm x₀ y]
            _ ≤ ρ := by linarith
        calc Real.log (g x_s) - Real.log (g y)
            ≤ ‖Real.log (g x_s) - Real.log (g y)‖ := le_abs_self _
          _ ≤ K_g1 * ‖x_s - y‖ := hmv
          _ = K_g1 * dist x_s y := by rw [dist_eq_norm]
          _ ≤ K_g1 * ρ := mul_le_mul_of_nonneg_left hdist_le hKg1_nn
      have hsum_le : ∑ r : Fin N, β r * (w r x_s - w r y) ≤ K_g1 * ρ := by
        rw [← htrace_eq]; exact hconc.trans hlog_lip
      have hβ_pos : ∀ r : Fin N, 0 < β r := fun r ↦ lt_of_lt_of_le hβmin (hβ_bnd r).1
      have hkey : β s_idx * (M_hi s_idx - w s_idx y) ≤
          ∑ r : Fin N, β r * (M_hi r - w r x_s) + K_g1 * ρ := by
        have hsplit_s : ∑ r : Fin N, β r * (w r x_s - w r y) =
            β s_idx * (w s_idx x_s - w s_idx y) +
            ∑ r ∈ Finset.univ.erase s_idx, β r * (w r x_s - w r y) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ s_idx)).symm
        have hsplit_m : ∑ r : Fin N, β r * (M_hi r - w r x_s) =
            β s_idx * (M_hi s_idx - w s_idx x_s) +
            ∑ r ∈ Finset.univ.erase s_idx, β r * (M_hi r - w r x_s) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ s_idx)).symm
        have hoff_le : ∑ r ∈ Finset.univ.erase s_idx, β r * (w r y - w r x_s) ≤
            ∑ r ∈ Finset.univ.erase s_idx, β r * (M_hi r - w r x_s) :=
          Finset.sum_le_sum fun r _ ↦
            mul_le_mul_of_nonneg_left (sub_le_sub_right (hM_le r y hy_ball) _) (hβ_pos r).le
        have hneg : ∑ r ∈ Finset.univ.erase s_idx, β r * (w r x_s - w r y) =
            -(∑ r ∈ Finset.univ.erase s_idx, β r * (w r y - w r x_s)) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun r _ ↦ by ring
        linarith only [hsum_le, hsplit_s, hsplit_m, hoff_le, hneg]
      have hβsum : ∑ r : Fin N, β r * (M_hi r - w r x_s) ≤ β_max * T * ∑ r : Fin N, s_val r := by
        calc ∑ r : Fin N, β r * (M_hi r - w r x_s)
            ≤ ∑ r : Fin N, β_max * (T * s_val r) := by
                refine Finset.sum_le_sum fun r _ ↦ ?_
                have hnn : 0 ≤ M_hi r - w r x_s := sub_nonneg.2 (hM_le r x_s hx_s_ball)
                exact mul_le_mul (hβ_bnd r).2 (hx_s_lt r).le hnn (hβmin.le.trans hβle)
          _ = β_max * T * ∑ r : Fin N, s_val r := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      have hdiv : M_hi s_idx - w s_idx y ≤
          (β_max * T * ∑ r : Fin N, s_val r + K_g1 * ρ) / β s_idx := by
        rw [le_div_iff₀ (hβ_pos s_idx), mul_comm]; linarith only [hkey, hβsum]
      have hnum_nn : 0 ≤ β_max * T * ∑ r : Fin N, s_val r + K_g1 * ρ := by
        have hsum_nn : 0 ≤ ∑ r : Fin N, s_val r := Finset.sum_nonneg fun r _ ↦ (hs_pos r).le
        have : 0 ≤ β_max := hβmin.le.trans hβle
        positivity
      calc M_hi s_idx - w s_idx y
          ≤ (β_max * T * ∑ r : Fin N, s_val r + K_g1 * ρ) / β s_idx := hdiv
        _ ≤ (β_max * T * ∑ r : Fin N, s_val r + K_g1 * ρ) / β_min :=
              div_le_div_of_nonneg_left hnum_nn hβmin (hβ_bnd s_idx).1
        _ = C₁ * ∑ r : Fin N, s_val r + (K_g1 / β_min) * ρ := by dsimp [C₁]; ring
    have hinf_ge : M_hi s_idx - (C₁ * ∑ r : Fin N, s_val r + (K_g1 / β_min) * ρ) ≤ m_lo s_idx := by
      refine le_csInf ((nonempty_ball.2 hρ10).image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      linarith [hpoint y hy]
    linarith
  -- Send `ε_add → 0⁺` for each `s`.
  have hkey_zero : ∀ s : Fin N, M_hi s - m_lo s ≤
      C₁ * ∑ r : Fin N, (M_hi r - M_lo r) +
        (N : ℝ) * C₁ * (2 * Lam_H / ε₀) * K_g2 * ρ ^ 2 + (K_g1 / β_min) * ρ := fun s ↦ by
    refine le_of_forall_pos_le_add fun δ₀ hδ₀ ↦ ?_
    let ε_add : ℝ := δ₀ / (C₁ * (N : ℝ))
    have hε_add : 0 < ε_add := by positivity
    have h := hkey_eps ε_add hε_add s
    have hsum : ∑ r : Fin N, ((M_hi r - M_lo r) + ε_add + (2 * Lam_H / ε₀) * K_g2 * ρ ^ 2) =
        (∑ r : Fin N, (M_hi r - M_lo r)) + (N : ℝ) * ε_add +
          (N : ℝ) * ((2 * Lam_H / ε₀) * K_g2 * ρ ^ 2) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hsum] at h
    have hCε : C₁ * ((N : ℝ) * ε_add) = δ₀ := by
      dsimp [ε_add]; field_simp [hC₁_pos.ne', hN_pos.ne']
    linarith only [h, hCε]
  -- Sum over `s : Fin N` and use `M_hi r - M_lo r ≤ (M_hi r - m_hi r) - (M_lo r - m_lo r)`.
  have hsum_osc : osc (ρ / 10) ≤ (N : ℝ) * C₁ * (osc ρ - osc (ρ / 10)) +
      (N : ℝ) ^ 2 * C₁ * (2 * Lam_H / ε₀) * K_g2 * ρ ^ 2 + (N : ℝ) * (K_g1 / β_min) * ρ := by
    have h1 : osc (ρ / 10) ≤ ∑ s : Fin N, (M_hi s - m_lo s) :=
      Finset.sum_le_sum fun s _ ↦ sub_le_sub_right (hMlo_le s) _
    have h2 : ∑ s : Fin N, (M_hi s - m_lo s) ≤
        (N : ℝ) * (C₁ * ∑ r : Fin N, (M_hi r - M_lo r) +
          (N : ℝ) * C₁ * (2 * Lam_H / ε₀) * K_g2 * ρ ^ 2 + (K_g1 / β_min) * ρ) :=
      (Finset.sum_le_sum fun s _ ↦ hkey_zero s).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have h3 : ∑ r : Fin N, (M_hi r - M_lo r) ≤ osc ρ - osc (ρ / 10) := by
      dsimp [osc]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun r _ ↦ by linarith [hmlo_ge r]
    have h4 : (N : ℝ) * C₁ * ∑ r : Fin N, (M_hi r - M_lo r) ≤
        (N : ℝ) * C₁ * (osc ρ - osc (ρ / 10)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith only [h1, h2, h4]
  have hden : 0 < 1 + (N : ℝ) * C₁ := by positivity
  have hrearr : (1 + (N : ℝ) * C₁) * osc (ρ / 10) ≤
      (N : ℝ) * C₁ * osc ρ +
        ((N : ℝ) * (K_g1 / β_min) * ρ + (N : ℝ) ^ 2 * C₁ * (2 * Lam_H / ε₀) * K_g2 * ρ ^ 2) := by
    linarith only [hsum_osc]
  have hdiv : osc (ρ / 10) ≤
      ((N : ℝ) * C₁ / (1 + (N : ℝ) * C₁)) * osc ρ +
        ((N : ℝ) * (K_g1 / β_min) * ρ +
          (N : ℝ) ^ 2 * C₁ * (2 * Lam_H / ε₀) * K_g2 * ρ ^ 2) / (1 + (N : ℝ) * C₁) := by
    have h : osc (ρ / 10) ≤ ((N : ℝ) * C₁ * osc ρ +
        ((N : ℝ) * (K_g1 / β_min) * ρ + (N : ℝ) ^ 2 * C₁ * (2 * Lam_H / ε₀) * K_g2 * ρ ^ 2)) /
        (1 + (N : ℝ) * C₁) :=
      (le_div_iff₀ hden).2 (by rw [mul_comm]; exact hrearr)
    have hsplit_d : ((N : ℝ) * C₁ * osc ρ +
        ((N : ℝ) * (K_g1 / β_min) * ρ + (N : ℝ) ^ 2 * C₁ * (2 * Lam_H / ε₀) * K_g2 * ρ ^ 2)) /
        (1 + (N : ℝ) * C₁) =
        ((N : ℝ) * C₁ / (1 + (N : ℝ) * C₁)) * osc ρ +
          ((N : ℝ) * (K_g1 / β_min) * ρ +
            (N : ℝ) ^ 2 * C₁ * (2 * Lam_H / ε₀) * K_g2 * ρ ^ 2) / (1 + (N : ℝ) * C₁) := by
      ring
    linarith only [h, hsplit_d]
  have h1le : 1 ≤ 1 + (N : ℝ) * C₁ := by linarith [mul_pos hN_pos hC₁_pos]
  have hrem_nn : 0 ≤ (N : ℝ) * (K_g1 / β_min) * ρ +
      (N : ℝ) ^ 2 * C₁ * (2 * Lam_H / ε₀) * K_g2 * ρ ^ 2 := by positivity
  have hrem_le : ((N : ℝ) * (K_g1 / β_min) * ρ +
      (N : ℝ) ^ 2 * C₁ * (2 * Lam_H / ε₀) * K_g2 * ρ ^ 2) / (1 + (N : ℝ) * C₁) ≤
      (N : ℝ) * (K_g1 / β_min) * ρ + (N : ℝ) ^ 2 * C₁ * (2 * Lam_H / ε₀) * K_g2 * ρ ^ 2 :=
    div_le_self hrem_nn h1le
  dsimp [θ, A_c, B_c]
  have heq : (N : ℝ) * (K_g1 / β_min) * ρ = (N : ℝ) / β_min * K_g1 * ρ := by ring
  linarith only [hdiv, hrem_le, heq]

/-- Geometric oscillation iteration: if `f 0 ≥ 0` and `f (j + 1) ≤ θ * f j + D₀ * (1 / 10) ^ j`
with `0 ≤ θ < 1` and `0 ≤ D₀`, then with `μ = (1 + max θ (1 / 10)) / 2`, we have `1 / 10 < μ < 1`
and `f j ≤ μ ^ j * (f 0 + D₀ / (μ - θ))` for all `j : ℕ`. -/
private lemma geometric_osc_iteration {θ D₀ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hD₀ : 0 ≤ D₀)
    {f : ℕ → ℝ} (hf0 : 0 ≤ f 0)
    (hstep : ∀ j : ℕ, f (j + 1) ≤ θ * f j + D₀ * (1 / 10 : ℝ) ^ j) :
    let μ : ℝ := (1 + max θ (1 / 10)) / 2
    ∀ j : ℕ, f j ≤ μ ^ j * (f 0 + D₀ / (μ - θ)) := by
  intro μ j
  have hmax_lt : max θ (1 / 10) < 1 := max_lt hθ1 (by norm_num)
  have hθ_lt_μ : θ < μ := by
    have : θ ≤ max θ (1 / 10) := le_max_left _ _
    dsimp [μ]; linarith
  have h10_le_μ : (1 / 10 : ℝ) ≤ μ := by
    have : (1 / 10 : ℝ) ≤ max θ (1 / 10) := le_max_right _ _
    dsimp [μ]; linarith
  have hμ_pos : 0 < μ := lt_of_lt_of_le (by norm_num) h10_le_μ
  have hD_nn : 0 ≤ D₀ / (μ - θ) := div_nonneg hD₀ (sub_pos.2 hθ_lt_μ).le
  induction j with
  | zero =>
    simp only [pow_zero, one_mul]
    linarith
  | succ j ih =>
    have hpow : (1 / 10 : ℝ) ^ j ≤ μ ^ j := pow_le_pow_left₀ (by norm_num) h10_le_μ j
    calc f (j + 1)
        ≤ θ * f j + D₀ * (1 / 10 : ℝ) ^ j := hstep j
      _ ≤ θ * (μ ^ j * (f 0 + D₀ / (μ - θ))) + D₀ * μ ^ j :=
          add_le_add (mul_le_mul_of_nonneg_left ih hθ0) (mul_le_mul_of_nonneg_left hpow hD₀)
      _ = μ ^ j * (θ * f 0 + μ * (D₀ / (μ - θ))) := by
          have hne : μ - θ ≠ 0 := (sub_pos.2 hθ_lt_μ).ne'
          field_simp [hne]; ring
      _ ≤ μ ^ j * (μ * f 0 + μ * (D₀ / (μ - θ))) := by
          gcongr
      _ = μ ^ (j + 1) * (f 0 + D₀ / (μ - θ)) := by rw [pow_succ']; ring

/-- **Interior Evans–Krylov `C^{2,γ₀}` a priori estimate** for classical convex `C⁴` solutions of
`mongeAmpereDet u = g > 0` on open `Ω ⊆ ℝⁿ` (`n ≥ 1`): given uniform ellipticity bounds
`0 < lam_H ≤ Lam_H`, there exist `γ₀ ∈ (0, 1)` and `C_ek > 0` depending only on `n, lam_H, Lam_H`
such that on every ball `closedBall x₀ R ⊆ Ω` (`R > 0`) and for every `y ∈ ball x₀ R`,
`‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) x₀‖ ≤
  C_ek * (dist y x₀ / R) ^ γ₀ * (M₂ + K_g1 * R + K_g2 * R ^ 2)`. -/
theorem exists_evansKrylov_interior_holder {n : ℕ} (hn : 0 < n) {lam_H Lam_H : ℝ}
    (hlam_H : 0 < lam_H) (hLam_H : lam_H ≤ Lam_H) :
    ∃ (γ₀ C_ek : ℝ), 0 < γ₀ ∧ γ₀ < 1 ∧ 0 < C_ek ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}, IsOpen Ω →
      ∀ {u g : EuclideanSpace ℝ (Fin n) → ℝ} {K_g1 K_g2 M₂ : ℝ},
        0 ≤ K_g1 → 0 ≤ K_g2 → 0 ≤ M₂ →
        ConvexOn ℝ Ω u → ContDiffOn ℝ 4 u Ω → ContDiffOn ℝ 2 g Ω →
        (∀ x ∈ Ω, 0 < g x) → (∀ x ∈ Ω, mongeAmpereDet u x = g x) →
        UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H →
        (∀ x ∈ Ω, ‖fderiv ℝ (fun y ↦ Real.log (g y)) x‖ ≤ K_g1) →
        (∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n),
          -K_g2 * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (fun y ↦ Real.log (g y))) x v v) →
        (∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n),
          |fderiv ℝ (fderiv ℝ u) x v v| ≤ M₂ * ‖v‖ ^ 2) →
        ∀ {x₀ y : EuclideanSpace ℝ (Fin n)} {R : ℝ},
          0 < R → closedBall x₀ R ⊆ Ω → y ∈ ball x₀ R →
          ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) x₀‖ ≤
            C_ek * (dist y x₀ / R) ^ γ₀ * (M₂ + K_g1 * R + K_g2 * R ^ 2) := by
  have hLam_pos : 0 < Lam_H := lt_of_lt_of_le hlam_H hLam_H
  obtain ⟨N, hN, ξ, β_min, β_max, hβmin, hβle, hξ_norm, hξ_std, hξ_diag, hdecomp⟩ :=
    exists_finite_directions_decomp hn (inv_pos.2 hLam_pos) (inv_anti₀ hlam_H hLam_H)
  have hκ_pos : 0 < Lam_H / lam_H := div_pos hLam_pos hlam_H
  obtain ⟨C, ε, ε₀, hC, hε, hε₀, hPower⟩ :=
    @exists_volume_setOf_le_inter_dyadicCube_le_rpow_mul (Fin n) _ _ ⟨⟨0, hn⟩⟩
      (Lam_H / lam_H) hκ_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hβmax : 0 < β_max := lt_of_lt_of_le hβmin hβle
  let T : ℝ := (2 * (N : ℝ) * C) ^ (ε⁻¹)
  have hT_pos : 0 < T := Real.rpow_pos_of_pos (by positivity) _
  let C₁ : ℝ := (β_max / β_min) * T
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  let θ : ℝ := ((N : ℝ) * C₁) / (1 + (N : ℝ) * C₁)
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := by
    dsimp [θ]; rw [div_lt_one (by positivity)]; linarith
  let μ : ℝ := (1 + max θ (1 / 10)) / 2
  have hμ_gt : (1 / 10 : ℝ) < μ := by
    have : (1 / 10 : ℝ) ≤ max θ (1 / 10) := le_max_right _ _
    have : max θ (1 / 10) < 1 := max_lt hθ1 (by norm_num)
    dsimp [μ]; linarith
  have hμ_pos : 0 < μ := by linarith
  have hμ_lt1 : μ < 1 := by
    have : max θ (1 / 10) < 1 := max_lt hθ1 (by norm_num)
    dsimp [μ]; linarith
  have hθ_lt_μ : θ < μ := by
    have : θ ≤ max θ (1 / 10) := le_max_left _ _
    have : max θ (1 / 10) < 1 := max_lt hθ1 (by norm_num)
    dsimp [μ]; linarith
  let γ₀ : ℝ := -Real.log μ / Real.log 10
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hγ₀_pos : 0 < γ₀ := by
    have hlogμ : Real.log μ < 0 := Real.log_neg hμ_pos hμ_lt1
    dsimp [γ₀]; exact div_pos (neg_pos.2 hlogμ) hlog10
  have hγ₀_lt1 : γ₀ < 1 := by
    have h1 : Real.log (1 / 10 : ℝ) < Real.log μ := Real.log_lt_log (by norm_num) hμ_gt
    have h2 : Real.log (1 / 10 : ℝ) = -Real.log 10 := by
      rw [one_div, Real.log_inv]
    dsimp [γ₀]; rw [div_lt_one hlog10]; linarith
  let A_c : ℝ := (N : ℝ) / β_min
  let B_c : ℝ := (N : ℝ) ^ 2 * C₁ * (2 * Lam_H / ε₀)
  let K_scale : ℝ := max (2 * (N : ℝ)) (max (A_c / (μ - θ)) (B_c / (μ - θ)))
  have hKs_pos : 0 < K_scale := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let C_ek : ℝ := (n : ℝ) * (10 : ℝ) ^ γ₀ * K_scale
  have hCek_pos : 0 < C_ek := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    have : (0 : ℝ) < (10 : ℝ) ^ γ₀ := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  refine ⟨γ₀, C_ek, hγ₀_pos, hγ₀_lt1, hCek_pos, ?_⟩
  intro Ω hΩ u g K_g1 K_g2 M₂ hKg1_nn hKg2_nn hM₂_nn hu_conv hu_cd hg_cd hg_pos hdet hH_ell
    hlog_g1 hlog_g2 hu_c2 x₀ y R hR hball hy
  by_cases hyx : y = x₀
  · rw [hyx, sub_self, norm_zero, dist_self, zero_div, Real.zero_rpow hγ₀_pos.ne']
    simp
  have hd_pos : 0 < dist y x₀ := dist_pos.2 hyx
  have hd_lt : dist y x₀ < R := mem_ball.1 hy
  let w : Fin N → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun r x ↦ fderiv ℝ (fderiv ℝ u) x (ξ r) (ξ r)
  let osc : ℝ → ℝ := fun r ↦
    ∑ i : Fin N, (sSup (w i '' ball x₀ r) - sInf (w i '' ball x₀ r))
  let f : ℕ → ℝ := fun j ↦ osc (R / (10 : ℝ) ^ j)
  have hf_nn : ∀ j : ℕ, 0 ≤ f j := fun j ↦ by
    have hρj : 0 < R / (10 : ℝ) ^ j := by positivity
    have hρj_le : R / (10 : ℝ) ^ j ≤ R := div_le_self hR.le (one_le_pow₀ (by norm_num))
    refine Finset.sum_nonneg fun r _ ↦ sub_nonneg.2 ?_
    have hne : (w r '' ball x₀ (R / (10 : ℝ) ^ j)).Nonempty := (nonempty_ball.2 hρj).image _
    have hba : BddAbove (w r '' ball x₀ (R / (10 : ℝ) ^ j)) := ⟨M₂, by
      rintro _ ⟨z, hz, rfl⟩
      have hzΩ : z ∈ Ω := hball (ball_subset_closedBall (ball_subset_ball hρj_le hz))
      have h := hu_c2 z hzΩ (ξ r); rw [hξ_norm r, one_pow, mul_one] at h
      exact (abs_le.1 h).2⟩
    have hbb : BddBelow (w r '' ball x₀ (R / (10 : ℝ) ^ j)) := ⟨-M₂, by
      rintro _ ⟨z, hz, rfl⟩
      have hzΩ : z ∈ Ω := hball (ball_subset_closedBall (ball_subset_ball hρj_le hz))
      have h := hu_c2 z hzΩ (ξ r); rw [hξ_norm r, one_pow, mul_one] at h
      exact (abs_le.1 h).1⟩
    obtain ⟨v, hv⟩ := hne
    exact (csInf_le hbb hv).trans (le_csSup hba hv)
  have hf0_le : f 0 ≤ 2 * (N : ℝ) * M₂ := by
    dsimp [f, osc]
    rw [pow_zero, div_one]
    calc ∑ r : Fin N, (sSup (w r '' ball x₀ R) - sInf (w r '' ball x₀ R))
        ≤ ∑ _r : Fin N, (M₂ - (-M₂)) := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            have hne : (w r '' ball x₀ R).Nonempty := (nonempty_ball.2 hR).image (w r)
            have hsup : sSup (w r '' ball x₀ R) ≤ M₂ := csSup_le hne (by
              rintro _ ⟨z, hz, rfl⟩
              have h := hu_c2 z (hball (ball_subset_closedBall hz)) (ξ r)
              rw [hξ_norm r, one_pow, mul_one] at h; exact (abs_le.1 h).2)
            have hinf : -M₂ ≤ sInf (w r '' ball x₀ R) := le_csInf hne (by
              rintro _ ⟨z, hz, rfl⟩
              have h := hu_c2 z (hball (ball_subset_closedBall hz)) (ξ r)
              rw [hξ_norm r, one_pow, mul_one] at h; exact (abs_le.1 h).1)
            exact sub_le_sub hsup hinf
      _ = 2 * (N : ℝ) * M₂ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  let D₀ : ℝ := A_c * K_g1 * R + B_c * K_g2 * R ^ 2
  have hD₀_nn : 0 ≤ D₀ := by positivity
  have hstep : ∀ j : ℕ, f (j + 1) ≤ θ * f j + D₀ * (1 / 10 : ℝ) ^ j := fun j ↦ by
    have hρj : 0 < R / (10 : ℝ) ^ j := by positivity
    have hρj_le : R / (10 : ℝ) ^ j ≤ R := div_le_self hR.le (one_le_pow₀ (by norm_num))
    have hsub : closedBall x₀ (R / (10 : ℝ) ^ j) ⊆ Ω :=
      (closedBall_subset_closedBall hρj_le).trans hball
    have hst := evansKrylov_osc_step hn hlam_H hLam_H hN ξ hβmin hβle hξ_norm hdecomp
      hC hε hε₀ hPower hΩ hKg1_nn hKg2_nn hu_conv hu_cd hg_cd hg_pos hdet hH_ell
      hlog_g1 hlog_g2 hu_c2 hρj hsub
    have hrew : R / (10 : ℝ) ^ j / 10 = R / (10 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring
    rw [hrew] at hst
    have h10_1 : (R / (10 : ℝ) ^ j) = R * (1 / 10 : ℝ) ^ j := by
      rw [one_div, inv_pow, div_eq_mul_inv]
    have h10_2 : (R / (10 : ℝ) ^ j) ^ 2 ≤ R ^ 2 * (1 / 10 : ℝ) ^ j := by
      rw [h10_1, mul_pow]
      have hsq : ((1 / 10 : ℝ) ^ j) ^ 2 ≤ (1 / 10 : ℝ) ^ j := by
        have hle1 : (1 / 10 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10) j]
      exact mul_le_mul_of_nonneg_left hsq (sq_nonneg R)
    dsimp [f, D₀]
    calc osc (R / (10 : ℝ) ^ (j + 1))
        ≤ θ * osc (R / (10 : ℝ) ^ j) +
            A_c * K_g1 * (R / (10 : ℝ) ^ j) + B_c * K_g2 * (R / (10 : ℝ) ^ j) ^ 2 := hst
      _ ≤ θ * osc (R / (10 : ℝ) ^ j) +
            A_c * K_g1 * (R * (1 / 10 : ℝ) ^ j) + B_c * K_g2 * (R ^ 2 * (1 / 10 : ℝ) ^ j) := by
          gcongr; exact h10_1.le
      _ = θ * osc (R / (10 : ℝ) ^ j) +
            (A_c * K_g1 * R + B_c * K_g2 * R ^ 2) * (1 / 10 : ℝ) ^ j := by
          ring
  have hiter := geometric_osc_iteration hθ0 hθ1 hD₀_nn (hf_nn 0) hstep
  -- Choose `j : ℕ` so that `10 ^ j < R / dist y x₀ ≤ 10 ^ (j + 1)`.
  have hratio_gt1 : 1 < R / dist y x₀ := (one_lt_div hd_pos).2 hd_lt
  have hlog_pos : 0 < Real.logb 10 (R / dist y x₀) :=
    Real.logb_pos (by norm_num) hratio_gt1
  let m_c : ℕ := ⌈Real.logb 10 (R / dist y x₀)⌉₊
  have hm_pos : 0 < m_c := Nat.ceil_pos.2 hlog_pos
  let j : ℕ := m_c - 1
  have hj_add : j + 1 = m_c := Nat.sub_add_cancel hm_pos
  have hj_lt : (j : ℝ) < Real.logb 10 (R / dist y x₀) := by
    by_contra h
    push Not at h
    have : m_c ≤ j := Nat.ceil_le.2 h
    omega
  have hj_le : Real.logb 10 (R / dist y x₀) ≤ (j + 1 : ℕ) := by
    rw [hj_add]; exact Nat.le_ceil _
  have hy_in_j : y ∈ ball x₀ (R / (10 : ℝ) ^ j) := by
    rw [mem_ball]
    have h1 : (10 : ℝ) ^ (j : ℝ) < R / dist y x₀ := by
      rwa [← Real.lt_logb_iff_rpow_lt (by norm_num) (div_pos hR hd_pos)]
    rw [Real.rpow_natCast] at h1
    rw [lt_div_iff₀ (by positivity)]
    rwa [lt_div_iff₀ hd_pos, mul_comm] at h1
  have hμj_le : μ ^ j ≤ (10 : ℝ) ^ γ₀ * (dist y x₀ / R) ^ γ₀ := by
    have h1 : R / dist y x₀ ≤ (10 : ℝ) ^ ((j + 1 : ℕ) : ℝ) := by
      rwa [← Real.logb_le_iff_le_rpow (by norm_num) (div_pos hR hd_pos)]
    rw [Real.rpow_natCast, pow_succ] at h1
    have h10_inv : (10 : ℝ) ^ (-(j : ℝ)) ≤ 10 * (dist y x₀ / R) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      rw [div_le_iff₀ hd_pos] at h1
      have h10j : (0 : ℝ) < (10 : ℝ) ^ j := by positivity
      rw [inv_le_iff_one_le_mul₀ h10j]
      have : R ≤ 10 * dist y x₀ * (10 : ℝ) ^ j := by linarith
      calc (1 : ℝ) = R / R := (div_self hR.ne').symm
        _ ≤ (10 * dist y x₀ * (10 : ℝ) ^ j) / R := div_le_div_of_nonneg_right this hR.le
        _ = 10 * (dist y x₀ / R) * (10 : ℝ) ^ j := by ring
    have hμ_eq : μ ^ j = ((10 : ℝ) ^ (-(j : ℝ))) ^ γ₀ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos hμ_pos,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10)]
      congr 1; dsimp [γ₀]; field_simp [hlog10.ne']
    rw [hμ_eq]
    calc ((10 : ℝ) ^ (-(j : ℝ))) ^ γ₀
        ≤ (10 * (dist y x₀ / R)) ^ γ₀ :=
          Real.rpow_le_rpow (by positivity) h10_inv hγ₀_pos.le
      _ = (10 : ℝ) ^ γ₀ * (dist y x₀ / R) ^ γ₀ :=
          Real.mul_rpow (by norm_num) (by positivity)
  have hosc_bound : f j ≤ (10 : ℝ) ^ γ₀ * K_scale * (dist y x₀ / R) ^ γ₀ *
      (M₂ + K_g1 * R + K_g2 * R ^ 2) := by
    have hbracket : f 0 + D₀ / (μ - θ) ≤ K_scale * (M₂ + K_g1 * R + K_g2 * R ^ 2) := by
      have h1 : 2 * (N : ℝ) ≤ K_scale := le_max_left _ _
      have h2 : A_c / (μ - θ) ≤ K_scale := le_trans (le_max_left _ _) (le_max_right _ _)
      have h3 : B_c / (μ - θ) ≤ K_scale := le_trans (le_max_right _ _) (le_max_right _ _)
      dsimp [D₀]
      have hdiv_sum : (A_c * K_g1 * R + B_c * K_g2 * R ^ 2) / (μ - θ) =
          (A_c / (μ - θ)) * (K_g1 * R) + (B_c / (μ - θ)) * (K_g2 * R ^ 2) := by ring
      rw [hdiv_sum]
      calc f 0 + ((A_c / (μ - θ)) * (K_g1 * R) + (B_c / (μ - θ)) * (K_g2 * R ^ 2))
          ≤ 2 * (N : ℝ) * M₂ + ((A_c / (μ - θ)) * (K_g1 * R) +
              (B_c / (μ - θ)) * (K_g2 * R ^ 2)) := by linarith [hf0_le]
        _ ≤ K_scale * M₂ + (K_scale * (K_g1 * R) + K_scale * (K_g2 * R ^ 2)) := by
              have hKR : 0 ≤ K_g1 * R := by positivity
              have hKR2 : 0 ≤ K_g2 * R ^ 2 := by positivity
              gcongr
        _ = K_scale * (M₂ + K_g1 * R + K_g2 * R ^ 2) := by ring
    calc f j ≤ μ ^ j * (f 0 + D₀ / (μ - θ)) := hiter j
      _ ≤ ((10 : ℝ) ^ γ₀ * (dist y x₀ / R) ^ γ₀) *
            (K_scale * (M₂ + K_g1 * R + K_g2 * R ^ 2)) := by
          refine mul_le_mul hμj_le hbracket ?_ (by positivity)
          exact add_nonneg (hf_nn 0) (div_nonneg hD₀_nn (sub_pos.2 hθ_lt_μ).le)
      _ = (10 : ℝ) ^ γ₀ * K_scale * (dist y x₀ / R) ^ γ₀ *
            (M₂ + K_g1 * R + K_g2 * R ^ 2) := by ring
  -- Bound each directional difference `|w r y - w r x₀| ≤ f j`, hence each entry `|Δ i j| ≤ f j`.
  have hw_diff : ∀ r : Fin N, |w r y - w r x₀| ≤ f j := fun r ↦ by
    have hρj : 0 < R / (10 : ℝ) ^ j := by positivity
    have hρj_le : R / (10 : ℝ) ^ j ≤ R := div_le_self hR.le (one_le_pow₀ (by norm_num))
    have hba : BddAbove (w r '' ball x₀ (R / (10 : ℝ) ^ j)) := ⟨M₂, by
      rintro _ ⟨z, hz, rfl⟩
      have h := hu_c2 z (hball (ball_subset_closedBall (ball_subset_ball hρj_le hz))) (ξ r)
      rw [hξ_norm r, one_pow, mul_one] at h; exact (abs_le.1 h).2⟩
    have hbb : BddBelow (w r '' ball x₀ (R / (10 : ℝ) ^ j)) := ⟨-M₂, by
      rintro _ ⟨z, hz, rfl⟩
      have h := hu_c2 z (hball (ball_subset_closedBall (ball_subset_ball hρj_le hz))) (ξ r)
      rw [hξ_norm r, one_pow, mul_one] at h; exact (abs_le.1 h).1⟩
    have hx₀_in : x₀ ∈ ball x₀ (R / (10 : ℝ) ^ j) := mem_ball_self hρj
    have h_wy_hi : w r y ≤ sSup (w r '' ball x₀ (R / (10 : ℝ) ^ j)) :=
      le_csSup hba ⟨y, hy_in_j, rfl⟩
    have h_wy_lo : sInf (w r '' ball x₀ (R / (10 : ℝ) ^ j)) ≤ w r y :=
      csInf_le hbb ⟨y, hy_in_j, rfl⟩
    have h_wx_hi : w r x₀ ≤ sSup (w r '' ball x₀ (R / (10 : ℝ) ^ j)) :=
      le_csSup hba ⟨x₀, hx₀_in, rfl⟩
    have h_wx_lo : sInf (w r '' ball x₀ (R / (10 : ℝ) ^ j)) ≤ w r x₀ :=
      csInf_le hbb ⟨x₀, hx₀_in, rfl⟩
    have hdiff_le : |w r y - w r x₀| ≤
        sSup (w r '' ball x₀ (R / (10 : ℝ) ^ j)) - sInf (w r '' ball x₀ (R / (10 : ℝ) ^ j)) := by
      rw [abs_le]; constructor <;> linarith
    have hterm_nn : ∀ i : Fin N,
        0 ≤ sSup (w i '' ball x₀ (R / (10 : ℝ) ^ j)) -
          sInf (w i '' ball x₀ (R / (10 : ℝ) ^ j)) := fun i ↦ by
      have hne : (w i '' ball x₀ (R / (10 : ℝ) ^ j)).Nonempty := (nonempty_ball.2 hρj).image (w i)
      have hba' : BddAbove (w i '' ball x₀ (R / (10 : ℝ) ^ j)) := ⟨M₂, by
        rintro _ ⟨z, hz, rfl⟩
        have h := hu_c2 z (hball (ball_subset_closedBall (ball_subset_ball hρj_le hz))) (ξ i)
        rw [hξ_norm i, one_pow, mul_one] at h; exact (abs_le.1 h).2⟩
      have hbb' : BddBelow (w i '' ball x₀ (R / (10 : ℝ) ^ j)) := ⟨-M₂, by
        rintro _ ⟨z, hz, rfl⟩
        have h := hu_c2 z (hball (ball_subset_closedBall (ball_subset_ball hρj_le hz))) (ξ i)
        rw [hξ_norm i, one_pow, mul_one] at h; exact (abs_le.1 h).1⟩
      obtain ⟨v, hv⟩ := hne
      exact sub_nonneg.2 ((csInf_le hbb' hv).trans (le_csSup hba' hv))
    exact hdiff_le.trans (Finset.single_le_sum (fun i _ ↦ hterm_nn i) (Finset.mem_univ r))
  let Δ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) x₀
  have hΔ_symm : ∀ a b, Δ a b = Δ b a := fun a b ↦ by
    have hyΩ : y ∈ Ω := hball (ball_subset_closedBall hy)
    have hxΩ : x₀ ∈ Ω := hball (mem_closedBall_self hR.le)
    simp only [Δ, sub_apply]
    rw [((hu_cd.contDiffAt (hΩ.mem_nhds hyΩ)).isSymmSndFDerivAt (by norm_num)).eq a b,
      ((hu_cd.contDiffAt (hΩ.mem_nhds hxΩ)).isSymmSndFDerivAt (by norm_num)).eq a b]
  have hΔ_entry : ∀ i k : Fin n,
      |Δ (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)| ≤ f j := fun i k ↦ by
    by_cases hik : i = k
    · subst hik
      obtain ⟨r, hr⟩ := hξ_std i
      simpa [Δ, w, hr] using hw_diff r
    · obtain ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩ := hξ_diag i k hik
      have hpol : Δ (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) =
          (1 / 2 : ℝ) * (w r₁ y - w r₁ x₀ - (w r₂ y - w r₂ x₀)) := by
        have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt two_pos.le]
        have he1 : w r₁ y - w r₁ x₀ = Δ (ξ r₁) (ξ r₁) := rfl
        have he2 : w r₂ y - w r₂ x₀ = Δ (ξ r₂) (ξ r₂) := rfl
        rw [he1, he2, hr₁, hr₂]
        simp only [map_smul, smul_apply, map_add, map_sub, add_apply, sub_apply, smul_eq_mul,
          hΔ_symm (EuclideanSpace.single k 1) (EuclideanSpace.single i 1)]
        calc Δ (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
            = (1 / 2 : ℝ) * (((2 : ℝ)⁻¹) * (4 * Δ (EuclideanSpace.single i 1)
                (EuclideanSpace.single k 1))) := by ring
          _ = (1 / 2 : ℝ) * (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) *
                (4 * Δ (EuclideanSpace.single i 1) (EuclideanSpace.single k 1))) := by rw [h2]
          _ = _ := by ring
      rw [hpol, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc (1 / 2 : ℝ) * |(w r₁ y - w r₁ x₀) - (w r₂ y - w r₂ x₀)|
          ≤ (1 / 2 : ℝ) * (|w r₁ y - w r₁ x₀| + |w r₂ y - w r₂ x₀|) := by
              gcongr; exact abs_sub _ _
        _ ≤ (1 / 2 : ℝ) * (f j + f j) := by linarith [hw_diff r₁, hw_diff r₂]
        _ = f j := by ring
  -- Convert entrywise bound `|Δ eᵢ eₖ| ≤ f j` to operator norm `‖Δ‖ ≤ n * f j`.
  have hΔ_op : ‖Δ‖ ≤ (n : ℝ) * f j := by
    have hnf_nn : 0 ≤ (n : ℝ) * f j := mul_nonneg (Nat.cast_nonneg n) (hf_nn j)
    refine ContinuousLinearMap.opNorm_le_bound _ hnf_nn fun a ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hnf_nn (norm_nonneg a)) fun b ↦ ?_
    have ha : a = ∑ i : Fin n, a i • EuclideanSpace.single i 1 := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hb : b = ∑ k : Fin n, b k • EuclideanSpace.single k 1 := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    have hexp : Δ a b = ∑ i : Fin n, ∑ k : Fin n,
        a i * b k * Δ (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) := by
      conv_lhs => rw [ha, hb]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [Real.norm_eq_abs, hexp]
    have hcs : ∀ v : EuclideanSpace ℝ (Fin n), ∑ i : Fin n, |v i| ≤ √(n : ℝ) * ‖v‖ := fun v ↦ by
      have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin n ↦ (1 : ℝ)) (fun i ↦ |v i|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, sq_abs] at h
      have hnv : ∑ i : Fin n, v i ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by simp
      rw [hnv, Real.sqrt_sq (norm_nonneg v)] at h
      exact h
    calc |∑ i : Fin n, ∑ k : Fin n,
            a i * b k * Δ (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)|
        ≤ ∑ i : Fin n, ∑ k : Fin n,
            |a i * b k * Δ (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin n, ∑ k : Fin n, |a i| * |b k| * f j := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hΔ_entry i k) (by positivity)
      _ = (∑ i : Fin n, |a i|) * (∑ k : Fin n, |b k|) * f j := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rw [← Finset.sum_mul]
      _ ≤ (√(n : ℝ) * ‖a‖) * (√(n : ℝ) * ‖b‖) * f j := by
          have h1 : 0 ≤ ∑ i : Fin n, |a i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          have h2 : 0 ≤ ∑ k : Fin n, |b k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          have hmul := mul_le_mul (hcs a) (hcs b) h2 (by positivity)
          exact mul_le_mul_of_nonneg_right hmul (hf_nn j)
      _ = (n : ℝ) * f j * ‖a‖ * ‖b‖ := by
          have : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
          calc (√(n : ℝ) * ‖a‖) * (√(n : ℝ) * ‖b‖) * f j
              = (√(n : ℝ) * √(n : ℝ)) * f j * ‖a‖ * ‖b‖ := by ring
            _ = (n : ℝ) * f j * ‖a‖ * ‖b‖ := by rw [this]
  calc ‖Δ‖ ≤ (n : ℝ) * f j := hΔ_op
    _ ≤ (n : ℝ) * ((10 : ℝ) ^ γ₀ * K_scale * (dist y x₀ / R) ^ γ₀ *
          (M₂ + K_g1 * R + K_g2 * R ^ 2)) :=
        mul_le_mul_of_nonneg_left hosc_bound (Nat.cast_nonneg n)
    _ = C_ek * (dist y x₀ / R) ^ γ₀ * (M₂ + K_g1 * R + K_g2 * R ^ 2) := by
        dsimp [C_ek]; ring

end InteriorOscillation

end TauCeti.PDE

end
